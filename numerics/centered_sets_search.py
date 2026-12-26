"""Search for the chains used by centered_sets.py: Levenberg-Marquardt from random real starts."""
import json, time
import numpy as np
from scipy.linalg import qr
from centered_sets import centered_sets, monomials

def make(n, S):
    I = [i - 1 for i in S]; T = [i for i in range(n) if i not in I]
    mF, mG, eqs = monomials(n, S); M = len(eqs); r = np.random.default_rng(99)
    x = np.exp(2j * np.pi * r.random(M)) * (0.6 + 0.9 * r.random(M)); y = np.exp(2j * np.pi * r.random(M)) * (0.6 + 0.9 * r.random(M))
    BF = np.array([y**j * x**k for j, k in mF]).reshape(len(mF), M); BG = np.array([y**j * x**k for j, k in mG]).reshape(len(mG), M)
    nf = len(mF); nv = 2 * n - 1 + nf + len(mG)
    def FJ(z):
        B = len(z); a = z[:, :n]; c = z[:, n:2 * n - 1]; la = x[None, None, :] + a[:, :, None]
        L = np.ones((n + 2, B, M), complex); R = np.ones((n + 3, B, M), complex); L[0] = 0; R[n + 2] = 0
        for k in range(1, n + 1): L[k + 1] = la[:, k - 1] * L[k] - (y * c[:, k - 2, None] * L[k - 1] if k > 1 else 0)
        for k in range(n, 0, -1): R[k] = la[:, k - 1] * R[k + 1] - (y * c[:, k - 1, None] * R[k + 2] if k < n else 0)
        f = la[:, I].prod(1) + z[:, 2 * n - 1:2 * n - 1 + nf] @ BF; g = la[:, T].prod(1) + z[:, 2 * n - 1 + nf:] @ BG
        J = np.empty((B, M, nv), complex)
        for i in range(1, n + 1): J[:, :, i - 1] = L[i] * R[i + 1]
        for k in range(1, n): J[:, :, n - 1 + k] = -y * L[k] * R[k + 2]
        for U, o in ((I, g), (T, f)):
            for i in U: J[:, :, i] -= la[:, [j for j in U if j != i]].prod(1) * o
        for m in range(nf): J[:, :, 2 * n - 1 + m] = -BF[m] * g
        for m in range(len(mG)): J[:, :, 2 * n - 1 + nf + m] = -BG[m] * f
        return L[n + 1] - f * g, J
    return FJ, nv, M

def search(n, S, seed, budget, goal=0.12):
    FJ, nv, M = make(n, S); rng = np.random.default_rng(seed); B = 400; t = time.time(); best = None
    while time.time() - t < budget:
        a = rng.normal(size=(B, n)); a -= a.mean(1, keepdims=True); a /= np.sqrt((a**2).mean(1, keepdims=True))
        lev = rng.uniform(-2, 1.0, size=(B, 1)); g = lev + rng.normal(size=(B, n - 1)) * 0.8; lv = g.mean(1)
        z = np.concatenate([a, g, rng.normal(size=(B, nv - 2 * n + 1)) * np.exp(lev) * 2], 1); mu = np.full(B, 1e-2); sl = slice(n, 2 * n - 1)
        def ev(z):
            zz = z.astype(complex); c = np.exp(np.clip(z[:, sl], -30, 10)); zz[:, sl] = c; r, J = FJ(zz); J[:, :, sl] *= c[:, None, :]
            G = np.stack([z[:, :n].sum(1), (z[:, :n]**2).mean(1) - 1, z[:, sl].mean(1) - lv], 1)
            JG = np.zeros((len(z), 3, nv)); JG[:, 0, :n] = 1; JG[:, 1, :n] = 2 * z[:, :n] / n; JG[:, 2, sl] = 1 / (n - 1)
            return np.concatenate([r.real, r.imag, G], 1), np.concatenate([J.real, J.imag, JG], 1)
        r, J = ev(z); e = (r**2).sum(1)
        for _ in range(90):
            H = np.einsum('bki,bkj->bij', J, J); gr = np.einsum('bki,bk->bi', J, r); D = np.einsum('bii->bi', H); H[:, range(nv), range(nv)] += mu[:, None] * (D + 1e-6)
            d = np.linalg.solve(H, -gr[..., None])[..., 0]; m = np.abs(d).max(1, keepdims=True); d *= np.minimum(1, 1.5 / np.maximum(m, 1e-300))
            zn = z + d; rn, Jn = ev(zn); en = (rn**2).sum(1); ok = np.isfinite(en) & (en < e)
            z[ok] = zn[ok]; r[ok] = rn[ok]; J[ok] = Jn[ok]; e[ok] = en[ok]; mu = np.where(ok, np.maximum(mu * 0.2, 1e-14), np.minimum(mu * 6, 1e8))
        for i in np.where(e < 1e-19)[0]:
            a = z[i, :n]; c = np.exp(z[i, sl]); q = min(min(abs(a[p] - a[s]) for p in range(n) for s in range(p)), c.min())
            if q > 1e-2 and (best is None or q > best[0]):
                zz = z[i].copy(); zz[sl] = c; best = (q, zz)
        if best and best[0] > goal: break
    return best, FJ, M

def entry(FJ, M, z):
    J = FJ(z[None, :].astype(complex))[1][0]; J = np.concatenate([J.real, J.imag]); nv = len(z)
    dep = sorted(int(i) for i in qr(J, pivoting=True)[2][:M])
    return {"point": ["%.6f" % v if i not in dep else "%.15f" % v for i, v in enumerate(z)], "dep": dep}

def run(path, sets=None, budget=60, seed=1):
    data = {}
    for n, S in sets or [(n, S) for n in range(3, 9) for S in centered_sets(n)]:
        best, FJ, M = search(n, S, seed, budget)
        if best is None: raise SystemExit("nothing found for %s" % ((n, S),))
        data["%d:%s" % (n, "".join(map(str, S)))] = entry(FJ, M, best[1]); print(n, S, "gap %.3f" % best[0], flush=True)
    json.dump(data, open(path, "w"), indent=0)
