"""Generate fixed-point candidates with Newton iteration. Check them before writing."""
from verify import HERE, H, a, b, N, CASES, SCALE, gamma, stencil, audit
from fractions import Fraction as F
import json
import numpy as np


def local(left, incoming, strength):
    lo, hi, wall = (0, a, a) if left else (b, N, b)
    nodes = [(i, j) for i in range(lo+1, hi) for j in range(1, H+1)]
    ix = {ij: k for k, ij in enumerate(nodes)}
    K = np.zeros((len(nodes), len(nodes)))
    f = np.zeros(len(nodes))
    for (i, j), k in ix.items():
        for nb, w in stencil(i, j):
            K[k,k] += float(w)
            if nb in ix:
                K[k,ix[nb]] -= float(w)
            elif nb[0] == wall:
                f[k] += float(w * incoming[j])
    g = np.array([gamma(i, j, strength) for i, j in nodes])
    u = np.linalg.solve(K, f)
    for _ in range(80):
        r = K @ u + g*u**3 - f
        if np.linalg.norm(r, np.inf) < 1.e-11:
            break
        u -= np.linalg.solve(K + np.diag(3*g*u*u), r)
    else:
        raise ArithmeticError("Newton did not reach the residual target")
    return {ij: F.from_float(float(u[k])) for ij, k in ix.items()}



def main():
    data = []
    for strength, amp in CASES:
        t = {j: amp for j in range(1,H+1)}
        P = local(True,t,strength)
        Q = local(False,t,strength)
        PQ = local(True,{j: Q[a,j] for j in t},strength)
        QP = local(False,{j: P[b,j] for j in t},strength)
        case = {"reaction":strength,"input":str(amp)}
        for name,Fx in zip(["p","q","pq","qp"],[P,Q,PQ,QP],strict=True):
            case[name] = [round(x*SCALE) for x in Fx.values()]
        data.append(case)
    blob = (json.dumps(data,indent=1)+"\n").encode()
    if not __debug__:
        raise SystemExit("Assertions required")
    audit(blob)
    (HERE/"witnesses.json").write_bytes(blob)


if __name__=="__main__":
    main()
