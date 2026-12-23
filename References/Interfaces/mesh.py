"""Independent triangle assembly and vertex-constrained BDDC solves."""
from pathlib import Path
import argparse
import csv
import io
import numpy as np
from scipy import sparse
from scipy.sparse.linalg import splu
from scipy.linalg import block_diag, cholesky, solve, eigvalsh

HERE = Path(__file__).resolve().parent


def square(n, sign=1):
    # Physical vertex positions and affine basis gradients on each triangle.
    x, y = np.indices((n+1, n+1))
    xy = np.column_stack([sign*x.ravel(), y.ravel()])/n
    i = np.arange((n+1)**2).reshape(x.shape)[:-1, :-1].ravel()
    tri = np.vstack([np.column_stack([i, i+n+1, i+1]),
                     np.column_stack([i+n+2, i+1, i+n+1])])
    geom = np.concatenate([np.ones((*tri.shape, 1)), xy[tri]], axis=2)
    area = np.abs(np.linalg.det(geom))/2
    grad = np.linalg.inv(geom)[:, 1:, :]
    kel = area[:, None, None] * (grad.transpose(0, 2, 1) @ grad)
    rows = np.repeat(tri, 3, axis=1).ravel()
    cols = np.tile(tri, (1, 3)).ravel()
    K = sparse.coo_matrix((kel.ravel(), (rows, cols)), shape=(len(xy),)*2).tocsc()
    assert abs(area.sum()-1) < 1e-12
    K = K[:n*(n+1), :n*(n+1)]
    m = n+1
    ext = np.vstack([np.eye(m), -splu(K[m:, m:]).solve(K[m:, :m].toarray())])
    S = (K@ext)[:m]
    np.testing.assert_allclose((K@ext)[m:], 0, atol=4e-13)
    np.testing.assert_allclose(ext.T@(K@ext), S, rtol=1e-11, atol=1e-12)
    return xy, tri, K, ext, (S+S.T)/2


def corner_basis(S):
    c, d = [0, len(S)-1], np.arange(1, len(S)-1)
    P = np.eye(len(S))[:, c]
    P[d] = -solve(S[np.ix_(d, d)], S[np.ix_(d, c)], assume_a="pos")
    np.testing.assert_allclose((S@P)[d], 0, atol=3e-13)
    return P


def assemble(n):
    _, _, K, _, S = square(n)
    _, _, J, _, R = square(n, -1)
    np.testing.assert_allclose(S, R, atol=1e-12)
    # Assemble the common edge before eliminating either interior.
    m = n+1
    A = sparse.eye(n*m, format="csc")
    F, I = A[:, :m], A[:, m:]
    O = sparse.csc_matrix(I.shape)
    C = sparse.bmat([[F, I, O], [F, O, I]], format="csc")
    full = (C.T @ sparse.block_diag((K, 16*J)) @ C).tocsc()
    Schur = full[:m, :m].toarray() - full[:m, m:] @ splu(full[m:, m:]).solve(full[m:, :m].toarray())
    np.testing.assert_allclose(Schur, S+16*R, atol=5e-12, rtol=5e-12)
    return S, R


def experiment(S, R, b, t):
    # a = 1. Identify only the endpoint variables before the auxiliary solve.
    m = len(S)
    U = np.eye(2*m-2)
    L, H = U[:m], np.vstack([U[0], U[m:], U[m-1]])
    K = L.T @ S @ L + H.T @ (b*R) @ H
    E = t*L + (1-t)*H
    B = E @ solve(K, E.T, assume_a="pos")
    # Independent assembly in the two energy-minimizing corner functions.
    P, Q, D = corner_basis(S), corner_basis(R), np.eye(m)[:, 1:-1]
    W = np.column_stack([t*P+(1-t)*Q, t*D, (1-t)*D])
    blocks = block_diag(P.T@S@P + b*(Q.T@R@Q), S[1:-1, 1:-1], b*R[1:-1, 1:-1])
    np.testing.assert_allclose(B, W@solve(blocks, W.T, assume_a="pos"), rtol=5e-11, atol=1e-11)
    T = S+b*R
    C = cholesky(T, lower=True)
    ev = eigvalsh(C.T@B@C)
    gamma = 1 + ((1+b)*t-1)**2/b
    predicted = np.r_[1., 1., np.full(m-2, gamma)]
    error = max(abs(ev-predicted))
    assert error < 1e-9 and ev.min() > 0
    return ev, error, gamma


def measurements():
    for n in [2, 4, 8, 16, 32, 64]:
        S, R = assemble(n)
        for b in (1, 4, 16, 64, 256):
            for label, t in (("equal", .5), ("coefficient", 1/(1+b))):
                yield n, b, label, t, *experiment(S, R, b, t)
        if n == 16:
            for t in np.linspace(0, 1, 41):
                yield n, 16, "sweep", t, *experiment(S, R, 16, t)


def table():
    stream = io.StringIO()
    out = csv.writer(stream, lineterminator="\n")
    out.writerow(["n", "contrast", "rule", "left_weight", "coarse_dofs", "fine_dofs",
                  "measured_min", "measured_max", "measured_ratio", "formula"])
    errors = []
    for n, b, label, t, ev, error, gamma in measurements():
        errors.append(error)
        out.writerow([n, b, label, f"{t:.14g}", 2, n-1, *[f"{x:.8f}" for x in
                      [ev[0], ev[-1], ev[-1]/ev[0], gamma]]])
    assert len(errors) == 101
    print(f"{len(errors)} solves. Maximum absolute eigenvalue discrepancy {max(errors):.4g}")
    return stream.getvalue()


def correction():
    # A separate assembled edge load with nonzero corner and fine components.
    S, R = assemble(16)
    m = len(S)
    y = np.linspace(0, 1, m)
    P = corner_basis(S)
    c = P @ np.array([.2, .8])
    f = .55*np.sin(2*np.pi*y)
    f[[0,-1]] = 0
    u = c + f
    force = (S+16*R)@u
    U = np.eye(2*m-2)
    L, H = U[:m], np.vstack([U[0], U[m:], U[m-1]])
    K = L.T@S@L + 16*(H.T@R@H)
    curves = []
    for t in [.5, 1/17]:
        E = t*L + (1-t)*H
        z = solve(K, E.T@force, assume_a="pos")
        v = E@z
        np.testing.assert_allclose(L@z,c+17*t*f,atol=2e-12)
        np.testing.assert_allclose(H@z,c+17*(1-t)/16*f,atol=2e-12)
        np.testing.assert_allclose(v,c+(1+(17*t-1)**2/16)*f,atol=2e-12)
        curves.append(v)
    buf=io.StringIO()
    out=csv.writer(buf,lineterminator="\n")
    out.writerow(["height","corner_part","fine_part","reference","equal_average","coefficient_average"])
    out.writerows([[f"{x:.10f}" for x in row] for row in zip(y,c,f,u,*curves,strict=True)])
    return buf.getvalue()


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    target = HERE/"refinement.csv"
    result = table()
    response = HERE/"correction.csv"
    second = correction()
    if parser.parse_args().write:
        response.write_bytes(second.encode())
        target.write_bytes(result.encode())
    assert response.read_text(encoding="utf8") == second
    assert target.read_text(encoding="utf8") == result
