"""A supervised local displacement map in two-dimensional nonlinear shear.

Zero exterior data. The right-hand subdomain is linear and exactly condensed.
The left patch can be nonmatching. The fine-side trace is interpolated from
the right and the force is returned by the transpose. Arrays x and y are
orthogonal trace and free coordinates in the linear reference energy.
"""
from dataclasses import dataclass
from functools import lru_cache
from math import sqrt

import numpy as np
from numpy.linalg import norm, solve


@dataclass(frozen=True)
class Case:
    left: int
    right: int
    contrast: float
    beta: float


def mesh(n, left):
    h = 1/n
    points = np.array([(i*h - int(left), j*h)
                       for i in range(n+1) for j in range(n+1)])
    cells = []
    for i in range(n):
        for j in range(n):
            v = i*(n+1)+j
            cells.extend(((v, v+n+1, v+n+2), (v, v+n+2, v+1)))
    return points, np.asarray(cells)


def element_data(n, left, cols, contrast):
    points, cells = mesh(n, left)
    m = (n-1)**2
    trace = np.arange(1, n) + int(left)*n*(n+1)
    # Columns are trace first, then the strict interior of this patch.
    J = np.zeros((len(points), cols+m))
    for j, v in enumerate(trace, 1):
        J[v, :cols] = np.maximum(0, 1-abs(j*(cols+1)/n-np.arange(1, cols+1)))
    interior = (np.arange(1, n)[:, None]*(n+1)+np.arange(1, n)).ravel()
    J[interior, cols:] = np.eye(m)
    B = np.linalg.inv(np.concatenate((np.ones((len(cells), 3, 1)),
                                       points[cells]), axis=2))[:, 1:] @ J[cells]
    center = points[cells].mean(axis=1)
    # Left strip closest to the interface, lower half.
    stiff = (center[:, 0] > -.5) & (center[:, 1] < .5) & left
    w = np.where(stiff, contrast, 1.)/(2*n*n)
    A = np.einsum("j,jki,jkl->il", w, B, B, optimize=True)
    H = -solve(A[cols:, cols:], A[cols:, :cols])
    S = A[:cols, :cols]+A[:cols, cols:]@H
    return points, cells, J, B, w, A[cols:, cols:], H, S


class Patch:
    def __init__(self, case):
        self.case = case
        p = self.p = case.right-1
        self.left = element_data(case.left, True, p, case.contrast)
        self.right = element_data(case.right, False, p, 1.)
        _, _, _, B, w, A, H, S = self.left
        self.w = w
        self.b = case.beta*w
        ext = self.right[-1]
        U = self.U = np.linalg.cholesky(S+ext)
        V = self.V = np.linalg.cholesky(A)
        self.X = solve(U.T, np.eye(p))
        self.Y = solve(V.T, np.eye(len(V)))
        self.transfer = solve(U, H.T@V)
        self.compliance = U.T@solve(ext, U)
        self.lift = np.block([[self.X, np.zeros((p, len(A)))],
                              [H@self.X, self.Y]])
        self.Q = B@self.lift
        self.F = self.Q.reshape(-1, p+len(A))
        self.ext = self.X.T@ext@self.X
        a = self.F.T@(np.repeat(w, 2)[:, None]*self.F)
        a[:p, :p] += self.ext
        assert np.max(abs(a-np.eye(len(a)))) < 2.e-13

    def load(self, scale, mode):
        t = np.arange(1, self.p+1)/(self.p+1)
        v = (np.sin(np.pi*t)+(.25 if mode == 3 else .7)*np.sin(mode*np.pi*t))
        return solve(self.U, scale*v/(self.p+1))

    def residual(self, u, f, tangent=False):
        v = (self.F@u).reshape(-1, 2)
        t = self.b*(v*v).sum(axis=1)
        h = u+self.F.T@(t[:, None]*v).ravel()
        h[:self.p] -= f
        if not tangent:
            return h
        B = (v[:, None, :]@self.Q)[:, 0]
        J = (np.eye(len(u))+self.F.T@(np.repeat(t, 2)[:, None]*self.F)
             + B.T@((2*self.b)[:, None]*B))
        return h, J

    def minimize(self, x=None, f=None, y=None):
        """Damped Newton in full or fixed-trace coordinates, with residual check."""
        p = self.p
        first = 0 if x is None else p
        u = np.zeros(self.F.shape[1])
        if x is not None:
            u[:p] = x
        if y is not None:
            u[p:] = y
        f = np.zeros(p) if f is None else f
        evals = 0
        for it in range(75):
            h, H = self.residual(u, f, True)
            evals += 1
            r = h[first:]
            if norm(r) < 5.e-14*max(1., norm(h), norm(u)):
                return u, h, it, evals
            delta = solve(H[first:, first:], r)
            z = u.copy()
            for j in range(48):
                z[first:] = u[first:]-delta*2.**-j
                evals += 1
                if norm(self.residual(z, f)[first:]) < norm(r):
                    u = z.copy()
                    break
            else:
                raise ArithmeticError("line search failed")
        raise ArithmeticError("no equilibrated field")

    def fields(self, u):
        left, right = self.left, self.right
        a = self.lift@u
        d = a[:self.p]
        return left[2]@a, right[2]@np.r_[d, right[6]@d]

    def bare(self, h):
        return h[:self.p]-self.transfer@h[self.p:]

    def extent(self, u, h):
        v = (self.F@u).reshape(-1, 2)
        return np.sqrt((v*v).sum(axis=1))+norm(h)/np.sqrt(self.w)

    def cap(self, u, h):
        return 1+3*self.case.beta*max(self.extent(u, h))**2


class Readout:
    def __init__(self, patch, seed=3659, samples=48, width=24, radius=.24, ridge=1.e-7):
        self.patch = patch
        self.radius = radius
        self.ridge = ridge
        p = patch.p
        g = np.random.Generator(np.random.PCG64(seed))
        mode = np.arange(1, min(3, p)+1)
        t = np.arange(1, p+1)[:, None]/(p+1)
        basis = patch.U.T@np.sin(np.pi*t*mode)
        basis /= norm(basis, axis=0)
        inputs = g.normal(size=(samples, len(mode)))/mode
        X = inputs@basis.T
        X *= (radius*g.uniform(.2, 1., samples)/norm(X, axis=1))[:, None]
        self.X = X
        self.Y = Y = np.array([patch.minimize(x=x)[0][p:] for x in X])
        self.A = g.normal(size=(width, p))/(2*radius)
        W = self.features(X)
        self.B = np.linalg.lstsq(np.vstack((W, sqrt(ridge)*np.eye(width))),
                                 np.vstack((Y, np.zeros((width, Y.shape[1])))),
                                 rcond=None)[0]
        self.fit = norm(W@self.B-Y)/max(1.e-20, norm(Y))
        assert norm(W.T@(W@self.B-Y)+ridge*self.B) < 1.e-12

    def features(self, x):
        z = x@self.A.T
        return np.tanh(z)-z

    def predict(self, x):
        return np.concatenate((x, self.features(x)@self.B))

    def derivative(self, x):
        return -self.B.T@((np.tanh(self.A@x)**2)[:, None]*self.A)


@lru_cache(maxsize=32)
def fit(case, seed=3659):
    return Readout(Patch(case), seed)


LOADS = ((.5, 3), (1., 3), (2., 3), (2., 5), (3., 5))
CASES = tuple(Case(n, m, a, b) for n, m in ((6, 6), (8, 6), (10, 8))
              for a in (1., 4.) for b in (.025, .125))
STANDARD = ("FE-fixed", "FE-IQN", "FE-warm", "raw", "fixed", "Aitken", "IQN", "center", "protected")
TOL = 1.e-8
MAX = 120
MEMORY = 6
CUTOFF = 1.e-10
RELAX = .25


def iqn(x, d, past, first=RELAX):
    """Current-minus-history fit in the reference trace metric."""
    if not past:
        return first*d, 0
    X = np.column_stack([x-u for u, _ in past])
    V = np.column_stack([d-v for _, v in past])
    a, _, rank, _ = np.linalg.lstsq(V, d, rcond=CUTOFF)
    if rank == 0:
        return first*d, 0
    return X@a+(d-V@a), rank


def improve(patch, u, h, f, eps):
    """The certified algorithm, evaluated here in ordinary binary64."""
    M = patch.cap(u, h)
    q = M/(1+M)
    C = (M+1)/(2*M)
    D = (M-1)/(2*M)
    start = u.copy()
    extent = patch.extent(u, h)
    p = patch.p
    for j in range(5001):
        G, I = norm(h[:p]), norm(h[p:])
        rho = D*norm(h)
        done = C*G+rho <= eps
        if done or rho <= q*C*G:
            assert np.all(norm((patch.F@u).reshape(-1, 2), axis=1) <= extent+1.e-12)
            return u, h, M, C, q, rho, j, done
        prev = I
        u = np.concatenate([start[:p], u[p:]-2/(1+M)*h[p:]])
        h = patch.residual(u, f)
        assert norm(h[p:]) <= (M-1)/(M+1)*prev+2.e-13
    raise ArithmeticError("interior iteration budget exhausted")


def classical(model, f, method, tol=TOL, limit=MAX):
    """Evaluate the algorithm without access to the solution or diagnostic solves."""
    P = model.patch
    p = P.p
    x = np.zeros(p)
    past = []
    eps = tol*norm(f)
    omega = RELAX
    saved = None
    work = exact = predictions = interiors = tangents = 0
    for k in range(limit+1):
        if norm(x) > 50*norm(f):
            # All previous states, including the step which hit this guard, are retained.
            return
        M = C = q = rho = None
        j = rank = 0
        guard = method in ("protected", "center")
        if method.startswith("FE"):
            u, h, it, evals = P.minimize(x=x, f=f, y=saved)
            if method == "FE-warm":
                saved = u[p:]
            work += evals
            interiors += it
            tangents += it+1
            exact += 1
            r = h[:p]
        else:
            predictions += 1
            u = model.predict(x)
            h = P.residual(u, f)
            work += 1
            r = P.bare(h)
        d = P.compliance@r
        if guard:
            u, h, M, C, q, rho, j, done = improve(P, u, h, f, eps)
            work += j
            interiors += j
        else:
            done = norm(r) <= eps
        if done:
            action, step = "stop", 0*x
        elif k == limit:
            action, step = "limit", 0*x
        elif guard:
            # IQN proposes from the *unmodified* surrogate equation each time.
            proposal, rank = iqn(x, d, past)
            fallback = (1-q*q)*C*h[:p]
            accepted = norm(fallback-proposal)+(1-q*q)*rho <= q*norm(proposal)
            if accepted and method == "protected":
                action, step = "accept", proposal
            else:
                action, step = "fallback", fallback
        elif method == "raw":
            action, step = "raw", d
        elif method in ("fixed", "FE-fixed"):
            action, step = "fixed", RELAX*d
        elif method == "Aitken":
            action = "Aitken"
            if past:
                v = past[-1][1]
                delta = d-v
                if delta@delta > 0:
                    omega *= -(v@delta)/(delta@delta)
                else:
                    omega, action = RELAX, "reset"
            step = omega*d
        elif method in ("IQN", "FE-IQN", "FE-warm"):
            step, rank = iqn(x, d, past)
            action = "fit" if rank else "reset"
        else:
            raise ValueError(method)
        end = ("stop" if done else "limit" if k == limit else
               "guard" if norm(x-step) > 50*norm(f) else "continue")
        assert np.isfinite(step).all()
        yield dict(k=k, x=x, u=u, h=h, residual=r, step=step, status=end, action=action,
                   calls=work, exact=exact, predictions=predictions, tangents=tangents,
                   inner=j, interiors=interiors, rank=rank, M=M, C=C, rho=rho, q=q,
                   field=u-C*h if guard and done else u)
        if end != "continue":
            return
        past = (past+[(x, d)])[-MEMORY:]
        x = x-step


WARM = ("reset", "copy", "carry", "copy-fit", "carry-fit")
METHODS = STANDARD + WARM


def transferred(model, f, method, tol=TOL, limit=MAX, slope=1., bound=None):
    """Charge one assembly for every free correction and trace update.

    Reset uses the same tests as carry and restores the free prediction.
    Copy uses zero increments. The fit uses measured harmonic residuals
    at trace moves. Its proposal is tested even if the fit is rank deficient.
    """
    P = model.patch
    p = P.p
    x = np.zeros(p)
    eps = tol*norm(f)
    if bound is None:
        bound = norm(f)
    past = []
    use_net = not method.startswith("copy")
    prediction = model.predict(x)[p:] if use_net else np.zeros(len(P.V))
    y = prediction.copy()
    predictions = int(use_net)
    work = k = interiors = clipped = 0
    while True:
        u = np.r_[x, y]
        h = P.residual(u, f)
        work += 1
        G, I = norm(h[:p]), norm(h[p:])
        M = max(P.cap(u, h), 1+3*P.case.beta*max(norm((P.F[:, :p]@x).reshape(-1, 2), axis=1))**2)
        q, C, D = M/(1+M), (M+1)/(2*M), (M-1)/(2*M)
        rho = D*norm(h)
        done = norm(h) <= eps
        end = ("stop" if done else "limit" if k == limit or work == 10000 else "continue")
        action, rank, step, change = end, 0, 0*x, 0*y
        if end == "continue":
            if I <= G and rho <= q*C*G:
                fallback = (1-q*q)*C*h[:p]
                step, action = fallback, "fallback"
                if method.endswith("-fit"):
                    proposal, rank = iqn(x, h[:p], past, first=1.)
                    if norm(fallback-proposal)+(1-q*q)*rho <= q*norm(proposal):
                        step, action = proposal, "accept"
                    past = (past+[(x, h[:p])])[-MEMORY:]
                if use_net:
                    new = model.predict(x-step)[p:]
                    predictions += 1
                    if method == "reset":
                        change = new-y
                    else:
                        delta = new-prediction
                        if norm(delta) <= slope*norm(step) and norm(y+delta) <= max(bound, norm(y)):
                            change = delta
                        else:
                            clipped += 1
                    prediction = new
            else:
                action, change = "inner", -2/(1+M)*h[p:]
        yield dict(k=k, x=x, u=u, h=h, residual=h, step=step, status=end, action=action,
                   calls=work, exact=0, predictions=predictions, tangents=0, clipped=clipped,
                   inner=int(action == "inner"), interiors=interiors, rank=rank, M=M, C=C,
                   rho=rho, q=q, field=u)
        if end != "continue":
            return
        if action == "inner":
            interiors += 1
        else:
            k += 1
        x = x-step
        y = prediction.copy() if action != "inner" and method == "reset" else y+change


def solve_path(model, f, method, tol=TOL, limit=MAX):
    if method in STANDARD:
        return classical(model, f, method, tol, limit)
    if method in WARM:
        return transferred(model, f, method, tol, limit)
    raise ValueError(method)


def fast_summary(model, scale, mode, method):
    P = model.patch
    p = P.p
    f = P.load(scale, mode)
    solution = P.minimize(f=f)[0]
    states = list(solve_path(model, f, method))
    last = states[-1]
    err = norm(last["x"]-solution[:p])/norm(solution[:p])
    full = norm(last["field"]-solution)/norm(solution)
    accepted = sum(s["action"] == "accept" for s in states)
    return last["status"], last["k"], err, full, last["calls"], last["interiors"], accepted
