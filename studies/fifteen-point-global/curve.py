import numpy as np
from numpy import exp, pi

i, j = np.triu_indices(15, 1)
T = np.r_[np.arange(4) * pi / 2, np.arange(11) * 2 * pi / 11]


def solve(t):
    ang = T + np.r_[np.full(4, t), np.zeros(11)]
    w = exp(1j * ang)
    z = w * np.r_[np.full(4, 0.467), np.full(11, 1.133)]
    g = np.array([np.r_[1j * w[:4], np.zeros(11)], np.r_[np.zeros(4), 1j * w[4:]]])
    G = np.hstack((g.real, g.imag))
    P = G.T @ np.diag([1 / 4, 1 / 11]) @ G
    for _ in range(11):
        D = z[:, None] - z
        A = 1 / (D + np.eye(15)) ** 2
        A = np.diag(A.sum(0)) - A
        J = np.block([[A.real, -A.imag], [-A.imag, -A.real]]) + 7 * np.eye(30)
        f = 1 / (D.conj() + np.eye(15))
        f = f.sum(1) - 1 - 7 * z
        l = np.r_[f.real, f.imag]
        v = np.linalg.solve(
            np.block([[J, G.T], [G, np.zeros((2, 2))]]), np.r_[l, -G @ np.r_[z.real, z.imag]]
        )
        z += v[:15] + 1j * v[15:30]
        if np.max(abs(v[:30])) < 1e-15:
            break
    return z, v[30:], J, P, w


def stats(t):
    z, V, J, P, w = solve(t)
    H = J + 15 * P
    inv = np.linalg.inv(H)
    L = np.eye(15)[i] - np.eye(15)[j]
    R = np.hstack([L, 1j * L])
    d = abs(z[i] - z[j])
    M = R / d[:, None]
    lev = np.linalg.eigvalsh(
        np.array([np.vstack([q.real, q.imag]) @ inv @ np.vstack([q.real, q.imag]).T for q in M])
    )[:, -1]
    Wmax = max(np.linalg.eigvalsh((M.conj().T @ np.diag(lev) @ M).real))
    D = np.angle(w[4:]) - t
    est = np.r_[
        0.467 * w[:4], w[4:] * (1.133 + 0.033 * np.cos(4 * D) + 1j * 1.133 * 0.008 * np.sin(4 * D))
    ]
    print(
        t,
        "torque",
        V[0],
        "minH",
        min(np.linalg.eigvalsh(H)),
        "d",
        min(d),
        "lev",
        max(lev),
        "Wmax",
        Wmax,
        "err",
        np.linalg.norm(est - z),
        "err_g",
        np.linalg.norm(P @ np.r_[(est - z).real, (est - z).imag]),
        "F",
        np.log(d**2).sum() - 7 * sum(abs(z) ** 2),
    )
    if t == 0:
        print(z, lev, abs(est - z))


if __name__ == "__main__":
    for t in np.linspace(0, pi / 44, 7):
        stats(t)
