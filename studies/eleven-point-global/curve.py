import numpy as np
from numpy import exp, pi

i, j = np.triu_indices(11, 1)
T = np.r_[np.arange(3) * 2 * pi / 3, np.arange(8) * pi / 4]


def solve(t):
    ang = T + np.r_[np.full(3, t), np.zeros(8)]
    w = exp(1j * ang)
    z = w * np.r_[np.full(3, 0.458), np.full(8, 1.138)]
    g = np.array([np.r_[1j * w[:3], np.zeros(8)], np.r_[np.zeros(3), 1j * w[3:]]])
    G = np.hstack((g.real, g.imag))
    P = G.T @ np.diag([1 / 3, 1 / 8]) @ G
    for _ in range(10):
        D = z[:, None] - z
        A = 1 / (D + np.eye(11)) ** 2
        A = np.diag(A.sum(0)) - A
        J = np.block([[A.real, -A.imag], [-A.imag, -A.real]]) + 5 * np.eye(22)
        f = 1 / (D.conj() + np.eye(11))
        f = f.sum(1) - 1 - 5 * z
        l = np.r_[f.real, f.imag]
        v = np.linalg.solve(
            np.block([[J, G.T], [G, np.zeros((2, 2))]]), np.r_[l, -G @ np.r_[z.real, z.imag]]
        )
        z += v[:11] + 1j * v[11:22]
        if np.max(abs(v[:22])) < 1e-14:
            break
    return z, v[22:], J, P, w


def stats(t):
    z, V, J, P, w = solve(t)
    H = J + 15 * P
    inv = np.linalg.inv(H)
    L = np.eye(11)[i] - np.eye(11)[j]
    R = np.hstack([L, 1j * L])
    d = abs(z[i] - z[j])
    M = R / d[:, None]
    lev = np.linalg.eigvalsh(
        np.array([np.vstack([q.real, q.imag]) @ inv @ np.vstack([q.real, q.imag]).T for q in M])
    )[:, -1]
    Wmax = max(np.linalg.eigvalsh((M.conj().T @ np.diag(lev) @ M).real))
    D = np.angle(w[3:]) - t
    est = np.r_[
        0.458 * w[:3], w[3:] * (1.138 + 0.041 * np.cos(3 * D) + 1j * 1.14 * 0.024 * np.sin(3 * D))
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
        np.log(d**2).sum() - 5 * sum(abs(z) ** 2),
    )
    if t == 0:
        print(z, lev, abs(est - z))


if __name__ == "__main__":
    for t in np.linspace(0, pi / 24, 7):
        stats(t)
