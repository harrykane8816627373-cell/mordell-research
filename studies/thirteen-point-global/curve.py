import numpy as np
from numpy import exp, pi

i, j = np.triu_indices(13, 1)
T = np.r_[pi / 4 + np.arange(4) * pi / 2, np.arange(9) * 2 * pi / 9]


def solve(t):
    ang = T + np.r_[np.full(4, t), np.zeros(9)]
    w = exp(1j * ang)
    z = w * np.r_[np.full(4, 0.504), np.full(9, 1.153)]
    g = np.array([np.r_[1j * w[:4], np.zeros(9)], np.r_[np.zeros(4), 1j * w[4:]]])
    G = np.hstack((g.real, g.imag))
    P = G.T @ np.diag([1 / 4, 1 / 9]) @ G
    for _ in range(10):
        D = z[:, None] - z
        A = 1 / (D + np.eye(13)) ** 2
        A = np.diag(A.sum(0)) - A
        J = np.block([[A.real, -A.imag], [-A.imag, -A.real]]) + 6 * np.eye(26)
        f = 1 / (D.conj() + np.eye(13))
        f = f.sum(1) - 1 - 6 * z
        l = np.r_[f.real, f.imag]
        v = np.linalg.solve(
            np.block([[J, G.T], [G, np.zeros((2, 2))]]), np.r_[l, -G @ np.r_[z.real, z.imag]]
        )
        z += v[:13] + 1j * v[13:26]
        if np.max(abs(v[:26])) < 1e-14:
            break
    return z, v[26:], J, P, w


def stats(t):
    z, V, J, P, w = solve(t)
    H = J + 15 * P
    inv = np.linalg.inv(H)
    L = np.eye(13)[i] - np.eye(13)[j]
    R = np.hstack([L, 1j * L])
    d = abs(z[i] - z[j])
    M = R / d[:, None]
    lev = np.linalg.eigvalsh(
        np.array([np.vstack([q.real, q.imag]) @ inv @ np.vstack([q.real, q.imag]).T for q in M])
    )[:, -1]
    Wmax = max(np.linalg.eigvalsh((M.conj().T @ np.diag(lev) @ M).real))
    D = np.angle(w[4:]) - t - pi / 4
    est = np.r_[
        0.504 * w[:4], w[4:] * (1.153 + 0.026 * np.cos(4 * D) + 1j * 1.153 * 0.014 * np.sin(4 * D))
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
        np.log(d**2).sum() - 6 * sum(abs(z) ** 2),
    )
    if t == 0:
        print(z, lev, abs(est - z))


if __name__ == "__main__":
    for t in np.linspace(0, pi / 36, 7):
        stats(t)
