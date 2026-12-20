"""Floating-point projected equilibria for the relative phase."""

import numpy as np
from numpy import exp, pi


def solve(t, k=7):
    h = 20 - k
    T = np.r_[np.arange(k) * 2 * pi / k, np.arange(h) * 2 * pi / h, 0.0]
    ang = T + np.r_[np.full(k, t), np.zeros(h + 1)]
    w = exp(1j * ang)
    w[-1] = 0.0
    z = w * np.r_[np.full(k, np.sqrt((k + 1) / 20)), np.full(h, np.sqrt((42 - h - 1) / 20)), 0.0]
    g = np.array([np.r_[1j * w[:k], np.zeros(h + 1)], np.r_[np.zeros(k), 1j * w[k:]]])
    G = np.hstack((g.real, g.imag))
    P = G.T @ np.diag([1 / k, 1 / h]) @ G
    for _ in range(11):
        D = z[:, None] - z
        A = 1 / (D + np.eye(21)) ** 2
        A = np.diag(A.sum(0)) - A
        J = np.block([[A.real, -A.imag], [-A.imag, -A.real]]) + 10.0 * np.eye(42)
        f = 1 / (D.conj() + np.eye(21))
        f = f.sum(1) - 1 - 10.0 * z
        l = np.r_[f.real, f.imag]
        v = np.linalg.solve(
            np.block([[J, G.T], [G, np.zeros((2, 2))]]), np.r_[l, -G @ np.r_[z.real, z.imag]]
        )
        z += v[:21] + 1j * v[21:42]
        if np.max(abs(v[:42])) < 1e-21:
            break
    return z, v[42:], J, P, w
