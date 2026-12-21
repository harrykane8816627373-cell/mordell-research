"""Floating-point projected equilibria for the relative phase."""

import numpy as np
from numpy import exp, pi


def solve(t, k=8):
    h = 22 - k
    T = np.r_[np.arange(k) * 2 * pi / k, np.arange(h) * 2 * pi / h, 0.0]
    ang = T + np.r_[np.full(k, t), np.zeros(h + 1)]
    w = exp(1j * ang)
    w[-1] = 0.0
    z = w * np.r_[np.full(k, np.sqrt((k + 1) / 22)), np.full(h, np.sqrt((46 - h - 1) / 22)), 0.0]
    g = np.array([np.r_[1j * w[:k], np.zeros(h + 1)], np.r_[np.zeros(k), 1j * w[k:]]])
    G = np.hstack((g.real, g.imag))
    P = G.T @ np.diag([1 / k, 1 / h]) @ G
    for _ in range(11):
        D = z[:, None] - z
        A = 1 / (D + np.eye(23)) ** 2
        A = np.diag(A.sum(0)) - A
        J = np.block([[A.real, -A.imag], [-A.imag, -A.real]]) + 11.0 * np.eye(46)
        f = 1 / (D.conj() + np.eye(23))
        f = f.sum(1) - 1 - 11.0 * z
        l = np.r_[f.real, f.imag]
        v = np.linalg.solve(
            np.block([[J, G.T], [G, np.zeros((2, 2))]]), np.r_[l, -G @ np.r_[z.real, z.imag]]
        )
        z += v[:23] + 1j * v[23:46]
        if np.max(abs(v[:46])) < 1e-23:
            break
    return z, v[46:], J, P, w
