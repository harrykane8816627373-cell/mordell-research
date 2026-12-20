"""Optional high precision series generator for projected equilibria."""

from curve import solve
import sys

N = 7
import mpmath as m, json

m.mp.dps = 112
p = m.mpf(173) / 10000
u = [m.expjpi((2 * m.mpf(i) + int(n == N)) / n) for n in (N, 20 - N) for i in range(n)] + [m.mpc(1)]
v = [g * 1j * p * (1 if i < N else -1) for i, g in enumerate(u)]
q = [m.mpc(z / g) for z, g in zip(solve(float(m.pi) / 7, N)[0], u)]
edge = [(i, j) for i in range(21) for j in range(i)]


def vec(f, a, b):
    return m.matrix([z.real for z in f] + [-z.imag for z in f] + [a, b])


def unpack(c):
    return [m.mpc(c[i], c[21 + i]) for i in range(21)]


def lin(q):
    A = m.matrix(44, 44)
    for i in range(42):
        A[i, i] = m.mpf(20) / 2
    for i in range(20):
        g = 42 + (i >= N)
        A[21 + i, g] = A[g, 21 + i] = 1
    for i, j in edge:
        d = u[i] * q[i] - u[j] * q[j]
        for a, sign in [(i, 1), (j, -1)]:
            for b, s in [(i, 1), (j, -1)]:
                f = sign * s * u[a] * u[b] / d**2
                A[a, b] += f.real
                A[21 + a, 21 + b] -= f.real
                A[a, 21 + b] -= f.imag
                A[21 + a, b] -= f.imag
    return A


for iteration in range(4):
    f = [-m.mpf(20) / 2 * m.conj(z) for z in q]
    for i, j in edge:
        d = u[i] * q[i] - u[j] * q[j]
        f[i] += u[i] / d
        f[j] -= u[j] / d
    c = m.lu_solve(lin(q), vec(f, -sum(q[:N]).imag, -sum(q[N:20]).imag))
    print(iteration, float(m.norm(c)), flush=True)
    q = [a + b for a, b in zip(q, unpack(c))]
A = lin(q) ** -1
Q = [q]
Tor = [[m.mpf(0)] * 2]
D = [[u[i] * q[i] - u[j] * q[j]] for i, j in edge]
B = [[1 / d[0]] for d in D]
for k in range(1, 101):
    f = [m.mpc(0)] * 21
    for (i, j), d, b in zip(edge, D, B):
        d.append(v[i] * Q[-1][i] - v[j] * Q[-1][j])
        h = -b[0] * sum(d[l] * b[k - l] for l in range(1, k + 1))
        f[i] += u[i] * h + v[i] * b[-1]
        f[j] -= u[j] * h + v[j] * b[-1]
        b.append(h)
    c = A * vec(f, 0, 0)
    q = unpack(c)
    Q.append(q)
    Tor.append([c[42], c[43]])
    for (i, j), d, b in zip(edge, D, B):
        h = u[i] * q[i] - u[j] * q[j]
        d[-1] += h
        b[-1] -= h * b[0] ** 2
    if k % 5 == 0 or k < 4:
        print(k, float(m.norm(c)), float(c[42]), float(max(abs(b[-1]) for b in B)), flush=True)


def pair(z):
    return [int(m.nint(a * 2**280)) for a in [z.real, z.imag]]


with open("path-generated.json", "w") as f:
    json.dump(
        dict(Q=[[pair(z) for z in r] for r in Q], T=[[pair(z)[0] for z in r] for r in Tor]), f
    )
