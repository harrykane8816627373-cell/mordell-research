"""Optional high precision series generator for projected equilibria."""

from curve import solve
import mpmath as m, json

m.mp.dps = 112
p = m.mpf(29) / 1000
u = [(-1 if n==5 else 1)*m.expjpi(2 * m.mpf(i) / n) for n in (5, 11) for i in range(n)] + [m.mpc(1)]
v = [g * 1j * p * (1 if i < 5 else -1) for i, g in enumerate(u)]
q = [m.mpc(z / g) for z, g in zip(solve(0)[0], u)]
edge = [(i, j) for i in range(17) for j in range(i)]


def vec(f, a, b):
    return m.matrix([z.real for z in f] + [-z.imag for z in f] + [a, b])


def unpack(c):
    return [m.mpc(c[i], c[17 + i]) for i in range(17)]


def lin(q):
    A = m.matrix(36, 36)
    for i in range(34):
        A[i, i] = 8
    for i in range(16):
        g = 34 + (i >= 5)
        A[17 + i, g] = A[g, 17 + i] = 1
    for i, j in edge:
        d = u[i] * q[i] - u[j] * q[j]
        for a, sign in [(i, 1), (j, -1)]:
            for b, s in [(i, 1), (j, -1)]:
                f = sign * s * u[a] * u[b] / d**2
                A[a, b] += f.real
                A[17 + a, 17 + b] -= f.real
                A[a, 17 + b] -= f.imag
                A[17 + a, b] -= f.imag
    return A


for iteration in range(4):
    f = [-8 * m.conj(z) for z in q]
    for i, j in edge:
        d = u[i] * q[i] - u[j] * q[j]
        f[i] += u[i] / d
        f[j] -= u[j] / d
    c = m.lu_solve(lin(q), vec(f, -sum(q[:5]).imag, -sum(q[5:16]).imag))
    print(iteration, float(m.norm(c)), flush=True)
    q = [a + b for a, b in zip(q, unpack(c))]
A = lin(q) ** -1
Q = [q]
Tor = [[m.mpf(0)] * 2]
D = [[u[i] * q[i] - u[j] * q[j]] for i, j in edge]
B = [[1 / d[0]] for d in D]
for k in range(1, 101):
    f = [m.mpc(0)] * 17
    for (i, j), d, b in zip(edge, D, B):
        d.append(v[i] * Q[-1][i] - v[j] * Q[-1][j])
        h = -b[0] * sum(d[l] * b[k - l] for l in range(1, k + 1))
        f[i] += u[i] * h + v[i] * b[-1]
        f[j] -= u[j] * h + v[j] * b[-1]
        b.append(h)
    c = A * vec(f, 0, 0)
    q = unpack(c)
    Q.append(q)
    Tor.append([c[34], c[35]])
    for (i, j), d, b in zip(edge, D, B):
        h = u[i] * q[i] - u[j] * q[j]
        d[-1] += h
        b[-1] -= h * b[0] ** 2
    if k % 5 == 0 or k < 4:
        print(k, float(m.norm(c)), float(c[34]), float(max(abs(b[-1]) for b in B)), flush=True)


def pair(z):
    return [int(m.nint(a * 2**280)) for a in [z.real, z.imag]]


with open("path-generated.json", "w") as f:
    json.dump(dict(Q=[[pair(z) for z in r] for r in Q], T=[[pair(z)[0] for z in r] for r in Tor]), f)
