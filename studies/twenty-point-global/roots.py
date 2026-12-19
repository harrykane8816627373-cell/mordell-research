"""Optional high-precision discovery. The roots are verified independently."""

import json
import sys
from pathlib import Path
import mpmath as mp
from curve import solve, pi

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "validated-maxima"))
from discover import force_jacobian, rounded, matrix_numbers


def find(t, k):
    h = 19 - k
    z = solve(t, k)[0]
    z = [*z[k:19], *z[:k], z[19]]
    order = [*(-j % h for j in range(h)), *(h + ((-j - int(t != 0)) % k) for j in range(k)), 19]
    seed = [[int(a.real * 10**13), int(a.imag * 10**13)] for a in z]
    s = [mp.mpc(a, b) / 10**13 for a, b in seed]
    z = [(s[i] + mp.conj(s[j])) / 2 for i, j in enumerate(order)]
    full = [a for w in z for a in (w.real, w.imag)]
    x = mp.matrix(full[:1] + full[2:])
    for k in range(25):
        f, J = force_jacobian(x, 20)
        if mp.norm(f) < mp.mpf(2) ** -370:
            break
        x -= mp.lu_solve(J, f)
    else:
        raise ArithmeticError("Newton iteration")
    zz = list(x)
    zz.insert(1, mp.mpf(0))
    zz = [mp.mpc(*zz[i : i + 2]) for i in range(0, 40, 2)]
    p = mp.fprod(abs(z - w) ** 2 for i, z in enumerate(zz) for w in zz[:i])
    print(mp.nstr(p, 100), mp.nstr(mp.log(p), 63), flush=True)
    mid = [rounded(a, 256) for a in x]
    f, J = force_jacobian(mp.matrix([mp.mpf(a) / 2**256 for a in mid]), 20)
    row = dict(n=20, center_numerators=mid, inverse_numerators=matrix_numbers(mp.inverse(J)))
    try:
        L = mp.cholesky(-J)
    except ValueError:
        eig, vec = mp.eigsy(J)
        if eig[38] <= 0:
            raise ArithmeticError("no positive direction")
        v = vec[:, 38]
        row.update(
            classification="unstable_stationary_orbit",
            positive_vector_numerators=[rounded(a, 192) for a in v],
        )
    else:
        row.update(
            classification="strict_local_maximum_mod_rotation",
            whitener_numerators=matrix_numbers(mp.inverse(L.T)),
        )
    print(row["classification"], "Newton steps", k)
    return row


if __name__ == "__main__":
    result = dict(
        center_exponent=256,
        radius_exponent=80,
        matrix_exponent=192,
        arithmetic_precision=384,
        rows=[find(pi / 6, 6), find(0, 6), find(0, 7)],
    )
    Path("roots-generated.json").write_bytes((json.dumps(result, indent=2) + "\n").encode())
