"""Optional high-precision discovery. The two roots are verified independently."""
import json
import sys
from pathlib import Path
import mpmath as mp
from curve import solve, pi

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "validated-maxima"))
from discover import force_jacobian, rounded, matrix_numbers


def find(t):
    z = solve(t)[0]
    # Outer vertex 0 is the positive real reference for both branches.
    z = [*z[6:17], *z[:6], z[17]]
    # Reflection conjugates the paired vertices in each polygon.
    middle = [11, *range(16,11,-1)] if t == 0 else list(range(16,10,-1))
    order = [0, *range(10,0,-1), *middle, 17]
    seed = [[int(a.real*10**13), int(a.imag*10**13)] for a in z]
    s = [mp.mpc(a,b)/10**13 for a,b in seed]
    z = [(s[i]+mp.conj(s[j]))/2 for i,j in enumerate(order)]
    full = [a for w in z for a in (w.real, w.imag)]
    x = mp.matrix(full[:1] + full[2:])
    for k in range(25):
        f,J = force_jacobian(x,18)
        if mp.norm(f) < mp.mpf(2)**-370:
            break
        x -= mp.lu_solve(J,f)
    else:
        raise ArithmeticError("Newton iteration")
    mid = [rounded(a,256) for a in x]
    f,J = force_jacobian(mp.matrix([mp.mpf(a)/2**256 for a in mid]),18)
    row = dict(n=18, center_numerators=mid, inverse_numerators=matrix_numbers(mp.inverse(J)))
    try:
        L = mp.cholesky(-J)
    except ValueError:
        eig, vec = mp.eigsy(J)
        if eig[34] <= 0:
            raise ArithmeticError("no positive direction")
        v = vec[:,34]
        row.update(classification="unstable_stationary_orbit",
                   positive_vector_numerators=[rounded(a,192) for a in v])
    else:
        row.update(classification="strict_local_maximum_mod_rotation",
                   whitener_numerators=matrix_numbers(mp.inverse(L.T)))
    print(row["classification"], "Newton steps", k)
    return row


if __name__ == "__main__":
    result = dict(center_exponent=256, radius_exponent=80, matrix_exponent=192,
                  arithmetic_precision=384, rows=[find(0), find(pi/6)])
    Path("roots-generated.json").write_bytes((json.dumps(result, indent=2)+"\n").encode())
