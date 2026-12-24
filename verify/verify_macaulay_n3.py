#!/usr/bin/env python3
"""
Exact pure-stdlib verifier for the n = 3 proof of `conj:first_variables_enough`
in Kling-Lundqvist-Mohammadi-Orth, arXiv:2612.36742v1 (Dec 22, 2026).

Zero external dependencies: exact `Fraction` arithmetic and fraction-free
Bareiss integer determinants (no NumPy, no modular shortcuts for determinants).

Checks:
  1. phi_U strict lower-unitriangularity in descending degrevlex for n=3, D=1..6,
     LM invariance under phi_U and phi_D, and exact composition
     phi_U(phi_D(phi_L(f))) = phi_{LDU}(f) over Q (D=1..6).
  2. Non-generic L_ng = [[1,0,0],[0,1,0],[1,0,1]] sharp LDU vs UDL test at
     n=3, degs=(2,2,2), D=2:
       in(phi_{L_ng D U}(I0)) = in(phi_{L_ng}(I0)) != in(phi_{U D L_ng}(I0)).
  3. Exact L=I_3 bijection beta_D -> (I0)_D and permutation-matrix parity
     (|det| = 1) for all n=3 tuples 2 <= d1 <= d2 <= d3 <= 5 and all D.
  4. Exact integer Z-determinant nonvanishing det([alpha_D|beta_D]) != 0 at
     L = [[1,0,0],[1,1,0],[2,3,1]] for ALL n=3 tuples
     2 <= d1 <= d2 <= d3 <= 5 and all D in [d1, d1+d2+d3-2].
  5. Positive control / sharpness at ex:not (n=4, degs=(3,3,3,3), D=4):
     exact det([alpha_4|beta_4]) == 0 for lower-unitriangular powers of
     linear forms, and exact non-zero determinant after replacing row
     x2^2 x3^2 by x1 x3^3 (and a second independent test matrix).
  6. Hypothesis necessity: upper-triangular powers of linear forms phi_U(I0)
     give exact det == 0 at n=3, degs=(2,2,2), D=2.
  7. Four Red-Beam planted-error calibration tests proving the detectors
     reject broken instances.
"""

from fractions import Fraction
import sys


# ---------------------------------------------------------------------------
# Monomials and degrevlex order (x_1 > x_2 > ... > x_n)
# ---------------------------------------------------------------------------

def monomials_of_degree(n, deg):
    if deg < 0:
        return []
    if n == 1:
        return [(deg,)]
    out = []
    for a in range(deg, -1, -1):
        for tail in monomials_of_degree(n - 1, deg - a):
            out.append((a,) + tail)
    return out


def grevlex_gt(a, b):
    """x^a > x^b in degrevlex with x_1 > ... > x_n."""
    sa, sb = sum(a), sum(b)
    if sa != sb:
        return sa > sb
    for ai, bi in zip(reversed(a), reversed(b)):
        if ai != bi:
            return ai < bi
    return False


def sort_desc(monos):
    return sorted(monos, key=lambda e: (-sum(e), tuple(reversed(e))))


def check_order(monos):
    s = sort_desc(monos)
    for i in range(len(s) - 1):
        assert grevlex_gt(s[i], s[i + 1]), (s[i], s[i + 1])
    return s


# ---------------------------------------------------------------------------
# Exact polynomial arithmetic over Q / Z
# ---------------------------------------------------------------------------

def poly_add(p, q):
    out = dict(p)
    for k, v in q.items():
        nv = out.get(k, 0) + v
        if nv == 0:
            out.pop(k, None)
        else:
            out[k] = nv
    return out


def poly_mul(p, q):
    out = {}
    for e1, c1 in p.items():
        for e2, c2 in q.items():
            e = tuple(x + y for x, y in zip(e1, e2))
            nv = out.get(e, 0) + c1 * c2
            if nv == 0:
                out.pop(e, None)
            else:
                out[e] = nv
    return out


def poly_pow(p, exp, n):
    res = {(0,) * n: 1}
    base = dict(p)
    e = exp
    while e > 0:
        if e & 1:
            res = poly_mul(res, base)
        e >>= 1
        if e:
            base = poly_mul(base, base)
    return res


def linear_form(row):
    n = len(row)
    out = {}
    for j, c in enumerate(row):
        if c != 0:
            e = [0] * n
            e[j] = 1
            out[tuple(e)] = c
    return out


def mul_by_monomial(p, shift):
    return {tuple(e[t] + shift[t] for t in range(len(shift))): c
            for e, c in p.items()}


def apply_phi(M, poly):
    """phi_M(f)(x) = f(Mx), (Mx)_i = sum_j M[i][j] x_j."""
    n = len(M)
    rows = [linear_form(M[i]) for i in range(n)]
    out = {}
    for exp, coeff in poly.items():
        term = {(0,) * n: coeff}
        for i, power in enumerate(exp):
            if power:
                term = poly_mul(term, poly_pow(rows[i], power, n))
        out = poly_add(out, term)
    return out


def leading_monomial(poly):
    assert poly, "zero polynomial has no leading monomial"
    best = None
    for m in poly:
        if best is None or grevlex_gt(m, best):
            best = m
    return best


def mat_mul(A, B):
    n = len(A)
    return [[sum(A[i][k] * B[k][j] for k in range(n)) for j in range(n)]
            for i in range(n)]


# ---------------------------------------------------------------------------
# Fraction-free Bareiss determinant over Z
# ---------------------------------------------------------------------------

def det_exact_int(matrix):
    n = len(matrix)
    if n == 0:
        return 1
    M = [[int(x) for x in row] for row in matrix]
    sign = 1
    prev = 1
    for k in range(n - 1):
        if M[k][k] == 0:
            sw = None
            for r in range(k + 1, n):
                if M[r][k] != 0:
                    sw = r
                    break
            if sw is None:
                return 0
            M[k], M[sw] = M[sw], M[k]
            sign = -sign
        pivot = M[k][k]
        rowk = M[k]
        for i in range(k + 1, n):
            rowi = M[i]
            aik = rowi[k]
            for j in range(k + 1, n):
                num = rowi[j] * pivot - aik * rowk[j]
                rowi[j] = num // prev
            rowi[k] = 0
        prev = pivot
    return sign * M[n - 1][n - 1]


# ---------------------------------------------------------------------------
# Almost reverse lexicographic J_d, alpha_D, beta_D
# ---------------------------------------------------------------------------

def ci_hilbert_function(degs, max_d):
    hf = [1] + [0] * max_d
    for di in degs:
        nh = [0] * (max_d + 1)
        for k in range(max_d + 1):
            if hf[k]:
                for a in range(di):
                    if k + a <= max_d:
                        nh[k + a] += hf[k]
        hf = nh
    return hf


def build_almost_revlex(n, degs, max_d):
    hf = ci_hilbert_function(degs, max_d)
    min_gens = []
    alpha = {}
    for d in range(max_d + 1):
        monos = check_order(monomials_of_degree(n, d))
        in_ideal = set()
        for m in monos:
            if any(all(m[i] >= g[i] for i in range(n)) for g in min_gens):
                in_ideal.add(m)
        target = len(monos) - hf[d]
        need = target - len(in_ideal)
        assert need >= 0, (degs, d, target, len(in_ideal))
        added = 0
        for m in monos:
            if need > 0 and m not in in_ideal:
                min_gens.append(m)
                in_ideal.add(m)
                added += 1
                if added == need:
                    break
        assert added == need, (degs, d, added, need)
        for g in min_gens:
            if sum(g) == d:
                for m in monos:
                    if grevlex_gt(m, g):
                        assert m in in_ideal, (degs, d, m, g)
        alpha[d] = [m for m in monos if m in in_ideal]
    return alpha, min_gens


def beta_columns(n, degs, D):
    cols = []
    for i, di in enumerate(degs):
        if D < di:
            continue
        for m in check_order(monomials_of_degree(n, D - di)):
            if all(m[j] < degs[j] for j in range(i)):
                cols.append((i, m))
    return cols


def build_submatrix(rows_monos, betas, polys):
    row_idx = {m: r for r, m in enumerate(rows_monos)}
    k = len(rows_monos)
    assert k == len(betas), (k, len(betas))
    M = [[0] * k for _ in range(k)]
    for c, (i, shift) in enumerate(betas):
        for exp, coeff in polys[i].items():
            e = tuple(exp[t] + shift[t] for t in range(len(shift)))
            r = row_idx.get(e)
            if r is not None:
                M[r][c] += coeff
    return M


def monomial_ideal_basis_degree(polys, degs, D, n):
    out = []
    for i, di in enumerate(degs):
        if D < di:
            continue
        for shift in monomials_of_degree(n, D - di):
            if polys[i]:
                out.append(mul_by_monomial(polys[i], shift))
    return out


def initial_monomials_of_span(polys_degree, n, D):
    """Leading monomials of the vector space spanned by homogeneous polys."""
    monos = sort_desc(monomials_of_degree(n, D))
    idx = {m: i for i, m in enumerate(monos)}
    rows = []
    for p in polys_degree:
        row = [Fraction(0)] * len(monos)
        for m, c in p.items():
            row[idx[m]] += Fraction(c)
        if any(x != 0 for x in row):
            rows.append(row)
    pivots = []
    r = 0
    for c in range(len(monos)):
        if r >= len(rows):
            break
        piv = None
        for i in range(r, len(rows)):
            if rows[i][c] != 0:
                piv = i
                break
        if piv is None:
            continue
        rows[r], rows[piv] = rows[piv], rows[r]
        pv = rows[r][c]
        rows[r] = [x / pv for x in rows[r]]
        for i in range(len(rows)):
            if i != r and rows[i][c] != 0:
                f = rows[i][c]
                rows[i] = [rows[i][j] - f * rows[r][j]
                           for j in range(len(monos))]
        pivots.append(monos[c])
        r += 1
    return tuple(pivots)


def initial_ideal_degree(polys, degs, D, n):
    return initial_monomials_of_span(
        monomial_ideal_basis_degree(polys, degs, D, n), n, D)


# ---------------------------------------------------------------------------
# Test 1: phi_U lower-unitriangularity and LDU composition over Q
# ---------------------------------------------------------------------------

def check_phi_U_and_ldu():
    U = [[Fraction(1), Fraction(3, 2), Fraction(-5, 7)],
         [Fraction(0), Fraction(1), Fraction(11, 4)],
         [Fraction(0), Fraction(0), Fraction(1)]]
    L = [[Fraction(1), Fraction(0), Fraction(0)],
         [Fraction(2, 3), Fraction(1), Fraction(0)],
         [Fraction(-7, 5), Fraction(4, 9), Fraction(1)]]
    Dm = [[Fraction(2), Fraction(0), Fraction(0)],
          [Fraction(0), Fraction(-3, 5), Fraction(0)],
          [Fraction(0), Fraction(0), Fraction(7, 2)]]
    M = mat_mul(mat_mul(L, Dm), U)
    cases = 0
    for D in range(1, 7):
        monos = check_order(monomials_of_degree(3, D))
        idx = {m: i for i, m in enumerate(monos)}
        for j, m in enumerate(monos):
            img = apply_phi(U, {m: Fraction(1)})
            assert img.get(m, 0) == 1, (m, "diagonal not 1")
            for m2, coeff in img.items():
                if m2 != m and coeff != 0:
                    assert idx[m2] > j, (m, m2, "above diagonal")
                    assert grevlex_gt(m, m2), (m, m2, "not strictly smaller")
        f = {}
        for j, m in enumerate(monos):
            val = (1 + (5 * m[0] + 3 * m[1] + 2 * m[2] + j)) % 11
            f[m] = Fraction(val if val != 0 else 1, 1 + (j % 3))
        lhs = apply_phi(U, apply_phi(Dm, apply_phi(L, f)))
        rhs = apply_phi(M, f)
        assert lhs == rhs, ("composition mismatch at D", D)
        assert leading_monomial(apply_phi(U, f)) == leading_monomial(f)
        assert leading_monomial(apply_phi(Dm, f)) == leading_monomial(f)
        cases += 1
    return cases


# ---------------------------------------------------------------------------
# Test 2: non-generic L_ng LDU vs UDL discrimination
# ---------------------------------------------------------------------------

def ldu_case_data(L, Dm, U, degs, D):
    n = len(degs)
    polys_L = [poly_pow(linear_form(L[i]), degs[i], n) for i in range(n)]
    M1 = mat_mul(mat_mul(L, Dm), U)
    M2 = mat_mul(mat_mul(U, Dm), L)
    polys_M1 = [poly_pow(linear_form(M1[i]), degs[i], n) for i in range(n)]
    polys_M2 = [poly_pow(linear_form(M2[i]), degs[i], n) for i in range(n)]
    piv_L = initial_ideal_degree(polys_L, degs, D, n)
    piv_M1 = initial_ideal_degree(polys_M1, degs, D, n)
    piv_M2 = initial_ideal_degree(polys_M2, degs, D, n)
    return piv_L, piv_M1, piv_M2


def assert_ldu_discrimination(piv_L, piv_M1, piv_M2, alpha_D):
    assert piv_M1 == piv_L, (piv_M1, piv_L)
    assert piv_M2 != piv_L, (piv_M2, piv_L)
    assert set(piv_M2) == set(alpha_D), (piv_M2, alpha_D)


def check_nongeneric_ldu():
    Lng = [[1, 0, 0], [0, 1, 0], [1, 0, 1]]
    Dm = [[2, 0, 0], [0, 3, 0], [0, 0, 5]]
    U = [[1, 2, 7], [0, 1, 3], [0, 0, 1]]
    degs = (2, 2, 2)
    D = 2
    alpha_all, _ = build_almost_revlex(3, degs, 2)
    alpha_D = alpha_all[D]
    piv_L, piv_M1, piv_M2 = ldu_case_data(Lng, Dm, U, degs, D)
    assert_ldu_discrimination(piv_L, piv_M1, piv_M2, alpha_D)
    expected_L = {(2, 0, 0), (0, 2, 0), (1, 0, 1)}
    assert set(piv_L) == expected_L, piv_L
    assert set(alpha_D) == {(2, 0, 0), (1, 1, 0), (0, 2, 0)}
    return piv_L, piv_M1, piv_M2


# ---------------------------------------------------------------------------
# Test 3: exact L = I_3 bijection for beta_D
# ---------------------------------------------------------------------------

def check_beta_bijection_I3():
    tuples = []
    for d3 in range(2, 6):
        for d2 in range(2, d3 + 1):
            for d1 in range(2, d2 + 1):
                tuples.append((d1, d2, d3))
    pairs = 0
    det_pairs = 0
    for degs in tuples:
        maxD = sum(d - 1 for d in degs) + 1
        alpha_all, _ = build_almost_revlex(3, degs, maxD)
        I0_polys = [{(degs[0], 0, 0): 1},
                    {(0, degs[1], 0): 1},
                    {(0, 0, degs[2]): 1}]
        for D in range(degs[0], maxD + 1):
            betas = beta_columns(3, degs, D)
            alphas = alpha_all[D]
            I0_monos = sorted(
                (m for m in monomials_of_degree(3, D)
                 if any(m[i] >= degs[i] for i in range(3))),
                key=lambda e: (-sum(e), tuple(reversed(e))))
            images = []
            for i, shift in betas:
                e = list(shift)
                e[i] += degs[i]
                images.append(tuple(e))
            assert len(images) == len(set(images)), ("not injective", degs, D)
            assert set(images) == set(I0_monos), ("not surjective", degs, D)
            assert len(betas) == len(alphas) == len(I0_monos)
            row_idx = {m: r for r, m in enumerate(I0_monos)}
            perm = [row_idx[img] for img in images]
            assert sorted(perm) == list(range(len(perm)))
            inv = sum(1 for a in range(len(perm))
                      for b in range(a + 1, len(perm)) if perm[a] > perm[b])
            sign = -1 if inv % 2 else 1
            assert abs(sign) == 1
            if len(betas) <= 15:
                M = build_submatrix(I0_monos, betas, I0_polys)
                dv = det_exact_int(M)
                assert dv == sign, (degs, D, dv, sign)
                det_pairs += 1
            pairs += 1
    return pairs, det_pairs


# ---------------------------------------------------------------------------
# Test 4: exact Z determinant nonvanishing at L = [[1,0,0],[1,1,0],[2,3,1]]
# ---------------------------------------------------------------------------

L_SPEC = [[1, 0, 0], [1, 1, 0], [2, 3, 1]]


def exact_submatrix_det_at_L(degs, D, L=None):
    if L is None:
        L = L_SPEC
    n = len(degs)
    maxD = sum(d - 1 for d in degs) + 1
    alpha_all, _ = build_almost_revlex(n, degs, maxD)
    alphas = alpha_all[D]
    betas = beta_columns(n, degs, D)
    polys = [poly_pow(linear_form(L[i]), degs[i], n) for i in range(n)]
    M = build_submatrix(alphas, betas, polys)
    return det_exact_int(M), len(alphas)


def check_exact_Z_det_all_small():
    total = 0
    max_size = 0
    samples = []
    for d3 in range(2, 6):
        for d2 in range(2, d3 + 1):
            for d1 in range(2, d2 + 1):
                degs = (d1, d2, d3)
                maxD = d1 + d2 + d3 - 2
                for D in range(d1, maxD + 1):
                    dv, sz = exact_submatrix_det_at_L(degs, D, L_SPEC)
                    assert dv != 0, ("ZERO EXACT DET", degs, D)
                    total += 1
                    if sz > max_size:
                        max_size = sz
                    if len(samples) < 3:
                        samples.append((degs, D, sz, dv))
    return total, max_size, samples


# ---------------------------------------------------------------------------
# Test 5: ex:not (n=4, degs=(3,3,3,3), D=4) sharpness
# ---------------------------------------------------------------------------

def ex_not_data(L4, replace_row=True):
    n = 4
    degs = (3, 3, 3, 3)
    D = 4
    alpha_all, _ = build_almost_revlex(n, degs, D)
    alphas = alpha_all[D]
    betas = beta_columns(n, degs, D)
    assert len(alphas) == 16 and len(betas) == 16
    assert (0, 2, 2, 0) in alphas and (1, 0, 3, 0) not in alphas
    if replace_row:
        alphas = sort_desc(
            [m for m in alphas if m != (0, 2, 2, 0)] + [(1, 0, 3, 0)])
    polys = [poly_pow(linear_form(L4[i]), 3, n) for i in range(n)]
    M = build_submatrix(alphas, betas, polys)
    return det_exact_int(M)


def check_ex_not():
    L4a = [[1, 0, 0, 0],
           [1, 1, 0, 0],
           [2, 3, 1, 0],
           [5, 7, 11, 1]]
    L4b = [[1, 0, 0, 0],
           [2, 1, 0, 0],
           [1, 5, 1, 0],
           [3, 2, 7, 1]]
    det_a = ex_not_data(L4a, replace_row=False)
    rep_a = ex_not_data(L4a, replace_row=True)
    det_b = ex_not_data(L4b, replace_row=False)
    rep_b = ex_not_data(L4b, replace_row=True)
    assert det_a == 0 and det_b == 0
    assert rep_a != 0 and rep_b != 0
    return det_a, rep_a, det_b, rep_b


# ---------------------------------------------------------------------------
# Test 6: upper-triangular hypothesis fails
# ---------------------------------------------------------------------------

def check_upper_triangular_fails():
    U3 = [[1, 2, 3], [0, 1, 5], [0, 0, 1]]
    dv, sz = exact_submatrix_det_at_L((2, 2, 2), 2, U3)
    assert dv == 0, dv
    return dv, sz


# ---------------------------------------------------------------------------
# Red-Beam planted-error calibration
# ---------------------------------------------------------------------------

def expect_reject(name, fn):
    try:
        fn()
    except AssertionError:
        return name + ": CAUGHT"
    raise AssertionError("PLANTED ERROR NOT CAUGHT: " + name)


def run_red_beam_calibrations():
    out = []

    # M1: wrong LDU orientation (swap LDU and UDL before the detector).
    Lng = [[1, 0, 0], [0, 1, 0], [1, 0, 1]]
    Dm = [[2, 0, 0], [0, 3, 0], [0, 0, 5]]
    U = [[1, 2, 7], [0, 1, 3], [0, 0, 1]]
    alpha_all, _ = build_almost_revlex(3, (2, 2, 2), 2)
    piv_L, piv_M1, piv_M2 = ldu_case_data(Lng, Dm, U, (2, 2, 2), 2)
    assert_ldu_discrimination(piv_L, piv_M1, piv_M2, alpha_all[2])
    out.append(expect_reject(
        "M1_wrong_orientation",
        lambda: assert_ldu_discrimination(piv_L, piv_M2, piv_M1, alpha_all[2])))

    # M2: degenerate h_3 = x_3^2 (upper/degenerate specialization) -> det 0.
    Ldeg = [[1, 0, 0], [1, 1, 0], [0, 0, 1]]
    def m2():
        dv, _ = exact_submatrix_det_at_L((2, 2, 2), 2, Ldeg)
        assert dv != 0, dv
    out.append(expect_reject("M2_degenerate_h3", m2))

    # M3: keep old ex:not row x2^2 x3^2 instead of replacing with x1 x3^3.
    L4 = [[1, 0, 0, 0], [1, 1, 0, 0], [2, 3, 1, 0], [5, 7, 11, 1]]
    def m3():
        dv = ex_not_data(L4, replace_row=False)
        assert dv != 0, dv
    out.append(expect_reject("M3_exnot_keep_old_row", m3))

    # M4: singular L (row 2 = row 1) -> h_2 = h_1 -> det 0.
    Lsing = [[1, 0, 0], [1, 0, 0], [2, 3, 1]]
    def m4():
        dv, _ = exact_submatrix_det_at_L((2, 2, 2), 2, Lsing)
        assert dv != 0, dv
    out.append(expect_reject("M4_singular_L", m4))

    return out


def main():
    print("[1] phi_U lower-unitriangularity, LM invariance, LDU composition (D=1..6)...")
    n1 = check_phi_U_and_ldu()
    print(f"    PASS: {n1} degrees checked exactly over Q")

    print("[2] Non-generic L_ng LDU vs UDL discrimination...")
    piv_L, piv_M1, piv_M2 = check_nongeneric_ldu()
    print(f"    PASS: in(LDU)={list(piv_M1)} == in(L_ng)={list(piv_L)}; in(UDL)={list(piv_M2)} differs")

    print("[3] Exact L=I_3 bijection beta_D -> (I0)_D for all 2<=d1<=d2<=d3<=5...")
    pairs, det_pairs = check_beta_bijection_I3()
    print(f"    PASS: {pairs} (degs,D) pairs; {det_pairs} explicit |det|=1 permutation matrices")

    print("[4] Exact Z-det != 0 at L=[[1,0,0],[1,1,0],[2,3,1]] for all tuples d_i<=5...")
    total, max_size, samples = check_exact_Z_det_all_small()
    print(f"    PASS: {total} exact integer determinants nonzero (max matrix size {max_size}x{max_size})")
    print(f"    sample nonzero exact dets: {[(s[0], s[1], s[2], ('digits=' + str(len(str(abs(s[3]))))) if abs(s[3])>10**12 else s[3]) for s in samples]}")

    print("[5] ex:not n=4, degs=(3,3,3,3), D=4 exact sharpness...")
    da, ra, db, rb = check_ex_not()
    print(f"    PASS: exact dets for L4a/L4b = {da}/{db}; replaced-row dets nonzero (digits {len(str(abs(ra)))}, {len(str(abs(rb)))})")

    print("[6] Hypothesis necessity: upper-triangular powers phi_U(I0) fail...")
    du, sz = check_upper_triangular_fails()
    print(f"    PASS: exact det = {du} at (2,2,2), D=2")

    print("[7] Four Red-Beam planted-error calibration tests...")
    cal = run_red_beam_calibrations()
    for line in cal:
        print("    " + line)

    print("ALL VERIFIER CHECKS PASSED")


if __name__ == "__main__":
    try:
        main()
    except AssertionError as exc:
        print("VERIFIER FAILED:", exc)
        sys.exit(1)
