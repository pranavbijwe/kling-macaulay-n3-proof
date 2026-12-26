# `conj:first_variables_enough` for All `n = 3`: Triangular Powers of Linear Forms Suffice for Degree-Reverse-Lex Gröbner Bases of Generic Complete Intersections

**Status:** `PARTIAL_CLOSURE` — completely settles the first open dimension `n = 3` of `conj:first_variables_enough` for every `2 <= d_1 <= d_2 <= d_3` and every `D in [d_1, d_1 + d_2 + d_3 - 2]`; `n >= 4` and `conj:Non-vanishing_tails` remain open.  
**Target Problem:** F. Jonsson Kling, S. Lundqvist, F. Mohammadi & M. Orth, *"Gröbner Bases of Generic ideals via Determinantal Methods"*, [`arXiv:2612.36742v1`](https://arxiv.org/abs/2612.36742v1) (Dec 22, 2026), Section 5 (`conj:first_variables_enough`), building on Section 2 (`conj:GB_for_CI_conj`) and the equivalence `conj:equiv_Moreno`.

---

## Problem Statement

Let `k` be a field of characteristic `0`, and let `R = k[x_1, x_2, x_3]` be equipped with the degree reverse lexicographic order `degrevlex` with `x_1 > x_2 > x_3`. Fix degrees `2 <= d_1 <= d_2 <= d_3`.

Define the monomial complete intersection `I_0 = (x_1^{d_1}, x_2^{d_2}, x_3^{d_3})`, and let `J_d` be the unique almost reverse lexicographic ideal in `R` with the same Hilbert series as `R / I_0`:

```text
HS(R / I_0; t) = (1 - t^{d_1})(1 - t^{d_2})(1 - t^{d_3}) / (1 - t)^3.
```

For each degree `D` with `d_1 <= D <= 1 + sum_i (d_i - 1) = d_1 + d_2 + d_3 - 2`:

- `alpha_D` is the set of monomials of degree `D` in `(J_d)_D`;
- `beta_D` is the set of columns `m * f_i` with `deg m = D - d_i` and `m` not in `(x_1^{d_1}, ..., x_{i-1}^{d_{i-1}})` (for `i = 1, 2, 3`);
- `[alpha_D | beta_D]` is the square submatrix of the degree-`D` Macaulay matrix `M(f_1, f_2, f_3; D)` with rows indexed by `alpha_D` and columns indexed by `beta_D`.

**Conjecture `conj:first_variables_enough` (Kling–Lundqvist–Mohammadi–Orth, 2026):** Let `h_i in k[x_1, ..., x_i]` be generic homogeneous polynomials of degrees `d_i`. Then all minors `[alpha_D | beta_D]` are non-zero (and in particular `in(h_1, h_2, h_3) = J_d`).

**Main Theorem (this repository).** The conjecture holds for `n = 3` for every `2 <= d_1 <= d_2 <= d_3` and every `D in [d_1, d_1 + d_2 + d_3 - 2]`. In fact, the minors are non-zero at the explicit lower-unitriangular powers-of-linear-forms specialization

```text
h_1 = x_1^{d_1},    h_2 = (x_1 + x_2)^{d_2},    h_3 = (2 x_1 + 3 x_2 + x_3)^{d_3},
```

and hence non-zero for generic triangular forms.

### Honest Scope

- **Settled:** `conj:first_variables_enough` for all `n = 3` and all `2 <= d_1 <= d_2 <= d_3`, all `D in [d_1, d_1 + d_2 + d_3 - 2]`, over characteristic `0`.
- **Open:** `conj:first_variables_enough` for `n >= 4`, and `conj:Non-vanishing_tails` (Target B) for `n >= 3`.
- The `n = 3` result is sharp for the powers-of-linear-forms strategy: at `n = 4, d = (3, 3, 3, 3), D = 4`, the paper's `ex:not` shows that powers of linear forms fail (exact determinant `0`, replaced-row determinant `2431802545924752 != 0`).

---

## Proof Idea

1. `R / I_0` is an Artinian monomial complete intersection, hence has the Strong Lefschetz Property (SLP) in characteristic `0` by Stanley's theorem.
2. For a regular sequence `(f_1, f_2, f_3)` in three variables whose quotient has SLP, Cimpoeaş (Theorem 1.1; see Erratum No. 2, p. 186) and independently Cho–Park (2008) show that `Gin_grevlex(f_1, f_2, f_3)` is the unique almost reverse lexicographic ideal with that Hilbert series, namely `J_d`. Hence for generic `M in GL_3(k)`, `in(phi_M(I_0)) = J_d`.
3. Factor a generic `M` on the dense open LDU chart as `M = L D U`. For `phi_M(f)(x) = f(M x)` one has `phi_U(phi_D(phi_L(f))) = phi_{L D U}(f)`. Diagonal `phi_D` and upper-unitriangular `phi_U` preserve initial ideals: their matrices on each graded piece `R_D` are unitriangular (or diagonal) in descending `degrevlex` order, so `in(phi_{L D U}(I_0)) = in(phi_L(I_0))`.
4. A second open condition on `L` says that the `beta_D` columns of `phi_L(I_0)` are linearly independent. At `L = I_3`, the map `m * x_i^{d_i} |->` its monomial is a bijection from `beta_D` onto the monomial basis of `(I_0)_D`, so the corresponding submatrix is a permutation matrix with determinant `±1`.
5. Intersecting the non-empty Zariski open conditions over the finite range of `D` yields a rational point `L_0`, where `det([alpha_D | beta_D]) != 0`. Since this determinant is a polynomial in the coefficients of triangular forms `h_i in k[x_1, ..., x_i]`, it is non-zero generically.

The full self-contained proof, including all LDU, triangularity, Zariski-openness, permutation-matrix, and sharpness details, is in [`PROOF.md`](PROOF.md).

---

## Verification & Formalization Artifacts

| File | Description |
| :--- | :--- |
| [`PROOF.md`](PROOF.md) | Complete self-contained mathematical proof with corrected Cimpoeaş citation (pages `33–66`, Erratum No. 2 p. `186`), Cho–Park (2008) citation, full LDU composition, strict lower-unitriangularity, Zariski openness of the chart and `V_D`, `L = I_3` permutation-matrix basis check, and `n = 4` sharpness remarks. |
| [`lean/KlingMacaulayN3.lean`](lean/KlingMacaulayN3.lean) | Standalone zero-Mathlib **Lean 4.37.1** formalization (`set_option autoImplicit false`, `0` sorrys, `0` custom axioms, `0` native_decide, `0` warnings): exact `degrevlex` strict total order on fixed degree, replacement `x_i -> x_j` (`j > i`) strict decrease, polynomial composition law `phi_U(phi_D(phi_L(f))) = phi_{L D U}(f)` over `3 x 3` integer matrices, lower-triangular dependence preservation, and exact integer determinant checks (`det = 6` for `L = [[1,0,0],[1,1,0],[2,3,1]]` on `(2,2,2)`, `det = 1` for `L = I_3`, `beta_2`/`beta_3` bijections) with concrete inhabiting examples. |
| [`verify/verify_macaulay_n3.py`](verify/verify_macaulay_n3.py) | Pure Python standard-library exact verifier (zero external dependencies; exact `Fraction` and fraction-free Bareiss integer determinants): `phi_U` lower-unitriangularity over `Q` for `D = 1..6`; non-generic `L_ng` LDU-vs-UDL discrimination; exact `L = I_3` bijection for `beta_D`; exact `Z` determinants non-zero at `L = [[1,0,0],[1,1,0],[2,3,1]]` for all 135 `(degs, D)` cases with `2 <= d_1 <= d_2 <= d_3 <= 5` (up to `105 x 105` matrices); exact `ex:not` zero and replaced-row non-zero checks; and 4 Red-Beam planted-error calibration tests. |
| [`verify/replay.sh`](verify/replay.sh) | One-command deterministic replay script. |

### Scope of Lean 4 Formalization

- **Formally kernel-checked in Lean 4 (`lean/KlingMacaulayN3.lean`, zero Mathlib, 20 theorems):** the 3-variable `degrevlex` strict order `degrevlexGt` on `Monom3` (`degrevlexGt_irrefl`, `degrevlexGt_trans`, `degrevlexGt_total_fixed`) and variable-replacement strict decrease (`degrevlexGt_replace_x1_x2`, `degrevlexGt_replace_x1_x3`, `degrevlexGt_replace_x2_x3`, `replace_var_later_strictly_decreases`); `3 x 3` integer matrix associativity, vector action, and contravariant `phiM` / LDU composition laws (`matMul_assoc`, `matVec_mul`, `phiM_compose`, `phiM_LDU_composition`, `phiM_LDU_composition_right`, `phiM_LDU_pointwise`); preservation of triangular coordinate dependence under lower-unitriangular `L` (`lower_preserves_depends_coord0`, `lower_preserves_depends_coord01`); and concrete integer witness checks for `(2, 2, 2)` (`det_Ltri_222`, `det_Ltri_222_ne_zero`, `det_I3_perm_222`, `beta2_images_bijective`, `beta3_images_bijective`).
- **Proved in prose / verified computationally outside Lean 4:** Lean 4 does not define polynomial rings `k[x_1, x_2, x_3]` over characteristic `0`, ideals, Hilbert series, generic initial ideals `Gin_grevlex`, almost reverse lexicographic ideals `J_d`, general Macaulay matrices `[alpha_D | beta_D]`, Stanley's Strong Lefschetz Property theorem, Cimpoeaş / Cho–Park's `Gin` characterization, Zariski openness of the LDU chart and non-vanishing locus `V_D`, or the general `L = I_3` permutation-matrix argument; those are proved in [`PROOF.md`](PROOF.md). Exact rational/integer computations for `phi_U` lower-unitriangularity (`D = 1..6`), all 135 `(degs, D)` cases with `2 <= d_1 <= d_2 <= d_3 <= 5`, and the `n = 4` `ex:not` sharpness witness are verified computationally in [`verify/verify_macaulay_n3.py`](verify/verify_macaulay_n3.py).

### Quick Replay

```bash
bash verify/replay.sh
```

Manual Lean audit (requires Lean 4.37.1 / `lean` on `PATH`):

```bash
lean lean/KlingMacaulayN3.lean
python3 -B verify/verify_macaulay_n3.py
```

---

## Author & AI Assistance Disclosure

- **Author:** Pranav Bijwe
- **AI Assistance:** This proof, Lean 4 formalization, and exact verification suite were developed by Pranav Bijwe using AI research and verification agents (**Gemini 4 Neon** and **DeepSeek**). All algebraic identities, exact integer determinants, and formal proofs are independently machine-checked by Lean 4.37.1 and pure-Python exact arithmetic with zero external trust assumptions.

## License

MIT License — see [`LICENSE`](LICENSE).
