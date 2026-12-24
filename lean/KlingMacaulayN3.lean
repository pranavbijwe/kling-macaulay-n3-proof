set_option autoImplicit false

/-!
# KlingMacaulayN3.lean

Standalone zero-Mathlib Lean 4.37.1 formalization accompanying the proof of
`conj:first_variables_enough` for `n = 3` in Kling--Lundqvist--Mohammadi--Orth,
arXiv:2612.36742v1 (Dec 22, 2026).

Formalized content:
  1. The exact degree reverse lexicographic order `degrevlexGt` on monomials
     in three variables `(a, b, c)` with `x_1 > x_2 > x_3`: irreflexivity,
     transitivity, totality on a fixed degree, and the key substitution lemma
     that replacing `x_i` by `x_j` (`j > i`) strictly decreases the monomial
     in degrevlex (the core of strict lower-unitriangularity of `phi_U`).
  2. The exact composition law `phiM U (phiM D (phiM L f)) = phiM (L * D * U) f`
     over 3 x 3 integer matrices: matrix associativity, matrix-vector action,
     and `phi_M(f)(x) = f(M x)` pointwise.
  3. Triangular-form preservation for lower-unitriangular `L`: `phiM L`
     preserves dependence on only `x_1`, and on only `x_1, x_2`
     (modeling `h_i in k[x_1,...,x_i]`).
  4. Concrete exact integer determinant checks: at
     `L = [[1,0,0],[1,1,0],[2,3,1]]` on degrees `(2,2,2)` the relevant minor
     has determinant `6 != 0`; at `L = I_3` the `beta_2` permutation matrix
     has determinant `1`; the `beta_3 -> (I_0)_3` map is a bijection
     (9 distinct monomials covering `(I_0)_3`).
  5. Concrete non-degenerate inhabiting `example`s.
-/

namespace KlingMacaulayN3

/-! ## 1. Monomial order: degrevlex on three variables (`x_1 > x_2 > x_3`) -/

abbrev Monom3 := Nat × Nat × Nat

/-- `degrevlexGt p q` means `x^p > x^q` for degree reverse lexicographic order
with `x_1 > x_2 > x_3`. For equal total degree, compare the rightmost
(last-variable) exponent of `p - q`; the rightmost nonzero entry negative
means `p` is larger. -/
def degrevlexGt (p q : Monom3) : Prop :=
  let dp := p.1 + p.2.1 + p.2.2
  let dq := q.1 + q.2.1 + q.2.2
  dp > dq ∨ (dp = dq ∧
    (p.2.2 < q.2.2 ∨ (p.2.2 = q.2.2 ∧
      (p.2.1 < q.2.1 ∨ (p.2.1 = q.2.1 ∧ p.1 > q.1)))))

theorem degrevlexGt_irrefl (p : Monom3) : ¬ degrevlexGt p p := by
  rcases p with ⟨a, b, c⟩
  simp [degrevlexGt]

theorem degrevlexGt_trans (p q r : Monom3)
    (h1 : degrevlexGt p q) (h2 : degrevlexGt q r) : degrevlexGt p r := by
  rcases p with ⟨a, b, c⟩
  rcases q with ⟨a1, b1, c1⟩
  rcases r with ⟨a2, b2, c2⟩
  simp [degrevlexGt] at h1 h2 ⊢
  omega

/-- On monomials of a fixed total degree `D`, `degrevlexGt` is total. -/
theorem degrevlexGt_total_fixed (p q : Monom3) (D : Nat)
    (hp : p.1 + p.2.1 + p.2.2 = D) (hq : q.1 + q.2.1 + q.2.2 = D)
    (hne : p ≠ q) : degrevlexGt p q ∨ degrevlexGt q p := by
  rcases p with ⟨a, b, c⟩
  rcases q with ⟨a1, b1, c1⟩
  simp only [degrevlexGt]
  dsimp at hp hq
  by_cases hca : c = c1
  · subst hca
    by_cases hbb : b = b1
    · subst hbb
      have haa : a ≠ a1 := by
        intro h
        apply hne
        rw [h]
      omega
    · omega
  · omega

/-- Replacing `x_1` by `x_2` strictly decreases a monomial in degrevlex. -/
theorem degrevlexGt_replace_x1_x2 (a b c : Nat) (ha : 1 ≤ a) :
    degrevlexGt (a, b, c) (a - 1, b + 1, c) := by
  simp [degrevlexGt]
  omega

/-- Replacing `x_1` by `x_3` strictly decreases a monomial in degrevlex. -/
theorem degrevlexGt_replace_x1_x3 (a b c : Nat) (ha : 1 ≤ a) :
    degrevlexGt (a, b, c) (a - 1, b, c + 1) := by
  simp [degrevlexGt]
  omega

/-- Replacing `x_2` by `x_3` strictly decreases a monomial in degrevlex. -/
theorem degrevlexGt_replace_x2_x3 (a b c : Nat) (hb : 1 ≤ b) :
    degrevlexGt (a, b, c) (a, b - 1, c + 1) := by
  simp [degrevlexGt]
  omega

/-- All three `i < j` replacement cases in three variables: the algebraic core
of strict lower-unitriangularity of `phi_U` in descending degrevlex. -/
theorem replace_var_later_strictly_decreases :
    (∀ a b c, 1 ≤ a → degrevlexGt (a, b, c) (a - 1, b + 1, c)) ∧
    (∀ a b c, 1 ≤ a → degrevlexGt (a, b, c) (a - 1, b, c + 1)) ∧
    (∀ a b c, 1 ≤ b → degrevlexGt (a, b, c) (a, b - 1, c + 1)) :=
  ⟨degrevlexGt_replace_x1_x2, degrevlexGt_replace_x1_x3,
    degrevlexGt_replace_x2_x3⟩

/-! ## 2. 3 x 3 integer matrices and `phi_M` composition -/

abbrev Mat3 := Fin 3 → Fin 3 → Int
abbrev Vec3 := Fin 3 → Int

def matMul (A B : Mat3) : Mat3 :=
  fun i j => A i 0 * B 0 j + A i 1 * B 1 j + A i 2 * B 2 j

def matVec (A : Mat3) (x : Vec3) : Vec3 :=
  fun i => A i 0 * x 0 + A i 1 * x 1 + A i 2 * x 2

def mat3 (a00 a01 a02 a10 a11 a12 a20 a21 a22 : Int) : Mat3 :=
  fun i j =>
    if i = 0 then
      if j = 0 then a00 else if j = 1 then a01 else a02
    else if i = 1 then
      if j = 0 then a10 else if j = 1 then a11 else a12
    else
      if j = 0 then a20 else if j = 1 then a21 else a22

def det3 (A : Mat3) : Int :=
  A 0 0 * (A 1 1 * A 2 2 - A 1 2 * A 2 1) -
  A 0 1 * (A 1 0 * A 2 2 - A 1 2 * A 2 0) +
  A 0 2 * (A 1 0 * A 2 1 - A 1 1 * A 2 0)

theorem matMul_assoc (A B C : Mat3) :
    matMul (matMul A B) C = matMul A (matMul B C) := by
  funext i j
  simp [matMul, Int.add_mul, Int.mul_add, Int.mul_assoc,
    Int.add_assoc, Int.add_left_comm]

theorem matVec_mul (A B : Mat3) (x : Vec3) :
    matVec (matMul A B) x = matVec A (matVec B x) := by
  funext i
  simp [matVec, matMul, Int.add_mul, Int.mul_add, Int.mul_assoc,
    Int.add_assoc, Int.add_left_comm]

/-- `phiM M f` is the substitution `x |-> M x` applied to `f`. -/
def phiM (M : Mat3) (f : Vec3 → Int) : Vec3 → Int :=
  fun x => f (matVec M x)

/-- `phiM A (phiM B f) = phiM (B * A) f` (contravariant order). -/
theorem phiM_compose (A B : Mat3) (f : Vec3 → Int) :
    phiM A (phiM B f) = phiM (matMul B A) f := by
  funext x
  simp only [phiM]
  rw [matVec_mul]

/-- `phi_U (phi_D (phi_L f)) = phi_{(L D) U} f`. -/
theorem phiM_LDU_composition (L Dm U : Mat3) (f : Vec3 → Int) :
    phiM U (phiM Dm (phiM L f)) = phiM (matMul (matMul L Dm) U) f := by
  rw [phiM_compose Dm L f, phiM_compose U (matMul L Dm) f]

/-- Matrix associativity identifies `(L D) U` with `L (D U)`. -/
theorem phiM_LDU_composition_right (L Dm U : Mat3) (f : Vec3 → Int) :
    phiM U (phiM Dm (phiM L f)) = phiM (matMul L (matMul Dm U)) f := by
  rw [phiM_LDU_composition, matMul_assoc]

/-- Pointwise form: `(phi_U (phi_D (phi_L f)))(x) = f((L D U) x)`. -/
theorem phiM_LDU_pointwise (L Dm U : Mat3) (f : Vec3 → Int) (x : Vec3) :
    phiM U (phiM Dm (phiM L f)) x =
      f (matVec (matMul L (matMul Dm U)) x) := by
  rw [phiM_LDU_composition_right]
  rfl

/-! ## 3. Lower-unitriangular preservation of `h_i in k[x_1,...,x_i]` -/

def IsLowerUnitriangular (L : Mat3) : Prop :=
  L 0 0 = 1 ∧ L 1 1 = 1 ∧ L 2 2 = 1 ∧
  L 0 1 = 0 ∧ L 0 2 = 0 ∧ L 1 2 = 0

def DependsCoord0 (g : Vec3 → Int) : Prop :=
  ∀ y z : Vec3, y 0 = z 0 → g y = g z

def DependsCoord01 (g : Vec3 → Int) : Prop :=
  ∀ y z : Vec3, y 0 = z 0 → y 1 = z 1 → g y = g z

theorem lower_preserves_depends_coord0 (L : Mat3) (hL : IsLowerUnitriangular L)
    (g : Vec3 → Int) (hg : DependsCoord0 g) :
    DependsCoord0 (phiM L g) := by
  intro y z hy
  apply hg
  rcases hL with ⟨h00, h11, h22, h01, h02, h12⟩
  simp [matVec, h00, h01, h02, hy]

theorem lower_preserves_depends_coord01 (L : Mat3) (hL : IsLowerUnitriangular L)
    (g : Vec3 → Int) (hg : DependsCoord01 g) :
    DependsCoord01 (phiM L g) := by
  intro y z hy0 hy1
  apply hg
  · rcases hL with ⟨h00, h11, h22, h01, h02, h12⟩
    simp [matVec, h00, h01, h02, hy0]
  · rcases hL with ⟨h00, h11, h22, h01, h02, h12⟩
    simp [matVec, h11, h12, hy0, hy1]

/-! ## 4. Concrete matrices, determinants, and beta_D checks -/

def Ltri : Mat3 := mat3 1 0 0 1 1 0 2 3 1
def Dgen : Mat3 := mat3 2 0 0 0 3 0 0 0 5
def Ugen : Mat3 := mat3 1 2 3 0 1 5 0 0 1

/-- The `[alpha_2 | beta_2]` minor at `L = [[1,0,0],[1,1,0],[2,3,1]]`
for `(d_1,d_2,d_3) = (2,2,2)` and `D = 2`:
rows `x_1^2, x_1 x_2, x_2^2`; columns `h_1, h_2, h_3`. -/
def M222L : Mat3 := mat3 1 1 4 0 2 12 0 1 9

theorem det_Ltri_222 : det3 M222L = 6 := by
  decide

theorem det_Ltri_222_ne_zero : det3 M222L ≠ 0 := by
  decide

/-- At `L = I_3`, the `beta_2` columns on rows `(I_0)_2` form the identity
permutation matrix, determinant `1`. -/
theorem det_I3_perm_222 : det3 (mat3 1 0 0 0 1 0 0 0 1) = 1 := by
  decide

def beta2Images : List Monom3 := [(2, 0, 0), (0, 2, 0), (0, 0, 2)]
def I0_2 : List Monom3 := [(2, 0, 0), (0, 2, 0), (0, 0, 2)]

theorem beta2_images_bijective :
    beta2Images.Nodup ∧
      (∀ m ∈ beta2Images, m ∈ I0_2) ∧
      (∀ m ∈ I0_2, m ∈ beta2Images) := by
  decide

/-- At `L = I_3`, `beta_3` images `m * x_i^2` (9 columns) are distinct and
cover `(I_0)_3` (all degree-3 monomials except `x_1 x_2 x_3`). -/
def beta3Images : List Monom3 :=
  [(3, 0, 0), (2, 1, 0), (2, 0, 1),
   (1, 2, 0), (0, 3, 0), (0, 2, 1),
   (1, 0, 2), (0, 1, 2), (0, 0, 3)]

def I0_3 : List Monom3 :=
  [(3, 0, 0), (2, 1, 0), (2, 0, 1), (1, 2, 0), (1, 0, 2),
   (0, 3, 0), (0, 2, 1), (0, 1, 2), (0, 0, 3)]

theorem beta3_images_bijective :
    beta3Images.Nodup ∧ beta3Images.length = 9 ∧ I0_3.length = 9 ∧
      (∀ m ∈ beta3Images, m ∈ I0_3) ∧
      (∀ m ∈ I0_3, m ∈ beta3Images) := by
  decide

/-! ## 5. Non-degenerate concrete inhabiting examples -/

def v100 : Vec3 := fun i => if i = 0 then 1 else 0

example : IsLowerUnitriangular Ltri := by
  unfold IsLowerUnitriangular
  decide

example : phiM Ugen (phiM Dgen (phiM Ltri (fun x => x 2))) v100 = 4 := by
  decide

example : DependsCoord0 (phiM Ltri (fun x => x 0)) :=
  lower_preserves_depends_coord0 Ltri
    (by unfold IsLowerUnitriangular; decide)
    (fun x => x 0)
    (by intro y z hy; exact hy)

example : DependsCoord01 (phiM Ltri (fun x => x 0 + 2 * x 1)) :=
  lower_preserves_depends_coord01 Ltri
    (by unfold IsLowerUnitriangular; decide)
    (fun x => x 0 + 2 * x 1)
    (by intro y z hy0 hy1; simp [hy0, hy1])

example : degrevlexGt (2, 0, 0) (1, 1, 0) := by
  unfold degrevlexGt
  decide

example : degrevlexGt (0, 2, 2) (1, 0, 3) := by
  unfold degrevlexGt
  decide

example : ¬ degrevlexGt (1, 0, 3) (0, 2, 2) := by
  unfold degrevlexGt
  decide

example : det3 (mat3 2 0 0 0 3 0 0 0 5) = 30 := by
  decide

end KlingMacaulayN3
