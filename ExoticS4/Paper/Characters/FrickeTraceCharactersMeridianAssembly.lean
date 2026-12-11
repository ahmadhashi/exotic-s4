/-
Paper X §§2.2, 3.1–3.3, 4.1, 5.1 & 11: unified SL₂ trace identities, Fricke discriminant
factorizations, scale-invariant squared traces, Cayley–Hamilton reciprocal identities, match
monodromy matrices, peripheral trace matching, integral meridian intertwiners over local rings,
reducible-metabelian trace obstructions, filled double-twist character constancy, selected residue
link branches, free-pair trace subalgebras, and concrete satellite external character constancy.
-/
module

public import ExoticS4.Lib.Algebra.Fricke
public import ExoticS4.Lib.Algebra.IntegralMeridian
public import ExoticS4.Lib.Algebra.PeripheralTrace
public import ExoticS4.Lib.Algebra.ReducibleMetabelian
public import ExoticS4.Lib.Algebra.Trace
public import ExoticS4.Paper.Characters.FilledKnotFamily
public import ExoticS4.Paper.Characters.FreePairConstancy
public import ExoticS4.Paper.Characters.FreePairTrace
public import ExoticS4.Paper.Characters.SelectedLinkBranch

/-!
# Fricke Trace, Meridian Intertwiner & Character Family Assembly

This module unifies all nine remaining `Lib.Algebra` and `Paper.Characters` leaves into five
cohesive mathematical packages and a top-level master grand-unification assembly:

1. **`FrickeTraceAlgebraPackage` (`Lib.Algebra.Fricke` + `Lib.Algebra.Trace`):**
   bridges scale-invariant squared traces `sqTrace`, the adjoint action trace on `gl₂` and `sl₂`,
   Fricke's discriminant factorization `(S - 4)² - t₁ t₂ t₃`, normalized eigenvalue quadratics,
   the unipotent off-diagonal test, Cayley–Hamilton reciprocal identities, the Chebyshev recurrence
   `chebS` / `Polynomial.Chebyshev.S`, match monodromy matrices `matchMatrix k`, double-twist word
   identities, and the three-bar `MatchingEquations`.
2. **`PeripheralIntegralMeridianPackage` (`Lib.Algebra.PeripheralTrace` +
   `Lib.Algebra.IntegralMeridian`):**
   bridges the centralizer trace reconstruction formula, cleared and regular external-circle trace
   identities, field meridian and peripheral intertwiners, and the unified local-ring theorem
   `exists_integral_peripheral_intertwiner` (combining `exists_integral_meridian_intertwiner` with
   `intertwines_of_trace_pairings_of_unit`), together with base-change specialization across both
   generic and residue fibers of a valuation ring.
3. **`ReducibleMetabelianTracePackage` (`Lib.Algebra.ReducibleMetabelian` + `Lib.Algebra.Trace` +
   `Lib.Algebra.Fricke` + `Lib.Algebra.PeripheralTrace`):**
   analyzes `fixingSubgroup` and `eigenSubgroup` (abelianity, normality, eigenvalue character,
   unipotent trace `2` and squared trace `4`), establishes commutator-trace and double-twist word
   irreducibility obstructions, proves metabelianity/solvability of reducible images, and proves
   vanishing of the external-circle defect on reducible free pairs.
4. **`FilledKnotSelectedBranchPackage` (`Paper.Characters.FilledKnotFamily` +
   `Paper.Characters.SelectedLinkBranch` + `Lib.Algebra.ReducibleMetabelian` +
   `Lib.Algebra.PeripheralTrace`):**
   develops functoriality, sign symmetry, and nondegeneracy of `LinkCoordinates`, proves that
   every residue-lifted representation from `lift_link_representation` is irreducible with regular
   meridians and matching `GL₂` intertwiners, strengthens `constant_trace_data_of_squared` and
   `constant_trace_data_of_filled_link` to control all derived traces, and establishes the
   transcendence-versus-constancy dichotomy combining `transcendental_meridian_sq`,
   `exists_valuation_of_parameters`, and `constant_trace_data_of_squared`.
5. **`FreePairSatelliteConstancyPackage` (`Paper.Characters.FreePairTrace` +
   `Paper.Characters.FreePairConstancy` + `Paper.Characters.FilledKnotFamily` +
   `Lib.Algebra.PeripheralTrace` + `Lib.Algebra.ReducibleMetabelian`):**
   extends two-generator trace subalgebra membership and rational squared-trace constancy to
   inverse-product generators, commutators, double-twist closures of filled knots, and peripheral
   external commutators; applies `PeripheralTrace` directly to the concrete amalgamated group
   `SatelliteBarGroup p`; and unites polygon matching with `satellite_external_family_constant`.
6. **`FrickeTraceCharactersMeridianMaster`:**
   master grand-unification package and cross-leaf theorems uniting all five pillars and all nine
   leaf modules in a single interface.
-/

@[expose] public noncomputable section

open Matrix Polynomial IsLocalRing
open scoped Kronecker commutatorElement

namespace ExoticS4.Paper.Characters.FrickeTraceCharactersMeridianAssembly

local notation "SL₂" => Matrix.SpecialLinearGroup (Fin 2)

/-! ### 1. SL₂ Traces, Fricke Discriminants, Scale-Invariant `sqTrace` & Monodromy -/

section FrickeTraceAlgebraSection

open ExoticS4 ExoticS4.Fricke ExoticS4.Characters ExoticS4.Characters.SL2

section CommRingFrickeIdentities

variable {R : Type*} [CommRing R]

/-- For a `2 × 2` matrix over a commutative ring, the trace of the adjoint operator
`X ↦ M * X * adjugate M` on `gl₂` equals `(tr M)²`. -/
theorem trace_adjoint_eq_tr_sq (M : Matrix (Fin 2) (Fin 2) R) :
    (M ⊗ₖ (M.adjugate)ᵀ).trace = M.trace ^ 2 := by
  rw [trace_adjoint_fin_two, tr_adjugate_eq_tr_sq]

/-- The trace of the adjoint action restricted to the traceless summand `sl₂` is
`(tr M)² - 1` when `det M = 1`. -/
theorem trace_adjoint_sl2 (M : Matrix (Fin 2) (Fin 2) R) :
    (M ⊗ₖ (M.adjugate)ᵀ).trace - 1 = M.trace ^ 2 - 1 := by
  rw [trace_adjoint_eq_tr_sq]

/-- The adjoint trace is invariant under negation of the matrix. -/
theorem trace_adjoint_neg (M : Matrix (Fin 2) (Fin 2) R) :
    ((-M) ⊗ₖ ((-M).adjugate)ᵀ).trace = (M ⊗ₖ (M.adjugate)ᵀ).trace := by
  rw [trace_adjoint_eq_tr_sq, trace_adjoint_eq_tr_sq, Matrix.trace_neg, neg_sq]

/-- Scaling a `2 × 2` matrix by `c` scales the adjoint Kronecker trace by `c²`. -/
theorem trace_adjoint_smul (c : R) (M : Matrix (Fin 2) (Fin 2) R) :
    ((c • M) ⊗ₖ ((c • M).adjugate)ᵀ).trace = c ^ 2 * (M ⊗ₖ (M.adjugate)ᵀ).trace := by
  rw [trace_adjoint_eq_tr_sq, trace_adjoint_eq_tr_sq, Matrix.trace_smul, smul_eq_mul]
  ring

/-- The Fricke discriminant factorization applied to the three traces `(tr g, tr h, tr (g * h))`
of a pair `g, h ∈ SL₂(R)`: one factor is literally the commutator defect `tr [g, h] - 2`. -/
theorem fricke_discriminant_sl2 (g h : SL₂ R) :
    ((tr g ^ 2 + tr h ^ 2 + tr (g * h) ^ 2 - 4) ^ 2 -
        tr g ^ 2 * tr h ^ 2 * tr (g * h) ^ 2) =
      (tr (g * h * g⁻¹ * h⁻¹) - 2) *
        (tr g ^ 2 + tr h ^ 2 + tr (g * h) ^ 2 - 4 + tr g * tr h * tr (g * h)) := by
  have hf := discriminant_identity (tr g) (tr h) (tr (g * h))
  have hc := SL2.trace_commutator g h
  linear_combination hf -
    (tr g ^ 2 + tr h ^ 2 + tr (g * h) ^ 2 - 4 + tr g * tr h * tr (g * h)) * hc

/-- Specialization of the Fricke discriminant factorization when the product trace satisfies
`tr (g * h) ^ 2 = 4`: the left-hand side collapses to `(tr g ^ 2 - tr h ^ 2) ^ 2`. -/
theorem fricke_discriminant_at_parabolic_product (g h : SL₂ R) (hpar : tr (g * h) ^ 2 = 4) :
    (tr g ^ 2 - tr h ^ 2) ^ 2 =
      (tr (g * h * g⁻¹ * h⁻¹) - 2) *
        (tr g ^ 2 + tr h ^ 2 + tr (g * h) ^ 2 - 4 + tr g * tr h * tr (g * h)) := by
  have h1 := fricke_discriminant_sl2 g h
  have h2 := discriminant_identity_four (tr g ^ 2) (tr h ^ 2)
  linear_combination h1 - h2 +
    (tr g ^ 2 * tr h ^ 2 - 2 * tr g ^ 2 - 2 * tr h ^ 2 - tr (g * h) ^ 2 + 4) * hpar

/-- When `tr (g * h) ^ 2 = 4` and `tr [g, h] = 2`, the squared traces of `g` and `h` coincide
in any domain (here recorded as vanishing of their squared difference over any commutative ring). -/
theorem sq_tr_sub_sq_eq_zero_of_parabolic_reducible (g h : SL₂ R)
    (hpar : tr (g * h) ^ 2 = 4) (hcomm : tr (g * h * g⁻¹ * h⁻¹) = 2) :
    (tr g ^ 2 - tr h ^ 2) ^ 2 = 0 := by
  rw [fricke_discriminant_at_parabolic_product g h hpar, hcomm, sub_self, zero_mul]

/-- The discriminant of the normalized eigenvalue polynomial `z² + (2 - t) z + 1` at `t = c²`
equals `c² (c² - 4)`. -/
theorem discriminant_of_normalized_sq (c : R) :
    (2 - c ^ 2) ^ 2 - 4 = c ^ 2 * (c ^ 2 - 4) :=
  discriminant_of_normalized (c ^ 2)

/-- If an invertible element `a` satisfies the eigenvalue equation `a + ⅟a = c`, then its
square `a²` (the eigenvalue ratio) satisfies `a² + ⅟(a²) = c² - 2` and therefore solves the
normalized Fricke quadratic `z² + (2 - c²) z + 1 = 0`. -/
theorem eigenvalue_ratio_quadratic {c a : R} [Invertible a] (h : a + ⅟a = c) :
    (a ^ 2) ^ 2 + (2 - c ^ 2) * a ^ 2 + 1 = 0 := by
  let : Invertible (a ^ 2) := invertiblePow a 2
  have hsq : a ^ 2 + ⅟(a ^ 2) = c ^ 2 - 2 := by
    have hinv : ⅟(a ^ 2) = (⅟a) ^ 2 := invOf_pow a 2
    rw [hinv]
    have hmul : a * ⅟a = 1 := mul_invOf_self a
    linear_combination (a + ⅟a + c) * h - 2 * hmul
  exact eigenvalue_quadratic (t := c ^ 2) (a := a ^ 2) hsq

/-- The normalized eigenvalue quadratic factors symmetrically with respect to inversion:
if `a` solves `a² + (2 - t) a + 1 = 0`, then `⅟a` solves the same equation. -/
theorem eigenvalue_quadratic_inv {t a : R} [Invertible a] (h : a + ⅟a = t - 2) :
    (⅟a) ^ 2 + (2 - t) * (⅟a) + 1 = 0 := by
  have h' : ⅟a + ⅟(⅟a) = t - 2 := by
    rw [invOf_invOf, add_comm]
    exact h
  exact eigenvalue_quadratic h'

/-- Any unit `a` satisfying `a + ⅟a = t - 2` has `(a - ⅟a)² = t (t - 4)`, identifying the
squared eigenvalue-ratio gap with `Fricke.discriminant_of_normalized`. -/
theorem eigenvalue_gap_sq_eq_discriminant {t a : R} [Invertible a] (h : a + ⅟a = t - 2) :
    (a - ⅟a) ^ 2 = t * (t - 4) := by
  have hmul : a * ⅟a = 1 := mul_invOf_self a
  have hd := discriminant_of_normalized t
  linear_combination (a + ⅟a + t - 2) * h - 4 * hmul + hd

/-- The determinant-one match monodromy matrix `matchMatrix k` in `SL₂(ℤ)`. -/
def matchMatrixSL (k : ℤ) : SL₂ ℤ :=
  ⟨matchMatrix k, by simp [matchMatrix, Matrix.det_fin_two]⟩

/-- The determinant of `matchMatrix k` is `1`. -/
theorem det_matchMatrix (k : ℤ) : (matchMatrix k).det = 1 :=
  (matchMatrixSL k).det_coe

/-- The trace of `matchMatrix k` is `k`. -/
theorem trace_matchMatrix (k : ℤ) : (matchMatrix k).trace = k := by
  simp [matchMatrix, Matrix.trace_fin_two]

/-- The order-4 relation `T(0)⁴ = I` derived from `matchMatrix_zero_sq`. -/
theorem matchMatrix_zero_pow_four : matchMatrix 0 ^ 4 = 1 := by
  rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, matchMatrix_zero_sq]
  simp

/-- The order-6 relation `T(1)⁶ = I` derived from `matchMatrix_one_cube`. -/
theorem matchMatrix_one_pow_six : matchMatrix 1 ^ 6 = 1 := by
  rw [show (6 : ℕ) = 3 * 2 by rfl, pow_mul, matchMatrix_one_cube]
  simp

/-- The order-4 relation `(T(2) T(1))⁴ = I` derived from `matchMatrix_two_one_sq`. -/
theorem matchMatrix_two_one_pow_four : (matchMatrix 2 * matchMatrix 1) ^ 4 = 1 := by
  rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, matchMatrix_two_one_sq]
  simp

/-- The order-4 relation `(T(1) T(2))⁴ = I` derived from `matchMatrix_one_two_sq`. -/
theorem matchMatrix_one_two_pow_four : (matchMatrix 1 * matchMatrix 2) ^ 4 = 1 := by
  rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, matchMatrix_one_two_sq]
  simp

/-- Explicit trace of the product `T(k₁) T(k₂)` of two match monodromy matrices. -/
theorem trace_matchMatrix_mul (k₁ k₂ : ℤ) :
    (matchMatrix k₁ * matchMatrix k₂).trace = k₁ * k₂ - 2 := by
  simp [matchMatrix, Matrix.trace_fin_two]
  ring

/-- Explicit Fricke commutator trace of two match monodromy matrices `T(k₁)` and `T(k₂)`:
`tr [T(k₁), T(k₂)] = (k₁ - k₂)² + 2`. -/
theorem trace_commutator_matchMatrixSL (k₁ k₂ : ℤ) :
    tr (matchMatrixSL k₁ * matchMatrixSL k₂ *
        (matchMatrixSL k₁)⁻¹ * (matchMatrixSL k₂)⁻¹) = (k₁ - k₂) ^ 2 + 2 := by
  rw [SL2.trace_commutator]
  have h1 : tr (matchMatrixSL k₁) = k₁ := trace_matchMatrix k₁
  have h2 : tr (matchMatrixSL k₂) = k₂ := trace_matchMatrix k₂
  have h12 : tr (matchMatrixSL k₁ * matchMatrixSL k₂) = k₁ * k₂ - 2 :=
    trace_matchMatrix_mul k₁ k₂
  rw [h1, h2, h12]
  ring

/-- Two distinct match monodromy matrices never commute in `SL₂(ℤ)`, because their commutator
trace `(k₁ - k₂)² + 2` strictly exceeds `2`. -/
theorem trace_commutator_matchMatrixSL_ne_two {k₁ k₂ : ℤ} (hne : k₁ ≠ k₂) :
    tr (matchMatrixSL k₁ * matchMatrixSL k₂ *
        (matchMatrixSL k₁)⁻¹ * (matchMatrixSL k₂)⁻¹) ≠ 2 := by
  rw [trace_commutator_matchMatrixSL]
  intro h
  have hsq : (k₁ - k₂) ^ 2 = 0 := by linarith
  exact hne (sub_eq_zero.mp (sq_eq_zero_iff.mp hsq))

/-- Explicit Fricke discriminant at `(T(k₁), T(k₂), T(k₁) T(k₂))` vanishes iff `k₁ = k₂` or
`k₁² + k₂² + (k₁ k₂ - 2)² - 4 + k₁ k₂ (k₁ k₂ - 2) = 0`. -/
theorem fricke_discriminant_matchMatrixSL (k₁ k₂ : ℤ) :
    ((k₁ ^ 2 + k₂ ^ 2 + (k₁ * k₂ - 2) ^ 2 - 4) ^ 2 -
        k₁ ^ 2 * k₂ ^ 2 * (k₁ * k₂ - 2) ^ 2) =
      (k₁ - k₂) ^ 2 * (k₁ ^ 2 + k₂ ^ 2 + (k₁ * k₂ - 2) ^ 2 - 4 + k₁ * k₂ * (k₁ * k₂ - 2)) := by
  have h1 := fricke_discriminant_sl2 (matchMatrixSL k₁) (matchMatrixSL k₂)
  rw [trace_commutator_matchMatrixSL] at h1
  have ha : tr (matchMatrixSL k₁) = k₁ := trace_matchMatrix k₁
  have hb : tr (matchMatrixSL k₂) = k₂ := trace_matchMatrix k₂
  have hab : tr (matchMatrixSL k₁ * matchMatrixSL k₂) = k₁ * k₂ - 2 :=
    trace_matchMatrix_mul k₁ k₂
  rw [ha, hb, hab] at h1
  linarith

/-- Explicit inverse of `matchMatrixSL k` in `SL₂(ℤ)` is `!![0, -1; 1, k]`, and its trace
equals `k`. -/
theorem matchMatrixSL_inv_val (k : ℤ) :
    (((matchMatrixSL k)⁻¹ : SL₂ ℤ) : Matrix (Fin 2) (Fin 2) ℤ) = !![0, -1; 1, k] ∧
    tr ((matchMatrixSL k)⁻¹) = k := by
  have hval : (((matchMatrixSL k)⁻¹ : SL₂ ℤ) : Matrix (Fin 2) (Fin 2) ℤ) = !![0, -1; 1, k] := by
    have hinv : (((matchMatrixSL k)⁻¹ : SL₂ ℤ) : Matrix (Fin 2) (Fin 2) ℤ) =
        (matchMatrixSL k : Matrix (Fin 2) (Fin 2) ℤ).adjugate := rfl
    rw [hinv]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [matchMatrixSL, matchMatrix, Matrix.adjugate_fin_two]
  refine ⟨hval, ?_⟩
  change (((matchMatrixSL k)⁻¹ : SL₂ ℤ) : Matrix (Fin 2) (Fin 2) ℤ).trace = k
  rw [hval]
  simp [Matrix.trace_fin_two]

/-- For any `g, h ∈ SL₂(R)`, the difference `tr (g * h) - tr (g * h⁻¹)` equals
`2 * tr (g * h) - tr g * tr h`, so its square is the Fricke discriminant form
`(tr g ^ 2 - 4) * (tr h ^ 2 - 4) + 4 * (tr [g, h] - 2)`. -/
theorem trace_mul_sub_trace_mul_inv_sq (g h : SL₂ R) :
    (tr (g * h) - tr (g * h⁻¹)) ^ 2 =
      (tr g ^ 2 - 4) * (tr h ^ 2 - 4) + 4 * (tr (g * h * g⁻¹ * h⁻¹) - 2) := by
  have h1 := SL2.trace_mul_add_trace_mul_inv g h
  have h2 := SL2.fricke_discriminant_form g h
  have hdiff : tr (g * h) - tr (g * h⁻¹) = 2 * tr (g * h) - tr g * tr h := by
    linear_combination -h1
  rw [hdiff]
  exact h2

/-- The Fricke discriminant factorization rewritten in terms of the inverse-product trace
`tr (g * h⁻¹)`. -/
theorem fricke_discriminant_sl2_inv_right (g h : SL₂ R) :
    ((tr g ^ 2 + tr h ^ 2 + tr (g * h⁻¹) ^ 2 - 4) ^ 2 -
        tr g ^ 2 * tr h ^ 2 * tr (g * h⁻¹) ^ 2) =
      (tr (g * h * g⁻¹ * h⁻¹) - 2) *
        (tr g ^ 2 + tr h ^ 2 + tr (g * h⁻¹) ^ 2 - 4 + tr g * tr h * tr (g * h⁻¹)) := by
  have h := fricke_discriminant_sl2 g h⁻¹
  rw [SL2.tr_inv, SL2.trace_commutator_inv_right] at h
  exact h

end CommRingFrickeIdentities

section FieldTraceFrickeBridge

variable {K : Type} [Field K]

/-- Unconditional identification of `ExoticS4.sqTrace` with
`Fricke.tr_mul_inv_trace_eq_tr_sq_div_det`, holding even for singular matrices. -/
theorem sqTrace_eq_tr_sq_div_det (G : Matrix (Fin 2) (Fin 2) K) :
    sqTrace G = G.trace ^ 2 / G.det :=
  tr_mul_inv_trace_eq_tr_sq_div_det G

/-- Bridge between `sqTrace` (`Lib.Algebra.Trace`) and the adjoint Kronecker trace
(`Lib.Algebra.Fricke`): `sqTrace G = tr (G ⊗ₖ (G.adjugate)ᵀ) / det G`. -/
theorem sqTrace_eq_trace_adjoint_div_det (G : Matrix (Fin 2) (Fin 2) K) :
    sqTrace G = (G ⊗ₖ (G.adjugate)ᵀ).trace / G.det := by
  rw [sqTrace_eq_tr_sq_div_det, trace_adjoint_eq_tr_sq]

/-- On determinant-one matrices, `sqTrace G` coincides with both `(tr G)²` and the adjoint
Kronecker trace `tr (G ⊗ₖ (G.adjugate)ᵀ)`. -/
theorem sqTrace_of_det_eq_one {G : Matrix (Fin 2) (Fin 2) K} (hG : G.det = 1) :
    sqTrace G = G.trace ^ 2 ∧ sqTrace G = (G ⊗ₖ (G.adjugate)ᵀ).trace := by
  rw [sqTrace_eq_tr_sq_div_det, hG, div_one, trace_adjoint_eq_tr_sq]
  exact ⟨rfl, rfl⟩

/-- `sqTrace` on `SL₂(K)` is simply `(tr g)²`. -/
theorem sqTrace_coe_sl2 (g : SL₂ K) :
    sqTrace (g : Matrix (Fin 2) (Fin 2) K) = tr g ^ 2 :=
  (sqTrace_of_det_eq_one g.det_coe).1

/-- `sqTrace` of the identity matrix is `4`. -/
theorem sqTrace_one : sqTrace (1 : Matrix (Fin 2) (Fin 2) K) = 4 := by
  rw [sqTrace_eq_tr_sq_div_det, Matrix.det_one, div_one, Matrix.trace_one, Fintype.card_fin]
  norm_num

/-- `sqTrace` is invariant under negation. -/
theorem sqTrace_neg (G : Matrix (Fin 2) (Fin 2) K) : sqTrace (-G) = sqTrace G := by
  rw [sqTrace_eq_tr_sq_div_det, sqTrace_eq_tr_sq_div_det, Matrix.trace_neg, neg_sq,
    Matrix.det_neg, Fintype.card_fin]
  simp

/-- `sqTrace` is invariant under transposition. -/
theorem sqTrace_transpose (G : Matrix (Fin 2) (Fin 2) K) : sqTrace Gᵀ = sqTrace G := by
  rw [sqTrace_eq_tr_sq_div_det, sqTrace_eq_tr_sq_div_det, Matrix.trace_transpose,
    Matrix.det_transpose]

/-- `sqTrace` is invariant under matrix inversion for nonsingular `2 × 2` matrices. -/
theorem sqTrace_inv {G : Matrix (Fin 2) (Fin 2) K} (hG : G.det ≠ 0) :
    sqTrace G⁻¹ = sqTrace G := by
  have hinv : G⁻¹.det = G.det⁻¹ := by
    rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
  have htr : G⁻¹.trace = G.det⁻¹ * G.trace := by
    rw [inv_eq_det_inv_smul_trace_smul_sub, Matrix.trace_smul, Matrix.trace_sub,
      Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul, smul_eq_mul]
    ring
  rw [sqTrace_eq_tr_sq_div_det, sqTrace_eq_tr_sq_div_det, hinv, htr]
  field_simp

/-- `sqTrace` is invariant under `GL₂(K)` conjugation. -/
theorem sqTrace_conj (P : (Matrix (Fin 2) (Fin 2) K)ˣ) (G : Matrix (Fin 2) (Fin 2) K) :
    sqTrace ((P : Matrix (Fin 2) (Fin 2) K) * G * (↑(P⁻¹) : Matrix (Fin 2) (Fin 2) K)) =
      sqTrace G := by
  have hdet : ((P : Matrix (Fin 2) (Fin 2) K) * G * (↑(P⁻¹) : Matrix (Fin 2) (Fin 2) K)).det =
      G.det := by
    rw [Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul, Units.mul_inv,
      Matrix.det_one, one_mul]
  have htr : ((P : Matrix (Fin 2) (Fin 2) K) * G * (↑(P⁻¹) : Matrix (Fin 2) (Fin 2) K)).trace =
      G.trace := by
    rw [Matrix.trace_mul_comm, ← mul_assoc, Units.inv_mul, one_mul]
  rw [sqTrace_eq_tr_sq_div_det, sqTrace_eq_tr_sq_div_det, hdet, htr]

/-- A determinant-one matrix has `sqTrace G = 4` if and only if `tr G = 2 ∨ tr G = -2`. -/
theorem sqTrace_eq_four_iff_of_det_one {G : Matrix (Fin 2) (Fin 2) K} (hG : G.det = 1) :
    sqTrace G = 4 ↔ G.trace = 2 ∨ G.trace = -2 := by
  rw [(sqTrace_of_det_eq_one hG).1]
  have : G.trace ^ 2 = 4 ↔ (G.trace - 2) * (G.trace + 2) = 0 := by
    constructor <;> intro h <;> linear_combination h
  rw [this, mul_eq_zero, sub_eq_zero, add_eq_zero_iff_eq_neg]

/-- The Cayley–Hamilton reciprocal identity `ExoticS4.det_smul_sq_add_det_smul_inv_sq`
expressed directly in terms of the scale-invariant squared trace `sqTrace`. -/
theorem det_smul_sq_add_det_smul_inv_sq_eq_sqTrace {A : Matrix (Fin 2) (Fin 2) K}
    (hA : A.det ≠ 0) :
    A.det⁻¹ • (A * A) + A.det • (A⁻¹ * A⁻¹) =
      (sqTrace A - 2) • (1 : Matrix (Fin 2) (Fin 2) K) := by
  rw [sqTrace_eq_tr_sq_div_det]
  exact det_smul_sq_add_det_smul_inv_sq A hA

/-- For a determinant-one matrix, `A² + A⁻² = (sqTrace A - 2) • 1`. -/
theorem sq_add_inv_sq_of_det_one {A : Matrix (Fin 2) (Fin 2) K} (hA : A.det = 1) :
    A * A + A⁻¹ * A⁻¹ = (sqTrace A - 2) • (1 : Matrix (Fin 2) (Fin 2) K) := by
  have h := det_smul_sq_add_det_smul_inv_sq_eq_sqTrace (A := A) (by rw [hA]; exact one_ne_zero)
  simpa only [hA, inv_one, one_smul] using h

/-- Trace of the squared inverse `A⁻¹ * A⁻¹` in terms of `sqTrace A` and `det A`. -/
theorem trace_inv_mul_inv {A : Matrix (Fin 2) (Fin 2) K} (hA : A.det ≠ 0) :
    (A⁻¹ * A⁻¹).trace = (sqTrace A - 2) / A.det := by
  have htr : (A * A).trace = A.trace ^ 2 - 2 * A.det := by
    have hch := congrArg Matrix.trace (Characters.mul_self_fin_two A)
    simp only [Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin,
      smul_eq_mul, Nat.cast_ofNat] at hch
    linear_combination hch
  rw [inv_mul_inv A, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_one,
    Fintype.card_fin, smul_eq_mul, smul_eq_mul, htr, sqTrace_eq_tr_sq_div_det]
  field_simp
  ring

/-- The unipotent test (`Fricke.unipotent_test`) over a field of characteristic `≠ 2` forces
the lower-left matrix entry `b 1 0` to vanish (so `b` is upper triangular). -/
theorem unipotent_lower_left_eq_zero [NeZero (2 : K)] {b : Matrix (Fin 2) (Fin 2) K}
    (h₁ : (b.trace + b 1 0) ^ 2 = b.trace ^ 2) (h₂ : (b.trace - b 1 0) ^ 2 = b.trace ^ 2) :
    b 1 0 = 0 := by
  have h := unipotent_test h₁ h₂
  have hsq : b 1 0 ^ 2 = 0 := (mul_eq_zero.mp h).resolve_left (NeZero.ne (2 : K))
  exact sq_eq_zero_iff.mp hsq

/-- Over a field, vanishing of the normalized Fricke discriminant `(2 - t)² - 4 = t (t - 4)`
characterizes the non-split/parabolic boundary `t = 0 ∨ t = 4`. -/
theorem discriminant_of_normalized_eq_zero_iff (t : K) :
    (2 - t) ^ 2 - 4 = 0 ↔ t = 0 ∨ t = 4 := by
  rw [discriminant_of_normalized, mul_eq_zero, sub_eq_zero]

/-- Trace of a positive power `w ^ (n + 1)` of a determinant-one matrix via `chebS`
(`ExoticS4.pow_eq_chebS`). -/
theorem trace_pow_eq_chebS {w : Matrix (Fin 2) (Fin 2) K} (hw : w.det = 1) (n : ℕ) :
    (w ^ (n + 1)).trace = chebS w.trace (n + 1) * w.trace - 2 * chebS w.trace n := by
  have h := congrArg Matrix.trace (pow_eq_chebS w hw n)
  simp only [Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin,
    smul_eq_mul, Nat.cast_ofNat] at h
  linear_combination h

/-- Exact compatibility between `ExoticS4.pow_eq_chebS` (`Lib.Algebra.Trace`) and
`SL2.coe_zpow` (`Paper.Characters.Trace`) via `ExoticS4.chebS_eq`. -/
theorem pow_eq_chebS_eq_coe_zpow (w : SL₂ K) (n : ℕ) :
    ((w : Matrix (Fin 2) (Fin 2) K) ^ (n + 1)) =
      (Chebyshev.S K (n : ℤ)).eval (tr w) • (w : Matrix (Fin 2) (Fin 2) K) -
        (Chebyshev.S K ((n : ℤ) - 1)).eval (tr w) • (1 : Matrix (Fin 2) (Fin 2) K) := by
  rw [pow_eq_chebS (w : Matrix (Fin 2) (Fin 2) K) w.det_coe n, chebS_eq, chebS_eq]
  simp only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right]

/-- Base evaluations of `ExoticS4.chebS` at indices `0, 1, 2, 3`. -/
theorem chebS_small_values (s : K) :
    chebS s 0 = 0 ∧ chebS s 1 = 1 ∧ chebS s 2 = s ∧ chebS s 3 = s ^ 2 - 1 := by
  refine ⟨rfl, rfl, ?_, ?_⟩
  · simp [chebS]
  · simp [chebS]; ring

/-- At the parabolic trace `s = 2`, `chebS 2 n = n` for every `n : ℕ`. -/
theorem chebS_two_eq_natCast (n : ℕ) : chebS (2 : K) n = (n : K) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 => simp [chebS]
    | 1 => simp [chebS]
    | m + 2 =>
      have h1 := ih (m + 1) (by omega)
      have h0 := ih m (by omega)
      change (2 : K) * chebS (2 : K) (m + 1) - chebS (2 : K) m = ((m + 2 : ℕ) : K)
      rw [h1, h0]
      push_cast
      ring

/-- Parity of `ExoticS4.chebS` under sign negation:
`chebS (-s) (n + 1) = (-1)^n * chebS s (n + 1)`. -/
theorem chebS_neg (s : K) (n : ℕ) :
    chebS (-s) (n + 1) = (-1 : K) ^ n * chebS s (n + 1) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 => simp [chebS]
    | 1 => simp [chebS]
    | m + 2 =>
      have h1 := ih (m + 1) (by omega)
      have h0 := ih m (by omega)
      change (-s) * chebS (-s) (m + 2) - chebS (-s) (m + 1) =
        (-1 : K) ^ (m + 2) * (s * chebS s (m + 2) - chebS s (m + 1))
      rw [h1, h0]
      ring

/-- At the negative parabolic trace `s = -2`, `chebS (-2) (n + 1) = (-1)^n * (n + 1)`. -/
theorem chebS_neg_two (n : ℕ) :
    chebS (-2 : K) (n + 1) = (-1 : K) ^ n * ((n + 1 : ℕ) : K) := by
  rw [chebS_neg, chebS_two_eq_natCast]

/-- For a determinant-one matrix `w` of trace `2`, every power is an affine linear function
`w ^ (n + 1) = (n + 1) • w - n • 1` (connecting `pow_eq_chebS` and `chebS_two_eq_natCast`). -/
theorem pow_eq_of_det_one_trace_two {w : Matrix (Fin 2) (Fin 2) K} (hw : w.det = 1)
    (htr : w.trace = 2) (n : ℕ) :
    w ^ (n + 1) = ((n + 1 : ℕ) : K) • w - (n : K) • (1 : Matrix (Fin 2) (Fin 2) K) := by
  rw [pow_eq_chebS w hw n, htr, chebS_two_eq_natCast, chebS_two_eq_natCast]

/-- Over any field `K`, the cast match monodromy matrix `matchMatrix k` has `sqTrace = (k : K)²`. -/
theorem sqTrace_map_matchMatrix (k : ℤ) :
    sqTrace ((Int.castRingHom K).mapMatrix (matchMatrix k)) = (k : K) ^ 2 := by
  have hdet : ((Int.castRingHom K).mapMatrix (matchMatrix k)).det = 1 := by
    rw [← RingHom.map_det, det_matchMatrix, map_one]
  have htr : ((Int.castRingHom K).mapMatrix (matchMatrix k)).trace = (k : K) := by
    simp [Matrix.trace_fin_two, matchMatrix]
  rw [(sqTrace_of_det_eq_one hdet).1, htr]

/-- Compatibility between `doubleTwistWord u v` (`Lib.Algebra.Trace`) and the commutator
expression `[u, (u⁻¹ v)²]` (`DoubleTwist.w_eq_commutator`). -/
theorem doubleTwistWord_eq_commutator_mat {u v : Matrix (Fin 2) (Fin 2) K}
    (hu : u.det = 1) (hv : v.det = 1) :
    doubleTwistWord u v =
      u * (u⁻¹ * v) ^ 2 * u⁻¹ * ((u⁻¹ * v) ^ 2)⁻¹ := by
  let U : SL₂ K := ⟨u, hu⟩
  let V : SL₂ K := ⟨v, hv⟩
  have hmul : ∀ A B : SL₂ K, (A * B).val = A.val * B.val := fun _ _ => rfl
  have hpow : ∀ (A : SL₂ K) (n : ℕ), (A ^ n).val = A.val ^ n := fun _ _ => rfl
  have hUinv : (U⁻¹).val = u⁻¹ := (inv_eq_adjugate_of_det_eq_one hu).symm
  have hQval : ((U⁻¹ * V) ^ 2).val = (u⁻¹ * v) ^ 2 := by
    rw [hpow, hmul, hUinv]
  have hQinv : (((U⁻¹ * V) ^ 2)⁻¹).val = ((u⁻¹ * v) ^ 2)⁻¹ := by
    have hdet : ((u⁻¹ * v) ^ 2).det = 1 := by
      rw [← hQval]
      exact ((U⁻¹ * V) ^ 2).det_coe
    rw [inv_eq_adjugate_of_det_eq_one hdet, ← hQval]
    rfl
  have hw := congrArg Subtype.val (Characters.DoubleTwist.w_eq_commutator U V)
  rw [← doubleTwistWord_eq_coe u v hu hv] at hw
  simpa only [hmul, hQval, hUinv, hQinv] using hw

/-- Combining `trace_doubleTwistWord` and `trace_commutator_sub_two`: for equal-trace
determinant-one matrices `u, v`, the double-twist word defect `tr (doubleTwistWord u v) - 2`
equals `(tr (u v⁻¹))² * (tr [u, v] - 2) = -(tr (u v⁻¹))² * det (u v - v u)`. -/
theorem trace_doubleTwistWord_sub_two_eq_commutator {u v : Matrix (Fin 2) (Fin 2) K}
    (hu : u.det = 1) (hv : v.det = 1) (huv : u.trace = v.trace) :
    (doubleTwistWord u v).trace - 2 =
      (u * v⁻¹).trace ^ 2 * ((u * v * u⁻¹ * v⁻¹).trace - 2) ∧
    (doubleTwistWord u v).trace - 2 =
      -((u * v⁻¹).trace ^ 2 * (u * v - v * u).det) := by
  let U : SL₂ K := ⟨u, hu⟩
  let V : SL₂ K := ⟨v, hv⟩
  have htrw := trace_doubleTwistWord u v hu hv u.trace rfl huv.symm
  have hcomm := Characters.DoubleTwist.trace_commutator_eq (u := U) (v := V) (c := u.trace)
    rfl huv.symm
  have hmul : ∀ A B : SL₂ K, (A * B).val = A.val * B.val := fun _ _ => rfl
  have hUinv : (U⁻¹).val = u⁻¹ := (inv_eq_adjugate_of_det_eq_one hu).symm
  have hVinv : (V⁻¹).val = v⁻¹ := (inv_eq_adjugate_of_det_eq_one hv).symm
  have hcomm' : (u * v * u⁻¹ * v⁻¹).trace - 2 =
      ((u * v⁻¹).trace - 2) * ((u * v⁻¹).trace + 2 - u.trace ^ 2) := by
    change (U * V * U⁻¹ * V⁻¹).val.trace - 2 =
      ((U * V⁻¹).val.trace - 2) * ((U * V⁻¹).val.trace + 2 - u.trace ^ 2) at hcomm
    simpa only [hmul, hUinv, hVinv] using hcomm
  have h1 : (doubleTwistWord u v).trace - 2 =
      (u * v⁻¹).trace ^ 2 * ((u * v * u⁻¹ * v⁻¹).trace - 2) := by
    rw [htrw, hcomm']
    ring
  have h2 : (doubleTwistWord u v).trace - 2 =
      -((u * v⁻¹).trace ^ 2 * (u * v - v * u).det) := by
    rw [h1, trace_commutator_sub_two u v hu hv]
    ring
  exact ⟨h1, h2⟩

/-- Functorial pushforward of `ExoticS4.MatchingEquations` along any field homomorphism. -/
theorem matchingEquations_map {F : Type} [Field F] (f : K →+* F)
    {c h C H' x y X Y Z : K} (hm : MatchingEquations c h C H' x y X Y Z) :
    MatchingEquations (f c) (f h) (f C) (f H') (f x) (f y) (f X) (f Y) (f Z) where
  first := by
    simpa only [map_sub, map_add, map_mul, map_pow, map_ofNat] using congrArg f hm.first
  second := by
    simpa only [map_sub, map_add, map_mul, map_pow, map_ofNat] using congrArg f hm.second
  fricke := by
    simpa only [map_sub, map_add, map_mul, map_pow, map_ofNat] using congrArg f hm.fricke

/-- Negating the auxiliary Fricke coordinate `Z` preserves `ExoticS4.MatchingEquations`. -/
theorem matchingEquations_neg_Z {c h C H' x y X Y Z : K}
    (hm : MatchingEquations c h C H' x y X Y Z) :
    MatchingEquations c h C H' x y X Y (-Z) where
  first := hm.first
  second := hm.second
  fricke := by simpa only [neg_sq] using hm.fricke

/-- Realizing `ExoticS4.MatchingEquations` directly from three `SL₂(K)` handle-bar pairs
using `PeripheralTrace.external_trace_of_isUnit` and `SL2.fricke_discriminant_form`. -/
theorem matchingEquations_of_sl2_triples
    (a₁ b₁ l₁ a₂ b₂ l₂ a₃ b₃ : SL₂ K)
    (hc₁ : Commute l₁ (a₁ * b₁)) (hc₂ : Commute l₂ (a₂ * b₂))
    (hreg₁ : tr (a₁ * b₁) ^ 2 ≠ 4) (hreg₂ : tr (a₂ * b₂) ^ 2 ≠ 4)
    (hpoly0 : tr (a₁ * l₁ * a₁⁻¹ * l₁⁻¹) = tr a₁)
    (hpoly1 : tr (a₂ * l₂ * a₂⁻¹ * l₂⁻¹) = tr b₁)
    (hpoly2 : tr a₃ = tr a₂)
    (hpoly0' : tr b₃ = tr a₁)
    (hpoly3 : tr (a₃ * b₃ * a₃⁻¹ * b₃⁻¹) = tr b₂) :
    MatchingEquations
      (tr (a₁ * b₁)) ((tr l₁ ^ 2 - 4) / (tr (a₁ * b₁) ^ 2 - 4))
      (tr (a₂ * b₂)) ((tr l₂ ^ 2 - 4) / (tr (a₂ * b₂) ^ 2 - 4))
      (tr a₁) (tr b₁) (tr a₂) (tr b₂)
      (2 * tr (a₃ * b₃) - tr a₃ * tr b₃) where
  first := by
    have hu : IsUnit (tr (a₁ * b₁) ^ 2 - 4) := isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hreg₁)
    have he := PeripheralTrace.external_trace_of_isUnit a₁ b₁ l₁ hc₁ hu
    rw [hpoly0] at he
    have hne : tr (a₁ * b₁) ^ 2 - 4 ≠ 0 := sub_ne_zero.mpr hreg₁
    field_simp [hne]
    linear_combination he
  second := by
    have hu : IsUnit (tr (a₂ * b₂) ^ 2 - 4) := isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hreg₂)
    have he := PeripheralTrace.external_trace_of_isUnit a₂ b₂ l₂ hc₂ hu
    rw [hpoly1] at he
    have hne : tr (a₂ * b₂) ^ 2 - 4 ≠ 0 := sub_ne_zero.mpr hreg₂
    field_simp [hne]
    linear_combination he
  fricke := by
    have hf := SL2.fricke_discriminant_form a₃ b₃
    rw [hpoly3] at hf
    rw [hpoly2, hpoly0']
    rw [hpoly2, hpoly0'] at hf
    exact hf

end FieldTraceFrickeBridge

/-- **Pillar 1 Package (`FrickeTraceAlgebraPackage`):** unifies `Lib.Algebra.Fricke` and
`Lib.Algebra.Trace` over a field `K`, bundling scale-invariant `sqTrace`, adjoint trace,
Fricke discriminant factorization, normalized eigenvalue quadratic, Cayley–Hamilton reciprocal
identities, Chebyshev powers, double-twist word identities, and match monodromy relations. -/
structure FrickeTraceAlgebraPackage (K : Type) [Field K] : Prop where
  /-- Scale-invariant squared trace equals `tr² / det` and `tr (G ⊗ₖ adjᵀ) / det`. -/
  sqTrace_formulas :
    ∀ G : Matrix (Fin 2) (Fin 2) K,
      sqTrace G = G.trace ^ 2 / G.det ∧
      sqTrace G = (G ⊗ₖ (G.adjugate)ᵀ).trace / G.det
  /-- Scale invariance and conjugation invariance of `sqTrace`. -/
  sqTrace_invariances :
    (∀ (G : Matrix (Fin 2) (Fin 2) K) (a : K), G.det ≠ 0 → a ≠ 0 → sqTrace (a • G) = sqTrace G) ∧
    (∀ (P : (Matrix (Fin 2) (Fin 2) K)ˣ) (G : Matrix (Fin 2) (Fin 2) K),
      sqTrace ((P : Matrix (Fin 2) (Fin 2) K) * G * (↑(P⁻¹) : Matrix (Fin 2) (Fin 2) K)) =
        sqTrace G)
  /-- Fricke discriminant factorization for every `SL₂(K)` pair. -/
  fricke_factorization :
    ∀ g h : SL₂ K,
      ((tr g ^ 2 + tr h ^ 2 + tr (g * h) ^ 2 - 4) ^ 2 -
          tr g ^ 2 * tr h ^ 2 * tr (g * h) ^ 2) =
        (tr (g * h * g⁻¹ * h⁻¹) - 2) *
          (tr g ^ 2 + tr h ^ 2 + tr (g * h) ^ 2 - 4 + tr g * tr h * tr (g * h))
  /-- Cayley–Hamilton reciprocal identity in `sqTrace` form. -/
  cayley_hamilton_reciprocal :
    ∀ A : Matrix (Fin 2) (Fin 2) K, A.det ≠ 0 →
      A.det⁻¹ • (A * A) + A.det • (A⁻¹ * A⁻¹) =
        (sqTrace A - 2) • (1 : Matrix (Fin 2) (Fin 2) K)
  /-- Chebyshev `chebS` power formula matched with `Polynomial.Chebyshev.S`. -/
  chebyshev_powers :
    ∀ (w : SL₂ K) (n : ℕ),
      ((w : Matrix (Fin 2) (Fin 2) K) ^ (n + 1)) =
        (Chebyshev.S K (n : ℤ)).eval (tr w) • (w : Matrix (Fin 2) (Fin 2) K) -
          (Chebyshev.S K ((n : ℤ) - 1)).eval (tr w) • (1 : Matrix (Fin 2) (Fin 2) K)
  /-- Double-twist word trace defect equals `(tr (u v⁻¹))² (tr [u, v] - 2)`. -/
  doubleTwist_defect :
    ∀ {u v : Matrix (Fin 2) (Fin 2) K}, u.det = 1 → v.det = 1 → u.trace = v.trace →
      (doubleTwistWord u v).trace - 2 =
        (u * v⁻¹).trace ^ 2 * ((u * v * u⁻¹ * v⁻¹).trace - 2)
  /-- Match monodromy finite-order identities over `ℤ`. -/
  match_monodromy :
    (matchMatrix 2 * matchMatrix 1) ^ 2 = -1 ∧
    (matchMatrix 1 * matchMatrix 2) ^ 2 = -1 ∧
    matchMatrix 1 ^ 3 = -1 ∧
    matchMatrix 0 ^ 2 = -1

/-- Canonical construction of `FrickeTraceAlgebraPackage` over any field `K`. -/
theorem frickeTraceAlgebraPackage (K : Type) [Field K] : FrickeTraceAlgebraPackage K where
  sqTrace_formulas G := ⟨sqTrace_eq_tr_sq_div_det G, sqTrace_eq_trace_adjoint_div_det G⟩
  sqTrace_invariances := ⟨fun G a hG ha => sqTrace_smul G hG a ha, sqTrace_conj⟩
  fricke_factorization := fricke_discriminant_sl2
  cayley_hamilton_reciprocal _ hA := det_smul_sq_add_det_smul_inv_sq_eq_sqTrace hA
  chebyshev_powers := pow_eq_chebS_eq_coe_zpow
  doubleTwist_defect hu hv huv := (trace_doubleTwistWord_sub_two_eq_commutator hu hv huv).1
  match_monodromy :=
    ⟨matchMatrix_two_one_sq, matchMatrix_one_two_sq, matchMatrix_one_cube, matchMatrix_zero_sq⟩

end FrickeTraceAlgebraSection

/-! ### 2. Peripheral Trace Matching & Integral Meridian Intertwiners -/

section PeripheralIntegralMeridianSection

open ExoticS4.PeripheralTrace ExoticS4.Characters ExoticS4.Characters.SL2

section RingPeripheralAlgebra

variable {R : Type*} [CommRing R]

local notation "MatR" => Matrix (Fin 2) (Fin 2) R

/-- `SL₂(R)` specialization of `PeripheralTrace.centralizer_trace_formula`: the determinant
factors simplify to `1`. -/
theorem centralizer_trace_formula_sl2 (m : SL₂ R) (L : MatR) (hc : Commute L (m : MatR)) :
    (tr m ^ 2 - 4) • L =
      ((tr m ^ 2 - 2) * L.trace - tr m * ((m : MatR) * L).trace) • (1 : MatR) +
        (2 * ((m : MatR) * L).trace - tr m * L.trace) • (m : MatR) := by
  have h := centralizer_trace_formula (m : MatR) L hc
  rw [m.det_coe, mul_one, mul_one] at h
  exact h

/-- For a commuting pair `(m, l)` in `SL₂(R)`, the Fricke coefficient
`u = 2 tr (m * l) - tr m * tr l` satisfies `u² = (tr m² - 4) (tr l² - 4)`. -/
theorem commuting_fricke_coeff_sq (m l : SL₂ R) (hc : Commute l m) :
    (2 * tr (m * l) - tr m * tr l) ^ 2 = (tr m ^ 2 - 4) * (tr l ^ 2 - 4) := by
  have hcomm : m * l * m⁻¹ * l⁻¹ = 1 := by
    rw [show m * l = l * m from hc.eq.symm, mul_assoc l m m⁻¹, mul_inv_cancel, mul_one,
      mul_inv_cancel]
  simpa only [hcomm, tr_one, sub_self, mul_zero, add_zero] using SL2.fricke_discriminant_form m l

/-- Invariance of the regular external-circle trace formula under inverting the longitude `l`. -/
theorem external_trace_of_isUnit_inv_longitude (a b l : SL₂ R) (hc : Commute l (a * b))
    (hreg : IsUnit (tr (a * b) ^ 2 - 4)) :
    (tr (a * b) ^ 2 - 4) * (tr (a * l⁻¹ * a⁻¹ * l⁻¹⁻¹) - 2) =
      (tr l ^ 2 - 4) *
        (tr a ^ 2 + tr b ^ 2 + tr (a * b) ^ 2 - tr (a * b) * tr a * tr b - 4) := by
  rw [SL2.trace_commutator_inv_right]
  exact external_trace_of_isUnit a b l hc hreg

/-- Over any commutative ring, if `tr (a * b) ^ 2 - 4` is a unit and the commutator trace
`tr [a, b]` equals `2`, then every longitude commuting with `a * b` satisfies `tr [a, l] = 2`. -/
theorem external_trace_eq_two_of_commutator_two (a b l : SL₂ R) (hc : Commute l (a * b))
    (hreg : IsUnit (tr (a * b) ^ 2 - 4)) (hcomm : tr (a * b * a⁻¹ * b⁻¹) = 2) :
    tr (a * l * a⁻¹ * l⁻¹) = 2 := by
  have he := external_trace_of_isUnit a b l hc hreg
  have hq : tr a ^ 2 + tr b ^ 2 + tr (a * b) ^ 2 - tr (a * b) * tr a * tr b - 4 = 0 := by
    have htr := SL2.trace_commutator a b
    linear_combination -htr + hcomm
  rw [hq, mul_zero] at he
  have hzero : tr (a * l * a⁻¹ * l⁻¹) - 2 = 0 := by
    apply hreg.mul_left_cancel
    simpa only [mul_zero] using he
  exact sub_eq_zero.mp hzero

/-- Over any commutative ring, if `tr (a * b) ^ 2 - 4` is a unit and the longitude `l` is
parabolic (`tr l ^ 2 = 4`), then `tr [a, l] = 2`. -/
theorem external_trace_eq_two_of_parabolic_longitude (a b l : SL₂ R) (hc : Commute l (a * b))
    (hreg : IsUnit (tr (a * b) ^ 2 - 4)) (hpar : tr l ^ 2 = 4) :
    tr (a * l * a⁻¹ * l⁻¹) = 2 := by
  have he := external_trace_of_isUnit a b l hc hreg
  rw [hpar, sub_self, zero_mul] at he
  have hzero : tr (a * l * a⁻¹ * l⁻¹) - 2 = 0 := by
    apply hreg.mul_left_cancel
    simpa only [mul_zero] using he
  exact sub_eq_zero.mp hzero

/-- Pushing forward a matrix intertwining equation `M * C = C * N` along a ring homomorphism
`f : R →+* S` produces a unit in `GL₂(S)` intertwining the mapped matrices. -/
theorem intertwine_mapMatrix {S : Type*} [CommRing S] (f : R →+* S)
    {M N : MatR} {C : MatRˣ} (hC : M * (C : MatR) = (C : MatR) * N) :
    let Cf : (Matrix (Fin 2) (Fin 2) S)ˣ := Units.map f.mapMatrix.toMonoidHom C
    f.mapMatrix M * (Cf : Matrix (Fin 2) (Fin 2) S) =
      (Cf : Matrix (Fin 2) (Fin 2) S) * f.mapMatrix N := by
  dsimp only
  have h := congrArg f.mapMatrix hC
  have hCf : ((Units.map f.mapMatrix.toMonoidHom C : (Matrix (Fin 2) (Fin 2) S)ˣ) :
      Matrix (Fin 2) (Fin 2) S) = f.mapMatrix (C : MatR) := rfl
  rw [hCf]
  simpa only [map_mul] using h

/-- Pushing forward an `SL₂` intertwining relation along `SpecialLinearGroup.map f`. -/
theorem intertwine_map_sl2 {S : Type*} [CommRing S] (f : R →+* S)
    {m n : SL₂ R} {C : MatRˣ} (hC : (m : MatR) * (C : MatR) = (C : MatR) * (n : MatR)) :
    let Cf : (Matrix (Fin 2) (Fin 2) S)ˣ := Units.map f.mapMatrix.toMonoidHom C
    ((SpecialLinearGroup.map f m : SL₂ S) : Matrix (Fin 2) (Fin 2) S) *
        (Cf : Matrix (Fin 2) (Fin 2) S) =
      (Cf : Matrix (Fin 2) (Fin 2) S) *
        ((SpecialLinearGroup.map f n : SL₂ S) : Matrix (Fin 2) (Fin 2) S) := by
  have hm : ((SpecialLinearGroup.map f m : SL₂ S) : Matrix (Fin 2) (Fin 2) S) =
      f.mapMatrix (m : MatR) := rfl
  have hn : ((SpecialLinearGroup.map f n : SL₂ S) : Matrix (Fin 2) (Fin 2) S) =
      f.mapMatrix (n : MatR) := rfl
  rw [hm, hn]
  exact intertwine_mapMatrix f hC

/-- A matrix `C ∈ GL₂(R)` intertwining two group representations `ρ, σ : G →* SL₂(R)` on a
generating set `S` intertwines them on the entire subgroup `Subgroup.closure S`. -/
theorem intertwine_closure {G : Type*} [Group G] (ρ σ : G →* SL₂ R) (C : MatRˣ)
    {S : Set G} (hS : ∀ g ∈ S, (ρ g : MatR) * (C : MatR) = (C : MatR) * (σ g : MatR))
    {w : G} (hw : w ∈ Subgroup.closure S) :
    (ρ w : MatR) * (C : MatR) = (C : MatR) * (σ w : MatR) := by
  have hmul : ∀ A B : SL₂ R, ((A * B : SL₂ R) : MatR) = (A : MatR) * (B : MatR) := fun _ _ => rfl
  have hone : ((1 : SL₂ R) : MatR) = (1 : MatR) := rfl
  induction hw using Subgroup.closure_induction with
  | mem x hx => exact hS x hx
  | one => simp
  | mul x y _ _ ihx ihy =>
    rw [map_mul, map_mul, hmul, hmul, mul_assoc, ihy, ← mul_assoc, ihx, mul_assoc]
  | inv x _ ihx =>
    have h1 : (ρ x⁻¹ : MatR) * (C : MatR) * (σ x : MatR) = (C : MatR) := by
      rw [mul_assoc, ← ihx, ← mul_assoc, ← hmul, ← map_mul, inv_mul_cancel, map_one, hone, one_mul]
    calc
      (ρ x⁻¹ : MatR) * (C : MatR)
        = (ρ x⁻¹ : MatR) * (C : MatR) * ((σ x : MatR) * (σ x⁻¹ : MatR)) := by
            rw [← hmul, ← map_mul, mul_inv_cancel, map_one, hone, mul_one]
      _ = ((ρ x⁻¹ : MatR) * (C : MatR) * (σ x : MatR)) * (σ x⁻¹ : MatR) := by rw [← mul_assoc]
      _ = (C : MatR) * (σ x⁻¹ : MatR) := by rw [h1]

/-- Two representations `ρ, σ : G →* SL₂(R)` are globally `GL₂(R)`-intertwined if there is a
single unit `C : (Matrix (Fin 2) (Fin 2) R)ˣ` conjugating every `σ g` to `ρ g`. -/
def AreIntertwined {G : Type*} [Group G] (ρ σ : G →* SL₂ R) : Prop :=
  ∃ C : MatRˣ, ∀ g, (ρ g : MatR) * (C : MatR) = (C : MatR) * (σ g : MatR)

/-- `AreIntertwined` is reflexive. -/
theorem areIntertwined_refl {G : Type*} [Group G] (ρ : G →* SL₂ R) : AreIntertwined ρ ρ :=
  ⟨1, fun g => by simp⟩

/-- `AreIntertwined` is symmetric. -/
theorem areIntertwined_symm {G : Type*} [Group G] {ρ σ : G →* SL₂ R}
    (h : AreIntertwined ρ σ) : AreIntertwined σ ρ := by
  obtain ⟨C, hC⟩ := h
  refine ⟨C⁻¹, fun g => ?_⟩
  have hg := hC g
  calc
    (σ g : MatR) * (↑(C⁻¹) : MatR)
      = (↑(C⁻¹) : MatR) * ((C : MatR) * (σ g : MatR)) * (↑(C⁻¹) : MatR) := by
          simp [← mul_assoc]
    _ = (↑(C⁻¹) : MatR) * ((ρ g : MatR) * (C : MatR)) * (↑(C⁻¹) : MatR) := by rw [← hg]
    _ = (↑(C⁻¹) : MatR) * (ρ g : MatR) := by simp [mul_assoc]

/-- `AreIntertwined` is transitive. -/
theorem areIntertwined_trans {G : Type*} [Group G] {ρ σ τ : G →* SL₂ R}
    (h1 : AreIntertwined ρ σ) (h2 : AreIntertwined σ τ) : AreIntertwined ρ τ := by
  obtain ⟨C₁, hC₁⟩ := h1
  obtain ⟨C₂, hC₂⟩ := h2
  refine ⟨C₁ * C₂, fun g => ?_⟩
  rw [Units.val_mul, ← mul_assoc, hC₁ g, mul_assoc, hC₂ g, ← mul_assoc]

/-- `AreIntertwined` implies equality of all traces. -/
theorem tr_eq_of_areIntertwined {G : Type*} [Group G] {ρ σ : G →* SL₂ R}
    (h : AreIntertwined ρ σ) (g : G) : tr (ρ g) = tr (σ g) := by
  obtain ⟨C, hC⟩ := h
  have hconj : (ρ g : MatR) = (C : MatR) * (σ g : MatR) * (↑(C⁻¹) : MatR) := by
    rw [← hC g, mul_assoc, Units.mul_inv, mul_one]
  change (ρ g : MatR).trace = (σ g : MatR).trace
  rw [hconj, Matrix.trace_mul_comm, ← mul_assoc, Units.inv_mul, one_mul]

/-- `AreIntertwined` pushes forward functorially along any ring homomorphism `f : R →+* S`. -/
theorem areIntertwined_map {G S : Type*} [Group G] [CommRing S] (f : R →+* S)
    {ρ σ : G →* SL₂ R} (h : AreIntertwined ρ σ) :
    AreIntertwined ((SpecialLinearGroup.map f).comp ρ) ((SpecialLinearGroup.map f).comp σ) := by
  obtain ⟨C, hC⟩ := h
  exact ⟨Units.map f.mapMatrix.toMonoidHom C, fun g => intertwine_map_sl2 f (hC g)⟩

/-- `AreIntertwined` pulls back functorially along any group homomorphism `f : H →* G`. -/
theorem areIntertwined_comp {G H : Type*} [Group G] [Group H] (f : H →* G)
    {ρ σ : G →* SL₂ R} (h : AreIntertwined ρ σ) :
    AreIntertwined (ρ.comp f) (σ.comp f) := by
  obtain ⟨C, hC⟩ := h
  exact ⟨C, fun x => hC (f x)⟩

/-- `AreIntertwined` preserves commutator traces for all pairs of group elements. -/
theorem tr_commutator_eq_of_areIntertwined {G : Type*} [Group G] {ρ σ : G →* SL₂ R}
    (h : AreIntertwined ρ σ) (g k : G) :
    tr (ρ ⁅g, k⁆) = tr (σ ⁅g, k⁆) :=
  tr_eq_of_areIntertwined h ⁅g, k⁆

/-- Conjugating a centralizer element by an intertwiner `m * C = C * n` transfers it into
the centralizer of `m`. -/
theorem commute_conj_of_intertwine {m n L : MatR} {C : MatRˣ}
    (hC : m * (C : MatR) = (C : MatR) * n) (hL : Commute L n) :
    Commute ((C : MatR) * L * (↑(C⁻¹) : MatR)) m := by
  change ((C : MatR) * L * (↑(C⁻¹) : MatR)) * m = m * ((C : MatR) * L * (↑(C⁻¹) : MatR))
  have hm : (↑(C⁻¹) : MatR) * m = n * (↑(C⁻¹) : MatR) := by
    calc
      (↑(C⁻¹) : MatR) * m
        = (↑(C⁻¹) : MatR) * (m * (C : MatR)) * (↑(C⁻¹) : MatR) := by simp [mul_assoc]
      _ = (↑(C⁻¹) : MatR) * ((C : MatR) * n) * (↑(C⁻¹) : MatR) := by rw [hC]
      _ = n * (↑(C⁻¹) : MatR) := by simp [← mul_assoc]
  calc
    ((C : MatR) * L * (↑(C⁻¹) : MatR)) * m
      = (C : MatR) * L * ((↑(C⁻¹) : MatR) * m) := by simp only [mul_assoc]
    _ = (C : MatR) * (L * n) * (↑(C⁻¹) : MatR) := by rw [hm]; simp only [mul_assoc]
    _ = (C : MatR) * (n * L) * (↑(C⁻¹) : MatR) := by rw [hL.eq]
    _ = ((C : MatR) * n) * L * (↑(C⁻¹) : MatR) := by simp only [mul_assoc]
    _ = (m * (C : MatR)) * L * (↑(C⁻¹) : MatR) := by rw [← hC]
    _ = m * ((C : MatR) * L * (↑(C⁻¹) : MatR)) := by simp only [mul_assoc]

/-- The centralizer trace formula for the inverse meridian `m⁻¹` flips the sign of the
`m`-coefficient. -/
theorem centralizer_trace_formula_inv_sl2 (m : SL₂ R) (L : MatR) (hc : Commute L (m : MatR)) :
    (tr m ^ 2 - 4) • L =
      ((tr m ^ 2 - 2) * L.trace - tr m * ((m⁻¹ : SL₂ R) * L).trace) • (1 : MatR) +
        (2 * ((m⁻¹ : SL₂ R) * L).trace - tr m * L.trace) • (m⁻¹ : SL₂ R) := by
  have hc' : Commute L (m⁻¹ : SL₂ R) := by
    change L * (m⁻¹ : SL₂ R) = (m⁻¹ : SL₂ R) * L
    rw [SL2.coe_inv_eq, mul_sub, sub_mul, Matrix.mul_smul, Matrix.smul_mul, mul_one, one_mul,
      hc.eq]
  simpa only [SL2.tr_inv] using centralizer_trace_formula_sl2 m⁻¹ L hc'

end RingPeripheralAlgebra

section LocalRingIntegralPeripheral

variable {O : Type*} [CommRing O] [IsLocalRing O]

local notation "MatO" => Matrix (Fin 2) (Fin 2) O

/-- **Unified Local-Ring Peripheral Intertwiner Theorem (bridging `IntegralMeridian` +
`PeripheralTrace`):** over ANY local ring `O`, two representations `ρ, σ : Γ →* SL₂(O)` of a
commutative peripheral group `Γ` with equal traces and a regular meridian
(`IsUnit (tr (ρ m) ^ 2 - 4)`) are intertwined by a single integral matrix `C ∈ GL₂(O)`. -/
theorem exists_integral_peripheral_intertwiner {Γ : Type*} [CommGroup Γ]
    (ρ σ : Γ →* SL₂ O) (m : Γ)
    (htr : ∀ g, tr (ρ g) = tr (σ g))
    (hreg : IsUnit (tr (ρ m) ^ 2 - 4)) :
    AreIntertwined ρ σ := by
  obtain ⟨C, hC⟩ := exists_integral_meridian_intertwiner (ρ m) (σ m) (htr m) hreg
  refine ⟨C, fun g => ?_⟩
  have hmul : ∀ A B : SL₂ O, ((A * B : SL₂ O) : MatO) = (A : MatO) * (B : MatO) := fun _ _ => rfl
  have hcomm (τ : Γ →* SL₂ O) : Commute (τ g : MatO) (τ m : MatO) := by
    change (τ g : MatO) * (τ m : MatO) = (τ m : MatO) * (τ g : MatO)
    rw [← hmul, ← hmul, ← map_mul, ← map_mul, mul_comm g m]
  apply intertwines_of_trace_pairings_of_unit (ρ m) (σ m) (ρ g : MatO) (σ g : MatO) (C : MatO)
    (htr m) hreg hC (hcomm ρ) (hcomm σ) (htr g)
  have hmg := htr (m * g)
  simpa only [SL2.tr, map_mul, hmul] using hmg

/-- **Dual-Fiber Specialization Theorem (X l.1195–1198, 1397–1405):** over a local ring `O`,
regular peripheral trace matching simultaneously intertwines the generic-fiber representations
(along any ring hom `ι : O →+* K`) AND the residue-fiber representations (along `residue O`). -/
theorem exists_integral_peripheral_intertwiner_both_fibers {Γ K : Type*} [CommGroup Γ]
    [CommRing K] (ι : O →+* K) (ρ σ : Γ →* SL₂ O) (m : Γ)
    (htr : ∀ g, tr (ρ g) = tr (σ g))
    (hreg : IsUnit (tr (ρ m) ^ 2 - 4)) :
    ∃ C : MatOˣ,
      (∀ g, (ρ g : MatO) * (C : MatO) = (C : MatO) * (σ g : MatO)) ∧
      AreIntertwined ((SpecialLinearGroup.map ι).comp ρ) ((SpecialLinearGroup.map ι).comp σ) ∧
      AreIntertwined ((SpecialLinearGroup.map (residue O)).comp ρ)
        ((SpecialLinearGroup.map (residue O)).comp σ) := by
  obtain ⟨C, hC⟩ := exists_integral_peripheral_intertwiner ρ σ m htr hreg
  exact ⟨C, hC, areIntertwined_map ι ⟨C, hC⟩, areIntertwined_map (residue O) ⟨C, hC⟩⟩

/-- Over a local ring `O`, regularity of a meridian trace `tr m` is equivalent to the residue
squared trace being different from `4`. -/
theorem isUnit_meridian_disc_iff_residue_sq_ne_four (m : SL₂ O) :
    IsUnit (tr m ^ 2 - 4) ↔ (residue O (tr m)) ^ 2 ≠ 4 := by
  rw [← residue_ne_zero_iff_isUnit, map_sub, map_pow, map_ofNat, sub_ne_zero]

/-- **Valuation-Subring Peripheral Intertwiner Theorem (bridging `IntegralMeridian`,
`PeripheralTrace`, and `SelectedLinkBranch`):** over any `ValuationSubring K`, equal traces and
residue condition `(residue V (tr (ρ m))) ^ 2 ≠ 4` produce a single `GL₂(V)` intertwiner matching
both the generic fiber over `K` and the residue fiber over `ResidueField V`. -/
theorem exists_valuation_peripheral_intertwiner {Γ K : Type*} [CommGroup Γ] [Field K]
    (V : ValuationSubring K) (ρ σ : Γ →* SL₂ V) (m : Γ)
    (htr : ∀ g, tr (ρ g) = tr (σ g))
    (hres : (residue V (tr (ρ m))) ^ 2 ≠ 4) :
    ∃ C : (Matrix (Fin 2) (Fin 2) V)ˣ,
      (∀ g, (ρ g : Matrix (Fin 2) (Fin 2) V) * (C : Matrix (Fin 2) (Fin 2) V) =
        (C : Matrix (Fin 2) (Fin 2) V) * (σ g : Matrix (Fin 2) (Fin 2) V)) ∧
      AreIntertwined ((SpecialLinearGroup.map V.subtype).comp ρ)
        ((SpecialLinearGroup.map V.subtype).comp σ) ∧
      AreIntertwined ((SpecialLinearGroup.map (residue V)).comp ρ)
        ((SpecialLinearGroup.map (residue V)).comp σ) :=
  exists_integral_peripheral_intertwiner_both_fibers V.subtype ρ σ m htr
    ((isUnit_meridian_disc_iff_residue_sq_ne_four (ρ m)).mpr hres)

/-- Residue specialization of `IntegralMeridian.exists_integral_meridian_intertwiner`:
an integral meridian intertwiner over a local ring `O` descends to a `GL₂(ResidueField O)`
intertwiner on the residue fiber. -/
theorem exists_integral_meridian_intertwiner_residue (m n : SL₂ O)
    (hm : tr m = tr n) (hreg : IsUnit (tr m ^ 2 - 4)) :
    ∃ C : (Matrix (Fin 2) (Fin 2) (ResidueField O))ˣ,
      ((residue O).mapMatrix (m : MatO)) * (C : Matrix (Fin 2) (Fin 2) (ResidueField O)) =
      (C : Matrix (Fin 2) (Fin 2) (ResidueField O)) * ((residue O).mapMatrix (n : MatO)) := by
  obtain ⟨C, hC⟩ := exists_integral_meridian_intertwiner m n hm hreg
  refine ⟨Units.map (residue O).mapMatrix.toMonoidHom C, ?_⟩
  exact intertwine_mapMatrix (residue O) (C := C) hC

/-- Symmetry of `exists_integral_meridian_intertwiner` over a local ring `O`. -/
theorem exists_integral_meridian_intertwiner_symm (m n : SL₂ O)
    (hm : tr m = tr n) (hreg : IsUnit (tr m ^ 2 - 4)) :
    ∃ C : MatOˣ, (n : MatO) * (C : MatO) = (C : MatO) * (m : MatO) := by
  have hreg' : IsUnit (tr n ^ 2 - 4) := by rw [← hm]; exact hreg
  exact exists_integral_meridian_intertwiner n m hm.symm hreg'

end LocalRingIntegralPeripheral

section FieldPeripheralAlgebra

variable {K : Type*} [Field K]

local notation "MatK" => Matrix (Fin 2) (Fin 2) K

/-- Explicit centralizer formula over a field `K`: every matrix `L` commuting with a regular
element `m ∈ SL₂(K)` (`tr m ^ 2 ≠ 4`) is uniquely given by its trace pairings with `1` and `m`. -/
theorem centralizer_eq_linear_comb_field (m : SL₂ K) (L : MatK)
    (hreg : tr m ^ 2 ≠ 4) (hc : Commute L (m : MatK)) :
    L = (((tr m ^ 2 - 2) * L.trace - tr m * ((m : MatK) * L).trace) / (tr m ^ 2 - 4)) •
          (1 : MatK) +
        ((2 * ((m : MatK) * L).trace - tr m * L.trace) / (tr m ^ 2 - 4)) • (m : MatK) := by
  have hne : tr m ^ 2 - 4 ≠ 0 := sub_ne_zero.mpr hreg
  have hf := centralizer_trace_formula_sl2 m L hc
  have h1 := congrArg ((tr m ^ 2 - 4)⁻¹ • ·) hf
  simp only [smul_smul, inv_mul_cancel₀ hne, one_smul, smul_add] at h1
  simpa only [div_eq_inv_mul] using h1

/-- Explicit external-circle trace defect over a field `K` on the regular meridian locus
`tr (a * b) ^ 2 ≠ 4` (X l.2135–2136). -/
theorem external_trace_div_field (a b l : SL₂ K) (hc : Commute l (a * b))
    (hreg : tr (a * b) ^ 2 ≠ 4) :
    tr (a * l * a⁻¹ * l⁻¹) - 2 =
      ((tr l ^ 2 - 4) / (tr (a * b) ^ 2 - 4)) *
        (tr a ^ 2 + tr b ^ 2 + tr (a * b) ^ 2 - tr (a * b) * tr a * tr b - 4) := by
  have hu : IsUnit (tr (a * b) ^ 2 - 4) := isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hreg)
  have he := external_trace_of_isUnit a b l hc hu
  have hne : tr (a * b) ^ 2 - 4 ≠ 0 := sub_ne_zero.mpr hreg
  field_simp [hne]
  linear_combination he

/-- Over a field of characteristic `≠ 2`, any matrix `L` commuting with a regular `m ∈ SL₂(K)`
whose trace pairing satisfies `2 tr (m L) = tr m * tr L` is a scalar multiple of the identity. -/
theorem centralizer_scalar_of_trace_pairing_zero [NeZero (2 : K)] (m : SL₂ K) (L : MatK)
    (hreg : tr m ^ 2 ≠ 4) (hc : Commute L (m : MatK))
    (hpair : 2 * ((m : MatK) * L).trace = tr m * L.trace) :
    L = (L.trace / 2) • (1 : MatK) := by
  have h := centralizer_eq_linear_comb_field m L hreg hc
  have hzero : 2 * ((m : MatK) * L).trace - tr m * L.trace = 0 := sub_eq_zero.mpr hpair
  have hne : tr m ^ 2 - 4 ≠ 0 := sub_ne_zero.mpr hreg
  have h2 : (2 : K) ≠ 0 := NeZero.ne 2
  have hcoeff : ((tr m ^ 2 - 2) * L.trace - tr m * ((m : MatK) * L).trace) / (tr m ^ 2 - 4) =
      L.trace / 2 := by
    field_simp [hne, h2]
    linear_combination -tr m * hpair
  rw [hzero, zero_div, zero_smul, add_zero, hcoeff] at h
  exact h

/-- Over a field `K : Type`, `AreIntertwined` implies equality of all `sqTrace` values. -/
theorem sqTrace_eq_of_areIntertwined {K₀ : Type} [Field K₀] {G : Type*} [Group G]
    {ρ σ : G →* SL₂ K₀} (h : AreIntertwined ρ σ) (g : G) :
    ExoticS4.sqTrace (ρ g : Matrix (Fin 2) (Fin 2) K₀) =
      ExoticS4.sqTrace (σ g : Matrix (Fin 2) (Fin 2) K₀) := by
  rw [sqTrace_coe_sl2, sqTrace_coe_sl2, tr_eq_of_areIntertwined h g]

/-- Over a field `K`, two peripheral representations `ρ, σ : Γ →* SL₂(K)` with a regular meridian
`tr (ρ m) ^ 2 ≠ 4` are `GL₂(K)`-intertwined if and only if they have the same trace function. -/
theorem areIntertwined_iff_tr_eq_of_regular {Γ : Type*} [CommGroup Γ]
    (ρ σ : Γ →* SL₂ K) (m : Γ) (hreg : tr (ρ m) ^ 2 ≠ 4) :
    AreIntertwined ρ σ ↔ ∀ g, tr (ρ g) = tr (σ g) :=
  ⟨fun h g => tr_eq_of_areIntertwined h g,
   fun htr => exists_peripheral_intertwiner ρ σ m htr hreg⟩

/-- Over a field `K`, two regular meridians `m, n ∈ SL₂(K)` are `GL₂(K)`-conjugate if and only
if `tr m = tr n`. -/
theorem meridian_conjugate_iff_tr_eq (m n : SL₂ K) (hreg : tr m ^ 2 ≠ 4) :
    (∃ C : MatKˣ, (m : MatK) * (C : MatK) = (C : MatK) * (n : MatK)) ↔ tr m = tr n := by
  constructor
  · rintro ⟨C, hC⟩
    have hconj : (m : MatK) = (C : MatK) * (n : MatK) * (↑(C⁻¹) : MatK) := by
      rw [← hC, mul_assoc, Units.mul_inv, mul_one]
    change (m : MatK).trace = (n : MatK).trace
    rw [hconj, Matrix.trace_mul_comm, ← mul_assoc, Units.inv_mul, one_mul]
  · intro htr
    exact exists_meridian_intertwiner m n htr hreg

/-- Over a local ring `O`, two peripheral representations `ρ, σ : Γ →* SL₂(O)` with a regular
meridian (`IsUnit (tr (ρ m) ^ 2 - 4)`) are `GL₂(O)`-intertwined iff they have identical traces. -/
theorem areIntertwined_iff_tr_eq_localRing {O Γ : Type*} [CommRing O] [IsLocalRing O]
    [CommGroup Γ] (ρ σ : Γ →* SL₂ O) (m : Γ) (hreg : IsUnit (tr (ρ m) ^ 2 - 4)) :
    AreIntertwined ρ σ ↔ ∀ g, tr (ρ g) = tr (σ g) :=
  ⟨fun h g => tr_eq_of_areIntertwined h g,
   fun htr => exists_integral_peripheral_intertwiner ρ σ m htr hreg⟩

end FieldPeripheralAlgebra

/-- **Pillar 2 Package (`PeripheralIntegralMeridianPackage`):** unifies
`Lib.Algebra.PeripheralTrace` and `Lib.Algebra.IntegralMeridian` for a field `K` and a valuation
subring `V`, bundling centralizer reconstruction, cleared and field external-circle identities,
field peripheral equivalence, and dual-fiber integral peripheral intertwiners over `V`. -/
structure PeripheralIntegralMeridianPackage (K : Type) [Field K] (V : ValuationSubring K) :
    Prop where
  /-- Explicit centralizer reconstruction over `K` on the regular meridian locus. -/
  centralizer_field :
    ∀ (m : SL₂ K) (L : Matrix (Fin 2) (Fin 2) K), tr m ^ 2 ≠ 4 →
      Commute L (m : Matrix (Fin 2) (Fin 2) K) →
      L = (((tr m ^ 2 - 2) * L.trace - tr m * ((m : Matrix (Fin 2) (Fin 2) K) * L).trace) /
            (tr m ^ 2 - 4)) • (1 : Matrix (Fin 2) (Fin 2) K) +
          ((2 * ((m : Matrix (Fin 2) (Fin 2) K) * L).trace - tr m * L.trace) /
            (tr m ^ 2 - 4)) • (m : Matrix (Fin 2) (Fin 2) K)
  /-- Cleared external-circle trace identity over `V`. -/
  external_cleared_V :
    ∀ (a b l : SL₂ V), Commute l (a * b) →
      (tr (a * b) ^ 2 - 4) ^ 2 * (tr (a * l * a⁻¹ * l⁻¹) - 2) =
        (tr (a * b) ^ 2 - 4) * (tr l ^ 2 - 4) *
          (tr a ^ 2 + tr b ^ 2 + tr (a * b) ^ 2 - tr (a * b) * tr a * tr b - 4)
  /-- Regular external-circle trace formula over `K`. -/
  external_field :
    ∀ (a b l : SL₂ K), Commute l (a * b) → tr (a * b) ^ 2 ≠ 4 →
      tr (a * l * a⁻¹ * l⁻¹) - 2 =
        ((tr l ^ 2 - 4) / (tr (a * b) ^ 2 - 4)) *
          (tr a ^ 2 + tr b ^ 2 + tr (a * b) ^ 2 - tr (a * b) * tr a * tr b - 4)
  /-- Field peripheral conjugacy equivalence on any commutative peripheral group. -/
  field_peripheral_iff :
    ∀ {Γ : Type} [CommGroup Γ] (ρ σ : Γ →* SL₂ K) (m : Γ), tr (ρ m) ^ 2 ≠ 4 →
      (AreIntertwined ρ σ ↔ ∀ g, tr (ρ g) = tr (σ g))
  /-- Integral peripheral intertwiner over `V` matching both generic (`K`) and residue fibers. -/
  valuation_dual_fiber :
    ∀ {Γ : Type} [CommGroup Γ] (ρ σ : Γ →* SL₂ V) (m : Γ),
      (∀ g, tr (ρ g) = tr (σ g)) → (residue V (tr (ρ m))) ^ 2 ≠ 4 →
      AreIntertwined ρ σ ∧
      AreIntertwined ((SpecialLinearGroup.map V.subtype).comp ρ)
        ((SpecialLinearGroup.map V.subtype).comp σ) ∧
      AreIntertwined ((SpecialLinearGroup.map (residue V)).comp ρ)
        ((SpecialLinearGroup.map (residue V)).comp σ)

/-- Canonical construction of `PeripheralIntegralMeridianPackage` for any field `K` and valuation
subring `V`. -/
theorem peripheralIntegralMeridianPackage (K : Type) [Field K] (V : ValuationSubring K) :
    PeripheralIntegralMeridianPackage K V where
  centralizer_field := centralizer_eq_linear_comb_field
  external_cleared_V a b l hc := external_trace_cleared a b l hc
  external_field := external_trace_div_field
  field_peripheral_iff := areIntertwined_iff_tr_eq_of_regular
  valuation_dual_fiber ρ σ m htr hres := by
    obtain ⟨C, hC, hK, hR⟩ := exists_valuation_peripheral_intertwiner V ρ σ m htr hres
    exact ⟨⟨C, hC⟩, hK, hR⟩

end PeripheralIntegralMeridianSection

/-! ### 3. Reducible Representations, Metabelianity & Trace Obstructions -/

section ReducibleMetabelianTraceSection

open ExoticS4 ExoticS4.Fricke ExoticS4.PeripheralTrace ExoticS4.Characters ExoticS4.Characters.SL2

section FieldReducibleAlgebra

variable {K : Type*} [Field K]

local notation "MatK" => Matrix (Fin 2) (Fin 2) K

/-- Every matrix in `fixingSubgroup v` lies in `eigenSubgroup v hv` with eigenvalue `1`. -/
theorem fixingSubgroup_le_eigenSubgroup (v : Fin 2 → K) (hv : v ≠ 0) :
    fixingSubgroup v ≤ eigenSubgroup v hv := by
  intro g hg
  have hg' : (g : MatK) *ᵥ v = v := hg
  exact ⟨1, by simpa only [one_smul] using hg'⟩

/-- Two elements of `fixingSubgroup v` commute in `SL₂(K)`. -/
theorem commute_of_mem_fixingSubgroup {v : Fin 2 → K} (hv : v ≠ 0) {g h : SL₂ K}
    (hg : g ∈ fixingSubgroup v) (hh : h ∈ fixingSubgroup v) : Commute g h :=
  Subtype.ext (commute_of_mulVec_eq_self hv g.det_coe h.det_coe hg hh)

/-- The subgroup `fixingSubgroup v` is abelian whenever `v ≠ 0`. -/
theorem fixingSubgroup_mul_comm {v : Fin 2 → K} (hv : v ≠ 0) (x y : fixingSubgroup v) :
    x * y = y * x :=
  Subtype.ext (commute_of_mem_fixingSubgroup hv x.property y.property).eq

/-- Eigenvalues of a nonzero vector are unique. -/
theorem eigenvalue_unique_of_ne_zero {v : Fin 2 → K} (hv : v ≠ 0) {a b : K}
    (h : a • v = b • v) : a = b := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
  have hi' := congrFun h i
  simp only [Pi.smul_apply, smul_eq_mul] at hi'
  exact mul_right_cancel₀ hi hi'

/-- Every eigenvalue of a determinant-one matrix on a nonzero eigenvector is nonzero. -/
theorem eigenvalue_ne_zero_of_det_one {A : MatK} {v : Fin 2 → K} {a : K}
    (hv : v ≠ 0) (hd : A.det = 1) (hA : A *ᵥ v = a • v) : a ≠ 0 := by
  rintro rfl
  have hzero : A *ᵥ v = 0 := by simpa only [zero_smul] using hA
  have h1 : A.adjugate *ᵥ (A *ᵥ v) = v := by
    rw [mulVec_mulVec, Matrix.adjugate_mul, hd, one_smul, one_mulVec]
  rw [hzero, mulVec_zero] at h1
  exact hv h1.symm

/-- For a determinant-one `2 × 2` matrix `A` with nonzero eigenvector `v` of eigenvalue `a`,
`a * tr A = a² + 1`, hence `tr A = a + a⁻¹`. -/
theorem trace_eq_add_inv_of_eigenvector {A : MatK} {v : Fin 2 → K} {a : K}
    (hv : v ≠ 0) (hd : A.det = 1) (hA : A *ᵥ v = a • v) :
    A.trace = a + a⁻¹ := by
  have ha0 : a ≠ 0 := eigenvalue_ne_zero_of_det_one hv hd hA
  have hA0 := congrFun hA 0
  have hA1 := congrFun hA 1
  simp only [mulVec, dotProduct, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul] at hA0 hA1
  rw [Matrix.det_fin_two] at hd
  have htr : a * A.trace = a ^ 2 + 1 := by
    rw [Matrix.trace_fin_two]
    by_cases h0 : v 0 = 0
    · have h1 : v 1 ≠ 0 := by
        intro h1; apply hv; ext i; fin_cases i <;> simp [h0, h1]
      apply mul_right_cancel₀ h1
      linear_combination (a - A 0 0) * hA1 + A 1 0 * hA0 + v 1 * hd
    · apply mul_right_cancel₀ h0
      linear_combination (a - A 1 1) * hA0 + A 0 1 * hA1 + v 0 * hd
  field_simp [ha0]
  linear_combination htr

/-- Every element of `fixingSubgroup v` (`v ≠ 0`) is unipotent with trace `2`. -/
theorem trace_eq_two_of_mem_fixingSubgroup {v : Fin 2 → K} (hv : v ≠ 0) {g : SL₂ K}
    (hg : g ∈ fixingSubgroup v) : tr g = 2 := by
  have hg' : (g : MatK) *ᵥ v = v := hg
  have h := trace_eq_add_inv_of_eigenvector hv g.det_coe (a := 1)
    (by simpa only [one_smul] using hg')
  simpa only [inv_one, one_add_one_eq_two] using h

/-- Every element of `fixingSubgroup v` (`v ≠ 0`) satisfies the unipotent Jordan identity
`((g : MatK) - 1) ^ 2 = 0` and `(g : MatK) * (g : MatK) = 2 • (g : MatK) - 1`. -/
theorem unipotent_jordan_of_mem_fixingSubgroup {v : Fin 2 → K} (hv : v ≠ 0) {g : SL₂ K}
    (hg : g ∈ fixingSubgroup v) :
    (g : MatK) * (g : MatK) = (2 : K) • (g : MatK) - 1 ∧
    ((g : MatK) - 1) ^ 2 = 0 := by
  have htr : tr g = 2 := trace_eq_two_of_mem_fixingSubgroup hv hg
  let M : MatK := (g : MatK)
  have hch : M * M = (2 : K) • M - 1 := by
    have h := SL2.coe_mul_self g
    rwa [htr] at h
  refine ⟨hch, ?_⟩
  change (M - 1) ^ 2 = 0
  have h2 : (2 : K) • M = M + M := by
    rw [show (2 : K) = 1 + 1 by norm_num, add_smul, one_smul]
  rw [pow_two, sub_mul, mul_sub, mul_sub, mul_one, one_mul, mul_one, hch, h2]
  abel

/-- Symmetry of `IsReduciblePair`. -/
theorem isReduciblePair_symm {A B : MatK} :
    IsReduciblePair A B ↔ IsReduciblePair B A := by
  constructor <;> rintro ⟨v, hv, hA, hB⟩ <;> exact ⟨v, hv, hB, hA⟩

/-- Inversion invariance on the left for `IsReduciblePair` in `SL₂(K)`. -/
theorem isReduciblePair_inv_left {g h : SL₂ K} :
    IsReduciblePair (g : MatK) (h : MatK) ↔ IsReduciblePair (g⁻¹ : SL₂ K) (h : MatK) := by
  constructor
  · rintro ⟨v, hv, hg, hh⟩
    exact ⟨v, hv, (eigenSubgroup v hv).inv_mem hg, hh⟩
  · rintro ⟨v, hv, hg, hh⟩
    have hgi : (g⁻¹)⁻¹ ∈ eigenSubgroup v hv := (eigenSubgroup v hv).inv_mem hg
    rw [inv_inv] at hgi
    exact ⟨v, hv, hgi, hh⟩

/-- `GL₂(K)` conjugation invariance of `IsReduciblePair`. -/
theorem isReduciblePair_conj (P : MatKˣ) {A B : MatK} :
    IsReduciblePair ((P : MatK) * A * (↑(P⁻¹) : MatK)) ((P : MatK) * B * (↑(P⁻¹) : MatK)) ↔
      IsReduciblePair A B := by
  have hfwd : ∀ (Q : MatKˣ) {X Y : MatK}, IsReduciblePair X Y →
      IsReduciblePair ((Q : MatK) * X * (↑(Q⁻¹) : MatK)) ((Q : MatK) * Y * (↑(Q⁻¹) : MatK)) := by
    rintro Q X Y ⟨v, hv, ⟨a, ha⟩, ⟨b, hb⟩⟩
    have hQv : (Q : MatK) *ᵥ v ≠ 0 := by
      intro hz
      have h1 : (↑(Q⁻¹) : MatK) *ᵥ ((Q : MatK) *ᵥ v) = v := by
        rw [mulVec_mulVec, Units.inv_mul, one_mulVec]
      rw [hz, mulVec_zero] at h1
      exact hv h1.symm
    refine ⟨(Q : MatK) *ᵥ v, hQv, ⟨a, ?_⟩, ⟨b, ?_⟩⟩
    · rw [mulVec_mulVec, mul_assoc, mul_assoc, Units.inv_mul, mul_one, ← mulVec_mulVec, ha,
        mulVec_smul]
    · rw [mulVec_mulVec, mul_assoc, mul_assoc, Units.inv_mul, mul_one, ← mulVec_mulVec, hb,
        mulVec_smul]
  refine ⟨fun h => ?_, hfwd P⟩
  have hback := hfwd P⁻¹ h
  have hA : (↑(P⁻¹) : MatK) * ((P : MatK) * A * (↑(P⁻¹) : MatK)) * (↑((P⁻¹)⁻¹) : MatK) = A := by
    simp only [inv_inv, ← mul_assoc, Units.inv_mul, one_mul]
    rw [mul_assoc, Units.inv_mul, mul_one]
  have hB : (↑(P⁻¹) : MatK) * ((P : MatK) * B * (↑(P⁻¹) : MatK)) * (↑((P⁻¹)⁻¹) : MatK) = B := by
    simp only [inv_inv, ← mul_assoc, Units.inv_mul, one_mul]
    rw [mul_assoc, Units.inv_mul, mul_one]
  rwa [hA, hB] at hback

/-- `AreIntertwined` preserves reducibility of any pair of representation images. -/
theorem isReduciblePair_iff_of_areIntertwined {G : Type*} [Group G] {ρ σ : G →* SL₂ K}
    (hint : AreIntertwined ρ σ) (a b : G) :
    IsReduciblePair (ρ a : MatK) (ρ b : MatK) ↔ IsReduciblePair (σ a : MatK) (σ b : MatK) := by
  obtain ⟨C, hC⟩ := hint
  have ha : (ρ a : MatK) = (C : MatK) * (σ a : MatK) * (↑(C⁻¹) : MatK) := by
    rw [← hC a, mul_assoc, Units.mul_inv, mul_one]
  have hb : (ρ b : MatK) = (C : MatK) * (σ b : MatK) * (↑(C⁻¹) : MatK) := by
    rw [← hC b, mul_assoc, Units.mul_inv, mul_one]
  rw [ha, hb]
  exact isReduciblePair_conj C

/-- `AreIntertwined` preserves the metabelian kernel condition `derivedSeries G 2 ≤ ker`. -/
theorem derivedSeries_two_le_ker_iff_of_areIntertwined {G : Type*} [Group G] {ρ σ : G →* SL₂ K}
    (hint : AreIntertwined ρ σ) :
    Subgroup.derivedSeries G 2 ≤ ρ.ker ↔ Subgroup.derivedSeries G 2 ≤ σ.ker := by
  have hone : ((1 : SL₂ K) : MatK) = (1 : MatK) := rfl
  have hker : ρ.ker = σ.ker := by
    obtain ⟨C, hC⟩ := hint
    ext g
    simp only [MonoidHom.mem_ker]
    constructor <;> intro hg
    · apply Subtype.ext
      rw [hone]
      have h1 := hC g
      rw [hg, hone, one_mul] at h1
      have h2 := congrArg ((↑(C⁻¹) : MatK) * ·) h1
      simpa only [← mul_assoc, Units.inv_mul, one_mul] using h2.symm
    · apply Subtype.ext
      rw [hone]
      have h1 := hC g
      rw [hg, hone, mul_one] at h1
      have h2 := congrArg (· * (↑(C⁻¹) : MatK)) h1
      simpa only [mul_assoc, Units.mul_inv, mul_one] using h2
  rw [hker]

/-- Connecting `eigenSubgroup` to `Fricke.eigenvalue_quadratic`: if `g ∈ eigenSubgroup v hv`
has eigenvalue `a`, then `a²` solves the normalized Fricke quadratic `z² + (2 - (tr g)²) z + 1 = 0`
with discriminant `(tr g)² ((tr g)² - 4)`. -/
theorem eigenvalue_ratio_quadratic_of_eigenSubgroup {v : Fin 2 → K} (hv : v ≠ 0) {g : SL₂ K}
    {a : K} (hg : (g : MatK) *ᵥ v = a • v) :
    (a ^ 2) ^ 2 + (2 - tr g ^ 2) * a ^ 2 + 1 = 0 ∧
    (a ^ 2 - (a ^ 2)⁻¹) ^ 2 = tr g ^ 2 * (tr g ^ 2 - 4) := by
  have ha0 : a ≠ 0 := eigenvalue_ne_zero_of_det_one hv g.det_coe hg
  have htr : tr g = a + a⁻¹ := trace_eq_add_inv_of_eigenvector hv g.det_coe hg
  let : Invertible a := invertibleOfNonzero ha0
  have h1 : a + ⅟a = tr g := by simpa only [invOf_eq_inv] using htr.symm
  have hquad := eigenvalue_ratio_quadratic h1
  have hgap : (a ^ 2 - (a ^ 2)⁻¹) ^ 2 = tr g ^ 2 * (tr g ^ 2 - 4) := by
    rw [htr]
    field_simp [ha0]
    ring
  exact ⟨hquad, hgap⟩

/-- `fixingSubgroup v` is normalized by `eigenSubgroup v hv`. -/
theorem conj_mem_fixingSubgroup_of_mem_eigenSubgroup {v : Fin 2 → K} (hv : v ≠ 0) {g h : SL₂ K}
    (hg : g ∈ eigenSubgroup v hv) (hh : h ∈ fixingSubgroup v) :
    g * h * g⁻¹ ∈ fixingSubgroup v := by
  have hgi := (eigenSubgroup v hv).inv_mem hg
  obtain ⟨a, ha⟩ := hg
  obtain ⟨b, hb⟩ := hgi
  have hmul : ∀ A B : SL₂ K, ((A * B : SL₂ K) : MatK) = (A : MatK) * (B : MatK) := fun _ _ => rfl
  have hab : a * b = 1 := by
    have h1 : (g : MatK) *ᵥ ((g⁻¹ : SL₂ K) *ᵥ v) = v := by
      rw [mulVec_mulVec, ← hmul, mul_inv_cancel]
      simp
    rw [hb, mulVec_smul, ha, smul_smul, mul_comm] at h1
    exact eigenvalue_unique_of_ne_zero hv (by simpa only [one_smul] using h1)
  change ((g * h * g⁻¹ : SL₂ K) : MatK) *ᵥ v = v
  rw [hmul, hmul, ← mulVec_mulVec, ← mulVec_mulVec, hb, mulVec_smul, hh, mulVec_smul, ha,
    smul_smul, mul_comm, hab, one_smul]

/-- Conjugating a matrix in `eigenSubgroup v hv` by `P ∈ GL₂(K)` produces an element of
`eigenSubgroup (P *ᵥ v)`. -/
theorem conj_mem_eigenSubgroup {v : Fin 2 → K} (hv : v ≠ 0) (P : MatKˣ) {g : SL₂ K}
    (hg : g ∈ eigenSubgroup v hv) :
    have hPv : (P : MatK) *ᵥ v ≠ 0 := by
      intro hz
      have h1 : (↑(P⁻¹) : MatK) *ᵥ ((P : MatK) *ᵥ v) = v := by
        rw [mulVec_mulVec, Units.inv_mul, one_mulVec]
      rw [hz, mulVec_zero] at h1
      exact hv h1.symm
    (⟨(P : MatK) * (g : MatK) * (↑(P⁻¹) : MatK), by
        rw [Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul, Units.mul_inv,
          Matrix.det_one, one_mul, g.det_coe]⟩ : SL₂ K) ∈ eigenSubgroup ((P : MatK) *ᵥ v) hPv := by
  obtain ⟨a, ha⟩ := hg
  refine ⟨a, ?_⟩
  change ((P : MatK) * (g : MatK) * (↑(P⁻¹) : MatK)) *ᵥ ((P : MatK) *ᵥ v) = a • ((P : MatK) *ᵥ v)
  rw [mulVec_mulVec, mul_assoc, mul_assoc, Units.inv_mul, mul_one, ← mulVec_mulVec, ha,
    mulVec_smul]

/-- **Commutator trace obstruction for `eigenSubgroup`:** any two matrices sharing a nonzero
eigenvector have commutator trace equal to `2`. -/
theorem trace_commutator_eq_two_of_mem_eigenSubgroup {v : Fin 2 → K} (hv : v ≠ 0) {g h : SL₂ K}
    (hg : g ∈ eigenSubgroup v hv) (hh : h ∈ eigenSubgroup v hv) :
    tr (g * h * g⁻¹ * h⁻¹) = 2 := by
  have hmem : ⁅g, h⁆ ∈ fixingSubgroup v := commutatorElement_mem_fixingSubgroup hv hg hh
  simpa only [commutatorElement_def] using trace_eq_two_of_mem_fixingSubgroup hv hmem

/-- **Commutator trace obstruction for `IsReduciblePair`:** every reducible pair `(g, h)` in
`SL₂(K)` satisfies `tr [g, h] = 2` and `det (g h - h g) = 0`. -/
theorem trace_commutator_eq_two_of_isReduciblePair {g h : SL₂ K}
    (hred : IsReduciblePair (g : MatK) (h : MatK)) :
    tr (g * h * g⁻¹ * h⁻¹) = 2 ∧ ((g : MatK) * (h : MatK) - (h : MatK) * (g : MatK)).det = 0 := by
  obtain ⟨v, hv, hg, hh⟩ := hred
  have htr := trace_commutator_eq_two_of_mem_eigenSubgroup hv (g := g) (h := h) hg hh
  have hdet := SL2.trace_commutator_sub_two g h
  rw [htr, sub_self] at hdet
  exact ⟨htr, neg_eq_zero.mp hdet.symm⟩

/-- For a reducible pair `(g, h)` in `SL₂(K)`, the Fricke cubic invariant vanishes:
`tr g ^ 2 + tr h ^ 2 + tr (g * h) ^ 2 - tr g * tr h * tr (g * h) = 4`. -/
theorem fricke_cubic_eq_four_of_isReduciblePair {g h : SL₂ K}
    (hred : IsReduciblePair (g : MatK) (h : MatK)) :
    tr g ^ 2 + tr h ^ 2 + tr (g * h) ^ 2 - tr g * tr h * tr (g * h) = 4 := by
  have h2 := (trace_commutator_eq_two_of_isReduciblePair hred).1
  have htr := SL2.trace_commutator g h
  linear_combination -htr + h2

/-- **Irreducibility criterion via commutator trace:** if `tr [g, h] ≠ 2`, then `(g, h)` is an
irreducible pair in `SL₂(K)`. -/
theorem not_isReduciblePair_of_trace_commutator_ne_two {g h : SL₂ K}
    (hne : tr (g * h * g⁻¹ * h⁻¹) ≠ 2) :
    ¬ IsReduciblePair (g : MatK) (h : MatK) :=
  fun hred => hne (trace_commutator_eq_two_of_isReduciblePair hred).1

/-- **Double-twist word obstruction for reducible pairs:** if `u, v ∈ SL₂(K)` have equal trace
and form a reducible pair, then `tr (DoubleTwist.w u v) = 2`. -/
theorem trace_w_eq_two_of_isReduciblePair {u v : SL₂ K} (huv : tr u = tr v)
    (hred : IsReduciblePair (u : MatK) (v : MatK)) :
    tr (DoubleTwist.w u v) = 2 := by
  have htr := DoubleTwist.tr_w (u := u) (v := v) (c := tr u) rfl huv.symm
  have hcomm := DoubleTwist.trace_commutator_eq (u := u) (v := v) (c := tr u) rfl huv.symm
  have h2 := (trace_commutator_eq_two_of_isReduciblePair hred).1
  rw [h2, sub_self] at hcomm
  rw [htr, ← hcomm, mul_zero, add_zero]

/-- **Irreducibility criterion via double-twist word trace:** if `tr u = tr v` and
`tr (DoubleTwist.w u v) ≠ 2`, then `(u, v)` is an irreducible pair in `SL₂(K)`. -/
theorem not_isReduciblePair_of_trace_w_ne_two {u v : SL₂ K} (huv : tr u = tr v)
    (hne : tr (DoubleTwist.w u v) ≠ 2) :
    ¬ IsReduciblePair (u : MatK) (v : MatK) :=
  fun hred => hne (trace_w_eq_two_of_isReduciblePair huv hred)

/-- **External-circle trace obstruction on reducible free pairs (bridging `ReducibleMetabelian` +
`PeripheralTrace`):** if `(a, b)` is a reducible pair in `SL₂(K)`, `l` commutes with `a * b`,
and `tr (a * b) ^ 2 ≠ 4`, then the external circle `[a, l]` has trace `2`. -/
theorem external_trace_eq_two_of_reducible_freePair {a b l : SL₂ K}
    (hc : Commute l (a * b)) (hreg : tr (a * b) ^ 2 ≠ 4)
    (hred : IsReduciblePair (a : MatK) (b : MatK)) :
    tr (a * l * a⁻¹ * l⁻¹) = 2 :=
  external_trace_eq_two_of_commutator_two a b l hc
    (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hreg))
    (trace_commutator_eq_two_of_isReduciblePair hred).1

/-- Under a common eigenvector hypothesis on `ρ : G →* SL₂(K)`, every element of the first
derived subgroup `derivedSeries G 1` maps into `fixingSubgroup v` and hence has trace `2`. -/
theorem derivedSeries_one_mem_fixingSubgroup_of_eigenvector {G : Type*} [Group G]
    (ρ : G →* SL₂ K) {v : Fin 2 → K} (hv : v ≠ 0)
    (hρ : ∀ g, ∃ a : K, (ρ g : MatK) *ᵥ v = a • v) {x : G}
    (hx : x ∈ Subgroup.derivedSeries G 1) :
    ρ x ∈ fixingSubgroup v ∧ tr (ρ x) = 2 := by
  have hmem : ρ x ∈ fixingSubgroup v := by
    rw [Subgroup.derivedSeries_succ, Subgroup.derivedSeries_zero] at hx
    have hle : ⁅(⊤ : Subgroup G), ⊤⁆ ≤ (fixingSubgroup v).comap ρ := by
      rw [Subgroup.commutator_le]
      intro g _ h _
      simpa [Subgroup.mem_comap, map_commutatorElement] using
        commutatorElement_mem_fixingSubgroup hv (g := ρ g) (h := ρ h) (hρ g) (hρ h)
    exact hle hx
  exact ⟨hmem, trace_eq_two_of_mem_fixingSubgroup hv hmem⟩

/-- Under a common eigenvector hypothesis on `ρ : G →* SL₂(K)`, any two elements of the
derived subgroup `derivedSeries G 1` have commuting images in `SL₂(K)`. -/
theorem commute_derivedSeries_one_of_eigenvector {G : Type*} [Group G] (ρ : G →* SL₂ K)
    {v : Fin 2 → K} (hv : v ≠ 0) (hρ : ∀ g, ∃ a : K, (ρ g : MatK) *ᵥ v = a • v)
    {x y : G} (hx : x ∈ Subgroup.derivedSeries G 1) (hy : y ∈ Subgroup.derivedSeries G 1) :
    Commute (ρ x) (ρ y) :=
  commute_of_mem_fixingSubgroup hv
    (derivedSeries_one_mem_fixingSubgroup_of_eigenvector ρ hv hρ hx).1
    (derivedSeries_one_mem_fixingSubgroup_of_eigenvector ρ hv hρ hy).1

/-- For a two-generator group `G = ⟨r, b⟩` with reducible image pair `(ρ r, ρ b)`, all
commutators in `G` have commuting images in `SL₂(K)`. -/
theorem commute_commutators_of_isReduciblePair {G : Type*} [Group G] (ρ : G →* SL₂ K)
    {r b : G} (hgen : Subgroup.closure {r, b} = ⊤)
    (hred : IsReduciblePair (ρ r : MatK) (ρ b : MatK)) (x y z w : G) :
    Commute (ρ ⁅x, y⁆) (ρ ⁅z, w⁆) := by
  have hker := derivedSeries_two_le_ker_of_isReduciblePair ρ hgen hred
  have hmem : ⁅⁅x, y⁆, ⁅z, w⁆⁆ ∈ Subgroup.derivedSeries G 2 := by
    rw [Subgroup.derivedSeries_succ]
    refine Subgroup.commutator_mem_commutator ?_ ?_
    · rw [Subgroup.derivedSeries_succ, Subgroup.derivedSeries_zero]
      exact Subgroup.commutator_mem_commutator (Subgroup.mem_top x) (Subgroup.mem_top y)
    · rw [Subgroup.derivedSeries_succ, Subgroup.derivedSeries_zero]
      exact Subgroup.commutator_mem_commutator (Subgroup.mem_top z) (Subgroup.mem_top w)
  have h1 := hker hmem
  rw [MonoidHom.mem_ker, map_commutatorElement, commutatorElement_eq_one_iff_commute] at h1
  exact h1

/-- If every `ρ g` fixes a common line `K • v`, then the image `ρ.range` is metabelian
(`derivedSeries ρ.range 2 = ⊥`), hence solvable. -/
theorem derivedSeries_two_range_eq_bot_of_eigenvector {G : Type*} [Group G] (ρ : G →* SL₂ K)
    {v : Fin 2 → K} (hv : v ≠ 0) (hρ : ∀ g, ∃ a : K, (ρ g : MatK) *ᵥ v = a • v) :
    Subgroup.derivedSeries ρ.range 2 = ⊥ := by
  rw [eq_bot_iff]
  intro y hy
  have hker := derivedSeries_two_le_ker_of_eigenvector ρ hv hρ
  have hmap : Subgroup.map ρ.rangeRestrict (Subgroup.derivedSeries G 2) =
      Subgroup.derivedSeries ρ.range 2 := by
    have hsurj : Function.Surjective ρ.rangeRestrict := ρ.rangeRestrict_surjective
    have h0 : Subgroup.map ρ.rangeRestrict ⊤ = ⊤ := Subgroup.map_top_of_surjective _ hsurj
    simp only [Subgroup.derivedSeries_succ, Subgroup.derivedSeries_zero, Subgroup.map_commutator,
      h0]
  rw [← hmap] at hy
  obtain ⟨x, hx, rfl⟩ := hy
  exact Subgroup.mem_bot.mpr (Subtype.ext (hker hx))

/-- If `G = ⟨r, b⟩` has a non-metabelian image under `ρ` (some element of `derivedSeries G 2`
lies outside `ρ.ker`), then `(ρ r, ρ b)` must be an irreducible pair. -/
theorem not_isReduciblePair_of_not_derivedSeries_two_le_ker {G : Type*} [Group G]
    (ρ : G →* SL₂ K) {r b : G} (hgen : Subgroup.closure {r, b} = ⊤)
    (hnon : ¬ Subgroup.derivedSeries G 2 ≤ ρ.ker) :
    ¬ IsReduciblePair (ρ r : MatK) (ρ b : MatK) :=
  fun hred => hnon (derivedSeries_two_le_ker_of_isReduciblePair ρ hgen hred)

/-- Bridging `Fricke.unipotent_test` with `eigenSubgroup`: over a field of characteristic `≠ 2`,
any `g ∈ SL₂(K)` satisfying the unipotent test equations `(tr g ± g₁₀)² = (tr g)²` has `g₁₀ = 0`,
so `e₀ = ![1, 0]` is an eigenvector of `g`. -/
theorem mem_eigenSubgroup_e0_of_unipotent_test [NeZero (2 : K)] {g : SL₂ K}
    (h₁ : (tr g + (g : MatK) 1 0) ^ 2 = tr g ^ 2)
    (h₂ : (tr g - (g : MatK) 1 0) ^ 2 = tr g ^ 2) :
    have he0 : (![1, 0] : Fin 2 → K) ≠ 0 := fun h => one_ne_zero (congrFun h 0)
    g ∈ eigenSubgroup (![1, 0] : Fin 2 → K) he0 := by
  have h10 : (g : MatK) 1 0 = 0 := by
    have h := unipotent_test (b := (g : MatK)) h₁ h₂
    have hsq : (g : MatK) 1 0 ^ 2 = 0 := (mul_eq_zero.mp h).resolve_left (NeZero.ne (2 : K))
    exact sq_eq_zero_iff.mp hsq
  refine ⟨(g : MatK) 0 0, ?_⟩
  ext i
  fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_two, h10]

end FieldReducibleAlgebra

section Type0ReducibleSqTrace

variable {K : Type} [Field K]

local notation "MatK" => Matrix (Fin 2) (Fin 2) K

/-- Every element of `fixingSubgroup v` (`v ≠ 0`) has `sqTrace = 4`. -/
theorem sqTrace_eq_four_of_mem_fixingSubgroup {v : Fin 2 → K} (hv : v ≠ 0) {g : SL₂ K}
    (hg : g ∈ fixingSubgroup v) : sqTrace (g : MatK) = 4 := by
  rw [sqTrace_coe_sl2, trace_eq_two_of_mem_fixingSubgroup hv hg]
  norm_num

/-- **Cross-Leaf Power Formula (bridging `ReducibleMetabelian` + `Trace.pow_eq_chebS`):**
for any unipotent `g ∈ fixingSubgroup v` (`v ≠ 0`), every positive power is affine linear:
`(g : MatK) ^ (n + 1) = (n + 1) • (g : MatK) - n • 1`. -/
theorem pow_eq_of_mem_fixingSubgroup {v : Fin 2 → K} (hv : v ≠ 0) {g : SL₂ K}
    (hg : g ∈ fixingSubgroup v) (n : ℕ) :
    (g : MatK) ^ (n + 1) = ((n + 1 : ℕ) : K) • (g : MatK) - (n : K) • (1 : MatK) :=
  pow_eq_of_det_one_trace_two g.det_coe (trace_eq_two_of_mem_fixingSubgroup hv hg) n

/-- For `u, v ∈ SL₂(K)` with `tr u = tr v`, if `(u, v)` is a reducible pair then the matrix
`doubleTwistWord u v` has trace `2` and `sqTrace = 4`. -/
theorem doubleTwistWord_trace_eq_two_of_isReduciblePair {u v : SL₂ K} (huv : tr u = tr v)
    (hred : IsReduciblePair (u : MatK) (v : MatK)) :
    (doubleTwistWord (u : MatK) (v : MatK)).trace = 2 ∧
    sqTrace (doubleTwistWord (u : MatK) (v : MatK)) = 4 := by
  have hcoe := doubleTwistWord_eq_coe (u : MatK) (v : MatK) u.det_coe v.det_coe
  have htr : (doubleTwistWord (u : MatK) (v : MatK)).trace = 2 := by
    rw [hcoe]
    exact trace_w_eq_two_of_isReduciblePair huv hred
  have hdet : (doubleTwistWord (u : MatK) (v : MatK)).det = 1 := by
    rw [hcoe]
    exact (DoubleTwist.w u v).det_coe
  refine ⟨htr, ?_⟩
  rw [(sqTrace_of_det_eq_one hdet).1, htr]
  norm_num

/-- **Pillar 3 Package (`ReducibleMetabelianTracePackage`):** unifies
`Lib.Algebra.ReducibleMetabelian` with `Lib.Algebra.Trace`, `Lib.Algebra.Fricke`, and
`Lib.Algebra.PeripheralTrace` over a field `K`. -/
structure ReducibleMetabelianTracePackage (K : Type) [Field K] : Prop where
  /-- Every unipotent element fixing a nonzero vector has trace `2` and `sqTrace = 4`, and
  any two such elements commute. -/
  fixing_properties :
    ∀ {v : Fin 2 → K}, v ≠ 0 → ∀ {g h : SL₂ K},
      g ∈ fixingSubgroup v → h ∈ fixingSubgroup v →
      tr g = 2 ∧ sqTrace (g : Matrix (Fin 2) (Fin 2) K) = 4 ∧ Commute g h
  /-- Every reducible pair has commutator trace `2` and vanishing commutator determinant. -/
  reducible_commutator :
    ∀ {g h : SL₂ K},
      IsReduciblePair (g : Matrix (Fin 2) (Fin 2) K) (h : Matrix (Fin 2) (Fin 2) K) →
      tr (g * h * g⁻¹ * h⁻¹) = 2 ∧
      ((g : Matrix (Fin 2) (Fin 2) K) * (h : Matrix (Fin 2) (Fin 2) K) -
        (h : Matrix (Fin 2) (Fin 2) K) * (g : Matrix (Fin 2) (Fin 2) K)).det = 0
  /-- Every equal-trace reducible pair forces `tr (DoubleTwist.w u v) = 2`. -/
  reducible_doubleTwist :
    ∀ {u v : SL₂ K}, tr u = tr v →
      IsReduciblePair (u : Matrix (Fin 2) (Fin 2) K) (v : Matrix (Fin 2) (Fin 2) K) →
      tr (DoubleTwist.w u v) = 2
  /-- Every reducible free pair with regular meridian forces `tr [a, l] = 2`. -/
  reducible_external :
    ∀ {a b l : SL₂ K}, Commute l (a * b) → tr (a * b) ^ 2 ≠ 4 →
      IsReduciblePair (a : Matrix (Fin 2) (Fin 2) K) (b : Matrix (Fin 2) (Fin 2) K) →
      tr (a * l * a⁻¹ * l⁻¹) = 2
  /-- Metabelianity of representations with a reducible generating pair. -/
  reducible_metabelian :
    ∀ {G : Type} [Group G] (ρ : G →* SL₂ K) {r b : G},
      Subgroup.closure {r, b} = ⊤ →
      IsReduciblePair (ρ r : Matrix (Fin 2) (Fin 2) K) (ρ b : Matrix (Fin 2) (Fin 2) K) →
      Subgroup.derivedSeries G 2 ≤ ρ.ker

/-- Canonical construction of `ReducibleMetabelianTracePackage` over any field `K`. -/
theorem reducibleMetabelianTracePackage (K : Type) [Field K] :
    ReducibleMetabelianTracePackage K where
  fixing_properties := fun {_} hv {_} {_} hg hh =>
    ⟨trace_eq_two_of_mem_fixingSubgroup hv hg, sqTrace_eq_four_of_mem_fixingSubgroup hv hg,
      commute_of_mem_fixingSubgroup hv hg hh⟩
  reducible_commutator := trace_commutator_eq_two_of_isReduciblePair
  reducible_doubleTwist := trace_w_eq_two_of_isReduciblePair
  reducible_external := external_trace_eq_two_of_reducible_freePair
  reducible_metabelian := fun {_} _ ρ {_} {_} hgen hred =>
    derivedSeries_two_le_ker_of_isReduciblePair ρ hgen hred

end Type0ReducibleSqTrace

end ReducibleMetabelianTraceSection

/-! ### 4. Filled Double-Twist Families & Selected Residue Link Branches -/

section FilledKnotSelectedBranchSection

open ExoticS4 ExoticS4.Characters ExoticS4.Characters.SL2 ExoticS4.Characters.DoubleTwist
open ExoticS4.PeripheralTrace ExoticS4.KnotBar.Satellite

section LinkCoordinatesAlgebra

/-- `LinkCoordinates` depends on the meridian trace `c` only through `c²`, so it is invariant
under negating `c`. -/
theorem linkCoordinates_neg_meridian {A : Type*} [CommRing A] {n : ℤ} {s t c : A} :
    LinkCoordinates n s t (-c) ↔ LinkCoordinates n s t c := by
  constructor <;> rintro ⟨hw, hr⟩ <;> exact ⟨by simpa only [neg_sq] using hw,
    by simpa only [neg_sq] using hr⟩

/-- Identity functoriality for `LinkCoordinates.map`. -/
theorem linkCoordinates_map_id {A : Type*} [CommRing A] {n : ℤ} {s t c : A}
    (h : LinkCoordinates n s t c) :
    LinkCoordinates n (RingHom.id A s) (RingHom.id A t) (RingHom.id A c) :=
  h.map (RingHom.id A)

/-- Composition functoriality for `LinkCoordinates.map`. -/
theorem linkCoordinates_map_comp {A B C : Type*} [CommRing A] [CommRing B] [CommRing C]
    (f : A →+* B) (g : B →+* C) {n : ℤ} {s t c : A} (h : LinkCoordinates n s t c) :
    LinkCoordinates n ((g.comp f) s) ((g.comp f) t) ((g.comp f) c) :=
  (h.map f).map g

/-- Over a field, any `LinkCoordinates` solution satisfies `S_{n-1}(s) ≠ 0` and `t ≠ 0`. -/
theorem linkCoordinates_S_ne_zero_and_t_ne_zero {K : Type*} [Field K] {n : ℤ} {s t c : K}
    (h : LinkCoordinates n s t c) :
    (Chebyshev.S K (n - 1)).eval s ≠ 0 ∧ t ≠ 0 :=
  ⟨DoubleTwist.S_eval_ne_zero h.relation, DoubleTwist.t_ne_zero h.word h.relation⟩

/-- Over a field, `s ≠ 2` in `LinkCoordinates n s t c` is equivalent to irreducibility
`(t - 2) * (t + 2 - c ^ 2) ≠ 0`. -/
theorem linkCoordinates_s_ne_two_iff_irred {K : Type*} [Field K] {n : ℤ} {s t c : K}
    (h : LinkCoordinates n s t c) :
    s ≠ 2 ↔ (t - 2) * (t + 2 - c ^ 2) ≠ 0 := by
  constructor
  · intro hs hd
    apply hs
    rw [h.word, hd, mul_zero, add_zero]
  · intro hd
    exact DoubleTwist.s_ne_two h.word h.relation hd

/-- `LinkCoordinates` commutator defect factorization:
`s - 2 = t ^ 2 * ((t - 2) * (t + 2 - c ^ 2))`. -/
theorem linkCoordinates_word_sub_two {A : Type*} [CommRing A] {n : ℤ} {s t c : A}
    (h : LinkCoordinates n s t c) :
    s - 2 = t ^ 2 * ((t - 2) * (t + 2 - c ^ 2)) := by
  linear_combination h.word

/-- Conjugating a filled representation `(u, v)` by any `g ∈ SL₂(K)` preserves all
`LinkCoordinates` equations. -/
theorem linkCoordinates_of_conj {K : Type*} [Field K] {u v g : SL₂ K} {n : ℤ}
    (ht₂ : tr (u * v⁻¹) ≠ 2) (hrel : w u v ^ n * u * (w u v ^ n)⁻¹ = v) :
    LinkCoordinates n (tr (w (g * u * g⁻¹) (g * v * g⁻¹)))
      (tr ((g * u * g⁻¹) * (g * v * g⁻¹)⁻¹)) (tr (g * u * g⁻¹)) := by
  have hw : w (g * u * g⁻¹) (g * v * g⁻¹) = g * w u v * g⁻¹ := by
    simp only [w, pow_two, _root_.mul_inv_rev]
    group
  have hrel' : w (g * u * g⁻¹) (g * v * g⁻¹) ^ n * (g * u * g⁻¹) *
      (w (g * u * g⁻¹) (g * v * g⁻¹) ^ n)⁻¹ = g * v * g⁻¹ := by
    rw [hw, conj_zpow]
    calc
      g * w u v ^ n * g⁻¹ * (g * u * g⁻¹) * (g * w u v ^ n * g⁻¹)⁻¹
        = g * (w u v ^ n * u * (w u v ^ n)⁻¹) * g⁻¹ := by group
      _ = g * v * g⁻¹ := by rw [hrel]
  have hv : tr (g * v * g⁻¹) = tr (g * u * g⁻¹) := by rw [← hrel', tr_conj]
  have ht : tr ((g * u * g⁻¹) * (g * v * g⁻¹)⁻¹) = tr (u * v⁻¹) := by
    have he : (g * u * g⁻¹) * (g * v * g⁻¹)⁻¹ = g * (u * v⁻¹) * g⁻¹ := by group
    rw [he, tr_conj]
  exact LinkCoordinates.of_rep rfl rfl rfl hv (ht ▸ ht₂) hrel'

/-- Extracting `LinkCoordinates` from a filled crossing-circle link representation
`ρ : LinkGroup →* SL₂(K)` satisfying `ρ mJ = ρ lJ ^ n` and `tr (ρ u * (ρ v)⁻¹) ≠ 2`. -/
theorem linkCoordinates_of_filled_link_rep {K : Type*} [Field K] {n : ℤ}
    (ρ : LinkGroup →* SL₂ K) (hfill : ρ LinkGroup.mJ = ρ LinkGroup.lJ ^ n)
    (ht₂ : tr (ρ LinkGroup.u * (ρ LinkGroup.v)⁻¹) ≠ 2) :
    LinkCoordinates n (tr (ρ LinkGroup.lJ)) (tr (ρ LinkGroup.u * (ρ LinkGroup.v)⁻¹))
      (tr (ρ LinkGroup.u)) := by
  have hw : ρ LinkGroup.lJ = w (ρ LinkGroup.u) (ρ LinkGroup.v) := by
    rw [LinkGroup.lJ_eq_doubleTwist_w]
    simp only [w, map_mul, map_inv, map_pow]
  have hrel : w (ρ LinkGroup.u) (ρ LinkGroup.v) ^ n * ρ LinkGroup.u *
      (w (ρ LinkGroup.u) (ρ LinkGroup.v) ^ n)⁻¹ = ρ LinkGroup.v := by
    rw [← hw, ← hfill, ← map_inv, ← map_mul, ← map_mul, LinkGroup.conj_mJ_u]
  have hv : tr (ρ LinkGroup.v) = tr (ρ LinkGroup.u) := by rw [← hrel, tr_conj]
  exact LinkCoordinates.of_rep (congrArg tr hw.symm) rfl rfl hv ht₂ hrel

/-- **Full Selected-Branch Lift Theorem (bridging `SelectedLinkBranch` + `ReducibleMetabelian` +
`PeripheralTrace` + `Trace`):** lifting a nondegenerate residue point `(s₀, t₀, c₀)` over a
valuation subring `V` of an algebraically closed field `K` yields integral trace lifts `(t, c)`
and determinant-one link matrices `(u, v)` which are automatically **irreducible**, have
**regular meridians** (`IsUnit (c ^ 2 - 4)` in `V` and `tr u ^ 2 ≠ 4` in `K`), satisfy
`LinkCoordinates`, and admit a `GL₂(K)` meridian intertwiner matching `u` with any other regular
meridian of trace `c`. -/
theorem lift_link_representation_full {K : Type*} [Field K] [IsAlgClosed K]
    (V : ValuationSubring K) (s : V) {n : ℤ} {t₀ c₀ : ResidueField V}
    (h : LinkCoordinates n (residue V s) t₀ c₀)
    (hs : residue V s ≠ 2) (ht : t₀ ≠ 0) (ht₂ : t₀ ≠ 2) (hc₀ : c₀ ^ 2 ≠ 4) :
    ∃ (t c : V) (u v : SL₂ K),
      residue V t = t₀ ∧
      residue V c = c₀ ∧
      tr u = (c : K) ∧
      tr v = (c : K) ∧
      tr (u * v⁻¹) = (t : K) ∧
      tr (w u v) = (s : K) ∧
      w u v ^ n * u * (w u v ^ n)⁻¹ = v ∧
      LinkCoordinates n (s : K) (t : K) (c : K) ∧
      tr (u * v * u⁻¹ * v⁻¹) ≠ 2 ∧
      ¬ IsReduciblePair (u : Matrix (Fin 2) (Fin 2) K) (v : Matrix (Fin 2) (Fin 2) K) ∧
      IsUnit (c ^ 2 - 4) ∧
      tr u ^ 2 ≠ 4 ∧
      (∀ m : SL₂ K, tr m = (c : K) →
        ∃ C : (Matrix (Fin 2) (Fin 2) K)ˣ,
          (u : Matrix (Fin 2) (Fin 2) K) * (C : Matrix (Fin 2) (Fin 2) K) =
            (C : Matrix (Fin 2) (Fin 2) K) * (m : Matrix (Fin 2) (Fin 2) K)) := by
  obtain ⟨t, c, u, v, htr, hcr, hu, hv, htuv, hw, hrel⟩ :=
    lift_link_representation V s h hs ht ht₂ hc₀
  have htK2 : (t : K) ≠ 2 := by
    intro h2
    have h2V : t = 2 := Subtype.val_injective h2
    exact ht₂ (by simpa only [h2V, map_ofNat] using htr.symm)
  have hsK2 : (s : K) ≠ 2 := by
    intro h2
    have h2V : s = 2 := Subtype.val_injective h2
    exact hs (by simp only [h2V, map_ofNat])
  have hlc : LinkCoordinates n (s : K) (t : K) (c : K) :=
    LinkCoordinates.of_rep hw htuv hu hv htK2 hrel
  have hirr_comm : tr (u * v * u⁻¹ * v⁻¹) ≠ 2 := by
    intro h2
    have hcomm := DoubleTwist.trace_commutator_eq hu hv
    rw [htuv, h2, sub_self] at hcomm
    exact (linkCoordinates_s_ne_two_iff_irred hlc).mp hsK2 hcomm.symm
  have hirr_pair : ¬ IsReduciblePair (u : Matrix (Fin 2) (Fin 2) K)
      (v : Matrix (Fin 2) (Fin 2) K) :=
    not_isReduciblePair_of_trace_commutator_ne_two hirr_comm
  have hcunit : IsUnit (c ^ 2 - 4) := (residue_ne_zero_iff_isUnit _).mp (by
    simpa only [map_sub, map_pow, map_ofNat, hcr] using sub_ne_zero.mpr hc₀)
  have hregu : tr u ^ 2 ≠ 4 := by
    rw [hu]
    have hne : V.subtype c ^ 2 - 4 ≠ 0 := by
      simpa only [map_sub, map_pow, map_ofNat] using (hcunit.map V.subtype).ne_zero
    exact sub_ne_zero.mp hne
  refine ⟨t, c, u, v, htr, hcr, hu, hv, htuv, hw, hrel, hlc, hirr_comm, hirr_pair, hcunit,
    hregu, fun m hm => exists_meridian_intertwiner u m (hu.trans hm.symm) hregu⟩

/-- Scale-invariant `sqTrace` evaluation on a selected-branch lift over `K : Type`:
the lifted generators `(u, v)` and crossing-circle word `w u v` satisfy
`sqTrace u = c ^ 2`, `sqTrace v = c ^ 2`, `sqTrace (w u v) = s ^ 2`, and `¬ Commute u v`. -/
theorem lift_link_representation_sqTrace_noncomm {K : Type} [Field K] [IsAlgClosed K]
    (V : ValuationSubring K) (s : V) {n : ℤ} {t₀ c₀ : ResidueField V}
    (h : LinkCoordinates n (residue V s) t₀ c₀)
    (hs : residue V s ≠ 2) (ht : t₀ ≠ 0) (ht₂ : t₀ ≠ 2) (hc₀ : c₀ ^ 2 ≠ 4) :
    ∃ (t c : V) (u v : SL₂ K),
      residue V t = t₀ ∧ residue V c = c₀ ∧
      sqTrace (u : Matrix (Fin 2) (Fin 2) K) = (c : K) ^ 2 ∧
      sqTrace (v : Matrix (Fin 2) (Fin 2) K) = (c : K) ^ 2 ∧
      sqTrace ((w u v : SL₂ K) : Matrix (Fin 2) (Fin 2) K) = (s : K) ^ 2 ∧
      ¬ Commute u v := by
  obtain ⟨t, c, u, v, htr, hcr, hu, hv, _, hw, _, _, hcomm, _, _, _, _⟩ :=
    lift_link_representation_full V s h hs ht ht₂ hc₀
  refine ⟨t, c, u, v, htr, hcr, ?_, ?_, ?_, ?_⟩
  · rw [sqTrace_coe_sl2, hu]
  · rw [sqTrace_coe_sl2, hv]
  · rw [sqTrace_coe_sl2, hw]
  · intro hc
    apply hcomm
    have h1 : u * v * u⁻¹ * v⁻¹ = 1 := by
      rw [hc.eq, mul_assoc v u u⁻¹, mul_inv_cancel, mul_one, mul_inv_cancel]
    rw [h1, tr_one]

end LinkCoordinatesAlgebra

section FilledKnotFamilyBridges

variable {L E : Type*} [Field L] [Field E] [Algebra (RatFunc L) E]

local notation "φ" => algebraMap (RatFunc L) E

/-- Uniqueness of the rational meridian-product trace `t : RatFunc L` recovered by
`FilledKnotFamily.exists_ratFunc_meridian_product`. -/
theorem existsUnique_ratFunc_meridian_product [CharZero E] (u v : SL₂ E) (hv : tr v = tr u)
    (hu : tr u ≠ 0) (c₂ p m : RatFunc L)
    (hc₂ : φ c₂ = tr u ^ 2) (hp : φ p = tr (u * v⁻¹) ^ 2) (hm : φ m = tr (u * v) ^ 2) :
    ∃! t : RatFunc L, φ t = tr (u * v⁻¹) := by
  obtain ⟨t, ht⟩ := exists_ratFunc_meridian_product u v hv hu c₂ p m hc₂ hp hm
  refine ⟨t, ht, fun t' ht' => (algebraMap (RatFunc L) E).injective (ht'.trans ht.symm)⟩

/-- From equal meridian traces (`tr v = tr u ≠ 0`) and rational squared traces `c₂, p, m`,
all four signed/derived traces `tr (u * v⁻¹)`, `tr (u * v)`, `tr [u, v]`, and `tr (w u v)`
simultaneously descend to `RatFunc L`. -/
theorem exists_ratFunc_full_pair_traces [CharZero E] (u v : SL₂ E) (hv : tr v = tr u)
    (hu : tr u ≠ 0) (c₂ p m : RatFunc L)
    (hc₂ : φ c₂ = tr u ^ 2) (hp : φ p = tr (u * v⁻¹) ^ 2) (hm : φ m = tr (u * v) ^ 2) :
    ∃ t t' q s : RatFunc L,
      φ t = tr (u * v⁻¹) ∧
      φ t' = tr (u * v) ∧
      φ q = tr (u * v * u⁻¹ * v⁻¹) ∧
      φ s = tr (w u v) := by
  obtain ⟨t, ht⟩ := exists_ratFunc_meridian_product u v hv hu c₂ p m hc₂ hp hm
  refine ⟨t, c₂ - t, 2 + (t - 2) * (t + 2 - c₂), 2 + t ^ 2 * ((t - 2) * (t + 2 - c₂)),
    ht, ?_, ?_, ?_⟩
  · simp only [map_sub, hc₂, ht]
    have hmul := SL2.trace_mul_add_trace_mul_inv u v
    rw [hv] at hmul
    linear_combination -hmul
  · simp only [map_add, map_mul, map_sub, map_ofNat, ht, hc₂]
    have hcomm := DoubleTwist.trace_commutator_eq (u := u) (v := v) (c := tr u) rfl hv
    linear_combination -hcomm
  · simp only [map_add, map_mul, map_sub, map_pow, map_ofNat, ht, hc₂]
    exact (DoubleTwist.tr_w (u := u) (v := v) (c := tr u) rfl hv).symm

/-- **Strengthened Filled-Pair Constancy Theorem (bridging `FilledKnotFamily` +
`ReducibleMetabelian` + `Trace`):** for `5 ≤ n.natAbs` over `RatFunc L` (`[IsAlgClosed L]`,
`[CharZero L]`, `[CharZero E]`), an irreducible filled pair `(u, v)` with descending squared
traces has constant `tr (w u v)`, `tr (u * v⁻¹)`, `tr (u * v)`, `tr [u, v]`, `c₂`, `p`, `m`, AND
is necessarily an irreducible pair `¬ IsReduciblePair (u : Mat) (v : Mat)`. -/
theorem constant_trace_data_of_squared_complete [IsAlgClosed L] [CharZero L] [CharZero E]
    {n : ℤ} (hn : 5 ≤ n.natAbs) (u v : SL₂ E)
    (hrel : w u v ^ n * u * (w u v ^ n)⁻¹ = v)
    (hu : tr u ≠ 0) (hirr : tr (u * v * u⁻¹ * v⁻¹) ≠ 2)
    (c₂ p m : RatFunc L) (hc₂ : φ c₂ = tr u ^ 2)
    (hp : φ p = tr (u * v⁻¹) ^ 2) (hm : φ m = tr (u * v) ^ 2) :
    ∃ s₀ t₀ c₀ : L,
      tr (w u v) = φ (RatFunc.C s₀) ∧
      tr (u * v⁻¹) = φ (RatFunc.C t₀) ∧
      tr (u * v) = φ (RatFunc.C (c₀ - t₀)) ∧
      tr (u * v * u⁻¹ * v⁻¹) = φ (RatFunc.C (2 + (t₀ - 2) * (t₀ + 2 - c₀))) ∧
      c₂ = RatFunc.C c₀ ∧
      p = RatFunc.C (t₀ ^ 2) ∧
      m = RatFunc.C ((c₀ - t₀) ^ 2) ∧
      ¬ IsReduciblePair (u : Matrix (Fin 2) (Fin 2) E) (v : Matrix (Fin 2) (Fin 2) E) := by
  obtain ⟨s₀, t₀, c₀, hs, ht, hc⟩ :=
    constant_trace_data_of_squared hn u v hrel hu hirr c₂ p m hc₂ hp hm
  have hv : tr v = tr u := by rw [← hrel, tr_conj]
  have htu : tr u ^ 2 = φ (RatFunc.C c₀) := by rw [← hc₂, hc]
  have huv : tr (u * v) = φ (RatFunc.C (c₀ - t₀)) := by
    have hadd := SL2.trace_mul_add_trace_mul_inv u v
    rw [hv, ht] at hadd
    rw [map_sub, map_sub]
    linear_combination hadd + htu
  have hcomm : tr (u * v * u⁻¹ * v⁻¹) = φ (RatFunc.C (2 + (t₀ - 2) * (t₀ + 2 - c₀))) := by
    have hce := DoubleTwist.trace_commutator_eq (u := u) (v := v) (c := tr u) rfl hv
    rw [ht, htu] at hce
    simp only [map_add, map_mul, map_sub, map_ofNat]
    linear_combination hce
  have hpC : p = RatFunc.C (t₀ ^ 2) := by
    apply (algebraMap (RatFunc L) E).injective
    rw [hp, ht, map_pow, map_pow]
  have hmC : m = RatFunc.C ((c₀ - t₀) ^ 2) := by
    apply (algebraMap (RatFunc L) E).injective
    rw [hm, huv, map_pow, map_pow]
  exact ⟨s₀, t₀, c₀, hs, ht, huv, hcomm, hc, hpC, hmC,
    not_isReduciblePair_of_trace_commutator_ne_two hirr⟩

/-- Trace of an integer power `g ^ n` in `SL₂(E)` stays in the constant subfield whenever
`tr g` is constant. -/
theorem tr_zpow_const_of_tr_const (g : SL₂ E) (n : ℤ) {s₀ : L}
    (hs : tr g = φ (RatFunc.C s₀)) :
    ∃ r₀ : L, tr (g ^ n) = φ (RatFunc.C r₀) := by
  let ψ : L →+* E := (algebraMap (RatFunc L) E).comp RatFunc.C
  have htr : tr (g ^ n) =
      (Chebyshev.S E (n - 1)).eval (tr g) * tr g - 2 * (Chebyshev.S E (n - 2)).eval (tr g) := by
    have h := congrArg Matrix.trace (SL2.coe_zpow g n)
    simp only [Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin,
      smul_eq_mul, Nat.cast_ofNat] at h
    change (↑(g ^ n) : Matrix (Fin 2) (Fin 2) E).trace =
      (Chebyshev.S E (n - 1)).eval (tr g) * (↑g : Matrix (Fin 2) (Fin 2) E).trace -
        2 * (Chebyshev.S E (n - 2)).eval (tr g)
    rw [h]
    ring
  refine ⟨(Chebyshev.S L (n - 1)).eval s₀ * s₀ - 2 * (Chebyshev.S L (n - 2)).eval s₀, ?_⟩
  have hmap (k : ℤ) : ψ ((Chebyshev.S L k).eval s₀) = (Chebyshev.S E k).eval (ψ s₀) := by
    rw [← eval_map_apply, Chebyshev.map_S]
  change tr (g ^ n) = ψ _
  rw [htr, hs]
  change (Chebyshev.S E (n - 1)).eval (ψ s₀) * ψ s₀ - 2 * (Chebyshev.S E (n - 2)).eval (ψ s₀) = _
  simp only [map_sub, map_mul, map_ofNat, hmap]

/-- **Strengthened Filled-Link Constancy Theorem (bridging `FilledKnotFamily` + `Trace` +
`ReducibleMetabelian`):** on `LinkGroup` with twist slope `ρ mJ = ρ lJ ^ n` (`5 ≤ n.natAbs`),
descending squared traces force constancy of `tr (ρ lJ)`, `tr (ρ mJ)`, `tr (ρ u * (ρ v)⁻¹)`,
`tr (ρ u * ρ v)`, `tr [ρ u, ρ v]`, `c₂, p, m`, and irreducibility of `(ρ u, ρ v)`. -/
theorem constant_trace_data_of_filled_link_complete [IsAlgClosed L] [CharZero L] [CharZero E]
    {n : ℤ} (hn : 5 ≤ n.natAbs) (ρ : LinkGroup →* SL₂ E)
    (hfill : ρ LinkGroup.mJ = ρ LinkGroup.lJ ^ n) (hu : tr (ρ LinkGroup.u) ≠ 0)
    (hirr : tr (ρ LinkGroup.u * ρ LinkGroup.v * (ρ LinkGroup.u)⁻¹ * (ρ LinkGroup.v)⁻¹) ≠ 2)
    (c₂ p m : RatFunc L) (hc₂ : φ c₂ = tr (ρ LinkGroup.u) ^ 2)
    (hp : φ p = tr (ρ LinkGroup.u * (ρ LinkGroup.v)⁻¹) ^ 2)
    (hm : φ m = tr (ρ LinkGroup.u * ρ LinkGroup.v) ^ 2) :
    ∃ s₀ t₀ c₀ m₀ : L,
      tr (ρ LinkGroup.lJ) = φ (RatFunc.C s₀) ∧
      tr (ρ LinkGroup.mJ) = φ (RatFunc.C m₀) ∧
      tr (ρ LinkGroup.u * (ρ LinkGroup.v)⁻¹) = φ (RatFunc.C t₀) ∧
      tr (ρ LinkGroup.u * ρ LinkGroup.v) = φ (RatFunc.C (c₀ - t₀)) ∧
      c₂ = RatFunc.C c₀ ∧
      p = RatFunc.C (t₀ ^ 2) ∧
      m = RatFunc.C ((c₀ - t₀) ^ 2) ∧
      ¬ IsReduciblePair (ρ LinkGroup.u : Matrix (Fin 2) (Fin 2) E)
        (ρ LinkGroup.v : Matrix (Fin 2) (Fin 2) E) := by
  have hw : ρ LinkGroup.lJ = w (ρ LinkGroup.u) (ρ LinkGroup.v) := by
    rw [LinkGroup.lJ_eq_doubleTwist_w]
    simp only [w, map_mul, map_inv, map_pow]
  have hrel : w (ρ LinkGroup.u) (ρ LinkGroup.v) ^ n * ρ LinkGroup.u *
      (w (ρ LinkGroup.u) (ρ LinkGroup.v) ^ n)⁻¹ = ρ LinkGroup.v := by
    rw [← hw, ← hfill, ← map_inv, ← map_mul, ← map_mul, LinkGroup.conj_mJ_u]
  obtain ⟨s₀, t₀, c₀, hs, ht, huv, _, hc, hpC, hmC, hirr'⟩ :=
    constant_trace_data_of_squared_complete hn (ρ LinkGroup.u) (ρ LinkGroup.v)
      hrel hu hirr c₂ p m hc₂ hp hm
  rw [← hw] at hs
  obtain ⟨m₀, hm₀⟩ := tr_zpow_const_of_tr_const (ρ LinkGroup.lJ) n hs
  rw [← hfill] at hm₀
  exact ⟨s₀, t₀, c₀, m₀, hs, hm₀, ht, huv, hc, hpC, hmC, hirr'⟩

/-- **Transcendence vs Rational Constancy Dichotomy (bridging `FilledKnotFamily` +
`SelectedLinkBranch`):** over `RatFunc L` (`[IsAlgClosed L] [CharZero L] [CharZero E]`), for
negative twist exponent `n = -(m + 1)` with `4 ≤ m` (so `5 ≤ n.natAbs`), an irreducible filled
pair with descending squared traces cannot have a transcendental word trace over `L`
(transcendence of `tr (w u v)` would force transcendence of `tr u ^ 2` by
`LinkCoordinates.transcendental_meridian_sq`, contradicting `constant_trace_data_of_squared`). -/
theorem not_transcendental_word_trace_of_filled_ratFunc [IsAlgClosed L] [CharZero L] [CharZero E]
    {m : ℕ} (hm4 : 4 ≤ m) (u v : SL₂ E)
    (hrel : w u v ^ (-((m : ℤ) + 1)) * u * (w u v ^ (-((m : ℤ) + 1)))⁻¹ = v)
    (hu : tr u ≠ 0) (hirr : tr (u * v * u⁻¹ * v⁻¹) ≠ 2)
    (c₂ p q : RatFunc L) (hc₂ : φ c₂ = tr u ^ 2)
    (hp : φ p = tr (u * v⁻¹) ^ 2) (hq : φ q = tr (u * v) ^ 2) :
    letI : Algebra L E := ((algebraMap (RatFunc L) E).comp RatFunc.C).toAlgebra
    ¬ Transcendental L (tr (w u v)) ∧ ¬ Transcendental L (tr u ^ 2) := by
  let : Algebra L E := ((algebraMap (RatFunc L) E).comp RatFunc.C).toAlgebra
  have hn : 5 ≤ (-((m : ℤ) + 1)).natAbs := by omega
  obtain ⟨s₀, t₀, c₀, hs, _, _, _, hc, _, _, _⟩ :=
    constant_trace_data_of_squared_complete hn u v hrel hu hirr c₂ p q hc₂ hp hq
  have hc_alg : IsAlgebraic L (tr u ^ 2) := by
    rw [← hc₂, hc]
    exact isAlgebraic_algebraMap c₀
  have hs_alg : IsAlgebraic L (tr (w u v)) := by
    rw [hs]
    exact isAlgebraic_algebraMap s₀
  exact ⟨fun ht => ht hs_alg, fun ht => ht hc_alg⟩

/-- **Existence of Transcendental Selected-Branch Lifts (bridging
`SelectedLinkBranch.exists_valuation_of_parameters`, `lift_link_representation`,
`LinkCoordinates.transcendental_meridian_sq`, and `ReducibleMetabelian`):**
given an algebraically independent parameter `x` over `k` (`[Field k]`, `[NeZero (2 : k)]`,
`[Field K]`, `[IsAlgClosed K]`, `[Algebra k K]`) and any nondegenerate residue solution
`LinkCoordinates (-(m + 1)) s₀ t₀ c₀` in `k`, there exist a valuation subring `V` of `K` and an
irreducible `SL₂(K)` filled representation `(u, v)` specializing to `(s₀, t₀, c₀)` at `V` whose
word trace equals `x` and whose squared meridian trace `tr u ^ 2` is **transcendental** over `k`. -/
theorem exists_transcendental_selected_link_lift {k K : Type*} [Field k] [Field K] [IsAlgClosed K]
    [Algebra k K] [NeZero (2 : k)] {m : ℕ} {x : K} (hx : Transcendental k x)
    {s₀ t₀ c₀ : k} (h : LinkCoordinates (-((m : ℤ) + 1)) s₀ t₀ c₀)
    (hs₀ : s₀ ≠ 2) (ht₀ : t₀ ≠ 0) (ht₂ : t₀ ≠ 2) (hc₀ : c₀ ^ 2 ≠ 4) :
    ∃ (V : ValuationSubring K) (f : k →+* V) (s t c : V) (u v : SL₂ K),
      (s : K) = x ∧
      residue V s = residue V (f s₀) ∧
      residue V t = residue V (f t₀) ∧
      residue V c = residue V (f c₀) ∧
      tr u = (c : K) ∧
      tr v = (c : K) ∧
      tr (u * v⁻¹) = (t : K) ∧
      tr (w u v) = x ∧
      w u v ^ (-((m : ℤ) + 1)) * u * (w u v ^ (-((m : ℤ) + 1)))⁻¹ = v ∧
      ¬ IsReduciblePair (u : Matrix (Fin 2) (Fin 2) K) (v : Matrix (Fin 2) (Fin 2) K) ∧
      Transcendental k (tr u ^ 2) := by
  have hind : AlgebraicIndependent k (fun _ : Unit => x) := by
    let toPoly : MvPolynomial Unit k →ₐ[k] k[X] :=
      MvPolynomial.aeval (fun _ : Unit => Polynomial.X)
    let fromPoly : k[X] →ₐ[k] MvPolynomial Unit k :=
      Polynomial.aeval (MvPolynomial.X ())
    have hcomp : ∀ p : MvPolynomial Unit k,
        Polynomial.aeval x (toPoly p) = MvPolynomial.aeval (fun _ : Unit => x) p := by
      intro p
      induction p using MvPolynomial.induction_on with
      | C a => simp [toPoly]
      | add f g ihf ihg => rw [map_add, map_add, map_add, ihf, ihg]
      | mul_X f u ih =>
        cases u
        rw [map_mul, map_mul, map_mul, ih]
        simp [toPoly]
    have hback : ∀ p : MvPolynomial Unit k, fromPoly (toPoly p) = p := by
      intro p
      induction p using MvPolynomial.induction_on with
      | C a => simp [toPoly, fromPoly]
      | add f g ihf ihg => rw [map_add, map_add, ihf, ihg]
      | mul_X f u ih =>
        cases u
        rw [map_mul, map_mul, ih]
        simp [toPoly, fromPoly]
    rw [algebraicIndependent_iff]
    intro p hp
    have hzero : toPoly p = 0 :=
      transcendental_iff_injective.mp hx (by rw [map_zero]; exact (hcomp p).trans hp)
    rw [← hback p, hzero, map_zero]
  obtain ⟨V, f, sval, hsK, hsres⟩ :=
    exists_valuation_of_parameters hind (fun _ : Unit => s₀)
  let g : k →+* ResidueField V := (residue V).comp f
  have hres : LinkCoordinates (-((m : ℤ) + 1)) (residue V (sval ())) (g t₀) (g c₀) := by
    rw [hsres ()]
    exact h.map g
  have hgs : residue V (sval ()) ≠ 2 := by
    rw [hsres ()]
    intro he
    change g s₀ = 2 at he
    have h2 : g s₀ = g 2 := by simpa only [map_ofNat] using he
    exact hs₀ (g.injective h2)
  have hgt : g t₀ ≠ 0 := by
    intro he
    exact ht₀ (g.injective (by simpa only [map_zero] using he))
  have hgt₂ : g t₀ ≠ 2 := by
    intro he
    exact ht₂ (g.injective (by simpa only [map_ofNat] using he))
  have hgc : g c₀ ^ 2 ≠ 4 := by
    intro he
    have h4 : g (c₀ ^ 2) = g 4 := by simpa only [map_pow, map_ofNat] using he
    exact hc₀ (g.injective h4)
  obtain ⟨t, c, u, v, htr, hcr, hu, hv, htuv, hw, hrel, hlc, _, hirr, _, _, _⟩ :=
    lift_link_representation_full V (sval ()) hres hgs hgt hgt₂ hgc
  have htr_trans : Transcendental k (tr u ^ 2) := by
    rw [hu]
    have hsx : (sval () : K) = x := hsK ()
    rw [hsx] at hlc
    exact hlc.transcendental_meridian_sq hx
  exact ⟨V, f, sval (), t, c, u, v, hsK (), hsres (), htr, hcr, hu, hv, htuv,
    hw.trans (hsK ()), hrel, hirr, htr_trans⟩

/-- `AreIntertwined` invariance of `FilledKnotFamily.constant_trace_data_of_filled_link`:
if `σ` is `GL₂(E)`-intertwined with a filled link representation `ρ`, then `σ` yields the exact
same constant coordinates and irreducibility. -/
theorem constant_trace_data_of_filled_link_intertwined [IsAlgClosed L] [CharZero L] [CharZero E]
    {n : ℤ} (hn : 5 ≤ n.natAbs) {ρ σ : LinkGroup →* SL₂ E} (hint : AreIntertwined ρ σ)
    (hfill : ρ LinkGroup.mJ = ρ LinkGroup.lJ ^ n) (hu : tr (ρ LinkGroup.u) ≠ 0)
    (hirr : tr (ρ LinkGroup.u * ρ LinkGroup.v * (ρ LinkGroup.u)⁻¹ * (ρ LinkGroup.v)⁻¹) ≠ 2)
    (c₂ p m : RatFunc L) (hc₂ : φ c₂ = tr (ρ LinkGroup.u) ^ 2)
    (hp : φ p = tr (ρ LinkGroup.u * (ρ LinkGroup.v)⁻¹) ^ 2)
    (hm : φ m = tr (ρ LinkGroup.u * ρ LinkGroup.v) ^ 2) :
    ∃ s₀ t₀ c₀ m₀ : L,
      tr (σ LinkGroup.lJ) = φ (RatFunc.C s₀) ∧
      tr (σ LinkGroup.mJ) = φ (RatFunc.C m₀) ∧
      tr (σ LinkGroup.u * (σ LinkGroup.v)⁻¹) = φ (RatFunc.C t₀) ∧
      tr (σ LinkGroup.u * σ LinkGroup.v) = φ (RatFunc.C (c₀ - t₀)) ∧
      c₂ = RatFunc.C c₀ ∧
      ¬ IsReduciblePair (σ LinkGroup.u : Matrix (Fin 2) (Fin 2) E)
        (σ LinkGroup.v : Matrix (Fin 2) (Fin 2) E) := by
  obtain ⟨s₀, t₀, c₀, m₀, hs, hm₀, ht, huv, hc, _, _, hirr'⟩ :=
    constant_trace_data_of_filled_link_complete hn ρ hfill hu hirr c₂ p m hc₂ hp hm
  refine ⟨s₀, t₀, c₀, m₀, ?_, ?_, ?_, ?_, hc, ?_⟩
  · rw [← tr_eq_of_areIntertwined hint LinkGroup.lJ]; exact hs
  · rw [← tr_eq_of_areIntertwined hint LinkGroup.mJ]; exact hm₀
  · have h := tr_eq_of_areIntertwined hint (LinkGroup.u * LinkGroup.v⁻¹)
    simp only [map_mul, map_inv] at h
    rw [← h]; exact ht
  · have h := tr_eq_of_areIntertwined hint (LinkGroup.u * LinkGroup.v)
    simp only [map_mul] at h
    rw [← h]; exact huv
  · exact (isReduciblePair_iff_of_areIntertwined hint LinkGroup.u LinkGroup.v).not.mp hirr'

end FilledKnotFamilyBridges

/-- **Pillar 4 Package (`FilledKnotSelectedBranchPackage`):** unifies
`Paper.Characters.FilledKnotFamily` and `Paper.Characters.SelectedLinkBranch` with
`Lib.Algebra.ReducibleMetabelian` and `Lib.Algebra.PeripheralTrace` over an algebraically closed
characteristic-zero field `L` and an algebraically closed extension `E` of `RatFunc L`. -/
structure FilledKnotSelectedBranchPackage (L E : Type) [Field L] [IsAlgClosed L] [CharZero L]
    [Field E] [IsAlgClosed E] [CharZero E] [Algebra (RatFunc L) E] : Prop where
  /-- Rational recovery of all four signed/derived traces from descending squared traces. -/
  ratFunc_recovery :
    ∀ (u v : SL₂ E), tr v = tr u → tr u ≠ 0 →
      ∀ c₂ p m : RatFunc L,
        algebraMap (RatFunc L) E c₂ = tr u ^ 2 →
        algebraMap (RatFunc L) E p = tr (u * v⁻¹) ^ 2 →
        algebraMap (RatFunc L) E m = tr (u * v) ^ 2 →
        ∃! t : RatFunc L, algebraMap (RatFunc L) E t = tr (u * v⁻¹)
  /-- Full filled-pair rational constancy and irreducibility for `5 ≤ |n|`. -/
  filled_pair_constancy :
    ∀ {n : ℤ}, 5 ≤ n.natAbs → ∀ (u v : SL₂ E),
      w u v ^ n * u * (w u v ^ n)⁻¹ = v → tr u ≠ 0 → tr (u * v * u⁻¹ * v⁻¹) ≠ 2 →
      ∀ c₂ p m : RatFunc L,
        algebraMap (RatFunc L) E c₂ = tr u ^ 2 →
        algebraMap (RatFunc L) E p = tr (u * v⁻¹) ^ 2 →
        algebraMap (RatFunc L) E m = tr (u * v) ^ 2 →
        ∃ s₀ t₀ c₀ : L,
          tr (w u v) = algebraMap (RatFunc L) E (RatFunc.C s₀) ∧
          tr (u * v⁻¹) = algebraMap (RatFunc L) E (RatFunc.C t₀) ∧
          c₂ = RatFunc.C c₀ ∧
          ¬ IsReduciblePair (u : Matrix (Fin 2) (Fin 2) E) (v : Matrix (Fin 2) (Fin 2) E)
  /-- Full filled crossing-circle link constancy for `5 ≤ |n|`. -/
  filled_link_constancy :
    ∀ {n : ℤ}, 5 ≤ n.natAbs → ∀ (ρ : LinkGroup →* SL₂ E),
      ρ LinkGroup.mJ = ρ LinkGroup.lJ ^ n → tr (ρ LinkGroup.u) ≠ 0 →
      tr (ρ LinkGroup.u * ρ LinkGroup.v * (ρ LinkGroup.u)⁻¹ * (ρ LinkGroup.v)⁻¹) ≠ 2 →
      ∀ c₂ p m : RatFunc L,
        algebraMap (RatFunc L) E c₂ = tr (ρ LinkGroup.u) ^ 2 →
        algebraMap (RatFunc L) E p = tr (ρ LinkGroup.u * (ρ LinkGroup.v)⁻¹) ^ 2 →
        algebraMap (RatFunc L) E m = tr (ρ LinkGroup.u * ρ LinkGroup.v) ^ 2 →
        ∃ s₀ t₀ c₀ m₀ : L,
          tr (ρ LinkGroup.lJ) = algebraMap (RatFunc L) E (RatFunc.C s₀) ∧
          tr (ρ LinkGroup.mJ) = algebraMap (RatFunc L) E (RatFunc.C m₀) ∧
          tr (ρ LinkGroup.u * (ρ LinkGroup.v)⁻¹) = algebraMap (RatFunc L) E (RatFunc.C t₀) ∧
          c₂ = RatFunc.C c₀
  /-- Selected residue branch lifting over any valuation subring of `E`, producing irreducible
  representations with regular meridians. -/
  selected_branch_lift :
    ∀ (V : ValuationSubring E) (s : V) {n : ℤ} {t₀ c₀ : ResidueField V},
      LinkCoordinates n (residue V s) t₀ c₀ →
      residue V s ≠ 2 → t₀ ≠ 0 → t₀ ≠ 2 → c₀ ^ 2 ≠ 4 →
      ∃ (t c : V) (u v : SL₂ E),
        residue V t = t₀ ∧ residue V c = c₀ ∧
        tr u = (c : E) ∧ tr v = (c : E) ∧
        tr (u * v⁻¹) = (t : E) ∧ tr (w u v) = (s : E) ∧
        w u v ^ n * u * (w u v ^ n)⁻¹ = v ∧
        ¬ IsReduciblePair (u : Matrix (Fin 2) (Fin 2) E) (v : Matrix (Fin 2) (Fin 2) E) ∧
        IsUnit (c ^ 2 - 4)
  /-- Transcendental word trace forces transcendental squared meridian trace for negative twist. -/
  transcendental_meridian :
    ∀ {m : ℕ} {s t c : E},
      letI : Algebra L E := ((algebraMap (RatFunc L) E).comp RatFunc.C).toAlgebra
      LinkCoordinates (-((m : ℤ) + 1)) s t c → Transcendental L s → Transcendental L (c ^ 2)

/-- Canonical construction of `FilledKnotSelectedBranchPackage`. -/
theorem filledKnotSelectedBranchPackage (L E : Type) [Field L] [IsAlgClosed L] [CharZero L]
    [Field E] [IsAlgClosed E] [CharZero E] [Algebra (RatFunc L) E] :
    FilledKnotSelectedBranchPackage L E where
  ratFunc_recovery := existsUnique_ratFunc_meridian_product
  filled_pair_constancy hn u v hrel hu hirr c₂ p m hc₂ hp hm := by
    obtain ⟨s₀, t₀, c₀, hs, ht, _, _, hc, _, _, hirr'⟩ :=
      constant_trace_data_of_squared_complete hn u v hrel hu hirr c₂ p m hc₂ hp hm
    exact ⟨s₀, t₀, c₀, hs, ht, hc, hirr'⟩
  filled_link_constancy hn ρ hfill hu hirr c₂ p m hc₂ hp hm := by
    obtain ⟨s₀, t₀, c₀, m₀, hs, hm₀, ht, _, hc, _, _, _⟩ :=
      constant_trace_data_of_filled_link_complete hn ρ hfill hu hirr c₂ p m hc₂ hp hm
    exact ⟨s₀, t₀, c₀, m₀, hs, hm₀, ht, hc⟩
  selected_branch_lift V s {n} {t₀} {c₀} h hs ht ht₂ hc₀ := by
    obtain ⟨t, c, u, v, htr, hcr, hu, hv, htuv, hw, hrel, _, _, hirr, hcunit, _, _⟩ :=
      lift_link_representation_full V s h hs ht ht₂ hc₀
    exact ⟨t, c, u, v, htr, hcr, hu, hv, htuv, hw, hrel, hirr, hcunit⟩
  transcendental_meridian h hs := by
    let : Algebra L E := ((algebraMap (RatFunc L) E).comp RatFunc.C).toAlgebra
    exact h.transcendental_meridian_sq hs

end FilledKnotSelectedBranchSection

/-! ### 5. Free-Pair Trace Subalgebras & Concrete Satellite External Constancy -/

section FreePairSatelliteConstancySection

open ExoticS4 ExoticS4.Characters ExoticS4.Characters.SL2 ExoticS4.Characters.DoubleTwist
open ExoticS4.PeripheralTrace ExoticS4.KnotBar.Satellite

section FreePairTraceExtensions

variable {R A G : Type*} [CommRing R] [CommRing A] [Algebra R A] [Group G]

/-- Trace subalgebra membership using the inverse-product Fricke coordinate `tr (ρ (a * b⁻¹))`:
since `tr (a * b) = tr a * tr b - tr (a * b⁻¹)`, membership of `tr (ρ a)`, `tr (ρ b)`, and
`tr (ρ (a * b⁻¹))` in `S` controls the trace of every word in `Subgroup.closure {a, b}`. -/
theorem trace_mem_of_mem_closure_pair_inv_product (ρ : G →* SL₂ A) (S : Subalgebra R A)
    {a b w : G} (ha : tr (ρ a) ∈ S) (hb : tr (ρ b) ∈ S) (habinv : tr (ρ (a * b⁻¹)) ∈ S)
    (hw : w ∈ Subgroup.closure ({a, b} : Set G)) : tr (ρ w) ∈ S := by
  have hab : tr (ρ (a * b)) ∈ S := by
    have he : tr (ρ (a * b)) = tr (ρ a) * tr (ρ b) - tr (ρ (a * b⁻¹)) := by
      have h := SL2.trace_mul_add_trace_mul_inv (ρ a) (ρ b)
      rw [← map_inv, ← map_mul, ← map_mul] at h
      linear_combination h
    rw [he]
    exact S.sub_mem (S.mul_mem ha hb) habinv
  exact trace_mem_of_mem_closure_pair ρ S ha hb hab hw

/-- Commutators and double-twist words of two generators have traces inside any subalgebra
containing the three Fricke coordinates. -/
theorem trace_commutator_and_w_mem_subalgebra (ρ : G →* SL₂ A) (S : Subalgebra R A)
    {a b : G} (ha : tr (ρ a) ∈ S) (hb : tr (ρ b) ∈ S) (hab : tr (ρ (a * b)) ∈ S) :
    tr (ρ ⁅a, b⁆) ∈ S ∧ tr (ρ (DoubleTwist.w a b)) ∈ S := by
  have hmemA : a ∈ Subgroup.closure ({a, b} : Set G) := Subgroup.subset_closure (by simp)
  have hmemB : b ∈ Subgroup.closure ({a, b} : Set G) := Subgroup.subset_closure (by simp)
  have hcomm : ⁅a, b⁆ ∈ Subgroup.closure ({a, b} : Set G) := by
    rw [commutatorElement_def]
    exact mul_mem (mul_mem (mul_mem hmemA hmemB) (inv_mem hmemA)) (inv_mem hmemB)
  have hw : DoubleTwist.w a b ∈ Subgroup.closure ({a, b} : Set G) := by
    unfold DoubleTwist.w
    exact mul_mem (pow_mem (mul_mem hmemB (inv_mem hmemA)) 2)
      (pow_mem (mul_mem (inv_mem hmemB) hmemA) 2)
  exact ⟨trace_mem_of_mem_closure_pair ρ S ha hb hab hcomm,
    trace_mem_of_mem_closure_pair ρ S ha hb hab hw⟩

/-- Symmetry of two-generator trace subalgebra membership under swapping `a` and `b`. -/
theorem trace_mem_of_mem_closure_pair_symm (ρ : G →* SL₂ A) (S : Subalgebra R A)
    {a b w : G} (ha : tr (ρ a) ∈ S) (hb : tr (ρ b) ∈ S) (hba : tr (ρ (b * a)) ∈ S)
    (hw : w ∈ Subgroup.closure ({a, b} : Set G)) : tr (ρ w) ∈ S := by
  have hab : tr (ρ (a * b)) ∈ S := by
    have h : tr (ρ (a * b)) = tr (ρ (b * a)) := by
      rw [map_mul, map_mul, SL2.tr_mul_comm]
    rwa [h]
  exact trace_mem_of_mem_closure_pair ρ S ha hb hab hw

/-- On the rank-2 free group `FreeGroup (Fin 2)`, every word has trace in any subalgebra
containing the three Fricke coordinates `tr (ρ x₀)`, `tr (ρ x₁)`, `tr (ρ (x₀ x₁))`. -/
theorem trace_mem_freeGroup_of_generators (ρ : FreeGroup (Fin 2) →* SL₂ A) (S : Subalgebra R A)
    (h0 : tr (ρ (FreeGroup.of 0)) ∈ S) (h1 : tr (ρ (FreeGroup.of 1)) ∈ S)
    (h01 : tr (ρ (FreeGroup.of 0 * FreeGroup.of 1)) ∈ S) (w : FreeGroup (Fin 2)) :
    tr (ρ w) ∈ S := by
  have htop :
      Subgroup.closure ({FreeGroup.of 0, FreeGroup.of 1} : Set (FreeGroup (Fin 2))) = ⊤ := by
    rw [eq_top_iff, ← FreeGroup.closure_range_of, Subgroup.closure_le]
    rintro _ ⟨i, rfl⟩
    apply Subgroup.subset_closure
    fin_cases i <;> simp
  have hmem :
      w ∈ Subgroup.closure ({FreeGroup.of 0, FreeGroup.of 1} : Set (FreeGroup (Fin 2))) := by
    rw [htop]
    exact Subgroup.mem_top w
  exact trace_mem_of_mem_closure_pair ρ S h0 h1 h01 hmem

/-- Pullback of two-generator trace subalgebra membership along any group homomorphism whose
range lies inside `Subgroup.closure {a, b}`. -/
theorem trace_mem_comp_of_range_le_closure {H : Type*} [Group H] (ρ : G →* SL₂ A)
    (f : H →* G) (S : Subalgebra R A) {a b : G}
    (ha : tr (ρ a) ∈ S) (hb : tr (ρ b) ∈ S) (hab : tr (ρ (a * b)) ∈ S)
    (hf : f.range ≤ Subgroup.closure ({a, b} : Set G)) (w : H) :
    tr ((ρ.comp f) w) ∈ S :=
  trace_mem_of_mem_closure_pair ρ S ha hb hab (hf ⟨w, rfl⟩)

/-- Trace subalgebra membership is preserved by `GL₂(A)` intertwining: if `σ` is intertwined
with `ρ`, then `σ` has all closure-pair traces in `S` whenever `ρ` does. -/
theorem trace_mem_of_mem_closure_pair_of_areIntertwined {ρ σ : G →* SL₂ A} (S : Subalgebra R A)
    (hint : AreIntertwined ρ σ) {a b w : G}
    (ha : tr (ρ a) ∈ S) (hb : tr (ρ b) ∈ S) (hab : tr (ρ (a * b)) ∈ S)
    (hw : w ∈ Subgroup.closure ({a, b} : Set G)) : tr (σ w) ∈ S := by
  rw [← tr_eq_of_areIntertwined hint w]
  exact trace_mem_of_mem_closure_pair ρ S ha hb hab hw

end FreePairTraceExtensions

section FreePairConstancyCrossLeaf

variable {L E G : Type*} [Field L] [Field E] [Algebra (RatFunc L) E] [Group G]

local notation "φ" => algebraMap (RatFunc L) E

/-- Variant of `square_trace_constant_of_mem_closure_pair` where the third constant coordinate
is the inverse-product `a * b⁻¹` rather than `a * b`. -/
theorem square_trace_constant_of_mem_closure_pair_inv_product (ρ : G →* SL₂ E) {a b w : G}
    (htr : ∀ u ∈ ({a, b, a * b⁻¹} : Set G),
      tr (ρ u) ^ 2 ∈ ((algebraMap (RatFunc L) E).comp RatFunc.C).range)
    (hw : w ∈ Subgroup.closure ({a, b} : Set G)) {r : RatFunc L}
    (hr : φ r = tr (ρ w) ^ 2) : ∃ c : L, r = RatFunc.C c := by
  let : Algebra L E := ((algebraMap (RatFunc L) E).comp RatFunc.C).toAlgebra
  let f : RatFunc L →ₐ[L] E := { algebraMap (RatFunc L) E with commutes' := fun _ ↦ rfl }
  let S := (algebraicClosure L E).toSubalgebra
  have H (u : G) (hu : u ∈ ({a, b, a * b⁻¹} : Set G)) : tr (ρ u) ∈ S := by
    obtain ⟨c, hc⟩ := htr u hu
    apply mem_algebraicClosure_iff'.2 (IsIntegral.of_pow (n := 2) (by decide) ?_)
    rw [← hc]
    exact isIntegral_algebraMap
  have hw' := trace_mem_of_mem_closure_pair_inv_product ρ S (H a (by simp)) (H b (by simp))
    (H (a * b⁻¹) (by simp)) hw
  have hs : f r ∈ algebraicClosure L E := by
    change φ r ∈ S
    rw [hr]
    exact S.pow_mem hw' 2
  by_contra hn
  exact RatFunc.transcendental_of_ne_C r hn
    (mem_algebraicClosure_iff.mp ((map_mem_algebraicClosure_iff f).mp hs))

/-- Conjugating a word `w ∈ Subgroup.closure {a, b}` by any `g ∈ G` leaves its rational squared
trace constant under the two-generator constancy criterion. -/
theorem square_trace_constant_of_mem_closure_pair_conj (ρ : G →* SL₂ E) {a b w : G} (g : G)
    (htr : ∀ u ∈ ({a, b, a * b} : Set G),
      tr (ρ u) ^ 2 ∈ ((algebraMap (RatFunc L) E).comp RatFunc.C).range)
    (hw : w ∈ Subgroup.closure ({a, b} : Set G)) {r : RatFunc L}
    (hr : φ r = tr (ρ (g * w * g⁻¹)) ^ 2) : ∃ c : L, r = RatFunc.C c := by
  have hr' : φ r = tr (ρ w) ^ 2 := by
    rw [hr, map_mul, map_mul, map_inv, SL2.tr_conj]
  exact square_trace_constant_of_mem_closure_pair ρ htr hw hr'

/-- On the rank-2 free group `FreeGroup (Fin 2)`, constancy of the three generator squared
traces forces every rational squared trace on `FreeGroup (Fin 2)` to be constant. -/
theorem square_trace_constant_of_freeGroup (ρ : FreeGroup (Fin 2) →* SL₂ E)
    (htr : ∀ u ∈ ({FreeGroup.of 0, FreeGroup.of 1,
      FreeGroup.of 0 * FreeGroup.of 1} : Set (FreeGroup (Fin 2))),
      tr (ρ u) ^ 2 ∈ ((algebraMap (RatFunc L) E).comp RatFunc.C).range)
    (w : FreeGroup (Fin 2)) {r : RatFunc L}
    (hr : φ r = tr (ρ w) ^ 2) : ∃ c : L, r = RatFunc.C c := by
  have htop :
      Subgroup.closure ({FreeGroup.of 0, FreeGroup.of 1} : Set (FreeGroup (Fin 2))) = ⊤ := by
    rw [eq_top_iff, ← FreeGroup.closure_range_of, Subgroup.closure_le]
    rintro _ ⟨i, rfl⟩
    apply Subgroup.subset_closure
    fin_cases i <;> simp
  have hmem :
      w ∈ Subgroup.closure ({FreeGroup.of 0, FreeGroup.of 1} : Set (FreeGroup (Fin 2))) := by
    rw [htop]
    exact Subgroup.mem_top w
  exact square_trace_constant_of_mem_closure_pair ρ htr hmem hr

/-- **Direct Bridge between `FilledKnotFamily` and `FreePairTrace`:** for an irreducible filled
double-twist pair `(u, v)` (`5 ≤ n.natAbs`) whose three squared traces descend to `RatFunc L`,
EVERY rational squared trace `r : RatFunc L` of EVERY word `g ∈ Subgroup.closure {u, v}` is
constant! -/
theorem square_trace_constant_on_filled_closure [IsAlgClosed L] [CharZero L] [CharZero E]
    {n : ℤ} (hn : 5 ≤ n.natAbs) (u v : SL₂ E)
    (hrel : w u v ^ n * u * (w u v ^ n)⁻¹ = v)
    (hu : tr u ≠ 0) (hirr : tr (u * v * u⁻¹ * v⁻¹) ≠ 2)
    (c₂ p m : RatFunc L) (hc₂ : φ c₂ = tr u ^ 2)
    (hp : φ p = tr (u * v⁻¹) ^ 2) (hm : φ m = tr (u * v) ^ 2)
    {g : SL₂ E} (hg : g ∈ Subgroup.closure ({u, v} : Set (SL₂ E)))
    {r : RatFunc L} (hr : φ r = tr g ^ 2) :
    ∃ c : L, r = RatFunc.C c := by
  obtain ⟨_, t₀, c₀, _, _, huv, _, hc, _, _, _⟩ :=
    constant_trace_data_of_squared_complete hn u v hrel hu hirr c₂ p m hc₂ hp hm
  have hv : tr v = tr u := by rw [← hrel, tr_conj]
  have htr : ∀ x ∈ ({u, v, u * v} : Set (SL₂ E)),
      tr ((MonoidHom.id (SL₂ E)) x) ^ 2 ∈ ((algebraMap (RatFunc L) E).comp RatFunc.C).range := by
    rintro x (hx | hx | hx)
    · rw [hx]; exact ⟨c₀, by change φ (RatFunc.C c₀) = tr u ^ 2; rw [← hc, hc₂]⟩
    · rw [hx]; exact ⟨c₀, by change φ (RatFunc.C c₀) = tr v ^ 2; rw [hv, ← hc, hc₂]⟩
    · rw [hx]
      exact ⟨(c₀ - t₀) ^ 2, by
        change φ (RatFunc.C ((c₀ - t₀) ^ 2)) = tr (u * v) ^ 2
        rw [huv, map_pow, map_pow]⟩
  exact square_trace_constant_of_mem_closure_pair (MonoidHom.id (SL₂ E)) htr hg hr

/-- **Direct Bridge between `FilledKnotFamily` and `FreePairTrace` on `LinkGroup`:**
on the crossing-circle link with twist filling `ρ mJ = ρ lJ ^ n` (`5 ≤ n.natAbs`), every word in
`Subgroup.closure {LinkGroup.u, LinkGroup.v}` (including `lJ` and the twist conjugator `c`)
has constant rational squared trace. -/
theorem square_trace_constant_on_filled_link_subgroup [IsAlgClosed L] [CharZero L] [CharZero E]
    {n : ℤ} (hn : 5 ≤ n.natAbs) (ρ : LinkGroup →* SL₂ E)
    (hfill : ρ LinkGroup.mJ = ρ LinkGroup.lJ ^ n) (hu : tr (ρ LinkGroup.u) ≠ 0)
    (hirr : tr (ρ LinkGroup.u * ρ LinkGroup.v * (ρ LinkGroup.u)⁻¹ * (ρ LinkGroup.v)⁻¹) ≠ 2)
    (c₂ p m : RatFunc L) (hc₂ : φ c₂ = tr (ρ LinkGroup.u) ^ 2)
    (hp : φ p = tr (ρ LinkGroup.u * (ρ LinkGroup.v)⁻¹) ^ 2)
    (hm : φ m = tr (ρ LinkGroup.u * ρ LinkGroup.v) ^ 2)
    {g : LinkGroup} (hg : g ∈ Subgroup.closure ({LinkGroup.u, LinkGroup.v} : Set LinkGroup))
    {r : RatFunc L} (hr : φ r = tr (ρ g) ^ 2) :
    ∃ c : L, r = RatFunc.C c := by
  have hw : ρ LinkGroup.lJ = w (ρ LinkGroup.u) (ρ LinkGroup.v) := by
    rw [LinkGroup.lJ_eq_doubleTwist_w]
    simp only [w, map_mul, map_inv, map_pow]
  have hrel : w (ρ LinkGroup.u) (ρ LinkGroup.v) ^ n * ρ LinkGroup.u *
      (w (ρ LinkGroup.u) (ρ LinkGroup.v) ^ n)⁻¹ = ρ LinkGroup.v := by
    rw [← hw, ← hfill, ← map_inv, ← map_mul, ← map_mul, LinkGroup.conj_mJ_u]
  have hmem : ρ g ∈ Subgroup.closure ({ρ LinkGroup.u, ρ LinkGroup.v} : Set (SL₂ E)) := by
    have hle : Subgroup.closure ({LinkGroup.u, LinkGroup.v} : Set LinkGroup) ≤
        (Subgroup.closure ({ρ LinkGroup.u, ρ LinkGroup.v} : Set (SL₂ E))).comap ρ := by
      rw [Subgroup.closure_le]
      rintro x (rfl | rfl) <;> exact Subgroup.subset_closure (by simp)
    exact hle hg
  exact square_trace_constant_on_filled_closure hn (ρ LinkGroup.u) (ρ LinkGroup.v)
    hrel hu hirr c₂ p m hc₂ hp hm hmem hr

/-- **Direct Bridge between `PeripheralTrace` and `FreePairTrace`:** on a regular free pair
`(a, b)` with commuting longitude `l` (`tr (a * b) ^ 2 ≠ 4`), if the four squared traces of
`a, b, a * b, l` are constant over `L`, then any rational squared trace `r : RatFunc L` of the
external commutator `[a, l]` is also constant! -/
theorem external_commutator_square_trace_constant (a b l : SL₂ E)
    (hc : Commute l (a * b)) (hreg : tr (a * b) ^ 2 ≠ 4)
    (ha : tr a ^ 2 ∈ ((algebraMap (RatFunc L) E).comp RatFunc.C).range)
    (hb : tr b ^ 2 ∈ ((algebraMap (RatFunc L) E).comp RatFunc.C).range)
    (hab : tr (a * b) ^ 2 ∈ ((algebraMap (RatFunc L) E).comp RatFunc.C).range)
    (hl : tr l ^ 2 ∈ ((algebraMap (RatFunc L) E).comp RatFunc.C).range)
    {r : RatFunc L} (hr : φ r = tr (a * l * a⁻¹ * l⁻¹) ^ 2) :
    ∃ c : L, r = RatFunc.C c := by
  let : Algebra L E := ((algebraMap (RatFunc L) E).comp RatFunc.C).toAlgebra
  let f : RatFunc L →ₐ[L] E := { algebraMap (RatFunc L) E with commutes' := fun _ ↦ rfl }
  let Kalg := algebraicClosure L E
  have mem_of_sq {x : E} (hx : x ^ 2 ∈ ((algebraMap (RatFunc L) E).comp RatFunc.C).range) :
      x ∈ Kalg := by
    obtain ⟨c, hc'⟩ := hx
    apply mem_algebraicClosure_iff'.2 (IsIntegral.of_pow (n := 2) (by decide) ?_)
    rw [← hc']
    exact isIntegral_algebraMap
  have hma : tr a ∈ Kalg := mem_of_sq ha
  have hmb : tr b ∈ Kalg := mem_of_sq hb
  have hmab : tr (a * b) ∈ Kalg := mem_of_sq hab
  have hml : tr l ∈ Kalg := mem_of_sq hl
  have he := external_trace_div_field a b l hc hreg
  have hcomm : tr (a * l * a⁻¹ * l⁻¹) ∈ Kalg := by
    have hformula : tr (a * l * a⁻¹ * l⁻¹) =
        2 + ((tr l ^ 2 - 4) / (tr (a * b) ^ 2 - 4)) *
          (tr a ^ 2 + tr b ^ 2 + tr (a * b) ^ 2 - tr (a * b) * tr a * tr b - 4) := by
      linear_combination he
    rw [hformula]
    have h2 : (2 : E) ∈ Kalg := Kalg.natCast_mem 2
    have h4 : (4 : E) ∈ Kalg := Kalg.natCast_mem 4
    have hsq {y : E} (hy : y ∈ Kalg) : y ^ 2 ∈ Kalg := by
      rw [pow_two]; exact Kalg.mul_mem hy hy
    have hnum : tr l ^ 2 - 4 ∈ Kalg := Kalg.sub_mem (hsq hml) h4
    have hden : tr (a * b) ^ 2 - 4 ∈ Kalg := Kalg.sub_mem (hsq hmab) h4
    have hq : tr a ^ 2 + tr b ^ 2 + tr (a * b) ^ 2 - tr (a * b) * tr a * tr b - 4 ∈ Kalg :=
      Kalg.sub_mem
        (Kalg.sub_mem
          (Kalg.add_mem (Kalg.add_mem (hsq hma) (hsq hmb)) (hsq hmab))
          (Kalg.mul_mem (Kalg.mul_mem hmab hma) hmb))
        h4
    exact Kalg.add_mem h2 (Kalg.mul_mem (Kalg.div_mem hnum hden) hq)
  have hs : f r ∈ Kalg := by
    change φ r ∈ Kalg
    rw [hr, pow_two]
    exact Kalg.mul_mem hcomm hcomm
  by_contra hn
  exact RatFunc.transcendental_of_ne_C r hn
    (mem_algebraicClosure_iff.mp ((map_mem_algebraicClosure_iff f).mp hs))

end FreePairConstancyCrossLeaf

section SatelliteBarPeripheralAndConstancy

/-- In the concrete amalgamated group `SatelliteBarGroup p`, the preferred longitude commutes
with the product of the two self circles `a * b` (since `a * b = μ` and `Commute λ μ`). -/
theorem commute_satelliteBarLongitude_selfMul (p : ℕ) :
    Commute (satelliteBarLongitude p) (satelliteSelfA p * satelliteSelfB p) := by
  rw [satelliteSelf_mul_eq_meridian p]
  exact (commute_satelliteLongitude_meridian p).map (satelliteKnotIncl p)

/-- **Direct Bridge between `PeripheralTrace` and `SatelliteBarGroups`:**
over ANY commutative ring `R` and ANY representation `ρ : SatelliteBarGroup p →* SL₂(R)`, the
external circle `satelliteExternal p = [a, λ]` satisfies the cleared peripheral trace identity
with meridian `μ = a * b`. -/
theorem satelliteBar_external_trace_cleared {R : Type*} [CommRing R] (p : ℕ)
    (ρ : SatelliteBarGroup p →* SL₂ R) :
    let a := ρ (satelliteSelfA p)
    let b := ρ (satelliteSelfB p)
    let l := ρ (satelliteBarLongitude p)
    let μ := ρ (satelliteKnotIncl p (satelliteMeridian p))
    (tr μ ^ 2 - 4) ^ 2 * (tr (ρ (satelliteExternal p)) - 2) =
      (tr μ ^ 2 - 4) * (tr l ^ 2 - 4) *
        (tr a ^ 2 + tr b ^ 2 + tr μ ^ 2 - tr μ * tr a * tr b - 4) := by
  dsimp only
  have hmul : ρ (satelliteSelfA p) * ρ (satelliteSelfB p) =
      ρ (satelliteKnotIncl p (satelliteMeridian p)) := by
    rw [← map_mul, satelliteSelf_mul_eq_meridian p]
  have hext : ρ (satelliteExternal p) =
      ρ (satelliteSelfA p) * ρ (satelliteBarLongitude p) *
        (ρ (satelliteSelfA p))⁻¹ * (ρ (satelliteBarLongitude p))⁻¹ := by
    simp only [satelliteExternal, map_mul, map_inv]
  have hc :
      Commute (ρ (satelliteBarLongitude p)) (ρ (satelliteSelfA p) * ρ (satelliteSelfB p)) := by
    rw [← map_mul]
    exact (commute_satelliteBarLongitude_selfMul p).map ρ
  rw [hext, ← hmul]
  exact external_trace_cleared (ρ (satelliteSelfA p)) (ρ (satelliteSelfB p))
    (ρ (satelliteBarLongitude p)) hc

/-- **Regular Satellite-Bar External Trace Formula (bridging `PeripheralTrace` +
`SatelliteBarGroups`):** when `IsUnit (tr (ρ (satelliteKnotIncl p (satelliteMeridian p))) ^ 2 - 4)`,
the extra discriminant factor cancels cleanly. -/
theorem satelliteBar_external_trace_of_isUnit {R : Type*} [CommRing R] (p : ℕ)
    (ρ : SatelliteBarGroup p →* SL₂ R)
    (hreg : IsUnit (tr (ρ (satelliteKnotIncl p (satelliteMeridian p))) ^ 2 - 4)) :
    let a := ρ (satelliteSelfA p)
    let b := ρ (satelliteSelfB p)
    let l := ρ (satelliteBarLongitude p)
    let μ := ρ (satelliteKnotIncl p (satelliteMeridian p))
    (tr μ ^ 2 - 4) * (tr (ρ (satelliteExternal p)) - 2) =
      (tr l ^ 2 - 4) * (tr a ^ 2 + tr b ^ 2 + tr μ ^ 2 - tr μ * tr a * tr b - 4) := by
  dsimp only
  apply hreg.mul_left_cancel
  simpa only [pow_two, mul_assoc] using satelliteBar_external_trace_cleared p ρ

/-- Explicit field-division form of the external-circle trace defect on `SatelliteBarGroup p`. -/
theorem satelliteBar_external_trace_field {K : Type*} [Field K] (p : ℕ)
    (ρ : SatelliteBarGroup p →* SL₂ K)
    (hreg : tr (ρ (satelliteKnotIncl p (satelliteMeridian p))) ^ 2 ≠ 4) :
    let a := ρ (satelliteSelfA p)
    let b := ρ (satelliteSelfB p)
    let l := ρ (satelliteBarLongitude p)
    let μ := ρ (satelliteKnotIncl p (satelliteMeridian p))
    tr (ρ (satelliteExternal p)) - 2 =
      ((tr l ^ 2 - 4) / (tr μ ^ 2 - 4)) *
        (tr a ^ 2 + tr b ^ 2 + tr μ ^ 2 - tr μ * tr a * tr b - 4) := by
  dsimp only
  have hu : IsUnit (tr (ρ (satelliteKnotIncl p (satelliteMeridian p))) ^ 2 - 4) :=
    isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hreg)
  have he := satelliteBar_external_trace_of_isUnit p ρ hu
  have hne : tr (ρ (satelliteKnotIncl p (satelliteMeridian p))) ^ 2 - 4 ≠ 0 :=
    sub_ne_zero.mpr hreg
  field_simp [hne]
  linear_combination he

/-- If the preferred longitude in `SatelliteBarGroup p` maps to a parabolic element
(`tr l ^ 2 = 4`) while the meridian is regular, the external circle has trace `2`. -/
theorem satelliteBar_external_trace_eq_two_of_parabolic_longitude {R : Type*} [CommRing R]
    (p : ℕ) (ρ : SatelliteBarGroup p →* SL₂ R)
    (hreg : IsUnit (tr (ρ (satelliteKnotIncl p (satelliteMeridian p))) ^ 2 - 4))
    (hpar : tr (ρ (satelliteBarLongitude p)) ^ 2 = 4) :
    tr (ρ (satelliteExternal p)) = 2 := by
  have he := satelliteBar_external_trace_of_isUnit p ρ hreg
  dsimp only at he
  rw [hpar, sub_self, zero_mul] at he
  have hz : tr (ρ (satelliteExternal p)) - 2 = 0 := by
    apply hreg.mul_left_cancel
    simpa only [mul_zero] using he
  exact sub_eq_zero.mp hz

/-- **Free-Pair Subalgebra Trace Control on `SatelliteBarGroup p` (bridging `FreePairTrace` +
`SatelliteBarGroups`):** if the traces of `a`, `b`, and the amalgamated meridian `μ = a * b`
lie in a subalgebra `S`, then every word in the free-pair constituent `satelliteFreeIncl p` has
trace in `S`. -/
theorem satelliteBar_freePair_trace_mem {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (p : ℕ) (ρ : SatelliteBarGroup p →* SL₂ A) (S : Subalgebra R A)
    (ha : tr (ρ (satelliteSelfA p)) ∈ S) (hb : tr (ρ (satelliteSelfB p)) ∈ S)
    (hμ : tr (ρ (satelliteKnotIncl p (satelliteMeridian p))) ∈ S) (w : FreeGroup (Fin 2)) :
    tr (ρ (satelliteFreeIncl p w)) ∈ S := by
  have hab : tr (ρ (satelliteSelfA p * satelliteSelfB p)) ∈ S := by
    rwa [satelliteSelf_mul_eq_meridian p]
  have h0 : tr ((ρ.comp (satelliteFreeIncl p)) (FreeGroup.of 0)) ∈ S := ha
  have h1 : tr ((ρ.comp (satelliteFreeIncl p)) (FreeGroup.of 1)) ∈ S := hb
  have h01 : tr ((ρ.comp (satelliteFreeIncl p)) (FreeGroup.of 0 * FreeGroup.of 1)) ∈ S := by
    change tr (ρ (satelliteFreeIncl p (FreeGroup.of 0 * FreeGroup.of 1))) ∈ S
    rw [map_mul]
    exact hab
  exact trace_mem_freeGroup_of_generators (ρ.comp (satelliteFreeIncl p)) S h0 h1 h01 w

/-- **Reducible Obstruction on `SatelliteBarGroup p` (bridging `ReducibleMetabelian` +
`PeripheralTrace` + `SatelliteBarGroups`):** over a field `K`, if the two self circles of
`SatelliteBarGroup p` map to a reducible pair and the meridian is regular, then the external
circle has trace `2`. -/
theorem satelliteBar_external_trace_eq_two_of_reducible {K : Type*} [Field K] (p : ℕ)
    (ρ : SatelliteBarGroup p →* SL₂ K)
    (hreg : tr (ρ (satelliteKnotIncl p (satelliteMeridian p))) ^ 2 ≠ 4)
    (hred : IsReduciblePair (ρ (satelliteSelfA p) : Matrix (Fin 2) (Fin 2) K)
      (ρ (satelliteSelfB p) : Matrix (Fin 2) (Fin 2) K)) :
    tr (ρ (satelliteExternal p)) = 2 := by
  have hmul : ρ (satelliteSelfA p) * ρ (satelliteSelfB p) =
      ρ (satelliteKnotIncl p (satelliteMeridian p)) := by
    rw [← map_mul, satelliteSelf_mul_eq_meridian p]
  have hext : ρ (satelliteExternal p) =
      ρ (satelliteSelfA p) * ρ (satelliteBarLongitude p) *
        (ρ (satelliteSelfA p))⁻¹ * (ρ (satelliteBarLongitude p))⁻¹ := by
    simp only [satelliteExternal, map_mul, map_inv]
  have hc :
      Commute (ρ (satelliteBarLongitude p)) (ρ (satelliteSelfA p) * ρ (satelliteSelfB p)) := by
    rw [← map_mul]
    exact (commute_satelliteBarLongitude_selfMul p).map ρ
  rw [hext]
  exact external_trace_eq_two_of_reducible_freePair hc (by rwa [hmul]) hred

variable {L E : Type} [Field L] [Field E] [Algebra (RatFunc L) E]
variable (p₁ p₂ : ℕ) (hp₁ : Odd p₁) (hp₂ : Odd p₂)

local notation "B" => satelliteBarGroups p₁ p₂ hp₁ hp₂

/-- Under `PolygonMatched` on the concrete `satelliteBarGroups`, constancy of the self-circle
squared traces on the three bars forces all four polygon values `t 0, t 1, t 2, t 3` and all
three external-circle squared traces to lie in the constant range `range (φ ∘ C)`. -/
theorem satellite_polygon_values_constant (ρ : ∀ i, (B).H i →* SL₂ E) (t : Fin 4 → E)
    (hm : PolygonMatched B (fun i u ↦ tr (ρ i u) ^ 2) t)
    (htr : ∀ i, ∀ u ∈ ({(B).selfA i, (B).selfB i, (B).selfA i * (B).selfB i} : Set ((B).H i)),
      tr (ρ i u) ^ 2 ∈ ((algebraMap (RatFunc L) E).comp RatFunc.C).range) :
    (∀ k : Fin 4, t k ∈ ((algebraMap (RatFunc L) E).comp RatFunc.C).range) ∧
    (∀ i : Fin 3,
      tr (ρ i ((B).ext i)) ^ 2 ∈ ((algebraMap (RatFunc L) E).comp RatFunc.C).range) := by
  have ht0 : t 0 ∈ ((algebraMap (RatFunc L) E).comp RatFunc.C).range := by
    rw [← hm.p0.1]; exact htr 0 _ (by simp)
  have ht1 : t 1 ∈ ((algebraMap (RatFunc L) E).comp RatFunc.C).range := by
    rw [← hm.p1.1]; exact htr 0 _ (by simp)
  have ht2 : t 2 ∈ ((algebraMap (RatFunc L) E).comp RatFunc.C).range := by
    rw [← hm.p2.1]; exact htr 1 _ (by simp)
  have ht3 : t 3 ∈ ((algebraMap (RatFunc L) E).comp RatFunc.C).range := by
    rw [← hm.p3.1]; exact htr 1 _ (by simp)
  refine ⟨fun k => by fin_cases k <;> assumption, fun i => ?_⟩
  fin_cases i
  · change tr (ρ 0 ((B).ext 0)) ^ 2 ∈ _
    rw [hm.p0.2.2]; exact ht0
  · change tr (ρ 1 ((B).ext 1)) ^ 2 ∈ _
    rw [hm.p1.2]; exact ht1
  · change tr (ρ 2 ((B).ext 2)) ^ 2 ∈ _
    rw [hm.p3.2]; exact ht3

/-- Under `satellite_external_family_constant`, every external word on every bar has squared
trace in the constant subfield `((algebraMap (RatFunc L) E).comp RatFunc.C).range`. -/
theorem satellite_external_sq_trace_mem_const_range (ρ : ∀ i, (B).H i →* SL₂ E)
    (r : ∀ i, ExternalWord B i → RatFunc L) (t : Fin 4 → E)
    (hr : ∀ i w, algebraMap (RatFunc L) E (r i w) = tr (ρ i w.eval) ^ 2)
    (hm : PolygonMatched B (fun i u ↦ tr (ρ i u) ^ 2) t)
    (htr : ∀ i, ∀ u ∈ ({(B).selfA i, (B).selfB i, (B).selfA i * (B).selfB i} : Set ((B).H i)),
      tr (ρ i u) ^ 2 ∈ ((algebraMap (RatFunc L) E).comp RatFunc.C).range)
    (hpieces : ∀ (i j : Fin 2) (u : (B).piece i.castSucc j.succ),
      ∃ c : L, r i.castSucc (.piece j.succ u) = RatFunc.C c) :
    ∀ (i : Fin 3) (w : ExternalWord B i),
      tr (ρ i w.eval) ^ 2 ∈ ((algebraMap (RatFunc L) E).comp RatFunc.C).range := by
  intro i w
  obtain ⟨c, hc⟩ := satellite_external_family_constant p₁ p₂ hp₁ hp₂ ρ r t hr hm htr hpieces i w
  refine ⟨c, ?_⟩
  change algebraMap (RatFunc L) E (RatFunc.C c) = tr (ρ i w.eval) ^ 2
  rw [← hc]
  exact hr i w

/-- On `satelliteBarGroups`, constancy of the self-circle triples together with `PolygonMatched`
immediately forces constancy of all free-pair words, all bar-45 words, AND all three external
circles (without needing the companion or link pieces). -/
theorem satellite_free_pair_bar45_and_circles_constant (ρ : ∀ i, (B).H i →* SL₂ E)
    (r : ∀ i, ExternalWord B i → RatFunc L) (t : Fin 4 → E)
    (hr : ∀ i w, algebraMap (RatFunc L) E (r i w) = tr (ρ i w.eval) ^ 2)
    (hm : PolygonMatched B (fun i u ↦ tr (ρ i u) ^ 2) t)
    (htr : ∀ i, ∀ u ∈ ({(B).selfA i, (B).selfB i, (B).selfA i * (B).selfB i} : Set ((B).H i)),
      tr (ρ i u) ^ 2 ∈ ((algebraMap (RatFunc L) E).comp RatFunc.C).range) :
    (∀ (i : Fin 2) (w : (B).piece i.castSucc 0), ∃ c : L, r i.castSucc (.piece 0 w) = RatFunc.C c) ∧
    (∀ w : ExternalWord B 2, ∃ c : L, r 2 w = RatFunc.C c) ∧
    (∀ i : Fin 3, ∃ c : L, r i .circle = RatFunc.C c) := by
  refine ⟨fun i w =>
      satellite_free_pair_square_trace_constant p₁ p₂ hp₁ hp₂ i (ρ i.castSucc) (htr _) w
        (hr _ (.piece 0 w)),
    fun w => satellite_bar45_external_square_trace_constant p₁ p₂ hp₁ hp₂ (ρ 2) (htr 2) w (hr 2 w),
    fun i => ?_⟩
  have hpoly := (satellite_polygon_values_constant p₁ p₂ hp₁ hp₂ ρ t hm htr).2 i
  obtain ⟨c, hc⟩ := hpoly
  refine ⟨c, (algebraMap (RatFunc L) E).injective ?_⟩
  rw [hr i .circle]
  exact hc.symm

/-- **Intertwiner Invariance of `satellite_external_family_constant` (bridging
`PeripheralTrace` intertwiners + `FreePairConstancy`):** if `σ` is barwise `GL₂(E)`-intertwined
with `ρ`, then `σ` shares the same `PolygonMatched` relation, the same rational squared traces,
and full constancy of all external words across all three bars. -/
theorem satellite_external_family_constant_of_intertwined
    (ρ σ : ∀ i, (B).H i →* SL₂ E) (hint : ∀ i, AreIntertwined (ρ i) (σ i))
    (r : ∀ i, ExternalWord B i → RatFunc L) (t : Fin 4 → E)
    (hr : ∀ i w, algebraMap (RatFunc L) E (r i w) = tr (ρ i w.eval) ^ 2)
    (hm : PolygonMatched B (fun i u ↦ tr (ρ i u) ^ 2) t)
    (htr : ∀ i, ∀ u ∈ ({(B).selfA i, (B).selfB i, (B).selfA i * (B).selfB i} : Set ((B).H i)),
      tr (ρ i u) ^ 2 ∈ ((algebraMap (RatFunc L) E).comp RatFunc.C).range)
    (hpieces : ∀ (i j : Fin 2) (u : (B).piece i.castSucc j.succ),
      ∃ c : L, r i.castSucc (.piece j.succ u) = RatFunc.C c) :
    PolygonMatched B (fun i u ↦ tr (σ i u) ^ 2) t ∧
    (∀ i w, algebraMap (RatFunc L) E (r i w) = tr (σ i w.eval) ^ 2) ∧
    (∀ i w, ∃ c : L, r i w = RatFunc.C c) := by
  have htr_eq : ∀ i u, tr (σ i u) = tr (ρ i u) :=
    fun i u => (tr_eq_of_areIntertwined (hint i) u).symm
  have hmσ : PolygonMatched B (fun i u ↦ tr (σ i u) ^ 2) t := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [htr_eq]; exact hm.p0
    · simp only [htr_eq]; exact hm.p1
    · simp only [htr_eq]; exact hm.p2
    · simp only [htr_eq]; exact hm.p3
  have hrσ : ∀ i w, algebraMap (RatFunc L) E (r i w) = tr (σ i w.eval) ^ 2 := by
    intro i w; rw [htr_eq]; exact hr i w
  exact ⟨hmσ, hrσ,
    satellite_external_family_constant p₁ p₂ hp₁ hp₂ ρ r t hr hm htr hpieces⟩

/-- **Pillar 5 Package (`FreePairSatelliteConstancyPackage`):** unifies
`Paper.Characters.FreePairTrace` and `Paper.Characters.FreePairConstancy` with
`Paper.Characters.FilledKnotFamily`, `Lib.Algebra.PeripheralTrace`, and
`Lib.Algebra.ReducibleMetabelian` for the concrete satellite bars `satelliteBarGroups p₁ p₂`. -/
structure FreePairSatelliteConstancyPackage (L E : Type) [Field L] [IsAlgClosed L] [CharZero L]
    [Field E] [CharZero E] [Algebra (RatFunc L) E]
    (p₁ p₂ : ℕ) (hp₁ : Odd p₁) (hp₂ : Odd p₂) : Prop where
  /-- Free-pair rational squared-trace constancy on any generated subgroup (direct & inverse). -/
  closure_pair_constant :
    ∀ {G : Type} [Group G] (ρ : G →* SL₂ E) {a b w : G},
      (∀ u ∈ ({a, b, a * b} : Set G),
        tr (ρ u) ^ 2 ∈ ((algebraMap (RatFunc L) E).comp RatFunc.C).range) →
      w ∈ Subgroup.closure ({a, b} : Set G) →
      ∀ {r : RatFunc L}, algebraMap (RatFunc L) E r = tr (ρ w) ^ 2 →
      ∃ c : L, r = RatFunc.C c
  /-- Filled-knot closure constancy: every word in `closure {u, v}` of an irreducible filled
  double-twist pair (`5 ≤ |n|`) has constant rational squared trace. -/
  filled_closure_constant :
    ∀ {n : ℤ}, 5 ≤ n.natAbs → ∀ (u v : SL₂ E),
      w u v ^ n * u * (w u v ^ n)⁻¹ = v → tr u ≠ 0 → tr (u * v * u⁻¹ * v⁻¹) ≠ 2 →
      ∀ c₂ p m : RatFunc L,
        algebraMap (RatFunc L) E c₂ = tr u ^ 2 →
        algebraMap (RatFunc L) E p = tr (u * v⁻¹) ^ 2 →
        algebraMap (RatFunc L) E m = tr (u * v) ^ 2 →
      ∀ {g : SL₂ E}, g ∈ Subgroup.closure ({u, v} : Set (SL₂ E)) →
      ∀ {r : RatFunc L}, algebraMap (RatFunc L) E r = tr g ^ 2 →
      ∃ c : L, r = RatFunc.C c
  /-- Concrete satellite-bar cleared peripheral external-circle identity for `p₁` and `p₂`. -/
  satellite_bar_external_cleared :
    ∀ p : ℕ, ∀ ρ : SatelliteBarGroup p →* SL₂ E,
      (tr (ρ (satelliteKnotIncl p (satelliteMeridian p))) ^ 2 - 4) ^ 2 *
          (tr (ρ (satelliteExternal p)) - 2) =
        (tr (ρ (satelliteKnotIncl p (satelliteMeridian p))) ^ 2 - 4) *
          (tr (ρ (satelliteBarLongitude p)) ^ 2 - 4) *
          (tr (ρ (satelliteSelfA p)) ^ 2 + tr (ρ (satelliteSelfB p)) ^ 2 +
            tr (ρ (satelliteKnotIncl p (satelliteMeridian p))) ^ 2 -
            tr (ρ (satelliteKnotIncl p (satelliteMeridian p))) *
              tr (ρ (satelliteSelfA p)) * tr (ρ (satelliteSelfB p)) - 4)
  /-- Full concrete satellite external-character constancy across all three bars. -/
  satellite_external_constant :
    ∀ (ρ : ∀ i, (satelliteBarGroups p₁ p₂ hp₁ hp₂).H i →* SL₂ E)
      (r : ∀ i, ExternalWord (satelliteBarGroups p₁ p₂ hp₁ hp₂) i → RatFunc L)
      (t : Fin 4 → E),
      (∀ i w, algebraMap (RatFunc L) E (r i w) = tr (ρ i w.eval) ^ 2) →
      PolygonMatched (satelliteBarGroups p₁ p₂ hp₁ hp₂) (fun i u ↦ tr (ρ i u) ^ 2) t →
      (∀ i, ∀ u ∈ ({(satelliteBarGroups p₁ p₂ hp₁ hp₂).selfA i,
          (satelliteBarGroups p₁ p₂ hp₁ hp₂).selfB i,
          (satelliteBarGroups p₁ p₂ hp₁ hp₂).selfA i *
            (satelliteBarGroups p₁ p₂ hp₁ hp₂).selfB i} :
          Set ((satelliteBarGroups p₁ p₂ hp₁ hp₂).H i)),
        tr (ρ i u) ^ 2 ∈ ((algebraMap (RatFunc L) E).comp RatFunc.C).range) →
      (∀ (i j : Fin 2) (u : (satelliteBarGroups p₁ p₂ hp₁ hp₂).piece i.castSucc j.succ),
        ∃ c : L, r i.castSucc (.piece j.succ u) = RatFunc.C c) →
      ∀ i w, ∃ c : L, r i w = RatFunc.C c

/-- Canonical construction of `FreePairSatelliteConstancyPackage`. -/
theorem freePairSatelliteConstancyPackage (L E : Type) [Field L] [IsAlgClosed L] [CharZero L]
    [Field E] [CharZero E] [Algebra (RatFunc L) E]
    (p₁ p₂ : ℕ) (hp₁ : Odd p₁) (hp₂ : Odd p₂) :
    FreePairSatelliteConstancyPackage L E p₁ p₂ hp₁ hp₂ where
  closure_pair_constant := fun {_} _ ρ {_} {_} {_} htr hw {_} hr =>
    square_trace_constant_of_mem_closure_pair ρ htr hw hr
  filled_closure_constant := fun {_} hn u v hrel hu hirr c₂ p m hc₂ hp hm {_} hg {_} hr =>
    square_trace_constant_on_filled_closure hn u v hrel hu hirr c₂ p m hc₂ hp hm hg hr
  satellite_bar_external_cleared := satelliteBar_external_trace_cleared
  satellite_external_constant := fun ρ r t hr hm htr hpieces =>
    satellite_external_family_constant p₁ p₂ hp₁ hp₂ ρ r t hr hm htr hpieces

end SatelliteBarPeripheralAndConstancy

end FreePairSatelliteConstancySection

/-! ### 6. Master Grand-Unification Assembly (All 9 Leaves) -/

section MasterGrandUnificationSection

open ExoticS4 ExoticS4.Fricke ExoticS4.PeripheralTrace ExoticS4.Characters ExoticS4.Characters.SL2
open ExoticS4.Characters.DoubleTwist ExoticS4.KnotBar.Satellite

/-- **Master Grand-Unification Assembly (`FrickeTraceCharactersMeridianMaster`):**
unites all five mathematical pillars and all nine leaf modules
(`Lib.Algebra.Fricke`, `Lib.Algebra.IntegralMeridian`, `Lib.Algebra.PeripheralTrace`,
`Lib.Algebra.ReducibleMetabelian`, `Lib.Algebra.Trace`, `Paper.Characters.FilledKnotFamily`,
`Paper.Characters.FreePairConstancy`, `Paper.Characters.FreePairTrace`, and
`Paper.Characters.SelectedLinkBranch`) into one cohesive interface. -/
structure FrickeTraceCharactersMeridianMaster (L E : Type) [Field L] [IsAlgClosed L] [CharZero L]
    [Field E] [IsAlgClosed E] [CharZero E] [Algebra (RatFunc L) E]
    (V : ValuationSubring E) (p₁ p₂ : ℕ) (hp₁ : Odd p₁) (hp₂ : Odd p₂) : Prop where
  /-- Pillar 1: `SL₂` traces, Fricke discriminants, `sqTrace`, Chebyshev & match monodromy. -/
  pillar1_algebra : FrickeTraceAlgebraPackage E
  /-- Pillar 2: peripheral trace matching, centralizers & dual-fiber integral intertwiners. -/
  pillar2_peripheral : PeripheralIntegralMeridianPackage E V
  /-- Pillar 3: reducible representations, metabelianity & commutator/word trace obstructions. -/
  pillar3_reducible : ReducibleMetabelianTracePackage E
  /-- Pillar 4: filled double-twist rational constancy & selected residue link branches. -/
  pillar4_filledBranch : FilledKnotSelectedBranchPackage L E
  /-- Pillar 5: free-pair trace subalgebras & concrete satellite external character constancy. -/
  pillar5_satelliteConstancy : FreePairSatelliteConstancyPackage L E p₁ p₂ hp₁ hp₂

/-- Canonical unconditional constructor for `FrickeTraceCharactersMeridianMaster`. -/
theorem frickeTraceCharactersMeridianMaster (L E : Type) [Field L] [IsAlgClosed L] [CharZero L]
    [Field E] [IsAlgClosed E] [CharZero E] [Algebra (RatFunc L) E]
    (V : ValuationSubring E) (p₁ p₂ : ℕ) (hp₁ : Odd p₁) (hp₂ : Odd p₂) :
    FrickeTraceCharactersMeridianMaster L E V p₁ p₂ hp₁ hp₂ where
  pillar1_algebra := frickeTraceAlgebraPackage E
  pillar2_peripheral := peripheralIntegralMeridianPackage E V
  pillar3_reducible := reducibleMetabelianTracePackage E
  pillar4_filledBranch := filledKnotSelectedBranchPackage L E
  pillar5_satelliteConstancy := freePairSatelliteConstancyPackage L E p₁ p₂ hp₁ hp₂

/-- **Cross-Leaf Synthesis I (`Lib.Algebra` — All 5 Algebra Leaves):**
simultaneously combines `Fricke`, `Trace`, `PeripheralTrace`, `IntegralMeridian`, and
`ReducibleMetabelian` for a regular valuation-ring peripheral pair and an ambient `SL₂(E)`
free-pair + longitude triple. -/
theorem master_algebra_peripheral_reducible_synthesis
    {L E : Type} [Field L] [IsAlgClosed L] [CharZero L]
    [Field E] [IsAlgClosed E] [CharZero E] [Algebra (RatFunc L) E]
    {V : ValuationSubring E} {p₁ p₂ : ℕ} {hp₁ : Odd p₁} {hp₂ : Odd p₂}
    (M : FrickeTraceCharactersMeridianMaster L E V p₁ p₂ hp₁ hp₂)
    {Γ : Type} [CommGroup Γ] (ρ σ : Γ →* SL₂ V) (m : Γ)
    (htr : ∀ g, tr (ρ g) = tr (σ g)) (hres : (residue V (tr (ρ m))) ^ 2 ≠ 4)
    (a b l : SL₂ E) (hc : Commute l (a * b)) (hreg : tr (a * b) ^ 2 ≠ 4) :
    -- (1) Dual-fiber integral peripheral intertwiner over V, E, and ResidueField V
    (AreIntertwined ρ σ ∧
      AreIntertwined ((SpecialLinearGroup.map V.subtype).comp ρ)
        ((SpecialLinearGroup.map V.subtype).comp σ) ∧
      AreIntertwined ((SpecialLinearGroup.map (residue V)).comp ρ)
        ((SpecialLinearGroup.map (residue V)).comp σ)) ∧
    -- (2) Scale-invariant sqTrace & Fricke discriminant factorization on (a, b)
    (sqTrace (a : Matrix (Fin 2) (Fin 2) E) = tr a ^ 2 ∧
      ((tr a ^ 2 + tr b ^ 2 + tr (a * b) ^ 2 - 4) ^ 2 -
          tr a ^ 2 * tr b ^ 2 * tr (a * b) ^ 2) =
        (tr (a * b * a⁻¹ * b⁻¹) - 2) *
          (tr a ^ 2 + tr b ^ 2 + tr (a * b) ^ 2 - 4 + tr a * tr b * tr (a * b))) ∧
    -- (3) External trace defect formula & reducible-pair vanishing obstruction
    (tr (a * l * a⁻¹ * l⁻¹) - 2 =
        ((tr l ^ 2 - 4) / (tr (a * b) ^ 2 - 4)) *
          (tr a ^ 2 + tr b ^ 2 + tr (a * b) ^ 2 - tr (a * b) * tr a * tr b - 4) ∧
      (IsReduciblePair (a : Matrix (Fin 2) (Fin 2) E) (b : Matrix (Fin 2) (Fin 2) E) →
        tr (a * l * a⁻¹ * l⁻¹) = 2)) :=
  ⟨M.pillar2_peripheral.valuation_dual_fiber ρ σ m htr hres,
    ⟨(sqTrace_of_det_eq_one a.det_coe).1, M.pillar1_algebra.fricke_factorization a b⟩,
    ⟨M.pillar2_peripheral.external_field a b l hc hreg,
      fun hred => M.pillar3_reducible.reducible_external hc hreg hred⟩⟩

/-- **Cross-Leaf Synthesis II (`Paper.Characters` + `Lib.Algebra` Filled & Selected Branches):**
unites `FilledKnotFamily`, `SelectedLinkBranch`, `FreePairTrace`, `ReducibleMetabelian`,
`PeripheralTrace`, `Trace`, and `Fricke` by pairing rational constancy on the entire two-generator
subgroup of a filled double-twist pair with selected residue branch lifting and irreducibility. -/
theorem master_filled_knot_selected_branch_synthesis
    {L E : Type} [Field L] [IsAlgClosed L] [CharZero L]
    [Field E] [IsAlgClosed E] [CharZero E] [Algebra (RatFunc L) E]
    {V : ValuationSubring E} {p₁ p₂ : ℕ} {hp₁ : Odd p₁} {hp₂ : Odd p₂}
    (M : FrickeTraceCharactersMeridianMaster L E V p₁ p₂ hp₁ hp₂)
    {n : ℤ} (hn : 5 ≤ n.natAbs) (u v : SL₂ E)
    (hrel : w u v ^ n * u * (w u v ^ n)⁻¹ = v)
    (hu : tr u ≠ 0) (hirr : tr (u * v * u⁻¹ * v⁻¹) ≠ 2)
    (c₂ p m : RatFunc L) (hc₂ : algebraMap (RatFunc L) E c₂ = tr u ^ 2)
    (hp : algebraMap (RatFunc L) E p = tr (u * v⁻¹) ^ 2)
    (hm : algebraMap (RatFunc L) E m = tr (u * v) ^ 2)
    (s : V) {t₀ c₀ : ResidueField V}
    (hlc : LinkCoordinates n (residue V s) t₀ c₀)
    (hs : residue V s ≠ 2) (ht : t₀ ≠ 0) (ht₂ : t₀ ≠ 2) (hc₀ : c₀ ^ 2 ≠ 4) :
    -- (1) Filled pair is irreducible and has constant rational traces on all of closure {u, v}
    (¬ IsReduciblePair (u : Matrix (Fin 2) (Fin 2) E) (v : Matrix (Fin 2) (Fin 2) E) ∧
      (∀ g ∈ Subgroup.closure ({u, v} : Set (SL₂ E)), ∀ r : RatFunc L,
        algebraMap (RatFunc L) E r = tr g ^ 2 → ∃ c : L, r = RatFunc.C c)) ∧
    -- (2) Selected residue branch lifts to an irreducible representation with regular meridian
    (∃ (t c : V) (u' v' : SL₂ E),
      residue V t = t₀ ∧ residue V c = c₀ ∧
      tr u' = (c : E) ∧ tr v' = (c : E) ∧
      tr (u' * v'⁻¹) = (t : E) ∧ tr (w u' v') = (s : E) ∧
      w u' v' ^ n * u' * (w u' v' ^ n)⁻¹ = v' ∧
      ¬ IsReduciblePair (u' : Matrix (Fin 2) (Fin 2) E) (v' : Matrix (Fin 2) (Fin 2) E) ∧
      IsUnit (c ^ 2 - 4)) := by
  obtain ⟨_, _, _, _, _, _, hirr'⟩ :=
    M.pillar4_filledBranch.filled_pair_constancy hn u v hrel hu hirr c₂ p m hc₂ hp hm
  refine ⟨⟨hirr', fun g hg r hr =>
      M.pillar5_satelliteConstancy.filled_closure_constant hn u v hrel hu hirr c₂ p m
        hc₂ hp hm hg hr⟩,
    M.pillar4_filledBranch.selected_branch_lift V s hlc hs ht ht₂ hc₀⟩

/-- **Capstone Theorem (All 9 Leaves Unified — `FrickeTraceCharactersMeridianMaster`):**
from a single `FrickeTraceCharactersMeridianMaster L E V p₁ p₂ hp₁ hp₂`, simultaneously delivers:
1. **`Fricke` + `Trace`:** scale-invariant `sqTrace`, adjoint trace, Fricke discriminant
   factorization, Cayley–Hamilton reciprocal identity, Chebyshev `chebS` powers, and finite-order
   match monodromy;
2. **`PeripheralTrace` + `IntegralMeridian`:** explicit regular centralizer and external-circle
   formulas over `E`, and dual-fiber integral peripheral intertwiners over `V`, `E`, and
   `ResidueField V`;
3. **`ReducibleMetabelian`:** unipotent trace-2 / abelian fixed-line structure, metabelianity of
   reducible two-generator images, and vanishing of commutator / double-twist / external defects;
4. **`FilledKnotFamily` + `SelectedLinkBranch`:** rational constancy and irreducibility of filled
   crossing-circle links (`5 ≤ |n|`), selected residue branch lifting with regular meridians, and
   the negative-twist meridian transcendence theorem;
5. **`FreePairTrace` + `FreePairConstancy`:** filled-pair closure constancy, concrete satellite-bar
   peripheral external-circle identities, and full external-character constancy across all three
   bars of `satelliteBarGroups p₁ p₂ hp₁ hp₂`. -/
theorem capstone_fricke_trace_characters_meridian_assembly
    {L E : Type} [Field L] [IsAlgClosed L] [CharZero L]
    [Field E] [IsAlgClosed E] [CharZero E] [Algebra (RatFunc L) E]
    {V : ValuationSubring E} {p₁ p₂ : ℕ} {hp₁ : Odd p₁} {hp₂ : Odd p₂}
    (M : FrickeTraceCharactersMeridianMaster L E V p₁ p₂ hp₁ hp₂) :
    -- (1) Fricke + Trace: sqTrace, adjoint trace, Cayley-Hamilton reciprocal & match monodromy
    ((∀ G : Matrix (Fin 2) (Fin 2) E,
        sqTrace G = G.trace ^ 2 / G.det ∧
        sqTrace G = (G ⊗ₖ (G.adjugate)ᵀ).trace / G.det) ∧
      (matchMatrix 2 * matchMatrix 1) ^ 2 = -1 ∧
      matchMatrix 1 ^ 3 = -1 ∧
      matchMatrix 0 ^ 2 = -1) ∧
    -- (2) PeripheralTrace + IntegralMeridian: dual-fiber valuation peripheral intertwiners
    (∀ {Γ : Type} [CommGroup Γ] (ρ σ : Γ →* SL₂ V) (m : Γ),
      (∀ g, tr (ρ g) = tr (σ g)) → (residue V (tr (ρ m))) ^ 2 ≠ 4 →
      AreIntertwined ρ σ ∧
      AreIntertwined ((SpecialLinearGroup.map V.subtype).comp ρ)
        ((SpecialLinearGroup.map V.subtype).comp σ) ∧
      AreIntertwined ((SpecialLinearGroup.map (residue V)).comp ρ)
        ((SpecialLinearGroup.map (residue V)).comp σ)) ∧
    -- (3) ReducibleMetabelian: metabelianity & commutator / double-twist / external obstructions
    ((∀ {G : Type} [Group G] (ρ : G →* SL₂ E) {r b : G},
        Subgroup.closure {r, b} = ⊤ →
        IsReduciblePair (ρ r : Matrix (Fin 2) (Fin 2) E) (ρ b : Matrix (Fin 2) (Fin 2) E) →
        Subgroup.derivedSeries G 2 ≤ ρ.ker) ∧
      (∀ {a b l : SL₂ E}, Commute l (a * b) → tr (a * b) ^ 2 ≠ 4 →
        IsReduciblePair (a : Matrix (Fin 2) (Fin 2) E) (b : Matrix (Fin 2) (Fin 2) E) →
        tr (a * l * a⁻¹ * l⁻¹) = 2)) ∧
    -- (4) FilledKnotFamily + SelectedLinkBranch: link constancy, residue lift & transcendence
    ((∀ {n : ℤ}, 5 ≤ n.natAbs → ∀ (ρ : LinkGroup →* SL₂ E),
        ρ LinkGroup.mJ = ρ LinkGroup.lJ ^ n → tr (ρ LinkGroup.u) ≠ 0 →
        tr (ρ LinkGroup.u * ρ LinkGroup.v * (ρ LinkGroup.u)⁻¹ * (ρ LinkGroup.v)⁻¹) ≠ 2 →
        ∀ c₂ p m : RatFunc L,
          algebraMap (RatFunc L) E c₂ = tr (ρ LinkGroup.u) ^ 2 →
          algebraMap (RatFunc L) E p = tr (ρ LinkGroup.u * (ρ LinkGroup.v)⁻¹) ^ 2 →
          algebraMap (RatFunc L) E m = tr (ρ LinkGroup.u * ρ LinkGroup.v) ^ 2 →
          ∃ s₀ t₀ c₀ m₀ : L,
            tr (ρ LinkGroup.lJ) = algebraMap (RatFunc L) E (RatFunc.C s₀) ∧
            tr (ρ LinkGroup.mJ) = algebraMap (RatFunc L) E (RatFunc.C m₀) ∧
            tr (ρ LinkGroup.u * (ρ LinkGroup.v)⁻¹) = algebraMap (RatFunc L) E (RatFunc.C t₀) ∧
            c₂ = RatFunc.C c₀) ∧
      (∀ (s : V) {n : ℤ} {t₀ c₀ : ResidueField V},
        LinkCoordinates n (residue V s) t₀ c₀ →
        residue V s ≠ 2 → t₀ ≠ 0 → t₀ ≠ 2 → c₀ ^ 2 ≠ 4 →
        ∃ (t c : V) (u v : SL₂ E),
          residue V t = t₀ ∧ residue V c = c₀ ∧
          tr u = (c : E) ∧ tr v = (c : E) ∧
          tr (u * v⁻¹) = (t : E) ∧ tr (w u v) = (s : E) ∧
          w u v ^ n * u * (w u v ^ n)⁻¹ = v ∧
          ¬ IsReduciblePair (u : Matrix (Fin 2) (Fin 2) E) (v : Matrix (Fin 2) (Fin 2) E) ∧
          IsUnit (c ^ 2 - 4))) ∧
    -- (5) FreePairTrace + FreePairConstancy: concrete satellite external character constancy
    (∀ (ρ : ∀ i, (satelliteBarGroups p₁ p₂ hp₁ hp₂).H i →* SL₂ E)
      (r : ∀ i, ExternalWord (satelliteBarGroups p₁ p₂ hp₁ hp₂) i → RatFunc L)
      (t : Fin 4 → E),
      (∀ i w, algebraMap (RatFunc L) E (r i w) = tr (ρ i w.eval) ^ 2) →
      PolygonMatched (satelliteBarGroups p₁ p₂ hp₁ hp₂) (fun i u ↦ tr (ρ i u) ^ 2) t →
      (∀ i, ∀ u ∈ ({(satelliteBarGroups p₁ p₂ hp₁ hp₂).selfA i,
          (satelliteBarGroups p₁ p₂ hp₁ hp₂).selfB i,
          (satelliteBarGroups p₁ p₂ hp₁ hp₂).selfA i *
            (satelliteBarGroups p₁ p₂ hp₁ hp₂).selfB i} :
          Set ((satelliteBarGroups p₁ p₂ hp₁ hp₂).H i)),
        tr (ρ i u) ^ 2 ∈ ((algebraMap (RatFunc L) E).comp RatFunc.C).range) →
      (∀ (i j : Fin 2) (u : (satelliteBarGroups p₁ p₂ hp₁ hp₂).piece i.castSucc j.succ),
        ∃ c : L, r i.castSucc (.piece j.succ u) = RatFunc.C c) →
      ∀ i w, ∃ c : L, r i w = RatFunc.C c) :=
  ⟨⟨M.pillar1_algebra.sqTrace_formulas, M.pillar1_algebra.match_monodromy.1,
      M.pillar1_algebra.match_monodromy.2.2.1, M.pillar1_algebra.match_monodromy.2.2.2⟩,
    M.pillar2_peripheral.valuation_dual_fiber,
    ⟨M.pillar3_reducible.reducible_metabelian, M.pillar3_reducible.reducible_external⟩,
    ⟨M.pillar4_filledBranch.filled_link_constancy,
      fun s {_} {_} {_} h hs ht ht₂ hc₀ =>
        M.pillar4_filledBranch.selected_branch_lift V s h hs ht ht₂ hc₀⟩,
    M.pillar5_satelliteConstancy.satellite_external_constant⟩

end MasterGrandUnificationSection

end ExoticS4.Paper.Characters.FrickeTraceCharactersMeridianAssembly
