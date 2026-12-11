/-
Symmetric Frobenius algebras, Casimir elements, 2D TQFT genus evaluations,
separability idempotents, and the universal Khovanov / Bar-Natan / Lee Frobenius algebras.
-/
module

public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Algebra.MonoidAlgebra.Module
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.TensorProduct.Associator
public import Mathlib.RingTheory.Coalgebra.IsFrobenius
public import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Symmetric Frobenius algebras, separability, and Khovanov–Bar-Natan–Lee algebras

This pure-Mathlib module develops the algebraic foundations of symmetric Frobenius algebras,
2D TQFT genus evaluations, separability idempotents, and the universal equivariant Khovanov /
Bar-Natan and Lee Frobenius algebras (Paper F Lem. 2.2; Paper X §4 & §7.2).

## Main definitions and results

1. **Symmetric Frobenius algebras (`SymmetricFrobeniusAlgebra`)**:
   * `SymmetricFrobeniusAlgebra R A` packages a symmetric trace / counit `counit : A →ₗ[R] R`
     (`counit (x * y) = counit (y * x)`) and a Casimir element `casimirElem : A ⊗[R] A` satisfying
     the left and right snake (dual-coordinate) identities.
   * Constructors `ofDualCoords` (from any finite dual coordinate system) and `ofDualBasis`
     (from any finite `R`-basis and biorthogonal dual family over any commutative ring `R`).
   * Canonical endomorphism equivalence `tensorEquivEnd : A ⊗[R] A ≃ₗ[R] Module.End R A`, yielding
     uniqueness / change-of-dual-basis invariance of `casimirElem`, Frobenius centrality
     (`leftAct x casimirElem = rightAct x casimirElem`), and Casimir symmetry
     (`TensorProduct.comm R A A casimirElem = casimirElem`).
2. **Frobenius comultiplication, `Coalgebra.IsFrobenius` bridge, and Frobenius reciprocity**:
   * `frobComul : A →ₗ[R] A ⊗[R] A`, with coassociativity, left/right counitality, left/right
     Frobenius bimodule equations, cocommutativity in the commutative case, and an explicit
     bridge (`toCoalgebra`, `isFrobenius_toCoalgebra`) to Mathlib's `Coalgebra.IsFrobenius`.
   * `frobeniusReciprocityEquiv : (M →ₗ[A] A) ≃ₗ[R] (M →ₗ[R] R)` (natural in `A`-modules `M`) and
     `A`-module self-duality `selfDualAlgLinearEquiv : A ≃ₗ[A] FrobDual R A`.
3. **Handle element, 2D TQFT genus evaluation, and Frobenius isomorphisms**:
   * `handleElem = LinearMap.mul' R A casimirElem`, shown to lie in `Subalgebra.center R A`.
   * Punctured genus-`g` surface operators `surfaceOp g : A →ₗ[R] A` and closed genus-`g`
     invariants `genusEval g = counit (handleElem ^ g)`, obeying handle-gluing multiplicative laws,
     the free-rank torus formula `genusEval 1 = Fintype.card ι`, and invariance under
     `FrobeniusAlgEquiv`.
4. **Separability idempotents and Maschke-style splitting**:
   * `IsSeparabilityIdempotent R A e`, bimodule splitting of multiplication, idempotence in the
     enveloping algebra `A ⊗[R] Aᵐᵒᵖ` (and in `A ⊗[R] A` for commutative `A`), and averaging of
     `R`-linear sections/retractions into `A`-linear sections/retractions.
   * Handle-unit separability criterion `separabilityIdempotent_of_isUnit_handle`: whenever
     `IsUnit F.handleElem`, `leftAct (↑u⁻¹) F.casimirElem` is a separability idempotent.
5. **Functorial closure and classical examples**:
   * Trivial algebra `R`, central-unit twists `twist` and scalar rescalings `scale`, binary and
     finite products (`prod`, `pi`), tensor products (`tensor`), base change (`baseChange`),
     matrix algebras `Matrix n n R` (`handleElem = n • 1`, `genusEval g = n ^ (g + 1)`), and
     finite group algebras `MonoidAlgebra R G` (`handleElem = |G| • 1`, `genusEval g = |G| ^ g`,
     recovering Maschke's theorem when `IsUnit (Fintype.card G : R)`).
6. **Universal Khovanov / Bar-Natan Frobenius algebra `KhFrobEq R h t` and `KhFrob R T`**:
   * Explicit rank-2 model of `R[X] / (X² - h X - t)` and `KhFrob R T = KhFrobEq R 0 T`,
     proved isomorphic to the polynomial quotient (`khFrobEq_algEquiv_quotient`,
     `khFrob_algEquiv_quotient`).
   * Exact genus evaluation formulas (`khFrobEq_genusEval_even_zero`, `khFrobEq_genusEval_odd`,
     `khFrob_genusEval_even_zero`, `khFrob_genusEval_odd`, and original Khovanov `T = 0` vanishing
     for `g ≥ 2`), Bar-Natan neck-cutting, dot-migration, and 4Tu relations, and the exact
     separability criterion `IsUnit handleElem ↔ IsUnit (h ^ 2 + 4 * t)`.
7. **Karoubi envelope idempotents and Lee specialization**:
   * General root splitting `X² - h X - t = (X - α)(X - β)` with `α - β` invertible (Paper F
     Lem. 2.2), discriminant square-root splitting, Lee algebra `KhFrob R 1` with
     `Invertible (2 : R)` / `IsUnit (2 : R)` (`e₊ = (1 + X)/2`, `e₋ = (1 - X)/2`,
     `KhFrob R 1 ≃ₐ[R] R × R`, Frobenius isomorphism with scaled `R × R`, separability idempotent
     `e₊ ⊗ e₊ + e₋ ⊗ e₋`).
-/

@[expose] public noncomputable section

namespace ExoticS4.FrobeniusKhovanovAlgebra

open TensorProduct LinearMap
open scoped Polynomial

/-! ### Section 1: Bimodule actions, contractions, and `SymmetricFrobeniusAlgebra` -/

section BimoduleActions

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]

/-- Left multiplication action of `x : A` on the first tensor factor of `A ⊗[R] A`:
`u ⊗ₜ v ↦ (x * u) ⊗ₜ v`. -/
def leftAct (x : A) : A ⊗[R] A →ₗ[R] A ⊗[R] A :=
  LinearMap.rTensor A (LinearMap.mulLeft R x)

/-- Right multiplication action of `x : A` on the second tensor factor of `A ⊗[R] A`:
`u ⊗ₜ v ↦ u ⊗ₜ (v * x)`. -/
def rightAct (x : A) : A ⊗[R] A →ₗ[R] A ⊗[R] A :=
  LinearMap.lTensor A (LinearMap.mulRight R x)

/-- Contraction of the left tensor factor of `A ⊗[R] A` against `ε : A →ₗ[R] R`:
`u ⊗ₜ v ↦ ε u • v`. -/
def leftContract (ε : A →ₗ[R] R) : A ⊗[R] A →ₗ[R] A :=
  (TensorProduct.lid R A).toLinearMap ∘ₗ LinearMap.rTensor A ε

/-- Contraction of the right tensor factor of `A ⊗[R] A` against `ε : A →ₗ[R] R`:
`u ⊗ₜ v ↦ ε v • u`. -/
def rightContract (ε : A →ₗ[R] R) : A ⊗[R] A →ₗ[R] A :=
  (TensorProduct.rid R A).toLinearMap ∘ₗ LinearMap.lTensor A ε

@[simp]
theorem leftAct_tmul (x u v : A) :
    leftAct (R := R) x (u ⊗ₜ[R] v) = (x * u) ⊗ₜ[R] v :=
  rfl

@[simp]
theorem rightAct_tmul (x u v : A) :
    rightAct (R := R) x (u ⊗ₜ[R] v) = u ⊗ₜ[R] (v * x) :=
  rfl

@[simp]
theorem leftContract_tmul (ε : A →ₗ[R] R) (u v : A) :
    leftContract ε (u ⊗ₜ[R] v) = ε u • v :=
  rfl

@[simp]
theorem rightContract_tmul (ε : A →ₗ[R] R) (u v : A) :
    rightContract ε (u ⊗ₜ[R] v) = ε v • u :=
  rfl

@[simp]
theorem leftAct_one : leftAct (R := R) (1 : A) = LinearMap.id := by
  ext u v
  simp

@[simp]
theorem rightAct_one : rightAct (R := R) (1 : A) = LinearMap.id := by
  ext u v
  simp

@[simp]
theorem leftAct_zero : leftAct (R := R) (0 : A) = 0 := by
  ext u v
  simp

@[simp]
theorem rightAct_zero : rightAct (R := R) (0 : A) = 0 := by
  ext u v
  simp

theorem leftAct_add (x y : A) (w : A ⊗[R] A) :
    leftAct (R := R) (x + y) w = leftAct (R := R) x w + leftAct (R := R) y w := by
  induction w using TensorProduct.inductionOn with
  | tmul u v => simp [add_mul, TensorProduct.add_tmul]
  | add w₁ w₂ h₁ h₂ => simp only [map_add, h₁, h₂]; abel

theorem leftAct_sub (x y : A) (w : A ⊗[R] A) :
    leftAct (R := R) (x - y) w = leftAct (R := R) x w - leftAct (R := R) y w := by
  induction w using TensorProduct.inductionOn with
  | tmul u v => simp [sub_mul, TensorProduct.sub_tmul]
  | add w₁ w₂ h₁ h₂ => simp only [map_add, h₁, h₂]; abel

theorem rightAct_add (x y : A) (w : A ⊗[R] A) :
    rightAct (R := R) (x + y) w = rightAct (R := R) x w + rightAct (R := R) y w := by
  induction w using TensorProduct.inductionOn with
  | tmul u v => simp [mul_add, TensorProduct.tmul_add]
  | add w₁ w₂ h₁ h₂ => simp only [map_add, h₁, h₂]; abel

theorem leftAct_smul (r : R) (x : A) (w : A ⊗[R] A) :
    leftAct (R := R) (r • x) w = r • leftAct (R := R) x w := by
  induction w using TensorProduct.inductionOn with
  | tmul u v => simp [TensorProduct.smul_tmul']
  | add w₁ w₂ h₁ h₂ => simp [h₁, h₂, smul_add]

theorem rightAct_smul (r : R) (x : A) (w : A ⊗[R] A) :
    rightAct (R := R) (r • x) w = r • rightAct (R := R) x w := by
  induction w using TensorProduct.inductionOn with
  | tmul u v => simp [TensorProduct.tmul_smul]
  | add w₁ w₂ h₁ h₂ => simp [h₁, h₂, smul_add]

theorem leftAct_mul (x y : A) (w : A ⊗[R] A) :
    leftAct (R := R) (x * y) w = leftAct (R := R) x (leftAct (R := R) y w) := by
  induction w using TensorProduct.inductionOn with
  | tmul u v => simp [mul_assoc]
  | add w₁ w₂ h₁ h₂ => simp [h₁, h₂]

theorem rightAct_mul (x y : A) (w : A ⊗[R] A) :
    rightAct (R := R) (x * y) w = rightAct (R := R) y (rightAct (R := R) x w) := by
  induction w using TensorProduct.inductionOn with
  | tmul u v => simp [mul_assoc]
  | add w₁ w₂ h₁ h₂ => simp [h₁, h₂]

theorem leftAct_rightAct_comm (x y : A) (w : A ⊗[R] A) :
    leftAct (R := R) x (rightAct (R := R) y w) = rightAct (R := R) y (leftAct (R := R) x w) := by
  induction w using TensorProduct.inductionOn with
  | tmul u v => simp
  | add w₁ w₂ h₁ h₂ => simp [h₁, h₂]

theorem mul'_leftAct (x : A) (w : A ⊗[R] A) :
    LinearMap.mul' R A (leftAct (R := R) x w) = x * LinearMap.mul' R A w := by
  induction w using TensorProduct.inductionOn with
  | tmul u v => simp [mul_assoc]
  | add w₁ w₂ h₁ h₂ => simp [h₁, h₂, mul_add]

theorem mul'_rightAct (x : A) (w : A ⊗[R] A) :
    LinearMap.mul' R A (rightAct (R := R) x w) = LinearMap.mul' R A w * x := by
  induction w using TensorProduct.inductionOn with
  | tmul u v => simp [mul_assoc]
  | add w₁ w₂ h₁ h₂ => simp [h₁, h₂, add_mul]

theorem leftContract_comm (ε : A →ₗ[R] R) (w : A ⊗[R] A) :
    leftContract ε (TensorProduct.comm R A A w) = rightContract ε w := by
  induction w using TensorProduct.inductionOn with
  | tmul u v => simp
  | add w₁ w₂ h₁ h₂ => simp [h₁, h₂]

theorem rightContract_comm (ε : A →ₗ[R] R) (w : A ⊗[R] A) :
    rightContract ε (TensorProduct.comm R A A w) = leftContract ε w := by
  induction w using TensorProduct.inductionOn with
  | tmul u v => simp
  | add w₁ w₂ h₁ h₂ => simp [h₁, h₂]

theorem leftContract_rightAct (ε : A →ₗ[R] R) (x : A) (w : A ⊗[R] A) :
    leftContract ε (rightAct (R := R) x w) = leftContract ε w * x := by
  induction w using TensorProduct.inductionOn with
  | tmul u v => simp
  | add w₁ w₂ h₁ h₂ => simp [h₁, h₂, add_mul]

theorem rightContract_leftAct (ε : A →ₗ[R] R) (x : A) (w : A ⊗[R] A) :
    rightContract ε (leftAct (R := R) x w) = x * rightContract ε w := by
  induction w using TensorProduct.inductionOn with
  | tmul u v => simp
  | add w₁ w₂ h₁ h₂ => simp [h₁, h₂, mul_add]

/-- The `R`-linear map `x ↦ leftAct x w` for a fixed tensor `w : A ⊗[R] A`. -/
def leftActMap (w : A ⊗[R] A) : A →ₗ[R] A ⊗[R] A where
  toFun x := leftAct (R := R) x w
  map_add' x y := leftAct_add x y w
  map_smul' r x := by simpa using leftAct_smul r x w

/-- The `R`-linear map `x ↦ rightAct x w` for a fixed tensor `w : A ⊗[R] A`. -/
def rightActMap (w : A ⊗[R] A) : A →ₗ[R] A ⊗[R] A where
  toFun x := rightAct (R := R) x w
  map_add' x y := rightAct_add x y w
  map_smul' r x := by simpa using rightAct_smul r x w

@[simp]
theorem leftActMap_apply (w : A ⊗[R] A) (x : A) :
    leftActMap w x = leftAct (R := R) x w :=
  rfl

@[simp]
theorem rightActMap_apply (w : A ⊗[R] A) (x : A) :
    rightActMap w x = rightAct (R := R) x w :=
  rfl

end BimoduleActions

/-- A **symmetric Frobenius algebra** over a commutative ring `R` is an associative `R`-algebra
`A` equipped with a symmetric trace/counit `counit : A →ₗ[R] R` and a Casimir element
`casimirElem : A ⊗[R] A` satisfying the left and right dual-coordinate (snake) identities:
if `casimirElem = ∑ uᵢ ⊗ vᵢ`, then `∑ ε(x * uᵢ) • vᵢ = x` and `∑ ε(vᵢ * x) • uᵢ = x` for all
`x : A`.

This basis-free presentation works over any commutative ring `R` and any finite projective
symmetric Frobenius `R`-algebra `A`, while remaining universe-polymorphic without introducing an
extra basis-index universe parameter. -/
structure SymmetricFrobeniusAlgebra (R A : Type*) [CommRing R] [Ring A] [Algebra R A] where
  /-- The trace / Frobenius counit `ε : A →ₗ[R] R`. -/
  counit : A →ₗ[R] R
  /-- The Casimir element `c = ∑ uᵢ ⊗ₜ vᵢ ∈ A ⊗[R] A`. -/
  casimirElem : A ⊗[R] A
  /-- Symmetry of the trace: `ε(x * y) = ε(y * x)`. -/
  counit_mul_comm : ∀ x y : A, counit (x * y) = counit (y * x)
  /-- Left snake / dual-coordinate identity: `∑ ε(x * uᵢ) • vᵢ = x`. -/
  leftContract_leftAct_casimir : ∀ x : A,
    leftContract counit (leftAct (R := R) x casimirElem) = x
  /-- Right snake / dual-coordinate identity: `∑ ε(vᵢ * x) • uᵢ = x`. -/
  rightContract_rightAct_casimir : ∀ x : A,
    rightContract counit (rightAct (R := R) x casimirElem) = x

namespace SymmetricFrobeniusAlgebra

section Constructors

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]

/-- Construct a `SymmetricFrobeniusAlgebra` from a finite dual-coordinate system
`(s, u, v)` satisfying `∑ i ∈ s, ε (x * u i) • v i = x` and
`∑ i ∈ s, ε (v i * x) • u i = x`. -/
def ofDualCoords {ι : Type*} (s : Finset ι) (u v : ι → A) (ε : A →ₗ[R] R)
    (hcomm : ∀ x y : A, ε (x * y) = ε (y * x))
    (hleft : ∀ x : A, ∑ i ∈ s, ε (x * u i) • v i = x)
    (hright : ∀ x : A, ∑ i ∈ s, ε (v i * x) • u i = x) :
    SymmetricFrobeniusAlgebra R A where
  counit := ε
  casimirElem := ∑ i ∈ s, u i ⊗ₜ[R] v i
  counit_mul_comm := hcomm
  leftContract_leftAct_casimir x := by
    simpa [map_sum] using hleft x
  rightContract_rightAct_casimir x := by
    simpa [map_sum] using hright x

@[simp]
theorem ofDualCoords_counit {ι : Type*} (s : Finset ι) (u v : ι → A) (ε : A →ₗ[R] R)
    (hcomm hleft hright) :
    (ofDualCoords s u v ε hcomm hleft hright).counit = ε :=
  rfl

@[simp]
theorem ofDualCoords_casimirElem {ι : Type*} (s : Finset ι) (u v : ι → A) (ε : A →ₗ[R] R)
    (hcomm hleft hright) :
    (ofDualCoords s u v ε hcomm hleft hright).casimirElem = ∑ i ∈ s, u i ⊗ₜ[R] v i :=
  rfl

/-- Construct a `SymmetricFrobeniusAlgebra` from a finite `R`-basis `b : Module.Basis ι R A`,
a symmetric trace `ε : A →ₗ[R] R`, and a biorthogonal dual family `bDual : ι → A` satisfying
`ε (b i * bDual j) = if i = j then 1 else 0`.

Over any commutative ring `R`, the right inverse relation `G * M = 1` for the Gram matrix `G`
automatically implies `M * G = 1` via `mul_eq_one_comm`, yielding both snake identities. -/
def ofDualBasis {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι R A) (bDual : ι → A) (ε : A →ₗ[R] R)
    (hcomm : ∀ x y : A, ε (x * y) = ε (y * x))
    (hdual : ∀ i j : ι, ε (b i * bDual j) = if i = j then 1 else 0) :
    SymmetricFrobeniusAlgebra R A := by
  refine ofDualCoords Finset.univ bDual b ε hcomm ?_ ?_
  · intro x
    let L : A →ₗ[R] A :=
      leftContract ε ∘ₗ leftActMap (∑ i : ι, bDual i ⊗ₜ[R] b i)
    have hL : L = LinearMap.id := by
      refine b.ext fun j => ?_
      simp [L, map_sum, hdual]
    have hx := LinearMap.congr_fun hL x
    simpa [L, map_sum] using hx
  · intro x
    let G : Matrix ι ι R := Matrix.of fun j k => ε (b j * b k)
    let M : Matrix ι ι R := Matrix.of fun k i => b.repr (bDual i) k
    have hGM : G * M = 1 := by
      ext j i
      simp only [Matrix.mul_apply, G, M, Matrix.of_apply, Matrix.one_apply]
      calc
        ∑ k : ι, ε (b j * b k) * b.repr (bDual i) k
            = ∑ k : ι, ε (b j * (b.repr (bDual i) k • b k)) := by
              congr 1; ext k
              rw [mul_smul_comm, map_smul, smul_eq_mul, mul_comm]
        _ = ε (b j * ∑ k : ι, b.repr (bDual i) k • b k) := by
              rw [Finset.mul_sum, map_sum]
        _ = ε (b j * bDual i) := by rw [b.sum_repr]
        _ = if j = i then 1 else 0 := hdual j i
    have hMG : M * G = 1 := _root_.mul_eq_one_comm.mp hGM
    let Rmap : A →ₗ[R] A :=
      rightContract ε ∘ₗ rightActMap (∑ i : ι, bDual i ⊗ₜ[R] b i)
    have hR : Rmap = LinearMap.id := by
      refine b.ext fun j => ?_
      simp only [Rmap, LinearMap.comp_apply, rightActMap_apply, map_sum, rightAct_tmul,
        rightContract_tmul, LinearMap.id_apply]
      calc
        ∑ i : ι, ε (b i * b j) • bDual i
            = ∑ i : ι, ε (b i * b j) • ∑ k : ι, b.repr (bDual i) k • b k := by
              congr 1; ext i; rw [b.sum_repr]
        _ = ∑ k : ι, (∑ i : ι, b.repr (bDual i) k * ε (b i * b j)) • b k := by
              simp_rw [Finset.smul_sum, smul_smul]
              rw [Finset.sum_comm]
              congr 1; ext k
              rw [Finset.sum_smul]
              congr 1; ext i
              rw [mul_comm]
        _ = ∑ k : ι, (if k = j then (1 : R) else 0) • b k := by
              congr 1; ext k
              have hkj := congr_fun (congr_fun hMG k) j
              simpa [Matrix.mul_apply, M, G, Matrix.of_apply, Matrix.one_apply] using
                congrArg (· • b k) hkj
        _ = b j := by simp
    have hx := LinearMap.congr_fun hR x
    simpa [Rmap, map_sum] using hx

@[simp]
theorem ofDualBasis_counit {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι R A) (bDual : ι → A) (ε : A →ₗ[R] R) (hcomm hdual) :
    (ofDualBasis b bDual ε hcomm hdual).counit = ε :=
  rfl

@[simp]
theorem ofDualBasis_casimirElem {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι R A) (bDual : ι → A) (ε : A →ₗ[R] R) (hcomm hdual) :
    (ofDualBasis b bDual ε hcomm hdual).casimirElem = ∑ i : ι, bDual i ⊗ₜ[R] b i :=
  rfl

end Constructors

/-! ### Section 2: Pairing, endomorphism equivalence, and Casimir properties -/

section CoreTheory

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
variable (F : SymmetricFrobeniusAlgebra R A)

/-- The canonical Frobenius bilinear pairing `β(x, y) = ε(x * y)`. -/
def frobPairing : A →ₗ[R] A →ₗ[R] R :=
  LinearMap.mk₂ R (fun x y => F.counit (x * y))
    (fun x₁ x₂ y => by rw [add_mul, map_add])
    (fun r x y => by rw [smul_mul_assoc, map_smul])
    (fun x y₁ y₂ => by rw [mul_add, map_add])
    (fun r x y => by rw [mul_smul_comm, map_smul])

@[simp]
theorem frobPairing_apply (x y : A) : F.frobPairing x y = F.counit (x * y) :=
  rfl

theorem frobPairing_symm (x y : A) : F.frobPairing x y = F.frobPairing y x :=
  F.counit_mul_comm x y

theorem frobPairing_assoc (x y z : A) :
    F.frobPairing (x * y) z = F.frobPairing x (y * z) := by
  simp [mul_assoc]

theorem frobPairing_left_mul_eq_right_mul (a x y : A) :
    F.frobPairing (a * x) y = F.frobPairing x (y * a) := by
  rw [frobPairing_apply, frobPairing_apply, mul_assoc, F.counit_mul_comm, mul_assoc]

theorem leftContract_casimir :
    leftContract F.counit F.casimirElem = 1 := by
  simpa using F.leftContract_leftAct_casimir 1

theorem rightContract_casimir :
    rightContract F.counit F.casimirElem = 1 := by
  simpa using F.rightContract_rightAct_casimir 1

/-- The canonical `R`-linear map `A ⊗[R] A →ₗ[R] Module.End R A` sending
`u ⊗ₜ v` to `x ↦ ε(x * u) • v`. -/
def tensorToEnd : A ⊗[R] A →ₗ[R] Module.End R A :=
  TensorProduct.lift
    { toFun := fun u =>
        { toFun := fun v => (F.frobPairing.flip u).smulRight v
          map_add' := fun v₁ v₂ => by ext x; simp [smul_add]
          map_smul' := fun r v => by
            ext x
            simp only [LinearMap.smulRight_apply, LinearMap.flip_apply, frobPairing_apply,
              RingHom.id_apply, LinearMap.smul_apply]
            exact smul_comm (F.counit (x * u)) r v }
      map_add' := fun u₁ u₂ => by ext v x; simp [add_smul]
      map_smul' := fun r u => by
        ext v x
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smulRight_apply,
          map_smul, RingHom.id_apply]
        exact mul_smul r (F.counit (x * u)) v }

@[simp]
theorem tensorToEnd_tmul (u v x : A) :
    F.tensorToEnd (u ⊗ₜ[R] v) x = F.counit (x * u) • v :=
  rfl

/-- Applying `tensorToEnd w` to `x` equals `leftContract F.counit (leftAct x w)`. -/
theorem tensorToEnd_apply (w : A ⊗[R] A) (x : A) :
    F.tensorToEnd w x = leftContract F.counit (leftAct (R := R) x w) := by
  induction w using TensorProduct.inductionOn with
  | tmul u v => simp
  | add w₁ w₂ h₁ h₂ =>
    rw [map_add, LinearMap.add_apply, map_add, map_add, h₁, h₂]

@[simp]
theorem tensorToEnd_casimirElem : F.tensorToEnd F.casimirElem = LinearMap.id := by
  ext x
  rw [tensorToEnd_apply]
  exact F.leftContract_leftAct_casimir x

/-- The inverse `R`-linear map `Module.End R A →ₗ[R] A ⊗[R] A` sending `f` to
`(id ⊗ f) casimirElem`. -/
def endToTensor : Module.End R A →ₗ[R] A ⊗[R] A where
  toFun f := LinearMap.lTensor A f F.casimirElem
  map_add' f g := by
    have h : ∀ w : A ⊗[R] A,
        LinearMap.lTensor A (f + g) w =
          LinearMap.lTensor A f w + LinearMap.lTensor A g w := by
      intro w
      induction w using TensorProduct.inductionOn with
      | tmul u v => simp
      | add w₁ w₂ h₁ h₂ => simp only [map_add, h₁, h₂]; abel
    exact h F.casimirElem
  map_smul' r f := by
    have h : ∀ w : A ⊗[R] A,
        LinearMap.lTensor A (r • f) w = r • LinearMap.lTensor A f w := by
      intro w
      induction w using TensorProduct.inductionOn with
      | tmul u v => simp
      | add w₁ w₂ h₁ h₂ => rw [map_add, map_add, h₁, h₂, smul_add]
    exact h F.casimirElem

@[simp]
theorem endToTensor_apply (f : Module.End R A) :
    F.endToTensor f = LinearMap.lTensor A f F.casimirElem :=
  rfl

theorem endToTensor_tensorToEnd (w : A ⊗[R] A) :
    F.endToTensor (F.tensorToEnd w) = w := by
  induction w using TensorProduct.inductionOn with
  | tmul a b =>
    have hstep : ∀ z : A ⊗[R] A,
        LinearMap.lTensor A (F.tensorToEnd (a ⊗ₜ[R] b)) z =
          rightContract F.counit (rightAct (R := R) a z) ⊗ₜ[R] b := by
      intro z
      induction z using TensorProduct.inductionOn with
      | tmul u v =>
        simp [TensorProduct.tmul_smul, TensorProduct.smul_tmul']
      | add z₁ z₂ h₁ h₂ =>
        simp [h₁, h₂, TensorProduct.add_tmul]
    rw [endToTensor_apply, hstep, F.rightContract_rightAct_casimir]
  | add w₁ w₂ h₁ h₂ => rw [map_add, map_add, h₁, h₂]

theorem tensorToEnd_endToTensor (f : Module.End R A) :
    F.tensorToEnd (F.endToTensor f) = f := by
  ext x
  rw [tensorToEnd_apply, endToTensor_apply]
  have hstep : ∀ z : A ⊗[R] A,
      leftContract F.counit (leftAct (R := R) x (LinearMap.lTensor A f z)) =
        f (leftContract F.counit (leftAct (R := R) x z)) := by
    intro z
    induction z using TensorProduct.inductionOn with
    | tmul u v => simp
    | add z₁ z₂ h₁ h₂ => simp [h₁, h₂]
  rw [hstep, F.leftContract_leftAct_casimir]

/-- Canonical `R`-linear equivalence `A ⊗[R] A ≃ₗ[R] Module.End R A` induced by the
nondegenerate Frobenius pairing. -/
def tensorEquivEnd : A ⊗[R] A ≃ₗ[R] Module.End R A :=
  LinearEquiv.ofLinearMap F.tensorToEnd F.endToTensor
    (LinearMap.ext F.tensorToEnd_endToTensor)
    (LinearMap.ext F.endToTensor_tensorToEnd)

theorem tensorToEnd_injective : Function.Injective F.tensorToEnd :=
  F.tensorEquivEnd.injective

/-- **Uniqueness of the Casimir element (left form)**: any tensor `c` satisfying the left snake
identity coincides with `F.casimirElem`. -/
theorem casimirElem_unique_left {c : A ⊗[R] A}
    (hc : ∀ x : A, leftContract F.counit (leftAct (R := R) x c) = x) :
    c = F.casimirElem := by
  apply F.tensorToEnd_injective
  ext x
  rw [tensorToEnd_apply, hc, tensorToEnd_casimirElem, LinearMap.id_apply]

/-- **Frobenius centrality of the Casimir element**: for every `a : A`,
`leftAct a F.casimirElem = rightAct a F.casimirElem`, i.e. `∑ (a * uᵢ) ⊗ vᵢ = ∑ uᵢ ⊗ (vᵢ * a)`. -/
theorem leftAct_casimirElem_eq_rightAct (a : A) :
    leftAct (R := R) a F.casimirElem = rightAct (R := R) a F.casimirElem := by
  apply F.tensorToEnd_injective
  ext x
  rw [tensorToEnd_apply, tensorToEnd_apply, ← leftAct_mul, F.leftContract_leftAct_casimir,
    leftAct_rightAct_comm, leftContract_rightAct, F.leftContract_leftAct_casimir]

/-- **Symmetry of the Casimir element**: swapping tensor factors leaves `F.casimirElem` fixed,
reflecting the symmetry `ε(x * y) = ε(y * x)` of the Frobenius trace. -/
theorem comm_casimirElem :
    TensorProduct.comm R A A F.casimirElem = F.casimirElem := by
  apply F.casimirElem_unique_left
  intro x
  have hstep : ∀ z : A ⊗[R] A,
      leftContract F.counit (leftAct (R := R) x (TensorProduct.comm R A A z)) =
        rightContract F.counit (rightAct (R := R) x z) := by
    intro z
    induction z using TensorProduct.inductionOn with
    | tmul u v =>
      simp [F.counit_mul_comm]
    | add z₁ z₂ h₁ h₂ => simp [h₁, h₂]
  rw [hstep, F.rightContract_rightAct_casimir]

/-- **Uniqueness of the Casimir element (right form)**: any tensor `c` satisfying the right snake
identity coincides with `F.casimirElem`. -/
theorem casimirElem_unique_right {c : A ⊗[R] A}
    (hc : ∀ x : A, rightContract F.counit (rightAct (R := R) x c) = x) :
    c = F.casimirElem := by
  have hcomm : TensorProduct.comm R A A c = F.casimirElem := by
    apply F.casimirElem_unique_left
    intro x
    have hstep : ∀ z : A ⊗[R] A,
        leftContract F.counit (leftAct (R := R) x (TensorProduct.comm R A A z)) =
          rightContract F.counit (rightAct (R := R) x z) := by
      intro z
      induction z using TensorProduct.inductionOn with
      | tmul u v => simp [F.counit_mul_comm]
      | add z₁ z₂ h₁ h₂ => simp [h₁, h₂]
    rw [hstep, hc]
  have := congrArg (TensorProduct.comm R A A) hcomm
  simpa [F.comm_casimirElem] using this

/-- **Change-of-dual-basis invariance**: for ANY finite basis `b` and dual family `bDual`
biorthogonal with respect to `F.counit`, the Casimir element equals `∑ i, bDual i ⊗ₜ b i`
and also `∑ i, b i ⊗ₜ bDual i`. -/
theorem casimirElem_eq_sum_of_dualBasis {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι R A) (bDual : ι → A)
    (hdual : ∀ i j : ι, F.counit (b i * bDual j) = if i = j then 1 else 0) :
    F.casimirElem = ∑ i : ι, bDual i ⊗ₜ[R] b i := by
  let F' := ofDualBasis b bDual F.counit F.counit_mul_comm hdual
  exact (F.casimirElem_unique_left F'.leftContract_leftAct_casimir).symm

theorem casimirElem_eq_sum_of_dualBasis_symm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι R A) (bDual : ι → A)
    (hdual : ∀ i j : ι, F.counit (b i * bDual j) = if i = j then 1 else 0) :
    F.casimirElem = ∑ i : ι, b i ⊗ₜ[R] bDual i := by
  rw [← F.comm_casimirElem, F.casimirElem_eq_sum_of_dualBasis b bDual hdual, map_sum]
  simp

/-- Left nondegeneracy of the Frobenius pairing. -/
theorem frobPairing_left_nondegenerate {x : A} (h : ∀ y : A, F.frobPairing x y = 0) :
    x = 0 := by
  have hstep : ∀ z : A ⊗[R] A, leftContract F.counit (leftAct (R := R) x z) = 0 := by
    intro z
    induction z using TensorProduct.inductionOn with
    | tmul u v =>
      simp only [leftAct_tmul, leftContract_tmul]
      rw [show F.counit (x * u) = F.frobPairing x u from rfl, h u, zero_smul]
    | add z₁ z₂ h₁ h₂ => simp [h₁, h₂]
  rw [← F.leftContract_leftAct_casimir x, hstep]

/-- Right nondegeneracy of the Frobenius pairing. -/
theorem frobPairing_right_nondegenerate {y : A} (h : ∀ x : A, F.frobPairing x y = 0) :
    y = 0 :=
  F.frobPairing_left_nondegenerate fun x => by rw [F.frobPairing_symm]; exact h x

/-- Nondegeneracy of `F.frobPairing` as a Mathlib `LinearMap.BilinForm.Nondegenerate`. -/
theorem frobPairing_nondegenerate : F.frobPairing.Nondegenerate :=
  ⟨fun _ h => F.frobPairing_left_nondegenerate h, fun _ h => F.frobPairing_right_nondegenerate h⟩

/-- The `R`-linear self-duality equivalence `A ≃ₗ[R] Module.Dual R A` induced by `F.frobPairing`,
with inverse `f ↦ rightContract f F.casimirElem`. -/
def selfDualEquiv : A ≃ₗ[R] Module.Dual R A where
  toLinearMap := F.frobPairing
  invFun f := rightContract f F.casimirElem
  left_inv x := by
    dsimp only
    have hstep : ∀ z : A ⊗[R] A,
        rightContract (F.frobPairing x) z =
          rightContract F.counit (rightAct (R := R) x z) := by
      intro z
      induction z using TensorProduct.inductionOn with
      | tmul u v => simp [F.counit_mul_comm]
      | add z₁ z₂ h₁ h₂ => simp [h₁, h₂]
    exact (hstep F.casimirElem).trans (F.rightContract_rightAct_casimir x)
  right_inv f := by
    ext y
    dsimp only
    have hstep : ∀ z : A ⊗[R] A,
        F.frobPairing (rightContract f z) y =
          f (leftContract F.counit (leftAct (R := R) y z)) := by
      intro z
      induction z using TensorProduct.inductionOn with
      | tmul u v =>
        simp [F.counit_mul_comm, mul_comm]
      | add z₁ z₂ h₁ h₂ => simp [h₁, h₂]
    exact (hstep F.casimirElem).trans (congrArg f (F.leftContract_leftAct_casimir y))

@[simp]
theorem selfDualEquiv_apply (x y : A) : F.selfDualEquiv x y = F.counit (x * y) :=
  rfl

@[simp]
theorem selfDualEquiv_symm_apply (f : Module.Dual R A) :
    F.selfDualEquiv.symm f = rightContract f F.casimirElem :=
  rfl

/-- Extensionality for `SymmetricFrobeniusAlgebra`: the counit uniquely determines the Casimir
element, so two symmetric Frobenius structures with the same counit are equal. -/
theorem ext {F₁ F₂ : SymmetricFrobeniusAlgebra R A} (h : F₁.counit = F₂.counit) : F₁ = F₂ := by
  cases F₁ with
  | mk ε₁ c₁ hc₁ hl₁ hr₁ =>
    cases F₂ with
    | mk ε₂ c₂ hc₂ hl₂ hr₂ =>
      dsimp at h
      subst h
      have hcas : c₁ = c₂ :=
        (SymmetricFrobeniusAlgebra.casimirElem_unique_left
          ⟨ε₁, c₂, hc₂, hl₂, hr₂⟩ hl₁)
      subst hcas
      rfl

end CoreTheory

/-! ### Section 3: Frobenius comultiplication, coassociativity, and `Coalgebra.IsFrobenius` -/

section Comultiplication

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
variable (F : SymmetricFrobeniusAlgebra R A)

/-- The **Frobenius comultiplication** `Δ : A →ₗ[R] A ⊗[R] A` defined by
`Δ(x) = leftAct x F.casimirElem = rightAct x F.casimirElem`. -/
def frobComul : A →ₗ[R] A ⊗[R] A :=
  leftActMap F.casimirElem

@[simp]
theorem frobComul_apply (x : A) :
    F.frobComul x = leftAct (R := R) x F.casimirElem :=
  rfl

theorem frobComul_eq_rightAct (x : A) :
    F.frobComul x = rightAct (R := R) x F.casimirElem :=
  F.leftAct_casimirElem_eq_rightAct x

theorem frobComul_eq_rightActMap :
    F.frobComul = rightActMap F.casimirElem :=
  LinearMap.ext F.frobComul_eq_rightAct

theorem frobComul_one : F.frobComul 1 = F.casimirElem := by
  simp

/-- Left bimodule equivariance of `frobComul`: `Δ(x * y) = leftAct x (Δ y)`. -/
theorem frobComul_mul_left (x y : A) :
    F.frobComul (x * y) = leftAct (R := R) x (F.frobComul y) := by
  simp [leftAct_mul]

/-- Right bimodule equivariance of `frobComul`: `Δ(x * y) = rightAct y (Δ x)`. -/
theorem frobComul_mul_right (x y : A) :
    F.frobComul (x * y) = rightAct (R := R) y (F.frobComul x) := by
  rw [frobComul_eq_rightAct, frobComul_eq_rightAct, rightAct_mul]

/-- Left counitality in contraction form: `(ε ⊗ id)(Δ x) = x`. -/
theorem leftContract_frobComul (x : A) :
    leftContract F.counit (F.frobComul x) = x :=
  F.leftContract_leftAct_casimir x

/-- Right counitality in contraction form: `(id ⊗ ε)(Δ x) = x`. -/
theorem rightContract_frobComul (x : A) :
    rightContract F.counit (F.frobComul x) = x := by
  rw [frobComul_eq_rightAct]
  exact F.rightContract_rightAct_casimir x

/-- Left counitality in Mathlib `Coalgebra` form: `(ε ⊗ id) ∘ Δ = (1 ⊗ ·)`. -/
theorem rTensor_counit_comp_frobComul :
    F.counit.rTensor A ∘ₗ F.frobComul = TensorProduct.mk R R A 1 := by
  ext x
  have h := congrArg (TensorProduct.lid R A).symm (F.leftContract_frobComul x)
  simpa [leftContract] using h

/-- Right counitality in Mathlib `Coalgebra` form: `(id ⊗ ε) ∘ Δ = (· ⊗ 1)`. -/
theorem lTensor_counit_comp_frobComul :
    F.counit.lTensor A ∘ₗ F.frobComul = (TensorProduct.mk R A R).flip 1 := by
  ext x
  have h := congrArg (TensorProduct.rid R A).symm (F.rightContract_frobComul x)
  simpa [rightContract] using h

/-- Helper tensor identity underlying coassociativity of `frobComul`. -/
private theorem assoc_rTensor_rightActMap (z w : A ⊗[R] A) :
    TensorProduct.assoc R A A A (LinearMap.rTensor A (rightActMap z) w) =
      (LinearMap.lTensor A (leftActMap w)) z := by
  induction z using TensorProduct.inductionOn with
  | tmul u v =>
    induction w using TensorProduct.inductionOn with
    | tmul a b => simp
    | add w₁ w₂ h₁ h₂ =>
      have hadd : leftActMap (w₁ + w₂) = leftActMap w₁ + leftActMap w₂ := by
        ext x; simp
      simp [hadd, h₁, h₂]
  | add z₁ z₂ h₁ h₂ =>
    have hadd : rightActMap (z₁ + z₂) = rightActMap z₁ + rightActMap z₂ := by
      ext x; simp
    have hr : LinearMap.rTensor A (rightActMap z₁ + rightActMap z₂) w =
        LinearMap.rTensor A (rightActMap z₁) w +
          LinearMap.rTensor A (rightActMap z₂) w := by
      clear h₁ h₂
      induction w using TensorProduct.inductionOn with
      | tmul a b => simp
      | add w₁ w₂ hw₁ hw₂ => rw [map_add, hw₁, hw₂, map_add, map_add]; abel
    rw [hadd, hr, map_add, h₁, h₂, map_add]

/-- **Coassociativity of `frobComul` on `1` (the Casimir element)**. -/
theorem frobComul_coassoc_casimir :
    TensorProduct.assoc R A A A (F.frobComul.rTensor A F.casimirElem) =
      F.frobComul.lTensor A F.casimirElem := by
  rw [show F.frobComul.rTensor A = (rightActMap F.casimirElem).rTensor A by
    rw [F.frobComul_eq_rightActMap]]
  exact assoc_rTensor_rightActMap F.casimirElem F.casimirElem

/-- **Coassociativity of `frobComul`** on every element `x : A`. -/
theorem frobComul_coassoc_apply (x : A) :
    TensorProduct.assoc R A A A (F.frobComul.rTensor A (F.frobComul x)) =
      F.frobComul.lTensor A (F.frobComul x) := by
  have h1 : ∀ w : A ⊗[R] A,
      TensorProduct.assoc R A A A (F.frobComul.rTensor A (rightAct (R := R) x w)) =
        LinearMap.lTensor A (rightAct (R := R) x)
          (TensorProduct.assoc R A A A (F.frobComul.rTensor A w)) := by
    intro w
    induction w using TensorProduct.inductionOn with
    | tmul a b =>
      change TensorProduct.assoc R A A A (F.frobComul a ⊗ₜ[R] (b * x)) =
        LinearMap.lTensor A (rightAct (R := R) x)
          (TensorProduct.assoc R A A A (F.frobComul a ⊗ₜ[R] b))
      generalize F.frobComul a = t
      induction t using TensorProduct.inductionOn with
      | tmul p q => simp
      | add t₁ t₂ ht₁ ht₂ => simp [TensorProduct.add_tmul, ht₁, ht₂]
    | add w₁ w₂ h₁ h₂ => simp [h₁, h₂]
  have h2 : ∀ w : A ⊗[R] A,
      F.frobComul.lTensor A (rightAct (R := R) x w) =
        LinearMap.lTensor A (rightAct (R := R) x) (F.frobComul.lTensor A w) := by
    intro w
    induction w using TensorProduct.inductionOn with
    | tmul a b => simp [F.frobComul_mul_right]
    | add w₁ w₂ h₁ h₂ => simp [h₁, h₂]
  rw [F.frobComul_eq_rightAct, h1, F.frobComul_coassoc_casimir, h2]

/-- **Coassociativity of `frobComul`** as an equality of linear maps. -/
theorem frobComul_coassoc :
    (TensorProduct.assoc R A A A).toLinearMap ∘ₗ F.frobComul.rTensor A ∘ₗ F.frobComul =
      F.frobComul.lTensor A ∘ₗ F.frobComul :=
  LinearMap.ext F.frobComul_coassoc_apply

/-- **Left Frobenius equation**:
`(id ⊗ m) ∘ α ∘ (Δ ⊗ id) = Δ ∘ m`. -/
theorem leftFrobenius :
    LinearMap.lTensor A (LinearMap.mul' R A) ∘ₗ (TensorProduct.assoc R A A A).toLinearMap ∘ₗ
        F.frobComul.rTensor A =
      F.frobComul ∘ₗ LinearMap.mul' R A := by
  refine TensorProduct.ext' fun x y => ?_
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearMap.rTensor_tmul,
    LinearMap.mul'_apply]
  have hstep : ∀ z : A ⊗[R] A,
      LinearMap.lTensor A (LinearMap.mul' R A)
          (TensorProduct.assoc R A A A (z ⊗ₜ[R] y)) =
        rightAct (R := R) y z := by
    intro z
    induction z using TensorProduct.inductionOn with
    | tmul u v => simp
    | add z₁ z₂ h₁ h₂ => simp [TensorProduct.add_tmul, h₁, h₂]
  rw [hstep, F.frobComul_mul_right]

/-- **Right Frobenius equation**:
`(m ⊗ id) ∘ α⁻¹ ∘ (id ⊗ Δ) = Δ ∘ m`. -/
theorem rightFrobenius :
    LinearMap.rTensor A (LinearMap.mul' R A) ∘ₗ
        (TensorProduct.assoc R A A A).symm.toLinearMap ∘ₗ F.frobComul.lTensor A =
      F.frobComul ∘ₗ LinearMap.mul' R A := by
  refine TensorProduct.ext' fun x y => ?_
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearMap.lTensor_tmul,
    LinearMap.mul'_apply]
  have hstep : ∀ z : A ⊗[R] A,
      LinearMap.rTensor A (LinearMap.mul' R A)
          ((TensorProduct.assoc R A A A).symm (x ⊗ₜ[R] z)) =
        leftAct (R := R) x z := by
    intro z
    induction z using TensorProduct.inductionOn with
    | tmul u v => simp
    | add z₁ z₂ h₁ h₂ => simp [TensorProduct.tmul_add, h₁, h₂]
  rw [hstep, F.frobComul_mul_left]

/-- **Combined Frobenius equation**: `(id ⊗ m) ∘ α ∘ (Δ ⊗ id) = (m ⊗ id) ∘ α⁻¹ ∘ (id ⊗ Δ)`. -/
theorem leftFrobenius_eq_rightFrobenius :
    LinearMap.lTensor A (LinearMap.mul' R A) ∘ₗ (TensorProduct.assoc R A A A).toLinearMap ∘ₗ
        F.frobComul.rTensor A =
      LinearMap.rTensor A (LinearMap.mul' R A) ∘ₗ
        (TensorProduct.assoc R A A A).symm.toLinearMap ∘ₗ F.frobComul.lTensor A := by
  rw [F.leftFrobenius, F.rightFrobenius]

/-- The Mathlib `Coalgebra R A` structure induced by a `SymmetricFrobeniusAlgebra R A`.
Exposed as a `def` rather than a global `instance` to avoid coalgebra diamond issues. -/
@[instance_reducible]
def toCoalgebra : Coalgebra R A where
  comul := F.frobComul
  counit := F.counit
  coassoc := F.frobComul_coassoc
  rTensor_counit_comp_comul := F.rTensor_counit_comp_frobComul
  lTensor_counit_comp_comul := F.lTensor_counit_comp_frobComul

/-- Bridge to Mathlib's `Coalgebra.IsFrobenius`: the induced coalgebra satisfies the Frobenius
equations. -/
theorem isFrobenius_toCoalgebra :
    @Coalgebra.IsFrobenius R A _ _ _ _ _ F.toCoalgebra.toCoalgebraStruct := by
  let _ : Coalgebra R A := F.toCoalgebra
  exact ⟨F.leftFrobenius_eq_rightFrobenius⟩

/-- Every symmetric Frobenius `R`-algebra is a finitely generated `R`-module. -/
theorem finite_of_symmetricFrobenius (F : SymmetricFrobeniusAlgebra R A) : Module.Finite R A := by
  let _ : Coalgebra R A := F.toCoalgebra
  have _ : Coalgebra.IsFrobenius R A := F.isFrobenius_toCoalgebra
  infer_instance

/-- Every symmetric Frobenius `R`-algebra is a projective `R`-module. -/
theorem projective_of_symmetricFrobenius (F : SymmetricFrobeniusAlgebra R A) :
    Module.Projective R A := by
  let _ : Coalgebra R A := F.toCoalgebra
  have _ : Coalgebra.IsFrobenius R A := F.isFrobenius_toCoalgebra
  infer_instance

end Comultiplication

section CommComultiplication

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
variable (F : SymmetricFrobeniusAlgebra R A)

/-- For a commutative symmetric Frobenius algebra `A`, the Frobenius comultiplication is
cocommutative: `comm (Δ x) = Δ x`. -/
theorem comm_frobComul (x : A) :
    TensorProduct.comm R A A (F.frobComul x) = F.frobComul x := by
  have hstep : ∀ z : A ⊗[R] A,
      TensorProduct.comm R A A (leftAct (R := R) x z) =
        rightAct (R := R) x (TensorProduct.comm R A A z) := by
    intro z
    induction z using TensorProduct.inductionOn with
    | tmul u v => simp [mul_comm]
    | add z₁ z₂ h₁ h₂ => simp [h₁, h₂]
  calc
    TensorProduct.comm R A A (F.frobComul x)
        = rightAct (R := R) x (TensorProduct.comm R A A F.casimirElem) := hstep F.casimirElem
    _ = rightAct (R := R) x F.casimirElem := by rw [F.comm_casimirElem]
    _ = F.frobComul x := (F.frobComul_eq_rightAct x).symm

end CommComultiplication

/-! ### Section 4: Frobenius reciprocity and `A`-module self-duality -/

section FrobeniusReciprocity

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]

/-- Auxiliary `R`-bilinear pairing `(u, v) ↦ (m ↦ ψ (v • m) • u)` lifted to `A ⊗[R] A`,
used to invert post-composition with the Frobenius counit. -/
def reciprocityLift {M : Type*} [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower R A M]
    (ψ : M →ₗ[R] R) : A ⊗[R] A →ₗ[R] (M →ₗ[R] A) :=
  TensorProduct.lift
    { toFun := fun u =>
        { toFun := fun v =>
            { toFun := fun m => ψ (v • m) • u
              map_add' := fun m₁ m₂ => by simp [smul_add, add_smul]
              map_smul' := fun r m => by
                have hsm : v • (r • m) = r • (v • m) := by
                  rw [← algebraMap_smul A r m, ← mul_smul, ← Algebra.commutes, mul_smul,
                    algebraMap_smul]
                simp only [RingHom.id_apply, hsm, map_smul, smul_eq_mul]
                exact mul_smul r (ψ (v • m)) u }
          map_add' := fun v₁ v₂ => by ext m; simp [add_smul]
          map_smul' := fun r v => by
            ext m
            simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply,
              smul_assoc, map_smul, smul_eq_mul]
            exact mul_smul r (ψ (v • m)) u }
      map_add' := fun u₁ u₂ => by ext v m; simp [smul_add]
      map_smul' := fun r u => by
        ext v m
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply]
        exact smul_comm (ψ (v • m)) r u }

@[simp]
theorem reciprocityLift_tmul {M : Type*} [AddCommGroup M] [Module R M] [Module A M]
    [IsScalarTower R A M] (ψ : M →ₗ[R] R) (u v : A) (m : M) :
    reciprocityLift (R := R) ψ (u ⊗ₜ[R] v) m = ψ (v • m) • u :=
  rfl

theorem reciprocityLift_rightAct {M : Type*} [AddCommGroup M] [Module R M] [Module A M]
    [IsScalarTower R A M] (ψ : M →ₗ[R] R) (a : A) (w : A ⊗[R] A) (m : M) :
    reciprocityLift (R := R) ψ (rightAct (R := R) a w) m =
      reciprocityLift (R := R) ψ w (a • m) := by
  induction w using TensorProduct.inductionOn with
  | tmul u v =>
    rw [rightAct_tmul, reciprocityLift_tmul, reciprocityLift_tmul, mul_smul]
  | add w₁ w₂ h₁ h₂ => simp [h₁, h₂]

theorem reciprocityLift_leftAct {M : Type*} [AddCommGroup M] [Module R M] [Module A M]
    [IsScalarTower R A M] (ψ : M →ₗ[R] R) (a : A) (w : A ⊗[R] A) (m : M) :
    reciprocityLift (R := R) ψ (leftAct (R := R) a w) m =
      a * reciprocityLift (R := R) ψ w m := by
  induction w using TensorProduct.inductionOn with
  | tmul u v =>
    rw [leftAct_tmul, reciprocityLift_tmul, reciprocityLift_tmul, mul_smul_comm]
  | add w₁ w₂ h₁ h₂ => simp [h₁, h₂, mul_add]

variable (F : SymmetricFrobeniusAlgebra R A)

/-- Given an `R`-linear functional `ψ : M →ₗ[R] R` on a left `A`-module `M`, its Frobenius
reciprocity lift `M →ₗ[A] A` defined via the Casimir element. -/
def frobeniusLift {M : Type*} [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower R A M]
    (ψ : M →ₗ[R] R) : M →ₗ[A] A where
  toFun m := reciprocityLift (R := R) ψ F.casimirElem m
  map_add' m₁ m₂ := map_add (reciprocityLift (R := R) ψ F.casimirElem) m₁ m₂
  map_smul' a m := by
    simp only [RingHom.id_apply, smul_eq_mul]
    rw [← reciprocityLift_rightAct, ← F.leftAct_casimirElem_eq_rightAct, reciprocityLift_leftAct]

@[simp]
theorem frobeniusLift_apply {M : Type*} [AddCommGroup M] [Module R M] [Module A M]
    [IsScalarTower R A M] (ψ : M →ₗ[R] R) (m : M) :
    F.frobeniusLift ψ m = reciprocityLift (R := R) ψ F.casimirElem m :=
  rfl

/-- **Frobenius reciprocity**: for any left `A`-module `M`, post-composition with `F.counit`
yields a natural `R`-linear isomorphism `Hom_A(M, A) ≃ₗ[R] Hom_R(M, R)`. -/
def frobeniusReciprocityEquiv (M : Type*) [AddCommGroup M] [Module R M] [Module A M]
    [IsScalarTower R A M] : (M →ₗ[A] A) ≃ₗ[R] (M →ₗ[R] R) where
  toFun φ := F.counit ∘ₗ φ.restrictScalars R
  map_add' φ₁ φ₂ := by ext m; simp
  map_smul' r φ := by ext m; simp
  invFun ψ := F.frobeniusLift ψ
  left_inv φ := by
    ext m
    change reciprocityLift (R := R) (F.counit ∘ₗ φ.restrictScalars R) F.casimirElem m = φ m
    have hstep : ∀ z : A ⊗[R] A,
        reciprocityLift (R := R) (F.counit ∘ₗ φ.restrictScalars R) z m =
          rightContract F.counit (rightAct (R := R) (φ m) z) := by
      intro z
      induction z using TensorProduct.inductionOn with
      | tmul u v =>
        simp only [reciprocityLift_tmul, LinearMap.comp_apply, LinearMap.coe_restrictScalars,
          rightAct_tmul, rightContract_tmul]
        rw [map_smul, smul_eq_mul]
      | add z₁ z₂ h₁ h₂ => simp [h₁, h₂]
    rw [hstep, F.rightContract_rightAct_casimir]
  right_inv ψ := by
    ext m
    change F.counit (reciprocityLift (R := R) ψ F.casimirElem m) = ψ m
    have hstep : ∀ z : A ⊗[R] A,
        F.counit (reciprocityLift (R := R) ψ z m) =
          ψ (leftContract F.counit z • m) := by
      intro z
      induction z using TensorProduct.inductionOn with
      | tmul u v =>
        rw [reciprocityLift_tmul, leftContract_tmul, map_smul, smul_eq_mul, mul_comm,
          ← smul_eq_mul, ← map_smul, smul_assoc]
      | add z₁ z₂ h₁ h₂ => simp [h₁, h₂, add_smul]
    rw [hstep, F.leftContract_casimir, one_smul]

@[simp]
theorem frobeniusReciprocityEquiv_apply {M : Type*} [AddCommGroup M] [Module R M] [Module A M]
    [IsScalarTower R A M] (φ : M →ₗ[A] A) (m : M) :
    F.frobeniusReciprocityEquiv M φ m = F.counit (φ m) :=
  rfl

@[simp]
theorem frobeniusReciprocityEquiv_symm_apply {M : Type*} [AddCommGroup M] [Module R M]
    [Module A M] [IsScalarTower R A M] (ψ : M →ₗ[R] R) :
    (F.frobeniusReciprocityEquiv M).symm ψ = F.frobeniusLift ψ :=
  rfl

/-- Naturality of Frobenius reciprocity with respect to `A`-linear maps `f : M →ₗ[A] N`. -/
theorem frobeniusReciprocityEquiv_natural {M N : Type*} [AddCommGroup M] [Module R M]
    [Module A M] [IsScalarTower R A M] [AddCommGroup N] [Module R N] [Module A N]
    [IsScalarTower R A N] (f : M →ₗ[A] N) (φ : N →ₗ[A] A) :
    F.frobeniusReciprocityEquiv M (φ ∘ₗ f) =
      (F.frobeniusReciprocityEquiv N φ) ∘ₗ f.restrictScalars R := by
  ext m
  simp

/-- The contragredient left `A`-module structure on `Module.Dual R A`, with scalar action
`(a • f)(x) = f(x * a)`. -/
@[ext]
structure FrobDual (R A : Type*) [CommRing R] [Ring A] [Algebra R A] where
  /-- The underlying `R`-linear functional on `A`. -/
  toDual : Module.Dual R A

instance instAddCommGroupFrobDual : AddCommGroup (FrobDual R A) where
  add f g := ⟨f.toDual + g.toDual⟩
  zero := ⟨0⟩
  neg f := ⟨-f.toDual⟩
  sub f g := ⟨f.toDual - g.toDual⟩
  nsmul n f := ⟨n • f.toDual⟩
  zsmul n f := ⟨n • f.toDual⟩
  add_assoc f g h := by ext x; exact add_assoc _ _ _
  zero_add f := by ext x; exact zero_add _
  add_zero f := by ext x; exact add_zero _
  neg_add_cancel f := by ext x; exact neg_add_cancel _
  add_comm f g := by ext x; exact add_comm _ _
  sub_eq_add_neg f g := by ext x; exact sub_eq_add_neg _ _
  nsmul_zero f := FrobDual.ext (zero_nsmul f.toDual)
  nsmul_succ n f := FrobDual.ext (succ_nsmul f.toDual n)
  zsmul_zero' f := FrobDual.ext (zero_zsmul f.toDual)
  zsmul_succ' n f := FrobDual.ext (SubNegMonoid.zsmul_succ' n f.toDual)
  zsmul_neg' n f := FrobDual.ext (SubNegMonoid.zsmul_neg' n f.toDual)

@[simp]
theorem FrobDual.toDual_add (f g : FrobDual R A) : (f + g).toDual = f.toDual + g.toDual :=
  rfl

@[simp]
theorem FrobDual.toDual_zero : (0 : FrobDual R A).toDual = 0 :=
  rfl

instance instModuleRFrobDual : Module R (FrobDual R A) where
  smul r f := ⟨r • f.toDual⟩
  one_smul f := by ext x; exact one_mul _
  mul_smul r s f := by ext x; exact mul_assoc _ _ _
  smul_zero r := by ext x; exact mul_zero _
  smul_add r f g := by ext x; exact mul_add _ _ _
  add_smul r s f := by ext x; exact add_mul _ _ _
  zero_smul f := by ext x; exact zero_mul _

@[simp]
theorem FrobDual.toDual_smul_R (r : R) (f : FrobDual R A) : (r • f).toDual = r • f.toDual :=
  rfl

/-- Left `A`-action on `FrobDual R A` via `(a • f)(x) = f(x * a)`. -/
instance instModuleAFrobDual : Module A (FrobDual R A) where
  smul a f := ⟨f.toDual ∘ₗ LinearMap.mulRight R a⟩
  one_smul f := by ext x; change f.toDual (x * 1) = f.toDual x; simp
  mul_smul a b f := by
    ext x; change f.toDual (x * (a * b)) = f.toDual ((x * a) * b); rw [mul_assoc]
  smul_zero a := by ext x; change (0 : Module.Dual R A) (x * a) = 0; simp
  smul_add a f g := by
    ext x; change (f.toDual + g.toDual) (x * a) = f.toDual (x * a) + g.toDual (x * a); rfl
  add_smul a b f := by
    ext x; change f.toDual (x * (a + b)) = f.toDual (x * a) + f.toDual (x * b)
    rw [mul_add, map_add]
  zero_smul f := by ext x; change f.toDual (x * 0) = 0; simp

@[simp]
theorem FrobDual.toDual_smul_A (a : A) (f : FrobDual R A) (x : A) :
    (a • f).toDual x = f.toDual (x * a) :=
  rfl

instance instIsScalarTowerFrobDual : IsScalarTower R A (FrobDual R A) where
  smul_assoc r a f := by
    ext x
    simp only [FrobDual.toDual_smul_A, FrobDual.toDual_smul_R, LinearMap.smul_apply]
    rw [mul_smul_comm, map_smul]

/-- **Self-duality of a symmetric Frobenius algebra as a left `A`-module**:
`a ↦ (x ↦ ε(x * a))` is an isomorphism of left `A`-modules `A ≃ₗ[A] FrobDual R A`. -/
def selfDualAlgLinearEquiv : A ≃ₗ[A] FrobDual R A where
  toFun a := ⟨F.frobPairing.flip a⟩
  map_add' a b := by ext x; simp
  map_smul' a b := by
    ext x
    simp only [FrobDual.toDual_smul_A, RingHom.id_apply, smul_eq_mul, LinearMap.flip_apply,
      frobPairing_apply]
    rw [mul_assoc]
  invFun f := F.selfDualEquiv.symm f.toDual
  left_inv a := by
    have hflip : F.frobPairing.flip a = F.selfDualEquiv a := by
      ext x; exact F.counit_mul_comm x a
    change F.selfDualEquiv.symm (F.frobPairing.flip a) = a
    rw [hflip]
    exact F.selfDualEquiv.symm_apply_apply a
  right_inv f := by
    ext x
    have hflip : F.frobPairing.flip (F.selfDualEquiv.symm f.toDual) =
        F.selfDualEquiv (F.selfDualEquiv.symm f.toDual) := by
      ext y; exact F.counit_mul_comm y _
    change F.frobPairing.flip (F.selfDualEquiv.symm f.toDual) x = f.toDual x
    rw [hflip, F.selfDualEquiv.apply_symm_apply]

@[simp]
theorem selfDualAlgLinearEquiv_apply (a x : A) :
    (F.selfDualAlgLinearEquiv a).toDual x = F.counit (x * a) :=
  rfl

end FrobeniusReciprocity

/-! ### Section 5: Handle element, 2D TQFT genus evaluation, and Frobenius isomorphisms -/

section HandleAndGenus

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
variable (F : SymmetricFrobeniusAlgebra R A)

/-- The **handle element** `h = m(Δ(1)) = m(casimirElem) ∈ A` of a symmetric Frobenius algebra,
corresponding to attaching a handle (punctured torus) in the associated 2D TQFT. -/
def handleElem : A :=
  LinearMap.mul' R A F.casimirElem

theorem handleElem_eq_mul'_frobComul_one :
    F.handleElem = LinearMap.mul' R A (F.frobComul 1) := by
  simp [handleElem]

/-- The handle operator `m ∘ Δ` is right multiplication by `F.handleElem`. -/
theorem mul'_frobComul (x : A) :
    LinearMap.mul' R A (F.frobComul x) = x * F.handleElem := by
  rw [frobComul_apply, mul'_leftAct, handleElem]

/-- The handle operator `m ∘ Δ` is also left multiplication by `F.handleElem`. -/
theorem mul'_frobComul_right (x : A) :
    LinearMap.mul' R A (F.frobComul x) = F.handleElem * x := by
  rw [frobComul_eq_rightAct, mul'_rightAct, handleElem]

/-- **Centrality of the handle element**: `F.handleElem` commutes with every element of `A`. -/
theorem handleElem_commute (x : A) : Commute F.handleElem x := by
  change F.handleElem * x = x * F.handleElem
  rw [← F.mul'_frobComul_right, F.mul'_frobComul]

/-- `F.handleElem` lies in the center `Subalgebra.center R A`. -/
theorem handleElem_mem_center : F.handleElem ∈ Subalgebra.center R A := by
  rw [Subalgebra.mem_center_iff]
  intro x
  exact (F.handleElem_commute x).symm

/-- Explicit formula for `handleElem` from a dual coordinate system. -/
theorem handleElem_ofDualCoords {ι : Type*} (s : Finset ι) (u v : ι → A) (ε : A →ₗ[R] R)
    (hcomm hleft hright) :
    (ofDualCoords s u v ε hcomm hleft hright).handleElem = ∑ i ∈ s, u i * v i := by
  simp [handleElem, map_sum]

/-- Explicit formula for `handleElem` from a dual basis. -/
theorem handleElem_eq_sum_of_dualBasis {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι R A) (bDual : ι → A)
    (hdual : ∀ i j : ι, F.counit (b i * bDual j) = if i = j then 1 else 0) :
    F.handleElem = ∑ i : ι, bDual i * b i := by
  rw [handleElem, F.casimirElem_eq_sum_of_dualBasis b bDual hdual, map_sum]
  simp

/-- The **punctured genus-`g` surface operator** `A →ₗ[R] A`, acting as multiplication by
`F.handleElem ^ g` (equivalently `(m ∘ Δ) ^ g`). -/
def surfaceOp (g : ℕ) : A →ₗ[R] A :=
  LinearMap.mulLeft R (F.handleElem ^ g)

@[simp]
theorem surfaceOp_apply (g : ℕ) (x : A) :
    F.surfaceOp g x = F.handleElem ^ g * x :=
  rfl

theorem surfaceOp_apply_right (g : ℕ) (x : A) :
    F.surfaceOp g x = x * F.handleElem ^ g := by
  rw [surfaceOp_apply, ((F.handleElem_commute x).pow_left g).eq]

@[simp]
theorem surfaceOp_zero : F.surfaceOp 0 = LinearMap.id := by
  ext x; simp

theorem surfaceOp_one : F.surfaceOp 1 = LinearMap.mul' R A ∘ₗ F.frobComul := by
  ext x
  simp only [surfaceOp_apply, pow_one, LinearMap.comp_apply, F.mul'_frobComul_right]

/-- Handle-gluing law for punctured surface operators: gluing genus `g₁` and genus `g₂` surfaces
gives genus `g₁ + g₂`. -/
theorem surfaceOp_add (g₁ g₂ : ℕ) :
    F.surfaceOp (g₁ + g₂) = F.surfaceOp g₁ ∘ₗ F.surfaceOp g₂ := by
  ext x
  simp [pow_add, mul_assoc]

theorem surfaceOp_succ (g : ℕ) :
    F.surfaceOp (g + 1) = F.surfaceOp 1 ∘ₗ F.surfaceOp g := by
  rw [add_comm, F.surfaceOp_add]

theorem surfaceOp_eq_pow (g : ℕ) :
    F.surfaceOp g = (F.surfaceOp 1) ^ g := by
  induction g with
  | zero => rw [surfaceOp_zero, pow_zero]; rfl
  | succ g ih =>
    rw [F.surfaceOp_succ, ih, pow_succ', Module.End.mul_eq_comp]

theorem surfaceOp_mul_left (g : ℕ) (x y : A) :
    F.surfaceOp g (x * y) = x * F.surfaceOp g y := by
  rw [surfaceOp_apply, surfaceOp_apply, ← mul_assoc,
    ((F.handleElem_commute x).pow_left g).eq, mul_assoc]

theorem surfaceOp_mul_right (g : ℕ) (x y : A) :
    F.surfaceOp g (x * y) = F.surfaceOp g x * y := by
  simp [mul_assoc]

theorem frobComul_surfaceOp (g : ℕ) (x : A) :
    F.frobComul (F.surfaceOp g x) = leftAct (R := R) (F.handleElem ^ g) (F.frobComul x) := by
  rw [surfaceOp_apply, F.frobComul_mul_left]

/-- The **closed genus-`g` 2D TQFT invariant** `Z(Σ_g) = ε(handleElem ^ g) ∈ R`. -/
def genusEval (g : ℕ) : R :=
  F.counit (F.handleElem ^ g)

@[simp]
theorem genusEval_zero : F.genusEval 0 = F.counit 1 := by
  simp [genusEval]

@[simp]
theorem genusEval_one : F.genusEval 1 = F.counit F.handleElem := by
  simp [genusEval]

theorem genusEval_eq_counit_surfaceOp (g : ℕ) :
    F.genusEval g = F.counit (F.surfaceOp g 1) := by
  simp [genusEval]

/-- Gluing two punctured surfaces of genera `g₁` and `g₂` along their boundary circle yields
`Z(Σ_{g₁ + g₂}) = β(surfaceOp g₁ 1, surfaceOp g₂ 1)`. -/
theorem genusEval_add_eq_pairing (g₁ g₂ : ℕ) :
    F.genusEval (g₁ + g₂) = F.frobPairing (F.surfaceOp g₁ 1) (F.surfaceOp g₂ 1) := by
  simp [genusEval, pow_add]

/-- **Torus invariant equals free rank**: for any symmetric Frobenius algebra possessing a finite
`R`-basis `b : Module.Basis ι R A` with a biorthogonal dual family, the genus-1 invariant
`Z(T²) = ε(handleElem)` equals `(Fintype.card ι : R)`. -/
theorem genusEval_one_eq_card_of_dualBasis {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι R A) (bDual : ι → A)
    (hdual : ∀ i j : ι, F.counit (b i * bDual j) = if i = j then 1 else 0) :
    F.genusEval 1 = (Fintype.card ι : R) := by
  rw [genusEval_one, F.handleElem_eq_sum_of_dualBasis b bDual hdual, map_sum]
  calc
    ∑ i : ι, F.counit (bDual i * b i)
        = ∑ i : ι, F.counit (b i * bDual i) := by
          congr 1; ext i; exact F.counit_mul_comm _ _
    _ = ∑ _i : ι, (1 : R) := by
          congr 1; ext i; simp [hdual i i]
    _ = (Fintype.card ι : R) := by simp

end HandleAndGenus

end SymmetricFrobeniusAlgebra

/-- An isomorphism of symmetric Frobenius algebras over `R`: an `R`-algebra isomorphism
`A ≃ₐ[R] B` intertwining the Frobenius counits. As shown below, this automatically preserves
the Casimir element, comultiplication, handle element, surface operators, and all 2D TQFT
genus evaluations. -/
structure FrobeniusAlgEquiv {R A B : Type*} [CommRing R] [Ring A] [Algebra R A]
    [Ring B] [Algebra R B]
    (F₁ : SymmetricFrobeniusAlgebra R A) (F₂ : SymmetricFrobeniusAlgebra R B)
    extends A ≃ₐ[R] B where
  /-- Compatibility with the Frobenius counit. -/
  counit_map : ∀ x : A, F₂.counit (toAlgEquiv x) = F₁.counit x

namespace FrobeniusAlgEquiv

variable {R A B C : Type*} [CommRing R] [Ring A] [Algebra R A]
  [Ring B] [Algebra R B] [Ring C] [Algebra R C]

/-- Reflexivity of `FrobeniusAlgEquiv`. -/
def refl (F : SymmetricFrobeniusAlgebra R A) : FrobeniusAlgEquiv F F where
  toAlgEquiv := AlgEquiv.refl
  counit_map _ := rfl

/-- Symmetry of `FrobeniusAlgEquiv`. -/
def symm {F₁ : SymmetricFrobeniusAlgebra R A} {F₂ : SymmetricFrobeniusAlgebra R B}
    (e : FrobeniusAlgEquiv F₁ F₂) : FrobeniusAlgEquiv F₂ F₁ where
  toAlgEquiv := e.toAlgEquiv.symm
  counit_map y := by
    have h := e.counit_map (e.toAlgEquiv.symm y)
    simpa using h.symm

/-- Transitivity of `FrobeniusAlgEquiv`. -/
def trans {F₁ : SymmetricFrobeniusAlgebra R A} {F₂ : SymmetricFrobeniusAlgebra R B}
    {F₃ : SymmetricFrobeniusAlgebra R C}
    (e₁ : FrobeniusAlgEquiv F₁ F₂) (e₂ : FrobeniusAlgEquiv F₂ F₃) :
    FrobeniusAlgEquiv F₁ F₃ where
  toAlgEquiv := e₁.toAlgEquiv.trans e₂.toAlgEquiv
  counit_map x := by
    change F₃.counit (e₂.toAlgEquiv (e₁.toAlgEquiv x)) = F₁.counit x
    rw [e₂.counit_map, e₁.counit_map]

variable {F₁ : SymmetricFrobeniusAlgebra R A} {F₂ : SymmetricFrobeniusAlgebra R B}

/-- A Frobenius algebra isomorphism preserves the Casimir element. -/
theorem map_casimirElem (e : FrobeniusAlgEquiv F₁ F₂) :
    TensorProduct.map e.toAlgEquiv.toLinearMap e.toAlgEquiv.toLinearMap F₁.casimirElem =
      F₂.casimirElem := by
  apply F₂.casimirElem_unique_left
  intro y
  have hstep : ∀ z : A ⊗[R] A,
      leftContract F₂.counit
          (leftAct (R := R) y
            (TensorProduct.map e.toAlgEquiv.toLinearMap e.toAlgEquiv.toLinearMap z)) =
        e.toAlgEquiv (leftContract F₁.counit (leftAct (R := R) (e.toAlgEquiv.symm y) z)) := by
    intro z
    induction z using TensorProduct.inductionOn with
    | tmul u v =>
      simp only [TensorProduct.map_tmul, AlgEquiv.toLinearMap_apply, leftAct_tmul,
        leftContract_tmul, map_smul]
      have hmul : y * e.toAlgEquiv u = e.toAlgEquiv (e.toAlgEquiv.symm y * u) := by
        simp [map_mul]
      rw [hmul, e.counit_map]
    | add z₁ z₂ h₁ h₂ => simp [h₁, h₂]
  rw [hstep, F₁.leftContract_leftAct_casimir, AlgEquiv.apply_symm_apply]

/-- A Frobenius algebra isomorphism intertwines the Frobenius comultiplications. -/
theorem map_frobComul (e : FrobeniusAlgEquiv F₁ F₂) (x : A) :
    F₂.frobComul (e.toAlgEquiv x) =
      TensorProduct.map e.toAlgEquiv.toLinearMap e.toAlgEquiv.toLinearMap (F₁.frobComul x) := by
  rw [SymmetricFrobeniusAlgebra.frobComul_apply, ← e.map_casimirElem]
  have hstep : ∀ z : A ⊗[R] A,
      leftAct (R := R) (e.toAlgEquiv x)
          (TensorProduct.map e.toAlgEquiv.toLinearMap e.toAlgEquiv.toLinearMap z) =
        TensorProduct.map e.toAlgEquiv.toLinearMap e.toAlgEquiv.toLinearMap
          (leftAct (R := R) x z) := by
    intro z
    induction z using TensorProduct.inductionOn with
    | tmul u v => simp [map_mul]
    | add z₁ z₂ h₁ h₂ => simp [h₁, h₂]
  exact hstep F₁.casimirElem

/-- A Frobenius algebra isomorphism sends `F₁.handleElem` to `F₂.handleElem`. -/
theorem map_handleElem (e : FrobeniusAlgEquiv F₁ F₂) :
    e.toAlgEquiv F₁.handleElem = F₂.handleElem := by
  rw [SymmetricFrobeniusAlgebra.handleElem, SymmetricFrobeniusAlgebra.handleElem,
    ← e.map_casimirElem]
  have hstep : ∀ z : A ⊗[R] A,
      e.toAlgEquiv (LinearMap.mul' R A z) =
        LinearMap.mul' R B
          (TensorProduct.map e.toAlgEquiv.toLinearMap e.toAlgEquiv.toLinearMap z) := by
    intro z
    induction z using TensorProduct.inductionOn with
    | tmul u v => simp [map_mul]
    | add z₁ z₂ h₁ h₂ => simp [h₁, h₂]
  exact hstep F₁.casimirElem

/-- A Frobenius algebra isomorphism intertwines all punctured surface operators. -/
theorem map_surfaceOp (e : FrobeniusAlgEquiv F₁ F₂) (g : ℕ) (x : A) :
    e.toAlgEquiv (F₁.surfaceOp g x) = F₂.surfaceOp g (e.toAlgEquiv x) := by
  simp [SymmetricFrobeniusAlgebra.surfaceOp_apply, map_mul, map_pow, e.map_handleElem]

/-- **2D TQFT invariance**: isomorphic symmetric Frobenius algebras have identical closed
genus-`g` invariants for every `g : ℕ`. -/
theorem genusEval_eq (e : FrobeniusAlgEquiv F₁ F₂) (g : ℕ) :
    F₂.genusEval g = F₁.genusEval g := by
  rw [SymmetricFrobeniusAlgebra.genusEval, SymmetricFrobeniusAlgebra.genusEval,
    ← e.map_handleElem, ← map_pow, e.counit_map]

end FrobeniusAlgEquiv

/-! ### Section 6: Separability idempotents, handle-unit criterion, and Maschke splitting -/

section Separability

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]

/-- A **separability idempotent** of an associative `R`-algebra `A` is an element
`e ∈ A ⊗[R] A` satisfying `μ(e) = 1` and `leftAct x e = rightAct x e` for every `x : A`
(i.e. `∑ (x * uᵢ) ⊗ vᵢ = ∑ uᵢ ⊗ (vᵢ * x)`). -/
structure IsSeparabilityIdempotent (R A : Type*) [CommRing R] [Ring A] [Algebra R A]
    (e : A ⊗[R] A) : Prop where
  /-- The multiplication map sends `e` to `1`. -/
  mul'_eq_one : LinearMap.mul' R A e = 1
  /-- `e` is central in the `A`-bimodule `A ⊗[R] A`. -/
  leftAct_eq_rightAct : ∀ x : A, leftAct (R := R) x e = rightAct (R := R) x e

namespace IsSeparabilityIdempotent

/-- The `A`-bimodule section `a ↦ leftAct a e` of the multiplication map `A ⊗[R] A → A`. -/
def bimoduleSection (e : A ⊗[R] A) : A →ₗ[R] A ⊗[R] A :=
  leftActMap e

@[simp]
theorem bimoduleSection_apply (e : A ⊗[R] A) (a : A) :
    bimoduleSection e a = leftAct (R := R) a e :=
  rfl

theorem bimoduleSection_eq_rightAct {e : A ⊗[R] A} (he : IsSeparabilityIdempotent R A e) (a : A) :
    bimoduleSection e a = rightAct (R := R) a e :=
  he.leftAct_eq_rightAct a

/-- `bimoduleSection e` is a section of `LinearMap.mul' R A`. -/
theorem mul'_bimoduleSection {e : A ⊗[R] A} (he : IsSeparabilityIdempotent R A e) (a : A) :
    LinearMap.mul' R A (bimoduleSection e a) = a := by
  rw [bimoduleSection_apply, mul'_leftAct, he.mul'_eq_one, mul_one]

/-- Left `A`-linearity of `bimoduleSection e`. -/
theorem bimoduleSection_mul_left (e : A ⊗[R] A) (x a : A) :
    bimoduleSection e (x * a) = leftAct (R := R) x (bimoduleSection e a) := by
  simp [leftAct_mul]

/-- Right `A`-linearity of `bimoduleSection e`. -/
theorem bimoduleSection_mul_right {e : A ⊗[R] A} (he : IsSeparabilityIdempotent R A e) (a y : A) :
    bimoduleSection e (a * y) = rightAct (R := R) y (bimoduleSection e a) := by
  rw [he.bimoduleSection_eq_rightAct, he.bimoduleSection_eq_rightAct, rightAct_mul]

/-- Canonical `R`-linear equivalence `A ⊗[R] A ≃ₗ[R] A ⊗[R] Aᵐᵒᵖ` embedding `A ⊗[R] A` into the
enveloping algebra `Aᵉ = A ⊗[R] Aᵐᵒᵖ`, where `(a ⊗ op b) * (u ⊗ op v) = (a * u) ⊗ op (v * b)`. -/
def toEnvAlg (R A : Type*) [CommRing R] [Ring A] [Algebra R A] :
    A ⊗[R] A ≃ₗ[R] A ⊗[R] Aᵐᵒᵖ :=
  LinearEquiv.lTensor A (MulOpposite.opLinearEquiv R)

@[simp]
theorem toEnvAlg_tmul (u v : A) :
    toEnvAlg R A (u ⊗ₜ[R] v) = u ⊗ₜ[R] MulOpposite.op v :=
  rfl

theorem toEnvAlg_mul_left_right (a b : A) (w : A ⊗[R] A) :
    (a ⊗ₜ[R] MulOpposite.op b) * toEnvAlg R A w =
      toEnvAlg R A (rightAct (R := R) b (leftAct (R := R) a w)) := by
  induction w using TensorProduct.inductionOn with
  | tmul u v =>
    simp [Algebra.TensorProduct.tmul_mul_tmul, ← MulOpposite.op_mul]
  | add w₁ w₂ h₁ h₂ => simp [mul_add, h₁, h₂]

/-- **Idempotence in the enveloping algebra**: for any (possibly noncommutative) `R`-algebra `A`,
every separability idempotent `e` satisfies `(toEnvAlg e) ^ 2 = toEnvAlg e` in `A ⊗[R] Aᵐᵒᵖ`. -/
theorem toEnvAlg_mul_self {e : A ⊗[R] A} (he : IsSeparabilityIdempotent R A e) :
    toEnvAlg R A e * toEnvAlg R A e = toEnvAlg R A e := by
  have hstep : ∀ z : A ⊗[R] A,
      toEnvAlg R A z * toEnvAlg R A e =
        toEnvAlg R A (rightAct (R := R) (LinearMap.mul' R A z) e) := by
    intro z
    induction z using TensorProduct.inductionOn with
    | tmul a b =>
      rw [toEnvAlg_tmul, toEnvAlg_mul_left_right, he.leftAct_eq_rightAct a, ← rightAct_mul,
        LinearMap.mul'_apply]
    | add z₁ z₂ h₁ h₂ =>
      rw [map_add, add_mul, h₁, h₂, map_add, rightAct_add, map_add]
  rw [hstep e, he.mul'_eq_one, rightAct_one, LinearMap.id_apply]

/-- For a commutative `R`-algebra `A`, a separability idempotent is literally idempotent in
`A ⊗[R] A`: `e * e = e`. -/
theorem mul_self {R A : Type*} [CommRing R] [CommRing A] [Algebra R A] {e : A ⊗[R] A}
    (he : IsSeparabilityIdempotent R A e) : e * e = e := by
  have htmul : ∀ a b : A, ∀ w : A ⊗[R] A,
      (a ⊗ₜ[R] b) * w = rightAct (R := R) b (leftAct (R := R) a w) := by
    intro a b w
    induction w using TensorProduct.inductionOn with
    | tmul u v =>
      simp [Algebra.TensorProduct.tmul_mul_tmul, mul_comm b v]
    | add w₁ w₂ h₁ h₂ => simp [mul_add, h₁, h₂]
  have hstep : ∀ z : A ⊗[R] A,
      z * e = rightAct (R := R) (LinearMap.mul' R A z) e := by
    intro z
    induction z using TensorProduct.inductionOn with
    | tmul a b =>
      rw [htmul, he.leftAct_eq_rightAct a, ← rightAct_mul, LinearMap.mul'_apply]
    | add z₁ z₂ h₁ h₂ =>
      rw [add_mul, h₁, h₂, map_add, rightAct_add]
  rw [hstep e, he.mul'_eq_one, rightAct_one, LinearMap.id_apply]

/-- Bilinear averaging lift sending `u ⊗ₜ v` to `n ↦ u • f (v • n)` for an `R`-linear map
`f : N →ₗ[R] M` between left `A`-modules. -/
def avgLift {M N : Type*} [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower R A M]
    [AddCommGroup N] [Module R N] [Module A N] [IsScalarTower R A N]
    (f : N →ₗ[R] M) : A ⊗[R] A →ₗ[R] (N →ₗ[R] M) :=
  TensorProduct.lift
    { toFun := fun u =>
        { toFun := fun v =>
            { toFun := fun n => u • f (v • n)
              map_add' := fun n₁ n₂ => by simp [smul_add]
              map_smul' := fun r n => by
                have hsm : v • (r • n) = r • (v • n) := by
                  rw [← algebraMap_smul A r n, ← mul_smul, ← Algebra.commutes, mul_smul,
                    algebraMap_smul]
                have hsm' : u • (r • f (v • n)) = r • (u • f (v • n)) := by
                  rw [← algebraMap_smul A r (f (v • n)), ← mul_smul, ← Algebra.commutes,
                    mul_smul, algebraMap_smul]
                simp only [RingHom.id_apply, hsm, map_smul, hsm'] }
          map_add' := fun v₁ v₂ => by ext n; simp [add_smul]
          map_smul' := fun r v => by
            ext n
            have hsm' : u • (r • f (v • n)) = r • (u • f (v • n)) := by
              rw [← algebraMap_smul A r (f (v • n)), ← mul_smul, ← Algebra.commutes, mul_smul,
                algebraMap_smul]
            simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply,
              smul_assoc, map_smul, hsm'] }
      map_add' := fun u₁ u₂ => by ext v n; simp [add_smul]
      map_smul' := fun r u => by
        ext v n
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply,
          smul_assoc] }

@[simp]
theorem avgLift_tmul {M N : Type*} [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower R A M]
    [AddCommGroup N] [Module R N] [Module A N] [IsScalarTower R A N]
    (f : N →ₗ[R] M) (u v : A) (n : N) :
    avgLift (R := R) f (u ⊗ₜ[R] v) n = u • f (v • n) :=
  rfl

theorem avgLift_rightAct {M N : Type*} [AddCommGroup M] [Module R M] [Module A M]
    [IsScalarTower R A M] [AddCommGroup N] [Module R N] [Module A N] [IsScalarTower R A N]
    (f : N →ₗ[R] M) (a : A) (w : A ⊗[R] A) (n : N) :
    avgLift (R := R) f (rightAct (R := R) a w) n = avgLift (R := R) f w (a • n) := by
  induction w using TensorProduct.inductionOn with
  | tmul u v =>
    rw [rightAct_tmul, avgLift_tmul, avgLift_tmul, mul_smul]
  | add w₁ w₂ h₁ h₂ => simp [h₁, h₂]

theorem avgLift_leftAct {M N : Type*} [AddCommGroup M] [Module R M] [Module A M]
    [IsScalarTower R A M] [AddCommGroup N] [Module R N] [Module A N] [IsScalarTower R A N]
    (f : N →ₗ[R] M) (a : A) (w : A ⊗[R] A) (n : N) :
    avgLift (R := R) f (leftAct (R := R) a w) n = a • avgLift (R := R) f w n := by
  induction w using TensorProduct.inductionOn with
  | tmul u v =>
    rw [leftAct_tmul, avgLift_tmul, avgLift_tmul, mul_smul]
  | add w₁ w₂ h₁ h₂ => simp [h₁, h₂, smul_add]

/-- The **Maschke averaging operator**: given a separability idempotent `e` and any `R`-linear
map `f : N →ₗ[R] M` between left `A`-modules, averaging `f` against `e` produces an `A`-linear
map `N →ₗ[A] M`. -/
def avgMap {M N : Type*} [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower R A M]
    [AddCommGroup N] [Module R N] [Module A N] [IsScalarTower R A N]
    {e : A ⊗[R] A} (he : IsSeparabilityIdempotent R A e) (f : N →ₗ[R] M) : N →ₗ[A] M where
  toFun n := avgLift (R := R) f e n
  map_add' n₁ n₂ := map_add (avgLift (R := R) f e) n₁ n₂
  map_smul' a n := by
    simp only [RingHom.id_apply]
    rw [← avgLift_rightAct, ← he.leftAct_eq_rightAct a, avgLift_leftAct]

@[simp]
theorem avgMap_apply {M N : Type*} [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower R A M]
    [AddCommGroup N] [Module R N] [Module A N] [IsScalarTower R A N]
    {e : A ⊗[R] A} (he : IsSeparabilityIdempotent R A e) (f : N →ₗ[R] M) (n : N) :
    he.avgMap f n = avgLift (R := R) f e n :=
  rfl

/-- **Maschke surjection splitting**: if an `A`-linear map `π : M →ₗ[A] N` admits an `R`-linear
section `s : N →ₗ[R] M` (`∀ n, π (s n) = n`), then `he.avgMap s` is an `A`-linear section of
`π`. -/
theorem comp_avgMap_section {M N : Type*} [AddCommGroup M] [Module R M] [Module A M]
    [IsScalarTower R A M] [AddCommGroup N] [Module R N] [Module A N] [IsScalarTower R A N]
    {e : A ⊗[R] A} (he : IsSeparabilityIdempotent R A e)
    (π : M →ₗ[A] N) (s : N →ₗ[R] M) (hs : ∀ n : N, π (s n) = n) :
    π ∘ₗ he.avgMap s = LinearMap.id := by
  ext n
  simp only [LinearMap.comp_apply, avgMap_apply, LinearMap.id_apply]
  have hstep : ∀ w : A ⊗[R] A, π (avgLift (R := R) s w n) = LinearMap.mul' R A w • n := by
    intro w
    induction w using TensorProduct.inductionOn with
    | tmul u v =>
      rw [avgLift_tmul, map_smul, hs, LinearMap.mul'_apply, mul_smul]
    | add w₁ w₂ h₁ h₂ =>
      simp [map_add, h₁, h₂, add_smul]
  rw [hstep e, he.mul'_eq_one, one_smul]

/-- **Maschke injection splitting**: if an `A`-linear map `ι : M →ₗ[A] N` admits an `R`-linear
retraction `r : N →ₗ[R] M` (`∀ m, r (ι m) = m`), then `he.avgMap r` is an `A`-linear retraction
of `ι`. -/
theorem avgMap_retraction_comp {M N : Type*} [AddCommGroup M] [Module R M] [Module A M]
    [IsScalarTower R A M] [AddCommGroup N] [Module R N] [Module A N] [IsScalarTower R A N]
    {e : A ⊗[R] A} (he : IsSeparabilityIdempotent R A e)
    (ι : M →ₗ[A] N) (r : N →ₗ[R] M) (hr : ∀ m : M, r (ι m) = m) :
    he.avgMap r ∘ₗ ι = LinearMap.id := by
  ext m
  simp only [LinearMap.comp_apply, avgMap_apply, LinearMap.id_apply]
  have hstep : ∀ w : A ⊗[R] A, avgLift (R := R) r w (ι m) = LinearMap.mul' R A w • m := by
    intro w
    induction w using TensorProduct.inductionOn with
    | tmul u v =>
      rw [avgLift_tmul, ← ι.map_smul v m, hr, LinearMap.mul'_apply, mul_smul]
    | add w₁ w₂ h₁ h₂ =>
      simp [map_add, h₁, h₂, add_smul]
  rw [hstep e, he.mul'_eq_one, one_smul]

/-- Every `R`-split `A`-linear surjection splits `A`-linearly over a separable algebra. -/
theorem exists_linearMap_section {M N : Type*} [AddCommGroup M] [Module R M] [Module A M]
    [IsScalarTower R A M] [AddCommGroup N] [Module R N] [Module A N] [IsScalarTower R A N]
    {e : A ⊗[R] A} (he : IsSeparabilityIdempotent R A e)
    (π : M →ₗ[A] N) (hs : ∃ s : N →ₗ[R] M, ∀ n : N, π (s n) = n) :
    ∃ s' : N →ₗ[A] M, π ∘ₗ s' = LinearMap.id :=
  let ⟨s, hsec⟩ := hs
  ⟨he.avgMap s, he.comp_avgMap_section π s hsec⟩

/-- Every `R`-split `A`-linear injection splits `A`-linearly over a separable algebra. -/
theorem exists_linearMap_retraction {M N : Type*} [AddCommGroup M] [Module R M] [Module A M]
    [IsScalarTower R A M] [AddCommGroup N] [Module R N] [Module A N] [IsScalarTower R A N]
    {e : A ⊗[R] A} (he : IsSeparabilityIdempotent R A e)
    (ι : M →ₗ[A] N) (hr : ∃ r : N →ₗ[R] M, ∀ m : M, r (ι m) = m) :
    ∃ r' : N →ₗ[A] M, r' ∘ₗ ι = LinearMap.id :=
  let ⟨r, hret⟩ := hr
  ⟨he.avgMap r, he.avgMap_retraction_comp ι r hret⟩

/-- Over a field `k`, every surjective `A`-linear map splits `A`-linearly when `A` has a
separability idempotent (semisimplicity / Maschke splitting). -/
theorem exists_linearMap_section_of_surjective {k A M N : Type*} [Field k] [Ring A] [Algebra k A]
    [AddCommGroup M] [Module k M] [Module A M] [IsScalarTower k A M]
    [AddCommGroup N] [Module k N] [Module A N] [IsScalarTower k A N]
    {e : A ⊗[k] A} (he : IsSeparabilityIdempotent k A e)
    (π : M →ₗ[A] N) (hsurj : Function.Surjective π) :
    ∃ s' : N →ₗ[A] M, π ∘ₗ s' = LinearMap.id := by
  have hrange : LinearMap.range (π.restrictScalars k) = ⊤ :=
    LinearMap.range_eq_top.mpr hsurj
  obtain ⟨s, hs⟩ := (π.restrictScalars k).exists_rightInverse_of_surjective hrange
  exact he.exists_linearMap_section π ⟨s, fun n => LinearMap.congr_fun hs n⟩

/-- Over a field `k`, every injective `A`-linear map splits `A`-linearly when `A` has a
separability idempotent. -/
theorem exists_linearMap_retraction_of_injective {k A M N : Type*} [Field k] [Ring A] [Algebra k A]
    [AddCommGroup M] [Module k M] [Module A M] [IsScalarTower k A M]
    [AddCommGroup N] [Module k N] [Module A N] [IsScalarTower k A N]
    {e : A ⊗[k] A} (he : IsSeparabilityIdempotent k A e)
    (ι : M →ₗ[A] N) (hinj : Function.Injective ι) :
    ∃ r' : N →ₗ[A] M, r' ∘ₗ ι = LinearMap.id := by
  have hker : LinearMap.ker (ι.restrictScalars k) = ⊥ :=
    LinearMap.ker_eq_bot.mpr hinj
  obtain ⟨r, hr⟩ := (ι.restrictScalars k).exists_leftInverse_of_injective hker
  exact he.exists_linearMap_retraction ι ⟨r, fun m => LinearMap.congr_fun hr m⟩

end IsSeparabilityIdempotent

/-- **Handle-unit separability criterion**: if the handle element `F.handleElem` of a symmetric
Frobenius algebra `F` is a unit `u : Aˣ`, then `leftAct (↑u⁻¹ : A) F.casimirElem` is a
separability idempotent for `A`. -/
theorem separabilityIdempotent_of_isUnit_handle (F : SymmetricFrobeniusAlgebra R A)
    (u : Aˣ) (hu : (u : A) = F.handleElem) :
    IsSeparabilityIdempotent R A (leftAct (R := R) (↑u⁻¹ : A) F.casimirElem) where
  mul'_eq_one := by
    rw [mul'_leftAct, ← SymmetricFrobeniusAlgebra.handleElem, ← hu, Units.inv_mul]
  leftAct_eq_rightAct x := by
    have hcomm : Commute (u : A) x := by rw [hu]; exact F.handleElem_commute x
    have hcomm_inv : Commute (↑u⁻¹ : A) x := hcomm.units_inv_left
    rw [← leftAct_mul, ← hcomm_inv.eq, leftAct_mul, F.leftAct_casimirElem_eq_rightAct x,
      leftAct_rightAct_comm]

/-- Existence form of the handle-unit separability criterion. -/
theorem exists_separabilityIdempotent_of_isUnit_handle (F : SymmetricFrobeniusAlgebra R A)
    (hu : IsUnit F.handleElem) :
    ∃ e : A ⊗[R] A, IsSeparabilityIdempotent R A e := by
  obtain ⟨u, hu⟩ := hu
  exact ⟨leftAct (R := R) (↑u⁻¹ : A) F.casimirElem,
    separabilityIdempotent_of_isUnit_handle F u hu⟩

/-- Maschke surjection splitting directly from invertibility of `F.handleElem`. -/
theorem exists_linearMap_section_of_isUnit_handle {M N : Type*}
    [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower R A M]
    [AddCommGroup N] [Module R N] [Module A N] [IsScalarTower R A N]
    (F : SymmetricFrobeniusAlgebra R A) (hu : IsUnit F.handleElem)
    (π : M →ₗ[A] N) (hs : ∃ s : N →ₗ[R] M, ∀ n : N, π (s n) = n) :
    ∃ s' : N →ₗ[A] M, π ∘ₗ s' = LinearMap.id := by
  obtain ⟨e, he⟩ := exists_separabilityIdempotent_of_isUnit_handle F hu
  exact he.exists_linearMap_section π hs

end Separability

/-! ### Section 7: Functorial closure and classical examples -/

namespace SymmetricFrobeniusAlgebra

section TrivialAndTwist

variable (R : Type*) [CommRing R]

/-- The trivial 1-dimensional symmetric Frobenius algebra on the base ring `R`, with
`counit = id` and `casimirElem = 1 ⊗ₜ 1`. -/
def trivial : SymmetricFrobeniusAlgebra R R where
  counit := LinearMap.id
  casimirElem := (1 : R) ⊗ₜ[R] (1 : R)
  counit_mul_comm x y := mul_comm x y
  leftContract_leftAct_casimir x := by simp
  rightContract_rightAct_casimir x := by simp

@[simp]
theorem trivial_counit : (trivial R).counit = LinearMap.id := rfl

@[simp]
theorem trivial_casimirElem : (trivial R).casimirElem = (1 : R) ⊗ₜ[R] (1 : R) := rfl

@[simp]
theorem trivial_handleElem : (trivial R).handleElem = 1 := by
  simp [handleElem]

@[simp]
theorem trivial_genusEval (g : ℕ) : (trivial R).genusEval g = 1 := by
  simp [genusEval]

variable {R}
variable {A : Type*} [Ring A] [Algebra R A]

/-- **Central-unit twist** of a symmetric Frobenius algebra `F`: replacing `ε` by
`x ↦ ε (u * x)` for a central unit `u : Aˣ` preserves the symmetric Frobenius structure,
multiplying `casimirElem` and `handleElem` by `u⁻¹`. -/
def twist (F : SymmetricFrobeniusAlgebra R A) (u : Aˣ)
    (hu : (u : A) ∈ Subalgebra.center R A) : SymmetricFrobeniusAlgebra R A where
  counit := F.counit ∘ₗ LinearMap.mulLeft R (u : A)
  casimirElem := leftAct (R := R) (↑u⁻¹ : A) F.casimirElem
  counit_mul_comm x y := by
    have hcu : (u : A) * x = x * (u : A) := (Subalgebra.mem_center_iff.mp hu x).symm
    simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply]
    rw [← mul_assoc, hcu, mul_assoc, F.counit_mul_comm, ← mul_assoc]
  leftContract_leftAct_casimir x := by
    have hstep : ∀ z : A ⊗[R] A,
        leftContract (F.counit ∘ₗ LinearMap.mulLeft R (u : A)) z =
          leftContract F.counit (leftAct (R := R) (u : A) z) := by
      intro z
      induction z using TensorProduct.inductionOn with
      | tmul a b => simp
      | add z₁ z₂ h₁ h₂ => simp [h₁, h₂]
    have hcu : (u : A) * x = x * (u : A) := (Subalgebra.mem_center_iff.mp hu x).symm
    rw [hstep, ← leftAct_mul, ← leftAct_mul, hcu, mul_assoc, Units.mul_inv, mul_one]
    exact F.leftContract_leftAct_casimir x
  rightContract_rightAct_casimir x := by
    have hstep : ∀ z : A ⊗[R] A,
        rightContract (F.counit ∘ₗ LinearMap.mulLeft R (u : A)) z =
          rightContract F.counit (rightAct (R := R) (u : A) z) := by
      intro z
      induction z using TensorProduct.inductionOn with
      | tmul a b =>
        simp only [rightContract_tmul, LinearMap.comp_apply, LinearMap.mulLeft_apply,
          rightAct_tmul]
        rw [F.counit_mul_comm]
      | add z₁ z₂ h₁ h₂ => simp [h₁, h₂]
    have hcu : (u : A) * x = x * (u : A) := (Subalgebra.mem_center_iff.mp hu x).symm
    rw [hstep, ← rightAct_mul, ← hcu, ← leftAct_rightAct_comm,
      ← F.leftAct_casimirElem_eq_rightAct ((u : A) * x), ← leftAct_mul, ← mul_assoc,
      Units.inv_mul, one_mul, F.leftAct_casimirElem_eq_rightAct x]
    exact F.rightContract_rightAct_casimir x

@[simp]
theorem twist_counit_apply (F : SymmetricFrobeniusAlgebra R A) (u : Aˣ)
    (hu : (u : A) ∈ Subalgebra.center R A) (x : A) :
    (F.twist u hu).counit x = F.counit ((u : A) * x) :=
  rfl

@[simp]
theorem twist_handleElem (F : SymmetricFrobeniusAlgebra R A) (u : Aˣ)
    (hu : (u : A) ∈ Subalgebra.center R A) :
    (F.twist u hu).handleElem = (↑u⁻¹ : A) * F.handleElem := by
  simp [twist, handleElem, mul'_leftAct]

/-- **Scalar unit rescaling** of a symmetric Frobenius algebra `F` by `u : Rˣ`:
`counit' = (u : R) • counit`, `casimirElem' = (↑u⁻¹ : R) • casimirElem`,
`handleElem' = (↑u⁻¹ : R) • handleElem`. -/
def scale (F : SymmetricFrobeniusAlgebra R A) (u : Rˣ) : SymmetricFrobeniusAlgebra R A where
  counit := (u : R) • F.counit
  casimirElem := (↑u⁻¹ : R) • F.casimirElem
  counit_mul_comm x y := by simp [F.counit_mul_comm]
  leftContract_leftAct_casimir x := by
    have hstep : ∀ z : A ⊗[R] A,
        leftContract ((u : R) • F.counit) z = (u : R) • leftContract F.counit z := by
      intro z
      induction z using TensorProduct.inductionOn with
      | tmul a b => simp [mul_smul]
      | add z₁ z₂ h₁ h₂ => simp [h₁, h₂, smul_add]
    rw [map_smul, hstep, map_smul, smul_smul, Units.mul_inv, one_smul]
    exact F.leftContract_leftAct_casimir x
  rightContract_rightAct_casimir x := by
    have hstep : ∀ z : A ⊗[R] A,
        rightContract ((u : R) • F.counit) z = (u : R) • rightContract F.counit z := by
      intro z
      induction z using TensorProduct.inductionOn with
      | tmul a b => simp [mul_smul]
      | add z₁ z₂ h₁ h₂ => simp [h₁, h₂, smul_add]
    rw [map_smul, hstep, map_smul, smul_smul, Units.mul_inv, one_smul]
    exact F.rightContract_rightAct_casimir x

@[simp]
theorem scale_counit_apply (F : SymmetricFrobeniusAlgebra R A) (u : Rˣ) (x : A) :
    (F.scale u).counit x = (u : R) * F.counit x :=
  rfl

@[simp]
theorem scale_casimirElem (F : SymmetricFrobeniusAlgebra R A) (u : Rˣ) :
    (F.scale u).casimirElem = (↑u⁻¹ : R) • F.casimirElem :=
  rfl

@[simp]
theorem scale_handleElem (F : SymmetricFrobeniusAlgebra R A) (u : Rˣ) :
    (F.scale u).handleElem = (↑u⁻¹ : R) • F.handleElem := by
  simp [scale, handleElem]

theorem scale_genusEval (F : SymmetricFrobeniusAlgebra R A) (u : Rˣ) (g : ℕ) :
    (F.scale u).genusEval g = (u : R) * (↑u⁻¹ : R) ^ g * F.genusEval g := by
  simp only [genusEval, scale_counit_apply, scale_handleElem, smul_pow, map_smul, smul_eq_mul]
  ring

/-- The torus invariant `genusEval 1` is invariant under scalar rescaling of the counit. -/
theorem scale_genusEval_one (F : SymmetricFrobeniusAlgebra R A) (u : Rˣ) :
    (F.scale u).genusEval 1 = F.genusEval 1 := by
  rw [scale_genusEval, pow_one, Units.mul_inv, one_mul]

end TrivialAndTwist

section Products

variable {R A B : Type*} [CommRing R] [Ring A] [Algebra R A] [Ring B] [Algebra R B]

/-- **Binary product** of symmetric Frobenius algebras `A × B`, with counit
`(a, b) ↦ ε₁ a + ε₂ b` and Casimir element `(inl ⊗ inl) c₁ + (inr ⊗ inr) c₂`. -/
def prod (F₁ : SymmetricFrobeniusAlgebra R A) (F₂ : SymmetricFrobeniusAlgebra R B) :
    SymmetricFrobeniusAlgebra R (A × B) where
  counit := F₁.counit.comp (LinearMap.fst R A B) + F₂.counit.comp (LinearMap.snd R A B)
  casimirElem :=
    TensorProduct.map (LinearMap.inl R A B) (LinearMap.inl R A B) F₁.casimirElem +
      TensorProduct.map (LinearMap.inr R A B) (LinearMap.inr R A B) F₂.casimirElem
  counit_mul_comm x y := by
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.fst_apply, LinearMap.snd_apply,
      Prod.fst_mul, Prod.snd_mul]
    rw [F₁.counit_mul_comm, F₂.counit_mul_comm]
  leftContract_leftAct_casimir x := by
    let ε := F₁.counit.comp (LinearMap.fst R A B) + F₂.counit.comp (LinearMap.snd R A B)
    have h1 : ∀ z : A ⊗[R] A,
        leftContract ε (leftAct (R := R) x
          (TensorProduct.map (LinearMap.inl R A B) (LinearMap.inl R A B) z)) =
          (leftContract F₁.counit (leftAct (R := R) x.1 z), 0) := by
      intro z
      induction z using TensorProduct.inductionOn with
      | tmul u v =>
        simp [ε, Prod.smul_mk]
      | add z₁ z₂ h₁ h₂ => simp [h₁, h₂]
    have h2 : ∀ z : B ⊗[R] B,
        leftContract ε (leftAct (R := R) x
          (TensorProduct.map (LinearMap.inr R A B) (LinearMap.inr R A B) z)) =
          (0, leftContract F₂.counit (leftAct (R := R) x.2 z)) := by
      intro z
      induction z using TensorProduct.inductionOn with
      | tmul u v =>
        simp [ε, Prod.smul_mk]
      | add z₁ z₂ h₁ h₂ => simp [h₁, h₂]
    change leftContract ε (leftAct (R := R) x
      (TensorProduct.map (LinearMap.inl R A B) (LinearMap.inl R A B) F₁.casimirElem +
        TensorProduct.map (LinearMap.inr R A B) (LinearMap.inr R A B) F₂.casimirElem)) = x
    rw [map_add, map_add, h1, h2, F₁.leftContract_leftAct_casimir, F₂.leftContract_leftAct_casimir]
    ext <;> simp
  rightContract_rightAct_casimir x := by
    let ε := F₁.counit.comp (LinearMap.fst R A B) + F₂.counit.comp (LinearMap.snd R A B)
    have h1 : ∀ z : A ⊗[R] A,
        rightContract ε (rightAct (R := R) x
          (TensorProduct.map (LinearMap.inl R A B) (LinearMap.inl R A B) z)) =
          (rightContract F₁.counit (rightAct (R := R) x.1 z), 0) := by
      intro z
      induction z using TensorProduct.inductionOn with
      | tmul u v =>
        simp [ε, Prod.smul_mk]
      | add z₁ z₂ h₁ h₂ => simp [h₁, h₂]
    have h2 : ∀ z : B ⊗[R] B,
        rightContract ε (rightAct (R := R) x
          (TensorProduct.map (LinearMap.inr R A B) (LinearMap.inr R A B) z)) =
          (0, rightContract F₂.counit (rightAct (R := R) x.2 z)) := by
      intro z
      induction z using TensorProduct.inductionOn with
      | tmul u v =>
        simp [ε, Prod.smul_mk]
      | add z₁ z₂ h₁ h₂ => simp [h₁, h₂]
    change rightContract ε (rightAct (R := R) x
      (TensorProduct.map (LinearMap.inl R A B) (LinearMap.inl R A B) F₁.casimirElem +
        TensorProduct.map (LinearMap.inr R A B) (LinearMap.inr R A B) F₂.casimirElem)) = x
    rw [map_add, map_add, h1, h2, F₁.rightContract_rightAct_casimir,
      F₂.rightContract_rightAct_casimir]
    ext <;> simp

@[simp]
theorem prod_counit_apply (F₁ : SymmetricFrobeniusAlgebra R A)
    (F₂ : SymmetricFrobeniusAlgebra R B) (x : A × B) :
    (F₁.prod F₂).counit x = F₁.counit x.1 + F₂.counit x.2 :=
  rfl

@[simp]
theorem prod_handleElem (F₁ : SymmetricFrobeniusAlgebra R A)
    (F₂ : SymmetricFrobeniusAlgebra R B) :
    (F₁.prod F₂).handleElem = (F₁.handleElem, F₂.handleElem) := by
  have h1 : ∀ z : A ⊗[R] A,
      LinearMap.mul' R (A × B)
        (TensorProduct.map (LinearMap.inl R A B) (LinearMap.inl R A B) z) =
        (LinearMap.mul' R A z, 0) := by
    intro z
    induction z using TensorProduct.inductionOn with
    | tmul u v => simp
    | add z₁ z₂ h₁ h₂ => simp [h₁, h₂]
  have h2 : ∀ z : B ⊗[R] B,
      LinearMap.mul' R (A × B)
        (TensorProduct.map (LinearMap.inr R A B) (LinearMap.inr R A B) z) =
        (0, LinearMap.mul' R B z) := by
    intro z
    induction z using TensorProduct.inductionOn with
    | tmul u v => simp
    | add z₁ z₂ h₁ h₂ => simp [h₁, h₂]
  simp only [prod, handleElem, map_add, h1, h2]
  ext <;> simp

/-- **Additivity of genus evaluation under product**:
`Z_{A × B}(Σ_g) = Z_A(Σ_g) + Z_B(Σ_g)`. -/
@[simp]
theorem prod_genusEval (F₁ : SymmetricFrobeniusAlgebra R A)
    (F₂ : SymmetricFrobeniusAlgebra R B) (g : ℕ) :
    (F₁.prod F₂).genusEval g = F₁.genusEval g + F₂.genusEval g := by
  simp [genusEval]

/-- **Finite product** of symmetric Frobenius algebras `∀ i : ι, A i`. -/
def pi {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*}
    [∀ i, Ring (A i)] [∀ i, Algebra R (A i)]
    (F : ∀ i : ι, SymmetricFrobeniusAlgebra R (A i)) :
    SymmetricFrobeniusAlgebra R (∀ i : ι, A i) where
  counit := ∑ i : ι, (F i).counit.comp (LinearMap.proj i)
  casimirElem :=
    ∑ i : ι, TensorProduct.map (LinearMap.single R A i) (LinearMap.single R A i) (F i).casimirElem
  counit_mul_comm x y := by
    simp only [LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply, Pi.mul_apply]
    congr 1; ext i; exact (F i).counit_mul_comm (x i) (y i)
  leftContract_leftAct_casimir x := by
    let ε : (∀ i, A i) →ₗ[R] R := ∑ i : ι, (F i).counit.comp (LinearMap.proj i)
    have hcomp : ∀ (i : ι) (z : A i ⊗[R] A i),
        leftContract ε (leftAct (R := R) x
          (TensorProduct.map (LinearMap.single R A i) (LinearMap.single R A i) z)) =
          Pi.single i (leftContract (F i).counit (leftAct (R := R) (x i) z)) := by
      intro i z
      induction z using TensorProduct.inductionOn with
      | tmul u v =>
        simp only [TensorProduct.map_tmul, LinearMap.single_apply, leftAct_tmul,
          leftContract_tmul]
        have hε : ε (x * Pi.single i u) = (F i).counit (x i * u) := by
          simp only [ε, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply,
            Pi.mul_apply]
          rw [Finset.sum_eq_single i]
          · simp
          · intro j _ hji; simp [Pi.single_eq_of_ne hji]
          · intro hi; exact absurd (Finset.mem_univ i) hi
        rw [hε]
        ext k
        by_cases hk : k = i
        · subst hk; simp
        · simp [Pi.single_eq_of_ne hk]
      | add z₁ z₂ h₁ h₂ => simp [h₁, h₂, Pi.single_add]
    change leftContract ε (leftAct (R := R) x
      (∑ i : ι, TensorProduct.map (LinearMap.single R A i) (LinearMap.single R A i)
        (F i).casimirElem)) = x
    rw [map_sum, map_sum]
    ext j
    simp only [hcomp, Finset.sum_apply, (F _).leftContract_leftAct_casimir]
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hij; exact Pi.single_eq_of_ne (Ne.symm hij) _
    · intro hj; exact absurd (Finset.mem_univ j) hj
  rightContract_rightAct_casimir x := by
    let ε : (∀ i, A i) →ₗ[R] R := ∑ i : ι, (F i).counit.comp (LinearMap.proj i)
    have hcomp : ∀ (i : ι) (z : A i ⊗[R] A i),
        rightContract ε (rightAct (R := R) x
          (TensorProduct.map (LinearMap.single R A i) (LinearMap.single R A i) z)) =
          Pi.single i (rightContract (F i).counit (rightAct (R := R) (x i) z)) := by
      intro i z
      induction z using TensorProduct.inductionOn with
      | tmul u v =>
        simp only [TensorProduct.map_tmul, LinearMap.single_apply, rightAct_tmul,
          rightContract_tmul]
        have hε : ε (Pi.single i v * x) = (F i).counit (v * x i) := by
          simp only [ε, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply,
            Pi.mul_apply]
          rw [Finset.sum_eq_single i]
          · simp
          · intro j _ hji; simp [Pi.single_eq_of_ne hji]
          · intro hi; exact absurd (Finset.mem_univ i) hi
        rw [hε]
        ext k
        by_cases hk : k = i
        · subst hk; simp
        · simp [Pi.single_eq_of_ne hk]
      | add z₁ z₂ h₁ h₂ => simp [h₁, h₂, Pi.single_add]
    change rightContract ε (rightAct (R := R) x
      (∑ i : ι, TensorProduct.map (LinearMap.single R A i) (LinearMap.single R A i)
        (F i).casimirElem)) = x
    rw [map_sum, map_sum]
    ext j
    simp only [hcomp, Finset.sum_apply, (F _).rightContract_rightAct_casimir]
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hij; exact Pi.single_eq_of_ne (Ne.symm hij) _
    · intro hj; exact absurd (Finset.mem_univ j) hj

@[simp]
theorem pi_counit_apply {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*}
    [∀ i, Ring (A i)] [∀ i, Algebra R (A i)]
    (F : ∀ i : ι, SymmetricFrobeniusAlgebra R (A i)) (x : ∀ i, A i) :
    (pi F).counit x = ∑ i : ι, (F i).counit (x i) := by
  simp [pi]

@[simp]
theorem pi_handleElem_apply {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*}
    [∀ i, Ring (A i)] [∀ i, Algebra R (A i)]
    (F : ∀ i : ι, SymmetricFrobeniusAlgebra R (A i)) (j : ι) :
    (pi F).handleElem j = (F j).handleElem := by
  have hcomp : ∀ (i : ι) (z : A i ⊗[R] A i),
      LinearMap.mul' R (∀ k, A k)
        (TensorProduct.map (LinearMap.single R A i) (LinearMap.single R A i) z) =
        Pi.single i (LinearMap.mul' R (A i) z) := by
    intro i z
    induction z using TensorProduct.inductionOn with
    | tmul u v =>
      ext k
      by_cases hk : k = i
      · subst hk; simp
      · simp [Pi.single_eq_of_ne hk]
    | add z₁ z₂ h₁ h₂ => simp [h₁, h₂, Pi.single_add]
  simp only [pi, handleElem, map_sum, hcomp, Finset.sum_apply]
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hij; exact Pi.single_eq_of_ne (Ne.symm hij) _
  · intro hj; exact absurd (Finset.mem_univ j) hj

@[simp]
theorem pi_genusEval {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*}
    [∀ i, Ring (A i)] [∀ i, Algebra R (A i)]
    (F : ∀ i : ι, SymmetricFrobeniusAlgebra R (A i)) (g : ℕ) :
    (pi F).genusEval g = ∑ i : ι, (F i).genusEval g := by
  simp [genusEval]

end Products

section TensorAndBaseChange

variable {R A B : Type*} [CommRing R] [Ring A] [Algebra R A] [Ring B] [Algebra R B]

/-- **Tensor product** of two symmetric Frobenius algebras `A ⊗[R] B`, corresponding to the
disjoint-union product of 2D TQFTs. -/
def tensor (F₁ : SymmetricFrobeniusAlgebra R A) (F₂ : SymmetricFrobeniusAlgebra R B) :
    SymmetricFrobeniusAlgebra R (A ⊗[R] B) where
  counit :=
    (TensorProduct.lid R R).toLinearMap ∘ₗ TensorProduct.map F₁.counit F₂.counit
  casimirElem :=
    TensorProduct.tensorTensorTensorComm R A A B B (F₁.casimirElem ⊗ₜ[R] F₂.casimirElem)
  counit_mul_comm x y := by
    let ε : A ⊗[R] B →ₗ[R] R :=
      (TensorProduct.lid R R).toLinearMap ∘ₗ TensorProduct.map F₁.counit F₂.counit
    have htmul : ∀ a₁ a₂ : A, ∀ b₁ b₂ : B,
        ε ((a₁ ⊗ₜ[R] b₁) * (a₂ ⊗ₜ[R] b₂)) = ε ((a₂ ⊗ₜ[R] b₂) * (a₁ ⊗ₜ[R] b₁)) := by
      intro a₁ a₂ b₁ b₂
      simp [ε, Algebra.TensorProduct.tmul_mul_tmul, F₁.counit_mul_comm, F₂.counit_mul_comm]
    change ε (x * y) = ε (y * x)
    induction x using TensorProduct.inductionOn with
    | tmul a₁ b₁ =>
      induction y using TensorProduct.inductionOn with
      | tmul a₂ b₂ => exact htmul a₁ a₂ b₁ b₂
      | add y₁ y₂ hy₁ hy₂ => simp [mul_add, add_mul, hy₁, hy₂]
    | add x₁ x₂ hx₁ hx₂ => simp [mul_add, add_mul, hx₁, hx₂]
  leftContract_leftAct_casimir x := by
    let ε : A ⊗[R] B →ₗ[R] R :=
      (TensorProduct.lid R R).toLinearMap ∘ₗ TensorProduct.map F₁.counit F₂.counit
    have hstep : ∀ (a : A) (b : B) (z₁ : A ⊗[R] A) (z₂ : B ⊗[R] B),
        leftContract ε
          (leftAct (R := R) (a ⊗ₜ[R] b)
            (TensorProduct.tensorTensorTensorComm R A A B B (z₁ ⊗ₜ[R] z₂))) =
          leftContract F₁.counit (leftAct (R := R) a z₁) ⊗ₜ[R]
            leftContract F₂.counit (leftAct (R := R) b z₂) := by
      intro a b z₁ z₂
      induction z₁ using TensorProduct.inductionOn with
      | tmul u₁ v₁ =>
        induction z₂ using TensorProduct.inductionOn with
        | tmul u₂ v₂ =>
          simp only [TensorProduct.tensorTensorTensorComm_tmul, leftAct_tmul,
            Algebra.TensorProduct.tmul_mul_tmul, leftContract_tmul, ε, LinearMap.comp_apply,
            TensorProduct.map_tmul, LinearEquiv.coe_toLinearMap, TensorProduct.lid_tmul,
            smul_eq_mul, TensorProduct.smul_tmul', TensorProduct.tmul_smul, mul_smul]
          rw [smul_comm]
        | add w₁ w₂ hw₁ hw₂ =>
          simp [TensorProduct.tmul_add, hw₁, hw₂]
      | add w₁ w₂ hw₁ hw₂ =>
        simp [TensorProduct.add_tmul, hw₁, hw₂]
    change leftContract ε
      (leftAct (R := R) x
        (TensorProduct.tensorTensorTensorComm R A A B B (F₁.casimirElem ⊗ₜ[R] F₂.casimirElem))) =
      x
    induction x using TensorProduct.inductionOn with
    | tmul a b =>
      rw [hstep, F₁.leftContract_leftAct_casimir, F₂.leftContract_leftAct_casimir]
    | add x₁ x₂ h₁ h₂ =>
      rw [leftAct_add, map_add, h₁, h₂]
  rightContract_rightAct_casimir x := by
    let ε : A ⊗[R] B →ₗ[R] R :=
      (TensorProduct.lid R R).toLinearMap ∘ₗ TensorProduct.map F₁.counit F₂.counit
    have hstep : ∀ (a : A) (b : B) (z₁ : A ⊗[R] A) (z₂ : B ⊗[R] B),
        rightContract ε
          (rightAct (R := R) (a ⊗ₜ[R] b)
            (TensorProduct.tensorTensorTensorComm R A A B B (z₁ ⊗ₜ[R] z₂))) =
          rightContract F₁.counit (rightAct (R := R) a z₁) ⊗ₜ[R]
            rightContract F₂.counit (rightAct (R := R) b z₂) := by
      intro a b z₁ z₂
      induction z₁ using TensorProduct.inductionOn with
      | tmul u₁ v₁ =>
        induction z₂ using TensorProduct.inductionOn with
        | tmul u₂ v₂ =>
          simp only [TensorProduct.tensorTensorTensorComm_tmul, rightAct_tmul,
            Algebra.TensorProduct.tmul_mul_tmul, rightContract_tmul, ε, LinearMap.comp_apply,
            TensorProduct.map_tmul, LinearEquiv.coe_toLinearMap, TensorProduct.lid_tmul,
            smul_eq_mul, TensorProduct.smul_tmul', TensorProduct.tmul_smul, mul_smul]
          rw [smul_comm]
        | add w₁ w₂ hw₁ hw₂ =>
          simp [TensorProduct.tmul_add, hw₁, hw₂]
      | add w₁ w₂ hw₁ hw₂ =>
        simp [TensorProduct.add_tmul, hw₁, hw₂]
    change rightContract ε
      (rightAct (R := R) x
        (TensorProduct.tensorTensorTensorComm R A A B B (F₁.casimirElem ⊗ₜ[R] F₂.casimirElem))) =
      x
    induction x using TensorProduct.inductionOn with
    | tmul a b =>
      rw [hstep, F₁.rightContract_rightAct_casimir, F₂.rightContract_rightAct_casimir]
    | add x₁ x₂ h₁ h₂ =>
      rw [rightAct_add, map_add, h₁, h₂]

@[simp]
theorem tensor_counit_tmul (F₁ : SymmetricFrobeniusAlgebra R A)
    (F₂ : SymmetricFrobeniusAlgebra R B) (a : A) (b : B) :
    (F₁.tensor F₂).counit (a ⊗ₜ[R] b) = F₁.counit a * F₂.counit b :=
  rfl

@[simp]
theorem tensor_handleElem (F₁ : SymmetricFrobeniusAlgebra R A)
    (F₂ : SymmetricFrobeniusAlgebra R B) :
    (F₁.tensor F₂).handleElem = F₁.handleElem ⊗ₜ[R] F₂.handleElem := by
  have hstep : ∀ (z₁ : A ⊗[R] A) (z₂ : B ⊗[R] B),
      LinearMap.mul' R (A ⊗[R] B)
        (TensorProduct.tensorTensorTensorComm R A A B B (z₁ ⊗ₜ[R] z₂)) =
        LinearMap.mul' R A z₁ ⊗ₜ[R] LinearMap.mul' R B z₂ := by
    intro z₁ z₂
    induction z₁ using TensorProduct.inductionOn with
    | tmul u₁ v₁ =>
      induction z₂ using TensorProduct.inductionOn with
      | tmul u₂ v₂ => simp [Algebra.TensorProduct.tmul_mul_tmul]
      | add w₁ w₂ hw₁ hw₂ => simp [TensorProduct.tmul_add, hw₁, hw₂]
    | add w₁ w₂ hw₁ hw₂ => simp [TensorProduct.add_tmul, hw₁, hw₂]
  exact hstep F₁.casimirElem F₂.casimirElem

/-- **Multiplicativity of genus evaluation under tensor product**:
`Z_{A ⊗ B}(Σ_g) = Z_A(Σ_g) * Z_B(Σ_g)`. -/
@[simp]
theorem tensor_genusEval (F₁ : SymmetricFrobeniusAlgebra R A)
    (F₂ : SymmetricFrobeniusAlgebra R B) (g : ℕ) :
    (F₁.tensor F₂).genusEval g = F₁.genusEval g * F₂.genusEval g := by
  rw [genusEval, tensor_handleElem, Algebra.TensorProduct.tmul_pow, tensor_counit_tmul]
  rfl

/-- Canonical `R`-linear map pushing a tensor `A ⊗[R] A` along scalar extension `R → S`
into `(S ⊗[R] A) ⊗[S] (S ⊗[R] A)`. -/
def baseChangeCasimirMap (S : Type*) [CommRing S] [Algebra R S] :
    A ⊗[R] A →ₗ[R] (S ⊗[R] A) ⊗[S] (S ⊗[R] A) :=
  TensorProduct.lift
    { toFun := fun u =>
        { toFun := fun v => ((1 : S) ⊗ₜ[R] u) ⊗ₜ[S] ((1 : S) ⊗ₜ[R] v)
          map_add' := fun v₁ v₂ => by simp [TensorProduct.tmul_add]
          map_smul' := fun r v => by
            simp only [RingHom.id_apply, TensorProduct.tmul_smul, ← algebraMap_smul S r] }
      map_add' := fun u₁ u₂ => by ext v; simp [TensorProduct.tmul_add, TensorProduct.add_tmul]
      map_smul' := fun r u => by
        ext v
        simp only [LinearMap.coe_mk, AddHom.coe_mk, RingHom.id_apply, LinearMap.smul_apply,
          TensorProduct.tmul_smul, ← algebraMap_smul S r, TensorProduct.smul_tmul'] }

@[simp]
theorem baseChangeCasimirMap_tmul (S : Type*) [CommRing S] [Algebra R S] (u v : A) :
    baseChangeCasimirMap (R := R) S (u ⊗ₜ[R] v) = ((1 : S) ⊗ₜ[R] u) ⊗ₜ[S] ((1 : S) ⊗ₜ[R] v) :=
  rfl

/-- The underlying `R`-linear base-change counit on `S ⊗[R] A`, sending `s ⊗ₜ a` to
`s * algebraMap R S (F.counit a)`. -/
def baseChangeCounitR (S : Type*) [CommRing S] [Algebra R S]
    (F : SymmetricFrobeniusAlgebra R A) : S ⊗[R] A →ₗ[R] S :=
  TensorProduct.lift
    { toFun := fun s =>
        { toFun := fun a => s * algebraMap R S (F.counit a)
          map_add' := fun a₁ a₂ => by simp [mul_add]
          map_smul' := fun r a => by
            rw [map_smul, smul_eq_mul, map_mul, RingHom.id_apply, Algebra.smul_def]
            ring }
      map_add' := fun s₁ s₂ => by ext a; simp [add_mul]
      map_smul' := fun r s => by
        ext a
        simp only [LinearMap.coe_mk, AddHom.coe_mk, Algebra.smul_def, LinearMap.smul_apply,
          RingHom.id_apply]
        ring }

@[simp]
theorem baseChangeCounitR_tmul (S : Type*) [CommRing S] [Algebra R S]
    (F : SymmetricFrobeniusAlgebra R A) (s : S) (a : A) :
    baseChangeCounitR S F (s ⊗ₜ[R] a) = s * algebraMap R S (F.counit a) :=
  rfl

/-- The `S`-linear base-change counit on `S ⊗[R] A`, sending `s ⊗ₜ a` to
`s * algebraMap R S (F.counit a)`. -/
def baseChangeCounit (S : Type*) [CommRing S] [Algebra R S]
    (F : SymmetricFrobeniusAlgebra R A) : S ⊗[R] A →ₗ[S] S where
  toFun := baseChangeCounitR S F
  map_add' := map_add (baseChangeCounitR S F)
  map_smul' s x := by
    induction x using TensorProduct.inductionOn with
    | tmul s' a =>
      simp only [TensorProduct.smul_tmul', smul_eq_mul, RingHom.id_apply,
        baseChangeCounitR_tmul, mul_assoc]
    | add x₁ x₂ h₁ h₂ =>
      simp only [smul_add, map_add, h₁, h₂, RingHom.id_apply, smul_eq_mul, mul_add]

@[simp]
theorem baseChangeCounit_tmul (S : Type*) [CommRing S] [Algebra R S]
    (F : SymmetricFrobeniusAlgebra R A) (s : S) (a : A) :
    baseChangeCounit S F (s ⊗ₜ[R] a) = s * algebraMap R S (F.counit a) :=
  rfl

/-- **Base change** of a symmetric Frobenius algebra `F` along a commutative `R`-algebra `S`:
`S ⊗[R] A` is a symmetric Frobenius `S`-algebra with
`counit (s ⊗ₜ a) = s * algebraMap R S (ε a)`. -/
def baseChange (S : Type*) [CommRing S] [Algebra R S]
    (F : SymmetricFrobeniusAlgebra R A) :
    SymmetricFrobeniusAlgebra S (S ⊗[R] A) where
  counit := baseChangeCounit S F
  casimirElem := baseChangeCasimirMap S F.casimirElem
  counit_mul_comm x y := by
    have htmul : ∀ (s₁ s₂ : S) (a₁ a₂ : A),
        (s₁ * s₂) * algebraMap R S (F.counit (a₁ * a₂)) =
          (s₂ * s₁) * algebraMap R S (F.counit (a₂ * a₁)) := by
      intro s₁ s₂ a₁ a₂
      rw [mul_comm s₁ s₂, F.counit_mul_comm]
    induction x using TensorProduct.inductionOn with
    | tmul s₁ a₁ =>
      induction y using TensorProduct.inductionOn with
      | tmul s₂ a₂ =>
        simpa [Algebra.TensorProduct.tmul_mul_tmul] using htmul s₁ s₂ a₁ a₂
      | add y₁ y₂ hy₁ hy₂ => simp [mul_add, add_mul, hy₁, hy₂]
    | add x₁ x₂ hx₁ hx₂ => simp [mul_add, add_mul, hx₁, hx₂]
  leftContract_leftAct_casimir x := by
    have hstep : ∀ (s : S) (a : A) (z : A ⊗[R] A),
        leftContract (baseChangeCounit S F)
          (leftAct (R := S) (s ⊗ₜ[R] a) (baseChangeCasimirMap S z)) =
          s ⊗ₜ[R] leftContract F.counit (leftAct (R := R) a z) := by
      intro s a z
      induction z using TensorProduct.inductionOn with
      | tmul u v =>
        simp only [baseChangeCasimirMap_tmul, leftAct_tmul, Algebra.TensorProduct.tmul_mul_tmul,
          mul_one, leftContract_tmul, baseChangeCounit_tmul]
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one, mul_comm s, ← Algebra.smul_def,
          TensorProduct.smul_tmul]
      | add z₁ z₂ h₁ h₂ => simp [TensorProduct.tmul_add, h₁, h₂]
    induction x using TensorProduct.inductionOn with
    | tmul s a => rw [hstep, F.leftContract_leftAct_casimir]
    | add x₁ x₂ h₁ h₂ => rw [leftAct_add, map_add, h₁, h₂]
  rightContract_rightAct_casimir x := by
    have hstep : ∀ (s : S) (a : A) (z : A ⊗[R] A),
        rightContract (baseChangeCounit S F)
          (rightAct (R := S) (s ⊗ₜ[R] a) (baseChangeCasimirMap S z)) =
          s ⊗ₜ[R] rightContract F.counit (rightAct (R := R) a z) := by
      intro s a z
      induction z using TensorProduct.inductionOn with
      | tmul u v =>
        simp only [baseChangeCasimirMap_tmul, rightAct_tmul, Algebra.TensorProduct.tmul_mul_tmul,
          one_mul, rightContract_tmul, baseChangeCounit_tmul]
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one, mul_comm s, ← Algebra.smul_def,
          TensorProduct.smul_tmul]
      | add z₁ z₂ h₁ h₂ => simp [TensorProduct.tmul_add, h₁, h₂]
    induction x using TensorProduct.inductionOn with
    | tmul s a => rw [hstep, F.rightContract_rightAct_casimir]
    | add x₁ x₂ h₁ h₂ => rw [rightAct_add, map_add, h₁, h₂]

@[simp]
theorem baseChange_counit_tmul (S : Type*) [CommRing S] [Algebra R S]
    (F : SymmetricFrobeniusAlgebra R A) (s : S) (a : A) :
    (F.baseChange S).counit (s ⊗ₜ[R] a) = s * algebraMap R S (F.counit a) :=
  rfl

@[simp]
theorem baseChange_handleElem (S : Type*) [CommRing S] [Algebra R S]
    (F : SymmetricFrobeniusAlgebra R A) :
    (F.baseChange S).handleElem = (1 : S) ⊗ₜ[R] F.handleElem := by
  have hstep : ∀ z : A ⊗[R] A,
      LinearMap.mul' S (S ⊗[R] A) (baseChangeCasimirMap S z) =
        (1 : S) ⊗ₜ[R] LinearMap.mul' R A z := by
    intro z
    induction z using TensorProduct.inductionOn with
    | tmul u v => simp [Algebra.TensorProduct.tmul_mul_tmul]
    | add z₁ z₂ h₁ h₂ => simp [TensorProduct.tmul_add, h₁, h₂]
  exact hstep F.casimirElem

/-- **Base-change compatibility of genus evaluation**:
`Z_{S ⊗_R A}(Σ_g) = algebraMap R S (Z_A(Σ_g))`. -/
@[simp]
theorem baseChange_genusEval (S : Type*) [CommRing S] [Algebra R S]
    (F : SymmetricFrobeniusAlgebra R A) (g : ℕ) :
    (F.baseChange S).genusEval g = algebraMap R S (F.genusEval g) := by
  rw [genusEval, baseChange_handleElem, Algebra.TensorProduct.tmul_pow, one_pow,
    baseChange_counit_tmul, one_mul]
  rfl

end TensorAndBaseChange

section MatrixAndGroupAlgebras

variable (R : Type*) [CommRing R]

/-- **Matrix algebra symmetric Frobenius structure** on `Matrix n n R`, with trace counit
`Matrix.traceLinearMap n R R` and Casimir element `∑ i, ∑ j, E_{i,j} ⊗ₜ E_{j,i}`. -/
def matrixFrob (n : Type*) [Fintype n] [DecidableEq n] :
    SymmetricFrobeniusAlgebra R (Matrix n n R) :=
  ofDualCoords (Finset.univ : Finset (n × n))
    (fun p => Matrix.single p.1 p.2 (1 : R))
    (fun p => Matrix.single p.2 p.1 (1 : R))
    (Matrix.traceLinearMap n R R)
    (fun X Y => Matrix.trace_mul_comm X Y)
    (fun X => by
      ext a b
      simp only [Matrix.traceLinearMap_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
      rw [Fintype.sum_prod_type]
      have hterm : ∀ i j : n,
          (X * Matrix.single i j (1 : R)).trace * Matrix.single j i (1 : R) a b =
            if j = a ∧ i = b then X a b else 0 := by
        intro i j
        rw [Matrix.trace_mul_comm, Matrix.trace_single_mul, one_smul, Matrix.single_apply]
        by_cases h : j = a ∧ i = b
        · rcases h with ⟨rfl, rfl⟩; simp
        · simp [h]
      simp_rw [hterm]
      rw [Finset.sum_eq_single b]
      · rw [Finset.sum_eq_single a]
        · simp
        · intro j _ hja; simp [hja]
        · intro ha; exact absurd (Finset.mem_univ a) ha
      · intro i _ hib
        apply Finset.sum_eq_zero
        intro j _
        simp [hib]
      · intro hb; exact absurd (Finset.mem_univ b) hb)
    (fun X => by
      ext a b
      simp only [Matrix.traceLinearMap_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
      rw [Fintype.sum_prod_type]
      have hterm : ∀ i j : n,
          (Matrix.single j i (1 : R) * X).trace * Matrix.single i j (1 : R) a b =
            if i = a ∧ j = b then X a b else 0 := by
        intro i j
        rw [Matrix.trace_single_mul, one_smul, Matrix.single_apply]
        by_cases h : i = a ∧ j = b
        · rcases h with ⟨rfl, rfl⟩; simp
        · simp [h]
      simp_rw [hterm]
      rw [Finset.sum_eq_single a]
      · rw [Finset.sum_eq_single b]
        · simp
        · intro j _ hjb; simp [hjb]
        · intro hb; exact absurd (Finset.mem_univ b) hb
      · intro i _ hia
        apply Finset.sum_eq_zero
        intro j _
        simp [hia]
      · intro ha; exact absurd (Finset.mem_univ a) ha)

@[simp]
theorem matrixFrob_counit (n : Type*) [Fintype n] [DecidableEq n] :
    (matrixFrob R n).counit = Matrix.traceLinearMap n R R :=
  rfl

/-- The handle element of `Matrix n n R` is `(Fintype.card n : R) • 1`. -/
@[simp]
theorem matrixFrob_handleElem (n : Type*) [Fintype n] [DecidableEq n] :
    (matrixFrob R n).handleElem = (Fintype.card n : R) • (1 : Matrix n n R) := by
  change LinearMap.mul' R (Matrix n n R)
    (∑ p : n × n, Matrix.single p.1 p.2 (1 : R) ⊗ₜ[R] Matrix.single p.2 p.1 (1 : R)) = _
  rw [map_sum, Fintype.sum_prod_type]
  ext a b
  simp only [LinearMap.mul'_apply, Matrix.sum_apply, Matrix.single_mul_single_same, one_mul,
    Matrix.single_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  by_cases hab : a = b
  · subst hab
    rw [Finset.sum_eq_single a]
    · simp
    · intro i _ hia
      apply Finset.sum_eq_zero
      intro j _
      simp [hia]
    · intro ha; exact absurd (Finset.mem_univ a) ha
  · simp only [hab, ↓reduceIte, mul_zero]
    apply Finset.sum_eq_zero
    intro i _
    apply Finset.sum_eq_zero
    intro j _
    by_cases hia : i = a
    · subst hia; simp [hab]
    · simp [hia]

/-- The closed genus-`g` 2D TQFT invariant of `Matrix n n R` is `n ^ (g + 1)`. -/
@[simp]
theorem matrixFrob_genusEval (n : Type*) [Fintype n] [DecidableEq n] (g : ℕ) :
    (matrixFrob R n).genusEval g = (Fintype.card n : R) ^ (g + 1) := by
  simp [genusEval, smul_pow, pow_succ]

/-- **Unconditional separability of matrix algebras**: for any nonempty finite index type `n`
with basepoint `i₀ : n`, `e = ∑ i : n, E_{i, i₀} ⊗ₜ E_{i₀, i}` is a separability idempotent of
`Matrix n n R` over ANY commutative ring `R` (without requiring `n` to be invertible!). -/
theorem matrix_separabilityIdempotent (n : Type*) [Fintype n] [DecidableEq n] (i₀ : n) :
    IsSeparabilityIdempotent R (Matrix n n R)
      (∑ i : n, Matrix.single i i₀ (1 : R) ⊗ₜ[R] Matrix.single i₀ i (1 : R)) where
  mul'_eq_one := by
    rw [map_sum]
    ext a b
    simp only [LinearMap.mul'_apply, Matrix.single_mul_single_same, one_mul, Matrix.sum_apply,
      Matrix.single_apply, Matrix.one_apply]
    by_cases hab : a = b
    · subst hab
      rw [Finset.sum_eq_single a]
      · simp
      · intro i _ hia; simp [hia]
      · intro ha; exact absurd (Finset.mem_univ a) ha
    · simp only [hab, ↓reduceIte]
      apply Finset.sum_eq_zero
      intro i _
      by_cases hia : i = a
      · subst hia; simp [hab]
      · simp [hia]
  leftAct_eq_rightAct X := by
    rw [map_sum, map_sum]
    have hmulL : ∀ i : n,
        X * Matrix.single i i₀ (1 : R) = ∑ k : n, X k i • Matrix.single k i₀ (1 : R) := by
      intro i
      ext a b
      simp only [Matrix.mul_apply, Matrix.single_apply, Matrix.sum_apply, Matrix.smul_apply,
        smul_eq_mul]
      by_cases hb : i₀ = b
      · subst hb
        rw [Finset.sum_eq_single i, Finset.sum_eq_single a]
        · simp
        · intro k _ hka; simp [hka]
        · intro ha; exact absurd (Finset.mem_univ a) ha
        · intro j _ hji; simp [hji.symm]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      · simp [hb]
    have hmulR : ∀ k : n,
        Matrix.single i₀ k (1 : R) * X = ∑ i : n, X k i • Matrix.single i₀ i (1 : R) := by
      intro k
      ext a b
      simp only [Matrix.mul_apply, Matrix.single_apply, Matrix.sum_apply, Matrix.smul_apply,
        smul_eq_mul]
      by_cases ha : i₀ = a
      · subst ha
        rw [Finset.sum_eq_single k, Finset.sum_eq_single b]
        · simp
        · intro i _ hib; simp [hib]
        · intro hb; exact absurd (Finset.mem_univ b) hb
        · intro j _ hjk; simp [hjk.symm]
        · intro hk; exact absurd (Finset.mem_univ k) hk
      · simp [ha]
    simp only [leftAct_tmul, rightAct_tmul, hmulL, hmulR, TensorProduct.sum_tmul,
      TensorProduct.tmul_sum, TensorProduct.smul_tmul', TensorProduct.tmul_smul]
    exact Finset.sum_comm

/-- The canonical counit `f ↦ f.coeff 1` on a finite group algebra `MonoidAlgebra R G`. -/
def groupAlgebraCounit (G : Type*) [Group G] : MonoidAlgebra R G →ₗ[R] R where
  toFun f := f.coeff 1
  map_add' f g := by simp
  map_smul' r f := by simp

@[simp]
theorem groupAlgebraCounit_apply (G : Type*) [Group G] (f : MonoidAlgebra R G) :
    groupAlgebraCounit R G f = f.coeff 1 :=
  rfl

/-- **Group algebra symmetric Frobenius structure** on `MonoidAlgebra R G` for a finite group `G`,
with trace `ε(f) = f.coeff 1` and Casimir element `∑ g : G, single g 1 ⊗ₜ single g⁻¹ 1`. -/
def groupAlgebraFrob (G : Type*) [Group G] [Fintype G] [DecidableEq G] :
    SymmetricFrobeniusAlgebra R (MonoidAlgebra R G) :=
  ofDualCoords (Finset.univ : Finset G)
    (fun g => MonoidAlgebra.single g (1 : R))
    (fun g => MonoidAlgebra.single g⁻¹ (1 : R))
    (groupAlgebraCounit R G)
    (fun f₁ f₂ => by
      simp only [groupAlgebraCounit_apply, MonoidAlgebra.coeff_mul]
      have h1 : ∀ x y : MonoidAlgebra R G,
          (x.coeff.sum fun m₁ r₁ => y.coeff.sum fun m₂ r₂ =>
            if m₁ * m₂ = (1 : G) then r₁ * r₂ else 0) =
            ∑ g : G, x.coeff g * y.coeff g⁻¹ := by
        intro x y
        rw [Finsupp.sum_fintype _ _ (by intro g; simp)]
        congr 1; ext g
        rw [Finsupp.sum_fintype _ _ (by intro h; simp)]
        rw [Finset.sum_eq_single g⁻¹]
        · simp
        · intro h _ hne
          have hmul : g * h ≠ 1 := fun h1 => hne (eq_inv_of_mul_eq_one_right h1)
          simp [hmul]
        · intro hg; exact absurd (Finset.mem_univ g⁻¹) hg
      rw [h1, h1]
      refine Fintype.sum_equiv (Equiv.inv G) _ _ fun g => ?_
      simp [mul_comm])
    (fun f => by
      simp only [groupAlgebraCounit_apply]
      have hcoeff : ∀ g : G,
          (f * MonoidAlgebra.single g (1 : R)).coeff 1 = f.coeff g⁻¹ := by
        intro g
        have h := MonoidAlgebra.coeff_mul_single_eq_coeff_mul (x := f) (m := g) (r := (1 : R))
          (m₁ := (1 : G)) g⁻¹ (by intro m' _; simp [mul_eq_one_iff_eq_inv])
        simp [h]
      simp_rw [hcoeff]
      ext h
      rw [MonoidAlgebra.coeff_sum]
      change (Finsupp.applyAddHom h)
        (∑ g : G, (f.coeff g⁻¹ • MonoidAlgebra.single g⁻¹ (1 : R)).coeff) = f.coeff h
      rw [map_sum]
      simp only [Finsupp.applyAddHom_apply, MonoidAlgebra.coeff_smul, MonoidAlgebra.coeff_single,
        Finsupp.smul_apply, smul_eq_mul, Finsupp.single_apply]
      rw [Finset.sum_eq_single h⁻¹]
      · simp
      · intro g _ hne
        have hne' : g⁻¹ ≠ h := fun heq => hne (by rw [← heq, inv_inv])
        simp [hne']
      · intro hh; exact absurd (Finset.mem_univ h⁻¹) hh)
    (fun f => by
      simp only [groupAlgebraCounit_apply]
      have hcoeff : ∀ g : G,
          (MonoidAlgebra.single g⁻¹ (1 : R) * f).coeff 1 = f.coeff g := by
        intro g
        rw [MonoidAlgebra.coeff_mul, Finsupp.sum_fintype _ _ (by intro a; simp)]
        rw [Finset.sum_eq_single g⁻¹]
        · rw [Finsupp.sum_fintype _ _ (by intro b; simp)]
          rw [Finset.sum_eq_single g]
          · simp
          · intro b _ hbg
            have hne : g⁻¹ * b ≠ 1 := fun h1 => hbg (inv_mul_eq_one.mp h1).symm
            simp [hne]
          · intro hg; exact absurd (Finset.mem_univ g) hg
        · intro a _ ha
          simp [MonoidAlgebra.coeff_single, ha.symm]
        · intro hg; exact absurd (Finset.mem_univ g⁻¹) hg
      simp_rw [hcoeff]
      ext h
      rw [MonoidAlgebra.coeff_sum]
      change (Finsupp.applyAddHom h)
        (∑ g : G, (f.coeff g • MonoidAlgebra.single g (1 : R)).coeff) = f.coeff h
      rw [map_sum]
      simp only [Finsupp.applyAddHom_apply, MonoidAlgebra.coeff_smul, MonoidAlgebra.coeff_single,
        Finsupp.smul_apply, smul_eq_mul, Finsupp.single_apply]
      rw [Finset.sum_eq_single h]
      · simp
      · intro g _ hgh; simp [hgh]
      · intro hh; exact absurd (Finset.mem_univ h) hh)

@[simp]
theorem groupAlgebraFrob_counit_apply (G : Type*) [Group G] [Fintype G] [DecidableEq G]
    (f : MonoidAlgebra R G) :
    (groupAlgebraFrob R G).counit f = f.coeff 1 :=
  rfl

/-- The handle element of `MonoidAlgebra R G` is `(Fintype.card G : R) • 1`. -/
@[simp]
theorem groupAlgebraFrob_handleElem (G : Type*) [Group G] [Fintype G] [DecidableEq G] :
    (groupAlgebraFrob R G).handleElem = (Fintype.card G : R) • (1 : MonoidAlgebra R G) := by
  simp only [groupAlgebraFrob, handleElem, ofDualCoords_casimirElem, map_sum, LinearMap.mul'_apply,
    MonoidAlgebra.single_mul_single, mul_inv_cancel, mul_one, Finset.sum_const, Finset.card_univ,
    ← MonoidAlgebra.one_def]
  rw [Nat.cast_smul_eq_nsmul]

/-- The closed genus-`g` 2D TQFT invariant of `MonoidAlgebra R G` is `|G| ^ g`. -/
@[simp]
theorem groupAlgebraFrob_genusEval (G : Type*) [Group G] [Fintype G] [DecidableEq G] (g : ℕ) :
    (groupAlgebraFrob R G).genusEval g = (Fintype.card G : R) ^ g := by
  simp [genusEval, MonoidAlgebra.one_def]

/-- **Maschke's separability idempotent** for `MonoidAlgebra R G`: when `|G|` is a unit `u : Rˣ`,
`(↑u⁻¹ : R) • ∑ g : G, single g 1 ⊗ₜ single g⁻¹ 1` is a separability idempotent. -/
theorem groupAlgebra_separabilityIdempotent (G : Type*) [Group G] [Fintype G]
    (u : Rˣ) (hu : (u : R) = (Fintype.card G : R)) :
    IsSeparabilityIdempotent R (MonoidAlgebra R G)
      ((↑u⁻¹ : R) •
        ∑ g : G, MonoidAlgebra.single g (1 : R) ⊗ₜ[R] MonoidAlgebra.single g⁻¹ (1 : R)) := by
  classical
  let uA : (MonoidAlgebra R G)ˣ := Units.map (algebraMap R (MonoidAlgebra R G)).toMonoidHom u
  have huA : (uA : MonoidAlgebra R G) = (groupAlgebraFrob R G).handleElem := by
    change algebraMap R (MonoidAlgebra R G) (u : R) = (groupAlgebraFrob R G).handleElem
    rw [groupAlgebraFrob_handleElem, hu, Algebra.algebraMap_eq_smul_one]
  have hsep := separabilityIdempotent_of_isUnit_handle (groupAlgebraFrob R G) uA huA
  have heq : leftAct (R := R) (↑uA⁻¹ : MonoidAlgebra R G) (groupAlgebraFrob R G).casimirElem =
      (↑u⁻¹ : R) •
        ∑ g : G, MonoidAlgebra.single g (1 : R) ⊗ₜ[R] MonoidAlgebra.single g⁻¹ (1 : R) := by
    have hinv : (↑uA⁻¹ : MonoidAlgebra R G) = (↑u⁻¹ : R) • (1 : MonoidAlgebra R G) := by
      change algebraMap R (MonoidAlgebra R G) (↑u⁻¹ : R) = _
      rw [Algebra.algebraMap_eq_smul_one]
    rw [hinv, leftAct_smul, leftAct_one, LinearMap.id_apply]
    rfl
  rwa [heq] at hsep

/-- **Maschke's splitting theorem** for finite group algebras via Frobenius separability:
if `IsUnit (Fintype.card G : R)`, every `R`-split surjection of `MonoidAlgebra R G`-modules
splits `MonoidAlgebra R G`-linearly. -/
theorem maschke_splitting {G M N : Type*} [Group G] [Fintype G]
    [AddCommGroup M] [Module R M] [Module (MonoidAlgebra R G) M]
    [IsScalarTower R (MonoidAlgebra R G) M]
    [AddCommGroup N] [Module R N] [Module (MonoidAlgebra R G) N]
    [IsScalarTower R (MonoidAlgebra R G) N]
    (hG : IsUnit (Fintype.card G : R))
    (π : M →ₗ[MonoidAlgebra R G] N) (hs : ∃ s : N →ₗ[R] M, ∀ n : N, π (s n) = n) :
    ∃ s' : N →ₗ[MonoidAlgebra R G] M, π ∘ₗ s' = LinearMap.id := by
  obtain ⟨u, hu⟩ := hG
  exact (groupAlgebra_separabilityIdempotent R G u hu).exists_linearMap_section π hs

end MatrixAndGroupAlgebras

end SymmetricFrobeniusAlgebra

/-! ### Section 8: Equivariant and universal Khovanov / Bar-Natan Frobenius algebras -/

/-- The **equivariant Khovanov / Bar-Natan Frobenius algebra** `KhFrobEq R h t ≅ R[X]/(X²-hX-t)`,
represented explicitly as the rank-2 free `R`-module with basis `{1, X}` where `⟨c₀, c₁⟩` denotes
`c₀ • 1 + c₁ • X`. -/
@[ext]
structure KhFrobEq (R : Type*) (h t : R) where
  /-- The coefficient of `1`. -/
  c₀ : R
  /-- The coefficient of `X`. -/
  c₁ : R

/-- The **universal Khovanov Frobenius algebra** `KhFrob R T ≅ R[X]/(X² - T)`, obtained by
specializing `KhFrobEq R h t` to `h = 0, t = T`. -/
abbrev KhFrob (R : Type*) [Zero R] (T : R) : Type _ :=
  KhFrobEq R 0 T

namespace KhFrobEq

section RingStructure

variable {R : Type*} [CommRing R] {h t : R}

instance instZero : Zero (KhFrobEq R h t) := ⟨⟨0, 0⟩⟩
instance instOne : One (KhFrobEq R h t) := ⟨⟨1, 0⟩⟩
instance instAdd : Add (KhFrobEq R h t) := ⟨fun x y => ⟨x.c₀ + y.c₀, x.c₁ + y.c₁⟩⟩
instance instNeg : Neg (KhFrobEq R h t) := ⟨fun x => ⟨-x.c₀, -x.c₁⟩⟩
instance instSub : Sub (KhFrobEq R h t) := ⟨fun x y => ⟨x.c₀ - y.c₀, x.c₁ - y.c₁⟩⟩
instance instMul : Mul (KhFrobEq R h t) :=
  ⟨fun x y => ⟨x.c₀ * y.c₀ + t * x.c₁ * y.c₁, x.c₀ * y.c₁ + x.c₁ * y.c₀ + h * x.c₁ * y.c₁⟩⟩
instance instSMul : SMul R (KhFrobEq R h t) := ⟨fun r x => ⟨r * x.c₀, r * x.c₁⟩⟩

@[simp] theorem c₀_zero : (0 : KhFrobEq R h t).c₀ = 0 := rfl
@[simp] theorem c₁_zero : (0 : KhFrobEq R h t).c₁ = 0 := rfl
@[simp] theorem c₀_one : (1 : KhFrobEq R h t).c₀ = 1 := rfl
@[simp] theorem c₁_one : (1 : KhFrobEq R h t).c₁ = 0 := rfl
@[simp] theorem c₀_add (x y : KhFrobEq R h t) : (x + y).c₀ = x.c₀ + y.c₀ := rfl
@[simp] theorem c₁_add (x y : KhFrobEq R h t) : (x + y).c₁ = x.c₁ + y.c₁ := rfl
@[simp] theorem c₀_neg (x : KhFrobEq R h t) : (-x).c₀ = -x.c₀ := rfl
@[simp] theorem c₁_neg (x : KhFrobEq R h t) : (-x).c₁ = -x.c₁ := rfl
@[simp] theorem c₀_sub (x y : KhFrobEq R h t) : (x - y).c₀ = x.c₀ - y.c₀ := rfl
@[simp] theorem c₁_sub (x y : KhFrobEq R h t) : (x - y).c₁ = x.c₁ - y.c₁ := rfl
@[simp] theorem c₀_mul (x y : KhFrobEq R h t) :
    (x * y).c₀ = x.c₀ * y.c₀ + t * x.c₁ * y.c₁ := rfl
@[simp] theorem c₁_mul (x y : KhFrobEq R h t) :
    (x * y).c₁ = x.c₀ * y.c₁ + x.c₁ * y.c₀ + h * x.c₁ * y.c₁ := rfl
@[simp] theorem c₀_smul (r : R) (x : KhFrobEq R h t) : (r • x).c₀ = r * x.c₀ := rfl
@[simp] theorem c₁_smul (r : R) (x : KhFrobEq R h t) : (r • x).c₁ = r * x.c₁ := rfl

instance instCommRing : CommRing (KhFrobEq R h t) where
  add_assoc a b c := by ext <;> simp <;> ring
  zero_add a := by ext <;> simp
  add_zero a := by ext <;> simp
  nsmul n x := ⟨n • x.c₀, n • x.c₁⟩
  nsmul_zero x := by ext <;> exact zero_nsmul _
  nsmul_succ n x := by ext <;> exact succ_nsmul _ _
  zsmul n x := ⟨n • x.c₀, n • x.c₁⟩
  zsmul_zero' x := by ext <;> exact zero_zsmul _
  zsmul_succ' n x := by ext <;> exact SubNegMonoid.zsmul_succ' n _
  zsmul_neg' n x := by ext <;> exact SubNegMonoid.zsmul_neg' n _
  neg_add_cancel a := by ext <;> simp
  add_comm a b := by ext <;> simp <;> ring
  sub_eq_add_neg a b := by ext <;> simp [sub_eq_add_neg]
  mul_assoc a b c := by ext <;> simp <;> ring
  one_mul a := by ext <;> simp
  mul_one a := by ext <;> simp
  left_distrib a b c := by ext <;> simp <;> ring
  right_distrib a b c := by ext <;> simp <;> ring
  zero_mul a := by ext <;> simp
  mul_zero a := by ext <;> simp
  mul_comm a b := by ext <;> simp <;> ring

instance instAlgebra : Algebra R (KhFrobEq R h t) where
  algebraMap :=
    { toFun := fun r => ⟨r, 0⟩
      map_one' := rfl
      map_mul' := fun r s => by ext <;> simp
      map_zero' := rfl
      map_add' := fun r s => by ext <;> simp }
  commutes' r x := mul_comm _ _
  smul_def' r x := by ext <;> simp

@[simp]
theorem c₀_algebraMap (r : R) : (algebraMap R (KhFrobEq R h t) r).c₀ = r :=
  rfl

@[simp]
theorem c₁_algebraMap (r : R) : (algebraMap R (KhFrobEq R h t) r).c₁ = 0 :=
  rfl

/-- The distinguished dot / polynomial generator `X ∈ KhFrobEq R h t`. -/
def X : KhFrobEq R h t := ⟨0, 1⟩

@[simp] theorem c₀_X : (X (h := h) (t := t)).c₀ = 0 := rfl
@[simp] theorem c₁_X : (X (h := h) (t := t)).c₁ = 1 := rfl

/-- Decomposition of every element `x : KhFrobEq R h t` in the basis `{1, X}`. -/
theorem eq_c₀_one_add_c₁_X (x : KhFrobEq R h t) :
    x = x.c₀ • (1 : KhFrobEq R h t) + x.c₁ • X := by
  ext <;> simp

/-- The defining quadratic relation `X ^ 2 = h • X + t • 1` in `KhFrobEq R h t`. -/
theorem X_sq : (X (h := h) (t := t)) ^ 2 = h • X + t • (1 : KhFrobEq R h t) := by
  rw [sq]
  ext <;> simp

/-- For `KhFrob R T = KhFrobEq R 0 T`, the quadratic relation simplifies to `X ^ 2 = T • 1`. -/
theorem khFrob_X_sq {T : R} :
    (X (h := (0 : R)) (t := T)) ^ 2 = T • (1 : KhFrob R T) := by
  rw [X_sq, zero_smul, zero_add]

/-- The canonical `R`-basis `{1, X}` of `KhFrobEq R h t` indexed by `Fin 2`. -/
def basis : Module.Basis (Fin 2) R (KhFrobEq R h t) :=
  Module.Basis.ofEquivFun
    { toFun := fun x i => if i = 0 then x.c₀ else x.c₁
      map_add' := fun x y => by ext i; by_cases hi : i = 0 <;> simp [hi]
      map_smul' := fun r x => by ext i; by_cases hi : i = 0 <;> simp [hi]
      invFun := fun f => ⟨f 0, f 1⟩
      left_inv := fun x => by ext <;> simp
      right_inv := fun f => by ext i; fin_cases i <;> simp }

@[simp]
theorem basis_zero : basis (R := R) (h := h) (t := t) 0 = 1 := by
  ext <;> simp [basis]

@[simp]
theorem basis_one : basis (R := R) (h := h) (t := t) 1 = X := by
  ext <;> simp [basis]

/-- Universal property of `KhFrobEq R h t`: any element `a` of a commutative `R`-algebra `B`
satisfying `a ^ 2 = h • a + t • 1` induces a unique `R`-algebra homomorphism
`KhFrobEq R h t →ₐ[R] B` sending `X` to `a`. -/
def lift {B : Type*} [CommRing B] [Algebra R B] (a : B)
    (ha : a ^ 2 = h • a + t • (1 : B)) : KhFrobEq R h t →ₐ[R] B where
  toFun x := algebraMap R B x.c₀ + x.c₁ • a
  map_one' := by simp
  map_mul' x y := by
    simp only [c₀_mul, c₁_mul, map_add, map_mul, add_smul]
    have ha2 : a * a = h • a + t • (1 : B) := by simpa [sq] using ha
    calc
      algebraMap R B x.c₀ * algebraMap R B y.c₀ +
          algebraMap R B t * algebraMap R B x.c₁ * algebraMap R B y.c₁ +
          ((x.c₀ * y.c₁) • a + (x.c₁ * y.c₀) • a + (h * x.c₁ * y.c₁) • a)
          = algebraMap R B x.c₀ * algebraMap R B y.c₀ +
            (x.c₀ * y.c₁) • a + (x.c₁ * y.c₀) • a +
            (x.c₁ * y.c₁) • (h • a + t • (1 : B)) := by
              simp only [Algebra.smul_def, map_mul]
              ring
      _ = algebraMap R B x.c₀ * algebraMap R B y.c₀ +
            (x.c₀ * y.c₁) • a + (x.c₁ * y.c₀) • a + (x.c₁ * y.c₁) • (a * a) := by
              rw [← ha2]
      _ = (algebraMap R B x.c₀ + x.c₁ • a) * (algebraMap R B y.c₀ + y.c₁ • a) := by
              simp only [Algebra.smul_def, map_mul]
              ring
  map_zero' := by simp
  map_add' x y := by simp only [c₀_add, c₁_add, map_add, add_smul]; ring
  commutes' r := by simp

@[simp]
theorem lift_X {B : Type*} [CommRing B] [Algebra R B] (a : B)
    (ha : a ^ 2 = h • a + t • (1 : B)) :
    lift (h := h) (t := t) a ha X = a := by
  simp [lift]

/-- Extensionality for `R`-algebra homomorphisms out of `KhFrobEq R h t`: two homomorphisms
agree iff they agree on `X`. -/
theorem algHom_ext {B : Type*} [CommRing B] [Algebra R B]
    {f g : KhFrobEq R h t →ₐ[R] B} (hX : f X = g X) : f = g := by
  ext x
  rw [eq_c₀_one_add_c₁_X x, map_add, map_add, map_smul, map_smul, map_smul, map_smul,
    map_one, map_one, hX]

/-- **Polynomial quotient presentation**: `R[X] / (X² - h X - t) ≃ₐ[R] KhFrobEq R h t`. -/
def algEquivQuotient (R : Type*) [CommRing R] (h t : R) :
    (R[X] ⧸ Ideal.span ({Polynomial.X ^ 2 - Polynomial.C h * Polynomial.X - Polynomial.C t} :
      Set R[X])) ≃ₐ[R] KhFrobEq R h t := by
  let P : R[X] := Polynomial.X ^ 2 - Polynomial.C h * Polynomial.X - Polynomial.C t
  let I : Ideal R[X] := Ideal.span ({P} : Set R[X])
  have hP_eval : Polynomial.aeval (X (h := h) (t := t)) P = 0 := by
    simp only [P, map_sub, map_pow, map_mul, Polynomial.aeval_X, Polynomial.aeval_C,
      ← Algebra.smul_def, X_sq]
    rw [sub_eq_zero, add_sub_cancel_left]
    simp [Algebra.smul_def]
  let toMap : (R[X] ⧸ I) →ₐ[R] KhFrobEq R h t :=
    Ideal.Quotient.liftₐ I (Polynomial.aeval (X (h := h) (t := t))) fun p hp => by
      rw [Ideal.mem_span_singleton] at hp
      obtain ⟨q, rfl⟩ := hp
      simp [hP_eval]
  have hmk_sq :
      (Ideal.Quotient.mkₐ R I Polynomial.X) ^ 2 =
        h • Ideal.Quotient.mkₐ R I Polynomial.X + t • (1 : R[X] ⧸ I) := by
    have hzero : Ideal.Quotient.mkₐ R I P = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton P))
    have hsub :
        (Ideal.Quotient.mkₐ R I Polynomial.X) ^ 2 -
          h • Ideal.Quotient.mkₐ R I Polynomial.X - t • (1 : R[X] ⧸ I) = 0 := by
      simpa [P, Polynomial.C_eq_algebraMap, Algebra.smul_def] using hzero
    calc
      (Ideal.Quotient.mkₐ R I Polynomial.X) ^ 2
          = ((Ideal.Quotient.mkₐ R I Polynomial.X) ^ 2 -
              h • Ideal.Quotient.mkₐ R I Polynomial.X - t • (1 : R[X] ⧸ I)) +
              (h • Ideal.Quotient.mkₐ R I Polynomial.X + t • (1 : R[X] ⧸ I)) := by ring
      _ = h • Ideal.Quotient.mkₐ R I Polynomial.X + t • (1 : R[X] ⧸ I) := by
            rw [hsub, zero_add]
  let invMap : KhFrobEq R h t →ₐ[R] (R[X] ⧸ I) :=
    lift (Ideal.Quotient.mkₐ R I Polynomial.X) hmk_sq
  refine AlgEquiv.ofAlgHom toMap invMap ?_ ?_
  · apply algHom_ext
    simp only [AlgHom.comp_apply, AlgHom.id_apply, toMap, invMap, lift_X]
    change Ideal.Quotient.lift I (Polynomial.aeval (X (h := h) (t := t))).toRingHom _
      (Ideal.Quotient.mk I Polynomial.X) = X
    rw [Ideal.Quotient.lift_mk]
    simp
  · apply Ideal.Quotient.algHom_ext
    apply Polynomial.algHom_ext
    simp only [AlgHom.comp_apply, AlgHom.id_apply, toMap, invMap]
    change lift (Ideal.Quotient.mkₐ R I Polynomial.X) hmk_sq
      (Ideal.Quotient.lift I (Polynomial.aeval (X (h := h) (t := t))).toRingHom _
        (Ideal.Quotient.mk I Polynomial.X)) = Ideal.Quotient.mkₐ R I Polynomial.X
    rw [Ideal.Quotient.lift_mk]
    simp

/-- **Polynomial quotient presentation for `KhFrob R T`**:
`R[X] / (X² - T) ≃ₐ[R] KhFrob R T`. -/
def khFrobAlgEquivQuotient (R : Type*) [CommRing R] (T : R) :
    (R[X] ⧸ Ideal.span ({Polynomial.X ^ 2 - Polynomial.C T} : Set R[X])) ≃ₐ[R] KhFrob R T := by
  have hP : Polynomial.X ^ 2 - Polynomial.C (0 : R) * Polynomial.X - Polynomial.C T =
      Polynomial.X ^ 2 - Polynomial.C T := by
    simp
  rw [← hP]
  exact algEquivQuotient R 0 T

end RingStructure

section FrobeniusStructure

variable (R : Type*) [CommRing R] (h t : R)

/-- The canonical Frobenius counit `ε(c₀ + c₁ X) = c₁` on `KhFrobEq R h t`. -/
def counitLinearMap : KhFrobEq R h t →ₗ[R] R where
  toFun x := x.c₁
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
theorem counitLinearMap_apply (x : KhFrobEq R h t) :
    counitLinearMap R h t x = x.c₁ :=
  rfl

/-- The **symmetric Frobenius algebra structure** `khFrobEqFrob R h t` on `KhFrobEq R h t`, with
counit `ε(1) = 0, ε(X) = 1` and Casimir element `1 ⊗ₜ X + X ⊗ₜ 1 - h • (1 ⊗ₜ 1)`. -/
def frob : SymmetricFrobeniusAlgebra R (KhFrobEq R h t) where
  counit := counitLinearMap R h t
  casimirElem :=
    (1 : KhFrobEq R h t) ⊗ₜ[R] X + X ⊗ₜ[R] (1 : KhFrobEq R h t) -
      h • ((1 : KhFrobEq R h t) ⊗ₜ[R] (1 : KhFrobEq R h t))
  counit_mul_comm x y := by rw [mul_comm]
  leftContract_leftAct_casimir x := by
    simp only [map_sub, map_add, map_smul, leftAct_tmul, leftContract_tmul, counitLinearMap_apply]
    ext <;> simp
  rightContract_rightAct_casimir x := by
    simp only [map_sub, map_add, map_smul, rightAct_tmul, rightContract_tmul, counitLinearMap_apply]
    ext <;> simp

/-- The symmetric Frobenius algebra structure on `KhFrob R T = KhFrobEq R 0 T`. -/
abbrev khFrobFrob (T : R) : SymmetricFrobeniusAlgebra R (KhFrob R T) :=
  frob R 0 T

variable {R h t}

@[simp]
theorem frob_counit_apply (x : KhFrobEq R h t) : (frob R h t).counit x = x.c₁ :=
  rfl

@[simp]
theorem frob_counit_one : (frob R h t).counit 1 = 0 :=
  rfl

@[simp]
theorem frob_counit_X : (frob R h t).counit X = 1 :=
  rfl

theorem frob_casimirElem :
    (frob R h t).casimirElem =
      (1 : KhFrobEq R h t) ⊗ₜ[R] X + X ⊗ₜ[R] (1 : KhFrobEq R h t) -
        h • ((1 : KhFrobEq R h t) ⊗ₜ[R] (1 : KhFrobEq R h t)) :=
  rfl

theorem khFrobFrob_casimirElem {T : R} :
    (khFrobFrob R T).casimirElem =
      (1 : KhFrob R T) ⊗ₜ[R] X + X ⊗ₜ[R] (1 : KhFrob R T) := by
  simp [khFrobFrob, frob_casimirElem]

/-- Comultiplication of `1` in `KhFrobEq R h t`: `Δ(1) = 1 ⊗ X + X ⊗ 1 - h • (1 ⊗ 1)`. -/
theorem frob_frobComul_one :
    (frob R h t).frobComul 1 =
      (1 : KhFrobEq R h t) ⊗ₜ[R] X + X ⊗ₜ[R] (1 : KhFrobEq R h t) -
        h • ((1 : KhFrobEq R h t) ⊗ₜ[R] (1 : KhFrobEq R h t)) := by
  simp [frob_casimirElem]

/-- Comultiplication of `X` in `KhFrobEq R h t`: `Δ(X) = X ⊗ X + t • (1 ⊗ 1)`. -/
theorem frob_frobComul_X :
    (frob R h t).frobComul X =
      X ⊗ₜ[R] X + t • ((1 : KhFrobEq R h t) ⊗ₜ[R] (1 : KhFrobEq R h t)) := by
  rw [SymmetricFrobeniusAlgebra.frobComul_apply, frob_casimirElem]
  simp only [map_sub, map_add, map_smul, leftAct_tmul, mul_one]
  have hXX : (X (h := h) (t := t)) * X = h • X + t • (1 : KhFrobEq R h t) := by
    simpa [sq] using X_sq (h := h) (t := t)
  rw [hXX, TensorProduct.add_tmul, TensorProduct.smul_tmul', TensorProduct.smul_tmul',
    ← TensorProduct.smul_tmul']
  abel

theorem khFrobFrob_frobComul_one {T : R} :
    (khFrobFrob R T).frobComul 1 =
      (1 : KhFrob R T) ⊗ₜ[R] X + X ⊗ₜ[R] (1 : KhFrob R T) := by
  simp [khFrobFrob, frob_casimirElem]

theorem khFrobFrob_frobComul_X {T : R} :
    (khFrobFrob R T).frobComul X =
      X ⊗ₜ[R] X + T • ((1 : KhFrob R T) ⊗ₜ[R] (1 : KhFrob R T)) :=
  frob_frobComul_X

/-- The dual basis to `{1, X}` in `KhFrobEq R h t` is `{X - h • 1, 1}`. -/
theorem frob_dualBasis_biorthogonal (i j : Fin 2) :
    (frob R h t).counit (basis i * (if j = 0 then X - h • (1 : KhFrobEq R h t) else 1)) =
      if i = j then 1 else 0 := by
  fin_cases i <;> fin_cases j <;> simp

/-- The handle element of `KhFrobEq R h t` is `2 • X - h • 1`. -/
theorem frob_handleElem :
    (frob R h t).handleElem = (2 : R) • X - h • (1 : KhFrobEq R h t) := by
  rw [SymmetricFrobeniusAlgebra.handleElem, frob_casimirElem]
  simp only [map_sub, map_add, map_smul, LinearMap.mul'_apply, one_mul, mul_one]
  ext
  · simp
  · simp; ring

/-- The handle element of `KhFrob R T` is `2 • X`. -/
theorem khFrobFrob_handleElem {T : R} :
    (khFrobFrob R T).handleElem = (2 : R) • (X : KhFrob R T) := by
  simp [khFrobFrob, frob_handleElem]

/-- The square of the handle element is `(h ^ 2 + 4 * t) • 1` (the quadratic discriminant). -/
theorem frob_handleElem_sq :
    (frob R h t).handleElem ^ 2 = (h ^ 2 + 4 * t) • (1 : KhFrobEq R h t) := by
  rw [frob_handleElem, sq]
  ext <;> simp <;> ring

/-- Even powers of the handle element are scalar multiples of `1`:
`handleElem ^ (2 * k) = (h ^ 2 + 4 * t) ^ k • 1`. -/
theorem frob_handleElem_pow_even (k : ℕ) :
    (frob R h t).handleElem ^ (2 * k) = (h ^ 2 + 4 * t) ^ k • (1 : KhFrobEq R h t) := by
  rw [pow_mul, frob_handleElem_sq, smul_pow, one_pow]

/-- Odd powers of the handle element satisfy
`handleElem ^ (2 * k + 1) = (h ^ 2 + 4 * t) ^ k • handleElem`. -/
theorem frob_handleElem_pow_odd (k : ℕ) :
    (frob R h t).handleElem ^ (2 * k + 1) = (h ^ 2 + 4 * t) ^ k • (frob R h t).handleElem := by
  rw [pow_succ, frob_handleElem_pow_even, smul_mul_assoc, one_mul]

/-- **Even-genus vanishing for `KhFrobEq R h t`**: every closed surface of even genus evaluates
to `0`. -/
theorem khFrobEq_genusEval_even_zero (k : ℕ) :
    (frob R h t).genusEval (2 * k) = 0 := by
  rw [SymmetricFrobeniusAlgebra.genusEval, frob_handleElem_pow_even, map_smul, frob_counit_one,
    smul_zero]

/-- **Odd-genus evaluation for `KhFrobEq R h t`**:
`Z(Σ_{2k+1}) = 2 * (h ^ 2 + 4 * t) ^ k`. -/
theorem khFrobEq_genusEval_odd (k : ℕ) :
    (frob R h t).genusEval (2 * k + 1) = 2 * (h ^ 2 + 4 * t) ^ k := by
  rw [SymmetricFrobeniusAlgebra.genusEval, frob_handleElem_pow_odd, map_smul, frob_handleElem]
  simp only [map_sub, map_smul, frob_counit_X, frob_counit_one, smul_eq_mul, mul_one, mul_zero,
    sub_zero]
  ring

/-- **Even-genus vanishing for `KhFrob R T`**: `Z(Σ_{2k}) = 0`. -/
theorem khFrob_genusEval_even_zero {T : R} (k : ℕ) :
    (khFrobFrob R T).genusEval (2 * k) = 0 :=
  khFrobEq_genusEval_even_zero k

/-- **Odd-genus evaluation for `KhFrob R T`**:
`Z(Σ_{2k+1}) = 2 ^ (2 * k + 1) * T ^ k`. -/
theorem khFrob_genusEval_odd {T : R} (k : ℕ) :
    (khFrobFrob R T).genusEval (2 * k + 1) = 2 ^ (2 * k + 1) * T ^ k := by
  rw [khFrobFrob, khFrobEq_genusEval_odd]
  have h4 : (0 : R) ^ 2 + 4 * T = 2 ^ 2 * T := by ring
  rw [h4, mul_pow, ← pow_mul, pow_succ']
  ring

/-- Sphere relation: `Z(S²) = 0`. -/
theorem khFrob_genusEval_zero {T : R} : (khFrobFrob R T).genusEval 0 = 0 :=
  khFrob_genusEval_even_zero 0

/-- Torus relation: `Z(T²) = 2`. -/
theorem khFrob_genusEval_one {T : R} : (khFrobFrob R T).genusEval 1 = 2 := by
  simpa using khFrob_genusEval_odd (T := T) 0

/-- Genus-3 evaluation: `Z(Σ₃) = 8 * T`. -/
theorem khFrob_genusEval_three {T : R} : (khFrobFrob R T).genusEval 3 = 8 * T := by
  have h := khFrob_genusEval_odd (T := T) 1
  norm_num at h
  exact h

/-- **Original Khovanov specialization (`T = 0`)**: every closed surface of genus `g ≥ 2`
evaluates to `0`. -/
theorem khFrob_zero_genusEval_ge_two {g : ℕ} (hg : 2 ≤ g) :
    (khFrobFrob R (0 : R)).genusEval g = 0 := by
  rcases Nat.even_or_odd g with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · rw [← two_mul]; exact khFrob_genusEval_even_zero k
  · have hk : k ≠ 0 := by omega
    rw [khFrob_genusEval_odd, zero_pow hk, mul_zero]

/-! #### Bar-Natan local cobordism relations: neck-cutting, dot migration, and 4Tu -/

/-- **Equivariant neck-cutting (NC) relation**:
`x = ε(x) • (X - h • 1) + ε(x * X) • 1` for every `x : KhFrobEq R h t`. -/
theorem khFrobEq_neck_cutting (x : KhFrobEq R h t) :
    x = (frob R h t).counit x • (X - h • (1 : KhFrobEq R h t)) +
      (frob R h t).counit (x * X) • (1 : KhFrobEq R h t) := by
  ext
  · simp; ring
  · simp

/-- **Bar-Natan neck-cutting (NC) relation** for `KhFrob R T`:
`x = ε(x) • X + ε(x * X) • 1`. -/
theorem khFrob_neck_cutting {T : R} (x : KhFrob R T) :
    x = (khFrobFrob R T).counit x • X + (khFrobFrob R T).counit (x * X) • (1 : KhFrob R T) := by
  simpa [khFrobFrob] using khFrobEq_neck_cutting (h := (0 : R)) (t := T) x

/-- Operator form of the Bar-Natan neck-cutting relation on `KhFrob R T`:
`id = (ε ·) • X + (ε (· * X)) • 1`. -/
theorem khFrob_neck_cutting_id {T : R} :
    (LinearMap.id : KhFrob R T →ₗ[R] KhFrob R T) =
      (khFrobFrob R T).counit.smulRight X +
        ((khFrobFrob R T).counit ∘ₗ LinearMap.mulRight R X).smulRight 1 := by
  apply LinearMap.ext
  intro x
  exact khFrob_neck_cutting x

/-- **Dot migration across a saddle / tube**: multiplying by `X` on the left tensor factor of
`Δ(x)` equals multiplying by `X` on the right tensor factor. -/
theorem khFrobEq_dot_migration (x : KhFrobEq R h t) :
    leftAct (R := R) X ((frob R h t).frobComul x) =
      rightAct (R := R) X ((frob R h t).frobComul x) := by
  rw [← (frob R h t).frobComul_mul_left, ← (frob R h t).frobComul_mul_right, mul_comm]

/-- Product-ring form of dot migration: `(X ⊗ₜ 1) * Δ(x) = (1 ⊗ₜ X) * Δ(x)`. -/
theorem khFrobEq_dot_migration_mul (x : KhFrobEq R h t) :
    ((X : KhFrobEq R h t) ⊗ₜ[R] (1 : KhFrobEq R h t)) * (frob R h t).frobComul x =
      ((1 : KhFrobEq R h t) ⊗ₜ[R] X) * (frob R h t).frobComul x := by
  have hL : ∀ z : KhFrobEq R h t ⊗[R] KhFrobEq R h t,
      ((X : KhFrobEq R h t) ⊗ₜ[R] (1 : KhFrobEq R h t)) * z = leftAct (R := R) X z := by
    intro z
    induction z using TensorProduct.inductionOn with
    | tmul u v => simp [Algebra.TensorProduct.tmul_mul_tmul]
    | add z₁ z₂ h₁ h₂ => simp [mul_add, h₁, h₂]
  have hR : ∀ z : KhFrobEq R h t ⊗[R] KhFrobEq R h t,
      ((1 : KhFrobEq R h t) ⊗ₜ[R] X) * z = rightAct (R := R) X z := by
    intro z
    induction z using TensorProduct.inductionOn with
    | tmul u v => simp [Algebra.TensorProduct.tmul_mul_tmul, mul_comm]
    | add z₁ z₂ h₁ h₂ => simp [mul_add, h₁, h₂]
  rw [hL, hR]
  exact khFrobEq_dot_migration x

/-- **Tube insertion** between two sheets represented by `R`-algebra homomorphisms
`f g : KhFrobEq R h t →ₐ[R] B` into a commutative `R`-algebra `B`: evaluating `casimirElem` via
`Algebra.TensorProduct.lift f g` yields `f X + g X - h • 1`. -/
def tubeInsertion {B : Type*} [CommRing B] [Algebra R B]
    (f g : KhFrobEq R h t →ₐ[R] B) : B :=
  Algebra.TensorProduct.lift f g (fun _ _ => Commute.all _ _) (frob R h t).casimirElem

theorem tubeInsertion_eq {B : Type*} [CommRing B] [Algebra R B]
    (f g : KhFrobEq R h t →ₐ[R] B) :
    tubeInsertion f g = f X + g X - h • (1 : B) := by
  simp [tubeInsertion, frob_casimirElem, add_comm]

/-- **Bar-Natan 4Tu (Four-Tube) relation**: for any four sheets `f₁, f₂, f₃, f₄` into a
commutative `R`-algebra `B`, attaching tubes satisfies
`T₁₂ + T₃₄ = T₁₃ + T₂₄`. -/
theorem khFrobEq_four_tube {B : Type*} [CommRing B] [Algebra R B]
    (f₁ f₂ f₃ f₄ : KhFrobEq R h t →ₐ[R] B) :
    tubeInsertion f₁ f₂ + tubeInsertion f₃ f₄ =
      tubeInsertion f₁ f₃ + tubeInsertion f₂ f₄ := by
  simp only [tubeInsertion_eq]
  ring

/-! #### Exact separability criterion for `KhFrobEq R h t` and `KhFrob R T` -/

/-- **Exact handle-unit characterization**: the handle element `2 • X - h • 1` of
`KhFrobEq R h t` is a unit if and only if the discriminant `h ^ 2 + 4 * t` is a unit in `R`. -/
theorem khFrobEq_isUnit_handleElem_iff :
    IsUnit (frob R h t).handleElem ↔ IsUnit (h ^ 2 + 4 * t) := by
  constructor
  · intro hu
    have hsq : IsUnit ((frob R h t).handleElem ^ 2) := hu.pow 2
    rw [frob_handleElem_sq] at hsq
    obtain ⟨v, hv⟩ := hsq
    have hmul : (↑v⁻¹ : KhFrobEq R h t) * ((h ^ 2 + 4 * t) • (1 : KhFrobEq R h t)) = 1 := by
      rw [← hv, Units.inv_mul]
    have hc₀ := congrArg KhFrobEq.c₀ hmul
    simp only [c₀_mul, c₀_smul, c₀_one, mul_one, c₁_smul, c₁_one, mul_zero, add_zero] at hc₀
    exact isUnit_iff_exists_inv'.mpr ⟨(↑v⁻¹ : KhFrobEq R h t).c₀, hc₀⟩
  · intro hd
    obtain ⟨u, hu⟩ := hd
    refine isUnit_iff_exists_inv.mpr ⟨(↑u⁻¹ : R) • (frob R h t).handleElem, ?_⟩
    rw [mul_smul_comm, ← sq, frob_handleElem_sq, smul_smul, mul_comm, ← hu, Units.mul_inv, one_smul]

/-- For `KhFrob R T`, the handle element `2 • X` is a unit iff `4 * T` is a unit in `R`. -/
theorem khFrob_isUnit_handleElem_iff {T : R} :
    IsUnit (khFrobFrob R T).handleElem ↔ IsUnit (4 * T) := by
  simpa [khFrobFrob] using khFrobEq_isUnit_handleElem_iff (h := (0 : R)) (t := T)

/-- Explicit separability idempotent of `KhFrobEq R h t` when the discriminant `h ^ 2 + 4 * t`
is a unit `u : Rˣ`:
`e = u⁻¹ • (2 • (X ⊗ X) - h • (1 ⊗ X + X ⊗ 1) + (h² + 2 t) • (1 ⊗ 1))`. -/
theorem khFrobEq_separabilityIdempotent (u : Rˣ) (hu : (u : R) = h ^ 2 + 4 * t) :
    IsSeparabilityIdempotent R (KhFrobEq R h t)
      ((↑u⁻¹ : R) • ((2 : R) • (X ⊗ₜ[R] X) -
        h • ((1 : KhFrobEq R h t) ⊗ₜ[R] X + X ⊗ₜ[R] (1 : KhFrobEq R h t)) +
        (h ^ 2 + 2 * t) • ((1 : KhFrobEq R h t) ⊗ₜ[R] (1 : KhFrobEq R h t)))) := by
  let hU : (KhFrobEq R h t)ˣ :=
    { val := (frob R h t).handleElem
      inv := (↑u⁻¹ : R) • (frob R h t).handleElem
      val_inv := by
        rw [mul_smul_comm, ← sq, frob_handleElem_sq, smul_smul, mul_comm, ← hu, Units.mul_inv,
          one_smul]
      inv_val := by
        rw [smul_mul_assoc, ← sq, frob_handleElem_sq, smul_smul, mul_comm, ← hu, Units.mul_inv,
          one_smul] }
  have hsep := separabilityIdempotent_of_isUnit_handle (frob R h t) hU rfl
  have heq : leftAct (R := R) (↑hU⁻¹ : KhFrobEq R h t) (frob R h t).casimirElem =
      (↑u⁻¹ : R) • ((2 : R) • (X ⊗ₜ[R] X) -
        h • ((1 : KhFrobEq R h t) ⊗ₜ[R] X + X ⊗ₜ[R] (1 : KhFrobEq R h t)) +
        (h ^ 2 + 2 * t) • ((1 : KhFrobEq R h t) ⊗ₜ[R] (1 : KhFrobEq R h t))) := by
    change leftAct (R := R) ((↑u⁻¹ : R) • (frob R h t).handleElem) (frob R h t).casimirElem = _
    rw [leftAct_smul]
    congr 1
    rw [frob_handleElem, leftAct_sub, leftAct_smul, leftAct_smul, leftAct_one, LinearMap.id_apply,
      ← SymmetricFrobeniusAlgebra.frobComul_apply, frob_frobComul_X, frob_casimirElem]
    simp only [smul_add, smul_sub, smul_smul]
    module
  rwa [heq] at hsep

end FrobeniusStructure

/-! ### Section 9: Karoubi envelope idempotents, general splitting, and Lee specialization -/

section KaroubiSplitting

variable {R : Type*} [CommRing R] {h t : R}

/-- First Karoubi idempotent `e_α = u⁻¹ • (X - β • 1)` associated to a factorization
`X² - h X - t = (X - α)(X - β)` with `u = α - β` invertible. -/
def karoubiIdem₁ (u : Rˣ) (β : R) : KhFrobEq R h t :=
  (↑u⁻¹ : R) • (X - β • (1 : KhFrobEq R h t))

/-- Second Karoubi idempotent `e_β = u⁻¹ • (α • 1 - X)` associated to a factorization
`X² - h X - t = (X - α)(X - β)` with `u = α - β` invertible. -/
def karoubiIdem₂ (u : Rˣ) (α : R) : KhFrobEq R h t :=
  (↑u⁻¹ : R) • (α • (1 : KhFrobEq R h t) - X)

theorem karoubiIdem₁_add_idem₂ {α β : R} (u : Rˣ) (hu : (u : R) = α - β) :
    karoubiIdem₁ (h := h) (t := t) u β + karoubiIdem₂ u α = 1 := by
  ext
  · simp only [karoubiIdem₁, karoubiIdem₂, c₀_add, c₀_smul, c₀_sub, c₀_X, c₀_one, mul_one,
      zero_sub, sub_zero]
    calc
      (↑u⁻¹ : R) * -β + (↑u⁻¹ : R) * α = (↑u⁻¹ : R) * (α - β) := by ring
      _ = (↑u⁻¹ : R) * (u : R) := by rw [hu]
      _ = 1 := Units.inv_mul u
  · simp [karoubiIdem₁, karoubiIdem₂]

theorem karoubiIdem₁_mul_idem₂ {α β : R} (u : Rˣ)
    (hsum : α + β = h) (hprod : α * β = -t) :
    karoubiIdem₁ (h := h) (t := t) u β * karoubiIdem₂ u α = 0 := by
  have ht : t = -(α * β) := by rw [hprod, neg_neg]
  ext <;> simp only [karoubiIdem₁, karoubiIdem₂, c₀_mul, c₁_mul, c₀_smul, c₁_smul, c₀_sub,
    c₁_sub, c₀_X, c₁_X, c₀_one, c₁_one, c₀_zero, c₁_zero, mul_one, mul_zero, zero_sub, sub_zero,
    ← hsum, ht] <;> ring

theorem karoubiIdem₂_mul_idem₁ {α β : R} (u : Rˣ)
    (hsum : α + β = h) (hprod : α * β = -t) :
    karoubiIdem₂ (h := h) (t := t) u α * karoubiIdem₁ u β = 0 := by
  rw [mul_comm]
  exact karoubiIdem₁_mul_idem₂ u hsum hprod

theorem karoubiIdem₁_mul_self {α β : R} (u : Rˣ) (hu : (u : R) = α - β)
    (hsum : α + β = h) (hprod : α * β = -t) :
    karoubiIdem₁ (h := h) (t := t) u β * karoubiIdem₁ u β = karoubiIdem₁ u β := by
  have h1 := congrArg (karoubiIdem₁ (h := h) (t := t) u β * ·)
    (karoubiIdem₁_add_idem₂ (h := h) (t := t) u hu)
  rw [mul_add, karoubiIdem₁_mul_idem₂ u hsum hprod, add_zero, mul_one] at h1
  exact h1

theorem karoubiIdem₂_mul_self {α β : R} (u : Rˣ) (hu : (u : R) = α - β)
    (hsum : α + β = h) (hprod : α * β = -t) :
    karoubiIdem₂ (h := h) (t := t) u α * karoubiIdem₂ u α = karoubiIdem₂ u α := by
  have h1 := congrArg (karoubiIdem₂ (h := h) (t := t) u α * ·)
    (karoubiIdem₁_add_idem₂ (h := h) (t := t) u hu)
  rw [mul_add, karoubiIdem₂_mul_idem₁ u hsum hprod, zero_add, mul_one] at h1
  exact h1

theorem X_mul_karoubiIdem₁ {α β : R} (u : Rˣ)
    (hsum : α + β = h) (hprod : α * β = -t) :
    X * karoubiIdem₁ (h := h) (t := t) u β = α • karoubiIdem₁ u β := by
  have ht : t = -(α * β) := by rw [hprod, neg_neg]
  ext <;> simp only [karoubiIdem₁, c₀_mul, c₁_mul, c₀_smul, c₁_smul, c₀_sub, c₁_sub, c₀_X, c₁_X,
    c₀_one, c₁_one, mul_one, mul_zero, zero_sub, sub_zero, ← hsum, ht] <;> ring

theorem X_mul_karoubiIdem₂ {α β : R} (u : Rˣ)
    (hsum : α + β = h) (hprod : α * β = -t) :
    X * karoubiIdem₂ (h := h) (t := t) u α = β • karoubiIdem₂ u α := by
  have ht : t = -(α * β) := by rw [hprod, neg_neg]
  ext <;> simp only [karoubiIdem₂, c₀_mul, c₁_mul, c₀_smul, c₁_smul, c₀_sub, c₁_sub, c₀_X, c₁_X,
    c₀_one, c₁_one, mul_one, mul_zero, zero_sub, sub_zero, ← hsum, ht] <;> ring

theorem X_eq_karoubi_combo {α β : R} (u : Rˣ) (hu : (u : R) = α - β)
    (hsum : α + β = h) (hprod : α * β = -t) :
    (X : KhFrobEq R h t) = α • karoubiIdem₁ u β + β • karoubiIdem₂ u α := by
  have h1 := congrArg (X * ·) (karoubiIdem₁_add_idem₂ (h := h) (t := t) u hu)
  rw [mul_add, mul_one, X_mul_karoubiIdem₁ u hsum hprod, X_mul_karoubiIdem₂ u hsum hprod] at h1
  exact h1.symm

theorem counit_karoubiIdem₁ (u : Rˣ) (β : R) :
    (frob R h t).counit (karoubiIdem₁ u β) = (↑u⁻¹ : R) := by
  simp [karoubiIdem₁]

theorem counit_karoubiIdem₂ (u : Rˣ) (α : R) :
    (frob R h t).counit (karoubiIdem₂ u α) = -(↑u⁻¹ : R) := by
  simp [karoubiIdem₂]

/-- Comultiplication of the first Karoubi idempotent:
`Δ(e_α) = (α - β) • (e_α ⊗ₜ e_α)`. -/
theorem frobComul_karoubiIdem₁ {α β : R} (u : Rˣ)
    (hsum : α + β = h) (hprod : α * β = -t) :
    (frob R h t).frobComul (karoubiIdem₁ u β) =
      (u : R) • (karoubiIdem₁ (h := h) (t := t) u β ⊗ₜ[R] karoubiIdem₁ u β) := by
  have ht : t = -(α * β) := by rw [hprod, neg_neg]
  have huinv : (u : R) * (↑u⁻¹ : R) = 1 := Units.mul_inv u
  have hL : (frob R h t).frobComul (karoubiIdem₁ u β) =
      (↑u⁻¹ : R) • (X ⊗ₜ[R] X - β • (X ⊗ₜ[R] (1 : KhFrobEq R h t)) -
        β • ((1 : KhFrobEq R h t) ⊗ₜ[R] X) + (β * β) • ((1 : KhFrobEq R h t) ⊗ₜ[R] 1)) := by
    rw [karoubiIdem₁, map_smul, map_sub, map_smul, frob_frobComul_X, frob_frobComul_one]
    congr 1
    have hcoeff : t + β * h = β * β := by rw [ht, ← hsum]; ring
    rw [← hcoeff]
    simp only [smul_sub, smul_add, smul_smul, add_smul]
    abel
  have hR : (u : R) • (karoubiIdem₁ (h := h) (t := t) u β ⊗ₜ[R] karoubiIdem₁ u β) =
      (↑u⁻¹ : R) • (X ⊗ₜ[R] X - β • (X ⊗ₜ[R] (1 : KhFrobEq R h t)) -
        β • ((1 : KhFrobEq R h t) ⊗ₜ[R] X) + (β * β) • ((1 : KhFrobEq R h t) ⊗ₜ[R] 1)) := by
    have h1 : karoubiIdem₁ (h := h) (t := t) u β ⊗ₜ[R] karoubiIdem₁ u β =
        ((↑u⁻¹ : R) * (↑u⁻¹ : R)) •
          ((X - β • (1 : KhFrobEq R h t)) ⊗ₜ[R] (X - β • (1 : KhFrobEq R h t))) := by
      rw [karoubiIdem₁, TensorProduct.smul_tmul, smul_smul, TensorProduct.tmul_smul]
    rw [h1, smul_smul, ← mul_assoc, huinv, one_mul]
    congr 1
    simp only [TensorProduct.sub_tmul, TensorProduct.tmul_sub, TensorProduct.tmul_smul,
      TensorProduct.smul_tmul, smul_smul, smul_sub]
    abel
  rw [hL, hR]

/-- Comultiplication of the second Karoubi idempotent:
`Δ(e_β) = -(α - β) • (e_β ⊗ₜ e_β)`. -/
theorem frobComul_karoubiIdem₂ {α β : R} (u : Rˣ)
    (hsum : α + β = h) (hprod : α * β = -t) :
    (frob R h t).frobComul (karoubiIdem₂ u α) =
      -(u : R) • (karoubiIdem₂ (h := h) (t := t) u α ⊗ₜ[R] karoubiIdem₂ u α) := by
  have h1 : karoubiIdem₂ (h := h) (t := t) u α = karoubiIdem₁ (-u) α := by
    ext <;> simp [karoubiIdem₁, karoubiIdem₂]
  rw [h1, frobComul_karoubiIdem₁ (-u) (by rw [add_comm, hsum]) (by rw [mul_comm, hprod])]
  simp

/-- Decomposition of the handle element in the Karoubi basis:
`handleElem = (α - β) • (e_α - e_β)`. -/
theorem handleElem_eq_karoubi {α β : R} (u : Rˣ) (hsum : α + β = h) :
    (frob R h t).handleElem = (u : R) • (karoubiIdem₁ u β - karoubiIdem₂ u α) := by
  rw [frob_handleElem]
  have huinv : (u : R) * (↑u⁻¹ : R) = 1 := Units.mul_inv u
  ext
  · simp only [karoubiIdem₁, karoubiIdem₂, c₀_sub, c₀_smul, c₀_X, c₀_one, mul_zero, mul_one,
      zero_sub, sub_zero]
    calc
      -h = -(α + β) := by rw [hsum]
      _ = (u : R) * ((↑u⁻¹ : R) * -β - (↑u⁻¹ : R) * α) := by
            have : (u : R) * ((↑u⁻¹ : R) * -β - (↑u⁻¹ : R) * α) =
                ((u : R) * (↑u⁻¹ : R)) * -(α + β) := by ring
            rw [this, huinv, one_mul]
  · simp only [karoubiIdem₁, karoubiIdem₂, c₁_sub, c₁_smul, c₁_X, c₁_one, mul_one, mul_zero,
      sub_zero, zero_sub]
    calc
      (2 : R) = ((u : R) * (↑u⁻¹ : R)) * 2 := by rw [huinv, one_mul]
      _ = (u : R) * ((↑u⁻¹ : R) - (↑u⁻¹ : R) * -1) := by ring

/-- The Karoubi separability idempotent `e_α ⊗ₜ e_α + e_β ⊗ₜ e_β` for `KhFrobEq R h t`. -/
theorem karoubi_separabilityIdempotent {α β : R} (u : Rˣ) (hu : (u : R) = α - β)
    (hsum : α + β = h) (hprod : α * β = -t) :
    IsSeparabilityIdempotent R (KhFrobEq R h t)
      (karoubiIdem₁ (h := h) (t := t) u β ⊗ₜ[R] karoubiIdem₁ u β +
        karoubiIdem₂ u α ⊗ₜ[R] karoubiIdem₂ u α) where
  mul'_eq_one := by
    simp only [map_add, LinearMap.mul'_apply, karoubiIdem₁_mul_self u hu hsum hprod,
      karoubiIdem₂_mul_self u hu hsum hprod, karoubiIdem₁_add_idem₂ u hu]
  leftAct_eq_rightAct x := by
    have hx1 : x * karoubiIdem₁ (h := h) (t := t) u β = (x.c₀ + x.c₁ * α) • karoubiIdem₁ u β := by
      conv_lhs => rw [eq_c₀_one_add_c₁_X x]
      rw [add_mul, smul_mul_assoc, one_mul, smul_mul_assoc,
        X_mul_karoubiIdem₁ u hsum hprod, smul_smul, add_smul]
    have hx2 : x * karoubiIdem₂ (h := h) (t := t) u α = (x.c₀ + x.c₁ * β) • karoubiIdem₂ u α := by
      conv_lhs => rw [eq_c₀_one_add_c₁_X x]
      rw [add_mul, smul_mul_assoc, one_mul, smul_mul_assoc,
        X_mul_karoubiIdem₂ u hsum hprod, smul_smul, add_smul]
    simp only [map_add, leftAct_tmul, rightAct_tmul, mul_comm (karoubiIdem₁ u β) x,
      mul_comm (karoubiIdem₂ u α) x, hx1, hx2, TensorProduct.smul_tmul]

/-- **General equivariant Karoubi algebra splitting** (Paper F Lem. 2.2):
when `X² - h X - t = (X - α)(X - β)` with `u = α - β` a unit, evaluation at `(α, β)` gives an
`R`-algebra isomorphism `KhFrobEq R h t ≃ₐ[R] R × R`. -/
def rootEquivProd {α β : R} (u : Rˣ) (hu : (u : R) = α - β)
    (hsum : α + β = h) (hprod : α * β = -t) :
    KhFrobEq R h t ≃ₐ[R] R × R :=
  AlgEquiv.ofAlgHom
    (lift (α, β) (by
      have ht : t = -(α * β) := by rw [hprod, neg_neg]
      ext <;> simp only [sq, Prod.fst_mul, Prod.snd_mul, Prod.fst_add, Prod.snd_add,
        Prod.smul_fst, Prod.smul_snd, Prod.fst_one, Prod.snd_one, smul_eq_mul, mul_one,
        ← hsum, ht] <;> ring))
    { toFun := fun p => p.1 • karoubiIdem₁ u β + p.2 • karoubiIdem₂ u α
      map_one' := by simpa using karoubiIdem₁_add_idem₂ (h := h) (t := t) u hu
      map_mul' := fun p q => by
        simp only [Prod.fst_mul, Prod.snd_mul, add_mul, mul_add, smul_mul_assoc, mul_smul_comm,
          karoubiIdem₁_mul_self u hu hsum hprod, karoubiIdem₂_mul_self u hu hsum hprod,
          karoubiIdem₁_mul_idem₂ u hsum hprod, karoubiIdem₂_mul_idem₁ u hsum hprod,
          smul_zero, add_zero, zero_add, smul_smul]
        rw [mul_comm p.1 q.1, mul_comm p.2 q.2]
      map_zero' := by simp
      map_add' := fun p q => by simp only [Prod.fst_add, Prod.snd_add, add_smul]; abel
      commutes' := fun r => by
        change r • karoubiIdem₁ u β + r • karoubiIdem₂ u α = algebraMap R _ r
        rw [← smul_add, karoubiIdem₁_add_idem₂ u hu, Algebra.algebraMap_eq_smul_one] }
    (by
      apply AlgHom.ext
      intro p
      have huinv : (↑u⁻¹ : R) * (α - β) = 1 := by rw [← hu, Units.inv_mul]
      ext
      · change (p.1 • karoubiIdem₁ (h := h) (t := t) u β + p.2 • karoubiIdem₂ u α).c₀ +
            (p.1 • karoubiIdem₁ (h := h) (t := t) u β + p.2 • karoubiIdem₂ u α).c₁ * α = p.1
        simp only [karoubiIdem₁, karoubiIdem₂, c₀_add, c₁_add, c₀_smul, c₁_smul, c₀_sub, c₁_sub,
          c₀_X, c₁_X, c₀_one, c₁_one, mul_one, mul_zero, zero_sub, sub_zero]
        calc
          p.1 * ((↑u⁻¹ : R) * -β) + p.2 * ((↑u⁻¹ : R) * α) +
              (p.1 * (↑u⁻¹ : R) + p.2 * ((↑u⁻¹ : R) * -1)) * α
              = p.1 * ((↑u⁻¹ : R) * (α - β)) := by ring
          _ = p.1 := by rw [huinv, mul_one]
      · change (p.1 • karoubiIdem₁ (h := h) (t := t) u β + p.2 • karoubiIdem₂ u α).c₀ +
            (p.1 • karoubiIdem₁ (h := h) (t := t) u β + p.2 • karoubiIdem₂ u α).c₁ * β = p.2
        simp only [karoubiIdem₁, karoubiIdem₂, c₀_add, c₁_add, c₀_smul, c₁_smul, c₀_sub, c₁_sub,
          c₀_X, c₁_X, c₀_one, c₁_one, mul_one, mul_zero, zero_sub, sub_zero]
        calc
          p.1 * ((↑u⁻¹ : R) * -β) + p.2 * ((↑u⁻¹ : R) * α) +
              (p.1 * (↑u⁻¹ : R) + p.2 * ((↑u⁻¹ : R) * -1)) * β
              = p.2 * ((↑u⁻¹ : R) * (α - β)) := by ring
          _ = p.2 := by rw [huinv, mul_one])
    (by
      apply algHom_ext
      simp only [AlgHom.comp_apply, lift_X, AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk,
        OneHom.coe_mk, AlgHom.id_apply]
      exact (X_eq_karoubi_combo u hu hsum hprod).symm)

@[simp]
theorem rootEquivProd_apply {α β : R} (u : Rˣ) (hu : (u : R) = α - β)
    (hsum : α + β = h) (hprod : α * β = -t) (x : KhFrobEq R h t) :
    rootEquivProd u hu hsum hprod x = (x.c₀ + x.c₁ * α, x.c₀ + x.c₁ * β) := by
  ext <;> simp [rootEquivProd, lift, Algebra.algebraMap_eq_smul_one]

@[simp]
theorem rootEquivProd_symm_apply {α β : R} (u : Rˣ) (hu : (u : R) = α - β)
    (hsum : α + β = h) (hprod : α * β = -t) (p : R × R) :
    (rootEquivProd (h := h) (t := t) u hu hsum hprod).symm p =
      p.1 • karoubiIdem₁ u β + p.2 • karoubiIdem₂ u α :=
  rfl

/-- **Frobenius algebra isomorphism** between `KhFrobEq R h t` and `R × R` equipped with the
rescaled product trace `(a, b) ↦ u⁻¹ * (a - b)`. -/
def rootFrobEquivProd {α β : R} (u : Rˣ) (hu : (u : R) = α - β)
    (hsum : α + β = h) (hprod : α * β = -t) :
    FrobeniusAlgEquiv (frob R h t)
      (((SymmetricFrobeniusAlgebra.trivial R).scale u⁻¹).prod
        ((SymmetricFrobeniusAlgebra.trivial R).scale (-u⁻¹))) where
  toAlgEquiv := rootEquivProd u hu hsum hprod
  counit_map x := by
    simp only [SymmetricFrobeniusAlgebra.prod_counit_apply,
      SymmetricFrobeniusAlgebra.scale_counit_apply, SymmetricFrobeniusAlgebra.trivial_counit,
      LinearMap.id_apply, rootEquivProd_apply, Units.val_neg, frob_counit_apply]
    have huinv : (↑u⁻¹ : R) * (α - β) = 1 := by rw [← hu, Units.inv_mul]
    calc
      (↑u⁻¹ : R) * (x.c₀ + x.c₁ * α) + -(↑u⁻¹ : R) * (x.c₀ + x.c₁ * β)
          = x.c₁ * ((↑u⁻¹ : R) * (α - β)) := by ring
      _ = x.c₁ := by rw [huinv, mul_one]

/-- **Discriminant square-root splitting**: if `2` is invertible and `δ` is a unit satisfying
`δ ^ 2 = h ^ 2 + 4 * t`, then `KhFrobEq R h t ≃ₐ[R] R × R` via the roots
`α = (h + δ) / 2, β = (h - δ) / 2`. -/
def discSqrtEquivProd [Invertible (2 : R)] {δ : R} (u : Rˣ) (hu : (u : R) = δ)
    (hδ : δ ^ 2 = h ^ 2 + 4 * t) :
    KhFrobEq R h t ≃ₐ[R] R × R :=
  rootEquivProd (α := ⅟(2 : R) * (h + δ)) (β := ⅟(2 : R) * (h - δ)) u
    (by
      calc
        (u : R) = δ := hu
        _ = (⅟(2 : R) * 2) * δ := by rw [invOf_mul_self, one_mul]
        _ = ⅟(2 : R) * (h + δ) - ⅟(2 : R) * (h - δ) := by ring)
    (by
      calc
        ⅟(2 : R) * (h + δ) + ⅟(2 : R) * (h - δ) = (⅟(2 : R) * 2) * h := by ring
        _ = h := by rw [invOf_mul_self, one_mul])
    (by
      have h4 : (⅟(2 : R) * ⅟(2 : R)) * (4 : R) = 1 := by
        calc
          (⅟(2 : R) * ⅟(2 : R)) * (4 : R) = (⅟(2 : R) * 2) * (⅟(2 : R) * 2) := by ring
          _ = 1 := by rw [invOf_mul_self, mul_one]
      calc
        (⅟(2 : R) * (h + δ)) * (⅟(2 : R) * (h - δ))
            = (⅟(2 : R) * ⅟(2 : R)) * (h ^ 2 - δ ^ 2) := by ring
        _ = (⅟(2 : R) * ⅟(2 : R)) * (4 : R) * (-t) := by rw [hδ]; ring
        _ = -t := by rw [h4, one_mul])

/-- Frobenius algebra isomorphism for the discriminant square-root splitting. -/
def discSqrtFrobEquivProd [Invertible (2 : R)] {δ : R} (u : Rˣ) (hu : (u : R) = δ)
    (hδ : δ ^ 2 = h ^ 2 + 4 * t) :
    FrobeniusAlgEquiv (frob R h t)
      (((SymmetricFrobeniusAlgebra.trivial R).scale u⁻¹).prod
        ((SymmetricFrobeniusAlgebra.trivial R).scale (-u⁻¹))) :=
  rootFrobEquivProd (α := ⅟(2 : R) * (h + δ)) (β := ⅟(2 : R) * (h - δ)) u
    (by
      calc
        (u : R) = δ := hu
        _ = (⅟(2 : R) * 2) * δ := by rw [invOf_mul_self, one_mul]
        _ = ⅟(2 : R) * (h + δ) - ⅟(2 : R) * (h - δ) := by ring)
    (by
      calc
        ⅟(2 : R) * (h + δ) + ⅟(2 : R) * (h - δ) = (⅟(2 : R) * 2) * h := by ring
        _ = h := by rw [invOf_mul_self, one_mul])
    (by
      have h4 : (⅟(2 : R) * ⅟(2 : R)) * (4 : R) = 1 := by
        calc
          (⅟(2 : R) * ⅟(2 : R)) * (4 : R) = (⅟(2 : R) * 2) * (⅟(2 : R) * 2) := by ring
          _ = 1 := by rw [invOf_mul_self, mul_one]
      calc
        (⅟(2 : R) * (h + δ)) * (⅟(2 : R) * (h - δ))
            = (⅟(2 : R) * ⅟(2 : R)) * (h ^ 2 - δ ^ 2) := by ring
        _ = (⅟(2 : R) * ⅟(2 : R)) * (4 : R) * (-t) := by rw [hδ]; ring
        _ = -t := by rw [h4, one_mul])

end KaroubiSplitting

section LeeSpecialization

variable (R : Type*) [CommRing R]

/-- The positive Lee / Karoubi idempotent `e₊ = (1 + X) / 2` in `KhFrob R 1`. -/
def leeIdemPos [Invertible (2 : R)] : KhFrob R 1 :=
  ⅟(2 : R) • ((1 : KhFrob R 1) + X)

/-- The negative Lee / Karoubi idempotent `e₋ = (1 - X) / 2` in `KhFrob R 1`. -/
def leeIdemNeg [Invertible (2 : R)] : KhFrob R 1 :=
  ⅟(2 : R) • ((1 : KhFrob R 1) - X)

variable {R}

theorem leeIdemPos_eq_karoubiIdem₁ [Invertible (2 : R)] :
    leeIdemPos R = karoubiIdem₁ (h := (0 : R)) (t := 1) (unitOfInvertible (2 : R)) (-1) := by
  ext <;> simp [leeIdemPos, karoubiIdem₁]

theorem leeIdemNeg_eq_karoubiIdem₂ [Invertible (2 : R)] :
    leeIdemNeg R = karoubiIdem₂ (h := (0 : R)) (t := 1) (unitOfInvertible (2 : R)) 1 := by
  ext <;> simp [leeIdemNeg, karoubiIdem₂]

@[simp]
theorem leeIdemPos_add_neg [Invertible (2 : R)] :
    leeIdemPos R + leeIdemNeg R = 1 := by
  rw [leeIdemPos_eq_karoubiIdem₁, leeIdemNeg_eq_karoubiIdem₂]
  exact karoubiIdem₁_add_idem₂ (unitOfInvertible (2 : R)) (by norm_num)

@[simp]
theorem leeIdemPos_mul_neg [Invertible (2 : R)] :
    leeIdemPos R * leeIdemNeg R = 0 := by
  rw [leeIdemPos_eq_karoubiIdem₁, leeIdemNeg_eq_karoubiIdem₂]
  exact karoubiIdem₁_mul_idem₂ (unitOfInvertible (2 : R)) (by norm_num) (by norm_num)

@[simp]
theorem leeIdemNeg_mul_pos [Invertible (2 : R)] :
    leeIdemNeg R * leeIdemPos R = 0 := by
  rw [mul_comm, leeIdemPos_mul_neg]

@[simp]
theorem leeIdemPos_mul_self [Invertible (2 : R)] :
    leeIdemPos R * leeIdemPos R = leeIdemPos R := by
  rw [leeIdemPos_eq_karoubiIdem₁]
  exact karoubiIdem₁_mul_self (α := (1 : R)) (β := -1) (unitOfInvertible (2 : R))
    (by norm_num) (by norm_num) (by norm_num)

@[simp]
theorem leeIdemNeg_mul_self [Invertible (2 : R)] :
    leeIdemNeg R * leeIdemNeg R = leeIdemNeg R := by
  rw [leeIdemNeg_eq_karoubiIdem₂]
  exact karoubiIdem₂_mul_self (α := (1 : R)) (β := -1) (unitOfInvertible (2 : R))
    (by norm_num) (by norm_num) (by norm_num)

@[simp]
theorem X_mul_leeIdemPos [Invertible (2 : R)] :
    (X : KhFrob R 1) * leeIdemPos R = leeIdemPos R := by
  rw [leeIdemPos_eq_karoubiIdem₁]
  simpa using X_mul_karoubiIdem₁ (h := (0 : R)) (t := 1) (α := (1 : R)) (β := -1)
    (unitOfInvertible (2 : R)) (by norm_num) (by norm_num)

@[simp]
theorem X_mul_leeIdemNeg [Invertible (2 : R)] :
    (X : KhFrob R 1) * leeIdemNeg R = -leeIdemNeg R := by
  rw [leeIdemNeg_eq_karoubiIdem₂]
  simpa using X_mul_karoubiIdem₂ (h := (0 : R)) (t := 1) (α := (1 : R)) (β := -1)
    (unitOfInvertible (2 : R)) (by norm_num) (by norm_num)

theorem X_eq_leeIdemPos_sub_neg [Invertible (2 : R)] :
    (X : KhFrob R 1) = leeIdemPos R - leeIdemNeg R := by
  rw [leeIdemPos_eq_karoubiIdem₁, leeIdemNeg_eq_karoubiIdem₂]
  simpa [sub_eq_add_neg] using X_eq_karoubi_combo (h := (0 : R)) (t := 1) (α := (1 : R))
    (β := -1) (unitOfInvertible (2 : R)) (by norm_num) (by norm_num) (by norm_num)

theorem counit_leeIdemPos [Invertible (2 : R)] :
    (khFrobFrob R 1).counit (leeIdemPos R) = ⅟(2 : R) := by
  simp [leeIdemPos]

theorem counit_leeIdemNeg [Invertible (2 : R)] :
    (khFrobFrob R 1).counit (leeIdemNeg R) = -⅟(2 : R) := by
  simp [leeIdemNeg]

/-- Comultiplication of `e₊`: `Δ(e₊) = 2 • (e₊ ⊗ₜ e₊)`. -/
theorem frobComul_leeIdemPos [Invertible (2 : R)] :
    (khFrobFrob R 1).frobComul (leeIdemPos R) = (2 : R) • (leeIdemPos R ⊗ₜ[R] leeIdemPos R) := by
  rw [leeIdemPos_eq_karoubiIdem₁]
  simpa [khFrobFrob] using frobComul_karoubiIdem₁ (h := (0 : R)) (t := 1) (α := (1 : R))
    (β := -1) (unitOfInvertible (2 : R)) (by norm_num) (by norm_num)

/-- Comultiplication of `e₋`: `Δ(e₋) = -2 • (e₋ ⊗ₜ e₋)`. -/
theorem frobComul_leeIdemNeg [Invertible (2 : R)] :
    (khFrobFrob R 1).frobComul (leeIdemNeg R) = -(2 : R) • (leeIdemNeg R ⊗ₜ[R] leeIdemNeg R) := by
  rw [leeIdemNeg_eq_karoubiIdem₂]
  simpa [khFrobFrob] using frobComul_karoubiIdem₂ (h := (0 : R)) (t := 1) (α := (1 : R))
    (β := -1) (unitOfInvertible (2 : R)) (by norm_num) (by norm_num)

/-- Handle element of Lee's Frobenius algebra: `handleElem = 2 • (e₊ - e₋)`. -/
theorem handleElem_lee [Invertible (2 : R)] :
    (khFrobFrob R 1).handleElem = (2 : R) • (leeIdemPos R - leeIdemNeg R) := by
  rw [leeIdemPos_eq_karoubiIdem₁, leeIdemNeg_eq_karoubiIdem₂]
  simpa [khFrobFrob] using handleElem_eq_karoubi (h := (0 : R)) (t := 1)
    (unitOfInvertible (2 : R)) (by norm_num)

/-- Odd-genus evaluation of Lee's Frobenius algebra: `Z_{Lee}(Σ_{2k+1}) = 2 ^ (2 * k + 1)`. -/
theorem khFrob_lee_genusEval_odd (k : ℕ) :
    (khFrobFrob R 1).genusEval (2 * k + 1) = 2 ^ (2 * k + 1) := by
  rw [khFrob_genusEval_odd, one_pow, mul_one]

/-- **Lee algebra splitting**: when `2` is invertible in `R`, `KhFrob R 1 ≃ₐ[R] R × R`. -/
def khFrobLeeEquivProd (R : Type*) [CommRing R] [Invertible (2 : R)] :
    KhFrob R 1 ≃ₐ[R] R × R :=
  rootEquivProd (α := (1 : R)) (β := -1) (unitOfInvertible (2 : R))
    (by norm_num) (by norm_num) (by norm_num)

/-- `IsUnit (2 : R)` version of the Lee algebra splitting `KhFrob R 1 ≃ₐ[R] R × R`. -/
def khFrobLeeEquivProdOfIsUnit (R : Type*) [CommRing R] (h2 : IsUnit (2 : R)) :
    KhFrob R 1 ≃ₐ[R] R × R :=
  letI : Invertible (2 : R) := h2.invertible
  khFrobLeeEquivProd R

/-- **Lee Frobenius algebra splitting**: when `2` is invertible in `R`, `khFrobFrob R 1` is
isomorphic as a symmetric Frobenius algebra to `R × R` equipped with the scaled trace
`(a, b) ↦ ⅟2 * (a - b)`. -/
def khFrobLeeFrobEquivProd (R : Type*) [CommRing R] [Invertible (2 : R)] :
    FrobeniusAlgEquiv (khFrobFrob R 1)
      (((SymmetricFrobeniusAlgebra.trivial R).scale (unitOfInvertible (2 : R))⁻¹).prod
        ((SymmetricFrobeniusAlgebra.trivial R).scale (-(unitOfInvertible (2 : R))⁻¹))) :=
  rootFrobEquivProd (α := (1 : R)) (β := -1) (unitOfInvertible (2 : R))
    (by norm_num) (by norm_num) (by norm_num)

/-- The separability idempotent `e₊ ⊗ₜ e₊ + e₋ ⊗ₜ e₋` of Lee's Frobenius algebra. -/
theorem khFrob_lee_separabilityIdempotent [Invertible (2 : R)] :
    IsSeparabilityIdempotent R (KhFrob R 1)
      (leeIdemPos R ⊗ₜ[R] leeIdemPos R + leeIdemNeg R ⊗ₜ[R] leeIdemNeg R) := by
  rw [leeIdemPos_eq_karoubiIdem₁, leeIdemNeg_eq_karoubiIdem₂]
  exact karoubi_separabilityIdempotent (unitOfInvertible (2 : R))
    (by norm_num) (by norm_num) (by norm_num)

/-- Explicit formula: `e₊ ⊗ₜ e₊ + e₋ ⊗ₜ e₋ = ⅟2 • (1 ⊗ₜ 1 + X ⊗ₜ X)`. -/
theorem khFrob_lee_separabilityIdempotent_eq [Invertible (2 : R)] :
    leeIdemPos R ⊗ₜ[R] leeIdemPos R + leeIdemNeg R ⊗ₜ[R] leeIdemNeg R =
      ⅟(2 : R) • ((1 : KhFrob R 1) ⊗ₜ[R] 1 + X ⊗ₜ[R] X) := by
  have h2 : (⅟(2 : R) * ⅟(2 : R)) + (⅟(2 : R) * ⅟(2 : R)) = ⅟(2 : R) := by
    calc
      ⅟(2 : R) * ⅟(2 : R) + ⅟(2 : R) * ⅟(2 : R)
          = (⅟(2 : R) * 2) * ⅟(2 : R) := by ring
      _ = ⅟(2 : R) := by rw [invOf_mul_self, one_mul]
  have hpos : leeIdemPos R ⊗ₜ[R] leeIdemPos R =
      (⅟(2 : R) * ⅟(2 : R)) •
        ((1 : KhFrob R 1) ⊗ₜ[R] 1 + (1 : KhFrob R 1) ⊗ₜ[R] X +
          X ⊗ₜ[R] (1 : KhFrob R 1) + X ⊗ₜ[R] X) := by
    rw [leeIdemPos, TensorProduct.smul_tmul, smul_smul, TensorProduct.tmul_smul]
    congr 1
    simp only [TensorProduct.add_tmul, TensorProduct.tmul_add]
    abel
  have hneg : leeIdemNeg R ⊗ₜ[R] leeIdemNeg R =
      (⅟(2 : R) * ⅟(2 : R)) •
        ((1 : KhFrob R 1) ⊗ₜ[R] 1 - (1 : KhFrob R 1) ⊗ₜ[R] X -
          X ⊗ₜ[R] (1 : KhFrob R 1) + X ⊗ₜ[R] X) := by
    rw [leeIdemNeg, TensorProduct.smul_tmul, smul_smul, TensorProduct.tmul_smul]
    congr 1
    simp only [TensorProduct.sub_tmul, TensorProduct.tmul_sub]
    abel
  rw [hpos, hneg, ← smul_add]
  have hsum :
      ((1 : KhFrob R 1) ⊗ₜ[R] 1 + (1 : KhFrob R 1) ⊗ₜ[R] X +
          X ⊗ₜ[R] (1 : KhFrob R 1) + X ⊗ₜ[R] X) +
        ((1 : KhFrob R 1) ⊗ₜ[R] 1 - (1 : KhFrob R 1) ⊗ₜ[R] X -
          X ⊗ₜ[R] (1 : KhFrob R 1) + X ⊗ₜ[R] X) =
        ((1 : KhFrob R 1) ⊗ₜ[R] 1 + X ⊗ₜ[R] X) +
          ((1 : KhFrob R 1) ⊗ₜ[R] 1 + X ⊗ₜ[R] X) := by
    abel
  rw [hsum, smul_add, ← add_smul, h2]

/-- Maschke splitting for Lee's Frobenius algebra `KhFrob R 1` when `IsUnit (2 : R)`. -/
theorem khFrob_lee_maschke_splitting {M N : Type*}
    [AddCommGroup M] [Module R M] [Module (KhFrob R 1) M] [IsScalarTower R (KhFrob R 1) M]
    [AddCommGroup N] [Module R N] [Module (KhFrob R 1) N] [IsScalarTower R (KhFrob R 1) N]
    (h2 : IsUnit (2 : R))
    (π : M →ₗ[KhFrob R 1] N) (hs : ∃ s : N →ₗ[R] M, ∀ n : N, π (s n) = n) :
    ∃ s' : N →ₗ[KhFrob R 1] M, π ∘ₗ s' = LinearMap.id := by
  let _ : Invertible (2 : R) := h2.invertible
  exact (khFrob_lee_separabilityIdempotent (R := R)).exists_linearMap_section π hs

/-- **Square-parameter splitting**: for `T = w ^ 2` with `u = 2 * w` a unit,
`KhFrob R (w ^ 2) ≃ₐ[R] R × R`. -/
def khFrobSqEquivProd {w : R} (u : Rˣ) (hu : (u : R) = 2 * w) :
    KhFrob R (w ^ 2) ≃ₐ[R] R × R :=
  rootEquivProd (α := w) (β := -w) u (by rw [hu]; ring) (by ring) (by ring)

/-- Frobenius algebra isomorphism for `KhFrob R (w ^ 2)` when `2 * w` is a unit. -/
def khFrobSqFrobEquivProd {w : R} (u : Rˣ) (hu : (u : R) = 2 * w) :
    FrobeniusAlgEquiv (khFrobFrob R (w ^ 2))
      (((SymmetricFrobeniusAlgebra.trivial R).scale u⁻¹).prod
        ((SymmetricFrobeniusAlgebra.trivial R).scale (-u⁻¹))) :=
  rootFrobEquivProd (α := w) (β := -w) u (by rw [hu]; ring) (by ring) (by ring)

end LeeSpecialization

end KhFrobEq

end ExoticS4.FrobeniusKhovanovAlgebra
