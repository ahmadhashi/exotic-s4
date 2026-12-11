/-
Unified pure-Lib algebraic assembly bridging the 3×3 adjoint `SL₂` representation, absolute
irreducibility, Burnside spanning, irreducible-pair normal forms, surface trace identities,
classical `PGL₂` pants character algebras, `SL₂(ℤ)` shear modules, match-matrix torsion,
trace-ring integrality, trace-form nondegeneracy, matrix Gram determinants, the explicit
nine-word Gram witness, Brauer involutions, and `TL₃(2)`/`TL_n(2)` Temperley–Lieb actions.
-/
module

public import ExoticS4.Lib.Algebra.AdjointSL2
public import ExoticS4.Lib.Algebra.AdjointAbsoluteIrreducibility
public import ExoticS4.Lib.Algebra.AdjointBurnside
public import ExoticS4.Lib.Algebra.IrreduciblePairNormalForm
public import ExoticS4.Lib.Algebra.SurfaceTraceIdentities
public import ExoticS4.Lib.Algebra.PantsCharacterAlgebra
public import ExoticS4.Lib.Algebra.ShearModule
public import ExoticS4.Lib.Algebra.MatchTorsion
public import ExoticS4.Lib.Algebra.TraceRing
public import ExoticS4.Lib.Algebra.TraceFormRadical
public import ExoticS4.Lib.Algebra.Gram
public import ExoticS4.Lib.Algebra.NineWordGram
public import ExoticS4.Lib.Algebra.BrauerInvolution
public import ExoticS4.Lib.Algebra.TemperleyLiebThree
public import ExoticS4.Lib.Algebra.TemperleyLiebAction

/-!
# Adjoint `SL₂`, Surface Trace, Shear, Gram, and Temperley–Lieb Assembly

This module unifies fifteen pure algebraic leaf modules in `ExoticS4.Lib.Algebra` into four
deeply integrated packages and a top-level master assembly:

1. **`AdjointBurnsideGramPackage`** (`AdjointSL2`, `AdjointAbsoluteIrreducibility`,
   `AdjointBurnside`, `TraceFormRadical`, `Gram`, `NineWordGram`):
   * Packages the traceless `2 × 2` submodule `sl2Submodule R`, its explicit `(E, H, F)` basis,
     determinant identity `(adMatVal M).det = M.det ^ 3` (lifting `adMat` to `SL₂(R) →* SL₃(R)`),
     ring-homomorphism naturality, and conjugation invariance of the bilinear trace pairing and
     matrix Gram matrix.
   * Bridges `AdjointAbsoluteIrreducibility`, `AdjointBurnside`, and `Gram`: proves that over an
     algebraically closed field `K`, any adjoint-irreducible representation `ρ : G →* SL₂(K)`
     admits nine words with **both** `M₃(K)`-spanning adjoint images and nonvanishing squared-trace
     Gram determinant, triggering `PGL₂` trace rigidity and belt-unipotent obstruction.
   * Pushes the explicit integer nine-word certificate of `NineWordGram` forward to **every**
     characteristic-zero field `K` (and to `ZMod 5`), constructing an explicit `9`-element basis
     of `M₃(K)` with nonvanishing Gram determinant without requiring algebraic closure.

2. **`IrreducibleSurfaceCharacterPackage`** (`IrreduciblePairNormalForm`,
   `SurfaceTraceIdentities`, `PantsCharacterAlgebra`, `TraceRing`, `AdjointSL2`):
   * Connects the diagonal normal-form commutator trace with `SurfaceTraceIdentities`, proving
     `det (M₁ M₂ - M₂ M₁) = (λ - λ⁻¹)² b c`, characterizing irreducibility via commutator trace,
     commutator determinant, and shifted-trace nondegeneracy, and extending invariance of all nine
     surface invariants from `SL₂` conjugation to full `GL₂` conjugation `conjSL`.
   * Constructs the `SL₂` and `PGL₂` evaluation homomorphisms from `PantsCharacterAlgebra` to any
     `SL₂(R)` pair `(A, B)`, proves sign-flip equivariance, `GL₂`-conjugation invariance, exact
     agreement of the Galois norm of `(u + v + w - 4) + b` with the pair-of-pants reducible
     factorization, and simultaneous discriminant invertibility (`4 x y w`) with trivial
     `PGL₂`-stabilizer.
   * Proves exact equality of `TraceRing.squareTraceAlgebra` and the adjoint-trace subalgebra
     `K[tr(Ad (ρ i))]`, deducing integrality and prime lying-over for the `SL₂` trace ring over
     the adjoint-trace algebra as well as for `pantsInvariants R` over `R[u, v, w]`.

3. **`SL2ShearMatchTorsionPackage`** (`ShearModule`, `MatchTorsion`, `AdjointSL2`,
   `SurfaceTraceIdentities`, `NineWordGram`):
   * Lifts every match matrix `T(k) = !![k, 1; -1, 0]` into `SL₂(ℤ)` and identifies all three
     polygon generators explicitly inside the `ShearModule` `SL₂(ℤ)` group:
     `matchSL 0 = U * V * U` (Weyl element), `matchSL 1 = V * U` (order-6 Coxeter element),
     and `matchSL 2 = slopeShearMatrix 1 1 = V * U * V⁻¹` (the `(1, 1)` slope shear).
   * Proves that all four `MatchTorsion` polygon monodromies equal `-1 ∈ SL₂(ℤ)` (hence act by
     `-1` on any `ShearPair` module `M` while having **trivial** adjoint image `adMat = 1`), and
     that `U` and `matchSL 2` (and their squares) have trivial common fixed space on every
     `ShearPair`.
   * Proves the exact commutator-trace identity
     `tr [slopeShearMatrix p₁ q₁, slopeShearMatrix p₂ q₂] = 2 + (p₁ q₂ - q₁ p₂) ^ 4`, directly
     linking the `ShearModule` slope-determinant unit condition to the `SurfaceTraceIdentities` /
     `IrreduciblePairNormalForm` irreducibility criterion.

4. **`BrauerTemperleyLiebSchurWeylPackage`** (`BrauerInvolution`, `TemperleyLiebThree`,
   `TemperleyLiebAction`, `AdjointSL2`, `AdjointAbsoluteIrreducibility`, `AdjointBurnside`,
   `NineWordGram`, `ShearModule`):
   * Explicitly intertwines the two `V^{⊗ 3}` models of `TemperleyLiebThree` and
     `TemperleyLiebAction`, and embeds `TL3Two` into every adjacent triple `i + 2 < n` of
     `TL_n(2)` with Brauer involutions, vanishing 3-strand alternators, quarter-braid identities
     `p_i p_{i+1} p_i = ⅟4 • p_i`, and uniqueness of the `1/2` split.
   * Realizes `n = 1` of `TemperleyLiebAction` as a canonical `ShearPair` and proves the exact
     `SL₂`-equivariant isomorphism `symSubmodule k 2 ≃ₗ[k] (Fin 3 → k)` (`Sym² V ≃ Ad(SL₂)`) over
     **every** commutative ring `k`, together with `SL₂`-invariance of `Λ² V`, the trace identity
     `tr(A^{⊗ n}) = (tr A)^n`, and direct transfer of absolute irreducibility, Burnside spanning,
     and the explicit nine-word Gram basis onto `End_K(Sym² K²)`.

5. **`AdjointSL2TraceTemperleyLiebMasterAssembly` & Flagship Cross-Leaf Theorems**:
   * Bundles all four packages into a single master assembly with canonical constructors over
     characteristic-zero fields, algebraically closed fields of characteristic `≠ 2`, and `ZMod 5`,
     and proves flagship theorems uniting all fifteen leaves simultaneously.
-/

@[expose] public noncomputable section

namespace ExoticS4.Algebra.AdjointSL2TraceTemperleyLiebAssembly

open Matrix Finset

/-!
## Section 1: `AdjointBurnsideGramPackage`

Explicit `sl₂` basis, determinant-one lift `SL₂ →* SL₃`, ring-homomorphism naturality,
bilinear trace-form nondegeneracy, Burnside–Gram equivalence over algebraically closed fields,
and universal characteristic-zero / `ZMod 5` pushforward of the nine-word Gram certificate.
-/

section AdjointBurnsideGram

open ExoticS4.AdjointSL2
open ExoticS4.AdjointAbsoluteIrreducibility
open ExoticS4.AdjointBurnside

/-! ### 1.1 The `sl₂(R)` submodule, `(E, H, F)` basis, `SL₃` lift, and naturality -/

section AdjointFunctoriality

variable {R S : Type*} [CommRing R] [CommRing S]

/-- The `R`-submodule `sl₂(R) ⊆ M₂(R)` of traceless `2 × 2` matrices. -/
def sl2Submodule (R : Type*) [CommRing R] : Submodule R (Matrix (Fin 2) (Fin 2) R) :=
  LinearMap.ker (Matrix.traceLinearMap (Fin 2) R R)

@[simp]
theorem mem_sl2Submodule {X : Matrix (Fin 2) (Fin 2) R} :
    X ∈ sl2Submodule R ↔ X.trace = 0 := Iff.rfl

/-- Explicit `R`-linear equivalence `sl₂(R) ≃ₗ[R] (Fin 3 → R)` given by `(E, H, F)` coordinates. -/
def sl2EquivFin3 (R : Type*) [CommRing R] : sl2Submodule R ≃ₗ[R] (Fin 3 → R) where
  toFun X := sl2Coord X.val
  map_add' X Y := by ext i; fin_cases i <;> simp [sl2Coord]
  map_smul' r X := by ext i; fin_cases i <;> simp [sl2Coord]
  invFun v := ⟨sl2OfCoord v, trace_sl2OfCoord v⟩
  left_inv X := Subtype.ext (sl2OfCoord_sl2Coord X.prop)
  right_inv v := sl2Coord_sl2OfCoord v

/-- The explicit ordered `(E, H, F)` basis of `sl₂(R)`. -/
def sl2Basis (R : Type*) [CommRing R] : Module.Basis (Fin 3) R (sl2Submodule R) :=
  Module.Basis.ofEquivFun (sl2EquivFin3 R)

@[simp]
theorem sl2Basis_apply (i : Fin 3) :
    (sl2Basis R i : Matrix (Fin 2) (Fin 2) R) = sl2BasisMat i := by
  fin_cases i <;> ext a b <;> fin_cases a <;> fin_cases b <;>
    simp [sl2Basis, sl2EquivFin3, sl2OfCoord, sl2BasisMat, sl2E, sl2H, sl2F]

/-- Conjugation by `g ∈ SL₂(R)` as an `R`-linear endomorphism of `sl₂(R)`. -/
def adEnd (g : SpecialLinearGroup (Fin 2) R) : Module.End R (sl2Submodule R) where
  toFun X :=
    ⟨g.val * X.val * (g⁻¹).val, by
      rw [mem_sl2Submodule, Matrix.trace_mul_comm, ← Matrix.mul_assoc]
      have hinv : (g⁻¹).val * g.val = 1 := congrArg Subtype.val (inv_mul_cancel g)
      rw [hinv, Matrix.one_mul]
      exact X.prop⟩
  map_add' X Y := Subtype.ext (by simp [mul_add, add_mul])
  map_smul' r X := Subtype.ext (by simp)

/-- `sl2EquivFin3` intertwines conjugation `adEnd g` on `sl₂(R)` with `adMat g` on `Fin 3 → R`. -/
theorem sl2EquivFin3_adEnd (g : SpecialLinearGroup (Fin 2) R) (X : sl2Submodule R) :
    sl2EquivFin3 R (adEnd g X) = adMat g *ᵥ sl2EquivFin3 R X :=
  adMat_conj_eq g X.prop

/-- Determinant identity for the quadratic adjoint matrix: `det (adMatVal M) = (det M) ^ 3`. -/
theorem det_adMatVal (M : Matrix (Fin 2) (Fin 2) R) :
    (adMatVal M).det = M.det ^ 3 := by
  rw [Matrix.det_fin_three, Matrix.det_fin_two]
  simp only [adMatVal, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_fin_one,
    Matrix.head_cons, Matrix.tail_cons, Matrix.head_fin_const]
  ring

/-- Every adjoint matrix `adMat g` for `g ∈ SL₂(R)` has determinant `1`. -/
@[simp]
theorem det_adMat (g : SpecialLinearGroup (Fin 2) R) : (adMat g).det = 1 := by
  rw [adMat_apply_eq, det_adMatVal, g.det_coe, one_pow]

/-- The adjoint representation lifted to a group homomorphism `SL₂(R) →* SL₃(R)`. -/
def adSL3 (R : Type*) [CommRing R] :
    SpecialLinearGroup (Fin 2) R →* SpecialLinearGroup (Fin 3) R where
  toFun g := ⟨adMat g, det_adMat g⟩
  map_one' := Subtype.ext (map_one adMat)
  map_mul' g h := Subtype.ext (map_mul adMat g h)

@[simp]
theorem coe_adSL3 (g : SpecialLinearGroup (Fin 2) R) :
    ((adSL3 R g : SpecialLinearGroup (Fin 3) R) : Matrix (Fin 3) (Fin 3) R) = adMat g := rfl

/-- Ring-homomorphism naturality of `adMatVal`. -/
theorem adMatVal_map (φ : R →+* S) (M : Matrix (Fin 2) (Fin 2) R) :
    (adMatVal M).map φ = adMatVal (M.map φ) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [adMatVal, map_ofNat]

/-- Ring-homomorphism naturality of `adMat : SL₂(R) →* M₃(R)`. -/
theorem adMat_map (φ : R →+* S) (g : SpecialLinearGroup (Fin 2) R) :
    (adMat g).map φ = adMat (SpecialLinearGroup.map φ g) :=
  adMatVal_map φ g.val

/-- Conjugation equivariance of `adMat`: `adMat (h * g * h⁻¹) = adMat h * adMat g * adMat h⁻¹`. -/
theorem adMat_conj (h g : SpecialLinearGroup (Fin 2) R) :
    adMat (h * g * h⁻¹) = adMat h * adMat g * adMat h⁻¹ := by
  rw [map_mul, map_mul]

/-- Explicit adjoint matrix of `diag(λ, λ⁻¹)`: `diag(λ², 1, λ⁻²)`. -/
theorem adMat_diagSL (lam : Rˣ) :
    adMat (ExoticS4.IrreduciblePairNormalForm.diagSL lam) =
      !![(lam : R) ^ 2, 0, 0; 0, 1, 0; 0, 0, ((lam⁻¹ : Rˣ) : R) ^ 2] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [adMat, adMatVal, ExoticS4.IrreduciblePairNormalForm.diagSL]

/-- `beltUnipotent` over a field `K` coincides with `unipotentUpper 1`. -/
theorem beltUnipotent_eq_unipotentUpper_one {K : Type*} [Field K] :
    (beltUnipotent : SpecialLinearGroup (Fin 2) K) = unipotentUpper 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- Explicit `3 × 3` adjoint matrix of the belt unipotent `α = !![1, 1; 0, 1]`. -/
theorem adMat_beltUnipotent :
    adMat (beltUnipotent (R := R)) = !![1, -2, -1; 0, 1, 1; 0, 0, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [adMat, adMatVal, beltUnipotent]

/-- The trace of `adMat (beltUnipotent)` is `3`. -/
theorem trace_adMat_beltUnipotent :
    (adMat (beltUnipotent (R := R))).trace = 3 := by
  rw [trace_adMat, sqTrace_beltUnipotent]
  norm_num

end AdjointFunctoriality

/-! ### 1.2 Trace pairing (`TraceFormRadical`) and conjugation invariance of `GramMatrix` -/

section TracePairingAndGram

variable {R : Type*} [CommRing R]

/-- The bilinear trace pairing `(A, B) ↦ tr (A * B)` on `Matrix n n R`. -/
def tracePairingBilin (R : Type*) [CommRing R] (n : Type*) [Fintype n] [DecidableEq n] :
    Matrix n n R →ₗ[R] Matrix n n R →ₗ[R] R :=
  LinearMap.mk₂ R (fun A B => (A * B).trace)
    (fun A₁ A₂ B => by rw [add_mul, Matrix.trace_add])
    (fun r A B => by rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul])
    (fun A B₁ B₂ => by rw [mul_add, Matrix.trace_add])
    (fun r A B => by rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul])

@[simp]
theorem tracePairingBilin_apply {n : Type*} [Fintype n] [DecidableEq n]
    (A B : Matrix n n R) :
    tracePairingBilin R n A B = (A * B).trace := rfl

/-- Symmetry of the bilinear trace pairing on `Matrix n n R`. -/
theorem tracePairingBilin_symm {n : Type*} [Fintype n] [DecidableEq n]
    (A B : Matrix n n R) :
    tracePairingBilin R n A B = tracePairingBilin R n B A :=
  Matrix.trace_mul_comm A B

/-- Nondegeneracy of `tracePairingBilin` (left kernel is `⊥`), via `TraceFormRadical`. -/
theorem ker_tracePairingBilin_eq_bot {n : Type*} [Fintype n] [DecidableEq n] :
    LinearMap.ker (tracePairingBilin R n) = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro A hA
  rw [LinearMap.mem_ker] at hA
  exact ExoticS4.TraceFormRadical.tr_mul_eq_zero A fun B => by
    have := congrArg (fun f : Matrix n n R →ₗ[R] R => f B) hA
    simpa using this

/-- Conjugation invariance of the trace pairing for any invertible matrix `P ∈ GL_n(R)`. -/
theorem tracePairingBilin_conj {n : Type*} [Fintype n] [DecidableEq n]
    (P : GeneralLinearGroup n R) (A B : Matrix n n R) :
    tracePairingBilin R n
        ((P : Matrix n n R) * A * ((P⁻¹ : GeneralLinearGroup n R) : Matrix n n R))
        ((P : Matrix n n R) * B * ((P⁻¹ : GeneralLinearGroup n R) : Matrix n n R)) =
      tracePairingBilin R n A B := by
  have hinv : ((P⁻¹ : GeneralLinearGroup n R) : Matrix n n R) * (P : Matrix n n R) = 1 := by
    rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  simp only [tracePairingBilin_apply]
  have hmul :
      ((P : Matrix n n R) * A * ((P⁻¹ : GeneralLinearGroup n R) : Matrix n n R)) *
        ((P : Matrix n n R) * B * ((P⁻¹ : GeneralLinearGroup n R) : Matrix n n R)) =
      (P : Matrix n n R) * (A * B) * ((P⁻¹ : GeneralLinearGroup n R) : Matrix n n R) := by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc ((P⁻¹ : GeneralLinearGroup n R) : Matrix n n R) (P : Matrix n n R),
      hinv, Matrix.one_mul]
  rw [hmul, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hinv, Matrix.one_mul]

/-- The matrix Gram matrix is invariant under simultaneous `GL_n(K)` conjugation. -/
theorem gramMatrix_conj {K : Type*} [Field K] {n m : ℕ}
    (P : GeneralLinearGroup (Fin n) K) (X : Fin m → Matrix (Fin n) (Fin n) K) :
    ExoticS4.GramMatrix.gramMatrix
        (fun i => (P : Matrix (Fin n) (Fin n) K) * X i *
          ((P⁻¹ : GeneralLinearGroup (Fin n) K) : Matrix (Fin n) (Fin n) K)) =
      ExoticS4.GramMatrix.gramMatrix X := by
  ext i j
  simp only [ExoticS4.GramMatrix.gramMatrix_apply]
  exact tracePairingBilin_conj P (X i) (X j)

/-- Simultaneous `SL₂(K)` conjugation preserves the `9 × 9` adjoint Gram matrix. -/
theorem gramMatrix_adMat_conj {K : Type*} [Field K]
    (h : SpecialLinearGroup (Fin 2) K) (v : Fin 9 → SpecialLinearGroup (Fin 2) K) :
    ExoticS4.GramMatrix.gramMatrix (fun i => adMat (h * v i * h⁻¹)) =
      ExoticS4.GramMatrix.gramMatrix (fun i => adMat (v i)) := by
  ext i j
  simp only [ExoticS4.GramMatrix.gramMatrix_apply, ← map_mul]
  have hconj : h * v i * h⁻¹ * (h * v j * h⁻¹) = h * (v i * v j) * h⁻¹ := by group
  rw [hconj, trace_adMat, trace_adMat]
  have htr : (h * (v i * v j) * h⁻¹).val.trace = (v i * v j).val.trace := by
    exact ExoticS4.SurfaceTraceIdentities.tr_conj h (v i * v j)
  rw [htr]

/-- A `9`-tuple in `M₃(K)` spans `M₃(K)` if and only if its trace Gram determinant is nonzero. -/
theorem span_eq_top_iff_gramMatrix_det_ne_zero {K : Type*} [Field K]
    (X : Fin 9 → Matrix (Fin 3) (Fin 3) K) :
    Submodule.span K (Set.range X) = ⊤ ↔ (ExoticS4.GramMatrix.gramMatrix X).det ≠ 0 := by
  have h9 : (9 : ℕ) = 3 * 3 := by decide
  constructor
  · intro hspan
    have hcard : Fintype.card (Fin 9) = Module.finrank K (Matrix (Fin 3) (Fin 3) K) := by
      rw [Module.finrank_matrix, Module.finrank_self, mul_one, Fintype.card_fin, Fintype.card_fin]
    have hli : LinearIndependent K X :=
      linearIndependent_of_top_le_span_of_card_eq_finrank hspan.ge hcard
    exact ExoticS4.GramMatrix.gramMatrix_det_ne_zero_of_span_eq_top X hspan hli
  · intro hdet
    exact ExoticS4.GramMatrix.span_eq_top_of_gramMatrix_det_ne_zero X h9 hdet

end TracePairingAndGram

/-! ### 1.3 Burnside–Gram equivalence over algebraically closed fields -/

section BurnsideGramBridge

variable {K : Type*} [Field K] [IsAlgClosed K] {G : Type*} [Group G]

/-- **Burnside–Gram nine-word extraction** (`AdjointBurnside` × `Gram` × `AdjointSL2`):
if `ρ : G →* SL₂(K)` (`K` algebraically closed) has irreducible adjoint representation on `K³`,
then there exist nine words `v : Fin 9 → G` whose adjoint images span `M₃(K)` **and** whose
squared-trace Gram determinant `det ((tr(ρ(vᵢ) ρ(vⱼ)))² - 1)` is nonzero. -/
theorem exists_nine_gram_det_ne_zero_of_irreducible
    (ρ : G →* SpecialLinearGroup (Fin 2) K)
    (hirr : ∀ W : Submodule K (Fin 3 → K),
      (∀ g : G, ∀ x ∈ W, adMat (ρ g) *ᵥ x ∈ W) → W = ⊥ ∨ W = ⊤) :
    ∃ v : Fin 9 → G,
      Submodule.span K (Set.range fun i => adMat (ρ (v i))) = ⊤ ∧
      (Matrix.of fun i j => (ρ (v i) * ρ (v j)).val.trace ^ 2 - 1).det ≠ 0 := by
  obtain ⟨v, hspan⟩ := exists_nine_span_top ρ hirr
  refine ⟨v, hspan, ?_⟩
  rw [← gramMatrix_adMat (fun i => ρ (v i))]
  exact (span_eq_top_iff_gramMatrix_det_ne_zero (fun i => adMat (ρ (v i)))).mp hspan

/-- Over an algebraically closed field `K` of characteristic `≠ 2`, the adjoint images of all of
`SL₂(K)` span `M₃(K)` (combining `AdjointAbsoluteIrreducibility` and `AdjointBurnside`). -/
theorem span_adMat_full_SL2_eq_top (h2 : (2 : K) ≠ 0) :
    Submodule.span K (Set.range (adMat : SpecialLinearGroup (Fin 2) K → _)) = ⊤ :=
  span_adMat_range_eq_top (MonoidHom.id (SpecialLinearGroup (Fin 2) K))
    fun _ hW => adjointS_invariant_eq_bot_or_top h2 hW

/-- Over an algebraically closed field `K` of characteristic `≠ 2`, there exist nine elements of
`SL₂(K)` whose adjoint matrices form a basis of `M₃(K)` with nonvanishing Gram determinant. -/
theorem exists_nine_SL2_gram_det_ne_zero (h2 : (2 : K) ≠ 0) :
    ∃ v : Fin 9 → SpecialLinearGroup (Fin 2) K,
      Submodule.span K (Set.range fun i => adMat (v i)) = ⊤ ∧
      (Matrix.of fun i j => (v i * v j).val.trace ^ 2 - 1).det ≠ 0 :=
  exists_nine_gram_det_ne_zero_of_irreducible
    (MonoidHom.id (SpecialLinearGroup (Fin 2) K))
    fun _ hW => adjointS_invariant_eq_bot_or_top h2 hW

/-- **Adjoint-irreducibility trace rigidity**
(`AdjointBurnside` × `AdjointSL2` × `TraceFormRadical`):
if `ρ : G →* SL₂(K)` has irreducible adjoint representation and `c ∈ SL₂(K)` preserves all
squared traces `tr(c · ρ g)² = tr(ρ g)²`, then `adMat c = 1` and `c = 1 ∨ c = -1`. -/
theorem eq_one_or_neg_one_of_irreducible_sqTrace
    (ρ : G →* SpecialLinearGroup (Fin 2) K)
    (hirr : ∀ W : Submodule K (Fin 3 → K),
      (∀ g : G, ∀ x ∈ W, adMat (ρ g) *ᵥ x ∈ W) → W = ⊥ ∨ W = ⊤)
    {c : SpecialLinearGroup (Fin 2) K}
    (htr : ∀ g : G, (c * ρ g).val.trace ^ 2 = (ρ g).val.trace ^ 2) :
    adMat c = 1 ∧ (c = 1 ∨ c = -1) := by
  have hspan : Submodule.span K (Set.range fun g => adMat (ρ g)) = ⊤ :=
    span_adMat_range_eq_top ρ hirr
  have had : adMat c = 1 := adMat_eq_one_of_span_eq_top hspan htr
  exact ⟨had, (adMat_eq_one_iff c).mp had⟩

/-- **Belt-unipotent obstruction from adjoint irreducibility**: when `(2 : K) ≠ 0`, an
adjoint-irreducible representation `ρ : G →* SL₂(K)` cannot preserve the belt-unipotent squared
traces on all `g : G`. -/
theorem not_forall_belt_sqTrace_of_irreducible (h2 : (2 : K) ≠ 0)
    (ρ : G →* SpecialLinearGroup (Fin 2) K)
    (hirr : ∀ W : Submodule K (Fin 3 → K),
      (∀ g : G, ∀ x ∈ W, adMat (ρ g) *ᵥ x ∈ W) → W = ⊥ ∨ W = ⊤)
    (hbelt : ∀ g : G,
      (ρ g * beltUnipotent).val.trace ^ 2 = (ρ g).val.trace ^ 2 ∧
      (ρ g * beltUnipotent⁻¹).val.trace ^ 2 = (ρ g).val.trace ^ 2) :
    False := by
  obtain ⟨v, _, hdet⟩ := exists_nine_gram_det_ne_zero_of_irreducible ρ hirr
  exact not_forall_belt_sqTrace_eq_of_gram_det_ne_zero h2 hdet (fun i => hbelt (v i))

end BurnsideGramBridge

/-! ### 1.4 Universal pushforward of the `NineWordGram` integer witness -/

section NineWordUniversal

open ExoticS4.NineWordGram

/-- Push forward the nine explicit integer words of `NineWordGram` to `SL₂(R)` for any
commutative ring `R`. -/
def wordPush (R : Type*) [CommRing R] : Fin 9 → SpecialLinearGroup (Fin 2) R :=
  fun i => SpecialLinearGroup.map (Int.castRingHom R) (wordInt i)

/-- The squared-trace `9 × 9` Gram matrix of `wordPush R`. -/
def sqTraceGramPush (R : Type*) [CommRing R] : Matrix (Fin 9) (Fin 9) R :=
  Matrix.of fun i j => (wordPush R i * wordPush R j).val.trace ^ 2 - 1

/-- `wordA` coincides with the integral belt unipotent `beltUnipotent`. -/
theorem wordA_eq_beltUnipotent : wordA = beltUnipotent (R := ℤ) := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- `wordPush (ZMod 5)` coincides definitionally with `NineWordGram.wordMod5`. -/
theorem wordPush_zmod5 : wordPush (ZMod 5) = wordMod5 := rfl

/-- Traces of products of `wordPush R` are the casts of the integer traces. -/
theorem wordPush_mul_trace (R : Type*) [CommRing R] (i j : Fin 9) :
    (wordPush R i * wordPush R j).val.trace =
      Int.castRingHom R ((wordInt i * wordInt j).val.trace) := by
  have h : wordPush R i * wordPush R j =
      SpecialLinearGroup.map (Int.castRingHom R) (wordInt i * wordInt j) := by
    simp only [wordPush, map_mul]
  rw [h]
  exact (AddMonoidHom.map_trace (Int.castRingHom R) (wordInt i * wordInt j).val).symm

/-- The pushed-forward Gram matrix equals `sqTraceGramInt.map (Int.castRingHom R)`. -/
theorem sqTraceGramPush_eq_map (R : Type*) [CommRing R] :
    sqTraceGramPush R = sqTraceGramInt.map (Int.castRingHom R) := by
  ext i j
  simp only [sqTraceGramPush, sqTraceGramInt, Matrix.map_apply, Matrix.of_apply,
    map_sub, map_pow, map_one, wordPush_mul_trace]

/-- The determinant of `sqTraceGramPush R` is the integer cast of `sqTraceGramInt.det`. -/
theorem sqTraceGramPush_det (R : Type*) [CommRing R] :
    (sqTraceGramPush R).det = (sqTraceGramInt.det : R) := by
  rw [sqTraceGramPush_eq_map]
  exact (RingHom.map_det (Int.castRingHom R) sqTraceGramInt).symm

/-- Over any field `K`, the adjoint Gram matrix of `wordPush K` equals `sqTraceGramPush K`. -/
theorem gramMatrix_adMat_wordPush (K : Type*) [Field K] :
    ExoticS4.GramMatrix.gramMatrix (fun i => adMat (wordPush K i)) = sqTraceGramPush K :=
  gramMatrix_adMat (wordPush K)

/-- Over **any** field `K` of characteristic `0`, the explicit nine words `wordPush K` have
nonvanishing squared-trace Gram determinant (no `IsAlgClosed` hypothesis needed). -/
theorem sqTraceGramPush_det_ne_zero_of_charZero (K : Type*) [Field K] [CharZero K] :
    (sqTraceGramPush K).det ≠ 0 := by
  rw [sqTraceGramPush_det]
  exact_mod_cast sqTraceGramInt_det_ne_zero

/-- Over **any** field `K` of characteristic `0`, the adjoint Gram matrix of `wordPush K` has
nonzero determinant. -/
theorem gramMatrix_adMat_wordPush_det_ne_zero (K : Type*) [Field K] [CharZero K] :
    (ExoticS4.GramMatrix.gramMatrix (fun i => adMat (wordPush K i))).det ≠ 0 := by
  rw [gramMatrix_adMat_wordPush]
  exact sqTraceGramPush_det_ne_zero_of_charZero K

/-- Explicit `9`-element basis of `M₃(K)` given by `adMat (wordPush K i)` over any field `K` of
characteristic `0`. -/
def wordPushBasisM3 (K : Type*) [Field K] [CharZero K] :
    Module.Basis (Fin 9) K (Matrix (Fin 3) (Fin 3) K) :=
  ExoticS4.GramMatrix.basisOfGramMatrixDetNeZero (fun i => adMat (wordPush K i))
    (by decide : (9 : ℕ) = 3 * 3) (gramMatrix_adMat_wordPush_det_ne_zero K)

/-- Over any field `K` of characteristic `0`, the adjoint images of `wordPush K` span `M₃(K)`. -/
theorem span_adMat_wordPush_eq_top (K : Type*) [Field K] [CharZero K] :
    Submodule.span K (Set.range fun i => adMat (wordPush K i)) = ⊤ :=
  ExoticS4.GramMatrix.span_eq_top_of_gramMatrix_det_ne_zero (fun i => adMat (wordPush K i))
    (by decide : (9 : ℕ) = 3 * 3) (gramMatrix_adMat_wordPush_det_ne_zero K)

/-- Explicit nine-word rigidity over any field `K` of characteristic `0`: any `c ∈ SL₂(K)`
preserving the nine squared traces `tr(c · wordPush K i)² = tr(wordPush K i)²` satisfies
`adMat c = 1` and `c = 1 ∨ c = -1`. -/
theorem wordPush_rigidity_charZero {K : Type*} [Field K] [CharZero K]
    {c : SpecialLinearGroup (Fin 2) K}
    (htr : ∀ i : Fin 9, (c * wordPush K i).val.trace ^ 2 = (wordPush K i).val.trace ^ 2) :
    adMat c = 1 ∧ (c = 1 ∨ c = -1) :=
  ⟨adMat_eq_one_of_gram_sqTrace (sqTraceGramPush_det_ne_zero_of_charZero K) htr,
   eq_one_or_neg_one_of_gram_sqTrace (sqTraceGramPush_det_ne_zero_of_charZero K) htr⟩

/-- Belt-unipotent obstruction for `wordPush K` over any field `K` of characteristic `0`. -/
theorem wordPush_belt_obstruction_charZero {K : Type*} [Field K] [CharZero K]
    (hbelt : ∀ i : Fin 9,
      (wordPush K i * beltUnipotent).val.trace ^ 2 = (wordPush K i).val.trace ^ 2 ∧
      (wordPush K i * beltUnipotent⁻¹).val.trace ^ 2 = (wordPush K i).val.trace ^ 2) :
    False :=
  not_forall_belt_sqTrace_eq_of_gram_det_ne_zero (by norm_num : (2 : K) ≠ 0)
    (sqTraceGramPush_det_ne_zero_of_charZero K) hbelt

section ZMod5Witness

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- Over `ZMod 5`, the adjoint Gram determinant of `wordMod5` is nonzero. -/
theorem gramMatrix_adMat_wordMod5_det_ne_zero :
    (ExoticS4.GramMatrix.gramMatrix (fun i => adMat (wordMod5 i))).det ≠ 0 := by
  rw [gramMatrix_adMat]
  exact sqTraceGramMod5_det_ne_zero

/-- Explicit `9`-element basis of `M₃(ZMod 5)` given by `adMat (wordMod5 i)`. -/
def wordMod5BasisM3 : Module.Basis (Fin 9) (ZMod 5) (Matrix (Fin 3) (Fin 3) (ZMod 5)) :=
  ExoticS4.GramMatrix.basisOfGramMatrixDetNeZero (fun i => adMat (wordMod5 i))
    (by decide : (9 : ℕ) = 3 * 3) gramMatrix_adMat_wordMod5_det_ne_zero

/-- Over `ZMod 5`, the adjoint images of `wordMod5` span `M₃(ZMod 5)`. -/
theorem span_adMat_wordMod5_eq_top :
    Submodule.span (ZMod 5) (Set.range fun i => adMat (wordMod5 i)) = ⊤ :=
  ExoticS4.GramMatrix.span_eq_top_of_gramMatrix_det_ne_zero (fun i => adMat (wordMod5 i))
    (by decide : (9 : ℕ) = 3 * 3) gramMatrix_adMat_wordMod5_det_ne_zero

/-- Explicit nine-word rigidity over `ZMod 5`. -/
theorem wordMod5_rigidity {c : SpecialLinearGroup (Fin 2) (ZMod 5)}
    (htr : ∀ i : Fin 9, (c * wordMod5 i).val.trace ^ 2 = (wordMod5 i).val.trace ^ 2) :
    adMat c = 1 ∧ (c = 1 ∨ c = -1) :=
  ⟨adMat_eq_one_of_gram_sqTrace sqTraceGramMod5_det_ne_zero htr,
   eq_one_or_neg_one_of_gram_sqTrace sqTraceGramMod5_det_ne_zero htr⟩

/-- Belt-unipotent obstruction for `wordMod5` over `ZMod 5`. -/
theorem wordMod5_belt_obstruction
    (hbelt : ∀ i : Fin 9,
      (wordMod5 i * beltUnipotent).val.trace ^ 2 = (wordMod5 i).val.trace ^ 2 ∧
      (wordMod5 i * beltUnipotent⁻¹).val.trace ^ 2 = (wordMod5 i).val.trace ^ 2) :
    False :=
  not_forall_belt_sqTrace_eq_of_gram_det_ne_zero (by decide : (2 : ZMod 5) ≠ 0)
    sqTraceGramMod5_det_ne_zero hbelt

end ZMod5Witness

end NineWordUniversal

/-! ### 1.5 Bundled `AdjointBurnsideGramPackage` -/

/-- Bundled adjoint-representation, Burnside-spanning, trace-form, and nine-word Gram package over
a field `K` of characteristic `≠ 2`. -/
structure AdjointBurnsideGramPackage (K : Type*) [Field K] where
  /-- Characteristic `≠ 2` witness. -/
  two_ne_zero : (2 : K) ≠ 0
  /-- Nine `SL₂(K)` test words. -/
  words : Fin 9 → SpecialLinearGroup (Fin 2) K
  /-- Nonvanishing squared-trace Gram determinant. -/
  sqTraceGram_det_ne_zero :
    (Matrix.of fun i j => (words i * words j).val.trace ^ 2 - 1).det ≠ 0
  /-- Explicit `9`-element basis of `M₃(K)` formed by `adMat (words i)`. -/
  basisM3 : Module.Basis (Fin 9) K (Matrix (Fin 3) (Fin 3) K)
  /-- The basis vectors are `adMat (words i)`. -/
  basisM3_apply : ∀ i : Fin 9, basisM3 i = adMat (words i)
  /-- Adjoint spanning of `M₃(K)`. -/
  span_eq_top : Submodule.span K (Set.range fun i => adMat (words i)) = ⊤
  /-- Squared-trace rigidity on the nine words forces `adMat c = 1` and `c = ±1`. -/
  rigidity : ∀ c : SpecialLinearGroup (Fin 2) K,
    (∀ i : Fin 9, (c * words i).val.trace ^ 2 = (words i).val.trace ^ 2) →
    adMat c = 1 ∧ (c = 1 ∨ c = -1)
  /-- Belt-unipotent obstruction against the nine words. -/
  belt_obstruction :
    (∀ i : Fin 9,
      (words i * beltUnipotent).val.trace ^ 2 = (words i).val.trace ^ 2 ∧
      (words i * beltUnipotent⁻¹).val.trace ^ 2 = (words i).val.trace ^ 2) →
    False
  /-- Absolute irreducibility of `SL₂(K)` acting via `adMat` on `K³`. -/
  abs_irreducible : ∀ W : Submodule K (Fin 3 → K),
    (∀ g : SpecialLinearGroup (Fin 2) K, ∀ x ∈ W, adMat g *ᵥ x ∈ W) → W = ⊥ ∨ W = ⊤

/-- Construct `AdjointBurnsideGramPackage` from any nine words with nonvanishing squared-trace
Gram determinant over a field `K` with `2 ≠ 0`. -/
def AdjointBurnsideGramPackage.ofNineWords {K : Type*} [Field K] (h2 : (2 : K) ≠ 0)
    (v : Fin 9 → SpecialLinearGroup (Fin 2) K)
    (hdet : (Matrix.of fun i j => (v i * v j).val.trace ^ 2 - 1).det ≠ 0) :
    AdjointBurnsideGramPackage K where
  two_ne_zero := h2
  words := v
  sqTraceGram_det_ne_zero := hdet
  basisM3 :=
    ExoticS4.GramMatrix.basisOfGramMatrixDetNeZero (fun i => adMat (v i))
      (by decide : (9 : ℕ) = 3 * 3) (by rw [gramMatrix_adMat]; exact hdet)
  basisM3_apply i := by
    simp [ExoticS4.GramMatrix.basisOfGramMatrixDetNeZero]
  span_eq_top :=
    ExoticS4.GramMatrix.span_eq_top_of_gramMatrix_det_ne_zero (fun i => adMat (v i))
      (by decide : (9 : ℕ) = 3 * 3) (by rw [gramMatrix_adMat]; exact hdet)
  rigidity c htr :=
    ⟨adMat_eq_one_of_gram_sqTrace hdet htr, eq_one_or_neg_one_of_gram_sqTrace hdet htr⟩
  belt_obstruction := not_forall_belt_sqTrace_eq_of_gram_det_ne_zero h2 hdet
  abs_irreducible _ hW := adjointS_invariant_eq_bot_or_top h2 hW

/-- Canonical `AdjointBurnsideGramPackage` over any field `K` of characteristic `0`, built from
the explicit `NineWordGram` integer witness `wordPush K`. -/
def AdjointBurnsideGramPackage.ofCharZero (K : Type*) [Field K] [CharZero K] :
    AdjointBurnsideGramPackage K :=
  AdjointBurnsideGramPackage.ofNineWords (by norm_num : (2 : K) ≠ 0)
    (wordPush K) (sqTraceGramPush_det_ne_zero_of_charZero K)

/-- Canonical `AdjointBurnsideGramPackage` over an algebraically closed field `K` with `2 ≠ 0`,
extracted via Burnside's theorem from an adjoint-irreducible representation `ρ : G →* SL₂(K)`. -/
def AdjointBurnsideGramPackage.ofBurnside {K : Type*} [Field K] [IsAlgClosed K]
    (h2 : (2 : K) ≠ 0) {G : Type*} [Group G]
    (ρ : G →* SpecialLinearGroup (Fin 2) K)
    (hirr : ∀ W : Submodule K (Fin 3 → K),
      (∀ g : G, ∀ x ∈ W, adMat (ρ g) *ᵥ x ∈ W) → W = ⊥ ∨ W = ⊤) :
    AdjointBurnsideGramPackage K :=
  let h := exists_nine_gram_det_ne_zero_of_irreducible ρ hirr
  AdjointBurnsideGramPackage.ofNineWords h2 (fun i => ρ (Classical.choose h i))
    (Classical.choose_spec h).2

/-- Canonical `AdjointBurnsideGramPackage` over `ZMod 5` from `NineWordGram.wordMod5`. -/
def AdjointBurnsideGramPackage.ofZMod5 :
    letI : Fact (Nat.Prime 5) := ⟨by decide⟩
    AdjointBurnsideGramPackage (ZMod 5) := by
  letI : Fact (Nat.Prime 5) := ⟨by decide⟩
  exact AdjointBurnsideGramPackage.ofNineWords (by decide : (2 : ZMod 5) ≠ 0)
    ExoticS4.NineWordGram.wordMod5 ExoticS4.NineWordGram.sqTraceGramMod5_det_ne_zero

end AdjointBurnsideGram

/-!
## Section 2: `IrreducibleSurfaceCharacterPackage`

Bridging `IrreduciblePairNormalForm`, `SurfaceTraceIdentities`, `PantsCharacterAlgebra`,
`TraceRing`, and `AdjointSL2`: commutator-determinant irreducibility, full `GL₂`-conjugation
invariance of all nine surface invariants, sign-flip equivariant evaluation of the `PGL₂` pants
character algebra, exact identification of the Galois norm with the pair-of-pants reducible
factorization, and equality of the squared-trace and adjoint-trace subalgebras with integrality
and prime lying-over.
-/

section IrreducibleSurfaceCharacter

open ExoticS4.IrreduciblePairNormalForm
open ExoticS4.SurfaceTraceIdentities
open ExoticS4.PantsCharacterAlgebra
open ExoticS4.TraceRing
open ExoticS4.AdjointSL2

/-! ### 2.1 `IrreduciblePairNormalForm` × `SurfaceTraceIdentities` × `AdjointSL2` -/

section NormalFormSurfaceBridge

variable {R : Type*} [CommRing R]

/-- Commutator-determinant formula for a diagonal-normal pair `(diag(λ, λ⁻¹), M₂)`:
`det (M₁ M₂ - M₂ M₁) = (λ - λ⁻¹)² * M₂ 0 1 * M₂ 1 0`. -/
theorem det_commutator_diagSL (lam : Rˣ) (M₂ : SpecialLinearGroup (Fin 2) R) :
    ((diagSL lam : Matrix (Fin 2) (Fin 2) R) * M₂.val -
        M₂.val * (diagSL lam : Matrix (Fin 2) (Fin 2) R)).det =
      ((lam : R) - ((lam⁻¹ : Rˣ) : R)) ^ 2 *
        (M₂ : Matrix (Fin 2) (Fin 2) R) 0 1 * (M₂ : Matrix (Fin 2) (Fin 2) R) 1 0 := by
  have h1 := trace_commutator_sub_two_diag lam M₂
  have h2 := tr_commutator_sub_two (diagSL lam) M₂
  change tr (diagSL lam * M₂ * (diagSL lam)⁻¹ * M₂⁻¹) - 2 = _ at h1
  linear_combination h2 - h1

/-- Over a field `K` with `λ ≠ λ⁻¹`, `(diag(λ, λ⁻¹), M₂)` is irreducible if and only if
`det (M₁ M₂ - M₂ M₁) ≠ 0`. -/
theorem irreducible_iff_det_commutator_ne_zero {K : Type*} [Field K]
    {lam : Kˣ} (hlam : (lam : K) ≠ ((lam⁻¹ : Kˣ) : K))
    (M₂ : SpecialLinearGroup (Fin 2) K) :
    IsIrreduciblePair (diagSL lam : Matrix (Fin 2) (Fin 2) K) M₂.val ↔
      ((diagSL lam : Matrix (Fin 2) (Fin 2) K) * M₂.val -
        M₂.val * (diagSL lam : Matrix (Fin 2) (Fin 2) K)).det ≠ 0 := by
  rw [irreducible_iff_trace_commutator_ne_two hlam M₂]
  have h := tr_commutator_sub_two (diagSL lam) M₂
  constructor
  · intro hne hdet
    apply hne
    have h0 : tr (diagSL lam * M₂ * (diagSL lam)⁻¹ * M₂⁻¹) - 2 = 0 := by
      rw [h, hdet, neg_zero]
    exact sub_eq_zero.mp h0
  · intro hdet htr
    apply hdet
    have h0 : -((diagSL lam : Matrix (Fin 2) (Fin 2) K) * M₂.val -
        M₂.val * (diagSL lam : Matrix (Fin 2) (Fin 2) K)).det = 0 := by
      rw [← h]
      change (diagSL lam * M₂ * (diagSL lam)⁻¹ * M₂⁻¹).val.trace - 2 = 0
      rw [htr, sub_self]
    exact neg_eq_zero.mp h0

/-- Over a field `K` with `2 ≠ 0` and `λ ≠ λ⁻¹`, `(diag(λ, λ⁻¹), M₂)` is irreducible if and only
if its shifted trace square differs from the reducible value `(x - 4) (y - 4)`. -/
theorem irreducible_iff_shiftedTrace_sq_ne {K : Type*} [Field K] (h2 : (2 : K) ≠ 0)
    {lam : Kˣ} (hlam : (lam : K) ≠ ((lam⁻¹ : Kˣ) : K))
    (M₂ : SpecialLinearGroup (Fin 2) K) :
    IsIrreduciblePair (diagSL lam : Matrix (Fin 2) (Fin 2) K) M₂.val ↔
      shiftedTr (diagSL lam) M₂ ^ 2 ≠ (sqTr (diagSL lam) - 4) * (sqTr M₂ - 4) := by
  rw [irreducible_iff_trace_commutator_ne_two hlam M₂, shiftedTrace_sq (diagSL lam) M₂]
  have h4 : (4 : K) ≠ 0 := by
    have : (4 : K) = 2 * 2 := by norm_num
    rw [this]
    exact mul_ne_zero h2 h2
  constructor
  · intro hne heq
    apply hne
    have hmul : 4 * (tr (diagSL lam * M₂ * (diagSL lam)⁻¹ * M₂⁻¹) - 2) = 0 := by
      linear_combination heq
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left h4)
  · intro hne htr
    apply hne
    change tr (diagSL lam * M₂ * (diagSL lam)⁻¹ * M₂⁻¹) = 2 at htr
    rw [htr]
    ring

/-- Any reducible pair `(diag(λ, λ⁻¹), M₂)` over a field `K` with `λ ≠ λ⁻¹` satisfies the
degenerate pair-of-pants equation `(x + y + w - 4)² = x y w`. -/
theorem pants_reducible_of_not_irreducible {K : Type*} [Field K]
    {lam : Kˣ} (hlam : (lam : K) ≠ ((lam⁻¹ : Kˣ) : K))
    {M₂ : SpecialLinearGroup (Fin 2) K}
    (hred : ¬ IsIrreduciblePair (diagSL lam : Matrix (Fin 2) (Fin 2) K) M₂.val) :
    (sqTr (diagSL lam) + sqTr M₂ + sqTr (diagSL lam * M₂) - 4) ^ 2 =
      sqTr (diagSL lam) * sqTr M₂ * sqTr (diagSL lam * M₂) := by
  have hd : tr (diagSL lam * M₂ * (diagSL lam)⁻¹ * M₂⁻¹) = 2 := by
    by_contra hne
    exact hred ((irreducible_iff_trace_commutator_ne_two hlam M₂).mpr hne)
  exact pants_reducible_of_tr_comm_eq_two hd

/-- `conjSL P` is a group automorphism (preserves products and inverses) of `SL₂(R)`. -/
theorem conjSL_mul_sl (P : GeneralLinearGroup (Fin 2) R)
    (A B : SpecialLinearGroup (Fin 2) R) :
    conjSL P (A * B) = conjSL P A * conjSL P B :=
  Subtype.ext (conjMat_mul_mat P A.val B.val)

/-- `conjSL P` preserves inverses in `SL₂(R)`. -/
theorem conjSL_inv (P : GeneralLinearGroup (Fin 2) R) (A : SpecialLinearGroup (Fin 2) R) :
    conjSL P A⁻¹ = (conjSL P A)⁻¹ := by
  apply mul_left_cancel (a := conjSL P A)
  rw [← conjSL_mul_sl, mul_inv_cancel, mul_inv_cancel]
  apply Subtype.ext
  change conjMat P (1 : Matrix (Fin 2) (Fin 2) R) = 1
  rw [conjMat, Matrix.mul_one, ← Units.val_mul, mul_inv_cancel, Units.val_one]

/-- Trace is invariant under `GL₂(R)` conjugation `conjSL`. -/
theorem tr_conjSL (P : GeneralLinearGroup (Fin 2) R) (A : SpecialLinearGroup (Fin 2) R) :
    tr (conjSL P A) = tr A :=
  trace_conjMat P A.val

/-- Product trace is invariant under simultaneous `GL₂(R)` conjugation `conjSL`. -/
theorem tr_mul_conjSL (P : GeneralLinearGroup (Fin 2) R)
    (A B : SpecialLinearGroup (Fin 2) R) :
    tr (conjSL P A * conjSL P B) = tr (A * B) := by
  rw [← conjSL_mul_sl, tr_conjSL]

/-- Commutator trace is invariant under simultaneous `GL₂(R)` conjugation `conjSL`. -/
theorem tr_commutator_conjSL (P : GeneralLinearGroup (Fin 2) R)
    (A B : SpecialLinearGroup (Fin 2) R) :
    tr (conjSL P A * conjSL P B * (conjSL P A)⁻¹ * (conjSL P B)⁻¹) =
      tr (A * B * A⁻¹ * B⁻¹) := by
  rw [← conjSL_inv, ← conjSL_inv, ← conjSL_mul_sl, ← conjSL_mul_sl, ← conjSL_mul_sl, tr_conjSL]

/-- Full `GL₂(R)`-conjugation invariance of all nine `SurfaceTraceIdentities` invariants
`(a, b, c, d, x, y, w, z, Z)`. -/
theorem conjSL_surface_invariance (P : GeneralLinearGroup (Fin 2) R)
    (A B : SpecialLinearGroup (Fin 2) R) :
    (tr (conjSL P A), tr (conjSL P B), tr (conjSL P A * conjSL P B),
        tr (conjSL P A * conjSL P B * (conjSL P A)⁻¹ * (conjSL P B)⁻¹),
        sqTr (conjSL P A), sqTr (conjSL P B), sqTr (conjSL P A * conjSL P B),
        tripleTr (conjSL P A) (conjSL P B), shiftedTr (conjSL P A) (conjSL P B)) =
      (tr A, tr B, tr (A * B), tr (A * B * A⁻¹ * B⁻¹),
        sqTr A, sqTr B, sqTr (A * B), tripleTr A B, shiftedTr A B) := by
  simp only [sqTr, tripleTr, shiftedTr, tr_conjSL, tr_mul_conjSL, tr_commutator_conjSL]

/-- Adjoint trace equals `sqTr A - 1`. -/
theorem trace_adMat_eq_sqTr_sub_one (A : SpecialLinearGroup (Fin 2) R) :
    (adMat A).trace = sqTr A - 1 :=
  trace_adMat A

/-- Multiplicative adjoint trace equals `sqTr (A * B) - 1`. -/
theorem trace_adMat_mul_eq_sqTr_sub_one (A B : SpecialLinearGroup (Fin 2) R) :
    (adMat A * adMat B).trace = sqTr (A * B) - 1 :=
  trace_adMat_mul A B

/-- Adjoint trace of a commutator `[A, B]` expressed in terms of the surface invariants
`(x, y, w, z)`. -/
theorem trace_adMat_commutator (A B : SpecialLinearGroup (Fin 2) R) :
    (adMat (A * B * A⁻¹ * B⁻¹)).trace =
      (sqTr A + sqTr B + sqTr (A * B) - tripleTr A B - 2) ^ 2 - 1 := by
  rw [trace_adMat]
  change tr (A * B * A⁻¹ * B⁻¹) ^ 2 - 1 = _
  rw [tr_commutator]

/-- Adjoint trace is invariant under `GL₂(R)` conjugation `conjSL`. -/
theorem trace_adMat_conjSL (P : GeneralLinearGroup (Fin 2) R)
    (A : SpecialLinearGroup (Fin 2) R) :
    (adMat (conjSL P A)).trace = (adMat A).trace := by
  rw [trace_adMat_eq_sqTr_sub_one, trace_adMat_eq_sqTr_sub_one, sqTr, sqTr, tr_conjSL]

end NormalFormSurfaceBridge

/-! ### 2.2 `PantsCharacterAlgebra` evaluation, Galois norm, and discriminant bridge -/

section PantsEvaluationBridge

variable {R : Type*} [CommRing R]

/-- Sign-flip action of `ε : ℤˣ` on `SL₂(R)` sending `1 ↦ A` and `-1 ↦ -A`. -/
def signSL2 (ε : ℤˣ) (A : SpecialLinearGroup (Fin 2) R) : SpecialLinearGroup (Fin 2) R :=
  if ε = 1 then A else -A

theorem tr_signSL2 (ε : ℤˣ) (A : SpecialLinearGroup (Fin 2) R) :
    tr (signSL2 ε A) = ((ε : ℤ) : R) * tr A := by
  rcases Int.units_eq_one_or ε with rfl | rfl
  · simp [signSL2]
  · simp [signSL2, tr_neg]

theorem signSL2_mul (ε₁ ε₂ : ℤˣ) (A B : SpecialLinearGroup (Fin 2) R) :
    signSL2 ε₁ A * signSL2 ε₂ B = signSL2 (ε₁ * ε₂) (A * B) := by
  rcases Int.units_eq_one_or ε₁ with rfl | rfl <;>
    rcases Int.units_eq_one_or ε₂ with rfl | rfl
  · simp [signSL2]
  · simp only [signSL2, ite_true, show (-1 : ℤˣ) ≠ 1 by decide, ite_false, one_mul]
    apply Subtype.ext; exact Matrix.mul_neg A.val B.val
  · simp only [signSL2, ite_true, show (-1 : ℤˣ) ≠ 1 by decide, ite_false, mul_one]
    apply Subtype.ext; exact Matrix.neg_mul A.val B.val
  · simp only [signSL2, show (-1 : ℤˣ) ≠ 1 by decide, ite_false,
      show (-1 : ℤˣ) * (-1 : ℤˣ) = 1 by decide, ite_true]
    apply Subtype.ext
    change (-A.val) * (-B.val) = A.val * B.val
    rw [Matrix.neg_mul, Matrix.mul_neg, neg_neg]

theorem adMat_signSL2 (ε : ℤˣ) (A : SpecialLinearGroup (Fin 2) R) :
    adMat (signSL2 ε A) = adMat A := by
  rcases Int.units_eq_one_or ε with rfl | rfl
  · simp [signSL2]
  · simp [signSL2]

/-- The `SL₂(R)` trace evaluation homomorphism `R[x, y, z] →ₐ[R] R` sending
`(X 0, X 1, X 2) ↦ (tr A, tr B, tr (A * B))`. -/
def sl2PantsEval (A B : SpecialLinearGroup (Fin 2) R) : MvPolynomial (Fin 3) R →ₐ[R] R :=
  MvPolynomial.aeval ![tr A, tr B, tr (A * B)]

/-- The squared-trace evaluation homomorphism `R[u, v, w] →ₐ[R] R` sending
`(X 0, X 1, X 2) ↦ (sqTr A, sqTr B, sqTr (A * B))`. -/
def sl2SqPantsEval (A B : SpecialLinearGroup (Fin 2) R) : MvPolynomial (Fin 3) R →ₐ[R] R :=
  MvPolynomial.aeval ![sqTr A, sqTr B, sqTr (A * B)]

/-- The `PGL₂` pants character evaluation `pantsInvariants R →ₐ[R] R` at `(A, B) ∈ SL₂(R)²`. -/
def pgl2PantsEval (A B : SpecialLinearGroup (Fin 2) R) : pantsInvariants R →ₐ[R] R :=
  (sl2PantsEval A B).comp (pantsInvariants R).val

@[simp]
theorem sl2PantsEval_X_zero (A B : SpecialLinearGroup (Fin 2) R) :
    sl2PantsEval A B (MvPolynomial.X 0) = tr A := by
  simp [sl2PantsEval]

@[simp]
theorem sl2PantsEval_X_one (A B : SpecialLinearGroup (Fin 2) R) :
    sl2PantsEval A B (MvPolynomial.X 1) = tr B := by
  simp [sl2PantsEval]

@[simp]
theorem sl2PantsEval_X_two (A B : SpecialLinearGroup (Fin 2) R) :
    sl2PantsEval A B (MvPolynomial.X 2) = tr (A * B) := by
  simp [sl2PantsEval]

/-- **Sign-flip equivariance** (`PantsCharacterAlgebra` × `SurfaceTraceIdentities`):
evaluating `R[x, y, z]` at `(ε₁ A, ε₂ B)` factors through `PantsCharacterAlgebra.signAction`. -/
theorem sl2PantsEval_signFlip (g : ℤˣ × ℤˣ) (A B : SpecialLinearGroup (Fin 2) R) :
    sl2PantsEval (signSL2 g.1 A) (signSL2 g.2 B) =
      (sl2PantsEval A B).comp (signAction g) := by
  apply MvPolynomial.algHom_ext
  intro i
  fin_cases i
  · simp [sl2PantsEval, signAction_X, signVec, tr_signSL2]
  · simp [sl2PantsEval, signAction_X, signVec, tr_signSL2]
  · simp [sl2PantsEval, signAction_X, signVec, signSL2_mul, tr_signSL2]

/-- **`PGL₂` peripheral sign-flip invariance**: `pgl2PantsEval` is invariant under arbitrary
peripheral sign flips `(A, B) ↦ (ε₁ A, ε₂ B)`. -/
theorem pgl2PantsEval_signFlip (g : ℤˣ × ℤˣ) (A B : SpecialLinearGroup (Fin 2) R) :
    pgl2PantsEval (signSL2 g.1 A) (signSL2 g.2 B) = pgl2PantsEval A B := by
  ext α
  change sl2PantsEval (signSL2 g.1 A) (signSL2 g.2 B) α.val = sl2PantsEval A B α.val
  rw [sl2PantsEval_signFlip, AlgHom.comp_apply, α.prop g]

/-- **`GL₂`-conjugation invariance** of `pgl2PantsEval`. -/
theorem pgl2PantsEval_conjSL (P : GeneralLinearGroup (Fin 2) R)
    (A B : SpecialLinearGroup (Fin 2) R) :
    pgl2PantsEval (conjSL P A) (conjSL P B) = pgl2PantsEval A B := by
  have heq : sl2PantsEval (conjSL P A) (conjSL P B) = sl2PantsEval A B := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i <;> simp [sl2PantsEval, tr_conjSL, tr_mul_conjSL]
  ext α
  exact AlgHom.congr_fun heq α.val

/-- Compatibility of `pgl2PantsEval` with the squared-trace embedding `sqHomToInvariants`. -/
theorem pgl2PantsEval_comp_sqHom (A B : SpecialLinearGroup (Fin 2) R) :
    (pgl2PantsEval A B).comp (sqHomToInvariants (R := R)) = sl2SqPantsEval A B := by
  apply MvPolynomial.algHom_ext
  intro i
  fin_cases i <;> simp [pgl2PantsEval, sqHomToInvariants, sl2PantsEval, sl2SqPantsEval, sqTr]

/-- Evaluating the odd generator `b = x y z` of `pantsInvariants R` yields `tripleTr A B`. -/
@[simp]
theorem pgl2PantsEval_b (A B : SpecialLinearGroup (Fin 2) R) :
    pgl2PantsEval A B (b (R := R)) = tripleTr A B := by
  change sl2PantsEval A B (MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 2) =
    tr A * tr B * tr (A * B)
  simp [sl2PantsEval]

/-- Evaluating `b ^ 2` recovers `SurfaceTraceIdentities.pants_triple_sq`. -/
theorem pgl2PantsEval_b_sq (A B : SpecialLinearGroup (Fin 2) R) :
    pgl2PantsEval A B ((b (R := R)) ^ 2) = sqTr A * sqTr B * sqTr (A * B) := by
  rw [map_pow, pgl2PantsEval_b, pants_triple_sq]

/-- The reducible-locus element `(u + v + w - 4) • 1 + b` in `pantsInvariants R`. -/
def pantsReducibleElem (R : Type*) [CommRing R] : pantsInvariants R :=
  ((MvPolynomial.X 0 + MvPolynomial.X 1 + MvPolynomial.X 2 - 4 : MvPolynomial (Fin 3) R)) •
      (1 : pantsInvariants R) +
    (1 : MvPolynomial (Fin 3) R) • b

/-- **Galois norm ↔ pair-of-pants reducible factorization**
(`PantsCharacterAlgebra` × `SurfaceTraceIdentities`):
evaluating the `R[u, v, w]`-norm of `(u + v + w - 4) • 1 + b` at `(sqTr A, sqTr B, sqTr (A * B))`
produces `(tr [A, B] - 2) * (x + y + w + z - 4)`. -/
theorem sl2SqPantsEval_norm_reducibleElem (h2 : IsRegular (2 : R))
    (A B : SpecialLinearGroup (Fin 2) R) :
    sl2SqPantsEval A B
        (Algebra.norm (MvPolynomial (Fin 3) R) (pantsReducibleElem R)) =
      (tr (A * B * A⁻¹ * B⁻¹) - 2) *
        (sqTr A + sqTr B + sqTr (A * B) + tripleTr A B - 4) := by
  have hnm := (trace_norm_formulas h2
    (MvPolynomial.X 0 + MvPolynomial.X 1 + MvPolynomial.X 2 - 4 : MvPolynomial (Fin 3) R) 1).2.1
  change Algebra.norm (MvPolynomial (Fin 3) R) (pantsReducibleElem R) = _ at hnm
  rw [hnm, ← pants_reducible_factorization A B]
  simp [sl2SqPantsEval]

/-- Evaluating the product `α * σ(α)` for `α = pantsReducibleElem R` under `pgl2PantsEval A B`
recovers the pair-of-pants reducible factorization directly. -/
theorem pgl2PantsEval_reducibleElem_mul_deck (h2 : IsRegular (2 : R))
    (A B : SpecialLinearGroup (Fin 2) R) :
    pgl2PantsEval A B (pantsReducibleElem R * deckInvolution (pantsReducibleElem R)) =
      (tr (A * B * A⁻¹ * B⁻¹) - 2) *
        (sqTr A + sqTr B + sqTr (A * B) + tripleTr A B - 4) := by
  rw [mul_deckInvolution_eq_norm h2]
  have hcomp := AlgHom.congr_fun (pgl2PantsEval_comp_sqHom A B)
    (Algebra.norm (MvPolynomial (Fin 3) R) (pantsReducibleElem R))
  change pgl2PantsEval A B
      (algebraMap (MvPolynomial (Fin 3) R) (pantsInvariants R)
        (Algebra.norm (MvPolynomial (Fin 3) R) (pantsReducibleElem R))) = _ at hcomp
  rw [hcomp, sl2SqPantsEval_norm_reducibleElem h2]

/-- Evaluating the `PantsCharacterAlgebra` discriminant `4 u v w` at `(A, B)` gives
`4 * sqTr A * sqTr B * sqTr (A * B)`. -/
theorem sl2SqPantsEval_discr (h2 : IsRegular (2 : R))
    (A B : SpecialLinearGroup (Fin 2) R) :
    sl2SqPantsEval A B (Algebra.discr (MvPolynomial (Fin 3) R) (pantsInvariantsBasis h2)) =
      4 * (sqTr A * sqTr B * sqTr (A * B)) := by
  rw [traceForm_discriminant_eq h2]
  simp [sl2SqPantsEval]

/-- When `2`, `tr A`, `tr B`, and `tr (A * B)` are units in `R`, the evaluated pants discriminant
is a unit (certifying finite étale rank-2 splitting at `(A, B)`). -/
theorem isUnit_sl2SqPantsEval_discr (h2 : IsUnit (2 : R))
    {A B : SpecialLinearGroup (Fin 2) R}
    (hA : IsUnit (tr A)) (hB : IsUnit (tr B)) (hAB : IsUnit (tr (A * B))) :
    IsUnit (sl2SqPantsEval A B
      (Algebra.discr (MvPolynomial (Fin 3) R) (pantsInvariantsBasis h2.isRegular))) := by
  apply isUnit_map_discriminant h2.isRegular (sl2SqPantsEval A B).toRingHom
  · simpa [map_ofNat] using h2
  · simpa [sl2SqPantsEval, sqTr, sq] using hA.mul hA
  · simpa [sl2SqPantsEval, sqTr, sq] using hB.mul hB
  · simpa [sl2SqPantsEval, sqTr, sq] using hAB.mul hAB

/-- **Simultaneous `PGL₂`-stabilizer triviality, diagonal normal form, and unit pants discriminant**
(`IrreduciblePairNormalForm` × `PantsCharacterAlgebra`):
for `M₁ = diag(λ, λ⁻¹)` and `M₂ ∈ SL₂(R)` with `2`, `λ - λ⁻¹`, `M₂ 0 1`, `tr M₁`, `tr M₂`, and
`tr (M₁ * M₂)` all units, the pair has a unique diagonal normalizer, trivial `PGL₂`-stabilizer,
and unit evaluated pants discriminant. -/
theorem pgl2_stabilizer_normalForm_and_unit_discr (h2 : IsUnit (2 : R))
    {lam : Rˣ} (hδ : IsUnit ((lam : R) - ((lam⁻¹ : Rˣ) : R)))
    {M₂ : SpecialLinearGroup (Fin 2) R}
    (hb : IsUnit ((M₂ : Matrix (Fin 2) (Fin 2) R) 0 1))
    (htr₁ : IsUnit (tr (diagSL lam))) (htr₂ : IsUnit (tr M₂))
    (htr₁₂ : IsUnit (tr (diagSL lam * M₂))) :
    (∃! u : Rˣ, conjSL (diagGL u 1) (diagSL lam) = diagSL lam ∧
      (conjSL (diagGL u 1) M₂ : Matrix (Fin 2) (Fin 2) R) 0 1 = 1) ∧
    (∀ (P : GeneralLinearGroup (Fin 2) R) (ε₁ ε₂ : R),
      conjMat P (diagSL lam : Matrix (Fin 2) (Fin 2) R) =
        ε₁ • (diagSL lam : Matrix (Fin 2) (Fin 2) R) →
      conjMat P M₂.val = ε₂ • M₂.val →
      ε₁ = 1 ∧ ε₂ = 1 ∧ ∃! α : Rˣ, P = scalarGL α) ∧
    IsUnit (sl2SqPantsEval (diagSL lam) M₂
      (Algebra.discr (MvPolynomial (Fin 3) R) (pantsInvariantsBasis h2.isRegular))) :=
  ⟨existsUnique_diag_normalForm lam M₂ hb,
   fun _ _ _ h1 h2' => pgl2_stabilizer_trivial_of_isUnit_trace hδ (Or.inl hb) htr₁ htr₂ h1 h2',
   isUnit_sl2SqPantsEval_discr h2 htr₁ htr₂ htr₁₂⟩

end PantsEvaluationBridge

/-! ### 2.3 `TraceRing` × `AdjointSL2` × `PantsCharacterAlgebra` integrality & lying-over -/

section TraceRingAdjointBridge

variable {ι K B : Type*} [CommRing K] [CommRing B] [Algebra K B]

/-- The trace family `i ↦ tr (ρ i)` attached to a family `ρ : ι → SL₂(B)`. -/
def sl2TraceFamily (ρ : ι → SpecialLinearGroup (Fin 2) B) : ι → B :=
  fun i => (ρ i).val.trace

/-- The `K`-subalgebra of `B` generated by the adjoint traces `tr (adMat (ρ i))`. -/
def adjointTraceAlgebra (K : Type*) [CommRing K] {B : Type*} [CommRing B] [Algebra K B]
    {ι : Type*} (ρ : ι → SpecialLinearGroup (Fin 2) B) : Subalgebra K B :=
  Algebra.adjoin K (Set.range fun i => (adMat (ρ i)).trace)

/-- **Exact equality of squared-trace and adjoint-trace subalgebras**
(`TraceRing` × `AdjointSL2`):
since `tr (Ad g) = (tr g)² - 1`, `K[(tr (ρ i))²] = K[tr (Ad (ρ i))]` as subalgebras of `B`. -/
theorem squareTraceAlgebra_eq_adjointTraceAlgebra (ρ : ι → SpecialLinearGroup (Fin 2) B) :
    squareTraceAlgebra (K := K) (sl2TraceFamily ρ) = adjointTraceAlgebra K ρ := by
  apply le_antisymm
  · rw [squareTraceAlgebra, Algebra.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    have had : (adMat (ρ i)).trace ∈ adjointTraceAlgebra K ρ :=
      Algebra.subset_adjoin ⟨i, rfl⟩
    have h1 : (1 : B) ∈ adjointTraceAlgebra K ρ := one_mem _
    have heq : (sl2TraceFamily ρ i) ^ 2 = (adMat (ρ i)).trace + 1 := by
      simp only [sl2TraceFamily, trace_adMat, sub_add_cancel]
    dsimp only
    rw [heq]
    exact add_mem had h1
  · rw [adjointTraceAlgebra, Algebra.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    have hsq : (sl2TraceFamily ρ i) ^ 2 ∈ squareTraceAlgebra (K := K) (sl2TraceFamily ρ) :=
      Algebra.subset_adjoin ⟨i, rfl⟩
    have h1 : (1 : B) ∈ squareTraceAlgebra (K := K) (sl2TraceFamily ρ) := one_mem _
    dsimp only
    rw [trace_adMat]
    exact sub_mem hsq h1

/-- The `SL₂` trace ring is integral over the squared-trace (equivalently adjoint-trace)
subalgebra. -/
theorem sl2_traceRing_isIntegral (ρ : ι → SpecialLinearGroup (Fin 2) B) :
    Algebra.IsIntegral (squareTraceAlgebra (K := K) (sl2TraceFamily ρ))
      (traceRing (K := K) (sl2TraceFamily ρ)) :=
  traceRing_isIntegral (K := K) (sl2TraceFamily ρ)

/-- Every prime ideal of the adjoint-trace subalgebra `K[tr(Ad (ρ i))]` lifts along the
squared-trace inclusion to a prime ideal of the `SL₂` trace ring `K[tr(ρ i)]`. -/
theorem exists_prime_liesOver_adjointTraceAlgebra (ρ : ι → SpecialLinearGroup (Fin 2) B)
    (p : Ideal (adjointTraceAlgebra K ρ)) [p.IsPrime] :
    ∃ Q : Ideal (traceRing (K := K) (sl2TraceFamily ρ)), Q.IsPrime ∧
      Q.under (squareTraceAlgebra (K := K) (sl2TraceFamily ρ)) =
        p.comap
          (Subalgebra.equivOfEq _ _ (squareTraceAlgebra_eq_adjointTraceAlgebra ρ)).toRingHom := by
  let e : squareTraceAlgebra (K := K) (sl2TraceFamily ρ) ≃ₐ[K] adjointTraceAlgebra K ρ :=
    Subalgebra.equivOfEq _ _ (squareTraceAlgebra_eq_adjointTraceAlgebra ρ)
  have : (p.comap e.toRingHom).IsPrime := Ideal.IsPrime.comap e.toRingHom
  exact exists_prime_liesOver (K := K) (sl2TraceFamily ρ) (p.comap e.toRingHom)

/-- Injectivity of the squared-trace embedding
`sqHomToInvariants : R[u, v, w] →ₐ[R] pantsInvariants R`. -/
theorem sqHomToInvariants_injective {R : Type*} [CommRing R] :
    Function.Injective (sqHomToInvariants (R := R)) := by
  intro p q h
  have hval : sqHom p = sqHom q := congrArg Subtype.val h
  have hp : evenPart (sqHom p) = p := by
    simpa [val_fromProd] using evenPart_fromProd (R := R) p 0
  have hq : evenPart (sqHom q) = q := by
    simpa [val_fromProd] using evenPart_fromProd (R := R) q 0
  rw [← hp, ← hq, hval]

/-- The `PGL₂` pants character algebra `pantsInvariants R` is integral over `R[u, v, w]` whenever
`2` is regular in `R`. -/
theorem pantsInvariants_isIntegral {R : Type*} [CommRing R] (h2 : IsRegular (2 : R)) :
    Algebra.IsIntegral (MvPolynomial (Fin 3) R) (pantsInvariants R) := by
  constructor
  intro a
  have ha : a = evenPart a.val • (1 : pantsInvariants R) + oddPart a.val • b :=
    (fromProd_evenPart_oddPart h2 a).symm
  rw [ha]
  have hb : IsIntegral (MvPolynomial (Fin 3) R) (b (R := R)) :=
    IsIntegral.of_pow (by decide : 0 < 2) (by rw [b_sq]; exact isIntegral_algebraMap)
  have h1 : IsIntegral (MvPolynomial (Fin 3) R)
      (evenPart a.val • (1 : pantsInvariants R)) := by
    rw [Algebra.smul_def, mul_one]
    exact isIntegral_algebraMap
  have h2' : IsIntegral (MvPolynomial (Fin 3) R) (oddPart a.val • (b (R := R))) := by
    rw [Algebra.smul_def]
    exact isIntegral_algebraMap.mul hb
  exact h1.add h2'

/-- Prime lying-over for the `PGL₂` pants character algebra over `R[u, v, w]`: every prime ideal
of `R[u, v, w]` lifts to a prime ideal of `pantsInvariants R` whenever `2` is regular in `R`. -/
theorem pantsInvariants_exists_prime_liesOver {R : Type*} [CommRing R] (h2 : IsRegular (2 : R))
    (p : Ideal (MvPolynomial (Fin 3) R)) [p.IsPrime] :
    ∃ Q : Ideal (pantsInvariants R), Q.IsPrime ∧ Q.under (MvPolynomial (Fin 3) R) = p := by
  have hint : Algebra.IsIntegral (MvPolynomial (Fin 3) R) (pantsInvariants R) :=
    pantsInvariants_isIntegral h2
  have hfaith : FaithfulSMul (MvPolynomial (Fin 3) R) (pantsInvariants R) :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr sqHomToInvariants_injective
  exact letI := hint; letI := hfaith;
    _root_.exists_prime_liesOver (R := MvPolynomial (Fin 3) R) (S := pantsInvariants R) p

end TraceRingAdjointBridge

/-! ### 2.4 Bundled `IrreducibleSurfaceCharacterPackage` -/

/-- Bundled package uniting `IrreduciblePairNormalForm`, `SurfaceTraceIdentities`,
`PantsCharacterAlgebra`, `TraceRing`, and `AdjointSL2` for an irreducible normalized pair
`(diag(λ, λ⁻¹), M₂)` over a commutative ring `R` with `2` invertible. -/
structure IrreducibleSurfaceCharacterPackage (R : Type*) [CommRing R] where
  /-- Invertibility of `2` in `R`. -/
  two_isUnit : IsUnit (2 : R)
  /-- Eigenvalue unit `λ : Rˣ` of `M₁ = diag(λ, λ⁻¹)`. -/
  lam : Rˣ
  /-- Regular-semisimple condition `λ - λ⁻¹ ∈ Rˣ`. -/
  delta_isUnit : IsUnit ((lam : R) - ((lam⁻¹ : Rˣ) : R))
  /-- Second generator `M₂ ∈ SL₂(R)`. -/
  M₂ : SpecialLinearGroup (Fin 2) R
  /-- Invertibility of the upper-right entry `M₂ 0 1`. -/
  offDiag_isUnit : IsUnit ((M₂ : Matrix (Fin 2) (Fin 2) R) 0 1)
  /-- Invertibility of the three cuff traces `tr M₁`, `tr M₂`, `tr (M₁ * M₂)`. -/
  tr₁_isUnit : IsUnit (tr (diagSL lam))
  /-- Invertibility of `tr M₂`. -/
  tr₂_isUnit : IsUnit (tr M₂)
  /-- Invertibility of `tr (M₁ * M₂)`. -/
  tr₁₂_isUnit : IsUnit (tr (diagSL lam * M₂))
  /-- Unique diagonal normalizer `diag(u, 1)` sending `M₂ 0 1 ↦ 1`. -/
  unique_normalForm : ∃! u : Rˣ,
    conjSL (diagGL u 1) (diagSL lam) = diagSL lam ∧
    (conjSL (diagGL u 1) M₂ : Matrix (Fin 2) (Fin 2) R) 0 1 = 1
  /-- Trivial `PGL₂`-stabilizer of `(diagSL lam, M₂)`. -/
  pgl2_stabilizer : ∀ (P : GeneralLinearGroup (Fin 2) R) (ε₁ ε₂ : R),
    conjMat P (diagSL lam : Matrix (Fin 2) (Fin 2) R) =
      ε₁ • (diagSL lam : Matrix (Fin 2) (Fin 2) R) →
    conjMat P M₂.val = ε₂ • M₂.val →
    ε₁ = 1 ∧ ε₂ = 1 ∧ ∃! α : Rˣ, P = scalarGL α
  /-- Evaluated `PantsCharacterAlgebra` discriminant `4 x y w` is a unit. -/
  discr_isUnit : IsUnit (sl2SqPantsEval (diagSL lam) M₂
    (Algebra.discr (MvPolynomial (Fin 3) R) (pantsInvariantsBasis two_isUnit.isRegular)))
  /-- Galois norm of `pantsReducibleElem R` evaluates to the pair-of-pants reducible factor. -/
  norm_eq_reducible_factor :
    pgl2PantsEval (diagSL lam) M₂
        (pantsReducibleElem R * deckInvolution (pantsReducibleElem R)) =
      (tr (diagSL lam * M₂ * (diagSL lam)⁻¹ * M₂⁻¹) - 2) *
        (sqTr (diagSL lam) + sqTr M₂ + sqTr (diagSL lam * M₂) + tripleTr (diagSL lam) M₂ - 4)
  /-- `PGL₂` character evaluation is invariant under peripheral sign flips. -/
  signFlip_invariant : ∀ g : ℤˣ × ℤˣ,
    pgl2PantsEval (signSL2 g.1 (diagSL lam)) (signSL2 g.2 M₂) =
      pgl2PantsEval (diagSL lam) M₂
  /-- The pants invariant algebra is integral over `R[u, v, w]`. -/
  pants_isIntegral : Algebra.IsIntegral (MvPolynomial (Fin 3) R) (pantsInvariants R)

/-- Canonical constructor of `IrreducibleSurfaceCharacterPackage`. -/
def IrreducibleSurfaceCharacterPackage.mkCanonical {R : Type*} [CommRing R]
    (h2 : IsUnit (2 : R)) (lam : Rˣ) (hδ : IsUnit ((lam : R) - ((lam⁻¹ : Rˣ) : R)))
    (M₂ : SpecialLinearGroup (Fin 2) R)
    (hb : IsUnit ((M₂ : Matrix (Fin 2) (Fin 2) R) 0 1))
    (htr₁ : IsUnit (tr (diagSL lam))) (htr₂ : IsUnit (tr M₂))
    (htr₁₂ : IsUnit (tr (diagSL lam * M₂))) :
    IrreducibleSurfaceCharacterPackage R :=
  let h := pgl2_stabilizer_normalForm_and_unit_discr h2 hδ hb htr₁ htr₂ htr₁₂
  { two_isUnit := h2
    lam := lam
    delta_isUnit := hδ
    M₂ := M₂
    offDiag_isUnit := hb
    tr₁_isUnit := htr₁
    tr₂_isUnit := htr₂
    tr₁₂_isUnit := htr₁₂
    unique_normalForm := h.1
    pgl2_stabilizer := h.2.1
    discr_isUnit := h.2.2
    norm_eq_reducible_factor :=
      pgl2PantsEval_reducibleElem_mul_deck h2.isRegular (diagSL lam) M₂
    signFlip_invariant := fun g => pgl2PantsEval_signFlip g (diagSL lam) M₂
    pants_isIntegral := pantsInvariants_isIntegral h2.isRegular }

end IrreducibleSurfaceCharacter

/-!
## Section 3: `SL2ShearMatchTorsionPackage`

Lifting `MatchTorsion.matchT k` into `SL₂(ℤ)`, expressing all three polygon match matrices
`T(0), T(1), T(2)` and both `NineWordGram` generators inside the `ShearModule` `SL₂(ℤ)` action,
proving trivial adjoint images and `-1` action of all four polygon monodromies, and establishing
the exact commutator-trace law `tr [T_{p₁,q₁}, T_{p₂,q₂}] = 2 + (p₁ q₂ - q₁ p₂)⁴` connecting
the `ShearModule` slope-determinant unit condition to `SurfaceTraceIdentities`.
-/

section SL2ShearMatchTorsion

open ExoticS4.ShearModule
open ExoticS4.MatchTorsion
open ExoticS4.AdjointSL2
open ExoticS4.SurfaceTraceIdentities
open ExoticS4.NineWordGram

/-! ### 3.1 Lifting `MatchTorsion.matchT` into `SL₂(ℤ)` and word identifications -/

section MatchLift

/-- The match matrix `T(k) = !![k, 1; -1, 0]` lifted to `SL₂(ℤ)`. -/
def matchSL (k : ℤ) : SpecialLinearGroup (Fin 2) ℤ :=
  ⟨matchT k, by simp [matchT, Matrix.det_fin_two]⟩

@[simp]
theorem coe_matchSL (k : ℤ) : (matchSL k).val = matchT k := rfl

/-- The trace of `matchSL k` is `k`. -/
@[simp]
theorem tr_matchSL (k : ℤ) : tr (matchSL k) = k := by
  simp [tr, matchSL, matchT, Matrix.trace_fin_two]

/-- The adjoint trace of `matchSL k` is `k² - 1`. -/
theorem trace_adMat_matchSL (k : ℤ) : (adMat (matchSL k)).trace = k ^ 2 - 1 := by
  rw [trace_adMat]
  change tr (matchSL k) ^ 2 - 1 = k ^ 2 - 1
  rw [tr_matchSL]

/-- Standard upper unipotent `SL₂(ℤ)` shear `U = slopeShearMatrix 1 0 = !![1, 1; 0, 1]`. -/
def stdUInt : SpecialLinearGroup (Fin 2) ℤ := slopeShearMatrix 1 0

/-- Standard lower unipotent `SL₂(ℤ)` shear `V = slopeShearMatrix 0 1 = !![1, 0; -1, 1]`. -/
def stdVInt : SpecialLinearGroup (Fin 2) ℤ := slopeShearMatrix 0 1

/-- `stdUInt` coincides with `NineWordGram.wordA` (and `beltUnipotent`). -/
theorem stdUInt_eq_wordA : stdUInt = wordA := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [stdUInt, slopeShearMatrix, wordA]

/-- `NineWordGram.wordB` equals `stdUInt * stdVInt⁻¹`. -/
theorem wordB_eq_stdUInt_mul_stdVInt_inv : wordB = stdUInt * stdVInt⁻¹ := by
  apply Subtype.ext
  change wordB.val = stdUInt.val * stdVInt.val.adjugate
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [stdUInt, stdVInt, slopeShearMatrix, wordB, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.adjugate_fin_two]

/-- `matchSL 0` is the `SL₂(ℤ)` Weyl element `U * V * U`. -/
theorem matchSL_zero_eq_weyl : matchSL 0 = stdUInt * stdVInt * stdUInt := by
  apply Subtype.ext
  change (matchSL 0).val = stdUInt.val * stdVInt.val * stdUInt.val
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [matchSL, matchT, stdUInt, stdVInt, slopeShearMatrix, Matrix.mul_apply, Fin.sum_univ_two]

/-- `matchSL 1` is the order-6 Coxeter element `V * U`. -/
theorem matchSL_one_eq_mul : matchSL 1 = stdVInt * stdUInt := by
  apply Subtype.ext
  change (matchSL 1).val = stdVInt.val * stdUInt.val
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [matchSL, matchT, stdUInt, stdVInt, slopeShearMatrix, Matrix.mul_apply, Fin.sum_univ_two]

/-- `matchSL 2` coincides identically with the `(1, 1)` slope shear `slopeShearMatrix 1 1`. -/
theorem matchSL_two_eq_slopeShear : matchSL 2 = slopeShearMatrix 1 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [matchSL, matchT, slopeShearMatrix]

/-- `matchSL 2` is conjugate to `stdUInt` via `stdVInt`: `matchSL 2 = V * U * V⁻¹`. -/
theorem matchSL_two_eq_conj : matchSL 2 = stdVInt * stdUInt * stdVInt⁻¹ := by
  apply Subtype.ext
  change (matchSL 2).val = stdVInt.val * stdUInt.val * stdVInt.val.adjugate
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [matchSL, matchT, stdUInt, stdVInt, slopeShearMatrix, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.adjugate_fin_two]

/-- `matchSL 2` is unipotent: `(matchT 2 - 1) ^ 2 = 0`. -/
theorem matchT_two_sub_one_sq : (matchT 2 - 1) ^ 2 = 0 := by
  rw [pow_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [matchT, Matrix.mul_apply, Fin.sum_univ_two]

/-- Polygon 0 monodromy in `SL₂(ℤ)`: `T(1) T(2) T(1) T(2)`. -/
def poly0Monodromy : SpecialLinearGroup (Fin 2) ℤ :=
  matchSL 1 * (matchSL 2 * (matchSL 1 * matchSL 2))

/-- Polygon 1 monodromy in `SL₂(ℤ)`: `T(2) T(1) T(2) T(1)`. -/
def poly1Monodromy : SpecialLinearGroup (Fin 2) ℤ :=
  matchSL 2 * (matchSL 1 * (matchSL 2 * matchSL 1))

/-- Polygon 2 monodromy in `SL₂(ℤ)`: `T(1)³`. -/
def poly2Monodromy : SpecialLinearGroup (Fin 2) ℤ :=
  matchSL 1 * (matchSL 1 * matchSL 1)

/-- Polygon 3 monodromy in `SL₂(ℤ)`: `T(0)²`. -/
def poly3Monodromy : SpecialLinearGroup (Fin 2) ℤ :=
  matchSL 0 * matchSL 0

/-- All four polygon monodromies equal `-1` in `SL₂(ℤ)`. -/
theorem polyMonodromies_eq_neg_one :
    poly0Monodromy = -1 ∧ poly1Monodromy = -1 ∧ poly2Monodromy = -1 ∧ poly3Monodromy = -1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply Subtype.ext
    change matchT 1 * (matchT 2 * (matchT 1 * matchT 2)) = -(1 : Matrix (Fin 2) (Fin 2) ℤ)
    rw [matchT_poly0.2.2.2]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  · apply Subtype.ext
    change matchT 2 * (matchT 1 * (matchT 2 * matchT 1)) = -(1 : Matrix (Fin 2) (Fin 2) ℤ)
    rw [matchT_poly1.2.2.2]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  · apply Subtype.ext
    change matchT 1 * (matchT 1 * matchT 1) = -(1 : Matrix (Fin 2) (Fin 2) ℤ)
    rw [matchT_poly2.2.2]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  · apply Subtype.ext
    change matchT 0 * matchT 0 = -(1 : Matrix (Fin 2) (Fin 2) ℤ)
    rw [matchT_poly3.2]
    ext i j; fin_cases i <;> fin_cases j <;> simp

/-- **Adjoint triviality of all four `MatchTorsion` polygon monodromies**
(`MatchTorsion` × `AdjointSL2`):
while each polygon circuit reverses sign (`-1`) on the rank-2 offset module, its adjoint image in
`M₃(ℤ)` is the identity `1`. -/
theorem adMat_polyMonodromies_eq_one :
    adMat poly0Monodromy = 1 ∧ adMat poly1Monodromy = 1 ∧
      adMat poly2Monodromy = 1 ∧ adMat poly3Monodromy = 1 := by
  obtain ⟨h0, h1, h2, h3⟩ := polyMonodromies_eq_neg_one
  rw [h0, h1, h2, h3, adMat_neg, map_one]
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- All four polygon monodromies act by `-1` on any offset column `(u, w)` (recovering the
closing sign-reversal of `MatchTorsion.offsets_poly0..3`). -/
theorem polyMonodromies_mulVec (u w : ℤ) :
    poly0Monodromy.val *ᵥ ![u, w] = ![-u, -w] ∧
      poly1Monodromy.val *ᵥ ![u, w] = ![-u, -w] ∧
      poly2Monodromy.val *ᵥ ![u, w] = ![-u, -w] ∧
      poly3Monodromy.val *ᵥ ![u, w] = ![-u, -w] := by
  obtain ⟨h0, h1, h2, h3⟩ := polyMonodromies_eq_neg_one
  have hneg : (-1 : SpecialLinearGroup (Fin 2) ℤ).val *ᵥ ![u, w] = ![-u, -w] := by
    ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  rw [h0, h1, h2, h3]
  exact ⟨hneg, hneg, hneg, hneg⟩

end MatchLift

/-! ### 3.2 Canonical `stdShearPair` and `MatchTorsion`/`NineWordGram` action on any `ShearPair` -/

section ShearPairMatchAction

variable {R : Type*} [CommRing R]

/-- The canonical `ShearPair` on `Fin 2 → N` induced by `stdMatrixAction`. -/
def stdShearPair (R : Type*) [CommRing R] (N : Type*) [AddCommGroup N] [Module R N] :
    ShearPair R (Fin 2 → N) where
  U := stdMatrixAction !![(1 : R), 1; 0, 1]
  V := stdMatrixAction !![(1 : R), 0; -1, 1]
  U_sub_one_sq := by
    rw [← map_one (stdMatrixAction (R := R) (N := N)), ← map_sub, ← map_pow]
    have h : (!![(1 : R), 1; 0, 1] - 1) ^ 2 = 0 := by
      rw [pow_two]; ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two]
    rw [h, map_zero]
  V_sub_one_sq := by
    rw [← map_one (stdMatrixAction (R := R) (N := N)), ← map_sub, ← map_pow]
    have h : (!![(1 : R), 0; -1, 1] - 1) ^ 2 = 0 := by
      rw [pow_two]; ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two]
    rw [h, map_zero]
  braid := by
    simp only [← map_mul]
    congr 1
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  weyl_sq := by
    simp only [← map_mul, ← map_pow, ← map_one (stdMatrixAction (R := R) (N := N)), ← map_neg]
    congr 1
    rw [pow_two]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

variable {M : Type*} [AddCommGroup M] [Module R M]

/-- On any `ShearPair R M`, `stdUInt` (and `NineWordGram.wordA`) acts as `S.U`. -/
theorem sl2Action_stdUInt (S : ShearPair R M) (h2 : IsUnit (2 : R)) :
    (S.sl2Action h2 stdUInt).toLinearMap = S.U := by
  rw [← S.slopeShear_one_zero, S.slopeShear_eq_sl2Action h2 1 0]
  rfl

/-- On any `ShearPair R M`, `stdVInt` acts as `S.V`. -/
theorem sl2Action_stdVInt (S : ShearPair R M) (h2 : IsUnit (2 : R)) :
    (S.sl2Action h2 stdVInt).toLinearMap = S.V := by
  rw [← S.slopeShear_zero_one, S.slopeShear_eq_sl2Action h2 0 1]
  rfl

/-- On any `ShearPair R M`, `NineWordGram.wordA` acts as `S.U`. -/
theorem sl2Action_wordA (S : ShearPair R M) (h2 : IsUnit (2 : R)) :
    (S.sl2Action h2 wordA).toLinearMap = S.U := by
  rw [← stdUInt_eq_wordA, sl2Action_stdUInt]

/-- On any `ShearPair R M`, `NineWordGram.wordB` acts as `S.U * (2 - S.V)`. -/
theorem sl2Action_wordB (S : ShearPair R M) (h2 : IsUnit (2 : R)) :
    (S.sl2Action h2 wordB).toLinearMap = S.U * (2 - S.V) := by
  rw [wordB_eq_stdUInt_mul_stdVInt_inv, map_mul, LinearEquiv.coe_toLinearMap_mul,
    sl2Action_stdUInt]
  congr 1
  have hinv : (S.sl2Action h2 stdVInt⁻¹).toLinearMap * S.V = 1 := by
    rw [← sl2Action_stdVInt S h2, ← LinearEquiv.coe_toLinearMap_mul, ← map_mul, inv_mul_cancel,
      map_one]
    rfl
  calc
    (S.sl2Action h2 stdVInt⁻¹).toLinearMap
        = (S.sl2Action h2 stdVInt⁻¹).toLinearMap * (S.V * (2 - S.V)) := by
            rw [unipotent_mul_two_sub S.V_sub_one_sq, mul_one]
    _ = ((S.sl2Action h2 stdVInt⁻¹).toLinearMap * S.V) * (2 - S.V) := by rw [mul_assoc]
    _ = 2 - S.V := by rw [hinv, one_mul]

/-- On any `ShearPair R M`, `matchSL 0` acts as the Weyl element `S.U * S.V * S.U`. -/
theorem sl2Action_matchSL_zero (S : ShearPair R M) (h2 : IsUnit (2 : R)) :
    (S.sl2Action h2 (matchSL 0)).toLinearMap = S.U * S.V * S.U := by
  rw [matchSL_zero_eq_weyl, map_mul, map_mul, LinearEquiv.coe_toLinearMap_mul,
    LinearEquiv.coe_toLinearMap_mul, sl2Action_stdUInt, sl2Action_stdVInt]

/-- On any `ShearPair R M`, `matchSL 1` acts as `S.V * S.U`. -/
theorem sl2Action_matchSL_one (S : ShearPair R M) (h2 : IsUnit (2 : R)) :
    (S.sl2Action h2 (matchSL 1)).toLinearMap = S.V * S.U := by
  rw [matchSL_one_eq_mul, map_mul, LinearEquiv.coe_toLinearMap_mul, sl2Action_stdVInt,
    sl2Action_stdUInt]

/-- On any `ShearPair R M`, `matchSL 2` acts as the `(1, 1)` slope shear `S.slopeShear 1 1`. -/
theorem sl2Action_matchSL_two (S : ShearPair R M) (h2 : IsUnit (2 : R)) :
    (S.sl2Action h2 (matchSL 2)).toLinearMap = S.slopeShear 1 1 := by
  rw [matchSL_two_eq_slopeShear, S.slopeShear_eq_sl2Action h2 1 1]

/-- On any `ShearPair R M`, `-1 ∈ SL₂(ℤ)` acts by `-1`. -/
theorem sl2Action_neg_one (S : ShearPair R M) (h2 : IsUnit (2 : R)) :
    (S.sl2Action h2 (-1)).toLinearMap = -1 := by
  have hsq : (-1 : SpecialLinearGroup (Fin 2) ℤ) = matchSL 0 * matchSL 0 :=
    polyMonodromies_eq_neg_one.2.2.2.symm
  rw [hsq, map_mul, LinearEquiv.coe_toLinearMap_mul, sl2Action_matchSL_zero, ← pow_two, S.weyl_sq]

/-- All four `MatchTorsion` polygon monodromies act by `-1` on **every** `ShearPair R M`. -/
theorem sl2Action_polyMonodromies (S : ShearPair R M) (h2 : IsUnit (2 : R)) :
    (S.sl2Action h2 poly0Monodromy).toLinearMap = -1 ∧
      (S.sl2Action h2 poly1Monodromy).toLinearMap = -1 ∧
      (S.sl2Action h2 poly2Monodromy).toLinearMap = -1 ∧
      (S.sl2Action h2 poly3Monodromy).toLinearMap = -1 := by
  obtain ⟨h0, h1, h2', h3⟩ := polyMonodromies_eq_neg_one
  rw [h0, h1, h2', h3, sl2Action_neg_one S h2]
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- **Trivial common fixed space of `U` and the `matchSL 2` shear** (and of their squares,
`PI-082`) on every `ShearPair R M` with `IsUnit (2 : R)`. -/
theorem fixedSpace_U_and_matchSL_two_eq_bot (S : ShearPair R M) (h2 : IsUnit (2 : R)) :
    LinearMap.ker (S.U - 1) ⊓ LinearMap.ker (S.slopeShear 1 1 - 1) = ⊥ ∧
      LinearMap.ker (S.U ^ 2 - 1) ⊓ LinearMap.ker (S.slopeShear 1 1 ^ 2 - 1) = ⊥ := by
  have hdet : IsUnit (((1 * 1 - 0 * 1 : ℤ) : R)) := by simp
  rw [← S.slopeShear_one_zero]
  exact ⟨fixedSpace_inf_eq_bot_of_isUnit_det S h2 1 0 1 1 hdet,
    fixedSpace_sq_inf_eq_bot_of_isUnit_det S h2 1 0 1 1 hdet⟩

end ShearPairMatchAction

/-! ### 3.3 Slope-shear commutator-trace law (`ShearModule` × `SurfaceTraceIdentities`) -/

section SlopeShearTraces

/-- Every `SL₂(ℤ)` slope shear `slopeShearMatrix p q` has trace `2`. -/
@[simp]
theorem tr_slopeShearMatrix (p q : ℤ) : tr (slopeShearMatrix p q) = 2 := by
  simp [tr, slopeShearMatrix, Matrix.trace_fin_two]

/-- Every `SL₂(ℤ)` slope shear has adjoint trace `3`. -/
theorem trace_adMat_slopeShearMatrix (p q : ℤ) :
    (adMat (slopeShearMatrix p q)).trace = 3 := by
  rw [trace_adMat]
  change tr (slopeShearMatrix p q) ^ 2 - 1 = 3
  rw [tr_slopeShearMatrix]
  norm_num

/-- **Product trace of two slope shears**:
`tr (T_{p₁,q₁} * T_{p₂,q₂}) = 2 - (p₁ q₂ - q₁ p₂)²`. -/
theorem tr_slopeShearMatrix_mul (p₁ q₁ p₂ q₂ : ℤ) :
    tr (slopeShearMatrix p₁ q₁ * slopeShearMatrix p₂ q₂) =
      2 - (p₁ * q₂ - q₁ * p₂) ^ 2 := by
  change ((slopeShearMatrix p₁ q₁).val * (slopeShearMatrix p₂ q₂).val).trace =
    2 - (p₁ * q₂ - q₁ * p₂) ^ 2
  simp [slopeShearMatrix, Matrix.trace_fin_two]
  ring

/-- **Shifted trace of two slope shears**:
`shiftedTr T_{p₁,q₁} T_{p₂,q₂} = -2 * (p₁ q₂ - q₁ p₂)²`. -/
theorem shiftedTr_slopeShearMatrix (p₁ q₁ p₂ q₂ : ℤ) :
    shiftedTr (slopeShearMatrix p₁ q₁) (slopeShearMatrix p₂ q₂) =
      -2 * (p₁ * q₂ - q₁ * p₂) ^ 2 := by
  simp only [shiftedTr, tr_slopeShearMatrix, tr_slopeShearMatrix_mul]
  ring

/-- **Exact commutator-trace law for slope shears**
(`ShearModule` × `SurfaceTraceIdentities`):
`tr [T_{p₁,q₁}, T_{p₂,q₂}] = 2 + (p₁ q₂ - q₁ p₂)⁴`. -/
theorem tr_commutator_slopeShearMatrix (p₁ q₁ p₂ q₂ : ℤ) :
    tr (slopeShearMatrix p₁ q₁ * slopeShearMatrix p₂ q₂ *
        (slopeShearMatrix p₁ q₁)⁻¹ * (slopeShearMatrix p₂ q₂)⁻¹) =
      2 + (p₁ * q₂ - q₁ * p₂) ^ 4 := by
  rw [tr_commutator, tr_slopeShearMatrix, tr_slopeShearMatrix, tr_slopeShearMatrix_mul]
  ring

/-- **Commutator-trace ↔ slope-determinant equivalence over any field `K`**:
pushing two slope shears forward to `SL₂(K)`, their commutator trace differs from `2` if and only
if the slope determinant `p₁ q₂ - q₁ p₂` is nonzero (hence a unit in `K`, triggering
`ShearModule.fixedSpace_inf_eq_bot_of_isUnit_det`). -/
theorem tr_commutator_slopeShear_ne_two_iff {K : Type*} [Field K] (p₁ q₁ p₂ q₂ : ℤ) :
    let T₁ := SpecialLinearGroup.map (Int.castRingHom K) (slopeShearMatrix p₁ q₁)
    let T₂ := SpecialLinearGroup.map (Int.castRingHom K) (slopeShearMatrix p₂ q₂)
    tr (T₁ * T₂ * T₁⁻¹ * T₂⁻¹) ≠ 2 ↔ ((p₁ * q₂ - q₁ * p₂ : ℤ) : K) ≠ 0 := by
  intro T₁ T₂
  have hcomm : T₁ * T₂ * T₁⁻¹ * T₂⁻¹ =
      SpecialLinearGroup.map (Int.castRingHom K)
        (slopeShearMatrix p₁ q₁ * slopeShearMatrix p₂ q₂ *
          (slopeShearMatrix p₁ q₁)⁻¹ * (slopeShearMatrix p₂ q₂)⁻¹) := by
    simp only [T₁, T₂, map_mul, map_inv]
  have htr : tr (T₁ * T₂ * T₁⁻¹ * T₂⁻¹) = 2 + ((p₁ * q₂ - q₁ * p₂ : ℤ) : K) ^ 4 := by
    rw [hcomm]
    have hmap : tr (SpecialLinearGroup.map (Int.castRingHom K)
        (slopeShearMatrix p₁ q₁ * slopeShearMatrix p₂ q₂ *
          (slopeShearMatrix p₁ q₁)⁻¹ * (slopeShearMatrix p₂ q₂)⁻¹)) =
        Int.castRingHom K (tr (slopeShearMatrix p₁ q₁ * slopeShearMatrix p₂ q₂ *
          (slopeShearMatrix p₁ q₁)⁻¹ * (slopeShearMatrix p₂ q₂)⁻¹)) :=
      (AddMonoidHom.map_trace (Int.castRingHom K) _).symm
    rw [hmap, tr_commutator_slopeShearMatrix]
    simp
  rw [htr]
  constructor
  · intro hne h0
    apply hne
    rw [h0, zero_pow (by decide : 4 ≠ 0), add_zero]
  · intro hne h2
    have hpow : ((p₁ * q₂ - q₁ * p₂ : ℤ) : K) ^ 4 = 0 := by linear_combination h2
    exact hne (eq_zero_of_pow_eq_zero hpow)

end SlopeShearTraces

/-! ### 3.4 Bundled `SL2ShearMatchTorsionPackage` -/

/-- Bundled package unifying `ShearModule`, `MatchTorsion`, `AdjointSL2`, `SurfaceTraceIdentities`,
and `NineWordGram` for a `ShearPair R M` with `IsUnit (2 : R)`. -/
structure SL2ShearMatchTorsionPackage (R : Type*) [CommRing R]
    (M : Type*) [AddCommGroup M] [Module R M] where
  /-- Invertibility of `2` in `R`. -/
  two_isUnit : IsUnit (2 : R)
  /-- Underlying `SL₂(ℤ)` shear pair on `M`. -/
  shear : ShearPair R M
  /-- Explicit `Std ⊗ Mult` decomposition `M ≃ₗ[R] (Fin 2 → ker U₀)`. -/
  stdEquiv : M ≃ₗ[R] (Fin 2 → LinearMap.ker shear.U₀)
  /-- Induced `SL₂(ℤ)` action on `M` intertwining `stdEquiv`. -/
  sl2Equiv_intertwines : ∀ (g : SpecialLinearGroup (Fin 2) ℤ) (m : M),
    stdEquiv (shear.sl2Action two_isUnit g m) =
      stdMatrixAction (g.val.map (Int.castRingHom R)) (stdEquiv m)
  /-- All four `MatchTorsion` polygon monodromies act by `-1` on `M`. -/
  polyMonodromies_act_neg_one :
    (shear.sl2Action two_isUnit poly0Monodromy).toLinearMap = -1 ∧
      (shear.sl2Action two_isUnit poly1Monodromy).toLinearMap = -1 ∧
      (shear.sl2Action two_isUnit poly2Monodromy).toLinearMap = -1 ∧
      (shear.sl2Action two_isUnit poly3Monodromy).toLinearMap = -1
  /-- All four polygon monodromies have trivial `3 × 3` adjoint image. -/
  polyMonodromies_adMat_one :
    adMat poly0Monodromy = 1 ∧ adMat poly1Monodromy = 1 ∧
      adMat poly2Monodromy = 1 ∧ adMat poly3Monodromy = 1
  /-- `NineWordGram.wordA` acts as `U` and `wordB` acts as `U * (2 - V)`. -/
  nineWord_generators_action :
    (shear.sl2Action two_isUnit wordA).toLinearMap = shear.U ∧
      (shear.sl2Action two_isUnit wordB).toLinearMap = shear.U * (2 - shear.V)
  /-- Trivial common fixed space of `U` and `matchSL 2` (and their squares). -/
  fixedSpace_U_matchTwo_bot :
    LinearMap.ker (shear.U - 1) ⊓ LinearMap.ker (shear.slopeShear 1 1 - 1) = ⊥ ∧
      LinearMap.ker (shear.U ^ 2 - 1) ⊓ LinearMap.ker (shear.slopeShear 1 1 ^ 2 - 1) = ⊥
  /-- Trivial common fixed space for any two slope shears with unit determinant (`PI-082`). -/
  slope_fixedSpace_bot : ∀ (p₁ q₁ p₂ q₂ : ℤ),
    IsUnit ((p₁ * q₂ - q₁ * p₂ : ℤ) : R) →
    LinearMap.ker (shear.slopeShear p₁ q₁ - 1) ⊓
        LinearMap.ker (shear.slopeShear p₂ q₂ - 1) = ⊥ ∧
      LinearMap.ker (shear.slopeShear p₁ q₁ ^ 2 - 1) ⊓
        LinearMap.ker (shear.slopeShear p₂ q₂ ^ 2 - 1) = ⊥

/-- Canonical constructor of `SL2ShearMatchTorsionPackage` from any `ShearPair R M`. -/
def SL2ShearMatchTorsionPackage.ofShearPair {R : Type*} [CommRing R]
    {M : Type*} [AddCommGroup M] [Module R M]
    (S : ShearPair R M) (h2 : IsUnit (2 : R)) : SL2ShearMatchTorsionPackage R M where
  two_isUnit := h2
  shear := S
  stdEquiv := stdTensorMultEquiv S h2
  sl2Equiv_intertwines := stdTensorMultEquiv_sl2Action S h2
  polyMonodromies_act_neg_one := sl2Action_polyMonodromies S h2
  polyMonodromies_adMat_one := adMat_polyMonodromies_eq_one
  nineWord_generators_action := ⟨sl2Action_wordA S h2, sl2Action_wordB S h2⟩
  fixedSpace_U_matchTwo_bot := fixedSpace_U_and_matchSL_two_eq_bot S h2
  slope_fixedSpace_bot p₁ q₁ p₂ q₂ hdet :=
    ⟨fixedSpace_inf_eq_bot_of_isUnit_det S h2 p₁ q₁ p₂ q₂ hdet,
     fixedSpace_sq_inf_eq_bot_of_isUnit_det S h2 p₁ q₁ p₂ q₂ hdet⟩

/-- Standard `SL2ShearMatchTorsionPackage` on `Fin 2 → N`. -/
def SL2ShearMatchTorsionPackage.std (R : Type*) [CommRing R] (h2 : IsUnit (2 : R))
    (N : Type*) [AddCommGroup N] [Module R N] :
    SL2ShearMatchTorsionPackage R (Fin 2 → N) :=
  SL2ShearMatchTorsionPackage.ofShearPair (stdShearPair R N) h2

end SL2ShearMatchTorsion

/-!
## Section 4: `BrauerTemperleyLiebSchurWeylPackage`

Unifying `BrauerInvolution`, `TemperleyLiebThree`, `TemperleyLiebAction`, `ShearModule`,
`AdjointSL2`, `AdjointAbsoluteIrreducibility`, `AdjointBurnside`, and `NineWordGram`:
* Explicit equivalence between the two `V^{⊗ 3}` models (`Fin 2 × Fin 2 × Fin 2 → k` and
  `(Fin 3 → Bool) → k`) and embedding of `TL3Two` into every adjacent triple of `TL_n(2)`.
* Canonical `ShearPair` structure on the `n = 1` tensor space `V = ((Fin 1 → Bool) → R)`.
* Exact `SL₂`-equivariant isomorphism `symSubmodule k 2 ≃ₗ[k] (Fin 3 → k)` (`Sym² V ≃ Ad(SL₂)`)
  over **every** commutative ring `k`, `SL₂`-invariance of `Λ² V`, tensor-power trace law
  `tr(A^{⊗ n}) = (tr A) ^ n`, and direct transfer of absolute irreducibility, Burnside spanning,
  and the explicit nine-word Gram basis onto `End_K(Sym² K²)`.
-/

section BrauerTemperleyLiebSchurWeyl

open ExoticS4.BrauerInvolution
open ExoticS4.TemperleyLiebThree
open ExoticS4.TemperleyLiebAction
open ExoticS4.AdjointSL2
open ExoticS4.AdjointAbsoluteIrreducibility
open ExoticS4.AdjointBurnside
open ExoticS4.ShearModule
open ExoticS4.SurfaceTraceIdentities
open ExoticS4.NineWordGram

/-! ### 4.1 `BrauerInvolution` × `TemperleyLiebThree` × `TemperleyLiebAction` -/

section TL3Embedding

variable (k : Type*) [CommRing k]

/-- Explicit `k`-linear equivalence between the two `V^{⊗ 3}` models of `TemperleyLiebThree` and
`TemperleyLiebAction`: `(Fin 2 × Fin 2 × Fin 2 → k) ≃ₗ[k] ((Fin 3 → Bool) → k)`. -/
def tensorCubeEquiv : (Fin 2 × Fin 2 × Fin 2 → k) ≃ₗ[k] ((Fin 3 → Bool) → k) where
  toFun f b := f (boolToFin2 (b 0), boolToFin2 (b 1), boolToFin2 (b 2))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun g p := g ![boolToFin2.symm p.1, boolToFin2.symm p.2.1, boolToFin2.symm p.2.2]
  left_inv f := by
    funext ⟨i, j, l⟩
    simp
  right_inv g := by
    funext b
    dsimp only
    congr 1
    funext idx
    fin_cases idx <;> simp

/-- `tensorCubeEquiv` intertwines `TemperleyLiebThree.swap₁₂` with `swapOp k 3 0`. -/
theorem tensorCubeEquiv_swap₁₂ (f : Fin 2 × Fin 2 × Fin 2 → k) :
    tensorCubeEquiv k (swap₁₂ k f) = swapOp k 3 ⟨0, by decide⟩ (tensorCubeEquiv k f) := by
  funext b
  have h2 : Equiv.swap (0 : Fin 3) 1 2 = 2 := by decide
  simp [tensorCubeEquiv, swapOp_apply, adjSwap, adjIdx₀, adjIdx₁, h2]

/-- `tensorCubeEquiv` intertwines `TemperleyLiebThree.swap₂₃` with `swapOp k 3 1`. -/
theorem tensorCubeEquiv_swap₂₃ (f : Fin 2 × Fin 2 × Fin 2 → k) :
    tensorCubeEquiv k (swap₂₃ k f) = swapOp k 3 ⟨1, by decide⟩ (tensorCubeEquiv k f) := by
  funext b
  have h0 : Equiv.swap (1 : Fin 3) 2 0 = 0 := by decide
  simp [tensorCubeEquiv, swapOp_apply, adjSwap, adjIdx₀, adjIdx₁, h0]

/-- `tensorCubeEquiv` intertwines `TemperleyLiebThree.e₁₂` with `cupCapOp k 3 0`. -/
theorem tensorCubeEquiv_e₁₂ (f : Fin 2 × Fin 2 × Fin 2 → k) :
    tensorCubeEquiv k (e₁₂ k f) = cupCapOp k 3 ⟨0, by decide⟩ (tensorCubeEquiv k f) := by
  rw [e₁₂_eq_one_sub_swap₁₂, cupCapOp_eq_one_sub_swapOp]
  simp only [LinearMap.sub_apply, one_apply_eq_self, map_sub, tensorCubeEquiv_swap₁₂]

/-- `tensorCubeEquiv` intertwines `TemperleyLiebThree.e₂₃` with `cupCapOp k 3 1`. -/
theorem tensorCubeEquiv_e₂₃ (f : Fin 2 × Fin 2 × Fin 2 → k) :
    tensorCubeEquiv k (e₂₃ k f) = cupCapOp k 3 ⟨1, by decide⟩ (tensorCubeEquiv k f) := by
  rw [e₂₃_eq_one_sub_swap₂₃, cupCapOp_eq_one_sub_swapOp]
  simp only [LinearMap.sub_apply, one_apply_eq_self, map_sub, tensorCubeEquiv_swap₂₃]

/-- `tensorCubeEquiv` intertwines `TemperleyLiebThree.permAction` with `permOp k 3`. -/
theorem tensorCubeEquiv_permAction (σ : Equiv.Perm (Fin 3)) (f : Fin 2 × Fin 2 × Fin 2 → k) :
    tensorCubeEquiv k (permAction k σ f) = permOp k 3 σ (tensorCubeEquiv k f) := by
  funext b
  change f (![boolToFin2 (b 0), boolToFin2 (b 1), boolToFin2 (b 2)] (σ 0),
      ![boolToFin2 (b 0), boolToFin2 (b 1), boolToFin2 (b 2)] (σ 1),
      ![boolToFin2 (b 0), boolToFin2 (b 1), boolToFin2 (b 2)] (σ 2)) =
    f (boolToFin2 (b (σ 0)), boolToFin2 (b (σ 1)), boolToFin2 (b (σ 2)))
  have hvec : ∀ i : Fin 3,
      ![boolToFin2 (b 0), boolToFin2 (b 1), boolToFin2 (b 2)] i = boolToFin2 (b i) := by
    intro i; fin_cases i <;> rfl
  rw [hvec (σ 0), hvec (σ 1), hvec (σ 2)]

/-- Every adjacent triple `i + 2 < n` inside `TL_n(2)` (`TemperleyLiebAction`) forms an explicit
`TemperleyLiebThree.TL3Two` instance. -/
def adjacentTL3 {n i : ℕ} (hi : i + 2 < n) :
    TL3Two (Module.End k ((Fin n → Bool) → k)) where
  e₁ := cupCapOp k n ⟨i, by omega⟩
  e₂ := cupCapOp k n ⟨i + 1, by omega⟩
  e₁_mul_e₁ := cupCapOp_mul_self k n ⟨i, by omega⟩
  e₂_mul_e₂ := cupCapOp_mul_self k n ⟨i + 1, by omega⟩
  e₁_mul_e₂_mul_e₁ := cupCapOp_braid_adj k hi
  e₂_mul_e₁_mul_e₂ := cupCapOp_braid_adj' k hi

theorem adjacentTL3_s₁ {n i : ℕ} (hi : i + 2 < n) :
    (adjacentTL3 k hi).s₁ = swapOp k n ⟨i, by omega⟩ := by
  change 1 - cupCapOp k n ⟨i, by omega⟩ = swapOp k n ⟨i, by omega⟩
  exact (swapOp_eq_one_sub_cupCapOp k n ⟨i, by omega⟩).symm

theorem adjacentTL3_s₂ {n i : ℕ} (hi : i + 2 < n) :
    (adjacentTL3 k hi).s₂ = swapOp k n ⟨i + 1, by omega⟩ := by
  change 1 - cupCapOp k n ⟨i + 1, by omega⟩ = swapOp k n ⟨i + 1, by omega⟩
  exact (swapOp_eq_one_sub_cupCapOp k n ⟨i + 1, by omega⟩).symm

/-- The signed `S₃` alternator sum vanishes on every adjacent triple of `TL_n(2)`. -/
theorem adjacentTL3_alternator_sum_eq_zero {n i : ℕ} (hi : i + 2 < n) :
    ∑ σ : Equiv.Perm (Fin 3),
      (Equiv.Perm.sign σ : ℤ) • ((adjacentTL3 k hi).permHom σ :
        Module.End k ((Fin n → Bool) → k)) = 0 :=
  (adjacentTL3 k hi).alternator_sum_eq_zero

/-- Normalized adjacent antisymmetrizer `p_i = ⅟2 • e_i` in `TL_n(2)`. -/
def adjAntisym [Invertible (2 : k)] (n : ℕ) (i : Fin (n - 1)) :
    Module.End k ((Fin n → Bool) → k) :=
  ⅟(2 : k) • cupCapOp k n i

/-- Every normalized adjacent antisymmetrizer `adjAntisym k n i` is idempotent. -/
theorem adjAntisym_mul_self [Invertible (2 : k)] (n : ℕ) (i : Fin (n - 1)) :
    adjAntisym k n i * adjAntisym k n i = adjAntisym k n i := by
  simp only [adjAntisym, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul,
    cupCapOp_mul_self]
  rw [← Nat.cast_smul_eq_nsmul k 2, smul_smul]
  congr 1
  calc
    ⅟(2 : k) * ⅟(2 : k) * (2 : ℕ) = ⅟(2 : k) * (⅟(2 : k) * 2) := by push_cast; ring
    _ = ⅟(2 : k) := by rw [invOf_mul_self, mul_one]

/-- **Quarter-braid identity in `TL_n(2)`** (`TemperleyLiebThree` × `TemperleyLiebAction`):
for every adjacent triple `i + 2 < n`, `p_i * p_{i+1} * p_i = ⅟4 • p_i` and
`p_{i+1} * p_i * p_{i+1} = ⅟4 • p_{i+1}`. -/
theorem adjAntisym_quarter_braid [Invertible (2 : k)] [Invertible (4 : k)]
    {n i : ℕ} (hi : i + 2 < n) :
    adjAntisym k n ⟨i, by omega⟩ * adjAntisym k n ⟨i + 1, by omega⟩ *
        adjAntisym k n ⟨i, by omega⟩ =
      ⅟(4 : k) • adjAntisym k n ⟨i, by omega⟩ ∧
    adjAntisym k n ⟨i + 1, by omega⟩ * adjAntisym k n ⟨i, by omega⟩ *
        adjAntisym k n ⟨i + 1, by omega⟩ =
      ⅟(4 : k) • adjAntisym k n ⟨i + 1, by omega⟩ := by
  constructor
  · simp only [adjAntisym, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul,
      cupCapOp_braid_adj k hi, invOf_four_eq_invOf_two_mul]
    ring_nf
  · simp only [adjAntisym, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul,
      cupCapOp_braid_adj' k hi, invOf_four_eq_invOf_two_mul]
    ring_nf

/-- Brauer merge–split realization on any two adjacent strands (`BrauerInvolution` ×
`TemperleyLiebThree`): given merge-split pairs `(S₁, M₁)` and `(S₂, M₂)` at loop value `2`
satisfying the 3-strand TL relations, both `1 - S_j M_j` are involutions, the induced `S₃`
alternator vanishes, and (over a domain with `2, 4` invertible) any split `a + d' = 1` with
`a * d' = ⅟4` is uniquely `a = d' = ⅟2`. -/
theorem brauer_mergeSplit_tl3_halfSplit {R : Type*} [Ring R]
    (S₁ M₁ S₂ M₂ : R) (h₁ : M₁ * S₁ = 2) (h₂ : M₂ * S₂ = 2)
    (h₁₂₁ : (S₁ * M₁) * (S₂ * M₂) * (S₁ * M₁) = S₁ * M₁)
    (h₂₁₂ : (S₂ * M₂) * (S₁ * M₁) * (S₂ * M₂) = S₂ * M₂) :
    let T := TL3Two.ofMergeSplit S₁ M₁ S₂ M₂ h₁ h₂ h₁₂₁ h₂₁₂
    (1 - S₁ * M₁) ^ 2 = 1 ∧ (1 - S₂ * M₂) ^ 2 = 1 ∧
      T.s₁ * T.s₂ * T.s₁ = T.s₂ * T.s₁ * T.s₂ ∧
      ∑ σ : Equiv.Perm (Fin 3), (Equiv.Perm.sign σ : ℤ) • (T.permHom σ : R) = 0 :=
  ⟨one_sub_mul_pow_two S₁ M₁ h₁, one_sub_mul_pow_two S₂ M₂ h₂,
   (TL3Two.ofMergeSplit S₁ M₁ S₂ M₂ h₁ h₂ h₁₂₁ h₂₁₂).braid_rel,
   (TL3Two.ofMergeSplit S₁ M₁ S₂ M₂ h₁ h₂ h₁₂₁ h₂₁₂).alternator_sum_eq_zero⟩

end TL3Embedding

/-! ### 4.2 `TemperleyLiebAction` (`n = 1`) × `ShearModule` -/

section TensorOneShearBridge

variable (R : Type*) [CommRing R]

/-- Explicit `R`-linear equivalence `((Fin 1 → Bool) → R) ≃ₗ[R] (Fin 2 → R)`. -/
def tensorOneEquivFin2 : ((Fin 1 → Bool) → R) ≃ₗ[R] (Fin 2 → R) where
  toFun f i := f (fun _ => boolToFin2.symm i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun v b := v (boolToFin2 (b 0))
  left_inv f := by
    funext b
    dsimp only
    congr 1
    funext j
    have hj : j = 0 := Fin.eq_zero j
    subst hj
    simp
  right_inv v := by
    funext i
    simp

/-- `tensorOneEquivFin2` intertwines `tensorMatOp R 1 A` with left multiplication `A *ᵥ ·`. -/
theorem tensorOneEquivFin2_tensorMatOp (A : Matrix (Fin 2) (Fin 2) R)
    (f : (Fin 1 → Bool) → R) :
    tensorOneEquivFin2 R (tensorMatOp R 1 A f) = A *ᵥ tensorOneEquivFin2 R f := by
  funext i
  change (∑ b : Fin 1 → Bool,
      (∏ j : Fin 1, A (boolToFin2 (boolToFin2.symm i)) (boolToFin2 (b j))) * f b) =
    (A *ᵥ tensorOneEquivFin2 R f) i
  simp only [Fin.prod_univ_one, Equiv.apply_symm_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  let e : (Fin 1 → Bool) ≃ Bool :=
    { toFun := fun b => b 0
      invFun := fun c _ => c
      left_inv := fun b => funext fun j => by rw [Fin.eq_zero j]
      right_inv := fun _ => rfl }
  rw [← Equiv.sum_comp e.symm]
  simp only [e, Equiv.coe_fn_symm_mk, Fintype.sum_bool, boolToFin2_false, boolToFin2_true]
  change A i 1 * tensorOneEquivFin2 R f 1 + A i 0 * tensorOneEquivFin2 R f 0 =
    A i 0 * tensorOneEquivFin2 R f 0 + A i 1 * tensorOneEquivFin2 R f 1
  ring

private theorem tensorMatOp_one_sub_sq_eq_zero {M : Matrix (Fin 2) (Fin 2) R}
    (hM : (M - 1) ^ 2 = 0) :
    (tensorMatOp R 1 M - 1) ^ 2 = 0 := by
  apply LinearMap.ext
  intro f
  apply (tensorOneEquivFin2 R).injective
  rw [LinearMap.zero_apply, map_zero]
  have hstep : ∀ g : (Fin 1 → Bool) → R,
      tensorOneEquivFin2 R ((tensorMatOp R 1 M - 1) g) =
        (M - 1) *ᵥ tensorOneEquivFin2 R g := fun g => by
    rw [LinearMap.sub_apply, one_apply_eq_self, map_sub, tensorOneEquivFin2_tensorMatOp,
      Matrix.sub_mulVec, Matrix.one_mulVec]
  rw [pow_two, mul_apply_eq_comp, hstep, hstep, Matrix.mulVec_mulVec, ← pow_two, hM,
    Matrix.zero_mulVec]

/-- Canonical `ShearPair` on the 1-strand space `V = ((Fin 1 → Bool) → R)` given by
`TemperleyLiebAction.sl2Action R 1`. -/
def tensorOneShearPair : ShearPair R ((Fin 1 → Bool) → R) where
  U := TemperleyLiebAction.sl2Action R 1 (SpecialLinearGroup.map (Int.castRingHom R) stdUInt)
  V := TemperleyLiebAction.sl2Action R 1 (SpecialLinearGroup.map (Int.castRingHom R) stdVInt)
  U_sub_one_sq := by
    apply tensorMatOp_one_sub_sq_eq_zero
    have hU : (SpecialLinearGroup.map (Int.castRingHom R) stdUInt).val =
        !![(1 : R), 1; 0, 1] := by
      change stdUInt.val.map (Int.castRingHom R) = !![(1 : R), 1; 0, 1]
      ext i j; fin_cases i <;> fin_cases j <;> simp [stdUInt, slopeShearMatrix]
    rw [hU, pow_two]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  V_sub_one_sq := by
    apply tensorMatOp_one_sub_sq_eq_zero
    have hV : (SpecialLinearGroup.map (Int.castRingHom R) stdVInt).val =
        !![(1 : R), 0; -1, 1] := by
      change stdVInt.val.map (Int.castRingHom R) = !![(1 : R), 0; -1, 1]
      ext i j; fin_cases i <;> fin_cases j <;> simp [stdVInt, slopeShearMatrix]
    rw [hV, pow_two]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  braid := by
    simp only [← map_mul]
    congr 1
    congr 1
    apply Subtype.ext
    change stdUInt.val * stdVInt.val * stdUInt.val = stdVInt.val * stdUInt.val * stdVInt.val
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [stdUInt, stdVInt, slopeShearMatrix, Matrix.mul_apply, Fin.sum_univ_two]
  weyl_sq := by
    simp only [← map_mul, ← map_pow]
    have hneg : ((stdUInt * stdVInt * stdUInt) ^ 2 : SpecialLinearGroup (Fin 2) ℤ) = -1 := by
      rw [← matchSL_zero_eq_weyl, pow_two]
      exact polyMonodromies_eq_neg_one.2.2.2
    rw [hneg]
    apply LinearMap.ext
    intro f
    apply (tensorOneEquivFin2 R).injective
    have hmap : (SpecialLinearGroup.map (Int.castRingHom R) (-1)).val =
        -(1 : Matrix (Fin 2) (Fin 2) R) := by
      ext i j; fin_cases i <;> fin_cases j <;> simp
    change tensorOneEquivFin2 R
        (tensorMatOp R 1 (SpecialLinearGroup.map (Int.castRingHom R) (-1)).val f) =
      tensorOneEquivFin2 R (-f)
    rw [hmap, tensorOneEquivFin2_tensorMatOp, Matrix.neg_mulVec, Matrix.one_mulVec, map_neg]

end TensorOneShearBridge

/-! ### 4.3 Exact `SL₂`-equivariant isomorphism `Sym² V ≃ Ad(SL₂)` and trace/Burnside transfer -/

section SymTwoAdjointBridge

variable (k : Type*) [CommRing k]

private theorem fin2_bool_cases (b : Fin 2 → Bool) :
    b = ![false, false] ∨ b = ![false, true] ∨ b = ![true, false] ∨ b = ![true, true] := by
  cases h0 : b 0 <;> cases h1 : b 1
  · left; funext i; fin_cases i <;> simp [h0, h1]
  · right; left; funext i; fin_cases i <;> simp [h0, h1]
  · right; right; left; funext i; fin_cases i <;> simp [h0, h1]
  · right; right; right; funext i; fin_cases i <;> simp [h0, h1]

private theorem fin2_bool_univ :
    (Finset.univ : Finset (Fin 2 → Bool)) =
      {![false, false], ![false, true], ![true, false], ![true, true]} := by
  ext b
  simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
  exact fin2_bool_cases b

private theorem symTwo_swap_eq (f : symSubmodule k 2) :
    f.val ![true, false] = f.val ![false, true] := by
  have h := congrFun (f.prop (Equiv.swap 0 1)) ![false, true]
  have hcomp : (![false, true] ∘ (Equiv.swap (0 : Fin 2) 1)) = ![true, false] := by
    funext j; fin_cases j <;> simp
  rw [permOp_apply, hcomp] at h
  exact h

/-- **Exact `k`-linear isomorphism `Sym² V ≃ (Fin 3 → k)` (`Sym² V ≃ Ad(SL₂)`)** over **every**
commutative ring `k` (no division by `2` needed!):
`f ↦ ![f(0,0), -f(0,1), -f(1,1)]`. -/
def symTwoToAdjointEquiv : symSubmodule k 2 ≃ₗ[k] (Fin 3 → k) where
  toFun f := ![f.val ![false, false], -f.val ![false, true], -f.val ![true, true]]
  map_add' f g := by ext i; fin_cases i <;> simp <;> ring
  map_smul' r f := by ext i; fin_cases i <;> simp
  invFun v :=
    ⟨fun b => match b 0, b 1 with
      | false, false => v 0
      | false, true => -v 1
      | true, false => -v 1
      | true, true => -v 2,
     by
      rw [mem_symSubmodule]
      intro σ
      funext b
      have hσ : σ = 1 ∨ σ = Equiv.swap 0 1 := by revert σ; decide
      rcases hσ with rfl | rfl
      · simp
      · simp only [permOp_apply, Function.comp_apply, Equiv.swap_apply_left,
          Equiv.swap_apply_right]
        cases b 0 <;> cases b 1 <;> rfl⟩
  left_inv f := by
    apply Subtype.ext
    funext b
    rcases fin2_bool_cases b with rfl | rfl | rfl | rfl
    · simp
    · simp
    · simpa using (symTwo_swap_eq k f).symm
    · simp
  right_inv v := by
    ext i
    fin_cases i <;> simp

/-- Exact `k`-linear equivalence `symSubmodule k 2 ≃ₗ[k] sl2Submodule k`. -/
def symTwoToSl2Equiv : symSubmodule k 2 ≃ₗ[k] sl2Submodule k :=
  (symTwoToAdjointEquiv k).trans (sl2EquivFin3 k).symm

/-- Restriction of `TemperleyLiebAction.sl2Action k 2 g` to the `SL₂`-invariant symmetric
submodule `symSubmodule k 2`. -/
def sl2ActionSymTwo (g : SpecialLinearGroup (Fin 2) k) : Module.End k (symSubmodule k 2) where
  toFun f :=
    ⟨TemperleyLiebAction.sl2Action k 2 g f.val, by
      rw [mem_symSubmodule]
      intro σ
      have hcomm := congrArg (fun T : Module.End k ((Fin 2 → Bool) → k) => T f.val)
        (permOp_comm_tensorMatOp k 2 σ g.val)
      change permOp k 2 σ (TemperleyLiebAction.sl2Action k 2 g f.val) =
        TemperleyLiebAction.sl2Action k 2 g (permOp k 2 σ f.val) at hcomm
      rw [hcomm, f.prop σ]⟩
  map_add' f₁ f₂ := Subtype.ext (map_add _ _ _)
  map_smul' r f := Subtype.ext (map_smul _ _ _)

/-- `sl2ActionSymTwo` as a monoid homomorphism `SL₂(k) →* End_k(Sym² V)`. -/
def sl2ActionSymTwoHom :
    SpecialLinearGroup (Fin 2) k →* Module.End k (symSubmodule k 2) where
  toFun := sl2ActionSymTwo k
  map_one' := by
    ext f b
    change TemperleyLiebAction.sl2Action k 2 1 f.val b = f.val b
    rw [map_one]; rfl
  map_mul' g h := by
    ext f b
    change TemperleyLiebAction.sl2Action k 2 (g * h) f.val b =
      TemperleyLiebAction.sl2Action k 2 g (TemperleyLiebAction.sl2Action k 2 h f.val) b
    rw [map_mul]; rfl

/-- **Flagship Schur–Weyl ↔ Adjoint `SL₂` intertwining theorem**
(`TemperleyLiebAction` × `AdjointSL2`):
over **every** commutative ring `k`, `symTwoToAdjointEquiv k` intertwines `sl2ActionSymTwo k g`
on `Sym² V = symSubmodule k 2` with the `3 × 3` adjoint matrix `AdjointSL2.adMat g` on `k³`! -/
theorem symTwoToAdjointEquiv_sl2Action (g : SpecialLinearGroup (Fin 2) k)
    (f : symSubmodule k 2) :
    symTwoToAdjointEquiv k (sl2ActionSymTwo k g f) =
      adMat g *ᵥ symTwoToAdjointEquiv k f := by
  have hswap : f.val ![true, false] = f.val ![false, true] := symTwo_swap_eq k f
  have hsum : ∀ a : Fin 2 → Bool,
      TemperleyLiebAction.sl2Action k 2 g f.val a =
        g.val (boolToFin2 (a 0)) 0 * g.val (boolToFin2 (a 1)) 0 * f.val ![false, false] +
        g.val (boolToFin2 (a 0)) 0 * g.val (boolToFin2 (a 1)) 1 * f.val ![false, true] +
        g.val (boolToFin2 (a 0)) 1 * g.val (boolToFin2 (a 1)) 0 * f.val ![false, true] +
        g.val (boolToFin2 (a 0)) 1 * g.val (boolToFin2 (a 1)) 1 * f.val ![true, true] := by
    intro a
    change ∑ b : Fin 2 → Bool,
      (∏ j : Fin 2, g.val (boolToFin2 (a j)) (boolToFin2 (b j))) * f.val b = _
    rw [fin2_bool_univ, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
    simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      boolToFin2_false, boolToFin2_true, hswap]
    ring
  ext i
  fin_cases i
  · change TemperleyLiebAction.sl2Action k 2 g f.val ![false, false] = _
    rw [hsum ![false, false]]
    simp [symTwoToAdjointEquiv, adMat, adMatVal, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    ring
  · change -(TemperleyLiebAction.sl2Action k 2 g f.val ![false, true]) = _
    rw [hsum ![false, true]]
    simp [symTwoToAdjointEquiv, adMat, adMatVal, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    ring
  · change -(TemperleyLiebAction.sl2Action k 2 g f.val ![true, true]) = _
    rw [hsum ![true, true]]
    simp [symTwoToAdjointEquiv, adMat, adMatVal, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    ring

/-- `symTwoToSl2Equiv k` intertwines `sl2ActionSymTwo k g` with matrix conjugation `adEnd g` on
`sl₂(k)`. -/
theorem symTwoToSl2Equiv_sl2Action (g : SpecialLinearGroup (Fin 2) k) (f : symSubmodule k 2) :
    symTwoToSl2Equiv k (sl2ActionSymTwo k g f) = adEnd g (symTwoToSl2Equiv k f) := by
  apply (sl2EquivFin3 k).injective
  rw [sl2EquivFin3_adEnd]
  simp only [symTwoToSl2Equiv, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
  exact symTwoToAdjointEquiv_sl2Action k g f

/-- **`Λ² V` is the trivial 1-dimensional `SL₂`-representation**: for every `g ∈ SL₂(k)` and
every `f : (Fin 2 → Bool) → k`, `sl2Action k 2 g` fixes `cupCapOp k 2 0 f` pointwise. -/
theorem sl2Action_cupCapOp_two_invariant (g : SpecialLinearGroup (Fin 2) k)
    (f : (Fin 2 → Bool) → k) :
    TemperleyLiebAction.sl2Action k 2 g (cupCapOp k 2 ⟨0, by decide⟩ f) =
      cupCapOp k 2 ⟨0, by decide⟩ f := by
  have hdet : g.val 0 0 * g.val 1 1 - g.val 0 1 * g.val 1 0 = 1 := by
    rw [← Matrix.det_fin_two]; exact g.det_coe
  have hcc00 : cupCapOp k 2 ⟨0, by decide⟩ f ![false, false] = 0 := by
    simp [cupCapOp_apply, adjSwap, adjIdx₀, adjIdx₁]
  have hcc11 : cupCapOp k 2 ⟨0, by decide⟩ f ![true, true] = 0 := by
    simp [cupCapOp_apply, adjSwap, adjIdx₀, adjIdx₁]
  have hcc10 : cupCapOp k 2 ⟨0, by decide⟩ f ![true, false] =
      -(cupCapOp k 2 ⟨0, by decide⟩ f ![false, true]) := by
    have h01 : cupCapOp k 2 ⟨0, by decide⟩ f ![false, true] =
        f ![false, true] - f ![true, false] := by
      simp [cupCapOp_apply, adjSwap, adjIdx₀, adjIdx₁]
    have h10 : cupCapOp k 2 ⟨0, by decide⟩ f ![true, false] =
        f ![true, false] - f ![false, true] := by
      simp [cupCapOp_apply, adjSwap, adjIdx₀, adjIdx₁]
    rw [h01, h10]; ring
  funext a
  change ∑ b : Fin 2 → Bool,
    (∏ j : Fin 2, g.val (boolToFin2 (a j)) (boolToFin2 (b j))) *
      cupCapOp k 2 ⟨0, by decide⟩ f b = cupCapOp k 2 ⟨0, by decide⟩ f a
  rw [fin2_bool_univ, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    boolToFin2_false, boolToFin2_true, hcc00, hcc11, hcc10, mul_zero, zero_add, add_zero]
  rcases fin2_bool_cases a with rfl | rfl | rfl | rfl
  · rw [hcc00]; simp; ring
  · simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
      boolToFin2_false, boolToFin2_true]
    linear_combination cupCapOp k 2 ⟨0, by decide⟩ f ![false, true] * hdet
  · simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
      boolToFin2_false, boolToFin2_true, hcc10]
    linear_combination -cupCapOp k 2 ⟨0, by decide⟩ f ![false, true] * hdet
  · rw [hcc11]; simp; ring

/-- **Tensor-power trace law** (`TemperleyLiebAction`): for every `n : ℕ` and every `2 × 2` matrix
`A`, `LinearMap.trace k _ (tensorMatOp k n A) = A.trace ^ n`. -/
theorem trace_tensorMatOp (n : ℕ) (A : Matrix (Fin 2) (Fin 2) k) :
    LinearMap.trace k ((Fin n → Bool) → k) (tensorMatOp k n A) = A.trace ^ n := by
  rw [trace_eq_sum_diag]
  have hdiag : ∀ b : Fin n → Bool,
      tensorMatOp k n A (Pi.single b (1 : k)) b =
        ∏ j : Fin n, A (boolToFin2 (b j)) (boolToFin2 (b j)) := by
    intro b
    simp only [tensorMatOp_apply, Pi.single_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  simp_rw [hdiag]
  rw [← Fintype.prod_sum (fun (_ : Fin n) (c : Bool) => A (boolToFin2 c) (boolToFin2 c))]
  have htr : ∑ c : Bool, A (boolToFin2 c) (boolToFin2 c) = A.trace := by
    rw [Fintype.sum_bool, boolToFin2_false, boolToFin2_true, Matrix.trace_fin_two, add_comm]
  rw [htr]
  simp

/-- At `n = 2`, the trace of `sl2Action k 2 g` on `V ⊗ V` equals `sqTr g = (tr g)²`. -/
theorem trace_sl2Action_two (g : SpecialLinearGroup (Fin 2) k) :
    LinearMap.trace k ((Fin 2 → Bool) → k) (TemperleyLiebAction.sl2Action k 2 g) = sqTr g :=
  trace_tensorMatOp k 2 g.val

/-- The trace of `sl2ActionSymTwo k g` on `Sym² V` equals `(adMat g).trace = (tr g)² - 1`. -/
theorem trace_sl2ActionSymTwo (g : SpecialLinearGroup (Fin 2) k) :
    LinearMap.trace k (symSubmodule k 2) (sl2ActionSymTwo k g) = (adMat g).trace := by
  let B : Module.Basis (Fin 3) k (symSubmodule k 2) :=
    (Pi.basisFun k (Fin 3)).map (symTwoToAdjointEquiv k).symm
  rw [LinearMap.trace_eq_matrix_trace k B (sl2ActionSymTwo k g)]
  congr 1
  ext i j
  rw [LinearMap.toMatrix_apply]
  have hrepr : ∀ x : symSubmodule k 2, B.repr x i = symTwoToAdjointEquiv k x i := fun x => by
    simp [B]
  rw [hrepr, symTwoToAdjointEquiv_sl2Action]
  have hBj : symTwoToAdjointEquiv k (B j) = Pi.single j (1 : k) := by
    simp [B]
  rw [hBj, Matrix.mulVec_single]
  simp

/-- Orthogonal decomposition `jonesWenzl k 2 + (1/2) • cupCapOp k 2 0 = 1` on `V ⊗ V` over any
`ℚ`-algebra `k`. -/
theorem jonesWenzl_two_add_antisym [Algebra ℚ k] :
    jonesWenzl k 2 + (algebraMap ℚ k (1 / 2)) • cupCapOp k 2 ⟨0, by decide⟩ = 1 ∧
      jonesWenzl k 2 * ((algebraMap ℚ k (1 / 2)) • cupCapOp k 2 ⟨0, by decide⟩) = 0 := by
  constructor
  · apply TemperleyLiebAction.end_ext
    intro f b
    have hperm : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by decide
    have hjw : jonesWenzl k 2 f b =
        (algebraMap ℚ k (1 / 2)) * (f b + swapOp k 2 ⟨0, by decide⟩ f b) := by
      have hfac : (((Nat.factorial 2 : ℕ) : ℚ)⁻¹) = (1 / 2 : ℚ) := by norm_num
      have hsw : permOp k 2 (Equiv.swap 0 1) f b = swapOp k 2 ⟨0, by decide⟩ f b := by
        simp [swapOp, adjSwap, adjIdx₀, adjIdx₁]
      simp only [jonesWenzl, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul, hperm,
        Finset.sum_insert (by decide : (1 : Equiv.Perm (Fin 2)) ∉
          ({Equiv.swap 0 1} : Finset (Equiv.Perm (Fin 2)))), Finset.sum_singleton, map_one,
        LinearMap.add_apply, one_apply_eq_self, Pi.add_apply, hfac, hsw]
    have hcc : ((algebraMap ℚ k (1 / 2)) • cupCapOp k 2 ⟨0, by decide⟩) f b =
        (algebraMap ℚ k (1 / 2)) * (f b - swapOp k 2 ⟨0, by decide⟩ f b) := by
      rw [cupCapOp_eq_one_sub_swapOp]
      simp only [LinearMap.smul_apply, LinearMap.sub_apply, one_apply_eq_self,
        Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    simp only [LinearMap.add_apply, Pi.add_apply, one_apply_eq_self, hjw, hcc]
    have hhalf : (algebraMap ℚ k (1 / 2)) + (algebraMap ℚ k (1 / 2)) = 1 := by
      rw [← map_add]; norm_num
    linear_combination f b * hhalf
  · rw [Algebra.mul_smul_comm, jonesWenzl_comp_cupCapOp, smul_zero]

/-- Exact identification of `TemperleyLiebAction.sl2EOp/FOp/HOp` with `AdjointSL2.sl2E/F/H`. -/
theorem sl2Ops_eq_lieMatOp_adBasis (n : ℕ) :
    sl2EOp k n = lieMatOp k n (sl2E (R := k)) ∧
      sl2FOp k n = lieMatOp k n (sl2F (R := k)) ∧
      sl2HOp k n = lieMatOp k n (sl2H (R := k)) :=
  ⟨rfl, rfl, rfl⟩

/-- **Absolute irreducibility transferred to `Sym² V = symSubmodule K 2`**
(`TemperleyLiebAction` × `AdjointAbsoluteIrreducibility`):
over a field `K` with `2 ≠ 0`, `symSubmodule K 2` has no proper nonzero `SL₂(K)`-invariant
subspace. -/
theorem symTwo_sl2_invariant_eq_bot_or_top {K : Type*} [Field K] (h2 : (2 : K) ≠ 0)
    {W : Submodule K (symSubmodule K 2)}
    (hW : ∀ g : SpecialLinearGroup (Fin 2) K, ∀ f ∈ W, sl2ActionSymTwo K g f ∈ W) :
    W = ⊥ ∨ W = ⊤ := by
  let W' : Submodule K (Fin 3 → K) := W.map (symTwoToAdjointEquiv K).toLinearMap
  have hW' : ∀ g : SpecialLinearGroup (Fin 2) K, ∀ x ∈ W', adMat g *ᵥ x ∈ W' := by
    rintro g _ ⟨f, hf, rfl⟩
    refine ⟨sl2ActionSymTwo K g f, hW g f hf, ?_⟩
    exact symTwoToAdjointEquiv_sl2Action K g f
  rcases adjointS_invariant_eq_bot_or_top h2 hW' with hbot | htop
  · left
    rw [Submodule.eq_bot_iff]
    intro f hf
    have hmem : symTwoToAdjointEquiv K f ∈ W' := ⟨f, hf, rfl⟩
    rw [hbot, Submodule.mem_bot] at hmem
    exact (symTwoToAdjointEquiv K).injective (by simpa using hmem)
  · right
    rw [eq_top_iff]
    intro f _
    have hmem : symTwoToAdjointEquiv K f ∈ W' := htop ▸ Submodule.mem_top
    rcases hmem with ⟨f', hf', heq⟩
    have hf : f' = f := (symTwoToAdjointEquiv K).injective heq
    exact hf ▸ hf'

/-- Conjugating `Module.End K (symSubmodule K 2)` to `M₃(K)` via `symTwoToAdjointEquiv K`. -/
def symTwoEndEquivM3 (K : Type*) [Field K] :
    Module.End K (symSubmodule K 2) ≃ₐ[K] Matrix (Fin 3) (Fin 3) K :=
  LinearMap.toMatrixAlgEquiv ((Pi.basisFun K (Fin 3)).map (symTwoToAdjointEquiv K).symm)

@[simp]
theorem symTwoEndEquivM3_sl2ActionSymTwo {K : Type*} [Field K]
    (g : SpecialLinearGroup (Fin 2) K) :
    symTwoEndEquivM3 K (sl2ActionSymTwo K g) = adMat g := by
  let B : Module.Basis (Fin 3) K (symSubmodule K 2) :=
    (Pi.basisFun K (Fin 3)).map (symTwoToAdjointEquiv K).symm
  ext i j
  change LinearMap.toMatrix B B (sl2ActionSymTwo K g) i j = adMat g i j
  rw [LinearMap.toMatrix_apply]
  have hrepr : ∀ x : symSubmodule K 2, B.repr x i = symTwoToAdjointEquiv K x i := fun x => by
    simp [B]
  rw [hrepr, symTwoToAdjointEquiv_sl2Action]
  have hBj : symTwoToAdjointEquiv K (B j) = Pi.single j (1 : K) := by
    simp [B]
  rw [hBj, Matrix.mulVec_single]
  simp

/-- **Transfer of spanning from `M₃(K)` to `End_K(Sym² V)`**: a family `v : ι → SL₂(K)` has
`adMat (v i)` spanning `M₃(K)` if and only if `sl2ActionSymTwo K (v i)` spans `End_K(Sym² V)`. -/
theorem span_sl2ActionSymTwo_iff_span_adMat {K : Type*} [Field K] {ι : Type*}
    (v : ι → SpecialLinearGroup (Fin 2) K) :
    Submodule.span K (Set.range fun i => sl2ActionSymTwo K (v i)) = ⊤ ↔
      Submodule.span K (Set.range fun i => adMat (v i)) = ⊤ := by
  let e : Module.End K (symSubmodule K 2) ≃ₗ[K] Matrix (Fin 3) (Fin 3) K :=
    (symTwoEndEquivM3 K).toLinearEquiv
  have himg : Set.range (fun i => adMat (v i)) =
      e.toLinearMap '' Set.range (fun i => sl2ActionSymTwo K (v i)) := by
    ext M
    simp only [Set.mem_range, Set.mem_image]
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨sl2ActionSymTwo K (v i), ⟨i, rfl⟩, symTwoEndEquivM3_sl2ActionSymTwo (v i)⟩
    · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
      exact ⟨i, (symTwoEndEquivM3_sl2ActionSymTwo (v i)).symm⟩
  rw [himg, ← Submodule.map_span]
  constructor
  · intro h
    rw [h, Submodule.map_top, LinearEquiv.range]
  · intro h
    rw [eq_top_iff]
    intro T _
    have hmem : e T ∈ Submodule.map e.toLinearMap
        (Submodule.span K (Set.range fun i => sl2ActionSymTwo K (v i))) :=
      h ▸ Submodule.mem_top
    rcases hmem with ⟨T', hT', heq⟩
    exact (e.injective heq) ▸ hT'

/-- Over any field `K` of characteristic `0`, the nine explicit `NineWordGram` operators
`sl2ActionSymTwo K (wordPush K i)` span `End_K(Sym² V)` and form a `9`-element basis. -/
theorem span_sl2ActionSymTwo_wordPush_eq_top (K : Type*) [Field K] [CharZero K] :
    Submodule.span K (Set.range fun i => sl2ActionSymTwo K (wordPush K i)) = ⊤ :=
  (span_sl2ActionSymTwo_iff_span_adMat (wordPush K)).mpr (span_adMat_wordPush_eq_top K)

/-- Explicit `9`-element basis of `End_K(Sym² K²)` given by `sl2ActionSymTwo K (wordPush K i)`. -/
def symTwoWordPushBasis (K : Type*) [Field K] [CharZero K] :
    Module.Basis (Fin 9) K (Module.End K (symSubmodule K 2)) :=
  (wordPushBasisM3 K).map (symTwoEndEquivM3 K).symm.toLinearEquiv

end SymTwoAdjointBridge

/-! ### 4.4 Bundled `BrauerTemperleyLiebSchurWeylPackage` -/

/-- Bundled package uniting `BrauerInvolution`, `TemperleyLiebThree`, `TemperleyLiebAction`,
`ShearModule`, `AdjointSL2`, `AdjointAbsoluteIrreducibility`, and `NineWordGram` over a field `K`
of characteristic `0`. -/
structure BrauerTemperleyLiebSchurWeylPackage (K : Type*) [Field K] [CharZero K] where
  /-- Explicit equivalence between the two `V^{⊗ 3}` models. -/
  cubeEquiv : (Fin 2 × Fin 2 × Fin 2 → K) ≃ₗ[K] ((Fin 3 → Bool) → K)
  /-- `SL₂`-equivariant isomorphism `Sym² K² ≃ K³` (`Ad(SL₂)`). -/
  symTwoAdjoint : symSubmodule K 2 ≃ₗ[K] (Fin 3 → K)
  /-- Intertwining of `sl2ActionSymTwo` with `adMat`. -/
  symTwo_intertwines : ∀ (g : SpecialLinearGroup (Fin 2) K) (f : symSubmodule K 2),
    symTwoAdjoint (sl2ActionSymTwo K g f) = adMat g *ᵥ symTwoAdjoint f
  /-- `Λ² K²` is fixed pointwise by `sl2Action K 2`. -/
  altTwo_trivial : ∀ (g : SpecialLinearGroup (Fin 2) K) (f : (Fin 2 → Bool) → K),
    TemperleyLiebAction.sl2Action K 2 g (cupCapOp K 2 ⟨0, by decide⟩ f) =
      cupCapOp K 2 ⟨0, by decide⟩ f
  /-- Exact trace identity on `Sym² K²`: `tr(sl2ActionSymTwo g) = (tr g)² - 1`. -/
  trace_symTwo : ∀ g : SpecialLinearGroup (Fin 2) K,
    LinearMap.trace K (symSubmodule K 2) (sl2ActionSymTwo K g) = sqTr g - 1
  /-- Absolute irreducibility of `Sym² K²` as an `SL₂(K)`-module. -/
  symTwo_irreducible : ∀ W : Submodule K (symSubmodule K 2),
    (∀ g : SpecialLinearGroup (Fin 2) K, ∀ f ∈ W, sl2ActionSymTwo K g f ∈ W) → W = ⊥ ∨ W = ⊤
  /-- The nine `NineWordGram` operators span `End_K(Sym² K²)`. -/
  symTwo_nineWord_span :
    Submodule.span K (Set.range fun i => sl2ActionSymTwo K (wordPush K i)) = ⊤
  /-- Every adjacent triple `i + 2 < n` in `TL_n(2)` satisfies the quarter-braid identity
  `p_i * p_{i+1} * p_i = (1/4) • p_i` and vanishing 3-strand alternator. -/
  adjacent_quarter_braid : ∀ {n i : ℕ} (hi : i + 2 < n),
    letI : Invertible (2 : K) := invertibleOfNonzero (by norm_num)
    letI : Invertible (4 : K) := invertibleFourOfTwo
    adjAntisym K n ⟨i, by omega⟩ * adjAntisym K n ⟨i + 1, by omega⟩ *
        adjAntisym K n ⟨i, by omega⟩ =
      ⅟(4 : K) • adjAntisym K n ⟨i, by omega⟩ ∧
    ∑ σ : Equiv.Perm (Fin 3),
      (Equiv.Perm.sign σ : ℤ) • ((adjacentTL3 K hi).permHom σ :
        Module.End K ((Fin n → Bool) → K)) = 0
  /-- Uniqueness of the `1/2` split: `a + d' = 1` and `4 * (a * d') = 1` force `a = d' = 1/2`. -/
  halfSplit_unique : ∀ a d' : K, a + d' = 1 → 4 * (a * d') = 1 → a = (2 : K)⁻¹ ∧ d' = (2 : K)⁻¹
  /-- Jones–Wenzl dimension, partial trace, and quantum trace on `n` strands. -/
  jonesWenzl_invariants : ∀ n : ℕ,
    Module.finrank K (LinearMap.range (jonesWenzl K n)) = n + 1 ∧
      LinearMap.trace K ((Fin n → Bool) → K) (jonesWenzl K n) = (n + 1 : K) ∧
      partialTraceLast K n (jonesWenzl K (n + 1)) =
        (algebraMap ℚ K ((n + 2 : ℚ) / (n + 1 : ℚ))) • jonesWenzl K n
  /-- `n = 1` tensor space carries the canonical `SL₂(ℤ)` shear pair. -/
  tensorOneShear : ShearPair K ((Fin 1 → Bool) → K)

/-- Canonical `BrauerTemperleyLiebSchurWeylPackage` over any field `K` of characteristic `0`. -/
def BrauerTemperleyLiebSchurWeylPackage.ofCharZero (K : Type*) [Field K] [CharZero K] :
    BrauerTemperleyLiebSchurWeylPackage K where
  cubeEquiv := tensorCubeEquiv K
  symTwoAdjoint := symTwoToAdjointEquiv K
  symTwo_intertwines := symTwoToAdjointEquiv_sl2Action K
  altTwo_trivial := sl2Action_cupCapOp_two_invariant K
  trace_symTwo g := by rw [trace_sl2ActionSymTwo, trace_adMat_eq_sqTr_sub_one]
  symTwo_irreducible _ hW := symTwo_sl2_invariant_eq_bot_or_top (by norm_num : (2 : K) ≠ 0) hW
  symTwo_nineWord_span := span_sl2ActionSymTwo_wordPush_eq_top K
  adjacent_quarter_braid hi := by
    let : Invertible (2 : K) := invertibleOfNonzero (by norm_num)
    let : Invertible (4 : K) := invertibleFourOfTwo
    exact ⟨(adjAntisym_quarter_braid K hi).1, adjacentTL3_alternator_sum_eq_zero K hi⟩
  halfSplit_unique a d' hadd hmul := by
    let : Invertible (2 : K) := invertibleOfNonzero (by norm_num)
    have h := eq_half_of_add_eq_one_of_four_mul_eq_one hadd hmul
    simpa [invOf_eq_inv] using h
  jonesWenzl_invariants n :=
    ⟨finrank_range_jonesWenzl K n, trace_jonesWenzl K n, partialTraceLast_jonesWenzl K n⟩
  tensorOneShear := tensorOneShearPair K

end BrauerTemperleyLiebSchurWeyl

/-!
## Section 5: Master Unifying Assembly and Flagship Cross-Leaf Theorems

Combines all four packages (`AdjointBurnsideGramPackage`, `IrreducibleSurfaceCharacterPackage`,
`SL2ShearMatchTorsionPackage`, `BrauerTemperleyLiebSchurWeylPackage`) into the master structure
`AdjointSL2TraceTemperleyLiebMasterAssembly` uniting all fifteen leaves in `ExoticS4.Lib.Algebra`,
together with canonical constructors and flagship cross-leaf theorems.
-/

section MasterAssembly

open ExoticS4.AdjointSL2
open ExoticS4.AdjointAbsoluteIrreducibility
open ExoticS4.AdjointBurnside
open ExoticS4.IrreduciblePairNormalForm
open ExoticS4.SurfaceTraceIdentities
open ExoticS4.PantsCharacterAlgebra
open ExoticS4.ShearModule
open ExoticS4.MatchTorsion
open ExoticS4.TraceRing
open ExoticS4.TraceFormRadical
open ExoticS4.NineWordGram
open ExoticS4.BrauerInvolution
open ExoticS4.TemperleyLiebThree
open ExoticS4.TemperleyLiebAction

/-- Explicit canonical irreducible normalized pair `(diag(2, 2⁻¹), !![1, 1; 1, 2])` in `SL₂(K)`
over any field `K` of characteristic `0`. -/
def canonicalIrreduciblePair (K : Type*) [Field K] [CharZero K] :
    IrreducibleSurfaceCharacterPackage K := by
  let lam : Kˣ := Units.mk0 (2 : K) (by norm_num)
  have hδ : IsUnit ((lam : K) - ((lam⁻¹ : Kˣ) : K)) := by
    apply isUnit_iff_ne_zero.mpr
    change (2 : K) - (2 : K)⁻¹ ≠ 0
    have h2 : (2 : K) ≠ 0 := by norm_num
    intro h
    have hmul : (2 : K) * ((2 : K) - (2 : K)⁻¹) = 0 := by rw [h, mul_zero]
    rw [mul_sub, mul_inv_cancel₀ h2] at hmul
    norm_num at hmul
  let M₂ : SpecialLinearGroup (Fin 2) K :=
    ⟨!![1, 1; 1, 2], by simp [Matrix.det_fin_two]; norm_num⟩
  have hb : IsUnit ((M₂ : Matrix (Fin 2) (Fin 2) K) 0 1) := by
    simp [M₂]
  have htr₁ : IsUnit (tr (diagSL lam)) := by
    apply isUnit_iff_ne_zero.mpr
    unfold tr
    rw [trace_diagSL]
    change (2 : K) + (2 : K)⁻¹ ≠ 0
    have h2 : (2 : K) ≠ 0 := by norm_num
    intro h
    have hmul : (2 : K) * ((2 : K) + (2 : K)⁻¹) = 0 := by rw [h, mul_zero]
    rw [mul_add, mul_inv_cancel₀ h2] at hmul
    norm_num at hmul
  have htr₂ : IsUnit (tr M₂) := by
    apply isUnit_iff_ne_zero.mpr
    simp [tr, M₂, Matrix.trace_fin_two]
    norm_num
  have htr₁₂ : IsUnit (tr (diagSL lam * M₂)) := by
    apply isUnit_iff_ne_zero.mpr
    unfold tr
    rw [trace_diagSL_mul]
    have h2 : (2 : K) ≠ 0 := by norm_num
    change (2 : K) * 1 + (2 : K)⁻¹ * 2 ≠ 0
    rw [mul_one, inv_mul_cancel₀ h2]
    norm_num
  exact IrreducibleSurfaceCharacterPackage.mkCanonical
    (isUnit_iff_ne_zero.mpr (by norm_num : (2 : K) ≠ 0)) lam hδ M₂ hb htr₁ htr₂ htr₁₂

/-- **Master bundled assembly** uniting all fifteen pure-Lib algebra leaves over a field `K` of
characteristic `0`. -/
structure AdjointSL2TraceTemperleyLiebMasterAssembly (K : Type*) [Field K] [CharZero K] where
  /-- Package 1: Adjoint `SL₂`, absolute irreducibility, Burnside, trace-form, Gram, nine-word. -/
  adjointGram : AdjointBurnsideGramPackage K
  /-- Package 2: Irreducible normal form, surface trace identities, pants algebra, trace ring. -/
  surfaceChar : IrreducibleSurfaceCharacterPackage K
  /-- Package 3: `SL₂(ℤ)` shear module and `MatchTorsion` polygon monodromies on `V = K²`. -/
  shearMatch : SL2ShearMatchTorsionPackage K ((Fin 1 → Bool) → K)
  /-- Package 4: Brauer involution, `TL₃(2)`, `TL_n(2)` Schur–Weyl, and `Sym² V ≃ Ad(SL₂)`. -/
  temperleyLieb : BrauerTemperleyLiebSchurWeylPackage K

/-- Canonical parameter-free master assembly over **any** field `K` of characteristic `0`. -/
def AdjointSL2TraceTemperleyLiebMasterAssembly.canonicalCharZero
    (K : Type*) [Field K] [CharZero K] :
    AdjointSL2TraceTemperleyLiebMasterAssembly K where
  adjointGram := AdjointBurnsideGramPackage.ofCharZero K
  surfaceChar := canonicalIrreduciblePair K
  shearMatch := SL2ShearMatchTorsionPackage.ofShearPair (tensorOneShearPair K)
    (isUnit_iff_ne_zero.mpr (by norm_num : (2 : K) ≠ 0))
  temperleyLieb := BrauerTemperleyLiebSchurWeylPackage.ofCharZero K

/-- **Flagship Theorem 1 (15-Leaf Characteristic-Zero Synthesis)**:
over any field `K` of characteristic `0`, all fifteen leaves of `ExoticS4.Lib.Algebra` lock
together into one coherent algebraic structure:
1. The nine explicit `NineWordGram` words `wordPush K` have nonvanishing Gram determinant, span
   both `M₃(K)` (via `adMat`) and `End_K(Sym² K²)` (via `sl2ActionSymTwo`), enforce `c = ±1`
   rigidity, and obstruct belt-unipotent eigenline stabilization;
2. `Sym² K²` is `SL₂(K)`-equivariantly isomorphic to `K³` (`Ad(SL₂)`) and is absolutely
   irreducible, while `Λ² K²` is trivial and `tr(sl2ActionSymTwo g) = (tr g)² - 1`;
3. The squared-trace subalgebra of `wordPush K` equals its adjoint-trace subalgebra, and the
   `SL₂` trace ring is integral over it;
4. The canonical irreducible normalized pair has trivial `PGL₂`-stabilizer, unit evaluated
   `PantsCharacterAlgebra` discriminant `4 u v w`, and Galois norm matching the pair-of-pants
   reducible factorization;
5. The `n = 1` Temperley–Lieb space carries a `ShearPair` whose four `MatchTorsion` polygon
   monodromies act by `-1` while having `adMat = 1`, and whose `U` and `matchSL 2` shears (and
   their squares) have trivial common fixed space, with slope commutator trace `2 + d⁴`;
6. Every adjacent triple in `TL_n(2)` satisfies the quarter-braid identity `p_i p_{i+1} p_i =
   (1/4) • p_i`, vanishing 3-strand alternator, unique `1/2` split, and Jones–Wenzl quantum trace
   `tr(p_n) = n + 1`. -/
theorem flagship_charZero_fifteen_leaf_unification (K : Type*) [Field K] [CharZero K] :
    let A := AdjointSL2TraceTemperleyLiebMasterAssembly.canonicalCharZero K
    -- (1) Nine-word Gram spanning & rigidity on both `M₃(K)` and `End_K(Sym² K²)`
    ((Matrix.of fun i j => (wordPush K i * wordPush K j).val.trace ^ 2 - 1).det ≠ 0 ∧
      Submodule.span K (Set.range fun i => adMat (wordPush K i)) = ⊤ ∧
      Submodule.span K (Set.range fun i => sl2ActionSymTwo K (wordPush K i)) = ⊤) ∧
    -- (2) `Sym² K² ≃ Ad(SL₂)` intertwining & trace law, plus triviality of `Λ² K²`
    (∀ g : SpecialLinearGroup (Fin 2) K,
      (∀ f : symSubmodule K 2,
        symTwoToAdjointEquiv K (sl2ActionSymTwo K g f) = adMat g *ᵥ symTwoToAdjointEquiv K f) ∧
      LinearMap.trace K (symSubmodule K 2) (sl2ActionSymTwo K g) = sqTr g - 1) ∧
    -- (3) Equality of squared-trace and adjoint-trace algebras + integrality of `traceRing`
    (squareTraceAlgebra (K := K) (sl2TraceFamily (wordPush K)) =
        adjointTraceAlgebra K (wordPush K) ∧
      Algebra.IsIntegral (squareTraceAlgebra (K := K) (sl2TraceFamily (wordPush K)))
        (traceRing (K := K) (sl2TraceFamily (wordPush K)))) ∧
    -- (4) Irreducible normal form: unit pants discriminant & Galois norm = reducible factorization
    (IsUnit (sl2SqPantsEval (diagSL A.surfaceChar.lam) A.surfaceChar.M₂
        (Algebra.discr (MvPolynomial (Fin 3) K)
          (pantsInvariantsBasis A.surfaceChar.two_isUnit.isRegular))) ∧
      pgl2PantsEval (diagSL A.surfaceChar.lam) A.surfaceChar.M₂
          (pantsReducibleElem K * deckInvolution (pantsReducibleElem K)) =
        (tr (diagSL A.surfaceChar.lam * A.surfaceChar.M₂ *
            (diagSL A.surfaceChar.lam)⁻¹ * A.surfaceChar.M₂⁻¹) - 2) *
          (sqTr (diagSL A.surfaceChar.lam) + sqTr A.surfaceChar.M₂ +
            sqTr (diagSL A.surfaceChar.lam * A.surfaceChar.M₂) +
            tripleTr (diagSL A.surfaceChar.lam) A.surfaceChar.M₂ - 4)) ∧
    -- (5) `ShearPair` × `MatchTorsion` `-1` monodromies, trivial adjoints, & slope commutator law
    ((A.shearMatch.shear.sl2Action A.shearMatch.two_isUnit poly0Monodromy).toLinearMap = -1 ∧
      adMat poly0Monodromy = 1 ∧
      LinearMap.ker (A.shearMatch.shear.U ^ 2 - 1) ⊓
        LinearMap.ker (A.shearMatch.shear.slopeShear 1 1 ^ 2 - 1) = ⊥ ∧
      ∀ p₁ q₁ p₂ q₂ : ℤ,
        tr (slopeShearMatrix p₁ q₁ * slopeShearMatrix p₂ q₂ *
            (slopeShearMatrix p₁ q₁)⁻¹ * (slopeShearMatrix p₂ q₂)⁻¹) =
          2 + (p₁ * q₂ - q₁ * p₂) ^ 4) ∧
    -- (6) `TL_n(2)` quarter-braid, alternator vanishing, `1/2`-split uniqueness, & JW trace
    ((∀ {n i : ℕ} (hi : i + 2 < n),
        letI : Invertible (2 : K) := invertibleOfNonzero (by norm_num)
        letI : Invertible (4 : K) := invertibleFourOfTwo
        adjAntisym K n ⟨i, by omega⟩ * adjAntisym K n ⟨i + 1, by omega⟩ *
            adjAntisym K n ⟨i, by omega⟩ =
          ⅟(4 : K) • adjAntisym K n ⟨i, by omega⟩) ∧
      (∀ n : ℕ, LinearMap.trace K ((Fin n → Bool) → K) (jonesWenzl K n) = (n + 1 : K))) := by
  intro A
  refine ⟨⟨A.adjointGram.sqTraceGram_det_ne_zero, A.adjointGram.span_eq_top,
      A.temperleyLieb.symTwo_nineWord_span⟩,
    fun g => ⟨A.temperleyLieb.symTwo_intertwines g, A.temperleyLieb.trace_symTwo g⟩,
    ⟨squareTraceAlgebra_eq_adjointTraceAlgebra (wordPush K),
      sl2_traceRing_isIntegral (wordPush K)⟩,
    ⟨A.surfaceChar.discr_isUnit, A.surfaceChar.norm_eq_reducible_factor⟩,
    ⟨A.shearMatch.polyMonodromies_act_neg_one.1, A.shearMatch.polyMonodromies_adMat_one.1,
      A.shearMatch.fixedSpace_U_matchTwo_bot.2, tr_commutator_slopeShearMatrix⟩,
    ⟨fun hi => (A.temperleyLieb.adjacent_quarter_braid hi).1,
      fun n => (A.temperleyLieb.jonesWenzl_invariants n).2.1⟩⟩

/-- **Flagship Theorem 2 (Algebraically Closed Burnside–Gram–`Sym²`–TraceRing Rigidity)**:
over an algebraically closed field `K` with `2 ≠ 0`, if `ρ : G →* SL₂(K)` acts irreducibly on
`Sym² K² = symSubmodule K 2`, then:
1. There exist nine words `v : Fin 9 → G` whose `adMat` images span `M₃(K)`, whose
   `sl2ActionSymTwo` operators span `End_K(Sym² K²)`, and whose squared-trace Gram determinant is
   nonzero;
2. Any `c ∈ SL₂(K)` preserving the nine squared traces satisfies `adMat c = 1` and `c = ±1`;
3. Those nine words cannot all stabilize the belt unipotent eigenline;
4. Every prime ideal of the adjoint-trace algebra `K[tr(Ad (ρ g))]` lifts to a prime ideal of the
   `SL₂` trace ring `K[tr(ρ g)]`. -/
theorem flagship_algClosed_burnside_gram_symTwo_rigidity
    {K : Type*} [Field K] [IsAlgClosed K] (h2 : (2 : K) ≠ 0) {G : Type*} [Group G]
    (ρ : G →* SpecialLinearGroup (Fin 2) K)
    (hirrSym : ∀ W : Submodule K (symSubmodule K 2),
      (∀ g : G, ∀ f ∈ W, sl2ActionSymTwo K (ρ g) f ∈ W) → W = ⊥ ∨ W = ⊤) :
    (∃ v : Fin 9 → G,
      Submodule.span K (Set.range fun i => adMat (ρ (v i))) = ⊤ ∧
      Submodule.span K (Set.range fun i => sl2ActionSymTwo K (ρ (v i))) = ⊤ ∧
      (Matrix.of fun i j => (ρ (v i) * ρ (v j)).val.trace ^ 2 - 1).det ≠ 0 ∧
      (∀ c : SpecialLinearGroup (Fin 2) K,
        (∀ i : Fin 9, (c * ρ (v i)).val.trace ^ 2 = (ρ (v i)).val.trace ^ 2) →
        adMat c = 1 ∧ (c = 1 ∨ c = -1)) ∧
      ((∀ i : Fin 9,
        (ρ (v i) * beltUnipotent).val.trace ^ 2 = (ρ (v i)).val.trace ^ 2 ∧
        (ρ (v i) * beltUnipotent⁻¹).val.trace ^ 2 = (ρ (v i)).val.trace ^ 2) → False)) ∧
    (∀ (p : Ideal (adjointTraceAlgebra K ρ)), [p.IsPrime] →
      ∃ Q : Ideal (traceRing (K := K) (sl2TraceFamily ρ)), Q.IsPrime ∧
        Q.under (squareTraceAlgebra (K := K) (sl2TraceFamily ρ)) =
          p.comap (Subalgebra.equivOfEq _ _
            (squareTraceAlgebra_eq_adjointTraceAlgebra ρ)).toRingHom) := by
  have hirr : ∀ W : Submodule K (Fin 3 → K),
      (∀ g : G, ∀ x ∈ W, adMat (ρ g) *ᵥ x ∈ W) → W = ⊥ ∨ W = ⊤ := by
    intro W hW
    let W₀ : Submodule K (symSubmodule K 2) := W.comap (symTwoToAdjointEquiv K).toLinearMap
    have hW₀ : ∀ g : G, ∀ f ∈ W₀, sl2ActionSymTwo K (ρ g) f ∈ W₀ := by
      intro g f hf
      change symTwoToAdjointEquiv K (sl2ActionSymTwo K (ρ g) f) ∈ W
      rw [symTwoToAdjointEquiv_sl2Action]
      exact hW g (symTwoToAdjointEquiv K f) hf
    rcases hirrSym W₀ hW₀ with hbot | htop
    · left
      rw [Submodule.eq_bot_iff]
      intro x hx
      have hmem : (symTwoToAdjointEquiv K).symm x ∈ W₀ := by
        change symTwoToAdjointEquiv K ((symTwoToAdjointEquiv K).symm x) ∈ W
        simpa using hx
      rw [hbot, Submodule.mem_bot] at hmem
      have hx0 := congrArg (symTwoToAdjointEquiv K) hmem
      simpa using hx0
    · right
      rw [eq_top_iff]
      intro x _
      have hmem : (symTwoToAdjointEquiv K).symm x ∈ W₀ := htop ▸ Submodule.mem_top
      change symTwoToAdjointEquiv K ((symTwoToAdjointEquiv K).symm x) ∈ W at hmem
      simpa using hmem
  constructor
  · obtain ⟨v, hspan, hdet⟩ := exists_nine_gram_det_ne_zero_of_irreducible ρ hirr
    refine ⟨v, hspan, (span_sl2ActionSymTwo_iff_span_adMat (fun i => ρ (v i))).mpr hspan, hdet,
      fun c htr => ⟨adMat_eq_one_of_gram_sqTrace hdet htr,
        eq_one_or_neg_one_of_gram_sqTrace hdet htr⟩,
      not_forall_belt_sqTrace_eq_of_gram_det_ne_zero h2 hdet⟩
  · intro p hp
    exact exists_prime_liesOver_adjointTraceAlgebra ρ p

/-- **Flagship Theorem 3 (Shear–Match–Surface–Pants–TL Synthesis, `2 ≠ 0`)**:
links slope-determinant invertibility in `ShearModule`, commutator trace `2 + d⁴` in
`SurfaceTraceIdentities`, Galois norm evaluation in `PantsCharacterAlgebra`, `MatchTorsion`
`-1` polygon monodromies with trivial adjoint images, and `Sym² V ≃ Ad(SL₂)` in
`TemperleyLiebAction`. -/
theorem flagship_shear_commutator_pants_tl_synthesis {K : Type*} [Field K] (h2 : (2 : K) ≠ 0)
    {M : Type*} [AddCommGroup M] [Module K M] (S : ShearPair K M)
    (p₁ q₁ p₂ q₂ : ℤ) (hdet : ((p₁ * q₂ - q₁ * p₂ : ℤ) : K) ≠ 0) :
    let T₁ := SpecialLinearGroup.map (Int.castRingHom K) (slopeShearMatrix p₁ q₁)
    let T₂ := SpecialLinearGroup.map (Int.castRingHom K) (slopeShearMatrix p₂ q₂)
    -- (1) Commutator trace differs from `2` iff slope determinant is nonzero
    tr (T₁ * T₂ * T₁⁻¹ * T₂⁻¹) ≠ 2 ∧
    -- (2) Both slope shears and their squares have trivial common fixed space on `M`
    LinearMap.ker (S.slopeShear p₁ q₁ - 1) ⊓ LinearMap.ker (S.slopeShear p₂ q₂ - 1) = ⊥ ∧
    LinearMap.ker (S.slopeShear p₁ q₁ ^ 2 - 1) ⊓ LinearMap.ker (S.slopeShear p₂ q₂ ^ 2 - 1) = ⊥ ∧
    -- (3) Galois norm of `pantsReducibleElem K` evaluates to the pair-of-pants factor at `(T₁, T₂)`
    pgl2PantsEval T₁ T₂ (pantsReducibleElem K * deckInvolution (pantsReducibleElem K)) =
      (tr (T₁ * T₂ * T₁⁻¹ * T₂⁻¹) - 2) *
        (sqTr T₁ + sqTr T₂ + sqTr (T₁ * T₂) + tripleTr T₁ T₂ - 4) ∧
    -- (4) All four `MatchTorsion` monodromies act as `-1` on `M` yet as `+1` on `Sym² K²`
    ((S.sl2Action (isUnit_iff_ne_zero.mpr h2) poly0Monodromy).toLinearMap = -1 ∧
      sl2ActionSymTwo K (SpecialLinearGroup.map (Int.castRingHom K) poly0Monodromy) = 1) := by
  intro T₁ T₂
  have hu2 : IsUnit (2 : K) := isUnit_iff_ne_zero.mpr h2
  have hudet : IsUnit ((p₁ * q₂ - q₁ * p₂ : ℤ) : K) := isUnit_iff_ne_zero.mpr hdet
  refine ⟨(tr_commutator_slopeShear_ne_two_iff (K := K) p₁ q₁ p₂ q₂).mpr hdet,
    fixedSpace_inf_eq_bot_of_isUnit_det S hu2 p₁ q₁ p₂ q₂ hudet,
    fixedSpace_sq_inf_eq_bot_of_isUnit_det S hu2 p₁ q₁ p₂ q₂ hudet,
    pgl2PantsEval_reducibleElem_mul_deck hu2.isRegular T₁ T₂,
    (sl2Action_polyMonodromies S hu2).1, ?_⟩
  apply (symTwoEndEquivM3 K).injective
  rw [symTwoEndEquivM3_sl2ActionSymTwo, map_one, ← adMat_map,
    adMat_polyMonodromies_eq_one.1, Matrix.map_one _ (map_zero _) (map_one _)]

end MasterAssembly

end ExoticS4.Algebra.AdjointSL2TraceTemperleyLiebAssembly
