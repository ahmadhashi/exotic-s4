/-
Paper X §§3.4–3.5 & §5.1 (lines 1507–1590 and 2044–2222): unified mod-41 residue pin-slice
model, curve slicing over exact finite constant fields, common-open finite free trace charts,
Dedekind affine place-to-point counting, usable and large-order meridian point counting,
Stepanov–Bombieri auxiliary interpolation, deck-group twist transfer and Frobenius Galois
descent, and reduced-pin external pole exclusion and Laurent-series integrality assembly.
-/
module

public import ExoticS4.Paper.Characters.PinResidueTraces
public import ExoticS4.Paper.Characters.PinResidueModel
public import ExoticS4.Paper.Characters.PinSlice
public import ExoticS4.Paper.Characters.PinTraceCharts
public import ExoticS4.Paper.Characters.PinSliceModel
public import ExoticS4.Paper.Characters.PinAffinePlaces
public import ExoticS4.Paper.Characters.PinCurveCount
public import ExoticS4.Paper.Characters.PinLargeOrderCount
public import ExoticS4.Paper.Characters.BombieriAuxiliary
public import ExoticS4.Paper.Characters.BombieriTwists
public import ExoticS4.Paper.Characters.BombieriDescent
public import ExoticS4.Paper.Characters.ReducedPoint
public import ExoticS4.Paper.Characters.ExternalPoles
public import ExoticS4.Paper.Characters.ExternalIntegrality
import Mathlib.RingTheory.Localization.Submodule
import Mathlib.RingTheory.DedekindDomain.Basic
import Mathlib.Tactic

/-!
# Pin-Slice External Integrality & Bombieri Curve-Count Assembly (Paper X §§3.4–3.5, §5.1)

This Paper-layer assembly unifies fourteen `ExoticS4.Paper.Characters` leaf modules into four
thematic mathematical packages and a top-level master assembly:

1. **Section 1 — Mod-41 Residue Pin Algebra, Curve Slicing & Normalized Trace Charts
   (`NormalizedPinSlicePackage`):** unifies `PinResidueTraces` (`pinZoneTraceSq`,
   `pinResidueTraceSq`, `transcendental_pinResidueTraceSq`), `PinResidueModel`
   (`pinResidueAlgebra`, `pinResidueScalar`, `pinResidueMatrix`, `pinResidueEigenvalue`,
   `pinResidueOpenFactor`, `transcendental_pinResidueAlgebra_traces`), `PinSlice`
   (`exists_pin_slice`), `PinTraceCharts` (`PinTraceChart`, `exists_pin_trace_charts`), and
   `PinSliceModel` (`isDomain_pinSlice_baseChange`, `pinSliceModel`,
   `exists_normalized_pin_slice`). Establishes functoriality and sign invariance of pin residue
   traces, unit preservation under arbitrary specializations, chart-to-fiber rank bounds, and
   construction of the full normalized Dedekind pin-slice package over its exact finite constant
   field with geometric integrality on both the normalized chart and its common principal open.

2. **Section 2 — Affine Places, Usable Mod-41 Point Counting & Large-Order Meridian Exclusion
   (`PinSliceCountingPackage`):** unifies `PinAffinePlaces` (`exists_affine_evaluation`,
   `card_regular_places_le_points`, `isDedekindDomain_affine_baseChange`,
   `exists_affine_boundary`, `card_places_le_affine_points_add_boundary`,
   `exists_uniform_affine_boundary`), `PinCurveCount` (`card_nongenerating_mod41_le`,
   `card_pin_trace_fiber_le_finrank`, `card_usable_pin_points`), and `PinLargeOrderCount`
   (`card_divisors_pow_four_le`, `shortSplitTraceSquares`, `card_shortSplitTraceSquares_le`,
   `mem_shortSplitTraceSquares_of_order_sq_le`, `card_pin_points_failing_large_order`). Bridges
   trace charts directly to finite fiber bounds, translates rational-place lower bounds across
   uniform affine boundaries into affine-point lower bounds, and proves the combined usable plus
   large-order meridian point count (`≥ q / 4 + 1` surviving points over sufficiently large
   characteristic-41 test fields).

3. **Section 3 — Bombieri Auxiliary Function, Twist Counting & Frobenius Galois Descent
   (`BombieriCurveCountPackage`):** unifies `BombieriAuxiliary` (`exists_auxiliary`,
   `card_rational_places_le`), `BombieriTwists` (`twistCount`, `fixedCosetCount`,
   `sum_twistCount_subgroup`, `sum_twistCount`, `lower_fixedCosetCount`), and `BombieriDescent`
   (`rational_restrict_of_invariant`, `descend_invariant_places`,
   `exists_action_of_frobenius_lift`, `descend_frobenius_places`). Develops class-function and
   subgroup properties of `twistCount` and `fixedCosetCount`, descends invariant and Frobenius-lift
   places to uniform Stepanov–Bombieri upper bounds governed by the geometric genus, synthesizes
   all three Bombieri leaves into a Frobenius-twist lower bound on `fixedCosetCount`, and bridges
   that lower bound across `PinAffinePlaces` to affine point lower bounds.

4. **Section 4 — Reduced Pin Points, External Pole Exclusion & External Integrality
   (`ExternalIntegralityPackage`):** unifies `ReducedPoint` (`exists_pin_point`,
   `no_unit_low_coefficient`), `ExternalPoles` (`integralSeries`, `integralSeries_injective`,
   `external_low_coeff_zero`), and `ExternalIntegrality` (`external_integral_series`,
   `PinSeriesReading`, `PinSeriesReading.mem_of_neg`). Establishes the full Laurent-coefficient
   API of `integralSeries`, proves uniqueness and principal-part vanishing for every element of
   `ExternalAlgebra B R`, proves that the constant term of every external integral series reduces
   modulo the valuation ideal to the exact universal pin point `π z`, and bundles shared valuation
   setups and principal-part ideal containment for `PinSeriesReading`.

5. **Section 5 — Master Assembly (`PinSliceExternalIntegralityBombieriMaster`):** unites all four
   packages and all fourteen leaf modules into four flagship section master theorems and one
   top-level capstone theorem.
-/

@[expose] public noncomputable section

open Matrix Polynomial Finset TauCeti AlgebraicGeometry IntermediateField
open scoped MatrixGroups BigOperators TensorProduct PowerSeries LaurentSeries nonZeroDivisors

namespace ExoticS4.Paper.Characters.PinSliceExternalIntegralityBombieriAssembly

local notation "SL₂" => Matrix.SpecialLinearGroup (Fin 2)

local instance : Fact (Nat.Prime 41) := ⟨by decide⟩

/-! ### 1. Mod-41 Residue Pin Algebra, Curve Slicing & Normalized Trace Charts -/

section Mod41PinSliceSection

open ExoticS4.Characters ExoticS4.Characters.Marking

section ResidueTracesAPI

variable {A B : Type*} [CommRing A] [CommRing B]

/-- Explicit coordinate evaluation of the six zone squared traces `pinZoneTraceSq free common`:
indices `0, 3` read the free-pair squared traces of bars `0, 1`, while `(1, 2)` and `(4, 5)` each
duplicate the common link/companion squared trace of bars `0, 1`. -/
theorem pinZoneTraceSq_coords (free common : Fin 2 → A) :
    pinZoneTraceSq free common 0 = free 0 ^ 2 ∧
    pinZoneTraceSq free common 1 = common 0 ^ 2 ∧
    pinZoneTraceSq free common 2 = common 0 ^ 2 ∧
    pinZoneTraceSq free common 3 = free 1 ^ 2 ∧
    pinZoneTraceSq free common 4 = common 1 ^ 2 ∧
    pinZoneTraceSq free common 5 = common 1 ^ 2 := by
  simp [pinZoneTraceSq]

/-- On bar `0` and bar `1`, the link and companion zone trace entries coincide because they read
the same glued matrix. -/
theorem pinZoneTraceSq_link_eq_companion (free common : Fin 2 → A) :
    pinZoneTraceSq free common 1 = pinZoneTraceSq free common 2 ∧
    pinZoneTraceSq free common 4 = pinZoneTraceSq free common 5 := by
  simp [pinZoneTraceSq]

/-- Functoriality of `pinZoneTraceSq` under any ring homomorphism `φ : A →+* B`. -/
theorem map_pinZoneTraceSq (φ : A →+* B) (free common : Fin 2 → A) (i : Fin 6) :
    φ (pinZoneTraceSq free common i) =
      pinZoneTraceSq (fun j ↦ φ (free j)) (fun j ↦ φ (common j)) i := by
  fin_cases i <;> simp [pinZoneTraceSq]

/-- Left-branch evaluation of `pinResidueTraceSq` recovers the six zone squared traces. -/
@[simp]
theorem pinResidueTraceSq_inl {ι : Type*} (free common : Fin 2 → A)
    (meridian : Fin 4 → SL₂ A) (cycle : ι → Fin 4) (power : ι → ℤ) (i : Fin 6) :
    pinResidueTraceSq free common meridian cycle power (Sum.inl i) =
      pinZoneTraceSq free common i :=
  rfl

/-- Right-branch evaluation of `pinResidueTraceSq` yields the squared trace of the prescribed
meridian power `meridian (cycle i) ^ power i`. -/
@[simp]
theorem pinResidueTraceSq_inr {ι : Type*} (free common : Fin 2 → A)
    (meridian : Fin 4 → SL₂ A) (cycle : ι → Fin 4) (power : ι → ℤ) (i : ι) :
    pinResidueTraceSq free common meridian cycle power (Sum.inr i) =
      SL2.tr (meridian (cycle i) ^ power i) ^ 2 :=
  rfl

/-- Mapping a matrix in `SL₂ A` via a ring homomorphism `φ : A →+* B` commutes with `SL2.tr`. -/
theorem map_SL2_tr (φ : A →+* B) (g : SL₂ A) :
    φ (SL2.tr g) = SL2.tr (SpecialLinearGroup.map φ g) := by
  simp only [SL2.tr, Matrix.trace, Fin.sum_univ_two, map_add]
  rfl

/-- Functoriality of `pinResidueTraceSq` under any ring homomorphism `φ : A →+* B`: mapping the
residue trace list agrees with applying `pinResidueTraceSq` to the pushed-forward scalars and
`SL₂`-mapped meridian matrices. -/
theorem map_pinResidueTraceSq {ι : Type*} (φ : A →+* B) (free common : Fin 2 → A)
    (meridian : Fin 4 → SL₂ A) (cycle : ι → Fin 4) (power : ι → ℤ) (i : Fin 6 ⊕ ι) :
    φ (pinResidueTraceSq free common meridian cycle power i) =
      pinResidueTraceSq (fun j ↦ φ (free j)) (fun j ↦ φ (common j))
        (fun j ↦ SpecialLinearGroup.map φ (meridian j)) cycle power i := by
  cases i with
  | inl j => exact map_pinZoneTraceSq φ free common j
  | inr j =>
    simp only [pinResidueTraceSq_inr, map_pow, map_SL2_tr, map_zpow]

/-- In `SL₂ A`, the trace of a negative integer power equals the trace of the corresponding
positive power (`tr (g ^ (-n)) = tr (g ^ n)`). -/
theorem tr_zpow_neg (g : SL₂ A) (n : ℤ) : SL2.tr (g ^ (-n)) = SL2.tr (g ^ n) := by
  rw [_root_.zpow_neg, SL2.tr_inv]

/-- Flipping the signs of any cycle-edge exponents leaves `pinResidueTraceSq` invariant. -/
theorem pinResidueTraceSq_neg_power {ι : Type*} (free common : Fin 2 → A)
    (meridian : Fin 4 → SL₂ A) (cycle : ι → Fin 4) (power : ι → ℤ) (i : Fin 6 ⊕ ι) :
    pinResidueTraceSq free common meridian cycle (fun j ↦ -power j) i =
      pinResidueTraceSq free common meridian cycle power i := by
  cases i with
  | inl _ => rfl
  | inr j => simp only [pinResidueTraceSq_inr, tr_zpow_neg]

/-- When a matrix `g ∈ SL₂ A` has trace equal to `z + z⁻¹` for a unit `z : Aˣ`, its squared trace
equals `2 + z² + (z²)⁻¹`. -/
theorem tr_sq_eq_two_add_sq_add_inv_sq {g : SL₂ A} {z : Aˣ}
    (htr : SL2.tr g = (z : A) + (↑z⁻¹ : A)) :
    SL2.tr g ^ 2 = 2 + (↑(z ^ 2) : A) + (↑((z ^ 2)⁻¹) : A) := by
  rw [htr]
  have hz : (z : A) * (↑z⁻¹ : A) = 1 := z.val_inv
  simp only [Units.val_pow_eq_pow_val, ← inv_pow]
  linear_combination 2 * hz

/-- Transcendence of the six zone squared traces alone follows from transcendence of `free` and
`common`. -/
theorem transcendental_pinZoneTraceSq {k : Type*} [Field k] [Algebra k A]
    {free common : Fin 2 → A}
    (hfree : ∀ i, Transcendental k (free i)) (hcommon : ∀ i, Transcendental k (common i)) :
    ∀ i : Fin 6, Transcendental k (pinZoneTraceSq free common i) := by
  intro i
  fin_cases i <;> first
    | exact (hfree _).pow (by decide)
    | exact (hcommon _).pow (by decide)

end ResidueTracesAPI

section ResidueModelAPI

variable {K : Type*} [Field K] [Algebra (ZMod 41) K] {r n : ℕ}
variable (scalar : Fin r → K) (matrix : Fin n → SL₂ K)
  (eigenvalue : Fin 4 → Kˣ) (openFactor : Kˣ)

/-- Coercion of `pinResidueScalar` back to `K` recovers `scalar i`. -/
@[simp]
theorem pinResidueScalar_coe (i : Fin r) :
    (pinResidueScalar scalar matrix eigenvalue openFactor i : K) = scalar i :=
  rfl

/-- Coercion of `pinResidueMatrix` entries back to `K` recovers the entries of `matrix i`. -/
@[simp]
theorem pinResidueMatrix_coe_entry (i : Fin n) (a b : Fin 2) :
    (((pinResidueMatrix scalar matrix eigenvalue openFactor i).val a b :
      pinResidueAlgebra scalar matrix eigenvalue openFactor) : K) = (matrix i).val a b :=
  rfl

/-- Coercion of `SL2.tr (pinResidueMatrix ... i)` back to `K` equals `SL2.tr (matrix i)`. -/
@[simp]
theorem pinResidueMatrix_tr_coe (i : Fin n) :
    ((SL2.tr (pinResidueMatrix scalar matrix eigenvalue openFactor i) :
      pinResidueAlgebra scalar matrix eigenvalue openFactor) : K) =
      SL2.tr (matrix i) := by
  simp only [SL2.tr, Matrix.trace, Fin.sum_univ_two]
  rfl

/-- Coercion of `pinResidueEigenvalue` back to `K` recovers `eigenvalue i`. -/
@[simp]
theorem pinResidueEigenvalue_coe (i : Fin 4) :
    ((pinResidueEigenvalue scalar matrix eigenvalue openFactor i :
      pinResidueAlgebra scalar matrix eigenvalue openFactor) : K) = (eigenvalue i : K) :=
  rfl

/-- Coercion of the inverse of `pinResidueEigenvalue` back to `K` recovers `(eigenvalue i)⁻¹`. -/
@[simp]
theorem pinResidueEigenvalue_inv_coe (i : Fin 4) :
    (((pinResidueEigenvalue scalar matrix eigenvalue openFactor i)⁻¹ :
      (pinResidueAlgebra scalar matrix eigenvalue openFactor)ˣ) : K) =
      ((eigenvalue i)⁻¹ : Kˣ).val :=
  rfl

/-- Coercion of `pinResidueOpenFactor` back to `K` recovers `openFactor`. -/
@[simp]
theorem pinResidueOpenFactor_coe :
    ((pinResidueOpenFactor scalar matrix eigenvalue openFactor :
      pinResidueAlgebra scalar matrix eigenvalue openFactor) : K) = (openFactor : K) :=
  rfl

/-- Under any ring homomorphism into a commutative ring, the specialized open factor is a unit. -/
theorem pinResidueOpenFactor_map_isUnit {E : Type*} [CommRing E]
    (φ : pinResidueAlgebra scalar matrix eigenvalue openFactor →+* E) :
    IsUnit (φ (pinResidueOpenFactor scalar matrix eigenvalue openFactor)) :=
  (pinResidueOpenFactor scalar matrix eigenvalue openFactor).isUnit.map φ

/-- Under any ring homomorphism into a nontrivial ring, the open factor specializes to a nonzero
element. -/
theorem pinResidueOpenFactor_map_ne_zero {E : Type*} [CommRing E] [Nontrivial E]
    (φ : pinResidueAlgebra scalar matrix eigenvalue openFactor →+* E) :
    φ (pinResidueOpenFactor scalar matrix eigenvalue openFactor) ≠ 0 :=
  (pinResidueOpenFactor_map_isUnit scalar matrix eigenvalue openFactor φ).ne_zero

/-- Under any ring homomorphism into a commutative ring, each of the four shared-meridian
eigenvalues specializes to a unit. -/
theorem pinResidueEigenvalue_map_isUnit {E : Type*} [CommRing E]
    (φ : pinResidueAlgebra scalar matrix eigenvalue openFactor →+* E) (i : Fin 4) :
    IsUnit (φ (pinResidueEigenvalue scalar matrix eigenvalue openFactor i)) :=
  (pinResidueEigenvalue scalar matrix eigenvalue openFactor i).isUnit.map φ

/-- The unit specialization of `pinResidueEigenvalue` under a ring homomorphism `φ`. -/
def specializedEigenvalue {E : Type*} [CommRing E]
    (φ : pinResidueAlgebra scalar matrix eigenvalue openFactor →+* E) (i : Fin 4) : Eˣ :=
  Units.map φ.toMonoidHom (pinResidueEigenvalue scalar matrix eigenvalue openFactor i)

/-- The underlying ring element of `specializedEigenvalue` is `φ` evaluated on the model
eigenvalue. -/
@[simp]
theorem specializedEigenvalue_val {E : Type*} [CommRing E]
    (φ : pinResidueAlgebra scalar matrix eigenvalue openFactor →+* E) (i : Fin 4) :
    (specializedEigenvalue scalar matrix eigenvalue openFactor φ i : E) =
      φ (pinResidueEigenvalue scalar matrix eigenvalue openFactor i) :=
  rfl

/-- If a generator matrix `matrix m` in `SL₂ K` has split trace `eigenvalue i + (eigenvalue i)⁻¹`,
then the exact same identity holds in `pinResidueAlgebra` and survives every specialization
`φ : pinResidueAlgebra →+* E`. -/
theorem pinResidueMatrix_tr_eq_eigenvalue_add_inv {E : Type*} [CommRing E]
    (φ : pinResidueAlgebra scalar matrix eigenvalue openFactor →+* E)
    {m : Fin n} {i : Fin 4}
    (hsplit : SL2.tr (matrix m) = (eigenvalue i : K) + ((eigenvalue i)⁻¹ : Kˣ).val) :
    SL2.tr (SpecialLinearGroup.map φ
      (pinResidueMatrix scalar matrix eigenvalue openFactor m)) =
      (specializedEigenvalue scalar matrix eigenvalue openFactor φ i : E) +
      ((specializedEigenvalue scalar matrix eigenvalue openFactor φ i)⁻¹ : Eˣ).val := by
  have hA : SL2.tr (pinResidueMatrix scalar matrix eigenvalue openFactor m) =
      (pinResidueEigenvalue scalar matrix eigenvalue openFactor i :
        pinResidueAlgebra scalar matrix eigenvalue openFactor) +
      ((pinResidueEigenvalue scalar matrix eigenvalue openFactor i)⁻¹ :
        (pinResidueAlgebra scalar matrix eigenvalue openFactor)ˣ).val := by
    apply Subtype.ext
    change ((SL2.tr (pinResidueMatrix scalar matrix eigenvalue openFactor m) :
        pinResidueAlgebra scalar matrix eigenvalue openFactor) : K) =
      ((pinResidueEigenvalue scalar matrix eigenvalue openFactor i :
        pinResidueAlgebra scalar matrix eigenvalue openFactor) : K) +
      (((pinResidueEigenvalue scalar matrix eigenvalue openFactor i)⁻¹ :
        (pinResidueAlgebra scalar matrix eigenvalue openFactor)ˣ) : K)
    rw [pinResidueMatrix_tr_coe, pinResidueEigenvalue_coe, pinResidueEigenvalue_inv_coe]
    exact hsplit
  rw [← map_SL2_tr, hA, map_add]
  rfl

/-- `pinResidueAlgebra` has characteristic `41`. -/
theorem pinResidueAlgebra_charP :
    CharP (pinResidueAlgebra scalar matrix eigenvalue openFactor) 41 :=
  charP_of_injective_algebraMap
    (algebraMap (ZMod 41) (pinResidueAlgebra scalar matrix eigenvalue openFactor)).injective 41

end ResidueModelAPI

section TraceChartsAndSliceModelAPI

/-- On a `PinTraceChart B s f`, if `f` is transcendental over `B` then `chart.coordinate` is
transcendental over `B`. -/
theorem pinTraceChart_coordinate_transcendental {B A : Type*} [Field B] [CommRing A] [Algebra B A]
    {s f : A} (chart : PinTraceChart B s f) (hf : Transcendental B f) :
    Transcendental B chart.coordinate := by
  intro halg
  exact hf (chart.coordinate_eq ▸ halg.algHom chart.ring.val)

/-- Evaluating a point `x : Localization.Away s →ₐ[B] E` on `chart.coordinate` (pushed into the
localization) equals evaluating `x` on `algebraMap A (Localization.Away s) f`. -/
theorem pinTraceChart_eval_coordinate_eq {B A E : Type*} [Field B] [CommRing A] [Algebra B A]
    [Field E] [Algebra B E] {s f : A} (chart : PinTraceChart B s f)
    (x : Localization.Away s →ₐ[B] E) :
    x (IsScalarTower.toAlgHom B A (Localization.Away s) (chart.ring.val chart.coordinate)) =
      x (algebraMap A (Localization.Away s) f) := by
  rw [IsScalarTower.toAlgHom_apply, Subalgebra.coe_val, chart.coordinate_eq]

/-- The rank of a `PinTraceChart B s f` over `B[X]`. -/
def pinTraceChartRank {B A : Type*} [Field B] [CommRing A] [Algebra B A]
    {s f : A} (chart : PinTraceChart B s f) : ℕ :=
  letI : Algebra B[X] chart.ring :=
    (aeval chart.coordinate : B[X] →ₐ[B] chart.ring).toRingHom.toAlgebra
  Module.finrank B[X] chart.ring

open scoped Classical in
/-- **Cross-leaf bridge (`PinTraceCharts` + `PinCurveCount`):**
a `PinTraceChart B s f` bounds the cardinality of every trace fiber on the common principal open
`D(s)` over any field extension `E / B` by `pinTraceChartRank chart`. -/
theorem pinTraceChart_card_fiber_le_rank.{u₁, u₂, u₃}
    {B : Type u₁} {A : Type u₂} {E : Type u₃} [Field B] [CommRing A] [Algebra B A]
    [Field E] [Algebra B E] {s f : A} (chart : PinTraceChart.{u₁, u₂, u₃} B s f)
    (pts : Finset (Localization.Away s →ₐ[B] E)) (a : E) :
    (pts.filter fun x ↦ x (algebraMap A (Localization.Away s) f) = a).card ≤
      pinTraceChartRank chart := by
  let : Algebra B[X] chart.ring :=
    (aeval chart.coordinate : B[X] →ₐ[B] chart.ring).toRingHom.toAlgebra
  have : IsScalarTower B B[X] chart.ring :=
    IsScalarTower.of_algebraMap_eq fun b ↦
      ((aeval chart.coordinate : B[X] →ₐ[B] chart.ring).commutes b).symm
  have : Module.Finite B[X] chart.ring := chart.finite_free.1
  have : Module.Free B[X] chart.ring := chart.finite_free.2
  let restr : (Localization.Away s →ₐ[B] E) → (chart.ring →ₐ[B] E) :=
    fun x ↦ x.comp ((IsScalarTower.toAlgHom B A (Localization.Away s)).comp chart.ring.val)
  have hrestr : Function.Injective restr := chart.restrict_injective
  let fib := pts.filter fun x ↦ x (algebraMap A (Localization.Away s) f) = a
  have hcard_eq : fib.card = (fib.image restr).card :=
    (Finset.card_image_of_injective fib hrestr).symm
  have hsub : fib.image restr ⊆
      (pts.image restr).filter fun y ↦ y (algebraMap B[X] chart.ring X) = a := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem restr (Finset.mem_filter.mp hx).1, ?_⟩
    have hX : algebraMap B[X] chart.ring X = chart.coordinate := aeval_X chart.coordinate
    rw [hX]
    change x (IsScalarTower.toAlgHom B A (Localization.Away s)
      (chart.ring.val chart.coordinate)) = a
    rw [pinTraceChart_eval_coordinate_eq]
    exact (Finset.mem_filter.mp hx).2
  rw [hcard_eq]
  exact (Finset.card_le_card hsub).trans (card_pin_trace_fiber_le_finrank (pts.image restr) a)

/-- On a `PinTraceChart B s f`, for any finite `B`-algebra field `E`, any finite set of `E`-points
of `Localization.Away s` has cardinality at most `Fintype.card E * pinTraceChartRank chart`. -/
theorem pinTraceChart_card_points_le_card_mul_rank.{u₁, u₂, u₃}
    {B : Type u₁} {A : Type u₂} {E : Type u₃} [Field B] [CommRing A]
    [Algebra B A] [Field E] [Fintype E] [Algebra B E] {s f : A}
    (chart : PinTraceChart.{u₁, u₂, u₃} B s f) (pts : Finset (Localization.Away s →ₐ[B] E)) :
    pts.card ≤ Fintype.card E * pinTraceChartRank chart := by
  classical
  have hpart : pts.card =
      ∑ a : E, (pts.filter fun x ↦ x (algebraMap A (Localization.Away s) f) = a).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun x ↦ x (algebraMap A (Localization.Away s) f))
      (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
  rw [hpart]
  calc
    ∑ a : E, (pts.filter fun x ↦ x (algebraMap A (Localization.Away s) f) = a).card
        ≤ ∑ _a : E, pinTraceChartRank chart :=
      Finset.sum_le_sum fun a _ ↦ pinTraceChart_card_fiber_le_rank chart pts a
    _ = Fintype.card E * pinTraceChartRank chart := by simp

/-- For a nonzero element `s` of a commutative ring `C` with fraction field `F`, the localization
`Localization.Away s` injects as a `B`-algebra into `F`. -/
theorem localization_away_injective_fractionField {B C F : Type*} [Field B] [CommRing C]
    [Algebra B C] [Field F] [Algebra B F] [Algebra C F]
    [IsScalarTower B C F] [IsFractionRing C F] {s : C} (hs : s ≠ 0) :
    ∃ ι : Localization.Away s →ₐ[B] F, Function.Injective ι ∧
      ∀ c : C, ι (algebraMap C (Localization.Away s) c) = algebraMap C F c := by
  have hsF : IsUnit (algebraMap C F s) := IsUnit.mk0 (algebraMap C F s) fun h0 ↦
    hs (IsFractionRing.injective C F (h0.trans (map_zero _).symm))
  let φ : Localization.Away s →+* F := IsLocalization.Away.lift s hsF
  let ι : Localization.Away s →ₐ[B] F :=
    { φ with
      commutes' := fun b ↦ by
        change φ (algebraMap B (Localization.Away s) b) = algebraMap B F b
        rw [IsScalarTower.algebraMap_apply B C (Localization.Away s),
          IsLocalization.Away.lift_eq s hsF, ← IsScalarTower.algebraMap_apply B C F] }
  have hφ : ∀ c : C, φ (algebraMap C (Localization.Away s) c) = algebraMap C F c :=
    IsLocalization.Away.lift_eq s hsF
  refine ⟨ι, ?_, hφ⟩
  intro x y hxy
  obtain ⟨⟨a, u⟩, hx⟩ := IsLocalization.surj (Submonoid.powers s) x
  obtain ⟨⟨b, v⟩, hy⟩ := IsLocalization.surj (Submonoid.powers s) y
  have hfx : φ x * algebraMap C F u = algebraMap C F a := by
    have := congrArg φ hx
    simpa only [map_mul, hφ] using this
  have hfy : φ y * algebraMap C F v = algebraMap C F b := by
    have := congrArg φ hy
    simpa only [map_mul, hφ] using this
  have heqF : algebraMap C F (a * v) = algebraMap C F (b * u) := by
    rw [map_mul, map_mul, ← hfx, ← hfy]
    change φ x * algebraMap C F u * algebraMap C F v = φ y * algebraMap C F v * algebraMap C F u
    have hxy' : φ x = φ y := hxy
    rw [hxy']
    ring
  have heqC : a * (v : C) = b * (u : C) := IsFractionRing.injective C F heqF
  have hu : IsUnit (algebraMap C (Localization.Away s) u) :=
    IsLocalization.map_units (Localization.Away s) u
  have hv : IsUnit (algebraMap C (Localization.Away s) v) :=
    IsLocalization.map_units (Localization.Away s) v
  have hmul : x * algebraMap C (Localization.Away s) (u * v) =
      y * algebraMap C (Localization.Away s) (u * v) := by
    calc
      x * algebraMap C (Localization.Away s) (u * v)
          = (x * algebraMap C (Localization.Away s) u) * algebraMap C (Localization.Away s) v := by
        rw [map_mul, mul_assoc]
      _ = algebraMap C (Localization.Away s) (a * v) := by rw [hx, map_mul]
      _ = algebraMap C (Localization.Away s) (b * u) := by rw [heqC]
      _ = (y * algebraMap C (Localization.Away s) v) * algebraMap C (Localization.Away s) u := by
        rw [hy, map_mul]
      _ = y * algebraMap C (Localization.Away s) (u * v) := by
        rw [map_mul]; ring
  have huv : IsUnit (algebraMap C (Localization.Away s) (u * v)) := by
    rw [map_mul]
    exact hu.mul hv
  exact huv.mul_left_inj.mp hmul

/-- **Base-change integrality on the common principal open (`PinSliceModel` + `PinTraceCharts`):**
if `C` is a coordinate ring of a geometrically integral function field `F / B` (`B` finite,
`IsIntegrallyClosedIn B F`, `IsFractionRing C F`) and `s ∈ C` is nonzero, then both `C ⊗[B] E`
and `(Localization.Away s) ⊗[B] E` are integral domains for every field extension `E / B`. -/
theorem isDomain_localization_pinSlice_baseChange {B C F E : Type*} [Field B] [Finite B]
    [CommRing C] [Algebra B C] [Field F] [Algebra B F] [Algebra C F]
    [IsScalarTower B C F] [IsFractionRing C F] [Field E] [Algebra B E]
    (hF : IsFunctionField B F) (hex : IsIntegrallyClosedIn B F) {s : C} (hs : s ≠ 0) :
    IsDomain (C ⊗[B] E) ∧ IsDomain (Localization.Away s ⊗[B] E) := by
  obtain ⟨ι, hι, _⟩ := localization_away_injective_fractionField (B := B) (F := F) hs
  exact ⟨isDomain_pinSlice_baseChange hF hex (IsScalarTower.toAlgHom B C F)
      (IsFractionRing.injective C F),
    isDomain_pinSlice_baseChange hF hex ι hι⟩

/-- For any nonzero `s` in a finite-type Dedekind `B`-algebra `C`, the common principal open
`Localization.Away s` is again a finite-type Dedekind `B`-algebra. -/
theorem localization_away_dedekind_finiteType {B C : Type*} [Field B] [CommRing C]
    [IsDedekindDomain C] [Algebra B C] [Algebra.FiniteType B C] {s : C} (hs : s ≠ 0) :
    IsDedekindDomain (Localization.Away s) ∧ Algebra.FiniteType B (Localization.Away s) := by
  have hsub : Submonoid.powers s ≤ nonZeroDivisors C := by
    rintro x ⟨m, rfl⟩
    exact mem_nonZeroDivisors_of_ne_zero (pow_ne_zero m hs)
  have : IsDomain (Localization.Away s) :=
    IsLocalization.isDomain_of_le_nonZeroDivisors (Localization.Away s) hsub
  have hded : IsDedekindDomain (Localization.Away s) :=
    IsLocalization.isDedekindDomain C hsub (Localization.Away s)
  have htop : Algebra.adjoin C ({IsLocalization.Away.invSelf (S := Localization.Away s) s} :
      Set (Localization.Away s)) = ⊤ := by
    apply top_unique
    intro z _
    obtain ⟨⟨a, u⟩, hz⟩ := IsLocalization.surj (Submonoid.powers s) z
    obtain ⟨n, hn⟩ := u.property
    have hinv : IsLocalization.Away.invSelf (S := Localization.Away s) s *
        algebraMap C (Localization.Away s) s = 1 := by
      rw [mul_comm]
      exact IsLocalization.Away.mul_invSelf (S := Localization.Away s) s
    have hpow : (IsLocalization.Away.invSelf (S := Localization.Away s) s) ^ n *
        algebraMap C (Localization.Away s) (s ^ n) = 1 := by
      rw [map_pow, ← mul_pow, hinv, one_pow]
    have hzeq : z = algebraMap C (Localization.Away s) a *
        (IsLocalization.Away.invSelf (S := Localization.Away s) s) ^ n := by
      calc
        z = z * 1 := (mul_one z).symm
        _ = z * ((IsLocalization.Away.invSelf (S := Localization.Away s) s) ^ n *
              algebraMap C (Localization.Away s) (s ^ n)) := by rw [hpow]
        _ = (z * algebraMap C (Localization.Away s) (u : C)) *
              (IsLocalization.Away.invSelf (S := Localization.Away s) s) ^ n := by
          rw [← hn]; ring
        _ = algebraMap C (Localization.Away s) a *
              (IsLocalization.Away.invSelf (S := Localization.Away s) s) ^ n := by rw [hz]
    rw [hzeq]
    exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ a)
      (Subalgebra.pow_mem _ (Algebra.subset_adjoin (Set.mem_singleton _)) n)
  have hftC : Algebra.FiniteType C (Localization.Away s) :=
    ⟨⟨{IsLocalization.Away.invSelf (S := Localization.Away s) s}, by simpa using htop⟩⟩
  have hftB : Algebra.FiniteType B (Localization.Away s) :=
    Algebra.FiniteType.trans (R := B) (S := C) (A := Localization.Away s) ‹_› hftC
  exact ⟨hded, hftB⟩

/-- Bundled mod-41 generic residue realization data (Paper X l.1507–1545): carries the field `K`
over `ZMod 41`, scalar coordinates, generator `SL₂` matrices, four shared-meridian eigenvalues,
the principal open factor, the zone and cycle index selections, and transcendence hypotheses. -/
structure PinResidueModelData (K : Type*) [Field K] [Algebra (ZMod 41) K] where
  /-- Number of scalar coordinates retained in the residue model. -/
  numScalars : ℕ
  /-- Number of `SL₂` generator matrices retained in the residue model. -/
  numMatrices : ℕ
  /-- Index type for the prescribed cycle-edge traces. -/
  cycleIdx : Type*
  /-- Finiteness of the cycle-edge index type. -/
  [cycleFinite : Finite cycleIdx]
  /-- Selected scalar coordinates in `K`. -/
  scalar : Fin numScalars → K
  /-- Selected `SL₂(K)` generator matrices. -/
  matrix : Fin numMatrices → SL₂ K
  /-- The four shared-meridian eigenvalues as units of `K`. -/
  eigenvalue : Fin 4 → Kˣ
  /-- The principal open regularity/face-open factor as a unit of `K`. -/
  openFactor : Kˣ
  /-- Indices of the two free-pair zone traces. -/
  freeIdx : Fin 2 → Fin numScalars
  /-- Indices of the two common link/companion zone traces. -/
  commonIdx : Fin 2 → Fin numScalars
  /-- Indices of the four shared meridian matrices. -/
  meridianIdx : Fin 4 → Fin numMatrices
  /-- Meridian assignment for each cycle edge. -/
  cycle : cycleIdx → Fin 4
  /-- Nonzero exponent assigned to each cycle edge. -/
  power : cycleIdx → ℤ
  /-- Free-pair zone traces are transcendental over `𝔽_41`. -/
  free_transcendental : ∀ i, Transcendental (ZMod 41) (scalar (freeIdx i))
  /-- Common link/companion zone traces are transcendental over `𝔽_41`. -/
  common_transcendental : ∀ i, Transcendental (ZMod 41) (scalar (commonIdx i))
  /-- Shared meridian traces are transcendental over `𝔽_41`. -/
  meridian_transcendental : ∀ i, Transcendental (ZMod 41) (SL2.tr (matrix (meridianIdx i)))
  /-- All cycle-edge exponents are nonzero. -/
  power_ne_zero : ∀ i, power i ≠ 0

attribute [instance] PinResidueModelData.cycleFinite

namespace PinResidueModelData

variable {K : Type*} [Field K] [Algebra (ZMod 41) K] (M : PinResidueModelData K)

/-- The finite-type `ZMod 41`-subalgebra `pinResidueAlgebra` generated by `M`. -/
abbrev residueAlgebra : Subalgebra (ZMod 41) K :=
  pinResidueAlgebra M.scalar M.matrix M.eigenvalue M.openFactor

/-- The combined zone + cycle squared-trace list inside `M.residueAlgebra`. -/
def traceList : Fin 6 ⊕ M.cycleIdx → M.residueAlgebra :=
  pinResidueTraceSq
    (fun j ↦ pinResidueScalar M.scalar M.matrix M.eigenvalue M.openFactor (M.freeIdx j))
    (fun j ↦ pinResidueScalar M.scalar M.matrix M.eigenvalue M.openFactor (M.commonIdx j))
    (fun j ↦ pinResidueMatrix M.scalar M.matrix M.eigenvalue M.openFactor (M.meridianIdx j))
    M.cycle M.power

/-- Every entry in `M.traceList` is transcendental over `ZMod 41`
(`PinResidueModel.transcendental_pinResidueAlgebra_traces`). -/
theorem traceList_transcendental :
    ∀ i, Transcendental (ZMod 41) (M.traceList i) :=
  transcendental_pinResidueAlgebra_traces M.scalar M.matrix M.eigenvalue M.openFactor
    M.freeIdx M.commonIdx M.meridianIdx M.cycle M.power
    M.free_transcendental M.common_transcendental M.meridian_transcendental M.power_ne_zero

/-- The zone-trace sub-list (`Fin 6`) of `M.traceList`. -/
def zoneTraceList (i : Fin 6) : M.residueAlgebra :=
  M.traceList (Sum.inl i)

/-- Every zone trace in `M.zoneTraceList` is transcendental over `ZMod 41`. -/
theorem zoneTraceList_transcendental (i : Fin 6) :
    Transcendental (ZMod 41) (M.zoneTraceList i) :=
  M.traceList_transcendental (Sum.inl i)

/-- Every cycle-edge trace in `M.traceList` is transcendental over `ZMod 41`. -/
theorem cycleTraceList_transcendental (i : M.cycleIdx) :
    Transcendental (ZMod 41) (M.traceList (Sum.inr i)) :=
  M.traceList_transcendental (Sum.inr i)

/-- The mod-41 residue algebra `M.residueAlgebra` has a curve slice quotient (`PinSlice`) on
which every zone and cycle trace remains transcendental over `ZMod 41`. -/
theorem exists_curve_slice :
    ∃ (Q : Ideal M.residueAlgebra) (_ : Q.IsPrime)
      (j : (ZMod 41)[X] →ₐ[ZMod 41] M.residueAlgebra ⧸ Q),
      Function.Injective j ∧ j.Finite ∧
      ∀ i, Transcendental (ZMod 41) (Ideal.Quotient.mkₐ (ZMod 41) Q (M.traceList i)) :=
  exists_pin_slice M.traceList M.traceList_transcendental

end PinResidueModelData

/-- **Section 1 Bundled Package (`NormalizedPinSlicePackage`):**
unifies Leaves 1–5 (`PinResidueTraces`, `PinResidueModel`, `PinSlice`, `PinTraceCharts`,
`PinSliceModel`) for a mod-41 residue realization `M : PinResidueModelData K`, curve prime
`Q : Ideal M.residueAlgebra`, fraction field `F`, and normalized affine model `C` over the exact
finite constant field `algebraicClosure (ZMod 41) F`. Carries the finite injective
Noether-normalization map `j`, specialization `σ : A →ₐ[ZMod 41] C`, common principal open
`s ≠ 0`, and explicit `PinTraceChart`s for every zone and cycle trace. -/
structure NormalizedPinSlicePackage.{uK, uι, uF, uC, uE}
    {K : Type uK} [Field K] [Algebra (ZMod 41) K]
    (M : PinResidueModelData.{uK, uι} K) (Q : Ideal M.residueAlgebra) [Q.IsPrime]
    (F : Type uF) [Field F] [Algebra (ZMod 41) F] [Algebra (M.residueAlgebra ⧸ Q) F]
    [IsScalarTower (ZMod 41) (M.residueAlgebra ⧸ Q) F]
    [IsFractionRing (M.residueAlgebra ⧸ Q) F]
    (C : Type uC) [CommRing C] [IsDomain C] [Algebra (ZMod 41) C]
    [Algebra (algebraicClosure (ZMod 41) F) C] [Algebra C F]
    [IsScalarTower (algebraicClosure (ZMod 41) F) C F] where
  /-- Finite injective map `(ZMod 41)[X] →ₐ[ZMod 41] M.residueAlgebra ⧸ Q`. -/
  noetherMap : (ZMod 41)[X] →ₐ[ZMod 41] M.residueAlgebra ⧸ Q
  /-- Injectivity of `noetherMap`. -/
  noetherMap_injective : Function.Injective noetherMap
  /-- Finiteness of `noetherMap`. -/
  noetherMap_finite : noetherMap.Finite
  /-- Exact finite constant field of `F`. -/
  finite_constants : Finite (algebraicClosure (ZMod 41) F)
  /-- `F` is an algebraic function field over its exact constant field `B`. -/
  isFunctionField : IsFunctionField (algebraicClosure (ZMod 41) F) F
  /-- Exactness (relative integral closure) of the constant field `B`. -/
  exact_constants : IsIntegrallyClosedIn (algebraicClosure (ZMod 41) F) F
  /-- Finite-typeness of the normalized affine model `C` over `B`. -/
  model_finiteType : Algebra.FiniteType (algebraicClosure (ZMod 41) F) C
  /-- Fraction-field property of the normalized affine model `C`. -/
  model_isFractionRing : IsFractionRing C F
  /-- Normality (integral closedness) of the normalized affine model `C`. -/
  model_isIntegrallyClosed : IsIntegrallyClosed C
  /-- Specialization of the entire opened residue algebra into the normalized model `C`. -/
  specialize : M.residueAlgebra →ₐ[ZMod 41] C
  /-- Common principal open denominator `s ∈ C` on which all trace charts live. -/
  openDenom : C
  /-- Nonvanishing of `openDenom`. -/
  openDenom_ne_zero : openDenom ≠ 0
  /-- Every trace in `M.traceList` remains transcendental over the exact constant field `B`. -/
  trace_transcendental : ∀ i, Transcendental (algebraicClosure (ZMod 41) F)
    (specialize (M.traceList i))
  /-- Explicit finite free trace chart on `D(openDenom)` for every zone and cycle trace. -/
  traceChart : ∀ i, PinTraceChart.{uF, uC, uE} (algebraicClosure (ZMod 41) F)
    openDenom (specialize (M.traceList i))

namespace NormalizedPinSlicePackage

variable {K : Type*} [Field K] [Algebra (ZMod 41) K] {M : PinResidueModelData K}
variable {Q : Ideal M.residueAlgebra} [Q.IsPrime]
variable {F : Type*} [Field F] [Algebra (ZMod 41) F] [Algebra (M.residueAlgebra ⧸ Q) F]
  [IsScalarTower (ZMod 41) (M.residueAlgebra ⧸ Q) F] [IsFractionRing (M.residueAlgebra ⧸ Q) F]
variable {C : Type*} [CommRing C] [IsDomain C] [Algebra (ZMod 41) C]
  [Algebra (algebraicClosure (ZMod 41) F) C] [Algebra C F]
  [IsScalarTower (algebraicClosure (ZMod 41) F) C F]
/-- The exact finite constant field `B` of the sliced curve. -/
abbrev constField (_ : NormalizedPinSlicePackage M Q F C) : Type _ :=
  algebraicClosure (ZMod 41) F

/-- The common principal open `Localization.Away P.openDenom` of the normalized curve. -/
abbrev openRing (P : NormalizedPinSlicePackage M Q F C) : Type _ := Localization.Away P.openDenom

/-- The exact constant field `B` has characteristic `41`. -/
theorem constField_charP (P : NormalizedPinSlicePackage M Q F C) : CharP P.constField 41 :=
  charP_of_injective_algebraMap (algebraMap (ZMod 41) P.constField).injective 41

/-- For any field extension `E / P.constField`, the base-changed normalized model `C ⊗[B] E`
and common principal open `D(s) ⊗[B] E` are both integral domains (`PinSliceModel`). -/
theorem baseChange_isDomain (P : NormalizedPinSlicePackage M Q F C)
    (E : Type*) [Field E] [Algebra P.constField E] :
    IsDomain (C ⊗[P.constField] E) ∧
      IsDomain (P.openRing ⊗[P.constField] E) := by
  have : Finite P.constField := P.finite_constants
  have : IsFractionRing C F := P.model_isFractionRing
  exact isDomain_localization_pinSlice_baseChange P.isFunctionField P.exact_constants
    P.openDenom_ne_zero

/-- At every `E`-valued point `x : P.openRing →ₐ[P.constField] E` of the common open, the
pulled-back open factor from `PinResidueModel` is nonzero and all four shared-meridian
eigenvalues specialize to units of `E`. -/
theorem point_preserves_units (P : NormalizedPinSlicePackage M Q F C)
    {E : Type*} [Field E] [Algebra P.constField E]
    (x : P.openRing →ₐ[P.constField] E) :
    let ev : M.residueAlgebra →+* E :=
      x.toRingHom.comp ((algebraMap C P.openRing).comp P.specialize.toRingHom)
    ev (pinResidueOpenFactor M.scalar M.matrix M.eigenvalue M.openFactor) ≠ 0 ∧
      ∀ i : Fin 4,
        IsUnit (ev (pinResidueEigenvalue M.scalar M.matrix M.eigenvalue M.openFactor i)) :=
  ⟨pinResidueOpenFactor_map_ne_zero M.scalar M.matrix M.eigenvalue M.openFactor _,
   fun i ↦ pinResidueEigenvalue_map_isUnit M.scalar M.matrix M.eigenvalue M.openFactor _ i⟩

open scoped Classical in
/-- On any finite set of `E`-points of `P.openRing`, the fiber of every zone or cycle trace `i`
over any value `a : E` has cardinality at most `pinTraceChartRank (P.traceChart i)`. -/
theorem card_trace_fiber_le.{uK, uι, uF, uC, uE}
    {K : Type uK} [Field K] [Algebra (ZMod 41) K] {M : PinResidueModelData.{uK, uι} K}
    {Q : Ideal M.residueAlgebra} [Q.IsPrime]
    {F : Type uF} [Field F] [Algebra (ZMod 41) F] [Algebra (M.residueAlgebra ⧸ Q) F]
    [IsScalarTower (ZMod 41) (M.residueAlgebra ⧸ Q) F] [IsFractionRing (M.residueAlgebra ⧸ Q) F]
    {C : Type uC} [CommRing C] [IsDomain C] [Algebra (ZMod 41) C]
    [Algebra (algebraicClosure (ZMod 41) F) C] [Algebra C F]
    [IsScalarTower (algebraicClosure (ZMod 41) F) C F]
    (P : NormalizedPinSlicePackage.{uK, uι, uF, uC, uE} M Q F C)
    {E : Type uE} [Field E] [Algebra P.constField E]
    (pts : Finset (P.openRing →ₐ[P.constField] E)) (i : Fin 6 ⊕ M.cycleIdx) (a : E) :
    (pts.filter fun x ↦
      x (algebraMap C P.openRing (P.specialize (M.traceList i))) = a).card ≤
      pinTraceChartRank (P.traceChart i) :=
  pinTraceChart_card_fiber_le_rank (P.traceChart i) pts a

end NormalizedPinSlicePackage

/-- **Section 1 Flagship Existence Theorem (Leaves 1–5):**
every mod-41 residue realization `M : PinResidueModelData K` admits a prime curve slice `Q`, a
fraction field `F`, a normalized affine model `C`, and a complete `NormalizedPinSlicePackage`
uniting `PinResidueTraces`, `PinResidueModel`, `PinSlice`, `PinTraceCharts`, and
`PinSliceModel`. -/
theorem exists_normalizedPinSlicePackage.{uK, uι, uE}
    {K : Type uK} [Field K] [Algebra (ZMod 41) K]
    (M : PinResidueModelData.{uK, uι} K) :
    ∃ (Q : Ideal M.residueAlgebra) (_ : Q.IsPrime)
      (F : Type uK) (_ : Field F) (_ : Algebra (ZMod 41) F)
      (_ : Algebra (M.residueAlgebra ⧸ Q) F)
      (_ : IsScalarTower (ZMod 41) (M.residueAlgebra ⧸ Q) F)
      (_ : IsFractionRing (M.residueAlgebra ⧸ Q) F)
      (C : Type uK) (_ : CommRing C) (_ : IsDomain C) (_ : Algebra (ZMod 41) C)
      (_ : Algebra (algebraicClosure (ZMod 41) F) C) (_ : Algebra C F)
      (_ : IsScalarTower (algebraicClosure (ZMod 41) F) C F),
      Nonempty (NormalizedPinSlicePackage.{uK, uι, uK, uK, uE} M Q F C) := by
  obtain ⟨Q, hQ, j, hj_inj, hj_fin, hB, hF, hex, hCtype, hCfrac, hCnorm, σ, s, hs, htr, hcharts⟩ :=
    exists_normalized_pin_slice.{_, _, _, uE} (k := ZMod 41) M.traceList M.traceList_transcendental
  let charts := fun i ↦ Classical.choice (hcharts i)
  let F := FractionRing (M.residueAlgebra ⧸ Q)
  let B := algebraicClosure (ZMod 41) F
  let C := pinSliceModel (ZMod 41) F (algebraMap (M.residueAlgebra ⧸ Q) F (j X))
  let hCring : CommRing C := C.toCommRing
  have hCdom : @IsDomain C hCring.toSemiring :=
    Function.Injective.isDomain (f := C.toSubring.subtype) Subtype.val_injective
  let hCZ : @Algebra (ZMod 41) C _ hCring.toSemiring := (C.restrictScalars (ZMod 41)).algebra
  let hCB : @Algebra B C _ hCring.toSemiring := (C.restrictScalars B).algebra
  let hCF : @Algebra C F hCring.toCommSemiring _ := C.toSubring.subtype.toAlgebra
  have hCtower : @IsScalarTower B C F hCB.toSMul hCF.toSMul _ :=
    @IsScalarTower.of_algebraMap_eq B C F _ hCring.toCommSemiring _ hCB hCF _ fun _ ↦ rfl
  exact ⟨Q, hQ, F, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    C, hCring, hCdom, hCZ, hCB, hCF, hCtower, ⟨{
      noetherMap := j
      noetherMap_injective := hj_inj
      noetherMap_finite := hj_fin
      finite_constants := hB
      isFunctionField := hF
      exact_constants := hex
      model_finiteType := hCtype
      model_isFractionRing := hCfrac
      model_isIntegrallyClosed := hCnorm
      specialize := σ
      openDenom := s
      openDenom_ne_zero := hs
      trace_transcendental := htr
      traceChart := charts
    }⟩⟩

end TraceChartsAndSliceModelAPI

end Mod41PinSliceSection

/-! ### 2. Affine Places, Usable Mod-41 Point Counting & Large-Order Meridian Exclusion -/

section AffinePlacesAndPointCountingSection

open ExoticS4.Characters ExoticS4.Characters.Marking

section AffinePlacesBridge

/-- Translating a rational-place lower bound over a finite extension `E / k` across the uniform
affine boundary `B₀` yields an affine-point lower bound in the exact real-valued Hasse–Weil shape
consumed by `PinCurveCount.card_usable_pin_points`. -/
theorem affine_points_lower_bound_of_place_bound
    {k R E L : Type*} [Field k] [CommRing R] [Algebra k R]
    [Field E] [Fintype E] [Algebra k E] [Field L] [Algebra E L]
    (B₀ A C : ℕ) (S : Finset (Place E L))
    (hB : S.card ≤ Nat.card (R →ₐ[k] E) + B₀)
    (hplace : Fintype.card E ≤ S.card + A + C * Nat.sqrt (Fintype.card E)) :
    (Fintype.card E : ℝ) + 1 ≤
      (Nat.card (R →ₐ[k] E) : ℝ) + ((B₀ + A + 1 : ℕ) : ℝ) +
        (C : ℝ) * Real.sqrt (Fintype.card E) := by
  have hnat : Fintype.card E + 1 ≤
      Nat.card (R →ₐ[k] E) + (B₀ + A + 1) + C * Nat.sqrt (Fintype.card E) := by
    omega
  have hreal : (Fintype.card E : ℝ) + 1 ≤
      (Nat.card (R →ₐ[k] E) : ℝ) + ((B₀ + A + 1 : ℕ) : ℝ) +
        (C : ℝ) * (Nat.sqrt (Fintype.card E) : ℝ) := by
    exact_mod_cast hnat
  have hsq : (Nat.sqrt (Fintype.card E) : ℝ) ≤ Real.sqrt (Fintype.card E) :=
    Real.nat_sqrt_le_real_sqrt
  nlinarith [mul_le_mul_of_nonneg_left hsq (Nat.cast_nonneg (α := ℝ) C)]

variable {k R F : Type*} [Field k] [CommRing R] [IsDedekindDomain R] [Algebra k R]
  [Field F] [Algebra R F] [Algebra k F] [IsScalarTower k R F] [IsFractionRing R F]

/-- Two rational places regular on a Dedekind affine chart `R` that induce the same evaluation
homomorphism `R →ₐ[k] k` must coincide (`PinAffinePlaces.exists_affine_evaluation`). -/
theorem place_eq_of_affine_evaluation_eq {P₁ P₂ : Place k F}
    {p₁ p₂ : IsDedekindDomain.HeightOneSpectrum R} {f : R →ₐ[k] k}
    (hP₁ : P₁ = Place.ofPrime k F p₁) (hP₂ : P₂ = Place.ofPrime k F p₂)
    (hk₁ : RingHom.ker f = p₁.asIdeal) (hk₂ : RingHom.ker f = p₂.asIdeal) :
    P₁ = P₂ := by
  have hp : p₁ = p₂ := IsDedekindDomain.HeightOneSpectrum.ext (hk₁.symm.trans hk₂)
  rw [hP₁, hP₂, hp]

/-- Outside any affine boundary `T` of a Dedekind chart `R`, rational places inject into
`k`-rational affine points `R →ₐ[k] k`, so `S.card ≤ Nat.card (R →ₐ[k] k) + T.card`. -/
theorem card_places_le_points_add_boundary_card [Finite (R →ₐ[k] k)]
    (T S : Finset (Place k F)) (hS : ∀ P ∈ S, P.degree = 1)
    (hT : ∀ P ∉ T, ∀ r : R, algebraMap R F r ∈ P.integers) :
    S.card ≤ Nat.card (R →ₐ[k] k) + T.card := by
  classical
  have hgood : (S \ T).card ≤ Nat.card (R →ₐ[k] k) :=
    card_regular_places_le_points (S \ T)
      (fun P hP ↦ hS P (Finset.mem_sdiff.mp hP).1)
      (fun P hP ↦ hT P (Finset.mem_sdiff.mp hP).2)
  exact Finset.card_le_card_sdiff_add_card.trans (Nat.add_le_add_right hgood T.card)

/-- Both `E ⊗[k] R` and `R ⊗[k] E` are Dedekind domains after a finite separable constant
extension `E / k` whenever `E ⊗[k] R` is an integral domain (`PinAffinePlaces`). -/
theorem isDedekindDomain_baseChange_both {E : Type*} [Field E] [Algebra k E]
    [FiniteDimensional k E] [Algebra.IsSeparable k E] [IsDomain (E ⊗[k] R)] :
    IsDedekindDomain (E ⊗[k] R) ∧ IsDedekindDomain (R ⊗[k] E) := by
  have h1 : IsDedekindDomain (E ⊗[k] R) := isDedekindDomain_affine_baseChange
  let e := Algebra.TensorProduct.comm k E R
  have : IsDomain (R ⊗[k] E) := e.symm.toMulEquiv.isDomain _
  have : IsIntegrallyClosed (R ⊗[k] E) := IsIntegrallyClosed.of_equiv e.toRingEquiv
  have : Ring.DimensionLEOne (R ⊗[k] E) := Ring.DimensionLEOne.of_ringEquiv e.symm.toRingEquiv
  have : IsNoetherianRing (R ⊗[k] E) := isNoetherianRing_of_ringEquiv _ e.toRingEquiv
  exact ⟨h1, {}⟩

/-- Uniform affine-point lower bound over all finite extensions `E / k` of a finite constant field
`k` from a family of rational-place lower bounds on `FractionRing (E ⊗[k] R)`. -/
theorem exists_uniform_affine_point_lower_bound [Finite k] [Algebra.FiniteType k R]
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F) (A C N : ℕ)
    (hcount : ∀ (E : Type) [Field E] [Fintype E] [Algebra k E] [IsDomain (E ⊗[k] R)],
      N ≤ Fintype.card E →
      ∃ S : Finset (Place E (FractionRing (E ⊗[k] R))),
        (∀ P ∈ S, P.degree = 1) ∧
        Fintype.card E ≤ S.card + A + C * Nat.sqrt (Fintype.card E)) :
    ∃ B₀ : ℕ, ∀ (E : Type) [Field E] [Fintype E] [Algebra k E],
      (Fintype.card E : ℝ) + 1 ≤
        (Nat.card (R →ₐ[k] E) : ℝ) + (B₀ : ℝ) + (C : ℝ) * Real.sqrt (Fintype.card E) := by
  obtain ⟨B, hB⟩ := exists_uniform_affine_boundary.{0} (R := R) hF hex
  refine ⟨B + A + N + 1, fun E _ _ _ ↦ ?_⟩
  have hdomR : IsDomain (R ⊗[k] E) := isDomain_pinSlice_baseChange hF hex
    (IsScalarTower.toAlgHom k R F) (IsFractionRing.injective R F)
  have : IsDomain (E ⊗[k] R) := (Algebra.TensorProduct.comm k E R).toMulEquiv.isDomain _
  by_cases hN : N ≤ Fintype.card E
  · obtain ⟨S, hS, hplace⟩ := hcount E hN
    have hBS := hB E S hS
    have hbound := affine_points_lower_bound_of_place_bound (R := R) B A C S hBS hplace
    have hNle : ((B + A + 1 : ℕ) : ℝ) ≤ ((B + A + N + 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : B + A + 1 ≤ B + A + N + 1)
    linarith
  · have hle : (Fintype.card E : ℝ) ≤ (N : ℝ) := by exact_mod_cast (le_of_not_ge hN)
    have hN1 : (N : ℝ) + 1 ≤ ((B + A + N + 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : N + 1 ≤ B + A + N + 1)
    have hnonneg : (0 : ℝ) ≤ (Nat.card (R →ₐ[k] E) : ℝ) + (C : ℝ) * Real.sqrt (Fintype.card E) := by
      positivity
    linarith

end AffinePlacesBridge

section Mod41SubfieldAndLargeOrder

/-- In any finite field `E` of characteristic `41`, the cardinality of `E` is at least `41`. -/
theorem card_ge_41_of_charP_41 {E : Type*} [Field E] [Fintype E] [CharP E 41] :
    41 ≤ Fintype.card E := by
  obtain ⟨n, -, hn⟩ := FiniteField.card E 41
  have hpos : 1 ≤ (n : ℕ) := n.prop
  calc
    41 = 41 ^ 1 := (pow_one 41).symm
    _ ≤ 41 ^ (n : ℕ) := Nat.pow_le_pow_right (by decide) hpos
    _ = Fintype.card E := hn.symm

open scoped Classical in
/-- Complement of `card_nongenerating_mod41_le`: in any characteristic-41 finite field `E`,
at least `|E| - 2√|E|` elements generate `E` as a subfield. -/
theorem card_generating_mod41_ge {E : Type*} [Field E] [Fintype E] [CharP E 41] :
    (Fintype.card E : ℝ) - 2 * Real.sqrt (Fintype.card E) ≤
      ((Finset.univ.filter fun a : E ↦ Subfield.closure {a} = ⊤).card : ℝ) := by
  have hpart : ((Finset.univ.filter fun a : E ↦ Subfield.closure {a} = ⊤).card : ℝ) +
      ((Finset.univ.filter fun a : E ↦ Subfield.closure {a} ≠ ⊤).card : ℝ) = Fintype.card E := by
    exact_mod_cast Finset.card_filter_add_card_filter_not (s := Finset.univ)
      (fun a : E ↦ Subfield.closure {a} = ⊤)
  have hng := card_nongenerating_mod41_le (E := E)
  linarith

/-- Every finite field `E` of characteristic `41` contains a primitive generating element `a`
with `Subfield.closure {a} = ⊤` (since `q ≥ 41 > 4` implies `q - 2√q > 0`). -/
theorem exists_generating_element_mod41 {E : Type*} [Field E] [Finite E] [CharP E 41] :
    ∃ a : E, Subfield.closure {a} = ⊤ := by
  classical
  let : Fintype E := Fintype.ofFinite E
  have h41 : (41 : ℝ) ≤ Fintype.card E := by exact_mod_cast card_ge_41_of_charP_41 (E := E)
  have hsq : 2 * Real.sqrt (Fintype.card E) < Fintype.card E := by
    have hgt : (2 : ℝ) < Real.sqrt (Fintype.card E) := by
      rw [Real.lt_sqrt (by norm_num)]
      linarith
    have hpos : (0 : ℝ) < Real.sqrt (Fintype.card E) := by linarith
    calc
      2 * Real.sqrt (Fintype.card E) < Real.sqrt (Fintype.card E) * Real.sqrt (Fintype.card E) :=
        mul_lt_mul_of_pos_right hgt hpos
      _ = Fintype.card E := by rw [← pow_two, Real.sq_sqrt (by positivity)]
  have hpos : (0 : ℝ) < ((Finset.univ.filter fun a : E ↦ Subfield.closure {a} = ⊤).card : ℝ) := by
    linarith [card_generating_mod41_ge (E := E)]
  have hne : (Finset.univ.filter fun a : E ↦ Subfield.closure {a} = ⊤).Nonempty :=
    Finset.card_pos.mp (by exact_mod_cast hpos)
  obtain ⟨a, ha⟩ := hne
  exact ⟨a, (Finset.mem_filter.mp ha).2⟩

/-- Real-valued quarter-power divisor bound deduced from `card_divisors_pow_four_le`:
`d(n) ≤ 4^16 · n^{1/4}` for all `n : ℕ`. -/
theorem card_divisors_real_le_quarter_power (n : ℕ) :
    (n.divisors.card : ℝ) ≤ 4 ^ 16 * Real.sqrt (Real.sqrt n) := by
  have hx4 : Real.sqrt (Real.sqrt n) ^ 4 = (n : ℝ) := by
    calc
      Real.sqrt (Real.sqrt n) ^ 4 = (Real.sqrt (Real.sqrt n) ^ 2) ^ 2 := by ring
      _ = Real.sqrt n ^ 2 := by rw [Real.sq_sqrt (Real.sqrt_nonneg _)]
      _ = (n : ℝ) := Real.sq_sqrt (Nat.cast_nonneg n)
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 4 ≠ 0)).mp
  rw [mul_pow, hx4]
  exact_mod_cast card_divisors_pow_four_le n

/-- Contrapositive of `mem_shortSplitTraceSquares_of_order_sq_le`: if the squared split trace
`(z + z⁻¹)²` avoids `shortSplitTraceSquares E`, then the eigenvalue ratio `z²` has strictly large
order `orderOf (z ^ 2) > (Fintype.card E).sqrt + 1`. -/
theorem order_sq_gt_of_not_mem_shortSplitTraceSquares {E : Type*} [Field E] [Fintype E]
    {z : Eˣ} (hnot : ((z : E) + (↑z⁻¹ : E)) ^ 2 ∉ shortSplitTraceSquares E) :
    (Fintype.card E).sqrt + 1 < orderOf (z ^ 2) := by
  by_contra hle
  exact hnot (mem_shortSplitTraceSquares_of_order_sq_le z (not_lt.mp hle))

/-- Quarter-power algebraic inequality: if `(4 * C)^4 ≤ q` for `C ≥ 0` and `q ≥ 0`, then
`C * q^{3/4} ≤ q / 4`. -/
theorem mul_three_quarters_power_le_quarter {C q : ℝ} (hC : 0 ≤ C) (hq : 0 ≤ q)
    (hbound : (4 * C) ^ 4 ≤ q) :
    C * Real.sqrt (Real.sqrt q) ^ 3 ≤ q / 4 := by
  set x : ℝ := Real.sqrt (Real.sqrt q)
  have hx0 : 0 ≤ x := Real.sqrt_nonneg _
  have hx4 : x ^ 4 = q := by
    calc
      x ^ 4 = (x ^ 2) ^ 2 := by ring
      _ = Real.sqrt q ^ 2 := by rw [Real.sq_sqrt (Real.sqrt_nonneg _)]
      _ = q := Real.sq_sqrt hq
  have h4C : 4 * C ≤ x := by
    apply (pow_le_pow_iff_left₀ (by positivity) hx0 (by decide : 4 ≠ 0)).mp
    rwa [hx4]
  have hmul : 4 * C * x ^ 3 ≤ x * x ^ 3 :=
    mul_le_mul_of_nonneg_right h4C (pow_nonneg hx0 3)
  have hxeq : x * x ^ 3 = q := by
    calc
      x * x ^ 3 = x ^ 4 := by ring
      _ = q := hx4
  linarith

open scoped Classical in
/-- **Section 2 Flagship Combined Counting Theorem (`PinCurveCount` + `PinLargeOrderCount`):**
over a characteristic-41 finite field `E`, given a point set `points` satisfying a Hasse–Weil-type
lower bound, 6 zone traces with bounded fibers, and 4 split-meridian eigenvalues with bounded
squared-trace fibers, once `|E|` exceeds explicit thresholds in `(g, R, degZone, degMer)` at least
`|E| / 4 + 1` points simultaneously satisfy both:
1. every zone trace generates the full test field `E` (`Subfield.closure {zoneTrace i x} = ⊤`);
2. every shared split meridian has large eigenvalue-ratio order
   `orderOf (eigenvalue j x ^ 2) > (Fintype.card E).sqrt + 1`. -/
theorem card_usable_and_large_order_pin_points {E P : Type*} [Field E] [Fintype E] [CharP E 41]
    (points : Finset P)
    (zoneTrace : Fin 6 → P → E) (degZone : Fin 6 → ℕ)
    (eigenvalue : Fin 4 → P → Eˣ) (degMer : Fin 4 → ℕ)
    (g R : ℕ)
    (hfiberZone : ∀ i a, (points.filter fun x ↦ zoneTrace i x = a).card ≤ degZone i)
    (hfiberMer : ∀ j a, (points.filter fun x ↦
      ((eigenvalue j x : E) + (↑(eigenvalue j x)⁻¹ : E)) ^ 2 = a).card ≤ degMer j)
    (hcurve : (Fintype.card E : ℝ) + 1 ≤ points.card + R + 2 * g * Real.sqrt (Fintype.card E))
    (hsizeZone : 16 * (2 * (g : ℝ) + 2 * ∑ i, (degZone i : ℝ)) ^ 2 ≤ Fintype.card E)
    (hboundary : 4 * (R : ℝ) ≤ Fintype.card E)
    (hsizeMer : (4 * ((∑ j, (degMer j : ℝ)) * (2 * 4 ^ 16))) ^ 4 ≤ Fintype.card E) :
    (Fintype.card E : ℝ) / 4 + 1 ≤
      ((points.filter fun x ↦
        (∀ i : Fin 6, Subfield.closure {zoneTrace i x} = ⊤) ∧
        (∀ j : Fin 4, (Fintype.card E).sqrt + 1 < orderOf (eigenvalue j x ^ 2))).card : ℝ) := by
  have husable := card_usable_pin_points points zoneTrace degZone g R
    hfiberZone hcurve hsizeZone hboundary
  have hshort := card_pin_points_failing_large_order points eigenvalue degMer hfiberMer
  set usable := points.filter fun x ↦ ∀ i : Fin 6, Subfield.closure {zoneTrace i x} = ⊤
  set short := points.filter fun x ↦
    ∃ j : Fin 4, orderOf (eigenvalue j x ^ 2) ≤ (Fintype.card E).sqrt + 1
  set good := points.filter fun x ↦
    (∀ i : Fin 6, Subfield.closure {zoneTrace i x} = ⊤) ∧
    (∀ j : Fin 4, (Fintype.card E).sqrt + 1 < orderOf (eigenvalue j x ^ 2))
  have hsub : usable ⊆ good ∪ short := by
    intro x hx
    have hxp : x ∈ points := (Finset.mem_filter.mp hx).1
    have hxz : ∀ i, Subfield.closure {zoneTrace i x} = ⊤ := (Finset.mem_filter.mp hx).2
    by_cases hord : ∀ j : Fin 4, (Fintype.card E).sqrt + 1 < orderOf (eigenvalue j x ^ 2)
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hxp, hxz, hord⟩)
    · push Not at hord
      exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hxp, hord⟩)
  have hcard_le : (usable.card : ℝ) ≤ (good.card : ℝ) + (short.card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le good short)
  have hmer_quarter :
      ((∑ j, (degMer j : ℝ)) * (2 * 4 ^ 16)) * Real.sqrt (Real.sqrt (Fintype.card E)) ^ 3 ≤
        (Fintype.card E : ℝ) / 4 :=
    mul_three_quarters_power_le_quarter (by positivity) (by positivity) hsizeMer
  linarith

open scoped Classical in
/-- Corollary of `card_usable_and_large_order_pin_points`: under the same hypotheses, there exists
at least one point `x ∈ points` whose 6 zone traces all generate `E` and whose 4 shared split
meridians all have large eigenvalue-ratio order `> √q + 1`. -/
theorem exists_usable_and_large_order_pin_point {E P : Type*} [Field E] [Fintype E] [CharP E 41]
    (points : Finset P)
    (zoneTrace : Fin 6 → P → E) (degZone : Fin 6 → ℕ)
    (eigenvalue : Fin 4 → P → Eˣ) (degMer : Fin 4 → ℕ)
    (g R : ℕ)
    (hfiberZone : ∀ i a, (points.filter fun x ↦ zoneTrace i x = a).card ≤ degZone i)
    (hfiberMer : ∀ j a, (points.filter fun x ↦
      ((eigenvalue j x : E) + (↑(eigenvalue j x)⁻¹ : E)) ^ 2 = a).card ≤ degMer j)
    (hcurve : (Fintype.card E : ℝ) + 1 ≤ points.card + R + 2 * g * Real.sqrt (Fintype.card E))
    (hsizeZone : 16 * (2 * (g : ℝ) + 2 * ∑ i, (degZone i : ℝ)) ^ 2 ≤ Fintype.card E)
    (hboundary : 4 * (R : ℝ) ≤ Fintype.card E)
    (hsizeMer : (4 * ((∑ j, (degMer j : ℝ)) * (2 * 4 ^ 16))) ^ 4 ≤ Fintype.card E) :
    ∃ x ∈ points,
      (∀ i : Fin 6, Subfield.closure {zoneTrace i x} = ⊤) ∧
      (∀ j : Fin 4, (Fintype.card E).sqrt + 1 < orderOf (eigenvalue j x ^ 2)) := by
  have hcount := card_usable_and_large_order_pin_points points zoneTrace degZone eigenvalue degMer
    g R hfiberZone hfiberMer hcurve hsizeZone hboundary hsizeMer
  have hpos : (0 : ℝ) <
      ((points.filter fun x ↦
        (∀ i : Fin 6, Subfield.closure {zoneTrace i x} = ⊤) ∧
        (∀ j : Fin 4, (Fintype.card E).sqrt + 1 < orderOf (eigenvalue j x ^ 2))).card : ℝ) := by
    have hq0 : (0 : ℝ) ≤ (Fintype.card E : ℝ) / 4 := by positivity
    linarith
  obtain ⟨x, hx⟩ := Finset.card_pos.mp (by exact_mod_cast hpos)
  exact ⟨x, (Finset.mem_filter.mp hx).1, (Finset.mem_filter.mp hx).2⟩

open scoped Classical in
/-- **Cross-leaf chart-driven usable + large-order count (`PinTraceCharts` + `PinCurveCount` +
`PinLargeOrderCount`):**
given six zone `PinTraceChart`s and four split-meridian `PinTraceChart`s on the common open
`D(s)` of a `B`-algebra `A`, automatically discharges both fiber-bound hypotheses using
`pinTraceChart_card_fiber_le_rank` and produces `≥ |E| / 4 + 1` usable large-order points. -/
theorem card_usable_and_large_order_from_charts.{u₁, u₂, u₃}
    {B : Type u₁} {A : Type u₂} {E : Type u₃} [Field B] [CommRing A]
    [Algebra B A] [Field E] [Fintype E] [CharP E 41] [Algebra B E]
    {s : A} (zoneEl : Fin 6 → A) (zoneChart : ∀ i, PinTraceChart.{u₁, u₂, u₃} B s (zoneEl i))
    (merUnit : Fin 4 → Aˣ)
    (merChart : ∀ j,
      PinTraceChart.{u₁, u₂, u₃} B s (((merUnit j : A) + ((merUnit j)⁻¹ : Aˣ).val) ^ 2))
    (pts : Finset (Localization.Away s →ₐ[B] E)) (g R : ℕ)
    (hcurve : (Fintype.card E : ℝ) + 1 ≤ pts.card + R + 2 * g * Real.sqrt (Fintype.card E))
    (hsizeZone :
      16 * (2 * (g : ℝ) + 2 * ∑ i, (pinTraceChartRank (zoneChart i) : ℝ)) ^ 2 ≤ Fintype.card E)
    (hboundary : 4 * (R : ℝ) ≤ Fintype.card E)
    (hsizeMer :
      (4 * ((∑ j, (pinTraceChartRank (merChart j) : ℝ)) * (2 * 4 ^ 16))) ^ 4 ≤ Fintype.card E) :
    (Fintype.card E : ℝ) / 4 + 1 ≤
      ((pts.filter fun x ↦
        (∀ i : Fin 6, Subfield.closure {x (algebraMap A (Localization.Away s) (zoneEl i))} = ⊤) ∧
        (∀ j : Fin 4, (Fintype.card E).sqrt + 1 <
          orderOf (Units.map (x.toRingHom.comp (algebraMap A (Localization.Away s))).toMonoidHom
            (merUnit j) ^ 2))).card : ℝ) := by
  let zoneTrace (i : Fin 6) (x : Localization.Away s →ₐ[B] E) : E :=
    x (algebraMap A (Localization.Away s) (zoneEl i))
  let eig (j : Fin 4) (x : Localization.Away s →ₐ[B] E) : Eˣ :=
    Units.map (x.toRingHom.comp (algebraMap A (Localization.Away s))).toMonoidHom (merUnit j)
  have hfiberZone : ∀ i a,
      (pts.filter fun x ↦ zoneTrace i x = a).card ≤ pinTraceChartRank (zoneChart i) :=
    fun i a ↦ pinTraceChart_card_fiber_le_rank (zoneChart i) pts a
  have hfiberMer : ∀ j a, (pts.filter fun x ↦
      ((eig j x : E) + (↑(eig j x)⁻¹ : E)) ^ 2 = a).card ≤ pinTraceChartRank (merChart j) := by
    intro j a
    have hEq : (pts.filter fun x ↦ ((eig j x : E) + (↑(eig j x)⁻¹ : E)) ^ 2 = a) =
        pts.filter fun x ↦
          x (algebraMap A (Localization.Away s)
            (((merUnit j : A) + ((merUnit j)⁻¹ : Aˣ).val) ^ 2)) = a := by
      ext x
      simp only [Finset.mem_filter, map_pow, map_add]
      rfl
    rw [hEq]
    exact pinTraceChart_card_fiber_le_rank (merChart j) pts a
  exact card_usable_and_large_order_pin_points pts zoneTrace
    (fun i ↦ pinTraceChartRank (zoneChart i)) eig (fun j ↦ pinTraceChartRank (merChart j))
    g R hfiberZone hfiberMer hcurve hsizeZone hboundary hsizeMer

open scoped Classical in
/-- **Section 2 Bundled Package (`PinSliceCountingPackage`):**
unifies Leaves 6–8 (`PinAffinePlaces`, `PinCurveCount`, `PinLargeOrderCount`) together with the
trace-chart fiber interface from `PinTraceCharts` on a finite-type Dedekind affine chart `U`
of a geometrically integral function field `F / B` in characteristic `41`. -/
structure PinSliceCountingPackage (B U F : Type) [Field B] [Finite B] [CharP B 41]
    [CommRing U] [IsDedekindDomain U] [Algebra B U] [Algebra.FiniteType B U]
    [Field F] [Algebra B F] [Algebra U F] [IsScalarTower B U F] [IsFractionRing U F] where
  /-- `F` is an algebraic function field over `B`. -/
  isFunctionField : IsFunctionField B F
  /-- `B` is the exact constant field of `F`. -/
  exact_constants : IsIntegrallyClosedIn B F
  /-- Uniform affine boundary constant `B₀` valid over every finite extension `E / B`. -/
  uniformBoundary : ℕ
  /-- Every finite set of rational places over `E / B` is bounded by affine points + `B₀`. -/
  places_le_points_add_boundary :
    ∀ (E : Type) [Field E] [Finite E] [Algebra B E] [FiniteDimensional B E]
      [Algebra.IsSeparable B E] [IsDomain (E ⊗[B] U)]
      (S : Finset (Place E (FractionRing (E ⊗[B] U)))), (∀ P ∈ S, P.degree = 1) →
        S.card ≤ Nat.card (U →ₐ[B] E) + uniformBoundary
  /-- The six zone trace functions on the affine chart `U`. -/
  zoneElement : Fin 6 → U
  /-- Fiber-degree ceiling for each of the six zone trace functions. -/
  zoneDegree : Fin 6 → ℕ
  /-- Uniform fiber bound on `U →ₐ[B] E` for the six zone traces. -/
  zone_fiber_le :
    ∀ (E : Type) [Field E] [Fintype E] [Algebra B E]
      (pts : Finset (U →ₐ[B] E)) (i : Fin 6) (a : E),
      (pts.filter fun x ↦ x (zoneElement i) = a).card ≤ zoneDegree i
  /-- The four shared split-meridian eigenvalue units on `U`. -/
  meridianUnit : Fin 4 → Uˣ
  /-- Fiber-degree ceiling for each of the four meridian squared traces. -/
  meridianDegree : Fin 4 → ℕ
  /-- Uniform fiber bound on `U →ₐ[B] E` for the four split-meridian squared traces. -/
  meridian_fiber_le :
    ∀ (E : Type) [Field E] [Fintype E] [Algebra B E]
      (pts : Finset (U →ₐ[B] E)) (j : Fin 4) (a : E),
      (pts.filter fun x ↦
        (x (meridianUnit j : U) + x (((meridianUnit j)⁻¹ : Uˣ).val)) ^ 2 = a).card ≤
        meridianDegree j

namespace PinSliceCountingPackage

variable {B U F : Type} [Field B] [Finite B] [CharP B 41]
  [CommRing U] [IsDedekindDomain U] [Algebra B U] [Algebra.FiniteType B U]
  [Field F] [Algebra B F] [Algebra U F] [IsScalarTower B U F] [IsFractionRing U F]

/-- Over any finite extension `E / B`, base-changing `U` preserves being a Dedekind domain. -/
theorem baseChange_isDedekindDomain (P : PinSliceCountingPackage B U F)
    (E : Type) [Field E] [Finite E] [Algebra B E] :
    IsDomain (E ⊗[B] U) ∧ IsDedekindDomain (E ⊗[B] U) := by
  have hdomU : IsDomain (U ⊗[B] E) := isDomain_pinSlice_baseChange P.isFunctionField
    P.exact_constants (IsScalarTower.toAlgHom B U F) (IsFractionRing.injective U F)
  have hdomE : IsDomain (E ⊗[B] U) := (Algebra.TensorProduct.comm B E U).toMulEquiv.isDomain _
  exact ⟨hdomE, isDedekindDomain_affine_baseChange⟩

open scoped Classical in
/-- From a rational-place lower bound over a finite extension `E / B` (`Fintype.card E`
exceeding explicit thresholds), `PinSliceCountingPackage` produces at least `|E| / 4 + 1`
affine points `x : U →ₐ[B] E` that are simultaneously usable on all six zone traces and
large-order on all four shared split meridians. -/
theorem card_usable_large_order_of_place_bound (P : PinSliceCountingPackage B U F)
    (E : Type) [Field E] [Fintype E] [Algebra B E] [IsDomain (E ⊗[B] U)]
    (A g : ℕ)
    (pts : Finset (U →ₐ[B] E)) (hpts_card : Nat.card (U →ₐ[B] E) ≤ pts.card)
    (S : Finset (Place E (FractionRing (E ⊗[B] U))))
    (hS : ∀ Q ∈ S, Q.degree = 1)
    (hplace : Fintype.card E ≤ S.card + A + (2 * g) * Nat.sqrt (Fintype.card E))
    (hsizeZone : 16 * (2 * (g : ℝ) + 2 * ∑ i, (P.zoneDegree i : ℝ)) ^ 2 ≤ Fintype.card E)
    (hboundary : 4 * ((P.uniformBoundary + A + 1 : ℕ) : ℝ) ≤ Fintype.card E)
    (hsizeMer : (4 * ((∑ j, (P.meridianDegree j : ℝ)) * (2 * 4 ^ 16))) ^ 4 ≤ Fintype.card E) :
    (Fintype.card E : ℝ) / 4 + 1 ≤
      ((pts.filter fun x ↦
        (∀ i : Fin 6, Subfield.closure {x (P.zoneElement i)} = ⊤) ∧
        (∀ j : Fin 4, (Fintype.card E).sqrt + 1 <
          orderOf (Units.map x.toRingHom.toMonoidHom (P.meridianUnit j) ^ 2))).card : ℝ) := by
  have : CharP E 41 := charP_of_injective_algebraMap (algebraMap B E).injective 41
  have hBS := P.places_le_points_add_boundary E S hS
  have haff := affine_points_lower_bound_of_place_bound (R := U) P.uniformBoundary A (2 * g) S
    hBS hplace
  have hptsR : (Nat.card (U →ₐ[B] E) : ℝ) ≤ (pts.card : ℝ) := by exact_mod_cast hpts_card
  have hcurve : (Fintype.card E : ℝ) + 1 ≤
      (pts.card : ℝ) + ((P.uniformBoundary + A + 1 : ℕ) : ℝ) +
        2 * (g : ℝ) * Real.sqrt (Fintype.card E) := by
    push_cast at haff ⊢
    linarith
  refine card_usable_and_large_order_pin_points pts
    (fun i x ↦ x (P.zoneElement i)) P.zoneDegree
    (fun j x ↦ Units.map x.toRingHom.toMonoidHom (P.meridianUnit j)) P.meridianDegree
    g (P.uniformBoundary + A + 1)
    (fun i a ↦ P.zone_fiber_le E pts i a)
    (fun j a ↦ P.meridian_fiber_le E pts j a)
    hcurve hsizeZone hboundary hsizeMer

end PinSliceCountingPackage

end Mod41SubfieldAndLargeOrder

end AffinePlacesAndPointCountingSection

/-! ### 3. Bombieri Auxiliary Function, Twist Counting & Frobenius Galois Descent -/

section BombieriCurveCountSection

open ExoticS4.Characters ExoticS4.Characters.Bombieri ExoticS4.Characters.Marking

section BombieriAuxiliaryAPI

/-- The Stepanov–Bombieri error coefficient `(12g + 10) p` in characteristic `p` for genus `g`
(`BombieriAuxiliary.card_rational_places_le`). -/
def bombieriErrorCoeff (p g : ℕ) : ℕ :=
  (12 * g + 10) * p

/-- Canonical instantiation of `BombieriAuxiliary.exists_auxiliary` with `m = v + 8g + 8`,
verifying the dimension inequality `v(2g + w) + (2g + m) + 1 < m * w` whenever `v ≤ w` and
`2 ≤ w`. -/
theorem exists_auxiliary_canonical {k F : Type*} [Field k] [Fintype k] [Field F] [Algebra k F]
    {p : ℕ} [ExpChar k p] (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    (P : Place k F) (hP : P.degree = 1) {v w t : ℕ}
    (hw : w = p ^ t) (hq : v * w = Fintype.card k) (hvw : v ≤ w) (hw₂ : 2 ≤ w) :
    let g := genus k F
    let m := v + 8 * g + 8
    ∃ f : F, f ≠ 0 ∧ f ∈ riemannRochSpace
      ((((2 * g + w) + w * (2 * g + m) : ℕ) : ℤ) • WeilDivisor.ofPoint P) ∧
      ∀ Q : Place k F, Q ≠ P → Q.degree = 1 → 0 < Q.ord f := by
  intro g m
  have hsize : v * (2 * g + w) + (2 * g + m) + 1 < m * w := by
    dsimp only [m]
    nlinarith [Nat.mul_le_mul_left g hvw, Nat.mul_le_mul_left g hw₂]
  exact exists_auxiliary hF hex P hP hw hq m hsize

/-- Real-valued Stepanov–Bombieri upper estimate on rational places of a geometrically integral
function field `F / k` in characteristic `p`. -/
theorem card_rational_places_le_real {k F : Type*} [Field k] [Fintype k] [Field F] [Algebra k F]
    (p : ℕ) [CharP k p] (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    (S : Finset (Place k F)) (hS : ∀ Q ∈ S, Q.degree = 1) :
    (S.card : ℝ) ≤
      (Fintype.card k : ℝ) +
        (bombieriErrorCoeff p (genus k F) : ℝ) * Real.sqrt (Fintype.card k) := by
  have hnat := card_rational_places_le p hF hex S hS
  have hreal : (S.card : ℝ) ≤
      (Fintype.card k : ℝ) +
        (bombieriErrorCoeff p (genus k F) : ℝ) * (Nat.sqrt (Fintype.card k) : ℝ) := by
    dsimp only [bombieriErrorCoeff]
    exact_mod_cast hnat
  have hsq : (Nat.sqrt (Fintype.card k) : ℝ) ≤ Real.sqrt (Fintype.card k) :=
    Real.nat_sqrt_le_real_sqrt
  have hnonneg : (0 : ℝ) ≤ (bombieriErrorCoeff p (genus k F) : ℝ) :=
    Nat.cast_nonneg _
  nlinarith [mul_le_mul_of_nonneg_left hsq hnonneg]

/-- Characteristic-41 specialization of `BombieriAuxiliary.card_rational_places_le`. -/
theorem card_rational_places_le_mod41 {k F : Type*} [Field k] [Fintype k] [CharP k 41]
    [Field F] [Algebra k F] (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    (S : Finset (Place k F)) (hS : ∀ Q ∈ S, Q.degree = 1) :
    S.card ≤ Fintype.card k + (12 * genus k F + 10) * 41 * Nat.sqrt (Fintype.card k) :=
  card_rational_places_le 41 hF hex S hS

/-- Genus-zero specialization of `BombieriAuxiliary.card_rational_places_le`. -/
theorem card_rational_places_le_of_genus_zero {k F : Type*} [Field k] [Fintype k]
    [Field F] [Algebra k F] (p : ℕ) [CharP k p] (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) (hg : genus k F = 0)
    (S : Finset (Place k F)) (hS : ∀ Q ∈ S, Q.degree = 1) :
    S.card ≤ Fintype.card k + 10 * p * Nat.sqrt (Fintype.card k) := by
  simpa [hg] using card_rational_places_le p hF hex S hS

end BombieriAuxiliaryAPI

section BombieriTwistsAPI

variable {G I : Type*} [Group G] [Fintype G] [Fintype I]

/-- Every individual twist count `twistCount σ γ` is bounded above by the total mass
`|I| · |G|`. -/
theorem twistCount_le_card_mul_card (σ : I → G) (γ : G) :
    twistCount σ γ ≤ Fintype.card I * Fintype.card G := by
  rw [← sum_twistCount σ]
  exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ γ)

/-- Every twist belonging to a subgroup `H ≤ G` has twist count bounded above by
`|H| · fixedCosetCount H σ`. -/
theorem twistCount_mem_subgroup_le (H : Subgroup G) (σ : I → G) {γ : G} (hγ : γ ∈ H) :
    twistCount σ γ ≤ Nat.card H * fixedCosetCount H σ := by
  classical
  rw [← sum_twistCount_subgroup H σ]
  exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (by simpa using hγ)

/-- Weighted subgroup monotonicity: if `H₁ ≤ H₂`, then
`|H₁| · fixedCosetCount H₁ σ ≤ |H₂| · fixedCosetCount H₂ σ`. -/
theorem card_subgroup_mul_fixedCosetCount_mono {G' : Type*} [Group G'] [Finite G']
    {H₁ H₂ : Subgroup G'} (hle : H₁ ≤ H₂) (σ : I → G') :
    Nat.card H₁ * fixedCosetCount H₁ σ ≤ Nat.card H₂ * fixedCosetCount H₂ σ := by
  classical
  let : Fintype G' := Fintype.ofFinite G'
  rw [← sum_twistCount_subgroup H₁ σ, ← sum_twistCount_subgroup H₂ σ]
  refine Finset.sum_le_sum_of_subset ?_
  intro γ hγ
  simp only [Set.mem_toFinset, SetLike.mem_coe] at hγ ⊢
  exact hle hγ

/-- For the trivial quotient `H = ⊤`, every base point fixes the unique coset, so
`fixedCosetCount ⊤ σ = Fintype.card I`. -/
theorem fixedCosetCount_top {G' : Type*} [Group G'] [Finite G'] (σ : I → G') :
    fixedCosetCount (⊤ : Subgroup G') σ = Fintype.card I := by
  classical
  let : Fintype G' := Fintype.ofFinite G'
  have hsum := sum_twistCount_subgroup (⊤ : Subgroup G') σ
  have htop : ((⊤ : Subgroup G') : Set G').toFinset = Finset.univ := by
    ext g
    simp
  rw [htop, sum_twistCount] at hsum
  have hcard : Nat.card (⊤ : Subgroup G') = Fintype.card G' := by
    rw [Nat.card_eq_fintype_card]
    exact Fintype.card_congr (Equiv.Set.univ G')
  rw [hcard, mul_comm] at hsum
  exact mul_left_cancel₀ Fintype.card_ne_zero hsum.symm

/-- For the bottom subgroup `H = ⊥`, `fixedCosetCount ⊥ σ` equals `twistCount σ 1`. -/
theorem fixedCosetCount_bot (σ : I → G) : fixedCosetCount (⊥ : Subgroup G) σ = twistCount σ 1 := by
  classical
  have hsum := sum_twistCount_subgroup (⊥ : Subgroup G) σ
  have hbot : ((⊥ : Subgroup G) : Set G).toFinset = {1} := by
    ext g
    simp
  have hcard : Nat.card (⊥ : Subgroup G) = 1 := by
    rw [Nat.card_eq_fintype_card]
    exact Fintype.card_unique
  rw [hbot, Finset.sum_singleton, hcard, one_mul] at hsum
  exact hsum.symm

open scoped Classical in
/-- Mass-conservation decomposition of all twists into `H` and its complement `Hᶜ`. -/
theorem sum_twistCount_compl_add_subgroup (H : Subgroup G) (σ : I → G) :
    (∑ γ ∈ ((H : Set G).toFinset)ᶜ, twistCount σ γ) + Nat.card H * fixedCosetCount H σ =
      Fintype.card I * Fintype.card G := by
  have h := Finset.sum_add_sum_compl ((H : Set G).toFinset) (twistCount σ)
  rw [sum_twistCount, sum_twistCount_subgroup, add_comm] at h
  exact h

open scoped Classical in
/-- If every twist outside `H` is bounded above by `B`, the complementary sum is bounded by
`([G : H] - 1) · |H| · B`. -/
theorem sum_twistCount_compl_le_of_upper (H : Subgroup G) (σ : I → G) (B : ℕ)
    (hupper : ∀ γ ∉ H, twistCount σ γ ≤ B) :
    ∑ γ ∈ ((H : Set G).toFinset)ᶜ, twistCount σ γ ≤
      (Nat.card (G ⧸ H) - 1) * Nat.card H * B := by
  let S := (H : Set G).toFinset
  have hle : ∑ γ ∈ Sᶜ, twistCount σ γ ≤ Sᶜ.card * B :=
    (Finset.sum_le_sum fun γ hγ ↦ hupper γ (by simpa [S] using hγ)).trans_eq (by simp)
  obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.card_pos (α := G ⧸ H)).ne'
  have hc : Sᶜ.card = (Nat.card (G ⧸ H) - 1) * Nat.card H := by
    simp [Finset.card_compl, S, ← Nat.card_eq_fintype_card,
      H.card_eq_card_quotient_mul_card_subgroup, hd, Nat.succ_mul]
  rwa [hc] at hle

/-- Upper bound on `fixedCosetCount H σ` by `|I| · [G : H]`. -/
theorem fixedCosetCount_le_card_mul_index {G' : Type*} [Group G'] [Finite G']
    (H : Subgroup G') (σ : I → G') :
    fixedCosetCount H σ ≤ Fintype.card I * Nat.card (G' ⧸ H) := by
  classical
  let : Fintype G' := Fintype.ofFinite G'
  have h := sum_twistCount_compl_add_subgroup H σ
  have hle : Nat.card H * fixedCosetCount H σ ≤ Fintype.card I * Fintype.card G' := by omega
  have hG : Fintype.card G' = Nat.card (G' ⧸ H) * Nat.card H :=
    Nat.card_eq_fintype_card.symm.trans H.card_eq_card_quotient_mul_card_subgroup
  rw [hG, ← mul_assoc, mul_comm (Fintype.card I * Nat.card (G' ⧸ H))] at hle
  exact le_of_mul_le_mul_left hle Nat.card_pos

/-- Monotonicity: if every twist outside `H` is bounded by `q + e` and
`[G:H] R + ([G:H] - 1) e < q`, then `fixedCosetCount H σ` is strictly positive. -/
theorem fixedCosetCount_pos_of_lower_bound (H : Subgroup G) (σ : I → G) (q R e : ℕ)
    (hbase : q ≤ Fintype.card I + R) (hupper : ∀ γ ∉ H, twistCount σ γ ≤ q + e)
    (hstrict : Nat.card (G ⧸ H) * R + (Nat.card (G ⧸ H) - 1) * e < q) :
    0 < fixedCosetCount H σ := by
  have hlow := lower_fixedCosetCount H σ q R e hbase hupper
  omega

/-- Galois-cover specialization (`H = ⊥`) of `lower_fixedCosetCount`: bounds `twistCount σ 1`
from below whenever every nontrivial twist `γ ≠ 1` satisfies `twistCount σ γ ≤ q + e`. -/
theorem lower_twistCount_one (σ : I → G) (q R e : ℕ)
    (hbase : q ≤ Fintype.card I + R) (hupper : ∀ γ : G, γ ≠ 1 → twistCount σ γ ≤ q + e) :
    q ≤ twistCount σ 1 + Fintype.card G * R + (Fintype.card G - 1) * e := by
  have h := lower_fixedCosetCount (⊥ : Subgroup G) σ q R e hbase
    (fun γ hγ ↦ hupper γ (by simpa using hγ))
  have hidx : Nat.card (G ⧸ (⊥ : Subgroup G)) = Fintype.card G := by
    have hmul := (⊥ : Subgroup G).card_eq_card_quotient_mul_card_subgroup
    have hbot : Nat.card (⊥ : Subgroup G) = 1 := by
      rw [Nat.card_eq_fintype_card]
      exact Fintype.card_unique
    rw [hbot, mul_one, Nat.card_eq_fintype_card] at hmul
    exact hmul.symm
  rwa [fixedCosetCount_bot, hidx] at h

end BombieriTwistsAPI

section BombieriDescentAndSynthesis

/-- **Cross-leaf theorem (`BombieriDescent` + `BombieriAuxiliary`):**
for any discrete Galois descent datum `ρ : (L ≃ₐ[k] L) →* (F ≃ₐ[k] F)` over a finite field `k`
of characteristic `p`, every finite set `S` of `ρ`-invariant degree-one places of `F / L` is
bounded by the Stepanov–Bombieri upper estimate governed by the *geometric* genus `genus L F`. -/
theorem card_invariant_places_le_of_descent {k L F : Type*} [Field k] [Fintype k] [Field L]
    [Field F] [Algebra k L] [Algebra L F] [Algebra k F] [IsScalarTower k L F] [IsGalois k L]
    (p : ℕ) [CharP k p] (ρ : (L ≃ₐ[k] L) →* (F ≃ₐ[k] F))
    (hρ : ∀ σ a, ρ σ (algebraMap L F a) = algebraMap L F (σ a))
    (hF : IsFunctionField L F) (hex : IsIntegrallyClosedIn L F)
    (hopen : ∀ x : F, IsOpen {σ : L ≃ₐ[k] L | ρ σ x = x})
    (S : Finset (Place L F)) (hS : ∀ P ∈ S, P.degree = 1)
    (hfix : ∀ P ∈ S, ∀ σ x, P.valuation (ρ σ x) = P.valuation x) :
    S.card ≤ Fintype.card k + (12 * genus L F + 10) * p * Nat.sqrt (Fintype.card k) := by
  obtain ⟨hD, hexD, hgenus, T, hcard, hT⟩ :=
    descend_invariant_places ρ hρ hF hex hopen S hS hfix
  rw [hcard, ← hgenus]
  exact card_rational_places_le p hD hexD T hT

/-- **Cross-leaf theorem (`BombieriDescent` + `BombieriAuxiliary`):**
for a finite constant extension `L / k` (`CharP k p`) and any Frobenius lift `τ : F ≃ₐ[k] F`
with `τ ^ [L : k] = 1`, every finite set `S` of `τ`-invariant degree-one places of `F / L` obeys
the uniform Stepanov–Bombieri upper estimate with the geometric genus `genus L F`. -/
theorem card_frobenius_fixed_places_le {k L F : Type*} [Field k] [Fintype k] [Field L] [Finite L]
    [Field F] [Algebra k L] [Algebra L F] [Algebra k F] [IsScalarTower k L F] [IsGalois k L]
    (p : ℕ) [CharP k p] (τ : F ≃ₐ[k] F)
    (hτ : τ ^ Module.finrank k L = 1)
    (hφ : ∀ a : L, τ (algebraMap L F a) = algebraMap L F (a ^ Fintype.card k))
    (hF : IsFunctionField L F) (hex : IsIntegrallyClosedIn L F)
    (S : Finset (Place L F)) (hS : ∀ P ∈ S, P.degree = 1)
    (hfix : ∀ P ∈ S, ∀ x, P.valuation (τ x) = P.valuation x) :
    S.card ≤ Fintype.card k + (12 * genus L F + 10) * p * Nat.sqrt (Fintype.card k) := by
  obtain ⟨K, hK, hexK, hgenus, T, hcard, hT⟩ :=
    descend_frobenius_places τ hτ hφ hF hex S hS hfix
  rw [hcard, ← hgenus]
  exact card_rational_places_le p hK hexK T hT

/-- **Three-leaf Bombieri synthesis (`BombieriAuxiliary` + `BombieriTwists` + `BombieriDescent`):**
if each non-`H` deck twist `γ ∉ H` has `twistCount σ γ` bounded by the cardinality of a finite
set `S_γ` of degree-one places of `F / L` fixed by a Frobenius lift `τ_γ : F ≃ₐ[k] F` of order
dividing `[L : k]`, then Bombieri descent + auxiliary upper bounds + coset averaging combine to
produce the uniform lower bound on `fixedCosetCount H σ` with error governed by `genus L F`. -/
theorem lower_fixedCosetCount_of_frobenius_twists
    {k L F G I : Type*} [Field k] [Fintype k] [Field L] [Finite L] [Field F]
    [Algebra k L] [Algebra L F] [Algebra k F] [IsScalarTower k L F] [IsGalois k L]
    [Group G] [Fintype G] [Fintype I]
    (p : ℕ) [CharP k p] (hF : IsFunctionField L F) (hex : IsIntegrallyClosedIn L F)
    (H : Subgroup G) (σ : I → G) (R : ℕ)
    (hbase : Fintype.card k ≤ Fintype.card I + R)
    (htwist : ∀ γ ∉ H, ∃ (τ : F ≃ₐ[k] F) (S : Finset (Place L F)),
      τ ^ Module.finrank k L = 1 ∧
      (∀ a : L, τ (algebraMap L F a) = algebraMap L F (a ^ Fintype.card k)) ∧
      (∀ P ∈ S, P.degree = 1) ∧
      (∀ P ∈ S, ∀ x, P.valuation (τ x) = P.valuation x) ∧
      twistCount σ γ ≤ S.card) :
    Fintype.card k ≤
      fixedCosetCount H σ + Nat.card (G ⧸ H) * R +
        (Nat.card (G ⧸ H) - 1) *
          ((12 * genus L F + 10) * p * Nat.sqrt (Fintype.card k)) := by
  refine lower_fixedCosetCount H σ (Fintype.card k) R
    ((12 * genus L F + 10) * p * Nat.sqrt (Fintype.card k)) hbase ?_
  intro γ hγ
  obtain ⟨τ, S, hτ, hφ, hS, hfix, hle⟩ := htwist γ hγ
  exact hle.trans (card_frobenius_fixed_places_le p τ hτ hφ hF hex S hS hfix)

/-- **Four-leaf cross-section bridge (`BombieriAuxiliary` + `BombieriTwists` + `BombieriDescent`
+ `PinAffinePlaces`):**
combining `lower_fixedCosetCount_of_frobenius_twists` with an injection of the fixed cosets into
degree-one places `S₀` of a Dedekind affine chart `R_aff` yields an explicit lower bound on the
affine rational points `Nat.card (R_aff →ₐ[k] k)`. -/
theorem affine_points_lower_bound_of_bombieri_twists
    {k L F F₀ R_aff G I : Type*} [Field k] [Fintype k] [Field L] [Finite L] [Field F]
    [Algebra k L] [Algebra L F] [Algebra k F] [IsScalarTower k L F] [IsGalois k L]
    [CommRing R_aff] [IsDedekindDomain R_aff] [Algebra k R_aff] [Finite (R_aff →ₐ[k] k)]
    [Field F₀] [Algebra R_aff F₀] [Algebra k F₀] [IsScalarTower k R_aff F₀]
    [IsFractionRing R_aff F₀] [Group G] [Fintype G] [Fintype I]
    (p : ℕ) [CharP k p] (hF : IsFunctionField L F) (hex : IsIntegrallyClosedIn L F)
    (H : Subgroup G) (σ : I → G) (R : ℕ)
    (hbase : Fintype.card k ≤ Fintype.card I + R)
    (htwist : ∀ γ ∉ H, ∃ (τ : F ≃ₐ[k] F) (S : Finset (Place L F)),
      τ ^ Module.finrank k L = 1 ∧
      (∀ a : L, τ (algebraMap L F a) = algebraMap L F (a ^ Fintype.card k)) ∧
      (∀ P ∈ S, P.degree = 1) ∧
      (∀ P ∈ S, ∀ x, P.valuation (τ x) = P.valuation x) ∧
      twistCount σ γ ≤ S.card)
    (T S₀ : Finset (Place k F₀))
    (hS₀ : ∀ P ∈ S₀, P.degree = 1)
    (hT : ∀ P ∉ T, ∀ r : R_aff, algebraMap R_aff F₀ r ∈ P.integers)
    (hcoset : fixedCosetCount H σ ≤ S₀.card) :
    Fintype.card k ≤
      Nat.card (R_aff →ₐ[k] k) + (T.card + Nat.card (G ⧸ H) * R) +
        (Nat.card (G ⧸ H) - 1) *
          ((12 * genus L F + 10) * p * Nat.sqrt (Fintype.card k)) := by
  have hlow := lower_fixedCosetCount_of_frobenius_twists p hF hex H σ R hbase htwist
  have haff := card_places_le_points_add_boundary_card (R := R_aff) T S₀ hS₀ hT
  omega

/-- **Section 3 Bundled Package (`BombieriCurveCountPackage`):**
unifies Leaves 9–11 (`BombieriAuxiliary`, `BombieriTwists`, `BombieriDescent`) for a finite
Galois constant extension `L / k` (`CharP k p`), geometric function field `F / L`, deck group `G`,
intermediate subgroup `H ≤ G`, and Frobenius substitution map `σ : I → G`. -/
structure BombieriCurveCountPackage (k L F G I : Type*) [Field k] [Fintype k] [Field L]
    [Finite L] [Field F] [Algebra k L] [Algebra L F] [Algebra k F] [IsScalarTower k L F]
    [IsGalois k L] [Group G] [Fintype G] [Fintype I] (p : ℕ) [CharP k p] where
  /-- `F` is a function field over `L`. -/
  isFunctionField : IsFunctionField L F
  /-- `L` is the exact constant field of `F`. -/
  exact_constants : IsIntegrallyClosedIn L F
  /-- Intermediate cover subgroup `H ≤ G`. -/
  subgroup : Subgroup G
  /-- Frobenius substitution assignment on the unramified rational base locus `I`. -/
  frobSub : I → G
  /-- Number of discarded base points (`|k| ≤ |I| + discardedBase`). -/
  discardedBase : ℕ
  /-- Base-locus coverage inequality. -/
  base_le : Fintype.card k ≤ Fintype.card I + discardedBase
  /-- Every non-`H` twist is dominated by degree-one places fixed by a cyclic Frobenius lift. -/
  twist_descent :
    ∀ γ ∉ subgroup, ∃ (τ : F ≃ₐ[k] F) (S : Finset (Place L F)),
      τ ^ Module.finrank k L = 1 ∧
      (∀ a : L, τ (algebraMap L F a) = algebraMap L F (a ^ Fintype.card k)) ∧
      (∀ P ∈ S, P.degree = 1) ∧
      (∀ P ∈ S, ∀ x, P.valuation (τ x) = P.valuation x) ∧
      twistCount frobSub γ ≤ S.card

namespace BombieriCurveCountPackage

variable {k L F G I : Type*} [Field k] [Fintype k] [Field L] [Finite L] [Field F]
  [Algebra k L] [Algebra L F] [Algebra k F] [IsScalarTower k L F] [IsGalois k L]
  [Group G] [Fintype G] [Fintype I] {p : ℕ} [CharP k p]

/-- Every non-`H` twist in `P : BombieriCurveCountPackage` satisfies the uniform Stepanov–Bombieri
upper estimate governed by the geometric genus `genus L F`. -/
theorem twist_upper_bound (P : BombieriCurveCountPackage k L F G I p)
    {γ : G} (hγ : γ ∉ P.subgroup) :
    twistCount P.frobSub γ ≤
      Fintype.card k + bombieriErrorCoeff p (genus L F) * Nat.sqrt (Fintype.card k) := by
  obtain ⟨τ, S, hτ, hφ, hS, hfix, hle⟩ := P.twist_descent γ hγ
  exact hle.trans (card_frobenius_fixed_places_le p τ hτ hφ P.isFunctionField
    P.exact_constants S hS hfix)

/-- The lower bound on `fixedCosetCount P.subgroup P.frobSub` derived from the full Bombieri
auxiliary + descent + twist-averaging pipeline. -/
theorem fixedCosetCount_lower_bound (P : BombieriCurveCountPackage k L F G I p) :
    Fintype.card k ≤
      fixedCosetCount P.subgroup P.frobSub +
        Nat.card (G ⧸ P.subgroup) * P.discardedBase +
        (Nat.card (G ⧸ P.subgroup) - 1) *
          (bombieriErrorCoeff p (genus L F) * Nat.sqrt (Fintype.card k)) :=
  lower_fixedCosetCount_of_frobenius_twists p P.isFunctionField P.exact_constants
    P.subgroup P.frobSub P.discardedBase P.base_le P.twist_descent

/-- Real-valued version of `fixedCosetCount_lower_bound`, ready to feed directly into
`PinCurveCount` and `PinLargeOrderCount`. -/
theorem fixedCosetCount_lower_bound_real (P : BombieriCurveCountPackage k L F G I p) :
    (Fintype.card k : ℝ) ≤
      (fixedCosetCount P.subgroup P.frobSub : ℝ) +
        (Nat.card (G ⧸ P.subgroup) * P.discardedBase : ℕ) +
        ((Nat.card (G ⧸ P.subgroup) - 1) * bombieriErrorCoeff p (genus L F) : ℕ) *
          Real.sqrt (Fintype.card k) := by
  have hnat := P.fixedCosetCount_lower_bound
  have hreal : (Fintype.card k : ℝ) ≤
      (fixedCosetCount P.subgroup P.frobSub : ℝ) +
        ((Nat.card (G ⧸ P.subgroup) * P.discardedBase : ℕ) : ℝ) +
        (((Nat.card (G ⧸ P.subgroup) - 1) * bombieriErrorCoeff p (genus L F) : ℕ) : ℝ) *
          (Nat.sqrt (Fintype.card k) : ℝ) := by
    have hnat' : Fintype.card k ≤
        fixedCosetCount P.subgroup P.frobSub +
          Nat.card (G ⧸ P.subgroup) * P.discardedBase +
          ((Nat.card (G ⧸ P.subgroup) - 1) * bombieriErrorCoeff p (genus L F)) *
            Nat.sqrt (Fintype.card k) := by
      simpa [mul_assoc] using hnat
    exact_mod_cast hnat'
  have hsq : (Nat.sqrt (Fintype.card k) : ℝ) ≤ Real.sqrt (Fintype.card k) :=
    Real.nat_sqrt_le_real_sqrt
  nlinarith [mul_le_mul_of_nonneg_left hsq
    (Nat.cast_nonneg (α := ℝ) ((Nat.card (G ⧸ P.subgroup) - 1) * bombieriErrorCoeff p (genus L F)))]

open scoped Classical in
/-- Total-mass identity inside `P : BombieriCurveCountPackage`. -/
theorem twist_mass_identity (P : BombieriCurveCountPackage k L F G I p) :
    (∑ γ ∈ ((P.subgroup : Set G).toFinset)ᶜ, twistCount P.frobSub γ) +
      Nat.card P.subgroup * fixedCosetCount P.subgroup P.frobSub =
      Fintype.card I * Fintype.card G :=
  sum_twistCount_compl_add_subgroup P.subgroup P.frobSub

end BombieriCurveCountPackage

end BombieriDescentAndSynthesis

end BombieriCurveCountSection

/-! ### 4. Reduced Pin Points, External Pole Exclusion & External Integrality -/

section ExternalIntegralitySection

open ExoticS4.Characters ExoticS4.Characters.SL2 ExoticS4.Characters.MatchedPoint
open ExoticS4.Characters.MatchedCoordinateRing ExoticS4.PoleRescaling

section IntegralSeriesAPI

variable {K : Type} [Field K] (O : ValuationSubring K)

/-- `integralSeries O` maps a constant power series `PowerSeries.C a` to the constant Laurent
series `HahnSeries.C (a : K)`. -/
@[simp]
theorem integralSeries_C (a : O) :
    integralSeries O (PowerSeries.C a) = HahnSeries.C (a : K) := by
  simp [integralSeries, HahnSeries.ofPowerSeries_C]

/-- For every power series `v : O⟦X⟧` and every negative integer `n < 0`, the `n`-th Laurent
coefficient of `integralSeries O v` vanishes. -/
theorem integralSeries_coeff_of_neg (v : O⟦X⟧) {n : ℤ} (hn : n < 0) :
    (integralSeries O v).coeff n = 0 := by
  change (PowerSeries.map O.subtype v : K⸨X⸩).coeff n = 0
  exact (PowerSeries.coeff_coe _ n).trans (ite_eq_left hn)

/-- For every power series `v : O⟦X⟧` and every natural number `n : ℕ`, the `n`-th Laurent
coefficient of `integralSeries O v` equals `(v.coeff n : K)`. -/
@[simp]
theorem integralSeries_coeff_natCast (v : O⟦X⟧) (n : ℕ) :
    (integralSeries O v).coeff (n : ℤ) = (v.coeff n : K) := by
  change (PowerSeries.map O.subtype v : K⸨X⸩).coeff (n : ℤ) = (v.coeff n : K)
  rw [PowerSeries.coeff_coe, ite_eq_right (by omega : ¬ ((n : ℤ) < 0))]
  simp

/-- In particular, the constant (`0`-th) Laurent coefficient of `integralSeries O v` is
`(v.coeff 0 : K)`. -/
@[simp]
theorem integralSeries_coeff_zero (v : O⟦X⟧) :
    (integralSeries O v).coeff 0 = (v.coeff 0 : K) :=
  integralSeries_coeff_natCast O v 0

/-- Every nonnegative Laurent coefficient of an element in `(integralSeries O).range` lies in the
valuation subring `O`. -/
theorem mem_integers_of_mem_integralSeries_range {f : K⸨X⸩}
    (hf : f ∈ (integralSeries O).range) (n : ℕ) :
    f.coeff (n : ℤ) ∈ O := by
  rcases hf with ⟨v, rfl⟩
  rw [integralSeries_coeff_natCast]
  exact (v.coeff n).property

/-- Every negative Laurent coefficient of an element in `(integralSeries O).range` is zero. -/
theorem coeff_zero_of_neg_of_mem_integralSeries_range {f : K⸨X⸩}
    (hf : f ∈ (integralSeries O).range) {n : ℤ} (hn : n < 0) :
    f.coeff n = 0 := by
  rcases hf with ⟨v, rfl⟩
  exact integralSeries_coeff_of_neg O v hn

/-- For any `d : ℕ`, `integralSeries O (PowerSeries.X ^ d) ≠ 0`. -/
theorem integralSeries_X_pow_ne_zero (d : ℕ) :
    integralSeries O (PowerSeries.X ^ d) ≠ 0 := fun h ↦
  pow_ne_zero d PowerSeries.X_ne_zero (integralSeries_injective O (h.trans (map_zero _).symm))

end IntegralSeriesAPI

section ReducedPinAndPoleExclusion

variable {B : BarGroups} {R K k L : Type} [CommRing R] [Field K]
  [Field k] [CharZero k] [Field L] [Algebra k L]

/-- Uniqueness of the universal pin point (`ReducedPoint.exists_pin_point`) whenever a family of
external squared-trace symbols generates `ExternalAlgebra B R` over `R`. -/
theorem pin_point_unique_on_generators {ι : Type} (w : ι → Σ i, ExternalWord B i)
    (hgen : Algebra.adjoin R (Set.range fun j ↦
      squareSymbol (universal B R) R (w j).1 (w j).2) = ⊤)
    (base : R →+* L) {π₁ π₂ : ExternalAlgebra B R →+* L}
    (h₁C : ∀ a, π₁ (algebraMap R _ a) = base a)
    (h₂C : ∀ a, π₂ (algebraMap R _ a) = base a)
    (hgen_eq : ∀ j, π₁ (squareSymbol (universal B R) R (w j).1 (w j).2) =
      π₂ (squareSymbol (universal B R) R (w j).1 (w j).2)) :
    π₁ = π₂ := by
  let : Algebra R L := base.toAlgebra
  let f₁ : ExternalAlgebra B R →ₐ[R] L := { π₁ with commutes' := h₁C }
  let f₂ : ExternalAlgebra B R →ₐ[R] L := { π₂ with commutes' := h₂C }
  have hf : f₁ = f₂ := by
    apply AlgHom.ext_of_adjoin_eq_top hgen
    rintro _ ⟨j, rfl⟩
    exact hgen_eq j
  exact congrArg AlgHom.toRingHom hf

/-- Functoriality of `ReducedPoint.exists_pin_point` under a `k`-algebra map `ψ : L →ₐ[k] L'`. -/
theorem exists_pin_point_baseChange {L' : Type} [Field L'] [Algebra k L']
    (pin : MatchedPinData k B) (base : R →+* L) (ψ : L →ₐ[k] L') :
    ∃ π : ExternalAlgebra B R →+* L,
      (∀ a, (ψ.toRingHom.comp π) (algebraMap R _ a) = ψ (base a)) ∧
      ∀ i e, (ψ.toRingHom.comp π) (squareSymbol (universal B R) R i e) =
        algebraMap k L' (tr (pin.ρ i e.eval) ^ 2) := by
  obtain ⟨π, hπC, hπ⟩ := exists_pin_point pin base
  refine ⟨π, fun a ↦ by simp [hπC], fun i e ↦ ?_⟩
  simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hπ, ψ.commutes]

/-- **Shared External Valuation Setup (`ReducedPoint` + `ExternalPoles` + `ExternalIntegrality`):**
packages the single-centre valuation data of Paper X l.2143–2219 without fixing a single element
`z : ExternalAlgebra B R`, so that pole exclusion, integral power-series realization, principal-
part vanishing, exact pin reduction of the constant term, and `PinSeriesReading` regularity all
apply uniformly to EVERY element of `ExternalAlgebra B R`. -/
structure ExternalValuationSetup (pin : MatchedPinData k B) (R K L : Type)
    [CommRing R] [Field K] [IsAlgClosed K] [Field L] [IsAlgClosed L] [Algebra k L] where
  /-- Affine-line rigidity at `pin` (Paper X l.2206–2207). -/
  rigid : pin.AffineRigid
  /-- Realizability of `pin` (Paper X l.2130–2138). -/
  realizable : pin.Realizable
  /-- Finite index type for generating external squared-trace symbols. -/
  index : Type
  /-- Finiteness of `index`. -/
  [indexFinite : Finite index]
  /-- Generating external words. -/
  word : index → Σ i, ExternalWord B i
  /-- The indexed `squareSymbol`s generate `ExternalAlgebra B R` over `R`. -/
  generates : Algebra.adjoin R (Set.range fun j ↦
    squareSymbol (universal B R) R (word j).1 (word j).2) = ⊤
  /-- Valuation subring `O ⊆ K` of the single centre. -/
  integers : ValuationSubring K
  /-- Base coefficient map `R →+* O`. -/
  scalars : R →+* integers
  /-- Embedding of the residue field of `O` into the common algebraically closed field `L`. -/
  residue : IsLocalRing.ResidueField integers →+* L
  /-- Common pole-order bound `d`. -/
  bound : ℕ
  /-- Integral power-series numerators `A_j ∈ O⟦X⟧`. -/
  numerator : index → integers⟦X⟧
  /-- Laurent-series point of `ExternalAlgebra B R`. -/
  point : ExternalAlgebra B R →+* K⸨X⸩
  /-- Compatibility of `point` on base scalars `R`. -/
  point_scalar : ∀ a, point (algebraMap R _ a) =
    integralSeries integers (PowerSeries.C (scalars a))
  /-- Numerator/denominator representation of `point` on every generating `squareSymbol`. -/
  point_generator : ∀ j, point (squareSymbol (universal B R) R (word j).1 (word j).2) =
    integralSeries integers (numerator j) / integralSeries integers (PowerSeries.X ^ bound)
  /-- Low coefficients (`n < bound`) of every numerator vanish in the residue field. -/
  low_residue_zero : ∀ j n, n < bound → IsLocalRing.residue integers ((numerator j).coeff n) = 0
  /-- Top coefficient (`n = bound`) of every numerator reduces to the squared pin trace. -/
  top_residue_pin : ∀ j, residue (IsLocalRing.residue integers ((numerator j).coeff bound)) =
    algebraMap k L (tr (pin.ρ (word j).1 (word j).2.eval) ^ 2)

attribute [instance] ExternalValuationSetup.indexFinite

namespace ExternalValuationSetup

variable {pin : MatchedPinData k B} [IsAlgClosed K] [IsAlgClosed L]
variable (S : ExternalValuationSetup pin R K L)

/-- Every low coefficient (`n < S.bound`) of every generator numerator vanishes identically in
`S.integers` (`ExternalPoles.external_low_coeff_zero`). -/
theorem low_coeff_zero (j : S.index) {n : ℕ} (hn : n < S.bound) :
    (S.numerator j).coeff n = 0 :=
  external_low_coeff_zero pin S.rigid S.realizable S.word S.generates S.integers S.scalars
    S.residue S.bound S.numerator S.point S.point_scalar S.point_generator S.low_residue_zero
    S.top_residue_pin j n hn

/-- Every generator numerator `S.numerator j` is divisible by `PowerSeries.X ^ S.bound` in
`S.integers⟦X⟧`. -/
theorem X_pow_dvd_numerator (j : S.index) :
    PowerSeries.X ^ S.bound ∣ S.numerator j :=
  PowerSeries.X_pow_dvd_iff.mpr fun _ hn ↦ S.low_coeff_zero j hn

/-- Every element `z : ExternalAlgebra B R` has a unique integral power series `v ∈ S.integers⟦X⟧`
representing `S.point z` (`ExternalIntegrality.external_integral_series` +
`ExternalPoles.integralSeries_injective`). -/
theorem existsUnique_integral_series (z : ExternalAlgebra B R) :
    ∃! v : S.integers⟦X⟧, integralSeries S.integers v = S.point z := by
  obtain ⟨v, hv⟩ := external_integral_series pin S.rigid S.realizable S.word S.generates
    S.integers S.scalars S.residue S.bound S.numerator S.point S.point_scalar S.point_generator
    S.low_residue_zero S.top_residue_pin z
  exact ⟨v, hv, fun w hw ↦ integralSeries_injective S.integers (hw.trans hv.symm)⟩

/-- The unique integral power series in `S.integers⟦X⟧` representing `S.point z`. -/
def integralLift (z : ExternalAlgebra B R) : S.integers⟦X⟧ :=
  Classical.choose (S.existsUnique_integral_series z)

/-- Specification of `S.integralLift z`:
`integralSeries S.integers (S.integralLift z) = S.point z`. -/
@[simp]
theorem integralSeries_integralLift (z : ExternalAlgebra B R) :
    integralSeries S.integers (S.integralLift z) = S.point z :=
  (Classical.choose_spec (S.existsUnique_integral_series z)).1

/-- Uniqueness characterization of `S.integralLift z`. -/
theorem eq_integralLift_of_integralSeries_eq {z : ExternalAlgebra B R} {v : S.integers⟦X⟧}
    (hv : integralSeries S.integers v = S.point z) :
    v = S.integralLift z :=
  (Classical.choose_spec (S.existsUnique_integral_series z)).2 v hv

/-- `S.integralLift` upgrades to a ring homomorphism `ExternalAlgebra B R →+* S.integers⟦X⟧`
factoring `S.point` through `integralSeries S.integers`. -/
def integralLiftHom : ExternalAlgebra B R →+* S.integers⟦X⟧ where
  toFun := S.integralLift
  map_one' := (S.eq_integralLift_of_integralSeries_eq
    ((integralSeries S.integers).map_one.trans S.point.map_one.symm)).symm
  map_mul' x y := (S.eq_integralLift_of_integralSeries_eq (by
    rw [(integralSeries S.integers).map_mul, S.integralSeries_integralLift,
      S.integralSeries_integralLift, S.point.map_mul])).symm
  map_zero' := (S.eq_integralLift_of_integralSeries_eq
    ((integralSeries S.integers).map_zero.trans S.point.map_zero.symm)).symm
  map_add' x y := (S.eq_integralLift_of_integralSeries_eq (by
    rw [(integralSeries S.integers).map_add, S.integralSeries_integralLift,
      S.integralSeries_integralLift, S.point.map_add])).symm

/-- On base scalars `a : R`, `S.integralLiftHom` equals `PowerSeries.C (S.scalars a)`. -/
@[simp]
theorem integralLiftHom_algebraMap (a : R) :
    S.integralLiftHom (algebraMap R _ a) = PowerSeries.C (S.scalars a) :=
  (S.eq_integralLift_of_integralSeries_eq (S.point_scalar a).symm).symm

/-- For every generator `j`, the constant coefficient of `S.integralLiftHom` at generator `j`
equals the degree-`S.bound` coefficient `(S.numerator j).coeff S.bound`. -/
theorem integralLiftHom_generator_coeff_zero (j : S.index) :
    (S.integralLiftHom (squareSymbol (universal B R) R (S.word j).1 (S.word j).2)).coeff 0 =
      (S.numerator j).coeff S.bound := by
  have hden := integralSeries_X_pow_ne_zero S.integers S.bound
  have hmul : integralSeries S.integers (S.numerator j) =
      integralSeries S.integers
        (PowerSeries.X ^ S.bound *
          S.integralLiftHom (squareSymbol (universal B R) R (S.word j).1 (S.word j).2)) := by
    rw [(integralSeries S.integers).map_mul, show S.integralLiftHom _ = S.integralLift _ from rfl,
      S.integralSeries_integralLift, S.point_generator, mul_div_cancel₀ _ hden]
  have hpow : S.numerator j =
      PowerSeries.X ^ S.bound *
        S.integralLiftHom (squareSymbol (universal B R) R (S.word j).1 (S.word j).2) :=
    integralSeries_injective S.integers hmul
  have hc := congrArg (fun f : S.integers⟦X⟧ ↦ f.coeff (0 + S.bound)) hpow
  rw [PowerSeries.coeff_X_pow_mul, zero_add] at hc
  exact hc.symm

/-- Complete principal-part vanishing on the entire `ExternalAlgebra B R`: for EVERY
`z : ExternalAlgebra B R` and EVERY negative integer `n < 0`, `(S.point z).coeff n = 0`. -/
theorem point_coeff_zero_of_neg (z : ExternalAlgebra B R) {n : ℤ} (hn : n < 0) :
    (S.point z).coeff n = 0 := by
  rw [← S.integralSeries_integralLift z]
  exact integralSeries_coeff_of_neg S.integers (S.integralLift z) hn

/-- Complete Taylor-coefficient integrality on the entire `ExternalAlgebra B R`: for EVERY
`z : ExternalAlgebra B R` and EVERY `n : ℕ`, `(S.point z).coeff (n : ℤ) ∈ S.integers`. -/
theorem point_coeff_mem_integers (z : ExternalAlgebra B R) (n : ℕ) :
    (S.point z).coeff (n : ℤ) ∈ S.integers := by
  rw [← S.integralSeries_integralLift z, integralSeries_coeff_natCast]
  exact ((S.integralLift z).coeff n).property

/-- **Cross-leaf Constant-Term Pin Identification (`ReducedPoint` + `ExternalPoles` +
`ExternalIntegrality`):**
the ring homomorphism `ExternalAlgebra B R →+* L` sending every `z` to the residue-field image of
the constant coefficient `(S.integralLiftHom z).coeff 0` equals the universal pin point `π` from
`ReducedPoint.exists_pin_point` on EVERY element of `ExternalAlgebra B R` (not merely the finite
generating family `S.word`)! -/
theorem const_coeff_residue_eq_pin_point :
    ∃ π : ExternalAlgebra B R →+* L,
      (∀ a, π (algebraMap R _ a) = S.residue (IsLocalRing.residue S.integers (S.scalars a))) ∧
      (∀ i e, π (squareSymbol (universal B R) R i e) =
        algebraMap k L (tr (pin.ρ i e.eval) ^ 2)) ∧
      (∀ z : ExternalAlgebra B R,
        S.residue (IsLocalRing.residue S.integers ((S.integralLiftHom z).coeff 0)) = π z) := by
  let baseL : R →+* L := S.residue.comp ((IsLocalRing.residue S.integers).comp S.scalars)
  obtain ⟨π, hπC, hπ⟩ := exists_pin_point pin baseL
  let ev₀ : ExternalAlgebra B R →+* L :=
    (S.residue.comp (IsLocalRing.residue S.integers)).comp
      ((PowerSeries.constantCoeff (R := S.integers)).comp S.integralLiftHom)
  have hev_apply (z : ExternalAlgebra B R) :
      ev₀ z = S.residue (IsLocalRing.residue S.integers ((S.integralLiftHom z).coeff 0)) := by
    simp only [ev₀, RingHom.comp_apply, ← PowerSeries.coeff_zero_eq_constantCoeff]
  have hevC : ∀ a : R, ev₀ (algebraMap R _ a) = baseL a := by
    intro a
    simp only [ev₀, baseL, RingHom.comp_apply, S.integralLiftHom_algebraMap,
      PowerSeries.constantCoeff_C]
  have hevGen : ∀ j : S.index,
      ev₀ (squareSymbol (universal B R) R (S.word j).1 (S.word j).2) =
        π (squareSymbol (universal B R) R (S.word j).1 (S.word j).2) := by
    intro j
    rw [hev_apply, S.integralLiftHom_generator_coeff_zero j, S.top_residue_pin j, hπ]
  have heq : ev₀ = π := pin_point_unique_on_generators S.word S.generates baseL hevC hπC hevGen
  refine ⟨π, hπC, hπ, fun z ↦ ?_⟩
  rw [← hev_apply z]
  exact congrFun (congrArg DFunLike.coe heq) z

/-- Corollary of `const_coeff_residue_eq_pin_point`: for EVERY external word `e` on EVERY bar `i`
(regardless of whether `(i, e)` appeared on the finite test list `S.word`), the constant
coefficient of its integral power series reduces modulo the valuation ideal to the exact squared
pin trace `algebraMap k L (tr (pin.ρ i e.eval) ^ 2)`. -/
theorem const_coeff_residue_squareSymbol (i : Fin 3) (e : ExternalWord B i) :
    S.residue (IsLocalRing.residue S.integers
      ((S.integralLiftHom (squareSymbol (universal B R) R i e)).coeff 0)) =
      algebraMap k L (tr (pin.ρ i e.eval) ^ 2) := by
  obtain ⟨π, -, hπ, hred⟩ := S.const_coeff_residue_eq_pin_point
  rw [hred, hπ]

/-- Constructing a `PinSeriesReading pin c q` from an `ExternalValuationSetup` for ANY coefficient
family `c : ℤ → A` read at ANY element `z : ExternalAlgebra B R` via a ring homomorphism
`eval : A →+* K` with `RingHom.ker eval ≤ q`. -/
def toPinSeriesReading {A : Type} [CommRing A] {c : ℤ → A} {q : Ideal A}
    (eval : A →+* K) (hker : RingHom.ker eval ≤ q) (z : ExternalAlgebra B R)
    (hreads : ∀ n : ℤ, eval (c n) = (S.point z).coeff n) :
    PinSeriesReading pin c q where
  base := R
  baseRing := inferInstance
  field := K
  isField := inferInstance
  closed := inferInstance
  pinField := L
  isPinField := inferInstance
  pinClosed := inferInstance
  pinAlgebra := inferInstance
  realizable := S.realizable
  index := S.index
  finite := S.indexFinite
  word := S.word
  generates := S.generates
  integers := S.integers
  scalars := S.scalars
  residue := S.residue
  bound := S.bound
  numerator := S.numerator
  point := S.point
  point_scalar := S.point_scalar
  point_generator := S.point_generator
  low := S.low_residue_zero
  top := S.top_residue_pin
  eval := eval
  ker_le := hker
  element := z
  reads := hreads

end ExternalValuationSetup

section PinSeriesReadingAPI

variable {B : BarGroups} {k A : Type} [Field k] [CharZero k] [CommRing A]

/-- Transporting a `PinSeriesReading pin c q` to any larger ideal `q' ≥ q`. -/
def pinSeriesReadingOfLe {pin : MatchedPinData k B} {c : ℤ → A} {q q' : Ideal A}
    (D : PinSeriesReading pin c q) (hle : q ≤ q') :
    PinSeriesReading pin c q' :=
  { D with ker_le := D.ker_le.trans hle }

/-- Under affine-line rigidity, `D.eval (c n) = 0` for every negative Laurent order `n < 0`. -/
theorem pinSeriesReading_eval_eq_zero_of_neg {pin : MatchedPinData k B} (rigid : pin.AffineRigid)
    {c : ℤ → A} {q : Ideal A} (D : PinSeriesReading pin c q) {n : ℤ} (hn : n < 0) :
    D.eval (c n) = 0 := by
  obtain ⟨v, hv⟩ := external_integral_series pin rigid D.realizable D.word D.generates
    D.integers D.scalars D.residue D.bound D.numerator D.point D.point_scalar
    D.point_generator D.low D.top D.element
  rw [D.reads, ← hv]
  exact integralSeries_coeff_of_neg D.integers v hn

/-- Under affine-line rigidity, `D.eval (c (n : ℤ)) ∈ D.integers` for every nonnegative order
`n : ℕ`. -/
theorem pinSeriesReading_eval_mem_integers {pin : MatchedPinData k B} (rigid : pin.AffineRigid)
    {c : ℤ → A} {q : Ideal A} (D : PinSeriesReading pin c q) (n : ℕ) :
    D.eval (c (n : ℤ)) ∈ D.integers := by
  obtain ⟨v, hv⟩ := external_integral_series pin rigid D.realizable D.word D.generates
    D.integers D.scalars D.residue D.bound D.numerator D.point D.point_scalar
    D.point_generator D.low D.top D.element
  rw [D.reads, ← hv, integralSeries_coeff_natCast]
  exact (v.coeff n).property

/-- Under affine-line rigidity, the entire principal-part ideal spanned by `{c n | n < 0}` lies
inside `RingHom.ker D.eval`, and hence inside `q`. -/
theorem pinSeriesReading_principalPart_span_le {pin : MatchedPinData k B} (rigid : pin.AffineRigid)
    {c : ℤ → A} {q : Ideal A} (D : PinSeriesReading pin c q) :
    Ideal.span {a : A | ∃ n : ℤ, n < 0 ∧ a = c n} ≤ RingHom.ker D.eval ∧
      Ideal.span {a : A | ∃ n : ℤ, n < 0 ∧ a = c n} ≤ q := by
  have hker : Ideal.span {a : A | ∃ n : ℤ, n < 0 ∧ a = c n} ≤ RingHom.ker D.eval := by
    rw [Ideal.span_le]
    rintro a ⟨n, hn, rfl⟩
    exact pinSeriesReading_eval_eq_zero_of_neg rigid D hn
  exact ⟨hker, hker.trans D.ker_le⟩

/-- **Section 4 Bundled Package (`ExternalIntegralityPackage`):**
unifies Leaves 12–14 (`ReducedPoint`, `ExternalPoles`, `ExternalIntegrality`) for a matched pin
`pin : MatchedPinData k B`, bundling an `ExternalValuationSetup pin R K L` together with the
universal pin specialization `pinHom : ExternalAlgebra B R →+* L` matching the constant-term
reduction of every external integral power series. -/
structure ExternalIntegralityPackage (B : BarGroups) (R K k L : Type)
    [CommRing R] [Field K] [IsAlgClosed K] [Field k] [CharZero k]
    [Field L] [IsAlgClosed L] [Algebra k L] where
  /-- The underlying matched pin datum. -/
  pin : MatchedPinData k B
  /-- Single-centre valuation setup on `ExternalAlgebra B R`. -/
  setup : ExternalValuationSetup pin R K L
  /-- The universal pin homomorphism `ExternalAlgebra B R →+* L`. -/
  pinHom : ExternalAlgebra B R →+* L
  /-- Agreement of `pinHom` on base scalars `R`. -/
  pinHom_scalar : ∀ a : R,
    pinHom (algebraMap R _ a) =
      setup.residue (IsLocalRing.residue setup.integers (setup.scalars a))
  /-- Agreement of `pinHom` on every external squared-trace symbol. -/
  pinHom_squareSymbol : ∀ i e,
    pinHom (squareSymbol (universal B R) R i e) =
      algebraMap k L (tr (pin.ρ i e.eval) ^ 2)
  /-- Exact match between constant-term reduction and `pinHom` on all of `ExternalAlgebra B R`. -/
  const_term_reduces_to_pinHom : ∀ z : ExternalAlgebra B R,
    setup.residue (IsLocalRing.residue setup.integers ((setup.integralLiftHom z).coeff 0)) =
      pinHom z

namespace ExternalIntegralityPackage

variable {B : BarGroups} {R K k L : Type}
  [CommRing R] [Field K] [IsAlgClosed K] [Field k] [CharZero k]
  [Field L] [IsAlgClosed L] [Algebra k L]

/-- Canonical constructor of `ExternalIntegralityPackage` from any `ExternalValuationSetup`. -/
def ofSetup {pin : MatchedPinData k B} (S : ExternalValuationSetup pin R K L) :
    ExternalIntegralityPackage B R K k L := by
  let h := S.const_coeff_residue_eq_pin_point
  exact {
    pin := pin
    setup := S
    pinHom := Classical.choose h
    pinHom_scalar := (Classical.choose_spec h).1
    pinHom_squareSymbol := (Classical.choose_spec h).2.1
    const_term_reduces_to_pinHom := (Classical.choose_spec h).2.2
  }

/-- Any coefficient family `c : ℤ → A` read at any element `z : ExternalAlgebra B R` via a ring
homomorphism `eval : A →+* K` with `RingHom.ker eval ≤ q` has its entire principal part inside `q`,
and every nonnegative Taylor coefficient maps into `P.setup.integers`. -/
theorem reading_regularity (P : ExternalIntegralityPackage B R K k L)
    {A : Type} [CommRing A] {c : ℤ → A} {q : Ideal A}
    (eval : A →+* K) (hker : RingHom.ker eval ≤ q) (z : ExternalAlgebra B R)
    (hreads : ∀ n : ℤ, eval (c n) = (P.setup.point z).coeff n) :
    (∀ n : ℤ, n < 0 → c n ∈ q) ∧
    (Ideal.span {a : A | ∃ n : ℤ, n < 0 ∧ a = c n} ≤ q) ∧
    (∀ n : ℕ, eval (c (n : ℤ)) ∈ P.setup.integers) := by
  let D : PinSeriesReading P.pin c q := P.setup.toPinSeriesReading eval hker z hreads
  refine ⟨fun n hn ↦ D.mem_of_neg P.setup.rigid hn,
    (pinSeriesReading_principalPart_span_le P.setup.rigid D).2,
    fun n ↦ pinSeriesReading_eval_mem_integers P.setup.rigid D n⟩

/-- No low coefficient (`n < d`) of any rescaled external generator family can have a unit
quotient over any scale of zero residue (`ReducedPoint.no_unit_low_coefficient`). -/
theorem no_unit_low_coeff_obstruction (P : ExternalIntegralityPackage B R K k L)
    {O F : Type} [CommRing O] [IsDomain O] [Field F]
    (embed : O⟦X⟧ →+* F) (hinj : Function.Injective embed) (base : R →+* O)
    (res : O →+* L) (b : O) (hb : b ≠ 0) (hbr : res b = 0) (d : ℕ)
    (A : P.setup.index → O⟦X⟧)
    (low : ∀ j n, n < d → b ^ (d - n) ∣ (A j).coeff n)
    (φ : ExternalAlgebra B R →+* F)
    (hC : ∀ a, φ (algebraMap R _ a) = embed (PowerSeries.C (base a)))
    (hX : ∀ j, embed (A j) = embed (PowerSeries.X ^ d) *
      φ (squareSymbol (universal B R) R (P.setup.word j).1 (P.setup.word j).2))
    (htop : ∀ j, res ((A j).coeff d) =
      algebraMap k L (tr (P.pin.ρ (P.setup.word j).1 (P.setup.word j).2.eval) ^ 2))
    (j : P.setup.index) {n : ℕ} (hn : n < d) {c : O}
    (hc : (A j).coeff n = b ^ (d - n) * c) : ¬ IsUnit c :=
  no_unit_low_coefficient P.pin P.setup.rigid P.setup.realizable P.setup.word P.setup.generates
    embed hinj base res b hb hbr d A low φ hC hX htop j hn hc

end ExternalIntegralityPackage

end PinSeriesReadingAPI

end ReducedPinAndPoleExclusion

end ExternalIntegralitySection

/-! ### 5. Master Assembly & Flagship Cross-Leaf Theorems -/

section MasterAssemblySection

open ExoticS4.Characters ExoticS4.Characters.Marking ExoticS4.Characters.Bombieri
open ExoticS4.Characters.SL2 ExoticS4.Characters.MatchedPoint
open ExoticS4.Characters.MatchedCoordinateRing

/-- **Top-Level Master Bundle (`PinSliceExternalIntegralityBombieriMaster`):**
unifies all four thematic packages and all fourteen `ExoticS4.Paper.Characters` leaf modules:
1. `sec1PinSlice`: `NormalizedPinSlicePackage` (`PinResidueTraces`, `PinResidueModel`, `PinSlice`,
   `PinTraceCharts`, `PinSliceModel`);
2. `sec2Counting`: `PinSliceCountingPackage` (`PinAffinePlaces`, `PinCurveCount`,
   `PinLargeOrderCount`);
3. `sec3Bombieri`: `BombieriCurveCountPackage` (`BombieriAuxiliary`, `BombieriTwists`,
   `BombieriDescent`);
4. `sec4Integrality`: `ExternalIntegralityPackage` (`ReducedPoint`, `ExternalPoles`,
   `ExternalIntegrality`). -/
structure PinSliceExternalIntegralityBombieriMaster.{uK, uι, uF, uC, uE, uk, uL, uFb, uG, uI}
    {K_res : Type uK} [Field K_res] [Algebra (ZMod 41) K_res]
    (M : PinResidueModelData.{uK, uι} K_res) (Q : Ideal M.residueAlgebra) [Q.IsPrime]
    (F_res : Type uF) [Field F_res] [Algebra (ZMod 41) F_res]
    [Algebra (M.residueAlgebra ⧸ Q) F_res]
    [IsScalarTower (ZMod 41) (M.residueAlgebra ⧸ Q) F_res]
    [IsFractionRing (M.residueAlgebra ⧸ Q) F_res]
    (C_res : Type uC) [CommRing C_res] [IsDomain C_res] [Algebra (ZMod 41) C_res]
    [Algebra (algebraicClosure (ZMod 41) F_res) C_res] [Algebra C_res F_res]
    [IsScalarTower (algebraicClosure (ZMod 41) F_res) C_res F_res]
    (B_cnt U_cnt F_cnt : Type) [Field B_cnt] [Finite B_cnt] [CharP B_cnt 41]
    [CommRing U_cnt] [IsDedekindDomain U_cnt] [Algebra B_cnt U_cnt]
    [Algebra.FiniteType B_cnt U_cnt] [Field F_cnt] [Algebra B_cnt F_cnt]
    [Algebra U_cnt F_cnt] [IsScalarTower B_cnt U_cnt F_cnt] [IsFractionRing U_cnt F_cnt]
    (k_b : Type uk) (L_b : Type uL) (F_b : Type uFb) (G_b : Type uG) (I_b : Type uI)
    [Field k_b] [Fintype k_b] [Field L_b] [Finite L_b]
    [Field F_b] [Algebra k_b L_b] [Algebra L_b F_b] [Algebra k_b F_b]
    [IsScalarTower k_b L_b F_b] [IsGalois k_b L_b] [Group G_b] [Fintype G_b] [Fintype I_b]
    (p_b : ℕ) [CharP k_b p_b]
    (B_ext : BarGroups) (R_ext K_ext k_ext L_ext : Type)
    [CommRing R_ext] [Field K_ext] [IsAlgClosed K_ext] [Field k_ext] [CharZero k_ext]
    [Field L_ext] [IsAlgClosed L_ext] [Algebra k_ext L_ext] where
  /-- Section 1 package: mod-41 residue pin algebra, curve slice, normalization & trace charts. -/
  sec1PinSlice : NormalizedPinSlicePackage.{uK, uι, uF, uC, uE} M Q F_res C_res
  /-- Section 2 package: Dedekind affine places, usable point count & large-order exclusion. -/
  sec2Counting : PinSliceCountingPackage B_cnt U_cnt F_cnt
  /-- Section 3 package: Stepanov–Bombieri auxiliary, twists & Frobenius Galois descent. -/
  sec3Bombieri : BombieriCurveCountPackage k_b L_b F_b G_b I_b p_b
  /-- Section 4 package: reduced pin point, pole exclusion & external Laurent integrality. -/
  sec4Integrality : ExternalIntegralityPackage B_ext R_ext K_ext k_ext L_ext

open scoped Classical in
/-- **Master Theorem 1 (Section 1 — Mod-41 Residue Model, Slicing, Normalization & Trace Charts):**
unifies Leaves 1–5 (`PinResidueTraces`, `PinResidueModel`, `PinSlice`, `PinTraceCharts`,
`PinSliceModel`): from any `PinResidueModelData K`, simultaneously produces a curve prime `Q`,
fraction field `F`, normalized affine model `C`, and `NormalizedPinSlicePackage M Q F C` whose
exact constant field has characteristic `41`, whose normalized model and common principal open
remain integral domains after arbitrary field base change, whose every point preserves nonvanishing
of the open factor and unitness of all four shared-meridian eigenvalues, and whose every zone and
cycle trace has finite rank-bounded fibers. -/
theorem master_mod41_residue_pin_slice_charts.{uK, uι, uE}
    {K : Type uK} [Field K] [Algebra (ZMod 41) K]
    (M : PinResidueModelData.{uK, uι} K) :
    ∃ (Q : Ideal M.residueAlgebra) (_ : Q.IsPrime)
      (F : Type uK) (_ : Field F) (_ : Algebra (ZMod 41) F)
      (_ : Algebra (M.residueAlgebra ⧸ Q) F)
      (_ : IsScalarTower (ZMod 41) (M.residueAlgebra ⧸ Q) F)
      (_ : IsFractionRing (M.residueAlgebra ⧸ Q) F)
      (C : Type uK) (_ : CommRing C) (_ : IsDomain C) (_ : Algebra (ZMod 41) C)
      (_ : Algebra (algebraicClosure (ZMod 41) F) C) (_ : Algebra C F)
      (_ : IsScalarTower (algebraicClosure (ZMod 41) F) C F)
      (P : NormalizedPinSlicePackage.{uK, uι, uK, uK, uE} M Q F C),
      CharP P.constField 41 ∧
      (∀ (E : Type uE) [Field E] [Algebra P.constField E],
        IsDomain (C ⊗[P.constField] E) ∧
        IsDomain (P.openRing ⊗[P.constField] E)) ∧
      (∀ (E : Type uE) [Field E] [Algebra P.constField E] (x : P.openRing →ₐ[P.constField] E),
        let ev : M.residueAlgebra →+* E :=
          x.toRingHom.comp ((algebraMap C P.openRing).comp P.specialize.toRingHom)
        ev (pinResidueOpenFactor M.scalar M.matrix M.eigenvalue M.openFactor) ≠ 0 ∧
        ∀ i : Fin 4,
          IsUnit (ev (pinResidueEigenvalue M.scalar M.matrix M.eigenvalue M.openFactor i))) ∧
      (∀ (E : Type uE) [Field E] [Algebra P.constField E]
        (pts : Finset (P.openRing →ₐ[P.constField] E)) (i : Fin 6 ⊕ M.cycleIdx) (a : E),
        (pts.filter fun x ↦
          x (algebraMap C P.openRing (P.specialize (M.traceList i))) = a).card ≤
          pinTraceChartRank (P.traceChart i)) := by
  obtain ⟨Q, hQ, F, hFf, hFa1, hFa2, hFst, hFfr, C, hCr, hCd, hCa1, hCa2, hCaF, hCst, ⟨P⟩⟩ :=
    exists_normalizedPinSlicePackage.{uK, uι, uE} M
  exact ⟨Q, hQ, F, hFf, hFa1, hFa2, hFst, hFfr, C, hCr, hCd, hCa1, hCa2, hCaF, hCst, P,
    P.constField_charP,
    fun E _ _ ↦ P.baseChange_isDomain E,
    fun E _ _ x ↦ P.point_preserves_units x,
    fun E _ _ pts i a ↦ P.card_trace_fiber_le pts i a⟩

open scoped Classical in
/-- **Master Theorem 2 (Section 2 — Dedekind Affine Places, Usable Points & Large-Order
Meridians):**
unifies Leaves 4–8 (`PinTraceCharts`, `PinSliceModel`, `PinAffinePlaces`, `PinCurveCount`,
`PinLargeOrderCount`): given a `PinSliceCountingPackage B U F`, over every finite extension `E / B`
simultaneously guarantees base-change Dedekind integrality, existence of a primitive generator of
`E`, and—from any rational-place lower bound once `|E|` passes explicit genus/boundary/degree
thresholds—at least `|E| / 4 + 1` affine points `x : U →ₐ[B] E` whose six zone traces all generate
`E` and whose four shared split meridians all have eigenvalue-ratio order `> √|E| + 1`. -/
theorem master_affine_places_usable_large_order_count
    {B U F : Type} [Field B] [Finite B] [CharP B 41]
    [CommRing U] [IsDedekindDomain U] [Algebra B U] [Algebra.FiniteType B U]
    [Field F] [Algebra B F] [Algebra U F] [IsScalarTower B U F] [IsFractionRing U F]
    (P : PinSliceCountingPackage B U F)
    (E : Type) [Field E] [Fintype E] [Algebra B E] [IsDomain (E ⊗[B] U)] :
    IsDedekindDomain (E ⊗[B] U) ∧
    (∃ a : E, Subfield.closure {a} = ⊤) ∧
    (∀ (A g : ℕ) (pts : Finset (U →ₐ[B] E)),
      Nat.card (U →ₐ[B] E) ≤ pts.card →
      ∀ (S : Finset (Place E (FractionRing (E ⊗[B] U)))),
        (∀ Q ∈ S, Q.degree = 1) →
        Fintype.card E ≤ S.card + A + (2 * g) * Nat.sqrt (Fintype.card E) →
        16 * (2 * (g : ℝ) + 2 * ∑ i, (P.zoneDegree i : ℝ)) ^ 2 ≤ Fintype.card E →
        4 * ((P.uniformBoundary + A + 1 : ℕ) : ℝ) ≤ Fintype.card E →
        (4 * ((∑ j, (P.meridianDegree j : ℝ)) * (2 * 4 ^ 16))) ^ 4 ≤ Fintype.card E →
        (Fintype.card E : ℝ) / 4 + 1 ≤
          ((pts.filter fun x ↦
            (∀ i : Fin 6, Subfield.closure {x (P.zoneElement i)} = ⊤) ∧
            (∀ j : Fin 4, (Fintype.card E).sqrt + 1 <
              orderOf (Units.map x.toRingHom.toMonoidHom (P.meridianUnit j) ^ 2))).card : ℝ)) := by
  have : CharP E 41 := charP_of_injective_algebraMap (algebraMap B E).injective 41
  refine ⟨(P.baseChange_isDedekindDomain E).2, exists_generating_element_mod41, ?_⟩
  intro A g pts hpts S hS hplace hzone hbdry hmer
  exact P.card_usable_large_order_of_place_bound E A g pts hpts S hS hplace hzone hbdry hmer

open scoped Classical in
/-- **Master Theorem 3 (Section 3 — Bombieri Auxiliary, Twist Transfer & Frobenius Descent):**
unifies Leaves 6 and 9–11 (`PinAffinePlaces`, `BombieriAuxiliary`, `BombieriTwists`,
`BombieriDescent`): for any `BombieriCurveCountPackage k L F G I p`, simultaneously delivers:
1. the uniform Stepanov–Bombieri upper estimate on every non-`H` twist governed by `genus L F`;
2. the twist mass-conservation identity;
3. both the natural-number and real-valued Bombieri lower bounds on `fixedCosetCount H σ`;
4. transfer of that lower bound across any Dedekind affine chart `R_aff` and boundary `T` to a
   lower bound on `Nat.card (R_aff →ₐ[k] k)`. -/
theorem master_bombieri_auxiliary_twists_descent
    {k L F G I : Type*} [Field k] [Fintype k] [Field L] [Finite L] [Field F]
    [Algebra k L] [Algebra L F] [Algebra k F] [IsScalarTower k L F] [IsGalois k L]
    [Group G] [Fintype G] [Fintype I] {p : ℕ} [CharP k p]
    (P : BombieriCurveCountPackage k L F G I p) :
    (∀ γ ∉ P.subgroup, twistCount P.frobSub γ ≤
      Fintype.card k + bombieriErrorCoeff p (genus L F) * Nat.sqrt (Fintype.card k)) ∧
    ((∑ γ ∈ ((P.subgroup : Set G).toFinset)ᶜ, twistCount P.frobSub γ) +
      Nat.card P.subgroup * fixedCosetCount P.subgroup P.frobSub =
      Fintype.card I * Fintype.card G) ∧
    (Fintype.card k ≤
      fixedCosetCount P.subgroup P.frobSub +
        Nat.card (G ⧸ P.subgroup) * P.discardedBase +
        (Nat.card (G ⧸ P.subgroup) - 1) *
          (bombieriErrorCoeff p (genus L F) * Nat.sqrt (Fintype.card k))) ∧
    (∀ {R_aff F₀ : Type*} [CommRing R_aff] [IsDedekindDomain R_aff] [Algebra k R_aff]
      [Finite (R_aff →ₐ[k] k)] [Field F₀] [Algebra R_aff F₀] [Algebra k F₀]
      [IsScalarTower k R_aff F₀] [IsFractionRing R_aff F₀]
      (T S₀ : Finset (Place k F₀)),
      (∀ Q ∈ S₀, Q.degree = 1) →
      (∀ Q ∉ T, ∀ r : R_aff, algebraMap R_aff F₀ r ∈ Q.integers) →
      fixedCosetCount P.subgroup P.frobSub ≤ S₀.card →
      Fintype.card k ≤
        Nat.card (R_aff →ₐ[k] k) + (T.card + Nat.card (G ⧸ P.subgroup) * P.discardedBase) +
          (Nat.card (G ⧸ P.subgroup) - 1) *
            (bombieriErrorCoeff p (genus L F) * Nat.sqrt (Fintype.card k))) := by
  refine ⟨fun γ hγ ↦ P.twist_upper_bound hγ, P.twist_mass_identity,
    P.fixedCosetCount_lower_bound, ?_⟩
  intro R_aff F₀ _ _ _ _ _ _ _ _ _ T S₀ hS₀ hT hcoset
  exact affine_points_lower_bound_of_bombieri_twists p P.isFunctionField P.exact_constants
    P.subgroup P.frobSub P.discardedBase P.base_le P.twist_descent T S₀ hS₀ hT hcoset

/-- **Master Theorem 4 (Section 4 — Reduced Pin Point, Pole Exclusion & External Integrality):**
unifies Leaves 12–14 (`ReducedPoint`, `ExternalPoles`, `ExternalIntegrality`): for any
`ExternalIntegralityPackage B R K k L`, simultaneously establishes:
1. complete vanishing of all low numerator coefficients (`n < bound`) and `X ^ bound`-divisibility;
2. unique integral power-series realization, vanishing principal part (`n < 0`), integral Taylor
   coefficients (`n : ℕ`), and exact reduction of the constant term to `P.pinHom z` for EVERY
   element `z : ExternalAlgebra B R`;
3. exact pin-value reduction of the constant term on every external word `(i, e)`;
4. principal-part ideal containment inside `q` for every coefficient family read at any external
   element below `q`. -/
theorem master_reduced_pin_pole_exclusion_integrality
    {B : BarGroups} {R K k L : Type}
    [CommRing R] [Field K] [IsAlgClosed K] [Field k] [CharZero k]
    [Field L] [IsAlgClosed L] [Algebra k L]
    (P : ExternalIntegralityPackage B R K k L) :
    (∀ (j : P.setup.index) (n : ℕ), n < P.setup.bound → (P.setup.numerator j).coeff n = 0) ∧
    (∀ j : P.setup.index, PowerSeries.X ^ P.setup.bound ∣ P.setup.numerator j) ∧
    (∀ z : ExternalAlgebra B R,
      (∃! v : P.setup.integers⟦X⟧, integralSeries P.setup.integers v = P.setup.point z) ∧
      (∀ n : ℤ, n < 0 → (P.setup.point z).coeff n = 0) ∧
      (∀ n : ℕ, (P.setup.point z).coeff (n : ℤ) ∈ P.setup.integers) ∧
      (P.setup.residue (IsLocalRing.residue P.setup.integers
        ((P.setup.integralLiftHom z).coeff 0)) = P.pinHom z)) ∧
    (∀ (i : Fin 3) (e : ExternalWord B i),
      P.setup.residue (IsLocalRing.residue P.setup.integers
        ((P.setup.integralLiftHom (squareSymbol (universal B R) R i e)).coeff 0)) =
        algebraMap k L (tr (P.pin.ρ i e.eval) ^ 2)) ∧
    (∀ {A : Type} [CommRing A] {c : ℤ → A} {q : Ideal A}
      (eval : A →+* K) (_hker : RingHom.ker eval ≤ q) (z : ExternalAlgebra B R)
      (_hreads : ∀ n : ℤ, eval (c n) = (P.setup.point z).coeff n),
      (∀ n : ℤ, n < 0 → c n ∈ q) ∧
      (Ideal.span {a : A | ∃ n : ℤ, n < 0 ∧ a = c n} ≤ q) ∧
      (∀ n : ℕ, eval (c (n : ℤ)) ∈ P.setup.integers)) := by
  refine ⟨fun j n hn ↦ P.setup.low_coeff_zero j hn,
    fun j ↦ P.setup.X_pow_dvd_numerator j,
    fun z ↦ ⟨P.setup.existsUnique_integral_series z,
      fun n hn ↦ P.setup.point_coeff_zero_of_neg z hn,
      fun n ↦ P.setup.point_coeff_mem_integers z n,
      P.const_term_reduces_to_pinHom z⟩,
    fun i e ↦ by rw [P.const_term_reduces_to_pinHom, P.pinHom_squareSymbol],
    fun eval hker z hreads ↦ P.reading_regularity eval hker z hreads⟩

open scoped Classical in
/-- **Flagship Capstone Theorem (Paper X §§3.4–3.5 & §5.1 — All 14 `Paper.Characters` Leaves):**
from a single `PinSliceExternalIntegralityBombieriMaster`, simultaneously delivers all four
integrated pillars across all fourteen leaf modules:
1. **Mod-41 Residue Pin Slice & Trace Charts (`PinResidueTraces`, `PinResidueModel`, `PinSlice`,
   `PinTraceCharts`, `PinSliceModel`):** characteristic-41 exact constant field, base-change
   integrality of both the normalized model and its common principal open, unit preservation on
   the open factor and four shared meridians, and rank-bounded trace fibers for all zone and
   cycle traces;
2. **Affine Places, Usable Points & Large-Order Meridians (`PinAffinePlaces`, `PinCurveCount`,
   `PinLargeOrderCount`):** Dedekind base change and `≥ |E| / 4 + 1` usable + large-order points
   from rational-place lower bounds over any sufficiently large finite extension `E / B_cnt`;
3. **Bombieri Curve Counting (`BombieriAuxiliary`, `BombieriTwists`, `BombieriDescent`):**
   uniform Stepanov–Bombieri twist upper bounds governed by the geometric genus and the
   intermediate-cover lower bound on `fixedCosetCount`;
4. **Reduced Pin Pole Exclusion & External Integrality (`ReducedPoint`, `ExternalPoles`,
   `ExternalIntegrality`):** vanishing low numerator coefficients, universal integral series with
   vanishing principal part and exact pin constant-term reduction on all of `ExternalAlgebra`, and
   principal-part containment inside `q` for every `PinSeriesReading`. -/
theorem capstone_pin_slice_external_integrality_bombieri.{uK, uι, uF, uC, uE, uk, uL, uFb, uG, uI}
    {K_res : Type uK} [Field K_res] [Algebra (ZMod 41) K_res]
    {M : PinResidueModelData.{uK, uι} K_res} {Q : Ideal M.residueAlgebra} [Q.IsPrime]
    {F_res : Type uF} [Field F_res] [Algebra (ZMod 41) F_res]
    [Algebra (M.residueAlgebra ⧸ Q) F_res]
    [IsScalarTower (ZMod 41) (M.residueAlgebra ⧸ Q) F_res]
    [IsFractionRing (M.residueAlgebra ⧸ Q) F_res]
    {C_res : Type uC} [CommRing C_res] [IsDomain C_res] [Algebra (ZMod 41) C_res]
    [Algebra (algebraicClosure (ZMod 41) F_res) C_res] [Algebra C_res F_res]
    [IsScalarTower (algebraicClosure (ZMod 41) F_res) C_res F_res]
    {B_cnt U_cnt F_cnt : Type} [Field B_cnt] [Finite B_cnt] [CharP B_cnt 41]
    [CommRing U_cnt] [IsDedekindDomain U_cnt] [Algebra B_cnt U_cnt]
    [Algebra.FiniteType B_cnt U_cnt] [Field F_cnt] [Algebra B_cnt F_cnt]
    [Algebra U_cnt F_cnt] [IsScalarTower B_cnt U_cnt F_cnt] [IsFractionRing U_cnt F_cnt]
    {k_b : Type uk} {L_b : Type uL} {F_b : Type uFb} {G_b : Type uG} {I_b : Type uI}
    [Field k_b] [Fintype k_b] [Field L_b] [Finite L_b]
    [Field F_b] [Algebra k_b L_b] [Algebra L_b F_b] [Algebra k_b F_b]
    [IsScalarTower k_b L_b F_b] [IsGalois k_b L_b] [Group G_b] [Fintype G_b] [Fintype I_b]
    {p_b : ℕ} [CharP k_b p_b]
    {B_ext : BarGroups} {R_ext K_ext k_ext L_ext : Type}
    [CommRing R_ext] [Field K_ext] [IsAlgClosed K_ext] [Field k_ext] [CharZero k_ext]
    [Field L_ext] [IsAlgClosed L_ext] [Algebra k_ext L_ext]
    (X : PinSliceExternalIntegralityBombieriMaster.{uK, uι, uF, uC, uE, uk, uL, uFb, uG, uI}
      M Q F_res C_res B_cnt U_cnt F_cnt k_b L_b F_b G_b I_b p_b
      B_ext R_ext K_ext k_ext L_ext) :
    -- (1) Mod-41 residue pin slice: char-41 constants, geometric integrality, unit & fiber control
    (CharP X.sec1PinSlice.constField 41 ∧
      (∀ (E : Type uE) [Field E] [Algebra X.sec1PinSlice.constField E],
        IsDomain (C_res ⊗[X.sec1PinSlice.constField] E) ∧
        IsDomain (X.sec1PinSlice.openRing ⊗[X.sec1PinSlice.constField] E)) ∧
      (∀ (E : Type uE) [Field E] [Algebra X.sec1PinSlice.constField E]
        (pts : Finset (X.sec1PinSlice.openRing →ₐ[X.sec1PinSlice.constField] E))
        (i : Fin 6 ⊕ M.cycleIdx) (a : E),
        (pts.filter fun x ↦
          x (algebraMap C_res X.sec1PinSlice.openRing
            (X.sec1PinSlice.specialize (M.traceList i))) = a).card ≤
          pinTraceChartRank (X.sec1PinSlice.traceChart i))) ∧
    -- (2) Affine places + usable & large-order meridian point count over finite extensions
    (∀ (E : Type) [Field E] [Fintype E] [Algebra B_cnt E] [IsDomain (E ⊗[B_cnt] U_cnt)],
      IsDedekindDomain (E ⊗[B_cnt] U_cnt) ∧
      ∀ (A g : ℕ) (pts : Finset (U_cnt →ₐ[B_cnt] E)),
        Nat.card (U_cnt →ₐ[B_cnt] E) ≤ pts.card →
        ∀ (S : Finset (Place E (FractionRing (E ⊗[B_cnt] U_cnt)))),
          (∀ P ∈ S, P.degree = 1) →
          Fintype.card E ≤ S.card + A + (2 * g) * Nat.sqrt (Fintype.card E) →
          16 * (2 * (g : ℝ) + 2 * ∑ i, (X.sec2Counting.zoneDegree i : ℝ)) ^ 2 ≤ Fintype.card E →
          4 * ((X.sec2Counting.uniformBoundary + A + 1 : ℕ) : ℝ) ≤ Fintype.card E →
          (4 * ((∑ j, (X.sec2Counting.meridianDegree j : ℝ)) * (2 * 4 ^ 16))) ^ 4 ≤ Fintype.card E →
          (Fintype.card E : ℝ) / 4 + 1 ≤
            ((pts.filter fun x ↦
              (∀ i : Fin 6, Subfield.closure {x (X.sec2Counting.zoneElement i)} = ⊤) ∧
              (∀ j : Fin 4, (Fintype.card E).sqrt + 1 <
                orderOf (Units.map x.toRingHom.toMonoidHom
                  (X.sec2Counting.meridianUnit j) ^ 2))).card : ℝ)) ∧
    -- (3) Bombieri auxiliary upper twist bounds & intermediate-cover lower bound
    ((∀ γ ∉ X.sec3Bombieri.subgroup,
        twistCount X.sec3Bombieri.frobSub γ ≤
          Fintype.card k_b + bombieriErrorCoeff p_b (genus L_b F_b) * Nat.sqrt (Fintype.card k_b)) ∧
      Fintype.card k_b ≤
        fixedCosetCount X.sec3Bombieri.subgroup X.sec3Bombieri.frobSub +
          Nat.card (G_b ⧸ X.sec3Bombieri.subgroup) * X.sec3Bombieri.discardedBase +
          (Nat.card (G_b ⧸ X.sec3Bombieri.subgroup) - 1) *
            (bombieriErrorCoeff p_b (genus L_b F_b) * Nat.sqrt (Fintype.card k_b))) ∧
    -- (4) External pole exclusion, universal integrality, pin reduction & reading regularity
    ((∀ (j : X.sec4Integrality.setup.index) (n : ℕ), n < X.sec4Integrality.setup.bound →
        (X.sec4Integrality.setup.numerator j).coeff n = 0) ∧
      (∀ z : ExternalAlgebra B_ext R_ext,
        (∀ n : ℤ, n < 0 → (X.sec4Integrality.setup.point z).coeff n = 0) ∧
        (∀ n : ℕ, (X.sec4Integrality.setup.point z).coeff (n : ℤ) ∈
          X.sec4Integrality.setup.integers) ∧
        (X.sec4Integrality.setup.residue (IsLocalRing.residue X.sec4Integrality.setup.integers
          ((X.sec4Integrality.setup.integralLiftHom z).coeff 0)) =
          X.sec4Integrality.pinHom z)) ∧
      (∀ {A : Type} [CommRing A] {c : ℤ → A} {q : Ideal A}
        (eval : A →+* K_ext) (_hker : RingHom.ker eval ≤ q) (z : ExternalAlgebra B_ext R_ext)
        (_hreads : ∀ n : ℤ, eval (c n) = (X.sec4Integrality.setup.point z).coeff n),
        ∀ n : ℤ, n < 0 → c n ∈ q)) := by
  have h4 := master_reduced_pin_pole_exclusion_integrality X.sec4Integrality
  refine ⟨⟨X.sec1PinSlice.constField_charP,
      fun E _ _ ↦ X.sec1PinSlice.baseChange_isDomain E,
      fun E _ _ pts i a ↦ X.sec1PinSlice.card_trace_fiber_le pts i a⟩,
    ?_,
    ⟨fun γ hγ ↦ X.sec3Bombieri.twist_upper_bound hγ,
      X.sec3Bombieri.fixedCosetCount_lower_bound⟩,
    ⟨h4.1,
      fun z ↦ ⟨(h4.2.2.1 z).2.1, (h4.2.2.1 z).2.2.1, (h4.2.2.1 z).2.2.2⟩,
      fun eval hker z hreads ↦ (h4.2.2.2.2 eval hker z hreads).1⟩⟩
  intro E _ _ _ _
  have h2 := master_affine_places_usable_large_order_count X.sec2Counting E
  exact ⟨h2.1, h2.2.2⟩

end MasterAssemblySection

end ExoticS4.Paper.Characters.PinSliceExternalIntegralityBombieriAssembly
