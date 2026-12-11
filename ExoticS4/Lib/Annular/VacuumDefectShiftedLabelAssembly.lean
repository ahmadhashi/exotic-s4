module

public import ExoticS4.Lib.Annular.VacuumExt
public import ExoticS4.Lib.Annular.VacuumSections
public import ExoticS4.Lib.Annular.VacuumLifts
public import ExoticS4.Lib.Annular.VacuumCharacters
public import ExoticS4.Lib.Annular.RotationCycles
public import ExoticS4.Lib.Annular.RationalTensor
public import ExoticS4.Lib.Annular.Defect
public import ExoticS4.Lib.Annular.DefectBound
public import ExoticS4.Lib.Annular.EvenShift
public import ExoticS4.Lib.Annular.LabelGeneration
public import ExoticS4.Lib.Annular.RepresentedLabels
public import ExoticS4.Lib.Annular.CutFiber
public import ExoticS4.Lib.Annular.ShiftedCut
public import ExoticS4.Lib.Annular.BandMateComparison
public import ExoticS4.Lib.Annular.IdentityBandCut

/-!
# Vacuum-lift chain, realization defect bounds, shifted-label cut fibers & band-cut assembly

Pure-library assembly unifying 15 `ExoticS4.Lib.Annular.*` leaf modules across five bridged
sections:

1. **Derived Annular Vacuum Ext, Sections, Lifts, Characters & Rotation Cycles**
   (`VacuumExt`, `VacuumSections`, `VacuumLifts`, `VacuumCharacters`, `RotationCycles`):
   Develops the evaluation and naturality calculus of `vacuumFixedEquiv`, transfers rational
   cohomology vanishing through `vacuumExtEquiv` and `vacuumConnectingEquiv` (including
   unconditional rank-two arc vanishing in characteristic zero), proves nontriviality of
   `D.vacuumUnit` and `D.defectUnit`, proves unconditional vanishing of `D.vacuumSections n`
   for `n < 0` and (in characteristic zero) `n = 1`, establishes the group-homomorphism calculus
   of `B.vacuumCharacter` and `B.characterLine`, and bridges `HasRotationCycles`,
   `VacuumLiftTests`, `cofiber_vacuum_vanishes`, and `invariants_of_vacuum_two`.
2. **Rational Tensor Products, Annular Realization Defect & Perverse Defect Bounds**
   (`RationalTensor`, `Defect`, `DefectBound`):
   Establishes the equivariant comodule tensor calculus (`tensorComoduleMap`, left/right unitors
   with `vacuumScalar`, braiding for commutative Hopf algebras, character-line multiplication
   `characterLine p ⊗ characterLine q ≅ characterLine (p + q)`, and monoidality of
   `B.forgetGrading`), develops the `unitComparison` and `DefectProjection` adjunction
   calculus, proves invariance of `CofiberBound` across distinguished triangles and low-degree
   defect cohomology pinning (`D.defect.IsGE 0`, `H¹(D.defect) = 0`, `H⁰(unit) ≅ H⁰(defect)`,
   `Hⁿ(defect) ≅ Hⁿ(Dplus)` for `n ≥ 2`), and bridges finite-test defect bounds with the
   Section 1 vacuum-vanishing chain.
3. **Even Internal Shift, Label Filtrations, Represented Labels & Shifted Cut Fibers**
   (`EvenShift`, `LabelGeneration`, `RepresentedLabels`, `CutFiber`, `ShiftedCut`):
   Builds the strict and derived even-shift functoriality (`evenShiftHom`,
   `rightModuleEvenShiftFunctor`, `derivedEvenShift`, additive and zero-shift isomorphisms),
   develops `LabelFiltration` closure under isomorphisms, single labels, and finite biproducts
   together with the full equivalence `HasFilteredCovers ↔ ∀ X, LabelFiltration`, establishes the
   `HeartLabelPresentation` classification and scalar-obstruction theory, proves shift-invariance
   of `derivedCutFiber` on all derived right modules, and evaluates cut fibers (both directly and
   through a quasi-fully faithful gluing functor) on chosen geometric heart labels.
4. **Normalized Band-Mate Comparison & Identity-Band Self-Gluing Cuts**
   (`BandMateComparison`, `IdentityBandCut`):
   Develops the `ClosedProjector` calculus (identity/zero projectors, strict functoriality,
   idempotence of `sandwich`, and `mapHom` functoriality), proves the full groupoid and
   sign-flip calculus of `changeBand`, `changeBandIso`, `changeBandSummands`, and `oppositeSign`
   (including perverse-cohomology isomorphisms via `perverseIso` and foam birth sign detection),
   constructs strict `GComplex.ChainIso` and `perverseIso` identifications for the identity-band
   self-gluing trace map at all bar lengths and length zero, and bridges identity-band cuts with
   change-of-band trace comparisons.
5. **Master Unifying Assembly Package & Flagship Cross-Leaf Theorems**:
   Bundles all four section packages into `VacuumDefectShiftedLabelMasterPackage` and proves
   end-to-end coherence and pipeline theorems uniting all 15 leaf modules.
-/

@[expose] public noncomputable section

namespace ExoticS4.Lib.Annular.VacuumDefectShiftedLabelAssembly

open CategoryTheory CategoryTheory.Category CategoryTheory.Limits DerivedCategory
open Pretriangulated TauCeti ExoticS4 ExoticS4.DGCat ExoticS4.Annular
open scoped TensorProduct ZeroObject ExoticS4.Annular

attribute [local instance 1100] Module.Free.of_divisionRing Module.Flat.of_free

/-! ## Section 1: Derived Annular Vacuum Ext, Sections, Lifts, Characters & Rotation Cycles -/

section VacuumLiftChain

section VacuumExtCalculus

variable {k H : Type} [Field k] [Ring H] [Bialgebra k H]

/-- Evaluating `vacuumFixedEquiv` at a morphism extracts its image on `1 : k`. -/
theorem vacuumFixedEquiv_apply (M : ComoduleCat k H) (f : vacuumScalar k H ⟶ M) :
    (vacuumFixedEquiv M f).val = f 1 := rfl

/-- The inverse of `vacuumFixedEquiv` sends a fixed vector to the map sending `1` to that vector. -/
theorem vacuumFixedEquiv_symm_apply_one (M : ComoduleCat k H)
    (x : Comodule.fixedSubcomodule k H M) :
    ((vacuumFixedEquiv M).symm x) 1 = x.val :=
  one_smul k x.val

/-- Scaling evaluation of the inverse of `vacuumFixedEquiv` on an arbitrary scalar `r : k`. -/
theorem vacuumFixedEquiv_symm_apply (M : ComoduleCat k H)
    (x : Comodule.fixedSubcomodule k H M) (r : k) :
    ((vacuumFixedEquiv M).symm x) r = r • x.val := rfl

/-- `vacuumFixedEquiv` is natural with respect to post-composition in `ComoduleCat k H`. -/
theorem vacuumFixedEquiv_naturality {M N : ComoduleCat k H}
    (f : vacuumScalar k H ⟶ M) (g : M ⟶ N) :
    (vacuumFixedEquiv N (f ≫ g)).val = g (vacuumFixedEquiv M f).val := rfl

/-- `vacuumFixedEquiv` is injective on morphisms out of the trivial comodule. -/
theorem vacuumFixedEquiv_injective (M : ComoduleCat k H) :
    Function.Injective (vacuumFixedEquiv (k := k) (H := H) M) :=
  (vacuumFixedEquiv M).injective

/-- Two morphisms out of `vacuumScalar k H` agree iff they agree on `1 : k`. -/
theorem vacuumScalar_hom_ext {M : ComoduleCat k H} {f g : vacuumScalar k H ⟶ M}
    (h : f 1 = g 1) : f = g :=
  (vacuumFixedEquiv M).injective (Subtype.ext h)

/-- Vanishing of morphisms from `vacuumScalar k H` to `M` is equivalent to vanishing of fixed
vectors in `M`. -/
theorem vacuumScalar_hom_subsingleton_iff (M : ComoduleCat k H) :
    Subsingleton (vacuumScalar k H ⟶ M) ↔
      ∀ v : M, v ∈ (Comodule.fixedSubcomodule k H M).toSubmodule → v = 0 := by
  constructor
  · intro hSub v hv
    have h0 : (⟨v, hv⟩ : Comodule.fixedSubcomodule k H M) = 0 := by
      have : Subsingleton (Comodule.fixedSubcomodule k H M) :=
        (vacuumFixedEquiv M).symm.injective.subsingleton
      exact Subsingleton.elim _ _
    exact congrArg Subtype.val h0
  · intro hFix
    have : Subsingleton (Comodule.fixedSubcomodule k H M) :=
      subsingleton_of_forall_eq 0 fun x => Subtype.ext (hFix x.val x.property)
    exact (vacuumFixedEquiv M).injective.subsingleton

/-- Evaluating `vacuumFixedEquiv` on a scalar multiple of the identity endomorphism of
`vacuumScalar k H` recovers the scalar. -/
theorem vacuumFixedEquiv_self_smul_id (r : k) :
    (vacuumFixedEquiv (vacuumScalar k H) (r • 𝟙 (vacuumScalar k H))).val = r := by
  change (r • (1 : k)) = r
  exact smul_eq_mul r 1 |>.trans (mul_one r)

/-- Endomorphisms of `vacuumScalar k H` are linearly equivalent to `k` via evaluation at `1`. -/
def vacuumEndEquiv (k H : Type) [Field k] [Ring H] [Bialgebra k H] :
    (vacuumScalar k H ⟶ vacuumScalar k H) ≃ₗ[k] k where
  toFun f := f 1
  invFun r := r • 𝟙 (vacuumScalar k H)
  left_inv f := vacuumScalar_hom_ext (by
    change (f 1) * (1 : k) = f 1
    exact mul_one _)
  right_inv r := by
    change r * (1 : k) = r
    exact mul_one r
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The endomorphism ring of `vacuumScalar k H` is nontrivial over every field. -/
theorem vacuumScalar_end_nontrivial :
    Nontrivial (vacuumScalar k H ⟶ vacuumScalar k H) :=
  (vacuumEndEquiv k H).symm.injective.nontrivial

/-- The identity endomorphism of `vacuumScalar k H` is nonzero. -/
theorem vacuumScalar_id_ne_zero : (𝟙 (vacuumScalar k H)) ≠ 0 := by
  intro h
  have h1 : (vacuumEndEquiv k H) (𝟙 (vacuumScalar k H)) = (vacuumEndEquiv k H) 0 :=
    congrArg _ h
  change (1 : k) = 0 at h1
  exact one_ne_zero h1

/-- Transfer subsingleton vanishing between derived self-Ext of the vacuum scalar and ordinary
rational cohomology via `vacuumExtEquiv`. -/
theorem vacuumExt_subsingleton_iff (n : ℕ) [HasExt.{0} (ComoduleCat k H)] :
    Subsingleton (Abelian.Ext.{0} (vacuumScalar k H) (vacuumScalar k H) n) ↔
      Subsingleton (ArcGroup.rationalCohomology k H n) :=
  ⟨fun _ => (vacuumExtEquiv (k := k) (H := H) n).symm.injective.subsingleton,
    fun _ => (vacuumExtEquiv (k := k) (H := H) n).injective.subsingleton⟩

/-- Transfer subsingleton vanishing between derived vacuum connecting maps and rational
cohomology in degree `n + 1`. -/
theorem vacuumConnecting_subsingleton_iff [HasDerivedCategory.{1} (ComoduleCat k H)] (n : ℕ) :
    Subsingleton ((singleFunctor (ComoduleCat k H) n).obj (vacuumScalar k H) ⟶
      ((singleFunctor (ComoduleCat k H) 0).obj (vacuumScalar k H))⟦(1 : ℤ)⟧) ↔
      Subsingleton (ArcGroup.rationalCohomology k H (n + 1)) :=
  ⟨fun _ => (vacuumConnectingEquiv (k := k) (H := H) n).symm.injective.subsingleton,
    fun _ => (vacuumConnectingEquiv (k := k) (H := H) n).injective.subsingleton⟩

/-- In characteristic zero, every positive-degree self-Ext of the `PGL₂` arc vacuum vanishes. -/
theorem vacuumExt_rankTwoArc_subsingleton [CharZero k]
    [HasExt.{0} (ComoduleCat k (ArcGroup.PGL2Arc k))] (n : ℕ) :
    Subsingleton (Abelian.Ext.{0} (vacuumScalar k (ArcGroup.PGL2Arc k))
      (vacuumScalar k (ArcGroup.PGL2Arc k)) (n + 1)) := by
  rw [vacuumExt_subsingleton_iff]
  exact ModuleCat.subsingleton_of_isZero ((ArcGroup.cohomologyOfRankTwoArcs k).2 two_ne_zero n)

/-- In characteristic zero, every nonnegative-degree vacuum connecting Hom space vanishes for the
rank-two arc group `PGL2Arc k`. -/
theorem vacuumConnecting_rankTwoArc_subsingleton [CharZero k]
    [HasDerivedCategory.{1} (ComoduleCat k (ArcGroup.PGL2Arc k))] (n : ℕ) :
    Subsingleton ((singleFunctor (ComoduleCat k (ArcGroup.PGL2Arc k)) n).obj
        (vacuumScalar k (ArcGroup.PGL2Arc k)) ⟶
      ((singleFunctor (ComoduleCat k (ArcGroup.PGL2Arc k)) 0).obj
        (vacuumScalar k (ArcGroup.PGL2Arc k)))⟦(1 : ℤ)⟧) := by
  rw [vacuumConnecting_subsingleton_iff]
  exact ModuleCat.subsingleton_of_isZero ((ArcGroup.cohomologyOfRankTwoArcs k).2 two_ne_zero n)

/-- Degree-one derived maps from `vacuumScalar` to its degree-zero single complex identify with
`H¹` of `H`. -/
def vacuumDegreeOneEquiv [HasDerivedCategory.{1} (ComoduleCat k H)] :
    ((singleFunctor (ComoduleCat k H) 1).obj (vacuumScalar k H) ⟶
      (singleFunctor (ComoduleCat k H) 0).obj (vacuumScalar k H)) ≃
        ArcGroup.rationalCohomology k H 1 := by
  let U := vacuumScalar k H
  let s := ((singleFunctors (ComoduleCat k H)).shiftIso (1 : ℤ) 0 1 (by simp)).app U
  exact (Functor.FullyFaithful.ofFullyFaithful
    (shiftFunctor (DerivedCategory (ComoduleCat k H)) (1 : ℤ))).homEquiv.trans
      (s.homFromEquiv.trans (vacuumConnectingEquiv (k := k) (H := H) 0))

/-- In characteristic zero, there are no nonzero derived maps from degree-1 `vacuumScalar` to
degree-0 `vacuumScalar` over `PGL2Arc k`. -/
theorem vacuumDegreeOne_rankTwoArc_subsingleton [CharZero k]
    [HasDerivedCategory.{1} (ComoduleCat k (ArcGroup.PGL2Arc k))] :
    Subsingleton ((singleFunctor (ComoduleCat k (ArcGroup.PGL2Arc k)) 1).obj
        (vacuumScalar k (ArcGroup.PGL2Arc k)) ⟶
      (singleFunctor (ComoduleCat k (ArcGroup.PGL2Arc k)) 0).obj
        (vacuumScalar k (ArcGroup.PGL2Arc k))) := by
  have : Subsingleton (ArcGroup.rationalCohomology k (ArcGroup.PGL2Arc k) 1) :=
    ModuleCat.subsingleton_of_isZero ((ArcGroup.cohomologyOfRankTwoArcs k).2 two_ne_zero 0)
  exact (vacuumDegreeOneEquiv (k := k) (H := ArcGroup.PGL2Arc k)).injective.subsingleton

end VacuumExtCalculus

section VacuumSectionsAndLiftsCalculus

variable {k : Type} [Field k]

/-- Subsingleton transfer across `bottomSectionsEquiv`: vanishing of degree-two homology sections
is equivalent to vanishing of degree-two derived sections when `X.IsGE 2`. -/
theorem bottomSections_subsingleton_iff {A : Type*} [Category* A] [Abelian A] [HasDerivedCategory A]
    (U : A) (X : DerivedCategory A) [X.IsGE 2] :
    Subsingleton (U ⟶ (homologyFunctor A 2).obj X) ↔
      Subsingleton ((singleFunctor A 2).obj U ⟶ X) :=
  ⟨fun _ => (bottomSectionsEquiv U X).symm.injective.subsingleton,
    fun _ => (bottomSectionsEquiv U X).injective.subsingleton⟩

/-- The `arcRestriction` functor preserves zero objects. -/
theorem arcRestriction_isZero (B : GradedArcCoordinates k) {X : DerivedCategory B.Rep}
    (hX : IsZero X) : IsZero (B.arcRestriction.obj X) :=
  B.arcRestriction.map_isZero hX

/-- The `arcRestriction` functor preserves lower perverse bounds `IsGE m`. -/
theorem arcRestriction_isGE (B : GradedArcCoordinates k) (X : DerivedCategory B.Rep) (m : ℤ)
    [X.IsGE m] : (B.arcRestriction.obj X).IsGE m :=
  (isGE_iff _ _).mpr fun n hn =>
    (B.forgetGrading.map_isZero ((isGE_iff _ _).mp inferInstance n hn)).of_iso
      ((B.forgetGrading.mapDerivedCategoryCompHomologyFunctorIso n).app X)

/-- The `arcRestriction` functor preserves upper perverse bounds `IsLE m`. -/
theorem arcRestriction_isLE (B : GradedArcCoordinates k) (X : DerivedCategory B.Rep) (m : ℤ)
    [X.IsLE m] : (B.arcRestriction.obj X).IsLE m :=
  (isLE_iff _ _).mpr fun n hn =>
    (B.forgetGrading.map_isZero ((isLE_iff _ _).mp inferInstance n hn)).of_iso
      ((B.forgetGrading.mapDerivedCategoryCompHomologyFunctorIso n).app X)

/-- The restricted graded unit is concentrated in perverse degree zero (both `IsGE 0` and
`IsLE 0`). -/
theorem arcRestriction_unit_isGE_zero (B : GradedArcCoordinates k) :
    (B.arcRestriction.obj B.unit).IsGE 0 := by
  have : B.unit.IsGE 0 := by
    dsimp [GradedArcCoordinates.unit]
    infer_instance
  exact arcRestriction_isGE B B.unit 0

/-- The restricted graded unit is concentrated in perverse degrees `≤ 0`. -/
theorem arcRestriction_unit_isLE_zero (B : GradedArcCoordinates k) :
    (B.arcRestriction.obj B.unit).IsLE 0 := by
  have : B.unit.IsLE 0 := by
    dsimp [GradedArcCoordinates.unit]
    infer_instance
  exact arcRestriction_isLE B B.unit 0

variable {C : DGCat k} {one : C.Obj} {D : DefectRealization C one}

/-- If `arcRestriction.obj D.defect` is `IsGE m`, then `D.vacuumSections n` vanishes for all
`n < m`. -/
theorem vacuumSections_subsingleton_of_isGE (m n : ℤ) (hnm : n < m)
    [(D.coordinates.arcRestriction.obj D.defect).IsGE m] :
    Subsingleton (D.vacuumSections n) :=
  subsingleton_of_forall_eq 0 fun f => DerivedCategory.TStructure.t.zero f n m hnm

/-- `vacuumScalarEquiv` sends `0 : k` to the zero derived vacuum section. -/
theorem vacuumScalarEquiv_zero (R : RadialBoundary D) :
    R.vacuumScalarEquiv 0 = 0 :=
  R.vacuumScalarEquiv.map_zero

/-- `vacuumScalarEquiv` is additive on scalars. -/
theorem vacuumScalarEquiv_add (R : RadialBoundary D) (r s : k) :
    R.vacuumScalarEquiv (r + s) = R.vacuumScalarEquiv r + R.vacuumScalarEquiv s :=
  R.vacuumScalarEquiv.map_add r s

/-- `vacuumScalarEquiv` preserves negation of scalars. -/
theorem vacuumScalarEquiv_neg (R : RadialBoundary D) (r : k) :
    R.vacuumScalarEquiv (-r) = -R.vacuumScalarEquiv r :=
  R.vacuumScalarEquiv.map_neg r

/-- `vacuumScalarEquiv` preserves subtraction of scalars. -/
theorem vacuumScalarEquiv_sub (R : RadialBoundary D) (r s : k) :
    R.vacuumScalarEquiv (r - s) = R.vacuumScalarEquiv r - R.vacuumScalarEquiv s :=
  R.vacuumScalarEquiv.map_sub r s

/-- `vacuumScalarEquiv` is injective on scalars. -/
theorem vacuumScalarEquiv_injective (R : RadialBoundary D) :
    Function.Injective R.vacuumScalarEquiv :=
  R.vacuumScalarEquiv.injective

/-- The restricted vacuum unit `D.vacuumUnit` is strictly nonzero in the presence of a
`RadialBoundary D`. -/
theorem vacuumUnit_ne_zero (R : RadialBoundary D) : D.vacuumUnit ≠ 0 := by
  intro h
  have h10 : R.vacuumScalarEquiv 1 = R.vacuumScalarEquiv 0 := by
    rw [R.vacuumScalarEquiv_one, h, R.vacuumScalarEquiv.map_zero]
  exact one_ne_zero (R.vacuumScalarEquiv.injective h10)

/-- The degree-zero derived vacuum sections `D.vacuumSections 0` form a nontrivial group whenever
a `RadialBoundary D` exists. -/
theorem vacuumSections_zero_nontrivial (R : RadialBoundary D) :
    Nontrivial (D.vacuumSections 0) :=
  ⟨⟨D.vacuumUnit, 0, vacuumUnit_ne_zero R⟩⟩

/-- The adjunction unit `D.defectUnit` itself is strictly nonzero whenever a `RadialBoundary D`
exists. -/
theorem defectUnit_ne_zero (R : RadialBoundary D) : D.defectUnit ≠ 0 := by
  intro h
  apply vacuumUnit_ne_zero R
  unfold DefectRealization.vacuumUnit
  rw [h, CategoryTheory.Functor.map_zero, comp_zero]

/-- In every strictly negative perverse degree `n < 0`, all derived vacuum sections of `D.defect`
vanish unconditionally from `RadialBoundary D` alone (over any field `k`). -/
theorem vacuumSections_neg_subsingleton (R : RadialBoundary D) (n : ℤ) (hn : n < 0) :
    Subsingleton (D.vacuumSections n) := by
  have : (D.coordinates.arcRestriction.obj D.coordinates.unit).IsGE 0 :=
    arcRestriction_unit_isGE_zero D.coordinates
  have hSubUnit : Subsingleton
      ((singleFunctor (ComoduleCat k (ArcGroup.PGL2Arc k)) n).obj
          (vacuumScalar k (ArcGroup.PGL2Arc k)) ⟶
        D.coordinates.arcRestriction.obj D.coordinates.unit) :=
    subsingleton_of_forall_eq 0 fun f => DerivedCategory.TStructure.t.zero f n 0 hn
  have hBij := R.vacuumUnit_bijective n (by omega)
  exact (Equiv.ofBijective _ hBij).symm.injective.subsingleton

/-- In characteristic zero, all degree-one derived vacuum sections of `D.defect` vanish
unconditionally from `RadialBoundary D` alone (combining `VacuumLifts.vacuumUnit_bijective` with
`VacuumExt` and `RankTwoArcCohomology`). -/
theorem vacuumSections_one_subsingleton [CharZero k] (R : RadialBoundary D) :
    Subsingleton (D.vacuumSections 1) := by
  have : Subsingleton ((singleFunctor (ComoduleCat k (ArcGroup.PGL2Arc k)) 1).obj
        (vacuumScalar k (ArcGroup.PGL2Arc k)) ⟶
      (singleFunctor (ComoduleCat k (ArcGroup.PGL2Arc k)) 0).obj
        (vacuumScalar k (ArcGroup.PGL2Arc k))) :=
    vacuumDegreeOne_rankTwoArc_subsingleton (k := k)
  have hSubUnit : Subsingleton
      ((singleFunctor (ComoduleCat k (ArcGroup.PGL2Arc k)) 1).obj
          (vacuumScalar k (ArcGroup.PGL2Arc k)) ⟶
        D.coordinates.arcRestriction.obj D.coordinates.unit) :=
    D.coordinates.restrictUnitIso.homToEquiv.injective.subsingleton
  have hBij := R.vacuumUnit_bijective 1 (by decide)
  exact (Equiv.ofBijective _ hBij).symm.injective.subsingleton

/-- Below degree two (excluding degree zero), all derived vacuum sections vanish in characteristic
zero from `RadialBoundary D` alone. -/
theorem vacuumSections_lt_two_ne_zero_subsingleton [CharZero k] (R : RadialBoundary D)
    (n : ℤ) (hn : n < 2) (hne : n ≠ 0) :
    Subsingleton (D.vacuumSections n) := by
  by_cases hneg : n < 0
  · exact vacuumSections_neg_subsingleton R n hneg
  · have h1 : n = 1 := by omega
    subst h1
    exact vacuumSections_one_subsingleton R

/-- `D.restrictLift` preserves the zero morphism. -/
theorem restrictLift_zero (D : DefectRealization C one) (n : ℤ)
    (X : D.coordinates.Compact)
    (e : (singleFunctor (ComoduleCat k (ArcGroup.PGL2Arc k)) n).obj
      (vacuumScalar k (ArcGroup.PGL2Arc k)) ≅ D.coordinates.arcRestriction.obj X.obj) :
    D.restrictLift n X e 0 = 0 := by
  unfold DefectRealization.restrictLift
  rw [CategoryTheory.Functor.map_zero, comp_zero]

/-- `D.restrictLift` is additive in the morphism argument. -/
theorem restrictLift_add (D : DefectRealization C one) (n : ℤ)
    (X : D.coordinates.Compact)
    (e : (singleFunctor (ComoduleCat k (ArcGroup.PGL2Arc k)) n).obj
      (vacuumScalar k (ArcGroup.PGL2Arc k)) ≅ D.coordinates.arcRestriction.obj X.obj)
    (f g : X.obj ⟶ D.defect) :
    D.restrictLift n X e (f + g) = D.restrictLift n X e f + D.restrictLift n X e g := by
  unfold DefectRealization.restrictLift
  rw [CategoryTheory.Functor.map_add, Preadditive.comp_add]

/-- `D.restrictLift` preserves negation in the morphism argument. -/
theorem restrictLift_neg (D : DefectRealization C one) (n : ℤ)
    (X : D.coordinates.Compact)
    (e : (singleFunctor (ComoduleCat k (ArcGroup.PGL2Arc k)) n).obj
      (vacuumScalar k (ArcGroup.PGL2Arc k)) ≅ D.coordinates.arcRestriction.obj X.obj)
    (f : X.obj ⟶ D.defect) :
    D.restrictLift n X e (-f) = -D.restrictLift n X e f := by
  unfold DefectRealization.restrictLift
  rw [CategoryTheory.Functor.map_neg, Preadditive.comp_neg]

/-- If the realized compact test has no nonzero maps to `C.derivedRepresentable one`, then every
restricted lift along it vanishes. -/
theorem restrictLift_eq_zero_of_subsingleton (D : DefectRealization C one) (n : ℤ)
    (X : D.coordinates.Compact)
    (e : (singleFunctor (ComoduleCat k (ArcGroup.PGL2Arc k)) n).obj
      (vacuumScalar k (ArcGroup.PGL2Arc k)) ≅ D.coordinates.arcRestriction.obj X.obj)
    (hVan : Subsingleton (D.L.obj X ⟶ C.derivedRepresentable one))
    (f : X.obj ⟶ D.defect) :
    D.restrictLift n X e f = 0 := by
  have hSub : Subsingleton (X.obj ⟶ D.defect) :=
    ⟨fun a b => (D.adjunctionOnUnit.app (Opposite.op X)).toEquiv.symm.injective
      (hVan.elim _ _)⟩
  rw [hSub.elim f 0, restrictLift_zero]

/-- `VacuumLiftTests` transfers to `D.InvariantsVanish` directly in degree two. -/
theorem invariants_of_vacuumLiftTests_two [CharZero k] (R : RadialBoundary D)
    (V : VacuumLiftTests D 2) :
    D.InvariantsVanish :=
  R.invariants_of_vacuum_two V.vanishes

/-- If `VacuumLiftTests D n` holds for all `n ≥ 2`, then every nonzero degree has vanishing
vacuum sections, every degree has vanishing cofiber vacuum sections, and `D.InvariantsVanish`. -/
theorem vacuum_complete_of_liftTests [CharZero k] (R : RadialBoundary D)
    (hV : ∀ n : ℤ, 2 ≤ n → VacuumLiftTests D n) :
    (∀ n : ℤ, n ≠ 0 → Subsingleton (D.vacuumSections n)) ∧
      (∀ n : ℤ, Subsingleton ((singleFunctor (ComoduleCat k (ArcGroup.PGL2Arc k)) n).obj
        (vacuumScalar k (ArcGroup.PGL2Arc k)) ⟶ D.coordinates.arcRestriction.obj R.Dplus)) ∧
      D.InvariantsVanish := by
  have hVac : ∀ n : ℤ, n ≠ 0 → Subsingleton (D.vacuumSections n) := by
    intro n hne
    by_cases h2 : 2 ≤ n
    · exact (hV n h2).vanishes
    · exact vacuumSections_lt_two_ne_zero_subsingleton R n (by omega) hne
  exact ⟨hVac, fun n => R.cofiber_vacuum_vanishes hVac n, R.invariants_of_vacuum hVac⟩

end VacuumSectionsAndLiftsCalculus

section VacuumCharactersAndRotationCyclesCalculus

variable {k : Type} [Field k] (B : GradedArcCoordinates k)

/-- The weight-zero vacuum character is the identity group-like `1`. -/
theorem vacuumCharacter_zero : B.vacuumCharacter 0 = 1 := by
  unfold GradedArcCoordinates.vacuumCharacter
  rw [zpow_zero, map_one]

/-- The vacuum characters form a group homomorphism `ℤ → GroupLike k B.coordinate` (additive in
weight, multiplicative in `GroupLike`). -/
theorem vacuumCharacter_add (p q : ℤ) :
    B.vacuumCharacter (p + q) = B.vacuumCharacter p * B.vacuumCharacter q := by
  unfold GradedArcCoordinates.vacuumCharacter
  rw [zpow_add, map_mul]

/-- The negative-weight vacuum character is the inverse group-like. -/
theorem vacuumCharacter_neg (q : ℤ) :
    B.vacuumCharacter (-q) = (B.vacuumCharacter q)⁻¹ := by
  unfold GradedArcCoordinates.vacuumCharacter
  rw [zpow_neg, map_inv]

/-- Underlying coordinate value of the weight-zero vacuum character is `1`. -/
theorem vacuumCharacter_zero_val : (B.vacuumCharacter 0).val = 1 := by
  rw [vacuumCharacter_zero]
  rfl

/-- Underlying coordinate value of a sum of vacuum characters is the product of values. -/
theorem vacuumCharacter_add_val (p q : ℤ) :
    (B.vacuumCharacter (p + q)).val = (B.vacuumCharacter p).val * (B.vacuumCharacter q).val := by
  rw [vacuumCharacter_add]
  rfl

/-- The weight-zero `characterLine 0` is isomorphic to the trivial comodule on `k`. -/
def characterLineZeroIsoTrivial :
    letI : Comodule k B.coordinate k := Comodule.trivial
    B.characterLine 0 ≅ ComoduleCat.of k B.coordinate k := by
  letI : Comodule k B.coordinate k := Comodule.trivial
  exact ComoduleCat.isoOfLinearEquiv k B.coordinate (LinearEquiv.refl k k) (by
    apply LinearMap.ext_ring
    change TensorProduct.map LinearMap.id LinearMap.id
      ((1 : k) ⊗ₜ[k] (B.vacuumCharacter 0).val) = (1 : k) ⊗ₜ[k] 1
    simp [vacuumCharacter_zero_val])

/-- The weight-zero, degree-zero compact lift `(B.vacuumLift 0 0).obj` is isomorphic to `B.unit`. -/
def vacuumLiftZeroZeroIsoUnit :
    (B.vacuumLift 0 0).obj ≅ B.unit :=
  (singleFunctor B.Rep 0).mapIso (characterLineZeroIsoTrivial B)

/-- `B.restrictCharacter q` acts as the identity on the underlying scalar `1 : k`. -/
theorem restrictCharacter_hom_apply (q : ℤ) (r : k) :
    (ComoduleCat.isoToLinearEquiv k (ArcGroup.PGL2Arc k) (B.restrictCharacter q)) r = r := rfl

/-- `(B.restrictCharacter q).symm` acts as the identity on the underlying scalar `1 : k`. -/
theorem restrictCharacter_inv_apply (q : ℤ) (r : k) :
    (ComoduleCat.isoToLinearEquiv k (ArcGroup.PGL2Arc k) (B.restrictCharacter q)).symm r = r :=
  rfl

/-- `B.rotationComponent Z q` vanishes at `v = 0`. -/
theorem rotationComponent_zero (Z : ComoduleCat.{0, 0, 0} k (rotationGroupRing k)) (q : ℤ) :
    B.rotationComponent Z q 0 = 0 := by
  apply ComoduleCat.hom_ext k B.coordinate
  intro r
  change r • Comodule.weightProj k (Multiplicative ℤ) Z (Multiplicative.ofAdd q) 0 = 0
  simp

/-- `B.rotationComponent Z q` is additive in the vector `v : Z`. -/
theorem rotationComponent_add (Z : ComoduleCat.{0, 0, 0} k (rotationGroupRing k)) (q : ℤ)
    (v w : Z) :
    B.rotationComponent Z q (v + w) =
      B.rotationComponent Z q v + B.rotationComponent Z q w := by
  apply ComoduleCat.hom_ext k B.coordinate
  intro r
  change r • Comodule.weightProj k (Multiplicative ℤ) Z (Multiplicative.ofAdd q) (v + w) =
    r • Comodule.weightProj k (Multiplicative ℤ) Z (Multiplicative.ofAdd q) v +
    r • Comodule.weightProj k (Multiplicative ℤ) Z (Multiplicative.ofAdd q) w
  simp [map_add, smul_add]

/-- `B.rotationComponent Z q` is `k`-homogeneous in the vector `v : Z`. -/
theorem rotationComponent_smul (Z : ComoduleCat.{0, 0, 0} k (rotationGroupRing k)) (q : ℤ)
    (r : k) (v : Z) :
    B.rotationComponent Z q (r • v) = r • B.rotationComponent Z q v := by
  apply ComoduleCat.hom_ext k B.coordinate
  intro s
  change s • Comodule.weightProj k (Multiplicative ℤ) Z (Multiplicative.ofAdd q) (r • v) =
    r • (s • Comodule.weightProj k (Multiplicative ℤ) Z (Multiplicative.ofAdd q) v)
  rw [map_smul, smul_comm]

/-- `arcCycleClass` preserves zero arrows. -/
theorem arcCycleClass_zero {C : DGCat k} {one : C.Obj} (D : DefectRealization C one)
    (n : ℤ) {V : D.coordinates.Rep} (c : (singleFunctor _ n).obj V ⟶ D.defect) :
    D.arcCycleClass n c 0 = 0 :=
  (D.arcCycleClass n c).map_zero

/-- `arcCycleClass` is additive in the restricted cycle arrow. -/
theorem arcCycleClass_add {C : DGCat k} {one : C.Obj} (D : DefectRealization C one)
    (n : ℤ) {V : D.coordinates.Rep} (c : (singleFunctor _ n).obj V ⟶ D.defect)
    (b₁ b₂ : vacuumScalar k (ArcGroup.PGL2Arc k) ⟶ D.coordinates.forgetGrading.obj V) :
    D.arcCycleClass n c (b₁ + b₂) = D.arcCycleClass n c b₁ + D.arcCycleClass n c b₂ :=
  (D.arcCycleClass n c).map_add b₁ b₂

/-- `arcCycleClass` vanishes when the cycle morphism `c` is zero. -/
theorem arcCycleClass_zero_cycle {C : DGCat k} {one : C.Obj} (D : DefectRealization C one)
    (n : ℤ) {V : D.coordinates.Rep}
    (b : vacuumScalar k (ArcGroup.PGL2Arc k) ⟶ D.coordinates.forgetGrading.obj V) :
    D.arcCycleClass n (0 : (singleFunctor _ n).obj V ⟶ D.defect) b = 0 := by
  unfold DefectRealization.arcCycleClass
  change (singleFunctor _ n).map b ≫
    (D.coordinates.forgetGrading.mapDerivedCategorySingleFunctor n).inv.app V ≫
      D.coordinates.arcRestriction.map 0 = 0
  rw [CategoryTheory.Functor.map_zero, comp_zero, comp_zero]

/-- **Cross-Leaf Bridge (`RotationCycles` + `VacuumCharacters` + `VacuumLifts`)**:
Rotation cycles together with character-lift Hom vanishing directly produce `VacuumLiftTests D n`
and kill all degree-`n` derived vacuum sections of `D.defect`. -/
theorem vacuumLiftTests_of_rotationCycles {C : DGCat k} {one : C.Obj}
    (D : DefectRealization C one) (n : ℤ)
    (cycles : D.HasRotationCycles n)
    (vanish : ∀ q, Subsingleton (D.L.obj (D.coordinates.vacuumLift n q) ⟶
      C.derivedRepresentable one)) :
    VacuumLiftTests D n :=
  VacuumLiftTests.ofCharacters D n (D.generate_of_rotationCycles n cycles) vanish

/-- Degree-`n` derived vacuum sections vanish from rotation cycles and character-lift vanishing. -/
theorem vacuumSections_subsingleton_of_rotationCycles {C : DGCat k} {one : C.Obj}
    (D : DefectRealization C one) (n : ℤ)
    (cycles : D.HasRotationCycles n)
    (vanish : ∀ q, Subsingleton (D.L.obj (D.coordinates.vacuumLift n q) ⟶
      C.derivedRepresentable one)) :
    Subsingleton (D.vacuumSections n) :=
  (vacuumLiftTests_of_rotationCycles D n cycles vanish).vanishes

/-- **Cross-Leaf Bridge (`RotationCycles` + `VacuumCharacters` + `VacuumLifts` + `VacuumSections`
+ `VacuumExt`)**:
In characteristic zero, rotation cycles and character-lift vanishing in degree two imply
`D.InvariantsVanish` on any `RadialBoundary D`. -/
theorem invariants_of_rotationCycles_two [CharZero k] {C : DGCat k} {one : C.Obj}
    {D : DefectRealization C one} (R : RadialBoundary D)
    (cycles₂ : D.HasRotationCycles 2)
    (vanish₂ : ∀ q, Subsingleton (D.L.obj (D.coordinates.vacuumLift 2 q) ⟶
      C.derivedRepresentable one)) :
    D.InvariantsVanish :=
  R.invariants_of_vacuum_two (vacuumSections_subsingleton_of_rotationCycles D 2 cycles₂ vanish₂)

/-- Complete vacuum-lift chain vanishing from rotation cycles in degrees `≥ 2`. -/
theorem cofiber_and_invariants_of_rotationCycles [CharZero k] {C : DGCat k} {one : C.Obj}
    {D : DefectRealization C one} (R : RadialBoundary D)
    (cycles : ∀ n : ℤ, 2 ≤ n → D.HasRotationCycles n)
    (vanish : ∀ n : ℤ, 2 ≤ n → ∀ q : ℤ,
      Subsingleton (D.L.obj (D.coordinates.vacuumLift n q) ⟶ C.derivedRepresentable one)) :
    (∀ n : ℤ, n ≠ 0 → Subsingleton (D.vacuumSections n)) ∧
      (∀ n : ℤ, Subsingleton ((singleFunctor (ComoduleCat k (ArcGroup.PGL2Arc k)) n).obj
        (vacuumScalar k (ArcGroup.PGL2Arc k)) ⟶ D.coordinates.arcRestriction.obj R.Dplus)) ∧
      D.InvariantsVanish :=
  vacuum_complete_of_liftTests R fun n hn =>
    vacuumLiftTests_of_rotationCycles D n (cycles n hn) (vanish n hn)

end VacuumCharactersAndRotationCyclesCalculus

section VacuumLiftChainPackageSection

variable {k : Type} [Field k]

/-- Vanishing of all derived vacuum sections of the unit cofiber `R.Dplus`. -/
def CofiberVacuumVanishes {C : DGCat k} {one : C.Obj}
    (D : DefectRealization C one) (R : RadialBoundary D) : Prop :=
  ∀ n : ℤ, Subsingleton ((singleFunctor (ComoduleCat.{0, 0, 0} k (ArcGroup.PGL2Arc k)) n).obj
    (vacuumScalar k (ArcGroup.PGL2Arc k)) ⟶ D.coordinates.arcRestriction.obj R.Dplus)

/-- Vanishing of all nonnegative-degree connecting Hom spaces of the rank-two arc vacuum. -/
def ArcConnectingVanishes (k : Type) [Field k] : Prop :=
  ∀ n : ℕ, Subsingleton ((singleFunctor (ComoduleCat.{0, 0, 0} k (ArcGroup.PGL2Arc k)) n).obj
      (vacuumScalar k (ArcGroup.PGL2Arc k)) ⟶
    ((singleFunctor (ComoduleCat.{0, 0, 0} k (ArcGroup.PGL2Arc k)) 0).obj
      (vacuumScalar k (ArcGroup.PGL2Arc k)))⟦(1 : ℤ)⟧)

/-- Vanishing of every nonzero-degree derived vacuum section of `D.defect`. -/
def VacuumNonzeroVanishes {C : DGCat k} {one : C.Obj} (D : DefectRealization C one) : Prop :=
  ∀ n : ℤ, n ≠ 0 → Subsingleton (D.vacuumSections n)

/-- Bundled Section 1 package certifying the full derived annular vacuum-lift chain across
`VacuumExt`, `VacuumSections`, `VacuumLifts`, `VacuumCharacters`, and `RotationCycles`. -/
structure VacuumLiftChainPackage {C : DGCat k} {one : C.Obj}
    (D : DefectRealization C one) (R : RadialBoundary D) where
  /-- Degree-zero vacuum sections are in bijection with `k`. -/
  scalarEquiv : k ≃ D.vacuumSections 0
  /-- Normalization of `scalarEquiv` at `1`. -/
  scalarEquiv_one : scalarEquiv 1 = D.vacuumUnit
  /-- Nontriviality of the restricted vacuum unit. -/
  vacuumUnit_ne_zero : D.vacuumUnit ≠ 0
  /-- Nontriviality of the adjunction defect unit. -/
  defectUnit_ne_zero : D.defectUnit ≠ 0
  /-- Vanishing of every nonzero-degree derived vacuum section. -/
  vacuum_ne_zero_vanish : VacuumNonzeroVanishes D
  /-- Vanishing of all derived vacuum sections of the unit cofiber `R.Dplus`. -/
  cofiber_vacuum_vanish : CofiberVacuumVanishes D R
  /-- Vanishing of rational `J`-invariants in perverse degree two. -/
  invariants_vanish : D.InvariantsVanish
  /-- Rank-two arc connecting Hom spaces vanish in all nonnegative degrees. -/
  connecting_vanish : ArcConnectingVanishes k

/-- Construct the bundled Section 1 `VacuumLiftChainPackage` from rotation cycles and
character-lift vanishing in degrees `≥ 2`. -/
def vacuumLiftChainPackage [CharZero k] {C : DGCat k} {one : C.Obj}
    (D : DefectRealization C one) (R : RadialBoundary D)
    (cycles : ∀ n : ℤ, 2 ≤ n → D.HasRotationCycles n)
    (vanish : ∀ n : ℤ, 2 ≤ n → ∀ q : ℤ,
      Subsingleton (D.L.obj (D.coordinates.vacuumLift n q) ⟶ C.derivedRepresentable one)) :
    VacuumLiftChainPackage D R :=
  let hAll := cofiber_and_invariants_of_rotationCycles R cycles vanish
  { scalarEquiv := R.vacuumScalarEquiv.toEquiv
    scalarEquiv_one := R.vacuumScalarEquiv_one
    vacuumUnit_ne_zero := vacuumUnit_ne_zero R
    defectUnit_ne_zero := defectUnit_ne_zero R
    vacuum_ne_zero_vanish := hAll.1
    cofiber_vacuum_vanish := hAll.2.1
    invariants_vanish := hAll.2.2
    connecting_vanish := vacuumConnecting_rankTwoArc_subsingleton (k := k) }

end VacuumLiftChainPackageSection

end VacuumLiftChain

/-! ## Section 2: Rational Tensor Products, Annular Realization Defect & Perverse Defect Bounds -/

section RationalTensorAndDefectBounds

section RationalTensorCalculus

variable {k H : Type} [Field k] [Ring H] [Bialgebra k H]

/-- Tensoring two identity comodule morphisms gives the identity on `tensorComodule`. -/
theorem tensorComoduleMap_id (M N : ComoduleCat.{0, 0, 0} k H) :
    tensorComoduleMap (𝟙 M) (𝟙 N) = 𝟙 (tensorComodule M N) :=
  Comodule.Hom.tensorMap_id

/-- Functorial composition law for `tensorComoduleMap`. -/
theorem tensorComoduleMap_comp {M₁ M₂ M₃ N₁ N₂ N₃ : ComoduleCat.{0, 0, 0} k H}
    (f₁ : M₁ ⟶ M₂) (f₂ : M₂ ⟶ M₃) (g₁ : N₁ ⟶ N₂) (g₂ : N₂ ⟶ N₃) :
    tensorComoduleMap (f₁ ≫ f₂) (g₁ ≫ g₂) =
      tensorComoduleMap f₁ g₁ ≫ tensorComoduleMap f₂ g₂ :=
  Comodule.Hom.tensorMap_comp f₁ f₂ g₁ g₂

/-- `tensorComoduleMap` vanishes when the left factor is zero. -/
theorem tensorComoduleMap_zero_left {M M' N N' : ComoduleCat.{0, 0, 0} k H}
    (g : N ⟶ N') :
    tensorComoduleMap (0 : M ⟶ M') g = 0 := by
  apply ComoduleCat.hom_ext k H
  intro x
  change TensorProduct.map (0 : M →ₗ[k] M') g.toLinearMap x = 0
  simp

/-- `tensorComoduleMap` vanishes when the right factor is zero. -/
theorem tensorComoduleMap_zero_right {M M' N N' : ComoduleCat.{0, 0, 0} k H}
    (f : M ⟶ M') :
    tensorComoduleMap f (0 : N ⟶ N') = 0 := by
  apply ComoduleCat.hom_ext k H
  intro x
  change TensorProduct.map f.toLinearMap (0 : N →ₗ[k] N') x = 0
  simp

/-- Left additivity of `tensorComoduleMap`. -/
theorem tensorComoduleMap_add_left {M M' N N' : ComoduleCat.{0, 0, 0} k H}
    (f₁ f₂ : M ⟶ M') (g : N ⟶ N') :
    tensorComoduleMap (f₁ + f₂) g = tensorComoduleMap f₁ g + tensorComoduleMap f₂ g := by
  apply ComoduleCat.hom_ext k H
  intro x
  exact LinearMap.congr_fun
    (TensorProduct.map_add_left f₁.toLinearMap f₂.toLinearMap g.toLinearMap) x

/-- Right additivity of `tensorComoduleMap`. -/
theorem tensorComoduleMap_add_right {M M' N N' : ComoduleCat.{0, 0, 0} k H}
    (f : M ⟶ M') (g₁ g₂ : N ⟶ N') :
    tensorComoduleMap f (g₁ + g₂) = tensorComoduleMap f g₁ + tensorComoduleMap f g₂ := by
  apply ComoduleCat.hom_ext k H
  intro x
  exact LinearMap.congr_fun
    (TensorProduct.map_add_right f.toLinearMap g₁.toLinearMap g₂.toLinearMap) x

/-- Left `k`-homogeneity of `tensorComoduleMap`. -/
theorem tensorComoduleMap_smul_left {M M' N N' : ComoduleCat.{0, 0, 0} k H}
    (r : k) (f : M ⟶ M') (g : N ⟶ N') :
    tensorComoduleMap (r • f) g = r • tensorComoduleMap f g := by
  apply ComoduleCat.hom_ext k H
  intro x
  change TensorProduct.map (r • f.toLinearMap) g.toLinearMap x =
    r • TensorProduct.map f.toLinearMap g.toLinearMap x
  induction x using TensorProduct.inductionOn with
  | tmul m n => simp [TensorProduct.smul_tmul']
  | add a b ha hb => simp [map_add, smul_add, ha, hb]

/-- Right `k`-homogeneity of `tensorComoduleMap`. -/
theorem tensorComoduleMap_smul_right {M M' N N' : ComoduleCat.{0, 0, 0} k H}
    (f : M ⟶ M') (r : k) (g : N ⟶ N') :
    tensorComoduleMap f (r • g) = r • tensorComoduleMap f g := by
  apply ComoduleCat.hom_ext k H
  intro x
  change TensorProduct.map f.toLinearMap (r • g.toLinearMap) x =
    r • TensorProduct.map f.toLinearMap g.toLinearMap x
  induction x using TensorProduct.inductionOn with
  | tmul m n => simp [TensorProduct.tmul_smul]
  | add a b ha hb => simp [map_add, smul_add, ha, hb]

/-- Functorial isomorphism of diagonal tensor comodules from factor isomorphisms. -/
def tensorComoduleIso {M M' N N' : ComoduleCat.{0, 0, 0} k H}
    (e₁ : M ≅ M') (e₂ : N ≅ N') :
    tensorComodule M N ≅ tensorComodule M' N' where
  hom := tensorComoduleMap e₁.hom e₂.hom
  inv := tensorComoduleMap e₁.inv e₂.inv
  hom_inv_id := by
    rw [← tensorComoduleMap_comp, e₁.hom_inv_id, e₂.hom_inv_id, tensorComoduleMap_id]
  inv_hom_id := by
    rw [← tensorComoduleMap_comp, e₁.inv_hom_id, e₂.inv_hom_id, tensorComoduleMap_id]

/-- Explicit action of `((rationalTensor k H).obj M).map g` as `tensorComoduleMap (𝟙 M) g`. -/
theorem rationalTensor_obj_map (M : ComoduleCat.{0, 0, 0} k H)
    {N N' : ComoduleCat.{0, 0, 0} k H} (g : N ⟶ N') :
    ((rationalTensor k H).obj M).map g = tensorComoduleMap (𝟙 M) g := rfl

/-- Explicit component of `((rationalTensor k H).map f).app N` as `tensorComoduleMap f (𝟙 N)`. -/
theorem rationalTensor_map_app {M M' : ComoduleCat.{0, 0, 0} k H}
    (f : M ⟶ M') (N : ComoduleCat.{0, 0, 0} k H) :
    ((rationalTensor k H).map f).app N = tensorComoduleMap f (𝟙 N) := rfl

/-- **Cross-Leaf Bridge (`RationalTensor` + `VacuumExt`)**:
The trivial comodule `vacuumScalar k H` is a left tensor unit for `tensorComodule`. -/
def tensorComoduleLeftUnitor (M : ComoduleCat.{0, 0, 0} k H) :
    tensorComodule (vacuumScalar k H) M ≅ M :=
  ComoduleCat.isoOfLinearEquiv k H (TensorProduct.lid k M) (by
    let : Comodule k H k := Comodule.trivial
    apply TensorProduct.ext'
    intro r m
    change TensorProduct.map (TensorProduct.lid k M).toLinearMap LinearMap.id
      (Comodule.tensorCoact (R := k) (C := H) (M := k) (N := M) (r ⊗ₜ[k] m)) =
      Comodule.coact (R := k) (C := H) (M := M) (r • m)
    rw [Comodule.tensorCoact_tmul, map_smul]
    exact Comodule.tensorCombine_lid (R := k) (C := H) r
      (Comodule.coact (R := k) (C := H) (M := M) m))

/-- **Cross-Leaf Bridge (`RationalTensor` + `VacuumExt`)**:
The trivial comodule `vacuumScalar k H` is a right tensor unit for `tensorComodule`. -/
def tensorComoduleRightUnitor (M : ComoduleCat.{0, 0, 0} k H) :
    tensorComodule M (vacuumScalar k H) ≅ M :=
  ComoduleCat.isoOfLinearEquiv k H (TensorProduct.rid k M) (by
    let : Comodule k H k := Comodule.trivial
    apply TensorProduct.ext'
    intro m r
    change TensorProduct.map (TensorProduct.rid k M).toLinearMap LinearMap.id
      (Comodule.tensorCoact (R := k) (C := H) (M := M) (N := k) (m ⊗ₜ[k] r)) =
      Comodule.coact (R := k) (C := H) (M := M) (r • m)
    rw [Comodule.tensorCoact_tmul, map_smul]
    exact Comodule.tensorCombine_rid (R := k) (C := H)
      (Comodule.coact (R := k) (C := H) (M := M) m) r)

/-- Associator isomorphism for diagonal comodule tensor products. -/
def tensorComoduleAssociator (M N P : ComoduleCat.{0, 0, 0} k H) :
    tensorComodule (tensorComodule M N) P ≅ tensorComodule M (tensorComodule N P) :=
  ComoduleCat.isoOfLinearEquiv k H (TensorProduct.assoc k M N P) (by
    let : Comodule k H (M ⊗[k] N) := Comodule.tensor k H M N
    let : Comodule k H (N ⊗[k] P) := Comodule.tensor k H N P
    apply TensorProduct.ext_threefold
    intro m n p
    change TensorProduct.map (TensorProduct.assoc k M N P).toLinearMap LinearMap.id
      (Comodule.tensorCoact (R := k) (C := H) (M := M ⊗[k] N) (N := P)
        ((m ⊗ₜ[k] n) ⊗ₜ[k] p)) =
      Comodule.tensorCoact (R := k) (C := H) (M := M) (N := N ⊗[k] P)
        (m ⊗ₜ[k] (n ⊗ₜ[k] p))
    rw [Comodule.tensorCoact_tmul, Comodule.tensorCoact_tmul]
    change TensorProduct.map (TensorProduct.assoc k M N P).toLinearMap LinearMap.id
      (Comodule.tensorCombine (R := k) (C := H) (M := M ⊗[k] N) (N := P)
        (Comodule.tensorCoact (R := k) (C := H) (M := M) (N := N) (m ⊗ₜ[k] n) ⊗ₜ[k]
          Comodule.coact (R := k) (C := H) (M := P) p)) =
      Comodule.tensorCombine (R := k) (C := H) (M := M) (N := N ⊗[k] P)
        (Comodule.coact (R := k) (C := H) (M := M) m ⊗ₜ[k]
          Comodule.tensorCoact (R := k) (C := H) (M := N) (N := P) (n ⊗ₜ[k] p))
    rw [Comodule.tensorCoact_tmul, Comodule.tensorCoact_tmul]
    exact Comodule.tensorCombine_assoc (R := k) (C := H)
      (Comodule.coact (R := k) (C := H) (M := M) m)
      (Comodule.coact (R := k) (C := H) (M := N) n)
      (Comodule.coact (R := k) (C := H) (M := P) p))

/-- For a commutative bialgebra `H`, the diagonal comodule tensor product is symmetric. -/
def tensorComoduleBraiding {k H : Type} [Field k] [CommRing H] [Bialgebra k H]
    (M N : ComoduleCat.{0, 0, 0} k H) :
    tensorComodule M N ≅ tensorComodule N M :=
  ComoduleCat.isoOfLinearEquiv k H (TensorProduct.comm k M N) (by
    apply TensorProduct.ext'
    intro m n
    change TensorProduct.map (TensorProduct.comm k M N).toLinearMap LinearMap.id
      (Comodule.tensorCoact (R := k) (C := H) (M := M) (N := N) (m ⊗ₜ[k] n)) =
      Comodule.tensorCoact (R := k) (C := H) (M := N) (N := M) (n ⊗ₜ[k] m)
    rw [Comodule.tensorCoact_tmul, Comodule.tensorCoact_tmul]
    exact Comodule.tensorCombine_comm (R := k) (C := H)
      (Comodule.coact (R := k) (C := H) (M := M) m)
      (Comodule.coact (R := k) (C := H) (M := N) n))

/-- **Cross-Leaf Bridge (`RationalTensor` + `VacuumCharacters`)**:
Tensoring two rotation character lines adds their rotation weights:
`tensorComodule (B.characterLine p) (B.characterLine q) ≅ B.characterLine (p + q)`. -/
def tensorComoduleCharacterLineIso (B : GradedArcCoordinates k) (p q : ℤ) :
    tensorComodule (B.characterLine p) (B.characterLine q) ≅ B.characterLine (p + q) :=
  ComoduleCat.isoOfLinearEquiv k B.coordinate (TensorProduct.lid k k) (by
    apply TensorProduct.ext'
    intro r s
    exact (congrArg (TensorProduct.map (TensorProduct.lid k k).toLinearMap LinearMap.id)
      (@Comodule.tensorCoact_tmul k B.coordinate k k _ _ _ _ _
        (Comodule.groupLike (B.vacuumCharacter p)) _ _
        (Comodule.groupLike (B.vacuumCharacter q)) r s)).trans (by
      change TensorProduct.map (TensorProduct.lid k k).toLinearMap LinearMap.id
        (Comodule.tensorCombine (R := k) (C := B.coordinate) (M := k) (N := k)
          ((r ⊗ₜ[k] (B.vacuumCharacter p).val) ⊗ₜ[k] (s ⊗ₜ[k] (B.vacuumCharacter q).val))) =
        (r • s) ⊗ₜ[k] (B.vacuumCharacter (p + q)).val
      simp [Comodule.tensorCombine_tmul_tmul, vacuumCharacter_add_val]))

set_option backward.isDefEq.respectTransparency false in
/-- **Cross-Leaf Bridge (`RationalTensor` + `Defect`)**:
Forgetting the grading torus is strictly monoidal with respect to `tensorComodule`. -/
def forgetGradingTensorIso (B : GradedArcCoordinates k) (M N : B.Rep) :
    B.forgetGrading.obj (tensorComodule M N) ≅
      tensorComodule (B.forgetGrading.obj M) (B.forgetGrading.obj N) :=
  ComoduleCat.isoOfLinearEquiv k (ArcGroup.PGL2Arc k) (LinearEquiv.refl k (M ⊗[k] N)) (by
    apply TensorProduct.ext'
    intro m n
    change TensorProduct.map LinearMap.id LinearMap.id
      (B.restrict.hom.toAlgHom.toLinearMap.lTensor (M ⊗[k] N)
        (Comodule.tensorCoact (R := k) (C := B.coordinate) (M := M) (N := N) (m ⊗ₜ[k] n))) =
      Comodule.tensorCoact (R := k) (C := ArcGroup.PGL2Arc k)
        (M := B.forgetGrading.obj M) (N := B.forgetGrading.obj N) (m ⊗ₜ[k] n)
    rw [TensorProduct.map_id, LinearMap.id_apply, Comodule.tensorCoact_tmul,
      Comodule.tensorCoact_tmul]
    exact LinearMap.congr_fun
      (Comodule.lTensor_comp_tensorCombine (R := k) (C := B.coordinate)
        (D := ArcGroup.PGL2Arc k) (M := M) (N := N) B.restrict.hom.toAlgHom)
      (Comodule.coact (R := k) (C := B.coordinate) (M := M) m ⊗ₜ[k]
        Comodule.coact (R := k) (C := B.coordinate) (M := N) n))

end RationalTensorCalculus

section DefectAndDefectBoundCalculus

variable {k : Type} [Field k]

/-- `B.boundedFinite` is invariant under isomorphism in `DerivedCategory B.Rep`. -/
theorem boundedFinite_of_iso (B : GradedArcCoordinates k)
    {X Y : DerivedCategory B.Rep} (e : X ≅ Y) (hX : B.boundedFinite X) :
    B.boundedFinite Y := by
  obtain ⟨⟨lo, hi, hlo, hhi⟩, hfin⟩ := hX
  refine ⟨⟨lo, hi, ?_, ?_⟩, fun n => ?_⟩
  · exact (isGE_iff Y lo).mpr fun n hn =>
      ((isGE_iff X lo).mp hlo n hn).of_iso ((homologyFunctor B.Rep n).mapIso e.symm)
  · exact (isLE_iff Y hi).mpr fun n hn =>
      ((isLE_iff X hi).mp hhi n hn).of_iso ((homologyFunctor B.Rep n).mapIso e.symm)
  · have := hfin n
    exact Module.Finite.equiv (ComoduleCat.isoToLinearEquiv k B.coordinate
      ((homologyFunctor B.Rep n).mapIso e))

/-- The zero derived object is `boundedFinite`. -/
theorem boundedFinite_zero (B : GradedArcCoordinates k) :
    B.boundedFinite (0 : DerivedCategory B.Rep) := by
  refine ⟨⟨0, 0, ?_, ?_⟩, fun n => ?_⟩
  · exact (isGE_iff _ 0).mpr fun n _ => (homologyFunctor B.Rep n).map_isZero (isZero_zero _)
  · exact (isLE_iff _ 0).mpr fun n _ => (homologyFunctor B.Rep n).map_isZero (isZero_zero _)
  · have h := (homologyFunctor B.Rep n).map_isZero (isZero_zero (DerivedCategory B.Rep))
    have : Subsingleton ↑((homologyFunctor B.Rep n).obj 0) :=
      ModuleCat.subsingleton_of_isZero ((forget₂ B.Rep (ModuleCat k)).map_isZero h)
    infer_instance

/-- An isomorphism in `B.Rep` induces an isomorphism of `finiteSingle` compact objects. -/
def finiteSingleIso (B : GradedArcCoordinates k) {V W : B.Rep}
    (hV : Module.Finite k V) (hW : Module.Finite k W) (n : ℤ) (e : V ≅ W) :
    B.finiteSingle V hV n ≅ B.finiteSingle W hW n where
  hom := ObjectProperty.homMk ((singleFunctor B.Rep n).map e.hom)
  inv := ObjectProperty.homMk ((singleFunctor B.Rep n).map e.inv)
  hom_inv_id := by
    apply ObjectProperty.hom_ext
    change (singleFunctor B.Rep n).map e.hom ≫ (singleFunctor B.Rep n).map e.inv = 𝟙 _
    rw [← CategoryTheory.Functor.map_comp, e.hom_inv_id, CategoryTheory.Functor.map_id]
  inv_hom_id := by
    apply ObjectProperty.hom_ext
    change (singleFunctor B.Rep n).map e.inv ≫ (singleFunctor B.Rep n).map e.hom = 𝟙 _
    rw [← CategoryTheory.Functor.map_comp, e.inv_hom_id, CategoryTheory.Functor.map_id]

variable {C : DGCat k} {one : C.Obj} (D : DefectRealization C one)

/-- `unitComparison` sends the identity on `D.coordinates.unit` to `D.unitIso.hom`. -/
theorem unitComparison_id :
    D.unitComparison ⟨D.coordinates.unit, D.unit_compact⟩ (𝟙 D.coordinates.unit) =
      D.unitIso.hom := by
  unfold DefectRealization.unitComparison
  change D.L.map (𝟙 _) ≫ D.unitIso.hom = D.unitIso.hom
  rw [CategoryTheory.Functor.map_id, Category.id_comp]

/-- Pre-composition naturality of `D.unitComparison`. -/
theorem unitComparison_comp {X Y : D.coordinates.Compact}
    (g : X.obj ⟶ Y.obj) (f : Y.obj ⟶ D.coordinates.unit) :
    D.unitComparison X (g ≫ f) =
      D.L.map (ObjectProperty.homMk g) ≫ D.unitComparison Y f := by
  unfold DefectRealization.unitComparison
  rw [← Category.assoc, ← D.L.map_comp]
  rfl

/-- `D.unitComparison X` is injective iff post-composition with `D.defectUnit` is injective. -/
theorem unitComparison_injective_iff (X : D.coordinates.Compact) :
    Function.Injective (D.unitComparison X) ↔
      Function.Injective (fun f : X.obj ⟶ D.coordinates.unit => f ≫ D.defectUnit) := by
  let e := (D.adjunctionOnUnit.app (Opposite.op X)).toEquiv
  have hcomp : (fun f : X.obj ⟶ D.coordinates.unit => f ≫ D.defectUnit) =
      e ∘ D.unitComparison X := funext fun f => (D.adjunction_unitComparison X f).symm
  rw [hcomp]
  exact ⟨fun hinj => e.injective.comp hinj, fun hcompInj a b hab =>
    hcompInj (congrArg e hab)⟩

/-- `D.unitComparison X` is surjective iff post-composition with `D.defectUnit` is surjective. -/
theorem unitComparison_surjective_iff (X : D.coordinates.Compact) :
    Function.Surjective (D.unitComparison X) ↔
      Function.Surjective (fun f : X.obj ⟶ D.coordinates.unit => f ≫ D.defectUnit) := by
  let e := (D.adjunctionOnUnit.app (Opposite.op X)).toEquiv
  have hcomp : (fun f : X.obj ⟶ D.coordinates.unit => f ≫ D.defectUnit) =
      e ∘ D.unitComparison X := funext fun f => (D.adjunction_unitComparison X f).symm
  rw [hcomp]
  exact ⟨fun hsurj => e.surjective.comp hsurj, fun hcompSurj y => by
    obtain ⟨x, hx⟩ := hcompSurj (e y)
    exact ⟨x, e.injective hx⟩⟩

/-- `D.unitComparison X` is bijective iff post-composition with `D.defectUnit` is bijective. -/
theorem unitComparison_bijective_iff (X : D.coordinates.Compact) :
    Function.Bijective (D.unitComparison X) ↔
      Function.Bijective (fun f : X.obj ⟶ D.coordinates.unit => f ≫ D.defectUnit) :=
  and_congr (unitComparison_injective_iff D X) (unitComparison_surjective_iff D X)

/-- `DefectProjection.compareUnit` specialized to the identity on `D.L.obj unit` identifies
the projection-formula unit arrow with `D.defectUnit` via `P.tensorUnitIso`. -/
theorem defectProjection_compareUnit_id (P : DefectProjection D) :
    P.compare.hom.app (Opposite.op ⟨D.coordinates.unit, D.unit_compact⟩,
        ⟨D.coordinates.unit, D.unit_compact⟩) (𝟙 _) ≫ P.tensorUnitIso.hom =
      D.defectUnit := by
  simpa [DefectRealization.defectUnit] using
    P.compareUnit ⟨D.coordinates.unit, D.unit_compact⟩ (𝟙 _)

/-- Combining `DefectProjection.compareUnit` with `D.adjunction_unitComparison`: the projection
formula intertwines `D.L.map` with post-composition by `D.defectUnit`. -/
theorem defectProjection_compare_unitComparison (P : DefectProjection D)
    (X : D.coordinates.Compact) (f : X.obj ⟶ D.coordinates.unit) :
    P.compare.hom.app (Opposite.op X, ⟨D.coordinates.unit, D.unit_compact⟩)
        (D.L.map (ObjectProperty.homMk (Y := ⟨D.coordinates.unit, D.unit_compact⟩) f)) ≫
      P.tensorUnitIso.hom = f ≫ D.defectUnit := by
  have h := P.compareUnit X
    (D.L.map (ObjectProperty.homMk (Y := ⟨D.coordinates.unit, D.unit_compact⟩) f))
  exact h.trans (D.adjunction_unitComparison X f)

/-- Derived tensor with the defect on a cochain complex `K` is canonically isomorphic to the
derived image of the total bicomplex tensor with `P.model`. -/
def defectProjectionTensorModelApp (P : DefectProjection D)
    (K : CochainComplex D.coordinates.Rep ℤ) :
    letI := P.coproducts
    P.tensorWithDefect.obj (DerivedCategory.Q.obj K) ≅
      DerivedCategory.Q.obj
        (((rationalTensor k D.coordinates.coordinate).map₂CochainComplex.obj P.model).obj K) :=
  P.tensorModel.app K

/-- Evaluating `P.tensorModel` on `P.model` and composing with `P.modelIso` relates the cochain
model directly to `D.defect`. -/
def defectProjectionUnitViaModel (P : DefectProjection D) :
    P.tensorWithDefect.obj D.coordinates.unit ≅ DerivedCategory.Q.obj P.model :=
  P.tensorUnitIso ≪≫ P.modelIso.symm

/-- General `IsGE m` detection by finite rational comodules placed in single degrees `< m`. -/
theorem isGE_of_finite_tests {H : Type} [Ring H] [Bialgebra k H]
    [HasDerivedCategory.{1} (ComoduleCat k H)]
    (X : DerivedCategory (ComoduleCat k H)) (m : ℤ)
    (hX : ∀ (n : ℤ) (_ : n < m) (V : ComoduleCat k H) (_ : Module.Finite k V)
      (f : (singleFunctor (ComoduleCat k H) n).obj V ⟶ X), f = 0) :
    X.IsGE m :=
  (DerivedCategory.isGE_iff X m).2 fun n hn =>
    isZero_homology_of_finite_tests X n fun V hV f => hX n hn V hV f

/-- If every finite rational comodule in every degree has only the zero map to `X`, then all
perverse cohomology groups of `X` vanish. -/
theorem isZero_all_homology_of_finite_tests {H : Type} [Ring H] [Bialgebra k H]
    [HasDerivedCategory.{1} (ComoduleCat k H)]
    (X : DerivedCategory (ComoduleCat k H))
    (hX : ∀ (n : ℤ) (V : ComoduleCat k H) (_ : Module.Finite k V)
      (f : (singleFunctor (ComoduleCat k H) n).obj V ⟶ X), f = 0) :
    ∀ n : ℤ, IsZero ((DerivedCategory.homologyFunctor (ComoduleCat k H) n).obj X) :=
  fun n => isZero_homology_of_finite_tests X n fun V hV f => hX n V hV f

/-- `IsGE m` is invariant under isomorphism in `DerivedCategory A`. -/
theorem isGE_of_iso {A : Type*} [Category* A] [Abelian A] [HasDerivedCategory A]
    {X Y : DerivedCategory A} (e : X ≅ Y) (m : ℤ) [X.IsGE m] : Y.IsGE m :=
  (DerivedCategory.isGE_iff Y m).2 fun n hn =>
    ((DerivedCategory.isGE_iff X m).1 inferInstance n hn).of_iso
      ((DerivedCategory.homologyFunctor A n).mapIso e.symm)

/-- `IsLE m` is invariant under isomorphism in `DerivedCategory A`. -/
theorem isLE_of_iso {A : Type*} [Category* A] [Abelian A] [HasDerivedCategory A]
    {X Y : DerivedCategory A} (e : X ≅ Y) (m : ℤ) [X.IsLE m] : Y.IsLE m :=
  (DerivedCategory.isLE_iff Y m).2 fun n hn =>
    ((DerivedCategory.isLE_iff X m).1 inferInstance n hn).of_iso
      ((DerivedCategory.homologyFunctor A n).mapIso e.symm)

/-- Any two distinguished triangles on `D.defectUnit` have isomorphic cofibers, so `E.IsGE 2`
depends only on `D.CofiberBound`. -/
theorem isGE_two_of_cofiberBound {E : DerivedCategory D.coordinates.Rep}
    {j : D.defect ⟶ E} {b : E ⟶ D.coordinates.unit⟦(1 : ℤ)⟧}
    (hT : Triangle.mk D.defectUnit j b ∈ distTriang _)
    (hBound : D.CofiberBound) : E.IsGE 2 := by
  obtain ⟨Dplus, j', b', hT', hGE⟩ := hBound
  let isoTri := Pretriangulated.isoTriangleOfIso₁₂ (Triangle.mk D.defectUnit j' b')
    (Triangle.mk D.defectUnit j b) hT' hT (Iso.refl _) (Iso.refl _) (by simp)
  let e : Dplus ≅ E :=
    { hom := isoTri.hom.hom₃
      inv := isoTri.inv.hom₃
      hom_inv_id := congrArg TriangleMorphism.hom₃ isoTri.hom_inv_id
      inv_hom_id := congrArg TriangleMorphism.hom₃ isoTri.inv_hom_id }
  exact isGE_of_iso e 2

/-- From `D.CofiberBound`, every perverse cohomology group of `D.defect` in degree `n < 0`
vanishes (`D.defect.IsGE 0`). -/
theorem defect_isGE_zero_of_cofiberBound (hBound : D.CofiberBound) :
    D.defect.IsGE 0 := by
  obtain ⟨Dplus, j, b, hT, hGE⟩ := hBound
  have : D.coordinates.unit.IsGE 0 := by
    dsimp [GradedArcCoordinates.unit]
    infer_instance
  refine (DerivedCategory.isGE_iff D.defect 0).2 fun n hn => ?_
  let T := Triangle.mk D.defectUnit j b
  have hU : IsZero ((DerivedCategory.homologyFunctor D.coordinates.Rep n).obj
      D.coordinates.unit) :=
    D.coordinates.unit.isZero_of_isGE 0 n hn
  have hE : IsZero ((DerivedCategory.homologyFunctor D.coordinates.Rep n).obj Dplus) :=
    Dplus.isZero_of_isGE 2 n (by omega)
  have hEx := DerivedCategory.HomologySequence.exact₂ T hT n
  exact hEx.isZero_of_both_zeros (hU.eq_of_src _ _) (hE.eq_of_tgt _ _)

/-- From `D.CofiberBound`, the degree-one perverse cohomology of `D.defect` vanishes. -/
theorem defect_homology_one_isZero_of_cofiberBound (hBound : D.CofiberBound) :
    IsZero ((DerivedCategory.homologyFunctor D.coordinates.Rep 1).obj D.defect) := by
  obtain ⟨Dplus, j, b, hT, hGE⟩ := hBound
  have : D.coordinates.unit.IsLE 0 := by
    dsimp [GradedArcCoordinates.unit]
    infer_instance
  let T := Triangle.mk D.defectUnit j b
  have hU : IsZero ((DerivedCategory.homologyFunctor D.coordinates.Rep 1).obj
      D.coordinates.unit) :=
    D.coordinates.unit.isZero_of_isLE 0 1 (by decide)
  have hE : IsZero ((DerivedCategory.homologyFunctor D.coordinates.Rep 1).obj Dplus) :=
    Dplus.isZero_of_isGE 2 1 (by decide)
  have hEx := DerivedCategory.HomologySequence.exact₂ T hT 1
  exact hEx.isZero_of_both_zeros (hU.eq_of_src _ _) (hE.eq_of_tgt _ _)

/-- From `D.CofiberBound`, `D.defectUnit` induces an isomorphism on degree-zero perverse
cohomology `H⁰(unit) ≅ H⁰(defect)`. -/
theorem defect_homology_zero_isIso_of_cofiberBound (hBound : D.CofiberBound) :
    IsIso ((DerivedCategory.homologyFunctor D.coordinates.Rep 0).map D.defectUnit) := by
  obtain ⟨Dplus, j, b, hT, hGE⟩ := hBound
  let T := Triangle.mk D.defectUnit j b
  have hEm1 : IsZero ((DerivedCategory.homologyFunctor D.coordinates.Rep (-1)).obj Dplus) :=
    Dplus.isZero_of_isGE 2 (-1) (by decide)
  have hE0 : IsZero ((DerivedCategory.homologyFunctor D.coordinates.Rep 0).obj Dplus) :=
    Dplus.isZero_of_isGE 2 0 (by decide)
  have : Mono ((DerivedCategory.homologyFunctor D.coordinates.Rep 0).map T.mor₁) :=
    (DerivedCategory.HomologySequence.mono_homologyMap_mor₁_iff T hT (-1) 0 (by decide)).2
      (hEm1.eq_of_src _ _)
  have : Epi ((DerivedCategory.homologyFunctor D.coordinates.Rep 0).map T.mor₁) :=
    (DerivedCategory.HomologySequence.epi_homologyMap_mor₁_iff T hT 0).2
      (hE0.eq_of_tgt _ _)
  exact isIso_of_mono_of_epi ((DerivedCategory.homologyFunctor D.coordinates.Rep 0).map T.mor₁)

/-- Constructive isomorphism `H⁰(unit) ≅ H⁰(defect)` from `D.CofiberBound`. -/
def defectHomologyZeroIsoOfCofiberBound (hBound : D.CofiberBound) :
    (DerivedCategory.homologyFunctor D.coordinates.Rep 0).obj D.coordinates.unit ≅
      (DerivedCategory.homologyFunctor D.coordinates.Rep 0).obj D.defect :=
  haveI := defect_homology_zero_isIso_of_cofiberBound D hBound
  asIso ((DerivedCategory.homologyFunctor D.coordinates.Rep 0).map D.defectUnit)

/-- For any distinguished triangle `unit → defect → E → unit[1]` with `E.IsGE 2`, the map
`j : defect ⟶ E` induces an isomorphism on perverse cohomology in every degree `n ≥ 2`. -/
def defectHomologyGeTwoIso {E : DerivedCategory D.coordinates.Rep}
    {j : D.defect ⟶ E} {b : E ⟶ D.coordinates.unit⟦(1 : ℤ)⟧}
    (hT : Triangle.mk D.defectUnit j b ∈ distTriang _) (n : ℤ) (hn : 2 ≤ n) :
    (DerivedCategory.homologyFunctor D.coordinates.Rep n).obj D.defect ≅
      (DerivedCategory.homologyFunctor D.coordinates.Rep n).obj E := by
  let T := Triangle.mk D.defectUnit j b
  haveI : D.coordinates.unit.IsLE 0 := by
    dsimp [GradedArcCoordinates.unit]
    infer_instance
  have hn0 : IsZero ((DerivedCategory.homologyFunctor D.coordinates.Rep n).obj
      D.coordinates.unit) :=
    D.coordinates.unit.isZero_of_isLE 0 n (by omega)
  have hn1 : IsZero ((DerivedCategory.homologyFunctor D.coordinates.Rep (n + 1)).obj
      D.coordinates.unit) :=
    D.coordinates.unit.isZero_of_isLE 0 (n + 1) (by omega)
  haveI : Mono ((DerivedCategory.homologyFunctor D.coordinates.Rep n).map T.mor₂) :=
    (DerivedCategory.HomologySequence.mono_homologyMap_mor₂_iff T hT n).2
      (hn0.eq_of_src _ _)
  haveI : Epi ((DerivedCategory.homologyFunctor D.coordinates.Rep n).map T.mor₂) :=
    (DerivedCategory.HomologySequence.epi_homologyMap_mor₂_iff T hT n (n + 1) (by omega)).2
      (hn1.eq_of_tgt _ _)
  haveI := isIso_of_mono_of_epi ((DerivedCategory.homologyFunctor D.coordinates.Rep n).map T.mor₂)
  exact asIso ((DerivedCategory.homologyFunctor D.coordinates.Rep n).map T.mor₂)

/-- **Cross-Leaf Bridge (`DefectBound` + `RadialBoundary` + `VacuumSections` + `RotationCycles`)**:
Starting from `RadialBoundaryGeometry D` plus finite-test surjectivity/injectivity on
`D.unitComparison` and degree-two rotation cycles with character-lift vanishing, construct the
perverse bound `RadialBoundary D` and deduce `D.InvariantsVanish`. -/
theorem invariants_of_finiteTests_and_rotationCycles [CharZero k]
    (R : RadialBoundaryGeometry D)
    (surj : ∀ (n : ℤ) (_ : n < 2) (V : D.coordinates.Rep) (hV : Module.Finite k V),
      Function.Surjective (D.unitComparison (D.coordinates.finiteSingle V hV n)))
    (inj : ∀ (n : ℤ) (_ : n ≤ 2) (V : D.coordinates.Rep) (hV : Module.Finite k V),
      Function.Injective (D.unitComparison (D.coordinates.finiteSingle V hV n)))
    (cycles₂ : D.HasRotationCycles 2)
    (vanish₂ : ∀ q, Subsingleton (D.L.obj (D.coordinates.vacuumLift 2 q) ⟶
      C.derivedRepresentable one)) :
    D.CofiberBound ∧ D.defect.IsGE 0 ∧ D.InvariantsVanish := by
  let RB : RadialBoundary D := R.ofFiniteTests surj inj
  exact ⟨RB.cofiber, defect_isGE_zero_of_cofiberBound D RB.cofiber,
    invariants_of_rotationCycles_two RB cycles₂ vanish₂⟩

/-- Bundled Section 2 package certifying the rational tensor calculus, defect realization, and
perverse defect bounds across `RationalTensor`, `Defect`, and `DefectBound`. -/
structure RationalDefectBoundPackage {C : DGCat k} {one : C.Obj}
    (D : DefectRealization C one) where
  /-- The cofiber of `D.defectUnit` begins in perverse degree two. -/
  cofiberBound : D.CofiberBound
  /-- `D.defect` has no negative-degree perverse cohomology. -/
  defect_isGE_zero : D.defect.IsGE 0
  /-- The degree-one perverse cohomology of `D.defect` vanishes. -/
  defect_h1_isZero : IsZero ((DerivedCategory.homologyFunctor D.coordinates.Rep 1).obj D.defect)
  /-- `D.defectUnit` induces an isomorphism on `H⁰`. -/
  defectH0Iso : (DerivedCategory.homologyFunctor D.coordinates.Rep 0).obj D.coordinates.unit ≅
    (DerivedCategory.homologyFunctor D.coordinates.Rep 0).obj D.defect
  /-- Character lines multiply under `tensorComodule` by adding rotation weights. -/
  characterLineTensor : ∀ p q : ℤ,
    tensorComodule (D.coordinates.characterLine p) (D.coordinates.characterLine q) ≅
      D.coordinates.characterLine (p + q)
  /-- Forgetting the grading torus is monoidal for `tensorComodule`. -/
  forgetGradingTensor : ∀ M N : D.coordinates.Rep,
    D.coordinates.forgetGrading.obj (tensorComodule M N) ≅
      tensorComodule (D.coordinates.forgetGrading.obj M) (D.coordinates.forgetGrading.obj N)

/-- Construct the bundled Section 2 `RationalDefectBoundPackage` from finite-test unit-comparison
surjectivity and injectivity. -/
def rationalDefectBoundPackage {C : DGCat k} {one : C.Obj}
    (D : DefectRealization C one)
    (surj : ∀ (n : ℤ) (_ : n < 2) (V : D.coordinates.Rep) (hV : Module.Finite k V),
      Function.Surjective (D.unitComparison (D.coordinates.finiteSingle V hV n)))
    (inj : ∀ (n : ℤ) (_ : n ≤ 2) (V : D.coordinates.Rep) (hV : Module.Finite k V),
      Function.Injective (D.unitComparison (D.coordinates.finiteSingle V hV n))) :
    RationalDefectBoundPackage D :=
  let hBound := D.cofiberBound_of_unitComparison surj inj
  { cofiberBound := hBound
    defect_isGE_zero := defect_isGE_zero_of_cofiberBound D hBound
    defect_h1_isZero := defect_homology_one_isZero_of_cofiberBound D hBound
    defectH0Iso := defectHomologyZeroIsoOfCofiberBound D hBound
    characterLineTensor := tensorComoduleCharacterLineIso D.coordinates
    forgetGradingTensor := forgetGradingTensorIso D.coordinates }

end DefectAndDefectBoundCalculus

end RationalTensorAndDefectBounds

/-! ## Section 3: Even Internal Shift, Label Filtrations, Represented Labels & Shifted Cut Fibers -/

section ShiftedLabelsAndCutFibers

section EvenShiftCalculus

variable {k : Type} [CommRing k]

/-- Functorial action of `GComplex.evenShift j` on a chain map `f : GComplex.Hom A B`. -/
def evenShiftHom {A B : GComplex k} (f : GComplex.Hom A B) (j : ℤ) :
    GComplex.Hom (A.evenShift j) (B.evenShift j) where
  f := f.f
  comm := f.comm
  deg_le h q _ hx := f.deg_le (h + 2 * j) (q - 2 * j) hx

/-- `evenShiftHom` preserves the identity chain map. -/
theorem evenShiftHom_id (A : GComplex k) (j : ℤ) :
    evenShiftHom (GComplex.Hom.id A) j = GComplex.Hom.id (A.evenShift j) := rfl

/-- `evenShiftHom` preserves composition of chain maps. -/
theorem evenShiftHom_comp {A B C : GComplex k}
    (g : GComplex.Hom B C) (f : GComplex.Hom A B) (j : ℤ) :
    evenShiftHom (g.comp f) j = (evenShiftHom g j).comp (evenShiftHom f j) := rfl

/-- `evenShiftHom` preserves and reflects `QuasiIso`, since the underlying linear map and
differential are unchanged. -/
theorem evenShiftHom_quasiIso_iff {A B : GComplex k} (f : GComplex.Hom A B) (j : ℤ) :
    (evenShiftHom f j).QuasiIso ↔ f.QuasiIso := Iff.rfl

/-- Strict bigraded chain isomorphism `A.evenShift 0 ≅ A`. -/
def evenShiftZeroChainIso (A : GComplex k) :
    GComplex.ChainIso (A.evenShift 0) A where
  hom :=
    { f := LinearMap.id
      comm := rfl
      deg_le := fun h q x hx => by
        change x ∈ A.deg (h + 2 * 0) (q - 2 * 0) at hx
        simpa using hx }
  inv :=
    { f := LinearMap.id
      comm := rfl
      deg_le := fun h q x hx => by
        change x ∈ A.deg (h + 2 * 0) (q - 2 * 0)
        simpa using hx }
  left_inv _ := rfl
  right_inv _ := rfl

/-- Strict bigraded chain isomorphism `(A.evenShift i).evenShift j ≅ A.evenShift (i + j)`. -/
def evenShiftAddChainIso (A : GComplex k) (i j : ℤ) :
    GComplex.ChainIso ((A.evenShift i).evenShift j) (A.evenShift (i + j)) where
  hom :=
    { f := LinearMap.id
      comm := rfl
      deg_le := fun h q x hx => by
        change x ∈ A.deg (h + 2 * j + 2 * i) (q - 2 * j - 2 * i) at hx
        change x ∈ A.deg (h + 2 * (i + j)) (q - 2 * (i + j))
        have h1 : h + 2 * j + 2 * i = h + 2 * (i + j) := by omega
        have h2 : q - 2 * j - 2 * i = q - 2 * (i + j) := by omega
        rwa [← h1, ← h2] }
  inv :=
    { f := LinearMap.id
      comm := rfl
      deg_le := fun h q x hx => by
        change x ∈ A.deg (h + 2 * (i + j)) (q - 2 * (i + j)) at hx
        change x ∈ A.deg (h + 2 * j + 2 * i) (q - 2 * j - 2 * i)
        have h1 : h + 2 * j + 2 * i = h + 2 * (i + j) := by omega
        have h2 : q - 2 * j - 2 * i = q - 2 * (i + j) := by omega
        rwa [h1, h2] }
  left_inv _ := rfl
  right_inv _ := rfl

/-- Strict bigraded chain isomorphism `(A.evenShift j).evenShift (-j) ≅ A`. -/
def evenShiftNegCancelChainIso (A : GComplex k) (j : ℤ) :
    GComplex.ChainIso ((A.evenShift j).evenShift (-j)) A where
  hom :=
    { f := LinearMap.id
      comm := rfl
      deg_le := fun h q x hx => by
        change x ∈ A.deg (h + 2 * (-j) + 2 * j) (q - 2 * (-j) - 2 * j) at hx
        have h1 : h + 2 * (-j) + 2 * j = h := by omega
        have h2 : q - 2 * (-j) - 2 * j = q := by omega
        rwa [h1, h2] at hx }
  inv :=
    { f := LinearMap.id
      comm := rfl
      deg_le := fun h q x hx => by
        change x ∈ A.deg (h + 2 * (-j) + 2 * j) (q - 2 * (-j) - 2 * j)
        have h1 : h + 2 * (-j) + 2 * j = h := by omega
        have h2 : q - 2 * (-j) - 2 * j = q := by omega
        rwa [h1, h2] }
  left_inv _ := rfl
  right_inv _ := rfl

/-- Action of `evenShift j` on a `GComplex.ChainIso`. -/
def chainIsoEvenShift {A B : GComplex k} (e : GComplex.ChainIso A B) (j : ℤ) :
    GComplex.ChainIso (A.evenShift j) (B.evenShift j) where
  hom := evenShiftHom e.hom j
  inv := evenShiftHom e.inv j
  left_inv := e.left_inv
  right_inv := e.right_inv

/-- Functorial action of `evenShift j` on a morphism of right dg-modules. -/
def evenShiftRightHom {C : DGCat k} {M N : C.RightModule} (f : M ⟶ N) (j : ℤ) :
    M.evenShift j ⟶ N.evenShift j where
  app a := evenShiftHom (f.app a) j
  natural := f.natural

/-- Even internal shift of a right dg-module as a strict endofunctor of `C.RightModule`. -/
def rightModuleEvenShiftFunctor (C : DGCat k) (j : ℤ) :
    C.RightModule ⥤ C.RightModule where
  obj M := M.evenShift j
  map f := evenShiftRightHom f j
  map_id _ := rfl
  map_comp _ _ := rfl

/-- `rightModuleEvenShiftFunctor C j` preserves and reflects objectwise quasi-isomorphisms. -/
theorem rightModuleEvenShiftFunctor_quasiIso_iff (C : DGCat k) (j : ℤ)
    {M N : C.RightModule} (f : M ⟶ N) :
    C.rightModuleQuasiIso ((rightModuleEvenShiftFunctor C j).map f) ↔
      C.rightModuleQuasiIso f := Iff.rfl

/-- Strict natural isomorphism `rightModuleEvenShiftFunctor C 0 ≅ 𝟭 C.RightModule`. -/
def rightModuleEvenShiftZeroIso (C : DGCat k) :
    rightModuleEvenShiftFunctor C 0 ≅ 𝟭 C.RightModule :=
  NatIso.ofComponents
    (fun M =>
      { hom :=
          { app := fun a => (evenShiftZeroChainIso (M.obj a)).hom
            natural := fun _ _ _ _ => rfl }
        inv :=
          { app := fun a => (evenShiftZeroChainIso (M.obj a)).inv
            natural := fun _ _ _ _ => rfl }
        hom_inv_id := rfl
        inv_hom_id := rfl })
    (fun _ => rfl)

/-- Strict natural isomorphism
`rightModuleEvenShiftFunctor C i ⋙ rightModuleEvenShiftFunctor C j ≅
  rightModuleEvenShiftFunctor C (i + j)`. -/
def rightModuleEvenShiftAddIso (C : DGCat k) (i j : ℤ) :
    rightModuleEvenShiftFunctor C i ⋙ rightModuleEvenShiftFunctor C j ≅
      rightModuleEvenShiftFunctor C (i + j) :=
  NatIso.ofComponents
    (fun M =>
      { hom :=
          { app := fun a => (evenShiftAddChainIso (M.obj a) i j).hom
            natural := fun _ _ _ _ => rfl }
        inv :=
          { app := fun a => (evenShiftAddChainIso (M.obj a) i j).inv
            natural := fun _ _ _ _ => rfl }
        hom_inv_id := rfl
        inv_hom_id := rfl })
    (fun _ => rfl)

/-- Strict natural isomorphism cancelling `j` and `-j` on `C.RightModule`. -/
def rightModuleEvenShiftNegCancelIso (C : DGCat k) (j : ℤ) :
    rightModuleEvenShiftFunctor C j ⋙ rightModuleEvenShiftFunctor C (-j) ≅ 𝟭 C.RightModule :=
  NatIso.ofComponents
    (fun M =>
      { hom :=
          { app := fun a => (evenShiftNegCancelChainIso (M.obj a) j).hom
            natural := fun _ _ _ _ => rfl }
        inv :=
          { app := fun a => (evenShiftNegCancelChainIso (M.obj a) j).inv
            natural := fun _ _ _ _ => rfl }
        hom_inv_id := rfl
        inv_hom_id := rfl })
    (fun _ => rfl)

/-- The localization functor composed with `rightModuleEvenShiftFunctor C j` inverts all
objectwise quasi-isomorphisms. -/
theorem rightModuleEvenShift_inverts (C : DGCat k) (j : ℤ) :
    C.rightModuleQuasiIso.IsInvertedBy
      (rightModuleEvenShiftFunctor C j ⋙ C.rightModuleQuasiIso.Q) :=
  fun _ _ _ hf => Localization.inverts C.rightModuleQuasiIso.Q C.rightModuleQuasiIso _ hf

/-- The derived even internal shift endofunctor on `C.DerivedRightModules`. -/
def derivedEvenShift (C : DGCat k) (j : ℤ) :
    C.DerivedRightModules ⥤ C.DerivedRightModules :=
  Localization.lift (rightModuleEvenShiftFunctor C j ⋙ C.rightModuleQuasiIso.Q)
    (rightModuleEvenShift_inverts C j) C.rightModuleQuasiIso.Q

/-- Comparison natural isomorphism intertwining `Q` with `derivedEvenShift C j`. -/
def derivedEvenShiftFac (C : DGCat k) (j : ℤ) :
    C.rightModuleQuasiIso.Q ⋙ derivedEvenShift C j ≅
      rightModuleEvenShiftFunctor C j ⋙ C.rightModuleQuasiIso.Q :=
  Localization.fac (rightModuleEvenShiftFunctor C j ⋙ C.rightModuleQuasiIso.Q)
    (rightModuleEvenShift_inverts C j) C.rightModuleQuasiIso.Q

/-- Applying `derivedEvenShift C j` to a derived representable produces `C.shiftedRepresentable`. -/
def derivedEvenShiftRepresentable (C : DGCat k) (a : C.Obj) (j : ℤ) :
    (derivedEvenShift C j).obj (C.derivedRepresentable a) ≅ C.shiftedRepresentable a j :=
  (derivedEvenShiftFac C j).app (C.coyoneda a)

/-- The zero even shift of a representable is canonically isomorphic to `C.derivedRepresentable`. -/
def shiftedRepresentableZeroIso (C : DGCat k) (a : C.Obj) :
    C.shiftedRepresentable a 0 ≅ C.derivedRepresentable a :=
  C.rightModuleQuasiIso.Q.mapIso ((rightModuleEvenShiftZeroIso C).app (C.coyoneda a))

/-- Applying `derivedEvenShift C j` to `C.shiftedRepresentable a i` yields
`C.shiftedRepresentable a (i + j)`. -/
def derivedEvenShiftShiftedRepresentable (C : DGCat k) (a : C.Obj) (i j : ℤ) :
    (derivedEvenShift C j).obj (C.shiftedRepresentable a i) ≅
      C.shiftedRepresentable a (i + j) :=
  (derivedEvenShiftFac C j).app ((C.coyoneda a).evenShift i) ≪≫
    C.rightModuleQuasiIso.Q.mapIso ((rightModuleEvenShiftAddIso C i j).app (C.coyoneda a))

/-- The derived even shift by `j` and `-j` cancel naturally on `C.DerivedRightModules`. -/
def derivedEvenShiftCancelIso (C : DGCat k) (j : ℤ) :
    derivedEvenShift C j ⋙ derivedEvenShift C (-j) ≅ 𝟭 C.DerivedRightModules :=
  (Localization.fullyFaithfulWhiskeringLeft C.rightModuleQuasiIso.Q C.rightModuleQuasiIso
    C.DerivedRightModules).preimageIso
    ((Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (derivedEvenShiftFac C j) (derivedEvenShift C (-j)) ≪≫
      Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft (rightModuleEvenShiftFunctor C j) (derivedEvenShiftFac C (-j)) ≪≫
      (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (rightModuleEvenShiftNegCancelIso C j) C.rightModuleQuasiIso.Q ≪≫
      Functor.leftUnitor C.rightModuleQuasiIso.Q ≪≫
      (Functor.rightUnitor C.rightModuleQuasiIso.Q).symm)

end EvenShiftCalculus

section LabelGenerationAndRepresentedLabelsCalculus

section LabelFiltrationTheory

variable {H ι : Type*} [Category* H] [Abelian H] {L : ι → H}

/-- The zero object always admits the empty `LabelFiltration`. -/
theorem labelFiltration_zero_obj : LabelFiltration L (0 : H) :=
  .zero (isZero_zero H)

/-- Every single label `L a` admits a one-step `LabelFiltration`. -/
theorem labelFiltration_of_label (a : ι) : LabelFiltration L (L a) :=
  .step a (𝟙 (L a)) (0 : L a ⟶ 0) (comp_zero)
    { exact := by
        rw [ShortComplex.exact_iff_kernel_ι_comp_cokernel_π_zero]
        have hπ : cokernel.π (𝟙 (L a)) = 0 := by
          rw [← Category.id_comp (cokernel.π (𝟙 (L a))), cokernel.condition]
        rw [hπ, comp_zero]
      mono_f := inferInstance
      epi_g := epi_of_target_iso_zero _ (Iso.refl 0) }
    (.zero (isZero_zero H))

/-- `LabelFiltration L` is closed under isomorphism in `H`. -/
theorem labelFiltration_of_iso {X Y : H} (hX : LabelFiltration L X) (e : X ≅ Y) :
    LabelFiltration L Y := by
  induction hX generalizing Y with
  | zero hz => exact .zero (hz.of_iso e.symm)
  | step a i p w hEx hTail _ =>
    have hComp : (i ≫ e.hom) ≫ (e.inv ≫ p) = 0 := by
      rw [Category.assoc, e.hom_inv_id_assoc, w]
    have hIsoSC : ShortComplex.mk i p w ≅ ShortComplex.mk (i ≫ e.hom) (e.inv ≫ p) hComp :=
      ShortComplex.isoMk (Iso.refl _) e (Iso.refl _) (by simp) (by simp)
    exact .step a (i ≫ e.hom) (e.inv ≫ p) hComp
      (ShortComplex.shortExact_of_iso hIsoSC hEx) hTail

/-- `LabelFiltration L` is closed under finite biproducts `X ⊞ Y`. -/
theorem labelFiltration_biprod {X Y : H}
    (hX : LabelFiltration L X) (hY : LabelFiltration L Y) :
    LabelFiltration L (X ⊞ Y) := by
  induction hX with
  | @zero X₀ hz =>
    have e : Y ≅ X₀ ⊞ Y :=
      { hom := biprod.inr
        inv := biprod.snd
        hom_inv_id := biprod.inr_snd
        inv_hom_id := by
          apply biprod.hom_ext'
          · exact hz.eq_of_src _ _
          · simp }
    exact labelFiltration_of_iso hY e
  | @step X₀ Q₀ a i p w hEx _ ih =>
    let f : L a ⟶ X₀ ⊞ Y := i ≫ biprod.inl
    let g : X₀ ⊞ Y ⟶ Q₀ ⊞ Y := biprod.map p (𝟙 Y)
    have hfg : f ≫ g = 0 := by
      change (i ≫ biprod.inl) ≫ biprod.map p (𝟙 Y) = 0
      rw [Category.assoc, biprod.inl_map, ← Category.assoc, w, zero_comp]
    have : Mono i := hEx.mono_f
    have : Epi p := hEx.epi_g
    have hMono : Mono f := mono_comp i biprod.inl
    have hEpi : Epi g := by
      refine ⟨fun {Z} u v huv => ?_⟩
      apply biprod.hom_ext'
      · have h1 := biprod.inl ≫= huv
        simp only [g, biprod.inl_map_assoc] at h1
        exact (cancel_epi p).1 h1
      · have h2 := biprod.inr ≫= huv
        simpa [g] using h2
    have hExact : (ShortComplex.mk f g hfg).Exact := by
      rw [ShortComplex.exact_iff_kernel_ι_comp_cokernel_π_zero]
      have hLift : kernel.ι g ≫ biprod.snd = 0 := by
        have h2 := kernel.condition g =≫ biprod.snd
        rw [Category.assoc, show g ≫ biprod.snd = biprod.snd ≫ 𝟙 Y from biprod.map_snd p (𝟙 Y),
          Category.comp_id, zero_comp] at h2
        exact h2
      have hFac : kernel.ι g = (kernel.ι g ≫ biprod.fst) ≫ biprod.inl := by
        apply biprod.hom_ext
        · simp
        · simp [hLift]
      have hp0 : (kernel.ι g ≫ biprod.fst) ≫ p = 0 := by
        have h1 := kernel.condition g =≫ biprod.fst
        rw [Category.assoc, show g ≫ biprod.fst = biprod.fst ≫ p from biprod.map_fst p (𝟙 Y),
          ← Category.assoc, zero_comp] at h1
        exact h1
      obtain ⟨t, ht⟩ := hEx.exact.lift' (kernel.ι g ≫ biprod.fst) hp0
      have hker : kernel.ι g = t ≫ f := by
        rw [hFac, ← ht, Category.assoc]
      rw [hker, Category.assoc, cokernel.condition, comp_zero]
    exact .step a f g hfg { exact := hExact, mono_f := hMono, epi_g := hEpi } ih

/-- If every object of `H` has a `LabelFiltration L`, then `HasFilteredCovers L` holds. -/
theorem hasFilteredCovers_of_forall_labelFiltration (hAll : ∀ X : H, LabelFiltration L X) :
    HasFilteredCovers L :=
  fun X => ⟨X, hAll X, 𝟙 X, inferInstance⟩

/-- Under non-vanishing and Schur orthogonality of labels, `HasFilteredCovers L` is equivalent
to every object of `H` admitting a finite `LabelFiltration L`. -/
theorem hasFilteredCovers_iff_forall_labelFiltration
    (nonzero : ∀ a, ¬IsZero (L a))
    (schur : ∀ a b (f : L a ⟶ L b), f ≠ 0 → IsIso f) :
    HasFilteredCovers L ↔ ∀ X : H, LabelFiltration L X :=
  ⟨fun hCov => labelFiltration_of_covers hCov nonzero schur,
    hasFilteredCovers_of_forall_labelFiltration⟩

/-- Under Schur orthogonality, any morphism between non-isomorphic labels vanishes. -/
theorem label_hom_eq_zero_of_not_iso
    (schur : ∀ a b (f : L a ⟶ L b), f ≠ 0 → IsIso f)
    {a b : ι} (hne : ¬Nonempty (L a ≅ L b)) (f : L a ⟶ L b) :
    f = 0 := by
  by_contra hf
  have : IsIso f := schur a b f hf
  exact hne ⟨asIso f⟩

/-- Under filtered covers and Schur orthogonality, every nonzero object receives a nonzero
monomorphism from some label. -/
theorem exists_mono_from_label_of_nonzero (cover : HasFilteredCovers L)
    (nonzero : ∀ a, ¬IsZero (L a))
    (schur : ∀ a b (f : L a ⟶ L b), f ≠ 0 → IsIso f)
    {X : H} (hx : ¬IsZero X) :
    ∃ (a : ι) (f : L a ⟶ X), Mono f ∧ f ≠ 0 := by
  obtain ⟨a, f, hf⟩ := label_maps_to_nonzero cover hx
  have : Simple (L a) := simple_label_of_covers cover nonzero schur a
  exact ⟨a, f, mono_of_ne_zero_from_simple hf, hf⟩

end LabelFiltrationTheory

section RepresentedLabelsTheory

variable {k : Type} [Field k] {C : DGCat k} {H : Type*} [Category* H] [Abelian H]
  (I : H ⥤ C.DerivedRightModules)

/-- Transport a `Representative I X` along an isomorphism `X ≅ Y`. -/
def representativeOfIso {X Y : H} (r : Representative I X) (e : X ≅ Y) :
    Representative I Y :=
  ⟨r.1, I.mapIso e.symm ≪≫ r.2⟩

/-- Any zero object in `H` inherits a `Representative` from `Representative I 0`. -/
def representativeOfIsZero (zeroRep : Representative I 0) {X : H} (hX : IsZero X) :
    Representative I X :=
  ⟨zeroRep.1, I.mapIso hX.isoZero ≪≫ zeroRep.2⟩

/-- Translate the grading character of a `ShiftedPureLabel` by `j : ℤ`. -/
def shiftedPureLabelShift (s : ShiftedPureLabel) (j : ℤ) : ShiftedPureLabel where
  highestWeight := s.highestWeight
  determinantTwist := s.determinantTwist
  gradingCharacter := s.gradingCharacter + j

/-- Zero grading translation fixes a `ShiftedPureLabel`. -/
theorem shiftedPureLabelShift_zero (s : ShiftedPureLabel) :
    shiftedPureLabelShift s 0 = s := by
  cases s
  simp [shiftedPureLabelShift]

/-- Grading translations of a `ShiftedPureLabel` are additive. -/
theorem shiftedPureLabelShift_add (s : ShiftedPureLabel) (i j : ℤ) :
    shiftedPureLabelShift (shiftedPureLabelShift s i) j = shiftedPureLabelShift s (i + j) := by
  cases s
  simp [shiftedPureLabelShift, add_assoc]

/-- The unshifted `ShiftedPureLabel` with grading character `0` has derived module isomorphic to
`C.derivedRepresentable`. -/
def shiftedPureLabelModuleZero (pure : ℕ × ℤ → C.Obj) (hw : ℕ) (det : ℤ) :
    (ShiftedPureLabel.mk hw det 0).module pure ≅ C.derivedRepresentable (pure (hw, det)) :=
  shiftedRepresentableZeroIso C (pure (hw, det))

/-- Applying `derivedEvenShift C j` to `s.module pure` produces
`(shiftedPureLabelShift s j).module pure`. -/
def derivedEvenShiftShiftedPureLabelModule (pure : ℕ × ℤ → C.Obj)
    (s : ShiftedPureLabel) (j : ℤ) :
    (derivedEvenShift C j).obj (s.module pure) ≅
      (shiftedPureLabelShift s j).module pure :=
  derivedEvenShiftShiftedRepresentable C (pure (s.highestWeight, s.determinantTwist))
    s.gradingCharacter j

/-- Every chosen label of a `HeartLabelPresentation` is simple in `H`. -/
theorem heartLabelPresentation_simple {pure : ℕ × ℤ → C.Obj}
    (p : HeartLabelPresentation I pure) (s : ShiftedPureLabel) :
    Simple (chosenHeartLabel I pure p.membership s) :=
  simple_label_of_covers p.covers p.nonzero p.schur s

/-- Every simple object of `H` is isomorphic to a chosen shifted pure label from `p`. -/
theorem heartLabelPresentation_classify_simple {pure : ℕ × ℤ → C.Obj}
    (p : HeartLabelPresentation I pure) (X : H) [Simple X] :
    ∃ s : ShiftedPureLabel, Nonempty (X ≅ chosenHeartLabel I pure p.membership s) :=
  simple_covered_of_covers p.covers p.nonzero p.schur X

/-- Every object of `H` admits a finite `LabelFiltration` by the chosen shifted pure labels. -/
theorem heartLabelPresentation_filtration {pure : ℕ × ℤ → C.Obj}
    (p : HeartLabelPresentation I pure) (X : H) :
    LabelFiltration (chosenHeartLabel I pure p.membership) X :=
  labelFiltration_of_covers p.covers p.nonzero p.schur X

/-- Every chosen label of a `HeartLabelPresentation` is nonzero, so a fully faithful realization
into the raw scalar dg category cannot simultaneously represent `0` and any chosen label. -/
theorem heartLabelPresentation_scalar_obstruction
    (J : H ⥤ (DGCat.ofAlgebra (k := k) k).DerivedRightModules)
    (ff : J.FullyFaithful) (pure : ℕ × ℤ → (DGCat.ofAlgebra (k := k) k).Obj)
    (p : HeartLabelPresentation J pure) (s : ShiftedPureLabel) :
    ¬ (Nonempty (Representative J (chosenHeartLabel J pure p.membership s)) ∧
        Nonempty (Representative J 0)) :=
  scalar_representability_obstruction J ff (chosenHeartLabel J pure p.membership s) (p.nonzero s)

end RepresentedLabelsTheory

end LabelGenerationAndRepresentedLabelsCalculus

section CutFiberAndShiftedCutCalculus

variable {k : Type} [Field k]

/-- `perverseMap` preserves the identity chain map. -/
theorem perverseMap_id (A : GComplex k) (n : ℤ) :
    perverseMap (GComplex.Hom.id A) n = LinearMap.id := by
  ext ⟨x, hx⟩
  exact GComplex.Hom.mapH_id A x

/-- `perverseMap` preserves composition of chain maps. -/
theorem perverseMap_comp {A B D : GComplex k}
    (g : GComplex.Hom B D) (f : GComplex.Hom A B) (n : ℤ) :
    perverseMap (g.comp f) n = (perverseMap g n).comp (perverseMap f n) := by
  ext ⟨x, hx⟩
  exact GComplex.Hom.mapH_comp g f x

/-- `perverseMap` respects pointwise equality of chain maps. -/
theorem perverseMap_congr {A B : GComplex k} {f g : GComplex.Hom A B}
    (h : ∀ x, f.f x = g.f x) (n : ℤ) :
    perverseMap f n = perverseMap g n := by
  ext ⟨x, hx⟩
  exact GComplex.Hom.mapH_congr h x

/-- `perverseIso` applied to the identity chain map is the identity isomorphism. -/
theorem perverseIso_id (A : GComplex k) (n : ℤ) :
    perverseIso (GComplex.Hom.id A) (GComplex.Hom.quasiIso_of_bijective _ Function.bijective_id) n =
      Iso.refl (ModuleCat.of k ↥(A.Hδ n)) := by
  apply Iso.ext
  apply ModuleCat.hom_ext
  exact perverseMap_id A n

/-- `perverseIso` is functorial under composition of quasi-isomorphisms. -/
theorem perverseIso_comp {A B D : GComplex k}
    (f : GComplex.Hom A B) (hf : f.QuasiIso)
    (g : GComplex.Hom B D) (hg : g.QuasiIso) (n : ℤ) :
    perverseIso (g.comp f)
      (by
        rw [GComplex.Hom.QuasiIso,
          show (g.comp f).mapH = g.mapH ∘ₗ f.mapH from LinearMap.ext (GComplex.Hom.mapH_comp g f)]
        exact hg.comp hf) n =
      perverseIso f hf n ≪≫ perverseIso g hg n := by
  apply Iso.ext
  apply ModuleCat.hom_ext
  exact perverseMap_comp g f n

/-- A strict bigraded `GComplex.ChainIso` induces an isomorphism on every perverse cohomology
group via `perverseIso`. -/
def chainIsoPerverseIso {A B : GComplex k} (e : GComplex.ChainIso A B) (n : ℤ) :
    ModuleCat.of k ↥(A.Hδ n) ≅ ModuleCat.of k ↥(B.Hδ n) :=
  perverseIso e.hom (e.hom.quasiIso_of_bijective ⟨e.left_inv.injective, e.right_inv.surjective⟩) n

/-- `evenShiftBar M L j` is a quasi-isomorphism for every right module `M`, left module `L`,
and integer shift `j`. -/
theorem evenShiftBar_quasiIso {C : DGCat k} (M : C.RightModule) (L : C.LeftModule) (j : ℤ) :
    (evenShiftBar M L j).QuasiIso :=
  (evenShiftBar M L j).quasiIso_of_bijective (evenShiftBar_bijective M L j)

/-- `evenShiftBar M L j` upgrades to a strict `GComplex.ChainIso`. -/
def evenShiftBarChainIso {C : DGCat k} (M : C.RightModule) (L : C.LeftModule) (j : ℤ) :
    GComplex.ChainIso ((barTensor M L).evenShift j) (barTensor (M.evenShift j) L) where
  hom := evenShiftBar M L j
  inv :=
    { f := barMapFirst (unshiftEndpoint M j) L
      comm := by
        change barMapFirst (unshiftEndpoint M j) L ∘ₗ (barTensor (M.evenShift j) L).d = _
        have hz : barMapFirst (M := M.evenShift j) (M' := M) 0 L = 0 :=
          (barMapFirstLinear (M.evenShift j) M L).map_zero
        simpa only [hz, zero_add] using
          (barMapFirst_d (unshiftEndpoint M j) 0 (unshiftEndpoint M j)
            (fun _ x => (zero_add _).symm) (fun _ _ => rfl) (fun _ _ _ _ => rfl) L).symm
      deg_le := fun h q x hx => by
        change barMapFirst (unshiftEndpoint M j) L x ∈ (barTensor M L).deg (h + 2 * j) (q - 2 * j)
        simpa only [show 2 * j + h = h + 2 * j by omega, show -(2 * j) + q = q - 2 * j by omega]
          using barMapFirst_bideg (2 * j) (-(2 * j)) (unshiftEndpoint M j)
            (fun c a b y hy => show y ∈ (M.obj c).deg (2 * j + a) (-(2 * j) + b) from by
              change y ∈ (M.obj c).deg (a + 2 * j) (b - 2 * j) at hy
              simpa only [show 2 * j + a = a + 2 * j by omega,
                show -(2 * j) + b = b - 2 * j by omega] using hy)
            L h q x hx }
  left_inv x := LinearMap.congr_fun
    ((barMapFirst_comp (unshiftEndpoint M j) (shiftEndpoint M j) L).trans (barMapFirst_id M L)) x
  right_inv x := LinearMap.congr_fun
    ((barMapFirst_comp (shiftEndpoint M j) (unshiftEndpoint M j) L).trans
      (barMapFirst_id (M.evenShift j) L)) x

/-- Underlying homology value of `(forgetEvenShift A j n).hom`. -/
theorem forgetEvenShift_hom_val (A : GComplex k) (j n : ℤ)
    (x : ModuleCat.of k ↥((A.evenShift j).Hδ n)) :
    ((forgetEvenShift A j n).hom.hom x).val = x.val := rfl

/-- Underlying homology value of `(forgetEvenShift A j n).inv`. -/
theorem forgetEvenShift_inv_val (A : GComplex k) (j n : ℤ)
    (x : ModuleCat.of k ↥(A.Hδ n)) :
    ((forgetEvenShift A j n).inv.hom x).val = x.val := rfl

/-- Underlying homology value of `(perverseIso f hf n).hom`. -/
theorem perverseIso_hom_val {A B : GComplex k} (f : GComplex.Hom A B) (hf : f.QuasiIso)
    (n : ℤ) (x : ModuleCat.of k ↥(A.Hδ n)) :
    ((perverseIso f hf n).hom.hom x).val = f.mapH x.val := rfl

/-- `evenShiftBar` commutes naturally with `barMapRight f L` on chains. -/
theorem evenShiftBar_natural {C : DGCat k} {M N : C.RightModule} (f : M ⟶ N)
    (L : C.LeftModule) (j : ℤ) (x : (barTensor M L).V) :
    (barMapRight (evenShiftRightHom f j) L).f ((evenShiftBar M L j).f x) =
      (evenShiftBar N L j).f ((barMapRight f L).f x) := by
  have hL : barMapRV (evenShiftRightHom f j) L =
      barMapFirst (M := M.evenShift j) (M' := N.evenShift j) (fun c => (f.app c).f) L :=
    barTensor_ext fun s y =>
      (barMapRV_incl (evenShiftRightHom f j) L s y).trans
        (barMapFirst_incl (M := M.evenShift j) (M' := N.evenShift j)
          (fun c => (f.app c).f) L s y).symm
  have hR : barMapRV f L = barMapFirst (M := M) (M' := N) (fun c => (f.app c).f) L :=
    barTensor_ext fun s y =>
      (barMapRV_incl f L s y).trans
        (barMapFirst_incl (M := M) (M' := N) (fun c => (f.app c).f) L s y).symm
  change (barMapRV (evenShiftRightHom f j) L ∘ₗ barMapFirst (shiftEndpoint M j) L) x =
    (barMapFirst (shiftEndpoint N j) L ∘ₗ barMapRV f L) x
  rw [hL, hR, barMapFirst_comp, barMapFirst_comp]
  have hf1 : (fun c => (f.app c).f ∘ₗ shiftEndpoint M j c) = (fun c => (f.app c).f) :=
    funext fun c => LinearMap.comp_id (f.app c).f
  have hf2 : (fun c => shiftEndpoint N j c ∘ₗ (f.app c).f) = (fun c => (f.app c).f) :=
    funext fun c => LinearMap.id_comp (f.app c).f
  rw [hf1, hf2]

/-- Abstract naturality square intertwining `perverseIso` and `forgetEvenShift` along any pair
of chain maps commuting with quasi-isomorphisms out of even-shifted complexes. -/
theorem perverseIso_forgetEvenShift_natural {A B A' B' : GComplex k} (j n : ℤ)
    (f : GComplex.Hom A B) (g : GComplex.Hom A' B')
    (eA : GComplex.Hom (A.evenShift j) A') (heA : eA.QuasiIso)
    (eB : GComplex.Hom (B.evenShift j) B') (heB : eB.QuasiIso)
    (hcomm : ∀ z, g.f (eA.f z) = eB.f (f.f z)) :
    ModuleCat.ofHom (perverseMap g n) ≫
        (perverseIso eB heB n).inv ≫ (forgetEvenShift B j n).hom =
      ((perverseIso eA heA n).inv ≫ (forgetEvenShift A j n).hom) ≫
        ModuleCat.ofHom (perverseMap f n) := by
  let isoA := perverseIso eA heA n
  let isoB := perverseIso eB heB n
  let uA := forgetEvenShift A j n
  let uB := forgetEvenShift B j n
  let φ := ModuleCat.ofHom (perverseMap g n)
  let ψ := ModuleCat.ofHom (perverseMap f n)
  have hSq : isoA.hom ≫ φ = uA.hom ≫ ψ ≫ uB.inv ≫ isoB.hom := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    change g.mapH (eA.mapH x.val) = eB.mapH (f.mapH x.val)
    obtain ⟨z, hz, hzx⟩ := GComplex.exists_cls x.val
    rw [← hzx]
    exact GComplex.cls_congr _ _ _ (hcomm z)
  calc
    φ ≫ isoB.inv ≫ uB.hom
        = (isoA.inv ≫ isoA.hom) ≫ φ ≫ isoB.inv ≫ uB.hom := by
          rw [isoA.inv_hom_id, Category.id_comp]
    _ = isoA.inv ≫ (isoA.hom ≫ φ) ≫ isoB.inv ≫ uB.hom := by simp only [Category.assoc]
    _ = isoA.inv ≫ (uA.hom ≫ ψ ≫ uB.inv ≫ isoB.hom) ≫ isoB.inv ≫ uB.hom := by rw [hSq]
    _ = (isoA.inv ≫ uA.hom) ≫ ψ ≫ uB.inv ≫ (isoB.hom ≫ isoB.inv) ≫ uB.hom := by
        simp only [Category.assoc]
    _ = (isoA.inv ≫ uA.hom) ≫ ψ ≫ (uB.inv ≫ uB.hom) := by
        rw [isoB.hom_inv_id, Category.id_comp]
    _ = (isoA.inv ≫ uA.hom) ≫ ψ := by rw [uB.inv_hom_id, Category.comp_id]

/-- `cutBarFiber L n` is strictly naturally isomorphic to its precomposition with
`rightModuleEvenShiftFunctor C j`. -/
def cutBarFiberEvenShiftIso {C : DGCat k} (L : C.LeftModule) (n j : ℤ) :
    rightModuleEvenShiftFunctor C j ⋙ cutBarFiber L n ≅ cutBarFiber L n :=
  NatIso.ofComponents
    (fun M =>
      (perverseIso (evenShiftBar M L j) (evenShiftBar_quasiIso M L j) n).symm ≪≫
        forgetEvenShift (barTensor M L) j n)
    (fun {M N} f =>
      perverseIso_forgetEvenShift_natural j n
        (barMapRight f L)
        (barMapRight (evenShiftRightHom f j) L)
        (evenShiftBar M L j) (evenShiftBar_quasiIso M L j)
        (evenShiftBar N L j) (evenShiftBar_quasiIso N L j)
        (evenShiftBar_natural f L j))

/-- **Cross-Leaf Bridge (`EvenShift` + `CutFiber` + `ShiftedCut`)**:
The derived perverse cut fiber `derivedCutFiber L n` is naturally invariant under the derived
even internal shift `derivedEvenShift C j` on the entire category `C.DerivedRightModules`. -/
def derivedCutFiberEvenShiftIso {C : DGCat k} (L : C.LeftModule) (n j : ℤ) :
    derivedEvenShift C j ⋙ derivedCutFiber L n ≅ derivedCutFiber L n :=
  (Localization.fullyFaithfulWhiskeringLeft C.rightModuleQuasiIso.Q C.rightModuleQuasiIso
    (ModuleCat k)).preimageIso
    ((Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (derivedEvenShiftFac C j) (derivedCutFiber L n) ≪≫
      Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft (rightModuleEvenShiftFunctor C j)
        (Localization.fac (cutBarFiber L n) (cutBarFiber_inverts L n) C.rightModuleQuasiIso.Q) ≪≫
      cutBarFiberEvenShiftIso L n j ≪≫
      (Localization.fac (cutBarFiber L n) (cutBarFiber_inverts L n) C.rightModuleQuasiIso.Q).symm)

/-- Direct comparison between `shiftedCutFiber` and `derivedCutFiberRepresentable`: shifting a
representable does not change its perverse cut fiber. -/
def shiftedCutFiberIsoRepresentable {C : DGCat k} (L : C.LeftModule) (n : ℤ) (a : C.Obj) (j : ℤ) :
    (derivedCutFiber L n).obj (C.shiftedRepresentable a j) ≅
      (derivedCutFiber L n).obj (C.derivedRepresentable a) :=
  shiftedCutFiber L n a j ≪≫ (derivedCutFiberRepresentable L n a).symm

/-- Any two even shifts `j₁, j₂` of the same glued object `glue.obj a` have canonically
isomorphic perverse cut fibers under `glue.induceLeft L`. -/
def shiftedGeometricCutFiberShiftIndependent {C D : DGCat k} (glue : DGFunctor C D)
    (L : C.LeftModule) (a : C.Obj) (compare : ∀ b, (glue.map b a).QuasiIso) (j₁ j₂ n : ℤ) :
    (derivedCutFiber (glue.induceLeft L) n).obj (D.shiftedRepresentable (glue.obj a) j₁) ≅
      (derivedCutFiber (glue.induceLeft L) n).obj (D.shiftedRepresentable (glue.obj a) j₂) :=
  shiftedGeometricCutFiber glue L a compare j₁ n ≪≫
    (shiftedGeometricCutFiber glue L a compare j₂ n).symm

/-- **Cross-Leaf Bridge (`RepresentedLabels` + `EvenShift` + `CutFiber` + `ShiftedCut`)**:
Evaluating `derivedCutFiber L n` on any chosen geometric heart label `s : ShiftedPureLabel`
recovers the perverse cohomology `(L.obj (pure (s.highestWeight, s.determinantTwist))).Hδ n`,
completely independent of `s.gradingCharacter`. -/
def chosenHeartLabelCutFiberIso {C : DGCat k} {H : Type*} [Category* H] [Abelian H]
    (I : H ⥤ C.DerivedRightModules) (pure : ℕ × ℤ → C.Obj)
    (p : HeartLabelPresentation I pure) (L : C.LeftModule) (n : ℤ) (s : ShiftedPureLabel) :
    (derivedCutFiber L n).obj (I.obj (chosenHeartLabel I pure p.membership s)) ≅
      ModuleCat.of k ↥((L.obj (pure (s.highestWeight, s.determinantTwist))).Hδ n) :=
  (derivedCutFiber L n).mapIso (chosenHeartLabelIso I pure p.membership s) ≪≫
    shiftedCutFiber L n (pure (s.highestWeight, s.determinantTwist)) s.gradingCharacter

/-- **Cross-Leaf Bridge (`RepresentedLabels` + `EvenShift` + `CutFiber` + `ShiftedCut` +
gluing)**: When pure labels lie in the image of a dg gluing functor `glue : DGFunctor C D`
satisfying incoming quasi-isomorphism comparisons, the perverse cut fiber of every chosen heart
label evaluates to the cut-model cohomology
`(L.obj (pureCut (s.highestWeight, s.determinantTwist))).Hδ n`. -/
def chosenHeartLabelGeometricCutFiberIso {C D : DGCat k} {H : Type*} [Category* H] [Abelian H]
    (glue : DGFunctor C D) (I : H ⥤ D.DerivedRightModules) (pureCut : ℕ × ℤ → C.Obj)
    (p : HeartLabelPresentation I (fun x => glue.obj (pureCut x)))
    (L : C.LeftModule)
    (compare : ∀ x b, (glue.map b (pureCut x)).QuasiIso)
    (n : ℤ) (s : ShiftedPureLabel) :
    (derivedCutFiber (glue.induceLeft L) n).obj
        (I.obj (chosenHeartLabel I (fun x => glue.obj (pureCut x)) p.membership s)) ≅
      ModuleCat.of k ↥((L.obj (pureCut (s.highestWeight, s.determinantTwist))).Hδ n) :=
  (derivedCutFiber (glue.induceLeft L) n).mapIso
      (chosenHeartLabelIso I (fun x => glue.obj (pureCut x)) p.membership s) ≪≫
    shiftedGeometricCutFiber glue L (pureCut (s.highestWeight, s.determinantTwist))
      (compare (s.highestWeight, s.determinantTwist)) s.gradingCharacter n

/-- Bundled Section 3 package certifying even-shift invariance, heart label classification,
finite filtrations, representability, and shifted cut-fiber evaluation across `EvenShift`,
`LabelGeneration`, `RepresentedLabels`, `CutFiber`, and `ShiftedCut`. -/
structure ShiftedLabelCutFiberPackage {C : DGCat k} {H : Type*} [Category* H] [Abelian H]
    (I : H ⥤ C.DerivedRightModules) (pure : ℕ × ℤ → C.Obj)
    (p : HeartLabelPresentation I pure) (L : C.LeftModule) where
  /-- Every chosen label is simple in `H`. -/
  label_simple : ∀ s : ShiftedPureLabel, Simple (chosenHeartLabel I pure p.membership s)
  /-- Every simple object of `H` is isomorphic to some chosen shifted pure label. -/
  simple_classified : ∀ X : H, [Simple X] →
    ∃ s : ShiftedPureLabel, Nonempty (X ≅ chosenHeartLabel I pure p.membership s)
  /-- Every object of `H` admits a finite `LabelFiltration` by the chosen labels. -/
  all_filtered : ∀ X : H, LabelFiltration (chosenHeartLabel I pure p.membership) X
  /-- Shift-invariance of the derived cut fiber in every perverse degree `n` and even shift `j`. -/
  fiberShiftInvariance : ∀ n j : ℤ,
    derivedEvenShift C j ⋙ derivedCutFiber L n ≅ derivedCutFiber L n
  /-- Explicit perverse cut-fiber evaluation on every chosen heart label. -/
  labelCutFiber : ∀ (n : ℤ) (s : ShiftedPureLabel),
    (derivedCutFiber L n).obj (I.obj (chosenHeartLabel I pure p.membership s)) ≅
      ModuleCat.of k ↥((L.obj (pure (s.highestWeight, s.determinantTwist))).Hδ n)

/-- Construct the bundled Section 3 `ShiftedLabelCutFiberPackage`. -/
def shiftedLabelCutFiberPackage {C : DGCat k} {H : Type*} [Category* H] [Abelian H]
    (I : H ⥤ C.DerivedRightModules) (pure : ℕ × ℤ → C.Obj)
    (p : HeartLabelPresentation I pure) (L : C.LeftModule) :
    ShiftedLabelCutFiberPackage I pure p L where
  label_simple := heartLabelPresentation_simple I p
  simple_classified := fun X _ => heartLabelPresentation_classify_simple I p X
  all_filtered := heartLabelPresentation_filtration I p
  fiberShiftInvariance := fun n j => derivedCutFiberEvenShiftIso L n j
  labelCutFiber := fun n s => chosenHeartLabelCutFiberIso I pure p L n s

end CutFiberAndShiftedCutCalculus

end ShiftedLabelsAndCutFibers

/-! ## Section 4: Normalized Band-Mate Comparison & Identity-Band Self-Gluing Cuts -/

section BandMateAndIdentityBandCut

section ClosedProjectorCalculus

set_option backward.isDefEq.respectTransparency false

variable {k : Type} [CommRing k]

/-- The identity `ClosedProjector` on an object `a : C.Obj`. -/
def closedProjectorId (C : DGCat k) (a : C.Obj) : ClosedProjector C where
  obj := a
  p := C.id a
  degree := C.id_deg a
  closed := C.id_closed a
  idem := C.id_compL a a (C.id a)

/-- The zero `ClosedProjector` on an object `a : C.Obj`. -/
def closedProjectorZero (C : DGCat k) (a : C.Obj) : ClosedProjector C where
  obj := a
  p := 0
  degree := Submodule.zero_mem _
  closed := map_zero _
  idem := map_zero _

/-- Mapping a `ClosedProjector` along `DGFunctor.id C` recovers the same projector. -/
theorem closedProjector_map_id {C : DGCat k} (X : ClosedProjector C) :
    X.map (DGFunctor.id C) = X := by
  cases X
  rfl

/-- Mapping a `ClosedProjector` along a composite dg functor agrees with sequential mapping. -/
theorem closedProjector_map_comp {C D E : DGCat k}
    (F : DGFunctor C D) (G : DGFunctor D E) (X : ClosedProjector C) :
    X.map (F.comp G) = (X.map F).map G := rfl

/-- The `sandwich` operator of two `ClosedProjector`s is idempotent as a `GComplex.Hom`. -/
theorem closedProjector_sandwich_comp_self {C : DGCat k} (X Y : ClosedProjector C) :
    (X.sandwich Y).comp (X.sandwich Y) = X.sandwich Y := by
  apply GComplex.Hom.ext
  exact LinearMap.ext (X.sandwich_twice Y)

/-- On two identity projectors, `sandwich` is the identity chain map on `C.Hom a b`. -/
theorem closedProjector_sandwich_id {C : DGCat k} (a b : C.Obj) :
    (closedProjectorId C a).sandwich (closedProjectorId C b) = GComplex.Hom.id (C.Hom a b) := by
  apply GComplex.Hom.ext
  apply LinearMap.ext
  intro v
  change C.compL a b b (C.id b) (C.compL a a b v (C.id a)) = v
  rw [C.compL_id, C.id_compL]

/-- On a zero source projector, `sandwich` is the zero chain map. -/
theorem closedProjector_sandwich_zero_left {C : DGCat k} (a : C.Obj) (Y : ClosedProjector C)
    (v : (C.Hom a Y.obj).V) :
    ((closedProjectorZero C a).sandwich Y).f v = 0 := by
  change C.compL a Y.obj Y.obj Y.p (C.compL a a Y.obj v 0) = 0
  rw [map_zero, map_zero]

/-- On a zero target projector, `sandwich` is the zero chain map. -/
theorem closedProjector_sandwich_zero_right {C : DGCat k} (X : ClosedProjector C) (b : C.Obj)
    (v : (C.Hom X.obj b).V) :
    (X.sandwich (closedProjectorZero C b)).f v = 0 := by
  change C.compL X.obj b b 0 (C.compL X.obj X.obj b v X.p) = 0
  simp [DGCat.compL]

/-- Membership in `(X.hom Y).carrier` is characterized by invariance under `X.sandwich Y`. -/
theorem mem_closedProjector_hom_iff {C : DGCat k} (X Y : ClosedProjector C)
    (v : (C.Hom X.obj Y.obj).V) :
    v ∈ (X.hom Y).carrier ↔ (X.sandwich Y).f v = v := by
  constructor
  · rintro ⟨w, rfl⟩
    exact X.sandwich_twice Y w
  · intro hv
    exact ⟨v, hv⟩

/-- The projected Hom complex between two identity projectors is strictly chain-isomorphic to
`C.Hom a b`. -/
def closedProjectorHomIdChainIso (C : DGCat k) (a b : C.Obj) :
    GComplex.ChainIso
      ((closedProjectorId C a).hom (closedProjectorId C b)).complex (C.Hom a b) where
  hom :=
    { f := ((closedProjectorId C a).hom (closedProjectorId C b)).carrier.subtype
      comm := rfl
      deg_le := fun _ _ _ hx => hx }
  inv :=
    { f :=
        { toFun := fun v => ⟨v, by
            rw [mem_closedProjector_hom_iff, closedProjector_sandwich_id]
            rfl⟩
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      comm := rfl
      deg_le := fun _ _ _ hx => hx }
  left_inv x := Subtype.ext rfl
  right_inv _ := rfl

/-- The projected Hom complex from a zero projector is subsingleton. -/
theorem closedProjector_hom_zero_left_subsingleton {C : DGCat k} (a : C.Obj)
    (Y : ClosedProjector C) :
    Subsingleton (((closedProjectorZero C a).hom Y).complex.V) :=
  subsingleton_of_forall_eq 0 fun ⟨v, ⟨w, hw⟩⟩ => by
    apply Subtype.ext
    change v = 0
    rw [← hw]
    exact closedProjector_sandwich_zero_left a Y w

/-- `ClosedProjector.mapHom` preserves identity chain maps. -/
theorem closedProjector_mapHom_id {C : DGCat k} (X Y : ClosedProjector C) :
    X.mapHom Y (GComplex.Hom.id (C.Hom X.obj Y.obj)) (fun _ => rfl) =
      GComplex.Hom.id (X.hom Y).complex := by
  apply GComplex.Hom.ext
  ext ⟨v, hv⟩
  rfl

/-- `ClosedProjector.mapHom` preserves composition of sandwich-intertwining chain maps. -/
theorem closedProjector_mapHom_comp {C D E : DGCat k}
    {X Y : ClosedProjector C} {U V : ClosedProjector D} {W Z : ClosedProjector E}
    (f : GComplex.Hom (C.Hom X.obj Y.obj) (D.Hom U.obj V.obj))
    (hf : ∀ v, f.f ((X.sandwich Y).f v) = (U.sandwich V).f (f.f v))
    (g : GComplex.Hom (D.Hom U.obj V.obj) (E.Hom W.obj Z.obj))
    (hg : ∀ v, g.f ((U.sandwich V).f v) = (W.sandwich Z).f (g.f v)) :
    (U.mapHom V g hg).comp (X.mapHom Y f hf) =
      X.mapHom Y (g.comp f) (fun v => (congrArg g.f (hf v)).trans (hg (f.f v))) := by
  apply GComplex.Hom.ext
  ext ⟨v, hv⟩
  rfl

end ClosedProjectorCalculus

section NormalizedBandMateCalculus

set_option backward.isDefEq.respectTransparency false

open ExoticS4.Strict ExoticS4.Strict.NormalizedAdjunction

variable {k : Type} [CommRing k] {C D : DGCat k} {F : DGFunctor C D}
  {G₀ G₁ G₂ : DGFunctor D C}

/-- Changing band from `A` to `A` acts as the identity on every Hom chain. -/
theorem changeBand_self_apply (A : NormalizedAdjunction F G₀)
    (x : C.Obj) (y : D.Obj) (v : (C.Hom x (G₀.obj y)).V) :
    ((A.changeBand A).app x y).f v = v :=
  (A.changeBand_apply A x y v).trans (A.mate_unmate x y v)

/-- `A.changeBand A` equals `Bimodule.Hom.id`. -/
theorem changeBand_self (A : NormalizedAdjunction F G₀) :
    A.changeBand A = Bimodule.Hom.id ((Bimodule.diagonal C).restrictTarget G₀) := by
  cases h : A.changeBand A with
  | mk f h₁ h₂ =>
    have hf : f = (Bimodule.Hom.id ((Bimodule.diagonal C).restrictTarget G₀)).app := by
      funext x y
      apply GComplex.Hom.ext
      apply LinearMap.ext
      intro v
      have := changeBand_self_apply A x y v
      rw [h] at this
      exact this
    subst hf
    rfl

/-- Composition of two `changeBand` bimodule morphisms equals the direct `changeBand`. -/
theorem changeBand_comp (A : NormalizedAdjunction F G₀)
    (B : NormalizedAdjunction F G₁) (E : NormalizedAdjunction F G₂) :
    (B.changeBand E).comp (A.changeBand B) = A.changeBand E := by
  cases h1 : (B.changeBand E).comp (A.changeBand B) with
  | mk f h₁ h₂ =>
    cases h2 : A.changeBand E with
    | mk g h₃ h₄ =>
      have hfg : f = g := by
        funext x y
        apply GComplex.Hom.ext
        apply LinearMap.ext
        intro v
        have ht := A.changeBand_trans B E x y v
        change ((B.changeBand E).comp (A.changeBand B) |>.app x y).f v =
          ((A.changeBand E).app x y).f v at ht
        rw [h1, h2] at ht
        exact ht
      subst hfg
      rfl

/-- `B.changeBand A` is a two-sided inverse to `A.changeBand B`. -/
theorem changeBand_inv_comp (A : NormalizedAdjunction F G₀)
    (B : NormalizedAdjunction F G₁) :
    (B.changeBand A).comp (A.changeBand B) =
      Bimodule.Hom.id ((Bimodule.diagonal C).restrictTarget G₀) :=
  (changeBand_comp A B A).trans (changeBand_self A)

/-- `A.changeBand B` is a quasi-isomorphism at every pair `(x, y)`. -/
theorem changeBand_quasiIso (A : NormalizedAdjunction F G₀)
    (B : NormalizedAdjunction F G₁) (x : C.Obj) (y : D.Obj) :
    ((A.changeBand B).app x y).QuasiIso :=
  ((A.changeBand B).app x y).quasiIso_of_bijective
    ⟨(A.changeBandIso B x y).left_inv.injective, (A.changeBandIso B x y).right_inv.surjective⟩

/-- `oppositeSign` is an involution on `NormalizedAdjunction F G₀`. -/
theorem oppositeSign_involutive (A : NormalizedAdjunction F G₀) :
    A.oppositeSign.oppositeSign = A := by
  cases A
  simp [oppositeSign]

/-- Crossing from `A.oppositeSign` back to `A` also negates every coefficient. -/
theorem changeBand_oppositeSign_left (A : NormalizedAdjunction F G₀)
    (x : C.Obj) (y : D.Obj) (v : (C.Hom x (G₀.obj y)).V) :
    ((A.oppositeSign.changeBand A).app x y).f v = -v := by
  have h := A.oppositeSign.changeBand_oppositeSign x y v
  rwa [oppositeSign_involutive] at h

/-- Crossing from `A` to `B.oppositeSign` negates the `A.changeBand B` comparison. -/
theorem changeBand_oppositeSign_right (A : NormalizedAdjunction F G₀)
    (B : NormalizedAdjunction F G₁) (x : C.Obj) (y : D.Obj) (v : (C.Hom x (G₀.obj y)).V) :
    ((A.changeBand B.oppositeSign).app x y).f v = -(((A.changeBand B).app x y).f v) := by
  rw [← A.changeBand_trans B B.oppositeSign x y v, B.changeBand_oppositeSign]

/-- Simultaneously negating both presentations leaves `changeBand` completely unchanged. -/
theorem changeBand_oppositeSign_both (A : NormalizedAdjunction F G₀)
    (B : NormalizedAdjunction F G₁) (x : C.Obj) (y : D.Obj) (v : (C.Hom x (G₀.obj y)).V) :
    ((A.oppositeSign.changeBand B.oppositeSign).app x y).f v =
      ((A.changeBand B).app x y).f v := by
  rw [← A.oppositeSign.changeBand_trans A B.oppositeSign x y v,
    changeBand_oppositeSign_left, map_neg, changeBand_oppositeSign_right, neg_neg]

/-- On formal summands, `A.changeBandSummands A X Y` acts as the identity. -/
theorem changeBandSummands_self (A : NormalizedAdjunction F G₀)
    (X : ClosedProjector C) (Y : ClosedProjector D)
    (v : (X.hom (Y.map G₀)).complex.V) :
    (A.changeBandSummands A X Y).hom.f v = v :=
  Subtype.ext (changeBand_self_apply A X.obj Y.obj v.val)

/-- On formal summands, crossing into `A.oppositeSign` negates every projected Hom chain. -/
theorem changeBandSummands_oppositeSign (A : NormalizedAdjunction F G₀)
    (X : ClosedProjector C) (Y : ClosedProjector D)
    (v : (X.hom (Y.map G₀)).complex.V) :
    (A.changeBandSummands A.oppositeSign X Y).hom.f v = -v :=
  Subtype.ext (A.changeBand_oppositeSign X.obj Y.obj v.val)

/-- Both `mateSummands` and `changeBandSummands` are quasi-isomorphisms. -/
theorem mateSummands_quasiIso (A : NormalizedAdjunction F G₀)
    (X : ClosedProjector C) (Y : ClosedProjector D) :
    (A.mateSummands X Y).hom.QuasiIso :=
  (A.mateSummands X Y).hom.quasiIso_of_bijective
    ⟨(A.mateSummands X Y).left_inv.injective, (A.mateSummands X Y).right_inv.surjective⟩

/-- `changeBandSummands` induces a quasi-isomorphism on projected Hom complexes. -/
theorem changeBandSummands_quasiIso (A : NormalizedAdjunction F G₀)
    (B : NormalizedAdjunction F G₁) (X : ClosedProjector C) (Y : ClosedProjector D) :
    (A.changeBandSummands B X Y).hom.QuasiIso :=
  (A.changeBandSummands B X Y).hom.quasiIso_of_bijective
    ⟨(A.changeBandSummands B X Y).left_inv.injective,
      (A.changeBandSummands B X Y).right_inv.surjective⟩

/-- `onSummands` preserves composition of bimodule homomorphisms. -/
theorem onSummands_comp
    (P : Bimodule.Hom ((Bimodule.diagonal C).restrictTarget G₀)
      ((Bimodule.diagonal C).restrictTarget G₁))
    (Q : Bimodule.Hom ((Bimodule.diagonal C).restrictTarget G₁)
      ((Bimodule.diagonal C).restrictTarget G₂))
    (X : ClosedProjector C) (Y : ClosedProjector D) :
    (onSummands Q X Y).comp (onSummands P X Y) = onSummands (Q.comp P) X Y := by
  apply GComplex.Hom.ext
  ext ⟨v, hv⟩
  rfl

/-- **Cross-Leaf Bridge (`BandMateComparison` + `CutFiber`)**:
Over a field `k`, `changeBandIso`, `mateSummands`, and `changeBandSummands` induce isomorphisms
on every perverse cohomology group `Hδ n` via `perverseIso`. -/
def changeBandPerverseIso {k : Type} [Field k] {C D : DGCat k} {F : DGFunctor C D}
    {G₀ G₁ : DGFunctor D C} (A : NormalizedAdjunction F G₀) (B : NormalizedAdjunction F G₁)
    (x : C.Obj) (y : D.Obj) (n : ℤ) :
    ModuleCat.of k ↥((C.Hom x (G₀.obj y)).Hδ n) ≅
      ModuleCat.of k ↥((C.Hom x (G₁.obj y)).Hδ n) :=
  chainIsoPerverseIso (A.changeBandIso B x y) n

/-- Perverse cohomology isomorphism induced by `changeBandSummands` over a field `k`. -/
def changeBandSummandsPerverseIso {k : Type} [Field k] {C D : DGCat k} {F : DGFunctor C D}
    {G₀ G₁ : DGFunctor D C} (A : NormalizedAdjunction F G₀) (B : NormalizedAdjunction F G₁)
    (X : ClosedProjector C) (Y : ClosedProjector D) (n : ℤ) :
    ModuleCat.of k ↥(((X.hom (Y.map G₀)).complex).Hδ n) ≅
      ModuleCat.of k ↥(((X.hom (Y.map G₁)).complex).Hδ n) :=
  chainIsoPerverseIso (A.changeBandSummands B X Y) n

/-- Perverse cohomology isomorphism induced by `mateSummands` over a field `k`. -/
def mateSummandsPerverseIso {k : Type} [Field k] {C D : DGCat k} {F : DGFunctor C D}
    {G₀ : DGFunctor D C} (A : NormalizedAdjunction F G₀)
    (X : ClosedProjector C) (Y : ClosedProjector D) (n : ℤ) :
    ModuleCat.of k ↥((((X.map F).hom Y).complex).Hδ n) ≅
      ModuleCat.of k ↥(((X.hom (Y.map G₀)).complex).Hδ n) :=
  chainIsoPerverseIso (A.mateSummands X Y) n

/-- Crossing twice from `A` to `A.oppositeSign` and back restores the marked birth on the
single-term foam complex. -/
theorem mixed_birth_double_cross_eq {R k B : Type} [CommRing R] [CommRing k] [Algebra k R]
    [Invertible (2 : R)] {P : Gl2.Pigments R} (X : Gl2.Tangle.FoamCat P k B) :
    let K := Gl2.Tangle.Cx.single X 0
    let L := (Gl2.Tangle.Cx.map RadialClosure.place).obj K
    let A := RadialClosure.routedAdjunction K L
    let x : Gl2.Tangle.Cx.AdjunctionOn.LeftInput Unit Unit := .input ()
    let y : Gl2.Tangle.Cx.AdjunctionOn.RightInput Unit Unit := .place x
    ((A.oppositeSign.changeBand A).app x y).f
      (((A.changeBand A.oppositeSign).app x y).f (A.unit x)) = A.unit x := by
  dsimp only
  let K := Gl2.Tangle.Cx.single X 0
  let L := (Gl2.Tangle.Cx.map RadialClosure.place).obj K
  let A := RadialClosure.routedAdjunction K L
  let x : Gl2.Tangle.Cx.AdjunctionOn.LeftInput Unit Unit := .input ()
  let y : Gl2.Tangle.Cx.AdjunctionOn.RightInput Unit Unit := .place x
  exact (changeBand_oppositeSign_left A x y _).trans
    ((congrArg Neg.neg (Strict.NormalizedAdjunction.changeBand_oppositeSign A x y (A.unit x))).trans
      (neg_neg _))

end NormalizedBandMateCalculus

section IdentityBandCutCalculus

open ExoticS4.Strict ExoticS4.Strict.DGBicat

variable {k : Type} [CommRing k] (A : DGBicat k)

/-- Strict `GComplex.ChainIso` identifying the identity-band cut coefficient with the diagonal
bimodule at every pair of bands `(a, b)`. -/
def identityCoefficientChainIso (p q : A.Conf) (a b : (A.Cat p q).Obj) :
    GComplex.ChainIso ((A.identityCoefficient p q).obj a b)
      ((Bimodule.diagonal (A.Cat p q)).obj a b) where
  hom := (A.identityCoefficientToDiagonal p q).app a b
  inv := (A.diagonalToIdentityCoefficient p q).app a b
  left_inv x := by
    have h := congrArg (fun φ => (φ.app a b).f x) (A.diagonalToIdentityCoefficient_comp p q)
    exact h
  right_inv x := by
    have h := congrArg (fun φ => (φ.app a b).f x) (A.identityCoefficientToDiagonal_comp p q)
    exact h

/-- Strict `GComplex.ChainIso` between the self-gluing collar Hom complex of two identity bands
and the normalized disk Hochschild complex `Trace.complex (Bimodule.diagonal (A.Cat p q))`. -/
def identityTraceChainIso (p q : A.Conf) :
    GComplex.ChainIso
      (traceHom A.tautologicalBimodule (A.identityClosure p) (A.identityClosure q))
      (Trace.complex (Bimodule.diagonal (A.Cat p q))) where
  hom := A.identityTraceMap p q
  inv := A.identityTraceInv p q
  left_inv x := by
    have h := congrArg (fun f : GComplex.Hom _ _ => f.f x) (A.identityTraceInv_comp p q)
    exact h
  right_inv x := by
    have h := congrArg (fun f : GComplex.Hom _ _ => f.f x) (A.identityTraceMap_comp p q)
    exact h

/-- The inverse cut comparison `A.identityTraceInv p q` is also a quasi-isomorphism. -/
theorem identityTraceInv_quasiIso (p q : A.Conf) : (A.identityTraceInv p q).QuasiIso :=
  (A.identityTraceInv p q).quasiIso_of_bijective
    ⟨(identityTraceChainIso A p q).right_inv.injective,
      (identityTraceChainIso A p q).left_inv.surjective⟩

/-- `A.identityTraceMap p q` induces a bijection on total bigraded cohomology. -/
theorem identityTraceMap_mapH_bijective (p q : A.Conf) :
    Function.Bijective (A.identityTraceMap p q).mapH :=
  A.identityTraceMap_quasiIso p q

/-- On cohomology, `identityTraceInv` is a left inverse to `identityTraceMap`. -/
theorem identityTraceInv_mapH_comp (p q : A.Conf)
    (x : (traceHom A.tautologicalBimodule (A.identityClosure p) (A.identityClosure q)).H) :
    (A.identityTraceInv p q).mapH ((A.identityTraceMap p q).mapH x) = x :=
  ((GComplex.Hom.mapH_comp _ _ x).symm.trans
    (congrArg (fun f => GComplex.Hom.mapH f x) (A.identityTraceInv_comp p q))).trans
    (GComplex.Hom.mapH_id _ x)

/-- On cohomology, `identityTraceInv` is a right inverse to `identityTraceMap`. -/
theorem identityTraceMap_mapH_comp (p q : A.Conf)
    (x : (Trace.complex (Bimodule.diagonal (A.Cat p q))).H) :
    (A.identityTraceMap p q).mapH ((A.identityTraceInv p q).mapH x) = x :=
  ((GComplex.Hom.mapH_comp _ _ x).symm.trans
    (congrArg (fun f => GComplex.Hom.mapH f x) (A.identityTraceMap_comp p q))).trans
    (GComplex.Hom.mapH_id _ x)

open Classical in
/-- Inverse length-zero formula: `identityTraceInv` reinserts the two unit collars at bar
length zero. -/
theorem identityTraceInv_insert (p q : A.Conf) (a : (A.Cat p q).Obj)
    (x : ((Bimodule.diagonal (A.Cat p q)).obj a a).V) :
    (A.identityTraceInv p q).f (Trace.insertZero (Bimodule.diagonal (A.Cat p q)) a x) =
      Trace.insertZero (A.identityCoefficient p q) a
        (((A.diagonalToIdentityCoefficient p q).app a a).f x) := by
  apply (identityTraceChainIso A p q).left_inv.injective
  have hL : (identityTraceChainIso A p q).hom.f
      ((identityTraceChainIso A p q).inv.f
        (Trace.insertZero (Bimodule.diagonal (A.Cat p q)) a x)) =
      Trace.insertZero (Bimodule.diagonal (A.Cat p q)) a x :=
    (identityTraceChainIso A p q).right_inv _
  refine hL.trans ?_
  symm
  refine (A.identityTraceMap_insert p q a _).trans ?_
  exact congrArg (Trace.insertZero (Bimodule.diagonal (A.Cat p q)) a)
    ((identityCoefficientChainIso A p q a a).right_inv x)

open Classical in
/-- Inserting the disk identity at length zero and applying `identityTraceInv` recovers the
collared identity insertion. -/
theorem identityTraceInv_insert_id (p q : A.Conf) (a : (A.Cat p q).Obj) :
    (A.identityTraceInv p q).f
        (Trace.insertZero (Bimodule.diagonal (A.Cat p q)) a ((A.Cat p q).id a)) =
      Trace.insertZero (A.identityCoefficient p q) a
        (((A.diagonalToIdentityCoefficient p q).app a a).f ((A.Cat p q).id a)) :=
  identityTraceInv_insert A p q a ((A.Cat p q).id a)

/-- **Cross-Leaf Bridge (`IdentityBandCut` + `EvenShift`)**:
Applying any even internal shift `j` to `A.identityTraceMap p q` remains a strict `ChainIso`
and quasi-isomorphism. -/
def identityTraceEvenShiftChainIso (p q : A.Conf) (j : ℤ) :
    GComplex.ChainIso
      ((traceHom A.tautologicalBimodule (A.identityClosure p) (A.identityClosure q)).evenShift j)
      ((Trace.complex (Bimodule.diagonal (A.Cat p q))).evenShift j) :=
  chainIsoEvenShift (identityTraceChainIso A p q) j

/-- **Cross-Leaf Bridge (`IdentityBandCut` + `CutFiber`)**:
Over a field `k`, the strict identity-band collar comparison induces an isomorphism in every
perverse cohomology degree `n : ℤ` via `perverseIso`. -/
def identityTracePerverseIso {k : Type} [Field k] (A : DGBicat k) (p q : A.Conf) (n : ℤ) :
    ModuleCat.of k
        ↥((traceHom A.tautologicalBimodule (A.identityClosure p) (A.identityClosure q)).Hδ n) ≅
      ModuleCat.of k ↥((Trace.complex (Bimodule.diagonal (A.Cat p q))).Hδ n) :=
  perverseIso (A.identityTraceMap p q) (A.identityTraceMap_quasiIso p q) n

/-- **Cross-Leaf Bridge (`BandMateComparison` + `IdentityBandCut`)**:
For any endofunctors `F, G₀, G₁ : DGFunctor C C` with normalized adjunctions `adj₀ : F ⊣ G₀`
and `adj₁ : F ⊣ G₁`, `Trace.mapHom (adj₀.changeBand adj₁)` is a strict `GComplex.ChainIso`
between the twisted cyclic trace complexes of the two band presentations. -/
def changeBandTraceChainIso {C : DGCat k} {F G₀ G₁ : DGFunctor C C}
    (adj₀ : NormalizedAdjunction F G₀) (adj₁ : NormalizedAdjunction F G₁) :
    GComplex.ChainIso
      (Trace.complex ((Bimodule.diagonal C).restrictTarget G₀))
      (Trace.complex ((Bimodule.diagonal C).restrictTarget G₁)) where
  hom := Trace.mapHom (adj₀.changeBand adj₁)
  inv := Trace.mapHom (adj₁.changeBand adj₀)
  left_inv x := by
    have hcomp : (Trace.mapHom (adj₁.changeBand adj₀)).comp
        (Trace.mapHom (adj₀.changeBand adj₁)) = GComplex.Hom.id _ := by
      rw [← Trace.mapHom_comp, changeBand_inv_comp, Trace.mapHom_id]
    exact congrArg (fun f : GComplex.Hom _ _ => f.f x) hcomp
  right_inv x := by
    have hcomp : (Trace.mapHom (adj₀.changeBand adj₁)).comp
        (Trace.mapHom (adj₁.changeBand adj₀)) = GComplex.Hom.id _ := by
      rw [← Trace.mapHom_comp, changeBand_inv_comp, Trace.mapHom_id]
    exact congrArg (fun f : GComplex.Hom _ _ => f.f x) hcomp

/-- Strict bimodule equivalence identifying `Bimodule.diagonal C` with
`(Bimodule.diagonal C).restrictTarget (DGFunctor.id C)`. -/
def diagonalToRestrictId (C : DGCat k) :
    Bimodule.Hom (Bimodule.diagonal C) ((Bimodule.diagonal C).restrictTarget (DGFunctor.id C)) where
  app a b := GComplex.Hom.id (C.Hom a b)
  natural_right _ _ _ _ _ := rfl
  natural_left _ _ _ _ _ := rfl

/-- Inverse bimodule equivalence from `(Bimodule.diagonal C).restrictTarget (DGFunctor.id C)` to
`Bimodule.diagonal C`. -/
def restrictIdToDiagonal (C : DGCat k) :
    Bimodule.Hom ((Bimodule.diagonal C).restrictTarget (DGFunctor.id C)) (Bimodule.diagonal C) where
  app a b := GComplex.Hom.id (C.Hom a b)
  natural_right _ _ _ _ _ := rfl
  natural_left _ _ _ _ _ := rfl

/-- Strict `GComplex.ChainIso` between the cyclic trace of `Bimodule.diagonal C` and the
cyclic trace of `(Bimodule.diagonal C).restrictTarget (DGFunctor.id C)`. -/
def diagonalRestrictIdTraceChainIso (C : DGCat k) :
    GComplex.ChainIso
      (Trace.complex (Bimodule.diagonal C))
      (Trace.complex ((Bimodule.diagonal C).restrictTarget (DGFunctor.id C))) where
  hom := Trace.mapHom (diagonalToRestrictId C)
  inv := Trace.mapHom (restrictIdToDiagonal C)
  left_inv x := by
    have h : (Trace.mapHom (restrictIdToDiagonal C)).comp (Trace.mapHom (diagonalToRestrictId C)) =
        GComplex.Hom.id _ := by
      rw [← Trace.mapHom_comp]
      exact Trace.mapHom_id (P := Bimodule.diagonal C)
    exact congrArg (fun f : GComplex.Hom _ _ => f.f x) h
  right_inv x := by
    have h : (Trace.mapHom (diagonalToRestrictId C)).comp (Trace.mapHom (restrictIdToDiagonal C)) =
        GComplex.Hom.id _ := by
      rw [← Trace.mapHom_comp]
      exact Trace.mapHom_id (P := (Bimodule.diagonal C).restrictTarget (DGFunctor.id C))
    exact congrArg (fun f : GComplex.Hom _ _ => f.f x) h

/-- When `G₀ = DGFunctor.id (A.Cat p q)`, the identity-band self-gluing complex compares directly
via strict `GComplex.ChainIso` with the cyclic trace complex of any second normalized bend
`adj₁ : NormalizedAdjunction F G₁` on `A.Cat p q`. -/
def identityTraceToBentBandChainIso (p q : A.Conf)
    {F G₁ : DGFunctor (A.Cat p q) (A.Cat p q)}
    (adj₀ : NormalizedAdjunction F (DGFunctor.id (A.Cat p q)))
    (adj₁ : NormalizedAdjunction F G₁) :
    GComplex.ChainIso
      (traceHom A.tautologicalBimodule (A.identityClosure p) (A.identityClosure q))
      (Trace.complex ((Bimodule.diagonal (A.Cat p q)).restrictTarget G₁)) where
  hom := (changeBandTraceChainIso adj₀ adj₁).hom.comp
    ((diagonalRestrictIdTraceChainIso (A.Cat p q)).hom.comp (A.identityTraceMap p q))
  inv := (A.identityTraceInv p q).comp
    ((diagonalRestrictIdTraceChainIso (A.Cat p q)).inv.comp
      (changeBandTraceChainIso adj₀ adj₁).inv)
  left_inv x := by
    change (identityTraceChainIso A p q).inv.f
      ((diagonalRestrictIdTraceChainIso (A.Cat p q)).inv.f
        ((changeBandTraceChainIso adj₀ adj₁).inv.f
          ((changeBandTraceChainIso adj₀ adj₁).hom.f
            ((diagonalRestrictIdTraceChainIso (A.Cat p q)).hom.f
              ((identityTraceChainIso A p q).hom.f x))))) = x
    rw [(changeBandTraceChainIso adj₀ adj₁).left_inv,
      (diagonalRestrictIdTraceChainIso (A.Cat p q)).left_inv,
      (identityTraceChainIso A p q).left_inv]
  right_inv x := by
    change (changeBandTraceChainIso adj₀ adj₁).hom.f
      ((diagonalRestrictIdTraceChainIso (A.Cat p q)).hom.f
        ((identityTraceChainIso A p q).hom.f
          ((identityTraceChainIso A p q).inv.f
            ((diagonalRestrictIdTraceChainIso (A.Cat p q)).inv.f
              ((changeBandTraceChainIso adj₀ adj₁).inv.f x))))) = x
    rw [(identityTraceChainIso A p q).right_inv,
      (diagonalRestrictIdTraceChainIso (A.Cat p q)).right_inv,
      (changeBandTraceChainIso adj₀ adj₁).right_inv]

/-- Bundled Section 4 package certifying normalized band-mate comparisons and identity-band
self-gluing cuts across `BandMateComparison` and `IdentityBandCut` (with `CutFiber` and
`EvenShift` perverse/shift bridges). -/
structure BandMateIdentityCutPackage {k : Type} [Field k]
    {C D : DGCat k} {F : DGFunctor C D} {G₀ G₁ : DGFunctor D C}
    (adjA : NormalizedAdjunction F G₀) (adjB : NormalizedAdjunction F G₁)
    (bicat : DGBicat k) (pConf qConf : bicat.Conf) where
  /-- Strict `ChainIso` changing presentation between `adjA` and `adjB` on every Hom complex. -/
  bandIso : ∀ x y, GComplex.ChainIso (C.Hom x (G₀.obj y)) (C.Hom x (G₁.obj y))
  /-- Perverse cohomology isomorphism for the band change in every degree `n`. -/
  bandPerverseIso : ∀ x y (n : ℤ),
    ModuleCat.of k ↥((C.Hom x (G₀.obj y)).Hδ n) ≅ ModuleCat.of k ↥((C.Hom x (G₁.obj y)).Hδ n)
  /-- Strict `ChainIso` on formal summand Hom complexes for any `ClosedProjector`s. -/
  summandIso : ∀ (X : ClosedProjector C) (Y : ClosedProjector D),
    GComplex.ChainIso (X.hom (Y.map G₀)).complex (X.hom (Y.map G₁)).complex
  /-- Opposite-sign test negates every coefficient on `adjA`. -/
  oppositeSign_neg : ∀ x y v, ((adjA.changeBand adjA.oppositeSign).app x y).f v = -v
  /-- Strict `ChainIso` identifying the identity-band collar Hom with disk Hochschild chains. -/
  identityTraceIso : GComplex.ChainIso
    (traceHom bicat.tautologicalBimodule
      (bicat.identityClosure pConf) (bicat.identityClosure qConf))
    (Trace.complex (Bimodule.diagonal (bicat.Cat pConf qConf)))
  /-- Perverse cohomology isomorphism for the identity-band cut in every degree `n`. -/
  identityTracePerverse : ∀ n : ℤ,
    ModuleCat.of k ↥((traceHom bicat.tautologicalBimodule
        (bicat.identityClosure pConf) (bicat.identityClosure qConf)).Hδ n) ≅
      ModuleCat.of k ↥((Trace.complex (Bimodule.diagonal (bicat.Cat pConf qConf))).Hδ n)
  /-- Bar-length-zero identity preservation under `identityTraceMap`. -/
  identityInsertId : ∀ a : (bicat.Cat pConf qConf).Obj,
    (bicat.identityTraceMap pConf qConf).f
        (Trace.insertZero (bicat.identityCoefficient pConf qConf) a
          (((bicat.diagonalToIdentityCoefficient pConf qConf).app a a).f
            ((bicat.Cat pConf qConf).id a))) =
      Trace.insertZero (Bimodule.diagonal (bicat.Cat pConf qConf)) a
        ((bicat.Cat pConf qConf).id a)

/-- Construct the bundled Section 4 `BandMateIdentityCutPackage`. -/
def bandMateIdentityCutPackage {k : Type} [Field k]
    {C D : DGCat k} {F : DGFunctor C D} {G₀ G₁ : DGFunctor D C}
    (adjA : NormalizedAdjunction F G₀) (adjB : NormalizedAdjunction F G₁)
    (bicat : DGBicat k) (pConf qConf : bicat.Conf) :
    BandMateIdentityCutPackage adjA adjB bicat pConf qConf where
  bandIso := fun x y => adjA.changeBandIso adjB x y
  bandPerverseIso := fun x y n => changeBandPerverseIso adjA adjB x y n
  summandIso := fun X Y => adjA.changeBandSummands adjB X Y
  oppositeSign_neg := fun x y v => adjA.changeBand_oppositeSign x y v
  identityTraceIso := identityTraceChainIso bicat pConf qConf
  identityTracePerverse := fun n => identityTracePerverseIso bicat pConf qConf n
  identityInsertId := fun a => bicat.identityTraceMap_insert_id pConf qConf a

end IdentityBandCutCalculus

end BandMateAndIdentityBandCut

/-! ## Section 5: Master Unifying Assembly Package & Flagship Cross-Leaf Theorems -/

section MasterAssembly

open ExoticS4.Strict ExoticS4.Strict.DGBicat ExoticS4.Strict.NormalizedAdjunction

/-- Master Unifying Package combining all four section packages across all 15 `Annular` leaf
modules:
1. `VacuumLiftChainPackage D R` (`VacuumExt`, `VacuumSections`, `VacuumLifts`,
   `VacuumCharacters`, `RotationCycles`),
2. `RationalDefectBoundPackage D` (`RationalTensor`, `Defect`, `DefectBound`),
3. `ShiftedLabelCutFiberPackage I pure p L_cut` (`EvenShift`, `LabelGeneration`,
   `RepresentedLabels`, `CutFiber`, `ShiftedCut`),
4. `BandMateIdentityCutPackage adjA adjB bicat pConf qConf` (`BandMateComparison`,
   `IdentityBandCut`). -/
structure VacuumDefectShiftedLabelMasterPackage
    {k : Type} [Field k]
    {C_def : DGCat k} {one : C_def.Obj}
    (D : DefectRealization C_def one) (R : RadialBoundary D)
    {C_lbl : DGCat k} {H : Type*} [Category* H] [Abelian H]
    (I : H ⥤ C_lbl.DerivedRightModules) (pure : ℕ × ℤ → C_lbl.Obj)
    (p : HeartLabelPresentation I pure) (L_cut : C_lbl.LeftModule)
    {C_band D_band : DGCat k} {F_band : DGFunctor C_band D_band}
    {G₀ G₁ : DGFunctor D_band C_band}
    (adjA : NormalizedAdjunction F_band G₀) (adjB : NormalizedAdjunction F_band G₁)
    (bicat : DGBicat k) (pConf qConf : bicat.Conf) where
  /-- Section 1: Derived annular vacuum-lift chain package. -/
  vacuumChain : VacuumLiftChainPackage D R
  /-- Section 2: Rational tensor & perverse realization defect bound package. -/
  defectBound : RationalDefectBoundPackage D
  /-- Section 3: Even-shifted label generation & cut-fiber evaluation package. -/
  shiftedLabels : ShiftedLabelCutFiberPackage I pure p L_cut
  /-- Section 4: Normalized band-mate & identity-band self-gluing cut package. -/
  bandCut : BandMateIdentityCutPackage adjA adjB bicat pConf qConf

/-- Master Constructor assembling `VacuumDefectShiftedLabelMasterPackage` directly from
finite-test defect comparison, rotation cycles & character-lift vanishing, a geometric heart
label presentation, normalized band adjunctions, and a strict dg bicategory. -/
def vacuumDefectShiftedLabelMasterPackage
    {k : Type} [Field k] [CharZero k]
    {C_def : DGCat k} {one : C_def.Obj}
    (D : DefectRealization C_def one) (R : RadialBoundary D)
    (surj : ∀ (n : ℤ) (_ : n < 2) (V : D.coordinates.Rep) (hV : Module.Finite k V),
      Function.Surjective (D.unitComparison (D.coordinates.finiteSingle V hV n)))
    (inj : ∀ (n : ℤ) (_ : n ≤ 2) (V : D.coordinates.Rep) (hV : Module.Finite k V),
      Function.Injective (D.unitComparison (D.coordinates.finiteSingle V hV n)))
    (cycles : ∀ n : ℤ, 2 ≤ n → D.HasRotationCycles n)
    (vanish : ∀ n : ℤ, 2 ≤ n → ∀ q : ℤ,
      Subsingleton (D.L.obj (D.coordinates.vacuumLift n q) ⟶ C_def.derivedRepresentable one))
    {C_lbl : DGCat k} {H : Type*} [Category* H] [Abelian H]
    (I : H ⥤ C_lbl.DerivedRightModules) (pure : ℕ × ℤ → C_lbl.Obj)
    (p : HeartLabelPresentation I pure) (L_cut : C_lbl.LeftModule)
    {C_band D_band : DGCat k} {F_band : DGFunctor C_band D_band}
    {G₀ G₁ : DGFunctor D_band C_band}
    (adjA : NormalizedAdjunction F_band G₀) (adjB : NormalizedAdjunction F_band G₁)
    (bicat : DGBicat k) (pConf qConf : bicat.Conf) :
    VacuumDefectShiftedLabelMasterPackage D R I pure p L_cut adjA adjB bicat pConf qConf where
  vacuumChain := vacuumLiftChainPackage D R cycles vanish
  defectBound := rationalDefectBoundPackage D surj inj
  shiftedLabels := shiftedLabelCutFiberPackage I pure p L_cut
  bandCut := bandMateIdentityCutPackage adjA adjB bicat pConf qConf

/-- **Flagship Master Coherence Theorem** uniting all 15 `Annular` leaf modules:
simultaneously certifies
1. The complete derived annular vacuum-lift chain (`D.vacuumUnit ≠ 0`, `D.defectUnit ≠ 0`,
   vanishing of `D.vacuumSections n` for all `n ≠ 0`, vanishing of cofiber vacuum sections in
   every degree, and `D.InvariantsVanish`),
2. The rational tensor & perverse defect bound package (`D.CofiberBound`, `D.defect.IsGE 0`,
   `IsZero (H¹ D.defect)`, `H⁰(unit) ≅ H⁰(defect)`, and character-line multiplication
   `characterLine p ⊗ characterLine q ≅ characterLine (p + q)`),
3. Simplicity, classification, and finite `LabelFiltration` on the heart `H`, shift-invariance of
   `derivedCutFiber L_cut n`, and exact cut-fiber evaluation on every chosen `ShiftedPureLabel`,
4. Strict `ChainIso` & perverse-cohomology band-mate comparisons, opposite-sign negation on
   all Hom chains, and identity-band self-gluing comparison with disk Hochschild cohomology at
   every perverse degree and bar length zero. -/
theorem vacuumDefectShiftedLabel_master_coherence
    {k : Type} [Field k] [CharZero k]
    {C_def : DGCat k} {one : C_def.Obj}
    (D : DefectRealization C_def one) (R : RadialBoundary D)
    (surj : ∀ (n : ℤ) (_ : n < 2) (V : D.coordinates.Rep) (hV : Module.Finite k V),
      Function.Surjective (D.unitComparison (D.coordinates.finiteSingle V hV n)))
    (inj : ∀ (n : ℤ) (_ : n ≤ 2) (V : D.coordinates.Rep) (hV : Module.Finite k V),
      Function.Injective (D.unitComparison (D.coordinates.finiteSingle V hV n)))
    (cycles : ∀ n : ℤ, 2 ≤ n → D.HasRotationCycles n)
    (vanish : ∀ n : ℤ, 2 ≤ n → ∀ q : ℤ,
      Subsingleton (D.L.obj (D.coordinates.vacuumLift n q) ⟶ C_def.derivedRepresentable one))
    {C_lbl : DGCat k} {H : Type*} [Category* H] [Abelian H]
    (I : H ⥤ C_lbl.DerivedRightModules) (pure : ℕ × ℤ → C_lbl.Obj)
    (p : HeartLabelPresentation I pure) (L_cut : C_lbl.LeftModule)
    {C_band D_band : DGCat k} {F_band : DGFunctor C_band D_band}
    {G₀ G₁ : DGFunctor D_band C_band}
    (adjA : NormalizedAdjunction F_band G₀) (adjB : NormalizedAdjunction F_band G₁)
    (bicat : DGBicat k) (pConf qConf : bicat.Conf) :
    (D.vacuumUnit ≠ 0 ∧ D.defectUnit ≠ 0 ∧
        (∀ n : ℤ, n ≠ 0 → Subsingleton (D.vacuumSections n)) ∧
        D.InvariantsVanish) ∧
      (D.CofiberBound ∧ D.defect.IsGE 0 ∧
        IsZero ((DerivedCategory.homologyFunctor D.coordinates.Rep 1).obj D.defect) ∧
        ∀ w₁ w₂ : ℤ, Nonempty (tensorComodule (D.coordinates.characterLine w₁)
          (D.coordinates.characterLine w₂) ≅ D.coordinates.characterLine (w₁ + w₂))) ∧
      ((∀ s : ShiftedPureLabel, Simple (chosenHeartLabel I pure p.membership s)) ∧
        (∀ X : H, LabelFiltration (chosenHeartLabel I pure p.membership) X) ∧
        (∀ (n : ℤ) (s : ShiftedPureLabel),
          Nonempty ((derivedCutFiber L_cut n).obj
              (I.obj (chosenHeartLabel I pure p.membership s)) ≅
            ModuleCat.of k
              ↥((L_cut.obj (pure (s.highestWeight, s.determinantTwist))).Hδ n)))) ∧
      ((∀ x y (n : ℤ),
          Nonempty (ModuleCat.of k ↥((C_band.Hom x (G₀.obj y)).Hδ n) ≅
            ModuleCat.of k ↥((C_band.Hom x (G₁.obj y)).Hδ n))) ∧
        (∀ x y v, ((adjA.changeBand adjA.oppositeSign).app x y).f v = -v) ∧
        (bicat.identityTraceMap pConf qConf).QuasiIso) := by
  let M := vacuumDefectShiftedLabelMasterPackage D R surj inj cycles vanish I pure p L_cut
    adjA adjB bicat pConf qConf
  exact ⟨⟨M.vacuumChain.vacuumUnit_ne_zero, M.vacuumChain.defectUnit_ne_zero,
      M.vacuumChain.vacuum_ne_zero_vanish, M.vacuumChain.invariants_vanish⟩,
    ⟨M.defectBound.cofiberBound, M.defectBound.defect_isGE_zero, M.defectBound.defect_h1_isZero,
      fun w₁ w₂ => ⟨M.defectBound.characterLineTensor w₁ w₂⟩⟩,
    ⟨M.shiftedLabels.label_simple, M.shiftedLabels.all_filtered,
      fun n s => ⟨M.shiftedLabels.labelCutFiber n s⟩⟩,
    ⟨fun x y n => ⟨M.bandCut.bandPerverseIso x y n⟩,
      M.bandCut.oppositeSign_neg,
      bicat.identityTraceMap_quasiIso pConf qConf⟩⟩

/-- **Flagship Vacuum-Defect Full Vanishing Pipeline** uniting `VacuumExt`, `VacuumSections`,
`VacuumLifts`, `VacuumCharacters`, `RotationCycles`, `RationalTensor`, `Defect`, and
`DefectBound`:
starting from `RadialBoundaryGeometry D`, finite-test surjectivity/injectivity on
`D.unitComparison`, and rotation cycles with character-lift vanishing in degrees `≥ 2`,
establishes the complete cohomology and invariant vanishing profile of `D.defect`. -/
theorem vacuum_defect_full_vanishing_pipeline
    {k : Type} [Field k] [CharZero k]
    {C : DGCat k} {one : C.Obj}
    (D : DefectRealization C one) (R : RadialBoundaryGeometry D)
    (surj : ∀ (n : ℤ) (_ : n < 2) (V : D.coordinates.Rep) (hV : Module.Finite k V),
      Function.Surjective (D.unitComparison (D.coordinates.finiteSingle V hV n)))
    (inj : ∀ (n : ℤ) (_ : n ≤ 2) (V : D.coordinates.Rep) (hV : Module.Finite k V),
      Function.Injective (D.unitComparison (D.coordinates.finiteSingle V hV n)))
    (cycles : ∀ n : ℤ, 2 ≤ n → D.HasRotationCycles n)
    (vanish : ∀ n : ℤ, 2 ≤ n → ∀ q : ℤ,
      Subsingleton (D.L.obj (D.coordinates.vacuumLift n q) ⟶ C.derivedRepresentable one)) :
    let RB := R.ofFiniteTests surj inj
    D.CofiberBound ∧
      D.defect.IsGE 0 ∧
      IsZero ((DerivedCategory.homologyFunctor D.coordinates.Rep 1).obj D.defect) ∧
      IsIso ((DerivedCategory.homologyFunctor D.coordinates.Rep 0).map D.defectUnit) ∧
      Nontrivial (D.vacuumSections 0) ∧
      (∀ n : ℤ, n ≠ 0 → Subsingleton (D.vacuumSections n)) ∧
      (∀ n : ℤ, Subsingleton ((singleFunctor (ComoduleCat k (ArcGroup.PGL2Arc k)) n).obj
        (vacuumScalar k (ArcGroup.PGL2Arc k)) ⟶ D.coordinates.arcRestriction.obj RB.Dplus)) ∧
      D.InvariantsVanish := by
  dsimp only
  let RB : RadialBoundary D := R.ofFiniteTests surj inj
  let hChain := cofiber_and_invariants_of_rotationCycles RB cycles vanish
  exact ⟨RB.cofiber,
    defect_isGE_zero_of_cofiberBound D RB.cofiber,
    defect_homology_one_isZero_of_cofiberBound D RB.cofiber,
    defect_homology_zero_isIso_of_cofiberBound D RB.cofiber,
    vacuumSections_zero_nontrivial RB,
    hChain.1,
    hChain.2.1,
    hChain.2.2⟩

/-- **Flagship Shifted-Label, Gluing, Band-Mate & Self-Gluing Pipeline** uniting `EvenShift`,
`LabelGeneration`, `RepresentedLabels`, `CutFiber`, `ShiftedCut`, `BandMateComparison`, and
`IdentityBandCut`:
simultaneously establishes heart simplicity/classification/filtrations, glued shifted-label
cut-fiber evaluation independent of grading character, formal-summand band-mate perverse
isomorphisms, foam birth sign detection, and identity-band self-gluing perverse equivalence
with disk Hochschild cohomology. -/
theorem shifted_label_gluing_band_cut_pipeline
    {k R B : Type} [Field k] [CommRing R] [Algebra k R] [Invertible (2 : R)] [Nontrivial R]
    {P : Gl2.Pigments R} (Xfoam : Gl2.Tangle.FoamCat P k B)
    {C_cut D_ann : DGCat k} (glue : DGFunctor C_cut D_ann)
    {H : Type*} [Category* H] [Abelian H]
    (I : H ⥤ D_ann.DerivedRightModules) (pureCut : ℕ × ℤ → C_cut.Obj)
    (p : HeartLabelPresentation I (fun x => glue.obj (pureCut x)))
    (L_cut : C_cut.LeftModule)
    (compare : ∀ x b, (glue.map b (pureCut x)).QuasiIso)
    {C_band D_band : DGCat k} {F_band : DGFunctor C_band D_band}
    {G₀ G₁ : DGFunctor D_band C_band}
    (adjA : NormalizedAdjunction F_band G₀) (adjB : NormalizedAdjunction F_band G₁)
    (bicat : DGBicat k) (pConf qConf : bicat.Conf) :
    ((∀ s : ShiftedPureLabel,
        Simple (chosenHeartLabel I (fun x => glue.obj (pureCut x)) p.membership s)) ∧
      (∀ X : H,
        LabelFiltration (chosenHeartLabel I (fun x => glue.obj (pureCut x)) p.membership) X) ∧
      (∀ (n : ℤ) (s : ShiftedPureLabel),
        Nonempty ((derivedCutFiber (glue.induceLeft L_cut) n).obj
            (I.obj (chosenHeartLabel I (fun x => glue.obj (pureCut x)) p.membership s)) ≅
          ModuleCat.of k
            ↥((L_cut.obj (pureCut (s.highestWeight, s.determinantTwist))).Hδ n)))) ∧
    ((∀ (X : ClosedProjector C_band) (Y : ClosedProjector D_band) (n : ℤ),
        Nonempty (ModuleCat.of k ↥(((X.hom (Y.map G₀)).complex).Hδ n) ≅
          ModuleCat.of k ↥(((X.hom (Y.map G₁)).complex).Hδ n))) ∧
      -(RadialClosure.cup Xfoam) ≠ RadialClosure.cup Xfoam ∧
      (∀ n : ℤ,
        Nonempty (ModuleCat.of k ↥((traceHom bicat.tautologicalBimodule
            (bicat.identityClosure pConf) (bicat.identityClosure qConf)).Hδ n) ≅
          ModuleCat.of k ↥((Trace.complex (Bimodule.diagonal (bicat.Cat pConf qConf))).Hδ n)))) :=
  ⟨⟨heartLabelPresentation_simple I p,
      heartLabelPresentation_filtration I p,
      fun n s => ⟨chosenHeartLabelGeometricCutFiberIso glue I pureCut p L_cut compare n s⟩⟩,
    ⟨fun X Y n => ⟨changeBandSummandsPerverseIso adjA adjB X Y n⟩,
      RadialClosure.neg_cup_ne_cup Xfoam,
      fun n => ⟨identityTracePerverseIso bicat pConf qConf n⟩⟩⟩

end MasterAssembly

end ExoticS4.Lib.Annular.VacuumDefectShiftedLabelAssembly
