module

public import ExoticS4.Lib.Homological.DGCat.Basic
public import ExoticS4.Lib.Homological.DGCat.BarFaces
public import ExoticS4.Lib.Homological.DGCat.CohomologyBar
public import ExoticS4.Lib.Homological.DGCat.CohomologyBarFaces
public import ExoticS4.Lib.Homological.DGCat.BarEvenNilpotence
public import ExoticS4.Lib.Homological.DGCat.BarStringCohomology
public import ExoticS4.Lib.Homological.DGCat.FirstPageSupport
public import ExoticS4.Lib.Homological.DGCat.ScalarLift
public import ExoticS4.Lib.Homological.DGCat.GradedLiftSupport
public import ExoticS4.Lib.Homological.DGCat.MarkedCoefficientReduction
public import ExoticS4.Lib.Homological.DGCat.MarkedTranslation
public import ExoticS4.Lib.Homological.DGCat.ColorHomRoof
public import ExoticS4.Lib.Homological.DGCat.CutColorReduction
public import ExoticS4.Lib.Homological.DGCat.ColorBankPlacement

/-!
# Cohomology bar, even-degree local nilpotence, scalar-lift support, and color-roof placement

This pure-library assembly unifies fourteen `ExoticS4.Lib.Homological.DGCat` leaves spanning
bigraded dg categories and two-sided bar face differentials, internal-cohomology bar complexes and
signed first-page faces, fixed object-string cohomology words, even-degree local nilpotence on bar
layers and total bars, first-page/scalar-lift/graded-pairing support descent, marked split-Hom
coefficient reduction, collar coordinate translation, common-color Hom roofs, coalesced cut-color
reduction, and independent color-bank placement:

1. **Section 1 — Bigraded DG Categories, Cones, and Two-Sided Bar Face Differentials**
   (`Basic`, `BarFaces`): bilinear composition/action laws, representable `yoneda`/`coyoneda`
   evaluation and naturality, `LeftModule.ofElement`, module cones with Koszul-signed actions,
   two-sided bar steps and layers, `barFace` and `barOuter` anticommutation and square-zero laws,
   total bar differential `D² = 0` and bidegree `(1, 0)` (`BasicBarFacesPackage`).
2. **Section 2 — Internal-Cohomology Bar, Signed First-Page Faces & Fixed Object-String Words**
   (`CohomologyBar`, `CohomologyBarFaces`, `BarStringCohomology`): `cohomologySign` involution and
   `cohomologyComplex`, functoriality of `cohomologyCategory` on dg functors and modules, Künneth
   identifications `barTCohomology` and `barLayerCohomology`, signed first-page face intertwining
   `barLayerCohomology_faces`, full graded-bar length decomposition `gradedBarTotalEquiv` and
   `barPageTwoEquivGradedPairing`, fixed object-string words `stringTail`/`stringLayer` with slot
   linearity, extensionality, and explicit face evaluation (`CohomologyBarStringPackage`).
3. **Section 3 — Even-Degree Local Nilpotence, Filtered Scalar Lifts & Support Descent**
   (`BarEvenNilpotence`, `FirstPageSupport`, `ScalarLift`, `GradedLiftSupport`): closure of
   `evenEnds` and local nilpotence across direct sums, bar steps, `barT`, `barLayer`, and
   `barTensor`, the filtered endomorphism ring `lengthEnd` and leading-component homomorphism
   `lengthEndTop`, subring `liftableScalars` and generator-based extension `Algebra.adjoin`,
   `GradedCycleScalar` algebra closure, simultaneous support descent to first length pages and the
   graded pairing, and support exclusion from local nilpotence (`NilpotenceScalarSupportPackage`).
4. **Section 4 — Marked Coefficient Reduction, Collar Translation, Color Hom Roofs, Cut-Color
   Reduction & Independent Bank Placement** (`MarkedCoefficientReduction`, `MarkedTranslation`,
   `ColorHomRoof`, `CutColorReduction`, `ColorBankPlacement`): direct-sum row complex
   `coefficientD`/`coefficientH`/`coefficientSection` contraction and finite-support homology
   reduction, `HomDerivation` algebra and invertible collar shifts `shift`, conjugated placement
   squares and `placement_coefficientD`/`placement_graph_sheet`, `ColorHomMarking` roofs
   (`arrow`, `reduction`, `liftClass`, `graph_sheet`, `reduction_kernel_comp`, `commonDiagonal`),
   `CutHomLayers.quasiIso` and `CutColorInclusion.toColorHomMarking`/`reduce_mapH`, and independent
   common-list bank quasi-isomorphisms, `commonListArrow_compare`, and `commonListBankBar`
   (`MarkedColorRoofPlacementPackage`).
5. **Section 5 — Master Cohomology-Bar & Color-Roof Unifying Assembly**: top-level bundled
   structure `CohomologyBarColorRoofMasterPackage` and five flagship cross-leaf master theorems
   uniting all fourteen leaves into a single cohesive homological and gluing interface.
-/

@[expose] public noncomputable section

namespace ExoticS4.Lib.Homological.DGCat.CohomologyBarColorRoofAssembly

open TensorProduct DirectSum
open ExoticS4
open ExoticS4.GComplex
open ExoticS4.DGCat
open ExoticS4.Strict

set_option maxSynthPendingDepth 16

/-! ## Foundations: Quasi-isomorphisms, cohomology classes, and even endomorphisms -/

section Foundations

variable {k : Type} [CommRing k] {A B D : GComplex k}

/-- Identity chain maps are quasi-isomorphisms. -/
theorem quasiIso_id (A : GComplex k) : (GComplex.Hom.id A).QuasiIso :=
  (GComplex.Hom.id A).quasiIso_of_bijective Function.bijective_id

/-- Quasi-isomorphisms are closed under composition. -/
theorem quasiIso_comp {f : GComplex.Hom A B} {g : GComplex.Hom B D}
    (hf : f.QuasiIso) (hg : g.QuasiIso) : (g.comp f).QuasiIso := by
  have hmap : (g.comp f).mapH = g.mapH.comp f.mapH :=
    LinearMap.ext fun ξ => GComplex.Hom.mapH_comp g f ξ
  rw [GComplex.Hom.QuasiIso, hmap]
  exact hg.comp hf

/-- Two-out-of-three on the left: if `g ∘ f` and `f` are quasi-isomorphisms, so is `g`. -/
theorem quasiIso_of_comp_left {f : GComplex.Hom A B} {g : GComplex.Hom B D}
    (hcomp : (g.comp f).QuasiIso) (hf : f.QuasiIso) : g.QuasiIso := by
  have hmap : (g.comp f).mapH = g.mapH.comp f.mapH :=
    LinearMap.ext fun ξ => GComplex.Hom.mapH_comp g f ξ
  rw [GComplex.Hom.QuasiIso, hmap] at hcomp
  exact (Function.Bijective.of_comp_iff g.mapH hf).mp hcomp

/-- Two-out-of-three on the right: if `g ∘ f` and `g` are quasi-isomorphisms, so is `f`. -/
theorem quasiIso_of_comp_right {f : GComplex.Hom A B} {g : GComplex.Hom B D}
    (hcomp : (g.comp f).QuasiIso) (hg : g.QuasiIso) : f.QuasiIso := by
  have hmap : (g.comp f).mapH = g.mapH.comp f.mapH :=
    LinearMap.ext fun ξ => GComplex.Hom.mapH_comp g f ξ
  rw [GComplex.Hom.QuasiIso, hmap] at hcomp
  exact (Function.Bijective.of_comp_iff' hg f.mapH).mp hcomp

/-- Pointwise equal chain maps have equivalent `QuasiIso` properties. -/
theorem quasiIso_congr {f g : GComplex.Hom A B} (h : ∀ x, f.f x = g.f x) :
    f.QuasiIso ↔ g.QuasiIso := by
  have hmap : f.mapH = g.mapH := LinearMap.ext fun ξ => GComplex.Hom.mapH_congr h ξ
  simp only [GComplex.Hom.QuasiIso, hmap]

/-- Mutual chain inverses are both quasi-isomorphisms. -/
theorem quasiIso_of_chain_inv {f : GComplex.Hom A B} {g : GComplex.Hom B A}
    (hfg : ∀ y, f.f (g.f y) = y) (hgf : ∀ x, g.f (f.f x) = x) :
    f.QuasiIso ∧ g.QuasiIso := by
  have hf_bij : Function.Bijective f.f :=
    Function.bijective_iff_has_inverse.mpr ⟨g.f, hgf, hfg⟩
  have hg_bij : Function.Bijective g.f :=
    Function.bijective_iff_has_inverse.mpr ⟨f.f, hfg, hgf⟩
  exact ⟨f.quasiIso_of_bijective hf_bij, g.quasiIso_of_bijective hg_bij⟩

/-- Cohomology class of zero vanishes. -/
theorem cls_zero_eq (A : GComplex k) : A.cls 0 (map_zero A.d) = 0 :=
  map_zero (Submodule.mkQ _)

/-- Cohomology class of a negated cocycle is the negation of its class. -/
theorem cls_neg_eq (A : GComplex k) {x : A.V} (hx : A.d x = 0) :
    A.cls (-x) (by rw [map_neg, hx, neg_zero]) = -A.cls x hx :=
  map_neg (Submodule.mkQ _) (⟨x, hx⟩ : A.cocycles)

/-- Cohomology class of a difference of cocycles is the difference of their classes. -/
theorem cls_sub_eq (A : GComplex k) {x y : A.V} (hx : A.d x = 0) (hy : A.d y = 0) :
    A.cls (x - y) (by rw [map_sub, hx, hy, sub_self]) = A.cls x hx - A.cls y hy :=
  map_sub (Submodule.mkQ _) (⟨x, hx⟩ : A.cocycles) ⟨y, hy⟩

/-- Parity operator preserves cocycles. -/
theorem sgn_closed (A : GComplex k) {x : A.V} (hx : A.d x = 0) : A.d (A.sgn x) = 0 := by
  rw [A.d_sgn, hx, map_zero, neg_zero]

/-- `mapTotalH` on a chain map agrees with `Hom.mapH`. -/
theorem mapTotalH_eq_mapH (f : GComplex.Hom A B) (ξ : A.H) :
    GComplex.mapTotalH f.f (fun x => f.comm_apply x) ξ = f.mapH ξ := by
  obtain ⟨x, hx, rfl⟩ := A.exists_cls ξ
  rfl

/-- `mapTotalH` of the identity linear map is the identity on cohomology. -/
theorem mapTotalH_id (A : GComplex k) (ξ : A.H) :
    GComplex.mapTotalH (LinearMap.id : A.V →ₗ[k] A.V) (fun _ => rfl) ξ = ξ := by
  obtain ⟨x, hx, rfl⟩ := A.exists_cls ξ
  rfl

/-- `mapTotalH` is functorial under composition of differential-commuting linear maps. -/
theorem mapTotalH_comp {f : A.V →ₗ[k] B.V} {g : B.V →ₗ[k] D.V}
    (hf : ∀ x, f (A.d x) = B.d (f x)) (hg : ∀ y, g (B.d y) = D.d (g y)) (ξ : A.H) :
    GComplex.mapTotalH (g ∘ₗ f) (fun x => (congrArg g (hf x)).trans (hg (f x))) ξ =
      GComplex.mapTotalH g hg (GComplex.mapTotalH f hf ξ) := by
  obtain ⟨x, hx, rfl⟩ := A.exists_cls ξ
  rfl

/-- `evenMapH` agrees with `mapTotalH` for every even endomorphism. -/
theorem evenMapH_eq_mapTotalH {f : Module.End k A.V} (hf : f ∈ evenEnds A) (ξ : A.H) :
    evenMapH f hf ξ = GComplex.mapTotalH f (fun x => evenEnds_d hf x) ξ := by
  obtain ⟨x, hx, rfl⟩ := A.exists_cls ξ
  rfl

/-- Powers of an even endomorphism act on cohomology by the corresponding powers of `evenMapH`. -/
theorem evenMapH_pow_apply {f : Module.End k A.V} (hf : f ∈ evenEnds A) (n : ℕ) (ξ : A.H) :
    (evenMapH f hf ^ n) ξ = evenMapH (f ^ n) ((evenEnds A).pow_mem hf n) ξ := by
  rw [← evenMapH_pow hf n]

/-- A chain map `A → B` yields a canonical `Hom` `A.cohomologyComplex → B.cohomologyComplex`. -/
def homToCohomologyComplex (f : GComplex.Hom A B) :
    GComplex.Hom A.cohomologyComplex B.cohomologyComplex where
  f := f.mapH
  comm := by
    change f.mapH ∘ₗ 0 = 0 ∘ₗ f.mapH
    simp
  deg_le h q ξ hξ := f.mapH_mem_Hdeg hξ

/-- Evaluation of `homToCohomologyComplex` on a cohomology class. -/
@[simp] theorem homToCohomologyComplex_apply (f : GComplex.Hom A B) (ξ : A.H) :
    (homToCohomologyComplex f).f ξ = f.mapH ξ := rfl

end Foundations

/-! ## Section 1 — Bigraded DG Categories, Cones, and Two-Sided Bar Face Differentials

Unifies `ExoticS4.Lib.Homological.DGCat.Basic` and `ExoticS4.Lib.Homological.DGCat.BarFaces`.
-/

section Section1_BasicBarFaces

variable {k : Type} [CommRing k] {C : DGCat k}

/-! ### 1.1 Category, module, representable, and cone algebra (`Basic`) -/

/-- Evaluating `LeftModule.ofElement` at the identity recovers the generating element. -/
theorem ofElement_apply_id (L : C.LeftModule) (a : C.Obj) (x : (L.obj a).V)
    (hx : (L.obj a).d x = 0) (hdeg : x ∈ (L.obj a).deg 0 0) :
    ((L.ofElement a x hx hdeg).app a).f (C.id a) = x := by
  rw [L.ofElement_app, L.id_actL]

/-- Any left-module map out of a representable `C.yoneda a` is determined by its image on
`C.id a`. -/
theorem leftModuleHom_yoneda_eq_ofElement {L : C.LeftModule} (a : C.Obj)
    (φ : (C.yoneda a).Hom L) (b : C.Obj) (f : (C.Hom a b).V) :
    (φ.app b).f f =
      ((L.ofElement a ((φ.app a).f (C.id a))
        ((φ.app a).map_closed (C.id_closed a))
        ((φ.app a).deg_le 0 0 (C.id_deg a))).app b).f f := by
  rw [L.ofElement_app, ← φ.app_actL a b f (C.id a)]
  exact congrArg (φ.app b).f (C.compL_id a b f).symm

/-- Post-composition of `LeftModule.ofElement` with a module homomorphism maps the generator. -/
theorem leftModuleHom_comp_ofElement {L L' : C.LeftModule} (φ : L.Hom L')
    (a : C.Obj) (x : (L.obj a).V) (hx : (L.obj a).d x = 0) (hdeg : x ∈ (L.obj a).deg 0 0)
    (b : C.Obj) (f : (C.Hom a b).V) :
    (φ.app b).f (((L.ofElement a x hx hdeg).app b).f f) =
      ((L'.ofElement a ((φ.app a).f x) ((φ.app a).map_closed hx)
        ((φ.app a).deg_le 0 0 hdeg)).app b).f f := by
  rw [L.ofElement_app, L'.ofElement_app, φ.app_actL]

/-- The right-module map `C.coyoneda a → M` determined by a closed `(0, 0)`-element of `M a`. -/
def rightModuleOfElement (M : C.RightModule) (a : C.Obj) (x : (M.obj a).V)
    (hx : (M.obj a).d x = 0) (hdeg : x ∈ (M.obj a).deg 0 0) : (C.coyoneda a).Hom M where
  app b :=
    { f := M.actR b a x
      comm := LinearMap.ext fun f => by
        change M.actR b a x ((C.Hom b a).d f) = (M.obj b).d (M.actR b a x f)
        have hsgn : (M.obj a).sgn x = x := by
          rw [(M.obj a).sgn_deg 0 0 x hdeg]
          simp
        rw [M.d_actR, hx, map_zero, LinearMap.zero_apply, zero_add, hsgn]
      deg_le := fun h q f hf => M.actR_mem b a hdeg hf (zero_add h) (zero_add q) }
  natural b c f g := (M.actR_actR b c a f g x).symm

/-- Evaluation of `rightModuleOfElement` on a morphism. -/
@[simp] theorem rightModuleOfElement_apply (M : C.RightModule) (a : C.Obj) (x : (M.obj a).V)
    (hx : (M.obj a).d x = 0) (hdeg : x ∈ (M.obj a).deg 0 0) (b : C.Obj) (f : (C.Hom b a).V) :
    ((rightModuleOfElement M a x hx hdeg).app b).f f = M.actR b a x f := rfl

/-- Evaluating `rightModuleOfElement` at `C.id a` recovers the generating element. -/
theorem rightModuleOfElement_apply_id (M : C.RightModule) (a : C.Obj) (x : (M.obj a).V)
    (hx : (M.obj a).d x = 0) (hdeg : x ∈ (M.obj a).deg 0 0) :
    ((rightModuleOfElement M a x hx hdeg).app a).f (C.id a) = x :=
  M.actR_id a x

/-- Every right-module map out of `C.coyoneda a` is determined by its value at `C.id a`. -/
theorem rightModuleHom_coyoneda_eq_ofElement {M : C.RightModule} (a : C.Obj)
    (φ : (C.coyoneda a).Hom M) (b : C.Obj) (f : (C.Hom b a).V) :
    (φ.app b).f f =
      ((rightModuleOfElement M a ((φ.app a).f (C.id a))
        ((φ.app a).map_closed (C.id_closed a))
        ((φ.app a).deg_le 0 0 (C.id_deg a))).app b).f f := by
  rw [rightModuleOfElement_apply, ← φ.app_actR b a f (C.id a)]
  exact congrArg (φ.app b).f (C.id_compL b a f).symm

/-- `LeftModule.actL` on a representable `C.yoneda a` is categorical composition `C.compL`. -/
theorem yoneda_actL_eq_compL (a b c : C.Obj) (g : (C.Hom b c).V) (f : (C.Hom a b).V) :
    (C.yoneda a).actL b c g f = C.compL a b c g f := rfl

/-- `RightModule.actR` on a representable `C.coyoneda a` is categorical composition `C.compL`. -/
theorem coyoneda_actR_eq_compL (a b c : C.Obj) (g : (C.Hom c a).V) (f : (C.Hom b c).V) :
    (C.coyoneda a).actR b c g f = C.compL b c a g f := rfl

/-- Explicit action formula for `LeftModule.cone φ`. -/
theorem leftModule_cone_actL {L L' : C.LeftModule} (φ : L.Hom L') (a b : C.Obj)
    (f : (C.Hom a b).V) (x : (L.obj a).V) (y : (L'.obj a).V) :
    (LeftModule.cone φ).actL a b f (x, y) =
      (L.actL a b ((C.Hom a b).sgn f) x, L'.actL a b f y) := by
  change TensorProduct.lift (L.coneAct L' a b) (f ⊗ₜ[k] ((x, y) : (L.obj a).V × (L'.obj a).V)) = _
  rw [TensorProduct.lift.tmul, L.coneAct_apply]

/-- Explicit action formula for `RightModule.cone φ`. -/
theorem rightModule_cone_actR {M M' : C.RightModule} (φ : M.Hom M') (a b : C.Obj)
    (x : (M.obj b).V) (y : (M'.obj b).V) (f : (C.Hom a b).V) :
    (RightModule.cone φ).actR a b (x, y) f = (M.actR a b x f, M'.actR a b y f) := by
  change TensorProduct.lift (M.coneAct M' a b) (((x, y) : (M.obj b).V × (M'.obj b).V) ⊗ₜ[k] f) = _
  rw [TensorProduct.lift.tmul, M.coneAct_apply]

/-- Canonical inclusion of the target `L'` into `LeftModule.cone φ` as a left-module map. -/
def leftModuleConeIncl {L L' : C.LeftModule} (φ : L.Hom L') : L'.Hom (LeftModule.cone φ) where
  app a := GComplex.coneIncl (φ.app a)
  natural a b f y := by
    change (0, L'.actL a b f y) = (LeftModule.cone φ).actL a b f (0, y)
    rw [leftModule_cone_actL, map_zero]

/-- Canonical inclusion of the target `M'` into `RightModule.cone φ` as a right-module map. -/
def rightModuleConeIncl {M M' : C.RightModule} (φ : M.Hom M') : M'.Hom (RightModule.cone φ) where
  app a := GComplex.coneIncl (φ.app a)
  natural a b f y := by
    change (0, M'.actR a b y f) = (RightModule.cone φ).actR a b (0, y) f
    rw [rightModule_cone_actR, LinearMap.map_zero₂]

/-- The cone differential on a left module satisfies the Leibniz rule with the Koszul-signed
action. -/
theorem leftModule_cone_d_actL {L L' : C.LeftModule} (φ : L.Hom L') (a b : C.Obj)
    (f : (C.Hom a b).V) (p : ((LeftModule.cone φ).obj a).V) :
    ((LeftModule.cone φ).obj b).d ((LeftModule.cone φ).actL a b f p) =
      (LeftModule.cone φ).actL a b ((C.Hom a b).d f) p +
        (LeftModule.cone φ).actL a b ((C.Hom a b).sgn f) (((LeftModule.cone φ).obj a).d p) :=
  (LeftModule.cone φ).d_actL a b f p

/-- `compL` preserves cocycles when both inputs are closed. -/
theorem compL_closed (a b c : C.Obj) {g : (C.Hom b c).V} {f : (C.Hom a b).V}
    (hg : (C.Hom b c).d g = 0) (hf : (C.Hom a b).d f = 0) :
    (C.Hom a c).d (C.compL a b c g f) = 0 := by
  rw [C.d_compL, hg, hf, LinearMap.map_zero₂, map_zero, add_zero]

/-- `LeftModule.actL` preserves cocycles when both inputs are closed. -/
theorem actL_closed (L : C.LeftModule) (a b : C.Obj) {f : (C.Hom a b).V} {x : (L.obj a).V}
    (hf : (C.Hom a b).d f = 0) (hx : (L.obj a).d x = 0) :
    (L.obj b).d (L.actL a b f x) = 0 := by
  rw [L.d_actL, hf, hx, LinearMap.map_zero₂, map_zero, add_zero]

/-- `RightModule.actR` preserves cocycles when both inputs are closed. -/
theorem actR_closed (M : C.RightModule) (a b : C.Obj) {x : (M.obj b).V} {f : (C.Hom a b).V}
    (hx : (M.obj b).d x = 0) (hf : (C.Hom a b).d f = 0) :
    (M.obj a).d (M.actR a b x f) = 0 := by
  rw [M.d_actR, hx, hf, LinearMap.map_zero₂, map_zero, add_zero]

/-! ### 1.2 Two-sided bar faces and total differential (`BarFaces`) -/

/-- Parity operator on a `barStep` generator negates the arrow sign because of the shift `[1]`. -/
theorem barStep_sgn_gen (W : C.Obj → GComplex k) (c c' : C.Obj)
    (a : (C.Hom c' c).V) (t : (W c').V) :
    (barStep C W c).sgn (barGen C W c c' a t) =
      -barGen C W c c' ((C.Hom c' c).sgn a) ((W c').sgn t) := by
  classical
  have h := GComplex.sum_sgn_incl (fun c' => ((C.Hom c' c).shift).tensor (W c')) c' (a ⊗ₜ[k] t)
  refine h.trans ?_
  change DirectSum.lof k C.Obj (fun c' => (C.Hom c' c).V ⊗[k] (W c').V) c'
      ((-(C.Hom c' c).sgn a) ⊗ₜ[k] (W c').sgn t) =
    -DirectSum.lof k C.Obj (fun c' => (C.Hom c' c).V ⊗[k] (W c').V) c'
      ((C.Hom c' c).sgn a ⊗ₜ[k] (W c').sgn t)
  rw [TensorProduct.neg_tmul, map_neg]

/-- Parity operator on a `layerW` generator acts factorwise. -/
theorem layerW_sgn_gen (M : C.RightModule) (W : C.Obj → GComplex k) (c : C.Obj)
    (m : (M.obj c).V) (t : (W c).V) :
    (layerW M W).sgn (layerGen M W c m t) =
      layerGen M W c ((M.obj c).sgn m) ((W c).sgn t) := by
  classical
  exact GComplex.sum_sgn_incl (fun c => (M.obj c).tensor (W c)) c (m ⊗ₜ[k] t)

/-- `barFace` at length `0` on a generator is the left-module action. -/
theorem barFace_zero_gen (L : C.LeftModule) (c c' : C.Obj)
    (a : (C.Hom c' c).V) (x : (L.obj c').V) :
    barFace L 0 c (barGen C L.obj c c' a x) = L.actL c' c a x :=
  barFaceZero_gen L c c' a x

/-- `barFace` at length `1` on a two-arrow generator expands into composition minus action. -/
theorem barFace_one_gen (L : C.LeftModule) (c c₁ c₂ : C.Obj)
    (a : (C.Hom c₁ c).V) (b : (C.Hom c₂ c₁).V) (x : (L.obj c₂).V) :
    barFace L 1 c (barGen C (barT L 1) c c₁ a (barGen C L.obj c₁ c₂ b x)) =
      barGen C L.obj c c₂ (C.compL c₂ c₁ c ((C.Hom c₁ c).sgn a) b) x -
        barGen C L.obj c c₁ ((C.Hom c₁ c).sgn a) (L.actL c₂ c₁ b x) := by
  change barFaceStep C L.obj (barFaceZero L) c
    (barGen C (barStep C L.obj) c c₁ a (barGen C L.obj c₁ c₂ b x)) = _
  rw [barFaceStep_gen, barMulL_gen, barFaceZero_gen]

/-- `barOuter` at length `0` on a length-1 generator expands into left action minus right action. -/
theorem barOuter_zero_gen (M : C.RightModule) (L : C.LeftModule) (c c' : C.Obj)
    (m : (M.obj c).V) (a : (C.Hom c' c).V) (x : (L.obj c').V) :
    barOuter M L 0 (layerGen M (barT L 1) c m (barGen C L.obj c c' a x)) =
      layerGen M L.obj c ((M.obj c).sgn m) (L.actL c' c a x) -
        layerGen M L.obj c' (M.actR c' c ((M.obj c).sgn m) a) x := by
  change barOuterW M L.obj (barFaceZero L)
    (layerGen M (barStep C L.obj) c m (barGen C L.obj c c' a x)) = _
  rw [barOuterW_gen, barFaceZero_gen, barActRightL_gen]

/-- `barFaceZero` on a representable left module `C.yoneda a` is composition `C.compL`. -/
theorem barFaceZero_yoneda_gen (a c c' : C.Obj) (f : (C.Hom c' c).V) (g : (C.Hom a c').V) :
    barFaceZero (C.yoneda a) c (barGen C (C.yoneda a).obj c c' f g) = C.compL a c' c f g :=
  barFaceZero_gen (C.yoneda a) c c' f g

/-- `barActRightL` on a representable right module `C.coyoneda a` is signed composition. -/
theorem barActRightL_coyoneda_gen (a : C.Obj) (W : C.Obj → GComplex k) (c c' : C.Obj)
    (g : (C.Hom c a).V) (f : (C.Hom c' c).V) (t : (W c').V) :
    barActRightL (C.coyoneda a) W c g (barGen C W c c' f t) =
      layerGen (C.coyoneda a) W c' (C.compL c' c a ((C.Hom c a).sgn g) f) t :=
  barActRightL_gen (C.coyoneda a) W c c' g f t

/-- `barFaceZero` on `LeftModule.cone φ` evaluates using the Koszul-signed cone action. -/
theorem barFaceZero_cone_gen {L L' : C.LeftModule} (φ : L.Hom L') (c c' : C.Obj)
    (f : (C.Hom c' c).V) (x : (L.obj c').V) (y : (L'.obj c').V) :
    barFaceZero (LeftModule.cone φ) c (barGen C (LeftModule.cone φ).obj c c' f (x, y)) =
      (L.actL c' c ((C.Hom c' c).sgn f) x, L'.actL c' c f y) :=
  (barFaceZero_gen (LeftModule.cone φ) c c' f (x, y)).trans (leftModule_cone_actL φ c' c f x y)

/-- `barFaceTotal` itself squares to zero on the entire two-sided bar sum. -/
theorem barFaceTotal_sq (M : C.RightModule) (L : C.LeftModule) :
    barFaceTotal M L ∘ₗ barFaceTotal M L = 0 := by
  refine barSum_ext fun s x => ?_
  rcases s with _ | _ | s
  · simp only [LinearMap.comp_apply, LinearMap.zero_apply, barFaceTotal_incl_zero, map_zero]
  · simp only [LinearMap.comp_apply, LinearMap.zero_apply, barFaceTotal_incl_succ,
      barFaceTotal_incl_zero]
  · simp only [LinearMap.comp_apply, LinearMap.zero_apply, barFaceTotal_incl_succ,
      barOuter_sq, map_zero]

/-- The internal differential `(barSum M L).d` and the total bar face `barFaceTotal M L`
anticommute on the entire bar sum. -/
theorem barSum_d_barFaceTotal_anti (M : C.RightModule) (L : C.LeftModule)
    (x : (barSum M L).V) :
    (barSum M L).d (barFaceTotal M L x) = -barFaceTotal M L ((barSum M L).d x) := by
  suffices h : (barSum M L).d ∘ₗ barFaceTotal M L =
      -(barFaceTotal M L ∘ₗ (barSum M L).d) from LinearMap.congr_fun h x
  refine barSum_ext fun s y => ?_
  rcases s with _ | s
  · simp only [LinearMap.comp_apply, LinearMap.neg_apply, barFaceTotal_incl_zero, barSum_d_incl,
      map_zero, neg_zero]
  · simp only [LinearMap.comp_apply, LinearMap.neg_apply, barFaceTotal_incl_succ, barSum_d_incl,
      barOuter_anti, map_neg]

/-- `barFaceTotal` raises homological degree by `1` and preserves `q`-degree. -/
theorem barFaceTotal_deg (M : C.RightModule) (L : C.LeftModule) (h q : ℤ)
    (x : (barSum M L).V) (hx : x ∈ (barSum M L).deg h q) :
    barFaceTotal M L x ∈ (barSum M L).deg (h + 1) q := by
  refine GComplex.sum_deg_le (A := barLayer M L)
    (S := ((barSum M L).deg (h + 1) q).comap (barFaceTotal M L)) (fun s y hy => ?_) hx
  change barFaceTotal M L (barSumIncl M L s y) ∈ (barSum M L).deg (h + 1) q
  rcases s with _ | s
  · rw [barFaceTotal_incl_zero]
    exact zero_mem _
  · rw [barFaceTotal_incl_succ]
    exact GComplex.sumIncl_mem (barLayer M L) s (barOuter_deg M L s h q y hy)

/-- Pointwise form of `barTotal_sq`: applying the total bar differential twice yields `0`. -/
theorem barTotal_sq_apply (M : C.RightModule) (L : C.LeftModule) (x : (barSum M L).V) :
    ((barSum M L).d + barFaceTotal M L) (((barSum M L).d + barFaceTotal M L) x) = 0 :=
  LinearMap.congr_fun (barTotal_sq M L) x

/-- Bundled Section 1 package uniting `Basic` and `BarFaces` for a dg category `C` and two-sided
modules `M`, `L` with a left-module map `φ : L → L'`. -/
structure BasicBarFacesPackage (C : DGCat k) (M : C.RightModule)
    {L L' : C.LeftModule} (φ : L.Hom L') : Prop where
  /-- Associativity of bilinear composition `compL`. -/
  compAssoc : ∀ a b c e f g h,
    C.compL a b e (C.compL b c e h g) f = C.compL a c e h (C.compL a b c g f)
  /-- Koszul-signed action on `LeftModule.cone φ`. -/
  coneAct : ∀ a b f x y,
    (LeftModule.cone φ).actL a b f (x, y) =
      (L.actL a b ((C.Hom a b).sgn f) x, L'.actL a b f y)
  /-- Bar faces anticommute with internal differentials on every length. -/
  barFaceAnti : ∀ s c t,
    (barT L s c).d (barFace L s c t) = -barFace L s c ((barT L (s + 1) c).d t)
  /-- Consecutive bar faces compose to zero on every length. -/
  barFaceSq : ∀ s c t, barFace L s c (barFace L (s + 1) c t) = 0
  /-- Outer layer faces anticommute with layer internal differentials. -/
  barOuterAnti : ∀ s x,
    (barLayer M L s).d (barOuter M L s x) = -barOuter M L s ((barLayer M L (s + 1)).d x)
  /-- Consecutive outer layer faces compose to zero. -/
  barOuterSq : ∀ s x, barOuter M L s (barOuter M L (s + 1) x) = 0
  /-- Total bar differential squares to zero. -/
  barTotalSq : ((barSum M L).d + barFaceTotal M L) ∘ₗ ((barSum M L).d + barFaceTotal M L) = 0
  /-- Total bar differential has bidegree `(1, 0)`. -/
  barTotalDeg : ∀ h q x, x ∈ (barSum M L).deg h q →
    ((barSum M L).d + barFaceTotal M L) x ∈ (barSum M L).deg (h + 1) q

/-- Canonical construction of `BasicBarFacesPackage` for any dg category and modules. -/
theorem build_basicBarFacesPackage (C : DGCat k) (M : C.RightModule)
    {L L' : C.LeftModule} (φ : L.Hom L') : BasicBarFacesPackage C M φ where
  compAssoc := C.compL_assoc
  coneAct := leftModule_cone_actL φ
  barFaceAnti := barFace_anti L
  barFaceSq := barFace_sq L
  barOuterAnti := barOuter_anti M L
  barOuterSq := barOuter_sq M L
  barTotalSq := barTotal_sq M L
  barTotalDeg := barTotal_deg M L

end Section1_BasicBarFaces

/-! ## Section 2 — Internal-Cohomology Bar, Signed First-Page Faces & Fixed Object-String Words

Unifies `ExoticS4.Lib.Homological.DGCat.CohomologyBar`,
`ExoticS4.Lib.Homological.DGCat.CohomologyBarFaces`, and
`ExoticS4.Lib.Homological.DGCat.BarStringCohomology`.
-/

section Section2_CohomologyBarString

/-! ### 2.1 Cohomology complexes, cohomology category, and functoriality (`CohomologyBar`) -/

section CohomologyCategoryGeneral

variable {k : Type} [CommRing k]

/-- `cohomologySign` is an involution on total cohomology. -/
theorem cohomologySign_sq (A : GComplex k) (ξ : A.H) :
    A.cohomologySign (A.cohomologySign ξ) = ξ := by
  obtain ⟨x, hx, rfl⟩ := A.exists_cls ξ
  rw [A.cohomologySign_cls, A.cohomologySign_cls]
  exact A.cls_congr _ _ (A.sgn_sgn x)

/-- `cohomologySign` fixes every `(0, 0)`-bidegree cohomology class. -/
theorem cohomologySign_of_mem_Hdeg_zero (A : GComplex k) {ξ : A.H} (hξ : ξ ∈ A.Hdeg 0 0) :
    A.cohomologySign ξ = ξ := by
  have h := A.cohomologyComplex.sgn_deg 0 0 ξ hξ
  simpa using h

/-- The cohomology complex of `A` has zero differential everywhere. -/
theorem cohomologyComplex_d_eq_zero (A : GComplex k) (ξ : A.H) :
    A.cohomologyComplex.d ξ = 0 := rfl

/-- On a `DGCat`, taking bigraded cohomology lifts any `DGFunctor C D` to a `DGFunctor` between
the cohomology categories `C.cohomologyCategory → D.cohomologyCategory`. -/
def dgFunctorCohomology {C D : DGCat k} (F : DGFunctor C D) :
    DGFunctor C.cohomologyCategory D.cohomologyCategory where
  obj := F.obj
  map a b := homToCohomologyComplex (F.map a b)
  map_id a := by
    change (F.map a a).mapH ((C.Hom a a).cls (C.id a) (C.id_closed a)) =
      (D.Hom (F.obj a) (F.obj a)).cls (D.id (F.obj a)) (D.id_closed (F.obj a))
    rw [GComplex.Hom.mapH_cls]
    exact GComplex.cls_congr _ _ _ (F.map_id a)
  map_comp a b c ξ η := by
    change (F.map a c).mapH ((C.comp a b c).cohomologyTensor.f (η ⊗ₜ[k] ξ)) =
      (D.comp (F.obj a) (F.obj b) (F.obj c)).cohomologyTensor.f
        ((F.map b c).mapH η ⊗ₜ[k] (F.map a b).mapH ξ)
    rw [GComplex.Hom.cohomologyTensor_tmul, GComplex.Hom.cohomologyTensor_tmul]
    exact F.mapH_compL a b c η ξ

/-- Object action of `dgFunctorCohomology`. -/
@[simp] theorem dgFunctorCohomology_obj {C D : DGCat k} (F : DGFunctor C D) (a : C.Obj) :
    (dgFunctorCohomology F).obj a = F.obj a := rfl

/-- Morphism action of `dgFunctorCohomology` on cohomology classes. -/
theorem dgFunctorCohomology_map_apply {C D : DGCat k} (F : DGFunctor C D)
    (a b : C.Obj) (ξ : (C.Hom a b).H) :
    ((dgFunctorCohomology F).map a b).f ξ = (F.map a b).mapH ξ := rfl

/-- `dgFunctorCohomology` preserves identity functors on every morphism class. -/
theorem dgFunctorCohomology_id_apply (C : DGCat k) (a b : C.Obj) (ξ : (C.Hom a b).H) :
    ((dgFunctorCohomology (DGFunctor.id C)).map a b).f ξ = ξ := by
  obtain ⟨x, hx, rfl⟩ := (C.Hom a b).exists_cls ξ
  rfl

/-- `dgFunctorCohomology` preserves composition of dg functors on every morphism class. -/
theorem dgFunctorCohomology_comp_apply {C D E : DGCat k}
    (F : DGFunctor C D) (G : DGFunctor D E) (a b : C.Obj) (ξ : (C.Hom a b).H) :
    ((dgFunctorCohomology (F.comp G)).map a b).f ξ =
      ((dgFunctorCohomology G).map (F.obj a) (F.obj b)).f
        (((dgFunctorCohomology F).map a b).f ξ) :=
  GComplex.Hom.mapH_comp (G.map (F.obj a) (F.obj b)) (F.map a b) ξ

/-- A left-module homomorphism `φ : L → L'` induces a morphism `L.cohomology → L'.cohomology`
over `C.cohomologyCategory`. -/
def leftModuleHomCohomology {C : DGCat k} {L L' : C.LeftModule} (φ : L.Hom L') :
    L.cohomology.Hom L'.cohomology where
  app a := homToCohomologyComplex (φ.app a)
  natural a b ξ η := by
    obtain ⟨f, hf, rfl⟩ := (C.Hom a b).exists_cls ξ
    obtain ⟨x, hx, rfl⟩ := (L.obj a).exists_cls η
    change (φ.app b).mapH ((L.act a b).cohomologyTensor.f
        ((C.Hom a b).cls f hf ⊗ₜ[k] (L.obj a).cls x hx)) =
      (L'.act a b).cohomologyTensor.f
        ((C.Hom a b).cls f hf ⊗ₜ[k] (φ.app a).mapH ((L.obj a).cls x hx))
    rw [GComplex.Hom.cohomologyTensor_cls, GComplex.Hom.mapH_cls,
      GComplex.Hom.mapH_cls, GComplex.Hom.cohomologyTensor_cls]
    exact GComplex.cls_congr _ _ _ (φ.natural a b f x)

/-- A right-module homomorphism `φ : M → M'` induces a morphism `M.cohomology → M'.cohomology`
over `C.cohomologyCategory`. -/
def rightModuleHomCohomology {C : DGCat k} {M M' : C.RightModule} (φ : M.Hom M') :
    M.cohomology.Hom M'.cohomology where
  app a := homToCohomologyComplex (φ.app a)
  natural a b ξ η := by
    obtain ⟨f, hf, rfl⟩ := (C.Hom a b).exists_cls ξ
    obtain ⟨x, hx, rfl⟩ := (M.obj b).exists_cls η
    change (φ.app a).mapH ((M.act a b).cohomologyTensor.f
        ((M.obj b).cls x hx ⊗ₜ[k] (C.Hom a b).cls f hf)) =
      (M'.act a b).cohomologyTensor.f
        ((φ.app b).mapH ((M.obj b).cls x hx) ⊗ₜ[k] (C.Hom a b).cls f hf)
    rw [GComplex.Hom.cohomologyTensor_cls, GComplex.Hom.mapH_cls,
      GComplex.Hom.mapH_cls, GComplex.Hom.cohomologyTensor_cls]
    exact GComplex.cls_congr _ _ _ (φ.natural a b f x)

/-- The internal differential of the entire `barSum M.cohomology L.cohomology` vanishes. -/
theorem barSum_cohomology_d_eq_zero {C : DGCat k} (M : C.RightModule) (L : C.LeftModule) :
    (barSum M.cohomology L.cohomology).d = 0 :=
  GComplex.sum_d_eq_zero _ fun n => barLayer_cohomology_d M L n

/-- On the graded cohomology bar, `barTensor`'s total differential coincides with `barFaceTotal`. -/
theorem barTensor_cohomology_d_eq_barFaceTotal {C : DGCat k}
    (M : C.RightModule) (L : C.LeftModule) (x : (barTensor M.cohomology L.cohomology).V) :
    (barTensor M.cohomology L.cohomology).d x = barFaceTotal M.cohomology L.cohomology x := by
  change (barSum M.cohomology L.cohomology).d x + barFaceTotal M.cohomology L.cohomology x = _
  rw [barSum_cohomology_d_eq_zero]
  exact zero_add _

open Classical in
/-- Every summand of `sumCohomology` recovers the component via `sumProjHom`. -/
theorem sumProjHom_sumCohomology_lof {ι : Type} (A : ι → GComplex k) (i : ι) (ξ : (A i).H) :
    (GComplex.sumProjHom A i).mapH
      (GComplex.sumCohomology A (DirectSum.lof k ι (fun j => (A j).H) i ξ)) = ξ := by
  rw [GComplex.sumCohomology_lof]
  obtain ⟨x, hx, rfl⟩ := (A i).exists_cls ξ
  rw [GComplex.Hom.mapH_cls, GComplex.Hom.mapH_cls]
  exact GComplex.cls_congr _ _ _ (DirectSum.component.lof_self k (M := fun j => (A j).V) i x)

open Classical in
/-- Distinct summands of `sumCohomology` are annihilated by `sumProjHom`. -/
theorem sumProjHom_sumCohomology_lof_ne {ι : Type} (A : ι → GComplex k) {i j : ι} (hij : j ≠ i)
    (ξ : (A j).H) :
    (GComplex.sumProjHom A i).mapH
      (GComplex.sumCohomology A (DirectSum.lof k ι (fun l => (A l).H) j ξ)) = 0 := by
  rw [GComplex.sumCohomology_lof]
  obtain ⟨x, hx, rfl⟩ := (A j).exists_cls ξ
  rw [GComplex.Hom.mapH_cls, GComplex.Hom.mapH_cls]
  have h0 : (GComplex.sumProjHom A i).f ((GComplex.sumInclHom A j).f x) = 0 :=
    (DirectSum.component.of k (M := fun l => (A l).V) i j x).trans (dite_eq_right hij)
  exact (GComplex.cls_congr (A i) _ (map_zero (A i).d) h0).trans (cls_zero_eq (A i))

/-- `shiftCohomology.symm` returns the same cocycle representative in the unshifted complex. -/
theorem shiftCohomology_symm_cls (A : GComplex k) (x : A.V) (hx : A.d x = 0) :
    A.shiftCohomology.symm (A.shift.cls x (neg_eq_zero.mpr hx)) = A.cls x hx :=
  (LinearEquiv.symm_apply_eq _).mpr (A.shiftCohomology_cls x hx).symm

end CohomologyCategoryGeneral

/-! ### 2.2 Künneth faces, graded pairing decomposition & object-string words over a field
(`CohomologyBar`, `CohomologyBarFaces`, `BarStringCohomology`) -/

section CohomologyBarField

set_option backward.isDefEq.respectTransparency false

variable {K : Type} [Field K] {D : DGCat K}

/-- `barTCohomology` at length `0` is the identity equivalence on `(L.obj a).H`. -/
theorem barTCohomology_zero (L : D.LeftModule) (a : D.Obj) (ξ : (L.obj a).H) :
    barTCohomology L 0 a ξ = ξ := rfl

/-- `barLayerCohomology` at length `0` matches the Künneth image of a closed pair `m ⊗ z`. -/
theorem barLayerCohomology_zero_gen (M : D.RightModule) (L : D.LeftModule) (a : D.Obj)
    (m : (M.obj a).V) (hm : (M.obj a).d m = 0) (z : (L.obj a).V) (hz : (L.obj a).d z = 0) :
    barLayerCohomology M L 0
        (layerGen M.cohomology L.cohomology.obj a ((M.obj a).cls m hm) ((L.obj a).cls z hz)) =
      (barLayer M L 0).cls (layerGen M L.obj a m z) (by
        change (layerW M L.obj).d _ = 0
        simp only [layerW_d_gen, hm, hz, map_zero, LinearMap.zero_apply, zero_add]) :=
  barLayerCohomology_gen M L 0 a m hm z hz

/-- Pointwise intertwining of `barOuter M.cohomology L.cohomology` and `barPageOneD M L` via
`barLayerCohomology`. -/
theorem barLayerCohomology_intertwines_outer (M : D.RightModule) (L : D.LeftModule)
    (n : ℕ) (x : (barLayer M.cohomology L.cohomology (n + 1)).V) :
    barLayerCohomology M L n (barOuter M.cohomology L.cohomology n x) =
      barPageOneD M L n (barLayerCohomology M L (n + 1) x) :=
  LinearMap.congr_fun (barLayerCohomology_faces M L n) x

/-- Inverse intertwining: `barOuter` on cohomology is conjugated to `barPageOneD` by
`(barLayerCohomology).symm`. -/
theorem barLayerCohomology_symm_intertwines_pageOneD (M : D.RightModule) (L : D.LeftModule)
    (n : ℕ) (ξ : (barLayer M L (n + 1)).H) :
    (barLayerCohomology M L n).symm (barPageOneD M L n ξ) =
      barOuter M.cohomology L.cohomology n ((barLayerCohomology M L (n + 1)).symm ξ) := by
  apply (barLayerCohomology M L n).injective
  rw [LinearEquiv.apply_symm_apply, barLayerCohomology_intertwines_outer,
    LinearEquiv.apply_symm_apply]

/-- `gradedBarHomologyProj n ∘ gradedBarHomologyIncl n = id`: each length summand is a direct
retract of the total graded-bar cohomology. -/
theorem gradedBarHomologyProj_comp_incl (M : D.RightModule) (L : D.LeftModule)
    (n : ℕ) (ξ : gradedBarHomology M L n) :
    gradedBarHomologyProj M L n (gradedBarHomologyIncl M L n ξ) = ξ := by
  refine Submodule.Quotient.induction_on _ ξ fun x => ?_
  change gradedBarHomologyProj M L n
    (Submodule.mkQ _ ⟨barLayerIncl M.cohomology L.cohomology n x.val, _⟩) = _
  apply congrArg Submodule.Quotient.mk
  apply Subtype.ext
  exact barLayerProj_incl M.cohomology L.cohomology n x.val

/-- Distinct length summands of the graded bar are orthogonal under projection. -/
theorem gradedBarHomologyProj_comp_incl_ne (M : D.RightModule) (L : D.LeftModule)
    {m n : ℕ} (hmn : m ≠ n) (ξ : gradedBarHomology M L m) :
    gradedBarHomologyProj M L n (gradedBarHomologyIncl M L m ξ) = 0 := by
  refine Submodule.Quotient.induction_on _ ξ fun x => ?_
  have hzero : barLayerProj M.cohomology L.cohomology n
      (barLayerIncl M.cohomology L.cohomology m x.val) = 0 :=
    barLayerProj_incl_ne M.cohomology L.cohomology hmn x.val
  change (Submodule.mkQ _ : gradedBarCycles M L n →ₗ[K] gradedBarHomology M L n)
    ⟨barLayerProj M.cohomology L.cohomology n
      (barLayerIncl M.cohomology L.cohomology m x.val), _⟩ = 0
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  change barLayerProj M.cohomology L.cohomology n
    (barLayerIncl M.cohomology L.cohomology m x.val) ∈
    LinearMap.range (barOuter M.cohomology L.cohomology n)
  rw [hzero]
  exact zero_mem _

/-- `gradedBarHomologyIncl n` is injective for every bar length `n`. -/
theorem gradedBarHomologyIncl_injective (M : D.RightModule) (L : D.LeftModule) (n : ℕ) :
    Function.Injective (gradedBarHomologyIncl M L n) :=
  Function.LeftInverse.injective (gradedBarHomologyProj_comp_incl M L n)

/-- `gradedBarHomologyProj n` is surjective for every bar length `n`. -/
theorem gradedBarHomologyProj_surjective (M : D.RightModule) (L : D.LeftModule) (n : ℕ) :
    Function.Surjective (gradedBarHomologyProj M L n) :=
  Function.RightInverse.surjective (gradedBarHomologyProj_comp_incl M L n)

/-- On a single length summand `n`, `barPageTwoEquivGradedPairing` agrees with
`barPageTwoToGradedPairing M L n`. -/
theorem barPageTwoEquivGradedPairing_lof (M : D.RightModule) (L : D.LeftModule)
    (n : ℕ) (ξ : barPageTwo M L n) :
    barPageTwoEquivGradedPairing M L
        (DirectSum.lof K ℕ (barPageTwo M L) n ξ) =
      barPageTwoToGradedPairing M L n ξ := by
  classical
  change gradedBarTotalEquiv M L
    (DirectSum.congrLinearEquiv (fun m => (gradedBarHomologyEquiv M L m).symm)
      (DirectSum.lof K ℕ (barPageTwo M L) n ξ)) = _
  rw [DirectSum.coe_congrLinearEquiv, DirectSum.lmap_lof]
  change gradedBarTotalMap M L
    (DirectSum.lof K ℕ (gradedBarHomology M L) n ((gradedBarHomologyEquiv M L n).symm ξ)) = _
  rw [gradedBarTotalMap, DirectSum.toModule_lof]
  rfl

/-- Total graded-bar cohomology vanishes if and only if every `barPageTwo M L n` is trivial. -/
theorem gradedPairing_subsingleton_iff_pageTwo (M : D.RightModule) (L : D.LeftModule) :
    Subsingleton (barTensor M.cohomology L.cohomology).H ↔
      ∀ n, Subsingleton (barPageTwo M L n) := by
  constructor
  · intro hG n
    refine ⟨fun x y => barPageTwoToGradedPairing_injective M L n (Subsingleton.elim _ _)⟩
  · intro hP
    refine ⟨fun ξ η => (barPageTwoEquivGradedPairing M L).symm.injective ?_⟩
    apply DirectSum.ext_component K
    intro n
    have : Subsingleton (barPageTwo M L n) := hP n
    exact Subsingleton.elim _ _

/-- Total graded-bar cohomology vanishes if and only if every `gradedBarHomology M L n` is
trivial. -/
theorem gradedPairing_subsingleton_iff_gradedBarHomology (M : D.RightModule) (L : D.LeftModule) :
    Subsingleton (barTensor M.cohomology L.cohomology).H ↔
      ∀ n, Subsingleton (gradedBarHomology M L n) := by
  rw [gradedPairing_subsingleton_iff_pageTwo]
  refine forall_congr' fun n => ⟨fun h => ?_, fun h => ?_⟩
  · exact ⟨fun x y => (gradedBarHomologyEquiv M L n).injective (h.elim _ _)⟩
  · exact ⟨fun x y => (gradedBarHomologyEquiv M L n).symm.injective (h.elim _ _)⟩

/-- A `barPageTwo` class vanishes iff its image under `barPageTwoToGradedPairing` vanishes. -/
theorem barPageTwoToGradedPairing_eq_zero_iff (M : D.RightModule) (L : D.LeftModule)
    (n : ℕ) (ξ : barPageTwo M L n) :
    barPageTwoToGradedPairing M L n ξ = 0 ↔ ξ = 0 :=
  ⟨fun h => barPageTwoToGradedPairing_injective M L n (h.trans (map_zero _).symm),
   fun h => h.symm ▸ map_zero _⟩

/-- Every element of `(barTensor M.cohomology L.cohomology).H` is uniquely determined by its
length projections `gradedBarHomologyProj M L n`. -/
theorem gradedBar_eq_iff_proj (M : D.RightModule) (L : D.LeftModule)
    (ξ η : (barTensor M.cohomology L.cohomology).H) :
    ξ = η ↔ ∀ n, gradedBarHomologyProj M L n ξ = gradedBarHomologyProj M L n η := by
  constructor
  · intro h n
    rw [h]
  · intro h
    obtain ⟨x, rfl⟩ := (gradedBarTotalEquiv M L).surjective ξ
    obtain ⟨y, rfl⟩ := (gradedBarTotalEquiv M L).surjective η
    refine congrArg (gradedBarTotalEquiv M L) (DirectSum.ext_component K fun n => ?_)
    have hproj : gradedBarHomologyProj M L n ∘ₗ (gradedBarTotalEquiv M L).toLinearMap =
        DirectSum.component K ℕ (gradedBarHomology M L) n := by
      refine DirectSum.linearMap_ext K fun i => LinearMap.ext fun v => ?_
      change gradedBarHomologyProj M L n
        (gradedBarTotalMap M L (DirectSum.lof K ℕ (gradedBarHomology M L) i v)) = _
      rw [gradedBarTotalMap, DirectSum.toModule_lof]
      by_cases hi : i = n
      · subst hi
        rw [gradedBarHomologyProj_comp_incl]
        exact (DirectSum.component.lof_self K (M := gradedBarHomology M L) i v).symm
      · rw [gradedBarHomologyProj_comp_incl_ne M L hi]
        exact ((DirectSum.component.of K (M := gradedBarHomology M L) n i v).trans
          (dite_eq_right hi)).symm
    have hx := LinearMap.congr_fun hproj x
    have hy := LinearMap.congr_fun hproj y
    exact hx.symm.trans ((h n).trans hy)

/-! ### 2.3 Fixed object-string words on the first bar page (`BarStringCohomology`) -/

/-- `stringTail` of length `0` is the identity on the cap module `(L.obj (a 0)).H`. -/
theorem stringTail_zero (L : D.LeftModule) (a : Fin 1 → D.Obj)
    (x : ∀ j : Fin 0, (D.Hom (a j.succ) (a j.castSucc)).H) (z : (L.obj (a (Fin.last 0))).H) :
    stringTail L a x z = z := rfl

/-- `stringTail` of length `1` is a single `barGen` generator. -/
theorem stringTail_one (L : D.LeftModule) (a : Fin 2 → D.Obj)
    (x : ∀ j : Fin 1, (D.Hom (a j.succ) (a j.castSucc)).H) (z : (L.obj (a (Fin.last 1))).H) :
    stringTail L a x z =
      barGen D.cohomologyCategory L.cohomology.obj (a 0) (a 1) (x 0) z := rfl

/-- `stringTail` of length `2` is a nested two-arrow `barGen` generator. -/
theorem stringTail_two (L : D.LeftModule) (a : Fin 3 → D.Obj)
    (x : ∀ j : Fin 2, (D.Hom (a j.succ) (a j.castSucc)).H) (z : (L.obj (a (Fin.last 2))).H) :
    stringTail L a x z =
      barGen D.cohomologyCategory (barT L.cohomology 1) (a 0) (a 1) (x 0)
        (barGen D.cohomologyCategory L.cohomology.obj (a 1) (a 2) (x 1) z) := rfl

/-- Full two-sided object-string word in `(barLayer M.cohomology L.cohomology m).V`:
a right cap at `a 0`, `m` composable arrow classes along `a`, and a left cap at `a (Fin.last m)`. -/
def stringLayer (M : D.RightModule) (L : D.LeftModule) {m : ℕ}
    (a : Fin (m + 1) → D.Obj)
    (x : ∀ j : Fin m, (D.Hom (a j.succ) (a j.castSucc)).H) :
    (M.obj (a 0)).H →ₗ[K] (L.obj (a (Fin.last m))).H →ₗ[K]
      (barLayer M.cohomology L.cohomology m).V :=
  ((layerGen M.cohomology (barT L.cohomology m) (a 0)).flip.comp (stringTail L a x)).flip

/-- Evaluation of `stringLayer` on a pair of right and left cap classes. -/
@[simp] theorem stringLayer_apply (M : D.RightModule) (L : D.LeftModule) {m : ℕ}
    (a : Fin (m + 1) → D.Obj)
    (x : ∀ j : Fin m, (D.Hom (a j.succ) (a j.castSucc)).H)
    (μ : (M.obj (a 0)).H) (ζ : (L.obj (a (Fin.last m))).H) :
    stringLayer M L a x μ ζ =
      layerGen M.cohomology (barT L.cohomology m) (a 0) μ (stringTail L a x ζ) := rfl

/-- Linear maps out of a cohomology bar layer `(barLayer M.cohomology L.cohomology m).V` are
uniquely determined by pure two-sided object-string words `stringLayer`. -/
theorem stringLayer_ext (M : D.RightModule) (L : D.LeftModule) {m : ℕ}
    {U : Type} [AddCommGroup U] [Module K U]
    {f g : (barLayer M.cohomology L.cohomology m).V →ₗ[K] U}
    (h : ∀ (a : Fin (m + 1) → D.Obj) x μ ζ,
      f (stringLayer M L a x μ ζ) = g (stringLayer M L a x μ ζ)) : f = g := by
  refine layerW_ext fun c μ t => ?_
  have eq : f.comp (layerGen M.cohomology (barT L.cohomology m) c μ) =
      g.comp (layerGen M.cohomology (barT L.cohomology m) c μ) :=
    stringTail_ext L c fun b x ζ => h (Fin.cons c b) x μ ζ
  exact LinearMap.congr_fun eq t

/-- With the right cap, left cap, and all other arrows fixed, each arrow slot `j : Fin m`
contributes linearly to the two-sided object-string word `stringLayer`. -/
theorem exists_stringLayer_slot (M : D.RightModule) (L : D.LeftModule) {m : ℕ}
    (a : Fin (m + 1) → D.Obj)
    (x : ∀ j : Fin m, (D.Hom (a j.succ) (a j.castSucc)).H)
    (μ : (M.obj (a 0)).H) (ζ : (L.obj (a (Fin.last m))).H) (j : Fin m) :
    ∃ ℓ : (D.Hom (a j.succ) (a j.castSucc)).H →ₗ[K]
      (barLayer M.cohomology L.cohomology m).V,
      ∀ y, ℓ y = stringLayer M L a (Function.update x j y) μ ζ := by
  obtain ⟨ℓ, hℓ⟩ := exists_stringTail_slot L a x ζ j
  refine ⟨(layerGen M.cohomology (barT L.cohomology m) (a 0) μ).comp ℓ, fun y => ?_⟩
  exact congrArg (layerGen M.cohomology (barT L.cohomology m) (a 0) μ) (hℓ y)

/-- `barFace L.cohomology 0` on a length-1 `stringTail` evaluates to the cohomology action. -/
theorem barFace_zero_stringTail_one (L : D.LeftModule) (a : Fin 2 → D.Obj)
    (x : ∀ j : Fin 1, (D.Hom (a j.succ) (a j.castSucc)).H) (ζ : (L.obj (a (Fin.last 1))).H) :
    barFace L.cohomology 0 (a 0) (stringTail L a x ζ) =
      L.cohomology.actL (a 1) (a 0) (x 0) ζ :=
  barFaceZero_gen L.cohomology (a 0) (a 1) (x 0) ζ

/-- `barOuter M.cohomology L.cohomology 0` on a length-1 `stringLayer` equals the difference of
left and right cap actions on cohomology. -/
theorem barOuter_zero_stringLayer_one (M : D.RightModule) (L : D.LeftModule)
    (a : Fin 2 → D.Obj) (x : ∀ j : Fin 1, (D.Hom (a j.succ) (a j.castSucc)).H)
    (μ : (M.obj (a 0)).H) (ζ : (L.obj (a (Fin.last 1))).H) :
    barOuter M.cohomology L.cohomology 0 (stringLayer M L a x μ ζ) =
      layerGen M.cohomology L.cohomology.obj (a 0) ((M.obj (a 0)).cohomologySign μ)
          (L.cohomology.actL (a 1) (a 0) (x 0) ζ) -
        layerGen M.cohomology L.cohomology.obj (a 1)
          (M.cohomology.actR (a 1) (a 0) ((M.obj (a 0)).cohomologySign μ) (x 0)) ζ :=
  barOuter_zero_gen M.cohomology L.cohomology (a 0) (a 1) μ (x 0) ζ

/-- `barTCohomology` evaluates on a length-1 `stringTail` of closed representatives to the actual
bar-generator cohomology class. -/
theorem barTCohomology_stringTail_one (L : D.LeftModule) (a : Fin 2 → D.Obj)
    (f : (D.Hom (a 1) (a 0)).V) (hf : (D.Hom (a 1) (a 0)).d f = 0)
    (z : (L.obj (a 1)).V) (hz : (L.obj (a 1)).d z = 0) :
    barTCohomology L 1 (a 0)
        (stringTail L a
          (fun j => Fin.cases ((D.Hom (a 1) (a 0)).cls f hf) (fun i => Fin.elim0 i) j)
          ((L.obj (a 1)).cls z hz)) =
      (barT L 1 (a 0)).cls (barGen D L.obj (a 0) (a 1) f z) (by
        change (barStep D L.obj (a 0)).d _ = 0
        simp only [barStep_d_gen, hf, hz, map_zero, LinearMap.zero_apply, neg_zero, sub_zero]) :=
  barTCohomology_gen L 0 (a 0) (a 1) f hf z hz

/-- Bundled Section 2 package uniting `CohomologyBar`, `CohomologyBarFaces`, and
`BarStringCohomology`. -/
structure CohomologyBarStringPackage (D : DGCat K) (M : D.RightModule) (L : D.LeftModule) :
    Prop where
  /-- All internal differentials vanish on the cohomology-bar layers. -/
  cohomologyLayerDZero : ∀ n, (barLayer M.cohomology L.cohomology n).d = 0
  /-- Künneth equivalences intertwine cohomology-bar faces with `barPageOneD`. -/
  layerFaceIntertwine : ∀ n,
    (barLayerCohomology M L n).toLinearMap ∘ₗ barOuter M.cohomology L.cohomology n =
      barPageOneD M L n ∘ₗ (barLayerCohomology M L (n + 1)).toLinearMap
  /-- Every `barPageTwoToGradedPairing M L n` is injective. -/
  pageTwoInjective : ∀ n, Function.Injective (barPageTwoToGradedPairing M L n)
  /-- Full direct-sum identification of the second page with the graded pairing. -/
  pageTwoEquiv : Nonempty (DirectSum ℕ (barPageTwo M L) ≃ₗ[K]
    (barTensor M.cohomology L.cohomology).H)
  /-- Length projections and inclusions split the graded pairing cleanly. -/
  lengthRetract : ∀ n ξ, gradedBarHomologyProj M L n (gradedBarHomologyIncl M L n ξ) = ξ
  /-- Each arrow slot in a fixed object string `stringLayer` is linear. -/
  stringSlotLinear : ∀ (m : ℕ) (a : Fin (m + 1) → D.Obj)
    (x : ∀ j : Fin m, (D.Hom (a j.succ) (a j.castSucc)).H)
    (μ : (M.obj (a 0)).H) (ζ : (L.obj (a (Fin.last m))).H) (j : Fin m),
    ∃ ℓ : (D.Hom (a j.succ) (a j.castSucc)).H →ₗ[K]
      (barLayer M.cohomology L.cohomology m).V,
      ∀ y, ℓ y = stringLayer M L a (Function.update x j y) μ ζ

/-- Canonical construction of `CohomologyBarStringPackage` over a field `K`. -/
theorem build_cohomologyBarStringPackage (D : DGCat K) (M : D.RightModule) (L : D.LeftModule) :
    CohomologyBarStringPackage D M L where
  cohomologyLayerDZero := barLayer_cohomology_d M L
  layerFaceIntertwine := barLayerCohomology_faces M L
  pageTwoInjective := barPageTwoToGradedPairing_injective M L
  pageTwoEquiv := ⟨barPageTwoEquivGradedPairing M L⟩
  lengthRetract := gradedBarHomologyProj_comp_incl M L
  stringSlotLinear := fun _ a x μ ζ j => exists_stringLayer_slot M L a x μ ζ j

end CohomologyBarField

end Section2_CohomologyBarString

/-! ## Section 3 — Even-Degree Local Nilpotence, Filtered Scalar Lifts & Support Descent

Unifies `ExoticS4.Lib.Homological.DGCat.BarEvenNilpotence`,
`ExoticS4.Lib.Homological.DGCat.FirstPageSupport`,
`ExoticS4.Lib.Homological.DGCat.ScalarLift`, and
`ExoticS4.Lib.Homological.DGCat.GradedLiftSupport`.
-/

section Section3_NilpotenceScalarSupport

/-! ### 3.1 Even-degree operators, direct-sum powers, and local nilpotence (`BarEvenNilpotence`) -/

section EvenNilpotence

variable {k : Type} [CommRing k]

/-- Iterating `sumCohomology_lmap`: powers of a direct sum of even operators intertwine with
powers on the direct sum of cohomologies. -/
theorem sumCohomology_lmap_pow {ι : Type} {A : ι → GComplex k}
    {f : ∀ i, Module.End k (A i).V} (hf : ∀ i, f i ∈ evenEnds (A i))
    (n : ℕ) (ξ : ⨁ i, (A i).H) :
    GComplex.sumCohomology A ((DirectSum.lmap (fun i => evenMapH (f i) (hf i)) ^ n) ξ) =
      (evenMapH _ (GComplex.sum_lmap_mem_evenEnds hf) ^ n) (GComplex.sumCohomology A ξ) := by
  induction n with
  | zero =>
    simp
  | succ n ih =>
    rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp,
      GComplex.sumCohomology_lmap hf, ih]

/-- For a left-module operator `g`, `barMapV false M g` lies in the filtered endomorphism subring
`lengthEnd M L`. -/
theorem barMapV_mem_lengthEnd {C : DGCat k} (M : C.RightModule) {L : C.LeftModule}
    (g : ∀ c, Module.End k (L.obj c).V) :
    (barMapV false M g : Module.End k (barTensor M L).V) ∈ lengthEnd M L :=
  barMapV_preservesLength M g

/-- Evaluating `lengthEndTop M L n` on `barMapV false M g` recovers `mapLayer false M g n`. -/
theorem lengthEndTop_barMapV {C : DGCat k} (M : C.RightModule) {L : C.LeftModule}
    (g : ∀ c, Module.End k (L.obj c).V) (n : ℕ) :
    lengthEndTop M L n ⟨barMapV false M g, barMapV_mem_lengthEnd M g⟩ =
      mapLayer false M g n :=
  barTopLinear_barMapV M g n

/-- Over a field `K`, an even left-module operator commuting with the action induces a
chain-commuting endomorphism of `barTensor M L`. -/
theorem barMapV_comm_d {K : Type} [Field K] {C : DGCat K} (M : C.RightModule) {L : C.LeftModule}
    {g : ∀ c, Module.End K (L.obj c).V} (hg : ∀ c, g c ∈ evenEnds (L.obj c))
    (hact : ∀ a b (f : (C.Hom a b).V) (x : (L.obj a).V),
      g b (L.actL a b f x) = L.actL a b f (g a x)) (x : (barTensor M L).V) :
    barMapV false M g ((barTensor M L).d x) = (barTensor M L).d (barMapV false M g x) :=
  evenEnds_d (barMapV_mem_evenEnds M hg hact) x

/-- On each first length page, the map induced by `barMapV false M g` coincides with
`evenMapH (mapLayer false M g n)`. -/
theorem barPageOneMap_barMapV {K : Type} [Field K] {C : DGCat K} (M : C.RightModule)
    {L : C.LeftModule} {g : ∀ c, Module.End K (L.obj c).V}
    (hg : ∀ c, g c ∈ evenEnds (L.obj c))
    (hact : ∀ a b (f : (C.Hom a b).V) (x : (L.obj a).V),
      g b (L.actL a b f x) = L.actL a b f (g a x)) (n : ℕ) (ξ : (barLayer M L n).H) :
    barPageOneMap M L (barMapV false M g) (barMapV_preservesLength M g)
        (barMapV_comm_d M hg hact) n ξ =
      evenMapH _ (mapLayer_mem_evenEnds M hg n) ξ := by
  obtain ⟨x, hx, rfl⟩ := (barLayer M L n).exists_cls ξ
  change (barLayer M L n).cls (barTopLinear M L (barMapV false M g) n x) _ =
    (barLayer M L n).cls (mapLayer false M g n x) _
  exact GComplex.cls_congr _ _ _ (LinearMap.congr_fun (barTopLinear_barMapV M g n) x)

/-- Cross-leaf bridge (`BarEvenNilpotence` → `ScalarLift`): an exterior scalar `r : R` whose action
on total cohomology and on every layer cohomology is realized by `barMapV false M g` of an even
module operator `g` automatically lies in `liftableScalars M L R`. -/
theorem mem_liftableScalars_of_barMapV {K : Type} [Field K] {C : DGCat K}
    (M : C.RightModule) {L : C.LeftModule} (R : Type) [CommRing R]
    [Module R (barTensor M L).H] [∀ n, Module R (barLayer M L n).H]
    {g : ∀ c, Module.End K (L.obj c).V} (hg : ∀ c, g c ∈ evenEnds (L.obj c))
    (hact : ∀ a b (f : (C.Hom a b).V) (x : (L.obj a).V),
      g b (L.actL a b f x) = L.actL a b f (g a x))
    (r : R)
    (hTotal : ∀ ξ, evenMapH _ (barMapV_mem_evenEnds M hg hact) ξ = r • ξ)
    (hLayer : ∀ n ξ, evenMapH _ (mapLayer_mem_evenEnds M hg n) ξ = r • ξ) :
    r ∈ liftableScalars M L R := by
  refine (mem_liftableScalars_iff M L R r).mpr
    ⟨barMapV false M g, barMapV_preservesLength M g, barMapV_comm_d M hg hact, ?_, ?_⟩
  · intro ξ
    rw [← evenMapH_eq_mapTotalH (barMapV_mem_evenEnds M hg hact) ξ]
    exact hTotal ξ
  · intro n ξ
    rw [barPageOneMap_barMapV M hg hact n ξ]
    exact hLayer n ξ

/-- Helper: if a linear endomorphism `T` acts as scalar multiplication by `r : R`, then `T ^ n`
acts as scalar multiplication by `r ^ n`. -/
theorem pow_apply_eq_smul_pow {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (T : M →ₗ[R] M) (r : R) (hT : ∀ x, T x = r • x) (n : ℕ) (x : M) :
    (T ^ n) x = r ^ n • x := by
  induction n with
  | zero =>
    simp
  | succ n ih =>
    rw [pow_succ', pow_succ', mul_apply_eq_comp, ih, hT, smul_smul]

/-- Same power-scalar law for a `K`-linear endomorphism that acts as multiplication by `r : R`. -/
theorem pow_apply_eq_smul_pow' {K R M : Type*} [Field K] [CommRing R] [AddCommGroup M]
    [Module K M] [Module R M] (T : Module.End K M) (r : R) (hT : ∀ x, T x = r • x)
    (n : ℕ) (x : M) :
    (T ^ n) x = r ^ n • x := by
  induction n with
  | zero =>
    simp
  | succ n ih =>
    rw [pow_succ', pow_succ', mul_apply_eq_comp, ih, hT, smul_smul]

/-- Cross-leaf theorem (`BarEvenNilpotence` + `Module.support`): if a scalar `r : R` acts on
`(barTensor M L).H` through `barMapV false M g` of an even left-module operator `g` that is locally
nilpotent on every `(L.obj c).H`, then `r` belongs to every prime ideal in the support of
`(barTensor M L).H`. -/
theorem mem_prime_of_mem_bar_support_of_locallyNilpotent {K : Type} [Field K] {C : DGCat K}
    (M : C.RightModule) {L : C.LeftModule} {R : Type*} [CommRing R]
    [Module R (barTensor M L).H]
    {g : ∀ c, Module.End K (L.obj c).V} (hg : ∀ c, g c ∈ evenEnds (L.obj c))
    (hact : ∀ a b (f : (C.Hom a b).V) (x : (L.obj a).V),
      g b (L.actL a b f x) = L.actL a b f (g a x))
    (hln : ∀ c (ξ : (L.obj c).H), ∃ n : ℕ, (evenMapH (g c) (hg c) ^ n) ξ = 0)
    (r : R) (hr : ∀ ξ, evenMapH _ (barMapV_mem_evenEnds M hg hact) ξ = r • ξ)
    {p : PrimeSpectrum R} (hp : p ∈ Module.support R (barTensor M L).H) :
    r ∈ p.asIdeal := by
  by_contra hrp
  apply (Module.notMem_support_iff'.mpr ?_) hp
  intro ξ
  obtain ⟨n, hn⟩ := barMapV_locallyNilpotent M hg hact hln ξ
  rw [pow_apply_eq_smul_pow' _ r hr n ξ] at hn
  exact ⟨r ^ n, fun h => hrp (p.isPrime.mem_of_pow_mem n h), hn⟩

/-- Contrapositive support exclusion: if `r ∉ p.asIdeal` acts via `barMapV` of a locally nilpotent
even left-module operator, then `p ∉ Module.support R (barTensor M L).H`. -/
theorem notMem_bar_support_of_locallyNilpotent_notMem {K : Type} [Field K] {C : DGCat K}
    (M : C.RightModule) {L : C.LeftModule} {R : Type*} [CommRing R]
    [Module R (barTensor M L).H]
    {g : ∀ c, Module.End K (L.obj c).V} (hg : ∀ c, g c ∈ evenEnds (L.obj c))
    (hact : ∀ a b (f : (C.Hom a b).V) (x : (L.obj a).V),
      g b (L.actL a b f x) = L.actL a b f (g a x))
    (hln : ∀ c (ξ : (L.obj c).H), ∃ n : ℕ, (evenMapH (g c) (hg c) ^ n) ξ = 0)
    (r : R) (hr : ∀ ξ, evenMapH _ (barMapV_mem_evenEnds M hg hact) ξ = r • ξ)
    {p : PrimeSpectrum R} (hrp : r ∉ p.asIdeal) :
    p ∉ Module.support R (barTensor M L).H :=
  fun hp => hrp (mem_prime_of_mem_bar_support_of_locallyNilpotent M hg hact hln r hr hp)

end EvenNilpotence

/-! ### 3.2 Filtered scalar lifts, generator extension & joint support descent
(`FirstPageSupport`, `ScalarLift`, `GradedLiftSupport`, `CohomologyBarFaces`) -/

section ScalarLiftSupport

variable {k : Type} [CommRing k] {C : DGCat k} (M : C.RightModule) (L : C.LeftModule)

/-- Membership in `GComplex.scalarChainGraph` records differential commutation and induced scalar
action on total cohomology. -/
theorem mem_scalarChainGraph_iff {R : Type} [CommRing R] (X : GComplex k) [Module R X.H]
    (r : R) (f : Module.End k X.V) :
    (r, f) ∈ GComplex.scalarChainGraph (R := R) X ↔
      ∃ hc : ∀ x, f (X.d x) = X.d (f x), ∀ ξ, GComplex.mapTotalH f hc ξ = r • ξ :=
  Iff.rfl

/-- Membership in `lengthEnd M L` is equivalent to `PreservesLengthLinear M L`. -/
theorem mem_lengthEnd_iff (f : Module.End k (barTensor M L).V) :
    f ∈ lengthEnd M L ↔ PreservesLengthLinear M L f :=
  Iff.rfl

/-- `lengthEndTop M L n` preserves powers of filtered endomorphisms. -/
theorem lengthEndTop_pow (n m : ℕ) (f : lengthEnd M L) :
    lengthEndTop M L n (f ^ m) = (lengthEndTop M L n f) ^ m :=
  map_pow (lengthEndTop M L n) f m

/-- `liftableScalars M L R` is closed under ring operations and powers. -/
theorem liftableScalars_ring_closure (R : Type) [CommRing R]
    [Module R (barTensor M L).H] [∀ n, Module R (barLayer M L n).H] :
    ((0 : R) ∈ liftableScalars M L R) ∧
    ((1 : R) ∈ liftableScalars M L R) ∧
    (∀ r s, r ∈ liftableScalars M L R → s ∈ liftableScalars M L R →
      r + s ∈ liftableScalars M L R) ∧
    (∀ r s, r ∈ liftableScalars M L R → s ∈ liftableScalars M L R →
      r * s ∈ liftableScalars M L R) ∧
    (∀ (r : R) (n : ℕ), r ∈ liftableScalars M L R → r ^ n ∈ liftableScalars M L R) :=
  ⟨(liftableScalars M L R).zero_mem,
   (liftableScalars M L R).one_mem,
   fun _ _ hr hs => (liftableScalars M L R).add_mem hr hs,
   fun _ _ hr hs => (liftableScalars M L R).mul_mem hr hs,
   fun _ n hr => (liftableScalars M L R).pow_mem hr n⟩

/-- First-page support descent directly from `∀ r, r ∈ liftableScalars M L R` without manually
extracting the family of lifts. -/
theorem exists_firstPage_of_liftableScalars {R : Type} [CommRing R]
    [Module R (barTensor M L).H] [∀ n, Module R (barLayer M L n).H]
    (lifts : ∀ r : R, r ∈ liftableScalars M L R)
    (p : PrimeSpectrum R) (hp : p ∈ Module.support R (barTensor M L).H) :
    ∃ n, p ∈ Module.support R (barLayer M L n).H := by
  choose f hlen hc ht hpage using fun r => (mem_liftableScalars_iff M L R r).mp (lifts r)
  exact exists_firstPage_of_mem_bar_support M L p hp f hlen hc ht hpage

/-- Contrapositive first-page support exclusion: if `p` supports no first length page, then `p`
does not support the total bar. -/
theorem notMem_bar_support_of_no_firstPage {R : Type} [CommRing R]
    [Module R (barTensor M L).H] [∀ n, Module R (barLayer M L n).H]
    (lifts : ∀ r : R, r ∈ liftableScalars M L R)
    (p : PrimeSpectrum R) (h : ∀ n, p ∉ Module.support R (barLayer M L n).H) :
    p ∉ Module.support R (barTensor M L).H := fun hp => by
  obtain ⟨n, hn⟩ := exists_firstPage_of_liftableScalars M L lifts p hp
  exact h n hn

/-- Generator-driven first-page support descent (`ScalarLift` + `FirstPageSupport`). -/
theorem exists_firstPage_of_adjoin_liftable {R : Type} [CommRing R]
    [Module R (barTensor M L).H] [∀ n, Module R (barLayer M L n).H]
    [Algebra k R] [IsScalarTower k R (barTensor M L).H]
    [∀ n, IsScalarTower k R (barLayer M L n).H]
    (s : Set R) (hgen : Algebra.adjoin k s = ⊤) (hs : s ⊆ liftableScalars M L R)
    (p : PrimeSpectrum R) (hp : p ∈ Module.support R (barTensor M L).H) :
    ∃ n, p ∈ Module.support R (barLayer M L n).H :=
  exists_firstPage_of_liftableScalars M L (all_liftableScalars_of_adjoin M L R s hgen hs) p hp

end ScalarLiftSupport

section GradedLiftField

variable {K : Type} [Field K] {D : DGCat K} (M : D.RightModule) (L : D.LeftModule)
  {R : Type} [CommRing R] [Module R (barTensor M L).H] [∀ n, Module R (barLayer M L n).H]
  [Module R (barTensor M.cohomology L.cohomology).H]

/-- Generator-based extension of `GradedCycleScalar` directly from generator-level liftability
(`ScalarLift` + `GradedLiftSupport`). -/
theorem gradedCycleScalar_of_adjoin_lifts [Algebra K R]
    [IsScalarTower K R (barTensor M L).H]
    [∀ n, IsScalarTower K R (barLayer M L n).H]
    [IsScalarTower K R (barTensor M.cohomology L.cohomology).H]
    (s : Set R) (hgen : Algebra.adjoin K s = ⊤)
    (hlifts : s ⊆ liftableScalars M L R)
    (hgraded : ∀ r ∈ s, GradedCycleScalar M L r) (r : R) :
    GradedCycleScalar M L r :=
  gradedCycleScalar_of_adjoin M L s hgen
    (all_liftableScalars_of_adjoin M L R s hgen hlifts) hgraded r

/-- Under generator-lift hypotheses, `GradedCycleScalar` holds for all ring expressions built from
`0`, `1`, ground scalars, sums, negations, products, and powers. -/
theorem gradedCycleScalar_ring_closure [Algebra K R]
    [IsScalarTower K R (barTensor M L).H]
    [∀ n, IsScalarTower K R (barLayer M L n).H]
    [IsScalarTower K R (barTensor M.cohomology L.cohomology).H]
    (s : Set R) (hgen : Algebra.adjoin K s = ⊤)
    (hlifts : s ⊆ liftableScalars M L R)
    (hgraded : ∀ r ∈ s, GradedCycleScalar M L r) :
    GradedCycleScalar M L (0 : R) ∧
    GradedCycleScalar M L (1 : R) ∧
    (∀ c : K, GradedCycleScalar M L (algebraMap K R c)) ∧
    (∀ r₁ r₂ : R, GradedCycleScalar M L (r₁ + r₂)) ∧
    (∀ r₁ : R, GradedCycleScalar M L (-r₁)) ∧
    (∀ r₁ r₂ : R, GradedCycleScalar M L (r₁ * r₂)) ∧
    (∀ (r₁ : R) (n : ℕ), GradedCycleScalar M L (r₁ ^ n)) :=
  have hall := gradedCycleScalar_of_adjoin_lifts M L s hgen hlifts hgraded
  ⟨hall 0, hall 1, fun c => hall (algebraMap K R c), fun r₁ r₂ => hall (r₁ + r₂),
   fun r₁ => hall (-r₁), fun r₁ r₂ => hall (r₁ * r₂), fun r₁ n => hall (r₁ ^ n)⟩

/-- **Generator-based joint support descent** (`ScalarLift` + `GradedLiftSupport` +
`FirstPageSupport` + `CohomologyBarFaces`): if a generating set `s` of the `K`-algebra `R` admits
filtered lifts and satisfies `GradedCycleScalar`, then every prime supporting `(barTensor M L).H`
simultaneously supports some first length page `(barLayer M L n).H` AND the total graded pairing
`(barTensor M.cohomology L.cohomology).H`. -/
theorem firstPage_and_gradedPairing_of_adjoin [Algebra K R]
    [IsScalarTower K R (barTensor M L).H]
    [∀ n, IsScalarTower K R (barLayer M L n).H]
    [IsScalarTower K R (barTensor M.cohomology L.cohomology).H]
    (s : Set R) (hgen : Algebra.adjoin K s = ⊤)
    (hlifts : s ⊆ liftableScalars M L R)
    (hgraded : ∀ r ∈ s, GradedCycleScalar M L r)
    (p : PrimeSpectrum R) (hp : p ∈ Module.support R (barTensor M L).H) :
    (∃ n, p ∈ Module.support R (barLayer M L n).H) ∧
      p ∈ Module.support R (barTensor M.cohomology L.cohomology).H := by
  have hall : ∀ r : R, r ∈ liftableScalars M L R :=
    all_liftableScalars_of_adjoin M L R s hgen hlifts
  have hgr : ∀ r : R, GradedCycleScalar M L r :=
    gradedCycleScalar_of_adjoin M L s hgen hall hgraded
  exact firstPage_and_gradedPairing_of_liftableScalars M L hall hgr p hp

/-- **Cross-leaf vanishing criterion** (`CohomologyBarFaces` + `ScalarLift` + `GradedLiftSupport`):
if every second-page length summand `barPageTwo M L n` is trivial (subsingleton), then the graded
pairing has empty `R`-support; hence under generator-lift hypotheses, `(barTensor M L).H` has
empty `R`-support as well. -/
theorem notMem_bar_support_of_pageTwo_subsingleton [Algebra K R]
    [IsScalarTower K R (barTensor M L).H]
    [∀ n, IsScalarTower K R (barLayer M L n).H]
    [IsScalarTower K R (barTensor M.cohomology L.cohomology).H]
    (s : Set R) (hgen : Algebra.adjoin K s = ⊤)
    (hlifts : s ⊆ liftableScalars M L R)
    (hgraded : ∀ r ∈ s, GradedCycleScalar M L r)
    (hP : ∀ n, Subsingleton (barPageTwo M L n))
    (p : PrimeSpectrum R) :
    p ∉ Module.support R (barTensor M L).H := by
  intro hp
  have hG := (firstPage_and_gradedPairing_of_adjoin M L s hgen hlifts hgraded p hp).2
  have hsub : Subsingleton (barTensor M.cohomology L.cohomology).H :=
    (gradedPairing_subsingleton_iff_pageTwo M L).mpr hP
  refine (Module.notMem_support_iff'.mpr fun ξ => ?_) hG
  exact ⟨1, p.isPrime.one_notMem, Subsingleton.elim _ _⟩

/-- Bundled Section 3 package uniting `BarEvenNilpotence`, `FirstPageSupport`, `ScalarLift`, and
`GradedLiftSupport` for an exterior `K`-algebra `R` generated by `s` and an even module operator
`g` on `L`. -/
structure NilpotenceScalarSupportPackage (D : DGCat K) (M : D.RightModule) (L : D.LeftModule)
    (R : Type) [CommRing R] [Algebra K R]
    [Module R (barTensor M L).H] [∀ n, Module R (barLayer M L n).H]
    [Module R (barTensor M.cohomology L.cohomology).H]
    (s : Set R) (g : ∀ c, Module.End K (L.obj c).V)
    (hg : ∀ c, g c ∈ evenEnds (L.obj c))
    (hact : ∀ a b (f : (D.Hom a b).V) (x : (L.obj a).V),
      g b (L.actL a b f x) = L.actL a b f (g a x)) : Prop where
  /-- Every scalar in `R` admits a filtered chain lift. -/
  allLiftable : ∀ r : R, r ∈ liftableScalars M L R
  /-- Every scalar in `R` satisfies `GradedCycleScalar`. -/
  allGradedCycle : ∀ r : R, GradedCycleScalar M L r
  /-- Every prime supporting the total bar supports both a first length page and the graded
  cohomology pairing. -/
  jointSupportDescent : ∀ p ∈ Module.support R (barTensor M L).H,
    (∃ n, p ∈ Module.support R (barLayer M L n).H) ∧
      p ∈ Module.support R (barTensor M.cohomology L.cohomology).H
  /-- Local nilpotence of `g` on every `(L.obj c).H` descends to every layer and to `barTensor`. -/
  nilpotenceDescent :
    (∀ c (ξ : (L.obj c).H), ∃ n : ℕ, (evenMapH (g c) (hg c) ^ n) ξ = 0) →
      (∀ n (ξ : (barLayer M L n).H),
        ∃ j : ℕ, (evenMapH _ (mapLayer_mem_evenEnds M hg n) ^ j) ξ = 0) ∧
      (∀ ξ : (barTensor M L).H,
        ∃ j : ℕ, (evenMapH _ (barMapV_mem_evenEnds M hg hact) ^ j) ξ = 0)
  /-- If `r : R` acts through `barMapV` of a locally nilpotent `g`, then `r` lies in every prime
  in `Module.support R (barTensor M L).H`. -/
  nilpotentScalarInSupport :
    (∀ c (ξ : (L.obj c).H), ∃ n : ℕ, (evenMapH (g c) (hg c) ^ n) ξ = 0) →
      ∀ (r : R), (∀ ξ, evenMapH _ (barMapV_mem_evenEnds M hg hact) ξ = r • ξ) →
        ∀ p ∈ Module.support R (barTensor M L).H, r ∈ p.asIdeal
  /-- Triviality of all second-page summands forces empty `R`-support on `(barTensor M L).H`. -/
  pageTwoTrivialKillsSupport :
    (∀ n, Subsingleton (barPageTwo M L n)) → ∀ p, p ∉ Module.support R (barTensor M L).H

/-- Canonical construction of `NilpotenceScalarSupportPackage` from a generating set `s` of
liftable graded-cycle scalars. -/
theorem build_nilpotenceScalarSupportPackage (D : DGCat K) (M : D.RightModule) (L : D.LeftModule)
    (R : Type) [CommRing R] [Algebra K R]
    [Module R (barTensor M L).H] [∀ n, Module R (barLayer M L n).H]
    [Module R (barTensor M.cohomology L.cohomology).H]
    [IsScalarTower K R (barTensor M L).H]
    [∀ n, IsScalarTower K R (barLayer M L n).H]
    [IsScalarTower K R (barTensor M.cohomology L.cohomology).H]
    (s : Set R) (hgen : Algebra.adjoin K s = ⊤)
    (hlifts : s ⊆ liftableScalars M L R)
    (hgraded : ∀ r ∈ s, GradedCycleScalar M L r)
    (g : ∀ c, Module.End K (L.obj c).V)
    (hg : ∀ c, g c ∈ evenEnds (L.obj c))
    (hact : ∀ a b (f : (D.Hom a b).V) (x : (L.obj a).V),
      g b (L.actL a b f x) = L.actL a b f (g a x)) :
    NilpotenceScalarSupportPackage D M L R s g hg hact where
  allLiftable := all_liftableScalars_of_adjoin M L R s hgen hlifts
  allGradedCycle := gradedCycleScalar_of_adjoin M L s hgen
    (all_liftableScalars_of_adjoin M L R s hgen hlifts) hgraded
  jointSupportDescent := fun p hp =>
    firstPage_and_gradedPairing_of_adjoin M L s hgen hlifts hgraded p hp
  nilpotenceDescent := fun hln =>
    ⟨fun n => mapLayer_locallyNilpotent M hg hln n,
     barMapV_locallyNilpotent M hg hact hln⟩
  nilpotentScalarInSupport := fun hln r hr _ hp =>
    mem_prime_of_mem_bar_support_of_locallyNilpotent M hg hact hln r hr hp
  pageTwoTrivialKillsSupport := fun hP p =>
    notMem_bar_support_of_pageTwo_subsingleton M L s hgen hlifts hgraded hP p

end GradedLiftField

end Section3_NilpotenceScalarSupport

/-! ## Section 4 — Marked Coefficient Reduction, Collar Translation, Color Hom Roofs,
Cut-Color Reduction & Independent Bank Placement

Unifies `ExoticS4.Lib.Homological.DGCat.MarkedCoefficientReduction`,
`ExoticS4.Lib.Homological.DGCat.MarkedTranslation`,
`ExoticS4.Lib.Homological.DGCat.ColorHomRoof`,
`ExoticS4.Lib.Homological.DGCat.CutColorReduction`, and
`ExoticS4.Lib.Homological.DGCat.ColorBankPlacement`.
-/

section Section4_MarkedColorRoofPlacement

/-! ### 4.1 Marked split-Hom coefficient reduction (`MarkedCoefficientReduction`) -/

section MarkedCoeffReduction

variable {k : Type} [CommRing k] (A : GComplex k)

/-- `coefficientD` sends the zero sequence to zero. -/
theorem coefficientD_zero (n : ℕ) : A.coefficientD 0 n = 0 := by
  simp [GComplex.coefficientD]

/-- `coefficientD` is additive in the sequence argument. -/
theorem coefficientD_add (x y : ℕ → A.dualNumbers.V) (n : ℕ) :
    A.coefficientD (x + y) n = A.coefficientD x n + A.coefficientD y n := by
  ext <;> simp [GComplex.coefficientD, smul_add, add_assoc, add_left_comm]

/-- `coefficientD` is `k`-homogeneous in the sequence argument. -/
theorem coefficientD_smul (r : k) (x : ℕ → A.dualNumbers.V) (n : ℕ) :
    A.coefficientD (r • x) n = r • A.coefficientD x n := by
  refine Prod.ext ?_ ?_
  · simp only [GComplex.coefficientD, Pi.smul_apply, Prod.smul_fst, map_smul]
    exact smul_comm ((-1 : k) ^ n) r (A.d (x n).1)
  · simp only [GComplex.coefficientD, Pi.smul_apply, Prod.smul_fst, Prod.smul_snd,
      map_smul, smul_add]
    rw [smul_comm ((-1 : k) ^ n) r]

/-- `coefficientH` sends the zero sequence to zero. -/
theorem coefficientH_zero (n : ℕ) : A.coefficientH 0 n = 0 := by
  cases n <;> simp [GComplex.coefficientH]

/-- `coefficientH` is additive in the sequence argument. -/
theorem coefficientH_add (x y : ℕ → A.dualNumbers.V) (n : ℕ) :
    A.coefficientH (x + y) n = A.coefficientH x n + A.coefficientH y n := by
  cases n <;> simp [GComplex.coefficientH]

/-- `coefficientH` squares to zero identically (side condition of the deformation retraction). -/
theorem coefficientH_sq (x : ℕ → A.dualNumbers.V) (n : ℕ) :
    A.coefficientH (A.coefficientH x) n = 0 := by
  rcases n with _ | _ | n <;> simp [GComplex.coefficientH]

/-- `coefficientH` annihilates the image of `coefficientSection`. -/
theorem coefficientH_coefficientSection (v : A.V) (n : ℕ) :
    A.coefficientH (A.coefficientSection v) n = 0 := by
  rcases n with _ | _ | n <;> simp [GComplex.coefficientH, GComplex.coefficientSection]

/-- `coefficientSection` is additive. -/
theorem coefficientSection_add (u v : A.V) (n : ℕ) :
    A.coefficientSection (u + v) n = A.coefficientSection u n + A.coefficientSection v n := by
  cases n <;> simp [GComplex.coefficientSection]

/-- Augmentation left-inverts `coefficientSection`. -/
theorem coefficientSection_aug (v : A.V) : (A.coefficientSection v 0).1 = v := rfl

/-- Every `coefficientD`-cycle `x` has closed augmentation `(x 0).1` and differs from
`coefficientSection (x 0).1` by the explicit `coefficientD`-boundary of `coefficientH x`. -/
theorem coefficientD_cycle_homologous_section {x : ℕ → A.dualNumbers.V}
    (hx : ∀ n, A.coefficientD x n = 0) :
    A.d (x 0).1 = 0 ∧
      ∀ n, x n = A.coefficientD (A.coefficientH x) n + A.coefficientSection (x 0).1 n := by
  refine ⟨?_, ?_⟩
  · rw [← (A.coefficient_augmentation x 0 0).1, hx 0]
    rfl
  · intro n
    have hcon := A.coefficient_contraction x n
    have hH0 : A.coefficientH (A.coefficientD x) n = 0 := by
      cases n with
      | zero => rfl
      | succ n =>
        change ((A.coefficientD x n).2, 0) = 0
        rw [hx n]
        rfl
    rw [hH0, add_zero] at hcon
    exact hcon.symm

/-- **Finite-support homology reduction of the marked split Hom** (`MarkedCoefficientReduction`):
a finitely supported `coefficientD`-cycle `x` is a `coefficientD`-boundary of a finitely supported
sequence if and only if its augmentation `(x 0).1` is a coboundary in `A`. -/
theorem coefficientD_cycle_bounds_iff {x : ℕ → A.dualNumbers.V} {N : ℕ}
    (hsupp : ∀ n ≥ N, x n = 0) (hx : ∀ n, A.coefficientD x n = 0) :
    (∃ u : A.V, A.d u = (x 0).1) ↔
      ∃ y : ℕ → A.dualNumbers.V,
        (∀ n ≥ N + 1, y n = 0) ∧ ∀ n, A.coefficientD y n = x n := by
  constructor
  · rintro ⟨u, hu⟩
    refine ⟨A.coefficientH x + A.coefficientSection u, ?_, ?_⟩
    · intro n hn
      rcases n with _ | m
      · omega
      · have hm : N ≤ m := by omega
        have hH : A.coefficientH x (m + 1) = 0 := (A.coefficient_support hsupp m hm).2
        change A.coefficientH x (m + 1) + A.coefficientSection u (m + 1) = 0
        rw [hH]
        simp [GComplex.coefficientSection]
    · intro n
      rw [coefficientD_add A, (A.coefficient_augmentation x u n).2, hu]
      exact ((coefficientD_cycle_homologous_section A hx).2 n).symm
  · rintro ⟨y, _, hy⟩
    refine ⟨(y 0).1, ?_⟩
    rw [← (A.coefficient_augmentation y 0 0).1, hy 0]

end MarkedCoeffReduction

/-! ### 4.2 Collar derivations, invertible shifts, and placements (`MarkedTranslation`) -/

section MarkedTranslationSection

variable {k : Type} [CommRing k] {C D : DGCat k}

/-- The zero Hom-derivation on a dg category `C`. -/
def homDerivationZero (C : DGCat k) : HomDerivation C where
  deriv a b :=
    { f := 0
      comm := by simp
      deg_le := fun _ _ _ _ => zero_mem _ }
  unit _ := rfl
  leibniz a b c f g := by
    change 0 = C.compL a b c g 0 + C.compL a b c 0 f
    simp

/-- Sum of two Hom-derivations on `C`. -/
def homDerivationAdd (δ₁ δ₂ : HomDerivation C) : HomDerivation C where
  deriv a b := (δ₁.deriv a b).add (δ₂.deriv a b)
  unit a := by
    change (δ₁.deriv a a).f (C.id a) + (δ₂.deriv a a).f (C.id a) = 0
    rw [δ₁.unit, δ₂.unit, add_zero]
  leibniz a b c f g := by
    change (δ₁.deriv a c).f (C.compL a b c g f) + (δ₂.deriv a c).f (C.compL a b c g f) =
      C.compL a b c g ((δ₁.deriv a b).f f + (δ₂.deriv a b).f f) +
        C.compL a b c ((δ₁.deriv b c).f g + (δ₂.deriv b c).f g) f
    rw [δ₁.leibniz, δ₂.leibniz, map_add, LinearMap.map_add₂]
    abel

/-- Scalar multiple of a Hom-derivation on `C`. -/
def homDerivationSmul (r : k) (δ : HomDerivation C) : HomDerivation C where
  deriv a b :=
    { f := r • (δ.deriv a b).f
      comm := by
        ext x
        change r • (δ.deriv a b).f ((C.Hom a b).d x) = (C.Hom a b).d (r • (δ.deriv a b).f x)
        rw [map_smul, (δ.deriv a b).comm_apply]
      deg_le := fun h q x hx => Submodule.smul_mem _ r ((δ.deriv a b).deg_le h q hx) }
  unit a := by
    change r • (δ.deriv a a).f (C.id a) = 0
    rw [δ.unit, smul_zero]
  leibniz a b c f g := by
    change r • (δ.deriv a c).f (C.compL a b c g f) =
      C.compL a b c g (r • (δ.deriv a b).f f) + C.compL a b c (r • (δ.deriv b c).f g) f
    rw [δ.leibniz, smul_add, map_smul, LinearMap.map_smul₂]

/-- `shiftHom 0` is the identity chain map. -/
theorem shiftHom_zero_apply (δ : HomDerivation C) (a b : C.Obj)
    (x : (C.Hom a b).dualNumbers.V) :
    (δ.shiftHom 0 a b).f x = x := by
  rw [HomDerivation.shiftHom_apply]
  exact Prod.ext rfl (by simp)

/-- Composing two coordinate shifts adds their parameters. -/
theorem shiftHom_comp_apply (δ : HomDerivation C) (r₁ r₂ : k) (a b : C.Obj)
    (x : (C.Hom a b).dualNumbers.V) :
    (δ.shiftHom r₂ a b).f ((δ.shiftHom r₁ a b).f x) = (δ.shiftHom (r₁ + r₂) a b).f x := by
  rw [HomDerivation.shiftHom_apply, HomDerivation.shiftHom_apply, HomDerivation.shiftHom_apply]
  exact Prod.ext rfl (by rw [add_smul, add_assoc])

/-- Opposite parameters give strict chain inverses for `shiftHom`. -/
theorem shiftHom_inv_apply (δ : HomDerivation C) (r : k) (a b : C.Obj)
    (x : (C.Hom a b).dualNumbers.V) :
    (δ.shiftHom (-r) a b).f ((δ.shiftHom r a b).f x) = x ∧
      (δ.shiftHom r a b).f ((δ.shiftHom (-r) a b).f x) = x := by
  constructor
  · rw [shiftHom_comp_apply, add_neg_cancel, shiftHom_zero_apply]
  · rw [shiftHom_comp_apply, neg_add_cancel, shiftHom_zero_apply]

/-- Every coordinate shift `δ.shiftHom r a b` is a quasi-isomorphism (in fact a chain
isomorphism). -/
theorem shiftHom_quasiIso (δ : HomDerivation C) (r : k) (a b : C.Obj) :
    (δ.shiftHom r a b).QuasiIso :=
  (quasiIso_of_chain_inv
    (fun y => (shiftHom_inv_apply δ r a b y).2)
    (fun x => (shiftHom_inv_apply δ r a b x).1)).1

/-- Functorial composition law for `HomDerivation.shift`. -/
theorem shift_comp_eq (δ : HomDerivation C) (r₁ r₂ : k) :
    (δ.shift r₁).comp (δ.shift r₂) = δ.shift (r₁ + r₂) :=
  Eq.mpr (DGFunctor.mk.injEq _ _ _ _ _ _ _ _)
    ⟨rfl, heq_of_eq (funext fun a => funext fun b =>
      GComplex.Hom.ext (LinearMap.ext fun x => shiftHom_comp_apply δ r₁ r₂ a b x))⟩

/-- `δ.shift 0` is the identity dg functor on `C.dualNumbers`. -/
theorem shift_zero_eq_id (δ : HomDerivation C) :
    δ.shift 0 = DGFunctor.id C.dualNumbers :=
  Eq.mpr (DGFunctor.mk.injEq _ _ _ _ _ _ _ _)
    ⟨rfl, heq_of_eq (funext fun a => funext fun b =>
      GComplex.Hom.ext (LinearMap.ext fun x => shiftHom_zero_apply δ a b x))⟩

/-- Cross-leaf theorem (`MarkedTranslation` + `MarkedCoefficientReduction`): any collar coordinate
shift `δ.shiftHom r a b` commutes rowwise with `coefficientD`. -/
theorem shiftHom_coefficientD (δ : HomDerivation C) (r : k) (a b : C.Obj)
    (x : ℕ → (C.Hom a b).dualNumbers.V) (n : ℕ) :
    (δ.shiftHom r a b).f ((C.Hom a b).coefficientD x n) =
      (C.Hom a b).coefficientD (fun j => (δ.shiftHom r a b).f (x j)) n := by
  rw [HomDerivation.shiftHom_apply]
  refine Prod.ext rfl ?_
  change (-1 : k) ^ n • (C.Hom a b).d (x n).2 + (x (n + 1)).1 +
      r • (δ.deriv a b).f ((-1 : k) ^ n • (C.Hom a b).d (x n).1) =
    (-1 : k) ^ n • (C.Hom a b).d ((x n).2 + r • (δ.deriv a b).f (x n).1) + (x (n + 1)).1
  rw [map_smul, map_add, map_smul, smul_add, (δ.deriv a b).comm_apply,
    smul_comm ((-1 : k) ^ n) r]
  abel

/-- Every component of `δ.rightBank ε F d` is a quasi-isomorphism. -/
theorem rightBank_quasiIso (δ : HomDerivation C) (ε : HomDerivation D)
    (F : DGFunctor C D) (d : D.Obj) (a : C.Obj) :
    ((δ.rightBank ε F d).app a).QuasiIso :=
  shiftHom_quasiIso ε 1 (F.obj a) d

/-- Every component of `δ.leftBank ε F d` is a quasi-isomorphism. -/
theorem leftBank_quasiIso (δ : HomDerivation C) (ε : HomDerivation D)
    (F : DGFunctor C D) (d : D.Obj) (a : C.Obj) :
    ((δ.leftBank ε F d).app a).QuasiIso :=
  shiftHom_quasiIso ε 1 d (F.obj a)

/-- `collarBar` preserves the bar-length filtration (`BarFaces` + `MarkedTranslation` +
`ScalarLift`). -/
theorem collarBar_preservesLength {B : DGCat k} (δ : HomDerivation C) (ε : HomDerivation D)
    (ζ : HomDerivation B) (F : DGFunctor C D) (G : DGFunctor C B) (d : D.Obj) (b : B.Obj)
    (n : ℕ) (x : (barTensor (F.dualNumbers.restrictRight (D.dualNumbers.coyoneda d))
      (G.dualNumbers.restrictLeft (B.dualNumbers.yoneda b))).V)
    (hx : x ∈ barLength _ _ n) :
    (δ.collarBar ε F ζ G d b).f x ∈ barLength _ _ n := by
  refine barLength_le _ _ n ((barLength _ _ n).comap (δ.collarBar ε F ζ G d b).f)
    (fun s hs y => ?_) hx
  rw [Submodule.mem_comap]
  change ((δ.shift 1).pushBarTensor (δ.rightBank ε F d) (δ.leftBank ζ G b)).f
    (barLayerIncl _ _ s y) ∈ _
  rw [DGFunctor.pushBarTensor_incl]
  exact barLayerIncl_mem_length _ _ hs _

/-- Constant extension of coefficients preserves multiplicative composition of cohomology
classes. -/
theorem constantClass_comp (C : DGCat k) (a : C.Obj) (p q : (C.Hom a a).H) :
    (C.dualNumbers.comp a a a).mapH₂ (constantClass C a p) (constantClass C a q) =
      constantClass C a ((C.comp a a a).mapH₂ p q) :=
  (C.dualNumbersIncl.mapH_compL a a a p q).symm

/-- Constant extension sends the reduced identity class to the dual-number identity class. -/
theorem constantClass_id (C : DGCat k) (a : C.Obj) :
    constantClass C a ((C.Hom a a).cls (C.id a) (C.id_closed a)) =
      (C.dualNumbers.Hom a a).cls (C.dualNumbers.id a) (C.dualNumbers.id_closed a) := by
  rw [constantClass, GComplex.Hom.mapH_cls]
  exact GComplex.cls_congr _ _ _ (C.dualNumbersIncl.map_id a)

end MarkedTranslationSection

/-! ### 4.3 Common-color Hom roofs (`ColorHomRoof`) -/

section ColorHomRoofSection

set_option backward.isDefEq.respectTransparency false

variable {k : Type} [CommRing k] {C D U V : DGCat k}

/-- `ColorHomMarking.arrow` for the identity functor `DGFunctor.id C` is the identity map on
ambient cohomology. -/
theorem colorHomMarking_arrow_id (I : ColorHomMarking C U) (a b : C.Obj)
    (x : (U.Hom (I.incl.obj a) (I.incl.obj b)).H) :
    I.arrow I (DGFunctor.id C) a b x = x := by
  obtain ⟨y, rfl⟩ := (I.hom_equiv a b).2 x
  rw [I.arrow_image]
  exact GComplex.Hom.mapH_congr (fun _ => rfl) y

/-- `ColorHomMarking.reduction` respects cohomological composition on all ambient Hom corners. -/
theorem colorHomMarking_reduction_comp (I : ColorHomMarking C U) (a b c : C.Obj)
    (g : (U.Hom (I.incl.obj b) (I.incl.obj c)).H)
    (f : (U.Hom (I.incl.obj a) (I.incl.obj b)).H) :
    I.reduction a c ((U.comp _ _ _).mapH₂ g f) =
      (C.comp a b c).mapH₂ (I.reduction b c g) (I.reduction a b f) := by
  obtain ⟨y, rfl⟩ := (I.hom_equiv b c).2 g
  obtain ⟨x, rfl⟩ := (I.hom_equiv a b).2 f
  rw [← I.incl.mapH_compL a b c y x]
  have hc : (I.coord a c).symm ((I.incl.map a c).mapH ((C.dualNumbers.comp a b c).mapH₂ y x)) =
      (C.dualNumbers.comp a b c).mapH₂ y x := (I.coord a c).symm_apply_apply _
  have hbc : (I.coord b c).symm ((I.incl.map b c).mapH y) = y := (I.coord b c).symm_apply_apply y
  have hab : (I.coord a b).symm ((I.incl.map a b).mapH x) = x := (I.coord a b).symm_apply_apply x
  change (C.dualNumbersReduce.map a c).mapH ((I.coord a c).symm ((I.incl.map a c).mapH _)) =
    (C.comp a b c).mapH₂
      ((C.dualNumbersReduce.map b c).mapH ((I.coord b c).symm ((I.incl.map b c).mapH y)))
      ((C.dualNumbersReduce.map a b).mapH ((I.coord a b).symm ((I.incl.map a b).mapH x)))
  rw [hc, hbc, hab]
  exact C.dualNumbersReduce.mapH_compL a b c y x

/-- `ColorHomMarking.liftClass` preserves endomorphism multiplication on cohomology. -/
theorem colorHomMarking_liftClass_comp (I : ColorHomMarking C U) (a : C.Obj)
    (p q : (C.Hom a a).H) :
    (U.comp _ _ _).mapH₂ (I.liftClass a p) (I.liftClass a q) =
      I.liftClass a ((C.comp a a a).mapH₂ p q) :=
  (I.incl.mapH_compL a a a (constantClass C a p) (constantClass C a q)).symm.trans
    (congrArg (I.incl.map a a).mapH (constantClass_comp C a p q))

/-- `ColorHomMarking.reduction` annihilates the image of the ambient infinitesimal operator
`I.eta a b` on cocycles. -/
theorem colorHomMarking_reduction_eta_eq_zero (I : ColorHomMarking C U) (a b : C.Obj)
    (x : (U.Hom (I.incl.obj a) (I.incl.obj b)).etaShift.H) :
    I.reduction a b ((I.eta a b).mapH x) = 0 := by
  let H := U.Hom (I.incl.obj a) (I.incl.obj b)
  obtain ⟨z, hz, rfl⟩ := H.etaShift.exists_cls x
  have hcls : H.d z = 0 := hz
  obtain ⟨y, hy⟩ := (I.hom_equiv a b).2 (H.cls z hcls)
  obtain ⟨w, hw, rfl⟩ := (C.Hom a b).dualNumbers.exists_cls y
  have hfw : H.d ((I.incl.map a b).f w) = 0 := (I.incl.map a b).map_closed hw
  have hdiff : ∃ u : H.V, H.d u = (I.incl.map a b).f w - z := by
    have hsub_cl : H.d ((I.incl.map a b).f w - z) = 0 := by rw [map_sub, hfw, hcls, sub_self]
    have h0 : H.cls ((I.incl.map a b).f w - z) hsub_cl = 0 := by
      rw [cls_sub_eq H hfw hcls, ← GComplex.Hom.mapH_cls (I.incl.map a b) w hw, hy, sub_self]
    exact (GComplex.cls_eq_zero_iff_exists H _ hsub_cl).mp h0
  obtain ⟨u, hu⟩ := hdiff
  have hw0 : (C.Hom a b).dualNumbers.d (0, w.1) = 0 :=
    Prod.ext (map_zero (C.Hom a b).d) (congrArg Prod.fst hw)
  have heta_z : H.d ((I.eta a b).f z) = 0 := (I.eta a b).map_closed hz
  have hfw0 : H.d ((I.incl.map a b).f (0, w.1)) = 0 := (I.incl.map a b).map_closed hw0
  have heta : (I.eta a b).mapH (H.etaShift.cls z hz) =
      (I.incl.map a b).mapH ((C.Hom a b).dualNumbers.cls (0, w.1) hw0) := by
    rw [GComplex.Hom.mapH_cls, GComplex.Hom.mapH_cls]
    have hsub : (I.eta a b).f z - (I.incl.map a b).f (0, w.1) = H.d (-(I.eta a b).f u) := by
      rw [map_neg, ← (I.eta a b).comm_apply u]
      change (I.eta a b).f z - (I.incl.map a b).f (0, w.1) = -(I.eta a b).f (H.d u)
      rw [hu, map_sub, I.linear_eta a b w]
      abel
    have hsub_cl : H.d ((I.eta a b).f z - (I.incl.map a b).f (0, w.1)) = 0 := by
      rw [map_sub, heta_z, hfw0, sub_self]
    have h0 : H.cls ((I.eta a b).f z - (I.incl.map a b).f (0, w.1)) hsub_cl = 0 :=
      (GComplex.cls_eq_zero_iff_exists H _ hsub_cl).mpr ⟨-(I.eta a b).f u, hsub.symm⟩
    rw [cls_sub_eq H heta_z hfw0] at h0
    exact sub_eq_zero.mp h0
  rw [heta]
  have hinv : (I.coord a b).symm ((I.incl.map a b).mapH
      ((C.Hom a b).dualNumbers.cls (0, w.1) hw0)) = (C.Hom a b).dualNumbers.cls (0, w.1) hw0 :=
    (I.coord a b).symm_apply_apply _
  change (C.dualNumbersReduce.map a b).mapH
    ((I.coord a b).symm ((I.incl.map a b).mapH ((C.Hom a b).dualNumbers.cls (0, w.1) hw0))) = 0
  rw [hinv, GComplex.Hom.mapH_cls]
  exact cls_zero_eq (C.Hom a b)

/-- Reduction of the transported image of a lifted sheet recovers the ordinary mapped sheet. -/
theorem colorHomMarking_reduction_arrow_liftClass (I : ColorHomMarking C U)
    (J : ColorHomMarking D V) (F : DGFunctor C D) (a : C.Obj) (p : (C.Hom a a).H) :
    J.reduction (F.obj a) (F.obj a) (I.arrow J F a a (I.liftClass a p)) =
      (F.map a a).mapH p := by
  rw [I.reduction_arrow J F a a, I.reduction_liftClass a p]

/-- Composite graph-sheet compatibility along two composable functors `F : C → D` and `G : D → E`
through three common-color Hom markings. -/
theorem colorHomMarking_graph_sheet_comp {E W : DGCat k}
    (I : ColorHomMarking C U) (J : ColorHomMarking D V) (K : ColorHomMarking E W)
    (F : DGFunctor C D) (G : DGFunctor D E)
    (p : ∀ a, (C.Hom a a).H) (q : ∀ e, (E.Hom e e).H)
    (central : ∀ e₁ e₂ (x : (E.Hom e₁ e₂).H),
      (E.comp e₁ e₂ e₂).mapH₂ (q e₂) x = (E.comp e₁ e₁ e₂).mapH₂ x (q e₁))
    (placed : ∀ a,
      (G.map (F.obj a) (F.obj a)).mapH ((F.map a a).mapH (p a)) = q (G.obj (F.obj a)))
    (a : C.Obj) (e : E.Obj)
    (x : (W.Hom (K.incl.obj (G.obj (F.obj a))) (K.incl.obj e)).H) :
    (W.comp _ _ _).mapH₂ (K.liftClass e (q e)) x =
      (W.comp _ _ _).mapH₂ x
        (J.arrow K G (F.obj a) (F.obj a) (I.arrow J F a a (I.liftClass a (p a)))) :=
  (I.graph_sheet K (F.comp G) p q central
    (fun c => (GComplex.Hom.mapH_comp (G.map (F.obj c) (F.obj c))
      (F.map c c) (p c)).trans (placed c)) a e x).trans
    (congrArg ((W.comp _ _ _).mapH₂ x)
      (I.arrow_follow J K F G a a (I.liftClass a (p a))).symm)

end ColorHomRoofSection

/-! ### 4.4 Coalesced cut-color reduction (`CutColorReduction`) -/

section CutColorReductionSection

set_option backward.isDefEq.respectTransparency false

variable {k : Type} [CommRing k]

/-- Canonical exact coefficient layers on the split dual-number complex `A.dualNumbers`. -/
def dualNumbersCutHomLayers (A : GComplex k) : CutHomLayers A.dualNumbers A where
  infinitesimal :=
    { f := LinearMap.inr k A.V A.V
      comm := LinearMap.ext fun x => Prod.ext (map_zero A.d).symm rfl
      deg_le := fun h q x hx => ⟨zero_mem _, hx⟩ }
  reduce :=
    { f := LinearMap.fst k A.V A.V
      comm := LinearMap.ext fun _ => rfl
      deg_le := fun _ _ _ hx => hx.1 }
  infinitesimal_injective := fun _ _ h => congrArg Prod.snd h
  reduce_surjective := fun x => ⟨(x, 0), rfl⟩
  exact_layers := fun ⟨x, y⟩ => by
    constructor
    · intro h
      have hx : x = 0 := h
      exact ⟨y, Prod.ext hx.symm rfl⟩
    · rintro ⟨t, ht⟩
      exact (congrArg Prod.fst ht).symm

/-- Every `CutColorInclusion` induces quasi-isomorphisms on all marked Hom corners. -/
theorem cutColorInclusion_hom_equiv {C U : DGCat k} (I : CutColorInclusion C U) (a b : C.Obj) :
    (I.incl.map a b).QuasiIso :=
  I.toColorHomMarking.hom_equiv a b

/-- Applying the geometric residue map `(I.layers a a).reduce` to a lifted sheet class reproduces
the residue image of the original class. -/
theorem cutColorInclusion_reduce_liftClass {C U : DGCat k} (I : CutColorInclusion C U)
    (a : C.Obj) (p : (C.Hom a a).H) :
    (I.layers a a).reduce.mapH (I.toColorHomMarking.liftClass a p) =
      (I.residue a a).mapH p := by
  rw [I.reduce_mapH a a, I.toColorHomMarking.reduction_liftClass a p]

/-- Geometric residue commutation with the Hom-roof arrow between two `CutColorInclusion`s. -/
theorem cutColorInclusion_reduce_arrow {C D U V : DGCat k}
    (I : CutColorInclusion C U) (J : CutColorInclusion D V)
    (F : DGFunctor C D) (a b : C.Obj)
    (x : (U.Hom (I.incl.obj a) (I.incl.obj b)).H) :
    (J.layers (F.obj a) (F.obj b)).reduce.mapH
        (I.toColorHomMarking.arrow J.toColorHomMarking F a b x) =
      (J.residue (F.obj a) (F.obj b)).mapH
        ((F.map a b).mapH (I.toColorHomMarking.reduction a b x)) := by
  rw [J.reduce_mapH, I.toColorHomMarking.reduction_arrow J.toColorHomMarking F a b x]

/-- Cross-leaf theorem (`CutColorReduction` + `ColorHomRoof`): the kernel of the geometric residue
map `(I.layers _ _).reduce.mapH` is square-zero across arbitrary composable Hom corners. -/
theorem cutColorInclusion_reduce_kernel_comp {C U : DGCat k} (I : CutColorInclusion C U)
    (a b c : C.Obj)
    (g : (U.Hom (I.incl.obj b) (I.incl.obj c)).H)
    (f : (U.Hom (I.incl.obj a) (I.incl.obj b)).H)
    (hg : (I.layers b c).reduce.mapH g = 0) (hf : (I.layers a b).reduce.mapH f = 0) :
    (U.comp _ _ _).mapH₂ g f = 0 := by
  have hg' : I.toColorHomMarking.reduction b c g = 0 := by
    apply (I.residue_equiv b c).1
    rw [← I.reduce_mapH b c g, hg, map_zero]
  have hf' : I.toColorHomMarking.reduction a b f = 0 := by
    apply (I.residue_equiv a b).1
    rw [← I.reduce_mapH a b f, hf, map_zero]
  exact I.toColorHomMarking.reduction_kernel_comp a b c g f hg' hf'

end CutColorReductionSection

/-! ### 4.5 Independent color-bank placement (`ColorBankPlacement`) -/

section ColorBankPlacementSection

variable {k : Type} [Field k] {C U B V : DGCat k}

/-- Cross-leaf theorem (`ColorBankPlacement` + `ColorHomRoof` + `CutColorReduction`): comparing
the ambient image of a lifted sheet under an independently placed functor `Q` against the
transported sheet in the Hom roof. -/
theorem commonListArrow_compare_liftClass (I : CutColorInclusion C U) (J : CutColorInclusion B V)
    (P : DGFunctor C B) (Q : DGFunctor U V)
    (h : DGFunctor.NatQuasiIso (I.incl.comp Q) (P.dualNumbers.comp J.incl))
    (a : C.Obj) (p : (C.Hom a a).H) :
    ((h.yonedaPost a).app a).mapH
        ((Q.map (I.incl.obj a) (I.incl.obj a)).mapH (I.toColorHomMarking.liftClass a p)) =
      ((h.yonedaPre a).app a).mapH
        (J.toColorHomMarking.liftClass (P.obj a) ((P.map a a).mapH p)) := by
  rw [commonListArrow_compare I J P Q h a a (I.toColorHomMarking.liftClass a p),
    I.toColorHomMarking.arrow_liftClass J.toColorHomMarking P a p]

/-- Cross-leaf theorem (`ColorBankPlacement` + `BarFaces` + `ScalarLift`): the two-sided
`commonListBankBar` map preserves every bar-length filtration piece `barLength _ _ n`. -/
theorem commonListBankBar_preservesLength {D W : DGCat k}
    (I : CutColorInclusion C U) (J : CutColorInclusion B V) (K : CutColorInclusion D W)
    (P : DGFunctor C B) (Q : DGFunctor U V) (P' : DGFunctor C D) (Q' : DGFunctor U W)
    (h : DGFunctor.NatQuasiIso (I.incl.comp Q) (P.dualNumbers.comp J.incl))
    (h' : DGFunctor.NatQuasiIso (P'.dualNumbers.comp K.incl) (I.incl.comp Q'))
    (d : B.Obj) (d' : D.Obj) (n : ℕ)
    (x : (barTensor (P.dualNumbers.restrictRight (B.dualNumbers.coyoneda d))
      (P'.dualNumbers.restrictLeft (D.dualNumbers.yoneda d'))).V)
    (hx : x ∈ barLength _ _ n) :
    (commonListBankBar I J K P Q P' Q' h h' d d').f x ∈ barLength _ _ n := by
  refine barLength_le _ _ n
    ((barLength _ _ n).comap (commonListBankBar I J K P Q P' Q' h h' d d').f)
    (fun s hs y => ?_) hx
  rw [Submodule.mem_comap]
  change (I.incl.pushBarTensor (commonListRightBank I J P Q h d)
    (commonListLeftBank I K P' Q' h' d')).f (barLayerIncl _ _ s y) ∈ _
  rw [DGFunctor.pushBarTensor_incl]
  exact barLayerIncl_mem_length _ _ hs _

/-- Evaluating `commonListRightBank` on `NatQuasiIso.refl` reduces directly to `J.incl.map`. -/
theorem commonListRightBank_refl_apply (I : CutColorInclusion C U) (J : CutColorInclusion B V)
    (P : DGFunctor C B) (Q : DGFunctor U V)
    (heq : I.incl.comp Q = P.dualNumbers.comp J.incl)
    (d : B.Obj) (a : C.Obj) :
    ((commonListRightBank I J P Q (DGFunctor.NatQuasiIso.ofEq heq) d).app a).QuasiIso :=
  commonListRightBank_quasiIso I J P Q (DGFunctor.NatQuasiIso.ofEq heq) d a

/-- Evaluating `commonListLeftBank` on `NatQuasiIso.refl` yields objectwise quasi-isomorphisms. -/
theorem commonListLeftBank_refl_apply (I : CutColorInclusion C U) (J : CutColorInclusion B V)
    (P : DGFunctor C B) (Q : DGFunctor U V)
    (heq : P.dualNumbers.comp J.incl = I.incl.comp Q)
    (d : B.Obj) (a : C.Obj) :
    ((commonListLeftBank I J P Q (DGFunctor.NatQuasiIso.ofEq heq) d).app a).QuasiIso :=
  commonListLeftBank_quasiIso I J P Q (DGFunctor.NatQuasiIso.ofEq heq) d a

/-- Bundled Section 4 package uniting `MarkedCoefficientReduction`, `MarkedTranslation`,
`ColorHomRoof`, `CutColorReduction`, and `ColorBankPlacement`. -/
structure MarkedColorRoofPlacementPackage {D W : DGCat k}
    (δ : HomDerivation C) (ε : HomDerivation B)
    (I : CutColorInclusion C U) (J : CutColorInclusion B V) (K : CutColorInclusion D W)
    (P : DGFunctor C B) (Q : DGFunctor U V) (P' : DGFunctor C D) (Q' : DGFunctor U W)
    (h : DGFunctor.NatQuasiIso (I.incl.comp Q) (P.dualNumbers.comp J.incl))
    (h' : DGFunctor.NatQuasiIso (P'.dualNumbers.comp K.incl) (I.incl.comp Q')) : Prop where
  /-- Deformation retraction of the marked split-Hom coefficient resolution on every Hom. -/
  coeffContraction : ∀ a b (x : ℕ → (C.Hom a b).dualNumbers.V) (n : ℕ),
    (C.Hom a b).coefficientD ((C.Hom a b).coefficientH x) n +
      (C.Hom a b).coefficientH ((C.Hom a b).coefficientD x) n +
      (C.Hom a b).coefficientSection (x 0).1 n = x n
  /-- Conjugated placement square `P.dualNumbers.comp (ε.shift 1) = (δ.shift 1).comp placement`. -/
  placementSquare : (P.dualNumbers.comp (ε.shift 1)) = (δ.shift 1).comp (δ.placement ε P)
  /-- Conjugated placement commutes rowwise with `coefficientD`. -/
  placementCoeffD : ∀ a b (x : ℕ → (C.Hom a b).dualNumbers.V) (n : ℕ),
    ((δ.placement ε P).map a b).f ((C.Hom a b).coefficientD x n) =
      (B.Hom (P.obj a) (P.obj b)).coefficientD
        (fun j => ((δ.placement ε P).map a b).f (x j)) n
  /-- Coalesced cut-color inclusion yields quasi-isomorphisms on all marked Homs. -/
  cutColorHomEquiv : ∀ a b, (I.incl.map a b).QuasiIso
  /-- Geometric residue map commutes with the Hom-roof arrow. -/
  cutColorReduceArrow : ∀ a b (x : (U.Hom (I.incl.obj a) (I.incl.obj b)).H),
    (J.layers (P.obj a) (P.obj b)).reduce.mapH
        (I.toColorHomMarking.arrow J.toColorHomMarking P a b x) =
      (J.residue (P.obj a) (P.obj b)).mapH
        ((P.map a b).mapH (I.toColorHomMarking.reduction a b x))
  /-- Geometric residue kernel is square-zero across arbitrary composable Hom corners. -/
  cutColorKernelSqZero : ∀ a b c
    (g : (U.Hom (I.incl.obj b) (I.incl.obj c)).H)
    (f : (U.Hom (I.incl.obj a) (I.incl.obj b)).H),
    (I.layers b c).reduce.mapH g = 0 → (I.layers a b).reduce.mapH f = 0 →
      (U.comp _ _ _).mapH₂ g f = 0
  /-- Contravariant independent bank comparison is a quasi-isomorphism at every object. -/
  rightBankQuasiIso : ∀ (d : B.Obj) (a : C.Obj),
    ((commonListRightBank I J P Q h d).app a).QuasiIso
  /-- Covariant independent bank comparison is a quasi-isomorphism at every object. -/
  leftBankQuasiIso : ∀ (d' : D.Obj) (a : C.Obj),
    ((commonListLeftBank I K P' Q' h' d').app a).QuasiIso
  /-- Adapter comparison between the independently placed functor `Q` and the Hom-roof arrow. -/
  commonListCompare : ∀ a b (x : (U.Hom (I.incl.obj a) (I.incl.obj b)).H),
    ((h.yonedaPost a).app b).mapH ((Q.map (I.incl.obj a) (I.incl.obj b)).mapH x) =
      ((h.yonedaPre a).app b).mapH (I.toColorHomMarking.arrow J.toColorHomMarking P a b x)
  /-- The two-sided `commonListBankBar` preserves the bar-length filtration. -/
  bankBarLength : ∀ (d : B.Obj) (d' : D.Obj) (n : ℕ)
    (x : (barTensor (P.dualNumbers.restrictRight (B.dualNumbers.coyoneda d))
      (P'.dualNumbers.restrictLeft (D.dualNumbers.yoneda d'))).V),
    x ∈ barLength _ _ n →
      (commonListBankBar I J K P Q P' Q' h h' d d').f x ∈ barLength _ _ n

/-- Canonical construction of `MarkedColorRoofPlacementPackage`. -/
theorem build_markedColorRoofPlacementPackage {D W : DGCat k}
    (δ : HomDerivation C) (ε : HomDerivation B)
    (I : CutColorInclusion C U) (J : CutColorInclusion B V) (K : CutColorInclusion D W)
    (P : DGFunctor C B) (Q : DGFunctor U V) (P' : DGFunctor C D) (Q' : DGFunctor U W)
    (h : DGFunctor.NatQuasiIso (I.incl.comp Q) (P.dualNumbers.comp J.incl))
    (h' : DGFunctor.NatQuasiIso (P'.dualNumbers.comp K.incl) (I.incl.comp Q')) :
    MarkedColorRoofPlacementPackage δ ε I J K P Q P' Q' h h' where
  coeffContraction := fun a b x n => (C.Hom a b).coefficient_contraction x n
  placementSquare := δ.placement_square ε P
  placementCoeffD := δ.placement_coefficientD ε P
  cutColorHomEquiv := cutColorInclusion_hom_equiv I
  cutColorReduceArrow := cutColorInclusion_reduce_arrow I J P
  cutColorKernelSqZero := cutColorInclusion_reduce_kernel_comp I
  rightBankQuasiIso := commonListRightBank_quasiIso I J P Q h
  leftBankQuasiIso := commonListLeftBank_quasiIso I K P' Q' h'
  commonListCompare := commonListArrow_compare I J P Q h
  bankBarLength := commonListBankBar_preservesLength I J K P Q P' Q' h h'

end ColorBankPlacementSection

end Section4_MarkedColorRoofPlacement

/-! ## Section 5 — Master Cohomology-Bar & Color-Roof Unifying Assembly

Unifies all fourteen `ExoticS4.Lib.Homological.DGCat` leaves into one master bundled structure
and five flagship cross-leaf theorems.
-/

section MasterAssembly

variable {K : Type} [Field K]

/-- **Master Bundled Package** uniting all fourteen `ExoticS4.Lib.Homological.DGCat` leaves:
`Basic`, `BarFaces`, `CohomologyBar`, `CohomologyBarFaces`, `BarEvenNilpotence`,
`BarStringCohomology`, `FirstPageSupport`, `ScalarLift`, `GradedLiftSupport`,
`MarkedCoefficientReduction`, `MarkedTranslation`, `ColorHomRoof`, `CutColorReduction`, and
`ColorBankPlacement`. -/
structure CohomologyBarColorRoofMasterPackage
    {C U B V D W : DGCat K}
    (M : C.RightModule) {L L' : C.LeftModule} (φ : L.Hom L')
    (R : Type) [CommRing R] [Algebra K R]
    [Module R (barTensor M L).H] [∀ n, Module R (barLayer M L n).H]
    [Module R (barTensor M.cohomology L.cohomology).H]
    (s : Set R)
    (g : ∀ c, Module.End K (L.obj c).V)
    (hg : ∀ c, g c ∈ evenEnds (L.obj c))
    (hact : ∀ a b (f : (C.Hom a b).V) (x : (L.obj a).V),
      g b (L.actL a b f x) = L.actL a b f (g a x))
    (δ : HomDerivation C) (ε : HomDerivation B)
    (I : CutColorInclusion C U) (J : CutColorInclusion B V) (Kcut : CutColorInclusion D W)
    (P : DGFunctor C B) (Q : DGFunctor U V) (P' : DGFunctor C D) (Q' : DGFunctor U W)
    (h : DGFunctor.NatQuasiIso (I.incl.comp Q) (P.dualNumbers.comp J.incl))
    (h' : DGFunctor.NatQuasiIso (P'.dualNumbers.comp Kcut.incl) (I.incl.comp Q')) : Prop where
  /-- Section 1 package: dg categories, module cones, and two-sided bar faces. -/
  basicBarFacesPkg : BasicBarFacesPackage C M φ
  /-- Section 2 package: internal-cohomology bar, signed first-page faces, and object strings. -/
  cohomologyBarStringPkg : CohomologyBarStringPackage C M L
  /-- Section 3 package: even local nilpotence, filtered scalar lifts, and support descent. -/
  nilpotenceScalarSupportPkg : NilpotenceScalarSupportPackage C M L R s g hg hact
  /-- Section 4 package: marked coefficient reduction, translation, color roofs, cut reduction, and
  independent bank placement. -/
  markedColorRoofPkg : MarkedColorRoofPlacementPackage δ ε I J Kcut P Q P' Q' h h'

/-- Canonical constructor for `CohomologyBarColorRoofMasterPackage` from generator-lift hypotheses
on the exterior algebra `R`. -/
theorem build_cohomologyBarColorRoofMasterPackage
    {C U B V D W : DGCat K}
    (M : C.RightModule) {L L' : C.LeftModule} (φ : L.Hom L')
    (R : Type) [CommRing R] [Algebra K R]
    [Module R (barTensor M L).H] [∀ n, Module R (barLayer M L n).H]
    [Module R (barTensor M.cohomology L.cohomology).H]
    [IsScalarTower K R (barTensor M L).H]
    [∀ n, IsScalarTower K R (barLayer M L n).H]
    [IsScalarTower K R (barTensor M.cohomology L.cohomology).H]
    (s : Set R) (hgen : Algebra.adjoin K s = ⊤)
    (hlifts : s ⊆ liftableScalars M L R)
    (hgraded : ∀ r ∈ s, GradedCycleScalar M L r)
    (g : ∀ c, Module.End K (L.obj c).V)
    (hg : ∀ c, g c ∈ evenEnds (L.obj c))
    (hact : ∀ a b (f : (C.Hom a b).V) (x : (L.obj a).V),
      g b (L.actL a b f x) = L.actL a b f (g a x))
    (δ : HomDerivation C) (ε : HomDerivation B)
    (I : CutColorInclusion C U) (J : CutColorInclusion B V) (Kcut : CutColorInclusion D W)
    (P : DGFunctor C B) (Q : DGFunctor U V) (P' : DGFunctor C D) (Q' : DGFunctor U W)
    (h : DGFunctor.NatQuasiIso (I.incl.comp Q) (P.dualNumbers.comp J.incl))
    (h' : DGFunctor.NatQuasiIso (P'.dualNumbers.comp Kcut.incl) (I.incl.comp Q')) :
    CohomologyBarColorRoofMasterPackage M φ R s g hg hact δ ε I J Kcut P Q P' Q' h h' where
  basicBarFacesPkg := build_basicBarFacesPackage C M φ
  cohomologyBarStringPkg := build_cohomologyBarStringPackage C M L
  nilpotenceScalarSupportPkg :=
    build_nilpotenceScalarSupportPackage C M L R s hgen hlifts hgraded g hg hact
  markedColorRoofPkg :=
    build_markedColorRoofPlacementPackage δ ε I J Kcut P Q P' Q' h h'

/-- **Master Theorem 1 (DG Categories, Bar Faces, Cohomology Bar & Object-String Words).**
Unites `Basic`, `BarFaces`, `CohomologyBar`, `CohomologyBarFaces`, and `BarStringCohomology`:
delivers simultaneously the square-zero and bidegree-`(1, 0)` total bar differential, Koszul-signed
left-module cone actions, vanishing of internal differentials on the cohomology bar, Künneth
intertwining of signed first-page faces, direct-sum equivalence of the second page with the total
graded pairing, length-retract orthogonality, and object-string slot linearity. -/
theorem master_dgcat_bar_cohomology_string_faces {C : DGCat K}
    (M : C.RightModule) {L L' : C.LeftModule} (φ : L.Hom L') :
    (((barSum M L).d + barFaceTotal M L) ∘ₗ ((barSum M L).d + barFaceTotal M L) = 0) ∧
    (∀ h q x, x ∈ (barSum M L).deg h q →
      ((barSum M L).d + barFaceTotal M L) x ∈ (barSum M L).deg (h + 1) q) ∧
    (∀ a b f x y, (LeftModule.cone φ).actL a b f (x, y) =
      (L.actL a b ((C.Hom a b).sgn f) x, L'.actL a b f y)) ∧
    (∀ n, (barLayer M.cohomology L.cohomology n).d = 0) ∧
    (∀ n, (barLayerCohomology M L n).toLinearMap ∘ₗ barOuter M.cohomology L.cohomology n =
      barPageOneD M L n ∘ₗ (barLayerCohomology M L (n + 1)).toLinearMap) ∧
    Nonempty (DirectSum ℕ (barPageTwo M L) ≃ₗ[K] (barTensor M.cohomology L.cohomology).H) ∧
    (Subsingleton (barTensor M.cohomology L.cohomology).H ↔
      ∀ n, Subsingleton (barPageTwo M L n)) ∧
    (∀ (m : ℕ) (a : Fin (m + 1) → C.Obj)
      (x : ∀ j : Fin m, (C.Hom (a j.succ) (a j.castSucc)).H)
      (μ : (M.obj (a 0)).H) (ζ : (L.obj (a (Fin.last m))).H) (j : Fin m),
      ∃ ℓ : (C.Hom (a j.succ) (a j.castSucc)).H →ₗ[K]
        (barLayer M.cohomology L.cohomology m).V,
        ∀ y, ℓ y = stringLayer M L a (Function.update x j y) μ ζ) :=
  ⟨barTotal_sq M L,
   barTotal_deg M L,
   leftModule_cone_actL φ,
   barLayer_cohomology_d M L,
   barLayerCohomology_faces M L,
   ⟨barPageTwoEquivGradedPairing M L⟩,
   gradedPairing_subsingleton_iff_pageTwo M L,
   fun _ a x μ ζ j => exists_stringLayer_slot M L a x μ ζ j⟩

/-- **Master Theorem 2 (Even-Degree Local Nilpotence, Filtered Scalar Lifts & Support Descent).**
Unites `BarEvenNilpotence`, `FirstPageSupport`, `ScalarLift`, `GradedLiftSupport`, and
`CohomologyBarFaces`: delivers simultaneously generator-based extension of `liftableScalars` and
`GradedCycleScalar`, joint support descent to first length pages and the graded cohomology pairing,
support vanishing when `barPageTwo` vanishes in every length, local nilpotence descent from
`(L.obj c).H` to `barLayer` and `barTensor`, and containment of locally nilpotent scalars in every
support prime. -/
theorem master_nilpotence_scalar_lift_support_descent {C : DGCat K}
    (M : C.RightModule) (L : C.LeftModule)
    (R : Type) [CommRing R] [Algebra K R]
    [Module R (barTensor M L).H] [∀ n, Module R (barLayer M L n).H]
    [Module R (barTensor M.cohomology L.cohomology).H]
    [IsScalarTower K R (barTensor M L).H]
    [∀ n, IsScalarTower K R (barLayer M L n).H]
    [IsScalarTower K R (barTensor M.cohomology L.cohomology).H]
    (s : Set R) (hgen : Algebra.adjoin K s = ⊤)
    (hlifts : s ⊆ liftableScalars M L R)
    (hgraded : ∀ r ∈ s, GradedCycleScalar M L r)
    (g : ∀ c, Module.End K (L.obj c).V)
    (hg : ∀ c, g c ∈ evenEnds (L.obj c))
    (hact : ∀ a b (f : (C.Hom a b).V) (x : (L.obj a).V),
      g b (L.actL a b f x) = L.actL a b f (g a x))
    (hln : ∀ c (ξ : (L.obj c).H), ∃ n : ℕ, (evenMapH (g c) (hg c) ^ n) ξ = 0) :
    (∀ r : R, r ∈ liftableScalars M L R) ∧
    (∀ r : R, GradedCycleScalar M L r) ∧
    (∀ p ∈ Module.support R (barTensor M L).H,
      (∃ n, p ∈ Module.support R (barLayer M L n).H) ∧
        p ∈ Module.support R (barTensor M.cohomology L.cohomology).H) ∧
    ((∀ n, Subsingleton (barPageTwo M L n)) → ∀ p, p ∉ Module.support R (barTensor M L).H) ∧
    (∀ n (ξ : (barLayer M L n).H),
      ∃ j : ℕ, (evenMapH _ (mapLayer_mem_evenEnds M hg n) ^ j) ξ = 0) ∧
    (∀ ξ : (barTensor M L).H,
      ∃ j : ℕ, (evenMapH _ (barMapV_mem_evenEnds M hg hact) ^ j) ξ = 0) ∧
    (∀ (r : R), (∀ ξ, evenMapH _ (barMapV_mem_evenEnds M hg hact) ξ = r • ξ) →
      ∀ p ∈ Module.support R (barTensor M L).H, r ∈ p.asIdeal) :=
  let hall := all_liftableScalars_of_adjoin M L R s hgen hlifts
  ⟨hall,
   gradedCycleScalar_of_adjoin M L s hgen hall hgraded,
   fun p hp => firstPage_and_gradedPairing_of_adjoin M L s hgen hlifts hgraded p hp,
   fun hP p => notMem_bar_support_of_pageTwo_subsingleton M L s hgen hlifts hgraded hP p,
   fun n => mapLayer_locallyNilpotent M hg hln n,
   barMapV_locallyNilpotent M hg hact hln,
   fun r hr _ hp => mem_prime_of_mem_bar_support_of_locallyNilpotent M hg hact hln r hr hp⟩

/-- **Master Theorem 3 (Marked Coefficient Reduction, Collar Translation & Common-Color Roofs).**
Unites `MarkedCoefficientReduction`, `MarkedTranslation`, and `ColorHomRoof`: delivers
simultaneously the coefficient-resolution deformation retraction and finite-support homology
reduction, invertibility and quasi-isomorphism of collar shifts, rowwise commutation of both
`shiftHom` and `placement` with `coefficientD`, conjugated placement square, sheet-action agreement
on the placement graph, and full common-color Hom-roof composition, reduction, sheet transport,
and kernel square-zero laws. -/
theorem master_marked_coefficient_translation_color_roof {C D E U V W : DGCat K}
    (δ : HomDerivation C) (ε : HomDerivation D)
    (F : DGFunctor C D) (G : DGFunctor D E)
    (I : ColorHomMarking C U) (J : ColorHomMarking D V) (Kmark : ColorHomMarking E W) :
    (∀ a b (x : ℕ → (C.Hom a b).dualNumbers.V) (N : ℕ),
      (∀ n ≥ N, x n = 0) → (∀ n, (C.Hom a b).coefficientD x n = 0) →
        ((∃ u, (C.Hom a b).d u = (x 0).1) ↔
          ∃ y, (∀ n ≥ N + 1, y n = 0) ∧ ∀ n, (C.Hom a b).coefficientD y n = x n)) ∧
    (∀ (r : K) a b, (δ.shiftHom r a b).QuasiIso) ∧
    ((F.dualNumbers.comp (ε.shift 1)) = (δ.shift 1).comp (δ.placement ε F)) ∧
    (∀ a b (x : ℕ → (C.Hom a b).dualNumbers.V) (n : ℕ),
      ((δ.placement ε F).map a b).f ((C.Hom a b).coefficientD x n) =
        (D.Hom (F.obj a) (F.obj b)).coefficientD
          (fun j => ((δ.placement ε F).map a b).f (x j)) n) ∧
    (∀ a b (x : (U.Hom (I.incl.obj a) (I.incl.obj b)).H),
      J.arrow Kmark G (F.obj a) (F.obj b) (I.arrow J F a b x) =
        I.arrow Kmark (F.comp G) a b x) ∧
    (∀ a b c g f, I.arrow J F a c ((U.comp _ _ _).mapH₂ g f) =
      (V.comp _ _ _).mapH₂ (I.arrow J F b c g) (I.arrow J F a b f)) ∧
    (∀ a b x, J.reduction (F.obj a) (F.obj b) (I.arrow J F a b x) =
      (F.map a b).mapH (I.reduction a b x)) ∧
    (∀ a b c g f, I.reduction b c g = 0 → I.reduction a b f = 0 →
      (U.comp _ _ _).mapH₂ g f = 0) ∧
    (∀ a (p : (C.Hom a a).H), I.arrow J F a a (I.liftClass a p) =
      J.liftClass (F.obj a) ((F.map a a).mapH p)) :=
  ⟨fun a b _ _ hsupp hx => coefficientD_cycle_bounds_iff (C.Hom a b) hsupp hx,
   fun r a b => shiftHom_quasiIso δ r a b,
   δ.placement_square ε F,
   δ.placement_coefficientD ε F,
   I.arrow_follow J Kmark F G,
   I.arrow_comp J F,
   I.reduction_arrow J F,
   I.reduction_kernel_comp,
   I.arrow_liftClass J F⟩

/-- **Master Theorem 4 (Cut-Color Reduction & Independent Color-Bank Placement).**
Unites `CutColorReduction`, `ColorBankPlacement`, `ColorHomRoof`, `MarkedTranslation`, and
`BarFaces`: delivers simultaneously `CutHomLayers.quasiIso`, construction of the full
`ColorHomMarking` from `CutColorInclusion`, geometric residue commutation with the Hom-roof arrow
and lifted sheets, square-zero geometric residue kernel, objectwise quasi-isomorphisms on both
independent banks, adapter comparison on arbitrary Hom classes and lifted sheets, and length
preservation of `commonListBankBar`. -/
theorem master_cut_color_reduction_independent_bank_placement {C U B V D W : DGCat K}
    (I : CutColorInclusion C U) (J : CutColorInclusion B V) (Kcut : CutColorInclusion D W)
    (P : DGFunctor C B) (Q : DGFunctor U V) (P' : DGFunctor C D) (Q' : DGFunctor U W)
    (h : DGFunctor.NatQuasiIso (I.incl.comp Q) (P.dualNumbers.comp J.incl))
    (h' : DGFunctor.NatQuasiIso (P'.dualNumbers.comp Kcut.incl) (I.incl.comp Q')) :
    (∀ a b, (I.incl.map a b).QuasiIso) ∧
    (∀ a b x, (I.layers a b).reduce.mapH x =
      (I.residue a b).mapH (I.toColorHomMarking.reduction a b x)) ∧
    (∀ a b x, (J.layers (P.obj a) (P.obj b)).reduce.mapH
        (I.toColorHomMarking.arrow J.toColorHomMarking P a b x) =
      (J.residue (P.obj a) (P.obj b)).mapH
        ((P.map a b).mapH (I.toColorHomMarking.reduction a b x))) ∧
    (∀ a b c g f, (I.layers b c).reduce.mapH g = 0 → (I.layers a b).reduce.mapH f = 0 →
      (U.comp _ _ _).mapH₂ g f = 0) ∧
    (∀ (d : B.Obj) (a : C.Obj), ((commonListRightBank I J P Q h d).app a).QuasiIso) ∧
    (∀ (d' : D.Obj) (a : C.Obj), ((commonListLeftBank I Kcut P' Q' h' d').app a).QuasiIso) ∧
    (∀ a b x, ((h.yonedaPost a).app b).mapH ((Q.map (I.incl.obj a) (I.incl.obj b)).mapH x) =
      ((h.yonedaPre a).app b).mapH (I.toColorHomMarking.arrow J.toColorHomMarking P a b x)) ∧
    (∀ a (p : (C.Hom a a).H),
      ((h.yonedaPost a).app a).mapH
          ((Q.map (I.incl.obj a) (I.incl.obj a)).mapH (I.toColorHomMarking.liftClass a p)) =
        ((h.yonedaPre a).app a).mapH
          (J.toColorHomMarking.liftClass (P.obj a) ((P.map a a).mapH p))) ∧
    (∀ (d : B.Obj) (d' : D.Obj) (n : ℕ)
      (x : (barTensor (P.dualNumbers.restrictRight (B.dualNumbers.coyoneda d))
        (P'.dualNumbers.restrictLeft (D.dualNumbers.yoneda d'))).V),
      x ∈ barLength _ _ n →
        (commonListBankBar I J Kcut P Q P' Q' h h' d d').f x ∈ barLength _ _ n) :=
  ⟨cutColorInclusion_hom_equiv I,
   I.reduce_mapH,
   cutColorInclusion_reduce_arrow I J P,
   cutColorInclusion_reduce_kernel_comp I,
   commonListRightBank_quasiIso I J P Q h,
   commonListLeftBank_quasiIso I Kcut P' Q' h',
   commonListArrow_compare I J P Q h,
   commonListArrow_compare_liftClass I J P Q h,
   commonListBankBar_preservesLength I J Kcut P Q P' Q' h h'⟩

/-- **Master Theorem 5 (Unified Fourteen-Leaf Cohomology-Bar & Color-Roof Assembly).**
Consumes a `CohomologyBarColorRoofMasterPackage` and delivers simultaneous cross-leaf guarantees
spanning all fourteen leaves: total bar `D² = 0`, Künneth first-page face intertwining, second-page
graded-pairing isomorphism, joint exterior support descent, local nilpotence descent and support
exclusion, coefficient-resolution contraction, conjugated placement square, cut-color Hom-roof
reduction and kernel square-zero, independent bank quasi-isomorphisms, and length-preserving
common-list bank bar pushforward. -/
theorem master_cohomology_bar_color_roof_assembly
    {C U B V D W : DGCat K}
    {M : C.RightModule} {L L' : C.LeftModule} {φ : L.Hom L'}
    {R : Type} [CommRing R] [Algebra K R]
    [Module R (barTensor M L).H] [∀ n, Module R (barLayer M L n).H]
    [Module R (barTensor M.cohomology L.cohomology).H]
    {s : Set R}
    {g : ∀ c, Module.End K (L.obj c).V}
    {hg : ∀ c, g c ∈ evenEnds (L.obj c)}
    {hact : ∀ a b (f : (C.Hom a b).V) (x : (L.obj a).V),
      g b (L.actL a b f x) = L.actL a b f (g a x)}
    {δ : HomDerivation C} {ε : HomDerivation B}
    {I : CutColorInclusion C U} {J : CutColorInclusion B V} {Kcut : CutColorInclusion D W}
    {P : DGFunctor C B} {Q : DGFunctor U V} {P' : DGFunctor C D} {Q' : DGFunctor U W}
    {h : DGFunctor.NatQuasiIso (I.incl.comp Q) (P.dualNumbers.comp J.incl)}
    {h' : DGFunctor.NatQuasiIso (P'.dualNumbers.comp Kcut.incl) (I.incl.comp Q')}
    (MP : CohomologyBarColorRoofMasterPackage M φ R s g hg hact δ ε I J Kcut P Q P' Q' h h') :
    (((barSum M L).d + barFaceTotal M L) ∘ₗ ((barSum M L).d + barFaceTotal M L) = 0) ∧
    (∀ n, (barLayerCohomology M L n).toLinearMap ∘ₗ barOuter M.cohomology L.cohomology n =
      barPageOneD M L n ∘ₗ (barLayerCohomology M L (n + 1)).toLinearMap) ∧
    Nonempty (DirectSum ℕ (barPageTwo M L) ≃ₗ[K] (barTensor M.cohomology L.cohomology).H) ∧
    (∀ p ∈ Module.support R (barTensor M L).H,
      (∃ n, p ∈ Module.support R (barLayer M L n).H) ∧
        p ∈ Module.support R (barTensor M.cohomology L.cohomology).H) ∧
    ((∀ c (ξ : (L.obj c).H), ∃ n : ℕ, (evenMapH (g c) (hg c) ^ n) ξ = 0) →
      ∀ ξ : (barTensor M L).H,
        ∃ j : ℕ, (evenMapH _ (barMapV_mem_evenEnds M hg hact) ^ j) ξ = 0) ∧
    ((P.dualNumbers.comp (ε.shift 1)) = (δ.shift 1).comp (δ.placement ε P)) ∧
    (∀ a b, (I.incl.map a b).QuasiIso) ∧
    (∀ (d : B.Obj) (a : C.Obj), ((commonListRightBank I J P Q h d).app a).QuasiIso) ∧
    (∀ (d' : D.Obj) (a : C.Obj), ((commonListLeftBank I Kcut P' Q' h' d').app a).QuasiIso) ∧
    (∀ a b x, ((h.yonedaPost a).app b).mapH ((Q.map (I.incl.obj a) (I.incl.obj b)).mapH x) =
      ((h.yonedaPre a).app b).mapH (I.toColorHomMarking.arrow J.toColorHomMarking P a b x)) :=
  ⟨MP.basicBarFacesPkg.barTotalSq,
   MP.cohomologyBarStringPkg.layerFaceIntertwine,
   MP.cohomologyBarStringPkg.pageTwoEquiv,
   MP.nilpotenceScalarSupportPkg.jointSupportDescent,
   fun hln => (MP.nilpotenceScalarSupportPkg.nilpotenceDescent hln).2,
   MP.markedColorRoofPkg.placementSquare,
   MP.markedColorRoofPkg.cutColorHomEquiv,
   MP.markedColorRoofPkg.rightBankQuasiIso,
   MP.markedColorRoofPkg.leftBankQuasiIso,
   MP.markedColorRoofPkg.commonListCompare⟩

end MasterAssembly

end ExoticS4.Lib.Homological.DGCat.CohomologyBarColorRoofAssembly
