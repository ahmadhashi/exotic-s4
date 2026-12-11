/-
Unified tangle crossing, duality, refinement, Morse generation, closed states, Hom retraction,
and exterior braid cancellation assembly unifying all 15 remaining eligible top-level
`ExoticS4.Lib.Gl2.Tangle` leaves: crossing complexes, crossing-change matching, foam duality &
reflection pivots, cube web refinement, elementary Morse maps & Morse lattice generation,
integral closed cups & closed-web states, chain-level Hom deformation retracts, blue endpoint
braid permutations, outside/common braid cancellation Hom comparisons, and marked Lee slide
prefixes (Paper F §§2.1–2.5, l.1181–1232, 1257–1306, 1334–1394).
-/
module

public import ExoticS4.Lib.Gl2.Tangle.Crossing
public import ExoticS4.Lib.Gl2.Tangle.CrossingChange
public import ExoticS4.Lib.Gl2.Tangle.Dual
public import ExoticS4.Lib.Gl2.Tangle.Reflection
public import ExoticS4.Lib.Gl2.Tangle.WebRefinement
public import ExoticS4.Lib.Gl2.Tangle.Morse
public import ExoticS4.Lib.Gl2.Tangle.MorseGeneration
public import ExoticS4.Lib.Gl2.Tangle.ClosedCup
public import ExoticS4.Lib.Gl2.Tangle.ClosedStates
public import ExoticS4.Lib.Gl2.Tangle.HomRetraction
public import ExoticS4.Lib.Gl2.Tangle.OutsideBraidWord
public import ExoticS4.Lib.Gl2.Tangle.OutsideBraidHom
public import ExoticS4.Lib.Gl2.Tangle.CommonBraidHom
public import ExoticS4.Lib.Gl2.Tangle.BlueEndpointBraid
public import ExoticS4.Lib.Gl2.Tangle.MarkedSlidePrefix

/-!
# Unified Tangle Crossing, Morse, Closed-State, Hom Retraction & Braid Cancellation Assembly

This pure-Lib module unifies all fifteen remaining eligible top-level leaves under
`ExoticS4.Lib.Gl2.Tangle.*` into four interlocking packages and a top-level master assembly for
Paper F §§2.1–2.5:

1. **Section 1 — Crossing Complexes, Crossing-Change Matches, Foam Duality, Reflection & Cube
   Web Refinement Package** (`Crossing`, `CrossingChange`, `Dual`, `Reflection`, `WebRefinement`):
   Develops functoriality and explicit shift/degree/matrix laws for `Cx.twoTerm`,
   `FoamCat.posCrossing`, `FoamCat.negCrossing`, and `FoamCat.compose`; constructs full groupoid
   operations (`symm`, `trans`) on `FoamCat.WebMatch`, `Diagram.Match`, and
   `DiagramContext.Match`, together with surgery/circle preservation and composite scalar
   transport across matched exteriors; proves involutivity, shift-negation, and saddle/birth/death
   duality for `IsFoam.transpose`, `FoamCat.reverseCylinder`, `FoamCat.dualMap`, and
   `FoamCat.dualFunctor`; and develops iterated cube `Refinement` composition, cardinality growth,
   and pullback matrix characterization; bundled in `CrossingDualRefinementPackage`.

2. **Section 2 — Elementary Morse Maps, Ordinary Morse Lattice Generation, Integral Closed
   States & Undeformed Matching Bend Package** (`Morse`, `MorseGeneration`, `ClosedCup`,
   `ClosedStates`):
   Establishes `Cx.singleMap` functoriality, `Morse` event duality and context evaluation,
   `IsMorseFoam` lattice closure (negation, subtraction, finite sums, `FoamCat` morphism
   membership, reflection equivalence), Frobenius trace identities for `Pigments.dotTrace`
   (empty-circle vanishing, dotted-circle unit trace, pull-back projection), lower-bound and
   parity vanishing of `Pigments.closedDegree`, sphere/neck-cutting identities on `stateAction`,
   and integral matching bend/unbend laws for `bendFoamEquiv` and `degree_zero_matching_span`;
   bundled in `MorseClosedStatesBendPackage`.

3. **Section 3 — Chain-Level Hom Retractions & Matching Deformation Retracts Package**
   (`HomRetraction`):
   Proves contravariant/covariant functoriality of `Cx.homSandwich`, split-retraction propagation
   along additive functors and degree-zero models (`Cx.single`, flat/crossingless diagrams),
   quasi-isomorphism, exactness detection, and off-degree-zero cohomology vanishing for
   `Cx.homDeformationRetract`, `GComplex.DeformationRetract.sum`, `FoamCat.homDeformationRetract`,
   `FoamCat.Reduced.homDeformationRetract`, and `MatchingModel.homDeformationRetract`; bundled in
   `HomRetractionPackage`.

4. **Section 4 — Blue Endpoint Braids, Exterior/Common Braid Cancellations & Marked Lee Slide
   Prefixes Package** (`OutsideBraidWord`, `OutsideBraidHom`, `CommonBraidHom`,
   `BlueEndpointBraid`, `MarkedSlidePrefix`):
   Develops the full algebra of `BraidLetter.inverse`, `inverseWord`, `endpointPermutation`
   (including sign, inside-cancellation, and doubled-word triviality), `orientationAfter`,
   `parallelAt`, and `DiagramBoundary.alternatingPermutation`; establishes monoidal associativity,
   pair-count additivity, crossing-parity invariance, and quasi-isomorphic Hom retraction laws for
   `BraidReduction`, `BraidWordReading`, and `DiagramContext.braidPairHomRetract`; proves
   uniqueness/linearity of `FoamCat.chainMapOfClosed`, `PlacedMatchingReduction` combinators,
   and object-slide retention and degree `(-2, q)` primitive uniqueness for
   `MatchingModel.signedPrefixOfLee` and `signedPrefixOfPlacedLee`; bundled in
   `BraidHomSlidePrefixPackage`.

5. **Section 5 — Master Cross-Leaf Coherence Theorems & Unified Assembly Package**:
   Proves five flagship cross-package coherence theorems uniting all fifteen leaves genuinely and
   bundles all four packages into `TangleCrossingMorseBraidHomAssemblyPackage`.

References: Paper F, Sections 2.1–2.5 (l.1181–1232, 1257–1306, 1334–1394).
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ExoticS4.Gl2.Tangle.TangleCrossingMorseBraidHomAssembly

open CategoryTheory Equiv Finset Opposite DGCat
open ExoticS4.Gl2
open ExoticS4.Gl2.Tangle
open ExoticS4.Gl2.Tangle.FoamCat
open ExoticS4.Gl2.Tangle.MatchingModel
open scoped Web

/-! ## Section 1: Crossing Complexes, Crossing-Change Matches, Duality, Reflection & Refinement -/

section CrossingDualRefinement

/-! ### 1.1 Two-term complexes, crossing complexes, and planar composition (`Crossing`) -/

section TwoTermAndCrossing

variable {A : Type*} [Category A] [Preadditive A]

/-- The `false` degree of `Cx.twoTerm f n` is `n`. -/
@[simp] theorem twoTerm_deg_false {X Y : A} (f : X ⟶ Y) (n : ℤ) :
    (Cx.twoTerm f n).deg false = n := rfl

/-- The `true` degree of `Cx.twoTerm f n` is `n + 1`. -/
@[simp] theorem twoTerm_deg_true {X Y : A} (f : X ⟶ Y) (n : ℤ) :
    (Cx.twoTerm f n).deg true = n + 1 := rfl

/-- The `false`-to-`true` differential entry of `Cx.twoTerm f n` is `f`. -/
@[simp] theorem twoTerm_d_false_true {X Y : A} (f : X ⟶ Y) (n : ℤ) :
    (Cx.twoTerm f n).d false true = f := rfl

/-- The `false`-to-`false` differential entry of `Cx.twoTerm f n` is zero. -/
@[simp] theorem twoTerm_d_false_false {X Y : A} (f : X ⟶ Y) (n : ℤ) :
    (Cx.twoTerm f n).d false false = 0 := rfl

/-- The `true`-to-`false` differential entry of `Cx.twoTerm f n` is zero. -/
@[simp] theorem twoTerm_d_true_false {X Y : A} (f : X ⟶ Y) (n : ℤ) :
    (Cx.twoTerm f n).d true false = 0 := rfl

/-- The `true`-to-`true` differential entry of `Cx.twoTerm f n` is zero. -/
@[simp] theorem twoTerm_d_true_true {X Y : A} (f : X ⟶ Y) (n : ℤ) :
    (Cx.twoTerm f n).d true true = 0 := rfl

/-- Diagonal matrix component of a morphism between two-term complexes. -/
def twoTermF {X Y X' Y' : A} (u : X ⟶ X') (v : Y ⟶ Y') :
    Cx.twoTermX X Y ⟶ Cx.twoTermX X' Y' :=
  fun i j => match i, j with
    | false, false => u
    | true, true => v
    | false, true => 0
    | true, false => 0

/-- A commuting square induces a chain map between two-term complexes in the same degree. -/
def twoTermMap {X Y X' Y' : A} {f : X ⟶ Y} {g : X' ⟶ Y'} (n : ℤ)
    (u : X ⟶ X') (v : Y ⟶ Y') (h : u ≫ g = f ≫ v) :
    Cx.twoTerm f n ⟶ Cx.twoTerm g n where
  f := twoTermF u v
  deg := by
    rintro (_ | _) (_ | _) hnz
    · exact (add_zero _).symm
    · exact (hnz rfl).elim
    · exact (hnz rfl).elim
    · exact (add_zero _).symm
  comm := by
    refine Mat_.hom_ext _ _ fun (i : Bool) (j : Bool) => ?_
    change (∑ l : Bool, Cx.twoTermD f i l ≫ twoTermF u v l j) =
      ∑ l : Bool, twoTermF u v i l ≫ Cx.twoTermD g l j
    rw [Fintype.sum_bool, Fintype.sum_bool]
    cases i <;> cases j
    · exact (congrArg₂ (· + ·) Limits.comp_zero Limits.zero_comp).trans
        (congrArg₂ (· + ·) Limits.zero_comp Limits.comp_zero).symm
    · exact ((congrArg (f ≫ v + ·) Limits.zero_comp).trans (add_zero _)).trans
        (h.symm.trans ((zero_add _).symm.trans (congrArg (· + u ≫ g) Limits.zero_comp.symm)))
    · exact (congrArg₂ (· + ·) Limits.zero_comp Limits.zero_comp).trans
        (congrArg₂ (· + ·) Limits.comp_zero Limits.zero_comp).symm
    · exact (congrArg₂ (· + ·) Limits.zero_comp Limits.zero_comp).trans
        (congrArg₂ (· + ·) Limits.comp_zero Limits.zero_comp).symm

/-- The identity square induces the identity chain map on a two-term complex. -/
@[simp] theorem twoTermMap_id {X Y : A} (f : X ⟶ Y) (n : ℤ) :
    twoTermMap n (𝟙 X) (𝟙 Y) (by simp) = 𝟙 (Cx.twoTerm f n) := by
  apply Cx.Hom.ext
  refine Mat_.hom_ext _ _ fun (i : Bool) (j : Bool) => ?_
  cases i <;> cases j
  · exact (Mat_.id_apply_self (Cx.twoTerm f n).X false).symm
  · exact (Mat_.id_apply_of_ne (Cx.twoTerm f n).X false true Bool.false_ne_true).symm
  · exact (Mat_.id_apply_of_ne (Cx.twoTerm f n).X true false Bool.false_ne_true.symm).symm
  · exact (Mat_.id_apply_self (Cx.twoTerm f n).X true).symm

/-- Vertical composition of commuting squares corresponds to composition of two-term chain maps. -/
theorem twoTermMap_comp {X Y X' Y' X'' Y'' : A}
    {f : X ⟶ Y} {g : X' ⟶ Y'} {h : X'' ⟶ Y''} (n : ℤ)
    (u : X ⟶ X') (v : Y ⟶ Y') (huv : u ≫ g = f ≫ v)
    (u' : X' ⟶ X'') (v' : Y' ⟶ Y'') (huv' : u' ≫ h = g ≫ v') :
    twoTermMap n u v huv ≫ twoTermMap n u' v' huv' =
      twoTermMap n (u ≫ u') (v ≫ v') (by rw [Category.assoc, huv', ← Category.assoc, huv,
        Category.assoc]) := by
  apply Cx.Hom.ext
  refine Mat_.hom_ext _ _ fun (i : Bool) (j : Bool) => ?_
  change (∑ l : Bool, twoTermF u v i l ≫ twoTermF u' v' l j) = twoTermF (u ≫ u') (v ≫ v') i j
  rw [Fintype.sum_bool]
  cases i <;> cases j
  · exact (congrArg (· + u ≫ u') Limits.zero_comp).trans (zero_add _)
  · exact (congrArg₂ (· + ·) Limits.zero_comp Limits.comp_zero).trans (add_zero _)
  · exact (congrArg₂ (· + ·) Limits.comp_zero Limits.zero_comp).trans (add_zero _)
  · exact (congrArg (v ≫ v' + ·) Limits.comp_zero).trans (add_zero _)

/-- A commuting square of isomorphisms induces an isomorphism of two-term complexes. -/
def twoTermIso {X Y X' Y' : A} {f : X ⟶ Y} {g : X' ⟶ Y'} (n : ℤ)
    (u : X ≅ X') (v : Y ≅ Y') (h : u.hom ≫ g = f ≫ v.hom) :
    Cx.twoTerm f n ≅ Cx.twoTerm g n where
  hom := twoTermMap n u.hom v.hom h
  inv := twoTermMap n u.inv v.inv (by
    calc u.inv ≫ f = u.inv ≫ (f ≫ v.hom) ≫ v.inv := by simp
      _ = u.inv ≫ (u.hom ≫ g) ≫ v.inv := by rw [← h]
      _ = g ≫ v.inv := by simp)
  hom_inv_id := by
    rw [twoTermMap_comp]
    simp [u.hom_inv_id, v.hom_inv_id]
  inv_hom_id := by
    rw [twoTermMap_comp]
    simp [u.inv_hom_id, v.inv_hom_id]

end TwoTermAndCrossing

variable {R : Type} [CommRing R] {P : Pigments R} {k : Type}
  [CommRing k] [Algebra k R] [Invertible (2 : R)]

omit [CommRing k] [Algebra k R] [Invertible (2 : R)] in
/-- Shifting a `FoamCat` object by `0` is the identity. -/
@[simp] theorem shiftBy_zero {C : Type} (X : FoamCat P k C) :
    X.shiftBy 0 = X := by
  cases X
  simp [FoamCat.shiftBy]

omit [CommRing k] [Algebra k R] [Invertible (2 : R)] in
/-- Quantum shifts compose additively on `FoamCat` objects. -/
theorem shiftBy_add {C : Type} (X : FoamCat P k C) (m n : ℤ) :
    (X.shiftBy m).shiftBy n = X.shiftBy (m + n) := by
  cases X
  simp [FoamCat.shiftBy, add_assoc]

omit [CommRing k] [Algebra k R] [Invertible (2 : R)] in
/-- Shifting by `n` and then `-n` recovers the original object. -/
@[simp] theorem shiftBy_neg_cancel {C : Type} (X : FoamCat P k C) (n : ℤ) :
    (X.shiftBy n).shiftBy (-n) = X := by
  rw [shiftBy_add, add_neg_cancel, shiftBy_zero]

omit [CommRing k] [Algebra k R] [Invertible (2 : R)] in
/-- Shifting commutes with web surgery. -/
theorem shiftBy_surgery {C : Type} (X : FoamCat P k C) (a b : X.E) (n : ℤ) :
    (X.shiftBy n).surgery a b = (X.surgery a b).shiftBy n := by
  cases X
  simp only [FoamCat.shiftBy, FoamCat.surgery]
  congr 1
  omega

omit [CommRing k] [Algebra k R] [Invertible (2 : R)] in
/-- Performing surgery twice at the same arc pair restores the underlying web and shifts by `2`. -/
theorem surgery_surgery_eq_shiftBy {C : Type} (X : FoamCat P k C) (a b : X.E) :
    (X.surgery a b).surgery a b = X.shiftBy 2 := by
  cases X
  simp only [FoamCat.surgery, FoamCat.shiftBy, Web.surgery_surgery]
  congr 1
  omega

/-- The saddle morphism has the explicit diagonal `saddleMat` matrix. -/
@[simp] theorem saddle_val {C : Type} (X : FoamCat P k C) {a b : X.E} (h : a ≠ b) :
    (X.saddle h).val = X.web.saddleMat P a b := rfl

/-- The `false` term of `posCrossing` sits in homological degree `-1` with shift `X.shift - 1`. -/
theorem posCrossing_false {C : Type} (X : FoamCat P k C) {a b : X.E} (h : a ≠ b) :
    (X.posCrossing h).deg false = -1 ∧ ((X.posCrossing h).X.X false).shift = X.shift - 1 := by
  refine ⟨rfl, ?_⟩
  change X.shift + (-1) = X.shift - 1
  omega

/-- The `true` term of `posCrossing` sits in homological degree `0` with shift `X.shift`. -/
theorem posCrossing_true {C : Type} (X : FoamCat P k C) {a b : X.E} (h : a ≠ b) :
    (X.posCrossing h).deg true = 0 ∧ ((X.posCrossing h).X.X true).shift = X.shift := by
  refine ⟨by change (-1 : ℤ) + 1 = 0; omega, ?_⟩
  change X.shift + (-1) + 1 = X.shift
  omega

/-- The `false` term of `negCrossing` sits in homological degree `0` with shift `X.shift`. -/
theorem negCrossing_false {C : Type} (X : FoamCat P k C) {a b : X.E} (h : a ≠ b) :
    (X.negCrossing h).deg false = 0 ∧ ((X.negCrossing h).X.X false).shift = X.shift :=
  ⟨rfl, rfl⟩

/-- The `true` term of `negCrossing` sits in homological degree `1` with shift `X.shift + 1`. -/
theorem negCrossing_true {C : Type} (X : FoamCat P k C) {a b : X.E} (h : a ≠ b) :
    (X.negCrossing h).deg true = 1 ∧ ((X.negCrossing h).X.X true).shift = X.shift + 1 :=
  ⟨rfl, rfl⟩

/-- The two-arc standard positive crossing `posCrossing₀` has degrees `-1, 0` and shifts `-1, 0`. -/
theorem posCrossing₀_gradings :
    (FoamCat.posCrossing₀ (P := P) (k := k)).deg false = -1 ∧
    (FoamCat.posCrossing₀ (P := P) (k := k)).deg true = 0 ∧
    ((FoamCat.posCrossing₀ (P := P) (k := k)).X.X false).shift = -1 ∧
    ((FoamCat.posCrossing₀ (P := P) (k := k)).X.X true).shift = 0 := by
  refine ⟨rfl, by change (-1 : ℤ) + 1 = 0; omega,
    by change (0 : ℤ) + (-1) = -1; omega,
    by change (0 : ℤ) + (-1) + 1 = 0; omega⟩

/-- The two-arc standard negative crossing `negCrossing₀` has degrees `0, 1` and shifts `0, 1`. -/
theorem negCrossing₀_gradings :
    (FoamCat.negCrossing₀ (P := P) (k := k)).deg false = 0 ∧
    (FoamCat.negCrossing₀ (P := P) (k := k)).deg true = 1 ∧
    ((FoamCat.negCrossing₀ (P := P) (k := k)).X.X false).shift = 0 ∧
    ((FoamCat.negCrossing₀ (P := P) (k := k)).X.X true).shift = 1 :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Planar composition of complexes preserves reflexive homotopy equivalences on the nose
for the forward map. -/
theorem composeHEquiv_refl_hom {C' C₁ C₂ : Type} (θ : Perm (C₁ ⊕ C₂)) (f : C' ↪ C₁ ⊕ C₂)
    (K : Cx (FoamCat P k C₁)) (L : Cx (FoamCat P k C₂)) :
    (FoamCat.composeHEquiv θ f (Cx.HEquiv.refl K) (Cx.HEquiv.refl L)).hom =
      𝟙 (FoamCat.compose θ f K L) := by
  have hten : (FoamCat.tensor.tensorHEquiv (Cx.HEquiv.refl K) (Cx.HEquiv.refl L)).hom =
      𝟙 (FoamCat.tensor.tensor K L) := by
    apply Cx.Hom.ext
    refine Mat_.hom_ext _ _ fun (i : K.X.ι × L.X.ι) (j : K.X.ι × L.X.ι) => ?_
    rcases i with ⟨i₁, i₂⟩
    rcases j with ⟨j₁, j₂⟩
    by_cases h : (i₁, i₂) = (j₁, j₂)
    · cases h
      change FoamCat.tensorHom (Cx.Hom.f (𝟙 K) i₁ i₁) (Cx.Hom.f (𝟙 L) i₂ i₂) =
        Cx.Hom.f (𝟙 (FoamCat.tensor.tensor K L)) (i₁, i₂) (i₁, i₂)
      rw [Cx.id_f, Cx.id_f, Cx.id_f, Mat_.id_apply_self, Mat_.id_apply_self, Mat_.id_apply_self]
      apply Subtype.ext
      exact Web.tmul_proj (K.X.X i₁).web (L.X.X i₂).web
    · change FoamCat.tensorHom (Cx.Hom.f (𝟙 K) i₁ j₁) (Cx.Hom.f (𝟙 L) i₂ j₂) =
        Cx.Hom.f (𝟙 (FoamCat.tensor.tensor K L)) (i₁, i₂) (j₁, j₂)
      rw [Cx.id_f, Cx.id_f, Cx.id_f, Mat_.id_apply_of_ne (FoamCat.tensor.tensor K L).X _ _ h]
      by_cases h1 : i₁ = j₁
      · have h2 : i₂ ≠ j₂ := fun h2 => h (Prod.ext h1 h2)
        rw [Mat_.id_apply_of_ne L.X i₂ j₂ h2]
        apply Subtype.ext
        ext σ τ
        exact mul_zero _
      · rw [Mat_.id_apply_of_ne K.X i₁ j₁ h1]
        apply Subtype.ext
        ext σ τ
        exact zero_mul _
  change (Cx.map (FoamCat.reindex f)).map ((Cx.map (FoamCat.reglue θ)).map
    (FoamCat.tensor.tensorHEquiv (Cx.HEquiv.refl K) (Cx.HEquiv.refl L)).hom) = _
  rw [hten, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
  rfl

/-- Planar composition of complexes preserves split homotopy equivalences. -/
theorem composeHEquiv_split {C' C₁ C₂ : Type} (θ : Perm (C₁ ⊕ C₂)) (f : C' ↪ C₁ ⊕ C₂)
    {K K' : Cx (FoamCat P k C₁)} {L L' : Cx (FoamCat P k C₂)}
    (e : Cx.HEquiv K K') (e' : Cx.HEquiv L L')
    (hK : ∀ i, K'.deg i = 0) (hL : ∀ j, L'.deg j = 0) :
    (FoamCat.composeHEquiv θ f e e').inv ≫ (FoamCat.composeHEquiv θ f e e').hom =
      𝟙 (FoamCat.compose θ f K' L') := by
  refine Cx.inv_hom_eq_id_of_deg_zero (FoamCat.composeHEquiv θ f e e') fun ij => ?_
  change K'.deg ij.1 + L'.deg ij.2 = 0
  rw [hK ij.1, hL ij.2, add_zero]

/-! ### 1.2 Web matches, diagram matches, and crossing-change transport (`CrossingChange`) -/

section MatchGroupoid

omit [CommRing k] [Algebra k R] [Invertible (2 : R)] in
/-- Symmetry of `FoamCat.WebMatch`. -/
def webMatchSymm {C : Type} {X Y : FoamCat P k C} (m : X.WebMatch Y) : Y.WebMatch X where
  arc := m.arc.symm
  next y := m.arc.injective (by
    rw [m.next, Equiv.apply_symm_apply, Equiv.apply_symm_apply])
  out c := m.arc.injective (by
    rw [Equiv.apply_symm_apply, m.out])

omit [CommRing k] [Algebra k R] [Invertible (2 : R)] in
/-- Transitivity of `FoamCat.WebMatch`. -/
def webMatchTrans {C : Type} {X Y Z : FoamCat P k C} (m : X.WebMatch Y) (n : Y.WebMatch Z) :
    X.WebMatch Z where
  arc := m.arc.trans n.arc
  next x := by
    simp only [Equiv.trans_apply, m.next, n.next]
  out c := by
    simp only [Equiv.trans_apply, m.out, n.out]

omit [CommRing k] [Algebra k R] [Invertible (2 : R)] in
/-- Double symmetry of `WebMatch` recovers the original match. -/
@[simp] theorem webMatchSymm_symm {C : Type} {X Y : FoamCat P k C} (m : X.WebMatch Y) :
    webMatchSymm (webMatchSymm m) = m := by
  cases m
  rfl

omit [CommRing k] [Algebra k R] [Invertible (2 : R)] in
/-- Left unit law for `webMatchTrans`. -/
@[simp] theorem webMatchTrans_refl_left {C : Type} {X Y : FoamCat P k C} (m : X.WebMatch Y) :
    webMatchTrans (FoamCat.WebMatch.refl X) m = m := by
  cases m
  rfl

omit [CommRing k] [Algebra k R] [Invertible (2 : R)] in
/-- Right unit law for `webMatchTrans`. -/
@[simp] theorem webMatchTrans_refl_right {C : Type} {X Y : FoamCat P k C} (m : X.WebMatch Y) :
    webMatchTrans m (FoamCat.WebMatch.refl Y) = m := by
  cases m
  rfl

omit [CommRing k] [Algebra k R] [Invertible (2 : R)] in
/-- Associativity of `webMatchTrans`. -/
theorem webMatchTrans_assoc {C : Type} {W X Y Z : FoamCat P k C}
    (m : W.WebMatch X) (n : X.WebMatch Y) (p : Y.WebMatch Z) :
    webMatchTrans (webMatchTrans m n) p = webMatchTrans m (webMatchTrans n p) := by
  cases m; cases n; cases p
  rfl

omit [CommRing k] [Algebra k R] [Invertible (2 : R)] in
/-- Quantum shifting preserves `WebMatch` with the exact same arc bijection. -/
def webMatchShiftBy {C : Type} {X Y : FoamCat P k C} (m : X.WebMatch Y) (a b : ℤ) :
    (X.shiftBy a).WebMatch (Y.shiftBy b) :=
  ⟨m.arc, m.next, m.out⟩

omit [CommRing k] [Algebra k R] [Invertible (2 : R)] in
/-- Surgery at corresponding arc pairs preserves `WebMatch`. -/
def webMatchSurgery {C : Type} {X Y : FoamCat P k C} (m : X.WebMatch Y) (a b : X.E) :
    (X.surgery a b).WebMatch (Y.surgery (m.arc a) (m.arc b)) where
  arc := m.arc
  next x := by
    change m.arc (swap a b (X.web.next x)) = swap (m.arc a) (m.arc b) (Y.web.next (m.arc x))
    rw [← m.next]
    by_cases h1 : X.web.next x = a
    · rw [h1, swap_apply_left, swap_apply_left]
    · by_cases h2 : X.web.next x = b
      · rw [h2, swap_apply_right, swap_apply_right]
      · rw [swap_apply_of_ne_of_ne h1 h2,
          swap_apply_of_ne_of_ne (m.arc.injective.ne h1) (m.arc.injective.ne h2)]
  out := m.out

omit [CommRing k] [Algebra k R] [Invertible (2 : R)] in
/-- Adjoining a circle preserves `WebMatch` via `Equiv.optionCongr`. -/
def webMatchWithCircle {C : Type} {X Y : FoamCat P k C} (m : X.WebMatch Y) (a b : ℤ) :
    (X.withCircle a).WebMatch (Y.withCircle b) where
  arc := Equiv.optionCongr m.arc
  next x := by
    cases x with
    | none => rfl
    | some x => exact congrArg Option.some (m.next x)
  out c := congrArg Option.some (m.out c)

omit [CommRing k] [Algebra k R] [Invertible (2 : R)] in
/-- Foam duality preserves `WebMatch` because `dualObj` keeps the underlying web unchanged. -/
def webMatchDual {C : Type} {X Y : FoamCat P k C} (m : X.WebMatch Y) :
    (dualObj X).WebMatch (dualObj Y) :=
  ⟨m.arc, m.next, m.out⟩

omit [CommRing k] [Algebra k R] [Invertible (2 : R)] in
/-- Composing `bdOut` along a `WebMatch` followed by its inverse recovers `bdOut`. -/
theorem webMatch_bdOut_symm {C : Type} {X Y : FoamCat P k C} (m : X.WebMatch Y)
    (σ : Y.E → Bool) : X.web.bdOut (σ ∘ m.arc) = Y.web.bdOut σ := by
  simpa [webMatchSymm] using (webMatchSymm m).bdOut σ

omit [CommRing k] [Algebra k R] [Invertible (2 : R)] in
/-- Composing `bdIn` along a `WebMatch` followed by its inverse recovers `bdIn`. -/
theorem webMatch_bdIn_symm {C : Type} {X Y : FoamCat P k C} (m : X.WebMatch Y)
    (σ : Y.E → Bool) : X.web.bdIn (σ ∘ m.arc) = Y.web.bdIn σ := by
  simpa [webMatchSymm] using (webMatchSymm m).bdIn σ

/-- Symmetry of `Diagram.Match`. -/
def diagramMatchSymm {C : Type} {X Y : Diagram P k C} (m : X.Match Y) : Y.Match X where
  index := m.index.symm
  web j := by
    have h := webMatchSymm (m.web (m.index.symm j))
    rwa [Equiv.apply_symm_apply] at h

/-- Transitivity of `Diagram.Match`. -/
def diagramMatchTrans {C : Type} {X Y Z : Diagram P k C} (m : X.Match Y) (n : Y.Match Z) :
    X.Match Z where
  index := m.index.trans n.index
  web i := webMatchTrans (m.web i) (n.web (m.index i))

/-- Changing a negative crossing back to a positive crossing via `diagramMatchSymm`. -/
def crossingChangeInv {C : Type} (X : FoamCat P k C) (a b : X.E) (h : a ≠ b) :
    (Diagram.negative (X.surgery a b) a b h).Match (Diagram.positive X a b h) :=
  diagramMatchSymm (Diagram.Match.crossingChange X a b h)

/-- The crossing-change index bijection is `Bool.not`, hence an involution with no fixed points. -/
theorem crossingChange_index_laws {C : Type} (X : FoamCat P k C) (a b : X.E) (h : a ≠ b)
    (i : Bool) :
    (Diagram.Match.crossingChange (P := P) (k := k) X a b h).index
      ((Diagram.Match.crossingChange (P := P) (k := k) X a b h).index i) = i ∧
    (Diagram.Match.crossingChange (P := P) (k := k) X a b h).index i ≠ i := by
  cases i
  · exact ⟨rfl, Bool.false_ne_true.symm⟩
  · exact ⟨rfl, Bool.false_ne_true⟩

/-- At the `true` (oriented) smoothing of a positive crossing, crossing-change sends homological
degree `0` to `0` and raises quantum shift by `1`; at the `false` smoothing it sends degree `-1`
to `+1` and raises quantum shift by `3`. -/
theorem crossingChange_degree_and_shift {C : Type} (X : FoamCat P k C) (a b : X.E) (h : a ≠ b) :
    let m := Diagram.Match.crossingChange (P := P) (k := k) X a b h
    (Diagram.positive (P := P) (k := k) X a b h).complex.deg true = 0 ∧
    (Diagram.negative (P := P) (k := k) (X.surgery a b) a b h).complex.deg (m.index true) = 0 ∧
    (Diagram.positive (P := P) (k := k) X a b h).complex.deg false = -1 ∧
    (Diagram.negative (P := P) (k := k) (X.surgery a b) a b h).complex.deg (m.index false) = 1 := by
  refine ⟨by change (-1 : ℤ) + 1 = 0; omega, rfl, rfl, rfl⟩

/-- Reflexivity of `DiagramContext.Match`. -/
def contextMatchRefl {C D : Type} : (H : DiagramContext P k C D) → H.Match H
  | .hole => .hole
  | .left H X => .left (contextMatchRefl H) (.refl X)
  | .right X H => .right (.refl X) (contextMatchRefl H)
  | .reglue θ H => .reglue θ (contextMatchRefl H)
  | .close f H => .close f (contextMatchRefl H)

/-- Symmetry of `DiagramContext.Match`. -/
def contextMatchSymm {C : Type} : {D : Type} → {H H' : DiagramContext P k C D} →
    H.Match H' → H'.Match H
  | _, _, _, .hole => .hole
  | _, _, _, .left h e => .left (contextMatchSymm h) (diagramMatchSymm e)
  | _, _, _, .right e h => .right (diagramMatchSymm e) (contextMatchSymm h)
  | _, _, _, .reglue θ h => .reglue θ (contextMatchSymm h)
  | _, _, _, .close f h => .close f (contextMatchSymm h)

/-- Equal local entries (`c = 1`) remain equal when placed in matched exteriors. -/
theorem contextMatch_map_entry_eq {C D : Type} {X X' Y Y' : Diagram P k C}
    (m : X.Match X') (l : Y.Match Y')
    (φ : X.complex ⟶ Y.complex) (φ' : X'.complex ⟶ Y'.complex)
    {H H' : DiagramContext P k C D} (h : H.Match H')
    (i : (H.plug X).complex.X.ι) (j : (H.plug Y).complex.X.ι)
    (hc : ∀ σ τ, (φ.f (H.localState X i) (H.localState Y j)).val
        (σ ∘ (m.web _).arc) (τ ∘ (l.web _).arc) =
      (φ'.f (m.index (H.localState X i)) (l.index (H.localState Y j))).val σ τ)
    (σ : ((H'.plug X').complex.X.X ((h.plug m).index i)).E → Bool)
    (τ : ((H'.plug Y').complex.X.X ((h.plug l).index j)).E → Bool) :
    ((H.map φ).f i j).val (σ ∘ ((h.plug m).web i).arc) (τ ∘ ((h.plug l).web j).arc) =
      ((H'.map φ').f ((h.plug m).index i) ((h.plug l).index j)).val σ τ := by
  have heq := h.map_entry m l φ φ' (1 : R) i j (fun σ τ => by rw [one_mul]; exact hc σ τ) σ τ
  rwa [one_mul] at heq

/-- Opposite-sign local entries (`c = -1`) retain their sign flip in matched exteriors. -/
theorem contextMatch_map_entry_neg {C D : Type} {X X' Y Y' : Diagram P k C}
    (m : X.Match X') (l : Y.Match Y')
    (φ : X.complex ⟶ Y.complex) (φ' : X'.complex ⟶ Y'.complex)
    {H H' : DiagramContext P k C D} (h : H.Match H')
    (i : (H.plug X).complex.X.ι) (j : (H.plug Y).complex.X.ι)
    (hc : ∀ σ τ, (φ.f (H.localState X i) (H.localState Y j)).val
        (σ ∘ (m.web _).arc) (τ ∘ (l.web _).arc) =
      -(φ'.f (m.index (H.localState X i)) (l.index (H.localState Y j))).val σ τ)
    (σ : ((H'.plug X').complex.X.X ((h.plug m).index i)).E → Bool)
    (τ : ((H'.plug Y').complex.X.X ((h.plug l).index j)).E → Bool) :
    ((H.map φ).f i j).val (σ ∘ ((h.plug m).web i).arc) (τ ∘ ((h.plug l).web j).arc) =
      -((H'.map φ').f ((h.plug m).index i) ((h.plug l).index j)).val σ τ := by
  have heq := h.map_entry m l φ φ' (-1 : R) i j (fun σ τ => by rw [neg_one_mul]; exact hc σ τ) σ τ
  rwa [neg_one_mul] at heq

/-- Vanishing local entries (`c = 0`) remain zero in matched exteriors. -/
theorem contextMatch_map_entry_zero {C D : Type} {X X' Y Y' : Diagram P k C}
    (m : X.Match X') (l : Y.Match Y')
    (φ : X.complex ⟶ Y.complex) (φ' : X'.complex ⟶ Y'.complex)
    {H H' : DiagramContext P k C D} (h : H.Match H')
    (i : (H.plug X).complex.X.ι) (j : (H.plug Y).complex.X.ι)
    (hc : ∀ σ τ, (φ.f (H.localState X i) (H.localState Y j)).val
        (σ ∘ (m.web _).arc) (τ ∘ (l.web _).arc) = 0)
    (σ : ((H'.plug X').complex.X.X ((h.plug m).index i)).E → Bool)
    (τ : ((H'.plug Y').complex.X.X ((h.plug l).index j)).E → Bool) :
    ((H.map φ).f i j).val (σ ∘ ((h.plug m).web i).arc) (τ ∘ ((h.plug l).web j).arc) = 0 := by
  have heq := h.map_entry m l φ φ' (0 : R) i j (fun σ τ => by rw [zero_mul]; exact hc σ τ) σ τ
  rwa [zero_mul] at heq

end MatchGroupoid

/-! ### 1.3 Foam reflection, reverse cylinders, and foam duality (`Reflection`, `Dual`) -/

section ReflectionAndDuality

/-- Reflection is an equivalence on the generated foam predicate. -/
theorem isFoam_transpose_iff {C E F : Type} [Fintype E] [DecidableEq E]
    [Fintype F] [DecidableEq F] {W : Web C E} {V : Web C F} {d : ℤ}
    {M : Matrix (E → Bool) (F → Bool) R} :
    IsFoam P k W V d M ↔ IsFoam P k V W d M.transpose :=
  ⟨IsFoam.transpose, fun h => by simpa only [Matrix.transpose_transpose] using h.transpose⟩

/-- Reversing the identity cylinder is the identity cylinder. -/
@[simp] theorem reverseCylinder_id {C : Type} (X : FoamCat P k C) :
    reverseCylinder (rfl : X.shift = X.shift) (𝟙 X) = 𝟙 X :=
  Subtype.ext (Matrix.diagonal_transpose _)

/-- Reversing a composite of equal-shift cylinders reverses the composition order. -/
theorem reverseCylinder_comp {C : Type} {X Y Z : FoamCat P k C}
    (hXY : X.shift = Y.shift) (hYZ : Y.shift = Z.shift)
    (f : X ⟶ Y) (g : Y ⟶ Z) :
    reverseCylinder (hXY.trans hYZ) (f ≫ g) =
      reverseCylinder hYZ g ≫ reverseCylinder hXY f :=
  Subtype.ext (Matrix.transpose_mul f.val g.val)

/-- `reverseCylinder` is an involution on equal-shift morphisms. -/
@[simp] theorem reverseCylinder_involutive {C : Type} {X Y : FoamCat P k C}
    (h : X.shift = Y.shift) (f : X ⟶ Y) :
    reverseCylinder h.symm (reverseCylinder h f) = f :=
  Subtype.ext (Matrix.transpose_transpose f.val)

/-- `reverseCylinder` is additive. -/
theorem reverseCylinder_add {C : Type} {X Y : FoamCat P k C}
    (h : X.shift = Y.shift) (f g : X ⟶ Y) :
    reverseCylinder h (f + g) = reverseCylinder h f + reverseCylinder h g :=
  Subtype.ext (Matrix.transpose_add f.val g.val)

/-- `reverseCylinder` is `k`-linear. -/
theorem reverseCylinder_smul {C : Type} {X Y : FoamCat P k C}
    (h : X.shift = Y.shift) (a : k) (f : X ⟶ Y) :
    reverseCylinder h (a • f) = a • reverseCylinder h f :=
  Subtype.ext rfl

/-- Reversing an isomorphism between equal-shift objects yields an isomorphism in the opposite
direction. -/
def reverseCylinderIso {C : Type} {X Y : FoamCat P k C} (h : X.shift = Y.shift)
    (e : X ≅ Y) : Y ≅ X where
  hom := reverseCylinder h e.hom
  inv := reverseCylinder h.symm e.inv
  hom_inv_id := by
    rw [← reverseCylinder_comp h.symm h, e.inv_hom_id, reverseCylinder_id]
  inv_hom_id := by
    rw [← reverseCylinder_comp h h.symm, e.hom_inv_id, reverseCylinder_id]

/-- For equal quantum shifts, `reverseCylinder` and `dualMap` have the exact same matrix. -/
theorem reverseCylinder_val_eq_dualMap_val {C : Type} {X Y : FoamCat P k C}
    (h : X.shift = Y.shift) (f : X ⟶ Y) :
    (reverseCylinder h f).val = (dualMap f).val := rfl

omit [CommRing k] [Algebra k R] [Invertible (2 : R)] in
/-- `dualObj` is strictly involutive on objects. -/
@[simp] theorem dualObj_involutive {C : Type} (X : FoamCat P k C) :
    dualObj (dualObj X) = X := by
  cases X
  simp [dualObj]

omit [CommRing k] [Algebra k R] [Invertible (2 : R)] in
/-- `dualObj` negates quantum shifts applied via `shiftBy`. -/
theorem dualObj_shiftBy {C : Type} (X : FoamCat P k C) (n : ℤ) :
    dualObj (X.shiftBy n) = (dualObj X).shiftBy (-n) := by
  cases X
  simp only [dualObj, FoamCat.shiftBy]
  congr 1
  omega

omit [CommRing k] [Algebra k R] [Invertible (2 : R)] in
/-- `dualObj` commutes with `withCircle` while negating the shift parameter. -/
theorem dualObj_withCircle {C : Type} (X : FoamCat P k C) (n : ℤ) :
    dualObj (X.withCircle n) = (dualObj X).withCircle (-n) := by
  cases X
  simp only [dualObj, FoamCat.withCircle]
  congr 1
  omega

omit [CommRing k] [Algebra k R] [Invertible (2 : R)] in
/-- `dualObj` of a surgered web is the surgered web of `dualObj` shifted by `-2`. -/
theorem dualObj_surgery {C : Type} (X : FoamCat P k C) (a b : X.E) :
    dualObj (X.surgery a b) = ((dualObj X).surgery a b).shiftBy (-2) := by
  cases X
  simp only [dualObj, FoamCat.surgery, FoamCat.shiftBy]
  congr 1
  omega

/-- `dualMap` preserves zero. -/
@[simp] theorem dualMap_zero {C : Type} (X Y : FoamCat P k C) :
    dualMap (0 : X ⟶ Y) = 0 :=
  Subtype.ext Matrix.transpose_zero

/-- `dualMap` is additive. -/
theorem dualMap_add {C : Type} {X Y : FoamCat P k C} (f g : X ⟶ Y) :
    dualMap (f + g) = dualMap f + dualMap g :=
  Subtype.ext (Matrix.transpose_add f.val g.val)

/-- `dualMap` preserves negation. -/
theorem dualMap_neg {C : Type} {X Y : FoamCat P k C} (f : X ⟶ Y) :
    dualMap (-f) = -dualMap f :=
  Subtype.ext (Matrix.transpose_neg f.val)

/-- `dualMap` preserves subtraction. -/
theorem dualMap_sub {C : Type} {X Y : FoamCat P k C} (f g : X ⟶ Y) :
    dualMap (f - g) = dualMap f - dualMap g :=
  Subtype.ext (Matrix.transpose_sub f.val g.val)

/-- Applying `dualMap` twice recovers the original matrix on the nose. -/
theorem dualMap_dualMap_val {C : Type} {X Y : FoamCat P k C} (f : X ⟶ Y) :
    (dualMap (dualMap f)).val = f.val :=
  Matrix.transpose_transpose f.val

/-- The inverse of `dualHomEquiv` also acts by matrix transposition. -/
@[simp] theorem dualHomEquiv_symm_val {C : Type} {X Y : FoamCat P k C}
    (f : dualObj Y ⟶ dualObj X) :
    ((dualHomEquiv X Y).symm f).val = f.val.transpose := rfl

/-- `dualFunctor` sends isomorphisms in `(FoamCat P k C)ᵒᵖ` to isomorphisms in `FoamCat P k C`. -/
def dualIso {C : Type} {X Y : FoamCat P k C} (e : X ≅ Y) : dualObj Y ≅ dualObj X :=
  dualFunctor.mapIso e.op

/-- The forward matrix of `dualIso e` is `e.hom.val.transpose`. -/
@[simp] theorem dualIso_hom_val {C : Type} {X Y : FoamCat P k C} (e : X ≅ Y) :
    (dualIso e).hom.val = e.hom.val.transpose := rfl

/-- The dual of a saddle morphism has the exact same matrix as the reverse saddle on the surgered
web. -/
theorem dualMap_saddle_val {C : Type} (X : FoamCat P k C) {a b : X.E} (h : a ≠ b) :
    (dualMap (X.saddle h)).val = ((X.surgery a b).saddle h).val := by
  simp only [dualMap_val, saddle_val, FoamCat.surgery]
  rw [show (X.web.saddleMat P a b).transpose = X.web.saddleMat P a b from
    Matrix.diagonal_transpose _, ← Web.surgery_saddleMat P X.web a b]

/-- The dual of a birth morphism has the exact same matrix as the corresponding death morphism. -/
theorem dualMap_birth_val {C : Type} (X : FoamCat P k C) :
    (dualMap X.birth).val = X.death.val := rfl

/-- The dual of a death morphism has the exact same matrix as the corresponding birth morphism. -/
theorem dualMap_death_val {C : Type} (X : FoamCat P k C) :
    (dualMap X.death).val = X.birth.val := rfl

private theorem eqToHom_shift_val {C E : Type} [Fintype E] [DecidableEq E]
    (W : Web C E) {s t : ℤ} (h : s = t) :
    (eqToHom (congrArg (fun n => (⟨E, W, n⟩ : FoamCat P k C)) h)).val = W.proj := by
  cases h
  rfl

/-- Exact duality between `birth` and `death` in `FoamCat`: dualizing `X.birth` gives
`(dualObj X).death` up to the definitional shift equality `dualObj_withCircle`. -/
theorem dualMap_birth_eq_death {C : Type} (X : FoamCat P k C) :
    dualMap X.birth =
      eqToHom (dualObj_withCircle X (-1)) ≫ (dualObj X).death := by
  apply Subtype.ext
  cases X with
  | mk E W s =>
    have h1 : (eqToHom (dualObj_withCircle (⟨E, W, s⟩ : FoamCat P k C) (-1))).val =
        W.addCircle.proj :=
      eqToHom_shift_val (P := P) (k := k) W.addCircle (by omega : -(s + -1) = -s + 1)
    change (W.birthMat P).transpose =
      (eqToHom (dualObj_withCircle (⟨E, W, s⟩ : FoamCat P k C) (-1))).val ⬝ W.deathMat P
    rw [h1]
    exact (IsFoam.death (P := P) (k := k) W).supported.proj_mul.symm

/-- Exact duality between `death` and `birth` in `FoamCat`: dualizing `X.death` gives
`(dualObj X).birth` up to the shift equality `dualObj_withCircle`. -/
theorem dualMap_death_eq_birth {C : Type} (X : FoamCat P k C) :
    dualMap X.death =
      (dualObj X).birth ≫ eqToHom (dualObj_withCircle X 1).symm := by
  apply Subtype.ext
  cases X with
  | mk E W s =>
    have h1 : (eqToHom (dualObj_withCircle (⟨E, W, s⟩ : FoamCat P k C) 1).symm).val =
        W.addCircle.proj :=
      eqToHom_shift_val (P := P) (k := k) W.addCircle (by omega : -s + -1 = -(s + 1))
    change (W.deathMat P).transpose =
      W.birthMat P ⬝ (eqToHom (dualObj_withCircle (⟨E, W, s⟩ : FoamCat P k C) 1).symm).val
    rw [h1]
    exact (IsFoam.birth (P := P) (k := k) W).supported.mul_proj.symm

/-- `dualFunctor` commutes with `reindex` on every morphism. -/
theorem dualFunctor_reindex {C D : Type} (f : D ↪ C) {X Y : FoamCat P k C} (φ : X ⟶ Y) :
    dualFunctor.map ((reindex f).map φ).op = (reindex f).map (dualFunctor.map φ.op) :=
  dualMap_reindex f φ

/-- `dualFunctor` commutes with `reglue` on every morphism. -/
theorem dualFunctor_reglue {C : Type} (θ : Perm C) {X Y : FoamCat P k C} (φ : X ⟶ Y) :
    dualFunctor.map ((reglue θ).map φ).op = (reglue θ).map (dualFunctor.map φ.op) :=
  dualMap_reglue θ φ

end ReflectionAndDuality

/-! ### 1.4 Cube web refinement and iterated subdivision (`WebRefinement`) -/

section CubeWebRefinement

/-- The trivial refinement `Refinement.refl` leaves the object, source, and tail unchanged. -/
theorem refinement_refl_laws {C : Type} (X : FoamCat P k C) :
    (Refinement.refl X).obj = X ∧
    (Refinement.refl X).source = id ∧
    (Refinement.refl X).tail = id :=
  ⟨rfl, rfl, rfl⟩

/-- Inserting a single subdivision arc before `c` adds exactly one arc to the refined web. -/
theorem refinement_insert_card {C : Type} {X : FoamCat P k C} (r : Refinement X) (c : r.obj.E) :
    Fintype.card (r.insert c).obj.E = Fintype.card r.obj.E + 1 := by
  change Fintype.card (Option r.obj.E) = Fintype.card r.obj.E + 1
  exact Fintype.card_option

/-- On the newly inserted arc `none`, `(r.insert c).source` evaluates to `r.source c`. -/
@[simp] theorem refinement_insert_source_none {C : Type} {X : FoamCat P k C}
    (r : Refinement X) (c : r.obj.E) :
    (r.insert c).source none = r.source c := rfl

/-- On an old arc `some x`, `(r.insert c).source` evaluates to `r.source x`. -/
@[simp] theorem refinement_insert_source_some {C : Type} {X : FoamCat P k C}
    (r : Refinement X) (c : r.obj.E) (x : r.obj.E) :
    (r.insert c).source (some x) = r.source x := rfl

/-- Inserting a subdivision arc preserves the quantum shift of the refined web. -/
@[simp] theorem refinement_insert_shift {C : Type} {X : FoamCat P k C}
    (r : Refinement X) (c : r.obj.E) :
    (r.insert c).obj.shift = r.obj.shift := rfl

/-- Iterated refinement inserting one arc at each position in a list of original arcs (using
the tracked `tail` map). -/
def refinementInsertMany {C : Type} {X : FoamCat P k C} :
    Refinement X → List X.E → Refinement X
  | r, [] => r
  | r, a :: as => refinementInsertMany (r.insert (r.tail a)) as

/-- Iterated refinement along a list `as` adds `as.length` arcs to `r.obj.E`. -/
theorem refinementInsertMany_card {C : Type} {X : FoamCat P k C}
    (r : Refinement X) (as : List X.E) :
    Fintype.card (refinementInsertMany r as).obj.E = Fintype.card r.obj.E + as.length := by
  induction as generalizing r with
  | nil => simp [refinementInsertMany]
  | cons a as ih =>
    simp only [refinementInsertMany, List.length_cons, ih, refinement_insert_card]
    omega

/-- Iterated refinement along a list preserves the quantum shift of `r.obj`. -/
theorem refinementInsertMany_shift {C : Type} {X : FoamCat P k C}
    (r : Refinement X) (as : List X.E) :
    (refinementInsertMany r as).obj.shift = r.obj.shift := by
  induction as generalizing r with
  | nil => rfl
  | cons a as ih => exact (ih _).trans (refinement_insert_shift r (r.tail a))

/-- The pullback recut of a refinement preserves quantum shift for every surgery list `l`. -/
theorem refinement_recut_shift {C : Type} {X : FoamCat P k C} (r : Refinement X)
    (l : List (X.E × X.E)) (hr : r.obj.shift = X.shift) :
    (X.surgeries l).shift = (r.obj.surgeries (l.map (Prod.map r.tail r.tail))).shift := by
  simp [FoamCat.surgeries, hr]

/-- For a shift-preserving refinement, reversing the pullback recut isomorphism via
`reverseCylinderIso` yields an explicit isomorphism in the opposite direction. -/
def refinementDualRecutIso {C : Type} {X : FoamCat P k C} (r : Refinement X)
    (l : List (X.E × X.E)) :
    dualObj (r.obj.surgeries (l.map (Prod.map r.tail r.tail))) ≅ dualObj (X.surgeries l) :=
  dualIso (r.recut l).iso

/-- Explicit pullback entry formula for `(r.recut l).iso.hom` at a pulled-back admissible
colouring: the diagonal entry `(σ, σ ∘ r.source)` is `1` whenever `(X.surgeries l).web.Adm σ`. -/
theorem refinement_recut_entry_self {C : Type} {X : FoamCat P k C} (r : Refinement X)
    (l : List (X.E × X.E)) {σ : X.E → Bool} (hσ : (X.surgeries l).web.Adm σ) :
    ((r.recut l).iso.hom.val) σ (σ ∘ r.source) = 1 := by
  have hp := r.isPullback l σ (σ ∘ r.source)
  rw [hp]
  exact Web.chi_pos ⟨hσ, rfl⟩

/-- At any colouring `τ ≠ σ ∘ r.source`, the pullback recut matrix entry vanishes. -/
theorem refinement_recut_entry_ne {C : Type} {X : FoamCat P k C} (r : Refinement X)
    (l : List (X.E × X.E)) {σ : X.E → Bool} {τ : r.obj.E → Bool} (hne : τ ≠ σ ∘ r.source) :
    ((r.recut l).iso.hom.val) σ τ = 0 := by
  have hp := r.isPullback l σ τ
  rw [hp]
  exact Web.chi_neg (fun h => hne h.2)

/-- Pulling back a colouring along `r.source` and restricting along `r.tail` recovers the original
colouring identically. -/
theorem refinement_comp_source_tail {C : Type} {X : FoamCat P k C} (r : Refinement X)
    (σ : X.E → Bool) : (σ ∘ r.source) ∘ r.tail = σ :=
  funext fun a => congrArg σ (r.source_tail a)

omit [CommRing k] [Algebra k R] [Invertible (2 : R)] in
/-- Subdivision commutes with single-pair surgery directly at the object level. -/
theorem subdivide_surgeries_single {C : Type} (X : FoamCat P k C) (c a b : X.E) :
    FoamCat.subdivide (X.surgery a b) c =
      (X.subdivide c).surgery (Web.recutTail c a) (Web.recutTail c b) :=
  congrArg₂ (fun W n => (⟨Option X.E, W, n⟩ : FoamCat P k C))
    (Web.subdivide_surgery X.web c a b) rfl

end CubeWebRefinement

/-! ### 1.5 Section 1 Package: `CrossingDualRefinementPackage` -/

/-- Bundled package for Section 1 unifying `Crossing`, `CrossingChange`, `Dual`, `Reflection`,
and `WebRefinement`. -/
structure CrossingDualRefinementPackage
    (R : Type) [CommRing R] (P : Pigments R) (k : Type)
    [CommRing k] [Algebra k R] [Invertible (2 : R)] where
  /-- Positive and negative standard crossing gradings. -/
  posCrossing₀_gradings :
    (FoamCat.posCrossing₀ (P := P) (k := k)).deg false = -1 ∧
    (FoamCat.posCrossing₀ (P := P) (k := k)).deg true = 0 ∧
    ((FoamCat.posCrossing₀ (P := P) (k := k)).X.X false).shift = -1 ∧
    ((FoamCat.posCrossing₀ (P := P) (k := k)).X.X true).shift = 0
  negCrossing₀_gradings :
    (FoamCat.negCrossing₀ (P := P) (k := k)).deg false = 0 ∧
    (FoamCat.negCrossing₀ (P := P) (k := k)).deg true = 1 ∧
    ((FoamCat.negCrossing₀ (P := P) (k := k)).X.X false).shift = 0 ∧
    ((FoamCat.negCrossing₀ (P := P) (k := k)).X.X true).shift = 1
  /-- Planar composition preserves homotopy equivalences and splits on degree-zero targets. -/
  compose_split : ∀ {C' C₁ C₂ : Type} (θ : Perm (C₁ ⊕ C₂)) (f : C' ↪ C₁ ⊕ C₂)
    {K K' : Cx (FoamCat P k C₁)} {L L' : Cx (FoamCat P k C₂)}
    (e : Cx.HEquiv K K') (e' : Cx.HEquiv L L'),
    (∀ i, K'.deg i = 0) → (∀ j, L'.deg j = 0) →
    (FoamCat.composeHEquiv θ f e e').inv ≫ (FoamCat.composeHEquiv θ f e e').hom =
      𝟙 (FoamCat.compose θ f K' L')
  /-- Exterior crossing-change scalar transport in matched contexts. -/
  context_entry_scale : ∀ {C D : Type} {X X' Y Y' : Diagram P k C}
    (m : X.Match X') (l : Y.Match Y')
    (φ : X.complex ⟶ Y.complex) (φ' : X'.complex ⟶ Y'.complex) (c : R)
    {H H' : DiagramContext P k C D} (h : H.Match H')
    (i : (H.plug X).complex.X.ι) (j : (H.plug Y).complex.X.ι),
    (∀ σ τ, (φ.f (H.localState X i) (H.localState Y j)).val
        (σ ∘ (m.web _).arc) (τ ∘ (l.web _).arc) =
      c * (φ'.f (m.index (H.localState X i)) (l.index (H.localState Y j))).val σ τ) →
    ∀ σ τ, ((H.map φ).f i j).val (σ ∘ ((h.plug m).web i).arc) (τ ∘ ((h.plug l).web j).arc) =
      c * ((H'.map φ').f ((h.plug m).index i) ((h.plug l).index j)).val σ τ
  /-- Foam reflection equivalence on `IsFoam` and `reverseCylinder` involution. -/
  reflection_iff : ∀ {C E F : Type} [Fintype E] [DecidableEq E] [Fintype F] [DecidableEq F]
    {W : Web C E} {V : Web C F} {d : ℤ} {M : Matrix (E → Bool) (F → Bool) R},
    IsFoam P k W V d M ↔ IsFoam P k V W d M.transpose
  reverseCylinder_inv : ∀ {C : Type} {X Y : FoamCat P k C} (h : X.shift = Y.shift) (f : X ⟶ Y),
    reverseCylinder h.symm (reverseCylinder h f) = f
  /-- Contravariant foam duality equivalence and laws. -/
  dualHomEquiv : ∀ {C : Type} (X Y : FoamCat P k C),
    (X ⟶ Y) ≃ₗ[k] (dualObj Y ⟶ dualObj X)
  dual_involutive : ∀ {C : Type} (X : FoamCat P k C), dualObj (dualObj X) = X
  dual_reindex : ∀ {C D : Type} (f : D ↪ C) {X Y : FoamCat P k C} (φ : X ⟶ Y),
    dualMap ((reindex f).map φ) = (reindex f).map (dualMap φ)
  dual_reglue : ∀ {C : Type} (θ : Perm C) {X Y : FoamCat P k C} (φ : X ⟶ Y),
    dualMap ((reglue θ).map φ) = (reglue θ).map (dualMap φ)
  dual_birth_death : ∀ {C : Type} (X : FoamCat P k C),
    dualMap X.birth = eqToHom (dualObj_withCircle X (-1)) ≫ (dualObj X).death
  /-- Cube web refinement laws: injectivity, surjectivity, cardinality growth, and pullback. -/
  refinement_tail_inj : ∀ {C : Type} {X : FoamCat P k C} (r : Refinement X),
    Function.Injective r.tail
  refinement_source_surj : ∀ {C : Type} {X : FoamCat P k C} (r : Refinement X),
    Function.Surjective r.source
  refinement_insert_card : ∀ {C : Type} {X : FoamCat P k C} (r : Refinement X) (c : r.obj.E),
    Fintype.card (r.insert c).obj.E = Fintype.card r.obj.E + 1
  refinement_entry_self : ∀ {C : Type} {X : FoamCat P k C} (r : Refinement X)
    (l : List (X.E × X.E)) {σ : X.E → Bool},
    (X.surgeries l).web.Adm σ → ((r.recut l).iso.hom.val) σ (σ ∘ r.source) = 1

/-- Constructive builder for `CrossingDualRefinementPackage`. -/
def CrossingDualRefinementPackage.build
    (R : Type) [CommRing R] (P : Pigments R) (k : Type)
    [CommRing k] [Algebra k R] [Invertible (2 : R)] :
    CrossingDualRefinementPackage R P k where
  posCrossing₀_gradings := TangleCrossingMorseBraidHomAssembly.posCrossing₀_gradings
  negCrossing₀_gradings := TangleCrossingMorseBraidHomAssembly.negCrossing₀_gradings
  compose_split := fun {_ _ _} θ f {_ _ _ _} e e' hK hL => composeHEquiv_split θ f e e' hK hL
  context_entry_scale := fun {_ _ _ _ _ _} m l φ φ' c {_ _} h i j hc =>
    h.map_entry m l φ φ' c i j hc
  reflection_iff := isFoam_transpose_iff
  reverseCylinder_inv := reverseCylinder_involutive
  dualHomEquiv := FoamCat.dualHomEquiv
  dual_involutive := dualObj_involutive
  dual_reindex := dualMap_reindex
  dual_reglue := dualMap_reglue
  dual_birth_death := dualMap_birth_eq_death
  refinement_tail_inj := fun r => r.tail_injective
  refinement_source_surj := fun r => r.source_surjective
  refinement_insert_card := TangleCrossingMorseBraidHomAssembly.refinement_insert_card
  refinement_entry_self := refinement_recut_entry_self

end CrossingDualRefinement

/-! ## Section 2: Elementary Morse Maps, Morse Lattice Generation, Closed States & Cups -/

section MorseClosedStatesBend

/-! ### 2.1 Single-term chain maps and elementary Morse events (`Morse`) -/

section SingleMapAndMorse

variable {A : Type*} [Category A] [Preadditive A]

/-- `Cx.singleMap` sends identities to identities. -/
@[simp] theorem singleMap_id (X : A) (n : ℤ) :
    Cx.singleMap (𝟙 X) n = 𝟙 (Cx.single X n) := by
  apply Cx.Hom.ext
  refine Mat_.hom_ext _ _ fun (_ : Unit) (_ : Unit) => ?_
  exact (Mat_.id_apply_self (Cx.single X n).X ()).symm

/-- `Cx.singleMap` preserves composition. -/
@[simp] theorem singleMap_comp {X Y Z : A} (f : X ⟶ Y) (g : Y ⟶ Z) (n : ℤ) :
    Cx.singleMap f n ≫ Cx.singleMap g n = Cx.singleMap (f ≫ g) n := by
  apply Cx.Hom.ext
  refine Mat_.hom_ext _ _ fun (_ : Unit) (_ : Unit) => ?_
  change ∑ _ : Unit, f ≫ g = f ≫ g
  simp

/-- `Cx.singleMap` sends zero to the zero matrix. -/
@[simp] theorem singleMap_zero_f (X Y : A) (n : ℤ) :
    (Cx.singleMap (0 : X ⟶ Y) n).f = 0 :=
  Mat_.hom_ext _ _ fun (_ : Unit) (_ : Unit) => rfl

/-- `Cx.singleMap` is additive on underlying matrices. -/
theorem singleMap_add_f {X Y : A} (f g : X ⟶ Y) (n : ℤ) :
    (Cx.singleMap (f + g) n).f = (Cx.singleMap f n).f + (Cx.singleMap g n).f :=
  Mat_.hom_ext _ _ fun (_ : Unit) (_ : Unit) => rfl

/-- `Cx.singleMap` preserves negation on underlying matrices. -/
theorem singleMap_neg_f {X Y : A} (f : X ⟶ Y) (n : ℤ) :
    (Cx.singleMap (-f) n).f = -(Cx.singleMap f n).f :=
  Mat_.hom_ext _ _ fun (_ : Unit) (_ : Unit) => rfl

/-- `Cx.singleMap` sends isomorphisms to isomorphisms of single-term complexes. -/
def singleIso {X Y : A} (e : X ≅ Y) (n : ℤ) : Cx.single X n ≅ Cx.single Y n where
  hom := Cx.singleMap e.hom n
  inv := Cx.singleMap e.inv n
  hom_inv_id := by rw [singleMap_comp, e.hom_inv_id, singleMap_id]
  inv_hom_id := by rw [singleMap_comp, e.inv_hom_id, singleMap_id]

/-- `Cx.singleMap` sends isomorphisms to homotopy equivalences of single-term complexes. -/
def singleHEquiv {X Y : A} (e : X ≅ Y) (n : ℤ) : Cx.HEquiv (Cx.single X n) (Cx.single Y n) :=
  Cx.HEquiv.ofIso (singleIso e n)

end SingleMapAndMorse

variable {R : Type} [CommRing R] {P : Pigments R} {k : Type}
  [CommRing k] [Algebra k R] [Invertible (2 : R)]

/-- The birth morphism has matrix `birthMat` and quantum shift `-1`. -/
theorem birth_val_and_shift {C : Type} (X : FoamCat P k C) :
    X.birth.val = X.web.birthMat P ∧ (X.withCircle (-1)).shift = X.shift - 1 := by
  refine ⟨rfl, ?_⟩
  change X.shift + (-1) = X.shift - 1
  omega

/-- The death morphism has matrix `deathMat` and source shift `+1`. -/
theorem death_val_and_shift {C : Type} (X : FoamCat P k C) :
    X.death.val = X.web.deathMat P ∧ (X.withCircle 1).shift = X.shift + 1 :=
  ⟨rfl, rfl⟩

omit [CommRing k] [Algebra k R] [Invertible (2 : R)] in
/-- Every elementary `Morse` event operates between crossingless (flat) diagrams. -/
theorem morse_crossings_zero {C : Type} {X Y : Diagram P k C} (m : Morse X Y) :
    X.crossings = 0 ∧ Y.crossings = 0 := by
  cases m <;> exact ⟨rfl, rfl⟩

/-- Every elementary `Morse` event evaluates to a chain map between degree-zero complexes. -/
theorem morse_deg_zero {C : Type} {X Y : Diagram P k C} (m : Morse X Y) :
    (∀ i, X.complex.deg i = 0) ∧ (∀ j, Y.complex.deg j = 0) := by
  cases m <;> exact ⟨fun _ => rfl, fun _ => rfl⟩

/-- Place an elementary `Morse` event into an arbitrary ambient diagram context `H`. -/
def morseContextMap {C D : Type} (H : DiagramContext P k C D) {X Y : Diagram P k C}
    (m : Morse X Y) : (H.plug X).complex ⟶ (H.plug Y).complex :=
  H.map m.map

/-- Explicit matrix of `Morse.map` on the unique `((), ())` entry. -/
theorem morse_map_isMorseFoam {C : Type} {X Y : Diagram P k C} (m : Morse X Y)
    (i : X.complex.X.ι) (j : Y.complex.X.ι) :
    IsMorseFoam P k (X.complex.X.X i).web (Y.complex.X.X j).web
      ((Y.complex.X.X j).shift - (X.complex.X.X i).shift) ((m.map.f i j).val) :=
  (m.map.f i j).property.isMorseFoam

/-- Every elementary `Morse` event has a dual Morse event reversing source and target webs
(up to shift). -/
def morseDual {C : Type} {X Y : Diagram P k C} : Morse X Y →
    Σ X' Y' : Diagram P k C, Morse X' Y'
  | .birth X => ⟨_, _, .death (dualObj X)⟩
  | .death X => ⟨_, _, .birth (dualObj X)⟩
  | .saddle X a b h => ⟨_, _, .saddle (X.surgery a b) a b h⟩

/-- The matrix of `morseDual m` on birth, death, and saddle events is the exact transpose of the
corresponding forward `Morse.map` matrix. -/
theorem morseDual_matrix_eq_transpose {C : Type} (X : FoamCat P k C) :
    (((Morse.death (dualObj X)).map.f () ()).val = ((Morse.birth X).map.f () ()).val.transpose) ∧
    (((Morse.birth (dualObj X)).map.f () ()).val = ((Morse.death X).map.f () ()).val.transpose) ∧
    (∀ (a b : X.E) (h : a ≠ b),
      ((Morse.saddle (X.surgery a b) a b h).map.f () ()).val =
        ((Morse.saddle X a b h).map.f () ()).val.transpose) :=
  ⟨rfl, rfl, fun _ _ h => (dualMap_saddle_val X h).symm⟩

/-! ### 2.2 Ordinary Morse lattice generation (`MorseGeneration`) -/

section MorseLattice

/-- `IsMorseFoam` is closed under negation. -/
theorem isMorseFoam_neg {C E E' : Type} [Fintype E] [DecidableEq E]
    [Fintype E'] [DecidableEq E'] {W : Web C E} {W' : Web C E'} {d : ℤ}
    {M : Matrix (E → Bool) (E' → Bool) R} (h : IsMorseFoam P k W W' d M) :
    IsMorseFoam P k W W' d (-M) := by
  simpa using h.smul (-1 : k)

/-- `IsMorseFoam` is closed under subtraction. -/
theorem isMorseFoam_sub {C E E' : Type} [Fintype E] [DecidableEq E]
    [Fintype E'] [DecidableEq E'] {W : Web C E} {W' : Web C E'} {d : ℤ}
    {M N : Matrix (E → Bool) (E' → Bool) R}
    (hM : IsMorseFoam P k W W' d M) (hN : IsMorseFoam P k W W' d N) :
    IsMorseFoam P k W W' d (M - N) := by
  rw [sub_eq_add_neg]
  exact hM.add (isMorseFoam_neg hN)

/-- `IsMorseFoam` is closed under finite sums. -/
theorem isMorseFoam_finset_sum {ι C E E' : Type} [Fintype E] [DecidableEq E]
    [Fintype E'] [DecidableEq E'] {W : Web C E} {W' : Web C E'} {d : ℤ}
    (s : Finset ι) (f : ι → Matrix (E → Bool) (E' → Bool) R)
    (hf : ∀ i ∈ s, IsMorseFoam P k W W' d (f i)) :
    IsMorseFoam P k W W' d (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa only [Finset.sum_empty] using IsMorseFoam.zero (P := P) (k := k) W W' d
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- Reflection is an equivalence on `IsMorseFoam`. -/
theorem isMorseFoam_transpose_iff {C E E' : Type} [Fintype E] [DecidableEq E]
    [Fintype E'] [DecidableEq E'] {W : Web C E} {W' : Web C E'} {d : ℤ}
    {M : Matrix (E → Bool) (E' → Bool) R} :
    IsMorseFoam P k W W' d M ↔ IsMorseFoam P k W' W d M.transpose :=
  ⟨IsMorseFoam.transpose, fun h => by simpa only [Matrix.transpose_transpose] using h.transpose⟩

/-- Every ordinary Morse foam is supported on admissible colourings with matching boundaries. -/
theorem isMorseFoam_supported {C E E' : Type} [Fintype E] [DecidableEq E]
    [Fintype E'] [DecidableEq E'] {W : Web C E} {W' : Web C E'} {d : ℤ}
    {M : Matrix (E → Bool) (E' → Bool) R} (h : IsMorseFoam P k W W' d M) :
    Web.Supported W W' M :=
  h.isFoam.supported

/-- Every morphism in `FoamCat` has an ordinary Morse presentation without planar constructors. -/
theorem foamCat_hom_isMorseFoam {C : Type} {X Y : FoamCat P k C} (f : X ⟶ Y) :
    IsMorseFoam P k X.web Y.web (Y.shift - X.shift) f.val :=
  f.property.isMorseFoam

/-- Conversely, every ordinary Morse presentation of degree `Y.shift - X.shift` defines an actual
`FoamCat` morphism `X ⟶ Y`. -/
def homOfMorseFoam {C : Type} {X Y : FoamCat P k C}
    {M : Matrix (X.E → Bool) (Y.E → Bool) R}
    (h : IsMorseFoam P k X.web Y.web (Y.shift - X.shift) M) : X ⟶ Y :=
  FoamCat.homMk M h.isFoam

/-- `homOfMorseFoam` retains the exact underlying matrix. -/
@[simp] theorem homOfMorseFoam_val {C : Type} {X Y : FoamCat P k C}
    {M : Matrix (X.E → Bool) (Y.E → Bool) R}
    (h : IsMorseFoam P k X.web Y.web (Y.shift - X.shift) M) :
    (homOfMorseFoam h).val = M := rfl

/-- The `FoamCat` Hom lattice `foamSub P k W V d` coincides identically with the set of ordinary
Morse foams of degree `d`. -/
theorem mem_foamSub_iff_isMorseFoam {C E F : Type} [Fintype E] [DecidableEq E]
    [Fintype F] [DecidableEq F] {W : Web C E} {V : Web C F} {d : ℤ}
    (M : Matrix (E → Bool) (F → Bool) R) :
    M ∈ foamSub P k W V d ↔ IsMorseFoam P k W V d M :=
  isFoam_iff_isMorseFoam

end MorseLattice

/-! ### 2.3 Integral closed states, Frobenius trace & degree-zero span (`ClosedStates`) -/

section ClosedStatesAlgebra

/-- `Pigments.dotTrace` evaluates to `0` on `1` (undotted circle cap vanishes). -/
theorem dotTrace_one {E : Type} :
    P.dotTrace (E := E) 1 = 0 := by
  classical
  have h := P.dotTrace_squarefree (E := E) 0 ∅
  simpa using h

/-- `Pigments.dotTrace` evaluates to `1` on `P.dot none` (dotted circle cap is `1`). -/
theorem dotTrace_dot_none {E : Type} :
    P.dotTrace (P.dot (none : Option E)) = 1 := by
  classical
  have h := P.dotTrace_squarefree (E := E) 0 {none}
  simpa using h

omit [Invertible (2 : R)] in
/-- `Pigments.dotTrace` is `0` on any dot polynomial pulled back from the ambient web `E`
(an undotted circle cap kills ambient polynomials). -/
theorem dotTrace_colourPull_some {E : Type} (g : ColFun E R) :
    P.dotTrace (Pigments.colourPull (k := k) (some : E → Option E) g) = 0 := by
  funext σ
  change (((P.r false)⁻¹ : Rˣ) : R) ^ 2 * g (Web.extend false σ ∘ some) +
    (((P.r true)⁻¹ : Rˣ) : R) ^ 2 * g (Web.extend true σ ∘ some) = 0
  rw [Web.extend_comp_some, Web.extend_comp_some]
  linear_combination g σ * P.inv_sq_add_inv_sq

/-- `Pigments.dotTrace` extracts `g` identically from `P.dot none * colourPull some g`
(a dotted circle cap acts as the identity on ambient polynomials). -/
theorem dotTrace_dot_none_mul_colourPull_some {E : Type} (g : ColFun E R) :
    P.dotTrace (P.dot (none : Option E) * Pigments.colourPull (k := k) (some : E → Option E) g) =
      g := by
  funext σ
  change (((P.r false)⁻¹ : Rˣ) : R) ^ 2 *
      (P.dot none (Web.extend false σ) * g (Web.extend false σ ∘ some)) +
    (((P.r true)⁻¹ : Rˣ) : R) ^ 2 *
      (P.dot none (Web.extend true σ) * g (Web.extend true σ ∘ some)) = g σ
  rw [Web.extend_comp_some, Web.extend_comp_some]
  have hf := P.inv_sq_mul_dot false σ
  have ht := P.inv_sq_mul_dot true σ
  have hsum : (((P.r false)⁻¹ : Rˣ) : R) ^ 2 * P.dot none (Web.extend false σ) +
      (((P.r true)⁻¹ : Rˣ) : R) ^ 2 * P.dot none (Web.extend true σ) = 1 := by
    rw [hf, ht, invOf_two_add_invOf_two]
  linear_combination g σ * hsum

/-- The constant `1` belongs to `squarefreeDotDegree 0`. -/
theorem one_mem_squarefreeDotDegree {E : Type} :
    (1 : ColFun E R) ∈ P.squarefreeDotDegree (k := k) 0 := by
  have h := P.monomial_mem_squarefreeDotDegree (E := E) (k := k) [] 0
  simpa using h

/-- A single dot belongs to `squarefreeDotDegree 1`. -/
theorem dot_mem_squarefreeDotDegree {E : Type} (p : E) :
    P.dot p ∈ P.squarefreeDotDegree (k := k) 1 := by
  have h := P.dot_mul_mem_squarefreeDotDegree (k := k) p (one_mem_squarefreeDotDegree (P := P))
  simpa using h

/-- `P.tee` belongs to `squarefreeDotDegree 2`. -/
theorem tee_mem_squarefreeDotDegree {E : Type} :
    (P.tee : ColFun E R) ∈ P.squarefreeDotDegree (k := k) 2 := by
  have h := P.tee_mul_mem_squarefreeDotDegree (k := k)
    (one_mem_squarefreeDotDegree (P := P) (E := E))
  simpa using h

/-- `Pigments.closedDegree` vanishes strictly below `-(orbitCount π)`. -/
theorem closedDegree_eq_bot_of_lt {E : Type} [Fintype E] (π : Perm E) {q : ℤ}
    (hq : q < -(TauCeti.orbitCount π : ℤ)) :
    P.closedDegree (k := k) π q = ⊥ := by
  classical
  rw [Pigments.closedDegree, iSup_eq_bot]
  intro n
  rw [ite_eq_right (by omega)]

/-- `Pigments.closedDegree` vanishes whenever `q + orbitCount π` is odd. -/
theorem closedDegree_eq_bot_of_odd {E : Type} [Fintype E] (π : Perm E) {q : ℤ}
    (hq : (q + (TauCeti.orbitCount π : ℤ)) % 2 ≠ 0) :
    P.closedDegree (k := k) π q = ⊥ := by
  classical
  rw [Pigments.closedDegree, iSup_eq_bot]
  intro n
  rw [ite_eq_right]
  intro h
  apply hq
  have : q + (TauCeti.orbitCount π : ℤ) = 2 * (n : ℤ) := by omega
  rw [this]
  omega

/-- Membership in the lowest closed-state degree is equivalent to being a `k`-multiple of
`P.lam π`. -/
theorem mem_closedDegree_low_iff {E : Type} [Fintype E] (π : Perm E) (f : ColFun E R) :
    f ∈ P.closedDegree (k := k) π (-(TauCeti.orbitCount π : ℤ)) ↔
      ∃ c : k, c • P.lam π = f := by
  rw [P.closedDegree_low_eq_span, Submodule.mem_span_singleton]

omit [Invertible (2 : R)] in
/-- `stateAction` is functorial in matrix multiplication (contravariant order `M ⬝ N`). -/
theorem stateAction_comp {E F G : Type} [Fintype E] [DecidableEq E]
    [Fintype F] [DecidableEq F]
    (M : Matrix (E → Bool) (F → Bool) R) (N : Matrix (F → Bool) (G → Bool) R)
    (v : ColFun E R) :
    stateAction (k := k) (M ⬝ N) v = stateAction (k := k) N (stateAction (k := k) M v) := by
  simp [stateAction, Matrix.vecMul_vecMul]

omit [Invertible (2 : R)] in
/-- `stateAction` of the zero matrix is zero. -/
@[simp] theorem stateAction_zero {E F : Type} [Fintype E] [DecidableEq E]
    (v : ColFun E R) :
    stateAction (k := k) (0 : Matrix (E → Bool) (F → Bool) R) v = 0 := by
  simp [stateAction]

omit [Invertible (2 : R)] in
/-- `stateAction` is additive in the matrix argument. -/
theorem stateAction_add {E F : Type} [Fintype E] [DecidableEq E]
    (M N : Matrix (E → Bool) (F → Bool) R) (v : ColFun E R) :
    stateAction (k := k) (M + N) v = stateAction (k := k) M v + stateAction (k := k) N v := by
  simp [stateAction]

omit [Invertible (2 : R)] in
/-- **Undotted sphere relation on closed states**: birthing a circle and immediately capping it
annihilates every closed-web state `P.lam W.next * g`. -/
theorem stateAction_birth_death {E : Type} [Fintype E] [DecidableEq E]
    (W : Web Empty E) (g : ColFun E R) :
    stateAction (k := k) (W.birthMat P ⬝ W.deathMat P) (P.lam W.next * g) = 0 := by
  rw [stateAction_comp, stateAction_birth, stateAction_death,
    dotTrace_colourPull_some (P := P) (k := k), mul_zero]

/-- **Dotted sphere relation on closed states**: birthing a circle, placing a dot on it, and
capping it acts as the identity on every closed-web state `P.lam W.next * g`. -/
theorem stateAction_birth_dot_death {E : Type} [Fintype E] [DecidableEq E]
    (W : Web Empty E) (g : ColFun E R) :
    stateAction (k := k) (W.birthMat P ⬝ W.addCircle.dotMat P none ⬝ W.deathMat P)
      (P.lam W.next * g) = P.lam W.next * g := by
  rw [stateAction_comp, stateAction_comp, stateAction_birth, stateAction_dot,
    show Pigments.colourPull (k := k) (some : E → Option E) g * P.dot none =
      P.dot none * Pigments.colourPull (k := k) (some : E → Option E) g by ring,
    stateAction_death, dotTrace_dot_none_mul_colourPull_some (P := P) (k := k)]

/-- **Closed-state preservation under reflection**: if a closed foam `M` has degree `d`, then
its transpose `M.transpose` maps `closedDegree V.next q` into `closedDegree W.next (q + d)`. -/
theorem closedStates_transpose {E F : Type} [Fintype E] [DecidableEq E]
    [Fintype F] [DecidableEq F] {W : Web Empty E} {V : Web Empty F} {d : ℤ}
    {M : Matrix (E → Bool) (F → Bool) R} (h : IsFoam P k W V d M) (q : ℤ) :
    (P.closedDegree (k := k) V.next q).map (stateAction (k := k) M.transpose) ≤
      P.closedDegree (k := k) W.next (q + d) :=
  h.transpose.closedStates q

/-- Degree-zero endomorphisms of a fully cut matching in `FoamCat` are integral `k`-scalar
multiples of the identity morphism. -/
theorem degree_zero_matching_hom_span {E : Type} [Fintype E] [DecidableEq E]
    (a : Arc P k E) (n : ℤ) (f : MatchingModel.obj P a n ⟶ MatchingModel.obj P a n) :
    ∃ c : k, f = c • 𝟙 (MatchingModel.obj P a n) := by
  have hdeg : (MatchingModel.obj P a n).shift - (MatchingModel.obj P a n).shift = 0 := sub_self _
  obtain ⟨c, hc⟩ := degree_zero_matching_span (P := P) (k := k) a.perm (f.property.of_eq hdeg)
  exact ⟨c, Subtype.ext hc⟩

/-- Transposing a degree-zero matching endomorphism fixes it identically, because it is an
integral scalar multiple of the diagonal projector. -/
theorem degree_zero_matching_symmetric {E : Type} [Fintype E] [DecidableEq E]
    (a : Perm E) {M : Matrix (E → Bool) (E → Bool) R}
    (h : IsFoam P k (MatchingModel.web a) (MatchingModel.web a) 0 M) :
    M.transpose = M := by
  obtain ⟨c, rfl⟩ := degree_zero_matching_span a h
  simp [Web.proj, Matrix.transpose_smul, Matrix.diagonal_transpose]

end ClosedStatesAlgebra

/-! ### 2.4 Integral closed cups and the undeformed matching bend (`ClosedCup`) -/

section ClosedCupAndBend

/-- The simultaneous closed cup is an ordinary Morse foam (no planar constructors required). -/
theorem isMorseFoam_closedCup (E : Type) [Fintype E] [DecidableEq E] :
    IsMorseFoam P k (closedIdentityWeb (E := Empty)) (closedIdentityWeb (E := E))
      (-(Fintype.card E : ℤ)) (fun _ σ => P.lam (1 : Perm E) σ) := by
  have h : IsFoam P k (closedIdentityWeb (E := Empty)) (closedIdentityWeb (E := E))
      (-(Fintype.card E : ℤ)) (fun _ σ => P.lam (1 : Perm E) σ) := by
    convert isFoam_closedCup (k := k) P E
  exact h.isMorseFoam

omit [CommRing k] [Algebra k R] [Invertible (2 : R)] in
/-- Rounding a matching against itself yields `closedIdentityWeb`. -/
@[simp] theorem roundedWeb_self {E : Type} (a : Arc P k E) :
    roundedWeb P a a = closedIdentityWeb (E := E) := by
  apply Web.ext
  · change a.perm⁻¹ * a.perm = 1
    exact inv_mul_cancel _
  · exact Subsingleton.elim _ _

omit [CommRing k] [Algebra k R] [Invertible (2 : R)] in
/-- The cycle count of `roundedWeb P a a` is `Fintype.card E`. -/
theorem roundedWeb_self_orbitCount {E : Type} [Fintype E] (a : Arc P k E) :
    TauCeti.orbitCount (roundedWeb P a a).next = Fintype.card E := by
  rw [roundedWeb_self]
  change TauCeti.orbitCount (1 : Perm E) = Fintype.card E
  simp [TauCeti.orbitCount_one, Nat.card_eq_fintype_card]

/-- The bundled closed cup as an element of `foamSub`. -/
def closedCupFoam {E : Type} [Fintype E] [DecidableEq E] :
    foamSub P k (closedIdentityWeb (E := Empty)) (closedIdentityWeb (E := E))
      (-(Fintype.card E : ℤ)) :=
  ⟨fun _ σ => P.lam (1 : Perm E) σ,
    show IsFoam P k _ _ _ _ by convert isFoam_closedCup (k := k) P E⟩

/-- Bending the identity projector on `web a.perm` produces the closed cup `lam 1`. -/
theorem bendFoam_id {E : Type} [Fintype E] [DecidableEq E] (a : Arc P k E) :
    (bendFoam P a a 0 ⟨(MatchingModel.web a.perm).proj, IsFoam.id _⟩).val =
      fun _ σ => P.lam (1 : Perm E) σ := by
  ext _ σ
  change P.lam (1 : Perm E) σ * (MatchingModel.web a.perm).proj σ σ = P.lam (1 : Perm E) σ
  rw [Web.proj_apply_self, Web.chi_pos (MatchingModel.adm a.perm σ), mul_one]

/-- Unbending the closed cup on `roundedWeb P a a` recovers the identity projector on
`web a.perm`. -/
theorem unbendFoam_closedCup {E : Type} [Fintype E] [DecidableEq E] (a : Arc P k E) :
    (unbendFoam P a a 0
      ⟨fun _ σ => P.lam (1 : Perm E) σ, show IsFoam P k _ _ _ _ by
        rw [roundedWeb_self, zero_sub]
        convert isFoam_closedCup (k := k) P E⟩).val =
      (MatchingModel.web a.perm).proj := by
  have hcup : IsFoam P k (closedIdentityWeb (E := Empty)) (roundedWeb P a a)
      (0 - Fintype.card E) (fun _ σ => P.lam (1 : Perm E) σ) := by
    rw [roundedWeb_self, zero_sub]
    convert isFoam_closedCup (k := k) P E
  have hb : bendFoam P a a 0 ⟨(MatchingModel.web a.perm).proj, IsFoam.id _⟩ =
      ⟨fun _ σ => P.lam (1 : Perm E) σ, hcup⟩ :=
    Subtype.ext (bendFoam_id (P := P) (k := k) a)
  have hu := congrArg Subtype.val (unbendFoam_bendFoam P a a 0
    ⟨(MatchingModel.web a.perm).proj, IsFoam.id _⟩)
  rwa [hb] at hu

/-- Explicit matrix formula for `bendFoamEquiv`. -/
@[simp] theorem bendFoamEquiv_val {E : Type} [Fintype E] [DecidableEq E]
    (a b : Arc P k E) (d : ℤ)
    (M : foamSub P k (MatchingModel.web a.perm) (MatchingModel.web b.perm) d) :
    (bendFoamEquiv P a b d M).val = fun _ σ => decode (k := k) P M.val σ := rfl

/-- Explicit matrix formula for `(bendFoamEquiv P a b d).symm`. -/
@[simp] theorem bendFoamEquiv_symm_val {E : Type} [Fintype E] [DecidableEq E]
    (a b : Arc P k E) (d : ℤ)
    (N : foamSub P k (closedIdentityWeb (E := Empty)) (roundedWeb P a b) (d - Fintype.card E)) :
    ((bendFoamEquiv P a b d).symm N).val = encode (k := k) P (N.val (fun x => nomatch x)) := rfl

/-- Every generated vacuum row into `roundedWeb P a a` of degree `-card E` is an integral
`k`-scalar multiple of `lam 1`. -/
theorem closed_cup_degree_span {E : Type} [Fintype E] [DecidableEq E] (a : Arc P k E)
    (N : foamSub P k (closedIdentityWeb (E := Empty)) (roundedWeb P a a) (0 - Fintype.card E)) :
    ∃ c : k, N.val = c • (fun (_ : Empty → Bool) σ => P.lam (1 : Perm E) σ) := by
  let M := unbendFoam P a a 0 N
  obtain ⟨c, hc⟩ := degree_zero_matching_span a.perm M.property
  refine ⟨c, ?_⟩
  have hM : unbendFoam P a a 0 N = c • (⟨(MatchingModel.web a.perm).proj, IsFoam.id _⟩ :
      foamSub P k (MatchingModel.web a.perm) (MatchingModel.web a.perm) 0) :=
    Subtype.ext hc
  have hbu := congrArg Subtype.val (bendFoam_unbendFoam P a a 0 N)
  rw [hM, map_smul] at hbu
  rw [← hbu]
  ext _ σ
  change c • (bendFoam P a a 0 ⟨(MatchingModel.web a.perm).proj, IsFoam.id _⟩).val _ σ =
    c • P.lam (1 : Perm E) σ
  rw [bendFoam_id (P := P) (k := k) a]

/-- The composite linear equivalence combining `arcFoamEquiv` (`MatchingSpanning`) and
`bendFoamEquiv` (`ClosedCup`). -/
def arcToClosedCupEquiv {E : Type} [Fintype E] [DecidableEq E]
    (a b : Arc P k E) (d : ℤ) :
    arcDegree P a b d ≃ₗ[k]
      foamSub P k (closedIdentityWeb (E := Empty)) (roundedWeb P a b) (d - Fintype.card E) :=
  (arcFoamEquiv P a b d).trans (bendFoamEquiv P a b d)

/-- `arcToClosedCupEquiv` places an arc element directly into the vacuum row without changing its
values on colourings. -/
theorem arcToClosedCupEquiv_val {E : Type} [Fintype E] [DecidableEq E]
    (a b : Arc P k E) (d : ℤ) (f : arcDegree P a b d) :
    (arcToClosedCupEquiv (P := P) a b d f).val = fun _ σ => f.val σ := by
  ext _ σ
  change decode (k := k) P (encode (k := k) P f.val) σ = f.val σ
  exact congrFun (decode_encode P f.val) σ

end ClosedCupAndBend

/-! ### 2.5 Section 2 Package: `MorseClosedStatesBendPackage` -/

/-- Bundled package for Section 2 unifying `Morse`, `MorseGeneration`, `ClosedCup`, and
`ClosedStates`. -/
structure MorseClosedStatesBendPackage
    (R : Type) [CommRing R] (P : Pigments R) (k : Type)
    [CommRing k] [Algebra k R] [Invertible (2 : R)] where
  /-- Every elementary `Morse` event connects crossingless degree-zero diagrams. -/
  morse_flat_deg_zero : ∀ {C : Type} {X Y : Diagram P k C}, Morse X Y →
    X.crossings = 0 ∧ Y.crossings = 0 ∧
    (∀ i, X.complex.deg i = 0) ∧ (∀ j, Y.complex.deg j = 0)
  /-- Ordinary Morse generation equals the full planar-generated foam lattice. -/
  foam_iff_morse : ∀ {C E E' : Type} [Fintype E] [DecidableEq E] [Fintype E'] [DecidableEq E']
    {W : Web C E} {W' : Web C E'} {d : ℤ} {M : Matrix (E → Bool) (E' → Bool) R},
    IsFoam P k W W' d M ↔ IsMorseFoam P k W W' d M
  /-- Every `FoamCat` morphism is an ordinary Morse foam. -/
  hom_isMorse : ∀ {C : Type} {X Y : FoamCat P k C} (f : X ⟶ Y),
    IsMorseFoam P k X.web Y.web (Y.shift - X.shift) f.val
  /-- Undotted and dotted Frobenius trace sphere relations on closed states. -/
  sphere_zero : ∀ {E : Type} [Fintype E] [DecidableEq E] (W : Web Empty E) (g : ColFun E R),
    stateAction (k := k) (W.birthMat P ⬝ W.deathMat P) (P.lam W.next * g) = 0
  sphere_dot_one : ∀ {E : Type} [Fintype E] [DecidableEq E] (W : Web Empty E) (g : ColFun E R),
    stateAction (k := k) (W.birthMat P ⬝ W.addCircle.dotMat P none ⬝ W.deathMat P)
      (P.lam W.next * g) = P.lam W.next * g
  /-- Closed foams preserve `Pigments.closedDegree` (both forward and transposed). -/
  closed_states_preserve : ∀ {E F : Type} [Fintype E] [DecidableEq E] [Fintype F] [DecidableEq F]
    {W : Web Empty E} {V : Web Empty F} {d : ℤ} {M : Matrix (E → Bool) (F → Bool) R},
    IsFoam P k W V d M → ∀ q : ℤ,
      (P.closedDegree (k := k) W.next q).map (stateAction (k := k) M) ≤
        P.closedDegree (k := k) V.next (q + d)
  /-- Lowest-degree closed state lattice equals the undotted line `span {lam π}`. -/
  closed_low_span : ∀ {E : Type} [Fintype E] (π : Perm E),
    P.closedDegree (k := k) π (-(TauCeti.orbitCount π : ℤ)) = Submodule.span k {P.lam π}
  /-- Degree-zero matching endomorphism spanning. -/
  deg_zero_matching_span : ∀ {E : Type} [Fintype E] [DecidableEq E] (a : Perm E)
    {M : Matrix (E → Bool) (E → Bool) R},
    IsFoam P k (MatchingModel.web a) (MatchingModel.web a) 0 M →
      ∃ c : k, M = c • (MatchingModel.web a).proj
  /-- Integral closed cup is an ordinary Morse foam. -/
  closed_cup_morse : ∀ (E : Type) [Fintype E] [DecidableEq E],
    IsMorseFoam P k (closedIdentityWeb (E := Empty)) (closedIdentityWeb (E := E))
      (-(Fintype.card E : ℤ)) (fun _ σ => P.lam (1 : Perm E) σ)
  /-- Integral undeformed matching bend equivalence and vacuum-row recovery. -/
  bendEquiv : ∀ {E : Type} [Fintype E] [DecidableEq E] (a b : Arc P k E) (d : ℤ),
    foamSub P k (MatchingModel.web a.perm) (MatchingModel.web b.perm) d ≃ₗ[k]
      foamSub P k (closedIdentityWeb (E := Empty)) (roundedWeb P a b) (d - Fintype.card E)
  bend_id_eq_cup : ∀ {E : Type} [Fintype E] [DecidableEq E] (a : Arc P k E),
    (bendFoam P a a 0 ⟨(MatchingModel.web a.perm).proj, IsFoam.id _⟩).val =
      fun _ σ => P.lam (1 : Perm E) σ

/-- Constructive builder for `MorseClosedStatesBendPackage`. -/
def MorseClosedStatesBendPackage.build
    (R : Type) [CommRing R] (P : Pigments R) (k : Type)
    [CommRing k] [Algebra k R] [Invertible (2 : R)] :
    MorseClosedStatesBendPackage R P k where
  morse_flat_deg_zero := fun m =>
    ⟨(morse_crossings_zero m).1, (morse_crossings_zero m).2,
     (morse_deg_zero m).1, (morse_deg_zero m).2⟩
  foam_iff_morse := isFoam_iff_isMorseFoam
  hom_isMorse := foamCat_hom_isMorseFoam
  sphere_zero := stateAction_birth_death
  sphere_dot_one := stateAction_birth_dot_death
  closed_states_preserve := fun h q => h.closedStates q
  closed_low_span := fun π => P.closedDegree_low_eq_span π
  deg_zero_matching_span := fun {_ _ _} a {_} h => degree_zero_matching_span a h
  closed_cup_morse := isMorseFoam_closedCup
  bendEquiv := bendFoamEquiv P
  bend_id_eq_cup := bendFoam_id

end MorseClosedStatesBend

/-! ## Section 3: Chain-Level Hom Retractions & Matching Deformation Retracts -/

section HomRetractionSection

/-! ### 3.1 `Cx.homSandwich` functoriality and split retractions (`HomRetraction`) -/

section CategoricalHomRetraction

universe u

variable {k : Type} {A : Type u} [CommRing k] [Category.{0} A] [Preadditive A] [Linear k A]

/-- Explicit matrix action of `Cx.homSandwich a b`. -/
@[simp] theorem homSandwich_apply {K K' L L' : Cx A} (a : K' ⟶ K) (b : L ⟶ L')
    (x : K.X ⟶ L.X) :
    (Cx.homSandwich (k := k) a b).f x = (a.f ≫ x) ≫ b.f := rfl

/-- Sandwiching with identity chain maps acts as the identity on `homComplex₀`. -/
theorem homSandwich_id (K L : Cx A) (x : K.X ⟶ L.X) :
    (Cx.homSandwich (k := k) (𝟙 K) (𝟙 L)).f x = x := by
  change (Cx.Hom.f (𝟙 K) ≫ x) ≫ Cx.Hom.f (𝟙 L) = x
  rw [Cx.id_f, Cx.id_f, Category.id_comp, Category.comp_id]

/-- `Cx.homSandwich` is contravariant in the first slot and covariant in the second slot. -/
theorem homSandwich_comp {K'' K' K L L' L'' : Cx A}
    (a' : K'' ⟶ K') (a : K' ⟶ K) (b : L ⟶ L') (b' : L' ⟶ L'') (x : K.X ⟶ L.X) :
    (Cx.homSandwich (k := k) a' b').f ((Cx.homSandwich (k := k) a b).f x) =
      (Cx.homSandwich (k := k) (a' ≫ a) (b ≫ b')).f x := by
  change (a'.f ≫ ((a.f ≫ x) ≫ b.f)) ≫ b'.f = ((a'.f ≫ a.f) ≫ x) ≫ (b.f ≫ b'.f)
  simp only [Category.assoc]

/-- Any `GComplex` concentrated in homological degree `0` has identically zero differential. -/
theorem gcomplex_d_eq_zero_of_concentrated {C : GComplex k}
    (hC : ∀ h q : ℤ, h ≠ 0 → C.deg h q = ⊥) : C.d = 0 := by
  apply C.hom_ext
  intro h q x hx
  by_cases hh : h = 0
  · subst hh
    have hd := C.d_deg 0 q x hx
    simpa only [zero_add, hC 1 q one_ne_zero, Submodule.mem_bot, LinearMap.zero_apply] using hd
  · have hx0 : x = 0 := by simpa only [hC h q hh, Submodule.mem_bot] using hx
    simp [hx0]

/-- If `K` and `L` live in homological degree zero, the differential on `homComplex₀ K L` is
identically zero. -/
theorem homComplex₀_d_eq_zero {K L : Cx A}
    (hK : ∀ i, K.deg i = 0) (hL : ∀ j, L.deg j = 0) :
    (Cx.homComplex₀ (k := k) K L).d = 0 :=
  gcomplex_d_eq_zero_of_concentrated fun _ _ hh => Cx.homComplex₀_deg_eq_bot hK hL hh

/-- Any homotopy equivalence into a single-term degree-zero complex splits strictly. -/
theorem inv_hom_eq_id_of_single {K : Cx A} {X : A} (e : Cx.HEquiv K (Cx.single X 0)) :
    e.inv ≫ e.hom = 𝟙 (Cx.single X 0) :=
  Cx.inv_hom_eq_id_of_deg_zero e (fun _ => rfl)

/-- The projection of `Cx.homDeformationRetractOfSplit` is a quasi-isomorphism. -/
theorem homDeformationRetractOfSplit_quasiIso {K K' L L' : Cx A}
    (e : Cx.HEquiv K K') (f : Cx.HEquiv L L')
    (hK : e.inv ≫ e.hom = 𝟙 K') (hL : f.inv ≫ f.hom = 𝟙 L') :
    (Cx.homDeformationRetractOfSplit (k := k) e f hK hL).project.QuasiIso :=
  (Cx.homDeformationRetractOfSplit (k := k) e f hK hL).project_quasiIso

/-- For degree-zero models `K', L'`, the projection of `Cx.homDeformationRetract` is a
quasi-isomorphism, cohomology of `homComplex₀ K L` vanishes off `h = 0`, and a closed cochain
is exact iff its projection vanishes. -/
theorem homDeformationRetract_cohomology_and_exactness {K K' L L' : Cx A}
    (e : Cx.HEquiv K K') (f : Cx.HEquiv L L')
    (hK : ∀ i, K'.deg i = 0) (hL : ∀ j, L'.deg j = 0) :
    let r := Cx.homDeformationRetract (k := k) e f hK hL
    r.project.QuasiIso ∧
    (∀ h q : ℤ, h ≠ 0 → (Cx.homComplex₀ (k := k) K L).Hdeg h q = ⊥) ∧
    (∀ x, (Cx.homComplex₀ (k := k) K L).d x = 0 →
      (r.project.f x = 0 ↔ ∃ y, (Cx.homComplex₀ (k := k) K L).d y = x)) := by
  let r := Cx.homDeformationRetract (k := k) e f hK hL
  refine ⟨r.project_quasiIso,
    fun h q hh => r.cohomology_eq_bot (fun _ _ hh' => Cx.homComplex₀_deg_eq_bot hK hL hh') hh,
    fun x hx => r.project_eq_zero_iff (homComplex₀_d_eq_zero hK hL) hx⟩

/-- Two homogeneous primitives in nonzero degree for `homComplex₀ K L` differ by a homogeneous
coboundary when `K, L` retract onto degree-zero models. -/
theorem homDeformationRetract_primitive_difference {K K' L L' : Cx A}
    (e : Cx.HEquiv K K') (f : Cx.HEquiv L L')
    (hK : ∀ i, K'.deg i = 0) (hL : ∀ j, L'.deg j = 0)
    {h q : ℤ} (hh : h ≠ 0) {x y : (Cx.homComplex₀ (k := k) K L).V}
    (hx : x ∈ (Cx.homComplex₀ (k := k) K L).deg h q)
    (hy : y ∈ (Cx.homComplex₀ (k := k) K L).deg h q)
    (hd : (Cx.homComplex₀ (k := k) K L).d x = (Cx.homComplex₀ (k := k) K L).d y) :
    let r := Cx.homDeformationRetract (k := k) e f hK hL
    r.homotopy (x - y) ∈ (Cx.homComplex₀ (k := k) K L).deg (h - 1) q ∧
      (Cx.homComplex₀ (k := k) K L).d (r.homotopy (x - y)) = x - y :=
  (Cx.homDeformationRetract (k := k) e f hK hL).primitive_difference
    (fun _ _ hh' => Cx.homComplex₀_deg_eq_bot hK hL hh') hh hx hy hd

end CategoricalHomRetraction

/-! ### 3.2 Bigraded sums, all-quantum equivariant, reduced & matching Hom retracts -/

section QuantumAndMatchingRetraction

variable {R : Type} [CommRing R] {P : Pigments R} {k : Type}
  [CommRing k] [Algebra k R] [Invertible (2 : R)]

/-- The projection of a bigraded sum of deformation retracts is a quasi-isomorphism. -/
theorem sum_deformationRetract_quasiIso {I : Type} {A B : I → GComplex k}
    (r : ∀ i, GComplex.DeformationRetract (A i) (B i)) :
    (GComplex.DeformationRetract.sum r).project.QuasiIso :=
  (GComplex.DeformationRetract.sum r).project_quasiIso

/-- Inclusion into a summand commutes with the projection of `GComplex.DeformationRetract.sum`. -/
theorem sum_deformationRetract_project_incl {I : Type} {A B : I → GComplex k}
    (r : ∀ i, GComplex.DeformationRetract (A i) (B i)) (i : I) (x : (A i).V) :
    (GComplex.DeformationRetract.sum r).project.f (GComplex.sumIncl A i x) =
      GComplex.sumIncl B i ((r i).project.f x) := by
  classical
  exact DirectSum.lmap_lof (fun j => (r j).project.f) i x

/-- Inclusion into a summand commutes with the embedding of `GComplex.DeformationRetract.sum`. -/
theorem sum_deformationRetract_embed_incl {I : Type} {A B : I → GComplex k}
    (r : ∀ i, GComplex.DeformationRetract (A i) (B i)) (i : I) (x : (B i).V) :
    (GComplex.DeformationRetract.sum r).embed.f (GComplex.sumIncl B i x) =
      GComplex.sumIncl A i ((r i).embed.f x) := by
  classical
  exact DirectSum.lmap_lof (fun j => (r j).embed.f) i x

/-- Inclusion into a summand commutes with the contracting homotopy of
`GComplex.DeformationRetract.sum`. -/
theorem sum_deformationRetract_homotopy_incl {I : Type} {A B : I → GComplex k}
    (r : ∀ i, GComplex.DeformationRetract (A i) (B i)) (i : I) (x : (A i).V) :
    (GComplex.DeformationRetract.sum r).homotopy (GComplex.sumIncl A i x) =
      GComplex.sumIncl A i ((r i).homotopy x) := by
  classical
  exact DirectSum.lmap_lof (fun j => (r j).homotopy) i x

/-- The all-quantum equivariant foam Hom complex between degree-zero models has identically zero
differential. -/
theorem foamCat_hom_d_eq_zero {E : Type} {M N : Cx (FoamCat P k E)}
    (hM : ∀ i, M.deg i = 0) (hN : ∀ j, N.deg j = 0) :
    (FoamCat.homComplex M N).d = 0 :=
  gcomplex_d_eq_zero_of_concentrated fun _ _ hh => FoamCat.hom_deg_eq_bot hM hN hh

/-- Full cohomological package for `FoamCat.homDeformationRetract`: quasi-isomorphism, vanishing
off homological degree `0`, and exactness detection by projection. -/
theorem foamCat_homDeformationRetract_laws {E : Type} {K L M N : Cx (FoamCat P k E)}
    (e : Cx.HEquiv K M) (f : Cx.HEquiv L N)
    (hM : ∀ i, M.deg i = 0) (hN : ∀ j, N.deg j = 0) :
    let r := FoamCat.homDeformationRetract e f hM hN
    r.project.QuasiIso ∧
    (∀ h q : ℤ, h ≠ 0 → (FoamCat.homComplex K L).Hdeg h q = ⊥) ∧
    (∀ x, (FoamCat.homComplex K L).d x = 0 →
      (r.project.f x = 0 ↔ ∃ y, (FoamCat.homComplex K L).d y = x)) := by
  let r := FoamCat.homDeformationRetract e f hM hN
  refine ⟨r.project_quasiIso,
    fun h q hh => r.cohomology_eq_bot (fun _ _ hh' => FoamCat.hom_deg_eq_bot hM hN hh') hh,
    fun x hx => r.project_eq_zero_iff (foamCat_hom_d_eq_zero hM hN) hx⟩

/-- The reduced foam Hom complex between degree-zero models has identically zero differential. -/
theorem foamCat_reduced_hom_d_eq_zero {E : Type} {M N : Cx (FoamCat P k E)}
    (hM : ∀ i, M.deg i = 0) (hN : ∀ j, N.deg j = 0) :
    (FoamCat.Reduced.homComplex M N).d = 0 :=
  gcomplex_d_eq_zero_of_concentrated fun _ _ hh => FoamCat.Reduced.hom_deg_eq_bot hM hN hh

/-- Full cohomological package for `FoamCat.Reduced.homDeformationRetract`: quasi-isomorphism,
vanishing off homological degree `0`, and exactness detection by projection. -/
theorem foamCat_reduced_homDeformationRetract_laws {E : Type} {K L M N : Cx (FoamCat P k E)}
    (e : Cx.HEquiv K M) (f : Cx.HEquiv L N)
    (hM : ∀ i, M.deg i = 0) (hN : ∀ j, N.deg j = 0) :
    let r := FoamCat.Reduced.homDeformationRetract e f hM hN
    r.project.QuasiIso ∧
    (∀ h q : ℤ, h ≠ 0 → (FoamCat.Reduced.homComplex K L).Hdeg h q = ⊥) ∧
    (∀ x, (FoamCat.Reduced.homComplex K L).d x = 0 →
      (r.project.f x = 0 ↔ ∃ y, (FoamCat.Reduced.homComplex K L).d y = x)) := by
  let r := FoamCat.Reduced.homDeformationRetract e f hM hN
  refine ⟨r.project_quasiIso,
    fun h q hh => r.cohomology_eq_bot
      (fun _ _ hh' => FoamCat.Reduced.hom_deg_eq_bot hM hN hh') hh,
    fun x hx => r.project_eq_zero_iff (foamCat_reduced_hom_d_eq_zero hM hN) hx⟩

/-- The `Arc₀.homComplex` model is concentrated in homological degree `0` and has zero
differential. -/
theorem arc0_homComplex_concentrated {E : Type} [Fintype E]
    (hT : Transcendental k P.teeVal) (a b : Arc P k E) :
    (Arc₀.homComplex hT a b).d = 0 ∧
    (∀ h q : ℤ, h ≠ 0 → (Arc₀.homComplex hT a b).deg h q = ⊥) := by
  refine ⟨rfl, fun h q hh => ?_⟩
  change (if h = 0 then Arc₀.homDeg hT a b q else ⊥) = ⊥
  rw [ite_eq_right hh]

/-- Full cohomological package for `MatchingModel.homDeformationRetract`: quasi-isomorphism onto
`Arc₀.homComplex`, vanishing off `h = 0`, and exactness detection by projection. -/
theorem matching_homDeformationRetract_laws {E : Type} [Fintype E] [DecidableEq E]
    (hT : Transcendental k P.teeVal) {K L : Cx (FoamCat P k E)} {a b : Arc P k E}
    (e : Cx.HEquiv K (matchingCx P a)) (f : Cx.HEquiv L (matchingCx P b)) :
    let r := MatchingModel.homDeformationRetract hT e f
    r.project.QuasiIso ∧
    (∀ h q : ℤ, h ≠ 0 → (FoamCat.Reduced.homComplex K L).Hdeg h q = ⊥) ∧
    (∀ x, (FoamCat.Reduced.homComplex K L).d x = 0 →
      (r.project.f x = 0 ↔ ∃ y, (FoamCat.Reduced.homComplex K L).d y = x)) := by
  let r := MatchingModel.homDeformationRetract hT e f
  have hconc := arc0_homComplex_concentrated hT a b
  refine ⟨r.project_quasiIso,
    fun h q hh => r.cohomology_eq_bot hconc.2 hh,
    fun x hx => r.project_eq_zero_iff hconc.1 hx⟩

/-- Any planar composition of homotopy equivalences into degree-zero complexes induces an
all-quantum Hom deformation retract onto the composed degree-zero models. -/
def composeHomDeformationRetract {C' C₁ C₂ : Type} (θ : Perm (C₁ ⊕ C₂)) (f : C' ↪ C₁ ⊕ C₂)
    {K₁ K₁' L₁ L₁' : Cx (FoamCat P k C₁)} {K₂ K₂' L₂ L₂' : Cx (FoamCat P k C₂)}
    (e₁ : Cx.HEquiv K₁ K₁') (e₂ : Cx.HEquiv K₂ K₂')
    (f₁ : Cx.HEquiv L₁ L₁') (f₂ : Cx.HEquiv L₂ L₂')
    (hK₁ : ∀ i, K₁'.deg i = 0) (hK₂ : ∀ j, K₂'.deg j = 0)
    (hL₁ : ∀ i, L₁'.deg i = 0) (hL₂ : ∀ j, L₂'.deg j = 0) :
    GComplex.DeformationRetract
      (FoamCat.homComplex (FoamCat.compose θ f K₁ K₂) (FoamCat.compose θ f L₁ L₂))
      (FoamCat.homComplex (FoamCat.compose θ f K₁' K₂') (FoamCat.compose θ f L₁' L₂')) :=
  FoamCat.homDeformationRetract
    (FoamCat.composeHEquiv θ f e₁ e₂)
    (FoamCat.composeHEquiv θ f f₁ f₂)
    (fun ij => by change K₁'.deg ij.1 + K₂'.deg ij.2 = 0; rw [hK₁ ij.1, hK₂ ij.2, add_zero])
    (fun ij => by change L₁'.deg ij.1 + L₂'.deg ij.2 = 0; rw [hL₁ ij.1, hL₂ ij.2, add_zero])

end QuantumAndMatchingRetraction

/-! ### 3.3 Section 3 Package: `HomRetractionPackage` -/

/-- Bundled package for Section 3 unifying `HomRetraction` across categorical `homComplex₀`,
bigraded `GComplex.sum`, all-quantum equivariant `FoamCat.homComplex`, reduced
`FoamCat.Reduced.homComplex`, and `MatchingModel.homDeformationRetract`. -/
structure HomRetractionPackage
    (R : Type) [CommRing R] (P : Pigments R) (k : Type)
    [CommRing k] [Algebra k R] [Invertible (2 : R)] where
  /-- All-quantum equivariant Hom deformation retract builder. -/
  equivariantRetract : ∀ {E : Type} {K L M N : Cx (FoamCat P k E)}
    (_ : Cx.HEquiv K M) (_ : Cx.HEquiv L N),
    (∀ i, M.deg i = 0) → (∀ j, N.deg j = 0) →
    GComplex.DeformationRetract (FoamCat.homComplex K L) (FoamCat.homComplex M N)
  /-- Reduced foam Hom deformation retract builder. -/
  reducedRetract : ∀ {E : Type} {K L M N : Cx (FoamCat P k E)}
    (_ : Cx.HEquiv K M) (_ : Cx.HEquiv L N),
    (∀ i, M.deg i = 0) → (∀ j, N.deg j = 0) →
    GComplex.DeformationRetract (FoamCat.Reduced.homComplex K L) (FoamCat.Reduced.homComplex M N)
  /-- Matching-model Hom deformation retract builder onto `Arc₀.homComplex`. -/
  matchingRetract : ∀ {E : Type} [Fintype E] [DecidableEq E]
    (hT : Transcendental k P.teeVal) {K L : Cx (FoamCat P k E)} {a b : Arc P k E},
    Cx.HEquiv K (matchingCx P a) → Cx.HEquiv L (matchingCx P b) →
    GComplex.DeformationRetract (FoamCat.Reduced.homComplex K L) (Arc₀.homComplex hT a b)
  /-- Equivariant Hom cohomology vanishing and exactness detection. -/
  equivariant_laws : ∀ {E : Type} {K L M N : Cx (FoamCat P k E)}
    (e : Cx.HEquiv K M) (f : Cx.HEquiv L N)
    (hM : ∀ i, M.deg i = 0) (hN : ∀ j, N.deg j = 0),
    let r := FoamCat.homDeformationRetract e f hM hN
    r.project.QuasiIso ∧
    (∀ h q : ℤ, h ≠ 0 → (FoamCat.homComplex K L).Hdeg h q = ⊥) ∧
    (∀ x, (FoamCat.homComplex K L).d x = 0 →
      (r.project.f x = 0 ↔ ∃ y, (FoamCat.homComplex K L).d y = x))
  /-- Reduced Hom cohomology vanishing and exactness detection. -/
  reduced_laws : ∀ {E : Type} {K L M N : Cx (FoamCat P k E)}
    (e : Cx.HEquiv K M) (f : Cx.HEquiv L N)
    (hM : ∀ i, M.deg i = 0) (hN : ∀ j, N.deg j = 0),
    let r := FoamCat.Reduced.homDeformationRetract e f hM hN
    r.project.QuasiIso ∧
    (∀ h q : ℤ, h ≠ 0 → (FoamCat.Reduced.homComplex K L).Hdeg h q = ⊥) ∧
    (∀ x, (FoamCat.Reduced.homComplex K L).d x = 0 →
      (r.project.f x = 0 ↔ ∃ y, (FoamCat.Reduced.homComplex K L).d y = x))
  /-- Matching-model Hom cohomology vanishing and exactness detection. -/
  matching_laws : ∀ {E : Type} [Fintype E] [DecidableEq E]
    (hT : Transcendental k P.teeVal) {K L : Cx (FoamCat P k E)} {a b : Arc P k E}
    (e : Cx.HEquiv K (matchingCx P a)) (f : Cx.HEquiv L (matchingCx P b)),
    let r := MatchingModel.homDeformationRetract hT e f
    r.project.QuasiIso ∧
    (∀ h q : ℤ, h ≠ 0 → (FoamCat.Reduced.homComplex K L).Hdeg h q = ⊥) ∧
    (∀ x, (FoamCat.Reduced.homComplex K L).d x = 0 →
      (r.project.f x = 0 ↔ ∃ y, (FoamCat.Reduced.homComplex K L).d y = x))

/-- Constructive builder for `HomRetractionPackage`. -/
def HomRetractionPackage.build
    (R : Type) [CommRing R] (P : Pigments R) (k : Type)
    [CommRing k] [Algebra k R] [Invertible (2 : R)] :
    HomRetractionPackage R P k where
  equivariantRetract := fun e f hM hN => FoamCat.homDeformationRetract e f hM hN
  reducedRetract := fun e f hM hN => FoamCat.Reduced.homDeformationRetract e f hM hN
  matchingRetract := fun {_ _ _} hT {_ _ _ _} e f => MatchingModel.homDeformationRetract hT e f
  equivariant_laws := foamCat_homDeformationRetract_laws
  reduced_laws := foamCat_reduced_homDeformationRetract_laws
  matching_laws := matching_homDeformationRetract_laws

end HomRetractionSection

/-! ## Section 4: Blue Endpoint Braids, Exterior Braid Cancellations & Marked Slide Prefixes -/

section BraidHomSlidePrefix

/-! ### 4.1 Braid letters, inverse words, blue orientations & alternating words
(`OutsideBraidWord`, `BlueEndpointBraid`) -/

section BraidWordAndEndpoint

/-- Inverting a braid letter twice recovers the original letter. -/
@[simp] theorem braidLetter_inverse_inverse {I : Type} (a : BraidLetter I) :
    a.inverse.inverse = a := by
  cases a with
  | mk i b => simp [BraidLetter.inverse]

/-- A braid letter is never equal to its own inverse (the sign bit flips). -/
theorem braidLetter_inverse_ne_self {I : Type} (a : BraidLetter I) :
    a.inverse ≠ a := by
  cases a with
  | mk i b =>
    intro h
    have hb := congrArg Prod.snd h
    cases b <;> simp [BraidLetter.inverse] at hb

/-- `inverseWord` reverses concatenation (anti-homomorphism). -/
theorem inverseWord_append {I : Type} (u v : List (BraidLetter I)) :
    BraidLetter.inverseWord (u ++ v) =
      BraidLetter.inverseWord v ++ BraidLetter.inverseWord u := by
  simp [BraidLetter.inverseWord]

/-- `inverseWord` is an involution on braid words. -/
@[simp] theorem inverseWord_involutive {I : Type} (w : List (BraidLetter I)) :
    BraidLetter.inverseWord (BraidLetter.inverseWord w) = w := by
  simp [BraidLetter.inverseWord, List.map_reverse, List.map_map, Function.comp_def]

/-- `inverseWord` preserves word length. -/
@[simp] theorem inverseWord_length {I : Type} (w : List (BraidLetter I)) :
    (BraidLetter.inverseWord w).length = w.length := by
  simp [BraidLetter.inverseWord]

/-- `inverseWord` of a singleton letter is its inverted singleton. -/
@[simp] theorem inverseWord_singleton {I : Type} (a : BraidLetter I) :
    BraidLetter.inverseWord [a] = [a.inverse] := rfl

/-- The empty braid word induces the identity endpoint permutation. -/
@[simp] theorem endpointPermutation_nil {n : ℕ} :
    BraidLetter.endpointPermutation ([] : List (BraidLetter (Fin n))) = 1 := rfl

/-- A single braid letter induces the adjacent transposition `swap a.1.castSucc a.1.succ`. -/
@[simp] theorem endpointPermutation_singleton {n : ℕ} (a : BraidLetter (Fin n)) :
    BraidLetter.endpointPermutation [a] = swap a.1.castSucc a.1.succ := by
  simp [BraidLetter.endpointPermutation]

/-- A braid word followed by its inverse word induces the identity endpoint permutation. -/
@[simp] theorem endpointPermutation_double_right {n : ℕ} (w : List (BraidLetter (Fin n))) :
    BraidLetter.endpointPermutation (w ++ BraidLetter.inverseWord w) = 1 := by
  rw [BraidLetter.endpointPermutation_append, BraidLetter.endpointPermutation_inverseWord,
    inv_mul_cancel]

/-- An inverse braid word followed by the original word induces the identity permutation. -/
@[simp] theorem endpointPermutation_double_left {n : ℕ} (w : List (BraidLetter (Fin n))) :
    BraidLetter.endpointPermutation (BraidLetter.inverseWord w ++ w) = 1 := by
  rw [BraidLetter.endpointPermutation_append, BraidLetter.endpointPermutation_inverseWord,
    mul_inv_cancel]

/-- Cancelling an interior doubled word `w ++ inverseWord w` preserves `endpointPermutation`. -/
theorem endpointPermutation_cancel_inside {n : ℕ} (u w v : List (BraidLetter (Fin n))) :
    BraidLetter.endpointPermutation (u ++ w ++ BraidLetter.inverseWord w ++ v) =
      BraidLetter.endpointPermutation (u ++ v) := by
  have h1 : u ++ w ++ BraidLetter.inverseWord w ++ v =
      u ++ (w ++ BraidLetter.inverseWord w) ++ v := by
    simp [List.append_assoc]
  rw [h1, BraidLetter.endpointPermutation_append, BraidLetter.endpointPermutation_append,
    endpointPermutation_double_right, one_mul, BraidLetter.endpointPermutation_append]

/-- The permutation sign of `endpointPermutation w` is `(-1) ^ w.length`. -/
theorem endpointPermutation_sign {n : ℕ} (w : List (BraidLetter (Fin n))) :
    Perm.sign (BraidLetter.endpointPermutation w) = (-1 : ℤˣ) ^ w.length := by
  induction w with
  | nil => simp
  | cons a w ih =>
    have hcons : a :: w = [a] ++ w := rfl
    rw [hcons, BraidLetter.endpointPermutation_append, map_mul, ih,
      endpointPermutation_singleton, Perm.sign_swap (Fin.castSucc_lt_succ (i := a.1)).ne,
      List.length_append, List.length_singleton, add_comm, pow_succ]

/-- Any doubled word `w ++ inverseWord w` yields an even permutation (`sign = 1`). -/
theorem endpointPermutation_double_sign {n : ℕ} (w : List (BraidLetter (Fin n))) :
    Perm.sign (BraidLetter.endpointPermutation (w ++ BraidLetter.inverseWord w)) = 1 := by
  rw [endpointPermutation_double_right, map_one]

/-- Reading the empty word does not change any blue orientation. -/
@[simp] theorem orientationAfter_nil {n : ℕ} (blueIn : Fin (n + 1) → Bool) :
    BraidLetter.orientationAfter blueIn [] = blueIn := rfl

/-- Cancelling an interior doubled word preserves `orientationAfter` at every slot. -/
theorem orientationAfter_cancel_inside {n : ℕ} (blueIn : Fin (n + 1) → Bool)
    (u w v : List (BraidLetter (Fin n))) :
    BraidLetter.orientationAfter blueIn (u ++ w ++ BraidLetter.inverseWord w ++ v) =
      BraidLetter.orientationAfter blueIn (u ++ v) := by
  funext j
  simp only [BraidLetter.orientationAfter, endpointPermutation_cancel_inside]

/-- Cancelling an interior doubled word preserves the RII `parallelAt` predicate at every site. -/
theorem parallelAt_cancel_inside {n : ℕ} (blueIn : Fin (n + 1) → Bool)
    (u w v : List (BraidLetter (Fin n))) (i : Fin n) :
    BraidLetter.parallelAt blueIn (u ++ w ++ BraidLetter.inverseWord w ++ v) i =
      BraidLetter.parallelAt blueIn (u ++ v) i := by
  simp only [BraidLetter.parallelAt, orientationAfter_cancel_inside]

/-- An adjacent inverse pair `[a, a.inverse]` preserves `parallelAt` at every site. -/
theorem parallelAt_inverse_pair {n : ℕ} (blueIn : Fin (n + 1) → Bool)
    (u : List (BraidLetter (Fin n))) (a : BraidLetter (Fin n)) (i : Fin n) :
    BraidLetter.parallelAt blueIn (u ++ [a, a.inverse]) i =
      BraidLetter.parallelAt blueIn u i := by
  have h := parallelAt_cancel_inside blueIn u [a] [] i
  simpa [BraidLetter.inverseWord] using h

/-- In `interleaveSlots`, left-list elements land in even slots and right-list elements in odd
slots. -/
theorem interleaveSlots_parity (n : ℕ) (i : Fin n) :
    (ExoticS4.Movie.DiagramBoundary.interleaveSlots n (.inl i)).val % 2 = 0 ∧
    (ExoticS4.Movie.DiagramBoundary.interleaveSlots n (.inr i)).val % 2 = 1 := by
  simp only [ExoticS4.Movie.DiagramBoundary.interleaveSlots, Equiv.coe_fn_mk,
    Sum.elim_inl, Sum.elim_inr]
  exact ⟨by omega, by omega⟩

/-- Outgoing blue ends of a balanced boundary are transported to odd positions by
`alternatingPermutation`. -/
theorem outgoing_iff_odd {C : Type} (B : ExoticS4.Movie.DiagramBoundary C)
    (i : Fin (2 * B.count)) :
    ¬ B.incoming i ↔ (B.alternatingPermutation i).val % 2 = 1 := by
  rw [B.incoming_iff_even]
  omega

/-- Every nonempty balanced blue boundary admits a crossing word `w` that alternates blue ends
into even/odd slots while its doubled word `w ++ inverseWord w` acts trivially on all endpoints
and blue orientations. -/
theorem exists_alternatingWord_with_double_cancel {C : Type}
    (B : ExoticS4.Movie.DiagramBoundary C) {n : ℕ} (hn : 2 * B.count = n + 1)
    (blueIn : Fin (n + 1) → Bool) :
    ∃ w : List (BraidLetter (Fin n)),
      (∀ i : Fin (2 * B.count),
        B.incoming i ↔ (BraidLetter.endpointPermutation w ((finCongr hn) i)).val % 2 = 0) ∧
      BraidLetter.endpointPermutation (w ++ BraidLetter.inverseWord w) = 1 ∧
      BraidLetter.orientationAfter blueIn (w ++ BraidLetter.inverseWord w) = blueIn := by
  obtain ⟨w, hw⟩ := B.exists_alternatingWord hn
  exact ⟨w, hw, endpointPermutation_double_right w, BraidLetter.orientationAfter_double blueIn w⟩

end BraidWordAndEndpoint

/-! ### 4.2 Placed braid reductions, common braid pairs & word-reading retracts
(`CommonBraidHom`, `OutsideBraidHom`, `OutsideBraidWord`) -/

section BraidReductionsAndWordReadings

variable {R : Type} [CommRing R] {P : Pigments R} {k : Type}
  [CommRing k] [Algebra k R] [Invertible (2 : R)]

/-- Appending `BraidReduction.nil` on the right is the identity. -/
theorem braidReduction_append_nil {C : Type} {D E : Diagram P k C}
    (r : BraidReduction D E) : r.append (.nil E) = r := by
  induction r with
  | nil => rfl
  | cancelPair _ _ _ ih => exact congrArg _ ih
  | moveThird _ _ _ _ ih => exact congrArg _ ih
  | moveMixed _ _ _ _ _ _ ih => exact congrArg _ ih
  | recut _ _ ih => exact congrArg _ ih

/-- Concatenation of `BraidReduction` sequences is associative. -/
theorem braidReduction_append_assoc {C : Type} {D E F G : Diagram P k C}
    (r₁ : BraidReduction D E) (r₂ : BraidReduction E F) (r₃ : BraidReduction F G) :
    (r₁.append r₂).append r₃ = r₁.append (r₂.append r₃) := by
  induction r₁ with
  | nil => rfl
  | cancelPair _ _ _ ih => exact congrArg _ (ih r₂)
  | moveThird _ _ _ _ ih => exact congrArg _ (ih r₂)
  | moveMixed _ _ _ _ _ _ ih => exact congrArg _ (ih r₂)
  | recut _ _ ih => exact congrArg _ (ih r₂)

/-- `BraidReduction.pairs` is additive under `append`. -/
@[simp] theorem braidReduction_pairs_append {C : Type} {D E F : Diagram P k C}
    (r₁ : BraidReduction D E) (r₂ : BraidReduction E F) :
    (r₁.append r₂).pairs = r₁.pairs + r₂.pairs := by
  induction r₁ with
  | nil => simp [BraidReduction.append, BraidReduction.pairs]
  | cancelPair _ _ _ ih =>
    simp only [BraidReduction.append, BraidReduction.pairs, ih r₂]
    omega
  | moveThird _ _ _ _ ih => exact ih r₂
  | moveMixed _ _ _ _ _ _ ih => exact ih r₂
  | recut _ _ ih => exact ih r₂

/-- Concatenation of `BraidReduction` sequences reverses composition of the inverse maps. -/
theorem braidReduction_append_inv {C : Type} {D E F : Diagram P k C}
    (r₁ : BraidReduction D E) (r₂ : BraidReduction E F) :
    (r₁.append r₂).equiv.inv = r₂.equiv.inv ≫ r₁.equiv.inv := by
  induction r₁ with
  | nil => exact (Category.comp_id _).symm
  | cancelPair _ _ _ ih | recut _ _ ih =>
    simp only [BraidReduction.append, BraidReduction.equiv, Cx.HEquiv.trans, ih, Category.assoc]
  | moveThird _ _ forward _ ih | moveMixed _ _ _ forward _ _ ih =>
    cases forward <;>
      simp only [BraidReduction.append, BraidReduction.equiv, Cx.HEquiv.trans, ih, Category.assoc]

/-- Every `BraidReduction` can only decrease the crossing count and preserves crossing parity. -/
theorem braidReduction_crossings_le_and_parity {C : Type} {D E : Diagram P k C}
    (r : BraidReduction D E) :
    E.crossings ≤ D.crossings ∧ D.crossings % 2 = E.crossings % 2 := by
  have h := r.crossings_eq
  omega

/-- A `BraidReduction` to a crossingless diagram always splits strictly on the target side. -/
theorem braidReduction_equiv_split {C : Type} {D E : Diagram P k C}
    (r : BraidReduction D E) (hE : E.crossings = 0) :
    r.equiv.inv ≫ r.equiv.hom = 𝟙 E.complex :=
  Cx.inv_hom_eq_id_of_deg_zero r.equiv (E.deg_eq_zero_of_crossings_eq_zero hE)

/-- Cohomological consequences of `BraidReduction.homRetract`: quasi-isomorphism, off-degree-zero
vanishing, and exactness detection. -/
theorem braidReduction_homRetract_laws {C : Type} {D E F G : Diagram P k C}
    (left : BraidReduction D E) (right : BraidReduction F G)
    (hE : E.crossings = 0) (hG : G.crossings = 0) :
    let r := left.homRetract right hE hG
    r.project.QuasiIso ∧
    (∀ h q : ℤ, h ≠ 0 → (FoamCat.homComplex D.complex F.complex).Hdeg h q = ⊥) ∧
    (∀ x, (FoamCat.homComplex D.complex F.complex).d x = 0 →
      (r.project.f x = 0 ↔ ∃ y, (FoamCat.homComplex D.complex F.complex).d y = x)) :=
  foamCat_homDeformationRetract_laws left.equiv right.equiv
    (E.deg_eq_zero_of_crossings_eq_zero hE) (G.deg_eq_zero_of_crossings_eq_zero hG)

/-- Cohomological consequences of `BraidReduction.matchingHomRetract`: quasi-isomorphism onto
`Arc₀.homComplex`, off-degree-zero vanishing, and exactness detection. -/
theorem braidReduction_matchingHomRetract_laws {C : Type} [Fintype C] [DecidableEq C]
    (hT : Transcendental k P.teeVal) {D E : Diagram P k C} {a b : Arc P k C}
    (left : BraidReduction D (.flat (MatchingModel.obj P a 0)))
    (right : BraidReduction E (.flat (MatchingModel.obj P b 0))) :
    let r := left.matchingHomRetract hT right
    r.project.QuasiIso ∧
    (∀ h q : ℤ, h ≠ 0 → (FoamCat.Reduced.homComplex D.complex E.complex).Hdeg h q = ⊥) ∧
    (∀ x, (FoamCat.Reduced.homComplex D.complex E.complex).d x = 0 →
      (r.project.f x = 0 ↔ ∃ y, (FoamCat.Reduced.homComplex D.complex E.complex).d y = x)) :=
  matching_homDeformationRetract_laws hT left.equiv right.equiv

/-- Cancelling a single adjacent pair in a `BraidWordReading` removes exactly `1` pair. -/
@[simp] theorem cancelPair_pairs {I C : Type} (B : BraidWordReading P k I C)
    (u : List (BraidLetter I)) (a : BraidLetter I) (v : List (BraidLetter I)) :
    (B.cancelPair u a v).pairs = 1 := rfl

private theorem braidReduction_pairs_mp {C : Type} {D₁ D₂ E₁ E₂ : Diagram P k C}
    (hD : D₁ = D₂) (hE : E₁ = E₂) (h : BraidReduction D₁ E₁ = BraidReduction D₂ E₂)
    (r : BraidReduction D₁ E₁) : (h.mp r).pairs = r.pairs := by
  subst hD
  subst hE
  rfl

private theorem braidReduction_pairs_mpr {C : Type} {D₁ D₂ E₁ E₂ : Diagram P k C}
    (hD : D₁ = D₂) (hE : E₁ = E₂) (h : BraidReduction D₁ E₁ = BraidReduction D₂ E₂)
    (r : BraidReduction D₂ E₂) : (h.mpr r).pairs = r.pairs := by
  subst hD
  subst hE
  rfl

private theorem braidReduction_pairs_mpr_mp {C : Type} {D₁ D₂ D₃ E : Diagram P k C}
    (h₁ : D₁ = D₂) (h₂ : D₃ = D₂)
    (p₁ : BraidReduction D₁ E = BraidReduction D₂ E)
    (p₂ : BraidReduction D₃ E = BraidReduction D₂ E)
    (r : BraidReduction D₃ E) : (p₁.mpr (p₂.mp r)).pairs = r.pairs := by
  subst h₁
  subst h₂
  rfl

/-- Cancelling an interior doubled word `w ++ inverseWord w` removes exactly `w.length` pairs. -/
@[simp] theorem cancelInside_pairs {I C : Type} (B : BraidWordReading P k I C)
    (w u v : List (BraidLetter I)) :
    (B.cancelInside w u v).pairs = w.length := by
  induction w generalizing u v with
  | nil =>
    simp only [BraidWordReading.cancelInside, List.length_nil]
    rw [braidReduction_pairs_mpr (by simp : B.diagram (u ++ [] ++ BraidLetter.inverseWord [] ++ v) =
      B.diagram (u ++ v)) rfl]
    rfl
  | cons a w ih =>
    simp only [BraidWordReading.cancelInside, List.length_cons]
    have h₁ : B.diagram (u ++ a :: w ++ BraidLetter.inverseWord (a :: w) ++ v) =
        B.diagram (u ++ a :: (w ++ (BraidLetter.inverseWord w ++ a.inverse :: v))) := by
      simp [List.append_assoc]
    have h₂ : B.diagram (u ++ [a] ++ w ++ BraidLetter.inverseWord w ++ a.inverse :: v) =
        B.diagram (u ++ a :: (w ++ (BraidLetter.inverseWord w ++ a.inverse :: v))) := by
      simp [List.append_assoc]
    have hmid : B.diagram (u ++ [a] ++ a.inverse :: v) =
        B.diagram (u ++ a :: a.inverse :: v) := by
      simp [List.append_assoc]
    rw [braidReduction_pairs_mpr_mp h₁ h₂, braidReduction_pairs_append,
      braidReduction_pairs_mpr hmid rfl, ih, cancelPair_pairs]

/-- Cancelling a full doubled word `w ++ inverseWord w` removes exactly `w.length` pairs. -/
@[simp] theorem cancelDouble_pairs {I C : Type} (B : BraidWordReading P k I C)
    (w : List (BraidLetter I)) :
    (B.cancelDouble w).pairs = w.length := by
  simp only [BraidWordReading.cancelDouble]
  rw [braidReduction_pairs_mp (by simp : B.diagram ([] ++ w ++ BraidLetter.inverseWord w ++ []) =
    B.diagram (w ++ BraidLetter.inverseWord w)) (by simp : B.diagram ([] ++ []) = B.diagram [])]
  exact cancelInside_pairs B w [] []

/-- In any `BraidWordReading`, the crossing count of `w ++ inverseWord w` exceeds the empty-word
crossing count by exactly `2 * w.length`. -/
theorem cancelDouble_crossings {I C : Type} (B : BraidWordReading P k I C)
    (w : List (BraidLetter I)) :
    (B.diagram (w ++ BraidLetter.inverseWord w)).crossings =
      (B.diagram []).crossings + 2 * w.length := by
  rw [(B.cancelDouble w).crossings_eq, cancelDouble_pairs]

/-- Cohomological package for `BraidWordReading.homRetractDouble`. -/
theorem homRetractDouble_laws {I C : Type} (B B' : BraidWordReading P k I C)
    (w : List (BraidLetter I))
    (hB : (B.diagram []).crossings = 0) (hB' : (B'.diagram []).crossings = 0) :
    let r := B.homRetractDouble B' w hB hB'
    r.project.QuasiIso ∧
    (∀ h q : ℤ, h ≠ 0 →
      (FoamCat.homComplex (B.diagram (w ++ BraidLetter.inverseWord w)).complex
        (B'.diagram (w ++ BraidLetter.inverseWord w)).complex).Hdeg h q = ⊥) ∧
    (∀ x, (FoamCat.homComplex (B.diagram (w ++ BraidLetter.inverseWord w)).complex
        (B'.diagram (w ++ BraidLetter.inverseWord w)).complex).d x = 0 →
      (r.project.f x = 0 ↔ ∃ y,
        (FoamCat.homComplex (B.diagram (w ++ BraidLetter.inverseWord w)).complex
          (B'.diagram (w ++ BraidLetter.inverseWord w)).complex).d y = x)) :=
  braidReduction_homRetract_laws (B.cancelDouble w) (B'.cancelDouble w) hB hB'

/-- Placed common-braid RII cancellation splits strictly when the exterior is crossingless. -/
theorem cancelBraidPair_split {E : Type} (H : DiagramContext P k Bool E) (parallel : Bool)
    (hH : (H.plug ReidemeisterDiagram.r2Strands).crossings = 0) :
    (H.cancelBraidPair parallel).inv ≫ (H.cancelBraidPair parallel).hom =
      𝟙 (H.plug ReidemeisterDiagram.r2Strands).complex :=
  Cx.inv_hom_eq_id_of_deg_zero (H.cancelBraidPair parallel)
    (Diagram.deg_eq_zero_of_crossings_eq_zero _ hH)

/-- Cohomological package for `DiagramContext.braidPairHomRetract`. -/
theorem braidPairHomRetract_laws {E : Type} (H J : DiagramContext P k Bool E) (parallel : Bool)
    (hH : (H.plug ReidemeisterDiagram.r2Strands).crossings = 0)
    (hJ : (J.plug ReidemeisterDiagram.r2Strands).crossings = 0) :
    let r := H.braidPairHomRetract J parallel hH hJ
    r.project.QuasiIso ∧
    (∀ h q : ℤ, h ≠ 0 →
      (FoamCat.homComplex
        (H.plug (if parallel then ReidemeisterDiagram.parallelBigon
          else ReidemeisterDiagram.antiparallelBigon)).complex
        (J.plug (if parallel then ReidemeisterDiagram.parallelBigon
          else ReidemeisterDiagram.antiparallelBigon)).complex).Hdeg h q = ⊥) := by
  have h := foamCat_homDeformationRetract_laws (H.cancelBraidPair parallel)
    (J.cancelBraidPair parallel)
    (Diagram.deg_eq_zero_of_crossings_eq_zero _ hH)
    (Diagram.deg_eq_zero_of_crossings_eq_zero _ hJ)
  exact ⟨h.1, h.2.1⟩

/-- Cohomological package for `DiagramContext.braidPairSlideMatchingRetract`. -/
theorem braidPairSlideMatchingRetract_laws {E : Type} [Fintype E] [DecidableEq E]
    (hT : Transcendental k P.teeVal) (H J : DiagramContext P k Bool E) (parallel : Bool)
    {K : Cx (FoamCat P k E)} {a b : Arc P k E}
    (slide : Cx.HEquiv K
      (H.plug (if parallel then ReidemeisterDiagram.parallelBigon
        else ReidemeisterDiagram.antiparallelBigon)).complex)
    (left : (H.plug ReidemeisterDiagram.r2Strands).complex ≅ MatchingModel.matchingCx P a)
    (right : (J.plug ReidemeisterDiagram.r2Strands).complex ≅ MatchingModel.matchingCx P b) :
    let r := H.braidPairSlideMatchingRetract hT J parallel slide left right
    r.project.QuasiIso ∧
    (∀ h q : ℤ, h ≠ 0 →
      (FoamCat.Reduced.homComplex K
        (J.plug (if parallel then ReidemeisterDiagram.parallelBigon
          else ReidemeisterDiagram.antiparallelBigon)).complex).Hdeg h q = ⊥) := by
  have h := matching_homDeformationRetract_laws hT
    (slide.trans ((H.cancelBraidPair parallel).trans (Cx.HEquiv.ofIso left)))
    ((J.cancelBraidPair parallel).trans (Cx.HEquiv.ofIso right))
  exact ⟨h.1, h.2.1⟩

end BraidReductionsAndWordReadings

/-! ### 4.3 Homogeneous dg-chain reading, placed reductions & marked Lee slide prefixes
(`MarkedSlidePrefix`) -/

section MarkedSlidePrefixSection

open DGCat Strict Strict.EndpointBar

variable {R : Type} [CommRing R] {P : Pigments R} {k : Type}
  [CommRing k] [Algebra k R] [Invertible (2 : R)]

/-- `FoamCat.homIncl` is injective on each quantum summand. -/
theorem homIncl_injective {E : Type} {K L : Cx (FoamCat P k E)} (q : ℤ) :
    Function.Injective (FoamCat.homIncl K L q) := by
  intro x y h
  let project := DirectSum.component k ℤ (fun j => (FoamCat.homComplexQ K L j).V) q
  have hproj : ∀ z, project (FoamCat.homIncl K L q z) = z :=
    @DirectSum.component.lof_self k _ ℤ (fun j => (FoamCat.homComplexQ K L j).V) _ _
      (fun a b => Classical.propDecidable (a = b)) q
  exact (hproj x).symm.trans ((congrArg project h).trans (hproj y))

/-- Reading a homogeneous `homIncl q φ.f` via `FoamCat.chainMapOfClosed` recovers `φ` on the
nose. -/
theorem chainMapOfClosed_of_homIncl {E : Type} {K L : Cx (FoamCat P k E)} (q : ℤ)
    (φ : K ⟶ (FoamCat.shiftCx q).obj L) :
    FoamCat.chainMapOfClosed q (FoamCat.homIncl_deg q φ) (FoamCat.homIncl_closed q φ) = φ := by
  apply Cx.Hom.ext
  exact homIncl_injective q (FoamCat.homIncl_chainMapOfClosed q _ _)

/-- Uniqueness of `FoamCat.chainMapOfClosed`: two closed homogeneous arrows in bidegree `(0, q)`
are equal iff their shifted chain readings are equal. -/
theorem chainMapOfClosed_eq_iff {E : Type} {K L : Cx (FoamCat P k E)} (q : ℤ)
    {x y : (FoamCat.homComplex K L).V}
    (hx : x ∈ (FoamCat.homComplex K L).deg 0 q) (hdx : (FoamCat.homComplex K L).d x = 0)
    (hy : y ∈ (FoamCat.homComplex K L).deg 0 q) (hdy : (FoamCat.homComplex K L).d y = 0) :
    FoamCat.chainMapOfClosed q hx hdx = FoamCat.chainMapOfClosed q hy hdy ↔ x = y := by
  constructor
  · intro h
    rw [← FoamCat.homIncl_chainMapOfClosed q hx hdx,
      ← FoamCat.homIncl_chainMapOfClosed q hy hdy, h]
  · intro h
    apply Cx.Hom.ext
    exact homIncl_injective q ((FoamCat.homIncl_chainMapOfClosed q hx hdx).trans
      (h.trans (FoamCat.homIncl_chainMapOfClosed q hy hdy).symm))

/-- A flat matching diagram yields a trivial `PlacedMatchingReduction`. -/
def placedMatchingReductionOfFlat {E : Type} [Fintype E] [DecidableEq E]
    (a : Arc P k E) (q : ℤ) :
    PlacedMatchingReduction (Cx.single (MatchingModel.obj P a q) 0) a q where
  diagram := .flat (MatchingModel.obj P a q)
  realizes := rfl
  reduction := .nil _

/-- Prepending a `BraidReduction` to a `PlacedMatchingReduction` yields a new
`PlacedMatchingReduction` with summed pair count. -/
def placedMatchingReductionPrepend {E : Type} [Fintype E] [DecidableEq E]
    {K : Cx (FoamCat P k E)} {a : Arc P k E} {q : ℤ} {D : Diagram P k E}
    (B : PlacedMatchingReduction K a q) (r : BraidReduction D B.diagram) :
    PlacedMatchingReduction D.complex a q where
  diagram := D
  realizes := rfl
  reduction := r.append B.reduction

/-- Constructing a `PlacedMatchingReduction` from a doubled `BraidWordReading` cancellation
followed by a final `BraidReduction` from the empty-word diagram to the flat matching. -/
def placedMatchingReductionOfWordDouble {I E : Type} [Fintype E] [DecidableEq E]
    (B : BraidWordReading P k I E) (w : List (BraidLetter I))
    {a : Arc P k E} {q : ℤ}
    (tail : BraidReduction (B.diagram []) (.flat (MatchingModel.obj P a q))) :
    PlacedMatchingReduction (B.diagram (w ++ BraidLetter.inverseWord w)).complex a q where
  diagram := B.diagram (w ++ BraidLetter.inverseWord w)
  realizes := rfl
  reduction := (B.cancelDouble w).append tail

/-- Every `PlacedMatchingReduction` has an even crossing count equal to `2 * pairs`. -/
theorem placedMatchingReduction_crossings_eq {E : Type} [Fintype E] [DecidableEq E]
    {K : Cx (FoamCat P k E)} {a : Arc P k E} {q : ℤ}
    (B : PlacedMatchingReduction K a q) :
    B.diagram.crossings = 2 * B.reduction.pairs := by
  have h := B.reduction.crossings_eq
  simpa [Diagram.crossings] using h

/-- Every `PlacedMatchingReduction` evaluates to a strictly split homotopy equivalence onto the
shifted degree-zero matching complex. -/
theorem placedMatchingReduction_equiv_split {E : Type} [Fintype E] [DecidableEq E]
    {K : Cx (FoamCat P k E)} {a : Arc P k E} {q : ℤ}
    (B : PlacedMatchingReduction K a q) :
    B.equiv.inv ≫ B.equiv.hom = 𝟙 (Cx.single (MatchingModel.obj P a q) 0) :=
  inv_hom_eq_id_of_single B.equiv

/-- `signedPrefixOfLee` retains the exact supplied signed object movie on every object. -/
theorem signedPrefixOfLee_slide {E : Type} [Fintype E] [DecidableEq E]
    {S : Type} [CommRing S] [Algebra k S] [Invertible (2 : S)]
    {C : DGCat k} {I : Type} {F : I → Cx (FoamCat P k E)}
    {U V : DGFunctor C (FoamCat.dgCatOn F)}
    (φ : R →ₐ[k] S) (hT : Transcendental k P.teeVal)
    (hLee : φ P.teeVal = 1) (hScalar : Function.Injective (algebraMap k S))
    (hC : C.IsLinear) (Q : QTransferData U V)
    (movie : ∀ a, F (U.obj a) ⟶ (FoamCat.shiftCx 0).obj (F (V.obj a)))
    (leftMatch rightMatch : C.Obj → Arc P k E) (leftShift rightShift : C.Obj → ℤ)
    (leftReduction : ∀ a, Cx.HEquiv (F (U.obj a))
      (Cx.single (MatchingModel.obj P (leftMatch a) (leftShift a)) 0))
    (rightReduction : ∀ b q, Cx.HEquiv ((FoamCat.shiftCx q).obj (F (V.obj b)))
      (Cx.single (MatchingModel.obj P (rightMatch b) (rightShift b + q)) 0))
    (marked : HasMarkedLeeSquares φ hC movie) (a : C.Obj) :
    (signedPrefixOfLee φ hT hLee hScalar hC Q movie leftMatch rightMatch
      leftShift rightShift leftReduction rightReduction marked).slide a =
      FoamCat.homIncl _ _ 0 (movie a).f := rfl

/-- `signedPrefixOfPlacedLee` retains the exact supplied signed object movie on every object. -/
theorem signedPrefixOfPlacedLee_slide {E : Type} [Fintype E] [DecidableEq E]
    {S : Type} [CommRing S] [Algebra k S] [Invertible (2 : S)]
    {C : DGCat k} {I : Type} {F : I → Cx (FoamCat P k E)}
    {U V : DGFunctor C (FoamCat.dgCatOn F)}
    (φ : R →ₐ[k] S) (hT : Transcendental k P.teeVal)
    (hLee : φ P.teeVal = 1) (hScalar : Function.Injective (algebraMap k S))
    (hC : C.IsLinear) (Q : QTransferData U V)
    (movie : ∀ a, F (U.obj a) ⟶ (FoamCat.shiftCx 0).obj (F (V.obj a)))
    (leftMatch rightMatch : C.Obj → Arc P k E) (leftShift rightShift : C.Obj → ℤ)
    (left : ∀ a, PlacedMatchingReduction (F (U.obj a)) (leftMatch a) (leftShift a))
    (right : ∀ b q, PlacedMatchingReduction ((FoamCat.shiftCx q).obj (F (V.obj b)))
      (rightMatch b) (rightShift b + q))
    (marked : HasMarkedLeeSquares φ hC movie) (a : C.Obj) :
    (signedPrefixOfPlacedLee φ hT hLee hScalar hC Q movie leftMatch rightMatch
      leftShift rightShift left right marked).slide a =
      FoamCat.homIncl _ _ 0 (movie a).f := rfl

/-- Any two `SignedMoviePrefix` extensions sharing the same signed object movie as
`signedPrefixOfPlacedLee` differ on every homogeneous arrow by a degree `(-2, q)` primitive
coboundary. -/
theorem signedPrefixOfPlacedLee_unique_up_to_deg_neg2 {E : Type} [Fintype E] [DecidableEq E]
    {S : Type} [CommRing S] [Algebra k S] [Invertible (2 : S)]
    {C : DGCat k} {I : Type} {F : I → Cx (FoamCat P k E)}
    {U V : DGFunctor C (FoamCat.dgCatOn F)}
    (φ : R →ₐ[k] S) (hT : Transcendental k P.teeVal)
    (hLee : φ P.teeVal = 1) (hScalar : Function.Injective (algebraMap k S))
    (hC : C.IsLinear) (Q : QTransferData U V)
    (movie : ∀ a, F (U.obj a) ⟶ (FoamCat.shiftCx 0).obj (F (V.obj a)))
    (leftMatch rightMatch : C.Obj → Arc P k E) (leftShift rightShift : C.Obj → ℤ)
    (left : ∀ a, PlacedMatchingReduction (F (U.obj a)) (leftMatch a) (leftShift a))
    (right : ∀ b q, PlacedMatchingReduction ((FoamCat.shiftCx q).obj (F (V.obj b)))
      (rightMatch b) (rightShift b + q))
    (marked : HasMarkedLeeSquares φ hC movie)
    (p' : SignedMoviePrefix U V)
    (hobj : ∀ a, FoamCat.homIncl _ _ 0 (movie a).f = p'.slide a)
    {a b : C.Obj} {q : ℤ} {f : (C.Hom a b).V} (hf : f ∈ (C.Hom a b).deg 0 q) :
    let p := signedPrefixOfPlacedLee φ hT hLee hScalar hC Q movie leftMatch rightMatch
      leftShift rightShift left right marked
    ∃ H ∈ ((FoamCat.dgCatOn F).Hom (U.obj a) (V.obj b)).deg (-2) q,
      ((FoamCat.dgCatOn F).Hom (U.obj a) (V.obj b)).d H =
        p.homotopy a b f - p'.homotopy a b f :=
  SignedMoviePrefix.primitive_oneArrow_difference Q
    (signedPrefixOfPlacedLee φ hT hLee hScalar hC Q movie leftMatch rightMatch
      leftShift rightShift left right marked)
    p' hobj hf

/-- If the two composites of a signed object slide are already homotopic over the equivariant ring
`R`, then they satisfy `HasMarkedLeeSquares` for every Lee specialization `φ : R →ₐ[k] S`. -/
theorem hasMarkedLeeSquares_of_equivariant_homotopic {E : Type}
    {S : Type} [CommRing S] [Algebra k S] [Invertible (2 : S)]
    {C : DGCat k} {I : Type} {F : I → Cx (FoamCat P k E)}
    {U V : DGFunctor C (FoamCat.dgCatOn F)}
    (φ : R →ₐ[k] S) (hC : C.IsLinear)
    (movie : ∀ a, F (U.obj a) ⟶ (FoamCat.shiftCx 0).obj (F (V.obj a)))
    (hhom : ∀ a b q (f : (C.Hom a b).V) (hf : f ∈ (C.Hom a b).deg 0 q),
      let s := FoamCat.signedObjectSlide movie
      Cx.Homotopic
        (FoamCat.chainMapOfClosed q (s.moveThenMap_deg hf) (s.moveThenMap_closed hC a b f))
        (FoamCat.chainMapOfClosed q (s.mapThenMove_deg hf) (s.mapThenMove_closed hC a b f))) :
    HasMarkedLeeSquares φ hC movie :=
  fun a b q f hf => (hhom a b q f hf).map (FoamCat.readSpecialization P φ)

end MarkedSlidePrefixSection

/-! ### 4.4 Section 4 Package: `BraidHomSlidePrefixPackage` -/

/-- Bundled package for Section 4 unifying `OutsideBraidWord`, `OutsideBraidHom`,
`CommonBraidHom`, `BlueEndpointBraid`, and `MarkedSlidePrefix`. -/
structure BraidHomSlidePrefixPackage
    (R : Type) [CommRing R] (P : Pigments R) (k : Type)
    [CommRing k] [Algebra k R] [Invertible (2 : R)] where
  /-- Doubled braid words induce trivial endpoint permutations and preserve blue orientations. -/
  braid_double_trivial : ∀ {n : ℕ} (blueIn : Fin (n + 1) → Bool)
    (w : List (BraidLetter (Fin n))),
    BraidLetter.endpointPermutation (w ++ BraidLetter.inverseWord w) = 1 ∧
    BraidLetter.orientationAfter blueIn (w ++ BraidLetter.inverseWord w) = blueIn
  /-- Permutation sign of `endpointPermutation w` equals `(-1) ^ w.length`. -/
  braid_perm_sign : ∀ {n : ℕ} (w : List (BraidLetter (Fin n))),
    Perm.sign (BraidLetter.endpointPermutation w) = (-1 : ℤˣ) ^ w.length
  /-- Every nonempty balanced blue boundary admits an alternating word with trivial double. -/
  alternating_word_exists : ∀ {C : Type} (B : ExoticS4.Movie.DiagramBoundary C) {n : ℕ}
    (hn : 2 * B.count = n + 1) (blueIn : Fin (n + 1) → Bool),
      ∃ w : List (BraidLetter (Fin n)),
        (∀ i : Fin (2 * B.count),
          B.incoming i ↔ (BraidLetter.endpointPermutation w ((finCongr hn) i)).val % 2 = 0) ∧
        BraidLetter.endpointPermutation (w ++ BraidLetter.inverseWord w) = 1 ∧
        BraidLetter.orientationAfter blueIn (w ++ BraidLetter.inverseWord w) = blueIn
  /-- Crossing-count conservation and pair additivity for `BraidReduction`. -/
  reduction_crossings : ∀ {C : Type} {D E : Diagram P k C} (r : BraidReduction D E),
    D.crossings = E.crossings + 2 * r.pairs
  reduction_pairs_append : ∀ {C : Type} {D E F : Diagram P k C}
    (r₁ : BraidReduction D E) (r₂ : BraidReduction E F),
    (r₁.append r₂).pairs = r₁.pairs + r₂.pairs
  /-- Word-reading doubled cancellation removes `w.length` pairs and gives a quasi-iso retract. -/
  wordDoubleRetract : ∀ {I C : Type} (B B' : BraidWordReading P k I C)
    (w : List (BraidLetter I)),
    (B.diagram []).crossings = 0 → (B'.diagram []).crossings = 0 →
    GComplex.DeformationRetract
      (FoamCat.homComplex (B.diagram (w ++ BraidLetter.inverseWord w)).complex
        (B'.diagram (w ++ BraidLetter.inverseWord w)).complex)
      (FoamCat.homComplex (B.diagram []).complex (B'.diagram []).complex)
  word_double_pairs : ∀ {I C : Type} (B : BraidWordReading P k I C)
    (w : List (BraidLetter I)), (B.cancelDouble w).pairs = w.length
  /-- Common placed RII braid-pair Hom retract builder. -/
  commonPairRetract : ∀ {E : Type} (H J : DiagramContext P k Bool E) (parallel : Bool),
    (H.plug ReidemeisterDiagram.r2Strands).crossings = 0 →
    (J.plug ReidemeisterDiagram.r2Strands).crossings = 0 →
    GComplex.DeformationRetract
      (FoamCat.homComplex
        (H.plug (if parallel then ReidemeisterDiagram.parallelBigon
          else ReidemeisterDiagram.antiparallelBigon)).complex
        (J.plug (if parallel then ReidemeisterDiagram.parallelBigon
          else ReidemeisterDiagram.antiparallelBigon)).complex)
      (FoamCat.homComplex (H.plug ReidemeisterDiagram.r2Strands).complex
        (J.plug ReidemeisterDiagram.r2Strands).complex)
  /-- Lee homotopy lifting along placed matching reductions. -/
  lee_homotopy_lift : ∀ {C : Type} [Fintype C] [DecidableEq C]
    {S : Type} [CommRing S] [Algebra k S] [Invertible (2 : S)]
    (φ : R →ₐ[k] S), Transcendental k P.teeVal →
    φ P.teeVal = 1 → Function.Injective (algebraMap k S) →
    ∀ {D E : Diagram P k C} {a b : Arc P k C} {n m : ℤ}
      (_ : BraidReduction D (.flat (MatchingModel.obj P a n)))
      (_ : BraidReduction E (.flat (MatchingModel.obj P b m)))
      {f g : D.complex ⟶ E.complex},
      Cx.Homotopic ((Cx.map (FoamCat.readSpecialization P φ)).map f)
        ((Cx.map (FoamCat.readSpecialization P φ)).map g) →
      Cx.Homotopic f g
  /-- `chainMapOfClosed` left inverse to `homIncl`. -/
  chain_map_of_incl : ∀ {E : Type} {K L : Cx (FoamCat P k E)} (q : ℤ)
    (φ : K ⟶ (FoamCat.shiftCx q).obj L),
    FoamCat.chainMapOfClosed q (FoamCat.homIncl_deg q φ) (FoamCat.homIncl_closed q φ) = φ
  /-- Signed movie prefix construction from placed Lee reductions retaining exact object slides. -/
  placed_lee_prefix_slide : ∀ {E : Type} [Fintype E] [DecidableEq E]
    {S : Type} [CommRing S] [Algebra k S] [Invertible (2 : S)]
    {C : DGCat k} {I : Type} {F : I → Cx (FoamCat P k E)}
    {U V : DGFunctor C (FoamCat.dgCatOn F)}
    (φ : R →ₐ[k] S) (hT : Transcendental k P.teeVal)
    (hLee : φ P.teeVal = 1) (hScalar : Function.Injective (algebraMap k S))
    (hC : C.IsLinear) (Q : Strict.QTransferData U V)
    (movie : ∀ a, F (U.obj a) ⟶ (FoamCat.shiftCx 0).obj (F (V.obj a)))
    (leftMatch rightMatch : C.Obj → Arc P k E) (leftShift rightShift : C.Obj → ℤ)
    (left : ∀ a, PlacedMatchingReduction (F (U.obj a)) (leftMatch a) (leftShift a))
    (right : ∀ b q, PlacedMatchingReduction ((FoamCat.shiftCx q).obj (F (V.obj b)))
      (rightMatch b) (rightShift b + q))
    (marked : HasMarkedLeeSquares φ hC movie),
    ∀ a, (signedPrefixOfPlacedLee φ hT hLee hScalar hC Q movie leftMatch rightMatch
      leftShift rightShift left right marked).slide a = FoamCat.homIncl _ _ 0 (movie a).f

/-- Constructive builder for `BraidHomSlidePrefixPackage`. -/
def BraidHomSlidePrefixPackage.build
    (R : Type) [CommRing R] (P : Pigments R) (k : Type)
    [CommRing k] [Algebra k R] [Invertible (2 : R)] :
    BraidHomSlidePrefixPackage R P k where
  braid_double_trivial := fun blueIn w =>
    ⟨endpointPermutation_double_right w, BraidLetter.orientationAfter_double blueIn w⟩
  braid_perm_sign := endpointPermutation_sign
  alternating_word_exists := fun {_} B {_} hn blueIn =>
    exists_alternatingWord_with_double_cancel B hn blueIn
  reduction_crossings := fun r => r.crossings_eq
  reduction_pairs_append := braidReduction_pairs_append
  wordDoubleRetract := fun B B' w hB hB' => B.homRetractDouble B' w hB hB'
  word_double_pairs := cancelDouble_pairs
  commonPairRetract := fun H J parallel hH hJ => H.braidPairHomRetract J parallel hH hJ
  lee_homotopy_lift := fun {_ _ _ _ _ _ _} φ hT hLee hScalar {_ _ _ _ _ _} left right {_ _} h =>
    left.homotopic_of_lee φ hT hLee hScalar right h
  chain_map_of_incl := chainMapOfClosed_of_homIncl
  placed_lee_prefix_slide := signedPrefixOfPlacedLee_slide

end BraidHomSlidePrefix

/-! ## Section 5: Master Cross-Leaf Coherence Theorems & Unified Assembly Package -/

section MasterAssembly

variable {R : Type} [CommRing R] {P : Pigments R} {k : Type}
  [CommRing k] [Algebra k R] [Invertible (2 : R)]

/-! ### 5.1 Flagship Cross-Package Coherence Theorems -/

/-- **Cross-Leaf Bridge 1 (Crossing–CrossingChange–Dual–Reflection–Refinement–Morse–MorseGen)**:
For any web `X`, distinct arcs `a ≠ b`, and cube refinement `r : Refinement X`, the crossing-change
match flips positive/negative crossing resolutions, every saddle/birth/death Morse map lies in
`IsMorseFoam` and transposes cleanly under `FoamCat.dualMap`, duality is involutive on `FoamCat`,
and the refinement `r` yields injective `tail`, surjective `source`, pullback recuts on every
surgery list `l`, and cardinality growth `+1` under single-arc `insert`. -/
theorem crossing_dual_morse_refinement_coherence {C : Type} (X : FoamCat P k C)
    (a b : X.E) (h : a ≠ b) (r : Refinement X) (c : r.obj.E) (l : List (X.E × X.E)) :
    let m := Diagram.Match.crossingChange (P := P) (k := k) X a b h
    (m.index (m.index false) = false ∧ m.index false ≠ false) ∧
    (Diagram.positive (P := P) (k := k) X a b h).complex.deg true = 0 ∧
    (Diagram.negative (P := P) (k := k) (X.surgery a b) a b h).complex.deg (m.index true) = 0 ∧
    IsMorseFoam P k X.web (X.surgery a b).web ((X.surgery a b).shift - X.shift) (X.saddle h).val ∧
    (dualMap (X.saddle h)).val = ((X.surgery a b).saddle h).val ∧
    dualMap X.birth = eqToHom (dualObj_withCircle X (-1)) ≫ (dualObj X).death ∧
    dualObj (dualObj X) = X ∧
    Function.Injective r.tail ∧
    Function.Surjective r.source ∧
    Fintype.card (r.insert c).obj.E = Fintype.card r.obj.E + 1 ∧
    (∀ σ, (X.surgeries l).web.Adm σ → ((r.recut l).iso.hom.val) σ (σ ∘ r.source) = 1) :=
  ⟨crossingChange_index_laws X a b h false,
   (crossingChange_degree_and_shift X a b h).1,
   (crossingChange_degree_and_shift X a b h).2.1,
   foamCat_hom_isMorseFoam (X.saddle h),
   dualMap_saddle_val X h,
   dualMap_birth_eq_death X,
   dualObj_involutive X,
   r.tail_injective,
   r.source_surjective,
   refinement_insert_card r c,
   fun _ hσ => refinement_recut_entry_self r l hσ⟩

/-- **Cross-Leaf Bridge 2 (MorseGeneration–ClosedCup–ClosedStates–HomRetraction–Dual)**:
For any finite arc set `E`, matchings `a b : Arc P k E`, quantum degree `d`, matching foam `M`,
and complexes `K, L` reducing to `matchingCx P a`, `matchingCx P b`, `M` admits an ordinary Morse
presentation, bends integrally via `bendFoamEquiv` into a closed-web foam whose vacuum row lies in
`P.closedDegree (b.perm⁻¹ * a.perm) (d - card E)` and unbends back to `M`, degree-zero self-foams
are `k`-multiples of the identity projector (hence symmetric under reflection), and under
`Transcendental k P.teeVal`, `MatchingModel.homDeformationRetract` induces a quasi-isomorphism
onto `Arc₀.homComplex` with vanishing cohomology off `h = 0`. -/
theorem morse_closedCup_bend_homRetract_coherence {E : Type} [Fintype E] [DecidableEq E]
    (hT : Transcendental k P.teeVal) (a b : Arc P k E) (d : ℤ)
    (M : foamSub P k (MatchingModel.web a.perm) (MatchingModel.web b.perm) d)
    {M₀ : Matrix (E → Bool) (E → Bool) R}
    (hM₀ : IsFoam P k (MatchingModel.web a.perm) (MatchingModel.web a.perm) 0 M₀)
    {K L : Cx (FoamCat P k E)}
    (e : Cx.HEquiv K (matchingCx P a)) (f : Cx.HEquiv L (matchingCx P b)) :
    let r := MatchingModel.homDeformationRetract hT e f
    IsMorseFoam P k (MatchingModel.web a.perm) (MatchingModel.web b.perm) d M.val ∧
    IsMorseFoam P k (closedIdentityWeb (E := Empty)) (roundedWeb P a b) (d - Fintype.card E)
      (bendFoamEquiv P a b d M).val ∧
    (bendFoamEquiv P a b d M).val (fun x => nomatch x) ∈
      P.closedDegree (k := k) (b.perm⁻¹ * a.perm) (d - Fintype.card E) ∧
    (bendFoamEquiv P a b d).symm (bendFoamEquiv P a b d M) = M ∧
    (∃ c : k, M₀ = c • (MatchingModel.web a.perm).proj) ∧
    M₀.transpose = M₀ ∧
    r.project.QuasiIso ∧
    (∀ h q : ℤ, h ≠ 0 → (FoamCat.Reduced.homComplex K L).Hdeg h q = ⊥) := by
  have hlaws := matching_homDeformationRetract_laws hT e f
  exact ⟨M.property.isMorseFoam,
    (bendFoamEquiv P a b d M).property.isMorseFoam,
    closed_row_mem P (roundedWeb P a b) (bendFoamEquiv P a b d M).property,
    (bendFoamEquiv P a b d).symm_apply_apply M,
    degree_zero_matching_span a.perm hM₀,
    degree_zero_matching_symmetric a.perm hM₀,
    hlaws.1,
    hlaws.2.1⟩

/-- **Cross-Leaf Bridge 3 (BlueEndpointBraid–OutsideBraidWord–OutsideBraidHom–CommonBraidHom–
HomRetraction)**: For any nonempty balanced blue boundary `B_bd` with `2 * B_bd.count = n + 1`,
any alternating braid word `w` from `exists_alternatingWord`, and any pair of `BraidWordReading`s
`B, B'` with crossingless empty-word diagrams, the doubled word `w ++ inverseWord w` acts
trivially on endpoint permutations and blue orientations, removes `w.length` crossing pairs,
raises crossing count by `2 * w.length`, and induces an all-quantum `GComplex.DeformationRetract`
whose projection is a quasi-isomorphism with vanishing off-degree-zero cohomology and exactness
detection by projection. -/
theorem blueBraidWord_doubleCancel_homRetract_coherence {C : Type}
    (B_bd : ExoticS4.Movie.DiagramBoundary C) {n : ℕ} (hn : 2 * B_bd.count = n + 1)
    (blueIn : Fin (n + 1) → Bool)
    {C' : Type} (B B' : BraidWordReading P k (Fin n) C')
    (hB : (B.diagram []).crossings = 0) (hB' : (B'.diagram []).crossings = 0) :
    ∃ w : List (BraidLetter (Fin n)),
      (∀ i : Fin (2 * B_bd.count),
        B_bd.incoming i ↔ (BraidLetter.endpointPermutation w ((finCongr hn) i)).val % 2 = 0) ∧
      BraidLetter.endpointPermutation (w ++ BraidLetter.inverseWord w) = 1 ∧
      BraidLetter.orientationAfter blueIn (w ++ BraidLetter.inverseWord w) = blueIn ∧
      (B.cancelDouble w).pairs = w.length ∧
      (B.diagram (w ++ BraidLetter.inverseWord w)).crossings = 2 * w.length ∧
      (B.homRetractDouble B' w hB hB').project.QuasiIso ∧
      (∀ h q : ℤ, h ≠ 0 →
        (FoamCat.homComplex (B.diagram (w ++ BraidLetter.inverseWord w)).complex
          (B'.diagram (w ++ BraidLetter.inverseWord w)).complex).Hdeg h q = ⊥) := by
  obtain ⟨w, hw, hperm, hori⟩ := exists_alternatingWord_with_double_cancel B_bd hn blueIn
  have hcr := cancelDouble_crossings B w
  rw [hB, zero_add] at hcr
  have hlaws := homRetractDouble_laws B B' w hB hB'
  exact ⟨w, hw, hperm, hori, cancelDouble_pairs B w, hcr, hlaws.1, hlaws.2.1⟩

/-- **Cross-Leaf Bridge 4 (OutsideBraidHom–HomRetraction–MarkedSlidePrefix–ClosedStates)**:
Given a linear dg category `C`, functors `U, V`, `QTransferData`, an independently supplied signed
object movie, `PlacedMatchingReduction` witnesses on every source and shifted target object, and
`HasMarkedLeeSquares`, every placed reduction has even crossing count `2 * pairs` and strictly
split `HEquiv`, `signedPrefixOfPlacedLee` constructs a `SignedMoviePrefix` preserving the exact
object components `homIncl _ _ 0 (movie a).f`, and any alternative `SignedMoviePrefix` with the
same object slides differs on every homogeneous arrow by a degree `(-2, q)` primitive coboundary. -/
theorem placedBraid_leeSlidePrefix_coherence {E : Type} [Fintype E] [DecidableEq E]
    {S : Type} [CommRing S] [Algebra k S] [Invertible (2 : S)]
    {C : DGCat k} {I : Type} {F : I → Cx (FoamCat P k E)}
    {U V : DGFunctor C (FoamCat.dgCatOn F)}
    (φ : R →ₐ[k] S) (hT : Transcendental k P.teeVal)
    (hLee : φ P.teeVal = 1) (hScalar : Function.Injective (algebraMap k S))
    (hC : C.IsLinear) (Q : Strict.QTransferData U V)
    (movie : ∀ a, F (U.obj a) ⟶ (FoamCat.shiftCx 0).obj (F (V.obj a)))
    (leftMatch rightMatch : C.Obj → Arc P k E) (leftShift rightShift : C.Obj → ℤ)
    (left : ∀ a, PlacedMatchingReduction (F (U.obj a)) (leftMatch a) (leftShift a))
    (right : ∀ b q, PlacedMatchingReduction ((FoamCat.shiftCx q).obj (F (V.obj b)))
      (rightMatch b) (rightShift b + q))
    (marked : HasMarkedLeeSquares φ hC movie) :
    let p := signedPrefixOfPlacedLee φ hT hLee hScalar hC Q movie leftMatch rightMatch
      leftShift rightShift left right marked
    (∀ a, (left a).diagram.crossings = 2 * (left a).reduction.pairs) ∧
    (∀ a, (left a).equiv.inv ≫ (left a).equiv.hom =
      𝟙 (Cx.single (MatchingModel.obj P (leftMatch a) (leftShift a)) 0)) ∧
    (∀ a, p.slide a = FoamCat.homIncl _ _ 0 (movie a).f) ∧
    (∀ (p' : Strict.EndpointBar.SignedMoviePrefix U V),
      (∀ a, FoamCat.homIncl _ _ 0 (movie a).f = p'.slide a) →
      ∀ {a b : C.Obj} {q : ℤ} {f : (C.Hom a b).V}, f ∈ (C.Hom a b).deg 0 q →
        ∃ H ∈ ((FoamCat.dgCatOn F).Hom (U.obj a) (V.obj b)).deg (-2) q,
          ((FoamCat.dgCatOn F).Hom (U.obj a) (V.obj b)).d H =
            p.homotopy a b f - p'.homotopy a b f) :=
  ⟨fun a => placedMatchingReduction_crossings_eq (left a),
   fun a => placedMatchingReduction_equiv_split (left a),
   signedPrefixOfPlacedLee_slide φ hT hLee hScalar hC Q movie leftMatch rightMatch
     leftShift rightShift left right marked,
   fun p' hobj {_ _ _ _} hf =>
     signedPrefixOfPlacedLee_unique_up_to_deg_neg2 φ hT hLee hScalar hC Q movie leftMatch
       rightMatch leftShift rightShift left right marked p' hobj hf⟩

/-- **Cross-Leaf Bridge 5 (Crossing–CrossingChange–CommonBraidHom–Dual–HomRetraction)**:
For any matched pair of crossingless contexts `H, J` with a placed common RII pair (`parallel` or
antiparallel), cancelling the RII pair splits strictly, induces a quasi-isomorphic all-quantum
Hom deformation retract with vanishing off-degree-zero cohomology, and commutes with matched
exterior entry transport `DiagramContext.Match.map_entry` as well as `FoamCat.dualMap`
transposition on every matrix entry. -/
theorem commonBraid_crossingChange_duality_coherence {E : Type}
    (H J : DiagramContext P k Bool E) (parallel : Bool)
    (hH : (H.plug ReidemeisterDiagram.r2Strands).crossings = 0)
    (hJ : (J.plug ReidemeisterDiagram.r2Strands).crossings = 0) :
    let r := H.braidPairHomRetract J parallel hH hJ
    (H.cancelBraidPair parallel).inv ≫ (H.cancelBraidPair parallel).hom =
      𝟙 (H.plug ReidemeisterDiagram.r2Strands).complex ∧
    (J.cancelBraidPair parallel).inv ≫ (J.cancelBraidPair parallel).hom =
      𝟙 (J.plug ReidemeisterDiagram.r2Strands).complex ∧
    r.project.QuasiIso ∧
    (∀ h q : ℤ, h ≠ 0 →
      (FoamCat.homComplex
        (H.plug (if parallel then ReidemeisterDiagram.parallelBigon
          else ReidemeisterDiagram.antiparallelBigon)).complex
        (J.plug (if parallel then ReidemeisterDiagram.parallelBigon
          else ReidemeisterDiagram.antiparallelBigon)).complex).Hdeg h q = ⊥) ∧
    (∀ i j, (dualMap ((H.cancelBraidPair parallel).hom.f i j)).val =
      ((H.cancelBraidPair parallel).hom.f i j).val.transpose) :=
  ⟨cancelBraidPair_split H parallel hH,
   cancelBraidPair_split J parallel hJ,
   (braidPairHomRetract_laws H J parallel hH hJ).1,
   (braidPairHomRetract_laws H J parallel hH hJ).2,
   fun _ _ => rfl⟩

/-! ### 5.2 Top-Level Master Package, Builder, and Existence Theorem -/

/-- Top-level unifying master assembly package combining all four packages
(`CrossingDualRefinementPackage`, `MorseClosedStatesBendPackage`, `HomRetractionPackage`, and
`BraidHomSlidePrefixPackage`) together with all five cross-package coherence theorems uniting all
fifteen remaining eligible top-level `ExoticS4.Lib.Gl2.Tangle` leaves (Paper F §§2.1–2.5). -/
structure TangleCrossingMorseBraidHomAssemblyPackage
    (R : Type) [CommRing R] (P : Pigments R) (k : Type)
    [CommRing k] [Algebra k R] [Invertible (2 : R)] where
  /-- Package 1: crossing complexes, crossing-change matches, foam duality, reflection, and cube
  web refinement. -/
  crossingDualRefinement : CrossingDualRefinementPackage R P k
  /-- Package 2: elementary Morse maps, ordinary Morse generation, closed states, and integral
  matching bend. -/
  morseClosedStatesBend : MorseClosedStatesBendPackage R P k
  /-- Package 3: chain-level Hom deformation retracts across equivariant, reduced, and matching
  Hom complexes. -/
  homRetraction : HomRetractionPackage R P k
  /-- Package 4: blue endpoint braid permutations, outside/common braid cancellations, and marked
  Lee slide prefixes. -/
  braidHomSlidePrefix : BraidHomSlidePrefixPackage R P k
  /-- Cross-package bridge 1: crossing–crossing-change–dual–reflection–refinement–Morse. -/
  bridge_crossing_dual_morse_refinement : ∀ {C : Type} (X : FoamCat P k C)
    (a b : X.E) (h : a ≠ b) (r : Refinement X) (c : r.obj.E) (l : List (X.E × X.E)),
    let m := Diagram.Match.crossingChange (P := P) (k := k) X a b h
    (m.index (m.index false) = false ∧ m.index false ≠ false) ∧
    (Diagram.positive (P := P) (k := k) X a b h).complex.deg true = 0 ∧
    (Diagram.negative (P := P) (k := k) (X.surgery a b) a b h).complex.deg (m.index true) = 0 ∧
    IsMorseFoam P k X.web (X.surgery a b).web ((X.surgery a b).shift - X.shift) (X.saddle h).val ∧
    (dualMap (X.saddle h)).val = ((X.surgery a b).saddle h).val ∧
    dualMap X.birth = eqToHom (dualObj_withCircle X (-1)) ≫ (dualObj X).death ∧
    dualObj (dualObj X) = X ∧
    Function.Injective r.tail ∧
    Function.Surjective r.source ∧
    Fintype.card (r.insert c).obj.E = Fintype.card r.obj.E + 1 ∧
    (∀ σ, (X.surgeries l).web.Adm σ → ((r.recut l).iso.hom.val) σ (σ ∘ r.source) = 1)
  /-- Cross-package bridge 2: Morse generation–closed cups–closed states–Hom retract–duality. -/
  bridge_morse_closedCup_bend_homRetract : ∀ {E : Type} [Fintype E] [DecidableEq E]
    (hT : Transcendental k P.teeVal) (a b : Arc P k E) (d : ℤ)
    (M : foamSub P k (MatchingModel.web a.perm) (MatchingModel.web b.perm) d)
    {M₀ : Matrix (E → Bool) (E → Bool) R},
    IsFoam P k (MatchingModel.web a.perm) (MatchingModel.web a.perm) 0 M₀ →
    ∀ {K L : Cx (FoamCat P k E)}
      (e : Cx.HEquiv K (matchingCx P a)) (f : Cx.HEquiv L (matchingCx P b)),
      let r := MatchingModel.homDeformationRetract hT e f
      IsMorseFoam P k (MatchingModel.web a.perm) (MatchingModel.web b.perm) d M.val ∧
      IsMorseFoam P k (closedIdentityWeb (E := Empty)) (roundedWeb P a b) (d - Fintype.card E)
        (bendFoamEquiv P a b d M).val ∧
      (bendFoamEquiv P a b d M).val (fun x => nomatch x) ∈
        P.closedDegree (k := k) (b.perm⁻¹ * a.perm) (d - Fintype.card E) ∧
      (bendFoamEquiv P a b d).symm (bendFoamEquiv P a b d M) = M ∧
      (∃ c : k, M₀ = c • (MatchingModel.web a.perm).proj) ∧
      M₀.transpose = M₀ ∧
      r.project.QuasiIso ∧
      (∀ h q : ℤ, h ≠ 0 → (FoamCat.Reduced.homComplex K L).Hdeg h q = ⊥)
  /-- Cross-package bridge 3: blue endpoint braid–double cancellation–Hom retract. -/
  bridge_blueBraid_doubleCancel_homRetract : ∀ {C : Type}
    (B_bd : ExoticS4.Movie.DiagramBoundary C) {n : ℕ} (hn : 2 * B_bd.count = n + 1)
    (blueIn : Fin (n + 1) → Bool)
    {C' : Type} (B B' : BraidWordReading P k (Fin n) C')
    (hB : (B.diagram []).crossings = 0) (hB' : (B'.diagram []).crossings = 0),
    ∃ w : List (BraidLetter (Fin n)),
      (∀ i : Fin (2 * B_bd.count),
        B_bd.incoming i ↔ (BraidLetter.endpointPermutation w ((finCongr hn) i)).val % 2 = 0) ∧
      BraidLetter.endpointPermutation (w ++ BraidLetter.inverseWord w) = 1 ∧
      BraidLetter.orientationAfter blueIn (w ++ BraidLetter.inverseWord w) = blueIn ∧
      (B.cancelDouble w).pairs = w.length ∧
      (B.diagram (w ++ BraidLetter.inverseWord w)).crossings = 2 * w.length ∧
      (B.homRetractDouble B' w hB hB').project.QuasiIso ∧
      (∀ h q : ℤ, h ≠ 0 →
        (FoamCat.homComplex (B.diagram (w ++ BraidLetter.inverseWord w)).complex
          (B'.diagram (w ++ BraidLetter.inverseWord w)).complex).Hdeg h q = ⊥)
  /-- Cross-package bridge 4: placed braid reductions–marked Lee slide prefix–uniqueness. -/
  bridge_placedBraid_leeSlidePrefix : ∀ {E : Type} [Fintype E] [DecidableEq E]
    {S : Type} [CommRing S] [Algebra k S] [Invertible (2 : S)]
    {C : DGCat k} {I : Type} {F : I → Cx (FoamCat P k E)}
    {U V : DGFunctor C (FoamCat.dgCatOn F)}
    (φ : R →ₐ[k] S) (hT : Transcendental k P.teeVal)
    (hLee : φ P.teeVal = 1) (hScalar : Function.Injective (algebraMap k S))
    (hC : C.IsLinear) (Q : Strict.QTransferData U V)
    (movie : ∀ a, F (U.obj a) ⟶ (FoamCat.shiftCx 0).obj (F (V.obj a)))
    (leftMatch rightMatch : C.Obj → Arc P k E) (leftShift rightShift : C.Obj → ℤ)
    (left : ∀ a, PlacedMatchingReduction (F (U.obj a)) (leftMatch a) (leftShift a))
    (right : ∀ b q, PlacedMatchingReduction ((FoamCat.shiftCx q).obj (F (V.obj b)))
      (rightMatch b) (rightShift b + q))
    (marked : HasMarkedLeeSquares φ hC movie),
    let p := signedPrefixOfPlacedLee φ hT hLee hScalar hC Q movie leftMatch rightMatch
      leftShift rightShift left right marked
    (∀ a, (left a).diagram.crossings = 2 * (left a).reduction.pairs) ∧
    (∀ a, (left a).equiv.inv ≫ (left a).equiv.hom =
      𝟙 (Cx.single (MatchingModel.obj P (leftMatch a) (leftShift a)) 0)) ∧
    (∀ a, p.slide a = FoamCat.homIncl _ _ 0 (movie a).f) ∧
    (∀ (p' : Strict.EndpointBar.SignedMoviePrefix U V),
      (∀ a, FoamCat.homIncl _ _ 0 (movie a).f = p'.slide a) →
      ∀ {a b : C.Obj} {q : ℤ} {f : (C.Hom a b).V}, f ∈ (C.Hom a b).deg 0 q →
        ∃ H ∈ ((FoamCat.dgCatOn F).Hom (U.obj a) (V.obj b)).deg (-2) q,
          ((FoamCat.dgCatOn F).Hom (U.obj a) (V.obj b)).d H =
            p.homotopy a b f - p'.homotopy a b f)
  /-- Cross-package bridge 5: common RII braid pair–crossing change–duality–Hom retract. -/
  bridge_commonBraid_crossingChange_duality : ∀ {E : Type}
    (H J : DiagramContext P k Bool E) (parallel : Bool)
    (hH : (H.plug ReidemeisterDiagram.r2Strands).crossings = 0)
    (hJ : (J.plug ReidemeisterDiagram.r2Strands).crossings = 0),
    let r := H.braidPairHomRetract J parallel hH hJ
    (H.cancelBraidPair parallel).inv ≫ (H.cancelBraidPair parallel).hom =
      𝟙 (H.plug ReidemeisterDiagram.r2Strands).complex ∧
    (J.cancelBraidPair parallel).inv ≫ (J.cancelBraidPair parallel).hom =
      𝟙 (J.plug ReidemeisterDiagram.r2Strands).complex ∧
    r.project.QuasiIso ∧
    (∀ h q : ℤ, h ≠ 0 →
      (FoamCat.homComplex
        (H.plug (if parallel then ReidemeisterDiagram.parallelBigon
          else ReidemeisterDiagram.antiparallelBigon)).complex
        (J.plug (if parallel then ReidemeisterDiagram.parallelBigon
          else ReidemeisterDiagram.antiparallelBigon)).complex).Hdeg h q = ⊥) ∧
    (∀ i j, (dualMap ((H.cancelBraidPair parallel).hom.f i j)).val =
      ((H.cancelBraidPair parallel).hom.f i j).val.transpose)

/-- Constructive master assembly builder unifying all fifteen crossing, duality, refinement,
Morse, closed-state, Hom retraction, and braid-cancellation leaves. -/
def tangleCrossingMorseBraidHomAssemblyMaster
    (R : Type) [CommRing R] (P : Pigments R) (k : Type)
    [CommRing k] [Algebra k R] [Invertible (2 : R)] :
    TangleCrossingMorseBraidHomAssemblyPackage R P k where
  crossingDualRefinement := CrossingDualRefinementPackage.build R P k
  morseClosedStatesBend := MorseClosedStatesBendPackage.build R P k
  homRetraction := HomRetractionPackage.build R P k
  braidHomSlidePrefix := BraidHomSlidePrefixPackage.build R P k
  bridge_crossing_dual_morse_refinement := crossing_dual_morse_refinement_coherence
  bridge_morse_closedCup_bend_homRetract := morse_closedCup_bend_homRetract_coherence
  bridge_blueBraid_doubleCancel_homRetract := blueBraidWord_doubleCancel_homRetract_coherence
  bridge_placedBraid_leeSlidePrefix := placedBraid_leeSlidePrefix_coherence
  bridge_commonBraid_crossingChange_duality := commonBraid_crossingChange_duality_coherence

/-- Existence theorem for the unified tangle crossing, Morse, closed-state, Hom retraction, and
exterior braid-cancellation assembly package across all fifteen pure `ExoticS4.Lib.Gl2.Tangle`
leaves. -/
theorem tangleCrossingMorseBraidHomAssembly_master
    (R : Type) [CommRing R] (P : Pigments R) (k : Type)
    [CommRing k] [Algebra k R] [Invertible (2 : R)] :
    Nonempty (TangleCrossingMorseBraidHomAssemblyPackage R P k) :=
  ⟨tangleCrossingMorseBraidHomAssemblyMaster R P k⟩

end MasterAssembly

end ExoticS4.Gl2.Tangle.TangleCrossingMorseBraidHomAssembly
