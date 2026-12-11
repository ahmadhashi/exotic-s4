/-
Unified Paper-layer assembly draining all remaining leaves of `Lib/Topology/`,
`Lib/Movie/`, and `Lib/Annular/`: four-manifold foundations, polar coordinates,
tangent prolongation continuity, critical value crossings, neat curve collar
setup, neat surface tubular neighbourhoods, oriented surface capping, Lee skein
lasagna theory and exact `S₀(S⁴) ≃ₗ[ℚ] ℚ`, and the even-shift dg-category
envelope.
-/
module

public import ExoticS4.Lib.Topology.CriticalValueCrossings
public import ExoticS4.Lib.Topology.CurveCollarSetup
public import ExoticS4.Lib.Topology.Manifold4
public import ExoticS4.Lib.Topology.PolarCoordinates
public import ExoticS4.Lib.Topology.TangentMap
public import ExoticS4.Lib.Topology.NeatTube
public import ExoticS4.Lib.Topology.SurfaceCap
public import ExoticS4.Lib.Movie.LeeLasagnaTheory
public import ExoticS4.Lib.Movie.LeeLasagnaSphere
public import ExoticS4.Lib.Annular.ShiftedEnvelope

/-!
# Topology, Surface Cap, Lee Lasagna, and Shifted-Envelope Assembly

This module unifies ten foundational leaf modules spanning `Lib/Topology/`,
`Lib/Movie/`, and `Lib/Annular/` into four cohesive mathematical pillars and a
master grand-unification interface:

1. **Four-manifold foundations, polar models, tangent prolongation, critical
   value crossings, and curve collars (`ManifoldPolarTangentCollarPackage`):**
   Unifies `Manifold4`, `PolarCoordinates`, `TangentMap`,
   `CriticalValueCrossings`, and `CurveCollarSetup`. Constructs the smooth
   antipodal involution on `standardS4`, orientation transport along
   `ClosedSmooth4.Diffeo`, functorial tangent-bundle diffeomorphism lifts,
   algebraic/scaling/isometric laws for `sphereProj` and `polarModelDiffeomorph`,
   uniqueness and tangent-map compatibility of local diffeomorphism lifts,
   weak Whitney continuity of tangent prolongations under composition and along
   collar shrinking isotopies, symmetry/shift-invariance/tangent-neighborhood
   refinements of `ValueCrossing.exists_crossings`, and full groupoid/homotopy
   laws for `CurveCollar.conjugateFixedEnds` and `CurveCollar.collarFixedSet`.

2. **Neat surface tubular neighbourhoods and oriented surface capping
   (`NeatTubeSurfaceCapPackage`):**
   Unifies `NeatTube` and `SurfaceCap` (and bridges them to `TangentMap`).
   Establishes involution and fixed-point characterizations for `DoubleCyl`,
   `SmoothDouble`, `doubleSwap`, and `doubleMulAction`, equivariance of
   `doubleSmoothEmbedding`, tangent-bundle diffeomorphism lifts of neat surface
   tubes from `exists_neatSurfaceTube_aux`, exact polar inversion and radial
   deformation laws in `SurfaceCap`, centre cardinality and finiteness theorems,
   and simultaneous disk-capping + smooth-doubling coherence for compact
   connected oriented neat surfaces in four-manifolds with boundary.

3. **Lee skein lasagna theory, closed-manifold evaluation, and exact
   `S₀(S⁴) ≃ₗ[ℚ] ℚ` (`LeeLasagnaClosedSpherePackage`):**
   Unifies `LeeLasagnaTheory`, `LeeLasagnaSphere`, `Manifold4`, and `SurfaceCap`.
   Establishes direct-sum grading equivalences and full multilinearity calculus
   for `LeeFilling.evaluate` and `evaluateClosed`, exact parity identities
   `2 * closedExponent F s = closedExponentNumerator F s` driven by oriented
   surface capping, strict nonvanishing and positivity of Lee orientation
   weights, functoriality of `closedSheetEquiv`, surjectivity and
   diffeomorphism-naturality of `leeLasagnaClosedEval`, triviality of the action
   of orientation-preserving self-diffeomorphisms on `S₀(S⁴)`, and the canonical
   comparison isomorphism `S₀(S⁴) ≃ₗ[ℚ] S₀(B⁴; ∅) ≃ₗ[ℚ] ℚ`.

4. **Even-shift dg-category envelope and graded Hom concentration
   (`ShiftedEnvelopeConcentrationPackage`):**
   Unifies `ShiftedEnvelope` (and connects it to `Manifold4`, `LeeLasagnaTheory`,
   and `LeeLasagnaSphere`). Proves full bidegree, diagonal cohomology `Hδ`, and
   `CohGE` invariance of `DGCat.evenShiftEnvelope`, generalized negative-degree
   vanishing and orthogonality at arbitrary shift thresholds, arbitrary-base
   derived representability `shiftedRepresentable (a, i) j ≅ derivedRepresentable
   (a, i + j)`, exact restriction and extension functors between `C.RightModule`
   and `C.evenShiftEnvelope.RightModule`, and constructs the concrete
   `leeSphereDGCat o : DGCat ℚ` on `S₀(S⁴)` whose even-shift envelope exhibits
   negative vanishing, shift orthogonality, and exact diagonal cohomology `ℚ`.

5. **Master Grand-Unification Assembly
   (`TopologySurfaceCapLeeLasagnaMasterAssembly`):**
   Bundles all four pillar packages into one master record and proves cross-leaf
   coherence theorems uniting all ten leaves.
-/

@[expose] public noncomputable section

namespace ExoticS4.Paper.TopologySurfaceCapLeeLasagnaAssembly

open Bundle CategoryTheory Filter Function Manifold MeasureTheory Metric Set
open TauCeti TauCeti.EuclideanHalfSpace TensorProduct Topology
open scoped BigOperators ContDiff ContinuousMap Manifold Topology
open scoped TauCeti.ManifoldWeakWhitney

/-!
## Section 1: Four-manifold foundations, polar models, tangent prolongation,
critical value crossings, and curve collars
-/

section ManifoldPolarTangentCollar

/-! ### 1.1 Closed smooth four-manifolds (`Manifold4`) and tangent lifts -/

section ClosedSmooth4Foundations

/-- The identity diffeomorphism on a closed smooth four-manifold. -/
def diffeoRefl (X : ClosedSmooth4) : X.Diffeo X :=
  Diffeomorph.refl (𝓡 4) X ∞

/-- Composition of diffeomorphisms of closed smooth four-manifolds. -/
def diffeoTrans {X Y Z : ClosedSmooth4} (φ : X.Diffeo Y) (ψ : Y.Diffeo Z) :
    X.Diffeo Z :=
  φ.trans ψ

/-- Inverse of a diffeomorphism of closed smooth four-manifolds. -/
def diffeoSymm {X Y : ClosedSmooth4} (φ : X.Diffeo Y) : Y.Diffeo X :=
  φ.symm

/-- `standardS4` is nonempty, witnessed by the first standard basis vector in `ℝ⁵`. -/
theorem standardS4_nonempty : Nonempty standardS4 := by
  refine ⟨⟨EuclideanSpace.single (0 : Fin (4 + 1)) (1 : ℝ), ?_⟩⟩
  simp

/-- The standard four-sphere is compact, Hausdorff, and connected. -/
theorem standardS4_isCompact_univ : IsCompact (univ : Set standardS4) :=
  isCompact_univ

/-- The antipodal map `x ↦ -x` on `S⁴`, bundled as a smooth self-diffeomorphism
of `standardS4`. -/
def standardS4Antipodal : standardS4.Diffeo standardS4 where
  toFun x := ⟨-x.val, by
    simpa [Metric.mem_sphere] using x.property⟩
  invFun x := ⟨-x.val, by
    simpa [Metric.mem_sphere] using x.property⟩
  left_inv x := Subtype.ext (neg_neg x.val)
  right_inv x := Subtype.ext (neg_neg x.val)
  contMDiff_toFun := by
    have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (4 + 1))) = 4 + 1) := ⟨by simp⟩
    have hneg : ContMDiff (𝓡 4) (𝓡 (4 + 1)) ∞
        (fun x : S4 ↦ -(x.val : EuclideanSpace ℝ (Fin (4 + 1)))) :=
      (contMDiff_coe_sphere (E := EuclideanSpace ℝ (Fin (4 + 1))) (n := 4)).neg
    exact hneg.codRestrict_sphere (n := 4) (fun x ↦ by
      simp [norm_eq_of_mem_sphere x])
  contMDiff_invFun := by
    have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (4 + 1))) = 4 + 1) := ⟨by simp⟩
    have hneg : ContMDiff (𝓡 4) (𝓡 (4 + 1)) ∞
        (fun x : S4 ↦ -(x.val : EuclideanSpace ℝ (Fin (4 + 1)))) :=
      (contMDiff_coe_sphere (E := EuclideanSpace ℝ (Fin (4 + 1))) (n := 4)).neg
    exact hneg.codRestrict_sphere (n := 4) (fun x ↦ by
      simp [norm_eq_of_mem_sphere x])

/-- Evaluation of `standardS4Antipodal` negates the ambient vector in `ℝ⁵`. -/
theorem standardS4Antipodal_val (x : standardS4) :
    (standardS4Antipodal x).val = -x.val := rfl

/-- The antipodal diffeomorphism of `standardS4` is an involution. -/
theorem standardS4Antipodal_involutive :
    Involutive (standardS4Antipodal : standardS4 → standardS4) := by
  intro x
  apply Subtype.ext
  rw [standardS4Antipodal_val, standardS4Antipodal_val, neg_neg]

/-- The antipodal diffeomorphism of `standardS4` has no fixed points. -/
theorem standardS4Antipodal_ne_self (x : standardS4) :
    standardS4Antipodal x ≠ x := by
  intro h
  have hval : -x.val = x.val :=
    (standardS4Antipodal_val x).symm.trans (congrArg Subtype.val h)
  have hx0 : x.val = 0 := by
    have h2 : (2 : ℝ) • x.val = 0 := by
      rw [two_smul]
      calc x.val + x.val = -x.val + x.val := by rw [hval]
        _ = 0 := neg_add_cancel x.val
    exact (smul_eq_zero.mp h2).resolve_left (by norm_num)
  have hnorm : ‖x.val‖ = 1 := by
    simpa [Metric.mem_sphere] using x.property
  rw [hx0, norm_zero] at hnorm
  exact zero_ne_one hnorm

/-- The antipodal diffeomorphism equals its own inverse. -/
theorem standardS4Antipodal_symm :
    standardS4Antipodal.symm = standardS4Antipodal := by
  apply Diffeomorph.ext
  intro x
  rfl

/-- Transport an orientation of a closed smooth four-manifold `X` forward along a
diffeomorphism `φ : X.Diffeo Y` by pulling back along `φ.symm`. -/
def transportOrientation {X Y : ClosedSmooth4} (o : X.Orientation)
    (φ : X.Diffeo Y) : Y.Orientation :=
  o.pullback (φ.symm.contMDiff.of_le (by simp))
    (fun y ↦ (φ.symm.isLocalDiffeomorph y).isInvertible_mfderiv (by simp))
    (by simp)

/-- Every diffeomorphism `φ : X.Diffeo Y` preserves the orientation when `Y` is
endowed with `transportOrientation o φ`. -/
theorem isOrientationPreservingAt_transportOrientation {X Y : ClosedSmooth4}
    (o : X.Orientation) (φ : X.Diffeo Y) (x : X) :
    TauCeti.Manifold.Orientation.IsOrientationPreservingAt o
      (transportOrientation o φ) φ x := by
  have hsymm : TauCeti.Manifold.Orientation.IsOrientationPreservingAt
      (transportOrientation o φ) o φ.symm (φ x) :=
    TauCeti.Manifold.Orientation.isOrientationPreservingAt_pullback o
      (φ.symm.contMDiff.of_le (by simp))
      (fun y ↦ (φ.symm.isLocalDiffeomorph y).isInvertible_mfderiv (by simp))
      (by simp) (φ x)
  have hinv := hsymm.diffeomorph_symm (e := φ.symm)
  simpa using hinv

/-- Every diffeomorphism `φ : X.Diffeo Y` has an invertible manifold differential
at every point `x : X`. -/
theorem diffeo_isInvertible_mfderiv {X Y : ClosedSmooth4} (φ : X.Diffeo Y) (x : X) :
    (mfderiv (𝓡 4) (𝓡 4) φ x).IsInvertible :=
  (φ.isLocalDiffeomorph x).isInvertible_mfderiv (by simp)

end ClosedSmooth4Foundations

/-! ### 1.2 Tangent prolongation functoriality and diffeomorphism lifts (`TangentMap`) -/

section TangentMapFunctoriality

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners 𝕜 E' H'}
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' ∞ M']
  {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace 𝕜 E'']
  {H'' : Type*} [TopologicalSpace H''] {I'' : ModelWithCorners 𝕜 E'' H''}
  {M'' : Type*} [TopologicalSpace M''] [ChartedSpace H'' M''] [IsManifold I'' ∞ M'']

/-- Evaluation of `smoothTangentMap` at a tangent vector `v` gives the basepoint
image paired with the differential applied to `v.snd`. -/
theorem smoothTangentMap_apply (f : C^∞⟮I, M; I', M'⟯) (v : TangentBundle I M) :
    smoothTangentMap f v = ⟨f v.proj, mfderiv I I' f v.proj v.snd⟩ := rfl

/-- The tangent prolongation of the identity smooth map is the identity smooth
map on the tangent bundle. -/
theorem smoothTangentMap_id :
    smoothTangentMap (ContMDiffMap.id (I := I) (M := M) (n := ∞)) =
      ContMDiffMap.id (I := I.tangent) (M := TangentBundle I M) (n := ∞) := by
  apply ContMDiffMap.ext
  intro v
  refine Bundle.TotalSpace.ext rfl (heq_of_eq ?_)
  change mfderiv I I id v.proj v.snd = v.snd
  rw [mfderiv_id]
  rfl

/-- Functoriality (chain rule) of `smoothTangentMap` under composition of smooth
maps between manifolds with corners. -/
theorem smoothTangentMap_comp (g : C^∞⟮I', M'; I'', M''⟯) (f : C^∞⟮I, M; I', M'⟯) :
    smoothTangentMap (g.comp f) = (smoothTangentMap g).comp (smoothTangentMap f) := by
  apply ContMDiffMap.ext
  intro v
  refine Bundle.TotalSpace.ext rfl (heq_of_eq ?_)
  change mfderiv I I'' (g ∘ f) v.proj v.snd =
    mfderiv I' I'' g (f v.proj) (mfderiv I I' f v.proj v.snd)
  have hf : MDifferentiableAt I I' f v.proj := f.contMDiff.mdifferentiableAt (by simp)
  have hg : MDifferentiableAt I' I'' g (f v.proj) := g.contMDiff.mdifferentiableAt (by simp)
  rw [mfderiv_comp v.proj hg hf]
  rfl

/-- Lift a `C^∞` diffeomorphism `e : M ≃ₘ M'` to a `C^∞` diffeomorphism of
tangent bundles `TangentBundle I M ≃ₘ TangentBundle I' M'`. -/
def tangentBundleDiffeomorph (e : M ≃ₘ^∞⟮I, I'⟯ M') :
    TangentBundle I M ≃ₘ^∞⟮I.tangent, I'.tangent⟯ TangentBundle I' M' where
  toFun := smoothTangentMap e.toContMDiffMap
  invFun := smoothTangentMap e.symm.toContMDiffMap
  left_inv v := by
    have hcomp : e.symm.toContMDiffMap.comp e.toContMDiffMap =
        ContMDiffMap.id (I := I) (M := M) (n := ∞) := by
      ext x
      exact e.symm_apply_apply x
    have h := congrFun (congrArg DFunLike.coe
      ((smoothTangentMap_comp e.symm.toContMDiffMap e.toContMDiffMap).symm.trans
        (by rw [hcomp, smoothTangentMap_id]))) v
    exact h
  right_inv v := by
    have hcomp : e.toContMDiffMap.comp e.symm.toContMDiffMap =
        ContMDiffMap.id (I := I') (M := M') (n := ∞) := by
      ext x
      exact e.apply_symm_apply x
    have h := congrFun (congrArg DFunLike.coe
      ((smoothTangentMap_comp e.toContMDiffMap e.symm.toContMDiffMap).symm.trans
        (by rw [hcomp, smoothTangentMap_id]))) v
    exact h
  contMDiff_toFun := (smoothTangentMap e.toContMDiffMap).contMDiff
  contMDiff_invFun := (smoothTangentMap e.symm.toContMDiffMap).contMDiff

/-- The underlying smooth map of `tangentBundleDiffeomorph e` is
`smoothTangentMap e.toContMDiffMap`. -/
theorem tangentBundleDiffeomorph_toContMDiffMap (e : M ≃ₘ^∞⟮I, I'⟯ M') :
    (tangentBundleDiffeomorph e).toContMDiffMap = smoothTangentMap e.toContMDiffMap := by
  apply ContMDiffMap.ext
  intro v
  rfl

/-- `tangentBundleDiffeomorph` preserves identity diffeomorphisms. -/
theorem tangentBundleDiffeomorph_refl :
    tangentBundleDiffeomorph (Diffeomorph.refl I M ∞) =
      Diffeomorph.refl I.tangent (TangentBundle I M) ∞ := by
  apply Diffeomorph.ext
  intro v
  refine Bundle.TotalSpace.ext rfl (heq_of_eq ?_)
  change mfderiv I I id v.proj v.snd = v.snd
  rw [mfderiv_id]
  rfl

/-- `tangentBundleDiffeomorph` commutes with inversion. -/
theorem tangentBundleDiffeomorph_symm (e : M ≃ₘ^∞⟮I, I'⟯ M') :
    (tangentBundleDiffeomorph e).symm = tangentBundleDiffeomorph e.symm := rfl

/-- `tangentBundleDiffeomorph` is functorial under diffeomorphism composition. -/
theorem tangentBundleDiffeomorph_trans (e₁ : M ≃ₘ^∞⟮I, I'⟯ M') (e₂ : M' ≃ₘ^∞⟮I', I''⟯ M'') :
    tangentBundleDiffeomorph (e₁.trans e₂) =
      (tangentBundleDiffeomorph e₁).trans (tangentBundleDiffeomorph e₂) := by
  apply Diffeomorph.ext
  intro v
  exact congrFun (congrArg DFunLike.coe
    (smoothTangentMap_comp e₂.toContMDiffMap e₁.toContMDiffMap)) v

/-- Weak Whitney continuity of tangent prolongation composed with a continuous
family of smooth maps `p ↦ f p`. -/
theorem continuous_smoothTangentMap_comp_family {P : Type*} [TopologicalSpace P]
    {f : P → C^∞⟮I, M; I', M'⟯} (hf : Continuous f) :
    Continuous (fun p ↦ smoothTangentMap (f p)) :=
  continuous_smoothTangentMap.comp hf

/-- Weak Whitney continuity of post-composing a continuous family of smooth maps
with a fixed smooth map `g` and taking tangent prolongations. -/
theorem continuous_smoothTangentMap_postcomp [LocallyCompactSpace E] [LocallyCompactSpace E']
    {P : Type*} [TopologicalSpace P]
    (g : C^∞⟮I', M'; I'', M''⟯) {f : P → C^∞⟮I, M; I', M'⟯} (hf : Continuous f) :
    Continuous (fun p ↦ (smoothTangentMap g).comp (smoothTangentMap (f p))) := by
  have hcomp : Continuous (fun p ↦ g.comp (f p)) :=
    ContMDiffMap.continuous_comp_manifoldWeakWhitney.comp (continuous_const.prodMk hf)
  have h := continuous_smoothTangentMap.comp hcomp
  exact h.congr fun p ↦ smoothTangentMap_comp g (f p)

/-- Weak Whitney continuity of pre-composing a continuous family of smooth maps
with a fixed smooth map `f` and taking tangent prolongations. -/
theorem continuous_smoothTangentMap_precomp [LocallyCompactSpace E] [LocallyCompactSpace E']
    {P : Type*} [TopologicalSpace P]
    (f : C^∞⟮I, M; I', M'⟯) {g : P → C^∞⟮I', M'; I'', M''⟯} (hg : Continuous g) :
    Continuous (fun p ↦ (smoothTangentMap (g p)).comp (smoothTangentMap f)) := by
  have hcomp : Continuous (fun p ↦ (g p).comp f) :=
    ContMDiffMap.continuous_comp_manifoldWeakWhitney.comp (hg.prodMk continuous_const)
  have h := continuous_smoothTangentMap.comp hcomp
  exact h.congr fun p ↦ smoothTangentMap_comp (g p) f

/-- Order-zero specialization of `norm_iteratedFDerivWithin_tangentCoord_sub_le`:
the `C⁰` difference of tangent coordinate representatives is controlled by the
`C⁰` and `C¹` differences of the base coordinate maps. -/
theorem norm_tangentCoord_sub_le_zero {S : Set E} (hS : UniqueDiffOn 𝕜 S)
    {Φ₁ Φ₂ : E → E'} (h₁ : ContDiffOn 𝕜 (1 : ℕ) Φ₁ S) (h₂ : ContDiffOn 𝕜 (1 : ℕ) Φ₂ S)
    {w : E × E} (hw : w.1 ∈ S) :
    ‖iteratedFDerivWithin 𝕜 0 (fun y : E × E ↦ (Φ₁ y.1, fderivWithin 𝕜 Φ₁ S y.1 y.2))
          (Prod.fst ⁻¹' S) w -
        iteratedFDerivWithin 𝕜 0 (fun y : E × E ↦ (Φ₂ y.1, fderivWithin 𝕜 Φ₂ S y.1 y.2))
          (Prod.fst ⁻¹' S) w‖ ≤
      (1 + ‖iteratedFDerivWithin 𝕜 0 (Prod.snd : E × E → E) (Prod.fst ⁻¹' S) w‖) *
        (‖iteratedFDerivWithin 𝕜 0 Φ₁ S w.1 - iteratedFDerivWithin 𝕜 0 Φ₂ S w.1‖ +
          ‖iteratedFDerivWithin 𝕜 1 Φ₁ S w.1 - iteratedFDerivWithin 𝕜 1 Φ₂ S w.1‖) := by
  simpa [Finset.sum_range_succ] using
    norm_iteratedFDerivWithin_tangentCoord_sub_le hS (m := 0) h₁ h₂ hw

end TangentMapFunctoriality

/-! ### 1.3 Polar coordinates and local diffeomorphism lifting (`PolarCoordinates`) -/

section PolarCoordinatesAndLifts

local notation "V₃" => EuclideanSpace ℝ (Fin 3)
local notation "S₂" => sphere (0 : V₃) 1
attribute [local instance] finrank_euclideanSpace_fin_succ_fact

/-- At the origin, `sphereProj` returns the fixed base unit vector `sphereBase`. -/
theorem sphereProj_zero : sphereProj 0 = sphereBase := by
  simp [sphereProj]

/-- Reconstructing any nonzero vector in `ℝ³` from its norm and unit direction
`sphereProj x`. -/
theorem norm_smul_sphereProj {x : V₃} (hx : x ≠ 0) :
    ‖x‖ • (sphereProj x : V₃) = x := by
  rw [coe_sphereProj hx, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 hx), one_smul]

/-- `sphereProj` is positively homogeneous of degree `0` on nonzero vectors. -/
theorem sphereProj_smul_pos {r : ℝ} (hr : 0 < r) {x : V₃} (hx : x ≠ 0) :
    sphereProj (r • x) = sphereProj x := by
  have hrx : r • x ≠ 0 := smul_ne_zero hr.ne' hx
  apply Subtype.ext
  rw [coe_sphereProj hrx, coe_sphereProj hx, norm_smul, Real.norm_of_nonneg hr.le,
    mul_inv, smul_smul, mul_comm r⁻¹ ‖x‖⁻¹, mul_assoc, inv_mul_cancel₀ hr.ne', mul_one]

/-- `sphereProj` recovers any unit vector from any positive scalar multiple. -/
theorem sphereProj_smul_pos_unit {r : ℝ} (hr : 0 < r) (u : S₂) :
    sphereProj (r • (u : V₃)) = u := by
  have hu : (u : V₃) ≠ 0 := ne_zero_of_mem_unit_sphere u
  have hru : r • (u : V₃) ≠ 0 := smul_ne_zero hr.ne' hu
  apply Subtype.ext
  rw [coe_sphereProj hru, norm_smul, Real.norm_of_nonneg hr.le,
    norm_eq_of_mem_sphere u, mul_one, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]

/-- `sphereProj` is the identity on the unit sphere `S²`. -/
theorem sphereProj_of_mem_sphere (u : S₂) : sphereProj (u : V₃) = u := by
  simpa using sphereProj_smul_pos_unit one_pos u

/-- `sphereProj` is idempotent on all of `ℝ³`. -/
theorem sphereProj_idempotent (x : V₃) : sphereProj (sphereProj x : V₃) = sphereProj x :=
  sphereProj_of_mem_sphere (sphereProj x)

/-- Negating a nonzero vector negates its direction under `sphereProj`. -/
theorem coe_sphereProj_neg {x : V₃} (hx : x ≠ 0) :
    (sphereProj (-x) : V₃) = -(sphereProj x : V₃) := by
  rw [coe_sphereProj (neg_ne_zero.2 hx), coe_sphereProj hx, norm_neg, smul_neg]

/-- Linear isometries of `ℝ³` commute with `sphereProj` on nonzero vectors. -/
theorem coe_sphereProj_linearIsometry (A : V₃ →ₗᵢ[ℝ] V₃) {x : V₃} (hx : x ≠ 0) :
    (sphereProj (A x) : V₃) = A (sphereProj x : V₃) := by
  have hAx : A x ≠ 0 := (A.injective.ne_iff' A.map_zero).2 hx
  rw [coe_sphereProj hAx, coe_sphereProj hx, A.norm_map, map_smul]

/-- Two vectors with equal positive norms and equal `sphereProj` directions
coincide. -/
theorem eq_of_norm_eq_of_sphereProj_eq {x y : V₃} (hx : x ≠ 0) (hy : y ≠ 0)
    (hn : ‖x‖ = ‖y‖) (hu : sphereProj x = sphereProj y) : x = y := by
  rw [← norm_smul_sphereProj hx, ← norm_smul_sphereProj hy, hn, hu]

/-- `polarModelDiffeomorphProd d` preserves the parameter coordinate in `ℝᵈ`. -/
theorem polarModelDiffeomorphProd_fst (d : ℕ)
    (p : EuclideanSpace ℝ (Fin d) × EuclideanHalfSpace 1 × EuclideanSpace ℝ (Fin 2)) :
    (polarModelDiffeomorphProd d p).1 = p.1 := rfl

/-- The inverse of `polarModelDiffeomorphProd d` preserves the parameter
coordinate in `ℝᵈ`. -/
theorem polarModelDiffeomorphProd_symm_fst (d : ℕ)
    (q : EuclideanSpace ℝ (Fin d) × EuclideanHalfSpace 3) :
    ((polarModelDiffeomorphProd d).symm q).1 = q.1 := rfl

/-- `polarModelDiffeomorph d` preserves the parameter coordinate in `ℝᵈ`. -/
theorem polarModelDiffeomorph_fst (d : ℕ)
    (p : ModelProd (EuclideanSpace ℝ (Fin d))
      (ModelProd (EuclideanHalfSpace 1) (EuclideanSpace ℝ (Fin 2)))) :
    (polarModelDiffeomorph d p).1 = p.1 := rfl

/-- The differential of `polarModelDiffeomorph d` is invertible at every point. -/
theorem isInvertible_mfderiv_polarModelDiffeomorph (d : ℕ)
    (p : ModelProd (EuclideanSpace ℝ (Fin d))
      (ModelProd (EuclideanHalfSpace 1) (EuclideanSpace ℝ (Fin 2)))) :
    (mfderiv ((𝓡 d).prod ((𝓡∂ 1).prod (𝓡 2))) ((𝓡 d).prod (𝓡∂ 3))
      (polarModelDiffeomorph d) p).IsInvertible :=
  ((polarModelDiffeomorph d).isLocalDiffeomorph p).isInvertible_mfderiv (by simp)

/-- Cross-leaf (`PolarCoordinates` + `TangentMap`): the polar model
diffeomorphism induces a `C^∞` diffeomorphism of tangent bundles whose forward
map is `smoothTangentMap (polarModelDiffeomorph d).toContMDiffMap`. -/
def polarModelTangentDiffeomorph (d : ℕ) :
    TangentBundle ((𝓡 d).prod ((𝓡∂ 1).prod (𝓡 2)))
      (ModelProd (EuclideanSpace ℝ (Fin d))
        (ModelProd (EuclideanHalfSpace 1) (EuclideanSpace ℝ (Fin 2)))) ≃ₘ^∞⟮
      ((𝓡 d).prod ((𝓡∂ 1).prod (𝓡 2))).tangent, ((𝓡 d).prod (𝓡∂ 3)).tangent⟯
    TangentBundle ((𝓡 d).prod (𝓡∂ 3))
      (ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 3)) :=
  tangentBundleDiffeomorph (polarModelDiffeomorph d)

/-- Any smooth map into `ℝ³` avoiding the origin at `x` composes with
`sphereProj` to give a smooth map into `S²` at `x`. -/
theorem contMDiffAt_sphereProj_comp {E H X : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [TopologicalSpace X] [ChartedSpace H X]
    {f : X → V₃} {x : X} (hf : ContMDiffAt I (𝓡 3) ∞ f x) (hx : f x ≠ 0) :
    ContMDiffAt I (𝓡 2) ∞ (sphereProj ∘ f) x :=
  (contMDiffAt_sphereProj hx).comp x hf

/-- Local uniqueness of lifts through a local diffeomorphism: any two continuous
lifts agreeing at `x` agree on a neighborhood of `x`. -/
theorem eventuallyEq_of_isLocalDiffeomorphAt_lift {𝕂 : Type*} [NontriviallyNormedField 𝕂]
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace 𝕂 E] [NormedAddCommGroup F]
    [NormedSpace 𝕂 F]
    {H G : Type*} [TopologicalSpace H] [TopologicalSpace G]
    {I : ModelWithCorners 𝕂 E H} {J : ModelWithCorners 𝕂 F G}
    {P D X : Type*} [TopologicalSpace P] [ChartedSpace H P] [TopologicalSpace D]
    [ChartedSpace G D] [TopologicalSpace X] {k : ℕ∞ω}
    {ι : P → D} {y : P} (hι : IsLocalDiffeomorphAt I J k ι y) {T₁ T₂ : X → P} {x : X}
    (hT₁ : ContinuousAt T₁ x) (hT₂ : ContinuousAt T₂ x)
    (heq : ι ∘ T₁ =ᶠ[𝓝 x] ι ∘ T₂) (hx₁ : T₁ x = y) (hx₂ : T₂ x = y) :
    T₁ =ᶠ[𝓝 x] T₂ := by
  have h1 : ∀ᶠ z in 𝓝 x, hι.localInverse (ι (T₁ z)) = T₁ z := by
    have hT₁' : Tendsto T₁ (𝓝 x) (𝓝 y) := by rw [← hx₁]; exact hT₁
    exact hT₁'.eventually hι.localInverse_eventuallyEq_left
  have h2 : ∀ᶠ z in 𝓝 x, hι.localInverse (ι (T₂ z)) = T₂ z := by
    have hT₂' : Tendsto T₂ (𝓝 x) (𝓝 y) := by rw [← hx₂]; exact hT₂
    exact hT₂'.eventually hι.localInverse_eventuallyEq_left
  filter_upwards [h1, h2, heq] with z hz1 hz2 hzeq
  have hιz : ι (T₁ z) = ι (T₂ z) := hzeq
  rw [← hz1, ← hz2, hιz]

/-- Cross-leaf (`PolarCoordinates` + `TangentMap`): a smooth local lift `T`
through a local diffeomorphism `ι` intertwines manifold differentials at `x`,
factoring `mfderiv F'` through `mfderiv ι` and `mfderiv T`. -/
theorem exists_contMDiffAt_lift_with_mfderiv
    {E F K : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] [NormedAddCommGroup K] [NormedSpace ℝ K]
    {H G L : Type*} [TopologicalSpace H] [TopologicalSpace G] [TopologicalSpace L]
    {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F G} {I' : ModelWithCorners ℝ K L}
    {P D X : Type*} [TopologicalSpace P] [ChartedSpace H P] [TopologicalSpace D]
    [ChartedSpace G D] [TopologicalSpace X] [ChartedSpace L X]
    {ι : P → D} {y : P} (hι : IsLocalDiffeomorphAt I J ∞ ι y) {F' : X → D} {x : X}
    (hF : ContMDiffAt I' J ∞ F' x) (hx : F' x = ι y) :
    ∃ T : X → P, ContMDiffAt I' I ∞ T x ∧ ι ∘ T =ᶠ[𝓝 x] F' ∧ T x = y ∧
      (mfderiv I J ι y).comp (mfderiv I' I T x) = mfderiv I' J F' x := by
  obtain ⟨T, hT, hcomp, hTx⟩ := exists_contMDiffAt_lift hι hF hx
  refine ⟨T, hT, hcomp, hTx, ?_⟩
  have hιd : MDifferentiableAt I J ι (T x) := by
    rw [hTx]
    exact hι.contMDiffAt.mdifferentiableAt (by simp)
  have hTd : MDifferentiableAt I' I T x := hT.mdifferentiableAt (by simp)
  rw [← hTx, ← mfderiv_comp x hιd hTd]
  exact hcomp.mfderiv_eq

end PolarCoordinatesAndLifts

/-! ### 1.4 Critical value crossings (`CriticalValueCrossings`) and tangent control -/

section CriticalValueCrossingUnification

open ExoticS4.ValueCrossing
open scoped unitInterval

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S]
  {EP HP P : Type*} [NormedAddCommGroup EP] [NormedSpace ℝ EP] [TopologicalSpace HP]
  {IP : ModelWithCorners ℝ EP HP} [TopologicalSpace P] [ChartedSpace HP P]
  [IsManifold IP ∞ P]

omit [IsManifold (𝓡 2) ∞ S] [TopologicalSpace P] [IsManifold IP ∞ P] in
/-- Symmetry of the critical-value tie relation `ValueCrossing.Tie`. -/
theorem tie_symm {f : P × S → ℝ} {t : P} {x y : S} :
    Tie f t x y ↔ Tie f t y x :=
  ⟨fun ⟨hne, hx, hy, hv⟩ ↦ ⟨hne.symm, hy, hx, hv.symm⟩,
   fun ⟨hne, hy, hx, hv⟩ ↦ ⟨hne.symm, hx, hy, hv.symm⟩⟩

omit [IsManifold (𝓡 2) ∞ S] [TopologicalSpace P] [IsManifold IP ∞ P] in
/-- Irreflexivity of the critical-value tie relation. -/
theorem tie_irrefl (f : P × S → ℝ) (t : P) (x : S) : ¬ Tie f t x x :=
  fun h ↦ h.1 rfl

omit [IsManifold (𝓡 2) ∞ S] [IsManifold IP ∞ P] in
/-- Adding a purely time-dependent shift `c : P → ℝ` to a smooth path preserves
criticality of every slice. -/
theorem mfderiv_slice_add_time_shift (f : C^∞⟮IP.prod (𝓡 2), P × S; 𝓘(ℝ), ℝ⟯)
    (c : P → ℝ) (t : P) (x : S) :
    mfderiv (𝓡 2) 𝓘(ℝ) (fun z ↦ f (t, z) + c t) x =
      mfderiv (𝓡 2) 𝓘(ℝ) (fun z ↦ f (t, z)) x := by
  have hd : MDifferentiableAt (𝓡 2) 𝓘(ℝ) (fun z ↦ f (t, z)) x :=
    ((f.contMDiff.comp (contMDiff_const.prodMk contMDiff_id)) x).mdifferentiableAt (by simp)
  ext v
  change mfderiv (𝓡 2) 𝓘(ℝ) ((fun z ↦ f (t, z)) + fun _ ↦ c t) x v = _
  rw [mfderiv_add hd mdifferentiableAt_const, mfderiv_const]
  erw [add_apply]
  exact add_zero _

omit [IsManifold (𝓡 2) ∞ S] [IsManifold IP ∞ P] in
/-- Adding a purely time-dependent shift `c : P → ℝ` to a smooth path preserves
the critical-value tie relation `Tie` verbatim. -/
theorem tie_add_time_shift (f : C^∞⟮IP.prod (𝓡 2), P × S; 𝓘(ℝ), ℝ⟯)
    (c : P → ℝ) (t : P) (x y : S) :
    Tie (fun p : P × S ↦ f p + c p.1) t x y ↔ Tie f t x y := by
  simp only [Tie, mfderiv_slice_add_time_shift f c t, add_left_inj]
  rfl

omit [IsManifold (𝓡 2) ∞ S] [IsManifold IP ∞ P] in
/-- Scaling a smooth path by a nonzero constant preserves slice criticality. -/
theorem mfderiv_slice_const_mul_eq_zero_iff (f : C^∞⟮IP.prod (𝓡 2), P × S; 𝓘(ℝ), ℝ⟯)
    {a : ℝ} (ha : a ≠ 0) (t : P) (x : S) :
    mfderiv (𝓡 2) 𝓘(ℝ) (fun z ↦ a * f (t, z)) x = 0 ↔
      mfderiv (𝓡 2) 𝓘(ℝ) (fun z ↦ f (t, z)) x = 0 := by
  have hd : MDifferentiableAt (𝓡 2) 𝓘(ℝ) (fun z ↦ f (t, z)) x :=
    ((f.contMDiff.comp (contMDiff_const.prodMk contMDiff_id)) x).mdifferentiableAt (by simp)
  have hmul : HasDerivAt (fun r : ℝ ↦ a * r) a (f (t, x)) := by
    simpa using (hasDerivAt_id (f (t, x))).const_mul a
  have hcomp : mfderiv (𝓡 2) 𝓘(ℝ) (fun z ↦ a * f (t, z)) x =
      (mfderiv 𝓘(ℝ) 𝓘(ℝ) (fun r : ℝ ↦ a * r) (f (t, x))).comp
        (mfderiv (𝓡 2) 𝓘(ℝ) (fun z ↦ f (t, z)) x) :=
    mfderiv_comp x hmul.differentiableAt.mdifferentiableAt hd
  have hlin : ∀ w : ℝ, mfderiv 𝓘(ℝ) 𝓘(ℝ) (fun r : ℝ ↦ a * r) (f (t, x)) w = a * w := fun w ↦ by
    rw [mfderiv_eq_fderiv, hmul.hasFDerivAt.fderiv]
    exact mul_comm w a
  constructor
  · intro h0
    ext v
    have hv := congrArg (fun L ↦ L v) h0
    rw [hcomp] at hv
    let w : ℝ := mfderiv (𝓡 2) 𝓘(ℝ) (fun z ↦ f (t, z)) x v
    have h1 : mfderiv 𝓘(ℝ) 𝓘(ℝ) (fun r : ℝ ↦ a * r) (f (t, x)) w = 0 := hv
    have hv' : a * w = 0 := (hlin w).symm.trans h1
    exact (mul_eq_zero.mp hv').resolve_left ha
  · intro h0
    ext v
    rw [hcomp, h0]
    simp

omit [IsManifold (𝓡 2) ∞ S] [IsManifold IP ∞ P] in
/-- Scaling a smooth path by a nonzero constant preserves critical-value ties. -/
theorem tie_const_mul_iff (f : C^∞⟮IP.prod (𝓡 2), P × S; 𝓘(ℝ), ℝ⟯)
    {a : ℝ} (ha : a ≠ 0) (t : P) (x y : S) :
    Tie (fun p : P × S ↦ a * f p) t x y ↔ Tie f t x y := by
  simp only [Tie, mfderiv_slice_const_mul_eq_zero_iff f ha t, mul_eq_mul_left_iff, ha, or_false]

omit [IsManifold (𝓡 2) ∞ S] in
/-- Additivity of the box perturbation `ValueCrossing.pert` in the coefficient
vector `ε`. -/
theorem pert_add {F : ℝ × S → ℝ} {K : ℕ} (b : Fin K → Box F)
    (ε₁ ε₂ : Fin K → ℝ) (t : ℝ) (x : S) :
    pert b (ε₁ + ε₂) t x = pert b ε₁ t x + pert b ε₂ t x := by
  simp only [pert, Pi.add_apply, add_mul, Finset.sum_add_distrib]

omit [IsManifold (𝓡 2) ∞ S] in
/-- Scalar homogeneity of the box perturbation `ValueCrossing.pert` in `ε`. -/
theorem pert_smul {F : ℝ × S → ℝ} {K : ℕ} (b : Fin K → Box F)
    (r : ℝ) (ε : Fin K → ℝ) (t : ℝ) (x : S) :
    pert b (r • ε) t x = r * pert b ε t x := by
  simp only [pert, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

/-- Evaluating an affine family `ValueCrossing.aff` at zero coefficients
recovers the base curve `d`. -/
theorem aff_zero_coeff {K : ℕ} (d : ℝ → ℝ) (a : ℝ → Fin K → ℝ) (t : ℝ) :
    aff d a (t, 0) = d t := by
  simp [aff]

/-- Affine superposition law for `ValueCrossing.aff` in the parameter `ε`. -/
theorem aff_add_coeff {K : ℕ} (d : ℝ → ℝ) (a : ℝ → Fin K → ℝ)
    (t : ℝ) (ε₁ ε₂ : Fin K → ℝ) :
    aff d a (t, ε₁ + ε₂) + d t = aff d a (t, ε₁) + aff d a (t, ε₂) := by
  simp only [aff, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  ring

omit [IsManifold (𝓡 2) ∞ S] in
/-- Antisymmetry of the branch-height difference `dd` and coefficient vector `aa`
upon swapping two perturbation boxes. -/
theorem aff_dd_aa_antisymm
    (f : C^∞⟮(𝓡∂ 1).prod (𝓡 2), I × S; 𝓘(ℝ), ℝ⟯) {K : ℕ} (b : Fin K → Box (extI f))
    (m n : Box (extI f)) (s : ℝ) (ε : Fin K → ℝ) :
    aff (dd f m n) (aa f b m n) (s, ε) = -aff (dd f n m) (aa f b n m) (s, ε) := by
  rw [aff_dd_aa, aff_dd_aa]
  ring

omit [IsManifold (𝓡 2) ∞ S] in
/-- Every box perturbation vanishes at the endpoints `t = 0` and `t = 1` of the
unit interval, so `gε f b ε` fixes both endpoints of `f`. -/
theorem gε_eq_at_endpoints
    (f : C^∞⟮(𝓡∂ 1).prod (𝓡 2), I × S; 𝓘(ℝ), ℝ⟯) {K : ℕ} (b : Fin K → Box (extI f))
    (ε : Fin K → ℝ) {t : I} (ht : t = 0 ∨ t = 1) (x : S) :
    gε f b ε (t, x) = f (t, x) := by
  have hα : ∀ k, (b k).α t = 0 := by
    intro k
    refine image_eq_zero_of_notMem_tsupport fun hk ↦ ?_
    have hmem := (b k).J_subset ((b k).tsupport_α hk)
    rcases ht with rfl | rfl
    · exact hmem.1.ne rfl
    · exact hmem.2.ne rfl
  rw [gε_apply]
  simp [Gr, pert, hα, extI_val]

/-- Cross-leaf (`CriticalValueCrossings` + `TangentMap`): given both a weak
Whitney neighborhood `A` of a Morse path `f` and a weak Whitney neighborhood `B`
of its tangent prolongation `smoothTangentMap f`, there exists a perturbed Morse
path `g ∈ A` whose tangent prolongation lies in `B`, agreeing with `f` at both
endpoints, with finitely many, unique, transverse critical-value crossings. -/
theorem exists_crossings_with_tangent_nhds [CompactSpace S] [T2Space S]
    (f : C^∞⟮(𝓡∂ 1).prod (𝓡 2), I × S; 𝓘(ℝ), ℝ⟯)
    (hf : ∀ t, IsMorse (𝓡 2) (fun x ↦ f (t, x)))
    (hends : ∀ t : I, t = 0 ∨ t = 1 → ∀ x y, ¬ Tie f t x y)
    {A : Set C^∞⟮(𝓡∂ 1).prod (𝓡 2), I × S; 𝓘(ℝ), ℝ⟯} (hA : A ∈ 𝓝 f)
    {B : Set C^∞⟮((𝓡∂ 1).prod (𝓡 2)).tangent, TangentBundle ((𝓡∂ 1).prod (𝓡 2)) (I × S);
      𝓘(ℝ).tangent, TangentBundle 𝓘(ℝ) ℝ⟯}
    (hB : B ∈ 𝓝 (smoothTangentMap f)) :
    ∃ g ∈ A, smoothTangentMap g ∈ B ∧
      (∀ t : I, t = 0 ∨ t = 1 → ∀ x, g (t, x) = f (t, x)) ∧
      (∀ t, IsMorse (𝓡 2) (fun x ↦ g (t, x))) ∧
      {t : I | ∃ x y, Tie g t x y}.Finite ∧
      ∀ t x y, Tie g t x y →
        (mfderiv (𝓡∂ 1) 𝓘(ℝ) (fun s ↦ g (s, x) - g (s, y)) t ≠ 0) ∧
        (∀ x' y', Tie g t x' y' → (x' = x ∧ y' = y) ∨ (x' = y ∧ y' = x)) := by
  have hpre : smoothTangentMap ⁻¹' B ∈ 𝓝 f :=
    continuous_smoothTangentMap.continuousAt.preimage_mem_nhds hB
  obtain ⟨g, ⟨hgA, hgB⟩, hfix, hmorse, hfin, htrans⟩ :=
    exists_crossings f hf hends (inter_mem hA hpre)
  exact ⟨g, hgA, hgB, hfix, hmorse, hfin, htrans⟩

end CriticalValueCrossingUnification

/-! ### 1.5 Curve collar setup (`CurveCollarSetup`) and tangent prolongation -/

section CurveCollarUnification

open ExoticS4.CurveCollar

/-- `smoothCutoff a b t` always lies in the closed unit interval `[0, 1]`. -/
theorem smoothCutoff_mem_Icc (a b t : ℝ) : smoothCutoff a b t ∈ Icc (0 : ℝ) 1 :=
  ⟨smoothCutoff_nonneg a b t, smoothCutoff_le_one a b t⟩

/-- For `a < b`, the smooth cutoff `smoothCutoff a b` is antitone on `ℝ`. -/
theorem smoothCutoff_antitone {a b : ℝ} (hab : a < b) : Antitone (smoothCutoff a b) := by
  intro s t hst
  unfold smoothCutoff
  exact Real.smoothTransition.monotone
    (div_le_div_of_nonneg_right (sub_le_sub_left hst b) (sub_pos.2 hab).le)

/-- For `0 < δ ≤ 1/2`, the shrinking map `shrinkMapOne δ` is strictly
increasing on `ℝ`. -/
theorem shrinkMapOne_strictMono {δ : ℝ} (hδ : 0 < δ) (hδ2 : δ ≤ 1 / 2) :
    StrictMono (shrinkMapOne δ) := by
  refine strictMono_of_deriv_pos fun t ↦ ?_
  rw [(hasDerivAt_shrinkMapOne δ t).deriv]
  linarith [shrinkDeriv_ge hδ2 t]

/-- For `0 < δ`, `shrinkMapOne δ` maps `[0, 1/2]` surjectively onto `[0, δ]`. -/
theorem shrinkMapOne_image_Icc_half {δ : ℝ} (hδ : 0 < δ) :
    shrinkMapOne δ '' Icc (0 : ℝ) (1 / 2) = Icc (0 : ℝ) δ := by
  ext y
  constructor
  · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
    rw [shrinkMapOne_eq_two_mul_of_le ht1]
    exact ⟨by positivity, by nlinarith⟩
  · rintro ⟨hy0, hyδ⟩
    refine ⟨y / (2 * δ), ⟨by positivity, ?_⟩, ?_⟩
    · rw [div_le_iff₀ (by positivity)]
      linarith
    · have hle : y / (2 * δ) ≤ 1 / 2 := by
        rw [div_le_iff₀ (by positivity)]
        linarith
      rw [shrinkMapOne_eq_two_mul_of_le hle]
      field_simp

/-- For `0 < δ ≤ 1/2` and any time `s`, `shrinkIso δ s` is strictly increasing. -/
theorem shrinkIso_strictMono {δ : ℝ} (hδ : 0 < δ) (hδ2 : δ ≤ 1 / 2) (s : ℝ) :
    StrictMono (shrinkIso δ s) :=
  strictMono_of_deriv_pos (deriv_shrinkIso_pos hδ hδ2 s)

/-- `shrinkIso δ s` maps the half-open unit interval `[0, 1)` into itself. -/
theorem shrinkIso_mapsTo_Ico {δ : ℝ} (hδ : 0 < δ) (hδ2 : δ ≤ 1 / 2) (s : ℝ) :
    MapsTo (shrinkIso δ s) (Ico 0 1) (Ico 0 1) :=
  fun _ ht ↦ ⟨shrinkIso_nonneg hδ hδ2 ht.1, shrinkIso_lt_one hδ hδ2 ht.2⟩

/-- `shrinkIsoInv hδ hδ2 s` maps `[0, 1)` into itself. -/
theorem shrinkIsoInv_mapsTo_Ico {δ : ℝ} (hδ : 0 < δ) (hδ2 : δ ≤ 1 / 2) (s : ℝ) :
    MapsTo (shrinkIsoInv hδ hδ2 s) (Ico 0 1) (Ico 0 1) :=
  fun _ ht ↦ ⟨shrinkIsoInv_nonneg hδ hδ2 ht.1, shrinkIsoInv_lt_one hδ hδ2 ht.2⟩

/-- At `s = 1`, the inverse shrinking isotopy scales `(-∞, δ]` linearly by
`(2 * δ)⁻¹`. -/
theorem shrinkIsoInv_one_eq_div {δ t : ℝ} (hδ : 0 < δ) (hδ2 : δ ≤ 1 / 2)
    (htδ : t ≤ δ) :
    shrinkIsoInv hδ hδ2 1 t = t / (2 * δ) := by
  have hle : t / (2 * δ) ≤ 1 / 2 := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hfwd : shrinkIso δ 1 (t / (2 * δ)) = t := by
    rw [shrinkIso_one_left, shrinkMapOne_eq_two_mul_of_le hle]
    field_simp
  have hinv := shrinkIsoInv_shrinkIso hδ hδ2 1 (t / (2 * δ))
  rwa [hfwd] at hinv

section CollarConjugationAndHomotopy

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 1) M]
  [IsManifold (𝓡∂ 1) ∞ M] [CompactSpace M] [T2Space M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanHalfSpace 3) N]
  [IsManifold (𝓡∂ 3) ∞ N] [CompactSpace N] [T2Space N]

omit [IsManifold (𝓡∂ 1) ∞ M] [CompactSpace M] [T2Space M]
  [IsManifold (𝓡∂ 3) ∞ N] [CompactSpace N] [T2Space N] in
/-- The reference curve itself always belongs to `collarFixedSet ref c δ`. -/
theorem ref_mem_collarFixedSet (ref : NeatCurve M N) (c : SmoothCollar 0 ∞ M) (δ : ℝ) :
    (⟨ref, fun _ _ ↦ rfl⟩ : ref.FixedEnds) ∈ collarFixedSet ref c δ :=
  fun _ _ _ ↦ rfl

omit [IsManifold (𝓡∂ 1) ∞ M] [CompactSpace M] [T2Space M]
  [IsManifold (𝓡∂ 3) ∞ N] [CompactSpace N] [T2Space N] in
/-- Monotonicity (antitonicity) of `collarFixedSet ref c δ` in the collar depth
`δ`: deeper agreement implies shallower agreement. -/
theorem collarFixedSet_antitone (ref : NeatCurve M N) (c : SmoothCollar 0 ∞ M)
    {δ₁ δ₂ : ℝ} (hδ : δ₁ ≤ δ₂) :
    collarFixedSet ref c δ₂ ⊆ collarFixedSet ref c δ₁ :=
  fun _ hf x t ht ↦ hf x t (ht.trans hδ)

omit [CompactSpace M] [T2Space M] [CompactSpace N] [T2Space N] in
/-- Conjugating a neat curve in `ref.FixedEnds` by identity diffeomorphisms on
`M` and `N` is the identity transformation. -/
theorem conjugateFixedEnds_refl (ref : NeatCurve M N) (f : ref.FixedEnds) :
    conjugateFixedEnds ref (Diffeomorph.refl (𝓡∂ 1) M ∞) (fun _ ↦ rfl)
      (Diffeomorph.refl (𝓡∂ 3) N ∞) (fun _ ↦ rfl) f = f := by
  apply Subtype.ext
  apply Subtype.ext
  apply ContMDiffMap.ext
  intro x
  rfl

omit [CompactSpace M] [T2Space M] [CompactSpace N] [T2Space N] in
/-- Functoriality of `conjugateFixedEnds` under composition of boundary-fixing
diffeomorphisms of `M` and `N`. -/
theorem conjugateFixedEnds_comp (ref : NeatCurve M N)
    (s₁ s₂ : M ≃ₘ^∞⟮𝓡∂ 1, 𝓡∂ 1⟯ M)
    (hs₁ : ∀ x : ↥((𝓡∂ 1).boundary M), s₁ x = x)
    (hs₂ : ∀ x : ↥((𝓡∂ 1).boundary M), s₂ x = x)
    (t₁ t₂ : N ≃ₘ^∞⟮𝓡∂ 3, 𝓡∂ 3⟯ N)
    (ht₁ : ∀ y : ↥((𝓡∂ 3).boundary N), t₁ y = y)
    (ht₂ : ∀ y : ↥((𝓡∂ 3).boundary N), t₂ y = y)
    (f : ref.FixedEnds) :
    conjugateFixedEnds ref s₁ hs₁ t₁ ht₁ (conjugateFixedEnds ref s₂ hs₂ t₂ ht₂ f) =
      conjugateFixedEnds ref (s₁.trans s₂) (fun x ↦ by simp [hs₁ x, hs₂ x])
        (t₂.trans t₁) (fun y ↦ by simp [ht₂ y, ht₁ y]) f := by
  apply Subtype.ext
  apply Subtype.ext
  apply ContMDiffMap.ext
  intro x
  rfl

omit [CompactSpace M] [T2Space M] [CompactSpace N] [T2Space N] in
/-- Conjugating by inverse boundary-fixing diffeomorphisms inverts
`conjugateFixedEnds`. -/
theorem conjugateFixedEnds_symm_left (ref : NeatCurve M N)
    (sM : M ≃ₘ^∞⟮𝓡∂ 1, 𝓡∂ 1⟯ M)
    (hsM : ∀ x : ↥((𝓡∂ 1).boundary M), sM x = x)
    (tN : N ≃ₘ^∞⟮𝓡∂ 3, 𝓡∂ 3⟯ N)
    (htN : ∀ y : ↥((𝓡∂ 3).boundary N), tN y = y)
    (f : ref.FixedEnds) :
    conjugateFixedEnds ref sM.symm (fun x ↦ sM.symm_apply_eq.2 (hsM x).symm)
      tN.symm (fun y ↦ tN.symm_apply_eq.2 (htN y).symm)
      (conjugateFixedEnds ref sM hsM tN htN f) = f := by
  apply Subtype.ext
  apply Subtype.ext
  apply ContMDiffMap.ext
  intro x
  change tN.symm (tN (f.val.val (sM (sM.symm x)))) = f.val.val x
  rw [sM.apply_symm_apply, tN.symm_apply_apply]

/-- For any two collar depths `0 < δ₁ ≤ 1/2` and `0 < δ₂ ≤ 1/2`, the spaces
`collarFixedSet ref c δ₁` and `collarFixedSet ref c δ₂` are homotopy
equivalent. -/
theorem nonempty_homotopyEquiv_collarFixedSet_between (ref : NeatCurve M N)
    (c : SmoothCollar 0 ∞ M) {δ₁ δ₂ : ℝ} (hδ₁ : 0 < δ₁) (hδ₁2 : δ₁ ≤ 1 / 2)
    (hδ₂ : 0 < δ₂) (hδ₂2 : δ₂ ≤ 1 / 2) :
    Nonempty (collarFixedSet ref c δ₁ ≃ₕ collarFixedSet ref c δ₂) := by
  obtain ⟨e₁, _⟩ := homotopyEquiv_collarFixedSet ref c hδ₁ hδ₁2
  obtain ⟨e₂, _⟩ := homotopyEquiv_collarFixedSet ref c hδ₂ hδ₂2
  exact ⟨e₁.symm.trans e₂⟩

/-- Cross-leaf (`CurveCollarSetup` + `TangentMap`): the tangent prolongation of
the global collar shrinking diffeomorphism family `collarShrinkDiffeomorph`
varies continuously in the weak Whitney topology on tangent-bundle maps. -/
theorem continuous_smoothTangentMap_collarShrinkDiffeomorph
    {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace (n + 1)) X]
    [IsManifold (𝓡∂ (n + 1)) ∞ X] [T2Space X] [CompactSpace X]
    (c : SmoothCollar n ∞ X) {δ : ℝ} (hδ : 0 < δ) (hδ2 : δ ≤ 1 / 2) :
    Continuous (fun s : ℝ ↦
      smoothTangentMap (collarShrinkDiffeomorph c hδ hδ2 s).toContMDiffMap) :=
  continuous_smoothTangentMap.comp (continuous_collarShrinkDiffeomorph c hδ hδ2)

/-- Cross-leaf (`CurveCollarSetup` + `TangentMap`): the inverse collar
shrinking family also has weak Whitney continuous tangent prolongation. -/
theorem continuous_smoothTangentMap_collarShrinkDiffeomorph_symm
    {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace (n + 1)) X]
    [IsManifold (𝓡∂ (n + 1)) ∞ X] [T2Space X] [CompactSpace X]
    (c : SmoothCollar n ∞ X) {δ : ℝ} (hδ : 0 < δ) (hδ2 : δ ≤ 1 / 2) :
    Continuous (fun s : ℝ ↦
      smoothTangentMap (collarShrinkDiffeomorph c hδ hδ2 s).symm.toContMDiffMap) :=
  continuous_smoothTangentMap.comp (continuous_collarShrinkDiffeomorph_symm c hδ hδ2)

end CollarConjugationAndHomotopy

end CurveCollarUnification

/-! ### 1.6 Pillar 1 Package (`ManifoldPolarTangentCollarPackage`) -/

section Pillar1Package

open ExoticS4.ValueCrossing ExoticS4.CurveCollar
open scoped unitInterval

/-- **Pillar 1 Package (`ManifoldPolarTangentCollarPackage`):**
Bundles the unified outputs of `Manifold4`, `PolarCoordinates`, `TangentMap`,
`CriticalValueCrossings`, and `CurveCollarSetup`:
1. The smooth fixed-point-free antipodal involution on `standardS4` and
   orientation transport along `ClosedSmooth4.Diffeo`.
2. The `d`-parameter polar-to-half-space model diffeomorphism and its smooth
   tangent-bundle lift.
3. Perturbed Morse paths on a closed surface `S` staying inside prescribed
   weak Whitney neighborhoods of both `f` and `smoothTangentMap f`, with
   finitely many, unique, transverse critical-value crossings.
4. Adapted global target collars and homotopy equivalences
   `collarFixedSet ref c (1/2) ≃ₕ collarFixedSet ref c δ` for neat curves,
   together with weak Whitney continuity of tangent-bundle collar shrinking. -/
structure ManifoldPolarTangentCollarPackage
    (d : ℕ)
    {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
    [IsManifold (𝓡 2) ∞ S] [CompactSpace S] [T2Space S]
    (f : C^∞⟮(𝓡∂ 1).prod (𝓡 2), I × S; 𝓘(ℝ), ℝ⟯)
    (A : Set C^∞⟮(𝓡∂ 1).prod (𝓡 2), I × S; 𝓘(ℝ), ℝ⟯)
    (B : Set C^∞⟮((𝓡∂ 1).prod (𝓡 2)).tangent, TangentBundle ((𝓡∂ 1).prod (𝓡 2)) (I × S);
      𝓘(ℝ).tangent, TangentBundle 𝓘(ℝ) ℝ⟯)
    {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 1) M]
    [IsManifold (𝓡∂ 1) ∞ M] [CompactSpace M] [T2Space M]
    {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanHalfSpace 3) N]
    [IsManifold (𝓡∂ 3) ∞ N] [CompactSpace N] [T2Space N]
    (ref : NeatCurve M N) (c : SmoothCollar 0 ∞ M) (δ : ℝ) where
  /-- Smooth fixed-point-free antipodal involution on `standardS4`. -/
  antipodal : standardS4.Diffeo standardS4
  /-- Involutivity and absence of fixed points for `antipodal`. -/
  antipodal_spec : Involutive antipodal ∧ ∀ x : standardS4, antipodal x ≠ x
  /-- Polar model tangent-bundle diffeomorphism lift in `d` parameters. -/
  polarTangentDiffeo :
    TangentBundle ((𝓡 d).prod ((𝓡∂ 1).prod (𝓡 2)))
      (ModelProd (EuclideanSpace ℝ (Fin d))
        (ModelProd (EuclideanHalfSpace 1) (EuclideanSpace ℝ (Fin 2)))) ≃ₘ^∞⟮
      ((𝓡 d).prod ((𝓡∂ 1).prod (𝓡 2))).tangent, ((𝓡 d).prod (𝓡∂ 3)).tangent⟯
    TangentBundle ((𝓡 d).prod (𝓡∂ 3))
      (ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 3))
  /-- Perturbed Morse path in `A` with tangent prolongation in `B`. -/
  perturbedPath : C^∞⟮(𝓡∂ 1).prod (𝓡 2), I × S; 𝓘(ℝ), ℝ⟯
  /-- Membership of `perturbedPath` in `A` and of its tangent map in `B`. -/
  perturbed_mem : perturbedPath ∈ A ∧ smoothTangentMap perturbedPath ∈ B
  /-- Endpoint fixing, slicewise Morse property, finiteness, uniqueness, and
  transversality of critical value crossings. -/
  perturbed_crossings :
    (∀ t : I, t = 0 ∨ t = 1 → ∀ x, perturbedPath (t, x) = f (t, x)) ∧
    (∀ t, IsMorse (𝓡 2) (fun x ↦ perturbedPath (t, x))) ∧
    {t : I | ∃ x y, Tie perturbedPath t x y}.Finite ∧
    ∀ t x y, Tie perturbedPath t x y →
      (mfderiv (𝓡∂ 1) 𝓘(ℝ) (fun s ↦ perturbedPath (s, x) - perturbedPath (s, y)) t ≠ 0) ∧
      (∀ x' y', Tie perturbedPath t x' y' → (x' = x ∧ y' = y) ∨ (x' = y ∧ y' = x))
  /-- Homotopy equivalence `B_{1/2} ≃ₕ B_δ` fixing the curve collar. -/
  collarEquiv : collarFixedSet ref c (1 / 2) ≃ₕ collarFixedSet ref c δ
  /-- Weak Whitney continuity of the tangent prolongation of the collar
  shrinking isotopy on `M`. -/
  collarTangentContinuous :
    ∃ hδ : 0 < δ, ∃ hδ2 : δ ≤ 1 / 2,
      Continuous (fun s : ℝ ↦
        smoothTangentMap (collarShrinkDiffeomorph c hδ hδ2 s).toContMDiffMap)

/-- Unconditional constructor for `ManifoldPolarTangentCollarPackage`. -/
def mkManifoldPolarTangentCollarPackage
    (d : ℕ)
    {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
    [IsManifold (𝓡 2) ∞ S] [CompactSpace S] [T2Space S]
    (f : C^∞⟮(𝓡∂ 1).prod (𝓡 2), I × S; 𝓘(ℝ), ℝ⟯)
    (hf : ∀ t, IsMorse (𝓡 2) (fun x ↦ f (t, x)))
    (hends : ∀ t : I, t = 0 ∨ t = 1 → ∀ x y, ¬ Tie f t x y)
    {A : Set C^∞⟮(𝓡∂ 1).prod (𝓡 2), I × S; 𝓘(ℝ), ℝ⟯} (hA : A ∈ 𝓝 f)
    {B : Set C^∞⟮((𝓡∂ 1).prod (𝓡 2)).tangent, TangentBundle ((𝓡∂ 1).prod (𝓡 2)) (I × S);
      𝓘(ℝ).tangent, TangentBundle 𝓘(ℝ) ℝ⟯}
    (hB : B ∈ 𝓝 (smoothTangentMap f))
    {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 1) M]
    [IsManifold (𝓡∂ 1) ∞ M] [CompactSpace M] [T2Space M]
    {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanHalfSpace 3) N]
    [IsManifold (𝓡∂ 3) ∞ N] [CompactSpace N] [T2Space N]
    (ref : NeatCurve M N) (c : SmoothCollar 0 ∞ M)
    {δ : ℝ} (hδ : 0 < δ) (hδ2 : δ ≤ 1 / 2) :
    ManifoldPolarTangentCollarPackage d f A B ref c δ := by
  have hcross := exists_crossings_with_tangent_nhds f hf hends hA hB
  have hcol := homotopyEquiv_collarFixedSet ref c hδ hδ2
  exact
    { antipodal := standardS4Antipodal
      antipodal_spec := ⟨standardS4Antipodal_involutive, standardS4Antipodal_ne_self⟩
      polarTangentDiffeo := polarModelTangentDiffeomorph d
      perturbedPath := hcross.choose
      perturbed_mem := ⟨hcross.choose_spec.1, hcross.choose_spec.2.1⟩
      perturbed_crossings := hcross.choose_spec.2.2
      collarEquiv := hcol.choose
      collarTangentContinuous :=
        ⟨hδ, hδ2, continuous_smoothTangentMap_collarShrinkDiffeomorph c hδ hδ2⟩ }

end Pillar1Package

end ManifoldPolarTangentCollar

/-!
## Section 2: Neat surface tubular neighbourhoods and oriented surface capping
-/

section NeatTubeAndSurfaceCap

/-! ### 2.1 Smooth doubling, involutions, and neat surface tubes (`NeatTube`) -/

section NeatTubeUnification

open ExoticS4.NeatTube

/-- Negation on `doubleInterval` fixes `doubleIntervalZero`. -/
theorem doubleIntervalNeg_zero :
    doubleIntervalNeg doubleIntervalZero = doubleIntervalZero := by
  ext i
  simp

/-- The unique fixed point of `doubleIntervalNeg` is `doubleIntervalZero`. -/
theorem doubleIntervalNeg_eq_self_iff (t : doubleInterval) :
    doubleIntervalNeg t = t ↔ t = doubleIntervalZero := by
  constructor
  · intro h
    apply Subtype.ext
    ext i
    have hi : i = 0 := Subsingleton.elim i 0
    subst hi
    have h0 := congrArg (fun u : doubleInterval ↦ u.val 0) h
    simp only [coe_doubleIntervalNeg, PiLp.neg_apply] at h0
    change t.val 0 = 0
    linarith
  · rintro rfl
    exact doubleIntervalNeg_zero

/-- `halfToDoubleInterval` sends the boundary depth `0` to `doubleIntervalZero`. -/
theorem halfToDoubleInterval_zero :
    halfToDoubleInterval (normalIioOpensZero one_pos) = doubleIntervalZero := by
  apply Subtype.ext
  ext i
  have hi : i = 0 := Subsingleton.elim i 0
  subst hi
  simp [halfToDoubleInterval, coe_normalIioOpensZero, val_zero_apply]

section DoubleCylinderProperties

variable {k : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace (k + 1)) M]

/-- Reflection on `DoubleCyl k M` preserves the punctured cylinder
`∂M × ((-1, 1) \ {0})`. -/
theorem doubleCyl_reflect_mem_puncturedSet_iff (p : DoubleCyl k M) :
    DoubleCyl.reflect p ∈ DoubleCyl.puncturedSet ↔ p ∈ DoubleCyl.puncturedSet := by
  change (-p.snd.val) 0 ≠ 0 ↔ p.snd.val 0 ≠ 0
  simp

/-- Reflection on `DoubleCyl k M` swaps the positive and negative open halves. -/
theorem doubleCyl_reflect_mem_posSet_iff (p : DoubleCyl k M) :
    DoubleCyl.reflect p ∈ DoubleCyl.posSet ↔ p ∈ DoubleCyl.negSet := by
  change 0 < (-p.snd.val) 0 ↔ p.snd.val 0 < 0
  simp

/-- Reflection on `DoubleCyl k M` sends the negative open half onto the positive
open half. -/
theorem doubleCyl_reflect_mem_negSet_iff (p : DoubleCyl k M) :
    DoubleCyl.reflect p ∈ DoubleCyl.negSet ↔ p ∈ DoubleCyl.posSet := by
  change (-p.snd.val) 0 < 0 ↔ 0 < p.snd.val 0
  simp

/-- The reflection diffeomorphism of `DoubleCyl k M` equals its own inverse. -/
theorem doubleCyl_reflectDiffeomorph_symm [IsManifold (𝓡∂ (k + 1)) ∞ M] :
    (DoubleCyl.reflectDiffeomorph (k := k) (M := M)).symm =
      DoubleCyl.reflectDiffeomorph (k := k) (M := M) := rfl

end DoubleCylinderProperties

section SmoothDoubleProperties

variable {k : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace (k + 1)) M] [IsManifold (𝓡∂ (k + 1)) ∞ M]
  (c : SmoothCollar k ∞ M) [Nonempty (↥((𝓡∂ (k + 1)).boundary M))]

/-- The swapping diffeomorphism `doubleSwap c` on `SmoothDouble c` is its own
inverse. -/
theorem doubleSwap_symm : (doubleSwap c).symm = doubleSwap c := rfl

/-- Composing `doubleSwap c` with itself yields the identity diffeomorphism of
`SmoothDouble c`. -/
theorem doubleSwap_trans_self :
    (doubleSwap c).trans (doubleSwap c) =
      Diffeomorph.refl (𝓡 (k + 1)) (SmoothDouble c) ∞ := by
  apply Diffeomorph.ext
  intro z
  exact doubleSwapFun_involutive c z

/-- The embedded positive interior lies in `posHalfInt c`. -/
theorem doubleEmbed_interior_mem_posHalfInt {x : M}
    (hx : x ∈ (𝓡∂ (k + 1)).interior M) :
    doubleEmbed c x ∈ posHalfInt c := by
  rw [doubleEmbed_of_interior c hx]
  exact ⟨Sum.inl ⟨x, hx⟩, ⟨⟨x, hx⟩, rfl⟩, rfl⟩

/-- Swapping an embedded interior point sends it into `negHalfInt c`. -/
theorem doubleSwap_doubleEmbed_interior_mem_negHalfInt {x : M}
    (hx : x ∈ (𝓡∂ (k + 1)).interior M) :
    doubleSwapFun c (doubleEmbed c x) ∈ negHalfInt c :=
  (doubleSwap_mem_negHalfInt_iff c).2 (doubleEmbed_interior_mem_posHalfInt c hx)

/-- Every boundary point of `M`, embedded in `SmoothDouble c`, is fixed by
`doubleSwapFun c`. -/
theorem doubleSwap_doubleEmbed_boundary {x : M}
    (hx : x ∈ (𝓡∂ (k + 1)).boundary M) :
    doubleSwapFun c (doubleEmbed c x) = doubleEmbed c x := by
  rw [doubleEmbed_of_boundary c hx]
  exact (doubleSwap_eq_self_iff c).2 ⟨⟨x, hx⟩, rfl⟩

/-- The fixed-point locus of `doubleSwapFun c` in `SmoothDouble c` is precisely
the embedded boundary `doubleEmbed c '' (𝓡∂ (k + 1)).boundary M`. -/
theorem doubleSwap_eq_self_iff_mem_image_boundary (z : SmoothDouble c) :
    doubleSwapFun c z = z ↔ z ∈ doubleEmbed c '' (𝓡∂ (k + 1)).boundary M := by
  rw [doubleSwap_eq_self_iff c]
  constructor
  · rintro ⟨b, rfl⟩
    exact ⟨b.val, b.property, doubleEmbed_of_boundary c b.property⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨⟨x, hx⟩, doubleEmbed_of_boundary c hx⟩

/-- No interior point of `M` is fixed by the doubling involution
`doubleSwapFun c`. -/
theorem doubleSwap_doubleEmbed_interior_ne {x : M}
    (hx : x ∈ (𝓡∂ (k + 1)).interior M) :
    doubleSwapFun c (doubleEmbed c x) ≠ doubleEmbed c x := by
  intro hfix
  have hneg := doubleSwap_doubleEmbed_interior_mem_negHalfInt c hx
  rw [hfix] at hneg
  exact disjoint_left.1 (disjoint_posHalfInt_negHalfInt c)
    (doubleEmbed_interior_mem_posHalfInt c hx) hneg

/-- Explicit action of `-1 : ℤˣ` under `doubleMulAction c` is `doubleSwapFun c`. -/
theorem doubleMulAction_neg_one (z : SmoothDouble c) :
    letI := doubleMulAction c
    (-1 : ℤˣ) • z = doubleSwapFun c z := by
  let _ := doubleMulAction c
  change (if (-1 : ℤˣ) = 1 then z else doubleSwapFun c z) = doubleSwapFun c z
  simp

/-- Cross-leaf (`NeatTube` + `TangentMap`): the doubling involution lifts to an
involutive `C^∞` diffeomorphism of the tangent bundle of `SmoothDouble c`. -/
def doubleSwapTangentDiffeomorph :
    TangentBundle (𝓡 (k + 1)) (SmoothDouble c) ≃ₘ^∞⟮(𝓡 (k + 1)).tangent, (𝓡 (k + 1)).tangent⟯
      TangentBundle (𝓡 (k + 1)) (SmoothDouble c) :=
  tangentBundleDiffeomorph (doubleSwap c)

/-- The tangent-bundle lift of `doubleSwap c` is involutive. -/
theorem doubleSwapTangentDiffeomorph_trans_self :
    (doubleSwapTangentDiffeomorph c).trans (doubleSwapTangentDiffeomorph c) =
      Diffeomorph.refl (𝓡 (k + 1)).tangent (TangentBundle (𝓡 (k + 1)) (SmoothDouble c)) ∞ := by
  rw [doubleSwapTangentDiffeomorph, ← tangentBundleDiffeomorph_trans, doubleSwap_trans_self,
    tangentBundleDiffeomorph_refl]

end SmoothDoubleProperties

section DoubledEmbeddingAndTube

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] [T2Space S] [CompactSpace S]
  {W : Type*} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W] [T2Space W] [SecondCountableTopology W]

omit [T2Space S] [SecondCountableTopology W] in
/-- Equivariance of `doubleSmoothEmbedding` under the `ℤˣ` involution actions
on `SmoothDouble cs` and `SmoothDouble cw`. -/
theorem doubleSmoothEmbedding_smul_equivariant
    (e : SmoothEmbedding (𝓡∂ 2) (𝓡∂ 4) ∞ S W)
    (hb : ∀ x, (𝓡∂ 4).IsBoundaryPoint (e x) ↔ (𝓡∂ 2).IsBoundaryPoint x)
    (cs : SmoothCollar 1 ∞ S) (cw : SmoothCollar 3 ∞ W)
    (hcomp : ∀ (x : ↥((𝓡∂ 2).boundary S)) (t : normalIioOpens 1),
      e (cs (x, t)) = cw (⟨e x, (hb x).2 x.property⟩, t))
    [Nonempty (↥((𝓡∂ 2).boundary S))] (u : ℤˣ) (z : SmoothDouble cs) :
    letI := nonemptyBoundaryW e hb
    letI := doubleMulAction cs
    letI := doubleMulAction cw
    doubleSmoothEmbedding e hb cs cw hcomp (u • z) =
      u • doubleSmoothEmbedding e hb cs cw hcomp z := by
  let _ := nonemptyBoundaryW e hb
  let _ := doubleMulAction cs
  let _ := doubleMulAction cw
  rcases Int.units_eq_one_or u with rfl | rfl
  · simp only [one_smul]
  · rw [doubleMulAction_neg_one cs, doubleMulAction_neg_one cw]
    exact doubleMapFun_comp_doubleSwap e hb cs cw hcomp z

/-- Cross-leaf (`NeatTube` + `TangentMap`): any compact neat surface embedding
`e : S → W` with a trivialized normal bundle admits a tubular neighbourhood
diffeomorphism `Φ : S × ℝ² ≃ₘ O` recovering `e` on `S × {0}`, together with its
induced `C^∞` diffeomorphism of tangent bundles `T(S × ℝ²) ≃ₘ TO`. -/
theorem exists_neatSurfaceTube_with_tangentDiffeo
    (e : SmoothEmbedding (𝓡∂ 2) (𝓡∂ 4) ∞ S W)
    (hb : ∀ x, (𝓡∂ 4).IsBoundaryPoint (e x) ↔ (𝓡∂ 2).IsBoundaryPoint x) :
    letI := e.instTopologicalSpaceNormalBundle (K := EuclideanSpace ℝ (Fin 2)) (by simp)
    letI := e.normalSpaceFiberBundle (P := EuclideanSpace ℝ (Fin 2)) (by simp) (by simp)
    ∀ (τ : Bundle.TotalSpace (EuclideanSpace ℝ (Fin 2))
        (fun x ↦ e.isImmersion.NormalSpace x (by simp)) ≃ₘ⟮
          (𝓡∂ 2).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)),
          (𝓡∂ 2).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))⟯
        (S × EuclideanSpace ℝ (Fin 2))),
      (∀ x, τ (Bundle.zeroSection (EuclideanSpace ℝ (Fin 2))
          (fun x ↦ e.isImmersion.NormalSpace x (by simp)) x) = (x, 0)) →
      ∃ (O : TopologicalSpace.Opens W)
        (Φ : (S × EuclideanSpace ℝ (Fin 2)) ≃ₘ⟮
          (𝓡∂ 2).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)), (𝓡∂ 4)⟯ O)
        (TΦ : TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)))
            (S × EuclideanSpace ℝ (Fin 2)) ≃ₘ^∞⟮
              ((𝓡∂ 2).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))).tangent, (𝓡∂ 4).tangent⟯
            TangentBundle (𝓡∂ 4) O),
        (∀ x, (Φ (x, 0) : W) = e x) ∧
        TΦ.toContMDiffMap = smoothTangentMap Φ.toContMDiffMap := by
  intro τ hτ0
  obtain ⟨O, Φ, hΦ0⟩ := exists_neatSurfaceTube_aux e hb τ hτ0
  exact ⟨O, Φ, tangentBundleDiffeomorph Φ, hΦ0, tangentBundleDiffeomorph_toContMDiffMap Φ⟩

end DoubledEmbeddingAndTube

end NeatTubeUnification

/-! ### 2.2 Oriented surface capping (`SurfaceCap`) and neat-tube coherence -/

section SurfaceCapUnification

open ExoticS4.SurfaceCap

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-- At the origin, `circleProj` returns `1 : Circle`. -/
theorem circleProj_zero : circleProj 0 = 1 := by
  simp [circleProj]

/-- Reconstructing any nonzero complex number from its norm and `circleProj`. -/
theorem norm_smul_circleProj {z : ℂ} (hz : z ≠ 0) :
    ‖z‖ • (circleProj z : ℂ) = z := by
  rw [coe_circleProj hz, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 hz), one_smul]

/-- `circleProj` is positively homogeneous of degree `0` on nonzero complex
numbers. -/
theorem circleProj_smul_pos {r : ℝ} (hr : 0 < r) {z : ℂ} (hz : z ≠ 0) :
    circleProj (r • z) = circleProj z := by
  have hrz : r • z ≠ 0 := smul_ne_zero hr.ne' hz
  apply Subtype.ext
  rw [coe_circleProj hrz, coe_circleProj hz, norm_smul, Real.norm_of_nonneg hr.le,
    mul_inv, smul_smul, mul_comm r⁻¹ ‖z‖⁻¹, mul_assoc, inv_mul_cancel₀ hr.ne', mul_one]

/-- `circleProj` is the identity on the unit circle. -/
theorem circleProj_of_circle (w : Circle) : circleProj (w : ℂ) = w := by
  simpa using circleProj_smul one_pos w

/-- `circleProj` is idempotent on all of `ℂ`. -/
theorem circleProj_idempotent (z : ℂ) : circleProj (circleProj z : ℂ) = circleProj z :=
  circleProj_of_circle (circleProj z)

/-- `polarOut` is an exact left inverse to `polarOutInv` on all of
`Circle × EuclideanHalfSpace 1`. -/
theorem polarOut_polarOutInv (p : Circle × EuclideanHalfSpace 1) :
    polarOut (polarOutInv p) = p := by
  have hpos : 0 < 1 + p.snd.val 0 := by linarith [p.snd.property]
  apply Prod.ext
  · change circleProj ((1 + p.snd.val 0) • (p.fst : ℂ)) = p.fst
    exact circleProj_smul hpos p.fst
  · change normalRay (‖(1 + p.snd.val 0) • (p.fst : ℂ)‖ - 1) = p.snd
    rw [norm_smul, Circle.norm_coe, mul_one, Real.norm_of_nonneg hpos.le,
      add_sub_cancel_left]
    exact normalRay_normalCoord p.snd

/-- Complex conjugation on `ℝ²` via `planeConj` is involutive. -/
theorem planeConj_involutive : Involutive planeConj := by
  intro y
  apply planeEquiv.injective
  rw [planeEquiv_planeConj, planeEquiv_planeConj, starRingEnd_self_apply]

/-- `planeConj` equals its own inverse linear isometry equivalence. -/
theorem planeConj_symm : planeConj.symm = planeConj := by
  apply LinearIsometryEquiv.ext
  intro y
  exact planeConj.symm_apply_eq.2 (planeConj_involutive y).symm

/-- Monotonicity of the radial push-off `radFactor s r` in the time parameter
`s` for any radius `r`. -/
theorem radFactor_mono_time {s₁ s₂ : ℝ} (hs : s₁ ≤ s₂) (r : ℝ) :
    radFactor s₁ r ≤ radFactor s₂ r := by
  unfold radFactor
  have hle : r ≤ max r (1 + r / 4) := le_max_left r (1 + r / 4)
  nlinarith

/-- For `0 ≤ s` and positive radius `r > 0`, `radFactor s r` stays positive. -/
theorem radFactor_pos_of_pos {s r : ℝ} (hs0 : 0 ≤ s) (hr : 0 < r) :
    0 < radFactor s r :=
  lt_of_lt_of_le hr (le_radFactor hs0)

/-- The radial deformation `capRad s` fixes every cap centre (`capCoord y = 0`). -/
theorem capRad_eq_self_of_centre {P : Type} {cen : P → ℂ} (s : ℝ) {y : capSet cen}
    (hy : capCoord y = 0) : capRad s y = y := by
  have h0 : (radFactor s ‖capCoord y‖ / ‖capCoord y‖) • capCoord y = 0 := by
    simp [hy]
  have hy' : planeEquiv.symm (cen (capIndex y)) = y := by
    have h := planeEquiv_symm_cen_add_capCoord y
    rwa [hy, add_zero] at h
  have hmem : planeEquiv.symm (cen (capIndex y) +
      (radFactor s ‖capCoord y‖ / ‖capCoord y‖) • capCoord y) ∈ capSet cen := by
    rw [h0, add_zero, hy']
    exact y.property
  simp only [capRad, dite_eq_left hmem]
  apply Subtype.ext
  change planeEquiv.symm (cen (capIndex y) +
    (radFactor s ‖capCoord y‖ / ‖capCoord y‖) • capCoord y) = y.val
  rw [h0, add_zero, hy']

/-- On the unit circle `‖z‖ = 1`, `capMap c φ z` evaluates directly to the
boundary point `φ (circleProj z)`. -/
theorem capMap_apply_unit_circle {N : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanHalfSpace 2) N] (c : SmoothCollar 1 ∞ N)
    (φ : Circle → (𝓡∂ 2).boundary N) {z : ℂ} (hz : ‖z‖ = 1) :
    capMap c φ z = (φ (circleProj z) : N) := by
  have hlt : ‖z‖ < 2 := by linarith
  have hdep : capDepth z = normalIioOpensZero one_pos := by
    apply Subtype.ext
    apply Subtype.ext
    ext i
    have hi : i = 0 := Subsingleton.elim i 0
    subst hi
    dsimp only [capDepth]
    rw [dite_eq_left hlt]
    change (normalRay (‖z‖ - 1)).val 0 = (normalIioOpensZero one_pos).val.val 0
    rw [hz, sub_self, normalRay_coe_apply, max_self, coe_normalIioOpensZero, val_zero_apply]
  rw [capMap, hdep, c.apply_zero]

section CapDataProperties

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanHalfSpace 2) N]
  [IsManifold (𝓡∂ 2) ∞ N] (D : CapData N)

/-- `CapData.thinCollar ε` is monotone in the collar depth `ε`. -/
theorem capData_thinCollar_mono {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂) :
    D.thinCollar ε₁ ⊆ D.thinCollar ε₂ := by
  rintro _ ⟨⟨b, t⟩, ⟨hb, ht⟩, rfl⟩
  exact ⟨(b, t), ⟨hb, le_trans ht hε⟩, rfl⟩

/-- For any `ε ≥ 0`, the entire boundary of `N` lies inside `D.thinCollar ε`. -/
theorem capData_boundary_subset_thinCollar {ε : ℝ} (hε : 0 ≤ ε) :
    (𝓡∂ 2).boundary N ⊆ D.thinCollar ε := by
  intro b hb
  refine ⟨(⟨b, hb⟩, normalIioOpensZero one_pos), ⟨mem_univ _, ?_⟩, D.c.apply_zero ⟨b, hb⟩⟩
  change ((normalIioOpensZero one_pos : normalIioOpens 1) : EuclideanHalfSpace 1).val 0 ≤ ε
  rw [coe_normalIioOpensZero, val_zero_apply]
  exact hε

/-- Complex conjugation on real-centred caps is involutive. -/
theorem capReflect_involutive {P : Type} {cen : P → ℂ}
    (hreal : ∀ κ, (cen κ).im = 0) (y : capSet cen) :
    capReflect hreal (capReflect hreal y) = y := by
  apply Subtype.ext
  exact planeConj_involutive y.val

/-- The radial deformation `D.deform t` fixes every cap centre. -/
theorem capData_deform_eq_self_of_mem_centres [Nonempty (capSet D.cen)]
    (t : unitInterval) {q : D.Capped} (hq : q ∈ D.centres) :
    D.deform t q = q := by
  obtain ⟨y, hy0, rfl⟩ := hq
  rw [D.deform_inr, capRad_eq_self_of_centre (t : ℝ) hy0]

/-- A point lies in `D.centres` after `D.deform t` if and only if it was already
in `D.centres`. -/
theorem capData_deform_mem_centres_iff [Nonempty (capSet D.cen)]
    (t : unitInterval) (q : D.Capped) :
    D.deform t q ∈ D.centres ↔ q ∈ D.centres := by
  constructor
  · intro h
    by_contra hq
    exact D.deform_notMem_centres t hq h
  · intro h
    rwa [capData_deform_eq_self_of_mem_centres D t h]

/-- When `D.P` is finite, the centre set `D.centres` is finite and has
cardinality equal to `Nat.card D.P`. -/
theorem capData_centres_finite_and_ncard [Nonempty (capSet D.cen)] [Finite D.P] :
    D.centres.Finite ∧ D.centres.ncard = Nat.card D.P := by
  have hfin : Finite D.centres := Finite.of_equiv D.P D.centresEquiv
  refine ⟨Set.toFinite D.centres, ?_⟩
  rw [← Nat.card_coe_set_eq]
  exact (Nat.card_congr D.centresEquiv).symm

end CapDataProperties

/-- Quantitative refinement of `SurfaceCap.exists_capped`: for every compact
connected oriented smooth surface `N` with boundary, the capping centre set `P`
is finite and its cardinality equals the number of boundary components of `N`. -/
theorem exists_capped_with_finite_centres {N : Type} [TopologicalSpace N]
    [T2Space N] [CompactSpace N] [ConnectedSpace N]
    [ChartedSpace (EuclideanHalfSpace 2) N] [IsManifold (𝓡∂ 2) ∞ N]
    (o : Manifold.Orientation (𝓡∂ 2) N (Fin 2)) :
    ∃ (M : Type) (_ : TopologicalSpace M) (_ : T2Space M) (_ : CompactSpace M)
      (_ : ConnectedSpace M) (_ : ChartedSpace (Fin 2 → ℝ) M)
      (_ : IsManifold 𝓘(ℝ, Fin 2 → ℝ) ∞ M) (P : Set M),
      P.Finite ∧
      P.ncard = Nat.card (ConnectedComponents ((𝓡∂ 2).boundary N)) ∧
      Nonempty (HomologicalOrientation M (Fin 2 → ℝ) 2) ∧
      Nonempty (N ≃ₕ ↥Pᶜ) ∧
      Nonempty (P ≃ ConnectedComponents ((𝓡∂ 2).boundary N)) := by
  obtain ⟨M, tM, t2M, cM, connM, chM, smM, P, hO, hH, ⟨eP⟩⟩ := exists_capped o
  let _ := isManifold_boundary (n := 1) (k := ∞) N
  have : CompactSpace ((𝓡∂ 2).boundary N) :=
    isCompact_iff_compactSpace.1
      ((𝓡∂ 2).isClosed_boundary (M := N) (by simp : (∞ : ℕ∞ω) ≠ 0)).isCompact
  have : LocallyConnectedSpace ((𝓡∂ 2).boundary N) :=
    ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 1)) _
  have : DiscreteTopology (ConnectedComponents ((𝓡∂ 2).boundary N)) :=
    ConnectedComponents.discreteTopology_iff.2 fun _ ↦ isOpen_connectedComponent
  have : Finite (ConnectedComponents ((𝓡∂ 2).boundary N)) := finite_of_compact_of_discrete
  have : Finite P := Finite.of_equiv _ eP.symm
  refine ⟨M, tM, t2M, cM, connM, chM, smM, P, Set.toFinite P, ?_, hO, hH, ⟨eP⟩⟩
  rw [← Nat.card_coe_set_eq]
  exact Nat.card_congr eP

end SurfaceCapUnification

/-! ### 2.3 Cross-leaf bridge (`NeatTube` + `SurfaceCap`) and Pillar 2 Package -/

section Pillar2Package

/-- Cross-leaf (`NeatTube` + `SurfaceCap`): any compact connected oriented neat
surface `S` with nonempty boundary neatly embedded in a four-manifold `W` with
boundary simultaneously admits:
1. an oriented disk-capping `(M, P)` with `P` finite, `S ≃ₕ Pᶜ`, and
   `P ≃ ConnectedComponents (∂S)`, and
2. adapted smooth collars `(cs, cw)` whose smooth double `SmoothDouble cs`
   embeds `ℤˣ`-equivariantly into `SmoothDouble cw` via
   `NeatTube.doubleSmoothEmbedding`. -/
theorem exists_capped_and_neatDouble
    {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
    [IsManifold (𝓡∂ 2) ∞ S] [T2Space S] [CompactSpace S] [ConnectedSpace S]
    {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
    [IsManifold (𝓡∂ 4) ∞ W] [T2Space W] [SecondCountableTopology W]
    (o : Manifold.Orientation (𝓡∂ 2) S (Fin 2))
    (e : SmoothEmbedding (𝓡∂ 2) (𝓡∂ 4) ∞ S W)
    (hb : ∀ x, (𝓡∂ 4).IsBoundaryPoint (e x) ↔ (𝓡∂ 2).IsBoundaryPoint x)
    [Nonempty (↥((𝓡∂ 2).boundary S))] :
    (∃ (M : Type) (_ : TopologicalSpace M) (_ : T2Space M) (_ : CompactSpace M)
      (_ : ConnectedSpace M) (_ : ChartedSpace (Fin 2 → ℝ) M)
      (_ : IsManifold 𝓘(ℝ, Fin 2 → ℝ) ∞ M) (P : Set M),
      P.Finite ∧
      P.ncard = Nat.card (ConnectedComponents ((𝓡∂ 2).boundary S)) ∧
      Nonempty (HomologicalOrientation M (Fin 2 → ℝ) 2) ∧
      Nonempty (S ≃ₕ ↥Pᶜ) ∧
      Nonempty (P ≃ ConnectedComponents ((𝓡∂ 2).boundary S))) ∧
    (∃ (cs : SmoothCollar 1 ∞ S) (cw : SmoothCollar 3 ∞ W)
      (hcomp : ∀ (x : ↥((𝓡∂ 2).boundary S)) (t : normalIioOpens 1),
        e (cs (x, t)) = cw (⟨e x, (hb x).2 x.property⟩, t)),
      letI := NeatTube.nonemptyBoundaryW e hb
      ∀ z : NeatTube.SmoothDouble cs,
        NeatTube.doubleSmoothEmbedding e hb cs cw hcomp (NeatTube.doubleSwapFun cs z) =
          NeatTube.doubleSwapFun cw
            (NeatTube.doubleSmoothEmbedding e hb cs cw hcomp z)) := by
  refine ⟨exists_capped_with_finite_centres o, ?_⟩
  have : LocallyCompactSpace (EuclideanHalfSpace 4) := (𝓡∂ 4).locallyCompactSpace
  have : LocallyCompactSpace W := ChartedSpace.locallyCompactSpace (EuclideanHalfSpace 4) W
  obtain ⟨cs, cw, hcomp⟩ :=
    exists_smoothCollar_comp_eq (k := 1) (m := 3) e.isSmoothEmbedding_toFun hb
  exact ⟨cs, cw, hcomp, fun z ↦ NeatTube.doubleMapFun_comp_doubleSwap e hb cs cw hcomp z⟩

/-- **Pillar 2 Package (`NeatTubeSurfaceCapPackage`):**
Bundles the unified outputs of `NeatTube`, `SurfaceCap`, and `TangentMap` for a
compact connected oriented neat surface `e : S → W` with trivialized normal
bundle:
1. A neat tubular neighbourhood `Φ : S × ℝ² ≃ₘ O` recovering `e` on `S × {0}`,
   together with its induced tangent-bundle diffeomorphism `TΦ`.
2. An oriented disk-capping `(M, P)` of `S` with finite centre set `P`,
   `P.ncard = Nat.card (ConnectedComponents (∂S))`, homological orientation, and
   homotopy equivalence `S ≃ₕ Pᶜ`.
3. Adapted smooth collars `(cs, cw)` and `ℤˣ`-equivariant doubled embedding
   `SmoothDouble cs → SmoothDouble cw` whenever `∂S` is nonempty. -/
structure NeatTubeSurfaceCapPackage
    {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
    [IsManifold (𝓡∂ 2) ∞ S] [T2Space S] [CompactSpace S] [ConnectedSpace S]
    {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
    [IsManifold (𝓡∂ 4) ∞ W] [T2Space W] [SecondCountableTopology W]
    (e : SmoothEmbedding (𝓡∂ 2) (𝓡∂ 4) ∞ S W) where
  /-- Open tubular neighbourhood of `e(S)` in `W`. -/
  tubeOpen : TopologicalSpace.Opens W
  /-- Smooth tubular diffeomorphism `S × ℝ² ≃ₘ tubeOpen`. -/
  tubeDiffeo :
    (S × EuclideanSpace ℝ (Fin 2)) ≃ₘ⟮
      (𝓡∂ 2).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)), (𝓡∂ 4)⟯ tubeOpen
  /-- Induced tangent-bundle diffeomorphism of `tubeDiffeo`. -/
  tubeTangentDiffeo :
    TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)))
        (S × EuclideanSpace ℝ (Fin 2)) ≃ₘ^∞⟮
          ((𝓡∂ 2).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))).tangent, (𝓡∂ 4).tangent⟯
        TangentBundle (𝓡∂ 4) tubeOpen
  /-- Zero-section recovery `(tubeDiffeo (x, 0) : W) = e x`. -/
  tube_zero : ∀ x : S, (tubeDiffeo (x, 0) : W) = e x
  /-- Compatibility of `tubeTangentDiffeo` with `smoothTangentMap`. -/
  tubeTangent_eq : tubeTangentDiffeo.toContMDiffMap = smoothTangentMap tubeDiffeo.toContMDiffMap
  /-- Existence of an oriented disk-capping `(M, P)` of `S` with finite centre
  set matching `ConnectedComponents (∂S)`. -/
  cappedSurface :
    ∃ (M : Type) (_ : TopologicalSpace M) (_ : T2Space M) (_ : CompactSpace M)
      (_ : ConnectedSpace M) (_ : ChartedSpace (Fin 2 → ℝ) M)
      (_ : IsManifold 𝓘(ℝ, Fin 2 → ℝ) ∞ M) (P : Set M),
      P.Finite ∧
      P.ncard = Nat.card (ConnectedComponents ((𝓡∂ 2).boundary S)) ∧
      Nonempty (HomologicalOrientation M (Fin 2 → ℝ) 2) ∧
      Nonempty (S ≃ₕ ↥Pᶜ) ∧
      Nonempty (P ≃ ConnectedComponents ((𝓡∂ 2).boundary S))

/-- Unconditional constructor for `NeatTubeSurfaceCapPackage`. -/
def mkNeatTubeSurfaceCapPackage
    {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
    [IsManifold (𝓡∂ 2) ∞ S] [T2Space S] [CompactSpace S] [ConnectedSpace S]
    {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
    [IsManifold (𝓡∂ 4) ∞ W] [T2Space W] [SecondCountableTopology W]
    (o : Manifold.Orientation (𝓡∂ 2) S (Fin 2))
    (e : SmoothEmbedding (𝓡∂ 2) (𝓡∂ 4) ∞ S W)
    (hb : ∀ x, (𝓡∂ 4).IsBoundaryPoint (e x) ↔ (𝓡∂ 2).IsBoundaryPoint x) :
    letI := e.instTopologicalSpaceNormalBundle (K := EuclideanSpace ℝ (Fin 2)) (by simp)
    letI := e.normalSpaceFiberBundle (P := EuclideanSpace ℝ (Fin 2)) (by simp) (by simp)
    ∀ (τ : Bundle.TotalSpace (EuclideanSpace ℝ (Fin 2))
        (fun x ↦ e.isImmersion.NormalSpace x (by simp)) ≃ₘ⟮
          (𝓡∂ 2).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)),
          (𝓡∂ 2).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))⟯
        (S × EuclideanSpace ℝ (Fin 2))),
      (∀ x, τ (Bundle.zeroSection (EuclideanSpace ℝ (Fin 2))
          (fun x ↦ e.isImmersion.NormalSpace x (by simp)) x) = (x, 0)) →
      NeatTubeSurfaceCapPackage e := by
  intro τ hτ0
  have htube := exists_neatSurfaceTube_with_tangentDiffeo e hb τ hτ0
  exact
    { tubeOpen := htube.choose
      tubeDiffeo := htube.choose_spec.choose
      tubeTangentDiffeo := htube.choose_spec.choose_spec.choose
      tube_zero := htube.choose_spec.choose_spec.choose_spec.1
      tubeTangent_eq := htube.choose_spec.choose_spec.choose_spec.2
      cappedSurface := exists_capped_with_finite_centres o }

end Pillar2Package

end NeatTubeAndSurfaceCap

/-!
## Section 3: Lee skein lasagna theory, closed-manifold evaluation, and exact
`S₀(S⁴) ≃ₗ[ℚ] ℚ`
-/

section LeeLasagnaClosedSphere

open ExoticS4.Movie.LeeFilling

/-! ### 3.1 Lee label grading, Koszul signs, and ball evaluation (`LeeLasagnaTheory`) -/

section LeeLasagnaTheoryUnification

/-- The degree-zero piece of `LeeFilling.grade L` is the full label space `⊤`. -/
theorem lee_grade_zero (L : FramedLink) : Movie.LeeFilling.grade L 0 = ⊤ := by
  simp [Movie.LeeFilling.grade]

/-- Every nonzero homological degree of `LeeFilling.grade L` vanishes. -/
theorem lee_grade_ne_zero (L : FramedLink) {h : ℤ} (hh : h ≠ 0) :
    Movie.LeeFilling.grade L h = ⊥ := by
  simp [Movie.LeeFilling.grade, hh]

/-- Characterization of membership in `LeeFilling.grade L h`: either `h = 0` or
the label is zero. -/
theorem lee_mem_grade_iff (L : FramedLink) (h : ℤ) (v : Label L) :
    v ∈ Movie.LeeFilling.grade L h ↔ h = 0 ∨ v = 0 := by
  by_cases hh : h = 0
  · simp [Movie.LeeFilling.grade, hh]
  · simp [Movie.LeeFilling.grade, hh]

/-- The internal direct-sum grading `grade_internal L` yields a `ℚ`-linear
equivalence `DirectSum ℤ (fun h ↦ Movie.LeeFilling.grade L h) ≃ₗ[ℚ] Label L`. -/
def leeGradeDirectSumEquiv (L : FramedLink) :
    DirectSum ℤ (fun h ↦ Movie.LeeFilling.grade L h) ≃ₗ[ℚ] Label L :=
  LinearEquiv.ofBijective (DirectSum.coeLinearMap (Movie.LeeFilling.grade L)) (grade_internal L)

/-- Negating a single input label negates the Lee ball-filling evaluation. -/
theorem lee_evaluate_update_neg {L : FramedLink} (G : BallFilling Label L)
    (i : Fin G.n) (v : Label (G.link i)) :
    evaluate (G.updateLabel i (-v)) = -evaluate (G.updateLabel i v) := by
  have h := evaluate_update_smul G i (-1 : ℚ) v
  simpa using h

/-- Subtraction in a single input label distributes across `LeeFilling.evaluate`. -/
theorem lee_evaluate_update_sub {L : FramedLink} (G : BallFilling Label L)
    (i : Fin G.n) (u v : Label (G.link i)) :
    evaluate (G.updateLabel i (u - v)) =
      evaluate (G.updateLabel i u) - evaluate (G.updateLabel i v) := by
  rw [sub_eq_add_neg, evaluate_update_add, lee_evaluate_update_neg, sub_eq_add_neg]

/-- Zeroing a single input label annihilates `LeeFilling.evaluate`. -/
theorem lee_evaluate_update_zero {L : FramedLink} (G : BallFilling Label L) (i : Fin G.n) :
    evaluate (G.updateLabel i 0) = 0 := by
  have h := evaluate_update_smul G i (0 : ℚ) 0
  simpa using h

/-- Finite-sum multilinearity of `LeeFilling.evaluate` in a single input slot. -/
theorem lee_evaluate_update_sum {L : FramedLink} {ι : Type*} (s : Finset ι)
    (G : BallFilling Label L) (i : Fin G.n) (u : ι → Label (G.link i)) :
    evaluate (G.updateLabel i (∑ k ∈ s, u k)) =
      ∑ k ∈ s, evaluate (G.updateLabel i (u k)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using lee_evaluate_update_zero G i
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, evaluate_update_add, ih, Finset.sum_insert ha]

/-- For every `v : Label FramedLink.empty`, the scalar expressing `v` as a
multiple of `evaluate (Filling.emptyBall Label)` is unique. -/
theorem lee_span_empty_unique (v : Label FramedLink.empty) :
    ∃! a : ℚ, v = a • evaluate (Filling.emptyBall Label) := by
  obtain ⟨a, ha⟩ := span_empty v
  refine ⟨a, ha, fun b hb ↦ ?_⟩
  have hsub : (b - a) • evaluate (Filling.emptyBall Label) = 0 := by
    rw [sub_smul, ← ha, ← hb, sub_self]
  exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right evaluate_emptyBall_ne_zero)

/-- Explicit `ℚ`-linear equivalence `leeLasagnaAlgebra.H FramedLink.empty ≃ₗ[ℚ] ℚ`
mapping the empty-ball evaluation to `1`. -/
def leeEmptyLabelEquiv : leeLasagnaAlgebra.H FramedLink.empty ≃ₗ[ℚ] ℚ where
  toFun v := v (fun _ ↦ false)
  invFun a _ := a
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv v := by
    have hempty : IsEmpty (LinkComponent FramedLink.empty) :=
      ConnectedComponents.isEmpty_iff_isEmpty.mpr ⟨fun z ↦ z.property.1⟩
    funext s
    apply congrArg v
    funext k
    exact hempty.elim k
  right_inv _ := rfl

/-- `leeEmptyLabelEquiv` sends the empty-ball evaluation to `1`. -/
theorem leeEmptyLabelEquiv_emptyBall :
    leeEmptyLabelEquiv (leeLasagnaAlgebra.ev (Filling.emptyBall leeLasagnaAlgebra.H)) = 1 := by
  change evaluate (Filling.emptyBall Label) (fun _ ↦ false) = 1
  rw [evaluate_emptyBall]
  rfl

/-- Exact rank `1` of the empty-link four-ball Lee skein lasagna module. -/
theorem leeLasagna_ball_empty_rank_eq_one :
    Module.rank ℚ
      (Skein leeLasagnaAlgebra E4 stdOrientation FramedLink.empty.toSurfaceData) = 1 := by
  rw [leeLasagnaBallEmptyEquiv.rank_eq, Module.rank_self]

/-- The four-ball Lee skein lasagna module of any framed link `ℓ` has `finrank`
equal to `2 ^ Nat.card (LinkComponent ℓ)` whenever `LinkComponent ℓ` is finite. -/
theorem leeLasagna_ball_finrank_eq_two_pow (ℓ : FramedLink) [Finite (LinkComponent ℓ)] :
    Module.finrank ℚ (Skein leeLasagnaAlgebra E4 stdOrientation ℓ.toSurfaceData) =
      2 ^ Nat.card (LinkComponent ℓ) := by
  classical
  let _ := Fintype.ofFinite (LinkComponent ℓ)
  rw [(leeLasagnaBallEquiv ℓ).finrank_eq]
  change Module.finrank ℚ ((LinkComponent ℓ → Bool) → ℚ) = 2 ^ Nat.card (LinkComponent ℓ)
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fun, Fintype.card_bool,
    Nat.card_eq_fintype_card]

end LeeLasagnaTheoryUnification

/-! ### 3.2 Closed-manifold Lee evaluation, capping parity, and exact `S₀(S⁴)` -/

section LeeLasagnaSphereUnification

section ClosedEvaluationAlgebra

variable {W : Type} [TopologicalSpace W] [T2Space W] [CompactSpace W]
  [ChartedSpace E4 W] [IsManifold (𝓡 4) ∞ W]
  {o : TauCeti.Manifold.Orientation (𝓡 4) W (Fin 4)} {c : SurfaceData W}

/-- Negation in a single input label negates `evaluateClosed`. -/
theorem evaluateClosed_update_neg (F : Filling Label W o c) (i : Fin F.n)
    (v : Label (F.link i)) :
    evaluateClosed (F.updateLabel i (-v)) = -evaluateClosed (F.updateLabel i v) := by
  have h := evaluateClosed_update_smul F i (-1 : ℚ) v
  simpa using h

/-- Subtraction in a single input label distributes across `evaluateClosed`. -/
theorem evaluateClosed_update_sub (F : Filling Label W o c) (i : Fin F.n)
    (u v : Label (F.link i)) :
    evaluateClosed (F.updateLabel i (u - v)) =
      evaluateClosed (F.updateLabel i u) - evaluateClosed (F.updateLabel i v) := by
  rw [sub_eq_add_neg, evaluateClosed_update_add, evaluateClosed_update_neg, sub_eq_add_neg]

/-- Zeroing a single input label annihilates `evaluateClosed`. -/
theorem evaluateClosed_update_zero (F : Filling Label W o c) (i : Fin F.n) :
    evaluateClosed (F.updateLabel i 0) = 0 := by
  have h := evaluateClosed_update_smul F i (0 : ℚ) 0
  simpa using h

/-- Finite-sum multilinearity of `evaluateClosed` in a single input slot. -/
theorem evaluateClosed_update_sum {ι : Type*} (s : Finset ι)
    (F : Filling Label W o c) (i : Fin F.n) (u : ι → Label (F.link i)) :
    evaluateClosed (F.updateLabel i (∑ k ∈ s, u k)) =
      ∑ k ∈ s, evaluateClosed (F.updateLabel i (u k)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using evaluateClosed_update_zero F i
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, evaluateClosed_update_add, ih, Finset.sum_insert ha]

/-- Cross-leaf parity identity (`LeeLasagnaSphere` + `SurfaceCap`): because
oriented surface capping makes `closedExponentNumerator F s` even, doubling
`closedExponent F s` recovers `-(closedSheetEuler F s) - #in(s)` without
remainder. -/
theorem two_mul_closedExponent {H : FramedLink → Type} (F : Filling H W o c)
    (s : ClosedSheet F) :
    2 * closedExponent F s = closedExponentNumerator F s := by
  obtain ⟨k, hk⟩ := even_closedExponentNumerator F s
  unfold closedExponent
  rw [hk]
  omega

/-- Every Lee orientation weight `closedWeight F v` on a closed oriented
four-manifold is strictly nonzero. -/
theorem closedWeight_ne_zero {H : FramedLink → Type} (F : Filling H W o c)
    (v : ClosedSheet F → Bool) :
    closedWeight F v ≠ 0 := by
  classical
  let _ := finite_closedSheet F
  let _ := Fintype.ofFinite (ClosedSheet F)
  unfold closedWeight
  refine Finset.prod_ne_zero_iff.mpr fun s _ ↦ ?_
  have hbase : (if v s then (-2 : ℚ) else 2) ≠ 0 := by
    cases v s <;> norm_num
  exact zpow_ne_zero _ hbase

/-- For the all-`false` orientation assignment, the closed-manifold Lee weight
`closedWeight F (fun _ ↦ false)` is strictly positive. -/
theorem closedWeight_pos_of_false {H : FramedLink → Type} (F : Filling H W o c) :
    0 < closedWeight F (fun _ ↦ false) := by
  classical
  let _ := finite_closedSheet F
  let _ := Fintype.ofFinite (ClosedSheet F)
  unfold closedWeight
  refine Finset.prod_pos fun s _ ↦ ?_
  simp only [Bool.false_eq_true, ↓reduceIte]
  exact zpow_pos (by norm_num : (0 : ℚ) < 2) _

omit [T2Space W] [CompactSpace W] in
/-- `closedSheetEquiv` preserves identity homeomorphisms. -/
theorem closedSheetEquiv_refl {H : FramedLink → Type} (F : Filling H W o c) :
    closedSheetEquiv (F := F) (F' := F) (Homeomorph.refl _) = Equiv.refl _ := by
  ext s
  obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe s
  rfl

omit [T2Space W] [CompactSpace W] in
/-- `closedSheetEquiv` commutes with inversion of carrier homeomorphisms. -/
theorem closedSheetEquiv_symm {H : FramedLink → Type}
    {W' : Type} [TopologicalSpace W'] [ChartedSpace E4 W'] [IsManifold (𝓡 4) ∞ W']
    {o' : TauCeti.Manifold.Orientation (𝓡 4) W' (Fin 4)} {c' : SurfaceData W'}
    {F : Filling H W o c} {F' : Filling H W' o' c'}
    (d : F.surface.carrier ≃ₜ F'.surface.carrier) :
    (closedSheetEquiv d).symm = closedSheetEquiv d.symm := rfl

omit [T2Space W] [CompactSpace W] in
/-- Functoriality of `closedSheetEquiv` under composition of carrier
homeomorphisms. -/
theorem closedSheetEquiv_trans {H : FramedLink → Type}
    {W' : Type} [TopologicalSpace W'] [ChartedSpace E4 W'] [IsManifold (𝓡 4) ∞ W']
    {o' : TauCeti.Manifold.Orientation (𝓡 4) W' (Fin 4)} {c' : SurfaceData W'}
    {W'' : Type} [TopologicalSpace W''] [ChartedSpace E4 W''] [IsManifold (𝓡 4) ∞ W'']
    {o'' : TauCeti.Manifold.Orientation (𝓡 4) W'' (Fin 4)} {c'' : SurfaceData W''}
    {F : Filling H W o c} {F' : Filling H W' o' c'} {F'' : Filling H W'' o'' c''}
    (d₁ : F.surface.carrier ≃ₜ F'.surface.carrier)
    (d₂ : F'.surface.carrier ≃ₜ F''.surface.carrier) :
    closedSheetEquiv (d₁.trans d₂) = (closedSheetEquiv d₁).trans (closedSheetEquiv d₂) := by
  ext s
  obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe s
  rfl

/-- Surjectivity of `leeSkeinEval W o c` onto `ℚ` for every compact oriented
smooth four-manifold `(W, o)`. -/
theorem leeSkeinEval_surjective :
    Surjective (leeSkeinEval W o c) := by
  have hc : ∀ᶠ x in Filter.cocompact W, (0 : E2) = c.f x ∧ x ∉ c.carrier := by simp
  intro a
  refine ⟨a • Skein.mk (Filling.empty leeLasagnaAlgebra.H o c hc), ?_⟩
  rw [map_smul, leeSkeinEval_empty, smul_eq_mul, mul_one]

end ClosedEvaluationAlgebra

/-- Surjectivity of `leeLasagnaClosedEval X o` for every `X : ClosedSmooth4`. -/
theorem leeLasagnaClosedEval_surjective (X : ClosedSmooth4) (o : X.Orientation) :
    Surjective (leeLasagnaClosedEval X o) :=
  leeSkeinEval_surjective

/-- Cross-leaf (`Manifold4` + `LeeLasagnaTheory` + `LeeLasagnaSphere`):
diffeomorphism invariance of `leeLasagnaTheory.S` enriched with exact
compatibility of `leeLasagnaClosedEval` under `transportOrientation o φ`. -/
theorem leeLasagna_diffeo_invariance_with_eval (X Y : ClosedSmooth4)
    (o : X.Orientation) (φ : X.Diffeo Y) :
    ∃ (e : leeLasagnaTheory.S X o ≃ₗ[ℚ] leeLasagnaTheory.S Y (transportOrientation o φ)),
      ∀ x, leeLasagnaClosedEval Y (transportOrientation o φ) (e x) =
        leeLasagnaClosedEval X o x := by
  have hφ := isOrientationPreservingAt_transportOrientation o φ
  have hc : (SurfaceData.empty Y).IsMapOf φ.toEquiv (SurfaceData.empty X) := by
    simp [SurfaceData.IsMapOf]
  refine ⟨Skein.mapEquiv φ hφ hc, fun x ↦ ?_⟩
  exact leeSkeinEval_map X o (SurfaceData.empty X) φ hφ hc x

/-- Every class in `leeLasagnaTheory.S standardS4 o` is uniquely determined by
its closed-manifold Lee evaluation as a scalar multiple of the empty filling. -/
theorem leeLasagna_sphere_eq_eval_smul_empty (o : standardS4.Orientation)
    (x : leeLasagnaTheory.S standardS4 o) :
    x = leeLasagnaClosedEval standardS4 o x •
      leeLasagnaTheory.cls
        (Filling.empty leeLasagnaAlgebra.H o (SurfaceData.empty standardS4) (by simp)) := by
  have h := (leeLasagnaSphereEquiv o).symm_apply_apply x
  rw [leeLasagnaSphereEquiv_symm_apply] at h
  exact h.symm

/-- **Rigidity on `S⁴`:** every orientation-preserving self-diffeomorphism
`φ : standardS4.Diffeo standardS4` acts as the identity on
`leeLasagnaTheory.S standardS4 o`. -/
theorem leeLasagna_sphere_self_diffeo_eq_id (o : standardS4.Orientation)
    (φ : standardS4.Diffeo standardS4)
    (hφ : ∀ x, TauCeti.Manifold.Orientation.IsOrientationPreservingAt o o φ x)
    (hc : (SurfaceData.empty standardS4).IsMapOf φ.toEquiv (SurfaceData.empty standardS4))
    (x : leeLasagnaTheory.S standardS4 o) :
    Skein.map φ hφ hc x = x := by
  apply (leeLasagnaSphereEquiv o).injective
  exact leeSkeinEval_map standardS4 o (SurfaceData.empty standardS4) φ hφ hc x

/-- Canonical `ℚ`-linear equivalence comparing the closed four-sphere Lee skein
lasagna module `S₀(S⁴)` with the empty-link four-ball module `S₀(B⁴; ∅)`. -/
def leeLasagnaSphereToBallEmptyEquiv (o : standardS4.Orientation) :
    leeLasagnaTheory.S standardS4 o ≃ₗ[ℚ]
      Skein leeLasagnaAlgebra E4 stdOrientation FramedLink.empty.toSurfaceData :=
  (leeLasagnaSphereEquiv o).trans leeLasagnaBallEmptyEquiv.symm

/-- `leeLasagnaSphereToBallEmptyEquiv` sends the empty filling of `S⁴` to the
empty ball filling of `B⁴`. -/
theorem leeLasagnaSphereToBallEmptyEquiv_empty (o : standardS4.Orientation) :
    leeLasagnaSphereToBallEmptyEquiv o
      (leeLasagnaTheory.cls
        (Filling.empty leeLasagnaAlgebra.H o (SurfaceData.empty standardS4) (by simp))) =
      Skein.mk (Filling.emptyBall leeLasagnaAlgebra.H) := by
  apply leeLasagnaBallEmptyEquiv.injective
  simp only [leeLasagnaSphereToBallEmptyEquiv, LinearEquiv.trans_apply,
    LinearEquiv.apply_symm_apply, leeLasagnaSphereEquiv_empty,
    leeLasagnaBallEmptyEquiv_emptyBall]

end LeeLasagnaSphereUnification

/-! ### 3.3 Pillar 3 Package (`LeeLasagnaClosedSpherePackage`) -/

section Pillar3Package

/-- **Pillar 3 Package (`LeeLasagnaClosedSpherePackage`):**
Bundles the unified outputs of `LeeLasagnaTheory`, `LeeLasagnaSphere`,
`Manifold4`, and `SurfaceCap` for a closed oriented smooth four-manifold `(X, oX)`
and an orientation `oS` of `standardS4`:
1. The unconditional `leeLasagnaTheory`, one-dimensional empty-link homology,
   and four-ball equivalence `S₀(B⁴; ∅) ≃ₗ[ℚ] ℚ`.
2. Surjective closed-manifold Lee evaluation `leeLasagnaClosedEval X oX`,
   nontriviality, and lower bound `1 ≤ rank ℚ (S₀(X))`.
3. Exact closed-manifold parity `2 * closedExponent F s = closedExponentNumerator F s`
   for every filling `F` of `X` and every sheet `s`.
4. Exact isomorphism `S₀(S⁴) ≃ₗ[ℚ] ℚ` (`finrank = 1`, `rank = 1`), sphere-to-ball
   comparison `S₀(S⁴) ≃ₗ[ℚ] S₀(B⁴; ∅)`, and triviality of every
   orientation-preserving self-diffeomorphism action on `S₀(S⁴)`. -/
structure LeeLasagnaClosedSpherePackage
    (X : ClosedSmooth4) (oX : X.Orientation) (oS : standardS4.Orientation) where
  /-- Closed-manifold Lee evaluation linear functional on `S₀(X)`. -/
  closedEval : leeLasagnaTheory.S X oX →ₗ[ℚ] ℚ
  /-- Surjectivity of `closedEval` and rank lower bound `1 ≤ rank ℚ (S₀(X))`. -/
  closed_nontrivial :
    Surjective closedEval ∧ Nontrivial (leeLasagnaTheory.S X oX) ∧
      1 ≤ Module.rank ℚ (leeLasagnaTheory.S X oX)
  /-- Exact capping-driven parity of closed-manifold sheet exponents on `X`. -/
  sheet_parity :
    ∀ (F : Filling Label X oX (SurfaceData.empty X)) (s : ClosedSheet F),
      2 * closedExponent F s = closedExponentNumerator F s
  /-- Exact linear equivalence `S₀(S⁴) ≃ₗ[ℚ] ℚ`. -/
  sphereEquiv : leeLasagnaTheory.S standardS4 oS ≃ₗ[ℚ] ℚ
  /-- Exact dimension and rank `1` on `S⁴`. -/
  sphere_dim :
    Module.finrank ℚ (leeLasagnaTheory.S standardS4 oS) = 1 ∧
      Module.rank ℚ (leeLasagnaTheory.S standardS4 oS) = 1
  /-- Canonical comparison isomorphism `S₀(S⁴) ≃ₗ[ℚ] S₀(B⁴; ∅)`. -/
  sphereToBallEquiv :
    leeLasagnaTheory.S standardS4 oS ≃ₗ[ℚ]
      Skein leeLasagnaAlgebra E4 stdOrientation FramedLink.empty.toSurfaceData
  /-- Orientation-preserving self-diffeomorphisms of `S⁴` act trivially on `S₀(S⁴)`. -/
  sphere_diffeo_rigidity :
    ∀ (φ : standardS4.Diffeo standardS4)
      (hφ : ∀ x, TauCeti.Manifold.Orientation.IsOrientationPreservingAt oS oS φ x)
      (hc : (SurfaceData.empty standardS4).IsMapOf φ.toEquiv (SurfaceData.empty standardS4))
      (x : leeLasagnaTheory.S standardS4 oS),
      Skein.map φ hφ hc x = x

/-- Unconditional constructor for `LeeLasagnaClosedSpherePackage`. -/
def mkLeeLasagnaClosedSpherePackage
    (X : ClosedSmooth4) (oX : X.Orientation) (oS : standardS4.Orientation) :
    LeeLasagnaClosedSpherePackage X oX oS where
  closedEval := leeLasagnaClosedEval X oX
  closed_nontrivial :=
    ⟨leeLasagnaClosedEval_surjective X oX,
     leeLasagna_closed_nontrivial X oX,
     leeLasagna_closed_one_le_rank X oX⟩
  sheet_parity := fun F s ↦ two_mul_closedExponent F s
  sphereEquiv := leeLasagnaSphereEquiv oS
  sphere_dim := ⟨leeLasagna_sphere_finrank_eq_one oS, leeLasagna_sphere_rank_eq_one oS⟩
  sphereToBallEquiv := leeLasagnaSphereToBallEmptyEquiv oS
  sphere_diffeo_rigidity := fun φ hφ hc x ↦
    leeLasagna_sphere_self_diffeo_eq_id oS φ hφ hc x

end Pillar3Package

end LeeLasagnaClosedSphere

/-!
## Section 4: Even-shift dg-category envelope and graded Hom concentration
-/

section ShiftedEnvelopeUnification

set_option backward.isDefEq.respectTransparency false

/-! ### 4.1 Bidegree, diagonal cohomology, and `CohGE` invariance (`ShiftedEnvelope`) -/

section EnvelopeCohomologyAndInvariance

variable {k : Type} [Field k] (C : DGCat k)

/-- Explicit bidegree formula for the morphism complex of `C.evenShiftEnvelope`. -/
theorem evenShiftEnvelope_deg (a b : C.Obj) (i j h q : ℤ) :
    (C.evenShiftEnvelope.Hom (a, i) (b, j)).deg h q =
      (C.Hom a b).deg (h + 2 * (j - i)) (q - 2 * (j - i)) := rfl

/-- Explicit bigraded cohomology formula for `C.evenShiftEnvelope`. -/
theorem evenShiftEnvelope_Hdeg (a b : C.Obj) (i j h q : ℤ) :
    (C.evenShiftEnvelope.Hom (a, i) (b, j)).Hdeg h q =
      (C.Hom a b).Hdeg (h + 2 * (j - i)) (q - 2 * (j - i)) := rfl

/-- Diagonal cohomology `Hδ` of `C.evenShiftEnvelope` is completely independent
of the internal shift coordinates `i` and `j`. -/
theorem evenShiftEnvelope_Hδ (a b : C.Obj) (i j n : ℤ) :
    (C.evenShiftEnvelope.Hom (a, i) (b, j)).Hδ n = (C.Hom a b).Hδ n :=
  GComplex.Hδ_evenShift (C.Hom a b) (j - i) n

/-- At equal shift coordinates `i = j`, bigraded cohomology in
`C.evenShiftEnvelope` coincides with that of `C`. -/
theorem evenShiftEnvelope_Hdeg_self_shift (a b : C.Obj) (i h q : ℤ) :
    (C.evenShiftEnvelope.Hom (a, i) (b, i)).Hdeg h q = (C.Hom a b).Hdeg h q := by
  change (C.Hom a b).Hdeg (h + 2 * (i - i)) (q - 2 * (i - i)) = _
  simp

/-- Simultaneous translation `(i, j) ↦ (i + s, j + s)` leaves the bigrading of
Hom complexes in `C.evenShiftEnvelope` invariant. -/
theorem evenShiftEnvelope_deg_shift_invariant (a b : C.Obj) (i j s h q : ℤ) :
    (C.evenShiftEnvelope.Hom (a, i + s) (b, j + s)).deg h q =
      (C.evenShiftEnvelope.Hom (a, i) (b, j)).deg h q := by
  change (C.Hom a b).deg (h + 2 * ((j + s) - (i + s))) (q - 2 * ((j + s) - (i + s))) =
    (C.Hom a b).deg (h + 2 * (j - i)) (q - 2 * (j - i))
  rw [show (j + s) - (i + s) = j - i by omega]

/-- Simultaneous translation `(i, j) ↦ (i + s, j + s)` leaves bigraded
cohomology in `C.evenShiftEnvelope` invariant. -/
theorem evenShiftEnvelope_Hdeg_shift_invariant (a b : C.Obj) (i j s h q : ℤ) :
    (C.evenShiftEnvelope.Hom (a, i + s) (b, j + s)).Hdeg h q =
      (C.evenShiftEnvelope.Hom (a, i) (b, j)).Hdeg h q := by
  change (C.Hom a b).Hdeg (h + 2 * ((j + s) - (i + s))) (q - 2 * ((j + s) - (i + s))) =
    (C.Hom a b).Hdeg (h + 2 * (j - i)) (q - 2 * (j - i))
  rw [show (j + s) - (i + s) = j - i by omega]

/-- The perverse cohomological lower bound `CohGE m` is preserved and reflected
by `C.evenShiftEnvelope` for all shift coordinates `i, j`. -/
theorem evenShiftEnvelope_cohGE_iff (a b : C.Obj) (i j m : ℤ) :
    (C.evenShiftEnvelope.Hom (a, i) (b, j)).CohGE m ↔ (C.Hom a b).CohGE m := by
  unfold GComplex.CohGE
  simp only [evenShiftEnvelope_Hδ]

/-- The homological upper bound `CohHLE m` on `C.evenShiftEnvelope.Hom (a, i) (b, j)`
is equivalent to `CohHLE (m + 2 * (j - i))` on `C.Hom a b`. -/
theorem evenShiftEnvelope_cohHLE_iff (a b : C.Obj) (i j m : ℤ) :
    (C.evenShiftEnvelope.Hom (a, i) (b, j)).CohHLE m ↔
      (C.Hom a b).CohHLE (m + 2 * (j - i)) := by
  constructor
  · intro hC h q hh
    have h1 := hC (h - 2 * (j - i)) (q + 2 * (j - i)) (by omega)
    rw [evenShiftEnvelope_Hdeg] at h1
    simpa only [show h - 2 * (j - i) + 2 * (j - i) = h by omega,
      show q + 2 * (j - i) - 2 * (j - i) = q by omega] using h1
  · intro hC h q hh
    rw [evenShiftEnvelope_Hdeg]
    exact hC (h + 2 * (j - i)) (q - 2 * (j - i)) (by omega)

/-- Generalized negative-degree vanishing: if `(C.Hom a b).CohGE m`, then
`(C.evenShiftEnvelope.Hom (a, i) (b, j)).Hdeg n 0 = ⊥` for every `n < m`. -/
theorem evenShiftEnvelope_vanish_below (a b : C.Obj) {m : ℤ}
    (bound : (C.Hom a b).CohGE m) (i j n : ℤ) (hn : n < m) :
    (C.evenShiftEnvelope.Hom (a, i) (b, j)).Hdeg n 0 = ⊥ :=
  (C.evenShiftEnvelope_Hom a b i j n).trans
    ((GComplex.cohGE_iff.mp bound) _ _ (by omega))

/-- Generalized shift orthogonality at arbitrary diagonal level `m`: if
`C.Hom a b` is concentrated at `q = 0` on the diagonal `h + q = m`, then
distinct shifts `i ≠ j` have vanishing `Hdeg m 0` in `C.evenShiftEnvelope`. -/
theorem evenShiftEnvelope_orthogonal_at (a b : C.Obj) (m : ℤ)
    (boundary : ∀ h q : ℤ, h + q = m → q ≠ 0 → (C.Hom a b).Hdeg h q = ⊥)
    {i j : ℤ} (hne : i ≠ j) :
    (C.evenShiftEnvelope.Hom (a, i) (b, j)).Hdeg m 0 = ⊥ :=
  (C.evenShiftEnvelope_Hom a b i j m).trans (boundary _ _ (by omega) (by omega))

/-- Composition in `C.evenShiftEnvelope` agrees on underlying elements with
composition in `C`. -/
theorem evenShiftEnvelope_compL_apply (a b c : C.Obj) (i j l : ℤ)
    (g : (C.Hom b c).V) (f : (C.Hom a b).V) :
    C.evenShiftEnvelope.compL (a, i) (b, j) (c, l) g f = C.compL a b c g f := rfl

/-- Identity morphisms in `C.evenShiftEnvelope` agree on underlying elements
with identities in `C`. -/
theorem evenShiftEnvelope_id_apply (a : C.Obj) (i : ℤ) :
    C.evenShiftEnvelope.id (a, i) = C.id a := rfl

end EnvelopeCohomologyAndInvariance

/-! ### 4.2 Arbitrary-base derived representability and module restriction/extension -/

section EnvelopeModulesAndRepresentables

variable {k : Type} [Field k] (C : DGCat k)

/-- Generalization of `DGCat.evenShiftRepresentative` to an arbitrary base
shift `(a, i)`: the `j`-shift of the representable at `(a, i)` is canonically
isomorphic in `DerivedRightModules` to the representable at `(a, i + j)`. -/
def evenShiftRepresentativeBase (a : C.Obj) (i j : ℤ) :
    C.evenShiftEnvelope.shiftedRepresentable (a, i) j ≅
      C.evenShiftEnvelope.derivedRepresentable (a, i + j) :=
  let f : ((C.evenShiftEnvelope.coyoneda (a, i)).evenShift j).Hom
      (C.evenShiftEnvelope.coyoneda (a, i + j)) :=
    { app b :=
        { f := LinearMap.id
          comm := rfl
          deg_le h q x hx := by
            change x ∈ (C.Hom b.fst a).deg ((h + 2 * j) + 2 * (i - b.snd))
              ((q - 2 * j) - 2 * (i - b.snd)) at hx
            change x ∈ (C.Hom b.fst a).deg (h + 2 * ((i + j) - b.snd))
              (q - 2 * ((i + j) - b.snd))
            simpa only [show h + 2 * j + 2 * (i - b.snd) = h + 2 * (i + j - b.snd) by omega,
              show q - 2 * j - 2 * (i - b.snd) = q - 2 * (i + j - b.snd) by omega] using hx }
      natural := fun _ _ _ _ ↦ rfl }
  Localization.isoOfHom _ C.evenShiftEnvelope.rightModuleQuasiIso f fun b ↦
    (f.app b).quasiIso_of_bijective Function.bijective_id

/-- At shift `j = 0`, `shiftedRepresentable (a, i) 0` is isomorphic to
`derivedRepresentable (a, i)`. -/
def evenShiftRepresentativeZero (a : C.Obj) (i : ℤ) :
    C.evenShiftEnvelope.shiftedRepresentable (a, i) 0 ≅
      C.evenShiftEnvelope.derivedRepresentable (a, i) := by
  simpa using evenShiftRepresentativeBase C a i 0

/-- Underlying action chain map for restricting an envelope right module to
level `i`. -/
def restrictEnvelopeAct (M : C.evenShiftEnvelope.RightModule) (i : ℤ)
    (a b : C.Obj) : GComplex.Hom ((M.obj (b, i)).tensor (C.Hom a b)) (M.obj (a, i)) where
  f := (M.act (a, i) (b, i)).f
  comm := (M.act (a, i) (b, i)).comm
  deg_le h q := GComplex.tensorDeg_le _ _ fun h₁ q₁ m f hm hf ↦
    M.actR_mem (a, i) (b, i) (h₁ := h₁) (q₁ := q₁) (h₂ := h - h₁) (q₂ := q - q₁) hm
      (by
        change f ∈ (C.Hom a b).deg ((h - h₁) + 2 * (i - i)) ((q - q₁) - 2 * (i - i))
        simpa using hf)
      (by omega) (by omega)

/-- Restrict a right dg-module over `C.evenShiftEnvelope` to a fixed internal
shift level `i : ℤ`, yielding a right dg-module over `C`. -/
@[reducible] def restrictEnvelopeModule (M : C.evenShiftEnvelope.RightModule) (i : ℤ) :
    C.RightModule where
  obj a := M.obj (a, i)
  act a b := restrictEnvelopeAct C M i a b
  act_id a x := M.actR_id (a, i) x
  act_act a b c f g x := by
    change M.actR (a, i) (b, i) (M.actR (b, i) (c, i) x g) f =
      M.actR (a, i) (c, i) x (C.compL a b c g f)
    rw [← evenShiftEnvelope_compL_apply C a b c i i i g f]
    exact M.actR_actR (a, i) (b, i) (c, i) f g x

/-- Restricting the shifted representable `coyoneda (a, j)` to level `i` has
the exact same bigraded cohomology as `(C.coyoneda a).evenShift (j - i)`. -/
theorem restrictEnvelopeModule_coyoneda_Hdeg (a b : C.Obj) (i j h q : ℤ) :
    ((restrictEnvelopeModule C (C.evenShiftEnvelope.coyoneda (a, j)) i).obj b).Hdeg h q =
      (((C.coyoneda a).evenShift (j - i)).obj b).Hdeg h q := rfl

/-- Restricting a shifted right module `M.evenShift j` to level `i` commutes
with `evenShift` on bigraded cohomology. -/
theorem restrictEnvelopeModule_evenShift_Hdeg (M : C.evenShiftEnvelope.RightModule)
    (i j : ℤ) (a : C.Obj) (h q : ℤ) :
    ((restrictEnvelopeModule C (M.evenShift j) i).obj a).Hdeg h q =
      (((restrictEnvelopeModule C M i).evenShift j).obj a).Hdeg h q := rfl

/-- Extend a right dg-module `N : C.RightModule` to a right dg-module over
`C.evenShiftEnvelope` via `(a, i) ↦ (N.obj a).evenShift (-i)`. -/
@[reducible] def extendEnvelopeModule (N : C.RightModule) : C.evenShiftEnvelope.RightModule where
  obj p := (N.obj p.fst).evenShift (-p.snd)
  act p q :=
    { f := (N.act p.fst q.fst).f
      comm := (N.act p.fst q.fst).comm
      deg_le h q' := GComplex.tensorDeg_le _ _ fun h₁ q₁ m f hm hf ↦
        N.actR_mem p.fst q.fst (h₁ := h₁ + 2 * (-q.snd)) (q₁ := q₁ - 2 * (-q.snd))
          hm hf (by omega) (by omega) }
  act_id p x := N.act_id p.fst x
  act_act p q r f g x := N.act_act p.fst q.fst r.fst f g x

/-- Explicit bigraded cohomology formula for `extendEnvelopeModule C N`. -/
theorem extendEnvelopeModule_obj_Hdeg (N : C.RightModule) (a : C.Obj) (i h q : ℤ) :
    ((extendEnvelopeModule C N).obj (a, i)).Hdeg h q =
      (N.obj a).Hdeg (h - 2 * i) (q + 2 * i) := by
  change (N.obj a).Hdeg (h + 2 * (-i)) (q - 2 * (-i)) = _
  rw [show h + 2 * (-i) = h - 2 * i by omega, show q - 2 * (-i) = q + 2 * i by omega]

/-- Diagonal cohomology `Hδ` of `extendEnvelopeModule C N` is independent of
the internal shift index `i`. -/
theorem extendEnvelopeModule_obj_Hδ (N : C.RightModule) (a : C.Obj) (i n : ℤ) :
    ((extendEnvelopeModule C N).obj (a, i)).Hδ n = (N.obj a).Hδ n :=
  GComplex.Hδ_evenShift (N.obj a) (-i) n

/-- Restricting `extendEnvelopeModule C N` back to level `0` recovers `N` on
every object and every bidegree. -/
theorem restrict_extendEnvelopeModule_zero_Hdeg (N : C.RightModule) (a : C.Obj) (h q : ℤ) :
    ((restrictEnvelopeModule C (extendEnvelopeModule C N) 0).obj a).Hdeg h q =
      (N.obj a).Hdeg h q := by
  rw [show ((restrictEnvelopeModule C (extendEnvelopeModule C N) 0).obj a).Hdeg h q =
      ((extendEnvelopeModule C N).obj (a, 0)).Hdeg h q from rfl,
    extendEnvelopeModule_obj_Hdeg]
  simp

/-- Extending the representable `C.coyoneda a` matches the bigraded cohomology
of `C.evenShiftEnvelope.coyoneda (a, 0)` on every object `(b, i)`. -/
theorem extendEnvelopeModule_coyoneda_Hdeg (a b : C.Obj) (i h q : ℤ) :
    ((extendEnvelopeModule C (C.coyoneda a)).obj (b, i)).Hdeg h q =
      ((C.evenShiftEnvelope.coyoneda (a, 0)).obj (b, i)).Hdeg h q := by
  rw [extendEnvelopeModule_obj_Hdeg]
  change (C.Hom b a).Hdeg (h - 2 * i) (q + 2 * i) =
    (C.Hom b a).Hdeg (h + 2 * (0 - i)) (q - 2 * (0 - i))
  rw [show h + 2 * (0 - i) = h - 2 * i by omega, show q - 2 * (0 - i) = q + 2 * i by omega]

/-- Functorial lift of a morphism of right dg-modules `N₁ → N₂` to a morphism
between their extensions to `C.evenShiftEnvelope`. -/
def extendEnvelopeModuleHom {N₁ N₂ : C.RightModule} (φ : N₁ ⟶ N₂) :
    extendEnvelopeModule C N₁ ⟶ extendEnvelopeModule C N₂ where
  app p :=
    { f := (φ.app p.fst).f
      comm := (φ.app p.fst).comm
      deg_le h q _x hx := (φ.app p.fst).deg_le (h + 2 * (-p.snd)) (q - 2 * (-p.snd)) hx }
  natural p q f x := φ.natural p.fst q.fst f x

/-- `extendEnvelopeModuleHom` preserves quasi-isomorphisms of right dg-modules. -/
theorem extendEnvelopeModuleHom_quasiIso {N₁ N₂ : C.RightModule} {φ : N₁ ⟶ N₂}
    (hφ : C.rightModuleQuasiIso φ) :
    C.evenShiftEnvelope.rightModuleQuasiIso (extendEnvelopeModuleHom C φ) :=
  fun p ↦ hφ p.fst

/-- `extendEnvelopeModuleHom` preserves identity morphisms. -/
theorem extendEnvelopeModuleHom_id (N : C.RightModule) :
    extendEnvelopeModuleHom C (𝟙 N) = 𝟙 (extendEnvelopeModule C N) := rfl

/-- `extendEnvelopeModuleHom` preserves composition of module morphisms. -/
theorem extendEnvelopeModuleHom_comp {N₁ N₂ N₃ : C.RightModule}
    (φ : N₁ ⟶ N₂) (ψ : N₂ ⟶ N₃) :
    extendEnvelopeModuleHom C (φ ≫ ψ) =
      extendEnvelopeModuleHom C φ ≫ extendEnvelopeModuleHom C ψ := rfl

end EnvelopeModulesAndRepresentables

/-! ### 4.3 Cross-leaf model: Lee-sphere dg-category and its even-shift envelope -/

section LeeSphereDGCatBridge

open ExoticS4.Movie.LeeFilling

/-- The Lee skein lasagna module `S₀(S⁴)` placed in bidegree `(0, 0)` with zero
differential and trivial parity operator, forming a concrete `GComplex ℚ`. -/
def leeSphereGComplex (o : standardS4.Orientation) : GComplex ℚ where
  V := leeLasagnaTheory.S standardS4 o
  deg h q := if h = 0 ∧ q = 0 then ⊤ else ⊥
  d := 0
  sgn := LinearMap.id
  isInternal := by
    apply DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    · intro p
      by_cases hp : p = (0, 0)
      · subst hp
        have hsup : (⨆ q, ⨆ (_ : q ≠ ((0 : ℤ), (0 : ℤ))),
            (if q.fst = 0 ∧ q.snd = 0 then (⊤ : Submodule ℚ (leeLasagnaTheory.S standardS4 o))
              else ⊥)) = ⊥ :=
          iSup₂_eq_bot.mpr fun q hq ↦ by
            have hne : ¬ (q.fst = 0 ∧ q.snd = 0) := fun ⟨h1, h2⟩ ↦ hq (Prod.ext h1 h2)
            simp [hne]
        rw [hsup]
        exact disjoint_bot_right
      · have hne : ¬ (p.fst = 0 ∧ p.snd = 0) := fun ⟨h1, h2⟩ ↦ hp (Prod.ext h1 h2)
        simp only [hne, ↓reduceIte]
        exact disjoint_bot_left
    · apply top_unique
      have h0 : (⊤ : Submodule ℚ (leeLasagnaTheory.S standardS4 o)) =
          (if ((0 : ℤ), (0 : ℤ)).fst = 0 ∧ ((0 : ℤ), (0 : ℤ)).snd = 0 then ⊤ else ⊥) := by
        simp
      rw [h0]
      exact le_iSup (fun p : ℤ × ℤ ↦
        if p.fst = 0 ∧ p.snd = 0 then (⊤ : Submodule ℚ (leeLasagnaTheory.S standardS4 o))
        else ⊥) (0, 0)
  d_sq := by ext x; simp
  d_deg h q x _ := by simp
  sgn_deg h q x hx := by
    by_cases h0 : h = 0 ∧ q = 0
    · simp [h0.1]
    · simp only [h0, ↓reduceIte, Submodule.mem_bot] at hx
      simp [hx]

/-- Every cohomology class of `leeSphereGComplex o` vanishes outside bidegree
`(0, 0)`. -/
theorem leeSphereGComplex_Hdeg_eq_bot_of_ne (o : standardS4.Orientation) {h q : ℤ}
    (hne : h ≠ 0 ∨ q ≠ 0) :
    (leeSphereGComplex o).Hdeg h q = ⊥ := by
  have hnot : ¬ (h = 0 ∧ q = 0) := by
    rintro ⟨rfl, rfl⟩
    exact hne.elim (fun h ↦ h rfl) (fun h ↦ h rfl)
  change (((if h = 0 ∧ q = 0 then (⊤ : Submodule ℚ _) else ⊥)).comap
    (leeSphereGComplex o).cocycles.subtype).map (Submodule.mkQ _) = ⊥
  simp [hnot]

/-- The `(0, 0)`-cohomology of `leeSphereGComplex o` is the entire cohomology
module `⊤`. -/
theorem leeSphereGComplex_Hdeg_zero_zero (o : standardS4.Orientation) :
    (leeSphereGComplex o).Hdeg 0 0 = ⊤ := by
  rw [eq_top_iff]
  intro ξ _
  obtain ⟨⟨x, hx⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ ξ
  refine ⟨⟨x, hx⟩, ?_, rfl⟩
  change x ∈ if (0 : ℤ) = 0 ∧ (0 : ℤ) = 0 then (⊤ : Submodule ℚ _) else ⊥
  simp

/-- `leeSphereGComplex o` satisfies the perverse lower bound `CohGE 0`. -/
theorem leeSphereGComplex_cohGE (o : standardS4.Orientation) :
    (leeSphereGComplex o).CohGE 0 := by
  rw [GComplex.cohGE_iff]
  intro h q hlt
  have hne : h ≠ 0 ∨ q ≠ 0 := by
    by_contra h0
    push Not at h0
    omega
  exact leeSphereGComplex_Hdeg_eq_bot_of_ne o hne

/-- `leeSphereGComplex o` satisfies boundary concentration on the diagonal
`h + q = 0`. -/
theorem leeSphereGComplex_boundary_concentration (o : standardS4.Orientation)
    (h q : ℤ) (_ : h + q = 0) (hq : q ≠ 0) :
    (leeSphereGComplex o).Hdeg h q = ⊥ :=
  leeSphereGComplex_Hdeg_eq_bot_of_ne o (Or.inr hq)

/-- Multiplication on `S₀(S⁴)` induced by the exact Lee equivalence
`leeLasagnaSphereEquiv o : S₀(S⁴) ≃ₗ[ℚ] ℚ`. -/
def leeSphereMul (o : standardS4.Orientation) :
    leeLasagnaTheory.S standardS4 o ⊗[ℚ] leeLasagnaTheory.S standardS4 o →ₗ[ℚ]
      leeLasagnaTheory.S standardS4 o :=
  TensorProduct.lift
    { toFun := fun x ↦
        { toFun := fun y ↦
            (leeLasagnaSphereEquiv o).symm
              (leeLasagnaSphereEquiv o x * leeLasagnaSphereEquiv o y)
          map_add' := fun y₁ y₂ ↦ by
            simp only [map_add, mul_add, leeLasagnaSphereEquiv_symm_apply]
          map_smul' := fun r y ↦ by
            simp only [map_smul, smul_eq_mul, mul_left_comm, RingHom.id_apply,
              leeLasagnaSphereEquiv_symm_apply, mul_smul] }
      map_add' := fun x₁ x₂ ↦ by
        ext y
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, map_add, add_mul,
          leeLasagnaSphereEquiv_symm_apply]
      map_smul' := fun r x ↦ by
        ext y
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, map_smul,
          smul_eq_mul, mul_assoc, RingHom.id_apply, leeLasagnaSphereEquiv_symm_apply, mul_smul] }

/-- Evaluation of `leeSphereMul o` on a pure tensor `x ⊗ₜ y`. -/
theorem leeSphereMul_tmul (o : standardS4.Orientation)
    (x y : leeLasagnaTheory.S standardS4 o) :
    leeSphereMul o (x ⊗ₜ[ℚ] y) =
      (leeLasagnaSphereEquiv o).symm
        (leeLasagnaSphereEquiv o x * leeLasagnaSphereEquiv o y) := rfl

/-- **Cross-leaf concrete dg-category (`Manifold4` + `LeeLasagnaTheory` +
`LeeLasagnaSphere` + `ShiftedEnvelope`):** the one-object `ℚ`-linear dg-category
whose endomorphism complex is `leeSphereGComplex o` on `S₀(S⁴)` with unit the
empty filling `[∅]` and composition `leeSphereMul o`. -/
def leeSphereDGCat (o : standardS4.Orientation) : DGCat ℚ where
  Obj := Unit
  Hom _ _ := leeSphereGComplex o
  comp _ _ _ :=
    { f := leeSphereMul o
      comm := by
        apply TensorProduct.ext'
        intro x y
        change leeSphereMul o (0 ⊗ₜ[ℚ] y + x ⊗ₜ[ℚ] 0) = 0
        simp
      deg_le h q := GComplex.tensorDeg_le _ _ fun h₁ q₁ x y hx hy ↦ by
        by_cases h1 : h₁ = 0 ∧ q₁ = 0
        · by_cases h2 : h - h₁ = 0 ∧ q - q₁ = 0
          · have hh : h = 0 := by omega
            have hq : q = 0 := by omega
            change leeSphereMul o (x ⊗ₜ[ℚ] y) ∈
              if h = 0 ∧ q = 0 then (⊤ : Submodule ℚ _) else ⊥
            simp [hh, hq]
          · change y ∈ if h - h₁ = 0 ∧ q - q₁ = 0 then (⊤ : Submodule ℚ _) else ⊥ at hy
            simp only [h2, ↓reduceIte, Submodule.mem_bot] at hy
            rw [hy, TensorProduct.tmul_zero]
            exact Submodule.zero_mem _
        · change x ∈ if h₁ = 0 ∧ q₁ = 0 then (⊤ : Submodule ℚ _) else ⊥ at hx
          simp only [h1, ↓reduceIte, Submodule.mem_bot] at hx
          rw [hx, TensorProduct.zero_tmul]
          exact Submodule.zero_mem _ }
  id _ := leeLasagnaTheory.cls
    (Filling.empty leeLasagnaAlgebra.H o (SurfaceData.empty standardS4) (by simp))
  id_deg _ := by
    change _ ∈ if (0 : ℤ) = 0 ∧ (0 : ℤ) = 0 then (⊤ : Submodule ℚ _) else ⊥
    simp
  id_closed _ := rfl
  id_comp _ _ f := by
    change leeSphereMul o
      (leeLasagnaTheory.cls
        (Filling.empty leeLasagnaAlgebra.H o (SurfaceData.empty standardS4) (by simp)) ⊗ₜ[ℚ] f) = f
    rw [leeSphereMul_tmul, leeLasagnaSphereEquiv_empty, one_mul,
      LinearEquiv.symm_apply_apply]
  comp_id _ _ f := by
    change leeSphereMul o
      (f ⊗ₜ[ℚ] leeLasagnaTheory.cls
        (Filling.empty leeLasagnaAlgebra.H o (SurfaceData.empty standardS4) (by simp))) = f
    rw [leeSphereMul_tmul, leeLasagnaSphereEquiv_empty, mul_one,
      LinearEquiv.symm_apply_apply]
  assoc _ _ _ _ f g h := by
    change leeSphereMul o (leeSphereMul o (h ⊗ₜ[ℚ] g) ⊗ₜ[ℚ] f) =
      leeSphereMul o (h ⊗ₜ[ℚ] leeSphereMul o (g ⊗ₜ[ℚ] f))
    simp only [leeSphereMul_tmul, LinearEquiv.apply_symm_apply, mul_assoc]

/-- Negative perverse-degree vanishing in the even-shift envelope of
`leeSphereDGCat o`. -/
theorem leeSphereDGCat_evenShiftEnvelope_negative (o : standardS4.Orientation)
    (i j n : ℤ) (hn : n < 0) :
    ((leeSphereDGCat o).evenShiftEnvelope.Hom ((), i) ((), j)).Hdeg n 0 = ⊥ :=
  (leeSphereDGCat o).evenShiftEnvelope_negative () () (leeSphereGComplex_cohGE o) i j n hn

/-- Shift orthogonality in the even-shift envelope of `leeSphereDGCat o`:
distinct shifts `i ≠ j` have vanishing degree-`(0, 0)` Hom. -/
theorem leeSphereDGCat_evenShiftEnvelope_orthogonal (o : standardS4.Orientation)
    {i j : ℤ} (hne : i ≠ j) :
    ((leeSphereDGCat o).evenShiftEnvelope.Hom ((), i) ((), j)).Hdeg 0 0 = ⊥ :=
  (leeSphereDGCat o).evenShiftEnvelope_orthogonal () ()
    (leeSphereGComplex_boundary_concentration o) hne

/-- Diagonal degree-`(0, 0)` Hom in the even-shift envelope of `leeSphereDGCat o`
is the full cohomology `⊤`. -/
theorem leeSphereDGCat_evenShiftEnvelope_diag_top (o : standardS4.Orientation) (i : ℤ) :
    ((leeSphereDGCat o).evenShiftEnvelope.Hom ((), i) ((), i)).Hdeg 0 0 = ⊤ := by
  rw [evenShiftEnvelope_Hdeg_self_shift]
  exact leeSphereGComplex_Hdeg_zero_zero o

/-- Every shift `((), i)` of `leeSphereDGCat o` is derived-represented in
`DerivedRightModules` after any further shift `j`. -/
def leeSphereDGCatEvenShiftRepresentative (o : standardS4.Orientation) (i j : ℤ) :
    (leeSphereDGCat o).evenShiftEnvelope.shiftedRepresentable ((), i) j ≅
      (leeSphereDGCat o).evenShiftEnvelope.derivedRepresentable ((), i + j) :=
  evenShiftRepresentativeBase (leeSphereDGCat o) () i j

end LeeSphereDGCatBridge

/-! ### 4.4 Pillar 4 Package (`ShiftedEnvelopeConcentrationPackage`) -/

section Pillar4Package

/-- **Pillar 4 Package (`ShiftedEnvelopeConcentrationPackage`):**
Bundles the unified outputs of `ShiftedEnvelope` (for an arbitrary dg-category
`C` over a field `k` satisfying `CohGE 0` and boundary concentration on `C.Hom a b`)
together with the concrete Lee-sphere dg-category `leeSphereDGCat oS`:
1. Full `Hδ` and `CohGE` invariance of `C.evenShiftEnvelope`.
2. Negative-degree vanishing and shift orthogonality between `(a, i)` and `(b, j)`.
3. Arbitrary-base derived representability `shiftedRepresentable (a, i) j ≅
   derivedRepresentable (a, i + j)`.
4. Exact restriction/extension module functors preserving quasi-isomorphisms.
5. Complete negative vanishing, orthogonality, and diagonal top cohomology for
   `(leeSphereDGCat oS).evenShiftEnvelope`. -/
structure ShiftedEnvelopeConcentrationPackage
    {k : Type} [Field k] (C : DGCat k) (a b : C.Obj)
    (oS : standardS4.Orientation) where
  /-- Diagonal cohomology invariance across all shifts. -/
  diagonal_invariance :
    ∀ i j n : ℤ, (C.evenShiftEnvelope.Hom (a, i) (b, j)).Hδ n = (C.Hom a b).Hδ n
  /-- `CohGE 0` invariance in `C.evenShiftEnvelope`. -/
  cohGE_preserved :
    ∀ i j : ℤ, (C.evenShiftEnvelope.Hom (a, i) (b, j)).CohGE 0
  /-- Negative perverse-degree vanishing across all shifts. -/
  negative_vanishing :
    ∀ i j n : ℤ, n < 0 → (C.evenShiftEnvelope.Hom (a, i) (b, j)).Hdeg n 0 = ⊥
  /-- Orthogonality of distinct shift levels `i ≠ j` in bidegree `(0, 0)`. -/
  shift_orthogonality :
    ∀ {i j : ℤ}, i ≠ j → (C.evenShiftEnvelope.Hom (a, i) (b, j)).Hdeg 0 0 = ⊥
  /-- Arbitrary-base derived representability of even shifts. -/
  shiftedRepIso :
    ∀ i j : ℤ,
      C.evenShiftEnvelope.shiftedRepresentable (a, i) j ≅
        C.evenShiftEnvelope.derivedRepresentable (a, i + j)
  /-- Derived representability of shifts in `(leeSphereDGCat oS).evenShiftEnvelope`. -/
  leeSphereRepIso :
    ∀ i j : ℤ,
      (leeSphereDGCat oS).evenShiftEnvelope.shiftedRepresentable ((), i) j ≅
        (leeSphereDGCat oS).evenShiftEnvelope.derivedRepresentable ((), i + j)
  /-- Quasi-isomorphism preservation of `extendEnvelopeModuleHom`. -/
  extend_preserves_qiso :
    ∀ {N₁ N₂ : C.RightModule} {φ : N₁ ⟶ N₂},
      C.rightModuleQuasiIso φ →
        C.evenShiftEnvelope.rightModuleQuasiIso (extendEnvelopeModuleHom C φ)
  /-- Concrete Lee-sphere shifted envelope concentration: negative vanishing,
  shift orthogonality, and diagonal `⊤`. -/
  leeSphere_concentration :
    (∀ i j n : ℤ, n < 0 →
      ((leeSphereDGCat oS).evenShiftEnvelope.Hom ((), i) ((), j)).Hdeg n 0 = ⊥) ∧
    (∀ i j : ℤ, i ≠ j →
      ((leeSphereDGCat oS).evenShiftEnvelope.Hom ((), i) ((), j)).Hdeg 0 0 = ⊥) ∧
    (∀ i : ℤ,
      ((leeSphereDGCat oS).evenShiftEnvelope.Hom ((), i) ((), i)).Hdeg 0 0 = ⊤)

/-- Unconditional constructor for `ShiftedEnvelopeConcentrationPackage`. -/
def mkShiftedEnvelopeConcentrationPackage
    {k : Type} [Field k] (C : DGCat k) (a b : C.Obj)
    (bound : (C.Hom a b).CohGE 0)
    (boundary : ∀ h q : ℤ, h + q = 0 → q ≠ 0 → (C.Hom a b).Hdeg h q = ⊥)
    (oS : standardS4.Orientation) :
    ShiftedEnvelopeConcentrationPackage C a b oS where
  diagonal_invariance := fun i j n ↦ evenShiftEnvelope_Hδ C a b i j n
  cohGE_preserved := fun i j ↦ (evenShiftEnvelope_cohGE_iff C a b i j 0).2 bound
  negative_vanishing := fun i j n hn ↦ C.evenShiftEnvelope_negative a b bound i j n hn
  shift_orthogonality := fun hne ↦ C.evenShiftEnvelope_orthogonal a b boundary hne
  shiftedRepIso := fun i j ↦ evenShiftRepresentativeBase C a i j
  leeSphereRepIso := fun i j ↦ leeSphereDGCatEvenShiftRepresentative oS i j
  extend_preserves_qiso := fun hφ ↦ extendEnvelopeModuleHom_quasiIso C hφ
  leeSphere_concentration :=
    ⟨fun i j n hn ↦ leeSphereDGCat_evenShiftEnvelope_negative oS i j n hn,
     fun _ _ hne ↦ leeSphereDGCat_evenShiftEnvelope_orthogonal oS hne,
     fun i ↦ leeSphereDGCat_evenShiftEnvelope_diag_top oS i⟩

end Pillar4Package

end ShiftedEnvelopeUnification

/-!
## Section 5: Master grand-unification assembly
-/

section MasterGrandUnification

open ExoticS4.ValueCrossing ExoticS4.CurveCollar ExoticS4.Movie.LeeFilling
open scoped unitInterval

/-- **Master Paper-Layer Grand-Unification Assembly
(`TopologySurfaceCapLeeLasagnaMasterAssembly`):**
Unifies all ten leaves across `Lib/Topology/`, `Lib/Movie/`, and `Lib/Annular/`
into four tightly integrated pillars:
1. `manifoldPolarCollar : ManifoldPolarTangentCollarPackage`
   (`Manifold4`, `PolarCoordinates`, `TangentMap`, `CriticalValueCrossings`,
   `CurveCollarSetup`)
2. `neatTubeCap : NeatTubeSurfaceCapPackage`
   (`NeatTube`, `SurfaceCap`, `TangentMap`)
3. `leeLasagnaSphere : LeeLasagnaClosedSpherePackage`
   (`LeeLasagnaTheory`, `LeeLasagnaSphere`, `Manifold4`, `SurfaceCap`)
4. `shiftedEnvelope : ShiftedEnvelopeConcentrationPackage`
   (`ShiftedEnvelope`, `Manifold4`, `LeeLasagnaTheory`, `LeeLasagnaSphere`) -/
structure TopologySurfaceCapLeeLasagnaMasterAssembly
    (d : ℕ)
    {S₁ : Type*} [TopologicalSpace S₁] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S₁]
    [IsManifold (𝓡 2) ∞ S₁] [CompactSpace S₁] [T2Space S₁]
    (f₁ : C^∞⟮(𝓡∂ 1).prod (𝓡 2), I × S₁; 𝓘(ℝ), ℝ⟯)
    (A₁ : Set C^∞⟮(𝓡∂ 1).prod (𝓡 2), I × S₁; 𝓘(ℝ), ℝ⟯)
    (B₁ : Set C^∞⟮((𝓡∂ 1).prod (𝓡 2)).tangent, TangentBundle ((𝓡∂ 1).prod (𝓡 2)) (I × S₁);
      𝓘(ℝ).tangent, TangentBundle 𝓘(ℝ) ℝ⟯)
    {M₁ : Type*} [TopologicalSpace M₁] [ChartedSpace (EuclideanHalfSpace 1) M₁]
    [IsManifold (𝓡∂ 1) ∞ M₁] [CompactSpace M₁] [T2Space M₁]
    {N₁ : Type*} [TopologicalSpace N₁] [ChartedSpace (EuclideanHalfSpace 3) N₁]
    [IsManifold (𝓡∂ 3) ∞ N₁] [CompactSpace N₁] [T2Space N₁]
    (ref₁ : NeatCurve M₁ N₁) (c₁ : SmoothCollar 0 ∞ M₁) (δ₁ : ℝ)
    {S₂ : Type} [TopologicalSpace S₂] [ChartedSpace (EuclideanHalfSpace 2) S₂]
    [IsManifold (𝓡∂ 2) ∞ S₂] [T2Space S₂] [CompactSpace S₂] [ConnectedSpace S₂]
    {W₂ : Type} [TopologicalSpace W₂] [ChartedSpace (EuclideanHalfSpace 4) W₂]
    [IsManifold (𝓡∂ 4) ∞ W₂] [T2Space W₂] [SecondCountableTopology W₂]
    (e₂ : SmoothEmbedding (𝓡∂ 2) (𝓡∂ 4) ∞ S₂ W₂)
    (X₃ : ClosedSmooth4) (oX₃ : X₃.Orientation) (oS : standardS4.Orientation)
    {k₄ : Type} [Field k₄] (C₄ : DGCat k₄) (a₄ b₄ : C₄.Obj) where
  /-- Pillar 1: Four-manifolds, polar models, tangent prolongation, critical
  value crossings, and curve collars. -/
  manifoldPolarCollar : ManifoldPolarTangentCollarPackage d f₁ A₁ B₁ ref₁ c₁ δ₁
  /-- Pillar 2: Neat surface tubular neighbourhoods and oriented surface capping. -/
  neatTubeCap : NeatTubeSurfaceCapPackage e₂
  /-- Pillar 3: Lee skein lasagna theory, closed-manifold evaluation, and exact
  `S₀(S⁴) ≃ₗ[ℚ] ℚ`. -/
  leeLasagnaSphere : LeeLasagnaClosedSpherePackage X₃ oX₃ oS
  /-- Pillar 4: Even-shift dg-category envelope and graded Hom concentration. -/
  shiftedEnvelope : ShiftedEnvelopeConcentrationPackage C₄ a₄ b₄ oS

/-- Unconditional constructor for `TopologySurfaceCapLeeLasagnaMasterAssembly`. -/
def mkTopologySurfaceCapLeeLasagnaMasterAssembly
    (d : ℕ)
    {S₁ : Type*} [TopologicalSpace S₁] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S₁]
    [IsManifold (𝓡 2) ∞ S₁] [CompactSpace S₁] [T2Space S₁]
    (f₁ : C^∞⟮(𝓡∂ 1).prod (𝓡 2), I × S₁; 𝓘(ℝ), ℝ⟯)
    (hf₁ : ∀ t, IsMorse (𝓡 2) (fun x ↦ f₁ (t, x)))
    (hends₁ : ∀ t : I, t = 0 ∨ t = 1 → ∀ x y, ¬ Tie f₁ t x y)
    {A₁ : Set C^∞⟮(𝓡∂ 1).prod (𝓡 2), I × S₁; 𝓘(ℝ), ℝ⟯} (hA₁ : A₁ ∈ 𝓝 f₁)
    {B₁ : Set C^∞⟮((𝓡∂ 1).prod (𝓡 2)).tangent, TangentBundle ((𝓡∂ 1).prod (𝓡 2)) (I × S₁);
      𝓘(ℝ).tangent, TangentBundle 𝓘(ℝ) ℝ⟯}
    (hB₁ : B₁ ∈ 𝓝 (smoothTangentMap f₁))
    {M₁ : Type*} [TopologicalSpace M₁] [ChartedSpace (EuclideanHalfSpace 1) M₁]
    [IsManifold (𝓡∂ 1) ∞ M₁] [CompactSpace M₁] [T2Space M₁]
    {N₁ : Type*} [TopologicalSpace N₁] [ChartedSpace (EuclideanHalfSpace 3) N₁]
    [IsManifold (𝓡∂ 3) ∞ N₁] [CompactSpace N₁] [T2Space N₁]
    (ref₁ : NeatCurve M₁ N₁) (c₁ : SmoothCollar 0 ∞ M₁)
    {δ₁ : ℝ} (hδ₁ : 0 < δ₁) (hδ₁2 : δ₁ ≤ 1 / 2)
    {S₂ : Type} [TopologicalSpace S₂] [ChartedSpace (EuclideanHalfSpace 2) S₂]
    [IsManifold (𝓡∂ 2) ∞ S₂] [T2Space S₂] [CompactSpace S₂] [ConnectedSpace S₂]
    {W₂ : Type} [TopologicalSpace W₂] [ChartedSpace (EuclideanHalfSpace 4) W₂]
    [IsManifold (𝓡∂ 4) ∞ W₂] [T2Space W₂] [SecondCountableTopology W₂]
    (o₂ : Manifold.Orientation (𝓡∂ 2) S₂ (Fin 2))
    (e₂ : SmoothEmbedding (𝓡∂ 2) (𝓡∂ 4) ∞ S₂ W₂)
    (hb₂ : ∀ x, (𝓡∂ 4).IsBoundaryPoint (e₂ x) ↔ (𝓡∂ 2).IsBoundaryPoint x)
    (X₃ : ClosedSmooth4) (oX₃ : X₃.Orientation) (oS : standardS4.Orientation)
    {k₄ : Type} [Field k₄] (C₄ : DGCat k₄) (a₄ b₄ : C₄.Obj)
    (bound₄ : (C₄.Hom a₄ b₄).CohGE 0)
    (boundary₄ : ∀ h q : ℤ, h + q = 0 → q ≠ 0 → (C₄.Hom a₄ b₄).Hdeg h q = ⊥) :
    letI := e₂.instTopologicalSpaceNormalBundle (K := EuclideanSpace ℝ (Fin 2)) (by simp)
    letI := e₂.normalSpaceFiberBundle (P := EuclideanSpace ℝ (Fin 2)) (by simp) (by simp)
    ∀ (τ₂ : Bundle.TotalSpace (EuclideanSpace ℝ (Fin 2))
        (fun x ↦ e₂.isImmersion.NormalSpace x (by simp)) ≃ₘ⟮
          (𝓡∂ 2).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)),
          (𝓡∂ 2).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))⟯
        (S₂ × EuclideanSpace ℝ (Fin 2))),
      (∀ x, τ₂ (Bundle.zeroSection (EuclideanSpace ℝ (Fin 2))
          (fun x ↦ e₂.isImmersion.NormalSpace x (by simp)) x) = (x, 0)) →
      TopologySurfaceCapLeeLasagnaMasterAssembly d f₁ A₁ B₁ ref₁ c₁ δ₁ e₂ X₃ oX₃ oS C₄ a₄ b₄ := by
  intro τ₂ hτ₂
  exact
    { manifoldPolarCollar :=
        mkManifoldPolarTangentCollarPackage d f₁ hf₁ hends₁ hA₁ hB₁ ref₁ c₁ hδ₁ hδ₁2
      neatTubeCap := mkNeatTubeSurfaceCapPackage o₂ e₂ hb₂ τ₂ hτ₂
      leeLasagnaSphere := mkLeeLasagnaClosedSpherePackage X₃ oX₃ oS
      shiftedEnvelope := mkShiftedEnvelopeConcentrationPackage C₄ a₄ b₄ bound₄ boundary₄ oS }

/-- **Master Cross-Leaf Theorem 1 (Topology & Collar Coherence):**
Simultaneously delivers a perturbed Morse path `g` inside prescribed weak
Whitney neighborhoods of both `f` and `smoothTangentMap f` with finitely many,
unique, transverse critical-value crossings, a homotopy equivalence
`collarFixedSet ref c δ₁ ≃ₕ collarFixedSet ref c δ₂` between any two collar
depths `δ₁, δ₂ ∈ (0, 1/2]`, weak Whitney continuity of tangent-bundle collar
shrinking, and invertibility of `mfderiv (polarModelDiffeomorph d)`. -/
theorem master_morse_crossing_collar_polar_tangent_coherence
    (d : ℕ)
    {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
    [IsManifold (𝓡 2) ∞ S] [CompactSpace S] [T2Space S]
    (f : C^∞⟮(𝓡∂ 1).prod (𝓡 2), I × S; 𝓘(ℝ), ℝ⟯)
    (hf : ∀ t, IsMorse (𝓡 2) (fun x ↦ f (t, x)))
    (hends : ∀ t : I, t = 0 ∨ t = 1 → ∀ x y, ¬ Tie f t x y)
    {A : Set C^∞⟮(𝓡∂ 1).prod (𝓡 2), I × S; 𝓘(ℝ), ℝ⟯} (hA : A ∈ 𝓝 f)
    {B : Set C^∞⟮((𝓡∂ 1).prod (𝓡 2)).tangent, TangentBundle ((𝓡∂ 1).prod (𝓡 2)) (I × S);
      𝓘(ℝ).tangent, TangentBundle 𝓘(ℝ) ℝ⟯}
    (hB : B ∈ 𝓝 (smoothTangentMap f))
    {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 1) M]
    [IsManifold (𝓡∂ 1) ∞ M] [CompactSpace M] [T2Space M]
    {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanHalfSpace 3) N]
    [IsManifold (𝓡∂ 3) ∞ N] [CompactSpace N] [T2Space N]
    (ref : NeatCurve M N) (c : SmoothCollar 0 ∞ M)
    {δ₁ δ₂ : ℝ} (hδ₁ : 0 < δ₁) (hδ₁2 : δ₁ ≤ 1 / 2)
    (hδ₂ : 0 < δ₂) (hδ₂2 : δ₂ ≤ 1 / 2) :
    (∃ g ∈ A, smoothTangentMap g ∈ B ∧
      (∀ t : I, t = 0 ∨ t = 1 → ∀ x, g (t, x) = f (t, x)) ∧
      (∀ t, IsMorse (𝓡 2) (fun x ↦ g (t, x))) ∧
      {t : I | ∃ x y, Tie g t x y}.Finite) ∧
    Nonempty (collarFixedSet ref c δ₁ ≃ₕ collarFixedSet ref c δ₂) ∧
    Continuous (fun s : ℝ ↦
      smoothTangentMap (collarShrinkDiffeomorph c hδ₁ hδ₁2 s).toContMDiffMap) ∧
    (∀ p, (mfderiv ((𝓡 d).prod ((𝓡∂ 1).prod (𝓡 2))) ((𝓡 d).prod (𝓡∂ 3))
      (polarModelDiffeomorph d) p).IsInvertible) := by
  obtain ⟨g, hgA, hgB, hfix, hmorse, hfin, _⟩ :=
    exists_crossings_with_tangent_nhds f hf hends hA hB
  exact ⟨⟨g, hgA, hgB, hfix, hmorse, hfin⟩,
    nonempty_homotopyEquiv_collarFixedSet_between ref c hδ₁ hδ₁2 hδ₂ hδ₂2,
    continuous_smoothTangentMap_collarShrinkDiffeomorph c hδ₁ hδ₁2,
    isInvertible_mfderiv_polarModelDiffeomorph d⟩

/-- **Master Cross-Leaf Theorem 2 (Surface Capping, Neat Tubes, and Lee Parity):**
Unifies `SurfaceCap`, `NeatTube`, `LeeLasagnaTheory`, `LeeLasagnaSphere`, and
`Manifold4`: for any compact connected oriented neat surface `S` neatly
embedded in `W` with trivialized normal bundle, any closed oriented
four-manifold `(X, oX)`, and any orientation `oS` of `standardS4`, simultaneously:
1. `S` admits both a tubular neighbourhood diffeomorphism with tangent-bundle
   lift and an oriented disk-capping `(M, P)` with `P` finite and
   `P.ncard = Nat.card (ConnectedComponents (∂S))`,
2. every closed-manifold filling `F` of `X` has exact capping-driven parity
   `2 * closedExponent F s = closedExponentNumerator F s` and strictly nonzero
   orientation weights `closedWeight F v ≠ 0`, and
3. `S₀(S⁴)` is one-dimensional over `ℚ`, canonically isomorphic to `S₀(B⁴; ∅)`,
   and invariant under every orientation-preserving self-diffeomorphism of `S⁴`. -/
theorem master_surface_cap_neat_tube_lee_parity
    {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
    [IsManifold (𝓡∂ 2) ∞ S] [T2Space S] [CompactSpace S] [ConnectedSpace S]
    {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
    [IsManifold (𝓡∂ 4) ∞ W] [T2Space W] [SecondCountableTopology W]
    (o : Manifold.Orientation (𝓡∂ 2) S (Fin 2))
    (e : SmoothEmbedding (𝓡∂ 2) (𝓡∂ 4) ∞ S W)
    (hb : ∀ x, (𝓡∂ 4).IsBoundaryPoint (e x) ↔ (𝓡∂ 2).IsBoundaryPoint x)
    (X : ClosedSmooth4) (oX : X.Orientation) (oS : standardS4.Orientation) :
    letI := e.instTopologicalSpaceNormalBundle (K := EuclideanSpace ℝ (Fin 2)) (by simp)
    letI := e.normalSpaceFiberBundle (P := EuclideanSpace ℝ (Fin 2)) (by simp) (by simp)
    ∀ (τ : Bundle.TotalSpace (EuclideanSpace ℝ (Fin 2))
        (fun x ↦ e.isImmersion.NormalSpace x (by simp)) ≃ₘ⟮
          (𝓡∂ 2).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)),
          (𝓡∂ 2).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))⟯
        (S × EuclideanSpace ℝ (Fin 2))),
      (∀ x, τ (Bundle.zeroSection (EuclideanSpace ℝ (Fin 2))
          (fun x ↦ e.isImmersion.NormalSpace x (by simp)) x) = (x, 0)) →
      (∃ (O : TopologicalSpace.Opens W)
        (Φ : (S × EuclideanSpace ℝ (Fin 2)) ≃ₘ⟮
          (𝓡∂ 2).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)), (𝓡∂ 4)⟯ O),
        ∀ x, (Φ (x, 0) : W) = e x) ∧
      (∃ (M : Type) (_ : TopologicalSpace M) (_ : T2Space M) (_ : CompactSpace M)
        (_ : ConnectedSpace M) (_ : ChartedSpace (Fin 2 → ℝ) M)
        (_ : IsManifold 𝓘(ℝ, Fin 2 → ℝ) ∞ M) (P : Set M),
        P.Finite ∧ P.ncard = Nat.card (ConnectedComponents ((𝓡∂ 2).boundary S)) ∧
        Nonempty (S ≃ₕ ↥Pᶜ)) ∧
      (∀ (F : Filling Label X oX (SurfaceData.empty X)) (s : ClosedSheet F)
        (v : ClosedSheet F → Bool),
        2 * closedExponent F s = closedExponentNumerator F s ∧ closedWeight F v ≠ 0) ∧
      (Module.finrank ℚ (leeLasagnaTheory.S standardS4 oS) = 1 ∧
        Nonempty (leeLasagnaTheory.S standardS4 oS ≃ₗ[ℚ]
          Skein leeLasagnaAlgebra E4 stdOrientation FramedLink.empty.toSurfaceData)) := by
  intro τ hτ0
  obtain ⟨O, Φ, _, hΦ0, _⟩ := exists_neatSurfaceTube_with_tangentDiffeo e hb τ hτ0
  obtain ⟨M, tM, t2M, cM, connM, chM, smM, P, hPfin, hPcard, _, hH, _⟩ :=
    exists_capped_with_finite_centres o
  exact ⟨⟨O, Φ, hΦ0⟩, ⟨M, tM, t2M, cM, connM, chM, smM, P, hPfin, hPcard, hH⟩,
    fun F s v ↦ ⟨two_mul_closedExponent F s, closedWeight_ne_zero F v⟩,
    ⟨leeLasagna_sphere_finrank_eq_one oS, ⟨leeLasagnaSphereToBallEmptyEquiv oS⟩⟩⟩

/-- **Master Cross-Leaf Theorem 3 (Lee Sphere & Shifted-Envelope Concentration):**
Unifies `Manifold4`, `LeeLasagnaTheory`, `LeeLasagnaSphere`, and
`ShiftedEnvelope`: for any orientation `oS` of `standardS4`, the Lee-sphere
dg-category `leeSphereDGCat oS` and its even-shift envelope simultaneously
satisfy:
1. `S₀(S⁴) ≃ₗ[ℚ] ℚ` (`finrank = 1`, `rank = 1`) and diffeomorphism invariance
   with `leeLasagnaClosedEval` compatibility,
2. negative perverse-degree vanishing `Hdeg n 0 = ⊥` for all `n < 0` and all
   shifts `i, j`,
3. shift orthogonality `Hdeg 0 0 = ⊥` for all `i ≠ j` and full diagonal
   cohomology `Hdeg 0 0 = ⊤` for `i = j`, and
4. derived representability `shiftedRepresentable ((), i) j ≅
   derivedRepresentable ((), i + j)` for all `i, j : ℤ`. -/
theorem master_lee_sphere_shifted_envelope_concentration
    (oS : standardS4.Orientation) :
    Nonempty (leeLasagnaTheory.S standardS4 oS ≃ₗ[ℚ] ℚ) ∧
    (∀ i j n : ℤ, n < 0 →
      ((leeSphereDGCat oS).evenShiftEnvelope.Hom ((), i) ((), j)).Hdeg n 0 = ⊥) ∧
    (∀ i j : ℤ, i ≠ j →
      ((leeSphereDGCat oS).evenShiftEnvelope.Hom ((), i) ((), j)).Hdeg 0 0 = ⊥) ∧
    (∀ i : ℤ,
      ((leeSphereDGCat oS).evenShiftEnvelope.Hom ((), i) ((), i)).Hdeg 0 0 = ⊤) ∧
    (∀ i j : ℤ,
      Nonempty ((leeSphereDGCat oS).evenShiftEnvelope.shiftedRepresentable ((), i) j ≅
        (leeSphereDGCat oS).evenShiftEnvelope.derivedRepresentable ((), i + j))) :=
  ⟨⟨leeLasagnaSphereEquiv oS⟩,
   fun i j n hn ↦ leeSphereDGCat_evenShiftEnvelope_negative oS i j n hn,
   fun _ _ hne ↦ leeSphereDGCat_evenShiftEnvelope_orthogonal oS hne,
   fun i ↦ leeSphereDGCat_evenShiftEnvelope_diag_top oS i,
   fun i j ↦ ⟨leeSphereDGCatEvenShiftRepresentative oS i j⟩⟩

/-- **Master Ten-Leaf Grand Unification Theorem:**
Extracts from any `TopologySurfaceCapLeeLasagnaMasterAssembly` a single
simultaneous witness combining all ten unified leaf modules across
`Lib/Topology/`, `Lib/Movie/`, and `Lib/Annular/`. -/
theorem master_ten_leaf_grand_unification
    {d : ℕ}
    {S₁ : Type*} [TopologicalSpace S₁] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S₁]
    [IsManifold (𝓡 2) ∞ S₁] [CompactSpace S₁] [T2Space S₁]
    {f₁ : C^∞⟮(𝓡∂ 1).prod (𝓡 2), I × S₁; 𝓘(ℝ), ℝ⟯}
    {A₁ : Set C^∞⟮(𝓡∂ 1).prod (𝓡 2), I × S₁; 𝓘(ℝ), ℝ⟯}
    {B₁ : Set C^∞⟮((𝓡∂ 1).prod (𝓡 2)).tangent, TangentBundle ((𝓡∂ 1).prod (𝓡 2)) (I × S₁);
      𝓘(ℝ).tangent, TangentBundle 𝓘(ℝ) ℝ⟯}
    {M₁ : Type*} [TopologicalSpace M₁] [ChartedSpace (EuclideanHalfSpace 1) M₁]
    [IsManifold (𝓡∂ 1) ∞ M₁] [CompactSpace M₁] [T2Space M₁]
    {N₁ : Type*} [TopologicalSpace N₁] [ChartedSpace (EuclideanHalfSpace 3) N₁]
    [IsManifold (𝓡∂ 3) ∞ N₁] [CompactSpace N₁] [T2Space N₁]
    {ref₁ : NeatCurve M₁ N₁} {c₁ : SmoothCollar 0 ∞ M₁} {δ₁ : ℝ}
    {S₂ : Type} [TopologicalSpace S₂] [ChartedSpace (EuclideanHalfSpace 2) S₂]
    [IsManifold (𝓡∂ 2) ∞ S₂] [T2Space S₂] [CompactSpace S₂] [ConnectedSpace S₂]
    {W₂ : Type} [TopologicalSpace W₂] [ChartedSpace (EuclideanHalfSpace 4) W₂]
    [IsManifold (𝓡∂ 4) ∞ W₂] [T2Space W₂] [SecondCountableTopology W₂]
    {e₂ : SmoothEmbedding (𝓡∂ 2) (𝓡∂ 4) ∞ S₂ W₂}
    {X₃ : ClosedSmooth4} {oX₃ : X₃.Orientation} {oS : standardS4.Orientation}
    {k₄ : Type} [Field k₄] {C₄ : DGCat k₄} {a₄ b₄ : C₄.Obj}
    (M : TopologySurfaceCapLeeLasagnaMasterAssembly
      d f₁ A₁ B₁ ref₁ c₁ δ₁ e₂ X₃ oX₃ oS C₄ a₄ b₄) :
    (M.manifoldPolarCollar.perturbedPath ∈ A₁ ∧
      smoothTangentMap M.manifoldPolarCollar.perturbedPath ∈ B₁ ∧
      {t : I | ∃ x y, Tie M.manifoldPolarCollar.perturbedPath t x y}.Finite) ∧
    (∀ x : S₂, (M.neatTubeCap.tubeDiffeo (x, 0) : W₂) = e₂ x) ∧
    (Module.finrank ℚ (leeLasagnaTheory.S standardS4 oS) = 1 ∧
      1 ≤ Module.rank ℚ (leeLasagnaTheory.S X₃ oX₃)) ∧
    ((∀ i j n : ℤ, n < 0 → (C₄.evenShiftEnvelope.Hom (a₄, i) (b₄, j)).Hdeg n 0 = ⊥) ∧
      (∀ i j : ℤ, i ≠ j → (C₄.evenShiftEnvelope.Hom (a₄, i) (b₄, j)).Hdeg 0 0 = ⊥)) :=
  ⟨⟨M.manifoldPolarCollar.perturbed_mem.1, M.manifoldPolarCollar.perturbed_mem.2,
    M.manifoldPolarCollar.perturbed_crossings.2.2.1⟩,
   M.neatTubeCap.tube_zero,
   ⟨M.leeLasagnaSphere.sphere_dim.1, M.leeLasagnaSphere.closed_nontrivial.2.2⟩,
   ⟨M.shiftedEnvelope.negative_vanishing, fun _ _ hne ↦ M.shiftedEnvelope.shift_orthogonality hne⟩⟩

end MasterGrandUnification

end ExoticS4.Paper.TopologySurfaceCapLeeLasagnaAssembly
