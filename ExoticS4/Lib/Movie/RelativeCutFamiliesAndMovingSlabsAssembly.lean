/-
Unified pure-library assembly for actual cut bands, framed collar fields, relative Morse cuts,
protected cut clearing, integral Thom lift transport, ordered cut cylinders & signs, common lower
and fixed-boundary cuts, moving trace recuts & slab pasting, event endpoint recuts, signed moving
cut cylinders, realized cut joins, and relative cut descent
(Paper F l.199–236, 254–280, 582–605, 692–713, 1272–1283; Paper X l.231–260).
-/
module

public import ExoticS4.Lib.Movie.ActualCutBands
public import ExoticS4.Lib.Movie.CommonLowerCut
public import ExoticS4.Lib.Movie.CutCollarField
public import ExoticS4.Lib.Movie.CutLiftTransport
public import ExoticS4.Lib.Movie.CutMorse
public import ExoticS4.Lib.Movie.EventEndpointRecut
public import ExoticS4.Lib.Movie.FixedBoundaryCut
public import ExoticS4.Lib.Movie.MovingCutCylinders
public import ExoticS4.Lib.Movie.MovingSlabPasting
public import ExoticS4.Lib.Movie.MovingTraceRecut
public import ExoticS4.Lib.Movie.OrderedCutCylinder
public import ExoticS4.Lib.Movie.OrderedCutSigns
public import ExoticS4.Lib.Movie.ProtectedCutClearing
public import ExoticS4.Lib.Movie.RealizedCutJoins
public import ExoticS4.Lib.Movie.RelativeCutDescent

/-!
# Relative Cut Families & Moving Slabs Assembly

This pure-library assembly unifies fifteen movie/cut-geometry leaves into a cohesive framework for
relative cut families, collar vector fields, Thom lift transport, ordered cut cylinders, moving
slab pasting, and relative cut descent (Paper F l.199–236, 254–280, 582–605, 692–713, 1272–1283):

1. **Actual Cut Bands, Framed Collar Fields & Transverse Cuts**:
   Unifies `ActualCutBands`, `CutCollarField`, and `CutLiftTransport`, packaging regular cut
   neighborhoods, saturated slab flows, transverse common surfaces, and global framing-preserving
   descending collar vector fields obtained directly from regular continuations or `TransverseAt`.

2. **Relative Morse Realizations & Protected Cut Clearing**:
   Unifies `CutMorse`, `ProtectedCutClearing`, `ActualCutBands`, `CutCollarField`, and
   `CutLiftTransport`, combining relative framed Morse perturbations on compact portions of
   continued sheets with protected-collar ball clearing, prescribed cut realization, collar fields,
   and Thom lift / signed isotopy transport.

3. **Integral Thom Lift Transport & Relative Homotopy Calculus**:
   Develops the equivalence-relation calculus (`refl`, `symm`, `trans`, functoriality, collar
   transport, and `moveLift` compatibility) for `FramedLift.RelativeHomotopy` alongside bank
   dichotomy and closed-ball clearance properties from `CutLiftTransport`.

4. **Ordered Cut Cylinders, Common Lower Cuts & Fixed-Boundary Refinements**:
   Unifies `OrderedCutCylinder`, `CommonLowerCut`, `FixedBoundaryCut`, and `CutLiftTransport`,
   establishing monotonicity/equivariance of `lowerProfile`, diffeomorphism coordinates from common
   lower cuts, pinned strip coverage, framing submersion at pinned boundaries, and stationary lift
   transport along pinned sides.

5. **Ordered Cut Signs, Bank Decompositions & Marked Pairing Invariance**:
   Unifies `OrderedCutCylinder`, `OrderedCutSigns`, `CutLiftTransport`, and `ActualCutBands`,
   packaging ordered cut pairs, transitivity of intervening strips, closed-ball clearance across
   strips, and invariance of bank enumerations, Koszul signs, and bar-cohomology pairings across
   regular cut bands.

6. **Moving Traces, Spatial Rebasing, Slab Pasting & Realized Cut Joins**:
   Unifies `MovingTraceRecut`, `MovingSlabPasting`, and `RealizedCutJoins`, establishing cocycle
   laws for `SpatialTransport.rebase`, zero-sheet seam construction, moving-seam pasting with exact
   round-trip motion recovery, and collared realized cut joins.

7. **Event Endpoint Recuts & Signed Moving Cut Cylinders**:
   Unifies `EventEndpointRecut`, `MovingCutCylinders`, `MovingTraceRecut`, `MovingSlabPasting`, and
   `RealizedCutJoins`, chaining realized cut subdivisions into event-endpoint recuts and proving
   that calibrated event tails yield partition-independent signed homotopy classes.

8. **Relative Cut Descent & Marked Overlap Gluing**:
   Unifies `RelativeCutDescent`, `OrderedCutSigns`, `OrderedCutCylinder`, and `CutLiftTransport`,
   packaging global descent atlases over connected parameter spaces from both `MarkedOverlap`
   witnesses and ball-free ordered cut strips.

9. **Grand Master Unification of All 15 Leaves**:
   Bundles the four thematic pillars into `RelativeCutFamiliesAndMovingSlabsMaster` and establishes
   end-to-end cross-pillar unification theorems.
-/

@[expose] public noncomputable section

namespace ExoticS4.Lib.Movie.RelativeCutFamiliesAndMovingSlabsAssembly

open Set Filter Metric Function CategoryTheory TauCeti ExoticS4 ExoticS4.Movie
open ExoticS4.Movie.OrderedCutCylinder ExoticS4.Gl2.Tangle
open scoped Manifold ContDiff Topology NNReal

/-! ### Section 1: Actual Cut Bands, Framed Collar Fields & Transverse Cuts -/

section ActualCutBandsAndCollars

variable {X : ClosedSmooth4} {H : FramedLink → Type} {o : X.Orientation} {c : SurfaceData X}

/-- Helper: shifting a smooth scalar function by a constant leaves its manifold derivative
unchanged at every point of `X`. -/
private theorem mfderiv_sub_const_eq {height : X → ℝ}
    (hh : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ height) (t : ℝ) (x : X) :
    mfderiv (𝓡 4) 𝓘(ℝ, ℝ) (fun y => height y - t) x = mfderiv (𝓡 4) 𝓘(ℝ, ℝ) height x := by
  change mfderiv (𝓡 4) 𝓘(ℝ, ℝ) (height - fun _ => t) x = _
  rw [mfderiv_sub ((hh x).mdifferentiableAt (by simp)) mdifferentiableAt_const, mfderiv_const]
  exact sub_zero (mfderiv (𝓡 4) 𝓘(ℝ, ℝ) height x : E4 →L[ℝ] ℝ)

/-- Helper: shifting a smooth scalar function by a constant leaves its `mvfderiv` unchanged. -/
private theorem mvfderiv_sub_const_apply {height : X → ℝ} (t : ℝ) (x : X)
    (v : TangentSpace (𝓡 4) x) :
    mvfderiv (𝓡 4) (fun y => height y - t) x v = mvfderiv (𝓡 4) height x v :=
  congrArg (fun l : E4 →L[ℝ] ℝ => l v)
    (mvfderiv_sub_const (I := 𝓡 4) (g := height) (c := t) (x := x))

/-- Reflexivity of geometric isotopy for an actual filling `F`. -/
theorem filling_isotopic_refl (F : Filling H X o c) : F.Isotopic F := by
  have hfin : ∀ x : X, (Diffeotopy.refl (𝓡 4) ∞ X).final x = x := fun x =>
    (Diffeotopy.final_apply (Diffeotopy.refl (𝓡 4) ∞ X) x).trans
      (Diffeotopy.refl_apply (1, x))
  refine ⟨Diffeotopy.refl (𝓡 4) ∞ X, Equiv.refl _,
    ⟨∅, isCompact_empty, fun t x _ => Diffeotopy.refl_apply (t, x)⟩,
    fun _ => rfl,
    fun i => Eventually.of_forall fun y => (hfin (F.chart i y)).symm,
    ?_,
    Eventually.of_forall fun x => congrArg F.surface.f (hfin x)⟩
  ext x
  simp only [mem_image]
  exact ⟨fun hx => ⟨x, hx, hfin x⟩, fun ⟨y, hy, hyx⟩ => (hfin y ▸ hyx) ▸ hy⟩

/-- Packaged regular cut band for an actual filling, bundling the isotopic moved filling,
regular continuation, closed regular band, ball avoidance, and both ambient and continued-sheet
unit-speed `RegularSlabFlow`s (F l.692–709). -/
structure ActualCutBandPackage (F : Filling H X o c) (height : X → ℝ) (a : ℝ) (r : ℝ) where
  /-- The isotopically moved filling clearing the reference fiber. -/
  moved : Filling H X o c
  /-- Isotopy relating the original and moved fillings. -/
  isotopic : F.Isotopic moved
  /-- Regular continuation of the moved framed surface across its input balls. -/
  continuation : RegularContinuation moved.surface (⋃ i, moved.chart i '' ball (0 : E4) 1)
  /-- Center level of the regular band, within `ball a r`. -/
  center : ℝ
  /-- Proximity of the band center to the reference level `a`. -/
  center_mem : center ∈ ball a r
  /-- Positive half-width of the regular band. -/
  radius : ℝ
  /-- Strict positivity of the band half-width. -/
  radius_pos : 0 < radius
  /-- Every level in the closed band avoids all closed input balls of `moved`. -/
  avoids_inputs : ∀ t ∈ Icc (center - radius) (center + radius),
    t ∉ height '' closedInputRegion moved
  /-- Ambient unit-speed regular slab flow on the closed band. -/
  ambientFlow : RegularSlabFlow (𝓡 4) height (center - radius) (center + radius)
  /-- Intrinsic unit-speed regular slab flow on the continued two-manifold. -/
  sheetFlow : letI := continuation.chartedSpace
    letI := continuation.isManifold
    RegularSlabFlow 𝓘(ℝ, Fin 2 → ℝ) (fun x : continuation.sheet.carrier => height x)
      (center - radius) (center + radius)

/-- Construct an `ActualCutBandPackage` near any regular ambient reference level `a`
(F l.692–709). -/
theorem exists_actualCutBandPackage (F : Filling H X o c) (height : X → ℝ)
    (hh : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ height)
    (a : ℝ) (ha : IsRegularValue (𝓡 4) 𝓘(ℝ, ℝ) height a) {r : ℝ} (hr : 0 < r) :
    Nonempty (ActualCutBandPackage F height a r) := by
  obtain ⟨G, hFG, C, b, hb, ε, hε, hAvoid, ⟨hAmb⟩, ⟨hSheet⟩⟩ :=
    exists_isotopic_regularSlabFlows F height hh a ha hr
  exact ⟨⟨G, hFG, C, b, hb, ε, hε, hAvoid, hAmb, hSheet⟩⟩

/-- In an `ActualCutBandPackage`, the closed band preimage is disjoint from every open input ball
(F l.692–709). -/
theorem ActualCutBandPackage.disjoint_holes {F : Filling H X o c} {height : X → ℝ} {a r : ℝ}
    (pkg : ActualCutBandPackage F height a r) :
    Disjoint (height ⁻¹' Icc (pkg.center - pkg.radius) (pkg.center + pkg.radius))
      (⋃ i, pkg.moved.chart i '' ball (0 : E4) 1) :=
  disjoint_preimage_holes_of_avoids pkg.moved height pkg.avoids_inputs

/-- In an `ActualCutBandPackage`, the saturated sheet band on the regular continuation is compact
(F l.692–709). -/
theorem ActualCutBandPackage.isCompact_sheetBand {F : Filling H X o c} {height : X → ℝ} {a r : ℝ}
    (pkg : ActualCutBandPackage F height a r) (hh : Continuous height) :
    IsCompact ((fun x : pkg.continuation.sheet.carrier => height x) ⁻¹'
      Icc (pkg.center - pkg.radius) (pkg.center + pkg.radius)) :=
  pkg.continuation.isCompact_normalBand height hh pkg.moved.isFramedSurface isClosed_Icc
    pkg.disjoint_holes

/-- General codimension regular cut neighborhood package for an `N`-valued normal map
(codimension 1 cuts `N = ℝ` or codimension 2 common surfaces `N = E2`, F l.698–713). -/
structure ActualCutNeighborhoodPackage {N : Type} [NormedAddCommGroup N] [NormedSpace ℝ N]
    (F : Filling H X o c) (normal : X → N) (U : Set N) where
  /-- The isotopically moved filling. -/
  moved : Filling H X o c
  /-- Isotopy from `F` to `moved`. -/
  isotopic : F.Isotopic moved
  /-- Regular continuation of the moved framed surface. -/
  continuation : RegularContinuation moved.surface (⋃ i, moved.chart i '' ball (0 : E4) 1)
  /-- Center value in the prescribed open target set `U`. -/
  center : N
  /-- Membership of the center in `U`. -/
  center_mem : center ∈ U
  /-- Positive radius of the closed regular ball around `center`. -/
  radius : ℝ
  /-- Strict positivity of `radius`. -/
  radius_pos : 0 < radius
  /-- Every value in `closedBall center radius` is ambiently regular, sheet-regular, and
  avoids all closed input balls of `moved`. -/
  regular_in_ball : letI := continuation.chartedSpace
    ∀ t ∈ closedBall center radius,
      IsRegularValue (𝓡 4) 𝓘(ℝ, N) normal t ∧
      IsRegularValue 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ, N) (fun x : continuation.sheet.carrier => normal x) t ∧
      t ∉ normal '' closedInputRegion moved

/-- Construct an `ActualCutNeighborhoodPackage` by moving the filling off any regular ambient
fiber (F l.698–713). -/
theorem exists_actualCutNeighborhoodPackage {N : Type} [NormedAddCommGroup N] [NormedSpace ℝ N]
    [FiniteDimensional ℝ N] [Nontrivial N]
    (F : Filling H X o c) (normal : X → N) (hn : ContMDiff (𝓡 4) 𝓘(ℝ, N) ∞ normal)
    (a : N) (ha : IsRegularValue (𝓡 4) 𝓘(ℝ, N) normal a) {r : ℝ} (hr : 0 < r) :
    Nonempty (ActualCutNeighborhoodPackage F normal (ball a r)) := by
  obtain ⟨G, hFG, C, b, hb, ε, hε, hreg⟩ :=
    exists_isotopic_regularCutNeighborhood F normal hn a ha hr
  exact ⟨⟨G, hFG, C, b, hb, ε, hε, hreg⟩⟩

/-- Construct a fixed-filling `ActualCutNeighborhoodPackage` when the input balls are already
clear of the regular ambient value `a` (F l.698–713). -/
theorem exists_actualCutNeighborhoodPackage_of_clear {N : Type} [NormedAddCommGroup N]
    [NormedSpace ℝ N] [FiniteDimensional ℝ N]
    (F : Filling H X o c) (normal : X → N) (hn : ContMDiff (𝓡 4) 𝓘(ℝ, N) ∞ normal)
    {a : N} (ha : IsRegularValue (𝓡 4) 𝓘(ℝ, N) normal a)
    (hclear : a ∉ normal '' closedInputRegion F) {U : Set N} (hU : IsOpen U) (haU : a ∈ U) :
    ∃ pkg : ActualCutNeighborhoodPackage F normal U, pkg.moved = F := by
  obtain ⟨C, b, hb, ε, hε, hreg⟩ :=
    exists_regularCutNeighborhood_of_clear F normal hn ha hclear hU haU
  exact ⟨⟨F, filling_isotopic_refl F, C, b, hb, ε, hε, hreg⟩, rfl⟩

/-- At every level `t` in the closed regular ball of a scalar `ActualCutNeighborhoodPackage`,
the moved filling is jointly transverse to `height` (F l.692–713). -/
theorem ActualCutNeighborhoodPackage.transverseLevel_at {F : Filling H X o c} {height : X → ℝ}
    {U : Set ℝ} (pkg : ActualCutNeighborhoodPackage F height U)
    (hh : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ height)
    {t : ℝ} (ht : t ∈ closedBall pkg.center pkg.radius) :
    TransverseLevel pkg.moved.surface height t := by
  intro x hx hxt
  let := pkg.continuation.chartedSpace
  let y : pkg.continuation.sheet.carrier :=
    ⟨x, pkg.continuation.cover hx, pkg.moved.isFramedSurface.f_eq_zero x hx⟩
  have hreg := (pkg.regular_in_ball t ht).2.1.isRegularPoint (show height y = t from hxt)
  exact (pkg.continuation.isRegularPoint_normal_iff height hh y).mp hreg

/-- At every level `t` in the closed regular ball of a scalar `ActualCutNeighborhoodPackage`,
every closed input ball of `pkg.moved` is disjoint from `height ⁻¹' {t}` (F l.692–701). -/
theorem ActualCutNeighborhoodPackage.balls_clear_at {F : Filling H X o c} {height : X → ℝ}
    {U : Set ℝ} (pkg : ActualCutNeighborhoodPackage F height U)
    {t : ℝ} (ht : t ∈ closedBall pkg.center pkg.radius) (i : Fin pkg.moved.n) :
    Disjoint (pkg.moved.chart i '' closedBall (0 : E4) 1) (height ⁻¹' {t}) := by
  refine Set.disjoint_left.mpr fun x hx hxt => ?_
  exact (pkg.regular_in_ball t ht).2.2 ⟨x, mem_iUnion.mpr ⟨i, hx⟩, hxt⟩

/-- Construct a genuine `Cut X` at any nonempty level `t` in the closed regular ball of a scalar
`ActualCutNeighborhoodPackage` (F l.254–266, 692–701). -/
def ActualCutNeighborhoodPackage.cutAt {F : Filling H X o c} {height : X → ℝ} {U : Set ℝ}
    (pkg : ActualCutNeighborhoodPackage F height U)
    (hh : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ height)
    {t : ℝ} (ht : t ∈ closedBall pkg.center pkg.radius)
    (hne : ∃ x, height x = t) : Cut X where
  f x := height x - t
  smooth := hh.sub contMDiff_const
  regular x hx := by
    rw [mfderiv_sub_const_eq hh t x]
    exact (pkg.regular_in_ball t ht).1.mfderiv_ne_zero (sub_eq_zero.mp hx)
  nonempty := let ⟨x, hx⟩ := hne; ⟨x, sub_eq_zero.mpr hx⟩

/-- **Cross-leaf (`ActualCutBands` × `CutLiftTransport`)**: every nonempty level `t` in the closed
regular ball of a scalar `ActualCutNeighborhoodPackage` yields a cut to which `pkg.moved` is
`TransverseAt`, simultaneously clearing all closed balls and achieving joint submersion
(F l.692–701). -/
theorem ActualCutNeighborhoodPackage.transverseAt_cutAt {F : Filling H X o c} {height : X → ℝ}
    {U : Set ℝ} (pkg : ActualCutNeighborhoodPackage F height U)
    (hh : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ height)
    {t : ℝ} (ht : t ∈ closedBall pkg.center pkg.radius)
    (hne : ∃ x, height x = t) :
    pkg.moved.TransverseAt (pkg.cutAt hh ht hne) where
  balls_clear i := by
    refine Set.disjoint_left.mpr fun x hx hxf => ?_
    exact Set.disjoint_left.mp (pkg.balls_clear_at ht i) hx (sub_eq_zero.mp hxf)
  sheet_transverse x hx hxf := by
    change Function.Surjective ((mfderiv (𝓡 4) 𝓘(ℝ, E2) pkg.moved.surface.f x).prod
      (mfderiv (𝓡 4) 𝓘(ℝ, ℝ) (fun y => height y - t) x))
    rw [mfderiv_sub_const_eq hh t x]
    exact pkg.transverseLevel_at hh ht x hx (sub_eq_zero.mp hxf)

/-- Every level `t` in the closed regular ball of a codimension-2 `ActualCutNeighborhoodPackage`
defines a transverse common surface with finitely many intersection points on `pkg.moved`
(F l.711–713). -/
theorem ActualCutNeighborhoodPackage.transverseCommonSurface_at {F : Filling H X o c}
    {normal : X → E2} {U : Set E2} (pkg : ActualCutNeighborhoodPackage F normal U)
    (hn : ContMDiff (𝓡 4) 𝓘(ℝ, E2) ∞ normal)
    {t : E2} (ht : t ∈ closedBall pkg.center pkg.radius) :
    (∀ x ∈ pkg.moved.surface.carrier, normal x = t →
      TransverseCommonSurface pkg.moved.surface (fun y => normal y - t) x) ∧
    {x | x ∈ pkg.moved.surface.carrier ∧ normal x = t}.Finite := by
  let := pkg.continuation.chartedSpace
  have hn' : ContMDiff (𝓡 4) 𝓘(ℝ, E2) ∞ (fun y => normal y - t) := hn.sub contMDiff_const
  have htr : ∀ x ∈ pkg.moved.surface.carrier, normal x = t →
      TransverseCommonSurface pkg.moved.surface (fun y => normal y - t) x := by
    intro x hx hxt
    let y : pkg.continuation.sheet.carrier :=
      ⟨x, pkg.continuation.cover hx, pkg.moved.isFramedSurface.f_eq_zero x hx⟩
    have hj := (pkg.continuation.isRegularPoint_normal_iff normal hn y).mp
      ((pkg.regular_in_ball t ht).2.1.isRegularPoint hxt)
    have hd : mfderiv (𝓡 4) 𝓘(ℝ, E2) (fun z => normal z - t) x =
        mfderiv (𝓡 4) 𝓘(ℝ, E2) normal x := by
      change mfderiv (𝓡 4) 𝓘(ℝ, E2) (normal - fun _ => t) x = _
      rw [mfderiv_sub ((hn x).mdifferentiableAt (by simp)) mdifferentiableAt_const, mfderiv_const]
      exact sub_zero (mfderiv (𝓡 4) 𝓘(ℝ, E2) normal x : E4 →L[ℝ] E2)
    rw [TransverseCommonSurface, mfderiv_prodMk
      ((pkg.moved.isFramedSurface.contMDiffAt hx).mdifferentiableAt (by simp))
      ((hn' x).mdifferentiableAt (by simp)), hd]
    exact hj
  refine ⟨htr, ?_⟩
  simpa only [sub_eq_zero] using finite_filling_commonSurface pkg.moved (fun y => normal y - t)
    hn' (fun x hx hxt => htr x hx (sub_eq_zero.mp hxt))

/-- Packaged transverse common-surface realization for an actual filling (F l.711–713). -/
structure TransverseCommonSurfacePackage (F : Filling H X o c) (normal : X → E2)
    (a : E2) (r : ℝ) where
  /-- Isotopically moved filling. -/
  moved : Filling H X o c
  /-- Isotopy from `F` to `moved`. -/
  isotopic : F.Isotopic moved
  /-- Nearby regular common-surface parameter. -/
  level : E2
  /-- Proximity to `a`. -/
  level_mem : level ∈ ball a r
  /-- Ambient regularity of `normal` at `level`. -/
  ambient_regular : IsRegularValue (𝓡 4) 𝓘(ℝ, E2) normal level
  /-- Transverse intersection of `moved.surface` with `normal ⁻¹' {level}`. -/
  transverse : ∀ x ∈ moved.surface.carrier, normal x = level →
    TransverseCommonSurface moved.surface (fun y => normal y - level) x
  /-- Finiteness of the common-surface intersection points. -/
  finite_inter : {x | x ∈ moved.surface.carrier ∧ normal x = level}.Finite
  /-- Disjointness of the common surface from all closed input balls. -/
  avoids_inputs : level ∉ normal '' closedInputRegion moved

/-- Construct a `TransverseCommonSurfacePackage` near any regular ambient common-surface value
(F l.711–713). -/
theorem exists_transverseCommonSurfacePackage (F : Filling H X o c) (normal : X → E2)
    (hn : ContMDiff (𝓡 4) 𝓘(ℝ, E2) ∞ normal)
    (a : E2) (ha : IsRegularValue (𝓡 4) 𝓘(ℝ, E2) normal a) {r : ℝ} (hr : 0 < r) :
    Nonempty (TransverseCommonSurfacePackage F normal a r) := by
  obtain ⟨G, hFG, b, hb, hreg, ht, hfin, havoid⟩ :=
    exists_isotopic_transverseCommonSurface F normal hn a ha hr
  exact ⟨⟨G, hFG, b, hb, hreg, ht, hfin, havoid⟩⟩

/-- Global ambient descending collar vector field preserving the complete defining differential
of a framed surface near its zero cut (F l.692–713). -/
structure FramedCutCollarPackage (S : SurfaceData X) (height : X → ℝ) where
  /-- Global smooth tangent vector field on `X`. -/
  field : (x : X) → TangentSpace (𝓡 4) x
  /-- Smoothness of the tangent vector field as a section of the tangent bundle. -/
  smooth : ContMDiff (𝓡 4) (𝓡 4).tangent ∞
    (fun x => (⟨x, field x⟩ : TangentBundle (𝓡 4) X))
  /-- Nonpositive height derivative everywhere on `X`. -/
  nonpos : ∀ x, mvfderiv (𝓡 4) height x (field x) ≤ 0
  /-- Open neighborhood of the entire zero cutting face. -/
  faceNbhd : Set X
  /-- Openness of `faceNbhd`. -/
  isOpen_faceNbhd : IsOpen faceNbhd
  /-- `faceNbhd` contains `height ⁻¹' {0}`. -/
  face_subset : height ⁻¹' {0} ⊆ faceNbhd
  /-- Unit negative height speed on `faceNbhd`. -/
  unit_speed : ∀ x ∈ faceNbhd, mvfderiv (𝓡 4) height x (field x) = -1
  /-- Open neighborhood of the cut sheet `S.carrier ∩ height ⁻¹' {0}`. -/
  sheetNbhd : Set X
  /-- Openness of `sheetNbhd`. -/
  isOpen_sheetNbhd : IsOpen sheetNbhd
  /-- `sheetNbhd` contains `S.carrier ∩ height ⁻¹' {0}`. -/
  sheet_subset : S.carrier ∩ height ⁻¹' {0} ⊆ sheetNbhd
  /-- Smoothness of `S.f` on `sheetNbhd`. -/
  smooth_framing : ContMDiffOn (𝓡 4) 𝓘(ℝ, E2) ∞ S.f sheetNbhd
  /-- Preservation of the full defining differential `mvfderiv S.f` on `sheetNbhd`. -/
  preserves_framing : ∀ x ∈ sheetNbhd, mvfderiv (𝓡 4) S.f x (field x) = 0

/-- Construct a `FramedCutCollarPackage` from ambient zero-level regularity and joint
transversality on `S.carrier ∩ height ⁻¹' {0}` (F l.692–713). -/
theorem exists_framedCutCollarPackage (S : SurfaceData X) {hole : Set X}
    (hS : IsFramedSurface S hole) {height : X → ℝ}
    (hh : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ height)
    (hreg : IsRegularValue (𝓡 4) 𝓘(ℝ, ℝ) height 0)
    (ht : TransverseLevel S height 0) :
    Nonempty (FramedCutCollarPackage S height) := by
  obtain ⟨s, hs, hnonpos, ⟨V, hV, hKV, hunit⟩, ⟨W, hW, hSW, hsf, hpres⟩⟩ :=
    exists_framedCutField S hS hh hreg ht
  exact ⟨⟨s, hs, hnonpos, V, hV, hKV, hunit, W, hW, hSW, hsf, hpres⟩⟩

/-- **Cross-leaf (`CutCollarField` × `CutLiftTransport`)**: any filling `F` that is
`TransverseAt cut` automatically admits a global `FramedCutCollarPackage` for `F.surface`
and `cut.f` (F l.692–713). -/
theorem exists_framedCutCollarPackage_of_transverseAt (F : Filling H X o c) {cut : Cut X}
    (h : F.TransverseAt cut) :
    Nonempty (FramedCutCollarPackage F.surface cut.f) :=
  exists_framedCutCollarPackage F.surface F.isFramedSurface cut.smooth cut.isRegularValue
    h.sheet_transverse

/-- **Cross-leaf (`ActualCutBands` × `CutCollarField`)**: every level `t` in the closed regular
ball of a scalar `ActualCutNeighborhoodPackage` admits a `FramedCutCollarPackage` for the
recentered height `fun x => height x - t` (F l.692–713). -/
theorem ActualCutNeighborhoodPackage.exists_framedCutCollarPackage_at {F : Filling H X o c}
    {height : X → ℝ} {U : Set ℝ} (pkg : ActualCutNeighborhoodPackage F height U)
    (hh : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ height)
    {t : ℝ} (ht : t ∈ closedBall pkg.center pkg.radius) :
    Nonempty (FramedCutCollarPackage pkg.moved.surface (fun x => height x - t)) := by
  refine exists_framedCutCollarPackage pkg.moved.surface pkg.moved.isFramedSurface
    (hh.sub contMDiff_const) ?_ ?_
  · refine isRegularValue_iff.mpr fun x hx => isRegularPoint_iff.mpr ?_
    rw [mfderiv_sub_const_eq hh t x]
    exact isRegularPoint_iff.mp ((pkg.regular_in_ball t ht).1.isRegularPoint (sub_eq_zero.mp hx))
  · intro x hx hxt
    rw [mfderiv_sub_const_eq hh t x]
    exact pkg.transverseLevel_at hh ht x hx (sub_eq_zero.mp hxt)

/-- On the intersection `faceNbhd ∩ sheetNbhd`, a `FramedCutCollarPackage` simultaneously has
unit negative height derivative and zero framing derivative (F l.692–713). -/
theorem FramedCutCollarPackage.joint_eq_on_inter {S : SurfaceData X} {height : X → ℝ}
    (pkg : FramedCutCollarPackage S height) {x : X}
    (hx : x ∈ pkg.faceNbhd ∩ pkg.sheetNbhd) :
    mvfderiv (𝓡 4) height x (pkg.field x) = -1 ∧
      mvfderiv (𝓡 4) S.f x (pkg.field x) = 0 :=
  ⟨pkg.unit_speed x hx.1, pkg.preserves_framing x hx.2⟩

/-- In particular, at every point of the actual cut sheet `S.carrier ∩ height ⁻¹' {0}`, the collar
field has unit negative height speed and preserves the defining differential (F l.692–713). -/
theorem FramedCutCollarPackage.joint_eq_on_cutSheet {S : SurfaceData X} {height : X → ℝ}
    (pkg : FramedCutCollarPackage S height) {x : X} (hxS : x ∈ S.carrier) (hxh : height x = 0) :
    mvfderiv (𝓡 4) height x (pkg.field x) = -1 ∧
      mvfderiv (𝓡 4) S.f x (pkg.field x) = 0 :=
  pkg.joint_eq_on_inter ⟨pkg.face_subset hxh, pkg.sheet_subset ⟨hxS, hxh⟩⟩

/-- Packaged compatible collar field for two arbitrary closed regions `A` (joint regular) and
`B` (ambiently regular) (F l.692–713). -/
structure CompatibleCutFieldPackage (f : X → E2) (height : X → ℝ) (A B : Set X) where
  /-- Global smooth tangent vector field. -/
  field : (x : X) → TangentSpace (𝓡 4) x
  /-- Smoothness of `field`. -/
  smooth : ContMDiff (𝓡 4) (𝓡 4).tangent ∞
    (fun x => (⟨x, field x⟩ : TangentBundle (𝓡 4) X))
  /-- Everywhere nonpositive height derivative. -/
  nonpos : ∀ x, mvfderiv (𝓡 4) height x (field x) ≤ 0
  /-- Unit negative height derivative on `B`. -/
  unit_on_B : ∀ x ∈ B, mvfderiv (𝓡 4) height x (field x) = -1
  /-- Zero framing derivative on `A`. -/
  zero_on_A : ∀ x ∈ A, mvfderiv (𝓡 4) f x (field x) = 0

/-- Construct a `CompatibleCutFieldPackage` on closed regions `A, B` (F l.692–713). -/
theorem exists_compatibleCutFieldPackage {f : X → E2} {height : X → ℝ} {A B U : Set X}
    (hA : IsClosed A) (hB : IsClosed B) (hU : IsOpen U) (hAU : A ⊆ U)
    (hf : ContMDiffOn (𝓡 4) 𝓘(ℝ, E2) ∞ f U) (hh : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ height)
    (hBreg : ∀ x ∈ B, IsRegularPoint (𝓡 4) 𝓘(ℝ, ℝ) height x)
    (hAreg : ∀ x ∈ A, Function.Surjective ((mfderiv (𝓡 4) 𝓘(ℝ, E2) f x).prod
      (mfderiv (𝓡 4) 𝓘(ℝ, ℝ) height x))) :
    Nonempty (CompatibleCutFieldPackage f height A B) := by
  obtain ⟨s, hs, hnonpos, hB', hA'⟩ :=
    exists_compatibleCutField hA hB hU hAU hf hh hBreg hAreg
  exact ⟨⟨s, hs, hnonpos, hB', hA'⟩⟩

/-- Monotonicity of a `CompatibleCutFieldPackage` under shrinking the two closed regions `A` and
`B`. -/
def CompatibleCutFieldPackage.mono {f : X → E2} {height : X → ℝ} {A A' B B' : Set X}
    (pkg : CompatibleCutFieldPackage f height A B) (hA : A' ⊆ A) (hB : B' ⊆ B) :
    CompatibleCutFieldPackage f height A' B' where
  field := pkg.field
  smooth := pkg.smooth
  nonpos := pkg.nonpos
  unit_on_B x hx := pkg.unit_on_B x (hB hx)
  zero_on_A x hx := pkg.zero_on_A x (hA hx)

/-- Shifting `height` by a constant preserves a `CompatibleCutFieldPackage` verbatim. -/
def CompatibleCutFieldPackage.shiftHeight {f : X → E2} {height : X → ℝ} {A B : Set X}
    (pkg : CompatibleCutFieldPackage f height A B) (t : ℝ) :
    CompatibleCutFieldPackage f (fun x => height x - t) A B where
  field := pkg.field
  smooth := pkg.smooth
  nonpos x := by rw [mvfderiv_sub_const_apply t]; exact pkg.nonpos x
  unit_on_B x hx := by rw [mvfderiv_sub_const_apply t]; exact pkg.unit_on_B x hx
  zero_on_A := pkg.zero_on_A

end ActualCutBandsAndCollars

/-! ### Section 2: Relative Morse Realizations & Protected Cut Clearing -/

section RelativeMorseAndProtectedClearing

section RelativeMorse

variable {E H M V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless] [IsManifold I ∞ M] [T2Space M]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [CompleteSpace V]

/-- Packaged relative Morse perturbation on a compact portion `A` of a smooth embedded manifold
(F l.587–598, 698–713). -/
structure RelativeEmbeddedMorsePackage (e : C^∞⟮I, M; 𝓘(ℝ, V), V⟯)
    (height : V →L[ℝ] ℝ) (A : Set M) (U : Set V) where
  /-- Ambient smooth diffeotopy realizing the height perturbation. -/
  motion : Diffeotopy 𝓘(ℝ, V) ∞ V
  /-- Compact support of `motion`. -/
  support : Set V
  /-- Compactness of `support`. -/
  isCompact_support : IsCompact support
  /-- Pointwise fixity outside `support`. -/
  fixed_outside_support : ∀ t, ∀ x ∉ support, motion (t, x) = x
  /-- Pointwise fixity outside the perturbation window `U`. -/
  fixed_outside_window : ∀ t, ∀ x ∉ U, motion (t, x) = x
  /-- Transported map remains a smooth embedding. -/
  isSmoothEmbedding : Manifold.IsSmoothEmbedding I 𝓘(ℝ, V) ∞ (fun x => motion.final (e x))
  /-- Morse nondegeneracy of the transported height on `A`. -/
  isMorseOn : IsMorseOn I (fun x => height (motion.final (e x))) A

/-- Construct a `RelativeEmbeddedMorsePackage` from protected Morse nondegeneracy on
`A \ e ⁻¹' U` (F l.587–598). -/
theorem exists_relativeEmbeddedMorsePackage (e : C^∞⟮I, M; 𝓘(ℝ, V), V⟯)
    (he : Manifold.IsSmoothEmbedding I 𝓘(ℝ, V) ∞ e) (height : V →L[ℝ] ℝ) (v : V)
    (hv : height v = 1) {A : Set M} (hA : IsCompact A) {U : Set V} (hU : IsOpen U)
    (hfC : IsMorseOn I (fun x => height (e x)) (A \ e ⁻¹' U)) :
    Nonempty (RelativeEmbeddedMorsePackage e height A U) := by
  obtain ⟨Φ, K, hK, hout, hfix, hemb, hm⟩ :=
    exists_relativeEmbeddedMorseOn e he height v hv hA hU hfC
  exact ⟨⟨Φ, K, hK, hout, hfix, hemb, hm⟩⟩

omit [FiniteDimensional ℝ E] [T2Space M] [FiniteDimensional ℝ V] [CompleteSpace V] in
/-- On a compact piece `A`, a `RelativeEmbeddedMorsePackage` has only finitely many critical
points in `A` (F l.587–598). -/
theorem RelativeEmbeddedMorsePackage.finite_criticalPoints
    {e : C^∞⟮I, M; 𝓘(ℝ, V), V⟯} {height : V →L[ℝ] ℝ} {A : Set M} {U : Set V}
    (pkg : RelativeEmbeddedMorsePackage e height A U) (hA : IsCompact A) :
    (criticalPoints I (fun x => height (pkg.motion.final (e x))) ∩ A).Finite :=
  finite_criticalPoints_inter_of_isMorseOn
    (height.contDiff.contMDiff.comp (pkg.motion.final.contMDiff.comp e.contMDiff))
    hA pkg.isMorseOn

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M] [FiniteDimensional ℝ V]
  [CompleteSpace V] in
/-- Any smooth function agreeing with the perturbed height of a `RelativeEmbeddedMorsePackage`
on germs at every point of `A` is also Morse on `A` (F l.596–598). -/
theorem RelativeEmbeddedMorsePackage.isMorseOn_of_eventuallyEq_target
    {e : C^∞⟮I, M; 𝓘(ℝ, V), V⟯} {height : V →L[ℝ] ℝ} {A : Set M} {U : Set V}
    (pkg : RelativeEmbeddedMorsePackage e height A U) {g : M → ℝ}
    (hg : ContMDiff I 𝓘(ℝ) ∞ g)
    (heq : ∀ x ∈ A, g =ᶠ[𝓝 x] fun y => height (pkg.motion.final (e y))) :
    IsMorseOn I g A :=
  isMorseOn_of_eventuallyEq pkg.isMorseOn hg heq

end RelativeMorse

/-- Packaged relative framed Morse perturbation on the compact original portion `D.portion` of
a `RegularContinuation` in `E4` (F l.587–598, 698–713). -/
structure RelativeFramedMorsePackage {S₄ : SurfaceData E4} {holes : Set E4}
    (D : RegularContinuation S₄ holes) (height : E4 →L[ℝ] ℝ) (U : Set E4) where
  /-- Ambient smooth diffeotopy in `E4`. -/
  motion : Diffeotopy (𝓡 4) ∞ E4
  /-- Compact support of `motion`. -/
  support : Set E4
  /-- Compactness of `support`. -/
  isCompact_support : IsCompact support
  /-- Pointwise fixity outside `support`. -/
  fixed_outside_support : ∀ t, ∀ x ∉ support, motion (t, x) = x
  /-- Pointwise fixity outside the open window `U`. -/
  fixed_outside_window : ∀ t, ∀ x ∉ U, motion (t, x) = x
  /-- Transported surface remains a framed surface with moved holes. -/
  isFramedSurface : IsFramedSurface (S₄.map motion.final.toEquiv) (motion.final '' holes)
  /-- Transported height is Morse on `D.portion` in the continued manifold structure. -/
  isMorseOn : letI := D.chartedSpace
    IsMorseOn 𝓘(ℝ, Fin 2 → ℝ) (fun x : D.sheet.carrier => height (motion.final x.val)) D.portion
  /-- Finiteness of critical points on `D.portion`. -/
  finite_criticalPoints : letI := D.chartedSpace
    (criticalPoints 𝓘(ℝ, Fin 2 → ℝ)
      (fun x : D.sheet.carrier => height (motion.final x.val)) ∩ D.portion).Finite
  /-- Full defining-equation transport on `E4`. -/
  defining_transport : ∀ x, (S₄.map motion.final.toEquiv).f (motion.final x) = S₄.f x
  /-- Defining function is pointwise unchanged outside `U`. -/
  defining_fixed_outside : ∀ x ∉ U, (S₄.map motion.final.toEquiv).f x = S₄.f x

/-- Construct a `RelativeFramedMorsePackage` from protected Morse nondegeneracy on
`D.portion \ Subtype.val ⁻¹' U` (F l.587–598, 698–713). -/
theorem exists_relativeFramedMorsePackage {S₄ : SurfaceData E4} {holes : Set E4}
    (D : RegularContinuation S₄ holes) (hcompact : IsCompact S₄.carrier)
    (height : E4 →L[ℝ] ℝ) (v : E4) (hv : height v = 1) {U : Set E4} (hU : IsOpen U)
    (hfC : letI := D.chartedSpace
      IsMorseOn 𝓘(ℝ, Fin 2 → ℝ) (fun x : D.sheet.carrier => height x.val)
        (D.portion \ Subtype.val ⁻¹' U)) :
    Nonempty (RelativeFramedMorsePackage D height U) := by
  obtain ⟨Φ, K, hK, hout, hfix, hframed, hm, hfin, htr, hdef⟩ :=
    D.exists_relativeFramedMorseOn hcompact height v hv hU hfC
  exact ⟨⟨Φ, K, hK, hout, hfix, hframed, hm, hfin, htr, hdef⟩⟩

/-- The set of critical height values of a `RelativeFramedMorsePackage` on `D.portion`. -/
def RelativeFramedMorsePackage.criticalValues {S₄ : SurfaceData E4} {holes : Set E4}
    {D : RegularContinuation S₄ holes} {height : E4 →L[ℝ] ℝ} {U : Set E4}
    (pkg : RelativeFramedMorsePackage D height U) : Set ℝ :=
  letI := D.chartedSpace
  (fun x : D.sheet.carrier => height (pkg.motion.final x.val)) ''
    (criticalPoints 𝓘(ℝ, Fin 2 → ℝ)
      (fun x : D.sheet.carrier => height (pkg.motion.final x.val)) ∩ D.portion)

/-- The critical height values of a `RelativeFramedMorsePackage` on `D.portion` form a finite set
(F l.587–598). -/
theorem RelativeFramedMorsePackage.finite_criticalValues {S₄ : SurfaceData E4} {holes : Set E4}
    {D : RegularContinuation S₄ holes} {height : E4 →L[ℝ] ℝ} {U : Set E4}
    (pkg : RelativeFramedMorsePackage D height U) :
    pkg.criticalValues.Finite :=
  pkg.finite_criticalPoints.image _

/-- Every level `t` outside `pkg.criticalValues` is a regular point of the perturbed height at
every point of `D.portion` hitting level `t` (F l.587–598). -/
theorem RelativeFramedMorsePackage.isRegularPoint_of_notMem_criticalValues
    {S₄ : SurfaceData E4} {holes : Set E4} {D : RegularContinuation S₄ holes}
    {height : E4 →L[ℝ] ℝ} {U : Set E4} (pkg : RelativeFramedMorsePackage D height U)
    {t : ℝ} (ht : t ∉ pkg.criticalValues) :
    letI := D.chartedSpace
    ∀ x ∈ D.portion, height (pkg.motion.final x.val) = t →
      IsRegularPoint 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ, ℝ)
        (fun y : D.sheet.carrier => height (pkg.motion.final y.val)) x := by
  let := D.chartedSpace
  intro x hx hxt
  by_contra hnot
  have hcrit : x ∈ criticalPoints 𝓘(ℝ, Fin 2 → ℝ)
      (fun y : D.sheet.carrier => height (pkg.motion.final y.val)) :=
    mem_criticalPoints.mpr
      (not_not.mp fun hne => hnot (isRegularPoint_iff_mvfderiv_ne_zero.mpr hne))
  exact ht ⟨x, ⟨hcrit, hx⟩, hxt⟩

/-- Any nonempty open interval `(a, b)` contains a height level avoiding both `pkg.criticalValues`
and any prescribed finite set of forbidden levels (F l.587–598). -/
theorem RelativeFramedMorsePackage.exists_clear_level_in_Ioo
    {S₄ : SurfaceData E4} {holes : Set E4} {D : RegularContinuation S₄ holes}
    {height : E4 →L[ℝ] ℝ} {U : Set E4} (pkg : RelativeFramedMorsePackage D height U)
    {a b : ℝ} (hab : a < b) {forbidden : Set ℝ} (hforb : forbidden.Finite) :
    ∃ t ∈ Ioo a b, t ∉ pkg.criticalValues ∧ t ∉ forbidden := by
  have hinf : (Ioo a b).Infinite := Set.Ioo_infinite hab
  have hfin : (pkg.criticalValues ∪ forbidden).Finite := pkg.finite_criticalValues.union hforb
  obtain ⟨t, htIoo, htNot⟩ := (hinf.sdiff hfin).nonempty
  exact ⟨t, htIoo, fun hc => htNot (Or.inl hc), fun hf => htNot (Or.inr hf)⟩

/-- At the final time `t = 1`, `pkg.motion.final` fixes every point outside `support ∩ U`. -/
theorem RelativeFramedMorsePackage.final_fixed_outside_inter
    {S₄ : SurfaceData E4} {holes : Set E4} {D : RegularContinuation S₄ holes}
    {height : E4 →L[ℝ] ℝ} {U : Set E4} (pkg : RelativeFramedMorsePackage D height U)
    {x : E4} (hx : x ∉ pkg.support ∩ U) :
    pkg.motion.final x = x := by
  rw [Diffeotopy.final_apply]
  by_cases hK : x ∈ pkg.support
  · exact pkg.fixed_outside_window 1 x fun hU => hx ⟨hK, hU⟩
  · exact pkg.fixed_outside_support 1 x hK

section ProtectedClearing

variable {X : ClosedSmooth4} {H : FramedLink → Type} {o : X.Orientation} {c : SurfaceData X}

/-- Packaged protected-collar ball clearing and prescribed relative cut selection at level `a`
(F l.698–701). -/
structure PrescribedCutClearingPackage (F : Filling H X o c) (height cutoff : X → ℝ)
    (a : ℝ) (O : Set X) (r : ℝ) where
  /-- Ambient smooth diffeotopy supported in `O` clearing the closed input balls. -/
  motion : Diffeotopy (𝓡 4) ∞ X
  /-- Pointwise fixity outside `O` (in particular, across the protected collar). -/
  fixed_outside : ∀ t x, x ∉ O → motion (t, x) = x
  /-- Isotopy relating `F` and `move F motion`. -/
  isotopic : F.Isotopic (move F motion)
  /-- Regular continuation of the moved framed surface. -/
  continuation :
    RegularContinuation (move F motion).surface (⋃ i, (move F motion).chart i '' ball (0 : E4) 1)
  /-- Small relative shift parameter `u`. -/
  param : ℝ
  /-- Size bound `‖param‖ < r`. -/
  param_norm_lt : ‖param‖ < r
  /-- Ambient regularity of `height + cutoff * param` at `a`. -/
  ambient_regular : IsRegularValue (𝓡 4) 𝓘(ℝ, ℝ) (fun x => height x + cutoff x * param) a
  /-- Sheet regularity of `height - a + cutoff * param` at `0`. -/
  sheet_regular : letI := continuation.chartedSpace
    IsRegularValue 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ, ℝ)
      (fun x : continuation.sheet.carrier => height x - a + cutoff x * param) 0
  /-- Disjointness of the selected cut from every closed input ball of `move F motion`. -/
  balls_avoid : ∀ x ∈ closedInputRegion (move F motion), height x - a + cutoff x * param ≠ 0
  /-- Agreement of the perturbed height with `height` on `{x | cutoff x = 0}`. -/
  eqOn_protected : EqOn (fun x => height x + cutoff x * param) height {x | cutoff x = 0}

/-- Construct a `PrescribedCutClearingPackage` from protected joint transversality
(F l.698–701). -/
theorem exists_prescribedCutClearingPackage (F : Filling H X o c) (height cutoff : X → ℝ)
    (hh : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ height)
    (hc : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ cutoff) (hcut : ∀ x, 0 ≤ cutoff x)
    (a : ℝ) (ha : IsRegularValue (𝓡 4) 𝓘(ℝ, ℝ) height a)
    {O : Set X} (hO : IsOpen O) (hballs : closedInputRegion F ⊆ O)
    (hprotected : Disjoint (closure O) {x | cutoff x = 0})
    (ht : ∀ x ∈ F.surface.carrier, cutoff x = 0 → height x = a →
      Function.Surjective ((mfderiv (𝓡 4) 𝓘(ℝ, E2) F.surface.f x).prod
        (mfderiv (𝓡 4) 𝓘(ℝ, ℝ) height x)))
    {r : ℝ} (hr : 0 < r) :
    Nonempty (PrescribedCutClearingPackage F height cutoff a O r) := by
  obtain ⟨Φ, hfix, hiso, C, u, hu, hamb, hsheet, havoid, heq⟩ :=
    exists_prescribed_relativeCut_after_clearing F height cutoff hh hc hcut a ha hO hballs
      hprotected ht hr
  exact ⟨⟨Φ, hfix, hiso, C, u, hu, hamb, hsheet, havoid, heq⟩⟩

/-- Construct a `PrescribedCutClearingPackage` from a height-product germ on the protected collar
(F l.698–701). -/
theorem exists_prescribedCutClearingPackage_of_heightProduct
    (F : Filling H X o c) (height cutoff : X → ℝ)
    (hh : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ height)
    (hc : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ cutoff) (hcut : ∀ x, 0 ≤ cutoff x)
    (a : ℝ) (ha : IsRegularValue (𝓡 4) 𝓘(ℝ, ℝ) height a)
    {O : Set X} (hO : IsOpen O) (hballs : closedInputRegion F ⊆ O)
    (hprotected : Disjoint (closure O) {x | cutoff x = 0})
    (hproduct : ∀ x ∈ F.surface.carrier, cutoff x = 0 → height x = a →
      HasHeightProductGerm height F.surface.carrier F.surface.f x)
    {r : ℝ} (hr : 0 < r) :
    Nonempty (PrescribedCutClearingPackage F height cutoff a O r) := by
  obtain ⟨Φ, hfix, hiso, C, u, hu, hamb, hsheet, havoid, heq⟩ :=
    exists_prescribed_relativeCut_after_clearing_of_heightProduct F height cutoff hh hc hcut a ha
      hO hballs hprotected hproduct hr
  exact ⟨⟨Φ, hfix, hiso, C, u, hu, hamb, hsheet, havoid, heq⟩⟩

namespace PrescribedCutClearingPackage

variable {F : Filling H X o c} {height cutoff : X → ℝ} {a : ℝ} {O : Set X} {r : ℝ}
  (pkg : PrescribedCutClearingPackage F height cutoff a O r)

/-- The moved filling `move F pkg.motion`. -/
abbrev movedFilling : Filling H X o c := move F pkg.motion

/-- The selected relative cut height `x ↦ height x - a + cutoff x * param`. -/
def cutHeight (x : X) : ℝ := height x - a + cutoff x * pkg.param

/-- Smoothness of `pkg.cutHeight`. -/
theorem smooth_cutHeight (hh : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ height)
    (hc : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ cutoff) :
    ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ pkg.cutHeight :=
  (hh.sub contMDiff_const).add (hc.mul contMDiff_const)

/-- `pkg.cutHeight` agrees with the recentered reference height `height - a` on `{cutoff = 0}`. -/
theorem cutHeight_eqOn_protected :
    EqOn pkg.cutHeight (fun x => height x - a) {x | cutoff x = 0} := fun x hx => by
  simp only [cutHeight, show cutoff x = 0 from hx, zero_mul, add_zero]

/-- Ambient regularity of `pkg.cutHeight` at `0` (F l.698–701). -/
theorem ambient_regular_cutHeight (hh : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ height)
    (hc : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ cutoff) :
    IsRegularValue (𝓡 4) 𝓘(ℝ, ℝ) pkg.cutHeight 0 := by
  have heq : pkg.cutHeight = fun x => (height x + cutoff x * pkg.param) - a := by
    funext x; simp only [cutHeight]; ring
  rw [heq]
  have hsum : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ (fun x => height x + cutoff x * pkg.param) :=
    hh.add (hc.mul contMDiff_const)
  refine isRegularValue_iff.mpr fun x hx => isRegularPoint_iff.mpr ?_
  rw [mfderiv_sub_const_eq hsum a x]
  exact isRegularPoint_iff.mp (pkg.ambient_regular.isRegularPoint (sub_eq_zero.mp hx))

/-- **Cross-leaf (`ProtectedCutClearing` × `ActualCutBands`)**: the moved filling's surface is
jointly transverse to `pkg.cutHeight` at `0` (F l.692–701). -/
theorem transverseLevel_cutHeight (hh : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ height)
    (hc : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ cutoff) :
    TransverseLevel pkg.movedFilling.surface pkg.cutHeight 0 := by
  intro x hx hxz
  let := pkg.continuation.chartedSpace
  let y : pkg.continuation.sheet.carrier :=
    ⟨x, pkg.continuation.cover hx, pkg.movedFilling.isFramedSurface.f_eq_zero x hx⟩
  have hreg := pkg.sheet_regular.isRegularPoint (show pkg.cutHeight y = 0 from hxz)
  exact (pkg.continuation.isRegularPoint_normal_iff pkg.cutHeight
    (pkg.smooth_cutHeight hh hc) y).mp hreg

/-- Construct a genuine `Cut X` from `pkg.cutHeight` whenever its zero locus is nonempty
(F l.254–266, 698–701). -/
def toCut (hh : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ height)
    (hc : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ cutoff)
    (hne : ∃ x, pkg.cutHeight x = 0) : Cut X where
  f := pkg.cutHeight
  smooth := pkg.smooth_cutHeight hh hc
  regular _ hx := (pkg.ambient_regular_cutHeight hh hc).mfderiv_ne_zero hx
  nonempty := hne

/-- **Cross-leaf (`ProtectedCutClearing` × `ActualCutBands` × `CutLiftTransport`)**: the moved
filling is `TransverseAt (pkg.toCut ...)` (F l.692–701). -/
theorem transverseAt_toCut (hh : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ height)
    (hc : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ cutoff)
    (hne : ∃ x, pkg.cutHeight x = 0) :
    pkg.movedFilling.TransverseAt (pkg.toCut hh hc hne) where
  balls_clear i := Set.disjoint_left.mpr fun x hx hxz =>
    pkg.balls_avoid x (mem_iUnion.mpr ⟨i, hx⟩) hxz
  sheet_transverse := pkg.transverseLevel_cutHeight hh hc

/-- **Cross-leaf (`ProtectedCutClearing` × `ActualCutBands` × `CutCollarField`)**: the cleared
prescribed cut admits a global `FramedCutCollarPackage` preserving the defining differential of
the moved surface (F l.692–713). -/
theorem exists_framedCutCollarPackage (hh : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ height)
    (hc : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ cutoff) :
    Nonempty (FramedCutCollarPackage pkg.movedFilling.surface pkg.cutHeight) :=
  RelativeCutFamiliesAndMovingSlabsAssembly.exists_framedCutCollarPackage pkg.movedFilling.surface
    pkg.movedFilling.isFramedSurface (pkg.smooth_cutHeight hh hc)
    (pkg.ambient_regular_cutHeight hh hc) (pkg.transverseLevel_cutHeight hh hc)

/-- **Cross-leaf (`ProtectedCutClearing` × `CutLiftTransport`)**: transport any integral Thom lift
on `F.Exterior` through the clearing motion `pkg.motion` to `pkg.movedFilling.Exterior`
(F l.220–228, 698–701). -/
def transportLift {T : ThomModel}
    (L : FramedLift T (F.surface.pullback (Subtype.val : F.Exterior → X))) :
    FramedLift T
      (pkg.movedFilling.surface.pullback (Subtype.val : pkg.movedFilling.Exterior → X)) :=
  moveLift L pkg.motion

/-- **Cross-leaf (`ProtectedCutClearing` × `CutLiftTransport`)**: the ball-clearing motion has
signed isotopy coefficient `1` for any lasagna algebra `A` (F l.203–207, 698–701). -/
theorem signedIsotopy {k : Type} [CommRing k] (A : LasagnaAlgebra k)
    {F : Filling A.H X o c} (pkg : PrescribedCutClearingPackage F height cutoff a O r) :
    F.SignedIsotopy A.grade pkg.movedFilling 1 :=
  signedIsotopy_move A F pkg.motion

/-- **Cross-leaf (`ProtectedCutClearing` × `ActualCutBands`)**: after clearing the balls and
selecting `pkg.cutHeight`, any open neighborhood `U` of `0` contains a closed regular cut band
for `pkg.movedFilling` with the filling held fixed (F l.698–713). -/
theorem exists_regularCutNeighborhood (hh : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ height)
    (hc : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ cutoff) {U : Set ℝ} (hU : IsOpen U) (h0 : (0 : ℝ) ∈ U) :
    ∃ nbhd : ActualCutNeighborhoodPackage pkg.movedFilling pkg.cutHeight U,
      nbhd.moved = pkg.movedFilling :=
  exists_actualCutNeighborhoodPackage_of_clear pkg.movedFilling pkg.cutHeight
    (pkg.smooth_cutHeight hh hc) (pkg.ambient_regular_cutHeight hh hc)
    (fun ⟨x, hx, hxz⟩ => pkg.balls_avoid x hx hxz) hU h0

end PrescribedCutClearingPackage

/-- Packaged recentered relative cut selection from `ActualCutBands.exists_isotopic_relativeCut`
(F l.698–701). -/
structure IsotopicRelativeCutPackage (F : Filling H X o c) (height cutoff : X → ℝ)
    (a r η : ℝ) where
  /-- Isotopically moved filling. -/
  moved : Filling H X o c
  /-- Isotopy from `F` to `moved`. -/
  isotopic : F.Isotopic moved
  /-- Regular continuation of the moved surface. -/
  continuation : RegularContinuation moved.surface (⋃ i, moved.chart i '' ball (0 : E4) 1)
  /-- Recentered level near `a`. -/
  center : ℝ
  /-- Proximity of `center` to `a`. -/
  center_mem : center ∈ ball a r
  /-- Small relative shift parameter. -/
  param : ℝ
  /-- Size bound `‖param‖ < η`. -/
  param_norm_lt : ‖param‖ < η
  /-- Sheet regularity at `0` for `height - center + cutoff * param`. -/
  sheet_regular : letI := continuation.chartedSpace
    IsRegularValue 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ, ℝ)
      (fun x : continuation.sheet.carrier => height x - center + cutoff x * param) 0
  /-- Disjointness from all closed input balls. -/
  balls_avoid : ∀ x ∈ closedInputRegion moved, height x - center + cutoff x * param ≠ 0
  /-- Agreement with `height - center` on `{cutoff = 0}`. -/
  eqOn_protected :
    EqOn (fun x => height x - center + cutoff x * param) (fun x => height x - center)
      {x | cutoff x = 0}

/-- Construct an `IsotopicRelativeCutPackage` near any regular ambient reference level
(F l.698–701). -/
theorem exists_isotopicRelativeCutPackage (F : Filling H X o c) (height cutoff : X → ℝ)
    (hh : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ height)
    (hc : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ cutoff) (hnonneg : ∀ x, 0 ≤ cutoff x)
    (a : ℝ) (ha : IsRegularValue (𝓡 4) 𝓘(ℝ, ℝ) height a)
    {r η : ℝ} (hr : 0 < r) (hη : 0 < η) :
    Nonempty (IsotopicRelativeCutPackage F height cutoff a r η) := by
  obtain ⟨G, hFG, C, b, hb, u, hu, hreg, havoid, heq⟩ :=
    exists_isotopic_relativeCut F height cutoff hh hc hnonneg a ha hr hη
  exact ⟨⟨G, hFG, C, b, hb, u, hu, hreg, havoid, heq⟩⟩

end ProtectedClearing

end RelativeMorseAndProtectedClearing

/-! ### Section 3: Integral Thom Lift Transport & Relative Homotopy Calculus -/

section ThomLiftTransportCalculus

section HomotopyAlgebra

variable {T : ThomModel} {W Y Z : Type} [TopologicalSpace W] [TopologicalSpace Y]
  [TopologicalSpace Z] {S : SurfaceData W}

/-- Reflexivity of `FramedLift.RelativeHomotopy` fixing any protected region `P`
(F l.225–228). -/
def relativeHomotopyRefl (L : FramedLift T S) (P : Set W) :
    FramedLift.RelativeHomotopy L L P where
  lift _ := L
  collapse_continuous := L.collapse.continuous.comp continuous_snd
  path_continuous := L.path.continuous.comp ((continuous_snd.comp continuous_fst).prodMk
    continuous_snd)
  at_zero := rfl
  at_one := rfl
  collapse_fixed _ _ _ := rfl
  path_fixed _ _ _ _ := rfl

/-- Time reversal symmetry of `FramedLift.RelativeHomotopy` fixing `P` (F l.225–228). -/
def relativeHomotopySymm {L R : FramedLift T S} {P : Set W}
    (h : FramedLift.RelativeHomotopy L R P) :
    FramedLift.RelativeHomotopy R L P where
  lift t := h.lift (unitInterval.symm t)
  collapse_continuous := h.collapse_continuous.comp
    ((unitInterval.continuous_symm.comp continuous_fst).prodMk continuous_snd)
  path_continuous := h.path_continuous.comp
    (((unitInterval.continuous_symm.comp (continuous_fst.comp continuous_fst)).prodMk
      (continuous_snd.comp continuous_fst)).prodMk continuous_snd)
  at_zero := by simpa only [unitInterval.symm_zero] using h.at_one
  at_one := by simpa only [unitInterval.symm_one] using h.at_zero
  collapse_fixed t x hx := by
    have h1 := h.collapse_fixed (unitInterval.symm t) x hx
    have hR : R.collapse x = L.collapse x := by
      rw [← h.at_one]; exact h.collapse_fixed 1 x hx
    exact h1.trans hR.symm
  path_fixed t u x hx := by
    have h1 := h.path_fixed (unitInterval.symm t) u x hx
    have hR : R.path (u, x) = L.path (u, x) := by
      rw [← h.at_one]; exact h.path_fixed 1 u x hx
    exact h1.trans hR.symm

/-- First-half time rescaling `t ↦ min (2 * t) 1` on `unitInterval`. -/
def firstHalfTime (t : unitInterval) : unitInterval :=
  ⟨min (2 * (t : ℝ)) 1, le_min (by linarith [t.property.1]) zero_le_one, min_le_right _ _⟩

/-- Second-half time rescaling `t ↦ max (2 * t - 1) 0` on `unitInterval`. -/
def secondHalfTime (t : unitInterval) : unitInterval :=
  ⟨max (2 * (t : ℝ) - 1) 0, le_max_right _ _, max_le (by linarith [t.property.2]) zero_le_one⟩

/-- Continuity of `firstHalfTime`. -/
theorem continuous_firstHalfTime : Continuous firstHalfTime :=
  ((continuous_const.mul continuous_subtypeVal).min continuous_const).subtype_mk _

/-- Continuity of `secondHalfTime`. -/
theorem continuous_secondHalfTime : Continuous secondHalfTime :=
  (((continuous_const.mul continuous_subtypeVal).sub continuous_const).max
    continuous_const).subtype_mk _

/-- Transitivity (concatenation at `t = 1 / 2`) of `FramedLift.RelativeHomotopy` fixing a common
protected region `P` (F l.225–228). -/
def relativeHomotopyTrans {L M R : FramedLift T S} {P : Set W}
    (h₁ : FramedLift.RelativeHomotopy L M P) (h₂ : FramedLift.RelativeHomotopy M R P) :
    FramedLift.RelativeHomotopy L R P where
  lift t := if (t : ℝ) ≤ (1 / 2 : ℝ) then h₁.lift (firstHalfTime t) else h₂.lift (secondHalfTime t)
  collapse_continuous := by
    have hcont : Continuous (fun z : unitInterval × W =>
        if (z.1 : ℝ) ≤ (1 / 2 : ℝ) then (h₁.lift (firstHalfTime z.1)).collapse z.2
        else (h₂.lift (secondHalfTime z.1)).collapse z.2) := by
      refine Continuous.if_le
        (h₁.collapse_continuous.comp
          ((continuous_firstHalfTime.comp continuous_fst).prodMk continuous_snd))
        (h₂.collapse_continuous.comp
          ((continuous_secondHalfTime.comp continuous_fst).prodMk continuous_snd))
        (continuous_subtypeVal.comp continuous_fst) continuous_const ?_
      intro z hz
      have h1 : firstHalfTime z.1 = 1 := Subtype.ext (by simp [firstHalfTime, hz])
      have h2 : secondHalfTime z.1 = 0 := Subtype.ext (by simp [secondHalfTime, hz])
      rw [h1, h2, h₁.at_one, h₂.at_zero]
    refine hcont.congr fun z => ?_
    by_cases hz : (z.1 : ℝ) ≤ (1 / 2 : ℝ)
    · simp only [hz, ite_true]
    · simp only [hz, ite_false]
  path_continuous := by
    have hcont : Continuous (fun z : (unitInterval × unitInterval) × W =>
        if (z.1.1 : ℝ) ≤ (1 / 2 : ℝ) then (h₁.lift (firstHalfTime z.1.1)).path (z.1.2, z.2)
        else (h₂.lift (secondHalfTime z.1.1)).path (z.1.2, z.2)) := by
      refine Continuous.if_le
        (h₁.path_continuous.comp
          (((continuous_firstHalfTime.comp (continuous_fst.comp continuous_fst)).prodMk
            (continuous_snd.comp continuous_fst)).prodMk continuous_snd))
        (h₂.path_continuous.comp
          (((continuous_secondHalfTime.comp (continuous_fst.comp continuous_fst)).prodMk
            (continuous_snd.comp continuous_fst)).prodMk continuous_snd))
        (continuous_subtypeVal.comp (continuous_fst.comp continuous_fst)) continuous_const ?_
      intro z hz
      have h1 : firstHalfTime z.1.1 = 1 := Subtype.ext (by simp [firstHalfTime, hz])
      have h2 : secondHalfTime z.1.1 = 0 := Subtype.ext (by simp [secondHalfTime, hz])
      rw [h1, h2, h₁.at_one, h₂.at_zero]
    refine hcont.congr fun z => ?_
    by_cases hz : (z.1.1 : ℝ) ≤ (1 / 2 : ℝ)
    · exact (ite_eq_left hz).trans
        (congrArg (fun L : FramedLift T S => L.path (z.1.2, z.2)) (ite_eq_left hz).symm)
    · exact (ite_eq_right hz).trans
        (congrArg (fun L : FramedLift T S => L.path (z.1.2, z.2)) (ite_eq_right hz).symm)
  at_zero := by
    have h0 : ((0 : unitInterval) : ℝ) ≤ (1 / 2 : ℝ) := by norm_num
    have hf0 : firstHalfTime 0 = 0 := Subtype.ext (by
      change min (2 * (0 : ℝ)) 1 = 0; norm_num)
    exact (ite_eq_left h0).trans (hf0.symm ▸ h₁.at_zero)
  at_one := by
    have h1 : ¬ ((1 : unitInterval) : ℝ) ≤ (1 / 2 : ℝ) := by norm_num
    have hs1 : secondHalfTime 1 = 1 := Subtype.ext (by
      change max (2 * (1 : ℝ) - 1) 0 = 1; norm_num)
    exact (ite_eq_right h1).trans (hs1.symm ▸ h₂.at_one)
  collapse_fixed t x hx := by
    have hM : M.collapse x = L.collapse x := by
      rw [← h₁.at_one]; exact h₁.collapse_fixed 1 x hx
    by_cases ht : (t : ℝ) ≤ (1 / 2 : ℝ)
    · exact (congrArg (fun K : FramedLift T S => K.collapse x) (ite_eq_left ht)).trans
        (h₁.collapse_fixed (firstHalfTime t) x hx)
    · exact (congrArg (fun K : FramedLift T S => K.collapse x) (ite_eq_right ht)).trans
        ((h₂.collapse_fixed (secondHalfTime t) x hx).trans hM)
  path_fixed t u x hx := by
    have hM : M.path (u, x) = L.path (u, x) := by
      rw [← h₁.at_one]; exact h₁.path_fixed 1 u x hx
    by_cases ht : (t : ℝ) ≤ (1 / 2 : ℝ)
    · exact (congrArg (fun K : FramedLift T S => K.path (u, x)) (ite_eq_left ht)).trans
        (h₁.path_fixed (firstHalfTime t) u x hx)
    · exact (congrArg (fun K : FramedLift T S => K.path (u, x)) (ite_eq_right ht)).trans
        ((h₂.path_fixed (secondHalfTime t) u x hx).trans hM)

/-- Shrinking the fixed region of a `FramedLift.RelativeHomotopy`. -/
def relativeHomotopyMonoFixed {L R : FramedLift T S} {P Q : Set W}
    (h : FramedLift.RelativeHomotopy L R P) (hQP : Q ⊆ P) :
    FramedLift.RelativeHomotopy L R Q where
  lift := h.lift
  collapse_continuous := h.collapse_continuous
  path_continuous := h.path_continuous
  at_zero := h.at_zero
  at_one := h.at_one
  collapse_fixed t x hx := h.collapse_fixed t x (hQP hx)
  path_fixed t u x hx := h.path_fixed t u x (hQP hx)

/-- Recasting the surface presentation of a `FramedLift.RelativeHomotopy` retains the full
collapse and path families on the identical fixed region (F l.223–228). -/
def relativeHomotopyRecast {S' : SurfaceData W} {L R : FramedLift T S} {P : Set W}
    (h : FramedLift.RelativeHomotopy L R P) (hS : S = S') :
    FramedLift.RelativeHomotopy (L.recast hS) (R.recast hS) P := by
  subst hS
  exact h

/-- Pulling back a `FramedLift.RelativeHomotopy` along a composition `f.comp g` agrees with
iterated pullback on lifts, collapses, and paths (F l.223–228). -/
theorem relativeHomotopy_pullback_comp {L R : FramedLift T S} {P : Set W}
    (h : FramedLift.RelativeHomotopy L R P) (f : C(Y, W)) (g : C(Z, Y)) (t : unitInterval) :
    ((h.pullback f).pullback g).lift t = (h.pullback (f.comp g)).lift t :=
  rfl

/-- Endpoints of a `FramedLift.RelativeHomotopy` agree pointwise on the fixed region `P`
for both the normal collapse and the entire Thom nullhomotopy (F l.225–228). -/
theorem relativeHomotopy_endpoints_eq_on_fixed {L R : FramedLift T S} {P : Set W}
    (h : FramedLift.RelativeHomotopy L R P) {x : W} (hx : x ∈ P) :
    R.collapse x = L.collapse x ∧ ∀ u, R.path (u, x) = L.path (u, x) := by
  rw [← h.at_one]
  exact ⟨h.collapse_fixed 1 x hx, fun u => h.path_fixed 1 u x hx⟩

/-- Pullback of a collar homotopy along a base map `g : C(Z, Y)` computes the collar homotopy of
the precomposed collar at every slice `t` (F l.223–228). -/
theorem relativeHomotopy_ofCollar_pullback (L : FramedLift T S) (f : C(unitInterval × Y, W))
    {S₀ : SurfaceData Y} (eqSurface : ∀ t, S.pullback (FramedLift.collarSlice f t) = S₀)
    (fixedRegion : Set Y) (fixed : ∀ t x, x ∈ fixedRegion → f (t, x) = f (0, x))
    (g : C(Z, Y)) (t : unitInterval) (z : Z) (u : unitInterval) :
    (((FramedLift.RelativeHomotopy.ofCollar L f eqSurface fixedRegion fixed).pullback g).lift
        t).collapse z = L.collapse (f (t, g z)) ∧
    (((FramedLift.RelativeHomotopy.ofCollar L f eqSurface fixedRegion fixed).pullback g).lift
        t).path (u, z) = L.path (u, f (t, g z)) :=
  ⟨FramedLift.recast_collapse _ (eqSurface t) (g z),
    FramedLift.recast_path _ (eqSurface t) (u, g z)⟩

/-- Recasting a `FramedLift` preserves its open normal tube set. -/
theorem framedLift_recast_tube {S' : SurfaceData W} (L : FramedLift T S) (h : S = S') :
    (L.recast h).tube = L.tube := by
  subst h
  rfl

end HomotopyAlgebra

section ExteriorAndBankTransport

variable {X : ClosedSmooth4} {H : FramedLink → Type} {o : X.Orientation} {c : SurfaceData X}

/-- Surface-data pullback identity underlying `moveLift` (F l.220–228, 698–701). -/
theorem moveSurface_pullback_eq (F : Filling H X o c) (Φ : Diffeotopy (𝓡 4) ∞ X) :
    (F.surface.pullback (Subtype.val : F.Exterior → X)).pullback (moveExterior F Φ) =
      (move F Φ).surface.pullback (Subtype.val : (move F Φ).Exterior → X) :=
  congrArg (fun carrier => (⟨carrier, F.surface.f ∘ Φ.final.symm ∘ Subtype.val⟩ :
    SurfaceData (move F Φ).Exterior)) <| Set.ext fun x =>
    ⟨fun hx => ⟨Φ.final.symm x, hx, Φ.final.apply_symm_apply x⟩,
      fun ⟨_, hy, hxy⟩ => show Φ.final.symm x ∈ F.surface.carrier from
        (Φ.final.symm_apply_eq.mpr hxy.symm).symm ▸ hy⟩

/-- Pointwise formula for the normal collapse of `moveLift L Φ` (F l.220–228, 698–701). -/
theorem moveLift_collapse_apply {T : ThomModel} {F : Filling H X o c}
    (L : FramedLift T (F.surface.pullback (Subtype.val : F.Exterior → X)))
    (Φ : Diffeotopy (𝓡 4) ∞ X) (x : (move F Φ).Exterior) :
    (moveLift L Φ).collapse x = L.collapse (moveExterior F Φ x) :=
  FramedLift.recast_collapse (L.pullback (moveExterior F Φ)) (moveSurface_pullback_eq F Φ) x

/-- Pointwise formula for the Thom path of `moveLift L Φ` (F l.220–228, 698–701). -/
theorem moveLift_path_apply {T : ThomModel} {F : Filling H X o c}
    (L : FramedLift T (F.surface.pullback (Subtype.val : F.Exterior → X)))
    (Φ : Diffeotopy (𝓡 4) ∞ X) (p : unitInterval × (move F Φ).Exterior) :
    (moveLift L Φ).path p = L.path (p.1, moveExterior F Φ p.2) :=
  FramedLift.recast_path (L.pullback (moveExterior F Φ)) (moveSurface_pullback_eq F Φ) p

/-- Membership in the normal tube of `moveLift L Φ` is characterized by `moveExterior F Φ`
(F l.220–228). -/
theorem moveLift_tube_iff {T : ThomModel} {F : Filling H X o c}
    (L : FramedLift T (F.surface.pullback (Subtype.val : F.Exterior → X)))
    (Φ : Diffeotopy (𝓡 4) ∞ X) (x : (move F Φ).Exterior) :
    x ∈ (moveLift L Φ).tube ↔ moveExterior F Φ x ∈ L.tube := by
  have h := framedLift_recast_tube (L.pullback (moveExterior F Φ)) (moveSurface_pullback_eq F Φ)
  exact (congrArg (x ∈ ·) h).to_iff

/-- **Functoriality of `moveLift` on relative homotopies**: a `FramedLift.RelativeHomotopy` on
`F.Exterior` transports along any ambient diffeotopy `Φ` to a `FramedLift.RelativeHomotopy` on
`(move F Φ).Exterior`, preserving the preimage of the fixed region (F l.220–228, 698–701). -/
def moveLiftRelativeHomotopy {T : ThomModel} {F : Filling H X o c}
    {L R : FramedLift T (F.surface.pullback (Subtype.val : F.Exterior → X))}
    {P : Set F.Exterior} (h : FramedLift.RelativeHomotopy L R P)
    (Φ : Diffeotopy (𝓡 4) ∞ X) :
    FramedLift.RelativeHomotopy (moveLift L Φ) (moveLift R Φ) (moveExterior F Φ ⁻¹' P) :=
  relativeHomotopyRecast (h.pullback (moveExterior F Φ)) (moveSurface_pullback_eq F Φ)

/-- For a transverse cut, if the center of input ball `i` lies in `cut.bank side`, then the
entire closed ball `F.chart i '' closedBall 0 1` lies in `cut.bank side` (F l.692–701). -/
theorem transverseAt_closedBall_subset_bank {F : Filling H X o c} {cut : Cut X}
    (h : F.TransverseAt cut) (i : Fin F.n) (side : Cut.Side)
    (h0 : F.chart i 0 ∈ cut.bank side) :
    F.chart i '' closedBall (0 : E4) 1 ⊆ cut.bank side := by
  rintro _ ⟨y, hy, rfl⟩
  exact (h.mem_bank_iff i side hy).mpr h0

/-- Every input ball center of a transverse filling has strictly positive cut height iff it lies
in `cut.bank .pos` (F l.692–701). -/
theorem transverseAt_mem_bank_pos_iff {F : Filling H X o c} {cut : Cut X}
    (h : F.TransverseAt cut) (i : Fin F.n) :
    F.chart i 0 ∈ cut.bank .pos ↔ 0 < cut.f (F.chart i 0) := by
  refine ⟨fun hle => lt_of_le_of_ne hle fun heq => ?_, le_of_lt⟩
  exact Set.disjoint_left.mp (h.balls_clear i) ⟨0, mem_closedBall_self zero_le_one, rfl⟩ heq.symm

/-- Every input ball center of a transverse filling has strictly negative cut height iff it lies
in `cut.bank .neg` (F l.692–701). -/
theorem transverseAt_mem_bank_neg_iff {F : Filling H X o c} {cut : Cut X}
    (h : F.TransverseAt cut) (i : Fin F.n) :
    F.chart i 0 ∈ cut.bank .neg ↔ cut.f (F.chart i 0) < 0 := by
  refine ⟨fun hle => lt_of_le_of_ne hle fun heq => ?_, le_of_lt⟩
  exact Set.disjoint_left.mp (h.balls_clear i) ⟨0, mem_closedBall_self zero_le_one, rfl⟩ heq

/-- **Bank dichotomy for transverse fillings**: every closed input ball `i` lies entirely inside
exactly one of `cut.bank .pos` or `cut.bank .neg`, and never intersects the other (F l.692–701). -/
theorem transverseAt_ball_bank_dichotomy {F : Filling H X o c} {cut : Cut X}
    (h : F.TransverseAt cut) (i : Fin F.n) :
    (F.chart i '' closedBall (0 : E4) 1 ⊆ cut.bank .pos ∧
      Disjoint (F.chart i '' closedBall (0 : E4) 1) (cut.bank .neg)) ∨
    (F.chart i '' closedBall (0 : E4) 1 ⊆ cut.bank .neg ∧
      Disjoint (F.chart i '' closedBall (0 : E4) 1) (cut.bank .pos)) := by
  rcases lt_or_gt_of_ne (fun hz =>
      Set.disjoint_left.mp (h.balls_clear i) ⟨0, mem_closedBall_self zero_le_one, rfl⟩ hz) with
    hneg | hpos
  · right
    refine ⟨transverseAt_closedBall_subset_bank h i .neg hneg.le, ?_⟩
    refine Set.disjoint_left.mpr fun x hx hxpos => ?_
    have hxneg : x ∈ cut.bank .neg := transverseAt_closedBall_subset_bank h i .neg hneg.le hx
    exact Set.disjoint_left.mp (h.balls_clear i) hx (le_antisymm hxneg hxpos)
  · left
    refine ⟨transverseAt_closedBall_subset_bank h i .pos hpos.le, ?_⟩
    refine Set.disjoint_left.mpr fun x hx hxneg => ?_
    have hxpos : x ∈ cut.bank .pos := transverseAt_closedBall_subset_bank h i .pos hpos.le hx
    exact Set.disjoint_left.mp (h.balls_clear i) hx (le_antisymm hxneg hxpos)

/-- Every cutting face `cut.Face` is compact in the closed smooth four-manifold `X` and carries
its smooth three-manifold atlas (F l.229–236, 267–280). -/
theorem cut_face_compact_and_smooth (cut : Cut X) :
    IsCompact cut.Face ∧ IsRegularValue (𝓡 4) 𝓘(ℝ, ℝ) cut.f 0 ∧
      IsManifold 𝓘(ℝ, Fin 3 → ℝ) ∞ cut.Face :=
  ⟨(isClosed_singleton.preimage cut.smooth.continuous).isCompact, cut.isRegularValue, inferInstance⟩

/-- Basic closed-cover decomposition of `X` into the two banks and cutting face of any `cut`. -/
theorem cut_bank_properties (cut : Cut X) :
    IsClosed (cut.bank .neg) ∧ IsClosed (cut.bank .pos) ∧
      cut.bank .neg ∪ cut.bank .pos = univ ∧ cut.bank .neg ∩ cut.bank .pos = cut.Face := by
  refine ⟨isClosed_Iic.preimage cut.smooth.continuous,
    isClosed_Ici.preimage cut.smooth.continuous, ?_, ?_⟩
  · ext x; simp [Cut.bank, le_total]
  · ext x; simp [Cut.bank, Cut.Face, le_antisymm_iff]

end ExteriorAndBankTransport

end ThomLiftTransportCalculus

/-! ### Section 4: Ordered Cut Cylinders, Common Lower Cuts & Fixed-Boundary Refinements -/

section OrderedCutCylindersAndRefinements

section LowerProfileCalculus

/-- Symmetry of the smooth lower profile `lowerProfile ε a b` in `a` and `b`. -/
theorem lowerProfile_comm (ε a b : ℝ) : lowerProfile ε a b = lowerProfile ε b a := by
  unfold lowerProfile
  have hsq : (a - b) ^ 2 = (b - a) ^ 2 := by ring
  rw [add_comm a b, hsq]

/-- Diagonal value of `lowerProfile`: for `0 < ε`, `lowerProfile ε a a = a - ε / 2`. -/
theorem lowerProfile_self {ε : ℝ} (hε : 0 < ε) (a : ℝ) :
    lowerProfile ε a a = a - ε / 2 := by
  unfold lowerProfile
  rw [sub_self, zero_pow two_ne_zero, zero_add, Real.sqrt_sq hε.le]
  ring

/-- Translation equivariance of `lowerProfile` under shifting both arguments by `c`. -/
theorem lowerProfile_add_const (ε a b c : ℝ) :
    lowerProfile ε (a + c) (b + c) = lowerProfile ε a b + c := by
  unfold lowerProfile
  have hsub : (a + c) - (b + c) = a - b := by ring
  rw [hsub]
  ring

/-- Antitonicity of `lowerProfile` in the smoothing scale `ε ≥ 0`: a larger smoothing scale
pushes the profile further downwards. -/
theorem lowerProfile_antitone_scale {ε₁ ε₂ : ℝ} (h₁ : 0 ≤ ε₁) (h₁₂ : ε₁ ≤ ε₂) (a b : ℝ) :
    lowerProfile ε₂ a b ≤ lowerProfile ε₁ a b := by
  unfold lowerProfile
  have hsq : (a - b) ^ 2 + ε₁ ^ 2 ≤ (a - b) ^ 2 + ε₂ ^ 2 :=
    add_le_add_right (pow_le_pow_left₀ h₁ h₁₂ 2) _
  linarith [Real.sqrt_le_sqrt hsq]

/-- Monotonicity of `lowerProfile ε` in its first argument. -/
theorem lowerProfile_mono_left (ε : ℝ) {a₁ a₂ : ℝ} (ha : a₁ ≤ a₂) (b : ℝ) :
    lowerProfile ε a₁ b ≤ lowerProfile ε a₂ b := by
  unfold lowerProfile
  have hdiff :
      Real.sqrt ((a₂ - b) ^ 2 + ε ^ 2) - Real.sqrt ((a₁ - b) ^ 2 + ε ^ 2) ≤ a₂ - a₁ := by
    have h1 : 0 ≤ Real.sqrt ((a₁ - b) ^ 2 + ε ^ 2) := Real.sqrt_nonneg _
    have h2 : 0 ≤ Real.sqrt ((a₂ - b) ^ 2 + ε ^ 2) := Real.sqrt_nonneg _
    have hsum : Real.sqrt ((a₂ - b) ^ 2 + ε ^ 2) ≤ (a₂ - a₁) + Real.sqrt ((a₁ - b) ^ 2 + ε ^ 2) :=
      Real.sqrt_le_iff.mpr ⟨by linarith, by
        have hsq1 : (Real.sqrt ((a₁ - b) ^ 2 + ε ^ 2)) ^ 2 = (a₁ - b) ^ 2 + ε ^ 2 :=
          Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))
        have habs : a₁ - b ≤ Real.sqrt ((a₁ - b) ^ 2 + ε ^ 2) := by
          calc a₁ - b ≤ |a₁ - b| := le_abs_self _
            _ = Real.sqrt ((a₁ - b) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
            _ ≤ Real.sqrt ((a₁ - b) ^ 2 + ε ^ 2) :=
              Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg ε))
        nlinarith [mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr habs)]⟩
    linarith
  linarith

/-- Monotonicity of `lowerProfile ε` in its second argument. -/
theorem lowerProfile_mono_right (ε a : ℝ) {b₁ b₂ : ℝ} (hb : b₁ ≤ b₂) :
    lowerProfile ε a b₁ ≤ lowerProfile ε a b₂ := by
  rw [lowerProfile_comm ε a b₁, lowerProfile_comm ε a b₂]
  exact lowerProfile_mono_left ε hb a

/-- Strict dominance by both original heights when `0 < ε`. -/
theorem lowerProfile_lt_both {ε : ℝ} (hε : 0 < ε) (a b : ℝ) :
    lowerProfile ε a b < a ∧ lowerProfile ε a b < b :=
  let h := (lowerProfile_bounds hε a b).2
  ⟨h.trans_le (min_le_left a b), h.trans_le (min_le_right a b)⟩

end LowerProfileCalculus

section PlaceAndCoordinates

/-- At a pinned base point `lower x = upper x`, `place lower upper` is constant in strip time. -/
theorem place_eq_of_pin {M : Type} {lower upper : M → ℝ} {x : M} (hpin : lower x = upper x)
    (s : ℝ) : place lower upper (x, s) = (x, lower x) := by
  simp [place, hpin]

/-- Explicit inverse evaluation for `OrderedCutCylinder.coordinates`. -/
theorem coordinates_symm_apply {E H : Type*} {M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
    {lower upper : M → ℝ} (hl : ContMDiff I 𝓘(ℝ) ∞ lower) (hu : ContMDiff I 𝓘(ℝ) ∞ upper)
    (hne : ∀ x, upper x ≠ lower x) (p : M × ℝ) :
    (coordinates hl hu hne).symm p = (p.1, (p.2 - lower p.1) / (upper p.1 - lower p.1)) :=
  rfl

/-- Time-reversal identity for `OrderedCutCylinder.coordinates`. -/
theorem coordinates_reverse_apply {E H : Type*} {M : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} {lower upper : M → ℝ}
    (hl : ContMDiff I 𝓘(ℝ) ∞ lower) (hu : ContMDiff I 𝓘(ℝ) ∞ upper)
    (hne : ∀ x, upper x ≠ lower x) (p : M × ℝ) :
    coordinates hu hl (fun x => (hne x).symm) (p.1, 1 - p.2) = coordinates hl hu hne p :=
  place_reverse lower upper p

/-- Reparametrization law for splitting a strip `[lower, upper]` at an intermediate graph `mid`:
for `s ∈ [0, 1]`, the lower sub-strip `place lower mid (x, s)` sits inside `place lower upper` at
fractional height `s * (mid x - lower x) / (upper x - lower x)`. -/
theorem place_substrip_lower {M : Type} {lower mid upper : M → ℝ} {x : M}
    (hne : upper x ≠ lower x) (s : ℝ) :
    place lower upper (x, s * (mid x - lower x) / (upper x - lower x)) =
      place lower mid (x, s) :=
  Prod.ext rfl (by
    dsimp [place]
    rw [div_mul_cancel₀ _ (sub_ne_zero.mpr hne)])

/-- Upper sub-strip reparametrization law for `place`. -/
theorem place_substrip_upper {M : Type} {lower mid upper : M → ℝ} {x : M}
    (hne : upper x ≠ lower x) (s : ℝ) :
    place lower upper
      (x, ((mid x - lower x) + s * (upper x - mid x)) / (upper x - lower x)) =
      place mid upper (x, s) :=
  Prod.ext rfl (by
    dsimp [place]
    rw [div_mul_cancel₀ _ (sub_ne_zero.mpr hne)]
    ring)

end PlaceAndCoordinates

section CommonLowerAndFixedBoundary

variable {E H M V J Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless] [IsManifold I ∞ M] [LindelofSpace M]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [TopologicalSpace J]
  {IY : ModelWithCorners ℝ V J} [TopologicalSpace Y] [ChartedSpace J Y]

/-- Packaged common transverse lower cut for two arbitrary (possibly crossing) smooth graphs
`f, g : Y → ℝ` (F l.692–706). -/
structure CommonLowerCutPackage (I : ModelWithCorners ℝ E H) (IY : ModelWithCorners ℝ V J)
    (f g : Y → ℝ) (y : M → Y) (t : M → ℝ) (K : Set (Y × ℝ)) (padding : ℝ) where
  /-- Smooth lower profile function on `Y`. -/
  profile : Y → ℝ
  /-- Regular shift level. -/
  level : ℝ
  /-- Smoothness of `profile`. -/
  smooth_profile : ContMDiff IY 𝓘(ℝ) ∞ profile
  /-- Transversality of `t - profile ∘ y` at `level`. -/
  regular : IsRegularValue I 𝓘(ℝ) (fun x => t x - profile (y x)) level
  /-- Avoidance of the compact forbidden set `K`. -/
  avoids_K : ∀ p ∈ K, p.2 ≠ profile p.1 + level
  /-- Quantitative padding lower bound. -/
  padding_bound : ∀ z, min (f z) (g z) - padding < profile z + level
  /-- Strict upper bound below both `f` and `g`. -/
  strict_below_min : ∀ z, profile z + level < min (f z) (g z)

/-- Construct a `CommonLowerCutPackage` for any two smooth graphs avoiding `K` (F l.692–706). -/
theorem exists_commonLowerCutPackage {f g : Y → ℝ}
    (hf : ContMDiff IY 𝓘(ℝ) ∞ f) (hg : ContMDiff IY 𝓘(ℝ) ∞ g)
    {y : M → Y} {t : M → ℝ} (hy : ContMDiff I IY ∞ y) (ht : ContMDiff I 𝓘(ℝ) ∞ t)
    {K : Set (Y × ℝ)} (hK : IsCompact K)
    (h₁ : ∀ p ∈ K, p.2 ≠ f p.1) (h₂ : ∀ p ∈ K, p.2 ≠ g p.1)
    {padding : ℝ} (hpad : 0 < padding) :
    Nonempty (CommonLowerCutPackage I IY f g y t K padding) := by
  obtain ⟨prof, lvl, hs, hreg, havoid, hbounds⟩ :=
    exists_common_lower_cut hf hg hy ht hK h₁ h₂ hpad
  exact ⟨⟨prof, lvl, hs, hreg, havoid, fun z => (hbounds z).1, fun z => (hbounds z).2⟩⟩

namespace CommonLowerCutPackage

variable {f g : Y → ℝ} {y : M → Y} {t : M → ℝ} {K : Set (Y × ℝ)} {padding : ℝ}
  (pkg : CommonLowerCutPackage I IY f g y t K padding)

/-- The effective transverse cut graph `z ↦ pkg.profile z + pkg.level`. -/
def effectiveCut (z : Y) : ℝ := pkg.profile z + pkg.level

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] [LindelofSpace M] in
/-- Smoothness of `pkg.effectiveCut`. -/
theorem smooth_effectiveCut : ContMDiff IY 𝓘(ℝ) ∞ pkg.effectiveCut :=
  pkg.smooth_profile.add contMDiff_const

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] [LindelofSpace M] in
/-- Strict inequality `effectiveCut z < f z`. -/
theorem effectiveCut_lt_first (z : Y) : pkg.effectiveCut z < f z :=
  (pkg.strict_below_min z).trans_le (min_le_left _ _)

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] [LindelofSpace M] in
/-- Strict inequality `effectiveCut z < g z`. -/
theorem effectiveCut_lt_second (z : Y) : pkg.effectiveCut z < g z :=
  (pkg.strict_below_min z).trans_le (min_le_right _ _)

/-- **Cross-leaf (`CommonLowerCut` × `OrderedCutCylinder`)**: smooth diffeomorphism coordinates
for the first intervening cylinder between `pkg.effectiveCut` and `f` (F l.692–706). -/
def firstCoordinates {Y : Type} [TopologicalSpace Y] [ChartedSpace J Y]
    {f g : Y → ℝ} {y : M → Y} {t : M → ℝ} {K : Set (Y × ℝ)} {padding : ℝ}
    (pkg : CommonLowerCutPackage I IY f g y t K padding) (hf : ContMDiff IY 𝓘(ℝ) ∞ f) :
    (Y × ℝ) ≃ₘ^∞⟮IY.prod 𝓘(ℝ), IY.prod 𝓘(ℝ)⟯ (Y × ℝ) :=
  coordinates pkg.smooth_effectiveCut hf (fun z => (pkg.effectiveCut_lt_first z).ne')

/-- **Cross-leaf (`CommonLowerCut` × `OrderedCutCylinder`)**: smooth diffeomorphism coordinates
for the second intervening cylinder between `pkg.effectiveCut` and `g` (F l.692–706). -/
def secondCoordinates {Y : Type} [TopologicalSpace Y] [ChartedSpace J Y]
    {f g : Y → ℝ} {y : M → Y} {t : M → ℝ} {K : Set (Y × ℝ)} {padding : ℝ}
    (pkg : CommonLowerCutPackage I IY f g y t K padding) (hg : ContMDiff IY 𝓘(ℝ) ∞ g) :
    (Y × ℝ) ≃ₘ^∞⟮IY.prod 𝓘(ℝ), IY.prod 𝓘(ℝ)⟯ (Y × ℝ) :=
  coordinates pkg.smooth_effectiveCut hg (fun z => (pkg.effectiveCut_lt_second z).ne')

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] [LindelofSpace M] in
/-- **Cross-leaf (`CommonLowerCut` × `OrderedCutCylinder`)**: both normalized strips
`place effectiveCut f` and `place effectiveCut g` surjectively cover their exact physical strips
over any base subset `B` (F l.692–706). -/
theorem image_place_both {Y : Type} [TopologicalSpace Y] [ChartedSpace J Y]
    {f g : Y → ℝ} {y : M → Y} {t : M → ℝ} {K : Set (Y × ℝ)} {padding : ℝ}
    (pkg : CommonLowerCutPackage I IY f g y t K padding) (B : Set Y) :
    place pkg.effectiveCut f '' (B ×ˢ Icc 0 1) =
      {p | p.1 ∈ B ∧ pkg.effectiveCut p.1 ≤ p.2 ∧ p.2 ≤ f p.1} ∧
    place pkg.effectiveCut g '' (B ×ˢ Icc 0 1) =
      {p | p.1 ∈ B ∧ pkg.effectiveCut p.1 ≤ p.2 ∧ p.2 ≤ g p.1} :=
  ⟨image_place pkg.effectiveCut_lt_first B, image_place pkg.effectiveCut_lt_second B⟩

end CommonLowerCutPackage

/-- Packaged pinned lower cut obtained from a smooth cutoff `χ : Y → [0, 1]` (F l.698–706). -/
structure PinnedLowerCutPackage (I : ModelWithCorners ℝ E H) (IY : ModelWithCorners ℝ V J)
    (f g χ : Y → ℝ) (y : M → Y) (t : M → ℝ) (K : Set (Y × ℝ)) (padding : ℝ) where
  /-- The pinned common lower graph `q : Y → ℝ`. -/
  graph : Y → ℝ
  /-- Smoothness of `graph`. -/
  smooth : ContMDiff IY 𝓘(ℝ) ∞ graph
  /-- Zero-level transversality of `t - graph ∘ y`. -/
  regular : IsRegularValue I 𝓘(ℝ) (fun x => t x - graph (y x)) 0
  /-- Avoidance of the compact forbidden region `K`. -/
  avoids_K : ∀ p ∈ K, p.2 ≠ graph p.1
  /-- Exact agreement with `f` where `χ = 0`. -/
  pinned_on_zero : EqOn graph f {z | χ z = 0}
  /-- Quantitative padding lower bound. -/
  padding_bound : ∀ z, min (f z) (g z) - padding < graph z
  /-- Weak upper bound `graph ≤ min f g`. -/
  le_min : ∀ z, graph z ≤ min (f z) (g z)
  /-- Strict inequality wherever `0 < χ z`. -/
  strict_where_pos : ∀ z, 0 < χ z → graph z < min (f z) (g z)

/-- Construct a `PinnedLowerCutPackage` from `FixedBoundaryCut.exists_pinned_lower_cut`
(F l.698–706). -/
theorem exists_pinnedLowerCutPackage {f g χ : Y → ℝ}
    (hf : ContMDiff IY 𝓘(ℝ) ∞ f) (hg : ContMDiff IY 𝓘(ℝ) ∞ g) (hχ : ContMDiff IY 𝓘(ℝ) ∞ χ)
    (rangeχ : ∀ z, χ z ∈ Icc 0 1) (agree : ∀ z, χ z < 1 → f z = g z)
    {y : M → Y} {t : M → ℝ} (hy : ContMDiff I IY ∞ y) (ht : ContMDiff I 𝓘(ℝ) ∞ t)
    (fixed : ∀ x, χ (y x) = 0 → t x = f (y x) →
      IsRegularPoint I 𝓘(ℝ) (fun u => t u - f (y u)) x)
    {K : Set (Y × ℝ)} (hK : IsCompact K)
    (h₁ : ∀ p ∈ K, p.2 ≠ f p.1) (h₂ : ∀ p ∈ K, p.2 ≠ g p.1)
    {padding : ℝ} (hpad : 0 < padding) :
    Nonempty (PinnedLowerCutPackage I IY f g χ y t K padding) := by
  obtain ⟨q, hq, hreg, havoid, hpin, hbounds⟩ :=
    exists_pinned_lower_cut hf hg hχ rangeχ agree hy ht fixed hK h₁ h₂ hpad
  exact ⟨⟨q, hq, hreg, havoid, hpin, fun z => (hbounds z).1, fun z => (hbounds z).2.1,
    fun z => (hbounds z).2.2⟩⟩

/-- Packaged common cut fixed on a neighborhood of a closed protected boundary `C ⊆ U`
(F l.698–706). -/
structure FixedNearCutPackage (I : ModelWithCorners ℝ E H) (IY : ModelWithCorners ℝ V J)
    (C U : Set Y) (f g : Y → ℝ) (y : M → Y) (t : M → ℝ) (K : Set (Y × ℝ)) (padding : ℝ) where
  /-- The pinned common lower cut graph. -/
  graph : Y → ℝ
  /-- Smoothness of `graph`. -/
  smooth : ContMDiff IY 𝓘(ℝ) ∞ graph
  /-- Zero-level transversality on the continued sheet. -/
  regular : IsRegularValue I 𝓘(ℝ) (fun x => t x - graph (y x)) 0
  /-- Avoidance of the compact forbidden set `K`. -/
  avoids_K : ∀ p ∈ K, p.2 ≠ graph p.1
  /-- Agreement with both `f` and `g` on a neighborhood of `C`. -/
  eventually_agrees : ∀ᶠ z in 𝓝ˢ C, graph z = f z ∧ graph z = g z
  /-- Quantitative padding lower bound. -/
  padding_bound : ∀ z, min (f z) (g z) - padding < graph z
  /-- Weak inequality `graph ≤ min f g`. -/
  le_min : ∀ z, graph z ≤ min (f z) (g z)
  /-- Strict strip width everywhere outside the collar `U`. -/
  strict_outside : ∀ z, z ∉ U → graph z < min (f z) (g z)

/-- Construct a `FixedNearCutPackage` from `FixedBoundaryCut.exists_common_cut_fixed_near`
(F l.698–706). -/
theorem exists_fixedNearCutPackage [FiniteDimensional ℝ V] [IsManifold IY ∞ Y]
    [T2Space Y] [NormalSpace Y] [SigmaCompactSpace Y] {C U : Set Y}
    (hC : IsClosed C) (hU : IsOpen U) (hCU : C ⊆ U)
    {f g : Y → ℝ} (hf : ContMDiff IY 𝓘(ℝ) ∞ f) (hg : ContMDiff IY 𝓘(ℝ) ∞ g)
    (agree : EqOn f g U) {y : M → Y} {t : M → ℝ}
    (hy : ContMDiff I IY ∞ y) (ht : ContMDiff I 𝓘(ℝ) ∞ t)
    (regular : ∀ x, y x ∈ U → t x = f (y x) →
      IsRegularPoint I 𝓘(ℝ) (fun u => t u - f (y u)) x)
    {K : Set (Y × ℝ)} (hK : IsCompact K)
    (h₁ : ∀ p ∈ K, p.2 ≠ f p.1) (h₂ : ∀ p ∈ K, p.2 ≠ g p.1)
    {padding : ℝ} (hpad : 0 < padding) :
    Nonempty (FixedNearCutPackage I IY C U f g y t K padding) := by
  obtain ⟨q, hq, hreg, havoid, hev, hbounds⟩ :=
    exists_common_cut_fixed_near hC hU hCU hf hg agree hy ht regular hK h₁ h₂ hpad
  exact ⟨⟨q, hq, hreg, havoid, hev, fun z => (hbounds z).1, fun z => (hbounds z).2.1,
    fun z => (hbounds z).2.2⟩⟩

namespace FixedNearCutPackage

variable {C U : Set Y} {f g : Y → ℝ} {y : M → Y} {t : M → ℝ} {K : Set (Y × ℝ)} {padding : ℝ}
  (pkg : FixedNearCutPackage I IY C U f g y t K padding)

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] [LindelofSpace M] in
/-- Weak inequality `pkg.graph ≤ f`. -/
theorem graph_le_first (z : Y) : pkg.graph z ≤ f z :=
  (pkg.le_min z).trans (min_le_left _ _)

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] [LindelofSpace M] in
/-- Weak inequality `pkg.graph ≤ g`. -/
theorem graph_le_second (z : Y) : pkg.graph z ≤ g z :=
  (pkg.le_min z).trans (min_le_right _ _)

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] [LindelofSpace M] in
/-- Pointwise agreement of `pkg.graph` with both `f` and `g` on `C`. -/
theorem agrees_on_C {z : Y} (hz : z ∈ C) : pkg.graph z = f z ∧ pkg.graph z = g z :=
  pkg.eventually_agrees.self_of_nhdsSet z hz

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] [LindelofSpace M] in
/-- **Cross-leaf (`FixedBoundaryCut` × `OrderedCutCylinder`)**: both weakly ordered strips
`(pkg.graph, f)` and `(pkg.graph, g)` cover their full closed physical strips over any `B`
(F l.698–706). -/
theorem image_place_both {Y : Type} [TopologicalSpace Y] [ChartedSpace J Y]
    {C U : Set Y} {f g : Y → ℝ} {y : M → Y} {t : M → ℝ} {K : Set (Y × ℝ)} {padding : ℝ}
    (pkg : FixedNearCutPackage I IY C U f g y t K padding) (B : Set Y) :
    place pkg.graph f '' (B ×ˢ Icc 0 1) =
      {p | p.1 ∈ B ∧ pkg.graph p.1 ≤ p.2 ∧ p.2 ≤ f p.1} ∧
    place pkg.graph g '' (B ×ˢ Icc 0 1) =
      {p | p.1 ∈ B ∧ pkg.graph p.1 ≤ p.2 ∧ p.2 ≤ g p.1} :=
  ⟨image_place_of_le pkg.graph_le_first B, image_place_of_le pkg.graph_le_second B⟩

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] [LindelofSpace M] in
/-- **Cross-leaf (`FixedBoundaryCut` × `OrderedCutCylinder`)**: over any boundary map `side`
landing inside the protected set `C`, both pulled-back strips are constant-in-time side bands
with full framing (F l.698–706). -/
theorem surface_side_fixed_both {Y W B : Type} [TopologicalSpace Y] [ChartedSpace J Y]
    {C U : Set Y} {f g : Y → ℝ} {y : M → Y} {t : M → ℝ} {K : Set (Y × ℝ)} {padding : ℝ}
    (pkg : FixedNearCutPackage I IY C U f g y t K padding)
    (S : SurfaceData W) (embed : Y × ℝ → W) (side : B → Y) (hside : ∀ b, side b ∈ C) :
    (surface S embed pkg.graph f).pullback (fun p : B × unitInterval => (side p.1, p.2)) =
      S.pullback (fun p : B × unitInterval => embed (side p.1, pkg.graph (side p.1))) ∧
    (surface S embed pkg.graph g).pullback (fun p : B × unitInterval => (side p.1, p.2)) =
      S.pullback (fun p : B × unitInterval => embed (side p.1, pkg.graph (side p.1))) :=
  ⟨surface_side_fixed S embed pkg.graph f side (fun b => (pkg.agrees_on_C (hside b)).1),
    surface_side_fixed S embed pkg.graph g side (fun b => (pkg.agrees_on_C (hside b)).2)⟩

end FixedNearCutPackage

end CommonLowerAndFixedBoundary

section OrderedCutStrip

/-- Packaged ball-free ordered cut strip for an actual filling `F` and Thom lift `L`, uniting
`OrderedCutCylinder`, `FixedBoundaryCut`, and `CutLiftTransport` (F l.223–228, 692–706). -/
structure OrderedCutStripPackage {X : ClosedSmooth4} {H : FramedLink → Type}
    {o : X.Orientation} {c : SurfaceData X} {T : ThomModel} {Y : Type} [TopologicalSpace Y]
    (F : Filling H X o c)
    (L : FramedLift T (F.surface.pullback (Subtype.val : F.Exterior → X)))
    (embed : C(Y × ℝ, X)) (lower upper : Y → ℝ) where
  /-- Continuity of the lower graph. -/
  cont_lower : Continuous lower
  /-- Continuity of the upper graph. -/
  cont_upper : Continuous upper
  /-- Weak ordering `lower ≤ upper`. -/
  ordered : ∀ z, lower z ≤ upper z
  /-- Every point of the placed strip avoids all open input balls of `F`. -/
  clear : ∀ p : Y × unitInterval, embed (place lower upper (p.1, p.2)) ∈ F.Exterior

namespace OrderedCutStripPackage

variable {X : ClosedSmooth4} {H : FramedLink → Type} {o : X.Orientation} {c : SurfaceData X}
  {T : ThomModel} {Y : Type} [TopologicalSpace Y]
  {F : Filling H X o c} {L : FramedLift T (F.surface.pullback (Subtype.val : F.Exterior → X))}
  {embed : C(Y × ℝ, X)} {lower upper : Y → ℝ}
  (pkg : OrderedCutStripPackage F L embed lower upper)

/-- The exterior inclusion `Y × I → F.Exterior` for this strip. -/
def exteriorMap : C(Y × unitInterval, F.Exterior) :=
  includeExterior F embed lower upper pkg.cont_lower pkg.cont_upper pkg.clear

/-- The pulled-back integral Thom lift on the normalized strip. -/
def stripLift : FramedLift T (surface F.surface embed lower upper) :=
  OrderedCutCylinder.lift F L embed lower upper pkg.cont_lower pkg.cont_upper pkg.clear

/-- The two end restrictions recover the actual transverse lower and upper surface pullbacks
(F l.692–706). -/
theorem end_surfaces :
    (surface F.surface embed lower upper).pullback (fun x => (x, 0)) =
      F.surface.pullback (fun x => embed (x, lower x)) ∧
    (surface F.surface embed lower upper).pullback (fun x => (x, 1)) =
      F.surface.pullback (fun x => embed (x, upper x)) :=
  surface_ends F.surface embed lower upper

/-- Boundary evaluation of `stripLift` at `t = 0` and `t = 1` (F l.223–228, 692–706). -/
theorem stripLift_ends_collapse (z : Y) :
    pkg.stripLift.collapse (z, 0) = L.collapse (pkg.exteriorMap (z, 0)) ∧
    pkg.stripLift.collapse (z, 1) = L.collapse (pkg.exteriorMap (z, 1)) :=
  ⟨rfl, rfl⟩

/-- **Cross-leaf (`FixedBoundaryCut` × `OrderedCutCylinder`)**: at every pinned point
`lower z = upper z`, the normal tube, collapse, and full Thom path of `pkg.stripLift` are
stationary in strip time (F l.223–228, 698–706). -/
theorem stripLift_stationary_at_pin {z : Y} (hpin : lower z = upper z) (s u : unitInterval) :
    ((z, s) ∈ pkg.stripLift.tube ↔ (z, 0) ∈ pkg.stripLift.tube) ∧
      pkg.stripLift.collapse (z, s) = pkg.stripLift.collapse (z, 0) ∧
      pkg.stripLift.path (u, (z, s)) = pkg.stripLift.path (u, (z, 0)) :=
  lift_at_pin F L embed pkg.cont_lower pkg.cont_upper pkg.clear hpin s u

/-- **Cross-leaf (`CutLiftTransport` × `OrderedCutCylinder` × `FixedBoundaryCut`)**: whenever
every strip slice reads the same framed surface `S₀`, the placed strip produces a
`FramedLift.RelativeHomotopy` fixing the entire pinned set `{z | lower z = upper z}`
(F l.223–228, 698–706). -/
def relativeHomotopyFixingPins {S₀ : SurfaceData Y}
    (eqSurface : ∀ t : unitInterval,
      (F.surface.pullback (Subtype.val : F.Exterior → X)).pullback
        (FramedLift.collarSlice (pkg.exteriorMap.comp
          ⟨fun p : unitInterval × Y => (p.2, p.1), continuous_snd.prodMk continuous_fst⟩) t) =
      S₀) :
    let f : C(unitInterval × Y, F.Exterior) :=
      pkg.exteriorMap.comp
        ⟨fun p : unitInterval × Y => (p.2, p.1), continuous_snd.prodMk continuous_fst⟩
    FramedLift.RelativeHomotopy
      ((L.pullback (FramedLift.collarSlice f 0)).recast (eqSurface 0))
      ((L.pullback (FramedLift.collarSlice f 1)).recast (eqSurface 1))
      {z : Y | lower z = upper z} :=
  FramedLift.RelativeHomotopy.ofCollar L
    (pkg.exteriorMap.comp
      ⟨fun p : unitInterval × Y => (p.2, p.1), continuous_snd.prodMk continuous_fst⟩)
    eqSurface {z : Y | lower z = upper z} (fun t z hpin => by
      apply Subtype.ext
      change embed (place lower upper (z, t)) = embed (place lower upper (z, (0 : unitInterval)))
      rw [place_eq_of_pin hpin, place_eq_of_pin hpin])

include pkg in
/-- The normalized strip covers the exact closed physical strip over any base subset `B`
(F l.698–706). -/
theorem image_strip (B : Set Y) :
    place lower upper '' (B ×ˢ Icc 0 1) =
      {p | p.1 ∈ B ∧ lower p.1 ≤ p.2 ∧ p.2 ≤ upper p.1} :=
  image_place_of_le pkg.ordered B

end OrderedCutStripPackage

/-- **Cross-leaf (`FixedBoundaryCut` × `CommonLowerCut`)**: in local Euclidean base coordinates,
pulling back a regular framing along any weakly ordered strip `lower ≤ upper` remains a
submersion at both interior points and pinned boundary points where the end graph is transverse
(F l.692–706). -/
theorem surjective_framing_on_orderedStrip {A N : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup N] [NormedSpace ℝ N] {f g : A → ℝ} (hle : ∀ z, f z ≤ g z)
    (hf : Differentiable ℝ f) (hg : Differentiable ℝ g)
    {L : A × ℝ → N} (hL : Differentiable ℝ L)
    (ambient : ∀ q, Function.Surjective (fderiv ℝ L q))
    (endRank : ∀ z, f z = g z → Function.Surjective (fderiv ℝ (fun w => L (w, f w)) z))
    (p : A × ℝ) :
    Function.Surjective (fderiv ℝ (L ∘ place f g) p) :=
  surjective_framing_place hle (hf p.1) (hg p.1) (hL (place f g p)) (ambient (place f g p))
    (endRank p.1)

end OrderedCutStrip

end OrderedCutCylindersAndRefinements

/-! ### Section 5: Ordered Cut Signs, Bank Decompositions & Marked Pairing Invariance -/

section OrderedCutSignsAndBands

variable {X : ClosedSmooth4} {H : FramedLink → Type} {o : X.Orientation} {c : SurfaceData X}

/-- Two cooriented cuts `lower, upper : Cut X` ordered so that the negative bank grows from
`lower` to `upper` and the positive bank shrinks from `lower` to `upper` (F l.692–706). -/
structure OrderedCutPair (lower upper : Cut X) : Prop where
  /-- Inclusion of negative banks `lower.bank .neg ⊆ upper.bank .neg`. -/
  neg_subset : lower.bank .neg ⊆ upper.bank .neg
  /-- Reverse inclusion of positive banks `upper.bank .pos ⊆ lower.bank .pos`. -/
  pos_subset : upper.bank .pos ⊆ lower.bank .pos

/-- Pointwise inequality `upper.f ≤ lower.f` induces an `OrderedCutPair lower upper`
(for shifted heights `height - t₁` and `height - t₂`, this corresponds to `t₁ ≤ t₂`). -/
theorem OrderedCutPair.of_le {lower upper : Cut X} (h : ∀ x, upper.f x ≤ lower.f x) :
    OrderedCutPair lower upper where
  neg_subset x hx := (h x).trans hx
  pos_subset x hx := hx.trans (h x)

/-- Reflexivity of `OrderedCutPair`. -/
theorem OrderedCutPair.refl (cut : Cut X) : OrderedCutPair cut cut :=
  ⟨Subset.rfl, Subset.rfl⟩

/-- Transitivity of `OrderedCutPair`. -/
theorem OrderedCutPair.trans {lower mid upper : Cut X}
    (h₁ : OrderedCutPair lower mid) (h₂ : OrderedCutPair mid upper) :
    OrderedCutPair lower upper :=
  ⟨h₁.neg_subset.trans h₂.neg_subset, h₂.pos_subset.trans h₁.pos_subset⟩

/-- Full bank decomposition of an `OrderedCutPair` (F l.692–706). -/
theorem OrderedCutPair.bank_decomposition {lower upper : Cut X} (h : OrderedCutPair lower upper) :
    lower.bank .neg ∪ between lower upper = upper.bank .neg ∧
    between lower upper ∪ upper.bank .pos = lower.bank .pos ∧
    lower.bank .neg ∩ between lower upper = lower.Face ∧
    between lower upper ∩ upper.bank .pos = upper.Face :=
  OrderedCutCylinder.bank_decomposition h.neg_subset h.pos_subset

/-- **Transitivity of intervening strips**: if `lower ≤ mid ≤ upper`, then the intervening strip
`between lower upper` decomposes into `between lower mid ∪ between mid upper` glued precisely
along `mid.Face` (F l.692–706). -/
theorem OrderedCutPair.between_trans {lower mid upper : Cut X}
    (h₁ : OrderedCutPair lower mid) (h₂ : OrderedCutPair mid upper) :
    between lower mid ∪ between mid upper = between lower upper ∧
    between lower mid ∩ between mid upper = mid.Face := by
  refine ⟨?_, ?_⟩
  · ext x
    constructor
    · rintro (⟨hl, hm⟩ | ⟨hm, hu⟩)
      · exact ⟨hl, h₂.neg_subset hm⟩
      · exact ⟨h₁.pos_subset hm, hu⟩
    · rintro ⟨hl, hu⟩
      rcases le_total (mid.f x) 0 with hm | hm
      · exact Or.inl ⟨hl, hm⟩
      · exact Or.inr ⟨hm, hu⟩
  · ext x
    constructor
    · rintro ⟨⟨_, hm₁⟩, ⟨hm₂, _⟩⟩
      exact le_antisymm hm₁ hm₂
    · intro hmx
      have hz : mid.f x = 0 := hmx
      exact ⟨⟨h₁.pos_subset hz.ge, hz.le⟩, ⟨hz.ge, h₂.neg_subset hz.le⟩⟩

/-- When `lower = upper`, the intervening strip collapses to `lower.Face`. -/
theorem OrderedCutPair.between_self (cut : Cut X) : between cut cut = cut.Face := by
  ext x
  simp [between, Cut.bank, Cut.Face, le_antisymm_iff, and_comm]

/-- A filling `F` transverse to an ordered pair of cuts whose intervening strip contains no
input ball centers (F l.692–706). -/
structure BallFreeCutStrip (F : Filling H X o c) (lower upper : Cut X) : Prop where
  /-- Ordering of the two cuts. -/
  order : OrderedCutPair lower upper
  /-- Transversality of `F` at the lower cut. -/
  transverse_lower : F.TransverseAt lower
  /-- Transversality of `F` at the upper cut. -/
  transverse_upper : F.TransverseAt upper
  /-- No input ball center lies in `between lower upper`. -/
  centers_clear : ∀ i, F.chart i 0 ∉ between lower upper

namespace BallFreeCutStrip

/-- **Cross-leaf (`OrderedCutCylinder` × `CutLiftTransport`)**: in a `BallFreeCutStrip`, every
closed input ball `F.chart i '' closedBall 0 1` — not merely its center — is completely disjoint
from `between lower upper` (F l.692–701). -/
theorem all_closedBalls_clear {F : Filling H X o c} {lower upper : Cut X}
    (s : BallFreeCutStrip F lower upper) (i : Fin F.n) :
    Disjoint (F.chart i '' closedBall (0 : E4) 1) (between lower upper) := by
  refine Set.disjoint_left.mpr fun x hx hxbet => ?_
  obtain ⟨y, hy, rfl⟩ := hx
  have hlo : F.chart i 0 ∈ lower.bank .pos :=
    (s.transverse_lower.mem_bank_iff i .pos hy).mp hxbet.1
  have hhi : F.chart i 0 ∈ upper.bank .neg :=
    (s.transverse_upper.mem_bank_iff i .neg hy).mp hxbet.2
  exact s.centers_clear i ⟨hlo, hhi⟩

/-- Chaining two adjacent ball-free strips `(lower, mid)` and `(mid, upper)` produces a ball-free
strip `(lower, upper)` (F l.692–706). -/
theorem trans {F : Filling H X o c} {lower mid upper : Cut X}
    (s₁ : BallFreeCutStrip F lower mid) (s₂ : BallFreeCutStrip F mid upper) :
    BallFreeCutStrip F lower upper where
  order := s₁.order.trans s₂.order
  transverse_lower := s₁.transverse_lower
  transverse_upper := s₂.transverse_upper
  centers_clear i hmem := by
    rw [← (s₁.order.between_trans s₂.order).1] at hmem
    exact hmem.elim (s₁.centers_clear i) (s₂.centers_clear i)

/-- Identical ordered lists of bank input balls across a `BallFreeCutStrip` (F l.692–701). -/
theorem restrictBank_balls_eq {F : Filling H X o c} {lower upper : Cut X}
    (s : BallFreeCutStrip F lower upper) (side : Cut.Side) :
    (F.restrictBank s.transverse_lower side).balls =
      (F.restrictBank s.transverse_upper side).balls :=
  OrderedCutCylinder.restrictBank_balls_eq F s.transverse_lower s.transverse_upper
    s.order.neg_subset s.order.pos_subset s.centers_clear side

/-- Identical positive-then-negative bank positions across a `BallFreeCutStrip` (F l.692–701). -/
theorem bankPosition_eq {F : Filling H X o c} {lower upper : Cut X}
    (s : BallFreeCutStrip F lower upper) :
    F.bankPosition lower = F.bankPosition upper :=
  OrderedCutCylinder.bankPosition_eq F s.transverse_lower s.order.pos_subset s.centers_clear

/-- Identical input-ball permutation across a `BallFreeCutStrip` (F l.203–206, 692–701). -/
theorem bankOrder_eq {F : Filling H X o c} {lower upper : Cut X}
    (s : BallFreeCutStrip F lower upper) :
    (F.bankOrder lower).val = (F.bankOrder upper).val :=
  OrderedCutCylinder.bankOrder_eq F s.transverse_lower s.order.pos_subset s.centers_clear

/-- Identical Koszul sign for every homogeneous degree tuple across a `BallFreeCutStrip`
(F l.203–206, 692–706). -/
theorem bankSign_eq {F : Filling H X o c} {lower upper : Cut X}
    (s : BallFreeCutStrip F lower upper) (degree : Fin F.n → ℤ) :
    Lasagna.SignedInputs.sign degree (Equiv.refl _) (F.bankOrder lower).val =
      Lasagna.SignedInputs.sign degree (Equiv.refl _) (F.bankOrder upper).val :=
  OrderedCutCylinder.bankSign_eq F s.transverse_lower s.order.pos_subset s.centers_clear degree

/-- Invariance of the signed bar-cohomology pairing for arbitrary labels across a
`BallFreeCutStrip` (F l.199–209, 692–706). -/
theorem signedPair_eq {k : Type} [Field k] {L : LasagnaTheory k} {T : ThomModel}
    {lower upper : Cut X} {lowerFace : FaceTheory k o lower T}
    {upperFace : FaceTheory k o upper T} {V : Type*} [AddCommGroup V] [Module k V]
    {F : Filling L.algebra.H X o (SurfaceData.empty X)}
    (s : BallFreeCutStrip F lower upper)
    (lift : FramedLift T (F.surface.pullback (Subtype.val : F.Exterior → X)))
    (lowCaps : MarkedCutCaps k L lowerFace) (highCaps : MarkedCutCaps k L upperFace)
    (low : (DGCat.barTensor lowCaps.pos lowCaps.neg).H →ₗ[k] V)
    (high : (DGCat.barTensor highCaps.pos highCaps.neg).H →ₗ[k] V)
    (compare : ∀ (degree : Fin F.n → ℤ)
      (label : ∀ i, L.algebra.grade (F.link i) (degree i)),
      low (lowCaps.pairInCutOrder { F with label := fun i => (label i).val }
        ⟨s.transverse_lower.balls_clear, s.transverse_lower.sheet_transverse⟩ lift) =
      high (highCaps.pairInCutOrder { F with label := fun i => (label i).val }
        ⟨s.transverse_upper.balls_clear, s.transverse_upper.sheet_transverse⟩ lift)) :
    low (lowCaps.pair F s.transverse_lower lift) = high (highCaps.pair F s.transverse_upper lift) :=
  OrderedCutCylinder.signedPair_eq F s.transverse_lower s.transverse_upper s.order.pos_subset
    s.centers_clear lift lowCaps highCaps low high compare

/-- **Cross-leaf (`OrderedCutSigns` × `RelativeCutDescent`)**: if for every homogeneous degree
tuple the two cut-order images in a common bar cohomology are linked by a `MarkedOverlap`, then
the full signed pairings of arbitrary inhomogeneous labels coincide (F l.199–209, 692–708). -/
theorem signedPair_eq_of_markedOverlap {k : Type} [Field k] {L : LasagnaTheory k} {T : ThomModel}
    {base lower upper : Cut X} {baseFace : FaceTheory k o base T}
    {caps : MarkedCutCaps k L baseFace}
    {lowerFace : FaceTheory k o lower T} {upperFace : FaceTheory k o upper T}
    {F : Filling L.algebra.H X o (SurfaceData.empty X)}
    (s : BallFreeCutStrip F lower upper)
    (lift : FramedLift T (F.surface.pullback (Subtype.val : F.Exterior → X)))
    (lowCaps : MarkedCutCaps k L lowerFace) (highCaps : MarkedCutCaps k L upperFace)
    (low : (DGCat.barTensor lowCaps.pos lowCaps.neg).H →ₗ[k]
      (DGCat.barTensor caps.pos caps.neg).H)
    (high : (DGCat.barTensor highCaps.pos highCaps.neg).H →ₗ[k]
      (DGCat.barTensor caps.pos caps.neg).H)
    (overlaps : ∀ (degree : Fin F.n → ℤ)
      (label : ∀ i, L.algebra.grade (F.link i) (degree i)),
      Nonempty (MarkedOverlap (caps := caps)
        (low (lowCaps.pairInCutOrder { F with label := fun i => (label i).val }
          ⟨s.transverse_lower.balls_clear, s.transverse_lower.sheet_transverse⟩ lift))
        (high (highCaps.pairInCutOrder { F with label := fun i => (label i).val }
          ⟨s.transverse_upper.balls_clear, s.transverse_upper.sheet_transverse⟩ lift)))) :
    low (lowCaps.pair F s.transverse_lower lift) = high (highCaps.pair F s.transverse_upper lift) :=
  s.signedPair_eq lift lowCaps highCaps low high fun deg lbl =>
    (overlaps deg lbl).elim MarkedOverlap.value_eq

/-- Chained signed-pairing invariance across two consecutive ball-free strips
`lower ≤ mid ≤ upper` (F l.199–209, 692–706). -/
theorem chain_signedPair_eq {k : Type} [Field k] {L : LasagnaTheory k} {T : ThomModel}
    {lower mid upper : Cut X} {lowerFace : FaceTheory k o lower T}
    {midFace : FaceTheory k o mid T} {upperFace : FaceTheory k o upper T}
    {V : Type*} [AddCommGroup V] [Module k V]
    {F : Filling L.algebra.H X o (SurfaceData.empty X)}
    (s₁ : BallFreeCutStrip F lower mid) (s₂ : BallFreeCutStrip F mid upper)
    (lift : FramedLift T (F.surface.pullback (Subtype.val : F.Exterior → X)))
    (lowCaps : MarkedCutCaps k L lowerFace) (midCaps : MarkedCutCaps k L midFace)
    (highCaps : MarkedCutCaps k L upperFace)
    (low : (DGCat.barTensor lowCaps.pos lowCaps.neg).H →ₗ[k] V)
    (midM : (DGCat.barTensor midCaps.pos midCaps.neg).H →ₗ[k] V)
    (high : (DGCat.barTensor highCaps.pos highCaps.neg).H →ₗ[k] V)
    (c₁ : ∀ (degree : Fin F.n → ℤ) (label : ∀ i, L.algebra.grade (F.link i) (degree i)),
      low (lowCaps.pairInCutOrder { F with label := fun i => (label i).val }
        ⟨s₁.transverse_lower.balls_clear, s₁.transverse_lower.sheet_transverse⟩ lift) =
      midM (midCaps.pairInCutOrder { F with label := fun i => (label i).val }
        ⟨s₁.transverse_upper.balls_clear, s₁.transverse_upper.sheet_transverse⟩ lift))
    (c₂ : ∀ (degree : Fin F.n → ℤ) (label : ∀ i, L.algebra.grade (F.link i) (degree i)),
      midM (midCaps.pairInCutOrder { F with label := fun i => (label i).val }
        ⟨s₂.transverse_lower.balls_clear, s₂.transverse_lower.sheet_transverse⟩ lift) =
      high (highCaps.pairInCutOrder { F with label := fun i => (label i).val }
        ⟨s₂.transverse_upper.balls_clear, s₂.transverse_upper.sheet_transverse⟩ lift)) :
    low (lowCaps.pair F s₁.transverse_lower lift) =
      high (highCaps.pair F s₂.transverse_upper lift) :=
  (s₁.trans s₂).signedPair_eq lift lowCaps highCaps low high fun deg lbl =>
    (c₁ deg lbl).trans (c₂ deg lbl)

end BallFreeCutStrip

/-- **Cross-leaf (`ActualCutBands` × `CutLiftTransport` × `OrderedCutCylinder` ×
`OrderedCutSigns`)**: any two ordered levels `t₁ ≤ t₂` with nonempty fibers in the closed regular
band of a scalar `ActualCutNeighborhoodPackage` form a `BallFreeCutStrip` for `pkg.moved`.
Consequently all closed input balls clear the intervening strip, and bank enumerations and Koszul
signs are constant across the entire regular cut band (F l.692–709). -/
theorem ActualCutNeighborhoodPackage.ballFreeCutStrip_of_le {F : Filling H X o c}
    {height : X → ℝ} {U : Set ℝ} (pkg : ActualCutNeighborhoodPackage F height U)
    (hh : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ height)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ closedBall pkg.center pkg.radius)
    (ht₂ : t₂ ∈ closedBall pkg.center pkg.radius) (hle : t₁ ≤ t₂)
    (hne₁ : ∃ x, height x = t₁) (hne₂ : ∃ x, height x = t₂) :
    BallFreeCutStrip pkg.moved (pkg.cutAt hh ht₁ hne₁) (pkg.cutAt hh ht₂ hne₂) where
  order := OrderedCutPair.of_le fun x => by
    change height x - t₂ ≤ height x - t₁
    linarith
  transverse_lower := pkg.transverseAt_cutAt hh ht₁ hne₁
  transverse_upper := pkg.transverseAt_cutAt hh ht₂ hne₂
  centers_clear i hmem := by
    have h1 : t₁ ≤ height (pkg.moved.chart i 0) := sub_nonneg.mp hmem.1
    have h2 : height (pkg.moved.chart i 0) ≤ t₂ := sub_nonpos.mp hmem.2
    have hball₁ : pkg.center - pkg.radius ≤ t₁ := (Real.closedBall_eq_Icc ▸ ht₁).1
    have hball₂ : t₂ ≤ pkg.center + pkg.radius := (Real.closedBall_eq_Icc ▸ ht₂).2
    have hmid : height (pkg.moved.chart i 0) ∈ closedBall pkg.center pkg.radius :=
      Real.closedBall_eq_Icc ▸ ⟨hball₁.trans h1, h2.trans hball₂⟩
    exact (pkg.regular_in_ball _ hmid).2.2
      ⟨pkg.moved.chart i 0, mem_iUnion.mpr ⟨i, 0, mem_closedBall_self zero_le_one, rfl⟩, rfl⟩

end OrderedCutSignsAndBands

/-! ### Section 6: Moving Traces, Spatial Rebasing, Slab Pasting & Realized Cut Joins -/

section MovingTracesAndSlabPasting

section SpatialTransportCalculus

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Rebasing a `SpatialTransport` at its own base height `a` leaves every spatial
diffeomorphism unchanged (F l.587–598). -/
theorem spatialTransport_rebase_self_apply {a : ℝ} {C : Set V}
    (P : SpatialTransport V a C) (t : ℝ) (y : V) :
    (P.rebase a).motion t y = P.motion t y := by
  have hsymm : (P.motion a).symm y = y :=
    (P.motion a).injective ((P.motion a).apply_symm_apply y |>.trans (P.at_base y).symm)
  exact congrArg (P.motion t : V → V) hsymm

/-- **Cocycle law for spatial rebasing**: rebasing `P` at `m₁` and then at `m₂` yields the exact
same spatial diffeomorphism family as rebasing directly at `m₂` (F l.587–598). -/
theorem spatialTransport_rebase_rebase_apply {a : ℝ} {C : Set V}
    (P : SpatialTransport V a C) (m₁ m₂ t : ℝ) (y : V) :
    ((P.rebase m₁).rebase m₂).motion t y = (P.rebase m₂).motion t y := by
  change (P.rebase m₁).motion t (((P.rebase m₁).motion m₂).symm y) =
    P.motion t ((P.motion m₂).symm y)
  simp [SpatialTransport.rebase, Diffeomorph.symm_trans', Diffeomorph.coe_trans]

/-- At the base height `a`, `sectionAt (P.movingTrace S) a` recovers `S` identically, including
all off-carrier values of `S.f` (F l.587–598). -/
theorem sectionAt_movingTrace_at_base {a : ℝ} {C : Set V}
    (P : SpatialTransport V a C) (S : SurfaceData V) :
    sectionAt (P.movingTrace S) a = S := by
  have hsymm (y : V) : (P.motion a).symm y = y :=
    (P.motion a).injective ((P.motion a).apply_symm_apply y |>.trans (P.at_base y).symm)
  cases S with
  | mk carrier f =>
    simp only [sectionAt, SpatialTransport.movingTrace, SurfaceData.mk.injEq]
    exact ⟨Set.ext fun y => by simp [hsymm y], funext fun y => congrArg f (hsymm y)⟩

/-- Rebasing preserves every spatial section `sectionAt _ t` of a moving trace (F l.587–598). -/
theorem sectionAt_movingTrace_rebase {a : ℝ} {C : Set V}
    (P : SpatialTransport V a C) (S : SurfaceData V) (m t : ℝ) :
    sectionAt ((P.rebase m).movingTrace (sectionAt (P.movingTrace S) m)) t =
      sectionAt (P.movingTrace S) t :=
  congrArg (fun U => sectionAt U t) (P.movingTrace_rebase S m)

/-- **Cross-leaf (`MovingTraceRecut` × `RealizedCutJoins`)**: whenever the spatial profile `S` is
locally the zero sheet of `S.f`, the moving continuation `P.movingTrace S` satisfies
`PaddedMovieSeam.HasZeroSheetAtCut` at every height `m` (F l.587–598, 698–713). -/
theorem movingTrace_hasZeroSheetAtCut {a : ℝ} {C : Set V}
    (P : SpatialTransport V a C) (S : SurfaceData V) (m : ℝ)
    (hS : ∀ᶠ y in 𝓝ˢ S.carrier, y ∈ S.carrier ↔ S.f y = 0) :
    PaddedMovieSeam.HasZeroSheetAtCut (P.movingTrace S) m := by
  let g : SlabSpace V → V := fun p => (P.motion p.1).symm p.2
  have hg : Continuous g := P.smooth_symm.continuous
  obtain ⟨W, hW, hSW, hzero⟩ := eventually_nhdsSet_iff_exists.mp hS
  refine eventually_nhdsSet_iff_exists.mpr ⟨g ⁻¹' W, hW.preimage hg, ?_, fun p hp => hzero (g p) hp⟩
  intro p hp
  exact hSW hp.1

/-- **Cross-leaf (`MovingTraceRecut` × `RealizedCutJoins`)**: two rebased continuations of a
`SpatialTransport` at cuts `l` and `m` admit a genuine `PaddedMovieSeam` at height `m`
(F l.596–598, 698–713). -/
def paddedMovieSeamOfRebase {a : ℝ} {C : Set V}
    (P : SpatialTransport V a C) (S : SurfaceData V) (l m : ℝ)
    (hS : ∀ᶠ y in 𝓝ˢ S.carrier, y ∈ S.carrier ↔ S.f y = 0) :
    PaddedMovieSeam
      ((P.rebase l).movingTrace (sectionAt (P.movingTrace S) l))
      ((P.rebase m).movingTrace (sectionAt (P.movingTrace S) m)) m := by
  have hl := P.movingTrace_rebase S l
  have hm := P.movingTrace_rebase S m
  rw [hl, hm]
  exact PaddedMovieSeam.ofCutGerm (SurfaceData.SameGerm.refl _)
    (movingTrace_hasZeroSheetAtCut P S m hS) (movingTrace_hasZeroSheetAtCut P S m hS)

/-- Packaged recut realization for a `RegularSlabProduct` on any subband `[l, r] ⊆ [a, b]`
(F l.587–598, 692–700). -/
structure RegularSlabRecutPackage {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} {f : M → ℝ} {a b : ℝ}
    {e : M → SlabSpace V} {normal : SlabSpace V → E2}
    {D : RegularSlabFlow I f a b} {C : Set V}
    (P : RegularSlabProduct e normal D C) (hab : a ≤ b) (l r : ℝ) where
  /-- Relative slab realization from the rebased lower section to `embeddedSlab e normal f l r`. -/
  realization :
    let U := (P.spatial.clocked P.clock hab).movingTrace
      (RegularSlabProduct.lowerSection e normal f a)
    RelativeSlabRealization (productTrace (sectionAt U l) (Icc l r))
      (embeddedSlab e normal f l r) (univ ×ˢ C)

/-- Construct a `RegularSlabRecutPackage` on any subband `[l, r] ⊆ [a, b]` (F l.587–598). -/
theorem exists_regularSlabRecutPackage {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} {f : M → ℝ} {a b : ℝ} {e : M → SlabSpace V}
    {normal : SlabSpace V → E2} {D : RegularSlabFlow I f a b} {C : Set V}
    (P : RegularSlabProduct e normal D C)
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hab : a ≤ b) (hheight : ∀ x, (e x).1 = f x)
    {l r : ℝ} (hl : a ≤ l) (hr : r ≤ b) :
    Nonempty (RegularSlabRecutPackage P hab l r) := by
  obtain ⟨g⟩ := P.exists_recut hf hab hheight hl hr
  exact ⟨⟨g⟩⟩

/-- Splitting a subband `[l, r] ⊆ [a, b]` at an intermediate cut `m ∈ [l, r]` yields two
`RegularSlabRecutPackage`s whose target embedded slabs paste at `m` (F l.587–598, 692–700). -/
theorem exists_regularSlabRecut_split {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} {f : M → ℝ} {a b : ℝ} {e : M → SlabSpace V}
    {normal : SlabSpace V → E2} {D : RegularSlabFlow I f a b} {C : Set V}
    (P : RegularSlabProduct e normal D C)
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hab : a ≤ b) (hheight : ∀ x, (e x).1 = f x)
    {l m r : ℝ} (hl : a ≤ l) (hlm : l ≤ m) (hmr : m ≤ r) (hr : r ≤ b) :
    Nonempty (RegularSlabRecutPackage P hab l m) ∧
    Nonempty (RegularSlabRecutPackage P hab m r) ∧
    SurfaceData.Pastes (embeddedSlab e normal f l r)
      (embeddedSlab e normal f l m) (embeddedSlab e normal f m r) := by
  refine ⟨exists_regularSlabRecutPackage P hf hab hheight hl (hmr.trans hr),
    exists_regularSlabRecutPackage P hf hab hheight (hl.trans hlm) hr, ?_⟩
  have h1 : traceOn (embeddedSlab e normal f l r) (Icc l r) = embeddedSlab e normal f l r := by
    rw [traceOn, restrictLevels_embeddedSlab hheight _ Subset.rfl]; rfl
  have h2 : traceOn (embeddedSlab e normal f l r) (Icc l m) = embeddedSlab e normal f l m := by
    rw [traceOn, restrictLevels_embeddedSlab hheight _ (Icc_subset_Icc le_rfl hmr)]; rfl
  have h3 : traceOn (embeddedSlab e normal f l r) (Icc m r) = embeddedSlab e normal f m r := by
    rw [traceOn, restrictLevels_embeddedSlab hheight _ (Icc_subset_Icc hlm le_rfl)]; rfl
  simpa only [h1, h2, h3] using pastes_traceOn (embeddedSlab e normal f l r) hlm hmr

end SpatialTransportCalculus

section MovingSeamPasting

/-- Joining identical maps via `joinByHeight` returns the map unchanged. -/
theorem joinByHeight_self {X Y : Type*} (height : X → ℝ) (m : ℝ) (f : X → Y) :
    joinByHeight height m f f = f := by
  funext x
  simp only [joinByHeight, ite_self]

/-- Pointwise evaluation of `joinByHeight` at or below the cut height `m`. -/
theorem joinByHeight_of_le {X Y : Type*} {height : X → ℝ} {m : ℝ} {f g : X → Y}
    {x : X} (hx : height x ≤ m) :
    joinByHeight height m f g x = f x :=
  ite_eq_left hx

/-- Pointwise evaluation of `joinByHeight` strictly above the cut height `m`. -/
theorem joinByHeight_of_gt {X Y : Type*} {height : X → ℝ} {m : ℝ} {f g : X → Y}
    {x : X} (hx : m < height x) :
    joinByHeight height m f g x = g x :=
  ite_eq_right hx.not_ge

/-- On an overlap collar `height ⁻¹' Ioo lo hi` where `f` and `g` coincide, `joinByHeight`
equals both `f` and `g` (F l.698–713). -/
theorem joinByHeight_eqOn_overlap {X Y : Type*} {height : X → ℝ} {lo m hi : ℝ} {f g : X → Y}
    (h : EqOn f g (height ⁻¹' Ioo lo hi)) {x : X} (hx : height x ∈ Ioo lo hi) :
    joinByHeight height m f g x = f x ∧ joinByHeight height m f g x = g x := by
  by_cases hle : height x ≤ m
  · exact ⟨ite_eq_left hle, (ite_eq_left hle).trans (h hx)⟩
  · exact ⟨(ite_eq_right hle).trans (h hx).symm, ite_eq_right hle⟩

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Packaged moving-seam pasting of two `RelativeSlabRealization`s agreeing on an open moving
collar `p.1 - offset t ∈ Ioo lo hi` (F l.596–601, 698–713). -/
structure MovingSeamPastePackage {S L R T L' R' : SurfaceData (SlabSpace V)}
    {C : Set (SlabSpace V)} (l : RelativeSlabRealization L L' C)
    (r : RelativeSlabRealization R R' C) (m : ℝ) where
  /-- Lower collar margin strictly below `m`. -/
  lo : ℝ
  /-- Upper collar margin strictly above `m`. -/
  hi : ℝ
  /-- Continuous moving-seam offset vanishing at final time `1`. -/
  offset : unitInterval → ℝ
  /-- Continuity of `offset`. -/
  continuous_offset : Continuous offset
  /-- The seam lands at the exact physical cut `m` at `t = 1`. -/
  offset_one : offset 1 = 0
  /-- Strict margin `lo < m`. -/
  lo_lt : lo < m
  /-- Strict margin `m < hi`. -/
  lt_hi : m < hi
  /-- Agreement of the two ambient paths throughout the moving open collar. -/
  agrees : ∀ t p, p.1 - offset t ∈ Ioo lo hi → l.motion (t, p) = r.motion (t, p)
  /-- Lower piece sits at or below height `m`. -/
  left_below : L.carrier ⊆ Prod.fst ⁻¹' Iic m
  /-- Upper piece sits at or above height `m`. -/
  right_above : R.carrier ⊆ Prod.fst ⁻¹' Ici m
  /-- Source surface pasting witness. -/
  pastes_source : SurfaceData.Pastes S L R
  /-- Target surface pasting witness. -/
  pastes_target : SurfaceData.Pastes T L' R'

namespace MovingSeamPastePackage

variable {S L R T L' R' : SurfaceData (SlabSpace V)} {C : Set (SlabSpace V)}
  {l : RelativeSlabRealization L L' C} {r : RelativeSlabRealization R R' C} {m : ℝ}
  (pkg : MovingSeamPastePackage (S := S) (T := T) l r m)

/-- The glued `RelativeSlabRealization S T C` constructed by `pasteMoving` (F l.596–601). -/
def pasted : RelativeSlabRealization S T C :=
  l.pasteMoving r pkg.offset pkg.continuous_offset pkg.offset_one pkg.lo_lt pkg.lt_hi
    pkg.agrees pkg.left_below pkg.right_above pkg.pastes_source pkg.pastes_target

/-- The support of the glued realization is `l.support ∪ r.support`. -/
theorem pasted_support : pkg.pasted.support = l.support ∪ r.support := rfl

/-- At final time `t = 1`, the glued diffeomorphism evaluates to `joinByHeight Prod.fst m`
of the two final diffeomorphisms (F l.698–713). -/
theorem pasted_final_apply (p : SlabSpace V) :
    pkg.pasted.motion.final p =
      joinByHeight Prod.fst m (fun x => l.motion.final x) (fun x => r.motion.final x) p := by
  have h := l.joinMotion_apply r pkg.offset pkg.continuous_offset pkg.lo_lt pkg.lt_hi pkg.agrees 1 p
  simpa only [pasted, RelativeSlabRealization.pasteMoving, Diffeotopy.final_apply,
    pkg.offset_one, sub_zero] using (Diffeotopy.final_apply _ p).trans h

/-- Below the seam `m`, the glued final diffeomorphism coincides with `l.motion.final`. -/
theorem pasted_final_left {p : SlabSpace V} (hp : p.1 ≤ m) :
    pkg.pasted.motion.final p = l.motion.final p :=
  (pkg.pasted_final_apply p).trans (joinByHeight_of_le hp)

/-- Strictly above the seam `m`, the glued final diffeomorphism coincides with `r.motion.final`. -/
theorem pasted_final_right {p : SlabSpace V} (hp : m < p.1) :
    pkg.pasted.motion.final p = r.motion.final p :=
  (pkg.pasted_final_apply p).trans (joinByHeight_of_gt hp)

end MovingSeamPastePackage

/-- Round-trip invariance of `MovieTrace.Subdivision.pasteMoving`: recutting a realization `g`
along any subdivision `sub` and re-pasting across any continuous moving seam `offset` with
`offset 1 = 0` recovers `g.motion` identically (F l.596–601, 692–700). -/
theorem subdivision_realize_pasteMoving_roundtrip {R : Type*} [CommRing R] {P : Gl2.Pigments R}
    {k Label : Type*} {T : LocalTemplates P k Label} {C₀ : Type} {B : DiagramBoundary C₀}
    {G : MovieTrace T V} {a m b lo hi : ℝ} {D E F : FramedDiagram P k B}
    {whole : FramedMovie T D F} {left : FramedMovie T D E} {right : FramedMovie T E F}
    {C : Set (SlabSpace V)} {U : SurfaceData (SlabSpace V)}
    (sub : G.Subdivision a m b whole left right)
    (g : RelativeSlabRealization (G.trace a b whole) U C)
    (offset : unitInterval → ℝ) (hc : Continuous offset) (hc₁ : offset 1 = 0)
    (hlo : lo < m) (hhi : m < hi) :
    (sub.pasteMoving (sub.realize g).1 (sub.realize g).2 offset hc hc₁ hlo hhi
      (fun _ _ _ => rfl)).motion = g.motion :=
  sub.pasteMoving_realize_motion g offset hc hc₁ hlo hhi

end MovingSeamPasting

section RealizedCutJoinsUnification

variable {V : Type} [NormedAddCommGroup V]

/-- Symmetry of `PaddedMovieSeam`: swapping left and right extensions retains the exact same
open padding neighborhood (F l.596–598, 698–713). -/
def paddedMovieSeamSymm {L R : SurfaceData (SlabSpace V)} {m : ℝ}
    (seam : PaddedMovieSeam L R m) : PaddedMovieSeam R L m where
  padding := seam.padding
  covers _ hp := seam.covers ⟨hp.1.symm, hp.2⟩
  agrees p hp := ⟨(seam.agrees p hp).1.symm, (seam.agrees p hp).2.symm⟩

/-- Symmetric right-extension preservation of `HasZeroSheetAtCut` under `joinTrace`
(F l.698–713). -/
theorem join_hasZeroSheetAtCut_right {L R : SurfaceData (SlabSpace V)} {m : ℝ}
    (seam : PaddedMovieSeam L R m) (hR : PaddedMovieSeam.HasZeroSheetAtCut R m) :
    PaddedMovieSeam.HasZeroSheetAtCut (joinTrace L R m) m := by
  have hcut : (traceOn L {m}).carrier = (traceOn R {m}).carrier := seam.atCut.1
  have hL : PaddedMovieSeam.HasZeroSheetAtCut L m := by
    have hpad : ∀ᶠ p in 𝓝ˢ (traceOn L {m}).carrier, p ∈ seam.padding :=
      seam.padding.isOpen.mem_nhdsSet.mpr fun _ hp => seam.covers ⟨Or.inl hp.1, hp.2⟩
    have hR' : ∀ᶠ p in 𝓝ˢ (traceOn L {m}).carrier, p ∈ R.carrier ↔ R.f p = 0 := hcut ▸ hR
    exact (hpad.and hR').mono fun p ⟨hp, hr⟩ =>
      (seam.agrees p hp).1.trans (hr.trans ((seam.agrees p hp).2 ▸ Iff.rfl))
  exact seam.join_hasZeroSheetAtCut hL

/-- Packaged collared realized cut join uniting `RealizedCutJoins` with `TraceAssembly` and
`MovingSlabPasting` (F l.596–601, 698–713). -/
structure RealizedCutSeamPackage [NormedSpace ℝ V] {R : Type*} [CommRing R] {P : Gl2.Pigments R}
    {k Label : Type*} {T : LocalTemplates P k Label} {C : Type} {B : DiagramBoundary C}
    {D E F : FramedDiagram P k B} {M : Type*} (G : MovieTrace.Templates T V)
    (l : FramedMovie T D E) (r : FramedMovie T E F)
    (e : M → SlabSpace V) (f : M → ℝ) (normal : SlabSpace V → E2)
    (protectedSet : Set (SlabSpace V)) (a m b : ℝ) where
  /-- Cut height equals `m`. -/
  cut_eq : G.cut a b l r = m
  /-- Lower ordering `a ≤ m`. -/
  ham : a ≤ m
  /-- Upper ordering `m ≤ b`. -/
  hmb : m ≤ b
  /-- Height compatibility `(e x).1 = f x`. -/
  height_eq : ∀ x, (e x).1 = f x
  /-- Collared realization of the lower clip. -/
  leftReal : CollaredSlabRealization ((MovieTrace.ofTemplates G).trace a m l)
    (embeddedSlab e normal f a m) protectedSet a m
  /-- Collared realization of the upper clip. -/
  rightReal : CollaredSlabRealization ((MovieTrace.ofTemplates G).trace m b r)
    (embeddedSlab e normal f m b) protectedSet m b
  /-- Zero-sheet property of the lower extended clip at `m`. -/
  zeroSheet_left : PaddedMovieSeam.HasZeroSheetAtCut (G.extend a m l) m
  /-- Zero-sheet property of the upper extended clip at `m`. -/
  zeroSheet_right : PaddedMovieSeam.HasZeroSheetAtCut (G.extend m b r) m

namespace RealizedCutSeamPackage

variable [NormedSpace ℝ V] {R : Type*} [CommRing R] {P : Gl2.Pigments R}
  {k Label : Type*} {T : LocalTemplates P k Label} {C : Type} {B : DiagramBoundary C}
  {D E F : FramedDiagram P k B} {M : Type*} {G : MovieTrace.Templates T V}
  {l : FramedMovie T D E} {r : FramedMovie T E F}
  {e : M → SlabSpace V} {f : M → ℝ} {normal : SlabSpace V → E2}
  {protectedSet : Set (SlabSpace V)} {a m b : ℝ}
  (pkg : RealizedCutSeamPackage G l r e f normal protectedSet a m b)

/-- The derived `PaddedMovieSeam` at height `m` (F l.596–601, 698–713). -/
def seam : PaddedMovieSeam (G.extend a m l) (G.extend m b r) m :=
  G.realizedCutSeam l r pkg.ham pkg.hmb pkg.height_eq pkg.leftReal pkg.rightReal
    pkg.zeroSheet_left pkg.zeroSheet_right

include pkg in
/-- The derived `MovieTrace.Subdivision` certificate for `.then l r` (F l.596–601, 692–713). -/
theorem subdivision : (MovieTrace.ofTemplates G).Subdivision a m b (.then l r) l r :=
  G.subdivision_of_realized_cut l r pkg.cut_eq pkg.ham pkg.hmb pkg.height_eq
    pkg.leftReal pkg.rightReal pkg.zeroSheet_left pkg.zeroSheet_right

include pkg in
/-- The joined extension preserves `HasZeroSheetAtCut` at height `m` (F l.698–713). -/
theorem joined_hasZeroSheet :
    PaddedMovieSeam.HasZeroSheetAtCut
      (joinTrace (G.extend a m l) (G.extend m b r) m) m :=
  pkg.seam.join_hasZeroSheetAtCut pkg.zeroSheet_left

/-- **Cross-leaf (`RealizedCutJoins` × `MovingSlabPasting`)**: given two `RelativeSlabRealization`s
of the lower and upper clips that agree on a moving collar around `m`, paste them into a
`RelativeSlabRealization` of the composite `.then l r` (F l.596–601, 692–713). -/
def pasteMoving {lo hi : ℝ} {U : SurfaceData (SlabSpace V)} {K : Set (SlabSpace V)}
    (leftRel : RelativeSlabRealization ((MovieTrace.ofTemplates G).trace a m l)
      (traceOn U (Icc a m)) K)
    (rightRel : RelativeSlabRealization ((MovieTrace.ofTemplates G).trace m b r)
      (traceOn U (Icc m b)) K)
    (offset : unitInterval → ℝ) (hc : Continuous offset) (hc₁ : offset 1 = 0)
    (hlo : lo < m) (hhi : m < hi)
    (h : ∀ t p, p.1 - offset t ∈ Ioo lo hi → leftRel.motion (t, p) = rightRel.motion (t, p)) :
    RelativeSlabRealization ((MovieTrace.ofTemplates G).trace a b (.then l r))
      (traceOn U (Icc a b)) K :=
  pkg.subdivision.pasteMoving leftRel rightRel offset hc hc₁ hlo hhi h

end RealizedCutSeamPackage

end RealizedCutJoinsUnification

end MovingTracesAndSlabPasting

/-! ### Section 7: Event Endpoint Recuts & Signed Moving Cut Cylinders -/

section EventEndpointRecutsAndMovingCylinders

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

section EventRecutUnification

variable {R : Type*} [CommRing R] {P : Gl2.Pigments R} {k Label : Type*}
  {T : LocalTemplates P k Label} {C₀ : Type} {B : DiagramBoundary C₀}
  {G : MovieTrace T V} {a m c b : ℝ} {D E F H : FramedDiagram P k B}

/-- **Cross-leaf (`EventEndpointRecut` × `MovingSlabPasting`)**: cutting a calibrated lower tail
at `m ≤ c` produces a subdivision supporting moving-seam pasting of the new prefix and suffix
realizations (F l.582–601, 692–700). -/
def pasteMovingAfterCutBefore {whole : FramedMovie T D H} {lower : FramedMovie T D F}
    {upper : FramedMovie T F H} {prefixClip : FramedMovie T D E}
    {middle : FramedMovie T E F} {suffixClip : FramedMovie T E H}
    {lo hi : ℝ} {U : SurfaceData (SlabSpace V)} {C : Set (SlabSpace V)}
    (old : G.Subdivision a c b whole lower upper)
    (lower_cut : G.Subdivision a m c lower prefixClip middle)
    (suffix_seam : G.Subdivision m c b suffixClip middle upper)
    (l : RelativeSlabRealization (G.trace a m prefixClip) (traceOn U (Icc a m)) C)
    (r : RelativeSlabRealization (G.trace m b suffixClip) (traceOn U (Icc m b)) C)
    (offset : unitInterval → ℝ) (hc : Continuous offset) (hc₁ : offset 1 = 0)
    (hlo : lo < m) (hhi : m < hi)
    (h : ∀ t p, p.1 - offset t ∈ Ioo lo hi → l.motion (t, p) = r.motion (t, p)) :
    RelativeSlabRealization (G.trace a b whole) (traceOn U (Icc a b)) C :=
  (old.cut_before lower_cut suffix_seam).pasteMoving l r offset hc hc₁ hlo hhi h

/-- **Cross-leaf (`EventEndpointRecut` × `MovingSlabPasting`)**: cutting a calibrated upper tail
at `c ≤ m` produces a subdivision supporting moving-seam pasting of the new prefix and suffix
realizations (F l.582–601, 692–700). -/
def pasteMovingAfterCutAfter {whole : FramedMovie T D H} {lower : FramedMovie T D E}
    {upper : FramedMovie T E H} {middle : FramedMovie T E F}
    {suffixClip : FramedMovie T F H} {prefixClip : FramedMovie T D F}
    {lo hi : ℝ} {U : SurfaceData (SlabSpace V)} {C : Set (SlabSpace V)}
    (old : G.Subdivision a c b whole lower upper)
    (upper_cut : G.Subdivision c m b upper middle suffixClip)
    (prefix_seam : G.Subdivision a c m prefixClip lower middle)
    (l : RelativeSlabRealization (G.trace a m prefixClip) (traceOn U (Icc a m)) C)
    (r : RelativeSlabRealization (G.trace m b suffixClip) (traceOn U (Icc m b)) C)
    (offset : unitInterval → ℝ) (hc : Continuous offset) (hc₁ : offset 1 = 0)
    (hlo : lo < m) (hhi : m < hi)
    (h : ∀ t p, p.1 - offset t ∈ Ioo lo hi → l.motion (t, p) = r.motion (t, p)) :
    RelativeSlabRealization (G.trace a b whole) (traceOn U (Icc a b)) C :=
  (old.cut_after upper_cut prefix_seam).pasteMoving l r offset hc hc₁ hlo hhi h

/-- **Cross-leaf (`RealizedCutJoins` × `EventEndpointRecut`)**: given a collared realized cut
join for the suffix seam `.then middle upper`, cutting the lower tail at `m` yields a full
subdivision of `.then lower upper` into `prefixClip` and `.then middle upper` (F l.582–601,
692–713). -/
theorem subdivision_cut_before_of_realized {M : Type*} {G : MovieTrace.Templates T V}
    {lower : FramedMovie T D F} {upper : FramedMovie T F H}
    {prefixClip : FramedMovie T D E} {middle : FramedMovie T E F}
    {e : M → SlabSpace V} {f : M → ℝ} {normal : SlabSpace V → E2}
    {protectedSet : Set (SlabSpace V)}
    (old : (MovieTrace.ofTemplates G).Subdivision a c b (.then lower upper) lower upper)
    (lower_cut : (MovieTrace.ofTemplates G).Subdivision a m c lower prefixClip middle)
    (suffixReal : RealizedCutSeamPackage G middle upper e f normal protectedSet m c b) :
    (MovieTrace.ofTemplates G).Subdivision a m b (.then lower upper) prefixClip
      (.then middle upper) :=
  old.cut_before lower_cut suffixReal.subdivision

/-- **Cross-leaf (`RealizedCutJoins` × `EventEndpointRecut`)**: given a collared realized cut
join for the prefix seam `.then lower middle`, cutting the upper tail at `m` yields a full
subdivision of `.then lower upper` into `.then lower middle` and `suffixClip` (F l.582–601,
692–713). -/
theorem subdivision_cut_after_of_realized {M : Type*} {G : MovieTrace.Templates T V}
    {lower : FramedMovie T D E} {upper : FramedMovie T E H}
    {middle : FramedMovie T E F} {suffixClip : FramedMovie T F H}
    {e : M → SlabSpace V} {f : M → ℝ} {normal : SlabSpace V → E2}
    {protectedSet : Set (SlabSpace V)}
    (old : (MovieTrace.ofTemplates G).Subdivision a c b (.then lower upper) lower upper)
    (upper_cut : (MovieTrace.ofTemplates G).Subdivision c m b upper middle suffixClip)
    (prefixReal : RealizedCutSeamPackage G lower middle e f normal protectedSet a c m) :
    (MovieTrace.ofTemplates G).Subdivision a m b (.then lower upper) (.then lower middle)
      suffixClip :=
  old.cut_after upper_cut prefixReal.subdivision

/-- If every elementary `step` preserves the evaluated chain map up to `Cx.Homotopic`, then
`FramedMovie.compare_cut_before` induces a chain homotopy between the old and recut composite
movies (F l.582–601, 692–700). -/
theorem rawMap_homotopic_of_eqvGen {R : Type} [CommRing R] {P : Gl2.Pigments R}
    {k Label : Type} [CommRing k] [Algebra k R] [Invertible (2 : R)]
    {T : LocalTemplates P k Label} {C₀ : Type} {B : DiagramBoundary C₀}
    {step : ∀ {D F : FramedDiagram P k B}, FramedMovie T D F → FramedMovie T D F → Prop}
    (eventMap : ∀ {C : Type} {D E : Diagram P k C},
      TemplateEvent T D E → (D.complex ⟶ E.complex))
    (sound : ∀ {D F : FramedDiagram P k B} {u v : FramedMovie T D F},
      step u v → Cx.Homotopic (u.rawMap eventMap) (v.rawMap eventMap))
    {D F : FramedDiagram P k B} {u v : FramedMovie T D F}
    (h : Relation.EqvGen step u v) :
    Cx.Homotopic (u.rawMap eventMap) (v.rawMap eventMap) :=
  Relation.EqvGen.rec
    (fun _ _ hr => sound hr)
    (fun _ => Cx.Homotopic.refl _)
    (fun _ _ _ ih => ih.symm)
    (fun _ _ _ _ _ ih₁ ih₂ => ih₁.trans ih₂) h

/-- Two arbitrary finite subdivisions of a moving spatial transport produce identical
`ProductCuts.movingTrace` surfaces (F l.596–598, 692–700). -/
theorem productCuts_movingTrace_eq_between {a l r : ℝ} {C : Set V}
    (P : SpatialTransport V a C) (S : SurfaceData V)
    (cuts₁ cuts₂ : FramedMovie.ProductCuts l r) :
    cuts₁.movingTrace P S = cuts₂.movingTrace P S :=
  (cuts₁.movingTrace_eq P S).trans (cuts₂.movingTrace_eq P S).symm

/-- Associativity of `ProductCuts.movingTrace` under splitting `[l, r]` at two ordered cuts
`l ≤ m₁ ≤ m₂ ≤ r` (F l.596–598, 692–700). -/
theorem productCuts_movingTrace_split_assoc {a l m₁ m₂ r : ℝ} {C : Set V}
    (P : SpatialTransport V a C) (S : SurfaceData V)
    (c₁ : FramedMovie.ProductCuts l m₁) (c₂ : FramedMovie.ProductCuts m₁ m₂)
    (c₃ : FramedMovie.ProductCuts m₂ r) :
    (FramedMovie.ProductCuts.split (FramedMovie.ProductCuts.split c₁ c₂) c₃).movingTrace P S =
      (FramedMovie.ProductCuts.split c₁ (FramedMovie.ProductCuts.split c₂ c₃)).movingTrace P S :=
  productCuts_movingTrace_eq_between P S _ _

end EventRecutUnification

section SignedMovingCutCylinders

variable {R : Type} [CommRing R] {P : Gl2.Pigments R} {k Label : Type}
  [CommRing k] [Algebra k R] [Invertible (2 : R)]
  {T : LocalTemplates P k Label} {C₀ : Type} {B : DiagramBoundary C₀}

/-- Packaged calibrated moving planar track unifying `MovingTraceRecut` and `MovingCutCylinders`
(F l.582–601, 1272–1283). -/
structure CalibratedMovingTrackPackage (G : MovieTrace T V) (B : DiagramBoundary C₀)
    {a : ℝ} {C : Set V} (motion : SpatialTransport V a C) (profile : SurfaceData V)
    (reference : Diagram P k C₀)
    (eventMap : ∀ {C : Type} {D E : Diagram P k C},
      TemplateEvent T D E → (D.complex ⟶ E.complex)) where
  /-- The placed planar track calibrated against `G`. -/
  track : PlacedPlanarTrack G B motion profile
  /-- Finite recut programs anchoring every level to `reference`. -/
  anchor : ∀ t, MovieTool.Recut reference (track.diagram t).diagram
  /-- Calibration of each planar clip against its finite recut cylinder. -/
  calibrated : ∀ (l r : ℝ) (h : l ≤ r),
    Cx.Homotopic ((track.read h).rawMap eventMap) (track.cutCylinder anchor h).algebra.iso.hom

namespace CalibratedMovingTrackPackage

variable {G : MovieTrace T V} {a : ℝ} {C : Set V}
  {motion : SpatialTransport V a C} {profile : SurfaceData V}
  {reference : Diagram P k C₀}
  {eventMap : ∀ {C : Type} {D E : Diagram P k C},
    TemplateEvent T D E → (D.complex ⟶ E.complex)}
  (pkg : CalibratedMovingTrackPackage G B motion profile reference eventMap)

/-- The degenerate cut cylinder from a level `t` to itself evaluates to the identity morphism
(F l.582–601). -/
theorem cutCylinder_id (t : ℝ) :
    (pkg.track.cutCylinder pkg.anchor (le_refl t)).algebra.iso.hom = 𝟙 _ := by
  simp [PlacedPlanarTrack.cutCylinder, MovieTool.Recut.iso]

/-- Three-way associativity of cut-cylinder composition across `l ≤ m₁ ≤ m₂ ≤ r`
(F l.582–601). -/
theorem cutCylinder_comp_three {l m₁ m₂ r : ℝ} (h₁ : l ≤ m₁) (h₂ : m₁ ≤ m₂) (h₃ : m₂ ≤ r) :
    (pkg.track.cutCylinder pkg.anchor h₁).algebra.iso.hom ≫
      (pkg.track.cutCylinder pkg.anchor h₂).algebra.iso.hom ≫
      (pkg.track.cutCylinder pkg.anchor h₃).algebra.iso.hom =
    (pkg.track.cutCylinder pkg.anchor ((h₁.trans h₂).trans h₃)).algebra.iso.hom := by
  rw [pkg.track.cutCylinder_comp pkg.anchor h₂ h₃,
    pkg.track.cutCylinder_comp pkg.anchor h₁ (h₂.trans h₃)]

/-- Any finite subdivision `cuts` evaluates up to chain homotopy to the single finite cylinder
between its endpoints (F l.582–601, 1272–1283). -/
theorem rawMap_readCuts_homotopic {l r : ℝ} (cuts : FramedMovie.ProductCuts l r) :
    Cx.Homotopic ((pkg.track.readCuts cuts).rawMap eventMap)
      (pkg.track.cutCylinder pkg.anchor cuts.ordered).algebra.iso.hom :=
  pkg.track.rawMap_readCuts_homotopic pkg.anchor eventMap pkg.calibrated cuts

/-- Two arbitrary finite subdivisions determine the identical signed homotopy class
(F l.582–601). -/
theorem signedClass_invariant {l r : ℝ} (left right : FramedMovie.ProductCuts l r) :
    Quot.mk Cx.Homotopic ((pkg.track.readCuts left).rawMap eventMap) =
      Quot.mk Cx.Homotopic ((pkg.track.readCuts right).rawMap eventMap) :=
  pkg.track.signedClass_eq_of_partitions pkg.anchor eventMap pkg.calibrated left right

/-- **Cross-leaf (`MovingTraceRecut` × `MovingSlabPasting`)**: pasting two moving realizations
along any internal cut `m ∈ [l, r]` of a calibrated moving track yields a realization of the
undivided clip (F l.582–601, 692–700). -/
def pasteMovingAtCut {l m r lo hi : ℝ} (hl : l ≤ m) (hr : m ≤ r)
    {U : SurfaceData (SlabSpace V)} {K : Set (SlabSpace V)}
    (leftRel : RelativeSlabRealization (G.trace l m (pkg.track.read hl))
      (traceOn U (Icc l m)) K)
    (rightRel : RelativeSlabRealization (G.trace m r (pkg.track.read hr))
      (traceOn U (Icc m r)) K)
    (offset : unitInterval → ℝ) (hc : Continuous offset) (hc₁ : offset 1 = 0)
    (hlo : lo < m) (hhi : m < hi)
    (h : ∀ t p, p.1 - offset t ∈ Ioo lo hi → leftRel.motion (t, p) = rightRel.motion (t, p)) :
    RelativeSlabRealization (G.trace l r (pkg.track.read (hl.trans hr)))
      (traceOn U (Icc l r)) K :=
  (pkg.track.subdivision hl hr).pasteMoving leftRel rightRel offset hc hc₁ hlo hhi h

end CalibratedMovingTrackPackage

/-- **Cross-leaf (`EventEndpointRecut` × `MovingCutCylinders` × `MovingTraceRecut`)**: a decorated
event bracketed by two calibrated moving planar tails (F l.582–601, 1272–1283). -/
structure CalibratedEventTailsPackage (G : MovieTrace T V) (B : DiagramBoundary C₀)
    {i j : ℝ} {K L : Set V}
    (motionₗ : SpatialTransport V i K) (motionᵣ : SpatialTransport V j L)
    (profileₗ profileᵣ : SurfaceData V)
    (refₗ refᵣ : Diagram P k C₀)
    (eventMap : ∀ {C : Type} {D E : Diagram P k C},
      TemplateEvent T D E → (D.complex ⟶ E.complex)) (c d : ℝ) where
  /-- Lower calibrated moving track. -/
  lower : CalibratedMovingTrackPackage G B motionₗ profileₗ refₗ eventMap
  /-- Upper calibrated moving track. -/
  upper : CalibratedMovingTrackPackage G B motionᵣ profileᵣ refᵣ eventMap
  /-- Decorated event movie connecting the lower exit diagram at `c` to the upper entry at `d`. -/
  event : FramedMovie T (lower.track.diagram c) (upper.track.diagram d)

namespace CalibratedEventTailsPackage

variable {G : MovieTrace T V} {i j c d : ℝ} {K L : Set V}
  {motionₗ : SpatialTransport V i K} {motionᵣ : SpatialTransport V j L}
  {profileₗ profileᵣ : SurfaceData V} {refₗ refᵣ : Diagram P k C₀}
  {eventMap : ∀ {C : Type} {D E : Diagram P k C},
    TemplateEvent T D E → (D.complex ⟶ E.complex)}
  (pkg : CalibratedEventTailsPackage G B motionₗ motionᵣ profileₗ profileᵣ refₗ refᵣ eventMap c d)

/-- Syntactic equivalence of arbitrary finite tail subdivisions around `pkg.event` via
`EventEndpointRecut.FramedMovie.compare_event_tail_cuts` (F l.582–601). -/
theorem syntactic_tail_equivalence
    {step : ∀ {D F : FramedDiagram P k B}, FramedMovie T D F → FramedMovie T D F → Prop}
    {a b : ℝ} (leftCuts : FramedMovie.ProductCuts a c) (rightCuts : FramedMovie.ProductCuts d b)
    (split : ∀ {l m r : ℝ} {D E F : FramedDiagram P k B}
      (u : AdditionalTemplate T B .planarIsotopy D F)
      (v : AdditionalTemplate T B .planarIsotopy D E)
      (w : AdditionalTemplate T B .planarIsotopy E F),
      G.Subdivision l m r (.additional .planarIsotopy u)
        (.additional .planarIsotopy v) (.additional .planarIsotopy w) →
      step (.additional .planarIsotopy u)
        (.then (.additional .planarIsotopy v) (.additional .planarIsotopy w)))
    (thenLeft : ∀ {D E F} {u v : FramedMovie T D E} (w : FramedMovie T E F),
      step u v → step (.then u w) (.then v w))
    (thenRight : ∀ {D E F} (u : FramedMovie T D E) {v w : FramedMovie T E F},
      step v w → step (.then u v) (.then u w)) :
    Relation.EqvGen step
      (.then (pkg.lower.track.read leftCuts.ordered)
        (.then pkg.event (pkg.upper.track.read rightCuts.ordered)))
      (.then (pkg.lower.track.readCuts leftCuts)
        (.then pkg.event (pkg.upper.track.readCuts rightCuts))) :=
  FramedMovie.compare_event_tail_cuts pkg.lower.track pkg.upper.track pkg.event leftCuts rightCuts
    split thenLeft thenRight

/-- **Cross-leaf (`EventEndpointRecut` × `MovingCutCylinders` × `MovingTraceRecut`)**: for ANY
finite subdivisions `leftCuts` and `rightCuts` of the two regular tails, the evaluated chain map
of the subdivided event movie is chain-homotopic to the single canonical composition
`lowerCylinder ≫ event.rawMap ≫ upperCylinder` (F l.582–601, 1272–1283). -/
theorem rawMap_event_tail_cuts_homotopic {a b : ℝ}
    (leftCuts : FramedMovie.ProductCuts a c) (rightCuts : FramedMovie.ProductCuts d b) :
    Cx.Homotopic
      ((FramedMovie.then (pkg.lower.track.readCuts leftCuts)
        (FramedMovie.then pkg.event (pkg.upper.track.readCuts rightCuts))).rawMap eventMap)
      ((pkg.lower.track.cutCylinder pkg.lower.anchor leftCuts.ordered).algebra.iso.hom ≫
        (pkg.event.rawMap eventMap ≫
          (pkg.upper.track.cutCylinder pkg.upper.anchor rightCuts.ordered).algebra.iso.hom)) := by
  rw [FramedMovie.rawMap_then, FramedMovie.rawMap_then]
  have hL := pkg.lower.rawMap_readCuts_homotopic leftCuts
  have hR := pkg.upper.rawMap_readCuts_homotopic rightCuts
  have htail : Cx.Homotopic
      (pkg.event.rawMap eventMap ≫ (pkg.upper.track.readCuts rightCuts).rawMap eventMap)
      (pkg.event.rawMap eventMap ≫
        (pkg.upper.track.cutCylinder pkg.upper.anchor rightCuts.ordered).algebra.iso.hom) :=
    Cx.Homotopic.comp_right (pkg.event.rawMap eventMap) hR
  exact (hL.comp_left _).trans (Cx.Homotopic.comp_right _ htail)

/-- **Signed homotopy-class invariance under arbitrary independent tail recuts**: any two pairs
of finite tail partitions `(leftCuts₁, rightCuts₁)` and `(leftCuts₂, rightCuts₂)` around the same
decorated event evaluate to the identical class in `Quot Cx.Homotopic` (F l.582–601, 1272–1283). -/
theorem signedClass_eq_of_tail_partitions {a b : ℝ}
    (left₁ left₂ : FramedMovie.ProductCuts a c) (right₁ right₂ : FramedMovie.ProductCuts d b) :
    Quot.mk Cx.Homotopic
        ((FramedMovie.then (pkg.lower.track.readCuts left₁)
          (FramedMovie.then pkg.event (pkg.upper.track.readCuts right₁))).rawMap eventMap) =
      Quot.mk Cx.Homotopic
        ((FramedMovie.then (pkg.lower.track.readCuts left₂)
          (FramedMovie.then pkg.event (pkg.upper.track.readCuts right₂))).rawMap eventMap) :=
  Quot.sound ((pkg.rawMap_event_tail_cuts_homotopic left₁ right₁).trans
    (pkg.rawMap_event_tail_cuts_homotopic left₂ right₂).symm)

end CalibratedEventTailsPackage

end SignedMovingCutCylinders

end EventEndpointRecutsAndMovingCylinders

/-! ### Section 8: Relative Cut Descent & Marked Overlap Gluing -/

section RelativeCutDescentUnification

/-- Packaged locally-constant overlap descent over a connected parameter space `P`
(F l.698–708). -/
structure CutCoverDescentPackage (P V ι : Type*) [TopologicalSpace P]
    [PreconnectedSpace P] [Nonempty P] where
  /-- Open cover of the parameter space. -/
  coverSet : ι → Set P
  /-- Openness of every patch. -/
  isOpen : ∀ i, IsOpen (coverSet i)
  /-- Coverage of `P`. -/
  covers : ∀ p, ∃ i, p ∈ coverSet i
  /-- Local readings on each open patch. -/
  read : ∀ i, coverSet i → V
  /-- Local constancy on each patch. -/
  locallyConstant : ∀ i, IsLocallyConstant (read i)
  /-- Pairwise agreement on overlaps. -/
  agree : ∀ i j p (hi : p ∈ coverSet i) (hj : p ∈ coverSet j),
    read i ⟨p, hi⟩ = read j ⟨p, hj⟩

namespace CutCoverDescentPackage

variable {P V ι : Type*} [TopologicalSpace P] [PreconnectedSpace P] [Nonempty P]
  (pkg : CutCoverDescentPackage P V ι)

/-- Unique global class extracted from a `CutCoverDescentPackage` (F l.698–708). -/
theorem existsUnique_global : ∃! v : V, ∀ i p, pkg.read i p = v :=
  existsUnique_of_cut_cover pkg.coverSet pkg.isOpen pkg.covers pkg.read
    pkg.locallyConstant pkg.agree

/-- The canonical global value glued from all patches of `pkg`. -/
def globalValue : V := pkg.existsUnique_global.choose

/-- Every patch reading equals `pkg.globalValue`. -/
theorem read_eq_globalValue (i : ι) (p : pkg.coverSet i) :
    pkg.read i p = pkg.globalValue :=
  pkg.existsUnique_global.choose_spec.1 i p

/-- Any two readings on any two patches at arbitrary points of `P` coincide (F l.698–708). -/
theorem read_eq_read (i j : ι) (p : pkg.coverSet i) (q : pkg.coverSet j) :
    pkg.read i p = pkg.read j q :=
  (pkg.read_eq_globalValue i p).trans (pkg.read_eq_globalValue j q).symm

end CutCoverDescentPackage

section MarkedCutAtlas

variable {k : Type} [Field k] {L : LasagnaTheory k} {X : ClosedSmooth4}
  {o : X.Orientation} {base : Cut X} {T : ThomModel}
  {face : FaceTheory k o base T} {caps : MarkedCutCaps k L face}

/-- Symmetry of the bar-cohomology equality induced by a `MarkedOverlap`. -/
theorem markedOverlap_symm_eq {v w : (DGCat.barTensor caps.pos caps.neg).H}
    (ov : MarkedOverlap (caps := caps) v w) : w = v :=
  ov.value_eq.symm

/-- Transitivity of bar-cohomology equalities across a chain of two `MarkedOverlap`s. -/
theorem markedOverlap_trans_eq {v₁ v₂ v₃ : (DGCat.barTensor caps.pos caps.neg).H}
    (ov₁ : MarkedOverlap (caps := caps) v₁ v₂) (ov₂ : MarkedOverlap (caps := caps) v₂ v₃) :
    v₁ = v₃ :=
  ov₁.value_eq.trans ov₂.value_eq

/-- Any two `MarkedCutPatch`es sharing the same reference `base` and `fixedRegion` have identical
cut height functions throughout `fixedRegion` (F l.692–708). -/
theorem markedCutPatch_agrees_on_fixed {P : Type*}
    {F : P → Filling L.algebra.H X o (SurfaceData.empty X)} {fixedRegion : Set X}
    {U₁ U₂ : Set P}
    (patch₁ : MarkedCutPatch F fixedRegion U₁ caps)
    (patch₂ : MarkedCutPatch F fixedRegion U₂ caps) :
    EqOn patch₁.cut.f patch₂.cut.f fixedRegion := fun _ hx =>
  (patch₁.cut_fixed hx).trans (patch₂.cut_fixed hx).symm

/-- **Cross-leaf (`RelativeCutDescent` × `OrderedCutSigns` × `OrderedCutCylinder`)**: at an
overlap parameter `p ∈ U₁ ∩ U₂` where the two patches' cuts form a `BallFreeCutStrip` for `F p`
and their lifts agree, homogeneous cut-order comparison implies equality of the two patch values
in bar cohomology (F l.199–209, 692–708). -/
theorem markedCutPatch_value_eq_of_ballFreeStrip {P : Type*}
    {F : P → Filling L.algebra.H X o (SurfaceData.empty X)} {fixedRegion : Set X}
    {U₁ U₂ : Set P}
    (patch₁ : MarkedCutPatch F fixedRegion U₁ caps)
    (patch₂ : MarkedCutPatch F fixedRegion U₂ caps)
    {p : P} (hp₁ : p ∈ U₁) (hp₂ : p ∈ U₂)
    (strip : BallFreeCutStrip (F p) patch₁.cut patch₂.cut)
    (hlift : patch₁.lift ⟨p, hp₁⟩ = patch₂.lift ⟨p, hp₂⟩)
    (compare : ∀ (degree : Fin (F p).n → ℤ)
      (label : ∀ i, L.algebra.grade ((F p).link i) (degree i)),
      patch₁.toFixed.mapH (patch₁.localCaps.pairInCutOrder
        { F p with label := fun i => (label i).val }
        ⟨strip.transverse_lower.balls_clear, strip.transverse_lower.sheet_transverse⟩
        (patch₁.lift ⟨p, hp₁⟩)) =
      patch₂.toFixed.mapH (patch₂.localCaps.pairInCutOrder
        { F p with label := fun i => (label i).val }
        ⟨strip.transverse_upper.balls_clear, strip.transverse_upper.sheet_transverse⟩
        (patch₁.lift ⟨p, hp₁⟩))) :
    patch₁.value ⟨p, hp₁⟩ = patch₂.value ⟨p, hp₂⟩ := by
  unfold MarkedCutPatch.value
  rw [← hlift]
  exact strip.signedPair_eq (patch₁.lift ⟨p, hp₁⟩) patch₁.localCaps patch₂.localCaps
    patch₁.toFixed.mapH patch₂.toFixed.mapH compare

/-- Packaged relative cut descent atlas over a connected parameter space `P` with supplied
`MarkedOverlap` witnesses (F l.698–708). -/
structure MarkedCutDescentAtlas {P : Type*} (ι : Type*) [TopologicalSpace P]
    [PreconnectedSpace P] [Nonempty P]
    (F : P → Filling L.algebra.H X o (SurfaceData.empty X))
    (fixedRegion : Set X) (caps : MarkedCutCaps k L face) where
  /-- Open cover of `P`. -/
  coverSet : ι → Set P
  /-- Relative cut patch on each open set. -/
  patch : ∀ i, MarkedCutPatch F fixedRegion (coverSet i) caps
  /-- Openness of every patch domain. -/
  isOpen : ∀ i, IsOpen (coverSet i)
  /-- Coverage of `P`. -/
  covers : ∀ p, ∃ i, p ∈ coverSet i
  /-- Local constancy of every patch value. -/
  locallyConstant : ∀ i, IsLocallyConstant (patch i).value
  /-- Marked overlap comparisons on all pairwise intersections. -/
  overlap : ∀ i j p (hi : p ∈ coverSet i) (hj : p ∈ coverSet j),
    Nonempty (MarkedOverlap (caps := caps)
      ((patch i).value ⟨p, hi⟩) ((patch j).value ⟨p, hj⟩))

namespace MarkedCutDescentAtlas

variable {P ι : Type*} [TopologicalSpace P] [PreconnectedSpace P] [Nonempty P]
  {F : P → Filling L.algebra.H X o (SurfaceData.empty X)} {fixedRegion : Set X}
  (atlas : MarkedCutDescentAtlas ι F fixedRegion caps)

/-- Unique global bar-cohomology class determined by `atlas` (F l.698–708). -/
theorem existsUnique_class :
    ∃! v : (DGCat.barTensor caps.pos caps.neg).H, ∀ i p, (atlas.patch i).value p = v :=
  MarkedCutPatch.existsUnique_value atlas.patch atlas.isOpen atlas.covers
    atlas.locallyConstant atlas.overlap

/-- Underlying `CutCoverDescentPackage` extracted from `atlas`. -/
def toDescentPackage :
    CutCoverDescentPackage P (DGCat.barTensor caps.pos caps.neg).H ι where
  coverSet := atlas.coverSet
  isOpen := atlas.isOpen
  covers := atlas.covers
  read i := (atlas.patch i).value
  locallyConstant := atlas.locallyConstant
  agree i j p hi hj := (atlas.overlap i j p hi hj).elim MarkedOverlap.value_eq

/-- The canonical global bar-cohomology class glued from all patches of `atlas`. -/
def globalClass : (DGCat.barTensor caps.pos caps.neg).H :=
  atlas.toDescentPackage.globalValue

/-- Every patch reading evaluates to `atlas.globalClass`. -/
theorem patch_value_eq_global (i : ι) (p : atlas.coverSet i) :
    (atlas.patch i).value p = atlas.globalClass :=
  atlas.toDescentPackage.read_eq_globalValue i p

/-- Any two patches at arbitrary points of `P` evaluate to the identical bar-cohomology class
(F l.698–708). -/
theorem two_patches_eq (i j : ι) (p : atlas.coverSet i) (q : atlas.coverSet j) :
    (atlas.patch i).value p = (atlas.patch j).value q :=
  atlas.toDescentPackage.read_eq_read i j p q

end MarkedCutDescentAtlas

/-- **Cross-leaf (`RelativeCutDescent` × `OrderedCutSigns` × `OrderedCutCylinder`)**: relative cut
descent driven directly by pairwise ball-free ordered cut strips (either `cut i ≤ cut j` or
`cut j ≤ cut i`) with homogeneous cut-order comparisons on overlaps (F l.199–209, 692–708). -/
theorem existsUnique_value_of_ballFreeStrip_overlaps {P ι : Type*} [TopologicalSpace P]
    [PreconnectedSpace P] [Nonempty P]
    {F : P → Filling L.algebra.H X o (SurfaceData.empty X)} {fixedRegion : Set X}
    {U : ι → Set P} (patch : ∀ i, MarkedCutPatch F fixedRegion (U i) caps)
    (isOpen : ∀ i, IsOpen (U i)) (cover : ∀ p, ∃ i, p ∈ U i)
    (locallyConstant : ∀ i, IsLocallyConstant (patch i).value)
    (stripAgree : ∀ i j p (hi : p ∈ U i) (hj : p ∈ U j),
      (∃ s : BallFreeCutStrip (F p) (patch i).cut (patch j).cut,
        (patch i).lift ⟨p, hi⟩ = (patch j).lift ⟨p, hj⟩ ∧
        ∀ (degree : Fin (F p).n → ℤ) (label : ∀ r, L.algebra.grade ((F p).link r) (degree r)),
          (patch i).toFixed.mapH ((patch i).localCaps.pairInCutOrder
            { F p with label := fun r => (label r).val }
            ⟨s.transverse_lower.balls_clear, s.transverse_lower.sheet_transverse⟩
            ((patch i).lift ⟨p, hi⟩)) =
          (patch j).toFixed.mapH ((patch j).localCaps.pairInCutOrder
            { F p with label := fun r => (label r).val }
            ⟨s.transverse_upper.balls_clear, s.transverse_upper.sheet_transverse⟩
            ((patch i).lift ⟨p, hi⟩))) ∨
      (∃ s : BallFreeCutStrip (F p) (patch j).cut (patch i).cut,
        (patch j).lift ⟨p, hj⟩ = (patch i).lift ⟨p, hi⟩ ∧
        ∀ (degree : Fin (F p).n → ℤ) (label : ∀ r, L.algebra.grade ((F p).link r) (degree r)),
          (patch j).toFixed.mapH ((patch j).localCaps.pairInCutOrder
            { F p with label := fun r => (label r).val }
            ⟨s.transverse_lower.balls_clear, s.transverse_lower.sheet_transverse⟩
            ((patch j).lift ⟨p, hj⟩)) =
          (patch i).toFixed.mapH ((patch i).localCaps.pairInCutOrder
            { F p with label := fun r => (label r).val }
            ⟨s.transverse_upper.balls_clear, s.transverse_upper.sheet_transverse⟩
            ((patch j).lift ⟨p, hj⟩)))) :
    ∃! v : (DGCat.barTensor caps.pos caps.neg).H, ∀ i p, (patch i).value p = v := by
  refine existsUnique_of_cut_cover U isOpen cover (fun i => (patch i).value) locallyConstant ?_
  intro i j p hi hj
  rcases stripAgree i j p hi hj with ⟨s, hlift, hcmp⟩ | ⟨s, hlift, hcmp⟩
  · exact markedCutPatch_value_eq_of_ballFreeStrip (patch i) (patch j) hi hj s hlift hcmp
  · exact (markedCutPatch_value_eq_of_ballFreeStrip (patch j) (patch i) hj hi s hlift hcmp).symm

end MarkedCutAtlas

end RelativeCutDescentUnification

/-! ### Section 9: Grand Master Unification of All 15 Leaves -/

section GrandMasterUnification

/-- **Pillar I (`ActualCutBands`, `CutCollarField`, `CutMorse`, `ProtectedCutClearing`,
`CutLiftTransport`)**: unified relative cut-band, protected ball-clearing, collar-field, and
relative Morse package for an actual filling (F l.587–598, 692–713). -/
structure RelativeCutCollarPillar {X : ClosedSmooth4} {H : FramedLink → Type}
    {o : X.Orientation} {c : SurfaceData X} (F : Filling H X o c)
    (height cutoff : X → ℝ) (a : ℝ) (O : Set X) (r : ℝ)
    {S₄ : SurfaceData E4} {holes : Set E4} (D : RegularContinuation S₄ holes)
    (morseHeight : E4 →L[ℝ] ℝ) (U : Set E4) where
  /-- Protected ball-clearing and prescribed relative cut package. -/
  clearing : PrescribedCutClearingPackage F height cutoff a O r
  /-- Framing-preserving descending collar vector field at the cleared prescribed cut. -/
  collar : FramedCutCollarPackage clearing.movedFilling.surface clearing.cutHeight
  /-- Relative framed Morse realization on the compact punctured model `D.portion`. -/
  morse : RelativeFramedMorsePackage D morseHeight U

/-- **Pillar II (`OrderedCutCylinder`, `CommonLowerCut`, `FixedBoundaryCut`, `OrderedCutSigns`)**:
unified ordered cut refinement, fixed-boundary lower cut, and ball-free strip sign invariance
package (F l.203–206, 692–706). -/
structure OrderedCutRefinementPillar {E H M V J Y : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    (I : ModelWithCorners ℝ E H) [I.Boundaryless] [IsManifold I ∞ M] [LindelofSpace M]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [TopologicalSpace J]
    (IY : ModelWithCorners ℝ V J) [TopologicalSpace Y] [ChartedSpace J Y]
    (C U : Set Y) (f g : Y → ℝ) (y : M → Y) (t : M → ℝ) (K : Set (Y × ℝ)) (padding : ℝ)
    {X : ClosedSmooth4} {HF : FramedLink → Type} {o : X.Orientation} {c : SurfaceData X}
    (F : Filling HF X o c) (lower upper : Cut X) where
  /-- Unpinned common transverse lower cut strictly below both `f` and `g`. -/
  commonLower : CommonLowerCutPackage I IY f g y t K padding
  /-- Fixed-boundary common lower cut agreeing with `f` and `g` near `C`. -/
  fixedNear : FixedNearCutPackage I IY C U f g y t K padding
  /-- Ball-free ordered cut strip certifying identical bank enumerations and Koszul signs. -/
  ballFreeStrip : BallFreeCutStrip F lower upper

/-- **Pillar III (`MovingTraceRecut`, `MovingSlabPasting`, `EventEndpointRecut`,
`MovingCutCylinders`, `RealizedCutJoins`)**: unified moving slab recut, realized cut seam, and
calibrated event-tail invariance package (F l.582–605, 692–713, 1272–1283). -/
structure MovingSlabRecutPillar {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {R : Type} [CommRing R] {P : Gl2.Pigments R} {k Label : Type}
    [CommRing k] [Algebra k R] [Invertible (2 : R)]
    {T : LocalTemplates P k Label} {C₀ : Type} (B : DiagramBoundary C₀)
    (G : MovieTrace.Templates T V) {i j : ℝ} (c d : ℝ) {K L : Set V}
    (motionₗ : SpatialTransport V i K) (motionᵣ : SpatialTransport V j L)
    (profileₗ profileᵣ : SurfaceData V) (refₗ refᵣ : Diagram P k C₀)
    (eventMap : ∀ {C : Type} {D E : Diagram P k C},
      TemplateEvent T D E → (D.complex ⟶ E.complex))
    {M : Type*} {D₁ E₁ F₁ : FramedDiagram P k B}
    (lClip : FramedMovie T D₁ E₁) (rClip : FramedMovie T E₁ F₁)
    (e : M → SlabSpace V) (f : M → ℝ) (normal : SlabSpace V → E2)
    (protectedSet : Set (SlabSpace V)) (a m b : ℝ) where
  /-- Calibrated moving planar tails bracketing a decorated event. -/
  eventTails : CalibratedEventTailsPackage (MovieTrace.ofTemplates G) B
    motionₗ motionᵣ profileₗ profileᵣ refₗ refᵣ eventMap c d
  /-- Collared realized cut seam for `.then lClip rClip` at height `m`. -/
  realizedSeam : RealizedCutSeamPackage G lClip rClip e f normal protectedSet a m b

/-- **Pillar IV (`RelativeCutDescent`, `OrderedCutSigns`, `OrderedCutCylinder`,
`CutLiftTransport`)**: unified relative cut descent atlas over a connected parameter space
(F l.692–708). -/
structure RelativeCutDescentPillar {k : Type} [Field k] {L : LasagnaTheory k}
    {X : ClosedSmooth4} {o : X.Orientation} {base : Cut X} {T : ThomModel}
    {face : FaceTheory k o base T} (caps : MarkedCutCaps k L face)
    {P : Type*} (ι : Type*) [TopologicalSpace P] [PreconnectedSpace P] [Nonempty P]
    (F : P → Filling L.algebra.H X o (SurfaceData.empty X)) (fixedRegion : Set X) where
  /-- Full marked cut descent atlas with overlap witnesses. -/
  atlas : MarkedCutDescentAtlas ι F fixedRegion caps

/-- **Grand Master Assembly of All 15 Leaves**: unites Pillars I–IV (`ActualCutBands`,
`CommonLowerCut`, `CutCollarField`, `CutLiftTransport`, `CutMorse`, `EventEndpointRecut`,
`FixedBoundaryCut`, `MovingCutCylinders`, `MovingSlabPasting`, `MovingTraceRecut`,
`OrderedCutCylinder`, `OrderedCutSigns`, `ProtectedCutClearing`, `RealizedCutJoins`,
`RelativeCutDescent`) into a single cohesive pure-library master structure. -/
structure RelativeCutFamiliesAndMovingSlabsMaster
    {X : ClosedSmooth4} {H : FramedLink → Type} {o : X.Orientation} {c : SurfaceData X}
    (F : Filling H X o c) (height cutoff : X → ℝ) (aCut : ℝ) (O : Set X) (rCut : ℝ)
    {S₄ : SurfaceData E4} {holes : Set E4} (D : RegularContinuation S₄ holes)
    (morseHeight : E4 →L[ℝ] ℝ) (Umorse : Set E4)
    {E H₀ M₀ V₀ J₀ Y : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H₀] [TopologicalSpace M₀] [ChartedSpace H₀ M₀]
    (I : ModelWithCorners ℝ E H₀) [I.Boundaryless] [IsManifold I ∞ M₀] [LindelofSpace M₀]
    [NormedAddCommGroup V₀] [NormedSpace ℝ V₀] [TopologicalSpace J₀]
    (IY : ModelWithCorners ℝ V₀ J₀) [TopologicalSpace Y] [ChartedSpace J₀ Y]
    (Cpin Upin : Set Y) (fGraph gGraph : Y → ℝ) (yMap : M₀ → Y) (tMap : M₀ → ℝ)
    (Kforb : Set (Y × ℝ)) (padding : ℝ) (lowerCut upperCut : Cut X)
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {R : Type} [CommRing R] {P : Gl2.Pigments R} {k Label : Type}
    [CommRing k] [Algebra k R] [Invertible (2 : R)]
    {T : LocalTemplates P k Label} {C₀ : Type} (B : DiagramBoundary C₀)
    (G : MovieTrace.Templates T V) {iM jM : ℝ} (cM dM : ℝ) {KM LM : Set V}
    (motionₗ : SpatialTransport V iM KM) (motionᵣ : SpatialTransport V jM LM)
    (profileₗ profileᵣ : SurfaceData V) (refₗ refᵣ : Diagram P k C₀)
    (eventMap : ∀ {C : Type} {D E : Diagram P k C},
      TemplateEvent T D E → (D.complex ⟶ E.complex))
    {M₁ : Type*} {D₁ E₁ F₁ : FramedDiagram P k B}
    (lClip : FramedMovie T D₁ E₁) (rClip : FramedMovie T E₁ F₁)
    (eSlab : M₁ → SlabSpace V) (fSlab : M₁ → ℝ) (normalSlab : SlabSpace V → E2)
    (protectedSet : Set (SlabSpace V)) (aSlab mSlab bSlab : ℝ)
    {kF : Type} [Field kF] {LT : LasagnaTheory kF} {baseCut : Cut X} {TM : ThomModel}
    {baseFace : FaceTheory kF o baseCut TM} (caps : MarkedCutCaps kF LT baseFace)
    {Param : Type*} (ι : Type*) [TopologicalSpace Param] [PreconnectedSpace Param] [Nonempty Param]
    (Ffam : Param → Filling LT.algebra.H X o (SurfaceData.empty X)) (fixedRegion : Set X) where
  /-- Pillar I: relative cut bands, protected clearing, collar field, and relative Morse cut. -/
  pillarI : RelativeCutCollarPillar F height cutoff aCut O rCut D morseHeight Umorse
  /-- Pillar II: ordered cut refinement, common/fixed-boundary lower cuts, and cut signs. -/
  pillarII : OrderedCutRefinementPillar I IY Cpin Upin fGraph gGraph yMap tMap Kforb padding
    F lowerCut upperCut
  /-- Pillar III: moving trace recuts, realized cut joins, and signed moving cut cylinders. -/
  pillarIII : MovingSlabRecutPillar B G cM dM motionₗ motionᵣ profileₗ profileᵣ refₗ refᵣ eventMap
    lClip rClip eSlab fSlab normalSlab protectedSet aSlab mSlab bSlab
  /-- Pillar IV: relative cut descent atlas over a connected parameter space. -/
  pillarIV : RelativeCutDescentPillar caps ι Ffam fixedRegion

/-! #### Headline Cross-Pillar Master Theorems -/

/-- **Master Theorem 1 (`ProtectedCutClearing` × `ActualCutBands` × `CutCollarField` ×
`CutLiftTransport`)**: starting from a filling `F`, Thom lift `L`, and protected height-product
germ, clears all closed input balls inside `O` (fixing `{cutoff = 0}`), transports the Thom lift
with signed isotopy coefficient `1`, produces a transverse `Cut X`, constructs a global
framing-preserving descending collar vector field, and finds an open regular cut neighborhood
around `0` (F l.203–228, 692–713). -/
theorem master_cleared_prescribedCut_collar_and_lift
    {k : Type} [CommRing k] (A : LasagnaAlgebra k) {X : ClosedSmooth4} {o : X.Orientation}
    {c : SurfaceData X} {T : ThomModel} (F : Filling A.H X o c)
    (L : FramedLift T (F.surface.pullback (Subtype.val : F.Exterior → X)))
    (height cutoff : X → ℝ)
    (hh : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ height) (hc : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ cutoff)
    (hcut : ∀ x, 0 ≤ cutoff x) (a : ℝ) (ha : IsRegularValue (𝓡 4) 𝓘(ℝ, ℝ) height a)
    {O : Set X} (hO : IsOpen O) (hballs : closedInputRegion F ⊆ O)
    (hprotected : Disjoint (closure O) {x | cutoff x = 0})
    (hproduct : ∀ x ∈ F.surface.carrier, cutoff x = 0 → height x = a →
      HasHeightProductGerm height F.surface.carrier F.surface.f x)
    {r : ℝ} (hr : 0 < r) :
    ∃ pkg : PrescribedCutClearingPackage F height cutoff a O r,
      F.SignedIsotopy A.grade pkg.movedFilling 1 ∧
      Nonempty (FramedCutCollarPackage pkg.movedFilling.surface pkg.cutHeight) ∧
      (∃ nbhd : ActualCutNeighborhoodPackage pkg.movedFilling pkg.cutHeight (ball 0 1),
        nbhd.moved = pkg.movedFilling) ∧
      (∀ x : pkg.movedFilling.Exterior,
        (pkg.transportLift L).collapse x = L.collapse (moveExterior F pkg.motion x)) := by
  obtain ⟨pkg⟩ := exists_prescribedCutClearingPackage_of_heightProduct F height cutoff hh hc
    hcut a ha hO hballs hprotected hproduct hr
  exact ⟨pkg, pkg.signedIsotopy A, pkg.exists_framedCutCollarPackage hh hc,
    pkg.exists_regularCutNeighborhood hh hc isOpen_ball (mem_ball_self zero_lt_one),
    fun x => moveLift_collapse_apply L pkg.motion x⟩

/-- **Master Theorem 2 (`ActualCutBands` × `CutCollarField` × `CutLiftTransport` ×
`OrderedCutCylinder` × `OrderedCutSigns`)**: for any two ordered nonempty levels `t₁ ≤ t₂` inside
the closed regular band of a scalar `ActualCutNeighborhoodPackage`, simultaneously produces
transverse cuts, global framing-preserving collar fields at both levels, a `BallFreeCutStrip`
whose intervening strip misses every closed input ball, identical bank ball lists and Koszul
signs, and signed bar-cohomology invariance (F l.199–209, 692–713). -/
theorem master_cutBand_orderedStrip_sign_and_collar
    {X : ClosedSmooth4} {H : FramedLink → Type} {o : X.Orientation} {c : SurfaceData X}
    {F : Filling H X o c} {height : X → ℝ} {U : Set ℝ}
    (pkg : ActualCutNeighborhoodPackage F height U)
    (hh : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ height)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ closedBall pkg.center pkg.radius)
    (ht₂ : t₂ ∈ closedBall pkg.center pkg.radius) (hle : t₁ ≤ t₂)
    (hne₁ : ∃ x, height x = t₁) (hne₂ : ∃ x, height x = t₂) :
    let cut₁ := pkg.cutAt hh ht₁ hne₁
    let cut₂ := pkg.cutAt hh ht₂ hne₂
    Nonempty (FramedCutCollarPackage pkg.moved.surface cut₁.f) ∧
    Nonempty (FramedCutCollarPackage pkg.moved.surface cut₂.f) ∧
    BallFreeCutStrip pkg.moved cut₁ cut₂ ∧
    (∀ i, Disjoint (pkg.moved.chart i '' closedBall (0 : E4) 1) (between cut₁ cut₂)) ∧
    (∀ degree : Fin pkg.moved.n → ℤ,
      Lasagna.SignedInputs.sign degree (Equiv.refl _) (pkg.moved.bankOrder cut₁).val =
        Lasagna.SignedInputs.sign degree (Equiv.refl _) (pkg.moved.bankOrder cut₂).val) := by
  have hstrip := pkg.ballFreeCutStrip_of_le hh ht₁ ht₂ hle hne₁ hne₂
  exact ⟨pkg.exists_framedCutCollarPackage_at hh ht₁,
    pkg.exists_framedCutCollarPackage_at hh ht₂,
    hstrip, hstrip.all_closedBalls_clear, hstrip.bankSign_eq⟩

/-- **Master Theorem 3 (`CommonLowerCut` × `FixedBoundaryCut` × `OrderedCutCylinder`)**: given
two smooth graphs `f, g` agreeing and transverse on an open collar `U ⊇ C` and avoiding a compact
forbidden set `K`, produces BOTH an unpinned strictly lower cut giving full smooth diffeomorphism
coordinates to `f` and `g`, AND a pinned lower cut fixed near `C` whose normalized strips cover
both physical regions and keep every boundary side band over `C` stationary (F l.692–706). -/
theorem master_fixedBoundary_commonLowerCut_strip
    {E H M V J : Type*} {Y : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless] [IsManifold I ∞ M] [LindelofSpace M]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [TopologicalSpace J] {IY : ModelWithCorners ℝ V J}
    [TopologicalSpace Y] [ChartedSpace J Y] [IsManifold IY ∞ Y]
    [T2Space Y] [NormalSpace Y] [SigmaCompactSpace Y]
    {C U : Set Y} (hC : IsClosed C) (hU : IsOpen U) (hCU : C ⊆ U)
    {f g : Y → ℝ} (hf : ContMDiff IY 𝓘(ℝ) ∞ f) (hg : ContMDiff IY 𝓘(ℝ) ∞ g)
    (agree : EqOn f g U) {y : M → Y} {t : M → ℝ}
    (hy : ContMDiff I IY ∞ y) (ht : ContMDiff I 𝓘(ℝ) ∞ t)
    (regular : ∀ x, y x ∈ U → t x = f (y x) →
      IsRegularPoint I 𝓘(ℝ) (fun u => t u - f (y u)) x)
    {K : Set (Y × ℝ)} (hK : IsCompact K)
    (h₁ : ∀ p ∈ K, p.2 ≠ f p.1) (h₂ : ∀ p ∈ K, p.2 ≠ g p.1)
    {padding : ℝ} (hpad : 0 < padding) :
    ∃ (_ : CommonLowerCutPackage I IY f g y t K padding)
      (fn : FixedNearCutPackage I IY C U f g y t K padding),
      Nonempty ((Y × ℝ) ≃ₘ^∞⟮IY.prod 𝓘(ℝ), IY.prod 𝓘(ℝ)⟯ (Y × ℝ)) ∧
      (∀ B : Set Y,
        place fn.graph f '' (B ×ˢ Icc 0 1) =
          {p | p.1 ∈ B ∧ fn.graph p.1 ≤ p.2 ∧ p.2 ≤ f p.1} ∧
        place fn.graph g '' (B ×ˢ Icc 0 1) =
          {p | p.1 ∈ B ∧ fn.graph p.1 ≤ p.2 ∧ p.2 ≤ g p.1}) ∧
      (∀ z ∈ C, fn.graph z = f z ∧ fn.graph z = g z) := by
  obtain ⟨cl⟩ := exists_commonLowerCutPackage hf hg hy ht hK h₁ h₂ hpad
  obtain ⟨fn⟩ := exists_fixedNearCutPackage hC hU hCU hf hg agree hy ht regular hK h₁ h₂ hpad
  exact ⟨cl, fn, ⟨cl.firstCoordinates hf⟩, fn.image_place_both, fun _ hz => fn.agrees_on_C hz⟩

/-- **Master Theorem 4 (`RealizedCutJoins` × `MovingSlabPasting` × `EventEndpointRecut` ×
`MovingTraceRecut` × `MovingCutCylinders`)**: from a `MovingSlabRecutPillar`, simultaneously
extracts the realized cut subdivision with zero-sheet preservation, moving-seam pasting round-trip
identity, and partition-independent signed homotopy classes for arbitrary independent finite tail
recuts around the decorated event (F l.582–605, 692–713, 1272–1283). -/
theorem master_realized_event_recut_paste_and_signedClass
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {R : Type} [CommRing R] {P : Gl2.Pigments R} {k Label : Type}
    [CommRing k] [Algebra k R] [Invertible (2 : R)]
    {T : LocalTemplates P k Label} {C₀ : Type} {B : DiagramBoundary C₀}
    {G : MovieTrace.Templates T V} {i j c d : ℝ} {K L : Set V}
    {motionₗ : SpatialTransport V i K} {motionᵣ : SpatialTransport V j L}
    {profileₗ profileᵣ : SurfaceData V} {refₗ refᵣ : Diagram P k C₀}
    {eventMap : ∀ {C : Type} {D E : Diagram P k C},
      TemplateEvent T D E → (D.complex ⟶ E.complex)}
    {M : Type*} {D₁ E₁ F₁ : FramedDiagram P k B}
    {lClip : FramedMovie T D₁ E₁} {rClip : FramedMovie T E₁ F₁}
    {e : M → SlabSpace V} {f : M → ℝ} {normal : SlabSpace V → E2}
    {protectedSet : Set (SlabSpace V)} {a m b : ℝ}
    (pillar : MovingSlabRecutPillar B G c d motionₗ motionᵣ profileₗ profileᵣ refₗ refᵣ eventMap
      lClip rClip e f normal protectedSet a m b) :
    (MovieTrace.ofTemplates G).Subdivision a m b (.then lClip rClip) lClip rClip ∧
    PaddedMovieSeam.HasZeroSheetAtCut
      (joinTrace (G.extend a m lClip) (G.extend m b rClip) m) m ∧
    (∀ {a' b' : ℝ} (left₁ left₂ : FramedMovie.ProductCuts a' c)
      (right₁ right₂ : FramedMovie.ProductCuts d b'),
      Quot.mk Cx.Homotopic
          ((FramedMovie.then (pillar.eventTails.lower.track.readCuts left₁)
            (FramedMovie.then pillar.eventTails.event
              (pillar.eventTails.upper.track.readCuts right₁))).rawMap eventMap) =
        Quot.mk Cx.Homotopic
          ((FramedMovie.then (pillar.eventTails.lower.track.readCuts left₂)
            (FramedMovie.then pillar.eventTails.event
              (pillar.eventTails.upper.track.readCuts right₂))).rawMap eventMap)) :=
  ⟨pillar.realizedSeam.subdivision, pillar.realizedSeam.joined_hasZeroSheet,
    fun left₁ left₂ right₁ right₂ =>
      pillar.eventTails.signedClass_eq_of_tail_partitions left₁ left₂ right₁ right₂⟩

/-- **Master Theorem 5 (`RelativeCutDescent` × `OrderedCutSigns` × `OrderedCutCylinder` ×
`CutLiftTransport`)**: from a `RelativeCutDescentPillar`, produces the unique global bar-cohomology
class agreeing across all relative cut patches and proves that any two patches agree on the
protected `fixedRegion` and evaluate to the same global class (F l.692–708). -/
theorem master_relativeCutDescent_summary
    {k : Type} [Field k] {L : LasagnaTheory k} {X : ClosedSmooth4}
    {o : X.Orientation} {base : Cut X} {T : ThomModel}
    {face : FaceTheory k o base T} {caps : MarkedCutCaps k L face}
    {P ι : Type*} [TopologicalSpace P] [PreconnectedSpace P] [Nonempty P]
    {F : P → Filling L.algebra.H X o (SurfaceData.empty X)} {fixedRegion : Set X}
    (pillar : RelativeCutDescentPillar caps ι F fixedRegion) :
    (∃! v : (DGCat.barTensor caps.pos caps.neg).H,
      ∀ i p, (pillar.atlas.patch i).value p = v) ∧
    (∀ i j, EqOn (pillar.atlas.patch i).cut.f (pillar.atlas.patch j).cut.f fixedRegion) ∧
    (∀ i j p q, (pillar.atlas.patch i).value p = (pillar.atlas.patch j).value q) :=
  ⟨pillar.atlas.existsUnique_class,
    fun i j => markedCutPatch_agrees_on_fixed (pillar.atlas.patch i) (pillar.atlas.patch j),
    pillar.atlas.two_patches_eq⟩

end GrandMasterUnification

end ExoticS4.Lib.Movie.RelativeCutFamiliesAndMovingSlabsAssembly
