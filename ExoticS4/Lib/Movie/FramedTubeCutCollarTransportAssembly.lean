/-
Unified pure-library assembly of framed tubes, parameterized framed tubes,
radial collars, tube germs, relative tubes, framed cut collars, corner collars,
collar transitions, height-product germs, prescribed cut families, reading
sphere collars, spatial slabs, exact spatial extension, tube clocks, and
framed spatial transport (Paper F l.582–601, 692–713).
-/
module

public import ExoticS4.Lib.Movie.FramedTube
public import ExoticS4.Lib.Movie.ParameterizedFramedTube
public import ExoticS4.Lib.Movie.RadialCollars
public import ExoticS4.Lib.Movie.TubeGerm
public import ExoticS4.Lib.Movie.RelativeTube
public import ExoticS4.Lib.Movie.FramedCutCollar
public import ExoticS4.Lib.Movie.CornerCollar
public import ExoticS4.Lib.Movie.CollarTransition
public import ExoticS4.Lib.Movie.HeightProductGerm
public import ExoticS4.Lib.Movie.PrescribedCutFamilies
public import ExoticS4.Lib.Movie.ReadingSphereCollar
public import ExoticS4.Lib.Movie.SpatialSlabs
public import ExoticS4.Lib.Movie.ExactSpatialExtension
public import ExoticS4.Lib.Movie.TubeClock
public import ExoticS4.Lib.Movie.FramedSpatialTransport

/-!
# Framed Tube, Cut Collar & Spatial Transport Assembly

This pure-library assembly unifies fifteen `ExoticS4.Lib.Movie` leaves into a
cohesive geometric pipeline for framed tubular coordinates, ambient cut/corner
collars, height-product germs, reading-sphere collars, and real-time framed
spatial transport (Paper F l.582–601, 692–713):

1. **Framed tubes, parameterized tubes, radial collars, tube germs & relative
   tubes (`FramedTube`, `ParameterizedFramedTube`, `RadialCollars`, `TubeGerm`,
   `RelativeTube`):**
   Packages fiberwise normal-coordinate inverses, uniform normal discs over
   compact subsets, spatial and general-parameter framed tubes, the radial-to-
   product collar dictionary, congruence and ray-scaling laws, `FramedTube`
   germ-to-filling bridges, `RelativeFramedTube` projection packages, and
   `RegularContinuation` global framed tubular coordinates.

2. **Framed cut collars, corner collars, collar transitions, height-product
   germs & prescribed cut families (`FramedCutCollar`, `CornerCollar`,
   `CollarTransition`, `HeightProductGerm`, `PrescribedCutFamilies`):**
   Bundles ambient framed cut retractions, bicollars, cut reflections, flow
   windows, multi-codimension corner collars with their commuting idempotent
   `cornerFaceProjection` linear algebra, ambient diffeotopy equivalence of
   competing collars, `HasHeightProductGerm` vertical curves and diffeomorphism
   invariance, and finite prescribed-level cut covers.

3. **Reading sphere collars, spatial slabs, exact spatial extension, tube
   clocks & framed spatial transport (`ReadingSphereCollar`, `SpatialSlabs`,
   `ExactSpatialExtension`, `TubeClock`, `FramedSpatialTransport`):**
   Chains ball-free reading shells into transverse reading spheres and outer
   reading collars, equips `SpatialTransport` with identity, inversion,
   composition, and height-reparametrization operations, packages range-bounded
   `TubeClock` suspensions, and proves exact normal-germ pullback under
   compactly supported ambient suspensions.

4. **Cross-pillar compatibility, functoriality & transport bridges:**
   Connects parameterized framed tubes directly to suspended framed spatial
   transports, links transverse reading spheres to height-product germs and
   ambient collar transitions, unites relative tubes with radial collars and
   regular continuations, and lifts collar-protected families into finite
   prescribed-level cut covers.

5. **Master grand-unification assembly (`FramedTubeCutCollarTransportSystem`):**
   Combines all three pillar packages and proves unified master existence
   theorems spanning all fifteen leaves.
-/

@[expose] public noncomputable section

namespace ExoticS4.Lib.Movie.FramedTubeCutCollarTransportAssembly

open Set Filter Function Metric TauCeti ExoticS4.Movie
open scoped Manifold ContDiff Topology

/-! ### Section 1: Framed Tubes, Parameterized Tubes, Radial Collars & Germs -/

section FramedTubeCore

variable {E H B F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace B] [ChartedSpace H B] [IsManifold I ∞ B]
  [TopologicalSpace.PseudoMetrizableSpace B] [Nonempty B]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- Packaged fiberwise normal-coordinate inverse on an open neighbourhood of
the entire zero section, retaining the exact base parameter and original normal
defining map `φ` (Paper F l.587–598). -/
structure NormalCoordinateInverseData (φ : B × F → F) (O : Set (B × F)) where
  /-- The jointly smooth partial diffeomorphism inverting `φ` fibrewise. -/
  diffeo : PartialDiffeomorph (I.prod 𝓘(ℝ, F)) (I.prod 𝓘(ℝ, F)) (B × F) (B × F) ∞
  /-- Every point of the zero section lies in `diffeo.source`. -/
  zero_mem_source : ∀ x : B, (x, (0 : F)) ∈ diffeo.source
  /-- The source lies inside the prescribed open domain `O`. -/
  source_subset : diffeo.source ⊆ O
  /-- Every point of the zero section lies in `diffeo.target`. -/
  zero_mem_target : ∀ x : B, (x, (0 : F)) ∈ diffeo.target
  /-- Forward formula keeping the base point and reading `φ`. -/
  apply_eq : ∀ p : B × F, diffeo p = (p.1, φ p)
  /-- Inverse keeps the base point and inverts `φ` on `diffeo.target`. -/
  symm_spec : ∀ p ∈ diffeo.target, (diffeo.symm p).1 = p.1 ∧ φ (diffeo.symm p) = p.2
  /-- Inverse fixes the entire zero section pointwise. -/
  symm_zero : ∀ x : B, diffeo.symm (x, 0) = (x, 0)

/-- Construct a `NormalCoordinateInverseData` from a smooth fibrewise
transverse normal defining map along the zero section (Paper F l.587–598). -/
theorem exists_normalCoordinateInverseData {φ : B × F → F} {O : Set (B × F)}
    (hφ : ContMDiffOn (I.prod 𝓘(ℝ, F)) 𝓘(ℝ, F) ∞ φ O)
    (hO : IsOpen O) (hzeroO : ∀ x, (x, (0 : F)) ∈ O)
    (hzero : ∀ x, φ (x, 0) = 0)
    (htrans : ∀ x, (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F) (fun v => φ (x, v)) 0).IsInvertible) :
    Nonempty (NormalCoordinateInverseData (I := I) φ O) := by
  obtain ⟨Φ, hs, hsub, ht, hΦ, hsymm, h0⟩ :=
    exists_normalCoordinateInverse hφ hO hzeroO hzero htrans
  exact ⟨⟨Φ, hs, hsub, ht, hΦ, hsymm, h0⟩⟩

namespace NormalCoordinateInverseData

variable {φ : B × F → F} {O : Set (B × F)}
  (D : NormalCoordinateInverseData (I := I) φ O)

omit [CompleteSpace E] [I.Boundaryless] [IsManifold I ∞ B]
  [TopologicalSpace.PseudoMetrizableSpace B] [Nonempty B] [CompleteSpace F] in
/-- The forward partial diffeomorphism fixes the entire zero section. -/
theorem map_zero_section (x : B) : D.diffeo (x, 0) = (x, 0) := by
  have h := D.diffeo.right_inv (D.zero_mem_target x)
  simpa only [PartialDiffeomorph.coe_toPartialEquiv_symm, D.symm_zero x] using h

omit [CompleteSpace E] [I.Boundaryless] [IsManifold I ∞ B]
  [TopologicalSpace.PseudoMetrizableSpace B] [Nonempty B] [CompleteSpace F] in
/-- The inverse preserves the base coordinate on `D.diffeo.target`. -/
theorem symm_fst_eq {p : B × F} (hp : p ∈ D.diffeo.target) :
    (D.diffeo.symm p).1 = p.1 :=
  (D.symm_spec p hp).1

omit [CompleteSpace E] [I.Boundaryless] [IsManifold I ∞ B]
  [TopologicalSpace.PseudoMetrizableSpace B] [Nonempty B] [CompleteSpace F] in
/-- Evaluating `φ` after `D.diffeo.symm` recovers the target normal coordinate. -/
theorem phi_symm_eq {p : B × F} (hp : p ∈ D.diffeo.target) :
    φ (D.diffeo.symm p) = p.2 :=
  (D.symm_spec p hp).2

omit [CompleteSpace E] [I.Boundaryless] [IsManifold I ∞ B]
  [TopologicalSpace.PseudoMetrizableSpace B] [Nonempty B] [CompleteSpace F] in
/-- On `D.diffeo.source`, `φ p = 0` holds if and only if `p.2 = 0`. -/
theorem phi_eq_zero_iff_snd_zero {p : B × F} (hp : p ∈ D.diffeo.source) :
    φ p = 0 ↔ p.2 = 0 := by
  constructor
  · intro hφ0
    have hmap : D.diffeo p = (p.1, (0 : F)) := by
      rw [D.apply_eq, hφ0]
    have hinv := D.diffeo.left_inv hp
    rw [hmap, PartialDiffeomorph.coe_toPartialEquiv_symm, D.symm_zero p.1] at hinv
    exact (congrArg Prod.snd hinv).symm
  · intro hp0
    have heq : p = (p.1, (0 : F)) := Prod.ext rfl hp0
    have hmap := D.map_zero_section p.1
    rw [D.apply_eq] at hmap
    exact heq.symm ▸ congrArg Prod.snd hmap

omit [CompleteSpace E] [I.Boundaryless] [IsManifold I ∞ B]
  [TopologicalSpace.PseudoMetrizableSpace B] [Nonempty B] [CompleteSpace F] in
/-- Over any compact subset `K ⊆ B`, a single positive closed normal disc fits
inside both `D.diffeo.source` and `D.diffeo.target` (Paper F l.587–598). -/
theorem exists_uniform_disc {K : Set B} (hK : IsCompact K) :
    ∃ ε : ℝ, 0 < ε ∧
      K ×ˢ closedBall (0 : F) ε ⊆ D.diffeo.source ∧
      K ×ˢ closedBall (0 : F) ε ⊆ D.diffeo.target := by
  obtain ⟨ε, hε, hsub⟩ := exists_uniformNormalDisc hK
    (D.diffeo.open_source.inter D.diffeo.open_target)
    (fun x _ => ⟨D.zero_mem_source x, D.zero_mem_target x⟩)
  exact ⟨ε, hε, hsub.trans inter_subset_left, hsub.trans inter_subset_right⟩

omit [CompleteSpace E] [I.Boundaryless] [IsManifold I ∞ B]
  [TopologicalSpace.PseudoMetrizableSpace B] [Nonempty B] [CompleteSpace F] in
/-- On any uniform disc contained in `D.diffeo.source`, `φ (x, ·)` is injective
in each fibre `x ∈ K`. -/
theorem fiber_injective_on_disc {K : Set B} {ε : ℝ}
    (hsub : K ×ˢ closedBall (0 : F) ε ⊆ D.diffeo.source)
    {x : B} (hx : x ∈ K) :
    InjOn (fun v => φ (x, v)) (closedBall (0 : F) ε) := by
  intro v₁ hv₁ v₂ hv₂ hEq
  have h1 : (x, v₁) ∈ D.diffeo.source := hsub ⟨hx, hv₁⟩
  have h2 : (x, v₂) ∈ D.diffeo.source := hsub ⟨hx, hv₂⟩
  have hD : D.diffeo (x, v₁) = D.diffeo (x, v₂) := by
    dsimp only at hEq
    rw [D.apply_eq, D.apply_eq, hEq]
  have hpair := D.diffeo.injOn h1 h2 hD
  exact congrArg Prod.snd hpair

omit [CompleteSpace E] [I.Boundaryless] [IsManifold I ∞ B]
  [TopologicalSpace.PseudoMetrizableSpace B] [Nonempty B] [CompleteSpace F] in
/-- Every target normal value `w ∈ closedBall 0 ε` over `x ∈ K` is realized by
a unique point in the same fibre of `D.diffeo.source`. -/
theorem fiber_surjective_on_target_disc {K : Set B} {ε : ℝ}
    (hsub : K ×ˢ closedBall (0 : F) ε ⊆ D.diffeo.target)
    {x : B} (hx : x ∈ K) {w : F} (hw : w ∈ closedBall (0 : F) ε) :
    ∃ v : F, (x, v) ∈ D.diffeo.source ∧ φ (x, v) = w := by
  have hp : (x, w) ∈ D.diffeo.target := hsub ⟨hx, hw⟩
  refine ⟨(D.diffeo.symm (x, w)).2, ?_, ?_⟩
  · have hmem : D.diffeo.symm (x, w) ∈ D.diffeo.source := D.diffeo.map_target hp
    rwa [show ((x, (D.diffeo.symm (x, w)).2) : B × F) = D.diffeo.symm (x, w) from
      Prod.ext (D.symm_fst_eq hp).symm rfl]
  · rw [show ((x, (D.diffeo.symm (x, w)).2) : B × F) = D.diffeo.symm (x, w) from
      Prod.ext (D.symm_fst_eq hp).symm rfl]
    exact D.phi_symm_eq hp

end NormalCoordinateInverseData

end FramedTubeCore

section FramedTubeCharts

variable {E H B F V G A : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace B] [ChartedSpace H B] [IsManifold I ∞ B]
  [TopologicalSpace.PseudoMetrizableSpace B] [Nonempty B]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [TopologicalSpace G] {J : ModelWithCorners ℝ V G} [J.Boundaryless]
  [TopologicalSpace A] [ChartedSpace G A] [IsManifold J ∞ A]
  [TopologicalSpace.PseudoMetrizableSpace A]

/-- Packaged framed tubular coordinates built from an explicit smooth
retraction `r` and original normal equation `N` (Paper F l.596–598). -/
structure FramedTubeRetractionData (q : B → A) (r : A → B) (N : A → F) where
  /-- The partial diffeomorphism reading `(r y, N y)` near `range q`. -/
  diffeo : PartialDiffeomorph J (I.prod 𝓘(ℝ, F)) A (B × F) ∞
  /-- Every point of the embedded sheet lies in `diffeo.source`. -/
  core_mem_source : ∀ x : B, q x ∈ diffeo.source
  /-- Every point of the zero section lies in `diffeo.target`. -/
  zero_mem_target : ∀ x : B, (x, (0 : F)) ∈ diffeo.target
  /-- Forward formula reading retraction and normal equation. -/
  apply_eq : ∀ y : A, diffeo y = (r y, N y)
  /-- Inverse reads the normal coordinate back via `N`. -/
  normal_symm : ∀ p ∈ diffeo.target, N (diffeo.symm p) = p.2
  /-- Inverse maps the zero section onto `q`. -/
  symm_zero : ∀ x : B, diffeo.symm (x, 0) = q x

/-- Build `FramedTubeRetractionData` from a smooth embedding, retraction, and
regular defining equation (Paper F l.596–598). -/
theorem exists_framedTubeRetractionData {q : B → A} {r : A → B} {N : A → F}
    (hq : Manifold.IsSmoothEmbedding I J ∞ q) (hr : ContMDiff J I ∞ r)
    (hrq : LeftInverse r q) (hN : ContMDiff J 𝓘(ℝ, F) ∞ N)
    (hzero : ∀ x, N (q x) = 0)
    (hreg : ∀ x, IsRegularPoint J 𝓘(ℝ, F) N (q x))
    (hdim : Module.finrank ℝ E + Module.finrank ℝ F = Module.finrank ℝ V) :
    Nonempty (FramedTubeRetractionData (I := I) (J := J) q r N) := by
  obtain ⟨Φ, hs, ht, hΦ, hN', h0⟩ :=
    exists_framedTube_of_retraction hq hr hrq hN hzero hreg hdim
  exact ⟨⟨Φ, hs, ht, hΦ, hN', h0⟩⟩

namespace FramedTubeRetractionData

variable {q : B → A} {r : A → B} {N : A → F}
  (T : FramedTubeRetractionData (I := I) (J := J) q r N)

omit [FiniteDimensional ℝ E] [IsManifold I ∞ B]
  [TopologicalSpace.PseudoMetrizableSpace B] [Nonempty B]
  [FiniteDimensional ℝ F] [FiniteDimensional ℝ V] [J.Boundaryless]
  [IsManifold J ∞ A] [TopologicalSpace.PseudoMetrizableSpace A] in
/-- The forward map sends each sheet point `q x` to `(x, 0)`. -/
theorem map_core (x : B) : T.diffeo (q x) = (x, 0) := by
  have h := T.diffeo.right_inv (T.zero_mem_target x)
  simpa only [PartialDiffeomorph.coe_toPartialEquiv_symm, T.symm_zero x] using h

omit [FiniteDimensional ℝ E] [IsManifold I ∞ B]
  [TopologicalSpace.PseudoMetrizableSpace B] [Nonempty B]
  [FiniteDimensional ℝ F] [FiniteDimensional ℝ V] [J.Boundaryless]
  [IsManifold J ∞ A] [TopologicalSpace.PseudoMetrizableSpace A] in
/-- Inside the tubular source `T.diffeo.source`, the zero set of `N` is exactly
the embedded sheet `range q`. -/
theorem normal_eq_zero_iff_mem_range {y : A} (hy : y ∈ T.diffeo.source) :
    N y = 0 ↔ y ∈ range q := by
  constructor
  · intro hN0
    refine ⟨r y, ?_⟩
    have hmap : T.diffeo y = (r y, (0 : F)) := by
      rw [T.apply_eq, hN0]
    have hinv := T.diffeo.left_inv hy
    rw [hmap, PartialDiffeomorph.coe_toPartialEquiv_symm, T.symm_zero (r y)] at hinv
    exact hinv
  · rintro ⟨x, rfl⟩
    have h := T.map_core x
    rw [T.apply_eq] at h
    exact congrArg Prod.snd h

omit [FiniteDimensional ℝ E] [IsManifold I ∞ B]
  [TopologicalSpace.PseudoMetrizableSpace B] [Nonempty B]
  [FiniteDimensional ℝ F] [FiniteDimensional ℝ V] [J.Boundaryless]
  [IsManifold J ∞ A] [TopologicalSpace.PseudoMetrizableSpace A] in
/-- Over any compact subset `K ⊆ B`, a single closed normal disc fits inside
`T.diffeo.target`. -/
theorem exists_uniform_disc {K : Set B} (hK : IsCompact K) :
    ∃ ε : ℝ, 0 < ε ∧ K ×ˢ closedBall (0 : F) ε ⊆ T.diffeo.target :=
  exists_uniformNormalDisc hK T.diffeo.open_target (fun x _ => T.zero_mem_target x)

end FramedTubeRetractionData

/-- Packaged ambient framed tube chart for an embedded regular zero sheet `q`
with original defining map `N`, over an open neighbourhood `domain` of
`range q` (Paper F l.596–598). -/
structure FramedTubeChartData (q : B → A) (N : A → F) where
  /-- Ambient open tubular domain containing `range q`. -/
  domain : TopologicalSpace.Opens A
  /-- Inclusion of the embedded sheet in `domain`. -/
  range_subset : range q ⊆ domain
  /-- Partial diffeomorphism from `domain` to `B × F`. -/
  diffeo : PartialDiffeomorph J (I.prod 𝓘(ℝ, F)) domain (B × F) ∞
  /-- Every sheet point lies in `diffeo.source`. -/
  core_mem_source : ∀ x : B, (⟨q x, range_subset (mem_range_self x)⟩ : domain) ∈ diffeo.source
  /-- Every zero-section point lies in `diffeo.target`. -/
  zero_mem_target : ∀ x : B, (x, (0 : F)) ∈ diffeo.target
  /-- The inverse preserves the exact normal equation `N`. -/
  normal_symm : ∀ p ∈ diffeo.target, N (diffeo.symm p : A) = p.2
  /-- The inverse sends the zero section onto `q`. -/
  symm_zero : ∀ x : B, (diffeo.symm (x, 0) : A) = q x

/-- Existence of `FramedTubeChartData` without supplying a retraction
(Paper F l.596–598). -/
theorem exists_framedTubeChartData [I.Boundaryless] [T2Space A]
    [SecondCountableTopology A] {q : B → A} {N : A → F}
    (hq : Manifold.IsSmoothEmbedding I J ∞ q) (hN : ContMDiff J 𝓘(ℝ, F) ∞ N)
    (hzero : ∀ x, N (q x) = 0)
    (hreg : ∀ x, IsRegularPoint J 𝓘(ℝ, F) N (q x))
    (hdim : Module.finrank ℝ E + Module.finrank ℝ F = Module.finrank ℝ V) :
    Nonempty (FramedTubeChartData (I := I) (J := J) q N) := by
  obtain ⟨W, hW, Φ, hs, ht, hN', h0⟩ := exists_framedTube hq hN hzero hreg hdim
  exact ⟨⟨W, hW, Φ, hs, ht, hN', h0⟩⟩

namespace FramedTubeChartData

variable {q : B → A} {N : A → F}
  (T : FramedTubeChartData (I := I) (J := J) q N)

omit [FiniteDimensional ℝ E] [IsManifold I ∞ B]
  [TopologicalSpace.PseudoMetrizableSpace B] [Nonempty B]
  [FiniteDimensional ℝ F] [FiniteDimensional ℝ V] [J.Boundaryless]
  [IsManifold J ∞ A] [TopologicalSpace.PseudoMetrizableSpace A] in
/-- On `T.diffeo.target`, `N (T.diffeo.symm p)` vanishes iff `p.2 = 0`. -/
theorem normal_eq_zero_iff_on_target {p : B × F} (hp : p ∈ T.diffeo.target) :
    N (T.diffeo.symm p : A) = 0 ↔ p.2 = 0 := by
  rw [T.normal_symm p hp]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ B]
  [TopologicalSpace.PseudoMetrizableSpace B] [Nonempty B]
  [FiniteDimensional ℝ F] [FiniteDimensional ℝ V] [J.Boundaryless]
  [IsManifold J ∞ A] [TopologicalSpace.PseudoMetrizableSpace A] in
/-- The forward map sends each sheet point `⟨q x, _⟩` to `(x, 0)`. -/
theorem map_core (x : B) :
    T.diffeo ⟨q x, T.range_subset (mem_range_self x)⟩ = (x, 0) := by
  have hsub : T.diffeo.symm (x, 0) = ⟨q x, T.range_subset (mem_range_self x)⟩ :=
    Subtype.ext (T.symm_zero x)
  simpa only [PartialDiffeomorph.coe_toPartialEquiv_symm, hsub] using
    T.diffeo.right_inv (T.zero_mem_target x)

omit [FiniteDimensional ℝ E] [IsManifold I ∞ B]
  [TopologicalSpace.PseudoMetrizableSpace B] [Nonempty B]
  [FiniteDimensional ℝ F] [FiniteDimensional ℝ V] [J.Boundaryless]
  [IsManifold J ∞ A] [TopologicalSpace.PseudoMetrizableSpace A] in
/-- Over any compact subset `K ⊆ B`, a uniform closed normal disc fits inside
`T.diffeo.target`. -/
theorem exists_uniform_disc {K : Set B} (hK : IsCompact K) :
    ∃ ε : ℝ, 0 < ε ∧ K ×ˢ closedBall (0 : F) ε ⊆ T.diffeo.target :=
  exists_uniformNormalDisc hK T.diffeo.open_target (fun x _ => T.zero_mem_target x)

end FramedTubeChartData

/-- Packaged real-time spatial framed tube retaining actual height everywhere
on its target, including off the zero section (Paper F l.587–598). -/
structure SpatialFramedTubeData (q : ℝ × B → V) (N : ℝ × V → F) where
  /-- Ambient open neighbourhood in `ℝ × V`. -/
  domain : TopologicalSpace.Opens (ℝ × V)
  /-- Partial diffeomorphism into `(ℝ × B) × F`. -/
  diffeo : PartialDiffeomorph (𝓘(ℝ, ℝ).prod 𝓘(ℝ, V))
    ((𝓘(ℝ, ℝ).prod I).prod 𝓘(ℝ, F)) domain ((ℝ × B) × F) ∞
  /-- Every zero-section point `(p, 0)` lies in `diffeo.target`. -/
  zero_mem_target : ∀ p : ℝ × B, (p, (0 : F)) ∈ diffeo.target
  /-- The inverse preserves actual height and reads `N` as the normal factor. -/
  height_and_normal : ∀ p ∈ diffeo.target,
    (diffeo.symm p : ℝ × V).1 = p.1.1 ∧ N (diffeo.symm p : ℝ × V) = p.2
  /-- The inverse sends `((t, x), 0)` to `(t, q (t, x))`. -/
  symm_zero : ∀ p : ℝ × B, (diffeo.symm (p, 0) : ℝ × V) = (p.1, q p)

/-- Construct a `SpatialFramedTubeData` from a smooth embedded real-time family
and regular defining map (Paper F l.587–598). -/
theorem exists_spatialFramedTubeData [I.Boundaryless]
    {q : ℝ × B → V} {N : ℝ × V → F}
    (hq : Manifold.IsSmoothEmbedding (𝓘(ℝ, ℝ).prod I)
      (𝓘(ℝ, ℝ).prod 𝓘(ℝ, V)) ∞ (fun p => (p.1, q p)))
    (hN : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, V)) 𝓘(ℝ, F) ∞ N)
    (hzero : ∀ p, N (p.1, q p) = 0)
    (hreg : ∀ p, IsRegularPoint (𝓘(ℝ, ℝ).prod 𝓘(ℝ, V)) 𝓘(ℝ, F) N (p.1, q p))
    (hdim : Module.finrank ℝ E + Module.finrank ℝ F = Module.finrank ℝ V) :
    Nonempty (SpatialFramedTubeData (I := I) q N) := by
  obtain ⟨W, Φ, ht, hhn, h0⟩ := exists_spatialFramedTube hq hN hzero hreg hdim
  exact ⟨⟨W, Φ, ht, hhn, h0⟩⟩

namespace SpatialFramedTubeData

variable {q : ℝ × B → V} {N : ℝ × V → F}
  (T : SpatialFramedTubeData (I := I) q N)

omit [FiniteDimensional ℝ E] [IsManifold I ∞ B]
  [TopologicalSpace.PseudoMetrizableSpace B] [Nonempty B]
  [FiniteDimensional ℝ F] [FiniteDimensional ℝ V] in
/-- Over any compact height band `[a, b]` and compact base `K ⊆ B`, a single
uniform closed normal disc fits inside `T.diffeo.target`, preserving height
and reading `N` identically as the normal coordinate (Paper F l.587–598). -/
theorem exists_uniform_band_disc {a b : ℝ} {K : Set B} (hK : IsCompact K) :
    ∃ ε : ℝ, 0 < ε ∧
      (Icc a b ×ˢ K) ×ˢ closedBall (0 : F) ε ⊆ T.diffeo.target ∧
      ∀ s ∈ Icc a b, ∀ x ∈ K, ∀ v ∈ closedBall (0 : F) ε,
        (T.diffeo.symm ((s, x), v) : ℝ × V).1 = s ∧
        N (T.diffeo.symm ((s, x), v) : ℝ × V) = v := by
  obtain ⟨ε, hε, hdisc⟩ := exists_uniformNormalDisc (isCompact_Icc.prod hK)
    T.diffeo.open_target (fun p _ => T.zero_mem_target p)
  exact ⟨ε, hε, hdisc, fun s hs x hx v hv =>
    T.height_and_normal ((s, x), v) (hdisc ⟨⟨hs, hx⟩, hv⟩)⟩

end SpatialFramedTubeData

end FramedTubeCharts

section ParameterizedTubeCharts

variable {E H B EP HP P F V : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace B] [ChartedSpace H B] [IsManifold I ∞ B]
  [TopologicalSpace.PseudoMetrizableSpace B] [Nonempty B]
  [NormedAddCommGroup EP] [NormedSpace ℝ EP] [FiniteDimensional ℝ EP]
  [TopologicalSpace HP] {IP : ModelWithCorners ℝ EP HP} [IP.Boundaryless]
  [TopologicalSpace P] [ChartedSpace HP P] [IsManifold IP ∞ P]
  [T2Space P] [SecondCountableTopology P] [Nonempty P]
  [TopologicalSpace.PseudoMetrizableSpace P]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- Packaged parameterized framed tube over an arbitrary smooth parameter
manifold `P` inside a prescribed ambient open neighbourhood `O`
(Paper F l.587–598). -/
structure ParameterFramedTubeData (q : P × B → V) (N : P × V → F)
    (O : Set (P × V)) where
  /-- Ambient open domain contained in `O`. -/
  domain : TopologicalSpace.Opens (P × V)
  /-- Inclusion of `domain` into `O`. -/
  domain_subset : (domain : Set (P × V)) ⊆ O
  /-- Partial diffeomorphism retaining the entire parameter `P`. -/
  diffeo : PartialDiffeomorph (IP.prod 𝓘(ℝ, V)) ((IP.prod I).prod 𝓘(ℝ, F))
    domain ((P × B) × F) ∞
  /-- Every zero-section point lies in `diffeo.target`. -/
  zero_mem_target : ∀ p : P × B, (p, (0 : F)) ∈ diffeo.target
  /-- The inverse retains the parameter and reads `N` as the normal coordinate. -/
  param_and_normal : ∀ p ∈ diffeo.target,
    (diffeo.symm p : P × V).1 = p.1.1 ∧ N (diffeo.symm p : P × V) = p.2
  /-- The inverse sends `(p, 0)` to `(p.1, q p)`. -/
  symm_zero : ∀ p : P × B, (diffeo.symm (p, 0) : P × V) = (p.1, q p)

/-- Construct a `ParameterFramedTubeData` from `exists_parameterFramedTubeOn`
(Paper F l.587–598). -/
theorem exists_parameterFramedTubeData {q : P × B → V} {N : P × V → F}
    (hq : Manifold.IsSmoothEmbedding (IP.prod I) (IP.prod 𝓘(ℝ, V)) ∞
      (fun p => (p.1, q p))) {O : Set (P × V)} (hO : IsOpen O)
    (hqO : ∀ p, (p.1, q p) ∈ O)
    (hN : ContMDiffOn (IP.prod 𝓘(ℝ, V)) 𝓘(ℝ, F) ∞ N O)
    (hzero : ∀ p, N (p.1, q p) = 0)
    (hreg : ∀ p, IsRegularPoint (IP.prod 𝓘(ℝ, V)) 𝓘(ℝ, F) N (p.1, q p))
    (hdim : Module.finrank ℝ E + Module.finrank ℝ F = Module.finrank ℝ V) :
    Nonempty (ParameterFramedTubeData (I := I) (IP := IP) q N O) := by
  obtain ⟨W, hWO, Φ, ht, hpn, h0⟩ :=
    exists_parameterFramedTubeOn hq hO hqO hN hzero hreg hdim
  exact ⟨⟨W, hWO, Φ, ht, hpn, h0⟩⟩

namespace ParameterFramedTubeData

variable {q : P × B → V} {N : P × V → F} {O : Set (P × V)}
  (T : ParameterFramedTubeData (I := I) (IP := IP) q N O)

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ B]
  [TopologicalSpace.PseudoMetrizableSpace B] [Nonempty B]
  [FiniteDimensional ℝ EP] [IP.Boundaryless] [IsManifold IP ∞ P]
  [T2Space P] [SecondCountableTopology P] [Nonempty P]
  [TopologicalSpace.PseudoMetrizableSpace P]
  [FiniteDimensional ℝ F] [FiniteDimensional ℝ V] in
/-- Every image point of `T.diffeo.symm` lies inside the prescribed open
neighbourhood `O`. -/
theorem symm_mem_open (p : (P × B) × F) : (T.diffeo.symm p : P × V) ∈ O :=
  T.domain_subset (T.diffeo.symm p).property

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ B]
  [TopologicalSpace.PseudoMetrizableSpace B] [Nonempty B]
  [FiniteDimensional ℝ EP] [IP.Boundaryless] [IsManifold IP ∞ P]
  [T2Space P] [SecondCountableTopology P] [Nonempty P]
  [TopologicalSpace.PseudoMetrizableSpace P]
  [FiniteDimensional ℝ F] [FiniteDimensional ℝ V] in
/-- Over any compact parameter set `K₁ ⊆ P` and compact base set `K₂ ⊆ B`, a
single uniform normal disc fits inside `T.diffeo.target`, keeping the parameter
exact, reading `N`, and staying inside `O` (Paper F l.587–598). -/
theorem exists_uniform_compact_disc {K₁ : Set P} {K₂ : Set B}
    (hK₁ : IsCompact K₁) (hK₂ : IsCompact K₂) :
    ∃ ε : ℝ, 0 < ε ∧
      (K₁ ×ˢ K₂) ×ˢ closedBall (0 : F) ε ⊆ T.diffeo.target ∧
      ∀ s ∈ K₁, ∀ x ∈ K₂, ∀ v ∈ closedBall (0 : F) ε,
        (T.diffeo.symm ((s, x), v) : P × V) ∈ O ∧
        (T.diffeo.symm ((s, x), v) : P × V).1 = s ∧
        N (T.diffeo.symm ((s, x), v) : P × V) = v := by
  obtain ⟨ε, hε, hdisc⟩ := exists_uniformNormalDisc (hK₁.prod hK₂)
    T.diffeo.open_target (fun p _ => T.zero_mem_target p)
  exact ⟨ε, hε, hdisc, fun s hs x hx v hv =>
    let hpn := T.param_and_normal ((s, x), v) (hdisc ⟨⟨hs, hx⟩, hv⟩)
    ⟨T.symm_mem_open ((s, x), v), hpn.1, hpn.2⟩⟩

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ B]
  [TopologicalSpace.PseudoMetrizableSpace B] [Nonempty B]
  [FiniteDimensional ℝ EP] [IP.Boundaryless] [IsManifold IP ∞ P]
  [T2Space P] [SecondCountableTopology P] [Nonempty P]
  [TopologicalSpace.PseudoMetrizableSpace P]
  [FiniteDimensional ℝ F] [FiniteDimensional ℝ V] in
/-- On `T.diffeo.target`, `N` vanishes at `T.diffeo.symm p` iff `p.2 = 0`, in
which case the point equals `(p.1.1, q p.1)`. -/
theorem normal_eq_zero_iff_on_target {p : (P × B) × F} (hp : p ∈ T.diffeo.target) :
    N (T.diffeo.symm p : P × V) = 0 ↔ p.2 = 0 := by
  rw [(T.param_and_normal p hp).2]

end ParameterFramedTubeData

/-- Specialize `ParameterFramedTubeData` to a nonempty open real height window
`S : Opens ℝ` (the exact input geometry of `exists_framedSpatialTransport`,
Paper F l.587–598). -/
theorem exists_parameterFramedTubeData_realWindow
    {S : TopologicalSpace.Opens ℝ} [Nonempty S]
    {q : ℝ × B → V} {N : ℝ × V → F}
    (hq : Manifold.IsSmoothEmbedding (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, V)) ∞
      (fun p : S × B => (p.1, q (p.1, p.2))))
    {O : Set (S × V)} (hO : IsOpen O)
    (hqO : ∀ p : S × B, (p.1, q (p.1, p.2)) ∈ O)
    (hN : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, V)) 𝓘(ℝ, F) ∞
      (fun p : S × V => N (p.1, p.2)) O)
    (hzero : ∀ p : S × B, N (p.1, q (p.1, p.2)) = 0)
    (hreg : ∀ p : S × B, IsRegularPoint (𝓘(ℝ, ℝ).prod 𝓘(ℝ, V)) 𝓘(ℝ, F)
      (fun z : S × V => N (z.1, z.2)) (p.1, q (p.1, p.2)))
    (hdim : Module.finrank ℝ E + Module.finrank ℝ F = Module.finrank ℝ V) :
    Nonempty (ParameterFramedTubeData (I := I) (IP := 𝓘(ℝ, ℝ))
      (fun p : S × B => q (p.1, p.2)) (fun p : S × V => N (p.1, p.2)) O) :=
  exists_parameterFramedTubeData hq hO hqO hN hzero hreg hdim

end ParameterizedTubeCharts

section RadialCollarsAndGerms

variable {W : Type}

/-- Packaged radial-and-product collar equivalence at a ball chart `β` and
framed spherical link `L` (Paper F l.590–598). -/
structure RadialProductCollarData (S : SurfaceData W) (β : E4 → W)
    (L : FramedLink) where
  /-- The radial germ near the unit sphere in `E4`. -/
  radialGerm : RadialCollar.IsRadialGerm S β L
  /-- The equivalent smooth product collar germ near `Sphere × {1}`. -/
  productGerm : RadialCollar.IsProductGerm S β L

namespace RadialProductCollarData

/-- Build a `RadialProductCollarData` from a radial boundary germ
(Paper F l.590–598). -/
theorem ofRadialGerm {S : SurfaceData W} {β : E4 → W} {L : FramedLink}
    (h : RadialCollar.IsRadialGerm S β L) : RadialProductCollarData S β L :=
  ⟨h, RadialCollar.productGerm_of_radialGerm S β L h⟩

/-- Build a `RadialProductCollarData` from a product collar germ
(Paper F l.590–598). -/
theorem ofProductGerm {S : SurfaceData W} {β : E4 → W} {L : FramedLink}
    (h : RadialCollar.IsProductGerm S β L) : RadialProductCollarData S β L :=
  ⟨RadialCollar.radialGerm_of_productGerm S β L h, h⟩

/-- Along any positive ray `r • (u : E4)` (`0 < r`), the radial boundary
condition is equivalent to the product collar condition at `(u, 1 + log r)`
(Paper F l.590–598). -/
theorem radialCondition_ray_iff_product (S : SurfaceData W) (β : E4 → W)
    (L : FramedLink) (u : RadialCollar.Sphere) {r : ℝ} (hr : 0 < r) :
    RadialCollar.RadialCondition S β L (r • (u : E4)) ↔
      RadialCollar.ProductCondition S β L (u, 1 + Real.log r) := by
  have hpol : polar (u, 1 + Real.log r) = r • (u : E4) := by
    simp only [polar_apply, add_sub_cancel_left, Real.exp_log hr]
  rw [← hpol]
  exact RadialCollar.condition_polar_iff S β L (u, 1 + Real.log r)

/-- For a framed link `L`, evaluating `L.f` along a positive ray `r • u` yields
`RadialCollar.linkMap L u` independently of `r > 0` (Paper F l.596–598). -/
theorem linkMap_eq_ray (L : FramedLink) (u : RadialCollar.Sphere)
    {r : ℝ} (hr : 0 < r) :
    L.f (r • (u : E4)) = RadialCollar.linkMap L u := by
  have h := congrFun (RadialCollar.comp_polar L) (u, 1 + Real.log r)
  simpa only [Function.comp_apply, polar_apply, add_sub_cancel_left,
    Real.exp_log hr] using h

/-- Congruence of `RadialCollar.IsRadialGerm` when two `SurfaceData` agree in
defining map and carrier on a neighbourhood of `sphere 0 1` pulled back by `β`
(Paper F l.590–598). -/
theorem radialGerm_congr {S T : SurfaceData W} {β : E4 → W} {L : FramedLink}
    (hS : RadialCollar.IsRadialGerm S β L)
    (hEq : ∀ᶠ y in 𝓝ˢ (sphere (0 : E4) 1),
      S.f (β y) = T.f (β y) ∧ (β y ∈ S.carrier ↔ β y ∈ T.carrier)) :
    RadialCollar.IsRadialGerm T β L :=
  (hS.and hEq).mono fun _ ⟨hR, hf, hc⟩ =>
    ⟨hf.symm.trans hR.1, fun h1 => hc.symm.trans (hR.2 h1)⟩

/-- Congruence of `RadialCollar.IsProductGerm` under local agreement near the
input sphere (Paper F l.590–598). -/
theorem productGerm_congr {S T : SurfaceData W} {β : E4 → W} {L : FramedLink}
    (hS : RadialCollar.IsProductGerm S β L)
    (hEq : ∀ᶠ y in 𝓝ˢ (sphere (0 : E4) 1),
      S.f (β y) = T.f (β y) ∧ (β y ∈ S.carrier ↔ β y ∈ T.carrier)) :
    RadialCollar.IsProductGerm T β L :=
  RadialCollar.productGerm_of_radialGerm T β L
    (radialGerm_congr (RadialCollar.radialGerm_of_productGerm S β L hS) hEq)

end RadialProductCollarData

/-- Complete input-collar atlas of a `Filling`, bundling the radial/product
collar equivalences and polar local diffeomorphism certificates for every
input ball `i : Fin F.n` (Paper F l.590–598). -/
structure FillingRadialCollarAtlas [TopologicalSpace W] [ChartedSpace E4 W]
    [IsManifold (𝓡 4) ∞ W] {H : FramedLink → Type}
    {o : TauCeti.Manifold.Orientation (𝓡 4) W (Fin 4)} {c : SurfaceData W}
    (F : Filling H W o c) where
  /-- Simultaneous radial and product collar data at each input ball `i`. -/
  collar : ∀ i : Fin F.n, RadialProductCollarData F.surface (F.chart i) (F.link i)
  /-- Polar coordinates are a smooth local diffeomorphism along each unit sphere. -/
  localDiffeo : ∀ (i : Fin F.n) (u : RadialCollar.Sphere),
    IsLocalDiffeomorphAt ((𝓡 3).prod 𝓘(ℝ, ℝ)) (𝓡 4) ∞
      (RadialCollar.chart (F.chart i)) (u, (1 : ℝ))

/-- Construct the `FillingRadialCollarAtlas` of any filling `F`
(Paper F l.590–598). -/
theorem FillingRadialCollarAtlas.ofFilling [TopologicalSpace W] [ChartedSpace E4 W]
    [IsManifold (𝓡 4) ∞ W] {H : FramedLink → Type}
    {o : TauCeti.Manifold.Orientation (𝓡 4) W (Fin 4)} {c : SurfaceData W}
    (F : Filling H W o c) : FillingRadialCollarAtlas F where
  collar i := ⟨F.collar i, (RadialCollar.filling_collar F i).1⟩
  localDiffeo i := (RadialCollar.filling_collar F i).2

/-- Every filling `F` with nonempty carrier admits simultaneously its complete
input radial-product collar atlas, a `RegularContinuation`, and global framed
tubular coordinates along the entire continued sheet (combining `RadialCollars`,
`Continuation`, and `RelativeTube`; Paper F l.587–598). -/
theorem exists_filling_collarAtlas_and_framedCoordinates
    [TopologicalSpace W] [ChartedSpace E4 W] [IsManifold (𝓡 4) ∞ W]
    [T2Space W] [SecondCountableTopology W]
    [TopologicalSpace.PseudoMetrizableSpace W]
    {H : FramedLink → Type}
    {o : TauCeti.Manifold.Orientation (𝓡 4) W (Fin 4)} {c : SurfaceData W}
    (F : Filling H W o c) (hne : F.surface.carrier.Nonempty) :
    FillingRadialCollarAtlas F ∧
      ∃ C : RegularContinuation F.surface (⋃ i, F.chart i '' ball 0 1),
        letI := C.chartedSpace
        ∃ U : TopologicalSpace.Opens C.domain,
          ∃ Φ : PartialDiffeomorph (𝓡 4) ((𝓘(ℝ, Fin 2 → ℝ)).prod 𝓘(ℝ, E2))
            U (C.sheet.carrier × E2) ∞,
            (∀ x, (x, (0 : E2)) ∈ Φ.target) ∧
            (∀ p ∈ Φ.target, F.surface.f ((Φ.symm p : C.domain) : W) = p.2) ∧
            ∀ x, ((Φ.symm (x, 0) : C.domain) : W) = (x : W) := by
  obtain ⟨C⟩ := exists_regularContinuation F.isFramedSurface
  obtain ⟨x₀, hx₀⟩ := hne
  have : Nonempty C.sheet.carrier :=
    ⟨⟨x₀, C.cover hx₀, F.isFramedSurface.f_eq_zero x₀ hx₀⟩⟩
  obtain ⟨U, Φ, ht, hN, h0⟩ := C.exists_framedCoordinates
  exact ⟨FillingRadialCollarAtlas.ofFilling F, C, U, Φ, ht, hN, h0⟩

/-- Over any compact subset `K` of the continued sheet `C.sheet.carrier`,
`RegularContinuation.exists_framedCoordinates` supplies a uniform closed normal
disc of positive radius (combining `RelativeTube` and `FramedTube`;
Paper F l.587–598). -/
theorem regularContinuation_exists_framedCoordinates_disc
    [TopologicalSpace W] [ChartedSpace E4 W] [IsManifold (𝓡 4) ∞ W]
    [T2Space W] [SecondCountableTopology W]
    [TopologicalSpace.PseudoMetrizableSpace W]
    {S : SurfaceData W} {hole : Set W} (C : RegularContinuation S hole)
    [Nonempty C.sheet.carrier] {K : Set C.sheet.carrier} (hK : IsCompact K) :
    letI := C.chartedSpace
    ∃ U : TopologicalSpace.Opens C.domain,
      ∃ Φ : PartialDiffeomorph (𝓡 4) ((𝓘(ℝ, Fin 2 → ℝ)).prod 𝓘(ℝ, E2))
        U (C.sheet.carrier × E2) ∞,
        ∃ ε : ℝ, 0 < ε ∧
          K ×ˢ closedBall (0 : E2) ε ⊆ Φ.target ∧
          (∀ p ∈ Φ.target, S.f ((Φ.symm p : C.domain) : W) = p.2) ∧
          ∀ x, ((Φ.symm (x, 0) : C.domain) : W) = (x : W) := by
  let := C.chartedSpace
  obtain ⟨U, Φ, ht, hN, h0⟩ := C.exists_framedCoordinates
  obtain ⟨ε, hε, hdisc⟩ := exists_uniformNormalDisc hK Φ.open_target (fun x _ => ht x)
  exact ⟨U, Φ, ε, hε, hdisc, hN, h0⟩

end RadialCollarsAndGerms

section TubeGermAndRelativeBridge

variable {W M : Type} [TopologicalSpace W] [ChartedSpace E4 W]
  [TopologicalSpace M] [ChartedSpace (Fin 2 → ℝ) M]

/-- If two `FramedTube` structures for the same embedding `ι` have agreeing
normal coordinates on a neighbourhood of `range ι \ hole`, then their cut
surfaces have `SurfaceData.SameGerm` (Paper F l.590–598). -/
theorem framedTube_cutSurface_sameGerm {ι : M → W} (T₁ T₂ : FramedTube ι)
    (hole : Set W)
    (hEq : ∀ᶠ y in 𝓝ˢ (range ι \ hole), T₁.definingMap y = T₂.definingMap y) :
    (T₁.cutSurface hole).SameGerm (T₂.cutSurface hole) :=
  ⟨rfl, hEq⟩

/-- On points of `T.domain`, the radial boundary condition for `T.cutSurface`
reduces directly to reading the second inverse coordinate of `T.coordinates`
(combining `TubeGerm` and `RadialCollars`; Paper F l.590–598). -/
theorem framedTube_radialCondition_on_domain {ι : M → W} (T : FramedTube ι)
    (hole : Set W) (β : E4 → W) (L : FramedLink) {y : E4}
    (hy : β y ∈ T.domain) :
    RadialCollar.RadialCondition (T.cutSurface hole) β L y ↔
      (T.coordinates.symm ⟨β y, hy⟩).2 = L.f y ∧
        (1 ≤ ‖y‖ → (β y ∈ range ι \ hole ↔ y ∈ L.cone)) := by
  simp only [RadialCollar.RadialCondition, FramedTube.cutSurface,
    T.definingMap_on ⟨β y, hy⟩]

/-- A `FramedTube` cut surface has a radial boundary germ iff it has the
corresponding product collar germ (Paper F l.590–598). -/
theorem framedTube_radialGerm_iff_productGerm {ι : M → W} (T : FramedTube ι)
    (hole : Set W) (β : E4 → W) (L : FramedLink) :
    RadialCollar.IsRadialGerm (T.cutSurface hole) β L ↔
      RadialCollar.IsProductGerm (T.cutSurface hole) β L :=
  RadialCollar.radialGerm_iff_productGerm (T.cutSurface hole) β L

/-- If two `FramedTube` fillings share the same charts, links, and labels and
their defining maps agree near the punctured sheet, then the resulting fillings
are isotopic (`Filling.Isotopic`, combining `TubeGerm` and `Germs`;
Paper F l.596–601). -/
theorem framedTube_toFilling_isotopic_of_sameGerm [IsManifold (𝓡 4) ∞ W]
    {ι : M → W} (T₁ T₂ : FramedTube ι) {H : FramedLink → Type}
    (o : TauCeti.Manifold.Orientation (𝓡 4) W (Fin 4)) (c : SurfaceData W)
    (n : ℕ) (chart : Fin n → E4 → W) (link : Fin n → FramedLink)
    (label : ∀ i, H (link i)) (hchart : ∀ i, IsBallChart o (chart i))
    (hdisjoint : Pairwise (Function.onFun Disjoint fun i => chart i '' closedBall 0 1))
    (hclosed : IsClosed (range ι \ ⋃ i, chart i '' ball 0 1))
    (hcollar₁ : ∀ i, RadialCollar.IsProductGerm
      (T₁.cutSurface (⋃ i, chart i '' ball 0 1)) (chart i) (link i))
    (hcollar₂ : ∀ i, RadialCollar.IsProductGerm
      (T₂.cutSurface (⋃ i, chart i '' ball 0 1)) (chart i) (link i))
    (hend₁ : ∀ᶠ x in cocompact W, T₁.definingMap x = c.f x ∧
      (x ∈ range ι \ ⋃ i, chart i '' ball 0 1 ↔ x ∈ c.carrier))
    (hend₂ : ∀ᶠ x in cocompact W, T₂.definingMap x = c.f x ∧
      (x ∈ range ι \ ⋃ i, chart i '' ball 0 1 ↔ x ∈ c.carrier))
    (hEq : ∀ᶠ y in 𝓝ˢ (range ι \ ⋃ i, chart i '' ball 0 1),
      T₁.definingMap y = T₂.definingMap y) :
    (T₁.toFilling o c n chart link label hchart hdisjoint hclosed hcollar₁ hend₁).Isotopic
      (T₂.toFilling o c n chart link label hchart hdisjoint hclosed hcollar₂ hend₂) :=
  Filling.isotopic_of_sameGerm _ _ (Equiv.refl (Fin n)) (fun _ => rfl)
    (fun _ => Filter.EventuallyEq.rfl)
    (framedTube_cutSurface_sameGerm T₁ T₂ _ hEq)

/-- The `FillingRadialCollarAtlas` of `T.toFilling` recovers `T.definingMap`
on the entire tube domain `T.domain` (combining `TubeGerm` and `RadialCollars`;
Paper F l.590–598). -/
theorem framedTube_toFilling_collar_definingMap [IsManifold (𝓡 4) ∞ W]
    {ι : M → W} (T : FramedTube ι) {H : FramedLink → Type}
    (o : TauCeti.Manifold.Orientation (𝓡 4) W (Fin 4)) (c : SurfaceData W)
    (n : ℕ) (chart : Fin n → E4 → W) (link : Fin n → FramedLink)
    (label : ∀ i, H (link i)) (hchart : ∀ i, IsBallChart o (chart i))
    (hdisjoint : Pairwise (Function.onFun Disjoint fun i => chart i '' closedBall 0 1))
    (hclosed : IsClosed (range ι \ ⋃ i, chart i '' ball 0 1))
    (hcollar : ∀ i, RadialCollar.IsProductGerm
      (T.cutSurface (⋃ i, chart i '' ball 0 1)) (chart i) (link i))
    (hend : ∀ᶠ x in cocompact W, T.definingMap x = c.f x ∧
      (x ∈ range ι \ ⋃ i, chart i '' ball 0 1 ↔ x ∈ c.carrier)) :
    let F := T.toFilling o c n chart link label hchart hdisjoint hclosed hcollar hend
    FillingRadialCollarAtlas F ∧
      ∀ y : T.domain, F.surface.f (y : W) = (T.coordinates.symm y).2 :=
  ⟨FillingRadialCollarAtlas.ofFilling _, fun y => T.definingMap_on y⟩

end TubeGermAndRelativeBridge

section RelativeFramedTubeAPI

variable {B : Type} [TopologicalSpace B] [ChartedSpace (Fin 2 → ℝ) B]

/-- Evaluating `T.normal` on `T.coordinates.symm p` recovers the exact target
normal coordinate `p.2` everywhere on `T.coordinates.target`
(Paper F l.587–598). -/
theorem relativeFramedTube_normal_on_target {q : B → E4} {A : B → E4 →L[ℝ] E2}
    {P : E4 → E2} {K : Set E4} (T : RelativeFramedTube q A P K)
    {p : B × E2} (hp : p ∈ T.coordinates.target) :
    T.normal (T.coordinates.symm p : E4) = p.2 := by
  have h := T.normal_coordinate (T.coordinates.symm p)
  have hr := congrArg Prod.snd (T.coordinates.right_inv hp)
  exact h.symm.trans hr

/-- On `T.coordinates.target`, `T.normal (T.coordinates.symm p) = 0` holds iff
`p.2 = 0` (Paper F l.587–598). -/
theorem relativeFramedTube_normal_eq_zero_iff_on_target {q : B → E4}
    {A : B → E4 →L[ℝ] E2} {P : E4 → E2} {K : Set E4}
    (T : RelativeFramedTube q A P K) {p : B × E2} (hp : p ∈ T.coordinates.target) :
    T.normal (T.coordinates.symm p : E4) = 0 ↔ p.2 = 0 := by
  rw [relativeFramedTube_normal_on_target T hp]

/-- When every prescribed normal covector `A b` is surjective, every point
`q b` of the embedded sheet is a regular point of `T.normal`
(Paper F l.596–598). -/
theorem relativeFramedTube_isRegularPoint {q : B → E4} {A : B → E4 →L[ℝ] E2}
    {P : E4 → E2} {K : Set E4} (T : RelativeFramedTube q A P K)
    (hA : ∀ b, Surjective (A b)) (b : B) :
    IsRegularPoint (𝓡 4) 𝓘(ℝ, E2) T.normal (q b) :=
  isRegularPoint_iff_surjective_fderiv.mpr ((T.framing b).symm ▸ hA b)

/-- Over any compact subset `B₀ ⊆ B`, a single positive closed normal disc fits
inside `T.coordinates.target` and reads `T.normal` identically as the normal
coordinate (combining `RelativeTube` and `FramedTube`; Paper F l.587–598). -/
theorem relativeFramedTube_exists_uniform_disc {q : B → E4}
    {A : B → E4 →L[ℝ] E2} {P : E4 → E2} {K : Set E4}
    (T : RelativeFramedTube q A P K) {B₀ : Set B} (hB₀ : IsCompact B₀) :
    ∃ ε : ℝ, 0 < ε ∧
      B₀ ×ˢ closedBall (0 : E2) ε ⊆ T.coordinates.target ∧
      ∀ b ∈ B₀, ∀ v ∈ closedBall (0 : E2) ε,
        T.normal (T.coordinates.symm (b, v) : E4) = v := by
  obtain ⟨ε, hε, hdisc⟩ := exists_uniformNormalDisc hB₀
    T.coordinates.open_target (fun b _ => T.target_zero b)
  exact ⟨ε, hε, hdisc, fun b hb v hv =>
    relativeFramedTube_normal_on_target T (hdisc ⟨hb, hv⟩)⟩

/-- On any carrier contained in the protected set `K`, `⟨carrier, T.normal⟩`
and `⟨carrier, P⟩` share the exact same germ (`SurfaceData.SameGerm`;
Paper F l.587–598). -/
theorem relativeFramedTube_sameGerm_on_protected {q : B → E4}
    {A : B → E4 →L[ℝ] E2} {P : E4 → E2} {K carrier : Set E4}
    (T : RelativeFramedTube q A P K) (hsub : carrier ⊆ K) :
    (⟨carrier, T.normal⟩ : SurfaceData E4).SameGerm ⟨carrier, P⟩ :=
  ⟨rfl, T.collar.filter_mono (nhdsSet_mono hsub)⟩

/-- Every input ball of `RelativeFramedTube.toBallFilling` carries a smooth
product collar germ with `T.normal` and polar local diffeomorphism
(combining `RelativeTube` and `RadialCollars`; Paper F l.582–598). -/
theorem relativeFramedTube_toBallFilling_collarAtlas
    {q : B → E4} {A : B → E4 →L[ℝ] E2} {P : E4 → E2} {K : Set E4}
    (T : RelativeFramedTube q A P K)
    {H : FramedLink → Type} {L : FramedLink}
    (n : ℕ) (chart : Fin n → E4 → E4) (link : Fin n → FramedLink)
    (label : ∀ i, H (link i))
    (hchart : ∀ i, IsBallChart stdOrientation (chart i))
    (hdisjoint : Pairwise (Function.onFun Disjoint fun i => chart i '' closedBall 0 1))
    {carrier : Set E4} (hclosed : IsClosed carrier)
    (hmiss : Disjoint carrier (⋃ i, chart i '' ball 0 1))
    (hinner : range q \ ⋃ i, chart i '' ball 0 1 ⊆ carrier)
    (hA : ∀ b, Surjective (A b))
    (hprotected : ∀ x ∈ carrier \ range q, x ∈ K ∧
      FramedAt (⟨carrier, P⟩ : SurfaceData E4) (⋃ i, chart i '' ball 0 1) x)
    (hKchart : ∀ i, chart i '' sphere 0 1 ⊆ K)
    (hcollar : ∀ i, RadialCollar.IsRadialGerm
      (⟨carrier, P⟩ : SurfaceData E4) (chart i) (link i))
    (hend : ∀ᶠ x in cocompact E4, x ∈ K ∧ P x = L.f x ∧
      (x ∈ carrier ↔ x ∈ L.cone)) :
    let F := T.toBallFilling n chart link label hchart hdisjoint hclosed hmiss
      hinner hA hprotected hKchart hcollar hend
    FillingRadialCollarAtlas F ∧
      ∀ i : Fin n, RadialCollar.IsProductGerm
        (⟨carrier, T.normal⟩ : SurfaceData E4) (chart i) (link i) := by
  let F := T.toBallFilling n chart link label hchart hdisjoint hclosed hmiss
    hinner hA hprotected hKchart hcollar hend
  exact ⟨FillingRadialCollarAtlas.ofFilling F,
    fun i => (RadialCollar.filling_collar F i).1⟩

/-- Packaged `RelativeFramedTube` together with agreement of its base
projection `R` and normal equation `P` near the protected set `K`
(Paper F l.587–598). -/
structure ProjectedRelativeFramedTube (q : B → E4) (A : B → E4 →L[ℝ] E2)
    (R : E4 → B) (P : E4 → E2) (K : Set E4) where
  /-- The underlying relative framed tube. -/
  tube : RelativeFramedTube q A P K
  /-- On an ambient neighbourhood of `K`, `tube.coordinates` equals `(R, P)`. -/
  near_protected : ∀ᶠ y in 𝓝ˢ K, ∀ hy : y ∈ tube.domain,
    tube.coordinates ⟨y, hy⟩ = (R y, P y)

/-- Construct a `ProjectedRelativeFramedTube` from `exists_relativeFramedTube_with_projection`
(Paper F l.587–598). -/
theorem exists_projectedRelativeFramedTube [IsManifold 𝓘(ℝ, Fin 2 → ℝ) ∞ B]
    [Nonempty B] {q : B → E4}
    (hq : Manifold.IsSmoothEmbedding 𝓘(ℝ, Fin 2 → ℝ) (𝓡 4) ∞ q)
    {A : B → E4 →L[ℝ] E2}
    (hA : ContMDiff 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ, E4 →L[ℝ] E2) ∞ A)
    (hAtan : ∀ b, (A b).comp (mvfderiv 𝓘(ℝ, Fin 2 → ℝ) q b) = 0)
    (hAsurj : ∀ b, Surjective (A b))
    {O V K : Set E4} (hO : IsOpen O) (hqO : range q ⊆ O)
    (hV : IsOpen V) (hK : IsClosed K) (hKV : K ⊆ V)
    {R : E4 → B} (hR : ContMDiffOn (𝓡 4) 𝓘(ℝ, Fin 2 → ℝ) ∞ R (O ∩ V))
    (hRq : ∀ b, q b ∈ V → R (q b) = b) {P : E4 → E2}
    (hP : ContDiffOn ℝ ∞ P (O ∩ V))
    (hPA : ∀ b, q b ∈ V → P (q b) = 0 ∧ fderiv ℝ P (q b) = A b) :
    Nonempty (ProjectedRelativeFramedTube q A R P K) := by
  obtain ⟨T, hT⟩ := exists_relativeFramedTube_with_projection hq hA hAtan hAsurj
    hO hqO hV hK hKV hR hRq hP hPA
  exact ⟨⟨T, hT⟩⟩

/-- At every point `y` near `K` lying in `T.tube.domain`, the base coordinate
of `T.tube.coordinates` equals `R y` and its normal coordinate equals `P y`. -/
theorem ProjectedRelativeFramedTube.eventually_components
    {q : B → E4} {A : B → E4 →L[ℝ] E2} {R : E4 → B} {P : E4 → E2} {K : Set E4}
    (T : ProjectedRelativeFramedTube q A R P K) :
    ∀ᶠ y in 𝓝ˢ K, ∀ hy : y ∈ T.tube.domain,
      (T.tube.coordinates ⟨y, hy⟩).1 = R y ∧
      (T.tube.coordinates ⟨y, hy⟩).2 = P y :=
  T.near_protected.mono fun _ hy hdom =>
    ⟨congrArg Prod.fst (hy hdom), congrArg Prod.snd (hy hdom)⟩

end RelativeFramedTubeAPI

/-! ### Section 2: Framed Cut Collars, Corner Collars, Transitions & Prescribed Cuts -/

section FramedCutCollarAPI

variable {X : ClosedSmooth4}

/-- Two compact sets inside open targets under a single global flow share one
uniform positive two-sided flow window (Paper F l.692–713). -/
theorem exists_common_flowWindow (φ : Flow ℝ X) {K₁ K₂ O₁ O₂ : Set X}
    (hK₁ : IsCompact K₁) (hO₁ : IsOpen O₁) (hKO₁ : K₁ ⊆ O₁)
    (hK₂ : IsCompact K₂) (hO₂ : IsOpen O₂) (hKO₂ : K₂ ⊆ O₂) :
    ∃ ε > 0, ∃ V₁ V₂, IsOpen V₁ ∧ IsOpen V₂ ∧ K₁ ⊆ V₁ ∧ K₂ ⊆ V₂ ∧
      (∀ t ∈ ball 0 ε, ∀ x ∈ V₁, φ t x ∈ O₁) ∧
      (∀ t ∈ ball 0 ε, ∀ x ∈ V₂, φ t x ∈ O₂) := by
  obtain ⟨ε₁, hε₁, V₁, hV₁, hKV₁, h₁⟩ := exists_flowWindow φ hK₁ hO₁ hKO₁
  obtain ⟨ε₂, hε₂, V₂, hV₂, hKV₂, h₂⟩ := exists_flowWindow φ hK₂ hO₂ hKO₂
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, V₁, V₂, hV₁, hV₂, hKV₁, hKV₂, ?_, ?_⟩
  · intro t ht x hx
    exact h₁ t (ball_subset_ball (min_le_left ε₁ ε₂) ht) x hx
  · intro t ht x hx
    exact h₂ t (ball_subset_ball (min_le_right ε₁ ε₂) ht) x hx

/-- A two-sided flow window is symmetric under time reversal `t ↦ -t`. -/
theorem flowWindow_neg_time {φ : Flow ℝ X} {ε : ℝ} {V O : Set X}
    (hwin : ∀ t ∈ ball (0 : ℝ) ε, ∀ x ∈ V, φ t x ∈ O)
    {t : ℝ} (ht : t ∈ ball (0 : ℝ) ε) {x : X} (hx : x ∈ V) :
    φ (-t) x ∈ O :=
  hwin (-t) (by simpa only [mem_ball_zero_iff, norm_neg] using ht) x hx

/-- Packaged smooth ambient retraction onto a compact regular cut preserving
the complete framing near the cut sheet (Paper F l.692–713). -/
structure FramedCutRetractionData (S : SurfaceData X) (height : X → ℝ) where
  /-- Smooth ambient retraction map. -/
  retract : X → X
  /-- Global smoothness of `retract`. -/
  smooth : ContMDiff (𝓡 4) (𝓡 4) ∞ retract
  /-- The retraction fixes the zero level pointwise. -/
  fixes_cut : ∀ x : X, height x = 0 → retract x = x
  /-- Open neighbourhood of the zero level mapped into the zero level. -/
  cutDomain : Set X
  /-- Openness of `cutDomain`. -/
  isOpen_cutDomain : IsOpen cutDomain
  /-- The zero level is contained in `cutDomain`. -/
  cut_subset : height ⁻¹' {0} ⊆ cutDomain
  /-- Every point of `cutDomain` retracts onto the zero level. -/
  retract_to_cut : ∀ x ∈ cutDomain, height (retract x) = 0
  /-- Open neighbourhood of `S.carrier ∩ height ⁻¹' {0}` preserving `S.f`. -/
  framingDomain : Set X
  /-- Openness of `framingDomain`. -/
  isOpen_framingDomain : IsOpen framingDomain
  /-- The cut sheet is contained in `framingDomain`. -/
  sheet_subset : S.carrier ∩ height ⁻¹' {0} ⊆ framingDomain
  /-- `framingDomain` lies inside `cutDomain`. -/
  framing_subset_cut : framingDomain ⊆ cutDomain
  /-- Exact preservation of the defining map `S.f` on `framingDomain`. -/
  preserves_framing : EqOn (S.f ∘ retract) S.f framingDomain

/-- Construct a `FramedCutRetractionData` from a framed surface and transverse
regular height cut (Paper F l.692–713). -/
theorem exists_framedCutRetractionData (S : SurfaceData X) {hole : Set X}
    (hS : IsFramedSurface S hole) (height : X → ℝ)
    (hh : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ height)
    (hreg : IsRegularValue (𝓡 4) 𝓘(ℝ, ℝ) height 0)
    (ht : ∀ x ∈ S.carrier, height x = 0 →
      Surjective ((mfderiv (𝓡 4) 𝓘(ℝ, E2) S.f x).prod
        (mfderiv (𝓡 4) 𝓘(ℝ, ℝ) height x))) :
    Nonempty (FramedCutRetractionData S height) := by
  obtain ⟨ρ, hρ, hfix, V, hV, hKV, hV0, W, hW, hSW, hWV, hWf⟩ :=
    exists_framedCutRetraction S hS height hh hreg ht
  exact ⟨⟨ρ, hρ, hfix, V, hV, hKV, hV0, W, hW, hSW, hWV, hWf⟩⟩

namespace FramedCutRetractionData

variable {S : SurfaceData X} {height : X → ℝ}
  (R : FramedCutRetractionData S height)

/-- The retraction is idempotent on its open cut domain `R.cutDomain`. -/
theorem idempotent_on_cutDomain {x : X} (hx : x ∈ R.cutDomain) :
    R.retract (R.retract x) = R.retract x :=
  R.fixes_cut (R.retract x) (R.retract_to_cut x hx)

/-- Applying `R.retract` twice on `R.framingDomain` still preserves `S.f`. -/
theorem preserves_framing_iterated {x : X} (hx : x ∈ R.framingDomain) :
    S.f (R.retract (R.retract x)) = S.f x := by
  rw [R.idempotent_on_cutDomain (R.framing_subset_cut hx)]
  exact R.preserves_framing hx

/-- Every point of `R.framingDomain` maps to a zero-level point with the exact
same normal value `S.f`. -/
theorem framingDomain_spec {x : X} (hx : x ∈ R.framingDomain) :
    height (R.retract x) = 0 ∧ S.f (R.retract x) = S.f x :=
  ⟨R.retract_to_cut x (R.framing_subset_cut hx), R.preserves_framing hx⟩

end FramedCutRetractionData

/-- Packaged ambient bicollar of a compact regular cut `{height = 0}` with a
uniform positive width and exact framing pullback on an open neighbourhood of
the cut sheet (Paper F l.692–713). -/
structure FramedCutCollarData (S : SurfaceData X) (height : X → ℝ)
    [ChartedSpace (Fin 3 → ℝ) {x : X // height x = 0}] where
  /-- Ambient open neighbourhood of the regular cut. -/
  domain : TopologicalSpace.Opens X
  /-- Inclusion of `{height = 0}` into `domain`. -/
  cut_subset : height ⁻¹' {0} ⊆ domain
  /-- Partial diffeomorphism from `domain` to `{height = 0} × ℝ`. -/
  diffeo : PartialDiffeomorph (𝓡 4) (𝓘(ℝ, Fin 3 → ℝ).prod 𝓘(ℝ, ℝ))
    domain ({x : X // height x = 0} × ℝ) ∞
  /-- Every point of the cut lies in `diffeo.source`. -/
  cut_mem_source : ∀ x : {x : X // height x = 0},
    (⟨x, cut_subset x.property⟩ : domain) ∈ diffeo.source
  /-- The inverse sends `(x, 0)` back to `x`. -/
  symm_zero : ∀ x : {x : X // height x = 0}, (diffeo.symm (x, 0) : X) = x.val
  /-- Uniform positive collar half-width. -/
  width : ℝ
  /-- Positivity of `width`. -/
  width_pos : 0 < width
  /-- The full strip `univ × [-width, width]` lies in `diffeo.target`. -/
  strip_subset : univ ×ˢ closedBall (0 : ℝ) width ⊆ diffeo.target
  /-- The inverse reads exact ambient height as its second coordinate. -/
  height_symm : ∀ p ∈ diffeo.target, height (diffeo.symm p : X) = p.2
  /-- Open neighbourhood inside `diffeo.source` covering the cut sheet. -/
  framingNbhd : Set domain
  /-- Openness of `framingNbhd`. -/
  isOpen_framingNbhd : IsOpen framingNbhd
  /-- Every cut-sheet point lies in `framingNbhd`. -/
  sheet_mem_framingNbhd : ∀ y : domain, (y : X) ∈ S.carrier →
    height y = 0 → y ∈ framingNbhd
  /-- `framingNbhd` is contained in `diffeo.source`. -/
  framingNbhd_subset : framingNbhd ⊆ diffeo.source
  /-- On `framingNbhd`, `S.f` is pulled back from the base of the collar. -/
  preserves_framing : EqOn (fun y : domain => S.f (diffeo y).1)
    (fun y : domain => S.f y) framingNbhd

/-- Construct a `FramedCutCollarData` using TauCeti's regular-level charted
space on `{x : X // height x = 0}` (Paper F l.692–713). -/
theorem exists_framedCutCollarData (S : SurfaceData X) {hole : Set X}
    (hS : IsFramedSurface S hole) (height : X → ℝ)
    (hh : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ height)
    (hreg : IsRegularValue (𝓡 4) 𝓘(ℝ, ℝ) height 0)
    (hcut : (height ⁻¹' {0}).Nonempty)
    (ht : ∀ x ∈ S.carrier, height x = 0 →
      Surjective ((mfderiv (𝓡 4) 𝓘(ℝ, E2) S.f x).prod
        (mfderiv (𝓡 4) 𝓘(ℝ, ℝ) height x))) :
    letI := regularLevelChartedSpace (fun x _ => (hh x).of_le (by simp)) hreg
      (show Module.finrank ℝ E4 - Module.finrank ℝ ℝ = 3 by simp)
    Nonempty (FramedCutCollarData S height) := by
  let := regularLevelChartedSpace (fun x _ => (hh x).of_le (by simp)) hreg
    (show Module.finrank ℝ E4 - Module.finrank ℝ ℝ = 3 by simp)
  obtain ⟨U, hU, Φ, hs, h0, ⟨ε, hε, hstrip⟩, hhΦ, W, hW, hSW, hWs, hWf⟩ :=
    exists_framedCutCollar S hS height hh hreg hcut ht
  exact ⟨⟨U, hU, Φ, hs, h0, ε, hε, hstrip, hhΦ, W, hW, hSW, hWs, hWf⟩⟩

namespace FramedCutCollarData

variable {S : SurfaceData X} {height : X → ℝ}
  [ChartedSpace (Fin 3 → ℝ) {x : X // height x = 0}]
  (C : FramedCutCollarData S height)

/-- On `C.diffeo.source`, the second coordinate of `C.diffeo y` equals the
actual ambient height `height y` (Paper F l.692–713). -/
theorem coord_snd_eq_height {y : C.domain} (hy : y ∈ C.diffeo.source) :
    (C.diffeo y).2 = height y :=
  (C.height_symm (C.diffeo y) (C.diffeo.map_source hy)).symm.trans
    (congrArg (fun z : C.domain => height z) (C.diffeo.left_inv hy))

/-- On the cut `{height = 0}`, `C.diffeo` sends `⟨b, _⟩` to `(b, 0)`. -/
theorem map_zero_level (b : {x : X // height x = 0}) :
    C.diffeo ⟨b, C.cut_subset b.property⟩ = (b, 0) := by
  have ht : (b, (0 : ℝ)) ∈ C.diffeo.target :=
    C.strip_subset ⟨mem_univ _, mem_closedBall_self C.width_pos.le⟩
  have hsub : C.diffeo.symm (b, 0) = ⟨b, C.cut_subset b.property⟩ :=
    Subtype.ext (C.symm_zero b)
  simpa only [PartialDiffeomorph.coe_toPartialEquiv_symm, hsub] using
    C.diffeo.right_inv ht

/-- Every pair `(b, t)` with `|t| ≤ C.width` lies in `C.diffeo.target` and
maps under `C.diffeo.symm` to an ambient point of exact height `t`. -/
theorem strip_point_spec (b : {x : X // height x = 0}) {t : ℝ}
    (ht : |t| ≤ C.width) :
    (b, t) ∈ C.diffeo.target ∧ height (C.diffeo.symm (b, t) : X) = t := by
  have hmem : (b, t) ∈ C.diffeo.target :=
    C.strip_subset ⟨mem_univ _, mem_closedBall_zero_iff.mpr ht⟩
  exact ⟨hmem, C.height_symm (b, t) hmem⟩

/-- Lift the inverse bicollar `C.diffeo.symm` along `Subtype.val : C.domain → X`
into an ambient `PartialDiffeomorph` from `{height = 0} × ℝ` into `X`, ready
for `exists_ambient_collarTransition` (Paper F l.596–601, 692–713). -/
def toAmbientChart [Nonempty {x : X // height x = 0}] :
    PartialDiffeomorph (𝓘(ℝ, Fin 3 → ℝ).prod 𝓘(ℝ, ℝ)) (𝓡 4)
      ({x : X // height x = 0} × ℝ) X ∞ := by
  classical
  let B := {x : X // height x = 0}
  let b₀ : B := Classical.arbitrary B
  let tgt : Set X := Subtype.val '' C.diffeo.source
  have htgt : IsOpen tgt :=
    C.domain.isOpen.isOpenMap_subtypeVal _ C.diffeo.open_source
  let toF : B × ℝ → X := fun p => (C.diffeo.symm p : X)
  let invF : X → B × ℝ := fun x =>
    if hx : x ∈ C.domain then C.diffeo ⟨x, hx⟩ else (b₀, 0)
  have hms : MapsTo toF C.diffeo.target tgt := fun p hp =>
    ⟨C.diffeo.symm p, C.diffeo.map_target hp, rfl⟩
  have hmt : MapsTo invF tgt C.diffeo.target := by
    rintro _ ⟨y, hy, rfl⟩
    simp only [invF, y.property, ↓reduceDIte]
    exact C.diffeo.map_source hy
  have hli : LeftInvOn invF toF C.diffeo.target := fun p hp => by
    simp only [invF, toF, (C.diffeo.symm p).property, ↓reduceDIte, Subtype.coe_eta]
    exact C.diffeo.right_inv hp
  have hri : RightInvOn invF toF tgt := by
    rintro _ ⟨y, hy, rfl⟩
    simp only [invF, toF, y.property, ↓reduceDIte]
    exact congrArg Subtype.val (C.diffeo.left_inv hy)
  have hsmTo : ContMDiffOn (𝓘(ℝ, Fin 3 → ℝ).prod 𝓘(ℝ, ℝ)) (𝓡 4) ∞ toF
      C.diffeo.target :=
    contMDiff_subtypeVal.comp_contMDiffOn C.diffeo.symm.contMDiffOn
  have hsmInv : ContMDiffOn (𝓡 4) (𝓘(ℝ, Fin 3 → ℝ).prod 𝓘(ℝ, ℝ)) ∞ invF tgt := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := hx
    have hEq : invF ∘ (Subtype.val : C.domain → X) = C.diffeo := by
      funext z
      simp only [Function.comp_apply, invF, z.property, ↓reduceDIte]
    have hAt : ContMDiffAt (𝓡 4) (𝓘(ℝ, Fin 3 → ℝ).prod 𝓘(ℝ, ℝ)) ∞
        (invF ∘ (Subtype.val : C.domain → X)) y := by
      rw [hEq]
      exact C.diffeo.contMDiffOn.contMDiffAt (C.diffeo.open_source.mem_nhds hy)
    exact (contMDiffAt_subtype_iff.mp hAt).contMDiffWithinAt
  exact
    { toPartialEquiv := ⟨toF, invF, C.diffeo.target, tgt, hms, hmt, hli, hri⟩
      open_source := C.diffeo.open_target
      open_target := htgt
      contMDiffOn_toFun := hsmTo
      contMDiffOn_invFun := hsmInv }

/-- The ambient chart `C.toAmbientChart` includes the entire zero section in
its source. -/
theorem toAmbientChart_zero_mem_source [Nonempty {x : X // height x = 0}]
    (b : {x : X // height x = 0}) :
    (b, (0 : ℝ)) ∈ C.toAmbientChart.source :=
  C.strip_subset ⟨mem_univ _, mem_closedBall_self C.width_pos.le⟩

/-- On the zero section, `C.toAmbientChart (b, 0) = b`. -/
theorem toAmbientChart_apply_zero [Nonempty {x : X // height x = 0}]
    (b : {x : X // height x = 0}) :
    C.toAmbientChart (b, 0) = (b : X) :=
  C.symm_zero b

/-- Everywhere on `C.toAmbientChart.source`, `C.toAmbientChart` preserves exact
height. -/
theorem toAmbientChart_height [Nonempty {x : X // height x = 0}]
    {p : {x : X // height x = 0} × ℝ} (hp : p ∈ C.toAmbientChart.source) :
    height (C.toAmbientChart p) = p.2 :=
  C.height_symm p hp

/-- Cross-leaf bridge (`FramedCutCollar` → `HeightProductGerm`): every
cut-sheet point away from `closure hole` carries a full `HasHeightProductGerm`
(Paper F l.692–713). -/
theorem hasHeightProductGerm {hole : Set X} (hS : IsFramedSurface S hole)
    {x : C.domain} (hx : x ∈ C.diffeo.source) (hxW : x ∈ C.framingNbhd)
    (hxS : (x : X) ∈ S.carrier) (hx0 : height x = 0)
    (hxhole : (x : X) ∉ closure hole) :
    HasHeightProductGerm height S.carrier S.f x :=
  hasHeightProductGerm_of_framedCutCollar hS C.diffeo C.symm_zero C.height_symm
    C.isOpen_framingNbhd C.preserves_framing hx hxW hxS hx0 hxhole

/-- Every cut-sheet point away from `closure hole` admits a smooth vertical
curve parametrized by exact height with constant framing and carrier membership
(combining `FramedCutCollar` and `HeightProductGerm`; Paper F l.692–713). -/
theorem exists_vertical_curve {hole : Set X} (hS : IsFramedSurface S hole)
    {x : C.domain} (hxS : (x : X) ∈ S.carrier) (hx0 : height x = 0)
    (hxhole : (x : X) ∉ closure hole) :
    ∃ γ : ℝ → X, γ 0 = x ∧ ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 4) ∞ γ 0 ∧
      ∀ᶠ t in 𝓝 (0 : ℝ), height (γ t) = t ∧ γ t ∈ S.carrier ∧ S.f (γ t) = S.f x := by
  have hxW : x ∈ C.framingNbhd := C.sheet_mem_framingNbhd x hxS hx0
  have hgerm := C.hasHeightProductGerm hS (C.framingNbhd_subset hxW) hxW hxS hx0 hxhole
  simpa only [hx0] using hgerm.exists_vertical_curve hxS

/-- At every cut-sheet point away from `closure hole`, the product differential
`(d(S.f), d(height))` is surjective (combining `FramedCutCollar` and
`HeightProductGerm`; Paper F l.698–700). -/
theorem joint_surjective_at_cut {hole : Set X} (hS : IsFramedSurface S hole)
    (hh : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ height)
    {x : C.domain} (hxS : (x : X) ∈ S.carrier) (hx0 : height x = 0)
    (hxhole : (x : X) ∉ closure hole) :
    Surjective ((mfderiv (𝓡 4) 𝓘(ℝ, E2) S.f x).prod
      (mfderiv (𝓡 4) 𝓘(ℝ, ℝ) height x)) := by
  have hxW : x ∈ C.framingNbhd := C.sheet_mem_framingNbhd x hxS hx0
  exact (C.hasHeightProductGerm hS (C.framingNbhd_subset hxW) hxW hxS hx0
    hxhole).joint_surjective hxS hS hh

end FramedCutCollarData

/-- Packaged smooth local involution reflecting across a regular cut, swapping
the two height half-spaces while preserving both `S.f` and `S.carrier` near the
cut sheet (Paper F l.580, 692–709). -/
structure FramedCutReflectionData (S : SurfaceData X) (hole : Set X)
    (height : X → ℝ) where
  /-- Ambient open neighbourhood of `{height = 0}`. -/
  domain : TopologicalSpace.Opens X
  /-- Inclusion of `{height = 0}` into `domain`. -/
  cut_subset : height ⁻¹' {0} ⊆ domain
  /-- Smooth partial diffeomorphism acting as the cut reflection. -/
  diffeo : PartialDiffeomorph (𝓡 4) (𝓡 4) domain domain ∞
  /-- Every zero-level point lies in `diffeo.source` and is fixed. -/
  fixes_cut : ∀ y : domain, height y = 0 → y ∈ diffeo.source ∧ diffeo y = y
  /-- On `diffeo.source`, `diffeo` is an invariant involution negating `height`. -/
  involution_spec : ∀ y ∈ diffeo.source,
    diffeo y ∈ diffeo.source ∧ diffeo (diffeo y) = y ∧
      height (diffeo y : domain) = -height y
  /-- Open neighbourhood of the cut sheet preserving framing and carrier. -/
  framingNbhd : Set domain
  /-- Openness of `framingNbhd`. -/
  isOpen_framingNbhd : IsOpen framingNbhd
  /-- Cut-sheet points lie in `framingNbhd`. -/
  sheet_mem_framingNbhd : ∀ y : domain, (y : X) ∈ S.carrier →
    height y = 0 → y ∈ framingNbhd
  /-- Inclusion of `framingNbhd` into `diffeo.source`. -/
  framingNbhd_subset : framingNbhd ⊆ diffeo.source
  /-- Exact invariance of `S.f` under reflection on `framingNbhd`. -/
  preserves_framing : EqOn (fun y : domain => S.f (diffeo y : domain))
    (fun y : domain => S.f y) framingNbhd
  /-- Exact invariance of `S.carrier` under reflection off `hole`. -/
  preserves_carrier : ∀ y ∈ framingNbhd, (y : X) ∉ hole →
    ((diffeo y : domain) : X) ∉ hole →
      (((diffeo y : domain) : X) ∈ S.carrier ↔ (y : X) ∈ S.carrier)

/-- Construct a `FramedCutReflectionData` from a framed surface and transverse
regular height cut (Paper F l.580, 692–709). -/
theorem exists_framedCutReflectionData (S : SurfaceData X) {hole : Set X}
    (hS : IsFramedSurface S hole) (height : X → ℝ)
    (hh : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ height)
    (hreg : IsRegularValue (𝓡 4) 𝓘(ℝ, ℝ) height 0)
    (hcut : (height ⁻¹' {0}).Nonempty)
    (ht : ∀ x ∈ S.carrier, height x = 0 →
      Surjective ((mfderiv (𝓡 4) 𝓘(ℝ, E2) S.f x).prod
        (mfderiv (𝓡 4) 𝓘(ℝ, ℝ) height x))) :
    Nonempty (FramedCutReflectionData S hole height) := by
  obtain ⟨U, hU, R, hfix, hinv, W, hW, hSW, hWs, hWf, hWc⟩ :=
    exists_framedCutReflection S hS height hh hreg hcut ht
  exact ⟨⟨U, hU, R, hfix, hinv, W, hW, hSW, hWs, hWf, hWc⟩⟩

namespace FramedCutReflectionData

variable {S : SurfaceData X} {hole : Set X} {height : X → ℝ}
  (R : FramedCutReflectionData S hole height)

/-- Reflection swaps the positive and negative height half-spaces on
`R.diffeo.source`. -/
theorem swaps_pos_neg {y : R.domain} (hy : y ∈ R.diffeo.source) :
    (0 < height y ↔ height (R.diffeo y : R.domain) < 0) ∧
    (height y < 0 ↔ 0 < height (R.diffeo y : R.domain)) := by
  have hneg := (R.involution_spec y hy).2.2
  rw [hneg]
  exact ⟨by constructor <;> intro h <;> linarith,
    by constructor <;> intro h <;> linarith⟩

/-- A point `y ∈ R.diffeo.source` is fixed by the reflection if and only if
it lies on the cut `{height = 0}`. -/
theorem fixed_iff_height_zero {y : R.domain} (hy : y ∈ R.diffeo.source) :
    R.diffeo y = y ↔ height y = 0 := by
  constructor
  · intro hfix
    have hneg := (R.involution_spec y hy).2.2
    rw [hfix] at hneg
    linarith
  · intro h0
    exact (R.fixes_cut y h0).2

end FramedCutReflectionData

end FramedCutCollarAPI

section CornerCollarAlgebraAndAPI

/-- Projecting onto the empty collection of faces is the identity. -/
theorem cornerFaceProjection_empty {k : ℕ} (z : Fin k → ℝ) :
    cornerFaceProjection (∅ : Finset (Fin k)) z = z := by
  funext i
  simp [cornerFaceProjection]

/-- Projecting onto all `k` faces sends every normal vector to `0`. -/
theorem cornerFaceProjection_univ {k : ℕ} (z : Fin k → ℝ) :
    cornerFaceProjection (Finset.univ : Finset (Fin k)) z = 0 := by
  funext i
  simp [cornerFaceProjection]

/-- Every face projection is idempotent. -/
theorem cornerFaceProjection_idempotent {k : ℕ} (s : Finset (Fin k))
    (z : Fin k → ℝ) :
    cornerFaceProjection s (cornerFaceProjection s z) =
      cornerFaceProjection s z := by
  rw [cornerFaceProjection_comp, Finset.union_self]

/-- Face projections onto any two subcollections of faces commute
(Paper F l.711–713). -/
theorem cornerFaceProjection_comm {k : ℕ} (s t : Finset (Fin k))
    (z : Fin k → ℝ) :
    cornerFaceProjection s (cornerFaceProjection t z) =
      cornerFaceProjection t (cornerFaceProjection s z) := by
  rw [cornerFaceProjection_comp, cornerFaceProjection_comp, Finset.union_comm]

/-- A vector `z` is fixed by `cornerFaceProjection s` iff all its coordinates
in `s` vanish. -/
theorem cornerFaceProjection_eq_self_iff {k : ℕ} (s : Finset (Fin k))
    (z : Fin k → ℝ) :
    cornerFaceProjection s z = z ↔ ∀ i ∈ s, z i = 0 := by
  constructor
  · intro h i hi
    have hi' := congrFun h i
    simpa only [cornerFaceProjection, hi, ↓reduceIte] using hi'.symm
  · intro hz
    funext i
    by_cases hi : i ∈ s
    · simp only [cornerFaceProjection, hi, ↓reduceIte, hz i hi]
    · simp only [cornerFaceProjection, hi, ↓reduceIte]

/-- `cornerFaceProjection s` is norm-nonincreasing (`‖P_s z‖ ≤ ‖z‖`). -/
theorem cornerFaceProjection_norm_le {k : ℕ} (s : Finset (Fin k))
    (z : Fin k → ℝ) :
    ‖cornerFaceProjection s z‖ ≤ ‖z‖ := by
  have hz : z ∈ closedBall (0 : Fin k → ℝ) ‖z‖ :=
    mem_closedBall_zero_iff.mpr le_rfl
  exact mem_closedBall_zero_iff.mp
    (cornerFaceProjection_mapsTo s (norm_nonneg z) hz)

/-- `cornerFaceProjection s` is additive. -/
theorem cornerFaceProjection_add {k : ℕ} (s : Finset (Fin k))
    (z w : Fin k → ℝ) :
    cornerFaceProjection s (z + w) =
      cornerFaceProjection s z + cornerFaceProjection s w := by
  funext i
  by_cases hi : i ∈ s <;> simp [cornerFaceProjection, hi]

/-- `cornerFaceProjection s` is `ℝ`-homogeneous. -/
theorem cornerFaceProjection_smul {k : ℕ} (s : Finset (Fin k))
    (c : ℝ) (z : Fin k → ℝ) :
    cornerFaceProjection s (c • z) = c • cornerFaceProjection s z := by
  funext i
  by_cases hi : i ∈ s <;> simp [cornerFaceProjection, hi]

/-- The linear map underlying `cornerFaceProjection s`. -/
def cornerFaceProjectionLinearMap {k : ℕ} (s : Finset (Fin k)) :
    (Fin k → ℝ) →ₗ[ℝ] (Fin k → ℝ) where
  toFun := cornerFaceProjection s
  map_add' := cornerFaceProjection_add s
  map_smul' := cornerFaceProjection_smul s

/-- `cornerFaceProjection s` as a continuous linear operator on `Fin k → ℝ`
with operator norm at most `1` (Paper F l.711–713). -/
def cornerFaceProjectionCLM {k : ℕ} (s : Finset (Fin k)) :
    (Fin k → ℝ) →L[ℝ] (Fin k → ℝ) :=
  (cornerFaceProjectionLinearMap s).mkContinuous 1 fun z => by
    simpa only [cornerFaceProjectionLinearMap, LinearMap.coe_mk, AddHom.coe_mk,
      one_mul] using cornerFaceProjection_norm_le s z

/-- Evaluation of `cornerFaceProjectionCLM s` agrees pointwise with
`cornerFaceProjection s`. -/
@[simp] theorem cornerFaceProjectionCLM_apply {k : ℕ} (s : Finset (Fin k))
    (z : Fin k → ℝ) :
    cornerFaceProjectionCLM s z = cornerFaceProjection s z := rfl

/-- Composition of `cornerFaceProjectionCLM` corresponds to finset union of
constrained faces. -/
theorem cornerFaceProjectionCLM_comp {k : ℕ} (s t : Finset (Fin k)) :
    (cornerFaceProjectionCLM s).comp (cornerFaceProjectionCLM t) =
      cornerFaceProjectionCLM (s ∪ t) := by
  ext z i
  exact congrFun (cornerFaceProjection_comp s t z) i

/-- Every `cornerFaceProjectionCLM s` is an idempotent continuous linear
projection. -/
theorem cornerFaceProjectionCLM_isIdempotent {k : ℕ} (s : Finset (Fin k)) :
    (cornerFaceProjectionCLM s).comp (cornerFaceProjectionCLM s) =
      cornerFaceProjectionCLM s := by
  rw [cornerFaceProjectionCLM_comp, Finset.union_self]

/-- Every `cornerFaceProjectionCLM s` is a contraction (`‖P_s‖ ≤ 1`). -/
theorem cornerFaceProjectionCLM_opNorm_le_one {k : ℕ} (s : Finset (Fin k)) :
    ‖cornerFaceProjectionCLM s‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- Every `cornerFaceProjection s` is `C^∞` smooth on `Fin k → ℝ`. -/
theorem cornerFaceProjection_contDiff {k : ℕ} (s : Finset (Fin k)) :
    ContDiff ℝ ∞ (cornerFaceProjection s) :=
  (cornerFaceProjectionCLM s).contDiff

variable {X : ClosedSmooth4}

/-- Packaged simultaneous ambient retraction onto the common level
`normal ⁻¹' {0}` of `k` cut coordinates preserving `S.f` near the cut sheet
(Paper F l.709–713). -/
structure FramedCornerRetractionData {k : ℕ} (S : SurfaceData X)
    (normal : X → Fin k → ℝ) where
  /-- Smooth ambient retraction onto `{normal = 0}`. -/
  retract : X → X
  /-- Smoothness of `retract`. -/
  smooth : ContMDiff (𝓡 4) (𝓡 4) ∞ retract
  /-- Fixes `{normal = 0}` pointwise. -/
  fixes_corner : ∀ x : X, normal x = 0 → retract x = x
  /-- Open neighbourhood mapped into `{normal = 0}`. -/
  cornerDomain : Set X
  /-- Openness of `cornerDomain`. -/
  isOpen_cornerDomain : IsOpen cornerDomain
  /-- Inclusion of `{normal = 0}` into `cornerDomain`. -/
  corner_subset : normal ⁻¹' {0} ⊆ cornerDomain
  /-- Retraction lands on `{normal = 0}` on `cornerDomain`. -/
  retract_to_corner : ∀ x ∈ cornerDomain, normal (retract x) = 0
  /-- Open neighbourhood of `S.carrier ∩ {normal = 0}` preserving `S.f`. -/
  framingDomain : Set X
  /-- Openness of `framingDomain`. -/
  isOpen_framingDomain : IsOpen framingDomain
  /-- Inclusion of cut sheet into `framingDomain`. -/
  sheet_subset : S.carrier ∩ normal ⁻¹' {0} ⊆ framingDomain
  /-- `framingDomain ⊆ cornerDomain`. -/
  framing_subset_corner : framingDomain ⊆ cornerDomain
  /-- Exact preservation of `S.f` on `framingDomain`. -/
  preserves_framing : EqOn (S.f ∘ retract) S.f framingDomain

/-- Construct a `FramedCornerRetractionData` from `exists_framedCornerRetraction`
(Paper F l.709–713). -/
theorem exists_framedCornerRetractionData {k : ℕ} (S : SurfaceData X)
    {hole : Set X} (hS : IsFramedSurface S hole) (normal : X → Fin k → ℝ)
    (hn : ContMDiff (𝓡 4) 𝓘(ℝ, Fin k → ℝ) ∞ normal)
    (hreg : IsRegularValue (𝓡 4) 𝓘(ℝ, Fin k → ℝ) normal 0)
    (ht : ∀ x ∈ S.carrier, normal x = 0 →
      IsRegularPoint (𝓡 4) 𝓘(ℝ, E2 × (Fin k → ℝ))
        (fun y => (S.f y, normal y)) x) :
    Nonempty (FramedCornerRetractionData S normal) := by
  obtain ⟨ρ, hρ, hfix, V, hV, hKV, hV0, W, hW, hSW, hWV, hWf⟩ :=
    exists_framedCornerRetraction S hS normal hn hreg ht
  exact ⟨⟨ρ, hρ, hfix, V, hV, hKV, hV0, W, hW, hSW, hWV, hWf⟩⟩

/-- A corner retraction is idempotent on `R.cornerDomain`. -/
theorem FramedCornerRetractionData.idempotent_on_cornerDomain {k : ℕ}
    {S : SurfaceData X} {normal : X → Fin k → ℝ}
    (R : FramedCornerRetractionData S normal) {x : X} (hx : x ∈ R.cornerDomain) :
    R.retract (R.retract x) = R.retract x :=
  R.fixes_corner (R.retract x) (R.retract_to_corner x hx)

/-- Packaged simultaneous product corner collar of a transverse common level
`normal ⁻¹' {0}` inside a prescribed open set `A` with uniform positive width
in all `k` normal directions (Paper F l.709–713). -/
structure FramedCornerCollarData {k : ℕ} (S : SurfaceData X)
    (normal : X → Fin k → ℝ) (A : Set X)
    [ChartedSpace (Fin (4 - k) → ℝ) {x : X // normal x = 0}] where
  /-- Ambient open corner collar domain contained in `A`. -/
  domain : TopologicalSpace.Opens X
  /-- Inclusion of `{normal = 0}` into `domain`. -/
  corner_subset : normal ⁻¹' {0} ⊆ domain
  /-- Partial diffeomorphism into `{normal = 0} × (Fin k → ℝ)`. -/
  diffeo : PartialDiffeomorph (𝓡 4)
    (𝓘(ℝ, Fin (4 - k) → ℝ).prod 𝓘(ℝ, Fin k → ℝ))
    domain ({x : X // normal x = 0} × (Fin k → ℝ)) ∞
  /-- The collar stays inside the prescribed open set `A`. -/
  domain_subset_open : (domain : Set X) ⊆ A
  /-- Every corner point lies in `diffeo.source`. -/
  corner_mem_source : ∀ x : {x : X // normal x = 0},
    (⟨x, corner_subset x.property⟩ : domain) ∈ diffeo.source
  /-- The inverse sends `(x, 0)` back to `x`. -/
  symm_zero : ∀ x : {x : X // normal x = 0}, (diffeo.symm (x, 0) : X) = x.val
  /-- Uniform positive cube radius in all `k` normal directions. -/
  width : ℝ
  /-- Positivity of `width`. -/
  width_pos : 0 < width
  /-- The full closed cube `univ × closedBall 0 width` lies in `diffeo.target`. -/
  cube_subset : univ ×ˢ closedBall (0 : Fin k → ℝ) width ⊆ diffeo.target
  /-- The inverse reads exact ambient `normal` as its second coordinate. -/
  normal_symm : ∀ p ∈ diffeo.target, normal (diffeo.symm p : X) = p.2
  /-- Open neighbourhood of the cut sheet preserving `S.f`. -/
  framingNbhd : Set domain
  /-- Openness of `framingNbhd`. -/
  isOpen_framingNbhd : IsOpen framingNbhd
  /-- Every corner-sheet point lies in `framingNbhd`. -/
  sheet_mem_framingNbhd : ∀ y : domain, (y : X) ∈ S.carrier →
    normal y = 0 → y ∈ framingNbhd
  /-- `framingNbhd ⊆ diffeo.source`. -/
  framingNbhd_subset : framingNbhd ⊆ diffeo.source
  /-- On `framingNbhd`, `S.f` is pulled back from the base of the corner collar. -/
  preserves_framing : EqOn (fun y : domain => S.f (diffeo y).1)
    (fun y : domain => S.f y) framingNbhd

/-- Construct a `FramedCornerCollarData` from `exists_framedCornerCollar`
(Paper F l.709–713). -/
theorem exists_framedCornerCollarData {k : ℕ} (S : SurfaceData X)
    {hole A : Set X} (hS : IsFramedSurface S hole) (normal : X → Fin k → ℝ)
    (hn : ContMDiff (𝓡 4) 𝓘(ℝ, Fin k → ℝ) ∞ normal)
    (hreg : IsRegularValue (𝓡 4) 𝓘(ℝ, Fin k → ℝ) normal 0)
    (hcut : (normal ⁻¹' {0}).Nonempty) (hk : k ≤ 4)
    (ht : ∀ x ∈ S.carrier, normal x = 0 →
      IsRegularPoint (𝓡 4) 𝓘(ℝ, E2 × (Fin k → ℝ))
        (fun y => (S.f y, normal y)) x)
    (hA : IsOpen A) (hKA : normal ⁻¹' {0} ⊆ A) :
    letI := regularLevelChartedSpace (fun x _ => (hn x).of_le (by simp)) hreg
      (show Module.finrank ℝ E4 - Module.finrank ℝ (Fin k → ℝ) = 4 - k by simp)
    Nonempty (FramedCornerCollarData S normal A) := by
  let := regularLevelChartedSpace (fun x _ => (hn x).of_le (by simp)) hreg
    (show Module.finrank ℝ E4 - Module.finrank ℝ (Fin k → ℝ) = 4 - k by simp)
  obtain ⟨U, hU, Φ, hUA, hs, h0, ⟨ε, hε, hcube⟩, hnΦ, W, hW, hSW, hWs, hWf⟩ :=
    exists_framedCornerCollar S hS normal hn hreg hcut hk ht hA hKA
  exact ⟨⟨U, hU, Φ, hUA, hs, h0, ε, hε, hcube, hnΦ, W, hW, hSW, hWs, hWf⟩⟩

namespace FramedCornerCollarData

variable {k : ℕ} {S : SurfaceData X} {normal : X → Fin k → ℝ} {A : Set X}
  [ChartedSpace (Fin (4 - k) → ℝ) {x : X // normal x = 0}]
  (C : FramedCornerCollarData S normal A)

/-- On `C.diffeo.source`, the second coordinate of `C.diffeo y` equals `normal y`. -/
theorem coord_snd_eq_normal {y : C.domain} (hy : y ∈ C.diffeo.source) :
    (C.diffeo y).2 = normal y :=
  (C.normal_symm (C.diffeo y) (C.diffeo.map_source hy)).symm.trans
    (congrArg (fun z : C.domain => normal z) (C.diffeo.left_inv hy))

/-- Geometric projection in the corner collar onto the subface specified by
`s : Finset (Fin k)`, preserving the base coordinate and setting the normal
coordinates in `s` to zero (Paper F l.711–713). -/
def projectFace (s : Finset (Fin k))
    (p : {x : X // normal x = 0} × (Fin k → ℝ)) : C.domain :=
  C.diffeo.symm (p.1, cornerFaceProjection s p.2)

/-- For any point in the uniform cube `univ × closedBall 0 C.width`, projecting
onto any face collection `s` stays in `C.diffeo.target` and lands in the open
set `A` (Paper F l.711–713). -/
theorem projectFace_mem_target (s : Finset (Fin k))
    {p : {x : X // normal x = 0} × (Fin k → ℝ)}
    (hp : p.2 ∈ closedBall (0 : Fin k → ℝ) C.width) :
    (p.1, cornerFaceProjection s p.2) ∈ C.diffeo.target ∧
      (C.projectFace s p : X) ∈ A :=
  ⟨C.cube_subset ⟨mem_univ _, cornerFaceProjection_mapsTo s C.width_pos.le hp⟩,
    C.domain_subset_open (C.projectFace s p).property⟩

/-- Applying `C.projectFace s` inside the uniform cube annihilates all normal
coordinates `i ∈ s` and leaves all complementary coordinates `i ∉ s`
unchanged (Paper F l.711–713). -/
theorem projectFace_normal (s : Finset (Fin k))
    {p : {x : X // normal x = 0} × (Fin k → ℝ)}
    (hp : p.2 ∈ closedBall (0 : Fin k → ℝ) C.width) (i : Fin k) :
    normal (C.projectFace s p : X) i = if i ∈ s then 0 else p.2 i := by
  have ht := (C.projectFace_mem_target s hp).1
  exact congrFun (C.normal_symm _ ht) i

/-- Reading the coordinates back after `C.projectFace t` and projecting again
onto `s` equals a single projection onto `s ∪ t` (Paper F l.711–713). -/
theorem projectFace_comp_eq_union (s t : Finset (Fin k))
    {p : {x : X // normal x = 0} × (Fin k → ℝ)}
    (hp : p.2 ∈ closedBall (0 : Fin k → ℝ) C.width) :
    C.projectFace s (C.diffeo (C.projectFace t p)) =
      C.projectFace (s ∪ t) p := by
  have ht := (C.projectFace_mem_target t hp).1
  have hr : C.diffeo (C.projectFace t p) = (p.1, cornerFaceProjection t p.2) :=
    C.diffeo.right_inv ht
  rw [hr]
  simp only [projectFace, cornerFaceProjection_comp]

/-- Geometric face projection in the uniform cube commutes across arbitrary
face collections `s` and `t`. -/
theorem projectFace_comm (s t : Finset (Fin k))
    {p : {x : X // normal x = 0} × (Fin k → ℝ)}
    (hp : p.2 ∈ closedBall (0 : Fin k → ℝ) C.width) :
    C.projectFace s (C.diffeo (C.projectFace t p)) =
      C.projectFace t (C.diffeo (C.projectFace s p)) := by
  rw [C.projectFace_comp_eq_union s t hp, C.projectFace_comp_eq_union t s hp,
    Finset.union_comm]

/-- Projecting onto all `k` faces lands back on the base point `p.1 : X`. -/
theorem projectFace_univ (p : {x : X // normal x = 0} × (Fin k → ℝ)) :
    (C.projectFace Finset.univ p : X) = (p.1 : X) := by
  simp only [projectFace, cornerFaceProjection_univ, C.symm_zero]

end FramedCornerCollarData

end CornerCollarAlgebraAndAPI

section CollarTransitionAndHeightProductGerm

section SupportedTransition

variable {E B M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace B] {I : ModelWithCorners ℝ E B}
  [TopologicalSpace M] [ChartedSpace B M]

/-- Packaged height-preserving diffeotopy supported inside `ball 0 r` that
realizes a collar transition `T` on an open germ of the zero section
(Paper F l.692–713). -/
structure SupportedCollarTransitionData
    (T : PartialDiffeomorph (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ))
      (M × ℝ) (M × ℝ) ∞) (r : ℝ) where
  /-- The global smooth diffeotopy of `M × ℝ`. -/
  motion : Diffeotopy (I.prod 𝓘(ℝ, ℝ)) ∞ (M × ℝ)
  /-- The terminal diffeomorphism preserves height everywhere. -/
  final_height : ∀ p : M × ℝ, (motion.final p).2 = p.2
  /-- The diffeotopy is stationary outside `ball 0 r` in height. -/
  fixed_outside : ∀ (t : unitInterval) (p : M × ℝ),
    p.2 ∉ ball (0 : ℝ) r → motion (t, p) = p
  /-- On a neighbourhood of `0` in each fibre, `motion.final` equals `T`. -/
  final_germ : ∀ b : M, ∀ᶠ s in 𝓝 (0 : ℝ), motion.final (b, s) = T (b, s)

/-- Construct a `SupportedCollarTransitionData` from
`exists_supported_collarTransition` (Paper F l.692–713). -/
theorem exists_supportedCollarTransitionData
    (T : PartialDiffeomorph (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ))
      (M × ℝ) (M × ℝ) ∞)
    {r : ℝ} (hr : 0 < r) (hsource : univ ×ˢ closedBall (0 : ℝ) r ⊆ T.source)
    (htarget : univ ×ˢ closedBall (0 : ℝ) r ⊆ T.target)
    (hheight : ∀ p ∈ T.source, (T p).2 = p.2)
    (hbase : ∀ b, T (b, 0) = (b, 0)) :
    Nonempty (SupportedCollarTransitionData (I := I) T r) := by
  obtain ⟨Ψ, hh, hfix, hgerm⟩ :=
    exists_supported_collarTransition T hr hsource htarget hheight hbase
  exact ⟨⟨Ψ, hh, hfix, hgerm⟩⟩

/-- When `T` fixes the zero section, the terminal diffeomorphism of a
`SupportedCollarTransitionData` fixes the entire zero section pointwise. -/
theorem SupportedCollarTransitionData.fixes_zero_section
    {T : PartialDiffeomorph (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ))
      (M × ℝ) (M × ℝ) ∞} {r : ℝ}
    (D : SupportedCollarTransitionData (I := I) T r)
    (hbase : ∀ b, T (b, 0) = (b, 0)) (b : M) :
    D.motion.final (b, 0) = (b, 0) :=
  (D.final_germ b).self_of_nhds.trans (hbase b)

end SupportedTransition

section AmbientTransition

variable {E B M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace B] {I : ModelWithCorners ℝ E B}
  [TopologicalSpace M] [ChartedSpace B M]
  {X : ClosedSmooth4}

/-- Packaged ambient diffeotopy matching the collar germs of two bicollar
charts `C₀, C₁` of the same compact cut inside an open region `R`, preserving
`height` everywhere (Paper F l.596–601, 692–713). -/
structure AmbientCollarTransitionData
    (C₀ C₁ : PartialDiffeomorph (I.prod 𝓘(ℝ, ℝ)) (𝓡 4) (M × ℝ) X ∞)
    (height : X → ℝ) (R : Set X) where
  /-- The global ambient diffeotopy on `X`. -/
  motion : Diffeotopy (𝓡 4) ∞ X
  /-- Pointwise fixity outside `R` at all isotopy times. -/
  fixed_outside : ∀ (t : unitInterval) (x : X), x ∉ R → motion (t, x) = x
  /-- Exact preservation of `height` everywhere at the final time. -/
  final_height : ∀ x : X, height (motion.final x) = height x
  /-- Agreement of `motion.final ∘ C₀` with `C₁` on a germ of the cut. -/
  final_germ : ∀ b : M, ∀ᶠ s in 𝓝 (0 : ℝ), motion.final (C₀ (b, s)) = C₁ (b, s)

/-- Construct an `AmbientCollarTransitionData` from
`exists_ambient_collarTransition` (Paper F l.596–601, 692–713). -/
theorem exists_ambientCollarTransitionData [CompactSpace M]
    (C₀ C₁ : PartialDiffeomorph (I.prod 𝓘(ℝ, ℝ)) (𝓡 4) (M × ℝ) X ∞)
    (h₀ : ∀ b, (b, 0) ∈ C₀.source) (h₁ : ∀ b, (b, 0) ∈ C₁.source)
    (hbase : ∀ b, C₀ (b, 0) = C₁ (b, 0))
    (height : X → ℝ) (hh₀ : ∀ p ∈ C₀.source, height (C₀ p) = p.2)
    (hh₁ : ∀ p ∈ C₁.source, height (C₁ p) = p.2)
    {R : Set X} (hR : IsOpen R) (hcut : ∀ b, C₀ (b, 0) ∈ R) :
    Nonempty (AmbientCollarTransitionData (I := I) C₀ C₁ height R) := by
  obtain ⟨Φ, hfix, hh, hgerm⟩ :=
    exists_ambient_collarTransition C₀ C₁ h₀ h₁ hbase height hh₀ hh₁ hR hcut
  exact ⟨⟨Φ, hfix, hh, hgerm⟩⟩

namespace AmbientCollarTransitionData

variable {C₀ C₁ : PartialDiffeomorph (I.prod 𝓘(ℝ, ℝ)) (𝓡 4) (M × ℝ) X ∞}
  {height : X → ℝ} {R : Set X}
  (D : AmbientCollarTransitionData (I := I) C₀ C₁ height R)

/-- The terminal diffeomorphism preserves every level set `{height = c}`. -/
theorem preserves_level (c : ℝ) (x : X) :
    height (D.motion.final x) = c ↔ height x = c := by
  rw [D.final_height x]

/-- The terminal diffeomorphism preserves both strict half-spaces `{height > 0}`
and `{height < 0}`. -/
theorem preserves_halfSpaces (x : X) :
    (0 < height (D.motion.final x) ↔ 0 < height x) ∧
    (height (D.motion.final x) < 0 ↔ height x < 0) := by
  rw [D.final_height x]
  exact ⟨Iff.rfl, Iff.rfl⟩

/-- The inverse of the terminal diffeomorphism also preserves `height`
everywhere on `X`. -/
theorem final_symm_height (x : X) :
    height (D.motion.final.symm x) = height x := by
  have h := D.final_height (D.motion.final.symm x)
  rw [D.motion.final.apply_symm_apply] at h
  exact h.symm

/-- When `C₀` and `C₁` share the cut parametrization, `D.motion.final` fixes
every cut point `C₀ (b, 0)`. -/
theorem fixes_cut_points (hbase : ∀ b, C₀ (b, 0) = C₁ (b, 0)) (b : M) :
    D.motion.final (C₀ (b, 0)) = C₀ (b, 0) :=
  (D.final_germ b).self_of_nhds.trans (hbase b).symm

end AmbientCollarTransitionData

/-- Cross-leaf bridge (`FramedCutCollar` + `CollarTransition`): any two
`FramedCutCollarData` structures for the same compact regular cut admit an
ambient height-preserving diffeotopy supported inside any open neighbourhood `R`
of the cut that carries the collar germ of the first onto the second
(Paper F l.596–601, 692–713). -/
theorem exists_ambient_collarTransition_between_framedCutCollars
    {S₀ S₁ : SurfaceData X} {height : X → ℝ}
    (hh : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ height)
    [ChartedSpace (Fin 3 → ℝ) {x : X // height x = 0}]
    [Nonempty {x : X // height x = 0}]
    (C₀ : FramedCutCollarData S₀ height)
    (C₁ : FramedCutCollarData S₁ height)
    {R : Set X} (hR : IsOpen R) (hcut : height ⁻¹' {0} ⊆ R) :
    Nonempty (AmbientCollarTransitionData (I := 𝓘(ℝ, Fin 3 → ℝ))
      C₀.toAmbientChart C₁.toAmbientChart height R) := by
  have : CompactSpace {x : X // height x = 0} :=
    isCompact_iff_compactSpace.mp
      (isClosed_singleton.preimage hh.continuous).isCompact
  exact exists_ambientCollarTransitionData
    C₀.toAmbientChart C₁.toAmbientChart
    C₀.toAmbientChart_zero_mem_source
    C₁.toAmbientChart_zero_mem_source
    (fun b => (C₀.toAmbientChart_apply_zero b).trans
      (C₁.toAmbientChart_apply_zero b).symm)
    height
    (fun _ hp => C₀.toAmbientChart_height hp)
    (fun _ hp => C₁.toAmbientChart_height hp)
    hR
    (fun b => by rw [C₀.toAmbientChart_apply_zero b]; exact hcut b.property)

end AmbientTransition

section HeightProductGermInvariance

variable {X : ClosedSmooth4}

/-- Local congruence of `HasHeightProductGerm`: replacing `height`, `carrier`,
and `framing` by data that agree on a neighbourhood of `x` preserves
`HasHeightProductGerm` (Paper F l.589–598, 698–700). -/
theorem hasHeightProductGerm_congr
    {height₁ height₂ : X → ℝ} {carrier₁ carrier₂ : Set X}
    {framing₁ framing₂ : X → E2} {x : X}
    (h : HasHeightProductGerm height₁ carrier₁ framing₁ x)
    (hh : height₁ =ᶠ[𝓝 x] height₂)
    (hc : ∀ᶠ y in 𝓝 x, y ∈ carrier₁ ↔ y ∈ carrier₂)
    (hf : framing₁ =ᶠ[𝓝 x] framing₂) :
    HasHeightProductGerm height₂ carrier₂ framing₂ x := by
  rcases h with ⟨B, hTop, hCh, χ, z, hχ, hzx, hprod⟩
  refine ⟨B, hTop, hCh, χ, z, hχ, hzx, ?_⟩
  have hcont : Tendsto χ (𝓝 z) (𝓝 x) := hzx ▸ hχ.contMDiffAt.continuousAt
  have hbaseCont : Tendsto (fun w : B × ℝ => χ (w.1, z.2)) (𝓝 z) (𝓝 x) := by
    have h1 : Tendsto (fun w : B × ℝ => (w.1, z.2)) (𝓝 z) (𝓝 z) := by
      simpa only [Prod.mk.eta] using
        (continuous_fst.prodMk continuous_const).continuousAt.tendsto
    exact hcont.comp h1
  have h1 := hcont.eventually (hh.and (hc.and hf))
  have h2 := hbaseCont.eventually (hc.and hf)
  exact (hprod.and (h1.and h2)).mono fun w ⟨hp, ⟨hwh, hwc, hwf⟩, ⟨hbc, hbf⟩⟩ =>
    ⟨hwh.symm.trans hp.1,
      hwc.symm.trans (hp.2.1.trans hbc),
      hwf.symm.trans (hp.2.2.trans hbf)⟩

/-- Diffeomorphism transport of `HasHeightProductGerm`: pulling back along any
global smooth diffeomorphism `ψ : X ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ X` preserving `height`
preserves `HasHeightProductGerm` (Paper F l.589–598, 698–700). -/
theorem hasHeightProductGerm_comp_diffeomorph
    {height : X → ℝ} {carrier : Set X} {framing : X → E2}
    (ψ : X ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ X) (hψh : ∀ y : X, height (ψ y) = height y)
    {x : X} (h : HasHeightProductGerm height carrier framing (ψ x)) :
    HasHeightProductGerm height (ψ ⁻¹' carrier) (framing ∘ ψ) x := by
  rcases h with ⟨B, hTop, hCh, χ, z, hχ, hzx, hprod⟩
  refine ⟨B, hTop, hCh, ψ.symm ∘ χ, z,
    hχ.comp (hg := ψ.symm.isLocalDiffeomorph (χ z)),
    by simp only [Function.comp_apply, hzx, ψ.symm_apply_apply], ?_⟩
  refine hprod.mono fun w hw => ?_
  have hψsymm (y : X) : height (ψ.symm y) = height y := by
    have := hψh (ψ.symm y)
    rw [ψ.apply_symm_apply] at this
    exact this.symm
  exact ⟨(hψsymm (χ w)).trans hw.1,
    by simp only [Function.comp_apply, mem_preimage, ψ.apply_symm_apply]; exact hw.2.1,
    by simp only [Function.comp_apply, ψ.apply_symm_apply]; exact hw.2.2⟩

/-- Forward diffeomorphism transport of `HasHeightProductGerm` under a
height-preserving diffeomorphism `ψ` (Paper F l.589–598, 698–700). -/
theorem hasHeightProductGerm_map_diffeomorph
    {height : X → ℝ} {carrier : Set X} {framing : X → E2}
    (ψ : X ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ X) (hψh : ∀ y : X, height (ψ y) = height y)
    {x : X} (h : HasHeightProductGerm height carrier framing x) :
    HasHeightProductGerm height (ψ '' carrier) (framing ∘ ψ.symm) (ψ x) := by
  have hψsymm : ∀ y : X, height (ψ.symm y) = height y := fun y => by
    have := hψh (ψ.symm y)
    rw [ψ.apply_symm_apply] at this
    exact this.symm
  have h' : HasHeightProductGerm height (ψ.symm ⁻¹' carrier)
      (framing ∘ ψ.symm) (ψ x) :=
    hasHeightProductGerm_comp_diffeomorph ψ.symm hψsymm
      (by simpa only [ψ.symm_apply_apply] using h)
  have himg : ψ.symm ⁻¹' carrier = ψ '' carrier := by
    ext y
    exact ⟨fun hy => ⟨ψ.symm y, hy, ψ.apply_symm_apply y⟩,
      fun ⟨z, hz, hy⟩ => hy ▸ by
        change ψ.symm (ψ z) ∈ carrier
        rwa [ψ.symm_apply_apply]⟩
  rwa [himg] at h'

/-- Cross-leaf bridge (`CollarTransition` + `HeightProductGerm`): the terminal
diffeomorphism of an `AmbientCollarTransitionData` transports every
`HasHeightProductGerm` forward to the image carrier and pushed-forward framing
(Paper F l.596–601, 692–713). -/
theorem hasHeightProductGerm_transport_by_collarTransition
    {E B M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace B] {I : ModelWithCorners ℝ E B}
    [TopologicalSpace M] [ChartedSpace B M]
    {C₀ C₁ : PartialDiffeomorph (I.prod 𝓘(ℝ, ℝ)) (𝓡 4) (M × ℝ) X ∞}
    {height : X → ℝ} {R : Set X}
    (D : AmbientCollarTransitionData (I := I) C₀ C₁ height R)
    {carrier : Set X} {framing : X → E2} {x : X}
    (h : HasHeightProductGerm height carrier framing x) :
    HasHeightProductGerm height (D.motion.final '' carrier)
      (framing ∘ D.motion.final.symm) (D.motion.final x) :=
  hasHeightProductGerm_map_diffeomorph D.motion.final D.final_height h

end HeightProductGermInvariance

end CollarTransitionAndHeightProductGerm

section PrescribedCutFamiliesAPI

variable {D G P E H M B : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [TopologicalSpace G] {J : ModelWithCorners ℝ D G}
  [TopologicalSpace P] [ChartedSpace G P] [IsManifold J ∞ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [LindelofSpace M]
  [TopologicalSpace B] {X : ClosedSmooth4}

/-- A cutoff-perturbed ambient height function `x ↦ height x + cutoff x * u`
is smooth on `X` and agrees identically with `height` on `{cutoff = 0}`. -/
theorem perturbedHeight_smooth_and_protected
    (height cutoff : X → ℝ) (hh : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ height)
    (hc : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ cutoff) (u : ℝ) :
    ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ (fun x => height x + cutoff x * u) ∧
      EqOn (fun x => height x + cutoff x * u) height {x | cutoff x = 0} :=
  ⟨hh.add (hc.mul contMDiff_const),
    fun x hx => by simp only [show cutoff x = 0 from hx, zero_mul, add_zero]⟩

/-- The zero perturbation parameter `u = 0` belongs to the open set of
prescribed regular parameters whenever `a` is a regular value of `height`. -/
theorem zero_mem_prescribedRegularParameters
    (height cutoff : X → ℝ) (a : ℝ)
    (ha : IsRegularValue (𝓡 4) 𝓘(ℝ, ℝ) height a) :
    (0 : ℝ) ∈ {u : ℝ |
      IsRegularValue (𝓡 4) 𝓘(ℝ, ℝ) (fun x => height x + cutoff x * u) a} := by
  simpa only [mem_ofPred_eq, mul_zero, add_zero] using ha

/-- Pointwise deviation bound for a cutoff-perturbed height function. -/
theorem perturbedHeight_dist_le (height cutoff : X → ℝ) {u r : ℝ}
    (hu : ‖u‖ < r) (x : X) :
    |(height x + cutoff x * u) - height x| ≤ |cutoff x| * r := by
  rw [add_sub_cancel_left, abs_mul]
  exact mul_le_mul_of_nonneg_left (Real.norm_eq_abs u ▸ hu.le) (abs_nonneg _)

/-- Packaged finite prescribed-level cut cover for a compact parameter family
of sheets and input balls (Paper F l.698–701). -/
structure PrescribedCutCoverData (height cutoff : X → ℝ) (a : ℝ)
    (sheet : P × M → X) (balls : P × B → X)
    (K : Set M) (L : Set B) (T : Set P) (r : ℝ) where
  /-- Finite set of small perturbation amplitudes. -/
  params : Finset ℝ
  /-- Each selected perturbation is small, ambiently regular at level `a`, and
  agrees with `height` on `{cutoff = 0}`. -/
  param_spec : ∀ u ∈ params, ‖u‖ < r ∧
    IsRegularValue (𝓡 4) 𝓘(ℝ, ℝ) (fun x => height x + cutoff x * u) a ∧
    EqOn (fun x => height x + cutoff x * u) height {x | cutoff x = 0}
  /-- Every parameter `p ∈ T` has an open neighbourhood served by a single
  `u ∈ params` that is regular on the sheet over `K` and avoids all balls over
  `L`. -/
  local_cover : ∀ p ∈ T, ∃ u ∈ params, ∃ V : Set P, IsOpen V ∧ p ∈ V ∧
    ∀ q ∈ V,
      (∀ x ∈ K, height (sheet (q, x)) + cutoff (sheet (q, x)) * u = a →
        IsRegularPoint I 𝓘(ℝ, ℝ)
          (fun y => height (sheet (q, y)) + cutoff (sheet (q, y)) * u) x) ∧
      ∀ x ∈ L, height (balls (q, x)) + cutoff (balls (q, x)) * u ≠ a

/-- Construct a `PrescribedCutCoverData` from `exists_prescribed_relativeCutCover`
(Paper F l.698–701). -/
theorem exists_prescribedCutCoverData
    (height cutoff : X → ℝ) (hh : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ height)
    (hc : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ cutoff) (hcutoff : ∀ x, 0 ≤ cutoff x)
    (a : ℝ) (ha : IsRegularValue (𝓡 4) 𝓘(ℝ, ℝ) height a)
    (sheet : P × M → X) (hsheet : ContMDiff (J.prod I) (𝓡 4) ∞ sheet)
    (balls : P × B → X) (hballs : Continuous balls)
    {K : Set M} (hK : IsCompact K) {L : Set B} (hL : IsCompact L)
    {T : Set P} (hT : IsCompact T)
    (hprotected : ∀ p ∈ T, ∀ x, cutoff (sheet (p, x)) = 0 →
      height (sheet (p, x)) = a →
      IsRegularPoint I 𝓘(ℝ, ℝ) (fun y => height (sheet (p, y))) x)
    (hclear : ∀ p ∈ T, ∀ x ∈ L, height (balls (p, x)) ≠ a)
    {r : ℝ} (hr : 0 < r) :
    Nonempty (PrescribedCutCoverData (I := I) height cutoff a sheet balls K L T r) := by
  obtain ⟨S, hS, hcov⟩ := exists_prescribed_relativeCutCover height cutoff hh hc
    hcutoff a ha sheet hsheet balls hballs hK hL hT hprotected hclear hr
  exact ⟨⟨S, hS, hcov⟩⟩

/-- Construct a `PrescribedCutCoverData` from height-product germs along the
protected contacts (combining `HeightProductGerm` and `PrescribedCutFamilies`;
Paper F l.698–701). -/
theorem exists_prescribedCutCoverData_of_heightProduct
    (height cutoff : X → ℝ) (hh : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ height)
    (hc : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ cutoff) (hcutoff : ∀ x, 0 ≤ cutoff x)
    (a : ℝ) (ha : IsRegularValue (𝓡 4) 𝓘(ℝ, ℝ) height a)
    (sheet : P × M → X) (hsheet : ContMDiff (J.prod I) (𝓡 4) ∞ sheet)
    (balls : P × B → X) (hballs : Continuous balls)
    {K : Set M} (hK : IsCompact K) {L : Set B} (hL : IsCompact L)
    {T : Set P} (hT : IsCompact T)
    (hι : ∀ p ∈ T, Manifold.IsSmoothEmbedding I (𝓡 4) ∞ (fun x => sheet (p, x)))
    (framing : P → X → E2)
    (hproduct : ∀ p ∈ T, ∀ x, cutoff (sheet (p, x)) = 0 →
      height (sheet (p, x)) = a →
      HasHeightProductGerm height (range fun y => sheet (p, y))
        (framing p) (sheet (p, x)))
    (hclear : ∀ p ∈ T, ∀ x ∈ L, height (balls (p, x)) ≠ a)
    {r : ℝ} (hr : 0 < r) :
    Nonempty (PrescribedCutCoverData (I := I) height cutoff a sheet balls K L T r) := by
  obtain ⟨S, hS, hcov⟩ := exists_prescribed_relativeCutCover_of_heightProduct
    height cutoff hh hc hcutoff a ha sheet hsheet balls hballs hK hL hT
    hι framing hproduct hclear hr
  exact ⟨⟨S, hS, hcov⟩⟩

namespace PrescribedCutCoverData

omit [FiniteDimensional ℝ D] [IsManifold J ∞ P] [FiniteDimensional ℝ E]
  [I.Boundaryless] [IsManifold I ∞ M] [LindelofSpace M] [TopologicalSpace B] in
/-- Monotonicity of `PrescribedCutCoverData` under shrinking `K' ⊆ K`,
`L' ⊆ L`, `T' ⊆ T` and enlarging the perturbation bound `r ≤ r'`. -/
def mono {height cutoff : X → ℝ} {a : ℝ} {sheet : P × M → X}
    {balls : P × B → X} {K K' : Set M} {L L' : Set B} {T T' : Set P}
    {r r' : ℝ}
    (C : PrescribedCutCoverData (I := I) height cutoff a sheet balls K L T r)
    (hK : K' ⊆ K) (hL : L' ⊆ L) (hT : T' ⊆ T) (hr : r ≤ r') :
    PrescribedCutCoverData (I := I) height cutoff a sheet balls K' L' T' r' where
  params := C.params
  param_spec u hu :=
    let h := C.param_spec u hu
    ⟨h.1.trans_le hr, h.2.1, h.2.2⟩
  local_cover p hp :=
    let ⟨u, hu, V, hV, hpV, hq⟩ := C.local_cover p (hT hp)
    ⟨u, hu, V, hV, hpV, fun q hqV =>
      ⟨fun x hx => (hq q hqV).1 x (hK hx),
       fun x hx => (hq q hqV).2 x (hL hx)⟩⟩

omit [FiniteDimensional ℝ D] [IsManifold J ∞ P] [FiniteDimensional ℝ E]
  [I.Boundaryless] [IsManifold I ∞ M] [LindelofSpace M] [TopologicalSpace B] in
/-- Every parameter `p ∈ T` selects an explicit admissible cut perturbation
`u ∈ C.params` valid at `p` itself. -/
theorem exists_admissible_at {height cutoff : X → ℝ} {a : ℝ}
    {sheet : P × M → X} {balls : P × B → X} {K : Set M} {L : Set B}
    {T : Set P} {r : ℝ}
    (C : PrescribedCutCoverData (I := I) height cutoff a sheet balls K L T r)
    {p : P} (hp : p ∈ T) :
    ∃ u ∈ C.params,
      IsRegularValue (𝓡 4) 𝓘(ℝ, ℝ) (fun x => height x + cutoff x * u) a ∧
      (∀ x ∈ K, height (sheet (p, x)) + cutoff (sheet (p, x)) * u = a →
        IsRegularPoint I 𝓘(ℝ, ℝ)
          (fun y => height (sheet (p, y)) + cutoff (sheet (p, y)) * u) x) ∧
      ∀ x ∈ L, height (balls (p, x)) + cutoff (balls (p, x)) * u ≠ a := by
  obtain ⟨u, hu, V, _, hpV, hq⟩ := C.local_cover p hp
  exact ⟨u, hu, (C.param_spec u hu).2.1, (hq p hpV).1, (hq p hpV).2⟩

end PrescribedCutCoverData

/-- Cross-leaf bridge (`FramedCutCollar` + `HeightProductGerm` +
`PrescribedCutFamilies`): if every sheet `sheet (p, ·)` in a compact family
has a `FramedCutCollarData` at the shifted level `height - a` covering its
protected contacts away from `closure (hole p)`, then the family admits a
finite prescribed-level cut cover (Paper F l.692–701). -/
theorem exists_prescribedCutCover_from_framedCutCollars
    (height cutoff : X → ℝ) (hh : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ height)
    (hc : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ cutoff) (hcutoff : ∀ x, 0 ≤ cutoff x)
    (a : ℝ) (ha : IsRegularValue (𝓡 4) 𝓘(ℝ, ℝ) height a)
    (sheet : P × M → X) (hsheet : ContMDiff (J.prod I) (𝓡 4) ∞ sheet)
    (balls : P × B → X) (hballs : Continuous balls)
    {K : Set M} (hK : IsCompact K) {L : Set B} (hL : IsCompact L)
    {T : Set P} (hT : IsCompact T)
    (hι : ∀ p ∈ T, Manifold.IsSmoothEmbedding I (𝓡 4) ∞ (fun x => sheet (p, x)))
    (framing : P → X → E2) (hole : P → Set X)
    (hFramed : ∀ p ∈ T,
      IsFramedSurface ⟨range fun y => sheet (p, y), framing p⟩ (hole p))
    [ChartedSpace (Fin 3 → ℝ) {x : X // height x - a = 0}]
    (collar : ∀ p ∈ T,
      FramedCutCollarData ⟨range fun y => sheet (p, y), framing p⟩
        (fun x => height x - a))
    (hnoHole : ∀ p ∈ T, ∀ x, cutoff (sheet (p, x)) = 0 →
      height (sheet (p, x)) = a → sheet (p, x) ∉ closure (hole p))
    (hclear : ∀ p ∈ T, ∀ x ∈ L, height (balls (p, x)) ≠ a)
    {r : ℝ} (hr : 0 < r) :
    Nonempty (PrescribedCutCoverData (I := I) height cutoff a sheet balls K L T r) := by
  refine exists_prescribedCutCoverData_of_heightProduct height cutoff hh hc
    hcutoff a ha sheet hsheet balls hballs hK hL hT hι framing ?_ hclear hr
  intro p hp x hc₀ ha₀
  let C := collar p hp
  have hx0 : height (sheet (p, x)) - a = 0 := sub_eq_zero.mpr ha₀
  let xd : C.domain := ⟨sheet (p, x), C.cut_subset hx0⟩
  have hxS : (xd : X) ∈ range (fun y => sheet (p, y)) := mem_range_self x
  have hxW : xd ∈ C.framingNbhd := C.sheet_mem_framingNbhd xd hxS hx0
  have hgermSub :
      HasHeightProductGerm (fun z => height z - a)
        (range fun y => sheet (p, y)) (framing p) (sheet (p, x)) :=
    C.hasHeightProductGerm (hFramed p hp) (C.framingNbhd_subset hxW) hxW
      hxS hx0 (hnoHole p hp x hc₀ ha₀)
  rcases hgermSub with ⟨B₀, hTop, hCh, χ, z, hχ, hzx, hprod⟩
  let shift : B₀ × ℝ → B₀ × ℝ := fun w => (w.1, w.2 - a)
  have hshift : IsLocalDiffeomorphAt (𝓘(ℝ, Fin 3 → ℝ).prod 𝓘(ℝ, ℝ))
      (𝓘(ℝ, Fin 3 → ℝ).prod 𝓘(ℝ, ℝ)) ∞ shift (z.1, z.2 + a) := by
    let e : (B₀ × ℝ) ≃ₘ^∞⟮𝓘(ℝ, Fin 3 → ℝ).prod 𝓘(ℝ, ℝ),
        𝓘(ℝ, Fin 3 → ℝ).prod 𝓘(ℝ, ℝ)⟯ (B₀ × ℝ) :=
      { toEquiv :=
          { toFun := shift
            invFun := fun w => (w.1, w.2 + a)
            left_inv := fun w => Prod.ext rfl (sub_add_cancel w.2 a)
            right_inv := fun w => Prod.ext rfl (add_sub_cancel_right w.2 a) }
        contMDiff_toFun := contMDiff_fst.prodMk (contMDiff_snd.sub contMDiff_const)
        contMDiff_invFun := contMDiff_fst.prodMk (contMDiff_snd.add contMDiff_const) }
    exact e.isLocalDiffeomorph (z.1, z.2 + a)
  have hsz : shift (z.1, z.2 + a) = z := Prod.ext rfl (add_sub_cancel_right z.2 a)
  refine ⟨B₀, hTop, hCh, χ ∘ shift, (z.1, z.2 + a),
    hshift.comp (hg := hsz.symm ▸ hχ),
    by simp only [Function.comp_apply, hsz, hzx], ?_⟩
  have htend : Tendsto shift (𝓝 (z.1, z.2 + a)) (𝓝 z) := by
    simpa only [hsz] using hshift.contMDiffAt.continuousAt.tendsto
  exact (htend.eventually hprod).mono fun w hw => by
    have h1 : height (χ (shift w)) = w.2 := by
      have := hw.1
      dsimp only [shift] at this
      linarith
    have h2 : shift (w.1, (z.1, z.2 + a).2) = ((shift w).1, z.2) :=
      Prod.ext rfl (add_sub_cancel_right z.2 a)
    exact ⟨h1, by simp only [Function.comp_apply, h2]; exact hw.2.1,
      by simp only [Function.comp_apply, h2]; exact hw.2.2⟩

end PrescribedCutFamiliesAPI

/-! ### Section 3: Reading Sphere Collars, Spatial Slabs, Tube Clocks & Transport -/

section ReadingSphereCollarAPI

variable {X : ClosedSmooth4} {H : FramedLink → Type} {o : X.Orientation}
  {c : SurfaceData X}

/-- Packaged ball-free outer shell in an oriented reading ball chart `β`
disjoint from `closedInputRegion F` (Paper F l.587–598, 698–701). -/
structure ReadingShellData (F : Filling H X o c) (β : E4 → X) where
  /-- Outer shell radius strictly larger than `1`. -/
  outerRadius : ℝ
  /-- Open chart domain in `E4` containing `closedBall 0 outerRadius`. -/
  chartDomain : Set E4
  /-- Strict enlargement `1 < outerRadius`. -/
  one_lt_outerRadius : 1 < outerRadius
  /-- Openness of `chartDomain`. -/
  isOpen_chartDomain : IsOpen chartDomain
  /-- The enlarged closed ball lies inside `chartDomain`. -/
  closedBall_subset : closedBall (0 : E4) outerRadius ⊆ chartDomain
  /-- Injectivity of `β` on `chartDomain`. -/
  injOn : InjOn β chartDomain
  /-- `β` is an orientation-preserving local diffeomorphism on `chartDomain`. -/
  localDiffeo : ∀ z ∈ chartDomain,
    IsLocalDiffeomorphAt (𝓡 4) (𝓡 4) ∞ β z ∧
      TauCeti.Manifold.Orientation.IsOrientationPreservingAt
        stdOrientation o β z
  /-- The open annulus `1 < ‖z‖ < outerRadius` misses `closedInputRegion F`. -/
  annulus_clear : Disjoint (β '' {z | 1 < ‖z‖ ∧ ‖z‖ < outerRadius})
    (closedInputRegion F)

/-- Construct a `ReadingShellData` whenever `β '' sphere 0 1` misses
`closedInputRegion F` (Paper F l.587–598, 698–701). -/
theorem exists_readingShellData (F : Filling H X o c) {β : E4 → X}
    (hβ : IsBallChart o β)
    (clear : Disjoint (β '' sphere (0 : E4) 1) (closedInputRegion F)) :
    Nonempty (ReadingShellData F β) := by
  obtain ⟨b, U, hb, hU, hball, hinj, hloc, hclear⟩ :=
    exists_ballFree_readingShell F hβ clear
  exact ⟨⟨b, U, hb, hU, hball, hinj, hloc, hclear⟩⟩

/-- Packaged transverse concentric reading sphere `β '' sphere 0 radius` with
global smooth regular defining height function (Paper F l.587–598, 692–713). -/
structure TransverseReadingSphereData (F : Filling H X o c) (β : E4 → X)
    (a b : ℝ) where
  /-- Radius of the transverse concentric sphere inside `(a, b)`. -/
  radius : ℝ
  /-- Membership of `radius` in `Ioo a b`. -/
  radius_mem : radius ∈ Ioo a b
  /-- Global smooth defining function with zero level `β '' sphere 0 radius`. -/
  height : X → ℝ
  /-- Global smoothness of `height`. -/
  smooth : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ height
  /-- Exact identification of the zero level with `β '' sphere 0 radius`. -/
  level_eq : height ⁻¹' {0} = β '' sphere 0 radius
  /-- The sphere misses `closedInputRegion F`. -/
  disjoint_inputs : Disjoint (height ⁻¹' {0}) (closedInputRegion F)
  /-- Zero is a regular value of `height` on `X`. -/
  regular : IsRegularValue (𝓡 4) 𝓘(ℝ, ℝ) height 0
  /-- Joint transversality of `(F.surface.f, height)` along the cut sheet. -/
  transverse : ∀ x ∈ F.surface.carrier, height x = 0 →
    Surjective ((mfderiv (𝓡 4) 𝓘(ℝ, E2) F.surface.f x).prod
      (mfderiv (𝓡 4) 𝓘(ℝ, ℝ) height x))

/-- Construct a `TransverseReadingSphereData` inside a ball-free shell
(Paper F l.587–598, 692–713). -/
theorem exists_transverseReadingSphereData (F : Filling H X o c) {β : E4 → X}
    {U : Set E4} {a b : ℝ} (ha : 1 ≤ a) (hab : a < b) (hU : IsOpen U)
    (hball : closedBall (0 : E4) b ⊆ U) (hinj : InjOn β U)
    (hloc : ∀ z ∈ U, IsLocalDiffeomorphAt (𝓡 4) (𝓡 4) ∞ β z)
    (hclear : Disjoint (β '' {z | a < ‖z‖ ∧ ‖z‖ < b}) (closedInputRegion F)) :
    Nonempty (TransverseReadingSphereData F β a b) := by
  obtain ⟨r, hr, h, hs, hlev, hdisj, hreg, ht⟩ :=
    exists_transverse_readingSphere F ha hab hU hball hinj hloc hclear
  exact ⟨⟨r, hr, h, hs, hlev, hdisj, hreg, ht⟩⟩

namespace TransverseReadingSphereData

variable {F : Filling H X o c} {β : E4 → X} {a b : ℝ}
  (D : TransverseReadingSphereData F β a b)

/-- The transverse reading sphere `{D.height = 0}` is nonempty whenever
`0 < a`. -/
theorem level_nonempty (ha : 0 < a) : (D.height ⁻¹' {0}).Nonempty := by
  have hrpos : 0 < D.radius := ha.trans D.radius_mem.1
  obtain ⟨z, hz⟩ := NormedSpace.sphere_nonempty (x := (0 : E4)).mpr hrpos.le
  rw [D.level_eq]
  exact ⟨β z, z, hz, rfl⟩

/-- The transverse reading sphere misses the closure of the open input holes
`⋃ i, F.chart i '' ball 0 1` (Paper F l.587–598, 692–713). -/
theorem disjoint_closure_holes :
    Disjoint (D.height ⁻¹' {0}) (closure (⋃ i, F.chart i '' ball (0 : E4) 1)) := by
  have hsub : closure (⋃ i, F.chart i '' ball (0 : E4) 1) ⊆ closedInputRegion F :=
    closure_minimal
      (iUnion_mono fun i => image_mono ball_subset_closedBall)
      (isCompact_closedInputRegion F).isClosed
  exact D.disjoint_inputs.mono_right hsub

/-- Cross-leaf bridge (`ReadingSphereCollar` + `FramedCutCollar` +
`HeightProductGerm`): every transverse reading sphere admits a full ambient
`FramedCutCollarData` AND every cut-sheet point on it carries a
`HasHeightProductGerm` (Paper F l.589–598, 692–713). -/
theorem exists_framedCutCollar_and_heightProductGerm (ha : 0 < a) :
    letI := regularLevelChartedSpace (fun x _ => (D.smooth x).of_le (by simp))
      D.regular (show Module.finrank ℝ E4 - Module.finrank ℝ ℝ = 3 by simp)
    Nonempty (FramedCutCollarData F.surface D.height) ∧
      ∀ x ∈ F.surface.carrier, D.height x = 0 →
        HasHeightProductGerm D.height F.surface.carrier F.surface.f x := by
  let := regularLevelChartedSpace (fun x _ => (D.smooth x).of_le (by simp))
    D.regular (show Module.finrank ℝ E4 - Module.finrank ℝ ℝ = 3 by simp)
  obtain ⟨C⟩ := exists_framedCutCollarData F.surface F.isFramedSurface D.height
    D.smooth D.regular (D.level_nonempty ha) D.transverse
  refine ⟨⟨C⟩, fun x hxS hx0 => ?_⟩
  let xd : C.domain := ⟨x, C.cut_subset hx0⟩
  have hxW : xd ∈ C.framingNbhd := C.sheet_mem_framingNbhd xd hxS hx0
  have hnoHole : (xd : X) ∉ closure (⋃ i, F.chart i '' ball (0 : E4) 1) :=
    Set.disjoint_left.mp D.disjoint_closure_holes hx0
  exact C.hasHeightProductGerm F.isFramedSurface (C.framingNbhd_subset hxW)
    hxW hxS hx0 hnoHole

/-- Cross-leaf bridge (`ReadingSphereCollar` + `FramedCutCollar`): every
transverse reading sphere admits a smooth local cut reflection swapping its
interior and exterior sides while preserving framing and carrier near the cut
link (Paper F l.580, 692–709). -/
theorem exists_cutReflection (ha : 0 < a) :
    Nonempty (FramedCutReflectionData F.surface (⋃ i, F.chart i '' ball 0 1)
      D.height) :=
  exists_framedCutReflectionData F.surface F.isFramedSurface D.height
    D.smooth D.regular (D.level_nonempty ha) D.transverse

end TransverseReadingSphereData

/-- Packaged enlarged outer reading ball chart `γ` and stationary open collar
`E` disjoint even in closure from the original support ball and all closed
input balls, with framed retraction `ρ` (Paper F l.589–598, 692–713). -/
structure OuterReadingCollarData (F : Filling H X o c) (β : E4 → X) where
  /-- Enlarged oriented reading ball chart `γ`. -/
  outerChart : E4 → X
  /-- Stationary open collar around `outerChart '' sphere 0 1`. -/
  collar : TopologicalSpace.Opens X
  /-- Oriented ball-chart certificate for `outerChart`. -/
  isBallChart : IsBallChart o outerChart
  /-- The original closed support ball lies strictly inside the outer open ball. -/
  inner_subset_outer : β '' closedBall (0 : E4) 1 ⊆ outerChart '' ball 0 1
  /-- The outer sphere lies inside `collar`. -/
  sphere_subset_collar : outerChart '' sphere 0 1 ⊆ collar
  /-- Even the closure of `collar` misses `β '' closedBall 0 1 ∪ closedInputRegion F`. -/
  closure_disjoint : Disjoint (closure (collar : Set X))
    (β '' closedBall (0 : E4) 1 ∪ closedInputRegion F)
  /-- Smooth ambient framed retraction onto the outer sphere. -/
  retract : X → X
  /-- Open neighbourhood of the outer cut link preserving carrier and framing. -/
  framingNbhd : Set X
  /-- Smoothness of `retract`. -/
  smooth_retract : ContMDiff (𝓡 4) (𝓡 4) ∞ retract
  /-- Openness of `framingNbhd`. -/
  isOpen_framingNbhd : IsOpen framingNbhd
  /-- `retract` fixes the outer sphere pointwise. -/
  fixes_sphere : ∀ x ∈ outerChart '' sphere 0 1, retract x = x
  /-- `retract` maps `collar` into the outer sphere. -/
  maps_collar : ∀ x ∈ collar, retract x ∈ outerChart '' sphere 0 1
  /-- The cut link lies in `framingNbhd`. -/
  cutLink_subset : F.surface.carrier ∩ outerChart '' sphere 0 1 ⊆ framingNbhd
  /-- `framingNbhd ⊆ collar`. -/
  framingNbhd_subset : framingNbhd ⊆ collar
  /-- Exact carrier and normal-equation preservation on `framingNbhd`. -/
  preserves_framing : ∀ x ∈ framingNbhd,
    (x ∈ F.surface.carrier ↔ retract x ∈ F.surface.carrier) ∧
      F.surface.f (retract x) = F.surface.f x

/-- Direct chain theorem (`exists_ballFree_readingShell` →
`exists_framed_outerReadingCollar`): any oriented ball chart whose unit sphere
misses `closedInputRegion F` yields a complete `OuterReadingCollarData`
(Paper F l.587–598, 692–713). -/
theorem exists_outerReadingCollar_of_ballChart (F : Filling H X o c)
    {β : E4 → X} (hβ : IsBallChart o β)
    (clear : Disjoint (β '' sphere (0 : E4) 1) (closedInputRegion F)) :
    Nonempty (OuterReadingCollarData F β) := by
  obtain ⟨S⟩ := exists_readingShellData F hβ clear
  obtain ⟨γ, E, hγ, hin, hsp, hdisj, ρ, W, hρ, hW, hfix, hmaps, hcut, hWE, hfr⟩ :=
    exists_framed_outerReadingCollar F le_rfl S.one_lt_outerRadius
      S.isOpen_chartDomain S.closedBall_subset S.injOn S.localDiffeo
      S.annulus_clear
  exact ⟨⟨γ, E, hγ, hin, hsp, hdisj, ρ, W, hρ, hW, hfix, hmaps, hcut, hWE, hfr⟩⟩

namespace OuterReadingCollarData

variable {F : Filling H X o c} {β : E4 → X} (D : OuterReadingCollarData F β)

/-- The outer reading retraction is idempotent throughout `D.collar`. -/
theorem retract_idempotent {x : X} (hx : x ∈ D.collar) :
    D.retract (D.retract x) = D.retract x :=
  D.fixes_sphere (D.retract x) (D.maps_collar x hx)

/-- The open collar `D.collar` is disjoint from both the original support ball
`β '' closedBall 0 1` and `closedInputRegion F`. -/
theorem collar_disjoint_support_and_inputs :
    Disjoint (D.collar : Set X) (β '' closedBall (0 : E4) 1) ∧
      Disjoint (D.collar : Set X) (closedInputRegion F) := by
  have h := D.closure_disjoint.mono_left subset_closure
  exact ⟨h.mono_right subset_union_left, h.mono_right subset_union_right⟩

end OuterReadingCollarData

end ReadingSphereCollarAPI

section SpatialSlabsAlgebra

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The trivial identity `SpatialTransport` fixing every point of `V` at every
height, with empty compact support (Paper F l.587–598). -/
def spatialTransportRefl (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]
    (base : ℝ) (collars : Set V) : SpatialTransport V base collars where
  motion _ := Diffeomorph.refl 𝓘(ℝ, V) V ∞
  smooth := contMDiff_snd
  smooth_symm := contMDiff_snd
  at_base _ := rfl
  support := ∅
  compact := isCompact_empty
  outside _ _ _ := rfl
  fixed _ _ _ := rfl

/-- Inversion of a `SpatialTransport`: replacing each `P.motion s` by
`(P.motion s).symm` yields a `SpatialTransport` with the exact same compact
support and protected collar set (Paper F l.587–598). -/
def spatialTransportSymm {a : ℝ} {C : Set V}
    (P : SpatialTransport V a C) : SpatialTransport V a C where
  motion s := (P.motion s).symm
  smooth := P.smooth_symm
  smooth_symm := P.smooth
  at_base y := by
    have h := P.at_base y
    simpa only [h] using (P.motion a).symm_apply_apply y
  support := P.support
  compact := P.compact
  outside s y hy := by
    have h := P.outside s y hy
    simpa only [h] using (P.motion s).symm_apply_apply y
  fixed s y hy := by
    have h := P.fixed s y hy
    simpa only [h] using (P.motion s).symm_apply_apply y

/-- Composition of two `SpatialTransport` families `P` followed by `Q` at the
same base height `a` and collar set `C`, with compact support
`P.support ∪ Q.support` (Paper F l.587–598). -/
def spatialTransportComp {a : ℝ} {C : Set V}
    (P Q : SpatialTransport V a C) : SpatialTransport V a C where
  motion s := (P.motion s).trans (Q.motion s)
  smooth := Q.smooth.comp (contMDiff_fst.prodMk P.smooth)
  smooth_symm := P.smooth_symm.comp (contMDiff_fst.prodMk Q.smooth_symm)
  at_base y := by
    change Q.motion a (P.motion a y) = y
    rw [P.at_base, Q.at_base]
  support := P.support ∪ Q.support
  compact := P.compact.union Q.compact
  outside s y hy := by
    change Q.motion s (P.motion s y) = y
    rw [P.outside s y (fun h => hy (Or.inl h)),
      Q.outside s y (fun h => hy (Or.inr h))]
  fixed s y hy := by
    change Q.motion s (P.motion s y) = y
    rw [P.fixed s y hy, Q.fixed s y hy]

/-- Monotonicity of `SpatialTransport` under shrinking the protected collar set
`C' ⊆ C`. -/
def spatialTransportMonoFixed {a : ℝ} {C C' : Set V}
    (P : SpatialTransport V a C) (hC : C' ⊆ C) :
    SpatialTransport V a C' where
  motion := P.motion
  smooth := P.smooth
  smooth_symm := P.smooth_symm
  at_base := P.at_base
  support := P.support
  compact := P.compact
  outside := P.outside
  fixed s y hy := P.fixed s y (hC hy)

/-- Smooth height reparametrization of a `SpatialTransport` by `τ : ℝ → ℝ`
mapping `a'` to `a` (Paper F l.587–598). -/
def spatialTransportReparamHeight {a a' : ℝ} {C : Set V}
    (P : SpatialTransport V a C) (τ : ℝ → ℝ) (hτ : ContDiff ℝ ∞ τ)
    (hτa : τ a' = a) : SpatialTransport V a' C where
  motion s := P.motion (τ s)
  smooth := P.smooth.comp ((hτ.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd)
  smooth_symm :=
    P.smooth_symm.comp ((hτ.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd)
  at_base y := by rw [hτa]; exact P.at_base y
  support := P.support
  compact := P.compact
  outside s y hy := P.outside (τ s) y hy
  fixed s y hy := P.fixed (τ s) y hy

/-- At every band height `s ∈ Icc a b`, the inverse of the terminal ambient
suspension `(P.ambientMotion κ).final.symm` equals `(s, (P.motion s).symm y)`
(Paper F l.587–598). -/
theorem spatialTransport_final_symm_on_band {a b : ℝ} {C : Set V}
    (P : SpatialTransport V a C) (κ : SlabClock a b)
    {s : ℝ} (hs : s ∈ Icc a b) (y : V) :
    (P.ambientMotion κ).final.symm (s, y) = (s, (P.motion s).symm y) := by
  apply (P.ambientMotion κ).final.injective
  change (P.ambientMotion κ).final ((P.ambientMotion κ).final.symm (s, y)) =
    (P.ambientMotion κ).final (s, (P.motion s).symm y)
  rw [(P.ambientMotion κ).final.apply_symm_apply, P.final_on_band κ hs,
    (P.motion s).apply_symm_apply]

/-- The inverse of the terminal ambient suspension preserves height everywhere
on `ℝ × V`. -/
theorem spatialTransport_final_symm_height {a b : ℝ} {C : Set V}
    (P : SpatialTransport V a C) (κ : SlabClock a b) (p : ℝ × V) :
    ((P.ambientMotion κ).final.symm p).1 = p.1 := by
  have h := P.ambientMotion_height κ 1 ((P.ambientMotion κ).final.symm p)
  rw [← Diffeotopy.final_apply, (P.ambientMotion κ).final.apply_symm_apply] at h
  exact h.symm

/-- Outside the height window `κ.window`, the terminal ambient suspension is
the identity. -/
theorem spatialTransport_final_outside_window {a b : ℝ} {C : Set V}
    (P : SpatialTransport V a C) (κ : SlabClock a b)
    {s : ℝ} (hs : s ∉ κ.window) (y : V) :
    (P.ambientMotion κ).final (s, y) = (s, y) := by
  rw [Diffeotopy.final_apply]
  exact P.ambientMotion_outside κ 1 (s, y) (fun h => hs h.1)

end SpatialSlabsAlgebra

section TubeClockAndExactExtension

/-- Packaged range-controlled `SlabClock` staying inside `[l, r]` and agreeing
with actual height on an open neighbourhood of the closed band `[a, b]`
(Paper F l.587–598). -/
structure TubeClockData (l a b r : ℝ) where
  /-- The underlying `SlabClock a b`. -/
  slabClock : SlabClock a b
  /-- Compact support window lies inside `[l, r]`. -/
  window_subset : slabClock.window ⊆ Icc l r
  /-- Clock values stay inside `[l, r]` for all `s : ℝ`. -/
  range_subset : ∀ s : ℝ, slabClock.clock s ∈ Icc l r
  /-- Exact identity `clock s = s` on an open neighbourhood of `Icc a b`. -/
  near_band : ∀ᶠ s in 𝓝ˢ (Icc a b), slabClock.clock s = s

/-- Construct a `TubeClockData` for any padded band `l < a ≤ b < r`
(Paper F l.587–598). -/
theorem exists_tubeClockData {l a b r : ℝ} (hla : l < a) (hab : a ≤ b)
    (hbr : b < r) : Nonempty (TubeClockData l a b r) := by
  obtain ⟨κ, hw, hr, hnear⟩ := SlabClock.exists_near_band_with_range hla hab hbr
  exact ⟨⟨κ, hw, hr, hnear⟩⟩

namespace TubeClockData

variable {l a b r : ℝ} (K : TubeClockData l a b r)

/-- Outside the outer interval `Icc l r`, the tube clock returns to the base
height `a`. -/
theorem clock_outside_outer {s : ℝ} (hs : s ∉ Icc l r) :
    K.slabClock.clock s = a :=
  K.slabClock.outside s (fun hw => hs (K.window_subset hw))

/-- At every isotopy time `t : unitInterval` and height `s : ℝ`, the convex
interpolation `a + t * (clock s - a)` remains inside `Icc l r`
(Paper F l.587–598). -/
theorem parameter_mem_outer (hla : l < a) (hab : a ≤ b) (hbr : b < r)
    (t : unitInterval) (s : ℝ) :
    a + (t : ℝ) * (K.slabClock.clock s - a) ∈ Icc l r := by
  have ha : a ∈ Icc l r := ⟨hla.le, hab.trans hbr.le⟩
  exact (convex_Icc l r).add_smul_sub_mem ha (K.range_subset s) t.property

/-- For any `SpatialTransport V a C`, the suspended ambient motion using
`K.slabClock` is supported inside the compact box `Icc l r ×ˢ P.support`. -/
theorem ambientMotion_fixed_outside_outer {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {C : Set V} (P : SpatialTransport V a C)
    (t : unitInterval) {p : ℝ × V} (hp : p ∉ Icc l r ×ˢ P.support) :
    P.ambientMotion K.slabClock (t, p) = p :=
  P.ambientMotion_outside K.slabClock t p (fun h =>
    hp ⟨K.window_subset h.1, h.2⟩)

/-- Near the closed band `Icc a b ×ˢ univ`, the terminal ambient suspension
`(P.ambientMotion K.slabClock).final` agrees identically with the exact
real-time transport `p ↦ (p.1, P.motion p.1 p.2)` (Paper F l.587–598). -/
theorem ambientMotion_final_near_band {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {C : Set V} (P : SpatialTransport V a C) :
    ∀ᶠ p : ℝ × V in 𝓝ˢ (Icc a b ×ˢ (univ : Set V)),
      (P.ambientMotion K.slabClock).final p = (p.1, P.motion p.1 p.2) := by
  obtain ⟨J, hJ, hband, hJeq⟩ := eventually_nhdsSet_iff_exists.mp K.near_band
  have hnb : J ×ˢ (univ : Set V) ∈ 𝓝ˢ (Icc a b ×ˢ (univ : Set V)) :=
    (hJ.prod isOpen_univ).mem_nhdsSet.mpr (Set.prod_mono hband Subset.rfl)
  refine Filter.mem_of_superset hnb ?_
  rintro ⟨s, y⟩ ⟨hs, _⟩
  simp only [mem_ofPred_eq, Diffeotopy.final_apply,
    SpatialTransport.ambientMotion_apply, Set.Icc.coe_one, one_mul,
    hJeq s hs, add_sub_cancel]

end TubeClockData

section ExactAndFramedTransport

variable {E H M V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- Packaged exact framed real-time spatial transport on a thickened embedding
`G : ℝ × M → V`, carrying every point of `A` along `G` and preserving the full
defining equation `N` near the closed band `Icc a b ×ˢ (G (a, ·) '' Z)`
(Paper F l.587–598). -/
structure ExactFramedSpatialTransportData {F : Type*} (G : ℝ × M → V)
    (N : ℝ × V → F) (A Z : Set M) (C : Set V) (a b : ℝ) where
  /-- The constructed real-time spatial transport fixing `C`. -/
  transport : SpatialTransport V a C
  /-- Exact trajectory realization on the compact thickening `A`. -/
  follows_thickening : ∀ (t : ℝ), ∀ x ∈ A,
    transport.motion t (G (a, x)) = G (t, x)
  /-- Full normal-germ pullback on a neighbourhood of the closed band. -/
  normal_germ : ∀ᶠ p in 𝓝ˢ (Icc a b ×ˢ ((fun x => G (a, x)) '' Z)),
    N (p.1, transport.motion p.1 p.2) = N (a, p.2)

/-- Construct an `ExactFramedSpatialTransportData` from
`exists_exactFramedSpatialTransport` (Paper F l.596–598). -/
theorem exists_exactFramedSpatialTransportData
    {G : ℝ × M → V} (hG : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, V) ∞ G)
    (hslice : ∀ t, Manifold.IsSmoothEmbedding I 𝓘(ℝ, V) ∞ fun x => G (t, x))
    {A : Set M} (hA : IsCompact A) {c d : ℝ}
    (hc : ∀ t ≤ c, ∀ x ∈ A, G (t, x) = G (c, x))
    (hd : ∀ t, d ≤ t → ∀ x ∈ A, G (t, x) = G (d, x)) (hcd : c ≤ d)
    {C : Set V} (hC : IsClosed C) (havoid : ∀ t, ∀ x ∈ A, G (t, x) ∉ C)
    (hdim : Module.finrank ℝ E = Module.finrank ℝ V)
    {F : Type*} {N : ℝ × V → F} {v : M → F} {J : Set ℝ}
    (hJ : IsOpen J) {a b : ℝ} (hab : a ≤ b) (hband : Icc a b ⊆ J)
    (hnormal : ∀ s ∈ J, ∀ x ∈ A, N (s, G (s, x)) = v x)
    {Z : Set M} (hZ : Z ⊆ interior A) :
    Nonempty (ExactFramedSpatialTransportData G N A Z C a b) := by
  obtain ⟨P, hP, hgerm⟩ := exists_exactFramedSpatialTransport hG hslice hA
    hc hd hcd hC havoid hdim hJ hab hband hnormal hZ
  exact ⟨⟨P, hP, hgerm⟩⟩

omit [TopologicalSpace M] [FiniteDimensional ℝ V] in
/-- Cross-leaf bridge (`ExactSpatialExtension` + `TubeClock` + `SpatialSlabs`):
suspending an `ExactFramedSpatialTransportData` with a `TubeClockData l a b r`
yields a compactly supported height-preserving ambient diffeotopy `Ψ` that
fixes `ℝ × C`, realizes `G (a, x) ↦ G (s, x)` on `[a, b]`, and pulls back the
complete defining equation `N (Ψ.final p) = N (a, p.2)` on a neighbourhood of
the closed band `Icc a b ×ˢ (G (a, ·) '' Z)` (Paper F l.587–598). -/
theorem ExactFramedSpatialTransportData.exists_suspended_ambientMotion
    {F : Type*} {G : ℝ × M → V} {N : ℝ × V → F} {A Z : Set M} {C : Set V}
    {l a b r : ℝ} (hla : l < a) (hab : a ≤ b) (hbr : b < r)
    (D : ExactFramedSpatialTransportData G N A Z C a b) :
    ∃ K : TubeClockData l a b r,
      let Ψ := D.transport.ambientMotion K.slabClock
      (∀ t p, (Ψ (t, p)).1 = p.1) ∧
      (∀ t s, ∀ y ∈ C, Ψ (t, (s, y)) = (s, y)) ∧
      (∀ t, ∀ p ∉ Icc l r ×ˢ D.transport.support, Ψ (t, p) = p) ∧
      (∀ s ∈ Icc a b, ∀ x ∈ A, Ψ.final (s, G (a, x)) = (s, G (s, x))) ∧
      (∀ᶠ p in 𝓝ˢ (Icc a b ×ˢ ((fun x => G (a, x)) '' Z)),
        N (Ψ.final p) = N (a, p.2)) := by
  obtain ⟨K⟩ := exists_tubeClockData hla hab hbr
  refine ⟨K,
    D.transport.ambientMotion_height K.slabClock,
    fun t s y hy => D.transport.ambientMotion_fixed K.slabClock t s hy,
    fun t p hp => K.ambientMotion_fixed_outside_outer D.transport t hp,
    fun s hs x hx => by
      rw [D.transport.final_on_band K.slabClock hs, D.follows_thickening s x hx],
    ?_⟩
  have hsub : Icc a b ×ˢ ((fun x => G (a, x)) '' Z) ⊆ Icc a b ×ˢ (univ : Set V) :=
    Set.prod_mono Subset.rfl (subset_univ _)
  have hfinal := (K.ambientMotion_final_near_band D.transport).filter_mono
    (nhdsSet_mono hsub)
  exact (hfinal.and D.normal_germ).mono fun p ⟨hfp, hnp⟩ => by
    rw [hfp]
    exact hnp

end ExactAndFramedTransport

section FramedSpatialTransportAPI

variable {E H B F V : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace B] [ChartedSpace H B] [IsManifold I ∞ B]
  [TopologicalSpace.PseudoMetrizableSpace B] [CompactSpace B] [Nonempty B]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- Packaged thickening-first framed spatial transport carrying the embedded
sheet `q (a, ·)` to `q (s, ·)` across `Icc a b` and preserving the complete
original normal germ `N` near the closed band (Paper F l.587–598). -/
structure FramedSpatialTransportData (q : ℝ × B → V) (N : ℝ × V → F)
    (C : Set V) (a b : ℝ) where
  /-- The constructed real-time spatial transport fixing `C`. -/
  transport : SpatialTransport V a C
  /-- Exact realization of the embedded family on the closed band `Icc a b`. -/
  follows_sheet : ∀ s ∈ Icc a b, ∀ x : B, transport.motion s (q (a, x)) = q (s, x)
  /-- Full normal-germ pullback near `Icc a b ×ˢ range (q (a, ·))`. -/
  normal_germ : ∀ᶠ p in 𝓝ˢ (Icc a b ×ˢ range (fun x => q (a, x))),
    N (p.1, transport.motion p.1 p.2) = N (a, p.2)

/-- Construct a `FramedSpatialTransportData` from
`exists_framedSpatialTransport` (Paper F l.587–598). -/
theorem exists_framedSpatialTransportData {q : ℝ × B → V} {N : ℝ × V → F}
    {S : TopologicalSpace.Opens ℝ} {l a b r : ℝ}
    (hla : l < a) (hab : a ≤ b) (hbr : b < r) (hS : Icc l r ⊆ S)
    (hq : Manifold.IsSmoothEmbedding (𝓘(ℝ, ℝ).prod I)
      (𝓘(ℝ, ℝ).prod 𝓘(ℝ, V)) ∞ (fun p : S × B => (p.1, q (p.1, p.2))))
    {O : Set (S × V)} (hO : IsOpen O)
    (hqO : ∀ p : S × B, (p.1, q (p.1, p.2)) ∈ O)
    (hN : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, V)) 𝓘(ℝ, F) ∞
      (fun p : S × V => N (p.1, p.2)) O)
    (hzero : ∀ p : S × B, N (p.1, q (p.1, p.2)) = 0)
    (hreg : ∀ p : S × B, IsRegularPoint (𝓘(ℝ, ℝ).prod 𝓘(ℝ, V)) 𝓘(ℝ, F)
      (fun z : S × V => N (z.1, z.2)) (p.1, q (p.1, p.2)))
    (hdim : Module.finrank ℝ E + Module.finrank ℝ F = Module.finrank ℝ V)
    {C : Set V} (hC : IsClosed C) (hOC : ∀ p ∈ O, p.2 ∉ C) :
    Nonempty (FramedSpatialTransportData q N C a b) := by
  obtain ⟨P, hpaths, hgerm⟩ := exists_framedSpatialTransport hla hab hbr hS
    hq hO hqO hN hzero hreg hdim hC hOC
  exact ⟨⟨P, hpaths, hgerm⟩⟩

namespace FramedSpatialTransportData

variable {q : ℝ × B → V} {N : ℝ × V → F} {C : Set V} {a b : ℝ}
  (D : FramedSpatialTransportData q N C a b)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [I.Boundaryless] [TopologicalSpace B] [ChartedSpace H B]
  [IsManifold I ∞ B] [TopologicalSpace.PseudoMetrizableSpace B]
  [CompactSpace B] [Nonempty B] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] [FiniteDimensional ℝ V] in
/-- For every `s ∈ Icc a b`, the inverse transport pulls `q (s, x)` back to
`q (a, x)`. -/
theorem symm_follows_sheet {s : ℝ} (hs : s ∈ Icc a b) (x : B) :
    (D.transport.motion s).symm (q (s, x)) = q (a, x) := by
  rw [← D.follows_sheet s hs x, (D.transport.motion s).symm_apply_apply]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [I.Boundaryless] [TopologicalSpace B] [ChartedSpace H B]
  [IsManifold I ∞ B] [TopologicalSpace.PseudoMetrizableSpace B]
  [CompactSpace B] [Nonempty B] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] [FiniteDimensional ℝ V] in
/-- Cross-leaf bridge (`FramedSpatialTransport` + `TubeClock` + `SpatialSlabs`):
suspending a `FramedSpatialTransportData` with a `TubeClockData l a b r`
produces a compactly supported height-preserving ambient diffeotopy `Ψ`
supported in `Icc l r ×ˢ D.transport.support`, fixing `ℝ × C`, realizing
`(s, q (a, x)) ↦ (s, q (s, x))` across `[a, b]`, and pulling back the complete
normal germ `N (Ψ.final p) = N (a, p.2)` on a neighbourhood of the closed band
(Paper F l.587–598). -/
theorem exists_suspended_ambientMotion {l r : ℝ} (hla : l < a) (hab : a ≤ b)
    (hbr : b < r) :
    ∃ K : TubeClockData l a b r,
      let Ψ := D.transport.ambientMotion K.slabClock
      (∀ t p, (Ψ (t, p)).1 = p.1) ∧
      (∀ t s, ∀ y ∈ C, Ψ (t, (s, y)) = (s, y)) ∧
      (∀ t, ∀ p ∉ Icc l r ×ˢ D.transport.support, Ψ (t, p) = p) ∧
      (∀ s ∈ Icc a b, ∀ x : B, Ψ.final (s, q (a, x)) = (s, q (s, x))) ∧
      (∀ᶠ p in 𝓝ˢ (Icc a b ×ˢ range (fun x => q (a, x))),
        N (Ψ.final p) = N (a, p.2)) := by
  obtain ⟨K⟩ := exists_tubeClockData hla hab hbr
  refine ⟨K,
    D.transport.ambientMotion_height K.slabClock,
    fun t s y hy => D.transport.ambientMotion_fixed K.slabClock t s hy,
    fun t p hp => K.ambientMotion_fixed_outside_outer D.transport t hp,
    fun s hs x => by
      rw [D.transport.final_on_band K.slabClock hs, D.follows_sheet s hs x],
    ?_⟩
  have hsub : Icc a b ×ˢ range (fun x => q (a, x)) ⊆ Icc a b ×ˢ (univ : Set V) :=
    Set.prod_mono Subset.rfl (subset_univ _)
  have hfinal := (K.ambientMotion_final_near_band D.transport).filter_mono
    (nhdsSet_mono hsub)
  exact (hfinal.and D.normal_germ).mono fun p ⟨hfp, hnp⟩ => by
    rw [hfp]
    exact hnp

end FramedSpatialTransportData

end FramedSpatialTransportAPI

end TubeClockAndExactExtension

/-! ### Section 4: Cross-Pillar Compatibility, Functoriality & Transport Bridges -/

section CrossPillarBridges

/-- Cross-pillar bridge (`FramedTube` + `ParameterizedFramedTube` + `TubeClock` +
`SpatialSlabs` + `ExactSpatialExtension` + `FramedSpatialTransport`): from a
smooth embedded family `q` on a padded open real height window `S ⊇ [l, r]`
with original normal equation `N` on `O` avoiding closed `C`, construct
simultaneously:
1. the `ParameterFramedTubeData` on `S`,
2. a uniform positive closed normal disc over `Icc l r × univ`,
3. a range-controlled `TubeClockData l a b r`,
4. a `FramedSpatialTransportData q N C a b`, and
5. its compactly supported height-preserving ambient suspension realizing
   `q (a, x) ↦ q (s, x)` on `[a, b]` and pulling back the complete normal germ
   `N (Ψ.final p) = N (a, p.2)` near `Icc a b ×ˢ range (q (a, ·))`
(Paper F l.587–598). -/
theorem exists_parameterTube_and_framedSpatialSuspension
    {E H B F V : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    [TopologicalSpace B] [ChartedSpace H B] [IsManifold I ∞ B]
    [TopologicalSpace.PseudoMetrizableSpace B] [CompactSpace B] [Nonempty B]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {q : ℝ × B → V} {N : ℝ × V → F}
    {S : TopologicalSpace.Opens ℝ} {l a b r : ℝ}
    (hla : l < a) (hab : a ≤ b) (hbr : b < r) (hS : Icc l r ⊆ S)
    (hq : Manifold.IsSmoothEmbedding (𝓘(ℝ, ℝ).prod I)
      (𝓘(ℝ, ℝ).prod 𝓘(ℝ, V)) ∞ (fun p : S × B => (p.1, q (p.1, p.2))))
    {O : Set (S × V)} (hO : IsOpen O)
    (hqO : ∀ p : S × B, (p.1, q (p.1, p.2)) ∈ O)
    (hN : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, V)) 𝓘(ℝ, F) ∞
      (fun p : S × V => N (p.1, p.2)) O)
    (hzero : ∀ p : S × B, N (p.1, q (p.1, p.2)) = 0)
    (hreg : ∀ p : S × B, IsRegularPoint (𝓘(ℝ, ℝ).prod 𝓘(ℝ, V)) 𝓘(ℝ, F)
      (fun z : S × V => N (z.1, z.2)) (p.1, q (p.1, p.2)))
    (hdim : Module.finrank ℝ E + Module.finrank ℝ F = Module.finrank ℝ V)
    {C : Set V} (hC : IsClosed C) (hOC : ∀ p ∈ O, p.2 ∉ C) :
    ∃ (T : ParameterFramedTubeData (I := I) (IP := 𝓘(ℝ, ℝ))
        (fun p : S × B => q (p.1, p.2)) (fun p : S × V => N (p.1, p.2)) O)
      (ε : ℝ) (D : FramedSpatialTransportData q N C a b)
      (K : TubeClockData l a b r),
      0 < ε ∧
      ((range (fun t : Icc l r => (⟨(t : ℝ), hS t.property⟩ : S)) ×ˢ
        (univ : Set B)) ×ˢ closedBall (0 : F) ε ⊆ T.diffeo.target) ∧
      let Ψ := D.transport.ambientMotion K.slabClock
      (∀ t p, (Ψ (t, p)).1 = p.1) ∧
      (∀ t s, ∀ y ∈ C, Ψ (t, (s, y)) = (s, y)) ∧
      (∀ t, ∀ p ∉ Icc l r ×ˢ D.transport.support, Ψ (t, p) = p) ∧
      (∀ s ∈ Icc a b, ∀ x : B, Ψ.final (s, q (a, x)) = (s, q (s, x))) ∧
      (∀ᶠ p in 𝓝ˢ (Icc a b ×ˢ range (fun x => q (a, x))),
        N (Ψ.final p) = N (a, p.2)) := by
  have : Nonempty S := ⟨⟨a, hS ⟨hla.le, hab.trans hbr.le⟩⟩⟩
  obtain ⟨T⟩ := exists_parameterFramedTubeData_realWindow hq hO hqO hN hzero hreg hdim
  have hK₁ : IsCompact (range (fun t : Icc l r => (⟨(t : ℝ), hS t.property⟩ : S))) :=
    isCompact_range (continuous_subtypeVal.subtype_mk _)
  obtain ⟨ε, hε, hdisc, -⟩ :=
    T.exists_uniform_compact_disc hK₁ (isCompact_univ : IsCompact (univ : Set B))
  obtain ⟨D⟩ := exists_framedSpatialTransportData hla hab hbr hS hq hO hqO
    hN hzero hreg hdim hC hOC
  obtain ⟨K, hh, hfix, hout, hband, hgerm⟩ :=
    D.exists_suspended_ambientMotion hla hab hbr
  exact ⟨T, ε, D, K, hε, hdisc, hh, hfix, hout, hband, hgerm⟩

/-- Cross-pillar bridge (`ReadingSphereCollar` + `FramedCutCollar` +
`CollarTransition` + `HeightProductGerm`): given a `TransverseReadingSphereData`
`D` (`0 < a`), any two `FramedCutCollarData` structures on `D.height` admit an
ambient height-preserving collar-transition diffeotopy supported in any open
neighbourhood `R` of `β '' sphere 0 D.radius` that transports
`HasHeightProductGerm` at every cut-sheet point on the reading sphere
(Paper F l.589–601, 692–713). -/
theorem exists_readingSphere_collarTransition_and_germTransport
    {X : ClosedSmooth4} {H : FramedLink → Type} {o : X.Orientation}
    {c : SurfaceData X} {F : Filling H X o c} {β : E4 → X} {a b : ℝ}
    (ha : 0 < a) (D : TransverseReadingSphereData F β a b)
    [ChartedSpace (Fin 3 → ℝ) {x : X // D.height x = 0}]
    (C₀ C₁ : FramedCutCollarData F.surface D.height)
    {R : Set X} (hR : IsOpen R) (hsp : β '' sphere 0 D.radius ⊆ R) :
    haveI : Nonempty {x : X // D.height x = 0} :=
      let ⟨x₀, hx₀⟩ := D.level_nonempty ha; ⟨⟨x₀, hx₀⟩⟩
    ∃ A : AmbientCollarTransitionData (I := 𝓘(ℝ, Fin 3 → ℝ))
      C₀.toAmbientChart C₁.toAmbientChart D.height R,
      ∀ x ∈ F.surface.carrier, D.height x = 0 →
        HasHeightProductGerm D.height (A.motion.final '' F.surface.carrier)
          (F.surface.f ∘ A.motion.final.symm) (A.motion.final x) := by
  have : Nonempty {x : X // D.height x = 0} :=
    let ⟨x₀, hx₀⟩ := D.level_nonempty ha; ⟨⟨x₀, hx₀⟩⟩
  have hcut : D.height ⁻¹' {0} ⊆ R := D.level_eq.symm ▸ hsp
  obtain ⟨A⟩ := exists_ambient_collarTransition_between_framedCutCollars
    D.smooth C₀ C₁ hR hcut
  refine ⟨A, fun x hxS hx0 => ?_⟩
  let xd : C₀.domain := ⟨x, C₀.cut_subset hx0⟩
  have hxW : xd ∈ C₀.framingNbhd := C₀.sheet_mem_framingNbhd xd hxS hx0
  have hnoHole : (xd : X) ∉ closure (⋃ i, F.chart i '' ball (0 : E4) 1) :=
    Set.disjoint_left.mp D.disjoint_closure_holes hx0
  exact hasHeightProductGerm_transport_by_collarTransition A
    (C₀.hasHeightProductGerm F.isFramedSurface (C₀.framingNbhd_subset hxW)
      hxW hxS hx0 hnoHole)

/-- Cross-pillar bridge (`ReadingSphereCollar` + `RadialCollars` +
`FramedCutCollar` + `HeightProductGerm`): from any oriented ball chart `β`
whose unit sphere avoids `closedInputRegion F`, assemble simultaneously the
filling's input radial-product collar atlas, a ball-free reading shell, a
transverse reading sphere, an enlarged outer reading collar, a cut reflection,
and `HasHeightProductGerm` at every cut-sheet point on the transverse reading
sphere (Paper F l.587–598, 692–713). -/
theorem exists_outerReadingSphere_full_germ_package
    {X : ClosedSmooth4} {H : FramedLink → Type} {o : X.Orientation}
    {c : SurfaceData X} (F : Filling H X o c) {β : E4 → X}
    (hβ : IsBallChart o β)
    (clear : Disjoint (β '' sphere (0 : E4) 1) (closedInputRegion F)) :
    FillingRadialCollarAtlas F ∧
      ∃ (S : ReadingShellData F β)
        (D : TransverseReadingSphereData F β 1 S.outerRadius)
        (_ : OuterReadingCollarData F β),
        Nonempty (FramedCutReflectionData F.surface
          (⋃ i, F.chart i '' ball 0 1) D.height) ∧
        ∀ x ∈ F.surface.carrier, D.height x = 0 →
          HasHeightProductGerm D.height F.surface.carrier F.surface.f x := by
  obtain ⟨S⟩ := exists_readingShellData F hβ clear
  obtain ⟨D⟩ := exists_transverseReadingSphereData F le_rfl S.one_lt_outerRadius
    S.isOpen_chartDomain S.closedBall_subset S.injOn
    (fun z hz => (S.localDiffeo z hz).1) S.annulus_clear
  obtain ⟨O⟩ := exists_outerReadingCollar_of_ballChart F hβ clear
  have hgerm := (D.exists_framedCutCollar_and_heightProductGerm zero_lt_one).2
  exact ⟨FillingRadialCollarAtlas.ofFilling F, S, D, O,
    D.exists_cutReflection zero_lt_one, hgerm⟩

/-- Cross-pillar bridge (`PrescribedCutFamilies` + `HeightProductGerm` +
`CollarTransition`): pushing forward a compact embedded sheet family by any
height-preserving global diffeomorphism `ψ : X ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ X` that fixes
`cutoff` (`cutoff ∘ ψ = cutoff`) preserves `HasHeightProductGerm` at all
protected contacts and yields a finite prescribed-level cut cover for the
pushed-forward family (Paper F l.698–701). -/
theorem exists_prescribedCutCover_transported_by_diffeomorph
    {D G P E H M B : Type*}
    [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
    [TopologicalSpace G] {J : ModelWithCorners ℝ D G}
    [TopologicalSpace P] [ChartedSpace G P] [IsManifold J ∞ P]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [LindelofSpace M]
    [TopologicalSpace B] {X : ClosedSmooth4}
    (height cutoff : X → ℝ) (hh : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ height)
    (hc : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ cutoff) (hcutoff : ∀ x, 0 ≤ cutoff x)
    (a : ℝ) (ha : IsRegularValue (𝓡 4) 𝓘(ℝ, ℝ) height a)
    (ψ : X ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ X)
    (hψh : ∀ x : X, height (ψ x) = height x)
    (hψc : ∀ x : X, cutoff (ψ x) = cutoff x)
    (sheet : P × M → X) (hsheet : ContMDiff (J.prod I) (𝓡 4) ∞ sheet)
    (balls : P × B → X) (hballs : Continuous balls)
    {K : Set M} (hK : IsCompact K) {L : Set B} (hL : IsCompact L)
    {T : Set P} (hT : IsCompact T)
    (hι : ∀ p ∈ T, Manifold.IsSmoothEmbedding I (𝓡 4) ∞ (fun x => sheet (p, x)))
    (framing : P → X → E2)
    (hproduct : ∀ p ∈ T, ∀ x, cutoff (sheet (p, x)) = 0 →
      height (sheet (p, x)) = a →
      HasHeightProductGerm height (range fun y => sheet (p, y))
        (framing p) (sheet (p, x)))
    (hclear : ∀ p ∈ T, ∀ x ∈ L, height (balls (p, x)) ≠ a)
    {r : ℝ} (hr : 0 < r) :
    Nonempty (PrescribedCutCoverData (I := I) height cutoff a
      (fun z => ψ (sheet z)) (fun z => ψ (balls z)) K L T r) := by
  refine exists_prescribedCutCoverData_of_heightProduct height cutoff hh hc
    hcutoff a ha (fun z => ψ (sheet z)) (ψ.contMDiff.comp hsheet)
    (fun z => ψ (balls z)) (ψ.continuous.comp hballs) hK hL hT
    (fun p hp => ψ.isSmoothEmbedding_comp (by simp) (hι p hp))
    (fun p => framing p ∘ ψ.symm) ?_
    (fun p hp x hx => by rw [hψh]; exact hclear p hp x hx) hr
  intro p hp x hc₀ ha₀
  rw [hψc] at hc₀
  rw [hψh] at ha₀
  have hrange : ψ '' range (fun y => sheet (p, y)) =
      range (fun y => ψ (sheet (p, y))) := by
    ext z
    simp [Set.mem_image, Set.mem_range]
  rw [← hrange]
  exact hasHeightProductGerm_map_diffeomorph ψ hψh (hproduct p hp x hc₀ ha₀)

end CrossPillarBridges

/-! ### Section 5: Master Grand-Unification Assembly -/

section GrandUnification

/-- **Pillar 1 (`FramedTubeGermPillar`)**: packages Leaves 1–5 (`FramedTube`,
`ParameterizedFramedTube`, `RadialCollars`, `TubeGerm`, `RelativeTube`),
uniting a parameterized real-window framed tube with uniform normal disc, a
filling's complete radial-product input collar atlas, a `RegularContinuation`,
and a `RelativeFramedTube` (Paper F l.582–598). -/
structure FramedTubeGermPillar
    {E H B F V : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace B] [ChartedSpace H B]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {S : TopologicalSpace.Opens ℝ} (q : ℝ × B → V) (N : ℝ × V → F)
    (O : Set (S × V)) (l r : ℝ) (hS : Icc l r ⊆ S)
    {X : ClosedSmooth4} {HF : FramedLink → Type} {o : X.Orientation}
    {c : SurfaceData X} (Fl : Filling HF X o c)
    {Brel : Type} [TopologicalSpace Brel] [ChartedSpace (Fin 2 → ℝ) Brel]
    (qrel : Brel → E4) (Arel : Brel → E4 →L[ℝ] E2) (Prel : E4 → E2)
    (Krel : Set E4) where
  /-- Parameterized framed tube over the open real height window `S`. -/
  paramTube : ParameterFramedTubeData (I := I) (IP := 𝓘(ℝ, ℝ))
    (fun p : S × B => q (p.1, p.2)) (fun p : S × V => N (p.1, p.2)) O
  /-- Uniform positive normal disc radius over `Icc l r × univ`. -/
  discRadius : ℝ
  /-- Positivity of `discRadius`. -/
  discRadius_pos : 0 < discRadius
  /-- Inclusion of the uniform closed normal disc into `paramTube.diffeo.target`. -/
  disc_subset :
    (range (fun t : Icc l r => (⟨(t : ℝ), hS t.property⟩ : S)) ×ˢ
      (univ : Set B)) ×ˢ closedBall (0 : F) discRadius ⊆ paramTube.diffeo.target
  /-- Complete input radial-product collar atlas of `Fl`. -/
  radialAtlas : FillingRadialCollarAtlas Fl
  /-- Global regular continuation of `Fl.surface` across all input boundaries. -/
  continuation : RegularContinuation Fl.surface (⋃ i, Fl.chart i '' ball 0 1)
  /-- Relative framed tube in `E4` realizing prescribed covectors and collar. -/
  relativeTube : RelativeFramedTube qrel Arel Prel Krel

/-- **Pillar 2 (`CutCollarCornerGermPillar`)**: packages Leaves 6–10
(`FramedCutCollar`, `CornerCollar`, `CollarTransition`, `HeightProductGerm`,
`PrescribedCutFamilies`) on a closed smooth 4-manifold `X`
(Paper F l.589–601, 692–713). -/
structure CutCollarCornerGermPillar
    {X : ClosedSmooth4} {HF : FramedLink → Type} {o : X.Orientation}
    {c : SurfaceData X} (Fl : Filling HF X o c)
    (height : X → ℝ) [ChartedSpace (Fin 3 → ℝ) {x : X // height x = 0}]
    {k : ℕ} (normal : X → Fin k → ℝ) (A : Set X)
    [ChartedSpace (Fin (4 - k) → ℝ) {x : X // normal x = 0}]
    {D G P EM HM M BM : Type*}
    [NormedAddCommGroup D] [NormedSpace ℝ D]
    [TopologicalSpace G] {J : ModelWithCorners ℝ D G}
    [TopologicalSpace P] [ChartedSpace G P]
    [NormedAddCommGroup EM] [NormedSpace ℝ EM]
    [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM}
    [TopologicalSpace M] [ChartedSpace HM M]
    (cutHeight cutoff : X → ℝ) (cutLevel : ℝ)
    (sheet : P × M → X) (balls : P × BM → X)
    (K : Set M) (L : Set BM) (T : Set P) (r : ℝ) where
  /-- Smooth framed retraction onto `{height = 0}`. -/
  cutRetraction : FramedCutRetractionData Fl.surface height
  /-- Smooth framed bicollar of `{height = 0}`. -/
  cutCollar : FramedCutCollarData Fl.surface height
  /-- Smooth local cut reflection across `{height = 0}`. -/
  cutReflection : FramedCutReflectionData Fl.surface
    (⋃ i, Fl.chart i '' ball 0 1) height
  /-- Simultaneous `k`-codimension framed corner collar inside `A`. -/
  cornerCollar : FramedCornerCollarData Fl.surface normal A
  /-- Finite prescribed-level cut cover for the compact parameter family. -/
  prescribedCover : PrescribedCutCoverData (I := IM) cutHeight cutoff cutLevel
    sheet balls K L T r

/-- **Pillar 3 (`ReadingSlabTransportPillar`)**: packages Leaves 11–15
(`ReadingSphereCollar`, `SpatialSlabs`, `ExactSpatialExtension`, `TubeClock`,
`FramedSpatialTransport`) uniting outer reading-sphere collars with suspended
framed spatial transport and full normal-germ pullback
(Paper F l.587–598, 692–713). -/
structure ReadingSlabTransportPillar
    {X : ClosedSmooth4} {HF : FramedLink → Type} {o : X.Orientation}
    {c : SurfaceData X} (Fl : Filling HF X o c) (β : E4 → X)
    {B F V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (q : ℝ × B → V) (N : ℝ × V → F) (C : Set V) (l a b r : ℝ) where
  /-- Ball-free outer reading shell in the oriented ball chart `β`. -/
  readingShell : ReadingShellData Fl β
  /-- Transverse concentric reading sphere inside `(1, readingShell.outerRadius)`. -/
  readingSphere : TransverseReadingSphereData Fl β 1 readingShell.outerRadius
  /-- Enlarged outer reading ball chart and stationary collar disjoint from inputs. -/
  outerCollar : OuterReadingCollarData Fl β
  /-- Range-controlled height clock staying inside `Icc l r` and exact near `Icc a b`. -/
  tubeClock : TubeClockData l a b r
  /-- Thickening-first real-time framed spatial transport fixing `C`. -/
  spatialTransport : FramedSpatialTransportData q N C a b
  /-- Exact normal-germ pullback under the terminal ambient suspension. -/
  suspended_normal_germ :
    ∀ᶠ p in 𝓝ˢ (Icc a b ×ˢ range (fun x => q (a, x))),
      N ((spatialTransport.transport.ambientMotion tubeClock.slabClock).final p) =
        N (a, p.2)

/-- **Master Grand-Unification Package (`FramedTubeCutCollarTransportSystem`)**:
unites all three pillars spanning all fifteen `ExoticS4.Lib.Movie` leaves into
a single structured mathematical certificate (Paper F l.582–601, 692–713). -/
structure FramedTubeCutCollarTransportSystem
    {E H B F V : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace B] [ChartedSpace H B]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {S : TopologicalSpace.Opens ℝ} (q : ℝ × B → V) (N : ℝ × V → F)
    (O : Set (S × V)) (C : Set V) (l a b r : ℝ) (hS : Icc l r ⊆ S)
    {X : ClosedSmooth4} {HF : FramedLink → Type} {o : X.Orientation}
    {c : SurfaceData X} (Fl : Filling HF X o c) (β : E4 → X)
    {Brel : Type} [TopologicalSpace Brel] [ChartedSpace (Fin 2 → ℝ) Brel]
    (qrel : Brel → E4) (Arel : Brel → E4 →L[ℝ] E2) (Prel : E4 → E2)
    (Krel : Set E4)
    (height : X → ℝ) [ChartedSpace (Fin 3 → ℝ) {x : X // height x = 0}]
    {k : ℕ} (normal : X → Fin k → ℝ) (A : Set X)
    [ChartedSpace (Fin (4 - k) → ℝ) {x : X // normal x = 0}]
    {D G P EM HM M BM : Type*}
    [NormedAddCommGroup D] [NormedSpace ℝ D]
    [TopologicalSpace G] {J : ModelWithCorners ℝ D G}
    [TopologicalSpace P] [ChartedSpace G P]
    [NormedAddCommGroup EM] [NormedSpace ℝ EM]
    [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM}
    [TopologicalSpace M] [ChartedSpace HM M]
    (cutHeight cutoff : X → ℝ) (cutLevel : ℝ)
    (sheet : P × M → X) (balls : P × BM → X)
    (K : Set M) (L : Set BM) (T : Set P) (rcut : ℝ) where
  /-- Pillar 1: Framed tubes, parameterized tubes, radial collars, tube germs &
  relative tubes. -/
  tubeGerm : FramedTubeGermPillar (I := I) q N O l r hS Fl qrel Arel Prel Krel
  /-- Pillar 2: Framed cut collars, corner collars, collar transitions,
  height-product germs & prescribed cut families. -/
  cutCorner : CutCollarCornerGermPillar (J := J) (IM := IM) Fl height normal A
    cutHeight cutoff cutLevel sheet balls K L T rcut
  /-- Pillar 3: Reading sphere collars, spatial slabs, exact spatial extension,
  tube clocks & framed spatial transport. -/
  readingTransport : ReadingSlabTransportPillar Fl β q N C l a b r

/-- **Master Filling Collar & Corner Atlas Theorem**: on a closed smooth
4-manifold `X`, any filling `Fl` equipped with a transverse regular cut
`height`, a transverse `k`-codimension corner `normal` inside an open set `A`,
and a ball-free oriented reading ball `β` simultaneously admits:
- its complete input `FillingRadialCollarAtlas`,
- a `RegularContinuation` with global framed tubular coordinates (if carrier
  is nonempty),
- a `FramedCutCollarData` and `FramedCutReflectionData` on `height`,
- a `FramedCornerCollarData` on `normal` inside `A` with commuting idempotent
  face projections,
- a `ReadingShellData`, `TransverseReadingSphereData`, and
  `OuterReadingCollarData` on `β`, and
- `HasHeightProductGerm` at every cut-sheet point on the transverse reading
  sphere (Paper F l.582–601, 692–713). -/
theorem exists_filling_complete_collar_and_corner_atlas
    {X : ClosedSmooth4} {HF : FramedLink → Type} {o : X.Orientation}
    {c : SurfaceData X} (Fl : Filling HF X o c)
    (hne : Fl.surface.carrier.Nonempty)
    (height : X → ℝ) (hh : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ height)
    (hreg : IsRegularValue (𝓡 4) 𝓘(ℝ, ℝ) height 0)
    (hcut : (height ⁻¹' {0}).Nonempty)
    (ht : ∀ x ∈ Fl.surface.carrier, height x = 0 →
      Surjective ((mfderiv (𝓡 4) 𝓘(ℝ, E2) Fl.surface.f x).prod
        (mfderiv (𝓡 4) 𝓘(ℝ, ℝ) height x)))
    {k : ℕ} (normal : X → Fin k → ℝ)
    (hn : ContMDiff (𝓡 4) 𝓘(ℝ, Fin k → ℝ) ∞ normal)
    (hnreg : IsRegularValue (𝓡 4) 𝓘(ℝ, Fin k → ℝ) normal 0)
    (hncut : (normal ⁻¹' {0}).Nonempty) (hk : k ≤ 4)
    (hnt : ∀ x ∈ Fl.surface.carrier, normal x = 0 →
      IsRegularPoint (𝓡 4) 𝓘(ℝ, E2 × (Fin k → ℝ))
        (fun y => (Fl.surface.f y, normal y)) x)
    {A : Set X} (hA : IsOpen A) (hKA : normal ⁻¹' {0} ⊆ A)
    {β : E4 → X} (hβ : IsBallChart o β)
    (clear : Disjoint (β '' sphere (0 : E4) 1) (closedInputRegion Fl)) :
    letI := regularLevelChartedSpace (fun x _ => (hh x).of_le (by simp)) hreg
      (show Module.finrank ℝ E4 - Module.finrank ℝ ℝ = 3 by simp)
    letI := regularLevelChartedSpace (fun x _ => (hn x).of_le (by simp)) hnreg
      (show Module.finrank ℝ E4 - Module.finrank ℝ (Fin k → ℝ) = 4 - k by simp)
    FillingRadialCollarAtlas Fl ∧
      Nonempty (RegularContinuation Fl.surface (⋃ i, Fl.chart i '' ball 0 1)) ∧
      Nonempty (FramedCutCollarData Fl.surface height) ∧
      Nonempty (FramedCutReflectionData Fl.surface
        (⋃ i, Fl.chart i '' ball 0 1) height) ∧
      Nonempty (FramedCornerCollarData Fl.surface normal A) ∧
      ∃ (S : ReadingShellData Fl β)
        (D : TransverseReadingSphereData Fl β 1 S.outerRadius)
        (_ : OuterReadingCollarData Fl β),
        ∀ x ∈ Fl.surface.carrier, D.height x = 0 →
          HasHeightProductGerm D.height Fl.surface.carrier Fl.surface.f x := by
  let := regularLevelChartedSpace (fun x _ => (hh x).of_le (by simp)) hreg
    (show Module.finrank ℝ E4 - Module.finrank ℝ ℝ = 3 by simp)
  let := regularLevelChartedSpace (fun x _ => (hn x).of_le (by simp)) hnreg
    (show Module.finrank ℝ E4 - Module.finrank ℝ (Fin k → ℝ) = 4 - k by simp)
  have : SecondCountableTopology X := ChartedSpace.secondCountable_of_sigmaCompact E4 X
  have : TopologicalSpace.MetrizableSpace X :=
    TopologicalSpace.metrizableSpace_of_t3_secondCountable X
  obtain ⟨hatlas, C, _, _, _, _, _⟩ :=
    exists_filling_collarAtlas_and_framedCoordinates Fl hne
  obtain ⟨hCut⟩ := exists_framedCutCollarData Fl.surface Fl.isFramedSurface
    height hh hreg hcut ht
  obtain ⟨hRefl⟩ := exists_framedCutReflectionData Fl.surface Fl.isFramedSurface
    height hh hreg hcut ht
  obtain ⟨hCorner⟩ := exists_framedCornerCollarData Fl.surface Fl.isFramedSurface
    normal hn hnreg hncut hk hnt hA hKA
  obtain ⟨_, S, D, O, _, hgerm⟩ :=
    exists_outerReadingSphere_full_germ_package Fl hβ clear
  exact ⟨hatlas, ⟨C⟩, ⟨hCut⟩, ⟨hRefl⟩, ⟨hCorner⟩, S, D, O, hgerm⟩

/-- **Master Grand-Unification Existence Theorem**: assembles a complete
`FramedTubeCutCollarTransportSystem` uniting all three pillars and all fifteen
`ExoticS4.Lib.Movie` leaves simultaneously (Paper F l.582–601, 692–713). -/
theorem exists_grand_framedTubeCutCollarTransportSystem
    {E H B F V : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    [TopologicalSpace B] [ChartedSpace H B] [IsManifold I ∞ B]
    [TopologicalSpace.PseudoMetrizableSpace B] [CompactSpace B] [Nonempty B]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {S : TopologicalSpace.Opens ℝ} {q : ℝ × B → V} {N : ℝ × V → F}
    {l a b r : ℝ} (hla : l < a) (hab : a ≤ b) (hbr : b < r) (hS : Icc l r ⊆ S)
    (hq : Manifold.IsSmoothEmbedding (𝓘(ℝ, ℝ).prod I)
      (𝓘(ℝ, ℝ).prod 𝓘(ℝ, V)) ∞ (fun p : S × B => (p.1, q (p.1, p.2))))
    {O : Set (S × V)} (hO : IsOpen O)
    (hqO : ∀ p : S × B, (p.1, q (p.1, p.2)) ∈ O)
    (hN : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, V)) 𝓘(ℝ, F) ∞
      (fun p : S × V => N (p.1, p.2)) O)
    (hzero : ∀ p : S × B, N (p.1, q (p.1, p.2)) = 0)
    (hreg : ∀ p : S × B, IsRegularPoint (𝓘(ℝ, ℝ).prod 𝓘(ℝ, V)) 𝓘(ℝ, F)
      (fun z : S × V => N (z.1, z.2)) (p.1, q (p.1, p.2)))
    (hdim : Module.finrank ℝ E + Module.finrank ℝ F = Module.finrank ℝ V)
    {C : Set V} (hC : IsClosed C) (hOC : ∀ p ∈ O, p.2 ∉ C)
    {X : ClosedSmooth4} {HF : FramedLink → Type} {o : X.Orientation}
    {c : SurfaceData X} (Fl : Filling HF X o c)
    {β : E4 → X} (hβ : IsBallChart o β)
    (clear : Disjoint (β '' sphere (0 : E4) 1) (closedInputRegion Fl))
    {Brel : Type} [TopologicalSpace Brel] [ChartedSpace (Fin 2 → ℝ) Brel]
    [IsManifold 𝓘(ℝ, Fin 2 → ℝ) ∞ Brel] [Nonempty Brel]
    {qrel : Brel → E4}
    (hqrel : Manifold.IsSmoothEmbedding 𝓘(ℝ, Fin 2 → ℝ) (𝓡 4) ∞ qrel)
    {Arel : Brel → E4 →L[ℝ] E2}
    (hArel : ContMDiff 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ, E4 →L[ℝ] E2) ∞ Arel)
    (hAtan : ∀ x, (Arel x).comp (mvfderiv 𝓘(ℝ, Fin 2 → ℝ) qrel x) = 0)
    (hAsurj : ∀ x, Surjective (Arel x))
    {Orel Vrel Krel : Set E4} (hOrel : IsOpen Orel) (hqOrel : range qrel ⊆ Orel)
    (hVrel : IsOpen Vrel) (hKrel : IsClosed Krel) (hKVrel : Krel ⊆ Vrel)
    {Prel : E4 → E2} (hPrel : ContDiffOn ℝ ∞ Prel (Orel ∩ Vrel))
    (hPArel : ∀ x, qrel x ∈ Vrel → Prel (qrel x) = 0 ∧ fderiv ℝ Prel (qrel x) = Arel x)
    (height : X → ℝ) (hh : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ height)
    (hhreg : IsRegularValue (𝓡 4) 𝓘(ℝ, ℝ) height 0)
    (hcut : (height ⁻¹' {0}).Nonempty)
    (ht : ∀ x ∈ Fl.surface.carrier, height x = 0 →
      Surjective ((mfderiv (𝓡 4) 𝓘(ℝ, E2) Fl.surface.f x).prod
        (mfderiv (𝓡 4) 𝓘(ℝ, ℝ) height x)))
    {k : ℕ} (normal : X → Fin k → ℝ)
    (hn : ContMDiff (𝓡 4) 𝓘(ℝ, Fin k → ℝ) ∞ normal)
    (hnreg : IsRegularValue (𝓡 4) 𝓘(ℝ, Fin k → ℝ) normal 0)
    (hncut : (normal ⁻¹' {0}).Nonempty) (hk : k ≤ 4)
    (hnt : ∀ x ∈ Fl.surface.carrier, normal x = 0 →
      IsRegularPoint (𝓡 4) 𝓘(ℝ, E2 × (Fin k → ℝ))
        (fun y => (Fl.surface.f y, normal y)) x)
    {A : Set X} (hA : IsOpen A) (hKA : normal ⁻¹' {0} ⊆ A)
    {D G P EM HM M BM : Type*}
    [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
    [TopologicalSpace G] {J : ModelWithCorners ℝ D G}
    [TopologicalSpace P] [ChartedSpace G P] [IsManifold J ∞ P]
    [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
    [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM} [IM.Boundaryless]
    [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M] [LindelofSpace M]
    [TopologicalSpace BM]
    (cutHeight cutoff : X → ℝ) (hch : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ cutHeight)
    (hcc : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ cutoff) (hcutoff : ∀ x, 0 ≤ cutoff x)
    (cutLevel : ℝ) (hcutLevel : IsRegularValue (𝓡 4) 𝓘(ℝ, ℝ) cutHeight cutLevel)
    (sheet : P × M → X) (hsheet : ContMDiff (J.prod IM) (𝓡 4) ∞ sheet)
    (balls : P × BM → X) (hballs : Continuous balls)
    {K : Set M} (hK : IsCompact K) {L : Set BM} (hL : IsCompact L)
    {T : Set P} (hT : IsCompact T)
    (hι : ∀ p ∈ T, Manifold.IsSmoothEmbedding IM (𝓡 4) ∞ (fun x => sheet (p, x)))
    (framing : P → X → E2)
    (hproduct : ∀ p ∈ T, ∀ x, cutoff (sheet (p, x)) = 0 →
      cutHeight (sheet (p, x)) = cutLevel →
      HasHeightProductGerm cutHeight (range fun y => sheet (p, y))
        (framing p) (sheet (p, x)))
    (hclear : ∀ p ∈ T, ∀ x ∈ L, cutHeight (balls (p, x)) ≠ cutLevel)
    {rcut : ℝ} (hrcut : 0 < rcut) :
    letI := regularLevelChartedSpace (fun x _ => (hh x).of_le (by simp)) hhreg
      (show Module.finrank ℝ E4 - Module.finrank ℝ ℝ = 3 by simp)
    letI := regularLevelChartedSpace (fun x _ => (hn x).of_le (by simp)) hnreg
      (show Module.finrank ℝ E4 - Module.finrank ℝ (Fin k → ℝ) = 4 - k by simp)
    Nonempty (FramedTubeCutCollarTransportSystem (I := I) (J := J) (IM := IM)
      q N O C l a b r hS Fl β qrel Arel Prel Krel height normal A
      cutHeight cutoff cutLevel sheet balls K L T rcut) := by
  let := regularLevelChartedSpace (fun x _ => (hh x).of_le (by simp)) hhreg
    (show Module.finrank ℝ E4 - Module.finrank ℝ ℝ = 3 by simp)
  let := regularLevelChartedSpace (fun x _ => (hn x).of_le (by simp)) hnreg
    (show Module.finrank ℝ E4 - Module.finrank ℝ (Fin k → ℝ) = 4 - k by simp)
  obtain ⟨pTube, ε, fTrans, tClock, hε, hdisc, -, -, -, -, hgerm⟩ :=
    exists_parameterTube_and_framedSpatialSuspension hla hab hbr hS
      hq hO hqO hN hzero hreg hdim hC hOC
  obtain ⟨cont⟩ := exists_regularContinuation Fl.isFramedSurface
  obtain ⟨relTube⟩ := exists_relativeFramedTube hqrel hArel hAtan hAsurj
    hOrel hqOrel hVrel hKrel hKVrel hPrel hPArel
  obtain ⟨cutRetr⟩ := exists_framedCutRetractionData Fl.surface
    Fl.isFramedSurface height hh hhreg ht
  obtain ⟨cutColl⟩ := exists_framedCutCollarData Fl.surface Fl.isFramedSurface
    height hh hhreg hcut ht
  obtain ⟨cutRefl⟩ := exists_framedCutReflectionData Fl.surface
    Fl.isFramedSurface height hh hhreg hcut ht
  obtain ⟨cornColl⟩ := exists_framedCornerCollarData Fl.surface
    Fl.isFramedSurface normal hn hnreg hncut hk hnt hA hKA
  obtain ⟨presCov⟩ := exists_prescribedCutCoverData_of_heightProduct
    cutHeight cutoff hch hcc hcutoff cutLevel hcutLevel sheet hsheet
    balls hballs hK hL hT hι framing hproduct hclear hrcut
  obtain ⟨rShell⟩ := exists_readingShellData Fl hβ clear
  obtain ⟨rSphere⟩ := exists_transverseReadingSphereData Fl le_rfl
    rShell.one_lt_outerRadius rShell.isOpen_chartDomain rShell.closedBall_subset
    rShell.injOn (fun z hz => (rShell.localDiffeo z hz).1) rShell.annulus_clear
  obtain ⟨oColl⟩ := exists_outerReadingCollar_of_ballChart Fl hβ clear
  exact ⟨⟨
    ⟨pTube, ε, hε, hdisc, FillingRadialCollarAtlas.ofFilling Fl, cont, relTube⟩,
    ⟨cutRetr, cutColl, cutRefl, cornColl, presCov⟩,
    ⟨rShell, rSphere, oColl, tClock, fTrans, hgerm⟩⟩⟩

end GrandUnification

end ExoticS4.Lib.Movie.FramedTubeCutCollarTransportAssembly
