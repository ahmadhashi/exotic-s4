/-
Unified pure-library assembly of framed spherical-link charts, circle parametrizations,
framing-and-radius orientations, quantitative link stability, radial normal-gauge algebra,
phase extensions, integer twists, stereographic pole-chart groupoids, quaternionic pole paths,
connecting placements, positive meridional disks, fixed-vs-carried framing comparisons, and
labelled pole-collar readings (Paper F §1–2 l.582–601, 1272–1282, 1756–1762; MWW §4.2,
Definition 4.10, Lemma 4.11; Design B).
-/
module

public import ExoticS4.Lib.Movie.LinkCharts
public import ExoticS4.Lib.Movie.LinkCircles
public import ExoticS4.Lib.Movie.LinkOrientation
public import ExoticS4.Lib.Movie.LinkPole
public import ExoticS4.Lib.Movie.LinkGaugeExtension
public import ExoticS4.Lib.Movie.LinkTwist
public import ExoticS4.Lib.Movie.LinkStability
public import ExoticS4.Lib.Movie.NormalGauge
public import ExoticS4.Lib.Movie.ConnectingPoles
public import ExoticS4.Lib.Movie.LabelPoleCollar
public import ExoticS4.Lib.Movie.PolePath
public import ExoticS4.Lib.Movie.PolePlacement
public import ExoticS4.Lib.Movie.PoleFramingComparison
public import ExoticS4.Lib.Movie.PoleMeridian
public import ExoticS4.Lib.Movie.PoleReading

/-!
# Spherical Link, Pole Framing & Collar Reading Assembly

This pure-library assembly unifies fifteen `ExoticS4.Lib.Movie` leaf modules into five cohesive
mathematical layers and three flagship cross-leaf theorems:

1. **Framed spherical-link charts, orientation, circle parametrization & quantitative stability:**
   Unifies `LinkCharts`, `LinkOrientation`, `LinkCircles`, and `LinkStability` into
   `FramedLinkComponentPackage` and `LinkDisplacementBound`, characterizing the exact radial and
   normal-kernel splitting of `linkNormalDerivative`, smooth ambient circle embeddings with tangent
   range equal to `ker (linkNormalDerivative L x)`, finite component decompositions, scaling/sum/
   reverse stability bounds (`c < 1/2 ↦ c / (1 - c) < 1`), and compactly supported ambient
   diffeotopy extensions on `linkSupport L`, `linkComponent L x`, `Circle`, and `p.support`.

2. **Normal-gauge group algebra, reframing invariance, phase extension & integer twists:**
   Unifies `NormalGauge`, `LinkTwist`, and `LinkGaugeExtension` (crossed with `LinkCharts`,
   `LinkOrientation`, `LinkPole`, and `PoleMeridian`) into a full group/action calculus on
   `NormalGauge L` (`one`, `const`, `mul`, `inv`, `div`, `unitPhase`, `onReframe`, `zpow`,
   `twist`), proving exact invariance of `linkSupport`, `ker (linkNormalDerivative)`, intrinsic
   kernel orientation `linkKernelOrientationAt`, admissible poles, and `PositiveMeridianDisk`
   positivity under arbitrary normal gauges and integer twists, together with `ExtendedPhaseGauge`
   and `AxisTwistPackage` (degree-`n` rotation loops and homotopy invariance).

3. **Stereographic pole-chart groupoid, pole placements, quaternionic paths & framed transport:**
   Unifies `LinkPole`, `PolePlacement`, `PolePath`, and `ConnectingPoles` into the stereographic
   diffeomorphism groupoid (`refl`, `symm`, `trans`, transition differential invertibility and
   cocycle), the `PolePlacement` groupoid (`refl`, `symm`, `comp`, `restrict`), quaternionic
   orientation-preserving path lifts, and `ConnectingPolePlacement`, yielding compactly supported
   framed `SpatialTransport` realizations with canonical bounded-ball avoided exteriors.

4. **Positive meridional disks, same-pole axis groupoid, framing comparison & signed coherence:**
   Unifies `PoleMeridian` and `PoleFramingComparison` into `MeridianLoopPackage`, the
   `samePoleAxes` groupoid (`refl`, `symm`, `trans`, return-slice identity), `FrameOnlyTurnPackage`
   (identifying fixed and carried traces, product carriers, and return-slice equations), and
   `SignedFrameOnlyComparisonPackage` (common product reference, signed homotopy comparison, and
   shifted reversible meridian-turn cancellation).

5. **Labelled pole collars, placed filling transport, Design B readings & master assembly:**
   Unifies `LabelPoleCollar` and `PoleReading` with all thirteen geometric leaves into
   `PlacedPoleProductReading`, `EndpointPoleCollarReading`, `DesignBEndpointPolePackage`,
   two-pole transition coherence across `poleProductChart`, `SphericalLinkCompletePackage`, and
   three flagship cross-leaf master theorems.
-/

@[expose] public noncomputable section

namespace ExoticS4.Movie.SphericalLinkPoleFramingReadingAssembly

open Filter Function Metric Set TauCeti
open ExoticS4.Movie
open scoped BigOperators ContDiff ContinuousMap Manifold Topology

local instance : Fact (Module.finrank ℝ E4 = 3 + 1) := ⟨by simp⟩

local notation "Sphere" => sphere (0 : E4) 1
local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "AllTimes" => (⊤ : TopologicalSpace.Opens ℝ)

/-! ### Section 1: Framed Spherical Link Geometry, Orientation, Circles & Quantitative Stability -/

section LinkGeometryAndStability

variable (L : FramedLink)

/-- Every point on `linkSupport L` has unit norm (F l.582–586). -/
theorem norm_eq_one_of_mem_linkSupport {y : E4} (hy : y ∈ linkSupport L) : ‖y‖ = 1 := by
  simpa only [mem_sphere, dist_zero_right] using hy.2

/-- Every point on `linkSupport L` is nonzero (F l.582–586). -/
theorem ne_zero_of_mem_linkSupport {y : E4} (hy : y ∈ linkSupport L) : y ≠ 0 :=
  fun h => L.zero_notMem (h ▸ hy.1)

/-- On `linkSupport L`, the combined defining equation evaluates to `(0, 1)` (F l.582–586). -/
theorem linkEquation_eq_of_mem_linkSupport {y : E4} (hy : y ∈ linkSupport L) :
    linkEquation L y = (0, 1) := by
  simp [linkEquation, L.f_eq_zero y hy.1, norm_eq_one_of_mem_linkSupport L hy]

/-- Explicit formula for the ordered normal-and-radius differential at a link point
(F l.582–586, 590–591). -/
theorem linkNormalDerivative_apply (x : linkSupport L) (v : E4) :
    linkNormalDerivative L x v = (fderiv ℝ L.f x v, 2 * inner ℝ (x : E4) v) := by
  have hmf : linkNormalDerivative L x = fderiv ℝ (linkEquation L) (x : E4) := by
    ext w <;> simp only [linkNormalDerivative, mfderiv_eq_fderiv] <;> rfl
  rw [hmf, (hasFDerivAt_linkEquation L x.property.1).fderiv]
  simp [innerSL_apply_apply]

/-- The ordered normal-and-radius differential sends the unit radial vector `(x : E4)` to `(0, 2)`
(F l.590–591). -/
theorem linkNormalDerivative_radial (x : linkSupport L) :
    linkNormalDerivative L x (x : E4) = (0, 2) := by
  rw [linkNormalDerivative_apply, framedLink_fderiv_radial L x.property.1,
    real_inner_self_eq_norm_sq, norm_eq_one_of_mem_linkSupport L x.property]
  norm_num

/-- Exact characterization of the ambient tangent kernel of `linkNormalDerivative L x`: a vector
lies in the kernel iff it is killed by `fderiv ℝ L.f x` and is orthogonal to the radial vector `x`
(F l.582–586, 590–591). -/
theorem mem_ker_linkNormalDerivative_iff (x : linkSupport L) (v : E4) :
    v ∈ (linkNormalDerivative L x).ker ↔ fderiv ℝ L.f x v = 0 ∧ inner ℝ (x : E4) v = 0 := by
  rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, linkNormalDerivative_apply, Prod.mk_eq_zero]
  simp

/-- The unit radial vector never lies in the link tangent kernel (F l.590–591). -/
theorem radial_notMem_ker_linkNormalDerivative (x : linkSupport L) :
    (x : E4) ∉ (linkNormalDerivative L x).ker := by
  intro h
  have h0 : linkNormalDerivative L x (x : E4) = 0 := LinearMap.mem_ker.mp h
  have hrad := linkNormalDerivative_radial L x
  rw [h0] at hrad
  exact absurd (congrArg Prod.snd hrad) (by norm_num)

/-- Every ambient tangent vector to `linkSupport L` is orthogonal to the unit sphere radius
(F l.582–586). -/
theorem linkInclusionDerivative_inner_self_eq_zero (x : linkSupport L)
    (v : letI := framedLinkChartedSpace L; TangentSpace 𝓘(ℝ, Fin 1 → ℝ) x) :
    inner ℝ (x : E4) (linkInclusionDerivative L x v) = 0 := by
  have hmem : linkInclusionDerivative L x v ∈ (linkNormalDerivative L x).ker := by
    rw [← range_linkInclusionDerivative L x]
    exact ⟨v, rfl⟩
  exact ((mem_ker_linkNormalDerivative_iff L x _).mp hmem).2

/-- Every ambient tangent vector to `linkSupport L` lies in `ker (fderiv ℝ L.f x)` (F l.582–586). -/
theorem linkInclusionDerivative_fderiv_eq_zero (x : linkSupport L)
    (v : letI := framedLinkChartedSpace L; TangentSpace 𝓘(ℝ, Fin 1 → ℝ) x) :
    fderiv ℝ L.f x (linkInclusionDerivative L x v) = 0 := by
  have hmem : linkInclusionDerivative L x v ∈ (linkNormalDerivative L x).ker := by
    rw [← range_linkInclusionDerivative L x]
    exact ⟨v, rfl⟩
  exact ((mem_ker_linkNormalDerivative_iff L x _).mp hmem).1

/-- Membership in `linkComponent L x` is membership in `connectedComponent x` (F l.582–586). -/
theorem mem_linkComponent_iff (x y : linkSupport L) :
    y ∈ linkComponent L x ↔ y ∈ connectedComponent x := Iff.rfl

/-- Two points in the same `linkComponent` determine the exact same component open set
(F l.582–586). -/
theorem linkComponent_eq_of_mem {x y : linkSupport L} (hy : y ∈ linkComponent L x) :
    linkComponent L y = linkComponent L x := by
  ext z
  change z ∈ connectedComponent y ↔ z ∈ connectedComponent x
  rw [connectedComponent_eq hy]

/-- Distinct connected components of `linkSupport L` are disjoint (F l.582–586). -/
theorem linkComponent_disjoint_of_ne {x y : linkSupport L}
    (hne : linkComponent L x ≠ linkComponent L y) :
    Disjoint (linkComponent L x : Set (linkSupport L)) (linkComponent L y : Set (linkSupport L)) :=
  Set.disjoint_left.mpr fun z hzx hzy => hne <| by
    have hx : linkComponent L z = linkComponent L x := linkComponent_eq_of_mem L hzx
    have hy : linkComponent L z = linkComponent L y := linkComponent_eq_of_mem L hzy
    exact hx.symm.trans hy

/-- The family of `linkComponent L x` covers the entire spherical link (F l.582–586). -/
theorem iUnion_linkComponent_eq_univ :
    (⋃ x : linkSupport L, (linkComponent L x : Set (linkSupport L))) = univ := by
  ext y
  exact ⟨fun _ => mem_univ y, fun _ => mem_iUnion.mpr ⟨y, mem_connectedComponent⟩⟩

/-- Bundled smooth, oriented circle-parametrization package for a connected component of an actual
framed spherical link `L` through a basepoint `x : linkSupport L` (F l.582–586, 590–591). -/
structure FramedLinkComponentPackage (L : FramedLink) (x : linkSupport L) where
  /-- Positively oriented smooth diffeomorphism from `Circle` onto the component. -/
  param :
    letI := linkComponentChartedSpace L x
    Circle ≃ₘ^∞⟮𝓡 1, 𝓘(ℝ, Fin 1 → ℝ)⟯ (linkComponent L x)
  /-- The basepoint `1 : Circle` maps to the chosen point `x`. -/
  param_one : param 1 = ⟨x, mem_connectedComponent⟩
  /-- The parametrization preserves the framing-and-radius kernel orientation at every point. -/
  orientationPreserving :
    letI := linkComponentChartedSpace L x
    letI := isManifold_linkComponent L x
    ∀ z, TauCeti.Manifold.Orientation.IsOrientationPreservingAt circleOrientation
      (linkComponentOrientation L x) param z

namespace FramedLinkComponentPackage

variable {L : FramedLink} {x : linkSupport L}

/-- Every point of every framed spherical link admits a `FramedLinkComponentPackage`
(F l.582–586, 590–591). -/
theorem exists_at (L : FramedLink) (x : linkSupport L) :
    Nonempty (FramedLinkComponentPackage L x) := by
  let := linkComponentChartedSpace L x
  let := isManifold_linkComponent L x
  obtain ⟨e, h1, hor⟩ := exists_circleParametrization L x
  exact ⟨⟨e, h1, hor⟩⟩

/-- Canonical choice of `FramedLinkComponentPackage L x`. -/
def ofPoint (L : FramedLink) (x : linkSupport L) : FramedLinkComponentPackage L x :=
  Classical.choice (exists_at L x)

/-- The parametrized circle curve in ambient four-space `E4` (F l.582–586). -/
def ambientCurve (P : FramedLinkComponentPackage L x) (z : Circle) : E4 :=
  linkComponentInclusion L x (P.param z)

/-- At `1 : Circle`, the ambient curve passes through `x` (F l.582–586). -/
@[simp] theorem ambientCurve_one (P : FramedLinkComponentPackage L x) :
    P.ambientCurve 1 = (x : E4) := by
  simp [ambientCurve, linkComponentInclusion, P.param_one]

/-- Every point of the ambient curve lies on `linkSupport L` (F l.582–586). -/
theorem ambientCurve_mem_linkSupport (P : FramedLinkComponentPackage L x) (z : Circle) :
    P.ambientCurve z ∈ linkSupport L :=
  (P.param z : linkSupport L).property

/-- Every point of the ambient curve lies on the unit sphere (F l.582–586). -/
theorem ambientCurve_norm_eq_one (P : FramedLinkComponentPackage L x) (z : Circle) :
    ‖P.ambientCurve z‖ = 1 :=
  norm_eq_one_of_mem_linkSupport L (P.ambientCurve_mem_linkSupport z)

/-- The defining germ vanishes along the entire ambient circle curve (F l.582–586). -/
theorem ambientCurve_f_eq_zero (P : FramedLinkComponentPackage L x) (z : Circle) :
    L.f (P.ambientCurve z) = 0 :=
  L.f_eq_zero _ (P.ambientCurve_mem_linkSupport z).1

/-- The combined spherical defining equation equals `(0, 1)` along the ambient curve
(F l.582–586). -/
theorem ambientCurve_linkEquation (P : FramedLinkComponentPackage L x) (z : Circle) :
    linkEquation L (P.ambientCurve z) = (0, 1) :=
  linkEquation_eq_of_mem_linkSupport L (P.ambientCurve_mem_linkSupport z)

/-- The ambient circle curve is a smooth embedding `Circle → E4` (F l.582–586). -/
theorem isSmoothEmbedding_ambientCurve (P : FramedLinkComponentPackage L x) :
    Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 4) ∞ P.ambientCurve := by
  let := linkComponentChartedSpace L x
  let := isManifold_linkComponent L x
  have hcomp : P.ambientCurve = linkComponentInclusion L x ∘ P.param := rfl
  have hs : ContMDiff (𝓡 1) (𝓡 4) ∞ P.ambientCurve :=
    (isSmoothEmbedding_linkComponent L x).contMDiff.comp P.param.contMDiff
  refine ⟨hs.isImmersion_of_injective_mfderiv (by simp) fun z => ?_,
    (isSmoothEmbedding_linkComponent L x).isEmbedding.comp P.param.toHomeomorph.isEmbedding⟩
  rw [hcomp, mfderiv_comp z
    ((isSmoothEmbedding_linkComponent L x).contMDiff.mdifferentiableAt (by simp))
    (P.param.contMDiff.mdifferentiableAt (by simp))]
  exact ((isSmoothEmbedding_linkComponent L x).isImmersion.mfderiv_injective (by simp)
    (P.param z)).comp ((P.param.isLocalDiffeomorph z).isInvertible_mfderiv (by simp)).injective

/-- The ambient circle curve is smooth (F l.582–586). -/
theorem contMDiff_ambientCurve (P : FramedLinkComponentPackage L x) :
    ContMDiff (𝓡 1) (𝓡 4) ∞ P.ambientCurve :=
  P.isSmoothEmbedding_ambientCurve.contMDiff

/-- The ambient circle curve is injective (F l.582–586). -/
theorem injective_ambientCurve (P : FramedLinkComponentPackage L x) :
    Injective P.ambientCurve :=
  P.isSmoothEmbedding_ambientCurve.isEmbedding.injective

/-- The range of the ambient circle curve equals the ambient image of `linkComponent L x`
(F l.582–586). -/
theorem range_ambientCurve (P : FramedLinkComponentPackage L x) :
    range P.ambientCurve = Subtype.val '' (linkComponent L x : Set (linkSupport L)) := by
  let := linkComponentChartedSpace L x
  ext y
  constructor
  · rintro ⟨z, rfl⟩
    exact ⟨(P.param z : linkSupport L), (P.param z).property, rfl⟩
  · rintro ⟨u, hu, rfl⟩
    refine ⟨P.param.symm ⟨u, hu⟩, ?_⟩
    simp [ambientCurve, linkComponentInclusion]

/-- The ambient range of the circle parametrization is compact (F l.582–586). -/
theorem isCompact_range_ambientCurve (P : FramedLinkComponentPackage L x) :
    IsCompact (range P.ambientCurve) :=
  isCompact_range P.contMDiff_ambientCurve.continuous

/-- The ambient range of the circle parametrization is connected (F l.582–586). -/
theorem isConnected_range_ambientCurve (P : FramedLinkComponentPackage L x) :
    IsConnected (range P.ambientCurve) :=
  isConnected_range P.contMDiff_ambientCurve.continuous

/-- The ambient differential of `ambientCurve` is injective at every point of `Circle`
(F l.582–586). -/
theorem mfderiv_ambientCurve_injective (P : FramedLinkComponentPackage L x) (z : Circle) :
    Injective (mfderiv (𝓡 1) (𝓡 4) P.ambientCurve z) :=
  P.isSmoothEmbedding_ambientCurve.isImmersion.mfderiv_injective (by simp) z

/-- At every point `z : Circle`, the tangent range of `P.ambientCurve` in `E4` equals the exact
framing-and-radius kernel `(linkNormalDerivative L (P.param z)).ker` (F l.582–586, 590–591). -/
theorem range_mfderiv_ambientCurve (P : FramedLinkComponentPackage L x) (z : Circle) :
    (mfderiv (𝓡 1) (𝓡 4) P.ambientCurve z).range =
      (linkNormalDerivative L (P.param z : linkSupport L)).ker := by
  let := framedLinkChartedSpace L
  let := isManifold_framedLink L
  let := linkComponentChartedSpace L x
  let := isManifold_linkComponent L x
  have hcomp : P.ambientCurve =
      (Subtype.val : linkSupport L → E4) ∘
        ((Subtype.val : linkComponent L x → linkSupport L) ∘ P.param) := rfl
  have hφ : ContMDiff (𝓡 1) 𝓘(ℝ, Fin 1 → ℝ) ∞
      ((Subtype.val : linkComponent L x → linkSupport L) ∘ P.param) :=
    contMDiff_subtypeVal.comp P.param.contMDiff
  have hmf : mfderiv (𝓡 1) (𝓡 4) P.ambientCurve z =
      (linkInclusionDerivative L (P.param z : linkSupport L)).comp
        (mfderiv (𝓡 1) 𝓘(ℝ, Fin 1 → ℝ)
          ((Subtype.val : linkComponent L x → linkSupport L) ∘ P.param) z) := by
    rw [hcomp]
    exact mfderiv_comp z
      ((isSmoothEmbedding_framedLink L).contMDiff.mdifferentiableAt (by simp))
      (hφ.mdifferentiableAt (by simp))
  have hle : (mfderiv (𝓡 1) (𝓡 4) P.ambientCurve z).range ≤
      (linkNormalDerivative L (P.param z : linkSupport L)).ker := by
    rintro w ⟨v, rfl⟩
    rw [hmf]
    change (linkInclusionDerivative L (P.param z : linkSupport L))
      ((mfderiv (𝓡 1) 𝓘(ℝ, Fin 1 → ℝ)
        ((Subtype.val : linkComponent L x → linkSupport L) ∘ P.param) z) v) ∈ _
    rw [← range_linkInclusionDerivative L]
    exact ⟨_, rfl⟩
  let _ : FiniteDimensional ℝ (TangentSpace (𝓡 4) (P.ambientCurve z)) :=
    inferInstanceAs (FiniteDimensional ℝ E4)
  refine Submodule.eq_of_le_of_finrank_eq (K := ℝ) (V := E4) hle ?_
  have hfin1 : Module.finrank ℝ (mfderiv (𝓡 1) (𝓡 4) P.ambientCurve z).range = 1 := by
    rw [LinearMap.finrank_range_of_inj (P.mfderiv_ambientCurve_injective z)]
    change Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)) = 1
    simp
  exact hfin1.trans (finrank_linkNormalDerivative_ker L _).symm

end FramedLinkComponentPackage

/-- Every framed spherical link admits a finite family of positively oriented circle
parametrizations indexed by `ConnectedComponents (linkSupport L)` whose ambient curves partition
`linkSupport L` (F l.582–586, 590–591). -/
theorem exists_finite_component_parametrization (L : FramedLink) :
    Finite (ConnectedComponents (linkSupport L)) ∧
      ∃ (rep : ConnectedComponents (linkSupport L) → linkSupport L)
        (pkg : ∀ c, FramedLinkComponentPackage L (rep c)),
        (∀ c, ConnectedComponents.mk (rep c) = c) ∧
        (⋃ c, range (pkg c).ambientCurve) = linkSupport L ∧
        ∀ c₁ c₂, c₁ ≠ c₂ →
          Disjoint (range (pkg c₁).ambientCurve) (range (pkg c₂).ambientCurve) := by
  refine ⟨finite_connectedComponents_linkSupport L, ?_⟩
  choose rep hrep using ConnectedComponents.surjective_coe (α := linkSupport L)
  refine ⟨rep, fun c => FramedLinkComponentPackage.ofPoint L (rep c), hrep, ?_, ?_⟩
  · ext y
    constructor
    · rintro ⟨_, ⟨c, rfl⟩, z, rfl⟩
      exact (FramedLinkComponentPackage.ofPoint L (rep c)).ambientCurve_mem_linkSupport z
    · intro hy
      let u : linkSupport L := ⟨y, hy⟩
      let c := ConnectedComponents.mk u
      have hu : u ∈ linkComponent L (rep c) := by
        change u ∈ connectedComponent (rep c)
        exact connectedComponent_eq_iff_mem.mp (ConnectedComponents.coe_eq_coe.mp (hrep c).symm)
      rw [mem_iUnion]
      refine ⟨c, ?_⟩
      rw [(FramedLinkComponentPackage.ofPoint L (rep c)).range_ambientCurve]
      exact ⟨u, hu, rfl⟩
  · intro c₁ c₂ hne
    rw [(FramedLinkComponentPackage.ofPoint L (rep c₁)).range_ambientCurve,
      (FramedLinkComponentPackage.ofPoint L (rep c₂)).range_ambientCurve]
    refine Set.disjoint_image_of_injective Subtype.val_injective ?_
    apply linkComponent_disjoint_of_ne L
    intro heq
    apply hne
    have hmem : rep c₁ ∈ linkComponent L (rep c₂) := by
      rw [← heq]
      exact mem_connectedComponent
    rw [← hrep c₁, ← hrep c₂, ConnectedComponents.coe_eq_coe]
    exact (connectedComponent_eq hmem).symm

/-- Quantitative source-level displacement bound for a compact smooth embedding `f : M → V`,
packaging uniform chord and tangent contraction constants strictly below `1` (F l.582–586,
596–601). -/
structure LinkDisplacementBound {E V H M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [CompactSpace M]
    (f u : M → V) where
  /-- The base map is a smooth embedding. -/
  isSmoothEmbedding : Manifold.IsSmoothEmbedding I 𝓘(ℝ, V) ∞ f
  /-- The displacement field is smooth on the source manifold. -/
  smooth : ContMDiff I 𝓘(ℝ, V) ∞ u
  /-- The uniform contraction constant `c < 1`. -/
  bound : ℝ
  /-- Strict sub-unit contraction hypothesis. -/
  bound_lt_one : bound < 1
  /-- Global chord control on all pairs of source points (including distinct components). -/
  chord : ∀ x y, ‖u x - u y‖ ≤ bound * ‖f x - f y‖
  /-- Pointwise differential control on all tangent vectors. -/
  tangent : ∀ x v, ‖mvfderiv I u x v‖ ≤ bound * ‖mvfderiv I f x v‖

namespace LinkDisplacementBound

variable {E V H M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M]

/-- The zero displacement trivially satisfies the quantitative bound with constant `0`. -/
def zero {f : M → V} (hf : Manifold.IsSmoothEmbedding I 𝓘(ℝ, V) ∞ f) :
    LinkDisplacementBound (I := I) f 0 where
  isSmoothEmbedding := hf
  smooth := contMDiff_const
  bound := 0
  bound_lt_one := zero_lt_one
  chord x y := by simp
  tangent x v := by
    have h0 : mvfderiv I (fun _ : M => (0 : V)) x = 0 := mvfderiv_const (0 : V)
    change ‖mvfderiv I (fun _ : M => (0 : V)) x v‖ ≤ _
    simp [h0]

/-- Scaling a bounded displacement by any scalar `s` with `|s| ≤ 1` preserves the quantitative
bound with constant `|s| * max B.bound 0 < 1` (F l.596–601). -/
def scale {f u : M → V} (B : LinkDisplacementBound (I := I) f u)
    (s : ℝ) (hs : |s| ≤ 1) : LinkDisplacementBound (I := I) f (fun x => s • u x) where
  isSmoothEmbedding := B.isSmoothEmbedding
  smooth := (contMDiff_const : ContMDiff I 𝓘(ℝ) ∞ (fun _ : M => s)).smul B.smooth
  bound := |s| * max B.bound 0
  bound_lt_one := by
    have hmax : max B.bound 0 < 1 := max_lt B.bound_lt_one zero_lt_one
    have hnn : 0 ≤ max B.bound 0 := le_max_right _ _
    calc
      |s| * max B.bound 0 ≤ 1 * max B.bound 0 := mul_le_mul_of_nonneg_right hs hnn
      _ = max B.bound 0 := one_mul _
      _ < 1 := hmax
  chord x y := by
    rw [← smul_sub, norm_smul, Real.norm_eq_abs]
    calc
      |s| * ‖u x - u y‖ ≤ |s| * (B.bound * ‖f x - f y‖) :=
        mul_le_mul_of_nonneg_left (B.chord x y) (abs_nonneg s)
      _ ≤ |s| * (max B.bound 0 * ‖f x - f y‖) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)) (abs_nonneg s)
      _ = |s| * max B.bound 0 * ‖f x - f y‖ := by ring
  tangent x v := by
    change ‖mvfderiv I (s • u) x v‖ ≤ _
    rw [mvfderiv_const_smul_field, smul_apply, norm_smul, Real.norm_eq_abs]
    calc
      |s| * ‖mvfderiv I u x v‖ ≤ |s| * (B.bound * ‖mvfderiv I f x v‖) :=
        mul_le_mul_of_nonneg_left (B.tangent x v) (abs_nonneg s)
      _ ≤ |s| * (max B.bound 0 * ‖mvfderiv I f x v‖) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)) (abs_nonneg s)
      _ = |s| * max B.bound 0 * ‖mvfderiv I f x v‖ := by ring

/-- Summing two displacements whose contraction constants sum to strictly less than `1` preserves
the quantitative stability bound (F l.596–601). -/
def add {f u₁ u₂ : M → V} (B₁ : LinkDisplacementBound (I := I) f u₁)
    (B₂ : LinkDisplacementBound (I := I) f u₂) (hsum : B₁.bound + B₂.bound < 1) :
    LinkDisplacementBound (I := I) f (fun x => u₁ x + u₂ x) where
  isSmoothEmbedding := B₁.isSmoothEmbedding
  smooth := B₁.smooth.add B₂.smooth
  bound := B₁.bound + B₂.bound
  bound_lt_one := hsum
  chord x y := by
    have heq : (u₁ x + u₂ x) - (u₁ y + u₂ y) = (u₁ x - u₁ y) + (u₂ x - u₂ y) := by abel
    rw [heq]
    calc
      ‖(u₁ x - u₁ y) + (u₂ x - u₂ y)‖ ≤ ‖u₁ x - u₁ y‖ + ‖u₂ x - u₂ y‖ := norm_add_le _ _
      _ ≤ B₁.bound * ‖f x - f y‖ + B₂.bound * ‖f x - f y‖ :=
        add_le_add (B₁.chord x y) (B₂.chord x y)
      _ = (B₁.bound + B₂.bound) * ‖f x - f y‖ := by ring
  tangent x v := by
    change ‖mvfderiv I (u₁ + u₂) x v‖ ≤ _
    rw [mvfderiv_add (B₁.smooth.mdifferentiableAt (by simp))
      (B₂.smooth.mdifferentiableAt (by simp)), add_apply]
    calc
      ‖mvfderiv I u₁ x v + mvfderiv I u₂ x v‖
          ≤ ‖mvfderiv I u₁ x v‖ + ‖mvfderiv I u₂ x v‖ := norm_add_le _ _
      _ ≤ B₁.bound * ‖mvfderiv I f x v‖ + B₂.bound * ‖mvfderiv I f x v‖ :=
        add_le_add (B₁.tangent x v) (B₂.tangent x v)
      _ = (B₁.bound + B₂.bound) * ‖mvfderiv I f x v‖ := by ring

/-- Every intermediate stage `f + t • u` for `‖t‖ ≤ 1` is a smooth embedding (F l.596–601). -/
theorem isSmoothEmbedding_at {f u : M → V} (B : LinkDisplacementBound (I := I) f u)
    {t : ℝ} (ht : ‖t‖ ≤ 1) :
    Manifold.IsSmoothEmbedding I 𝓘(ℝ, V) ∞ (fun x => f x + t • u x) :=
  isSmoothEmbedding_add_smul_of_bounds B.isSmoothEmbedding B.smooth B.bound_lt_one ht
    B.chord B.tangent

/-- The terminal perturbed map `f + u` is a smooth embedding (F l.596–601). -/
theorem isSmoothEmbedding_final {f u : M → V} (B : LinkDisplacementBound (I := I) f u) :
    Manifold.IsSmoothEmbedding I 𝓘(ℝ, V) ∞ (fun x => f x + u x) := by
  simpa using B.isSmoothEmbedding_at (t := 1) (by simp)

/-- Lower chord bound for the perturbed embedding `f + u`:
`(1 - B.bound) * ‖f x - f y‖ ≤ ‖(f x + u x) - (f y + u y)‖` (F l.596–601). -/
theorem chord_lower_bound {f u : M → V} (B : LinkDisplacementBound (I := I) f u) (x y : M) :
    (1 - B.bound) * ‖f x - f y‖ ≤ ‖(f x + u x) - (f y + u y)‖ := by
  have hsub : f x - f y = ((f x + u x) - (f y + u y)) - (u x - u y) := by abel
  have htri : ‖f x - f y‖ ≤ ‖(f x + u x) - (f y + u y)‖ + ‖u x - u y‖ := by
    calc
      ‖f x - f y‖ = ‖((f x + u x) - (f y + u y)) - (u x - u y)‖ := congrArg norm hsub
      _ ≤ ‖(f x + u x) - (f y + u y)‖ + ‖u x - u y‖ := norm_sub_le _ _
  have hch := B.chord x y
  linarith

/-- Lower tangent bound for the perturbed embedding `f + u`:
`(1 - B.bound) * ‖mvfderiv I f x v‖ ≤ ‖mvfderiv I (f + u) x v‖` (F l.596–601). -/
theorem tangent_lower_bound {f u : M → V} (B : LinkDisplacementBound (I := I) f u)
    (x : M) (v : TangentSpace I x) :
    (1 - B.bound) * ‖mvfderiv I f x v‖ ≤ ‖mvfderiv I (fun y => f y + u y) x v‖ := by
  change (1 - B.bound) * ‖mvfderiv I f x v‖ ≤ ‖mvfderiv I (f + u) x v‖
  rw [mvfderiv_add (B.isSmoothEmbedding.contMDiff.mdifferentiableAt (by simp))
    (B.smooth.mdifferentiableAt (by simp)), add_apply]
  have htri : ‖mvfderiv I f x v‖ ≤ ‖mvfderiv I f x v + mvfderiv I u x v‖ + ‖mvfderiv I u x v‖ := by
    have hsub : mvfderiv I f x v = (mvfderiv I f x v + mvfderiv I u x v) - mvfderiv I u x v := by
      abel
    calc
      ‖mvfderiv I f x v‖ = ‖(mvfderiv I f x v + mvfderiv I u x v) - mvfderiv I u x v‖ :=
        congrArg norm hsub
      _ ≤ ‖mvfderiv I f x v + mvfderiv I u x v‖ + ‖mvfderiv I u x v‖ := norm_sub_le _ _
  have htg := B.tangent x v
  linarith

/-- Sharp symmetry of quantitative displacement bounds: whenever `B.bound < 1 / 2`, the reverse
displacement `-u` from `f + u` back to `f` satisfies a strict quantitative bound with constant
`max B.bound 0 / (1 - max B.bound 0) < 1` (F l.596–601). -/
def symm {f u : M → V} (B : LinkDisplacementBound (I := I) f u) (hhalf : B.bound < 1 / 2) :
    LinkDisplacementBound (I := I) (fun x => f x + u x) (fun x => -u x) where
  isSmoothEmbedding := B.isSmoothEmbedding_final
  smooth := B.smooth.neg
  bound := max B.bound 0 / (1 - max B.bound 0)
  bound_lt_one := by
    have hmax : max B.bound 0 < 1 / 2 := max_lt hhalf (by norm_num)
    have hpos : 0 < 1 - max B.bound 0 := by linarith
    rw [div_lt_one hpos]
    linarith
  chord x y := by
    have hmax_le : B.bound ≤ max B.bound 0 := le_max_left _ _
    have hmax_lt : max B.bound 0 < 1 / 2 := max_lt hhalf (by norm_num)
    have hpos : 0 < 1 - max B.bound 0 := by linarith
    have hlow : (1 - max B.bound 0) * ‖f x - f y‖ ≤ ‖(f x + u x) - (f y + u y)‖ := by
      have h1 := B.chord_lower_bound x y
      have h2 : (1 - max B.bound 0) * ‖f x - f y‖ ≤ (1 - B.bound) * ‖f x - f y‖ :=
        mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      exact h2.trans h1
    have hneg : ‖-u x - -u y‖ = ‖u x - u y‖ := by
      rw [show -u x - -u y = -(u x - u y) by abel, norm_neg]
    rw [hneg, div_mul_eq_mul_div, le_div_iff₀ hpos]
    calc
      ‖u x - u y‖ * (1 - max B.bound 0)
          ≤ (max B.bound 0 * ‖f x - f y‖) * (1 - max B.bound 0) :=
        mul_le_mul_of_nonneg_right
          ((B.chord x y).trans (mul_le_mul_of_nonneg_right hmax_le (norm_nonneg _))) hpos.le
      _ = max B.bound 0 * ((1 - max B.bound 0) * ‖f x - f y‖) := by ring
      _ ≤ max B.bound 0 * ‖(f x + u x) - (f y + u y)‖ :=
        mul_le_mul_of_nonneg_left hlow (le_max_right _ _)
  tangent x v := by
    have hmax_le : B.bound ≤ max B.bound 0 := le_max_left _ _
    have hmax_lt : max B.bound 0 < 1 / 2 := max_lt hhalf (by norm_num)
    have hpos : 0 < 1 - max B.bound 0 := by linarith
    have hlow : (1 - max B.bound 0) * ‖mvfderiv I f x v‖ ≤
        ‖mvfderiv I (fun y => f y + u y) x v‖ := by
      have h1 := B.tangent_lower_bound x v
      have h2 : (1 - max B.bound 0) * ‖mvfderiv I f x v‖ ≤
          (1 - B.bound) * ‖mvfderiv I f x v‖ :=
        mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      exact h2.trans h1
    have hneg : ‖mvfderiv I (fun y => -u y) x v‖ = ‖mvfderiv I u x v‖ := by
      change ‖mvfderiv I (-u) x v‖ = _
      rw [mvfderiv_neg, neg_apply, norm_neg]
    rw [hneg, div_mul_eq_mul_div, le_div_iff₀ hpos]
    calc
      ‖mvfderiv I u x v‖ * (1 - max B.bound 0)
          ≤ (max B.bound 0 * ‖mvfderiv I f x v‖) * (1 - max B.bound 0) :=
        mul_le_mul_of_nonneg_right
          ((B.tangent x v).trans (mul_le_mul_of_nonneg_right hmax_le (norm_nonneg _))) hpos.le
      _ = max B.bound 0 * ((1 - max B.bound 0) * ‖mvfderiv I f x v‖) := by ring
      _ ≤ max B.bound 0 * ‖mvfderiv I (fun y => f y + u y) x v‖ :=
        mul_le_mul_of_nonneg_left hlow (le_max_right _ _)

/-- The straight-line smooth isotopy associated to a quantitative displacement bound
(F l.596–601). -/
def isotopy {f u : M → V} (B : LinkDisplacementBound (I := I) f u) :
    SmoothIsotopy (⟨f, B.isSmoothEmbedding.contMDiff⟩ : C^∞⟮I, M; 𝓘(ℝ, V), V⟯)
      ⟨fun x => f x + u x, B.isSmoothEmbedding.contMDiff.add B.smooth⟩ :=
  linkDisplacementIsotopy B.isSmoothEmbedding B.smooth B.bound_lt_one B.chord B.tangent

/-- Extension of a bounded displacement to a compactly supported ambient diffeotopy fixing any
closed protected set `C` cleared by the displacement margin (F l.596–601). -/
theorem exists_ambientDiffeotopy_fixing {f u : M → V} (B : LinkDisplacementBound (I := I) f u)
    {C : Set V} (hC : IsClosed C)
    (hclear : ∀ x ∈ tsupport u, ∀ y ∈ C, ‖u x‖ < dist (f x) y) :
    ∃ Φ : Diffeotopy 𝓘(ℝ, V) ∞ V, ∃ K : Set V, IsCompact K ∧
      (∀ t, ∀ y ∉ K, Φ (t, y) = y) ∧
      (∀ t, ∀ y ∈ C, Φ (t, y) = y) ∧
      (∀ t x, Φ (t, f x) = f x + (unitInterval.smoothTransition t : ℝ) • u x) ∧
      ∀ x, Φ.final (f x) = f x + u x :=
  exists_relativeLinkDisplacement B.isSmoothEmbedding B.smooth B.bound_lt_one B.chord B.tangent
    hC hclear

/-- Unconstrained compactly supported ambient diffeotopy extension (taking `C = ∅`)
(F l.596–601). -/
theorem exists_ambientDiffeotopy {f u : M → V} (B : LinkDisplacementBound (I := I) f u) :
    ∃ Φ : Diffeotopy 𝓘(ℝ, V) ∞ V, ∃ K : Set V, IsCompact K ∧
      (∀ t, ∀ y ∉ K, Φ (t, y) = y) ∧
      (∀ t x, Φ (t, f x) = f x + (unitInterval.smoothTransition t : ℝ) • u x) ∧
      ∀ x, Φ.final (f x) = f x + u x := by
  obtain ⟨Φ, K, hK, hout, _, hform, hfin⟩ :=
    B.exists_ambientDiffeotopy_fixing isClosed_empty (fun _ _ _ hy => False.elim hy)
  exact ⟨Φ, K, hK, hout, hform, hfin⟩

end LinkDisplacementBound

/-- Quantitative stability instantiated on an actual framed spherical link `linkSupport L ↪ E4`,
producing a compactly supported `E4`-diffeotopy fixing any cleared closed set `C` (F l.582–586,
596–601). -/
theorem exists_framedLink_ambientDisplacement (L : FramedLink)
    {u : linkSupport L → E4}
    (hu : letI := framedLinkChartedSpace L; ContMDiff 𝓘(ℝ, Fin 1 → ℝ) (𝓡 4) ∞ u)
    {c : ℝ} (hc : c < 1)
    (hchord : ∀ x y : linkSupport L, ‖u x - u y‖ ≤ c * ‖(x : E4) - (y : E4)‖)
    (htangent : letI := framedLinkChartedSpace L
      ∀ x v, ‖mvfderiv 𝓘(ℝ, Fin 1 → ℝ) u x v‖ ≤
        c * ‖mvfderiv 𝓘(ℝ, Fin 1 → ℝ) (Subtype.val : linkSupport L → E4) x v‖)
    {C : Set E4} (hC : IsClosed C)
    (hclear : ∀ x ∈ tsupport u, ∀ y ∈ C, ‖u x‖ < dist (x : E4) y) :
    ∃ Φ : Diffeotopy (𝓡 4) ∞ E4, ∃ K : Set E4, IsCompact K ∧
      (∀ t, ∀ y ∉ K, Φ (t, y) = y) ∧
      (∀ t, ∀ y ∈ C, Φ (t, y) = y) ∧
      (∀ t (x : linkSupport L), Φ (t, (x : E4)) =
        (x : E4) + (unitInterval.smoothTransition t : ℝ) • u x) ∧
      ∀ x : linkSupport L, Φ.final (x : E4) = (x : E4) + u x := by
  let := framedLinkChartedSpace L
  let := isManifold_framedLink L
  let B : LinkDisplacementBound (I := 𝓘(ℝ, Fin 1 → ℝ))
      (Subtype.val : linkSupport L → E4) u :=
    ⟨isSmoothEmbedding_framedLink L, hu, c, hc, hchord, htangent⟩
  exact B.exists_ambientDiffeotopy_fixing hC hclear

/-- A bounded displacement of `linkSupport L` in `E4` whose norm stays strictly below the distance
to an admissible pole `p : LinkPole L` extends to a compactly supported `E4`-diffeotopy fixing
`p.point` at all times (F l.590–591, 596–601). -/
theorem exists_framedLink_displacement_fixing_pole {L : FramedLink} (p : LinkPole L)
    {u : linkSupport L → E4}
    (hu : letI := framedLinkChartedSpace L; ContMDiff 𝓘(ℝ, Fin 1 → ℝ) (𝓡 4) ∞ u)
    {c : ℝ} (hc : c < 1)
    (hchord : ∀ x y : linkSupport L, ‖u x - u y‖ ≤ c * ‖(x : E4) - (y : E4)‖)
    (htangent : letI := framedLinkChartedSpace L
      ∀ x v, ‖mvfderiv 𝓘(ℝ, Fin 1 → ℝ) u x v‖ ≤
        c * ‖mvfderiv 𝓘(ℝ, Fin 1 → ℝ) (Subtype.val : linkSupport L → E4) x v‖)
    (hclear : ∀ x ∈ tsupport u, ‖u x‖ < dist (x : E4) (p.point : E4)) :
    ∃ Φ : Diffeotopy (𝓡 4) ∞ E4, ∃ K : Set E4, IsCompact K ∧
      (∀ t, ∀ y ∉ K, Φ (t, y) = y) ∧
      (∀ t, Φ (t, (p.point : E4)) = (p.point : E4)) ∧
      (∀ t (x : linkSupport L), Φ (t, (x : E4)) =
        (x : E4) + (unitInterval.smoothTransition t : ℝ) • u x) ∧
      ∀ x : linkSupport L, Φ.final (x : E4) = (x : E4) + u x := by
  obtain ⟨Φ, K, hK, hout, hfix, hform, hfin⟩ :=
    exists_framedLink_ambientDisplacement L hu hc hchord htangent
      isClosed_singleton (fun x hx y hy => by rw [mem_singleton_iff.mp hy]; exact hclear x hx)
  exact ⟨Φ, K, hK, hout, fun t => hfix t _ (mem_singleton _), hform, hfin⟩

/-- Quantitative stability instantiated on the stereographic Euclidean projection `p.support ↪ E3`
of an actual framed spherical link (F l.590–591, 596–601). -/
theorem exists_projectedLink_ambientDisplacement {L : FramedLink} (p : LinkPole L)
    {u : p.support → E3}
    (hu : letI := p.chartedSpace; ContMDiff 𝓘(ℝ, Fin 1 → ℝ) (𝓡 3) ∞ u)
    {c : ℝ} (hc : c < 1)
    (hchord : ∀ x y : p.support, ‖u x - u y‖ ≤ c * ‖(x : E3) - (y : E3)‖)
    (htangent : letI := p.chartedSpace
      ∀ x v, ‖mvfderiv 𝓘(ℝ, Fin 1 → ℝ) u x v‖ ≤
        c * ‖mvfderiv 𝓘(ℝ, Fin 1 → ℝ) (Subtype.val : p.support → E3) x v‖)
    {C : Set E3} (hC : IsClosed C)
    (hclear : ∀ x ∈ tsupport u, ∀ y ∈ C, ‖u x‖ < dist (x : E3) y) :
    ∃ Φ : Diffeotopy (𝓡 3) ∞ E3, ∃ K : Set E3, IsCompact K ∧
      (∀ t, ∀ y ∉ K, Φ (t, y) = y) ∧
      (∀ t, ∀ y ∈ C, Φ (t, y) = y) ∧
      (∀ t (x : p.support), Φ (t, (x : E3)) =
        (x : E3) + (unitInterval.smoothTransition t : ℝ) • u x) ∧
      ∀ x : p.support, Φ.final (x : E3) = (x : E3) + u x := by
  let := p.chartedSpace
  let := p.isManifold
  let B : LinkDisplacementBound (I := 𝓘(ℝ, Fin 1 → ℝ))
      (Subtype.val : p.support → E3) u :=
    ⟨p.isSmoothEmbedding, hu, c, hc, hchord, htangent⟩
  exact B.exists_ambientDiffeotopy_fixing hC hclear

/-- Quantitative stability instantiated on a single circle-parametrized component
`P.ambientCurve : Circle → E4` (F l.582–586, 596–601). -/
theorem exists_componentCurve_ambientDisplacement {L : FramedLink} {x : linkSupport L}
    (P : FramedLinkComponentPackage L x) {u : Circle → E4}
    (hu : ContMDiff (𝓡 1) (𝓡 4) ∞ u) {c : ℝ} (hc : c < 1)
    (hchord : ∀ z w : Circle, ‖u z - u w‖ ≤ c * ‖P.ambientCurve z - P.ambientCurve w‖)
    (htangent : ∀ z v, ‖mvfderiv (𝓡 1) u z v‖ ≤ c * ‖mvfderiv (𝓡 1) P.ambientCurve z v‖)
    {C : Set E4} (hC : IsClosed C)
    (hclear : ∀ z ∈ tsupport u, ∀ y ∈ C, ‖u z‖ < dist (P.ambientCurve z) y) :
    ∃ Φ : Diffeotopy (𝓡 4) ∞ E4, ∃ K : Set E4, IsCompact K ∧
      (∀ t, ∀ y ∉ K, Φ (t, y) = y) ∧
      (∀ t, ∀ y ∈ C, Φ (t, y) = y) ∧
      (∀ t (z : Circle), Φ (t, P.ambientCurve z) =
        P.ambientCurve z + (unitInterval.smoothTransition t : ℝ) • u z) ∧
      ∀ z : Circle, Φ.final (P.ambientCurve z) = P.ambientCurve z + u z := by
  let B : LinkDisplacementBound (I := 𝓡 1) P.ambientCurve u :=
    ⟨P.isSmoothEmbedding_ambientCurve, hu, c, hc, hchord, htangent⟩
  exact B.exists_ambientDiffeotopy_fixing hC hclear

end LinkGeometryAndStability

/-! ### Section 2: Normal Gauge Algebra, Reframing Invariance, Phase Extension & Integer Twists -/

section NormalGaugeAndTwists

/-- Multiplication by `1` in the normal plane is the identity map (F l.596–598). -/
@[simp] theorem normalMul_one : normalMul (1 : ℂ) = ContinuousLinearMap.id ℝ E2 :=
  ContinuousLinearMap.ext fun v => normalComplex.injective (by simp)

/-- Multiplication by `0` in the normal plane is the zero map (F l.596–598). -/
@[simp] theorem normalMul_zero : normalMul (0 : ℂ) = 0 :=
  ContinuousLinearMap.ext fun v => normalComplex.injective (by simp)

/-- Multiplication in the normal plane is multiplicative in the complex scalar (F l.596–598). -/
theorem normalMul_mul (a b : ℂ) : normalMul (a * b) = (normalMul a).comp (normalMul b) :=
  ContinuousLinearMap.ext fun v => normalComplex.injective (by simp [mul_assoc])

/-- Pointwise evaluation of `normalMul (a * b)` (F l.596–598). -/
theorem normalMul_mul_apply (a b : ℂ) (v : E2) :
    normalMul (a * b) v = normalMul a (normalMul b v) := by
  rw [normalMul_mul, ContinuousLinearMap.comp_apply]

/-- Multiplication in the normal plane is additive in the complex scalar (F l.596–598). -/
theorem normalMul_add (a b : ℂ) : normalMul (a + b) = normalMul a + normalMul b :=
  ContinuousLinearMap.ext fun v => normalComplex.injective (by simp [add_mul])

/-- Every nonzero complex scalar acts on the normal plane `E2` by a continuous linear equivalence
(F l.596–598). -/
def normalMulEquiv (a : ℂ) (ha : a ≠ 0) : E2 ≃L[ℝ] E2 where
  toLinearEquiv := LinearEquiv.ofLinearMap (normalMul a).toLinearMap (normalMul a⁻¹).toLinearMap
    (LinearMap.ext fun v => normalComplex.injective (by simp [ha]))
    (LinearMap.ext fun v => normalMul_inv_cancel ha v)
  continuous_toFun := (normalMul a).continuous
  continuous_invFun := (normalMul a⁻¹).continuous

/-- Underlying continuous linear map of `normalMulEquiv` (F l.596–598). -/
@[simp] theorem coe_normalMulEquiv (a : ℂ) (ha : a ≠ 0) :
    (normalMulEquiv a ha : E2 →L[ℝ] E2) = normalMul a := rfl

/-- Inverse of `normalMulEquiv a ha` is `normalMulEquiv a⁻¹` (F l.596–598). -/
@[simp] theorem symm_normalMulEquiv (a : ℂ) (ha : a ≠ 0) :
    (normalMulEquiv a ha).symm = normalMulEquiv a⁻¹ (inv_ne_zero ha) :=
  ContinuousLinearEquiv.ext (funext fun _ => rfl)

/-- Real determinant of the extended normal-radius transition map `(normalMul a) × id_ℝ` equals
`‖a‖ ^ 2` (F l.582–586, 596–598). -/
theorem det_normalMul_prodMap_id (a : ℂ) :
    LinearMap.det ((normalMul a).prodMap (ContinuousLinearMap.id ℝ ℝ)).toLinearMap = ‖a‖ ^ 2 := by
  have hprod : ((normalMul a).prodMap (ContinuousLinearMap.id ℝ ℝ)).toLinearMap =
      LinearMap.prodMap (normalMul a).toLinearMap LinearMap.id := rfl
  rw [hprod, LinearMap.det_prodMap, LinearMap.det_id, mul_one]
  exact det_normalMul a

/-- For any nonzero complex scalar `a`, the extended normal-radius transition map
`(normalMul a) × id_ℝ` has strictly positive real determinant (F l.582–586, 596–598). -/
theorem det_normalMul_prodMap_id_pos {a : ℂ} (ha : a ≠ 0) :
    0 < LinearMap.det ((normalMul a).prodMap (ContinuousLinearMap.id ℝ ℝ)).toLinearMap := by
  rw [det_normalMul_prodMap_id]
  exact pow_pos (norm_pos_iff.mpr ha) 2

/-- The extended normal-radius automorphism `(normalMulEquiv a ha) × id_ℝ` on `E2 × ℝ`
(F l.582–586, 596–598). -/
def normalRadiusMulEquiv (a : ℂ) (ha : a ≠ 0) : (E2 × ℝ) ≃ₗ[ℝ] (E2 × ℝ) :=
  (normalMulEquiv a ha).toLinearEquiv.prodCongr (LinearEquiv.refl ℝ ℝ)

/-- `normalRadiusMulEquiv a ha` preserves the fixed orientation of `linkNormalRadiusBasis`
(F l.582–586, 596–598). -/
theorem map_normalRadiusMulEquiv_orientation {a : ℂ} (ha : a ≠ 0) :
    _root_.Orientation.map (Fin 3) (normalRadiusMulEquiv a ha) linkNormalRadiusBasis.orientation =
      linkNormalRadiusBasis.orientation := by
  have hmap : (normalRadiusMulEquiv a ha).toLinearMap =
      ((normalMul a).prodMap (ContinuousLinearMap.id ℝ ℝ)).toLinearMap := rfl
  have hdet : 0 < LinearMap.det (normalRadiusMulEquiv a ha).toLinearMap := by
    rw [hmap]
    exact det_normalMul_prodMap_id_pos ha
  rw [_root_.Orientation.map_eq_iff_det_pos]
  · exact hdet
  · simp

/-- Transport a `NormalGauge` between two framed links that share the exact same cone
(F l.596–598). -/
def normalGaugeOfConeEq {L₁ L₂ : FramedLink} (h : L₁.cone = L₂.cone) (g : NormalGauge L₁) :
    NormalGauge L₂ where
  value := g.value
  radial := g.radial
  smooth := h ▸ g.smooth
  nonzero := h ▸ g.nonzero

/-- The identity normal gauge with constant multiplier `1` (F l.596–598). -/
def normalGaugeOne (L : FramedLink) : NormalGauge L where
  value _ := 1
  radial _ _ _ := rfl
  smooth := .of_forall fun _ => contDiffAt_const
  nonzero := .of_forall fun _ => one_ne_zero

/-- Constant nonzero complex normal gauge (F l.596–598). -/
def normalGaugeConst (L : FramedLink) (a : ℂ) (ha : a ≠ 0) : NormalGauge L where
  value _ := a
  radial _ _ _ := rfl
  smooth := .of_forall fun _ => contDiffAt_const
  nonzero := .of_forall fun _ => ha

/-- Pointwise product of two normal gauges on the same framed link (F l.596–598). -/
def normalGaugeMul {L : FramedLink} (g₁ g₂ : NormalGauge L) : NormalGauge L where
  value y := g₁.value y * g₂.value y
  radial t ht y := by rw [g₁.radial t ht y, g₂.radial t ht y]
  smooth := by
    filter_upwards [g₁.smooth, g₂.smooth] with y h₁ h₂ using h₁.mul h₂
  nonzero := by
    filter_upwards [g₁.nonzero, g₂.nonzero] with y h₁ h₂ using mul_ne_zero h₁ h₂

/-- Pointwise inverse of a normal gauge on a framed link (F l.596–598). -/
def normalGaugeInv {L : FramedLink} (g : NormalGauge L) : NormalGauge L where
  value y := (g.value y)⁻¹
  radial t ht y := by rw [g.radial t ht y]
  smooth := by
    filter_upwards [g.smooth, g.nonzero] with y hs hn using hs.inv hn
  nonzero := g.nonzero.mono fun _ hy => inv_ne_zero hy

/-- Pointwise quotient of two normal gauges (F l.596–598). -/
def normalGaugeDiv {L : FramedLink} (g₁ g₂ : NormalGauge L) : NormalGauge L :=
  normalGaugeMul g₁ (normalGaugeInv g₂)

/-- Radial unit-circle normalization of an arbitrary normal gauge, retaining smooth nonvanishing
unit multipliers near `L.cone` (F l.596–598). -/
def normalGaugeUnitPhase {L : FramedLink} (g : NormalGauge L) : NormalGauge L where
  value y := g.value y / (‖g.value y‖ : ℂ)
  radial t ht y := by rw [g.radial t ht y]
  smooth := by
    filter_upwards [g.smooth, g.nonzero] with y hs hn
    have hnorm : ContDiffAt ℝ ∞ (fun z => ‖g.value z‖) y := hs.norm ℝ hn
    have hinv : ContDiffAt ℝ ∞ (fun z => ((‖g.value z‖ : ℂ))⁻¹) y :=
      (Complex.ofRealCLM.contDiff.contDiffAt.comp y hnorm).inv
        (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hn))
    convert! hs.mul hinv using 1
  nonzero := g.nonzero.mono fun y hy =>
    div_ne_zero hy (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hy))

/-- Reinterpret a `NormalGauge L` as a `NormalGauge g₂.reframe` along the exact cone identity
`g₂.reframe.cone = L.cone` (F l.596–598). -/
def normalGaugeOnReframe {L : FramedLink} (g₁ g₂ : NormalGauge L) : NormalGauge g₂.reframe :=
  normalGaugeOfConeEq g₂.cone_reframe.symm g₁

/-- The unit-phase normalization has norm `1` at every point where `g.value y ≠ 0` (F l.596–598). -/
theorem norm_normalGaugeUnitPhase {L : FramedLink} (g : NormalGauge L) {y : E4}
    (hy : g.value y ≠ 0) : ‖(normalGaugeUnitPhase g).value y‖ = 1 := by
  simp [normalGaugeUnitPhase, Complex.norm_real, div_self (norm_ne_zero_iff.mpr hy)]

/-- The unit-phase normalization has unit real determinant in the normal plane near `L.cone`
(F l.596–598). -/
theorem det_normalMul_unitPhase {L : FramedLink} (g : NormalGauge L) {y : E4}
    (hy : g.value y ≠ 0) : (normalMul ((normalGaugeUnitPhase g).value y)).det = 1 := by
  rw [det_normalMul, norm_normalGaugeUnitPhase g hy, one_pow]

/-- Reframing by the identity gauge leaves the `FramedLink` literally unchanged (F l.596–598). -/
@[simp] theorem reframe_normalGaugeOne (L : FramedLink) :
    (normalGaugeOne L).reframe = L := by
  have hf : (normalGaugeOne L).equation = L.f := by
    funext y
    simp [NormalGauge.equation, normalGaugeOne]
  cases L
  simp only [NormalGauge.reframe] at hf ⊢
  congr 1

/-- Reframing twice by `g₂` and then `g₁` equals reframing once by `normalGaugeMul g₁ g₂`
(exact `FramedLink` action law, F l.596–598). -/
theorem reframe_normalGaugeMul {L : FramedLink} (g₁ g₂ : NormalGauge L) :
    (normalGaugeOnReframe g₁ g₂).reframe = (normalGaugeMul g₁ g₂).reframe := by
  have hf : (normalGaugeOnReframe g₁ g₂).equation = (normalGaugeMul g₁ g₂).equation := by
    funext y
    change normalMul (g₁.value y) (normalMul (g₂.value y) (L.f y)) =
      normalMul (g₁.value y * g₂.value y) (L.f y)
    exact (normalMul_mul_apply (g₁.value y) (g₂.value y) (L.f y)).symm
  cases L
  simp only [NormalGauge.reframe] at hf ⊢
  congr 1

/-- Applying `g.inv` after `g` recovers the original defining germ on a whole neighborhood of
`L.cone` (F l.596–598). -/
theorem reframe_inv_cancel_eventually {L : FramedLink} (g : NormalGauge L) :
    ∀ᶠ y in 𝓝ˢ L.cone, ((normalGaugeOnReframe (normalGaugeInv g) g).reframe).f y = L.f y := by
  filter_upwards [g.nonzero] with y hy
  change normalMul (g.value y)⁻¹ (normalMul (g.value y) (L.f y)) = L.f y
  exact normalMul_inv_cancel hy (L.f y)

/-- The zeroth integer power of any normal gauge has constant value `1` (F l.596–598). -/
theorem zpow_zero_value {L : FramedLink} (g : NormalGauge L) (y : E4) :
    (g.zpow 0).value y = 1 := by
  simp

/-- The first integer power of any normal gauge preserves its values (F l.596–598). -/
theorem zpow_one_value {L : FramedLink} (g : NormalGauge L) (y : E4) :
    (g.zpow 1).value y = g.value y := by
  simp

/-- The `-1`-th integer power agrees with `normalGaugeInv` (F l.596–598). -/
theorem zpow_neg_one_value {L : FramedLink} (g : NormalGauge L) (y : E4) :
    (g.zpow (-1)).value y = (normalGaugeInv g).value y := by
  simp [normalGaugeInv]

/-- Integer powers are multiplicative at every nonvanishing point (F l.596–598). -/
theorem zpow_add_value {L : FramedLink} (g : NormalGauge L) (m n : ℤ) {y : E4}
    (hy : g.value y ≠ 0) :
    (g.zpow (m + n)).value y = (normalGaugeMul (g.zpow m) (g.zpow n)).value y := by
  simp [normalGaugeMul, zpow_add₀ hy]

/-- Nested integer powers multiply exponents (F l.596–598). -/
theorem zpow_mul_value {L : FramedLink} (g : NormalGauge L) (m n : ℤ) (y : E4) :
    ((g.zpow m).zpow n).value y = (g.zpow (m * n)).value y := by
  simp [zpow_mul]

/-- The zero twist leaves the `FramedLink` literally unchanged (F l.596–598). -/
@[simp] theorem twist_zero {L : FramedLink} (g : NormalGauge L) : g.twist 0 = L := by
  have heq : (g.zpow (-0)).equation = L.f := by
    funext y
    simp [NormalGauge.equation]
  cases L
  simp only [NormalGauge.twist, NormalGauge.reframe] at heq ⊢
  congr 1

/-- Additive law for integer twists: twisting by `m + n` matches successive twists by `m` and `n`
near `L.cone` (F l.596–598). -/
theorem twist_add_eventually {L : FramedLink} (g : NormalGauge L) (m n : ℤ) :
    ∀ᶠ y in 𝓝ˢ L.cone,
      (g.twist (m + n)).f y =
        ((normalGaugeOfConeEq (g.cone_twist m).symm g).twist n).f y := by
  filter_upwards [g.nonzero] with y hy
  change normalMul (g.value y ^ (-(m + n))) (L.f y) =
    normalMul (g.value y ^ (-n)) (normalMul (g.value y ^ (-m)) (L.f y))
  rw [← normalMul_mul_apply, ← zpow_add₀ hy, show -n + -m = -(m + n) by ring]

/-- Differential composition law for integer twists on `L.cone` (F l.596–598). -/
theorem fderiv_twist_add {L : FramedLink} (g : NormalGauge L) (m n : ℤ) {y : E4}
    (hy : y ∈ L.cone) :
    fderiv ℝ (g.twist (m + n)).f y =
      (normalMul (g.value y ^ (-n))).comp (fderiv ℝ (g.twist m).f y) := by
  have hne : g.value y ≠ 0 := (subset_of_mem_nhdsSet g.nonzero) hy
  rw [g.fderiv_twist (m + n) hy, g.fderiv_twist m hy, ← ContinuousLinearMap.comp_assoc,
    ← normalMul_mul, ← zpow_add₀ hne, show -n + -m = -(m + n) by ring]

/-- Reframing by any normal gauge preserves the spherical carrier set identically
(F l.582–586, 596–598). -/
@[simp] theorem linkSupport_reframe {L : FramedLink} (g : NormalGauge L) :
    linkSupport g.reframe = linkSupport L := rfl

/-- Twisting by any integer preserves the spherical carrier set identically
(F l.582–586, 596–598). -/
@[simp] theorem linkSupport_twist {L : FramedLink} (g : NormalGauge L) (n : ℤ) :
    linkSupport (g.twist n) = linkSupport L := rfl

/-- Pointwise factorization of the ordered normal-and-radius differential under any `NormalGauge`
reframing (F l.582–586, 596–598). -/
theorem linkNormalDerivative_reframe {L : FramedLink} (g : NormalGauge L) (x : linkSupport L) :
    linkNormalDerivative g.reframe (⟨x.val, x.property⟩ : linkSupport g.reframe) =
      ((normalMul (g.value x)).prodMap (ContinuousLinearMap.id ℝ ℝ)).comp
        (linkNormalDerivative L x) := by
  let xg : linkSupport g.reframe := ⟨x.val, x.property⟩
  refine ContinuousLinearMap.ext fun v => Prod.ext ?_ ?_
  · rw [linkNormalDerivative_apply g.reframe xg v, ContinuousLinearMap.comp_apply,
      linkNormalDerivative_apply L x v]
    change fderiv ℝ g.equation x.val v = normalMul (g.value x) (fderiv ℝ L.f x.val v)
    rw [g.fderiv_equation x.property.1]
    rfl
  · rw [linkNormalDerivative_apply g.reframe xg v, ContinuousLinearMap.comp_apply,
      linkNormalDerivative_apply L x v]
    rfl

/-- Reframing by any `NormalGauge` preserves the ambient tangent kernel of `linkNormalDerivative`
identically (F l.582–586, 596–598). -/
theorem ker_linkNormalDerivative_reframe {L : FramedLink} (g : NormalGauge L) (x : linkSupport L) :
    (linkNormalDerivative g.reframe (⟨x.val, x.property⟩ : linkSupport g.reframe)).ker =
      (linkNormalDerivative L x).ker := by
  let xg : linkSupport g.reframe := ⟨x.val, x.property⟩
  ext v
  rw [mem_ker_linkNormalDerivative_iff g.reframe xg v, mem_ker_linkNormalDerivative_iff L x v]
  exact and_congr_left fun _ => g.fderiv_equation_apply_eq_zero_iff x.property.1 v

/-- **Cross-Leaf Orientation Invariance Theorem (`NormalGauge` × `LinkTwist` × `LinkOrientation`):**
Reframing a spherical link by ANY smooth nonvanishing radial normal gauge preserves its intrinsic
framing-and-radius kernel orientation `linkKernelOrientationAt` at every link point (F l.582–586,
590–591, 596–598). -/
theorem linkKernelOrientationAt_reframe {L : FramedLink} (g : NormalGauge L) (x : linkSupport L) :
    _root_.Orientation.map (Fin 1)
      (LinearEquiv.ofEq _ _ (ker_linkNormalDerivative_reframe g x).symm)
      (linkKernelOrientationAt L x) =
      linkKernelOrientationAt g.reframe (⟨x.val, x.property⟩ : linkSupport g.reframe) := by
  let xg : linkSupport g.reframe := ⟨x.val, x.property⟩
  have hne : g.value x ≠ 0 := (subset_of_mem_nhdsSet g.nonzero) x.property.1
  let eU : (linkNormalDerivative L x).ker ≃ₗ[ℝ] (linkNormalDerivative g.reframe xg).ker :=
    LinearEquiv.ofEq _ _ (ker_linkNormalDerivative_reframe g x).symm
  let eV : E4 ≃ₗ[ℝ] E4 := LinearEquiv.refl ℝ E4
  let eW : (E2 × ℝ) ≃ₗ[ℝ] (E2 × ℝ) := normalRadiusMulEquiv (g.value x) hne
  have h1 : (linkNormalDerivative g.reframe xg).ker.subtype ∘ₗ eU.toLinearMap =
      eV.toLinearMap ∘ₗ (linkNormalDerivative L x).ker.subtype :=
    LinearMap.ext fun _ => rfl
  have h2 : (linkNormalDerivative g.reframe xg).toLinearMap ∘ₗ eV.toLinearMap =
      eW.toLinearMap ∘ₗ (linkNormalDerivative L x).toLinearMap :=
    LinearMap.ext fun v => by
      change linkNormalDerivative g.reframe xg v =
        ((normalMul (g.value x)).prodMap (ContinuousLinearMap.id ℝ ℝ)) (linkNormalDerivative L x v)
      rw [linkNormalDerivative_reframe g x]
      rfl
  symm
  change _root_.Orientation.shortExactLeft (LinearMap.ker _).subtype_injective
    (LinearMap.exact_subtype_ker_map _) (surjective_linkNormalDerivative g.reframe xg)
    (finrank_linkNormalDerivative_ker g.reframe xg) (by simp)
    (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.orientation linkNormalRadiusBasis.orientation =
      _root_.Orientation.map (Fin 1) eU (linkKernelOrientationAt L x)
  rw [_root_.Orientation.shortExactLeft_eq_iff]
  have hnat := _root_.Orientation.map_shortExact
    (f := (linkNormalDerivative L x).ker.subtype)
    (g := (linkNormalDerivative L x).toLinearMap)
    (f' := (linkNormalDerivative g.reframe xg).ker.subtype)
    (g' := (linkNormalDerivative g.reframe xg).toLinearMap)
    (LinearMap.ker _).subtype_injective
    (LinearMap.exact_subtype_ker_map _)
    (surjective_linkNormalDerivative L x)
    (finrank_linkNormalDerivative_ker L x) (by simp)
    (LinearMap.ker _).subtype_injective
    (LinearMap.exact_subtype_ker_map _)
    (surjective_linkNormalDerivative g.reframe xg)
    eU eV eW h1 h2 (linkKernelOrientationAt L x) linkNormalRadiusBasis.orientation
  rw [linkKernelOrientationAt, _root_.Orientation.shortExact_shortExactLeft] at hnat
  have hV : _root_.Orientation.map (Fin (1 + 3)) eV
      (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.orientation =
      (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.orientation := by
    simp [eV]
  rw [hV, map_normalRadiusMulEquiv_orientation hne] at hnat
  exact hnat.symm

/-- Integer twists of any normal gauge preserve the intrinsic framing-and-radius kernel orientation
at every link point (F l.582–586, 596–598). -/
theorem linkKernelOrientationAt_twist {L : FramedLink} (g : NormalGauge L) (n : ℤ)
    (x : linkSupport L) :
    _root_.Orientation.map (Fin 1)
      (LinearEquiv.ofEq _ _ (ker_linkNormalDerivative_reframe (g.zpow (-n)) x).symm)
      (linkKernelOrientationAt L x) =
      linkKernelOrientationAt (g.twist n) (⟨x.val, x.property⟩ : linkSupport (g.twist n)) :=
  linkKernelOrientationAt_reframe (g.zpow (-n)) x

/-- Transfer an admissible stereographic pole across any `NormalGauge` reframing (F l.590–591,
596–598). -/
def reframePole {L : FramedLink} (p : LinkPole L) (g : NormalGauge L) : LinkPole g.reframe where
  point := p.point
  avoids := p.avoids

/-- Transfer an admissible stereographic pole across any integer twist (F l.590–591, 596–598). -/
def twistPole {L : FramedLink} (p : LinkPole L) (g : NormalGauge L) (n : ℤ) :
    LinkPole (g.twist n) :=
  reframePole p (g.zpow (-n))

/-- Reframing a pole preserves its stereographic lift identically (F l.590–591). -/
@[simp] theorem lift_reframePole {L : FramedLink} (p : LinkPole L) (g : NormalGauge L) :
    (reframePole p g).lift = p.lift := rfl

/-- Reframing a pole preserves its projected carrier set identically (F l.590–591). -/
@[simp] theorem support_reframePole {L : FramedLink} (p : LinkPole L) (g : NormalGauge L) :
    (reframePole p g).support = p.support := rfl

/-- The pulled-back equation of a reframed pole multiplies the original equation by `g.value`
(F l.590–591, 596–598). -/
theorem equation_reframePole {L : FramedLink} (p : LinkPole L) (g : NormalGauge L) (x : E3) :
    (reframePole p g).equation x = normalMul (g.value (p.lift x)) (p.equation x) := rfl

/-- The pulled-back equation of a twisted pole multiplies the original equation by `g.value ^ (-n)`
(F l.590–591, 596–598). -/
theorem equation_twistPole {L : FramedLink} (p : LinkPole L) (g : NormalGauge L) (n : ℤ)
    (x : E3) :
    (twistPole p g n).equation x = normalMul (g.value (p.lift x) ^ (-n)) (p.equation x) := rfl

/-- Exact differential formula for a reframed pole equation on `p.support` (F l.590–591,
596–598). -/
theorem fderiv_equation_reframePole {L : FramedLink} (p : LinkPole L) (g : NormalGauge L)
    {x : E3} (hx : x ∈ p.support) :
    fderiv ℝ (reframePole p g).equation x =
      (normalMul (g.value (p.lift x))).comp (fderiv ℝ p.equation x) := by
  rw [((reframePole p g).hasFDerivAt_equation hx).fderiv, (p.hasFDerivAt_equation hx).fderiv,
    NormalGauge.f_reframe, lift_reframePole, g.fderiv_equation hx.1,
    ContinuousLinearMap.comp_assoc]

/-- **Cross-Leaf Meridian Positivity Theorem (`NormalGauge` × `LinkTwist` × `PoleMeridian`):**
Reframing a spherical link by any `NormalGauge` preserves positive meridional disks: the same
smooth disk remains a `PositiveMeridianDisk` for `g.reframe`, with normal determinant multiplied
by `‖g.value (M.disk 0)‖ ^ 2 > 0` (F l.590–598, MWW Lemma 4.11). -/
def reframeMeridianDisk {L : FramedLink} (M : PositiveMeridianDisk L) (g : NormalGauge L) :
    PositiveMeridianDisk g.reframe where
  disk := M.disk
  smooth := M.smooth
  injective := M.injective
  meets := M.meets
  positive := by
    have h0mem : (M.disk 0 : E4) ∈ linkSupport L := (M.meets 0 (by simp)).mpr rfl
    have hne : g.value (M.disk 0) ≠ 0 := (subset_of_mem_nhdsSet g.nonzero) h0mem.1
    have hDisk : ContDiff ℝ ∞ (fun z : E2 => (M.disk z : E4)) :=
      ((contMDiff_coe_sphere (n := 3)).comp M.smooth).contDiff
    have hDiskD : HasFDerivAt (fun z : E2 => (M.disk z : E4))
        (fderiv ℝ (fun z : E2 => (M.disk z : E4)) 0) 0 :=
      (hDisk.differentiable (by simp) 0).hasFDerivAt
    have hL0s : ContDiffAt ℝ ∞ L.f (M.disk 0) := (subset_of_mem_nhdsSet L.smooth) h0mem.1
    have hL0 : HasFDerivAt L.f (fderiv ℝ L.f (M.disk 0)) (M.disk 0) :=
      (hL0s.differentiableAt (by simp)).hasFDerivAt
    have hg0 : HasFDerivAt g.equation ((normalMul (g.value (M.disk 0))).comp
        (fderiv ℝ L.f (M.disk 0))) (M.disk 0) :=
      g.hasFDerivAt_equation h0mem.1
    have hcompG : HasFDerivAt (fun z : E2 => g.reframe.f (M.disk z))
        (((normalMul (g.value (M.disk 0))).comp (fderiv ℝ L.f (M.disk 0))).comp
          (fderiv ℝ (fun z : E2 => (M.disk z : E4)) 0)) 0 :=
      hg0.comp 0 hDiskD
    have hcompL : HasFDerivAt (fun z : E2 => L.f (M.disk z))
        ((fderiv ℝ L.f (M.disk 0)).comp (fderiv ℝ (fun z : E2 => (M.disk z : E4)) 0)) 0 :=
      hL0.comp 0 hDiskD
    rw [hcompG.fderiv, ContinuousLinearMap.comp_assoc, ← hcompL.fderiv]
    change 0 < LinearMap.det ((normalMul (g.value (M.disk 0))).toLinearMap.comp
      (fderiv ℝ (fun z : E2 => L.f (M.disk z)) 0).toLinearMap)
    rw [LinearMap.det_comp]
    exact mul_pos (det_normalMul_pos hne) M.positive

/-- Transfer a positive meridional disk across any integer twist `g.twist n` (F l.590–598). -/
def twistMeridianDisk {L : FramedLink} (M : PositiveMeridianDisk L) (g : NormalGauge L) (n : ℤ) :
    PositiveMeridianDisk (g.twist n) :=
  reframeMeridianDisk M (g.zpow (-n))

/-- Reframing a positive meridional disk keeps its boundary pole track unchanged (F l.590–598). -/
theorem track_reframeMeridianDisk {L : FramedLink} (M : PositiveMeridianDisk L)
    (g : NormalGauge L) (t : ℝ) : (reframeMeridianDisk M g).track t = M.track t := by
  rw [PositiveMeridianDisk.track_eq_disk, PositiveMeridianDisk.track_eq_disk]
  rfl

/-- The reframed positive meridional disk meets `linkSupport g.reframe` at the exact same unique
center `0` (F l.590–598). -/
theorem meets_reframeMeridianDisk {L : FramedLink} (M : PositiveMeridianDisk L)
    (g : NormalGauge L) {z : E2} (hz : z ∈ closedBall (0 : E2) 1) :
    ((reframeMeridianDisk M g).disk z : E4) ∈ linkSupport g.reframe ↔ z = 0 :=
  (reframeMeridianDisk M g).meets z hz

/-- Bundled radial normal-gauge extension of a smooth nonvanishing complex phase `a` on a nonempty
framed spherical link (F l.582–586, 596–598). -/
structure ExtendedPhaseGauge (L : FramedLink) (a : linkSupport L → ℂ) where
  /-- The extended smooth radial normal gauge near `L.cone`. -/
  gauge : NormalGauge L
  /-- Exact agreement with the prescribed phase on `linkSupport L`. -/
  eq_on_support : ∀ x : linkSupport L, gauge.value x = a x
  /-- Every ambient multiplier value is already a value of `a`. -/
  range_subset : range gauge.value ⊆ range a
  /-- Local constancy of `a` at any link point extends to ambient local constancy of `gauge`. -/
  eventually_const : ∀ (x : linkSupport L) (c : ℂ), (∀ᶠ z in 𝓝 x, a z = c) →
    ∀ᶠ y in 𝓝 (x : E4), gauge.value y = c

namespace ExtendedPhaseGauge

variable {L : FramedLink} {a : linkSupport L → ℂ}

/-- Every smooth nonvanishing complex phase on a nonempty framed spherical link extends to an
`ExtendedPhaseGauge` (F l.582–586, 596–598). -/
theorem exists_of_contMDiff [Nonempty (linkSupport L)] (a : linkSupport L → ℂ)
    (ha : letI := framedLinkChartedSpace L; ContMDiff 𝓘(ℝ, Fin 1 → ℝ) 𝓘(ℝ, ℂ) ∞ a)
    (hne : ∀ x, a x ≠ 0) : Nonempty (ExtendedPhaseGauge L a) := by
  obtain ⟨g, hval, hrange, hconst⟩ := exists_normalGauge_of_contMDiff L a ha hne
  exact ⟨⟨g, hval, hrange, hconst⟩⟩

/-- If the prescribed phase takes unit values on `linkSupport L`, its radial extension takes unit
values everywhere in `E4` (F l.596–598). -/
theorem norm_eq_one_of_unit (E : ExtendedPhaseGauge L a) (hunit : ∀ x, ‖a x‖ = 1) (y : E4) :
    ‖E.gauge.value y‖ = 1 := by
  obtain ⟨x, hx⟩ := E.range_subset ⟨y, rfl⟩
  rw [← hx]
  exact hunit x

/-- For a unit phase, every integer twist has normal-plane determinant `1` everywhere
(F l.596–598). -/
theorem det_normalMul_twist_eq_one (E : ExtendedPhaseGauge L a) (hunit : ∀ x, ‖a x‖ = 1)
    (n : ℤ) (y : E4) : (normalMul (E.gauge.value y ^ (-n))).det = 1 := by
  rw [det_normalMul, norm_zpow, E.norm_eq_one_of_unit hunit y, one_zpow, one_pow]

/-- If `a` is locally `1` near a link point `x`, every integer twist preserves the full ambient
defining germ `L.f` near `x` (F l.596–598). -/
theorem eventually_twist_f_eq_of_local_one (E : ExtendedPhaseGauge L a) (n : ℤ)
    {x : linkSupport L} (h1 : ∀ᶠ z in 𝓝 x, a z = 1) :
    ∀ᶠ y in 𝓝 (x : E4), (E.gauge.twist n).f y = L.f y := by
  filter_upwards [E.eventually_const x 1 h1] with y hy
  change normalMul (E.gauge.value y ^ (-n)) (L.f y) = L.f y
  simp [hy]

/-- If `a x = 1` at a link point `x`, every integer twist preserves the full ordered framing
differential `fderiv ℝ L.f x` at `x` (F l.596–598). -/
theorem fderiv_twist_eq_of_eq_one (E : ExtendedPhaseGauge L a) (n : ℤ)
    {x : linkSupport L} (hx : a x = 1) :
    fderiv ℝ (E.gauge.twist n).f x = fderiv ℝ L.f x := by
  rw [E.gauge.fderiv_twist n x.property.1, E.eq_on_support x, hx, one_zpow, normalMul_one,
    ContinuousLinearMap.id_comp]

end ExtendedPhaseGauge

/-- Bundled axis-avoiding radial twist package uniting `axisNormalGauge`, pure unit rotations,
integer twists, and the degree-`n` rotation loop on `axisCircle` (F l.582–586, 596–598). -/
structure AxisTwistPackage (L : FramedLink) where
  /-- The entire link cone avoids the vanishing locus of the first complex coordinate. -/
  avoids : ∀ y ∈ L.cone, linkAxis y ≠ 0

namespace AxisTwistPackage

variable {L : FramedLink} (A : AxisTwistPackage L)

/-- The canonical axis normal gauge on `L` (F l.596–598). -/
def gauge : NormalGauge L := axisNormalGauge L A.avoids

/-- The `n`-th integer axis twist of `L` (F l.596–598). -/
def twist (n : ℤ) : FramedLink := A.gauge.twist n

/-- On the entire cone `L.cone`, the axis gauge has unit norm (F l.596–598). -/
theorem norm_gauge_eq_one {y : E4} (hy : y ∈ L.cone) : ‖A.gauge.value y‖ = 1 :=
  norm_linkAxisPhase (A.avoids y hy)

/-- On the entire cone `L.cone`, every integer axis twist acts by a determinant-`1` rotation of
the normal plane (F l.596–598). -/
theorem det_normalMul_twist_eq_one (n : ℤ) {y : E4} (hy : y ∈ L.cone) :
    (normalMul (A.gauge.value y ^ (-n))).det = 1 := by
  rw [det_normalMul, norm_zpow, A.norm_gauge_eq_one hy, one_zpow, one_pow]

/-- Exact differential formula for the `n`-th axis twist along `L.cone` (F l.596–598). -/
theorem fderiv_twist (n : ℤ) {y : E4} (hy : y ∈ L.cone) :
    fderiv ℝ (A.twist n).f y = (normalMul (linkAxisPhase y ^ (-n))).comp (fderiv ℝ L.f y) :=
  A.gauge.fderiv_twist n hy

/-- Along `axisCircle`, the `n`-th power of the axis gauge restricts to `normalRotationLoop n`
of exact degree `n`, invariant under loop homotopy (F l.582–586, 596–598). -/
theorem rotationLoop_degree_and_homotopy (n : ℤ) :
    Circle.degree (normalRotationLoop n) = n ∧
      (∀ t : unitInterval,
        (normalRotationLoop n t : ℂ) = A.gauge.value (axisCircle (Circle.expLoop t)) ^ n) ∧
      ∀ (m : ℤ) (F : C(unitInterval × unitInterval, Circle)),
        (∀ t, F (0, t) = normalRotationLoop m t) →
        (∀ t, F (1, t) = normalRotationLoop n t) →
        (∀ s, F (s, 0) = F (s, 1)) → m = n :=
  ⟨degree_normalRotationLoop n, fun t => coe_normalRotationLoop n t,
    fun m F h0 h1 hF => normalRotationLoop_index_eq_of_homotopy m n F h0 h1 hF⟩

end AxisTwistPackage

end NormalGaugeAndTwists

/-! ### Section 3: Stereographic Pole-Chart Groupoid, Pole Placements, Paths & Framed Transport -/

section PoleGroupoidAndTransport

section StereographicGroupoid

variable {L : FramedLink}

/-- The self-transition of an admissible pole chart fixes every point of `E3` (F l.590–591). -/
@[simp] theorem linkPole_transition_self (p : LinkPole L) (x : E3) :
    p.transition p x = x := by
  exact (stereographic' 3 p.point).right_inv (by simp)

/-- Left cancellation of stereographic pole transitions on `p.support` (F l.590–591). -/
theorem linkPole_transition_symm_left (p q : LinkPole L) {x : E3} (hx : x ∈ p.support) :
    q.transition p (p.transition q x) = x := by
  rw [p.transition_cocycle q p hx, linkPole_transition_self]

/-- Right cancellation of stereographic pole transitions on `q.support` (F l.590–591). -/
theorem linkPole_transition_symm_right (p q : LinkPole L) {y : E3} (hy : y ∈ q.support) :
    p.transition q (q.transition p y) = y :=
  linkPole_transition_symm_left q p hy

/-- Chain rule cocycle for differentials of stereographic transitions across three admissible
poles `p, q, r` (F l.590–591). -/
theorem fderiv_linkPole_transition_cocycle (p q r : LinkPole L) {x : E3} (hx : x ∈ p.support) :
    (fderiv ℝ (q.transition r) (p.transition q x)).comp (fderiv ℝ (p.transition q) x) =
      fderiv ℝ (p.transition r) x := by
  have hmem : x ∈ ((p.transition q).trans (q.transition r)).source :=
    ⟨p.mem_transition_source q hx, q.mem_transition_source r (p.transition_mem_support q hx)⟩
  have hopen : IsOpen ((p.transition q).trans (q.transition r)).source :=
    ((p.transition q).trans (q.transition r)).open_source
  have heq : q.transition r ∘ p.transition q =ᶠ[𝓝 x] p.transition r := by
    filter_upwards [hopen.mem_nhds hmem] with y hy
    change stereographic' 3 r.point ((stereographic' 3 q.point).symm (p.transition q y)) =
      stereographic' 3 r.point ((stereographic' 3 p.point).symm y)
    exact congrArg (stereographic' 3 r.point) (Subtype.ext (p.lift_transition q hy.1))
  have hd1 := ((p.contDiffAt_transition q hx).differentiableAt (by simp)).hasFDerivAt
  have hd2 :=
    ((q.contDiffAt_transition r (p.transition_mem_support q hx)).differentiableAt
      (by simp)).hasFDerivAt
  exact ((hd2.comp x hd1).congr_of_eventuallyEq heq.symm).fderiv.symm

/-- The differential of `p.transition q` at any projected link point has explicit inverse
`fderiv ℝ (q.transition p) (p.transition q x)` (F l.590–591). -/
theorem fderiv_linkPole_transition_comp_symm (p q : LinkPole L) {x : E3} (hx : x ∈ p.support) :
    (fderiv ℝ (q.transition p) (p.transition q x)).comp (fderiv ℝ (p.transition q) x) =
      ContinuousLinearMap.id ℝ E3 := by
  rw [fderiv_linkPole_transition_cocycle p q p hx]
  have hid : (p.transition p : E3 → E3) = id := funext (linkPole_transition_self p)
  rw [hid, fderiv_id]

/-- The transition differential `fderiv ℝ (p.transition q) x` is bijective at every point of
`p.support` (F l.590–591). -/
theorem bijective_fderiv_linkPole_transition (p q : LinkPole L) {x : E3} (hx : x ∈ p.support) :
    Bijective (fderiv ℝ (p.transition q) x) := by
  have hL := fderiv_linkPole_transition_comp_symm p q hx
  have hR := fderiv_linkPole_transition_comp_symm q p (p.transition_mem_support q hx)
  rw [linkPole_transition_symm_left p q hx] at hR
  refine ⟨Function.LeftInverse.injective (g := fderiv ℝ (q.transition p) (p.transition q x))
      fun v => by simpa using congrArg (fun A => A v) hL,
    Function.RightInverse.surjective (g := fderiv ℝ (q.transition p) (p.transition q x))
      fun v => by simpa using congrArg (fun A => A v) hR⟩

/-- Groupoid identity law for `LinkPole.changeSupport` (F l.590–591). -/
@[simp] theorem linkPole_changeSupport_refl (p : LinkPole L) :
    p.changeSupport p = Homeomorph.refl p.support :=
  Homeomorph.ext fun x => Subtype.ext (linkPole_transition_self p x)

/-- Groupoid inverse law for `LinkPole.changeSupport` (F l.590–591). -/
@[simp] theorem linkPole_changeSupport_symm (p q : LinkPole L) :
    (p.changeSupport q).symm = q.changeSupport p :=
  Homeomorph.ext fun _ => rfl

/-- Groupoid composition law for `LinkPole.changeSupport` (F l.590–591). -/
@[simp] theorem linkPole_changeSupport_trans (p q r : LinkPole L) :
    (p.changeSupport q).trans (q.changeSupport r) = p.changeSupport r :=
  Homeomorph.ext fun x => Subtype.ext (p.transition_cocycle q r x.property)

/-- Groupoid identity law for `LinkPole.diffeomorphSupport` (F l.590–591). -/
@[simp] theorem linkPole_diffeomorphSupport_refl (p : LinkPole L) :
    letI := p.chartedSpace
    p.diffeomorphSupport p = Diffeomorph.refl 𝓘(ℝ, Fin 1 → ℝ) p.support ∞ := by
  let := p.chartedSpace
  exact Diffeomorph.ext fun x => Subtype.ext (linkPole_transition_self p x)

/-- Groupoid inverse law for `LinkPole.diffeomorphSupport` (F l.590–591). -/
@[simp] theorem linkPole_diffeomorphSupport_symm (p q : LinkPole L) :
    letI := p.chartedSpace
    letI := q.chartedSpace
    (p.diffeomorphSupport q).symm = q.diffeomorphSupport p := by
  let := p.chartedSpace
  let := q.chartedSpace
  exact Diffeomorph.ext fun _ => rfl

/-- Groupoid composition law for `LinkPole.diffeomorphSupport` (F l.590–591). -/
@[simp] theorem linkPole_diffeomorphSupport_trans (p q r : LinkPole L) :
    letI := p.chartedSpace
    letI := q.chartedSpace
    letI := r.chartedSpace
    (p.diffeomorphSupport q).trans (q.diffeomorphSupport r) = p.diffeomorphSupport r := by
  let := p.chartedSpace
  let := q.chartedSpace
  let := r.chartedSpace
  exact Diffeomorph.ext fun x => Subtype.ext (p.transition_cocycle q r x.property)

/-- Reframing by a `NormalGauge` preserves stereographic transitions literally (F l.590–591,
596–598). -/
@[simp] theorem linkPole_transition_reframe (p q : LinkPole L) (g : NormalGauge L) :
    (reframePole p g).transition (reframePole q g) = p.transition q := rfl

end StereographicGroupoid

section PolePlacementGroupoid

/-- The stationary identity `PolePlacement` on any open time set `S` (F l.585–598). -/
def polePlacementRefl (S : TopologicalSpace.Opens ℝ) : PolePlacement S where
  motion := Diffeomorph.refl (𝓘(ℝ, ℝ).prod (𝓡 3)) (S × Sphere) ∞
  fst_motion _ := rfl

/-- The inverse of a `PolePlacement` obtained by inverting each time slice (F l.585–598). -/
def polePlacementSymm {S : TopologicalSpace.Opens ℝ} (A : PolePlacement S) : PolePlacement S where
  motion := A.motion.symm
  fst_motion x := A.fst_motion_symm x

/-- Timewise composition of two `PolePlacement`s on the same open time set `S` (F l.585–598). -/
def polePlacementComp {S : TopologicalSpace.Opens ℝ} (A B : PolePlacement S) :
    PolePlacement S where
  motion := A.motion.trans B.motion
  fst_motion x := (B.fst_motion (A.motion x)).trans (A.fst_motion x)

/-- Restriction of a `PolePlacement` to a smaller open time subset `V ≤ S` (F l.585–598). -/
def polePlacementRestrict {S V : TopologicalSpace.Opens ℝ} (A : PolePlacement S) (hVS : V ≤ S) :
    PolePlacement V where
  motion :=
    let inc : V → S := fun t => ⟨t.val, hVS t.property⟩
    have hinc : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ inc :=
      (ContMDiff.subtypeVal_comp_iff S inc).mp contMDiff_subtypeVal
    { toEquiv :=
        { toFun := fun z : V × Sphere => (z.1, (A.motion (inc z.1, z.2)).2)
          invFun := fun z : V × Sphere => (z.1, (A.motion.symm (inc z.1, z.2)).2)
          left_inv := fun z => by
            refine Prod.ext rfl ?_
            dsimp only
            have h1 : (inc z.1, (A.motion (inc z.1, z.2)).2) = A.motion (inc z.1, z.2) :=
              Prod.ext (A.fst_motion (inc z.1, z.2)).symm rfl
            rw [h1, A.motion.symm_apply_apply]
          right_inv := fun z => by
            refine Prod.ext rfl ?_
            dsimp only
            have h1 : (inc z.1, (A.motion.symm (inc z.1, z.2)).2) =
                A.motion.symm (inc z.1, z.2) :=
              Prod.ext (A.fst_motion_symm (inc z.1, z.2)).symm rfl
            rw [h1, A.motion.apply_symm_apply] }
      contMDiff_toFun :=
        contMDiff_fst.prodMk
          (contMDiff_snd.comp (A.motion.contMDiff.comp ((hinc.comp contMDiff_fst).prodMk
            contMDiff_snd)))
      contMDiff_invFun :=
        contMDiff_fst.prodMk
          (contMDiff_snd.comp (A.motion.symm.contMDiff.comp ((hinc.comp contMDiff_fst).prodMk
            contMDiff_snd))) }
  fst_motion _ := rfl

/-- The stationary placement fixes every pole (F l.590–591). -/
@[simp] theorem pole_polePlacementRefl (S : TopologicalSpace.Opens ℝ) (p : Sphere) (t : S) :
    (polePlacementRefl S).pole p t = p := rfl

/-- The stationary placement lifts via standard inverse stereographic projection (F l.590–591). -/
@[simp] theorem lift_polePlacementRefl (S : TopologicalSpace.Opens ℝ) (p : Sphere) (x : S × E3) :
    (polePlacementRefl S).lift p x = (stereographic' 3 p).symm x.2 := rfl

/-- The stationary placement projects via standard stereographic projection (F l.590–591). -/
@[simp] theorem project_polePlacementRefl (S : TopologicalSpace.Opens ℝ) (p : Sphere)
    (x : S × Sphere) : (polePlacementRefl S).project p x = stereographic' 3 p x.2 := rfl

/-- The stationary placement pulls back `p.equation` independently of time (F l.590–591). -/
@[simp] theorem equation_polePlacementRefl (S : TopologicalSpace.Opens ℝ) {L : FramedLink}
    (p : LinkPole L) (x : S × E3) :
    (polePlacementRefl S).equation L p.point x = p.equation x.2 := rfl

/-- Pole evaluation under composition of two `PolePlacement`s (F l.590–598). -/
theorem pole_polePlacementComp {S : TopologicalSpace.Opens ℝ} (A B : PolePlacement S)
    (p : Sphere) (t : S) :
    (polePlacementComp A B).pole p t = (B.motion (t, A.pole p t)).2 := by
  change (B.motion (A.motion (t, p))).2 = (B.motion (t, (A.motion (t, p)).2)).2
  have hfst : A.motion (t, p) = (t, (A.motion (t, p)).2) := Prod.ext (A.fst_motion _) rfl
  rw [← hfst]

/-- Left identity law for `polePlacementComp` (F l.585–598). -/
theorem polePlacementComp_refl_left {S : TopologicalSpace.Opens ℝ} (A : PolePlacement S) :
    (polePlacementComp (polePlacementRefl S) A).motion = A.motion :=
  Diffeomorph.ext fun _ => rfl

/-- Right identity law for `polePlacementComp` (F l.585–598). -/
theorem polePlacementComp_refl_right {S : TopologicalSpace.Opens ℝ} (A : PolePlacement S) :
    (polePlacementComp A (polePlacementRefl S)).motion = A.motion :=
  Diffeomorph.ext fun _ => rfl

/-- Left inverse law for `polePlacementComp` and `polePlacementSymm` (F l.585–598). -/
theorem polePlacementComp_symm_left {S : TopologicalSpace.Opens ℝ} (A : PolePlacement S) :
    (polePlacementComp (polePlacementSymm A) A).motion = (polePlacementRefl S).motion :=
  Diffeomorph.ext fun z => A.motion.apply_symm_apply z

/-- Right inverse law for `polePlacementComp` and `polePlacementSymm` (F l.585–598). -/
theorem polePlacementComp_symm_right {S : TopologicalSpace.Opens ℝ} (A : PolePlacement S) :
    (polePlacementComp A (polePlacementSymm A)).motion = (polePlacementRefl S).motion :=
  Diffeomorph.ext fun z => A.motion.symm_apply_apply z

/-- Associativity of `polePlacementComp` (F l.585–598). -/
theorem polePlacementComp_assoc {S : TopologicalSpace.Opens ℝ} (A B C : PolePlacement S) :
    (polePlacementComp (polePlacementComp A B) C).motion =
      (polePlacementComp A (polePlacementComp B C)).motion :=
  Diffeomorph.ext fun _ => rfl

/-- Pole evaluation under restriction to a smaller open time subset `V ≤ S` (F l.590–598). -/
@[simp] theorem pole_polePlacementRestrict {S V : TopologicalSpace.Opens ℝ} (A : PolePlacement S)
    (hVS : V ≤ S) (p : Sphere) (t : V) :
    (polePlacementRestrict A hVS).pole p t = A.pole p ⟨t.val, hVS t.property⟩ := rfl

/-- Reframing a `FramedLink` by a `NormalGauge` multiplies `A.equation L p z` pointwise by
`g.value (A.lift p z)` (F l.596–598). -/
theorem equation_reframe_polePlacement {S : TopologicalSpace.Opens ℝ} (A : PolePlacement S)
    {L : FramedLink} (g : NormalGauge L) (p : Sphere) (z : S × E3) :
    A.equation g.reframe p z = normalMul (g.value (A.lift p z)) (A.equation L p z) := rfl

/-- Quaternionic rotation from `p` to `q` has strictly positive real determinant `1`
(F l.590–598). -/
theorem det_quaternionRotation_pos (p q : Sphere) :
    0 < (PolePlacement.quaternionRotation p q).toLinearEquiv.toLinearMap.det := by
  rw [PolePlacement.det_quaternionRotation]
  exact zero_lt_one

/-- Quaternionic rotation maps the ambient pole vector `(p : E4)` to `(q : E4)` (F l.590–598). -/
theorem quaternionRotation_apply_coe (p q : Sphere) :
    PolePlacement.quaternionRotation p q (p : E4) = (q : E4) := by
  have h := congrArg (Subtype.val : Sphere → E4) (PolePlacement.quaternionRotation_pole p q)
  simpa only [LinearIsometryEquiv.coe_unitSphereEquiv_apply] using h

/-- Lifting the constant sphere path at `p` yields the stationary identity placement
(F l.590–598). -/
theorem ofSpherePath_const_motion (S : TopologicalSpace.Opens ℝ) (p : Sphere) (z : S × Sphere) :
    (PolePlacement.ofSpherePath p (fun _ : S => p) contMDiff_const).motion z = z := by
  simpa only [Prod.mk.eta] using
    PolePlacement.ofSpherePath_returns p (fun _ : S => p) contMDiff_const z.1 rfl z.2

end PolePlacementGroupoid

section ConnectingPolesAndTransport

/-- Bundled oriented quaternionic pole placement connecting two admissible poles `p q : LinkPole L`
with stationary left (`t ≤ 0`) and right (`1 ≤ t`) end bands, outward sphere orientation
preservation, and full link avoidance (F l.590–598). -/
structure ConnectingPolePlacement {L : FramedLink} (p q : LinkPole L) where
  /-- The underlying globally defined oriented pole placement. -/
  placement : PolePlacement AllTimes
  /-- Stationary identity on the left end band `t ≤ 0`. -/
  stationary_left : ∀ (t : AllTimes) (x : Sphere), (t : ℝ) ≤ 0 → placement.motion (t, x) = (t, x)
  /-- Stationary quaternionic target alignment on the right end band `1 ≤ t`. -/
  stationary_right : ∀ (t : AllTimes) (x : Sphere), 1 ≤ (t : ℝ) →
    placement.motion (t, x) =
      (t, (PolePlacement.quaternionRotation p.point q.point).unitSphereEquiv x)
  /-- Outward sphere orientation preservation at every time slice and point. -/
  preserves_orientation : ∀ (t : AllTimes) (x : Sphere),
    let o := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.orientation.sphereOrientation
    Manifold.Orientation.IsOrientationPreservingAt o o (fun y => (placement.motion (t, y)).2) x
  /-- The moving pole avoids `linkSupport L` at every real time `t`. -/
  avoids_link : ∀ t : AllTimes, (placement.pole p.point t : E4) ∉ linkSupport L

namespace ConnectingPolePlacement

variable {L : FramedLink} {p q : LinkPole L}

/-- Every pair of admissible poles `p q : LinkPole L` admits a `ConnectingPolePlacement`
(F l.590–598). -/
theorem exists_between (p q : LinkPole L) : Nonempty (ConnectingPolePlacement p q) := by
  obtain ⟨A, hL, hR, hor, hav⟩ := LinkPole.exists_connectingPlacement p q
  exact ⟨⟨A, hL, hR, hor, hav⟩⟩

/-- Canonical choice of `ConnectingPolePlacement p q`. -/
def ofPoles (p q : LinkPole L) : ConnectingPolePlacement p q :=
  Classical.choice (exists_between p q)

/-- On the left end band `t ≤ 0`, the moving pole equals `p.point` (F l.590–598). -/
theorem pole_le_zero (C : ConnectingPolePlacement p q) {t : AllTimes} (ht : (t : ℝ) ≤ 0) :
    C.placement.pole p.point t = p.point := by
  change (C.placement.motion (t, p.point)).2 = p.point
  rw [C.stationary_left t p.point ht]

/-- On the right end band `1 ≤ t`, the moving pole equals `q.point` (F l.590–598). -/
theorem pole_one_le (C : ConnectingPolePlacement p q) {t : AllTimes} (ht : 1 ≤ (t : ℝ)) :
    C.placement.pole p.point t = q.point := by
  change (C.placement.motion (t, p.point)).2 = q.point
  rw [C.stationary_right t p.point ht]
  exact PolePlacement.quaternionRotation_pole p.point q.point

/-- On the left end band `t ≤ 0`, the moving projection agrees with standard stereographic
projection from `p.point` (F l.590–598). -/
theorem project_le_zero (C : ConnectingPolePlacement p q) {t : AllTimes} (ht : (t : ℝ) ≤ 0)
    (u : Sphere) : C.placement.project p.point (t, u) = stereographic' 3 p.point u := by
  have hsymm : C.placement.motion.symm (t, u) = (t, u) := by
    apply C.placement.motion.injective
    change C.placement.motion (C.placement.motion.symm (t, u)) = C.placement.motion (t, u)
    rw [C.placement.motion.apply_symm_apply, C.stationary_left t u ht]
  simp [PolePlacement.project, hsymm]

/-- On the right end band `1 ≤ t`, the moving projection differs from standard stereographic
projection at `q.point` by the explicit orthogonal model map of `quaternionRotation p q`
(F l.590–598). -/
theorem project_one_le_standard (C : ConnectingPolePlacement p q) {t : AllTimes}
    (ht : 1 ≤ (t : ℝ)) (u : Sphere) :
    stereographic' 3 q.point u =
      (PolePlacement.quaternionRotation p.point q.point).toLinearIsometry.stereographicModelMap
        p.point (C.placement.project p.point (t, u)) := by
  let R := PolePlacement.quaternionRotation p.point q.point
  have hsymm : C.placement.motion.symm (t, u) = (t, R.symm.unitSphereEquiv u) := by
    apply C.placement.motion.injective
    change C.placement.motion (C.placement.motion.symm (t, u)) =
      C.placement.motion (t, R.symm.unitSphereEquiv u)
    rw [C.placement.motion.apply_symm_apply, C.stationary_right t _ ht]
    refine Prod.ext rfl (Subtype.ext ?_)
    simpa only [LinearIsometryEquiv.coe_unitSphereEquiv_apply] using
      (R.apply_symm_apply u.val).symm
  have hproj : C.placement.project p.point (t, u) =
      stereographic' 3 p.point (R.symm.unitSphereEquiv u) := by
    simp [PolePlacement.project, hsymm]
  rw [hproj]
  have hPole : R.toLinearIsometry.unitSphereMap p.point = q.point := by
    apply Subtype.ext
    simpa only [LinearIsometry.coe_unitSphereMap_apply,
      LinearIsometryEquiv.coe_unitSphereEquiv_apply, LinearIsometryEquiv.coe_toLinearIsometry, R]
      using congrArg (Subtype.val : Sphere → E4)
        (PolePlacement.quaternionRotation_pole p.point q.point)
  have hPoint : R.toLinearIsometry.unitSphereMap (R.symm.unitSphereEquiv u) = u := by
    apply Subtype.ext
    simpa only [LinearIsometry.coe_unitSphereMap_apply,
      LinearIsometryEquiv.coe_unitSphereEquiv_apply, LinearIsometryEquiv.coe_toLinearIsometry]
      using R.apply_symm_apply u.val
  have h := R.toLinearIsometry.stereographic'_unitSphereMap (n := 3) (m := 3)
    p.point (R.symm.unitSphereEquiv u)
  rw [hPole, hPoint] at h
  exact h

/-- On the left end band `t ≤ 0`, the pulled-back moving normal equation equals `p.equation`
(F l.590–598). -/
theorem equation_le_zero (C : ConnectingPolePlacement p q) {t : AllTimes} (ht : (t : ℝ) ≤ 0)
    (x : E3) : C.placement.equation L p.point (t, x) = p.equation x := by
  change L.f ((C.placement.motion (t, (stereographic' 3 p.point).symm x)).2 : E4) = p.equation x
  rw [C.stationary_left t _ ht]
  rfl

/-- Every projected link point avoids the moving pole at all times (F l.590–598). -/
theorem avoids_spherePoint (C : ConnectingPolePlacement p q) (t : AllTimes) (x : p.support) :
    PolePlacement.spherePoint p x ≠ C.placement.pole p.point t := by
  intro h
  exact C.avoids_link t (h ▸ x.property)

/-- At every time `t` and every link point `x : p.support`, the projected point is a regular
point of `C.placement.equation L p.point` (F l.590–598). -/
theorem isRegularPoint_all_times (C : ConnectingPolePlacement p q) (t : AllTimes)
    (x : p.support) :
    IsRegularPoint ((𝓘(ℝ, ℝ)).prod (𝓡 3)) 𝓘(ℝ, E2) (C.placement.equation L p.point)
      (t, C.placement.project p.point (t, PolePlacement.spherePoint p x)) :=
  C.placement.isRegularPoint_equation p p.point t x (C.avoids_spherePoint t x)

/-- On any compact time interval `[l, r]`, the entire projected link trace stays inside some open
ball `ball (0 : E3) R` (`0 < R`), yielding a canonical closed avoided exterior `(ball 0 R)ᶜ`
(F l.585–598). -/
theorem exists_exterior_ball (C : ConnectingPolePlacement p q) (l r : ℝ) :
    ∃ R : ℝ, 0 < R ∧ ∀ (t : AllTimes) (x : p.support), (t : ℝ) ∈ Icc l r →
      C.placement.project p.point (t, PolePlacement.spherePoint p x) ∈ ball (0 : E3) R := by
  let f : Icc l r × p.support → E3 := fun z =>
    C.placement.project p.point (⟨z.1.val, trivial⟩, PolePlacement.spherePoint p z.2)
  have hcont : Continuous f := by
    refine continuous_iff_continuousAt.mpr fun z => ?_
    let g : Icc l r × p.support → AllTimes × Sphere :=
      fun w => (⟨w.1.val, trivial⟩, PolePlacement.spherePoint p w.2)
    have hg : Continuous g :=
      ((continuous_subtypeVal.comp continuous_fst).subtype_mk _).prodMk
        ((isSmoothEmbedding_stereographic'_symm (k := ∞) p.point).contMDiff.continuous.comp
          (continuous_subtypeVal.comp continuous_snd))
    have hproj : ContinuousAt (C.placement.project p.point) (g z) :=
      (C.placement.contMDiffAt_project p.point (g z)
        (C.avoids_spherePoint ⟨z.1.val, trivial⟩ z.2)).continuousAt
    change ContinuousAt (C.placement.project p.point ∘ g) z
    exact hproj.comp hg.continuousAt
  have hcomp : IsCompact (range f) := isCompact_range hcont
  obtain ⟨R₀, hR₀⟩ := hcomp.isBounded.subset_closedBall (0 : E3)
  refine ⟨max R₀ 0 + 1, by linarith [le_max_right R₀ 0], fun t x ht => ?_⟩
  have hmem : f (⟨t.val, ht⟩, x) ∈ closedBall (0 : E3) R₀ := hR₀ ⟨(⟨t.val, ht⟩, x), rfl⟩
  rw [mem_closedBall_zero_iff] at hmem
  rw [mem_ball_zero_iff]
  linarith [le_max_left R₀ 0]

/-- **Cross-Leaf Framed Transport Theorem (`ConnectingPoles` × `PolePlacement` × `PolePath`):**
Every `ConnectingPolePlacement p q` admits a compactly supported framed `SpatialTransport` on
`[0, 1]` fixing a canonical exterior `(ball 0 R)ᶜ` (with `0 < R`), carrying `p.support` at time
`0` to the projected link at every time `t ∈ [0, 1]` while preserving the full defining normal
equation germ (F l.585–598). -/
theorem exists_framedTransport_unitInterval (C : ConnectingPolePlacement p q) :
    ∃ (R : ℝ), 0 < R ∧
      ∃ P : SpatialTransport E3 0 (ball (0 : E3) R)ᶜ,
        (∀ t : AllTimes, (t : ℝ) ∈ Icc (0 : ℝ) 1 → ∀ x : p.support,
          P.motion t (x : E3) =
            C.placement.project p.point (t, PolePlacement.spherePoint p x)) ∧
        ∀ᶠ z in 𝓝ˢ ({t : AllTimes | (t : ℝ) ∈ Icc (0 : ℝ) 1} ×ˢ p.support),
          C.placement.equation L p.point (z.1, P.motion z.1 z.2) = p.equation z.2 := by
  obtain ⟨R, hR, hball⟩ := C.exists_exterior_ball (-1) 2
  let S : TopologicalSpace.Opens ℝ := ⟨Ioo (-1) 2, isOpen_Ioo⟩
  let A : PolePlacement S := polePlacementRestrict C.placement (le_top : S ≤ AllTimes)
  have hS : Icc (-1 / 2 : ℝ) (3 / 2) ⊆ S := fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hAvoid : ∀ (t : S) (x : p.support), PolePlacement.spherePoint p x ≠ A.pole p.point t :=
    fun t x => C.avoids_spherePoint ⟨t.val, trivial⟩ x
  have hprojA (t : S) (u : Sphere) :
      A.project p.point (t, u) = C.placement.project p.point (⟨t.val, trivial⟩, u) := rfl
  have hExt : ∀ (t : S) (x : p.support),
      A.project p.point (t, PolePlacement.spherePoint p x) ∉ (ball (0 : E3) R)ᶜ := by
    intro t x
    rw [Set.notMem_compl_iff, hprojA]
    exact hball ⟨t.val, trivial⟩ x ⟨le_of_lt t.property.1, le_of_lt t.property.2⟩
  obtain ⟨P, hpath, hgerm⟩ := A.exists_framedTransport p p.point
    (show (-1 / 2 : ℝ) < 0 by norm_num) (show (0 : ℝ) ≤ 1 by norm_num)
    (show (1 : ℝ) < 3 / 2 by norm_num) hS hAvoid isOpen_ball.isClosed_compl hExt
  have h0S : (0 : ℝ) ∈ S := hS ⟨by norm_num, by norm_num⟩
  have hbase (x : p.support) :
      A.project p.point (⟨0, h0S⟩, PolePlacement.spherePoint p x) = (x : E3) := by
    rw [hprojA, C.project_le_zero (t := ⟨0, trivial⟩) (le_refl 0)]
    exact (stereographic' 3 p.point).right_inv (by simp)
  have hrange :
      range (fun x : p.support => A.project p.point (⟨0, h0S⟩, PolePlacement.spherePoint p x)) =
        p.support := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      dsimp only
      rw [hbase x]
      exact x.property
    · intro hy
      exact ⟨⟨y, hy⟩, hbase ⟨y, hy⟩⟩
  have heqA (t : S) (y : E3) :
      A.equation L p.point (t, y) = C.placement.equation L p.point (⟨t.val, trivial⟩, y) := rfl
  have heq0 (y : E3) : A.equation L p.point (⟨0, h0S⟩, y) = p.equation y := by
    rw [heqA]
    exact C.equation_le_zero (t := ⟨0, trivial⟩) (le_refl 0) y
  refine ⟨R, hR, P, ?_, ?_⟩
  · intro t ht x
    have htS : (t : ℝ) ∈ S := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    simpa only [hbase x, hprojA] using hpath ⟨t.val, htS⟩ ht x
  · rw [hrange] at hgerm
    obtain ⟨U, hU, hsub, hUeq⟩ := eventually_nhdsSet_iff_exists.mp hgerm
    let inc : S × E3 → AllTimes × E3 := fun z => (⟨z.1.val, trivial⟩, z.2)
    have hincOpen : IsOpen (inc '' U) := by
      let proj : S × E3 → ℝ × E3 := fun z => (z.1.val, z.2)
      let lift : AllTimes × E3 → ℝ × E3 := fun z => (z.1.val, z.2)
      have hpre : inc '' U = lift ⁻¹' (proj '' U) := by
        ext ⟨t, y⟩
        constructor
        · rintro ⟨⟨s, y'⟩, hsU, hEq⟩
          obtain ⟨ht, rfl⟩ := Prod.mk.inj hEq
          have hsEq : s.val = t.val := congrArg Subtype.val ht
          exact ⟨(s, y'), hsU, Prod.ext hsEq rfl⟩
        · rintro ⟨⟨s, y'⟩, hsU, hEq⟩
          obtain ⟨hsEq, rfl⟩ := Prod.mk.inj hEq
          exact ⟨(s, y'), hsU, Prod.ext (Subtype.ext hsEq) rfl⟩
      rw [hpre]
      have hprojOpen : IsOpen (proj '' U) :=
        ((S.isOpen.isOpenEmbedding_subtypeVal.prodMap Topology.IsOpenEmbedding.id).isOpenMap U hU)
      exact hprojOpen.preimage (continuous_subtypeVal.prodMap continuous_id)
    refine eventually_nhdsSet_iff_exists.mpr ⟨inc '' U, hincOpen, ?_, ?_⟩
    · rintro ⟨t, y⟩ ⟨ht, hy⟩
      have htS : (t : ℝ) ∈ S := ⟨by linarith [ht.1], by linarith [ht.2]⟩
      exact ⟨(⟨t.val, htS⟩, y), hsub ⟨ht, hy⟩, rfl⟩
    · rintro _ ⟨⟨t, y⟩, hty, rfl⟩
      have h1 := hUeq (t, y) hty
      rw [heqA, heq0] at h1
      exact h1

end ConnectingPolePlacement

end ConnectingPolesAndTransport

end PoleGroupoidAndTransport

/-! ### Section 4: Positive Meridional Disks, Axis Groupoid, Framing Comparison & Coherence -/

section MeridianAndFramingComparison

/-- Bundled positive meridional disk loop package for an actual framed spherical link `L`
(F l.590–598, 1756–1762; MWW Lemma 4.11). -/
structure MeridianLoopPackage (L : FramedLink) where
  /-- The underlying positively oriented meridional disk meeting `linkSupport L` once at `0`. -/
  meridian : PositiveMeridianDisk L

namespace MeridianLoopPackage

variable {L : FramedLink}

/-- **Unconditional Existence Through Every Link Point:** every point `x : linkSupport L` is the
center of a `MeridianLoopPackage L` without requiring a pre-chosen pole (F l.590–598,
MWW Lemma 4.11). -/
theorem exists_at_linkPoint (L : FramedLink) (x : linkSupport L) :
    ∃ M : MeridianLoopPackage L, (M.meridian.disk 0 : E4) = (x : E4) := by
  obtain ⟨p⟩ := nonempty_linkPole L
  let xp : p.support := ⟨p.project x, by
    change p.lift (p.project x) ∈ linkSupport L
    rw [p.lift_project x]
    exact x.property⟩
  obtain ⟨D, hD⟩ := PositiveMeridianDisk.exists_at p xp
  refine ⟨⟨D⟩, ?_⟩
  have hcoe := congrArg (Subtype.val : Sphere → E4) hD
  exact hcoe.trans (p.lift_project x)

/-- Transfer a `MeridianLoopPackage` across any `NormalGauge` reframing (F l.590–598). -/
def reframe (M : MeridianLoopPackage L) (g : NormalGauge L) : MeridianLoopPackage g.reframe :=
  ⟨reframeMeridianDisk M.meridian g⟩

/-- Transfer a `MeridianLoopPackage` across any integer twist `g.twist n` (F l.590–598). -/
def twist (M : MeridianLoopPackage L) (g : NormalGauge L) (n : ℤ) :
    MeridianLoopPackage (g.twist n) :=
  ⟨twistMeridianDisk M.meridian g n⟩

/-- The boundary pole loop of a `MeridianLoopPackage` avoids `linkSupport L` at all times and
closes up at `t = 1` (F l.590–598). -/
theorem track_loop_properties (M : MeridianLoopPackage L) :
    M.meridian.track 1 = M.meridian.track 0 ∧
      ∀ t : ℝ, (M.meridian.track t : E4) ∉ linkSupport L :=
  ⟨M.meridian.track_one, M.meridian.avoids_track⟩

/-- The disk contraction avoids `linkSupport L` along the entire boundary of `[0, 1] × [0, 1]`,
meets `linkSupport L` at the unique interior point `(1/2, 1/2)`, and crosses with strictly
positive normal determinant (F l.590–598, MWW Lemma 4.11). -/
theorem contraction_boundary_and_unique_positive_collision (M : MeridianLoopPackage L) :
    ((∀ t : ℝ, (M.meridian.contractingTrack 0 t : E4) ∉ linkSupport L) ∧
      (∀ t : ℝ, (M.meridian.contractingTrack 1 t : E4) ∉ linkSupport L) ∧
      (∀ s : ℝ, (M.meridian.contractingTrack s 0 : E4) ∉ linkSupport L) ∧
      (∀ s : ℝ, (M.meridian.contractingTrack s 1 : E4) ∉ linkSupport L)) ∧
    (∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      (M.meridian.contractingTrack s t : E4) ∈ linkSupport L ↔ s = 1 / 2 ∧ t = 1 / 2) ∧
    0 < LinearMap.det
      (fderiv ℝ (fun z : E2 => L.f (M.meridian.contractingTrack (z 0) (z 1)))
        (WithLp.toLp 2 ![(1 : ℝ) / 2, 1 / 2])).toLinearMap := by
  obtain ⟨hb0, hb1, hs0, hs1⟩ := M.meridian.contractingTrack_boundary
  refine ⟨⟨fun t => by rw [hb0 t]; exact M.meridian.base.avoids,
      fun t => by rw [hb1 t]; exact M.meridian.avoids_track t,
      fun s => by rw [hs0 s]; exact M.meridian.base.avoids,
      fun s => by rw [hs1 s]; exact M.meridian.base.avoids⟩,
    fun s hs t ht => M.meridian.contractingTrack_meets_iff hs ht,
    M.meridian.contractingTrack_positive⟩

/-- At both endpoint times `t = 0` and `t = 1`, the fixed-link trace of the meridional placement
recovers the exact reference normal equation `M.meridian.base.equation` everywhere in `E3`
(F l.1756–1762). -/
theorem fixedLinkTrace_returns_both_ends (M : MeridianLoopPackage L) (t : AllTimes)
    (ht : (t : ℝ) = 0 ∨ (t : ℝ) = 1) (x : E3) :
    (M.meridian.placement.fixedLinkTrace M.meridian.base).f (t, x) = M.meridian.base.equation x :=
  M.meridian.placement.fixedLinkTrace_frame_at_return M.meridian.base t
    (M.meridian.placement_returns t ht) x

/-- Every `MeridianLoopPackage` admits a compactly supported framed `SpatialTransport` on `[0, 1]`
realizing its meridional pole loop in `E3` while preserving the full defining normal equation
germ (F l.590–598). -/
theorem exists_framedTransport (M : MeridianLoopPackage L) :
    ∃ P : SpatialTransport E3 0 (∅ : Set E3),
      (∀ t : AllTimes, (t : ℝ) ∈ Icc (0 : ℝ) 1 → ∀ x : M.meridian.base.support,
        P.motion t (x : E3) =
          M.meridian.placement.project M.meridian.base.point
            (t, PolePlacement.spherePoint M.meridian.base x)) ∧
      ∀ᶠ z in 𝓝ˢ ({t : AllTimes | (t : ℝ) ∈ Icc (0 : ℝ) 1} ×ˢ M.meridian.base.support),
        M.meridian.placement.equation L M.meridian.base.point (z.1, P.motion z.1 z.2) =
          M.meridian.base.equation z.2 := by
  have hAvoid : ∀ (t : AllTimes) (x : M.meridian.base.support),
      PolePlacement.spherePoint M.meridian.base x ≠
        M.meridian.placement.pole M.meridian.base.point t := by
    intro t x h
    rw [M.meridian.pole_placement] at h
    exact M.meridian.avoids_track t (h ▸ x.property)
  obtain ⟨P, hpath, hgerm⟩ := M.meridian.placement.exists_framedTransport M.meridian.base
    M.meridian.base.point (show (-1 : ℝ) < 0 by norm_num) (show (0 : ℝ) ≤ 1 by norm_num)
    (show (1 : ℝ) < 2 by norm_num) (fun _ _ => trivial) hAvoid isClosed_empty
    (fun _ _ h => False.elim h)
  have hbase (x : M.meridian.base.support) :
      M.meridian.placement.project M.meridian.base.point
        (⟨0, trivial⟩, PolePlacement.spherePoint M.meridian.base x) = (x : E3) := by
    have hsymm : M.meridian.placement.motion.symm
        (⟨0, trivial⟩, PolePlacement.spherePoint M.meridian.base x) =
        (⟨0, trivial⟩, PolePlacement.spherePoint M.meridian.base x) := by
      apply M.meridian.placement.motion.injective
      change M.meridian.placement.motion (M.meridian.placement.motion.symm _) =
        M.meridian.placement.motion _
      rw [M.meridian.placement.motion.apply_symm_apply]
      exact (M.meridian.placement_returns ⟨0, trivial⟩ (Or.inl rfl) _).symm
    rw [PolePlacement.project, hsymm]
    exact (stereographic' 3 M.meridian.base.point).right_inv (by simp)
  have hrange :
      range (fun x : M.meridian.base.support =>
        M.meridian.placement.project M.meridian.base.point
          (⟨0, trivial⟩, PolePlacement.spherePoint M.meridian.base x)) =
        M.meridian.base.support := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      dsimp only
      rw [hbase x]
      exact x.property
    · intro hy; exact ⟨⟨y, hy⟩, hbase ⟨y, hy⟩⟩
  have heq0 (y : E3) :
      M.meridian.placement.equation L M.meridian.base.point (⟨0, trivial⟩, y) =
        M.meridian.base.equation y := by
    have hret := M.fixedLinkTrace_returns_both_ends ⟨0, trivial⟩ (Or.inl rfl) y
    rw [PolePlacement.fixedLinkTrace_equation] at hret
    exact hret
  refine ⟨P, fun t ht x => by simpa only [hbase x] using hpath t ht x, ?_⟩
  rw [hrange] at hgerm
  exact hgerm.mono fun z hz => hz.trans (heq0 z.2)

end MeridianLoopPackage

section SamePoleAxesGroupoid

variable {S : TopologicalSpace.Opens ℝ}

/-- Explicit exposed time-preserving change of stereographic axes along a shared pole path,
witnessing the groupoid structure of axis changes on `S × E3` (F l.596–598, MWW Def. 4.10). -/
def samePoleAxisChange (A B : PolePlacement S) (p : Sphere)
    (h : ∀ t, A.pole p t = B.pole p t) :
    (S × E3) ≃ₘ⟮((𝓘(ℝ, ℝ)).prod (𝓡 3)), ((𝓘(ℝ, ℝ)).prod (𝓡 3))⟯ (S × E3) where
  toEquiv :=
    { toFun := fun z => (z.1, B.project p (z.1, A.lift p z))
      invFun := fun z => (z.1, A.project p (z.1, B.lift p z))
      left_inv := fun z => by
        refine Prod.ext rfl ?_
        dsimp only
        have hne : A.lift p z ≠ B.pole p z.1 := by
          rw [← h z.1]
          exact A.lift_mem_poleComplement p z
        rw [B.lift_project p (z.1, A.lift p z) hne, A.project_lift]
      right_inv := fun z => by
        refine Prod.ext rfl ?_
        dsimp only
        have hne : B.lift p z ≠ A.pole p z.1 := by
          rw [h z.1]
          exact B.lift_mem_poleComplement p z
        rw [A.lift_project p (z.1, B.lift p z) hne, B.project_lift] }
  contMDiff_toFun :=
    contMDiff_fst.prodMk fun z => by
      have hne : A.lift p z ≠ B.pole p z.1 := by
        rw [← h z.1]
        exact A.lift_mem_poleComplement p z
      exact ContMDiffAt.comp (f := fun w : S × E3 => (w.1, A.lift p w)) (g := B.project p) z
        (B.contMDiffAt_project p (z.1, A.lift p z) hne)
        (contMDiff_fst.prodMk (A.contMDiff_lift p)).contMDiffAt
  contMDiff_invFun :=
    contMDiff_fst.prodMk fun z => by
      have hne : B.lift p z ≠ A.pole p z.1 := by
        rw [h z.1]
        exact B.lift_mem_poleComplement p z
      exact ContMDiffAt.comp (f := fun w : S × E3 => (w.1, B.lift p w)) (g := A.project p) z
        (A.contMDiffAt_project p (z.1, B.lift p z) hne)
        (contMDiff_fst.prodMk (B.contMDiff_lift p)).contMDiffAt

/-- `samePoleAxisChange` preserves the time coordinate identically (F l.596–598). -/
@[simp] theorem samePoleAxisChange_fst (A B : PolePlacement S) (p : Sphere)
    (h : ∀ t, A.pole p t = B.pole p t) (z : S × E3) :
    (samePoleAxisChange A B p h z).1 = z.1 := rfl

/-- Groupoid identity law for `samePoleAxisChange` (F l.596–598). -/
@[simp] theorem samePoleAxisChange_refl (A : PolePlacement S) (p : Sphere) :
    samePoleAxisChange A A p (fun _ => rfl) =
      Diffeomorph.refl ((𝓘(ℝ, ℝ)).prod (𝓡 3)) (S × E3) ∞ :=
  Diffeomorph.ext fun z => Prod.ext rfl (A.project_lift p z)

/-- Groupoid inverse law for `samePoleAxisChange` (F l.596–598). -/
@[simp] theorem samePoleAxisChange_symm (A B : PolePlacement S) (p : Sphere)
    (h : ∀ t, A.pole p t = B.pole p t) :
    (samePoleAxisChange A B p h).symm = samePoleAxisChange B A p (fun t => (h t).symm) :=
  Diffeomorph.ext fun _ => rfl

/-- Groupoid composition law for `samePoleAxisChange` across three placements sharing the
same pole path (F l.596–598). -/
theorem samePoleAxisChange_trans (A B C : PolePlacement S) (p : Sphere)
    (h₁ : ∀ t, A.pole p t = B.pole p t) (h₂ : ∀ t, B.pole p t = C.pole p t) :
    (samePoleAxisChange A B p h₁).trans (samePoleAxisChange B C p h₂) =
      samePoleAxisChange A C p (fun t => (h₁ t).trans (h₂ t)) := by
  refine Diffeomorph.ext fun z => Prod.ext rfl ?_
  change C.project p (z.1, B.lift p (z.1, B.project p (z.1, A.lift p z))) =
    C.project p (z.1, A.lift p z)
  have hne : A.lift p z ≠ B.pole p z.1 := by
    rw [← h₁ z.1]
    exact A.lift_mem_poleComplement p z
  rw [B.lift_project p (z.1, A.lift p z) hne]

/-- `samePoleAxisChange` preserves both carrier and normal equation of `fixedLinkTrace`
(F l.596–598, MWW Def. 4.10). -/
theorem samePoleAxisChange_fixedLinkTrace {L : FramedLink} (A B : PolePlacement S)
    (p : LinkPole L) (h : ∀ t, A.pole p.point t = B.pole p.point t) (z : S × E3) :
    let w := samePoleAxisChange A B p.point h z
    (w ∈ (B.fixedLinkTrace p).carrier ↔ z ∈ (A.fixedLinkTrace p).carrier) ∧
      (B.fixedLinkTrace p).f w = (A.fixedLinkTrace p).f z := by
  have hne : A.lift p.point z ≠ B.pole p.point z.1 := by
    rw [← h z.1]
    exact A.lift_mem_poleComplement p.point z
  have hlift : B.lift p.point (samePoleAxisChange A B p.point h z) = A.lift p.point z :=
    B.lift_project p.point (z.1, A.lift p.point z) hne
  dsimp only
  rw [PolePlacement.mem_fixedLinkTrace, PolePlacement.mem_fixedLinkTrace,
    PolePlacement.fixedLinkTrace_equation, PolePlacement.fixedLinkTrace_equation, hlift]
  exact ⟨Iff.rfl, rfl⟩

/-- If two placements sharing the same pole path both return to the identity at time `t`, then
`PolePlacement.samePoleAxes` fixes the entire slice `{t} × E3` (F l.596–598). -/
theorem samePoleAxes_at_common_return (A B : PolePlacement S) (p : Sphere)
    (h : ∀ t, A.pole p t = B.pole p t) (t : S)
    (hA : ∀ u : Sphere, A.motion (t, u) = (t, u))
    (hB : ∀ u : Sphere, B.motion (t, u) = (t, u)) (x : E3) :
    A.samePoleAxes B p h (t, x) = (t, x) :=
  A.samePoleAxes_at_common_axes B p h t (fun u => (hA u).trans (hB u).symm) x

end SamePoleAxesGroupoid

/-- Bundled comparison of fixed-link and carried-link traces during a frame-only turn that fixes
the spherical link pointwise and returns to the identity on a prescribed set of return times
(F l.590–598, 1756–1762). -/
structure FrameOnlyTurnPackage {S : TopologicalSpace.Opens ℝ} {L : FramedLink}
    (A : PolePlacement S) (p : LinkPole L) where
  /-- The chart motion fixes every point of `linkSupport L` at all times. -/
  fixes_link : ∀ (t : S) (u : Sphere), (u : E4) ∈ linkSupport L → A.motion (t, u) = (t, u)
  /-- Prescribed set of return times where the entire sphere motion is the identity. -/
  returnTimes : Set S
  /-- At every return time, the motion fixes the entire sphere. -/
  returns : ∀ t ∈ returnTimes, ∀ u : Sphere, A.motion (t, u) = (t, u)

namespace FrameOnlyTurnPackage

variable {S : TopologicalSpace.Opens ℝ} {L : FramedLink}
  {A : PolePlacement S} {p : LinkPole L}

/-- The moving pole avoids `linkSupport L` at all times whenever the motion fixes the link
pointwise (F l.590–598). -/
theorem pole_avoids_link (T : FrameOnlyTurnPackage A p) (t : S) :
    (A.pole p.point t : E4) ∉ linkSupport L := by
  intro hmem
  have h1 : A.motion (t, A.pole p.point t) = (t, A.pole p.point t) :=
    T.fixes_link t (A.pole p.point t) hmem
  have h2 : A.motion (t, p.point) = (t, A.pole p.point t) :=
    Prod.ext (A.fst_motion _) rfl
  have heq : p.point = A.pole p.point t :=
    congrArg Prod.snd (A.motion.injective (h2.trans h1.symm))
  exact p.avoids (heq ▸ hmem)

/-- Fixed and carried link traces have identical carriers equal to the product `univ ×ˢ p.support`,
and the parametrized fixed trace is the literal product map (F l.1756–1762). -/
theorem carrier_and_parametrized_product (T : FrameOnlyTurnPackage A p) :
    (A.fixedLinkTrace p).carrier = (A.carriedLinkTrace p).carrier ∧
      (A.fixedLinkTrace p).carrier = univ ×ˢ p.support ∧
      A.carriedLinkTrace p = ⟨univ ×ˢ p.support, p.equation ∘ Prod.snd⟩ ∧
      (fun z : S × p.support => (z.1, A.project p.point (z.1, PolePlacement.spherePoint p z.2))) =
        (fun z => (z.1, z.2.val)) :=
  ⟨A.fixedLinkTrace_carrier_eq_carried p T.fixes_link,
    A.fixedLinkTrace_carrier_eq_product p T.fixes_link,
    A.carriedLinkTrace_eq_product p,
    A.fixedTrace_eq_product p fun t x =>
      congrArg Prod.snd (T.fixes_link t (PolePlacement.spherePoint p x) x.property)⟩

/-- At every return time `t ∈ T.returnTimes`, the fixed-link trace, the carried-link trace, and
the reference pole equation agree at every point `y : E3` (including off-link) (F l.1759–1762). -/
theorem return_slice_equations_eq (T : FrameOnlyTurnPackage A p) {t : S} (ht : t ∈ T.returnTimes)
    (y : E3) :
    (A.fixedLinkTrace p).f (t, y) = (A.carriedLinkTrace p).f (t, y) ∧
      (A.fixedLinkTrace p).f (t, y) = p.equation y :=
  ⟨A.fixedLinkTrace_frame_eq_carried p t (T.returns t ht) y,
    A.fixedLinkTrace_frame_at_return p t (T.returns t ht) y⟩

/-- Reframing by any `NormalGauge` preserves a `FrameOnlyTurnPackage` and multiplies both fixed
and carried defining equations by `normalMul` (F l.596–598, 1756–1762). -/
def reframe (T : FrameOnlyTurnPackage A p) (g : NormalGauge L) :
    FrameOnlyTurnPackage A (reframePole p g) where
  fixes_link := T.fixes_link
  returnTimes := T.returnTimes
  returns := T.returns

/-- Equivariance of fixed and carried trace equations under `NormalGauge` reframing
(F l.596–598). -/
theorem reframe_trace_equations (g : NormalGauge L) (z : S × E3) :
    (A.fixedLinkTrace (reframePole p g)).f z =
        normalMul (g.value (A.lift p.point z)) ((A.fixedLinkTrace p).f z) ∧
      (A.carriedLinkTrace (reframePole p g)).f z =
        normalMul (g.value (p.lift z.2)) ((A.carriedLinkTrace p).f z) := by
  refine ⟨?_, ?_⟩
  · rw [PolePlacement.fixedLinkTrace_equation, PolePlacement.fixedLinkTrace_equation]
    rfl
  · change A.carriedEquation p.point g.reframe z =
      normalMul (g.value (p.lift z.2)) (A.carriedEquation p.point L z)
    rw [A.carriedEquation_eq p.point g.reframe z, A.carriedEquation_eq p.point L z]
    rfl

end FrameOnlyTurnPackage

section SignedEvaluatorCoherence

open CategoryTheory Gl2.Tangle

variable {R : Type} [CommRing R] {P : Gl2.Pigments R} {k : Type} [CommRing k]
  [Algebra k R] [Invertible (2 : R)]
  {Event : {C : Type} → Diagram P k C → Diagram P k C → Type*}
  (eventMap : ∀ {C : Type} {D E : Diagram P k C}, Event D E → (D.complex ⟶ E.complex))

/-- Shifted identity evaluation and transitive signed homotopy comparison for independently cut
readings of a frame-only turn sharing a common product reference and writhe shift
(F l.1272–1282, 1756–1762). -/
theorem frameOnly_shifted_comparison_chain {D : Diagram P k Empty} (shift : ℤ)
    {K : Cx (FoamCat P k Empty)} (endpoint : K ≅ (FoamCat.shiftCx shift).obj D.complex)
    (fixed mid carried : K ⟶ K)
    (comp₁ : Gl2.Tangle.Movie.SignedEvaluatorComparison endpoint endpoint fixed mid
      ((FoamCat.shiftCx shift).map ((Gl2.Tangle.Movie.identity D).map eventMap))
      ((FoamCat.shiftCx shift).map ((Gl2.Tangle.Movie.identity D).map eventMap))
      Cx.Homotopic)
    (comp₂ : Gl2.Tangle.Movie.SignedEvaluatorComparison endpoint endpoint mid carried
      ((FoamCat.shiftCx shift).map ((Gl2.Tangle.Movie.identity D).map eventMap))
      ((FoamCat.shiftCx shift).map ((Gl2.Tangle.Movie.identity D).map eventMap))
      Cx.Homotopic) :
    (FoamCat.shiftCx shift).map ((Gl2.Tangle.Movie.identity D).map eventMap) =
        𝟙 ((FoamCat.shiftCx shift).obj D.complex) ∧
      Cx.Homotopic fixed mid ∧ Cx.Homotopic mid carried ∧ Cx.Homotopic fixed carried := by
  have h1 := frameOnly_readings_homotopic eventMap shift endpoint fixed mid comp₁
  have h2 := frameOnly_readings_homotopic eventMap shift endpoint mid carried comp₂
  exact ⟨frameOnly_product_eval eventMap D shift, h1, h2, h1.trans h2⟩

/-- Shifted reversible meridian-turn cancellation: if a reversible clip `turn` evaluates
homotopically to `𝟙 D.complex`, then both `turn` and `turn.reverse` evaluate homotopically to the
identity after applying any grading shift `(FoamCat.shiftCx shift)` (F l.596–598, 1756–1762). -/
theorem shifted_reversibleCollarTurn_reverse_eval_eq_id {D : Diagram P k Empty} (shift : ℤ)
    (turn : ReversibleClip (P := P) (k := k) D D)
    (forward : Cx.Homotopic (turn.toMovie.map ReidemeisterEvent.map) (𝟙 D.complex)) :
    Cx.Homotopic (turn.reverse.toMovie.map ReidemeisterEvent.map) (𝟙 D.complex) ∧
      Cx.Homotopic
        ((FoamCat.shiftCx shift).map (turn.reverse.toMovie.map ReidemeisterEvent.map))
        (𝟙 ((FoamCat.shiftCx shift).obj D.complex)) := by
  have hrev := reversibleCollarTurn_reverse_eval_eq_id turn forward
  refine ⟨hrev, ?_⟩
  rw [← (FoamCat.shiftCx shift).map_id]
  exact hrev.map (F := FoamCat.shiftFunctor P k Empty shift)

end SignedEvaluatorCoherence

end MeridianAndFramingComparison

/-! ### Section 5: Labelled Pole Collars, Placed Filling Readings, Design B & Master Assembly -/

section LabelledPoleCollarAndMasterAssembly

variable {X : ClosedSmooth4} {H : FramedLink → Type} {o : X.Orientation}
  {c : SurfaceData X}

/-- At radial time `s = 1`, `poleProductChart p β (x, 1)` evaluates directly to `β (p.lift x)`
(F l.590–598). -/
theorem poleProductChart_one {L : FramedLink} (p : LinkPole L) (β : E4 → X) (x : E3) :
    poleProductChart p β (x, 1) = β (p.lift x) := by
  simp [poleProductChart, RadialCollar.chart, LinkPole.lift, polar_apply]

/-- **Cross-Leaf Transition Compatibility (`LabelPoleCollar` × `LinkPole`):**
For any two admissible poles `p q : LinkPole L`, on the open overlap `(p.transition q).source`,
`poleProductChart q β (p.transition q x, s)` equals `poleProductChart p β (x, s)` identically for
every radial time `s` (F l.590–598). -/
theorem poleProductChart_transition {L : FramedLink} (p q : LinkPole L) (β : E4 → X)
    {x : E3} (hx : x ∈ (p.transition q).source) (s : ℝ) :
    poleProductChart q β (p.transition q x, s) = poleProductChart p β (x, s) := by
  have hlift : (stereographic' 3 q.point).symm (p.transition q x) =
      (stereographic' 3 p.point).symm x :=
    Subtype.ext (p.lift_transition q hx)
  simp [poleProductChart, hlift]

/-- Reframing a pole by a `NormalGauge` leaves `poleProductChart` unchanged (F l.590–598). -/
@[simp] theorem poleProductChart_reframePole {L : FramedLink} (p : LinkPole L) (g : NormalGauge L)
    (β : E4 → X) : poleProductChart (reframePole p g) β = poleProductChart p β := rfl

/-- **Cross-Leaf Quaternionic Ball-Chart Reframing (`PolePath` × `BallMovieAtlas` ×
`LabelPoleCollar`):** precomposing an oriented ball chart `β` by `PolePlacement.quaternionRotation`
preserves `IsBallChart o` and yields local smooth product coordinates at `(x, 1)` for every
admissible pole (F l.590–598). -/
theorem isLocalDiffeomorphAt_poleProductChart_quaternionReframe {L : FramedLink} (p : LinkPole L)
    {β : E4 → X} (hβ : IsBallChart o β) (a b : Sphere) (x : E3) :
    IsBallChart o (β ∘ PolePlacement.quaternionRotation a b) ∧
      IsLocalDiffeomorphAt ((𝓡 3).prod 𝓘(ℝ, ℝ)) (𝓡 4) ∞
        (poleProductChart p (β ∘ PolePlacement.quaternionRotation a b)) (x, 1) := by
  have hβ' : IsBallChart o (β ∘ PolePlacement.quaternionRotation a b) :=
    isBallChart_reframe hβ (PolePlacement.quaternionRotation a b) (det_quaternionRotation_pos a b)
  exact ⟨hβ', isLocalDiffeomorphAt_poleProductChart p hβ' x⟩

/-- Bundled placed pole-product reading strip for an input sphere `i : Fin F.n` along a supported
ambient diffeotopy `Φ` (F l.590–598). -/
structure PlacedPoleProductReading (F : Filling H X o c) (i : Fin F.n)
    (p : LinkPole (F.link i)) (Φ : Diffeotopy (𝓡 4) ∞ X) (V : Set X) where
  /-- The open radial time strip containing `1`. -/
  strip : Set ℝ
  /-- Openness of the radial time strip. -/
  isOpen_strip : IsOpen strip
  /-- The unit sphere slice `s = 1` lies in the strip. -/
  one_mem_strip : (1 : ℝ) ∈ strip
  /-- Uniform pole-product properties across all placement times `t`, spatial points `x`, and
  radial collar times `s ∈ strip`. -/
  reading : ∀ (t : unitInterval) (x : E3) (s : ℝ), s ∈ strip →
    let G := placedFilling F Φ t
    let y := poleProductChart p (G.chart i) (x, s)
    y ∈ V ∧ G.surface.f y = p.equation x ∧
      (1 ≤ s → (y ∈ G.surface.carrier ↔ x ∈ p.support)) ∧
      IsLocalDiffeomorphAt ((𝓡 3).prod 𝓘(ℝ, ℝ)) (𝓡 4) ∞
        (poleProductChart p (G.chart i)) (x, s)

namespace PlacedPoleProductReading

variable {F : Filling H X o c} {i : Fin F.n} {p : LinkPole (F.link i)}
  {Φ : Diffeotopy (𝓡 4) ∞ X} {V : Set X}

/-- Construct a `PlacedPoleProductReading` whenever `V` is open, contains the `i`-th input sphere,
and `Φ` fixes `Vᶜ` (F l.590–598). -/
theorem exists_of_supported (F : Filling H X o c) (i : Fin F.n) (p : LinkPole (F.link i))
    (Φ : Diffeotopy (𝓡 4) ∞ X) {V : Set X} (hV : IsOpen V)
    (hSphere : ∀ u : RadialCollar.Sphere, RadialCollar.chart (F.chart i) (u, 1) ∈ V)
    (hFix : ∀ t, ∀ x ∉ V, Φ (t, x) = x) :
    Nonempty (PlacedPoleProductReading F i p Φ V) := by
  obtain ⟨J, hJ, h1, hread⟩ := exists_placed_poleProduct_in F i p Φ hV hSphere hFix
  exact ⟨⟨J, hJ, h1, hread⟩⟩

/-- Two placed pole-product readings for different admissible poles `p q : LinkPole (F.link i)`
agree physically, equationally, and on the exterior carrier throughout the overlap strip
`R_p.strip ∩ R_q.strip` via `p.transition q` (F l.590–598). -/
theorem two_pole_overlap_coherence {q : LinkPole (F.link i)}
    (Rp : PlacedPoleProductReading F i p Φ V) (Rq : PlacedPoleProductReading F i q Φ V) :
    IsOpen (Rp.strip ∩ Rq.strip) ∧ (1 : ℝ) ∈ Rp.strip ∩ Rq.strip ∧
      ∀ (t : unitInterval) (x : E3) (s : ℝ),
        x ∈ (p.transition q).source → s ∈ Rp.strip ∩ Rq.strip →
        let G := placedFilling F Φ t
        poleProductChart q (G.chart i) (p.transition q x, s) =
            poleProductChart p (G.chart i) (x, s) ∧
          G.surface.f (poleProductChart q (G.chart i) (p.transition q x, s)) = p.equation x ∧
          q.equation (p.transition q x) = p.equation x := by
  refine ⟨Rp.isOpen_strip.inter Rq.isOpen_strip, ⟨Rp.one_mem_strip, Rq.one_mem_strip⟩,
    fun t x s hx hs => ?_⟩
  have hpt := poleProductChart_transition p q ((placedFilling F Φ t).chart i) hx s
  have hf := (Rq.reading t (p.transition q x) s hs.2).2.1
  have heq := p.equation_transition q hx
  exact ⟨hpt, hf.trans heq, heq⟩

end PlacedPoleProductReading

/-- Bundled endpoint pole-collar reading along a `RealizesMotion F G Φ e` (F l.587–598). -/
structure EndpointPoleCollarReading {F G : Filling H X o c} {Φ : Diffeotopy (𝓡 4) ∞ X}
    {e : Fin F.n ≃ Fin G.n} (h : RealizesMotion F G Φ e) (i : Fin F.n)
    (p : LinkPole (F.link i)) where
  /-- Exact preservation of the dependent `(link, label)` tag. -/
  tag_eq : G.tag (e i) = F.tag i
  /-- Open radial time strip containing `1`. -/
  strip : Set ℝ
  /-- Openness of the radial time strip. -/
  isOpen_strip : IsOpen strip
  /-- Membership of the sphere slice `s = 1`. -/
  one_mem_strip : (1 : ℝ) ∈ strip
  /-- Endpoint transport, normal equation, and exterior carrier equivalence on `strip`. -/
  reading : ∀ (x : E3) (s : ℝ), s ∈ strip →
    let y := poleProductChart p (G.chart (e i)) (x, s)
    y = Φ.final (poleProductChart p (F.chart i) (x, s)) ∧
      G.surface.f y = p.equation x ∧
      (1 ≤ s → (y ∈ G.surface.carrier ↔ x ∈ p.support))

namespace EndpointPoleCollarReading

/-- Every `RealizesMotion` yields an `EndpointPoleCollarReading` for any input index `i` and
admissible pole `p : LinkPole (F.link i)` (F l.587–598). -/
theorem exists_of_realizesMotion {F G : Filling H X o c} {Φ : Diffeotopy (𝓡 4) ∞ X}
    {e : Fin F.n ≃ Fin G.n} (h : RealizesMotion F G Φ e) (i : Fin F.n)
    (p : LinkPole (F.link i)) : Nonempty (EndpointPoleCollarReading h i p) := by
  obtain ⟨htag, J, hJ, h1, hread⟩ := h.exists_endpoint_poleCollar i p
  exact ⟨⟨htag, J, hJ, h1, hread⟩⟩

/-- Two endpoint pole-collar readings for poles `p q : LinkPole (F.link i)` agree across
`p.transition q` on their common open radial strip `Ep.strip ∩ Eq.strip` (F l.587–598). -/
theorem two_pole_overlap {F G : Filling H X o c} {Φ : Diffeotopy (𝓡 4) ∞ X}
    {e : Fin F.n ≃ Fin G.n} {h : RealizesMotion F G Φ e} {i : Fin F.n}
    {p q : LinkPole (F.link i)}
    (Ep : EndpointPoleCollarReading h i p) (Eq : EndpointPoleCollarReading h i q) :
    IsOpen (Ep.strip ∩ Eq.strip) ∧ (1 : ℝ) ∈ Ep.strip ∩ Eq.strip ∧
      ∀ (x : E3) (s : ℝ), x ∈ (p.transition q).source → s ∈ Ep.strip ∩ Eq.strip →
        poleProductChart q (G.chart (e i)) (p.transition q x, s) =
            Φ.final (poleProductChart p (F.chart i) (x, s)) ∧
          G.surface.f (poleProductChart q (G.chart (e i)) (p.transition q x, s)) =
            p.equation x := by
  refine ⟨Ep.isOpen_strip.inter Eq.isOpen_strip, ⟨Ep.one_mem_strip, Eq.one_mem_strip⟩,
    fun x s hx hs => ?_⟩
  have hG := poleProductChart_transition p q (G.chart (e i)) hx s
  have h1 := Ep.reading x s hs.1
  exact ⟨hG.trans h1.1, hG.symm ▸ h1.2.1⟩

end EndpointPoleCollarReading

universe v

/-- Bundled Design B normalized ordinary endpoint pole-collar package for a `BallReadingContext`
(F l.585–598, Design B). -/
structure DesignBEndpointPolePackage {S : Syntax.{0, v} (Filling H X o c)}
    (b : BallReadingContext S) (m : S.Presentation) (F : Filling H X o c)
    (i : Fin F.n) (p : LinkPole (F.link i)) where
  /-- The normalized ordinary filling representative actually read by `b`. -/
  target : Filling H X o c
  /-- The ordinary ball slice of `target` in `b.chart`. -/
  slice : OrdinaryBallSlice b.chart.val target
  /-- The collared ambient diffeotopy realizing the normalization path. -/
  diffeotopy : Diffeotopy (𝓡 4) ∞ X
  /-- Input-sphere index bijection carried by the motion. -/
  indexEquiv : Fin F.n ≃ Fin target.n
  /-- The reading witness in `b`. -/
  reads : b.reads m target slice
  /-- Realization of the motion from `F` to `target`. -/
  realizes : RealizesMotion F target diffeotopy indexEquiv
  /-- The motion fixes everything outside the reading ball `b.chart.val '' ball 0 1`. -/
  fixes_exterior : ∀ t, ∀ x ∉ b.chart.val '' ball 0 1, diffeotopy (t, x) = x
  /-- The motion fixes all protected collars `b.collars`. -/
  fixes_collars : ∀ t, ∀ x ∈ b.collars, diffeotopy (t, x) = x
  /-- Exact preservation of the dependent `(link, label)` tag at input `i`. -/
  tag_eq : target.tag (indexEquiv i) = F.tag i
  /-- Open radial time strip containing `1`. -/
  strip : Set ℝ
  /-- Openness of the radial strip. -/
  isOpen_strip : IsOpen strip
  /-- Unit sphere slice `1 ∈ strip`. -/
  one_mem_strip : (1 : ℝ) ∈ strip
  /-- Exact endpoint transport, normal equation, and exterior carrier on `strip`. -/
  reading : ∀ (x : E3) (s : ℝ), s ∈ strip →
    let y := poleProductChart p (target.chart (indexEquiv i)) (x, s)
    y = diffeotopy.final (poleProductChart p (F.chart i) (x, s)) ∧
      target.surface.f y = p.equation x ∧
      (1 ≤ s → (y ∈ target.surface.carrier ↔ x ∈ p.support))

namespace DesignBEndpointPolePackage

/-- Every `b.representsRel m F` witness produces a `DesignBEndpointPolePackage` for any input
index `i : Fin F.n` and admissible pole `p : LinkPole (F.link i)` (F l.585–598, Design B). -/
theorem exists_of_representsRel {S : Syntax.{0, v} (Filling H X o c)}
    (b : BallReadingContext S) {m : S.Presentation} {F : Filling H X o c}
    (hm : b.representsRel m F) (i : Fin F.n) (p : LinkPole (F.link i)) :
    Nonempty (DesignBEndpointPolePackage b m F i p) := by
  obtain ⟨G, g, Φ, e, hRead, hReal, hOut, hCol, hTag, J, hJ, h1, hPol⟩ :=
    b.exists_endpoint_poleCollar hm i p
  exact ⟨⟨G, g, Φ, e, hRead, hReal, hOut, hCol, hTag, J, hJ, h1, hPol⟩⟩

/-- **Two-Pole Design B Reading Coherence:** given a `BallReadingContext` representation
`b.representsRel m F` and two admissible poles `p q : LinkPole (F.link i)` on the same input
sphere, a SINGLE normalized ordinary representative `(G, g, Φ, e)` (fixing exterior and collars)
simultaneously carries open pole-product strips `Jp` and `Jq` matching via `p.transition q` on
`Jp ∩ Jq`, together with an oriented `ConnectingPolePlacement p q` (F l.585–598, Design B). -/
theorem exists_two_pole_reading {S : Syntax.{0, v} (Filling H X o c)}
    (b : BallReadingContext S) {m : S.Presentation} {F : Filling H X o c}
    (hm : b.representsRel m F) (i : Fin F.n) (p q : LinkPole (F.link i)) :
    ∃ (G : Filling H X o c) (g : OrdinaryBallSlice b.chart.val G)
      (Φ : Diffeotopy (𝓡 4) ∞ X) (e : Fin F.n ≃ Fin G.n)
      (h : RealizesMotion F G Φ e),
      b.reads m G g ∧
      (∀ t, ∀ x ∉ b.chart.val '' ball 0 1, Φ (t, x) = x) ∧
      (∀ t, ∀ x ∈ b.collars, Φ (t, x) = x) ∧
      Nonempty (EndpointPoleCollarReading h i p) ∧
      Nonempty (EndpointPoleCollarReading h i q) ∧
      Nonempty (ConnectingPolePlacement p q) := by
  obtain ⟨G, ⟨Φ, e, h, hOut, hCol⟩, g, hRead⟩ := hm.2
  exact ⟨G, g, Φ, e, h, hRead, hOut, hCol,
    EndpointPoleCollarReading.exists_of_realizesMotion h i p,
    EndpointPoleCollarReading.exists_of_realizesMotion h i q,
    ConnectingPolePlacement.exists_between p q⟩

end DesignBEndpointPolePackage

/-! #### Master Bundled Interface & Flagship Cross-Leaf Theorems -/

/-- Master bundled geometric interface for an arbitrary framed spherical link `L`, unifying its
regular-level manifold structure (`LinkCharts`), framing-and-radius orientation
(`LinkOrientation`), finite positively oriented circle-component decomposition (`LinkCircles`),
and admissible stereographic Euclidean presentation (`LinkPole`) (F l.582–591). -/
structure SphericalLinkCompletePackage (L : FramedLink) where
  /-- Finiteness of the connected components of `linkSupport L`. -/
  finite_components : Finite (ConnectedComponents (linkSupport L))
  /-- Chosen basepoint on each connected component. -/
  componentRep : ConnectedComponents (linkSupport L) → linkSupport L
  /-- Positively oriented smooth circle parametrization for each component. -/
  componentParam : ∀ c, FramedLinkComponentPackage L (componentRep c)
  /-- Each representative lies in its assigned component. -/
  componentRep_mk : ∀ c, ConnectedComponents.mk (componentRep c) = c
  /-- The circle curves cover `linkSupport L`. -/
  component_cover : (⋃ c, range (componentParam c).ambientCurve) = linkSupport L
  /-- Distinct component curves are disjoint. -/
  component_disjoint : ∀ c₁ c₂, c₁ ≠ c₂ →
    Disjoint (range (componentParam c₁).ambientCurve) (range (componentParam c₂).ambientCurve)
  /-- An admissible stereographic pole avoiding `linkSupport L`. -/
  pole : LinkPole L

namespace SphericalLinkCompletePackage

/-- Every framed spherical link `L` unconditionally admits a `SphericalLinkCompletePackage L`
(F l.582–591). -/
theorem exists_of (L : FramedLink) : Nonempty (SphericalLinkCompletePackage L) := by
  obtain ⟨hfin, rep, pkg, hmk, hcov, hdisj⟩ := exists_finite_component_parametrization L
  obtain ⟨p⟩ := nonempty_linkPole L
  exact ⟨⟨hfin, rep, pkg, hmk, hcov, hdisj, p⟩⟩

/-- Every `SphericalLinkCompletePackage L` lifts to any `NormalGauge` reframing `g.reframe` with
identical carrier, identical pole support, preserved kernel orientation, and reframed pole
equation (F l.582–598). -/
theorem reframe_coherence {L : FramedLink} (P : SphericalLinkCompletePackage L)
    (g : NormalGauge L) :
    linkSupport g.reframe = linkSupport L ∧
      (reframePole P.pole g).support = P.pole.support ∧
      (∀ x : linkSupport L,
        _root_.Orientation.map (Fin 1)
          (LinearEquiv.ofEq _ _ (ker_linkNormalDerivative_reframe g x).symm)
          (linkKernelOrientationAt L x) =
          linkKernelOrientationAt g.reframe (⟨x.val, x.property⟩ : linkSupport g.reframe)) ∧
      ∀ x ∈ P.pole.support,
        fderiv ℝ (reframePole P.pole g).equation x =
          (normalMul (g.value (P.pole.lift x))).comp (fderiv ℝ P.pole.equation x) :=
  ⟨linkSupport_reframe g, support_reframePole P.pole g,
    fun x => linkKernelOrientationAt_reframe g x,
    fun _ hx => fderiv_equation_reframePole P.pole g hx⟩

end SphericalLinkCompletePackage

/-- **Master Theorem 1 (Spherical Link Geometry, Orientation, Normal-Gauge Reframing, Phase
Extension, Integer Twists & Quantitative Stability):**
Unifies `LinkCharts`, `LinkOrientation`, `LinkCircles`, `LinkStability`, `NormalGauge`,
`LinkTwist`, `LinkGaugeExtension`, and `LinkPole` for any nonempty framed spherical link `L`,
smooth nonvanishing phase `a : linkSupport L → ℂ`, integer twist `n : ℤ`, and bounded source
displacement `u : linkSupport L → E4` clearing an admissible pole `p : LinkPole L`:
1. `L` admits a complete finite oriented circle-component decomposition whose tangent ranges match
   `(linkNormalDerivative L _).ker`, orthogonal to the radial vector `(x : E4)`;
2. `a` extends to an `ExtendedPhaseGauge L a` whose `n`-th twist preserves `linkSupport L`,
   preserves `ker (linkNormalDerivative)`, preserves `linkKernelOrientationAt`, and satisfies the
   exact differential twist formula (with unit normal determinant when `‖a‖ = 1`);
3. `u` extends to a compactly supported `E4`-diffeotopy fixing `p.point` and realizing the smooth
   straight-line displacement on `linkSupport L`, with reverse stability bound `< 1` whenever
   `c < 1 / 2` (F l.582–601). -/
theorem master_sphericalLink_orientation_gauge_twist_stability (L : FramedLink)
    [Nonempty (linkSupport L)] (p : LinkPole L)
    (a : linkSupport L → ℂ)
    (ha : letI := framedLinkChartedSpace L; ContMDiff 𝓘(ℝ, Fin 1 → ℝ) 𝓘(ℝ, ℂ) ∞ a)
    (hne : ∀ x, a x ≠ 0) (n : ℤ)
    {u : linkSupport L → E4}
    (hu : letI := framedLinkChartedSpace L; ContMDiff 𝓘(ℝ, Fin 1 → ℝ) (𝓡 4) ∞ u)
    {c : ℝ} (hc : c < 1)
    (hchord : ∀ x y : linkSupport L, ‖u x - u y‖ ≤ c * ‖(x : E4) - (y : E4)‖)
    (htangent : letI := framedLinkChartedSpace L
      ∀ x v, ‖mvfderiv 𝓘(ℝ, Fin 1 → ℝ) u x v‖ ≤
        c * ‖mvfderiv 𝓘(ℝ, Fin 1 → ℝ) (Subtype.val : linkSupport L → E4) x v‖)
    (hclear : ∀ x ∈ tsupport u, ‖u x‖ < dist (x : E4) (p.point : E4)) :
    Nonempty (SphericalLinkCompletePackage L) ∧
      (∀ x : linkSupport L,
        linkNormalDerivative L x (x : E4) = (0, 2) ∧
          (x : E4) ∉ (linkNormalDerivative L x).ker) ∧
      (∃ E : ExtendedPhaseGauge L a,
        linkSupport (E.gauge.twist n) = linkSupport L ∧
        (∀ x : linkSupport L,
          _root_.Orientation.map (Fin 1)
            (LinearEquiv.ofEq _ _ (ker_linkNormalDerivative_reframe (E.gauge.zpow (-n)) x).symm)
            (linkKernelOrientationAt L x) =
            linkKernelOrientationAt (E.gauge.twist n)
              (⟨x.val, x.property⟩ : linkSupport (E.gauge.twist n))) ∧
        (∀ y ∈ L.cone,
          fderiv ℝ (E.gauge.twist n).f y =
            (normalMul (E.gauge.value y ^ (-n))).comp (fderiv ℝ L.f y)) ∧
        (∀ (x : linkSupport L), (∀ᶠ z in 𝓝 x, a z = 1) →
          ∀ᶠ y in 𝓝 (x : E4), (E.gauge.twist n).f y = L.f y)) ∧
      (∃ Φ : Diffeotopy (𝓡 4) ∞ E4, ∃ K : Set E4, IsCompact K ∧
        (∀ t, ∀ y ∉ K, Φ (t, y) = y) ∧
        (∀ t, Φ (t, (p.point : E4)) = (p.point : E4)) ∧
        ∀ x : linkSupport L, Φ.final (x : E4) = (x : E4) + u x) := by
  obtain ⟨E⟩ := ExtendedPhaseGauge.exists_of_contMDiff a ha hne
  obtain ⟨Φ, K, hK, hout, hfix, _, hfin⟩ :=
    exists_framedLink_displacement_fixing_pole p hu hc hchord htangent hclear
  exact ⟨SphericalLinkCompletePackage.exists_of L,
    fun x => ⟨linkNormalDerivative_radial L x, radial_notMem_ker_linkNormalDerivative L x⟩,
    ⟨E, linkSupport_twist E.gauge n, fun x => linkKernelOrientationAt_twist E.gauge n x,
      fun y hy => E.gauge.fderiv_twist n hy,
      fun x h1 => E.eventually_twist_f_eq_of_local_one n h1⟩,
    ⟨Φ, K, hK, hout, hfix, hfin⟩⟩

/-- **Master Theorem 2 (Stereographic Pole-Chart Groupoid, Quaternionic Connecting Placements,
Framed Transport, Positive Meridional Disks & Framing Comparison):**
Unifies `LinkPole`, `PolePlacement`, `PolePath`, `ConnectingPoles`, `PoleMeridian`,
`PoleFramingComparison`, and `NormalGauge` for any framed spherical link `L`, any three admissible
poles `p q r : LinkPole L`, any link point `x : linkSupport L`, and any normal gauge `g`:
1. The stereographic pole transitions form a smooth diffeomorphism groupoid with invertible
   differentials transporting the full ordered normal differential and commuting with `g`;
2. `p` and `q` are connected by an oriented quaternionic `ConnectingPolePlacement` with stationary
   end bands and a compactly supported framed `SpatialTransport` on `[0, 1]` fixing a canonical
   exterior `(ball 0 R)ᶜ`;
3. Through `x`, there exists a `MeridianLoopPackage L` whose contraction avoids `linkSupport L`
   on the boundary of `[0, 1] × [0, 1]`, collides uniquely and positively at `(1/2, 1/2)`,
   remains positive under `g.reframe`, and admits a compactly supported framed `SpatialTransport`;
4. Any `FrameOnlyTurnPackage A p` identifies fixed and carried carriers as `univ ×ˢ p.support`
   and identifies their full defining equations on all return slices (F l.585–598, 1756–1762;
   MWW Definition 4.10, Lemma 4.11). -/
theorem master_poleGroupoid_connectingPlacement_meridian_framingComparison
    {L : FramedLink} (p q r : LinkPole L) (x : linkSupport L) (g : NormalGauge L) :
    (letI := p.chartedSpace; letI := q.chartedSpace; letI := r.chartedSpace
      (p.diffeomorphSupport q).trans (q.diffeomorphSupport r) = p.diffeomorphSupport r ∧
        (p.diffeomorphSupport q).symm = q.diffeomorphSupport p ∧
        ∀ y ∈ p.support, Bijective (fderiv ℝ (p.transition q) y) ∧
          (fderiv ℝ q.equation (p.transition q y)).comp (fderiv ℝ (p.transition q) y) =
            fderiv ℝ p.equation y) ∧
    (∃ C : ConnectingPolePlacement p q, ∃ R : ℝ, 0 < R ∧
      ∃ P : SpatialTransport E3 0 (ball (0 : E3) R)ᶜ,
        (∀ t : AllTimes, (t : ℝ) ∈ Icc (0 : ℝ) 1 → ∀ y : p.support,
          P.motion t (y : E3) =
            C.placement.project p.point (t, PolePlacement.spherePoint p y)) ∧
        ∀ᶠ z in 𝓝ˢ ({t : AllTimes | (t : ℝ) ∈ Icc (0 : ℝ) 1} ×ˢ p.support),
          C.placement.equation L p.point (z.1, P.motion z.1 z.2) = p.equation z.2) ∧
    (∃ M : MeridianLoopPackage L,
      (M.meridian.disk 0 : E4) = (x : E4) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
        (M.meridian.contractingTrack s t : E4) ∈ linkSupport L ↔ s = 1 / 2 ∧ t = 1 / 2) ∧
      0 < LinearMap.det
        (fderiv ℝ (fun z : E2 => L.f (M.meridian.contractingTrack (z 0) (z 1)))
          (WithLp.toLp 2 ![(1 : ℝ) / 2, 1 / 2])).toLinearMap ∧
      0 < LinearMap.det
        (fderiv ℝ (fun z : E2 => g.reframe.f ((M.reframe g).meridian.disk z)) 0).toLinearMap ∧
      ∃ Pm : SpatialTransport E3 0 (∅ : Set E3),
        ∀ t : AllTimes, (t : ℝ) ∈ Icc (0 : ℝ) 1 → ∀ y : M.meridian.base.support,
          Pm.motion t (y : E3) =
            M.meridian.placement.project M.meridian.base.point
              (t, PolePlacement.spherePoint M.meridian.base y)) ∧
    (∀ {S : TopologicalSpace.Opens ℝ} {A : PolePlacement S} (T : FrameOnlyTurnPackage A p),
      (A.fixedLinkTrace p).carrier = (A.carriedLinkTrace p).carrier ∧
        (A.fixedLinkTrace p).carrier = univ ×ˢ p.support ∧
        ∀ t ∈ T.returnTimes, ∀ y : E3,
          (A.fixedLinkTrace p).f (t, y) = (A.carriedLinkTrace p).f (t, y) ∧
            (A.fixedLinkTrace p).f (t, y) = p.equation y) := by
  let := p.chartedSpace
  let := q.chartedSpace
  let := r.chartedSpace
  obtain ⟨C⟩ := ConnectingPolePlacement.exists_between p q
  obtain ⟨R, hR, P, hPpath, hPgerm⟩ := C.exists_framedTransport_unitInterval
  obtain ⟨M, hMx⟩ := MeridianLoopPackage.exists_at_linkPoint L x
  obtain ⟨Pm, hPm, _⟩ := M.exists_framedTransport
  refine ⟨⟨linkPole_diffeomorphSupport_trans p q r, linkPole_diffeomorphSupport_symm p q,
      fun y hy => ⟨bijective_fderiv_linkPole_transition p q hy,
        p.fderiv_equation_transition q hy⟩⟩,
    ⟨C, R, hR, P, hPpath, hPgerm⟩,
    ⟨M, hMx, fun s hs t ht => M.meridian.contractingTrack_meets_iff hs ht,
      M.meridian.contractingTrack_positive, (M.reframe g).meridian.positive, Pm, hPm⟩,
    fun T => ⟨(T.carrier_and_parametrized_product).1, (T.carrier_and_parametrized_product).2.1,
      fun _ ht y => T.return_slice_equations_eq ht y⟩⟩

/-- **Master Theorem 3 (Labelled Pole-Collar Reading, Placed Filling Transport & Design B Two-Pole
Endpoint Coherence):**
Unifies `LabelPoleCollar`, `PoleReading`, `LinkPole`, `ConnectingPoles`, `PolePath`,
`PolePlacement`, `NormalGauge`, `LinkTwist`, and `PoleMeridian` for a `BallReadingContext S`, a
filling `F` represented by `m`, an input sphere `i : Fin F.n`, and two admissible poles
`p q : LinkPole (F.link i)`:
1. A single normalized ordinary representative `(G, g, Φ, e)` (fixing exterior and collars)
   simultaneously reads `m` and provides open radial pole-product strips `Jp` and `Jq` with
   identical dependent tags `G.tag (e i) = F.tag i` and exact physical/equational transition
   compatibility `poleProductChart q (G.chart (e i)) (p.transition q x, s) =
   Φ.final (poleProductChart p (F.chart i) (x, s))` on `Jp ∩ Jq`;
2. `p` and `q` are joined by a `ConnectingPolePlacement p q` preserving outward sphere orientation
   and avoiding `linkSupport (F.link i)`, and precomposing `F.chart i` by
   `PolePlacement.quaternionRotation p.point q.point` yields an oriented ball chart with smooth
   local pole-product coordinates at every `(x, 1)`;
3. For any open `V` containing the `i`-th input sphere and any `V`-supported diffeotopy `Ψ`,
   placed pole-product readings for `p` and `q` agree across `p.transition q` throughout their
   common open radial time strip (F l.585–598, Design B). -/
theorem master_labelledPoleCollar_placedReading_designB_twoPole
    {S : Syntax.{0, v} (Filling H X o c)} (b : BallReadingContext S)
    {m : S.Presentation} {F : Filling H X o c} (hm : b.representsRel m F)
    (i : Fin F.n) (p q : LinkPole (F.link i)) :
    (∃ (G : Filling H X o c) (g : OrdinaryBallSlice b.chart.val G)
      (Φ : Diffeotopy (𝓡 4) ∞ X) (e : Fin F.n ≃ Fin G.n) (h : RealizesMotion F G Φ e)
      (Ep : EndpointPoleCollarReading h i p) (Eq : EndpointPoleCollarReading h i q),
      b.reads m G g ∧
      (∀ t, ∀ x ∉ b.chart.val '' ball 0 1, Φ (t, x) = x) ∧
      (∀ t, ∀ x ∈ b.collars, Φ (t, x) = x) ∧
      G.tag (e i) = F.tag i ∧
      IsOpen (Ep.strip ∩ Eq.strip) ∧ (1 : ℝ) ∈ Ep.strip ∩ Eq.strip ∧
      ∀ (x : E3) (s : ℝ), x ∈ (p.transition q).source → s ∈ Ep.strip ∩ Eq.strip →
        poleProductChart q (G.chart (e i)) (p.transition q x, s) =
            Φ.final (poleProductChart p (F.chart i) (x, s)) ∧
          G.surface.f (poleProductChart q (G.chart (e i)) (p.transition q x, s)) =
            p.equation x) ∧
    (Nonempty (ConnectingPolePlacement p q) ∧
      IsBallChart o (F.chart i ∘ PolePlacement.quaternionRotation p.point q.point) ∧
      ∀ x : E3, IsLocalDiffeomorphAt ((𝓡 3).prod 𝓘(ℝ, ℝ)) (𝓡 4) ∞
        (poleProductChart p (F.chart i ∘ PolePlacement.quaternionRotation p.point q.point))
        (x, 1)) ∧
    (∀ (Ψ : Diffeotopy (𝓡 4) ∞ X) {V : Set X} (_ : IsOpen V)
      (_ : ∀ u : RadialCollar.Sphere, RadialCollar.chart (F.chart i) (u, 1) ∈ V)
      (_ : ∀ t, ∀ x ∉ V, Ψ (t, x) = x),
      ∃ (Rp : PlacedPoleProductReading F i p Ψ V) (Rq : PlacedPoleProductReading F i q Ψ V),
        IsOpen (Rp.strip ∩ Rq.strip) ∧ (1 : ℝ) ∈ Rp.strip ∩ Rq.strip ∧
        ∀ (t : unitInterval) (x : E3) (s : ℝ),
          x ∈ (p.transition q).source → s ∈ Rp.strip ∩ Rq.strip →
          poleProductChart q ((placedFilling F Ψ t).chart i) (p.transition q x, s) =
              poleProductChart p ((placedFilling F Ψ t).chart i) (x, s) ∧
            (placedFilling F Ψ t).surface.f
              (poleProductChart q ((placedFilling F Ψ t).chart i) (p.transition q x, s)) =
              p.equation x) := by
  obtain ⟨G, g, Φ, e, h, hRead, hOut, hCol, ⟨Ep⟩, ⟨Eq⟩, hConn⟩ :=
    DesignBEndpointPolePackage.exists_two_pole_reading b hm i p q
  obtain ⟨hOpenE, h1E, hOverlapE⟩ := EndpointPoleCollarReading.two_pole_overlap Ep Eq
  refine ⟨⟨G, g, Φ, e, h, Ep, Eq, hRead, hOut, hCol, Ep.tag_eq, hOpenE, h1E, hOverlapE⟩,
    ⟨hConn,
      (isLocalDiffeomorphAt_poleProductChart_quaternionReframe p (F.isBallChart i) p.point q.point
        0).1,
      fun x =>
        (isLocalDiffeomorphAt_poleProductChart_quaternionReframe p (F.isBallChart i) p.point q.point
          x).2⟩,
    fun Ψ V hV hSphere hFix => ?_⟩
  obtain ⟨Rp⟩ := PlacedPoleProductReading.exists_of_supported F i p Ψ hV hSphere hFix
  obtain ⟨Rq⟩ := PlacedPoleProductReading.exists_of_supported F i q Ψ hV hSphere hFix
  obtain ⟨hOpenP, h1P, hOverlapP⟩ := PlacedPoleProductReading.two_pole_overlap_coherence Rp Rq
  exact ⟨Rp, Rq, hOpenP, h1P, fun t x s hx hs =>
    ⟨(hOverlapP t x s hx hs).1, (hOverlapP t x s hx hs).2.1⟩⟩

end LabelledPoleCollarAndMasterAssembly

end ExoticS4.Movie.SphericalLinkPoleFramingReadingAssembly
