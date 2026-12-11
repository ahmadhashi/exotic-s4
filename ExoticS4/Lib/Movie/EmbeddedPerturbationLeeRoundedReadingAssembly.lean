/-
Unified pure-library assembly of embedded and framed surface perturbations, scalar and embedded
height bands, Lee rounded split-saddle recognition and generated-Lee movie evaluation, mixed
framed R3 endpoints and grouped evaluation, and corner pasting, coupon reading, reading-ball
overlaps, product and placed collars, protected profile reading, and relative ordinary
normalization (Paper F §§1–2 l.582–605, 692–713, 1272–1306, 1351–1354; ETW l.1473–1483).
-/
module

public import ExoticS4.Lib.Movie.EmbeddedPerturbation
public import ExoticS4.Lib.Movie.Height
public import ExoticS4.Lib.Movie.EmbeddedHeight
public import ExoticS4.Lib.Movie.FramedPerturbation
public import ExoticS4.Lib.Movie.LeeRoundedSplit
public import ExoticS4.Lib.Movie.LeeRoundedMovie
public import ExoticS4.Lib.Movie.LeeRoundedRecognition
public import ExoticS4.Lib.Movie.R3MixedFramedEndpoints
public import ExoticS4.Lib.Movie.R3MixedGroupedEvaluation
public import ExoticS4.Lib.Movie.CornerPasting
public import ExoticS4.Lib.Movie.CouponReading
public import ExoticS4.Lib.Movie.ReadingBallOverlap
public import ExoticS4.Lib.Movie.ReadingProductCollars
public import ExoticS4.Lib.Movie.ProtectedProfileReading
public import ExoticS4.Lib.Movie.RelativeOrdinaryNormalization
public import ExoticS4.Lib.Movie.PlacedCollars

/-!
# Embedded Perturbation, Lee Rounded Movie, Mixed R3 & Collar Reading Assembly

This pure-library assembly unifies sixteen modules of `ExoticS4.Lib.Movie` into five tightly
integrated mathematical layers and a master cross-leaf synthesis:

1. **Embedded & framed surface perturbations and height bands
   (`EmbeddedPerturbation`, `Height`, `EmbeddedHeight`, `FramedPerturbation`):**
   Packages smooth Lipschitz-small ambient displacements (`SmallDisplacementPackage`) and scalar
   height lifts (`ScalarHeightLiftPackage`), develops structural and diffeomorphism-transport
   properties of finite regular critical bands (`HeightBands`), and proves a simultaneous
   ambient-diffeotopy realization theorem unifying `EmbeddedHeight` and `FramedPerturbation`
   on compact embedded framed surfaces while fixing the exterior and disjoint holes.

2. **Lee rounded split-saddle recognition and generated-Lee movies
   (`LeeRoundedSplit`, `LeeRoundedMovie`, `LeeRoundedRecognition`):**
   Bridges small ambient displacements and rounded window/germ comparisons directly into
   `SphericalCobordism.Isotopic`, develops finite recognition chains and chart transport, proves
   algebraic properties of `singletonLabel`, and delivers end-to-end generated-Lee split-saddle
   graft evaluation theorems across rounded windows, germs, displacements, and multi-step chains.

3. **Mixed framed R3 endpoints and grouped evaluation
   (`R3MixedFramedEndpoints`, `R3MixedGroupedEvaluation`):**
   Packages compatible crossing-sign triples (`MixedR3SignTriple`) with mirror duality and
   uniform-specialization compatibility, bundles curved planar-chart height tubes
   (`MixedR3HeightTubePackage`) with chart-invariant crossing signs, and unifies forward/backward
   `MixedGrouped` templates, vanishing self-writhe ledgers, exact oriented primitive strip entries,
   and contextual `ProductBlock` preservation in both movie directions.

4. **Corner pasting, coupon readings, ball overlaps, product/placed collars, protected profiles &
   relative ordinary normalization (`CornerPasting`, `CouponReading`, `ReadingBallOverlap`,
   `ReadingProductCollars`, `ProtectedProfileReading`, `RelativeOrdinaryNormalization`,
   `PlacedCollars`):**
   Packages finite cut-cap hierarchies and three-cap reassociations (`CutCapSystem`), reading-ball
   restriction chains and `S4` overlap obstructions, simultaneous coupon height-interval placement
   with uniform placed radial collars preserving Design B product collars and relative ball
   isotopy, retraction-to-context product-patch installation from actual stills, transfer to
   GM.3 protected multisheet rank rows, and functorial `FlagFamily.transportReading` driving
   refined relative ordinary admission.

5. **Grand unification across all sixteen leaves:**
   Synthesizes the four pillars into cross-leaf master theorems connecting small ambient
   perturbations to Lee rounded split-saddle evaluation, mixed R3 grouped evaluation, and full
   Design B collar/coupon/normalization pipelines on closed 4-manifolds.
-/

@[expose] public noncomputable section

namespace ExoticS4.Lib.Movie.EmbeddedPerturbationLeeRoundedReadingAssembly

open CategoryTheory Filter Function Metric Relation Set TauCeti
open ExoticS4.Movie
open ExoticS4.Gl2 ExoticS4.Gl2.Tangle
open scoped BigOperators ContDiff ContinuousMap Manifold NNReal Topology
open scoped TauCeti.ManifoldWeakWhitney

/-! ### Section 1: Small Ambient Displacements & Scalar Height Lifts -/

section SmallDisplacements

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

/-- A smooth compactly supported ambient vector displacement with Lipschitz constant strictly less
than one, supported inside a prescribed open active region `region` (F l.587–598). -/
structure SmallDisplacementPackage (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] where
  /-- The ambient displacement vector field. -/
  disp : V → V
  /-- The Lipschitz bound constant strictly less than one. -/
  lipConst : ℝ≥0
  /-- The open active region containing the topological support of `disp`. -/
  region : Set V
  /-- Smoothness of the ambient displacement. -/
  smooth : ContDiff ℝ ∞ disp
  /-- Lipschitz bound for the ambient displacement. -/
  lipschitz : LipschitzWith lipConst disp
  /-- Strict contraction bound `lipConst < 1`. -/
  lip_lt_one : lipConst < 1
  /-- Compactness of the support of `disp`. -/
  compactSupport : HasCompactSupport disp
  /-- Openness of the active region. -/
  isOpen_region : IsOpen region
  /-- Containment of the topological support inside the active region. -/
  support_subset : tsupport disp ⊆ region

namespace SmallDisplacementPackage

/-- The canonical zero ambient displacement supported in any open region `U` (F l.587–598). -/
def zero (U : Set V) (hU : IsOpen U) : SmallDisplacementPackage V where
  disp := 0
  lipConst := 0
  region := U
  smooth := contDiff_const
  lipschitz := LipschitzWith.const (0 : V)
  lip_lt_one := zero_lt_one
  compactSupport := HasCompactSupport.zero
  isOpen_region := hU
  support_subset := by simp [tsupport_zero]

/-- Scale a small ambient displacement by any scalar `c` with `|c| ≤ 1`, retaining the same open
active region and strict contraction constant (F l.587–598). -/
def scale (P : SmallDisplacementPackage V) (c : ℝ) (hc : |c| ≤ 1) :
    SmallDisplacementPackage V where
  disp := fun x => c • P.disp x
  lipConst := P.lipConst
  region := P.region
  smooth := contDiff_const.smul P.smooth
  lipschitz := P.lipschitz.const_smul_of_norm_le_one (by simpa [Real.norm_eq_abs] using hc)
  lip_lt_one := P.lip_lt_one
  compactSupport := P.compactSupport.smul_left
  isOpen_region := P.isOpen_region
  support_subset := (tsupport_smul_subset_right (fun _ => c) P.disp).trans P.support_subset

/-- Negating a small ambient displacement preserves its Lipschitz bound, compact support, and
active region (F l.587–598). -/
def neg (P : SmallDisplacementPackage V) : SmallDisplacementPackage V where
  disp := fun x => -P.disp x
  lipConst := P.lipConst
  region := P.region
  smooth := P.smooth.neg
  lipschitz := P.lipschitz.neg
  lip_lt_one := P.lip_lt_one
  compactSupport := P.compactSupport.neg
  isOpen_region := P.isOpen_region
  support_subset := by
    have hsub : tsupport (fun x => -P.disp x) = tsupport P.disp := tsupport_neg P.disp
    rw [hsub]
    exact P.support_subset

/-- Enlarge the open active region of a small ambient displacement (F l.587–598). -/
def enlargeRegion (P : SmallDisplacementPackage V) {W : Set V} (hW : IsOpen W)
    (hUW : P.region ⊆ W) : SmallDisplacementPackage V where
  disp := P.disp
  lipConst := P.lipConst
  region := W
  smooth := P.smooth
  lipschitz := P.lipschitz
  lip_lt_one := P.lip_lt_one
  compactSupport := P.compactSupport
  isOpen_region := hW
  support_subset := P.support_subset.trans hUW

/-- The explicit straight-line smooth isotopy through embeddings associated to a small ambient
displacement (F l.587–598). -/
def isotopy (P : SmallDisplacementPackage V) :
    SmoothIsotopy (⟨id, contMDiff_id⟩ : C^∞⟮𝓘(ℝ, V), V; 𝓘(ℝ, V), V⟯)
      ⟨fun x => x + P.disp x, contMDiff_id.add P.smooth.contMDiff⟩ :=
  displacementIsotopy P.smooth P.lipschitz P.lip_lt_one

/-- Evaluation of the straight-line displacement isotopy at time `t` and point `x` (F l.587–598). -/
theorem isotopy_apply (P : SmallDisplacementPackage V) (t : unitInterval) (x : V) :
    P.isotopy.toContMDiffMap (t, x) = x + (t : ℝ) • P.disp x :=
  displacementIsotopy_apply P.smooth P.lipschitz P.lip_lt_one t x

/-- Points outside the active region remain strictly fixed at every time along the straight-line
displacement isotopy (F l.587–598). -/
theorem isotopy_fixed_outside (P : SmallDisplacementPackage V) (t : unitInterval)
    {x : V} (hx : x ∉ P.region) : P.isotopy.toContMDiffMap (t, x) = x :=
  displacementIsotopy_eq_of_notMem_tsupport P.smooth P.lipschitz P.lip_lt_one t
    (fun h => hx (P.support_subset h))

/-- Every time slice of the displacement isotopy maps the active region into itself and fixes its
complement, hence preserves membership in `P.region` (F l.587–598). -/
theorem isotopy_mem_region_iff (P : SmallDisplacementPackage V) (t : unitInterval) (x : V) :
    P.isotopy.toContMDiffMap (t, x) ∈ P.region ↔ x ∈ P.region := by
  constructor
  · intro hx
    by_contra hnot
    exact hnot (P.isotopy_fixed_outside t hnot ▸ hx)
  · exact displacementIsotopy_mem P.smooth P.lipschitz P.lip_lt_one P.support_subset t

/-- Every time slice of the displacement isotopy is injective (F l.587–598). -/
theorem isotopy_injective (P : SmallDisplacementPackage V) (t : unitInterval) :
    Injective (fun x => P.isotopy.toContMDiffMap (t, x)) :=
  (P.isotopy.isSmoothEmbedding t).isEmbedding.injective

/-- The terminal map `x ↦ x + P.disp x` is injective and preserves membership in `P.region`
(F l.587–598). -/
theorem terminal_injective (P : SmallDisplacementPackage V) :
    Injective (fun x => x + P.disp x) := by
  have hinj := P.isotopy_injective 1
  intro x y hxy
  apply hinj
  simpa only [P.isotopy_apply, Set.Icc.coe_one, one_smul] using hxy

/-- The terminal map `x ↦ x + P.disp x` fixes every point outside `P.region` (F l.587–598). -/
theorem terminal_fixed_outside (P : SmallDisplacementPackage V) {x : V} (hx : x ∉ P.region) :
    x + P.disp x = x := by
  simpa only [P.isotopy_apply, Set.Icc.coe_one, one_smul] using P.isotopy_fixed_outside 1 hx

/-- The terminal map `x ↦ x + P.disp x` maps `P.region` into itself and fixes its complement,
preserving membership in `P.region` (F l.587–598). -/
theorem terminal_mem_region_iff (P : SmallDisplacementPackage V) (x : V) :
    x + P.disp x ∈ P.region ↔ x ∈ P.region := by
  simpa only [P.isotopy_apply, Set.Icc.coe_one, one_smul] using P.isotopy_mem_region_iff 1 x

/-- Realize a small ambient displacement on any compact set `A` by a compactly supported ambient
diffeotopy fixing `P.regionᶜ` at all times, together with exact endpoint and region invariance
properties (F l.587–598). -/
theorem exists_ambient_realization [FiniteDimensional ℝ V] (P : SmallDisplacementPackage V)
    {A : Set V} (hA : IsCompact A) :
    ∃ Φ : Diffeotopy 𝓘(ℝ, V) ∞ V, ∃ K : Set V, IsCompact K ∧
      (∀ t, ∀ x ∉ K, Φ (t, x) = x) ∧
      (∀ t, ∀ x ∉ P.region, Φ (t, x) = x) ∧
      (∀ t, ∀ x ∈ A, Φ (t, x) = x + (unitInterval.smoothTransition t : ℝ) • P.disp x) ∧
      (∀ x ∈ A, Φ.final x = x + P.disp x) ∧
      (∀ x ∉ P.region, Φ.final x = x) ∧
      (∀ x, Φ.final x ∈ P.region ↔ x ∈ P.region) := by
  obtain ⟨Φ, K, hK, hout, hΦ, hfix⟩ := exists_relativeDisplacement P.smooth P.lipschitz
    P.lip_lt_one P.compactSupport P.isOpen_region P.support_subset hA
  have hfinal_A : ∀ x ∈ A, Φ.final x = x + P.disp x := fun x hx => by
    simpa only [Diffeotopy.final_apply, unitInterval.smoothTransition_one, Set.Icc.coe_one,
      one_smul] using hΦ 1 x hx
  have hfinal_out : ∀ x ∉ P.region, Φ.final x = x := fun x hx =>
    (Φ.final_apply x).trans (hfix 1 x hx)
  have hmem : ∀ x, Φ.final x ∈ P.region ↔ x ∈ P.region := fun x => by
    constructor
    · intro hfx
      by_contra hnot
      exact hnot (hfinal_out x hnot ▸ hfx)
    · intro hx
      by_contra hnot
      have heq : Φ.final (Φ.final x) = Φ.final x := hfinal_out (Φ.final x) hnot
      exact hnot ((Φ.final.injective heq).symm ▸ hx)
  exact ⟨Φ, K, hK, hout, hfix, hΦ, hfinal_A, hfinal_out, hmem⟩

/-- Realize two small ambient displacements supported in disjoint open regions by a single
composed compactly supported diffeotopy that moves each compact core by its respective displacement
while fixing the complement of the union of the two regions (F l.587–598). -/
theorem exists_disjoint_pair_realization [FiniteDimensional ℝ V]
    (P₁ P₂ : SmallDisplacementPackage V) (hdisj : Disjoint P₁.region P₂.region)
    {A₁ A₂ : Set V} (hA₁ : IsCompact A₁) (hA₂ : IsCompact A₂)
    (hsub₁ : A₁ ⊆ P₁.region) (hsub₂ : A₂ ⊆ P₂.region) :
    ∃ Φ : Diffeotopy 𝓘(ℝ, V) ∞ V, ∃ K : Set V, IsCompact K ∧
      (∀ t, ∀ x ∉ K, Φ (t, x) = x) ∧
      (∀ t, ∀ x ∉ P₁.region ∪ P₂.region, Φ (t, x) = x) ∧
      (∀ x ∈ A₁, Φ.final x = x + P₁.disp x) ∧
      (∀ x ∈ A₂, Φ.final x = x + P₂.disp x) := by
  obtain ⟨Φ₁, K₁, hK₁, hout₁, hfix₁, _, hfin₁, hfin_out₁, hmem₁⟩ :=
    P₁.exists_ambient_realization hA₁
  obtain ⟨Φ₂, K₂, hK₂, hout₂, hfix₂, _, hfin₂, hfin_out₂, _⟩ :=
    P₂.exists_ambient_realization hA₂
  refine ⟨Φ₁.trans Φ₂, K₁ ∪ K₂, hK₁.union hK₂, ?_, ?_, ?_, ?_⟩
  · intro t x hx
    rw [Diffeotopy.trans_apply, hout₁ t x (fun h => hx (.inl h)),
      hout₂ t x (fun h => hx (.inr h))]
  · intro t x hx
    rw [Diffeotopy.trans_apply, hfix₁ t x (fun h => hx (.inl h)),
      hfix₂ t x (fun h => hx (.inr h))]
  · intro x hx
    have hx₁ : Φ₁.final x ∈ P₁.region := (hmem₁ x).mpr (hsub₁ hx)
    have hnot₂ : Φ₁.final x ∉ P₂.region := Set.disjoint_left.mp hdisj hx₁
    rw [Diffeotopy.final_trans, Diffeomorph.coe_trans, Function.comp_apply,
      hfin_out₂ _ hnot₂, hfin₁ x hx]
  · intro x hx
    have hnot₁ : x ∉ P₁.region := Set.disjoint_right.mp hdisj (hsub₂ hx)
    rw [Diffeotopy.final_trans, Diffeomorph.coe_trans, Function.comp_apply,
      hfin_out₁ x hnot₁, hfin₂ x hx]

end SmallDisplacementPackage

/-- A compactly supported scalar height perturbation lifted along a unit-height vector `dir` with
Lipschitz-small ambient vector displacement `x ↦ scalar x • dir` (F l.582–598). -/
structure ScalarHeightLiftPackage (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] where
  /-- The linear ambient height functional. -/
  height : V →L[ℝ] ℝ
  /-- The lift direction vector of unit height. -/
  dir : V
  /-- Unit-height normalization `height dir = 1`. -/
  height_dir : height dir = 1
  /-- The scalar perturbation function. -/
  scalar : V → ℝ
  /-- Lipschitz bound of the lifted vector field `x ↦ scalar x • dir`. -/
  lipConst : ℝ≥0
  /-- Open active region containing `tsupport scalar`. -/
  region : Set V
  /-- Smoothness of the scalar perturbation. -/
  smooth : ContDiff ℝ ∞ scalar
  /-- Lipschitz bound of the ambient lifted displacement. -/
  lipschitz : LipschitzWith lipConst (fun x => scalar x • dir)
  /-- Strict contraction bound `lipConst < 1`. -/
  lip_lt_one : lipConst < 1
  /-- Compactness of the support of `scalar`. -/
  compactSupport : HasCompactSupport scalar
  /-- Openness of the active region. -/
  isOpen_region : IsOpen region
  /-- Containment of the scalar support inside the active region. -/
  support_subset : tsupport scalar ⊆ region

namespace ScalarHeightLiftPackage

/-- Convert a `ScalarHeightLiftPackage` into its underlying `SmallDisplacementPackage`
(F l.587–598). -/
def toDisplacement (L : ScalarHeightLiftPackage V) : SmallDisplacementPackage V where
  disp := fun x => L.scalar x • L.dir
  lipConst := L.lipConst
  region := L.region
  smooth := L.smooth.smul contDiff_const
  lipschitz := L.lipschitz
  lip_lt_one := L.lip_lt_one
  compactSupport := L.compactSupport.smul_right
  isOpen_region := L.isOpen_region
  support_subset := (tsupport_smul_subset_left L.scalar (fun _ => L.dir)).trans L.support_subset

/-- Scale a scalar height lift by a factor `c` with `|c| ≤ 1`, retaining the same height
functional, lift direction, contraction constant, and active region (F l.587–598). -/
def scale (L : ScalarHeightLiftPackage V) (c : ℝ) (hc : |c| ≤ 1) :
    ScalarHeightLiftPackage V where
  height := L.height
  dir := L.dir
  height_dir := L.height_dir
  scalar := fun x => c * L.scalar x
  lipConst := L.lipConst
  region := L.region
  smooth := contDiff_const.mul L.smooth
  lipschitz := by
    have h := L.lipschitz.const_smul_of_norm_le_one (a := c)
      (by simpa [Real.norm_eq_abs] using hc)
    simpa [mul_smul] using h
  lip_lt_one := L.lip_lt_one
  compactSupport := L.compactSupport.mul_left
  isOpen_region := L.isOpen_region
  support_subset := (tsupport_mul_subset_right (f := fun _ => c) (g := L.scalar)).trans
    L.support_subset

/-- Negating a scalar height lift yields another valid scalar height lift in the same region
(F l.587–598). -/
def neg (L : ScalarHeightLiftPackage V) : ScalarHeightLiftPackage V where
  height := L.height
  dir := L.dir
  height_dir := L.height_dir
  scalar := fun x => -L.scalar x
  lipConst := L.lipConst
  region := L.region
  smooth := L.smooth.neg
  lipschitz := by
    have hfun : (fun x => (-L.scalar x) • L.dir) = fun x => -(L.scalar x • L.dir) :=
      funext fun x => neg_smul (L.scalar x) L.dir
    rw [hfun]
    exact L.lipschitz.neg
  lip_lt_one := L.lip_lt_one
  compactSupport := L.compactSupport.neg
  isOpen_region := L.isOpen_region
  support_subset := by
    have hsub : tsupport (fun x => -L.scalar x) = tsupport L.scalar := tsupport_neg L.scalar
    rw [hsub]
    exact L.support_subset

/-- The straight-line height change along a scalar height lift equals `height x + t * scalar x`
at every point `x` and time `t` (F l.587–598). -/
theorem height_isotopy_apply (L : ScalarHeightLiftPackage V) (t : unitInterval) (x : V) :
    L.height (L.toDisplacement.isotopy.toContMDiffMap (t, x)) =
      L.height x + (t : ℝ) * L.scalar x := by
  rw [L.toDisplacement.isotopy_apply]
  change L.height (x + (t : ℝ) • (L.scalar x • L.dir)) = _
  simp only [map_add, map_smul, L.height_dir, smul_eq_mul, mul_one]

/-- Realize a `ScalarHeightLiftPackage` on any compact set `A` by a compactly supported ambient
diffeotopy fixing `L.regionᶜ`, recording both the exact ambient displacement and the exact scalar
height shift at every time and at the endpoint `t = 1` (F l.587–598). -/
theorem exists_ambient_height_realization [FiniteDimensional ℝ V]
    (L : ScalarHeightLiftPackage V) {A : Set V} (hA : IsCompact A) :
    ∃ Φ : Diffeotopy 𝓘(ℝ, V) ∞ V, ∃ K : Set V, IsCompact K ∧
      (∀ t, ∀ x ∉ K, Φ (t, x) = x) ∧
      (∀ t, ∀ x ∉ L.region, Φ (t, x) = x) ∧
      (∀ t, ∀ x ∈ A, Φ (t, x) = x + (unitInterval.smoothTransition t : ℝ) • (L.scalar x • L.dir)) ∧
      (∀ t, ∀ x ∈ A, L.height (Φ (t, x)) =
        L.height x + (unitInterval.smoothTransition t : ℝ) * L.scalar x) ∧
      (∀ x ∈ A, L.height (Φ.final x) = L.height x + L.scalar x) := by
  obtain ⟨Φ, K, hK, hout, hfix, hΦ, hfinA, _, _⟩ :=
    L.toDisplacement.exists_ambient_realization hA
  refine ⟨Φ, K, hK, hout, hfix, hΦ, fun t x hx => ?_, fun x hx => ?_⟩
  · have h := congrArg L.height (hΦ t x hx)
    simpa only [toDisplacement, map_add, map_smul, L.height_dir, smul_eq_mul, mul_one] using h
  · have h := congrArg L.height (hfinA x hx)
    simpa only [toDisplacement, map_add, map_smul, L.height_dir, smul_eq_mul, mul_one] using h

end ScalarHeightLiftPackage

end SmallDisplacements

/-! ### Section 2: Morse Height Bands, Embedded Height & Framed Perturbation Unification -/

section HeightAndFramedPerturbations

section HeightBandTheory

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} {f g : M → ℝ}

/-- The first regular cut level of `HeightBands` lies strictly below the final cut level
(F l.582–598). -/
theorem heightBands_first_lt_last (B : HeightBands I f) :
    B.level 0 < B.level (Fin.last (B.count + 1)) :=
  B.strictMono (Fin.pos_of_ne_zero (by simp))

/-- Every consecutive pair of cut levels in `HeightBands` has strictly positive band width
(F l.582–598). -/
theorem heightBands_band_width_pos (B : HeightBands I f) (i : Fin (B.count + 1)) :
    0 < B.level i.succ - B.level i.castSucc :=
  sub_pos.mpr (B.band i).lt

/-- Every height value of `f` lies in the half-open interval `(B.level 0, B.level last]`
(F l.582–598). -/
theorem heightBands_range_subset_Ioc (B : HeightBands I f) :
    range f ⊆ Ioc (B.level 0) (B.level (Fin.last (B.count + 1))) := by
  rintro _ ⟨x, rfl⟩
  exact ⟨B.lower x, B.upper x⟩

/-- Every point `x : M` lies in a unique half-open band `(B.level i.castSucc, B.level i.succ]`
indexed by `i : Fin (B.count + 1)` (F l.582–598). -/
theorem heightBands_existsUnique_band (B : HeightBands I f) (x : M) :
    ∃! i : Fin (B.count + 1), f x ∈ Ioc (B.level i.castSucc) (B.level i.succ) := by
  classical
  let S : Finset (Fin (B.count + 2)) := Finset.univ.filter fun j => f x ≤ B.level j
  have hS : S.Nonempty := ⟨Fin.last (B.count + 1), Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    B.upper x⟩⟩
  let m := S.min' hS
  have hm_mem : m ∈ S := Finset.min'_mem S hS
  have hm_le : f x ≤ B.level m := (Finset.mem_filter.mp hm_mem).2
  have hm_ne : m ≠ 0 := fun h0 => not_lt_of_ge (h0 ▸ hm_le) (B.lower x)
  obtain ⟨i, hi⟩ := Fin.eq_succ_of_ne_zero hm_ne
  refine ⟨i, ⟨?_, hi ▸ hm_le⟩, fun j hj => ?_⟩
  · by_contra hnot
    have hle : f x ≤ B.level i.castSucc := le_of_not_gt hnot
    have hmem : i.castSucc ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩
    have hmin := Finset.min'_le S i.castSucc hmem
    have hlt : i.castSucc < m := hi ▸ Fin.castSucc_lt_succ
    exact not_lt_of_ge hmin hlt
  · by_contra hne
    rcases lt_or_gt_of_ne hne with hji | hij
    · have hle : j.succ ≤ i.castSucc := Fin.succ_le_castSucc_iff.mpr hji
      have h1 : B.level j.succ ≤ B.level i.castSucc := B.strictMono.monotone hle
      have h2 : i.castSucc < m := hi ▸ Fin.castSucc_lt_succ
      have h3 : B.level i.castSucc < f x := by
        by_contra hnot
        exact not_lt_of_ge (Finset.min'_le S i.castSucc
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_of_not_gt hnot⟩)) h2
      exact not_lt_of_ge (hj.2.trans h1) h3
    · have hle : i.succ ≤ j.castSucc := Fin.succ_le_castSucc_iff.mpr hij
      have h1 : B.level i.succ ≤ B.level j.castSucc := B.strictMono.monotone hle
      exact not_lt_of_ge ((hi ▸ hm_le).trans h1) hj.1

/-- Open interiors of distinct bands in `HeightBands` are pairwise disjoint (F l.582–598). -/
theorem heightBands_pairwise_disjoint_Ioo (B : HeightBands I f) :
    Pairwise (Disjoint on fun i : Fin (B.count + 1) =>
      Ioo (B.level i.castSucc) (B.level i.succ)) := by
  intro i j hij
  refine Set.disjoint_left.mpr fun t hti htj => ?_
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · have hle : B.level i.succ ≤ B.level j.castSucc :=
      B.strictMono.monotone (Fin.succ_le_castSucc_iff.mpr hlt)
    exact not_lt_of_ge hle (htj.1.trans hti.2)
  · have hle : B.level j.succ ≤ B.level i.castSucc :=
      B.strictMono.monotone (Fin.succ_le_castSucc_iff.mpr hgt)
    exact not_lt_of_ge hle (hti.1.trans htj.2)

/-- Every critical point of `f` lies strictly inside the open interval of its critical band and
cannot hit any cut level of `HeightBands` (F l.582–598). -/
theorem heightBands_criticalPoint_ne_level (B : HeightBands I f) {x : M}
    (hx : x ∈ criticalPoints I f) (j : Fin (B.count + 2)) :
    f x ≠ B.level j := fun heq =>
  (isRegularValue_iff_notMem_image_criticalPoints.mp (B.regular j)) ⟨x, hx, heq⟩

/-- Any two critical points falling in the same band of `HeightBands` share the same critical
value (F l.582–598). -/
theorem heightBands_critical_eq_of_same_band (B : HeightBands I f) (i : Fin (B.count + 1))
    {x y : M} (hx : x ∈ criticalPoints I f) (hy : y ∈ criticalPoints I f)
    (hfx : f x ∈ Icc (B.level i.castSucc) (B.level i.succ))
    (hfy : f y ∈ Icc (B.level i.castSucc) (B.level i.succ)) :
    f x = f y := by
  obtain ⟨c, _, hc⟩ := (B.band i).exists_mem_Ioo_forall_eq
  exact (hc x hx hfx).trans (hc y hy hfy).symm

/-- Transport `HeightBands` along pointwise equality of height functions (F l.582–598). -/
def heightBandsOfEq (B : HeightBands I f) (h : ∀ x, f x = g x) : HeightBands I g :=
  (funext h) ▸ B

/-- Pull back `HeightBands` along a `C^∞` diffeomorphism `σ : M' ≃ₘ^∞⟮I', I⟯ M`, preserving the
exact cut levels, regularity of every cut level, and critical-band structure (F l.582–598). -/
def heightBandsCompDiffeomorph {E' H' M' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [TopologicalSpace H'] [TopologicalSpace M'] [ChartedSpace H' M']
    {I' : ModelWithCorners ℝ E' H'} (B : HeightBands I f) (σ : M' ≃ₘ^∞⟮I', I⟯ M) :
    HeightBands I' (f ∘ σ) where
  count := B.count
  level := B.level
  strictMono := B.strictMono
  lower x := B.lower (σ x)
  upper x := B.upper (σ x)
  regular i := by
    rw [isRegularValue_iff_notMem_image_criticalPoints]
    rintro ⟨x, hx, hfx⟩
    have hcrit : σ x ∈ criticalPoints I f :=
      ((σ.isLocalDiffeomorph x).mem_criticalPoints_comp_iff (by simp)).mp hx
    exact (isRegularValue_iff_notMem_image_criticalPoints.mp (B.regular i)) ⟨σ x, hcrit, hfx⟩
  band i := (B.band i).comp_diffeomorph σ (by simp)

/-- Pulling back `HeightBands` along a diffeomorphism `σ` preserves band membership for every
point `x : M'` and every band index `i` (F l.582–598). -/
theorem heightBandsCompDiffeomorph_mem_band_iff
    {E' H' M' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [TopologicalSpace H'] [TopologicalSpace M'] [ChartedSpace H' M']
    {I' : ModelWithCorners ℝ E' H'} (B : HeightBands I f) (σ : M' ≃ₘ^∞⟮I', I⟯ M)
    (i : Fin (B.count + 1)) (x : M') :
    (f ∘ σ) x ∈ Ioc ((heightBandsCompDiffeomorph B σ).level i.castSucc)
        ((heightBandsCompDiffeomorph B σ).level i.succ) ↔
      f (σ x) ∈ Ioc (B.level i.castSucc) (B.level i.succ) :=
  Iff.rfl

/-- Every smooth height function already Morse on a closed protected set `C` admits a small Morse
perturbation inside any weak-Whitney neighborhood `𝒰`, stationary near `C`, together with finite
regular critical bands and strictly increasing regular cut levels (F l.582–598). -/
theorem exists_relativeMorse_with_band_partition [I.Boundaryless] [FiniteDimensional ℝ E]
    [IsManifold I ∞ M] [T2Space M] [CompactSpace M]
    (f : C^∞⟮I, M; 𝓘(ℝ), ℝ⟯) {C : Set M} (hC : IsClosed C) (hfC : IsMorseOn I f C)
    {𝒰 : Set C^∞⟮I, M; 𝓘(ℝ), ℝ⟯} (h𝒰 : 𝒰 ∈ 𝓝 f) :
    ∃ (g : C^∞⟮I, M; 𝓘(ℝ), ℝ⟯) (B : HeightBands I g),
      g ∈ 𝒰 ∧ IsMorse I g ∧ (g =ᶠ[𝓝ˢ C] f) ∧
      (∀ x : M, ∃! i : Fin (B.count + 1), g x ∈ Ioc (B.level i.castSucc) (B.level i.succ)) ∧
      (∀ x ∈ criticalPoints I g, ∀ j : Fin (B.count + 2), g x ≠ B.level j) := by
  obtain ⟨g, hg, hgm, hstat, ⟨B⟩⟩ := exists_relativeMorseHeightBands f hC hfC h𝒰
  exact ⟨g, B, hg, hgm, hstat, heightBands_existsUnique_band B,
    fun _ hx j => heightBands_criticalPoint_ne_level B hx j⟩

end HeightBandTheory

section EmbeddedAndFramedUnification

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] [CompactSpace M]

/-- Given a `ScalarHeightLiftPackage` on `V` whose terminal height `height ∘ e + scalar ∘ e` is
Morse on a compact embedded manifold `e`, produce a compactly supported relative diffeotopy with
finite regular critical bands and exact pointwise band partition (F l.582–598). -/
theorem exists_embeddedHeightBands_of_liftPackage
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [CompleteSpace V]
    (e : C^∞⟮I, M; 𝓘(ℝ, V), V⟯) (he : Manifold.IsSmoothEmbedding I 𝓘(ℝ, V) ∞ e)
    (L : ScalarHeightLiftPackage V)
    (hm : IsMorse I (fun x => L.height (e x) + L.scalar (e x))) :
    ∃ (Φ : Diffeotopy 𝓘(ℝ, V) ∞ V) (K : Set V)
      (B : HeightBands I (fun x => L.height (Φ.final (e x)))),
      IsCompact K ∧
      (∀ t, ∀ x ∉ K, Φ (t, x) = x) ∧
      (∀ t, ∀ x ∉ L.region, Φ (t, x) = x) ∧
      Manifold.IsSmoothEmbedding I 𝓘(ℝ, V) ∞ (fun x => Φ.final (e x)) ∧
      (∀ x : M, ∃! i : Fin (B.count + 1),
        L.height (Φ.final (e x)) ∈ Ioc (B.level i.castSucc) (B.level i.succ)) := by
  obtain ⟨Φ, K, hK, hout, hfix, hemb, ⟨B⟩⟩ := exists_relativeEmbeddedHeightBands e he
    L.height L.dir L.height_dir L.smooth L.lipschitz L.lip_lt_one L.compactSupport
    L.isOpen_region L.support_subset hm
  exact ⟨Φ, K, B, hK, hout, hfix, hemb, heightBands_existsUnique_band B⟩

/-- Realize a `SmallDisplacementPackage E4` on a framed surface with compact carrier, fixing the
exterior of `P.region` and leaving disjoint holes untouched (F l.587–598). -/
theorem exists_framedDisplacement_of_package {S : SurfaceData E4} {hole : Set E4}
    (hS : IsFramedSurface S hole) (hcarrier : IsCompact S.carrier)
    (P : SmallDisplacementPackage E4) :
    ∃ Φ : Diffeotopy (𝓡 4) ∞ E4, ∃ K : Set E4, IsCompact K ∧
      (∀ t, ∀ x ∉ K, Φ (t, x) = x) ∧
      (∀ t, ∀ x ∉ P.region, Φ (t, x) = x) ∧
      IsFramedSurface (S.map Φ.final.toEquiv) (Φ.final '' hole) ∧
      (S.map Φ.final.toEquiv).carrier = (fun x => x + P.disp x) '' S.carrier ∧
      (∀ x, (S.map Φ.final.toEquiv).f (Φ.final x) = S.f x) ∧
      (∀ x ∉ P.region, (S.map Φ.final.toEquiv).f x = S.f x) ∧
      (∀ x ∉ P.region, x ∈ (S.map Φ.final.toEquiv).carrier ↔ x ∈ S.carrier) ∧
      (Disjoint hole P.region → Φ.final '' hole = hole) := by
  obtain ⟨Φ, K, hK, hout, hfix, hframed, hcar, hmapf, hfixf⟩ :=
    exists_relativeFramedDisplacement hS hcarrier P.smooth P.lipschitz P.lip_lt_one
      P.compactSupport P.isOpen_region P.support_subset
  have hfinal_out : ∀ x ∉ P.region, Φ.final x = x := fun x hx =>
    (Φ.final_apply x).trans (hfix 1 x hx)
  have hcar_out : ∀ x ∉ P.region, x ∈ (S.map Φ.final.toEquiv).carrier ↔ x ∈ S.carrier := by
    intro x hx
    have hinv : Φ.final.toEquiv.symm x = x :=
      Φ.final.injective ((Φ.final.apply_symm_apply x).trans (hfinal_out x hx).symm)
    rw [SurfaceData.mem_map_carrier, hinv]
  have hhole : Disjoint hole P.region → Φ.final '' hole = hole := fun hdisj => by
    have hcongr : Φ.final '' hole = id '' hole :=
      Set.image_congr fun x hx => hfinal_out x (Set.disjoint_left.mp hdisj hx)
    simpa only [image_id] using hcongr
  exact ⟨Φ, K, hK, hout, hfix, hframed, hcar, hmapf, hfixf, hcar_out, hhole⟩

/-- Cross-leaf unification of `EmbeddedPerturbation`, `Height`, `EmbeddedHeight`, and
`FramedPerturbation`: given a compact embedded manifold `e : M → E4`, a compact-carrier framed
surface `S` in `E4`, and a `ScalarHeightLiftPackage E4` whose terminal height `height ∘ e +
scalar ∘ e` is Morse, a **single** compactly supported ambient diffeotopy `Φ` fixing `L.regionᶜ`
simultaneously realizes the Morse height perturbation with finite regular critical bands on `e`
and transports the framed surface `S` (fixing `S` and any disjoint holes outside `L.region`)
(F l.582–598). -/
theorem exists_simultaneous_embeddedHeight_framed_realization
    (e : C^∞⟮I, M; 𝓘(ℝ, E4), E4⟯) (he : Manifold.IsSmoothEmbedding I 𝓘(ℝ, E4) ∞ e)
    {S : SurfaceData E4} {hole : Set E4}
    (hS : IsFramedSurface S hole) (hcarrier : IsCompact S.carrier)
    (L : ScalarHeightLiftPackage E4)
    (hm : IsMorse I (fun x => L.height (e x) + L.scalar (e x))) :
    ∃ (Φ : Diffeotopy (𝓡 4) ∞ E4) (K : Set E4)
      (B : HeightBands I (fun x => L.height (Φ.final (e x)))),
      IsCompact K ∧
      (∀ t, ∀ x ∉ K, Φ (t, x) = x) ∧
      (∀ t, ∀ x ∉ L.region, Φ (t, x) = x) ∧
      Manifold.IsSmoothEmbedding I 𝓘(ℝ, E4) ∞ (fun x => Φ.final (e x)) ∧
      (∀ x : M, L.height (Φ.final (e x)) = L.height (e x) + L.scalar (e x)) ∧
      (∀ x : M, ∃! i : Fin (B.count + 1),
        L.height (Φ.final (e x)) ∈ Ioc (B.level i.castSucc) (B.level i.succ)) ∧
      IsFramedSurface (S.map Φ.final.toEquiv) (Φ.final '' hole) ∧
      (S.map Φ.final.toEquiv).carrier = (fun x => x + L.scalar x • L.dir) '' S.carrier ∧
      (∀ x, (S.map Φ.final.toEquiv).f (Φ.final x) = S.f x) ∧
      (∀ x ∉ L.region, (S.map Φ.final.toEquiv).f x = S.f x) ∧
      (Disjoint hole L.region → Φ.final '' hole = hole) := by
  let A : Set E4 := (e '' univ) ∪ S.carrier
  have hA : IsCompact A := (isCompact_univ.image e.contMDiff.continuous).union hcarrier
  obtain ⟨Φ, K, hK, hout, hfix, _, hfinA, hfinOut, _⟩ :=
    L.toDisplacement.exists_ambient_realization hA
  have hheight (x : M) : L.height (Φ.final (e x)) = L.height (e x) + L.scalar (e x) := by
    have hpt : Φ.final (e x) = e x + L.scalar (e x) • L.dir :=
      hfinA (e x) (.inl ⟨x, mem_univ x, rfl⟩)
    simpa only [map_add, map_smul, L.height_dir, smul_eq_mul, mul_one] using congrArg L.height hpt
  obtain ⟨B⟩ := nonempty_heightBands_of_isMorse ((funext hheight).symm ▸ hm)
  have hcar : (S.map Φ.final.toEquiv).carrier = (fun x => x + L.scalar x • L.dir) '' S.carrier :=
    Set.image_congr fun x hx => hfinA x (.inr hx)
  have hmapf : ∀ x, (S.map Φ.final.toEquiv).f (Φ.final x) = S.f x :=
    fun x => congrArg S.f (Φ.final.symm_apply_apply x)
  have hfixf : ∀ x ∉ L.region, (S.map Φ.final.toEquiv).f x = S.f x := fun x hx =>
    congrArg S.f ((congrArg Φ.final.symm (hfinOut x hx)).symm.trans (Φ.final.symm_apply_apply x))
  have hhole : Disjoint hole L.region → Φ.final '' hole = hole := fun hdisj => by
    have hcongr : Φ.final '' hole = id '' hole :=
      Set.image_congr fun x hx => hfinOut x (Set.disjoint_left.mp hdisj hx)
    simpa only [image_id] using hcongr
  exact ⟨Φ, K, B, hK, hout, hfix, isSmoothEmbedding_diffeomorph_comp he Φ.final, hheight,
    heightBands_existsUnique_band B, hS.map Φ.final, hcar, hmapf, hfixf, hhole⟩

end EmbeddedAndFramedUnification

end HeightAndFramedPerturbations

/-! ### Section 3: Lee Rounded Split-Saddle Recognition, Movies & Perturbation Bridge -/

section LeeRoundedAssembly

open ExoticS4.Movie.SphericalCobordism ExoticS4.Movie.SignedSphericalMovies
open ExoticS4.Movie.LeeFilling ExoticS4.Gl2.Tangle.MovieTool.BentMorse

/-- Open rounded window comparison between two spherical cobordisms `S` and `T` via a
collar-relative ambient diffeotopy `Φ` fixing `‖y‖ ≤ a` and `b ≤ ‖y‖` (F l.582–601, 1299–1306). -/
structure RoundedWindowComparison {source target : FramedLink}
    (S T : SphericalCobordism source target) where
  /-- The ambient collar-relative diffeotopy. -/
  motion : Diffeotopy (𝓡 4) ∞ E4
  /-- Inner fixed collar radius (`1 / 2 < innerRadius`). -/
  innerRadius : ℝ
  /-- Outer fixed collar radius (`outerRadius < 1`). -/
  outerRadius : ℝ
  /-- Strict lower bound keeping the inner input ball strictly inside the fixed collar. -/
  inner_gt_half : 1 / 2 < innerRadius
  /-- Strict upper bound keeping the outer unit sphere strictly inside the fixed collar. -/
  outer_lt_one : outerRadius < 1
  /-- Collar stationarity of `motion` on `‖y‖ ≤ innerRadius ∨ outerRadius ≤ ‖y‖`. -/
  fixed : ∀ t y, ‖y‖ ≤ innerRadius ∨ outerRadius ≤ ‖y‖ → motion (t, y) = y
  /-- Index type for the open comparison windows. -/
  Index : Type
  /-- The family of open comparison windows. -/
  window : Index → Set E4
  /-- Openness of each comparison window. -/
  isOpen_window : ∀ j, IsOpen (window j)
  /-- Coverage of both unit-ball traces by the comparison windows. -/
  cover : (motion.final '' S.filling.surface.carrier ∪ T.filling.surface.carrier) ∩
    closedBall 0 1 ⊆ ⋃ j, window j
  /-- Windowwise agreement of carriers. -/
  carrier_eq : ∀ j, window j ∩ T.filling.surface.carrier =
    window j ∩ motion.final '' S.filling.surface.carrier
  /-- Windowwise agreement of ordered normal defining maps. -/
  framing_eq : ∀ j, EqOn T.filling.surface.f (S.filling.surface.f ∘ motion.final.symm) (window j)

namespace RoundedWindowComparison

variable {source target : FramedLink} {S T : SphericalCobordism source target}

/-- A rounded window comparison certifies a collar-relative spherical cobordism isotopy
`S.Isotopic T` (F l.582–601, 1299–1306). -/
theorem toIsotopic (W : RoundedWindowComparison S T) : S.Isotopic T :=
  Isotopic.of_roundedWindows W.motion W.inner_gt_half W.outer_lt_one W.fixed
    W.window W.isOpen_window W.cover W.carrier_eq W.framing_eq

/-- A rounded window comparison yields a compact unit-core homeomorphism
`Core S.filling 1 ≃ₜ Core T.filling 1` (F l.1299–1306). -/
theorem nonempty_coreHomeomorph (W : RoundedWindowComparison S T) :
    Nonempty (Core S.filling 1 ≃ₜ Core T.filling 1) :=
  W.toIsotopic.nonempty_coreHomeomorph

/-- Transport `RoundedSplitCharts` along a rounded window comparison (F l.1299–1306). -/
def transportCharts (W : RoundedWindowComparison S T) (C : S.RoundedSplitCharts) :
    T.RoundedSplitCharts :=
  C.transport W.toIsotopic

/-- Any two grafts of the same unit-ball filling into shells related by a rounded window
comparison have identical orientation-sum evaluations (F l.1299–1306). -/
theorem evaluate_graft_eq (W : RoundedWindowComparison S T)
    {F : BallFilling LeeFilling.Label source} {D E : BallFilling LeeFilling.Label target}
    {v : LeeFilling.Label source}
    {a : Fin D.n ≃ {j : Fin S.filling.n // j ≠ S.inputIndex} ⊕ Fin F.n}
    {b : Fin E.n ≃ {j : Fin T.filling.n // j ≠ T.inputIndex} ⊕ Fin F.n}
    (hF : F.IsInUnitBall)
    (left : (S.labelled v).IsSubstAlong S.inputIndex F D a)
    (right : (T.labelled v).IsSubstAlong T.inputIndex F E b) :
    LeeFilling.evaluate D = LeeFilling.evaluate E :=
  W.toIsotopic.evaluate_graft hF left right

end RoundedWindowComparison

/-- Pointwise rounded germ comparison between two spherical cobordisms `S` and `T` along a
collar-relative ambient diffeotopy `motion` (F l.582–601, 1294–1306). -/
structure RoundedGermComparison {source target : FramedLink}
    (S T : SphericalCobordism source target) where
  /-- The ambient collar-relative diffeotopy. -/
  motion : Diffeotopy (𝓡 4) ∞ E4
  /-- Inner fixed collar radius (`1 / 2 < innerRadius`). -/
  innerRadius : ℝ
  /-- Outer fixed collar radius (`outerRadius < 1`). -/
  outerRadius : ℝ
  /-- Strict lower bound on the inner fixed collar radius. -/
  inner_gt_half : 1 / 2 < innerRadius
  /-- Strict upper bound on the outer fixed collar radius. -/
  outer_lt_one : outerRadius < 1
  /-- Collar stationarity outside the active shell annulus. -/
  fixed : ∀ t y, ‖y‖ ≤ innerRadius ∨ outerRadius ≤ ‖y‖ → motion (t, y) = y
  /-- Pointwise germ agreement of carrier and ordered framing on both compact traces. -/
  germ : ∀ x ∈ (motion.final '' S.filling.surface.carrier ∪ T.filling.surface.carrier) ∩
      closedBall 0 1,
    ∀ᶠ y in 𝓝 x, (y ∈ T.filling.surface.carrier ↔ y ∈ motion.final '' S.filling.surface.carrier) ∧
      T.filling.surface.f y = S.filling.surface.f (motion.final.symm y)

namespace RoundedGermComparison

variable {source target : FramedLink} {S T : SphericalCobordism source target}

/-- Compactness extracts a finite-window `RoundedWindowComparison` from any pointwise
`RoundedGermComparison` (F l.582–601, 1294–1306). -/
theorem exists_finite_windowComparison (G : RoundedGermComparison S T) :
    ∃ (n : ℕ) (W : RoundedWindowComparison S T), W.Index = Fin n := by
  obtain ⟨n, U, hU, hcov, hcar, hfr⟩ := exists_finite_roundedWindows G.motion.final G.germ
  exact ⟨n, ⟨G.motion, G.innerRadius, G.outerRadius, G.inner_gt_half, G.outer_lt_one,
    G.fixed, Fin n, U, hU, hcov, hcar, hfr⟩, rfl⟩

/-- A pointwise rounded germ comparison certifies `S.Isotopic T` (F l.582–601). -/
theorem toIsotopic (G : RoundedGermComparison S T) : S.Isotopic T :=
  Isotopic.of_roundedGerms G.motion G.inner_gt_half G.outer_lt_one G.fixed G.germ

end RoundedGermComparison

/-- Direct cross-leaf bridge from Section 1 (`SmallDisplacementPackage E4`) to
`LeeRoundedRecognition`: a small ambient displacement supported inside the open shell annulus
`{x | innerRadius < ‖x‖ ∧ ‖x‖ < outerRadius}` (`1 / 2 < innerRadius`, `outerRadius < 1`) with
pointwise germ matching between `S` and `T` (F l.587–601, 1294–1306). -/
structure RoundedDisplacementComparison {source target : FramedLink}
    (S T : SphericalCobordism source target) where
  /-- The small ambient displacement package from Section 1. -/
  displacement : SmallDisplacementPackage E4
  /-- Inner collar radius (`1 / 2 < innerRadius`). -/
  innerRadius : ℝ
  /-- Outer collar radius (`outerRadius < 1`). -/
  outerRadius : ℝ
  /-- Strict lower bound separating the inner ball from the displacement region. -/
  inner_gt_half : 1 / 2 < innerRadius
  /-- Strict upper bound separating the unit sphere from the displacement region. -/
  outer_lt_one : outerRadius < 1
  /-- Containment of the displacement's active region inside the open shell annulus. -/
  region_subset_annulus : displacement.region ⊆ {x | innerRadius < ‖x‖ ∧ ‖x‖ < outerRadius}
  /-- Pointwise carrier and ordered framing germ comparison after displacement. -/
  germ : ∀ x ∈ ((fun y => y + displacement.disp y) '' S.filling.surface.carrier ∪
      T.filling.surface.carrier) ∩ closedBall 0 1,
    ∀ᶠ y in 𝓝 x,
      (y ∈ T.filling.surface.carrier ↔
        y ∈ (fun z => z + displacement.disp z) '' S.filling.surface.carrier) ∧
      (∀ z, z + displacement.disp z = y → T.filling.surface.f y = S.filling.surface.f z)

namespace RoundedDisplacementComparison

variable {source target : FramedLink} {S T : SphericalCobordism source target}

/-- A `RoundedDisplacementComparison` constructs a collar-relative shell isotopy `S.Isotopic T`
(F l.587–601, 1294–1306). -/
theorem toIsotopic (D : RoundedDisplacementComparison S T) : S.Isotopic T :=
  Isotopic.of_roundedDisplacement D.displacement.smooth D.displacement.lipschitz
    D.displacement.lip_lt_one D.inner_gt_half D.outer_lt_one
    (D.displacement.support_subset.trans D.region_subset_annulus) D.germ

/-- Construct a `RoundedDisplacementComparison` directly from a `ScalarHeightLiftPackage E4`
supported inside the open shell annulus (F l.587–601, 1294–1306). -/
def ofHeightLift (L : ScalarHeightLiftPackage E4) {a b : ℝ} (ha : 1 / 2 < a) (hb : b < 1)
    (hreg : L.region ⊆ {x | a < ‖x‖ ∧ ‖x‖ < b})
    (germ : ∀ x ∈ ((fun y => y + L.scalar y • L.dir) '' S.filling.surface.carrier ∪
        T.filling.surface.carrier) ∩ closedBall 0 1,
      ∀ᶠ y in 𝓝 x,
        (y ∈ T.filling.surface.carrier ↔
          y ∈ (fun z => z + L.scalar z • L.dir) '' S.filling.surface.carrier) ∧
        (∀ z, z + L.scalar z • L.dir = y → T.filling.surface.f y = S.filling.surface.f z)) :
    RoundedDisplacementComparison S T where
  displacement := L.toDisplacement
  innerRadius := a
  outerRadius := b
  inner_gt_half := ha
  outer_lt_one := hb
  region_subset_annulus := hreg
  germ := germ

/-- A `RoundedDisplacementComparison` simultaneously certifies `S.Isotopic T` AND produces a
framed-surface diffeotopy transporting `S.filling.surface` (when its carrier is compact) while
fixing the entire inner and outer fixed collars (F l.587–601, 1294–1306). -/
theorem isotopic_and_framed_realization (D : RoundedDisplacementComparison S T)
    (hcarrier : IsCompact S.filling.surface.carrier) :
    S.Isotopic T ∧
    ∃ Φ : Diffeotopy (𝓡 4) ∞ E4, ∃ K : Set E4, IsCompact K ∧
      (∀ t, ∀ x ∉ K, Φ (t, x) = x) ∧
      (∀ t, ∀ x, ‖x‖ ≤ D.innerRadius ∨ D.outerRadius ≤ ‖x‖ → Φ (t, x) = x) ∧
      IsFramedSurface (S.filling.surface.map Φ.final.toEquiv)
        (Φ.final '' (⋃ i, S.filling.chart i '' ball (0 : E4) 1)) ∧
      (S.filling.surface.map Φ.final.toEquiv).carrier =
        (fun x => x + D.displacement.disp x) '' S.filling.surface.carrier := by
  obtain ⟨Φ, K, hK, hout, hfix, hframed, hcar, _, _, _, _⟩ :=
    exists_framedDisplacement_of_package S.filling.isFramedSurface hcarrier D.displacement
  refine ⟨D.toIsotopic, Φ, K, hK, hout, ?_, hframed, hcar⟩
  intro t x hx
  apply hfix t x
  intro hmem
  have hann := D.region_subset_annulus hmem
  exact hx.elim hann.1.not_ge hann.2.not_ge

end RoundedDisplacementComparison

/-- Finite multi-step recognition chains of collar-relative spherical cobordism comparisons,
composable across rounded windows, pointwise germs, and small ambient displacements
(F l.582–601, 1299–1306). -/
inductive RoundedShellChain {source target : FramedLink} :
    SphericalCobordism source target → SphericalCobordism source target → Type 1 where
  | refl (S : SphericalCobordism source target) : RoundedShellChain S S
  | stepIso {S T U : SphericalCobordism source target} :
      S.Isotopic T → RoundedShellChain T U → RoundedShellChain S U
  | stepWindow {S T U : SphericalCobordism source target} :
      RoundedWindowComparison S T → RoundedShellChain T U → RoundedShellChain S U
  | stepGerm {S T U : SphericalCobordism source target} :
      RoundedGermComparison S T → RoundedShellChain T U → RoundedShellChain S U
  | stepDisplacement {S T U : SphericalCobordism source target} :
      RoundedDisplacementComparison S T → RoundedShellChain T U → RoundedShellChain S U

namespace RoundedShellChain

variable {source target : FramedLink}

/-- Concatenate two multi-step rounded shell recognition chains (F l.582–601, 1299–1306). -/
def append {S T U : SphericalCobordism source target} :
    RoundedShellChain S T → RoundedShellChain T U → RoundedShellChain S U
  | .refl _, c₂ => c₂
  | .stepIso h c₁, c₂ => .stepIso h (c₁.append c₂)
  | .stepWindow w c₁, c₂ => .stepWindow w (c₁.append c₂)
  | .stepGerm g c₁, c₂ => .stepGerm g (c₁.append c₂)
  | .stepDisplacement d c₁, c₂ => .stepDisplacement d (c₁.append c₂)

/-- Number of elementary comparison steps in a `RoundedShellChain`. -/
def length {S T : SphericalCobordism source target} : RoundedShellChain S T → ℕ
  | .refl _ => 0
  | .stepIso _ c => c.length + 1
  | .stepWindow _ c => c.length + 1
  | .stepGerm _ c => c.length + 1
  | .stepDisplacement _ c => c.length + 1

/-- Concatenation adds chain lengths (F l.582–601). -/
theorem length_append {S T U : SphericalCobordism source target}
    (c₁ : RoundedShellChain S T) (c₂ : RoundedShellChain T U) :
    (c₁.append c₂).length = c₁.length + c₂.length := by
  induction c₁ with
  | refl _ => simp [append, length]
  | stepIso _ _ ih => simp [append, length, ih, Nat.add_right_comm]
  | stepWindow _ _ ih => simp [append, length, ih, Nat.add_right_comm]
  | stepGerm _ _ ih => simp [append, length, ih, Nat.add_right_comm]
  | stepDisplacement _ _ ih => simp [append, length, ih, Nat.add_right_comm]

/-- Collapse any finite `RoundedShellChain S T` into a single collar-relative isotopy
`S.Isotopic T` via `Isotopic.refl` and `Isotopic.trans` (F l.582–601, 1299–1306). -/
theorem toIsotopic {S T : SphericalCobordism source target} :
    RoundedShellChain S T → S.Isotopic T
  | .refl S => Isotopic.refl S
  | .stepIso h c => h.trans c.toIsotopic
  | .stepWindow w c => w.toIsotopic.trans c.toIsotopic
  | .stepGerm g c => g.toIsotopic.trans c.toIsotopic
  | .stepDisplacement d c => d.toIsotopic.trans c.toIsotopic

/-- Transport `RoundedSplitCharts` across an entire multi-step recognition chain
(F l.1299–1306). -/
def transportCharts {S T : SphericalCobordism source target}
    (c : RoundedShellChain S T) (C : S.RoundedSplitCharts) : T.RoundedSplitCharts :=
  C.transport c.toIsotopic

end RoundedShellChain

/-- Geometric split-saddle chart package for a spherical cobordism `S`, combining its three-region
`RoundedSplitCharts`, outgoing two-component ordering `out`, and incoming circular seam `seam`
(F l.1294–1306). -/
structure RoundedSplitChartsPackage {source target : FramedLink}
    (S : SphericalCobordism source target) where
  /-- Closed three-region planar pants charts on `Core S.filling 1`. -/
  charts : S.RoundedSplitCharts
  /-- Physical ordering of the two outgoing link components. -/
  out : Bool ≃ LinkComponent target
  /-- Circular seam homeomorphism on the incoming link support. -/
  seam : linkSupport source ≃ₜ Circle

namespace RoundedSplitChartsPackage

variable {source target : FramedLink} {S T : SphericalCobordism source target}

/-- Transport a `RoundedSplitChartsPackage` along any collar-relative isotopy `S.Isotopic T`
(F l.1299–1306). -/
def transport (pkg : RoundedSplitChartsPackage S) (h : S.Isotopic T) :
    RoundedSplitChartsPackage T where
  charts := pkg.charts.transport h
  out := pkg.out
  seam := pkg.seam

/-- Transport a `RoundedSplitChartsPackage` along a multi-step `RoundedShellChain`
(F l.1299–1306). -/
def transportChain (pkg : RoundedSplitChartsPackage S) (c : RoundedShellChain S T) :
    RoundedSplitChartsPackage T :=
  pkg.transport c.toIsotopic

/-- The target link of a rounded split has exactly two connected components (F l.1294–1306). -/
theorem target_card_eq_two (pkg : RoundedSplitChartsPackage S) :
    Nat.card (LinkComponent target) = 2 :=
  (Nat.card_congr pkg.out).symm.trans (by rw [Nat.card_eq_fintype_card]; decide)

/-- The incoming link support of a rounded split is connected (F l.1294–1306). -/
theorem connectedSpace_source_linkSupport (pkg : RoundedSplitChartsPackage S) :
    ConnectedSpace (linkSupport source) :=
  pkg.seam.connectedSpace_iff.mpr inferInstance

/-- The carrier of the rounded split shell is connected (F l.1294–1306). -/
theorem connectedSpace_carrier (pkg : RoundedSplitChartsPackage S) :
    ConnectedSpace S.filling.surface.carrier :=
  pkg.charts.connectedSpace_carrier

/-- The orientation sum on the rounded split shell equals `splitCoordinates` (F l.1294–1306). -/
theorem evaluate_eq_splitCoordinates (pkg : RoundedSplitChartsPackage S)
    (v : LeeFilling.Label source) :
    (fun σ => LeeFilling.evaluate (S.labelled v) (σ ∘ pkg.out.symm)) =
      splitCoordinates (fun c => v (fun _ => c)) :=
  S.evaluate_roundedSplit pkg.charts pkg.out pkg.seam v

/-- Every mixed outgoing colouring (`σ false ≠ σ true`) has orientation-sum coefficient zero on
a rounded split shell (F l.1294–1306). -/
theorem evaluate_mixed_zero (pkg : RoundedSplitChartsPackage S)
    (v : LeeFilling.Label source) {σ : Bool → Bool} (hmix : σ false ≠ σ true) :
    LeeFilling.evaluate (S.labelled v) (σ ∘ pkg.out.symm) = 0 := by
  have h := congrFun (pkg.evaluate_eq_splitCoordinates v) σ
  simpa [splitCoordinates, hmix] using h

/-- On constant outgoing colourings, the rounded split orientation sum evaluates to `2 * v false`
and `-2 * v true` respectively (F l.1294–1306). -/
theorem evaluate_const_colouring (pkg : RoundedSplitChartsPackage S)
    (v : LeeFilling.Label source) (c : Bool) :
    LeeFilling.evaluate (S.labelled v) ((fun _ => c) ∘ pkg.out.symm) =
      (if c then -2 else 2) * v (fun _ => c) := by
  have h := congrFun (pkg.evaluate_eq_splitCoordinates v) (fun _ => c)
  simpa [splitCoordinates] using h

/-- Under the common cup normalization `(P.r false)^2 = 2`, the closed saddle matrix computes the
geometric orientation sum on `S` (F l.1294–1306). -/
theorem stateAction_eq_splitOutput {R : Type} [CommRing R] [Algebra ℚ R] [Invertible (2 : R)]
    (P : Pigments R) (h : (P.r false : R) ^ 2 = 2)
    (pkg : RoundedSplitChartsPackage S) (v : LeeFilling.Label source) (b : Bool) :
    stateAction (k := ℚ) ((closedSaddle (P := P) (k := ℚ) true b).val)
      (splitInputState P (fun c => v (fun _ => c))) =
      splitOutputState P (fun σ => LeeFilling.evaluate (S.labelled v) (σ ∘ pkg.out.symm)) :=
  S.stateAction_roundedSplit P h pkg.charts pkg.out pkg.seam v b

/-- Under a positive-arity graft `F ↦ D` into `S`, the closed saddle matrix computes the exact
geometric orientation sum of `D` (F l.1294–1306, 1351–1354). -/
theorem stateAction_graft_eq_splitOutput {R : Type} [CommRing R] [Algebra ℚ R] [Invertible (2 : R)]
    (P : Pigments R) (h : (P.r false : R) ^ 2 = 2)
    (pkg : RoundedSplitChartsPackage S) (v : LeeFilling.Label source) (b : Bool)
    {F : BallFilling LeeFilling.Label source} {D : BallFilling LeeFilling.Label target}
    [ConnectedSpace F.surface.carrier] (positive : 0 < F.n) (hF : F.IsInUnitBall)
    {a : Fin D.n ≃ {j : Fin S.filling.n // j ≠ S.inputIndex} ⊕ Fin F.n}
    (graft : (S.labelled v).IsSubstAlong S.inputIndex F D a) :
    stateAction (k := ℚ) ((closedSaddle (P := P) (k := ℚ) true b).val)
      (splitInputState P (fun c => LeeFilling.evaluate F (fun _ => c))) =
      splitOutputState P (fun σ => LeeFilling.evaluate D (σ ∘ pkg.out.symm)) :=
  S.stateAction_roundedSplit_graft P h pkg.charts pkg.out pkg.seam v b positive hF graft

/-- Two grafts of the same inner filling `F` into shells connected by a multi-step
`RoundedShellChain` yield identical `splitOutputState` values (F l.1294–1306, 1351–1354). -/
theorem splitOutputState_graft_invariant_of_chain {R : Type} [CommRing R] [Algebra ℚ R]
    [Invertible (2 : R)] (P : Pigments R) (h : (P.r false : R) ^ 2 = 2)
    (pkg : RoundedSplitChartsPackage S) (chain : RoundedShellChain S T)
    (v : LeeFilling.Label source)
    {F : BallFilling LeeFilling.Label source}
    {D E : BallFilling LeeFilling.Label target}
    [ConnectedSpace F.surface.carrier] (positive : 0 < F.n) (hF : F.IsInUnitBall)
    {a : Fin D.n ≃ {j : Fin S.filling.n // j ≠ S.inputIndex} ⊕ Fin F.n}
    {a' : Fin E.n ≃ {j : Fin T.filling.n // j ≠ T.inputIndex} ⊕ Fin F.n}
    (graftS : (S.labelled v).IsSubstAlong S.inputIndex F D a)
    (graftT : (T.labelled v).IsSubstAlong T.inputIndex F E a') :
    splitOutputState P (fun σ => LeeFilling.evaluate D (σ ∘ pkg.out.symm)) =
      splitOutputState P (fun σ => LeeFilling.evaluate E (σ ∘ pkg.out.symm)) := by
  have hS := pkg.stateAction_graft_eq_splitOutput P h v true positive hF graftS
  have hT := (pkg.transportChain chain).stateAction_graft_eq_splitOutput P h v true
    positive hF graftT
  exact hS.symm.trans hT

end RoundedSplitChartsPackage

section GeneratedLeeRoundedMovies

/-- Public functoriality of `singletonLabel` under `Cx.singleMap` in homological degree zero
(F l.1294–1303). -/
theorem singletonLabel_comp_singleMap {V W : ModuleCat ℚ} (f : V ⟶ W) (x : V) :
    singletonLabel x ≫ Cx.singleMap f 0 = singletonLabel (f x) := by
  apply Cx.hom_ext
  funext i j
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro r
  change ℚ at r
  change (∑ _ : Unit, f (r • x)) = r • f x
  simp

/-- Functoriality of `singletonLabel` under composition with a chain map `g` that is homotopic to
`Cx.singleMap f 0` on `Cx.chainClass₀` (F l.1294–1303). -/
theorem singletonLabel_chainClass_of_homotopic {V W : ModuleCat ℚ}
    (f : V ⟶ W) (g : Cx.single V 0 ⟶ Cx.single W 0)
    (h : Cx.Homotopic g (Cx.singleMap f 0)) (x : V) :
    Cx.chainClass₀ (k := ℚ) (singletonLabel x ≫ g) =
      Cx.chainClass₀ (k := ℚ) (singletonLabel (f x)) := by
  rw [← singletonLabel_comp_singleMap f x]
  exact (Cx.chainClass₀_eq_iff (k := ℚ) _ _).mpr (h.comp_right (singletonLabel x))

variable {R A : Type} [CommRing R] [CommRing A] [Algebra ℚ R] [Algebra ℚ A]
  [Invertible (2 : R)] [Invertible (2 : A)] {P : Pigments R}
  {Event : Type} {T : LocalTemplates P ℚ Event} {B : DiagramBoundary Empty}
  {realizes : SphericalLinkRealization P ℚ B} {G : SphericalMovieGeometry T B realizes}

/-- Packaged generated-Lee rounded split-saddle movie reading on a spherical cobordism `S`,
combining its `RoundedSplitChartsPackage`, signed closed-saddle endpoint charts, and single-saddle
homotopy reading (F l.1294–1306, 1351–1354). -/
structure RoundedSplitMovieReading (M : SignedSphericalMovies G)
    (φ : R →ₐ[ℚ] A) (hLee : φ P.teeVal = 1)
    {source target : FramedLink} (S : SphericalCobordism source target) where
  /-- Geometric rounded split charts, outgoing circle order, and circular incoming seam. -/
  chartsPkg : RoundedSplitChartsPackage S
  /-- Sign parameter of the closed split saddle. -/
  sign : Bool
  /-- Cup normalization `(Q.r false)^2 = 2` in the specialized coefficient ring `A`. -/
  pigment_sq : ((P.map φ.toRingHom).r false : A) ^ 2 = 2
  /-- Quantum degree of the chosen presentation. -/
  qDeg : ℤ
  /-- The movie presentation representing `S`. -/
  pres : G.Presentation source target qDeg
  /-- Representation certificate linking `pres` to `S`. -/
  represents : G.represents pres S
  /-- Specialized source endpoint isomorphism onto the closed-saddle source state module. -/
  srcIso : (Cx.map (generatedLeeFunctor φ hLee)).obj (G.diagram source).diagram.complex ≅
    Cx.single ((FoamCat.leeStates (k := ℚ) ((P.map_teeVal φ).trans hLee)).obj
      ((FoamCat.reindex (noCuts Unit)).obj
        (saddleSource (P := P.map φ.toRingHom) (k := ℚ) true sign))) 0
  /-- Specialized target endpoint isomorphism onto the closed-saddle target state module. -/
  dstIso : (Cx.map (generatedLeeFunctor φ hLee)).obj (G.diagram target).diagram.complex ≅
    Cx.single ((FoamCat.leeStates (k := ℚ) ((P.map_teeVal φ).trans hLee)).obj
      ((FoamCat.reindex (noCuts Unit)).obj
        (saddleTarget (P := P.map φ.toRingHom) (k := ℚ) true sign))) 0
  /-- Chain homotopy identifying the normalized generated-Lee chain map with `closedSaddle`. -/
  reading : Cx.Homotopic (srcIso.inv ≫ M.generatedLeeChain φ hLee pres ≫ dstIso.hom)
    (Cx.singleMap ((FoamCat.leeStates (k := ℚ) ((P.map_teeVal φ).trans hLee)).map
      (closedSaddle (P := P.map φ.toRingHom) (k := ℚ) true sign)) 0)

namespace RoundedSplitMovieReading

variable {M : SignedSphericalMovies G} {φ : R →ₐ[ℚ] A} {hLee : φ P.teeVal = 1}
  {source target : FramedLink} {S S' : SphericalCobordism source target}

/-- Transport a `RoundedSplitMovieReading` from `S` across any collar-relative isotopy
`S.Isotopic S'` to any presentation `n` representing `S'` (possibly at a different quantum degree
`q'`) (F l.1294–1306). -/
def transport (Rdg : RoundedSplitMovieReading M φ hLee S)
    (motion : S.Isotopic S') {q' : ℤ} {n : G.Presentation source target q'}
    (hn : G.represents n S') :
    RoundedSplitMovieReading M φ hLee S' where
  chartsPkg := Rdg.chartsPkg.transport motion
  sign := Rdg.sign
  pigment_sq := Rdg.pigment_sq
  qDeg := q'
  pres := n
  represents := hn
  srcIso := Rdg.srcIso
  dstIso := Rdg.dstIso
  reading := by
    have hcomp := M.generatedLeeChain_homotopic_of_isotopic φ hLee motion Rdg.represents hn
    have hmoved : Cx.Homotopic (Rdg.srcIso.inv ≫ M.generatedLeeChain φ hLee n ≫ Rdg.dstIso.hom)
        (Rdg.srcIso.inv ≫ M.generatedLeeChain φ hLee Rdg.pres ≫ Rdg.dstIso.hom) := by
      simpa only [Category.assoc] using
        (hcomp.symm.comp_right Rdg.srcIso.inv).comp_left Rdg.dstIso.hom
    exact hmoved.trans Rdg.reading

/-- Evaluate `generatedLeeCobordism` directly on any positive-arity graft `F ↦ D` into `S`,
recovering the exact `splitOutputState` of `D` (F l.1294–1306, 1351–1354). -/
theorem evaluate_graft (Rdg : RoundedSplitMovieReading M φ hLee S)
    {F : BallFilling LeeFilling.Label source} {D : BallFilling LeeFilling.Label target}
    [ConnectedSpace F.surface.carrier] (positive : 0 < F.n) (hF : F.IsInUnitBall)
    (v : LeeFilling.Label source)
    {a : Fin D.n ≃ {j : Fin S.filling.n // j ≠ S.inputIndex} ⊕ Fin F.n}
    (graft : (S.labelled v).IsSubstAlong S.inputIndex F D a) :
    let Q := P.map φ.toRingHom
    let x : (FoamCat.leeStates (k := ℚ) ((P.map_teeVal φ).trans hLee)).obj
        ((FoamCat.reindex (noCuts Unit)).obj
          (saddleSource (P := Q) (k := ℚ) true Rdg.sign)) :=
      ⟨splitInputState Q (fun c => LeeFilling.evaluate F (fun _ => c)),
        splitInputState_mem Q Rdg.pigment_sq _⟩
    ∃ y : (FoamCat.leeStates (k := ℚ) ((P.map_teeVal φ).trans hLee)).obj
        ((FoamCat.reindex (noCuts Unit)).obj
          (saddleTarget (P := Q) (k := ℚ) true Rdg.sign)),
      Subtype.val y =
        splitOutputState Q (fun σ => LeeFilling.evaluate D (σ ∘ Rdg.chartsPkg.out.symm)) ∧
      M.generatedLeeCobordism φ hLee S (Cx.chainClass₀ (singletonLabel x ≫ Rdg.srcIso.inv)) =
        Cx.chainClass₀ (singletonLabel y ≫ Rdg.dstIso.inv) :=
  M.generatedLeeCobordism_roundedSplit_graft φ hLee S Rdg.chartsPkg.charts Rdg.chartsPkg.out
    Rdg.chartsPkg.seam Rdg.sign Rdg.pigment_sq Rdg.represents Rdg.srcIso Rdg.dstIso Rdg.reading
    positive hF v graft

/-- Evaluate `generatedLeeCobordism` on any graft into a cobordism `S'` connected to `S` by an
arbitrary multi-step `RoundedShellChain` (covering rounded windows, pointwise germs, and small
ambient displacements) (F l.582–601, 1294–1306, 1351–1354). -/
theorem evaluate_graft_of_chain (Rdg : RoundedSplitMovieReading M φ hLee S)
    (chain : RoundedShellChain S S')
    {q' : ℤ} {n : G.Presentation source target q'} (hn : G.represents n S')
    {F : BallFilling LeeFilling.Label source} {D : BallFilling LeeFilling.Label target}
    [ConnectedSpace F.surface.carrier] (positive : 0 < F.n) (hF : F.IsInUnitBall)
    (v : LeeFilling.Label source)
    {a : Fin D.n ≃ {j : Fin S'.filling.n // j ≠ S'.inputIndex} ⊕ Fin F.n}
    (graft : (S'.labelled v).IsSubstAlong S'.inputIndex F D a) :
    let Q := P.map φ.toRingHom
    let x : (FoamCat.leeStates (k := ℚ) ((P.map_teeVal φ).trans hLee)).obj
        ((FoamCat.reindex (noCuts Unit)).obj
          (saddleSource (P := Q) (k := ℚ) true Rdg.sign)) :=
      ⟨splitInputState Q (fun c => LeeFilling.evaluate F (fun _ => c)),
        splitInputState_mem Q Rdg.pigment_sq _⟩
    ∃ y : (FoamCat.leeStates (k := ℚ) ((P.map_teeVal φ).trans hLee)).obj
        ((FoamCat.reindex (noCuts Unit)).obj
          (saddleTarget (P := Q) (k := ℚ) true Rdg.sign)),
      Subtype.val y =
        splitOutputState Q (fun σ => LeeFilling.evaluate D (σ ∘ Rdg.chartsPkg.out.symm)) ∧
      M.generatedLeeCobordism φ hLee S' (Cx.chainClass₀ (singletonLabel x ≫ Rdg.srcIso.inv)) =
        Cx.chainClass₀ (singletonLabel y ≫ Rdg.dstIso.inv) :=
  M.generatedLeeCobordism_roundedSplit_graft_of_isotopic φ hLee chain.toIsotopic
    Rdg.chartsPkg.charts Rdg.chartsPkg.out Rdg.chartsPkg.seam Rdg.sign Rdg.pigment_sq
    Rdg.represents hn Rdg.srcIso Rdg.dstIso Rdg.reading positive hF v graft

/-- Cross-leaf specialization: evaluate `generatedLeeCobordism` on a graft into `S'` recognized
from `S` by open rounded comparison windows (F l.582–601, 1294–1306). -/
theorem evaluate_graft_of_roundedWindows (Rdg : RoundedSplitMovieReading M φ hLee S)
    (W : RoundedWindowComparison S S')
    {q' : ℤ} {n : G.Presentation source target q'} (hn : G.represents n S')
    {F : BallFilling LeeFilling.Label source} {D : BallFilling LeeFilling.Label target}
    [ConnectedSpace F.surface.carrier] (positive : 0 < F.n) (hF : F.IsInUnitBall)
    (v : LeeFilling.Label source)
    {a : Fin D.n ≃ {j : Fin S'.filling.n // j ≠ S'.inputIndex} ⊕ Fin F.n}
    (graft : (S'.labelled v).IsSubstAlong S'.inputIndex F D a) :
    let Q := P.map φ.toRingHom
    let x : (FoamCat.leeStates (k := ℚ) ((P.map_teeVal φ).trans hLee)).obj
        ((FoamCat.reindex (noCuts Unit)).obj
          (saddleSource (P := Q) (k := ℚ) true Rdg.sign)) :=
      ⟨splitInputState Q (fun c => LeeFilling.evaluate F (fun _ => c)),
        splitInputState_mem Q Rdg.pigment_sq _⟩
    ∃ y : (FoamCat.leeStates (k := ℚ) ((P.map_teeVal φ).trans hLee)).obj
        ((FoamCat.reindex (noCuts Unit)).obj
          (saddleTarget (P := Q) (k := ℚ) true Rdg.sign)),
      Subtype.val y =
        splitOutputState Q (fun σ => LeeFilling.evaluate D (σ ∘ Rdg.chartsPkg.out.symm)) ∧
      M.generatedLeeCobordism φ hLee S' (Cx.chainClass₀ (singletonLabel x ≫ Rdg.srcIso.inv)) =
        Cx.chainClass₀ (singletonLabel y ≫ Rdg.dstIso.inv) :=
  Rdg.evaluate_graft_of_chain (.stepWindow W (.refl S')) hn positive hF v graft

/-- Cross-leaf specialization: evaluate `generatedLeeCobordism` on a graft into `S'` recognized
from `S` by a small ambient displacement package supported in the shell annulus
(unifying `EmbeddedPerturbation`, `LeeRoundedRecognition`, `LeeRoundedSplit`, and
`LeeRoundedMovie`) (F l.587–601, 1294–1306). -/
theorem evaluate_graft_of_roundedDisplacement (Rdg : RoundedSplitMovieReading M φ hLee S)
    (Dcomp : RoundedDisplacementComparison S S')
    {q' : ℤ} {n : G.Presentation source target q'} (hn : G.represents n S')
    {F : BallFilling LeeFilling.Label source} {D : BallFilling LeeFilling.Label target}
    [ConnectedSpace F.surface.carrier] (positive : 0 < F.n) (hF : F.IsInUnitBall)
    (v : LeeFilling.Label source)
    {a : Fin D.n ≃ {j : Fin S'.filling.n // j ≠ S'.inputIndex} ⊕ Fin F.n}
    (graft : (S'.labelled v).IsSubstAlong S'.inputIndex F D a) :
    let Q := P.map φ.toRingHom
    let x : (FoamCat.leeStates (k := ℚ) ((P.map_teeVal φ).trans hLee)).obj
        ((FoamCat.reindex (noCuts Unit)).obj
          (saddleSource (P := Q) (k := ℚ) true Rdg.sign)) :=
      ⟨splitInputState Q (fun c => LeeFilling.evaluate F (fun _ => c)),
        splitInputState_mem Q Rdg.pigment_sq _⟩
    ∃ y : (FoamCat.leeStates (k := ℚ) ((P.map_teeVal φ).trans hLee)).obj
        ((FoamCat.reindex (noCuts Unit)).obj
          (saddleTarget (P := Q) (k := ℚ) true Rdg.sign)),
      Subtype.val y =
        splitOutputState Q (fun σ => LeeFilling.evaluate D (σ ∘ Rdg.chartsPkg.out.symm)) ∧
      M.generatedLeeCobordism φ hLee S' (Cx.chainClass₀ (singletonLabel x ≫ Rdg.srcIso.inv)) =
        Cx.chainClass₀ (singletonLabel y ≫ Rdg.dstIso.inv) :=
  Rdg.evaluate_graft_of_chain (.stepDisplacement Dcomp (.refl S')) hn positive hF v graft

/-- Along any `RoundedShellChain S S'`, the two shells `S` and `S'` induce the exact same linear
map `generatedLeeCobordism` on generated Lee link homology (F l.1294–1306). -/
theorem generatedLeeCobordism_eq_of_chain (Rdg : RoundedSplitMovieReading M φ hLee S)
    (chain : RoundedShellChain S S')
    {q' : ℤ} {n : G.Presentation source target q'} (hn : G.represents n S') :
    M.generatedLeeCobordism φ hLee S = M.generatedLeeCobordism φ hLee S' := by
  rw [M.generatedLeeCobordism_eq_evaluate φ hLee Rdg.represents,
    M.generatedLeeCobordism_eq_evaluate φ hLee hn]
  exact M.generatedLeeEvaluate_eq_of_isotopic φ hLee chain.toIsotopic Rdg.represents hn

/-- Cross-leaf specialization: evaluate `generatedLeeCobordism` on a graft into `S'` recognized
from `S` by pointwise rounded germ comparisons (F l.582–601, 1294–1306). -/
theorem evaluate_graft_of_roundedGerms (Rdg : RoundedSplitMovieReading M φ hLee S)
    (Gcomp : RoundedGermComparison S S')
    {q' : ℤ} {n : G.Presentation source target q'} (hn : G.represents n S')
    {F : BallFilling LeeFilling.Label source} {D : BallFilling LeeFilling.Label target}
    [ConnectedSpace F.surface.carrier] (positive : 0 < F.n) (hF : F.IsInUnitBall)
    (v : LeeFilling.Label source)
    {a : Fin D.n ≃ {j : Fin S'.filling.n // j ≠ S'.inputIndex} ⊕ Fin F.n}
    (graft : (S'.labelled v).IsSubstAlong S'.inputIndex F D a) :
    let Q := P.map φ.toRingHom
    let x : (FoamCat.leeStates (k := ℚ) ((P.map_teeVal φ).trans hLee)).obj
        ((FoamCat.reindex (noCuts Unit)).obj
          (saddleSource (P := Q) (k := ℚ) true Rdg.sign)) :=
      ⟨splitInputState Q (fun c => LeeFilling.evaluate F (fun _ => c)),
        splitInputState_mem Q Rdg.pigment_sq _⟩
    ∃ y : (FoamCat.leeStates (k := ℚ) ((P.map_teeVal φ).trans hLee)).obj
        ((FoamCat.reindex (noCuts Unit)).obj
          (saddleTarget (P := Q) (k := ℚ) true Rdg.sign)),
      Subtype.val y =
        splitOutputState Q (fun σ => LeeFilling.evaluate D (σ ∘ Rdg.chartsPkg.out.symm)) ∧
      M.generatedLeeCobordism φ hLee S' (Cx.chainClass₀ (singletonLabel x ≫ Rdg.srcIso.inv)) =
        Cx.chainClass₀ (singletonLabel y ≫ Rdg.dstIso.inv) :=
  Rdg.evaluate_graft_of_chain (.stepGerm Gcomp (.refl S')) hn positive hF v graft

/-- Every generated-Lee graft output class stays in homological degree `0` (F l.203–207,
1294–1306). -/
theorem evaluate_graft_mem_Hdeg (Rdg : RoundedSplitMovieReading M φ hLee S)
    {F : BallFilling LeeFilling.Label source} :
    let Q := P.map φ.toRingHom
    let x : (FoamCat.leeStates (k := ℚ) ((P.map_teeVal φ).trans hLee)).obj
        ((FoamCat.reindex (noCuts Unit)).obj
          (saddleSource (P := Q) (k := ℚ) true Rdg.sign)) :=
      ⟨splitInputState Q (fun c => LeeFilling.evaluate F (fun _ => c)),
        splitInputState_mem Q Rdg.pigment_sq _⟩
    M.generatedLeeCobordism φ hLee S (Cx.chainClass₀ (singletonLabel x ≫ Rdg.srcIso.inv)) ∈
      (generatedLeeComplex φ hLee (G.diagram target).diagram).Hdeg 0 0 :=
  M.generatedLeeCobordism_mem φ hLee S (Cx.chainClass₀_mem (singletonLabel _ ≫ Rdg.srcIso.inv))

end RoundedSplitMovieReading

end GeneratedLeeRoundedMovies

end LeeRoundedAssembly

/-! ### Section 4: Mixed Framed R3 Endpoints & Grouped Evaluation -/

section MixedR3Assembly

open ExoticS4.Movie.R3Placement
open ExoticS4.Gl2.Tangle.MovieTool.R3Input ExoticS4.Gl2.Tangle.MovieTool.R3Placement
open ExoticS4.Gl2.Tangle.ReidemeisterThree
open ExoticS4.Movie.ExceptionalQuadruple (Plane planarDet)

/-- A compatible crossing-sign triple `(p, q, r)` for a three-strand R3 move, ensuring that the
three sheets admit strictly ordered overpass depths (F l.1272–1283). -/
structure MixedR3SignTriple where
  /-- Sign of the `(1, 2)` crossing pair. -/
  p : Bool
  /-- Sign of the `(0, 2)` crossing pair. -/
  q : Bool
  /-- Sign of the `(0, 1)` crossing pair. -/
  r : Bool
  /-- Compatibility ensuring a strict linear order of the three sheet heights. -/
  compatible : Compatible p q r

namespace MixedR3SignTriple

/-- Any pair `(p, q)` with opposite outer signs `(p, q, !p)` forms a compatible mixed R3 triple
(F l.1272–1283). -/
def ofMixed (p q : Bool) : MixedR3SignTriple where
  p := p
  q := q
  r := !p
  compatible := mixedCompatible p q

/-- Either uniform sign triple `(b, b, b)` is compatible (F l.1272–1283). -/
def ofUniform (b : Bool) : MixedR3SignTriple where
  p := b
  q := b
  r := b
  compatible := by cases b <;> decide

/-- Mirror involution reversing all three crossing signs simultaneously (F l.1272–1283). -/
def mirror (T : MixedR3SignTriple) : MixedR3SignTriple where
  p := !T.p
  q := !T.q
  r := !T.r
  compatible := by
    rcases T with ⟨p, q, r, h⟩
    cases p <;> cases q <;> cases r <;> simp [Compatible] at h ⊢

/-- Applying the mirror involution twice recovers the original sign triple. -/
theorem mirror_mirror (T : MixedR3SignTriple) : T.mirror.mirror = T := by
  rcases T with ⟨p, q, r, h⟩
  simp [mirror]

/-- Canonical overpass depths of a compatible sign triple, normalized relative to sheet `0`
(F l.1272–1283). -/
def depths (T : MixedR3SignTriple) : Fin 3 → ℝ :=
  mixedDepth T.p T.q T.r

/-- Sheet zero always has normalized depth `0`. -/
theorem depths_zero (T : MixedR3SignTriple) : T.depths 0 = 0 := by
  simp [depths, mixedDepth]

/-- Compatible sign triples have strictly distinct sheet depths (F l.1272–1283). -/
theorem depths_injective (T : MixedR3SignTriple) : Function.Injective T.depths :=
  mixedDepth_injective T.p T.q T.r T.compatible

/-- The height signs of `T.depths` in pair order `(01, 02, 12)` equal `(T.r, T.q, T.p)`
(F l.1272–1283). -/
theorem depths_signs (T : MixedR3SignTriple) :
    heightSigns T.depths = (T.r, T.q, T.p) :=
  mixedDepth_signs T.p T.q T.r T.compatible

/-- Mirroring the sign triple negates every sheet depth (F l.1272–1283). -/
theorem depths_mirror (T : MixedR3SignTriple) : T.mirror.depths = fun i => -T.depths i :=
  mixedDepth_mirror T.p T.q T.r

/-- On uniform triples `(b, b, b)`, `depths` coincides identically with `R3Placement.depth b`
(F l.1272–1283). -/
theorem depths_uniform (b : Bool) : (ofUniform b).depths = R3Placement.depth b :=
  mixedDepth_uniform b

/-- Every normalized sheet depth lies within `[-2, 2]` (F l.1272–1283). -/
theorem abs_depths_le_two (T : MixedR3SignTriple) (i : Fin 3) : |T.depths i| ≤ 2 := by
  rcases T with ⟨p, q, r, h⟩
  cases p <;> cases q <;> cases r <;> simp [Compatible] at h
  all_goals fin_cases i <;> norm_num [depths, mixedDepth, Bool.toNat, Matrix.cons_val]

/-- The determinant-measured signs on the three physical pairs recover `(T.r, T.q, T.p)`
(F l.1272–1283). -/
theorem signAt_pairs_eq (T : MixedR3SignTriple) :
    (signAt T.depths (0, 1), signAt T.depths (0, 2), signAt T.depths (1, 2)) = (T.r, T.q, T.p) :=
  (signAt_pairs T.depths).trans T.depths_signs

/-- Mirroring reverses `rankAt` by swapping overpass and underpass at every distinct pair
(F l.1272–1283). -/
theorem rankAt_mirror_swap (T : MixedR3SignTriple) {a : Fin 3 × Fin 3} (ha : a.1 ≠ a.2) :
    rankAt T.mirror.depths a = (rankAt T.depths a).swap := by
  have hne : T.depths a.1 ≠ T.depths a.2 := fun h => ha (T.depths_injective h)
  rw [T.depths_mirror]
  unfold rankAt
  by_cases hlt : T.depths a.2 < T.depths a.1
  · have hnot : ¬ (-T.depths a.2 < -T.depths a.1) := by linarith
    simp [hlt, hnot]
  · have hgt : T.depths a.1 < T.depths a.2 := lt_of_le_of_ne (le_of_not_gt hlt) hne
    have hneg : -T.depths a.2 < -T.depths a.1 := by linarith
    simp [hlt, hneg]

/-- Mirroring negates `signAt` on every distinct pair of sheets (F l.1272–1283). -/
theorem signAt_mirror (T : MixedR3SignTriple) {a : Fin 3 × Fin 3} (ha : a.1 ≠ a.2) :
    signAt T.mirror.depths a = !signAt T.depths a := by
  rcases T with ⟨p, q, r, h⟩
  rcases a with ⟨i, j⟩
  cases p <;> cases q <;> cases r <;> simp [Compatible] at h
  all_goals fin_cases i <;> fin_cases j <;> try exact (ha rfl).elim
  all_goals norm_num [mirror, depths, mixedDepth, signAt, rankAt, tangent, planarDet,
    Bool.toNat, Matrix.cons_val]

/-- At every crossing in either braid word, the designated overpass has strictly greater depth
than the designated underpass (F l.1272–1283). -/
theorem rankAt_pairs_strict (T : MixedR3SignTriple) (left : Bool) (i : Fin 3) :
    T.depths (rankAt T.depths (pairs left i)).2 <
      T.depths (rankAt T.depths (pairs left i)).1 :=
  rankAt_pairs T.depths T.depths_injective left i

/-- At every crossing in either braid word, the designated overpass and underpass are distinct
sheets (F l.1272–1283). -/
theorem rankAt_pairs_ne (T : MixedR3SignTriple) (left : Bool) (i : Fin 3) :
    (rankAt T.depths (pairs left i)).1 ≠ (rankAt T.depths (pairs left i)).2 := fun heq =>
  (T.rankAt_pairs_strict left i).ne (congrArg T.depths heq.symm)

end MixedR3SignTriple

/-- A placed three-sheeted R3 height tube pairing a compatible sign triple with an
orientation-preserving planar chart `chart : R3Placement.Chart` (F l.1272–1283). -/
structure MixedR3HeightTubePackage where
  /-- The compatible crossing-sign triple determining the sheet depths. -/
  signs : MixedR3SignTriple
  /-- The orientation-preserving smooth placement chart in the diagram plane. -/
  chart : R3Placement.Chart

namespace MixedR3HeightTubePackage

/-- Construct a height tube package using the standard reference plane chart (F l.1272–1283). -/
def ofReference (signs : MixedR3SignTriple) : MixedR3HeightTubePackage where
  signs := signs
  chart := referenceChart

/-- Reflect the sheet depths while retaining the same planar placement chart (F l.1272–1283). -/
def mirror (H : MixedR3HeightTubePackage) : MixedR3HeightTubePackage where
  signs := H.signs.mirror
  chart := H.chart

/-- Reflecting a height tube package twice recovers the original package identically
(F l.1272–1283). -/
theorem mirror_mirror (H : MixedR3HeightTubePackage) : H.mirror.mirror = H := by
  rcases H with ⟨signs, chart⟩
  simp [mirror, MixedR3SignTriple.mirror_mirror]

/-- The three-sheeted transverse height tube in `Plane × ℝ` (F l.1272–1283). -/
def tube (H : MixedR3HeightTubePackage) (s y : ℝ) (i : Fin 3) (n : Plane) : Plane × ℝ :=
  heightTube H.signs.depths s y i n

/-- The lifted height tube is smooth in movie time, strand coordinate, and normal offset. -/
theorem tube_smooth (H : MixedR3HeightTubePackage) (i : Fin 3) :
    ContDiff ℝ ∞ (fun x : (ℝ × ℝ) × Plane => H.tube x.1.1 x.1.2 i x.2) :=
  heightTube_smooth H.signs.depths i

/-- The planar chart composed with the projected height tube is smooth (F l.1272–1283). -/
theorem chart_tube_proj_smooth (H : MixedR3HeightTubePackage) (i : Fin 3) :
    ContDiff ℝ ∞ (fun x : (ℝ × ℝ) × Plane => H.chart.plane (H.tube x.1.1 x.1.2 i x.2).1) :=
  H.chart.smooth.comp (contDiff_fst.comp (H.tube_smooth i))

/-- Outside the active collar `1 / 8 ≤ y ^ 2`, the height tube is independent of movie time `s`. -/
theorem tube_fixed_exterior (H : MixedR3HeightTubePackage) (s y : ℝ) (i : Fin 3) (n : Plane)
    (hy : 1 / 8 ≤ y ^ 2) : H.tube s y i n = H.tube 0 y i n :=
  heightTube_fixed H.signs.depths s y i n hy

/-- Distinct sheets of the lifted centre strands remain disjoint at all movie times `s`. -/
theorem tube_disjoint (H : MixedR3HeightTubePackage) (s y y' : ℝ) {i j : Fin 3} (hij : i ≠ j) :
    H.tube s y i (0, 0) ≠ H.tube s y' j (0, 0) :=
  heightTube_disjoint H.signs.depths H.signs.depths_injective s y y' hij

/-- The projected crossing heights are `y = s`, `y = 0`, and `y = -s` for all `|s| ≤ 1 / 8`. -/
theorem tube_crossings (H : MixedR3HeightTubePackage) (s y : ℝ) (hs : |s| ≤ 1 / 8) :
    ((H.tube s y 0 (0, 0)).1 = (H.tube s y 1 (0, 0)).1 ↔ y = s) ∧
    ((H.tube s y 0 (0, 0)).1 = (H.tube s y 2 (0, 0)).1 ↔ y = 0) ∧
    ((H.tube s y 1 (0, 0)).1 = (H.tube s y 2 (0, 0)).1 ↔ y = -s) :=
  heightTube_crossings H.signs.depths s y hs

/-- Mirroring the height tube reflects both the lift depth and the second normal coordinate. -/
theorem tube_mirror_eq (H : MixedR3HeightTubePackage) (s y : ℝ) (i : Fin 3) (n : Plane) :
    H.mirror.tube s y i (n.1, -n.2) =
      let lift := H.tube s y i n
      (lift.1, -lift.2) :=
  heightTube_mirror H.signs.p H.signs.q H.signs.r s y i n

/-- The orientation-preserving planar chart preserves the measured crossing sign at any crossing
inside `y ^ 2 < 1 / 16` (F l.1272–1283). -/
theorem chart_preserves_signAt (H : MixedR3HeightTubePackage) (a : Fin 3 × Fin 3)
    (s y : ℝ) (hy : y ^ 2 < 1 / 16)
    (meet : horizontal s y (rankAt H.signs.depths a).1 =
      horizontal s y (rankAt H.signs.depths a).2) :
    decide (0 < planarDet
        (deriv (fun v => H.chart.plane (horizontal s v (rankAt H.signs.depths a).1, v)) y)
        (deriv (fun v => H.chart.plane (horizontal s v (rankAt H.signs.depths a).2, v)) y)) =
      signAt H.signs.depths a :=
  signAt_planarChart H.signs.depths a H.chart.plane s y hy meet
    (H.chart.smooth.differentiable (by simp) _) (H.chart.positive _)

/-- At every active movie parameter `|s| ≤ 1 / 8`, the curved planar chart simultaneously reads
the exact signs `(T.r, T.q, T.p)` at the three physical crossing heights `y = s`, `y = 0`, and
`y = -s` (F l.1272–1283). -/
theorem chart_reads_all_three_signs (H : MixedR3HeightTubePackage) {s : ℝ} (hs : |s| ≤ 1 / 8) :
    decide (0 < planarDet
        (deriv (fun v => H.chart.plane (horizontal s v (rankAt H.signs.depths (0, 1)).1, v)) s)
        (deriv (fun v => H.chart.plane (horizontal s v (rankAt H.signs.depths (0, 1)).2, v)) s)) =
      H.signs.r ∧
    decide (0 < planarDet
        (deriv (fun v => H.chart.plane (horizontal s v (rankAt H.signs.depths (0, 2)).1, v)) 0)
        (deriv (fun v => H.chart.plane (horizontal s v (rankAt H.signs.depths (0, 2)).2, v)) 0)) =
      H.signs.q ∧
    decide (0 < planarDet
        (deriv (fun v =>
          H.chart.plane (horizontal s v (rankAt H.signs.depths (1, 2)).1, v)) (-s))
        (deriv (fun v =>
          H.chart.plane (horizontal s v (rankAt H.signs.depths (1, 2)).2, v)) (-s))) =
      H.signs.p := by
  have hs2 : s ^ 2 < 1 / 16 := by
    have h1 : s ^ 2 = |s| ^ 2 := (sq_abs s).symm
    nlinarith [abs_nonneg s]
  have hns2 : (-s) ^ 2 < 1 / 16 := by simpa only [neg_sq] using hs2
  have h02 : (0 : ℝ) ^ 2 < 1 / 16 := by norm_num
  have hmeet01 : horizontal s s 0 = horizontal s s 1 := by
    have hc := ((H.tube_crossings s s hs).1).mpr rfl
    simpa [tube, heightTube] using congrArg Prod.fst hc
  have hmeet02 : horizontal s 0 0 = horizontal s 0 2 := by
    have hc := ((H.tube_crossings s 0 hs).2.1).mpr rfl
    simpa [tube, heightTube] using congrArg Prod.fst hc
  have hmeet12 : horizontal s (-s) 1 = horizontal s (-s) 2 := by
    have hc := ((H.tube_crossings s (-s) hs).2.2).mpr rfl
    simpa [tube, heightTube] using congrArg Prod.fst hc
  have hrank_meet (a : Fin 3 × Fin 3) (y : ℝ)
      (hm : horizontal s y a.1 = horizontal s y a.2) :
      horizontal s y (rankAt H.signs.depths a).1 =
        horizontal s y (rankAt H.signs.depths a).2 := by
    unfold rankAt
    split
    · exact hm
    · exact hm.symm
  have hpairs := H.signs.signAt_pairs_eq
  refine ⟨?_, ?_, ?_⟩
  · exact (H.chart_preserves_signAt (0, 1) s s hs2 (hrank_meet (0, 1) s hmeet01)).trans
      (congrArg Prod.fst hpairs)
  · exact (H.chart_preserves_signAt (0, 2) s 0 h02 (hrank_meet (0, 2) 0 hmeet02)).trans
      (congrArg (fun x : Bool × Bool × Bool => x.2.1) hpairs)
  · exact (H.chart_preserves_signAt (1, 2) s (-s) hns2 (hrank_meet (1, 2) (-s) hmeet12)).trans
      (congrArg (fun x : Bool × Bool × Bool => x.2.2) hpairs)

end MixedR3HeightTubePackage

section MixedR3Evaluation

variable {R : Type} [CommRing R] {P : Pigments R} {k : Type}
  [CommRing k] [Algebra k R] [Invertible (2 : R)]

/-- Full framed endpoint and grouped evaluation package for a mixed-sign R3 move `(p, q, !p)` in a
chosen planar placement chart `place` (F l.1272–1283; ETW l.1473–1483). -/
structure MixedR3GroupedEvaluationPackage (P : Pigments R) (k : Type)
    [CommRing k] [Algebra k R] [Invertible (2 : R)] where
  /-- Outer left crossing sign `p` (with opposite third sign `!p`). -/
  p : Bool
  /-- Middle crossing sign `q`. -/
  q : Bool
  /-- Framing reference correction on the three physical components. -/
  reference : Fin 3 → ℤ
  /-- Orientation-preserving smooth placement chart in the diagram plane. -/
  place : R3Placement.Chart
  /-- Source smoothing for the oriented strip comparison. -/
  srcSmoothing : Smoothing
  /-- Target smoothing for the oriented strip comparison. -/
  tgtSmoothing : Smoothing

namespace MixedR3GroupedEvaluationPackage

variable (E : MixedR3GroupedEvaluationPackage P k)

/-- The underlying compatible mixed sign triple `(p, q, !p)`. -/
def signTriple : MixedR3SignTriple :=
  MixedR3SignTriple.ofMixed E.p E.q

/-- The underlying placed height tube package for `(p, q, !p)`. -/
def heightTubePackage : MixedR3HeightTubePackage where
  signs := E.signTriple
  chart := E.place

/-- The decorated endpoint diagram on either side (`left = true` or `left = false`). -/
def endpoint (left : Bool) : FramedDiagram P k (boundary (fun _ => true)) :=
  mixedFramed left E.p E.q (!E.p) E.reference

/-- Both mixed endpoints have exactly three crossing leaves. -/
theorem endpoint_crossing_count (left : Bool) :
    (E.endpoint left).diagram.crossings = 3 :=
  mixedWord_count left E.p E.q (!E.p)

/-- Every crossing leaf of either mixed endpoint carries the geometric sign read from `signAt`. -/
theorem endpoint_crossingSign (left : Bool) (i : Fin 3) :
    Movie.Diagram.crossingSign (E.endpoint left).diagram
        (i.cast (E.endpoint_crossing_count left).symm) =
      (bif signAt E.signTriple.depths (pairs left i) then .positive else .negative) :=
  mixedWord_crossingSign left E.p E.q (!E.p) (mixedCompatible E.p E.q) i

/-- All three physical components of both mixed endpoints have zero self-writhe. -/
theorem endpoint_selfWrithe_zero (left : Bool) (i : Fin 3) :
    (E.endpoint left).decoration.selfWrithe i = 0 :=
  mixedFramed_selfWrithe left E.p E.q (!E.p) (mixedCompatible E.p E.q) E.reference i

/-- Blackboard transport connecting the two sides of the mixed R3 move in direction `left`. -/
def transport (left : Bool) : BlackboardTransport (E.endpoint left) (E.endpoint (!left)) :=
  mixedFramedTransport left E.p E.q (!E.p) (mixedCompatible E.p E.q) E.reference

/-- The forward grouped template in `mixedGroupedTemplates` (from `left = true` to `false`). -/
def forwardTemplate :
    AdditionalTemplate (mixedGroupedTemplates (P := P) (k := k)) (boundary fun _ => true)
      .reidemeisterThree (E.endpoint true) (E.endpoint false) :=
  mixedGroupedTemplate E.p E.q true E.reference E.place E.srcSmoothing E.tgtSmoothing

/-- The backward grouped template in `mixedGroupedTemplates` (from `left = false` to `true`). -/
def backwardTemplate :
    AdditionalTemplate (mixedGroupedTemplates (P := P) (k := k)) (boundary fun _ => true)
      .reidemeisterThree (E.endpoint false) (E.endpoint true) :=
  mixedGroupedTemplate E.p E.q false E.reference E.place E.tgtSmoothing E.srcSmoothing

/-- The evaluated forward Gaussian chain map `(mixedPrimitive E.p E.q).hom`. -/
def forwardMap : (E.endpoint true).diagram.complex ⟶ (E.endpoint false).diagram.complex :=
  mixedGroupedMap E.forwardTemplate.model

/-- The evaluated backward Gaussian chain map `(mixedPrimitive E.p E.q).inv`. -/
def backwardMap : (E.endpoint false).diagram.complex ⟶ (E.endpoint true).diagram.complex :=
  mixedGroupedMap E.backwardTemplate.model

/-- The forward and backward evaluated mixed R3 chain maps form a chain homotopy equivalence
(F l.1272–1283; ETW l.1473–1483). -/
theorem forward_backward_homotopyEquiv :
    Cx.Homotopic (E.forwardMap ≫ E.backwardMap) (𝟙 _) ∧
    Cx.Homotopic (E.backwardMap ≫ E.forwardMap) (𝟙 _) :=
  ⟨(mixedPrimitive (P := P) (k := k) E.p E.q).hom_inv,
    (mixedPrimitive (P := P) (k := k) E.p E.q).inv_hom⟩

/-- The physical strip reading matches both the forward and backward oriented blocks of the
evaluated mixed grouped templates (F l.1272–1283; ETW l.1473–1483). -/
theorem primitive_entries_both_directions :
    entry E.place.plane.toEmbedding E.srcSmoothing E.tgtSmoothing =
      (forwardEntry E.forwardMap).val ∧
    entry E.place.plane.toEmbedding E.tgtSmoothing E.srcSmoothing =
      (backwardEntry E.backwardMap).val :=
  mixedGrouped_primitive E.place E.srcSmoothing E.tgtSmoothing E.p E.q E.reference

/-- Replacing the planar placement chart `E.place` by any other orientation-preserving chart
`place'` leaves both oriented strip entries invariant (F l.1272–1283). -/
theorem primitive_entries_chart_invariant (place' : R3Placement.Chart) :
    entry (R := R) E.place.plane.toEmbedding E.srcSmoothing E.tgtSmoothing =
      entry (R := R) place'.plane.toEmbedding E.srcSmoothing E.tgtSmoothing ∧
    entry (R := R) E.place.plane.toEmbedding E.tgtSmoothing E.srcSmoothing =
      entry (R := R) place'.plane.toEmbedding E.tgtSmoothing E.srcSmoothing := by
  have h1 := mixedGrouped_primitive (P := P) (k := k) E.place E.srcSmoothing E.tgtSmoothing
    E.p E.q E.reference
  have h2 := mixedGrouped_primitive (P := P) (k := k) place' E.srcSmoothing E.tgtSmoothing
    E.p E.q E.reference
  exact ⟨h1.1.trans h2.1.symm, h1.2.trans h2.2.symm⟩

/-- Both forward and backward evaluated mixed maps restrict to `ProductBlock`s on the oriented
vertex in every presented exterior `DiagramContext` and for all `Spectators` (F l.1272–1283). -/
theorem contextual_product_blocks {D : Type} (H : DiagramContext P k (Fin 3) D)
    (s : Spectators H) :
    ProductBlock
      ((H.map (X := leftSigned E.p E.q (!E.p)) (Y := rightSigned E.p E.q (!E.p)) E.forwardMap).f
        (vertex (X := leftSigned E.p E.q (!E.p)) H (leftOriented E.p E.q (!E.p)) s)
        (vertex (X := rightSigned E.p E.q (!E.p)) H (rightOriented E.p E.q (!E.p)) s)) ∧
    ProductBlock
      ((H.map (X := rightSigned E.p E.q (!E.p)) (Y := leftSigned E.p E.q (!E.p)) E.backwardMap).f
        (vertex (X := rightSigned E.p E.q (!E.p)) H (rightOriented E.p E.q (!E.p)) s)
        (vertex (X := leftSigned E.p E.q (!E.p)) H (leftOriented E.p E.q (!E.p)) s)) :=
  mixed_contextual_blocks E.p E.q H s

/-- Cross-leaf comparison between uniform (`R3GroupedEvaluation`) and mixed
(`R3MixedGroupedEvaluation`) oriented blocks on the same planar placement chart `E.place`: both
read the exact same physical strip entries `entry E.place.plane.toEmbedding` (F l.1272–1283). -/
theorem uniform_and_mixed_entries_agree (b : Bool) :
    (forwardEntry (P := P) (k := k) (p := b) (q := b) (r := b) (groupedMap
      (groupedTemplate (P := P) (k := k) b true E.reference E.place
        E.srcSmoothing E.tgtSmoothing).model)).val =
      (forwardEntry (P := P) (k := k) E.forwardMap).val ∧
    (backwardEntry (P := P) (k := k) (p := b) (q := b) (r := b) (groupedMap
      (groupedTemplate (P := P) (k := k) b false E.reference E.place
        E.tgtSmoothing E.srcSmoothing).model)).val =
      (backwardEntry (P := P) (k := k) E.backwardMap).val := by
  have hu := grouped_primitive (P := P) (k := k) E.place E.srcSmoothing E.tgtSmoothing b
    E.reference
  have hm := E.primitive_entries_both_directions
  exact ⟨hu.1.symm.trans hm.1, hu.2.symm.trans hm.2⟩

end MixedR3GroupedEvaluationPackage

end MixedR3Evaluation

end MixedR3Assembly

/-! ### Section 5: Corner Pasting, Reading-Ball Overlaps & Coupon Readings -/

section CornerOverlapCouponAssembly

section CornerPastingPackage

variable {W : Type}

/-- Reflexivity of `AgreeOn` for framed surface data on any open or arbitrary set (F l.709–713). -/
theorem agreeOn_refl (S : SurfaceData W) (U : Set W) : AgreeOn S S U :=
  fun _ _ => ⟨Iff.rfl, rfl⟩

/-- Symmetry of `AgreeOn` (F l.709–713). -/
theorem agreeOn_symm {S T : SurfaceData W} {U : Set W} (h : AgreeOn S T U) :
    AgreeOn T S U :=
  fun x hx => ⟨(h x hx).1.symm, (h x hx).2.symm⟩

/-- Transitivity of `AgreeOn` (F l.709–713). -/
theorem agreeOn_trans {S T R : SurfaceData W} {U : Set W}
    (hST : AgreeOn S T U) (hTR : AgreeOn T R U) : AgreeOn S R U :=
  fun x hx => ⟨(hST x hx).1.trans (hTR x hx).1, (hST x hx).2.trans (hTR x hx).2⟩

/-- Monotonicity of `AgreeOn` under shrinking the comparison domain (F l.709–713). -/
theorem agreeOn_mono {S T : SurfaceData W} {U V : Set W}
    (h : AgreeOn S T V) (hUV : U ⊆ V) : AgreeOn S T U :=
  fun x hx => h x (hUV hx)

variable [TopologicalSpace W] [ChartedSpace E4 W]

/-- Symmetry of `CollaredSheet.Compatible` (F l.709–713). -/
theorem collaredSheet_compatible_symm {hole : Set W} {P Q : CollaredSheet W hole}
    (hPQ : P.Compatible Q) : Q.Compatible P :=
  fun x hx => ⟨(hPQ x ⟨hx.2, hx.1⟩).1.symm, (hPQ x ⟨hx.2, hx.1⟩).2.symm⟩

/-- Pasting two compatible collared sheets is symmetric up to full `AgreeOn` throughout the union
of their domains (F l.709–713). -/
theorem collaredSheet_paste_comm_agreeOn {hole : Set W} (P Q : CollaredSheet W hole)
    (hPQ : P.Compatible Q) :
    AgreeOn (P.paste Q hPQ).surface (Q.paste P (collaredSheet_compatible_symm hPQ)).surface
      (P.domain ∪ Q.domain) := by
  intro x hx
  rcases hx with hp | hq
  · have h1 := pasteSurface_agree_left hPQ x hp
    have h2 := pasteSurface_agree_right (collaredSheet_compatible_symm hPQ) x hp
    exact ⟨h1.1.trans h2.1.symm, h1.2.trans h2.2.symm⟩
  · have h1 := pasteSurface_agree_right hPQ x hq
    have h2 := pasteSurface_agree_left (collaredSheet_compatible_symm hPQ) x hq
    exact ⟨h1.1.trans h2.1.symm, h1.2.trans h2.2.symm⟩

/-- Pasting a finite list of collared sheets that all agree with a common ambient surface `S` on
their respective domains yields a collared sheet agreeing with `S` throughout the union of all
domains in the list (F l.709–713). -/
theorem exists_list_paste_agreeOn {hole : Set W} {S : SurfaceData W}
    (L : List (CollaredSheet W hole))
    (hL : ∀ P ∈ L, AgreeOn P.surface S P.domain) (hne : L ≠ []) :
    ∃ Q : CollaredSheet W hole,
      Q.domain = ⋃ P ∈ L, P.domain ∧ AgreeOn Q.surface S Q.domain := by
  induction L with
  | nil => exact (hne rfl).elim
  | cons P rest ih =>
    cases rest with
    | nil =>
      refine ⟨P, ?_, hL P (by simp)⟩
      ext x
      simp
    | cons P' tail =>
      obtain ⟨R, hRdom, hRagree⟩ := ih (fun Q hQ => hL Q (by simp [hQ])) (by simp)
      have hP : AgreeOn P.surface S P.domain := hL P (by simp)
      have hcomp : P.Compatible R := P.compatible_of_agreeOn R hP hRagree
      refine ⟨P.paste R hcomp, ?_, P.paste_agreeOn R hP hRagree⟩
      change P.domain ∪ R.domain = _
      rw [hRdom]
      ext x
      simp

/-- Pairwise disjoint closed subsets inside open neighborhoods `O i` in a normal space can be
simultaneously thickened to pairwise disjoint open subsets `U i ⊆ O i` (a clean corollary of
`exists_open_cap_thickenings` with empty seams) (F l.709–713). -/
theorem exists_pairwise_disjoint_open_thickenings {Y ι : Type*} [TopologicalSpace Y]
    [NormalSpace Y] [Finite ι] (K O : ι → Set Y)
    (hK : ∀ i, IsClosed (K i)) (hO : ∀ i, IsOpen (O i))
    (hKO : ∀ i, K i ⊆ O i) (hdisj : Pairwise (Disjoint on K)) :
    ∃ U : ι → Set Y, (∀ i, IsOpen (U i) ∧ K i ⊆ U i ∧ U i ⊆ O i) ∧
      Pairwise (Disjoint on U) := by
  obtain ⟨U, hU, hUU⟩ := exists_open_cap_thickenings K O (fun _ _ => ∅) hK hO hKO
    (fun _ _ => isOpen_empty) (fun i j hij => (Set.disjoint_iff_inter_eq_empty.mp (hdisj hij)).le)
  exact ⟨U, hU, fun i j hij => Set.disjoint_iff_inter_eq_empty.mpr
    (subset_empty_iff.mp (hUU i j hij))⟩

/-- A finite cut-cap hierarchy on an actual filling `F` in a normal T2 smooth 4-manifold `W`:
closed cap regions `cap i` covering `W`, prescribed open seam neighborhoods `seam i j`, and ball
ownership avoiding every non-owner cap (F l.596–605, 698–713). -/
structure CutCapSystem [IsManifold (𝓡 4) ∞ W] [T2Space W] [NormalSpace W]
    {H : FramedLink → Type} {o : TauCeti.Manifold.Orientation (𝓡 4) W (Fin 4)}
    {c : SurfaceData W} (F : Filling H W o c) (ι : Type*) [Finite ι] where
  /-- Closed cap regions covering the ambient 4-manifold. -/
  cap : ι → Set W
  /-- Prescribed open seam neighborhoods confining pairwise overlaps. -/
  seam : ι → ι → Set W
  /-- Owner cap assigned to each input ball of `F`. -/
  owner : Fin F.n → ι
  /-- Closedness of each cap region. -/
  isClosed_cap : ∀ i, IsClosed (cap i)
  /-- Global coverage by the closed caps. -/
  cover : ⋃ i, cap i = univ
  /-- Openness of each seam neighborhood. -/
  isOpen_seam : ∀ i j, IsOpen (seam i j)
  /-- Pairwise cap intersections lie inside the prescribed open seams. -/
  face_subset_seam : ∀ i j, i ≠ j → cap i ∩ cap j ⊆ seam i j
  /-- Each closed input ball lies inside its owner cap. -/
  ball_subset_owner : ∀ b, (PastingBall.ofFilling F b).closedBall ⊆ cap (owner b)
  /-- Each non-owner cap is disjoint from every other input ball. -/
  nonowner_disjoint : ∀ i b, i ≠ owner b →
    Disjoint (cap i) (PastingBall.ofFilling F b).closedBall

namespace CutCapSystem

variable [IsManifold (𝓡 4) ∞ W] [T2Space W] [NormalSpace W]
  {H : FramedLink → Type} {o : TauCeti.Manifold.Orientation (𝓡 4) W (Fin 4)}
  {c : SurfaceData W} {F : Filling H W o c} {ι : Type*} [Finite ι]

/-- Construct compatible open collared extensions for a `CutCapSystem`, confining pairwise overlaps
to `C.seam`, keeping each ball collared inside its owner, and clearing all non-owner balls
(F l.700–713). -/
theorem exists_open_extensions (C : CutCapSystem F ι) :
    ∃ P : ι → CollaredSheet W (⋃ i, (PastingBall.ofFilling F i).openBall),
      (∀ i, C.cap i ⊆ (P i).domain ∧ (P i).surface = F.surface) ∧
      (⋃ i, (P i).domain = univ) ∧
      (∀ i j, (P i).Compatible (P j)) ∧
      (∀ i j, i ≠ j → (P i).domain ∩ (P j).domain ⊆ C.seam i j) ∧
      (∀ b, (PastingBall.ofFilling F b).closedBall ⊆ (P (C.owner b)).domain ∧
        (PastingBall.ofFilling F b).CollaredBy (P (C.owner b)).surface) ∧
      (∀ i b, i ≠ C.owner b →
        Disjoint (P i).domain (PastingBall.ofFilling F b).closedBall) ∧
      (∀ i j (h : (P i).Compatible (P j)),
        AgreeOn ((P i).paste (P j) h).surface F.surface ((P i).domain ∪ (P j).domain)) := by
  obtain ⟨P, hP, hcov, hcomp, hseam, hball, hclear⟩ :=
    exists_cut_cap_extensions F C.cap C.seam C.owner C.isClosed_cap C.cover C.isOpen_seam
      C.face_subset_seam C.ball_subset_owner C.nonowner_disjoint
  refine ⟨P, hP, hcov, hcomp, hseam, hball, hclear, fun i j h => ?_⟩
  have hi : AgreeOn (P i).surface F.surface (P i).domain := by
    rw [(hP i).2]
    exact agreeOn_refl F.surface _
  have hj : AgreeOn (P j).surface F.surface (P j).domain := by
    rw [(hP j).2]
    exact agreeOn_refl F.surface _
  exact (P i).paste_agreeOn (P j) hi hj

/-- For a three-cap `CutCapSystem F (Fin 3)`, construct open collar extensions realizing both
associative bracketings as isotopic fillings with prescribed tag enumerations (F l.709–713). -/
theorem exists_threeCap_reassociation {m n : ℕ} (C : CutCapSystem F (Fin 3))
    (e : Fin n ≃ Fin F.n) (e' : Fin m ≃ Fin F.n) :
    ∃ P : Fin 3 → CollaredSheet W (⋃ i, (PastingBall.ofFilling F i).openBall),
      (∀ i, C.cap i ⊆ (P i).domain) ∧
      (∀ i j, i ≠ j → (P i).domain ∩ (P j).domain ⊆ C.seam i j) ∧
      ∃ (h01 : (P 0).Compatible (P 1)) (h02 : (P 0).Compatible (P 2))
        (h12 : (P 1).Compatible (P 2)), ∃ L R : Filling H W o c,
        L.surface = (((P 0).paste (P 1) h01).paste (P 2)
          ((P 0).paste_compatible (P 1) (P 2) h01 h02 h12)).surface ∧
        R.surface = ((P 0).paste ((P 1).paste (P 2) h12)
          ((P 0).compatible_paste (P 1) (P 2) h01 h02 h12)).surface ∧
        (∃ hn : L.n = n, ∀ i, L.tag (Fin.cast hn.symm i) = F.tag (e i) ∧
          L.chart (Fin.cast hn.symm i) = F.chart (e i)) ∧
        (∃ hm : R.n = m, ∀ i, R.tag (Fin.cast hm.symm i) = F.tag (e' i) ∧
          R.chart (Fin.cast hm.symm i) = F.chart (e' i)) ∧ L.Isotopic R :=
  exists_threeCap_reassociation_of_cut F C.cap C.seam C.owner C.isClosed_cap C.cover
    C.isOpen_seam C.face_subset_seam C.ball_subset_owner C.nonowner_disjoint e e'

end CutCapSystem

end CornerPastingPackage

section ReadingBallOverlapTheory

variable {X : ClosedSmooth4} {o : X.Orientation}

/-- The reading interior `β '' ball 0 1` is always nonempty, containing `β 0` (F l.585–598). -/
theorem center_mem_readingInterior {Y : Type*} (β : E4 → Y) :
    β 0 ∈ readingInterior β :=
  ⟨0, mem_ball_self zero_lt_one, rfl⟩

/-- `ReadingBallInside β γ` implies strict inclusion of reading interiors
`readingInterior β ⊆ readingInterior γ` (F l.589–598). -/
theorem readingInterior_subset_of_inside {Y : Type*} {β γ : E4 → Y}
    (h : ReadingBallInside β γ) : readingInterior β ⊆ readingInterior γ :=
  (Set.image_mono ball_subset_closedBall).trans h

/-- `ReadingBallInside` is transitive across nested reading balls (F l.589–598). -/
theorem readingBallInside_trans {Y : Type*} {α β γ : E4 → Y}
    (h₁ : ReadingBallInside α β) (h₂ : ReadingBallInside β γ) :
    ReadingBallInside α γ :=
  h₁.trans (readingInterior_subset_of_inside h₂)

/-- Positive orthogonal reframing preserves `readingInterior` identically (F l.596–598). -/
theorem readingInterior_reframe {Y : Type*} (β : E4 → Y) (R : E4 ≃ₗᵢ[ℝ] E4) :
    readingInterior (β ∘ R) = readingInterior β := by
  simp only [readingInterior, Set.image_comp, R.image_ball, map_zero]

/-- Positive orthogonal reframing preserves `ReadingBallInside` on both sides (F l.596–598). -/
theorem readingBallInside_reframe_iff {Y : Type*} (β γ : E4 → Y) (R₁ R₂ : E4 ≃ₗᵢ[ℝ] E4) :
    ReadingBallInside (β ∘ R₁) (γ ∘ R₂) ↔ ReadingBallInside β γ := by
  simp only [ReadingBallInside, readingInterior_reframe, Set.image_comp,
    R₁.image_closedBall, map_zero]

/-- For every point `x` in an open set `U ⊆ X`, there exists a nested pair of oriented reading
balls `ReadingBallInside β₁ β₂` with `x ∈ readingInterior β₁` and `range β₂ ⊆ U` (F l.589–598). -/
theorem exists_nested_readingBalls_within (o : X.Orientation) {U : Set X} (hU : IsOpen U)
    {x : X} (hx : x ∈ U) :
    ∃ β₁ β₂ : E4 → X, IsBallChart o β₁ ∧ IsBallChart o β₂ ∧
      x ∈ readingInterior β₁ ∧ ReadingBallInside β₁ β₂ ∧ range β₂ ⊆ U := by
  obtain ⟨β₂, hβ₂, hx₂, hsub₂⟩ := exists_readingBall_within o hU hx
  obtain ⟨β₁, hβ₁, hx₁, hsub₁⟩ := exists_readingBall_within o (isOpen_readingInterior hβ₂) hx₂
  exact ⟨β₁, β₂, hβ₁, hβ₂, hx₁, (image_subset_range β₁ _).trans hsub₁, hsub₂⟩

/-- Every compact subset `K` of an open set `U ⊆ X` is covered by finitely many oriented reading
ball interiors whose full ranges stay inside `U` (F l.585–598). -/
theorem exists_finite_readingBall_cover_of_compact (o : X.Orientation) {K U : Set X}
    (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ (n : ℕ) (β : Fin n → E4 → X),
      (∀ i, IsBallChart o (β i)) ∧
      (∀ i, range (β i) ⊆ U) ∧
      K ⊆ ⋃ i, readingInterior (β i) := by
  classical
  have hpt (x : K) : ∃ f : E4 → X, IsBallChart o f ∧ x.val ∈ readingInterior f ∧ range f ⊆ U :=
    exists_readingBall_within o hU (hKU x.property)
  choose f hf hmem hsub using hpt
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover (fun x : K => readingInterior (f x))
    (fun x => isOpen_readingInterior (hf x)) (fun x hx => mem_iUnion.mpr ⟨⟨x, hx⟩, hmem ⟨x, hx⟩⟩)
  let idx := (Fintype.equivFin (↥s)).symm
  refine ⟨_, fun i => f (idx i).val, fun i => hf _, fun i => hsub _, ?_⟩
  intro x hx
  obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.mp (hs hx)
  exact mem_iUnion.mpr ⟨idx.symm ⟨y, hy⟩, by simpa only [Equiv.apply_symm_apply] using hxy⟩

/-- On the standard four-sphere `S4`, there exist two oriented reading balls whose interiors cover
`S4` with no common oriented enlargement, yet they are still connected by a finite zigzag of
padded `ReadingBallInside` restrictions (unifying the two core theorems of `ReadingBallOverlap`)
(F l.585–601). -/
theorem sphere_readingBalls_no_enlargement_yet_connected
    (o : TauCeti.Manifold.Orientation (𝓡 4) S4 (Fin 4)) :
    ∃ β γ : {f : E4 → S4 // IsBallChart o f},
      readingInterior β.val ∪ readingInterior γ.val = univ ∧
      (¬ ∃ δ, IsBallChart o δ ∧ ReadingBallInside β.val δ ∧ ReadingBallInside γ.val δ) ∧
      EqvGen (fun a b : {f : E4 → S4 // IsBallChart o f} =>
        ReadingBallInside a.val b.val) β γ := by
  obtain ⟨β, γ, hβ, hγ, hcov, hno⟩ := exists_readingBalls_without_common_enlargement o
  exact ⟨⟨β, hβ⟩, ⟨γ, hγ⟩, hcov, hno,
    readingBalls_connected_by_restriction (X := standardS4) (o := o) ⟨β, hβ⟩ ⟨γ, hγ⟩⟩

/-- On `S4`, any compact proper subset `K ≠ univ` fits inside the reading interior of some
oriented ball chart, and conversely (F l.585–601). -/
theorem sphere_compact_subset_readingInterior_iff
    (o : TauCeti.Manifold.Orientation (𝓡 4) S4 (Fin 4)) {K : Set S4} (hK : IsCompact K) :
    (∃ β : E4 → S4, IsBallChart o β ∧ K ⊆ readingInterior β) ↔ K ≠ univ :=
  (exists_readingBall_sphere_iff o hK).trans (ne_univ_iff_exists_notMem K).symm

end ReadingBallOverlapTheory

section CouponAndPlacedCollarUnification

variable {X : ClosedSmooth4} {H : FramedLink → Type} {o : X.Orientation}
  {c : SurfaceData X}

/-- At time `0`, `placedFilling F Φ 0` agrees pointwise on carrier and defining function with `F`
and carries identical input ball charts and tags (F l.585–598). -/
theorem placedFilling_zero_agrees (F : Filling H X o c) (Φ : Diffeotopy (𝓡 4) ∞ X) :
    AgreeOn (placedFilling F Φ 0).surface F.surface univ ∧
      (∀ i : Fin F.n, (placedFilling F Φ 0).chart i = F.chart i ∧
        (placedFilling F Φ 0).tag i = F.tag i) := by
  have h0 : Φ.timeSlice 0 = Diffeomorph.refl (𝓡 4) X ∞ := Φ.timeSlice_zero
  constructor
  · intro x _
    change (x ∈ (Φ.timeSlice 0).toEquiv '' F.surface.carrier ↔ x ∈ F.surface.carrier) ∧
      F.surface.f ((Φ.timeSlice 0).toEquiv.symm x) = F.surface.f x
    rw [h0]
    simp
  · intro i
    refine ⟨?_, placedFilling_tag F Φ 0 i⟩
    change (Φ.timeSlice 0) ∘ F.chart i = F.chart i
    rw [h0]
    rfl

/-- At any time `t`, the input balls of `placedFilling F Φ t` are transported by `Φ.timeSlice t`
and keep their exact dependent tags (F l.585–598). -/
theorem placedFilling_closedBall_eq (F : Filling H X o c) (Φ : Diffeotopy (𝓡 4) ∞ X)
    (t : unitInterval) (i : Fin F.n) :
    (PastingBall.ofFilling (placedFilling F Φ t) i).closedBall =
      (Φ.timeSlice t) '' (PastingBall.ofFilling F i).closedBall := by
  change ((Φ.timeSlice t) ∘ F.chart i) '' closedBall (0 : E4) 1 = _
  rw [Set.image_comp]
  rfl

/-- If a diffeotopy `Φ` fixes the complement of an open region `U` containing the reading exterior
and `closure b.collars` and all product-patch tubes are disjoint from `U`, then `placedFilling`
at `t = 1` simultaneously preserves `b.HasProductCollars` AND induces `RelativeBallIsotopic`
(cross-leaf unification of `CouponReading`, `ReadingBallOverlap`, and `PlacedCollars`)
(F l.587–598). -/
theorem placedFilling_preserves_productCollars_and_isotopic
    {S : Syntax.{0, v} (Filling H X o c)} (b : BallReadingContext S)
    {F : Filling H X o c} (hF : b.HasProductCollars F)
    (Φ : Diffeotopy (𝓡 4) ∞ X) {U : Set X}
    (hU_in : U ⊆ readingInterior b.chart.val)
    (hFix : ∀ t, ∀ x ∉ U, Φ (t, x) = x)
    (hC : Disjoint (closure (b.collars : Set X)) U)
    (hP : ∀ P ∈ b.productPatches, Disjoint (b.chart.val '' (P.tube : Set E4)) U) :
    b.HasProductCollars (placedFilling F Φ 1) ∧
      RelativeBallIsotopic b.chart.val b.collars F (placedFilling F Φ 1) := by
  have hfin : ∀ x ∉ U, Φ.final x = x := fun x hx => (Φ.final_apply x).trans (hFix 1 x hx)
  have hprod : b.HasProductCollars (placedFilling F Φ 1) := by
    rw [placedFilling_final]
    exact b.hasProductCollars_move_of_fixed hF Φ hfin hC hP
  have hiso : RelativeBallIsotopic b.chart.val b.collars F (placedFilling F Φ 1) :=
    relativeBallIsotopic_placedFilling F Φ
      (fun t x hx => hFix t x (fun hxU => hx (hU_in hxU)))
      (fun t x hx => hFix t x (Set.disjoint_left.mp hC (subset_closure hx)))
  exact ⟨hprod, hiso⟩

/-- Cross-leaf unification of `CornerPasting`, `CouponReading`, and `PlacedCollars`: given a
filling `F` whose closed input balls lie in a connected open region `U` whose continuous height
image covers `Ioo lo hi`, construct strictly separated coupon height windows `a i < b i < a j`, a
compactly supported motion `Φ` inside `U`, uniform radial product-collar intervals `J i` around `1`
remaining inside `U` at all times `t`, and a `CouponAssembly` of `placedFilling F Φ 1` whose
reassembled filling recovers the exact surface of `placedFilling F Φ 1` (F l.583–598, 698–713). -/
theorem exists_coupon_interval_placement_with_placedCollars (F : Filling H X o c)
    {U : Set X} (hU : IsOpen U) (hconn : IsPreconnected U)
    (hballs : ∀ i, (PastingBall.ofFilling F i).closedBall ⊆ U)
    {height : X → ℝ} (hh : Continuous height) {lo hi : ℝ} (hlt : lo < hi)
    (hspan : Ioo lo hi ⊆ height '' U) :
    ∃ (a b : Fin F.n → ℝ) (Φ : Diffeotopy (𝓡 4) ∞ X) (K : Set X) (J : Fin F.n → Set ℝ),
      (∀ i j, i < j → b i < a j) ∧
      (∀ i, lo < a i ∧ a i < b i ∧ b i < hi) ∧
      IsCompact K ∧ K ⊆ U ∧ (∀ t x, x ∉ K → Φ (t, x) = x) ∧
      (∀ i, IsOpen (J i) ∧ (1 : ℝ) ∈ J i ∧
        ∀ (t : unitInterval) (u : RadialCollar.Sphere) (s : ℝ), s ∈ J i →
          RadialCollar.chart ((placedFilling F Φ t).chart i) (u, s) ∈ U ∧
          RadialCollar.ProductCondition (placedFilling F Φ t).surface
            ((placedFilling F Φ t).chart i) (F.link i) (u, s)) ∧
      ∃ hwin : ∀ i : Fin F.n,
          (PastingBall.ofFilling (placedFilling F Φ 1) i).closedBall ⊆
            height ⁻¹' Ioo (a i) (b i),
        ((CouponAssembly.ofFilling (placedFilling F Φ 1) hh a b hwin).toFilling
          (Equiv.refl _)).surface = (placedFilling F Φ 1).surface := by
  obtain ⟨a, b, Φ, K, hord, hends, hK, hKU, hfix, hwin⟩ :=
    exists_motion_inputs_in_height_interval F hU hconn hballs hh hlt hspan
  have hFixU : ∀ t, ∀ x ∉ U, Φ (t, x) = x := fun t x hx => hfix t x (fun h => hx (hKU h))
  have hSphere (i : Fin F.n) (u : RadialCollar.Sphere) :
      RadialCollar.chart (F.chart i) (u, 1) ∈ U := by
    apply hballs i
    refine ⟨u.val, sphere_subset_closedBall u.property, ?_⟩
    simp [RadialCollar.chart, polar_apply, PastingBall.ofFilling]
  have hcollars (i : Fin F.n) := exists_placed_productCollar_in F Φ i hU (hSphere i) hFixU
  choose J hJopen hJ1 hJprop using hcollars
  have hwin' : ∀ i : Fin F.n,
      (PastingBall.ofFilling (placedFilling F Φ 1) i).closedBall ⊆ height ⁻¹' Ioo (a i) (b i) := by
    intro i x hx
    apply hwin i
    rcases hx with ⟨y, hy, rfl⟩
    exact ⟨y, hy, (Φ.final_apply _).trans (Φ.timeSlice_apply 1 _).symm⟩
  refine ⟨a, b, Φ, K, J, hord, hends, hK, hKU, hfix,
    fun i => ⟨hJopen i, hJ1 i, hJprop i⟩, hwin',
    CouponAssembly.ofFilling_surface (placedFilling F Φ 1) hh a b hwin'⟩

/-- Cross-leaf unification of `CouponReading`, `ReadingBallOverlap`, `ReadingProductCollars`, and
`PlacedCollars`: when the connected coupon-placement region `U` sits inside `readingInterior
b.chart.val` and avoids `closure b.collars` and all `b.productPatches` tubes, separating all
coupons into disjoint height windows preserves `b.HasProductCollars` on BOTH `placedFilling F Φ 1`
AND its reassembled `CouponAssembly`, and certifies `RelativeBallIsotopic` (F l.583–598,
698–713). -/
theorem exists_coupon_placement_preserving_designB
    {S : Syntax.{0, v} (Filling H X o c)} (b : BallReadingContext S)
    {F : Filling H X o c} (hF : b.HasProductCollars F)
    {U : Set X} (hU : IsOpen U) (hconn : IsPreconnected U)
    (hU_in : U ⊆ readingInterior b.chart.val)
    (hballs : ∀ i, (PastingBall.ofFilling F i).closedBall ⊆ U)
    (hC : Disjoint (closure (b.collars : Set X)) U)
    (hP : ∀ P ∈ b.productPatches, Disjoint (b.chart.val '' (P.tube : Set E4)) U)
    {height : X → ℝ} (hh : Continuous height) {lo hi : ℝ} (hlt : lo < hi)
    (hspan : Ioo lo hi ⊆ height '' U) :
    ∃ (a b' : Fin F.n → ℝ) (Φ : Diffeotopy (𝓡 4) ∞ X),
      (∀ i j, i < j → b' i < a j) ∧
      b.HasProductCollars (placedFilling F Φ 1) ∧
      RelativeBallIsotopic b.chart.val b.collars F (placedFilling F Φ 1) ∧
      ∃ hwin : ∀ i : Fin F.n,
          (PastingBall.ofFilling (placedFilling F Φ 1) i).closedBall ⊆
            height ⁻¹' Ioo (a i) (b' i),
        b.HasProductCollars
          ((CouponAssembly.ofFilling (placedFilling F Φ 1) hh a b' hwin).toFilling
            (Equiv.refl _)) := by
  obtain ⟨a, b', Φ, K, _, hord, _, _, hKU, hfix, _, hwin, _⟩ :=
    exists_coupon_interval_placement_with_placedCollars F hU hconn hballs hh hlt hspan
  have hFixU : ∀ t, ∀ x ∉ U, Φ (t, x) = x := fun t x hx => hfix t x (fun h => hx (hKU h))
  obtain ⟨hprod, hiso⟩ :=
    placedFilling_preserves_productCollars_and_isotopic b hF Φ hU_in hFixU hC hP
  exact ⟨a, b', Φ, hord, hprod, hiso, hwin,
    CouponAssembly.ofFilling_hasProductCollars b hprod hh a b' hwin⟩

end CouponAndPlacedCollarUnification

end CornerOverlapCouponAssembly

/-! ### Section 6: Product Collars, Protected Profiles & Relative Ordinary Normalization -/

section ProductCollarProfileNormalization

variable {X : ClosedSmooth4}

section StillProfilesAndProductPatches

/-- If two surfaces agree on an open set containing the spatial slice at height `h`, their
`stillProfile`s agree pointwise on that slice (F l.589–598). -/
theorem stillProfile_agreeOn {β : E4 → X} {S₁ S₂ : SurfaceData X} {V : Set X} {h : ℝ}
    (hagree : AgreeOn S₁ S₂ V) {W : Set FlagProjectionSpace}
    (hW : ∀ y ∈ W, β (BallProductPatch.slabPoint (h, y)) ∈ V) :
    AgreeOn (BallProductPatch.stillProfile β S₁ h)
      (BallProductPatch.stillProfile β S₂ h) W :=
  fun y hy => hagree _ (hW y hy)

/-- If a diffeotopy `Φ` fixes a neighborhood of a slice at height `h`, then `stillProfile` of
`placedFilling F Φ 1` coincides with `stillProfile` of `F` on that slice (cross-leaf bridge
between `ReadingProductCollars` and `PlacedCollars`) (F l.589–598). -/
theorem stillProfile_placedFilling_eq {H : FramedLink → Type} {o : X.Orientation}
    {c : SurfaceData X} (F : Filling H X o c) (Φ : Diffeotopy (𝓡 4) ∞ X)
    {β : E4 → X} {h : ℝ} {W : Set FlagProjectionSpace}
    (hfix : ∀ y ∈ W, Φ.final (β (BallProductPatch.slabPoint (h, y))) =
      β (BallProductPatch.slabPoint (h, y))) :
    AgreeOn (BallProductPatch.stillProfile β (placedFilling F Φ 1).surface h)
      (BallProductPatch.stillProfile β F.surface h) W := by
  intro y hy
  rw [placedFilling_final]
  exact move_agrees_at_fixed_point F Φ (hfix y hy)

/-- Cross-leaf retraction-to-patch lemma: if a ball-free germ of an actual filling contact is
aligned with a framed collar retraction `ρ`, then an explicit `BallProductPatch` agrees with `F`
around `z` and shares the eventual spatial germ of `stillProfile` (F l.589–598, 692–701). -/
theorem exists_productPatch_of_collar_retraction {H : FramedLink → Type} {o : X.Orientation}
    {c : SurfaceData X} (F : Filling H X o c) {β : E4 → X} {z : E4}
    (hβ : ContinuousAt β z) (hF : β z ∈ F.surface.carrier)
    (hclear : ∀ᶠ w in 𝓝 z, β w ∉ ⋃ i, F.chart i '' ball (0 : E4) 1)
    {W : Set X} {ρ : X → X} (hframe : EqOn (F.surface.f ∘ ρ) F.surface.f W)
    (halign : ∀ᶠ w in 𝓝 z, ∀ᶠ t in 𝓝 (w 2),
      let path := β (BallProductPatch.slabPoint (t, ballSpatialCoordinates w))
      path ∈ W ∧ ρ path = ρ (β w)) :
    ∃ P : BallProductPatch, z ∈ P.tube ∧ P.Agrees β F.surface ∧
      P.profile.f =ᶠ[𝓝 (ballSpatialCoordinates z)]
        (BallProductPatch.stillProfile β F.surface (z 2)).f := by
  have hvert : ∀ᶠ w in 𝓝 z,
      HasDerivAt (fun t => F.surface.f (β (BallProductPatch.slabPoint
        (t, ballSpatialCoordinates w)))) 0 (w 2) :=
    halign.mono fun _ hw => BallProductPatch.vertical_deriv_of_retraction hframe hw
  obtain ⟨P, hzP, hP⟩ := BallProductPatch.exists_agrees_on_filling F hβ hF hclear hvert
  exact ⟨P, hzP, hP, BallProductPatch.eventuallyEq_stillProfile hP hzP⟩

/-- Install a finite system of product patches into a `BallReadingContext` directly from local
vertical derivatives, ball clearance, and ordinary actual stills (unifying the finite-cover and
ordinary-still transfer theorems of `ReadingProductCollars`) (F l.589–598, 692–701). -/
theorem exists_context_of_vertical_deriv_and_stills {H : FramedLink → Type} {o : X.Orientation}
    {c : SurfaceData X} {S : Syntax.{0, v} (Filling H X o c)}
    (b : BallReadingContext S) (F : Filling H X o c)
    (hOrdStills : OrdinaryProtectedProfiles (b.actualProtectedProfiles F))
    (hlocal : ∀ z ∈ closedBall (0 : E4) 1, b.chart.val z ∈ closure (b.collars : Set X) →
      b.chart.val z ∈ F.surface.carrier →
      (∀ᶠ w in 𝓝 z, b.chart.val w ∉ ⋃ i, F.chart i '' ball (0 : E4) 1) ∧
        (∀ᶠ w in 𝓝 z, HasDerivAt (fun t => F.surface.f
          (b.chart.val (BallProductPatch.slabPoint (t, ballSpatialCoordinates w)))) 0 (w 2))) :
    ∃ (patches : Finset BallProductPatch)
      (hOrd : OrdinaryProtectedProfiles (protectedProfilePoints
        (closedBall 0 1 ∩ b.chart.val ⁻¹' closure (b.collars : Set X)) patches)),
      let B : BallReadingContext S := { b with productPatches := patches, ordinaryProfiles := hOrd }
      B.HasProductCollars F := by
  obtain ⟨patches, hAgree, hCover⟩ :=
    b.exists_finite_protectedPatches_of_vertical_deriv F hlocal
  have hAgreeSet : ∀ P ∈ (patches : Set BallProductPatch), P.Agrees b.chart.val F.surface :=
    fun P hP => hAgree P hP
  exact ⟨patches, b.ordinaryProfiles_of_actual_stills F hAgreeSet hOrdStills, hCover, hAgreeSet⟩

/-- End-to-end retraction-to-context installation: if every protected contact of `F` in
`b.chart` is locally ball-free and aligned with a local framed collar retraction, and the actual
protected stills satisfy `OrdinaryProtectedProfiles`, then a finite system of product patches can
be installed into `b` yielding `HasProductCollars F` and `OrdinaryProtectedProfiles`
(F l.589–598, 692–701). -/
theorem exists_context_of_collar_retractions_and_stills {H : FramedLink → Type}
    {o : X.Orientation} {c : SurfaceData X} {S : Syntax.{0, v} (Filling H X o c)}
    (b : BallReadingContext S) (F : Filling H X o c)
    (hOrdStills : OrdinaryProtectedProfiles (b.actualProtectedProfiles F))
    (hlocal : ∀ z ∈ closedBall (0 : E4) 1, b.chart.val z ∈ closure (b.collars : Set X) →
      b.chart.val z ∈ F.surface.carrier →
      (∀ᶠ w in 𝓝 z, b.chart.val w ∉ ⋃ i, F.chart i '' ball (0 : E4) 1) ∧
        ∃ (W : Set X) (ρ : X → X), EqOn (F.surface.f ∘ ρ) F.surface.f W ∧
          ∀ᶠ w in 𝓝 z, ∀ᶠ t in 𝓝 (w 2),
            let path := b.chart.val (BallProductPatch.slabPoint (t, ballSpatialCoordinates w))
            path ∈ W ∧ ρ path = ρ (b.chart.val w)) :
    ∃ (patches : Finset BallProductPatch)
      (hOrd : OrdinaryProtectedProfiles (protectedProfilePoints
        (closedBall 0 1 ∩ b.chart.val ⁻¹' closure (b.collars : Set X)) patches)),
      let B : BallReadingContext S := { b with productPatches := patches, ordinaryProfiles := hOrd }
      B.HasProductCollars F := by
  refine exists_context_of_vertical_deriv_and_stills b F hOrdStills fun z hz hc hF => ?_
  obtain ⟨hclear, W, ρ, hframe, halign⟩ := hlocal z hz hc hF
  exact ⟨hclear, halign.mono fun _ hw => BallProductPatch.vertical_deriv_of_retraction hframe hw⟩

end StillProfilesAndProductPatches

section ProtectedProfileBridge

/-- Package a protected multisheet configuration in `FlagAmbientSpace` over an ordinary protected
profile set `C`, recording the anchor strand reading and every protected companion strand reading
(F l.589–601; S8 l.140–144). -/
structure ProtectedMultisheetReading (C : Set ProtectedProfilePoint) (k : ℕ) where
  /-- Smooth parametrized sheet family `e 0, ..., e k`. -/
  sheet : Fin (k + 1) → ℝ × FlagSourcePlane → FlagAmbientSpace
  /-- Smoothness of every sheet embedding. -/
  smooth : ∀ j, ContDiff ℝ ∞ (sheet j)
  /-- Evaluation point `(s, x₀, ..., xₖ)` of the multisheet configuration. -/
  evalPt : ℝ × (Fin (k + 1) → FlagSourcePlane)
  /-- Distinctness of the physical ambient points across all `k + 1` sheets. -/
  distinct : Function.Injective (fun j => sheet j (evalPt.1, evalPt.2 j))
  /-- Common projected position and height across all sheets (vanishing multisheet difference). -/
  common_proj :
    multisheetDifference (ContinuousLinearMap.fst ℝ FlagProjectionSpace ℝ) sheet 0 evalPt = 0
  /-- Predicate selecting which non-anchor sheets are protected. -/
  isProtected : Fin k → Prop
  /-- Strand reading of the anchor sheet `0`. -/
  anchor : ProtectedStrandReading C (fun x => sheet 0 (evalPt.1, x)) (evalPt.2 0)
  /-- Strand readings of all protected companion sheets `i.succ`. -/
  others : ∀ i, isProtected i →
    ProtectedStrandReading C (fun x => sheet i.succ (evalPt.1, x)) (evalPt.2 i.succ)

namespace ProtectedMultisheetReading

variable {C : Set ProtectedProfilePoint} {k : ℕ} (R : ProtectedMultisheetReading C k)

/-- The anchor strand's velocity lies in its normal kernel and has non-vanishing planar projection
whenever `C` satisfies `OrdinaryProtectedProfiles` (F l.589–598). -/
theorem anchor_velocity_properties (hC : OrdinaryProtectedProfiles C) :
    R.anchor.contact.normal R.anchor.velocity = 0 ∧
      (R.anchor.velocity.1, R.anchor.velocity.2.1) ≠ ((0, 0) : FlagSourcePlane) :=
  ⟨R.anchor.normal_velocity hC, R.anchor.planar_velocity_ne hC⟩

/-- Every protected companion strand is physically distinct from the anchor, shares its projected
point and height, has velocity in its normal kernel, and has immersive planar projection
(F l.589–598). -/
theorem companion_properties (hC : OrdinaryProtectedProfiles C) {i : Fin k}
    (hi : R.isProtected i) :
    R.anchor.contact.point ≠ (R.others i hi).contact.point ∧
      (R.others i hi).contact.normal (R.others i hi).velocity = 0 ∧
      ((R.others i hi).velocity.1, (R.others i hi).velocity.2.1) ≠ ((0, 0) : FlagSourcePlane) := by
  have hdiff : R.anchor.contact.point ≠ (R.others i hi).contact.point := fun h =>
    Fin.succ_ne_zero i (R.distinct ((R.others i hi).at_center.trans
      ((congrArg ballFlagCoordinates h.symm).trans R.anchor.at_center.symm)))
  exact ⟨hdiff, (R.others i hi).normal_velocity hC, (R.others i hi).planar_velocity_ne hC⟩

/-- Supply the surjective GM.3 protected rank rows of `multisheetDifference` directly from
`OrdinaryProtectedProfiles C` (F l.589–601; S8 l.140–144). -/
theorem exists_protectedRows (hC : OrdinaryProtectedProfiles C)
    (w : Fin k → FlagProjectionSpace) :
    ∃ v : ℝ × (Fin (k + 1) → FlagSourcePlane), ∀ i, R.isProtected i →
      fderiv ℝ (multisheetDifference (ContinuousLinearMap.fst ℝ FlagProjectionSpace ℝ)
          R.sheet 0) R.evalPt v i = w i :=
  protectedRows_of_ordinaryProfiles hC R.smooth R.evalPt R.distinct R.common_proj
    R.anchor R.others w

/-- Cross-leaf unification of `ReadingProductCollars` and `ProtectedProfileReading`: given a
`BallReadingContext` whose actual protected stills satisfy `OrdinaryProtectedProfiles` and any
system of agreeing product patches, every `ProtectedMultisheetReading` on those patches inherits
surjective GM.3 protected rank rows (F l.589–601). -/
theorem exists_protectedRows_of_actual_stills {H : FramedLink → Type} {o : X.Orientation}
    {c : SurfaceData X} {S : Syntax.{0, v} (Filling H X o c)}
    (b : BallReadingContext S) (F : Filling H X o c)
    {patches : Set BallProductPatch}
    (hpatch : ∀ P ∈ patches, P.Agrees b.chart.val F.surface)
    (hStills : OrdinaryProtectedProfiles (b.actualProtectedProfiles F))
    (Rm : ProtectedMultisheetReading
      (protectedProfilePoints
        (closedBall 0 1 ∩ b.chart.val ⁻¹' closure (b.collars : Set X)) patches) k)
    (w : Fin k → FlagProjectionSpace) :
    ∃ v : ℝ × (Fin (k + 1) → FlagSourcePlane), ∀ i, Rm.isProtected i →
      fderiv ℝ (multisheetDifference (ContinuousLinearMap.fst ℝ FlagProjectionSpace ℝ)
          Rm.sheet 0) Rm.evalPt v i = w i :=
  Rm.exists_protectedRows (b.ordinaryProfiles_of_actual_stills F hpatch hStills) w

end ProtectedMultisheetReading

end ProtectedProfileBridge

section FlagFamilyTransportAndNormalization

variable {M : Type*} [TopologicalSpace M] [ChartedSpace FlagSourcePlane M]

/-- Transporting a `FlagFamily` by the identity diffeomorphism leaves both `embed` and `core`
identically unchanged (F l.587–598). -/
theorem transportReading_refl (A : FlagFamily M) :
    (A.transportReading (Diffeomorph.refl (𝓡 4) E4 ∞)).embed = A.embed ∧
      (A.transportReading (Diffeomorph.refl (𝓡 4) E4 ∞)).core = A.core := by
  refine ⟨?_, rfl⟩
  funext s p
  change ballFlagEquiv.toDiffeomorph
    (Diffeomorph.refl (𝓡 4) E4 ∞ (ballFlagEquiv.toDiffeomorph.symm (A.embed s p))) = A.embed s p
  simp

/-- Transporting a `FlagFamily` is functorial under composition of coordinate diffeomorphisms
`φ.trans ψ` (F l.587–598). -/
theorem transportReading_trans (A : FlagFamily M)
    (φ ψ : E4 ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ E4) :
    (A.transportReading (φ.trans ψ)).embed =
      ((A.transportReading φ).transportReading ψ).embed := by
  funext s p
  change ballFlagEquiv.toDiffeomorph (ψ (φ (ballFlagEquiv.toDiffeomorph.symm (A.embed s p)))) =
    ballFlagEquiv.toDiffeomorph (ψ (ballFlagEquiv.toDiffeomorph.symm
      (ballFlagEquiv.toDiffeomorph (φ (ballFlagEquiv.toDiffeomorph.symm (A.embed s p))))))
  rw [Diffeomorph.symm_apply_apply]

/-- Cross-leaf bridge between `SmallDisplacementPackage` (Section 1) and
`RelativeOrdinaryNormalization`: transporting a `FlagFamily` by the terminal map of
`smallDisplacementMotion` sends the compact core `ballFlagCoordinates '' K` onto
`ballFlagCoordinates '' ((fun x => x + P.disp x) '' K)` (F l.587–598). -/
theorem transportReading_smallDisplacement_carrier (A : FlagFamily M)
    (P : SmallDisplacementPackage E4) {s : ℝ} {K : Set E4}
    (hK : A.embed s '' A.core = ballFlagCoordinates '' K) :
    let φ := (smallDisplacementMotion P.smooth P.lipschitz P.lip_lt_one).final
    (A.transportReading φ).embed s '' (A.transportReading φ).core =
      ballFlagCoordinates '' ((fun x => x + P.disp x) '' K) := by
  dsimp only
  rw [A.transportReading_carrier _ hK]
  congr 1
  exact Set.image_congr fun z _ =>
    smallDisplacementMotion_final P.smooth P.lipschitz P.lip_lt_one z

/-- Cross-leaf admission theorem using `SmallDisplacementPackage E4`: if a small displacement
supported in `P.region ⊆ ball 0 1` avoids `closure b.collars` and every product patch tube and
normalizes `A` to a `RegularFlagSlice` at `0`, then `F` is `b.admissible` (F l.587–598). -/
theorem admissible_of_smallDisplacementPackage {H : FramedLink → Type} {o : X.Orientation}
    {c : SurfaceData X} {S : Syntax.{0, v} (Filling H X o c)}
    (b : BallReadingContext S) {F : Filling H X o c}
    (hcompat : b.compatible F) (hprod : b.HasProductCollars F)
    (P : SmallDisplacementPackage E4) (hsub : P.region ⊆ Metric.ball 0 1)
    (hprotect : Disjoint (closure (b.collars : Set X)) (b.chart.val '' P.region))
    (htubes : ∀ Q ∈ b.productPatches,
      Disjoint (b.chart.val '' Q.tube) (b.chart.val '' P.region))
    {N : Type} [TopologicalSpace N] [ChartedSpace FlagSourcePlane N]
    [IsManifold 𝓘(ℝ, FlagSourcePlane) ∞ N] (A : FlagFamily N)
    (hcarrier : A.embed 0 '' A.core =
      ballFlagCoordinates '' (readingSurface b.chart.val F).carrier)
    (hord : RegularFlagSlice
      (A.transportReading (smallDisplacementMotion P.smooth P.lipschitz P.lip_lt_one).final) 0) :
    b.admissible F :=
  b.admissible_of_ordinary_displacement hcompat hprod hsub hprotect htubes A hcarrier
    P.smooth P.lipschitz P.lip_lt_one P.compactSupport P.support_subset hord

/-- End-to-end cross-leaf pipeline unifying `ReadingProductCollars`, `ProtectedProfileReading`, and
`RelativeOrdinaryNormalization`: starting from local vertical derivatives + ball clearance,
ordinary actual stills, compatibility, and an ordinary displacement existence oracle off
`closure b.collars`, construct an installed finite-patch context `B` with `B.HasProductCollars F`
AND a refined context `B'` admitting `F` while retaining `OrdinaryProtectedProfiles` (hence
supplying GM.3 protected multisheet rank rows) (F l.587–601, 692–701). -/
theorem exists_installed_and_refined_admission_of_stills
    {H : FramedLink → Type} {o : X.Orientation} {c : SurfaceData X}
    {S : Syntax.{0, v} (Filling H X o c)}
    (b : BallReadingContext S) (F : Filling H X o c)
    (hcompat : b.compatible F)
    (hOrdStills : OrdinaryProtectedProfiles (b.actualProtectedProfiles F))
    (hlocal : ∀ z ∈ closedBall (0 : E4) 1, b.chart.val z ∈ closure (b.collars : Set X) →
      b.chart.val z ∈ F.surface.carrier →
      (∀ᶠ w in 𝓝 z, b.chart.val w ∉ ⋃ i, F.chart i '' ball (0 : E4) 1) ∧
        (∀ᶠ w in 𝓝 z, HasDerivAt (fun t => F.surface.f
          (b.chart.val (BallProductPatch.slabPoint (t, ballSpatialCoordinates w)))) 0 (w 2)))
    {U : Set E4} (hU : U ⊆ Metric.ball 0 1)
    (hprotect : Disjoint (closure (b.collars : Set X)) (b.chart.val '' U))
    (existsOrdinary : ∀ {N : Type} [TopologicalSpace N] [ChartedSpace FlagSourcePlane N]
      [IsManifold 𝓘(ℝ, FlagSourcePlane) ∞ N] (A : FlagFamily N),
      (∀ s, A.embed s = A.embed 0) →
      A.embed 0 '' A.core = ballFlagCoordinates '' (readingSurface b.chart.val F).carrier →
      ∃ (u : E4 → E4) (k : ℝ≥0) (smooth : ContDiff ℝ ∞ u)
        (lip : LipschitzWith k u) (small : k < 1),
        HasCompactSupport u ∧ tsupport u ⊆ U ∧
        RegularFlagSlice (A.transportReading (smallDisplacementMotion smooth lip small).final) 0) :
    ∃ (patches : Finset BallProductPatch)
      (hOrd : OrdinaryProtectedProfiles (protectedProfilePoints
        (closedBall 0 1 ∩ b.chart.val ⁻¹' closure (b.collars : Set X)) patches)),
      let B : BallReadingContext S := { b with productPatches := patches, ordinaryProfiles := hOrd }
      B.HasProductCollars F ∧
      ∃ (refPatches : Set BallProductPatch)
        (href : ∀ Q ∈ refPatches, ∃ P ∈ B.productPatches,
          Q.profile = P.profile ∧ (Q.tube : Set E4) ⊆ P.tube),
        (B.refinePatches refPatches href).admissible F ∧
        OrdinaryProtectedProfiles (protectedProfilePoints
          (closedBall 0 1 ∩ b.chart.val ⁻¹' closure (b.collars : Set X)) refPatches) := by
  obtain ⟨patches, hOrd, hProd⟩ :=
    exists_context_of_vertical_deriv_and_stills b F hOrdStills hlocal
  let B : BallReadingContext S := { b with productPatches := patches, ordinaryProfiles := hOrd }
  obtain ⟨refPatches, href, hadm⟩ :=
    B.exists_refined_admission_of_relative_ordinary_existence hcompat hProd hU hprotect
      existsOrdinary
  exact ⟨patches, hOrd, hProd, refPatches, href, hadm,
    (B.refinePatches refPatches href).ordinaryProfiles⟩

end FlagFamilyTransportAndNormalization

end ProductCollarProfileNormalization

/-! ### Section 7: Grand Unification Across All Sixteen Leaves -/

section GrandUnification

open ExoticS4.Movie.SphericalCobordism ExoticS4.Movie.SignedSphericalMovies
open ExoticS4.Movie.LeeFilling ExoticS4.Movie.R3Placement
open ExoticS4.Gl2.Tangle.MovieTool.BentMorse
open ExoticS4.Gl2.Tangle.MovieTool.R3Input ExoticS4.Gl2.Tangle.MovieTool.R3Placement
open ExoticS4.Gl2.Tangle.ReidemeisterThree

/-- Grand-unification theorem I (Leaves 1–7): a `ScalarHeightLiftPackage E4` supported inside the
open spherical shell annulus `{x | a < ‖x‖ ∧ ‖x‖ < b}` (`1 / 2 < a`, `b < 1`) simultaneously:
1. Realizes finite regular `HeightBands` on any compact embedded manifold `e : M → E4` for which
   the shifted height is Morse (`EmbeddedPerturbation`, `Height`, `EmbeddedHeight`),
2. Transports any compact-carrier framed surface `S` by the same relative ambient diffeotopy while
   fixing its defining germ outside the annulus (`FramedPerturbation`),
3. Certifies `S₀.Isotopic S₁` via rounded displacement recognition (`LeeRoundedRecognition`), and
4. Evaluates `generatedLeeCobordism` on every positive-arity graft into `S₁` to the exact signed
   `splitOutputState` (`LeeRoundedSplit`, `LeeRoundedMovie`) (F l.582–601, 1294–1306). -/
theorem master_perturbation_height_framed_to_lee_rounded_movie
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] [CompactSpace M]
    (e : C^∞⟮I, M; 𝓘(ℝ, E4), E4⟯) (he : Manifold.IsSmoothEmbedding I 𝓘(ℝ, E4) ∞ e)
    {Surf : SurfaceData E4} {hole : Set E4}
    (hSurf : IsFramedSurface Surf hole) (hcar : IsCompact Surf.carrier)
    (L : ScalarHeightLiftPackage E4)
    (hm : IsMorse I (fun x => L.height (e x) + L.scalar (e x)))
    {a b : ℝ} (ha : 1 / 2 < a) (hb : b < 1)
    (hreg : L.region ⊆ {x | a < ‖x‖ ∧ ‖x‖ < b})
    {R A : Type} [CommRing R] [CommRing A] [Algebra ℚ R] [Algebra ℚ A]
    [Invertible (2 : R)] [Invertible (2 : A)] {P : Pigments R}
    {Event : Type} {T : LocalTemplates P ℚ Event} {Bdry : DiagramBoundary Empty}
    {realizes : SphericalLinkRealization P ℚ Bdry} {G : SphericalMovieGeometry T Bdry realizes}
    {Mmov : SignedSphericalMovies G} {φ : R →ₐ[ℚ] A} {hLee : φ P.teeVal = 1}
    {source target : FramedLink} {S₀ S₁ : SphericalCobordism source target}
    (Rdg : RoundedSplitMovieReading Mmov φ hLee S₀)
    (hgerm : ∀ x ∈ ((fun y => y + L.scalar y • L.dir) '' S₀.filling.surface.carrier ∪
        S₁.filling.surface.carrier) ∩ closedBall 0 1,
      ∀ᶠ y in 𝓝 x,
        (y ∈ S₁.filling.surface.carrier ↔
          y ∈ (fun z => z + L.scalar z • L.dir) '' S₀.filling.surface.carrier) ∧
        (∀ z, z + L.scalar z • L.dir = y → S₁.filling.surface.f y = S₀.filling.surface.f z))
    {q' : ℤ} {n : G.Presentation source target q'} (hn : G.represents n S₁)
    {F : BallFilling LeeFilling.Label source} {D : BallFilling LeeFilling.Label target}
    [ConnectedSpace F.surface.carrier] (positive : 0 < F.n) (hF : F.IsInUnitBall)
    (v : LeeFilling.Label source)
    {idx : Fin D.n ≃ {j : Fin S₁.filling.n // j ≠ S₁.inputIndex} ⊕ Fin F.n}
    (graft : (S₁.labelled v).IsSubstAlong S₁.inputIndex F D idx) :
    (∃ (Φ : Diffeotopy (𝓡 4) ∞ E4) (K : Set E4)
      (HB : HeightBands I (fun x => L.height (Φ.final (e x)))),
      IsCompact K ∧
      (∀ t, ∀ x ∉ K, Φ (t, x) = x) ∧
      (∀ t, ∀ x, ‖x‖ ≤ a ∨ b ≤ ‖x‖ → Φ (t, x) = x) ∧
      Manifold.IsSmoothEmbedding I 𝓘(ℝ, E4) ∞ (fun x => Φ.final (e x)) ∧
      (∀ x : M, ∃! i : Fin (HB.count + 1),
        L.height (Φ.final (e x)) ∈ Ioc (HB.level i.castSucc) (HB.level i.succ)) ∧
      IsFramedSurface (Surf.map Φ.final.toEquiv) (Φ.final '' hole)) ∧
    S₀.Isotopic S₁ ∧
    (let Q := P.map φ.toRingHom
     let x : (FoamCat.leeStates (k := ℚ) ((P.map_teeVal φ).trans hLee)).obj
         ((FoamCat.reindex (noCuts Unit)).obj
           (saddleSource (P := Q) (k := ℚ) true Rdg.sign)) :=
       ⟨splitInputState Q (fun c => LeeFilling.evaluate F (fun _ => c)),
         splitInputState_mem Q Rdg.pigment_sq _⟩
     ∃ y : (FoamCat.leeStates (k := ℚ) ((P.map_teeVal φ).trans hLee)).obj
         ((FoamCat.reindex (noCuts Unit)).obj
           (saddleTarget (P := Q) (k := ℚ) true Rdg.sign)),
       Subtype.val y =
         splitOutputState Q (fun σ => LeeFilling.evaluate D (σ ∘ Rdg.chartsPkg.out.symm)) ∧
       Mmov.generatedLeeCobordism φ hLee S₁
           (Cx.chainClass₀ (singletonLabel x ≫ Rdg.srcIso.inv)) =
         Cx.chainClass₀ (singletonLabel y ≫ Rdg.dstIso.inv)) := by
  obtain ⟨Φ, K, HB, hK, hout, hfix, hemb, _, hband, hframed, _, _, _, _⟩ :=
    exists_simultaneous_embeddedHeight_framed_realization e he hSurf hcar L hm
  have hDcomp : RoundedDisplacementComparison S₀ S₁ :=
    RoundedDisplacementComparison.ofHeightLift L ha hb hreg hgerm
  refine ⟨⟨Φ, K, HB, hK, hout, fun t x hx => hfix t x (fun hmem =>
      (hreg hmem).elim (fun h1 h2 => hx.elim h1.not_ge h2.not_ge)),
      hemb, hband, hframed⟩,
    hDcomp.toIsotopic,
    Rdg.evaluate_graft_of_roundedDisplacement hDcomp hn positive hF v graft⟩

/-- Grand-unification theorem II (Leaves 5–9): over a common pigment ring `(P : Pigments R)`
equipped with a Lee specialization `φ : R →ₐ[ℚ] A`, both the signed mixed R3 grouped evaluations
(across all compatible sign triples, curved planar charts, vanishing self-writhes, and contextual
product blocks) and the generated-Lee rounded split-saddle movie evaluations (across arbitrary
`RoundedShellChain` recognitions) operate simultaneously and coherently (F l.1272–1306;
ETW l.1473–1483). -/
theorem master_mixedR3_and_leeRounded_evaluation
    {R A : Type} [CommRing R] [CommRing A] [Algebra ℚ R] [Algebra ℚ A]
    [Invertible (2 : R)] [Invertible (2 : A)] {P : Pigments R}
    (E : MixedR3GroupedEvaluationPackage P ℚ) {Dctx : Type}
    (Hctx : DiagramContext P ℚ (Fin 3) Dctx) (spec : Spectators Hctx)
    {s : ℝ} (hs : |s| ≤ 1 / 8)
    {Event : Type} {T : LocalTemplates P ℚ Event} {Bdry : DiagramBoundary Empty}
    {realizes : SphericalLinkRealization P ℚ Bdry} {G : SphericalMovieGeometry T Bdry realizes}
    {Mmov : SignedSphericalMovies G} {φ : R →ₐ[ℚ] A} {hLee : φ P.teeVal = 1}
    {source target : FramedLink} {S₀ S₁ : SphericalCobordism source target}
    (Rdg : RoundedSplitMovieReading Mmov φ hLee S₀) (chain : RoundedShellChain S₀ S₁)
    {q' : ℤ} {n : G.Presentation source target q'} (hn : G.represents n S₁)
    {F : BallFilling LeeFilling.Label source} {D : BallFilling LeeFilling.Label target}
    [ConnectedSpace F.surface.carrier] (positive : 0 < F.n) (hF : F.IsInUnitBall)
    (v : LeeFilling.Label source)
    {idx : Fin D.n ≃ {j : Fin S₁.filling.n // j ≠ S₁.inputIndex} ⊕ Fin F.n}
    (graft : (S₁.labelled v).IsSubstAlong S₁.inputIndex F D idx) :
    (∀ left (i : Fin 3), (E.endpoint left).decoration.selfWrithe i = 0) ∧
    (entry E.place.plane.toEmbedding E.srcSmoothing E.tgtSmoothing =
      (forwardEntry (P := P) (k := ℚ) E.forwardMap).val ∧
     entry E.place.plane.toEmbedding E.tgtSmoothing E.srcSmoothing =
      (backwardEntry (P := P) (k := ℚ) E.backwardMap).val) ∧
    (ProductBlock
      ((Hctx.map (X := leftSigned E.p E.q (!E.p)) (Y := rightSigned E.p E.q (!E.p))
        E.forwardMap).f
        (vertex (X := leftSigned E.p E.q (!E.p)) Hctx (leftOriented E.p E.q (!E.p)) spec)
        (vertex (X := rightSigned E.p E.q (!E.p)) Hctx (rightOriented E.p E.q (!E.p)) spec)) ∧
     ProductBlock
      ((Hctx.map (X := rightSigned E.p E.q (!E.p)) (Y := leftSigned E.p E.q (!E.p))
        E.backwardMap).f
        (vertex (X := rightSigned E.p E.q (!E.p)) Hctx (rightOriented E.p E.q (!E.p)) spec)
        (vertex (X := leftSigned E.p E.q (!E.p)) Hctx (leftOriented E.p E.q (!E.p)) spec))) ∧
    (decide (0 < ExceptionalQuadruple.planarDet
        (deriv (fun t => E.place.plane (horizontal s t
          (rankAt E.signTriple.depths (0, 1)).1, t)) s)
        (deriv (fun t => E.place.plane (horizontal s t
          (rankAt E.signTriple.depths (0, 1)).2, t)) s)) = !E.p) ∧
    Mmov.generatedLeeCobordism φ hLee S₀ = Mmov.generatedLeeCobordism φ hLee S₁ ∧
    (let Q := P.map φ.toRingHom
     let x : (FoamCat.leeStates (k := ℚ) ((P.map_teeVal φ).trans hLee)).obj
         ((FoamCat.reindex (noCuts Unit)).obj
           (saddleSource (P := Q) (k := ℚ) true Rdg.sign)) :=
       ⟨splitInputState Q (fun c => LeeFilling.evaluate F (fun _ => c)),
         splitInputState_mem Q Rdg.pigment_sq _⟩
     ∃ y : (FoamCat.leeStates (k := ℚ) ((P.map_teeVal φ).trans hLee)).obj
         ((FoamCat.reindex (noCuts Unit)).obj
           (saddleTarget (P := Q) (k := ℚ) true Rdg.sign)),
       Subtype.val y =
         splitOutputState Q (fun σ => LeeFilling.evaluate D (σ ∘ Rdg.chartsPkg.out.symm)) ∧
       Mmov.generatedLeeCobordism φ hLee S₁
           (Cx.chainClass₀ (singletonLabel x ≫ Rdg.srcIso.inv)) =
         Cx.chainClass₀ (singletonLabel y ≫ Rdg.dstIso.inv)) :=
  ⟨E.endpoint_selfWrithe_zero,
   E.primitive_entries_both_directions,
   E.contextual_product_blocks Hctx spec,
   (E.heightTubePackage.chart_reads_all_three_signs hs).1,
   Rdg.generatedLeeCobordism_eq_of_chain chain hn,
   Rdg.evaluate_graft_of_chain chain hn positive hF v graft⟩

/-- Grand-unification theorem III (Leaves 10–16): on a closed smooth 4-manifold `X` with filling
`F` and reading context `b`, unifies all seven collar, pasting, coupon, overlap, profile, and
normalization leaves into a single end-to-end statement:
1. Reading-ball restriction connectedness to any alternative oriented ball chart `γ`
   (`ReadingBallOverlap`),
2. Open collar extensions and three-cap reassociation of a finite cut-cap system
   (`CornerPasting`),
3. Coupon height-interval separation with uniform placed radial collars preserving Design B
   product collars and relative ball isotopy (`CouponReading`, `PlacedCollars`),
4. Finite product-patch installation from actual stills and transfer to `OrdinaryProtectedProfiles`
   with surjective GM.3 protected multisheet rank rows (`ReadingProductCollars`,
   `ProtectedProfileReading`), and
5. Refined relative ordinary admission off `closure b.collars` (`RelativeOrdinaryNormalization`)
(F l.582–605, 692–713). -/
theorem master_corner_coupon_overlap_collar_profile_normalization
    {X : ClosedSmooth4} {H : FramedLink → Type} {o : X.Orientation}
    {c : SurfaceData X} {S : Syntax.{0, v} (Filling H X o c)}
    (b : BallReadingContext S) (γ : {f : E4 → X // IsBallChart o f})
    (F : Filling H X o c)
    (Ccap : CutCapSystem F (Fin 3))
    (hcompat : b.compatible F)
    (hOrdStills : OrdinaryProtectedProfiles (b.actualProtectedProfiles F))
    (hlocal : ∀ z ∈ closedBall (0 : E4) 1, b.chart.val z ∈ closure (b.collars : Set X) →
      b.chart.val z ∈ F.surface.carrier →
      (∀ᶠ w in 𝓝 z, b.chart.val w ∉ ⋃ i, F.chart i '' ball (0 : E4) 1) ∧
        (∀ᶠ w in 𝓝 z, HasDerivAt (fun t => F.surface.f
          (b.chart.val (BallProductPatch.slabPoint (t, ballSpatialCoordinates w)))) 0 (w 2)))
    {Ucup : Set X} (hUcup : IsOpen Ucup) (hconn : IsPreconnected Ucup)
    (hballs : ∀ i, (PastingBall.ofFilling F i).closedBall ⊆ Ucup)
    {height : X → ℝ} (hh : Continuous height) {lo hi : ℝ} (hlt : lo < hi)
    (hspan : Ioo lo hi ⊆ height '' Ucup)
    {Unorm : Set E4} (hUnorm : Unorm ⊆ Metric.ball 0 1)
    (hprotect : Disjoint (closure (b.collars : Set X)) (b.chart.val '' Unorm))
    (existsOrdinary : ∀ {N : Type} [TopologicalSpace N] [ChartedSpace FlagSourcePlane N]
      [IsManifold 𝓘(ℝ, FlagSourcePlane) ∞ N] (A : FlagFamily N),
      (∀ s, A.embed s = A.embed 0) →
      A.embed 0 '' A.core = ballFlagCoordinates '' (readingSurface b.chart.val F).carrier →
      ∃ (u : E4 → E4) (k : ℝ≥0) (smooth : ContDiff ℝ ∞ u)
        (lip : LipschitzWith k u) (small : k < 1),
        HasCompactSupport u ∧ tsupport u ⊆ Unorm ∧
        RegularFlagSlice (A.transportReading (smallDisplacementMotion smooth lip small).final) 0) :
    EqvGen (fun p q : {f : E4 → X // IsBallChart o f} =>
      ReadingBallInside p.val q.val) b.chart γ ∧
    (∃ P : Fin 3 → CollaredSheet X (⋃ i, (PastingBall.ofFilling F i).openBall),
      (∀ i, Ccap.cap i ⊆ (P i).domain) ∧
      (∀ i j, i ≠ j → (P i).domain ∩ (P j).domain ⊆ Ccap.seam i j) ∧
      ∃ (h01 : (P 0).Compatible (P 1)) (h02 : (P 0).Compatible (P 2))
        (h12 : (P 1).Compatible (P 2)), ∃ L R : Filling H X o c,
        L.surface = (((P 0).paste (P 1) h01).paste (P 2)
          ((P 0).paste_compatible (P 1) (P 2) h01 h02 h12)).surface ∧
        R.surface = ((P 0).paste ((P 1).paste (P 2) h12)
          ((P 0).compatible_paste (P 1) (P 2) h01 h02 h12)).surface ∧
        L.Isotopic R) ∧
    (∃ (a b' : Fin F.n → ℝ) (Φ : Diffeotopy (𝓡 4) ∞ X) (J : Fin F.n → Set ℝ),
      (∀ i j, i < j → b' i < a j) ∧
      (∀ i, IsOpen (J i) ∧ (1 : ℝ) ∈ J i ∧
        ∀ (t : unitInterval) (u : RadialCollar.Sphere) (s : ℝ), s ∈ J i →
          RadialCollar.chart ((placedFilling F Φ t).chart i) (u, s) ∈ Ucup ∧
          RadialCollar.ProductCondition (placedFilling F Φ t).surface
            ((placedFilling F Φ t).chart i) (F.link i) (u, s)) ∧
      ∃ hwin : ∀ i : Fin F.n,
          (PastingBall.ofFilling (placedFilling F Φ 1) i).closedBall ⊆
            height ⁻¹' Ioo (a i) (b' i),
        ((CouponAssembly.ofFilling (placedFilling F Φ 1) hh a b' hwin).toFilling
          (Equiv.refl _)).surface = (placedFilling F Φ 1).surface) ∧
    (∃ (patches : Finset BallProductPatch)
      (hOrd : OrdinaryProtectedProfiles (protectedProfilePoints
        (closedBall 0 1 ∩ b.chart.val ⁻¹' closure (b.collars : Set X)) patches)),
      let B : BallReadingContext S := { b with productPatches := patches, ordinaryProfiles := hOrd }
      B.HasProductCollars F ∧
      (∀ {k : ℕ} (Rm : ProtectedMultisheetReading
          (protectedProfilePoints
            (closedBall 0 1 ∩ b.chart.val ⁻¹' closure (b.collars : Set X)) patches) k)
          (w : Fin k → FlagProjectionSpace),
        ∃ v : ℝ × (Fin (k + 1) → FlagSourcePlane), ∀ i, Rm.isProtected i →
          fderiv ℝ (multisheetDifference (ContinuousLinearMap.fst ℝ FlagProjectionSpace ℝ)
            Rm.sheet 0) Rm.evalPt v i = w i) ∧
      ∃ (refPatches : Set BallProductPatch)
        (href : ∀ Q ∈ refPatches, ∃ P ∈ B.productPatches,
          Q.profile = P.profile ∧ (Q.tube : Set E4) ⊆ P.tube),
        (B.refinePatches refPatches href).admissible F) := by
  refine ⟨readingBalls_connected_by_restriction b.chart γ, ?_, ?_, ?_⟩
  · obtain ⟨P, hP, hseam, h01, h02, h12, L, R, hL, hR, _, _, hiso⟩ :=
      Ccap.exists_threeCap_reassociation (Equiv.refl _) (Equiv.refl _)
    exact ⟨P, hP, hseam, h01, h02, h12, L, R, hL, hR, hiso⟩
  · obtain ⟨a, b', Φ, _, J, hord, _, _, _, _, hJ, hwin, hsurf⟩ :=
      exists_coupon_interval_placement_with_placedCollars F hUcup hconn hballs hh hlt hspan
    exact ⟨a, b', Φ, J, hord, hJ, hwin, hsurf⟩
  · obtain ⟨patches, hOrd, hProd, refPatches, href, hadm, _⟩ :=
      exists_installed_and_refined_admission_of_stills b F hcompat hOrdStills hlocal
        hUnorm hprotect existsOrdinary
    exact ⟨patches, hOrd, hProd, fun Rm w => Rm.exists_protectedRows hOrd w,
      refPatches, href, hadm⟩

/-- Master 16-leaf synthesis record bundling certified outputs from all four pillars (embedded
height & framed perturbation, Lee rounded split-saddle movie recognition, mixed framed R3 grouped
evaluation, and corner/coupon/overlap/collar/profile/normalization reading) into a single
coherent mathematical object (Paper F §§1–2 l.582–605, 692–713, 1272–1306, 1351–1354). -/
structure SixteenLeafPerturbationLeeReadingWitness
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] [CompactSpace M]
    (e : C^∞⟮I, M; 𝓘(ℝ, E4), E4⟯)
    (Surf : SurfaceData E4) (hole : Set E4)
    (L : ScalarHeightLiftPackage E4)
    {R A : Type} [CommRing R] [CommRing A] [Algebra ℚ R] [Algebra ℚ A]
    [Invertible (2 : R)] [Invertible (2 : A)] {P : Pigments R}
    {Event : Type} {T : LocalTemplates P ℚ Event} {Bdry : DiagramBoundary Empty}
    {realizes : SphericalLinkRealization P ℚ Bdry} {G : SphericalMovieGeometry T Bdry realizes}
    (Mmov : SignedSphericalMovies G) (φ : R →ₐ[ℚ] A) (hLee : φ P.teeVal = 1)
    {source target : FramedLink} (S₀ S₁ : SphericalCobordism source target)
    (E3 : MixedR3GroupedEvaluationPackage P ℚ)
    {X : ClosedSmooth4} {HF : FramedLink → Type} {o : X.Orientation}
    {c : SurfaceData X} {S : Syntax.{0, v} (Filling HF X o c)}
    (b : BallReadingContext S) (γ : {f : E4 → X // IsBallChart o f})
    (F4 : Filling HF X o c) where
  /-- Pillar 1: simultaneous ambient diffeotopy realizing Morse height bands on `e` and framed
  surface transport on `Surf`. -/
  perturbationMotion : Diffeotopy (𝓡 4) ∞ E4
  /-- Pillar 1: finite regular critical height bands after the ambient perturbation. -/
  heightBands : HeightBands I (fun x => L.height (perturbationMotion.final (e x)))
  /-- Pillar 1: the transported surface remains a valid framed surface. -/
  transportedFramed : IsFramedSurface (Surf.map perturbationMotion.final.toEquiv)
    (perturbationMotion.final '' hole)
  /-- Pillar 2: collar-relative spherical cobordism isotopy `S₀.Isotopic S₁`. -/
  shellIsotopic : S₀.Isotopic S₁
  /-- Pillar 2: generated-Lee cobordism invariance across `S₀` and `S₁`. -/
  leeCobordismEq : Mmov.generatedLeeCobordism φ hLee S₀ = Mmov.generatedLeeCobordism φ hLee S₁
  /-- Pillar 3: vanishing self-writhe on both mixed R3 endpoints. -/
  r3ZeroSelfWrithe : ∀ left (i : Fin 3), (E3.endpoint left).decoration.selfWrithe i = 0
  /-- Pillar 3: exact forward and backward oriented strip primitive entries. -/
  r3PrimitiveEntries :
    entry E3.place.plane.toEmbedding E3.srcSmoothing E3.tgtSmoothing =
      (forwardEntry (P := P) (k := ℚ) E3.forwardMap).val ∧
    entry E3.place.plane.toEmbedding E3.tgtSmoothing E3.srcSmoothing =
      (backwardEntry (P := P) (k := ℚ) E3.backwardMap).val
  /-- Pillar 4: reading-ball restriction connectedness between `b.chart` and `γ`. -/
  ballOverlapConnected : EqvGen (fun p q : {f : E4 → X // IsBallChart o f} =>
    ReadingBallInside p.val q.val) b.chart γ
  /-- Pillar 4: finite installed product-patch system on `b`. -/
  installedPatches : Finset BallProductPatch
  /-- Pillar 4: ordinary protected profiles transferred from actual stills. -/
  ordinaryProfiles : OrdinaryProtectedProfiles (protectedProfilePoints
    (closedBall 0 1 ∩ b.chart.val ⁻¹' closure (b.collars : Set X)) installedPatches)
  /-- Pillar 4: refined patch system witnessing `admissible F4`. -/
  refinedPatches : Set BallProductPatch
  /-- Pillar 4: patch refinement inclusion certificate. -/
  refinedSub : ∀ Q ∈ refinedPatches, ∃ P' ∈ (installedPatches : Set BallProductPatch),
    Q.profile = P'.profile ∧ (Q.tube : Set E4) ⊆ P'.tube
  /-- Pillar 4: refined relative ordinary admission of `F4`. -/
  refinedAdmissible :
    ({ b with productPatches := installedPatches,
              ordinaryProfiles := ordinaryProfiles }.refinePatches refinedPatches
      refinedSub).admissible F4

/-- Master existence theorem assembling a complete `SixteenLeafPerturbationLeeReadingWitness` from
the hypotheses of all four pillars (uniting all 16 leaves of `ExoticS4.Lib.Movie` in a single
non-trivial witness construction) (Paper F §§1–2 l.582–605, 692–713, 1272–1306, 1351–1354). -/
theorem exists_sixteenLeaf_witness
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] [CompactSpace M]
    (e : C^∞⟮I, M; 𝓘(ℝ, E4), E4⟯) (he : Manifold.IsSmoothEmbedding I 𝓘(ℝ, E4) ∞ e)
    {Surf : SurfaceData E4} {hole : Set E4}
    (hSurf : IsFramedSurface Surf hole) (hcar : IsCompact Surf.carrier)
    (L : ScalarHeightLiftPackage E4)
    (hm : IsMorse I (fun x => L.height (e x) + L.scalar (e x)))
    {a b : ℝ} (ha : 1 / 2 < a) (hb : b < 1)
    (hreg : L.region ⊆ {x | a < ‖x‖ ∧ ‖x‖ < b})
    {R A : Type} [CommRing R] [CommRing A] [Algebra ℚ R] [Algebra ℚ A]
    [Invertible (2 : R)] [Invertible (2 : A)] {P : Pigments R}
    {Event : Type} {T : LocalTemplates P ℚ Event} {Bdry : DiagramBoundary Empty}
    {realizes : SphericalLinkRealization P ℚ Bdry} {G : SphericalMovieGeometry T Bdry realizes}
    {Mmov : SignedSphericalMovies G} {φ : R →ₐ[ℚ] A} {hLee : φ P.teeVal = 1}
    {source target : FramedLink} {S₀ S₁ : SphericalCobordism source target}
    (Rdg : RoundedSplitMovieReading Mmov φ hLee S₀)
    (hgerm : ∀ x ∈ ((fun y => y + L.scalar y • L.dir) '' S₀.filling.surface.carrier ∪
        S₁.filling.surface.carrier) ∩ closedBall 0 1,
      ∀ᶠ y in 𝓝 x,
        (y ∈ S₁.filling.surface.carrier ↔
          y ∈ (fun z => z + L.scalar z • L.dir) '' S₀.filling.surface.carrier) ∧
        (∀ z, z + L.scalar z • L.dir = y → S₁.filling.surface.f y = S₀.filling.surface.f z))
    {q' : ℤ} {n : G.Presentation source target q'} (hn : G.represents n S₁)
    (E3 : MixedR3GroupedEvaluationPackage P ℚ)
    {X : ClosedSmooth4} {HF : FramedLink → Type} {o : X.Orientation}
    {c : SurfaceData X} {S : Syntax.{0, v} (Filling HF X o c)}
    (bCtx : BallReadingContext S) (γ : {f : E4 → X // IsBallChart o f})
    (F4 : Filling HF X o c)
    (hcompat : bCtx.compatible F4)
    (hOrdStills : OrdinaryProtectedProfiles (bCtx.actualProtectedProfiles F4))
    (hlocal : ∀ z ∈ closedBall (0 : E4) 1,
      bCtx.chart.val z ∈ closure (bCtx.collars : Set X) →
      bCtx.chart.val z ∈ F4.surface.carrier →
      (∀ᶠ w in 𝓝 z, bCtx.chart.val w ∉ ⋃ i, F4.chart i '' ball (0 : E4) 1) ∧
        (∀ᶠ w in 𝓝 z, HasDerivAt (fun t => F4.surface.f
          (bCtx.chart.val (BallProductPatch.slabPoint (t, ballSpatialCoordinates w)))) 0 (w 2)))
    {Unorm : Set E4} (hUnorm : Unorm ⊆ Metric.ball 0 1)
    (hprotect : Disjoint (closure (bCtx.collars : Set X)) (bCtx.chart.val '' Unorm))
    (existsOrdinary : ∀ {N : Type} [TopologicalSpace N] [ChartedSpace FlagSourcePlane N]
      [IsManifold 𝓘(ℝ, FlagSourcePlane) ∞ N] (AF : FlagFamily N),
      (∀ s, AF.embed s = AF.embed 0) →
      AF.embed 0 '' AF.core = ballFlagCoordinates '' (readingSurface bCtx.chart.val F4).carrier →
      ∃ (u : E4 → E4) (k : ℝ≥0) (smooth : ContDiff ℝ ∞ u)
        (lip : LipschitzWith k u) (small : k < 1),
        HasCompactSupport u ∧ tsupport u ⊆ Unorm ∧
        RegularFlagSlice
          (AF.transportReading (smallDisplacementMotion smooth lip small).final) 0) :
    Nonempty (SixteenLeafPerturbationLeeReadingWitness e Surf hole L Mmov φ hLee S₀ S₁ E3
      bCtx γ F4) := by
  obtain ⟨Φ, _, HB, _, _, _, _, _, _, hframed, _, _, _, _⟩ :=
    exists_simultaneous_embeddedHeight_framed_realization e he hSurf hcar L hm
  have hDcomp : RoundedDisplacementComparison S₀ S₁ :=
    RoundedDisplacementComparison.ofHeightLift L ha hb hreg hgerm
  have hLeeEq : Mmov.generatedLeeCobordism φ hLee S₀ = Mmov.generatedLeeCobordism φ hLee S₁ :=
    Rdg.generatedLeeCobordism_eq_of_chain (.stepDisplacement hDcomp (.refl S₁)) hn
  obtain ⟨patches, hOrd, _, refPatches, href, hadm, _⟩ :=
    exists_installed_and_refined_admission_of_stills bCtx F4 hcompat hOrdStills hlocal
      hUnorm hprotect existsOrdinary
  exact ⟨{
    perturbationMotion := Φ
    heightBands := HB
    transportedFramed := hframed
    shellIsotopic := hDcomp.toIsotopic
    leeCobordismEq := hLeeEq
    r3ZeroSelfWrithe := E3.endpoint_selfWrithe_zero
    r3PrimitiveEntries := E3.primitive_entries_both_directions
    ballOverlapConnected := readingBalls_connected_by_restriction bCtx.chart γ
    installedPatches := patches
    ordinaryProfiles := hOrd
    refinedPatches := refPatches
    refinedSub := href
    refinedAdmissible := hadm }⟩

end GrandUnification

end ExoticS4.Lib.Movie.EmbeddedPerturbationLeeRoundedReadingAssembly
