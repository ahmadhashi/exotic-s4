/-
Unified pure-library assembly for surface defining germs, regular-level surface charts, transverse
common-surface charts, closed-surface atlases, intrinsic normal bundle framings, global regular
continuations, radial input boundaries, input ball defining functions, boundary smooth/orientation
comparisons, exact-sequence orientation continuity, and global punctured filling atlases
(Paper F §2 l.582–601, 692–713; MWW Definition 5.1–5.3).
-/
module

public import ExoticS4.Lib.Movie.Germs
public import ExoticS4.Lib.Movie.SurfaceCharts
public import ExoticS4.Lib.Movie.CommonSurface
public import ExoticS4.Lib.Movie.ClosedSurface
public import ExoticS4.Lib.Movie.NormalFraming
public import ExoticS4.Lib.Movie.Continuation
public import ExoticS4.Lib.Movie.InputBoundary
public import ExoticS4.Lib.Movie.InputDefining
public import ExoticS4.Lib.Movie.BoundaryComparison
public import ExoticS4.Lib.Movie.OrientationExact
public import ExoticS4.Lib.Movie.SurfaceOrientation
public import ExoticS4.Lib.Movie.OrientationContinuity
public import ExoticS4.Lib.Movie.BoundaryKernel
public import ExoticS4.Lib.Movie.RadialOrientation
public import ExoticS4.Lib.Movie.BoundaryOrientationComparison
public import ExoticS4.Lib.Movie.PuncturedSurface

/-!
# Surface Germs, Boundary & Orientation Assembly

This pure-library assembly unifies sixteen `ExoticS4.Lib.Movie.*` leaves into eight cohesive
mathematical layers establishing the complete differential-topological dictionary for framed
oriented surfaces in four-manifolds, their input collars, and their induced orientations
(Paper F §2 l.582–601, 692–713):

1. **Surface Defining Germs, Equivalence Transport & Regular-Patch Compatibility**
   (`Germs`, `SurfaceCharts`, `ClosedSurface`):
   Develops `SurfaceData.SameGerm` as a setoid and transports framed-surface properties,
   differentials, regularity, and `RegularPatch` presentations across germ equivalences.
   Establishes patch restriction, intersection, ambient-smoothness testing, and canonical smooth
   diffeomorphisms (`regularPatchCoverDiffeomorph`, `regularPatchSameGermDiffeomorph`) proving
   atlas independence of closed framed surfaces.

2. **Intrinsic Normal Framing Algebra & Common-Surface Transverse Charts**
   (`NormalFraming`, `CommonSurface`, `ClosedSurface`, `SurfaceCharts`, `Germs`):
   Establishes uniqueness, tangent-annihilation, and `SameGerm` invariance of the intrinsic
   normal framing `normalFramingOfCover`, together with the full lattice algebra of
   `CommonSurfaceChart.trace`, submersion extraction, `commonSurfaceChartToRegularPatch`, tangent
   bijectivity of `mfderiv normal` at transverse common-surface points, and `SameGerm` invariance
   of finite common-surface intersections.

3. **Global Regular Continuations & Continuation Functoriality**
   (`Continuation`, `ClosedSurface`, `NormalFraming`, `Germs`):
   Develops continuation restriction, intersection, closed-surface embeddings, `SameGerm`
   transport, intrinsic normal bundle framings across input boundaries, local-diffeomorphism
   comparisons on continuation overlaps, and extraction of interior regular patches.

4. **Radial Input Models, Ball Defining Functions & Smooth Boundary Comparison**
   (`InputBoundary`, `InputDefining`, `BoundaryComparison`, `Continuation`, `NormalFraming`):
   Develops the complete sign/germ uniqueness theory for `InputBallFunction` (proving exact germ
   and derivative equality on every closed input ball), proves closedness, `IsFramedSurface`, and
   `RegularContinuation` of `FramedCone.exterior`, establishes ambient-smoothness testing on the
   radial exterior, and pairs `exteriorBoundaryDiffeomorph` with radial orthogonality,
   compactness, and finiteness of boundary connected components.

5. **Exact-Sequence Orientation Algebra, Surface Orientation & Continuity**
   (`OrientationExact`, `SurfaceOrientation`, `OrientationContinuity`, `BoundaryKernel`,
   `NormalFraming`, `Germs`):
   Proves sign/negation, equivalence-transport, and uniqueness laws for `shortExactLeft` and the
   normal-radius tower (`shortExact_normal_radius`, `halfSpaceBoundary_eq_normalRadius`),
   establishes ambient-orientation negation, canonical patch-independence, `SameGerm` orientation
   invariance, ambient pullback orientation preservation, and overlap orientation compatibility
   across `RegularContinuation`s.

6. **Radial, Boundary & Punctured-Surface Orientations and Atlas Independence**
   (`RadialOrientation`, `BoundaryOrientationComparison`, `BoundaryKernel`, `PuncturedSurface`,
   `InputDefining`, `Continuation`):
   Proves the general boundary-orientation preservation theorem for orientation-preserving local
   diffeomorphisms of manifolds with boundary, gives the explicit short-exact characterization
   and uniqueness of `FillingCut.orientation`, constructs canonical atlas-independence
   diffeomorphisms, and proves orientation preservation independently of all auxiliary choices.

7. **Input-Collar Smooth & Orientation Comparison for Punctured Fillings**
   (`InputBoundary`, `BoundaryComparison`, `RadialOrientation`, `BoundaryOrientationComparison`,
   `PuncturedSurface`, `OrientationExact`, `BoundaryKernel`):
   Upgrades `filling_exists_inputSurfaceHomeomorph` to an orientation-preserving smooth
   manifold-with-boundary diffeomorphism from an open collar of `FramedCone.exterior (F.link i)`
   onto an open collar of `F.surface.carrier`, constructs the per-input smooth boundary
   embeddings `inputBoundaryMap`, proves pairwise disjoint boundary decomposition, compactness
   and finite connected components of the global boundary, and proves the sign-`+1`
   identification of `linkOrientation (F.link i)` with the global outward-first boundary
   orientation.

8. **Master Bundled Packages & Grand Unification Theorems**:
   Packages all sixteen leaves into `ClosedSurfaceFramingOrientationPackage`,
   `RadialInputBoundaryOrientationPackage`, and `PuncturedFillingGeometryPackage`, culminating in
   existence, canonical independence, `SameGerm` isotopy transport, and the grand unification
   theorem uniting every leaf.
-/

@[expose] public noncomputable section

namespace ExoticS4.Lib.Movie.SurfaceGermsBoundaryOrientationAssembly

open Set Metric Filter Function Module Bundle TauCeti
open ExoticS4 ExoticS4.Movie
open scoped Manifold ContDiff Topology RealInnerProductSpace BigOperators

/-! ### Atlas Wrapper for Comparing Multiple Smooth Atlases on a Common Carrier -/

/-- Type wrapper equipping a topological space `X` with a specific `ChartedSpace H X` atlas so
that two distinct smooth atlases on the same underlying carrier can be compared by `Diffeomorph`
and `IsOrientationPreservingAt` without typeclass collisions. -/
def WithAtlas (X : Type*) {H : Type*} [TopologicalSpace X] [TopologicalSpace H]
    (_c : ChartedSpace H X) : Type _ := X

/-- Underlying point of `WithAtlas X c`. -/
def WithAtlas.toVal {X H : Type*} [TopologicalSpace X] [TopologicalSpace H]
    {c : ChartedSpace H X} (x : WithAtlas X c) : X := x

/-- Equip a point of `X` with the atlas wrapper `WithAtlas X c`. -/
def WithAtlas.ofVal {X H : Type*} [TopologicalSpace X] [TopologicalSpace H]
    {c : ChartedSpace H X} (x : X) : WithAtlas X c := x

/-- Underlying topology inherited by `WithAtlas X c`. -/
instance instTopologicalSpaceWithAtlas {X H : Type*} [tX : TopologicalSpace X]
    [TopologicalSpace H] (c : ChartedSpace H X) : TopologicalSpace (WithAtlas X c) := tX

/-- Selected chart atlas on `WithAtlas X c`. -/
instance instChartedSpaceWithAtlas {X H : Type*} [TopologicalSpace X] [TopologicalSpace H]
    (c : ChartedSpace H X) : ChartedSpace H (WithAtlas X c) := c

/-- Compactness inherited by `WithAtlas X c`. -/
instance instCompactSpaceWithAtlas {X H : Type*} [TopologicalSpace X] [TopologicalSpace H]
    [hX : CompactSpace X] (c : ChartedSpace H X) : CompactSpace (WithAtlas X c) := hX

/-- Transfer `IsManifold` from an explicit atlas `c` to `WithAtlas X c`. -/
theorem isManifold_withAtlas {E H X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace X]
    {c : ChartedSpace H X} {n : WithTop ℕ∞}
    (h : letI := c; IsManifold I n X) :
    IsManifold I n (WithAtlas X c) := h

/-- Transfer `Manifold.IsSmoothEmbedding` from an explicit atlas `c` to `WithAtlas X c`. -/
theorem isSmoothEmbedding_withAtlas {E H E' H' X Y : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
    [TopologicalSpace X] [TopologicalSpace Y] [ChartedSpace H' Y]
    {c : ChartedSpace H X} {n : WithTop ℕ∞} {f : X → Y}
    (h : letI := c; Manifold.IsSmoothEmbedding I J n f) :
    Manifold.IsSmoothEmbedding I J n (fun x : WithAtlas X c => f x.toVal) := h

/-! ### Section 1: Surface Defining Germs, Equivalence Transport & Regular-Patch Compatibility -/

section GermsAndRegularPatches

variable {W : Type} [TopologicalSpace W]

/-- `SurfaceData.SameGerm` is an equivalence relation on `SurfaceData W`. -/
theorem sameGerm_equivalence : Equivalence (SurfaceData.SameGerm (W := W)) :=
  ⟨SurfaceData.SameGerm.refl, fun h => h.symm, fun h k => h.trans k⟩

/-- The setoid on `SurfaceData W` induced by `SurfaceData.SameGerm`. -/
def sameGermSetoid (W : Type) [TopologicalSpace W] : Setoid (SurfaceData W) where
  r := SurfaceData.SameGerm
  iseqv := sameGerm_equivalence

/-- Germ-equivalent surfaces have identical defining maps at every carrier point. -/
theorem sameGerm_apply_eq {S T : SurfaceData W} (h : S.SameGerm T) {x : W}
    (hx : x ∈ S.carrier) : S.f x = T.f x :=
  h.2.self_of_nhdsSet hx

/-- Germ-equivalent surfaces agree pointwise on a genuine open neighbourhood of their common
carrier. -/
theorem sameGerm_exists_open_eq {S T : SurfaceData W} (h : S.SameGerm T) :
    ∃ U : TopologicalSpace.Opens W, S.carrier ⊆ U ∧ Set.EqOn S.f T.f U := by
  obtain ⟨U, hU, hSU, heq⟩ := eventually_nhdsSet_iff_exists.mp h.2
  exact ⟨⟨U, hU⟩, hSU, heq⟩

/-- Germ-equivalent surfaces have the same carrier membership predicate. -/
theorem sameGerm_mem_carrier_iff {S T : SurfaceData W} (h : S.SameGerm T) (x : W) :
    x ∈ S.carrier ↔ x ∈ T.carrier := by
  rw [h.1]

/-- Germ equivalence respects smoothness of the defining map at every carrier point. -/
theorem sameGerm_contMDiffAt_iff [ChartedSpace E4 W] {S T : SurfaceData W}
    (h : S.SameGerm T) {x : W} (hx : x ∈ S.carrier) :
    ContMDiffAt (𝓡 4) 𝓘(ℝ, E2) ∞ S.f x ↔ ContMDiffAt (𝓡 4) 𝓘(ℝ, E2) ∞ T.f x := by
  have heq : S.f =ᶠ[𝓝 x] T.f := h.2.filter_mono (nhds_le_nhdsSet hx)
  exact ⟨fun hs => hs.congr_of_eventuallyEq heq.symm, fun ht => ht.congr_of_eventuallyEq heq⟩

/-- Germ equivalence respects regularity of the defining map at every carrier point. -/
theorem sameGerm_isRegularPoint_iff [ChartedSpace E4 W] {S T : SurfaceData W}
    (h : S.SameGerm T) {x : W} (hx : x ∈ S.carrier) :
    IsRegularPoint (𝓡 4) 𝓘(ℝ, E2) S.f x ↔ IsRegularPoint (𝓡 4) 𝓘(ℝ, E2) T.f x := by
  rw [isRegularPoint_iff, isRegularPoint_iff, h.mfderiv_eq hx]
  exact Iff.rfl

/-- Germ equivalence respects the `IsFramedSurface` predicate for any hole set. -/
theorem sameGerm_isFramedSurface_iff [ChartedSpace E4 W] {S T : SurfaceData W}
    {hole : Set W} (h : S.SameGerm T) :
    IsFramedSurface S hole ↔ IsFramedSurface T hole :=
  ⟨fun hS => hS.congr h, fun hT => hT.congr h.symm⟩

/-- Restrict a `RegularPatch` to any open ambient subset `U`. -/
def regularPatchRestrict [ChartedSpace E4 W] {S : SurfaceData W}
    (P : RegularPatch S) (U : TopologicalSpace.Opens W) : RegularPatch S where
  domain := P.domain ⊓ U
  zero_iff x := P.zero_iff ⟨x.val, x.property.1⟩
  smooth x := P.smooth ⟨x.val, x.property.1⟩
  regular x hx := P.regular ⟨x.val, x.property.1⟩ hx

/-- Intersect two `RegularPatch` presentations of the same surface. -/
def regularPatchInter [ChartedSpace E4 W] {S : SurfaceData W}
    (P Q : RegularPatch S) : RegularPatch S :=
  regularPatchRestrict P Q.domain

/-- Every interior point of a framed surface admits a `RegularPatch` whose domain lies inside
any prescribed open neighbourhood of that point. -/
theorem exists_regularPatch_subset [ChartedSpace E4 W] {S : SurfaceData W} {hole : Set W}
    (hS : IsFramedSurface S hole) {x : W} (hx : x ∈ S.carrier) (hxh : x ∉ closure hole)
    {U : TopologicalSpace.Opens W} (hxU : x ∈ U) :
    ∃ P : RegularPatch S, x ∈ P.domain ∧ (P.domain : Set W) ⊆ U := by
  obtain ⟨P, hxP⟩ := exists_regularPatch hS hx hxh
  exact ⟨regularPatchRestrict P U, ⟨hxP, hxU⟩, fun _ hy => hy.2⟩

/-- Transport a `RegularPatch S` across a germ equivalence `S.SameGerm T`, shrinking its domain
to the open neighbourhood where `S.f` and `T.f` agree pointwise. -/
theorem exists_regularPatch_sameGerm [ChartedSpace E4 W] {S T : SurfaceData W}
    (h : S.SameGerm T) (P : RegularPatch S) :
    ∃ Q : RegularPatch T,
      (Q.domain : Set W) ⊆ P.domain ∧
      (P.domain : Set W) ∩ S.carrier ⊆ Q.domain := by
  obtain ⟨U, hSU, hEq⟩ := sameGerm_exists_open_eq h
  have hEqNhds : ∀ x ∈ U, S.f =ᶠ[𝓝 x] T.f := fun x hx =>
    Filter.eventuallyEq_iff_exists_mem.mpr ⟨U, U.isOpen.mem_nhds hx, hEq⟩
  refine ⟨{ domain := P.domain ⊓ U
            zero_iff := fun x => by
              rw [← hEq x.property.2, ← h.1]
              exact P.zero_iff ⟨x.val, x.property.1⟩
            smooth := fun x =>
              (P.smooth ⟨x.val, x.property.1⟩).congr_of_eventuallyEq
                (hEqNhds x x.property.2).symm
            regular := fun x hx => by
              have hfx : S.f x = 0 := (hEq x.property.2).trans hx
              have hmf : mfderiv (𝓡 4) 𝓘(ℝ, E2) S.f x = mfderiv (𝓡 4) 𝓘(ℝ, E2) T.f x :=
                (hEqNhds x x.property.2).mfderiv_eq
              rw [isRegularPoint_iff, ← hmf]
              exact isRegularPoint_iff.mp (P.regular ⟨x.val, x.property.1⟩ hfx) },
    fun _ hx => hx.1, fun _ hx => ⟨hx.1, hSU hx.2⟩⟩

/-- Transport a covering `RegularPatch S` across `S.SameGerm T`, yielding a covering
`RegularPatch T`. -/
theorem exists_covering_regularPatch_sameGerm [ChartedSpace E4 W] {S T : SurfaceData W}
    (h : S.SameGerm T) (P : RegularPatch S) (hcover : S.carrier ⊆ P.domain) :
    ∃ Q : RegularPatch T, T.carrier ⊆ Q.domain ∧ (Q.domain : Set W) ⊆ P.domain := by
  obtain ⟨Q, hQP, hPSQ⟩ := exists_regularPatch_sameGerm h P
  exact ⟨Q, fun x hx => hPSQ ⟨hcover (h.1.symm ▸ hx), h.1.symm ▸ hx⟩, hQP⟩

section ManifoldRegularPatches

variable [ChartedSpace E4 W] [IsManifold (𝓡 4) ∞ W]

/-- Ambient-smoothness characterization of a covered `RegularPatch` atlas: a map into `S.carrier`
is smooth on `s` iff its composition with `Subtype.val : S.carrier → W` is smooth on `s`. -/
theorem regularPatch_cover_contMDiffOn_iff_coe {E A X : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace A]
    {J : ModelWithCorners ℝ E A} [TopologicalSpace X] [ChartedSpace A X]
    {S : SurfaceData W} (P : RegularPatch S) (hcover : S.carrier ⊆ P.domain)
    (f : X → WithAtlas S.carrier (P.chartedSpaceOfCover hcover)) (s : Set X) :
    ContMDiffOn J 𝓘(ℝ, Fin 2 → ℝ) ∞ f s ↔
      ContMDiffOn J (𝓡 4) ∞ ((fun y : WithAtlas S.carrier (P.chartedSpaceOfCover hcover) =>
        (y.toVal : W)) ∘ f) s := by
  have := isManifold_withAtlas (P.isManifoldOfCover hcover)
  exact (P.isSmoothEmbeddingOfCover hcover).contMDiffOn_iff_comp (f := f) (s := s) (I := J)

/-- Ambient-smoothness characterization of a local `RegularPatch` atlas on `P.Carrier`. -/
theorem regularPatch_local_contMDiffOn_iff_coe {E A X : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace A]
    {J : ModelWithCorners ℝ E A} [TopologicalSpace X] [ChartedSpace A X]
    {S : SurfaceData W} (P : RegularPatch S)
    (f : X → WithAtlas P.Carrier P.chartedSpace) (s : Set X) :
    ContMDiffOn J 𝓘(ℝ, Fin 2 → ℝ) ∞ f s ↔
      ContMDiffOn J (𝓡 4) ∞ ((fun y : WithAtlas P.Carrier P.chartedSpace =>
        (y.toVal.val : W)) ∘ f) s := by
  have := isManifold_withAtlas P.isManifold
  exact P.isSmoothEmbedding.contMDiffOn_iff_comp (f := f) (s := s) (I := J)

/-- Canonical inclusion of a local patch `P.Carrier` into the global covered surface
`WithAtlas S.carrier (Q.chartedSpaceOfCover hQ)`. -/
def regularPatchToCover {S : SurfaceData W} (P Q : RegularPatch S) (hQ : S.carrier ⊆ Q.domain)
    (x : WithAtlas P.Carrier P.chartedSpace) :
    WithAtlas S.carrier (Q.chartedSpaceOfCover hQ) :=
  WithAtlas.ofVal ⟨x.toVal.val.val, x.toVal.property⟩

/-- The canonical inclusion `regularPatchToCover P Q hQ` is smooth for any covering patch `Q`. -/
theorem regularPatchToCover_contMDiff {S : SurfaceData W} (P Q : RegularPatch S)
    (hQ : S.carrier ⊆ Q.domain) :
    ContMDiff 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ, Fin 2 → ℝ) ∞ (regularPatchToCover P Q hQ) := by
  rw [← contMDiffOn_univ, regularPatch_cover_contMDiffOn_iff_coe Q hQ, contMDiffOn_univ]
  exact (isSmoothEmbedding_withAtlas P.isSmoothEmbedding).contMDiff

/-- The canonical inclusion `regularPatchToCover P Q hQ` is a smooth embedding into the global
covered surface. -/
theorem regularPatchToCover_isSmoothEmbedding {S : SurfaceData W} (P Q : RegularPatch S)
    (hQ : S.carrier ⊆ Q.domain) :
    Manifold.IsSmoothEmbedding 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ, Fin 2 → ℝ) ∞
      (regularPatchToCover P Q hQ) := by
  have := isManifold_withAtlas P.isManifold
  have := isManifold_withAtlas (Q.isManifoldOfCover hQ)
  have hQsm := (isSmoothEmbedding_withAtlas (Q.isSmoothEmbeddingOfCover hQ)).contMDiff
  have hPimm := (isSmoothEmbedding_withAtlas P.isSmoothEmbedding).isImmersion
  refine ⟨ContMDiff.isImmersion_of_injective_mfderiv (regularPatchToCover_contMDiff P Q hQ)
    (by simp) fun x => ?_, ?_⟩
  · have hcomp := mfderiv_comp x (hQsm.mdifferentiableAt (by simp))
      ((regularPatchToCover_contMDiff P Q hQ).mdifferentiableAt (by simp))
    change mfderiv 𝓘(ℝ, Fin 2 → ℝ) (𝓡 4)
      (fun y : WithAtlas P.Carrier P.chartedSpace => (y.toVal.val : W)) x = _ at hcomp
    intro v w hvw
    apply hPimm.mfderiv_injective (by simp) x
    rw [hcomp]
    exact congrArg
      (mfderiv 𝓘(ℝ, Fin 2 → ℝ) (𝓡 4)
        (fun y : WithAtlas S.carrier (Q.chartedSpaceOfCover hQ) => (y.toVal : W))
        (regularPatchToCover P Q hQ x)) hvw
  · have hcont : Continuous (regularPatchToCover P Q hQ) :=
      (continuous_subtypeVal.comp continuous_subtypeVal).subtype_mk _
    have hg : Continuous
        (fun y : WithAtlas S.carrier (Q.chartedSpaceOfCover hQ) => (y.toVal : W)) :=
      continuous_subtypeVal
    exact Topology.IsEmbedding.of_comp hcont hg
      (isSmoothEmbedding_withAtlas P.isSmoothEmbedding).isEmbedding

/-- The canonical inclusion `regularPatchToCover P Q hQ` is a local diffeomorphism (with
invertible derivative everywhere). -/
theorem regularPatchToCover_isLocalDiffeomorph {S : SurfaceData W} (P Q : RegularPatch S)
    (hQ : S.carrier ⊆ Q.domain) :
    IsLocalDiffeomorph 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ, Fin 2 → ℝ) ∞ (regularPatchToCover P Q hQ) := by
  have := isManifold_withAtlas P.isManifold
  have := isManifold_withAtlas (Q.isManifoldOfCover hQ)
  intro x
  have hinj : Function.Injective
      (mfderiv 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ, Fin 2 → ℝ) (regularPatchToCover P Q hQ) x) :=
    (regularPatchToCover_isSmoothEmbedding P Q hQ).isImmersion.mfderiv_injective (by simp) x
  have hinv :
      (mfderiv 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ, Fin 2 → ℝ) (regularPatchToCover P Q hQ) x).IsInvertible := by
    rw [ContinuousLinearMap.isInvertible_iff_injective_of_finrank_eq (by simp)]
    exact hinj
  obtain ⟨e, he⟩ := hinv
  exact TauCeti.isLocalDiffeomorphAt_of_mfderiv_eq
    (regularPatchToCover_contMDiff P Q hQ).contMDiffOn isOpen_univ (mem_univ x)
    BoundarylessManifold.isInteriorPoint (by simp) he

/-- **Canonical Patch Independence**: any two covering `RegularPatch` presentations `P₁, P₂` of
the same surface `S` induce smoothly diffeomorphic atlases on `S.carrier` via the identity on
ambient points. -/
def regularPatchCoverDiffeomorph {S : SurfaceData W}
    (P₁ P₂ : RegularPatch S) (h₁ : S.carrier ⊆ P₁.domain) (h₂ : S.carrier ⊆ P₂.domain) :
    WithAtlas S.carrier (P₁.chartedSpaceOfCover h₁) ≃ₘ^∞⟮𝓘(ℝ, Fin 2 → ℝ), 𝓘(ℝ, Fin 2 → ℝ)⟯
      WithAtlas S.carrier (P₂.chartedSpaceOfCover h₂) where
  toFun x := WithAtlas.ofVal x.toVal
  invFun x := WithAtlas.ofVal x.toVal
  left_inv _ := rfl
  right_inv _ := rfl
  contMDiff_toFun := by
    rw [← contMDiffOn_univ, regularPatch_cover_contMDiffOn_iff_coe P₂ h₂, contMDiffOn_univ]
    exact (isSmoothEmbedding_withAtlas (P₁.isSmoothEmbeddingOfCover h₁)).contMDiff
  contMDiff_invFun := by
    rw [← contMDiffOn_univ, regularPatch_cover_contMDiffOn_iff_coe P₁ h₁, contMDiffOn_univ]
    exact (isSmoothEmbedding_withAtlas (P₂.isSmoothEmbeddingOfCover h₂)).contMDiff

/-- `regularPatchCoverDiffeomorph` is the identity on ambient points. -/
@[simp] theorem regularPatchCoverDiffeomorph_apply {S : SurfaceData W}
    (P₁ P₂ : RegularPatch S) (h₁ : S.carrier ⊆ P₁.domain) (h₂ : S.carrier ⊆ P₂.domain)
    (x : WithAtlas S.carrier (P₁.chartedSpaceOfCover h₁)) :
    ((regularPatchCoverDiffeomorph P₁ P₂ h₁ h₂ x).toVal : W) = (x.toVal : W) := rfl

/-- The inverse of `regularPatchCoverDiffeomorph` is `regularPatchCoverDiffeomorph` in the
reverse direction. -/
theorem regularPatchCoverDiffeomorph_symm {S : SurfaceData W}
    (P₁ P₂ : RegularPatch S) (h₁ : S.carrier ⊆ P₁.domain) (h₂ : S.carrier ⊆ P₂.domain) :
    (regularPatchCoverDiffeomorph P₁ P₂ h₁ h₂).symm =
      regularPatchCoverDiffeomorph P₂ P₁ h₂ h₁ := rfl

/-- `regularPatchCoverDiffeomorph` composes transitively across three covering patches. -/
theorem regularPatchCoverDiffeomorph_trans {S : SurfaceData W}
    (P₁ P₂ P₃ : RegularPatch S) (h₁ : S.carrier ⊆ P₁.domain) (h₂ : S.carrier ⊆ P₂.domain)
    (h₃ : S.carrier ⊆ P₃.domain) :
    (regularPatchCoverDiffeomorph P₁ P₂ h₁ h₂).trans
      (regularPatchCoverDiffeomorph P₂ P₃ h₂ h₃) =
      regularPatchCoverDiffeomorph P₁ P₃ h₁ h₃ := rfl

/-- The derivative of `regularPatchCoverDiffeomorph` intertwines the ambient inclusion
differentials of the two covering-patch atlases. -/
theorem regularPatchCoverDiffeomorph_mfderiv_comp {S : SurfaceData W}
    (P₁ P₂ : RegularPatch S) (h₁ : S.carrier ⊆ P₁.domain) (h₂ : S.carrier ⊆ P₂.domain)
    (x : WithAtlas S.carrier (P₁.chartedSpaceOfCover h₁)) :
    (mfderiv 𝓘(ℝ, Fin 2 → ℝ) (𝓡 4)
        (fun y : WithAtlas S.carrier (P₂.chartedSpaceOfCover h₂) => (y.toVal : W))
        (regularPatchCoverDiffeomorph P₁ P₂ h₁ h₂ x)).comp
      (mfderiv 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ, Fin 2 → ℝ)
        (regularPatchCoverDiffeomorph P₁ P₂ h₁ h₂) x) =
      mfderiv 𝓘(ℝ, Fin 2 → ℝ) (𝓡 4)
        (fun y : WithAtlas S.carrier (P₁.chartedSpaceOfCover h₁) => (y.toVal : W)) x := by
  have h2sm := (isSmoothEmbedding_withAtlas (P₂.isSmoothEmbeddingOfCover h₂)).contMDiff
  exact (mfderiv_comp x (h2sm.mdifferentiableAt (by simp))
    ((regularPatchCoverDiffeomorph P₁ P₂ h₁ h₂).contMDiff.mdifferentiableAt (by simp))).symm

/-- **Canonical `SameGerm` Surface Diffeomorphism**: given `h : S.SameGerm T` and covering
regular patches `P` for `S` and `Q` for `T`, the carrier equality `h.1` induces a smooth
diffeomorphism between the two covered surfaces preserving ambient points. -/
def regularPatchSameGermDiffeomorph {S T : SurfaceData W} (h : S.SameGerm T)
    (P : RegularPatch S) (hP : S.carrier ⊆ P.domain)
    (Q : RegularPatch T) (hQ : T.carrier ⊆ Q.domain) :
    WithAtlas S.carrier (P.chartedSpaceOfCover hP) ≃ₘ^∞⟮𝓘(ℝ, Fin 2 → ℝ), 𝓘(ℝ, Fin 2 → ℝ)⟯
      WithAtlas T.carrier (Q.chartedSpaceOfCover hQ) where
  toFun x := WithAtlas.ofVal ⟨x.toVal.val, h.1 ▸ x.toVal.property⟩
  invFun x := WithAtlas.ofVal ⟨x.toVal.val, h.1.symm ▸ x.toVal.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  contMDiff_toFun := by
    rw [← contMDiffOn_univ, regularPatch_cover_contMDiffOn_iff_coe Q hQ, contMDiffOn_univ]
    exact (isSmoothEmbedding_withAtlas (P.isSmoothEmbeddingOfCover hP)).contMDiff
  contMDiff_invFun := by
    rw [← contMDiffOn_univ, regularPatch_cover_contMDiffOn_iff_coe P hP, contMDiffOn_univ]
    exact (isSmoothEmbedding_withAtlas (Q.isSmoothEmbeddingOfCover hQ)).contMDiff

/-- `regularPatchSameGermDiffeomorph` preserves ambient points verbatim. -/
@[simp] theorem regularPatchSameGermDiffeomorph_coe {S T : SurfaceData W} (h : S.SameGerm T)
    (P : RegularPatch S) (hP : S.carrier ⊆ P.domain)
    (Q : RegularPatch T) (hQ : T.carrier ⊆ Q.domain)
    (x : WithAtlas S.carrier (P.chartedSpaceOfCover hP)) :
    ((regularPatchSameGermDiffeomorph h P hP Q hQ x).toVal : W) = (x.toVal : W) := rfl

/-- The derivative of `regularPatchSameGermDiffeomorph` intertwines the ambient inclusion
differentials of `S.carrier` and `T.carrier`. -/
theorem regularPatchSameGermDiffeomorph_mfderiv_comp {S T : SurfaceData W} (h : S.SameGerm T)
    (P : RegularPatch S) (hP : S.carrier ⊆ P.domain)
    (Q : RegularPatch T) (hQ : T.carrier ⊆ Q.domain)
    (x : WithAtlas S.carrier (P.chartedSpaceOfCover hP)) :
    (mfderiv 𝓘(ℝ, Fin 2 → ℝ) (𝓡 4)
        (fun y : WithAtlas T.carrier (Q.chartedSpaceOfCover hQ) => (y.toVal : W))
        (regularPatchSameGermDiffeomorph h P hP Q hQ x)).comp
      (mfderiv 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ, Fin 2 → ℝ)
        (regularPatchSameGermDiffeomorph h P hP Q hQ) x) =
      mfderiv 𝓘(ℝ, Fin 2 → ℝ) (𝓡 4)
        (fun y : WithAtlas S.carrier (P.chartedSpaceOfCover hP) => (y.toVal : W)) x := by
  have hQsm := (isSmoothEmbedding_withAtlas (Q.isSmoothEmbeddingOfCover hQ)).contMDiff
  exact (mfderiv_comp x (hQsm.mdifferentiableAt (by simp))
    ((regularPatchSameGermDiffeomorph h P hP Q hQ).contMDiff.mdifferentiableAt (by simp))).symm

/-- Reversing a stationary germ-change filling isotopy recovers a stationary germ-change
isotopy in the opposite direction. -/
theorem filling_isotopic_of_sameGerm_symm {H : FramedLink → Type}
    {o : TauCeti.Manifold.Orientation (𝓡 4) W (Fin 4)} {c : SurfaceData W}
    (F G : Filling H W o c) (e : Fin F.n ≃ Fin G.n)
    (htag : ∀ i, G.tag (e i) = F.tag i)
    (hchart : ∀ i, G.chart (e i) =ᶠ[𝓝ˢ (closedBall (0 : E4) 1)] F.chart i)
    (hS : F.surface.SameGerm G.surface) : G.Isotopic F := by
  refine Filling.isotopic_of_sameGerm G F e.symm (fun j => ?_) (fun j => ?_) hS.symm
  · simpa using (htag (e.symm j)).symm
  · simpa using (hchart (e.symm j)).symm

/-- Composing two stationary germ-change filling isotopies gives a stationary germ-change
isotopy between the endpoints. -/
theorem filling_isotopic_of_sameGerm_trans {H : FramedLink → Type}
    {o : TauCeti.Manifold.Orientation (𝓡 4) W (Fin 4)} {c : SurfaceData W}
    (F G K : Filling H W o c) (e₁ : Fin F.n ≃ Fin G.n) (e₂ : Fin G.n ≃ Fin K.n)
    (htag₁ : ∀ i, G.tag (e₁ i) = F.tag i) (htag₂ : ∀ j, K.tag (e₂ j) = G.tag j)
    (hchart₁ : ∀ i, G.chart (e₁ i) =ᶠ[𝓝ˢ (closedBall (0 : E4) 1)] F.chart i)
    (hchart₂ : ∀ j, K.chart (e₂ j) =ᶠ[𝓝ˢ (closedBall (0 : E4) 1)] G.chart j)
    (hS₁ : F.surface.SameGerm G.surface) (hS₂ : G.surface.SameGerm K.surface) :
    F.Isotopic K := by
  refine Filling.isotopic_of_sameGerm F K (e₁.trans e₂) (fun i => ?_) (fun i => ?_)
    (hS₁.trans hS₂)
  · exact (htag₂ (e₁ i)).trans (htag₁ i)
  · exact (hchart₂ (e₁ i)).trans (hchart₁ i)

end ManifoldRegularPatches

end GermsAndRegularPatches

/-! ### Section 2: Intrinsic Normal Framing Algebra & Common-Surface Transverse Charts -/

section NormalFramingAndCommonSurface

variable {W : Type} [TopologicalSpace W] [ChartedSpace E4 W] [IsManifold (𝓡 4) ∞ W]

/-- The intrinsic normal space of a covered regular patch has real dimension `2`. -/
theorem finrank_normalSpace_ofCover {S : SurfaceData W} (P : RegularPatch S)
    (hcover : S.carrier ⊆ P.domain) (x : S.carrier) :
    letI := P.chartedSpaceOfCover hcover
    haveI := P.isManifoldOfCover hcover
    Module.finrank ℝ ((P.embeddingOfCover hcover).isImmersion.NormalSpace x (by simp)) = 2 := by
  let := P.chartedSpaceOfCover hcover
  have := P.isManifoldOfCover hcover
  exact (P.normalFramingOfCover hcover x).toLinearEquiv.finrank_eq.trans (by simp)

omit [IsManifold (𝓡 4) ∞ W] in
/-- The tangent space of a covered regular patch has real dimension `2`. -/
theorem finrank_tangentSpace_ofCover {S : SurfaceData W} (P : RegularPatch S)
    (hcover : S.carrier ⊆ P.domain) (x : S.carrier) :
    letI := P.chartedSpaceOfCover hcover
    Module.finrank ℝ (TangentSpace 𝓘(ℝ, Fin 2 → ℝ) x) = 2 := by
  let := P.chartedSpaceOfCover hcover
  simp

/-- Uniqueness of the intrinsic normal framing: any continuous linear equivalence from the
intrinsic normal space to `E2` reading ambient vectors through `mfderiv S.f` equals
`normalFramingOfCover`. -/
theorem normalFramingOfCover_unique {S : SurfaceData W} (P : RegularPatch S)
    (hcover : S.carrier ⊆ P.domain) (x : S.carrier) :
    letI := P.chartedSpaceOfCover hcover
    haveI := P.isManifoldOfCover hcover
    ∀ e : (P.embeddingOfCover hcover).isImmersion.NormalSpace x (by simp) ≃L[ℝ] E2,
      (∀ v : TangentSpace (𝓡 4) ((P.embeddingOfCover hcover) x),
        e ((P.embeddingOfCover hcover).isImmersion.normalClass x (by simp) v) =
          mfderiv (𝓡 4) 𝓘(ℝ, E2) S.f ((P.embeddingOfCover hcover) x) v) →
      e = P.normalFramingOfCover hcover x := by
  let := P.chartedSpaceOfCover hcover
  have := P.isManifoldOfCover hcover
  intro e he
  refine ContinuousLinearEquiv.ext (funext fun w => ?_)
  obtain ⟨v, rfl⟩ := (P.embeddingOfCover hcover).isImmersion.normalClass_surjective x (by simp) w
  exact (he v).trans (P.normalFramingOfCover_normalClass hcover x v).symm

/-- Every vector tangent to the surface has zero image under the intrinsic normal framing. -/
theorem normalFramingOfCover_comp_mfderiv_eq_zero {S : SurfaceData W} (P : RegularPatch S)
    (hcover : S.carrier ⊆ P.domain) (x : S.carrier) :
    letI := P.chartedSpaceOfCover hcover
    haveI := P.isManifoldOfCover hcover
    ∀ u : TangentSpace 𝓘(ℝ, Fin 2 → ℝ) x,
      P.normalFramingOfCover hcover x
        ((P.embeddingOfCover hcover).isImmersion.normalClass x (by simp)
          (mfderiv 𝓘(ℝ, Fin 2 → ℝ) (𝓡 4) (P.embeddingOfCover hcover) x u)) = 0 := by
  let := P.chartedSpaceOfCover hcover
  have := P.isManifoldOfCover hcover
  intro u
  rw [P.normalFramingOfCover_normalClass hcover x]
  have hmem : mfderiv 𝓘(ℝ, Fin 2 → ℝ) (𝓡 4) (Subtype.val : S.carrier → W) x u ∈
      (mfderiv (𝓡 4) 𝓘(ℝ, E2) S.f (x : W)).ker := by
    rw [← P.range_mfderivOfCover hcover x]
    exact ⟨u, rfl⟩
  have hEq : (P.embeddingOfCover hcover : S.carrier → W) = Subtype.val :=
    P.coe_embeddingOfCover hcover
  revert hEq
  generalize (P.embeddingOfCover hcover : S.carrier → W) = emb
  rintro rfl
  exact hmem

/-- Ambient tangent vectors map to the same normal coordinates under `normalFramingOfCover` across
any germ equivalence `S.SameGerm T`. -/
theorem normalFramingOfCover_sameGerm_readout {S T : SurfaceData W} (h : S.SameGerm T)
    (P : RegularPatch S) (hP : S.carrier ⊆ P.domain)
    (Q : RegularPatch T) (hQ : T.carrier ⊆ Q.domain) (x : S.carrier) :
    letI := P.chartedSpaceOfCover hP
    letI := Q.chartedSpaceOfCover hQ
    haveI := P.isManifoldOfCover hP
    haveI := Q.isManifoldOfCover hQ
    ∀ v : TangentSpace (𝓡 4) (x : W),
      P.normalFramingOfCover hP x
        ((P.embeddingOfCover hP).isImmersion.normalClass x (by simp)
          (cast (congrArg (TangentSpace (𝓡 4)) (congrFun (P.coe_embeddingOfCover hP) x).symm) v)) =
      Q.normalFramingOfCover hQ ⟨x.val, h.1 ▸ x.property⟩
        ((Q.embeddingOfCover hQ).isImmersion.normalClass ⟨x.val, h.1 ▸ x.property⟩ (by simp)
          (cast (congrArg (TangentSpace (𝓡 4))
            (congrFun (Q.coe_embeddingOfCover hQ) ⟨x.val, h.1 ▸ x.property⟩).symm) v)) := by
  let := P.chartedSpaceOfCover hP
  let := Q.chartedSpaceOfCover hQ
  have := P.isManifoldOfCover hP
  have := Q.isManifoldOfCover hQ
  intro v
  rw [P.normalFramingOfCover_normalClass hP x,
    Q.normalFramingOfCover_normalClass hQ ⟨x.val, h.1 ▸ x.property⟩]
  have hS : ∀ (y : W) (hy : (x : W) = y),
      mfderiv (𝓡 4) 𝓘(ℝ, E2) S.f y (cast (congrArg (TangentSpace (𝓡 4)) hy) v) =
        mfderiv (𝓡 4) 𝓘(ℝ, E2) S.f (x : W) v := by
    rintro _ rfl; rfl
  have hT : ∀ (y : W) (hy : (x : W) = y),
      mfderiv (𝓡 4) 𝓘(ℝ, E2) T.f y (cast (congrArg (TangentSpace (𝓡 4)) hy) v) =
        mfderiv (𝓡 4) 𝓘(ℝ, E2) T.f (x : W) v := by
    rintro _ rfl; rfl
  rw [hS _ (congrFun (P.coe_embeddingOfCover hP) x).symm,
    hT _ (congrFun (Q.coe_embeddingOfCover hQ) ⟨x.val, h.1 ▸ x.property⟩).symm]
  exact congrArg (fun D => D v) (h.mfderiv_eq x.property)

/-- The smooth normal bundle trivialization `normalBundleFramingOfCover` is a local diffeomorphism
on the total space of the intrinsic normal bundle. -/
theorem normalBundleFramingOfCover_isLocalDiffeomorph {S : SurfaceData W}
    (P : RegularPatch S) (hcover : S.carrier ⊆ P.domain) :
    letI := P.chartedSpaceOfCover hcover
    haveI := P.isManifoldOfCover hcover
    let f := P.embeddingOfCover hcover
    letI := f.instTopologicalSpaceNormalBundle (K := E2) (by simp)
    letI := f.normalSpaceFiberBundle (by simp) (P := E2) (by simp)
    IsLocalDiffeomorph ((𝓘(ℝ, Fin 2 → ℝ)).prod 𝓘(ℝ, E2)) ((𝓘(ℝ, Fin 2 → ℝ)).prod 𝓘(ℝ, E2)) ∞
      (P.normalBundleFramingOfCover hcover) := by
  let := P.chartedSpaceOfCover hcover
  have := P.isManifoldOfCover hcover
  let f := P.embeddingOfCover hcover
  let := f.instTopologicalSpaceNormalBundle (K := E2) (by simp)
  let := f.normalSpaceFiberBundle (by simp) (P := E2) (by simp)
  exact (P.normalBundleFramingOfCover hcover).isLocalDiffeomorph

omit [IsManifold (𝓡 4) ∞ W] in
/-- `TransverseCommonSurface` is invariant under `SameGerm` at every carrier point. -/
theorem sameGerm_transverseCommonSurface_iff {S T : SurfaceData W} (h : S.SameGerm T)
    (normal : W → E2) {x : W} (hx : x ∈ S.carrier) :
    TransverseCommonSurface S normal x ↔ TransverseCommonSurface T normal x := by
  have hprod : (fun y => (S.f y, normal y)) =ᶠ[𝓝 x] (fun y => (T.f y, normal y)) :=
    (h.2.filter_mono (nhds_le_nhdsSet hx)).mono fun _ hy => Prod.ext hy rfl
  rw [TransverseCommonSurface, TransverseCommonSurface, hprod.mfderiv_eq]
  exact Iff.rfl

/-- Restrict a `CommonSurfaceChart` to any open ambient subset `U`. -/
def commonSurfaceChartRestrictOpen {S : SurfaceData W} {normal : W → E2}
    (C : CommonSurfaceChart S normal) (U : TopologicalSpace.Opens W) :
    CommonSurfaceChart S normal where
  coordinates := C.coordinates.restrOpen U U.isOpen
  read _ hy := by
    simpa only [PartialDiffeomorph.coe_restrOpen] using
      C.read ((PartialDiffeomorph.restrOpen_source C.coordinates U.isOpen ▸ hy).1)

omit [IsManifold (𝓡 4) ∞ W] in
/-- The source of a restricted `CommonSurfaceChart` is the intersection with `U`. -/
@[simp] theorem commonSurfaceChartRestrictOpen_source {S : SurfaceData W} {normal : W → E2}
    (C : CommonSurfaceChart S normal) (U : TopologicalSpace.Opens W) :
    (commonSurfaceChartRestrictOpen C U).coordinates.source = C.coordinates.source ∩ U :=
  PartialDiffeomorph.restrOpen_source C.coordinates U.isOpen

omit [IsManifold (𝓡 4) ∞ W] in
/-- Transport a `CommonSurfaceChart S normal` across `S.SameGerm T`, shrinking its source to an
open neighbourhood of `S.carrier` where `S.f = T.f`. -/
theorem exists_commonSurfaceChart_sameGerm {S T : SurfaceData W} (h : S.SameGerm T)
    {normal : W → E2} (C : CommonSurfaceChart S normal) :
    ∃ C' : CommonSurfaceChart T normal,
      C'.coordinates.source ⊆ C.coordinates.source ∧
      C.coordinates.source ∩ S.carrier ⊆ C'.coordinates.source ∧
      ∀ x ∈ C'.coordinates.source, C'.coordinates x = C.coordinates x := by
  obtain ⟨U, hSU, hEq⟩ := sameGerm_exists_open_eq h
  refine ⟨{ coordinates := C.coordinates.restrOpen U U.isOpen
            read := fun y hy => by
              have hy' : y ∈ C.coordinates.source ∩ U :=
                PartialDiffeomorph.restrOpen_source C.coordinates U.isOpen ▸ hy
              rw [PartialDiffeomorph.coe_restrOpen]
              change (T.f y, normal y) = C.coordinates y
              rw [← hEq hy'.2]
              exact C.read hy'.1 },
    fun _ hy => (PartialDiffeomorph.restrOpen_source C.coordinates U.isOpen ▸ hy).1,
    fun y hy => by
      rw [PartialDiffeomorph.restrOpen_source]
      exact ⟨hy.1, hSU hy.2⟩,
    fun x _ => by simp only [PartialDiffeomorph.coe_restrOpen]⟩

omit [IsManifold (𝓡 4) ∞ W] in
/-- Every point in the source of a `CommonSurfaceChart` is a `TransverseCommonSurface` point. -/
theorem commonSurfaceChart_transverse {S : SurfaceData W} {normal : W → E2}
    (C : CommonSurfaceChart S normal) {x : W} (hx : x ∈ C.coordinates.source) :
    TransverseCommonSurface S normal x := by
  have hloc : IsLocalDiffeomorphAt (𝓡 4) (𝓘(ℝ, E2).prod 𝓘(ℝ, E2)) ∞
      (fun y => (S.f y, normal y)) x :=
    TauCeti.isLocalDiffeomorphAt_of_eqOn hx C.read
  exact (hloc.isInvertible_mfderiv (by simp)).surjective

omit [IsManifold (𝓡 4) ∞ W] in
/-- Both the defining germ `S.f` and the common-surface normal map `normal` are smooth on the
source of any `CommonSurfaceChart`. -/
theorem commonSurfaceChart_contMDiffAt {S : SurfaceData W} {normal : W → E2}
    (C : CommonSurfaceChart S normal) {x : W} (hx : x ∈ C.coordinates.source) :
    ContMDiffAt (𝓡 4) 𝓘(ℝ, E2) ∞ S.f x ∧ ContMDiffAt (𝓡 4) 𝓘(ℝ, E2) ∞ normal x := by
  have hloc : IsLocalDiffeomorphAt (𝓡 4) (𝓘(ℝ, E2).prod 𝓘(ℝ, E2)) ∞
      (fun y => (S.f y, normal y)) x :=
    TauCeti.isLocalDiffeomorphAt_of_eqOn hx C.read
  have hsm := hloc.contMDiffAt
  exact ⟨(contMDiff_fst (I := 𝓘(ℝ, E2)) (J := 𝓘(ℝ, E2))).contMDiffAt.comp x hsm,
    (contMDiff_snd (I := 𝓘(ℝ, E2)) (J := 𝓘(ℝ, E2))).contMDiffAt.comp x hsm⟩

omit [IsManifold (𝓡 4) ∞ W] in
/-- The defining germ `S.f` is regular (a submersion) at every point in the source of a
`CommonSurfaceChart`. -/
theorem commonSurfaceChart_isRegularPoint_f {S : SurfaceData W} {normal : W → E2}
    (C : CommonSurfaceChart S normal) {x : W} (hx : x ∈ C.coordinates.source) :
    IsRegularPoint (𝓡 4) 𝓘(ℝ, E2) S.f x := by
  have hsm := commonSurfaceChart_contMDiffAt C hx
  have hprod : ContMDiffAt (𝓡 4) (𝓘(ℝ, E2).prod 𝓘(ℝ, E2)) ∞ (fun y => (S.f y, normal y)) x :=
    hsm.1.prodMk hsm.2
  have hcomp := mfderiv_comp x
    ((contMDiff_fst (n := ∞) (I := 𝓘(ℝ, E2)) (J := 𝓘(ℝ, E2))).contMDiffAt.mdifferentiableAt
      (by simp))
    (hprod.mdifferentiableAt (by simp))
  change mfderiv (𝓡 4) 𝓘(ℝ, E2) S.f x = _ at hcomp
  rw [isRegularPoint_iff, hcomp, ContinuousLinearMap.coe_comp]
  have hfst : Function.Surjective
      (mfderiv (𝓘(ℝ, E2).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) Prod.fst (S.f x, normal x)) := by
    intro v
    refine ⟨(v, 0), ?_⟩
    rw [mfderiv_fst]
    rfl
  exact hfst.comp (commonSurfaceChart_transverse C hx)

omit [IsManifold (𝓡 4) ∞ W] in
/-- The common-surface normal map `normal` is regular (a submersion) at every point in the source
of a `CommonSurfaceChart`. -/
theorem commonSurfaceChart_isRegularPoint_normal {S : SurfaceData W} {normal : W → E2}
    (C : CommonSurfaceChart S normal) {x : W} (hx : x ∈ C.coordinates.source) :
    IsRegularPoint (𝓡 4) 𝓘(ℝ, E2) normal x := by
  have hsm := commonSurfaceChart_contMDiffAt C hx
  have hprod : ContMDiffAt (𝓡 4) (𝓘(ℝ, E2).prod 𝓘(ℝ, E2)) ∞ (fun y => (S.f y, normal y)) x :=
    hsm.1.prodMk hsm.2
  have hcomp := mfderiv_comp x
    ((contMDiff_snd (n := ∞) (I := 𝓘(ℝ, E2)) (J := 𝓘(ℝ, E2))).contMDiffAt.mdifferentiableAt
      (by simp))
    (hprod.mdifferentiableAt (by simp))
  change mfderiv (𝓡 4) 𝓘(ℝ, E2) normal x = _ at hcomp
  rw [isRegularPoint_iff, hcomp, ContinuousLinearMap.coe_comp]
  have hsnd : Function.Surjective
      (mfderiv (𝓘(ℝ, E2).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) Prod.snd (S.f x, normal x)) := by
    intro v
    refine ⟨(0, v), ?_⟩
    rw [mfderiv_snd]
    rfl
  exact hsnd.comp (commonSurfaceChart_transverse C hx)

/-- A `CommonSurfaceChart` whose source avoids extraneous zeros canonically produces a
`RegularPatch S` on `C.coordinates.source`. -/
def commonSurfaceChartToRegularPatch {S : SurfaceData W} {normal : W → E2}
    (C : CommonSurfaceChart S normal)
    (hcarrier : ∀ x ∈ C.coordinates.source, S.f x = 0 ↔ x ∈ S.carrier) :
    RegularPatch S where
  domain := ⟨C.coordinates.source, C.coordinates.open_source⟩
  zero_iff x := hcarrier x.val x.property
  smooth x := (commonSurfaceChart_contMDiffAt C x.property).1
  regular x _ := commonSurfaceChart_isRegularPoint_f C x.property

/-- At any transverse common-surface point of a covered regular patch, the restriction of
`mfderiv normal` to the surface tangent plane is a linear isomorphism `TangentSpace x ≃ E2`. -/
theorem commonSurfaceChart_mfderiv_normal_on_tangent_bijective {S : SurfaceData W}
    (P : RegularPatch S) (hcover : S.carrier ⊆ P.domain)
    {normal : W → E2} (C : CommonSurfaceChart S normal)
    (x : WithAtlas S.carrier (P.chartedSpaceOfCover hcover))
    (hx : (x.toVal : W) ∈ C.coordinates.source) :
    Function.Bijective
      ((mfderiv (𝓡 4) 𝓘(ℝ, E2) normal (x.toVal : W)).comp
        (mfderiv 𝓘(ℝ, Fin 2 → ℝ) (𝓡 4)
          (fun y : WithAtlas S.carrier (P.chartedSpaceOfCover hcover) => (y.toVal : W)) x)) := by
  have := isManifold_withAtlas (P.isManifoldOfCover hcover)
  have hsm := commonSurfaceChart_contMDiffAt C hx
  have ht := commonSurfaceChart_transverse C hx
  have hprod : ContMDiffAt (𝓡 4) (𝓘(ℝ, E2).prod 𝓘(ℝ, E2)) ∞ (fun y => (S.f y, normal y))
      (x.toVal : W) := hsm.1.prodMk hsm.2
  have hfst : ∀ v, (mfderiv (𝓡 4) (𝓘(ℝ, E2).prod 𝓘(ℝ, E2))
      (fun y => (S.f y, normal y)) (x.toVal : W) v).1 =
        mfderiv (𝓡 4) 𝓘(ℝ, E2) S.f (x.toVal : W) v := by
    intro v
    have hc := mfderiv_comp (x.toVal : W)
      ((contMDiff_fst (n := ∞) (I := 𝓘(ℝ, E2)) (J := 𝓘(ℝ, E2))).contMDiffAt.mdifferentiableAt
        (by simp))
      (hprod.mdifferentiableAt (by simp))
    change mfderiv (𝓡 4) 𝓘(ℝ, E2) S.f (x.toVal : W) = _ at hc
    rw [hc, ContinuousLinearMap.comp_apply, mfderiv_fst]
    rfl
  have hsnd : ∀ v, (mfderiv (𝓡 4) (𝓘(ℝ, E2).prod 𝓘(ℝ, E2))
      (fun y => (S.f y, normal y)) (x.toVal : W) v).2 =
        mfderiv (𝓡 4) 𝓘(ℝ, E2) normal (x.toVal : W) v := by
    intro v
    have hc := mfderiv_comp (x.toVal : W)
      ((contMDiff_snd (n := ∞) (I := 𝓘(ℝ, E2)) (J := 𝓘(ℝ, E2))).contMDiffAt.mdifferentiableAt
        (by simp))
      (hprod.mdifferentiableAt (by simp))
    change mfderiv (𝓡 4) 𝓘(ℝ, E2) normal (x.toVal : W) = _ at hc
    rw [hc, ContinuousLinearMap.comp_apply, mfderiv_snd]
    rfl
  have hrange : (mfderiv 𝓘(ℝ, Fin 2 → ℝ) (𝓡 4)
      (fun y : WithAtlas S.carrier (P.chartedSpaceOfCover hcover) => (y.toVal : W)) x).range =
        (mfderiv (𝓡 4) 𝓘(ℝ, E2) S.f (x.toVal : W)).ker :=
    P.range_mfderivOfCover hcover x.toVal
  have hsurj : Function.Surjective
      ((mfderiv (𝓡 4) 𝓘(ℝ, E2) normal (x.toVal : W)).comp
        (mfderiv 𝓘(ℝ, Fin 2 → ℝ) (𝓡 4)
          (fun y : WithAtlas S.carrier (P.chartedSpaceOfCover hcover) => (y.toVal : W)) x)) := by
    intro w
    obtain ⟨v, hv⟩ := ht (0, w)
    have hker : v ∈ (mfderiv (𝓡 4) 𝓘(ℝ, E2) S.f (x.toVal : W)).ker := by
      rw [LinearMap.mem_ker]
      exact (hfst v).symm.trans (congrArg Prod.fst hv)
    obtain ⟨u, hu⟩ := hrange.symm ▸ hker
    change mfderiv 𝓘(ℝ, Fin 2 → ℝ) (𝓡 4)
      (fun y : WithAtlas S.carrier (P.chartedSpaceOfCover hcover) => (y.toVal : W)) x u = v at hu
    exact ⟨u, by
      change mfderiv (𝓡 4) 𝓘(ℝ, E2) normal (x.toVal : W)
        (mfderiv 𝓘(ℝ, Fin 2 → ℝ) (𝓡 4)
          (fun y : WithAtlas S.carrier (P.chartedSpaceOfCover hcover) => (y.toVal : W)) x u) = w
      rw [hu, ← hsnd v, hv]⟩
  have hfin : Module.finrank ℝ (TangentSpace 𝓘(ℝ, Fin 2 → ℝ) x) = Module.finrank ℝ E2 := by simp
  have hinj : Function.Injective
      ((mfderiv (𝓡 4) 𝓘(ℝ, E2) normal (x.toVal : W)).comp
        (mfderiv 𝓘(ℝ, Fin 2 → ℝ) (𝓡 4)
          (fun y : WithAtlas S.carrier (P.chartedSpaceOfCover hcover) => (y.toVal : W)) x)) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin (f :=
      ((mfderiv (𝓡 4) 𝓘(ℝ, E2) normal (x.toVal : W)).comp
        (mfderiv 𝓘(ℝ, Fin 2 → ℝ) (𝓡 4)
          (fun y : WithAtlas S.carrier (P.chartedSpaceOfCover hcover) => (y.toVal : W))
          x)).toLinearMap)).mpr hsurj
  exact ⟨hinj, hsurj⟩

omit [IsManifold (𝓡 4) ∞ W] in
/-- The trace of the empty normal sector has empty carrier. -/
@[simp] theorem commonSurfaceChart_trace_empty {S : SurfaceData W} {normal : W → E2}
    (C : CommonSurfaceChart S normal) : (C.trace ∅).carrier = ∅ := by
  ext x
  simp [CommonSurfaceChart.trace]

omit [IsManifold (𝓡 4) ∞ W] in
/-- The trace of the universal normal sector is the whole carrier within `C.coordinates.source`. -/
@[simp] theorem commonSurfaceChart_trace_univ {S : SurfaceData W} {normal : W → E2}
    (C : CommonSurfaceChart S normal) :
    (C.trace univ).carrier = C.coordinates.source ∩ S.carrier := by
  ext x
  simp [CommonSurfaceChart.trace]

omit [IsManifold (𝓡 4) ∞ W] in
/-- Sector trace is monotone with respect to normal-sector inclusion. -/
theorem commonSurfaceChart_trace_mono {S : SurfaceData W} {normal : W → E2}
    (C : CommonSurfaceChart S normal) {A B : Set E2} (hAB : A ⊆ B) :
    (C.trace A).carrier ⊆ (C.trace B).carrier :=
  fun _ hx => ⟨hx.1, hx.2.1, hAB hx.2.2⟩

omit [IsManifold (𝓡 4) ∞ W] in
/-- Sector trace preserves binary intersections of normal sectors. -/
theorem commonSurfaceChart_trace_inter_carrier {S : SurfaceData W} {normal : W → E2}
    (C : CommonSurfaceChart S normal) (A B : Set E2) :
    (C.trace (A ∩ B)).carrier = (C.trace A).carrier ∩ (C.trace B).carrier := by
  ext x
  simp only [CommonSurfaceChart.trace, mem_ofPred_eq, mem_inter_iff]
  tauto

omit [IsManifold (𝓡 4) ∞ W] in
/-- Sector trace preserves set differences of normal sectors. -/
theorem commonSurfaceChart_trace_sdiff_carrier {S : SurfaceData W} {normal : W → E2}
    (C : CommonSurfaceChart S normal) (A B : Set E2) :
    (C.trace (A \ B)).carrier = (C.trace A).carrier \ (C.trace B).carrier := by
  ext x
  simp only [CommonSurfaceChart.trace, mem_ofPred_eq, Set.mem_sdiff]
  tauto

omit [IsManifold (𝓡 4) ∞ W] in
/-- Three-cap sector reassociation preserves the complete defining germ `SameGerm`. -/
theorem commonSurfaceChart_sameGerm_trace_threeCaps {S : SurfaceData W} {normal : W → E2}
    (C : CommonSurfaceChart S normal) (A B D : Set E2) :
    (C.trace ((A ∪ B) ∪ D)).SameGerm (C.trace (A ∪ (B ∪ D))) := by
  rw [C.trace_threeCaps A B D]

omit [IsManifold (𝓡 4) ∞ W] in
/-- A `CommonSurfaceChart` contains at most one common point where `S.f = 0` and `normal = 0`. -/
theorem commonSurfaceChart_subsingleton_commonPoints {S : SurfaceData W} {normal : W → E2}
    (C : CommonSurfaceChart S normal) (hzero : ∀ y ∈ S.carrier, S.f y = 0) :
    Subsingleton {x : W // x ∈ C.coordinates.source ∧ x ∈ S.carrier ∧ normal x = 0} :=
  ⟨fun ⟨x, hx⟩ ⟨y, hy⟩ => Subtype.ext
    (C.commonPoint_unique hx.1 hy.1 (hzero x hx.2.1) (hzero y hy.2.1) hx.2.2 hy.2.2)⟩

omit [ChartedSpace E4 W] [IsManifold (𝓡 4) ∞ W] in
/-- Germ-equivalent surfaces have identical common-surface intersection loci. -/
theorem sameGerm_commonSurface_intersection_eq {S T : SurfaceData W} (h : S.SameGerm T)
    (normal : W → E2) :
    {x | x ∈ S.carrier ∧ normal x = 0} = {x | x ∈ T.carrier ∧ normal x = 0} := by
  rw [h.1]

/-- Finiteness of a compact transverse common-surface intersection is invariant under `SameGerm`. -/
theorem sameGerm_finite_commonSurface_intersection {S T : SurfaceData W} {hole : Set W}
    (h : S.SameGerm T) (hS : IsFramedSurface S hole) (normal : W → E2)
    (hn : ContMDiff (𝓡 4) 𝓘(ℝ, E2) ∞ normal)
    (hc : IsCompact {x | x ∈ S.carrier ∧ normal x = 0})
    (ht : ∀ x ∈ S.carrier, normal x = 0 → TransverseCommonSurface S normal x) :
    {x | x ∈ T.carrier ∧ normal x = 0}.Finite := by
  rw [← sameGerm_commonSurface_intersection_eq h normal]
  exact finite_commonSurface_intersection S hS normal hn hc ht

/-- Bundled local and global transverse common-surface data for a framed surface `S` and normal
map `normal` on a compact intersection locus (Paper F l.700–713). -/
structure CommonSurfaceGermPackage (S : SurfaceData W) (hole : Set W) (normal : W → E2) where
  /-- Framed-surface regularity of `S` away from `hole`. -/
  isFramed : IsFramedSurface S hole
  /-- Smoothness of the common-surface defining map. -/
  smooth_normal : ContMDiff (𝓡 4) 𝓘(ℝ, E2) ∞ normal
  /-- Compactness of the common-surface intersection locus. -/
  isCompact_inter : IsCompact {x | x ∈ S.carrier ∧ normal x = 0}
  /-- Transversality at every intersection point. -/
  transverse : ∀ x ∈ S.carrier, normal x = 0 → TransverseCommonSurface S normal x
  /-- Finiteness of the common-surface intersection locus. -/
  finite_inter : {x | x ∈ S.carrier ∧ normal x = 0}.Finite
  /-- Simultaneous straightening chart around every intersection point. -/
  chartAt : ∀ x, x ∈ S.carrier → normal x = 0 →
    {C : CommonSurfaceChart S normal // x ∈ C.coordinates.source}

/-- Construct a `CommonSurfaceGermPackage` from framed-surface and transversality hypotheses. -/
def CommonSurfaceGermPackage.mkOfTransverse {S : SurfaceData W} {hole : Set W}
    (hS : IsFramedSurface S hole) (normal : W → E2)
    (hn : ContMDiff (𝓡 4) 𝓘(ℝ, E2) ∞ normal)
    (hc : IsCompact {x | x ∈ S.carrier ∧ normal x = 0})
    (ht : ∀ x ∈ S.carrier, normal x = 0 → TransverseCommonSurface S normal x) :
    CommonSurfaceGermPackage S hole normal where
  isFramed := hS
  smooth_normal := hn
  isCompact_inter := hc
  transverse := ht
  finite_inter := finite_commonSurface_intersection S hS normal hn hc ht
  chartAt x hxs hxn :=
    let hU := hS.exists_open_germ
    let hC := exists_commonSurfaceChart S normal hU.choose_spec.1
      (hU.choose_spec.2.1 hxs)
      (fun y hy => (hU.choose_spec.2.2 y hy).1.contMDiffWithinAt)
      hn.contMDiffOn (ht x hxs hxn)
    ⟨hC.choose, hC.choose_spec.1⟩

/-- Transport a `CommonSurfaceGermPackage` across a germ equivalence `S.SameGerm T`. -/
def CommonSurfaceGermPackage.transportSameGerm {S T : SurfaceData W} {hole : Set W}
    {normal : W → E2} (pkg : CommonSurfaceGermPackage S hole normal) (h : S.SameGerm T) :
    CommonSurfaceGermPackage T hole normal :=
  CommonSurfaceGermPackage.mkOfTransverse (pkg.isFramed.congr h) normal pkg.smooth_normal
    (sameGerm_commonSurface_intersection_eq h normal ▸ pkg.isCompact_inter)
    (fun x hx hxn => (sameGerm_transverseCommonSurface_iff h normal (h.1.symm ▸ hx)).mp
      (pkg.transverse x (h.1.symm ▸ hx) hxn))

end NormalFramingAndCommonSurface

/-! ### Section 3: Global Regular Continuations & Continuation Functoriality -/

section RegularContinuations

variable {W : Type} [TopologicalSpace W] [ChartedSpace E4 W] [IsManifold (𝓡 4) ∞ W]

omit [IsManifold (𝓡 4) ∞ W] in
/-- The original surface carrier sits inside its uncut continued sheet. -/
theorem regularContinuation_carrier_subset_sheet {S : SurfaceData W} {hole : Set W}
    (C : RegularContinuation S hole) : S.carrier ⊆ C.sheet.carrier := fun x hx =>
  ⟨((C.carrier_iff x).mp hx).1, ((C.carrier_iff x).mp hx).2.1⟩

omit [IsManifold (𝓡 4) ∞ W] in
/-- A regular continuation forces the original carrier to be disjoint from `hole`. -/
theorem regularContinuation_disjoint_hole {S : SurfaceData W} {hole : Set W}
    (C : RegularContinuation S hole) : Disjoint S.carrier hole :=
  Set.disjoint_left.mpr fun x hx => ((C.carrier_iff x).mp hx).2.2

/-- Restrict a `RegularContinuation` to a smaller open neighbourhood `U` still covering
`S.carrier`. -/
def regularContinuationRestrict {S : SurfaceData W} {hole : Set W}
    (C : RegularContinuation S hole) (U : TopologicalSpace.Opens W)
    (hSU : S.carrier ⊆ U) : RegularContinuation S hole where
  domain := C.domain ⊓ U
  cover _ hx := ⟨C.cover hx, hSU hx⟩
  smooth x := C.smooth ⟨x.val, x.property.1⟩
  regular x := C.regular ⟨x.val, x.property.1⟩
  carrier_iff x := ⟨fun hx => ⟨⟨C.cover hx, hSU hx⟩, ((C.carrier_iff x).mp hx).2.1,
      ((C.carrier_iff x).mp hx).2.2⟩,
    fun hx => (C.carrier_iff x).mpr ⟨hx.1.1, hx.2.1, hx.2.2⟩⟩

/-- Intersect two `RegularContinuation`s of the same surface and hole set. -/
def regularContinuationInter {S : SurfaceData W} {hole : Set W}
    (C₁ C₂ : RegularContinuation S hole) : RegularContinuation S hole :=
  regularContinuationRestrict C₁ C₂.domain C₂.cover

omit [IsManifold (𝓡 4) ∞ W] in
/-- The continued sheet of an intersection continuation is the intersection of the two sheets. -/
theorem regularContinuationInter_sheet_carrier {S : SurfaceData W} {hole : Set W}
    (C₁ C₂ : RegularContinuation S hole) :
    (regularContinuationInter C₁ C₂).sheet.carrier = C₁.sheet.carrier ∩ C₂.sheet.carrier := by
  ext x
  simp only [regularContinuationInter, regularContinuationRestrict, RegularContinuation.sheet,
    mem_ofPred_eq, mem_inter_iff]
  change ((x ∈ C₁.domain ∧ x ∈ C₂.domain) ∧ S.f x = 0) ↔
    (x ∈ C₁.domain ∧ S.f x = 0) ∧ (x ∈ C₂.domain ∧ S.f x = 0)
  tauto

/-- A covering `RegularPatch` for a closed framed surface (`hole = ∅`) canonically produces a
`RegularContinuation S ∅` whose sheet carrier equals `S.carrier`. -/
theorem exists_regularContinuation_of_coveringPatch {S : SurfaceData W} (P : RegularPatch S)
    (hcover : S.carrier ⊆ P.domain) (hclosed : IsClosed S.carrier) :
    ∃ C : RegularContinuation S ∅, C.sheet.carrier = S.carrier := by
  obtain ⟨C⟩ := exists_regularContinuation
    (isFramedSurface_of_covering_regularPatch P hcover hclosed)
  refine ⟨C, ?_⟩
  simpa only [Set.sdiff_empty] using C.carrier_eq.symm

omit [IsManifold (𝓡 4) ∞ W] in
/-- Transport a `RegularContinuation S hole` across `h : S.SameGerm T` by restricting to an open
neighbourhood of `S.carrier` where `S.f = T.f`. -/
theorem exists_regularContinuation_sameGerm {S T : SurfaceData W} {hole : Set W}
    (h : S.SameGerm T) (C : RegularContinuation S hole) :
    ∃ C' : RegularContinuation T hole,
      (C'.domain : Set W) ⊆ C.domain ∧
      C'.sheet.carrier ⊆ C.sheet.carrier := by
  obtain ⟨U, hSU, hEq⟩ := sameGerm_exists_open_eq h
  have hEqNhds : ∀ x ∈ U, S.f =ᶠ[𝓝 x] T.f := fun x hx =>
    Filter.eventuallyEq_iff_exists_mem.mpr ⟨U, U.isOpen.mem_nhds hx, hEq⟩
  refine ⟨{ domain := C.domain ⊓ U
            cover := fun x hx => ⟨C.cover (h.1.symm ▸ hx), hSU (h.1.symm ▸ hx)⟩
            smooth := fun x =>
              (C.smooth ⟨x.val, x.property.1⟩).congr_of_eventuallyEq
                (hEqNhds x x.property.2).symm
            regular := fun x => by
              have hmf : mfderiv (𝓡 4) 𝓘(ℝ, E2) S.f x = mfderiv (𝓡 4) 𝓘(ℝ, E2) T.f x :=
                (hEqNhds x x.property.2).mfderiv_eq
              rw [isRegularPoint_iff, ← hmf]
              exact isRegularPoint_iff.mp (C.regular ⟨x.val, x.property.1⟩)
            carrier_iff := fun x => by
              rw [← h.1]
              refine ⟨fun hx => ⟨⟨C.cover hx, hSU hx⟩, ?_, ((C.carrier_iff x).mp hx).2.2⟩,
                fun hx => (C.carrier_iff x).mpr
                  ⟨hx.1.1, (hEq hx.1.2).trans hx.2.1, hx.2.2⟩⟩
              exact (hEq (hSU hx)).symm.trans ((C.carrier_iff x).mp hx).2.1 },
    fun _ hx => hx.1, fun x hx => ⟨hx.1.1, (hEq hx.1.2).trans hx.2⟩⟩

/-- Restricting a `RegularContinuation` away from `closure hole` gives an interior `RegularPatch`
covering all points of `S.carrier \ closure hole`. -/
def regularContinuationToInteriorPatch {S : SurfaceData W} {hole : Set W}
    (C : RegularContinuation S hole) : RegularPatch S where
  domain := C.domain ⊓ ⟨(closure hole)ᶜ, isClosed_closure.isOpen_compl⟩
  zero_iff x := ⟨fun hz => (C.carrier_iff x).mpr
      ⟨x.property.1, hz, fun hh => x.property.2 (subset_closure hh)⟩,
    fun hx => ((C.carrier_iff x).mp hx).2.1⟩
  smooth x := C.smooth ⟨x.val, x.property.1⟩
  regular x _ := C.regular ⟨x.val, x.property.1⟩

omit [IsManifold (𝓡 4) ∞ W] in
/-- The interior regular patch extracted from a continuation covers `S.carrier \ closure hole`. -/
theorem regularContinuationToInteriorPatch_cover {S : SurfaceData W} {hole : Set W}
    (C : RegularContinuation S hole) :
    S.carrier \ closure hole ⊆ (regularContinuationToInteriorPatch C).domain :=
  fun _ hx => ⟨C.cover hx.1, hx.2⟩

/-- Ambient-smoothness characterization for the uncut continued sheet of a `RegularContinuation`. -/
theorem regularContinuation_contMDiffOn_iff_coe {E A X : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace A]
    {J : ModelWithCorners ℝ E A} [TopologicalSpace X] [ChartedSpace A X]
    {S : SurfaceData W} {hole : Set W} (C : RegularContinuation S hole)
    (f : X → WithAtlas C.sheet.carrier C.chartedSpace) (s : Set X) :
    ContMDiffOn J 𝓘(ℝ, Fin 2 → ℝ) ∞ f s ↔
      ContMDiffOn J (𝓡 4) ∞ ((fun y : WithAtlas C.sheet.carrier C.chartedSpace =>
        (y.toVal : W)) ∘ f) s :=
  regularPatch_cover_contMDiffOn_iff_coe C.regularPatch C.sheet_cover f s

/-- The intrinsic normal framing of a `RegularContinuation` at every point of its uncut sheet,
including original input-boundary points. -/
def regularContinuationNormalFraming {S : SurfaceData W} {hole : Set W}
    (C : RegularContinuation S hole) (x : C.sheet.carrier) :
    letI := C.chartedSpace
    haveI := C.isManifold
    (C.regularPatch.embeddingOfCover C.sheet_cover).isImmersion.NormalSpace x (by simp) ≃L[ℝ] E2 :=
  C.regularPatch.normalFramingOfCover C.sheet_cover x

/-- The global smooth normal-bundle trivialization of a `RegularContinuation`, extending smoothly
across every input boundary. -/
def regularContinuationNormalBundleFraming {S : SurfaceData W} {hole : Set W}
    (C : RegularContinuation S hole) :
    letI := C.chartedSpace
    haveI := C.isManifold
    let f := C.regularPatch.embeddingOfCover C.sheet_cover
    letI := f.instTopologicalSpaceNormalBundle (K := E2) (by simp)
    letI := f.normalSpaceFiberBundle (by simp) (P := E2) (by simp)
    Bundle.TotalSpace E2 (fun x => f.isImmersion.NormalSpace x (by simp)) ≃ₘ⟮
      (𝓘(ℝ, Fin 2 → ℝ)).prod 𝓘(ℝ, E2),
      (𝓘(ℝ, Fin 2 → ℝ)).prod 𝓘(ℝ, E2)⟯ (C.sheet.carrier × E2) :=
  C.regularPatch.normalBundleFramingOfCover C.sheet_cover

/-- Inclusion of the intersection sheet of two continuations `C₁, C₂` into `C₁.sheet.carrier`. -/
def regularContinuationInterToLeft {S : SurfaceData W} {hole : Set W}
    (C₁ C₂ : RegularContinuation S hole)
    (x : WithAtlas (regularContinuationInter C₁ C₂).sheet.carrier
      (regularContinuationInter C₁ C₂).chartedSpace) :
    WithAtlas C₁.sheet.carrier C₁.chartedSpace :=
  WithAtlas.ofVal ⟨x.toVal.val, x.toVal.property.1.1, x.toVal.property.2⟩

/-- Inclusion of the intersection sheet of two continuations `C₁, C₂` into `C₂.sheet.carrier`. -/
def regularContinuationInterToRight {S : SurfaceData W} {hole : Set W}
    (C₁ C₂ : RegularContinuation S hole)
    (x : WithAtlas (regularContinuationInter C₁ C₂).sheet.carrier
      (regularContinuationInter C₁ C₂).chartedSpace) :
    WithAtlas C₂.sheet.carrier C₂.chartedSpace :=
  WithAtlas.ofVal ⟨x.toVal.val, x.toVal.property.1.2, x.toVal.property.2⟩

/-- The overlap inclusion `regularContinuationInterToLeft` is smooth. -/
theorem regularContinuationInterToLeft_contMDiff {S : SurfaceData W} {hole : Set W}
    (C₁ C₂ : RegularContinuation S hole) :
    ContMDiff 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ, Fin 2 → ℝ) ∞ (regularContinuationInterToLeft C₁ C₂) := by
  rw [← contMDiffOn_univ, regularContinuation_contMDiffOn_iff_coe C₁, contMDiffOn_univ]
  exact (isSmoothEmbedding_withAtlas (regularContinuationInter C₁ C₂).isSmoothEmbedding).contMDiff

/-- The overlap inclusion `regularContinuationInterToRight` is smooth. -/
theorem regularContinuationInterToRight_contMDiff {S : SurfaceData W} {hole : Set W}
    (C₁ C₂ : RegularContinuation S hole) :
    ContMDiff 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ, Fin 2 → ℝ) ∞ (regularContinuationInterToRight C₁ C₂) := by
  rw [← contMDiffOn_univ, regularContinuation_contMDiffOn_iff_coe C₂, contMDiffOn_univ]
  exact (isSmoothEmbedding_withAtlas (regularContinuationInter C₁ C₂).isSmoothEmbedding).contMDiff

/-- The overlap inclusion `regularContinuationInterToLeft` is a smooth local diffeomorphism. -/
theorem regularContinuationInterToLeft_isLocalDiffeomorph {S : SurfaceData W} {hole : Set W}
    (C₁ C₂ : RegularContinuation S hole) :
    IsLocalDiffeomorph 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ, Fin 2 → ℝ) ∞
      (regularContinuationInterToLeft C₁ C₂) := by
  have := isManifold_withAtlas (regularContinuationInter C₁ C₂).isManifold
  have := isManifold_withAtlas C₁.isManifold
  have hC1sm := (isSmoothEmbedding_withAtlas C₁.isSmoothEmbedding).contMDiff
  have hIntImm := (isSmoothEmbedding_withAtlas
    (regularContinuationInter C₁ C₂).isSmoothEmbedding).isImmersion
  intro x
  have hcomp := mfderiv_comp x (hC1sm.mdifferentiableAt (by simp))
    ((regularContinuationInterToLeft_contMDiff C₁ C₂).mdifferentiableAt (by simp))
  change mfderiv 𝓘(ℝ, Fin 2 → ℝ) (𝓡 4)
    (fun y : WithAtlas (regularContinuationInter C₁ C₂).sheet.carrier
      (regularContinuationInter C₁ C₂).chartedSpace => (y.toVal : W)) x = _ at hcomp
  have hinj : Function.Injective
      (mfderiv 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ, Fin 2 → ℝ) (regularContinuationInterToLeft C₁ C₂) x) := by
    intro v w hvw
    apply hIntImm.mfderiv_injective (by simp) x
    rw [hcomp]
    exact congrArg
      (mfderiv 𝓘(ℝ, Fin 2 → ℝ) (𝓡 4)
        (fun y : WithAtlas C₁.sheet.carrier C₁.chartedSpace => (y.toVal : W))
        (regularContinuationInterToLeft C₁ C₂ x)) hvw
  have hinv : (mfderiv 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ, Fin 2 → ℝ)
      (regularContinuationInterToLeft C₁ C₂) x).IsInvertible := by
    rw [ContinuousLinearMap.isInvertible_iff_injective_of_finrank_eq (by simp)]
    exact hinj
  obtain ⟨e, he⟩ := hinv
  exact TauCeti.isLocalDiffeomorphAt_of_mfderiv_eq
    (regularContinuationInterToLeft_contMDiff C₁ C₂).contMDiffOn isOpen_univ (mem_univ x)
    BoundarylessManifold.isInteriorPoint (by simp) he

/-- The overlap inclusion `regularContinuationInterToRight` is a smooth local diffeomorphism. -/
theorem regularContinuationInterToRight_isLocalDiffeomorph {S : SurfaceData W} {hole : Set W}
    (C₁ C₂ : RegularContinuation S hole) :
    IsLocalDiffeomorph 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ, Fin 2 → ℝ) ∞
      (regularContinuationInterToRight C₁ C₂) := by
  have := isManifold_withAtlas (regularContinuationInter C₁ C₂).isManifold
  have := isManifold_withAtlas C₂.isManifold
  have hC2sm := (isSmoothEmbedding_withAtlas C₂.isSmoothEmbedding).contMDiff
  have hIntImm := (isSmoothEmbedding_withAtlas
    (regularContinuationInter C₁ C₂).isSmoothEmbedding).isImmersion
  intro x
  have hcomp := mfderiv_comp x (hC2sm.mdifferentiableAt (by simp))
    ((regularContinuationInterToRight_contMDiff C₁ C₂).mdifferentiableAt (by simp))
  change mfderiv 𝓘(ℝ, Fin 2 → ℝ) (𝓡 4)
    (fun y : WithAtlas (regularContinuationInter C₁ C₂).sheet.carrier
      (regularContinuationInter C₁ C₂).chartedSpace => (y.toVal : W)) x = _ at hcomp
  have hinj : Function.Injective
      (mfderiv 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ, Fin 2 → ℝ) (regularContinuationInterToRight C₁ C₂) x) := by
    intro v w hvw
    apply hIntImm.mfderiv_injective (by simp) x
    rw [hcomp]
    exact congrArg
      (mfderiv 𝓘(ℝ, Fin 2 → ℝ) (𝓡 4)
        (fun y : WithAtlas C₂.sheet.carrier C₂.chartedSpace => (y.toVal : W))
        (regularContinuationInterToRight C₁ C₂ x)) hvw
  have hinv : (mfderiv 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ, Fin 2 → ℝ)
      (regularContinuationInterToRight C₁ C₂) x).IsInvertible := by
    rw [ContinuousLinearMap.isInvertible_iff_injective_of_finrank_eq (by simp)]
    exact hinj
  obtain ⟨e, he⟩ := hinv
  exact TauCeti.isLocalDiffeomorphAt_of_mfderiv_eq
    (regularContinuationInterToRight_contMDiff C₁ C₂).contMDiffOn isOpen_univ (mem_univ x)
    BoundarylessManifold.isInteriorPoint (by simp) he

/-- For a closed surface (`hole = ∅`), any `RegularContinuation S ∅` is smoothly diffeomorphic
to any covering `RegularPatch S` atlas via the identity on ambient points. -/
def regularContinuationEmptyHoleDiffeomorph {S : SurfaceData W}
    (C : RegularContinuation S ∅) (P : RegularPatch S) (hP : S.carrier ⊆ P.domain) :
    WithAtlas C.sheet.carrier C.chartedSpace ≃ₘ^∞⟮𝓘(ℝ, Fin 2 → ℝ), 𝓘(ℝ, Fin 2 → ℝ)⟯
      WithAtlas S.carrier (P.chartedSpaceOfCover hP) where
  toFun x := WithAtlas.ofVal
    ⟨x.toVal.val, (C.carrier_iff x.toVal.val).mpr
      ⟨x.toVal.property.1, x.toVal.property.2, notMem_empty _⟩⟩
  invFun x := WithAtlas.ofVal
    ⟨x.toVal.val, ((C.carrier_iff x.toVal.val).mp x.toVal.property).1,
      ((C.carrier_iff x.toVal.val).mp x.toVal.property).2.1⟩
  left_inv _ := rfl
  right_inv _ := rfl
  contMDiff_toFun := by
    rw [← contMDiffOn_univ, regularPatch_cover_contMDiffOn_iff_coe P hP, contMDiffOn_univ]
    exact (isSmoothEmbedding_withAtlas C.isSmoothEmbedding).contMDiff
  contMDiff_invFun := by
    rw [← contMDiffOn_univ, regularContinuation_contMDiffOn_iff_coe C, contMDiffOn_univ]
    exact (isSmoothEmbedding_withAtlas (P.isSmoothEmbeddingOfCover hP)).contMDiff

end RegularContinuations

/-! ### Section 4: Radial Input Models, Ball Defining Functions & Smooth Boundary Comparison -/

section RadialInputAndBoundaryComparison

section InputBallFunctionAlgebra

variable {W : Type} [TopologicalSpace W] [ChartedSpace E4 W] [IsManifold (𝓡 4) ∞ W]

omit [IsManifold (𝓡 4) ∞ W] in
/-- An `InputBallFunction` is nonnegative precisely outside the open input ball. -/
theorem inputBallFunction_nonneg_iff {β : E4 → W} (g : InputBallFunction β) (x : W) :
    0 ≤ g.function x ↔ x ∉ β '' ball (0 : E4) 1 := by
  rw [← not_lt]
  exact not_congr (Set.ext_iff.mp g.negative x)

omit [IsManifold (𝓡 4) ∞ W] in
/-- An `InputBallFunction` is strictly positive precisely outside the closed input ball. -/
theorem inputBallFunction_pos_iff {β : E4 → W} (g : InputBallFunction β) (x : W) :
    0 < g.function x ↔ x ∉ β '' closedBall (0 : E4) 1 := by
  rw [← not_le]
  exact not_congr (Set.ext_iff.mp g.nonpos x)

omit [IsManifold (𝓡 4) ∞ W] in
/-- On every point of the closed unit ball, `g.function (β y)` equals `‖y‖ ^ 2 - 1`. -/
theorem inputBallFunction_apply_closedBall {β : E4 → W} (g : InputBallFunction β)
    {y : E4} (hy : y ∈ closedBall (0 : E4) 1) :
    g.function (β y) = ‖y‖ ^ 2 - 1 :=
  (g.radial y hy).self_of_nhds

omit [IsManifold (𝓡 4) ∞ W] in
/-- On every point of the unit sphere, `g.function (β y) = 0`. -/
theorem inputBallFunction_apply_sphere {β : E4 → W} (g : InputBallFunction β)
    {y : E4} (hy : y ∈ sphere (0 : E4) 1) :
    g.function (β y) = 0 :=
  (Set.ext_iff.mp g.zero (β y)).mpr ⟨y, hy, rfl⟩

omit [IsManifold (𝓡 4) ∞ W] in
/-- On every point of the open unit ball, `g.function (β y) < 0`. -/
theorem inputBallFunction_apply_ball_neg {β : E4 → W} (g : InputBallFunction β)
    {y : E4} (hy : y ∈ ball (0 : E4) 1) :
    g.function (β y) < 0 :=
  (Set.ext_iff.mp g.negative (β y)).mpr ⟨y, hy, rfl⟩

omit [IsManifold (𝓡 4) ∞ W] in
/-- Any two `InputBallFunction`s for the same ball chart `β` agree in germ after composition with
`β` at every point of the closed unit ball. -/
theorem inputBallFunction_eventuallyEq_comp {β : E4 → W} (g₁ g₂ : InputBallFunction β)
    {y : E4} (hy : y ∈ closedBall (0 : E4) 1) :
    (fun z => g₁.function (β z)) =ᶠ[𝓝 y] (fun z => g₂.function (β z)) :=
  (g₁.radial y hy).trans (g₂.radial y hy).symm

/-- **Germ Uniqueness on the Closed Input Ball**: any two `InputBallFunction`s for a valid ball
chart `β` agree in germ on a genuine neighbourhood of every point of `β '' closedBall 0 1`. -/
theorem inputBallFunction_eventuallyEq_on_image
    {o : TauCeti.Manifold.Orientation (𝓡 4) W (Fin 4)}
    {β : E4 → W} (hβ : IsBallChart o β)
    (g₁ g₂ : InputBallFunction β) {y : E4} (hy : y ∈ closedBall (0 : E4) 1) :
    g₁.function =ᶠ[𝓝 (β y)] g₂.function := by
  obtain ⟨Φ, hBΦ, hΦβ⟩ := exists_inputPartialDiffeomorph hβ
  have hyΦ : y ∈ Φ.source := hBΦ hy
  have hβy_eq : Φ y = β y := hΦβ hyΦ
  have hβy_tgt : β y ∈ Φ.target := hβy_eq ▸ Φ.toPartialEquiv.map_source hyΦ
  have hcont : ContinuousAt Φ.symm (β y) :=
    (Φ.contMDiffOn_invFun.contMDiffAt (Φ.open_target.mem_nhds hβy_tgt)).continuousAt
  have hsymm_eq : Φ.symm (β y) = y := by
    rw [← hβy_eq]
    exact Φ.toPartialEquiv.left_inv hyΦ
  have htend : Tendsto Φ.symm (𝓝 (β y)) (𝓝 y) := by
    simpa only [hsymm_eq] using hcont.tendsto
  have hcomp := (inputBallFunction_eventuallyEq_comp g₁ g₂ hy).comp_tendsto htend
  filter_upwards [hcomp, Φ.open_target.mem_nhds hβy_tgt] with x hx hxtgt
  have hsrc : Φ.symm x ∈ Φ.source := Φ.toPartialEquiv.map_target hxtgt
  have hright : β (Φ.symm x) = x :=
    (hΦβ hsrc).symm.trans (Φ.toPartialEquiv.right_inv hxtgt)
  simpa only [Function.comp_apply, hright] using hx

/-- Any two `InputBallFunction`s for a valid ball chart `β` have identical differentials at every
point of `β '' closedBall 0 1`. -/
theorem inputBallFunction_mvfderiv_eq_on_image
    {o : TauCeti.Manifold.Orientation (𝓡 4) W (Fin 4)}
    {β : E4 → W} (hβ : IsBallChart o β)
    (g₁ g₂ : InputBallFunction β) {y : E4} (hy : y ∈ closedBall (0 : E4) 1) :
    mvfderiv (𝓡 4) g₁.function (β y) = mvfderiv (𝓡 4) g₂.function (β y) :=
  (inputBallFunction_eventuallyEq_on_image hβ g₁ g₂ hy).mvfderiv_eq

/-- Every `InputBallFunction` for a valid ball chart `β` is a regular submersion at every point
of the boundary sphere `β '' sphere 0 1`. -/
theorem inputBallFunction_isRegularPoint_sphere
    {o : TauCeti.Manifold.Orientation (𝓡 4) W (Fin 4)}
    {β : E4 → W} (hβ : IsBallChart o β)
    (g : InputBallFunction β) {y : E4} (hy : y ∈ sphere (0 : E4) 1) :
    IsRegularPoint (𝓡 4) 𝓘(ℝ) g.function (β y) := by
  obtain ⟨U, hU, hBU, -, hlocal⟩ := hβ
  have hloc := (hlocal y (hBU (sphere_subset_closedBall hy))).1
  have hreg_eq : IsRegularPoint (𝓡 4) 𝓘(ℝ) inputBallEquation y :=
    regular_inputBallEquation y ((inputBallEquation_eq y).mpr hy)
  have hmf : mfderiv (𝓡 4) 𝓘(ℝ) (fun z => g.function (β z)) y =
      mfderiv (𝓡 4) 𝓘(ℝ) inputBallEquation y :=
    (g.radial y (sphere_subset_closedBall hy)).mfderiv_eq
  have hcomp := mfderiv_comp y
    (g.function.contMDiff.mdifferentiableAt (by simp))
    (hloc.mdifferentiableAt (by simp))
  change mfderiv (𝓡 4) 𝓘(ℝ) (fun z => g.function (β z)) y = _ at hcomp
  rw [isRegularPoint_iff]
  intro t
  obtain ⟨v, hv⟩ := isRegularPoint_iff.mp hreg_eq t
  refine ⟨mfderiv (𝓡 4) (𝓡 4) β y v, ?_⟩
  rw [← ContinuousLinearMap.comp_apply, ← hcomp, hmf]
  exact hv

end InputBallFunctionAlgebra

section FramedConeAndBoundary

variable (L : FramedLink)

/-- The radial exterior sits inside the open cone. -/
theorem framedCone_exterior_subset_cone : FramedCone.exterior L ⊆ L.cone :=
  fun _ hy => hy.1

/-- The spherical link support sits inside the radial exterior. -/
theorem framedCone_linkSupport_subset_exterior : linkSupport L ⊆ FramedCone.exterior L :=
  fun _ hy => ⟨hy.1, (mem_sphere_zero_iff_norm.mp hy.2).ge⟩

/-- Positive radial scaling by `t ≥ 1` preserves `FramedCone.exterior L`. -/
theorem framedCone_smul_mem_exterior {t : ℝ} (ht : 1 ≤ t) {y : E4}
    (hy : y ∈ FramedCone.exterior L) : t • y ∈ FramedCone.exterior L := by
  have htpos : 0 < t := lt_of_lt_of_le zero_lt_one ht
  refine ⟨(L.smul_mem_cone t htpos y).mpr hy.1, ?_⟩
  rw [norm_smul, Real.norm_of_nonneg htpos.le]
  nlinarith [hy.2]

/-- `FramedCone.exterior L` is a closed subset of `E4`. -/
theorem framedCone_isClosed_exterior : IsClosed (FramedCone.exterior L) := by
  rw [← isSeqClosed_iff_isClosed]
  intro u x hu hux
  have hnorm_ge : ∀ n, 1 ≤ ‖u n‖ := fun n => (hu n).2
  have hnorm_lim : Tendsto (fun n => ‖u n‖) atTop (𝓝 ‖x‖) :=
    continuous_norm.continuousAt.tendsto.comp hux
  have hx_ge : 1 ≤ ‖x‖ := ge_of_tendsto hnorm_lim (Filter.Eventually.of_forall hnorm_ge)
  have hx_pos : 0 < ‖x‖ := lt_of_lt_of_le zero_lt_one hx_ge
  have hproj_mem : ∀ n, (‖u n‖⁻¹ • u n) ∈ L.cone ∩ sphere (0 : E4) 1 := by
    intro n
    have hnpos : 0 < ‖u n‖ := lt_of_lt_of_le zero_lt_one (hnorm_ge n)
    refine ⟨(L.smul_mem_cone ‖u n‖⁻¹ (inv_pos.mpr hnpos) (u n)).mpr (hu n).1, ?_⟩
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_pos.mpr hnpos).le,
      inv_mul_cancel₀ hnpos.ne']
  have hproj_lim : Tendsto (fun n => ‖u n‖⁻¹ • u n) atTop (𝓝 (‖x‖⁻¹ • x)) :=
    (hnorm_lim.inv₀ hx_pos.ne').smul hux
  have hx_proj : ‖x‖⁻¹ • x ∈ L.cone ∩ sphere (0 : E4) 1 :=
    L.isClosed.mem_of_tendsto hproj_lim (Filter.Eventually.of_forall hproj_mem)
  have hx_cone : x ∈ L.cone := by
    have hsm := (L.smul_mem_cone ‖x‖ hx_pos (‖x‖⁻¹ • x)).mpr hx_proj.1
    simpa only [smul_smul, mul_inv_cancel₀ hx_pos.ne', one_smul] using hsm
  exact ⟨hx_cone, hx_ge⟩

/-- **Framed-Surface Realization of the Radial Exterior**: `⟨FramedCone.exterior L, L.f⟩` is a
genuine `IsFramedSurface` in `E4` away from the open unit ball `ball 0 1`. -/
theorem framedCone_isFramedSurface_exterior :
    IsFramedSurface ⟨FramedCone.exterior L, L.f⟩ (ball (0 : E4) 1) where
  isClosed := framedCone_isClosed_exterior L
  disjoint := Set.disjoint_left.mpr fun _ hx hball =>
    not_lt_of_ge hx.2 (mem_ball_zero_iff.mp hball)
  f_eq_zero y hy := L.f_eq_zero y hy.1
  smooth := (L.smooth.filter_mono (nhdsSet_mono (framedCone_exterior_subset_cone L))).mono
    fun _ h => h.contMDiffAt
  zeros := (L.zeros.filter_mono (nhdsSet_mono (framedCone_exterior_subset_cone L))).mono
    fun y hy hz => by
      by_cases hr : 1 ≤ ‖y‖
      · exact Or.inl ⟨hy hz, hr⟩
      · exact Or.inr (mem_ball_zero_iff.mpr (lt_of_not_ge hr))
  submersion y hy :=
    isRegularPoint_iff.mp (isRegularPoint_iff_surjective_fderiv.mpr (L.submersion y hy.1))

/-- Canonical `RegularContinuation` of the radial exterior `⟨FramedCone.exterior L, L.f⟩`
away from `ball 0 1`, built directly from `FramedCone.patch L` (no choice beyond `patch`). -/
def framedConeExteriorContinuation :
    RegularContinuation ⟨FramedCone.exterior L, L.f⟩ (ball (0 : E4) 1) :=
  (exists_regularContinuation (framedCone_isFramedSurface_exterior L)).some

/-- Ambient-smoothness characterization on the radial exterior `FramedCone.exterior L` with its
half-space atlas `FramedCone.exteriorChartedSpace L`. -/
theorem framedCone_exterior_contMDiffOn_iff_coe {E A X : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace A]
    {J : ModelWithCorners ℝ E A} [TopologicalSpace X] [ChartedSpace A X]
    (f : X → WithAtlas (FramedCone.exterior L) (FramedCone.exteriorChartedSpace L)) (s : Set X) :
    ContMDiffOn J (𝓡∂ 2) ∞ f s ↔
      ContMDiffOn J (𝓡 4) ∞
        ((fun y : WithAtlas (FramedCone.exterior L)
          (FramedCone.exteriorChartedSpace L) => (y.toVal : E4)) ∘ f) s := by
  let : ChartedSpace (Fin 2 → ℝ) L.cone := FramedCone.chartedSpace L
  have : IsManifold 𝓘(ℝ, Fin 2 → ℝ) ∞ L.cone := FramedCone.isManifold L
  let : ChartedSpace (EuclideanHalfSpace 2) {y : L.cone | FramedCone.radius L y ≤ -1} :=
    FramedCone.sublevelChartedSpace L
  have : IsManifold (𝓡∂ 2) ∞ {y : L.cone | FramedCone.radius L y ≤ -1} :=
    FramedCone.sublevel_isManifold L
  let : ChartedSpace (EuclideanHalfSpace 2) (FramedCone.exterior L) :=
    FramedCone.exteriorChartedSpace L
  have h1 := Diffeomorph.contMDiffOn_diffeomorph_comp_iff
    ((FramedCone.exteriorHomeomorph L).pullbackDiffeomorph (𝓡∂ 2) ∞)
    (I' := J) (f := fun x => (f x).toVal) (s := s) le_rfl
  simp only [Homeomorph.coe_pullbackDiffeomorph] at h1
  have h2 := contMDiffOn_subtypeVal_comp_scalarRegularSublevel_iff (n := 1)
    (FramedCone.regularValue_radius L) (by simp) (by simp) (FramedCone.smooth_radius L) le_rfl
    (J := J) (g := (FramedCone.exteriorHomeomorph L) ∘ (fun x => (f x).toVal)) (t := s)
  have h3 := (FramedCone.embedding L).contMDiffOn_iff_comp
    (f := (Subtype.val : {y : L.cone | FramedCone.radius L y ≤ -1} → L.cone) ∘
      ((FramedCone.exteriorHomeomorph L) ∘ (fun x => (f x).toVal))) (s := s) (I := J)
  exact h1.symm.trans (h2.symm.trans h3)

/-- Interior points of the radial exterior `FramedCone.exterior L` are precisely points of norm
strictly greater than `1`. -/
theorem framedCone_exterior_isInteriorPoint_iff
    (y : WithAtlas (FramedCone.exterior L) (FramedCone.exteriorChartedSpace L)) :
    (𝓡∂ 2).IsInteriorPoint y ↔ 1 < ‖(y.toVal : E4)‖ := by
  have hbd : y ∈ (𝓡∂ 2).boundary
      (WithAtlas (FramedCone.exterior L) (FramedCone.exteriorChartedSpace L)) ↔
      ‖(y.toVal : E4)‖ = 1 :=
    FramedCone.mem_boundary_exterior L y.toVal
  have hge : 1 ≤ ‖(y.toVal : E4)‖ := y.toVal.property.2
  have hbi : y ∈ (𝓡∂ 2).boundary
      (WithAtlas (FramedCone.exterior L) (FramedCone.exteriorChartedSpace L)) ↔
      ¬ (𝓡∂ 2).IsInteriorPoint y :=
    (𝓡∂ 2).isBoundaryPoint_iff_not_isInteriorPoint y
  constructor
  · intro hint
    have hnb : ‖(y.toVal : E4)‖ ≠ 1 := fun heq => (hbi.mp (hbd.mpr heq)) hint
    exact lt_of_le_of_ne hge (Ne.symm hnb)
  · intro hgt
    have hnb : ¬ y ∈ (𝓡∂ 2).boundary
        (WithAtlas (FramedCone.exterior L) (FramedCone.exteriorChartedSpace L)) :=
      mt hbd.mp (ne_of_gt hgt)
    exact not_not.mp (mt hbi.mpr hnb)

/-- The intrinsic normal framing of the radial cone `L.cone`, read directly from the defining
map `L.f`. -/
def framedConeNormalFraming (x : L.toSurfaceData.carrier) :
    letI := (FramedCone.patch L).chartedSpaceOfCover (FramedCone.cover L)
    haveI := (FramedCone.patch L).isManifoldOfCover (FramedCone.cover L)
    ((FramedCone.patch L).embeddingOfCover (FramedCone.cover L)).isImmersion.NormalSpace x
      (by simp) ≃L[ℝ] E2 :=
  (FramedCone.patch L).normalFramingOfCover (FramedCone.cover L) x

/-- Every boundary tangent vector of `FramedCone.exterior L` lies in `ker (mfderiv L.f)`. -/
theorem framedCone_boundary_range_le_ker_f :
    letI := FramedCone.exteriorChartedSpace L
    haveI := FramedCone.exterior_isManifold L
    haveI := isManifold_boundary (n := 1) (k := ∞) (FramedCone.exterior L)
    ∀ x : ↥((𝓡∂ 2).boundary (FramedCone.exterior L)),
      (mfderiv (𝓡 1) (𝓡 4) (FramedCone.boundaryInclusion L) x).range ≤
        (mfderiv (𝓡 4) 𝓘(ℝ, E2) L.f x.val.val).ker := by
  let := FramedCone.exteriorChartedSpace L
  have := FramedCone.exterior_isManifold L
  have := isManifold_boundary (n := 1) (k := ∞) (FramedCone.exterior L)
  intro x v hv
  have hv' : v ∈ (mfderiv (𝓡 4) 𝓘(ℝ, E2 × ℝ) (linkEquation L) x.val.val).ker := by
    rwa [← FramedCone.boundary_range_mfderiv L x]
  have hker : linkNormalDerivative L (FramedCone.exteriorBoundaryDiffeomorph L x) v = 0 := hv'
  rw [FramedCone.boundary_normalRadius_derivative L x] at hker
  change (mfderiv (𝓡 4) 𝓘(ℝ, E2) L.f x.val.val v, (2 • innerSL ℝ x.val.val) v) = (0, 0) at hker
  exact congrArg Prod.fst hker

/-- Every boundary tangent vector of `FramedCone.exterior L` is orthogonal to the radial vector
`x.val.val`. -/
theorem framedCone_boundary_tangent_ortho_radial :
    letI := FramedCone.exteriorChartedSpace L
    haveI := FramedCone.exterior_isManifold L
    haveI := isManifold_boundary (n := 1) (k := ∞) (FramedCone.exterior L)
    ∀ (x : ↥((𝓡∂ 2).boundary (FramedCone.exterior L))) (v : TangentSpace (𝓡 1) x),
      inner ℝ x.val.val (mfderiv (𝓡 1) (𝓡 4) (FramedCone.boundaryInclusion L) x v) = 0 := by
  let := FramedCone.exteriorChartedSpace L
  have := FramedCone.exterior_isManifold L
  have := isManifold_boundary (n := 1) (k := ∞) (FramedCone.exterior L)
  intro x v
  have hv : mfderiv (𝓡 1) (𝓡 4) (FramedCone.boundaryInclusion L) x v ∈
      (mfderiv (𝓡 4) 𝓘(ℝ, E2 × ℝ) (linkEquation L) x.val.val).ker := by
    rw [← FramedCone.boundary_range_mfderiv L x]
    exact ⟨v, rfl⟩
  have hker : linkNormalDerivative L (FramedCone.exteriorBoundaryDiffeomorph L x)
      (mfderiv (𝓡 1) (𝓡 4) (FramedCone.boundaryInclusion L) x v) = 0 :=
    LinearMap.mem_ker.mp hv
  rw [FramedCone.boundary_normalRadius_derivative L x] at hker
  change (mfderiv (𝓡 4) 𝓘(ℝ, E2) L.f x.val.val
      (mfderiv (𝓡 1) (𝓡 4) (FramedCone.boundaryInclusion L) x v),
    (2 • innerSL ℝ x.val.val)
      (mfderiv (𝓡 1) (𝓡 4) (FramedCone.boundaryInclusion L) x v)) = (0, 0) at hker
  have hsnd : (2 • innerSL ℝ x.val.val)
      (mfderiv (𝓡 1) (𝓡 4) (FramedCone.boundaryInclusion L) x v) = 0 :=
    congrArg Prod.snd hker
  rw [two_nsmul] at hsnd
  change inner ℝ x.val.val (mfderiv (𝓡 1) (𝓡 4) (FramedCone.boundaryInclusion L) x v) +
    inner ℝ x.val.val (mfderiv (𝓡 1) (𝓡 4) (FramedCone.boundaryInclusion L) x v) = 0 at hsnd
  linarith

/-- The canonical boundary of `FramedCone.exterior L` is compact. -/
theorem framedCone_boundary_compactSpace :
    letI := FramedCone.exteriorChartedSpace L
    CompactSpace ↥((𝓡∂ 2).boundary (FramedCone.exterior L)) := by
  let := FramedCone.exteriorChartedSpace L
  exact (FramedCone.exteriorBoundaryHomeomorph L).symm.compactSpace

/-- The canonical boundary of `FramedCone.exterior L` has finitely many connected components. -/
theorem framedCone_boundary_finite_connectedComponents :
    letI := FramedCone.exteriorChartedSpace L
    Finite (ConnectedComponents ↥((𝓡∂ 2).boundary (FramedCone.exterior L))) := by
  let := FramedCone.exteriorChartedSpace L
  have : CompactSpace ↥((𝓡∂ 2).boundary (FramedCone.exterior L)) :=
    framedCone_boundary_compactSpace L
  have : LocallyConnectedSpace ↥((𝓡∂ 2).boundary (FramedCone.exterior L)) :=
    ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 1))
      ↥((𝓡∂ 2).boundary (FramedCone.exterior L))
  infer_instance

/-- The boundary-link diffeomorphism `exteriorBoundaryDiffeomorph` has invertible differential
everywhere in both directions. -/
theorem framedCone_exteriorBoundaryDiffeomorph_isInvertible_mfderiv :
    letI := FramedCone.exteriorChartedSpace L
    haveI := FramedCone.exterior_isManifold L
    haveI := isManifold_boundary (n := 1) (k := ∞) (FramedCone.exterior L)
    letI := framedLinkChartedSpace L
    haveI := isManifold_framedLink L
    (∀ x : ↥((𝓡∂ 2).boundary (FramedCone.exterior L)),
      (mfderiv (𝓡 1) 𝓘(ℝ, Fin 1 → ℝ) (FramedCone.exteriorBoundaryDiffeomorph L) x).IsInvertible) ∧
    (∀ y : linkSupport L,
      (mfderiv 𝓘(ℝ, Fin 1 → ℝ) (𝓡 1)
        (FramedCone.exteriorBoundaryDiffeomorph L).symm y).IsInvertible) := by
  let := FramedCone.exteriorChartedSpace L
  have := FramedCone.exterior_isManifold L
  have := isManifold_boundary (n := 1) (k := ∞) (FramedCone.exterior L)
  let := framedLinkChartedSpace L
  have := isManifold_framedLink L
  exact ⟨fun x => ((FramedCone.exteriorBoundaryDiffeomorph L).isLocalDiffeomorph x
      ).isInvertible_mfderiv (by simp),
    fun y => ((FramedCone.exteriorBoundaryDiffeomorph L).symm.isLocalDiffeomorph y
      ).isInvertible_mfderiv (by simp)⟩

end FramedConeAndBoundary

end RadialInputAndBoundaryComparison

/-! ### Section 5: Exact-Sequence Orientation Algebra, Surface Orientation & Continuity -/

section ExactSequenceAndSurfaceOrientation

section LinearExactOrientationAlgebra

variable {U V N : Type*} [AddCommGroup U] [Module ℝ U]
  [AddCommGroup V] [Module ℝ V] [AddCommGroup N] [Module ℝ N]
  {J : U →ₗ[ℝ] V} {D : V →ₗ[ℝ] N}

/-- Applying `exactKernelEquiv` followed by its inverse recovers the ambient image of a vector. -/
@[simp] theorem exactKernelEquiv_symm_apply_coe (hi : Injective J) (he : Exact J D)
    (v : LinearMap.ker D) : J ((exactKernelEquiv hi he).symm v) = (v : V) := by
  have h := exactKernelEquiv_coe hi he ((exactKernelEquiv hi he).symm v)
  simpa only [LinearEquiv.apply_symm_apply] using h.symm

variable [FiniteDimensional ℝ U] [FiniteDimensional ℝ N]

/-- Reversing the ambient orientation in a short exact sequence reverses the induced left
orientation. -/
theorem shortExactLeft_neg_ambient (hi : Injective J) (he : Exact J D) (hs : Surjective D)
    {a c : ℕ} (ha : finrank ℝ U = a) (hc : finrank ℝ N = c)
    (ov : _root_.Orientation ℝ V (Fin (a + c))) (oN : _root_.Orientation ℝ N (Fin c)) :
    _root_.Orientation.shortExactLeft hi he hs ha hc (-ov) oN =
      -_root_.Orientation.shortExactLeft hi he hs ha hc ov oN :=
  _root_.Orientation.shortExactLeft_neg_left hi he hs ha hc ov oN

/-- Reversing the normal orientation in a short exact sequence reverses the induced left
orientation. -/
theorem shortExactLeft_neg_normal (hi : Injective J) (he : Exact J D) (hs : Surjective D)
    {a c : ℕ} (ha : finrank ℝ U = a) (hc : finrank ℝ N = c)
    (ov : _root_.Orientation ℝ V (Fin (a + c))) (oN : _root_.Orientation ℝ N (Fin c)) :
    _root_.Orientation.shortExactLeft hi he hs ha hc ov (-oN) =
      -_root_.Orientation.shortExactLeft hi he hs ha hc ov oN :=
  _root_.Orientation.shortExactLeft_neg_right hi he hs ha hc ov oN

/-- Reversing both the ambient and normal orientations in a short exact sequence preserves the
induced left orientation. -/
theorem shortExactLeft_neg_both (hi : Injective J) (he : Exact J D) (hs : Surjective D)
    {a c : ℕ} (ha : finrank ℝ U = a) (hc : finrank ℝ N = c)
    (ov : _root_.Orientation ℝ V (Fin (a + c))) (oN : _root_.Orientation ℝ N (Fin c)) :
    _root_.Orientation.shortExactLeft hi he hs ha hc (-ov) (-oN) =
      _root_.Orientation.shortExactLeft hi he hs ha hc ov oN := by
  rw [_root_.Orientation.shortExactLeft_neg_left, _root_.Orientation.shortExactLeft_neg_right,
    neg_neg]

/-- Precomposing the inclusion of a short exact sequence with a linear equivalence `eU` transports
the induced left orientation by `eU.symm`. -/
theorem shortExactLeft_precomp_equiv {U' : Type*} [AddCommGroup U'] [Module ℝ U']
    [FiniteDimensional ℝ U'] (hi : Injective J) (he : Exact J D) (hs : Surjective D)
    (eU : U' ≃ₗ[ℝ] U) {a c : ℕ} (ha : finrank ℝ U = a) (hc : finrank ℝ N = c)
    (ov : _root_.Orientation ℝ V (Fin (a + c))) (oN : _root_.Orientation ℝ N (Fin c)) :
    _root_.Orientation.map (Fin a) eU
      (_root_.Orientation.shortExactLeft (hi.comp eU.injective)
        ((LinearEquiv.precomp_exact_iff_exact (e := eU)).mpr he) hs
        (eU.finrank_eq.trans ha) hc ov oN) =
      _root_.Orientation.shortExactLeft hi he hs ha hc ov oN := by
  have h := map_shortExactLeft_sameNormal (J := J ∘ₗ eU.toLinearMap) (D := D)
    (J' := J) (D' := D) (hi.comp eU.injective)
    ((LinearEquiv.precomp_exact_iff_exact (e := eU)).mpr he) hs hi he hs
    (eU.finrank_eq.trans ha) hc eU (LinearEquiv.refl ℝ V) rfl rfl ov oN
  simpa only [_root_.Orientation.map_refl, Equiv.refl_apply] using h

/-- Postcomposing the quotient map of a short exact sequence with a linear equivalence `eN`
transforms the induced left orientation by pushing the normal orientation forward along `eN`. -/
theorem shortExactLeft_postcomp_normal {N' : Type*} [AddCommGroup N'] [Module ℝ N']
    [FiniteDimensional ℝ N'] (hi : Injective J) (he : Exact J D) (hs : Surjective D)
    (eN : N ≃ₗ[ℝ] N') {a c : ℕ} (ha : finrank ℝ U = a) (hc : finrank ℝ N = c)
    (ov : _root_.Orientation ℝ V (Fin (a + c))) (oN : _root_.Orientation ℝ N (Fin c)) :
    _root_.Orientation.shortExactLeft hi
      (fun v => by
        change v ∈ LinearMap.ker (eN.toLinearMap ∘ₗ D) ↔ v ∈ LinearMap.range J
        rw [LinearMap.ker_comp, LinearMap.ker_eq_bot.mpr eN.injective, Submodule.comap_bot]
        exact he v)
      (show Function.Surjective (eN.toLinearMap ∘ₗ D) from eN.surjective.comp hs)
      ha (eN.finrank_eq.symm.trans hc) ov
      (_root_.Orientation.map (Fin c) eN oN) =
      _root_.Orientation.shortExactLeft hi he hs ha hc ov oN := by
  have h := map_shortExactLeft (J := J) (D := D) (J' := J) (D' := eN.toLinearMap ∘ₗ D)
    hi he hs hi
    (fun v => by
      change v ∈ LinearMap.ker (eN.toLinearMap ∘ₗ D) ↔ v ∈ LinearMap.range J
      rw [LinearMap.ker_comp, LinearMap.ker_eq_bot.mpr eN.injective, Submodule.comap_bot]
      exact he v)
    (show Function.Surjective (eN.toLinearMap ∘ₗ D) from eN.surjective.comp hs)
    ha hc (LinearEquiv.refl ℝ U) (LinearEquiv.refl ℝ V) eN
    rfl rfl ov oN
  simpa only [_root_.Orientation.map_refl, Equiv.refl_apply] using h.symm

/-- Joint surjectivity of a product linear map `d.prod h` implies surjectivity of both factors. -/
theorem surjective_components_of_surjective_prod {A B C : Type*} [AddCommGroup A] [Module ℝ A]
    [AddCommGroup B] [Module ℝ B] [AddCommGroup C] [Module ℝ C]
    {d : A →ₗ[ℝ] B} {h : A →ₗ[ℝ] C} (hs : Surjective (d.prod h)) :
    Surjective d ∧ Surjective h :=
  ⟨fun b => let ⟨a, ha⟩ := hs (b, 0); ⟨a, congrArg Prod.fst ha⟩,
   fun c => let ⟨a, ha⟩ := hs (0, c); ⟨a, congrArg Prod.snd ha⟩⟩

/-- Uniqueness form of `shortExact_halfSpaceBoundary`: `halfSpaceBoundaryOrientation o` is the
unique left orientation determined by any inward-increasing scalar coordinate `r`. -/
theorem halfSpaceBoundaryOrientation_eq_shortExactLeft
    (r : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ) {a : ℝ} (ha : 0 < a)
    (hra : ∀ v, r v = a * v 0)
    (o : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin 2)) (Fin 2)) :
    _root_.Orientation.halfSpaceBoundaryOrientation o =
      _root_.Orientation.shortExactLeft (euclideanHalfSpaceBoundaryParam_injective 1)
        (exact_boundaryParam_of_pos r ha hra) (surjective_boundaryCoordinate_of_pos r ha hra)
        (by simp) (finrank_self ℝ) o (Basis.singleton (Fin 1) ℝ).orientation := by
  symm
  apply (_root_.Orientation.shortExactLeft_eq_iff _ _ _ _ _ _ _ _).mpr
  exact shortExact_halfSpaceBoundary r ha hra (exact_boundaryParam_of_pos r ha hra)
    (surjective_boundaryCoordinate_of_pos r ha hra) o

/-- Negating the ambient orientation `oV` and surface orientation `oU` in
`halfSpaceBoundary_eq_normalRadius` negates both sides compatibly. -/
theorem halfSpaceBoundary_eq_normalRadius_neg
    {V' N' : Type*} [AddCommGroup V'] [Module ℝ V'] [AddCommGroup N'] [Module ℝ N']
    [FiniteDimensional ℝ N']
    (j : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] V') (d : V' →ₗ[ℝ] N') (h : V' →ₗ[ℝ] ℝ)
    (hj : Injective j) (hjd : Exact j d) (hd : Surjective d)
    {a : ℝ} (ha : 0 < a) (hra : ∀ v, h (j v) = a * v 0)
    (hbdh : Exact (j.comp (euclideanHalfSpaceBoundaryParam 1).toLinearMap) (d.prod h))
    (hdh : Surjective (d.prod h))
    (oV : _root_.Orientation ℝ V' (Fin 4))
    (oN : _root_.Orientation ℝ N' (Fin 2)) (hN : finrank ℝ N' = 2)
    (oU : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin 2)) (Fin 2))
    (hoU : _root_.Orientation.shortExact hj hjd hd oU oN (by simp) hN = oV) :
    _root_.Orientation.shortExactLeft
      (LinearMap.injective_comp hj (euclideanHalfSpaceBoundaryParam_injective 1)) hbdh hdh
      (by simp) (by simp [hN]) (-oV)
      (_root_.Orientation.prod oN (Basis.singleton (Fin 1) ℝ).orientation hN (finrank_self ℝ)) =
        _root_.Orientation.halfSpaceBoundaryOrientation (-oU) := by
  have hoU' : _root_.Orientation.shortExact hj hjd hd (-oU) oN (by simp) hN = -oV := by
    rw [_root_.Orientation.shortExact_neg_left, hoU]
  exact halfSpaceBoundary_eq_normalRadius j d h hj hjd hd ha hra hbdh hdh (-oV) oN hN (-oU) hoU'

end LinearExactOrientationAlgebra

section SurfaceAndContinuationOrientation

variable {W : Type} [TopologicalSpace W] [ChartedSpace E4 W] [IsManifold (𝓡 4) ∞ W]

/-- Helper transferring a manifold orientation on `X` with explicit model `I` and atlas `c` to
`WithAtlas X c`. -/
def orientationWithAtlas {E H X ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    [TopologicalSpace X] [Fintype ι] (c : ChartedSpace H X)
    (o : letI := c; TauCeti.Manifold.Orientation I X ι) :
    TauCeti.Manifold.Orientation I (WithAtlas X c) ι := o

/-- Reversing the ambient orientation `-o` negates `RegularPatch.tangentOrientationAt`. -/
theorem regularPatch_tangentOrientationAt_neg {S : SurfaceData W} (P : RegularPatch S)
    (hcover : S.carrier ⊆ P.domain)
    (o : TauCeti.Manifold.Orientation (𝓡 4) W (Fin 4)) (x : S.carrier) :
    letI := P.chartedSpaceOfCover hcover
    P.tangentOrientationAt hcover (-o) x = -P.tangentOrientationAt hcover o x := by
  let := P.chartedSpaceOfCover hcover
  rw [RegularPatch.tangentOrientationAt, RegularPatch.tangentOrientationAt,
    TauCeti.Manifold.Orientation.orientationAt_neg]
  exact _root_.Orientation.shortExactLeft_neg_left _ _ _ _ _ _ _

/-- Reversing the ambient orientation `-o` negates the continuous manifold orientation
`RegularPatch.tangentOrientation`. -/
theorem regularPatch_tangentOrientation_neg {S : SurfaceData W} (P : RegularPatch S)
    (hcover : S.carrier ⊆ P.domain)
    (o : TauCeti.Manifold.Orientation (𝓡 4) W (Fin 4)) :
    letI := P.chartedSpaceOfCover hcover
    P.tangentOrientation hcover (-o) = -(P.tangentOrientation hcover o) := by
  let := P.chartedSpaceOfCover hcover
  have := P.isManifoldOfCover hcover
  refine TauCeti.Manifold.Orientation.ext fun x => ?_
  rw [P.orientationAt_tangentOrientation hcover (-o) x,
    TauCeti.Manifold.Orientation.orientationAt_neg,
    P.orientationAt_tangentOrientation hcover o x]
  exact regularPatch_tangentOrientationAt_neg P hcover o x

/-- **General Ambient Pullback Orientation Preservation**: if `φ : W → W'` is an ambient
orientation-preserving local diffeomorphism pulling back `T.f` to `S.f` near a point `x` and
`ψ` lifts `φ` smoothly between covered surface atlases with invertible differential at `x`, then
`ψ` preserves the framing-induced `tangentOrientation`. -/
theorem regularPatch_ambient_pullback_orientationPreserving
    {W' : Type} [TopologicalSpace W'] [ChartedSpace E4 W'] [IsManifold (𝓡 4) ∞ W']
    {S : SurfaceData W} {T : SurfaceData W'}
    (P : RegularPatch S) (hP : S.carrier ⊆ P.domain)
    (Q : RegularPatch T) (hQ : T.carrier ⊆ Q.domain)
    (o : TauCeti.Manifold.Orientation (𝓡 4) W (Fin 4))
    (o' : TauCeti.Manifold.Orientation (𝓡 4) W' (Fin 4))
    (φ : W → W')
    (ψ : WithAtlas S.carrier (P.chartedSpaceOfCover hP) →
      WithAtlas T.carrier (Q.chartedSpaceOfCover hQ))
    (x : WithAtlas S.carrier (P.chartedSpaceOfCover hP))
    (hcomm : ∀ y, (ψ y).toVal.val = φ y.toVal.val)
    (hψ : ContMDiffAt 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ, Fin 2 → ℝ) ∞ ψ x)
    (hψinv : (mfderiv 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ, Fin 2 → ℝ) ψ x).IsInvertible)
    (hφ : TauCeti.Manifold.Orientation.IsOrientationPreservingAt o o' φ x.toVal.val)
    (hgerm : (T.f ∘ φ) =ᶠ[𝓝 x.toVal.val] S.f) :
    haveI := isManifold_withAtlas (P.isManifoldOfCover hP)
    haveI := isManifold_withAtlas (Q.isManifoldOfCover hQ)
    TauCeti.Manifold.Orientation.IsOrientationPreservingAt
      (orientationWithAtlas 𝓘(ℝ, Fin 2 → ℝ) (P.chartedSpaceOfCover hP)
        (P.tangentOrientation hP o))
      (orientationWithAtlas 𝓘(ℝ, Fin 2 → ℝ) (Q.chartedSpaceOfCover hQ)
        (Q.tangentOrientation hQ o')) ψ x := by
  have := isManifold_withAtlas (P.isManifoldOfCover hP)
  have := isManifold_withAtlas (Q.isManifoldOfCover hQ)
  obtain ⟨Dψ, hDψ⟩ := hψinv
  obtain ⟨Dφ, hDφ, hoφ⟩ :=
    (TauCeti.Manifold.Orientation.isOrientationPreservingAt_iff o o' φ x.toVal.val).mp hφ
  apply (TauCeti.Manifold.Orientation.isOrientationPreservingAt_iff_of_coe_eq
    (orientationWithAtlas 𝓘(ℝ, Fin 2 → ℝ) (P.chartedSpaceOfCover hP)
      (P.tangentOrientation hP o))
    (orientationWithAtlas 𝓘(ℝ, Fin 2 → ℝ) (Q.chartedSpaceOfCover hQ)
      (Q.tangentOrientation hQ o'))
    ψ x Dψ hDψ).mpr
  have hφmd : MDifferentiableAt (𝓡 4) (𝓡 4) φ x.toVal.val :=
    mdifferentiableAt_of_isInvertible_mfderiv ⟨Dφ, hDφ⟩
  have hPsm : ContMDiff 𝓘(ℝ, Fin 2 → ℝ) (𝓡 4) ∞
      (fun y : WithAtlas S.carrier (P.chartedSpaceOfCover hP) => (y.toVal : W)) :=
    (isSmoothEmbedding_withAtlas (P.isSmoothEmbeddingOfCover hP)).contMDiff
  have hQsm : ContMDiff 𝓘(ℝ, Fin 2 → ℝ) (𝓡 4) ∞
      (fun y : WithAtlas T.carrier (Q.chartedSpaceOfCover hQ) => (y.toVal : W')) :=
    (isSmoothEmbedding_withAtlas (Q.isSmoothEmbeddingOfCover hQ)).contMDiff
  have hJ1 := mfderiv_comp x (hQsm.mdifferentiableAt (by simp)) (hψ.mdifferentiableAt (by simp))
  have hJ2 := mfderiv_comp x hφmd (hPsm.mdifferentiableAt (by simp))
  change mfderiv 𝓘(ℝ, Fin 2 → ℝ) (𝓡 4)
    ((fun y : WithAtlas T.carrier (Q.chartedSpaceOfCover hQ) => (y.toVal : W')) ∘ ψ) x = _ at hJ1
  change mfderiv 𝓘(ℝ, Fin 2 → ℝ) (𝓡 4)
    (φ ∘ fun y : WithAtlas S.carrier (P.chartedSpaceOfCover hP) => (y.toVal : W)) x = _ at hJ2
  have hfun : (fun y : WithAtlas T.carrier (Q.chartedSpaceOfCover hQ) => (y.toVal : W')) ∘ ψ =
      φ ∘ (fun y : WithAtlas S.carrier (P.chartedSpaceOfCover hP) => (y.toVal : W)) :=
    funext hcomm
  have hJeq : (mfderiv 𝓘(ℝ, Fin 2 → ℝ) (𝓡 4)
        (fun y : WithAtlas T.carrier (Q.chartedSpaceOfCover hQ) => (y.toVal : W')) (ψ x)).comp
      (Dψ : TangentSpace 𝓘(ℝ, Fin 2 → ℝ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin 2 → ℝ) (ψ x)) =
      (Dφ : TangentSpace (𝓡 4) x.toVal.val →L[ℝ] TangentSpace (𝓡 4) (φ x.toVal.val)).comp
        (mfderiv 𝓘(ℝ, Fin 2 → ℝ) (𝓡 4)
          (fun y : WithAtlas S.carrier (P.chartedSpaceOfCover hP) => (y.toVal : W)) x) := by
    rw [hDψ, hDφ, ← hJ1, hfun, hJ2]
    rfl
  have hDeq : (mfderiv (𝓡 4) 𝓘(ℝ, E2) T.f (φ x.toVal.val)).comp
      (Dφ : TangentSpace (𝓡 4) x.toVal.val →L[ℝ] TangentSpace (𝓡 4) (φ x.toVal.val)) =
      mfderiv (𝓡 4) 𝓘(ℝ, E2) S.f x.toVal.val := by
    have hTmd : MDifferentiableAt (𝓡 4) 𝓘(ℝ, E2) T.f (φ x.toVal.val) := by
      have hmem : φ x.toVal.val ∈ T.carrier := hcomm x ▸ (ψ x).toVal.property
      exact (Q.smoothOfCover hQ (φ x.toVal.val) hmem).mdifferentiableAt (by simp)
    rw [hDφ, ← mfderiv_comp x.toVal.val hTmd hφmd]
    exact hgerm.mfderiv_eq
  have hJlin : (mfderiv 𝓘(ℝ, Fin 2 → ℝ) (𝓡 4)
        (fun y : WithAtlas T.carrier (Q.chartedSpaceOfCover hQ) => (y.toVal : W'))
        (ψ x)).toLinearMap ∘ₗ Dψ.toLinearEquiv.toLinearMap =
      Dφ.toLinearEquiv.toLinearMap ∘ₗ
        (mfderiv 𝓘(ℝ, Fin 2 → ℝ) (𝓡 4)
          (fun y : WithAtlas S.carrier (P.chartedSpaceOfCover hP) => (y.toVal : W))
          x).toLinearMap := by
    have h := congrArg ContinuousLinearMap.toLinearMap hJeq
    simpa [hcomm x] using h
  have hDlin : (mfderiv (𝓡 4) 𝓘(ℝ, E2) T.f (ψ x).toVal.val).toLinearMap ∘ₗ
        Dφ.toLinearEquiv.toLinearMap =
      (mfderiv (𝓡 4) 𝓘(ℝ, E2) S.f x.toVal.val).toLinearMap := by
    rw [hcomm x]
    exact congrArg ContinuousLinearMap.toLinearMap hDeq
  have hPimm := (isSmoothEmbedding_withAtlas (P.isSmoothEmbeddingOfCover hP)).isImmersion
  have hQimm := (isSmoothEmbedding_withAtlas (Q.isSmoothEmbeddingOfCover hQ)).isImmersion
  have H := map_shortExactLeft_sameNormal
    (J := (mfderiv 𝓘(ℝ, Fin 2 → ℝ) (𝓡 4)
      (fun y : WithAtlas S.carrier (P.chartedSpaceOfCover hP) => (y.toVal : W)) x).toLinearMap)
    (D := (mfderiv (𝓡 4) 𝓘(ℝ, E2) S.f x.toVal.val).toLinearMap)
    (J' := (mfderiv 𝓘(ℝ, Fin 2 → ℝ) (𝓡 4)
      (fun y : WithAtlas T.carrier (Q.chartedSpaceOfCover hQ) => (y.toVal : W')) (ψ x)).toLinearMap)
    (D' := (mfderiv (𝓡 4) 𝓘(ℝ, E2) T.f (ψ x).toVal.val).toLinearMap)
    (hPimm.mfderiv_injective (by simp) x) (P.tangent_normal_exact hP x.toVal)
    (isRegularPoint_iff.mp (P.regularOfCover hP x.toVal x.toVal.property))
    (hQimm.mfderiv_injective (by simp) (ψ x)) (Q.tangent_normal_exact hQ (ψ x).toVal)
    (isRegularPoint_iff.mp (Q.regularOfCover hQ (ψ x).toVal (ψ x).toVal.property))
    (by simp) (by simp) Dψ.toLinearEquiv Dφ.toLinearEquiv hJlin hDlin
    (o.orientationAt x.toVal.val) RegularPatch.normalOrientation
  have hPx : (orientationWithAtlas 𝓘(ℝ, Fin 2 → ℝ) (P.chartedSpaceOfCover hP)
      (P.tangentOrientation hP o)).orientationAt x =
      P.tangentOrientationAt hP o x.toVal := P.orientationAt_tangentOrientation hP o x.toVal
  have hQx : (orientationWithAtlas 𝓘(ℝ, Fin 2 → ℝ) (Q.chartedSpaceOfCover hQ)
      (Q.tangentOrientation hQ o')).orientationAt (ψ x) =
      Q.tangentOrientationAt hQ o' (ψ x).toVal :=
    Q.orientationAt_tangentOrientation hQ o' (ψ x).toVal
  rw [hPx, hQx]
  have hoφ' : _root_.Orientation.map (Fin 4) Dφ.toLinearEquiv (o.orientationAt x.toVal.val) =
      o'.orientationAt (ψ x).toVal.val := by
    rw [hcomm x]
    exact hoφ
  erw [hoφ'] at H
  exact H

/-- **Canonical Patch Independence of Surface Orientation**: `regularPatchCoverDiffeomorph`
between ANY two covering `RegularPatch`es `P₁, P₂` preserves `RegularPatch.tangentOrientation`. -/
theorem regularPatchCoverDiffeomorph_orientationPreserving {S : SurfaceData W}
    (P₁ P₂ : RegularPatch S) (h₁ : S.carrier ⊆ P₁.domain) (h₂ : S.carrier ⊆ P₂.domain)
    (o : TauCeti.Manifold.Orientation (𝓡 4) W (Fin 4))
    (x : WithAtlas S.carrier (P₁.chartedSpaceOfCover h₁)) :
    haveI := isManifold_withAtlas (P₁.isManifoldOfCover h₁)
    haveI := isManifold_withAtlas (P₂.isManifoldOfCover h₂)
    TauCeti.Manifold.Orientation.IsOrientationPreservingAt
      (orientationWithAtlas 𝓘(ℝ, Fin 2 → ℝ) (P₁.chartedSpaceOfCover h₁)
        (P₁.tangentOrientation h₁ o))
      (orientationWithAtlas 𝓘(ℝ, Fin 2 → ℝ) (P₂.chartedSpaceOfCover h₂)
        (P₂.tangentOrientation h₂ o))
      (regularPatchCoverDiffeomorph P₁ P₂ h₁ h₂) x := by
  have := isManifold_withAtlas (P₁.isManifoldOfCover h₁)
  have := isManifold_withAtlas (P₂.isManifoldOfCover h₂)
  exact regularPatch_ambient_pullback_orientationPreserving P₁ h₁ P₂ h₂ o o id
    (regularPatchCoverDiffeomorph P₁ P₂ h₁ h₂) x (fun _ => rfl)
    ((regularPatchCoverDiffeomorph P₁ P₂ h₁ h₂).contMDiff x)
    (((regularPatchCoverDiffeomorph P₁ P₂ h₁ h₂).isLocalDiffeomorph x).isInvertible_mfderiv
      (by simp))
    (TauCeti.Manifold.Orientation.isOrientationPreservingAt_id o x.toVal.val)
    Filter.EventuallyEq.rfl

/-- **`SameGerm` Invariance of Surface Orientation**: `regularPatchSameGermDiffeomorph` preserves
`RegularPatch.tangentOrientation`. -/
theorem regularPatchSameGermDiffeomorph_orientationPreserving {S T : SurfaceData W}
    (h : S.SameGerm T) (P : RegularPatch S) (hP : S.carrier ⊆ P.domain)
    (Q : RegularPatch T) (hQ : T.carrier ⊆ Q.domain)
    (o : TauCeti.Manifold.Orientation (𝓡 4) W (Fin 4))
    (x : WithAtlas S.carrier (P.chartedSpaceOfCover hP)) :
    haveI := isManifold_withAtlas (P.isManifoldOfCover hP)
    haveI := isManifold_withAtlas (Q.isManifoldOfCover hQ)
    TauCeti.Manifold.Orientation.IsOrientationPreservingAt
      (orientationWithAtlas 𝓘(ℝ, Fin 2 → ℝ) (P.chartedSpaceOfCover hP)
        (P.tangentOrientation hP o))
      (orientationWithAtlas 𝓘(ℝ, Fin 2 → ℝ) (Q.chartedSpaceOfCover hQ)
        (Q.tangentOrientation hQ o))
      (regularPatchSameGermDiffeomorph h P hP Q hQ) x := by
  have := isManifold_withAtlas (P.isManifoldOfCover hP)
  have := isManifold_withAtlas (Q.isManifoldOfCover hQ)
  exact regularPatch_ambient_pullback_orientationPreserving P hP Q hQ o o id
    (regularPatchSameGermDiffeomorph h P hP Q hQ) x (fun _ => rfl)
    ((regularPatchSameGermDiffeomorph h P hP Q hQ).contMDiff x)
    (((regularPatchSameGermDiffeomorph h P hP Q hQ).isLocalDiffeomorph x).isInvertible_mfderiv
      (by simp))
    (TauCeti.Manifold.Orientation.isOrientationPreservingAt_id o x.toVal.val)
    (h.2.symm.filter_mono (nhds_le_nhdsSet x.toVal.property))

/-- Pointwise orientation of a `RegularContinuation` equals the `tangentOrientationAt` of its
underlying covering patch. -/
theorem regularContinuation_orientationAt_eq {S : SurfaceData W} {hole : Set W}
    (C : RegularContinuation S hole)
    (o : TauCeti.Manifold.Orientation (𝓡 4) W (Fin 4)) (x : C.sheet.carrier) :
    letI := C.chartedSpace
    haveI := C.isManifold
    (C.orientation o).orientationAt x =
      C.regularPatch.tangentOrientationAt C.sheet_cover o x :=
  C.regularPatch.orientationAt_tangentOrientation C.sheet_cover o x

/-- Pointwise short-exact characterization of `RegularContinuation.orientation`. -/
theorem regularContinuation_shortExact_orientationAt {S : SurfaceData W} {hole : Set W}
    (C : RegularContinuation S hole)
    (o : TauCeti.Manifold.Orientation (𝓡 4) W (Fin 4)) (x : C.sheet.carrier) :
    letI := C.chartedSpace
    haveI := C.isManifold
    _root_.Orientation.shortExact
      (C.isSmoothEmbedding.isImmersion.mfderiv_injective (by simp) x)
      (C.regularPatch.tangent_normal_exact C.sheet_cover x)
      (isRegularPoint_iff.mp (C.regularPatch.regularOfCover C.sheet_cover x x.property))
      ((C.orientation o).orientationAt x) RegularPatch.normalOrientation (by simp) (by simp) =
      o.orientationAt (x : W) := by
  let := C.chartedSpace
  have := C.isManifold
  rw [regularContinuation_orientationAt_eq C o x]
  exact C.regularPatch.shortExact_tangentOrientationAt C.sheet_cover o x

/-- Reversing the ambient orientation `-o` negates `RegularContinuation.orientation`. -/
theorem regularContinuation_orientation_neg {S : SurfaceData W} {hole : Set W}
    (C : RegularContinuation S hole)
    (o : TauCeti.Manifold.Orientation (𝓡 4) W (Fin 4)) :
    letI := C.chartedSpace
    C.orientation (-o) = -(C.orientation o) :=
  regularPatch_tangentOrientation_neg C.regularPatch C.sheet_cover o

/-- Uniqueness of `RegularContinuation.orientation`. -/
theorem regularContinuation_orientation_unique {S : SurfaceData W} {hole : Set W}
    (C : RegularContinuation S hole)
    (o : TauCeti.Manifold.Orientation (𝓡 4) W (Fin 4)) :
    letI := C.chartedSpace
    haveI := C.isManifold
    ∀ q : TauCeti.Manifold.Orientation 𝓘(ℝ, Fin 2 → ℝ) C.sheet.carrier (Fin 2),
      (∀ x, q.orientationAt x = C.regularPatch.tangentOrientationAt C.sheet_cover o x) →
        q = C.orientation o :=
  C.regularPatch.tangentOrientation_unique C.sheet_cover o

/-- The overlap inclusion `regularContinuationInterToLeft` preserves continuation orientations. -/
theorem regularContinuationInterToLeft_orientationPreserving {S : SurfaceData W} {hole : Set W}
    (C₁ C₂ : RegularContinuation S hole)
    (o : TauCeti.Manifold.Orientation (𝓡 4) W (Fin 4))
    (x : WithAtlas (regularContinuationInter C₁ C₂).sheet.carrier
      (regularContinuationInter C₁ C₂).chartedSpace) :
    haveI := isManifold_withAtlas (regularContinuationInter C₁ C₂).isManifold
    haveI := isManifold_withAtlas C₁.isManifold
    TauCeti.Manifold.Orientation.IsOrientationPreservingAt
      (orientationWithAtlas 𝓘(ℝ, Fin 2 → ℝ) (regularContinuationInter C₁ C₂).chartedSpace
        ((regularContinuationInter C₁ C₂).orientation o))
      (orientationWithAtlas 𝓘(ℝ, Fin 2 → ℝ) C₁.chartedSpace (C₁.orientation o))
      (regularContinuationInterToLeft C₁ C₂) x := by
  have := isManifold_withAtlas (regularContinuationInter C₁ C₂).isManifold
  have := isManifold_withAtlas C₁.isManifold
  exact regularPatch_ambient_pullback_orientationPreserving
    (regularContinuationInter C₁ C₂).regularPatch (regularContinuationInter C₁ C₂).sheet_cover
    C₁.regularPatch C₁.sheet_cover o o id (regularContinuationInterToLeft C₁ C₂) x
    (fun _ => rfl)
    ((regularContinuationInterToLeft_contMDiff C₁ C₂) x)
    ((regularContinuationInterToLeft_isLocalDiffeomorph C₁ C₂ x).isInvertible_mfderiv (by simp))
    (TauCeti.Manifold.Orientation.isOrientationPreservingAt_id o x.toVal.val)
    Filter.EventuallyEq.rfl

/-- The overlap inclusion `regularContinuationInterToRight` preserves continuation orientations. -/
theorem regularContinuationInterToRight_orientationPreserving {S : SurfaceData W} {hole : Set W}
    (C₁ C₂ : RegularContinuation S hole)
    (o : TauCeti.Manifold.Orientation (𝓡 4) W (Fin 4))
    (x : WithAtlas (regularContinuationInter C₁ C₂).sheet.carrier
      (regularContinuationInter C₁ C₂).chartedSpace) :
    haveI := isManifold_withAtlas (regularContinuationInter C₁ C₂).isManifold
    haveI := isManifold_withAtlas C₂.isManifold
    TauCeti.Manifold.Orientation.IsOrientationPreservingAt
      (orientationWithAtlas 𝓘(ℝ, Fin 2 → ℝ) (regularContinuationInter C₁ C₂).chartedSpace
        ((regularContinuationInter C₁ C₂).orientation o))
      (orientationWithAtlas 𝓘(ℝ, Fin 2 → ℝ) C₂.chartedSpace (C₂.orientation o))
      (regularContinuationInterToRight C₁ C₂) x := by
  have := isManifold_withAtlas (regularContinuationInter C₁ C₂).isManifold
  have := isManifold_withAtlas C₂.isManifold
  exact regularPatch_ambient_pullback_orientationPreserving
    (regularContinuationInter C₁ C₂).regularPatch (regularContinuationInter C₁ C₂).sheet_cover
    C₂.regularPatch C₂.sheet_cover o o id (regularContinuationInterToRight C₁ C₂) x
    (fun _ => rfl)
    ((regularContinuationInterToRight_contMDiff C₁ C₂) x)
    ((regularContinuationInterToRight_isLocalDiffeomorph C₁ C₂ x).isInvertible_mfderiv (by simp))
    (TauCeti.Manifold.Orientation.isOrientationPreservingAt_id o x.toVal.val)
    Filter.EventuallyEq.rfl

/-- For a closed surface (`hole = ∅`), `regularContinuationEmptyHoleDiffeomorph` preserves the
framing-induced surface orientation. -/
theorem regularContinuationEmptyHoleDiffeomorph_orientationPreserving {S : SurfaceData W}
    (C : RegularContinuation S ∅) (P : RegularPatch S) (hP : S.carrier ⊆ P.domain)
    (o : TauCeti.Manifold.Orientation (𝓡 4) W (Fin 4))
    (x : WithAtlas C.sheet.carrier C.chartedSpace) :
    haveI := isManifold_withAtlas C.isManifold
    haveI := isManifold_withAtlas (P.isManifoldOfCover hP)
    TauCeti.Manifold.Orientation.IsOrientationPreservingAt
      (orientationWithAtlas 𝓘(ℝ, Fin 2 → ℝ) C.chartedSpace (C.orientation o))
      (orientationWithAtlas 𝓘(ℝ, Fin 2 → ℝ) (P.chartedSpaceOfCover hP)
        (P.tangentOrientation hP o))
      (regularContinuationEmptyHoleDiffeomorph C P hP) x := by
  have := isManifold_withAtlas C.isManifold
  have := isManifold_withAtlas (P.isManifoldOfCover hP)
  exact regularPatch_ambient_pullback_orientationPreserving
    C.regularPatch C.sheet_cover P hP o o id
    (regularContinuationEmptyHoleDiffeomorph C P hP) x (fun _ => rfl)
    ((regularContinuationEmptyHoleDiffeomorph C P hP).contMDiff x)
    (((regularContinuationEmptyHoleDiffeomorph C P hP).isLocalDiffeomorph x).isInvertible_mfderiv
      (by simp))
    (TauCeti.Manifold.Orientation.isOrientationPreservingAt_id o x.toVal.val)
    Filter.EventuallyEq.rfl

end SurfaceAndContinuationOrientation

end ExactSequenceAndSurfaceOrientation

/-! ### Section 6: Radial, Boundary & Punctured-Surface Orientations and Atlas Independence -/

section RadialBoundaryAndPuncturedOrientation

section GeneralBoundaryOrientationPreservation

/-- **General Boundary-Orientation Functoriality**: if `φ : M → N` is an orientation-preserving
local diffeomorphism between smooth oriented `2`-manifolds with boundary at a boundary point `x`,
and `φb` is its smooth boundary restriction with invertible derivative at `x`, then `φb` preserves
the canonical outward-first `TauCeti.boundaryOrientation` at `x`. -/
theorem isOrientationPreservingAt_boundary_of_isLocalDiffeomorphAt
    {M N : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]
    [IsManifold (𝓡∂ 2) ∞ M]
    [TopologicalSpace N] [ChartedSpace (EuclideanHalfSpace 2) N]
    [IsManifold (𝓡∂ 2) ∞ N]
    (oM : TauCeti.Manifold.Orientation (𝓡∂ 2) M (Fin 2))
    (oN : TauCeti.Manifold.Orientation (𝓡∂ 2) N (Fin 2))
    (φ : M → N)
    (φb : ↥((𝓡∂ 2).boundary M) → ↥((𝓡∂ 2).boundary N))
    (x : ↥((𝓡∂ 2).boundary M))
    (hcomm : ∀ y, (φb y : N) = φ (y : M))
    (hloc : IsLocalDiffeomorphAt (𝓡∂ 2) (𝓡∂ 2) ∞ φ (x : M))
    (hpres : TauCeti.Manifold.Orientation.IsOrientationPreservingAt oM oN φ (x : M))
    (hφb : ContMDiffAt (𝓡 1) (𝓡 1) ∞ φb x)
    (hφbinv : (mfderiv (𝓡 1) (𝓡 1) φb x).IsInvertible) :
    letI : IsManifold (𝓡 1) ∞ ↥((𝓡∂ 2).boundary M) := isManifold_boundary (n := 1) (k := ∞) M
    letI : IsManifold (𝓡 1) ∞ ↥((𝓡∂ 2).boundary N) := isManifold_boundary (n := 1) (k := ∞) N
    TauCeti.Manifold.Orientation.IsOrientationPreservingAt
      (TauCeti.boundaryOrientation (n := 1) oM)
      (TauCeti.boundaryOrientation (n := 1) oN) φb x := by
  have : IsManifold (𝓡 1) ∞ ↥((𝓡∂ 2).boundary M) := isManifold_boundary (n := 1) (k := ∞) M
  have : IsManifold (𝓡 1) ∞ ↥((𝓡∂ 2).boundary N) := isManifold_boundary (n := 1) (k := ∞) N
  obtain ⟨Db, hDb⟩ := hφbinv
  apply (TauCeti.Manifold.Orientation.isOrientationPreservingAt_iff_of_coe_eq
    (TauCeti.boundaryOrientation (n := 1) oM) (TauCeti.boundaryOrientation (n := 1) oN)
    φb x Db hDb).mpr
  let v : TangentSpace (𝓡∂ 2) (x : M) := -EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  have hv : IsOutwardPointing (x : M) v := isOutwardPointing_neg_single_zero x.property
  have hφv : IsOutwardPointing (φ (x : M)) (mfderiv (𝓡∂ 2) (𝓡∂ 2) φ (x : M) v) :=
    (hloc.isOutwardPointing_mfderiv_iff (by simp) v).mpr hv
  let b := ((TauCeti.boundaryOrientation (n := 1) oM).orientationAt x).someBasis (by simp)
  have hb_or : b.orientation = (TauCeti.boundaryOrientation (n := 1) oM).orientationAt x :=
    _root_.Orientation.someBasis_orientation _ _
  let bb := b.map Db.toLinearEquiv
  have hincN : MDifferentiableAt (𝓡 1) (𝓡∂ 2)
      (Subtype.val : ↥((𝓡∂ 2).boundary N) → N) (φb x) :=
    ((isImmersion_subtypeVal_boundary (n := 1) (k := ∞) N).contMDiff (φb x)).mdifferentiableAt
      (by simp)
  have hcomp_bd : ∀ i, mfderiv (𝓡 1) (𝓡∂ 2) (fun y : ↥((𝓡∂ 2).boundary M) => φ (y : M)) x (b i) =
      (mfderiv (𝓡 1) (𝓡∂ 2) (Subtype.val : ↥((𝓡∂ 2).boundary N) → N) (φb x)) (bb i) := by
    have hfun : (fun y : ↥((𝓡∂ 2).boundary M) => φ (y : M)) =
        (Subtype.val : ↥((𝓡∂ 2).boundary N) → N) ∘ φb := funext fun y => (hcomm y).symm
    intro i
    have hcomp := mfderiv_comp x hincN (hφb.mdifferentiableAt (by simp))
    have hpt := congrArg (fun L => L (b i)) hcomp
    change mfderiv (𝓡 1) (𝓡∂ 2) ((Subtype.val : ↥((𝓡∂ 2).boundary N) → N) ∘ φb) x (b i) =
      mfderiv (𝓡 1) (𝓡∂ 2) (Subtype.val : ↥((𝓡∂ 2).boundary N) → N) (φb x)
        (mfderiv (𝓡 1) (𝓡 1) φb x (b i)) at hpt
    rw [← hfun, ← hDb] at hpt
    exact hpt
  obtain ⟨Dφ, hDφ⟩ := hloc.isInvertible_mfderiv (by simp)
  have hincM : MDifferentiableAt (𝓡 1) (𝓡∂ 2)
      (Subtype.val : ↥((𝓡∂ 2).boundary M) → M) x :=
    ((isImmersion_subtypeVal_boundary (n := 1) (k := ∞) M).contMDiff x).mdifferentiableAt (by simp)
  let bM_vec : Fin 2 → TangentSpace (𝓡∂ 2) (x : M) := Fin.cons v (fun i =>
    mfderiv (𝓡 1) (𝓡∂ 2) (Subtype.val : ↥((𝓡∂ 2).boundary M) → M) x (b i))
  have hM_li : LinearIndependent ℝ bM_vec := by
    have hsub := mfderiv_subtypeVal_boundary x
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hg0 : g 0 = 0 := by
      have h0 := congrArg (fun w => mvfderiv (𝓡∂ 2)
        (fun q => ((chartAt (EuclideanHalfSpace 2) (x : M) q).val 0)) (x : M) w) hg
      rw [map_sum, map_zero, Fin.sum_univ_two] at h0
      have hv_neg : mvfderiv (𝓡∂ 2)
          (fun q => ((chartAt (EuclideanHalfSpace 2) (x : M) q).val 0)) (x : M) v < 0 :=
        (isOutwardPointing_iff_mvfderiv_chartAt_normal_neg x.property v).mp hv
      have hb_zero : mvfderiv (𝓡∂ 2)
          (fun q => ((chartAt (EuclideanHalfSpace 2) (x : M) q).val 0)) (x : M)
          (mfderiv (𝓡 1) (𝓡∂ 2) (Subtype.val : ↥((𝓡∂ 2).boundary M) → M) x (b 0)) = 0 := by
        rw [mvfderiv_chartAt_normal_apply, hsub, mfderiv_extChartAt_self]
        change (EuclideanSpace.proj (0 : Fin 2)).toLinearMap
          (euclideanHalfSpaceBoundaryParam 1 (b 0)) = 0
        have hex := exact_boundaryParam_of_pos (EuclideanSpace.proj (0 : Fin 2)).toLinearMap
          zero_lt_one (fun v => (one_mul _).symm)
        exact (hex _).mpr ⟨b 0, rfl⟩
      have h1 : bM_vec 0 = v := rfl
      have h2 : bM_vec 1 =
          mfderiv (𝓡 1) (𝓡∂ 2) (Subtype.val : ↥((𝓡∂ 2).boundary M) → M) x (b 0) := rfl
      rw [h1, h2, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hb_zero, mul_zero, add_zero] at h0
      exact (mul_eq_zero.mp h0).resolve_right (ne_of_lt hv_neg)
    have hg1 : g 1 = 0 := by
      rw [Fin.sum_univ_two, hg0, zero_smul, zero_add] at hg
      have h2 : bM_vec 1 =
          mfderiv (𝓡 1) (𝓡∂ 2) (Subtype.val : ↥((𝓡∂ 2).boundary M) → M) x (b 0) := rfl
      rw [h2] at hg
      have hinj := (isImmersion_subtypeVal_boundary (n := 1) (k := ∞) M).mfderiv_injective
        (by simp) x
      have hsm : g 1 • b 0 = 0 := hinj (by simpa only [map_smul, map_zero] using hg)
      exact (smul_eq_zero.mp hsm).resolve_right (b.ne_zero 0)
    intro i
    fin_cases i <;> assumption
  let bM : Basis (Fin 2) ℝ (TangentSpace (𝓡∂ 2) (x : M)) :=
    basisOfLinearIndependentOfCardEqFinrank hM_li (by simp)
  let b' : Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)) := bM.map Dφ.toLinearEquiv
  let w0 : EuclideanSpace ℝ (Fin 2) := mfderiv (𝓡∂ 2) (𝓡∂ 2) φ (x : M) v
  have hb'_eq : ⇑b' = Fin.cons w0 (fun i =>
      mfderiv (𝓡 1) (𝓡∂ 2) (fun y : ↥((𝓡∂ 2).boundary M) => φ (y : M)) x (b i)) := by
    have hcompM : mfderiv (𝓡 1) (𝓡∂ 2) (fun y : ↥((𝓡∂ 2).boundary M) => φ (y : M)) x =
        (mfderiv (𝓡∂ 2) (𝓡∂ 2) φ (x : M)).comp
          (mfderiv (𝓡 1) (𝓡∂ 2) (Subtype.val : ↥((𝓡∂ 2).boundary M) → M) x) :=
      mfderiv_comp x (hloc.mdifferentiableAt (by simp)) hincM
    funext i
    have hbi : b' i = Dφ (bM_vec i) := by
      change (bM.map Dφ.toLinearEquiv) i = Dφ (bM_vec i)
      rw [Basis.map_apply, show (bM i : TangentSpace (𝓡∂ 2) (x : M)) = bM_vec i from
        congrFun (coe_basisOfLinearIndependentOfCardEqFinrank hM_li (by simp)) i]
      rfl
    rw [hbi]
    refine Fin.cases ?_ (fun j => ?_) i
    · exact congrArg (fun L => L v) hDφ
    · change Dφ (mfderiv (𝓡 1) (𝓡∂ 2) (Subtype.val : ↥((𝓡∂ 2).boundary M) → M) x (b j)) =
        mfderiv (𝓡 1) (𝓡∂ 2) (fun y : ↥((𝓡∂ 2).boundary M) => φ (y : M)) x (b j)
      rw [hcompM, ContinuousLinearMap.comp_apply]
      exact congrArg
        (fun L : TangentSpace (𝓡∂ 2) (x : M) →L[ℝ] TangentSpace (𝓡∂ 2) (φ (x : M)) =>
          L (mfderiv (𝓡 1) (𝓡∂ 2) (Subtype.val : ↥((𝓡∂ 2).boundary M) → M) x (b j))) hDφ
  have hb'_or : b'.orientation = oN.orientationAt (φ (x : M)) :=
    (boundaryOrientation_spec_of_isOrientationPreservingAt x hpres hv b b' hb'_eq).mp hb_or
  have hφv' : IsOutwardPointing (φb x : N) w0 := (hcomm x).symm ▸ hφv
  have hb'_or' : b'.orientation = oN.orientationAt (φb x : N) := (hcomm x).symm ▸ hb'_or
  have hb'_eqN : ⇑b' = Fin.cons w0 (fun i =>
      mfderiv (𝓡 1) (𝓡∂ 2) (Subtype.val : ↥((𝓡∂ 2).boundary N) → N) (φb x) (bb i)) := by
    funext i
    rw [congrFun hb'_eq i]
    refine Fin.cases rfl (fun j => ?_) i
    exact hcomp_bd j
  have hspecN : bb.orientation =
      (TauCeti.boundaryOrientation (n := 1) oN).orientationAt (φb x) :=
    (boundaryOrientation_spec oN (φb x) hφv' bb b' hb'_eqN).mpr hb'_or'
  rw [← hb_or, ← Basis.orientation_map]
  exact hspecN

end GeneralBoundaryOrientationPreservation

section RadialAndBoundaryOrientationSynthesis

variable (L : FramedLink)

/-- Explicit `shortExactLeft` formula for the exterior orientation of a framed link's radial
cone. -/
theorem framedCone_exteriorOrientationAt_eq_shortExactLeft :
    letI := FramedCone.exteriorChartedSpace L
    haveI := FramedCone.exterior_isManifold L
    ∀ x : FramedCone.exterior L,
      (FramedCone.exteriorOrientation L).orientationAt x =
        _root_.Orientation.shortExactLeft (a := 2) (c := 2)
          (FramedCone.exterior_mfderiv_injective L x)
          (FramedCone.exterior_normal_exact L x)
          (isRegularPoint_iff.mp ((FramedCone.patch L).regularOfCover (FramedCone.cover L)
            (FramedCone.exteriorToCone L x) x.property.1))
          (by simp) (by simp)
          (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.orientation
          RegularPatch.normalOrientation := by
  let := FramedCone.exteriorChartedSpace L
  have := FramedCone.exterior_isManifold L
  intro x
  symm
  exact (_root_.Orientation.shortExactLeft_eq_iff _ _ _ _ _ _ _ _).mpr
    (FramedCone.exterior_shortExact L x)

/-- Uniqueness of `FramedCone.exteriorOrientation L` via its short-exact characterization. -/
theorem framedCone_exteriorOrientation_unique_shortExact :
    letI := FramedCone.exteriorChartedSpace L
    haveI := FramedCone.exterior_isManifold L
    ∀ q : TauCeti.Manifold.Orientation (𝓡∂ 2) (FramedCone.exterior L) (Fin 2),
      (∀ x : FramedCone.exterior L,
        _root_.Orientation.shortExact (FramedCone.exterior_mfderiv_injective L x)
          (FramedCone.exterior_normal_exact L x)
          (isRegularPoint_iff.mp ((FramedCone.patch L).regularOfCover (FramedCone.cover L)
            (FramedCone.exteriorToCone L x) x.property.1))
          (q.orientationAt x) RegularPatch.normalOrientation (by simp) (by simp) =
            (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.orientation) →
      q = FramedCone.exteriorOrientation L := by
  let := FramedCone.exteriorChartedSpace L
  have := FramedCone.exterior_isManifold L
  intro q hq
  refine TauCeti.Manifold.Orientation.ext fun x => ?_
  rw [framedCone_exteriorOrientationAt_eq_shortExactLeft L x]
  symm
  exact (_root_.Orientation.shortExactLeft_eq_iff _ _ _ _ _ _ _ _).mpr (hq x)

/-- The inverse of `exteriorBoundaryDiffeomorph` preserves the independently fixed `linkOrientation`
to the canonical outward-first `boundaryOrientation`. -/
theorem framedCone_exteriorBoundaryDiffeomorph_symm_independentOrientationPreserving :
    letI := FramedCone.exteriorChartedSpace L
    haveI := FramedCone.exterior_isManifold L
    haveI := isManifold_boundary (n := 1) (k := ∞) (FramedCone.exterior L)
    letI := framedLinkChartedSpace L
    haveI := isManifold_framedLink L
    ∀ y : linkSupport L,
      TauCeti.Manifold.Orientation.IsOrientationPreservingAt
        (linkOrientation L) (FramedCone.boundaryOrientation L)
        (FramedCone.exteriorBoundaryDiffeomorph L).symm y := by
  let := FramedCone.exteriorChartedSpace L
  have := FramedCone.exterior_isManifold L
  have := isManifold_boundary (n := 1) (k := ∞) (FramedCone.exterior L)
  let := framedLinkChartedSpace L
  have := isManifold_framedLink L
  intro y
  rw [← FramedCone.linkBoundaryOrientation_eq_linkOrientation L]
  exact FramedCone.exteriorBoundaryDiffeomorph_symm_orientationPreserving L y

/-- Pulling back the independently defined `linkOrientation L` along `exteriorBoundaryDiffeomorph L`
recovers the canonical outward-first `FramedCone.boundaryOrientation L`. -/
theorem framedCone_pullback_linkOrientation_eq_boundaryOrientation :
    letI := FramedCone.exteriorChartedSpace L
    haveI := FramedCone.exterior_isManifold L
    haveI := isManifold_boundary (n := 1) (k := ∞) (FramedCone.exterior L)
    letI := framedLinkChartedSpace L
    haveI := isManifold_framedLink L
    (linkOrientation L).pullback
      ((FramedCone.exteriorBoundaryDiffeomorph L).contMDiff.of_le (by simp))
      (fun x => ((FramedCone.exteriorBoundaryDiffeomorph L).isLocalDiffeomorph x
        ).isInvertible_mfderiv (by simp))
      (by simp) = FramedCone.boundaryOrientation L := by
  let := FramedCone.exteriorChartedSpace L
  have := FramedCone.exterior_isManifold L
  have := isManifold_boundary (n := 1) (k := ∞) (FramedCone.exterior L)
  let := framedLinkChartedSpace L
  have := isManifold_framedLink L
  symm
  exact (TauCeti.Manifold.Orientation.eq_pullback_iff (linkOrientation L)
    ((FramedCone.exteriorBoundaryDiffeomorph L).contMDiff.of_le (by simp))
    (fun x => ((FramedCone.exteriorBoundaryDiffeomorph L).isLocalDiffeomorph x
      ).isInvertible_mfderiv (by simp))
    (by simp)).mpr (FramedCone.exteriorBoundaryDiffeomorph_independentOrientationPreserving L)

/-- Short-exact characterization of `FramedCone.boundaryKernelTangentOrientationAt`. -/
theorem framedCone_boundaryKernelTangentOrientationAt_shortExact :
    letI := FramedCone.exteriorChartedSpace L
    haveI := FramedCone.exterior_isManifold L
    haveI := isManifold_boundary (n := 1) (k := ∞) (FramedCone.exterior L)
    ∀ x : ↥((𝓡∂ 2).boundary (FramedCone.exterior L)),
      _root_.Orientation.shortExact (a := 1) (c := 3)
        ((FramedCone.boundary_isSmoothEmbedding L).isImmersion.mfderiv_injective (by simp) x)
        (LinearMap.exact_iff.mpr (FramedCone.boundary_range_mfderiv L x).symm)
        (surjective_linkNormalDerivative L (FramedCone.exteriorBoundaryDiffeomorph L x))
        ((FramedCone.boundaryOrientation L).orientationAt x)
        linkNormalRadiusBasis.orientation (by simp) (by simp) =
        (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.orientation := by
  let := FramedCone.exteriorChartedSpace L
  have := FramedCone.exterior_isManifold L
  have := isManifold_boundary (n := 1) (k := ∞) (FramedCone.exterior L)
  intro x
  rw [← FramedCone.boundaryKernelTangentOrientationAt_eq L x]
  exact _root_.Orientation.shortExact_shortExactLeft _ _ _ _ _ _ _

/-- Reversing `FramedCone.exteriorOrientation L` reverses `FramedCone.boundaryOrientation L`. -/
theorem framedCone_boundaryOrientation_neg :
    letI := FramedCone.exteriorChartedSpace L
    haveI := FramedCone.exterior_isManifold L
    haveI := isManifold_boundary (n := 1) (k := ∞) (FramedCone.exterior L)
    TauCeti.boundaryOrientation (n := 1) (-(FramedCone.exteriorOrientation L)) =
      -(FramedCone.boundaryOrientation L) := by
  let := FramedCone.exteriorChartedSpace L
  have := FramedCone.exterior_isManifold L
  have := isManifold_boundary (n := 1) (k := ∞) (FramedCone.exterior L)
  exact TauCeti.boundaryOrientation_neg (FramedCone.exteriorOrientation L)

end RadialAndBoundaryOrientationSynthesis

section PuncturedSurfaceOrientationAndIndependence

variable {W : Type} [TopologicalSpace W] [ChartedSpace E4 W] [IsManifold (𝓡 4) ∞ W]
  {H : FramedLink → Type} {o : TauCeti.Manifold.Orientation (𝓡 4) W (Fin 4)}
  {c : SurfaceData W}

/-- The tangent plane of a punctured filling carrier and the original normal differential form an
exact sequence at every point, including input boundaries. -/
theorem fillingCut_normal_exact (F : Filling H W o c)
    (g : ∀ i, InputBallFunction (F.chart i))
    (C : RegularContinuation F.surface (⋃ i, F.chart i '' ball (0 : E4) 1)) :
    letI := FillingCut.chartedSpace F g C
    ∀ x : F.surface.carrier,
      Exact (mfderiv (𝓡∂ 2) (𝓡 4) (Subtype.val : F.surface.carrier → W) x).toLinearMap
        (mfderiv (𝓡 4) 𝓘(ℝ, E2) F.surface.f (x : W)).toLinearMap := by
  let := FillingCut.chartedSpace F g C
  intro x
  exact LinearMap.exact_iff.mpr (FillingCut.range_mfderiv F g C x).symm

/-- **Global Short-Exact Characterization of Punctured-Surface Orientation**: at every point
`x : F.surface.carrier` (including input boundaries), the tangent-first exact-sequence orientation
of `FillingCut.orientation F g C` and `RegularPatch.normalOrientation` recovers the ambient
orientation `o.orientationAt x`. -/
theorem fillingCut_shortExact_orientationAt (F : Filling H W o c)
    (g : ∀ i, InputBallFunction (F.chart i))
    (C : RegularContinuation F.surface (⋃ i, F.chart i '' ball (0 : E4) 1)) :
    letI := FillingCut.chartedSpace F g C
    haveI := FillingCut.isManifold F g C
    ∀ x : F.surface.carrier,
      _root_.Orientation.shortExact
        (FillingCut.injective_mfderiv F g C x)
        (fillingCut_normal_exact F g C x)
        (F.isFramedSurface.submersion (x : W) x.property)
        ((FillingCut.orientation F g C).orientationAt x) RegularPatch.normalOrientation
        (by simp) (by simp) = o.orientationAt (x : W) := by
  let := FillingCut.chartedSpace F g C
  have := FillingCut.isManifold F g C
  let := C.chartedSpace
  have := C.isManifold
  intro x
  obtain ⟨D, hD, hoD⟩ :=
    (TauCeti.Manifold.Orientation.isOrientationPreservingAt_iff
      (FillingCut.orientation F g C) (C.orientation o)
      (FillingCut.toContinuation F g C) x).mp
      (FillingCut.toContinuation_orientationPreserving F g C x)
  have hcomp := mfderiv_comp x
    (C.isSmoothEmbedding.contMDiff.mdifferentiableAt (by simp))
    ((FillingCut.toContinuation_contMDiff F g C).mdifferentiableAt (by simp))
  change mfderiv (𝓡∂ 2) (𝓡 4) (Subtype.val : F.surface.carrier → W) x = _ at hcomp
  rw [← hD] at hcomp
  have H := _root_.Orientation.map_shortExact
    (FillingCut.injective_mfderiv F g C x) (fillingCut_normal_exact F g C x)
    (F.isFramedSurface.submersion (x : W) x.property) (by simp) (by simp)
    (C.isSmoothEmbedding.isImmersion.mfderiv_injective (by simp)
      (FillingCut.toContinuation F g C x))
    (C.regularPatch.tangent_normal_exact C.sheet_cover (FillingCut.toContinuation F g C x))
    (F.isFramedSurface.submersion (x : W) x.property)
    D.toLinearEquiv (LinearEquiv.refl ℝ (TangentSpace (𝓡 4) (x : W))) (LinearEquiv.refl ℝ E2)
    (congrArg ContinuousLinearMap.toLinearMap hcomp.symm) rfl
    ((FillingCut.orientation F g C).orientationAt x) RegularPatch.normalOrientation
  erw [_root_.Orientation.map_refl, _root_.Orientation.map_refl] at H
  simp only [hoD] at H
  erw [Equiv.refl_apply, Equiv.refl_apply] at H
  exact H.trans (regularContinuation_shortExact_orientationAt C o
    (FillingCut.toContinuation F g C x))

/-- Explicit `shortExactLeft` formula for `FillingCut.orientation F g C` at every point. -/
theorem fillingCut_orientationAt_eq_shortExactLeft (F : Filling H W o c)
    (g : ∀ i, InputBallFunction (F.chart i))
    (C : RegularContinuation F.surface (⋃ i, F.chart i '' ball (0 : E4) 1)) :
    letI := FillingCut.chartedSpace F g C
    haveI := FillingCut.isManifold F g C
    ∀ x : F.surface.carrier,
      (FillingCut.orientation F g C).orientationAt x =
        _root_.Orientation.shortExactLeft (a := 2) (c := 2)
          (FillingCut.injective_mfderiv F g C x)
          (fillingCut_normal_exact F g C x)
          (F.isFramedSurface.submersion (x : W) x.property)
          (by simp) (by simp) (o.orientationAt (x : W)) RegularPatch.normalOrientation := by
  let := FillingCut.chartedSpace F g C
  have := FillingCut.isManifold F g C
  intro x
  symm
  exact (_root_.Orientation.shortExactLeft_eq_iff _ _ _ _ _ _ _ _).mpr
    (fillingCut_shortExact_orientationAt F g C x)

/-- **Uniqueness of Punctured-Surface Orientation**: `FillingCut.orientation F g C` is the unique
manifold orientation on `F.surface.carrier` satisfying the tangent-first normal exact-sequence
convention. -/
theorem fillingCut_orientation_unique (F : Filling H W o c)
    (g : ∀ i, InputBallFunction (F.chart i))
    (C : RegularContinuation F.surface (⋃ i, F.chart i '' ball (0 : E4) 1)) :
    letI := FillingCut.chartedSpace F g C
    haveI := FillingCut.isManifold F g C
    ∀ q : TauCeti.Manifold.Orientation (𝓡∂ 2) F.surface.carrier (Fin 2),
      (∀ x : F.surface.carrier,
        _root_.Orientation.shortExact
          (FillingCut.injective_mfderiv F g C x)
          (fillingCut_normal_exact F g C x)
          (F.isFramedSurface.submersion (x : W) x.property)
          (q.orientationAt x) RegularPatch.normalOrientation (by simp) (by simp) =
            o.orientationAt (x : W)) →
      q = FillingCut.orientation F g C := by
  let := FillingCut.chartedSpace F g C
  have := FillingCut.isManifold F g C
  intro q hq
  refine TauCeti.Manifold.Orientation.ext fun x => ?_
  rw [fillingCut_orientationAt_eq_shortExactLeft F g C x]
  symm
  exact (_root_.Orientation.shortExactLeft_eq_iff _ _ _ _ _ _ _ _).mpr (hq x)

/-- Ambient-smoothness characterization on
`WithAtlas F.surface.carrier (FillingCut.chartedSpace F g C)`. -/
theorem fillingCut_contMDiffOn_iff_coe_withAtlas {E A X : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace A]
    {J : ModelWithCorners ℝ E A} [TopologicalSpace X] [ChartedSpace A X]
    (F : Filling H W o c)
    (g : ∀ i, InputBallFunction (F.chart i))
    (C : RegularContinuation F.surface (⋃ i, F.chart i '' ball (0 : E4) 1))
    (f : X → WithAtlas F.surface.carrier (FillingCut.chartedSpace F g C)) (s : Set X) :
    ContMDiffOn J (𝓡∂ 2) ∞ f s ↔
      ContMDiffOn J (𝓡 4) ∞ ((fun y : WithAtlas F.surface.carrier
        (FillingCut.chartedSpace F g C) => (y.toVal : W)) ∘ f) s :=
  FillingCut.contMDiffOn_iff_coe F g C f s

/-- **Canonical Atlas Independence for Punctured Fillings**: for ANY two choices `(g₁, C₁)` and
`(g₂, C₂)` of input ball defining functions and regular continuations of a filling `F`, the
identity map on `F.surface.carrier` is a smooth `C^∞` diffeomorphism with boundary. -/
def fillingCutAtlasDiffeomorph (F : Filling H W o c)
    (g₁ g₂ : ∀ i, InputBallFunction (F.chart i))
    (C₁ C₂ : RegularContinuation F.surface (⋃ i, F.chart i '' ball (0 : E4) 1)) :
    WithAtlas F.surface.carrier (FillingCut.chartedSpace F g₁ C₁) ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯
      WithAtlas F.surface.carrier (FillingCut.chartedSpace F g₂ C₂) where
  toFun x := WithAtlas.ofVal x.toVal
  invFun x := WithAtlas.ofVal x.toVal
  left_inv _ := rfl
  right_inv _ := rfl
  contMDiff_toFun := by
    rw [← contMDiffOn_univ, fillingCut_contMDiffOn_iff_coe_withAtlas F g₂ C₂, contMDiffOn_univ]
    exact FillingCut.contMDiff_coe F g₁ C₁
  contMDiff_invFun := by
    rw [← contMDiffOn_univ, fillingCut_contMDiffOn_iff_coe_withAtlas F g₁ C₁, contMDiffOn_univ]
    exact FillingCut.contMDiff_coe F g₂ C₂

/-- `fillingCutAtlasDiffeomorph` preserves ambient points verbatim. -/
@[simp] theorem fillingCutAtlasDiffeomorph_apply (F : Filling H W o c)
    (g₁ g₂ : ∀ i, InputBallFunction (F.chart i))
    (C₁ C₂ : RegularContinuation F.surface (⋃ i, F.chart i '' ball (0 : E4) 1))
    (x : WithAtlas F.surface.carrier (FillingCut.chartedSpace F g₁ C₁)) :
    ((fillingCutAtlasDiffeomorph F g₁ g₂ C₁ C₂ x).toVal : W) = (x.toVal : W) := rfl

/-- Symmetry of `fillingCutAtlasDiffeomorph`. -/
theorem fillingCutAtlasDiffeomorph_symm (F : Filling H W o c)
    (g₁ g₂ : ∀ i, InputBallFunction (F.chart i))
    (C₁ C₂ : RegularContinuation F.surface (⋃ i, F.chart i '' ball (0 : E4) 1)) :
    (fillingCutAtlasDiffeomorph F g₁ g₂ C₁ C₂).symm =
      fillingCutAtlasDiffeomorph F g₂ g₁ C₂ C₁ := rfl

/-- Transitivity of `fillingCutAtlasDiffeomorph`. -/
theorem fillingCutAtlasDiffeomorph_trans (F : Filling H W o c)
    (g₁ g₂ g₃ : ∀ i, InputBallFunction (F.chart i))
    (C₁ C₂ C₃ : RegularContinuation F.surface (⋃ i, F.chart i '' ball (0 : E4) 1)) :
    (fillingCutAtlasDiffeomorph F g₁ g₂ C₁ C₂).trans
      (fillingCutAtlasDiffeomorph F g₂ g₃ C₂ C₃) =
      fillingCutAtlasDiffeomorph F g₁ g₃ C₁ C₃ := rfl

/-- **Canonical Orientation Independence for Punctured Fillings**: `fillingCutAtlasDiffeomorph`
preserves `FillingCut.orientation` independently of the choices of `(g₁, C₁)` and `(g₂, C₂)`. -/
theorem fillingCutAtlasDiffeomorph_orientationPreserving (F : Filling H W o c)
    (g₁ g₂ : ∀ i, InputBallFunction (F.chart i))
    (C₁ C₂ : RegularContinuation F.surface (⋃ i, F.chart i '' ball (0 : E4) 1))
    (x : WithAtlas F.surface.carrier (FillingCut.chartedSpace F g₁ C₁)) :
    haveI := isManifold_withAtlas (FillingCut.isManifold F g₁ C₁)
    haveI := isManifold_withAtlas (FillingCut.isManifold F g₂ C₂)
    TauCeti.Manifold.Orientation.IsOrientationPreservingAt
      (orientationWithAtlas (𝓡∂ 2) (FillingCut.chartedSpace F g₁ C₁)
        (FillingCut.orientation F g₁ C₁))
      (orientationWithAtlas (𝓡∂ 2) (FillingCut.chartedSpace F g₂ C₂)
        (FillingCut.orientation F g₂ C₂))
      (fillingCutAtlasDiffeomorph F g₁ g₂ C₁ C₂) x := by
  have := isManifold_withAtlas (FillingCut.isManifold F g₁ C₁)
  have := isManifold_withAtlas (FillingCut.isManifold F g₂ C₂)
  obtain ⟨D, hD⟩ :=
    ((fillingCutAtlasDiffeomorph F g₁ g₂ C₁ C₂).isLocalDiffeomorph x).isInvertible_mfderiv
      (by simp)
  apply (TauCeti.Manifold.Orientation.isOrientationPreservingAt_iff_of_coe_eq
    (orientationWithAtlas (𝓡∂ 2) (FillingCut.chartedSpace F g₁ C₁)
      (FillingCut.orientation F g₁ C₁))
    (orientationWithAtlas (𝓡∂ 2) (FillingCut.chartedSpace F g₂ C₂)
      (FillingCut.orientation F g₂ C₂))
    (fillingCutAtlasDiffeomorph F g₁ g₂ C₁ C₂) x D hD).mpr
  have h2sm : ContMDiff (𝓡∂ 2) (𝓡 4) ∞
      (fun y : WithAtlas F.surface.carrier (FillingCut.chartedSpace F g₂ C₂) => (y.toVal : W)) :=
    FillingCut.contMDiff_coe F g₂ C₂
  have hcomp := mfderiv_comp x (h2sm.mdifferentiableAt (by simp))
    ((fillingCutAtlasDiffeomorph F g₁ g₂ C₁ C₂).contMDiff.mdifferentiableAt (by simp))
  change mfderiv (𝓡∂ 2) (𝓡 4)
    (fun y : WithAtlas F.surface.carrier (FillingCut.chartedSpace F g₁ C₁) => (y.toVal : W)) x =
      _ at hcomp
  rw [← hD] at hcomp
  have H := map_shortExactLeft_sameNormal
    (J := (mfderiv (𝓡∂ 2) (𝓡 4)
      (fun y : WithAtlas F.surface.carrier (FillingCut.chartedSpace F g₁ C₁) => (y.toVal : W))
      x).toLinearMap)
    (D := (mfderiv (𝓡 4) 𝓘(ℝ, E2) F.surface.f x.toVal.val).toLinearMap)
    (J' := (mfderiv (𝓡∂ 2) (𝓡 4)
      (fun y : WithAtlas F.surface.carrier (FillingCut.chartedSpace F g₂ C₂) => (y.toVal : W))
      (fillingCutAtlasDiffeomorph F g₁ g₂ C₁ C₂ x)).toLinearMap)
    (D' := (mfderiv (𝓡 4) 𝓘(ℝ, E2) F.surface.f x.toVal.val).toLinearMap)
    (FillingCut.injective_mfderiv F g₁ C₁ x.toVal)
    (fillingCut_normal_exact F g₁ C₁ x.toVal)
    (F.isFramedSurface.submersion x.toVal.val x.toVal.property)
    (FillingCut.injective_mfderiv F g₂ C₂ x.toVal)
    (fillingCut_normal_exact F g₂ C₂ x.toVal)
    (F.isFramedSurface.submersion x.toVal.val x.toVal.property)
    (by simp) (by simp)
    D.toLinearEquiv (LinearEquiv.refl ℝ (TangentSpace (𝓡 4) x.toVal.val))
    (congrArg ContinuousLinearMap.toLinearMap hcomp.symm) rfl
    (o.orientationAt x.toVal.val) RegularPatch.normalOrientation
  have h1 : (orientationWithAtlas (𝓡∂ 2) (FillingCut.chartedSpace F g₁ C₁)
      (FillingCut.orientation F g₁ C₁)).orientationAt x =
      _root_.Orientation.shortExactLeft (a := 2) (c := 2)
        (FillingCut.injective_mfderiv F g₁ C₁ x.toVal)
        (fillingCut_normal_exact F g₁ C₁ x.toVal)
        (F.isFramedSurface.submersion x.toVal.val x.toVal.property)
        (by simp) (by simp) (o.orientationAt x.toVal.val) RegularPatch.normalOrientation :=
    fillingCut_orientationAt_eq_shortExactLeft F g₁ C₁ x.toVal
  have h2 : (orientationWithAtlas (𝓡∂ 2) (FillingCut.chartedSpace F g₂ C₂)
      (FillingCut.orientation F g₂ C₂)).orientationAt
      (fillingCutAtlasDiffeomorph F g₁ g₂ C₁ C₂ x) =
      _root_.Orientation.shortExactLeft (a := 2) (c := 2)
        (FillingCut.injective_mfderiv F g₂ C₂ x.toVal)
        (fillingCut_normal_exact F g₂ C₂ x.toVal)
        (F.isFramedSurface.submersion x.toVal.val x.toVal.property)
        (by simp) (by simp) (o.orientationAt x.toVal.val) RegularPatch.normalOrientation :=
    fillingCut_orientationAt_eq_shortExactLeft F g₂ C₂ x.toVal
  rw [h1, h2]
  have hO : _root_.Orientation.map (Fin 4) (LinearEquiv.refl ℝ (TangentSpace (𝓡 4) x.toVal.val))
      (o.orientationAt x.toVal.val) = o.orientationAt x.toVal.val := by
    simp only [_root_.Orientation.map_refl, Equiv.refl_apply]
  erw [hO] at H
  exact H

/-- Canonical outward-first manifold orientation on the boundary of a punctured filling carrier. -/
def fillingCutBoundaryOrientation (F : Filling H W o c)
    (g : ∀ i, InputBallFunction (F.chart i))
    (C : RegularContinuation F.surface (⋃ i, F.chart i '' ball (0 : E4) 1)) :
    haveI := isManifold_withAtlas (FillingCut.isManifold F g C)
    TauCeti.Manifold.Orientation (𝓡 1)
      ↥((𝓡∂ 2).boundary (WithAtlas F.surface.carrier (FillingCut.chartedSpace F g C))) (Fin 1) :=
  haveI := isManifold_withAtlas (FillingCut.isManifold F g C)
  TauCeti.boundaryOrientation (n := 1)
    (orientationWithAtlas (𝓡∂ 2) (FillingCut.chartedSpace F g C) (FillingCut.orientation F g C))

/-- Canonical smooth diffeomorphism between the manifold boundaries of two punctured-surface
atlases `(g₁, C₁)` and `(g₂, C₂)` of the same filling `F`. -/
def fillingCutAtlasBoundaryDiffeomorph (F : Filling H W o c)
    (g₁ g₂ : ∀ i, InputBallFunction (F.chart i))
    (C₁ C₂ : RegularContinuation F.surface (⋃ i, F.chart i '' ball (0 : E4) 1)) :
    haveI := isManifold_withAtlas (FillingCut.isManifold F g₁ C₁)
    haveI := isManifold_withAtlas (FillingCut.isManifold F g₂ C₂)
    haveI := isManifold_boundary (n := 1) (k := ∞)
      (WithAtlas F.surface.carrier (FillingCut.chartedSpace F g₁ C₁))
    haveI := isManifold_boundary (n := 1) (k := ∞)
      (WithAtlas F.surface.carrier (FillingCut.chartedSpace F g₂ C₂))
    ↥((𝓡∂ 2).boundary (WithAtlas F.surface.carrier (FillingCut.chartedSpace F g₁ C₁)))
      ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯
    ↥((𝓡∂ 2).boundary (WithAtlas F.surface.carrier (FillingCut.chartedSpace F g₂ C₂))) :=
  haveI := isManifold_withAtlas (FillingCut.isManifold F g₁ C₁)
  haveI := isManifold_withAtlas (FillingCut.isManifold F g₂ C₂)
  haveI := isManifold_boundary (n := 1) (k := ∞)
    (WithAtlas F.surface.carrier (FillingCut.chartedSpace F g₁ C₁))
  haveI := isManifold_boundary (n := 1) (k := ∞)
    (WithAtlas F.surface.carrier (FillingCut.chartedSpace F g₂ C₂))
  { toFun := fun x => ⟨fillingCutAtlasDiffeomorph F g₁ g₂ C₁ C₂ x.val,
      (((fillingCutAtlasDiffeomorph F g₁ g₂ C₁ C₂).isLocalDiffeomorph x.val).isBoundaryPoint_iff
        (by simp)).mp x.property⟩
    invFun := fun x => ⟨fillingCutAtlasDiffeomorph F g₂ g₁ C₂ C₁ x.val,
      (((fillingCutAtlasDiffeomorph F g₂ g₁ C₂ C₁).isLocalDiffeomorph x.val).isBoundaryPoint_iff
        (by simp)).mp x.property⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    contMDiff_toFun := by
      refine (ContMDiff.iff_comp_isImmersion
        (isImmersion_subtypeVal_boundary (n := 1) (k := ∞)
          (WithAtlas F.surface.carrier (FillingCut.chartedSpace F g₂ C₂)))).mpr ⟨?_, ?_⟩
      · exact ((fillingCutAtlasDiffeomorph F g₁ g₂ C₁ C₂).continuous.comp
          continuous_subtypeVal).subtype_mk _
      · exact (fillingCutAtlasDiffeomorph F g₁ g₂ C₁ C₂).contMDiff.comp
          (isImmersion_subtypeVal_boundary (n := 1) (k := ∞)
            (WithAtlas F.surface.carrier (FillingCut.chartedSpace F g₁ C₁))).contMDiff
    contMDiff_invFun := by
      refine (ContMDiff.iff_comp_isImmersion
        (isImmersion_subtypeVal_boundary (n := 1) (k := ∞)
          (WithAtlas F.surface.carrier (FillingCut.chartedSpace F g₁ C₁)))).mpr ⟨?_, ?_⟩
      · exact ((fillingCutAtlasDiffeomorph F g₂ g₁ C₂ C₁).continuous.comp
          continuous_subtypeVal).subtype_mk _
      · exact (fillingCutAtlasDiffeomorph F g₂ g₁ C₂ C₁).contMDiff.comp
          (isImmersion_subtypeVal_boundary (n := 1) (k := ∞)
            (WithAtlas F.surface.carrier (FillingCut.chartedSpace F g₂ C₂))).contMDiff }

/-- **Canonical Boundary-Orientation Independence for Punctured Fillings**:
`fillingCutAtlasBoundaryDiffeomorph` preserves `fillingCutBoundaryOrientation`. -/
theorem fillingCutAtlasBoundaryDiffeomorph_orientationPreserving (F : Filling H W o c)
    (g₁ g₂ : ∀ i, InputBallFunction (F.chart i))
    (C₁ C₂ : RegularContinuation F.surface (⋃ i, F.chart i '' ball (0 : E4) 1)) :
    haveI := isManifold_withAtlas (FillingCut.isManifold F g₁ C₁)
    haveI := isManifold_withAtlas (FillingCut.isManifold F g₂ C₂)
    haveI := isManifold_boundary (n := 1) (k := ∞)
      (WithAtlas F.surface.carrier (FillingCut.chartedSpace F g₁ C₁))
    haveI := isManifold_boundary (n := 1) (k := ∞)
      (WithAtlas F.surface.carrier (FillingCut.chartedSpace F g₂ C₂))
    ∀ x : ↥((𝓡∂ 2).boundary (WithAtlas F.surface.carrier (FillingCut.chartedSpace F g₁ C₁))),
      TauCeti.Manifold.Orientation.IsOrientationPreservingAt
        (fillingCutBoundaryOrientation F g₁ C₁) (fillingCutBoundaryOrientation F g₂ C₂)
        (fillingCutAtlasBoundaryDiffeomorph F g₁ g₂ C₁ C₂) x := by
  have := isManifold_withAtlas (FillingCut.isManifold F g₁ C₁)
  have := isManifold_withAtlas (FillingCut.isManifold F g₂ C₂)
  have := isManifold_boundary (n := 1) (k := ∞)
    (WithAtlas F.surface.carrier (FillingCut.chartedSpace F g₁ C₁))
  have := isManifold_boundary (n := 1) (k := ∞)
    (WithAtlas F.surface.carrier (FillingCut.chartedSpace F g₂ C₂))
  intro x
  exact isOrientationPreservingAt_boundary_of_isLocalDiffeomorphAt
    (orientationWithAtlas (𝓡∂ 2) (FillingCut.chartedSpace F g₁ C₁)
      (FillingCut.orientation F g₁ C₁))
    (orientationWithAtlas (𝓡∂ 2) (FillingCut.chartedSpace F g₂ C₂)
      (FillingCut.orientation F g₂ C₂))
    (fillingCutAtlasDiffeomorph F g₁ g₂ C₁ C₂)
    (fillingCutAtlasBoundaryDiffeomorph F g₁ g₂ C₁ C₂) x
    (fun _ => rfl)
    ((fillingCutAtlasDiffeomorph F g₁ g₂ C₁ C₂).isLocalDiffeomorph x.val)
    (fillingCutAtlasDiffeomorph_orientationPreserving F g₁ g₂ C₁ C₂ x.val)
    ((fillingCutAtlasBoundaryDiffeomorph F g₁ g₂ C₁ C₂).contMDiff x)
    (((fillingCutAtlasBoundaryDiffeomorph F g₁ g₂ C₁ C₂).isLocalDiffeomorph x
      ).isInvertible_mfderiv (by simp))

end PuncturedSurfaceOrientationAndIndependence

end RadialBoundaryAndPuncturedOrientation

/-! ### Section 7: Input-Collar Smooth & Orientation Comparison for Punctured Fillings -/

section InputCollarComparison

variable {W : Type} [TopologicalSpace W] [ChartedSpace E4 W] [IsManifold (𝓡 4) ∞ W]
  {H : FramedLink → Type} {o : TauCeti.Manifold.Orientation (𝓡 4) W (Fin 4)}
  {c : SurfaceData W}

/-- Auxiliary input collar data extracted from `filling_exists_inputModel F i` as a genuine
`PartialDiffeomorph` around `sphere (0 : E4) 1` preserving orientation, defining germ, and
exterior carrier. -/
theorem filling_exists_inputPartialDiffeomorphModel (F : Filling H W o c) (i : Fin F.n) :
    ∃ Φ : PartialDiffeomorph (𝓡 4) (𝓡 4) E4 W ∞,
      sphere (0 : E4) 1 ⊆ Φ.source ∧
      Set.EqOn Φ (F.chart i) Φ.source ∧
      ∀ y ∈ Φ.source,
        TauCeti.Manifold.Orientation.IsOrientationPreservingAt stdOrientation o (F.chart i) y ∧
        F.surface.f (F.chart i y) = (F.link i).f y ∧
        (F.chart i y ∈ F.surface.carrier ↔ y ∈ FramedCone.exterior (F.link i)) := by
  obtain ⟨U, hSU, hinj, hmodel⟩ := filling_exists_inputModel F i
  let pe := hinj.toPartialEquiv (F.chart i) U
  have hsm : ContMDiffOn (𝓡 4) (𝓡 4) ∞ (F.chart i) U :=
    fun y hy => (hmodel y hy).1.contMDiffAt.contMDiffWithinAt
  have hl : IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞ (fun y : U => F.chart i y) :=
    fun y => IsLocalDiffeomorphAt.comp (hg := (hmodel y y.property).1)
      (hf := isLocalDiffeomorph_subtype_val y)
  let e := OpenPartialHomeomorph.ofContinuousOpenRestrict pe hsm.continuousOn hl.isOpenMap U.isOpen
  have hinv : ContMDiffOn (𝓡 4) (𝓡 4) ∞ pe.symm pe.target := by
    intro y hy
    exact ((hmodel (pe.symm y) (pe.map_target hy)).1.comp_contMDiffWithinAt_iff
      (e.continuousOn_invFun y hy)).mp (contMDiffWithinAt_id.congr
        (fun z hz => pe.right_inv hz) (pe.right_inv hy))
  exact ⟨{ toPartialEquiv := pe
           open_source := U.isOpen
           open_target := e.open_target
           contMDiffOn_toFun := hsm
           contMDiffOn_invFun := hinv },
    hSU, fun _ _ => rfl, fun y hy => (hmodel y hy).2⟩

/-- Open collar domain on the radial exterior `FramedCone.exterior (F.link i)` associated to an
ambient input `PartialDiffeomorph` `Φ`. -/
def inputCollarSourceOpen (F : Filling H W o c) (i : Fin F.n)
    (Φ : PartialDiffeomorph (𝓡 4) (𝓡 4) E4 W ∞) :
    TopologicalSpace.Opens (WithAtlas (FramedCone.exterior (F.link i))
      (FramedCone.exteriorChartedSpace (F.link i))) :=
  ⟨{y | (y.toVal : E4) ∈ Φ.source}, Φ.open_source.preimage continuous_subtypeVal⟩

/-- Open collar image on the punctured carrier `F.surface.carrier` associated to an ambient input
`PartialDiffeomorph` `Φ`. -/
def inputCollarTargetOpen (F : Filling H W o c)
    (g : ∀ i, InputBallFunction (F.chart i))
    (C : RegularContinuation F.surface (⋃ i, F.chart i '' ball (0 : E4) 1))
    (Φ : PartialDiffeomorph (𝓡 4) (𝓡 4) E4 W ∞) :
    TopologicalSpace.Opens
      (WithAtlas F.surface.carrier (FillingCut.chartedSpace F g C)) :=
  ⟨{x | (x.toVal : W) ∈ Φ.target}, Φ.open_target.preimage continuous_subtypeVal⟩

/-- Smooth `C^∞` diffeomorphism with boundary from `inputCollarSourceOpen F i Φ` onto
`inputCollarTargetOpen F g C Φ` induced by an ambient input partial diffeomorphism `Φ`. -/
def fillingCutInputCollarDiffeomorph (F : Filling H W o c)
    (g : ∀ i, InputBallFunction (F.chart i))
    (C : RegularContinuation F.surface (⋃ i, F.chart i '' ball (0 : E4) 1)) (i : Fin F.n)
    (Φ : PartialDiffeomorph (𝓡 4) (𝓡 4) E4 W ∞)
    (hΦchart : Set.EqOn Φ (F.chart i) Φ.source)
    (hcarrier : ∀ y ∈ Φ.source,
      F.chart i y ∈ F.surface.carrier ↔ y ∈ FramedCone.exterior (F.link i)) :
    haveI := isManifold_withAtlas (FramedCone.exterior_isManifold (F.link i))
    haveI := isManifold_withAtlas (FillingCut.isManifold F g C)
    inputCollarSourceOpen F i Φ ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ inputCollarTargetOpen F g C Φ :=
  haveI := isManifold_withAtlas (FramedCone.exterior_isManifold (F.link i))
  haveI := isManifold_withAtlas (FillingCut.isManifold F g C)
  have hto_mem : ∀ y : inputCollarSourceOpen F i Φ,
      F.chart i (y.val.toVal : E4) ∈ F.surface.carrier := fun y =>
    (hcarrier (y.val.toVal : E4) y.property).mpr y.val.toVal.property
  have hto_tgt : ∀ y : inputCollarSourceOpen F i Φ,
      F.chart i (y.val.toVal : E4) ∈ Φ.target := fun y => by
    rw [← hΦchart y.property]
    exact Φ.toPartialEquiv.map_source y.property
  have hinv_mem : ∀ x : inputCollarTargetOpen F g C Φ,
      Φ.symm (x.val.toVal : W) ∈ FramedCone.exterior (F.link i) := fun x => by
    have hsrc : Φ.symm (x.val.toVal : W) ∈ Φ.source := Φ.toPartialEquiv.map_target x.property
    have hright : F.chart i (Φ.symm (x.val.toVal : W)) = (x.val.toVal : W) :=
      (hΦchart hsrc).symm.trans (Φ.toPartialEquiv.right_inv x.property)
    exact (hcarrier _ hsrc).mp (hright.symm ▸ x.val.toVal.property)
  have hExtSm : ContMDiff (𝓡∂ 2) (𝓡 4) ∞
      (fun z : WithAtlas (FramedCone.exterior (F.link i))
        (FramedCone.exteriorChartedSpace (F.link i)) => (z.toVal : E4)) :=
    FramedCone.exterior_contMDiff (F.link i)
  have hFillSm : ContMDiff (𝓡∂ 2) (𝓡 4) ∞
      (fun z : WithAtlas F.surface.carrier (FillingCut.chartedSpace F g C) => (z.toVal : W)) :=
    FillingCut.contMDiff_coe F g C
  have hto_sm_amb : ContMDiff (𝓡∂ 2) (𝓡 4) ∞
      (fun y : inputCollarSourceOpen F i Φ => F.chart i (y.val.toVal : E4)) := by
    intro y
    have hΦy : ContMDiffAt (𝓡 4) (𝓡 4) ∞ (F.chart i) (y.val.toVal : E4) :=
      (Φ.contMDiffOn_toFun.contMDiffAt (Φ.open_source.mem_nhds y.property)).congr_of_eventuallyEq
        (Filter.eventuallyEq_iff_exists_mem.mpr ⟨Φ.source,
          Φ.open_source.mem_nhds y.property, fun z hz => (hΦchart hz).symm⟩)
    have hval : ContMDiff (𝓡∂ 2) (𝓡 4) ∞
        (fun z : inputCollarSourceOpen F i Φ => (z.val.toVal : E4)) :=
      hExtSm.comp (isLocalDiffeomorph_subtype_val (I := 𝓡∂ 2) (n := ∞)
        (U := inputCollarSourceOpen F i Φ)).contMDiff
    exact hΦy.comp y (hval y)
  have hinv_sm_amb : ContMDiff (𝓡∂ 2) (𝓡 4) ∞
      (fun x : inputCollarTargetOpen F g C Φ => Φ.symm (x.val.toVal : W)) := by
    intro x
    have hΦx : ContMDiffAt (𝓡 4) (𝓡 4) ∞ Φ.symm (x.val.toVal : W) :=
      Φ.contMDiffOn_invFun.contMDiffAt (Φ.open_target.mem_nhds x.property)
    have hval : ContMDiff (𝓡∂ 2) (𝓡 4) ∞
        (fun z : inputCollarTargetOpen F g C Φ => (z.val.toVal : W)) :=
      hFillSm.comp (isLocalDiffeomorph_subtype_val (I := 𝓡∂ 2) (n := ∞)
        (U := inputCollarTargetOpen F g C Φ)).contMDiff
    exact hΦx.comp x (hval x)
  { toFun := fun y => ⟨WithAtlas.ofVal ⟨F.chart i (y.val.toVal : E4), hto_mem y⟩, hto_tgt y⟩
    invFun := fun x => ⟨WithAtlas.ofVal ⟨Φ.symm (x.val.toVal : W), hinv_mem x⟩,
      Φ.toPartialEquiv.map_target x.property⟩
    left_inv := fun y => by
      apply Subtype.ext
      apply Subtype.ext
      change Φ.symm (F.chart i (y.val.toVal : E4)) = (y.val.toVal : E4)
      rw [← hΦchart y.property]
      exact Φ.toPartialEquiv.left_inv y.property
    right_inv := fun x => by
      apply Subtype.ext
      apply Subtype.ext
      change F.chart i (Φ.symm (x.val.toVal : W)) = (x.val.toVal : W)
      have hsrc : Φ.symm (x.val.toVal : W) ∈ Φ.source := Φ.toPartialEquiv.map_target x.property
      exact (hΦchart hsrc).symm.trans (Φ.toPartialEquiv.right_inv x.property)
    contMDiff_toFun := by
      have hcomp : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞
          (fun y : inputCollarSourceOpen F i Φ => WithAtlas.ofVal
            (c := FillingCut.chartedSpace F g C) ⟨F.chart i (y.val.toVal : E4), hto_mem y⟩) := by
        rw [← contMDiffOn_univ, fillingCut_contMDiffOn_iff_coe_withAtlas F g C, contMDiffOn_univ]
        exact hto_sm_amb
      exact ((isLocalDiffeomorph_subtype_val (I := 𝓡∂ 2) (n := ∞)
        (U := inputCollarTargetOpen F g C Φ)).comp_contMDiff_iff
          (hcomp.continuous.subtype_mk _)).mp hcomp
    contMDiff_invFun := by
      have hcomp : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞
          (fun x : inputCollarTargetOpen F g C Φ => WithAtlas.ofVal
            (c := FramedCone.exteriorChartedSpace (F.link i))
            ⟨Φ.symm (x.val.toVal : W), hinv_mem x⟩) := by
        rw [← contMDiffOn_univ, framedCone_exterior_contMDiffOn_iff_coe (F.link i),
          contMDiffOn_univ]
        exact hinv_sm_amb
      exact ((isLocalDiffeomorph_subtype_val (I := 𝓡∂ 2) (n := ∞)
        (U := inputCollarSourceOpen F i Φ)).comp_contMDiff_iff
          (hcomp.continuous.subtype_mk _)).mp hcomp }

/-- Orientation preservation of `fillingCutInputCollarDiffeomorph` from the radial exterior
orientation to the global punctured-surface orientation. -/
theorem fillingCutInputCollarDiffeomorph_orientationPreserving (F : Filling H W o c)
    (g : ∀ i, InputBallFunction (F.chart i))
    (C : RegularContinuation F.surface (⋃ i, F.chart i '' ball (0 : E4) 1)) (i : Fin F.n)
    (Φ : PartialDiffeomorph (𝓡 4) (𝓡 4) E4 W ∞)
    (hΦchart : Set.EqOn Φ (F.chart i) Φ.source)
    (hmodel : ∀ y ∈ Φ.source,
      TauCeti.Manifold.Orientation.IsOrientationPreservingAt stdOrientation o (F.chart i) y ∧
      F.surface.f (F.chart i y) = (F.link i).f y ∧
      (F.chart i y ∈ F.surface.carrier ↔ y ∈ FramedCone.exterior (F.link i)))
    (y : inputCollarSourceOpen F i Φ) :
    haveI := isManifold_withAtlas (FramedCone.exterior_isManifold (F.link i))
    haveI := isManifold_withAtlas (FillingCut.isManifold F g C)
    TauCeti.Manifold.Orientation.IsOrientationPreservingAt
      ((orientationWithAtlas (𝓡∂ 2) (FramedCone.exteriorChartedSpace (F.link i))
          (FramedCone.exteriorOrientation (F.link i))).pullback
        ((isLocalDiffeomorph_subtype_val (I := 𝓡∂ 2) (n := ∞)
          (U := inputCollarSourceOpen F i Φ)).contMDiff.of_le (by simp))
        (fun z => (isLocalDiffeomorph_subtype_val (I := 𝓡∂ 2) (n := ∞)
          (U := inputCollarSourceOpen F i Φ) z).isInvertible_mfderiv (by simp)) (by simp))
      ((orientationWithAtlas (𝓡∂ 2) (FillingCut.chartedSpace F g C)
          (FillingCut.orientation F g C)).pullback
        ((isLocalDiffeomorph_subtype_val (I := 𝓡∂ 2) (n := ∞)
          (U := inputCollarTargetOpen F g C Φ)).contMDiff.of_le (by simp))
        (fun z => (isLocalDiffeomorph_subtype_val (I := 𝓡∂ 2) (n := ∞)
          (U := inputCollarTargetOpen F g C Φ) z).isInvertible_mfderiv (by simp)) (by simp))
      (fillingCutInputCollarDiffeomorph F g C i Φ hΦchart fun z hz => (hmodel z hz).2.2) y := by
  have := isManifold_withAtlas (FramedCone.exterior_isManifold (F.link i))
  have := isManifold_withAtlas (FillingCut.isManifold F g C)
  let ΩU := inputCollarSourceOpen F i Φ
  let ΩV := inputCollarTargetOpen F g C Φ
  let e := fillingCutInputCollarDiffeomorph F g C i Φ hΦchart fun z hz => (hmodel z hz).2.2
  have hExtSm : ContMDiff (𝓡∂ 2) (𝓡 4) ∞
      (fun z : WithAtlas (FramedCone.exterior (F.link i))
        (FramedCone.exteriorChartedSpace (F.link i)) => (z.toVal : E4)) :=
    FramedCone.exterior_contMDiff (F.link i)
  have hFillSm : ContMDiff (𝓡∂ 2) (𝓡 4) ∞
      (fun z : WithAtlas F.surface.carrier (FillingCut.chartedSpace F g C) => (z.toVal : W)) :=
    FillingCut.contMDiff_coe F g C
  let oU := (orientationWithAtlas (𝓡∂ 2) (FramedCone.exteriorChartedSpace (F.link i))
      (FramedCone.exteriorOrientation (F.link i))).pullback
    ((isLocalDiffeomorph_subtype_val (I := 𝓡∂ 2) (n := ∞) (U := ΩU)).contMDiff.of_le (by simp))
    (fun z => (isLocalDiffeomorph_subtype_val (I := 𝓡∂ 2) (n := ∞) (U := ΩU) z
      ).isInvertible_mfderiv (by simp)) (by simp)
  let oV := (orientationWithAtlas (𝓡∂ 2) (FillingCut.chartedSpace F g C)
      (FillingCut.orientation F g C)).pullback
    ((isLocalDiffeomorph_subtype_val (I := 𝓡∂ 2) (n := ∞) (U := ΩV)).contMDiff.of_le (by simp))
    (fun z => (isLocalDiffeomorph_subtype_val (I := 𝓡∂ 2) (n := ∞) (U := ΩV) z
      ).isInvertible_mfderiv (by simp)) (by simp)
  have hV_op : TauCeti.Manifold.Orientation.IsOrientationPreservingAt oV
      (orientationWithAtlas (𝓡∂ 2) (FillingCut.chartedSpace F g C)
        (FillingCut.orientation F g C))
      (Subtype.val : ΩV → WithAtlas F.surface.carrier (FillingCut.chartedSpace F g C)) (e y) :=
    TauCeti.Manifold.Orientation.isOrientationPreservingAt_pullback _ _ _ _ (e y)
  have hU_op : TauCeti.Manifold.Orientation.IsOrientationPreservingAt oU
      (orientationWithAtlas (𝓡∂ 2) (FramedCone.exteriorChartedSpace (F.link i))
        (FramedCone.exteriorOrientation (F.link i)))
      (Subtype.val : ΩU → WithAtlas (FramedCone.exterior (F.link i))
        (FramedCone.exteriorChartedSpace (F.link i))) y :=
    TauCeti.Manifold.Orientation.isOrientationPreservingAt_pullback _ _ _ _ y
  obtain ⟨DU, hDU, hoDU⟩ :=
    (TauCeti.Manifold.Orientation.isOrientationPreservingAt_iff _ _ _ y).mp hU_op
  obtain ⟨DV, hDV, hoDV⟩ :=
    (TauCeti.Manifold.Orientation.isOrientationPreservingAt_iff _ _ _ (e y)).mp hV_op
  obtain ⟨De, hDe⟩ := (e.isLocalDiffeomorph y).isInvertible_mfderiv (by simp)
  apply (TauCeti.Manifold.Orientation.isOrientationPreservingAt_iff_of_coe_eq
    oU oV e y De hDe).mpr
  let Dψ := (DU.symm.trans De).trans DV
  have hDcomp : ((DU.trans Dψ : TangentSpace (𝓡∂ 2) y ≃L[ℝ] TangentSpace (𝓡∂ 2) (e y).val) :
      TangentSpace (𝓡∂ 2) y →L[ℝ] TangentSpace (𝓡∂ 2) (e y).val) =
      mfderiv (𝓡∂ 2) (𝓡∂ 2) ((Subtype.val : ΩV → _) ∘ e) y := by
    have hce := mfderiv_comp y
      ((isLocalDiffeomorph_subtype_val (I := 𝓡∂ 2) (n := ∞) (U := ΩV) (e y)
        ).contMDiffAt.mdifferentiableAt (by simp))
      ((e.contMDiff y).mdifferentiableAt (by simp))
    rw [hce, ← hDV, ← hDe]
    ext v
    simp [Dψ]
  obtain ⟨Dφ, hDφ, hoφ⟩ :=
    (TauCeti.Manifold.Orientation.isOrientationPreservingAt_iff stdOrientation o
      (F.chart i) (y.val.toVal : E4)).mp (hmodel _ y.property).1
  have hφmd : MDifferentiableAt (𝓡 4) (𝓡 4) (F.chart i) (y.val.toVal : E4) :=
    mdifferentiableAt_of_isInvertible_mfderiv ⟨Dφ, hDφ⟩
  have hJ1 : mfderiv (𝓡∂ 2) (𝓡 4) (fun z : ΩU => F.chart i (z.val.toVal : E4)) y =
      (mfderiv (𝓡∂ 2) (𝓡 4) (fun z : WithAtlas F.surface.carrier (FillingCut.chartedSpace F g C) =>
          (z.toVal : W)) (e y).val).comp
        (mfderiv (𝓡∂ 2) (𝓡∂ 2) ((Subtype.val : ΩV → _) ∘ e) y) :=
    mfderiv_comp y (hFillSm.mdifferentiableAt (by simp))
      (((isLocalDiffeomorph_subtype_val (I := 𝓡∂ 2) (n := ∞) (U := ΩV)).contMDiff.comp
        e.contMDiff).mdifferentiableAt (by simp))
  have hJ2 : mfderiv (𝓡∂ 2) (𝓡 4) (fun z : ΩU => F.chart i (z.val.toVal : E4)) y =
      (mfderiv (𝓡 4) (𝓡 4) (F.chart i) (y.val.toVal : E4)).comp
        ((mfderiv (𝓡∂ 2) (𝓡 4) (fun z : WithAtlas (FramedCone.exterior (F.link i))
            (FramedCone.exteriorChartedSpace (F.link i)) => (z.toVal : E4)) y.val).comp
          (mfderiv (𝓡∂ 2) (𝓡∂ 2) (Subtype.val : ΩU → _) y)) := by
    have h1 := mfderiv_comp y hφmd
      ((hExtSm.comp
        (isLocalDiffeomorph_subtype_val (I := 𝓡∂ 2) (n := ∞) (U := ΩU)).contMDiff
        ).mdifferentiableAt (by simp))
    have h2 := mfderiv_comp y (hExtSm.mdifferentiableAt (by simp))
      ((isLocalDiffeomorph_subtype_val (I := 𝓡∂ 2) (n := ∞) (U := ΩU)).contMDiff.mdifferentiableAt
        (by simp))
    change mfderiv (𝓡∂ 2) (𝓡 4) (fun z : ΩU => F.chart i (z.val.toVal : E4)) y = _ at h1
    rw [h1, h2]
    rfl
  have hJeq : (mfderiv (𝓡∂ 2) (𝓡 4)
        (fun z : WithAtlas F.surface.carrier (FillingCut.chartedSpace F g C) => (z.toVal : W))
        (e y).val).toLinearMap ∘ₗ Dψ.toLinearEquiv.toLinearMap =
      Dφ.toLinearEquiv.toLinearMap ∘ₗ
        (mfderiv (𝓡∂ 2) (𝓡 4)
          (fun z : WithAtlas (FramedCone.exterior (F.link i))
            (FramedCone.exteriorChartedSpace (F.link i)) => (z.toVal : E4))
          y.val).toLinearMap := by
    ext v
    have hv := congrArg (fun L => L (DU.symm v)) (hJ1.symm.trans hJ2)
    simp only [ContinuousLinearMap.comp_apply, ← hDcomp, ← hDφ, ← hDU] at hv
    change (mfderiv (𝓡∂ 2) (𝓡 4)
          (fun z : WithAtlas F.surface.carrier (FillingCut.chartedSpace F g C) => (z.toVal : W))
          (e y).val) (Dψ (DU (DU.symm v))) =
        Dφ ((mfderiv (𝓡∂ 2) (𝓡 4)
          (fun z : WithAtlas (FramedCone.exterior (F.link i))
            (FramedCone.exteriorChartedSpace (F.link i)) => (z.toVal : E4)) y.val)
          (DU (DU.symm v))) at hv
    rw [DU.apply_symm_apply] at hv
    exact hv
  have hgerm : (F.surface.f ∘ F.chart i) =ᶠ[𝓝 (y.val.toVal : E4)] (F.link i).f :=
    Filter.eventuallyEq_iff_exists_mem.mpr ⟨Φ.source, Φ.open_source.mem_nhds y.property,
      fun z hz => (hmodel z hz).2.1⟩
  have hDeq : (mfderiv (𝓡 4) 𝓘(ℝ, E2) F.surface.f (e y).val.toVal.val).toLinearMap ∘ₗ
        Dφ.toLinearEquiv.toLinearMap =
      (mfderiv (𝓡 4) 𝓘(ℝ, E2) (F.link i).f (y.val.toVal : E4)).toLinearMap := by
    have hSmd : MDifferentiableAt (𝓡 4) 𝓘(ℝ, E2) F.surface.f (F.chart i (y.val.toVal : E4)) :=
      (F.isFramedSurface.contMDiffAt
        (((hmodel _ y.property).2.2).mpr y.val.toVal.property)).mdifferentiableAt (by simp)
    have hc := mfderiv_comp (y.val.toVal : E4) hSmd hφmd
    have hm : mfderiv (𝓡 4) 𝓘(ℝ, E2) (F.surface.f ∘ F.chart i) (y.val.toVal : E4) =
        mfderiv (𝓡 4) 𝓘(ℝ, E2) (F.link i).f (y.val.toVal : E4) := hgerm.mfderiv_eq
    have h' : (mfderiv (𝓡 4) 𝓘(ℝ, E2) F.surface.f (F.chart i (y.val.toVal : E4))).comp
        (Dφ : TangentSpace (𝓡 4) (y.val.toVal : E4) →L[ℝ]
          TangentSpace (𝓡 4) (F.chart i (y.val.toVal : E4))) =
        mfderiv (𝓡 4) 𝓘(ℝ, E2) (F.link i).f (y.val.toVal : E4) := by
      rw [hDφ, ← hc, hm]
    exact congrArg ContinuousLinearMap.toLinearMap h'
  have H := map_shortExactLeft_sameNormal
    (J := (mfderiv (𝓡∂ 2) (𝓡 4)
      (fun z : WithAtlas (FramedCone.exterior (F.link i))
        (FramedCone.exteriorChartedSpace (F.link i)) => (z.toVal : E4)) y.val).toLinearMap)
    (D := (mfderiv (𝓡 4) 𝓘(ℝ, E2) (F.link i).f (y.val.toVal : E4)).toLinearMap)
    (J' := (mfderiv (𝓡∂ 2) (𝓡 4)
      (fun z : WithAtlas F.surface.carrier (FillingCut.chartedSpace F g C) => (z.toVal : W))
      (e y).val).toLinearMap)
    (D' := (mfderiv (𝓡 4) 𝓘(ℝ, E2) F.surface.f (e y).val.toVal.val).toLinearMap)
    (FramedCone.exterior_mfderiv_injective (F.link i) y.val.toVal)
    (FramedCone.exterior_normal_exact (F.link i) y.val.toVal)
    (isRegularPoint_iff.mp ((FramedCone.patch (F.link i)).regularOfCover
      (FramedCone.cover (F.link i)) (FramedCone.exteriorToCone (F.link i) y.val.toVal)
      y.val.toVal.property.1))
    (FillingCut.injective_mfderiv F g C (e y).val.toVal)
    (fillingCut_normal_exact F g C (e y).val.toVal)
    (F.isFramedSurface.submersion (e y).val.toVal.val (e y).val.toVal.property)
    (by simp) (by simp) Dψ.toLinearEquiv Dφ.toLinearEquiv hJeq hDeq
    (stdOrientation.orientationAt (y.val.toVal : E4)) RegularPatch.normalOrientation
  have hstd : stdOrientation.orientationAt (y.val.toVal : E4) =
      (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.orientation :=
    TauCeti.Manifold.Orientation.orientationAt_model _ _ _
  have h1 : (orientationWithAtlas (𝓡∂ 2) (FramedCone.exteriorChartedSpace (F.link i))
      (FramedCone.exteriorOrientation (F.link i))).orientationAt y.val =
      _root_.Orientation.shortExactLeft (a := 2) (c := 2)
        (FramedCone.exterior_mfderiv_injective (F.link i) y.val.toVal)
        (FramedCone.exterior_normal_exact (F.link i) y.val.toVal)
        (isRegularPoint_iff.mp ((FramedCone.patch (F.link i)).regularOfCover
          (FramedCone.cover (F.link i)) (FramedCone.exteriorToCone (F.link i) y.val.toVal)
          y.val.toVal.property.1))
        (by simp) (by simp) (stdOrientation.orientationAt (y.val.toVal : E4))
        RegularPatch.normalOrientation := by
    rw [hstd]
    exact framedCone_exteriorOrientationAt_eq_shortExactLeft (F.link i) y.val.toVal
  have h2 : (orientationWithAtlas (𝓡∂ 2) (FillingCut.chartedSpace F g C)
      (FillingCut.orientation F g C)).orientationAt (e y).val =
      _root_.Orientation.shortExactLeft (a := 2) (c := 2)
        (FillingCut.injective_mfderiv F g C (e y).val.toVal)
        (fillingCut_normal_exact F g C (e y).val.toVal)
        (F.isFramedSurface.submersion (e y).val.toVal.val (e y).val.toVal.property)
        (by simp) (by simp) (o.orientationAt (e y).val.toVal.val)
        RegularPatch.normalOrientation :=
    fillingCut_orientationAt_eq_shortExactLeft F g C (e y).val.toVal
  have hDV_eq : _root_.Orientation.map (Fin 2) DV.toLinearEquiv
        (_root_.Orientation.map (Fin 2) De.toLinearEquiv (oU.orientationAt y)) =
      _root_.Orientation.map (Fin 2) DV.toLinearEquiv (oV.orientationAt (e y)) := by
    have hfactor_lin : _root_.Orientation.map (Fin 2) DV.toLinearEquiv
          (_root_.Orientation.map (Fin 2) De.toLinearEquiv (oU.orientationAt y)) =
        _root_.Orientation.map (Fin 2) Dψ.toLinearEquiv
          (_root_.Orientation.map (Fin 2) DU.toLinearEquiv (oU.orientationAt y)) := by
      rw [← _root_.Orientation.map_trans, ← _root_.Orientation.map_trans]
      exact congrArg (fun E => _root_.Orientation.map (Fin 2) E (oU.orientationAt y))
        (LinearEquiv.ext fun v => by simp [Dψ])
    rw [hfactor_lin, hoDU, hoDV, h1, h2]
    erw [hoφ] at H
    exact H
  exact (_root_.Orientation.map (Fin 2) DV.toLinearEquiv).injective hDV_eq

/-- **Smooth Input-Collar Diffeomorphism & Orientation Comparison**: near every input ball `i` of
a filling `F`, the supplied ball chart `F.chart i` induces a smooth `C^∞` diffeomorphism with
boundary from an open neighbourhood `ΩU` of the radial boundary in `FramedCone.exterior (F.link i)`
onto an open neighbourhood `ΩV` of the `i`-th input boundary in `F.surface.carrier`, preserving the
framing-induced surface orientations everywhere. -/
theorem fillingCut_exists_inputCollarDiffeomorph (F : Filling H W o c)
    (g : ∀ i, InputBallFunction (F.chart i))
    (C : RegularContinuation F.surface (⋃ i, F.chart i '' ball (0 : E4) 1)) (i : Fin F.n) :
    haveI := isManifold_withAtlas (FramedCone.exterior_isManifold (F.link i))
    haveI := isManifold_withAtlas (FillingCut.isManifold F g C)
    ∃ (ΩU : TopologicalSpace.Opens
        (WithAtlas (FramedCone.exterior (F.link i)) (FramedCone.exteriorChartedSpace (F.link i))))
      (ΩV : TopologicalSpace.Opens
        (WithAtlas F.surface.carrier (FillingCut.chartedSpace F g C)))
      (e : ΩU ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ ΩV),
      (∀ y : WithAtlas (FramedCone.exterior (F.link i))
          (FramedCone.exteriorChartedSpace (F.link i)),
        y ∈ (𝓡∂ 2).boundary (WithAtlas (FramedCone.exterior (F.link i))
          (FramedCone.exteriorChartedSpace (F.link i))) → y ∈ ΩU) ∧
      (∀ y : ΩU, ((e y).val.toVal : W) = F.chart i (y.val.toVal : E4)) ∧
      (∀ y : ΩU, TauCeti.Manifold.Orientation.IsOrientationPreservingAt
        ((orientationWithAtlas (𝓡∂ 2) (FramedCone.exteriorChartedSpace (F.link i))
            (FramedCone.exteriorOrientation (F.link i))).pullback
          ((isLocalDiffeomorph_subtype_val (I := 𝓡∂ 2) (n := ∞) (U := ΩU)).contMDiff.of_le
            (by simp))
          (fun z => (isLocalDiffeomorph_subtype_val (I := 𝓡∂ 2) (n := ∞) (U := ΩU) z
            ).isInvertible_mfderiv (by simp)) (by simp))
        ((orientationWithAtlas (𝓡∂ 2) (FillingCut.chartedSpace F g C)
            (FillingCut.orientation F g C)).pullback
          ((isLocalDiffeomorph_subtype_val (I := 𝓡∂ 2) (n := ∞) (U := ΩV)).contMDiff.of_le
            (by simp))
          (fun z => (isLocalDiffeomorph_subtype_val (I := 𝓡∂ 2) (n := ∞) (U := ΩV) z
            ).isInvertible_mfderiv (by simp)) (by simp))
        e y) := by
  have := isManifold_withAtlas (FramedCone.exterior_isManifold (F.link i))
  have := isManifold_withAtlas (FillingCut.isManifold F g C)
  obtain ⟨Φ, hSU, hΦchart, hmodel⟩ := filling_exists_inputPartialDiffeomorphModel F i
  refine ⟨inputCollarSourceOpen F i Φ, inputCollarTargetOpen F g C Φ,
    fillingCutInputCollarDiffeomorph F g C i Φ hΦchart fun z hz => (hmodel z hz).2.2,
    fun y hy => hSU (mem_sphere_zero_iff_norm.mpr
      ((FramedCone.mem_boundary_exterior (F.link i) y.toVal).mp hy)),
    fun _ => rfl,
    fun y => fillingCutInputCollarDiffeomorph_orientationPreserving F g C i Φ hΦchart hmodel y⟩

/-- The canonical smooth embedding of the `i`-th spherical input link `linkSupport (F.link i)`
onto the `i`-th input boundary component of `F.surface.carrier`. -/
def fillingCutInputBoundaryMap (F : Filling H W o c)
    (g : ∀ i, InputBallFunction (F.chart i))
    (C : RegularContinuation F.surface (⋃ i, F.chart i '' ball (0 : E4) 1)) (i : Fin F.n)
    (y : WithAtlas (linkSupport (F.link i)) (framedLinkChartedSpace (F.link i))) :
    ↥((𝓡∂ 2).boundary (WithAtlas F.surface.carrier (FillingCut.chartedSpace F g C))) :=
  have hyS : F.chart i (y.toVal : E4) ∈ F.surface.carrier := by
    have hc := (subset_of_mem_nhdsSet (F.collar i)) y.toVal.property.2
    exact (hc.2 (mem_sphere_zero_iff_norm.mp y.toVal.property.2).ge).mpr y.toVal.property.1
  ⟨WithAtlas.ofVal ⟨F.chart i (y.toVal : E4), hyS⟩,
    (FillingCut.mem_boundary F g C ⟨F.chart i (y.toVal : E4), hyS⟩).mpr
      (mem_iUnion.mpr ⟨i, ⟨(y.toVal : E4), y.toVal.property.2, rfl⟩⟩)⟩

/-- `fillingCutInputBoundaryMap` changes no ambient point beyond applying `F.chart i`. -/
@[simp] theorem fillingCutInputBoundaryMap_coe (F : Filling H W o c)
    (g : ∀ i, InputBallFunction (F.chart i))
    (C : RegularContinuation F.surface (⋃ i, F.chart i '' ball (0 : E4) 1)) (i : Fin F.n)
    (y : WithAtlas (linkSupport (F.link i)) (framedLinkChartedSpace (F.link i))) :
    ((fillingCutInputBoundaryMap F g C i y).val.toVal : W) = F.chart i (y.toVal : E4) := rfl

/-- Distinct input balls map to pairwise disjoint boundary pieces of `F.surface.carrier`. -/
theorem fillingCutInputBoundaryMap_pairwise_disjoint (F : Filling H W o c)
    (g : ∀ i, InputBallFunction (F.chart i))
    (C : RegularContinuation F.surface (⋃ i, F.chart i '' ball (0 : E4) 1)) :
    Pairwise (Function.onFun Disjoint fun i => range (fillingCutInputBoundaryMap F g C i)) := by
  intro i j hij
  refine Set.disjoint_left.mpr ?_
  rintro x ⟨y, rfl⟩ ⟨z, hz⟩
  have hval : F.chart j (z.toVal : E4) = F.chart i (y.toVal : E4) :=
    congrArg (fun p => (p.val.toVal : W)) hz
  exact Set.disjoint_left.mp (F.disjoint hij)
    ⟨(y.toVal : E4), sphere_subset_closedBall y.toVal.property.2, rfl⟩
    ⟨(z.toVal : E4), sphere_subset_closedBall z.toVal.property.2, hval⟩

/-- The images of `fillingCutInputBoundaryMap F g C i` cover the entire manifold boundary of
`F.surface.carrier`. -/
theorem fillingCutInputBoundaryMap_iUnion_range (F : Filling H W o c)
    (g : ∀ i, InputBallFunction (F.chart i))
    (C : RegularContinuation F.surface (⋃ i, F.chart i '' ball (0 : E4) 1)) :
    ⋃ i, range (fillingCutInputBoundaryMap F g C i) = univ := by
  refine eq_univ_iff_forall.mpr fun x => ?_
  obtain ⟨i, y, hyS, hxy⟩ :=
    mem_iUnion.mp ((FillingCut.mem_boundary F g C x.val.toVal).mp x.property)
  have hc := (subset_of_mem_nhdsSet (F.collar i)) hyS
  have hycone : y ∈ (F.link i).cone :=
    (hc.2 (mem_sphere_zero_iff_norm.mp hyS).ge).mp (hxy.symm ▸ x.val.toVal.property)
  refine mem_iUnion.mpr ⟨i, WithAtlas.ofVal ⟨y, hycone, hyS⟩, ?_⟩
  apply Subtype.ext
  apply Subtype.ext
  exact hxy

/-- **Global Input-Boundary Smoothness & Sign-`+1` Orientation Theorem**: for every input ball
`i : Fin F.n`, `fillingCutInputBoundaryMap F g C i` is a `C^∞` local diffeomorphism and preserves
orientation from the independently fixed `linkOrientation (F.link i)` to the global outward-first
`fillingCutBoundaryOrientation F g C` (Paper F l.590–598). -/
theorem fillingCutInputBoundaryMap_smooth_and_orientationPreserving (F : Filling H W o c)
    (g : ∀ i, InputBallFunction (F.chart i))
    (C : RegularContinuation F.surface (⋃ i, F.chart i '' ball (0 : E4) 1)) (i : Fin F.n) :
    haveI := isManifold_withAtlas (isManifold_framedLink (F.link i))
    haveI := isManifold_withAtlas (FillingCut.isManifold F g C)
    haveI := isManifold_boundary (n := 1) (k := ∞)
      (WithAtlas F.surface.carrier (FillingCut.chartedSpace F g C))
    ContMDiff 𝓘(ℝ, Fin 1 → ℝ) (𝓡 1) ∞ (fillingCutInputBoundaryMap F g C i) ∧
    IsLocalDiffeomorph 𝓘(ℝ, Fin 1 → ℝ) (𝓡 1) ∞ (fillingCutInputBoundaryMap F g C i) ∧
    ∀ y : WithAtlas (linkSupport (F.link i)) (framedLinkChartedSpace (F.link i)),
      TauCeti.Manifold.Orientation.IsOrientationPreservingAt
        (orientationWithAtlas 𝓘(ℝ, Fin 1 → ℝ) (framedLinkChartedSpace (F.link i))
          (linkOrientation (F.link i)))
        (fillingCutBoundaryOrientation F g C)
        (fillingCutInputBoundaryMap F g C i) y := by
  have := isManifold_withAtlas (isManifold_framedLink (F.link i))
  have := isManifold_withAtlas (FramedCone.exterior_isManifold (F.link i))
  have := isManifold_withAtlas (FillingCut.isManifold F g C)
  have := isManifold_boundary (n := 1) (k := ∞)
    (WithAtlas (FramedCone.exterior (F.link i)) (FramedCone.exteriorChartedSpace (F.link i)))
  have := isManifold_boundary (n := 1) (k := ∞)
    (WithAtlas F.surface.carrier (FillingCut.chartedSpace F g C))
  obtain ⟨ΩU, ΩV, e, hbdU, hecoe, heop⟩ := fillingCut_exists_inputCollarDiffeomorph F g C i
  have := isManifold_boundary (n := 1) (k := ∞) ΩU
  have := isManifold_boundary (n := 1) (k := ∞) ΩV
  -- Step 1: smooth map `ψ₁ : ∂(exterior) → ∂ΩU` (inverse of open-subset boundary inclusion).
  let inclU : ΩU → WithAtlas (FramedCone.exterior (F.link i))
      (FramedCone.exteriorChartedSpace (F.link i)) := Subtype.val
  let inclV : ΩV → WithAtlas F.surface.carrier (FillingCut.chartedSpace F g C) := Subtype.val
  have hinclU_loc : IsLocalDiffeomorph (𝓡∂ 2) (𝓡∂ 2) ∞ inclU :=
    isLocalDiffeomorph_subtype_val
  have hinclV_loc : IsLocalDiffeomorph (𝓡∂ 2) (𝓡∂ 2) ∞ inclV :=
    isLocalDiffeomorph_subtype_val
  let ψ1 : ↥((𝓡∂ 2).boundary (WithAtlas (FramedCone.exterior (F.link i))
        (FramedCone.exteriorChartedSpace (F.link i)))) ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯
      ↥((𝓡∂ 2).boundary ΩU) :=
    { toFun := fun p => ⟨⟨p.val, hbdU p.val p.property⟩,
        ((hinclU_loc ⟨p.val, hbdU p.val p.property⟩).isBoundaryPoint_iff (by simp)).mpr p.property⟩
      invFun := fun p => ⟨p.val.val,
        ((hinclU_loc p.val).isBoundaryPoint_iff (by simp)).mp p.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      contMDiff_toFun := by
        refine (ContMDiff.iff_comp_isImmersion
          (isImmersion_subtypeVal_boundary (n := 1) (k := ∞) ΩU)).mpr ⟨?_, ?_⟩
        · exact ((continuous_subtypeVal.subtype_mk _).subtype_mk _)
        · exact (hinclU_loc.comp_contMDiff_iff (continuous_subtypeVal.subtype_mk _)).mp
            (isImmersion_subtypeVal_boundary (n := 1) (k := ∞)
              (WithAtlas (FramedCone.exterior (F.link i))
                (FramedCone.exteriorChartedSpace (F.link i)))).contMDiff
      contMDiff_invFun := by
        refine (ContMDiff.iff_comp_isImmersion
          (isImmersion_subtypeVal_boundary (n := 1) (k := ∞)
            (WithAtlas (FramedCone.exterior (F.link i))
              (FramedCone.exteriorChartedSpace (F.link i))))).mpr ⟨?_, ?_⟩
        · exact ((continuous_subtypeVal.comp continuous_subtypeVal).subtype_mk _)
        · exact hinclU_loc.contMDiff.comp
            (isImmersion_subtypeVal_boundary (n := 1) (k := ∞) ΩU).contMDiff }
  -- Step 2: boundary diffeomorphism `ψ₂ : ∂ΩU ≃ₘ^∞ ∂ΩV` induced by `e`.
  let ψ2 : ↥((𝓡∂ 2).boundary ΩU) ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ ↥((𝓡∂ 2).boundary ΩV) :=
    { toFun := fun p => ⟨e p.val, ((e.isLocalDiffeomorph p.val).isBoundaryPoint_iff (by simp)).mp
        p.property⟩
      invFun := fun p => ⟨e.symm p.val,
        ((e.symm.isLocalDiffeomorph p.val).isBoundaryPoint_iff (by simp)).mp p.property⟩
      left_inv := fun p => Subtype.ext (e.left_inv p.val)
      right_inv := fun p => Subtype.ext (e.right_inv p.val)
      contMDiff_toFun := by
        refine (ContMDiff.iff_comp_isImmersion
          (isImmersion_subtypeVal_boundary (n := 1) (k := ∞) ΩV)).mpr ⟨?_, ?_⟩
        · exact ((e.continuous.comp continuous_subtypeVal).subtype_mk _)
        · exact e.contMDiff.comp (isImmersion_subtypeVal_boundary (n := 1) (k := ∞) ΩU).contMDiff
      contMDiff_invFun := by
        refine (ContMDiff.iff_comp_isImmersion
          (isImmersion_subtypeVal_boundary (n := 1) (k := ∞) ΩU)).mpr ⟨?_, ?_⟩
        · exact ((e.symm.continuous.comp continuous_subtypeVal).subtype_mk _)
        · exact e.symm.contMDiff.comp
            (isImmersion_subtypeVal_boundary (n := 1) (k := ∞) ΩV).contMDiff }
  -- Step 3: smooth local diffeomorphism `ψ₃ : ∂ΩV → ∂(F.surface.carrier)` induced by `inclV`.
  let ψ3 : ↥((𝓡∂ 2).boundary ΩV) →
      ↥((𝓡∂ 2).boundary (WithAtlas F.surface.carrier (FillingCut.chartedSpace F g C))) :=
    fun p => ⟨p.val.val, ((hinclV_loc p.val).isBoundaryPoint_iff (by simp)).mp p.property⟩
  have hψ3_sm : ContMDiff (𝓡 1) (𝓡 1) ∞ ψ3 := by
    refine (ContMDiff.iff_comp_isImmersion
      (isImmersion_subtypeVal_boundary (n := 1) (k := ∞)
        (WithAtlas F.surface.carrier (FillingCut.chartedSpace F g C)))).mpr ⟨?_, ?_⟩
    · exact ((continuous_subtypeVal.comp continuous_subtypeVal).subtype_mk _)
    · exact hinclV_loc.contMDiff.comp
        (isImmersion_subtypeVal_boundary (n := 1) (k := ∞) ΩV).contMDiff
  have hψ3_loc : IsLocalDiffeomorph (𝓡 1) (𝓡 1) ∞ ψ3 := by
    intro p
    have hcomp := mfderiv_comp p
      ((isImmersion_subtypeVal_boundary (n := 1) (k := ∞)
        (WithAtlas F.surface.carrier (FillingCut.chartedSpace F g C))).contMDiff.mdifferentiableAt
          (by simp))
      (hψ3_sm.mdifferentiableAt (by simp))
    have hcomp2 := mfderiv_comp p
      (hinclV_loc.contMDiff.mdifferentiableAt (by simp))
      ((isImmersion_subtypeVal_boundary (n := 1) (k := ∞) ΩV).contMDiff.mdifferentiableAt
        (by simp))
    have hinj : Function.Injective (mfderiv (𝓡 1) (𝓡 1) ψ3 p) := by
      intro v w hvw
      have hsub_inj :=
        (isImmersion_subtypeVal_boundary (n := 1) (k := ∞) ΩV).mfderiv_injective (by simp) p
      have hV_inj := (hinclV_loc p.val).isInvertible_mfderiv (by simp) |>.injective
      apply hsub_inj
      apply hV_inj
      have heq : (mfderiv (𝓡∂ 2) (𝓡∂ 2) inclV p.val).comp
          (mfderiv (𝓡 1) (𝓡∂ 2) (Subtype.val : ↥((𝓡∂ 2).boundary ΩV) → ΩV) p) =
          (mfderiv (𝓡 1) (𝓡∂ 2) (Subtype.val :
            ↥((𝓡∂ 2).boundary (WithAtlas F.surface.carrier (FillingCut.chartedSpace F g C))) →
            WithAtlas F.surface.carrier (FillingCut.chartedSpace F g C)) (ψ3 p)).comp
            (mfderiv (𝓡 1) (𝓡 1) ψ3 p) := hcomp2.symm.trans hcomp
      have hv := congrArg (fun L => L v) heq
      have hw := congrArg (fun L => L w) heq
      have hvw' : (mfderiv (𝓡 1) (𝓡∂ 2) (Subtype.val :
            ↥((𝓡∂ 2).boundary (WithAtlas F.surface.carrier (FillingCut.chartedSpace F g C))) →
            WithAtlas F.surface.carrier (FillingCut.chartedSpace F g C)) (ψ3 p))
            (mfderiv (𝓡 1) (𝓡 1) ψ3 p v) =
          (mfderiv (𝓡 1) (𝓡∂ 2) (Subtype.val :
            ↥((𝓡∂ 2).boundary (WithAtlas F.surface.carrier (FillingCut.chartedSpace F g C))) →
            WithAtlas F.surface.carrier (FillingCut.chartedSpace F g C)) (ψ3 p))
            (mfderiv (𝓡 1) (𝓡 1) ψ3 p w) :=
        congrArg _ hvw
      exact hv.trans (hvw'.trans hw.symm)
    have hinv : (mfderiv (𝓡 1) (𝓡 1) ψ3 p).IsInvertible := by
      rw [ContinuousLinearMap.isInvertible_iff_injective_of_finrank_eq (by simp)]
      exact hinj
    obtain ⟨D3, hD3⟩ := hinv
    exact TauCeti.isLocalDiffeomorphAt_of_mfderiv_eq hψ3_sm.contMDiffOn isOpen_univ (mem_univ p)
      BoundarylessManifold.isInteriorPoint (by simp) hD3
  let ψ0 : WithAtlas (linkSupport (F.link i)) (framedLinkChartedSpace (F.link i)) ≃ₘ^∞⟮
      𝓘(ℝ, Fin 1 → ℝ), 𝓡 1⟯
      ↥((𝓡∂ 2).boundary (WithAtlas (FramedCone.exterior (F.link i))
        (FramedCone.exteriorChartedSpace (F.link i)))) :=
    letI := framedLinkChartedSpace (F.link i)
    letI := FramedCone.exteriorChartedSpace (F.link i)
    (FramedCone.exteriorBoundaryDiffeomorph (F.link i)).symm
  have hfactor : fillingCutInputBoundaryMap F g C i = ψ3 ∘ ψ2 ∘ ψ1 ∘ ψ0 := by
    funext y
    apply Subtype.ext
    apply Subtype.ext
    change F.chart i (y.toVal : E4) = ((e (ψ1 (ψ0 y)).val).val.toVal : W)
    exact (hecoe (ψ1 (ψ0 y)).val).symm
  refine ⟨?_, ?_, ?_⟩
  · rw [hfactor]
    exact hψ3_sm.comp (ψ2.contMDiff.comp (ψ1.contMDiff.comp ψ0.contMDiff))
  · rw [hfactor]
    intro y
    exact (hψ3_loc _).comp (hf := (ψ2.isLocalDiffeomorph _).comp
      (hf := (ψ1.isLocalDiffeomorph _).comp (hf := ψ0.isLocalDiffeomorph y)))
  · intro y
    let oU := (orientationWithAtlas (𝓡∂ 2) (FramedCone.exteriorChartedSpace (F.link i))
        (FramedCone.exteriorOrientation (F.link i))).pullback
      (hinclU_loc.contMDiff.of_le (by simp))
      (fun z => (hinclU_loc z).isInvertible_mfderiv (by simp)) (by simp)
    let oV := (orientationWithAtlas (𝓡∂ 2) (FillingCut.chartedSpace F g C)
        (FillingCut.orientation F g C)).pullback
      (hinclV_loc.contMDiff.of_le (by simp))
      (fun z => (hinclV_loc z).isInvertible_mfderiv (by simp)) (by simp)
    have h0 : TauCeti.Manifold.Orientation.IsOrientationPreservingAt
        (orientationWithAtlas 𝓘(ℝ, Fin 1 → ℝ) (framedLinkChartedSpace (F.link i))
          (linkOrientation (F.link i)))
        (TauCeti.boundaryOrientation (n := 1)
          (orientationWithAtlas (𝓡∂ 2) (FramedCone.exteriorChartedSpace (F.link i))
            (FramedCone.exteriorOrientation (F.link i)))) ψ0 y := by
      exact framedCone_exteriorBoundaryDiffeomorph_symm_independentOrientationPreserving
        (F.link i) y.toVal
    have h1_inv : TauCeti.Manifold.Orientation.IsOrientationPreservingAt
        (TauCeti.boundaryOrientation (n := 1) oU)
        (TauCeti.boundaryOrientation (n := 1)
          (orientationWithAtlas (𝓡∂ 2) (FramedCone.exteriorChartedSpace (F.link i))
            (FramedCone.exteriorOrientation (F.link i)))) ψ1.symm (ψ1 (ψ0 y)) :=
      isOrientationPreservingAt_boundary_of_isLocalDiffeomorphAt oU _ inclU ψ1.symm (ψ1 (ψ0 y))
        (fun _ => rfl) (hinclU_loc _)
        (TauCeti.Manifold.Orientation.isOrientationPreservingAt_pullback _ _ _ _ _)
        (ψ1.symm.contMDiff _) ((ψ1.symm.isLocalDiffeomorph _).isInvertible_mfderiv (by simp))
    have h1 : TauCeti.Manifold.Orientation.IsOrientationPreservingAt
        (TauCeti.boundaryOrientation (n := 1)
          (orientationWithAtlas (𝓡∂ 2) (FramedCone.exteriorChartedSpace (F.link i))
            (FramedCone.exteriorOrientation (F.link i))))
        (TauCeti.boundaryOrientation (n := 1) oU) ψ1 (ψ0 y) := by
      simpa only [Diffeomorph.symm_symm, Diffeomorph.symm_apply_apply] using
        h1_inv.diffeomorph_symm (by simp)
    have h2 : TauCeti.Manifold.Orientation.IsOrientationPreservingAt
        (TauCeti.boundaryOrientation (n := 1) oU)
        (TauCeti.boundaryOrientation (n := 1) oV) ψ2 (ψ1 (ψ0 y)) :=
      isOrientationPreservingAt_boundary_of_isLocalDiffeomorphAt oU oV e ψ2 (ψ1 (ψ0 y))
        (fun _ => rfl) (e.isLocalDiffeomorph _) (heop _)
        (ψ2.contMDiff _) ((ψ2.isLocalDiffeomorph _).isInvertible_mfderiv (by simp))
    have h3 : TauCeti.Manifold.Orientation.IsOrientationPreservingAt
        (TauCeti.boundaryOrientation (n := 1) oV)
        (fillingCutBoundaryOrientation F g C) ψ3 (ψ2 (ψ1 (ψ0 y))) :=
      isOrientationPreservingAt_boundary_of_isLocalDiffeomorphAt oV _ inclV ψ3 (ψ2 (ψ1 (ψ0 y)))
        (fun _ => rfl) (hinclV_loc _)
        (TauCeti.Manifold.Orientation.isOrientationPreservingAt_pullback _ _ _ _ _)
        (hψ3_sm _) ((hψ3_loc _).isInvertible_mfderiv (by simp))
    have h01 := TauCeti.Manifold.Orientation.IsOrientationPreservingAt.comp
      (f := ψ0) (g := ψ1) h1 h0
    have h012 := TauCeti.Manifold.Orientation.IsOrientationPreservingAt.comp
      (f := ψ1 ∘ ψ0) (g := ψ2) h2 h01
    rw [hfactor]
    exact TauCeti.Manifold.Orientation.IsOrientationPreservingAt.comp
      (f := ψ2 ∘ ψ1 ∘ ψ0) (g := ψ3) h3 h012

/-- The canonical manifold boundary of ANY punctured filling carrier `F.surface.carrier` is
compact. -/
theorem fillingCut_boundary_compactSpace (F : Filling H W o c)
    (g : ∀ i, InputBallFunction (F.chart i))
    (C : RegularContinuation F.surface (⋃ i, F.chart i '' ball (0 : E4) 1)) :
    CompactSpace ↥((𝓡∂ 2).boundary
      (WithAtlas F.surface.carrier (FillingCut.chartedSpace F g C))) := by
  have := isManifold_withAtlas (FillingCut.isManifold F g C)
  have := isManifold_boundary (n := 1) (k := ∞)
    (WithAtlas F.surface.carrier (FillingCut.chartedSpace F g C))
  refine ⟨?_⟩
  rw [← fillingCutInputBoundaryMap_iUnion_range F g C]
  refine isCompact_iUnion fun i => ?_
  have := isManifold_withAtlas (isManifold_framedLink (F.link i))
  have hcont : Continuous (fillingCutInputBoundaryMap F g C i) :=
    (fillingCutInputBoundaryMap_smooth_and_orientationPreserving F g C i).1.continuous
  exact isCompact_range hcont

/-- The canonical manifold boundary of ANY punctured filling carrier `F.surface.carrier` has
finitely many connected components. -/
theorem fillingCut_boundary_finite_connectedComponents (F : Filling H W o c)
    (g : ∀ i, InputBallFunction (F.chart i))
    (C : RegularContinuation F.surface (⋃ i, F.chart i '' ball (0 : E4) 1)) :
    Finite (ConnectedComponents ↥((𝓡∂ 2).boundary
      (WithAtlas F.surface.carrier (FillingCut.chartedSpace F g C)))) := by
  have : CompactSpace ↥((𝓡∂ 2).boundary
      (WithAtlas F.surface.carrier (FillingCut.chartedSpace F g C))) :=
    fillingCut_boundary_compactSpace F g C
  have : LocallyConnectedSpace ↥((𝓡∂ 2).boundary
      (WithAtlas F.surface.carrier (FillingCut.chartedSpace F g C))) :=
    ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 1))
      ↥((𝓡∂ 2).boundary (WithAtlas F.surface.carrier (FillingCut.chartedSpace F g C)))
  infer_instance

end InputCollarComparison

/-! ### Section 8: Master Bundled Packages & Grand Unification Theorems -/

section MasterPackages

variable {W : Type} [TopologicalSpace W] [ChartedSpace E4 W] [IsManifold (𝓡 4) ∞ W]

/-- Complete bundled interface for a closed framed oriented surface `S` in `(W, o)`, uniting
`Germs`, `SurfaceCharts`, `ClosedSurface`, `NormalFraming`, `OrientationExact`,
`SurfaceOrientation`, and `OrientationContinuity` (Paper F l.582–598, 692–700). -/
structure ClosedSurfaceFramingOrientationPackage (S : SurfaceData W)
    (o : TauCeti.Manifold.Orientation (𝓡 4) W (Fin 4)) where
  /-- Framed-surface regularity without holes. -/
  isFramed : IsFramedSurface S ∅
  /-- Covering regular-level patch for the entire surface. -/
  patch : RegularPatch S
  /-- Coverage of `S.carrier` by `patch.domain`. -/
  cover : S.carrier ⊆ patch.domain
  /-- Smooth two-manifold structure on `S.carrier`. -/
  isManifold : letI := patch.chartedSpaceOfCover cover; IsManifold 𝓘(ℝ, Fin 2 → ℝ) ∞ S.carrier
  /-- Smooth ambient embedding of `S.carrier` into `W`. -/
  isSmoothEmbedding : letI := patch.chartedSpaceOfCover cover
    Manifold.IsSmoothEmbedding 𝓘(ℝ, Fin 2 → ℝ) (𝓡 4) ∞ (Subtype.val : S.carrier → W)
  /-- Tangent-kernel identification at every carrier point. -/
  range_mfderiv : letI := patch.chartedSpaceOfCover cover
    ∀ x : S.carrier,
      (mfderiv 𝓘(ℝ, Fin 2 → ℝ) (𝓡 4) (Subtype.val : S.carrier → W) x).range =
        (mfderiv (𝓡 4) 𝓘(ℝ, E2) S.f (x : W)).ker
  /-- Continuous tangent-first manifold orientation. -/
  surfaceOrientation : letI := patch.chartedSpaceOfCover cover
    TauCeti.Manifold.Orientation 𝓘(ℝ, Fin 2 → ℝ) S.carrier (Fin 2)
  /-- Pointwise short-exact characterization of `surfaceOrientation`. -/
  orientation_eq : letI := patch.chartedSpaceOfCover cover
    surfaceOrientation = patch.tangentOrientation cover o

/-- Construct a `ClosedSurfaceFramingOrientationPackage` from any closed `IsFramedSurface S ∅`. -/
def ClosedSurfaceFramingOrientationPackage.ofIsFramedSurface {S : SurfaceData W}
    (o : TauCeti.Manifold.Orientation (𝓡 4) W (Fin 4)) (hS : IsFramedSurface S ∅) :
    ClosedSurfaceFramingOrientationPackage S o :=
  let hP := exists_covering_regularPatch hS
  { isFramed := hS
    patch := hP.choose
    cover := hP.choose_spec
    isManifold := hP.choose.isManifoldOfCover hP.choose_spec
    isSmoothEmbedding := hP.choose.isSmoothEmbeddingOfCover hP.choose_spec
    range_mfderiv := hP.choose.range_mfderivOfCover hP.choose_spec
    surfaceOrientation := hP.choose.tangentOrientation hP.choose_spec o
    orientation_eq := rfl }

/-- Any two `ClosedSurfaceFramingOrientationPackage`s for the same closed surface are canonically
diffeomorphic by an orientation-preserving diffeomorphism fixing every ambient point. -/
theorem ClosedSurfaceFramingOrientationPackage.canonical_comparison {S : SurfaceData W}
    {o : TauCeti.Manifold.Orientation (𝓡 4) W (Fin 4)}
    (P₁ P₂ : ClosedSurfaceFramingOrientationPackage S o) :
    haveI := isManifold_withAtlas P₁.isManifold
    haveI := isManifold_withAtlas P₂.isManifold
    ∃ e : WithAtlas S.carrier (P₁.patch.chartedSpaceOfCover P₁.cover) ≃ₘ^∞⟮
        𝓘(ℝ, Fin 2 → ℝ), 𝓘(ℝ, Fin 2 → ℝ)⟯
      WithAtlas S.carrier (P₂.patch.chartedSpaceOfCover P₂.cover),
      (∀ x, (e x).toVal = x.toVal) ∧
      ∀ x, TauCeti.Manifold.Orientation.IsOrientationPreservingAt
        (orientationWithAtlas 𝓘(ℝ, Fin 2 → ℝ) (P₁.patch.chartedSpaceOfCover P₁.cover)
          P₁.surfaceOrientation)
        (orientationWithAtlas 𝓘(ℝ, Fin 2 → ℝ) (P₂.patch.chartedSpaceOfCover P₂.cover)
          P₂.surfaceOrientation) e x := by
  have := isManifold_withAtlas P₁.isManifold
  have := isManifold_withAtlas P₂.isManifold
  refine ⟨regularPatchCoverDiffeomorph P₁.patch P₂.patch P₁.cover P₂.cover,
    fun _ => rfl, fun x => ?_⟩
  rw [P₁.orientation_eq, P₂.orientation_eq]
  exact regularPatchCoverDiffeomorph_orientationPreserving P₁.patch P₂.patch P₁.cover P₂.cover o x

/-- Complete bundled radial input-boundary orientation interface for a framed spherical link `L`,
uniting `InputBoundary`, `BoundaryComparison`, `BoundaryKernel`, `RadialOrientation`,
`BoundaryOrientationComparison`, and `Continuation` (Paper F l.590–598). -/
structure RadialInputBoundaryOrientationPackage (L : FramedLink) where
  /-- Framed-surface regularity of the exterior radial carrier away from `ball 0 1`. -/
  exterior_isFramed : IsFramedSurface ⟨FramedCone.exterior L, L.f⟩ (ball (0 : E4) 1)
  /-- Global regular continuation of the exterior radial carrier. -/
  exteriorContinuation : RegularContinuation ⟨FramedCone.exterior L, L.f⟩ (ball (0 : E4) 1)
  /-- Smooth half-space manifold structure on `FramedCone.exterior L`. -/
  exterior_isManifold : letI := FramedCone.exteriorChartedSpace L
    IsManifold (𝓡∂ 2) ∞ (FramedCone.exterior L)
  /-- Sign-`+1` equality between the boundary-induced and independently fixed link orientations. -/
  link_orientation_eq :
    letI := framedLinkChartedSpace L
    FramedCone.linkBoundaryOrientation L = linkOrientation L
  /-- Compactness of the canonical exterior boundary. -/
  boundary_compact : letI := FramedCone.exteriorChartedSpace L
    CompactSpace ↥((𝓡∂ 2).boundary (FramedCone.exterior L))
  /-- Finiteness of connected components of the canonical exterior boundary. -/
  boundary_finite_components : letI := FramedCone.exteriorChartedSpace L
    Finite (ConnectedComponents ↥((𝓡∂ 2).boundary (FramedCone.exterior L)))

/-- Construct the canonical `RadialInputBoundaryOrientationPackage` for any framed link `L`. -/
def RadialInputBoundaryOrientationPackage.mkOfFramedLink (L : FramedLink) :
    RadialInputBoundaryOrientationPackage L where
  exterior_isFramed := framedCone_isFramedSurface_exterior L
  exteriorContinuation := framedConeExteriorContinuation L
  exterior_isManifold := FramedCone.exterior_isManifold L
  link_orientation_eq := FramedCone.linkBoundaryOrientation_eq_linkOrientation L
  boundary_compact := framedCone_boundary_compactSpace L
  boundary_finite_components := framedCone_boundary_finite_connectedComponents L

/-- Complete global differential-topological interface for a punctured lasagna filling `F`,
uniting all sixteen surface-germ, continuation, input-boundary, and orientation leaves
(Paper F l.582–601). -/
structure PuncturedFillingGeometryPackage {H : FramedLink → Type}
    {o : TauCeti.Manifold.Orientation (𝓡 4) W (Fin 4)} {c : SurfaceData W}
    (F : Filling H W o c) where
  /-- Uncut regular continuation of `F.surface` across all input boundaries. -/
  continuation : RegularContinuation F.surface (⋃ i, F.chart i '' ball (0 : E4) 1)
  /-- Smooth global defining functions for every input ball of `F`. -/
  ballFunctions : ∀ i, InputBallFunction (F.chart i)
  /-- Radial input-boundary orientation packages for every input link of `F`. -/
  radialPackages : ∀ i, RadialInputBoundaryOrientationPackage (F.link i)
  /-- Global smooth half-space manifold structure on `F.surface.carrier`. -/
  isManifold : letI := FillingCut.chartedSpace F ballFunctions continuation
    IsManifold (𝓡∂ 2) ∞ F.surface.carrier
  /-- Compactness of the global manifold boundary of `F.surface.carrier`. -/
  boundary_compact : CompactSpace ↥((𝓡∂ 2).boundary
    (WithAtlas F.surface.carrier (FillingCut.chartedSpace F ballFunctions continuation)))
  /-- Finiteness of connected components of the global manifold boundary. -/
  boundary_finite_components : Finite (ConnectedComponents ↥((𝓡∂ 2).boundary
    (WithAtlas F.surface.carrier (FillingCut.chartedSpace F ballFunctions continuation))))

/-- Unconditional existence of `PuncturedFillingGeometryPackage F` for every lasagna filling `F`
on a Hausdorff second-countable smooth oriented four-manifold. -/
theorem exists_puncturedFillingGeometryPackage [T2Space W] [SecondCountableTopology W]
    {H : FramedLink → Type} {o : TauCeti.Manifold.Orientation (𝓡 4) W (Fin 4)} {c : SurfaceData W}
    (F : Filling H W o c) :
    Nonempty (PuncturedFillingGeometryPackage F) := by
  obtain ⟨C⟩ := exists_regularContinuation F.isFramedSurface
  let g : ∀ i, InputBallFunction (F.chart i) :=
    fun i => (exists_inputBallFunction (F.isBallChart i)).some
  exact ⟨{ continuation := C
           ballFunctions := g
           radialPackages := fun i =>
             RadialInputBoundaryOrientationPackage.mkOfFramedLink (F.link i)
           isManifold := FillingCut.isManifold F g C
           boundary_compact := fillingCut_boundary_compactSpace F g C
           boundary_finite_components := fillingCut_boundary_finite_connectedComponents F g C }⟩

/-- **Master Grand-Unification Theorem** uniting all sixteen `ExoticS4.Lib.Movie.*` leaves:
for every lasagna filling `F` on a Hausdorff second-countable smooth oriented four-manifold
`(W, o)`, there exists a global `PuncturedFillingGeometryPackage F` such that:
1. Any two such packages carry canonically diffeomorphic half-space atlases preserving both the
   global tangent-first surface orientation and the canonical outward-first boundary orientation.
2. Around every input ball `i`, `F.chart i` restricts to a smooth local diffeomorphism
   `fillingCutInputBoundaryMap` embedding `linkSupport (F.link i)` onto the `i`-th boundary piece,
   preserving orientation with sign `+1` from `linkOrientation (F.link i)` to the global
   outward-first boundary orientation, with pairwise disjoint images covering the entire boundary.
3. Any stationary `SameGerm` filling `G` with matching tags and ball-chart germs is isotopic to
   `F`.
4. Any smooth common-surface normal map transverse to `F.surface` on a compact locus intersects
   `F.surface.carrier` in finitely many points, each admitting a simultaneous straightening
   chart. -/
theorem master_surface_germs_boundary_orientation_unification
    [T2Space W] [SecondCountableTopology W]
    {H : FramedLink → Type} {o : TauCeti.Manifold.Orientation (𝓡 4) W (Fin 4)}
    {c : SurfaceData W} (F : Filling H W o c) :
    ∃ pkg : PuncturedFillingGeometryPackage F,
      (∀ pkg' : PuncturedFillingGeometryPackage F,
        haveI := isManifold_withAtlas pkg.isManifold
        haveI := isManifold_withAtlas pkg'.isManifold
        haveI := isManifold_boundary (n := 1) (k := ∞)
          (WithAtlas F.surface.carrier
            (FillingCut.chartedSpace F pkg.ballFunctions pkg.continuation))
        haveI := isManifold_boundary (n := 1) (k := ∞)
          (WithAtlas F.surface.carrier
            (FillingCut.chartedSpace F pkg'.ballFunctions pkg'.continuation))
        (∀ x, TauCeti.Manifold.Orientation.IsOrientationPreservingAt
          (orientationWithAtlas (𝓡∂ 2)
            (FillingCut.chartedSpace F pkg.ballFunctions pkg.continuation)
            (FillingCut.orientation F pkg.ballFunctions pkg.continuation))
          (orientationWithAtlas (𝓡∂ 2)
            (FillingCut.chartedSpace F pkg'.ballFunctions pkg'.continuation)
            (FillingCut.orientation F pkg'.ballFunctions pkg'.continuation))
          (fillingCutAtlasDiffeomorph F pkg.ballFunctions pkg'.ballFunctions
            pkg.continuation pkg'.continuation) x) ∧
        (∀ x, TauCeti.Manifold.Orientation.IsOrientationPreservingAt
          (fillingCutBoundaryOrientation F pkg.ballFunctions pkg.continuation)
          (fillingCutBoundaryOrientation F pkg'.ballFunctions pkg'.continuation)
          (fillingCutAtlasBoundaryDiffeomorph F pkg.ballFunctions pkg'.ballFunctions
            pkg.continuation pkg'.continuation) x)) ∧
      (∀ i : Fin F.n,
        haveI := isManifold_withAtlas (isManifold_framedLink (F.link i))
        haveI := isManifold_withAtlas pkg.isManifold
        haveI := isManifold_boundary (n := 1) (k := ∞)
          (WithAtlas F.surface.carrier
            (FillingCut.chartedSpace F pkg.ballFunctions pkg.continuation))
        ContMDiff 𝓘(ℝ, Fin 1 → ℝ) (𝓡 1) ∞
          (fillingCutInputBoundaryMap F pkg.ballFunctions pkg.continuation i) ∧
        ∀ y, TauCeti.Manifold.Orientation.IsOrientationPreservingAt
          (orientationWithAtlas 𝓘(ℝ, Fin 1 → ℝ) (framedLinkChartedSpace (F.link i))
            (linkOrientation (F.link i)))
          (fillingCutBoundaryOrientation F pkg.ballFunctions pkg.continuation)
          (fillingCutInputBoundaryMap F pkg.ballFunctions pkg.continuation i) y) ∧
      (Pairwise (Function.onFun Disjoint fun i =>
        range (fillingCutInputBoundaryMap F pkg.ballFunctions pkg.continuation i)) ∧
       ⋃ i, range (fillingCutInputBoundaryMap F pkg.ballFunctions pkg.continuation i) = univ) ∧
      (∀ (G : Filling H W o c) (e : Fin F.n ≃ Fin G.n),
        (∀ i, G.tag (e i) = F.tag i) →
        (∀ i, G.chart (e i) =ᶠ[𝓝ˢ (closedBall (0 : E4) 1)] F.chart i) →
        F.surface.SameGerm G.surface → F.Isotopic G) ∧
      (∀ (normal : W → E2), ContMDiff (𝓡 4) 𝓘(ℝ, E2) ∞ normal →
        IsCompact {x | x ∈ F.surface.carrier ∧ normal x = 0} →
        (∀ x ∈ F.surface.carrier, normal x = 0 → TransverseCommonSurface F.surface normal x) →
        Nonempty (CommonSurfaceGermPackage F.surface
          (⋃ i, F.chart i '' ball (0 : E4) 1) normal)) := by
  obtain ⟨pkg⟩ := exists_puncturedFillingGeometryPackage F
  refine ⟨pkg, ?_, ?_, ?_, ?_, ?_⟩
  · intro pkg'
    exact ⟨fillingCutAtlasDiffeomorph_orientationPreserving F pkg.ballFunctions
        pkg'.ballFunctions pkg.continuation pkg'.continuation,
      fillingCutAtlasBoundaryDiffeomorph_orientationPreserving F pkg.ballFunctions
        pkg'.ballFunctions pkg.continuation pkg'.continuation⟩
  · intro i
    have h := fillingCutInputBoundaryMap_smooth_and_orientationPreserving F pkg.ballFunctions
      pkg.continuation i
    exact ⟨h.1, h.2.2⟩
  · exact ⟨fillingCutInputBoundaryMap_pairwise_disjoint F pkg.ballFunctions pkg.continuation,
      fillingCutInputBoundaryMap_iUnion_range F pkg.ballFunctions pkg.continuation⟩
  · intro G e htag hchart hS
    exact Filling.isotopic_of_sameGerm F G e htag hchart hS
  · intro normal hn hc ht
    exact ⟨CommonSurfaceGermPackage.mkOfTransverse F.isFramedSurface normal hn hc ht⟩

end MasterPackages

end ExoticS4.Lib.Movie.SurfaceGermsBoundaryOrientationAssembly
