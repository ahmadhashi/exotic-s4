/-
Unified pure-library assembly for branch fiber bounds, branch collision limits,
confluence graph ranks, local confluence height exclusions, constrained Morse
collision heights, ambient critical-height separation, distant projection sites,
distant critical heights, protected source collisions, frozen crossings,
extra-sheet collisions, scalar Cerf birth–death genericity, value crossings,
parameter-relative value paths, and multi-component polygon projections
(Paper F l.582–601, 698–713; GM.1–GM.3; Bar-Natan Figs. 11–13; S3-01).
-/
module

public import ExoticS4.Lib.Movie.BranchFiberBound
public import ExoticS4.Lib.Movie.BranchCollisionLimits
public import ExoticS4.Lib.Movie.ConfluenceGraphRank
public import ExoticS4.Lib.Movie.ConfluenceHeightExclusion
public import ExoticS4.Lib.Movie.MorseCollisionHeights
public import ExoticS4.Lib.Movie.CriticalHeights
public import ExoticS4.Lib.Movie.DistantProjectionSites
public import ExoticS4.Lib.Movie.DistantCriticalHeights
public import ExoticS4.Lib.Movie.ProtectedSourceCollision
public import ExoticS4.Lib.Movie.FrozenCrossing
public import ExoticS4.Lib.Movie.ExtraSheetCollision
public import ExoticS4.Lib.Movie.ScalarCerf
public import ExoticS4.Lib.Movie.ValueCrossings
public import ExoticS4.Lib.Movie.RelativeValueCrossings
public import ExoticS4.Lib.Movie.PolygonProjection

/-!
# Branch Collision, Cerf, and Critical Heights Unifying Assembly

This pure-library assembly unifies fifteen `ExoticS4.Lib.Movie.*` leaves into
five cohesive geometric, analytic, and differential-topological pillars
covering branch fiber control, confluence rank & height exclusion, constrained
and distant critical-height genericity, frozen/protected extra-sheet avoidance,
scalar Cerf and relative value crossings, and regular polygon projections
(Paper F l.582–601, 698–713; GM.1–GM.3; S3-01):

1. **Section 1 — Branch Fiber Bounds, Collision Limits, Confluence Graph Rank &
   Local Height Exclusion (`BranchConfluencePillar`):**
   Unifies `BranchFiberBound`, `BranchCollisionLimits`, `ConfluenceGraphRank`,
   and `ConfluenceHeightExclusion`. Develops the calculus and linear-equivalence
   invariance of `depthDerivative`, packages unified two-sheet neighborhoods
   covering both height-regular transverse branches and MM12/13 Morse-branch
   points, proves the strengthened triple-collision dichotomy and reduced-chart
   Jacobian vanishing, links implicit confluence graph minors to `flagHessian`
   and the MM3/4 bordered Hessian, and packages MM1/2 boundary, MM5 triple,
   and MM3/4 double-extremum height separation.

2. **Section 2 — Constrained Morse Collision Heights, Ambient Critical-Height
   Separation, Distant Projection Sites & Distant Critical Heights
   (`MorseAndDistantGenericsPillar`):**
   Unifies `MorseCollisionHeights`, `CriticalHeights`,
   `DistantProjectionSites`, and `DistantCriticalHeights`. Establishes the
   bilinear and scaling algebra of `MorseCollision.xSlope`, `vSlope`, and
   `minor`, chains gradient rank directly into constrained Morse height gaps,
   packages compactly supported distinct-height ambient bumps preserving
   `IsMorseOn`, develops `ProjectionFiberRegular` invariance and full
   coordinate-partition exclusions (including `no_three_tied_triples`,
   `no_quadruple_and_triple_exchange`, `no_two_triple_exchanges`, and arbitrary
   `k ≥ 5` site exclusions), and unites distant projection ties with
   `CriticalHeightComparisons` on one relative polynomial family.

3. **Section 3 — Protected Source Collisions, Frozen Crossings & Extra-Sheet
   Collisions (`ProtectedFrozenExtraSheetPillar`):**
   Unifies `ProtectedSourceCollision`, `FrozenCrossing`, and
   `ExtraSheetCollision`. Combines protected collar regularity with branch
   collision exclusion and stationary protected readings, automatically upgrades
   protected transverse still pairs into simultaneous frozen-crossing
   straightening coordinates, proves that a frozen transverse double cannot be a
   `FlagConfiguration.regularDouble`, establishes chain-rule functoriality of
   `mapJet` and invertibility of `mapJet` for frozen-crossing coordinates,
   composes extra-frozen and extra-active normal-rank extensions, and provides
   the full codimension-excess exclusion catalogue for extra-sheet collisions.

4. **Section 4 — Scalar Cerf Birth–Death Genericity, Value Crossings,
   Parameter-Relative Value Paths & Multi-Component Polygon Projections
   (`CerfCrossingsPolygonPillar`):**
   Unifies `ScalarCerf`, `ValueCrossings`, `RelativeValueCrossings`, and
   `PolygonProjection`. Develops set algebra and birth–death direction
   consequences for `degenerateHeightTimes`, establishes invariance,
   no-triple/no-simultaneous-pair, and velocity-difference properties of
   `SimpleValueCrossings`, proves a direct cross-leaf synthesis producing a
   relative scalar Cerf perturbation together with relative value paths whose
   crossings are strictly disjoint from all birth–death times, and packages
   multi-component `PolygonFamily` union/composition regularity and dense
   regular projection directions.

5. **Section 5 — Master Branch Collision & Critical Heights Grand Unification:**
   Unifies all fifteen leaves into the four pillar bundles, four cross-pillar
   flagship synthesis theorems, and the top-level
   `MasterBranchCollisionCriticalHeightsBundle` and
   `master_branch_collision_critical_heights_unification` capstone theorem.
-/

@[expose] public noncomputable section

namespace ExoticS4.Lib.Movie.BranchCollisionCriticalHeightsAssembly

open ContinuousLinearMap Filter Function MeasureTheory Set TauCeti
open ExoticS4.Movie ExoticS4.Movie.ProjectionDividedDifference
open ExoticS4.Movie.MorseCollision ExoticS4.Movie.ExtraSheetCollision
open scoped ContDiff Manifold NNReal Topology

/-! ### Section 1: Branch Fiber Bounds, Collision Limits, Confluence Rank & Height Exclusion -/

section BranchConfluence

section DepthDerivativeCalculus

variable {P W W' : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup W'] [NormedSpace ℝ W']

/-- The depth derivative of a constant map vanishes everywhere (F l.587–601). -/
theorem depthDerivative_const (c : W) (z : P × ℝ) :
    depthDerivative (fun _ : P × ℝ => c) z = 0 := by
  simp [depthDerivative]

/-- The depth derivative is additive at points of differentiability (F l.587–601). -/
theorem depthDerivative_add {f g : P × ℝ → W} {z : P × ℝ}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    depthDerivative (fun x => f x + g x) z = depthDerivative f z + depthDerivative g z := by
  simp [depthDerivative, fderiv_fun_add hf hg]

/-- The depth derivative commutes with scalar multiplication (F l.587–601). -/
theorem depthDerivative_smul {f : P × ℝ → W} {z : P × ℝ} (c : ℝ)
    (hf : DifferentiableAt ℝ f z) :
    depthDerivative (fun x => c • f x) z = c • depthDerivative f z := by
  simp [depthDerivative, fderiv_fun_const_smul hf]

/-- The depth derivative respects negation (F l.587–601). -/
theorem depthDerivative_neg {f : P × ℝ → W} {z : P × ℝ} :
    depthDerivative (fun x => -f x) z = -depthDerivative f z := by
  simp [depthDerivative, fderiv_fun_neg]

/-- The depth derivative respects subtraction at points of differentiability (F l.587–601). -/
theorem depthDerivative_sub {f g : P × ℝ → W} {z : P × ℝ}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    depthDerivative (fun x => f x - g x) z = depthDerivative f z - depthDerivative g z := by
  simp [depthDerivative, fderiv_fun_sub hf hg]

/-- The depth derivative depends only on the germ of `f` at `z` (F l.587–601). -/
theorem depthDerivative_congr_of_eventuallyEq {f g : P × ℝ → W} {z : P × ℝ}
    (h : f =ᶠ[𝓝 z] g) : depthDerivative f z = depthDerivative g z := by
  simp only [depthDerivative, h.fderiv_eq]

/-- Postcomposition with a continuous linear map commutes with `depthDerivative`
at points of differentiability (F l.587–601). -/
theorem depthDerivative_clm_comp (L : W →L[ℝ] W') {f : P × ℝ → W} {z : P × ℝ}
    (hf : DifferentiableAt ℝ f z) :
    depthDerivative (fun x => L (f x)) z = L (depthDerivative f z) := by
  have h := (L.hasFDerivAt.comp z hf.hasFDerivAt).fderiv
  simpa [depthDerivative, Function.comp_def] using DFunLike.congr_fun h (0, 1)

/-- Second-order `depthDerivative` commutes with postcomposition by a continuous
linear map on `C^2` germs (F l.587–601). -/
theorem depthDerivative_depthDerivative_clm_comp (L : W →L[ℝ] W') {f : P × ℝ → W} {z : P × ℝ}
    (hf : ContDiffAt ℝ 2 f z) :
    depthDerivative (depthDerivative (fun x => L (f x))) z =
      L (depthDerivative (depthDerivative f) z) := by
  have h1 : depthDerivative (fun x => L (f x)) =ᶠ[𝓝 z] fun x => L (depthDerivative f x) :=
    (hf.eventually (by norm_num)).mono fun x hx =>
      depthDerivative_clm_comp L (hx.differentiableAt (by norm_num))
  have hd : DifferentiableAt ℝ (depthDerivative f) z :=
    ((hf.fderiv_right (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2)).clm_apply
      contDiffAt_const).differentiableAt (by simp)
  exact (depthDerivative_congr_of_eventuallyEq h1).trans (depthDerivative_clm_comp L hd)

/-- Linear-equivalence invariance of the uniform local two-point depth fiber bound:
postcomposing `f` with a continuous linear equivalence preserves both the `C^2`
hypothesis and nonvanishing second depth derivative (F l.587–601). -/
theorem exists_depth_fiber_bound_comp_cle (e : W ≃L[ℝ] W') {f : P × ℝ → W} {p : P} {v : ℝ}
    (hf : ContDiffAt ℝ 2 f (p, v)) (hvv : depthDerivative (depthDerivative f) (p, v) ≠ 0) :
    ∃ U ∈ 𝓝 p, ∃ J ∈ 𝓝 v, ∀ q ∈ U, ∀ a ∈ J, ∀ b ∈ J, ∀ c ∈ J,
      e (f (q, a)) = e (f (q, b)) → e (f (q, b)) = e (f (q, c)) → a = b ∨ b = c ∨ a = c := by
  have hcomp : ContDiffAt ℝ 2 (fun x => e (f x)) (p, v) :=
    (e.contDiff (n := 2)).contDiffAt.comp (p, v) hf
  have hnz : depthDerivative (depthDerivative (fun x => e (f x))) (p, v) ≠ 0 := by
    change depthDerivative (depthDerivative (fun x => e.toContinuousLinearMap (f x))) (p, v) ≠ 0
    rw [depthDerivative_depthDerivative_clm_comp e.toContinuousLinearMap hf]
    exact fun h => hvv (e.injective (h.trans e.map_zero.symm))
  exact exists_depth_fiber_bound hcomp hnz

/-- If `L ∘ f` has nonzero second depth derivative for some continuous linear map `L`,
then `f` itself enjoys a uniform two-point depth fiber bound near `(p, v)` (F l.587–601). -/
theorem exists_depth_fiber_bound_of_clm (L : W →L[ℝ] W') {f : P × ℝ → W} {p : P} {v : ℝ}
    (hf : ContDiffAt ℝ 2 f (p, v))
    (hvv : depthDerivative (depthDerivative (fun x => L (f x))) (p, v) ≠ 0) :
    ∃ U ∈ 𝓝 p, ∃ J ∈ 𝓝 v, ∀ q ∈ U, ∀ a ∈ J, ∀ b ∈ J, ∀ c ∈ J,
      f (q, a) = f (q, b) → f (q, b) = f (q, c) → a = b ∨ b = c ∨ a = c := by
  have hnz : depthDerivative (depthDerivative f) (p, v) ≠ 0 := by
    intro h0
    apply hvv
    rw [depthDerivative_depthDerivative_clm_comp L hf, h0, map_zero]
  exact exists_depth_fiber_bound hf hnz

end DepthDerivativeCalculus

section UnifiedTwoSheetBranch

variable {M : Type*} [TopologicalSpace M] [ChartedSpace FlagSourcePlane M]

/-- Unified local two-sheet fiber bound around a spacetime point `(s, p)` of a
`FlagFamily`. Both height-regular transverse branches (`BranchFiberBound`) and
MM12/13 Morse-branch critical points (`BranchCollisionLimits`) canonically
construct this package (F l.587–601). -/
structure TwoSheetNeighborhoodPackage (A : FlagFamily M) (s : ℝ) (p : M) where
  /-- Spacetime neighborhood around `(s, p)`. -/
  nbhd : Set (ℝ × M)
  /-- `nbhd` is a neighborhood of `(s, p)`. -/
  mem_nhds : nbhd ∈ 𝓝 (s, p)
  /-- Every fixed-time projection fiber inside `nbhd` has at most two points. -/
  at_most_two : ∀ {t : ℝ} {x y z : M}, (t, x) ∈ nbhd → (t, y) ∈ nbhd → (t, z) ∈ nbhd →
    A.projection t x = A.projection t y → A.projection t y = A.projection t z →
    x = y ∨ y = z ∨ x = z

namespace TwoSheetNeighborhoodPackage

variable {A : FlagFamily M} {s : ℝ} {p : M}

/-- Construct a `TwoSheetNeighborhoodPackage` at a height-regular transverse
Whitney branch (unifying `BranchFiberBound`, F l.587–601). -/
theorem of_transverseHeightBranch [IsManifold 𝓘(ℝ, FlagSourcePlane) ∞ M]
    (hb : A.IsBranch s p) (hh : ¬ A.IsHeightCritical s p)
    (hr : A.IsTransverseHeightBranch s p) :
    Nonempty (TwoSheetNeighborhoodPackage A s p) := by
  obtain ⟨U, hU, hbound⟩ := A.exists_two_sheet_neighborhood hb hh hr
  exact ⟨⟨U, hU, hbound⟩⟩

/-- Construct a `TwoSheetNeighborhoodPackage` at an MM12/13 height-critical
Morse-branch point (unifying `BranchCollisionLimits`, F l.599–601). -/
theorem of_morseBranch [IsManifold 𝓘(ℝ, FlagSourcePlane) ∞ M]
    (hb : A.IsBranch s p) (hc : A.IsHeightCritical s p)
    (hr : A.MorseBranchRegular s p) :
    Nonempty (TwoSheetNeighborhoodPackage A s p) := by
  obtain ⟨U, hU, hbound⟩ := A.exists_two_sheet_neighborhood_morseBranch hb hc hr
  exact ⟨⟨U, hU, hbound⟩⟩

/-- Any two-sheet neighborhood excludes three pairwise distinct sources in a
single fixed-time projection fiber (F l.587–601). -/
theorem no_three_distinct (pkg : TwoSheetNeighborhoodPackage A s p)
    {t : ℝ} {x y z : M} (hx : (t, x) ∈ pkg.nbhd) (hy : (t, y) ∈ pkg.nbhd)
    (hz : (t, z) ∈ pkg.nbhd) (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z) :
    ¬ (A.projection t x = A.projection t y ∧ A.projection t y = A.projection t z) := by
  rintro ⟨e1, e2⟩
  rcases pkg.at_most_two hx hy hz e1 e2 with h | h | h
  · exact hxy h
  · exact hyz h
  · exact hxz h

/-- Any two-sheet neighborhood bounds the cardinality of every finite subset
of a fixed-time projection fiber inside `nbhd` by two (F l.587–601). -/
theorem finset_fiber_card_le_two (pkg : TwoSheetNeighborhoodPackage A s p)
    {t : ℝ} {q : FlagProjectionSpace} {F : Finset M}
    (hmem : ∀ x ∈ F, (t, x) ∈ pkg.nbhd) (hproj : ∀ x ∈ F, A.projection t x = q) :
    F.card ≤ 2 := by
  classical
  by_contra hgt
  have h3 : 2 < F.card := Nat.lt_of_not_ge hgt
  obtain ⟨S, hSF, hcard⟩ := Finset.exists_subset_card_eq h3
  obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := Finset.card_eq_three.mp hcard
  have hx : x ∈ F := hSF (by simp)
  have hy : y ∈ F := hSF (by simp)
  have hz : z ∈ F := hSF (by simp)
  exact pkg.no_three_distinct (hmem x hx) (hmem y hy) (hmem z hz) hxy hyz hxz
    ⟨(hproj x hx).trans (hproj y hy).symm, (hproj y hy).trans (hproj z hz).symm⟩

/-- Any two-sheet neighborhood eventually excludes three coalescing slots
of an `n`-tuple from sharing a common projection while remaining injective
(F l.587–601). -/
theorem eventually_exclude_triple (pkg : TwoSheetNeighborhoodPackage A s p)
    {n : ℕ} (i : Fin 3 ↪ Fin n) {x : Fin n → M} (atPoint : ∀ j, x (i j) = p) :
    ∀ᶠ z : ℝ × (Fin n → M) in 𝓝 (s, x), Injective z.2 →
      ¬ ∀ j, A.projection z.1 (z.2 (i j)) = A.projection z.1 (z.2 (i 0)) := by
  have near (j : Fin 3) : ∀ᶠ z : ℝ × (Fin n → M) in 𝓝 (s, x), (z.1, z.2 (i j)) ∈ pkg.nbhd :=
    (continuous_fst.prodMk ((continuous_apply (i j)).comp continuous_snd)).continuousAt.eventually
      (show pkg.nbhd ∈ 𝓝 (s, x (i j)) from atPoint j ▸ pkg.mem_nhds)
  filter_upwards [eventually_all.mpr near] with z hz hinj hties
  have hdist := hinj.comp i.injective
  exact pkg.no_three_distinct (hz 0) (hz 1) (hz 2)
    (fun e => (by decide : (0 : Fin 3) ≠ 1) (hdist e))
    (fun e => (by decide : (1 : Fin 3) ≠ 2) (hdist e))
    (fun e => (by decide : (0 : Fin 3) ≠ 2) (hdist e))
    ⟨(hties 1).symm, (hties 1).trans (hties 2).symm⟩

/-- A spacetime configuration with three slots coalescing at `(s, p)` cannot lie
in `closure (A.multiple n)` whenever `(s, p)` admits a `TwoSheetNeighborhoodPackage`
(F l.587–601). -/
theorem not_mem_closure_multiple (pkg : TwoSheetNeighborhoodPackage A s p)
    {n : ℕ} (i : Fin 3 ↪ Fin n) {x : Fin n → M} (atPoint : ∀ j, x (i j) = p) :
    (s, x) ∉ closure (A.multiple n) := by
  intro hit
  obtain ⟨q, hq, encounter⟩ :=
    mem_closure_iff_nhds.mp hit _ (pkg.eventually_exclude_triple i atPoint)
  exact hq encounter.1 (fun j => encounter.2 (i j) (i 0))

/-- Shrinking a two-sheet neighborhood to a smaller neighborhood of `(s, p)`
preserves the two-sheet property (F l.587–601). -/
def shrink (pkg : TwoSheetNeighborhoodPackage A s p) {V : Set (ℝ × M)}
    (hV : V ∈ 𝓝 (s, p)) (hsub : V ⊆ pkg.nbhd) : TwoSheetNeighborhoodPackage A s p where
  nbhd := V
  mem_nhds := hV
  at_most_two hx hy hz := pkg.at_most_two (hsub hx) (hsub hy) (hsub hz)

end TwoSheetNeighborhoodPackage

/-- Strengthened triple-collision dichotomy uniting `BranchFiberBound` and
`BranchCollisionLimits`: a fully coalescing triple limit in `closure (A.multiple n)`
must violate transversality at a height-regular branch or violate Morse-branch
regularity at a height-critical branch (F l.587–601). -/
theorem triple_collision_dichotomy [IsManifold 𝓘(ℝ, FlagSourcePlane) ∞ M]
    (A : FlagFamily M) {n : ℕ} {z : ℝ × (Fin n → M)} (hit : z ∈ closure (A.multiple n))
    (i : Fin 3 ↪ Fin n) {p : M} (atPoint : ∀ j, z.2 (i j) = p) :
    (¬ A.IsHeightCritical z.1 p ∧ ¬ A.IsTransverseHeightBranch z.1 p) ∨
      (A.IsHeightCritical z.1 p ∧ ¬ A.MorseBranchRegular z.1 p) := by
  have hb : A.IsBranch z.1 p :=
    atPoint 0 ▸ A.isBranch_of_mem_closure_multiple_of_collision hit
      (i.injective.ne (by decide : (0 : Fin 3) ≠ 1))
      ((atPoint 0).trans (atPoint 1).symm)
  by_cases hc : A.IsHeightCritical z.1 p
  · refine Or.inr ⟨hc, fun hr => ?_⟩
    obtain ⟨pkg⟩ := TwoSheetNeighborhoodPackage.of_morseBranch hb hc hr
    exact pkg.not_mem_closure_multiple i atPoint hit
  · refine Or.inl ⟨hc, fun hr => ?_⟩
    obtain ⟨pkg⟩ := TwoSheetNeighborhoodPackage.of_transverseHeightBranch hb hc hr
    exact pkg.not_mem_closure_multiple i atPoint hit

/-- A height-critical branch with `MorseBranchRegular` cannot be the limit of
a coalescing triple in `closure (A.multiple n)` (F l.599–601). -/
theorem not_mem_closure_multiple_of_morseBranch [IsManifold 𝓘(ℝ, FlagSourcePlane) ∞ M]
    (A : FlagFamily M) {n : ℕ} {z : ℝ × (Fin n → M)} (i : Fin 3 ↪ Fin n)
    {p : M} (atPoint : ∀ j, z.2 (i j) = p)
    (hb : A.IsBranch z.1 p) (hc : A.IsHeightCritical z.1 p)
    (hr : A.MorseBranchRegular z.1 p) :
    z ∉ closure (A.multiple n) := by
  obtain ⟨pkg⟩ := TwoSheetNeighborhoodPackage.of_morseBranch hb hc hr
  exact pkg.not_mem_closure_multiple i atPoint

/-- At a reduced regular `FlagBranchChart`, any triple limit in
`closure (A.multiple n)` coalescing at the chart center is impossible;
equivalently, any colliding triple limit forces `b.reduced.jacobian 0 = 0`
(unifying `BranchCollisionLimits`, F l.587–601). -/
theorem reduced_jacobian_eq_zero_of_triple_collision {A : FlagFamily M} {s : ℝ} {p : M}
    (b : FlagBranchChart A s p) {n : ℕ} {x : Fin n → M}
    (hit : (s, x) ∈ closure (A.multiple n)) (i : Fin 3 ↪ Fin n)
    (atPoint : ∀ j, x (i j) = p) :
    b.reduced.jacobian 0 = 0 := by
  by_contra hrank
  obtain ⟨q, hq, encounter⟩ :=
    mem_closure_iff_nhds.mp hit _ (b.eventually_exclude_triple hrank i atPoint)
  exact hq encounter.1 (fun j => encounter.2 (i j) (i 0))

/-- Packaged local pair-uniqueness neighborhood from a reduced regular
`FlagBranchChart`: equal time and height determine the ordered pair up to
interchange, and the unordered range of the pair is uniquely determined
(F l.599–601). -/
structure PairNeighborhoodPackage {A : FlagFamily M} {s : ℝ} {p : M}
    (b : FlagBranchChart A s p) where
  /-- Neighborhood of `(s, fun _ => p)` in spacetime pairs. -/
  nbhd : Set (ℝ × (Fin 2 → M))
  /-- `nbhd` is a neighborhood of the branch diagonal pair. -/
  mem_nhds : nbhd ∈ 𝓝 (s, fun _ : Fin 2 => p)
  /-- Equal time and height identify pairs in `closure (A.multiple 2)` up to swap. -/
  unique_up_to_swap : ∀ q w : closure (A.multiple 2),
    q.val ∈ nbhd → w.val ∈ nbhd → q.val.1 = w.val.1 →
    A.height q.val.1 (q.val.2 0) = A.height w.val.1 (w.val.2 0) →
    q.val.2 = w.val.2 ∨ (q.val.2 0 = w.val.2 1 ∧ q.val.2 1 = w.val.2 0)

namespace PairNeighborhoodPackage

variable {A : FlagFamily M} {s : ℝ} {p : M} {b : FlagBranchChart A s p}

/-- Build a `PairNeighborhoodPackage` from nonvanishing reduced Jacobian
(F l.599–601). -/
theorem of_reduced_rank (b : FlagBranchChart A s p) (rank : b.reduced.jacobian 0 ≠ 0) :
    Nonempty (PairNeighborhoodPackage b) := by
  obtain ⟨N, hN, huniq⟩ := b.exists_pair_neighborhood rank
  exact ⟨⟨N, hN, huniq⟩⟩

/-- Inside a `PairNeighborhoodPackage`, equal time and height force the two
double-closure pairs to have identical unordered source sets (F l.599–601). -/
theorem range_eq_of_time_height_eq (pkg : PairNeighborhoodPackage b)
    {q w : closure (A.multiple 2)} (hq : q.val ∈ pkg.nbhd) (hw : w.val ∈ pkg.nbhd)
    (ht : q.val.1 = w.val.1)
    (hh : A.height q.val.1 (q.val.2 0) = A.height w.val.1 (w.val.2 0)) :
    range q.val.2 = range w.val.2 := by
  rcases pkg.unique_up_to_swap q w hq hw ht hh with heq | ⟨h01, h10⟩
  · rw [heq]
  · ext y
    simp only [mem_range, Fin.exists_fin_two]
    constructor
    · rintro (rfl | rfl)
      · exact Or.inr h01.symm
      · exact Or.inl h10.symm
    · rintro (rfl | rfl)
      · exact Or.inr h10
      · exact Or.inl h01

end PairNeighborhoodPackage

end UnifiedTwoSheetBranch

section ConfluenceRankAndHeightExclusion

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Packaged differential consequences of `confluence_graph_minors` for an
implicit scalar equation `F (S x, x) = 0` at a critical point `fderiv ℝ S 0 = 0`
(F l.599–601). -/
structure ConfluenceGraphMinorsPackage (F : ℝ × E → ℝ) (S : E → ℝ) : Prop where
  /-- The time partial derivative of `F` at `(S 0, 0)` is nonzero. -/
  time_deriv_ne : fderiv ℝ F (S 0, 0) (1, 0) ≠ 0
  /-- Every pure spatial directional derivative of `F` vanishes at `(S 0, 0)`. -/
  spatial_deriv_zero : ∀ v : E, fderiv ℝ F (S 0, 0) (0, v) = 0
  /-- The spatial Hessian of `F` equals `-∂_t F · Hess(S)`. -/
  hessian_eq : ∀ v w : E,
    fderiv ℝ (fderiv ℝ F) (S 0, 0) (0, v) (0, w) =
      -(fderiv ℝ F (S 0, 0) (1, 0) * fderiv ℝ (fderiv ℝ S) 0 v w)

/-- Construct `ConfluenceGraphMinorsPackage` from `confluence_graph_minors`
(F l.599–601). -/
theorem confluenceGraphMinorsPackage_of {F : ℝ × E → ℝ} {S : E → ℝ}
    (hF : ContDiffAt ℝ 2 F (S 0, 0)) (hS : ContDiffAt ℝ 2 S 0)
    (root : (fun x => F (S x, x)) =ᶠ[𝓝 0] fun _ => 0)
    (rank : fderiv ℝ F (S 0, 0) ≠ 0) (critical : fderiv ℝ S 0 = 0) :
    ConfluenceGraphMinorsPackage F S :=
  let ⟨ht, hs, hh⟩ := confluence_graph_minors hF hS root rank critical
  ⟨ht, hs, hh⟩

/-- Non-nullity of the spatial quadratic form of `F` along a vector `v` is
equivalent to non-nullity of the Hessian of `S` along `v` (F l.599–601). -/
theorem ConfluenceGraphMinorsPackage.hessian_ne_zero_iff {F : ℝ × E → ℝ} {S : E → ℝ}
    (pkg : ConfluenceGraphMinorsPackage F S) (v : E) :
    fderiv ℝ (fderiv ℝ F) (S 0, 0) (0, v) (0, v) ≠ 0 ↔
      fderiv ℝ (fderiv ℝ S) 0 v v ≠ 0 := by
  rw [pkg.hessian_eq v v, neg_ne_zero, mul_ne_zero_iff]
  exact ⟨fun h => h.2, fun h => ⟨pkg.time_deriv_ne, h⟩⟩

/-- Direct bridge from `ConfluenceGraphRank` to `flagHessian` (used in
`ConfluenceHeightExclusion.confluence_bordered_rank`): on `FlagSourcePlane`,
`flagHessian S 0 v` equals `- (∂_t F)⁻¹ · D²F(S 0, 0)((0,v), (0,v))`
(F l.599–601). -/
theorem ConfluenceGraphMinorsPackage.flagHessian_ne_zero_iff
    {F : ℝ × FlagSourcePlane → ℝ} {S : FlagSourcePlane → ℝ}
    (pkg : ConfluenceGraphMinorsPackage F S) (v : FlagSourcePlane) :
    flagHessian S 0 v ≠ 0 ↔ fderiv ℝ (fderiv ℝ F) (S 0, 0) (0, v) (0, v) ≠ 0 := by
  have hfh : flagHessian S 0 v = fderiv ℝ (fderiv ℝ S) 0 v v := by
    simp [flagHessian, iteratedFDeriv_two_apply]
  rw [hfh]
  exact (pkg.hessian_ne_zero_iff v).symm

/-- Cross-leaf synthesis of `ConfluenceGraphRank` and `ConfluenceHeightExclusion`:
when outer time `S` is solved implicitly from `F (S x, x) = 0` at a critical
point `fderiv ℝ S 0 = 0`, non-nullity of the spatial Hessian of `F` on the
height tangent `ker (dH 0)` directly guarantees invertibility of the MM3/4
bordered Hessian (F l.599–601). -/
theorem confluence_bordered_rank_of_implicit_equation
    {F : ℝ × FlagSourcePlane → ℝ} {S H : FlagSourcePlane → ℝ}
    (hF : ContDiffAt ℝ 2 F (S 0, 0)) (hS : ContDiffAt ℝ ∞ S 0) (hH : ContDiffAt ℝ ∞ H 0)
    (root : (fun x => F (S x, x)) =ᶠ[𝓝 0] fun _ => 0)
    (rankF : fderiv ℝ F (S 0, 0) ≠ 0) (critical : fderiv ℝ S 0 = 0)
    (hdH : fderiv ℝ H 0 ≠ 0)
    (hnF : ∀ v ≠ 0, fderiv ℝ H 0 v = 0 →
      fderiv ℝ (fderiv ℝ F) (S 0, 0) (0, v) (0, v) ≠ 0) :
    let G (z : FlagSourcePlane × ℝ) := (H z.1, fderiv ℝ S z.1 - z.2 • fderiv ℝ H z.1)
    (fderiv ℝ G 0).IsInvertible := by
  have pkg := confluenceGraphMinorsPackage_of hF (hS.of_le (by simp)) root rankF critical
  exact confluence_bordered_rank hS hH hdH fun v hv htan =>
    (pkg.flagHessian_ne_zero_iff v).mpr (hnF v hv htan)

/-- Symmetry of the still-graph pair rank condition under swapping the two
sheets `f` and `g` (F l.599–601, MM5). -/
theorem still_graph_pair_rank_symm {f g : FlagSourcePlane → ℝ}
    (hf : DifferentiableAt ℝ f 0) (hg : DifferentiableAt ℝ g 0) :
    Surjective (fderiv ℝ (fun z : FlagSourcePlane × FlagSourcePlane =>
      ((z.2.1 - z.1.1, g z.2 - f z.1, z.2.2 - z.1.2), z.1.2)) 0) ↔
    Surjective (fderiv ℝ (fun z : FlagSourcePlane × FlagSourcePlane =>
      ((z.2.1 - z.1.1, f z.2 - g z.1, z.2.2 - z.1.2), z.1.2)) 0) := by
  have h1 := still_graph_pair_rank_iff hf hg
  have h2 := still_graph_pair_rank_iff hg hf
  dsimp only at h1 h2
  rw [h1, h2]
  constructor <;> intro h heq <;> apply h <;> linarith

/-- Adding constants to both still graphs leaves their pair-rank surjectivity
invariant (F l.599–601, MM5). -/
theorem still_graph_pair_rank_add_const {f g : FlagSourcePlane → ℝ}
    (hf : DifferentiableAt ℝ f 0) (hg : DifferentiableAt ℝ g 0) (c₁ c₂ : ℝ) :
    Surjective (fderiv ℝ (fun z : FlagSourcePlane × FlagSourcePlane =>
      ((z.2.1 - z.1.1, (g z.2 + c₂) - (f z.1 + c₁), z.2.2 - z.1.2), z.1.2)) 0) ↔
    Surjective (fderiv ℝ (fun z : FlagSourcePlane × FlagSourcePlane =>
      ((z.2.1 - z.1.1, g z.2 - f z.1, z.2.2 - z.1.2), z.1.2)) 0) := by
  have h1 := still_graph_pair_rank_iff (hf.add_const c₁) (hg.add_const c₂)
  have h2 := still_graph_pair_rank_iff hf hg
  dsimp only at h1 h2
  rw [h1, h2, fderiv_add_const, fderiv_add_const]

/-- Scaling the second minor `K` by a nonzero scalar preserves the split
MM1/2 branch-fold rank condition (F l.587–601). -/
theorem branch_fold_rank_smul_iff {K : FlagSourcePlane × ℝ → ℝ}
    (hK : DifferentiableAt ℝ K 0) {c : ℝ} (hc : c ≠ 0) :
    Surjective (fderiv ℝ (fun z : FlagSourcePlane × ℝ => (2 * z.2, c * K z)) 0) ↔
    Surjective (fderiv ℝ (fun z : FlagSourcePlane × ℝ => (2 * z.2, K z)) 0) := by
  have hKc : DifferentiableAt ℝ (fun z : FlagSourcePlane × ℝ => c * K z) 0 := hK.const_mul c
  rw [branch_fold_rank_iff hKc, branch_fold_rank_iff hK]
  have hb : DifferentiableAt ℝ (fun w : FlagSourcePlane => K (w, 0)) 0 :=
    hK.comp (f := fun w : FlagSourcePlane => (w, (0 : ℝ))) 0
      (differentiableAt_id.prodMk (differentiableAt_const (0 : ℝ)))
  have hmul : fderiv ℝ (fun w : FlagSourcePlane => c * K (w, 0)) 0 =
      c • fderiv ℝ (fun w : FlagSourcePlane => K (w, 0)) 0 := by
    simpa only [smul_eq_mul] using fderiv_fun_const_smul (𝕜 := ℝ) (c := c) hb
  rw [hmul, smul_ne_zero_iff]
  exact ⟨fun h => h.2, fun h => ⟨hc, h⟩⟩

/-- Every branch fold satisfying the hypotheses of `branch_fold_time_depth_minor`
has both injective and surjective `(time, depth)` differential (F l.587–601). -/
theorem branch_fold_time_depth_minor_bijective {K : ℝ × FlagSourcePlane → FlagSourcePlane}
    {γ : ℝ → ℝ × FlagSourcePlane} (hK : DifferentiableAt ℝ K (γ 0))
    (hγ : DifferentiableAt ℝ γ 0) (zeros : K ∘ γ =ᶠ[𝓝 0] fun _ => 0)
    (rank : Surjective (fderiv ℝ K (γ 0))) (ht : (deriv γ 0).1 = 0)
    (hh : (deriv γ 0).2.1 ≠ 0) :
    let I := (ContinuousLinearMap.fst ℝ ℝ ℝ).prod
      ((0 : FlagSourcePlane →L[ℝ] ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ))
    Bijective ((fderiv ℝ K (γ 0)).comp I) :=
  let hinv := branch_fold_time_depth_minor hK hγ zeros rank ht hh
  ⟨hinv.injective, hinv.surjective⟩

/-- Direct consequence of `confluence_affine_jet_rank`: at any differentiable
point `x` of `F : E → ℝ`, adding a linear functional and constant achieves
any prescribed value and gradient simultaneously (F l.587–601). -/
theorem exists_affine_perturbation_prescribing_jet {F : E → ℝ} {x : E}
    (hF : DifferentiableAt ℝ F x) (v₀ : ℝ) (g₀ : E →L[ℝ] ℝ) :
    ∃ c : ℝ × (E →L[ℝ] ℝ),
      let G := fun z => F z + c.1 + c.2 (z - x)
      G x = v₀ ∧ fderiv ℝ G x = g₀ := by
  refine ⟨(v₀ - F x, g₀ - fderiv ℝ F x), ?_, ?_⟩
  · simp
  · have hd := ((hF.hasFDerivAt.add_const (v₀ - F x)).add
        ((g₀ - fderiv ℝ F x).hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const x))).fderiv
    simpa [Pi.add_def, Function.comp_def] using hd

section ConfluenceHeightPackages

variable {M : Type*} [TopologicalSpace M] [ChartedSpace FlagSourcePlane M]
  {A : FlagFamily M}

/-- Packaged MM1/2 boundary height separation and local double-pair control at
a branch fold (`BranchCollisionLimits` + `ConfluenceHeightExclusion`,
F l.587–601). -/
structure BranchFoldExclusionPackage {s : ℝ} {p : M} (b : FlagBranchChart A s p) where
  /-- Neighborhood of `0` along the boundary curve separating all R1 heights. -/
  boundaryNbhd : Set ℝ
  /-- `boundaryNbhd` is a neighborhood of `0`. -/
  boundaryNbhd_mem : boundaryNbhd ∈ 𝓝 (0 : ℝ)
  /-- Physical R1 boundary height is injective on `boundaryNbhd`. -/
  injOn_boundary_height : InjOn (fun t : ℝ => b.signed.height A 0 (t, 0)) boundaryNbhd
  /-- Local unordered pair-uniqueness neighborhood around `(s, p)`. -/
  pairPkg : PairNeighborhoodPackage b

/-- Cross-leaf synthesis of `BranchCollisionLimits` and
`ConfluenceHeightExclusion`: an MM1/2 fold `b.reduced.IsBranchFold` yields
both boundary R1 height injectivity and the local pair-uniqueness neighborhood
(and hence triple-collision exclusion) simultaneously (F l.587–601). -/
theorem exists_branchFoldExclusionPackage {s : ℝ} {p : M}
    (b : FlagBranchChart A s p) (hfold : b.reduced.IsBranchFold) :
    Nonempty (BranchFoldExclusionPackage b) := by
  obtain ⟨V, hV, hinj⟩ := b.injOn_boundary_height hfold
  obtain ⟨pairPkg⟩ := PairNeighborhoodPackage.of_reduced_rank b hfold.2.2
  exact ⟨⟨V, hV, hinj, pairPkg⟩⟩

/-- Inside a `BranchFoldExclusionPackage`, distinct boundary parameters have
strictly distinct physical R1 heights (F l.587–601). -/
theorem BranchFoldExclusionPackage.boundary_height_ne {s : ℝ} {p : M}
    {b : FlagBranchChart A s p} (pkg : BranchFoldExclusionPackage b)
    {t₁ t₂ : ℝ} (h₁ : t₁ ∈ pkg.boundaryNbhd) (h₂ : t₂ ∈ pkg.boundaryNbhd) (hne : t₁ ≠ t₂) :
    b.signed.height A 0 (t₁, 0) ≠ b.signed.height A 0 (t₂, 0) :=
  fun heq => hne (pkg.injOn_boundary_height h₁ h₂ heq)

/-- Packaged MM5 triple-track height separation on a `FlagStratumChart` of
`A.multiple 3` (F l.587–601). -/
structure TripleTrackHeightPackage {q : A.multiple 3}
    (d : FlagStratumChart (A.multiple 3) q ℝ) where
  /-- Neighborhood of `0` along the triple track. -/
  trackNbhd : Set ℝ
  /-- `trackNbhd` is a neighborhood of `0`. -/
  trackNbhd_mem : trackNbhd ∈ 𝓝 (0 : ℝ)
  /-- Physical R3 height is injective on `trackNbhd`. -/
  injOn_height : InjOn (d.height A 0) trackNbhd

/-- Construct a `TripleTrackHeightPackage` from nonzero height velocity
along the triple track (F l.587–601). -/
theorem exists_tripleTrackHeightPackage [IsManifold 𝓘(ℝ, FlagSourcePlane) ∞ M]
    {q : A.multiple 3} (d : FlagStratumChart (A.multiple 3) q ℝ)
    (hv : deriv (d.height A 0) 0 ≠ 0) :
    Nonempty (TripleTrackHeightPackage d) := by
  obtain ⟨V, hV, hinj⟩ := d.injOn_triple_height hv
  exact ⟨⟨V, hV, hinj⟩⟩

/-- Distinct nearby points on a non-stationary triple track have distinct
physical R3 heights (F l.587–601). -/
theorem TripleTrackHeightPackage.height_ne {q : A.multiple 3}
    {d : FlagStratumChart (A.multiple 3) q ℝ} (pkg : TripleTrackHeightPackage d)
    {t₁ t₂ : ℝ} (h₁ : t₁ ∈ pkg.trackNbhd) (h₂ : t₂ ∈ pkg.trackNbhd) (hne : t₁ ≠ t₂) :
    d.height A 0 t₁ ≠ d.height A 0 t₂ :=
  fun heq => hne (pkg.injOn_height h₁ h₂ heq)

/-- Packaged MM3/4 double-confluence height separation covering both arbitrary
fiberwise local extrema and all `FlagConfiguration.regularDouble` R2 events
(F l.599–601). -/
structure DoubleConfluenceHeightPackage {q : A.multiple 2}
    (d : FlagStratumChart (A.multiple 2) q FlagSourcePlane) where
  /-- Neighborhood of `0` in the double stratum chart. -/
  chartNbhd : Set FlagSourcePlane
  /-- `chartNbhd` is a neighborhood of `0`. -/
  chartNbhd_mem : chartNbhd ∈ 𝓝 (0 : FlagSourcePlane)
  /-- `chartNbhd` lies inside `d.chart.source`. -/
  chartNbhd_subset_source : chartNbhd ⊆ d.chart.source
  /-- Physical height separates all fiberwise local extrema in `chartNbhd`. -/
  injOn_extrema : InjOn (d.height A 0)
    {z ∈ chartNbhd | IsLocalExtrOn (d.height A 0) {x | d.time x = d.time z} z}
  /-- Physical height separates all `FlagConfiguration.regularDouble` events in `chartNbhd`. -/
  injOn_regularDouble : InjOn (d.height A 0)
    {z ∈ chartNbhd | FlagConfiguration.regularDouble (d.chart z)}

/-- Construct a `DoubleConfluenceHeightPackage` from critical time, regular
height, and non-null time Hessian on the height tangent (F l.599–601). -/
theorem exists_doubleConfluenceHeightPackage [IsManifold 𝓘(ℝ, FlagSourcePlane) ∞ M]
    {q : A.multiple 2} (d : FlagStratumChart (A.multiple 2) q FlagSourcePlane)
    (hS : fderiv ℝ d.time 0 = 0) (hH : fderiv ℝ (d.height A 0) 0 ≠ 0)
    (hn : ∀ v ≠ 0, fderiv ℝ (d.height A 0) 0 v = 0 → flagHessian d.time 0 v ≠ 0) :
    Nonempty (DoubleConfluenceHeightPackage d) := by
  obtain ⟨V, hV, hextr⟩ := d.injOn_double_extremum_height hS hH hn
  have hmem : V ∩ d.chart.source ∈ 𝓝 (0 : FlagSourcePlane) :=
    inter_mem hV (d.chart.open_source.mem_nhds d.zero_mem)
  refine ⟨⟨V ∩ d.chart.source, hmem, inter_subset_right,
    fun x hx y hy heq => hextr ⟨hx.1.1, hx.2⟩ ⟨hy.1.1, hy.2⟩ heq,
    fun x hx y hy heq => hextr ⟨hx.1.1, d.isLocalExtrOn_of_regularDouble hx.1.2 hx.2⟩
      ⟨hy.1.1, d.isLocalExtrOn_of_regularDouble hy.1.2 hy.2⟩ heq⟩⟩

/-- Cross-leaf synthesis (`ConfluenceGraphRank` + `ConfluenceHeightExclusion`):
construct a `DoubleConfluenceHeightPackage` when `d.time` is solved implicitly
from a scalar confluence equation `F (d.time x, x) = 0` whose spatial Hessian
is non-null on the height tangent (F l.599–601). -/
theorem exists_doubleConfluenceHeightPackage_of_implicit_equation
    [IsManifold 𝓘(ℝ, FlagSourcePlane) ∞ M]
    {q : A.multiple 2} (d : FlagStratumChart (A.multiple 2) q FlagSourcePlane)
    {F : ℝ × FlagSourcePlane → ℝ}
    (hF : ContDiffAt ℝ 2 F (d.time 0, 0))
    (root : (fun x => F (d.time x, x)) =ᶠ[𝓝 0] fun _ => 0)
    (rankF : fderiv ℝ F (d.time 0, 0) ≠ 0)
    (hS : fderiv ℝ d.time 0 = 0) (hH : fderiv ℝ (d.height A 0) 0 ≠ 0)
    (hnF : ∀ v ≠ 0, fderiv ℝ (d.height A 0) 0 v = 0 →
      fderiv ℝ (fderiv ℝ F) (d.time 0, 0) (0, v) (0, v) ≠ 0) :
    Nonempty (DoubleConfluenceHeightPackage d) := by
  have pkg := confluenceGraphMinorsPackage_of hF (d.smooth.fst.of_le (by simp)) root rankF hS
  exact exists_doubleConfluenceHeightPackage d hS hH fun v hv htan =>
    (pkg.flagHessian_ne_zero_iff v).mpr (hnF v hv htan)

/-- Distinct `regularDouble` R2 points inside a `DoubleConfluenceHeightPackage`
have strictly different physical heights (F l.599–601). -/
theorem DoubleConfluenceHeightPackage.regularDouble_height_ne {q : A.multiple 2}
    {d : FlagStratumChart (A.multiple 2) q FlagSourcePlane}
    (pkg : DoubleConfluenceHeightPackage d) {z₁ z₂ : FlagSourcePlane}
    (h₁ : z₁ ∈ pkg.chartNbhd) (h₂ : z₂ ∈ pkg.chartNbhd)
    (hr₁ : FlagConfiguration.regularDouble (d.chart z₁))
    (hr₂ : FlagConfiguration.regularDouble (d.chart z₂)) (hne : z₁ ≠ z₂) :
    d.height A 0 z₁ ≠ d.height A 0 z₂ :=
  fun heq => hne (pkg.injOn_regularDouble ⟨h₁, hr₁⟩ ⟨h₂, hr₂⟩ heq)

end ConfluenceHeightPackages

end ConfluenceRankAndHeightExclusion

end BranchConfluence

/-! ### Section 2: Morse Collision Heights, Ambient Critical Heights & Distant Genericity -/

section MorseAndDistant

section MorseCollisionAlgebra

/-- Horizontal slope `xSlope` is additive at points of differentiability (F l.599–601). -/
theorem xSlope_add {H₁ H₂ : (ℝ × ℝ) × ℝ → ℝ} {z : (ℝ × ℝ) × ℝ}
    (h₁ : DifferentiableAt ℝ H₁ z) (h₂ : DifferentiableAt ℝ H₂ z) :
    xSlope (fun u => H₁ u + H₂ u) z = xSlope H₁ z + xSlope H₂ z := by
  simp [xSlope, fderiv_fun_add h₁ h₂]

/-- Horizontal slope `xSlope` commutes with scalar multiplication (F l.599–601). -/
theorem xSlope_smul {H : (ℝ × ℝ) × ℝ → ℝ} {z : (ℝ × ℝ) × ℝ} (c : ℝ)
    (hH : DifferentiableAt ℝ H z) :
    xSlope (fun u => c * H u) z = c * xSlope H z := by
  simpa [xSlope, smul_eq_mul] using
    congrArg (fun L : ((ℝ × ℝ) × ℝ) →L[ℝ] ℝ => L ((0, 1), 0))
      (fderiv_fun_const_smul (c := c) hH)

/-- Adding a constant leaves `xSlope` unchanged (F l.599–601). -/
theorem xSlope_add_const (H : (ℝ × ℝ) × ℝ → ℝ) (c : ℝ) (z : (ℝ × ℝ) × ℝ) :
    xSlope (fun u => H u + c) z = xSlope H z := by
  simp [xSlope, fderiv_add_const]

/-- Vertical slope `vSlope` is additive when the vertical slices are differentiable
(F l.599–601). -/
theorem vSlope_add {H₁ H₂ : (ℝ × ℝ) × ℝ → ℝ} {z : (ℝ × ℝ) × ℝ}
    (h₁ : DifferentiableAt ℝ (fun v => H₁ (z.1, v)) z.2)
    (h₂ : DifferentiableAt ℝ (fun v => H₂ (z.1, v)) z.2) :
    vSlope (fun u => H₁ u + H₂ u) z = vSlope H₁ z + vSlope H₂ z := by
  simp [vSlope, deriv_fun_add h₁ h₂]

/-- Vertical slope `vSlope` commutes with scalar multiplication (F l.599–601). -/
theorem vSlope_smul (H : (ℝ × ℝ) × ℝ → ℝ) (c : ℝ) (z : (ℝ × ℝ) × ℝ) :
    vSlope (fun u => c * H u) z = c * vSlope H z := by
  simp [vSlope, deriv_const_mul_field]

/-- Adding a constant leaves `vSlope` unchanged (F l.599–601). -/
theorem vSlope_add_const (H : (ℝ × ℝ) × ℝ → ℝ) (c : ℝ) (z : (ℝ × ℝ) × ℝ) :
    vSlope (fun u => H u + c) z = vSlope H z := by
  simp [vSlope, deriv_add_const]

/-- The constrained elimination minor `MorseCollision.minor H` vanishes in the
zero base direction (F l.599–601). -/
theorem minor_zero_dir (H : (ℝ × ℝ) × ℝ → ℝ) : minor H 0 = 0 := by
  simp [minor, Prod.mk_zero_zero]

/-- The constrained elimination minor `MorseCollision.minor H` is additive in
the base direction `d` (F l.599–601). -/
theorem minor_add_dir (H : (ℝ × ℝ) × ℝ → ℝ) (d₁ d₂ : ℝ × ℝ) :
    minor H (d₁ + d₂) = minor H d₁ + minor H d₂ := by
  have he : (d₁ + d₂, (0 : ℝ)) = (d₁, 0) + (d₂, 0) := by simp
  simp only [minor, he, map_add]
  ring

/-- The constrained elimination minor `MorseCollision.minor H` is homogeneous in
the base direction `d` (F l.599–601). -/
theorem minor_smul_dir (H : (ℝ × ℝ) × ℝ → ℝ) (c : ℝ) (d : ℝ × ℝ) :
    minor H (c • d) = c * minor H d := by
  have he : (c • d, (0 : ℝ)) = c • (d, (0 : ℝ)) := by simp
  simp only [minor, he, map_smul, smul_eq_mul]
  ring

/-- Adding a constant to the height function `H` preserves `MorseCollision.minor`
identically (F l.599–601). -/
theorem minor_add_const (H : (ℝ × ℝ) × ℝ → ℝ) (c : ℝ) (d : ℝ × ℝ) :
    minor (fun u => H u + c) d = minor H d := by
  have hx : xSlope (fun u => H u + c) = xSlope H := funext (xSlope_add_const H c)
  have hv : vSlope (fun u => H u + c) = vSlope H := funext (vSlope_add_const H c)
  simp only [minor, hx, hv]

/-- Scaling the height function `H` by `c` scales `MorseCollision.minor H d`
quadratically by `c ^ 2` for `C^2` heights (F l.599–601). -/
theorem minor_smul {H : (ℝ × ℝ) × ℝ → ℝ} (hH : ContDiffAt ℝ 2 H 0) (c : ℝ) (d : ℝ × ℝ) :
    minor (fun u => c * H u) d = c ^ 2 * minor H d := by
  have hx_eq : xSlope (fun u => c * H u) =ᶠ[𝓝 0] fun z => c * xSlope H z :=
    (hH.eventually (by norm_num)).mono fun z hz => xSlope_smul c (hz.differentiableAt (by norm_num))
  have hv_loc : vSlope H =ᶠ[𝓝 0] fun z => fderiv ℝ H z (0, 1) :=
    (hH.eventually (by norm_num)).mono fun z hz =>
      ((hz.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt z.2
        ((hasDerivAt_const z.2 z.1).prodMk (hasDerivAt_id z.2))).deriv
  have hv_eq : vSlope (fun u => c * H u) = fun z => c * vSlope H z :=
    funext (vSlope_smul H c)
  have hdx : DifferentiableAt ℝ (xSlope H) 0 :=
    ((hH.fderiv_right (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2)).clm_apply
      contDiffAt_const).differentiableAt (by simp)
  have hdv : DifferentiableAt ℝ (vSlope H) 0 :=
    (((hH.fderiv_right (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2)).clm_apply
      contDiffAt_const).differentiableAt (by simp)).congr_of_eventuallyEq hv_loc
  have dfx : fderiv ℝ (xSlope (fun u => c * H u)) 0 = c • fderiv ℝ (xSlope H) 0 :=
    hx_eq.fderiv_eq.trans (by simpa only [smul_eq_mul] using fderiv_fun_const_smul (c := c) hdx)
  have dfv : fderiv ℝ (vSlope (fun u => c * H u)) 0 = c • fderiv ℝ (vSlope H) 0 := by
    rw [hv_eq]
    simpa only [smul_eq_mul] using fderiv_fun_const_smul (c := c) hdv
  simp only [minor, dfx, dfv, smul_apply, smul_eq_mul]
  ring

/-- Packaged constrained Morse height-gap tracks constructed from
`MorseCollision.exists_morse_height_gap` (F l.599–601, MM12–15). -/
structure MorseHeightGapPackage (H : (ℝ × ℝ) × ℝ → ℝ) where
  /-- Vertical critical-point section `v = u (s, x)`. -/
  vertTrack : ℝ × ℝ → ℝ
  /-- Horizontal critical-point track `x = a s`. -/
  horizTrack : ℝ → ℝ
  /-- Vertical track passes through `0`. -/
  vertTrack_zero : vertTrack 0 = 0
  /-- Horizontal track passes through `0`. -/
  horizTrack_zero : horizTrack 0 = 0
  /-- Nonzero horizontal passage speed at `s = 0`. -/
  speed_ne_zero : deriv horizTrack 0 ≠ 0
  /-- `vSlope H z = 0` locally characterizes `z.2 = vertTrack z.1`. -/
  vert_iff : ∀ᶠ z in 𝓝 (0 : (ℝ × ℝ) × ℝ), vSlope H z = 0 ↔ z.2 = vertTrack z.1
  /-- Joint critical locus locally characterizes the curve `(s, a s, u (s, a s))`. -/
  joint_iff : ∀ᶠ z in 𝓝 (0 : (ℝ × ℝ) × ℝ),
    vSlope H z = 0 ∧ xSlope H z = 0 ↔ z.2 = vertTrack z.1 ∧ z.1.2 = horizTrack z.1.1
  /-- The constrained and free critical heights meet only at `s = 0`. -/
  height_gap : ∀ᶠ s in 𝓝 (0 : ℝ),
    H ((s, 0), vertTrack (s, 0)) = H ((s, horizTrack s), vertTrack (s, horizTrack s)) → s = 0

/-- Construct a `MorseHeightGapPackage` directly from gradient-rank surjectivity
in both the spatial direction `(0, 1)` and passage direction `(1, 0)` together
with the vertical second-derivative pivot (F l.599–601, MM12–15). -/
theorem exists_morseHeightGapPackage_of_gradient_rank {H : (ℝ × ℝ) × ℝ → ℝ}
    {W : Set ((ℝ × ℝ) × ℝ)} (hW : W ∈ 𝓝 0) (hHW : ContDiffOn ℝ ∞ H W)
    (hx : xSlope H 0 = 0) (hv : vSlope H 0 = 0)
    (hpiv : iteratedDeriv 2 (fun v : ℝ => H (0, v)) 0 ≠ 0)
    (hpiv' : fderiv ℝ (vSlope H) 0 (0, 1) ≠ 0)
    (hrSpatial : Surjective (fun k : ℝ × ℝ =>
      (fderiv ℝ (xSlope H) 0 (k.1 • (0, 1), k.2),
       fderiv ℝ (vSlope H) 0 (k.1 • (0, 1), k.2))))
    (hrPassage : Surjective (fun k : ℝ × ℝ =>
      (fderiv ℝ (xSlope H) 0 (k.1 • (1, 0), k.2),
       fderiv ℝ (vSlope H) 0 (k.1 • (1, 0), k.2)))) :
    Nonempty (MorseHeightGapPackage H) := by
  have hdet := minor_ne_of_gradient_rank (0, 1) hpiv' hrSpatial
  have hpass := minor_ne_of_gradient_rank (1, 0) hpiv' hrPassage
  obtain ⟨u, a, hu0, ha0, hspeed, hviff, hjiff, hgap⟩ :=
    exists_morse_height_gap hW hHW hx hv hpiv hdet hpass
  exact ⟨⟨u, a, hu0, ha0, hspeed, hviff, hjiff, hgap⟩⟩

/-- Inside a `MorseHeightGapPackage`, the two height values are strictly unequal
for all nonzero `s` near `0`, and the free track separates from `x = 0` for
all nonzero `s` near `0` (F l.599–601). -/
theorem MorseHeightGapPackage.eventually_distinct_heights_and_track
    {H : (ℝ × ℝ) × ℝ → ℝ} (pkg : MorseHeightGapPackage H) :
    ∀ᶠ s in 𝓝 (0 : ℝ), s ≠ 0 →
      H ((s, 0), pkg.vertTrack (s, 0)) ≠
        H ((s, pkg.horizTrack s), pkg.vertTrack (s, pkg.horizTrack s)) ∧
      pkg.horizTrack s ≠ 0 := by
  have hd : HasDerivAt pkg.horizTrack (deriv pkg.horizTrack 0) 0 :=
    (differentiableAt_of_deriv_ne_zero pkg.speed_ne_zero).hasDerivAt
  have hsep : ∀ᶠ s in 𝓝 (0 : ℝ), pkg.horizTrack s = 0 → s = 0 := by
    have htend : Tendsto (slope pkg.horizTrack 0) (𝓝[≠] 0) (𝓝 (deriv pkg.horizTrack 0)) :=
      hasDerivAt_iff_tendsto_slope.mp hd
    have hne : ∀ᶠ s in 𝓝[≠] 0, slope pkg.horizTrack 0 s ≠ 0 :=
      htend.eventually_ne pkg.speed_ne_zero
    rw [eventually_nhdsWithin_iff] at hne
    filter_upwards [hne] with s hs hzero
    by_contra hs0
    exact hs hs0 (by simp [slope_def_field, hzero, pkg.horizTrack_zero])
  filter_upwards [pkg.height_gap, hsep] with s hgap hs0 hne
  exact ⟨fun heq => hne (hgap heq), fun hz => hne (hs0 hz)⟩

/-- Packaged MM7 boundary critical gap from `exists_boundary_critical_gap`
(F l.599–601). -/
structure BoundaryCriticalGapPackage (H : ℝ × ℝ → ℝ) where
  /-- Curve of fiberwise critical points `x = pair s`. -/
  pair : ℝ → ℝ
  /-- Curve passes through `0` at `s = 0`. -/
  pair_zero : pair 0 = 0
  /-- Nonzero crossing speed `deriv pair 0 ≠ 0`. -/
  speed_ne_zero : deriv pair 0 ≠ 0
  /-- Fiberwise critical points locally equal the graph of `pair`. -/
  graph_iff : ∀ᶠ z : ℝ × ℝ in 𝓝 0, deriv (fun x => H (z.1, x)) z.2 = 0 ↔ z.2 = pair z.1
  /-- Boundary and critical heights coincide only at `s = 0`. -/
  height_gap : ∀ᶠ s in 𝓝 (0 : ℝ), H (s, 0) = H (s, pair s) → s = 0

/-- Construct a `BoundaryCriticalGapPackage` from a Morse double height and
nonzero passage speed (F l.599–601). -/
theorem exists_boundaryCriticalGapPackage {H : ℝ × ℝ → ℝ} (hH : ContDiffAt ℝ ∞ H 0)
    (hm : FlagConfiguration.IsMorseDoubleHeight H)
    (hp : deriv (fun s => deriv (fun x => H (s, x)) 0) 0 ≠ 0) :
    Nonempty (BoundaryCriticalGapPackage H) := by
  obtain ⟨a, ha0, hgraph, hgap, hspeed⟩ := exists_boundary_critical_gap hH hm hp
  exact ⟨⟨a, ha0, hspeed, hgraph, hgap⟩⟩

end MorseCollisionAlgebra

section AmbientCriticalHeights

variable {V E H M : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] [TopologicalSpace M]
  [ChartedSpace H M] {I : ModelWithCorners ℝ E H} [I.Boundaryless] [IsManifold I ∞ M]

/-- Locally constant increments near all critical points of a Morse function on
a compact set `A` preserve both the exact critical set and `IsMorseOn` for all
sufficiently small scalar coefficients (F l.587–598). -/
theorem eventually_isMorseOn_add_smul {f g : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hg : ContMDiff I 𝓘(ℝ) ∞ g)
    {A : Set M} (hA : IsCompact A) (hm : IsMorseOn I f A)
    (hconst : ∀ x ∈ criticalPoints I f ∩ A, ∃ c : ℝ, g =ᶠ[𝓝 x] (fun _ => c)) :
    ∀ᶠ t : ℝ in 𝓝 0,
      criticalPoints I (f + t • g) ∩ A = criticalPoints I f ∩ A ∧
      IsMorseOn I (f + t • g) A := by
  filter_upwards [eventually_criticalPoints_inter_eq_add_smul hf hg hA hconst] with t ht
  have hadd : ContMDiff I 𝓘(ℝ) ∞ (f + t • g) := by
    have heq : f + t • g = fun x => f x + t * g x := funext fun x => by simp
    rw [heq]
    exact hf.add (contMDiff_const.mul hg)
  refine ⟨ht, isMorseOn_iff_criticalPoints.mpr ⟨hadd.contMDiffOn, ?_⟩⟩
  intro x hxA hxcrit
  have hx0 : x ∈ criticalPoints I f ∩ A := ht ▸ ⟨hxcrit, hxA⟩
  obtain ⟨c, hc⟩ := hconst x hx0
  have hshift : (f + t • g) =ᶠ[𝓝 x] fun y => f y + t * c :=
    hc.mono fun y hy => by simp [hy]
  exact (nondegenerate_add_const
    (hm.isManifoldNondegenerateCriticalPoint_of_mem_criticalPoints hx0.2 hx0.1)
    (t * c)).congr_of_eventuallyEq hshift.symm

/-- Packaged compactly supported ambient distinct-height perturbation on a
compact embedded portion `A`, uniting all outputs of
`exists_smallAmbientDistinctHeights` (F l.587–598, 698–713). -/
structure SmallAmbientDistinctHeightsPackage (e : M → V) (f : C^∞⟮I, M; 𝓘(ℝ), ℝ⟯)
    (A : Set M) (U : Set V) (cuts : Set ℝ) (ε : ℝ≥0) where
  /-- Ambient bump function on `V`. -/
  bump : V → ℝ
  /-- Lipschitz constant of `bump`. -/
  lip : ℝ≥0
  /-- `bump` is `C^∞`. -/
  smooth : ContDiff ℝ ∞ bump
  /-- `bump` has compact support. -/
  compact_support : HasCompactSupport bump
  /-- Support of `bump` lies inside the open window `U`. -/
  tsupport_subset : tsupport bump ⊆ U
  /-- `bump` is `lip`-Lipschitz. -/
  lipschitz : LipschitzWith lip bump
  /-- Lipschitz bound is strictly less than `ε`. -/
  lip_lt : lip < ε
  /-- Uniform `C^0` norm bound strictly less than `ε`. -/
  norm_lt : ∀ y : V, ‖bump y‖ < ε
  /-- The perturbed function remains Morse on `A`. -/
  morse_perturbed : IsMorseOn I (fun x => f x + bump (e x)) A
  /-- The critical set on `A` is preserved verbatim. -/
  crit_eq : criticalPoints I (fun x => f x + bump (e x)) ∩ A = criticalPoints I f ∩ A
  /-- Critical heights on `A` are pairwise distinct. -/
  injOn_crit : InjOn (fun x => f x + bump (e x)) (criticalPoints I f ∩ A)
  /-- No critical height on `A` lands in `cuts`. -/
  avoid_cuts : ∀ x ∈ criticalPoints I f ∩ A, f x + bump (e x) ∉ cuts
  /-- Near each critical point on `A`, the perturbation is locally constant. -/
  locally_const : ∀ x ∈ criticalPoints I f ∩ A, ∃ c : ℝ,
    (fun y => f y + bump (e y)) =ᶠ[𝓝 x] (fun y => f y + c)

/-- Construct a `SmallAmbientDistinctHeightsPackage` whenever the critical set
on `A` lies inside `e ⁻¹' U` (F l.587–598, 698–713). -/
theorem exists_smallAmbientDistinctHeightsPackage
    {e : M → V} (he : Manifold.IsSmoothEmbedding I 𝓘(ℝ, V) ∞ e)
    (f : C^∞⟮I, M; 𝓘(ℝ), ℝ⟯) {A : Set M} (hA : IsCompact A)
    (hm : IsMorseOn I f A) {U : Set V} (hU : IsOpen U)
    (hregular : criticalPoints I f ∩ A ⊆ e ⁻¹' U)
    {cuts : Set ℝ} (hcuts : cuts.Finite) (ε : ℝ≥0) (hε : 0 < ε) :
    Nonempty (SmallAmbientDistinctHeightsPackage e f A U cuts ε) := by
  obtain ⟨δ, k, hsm, hcs, hts, hlip, hlt, hn, hm', hce, hinj, hav, hlc⟩ :=
    exists_smallAmbientDistinctHeights he f hA hm hU hregular hcuts ε hε
  exact ⟨⟨δ, k, hsm, hcs, hts, hlip, hlt, hn, hm', hce, hinj, hav, hlc⟩⟩

namespace SmallAmbientDistinctHeightsPackage

variable {e : M → V} {f : C^∞⟮I, M; 𝓘(ℝ), ℝ⟯} {A : Set M} {U : Set V}
  {cuts : Set ℝ} {ε : ℝ≥0}

omit [FiniteDimensional ℝ V] [I.Boundaryless] [IsManifold I ∞ M] in
/-- Outside the open perturbation window `U`, the bump vanishes identically
and the perturbed height agrees with `f` (F l.587–598). -/
theorem eq_of_not_mem_window (pkg : SmallAmbientDistinctHeightsPackage e f A U cuts ε)
    {x : M} (hx : e x ∉ U) : f x + pkg.bump (e x) = f x := by
  have hnot : e x ∉ tsupport pkg.bump := fun h => hx (pkg.tsupport_subset h)
  have hz : pkg.bump (e x) = 0 := image_eq_zero_of_notMem_tsupport hnot
  rw [hz, add_zero]

omit [FiniteDimensional ℝ V] [I.Boundaryless] [IsManifold I ∞ M] in
/-- Two distinct critical points of the perturbed function on `A` have strictly
distinct critical values (F l.587–598). -/
theorem crit_values_ne (pkg : SmallAmbientDistinctHeightsPackage e f A U cuts ε)
    {x y : M} (hx : x ∈ criticalPoints I (fun z => f z + pkg.bump (e z)) ∩ A)
    (hy : y ∈ criticalPoints I (fun z => f z + pkg.bump (e z)) ∩ A) (hne : x ≠ y) :
    f x + pkg.bump (e x) ≠ f y + pkg.bump (e y) :=
  fun heq => hne (pkg.injOn_crit (pkg.crit_eq ▸ hx) (pkg.crit_eq ▸ hy) heq)

omit [FiniteDimensional ℝ V] [I.Boundaryless] [IsManifold I ∞ M] in
/-- Every critical value of the perturbed function on `A` avoids `cuts`
(F l.698–713). -/
theorem perturbed_crit_not_mem_cuts (pkg : SmallAmbientDistinctHeightsPackage e f A U cuts ε)
    {x : M} (hx : x ∈ criticalPoints I (fun z => f z + pkg.bump (e z)) ∩ A) :
    f x + pkg.bump (e x) ∉ cuts :=
  pkg.avoid_cuts x (pkg.crit_eq ▸ hx)

omit [FiniteDimensional ℝ V] in
/-- The set of perturbed critical values on a compact portion `A` is finite
(F l.587–598). -/
theorem finite_perturbed_critical_values
    (pkg : SmallAmbientDistinctHeightsPackage e f A U cuts ε) (hA : IsCompact A)
    (hm : IsMorseOn I f A) :
    ((fun x => f x + pkg.bump (e x)) ''
      (criticalPoints I (fun x => f x + pkg.bump (e x)) ∩ A)).Finite := by
  rw [pkg.crit_eq]
  exact (finite_criticalPoints_inter_of_isMorseOn f.contMDiff hA hm).image _

/-- Weaken the tolerance `ε` and enlarge the window `U` while shrinking the
cut set `cuts` (F l.587–598). -/
def mono (pkg : SmallAmbientDistinctHeightsPackage e f A U cuts ε)
    {U' : Set V} {cuts' : Set ℝ} {ε' : ℝ≥0}
    (hU : U ⊆ U') (hcuts : cuts' ⊆ cuts) (hε : ε ≤ ε') :
    SmallAmbientDistinctHeightsPackage e f A U' cuts' ε' where
  bump := pkg.bump
  lip := pkg.lip
  smooth := pkg.smooth
  compact_support := pkg.compact_support
  tsupport_subset := pkg.tsupport_subset.trans hU
  lipschitz := pkg.lipschitz
  lip_lt := pkg.lip_lt.trans_le hε
  norm_lt y := (pkg.norm_lt y).trans_le (by exact_mod_cast hε)
  morse_perturbed := pkg.morse_perturbed
  crit_eq := pkg.crit_eq
  injOn_crit := pkg.injOn_crit
  avoid_cuts x hx hc := pkg.avoid_cuts x hx (hcuts hc)
  locally_const := pkg.locally_const

end SmallAmbientDistinctHeightsPackage

/-- Affine separation inside an open ball `Metric.ball 0 δ`: for any `δ > 0`,
there is `|t| < δ` making `p ↦ a p + t * w p` injective and disjoint from `b`
(F l.587–598, 698–713). -/
theorem exists_small_separated_affine {P C : Type*} [Finite P] [Finite C]
    (a w : P → ℝ) (hw : Injective w) (hw0 : ∀ p, w p ≠ 0) (b : C → ℝ)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ t : ℝ, |t| < δ ∧ Injective (fun p => a p + t * w p) ∧
      ∀ p c, a p + t * w p ≠ b c := by
  obtain ⟨t, ht, hinj, hav⟩ := exists_near_separated_affine a w hw hw0 b
    (Metric.ball_mem_nhds (0 : ℝ) hδ)
  exact ⟨t, by simpa [Real.dist_eq] using ht, hinj, hav⟩

end AmbientCriticalHeights

section DistantProjectionAndCriticalHeights

section ProjectionFiberRegularAPI

variable {B R R' : Type*} [TopologicalSpace B]
  [NormedAddCommGroup R] [NormedSpace ℝ R] [FiniteDimensional ℝ R]
  [NormedAddCommGroup R'] [NormedSpace ℝ R'] [FiniteDimensional ℝ R']

omit [FiniteDimensional ℝ R] in
/-- At a non-zero point `f q ≠ 0`, `ProjectionFiberRegular f time q dim` holds
vacuously (F l.599–601). -/
theorem ProjectionFiberRegular.of_ne_zero {f : B → R} {time : B → ℝ} {q : B} {dim : ℕ}
    (hne : f q ≠ 0) : ProjectionFiberRegular f time q dim :=
  fun hz => (hne hz).elim

omit [FiniteDimensional ℝ R] in
/-- At a zero of a regular fiber equation where `dim < finrank ℝ R`, no solution
can exist (dimension-excess exclusion, F l.599–601). -/
theorem ProjectionFiberRegular.ne_zero_of_lt_finrank {f : B → R} {time : B → ℝ} {q : B}
    {dim : ℕ} (h : ProjectionFiberRegular f time q dim)
    (hlt : dim < Module.finrank ℝ R) : f q ≠ 0 :=
  fun hz => (not_le_of_gt hlt) (h hz).1

omit [FiniteDimensional ℝ R] [FiniteDimensional ℝ R'] in
/-- Transport `ProjectionFiberRegular` across a continuous linear equivalence of
the target equation space `R ≃L[ℝ] R'` (F l.599–601). -/
theorem ProjectionFiberRegular.comp_cle (e : R ≃L[ℝ] R') {f : B → R} {time : B → ℝ}
    {q : B} {dim : ℕ} (h : ProjectionFiberRegular f time q dim) :
    ProjectionFiberRegular (fun u => e (f u)) time q dim := by
  intro hz
  have hfq : f q = 0 := e.injective (hz.trans e.map_zero.symm)
  have hrank : Module.finrank ℝ R' = Module.finrank ℝ R := e.toLinearEquiv.finrank_eq.symm
  obtain ⟨hle, heq⟩ := h hfq
  refine ⟨hrank ▸ hle, fun hdim => ?_⟩
  obtain ⟨hiso, clock, hdiff, hreads⟩ := heq (hdim.trans hrank)
  refine ⟨hiso.mono fun u hu hzu => hu (e.injective (hzu.trans e.map_zero.symm)),
    clock ∘ e.symm, ?_, hreads.mono fun u hu => by simpa using hu⟩
  have h0 : e.symm 0 = 0 := map_zero e.symm
  exact (h0.symm ▸ hdiff).comp 0 e.symm.differentiableAt

/-- Extracting `flagCoordinate` on `FlagProjectionSpace` recovers the three
scalar coordinates (F l.599–601). -/
theorem flagCoordinate_apply (w : FlagProjectionSpace) :
    flagCoordinate 0 w = w.1 ∧ flagCoordinate 1 w = w.2.1 ∧ flagCoordinate 2 w = w.2.2 :=
  ⟨rfl, rfl, rfl⟩

/-- Two points in `FlagProjectionSpace` are equal iff all three `flagCoordinate`
evaluations agree (F l.599–601). -/
theorem flagProjectionSpace_ext_iff {u v : FlagProjectionSpace} :
    u = v ↔ ∀ j : Fin 3, flagCoordinate j u = flagCoordinate j v := by
  constructor
  · intro h j; rw [h]
  · intro h
    exact Prod.ext (h 0) (Prod.ext (h 1) (h 2))

/-- Each of the three `flagCoordinate` functionals is surjective onto `ℝ`
(F l.599–601). -/
theorem surjective_flagCoordinate (j : Fin 3) : Surjective (flagCoordinate j) := by
  intro r
  fin_cases j
  · exact ⟨(r, 0, 0), rfl⟩
  · exact ⟨(0, r, 0), rfl⟩
  · exact ⟨(0, 0, r), rfl⟩

end ProjectionFiberRegularAPI

section RegularProjectionTiesTheory

variable {M : Type*} [TopologicalSpace M] [ChartedSpace FlagSourcePlane M]

omit [ChartedSpace FlagSourcePlane M] in
/-- Monotonicity of `RegularProjectionTies` under decreasing interpolation degree
`d' ≤ d`, shrinking `core`, and strengthening `active` (F l.599–601). -/
theorem RegularProjectionTies.mono {project : ℝ → M → FlagProjectionSpace}
    {core core' : Set M} {active active' : ℝ → M → Prop} {d d' : ℕ}
    (h : RegularProjectionTies project core active d)
    (hd : d' ≤ d) (hcore : core' ⊆ core) (hact : ∀ s p, active' s p → active s p) :
    RegularProjectionTies project core' active' d' :=
  fun k hk hbud g hg s x hinj hc ha =>
    h k hk (hbud.trans (Nat.add_le_add_right hd 1)) g hg s x hinj
      (fun i => hcore (hc i)) (fun j i hij => hact s (x i) (ha j i hij))

/-- Monotonicity of `RegularProjectionTiesWithTangents` under decreasing
interpolation degree `d' ≤ d`, shrinking `core`, and strengthening `active`
(F l.587–601). -/
theorem RegularProjectionTiesWithTangents.mono {project : ℝ → M → FlagProjectionSpace}
    {core core' : Set M} {active active' : ℝ → M → Prop} {d d' : ℕ}
    (h : RegularProjectionTiesWithTangents project core active d)
    (hd : d' ≤ d) (hcore : core' ⊆ core) (hact : ∀ s p, active' s p → active s p) :
    RegularProjectionTiesWithTangents project core' active' d' :=
  fun k hk hbud g s x hinj hc hlift =>
    h k hk (hbud.trans (Nat.add_le_add_right hd 1)) g s x hinj
      (fun i => hcore (hc i)) fun y =>
        let ⟨w, hw, hoff⟩ := hlift y
        ⟨w, hw, fun i hna => hoff i (fun ha' => hna (hact s (x i) ha'))⟩

variable {A : FlagFamily M} {active : ℝ → M → Prop} {d : ℕ}

/-- Any `k ≥ 5` distinct sources on the active core (with slot `0` optionally
protected) cannot project to a single point when `k ≤ d + 1` (F l.599–601). -/
theorem no_k_at_one_site (h : RegularProjectionTies A.projection A.core active d)
    {k : ℕ} (hk : 5 ≤ k) (budget : k ≤ d + 1) {s : ℝ} {x : Fin k → M}
    (inj : Injective x) (core : ∀ i, x i ∈ A.core)
    (movable : ∀ i : Fin k, i ≠ ⟨0, by omega⟩ → active s (x i))
    (hit : ∀ i, A.projection s (x i) = A.projection s (x ⟨0, by omega⟩)) :
    False := by
  let emb : Fin 5 ↪ Fin k :=
    ⟨fun j => ⟨j.val, by omega⟩, fun a b hab => Fin.ext (by simpa using congrArg Fin.val hab)⟩
  exact h.no_five_at_one_site (by omega) (inj.comp emb.injective) (fun j => core (emb j))
    (fun j hj => movable (emb j) fun heq => hj (Fin.ext (congrArg Fin.val heq : j.val = 0)))
    (fun j => hit (emb j))

/-- Three distinct triple sites tied at a common movie height cannot occur
simultaneously on the active core when `9 ≤ d + 1` (deriving the geometric
exclusion from `excess_simultaneous_triple_sites`, F l.599–601). -/
theorem no_three_tied_triples (h : RegularProjectionTies A.projection A.core active d)
    (budget : 9 ≤ d + 1) {s : ℝ} {x : Fin 9 → M}
    (inj : Injective x) (core : ∀ i, x i ∈ A.core)
    (movable : ∀ i : Fin 9, i ≠ 0 → active s (x i))
    (triples : ∀ i : Fin 9, A.projection s (x i) =
      A.projection s (x (if i < 3 then 0 else if i < 6 then 3 else 6)))
    (sameHeight : A.height s (x 3) = A.height s (x 0) ∧
      A.height s (x 6) = A.height s (x 0)) :
    False := by
  apply h.exclude (by decide) budget .threeTiedTriples (by decide)
    RegularProjectionTies.excess_simultaneous_triple_sites.1 inj core
    (fun j i hi => movable i (fun heq => hi (heq ▸ by simp [ProjectionAnchors.threeTiedTriples])))
  refine (ProjectionAnchors.rows_eq_zero_iff _ _).mpr fun j i => ?_
  by_cases hj : j = 2
  · subst hj
    have htri := congrArg (flagCoordinate 2) (triples i)
    simp only [ProjectionAnchors.threeTiedTriples, true_or, ↓reduceIte]
    by_cases h3 : i < 3
    · simpa [h3] using htri
    · by_cases h6 : i < 6
      · simp only [h3, h6, ↓reduceIte] at htri
        exact htri.trans sameHeight.1
      · simp only [h3, h6, ↓reduceIte] at htri
        exact htri.trans sameHeight.2
  · simp only [ProjectionAnchors.threeTiedTriples, hj, false_or]
    exact congrArg (flagCoordinate j) (triples i)

/-- An MM10 quadruple cannot occur simultaneously with a height-tied exchange
of two distant triple sites on the active core when `10 ≤ d + 1` (deriving
the geometric exclusion from `excess_simultaneous_triple_sites`, F l.599–601). -/
theorem no_quadruple_and_triple_exchange (h : RegularProjectionTies A.projection A.core active d)
    (budget : 10 ≤ d + 1) {s : ℝ} {x : Fin 10 → M}
    (inj : Injective x) (core : ∀ i, x i ∈ A.core)
    (movable : ∀ i : Fin 10, i ≠ 0 → i ≠ 4 → active s (x i))
    (sites : ∀ i : Fin 10, A.projection s (x i) =
      A.projection s (x (if i < 4 then 0 else if i < 7 then 4 else 7)))
    (sameHeight : A.height s (x 7) = A.height s (x 4)) :
    False := by
  apply h.exclude (by decide) budget .quadrupleAndExchange (by decide)
    RegularProjectionTies.excess_simultaneous_triple_sites.2.1 inj core
    (fun j i hi => movable i
      (fun heq => hi (heq ▸ by simp [ProjectionAnchors.quadrupleAndExchange]))
      (fun heq => hi (heq ▸ by simp [ProjectionAnchors.quadrupleAndExchange])))
  refine (ProjectionAnchors.rows_eq_zero_iff _ _).mpr fun j i => ?_
  by_cases h4 : i < 4
  · simp only [ProjectionAnchors.quadrupleAndExchange, h4, ↓reduceIte]
    simpa [h4] using congrArg (flagCoordinate j) (sites i)
  · by_cases hj : j = 2
    · subst hj
      have hsite := congrArg (flagCoordinate 2) (sites i)
      simp only [ProjectionAnchors.quadrupleAndExchange, h4, ↓reduceIte, true_or]
      by_cases h7 : i < 7
      · simpa [h4, h7] using hsite
      · simp only [h4, h7, ↓reduceIte] at hsite
        exact hsite.trans sameHeight
    · simp only [ProjectionAnchors.quadrupleAndExchange, h4, ↓reduceIte, hj, false_or]
      simpa [h4] using congrArg (flagCoordinate j) (sites i)

/-- Two disjoint R3–R3 triple exchanges cannot occur at the same outer time on
the active core when `12 ≤ d + 1`, even at different heights (deriving the
geometric exclusion from `excess_simultaneous_triple_sites`, F l.599–601). -/
theorem no_two_triple_exchanges (h : RegularProjectionTies A.projection A.core active d)
    (budget : 12 ≤ d + 1) {s : ℝ} {x : Fin 12 → M}
    (inj : Injective x) (core : ∀ i, x i ∈ A.core)
    (movable : ∀ i : Fin 12, i ≠ 0 → i ≠ 6 → active s (x i))
    (sites : ∀ i : Fin 12, A.projection s (x i) =
      A.projection s (x (if i < 3 then 0 else if i < 6 then 3 else if i < 9 then 6 else 9)))
    (sameHeight₁ : A.height s (x 3) = A.height s (x 0))
    (sameHeight₂ : A.height s (x 9) = A.height s (x 6)) :
    False := by
  apply h.exclude (by decide) budget .twoTripleExchanges (by decide)
    RegularProjectionTies.excess_simultaneous_triple_sites.2.2 inj core
    (fun j i hi => movable i
      (fun heq => hi (heq ▸ by simp [ProjectionAnchors.twoTripleExchanges]))
      (fun heq => hi (heq ▸ by simp [ProjectionAnchors.twoTripleExchanges])))
  refine (ProjectionAnchors.rows_eq_zero_iff _ _).mpr fun j i => ?_
  by_cases hj : j = 2
  · subst hj
    have hsite := congrArg (flagCoordinate 2) (sites i)
    simp only [ProjectionAnchors.twoTripleExchanges, ↓reduceIte]
    by_cases h6 : i < 6
    · simp only [h6, ↓reduceIte]
      by_cases h3 : i < 3
      · simpa [h3] using hsite
      · simp only [h3, h6, ↓reduceIte] at hsite
        exact hsite.trans sameHeight₁
    · simp only [h6, ↓reduceIte]
      have h3 : ¬ i < 3 := fun hlt => h6 (lt_trans hlt (by decide))
      by_cases h9 : i < 9
      · simpa [h3, h6, h9] using hsite
      · simp only [h3, h6, h9, ↓reduceIte] at hsite
        exact hsite.trans sameHeight₂
  · simp only [ProjectionAnchors.twoTripleExchanges, hj, ↓reduceIte]
    exact congrArg (flagCoordinate j) (sites i)

end RegularProjectionTiesTheory

section DistantCriticalHeightsTheory

variable {M : Type*} [TopologicalSpace M] [ChartedSpace FlagSourcePlane M]

/-- Surjectivity of the two-source critical-height gap functional (F l.599–601). -/
theorem surjective_criticalGap : Surjective criticalGap :=
  fun y => ⟨![0, y], by simp [criticalGap, heightCoord]⟩

/-- Surjectivity of the three-source simultaneous critical-height gap functional
(F l.599–601). -/
theorem surjective_threeCriticalGaps : Surjective threeCriticalGaps :=
  fun y => ⟨![0, y.1, y.2], by simp [threeCriticalGaps, heightCoord]⟩

/-- Surjectivity of the four-source disjoint critical-height gap functional
(F l.599–601). -/
theorem surjective_disjointCriticalGaps : Surjective disjointCriticalGaps :=
  fun y => ⟨![0, y.1, 0, y.2], by simp [disjointCriticalGaps, heightCoord]⟩

/-- Kernel characterization of `criticalGap` (F l.599–601). -/
theorem criticalGap_eq_zero_iff (v : Fin 2 → ℝ) :
    criticalGap v = 0 ↔ v 1 = v 0 := by
  simp [criticalGap, heightCoord, sub_eq_zero]

/-- Kernel characterization of `threeCriticalGaps` (F l.599–601). -/
theorem threeCriticalGaps_eq_zero_iff (v : Fin 3 → ℝ) :
    threeCriticalGaps v = 0 ↔ v 1 = v 0 ∧ v 2 = v 0 := by
  simp [threeCriticalGaps, heightCoord, Prod.ext_iff, sub_eq_zero]

/-- Kernel characterization of `disjointCriticalGaps` (F l.599–601). -/
theorem disjointCriticalGaps_eq_zero_iff (v : Fin 4 → ℝ) :
    disjointCriticalGaps v = 0 ↔ v 1 = v 0 ∧ v 3 = v 2 := by
  simp [disjointCriticalGaps, heightCoord, Prod.ext_iff, sub_eq_zero]

/-- Monotonicity of `CriticalHeightTies` under shrinking `core` and
strengthening `active` (F l.599–601). -/
theorem CriticalHeightTies.mono {k : ℕ} {R : Type*} [NormedAddCommGroup R] [NormedSpace ℝ R]
    {height : ℝ → M → ℝ} {core core' : Set M}
    {active active' : ℝ → M → Prop} {L : (Fin (k + 1) → ℝ) →L[ℝ] R}
    (h : CriticalHeightTies height core active L)
    (hcore : core' ⊆ core) (hact : ∀ s p, active' s p → active s p) :
    CriticalHeightTies height core' active' L :=
  fun s x inj hc ha crit gap =>
    h s x inj (fun i => hcore (hc i)) (fun i => hact s (x i) (ha i)) crit gap

/-- Monotonicity of `CriticalHeightComparisons` under shrinking `core` and
strengthening `active` (F l.599–601). -/
theorem CriticalHeightComparisons.mono {height : ℝ → M → ℝ} {core core' : Set M}
    {active active' : ℝ → M → Prop}
    (h : CriticalHeightComparisons height core active)
    (hcore : core' ⊆ core) (hact : ∀ s p, active' s p → active s p) :
    CriticalHeightComparisons height core' active' :=
  ⟨CriticalHeightTies.mono h.1 hcore hact,
    CriticalHeightTies.mono h.2.1 hcore hact,
    CriticalHeightTies.mono h.2.2 hcore hact⟩

/-- At a tie of two distinct active critical points, the ordered spacetime pair
is isolated among all nearby critical ties (F l.599–601). -/
theorem CriticalHeightComparisons.isolated_critical_pair {A : FlagFamily M}
    {active : ℝ → M → Prop} (regular : CriticalHeightComparisons A.height A.core active)
    {s : ℝ} (x : Fin 2 → M) (inj : Injective x) (core : ∀ i, x i ∈ A.core)
    (act : ∀ i, active s (x i)) (crit : ∀ i, A.IsHeightCritical s (x i))
    (tie : A.height s (x 1) = A.height s (x 0)) :
    ∀ᶠ u : ℝ × (Fin 2 → M) in 𝓝 (s, x),
      (∀ i, A.IsHeightCritical u.1 (u.2 i)) →
      A.height u.1 (u.2 1) = A.height u.1 (u.2 0) → u = (s, x) := by
  have h := (regular.1 s x inj core act crit (sub_eq_zero.mpr tie)).2.2 (Module.finrank_self ℝ)
  filter_upwards [h.1] with u hu hcrit htie
  exact hu hcrit (sub_eq_zero.mpr htie)

/-- Fixed-source velocity separation at a critical height tie: when both
individual heights are time-differentiable at `s`, their time derivatives
are strictly distinct (F l.599–601). -/
theorem CriticalHeightComparisons.fixed_source_deriv_ne {A : FlagFamily M}
    {active : ℝ → M → Prop} (regular : CriticalHeightComparisons A.height A.core active)
    {s : ℝ} (x : Fin 2 → M) (inj : Injective x) (core : ∀ i, x i ∈ A.core)
    (act : ∀ i, active s (x i)) (crit : ∀ i, A.IsHeightCritical s (x i))
    (tie : A.height s (x 1) = A.height s (x 0))
    (hd₀ : DifferentiableAt ℝ (fun t => A.height t (x 0)) s)
    (hd₁ : DifferentiableAt ℝ (fun t => A.height t (x 1)) s) :
    deriv (fun t => A.height t (x 1)) s ≠ deriv (fun t => A.height t (x 0)) s := by
  have hne := regular.fixed_source_velocity x inj core act crit tie
  intro heq
  apply hne
  rw [deriv_fun_sub hd₁ hd₀, heq, sub_self]

/-- On two continuous active critical tracks whose height difference is
differentiable at a crossing `s`, the two tracks cross cleanly and remain
at strictly different heights for all `t ≠ s` in a neighborhood of `s`
(F l.599–601). -/
theorem CriticalHeightComparisons.eventually_distinct_off_crossing {A : FlagFamily M}
    {active : ℝ → M → Prop} (regular : CriticalHeightComparisons A.height A.core active)
    {s : ℝ} (x : ℝ → Fin 2 → M) (cont : ContinuousAt x s) (inj : Injective (x s))
    (core : ∀ i, x s i ∈ A.core) (act : ∀ i, active s (x s i))
    (crit : ∀ᶠ t in 𝓝 s, ∀ i, A.IsHeightCritical t (x t i))
    (tie : A.height s (x s 1) = A.height s (x s 0))
    (diff : DifferentiableAt ℝ (fun t => A.height t (x t 1) - A.height t (x t 0)) s) :
    ∀ᶠ t in 𝓝 s, t ≠ s → A.height t (x t 1) ≠ A.height t (x t 0) := by
  let gap t := A.height t (x t 1) - A.height t (x t 0)
  have hgap0 : gap s = 0 := sub_eq_zero.mpr tie
  have hne : deriv gap s ≠ 0 := regular.transverse_pair x cont inj core act crit hgap0 diff
  have htend : Tendsto (slope gap s) (𝓝[≠] s) (𝓝 (deriv gap s)) :=
    hasDerivAt_iff_tendsto_slope.mp diff.hasDerivAt
  have hslope := htend.eventually_ne hne
  rw [eventually_nhdsWithin_iff] at hslope
  filter_upwards [hslope] with t ht hts heq
  exact ht hts (by simp [slope_def_field, gap, hgap0, heq])

/-- Packaged simultaneous relative perturbation uniting `DistantProjectionSites`
and `DistantCriticalHeights` together with a countable jet atlas `C` on one
`FlagFamily` `A'` (F l.587–601). -/
structure RelativeCriticalProjectionPackage {ι I : Type*} [Fintype ι] [Countable I]
    [IsManifold 𝓘(ℝ, FlagSourcePlane) ∞ M]
    (A : FlagFamily M) {r d : ℕ} (C : I → FlagJetChart ι r d 3)
    (e : (ℝ × FlagAmbientSpace) ≃L[ℝ] EuclideanSpace ℝ ι)
    (W : Set (ℝ × FlagAmbientSpace)) (ε : ℝ) where
  /-- Smooth cutoff function supported on `W`. -/
  cutoff : EuclideanSpace ℝ ι → ℝ
  /-- Polynomial perturbation coefficients. -/
  coeff : Fin 3 → FlagPolynomialCoefficients ι d
  /-- Perturbed `FlagFamily`. -/
  perturbed : FlagFamily M
  /-- All three ordinary distant critical-height comparison tests hold on `perturbed`. -/
  critical_comparisons :
    CriticalHeightComparisons perturbed.height perturbed.core (fun s p => (s, A.embed s p) ∈ W)
  /-- Every chart in the countable jet atlas `C` is regular at `coeff`. -/
  atlas_regular :
    ∀ i, IsRegularParameterOn ((C i).family cutoff) ((C i).familyDomain cutoff) 0 coeff
  /-- All coordinate-partition projection ties with frozen tangents are regular. -/
  projection_ties :
    RegularProjectionTiesWithTangents perturbed.projection perturbed.core
      (fun s p => (s, A.embed s p) ∈ W) d
  /-- Projected spatial derivatives are unchanged outside `W`. -/
  frozen_deriv_eq : ∀ s p, (s, A.embed s p) ∉ W →
    mvfderiv 𝓘(ℝ, FlagSourcePlane) (perturbed.projection s) p =
      mvfderiv 𝓘(ℝ, FlagSourcePlane) (A.projection s) p
  /-- Uniform `C^5` smallness bound strictly less than `ε`. -/
  c5_small : ∀ k ≤ 5, ∀ z,
    ‖iteratedFDeriv ℝ k (projectedPolynomialMotion e cutoff coeff) z‖ < ε
  /-- The compact core is preserved verbatim. -/
  core_eq : perturbed.core = A.core
  /-- Explicit additive displacement formula. -/
  embed_eq : ∀ s p,
    perturbed.embed s p = A.embed s p + projectedPolynomialMotion e cutoff coeff (s, A.embed s p)
  /-- Pointwise fixity outside `W`. -/
  fixed_outside : ∀ s p, (s, A.embed s p) ∉ W → perturbed.embed s p = A.embed s p
  /-- Open neighborhood of the endpoints `{0, 1}` where the slice is fixed verbatim. -/
  endpoint_fixed : ∃ T : Set ℝ, IsOpen T ∧ 0 ∈ T ∧ 1 ∈ T ∧ ∀ s ∈ T, perturbed.embed s = A.embed s

/-- Construct a `RelativeCriticalProjectionPackage` for any interpolation
budget `7 ≤ d` (F l.587–601). -/
theorem exists_relativeCriticalProjectionPackage {ι I : Type*} [Fintype ι] [Countable I]
    [IsManifold 𝓘(ℝ, FlagSourcePlane) ∞ M]
    (A : FlagFamily M) {r d : ℕ} (C : I → FlagJetChart ι r d 3)
    (budget : 7 ≤ d) (e : (ℝ × FlagAmbientSpace) ≃L[ℝ] EuclideanSpace ℝ ι)
    {W : Set (ℝ × FlagAmbientSpace)} (ho : IsOpen W) (hc : IsCompact (closure W))
    (hend : closure W ⊆ Ioo (0 : ℝ) 1 ×ˢ univ)
    (hW : ∀ i, ∀ p ∈ (C i).domain, ∀ j, e.symm ((C i).centers p.1 j) ∈ W)
    (hR : ∀ i, (C i).RegularEquation) {ε : ℝ} (hε : 0 < ε) :
    Nonempty (RelativeCriticalProjectionPackage A C e W ε) := by
  obtain ⟨b, a, A', hcrit, hatlas, hproj, hfrz, hc5, hcore, hembed, hfix, hendp⟩ :=
    A.exists_relative_family_criticalHeightComparisons C budget e ho hc hend hW hR hε
  exact ⟨⟨b, a, A', hcrit, hatlas, hproj, hfrz, hc5, hcore, hembed, hfix, hendp⟩⟩

namespace RelativeCriticalProjectionPackage

variable {ι I : Type*} [Fintype ι] [Countable I] [IsManifold 𝓘(ℝ, FlagSourcePlane) ∞ M]
  {A : FlagFamily M} {r d : ℕ} {C : I → FlagJetChart ι r d 3}
  {e : (ℝ × FlagAmbientSpace) ≃L[ℝ] EuclideanSpace ℝ ι}
  {W : Set (ℝ × FlagAmbientSpace)} {ε : ℝ}

/-- Extract the underlying `RegularProjectionTies` from a
`RelativeCriticalProjectionPackage` (F l.599–601). -/
theorem toRegularProjectionTies (pkg : RelativeCriticalProjectionPackage A C e W ε) :
    RegularProjectionTies pkg.perturbed.projection pkg.perturbed.core
      (fun s p => (s, A.embed s p) ∈ W) d :=
  pkg.projection_ties.toRegularProjectionTies

/-- Every `RelativeCriticalProjectionPackage` with `11 ≤ d` simultaneously
excludes five sheets at one site, two quadruples, three tied triples, a
quadruple plus a triple exchange, two triple exchanges, three tied critical
heights, and two simultaneous critical-height exchanges on `A'` (F l.599–601). -/
theorem simultaneous_exclusions (pkg : RelativeCriticalProjectionPackage A C e W ε)
    (hd : 11 ≤ d) :
    let act := fun s p => (s, A.embed s p) ∈ W
    (∀ {s : ℝ} {x : Fin 5 → M}, Injective x → (∀ i, x i ∈ pkg.perturbed.core) →
      (∀ i, i ≠ 0 → act s (x i)) →
      ¬ ∀ i, pkg.perturbed.projection s (x i) = pkg.perturbed.projection s (x 0)) ∧
    (∀ {s : ℝ} {x : Fin 8 → M}, Injective x → (∀ i, x i ∈ pkg.perturbed.core) →
      (∀ i, i ≠ 0 → i ≠ 4 → act s (x i)) →
      ¬ ∀ i, pkg.perturbed.projection s (x i) =
        pkg.perturbed.projection s (x (if i < 4 then 0 else 4))) ∧
    (∀ {s : ℝ} {x : Fin 3 → M}, Injective x → (∀ i, x i ∈ pkg.perturbed.core) →
      (∀ i, act s (x i)) → (∀ i, pkg.perturbed.IsHeightCritical s (x i)) →
      ¬ ∀ i, pkg.perturbed.height s (x i) = pkg.perturbed.height s (x 0)) ∧
    (∀ {s : ℝ} {x : Fin 4 → M}, Injective x → (∀ i, x i ∈ pkg.perturbed.core) →
      (∀ i, act s (x i)) → (∀ i, pkg.perturbed.IsHeightCritical s (x i)) →
      pkg.perturbed.height s (x 1) = pkg.perturbed.height s (x 0) →
      pkg.perturbed.height s (x 3) ≠ pkg.perturbed.height s (x 2)) ∧
    (∀ {s : ℝ} {x : Fin 12 → M}, Injective x → (∀ i, x i ∈ pkg.perturbed.core) →
      (∀ i, i ≠ 0 → i ≠ 6 → act s (x i)) →
      (∀ i, pkg.perturbed.projection s (x i) =
        pkg.perturbed.projection s
          (x (if i < 3 then 0 else if i < 6 then 3 else if i < 9 then 6 else 9))) →
      pkg.perturbed.height s (x 3) = pkg.perturbed.height s (x 0) →
      pkg.perturbed.height s (x 9) ≠ pkg.perturbed.height s (x 6)) := by
  have hties := pkg.toRegularProjectionTies
  refine ⟨fun hinj hc hact hhit => hties.no_five_at_one_site (by omega) hinj hc hact hhit,
    fun hinj hc hact hhit => hties.no_two_quadruples (by omega) hinj hc hact hhit,
    fun hinj hc hact hcrit htie => pkg.critical_comparisons.no_three_tied _ hinj hc hact hcrit htie,
    fun hinj hc hact hcrit h1 h2 =>
      pkg.critical_comparisons.no_two_exchanges _ hinj hc hact hcrit h1 h2,
    fun hinj hc hact hsites h1 h2 =>
      no_two_triple_exchanges hties (by omega) hinj hc hact hsites h1 h2⟩

end RelativeCriticalProjectionPackage

end DistantCriticalHeightsTheory

end DistantProjectionAndCriticalHeights

end MorseAndDistant

/-! ### Section 3: Protected Source Collisions, Frozen Crossings & Extra-Sheet Collisions -/

section ProtectedFrozenExtraSheet

section FrozenCrossingCoordinates

variable {M : Type*} [TopologicalSpace M] [ChartedSpace FlagSourcePlane M]
  [IsManifold 𝓘(ℝ, FlagSourcePlane) ∞ M] {A : FlagFamily M} {s : ℝ} {x : Fin 2 → M}

/-- The combined normal-and-height linear map `(N 0, N 1, height)` associated
to a transverse still pair of regular sheets (F l.599–601). -/
def normalsCLM (N : Fin 2 → FlagProjectionSpace →L[ℝ] ℝ) :
    FlagProjectionSpace →L[ℝ] FlagProjectionSpace :=
  (N 0).prod ((N 1).prod (flagCoordinate 2))

/-- Evaluating `normalsCLM` recovers `(N 0 v, N 1 v, v.2.2)` (F l.599–601). -/
theorem normalsCLM_apply (N : Fin 2 → FlagProjectionSpace →L[ℝ] ℝ) (v : FlagProjectionSpace) :
    normalsCLM N v = (N 0 v, N 1 v, v.2.2) := rfl

/-- At a transverse still pair, `normalsCLM N` is an invertible continuous linear
endomorphism of `FlagProjectionSpace` (F l.599–601). -/
theorem isInvertible_normalsCLM (hr : A.IsTransverseStillPair s x)
    (N : Fin 2 → FlagProjectionSpace →L[ℝ] ℝ) (c : Fin 2 → ℝ)
    (unit : ∀ i, N i (-c i, 1, 0) = 1)
    (ann : ∀ i, (N i).comp (A.projectedSheetDerivative s (x i)) = 0) :
    (normalsCLM N).IsInvertible :=
  (ContinuousLinearMap.isInvertible_iff_surjective_of_finrank_eq rfl).mpr
    (hr.surjective_normals N c unit ann)

/-- At a transverse still pair, `normalsCLM N` is bijective (F l.599–601). -/
theorem bijective_normalsCLM (hr : A.IsTransverseStillPair s x)
    (N : Fin 2 → FlagProjectionSpace →L[ℝ] ℝ) (c : Fin 2 → ℝ)
    (unit : ∀ i, N i (-c i, 1, 0) = 1)
    (ann : ∀ i, (N i).comp (A.projectedSheetDerivative s (x i)) = 0) :
    Bijective (normalsCLM N) :=
  let hi := isInvertible_normalsCLM hr N c unit ann
  ⟨hi.injective, hi.surjective⟩

/-- Cross-leaf exclusion (`FrozenCrossing` → `ConfluenceHeightExclusion`):
a frozen transverse still pair `q : A.multiple 2` cannot be a regular R2 double
event `FlagConfiguration.regularDouble q` (F l.587–601). -/
theorem not_regularDouble_of_isTransverseStillPair {q : A.multiple 2}
    (hr : A.IsTransverseStillPair q.val.1 q.val.2) :
    ¬ FlagConfiguration.regularDouble q := by
  rintro ⟨_, d, hmorse⟩
  exact hr.double_height_deriv_ne d hmorse.1

/-- Cross-leaf normal-rank extension (`FrozenCrossing` + `ExtraSheetCollision`):
starting from a checked event involving the first frozen sheet with surjective
equation `old`, appending BOTH a second frozen sheet (at a transverse crossing)
AND a distinct active sheet preserves full surjectivity (F l.599–601). -/
theorem rank_with_extra_frozen_and_active
    {J R : Type*} [NormedAddCommGroup J] [NormedSpace ℝ J]
    [NormedAddCommGroup R] [NormedSpace ℝ R] (hr : A.IsTransverseStillPair s x)
    (N : Fin 2 → FlagProjectionSpace →L[ℝ] ℝ) (c : Fin 2 → ℝ)
    (unit : ∀ i, N i (-c i, 1, 0) = 1)
    (ann : ∀ i, (N i).comp (A.projectedSheetDerivative s (x i)) = 0)
    (old : J →L[ℝ] R) (point : J →L[ℝ] FlagProjectionSpace) (rank : Surjective old)
    (translate : ∀ w : FlagProjectionSpace, w.2.2 = 0 → N 0 w = 0 →
      ∃ j, old j = 0 ∧ point j = w) :
    Surjective (fun v : J × SheetJet => ((old v.1, N 1 (point v.1)), v.2.1 - point v.1)) :=
  rank_with_extra_active (old.prod ((N 1).comp point)) point
    (hr.rank_with_extra_frozen N c unit ann old point rank translate)

/-- Packaged simultaneous local straightening coordinates for two frozen
regular sheets crossing transversely at `(s, y)` (F l.587–601). -/
structure FrozenCrossingCoordinatesPackage (A : FlagFamily M) (s : ℝ)
    (x : Fin 2 → M) (y : FlagProjectionSpace) where
  /-- Braid slopes for the two sheets. -/
  slope : Fin 2 → ℝ
  /-- Braid charts centered at `x 0` and `x 1`. -/
  braid : ∀ i, FlagFamily.BraidChart A s (x i) (slope i)
  /-- Smooth separate-sheet scalar equations `Q 0, Q 1`. -/
  eqn : Fin 2 → ℝ × FlagProjectionSpace → ℝ
  /-- Time- and height-preserving local diffeomorphism straightening both sheets. -/
  chart : OpenPartialHomeomorph (ℝ × FlagProjectionSpace) (ℝ × FlagProjectionSpace)
  /-- `(s, y)` belongs to `chart.source`. -/
  mem_source : (s, y) ∈ chart.source
  /-- Smoothness of `chart.symm` at `chart (s, y)`. -/
  smooth_symm : ContDiffAt ℝ ∞ chart.symm (chart (s, y))
  /-- Smoothness of both scalar equations `eqn i`. -/
  smooth_eqn : ∀ i, ContDiff ℝ ∞ (eqn i)
  /-- Explicit formula preserving outer time and movie height. -/
  chart_eq : ∀ z, chart z = (z.1, eqn 0 z, eqn 1 z, z.2.2.2)
  /-- Zero locus of `eqn i` locally recovers the `i`-th lifted sheet. -/
  zero_iff : ∀ i, ∀ᶠ z in 𝓝 (s, y), eqn i z = 0 ↔
    (A.sourceLift (x i) (z.1, (braid i).source (z.1, FlagFamily.heightAxis (slope i) z.2))).1 = z.2

/-- Construct a `FrozenCrossingCoordinatesPackage` at any transverse still pair
of non-branch, height-regular sources (F l.587–601). -/
theorem exists_frozenCrossingCoordinatesPackage (hr : A.IsTransverseStillPair s x)
    {y : FlagProjectionSpace} (center : ∀ i, A.projection s (x i) = y)
    (imm : ∀ i, ¬ A.IsBranch s (x i)) (height : ∀ i, ¬ A.IsHeightCritical s (x i)) :
    Nonempty (FrozenCrossingCoordinatesPackage A s x y) := by
  obtain ⟨c, B, Q, C, hmem, hsymm, hsm, hceq, hziff⟩ :=
    FlagFamily.exists_frozen_crossing_coordinates hr center imm height
  exact ⟨⟨c, B, Q, C, hmem, hsymm, hsm, hceq, hziff⟩⟩

namespace FrozenCrossingCoordinatesPackage

variable {y : FlagProjectionSpace}

/-- Fixed-time spatial straightening map `v ↦ (chart (s, v)).2` associated
to a `FrozenCrossingCoordinatesPackage` (F l.587–601). -/
def spatialSlice (pkg : FrozenCrossingCoordinatesPackage A s x y) (t : ℝ)
    (v : FlagProjectionSpace) : FlagProjectionSpace :=
  (pkg.chart (t, v)).2

omit [IsManifold 𝓘(ℝ, FlagSourcePlane) ∞ M] in
/-- The straightening chart preserves outer time identically (F l.587–601). -/
theorem preserves_time (pkg : FrozenCrossingCoordinatesPackage A s x y)
    (z : ℝ × FlagProjectionSpace) : (pkg.chart z).1 = z.1 := by
  rw [pkg.chart_eq]

omit [IsManifold 𝓘(ℝ, FlagSourcePlane) ∞ M] in
/-- The straightening chart preserves movie height identically (F l.587–601). -/
theorem preserves_height (pkg : FrozenCrossingCoordinatesPackage A s x y)
    (z : ℝ × FlagProjectionSpace) : (pkg.chart z).2.2.2 = z.2.2.2 := by
  rw [pkg.chart_eq]

omit [IsManifold 𝓘(ℝ, FlagSourcePlane) ∞ M] in
/-- The straightening chart `pkg.chart` is globally `C^∞` (F l.587–601). -/
theorem contDiff_chart (pkg : FrozenCrossingCoordinatesPackage A s x y) :
    ContDiff ℝ ∞ pkg.chart := by
  have heq : (pkg.chart : ℝ × FlagProjectionSpace → ℝ × FlagProjectionSpace) =
      fun z => (z.1, pkg.eqn 0 z, pkg.eqn 1 z, z.2.2.2) := funext pkg.chart_eq
  rw [heq]
  exact contDiff_fst.prodMk ((pkg.smooth_eqn 0).prodMk
    ((pkg.smooth_eqn 1).prodMk contDiff_snd.snd.snd))

omit [IsManifold 𝓘(ℝ, FlagSourcePlane) ∞ M] in
/-- Each fixed-time spatial slice `pkg.spatialSlice t` is globally `C^∞`
(F l.587–601). -/
theorem contDiff_spatialSlice (pkg : FrozenCrossingCoordinatesPackage A s x y) (t : ℝ) :
    ContDiff ℝ ∞ (pkg.spatialSlice t) :=
  (pkg.contDiff_chart.comp (contDiff_const.prodMk contDiff_id)).snd

omit [IsManifold 𝓘(ℝ, FlagSourcePlane) ∞ M] in
/-- The total derivative `fderiv ℝ pkg.chart (s, y)` is invertible (F l.587–601). -/
theorem isInvertible_fderiv_chart (pkg : FrozenCrossingCoordinatesPackage A s x y) :
    (fderiv ℝ pkg.chart (s, y)).IsInvertible := by
  have hf : DifferentiableAt ℝ pkg.chart (s, y) :=
    pkg.contDiff_chart.differentiable (by simp) _
  have hg : DifferentiableAt ℝ pkg.chart.symm (pkg.chart (s, y)) :=
    pkg.smooth_symm.differentiableAt (by simp)
  have hleft : (pkg.chart.symm ∘ pkg.chart) =ᶠ[𝓝 (s, y)] id :=
    Filter.Eventually.mono (pkg.chart.open_source.mem_nhds pkg.mem_source) fun z hz =>
      pkg.chart.left_inv hz
  have hL : (fderiv ℝ pkg.chart.symm (pkg.chart (s, y))).comp (fderiv ℝ pkg.chart (s, y)) =
      ContinuousLinearMap.id ℝ _ := by
    rw [← fderiv_comp (s, y) hg hf, hleft.fderiv_eq, fderiv_id]
  exact (ContinuousLinearMap.isInvertible_iff_injective_of_finrank_eq rfl).mpr fun u v huv => by
    have h1 := congrArg (fderiv ℝ pkg.chart.symm (pkg.chart (s, y))) huv
    simpa only [← ContinuousLinearMap.comp_apply, hL, ContinuousLinearMap.id_apply] using h1

omit [IsManifold 𝓘(ℝ, FlagSourcePlane) ∞ M] in
/-- The fixed-time spatial slice derivative `fderiv ℝ (pkg.spatialSlice s) y` is
invertible at `y` (F l.587–601). -/
theorem isInvertible_fderiv_spatialSlice (pkg : FrozenCrossingCoordinatesPackage A s x y) :
    (fderiv ℝ (pkg.spatialSlice s) y).IsInvertible := by
  have hd := (pkg.contDiff_chart.differentiable (by simp) (s, y)).hasFDerivAt
  have hfst : (ContinuousLinearMap.fst ℝ ℝ FlagProjectionSpace).comp
      (fderiv ℝ pkg.chart (s, y)) = ContinuousLinearMap.fst ℝ ℝ FlagProjectionSpace := by
    have h1 : HasFDerivAt (fun z : ℝ × FlagProjectionSpace => (pkg.chart z).1)
        (ContinuousLinearMap.fst ℝ ℝ FlagProjectionSpace) (s, y) := by
      simpa only [pkg.preserves_time] using
        (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := FlagProjectionSpace) (p := (s, y)))
    exact hd.fst.unique h1
  have hblock := (ContinuousLinearMap.isInvertible_iff_of_fst_comp_eq hfst).mp
    pkg.isInvertible_fderiv_chart
  have hslice : fderiv ℝ (pkg.spatialSlice s) y =
      ((ContinuousLinearMap.snd ℝ ℝ FlagProjectionSpace).comp
        (fderiv ℝ pkg.chart (s, y))).comp
        (ContinuousLinearMap.inr ℝ ℝ FlagProjectionSpace) := by
    have h1 := hd.snd.comp y (hasFDerivAt_prodMk_right s y)
    exact h1.fderiv
  rw [hslice]
  exact hblock

omit [IsManifold 𝓘(ℝ, FlagSourcePlane) ∞ M] in
/-- Cross-leaf synthesis (`FrozenCrossing` → `ExtraSheetCollision`): the first-jet
pushforward `mapJet (pkg.spatialSlice s)` has invertible derivative at every
`SheetJet` based at `y` (F l.587–601). -/
theorem isInvertible_mapJet_spatialSlice (pkg : FrozenCrossingCoordinatesPackage A s x y)
    (j : SheetJet) (hj : j.1 = y) :
    (fderiv ℝ (mapJet (pkg.spatialSlice s)) j).IsInvertible :=
  isInvertible_mapJet (pkg.contDiff_spatialSlice s).contDiffAt
    (hj.symm ▸ pkg.isInvertible_fderiv_spatialSlice)

end FrozenCrossingCoordinatesPackage

end FrozenCrossingCoordinates

section ProtectedSourceAndCrossingBridge

variable {X : ClosedSmooth4} {H : FramedLink → Type} {o : X.Orientation} {c₀ : SurfaceData X}
  {S : Syntax.{0, v} (Filling H X o c₀)}
  {M : Type*} [TopologicalSpace M] [ChartedSpace FlagSourcePlane M]

/-- Packaged stationary continued physical reading from
`BallReadingContext.exists_protected_regular_reading` (F l.589–601). -/
structure StationaryProtectedReadingPackage (b : BallReadingContext S)
    (F : Filling H X o c₀) where
  /-- Continued smooth surface source manifold. -/
  Source : Type
  /-- Topology on `Source`. -/
  top : TopologicalSpace Source
  /-- Smooth surface atlas on `Source`. -/
  charts : ChartedSpace FlagSourcePlane Source
  /-- `C^∞` manifold structure on `Source`. -/
  smooth : IsManifold 𝓘(ℝ, FlagSourcePlane) ∞ Source
  /-- Stationary continued `FlagFamily`. -/
  family : FlagFamily Source
  /-- Stationarity of the embedding across all outer times `s`. -/
  stationary : ∀ s, family.embed s = family.embed 0
  /-- The core realizes the reading surface carrier in ball flag coordinates. -/
  carrier_eq :
    family.embed 0 '' family.core = ballFlagCoordinates '' (readingSurface b.chart.val F).carrier
  /-- Every protected core point is neither a branch nor height-critical at any time. -/
  protected_regular : ∀ s p, p ∈ family.core →
    b.chart.val (ballFlagEquiv.symm (family.embed s p)) ∈ closure (b.collars : Set X) →
    ¬ family.IsBranch s p ∧ ¬ family.IsHeightCritical s p

attribute [instance] StationaryProtectedReadingPackage.top
  StationaryProtectedReadingPackage.charts StationaryProtectedReadingPackage.smooth

/-- Every filling with product collars on `b` admits a
`StationaryProtectedReadingPackage` (F l.589–601). -/
theorem exists_stationaryProtectedReadingPackage (b : BallReadingContext S)
    {F : Filling H X o c₀} (product : b.HasProductCollars F) :
    Nonempty (StationaryProtectedReadingPackage b F) := by
  obtain ⟨M, top, charts, sm, B, hstat, hcar, hreg⟩ :=
    b.exists_protected_regular_reading product
  exact ⟨⟨M, top, charts, sm, B, hstat, hcar, hreg⟩⟩

/-- On a `StationaryProtectedReadingPackage`, no colliding spacetime configuration
in `closure (family.multiple k)` can land at a protected core point at any time
`s : ℝ` (combining `ProtectedSourceCollision` and `FlagAdaptedSource`, F l.589–601). -/
theorem StationaryProtectedReadingPackage.exclude_collision {b : BallReadingContext S}
    {F : Filling H X o c₀} (pkg : StationaryProtectedReadingPackage b F)
    {s : ℝ} {k : ℕ} {x : Fin k → pkg.Source} {i j : Fin k} (hne : i ≠ j) (heq : x i = x j)
    (hcore : x i ∈ pkg.family.core)
    (hfrozen : b.chart.val (ballFlagEquiv.symm (pkg.family.embed s (x i))) ∈
      closure (b.collars : Set X)) :
    (s, x) ∉ closure (pkg.family.multiple k) := fun hlim =>
  (pkg.protected_regular s (x i) hcore hfrozen).1
    (pkg.family.isBranch_of_mem_closure_multiple_of_collision hlim hne heq)

/-- Cross-leaf synthesis (`ProtectedSourceCollision` + `FrozenCrossing` +
`ExtraSheetCollision`): any transverse still pair of protected core sources on
a continued slice satisfying the filling's normal equation automatically admits
simultaneous local straightening coordinates `FrozenCrossingCoordinatesPackage`
whose fixed-time spatial slice induces an invertible `mapJet` derivative
(F l.587–601). -/
theorem exists_frozenCrossing_of_protected_pair [IsManifold 𝓘(ℝ, FlagSourcePlane) ∞ M]
    (b : BallReadingContext S) {F : Filling H X o c₀} (product : b.HasProductCollars F)
    (B : FlagFamily M) (s : ℝ)
    (carrier : B.embed s '' B.core = ballFlagCoordinates '' (readingSurface b.chart.val F).carrier)
    {x : Fin 2 → M} {y : FlagProjectionSpace}
    (hr : B.IsTransverseStillPair s x) (center : ∀ i, B.projection s (x i) = y)
    (hcore : ∀ i, x i ∈ B.core)
    (hzero : ∀ i, ∀ᶠ q in 𝓝 (x i),
      F.surface.f (b.chart.val (ballFlagEquiv.symm (B.embed s q))) = 0)
    (hfrozen : ∀ i, b.chart.val (ballFlagEquiv.symm (B.embed s (x i))) ∈
      closure (b.collars : Set X)) :
    ∃ pkg : FrozenCrossingCoordinatesPackage B s x y,
      ∀ j : SheetJet, j.1 = y → (fderiv ℝ (mapJet (pkg.spatialSlice s)) j).IsInvertible := by
  have hreg (i : Fin 2) :=
    b.regular_protected_source product B s carrier (hcore i) (hzero i) (hfrozen i)
  obtain ⟨pkg⟩ := exists_frozenCrossingCoordinatesPackage hr center
    (fun i => (hreg i).1) (fun i => (hreg i).2)
  exact ⟨pkg, fun j hj => pkg.isInvertible_mapJet_spatialSlice j hj⟩

/-- On a `StationaryProtectedReadingPackage`, any transverse still pair of
protected core sources at any outer time `s` canonically yields frozen-crossing
straightening coordinates (F l.587–601). -/
theorem StationaryProtectedReadingPackage.exists_frozenCrossing {b : BallReadingContext S}
    {F : Filling H X o c₀} (pkg : StationaryProtectedReadingPackage b F)
    {s : ℝ} {x : Fin 2 → pkg.Source} {y : FlagProjectionSpace}
    (hr : pkg.family.IsTransverseStillPair s x) (center : ∀ i, pkg.family.projection s (x i) = y)
    (hcore : ∀ i, x i ∈ pkg.family.core)
    (hfrozen : ∀ i, b.chart.val (ballFlagEquiv.symm (pkg.family.embed s (x i))) ∈
      closure (b.collars : Set X)) :
    Nonempty (FrozenCrossingCoordinatesPackage pkg.family s x y) :=
  exists_frozenCrossingCoordinatesPackage hr center
    (fun i => (pkg.protected_regular s (x i) (hcore i) (hfrozen i)).1)
    (fun i => (pkg.protected_regular s (x i) (hcore i) (hfrozen i)).2)

end ProtectedSourceAndCrossingBridge

section ExtraSheetCollisionTheory

/-- Functorial identity law for `ExtraSheetCollision.mapJet` (F l.587–601). -/
theorem mapJet_id (j : SheetJet) : mapJet id j = j := by
  simp [mapJet, fderiv_id]

/-- Functorial chain rule for `ExtraSheetCollision.mapJet`: composing two target
diffeomorphisms composes their first-jet actions (F l.587–601). -/
theorem mapJet_comp {φ ψ : FlagProjectionSpace → FlagProjectionSpace} {j : SheetJet}
    (hφ : DifferentiableAt ℝ φ j.1) (hψ : DifferentiableAt ℝ ψ (φ j.1)) :
    mapJet (ψ ∘ φ) j = mapJet ψ (mapJet φ j) := by
  simp only [mapJet, Function.comp_apply, fderiv_comp j.1 hψ hφ, ContinuousLinearMap.comp_apply]

/-- A continuous linear map `L` acts on `SheetJet` componentwise by `L` on
both the value and the two derivative columns (F l.587–601). -/
theorem mapJet_clm (L : FlagProjectionSpace →L[ℝ] FlagProjectionSpace) (j : SheetJet) :
    mapJet L j = (L j.1, L j.2.1, L j.2.2) := by
  simp [mapJet, L.fderiv]

/-- Any continuous linear equivalence `e` on `FlagProjectionSpace` induces an
invertible first-jet pushforward `mapJet e` everywhere (F l.587–601). -/
theorem isInvertible_mapJet_cle (e : FlagProjectionSpace ≃L[ℝ] FlagProjectionSpace)
    (j : SheetJet) : (fderiv ℝ (mapJet e) j).IsInvertible := by
  refine isInvertible_mapJet e.contDiff.contDiffAt ?_
  rw [e.fderiv]
  exact ⟨e, rfl⟩

/-- Preserving branch kernel directions under `mapJet`: for an invertible
target map `φ`, a slope vector `u` annihilates the spatial columns of `j` iff
it annihilates the spatial columns of `mapJet φ j` (F l.587–601). -/
theorem mapJet_branch_kernel_iff {φ : FlagProjectionSpace → FlagProjectionSpace} {j : SheetJet}
    (inv : (fderiv ℝ φ j.1).IsInvertible) (a b : ℝ) :
    a • (mapJet φ j).2.1 + b • (mapJet φ j).2.2 = 0 ↔ a • j.2.1 + b • j.2.2 = 0 := by
  have hlin : a • (mapJet φ j).2.1 + b • (mapJet φ j).2.2 =
      fderiv ℝ φ j.1 (a • j.2.1 + b • j.2.2) := by
    simp only [mapJet, map_add, map_smul]
  rw [hlin]
  exact ⟨fun h => inv.injective (h.trans (map_zero _).symm), fun h => by rw [h, map_zero]⟩

/-- Left-composing a linear map `L : FlagSourcePlane →L[ℝ] FlagProjectionSpace`
with an injective linear map preserves the branch-direction characterization
(F l.599–601). -/
theorem not_injective_comp_of_injective_iff {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (K : FlagProjectionSpace →L[ℝ] W) (hK : Injective K)
    (L : FlagSourcePlane →L[ℝ] FlagProjectionSpace) :
    ¬ Injective (K.comp L) ↔ ∃ t : ℝ, L (1, t) = 0 ∨ L (t, 1) = 0 := by
  rw [← not_injective_iff_direction_zero L]
  exact not_congr ⟨fun h => Injective.of_comp h, fun h => hK.comp h⟩

/-- Excluding any positive number of extra active sheets at an already isolated
event (F l.599–601). -/
theorem no_extra_active_at_isolated_event {E R : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup R] [NormedSpace ℝ R]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ R]
    (dim : Module.finrank ℝ E = Module.finrank ℝ R) {active : ℕ} (hact : 0 < active)
    (F : E × (Fin active → FlagSourcePlane) →
      R × (Fin active → FlagProjectionSpace) × (Fin 0 → ℝ)) (p)
    (regular : F p = 0 → Surjective (fderiv ℝ F p)) : F p ≠ 0 :=
  no_extra_at_isolated_event dim (by omega) F p regular

/-- Excluding any positive number of extra frozen regular sheets at an already
isolated event (F l.599–601). -/
theorem no_extra_frozen_at_isolated_event {E R : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup R] [NormedSpace ℝ R]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ R]
    (dim : Module.finrank ℝ E = Module.finrank ℝ R) {frozen : ℕ} (hfrz : 0 < frozen)
    (F : E × (Fin 0 → FlagSourcePlane) →
      R × (Fin 0 → FlagProjectionSpace) × (Fin frozen → ℝ)) (p)
    (regular : F p = 0 → Surjective (fderiv ℝ F p)) : F p ≠ 0 :=
  no_extra_at_isolated_event dim (by omega) F p regular

/-- Complete arithmetic codimension-excess table for the eleven canonical
unwanted extra-sheet collisions of Paper F l.599–601:
quintuple, quadruple+frozen, triple+2 frozen, two branches, branch+2 active,
branch+active+frozen, branch+2 frozen, height-critical triple,
height-critical double+frozen, branch+height-critical, and two height-critical
sheets at a single projected point. -/
theorem extra_sheet_codimension_excess_catalogue :
    (4 < (4 + 1 + 0) + 2 * (0 + 0)) ∧
    (4 < (3 + 1 + 1) + 2 * (0 + 0)) ∧
    (4 < (2 + 1 + 2) + 2 * (0 + 0)) ∧
    (4 < (1 + 1 + 0) + 2 * (2 + 0)) ∧
    (4 < (2 + 1 + 0) + 2 * (1 + 0)) ∧
    (4 < (1 + 1 + 1) + 2 * (1 + 0)) ∧
    (4 < (0 + 1 + 2) + 2 * (1 + 0)) ∧
    (4 < (2 + 1 + 0) + 2 * (0 + 1)) ∧
    (4 < (1 + 1 + 1) + 2 * (0 + 1)) ∧
    (4 < (1 + 1 + 0) + 2 * (1 + 1)) ∧
    (4 < (1 + 1 + 0) + 2 * (0 + 2)) := by
  omega

/-- Deterministic exclusion of a regular quintuple collision (F l.599–601). -/
theorem no_regular_quintuple
    (F : (ℝ × (Fin 5 → FlagSourcePlane) × (Fin 0 → ℝ)) → Normals 4 0 0 0) (p)
    (regular : F p = 0 → Surjective (fderiv ℝ F p)) : F p ≠ 0 :=
  no_zero_of_regular F p regular (by omega)

/-- Deterministic exclusion of a regular quadruple plus one frozen sheet
(F l.599–601). -/
theorem no_regular_quadruple_with_frozen
    (F : (ℝ × (Fin 4 → FlagSourcePlane) × (Fin 0 → ℝ)) → Normals 3 1 0 0) (p)
    (regular : F p = 0 → Surjective (fderiv ℝ F p)) : F p ≠ 0 :=
  no_zero_of_regular F p regular (by omega)

/-- Deterministic exclusion of a regular triple plus two frozen sheets
(F l.599–601). -/
theorem no_regular_triple_with_two_frozen
    (F : (ℝ × (Fin 3 → FlagSourcePlane) × (Fin 0 → ℝ)) → Normals 2 2 0 0) (p)
    (regular : F p = 0 → Surjective (fderiv ℝ F p)) : F p ≠ 0 :=
  no_zero_of_regular F p regular (by omega)

/-- Deterministic exclusion of two regular branch clusters meeting at one
projected point (F l.599–601). -/
theorem no_regular_two_branches
    (F : (ℝ × (Fin 2 → FlagSourcePlane) × (Fin 2 → ℝ)) → Normals 1 0 2 0) (p)
    (regular : F p = 0 → Surjective (fderiv ℝ F p)) : F p ≠ 0 :=
  no_zero_of_regular F p regular (by omega)

/-- Deterministic exclusion of a regular branch colliding with two additional
active sheets (F l.599–601). -/
theorem no_regular_branch_with_two_sheets
    (F : (ℝ × (Fin 3 → FlagSourcePlane) × (Fin 1 → ℝ)) → Normals 2 0 1 0) (p)
    (regular : F p = 0 → Surjective (fderiv ℝ F p)) : F p ≠ 0 :=
  no_zero_of_regular F p regular (by omega)

/-- Deterministic exclusion of a regular branch colliding with one active and
one frozen sheet (F l.599–601). -/
theorem no_regular_branch_with_active_and_frozen
    (F : (ℝ × (Fin 2 → FlagSourcePlane) × (Fin 1 → ℝ)) → Normals 1 1 1 0) (p)
    (regular : F p = 0 → Surjective (fderiv ℝ F p)) : F p ≠ 0 :=
  no_zero_of_regular F p regular (by omega)

/-- Deterministic exclusion of a regular branch colliding with a frozen
transverse crossing (F l.599–601). -/
theorem no_regular_branch_with_two_frozen
    (F : (ℝ × (Fin 1 → FlagSourcePlane) × (Fin 1 → ℝ)) → Normals 0 2 1 0) (p)
    (regular : F p = 0 → Surjective (fderiv ℝ F p)) : F p ≠ 0 :=
  no_zero_of_regular F p regular (by omega)

/-- Deterministic exclusion of a regular height-critical triple (F l.599–601). -/
theorem no_regular_height_critical_triple
    (F : (ℝ × (Fin 3 → FlagSourcePlane) × (Fin 0 → ℝ)) → Normals 2 0 0 1) (p)
    (regular : F p = 0 → Surjective (fderiv ℝ F p)) : F p ≠ 0 :=
  no_zero_of_regular F p regular (by omega)

/-- Deterministic exclusion of a regular height-critical double meeting a
frozen sheet (F l.599–601). -/
theorem no_regular_height_critical_double_with_frozen
    (F : (ℝ × (Fin 2 → FlagSourcePlane) × (Fin 0 → ℝ)) → Normals 1 1 0 1) (p)
    (regular : F p = 0 → Surjective (fderiv ℝ F p)) : F p ≠ 0 :=
  no_zero_of_regular F p regular (by omega)

/-- Deterministic exclusion of a regular branch colliding with a height-critical
sheet at a single projected point (F l.599–601). -/
theorem no_regular_branch_with_height_critical
    (F : (ℝ × (Fin 2 → FlagSourcePlane) × (Fin 1 → ℝ)) → Normals 1 0 1 1) (p)
    (regular : F p = 0 → Surjective (fderiv ℝ F p)) : F p ≠ 0 :=
  no_zero_of_regular F p regular (by omega)

/-- Deterministic exclusion of two regular height-critical sheets meeting at a
single projected point (F l.599–601). -/
theorem no_regular_two_height_critical
    (F : (ℝ × (Fin 2 → FlagSourcePlane) × (Fin 0 → ℝ)) → Normals 1 0 0 2) (p)
    (regular : F p = 0 → Surjective (fderiv ℝ F p)) : F p ≠ 0 :=
  no_zero_of_regular F p regular (by omega)

/-- Full-measure avoidance of a branch colliding with a frozen transverse
crossing (`k = 0, f = 2, b = 1, h = 0`) using the surjective frozen normal pair
(F l.587–601). -/
theorem ae_avoid_branch_on_frozen_crossing {P : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    [MeasurableSpace P] [BorelSpace P]
    {frozen : FlagProjectionSpace →L[ℝ] (Fin 2 → ℝ)} (hf : Surjective frozen)
    (mark : (Fin 1 ⊕ Fin 0) ↪ Fin 1) (swap : Fin 1 → Bool)
    (jet : (ℝ × (Fin 1 → FlagSourcePlane) × (Fin 1 → ℝ)) × P → Fin 1 → SheetJet)
    (U : Set ((ℝ × (Fin 1 → FlagSourcePlane) × (Fin 1 → ℝ)) × P))
    (smooth : ∀ z ∈ U, ContDiffAt ℝ ∞ jet z)
    (rank : ∀ z ∈ U, Surjective (fderiv ℝ (fun a => jet (z.1, a)) z.2)) :
    ∀ᵐ a : P ∂Measure.addHaar, ∀ q, (q, a) ∈ U →
      rows frozen mark swap q.2.2 (jet (q, a)) ≠ 0 :=
  ae_avoid_extra_sheets hf mark swap jet U smooth rank (by omega)

/-- Full-measure avoidance of a height-critical triple (`k = 2, f = 0, b = 0, h = 1`)
on a chart with full active first-jet rank (F l.587–601). -/
theorem ae_avoid_height_critical_triple {P : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    [MeasurableSpace P] [BorelSpace P]
    {frozen : FlagProjectionSpace →L[ℝ] (Fin 0 → ℝ)} (hf : Surjective frozen)
    (mark : (Fin 0 ⊕ Fin 1) ↪ Fin 3) (swap : Fin 0 → Bool)
    (jet : (ℝ × (Fin 3 → FlagSourcePlane) × (Fin 0 → ℝ)) × P → Fin 3 → SheetJet)
    (U : Set ((ℝ × (Fin 3 → FlagSourcePlane) × (Fin 0 → ℝ)) × P))
    (smooth : ∀ z ∈ U, ContDiffAt ℝ ∞ jet z)
    (rank : ∀ z ∈ U, Surjective (fderiv ℝ (fun a => jet (z.1, a)) z.2)) :
    ∀ᵐ a : P ∂Measure.addHaar, ∀ q, (q, a) ∈ U →
      rows frozen mark swap q.2.2 (jet (q, a)) ≠ 0 :=
  ae_avoid_extra_sheets hf mark swap jet U smooth rank (by omega)

end ExtraSheetCollisionTheory

end ProtectedFrozenExtraSheet

/-! ### Section 4: Scalar Cerf, Value Crossings, Relative Value Paths & Polygon Projections -/

section CerfCrossingsPolygons

section ScalarCerfTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Membership characterization of `degenerateHeightTimes f K` (F l.587–601). -/
theorem mem_degenerateHeightTimes_iff {f : ℝ → E → ℝ} {K : Set (ℝ × E)} {t : ℝ} :
    t ∈ degenerateHeightTimes f K ↔
      ∃ x : E, (t, x) ∈ K ∧ fderiv ℝ (f t) x = 0 ∧ ¬ IsNondegenerateCriticalPoint (f t) x := by
  constructor
  · rintro ⟨⟨s, x⟩, ⟨hmem, hc, hnd⟩, rfl⟩
    exact ⟨x, hmem, hc, hnd⟩
  · rintro ⟨x, hmem, hc, hnd⟩
    exact ⟨(t, x), ⟨hmem, hc, hnd⟩, rfl⟩

/-- `degenerateHeightTimes f` is monotone in the region `K` (F l.587–601). -/
theorem degenerateHeightTimes_mono {f : ℝ → E → ℝ} {K₁ K₂ : Set (ℝ × E)} (hK : K₁ ⊆ K₂) :
    degenerateHeightTimes f K₁ ⊆ degenerateHeightTimes f K₂ := by
  rintro t ⟨⟨s, x⟩, ⟨hmem, hc, hnd⟩, rfl⟩
  exact ⟨(s, x), ⟨hK hmem, hc, hnd⟩, rfl⟩

/-- `degenerateHeightTimes f` distributes over unions of regions (F l.587–601). -/
theorem degenerateHeightTimes_union {f : ℝ → E → ℝ} (K₁ K₂ : Set (ℝ × E)) :
    degenerateHeightTimes f (K₁ ∪ K₂) =
      degenerateHeightTimes f K₁ ∪ degenerateHeightTimes f K₂ := by
  ext t
  simp only [mem_union, mem_degenerateHeightTimes_iff]
  constructor
  · rintro ⟨x, h1 | h2, hc, hnd⟩
    · exact Or.inl ⟨x, h1, hc, hnd⟩
    · exact Or.inr ⟨x, h2, hc, hnd⟩
  · rintro (⟨x, h1, hc, hnd⟩ | ⟨x, h2, hc, hnd⟩)
    · exact ⟨x, Or.inl h1, hc, hnd⟩
    · exact ⟨x, Or.inr h2, hc, hnd⟩

/-- `degenerateHeightTimes f` on the empty region is empty (F l.587–601). -/
theorem degenerateHeightTimes_empty (f : ℝ → E → ℝ) :
    degenerateHeightTimes f ∅ = ∅ := by
  ext t
  simp [degenerateHeightTimes]

/-- Every degenerate height time lies in the parameter projection `Prod.fst '' K`
(F l.587–601). -/
theorem degenerateHeightTimes_subset_fst (f : ℝ → E → ℝ) (K : Set (ℝ × E)) :
    degenerateHeightTimes f K ⊆ Prod.fst '' K :=
  image_mono fun _ h => h.1

/-- Under `HasBirthDeathCriticalPointsOn` on a compact `C^3` region, the set of
degenerate height times is countable (F l.587–601). -/
theorem countable_degenerateHeightTimes [FiniteDimensional ℝ E]
    {f : ℝ → E → ℝ} {K : Set (ℝ × E)}
    (h : HasBirthDeathCriticalPointsOn f K) (hK : IsCompact K)
    (hf : ∀ z ∈ K, ContDiffAt ℝ 3 (Function.uncurry f) z) :
    (degenerateHeightTimes f K).Countable :=
  (finite_degenerateHeightTimes h hK hf).countable

/-- At a birth–death degeneracy, the cubic derivative along the kernel
generator is nonzero and the parameter unfolding derivative along the same
generator is nonzero (F l.587–601). -/
theorem exists_birthDeathDirection_split [FiniteDimensional ℝ E]
    {f : ℝ → E → ℝ} {K : Set (ℝ × E)} (h : HasBirthDeathCriticalPointsOn f K)
    {t : ℝ} {x : E} (hz : (t, x) ∈ K) (hf : ContDiffAt ℝ 3 (Function.uncurry f) (t, x))
    (hc : fderiv ℝ (f t) x = 0) (hnd : ¬ IsNondegenerateCriticalPoint (f t) x) :
    ∃ v : E, v ≠ 0 ∧ (fderiv ℝ (fderiv ℝ (f t)) x).ker = ℝ ∙ v ∧
      fderiv ℝ (fderiv ℝ (fderiv ℝ (f t))) x v v v ≠ 0 ∧
      deriv (fun s => fderiv ℝ (f s) x) t v ≠ 0 := by
  obtain ⟨v, hv0, hker, hprod⟩ := exists_birthDeathDirection h hz hf hc hnd
  exact ⟨v, hv0, hker, left_ne_zero_of_mul hprod, right_ne_zero_of_mul hprod⟩

/-- At a birth–death degeneracy, the kernel of the spatial Hessian is strictly
one-dimensional (`finrank ℝ ker = 1`, F l.587–601). -/
theorem finrank_ker_hessian_eq_one_of_birthDeath [FiniteDimensional ℝ E]
    {f : ℝ → E → ℝ} {K : Set (ℝ × E)} (h : HasBirthDeathCriticalPointsOn f K)
    {t : ℝ} {x : E} (hz : (t, x) ∈ K) (hf : ContDiffAt ℝ 3 (Function.uncurry f) (t, x))
    (hc : fderiv ℝ (f t) x = 0) (hnd : ¬ IsNondegenerateCriticalPoint (f t) x) :
    Module.finrank ℝ (fderiv ℝ (fderiv ℝ (f t)) x).ker = 1 := by
  obtain ⟨v, hv0, hker, _⟩ := exists_birthDeathDirection h hz hf hc hnd
  rw [show (fderiv ℝ (fderiv ℝ (f t)) x).ker = (ℝ ∙ v) from hker]
  exact finrank_span_singleton hv0

/-- Packaged relative scalar Cerf cubic perturbation fixing the exterior of
`(a', b')` and producing finite `degenerateHeightTimes` on `K` (F l.587–601). -/
structure RelativeScalarCerfPackage [FiniteDimensional ℝ E] (f : ℝ → E → ℝ)
    (K : Set (ℝ × E)) (a b a' b' ε : ℝ) where
  /-- Smooth parameter cutoff supported in `(a', b')` and equal to `1` on `[a, b]`. -/
  cutoff : ℝ → ℝ
  /-- Cubic perturbation coefficients. -/
  coeff : CubicCoefficients E
  /-- Smoothness of `cutoff`. -/
  smooth_cutoff : ContDiff ℝ ∞ cutoff
  /-- `cutoff` takes values in `[0, 1]`. -/
  range_cutoff : range cutoff ⊆ Icc 0 1
  /-- `cutoff` vanishes outside `(a', b')`. -/
  cutoff_zero : EqOn cutoff 0 (Ioo a' b')ᶜ
  /-- `cutoff` equals `1` on `[a, b]`. -/
  cutoff_one : EqOn cutoff 1 (Icc a b)
  /-- Smallness of the cubic coefficients. -/
  norm_coeff_lt : ‖coeff‖ < ε
  /-- Perturbed family agrees identically with `f` outside `(a', b')`. -/
  fixed_outside : ∀ t ∉ Ioo a' b', (fun y => f t y - cutoff t * cubicPerturbation coeff y) = f t
  /-- Birth–death admissibility holds throughout `K`. -/
  birthDeath : HasBirthDeathCriticalPointsOn
    (fun t y => f t y - cutoff t * cubicPerturbation coeff y) K
  /-- Only finitely many degenerate critical times occur in `K`. -/
  finite_degenerate :
    (degenerateHeightTimes (fun t y => f t y - cutoff t * cubicPerturbation coeff y) K).Finite

/-- The perturbed scalar family carried by a `RelativeScalarCerfPackage`
(F l.587–601). -/
def RelativeScalarCerfPackage.perturbed [FiniteDimensional ℝ E] {f : ℝ → E → ℝ}
    {K : Set (ℝ × E)} {a b a' b' ε : ℝ}
    (pkg : RelativeScalarCerfPackage f K a b a' b' ε) (t : ℝ) (y : E) : ℝ :=
  f t y - pkg.cutoff t * cubicPerturbation pkg.coeff y

/-- Construct a `RelativeScalarCerfPackage` from `exists_relativeScalarCerf`
(F l.587–601). -/
theorem exists_relativeScalarCerfPackage [FiniteDimensional ℝ E] {f : ℝ → E → ℝ}
    {K : Set (ℝ × E)} (hK : IsCompact K)
    (hf : ∀ z ∈ K, ContDiffAt ℝ 4 (Function.uncurry f) z)
    {a b a' b' ε : ℝ} (ha : a' < a) (hb : b < b') (hε : 0 < ε)
    (h : HasBirthDeathCriticalPointsOn f (K ∩ {z | z.1 ∉ Ioo a b})) :
    Nonempty (RelativeScalarCerfPackage f K a b a' b' ε) := by
  obtain ⟨χ, p, hχ, hχI, hχ0, hχ1, hp, hfix, hbd, hfin⟩ :=
    exists_relativeScalarCerf hK hf ha hb hε h
  exact ⟨⟨χ, p, hχ, hχI, hχ0, hχ1, hp, hfix, hbd, hfin⟩⟩

/-- Away from the finite degenerate-time set of a `RelativeScalarCerfPackage`,
every critical point of `pkg.perturbed t` in `K` is nondegenerate (F l.587–601). -/
theorem RelativeScalarCerfPackage.nondegenerate_away [FiniteDimensional ℝ E]
    {f : ℝ → E → ℝ} {K : Set (ℝ × E)} {a b a' b' ε : ℝ}
    (pkg : RelativeScalarCerfPackage f K a b a' b' ε) {t : ℝ} {x : E}
    (ht : t ∉ degenerateHeightTimes pkg.perturbed K) (hx : (t, x) ∈ K)
    (hc : fderiv ℝ (pkg.perturbed t) x = 0) :
    IsNondegenerateCriticalPoint (pkg.perturbed t) x :=
  nondegenerate_of_not_mem_degenerateHeightTimes ht hx hc

end ScalarCerfTheory

section ValueCrossingsTheory

/-- Construct a `ValuePair n` from any two distinct indices `i ≠ j` by ordering
them increasingly (F l.599–601). -/
def mkValuePair {n : ℕ} {i j : Fin n} (hij : i ≠ j) : ValuePair n :=
  if h : i < j then ⟨(i, j), h⟩ else ⟨(j, i), lt_of_le_of_ne (not_lt.mp h) hij.symm⟩

/-- Both indices of a `ValuePair` are distinct (F l.599–601). -/
theorem valuePair_ne {n : ℕ} (p : ValuePair n) : p.val.1 ≠ p.val.2 :=
  ne_of_lt p.property

/-- Kernel characterization of `ValuePair.offset` (F l.599–601). -/
theorem valuePair_offset_eq_zero_iff {n : ℕ} (p : ValuePair n) (a : Fin n → ℝ) :
    p.offset a = 0 ↔ a p.val.1 = a p.val.2 := by
  simp [ValuePair.offset_apply, sub_eq_zero, eq_comm]

/-- At any crossing of two paths in a `SimpleValueCrossings` family, the
derivative of their difference is nonzero (F l.587–601). -/
theorem SimpleValueCrossings.deriv_sub_ne_zero {n : ℕ} {v : Fin n → ℝ → ℝ}
    (h : SimpleValueCrossings v) (p : ValuePair n) {t : ℝ}
    (heq : v p.val.1 t = v p.val.2 t) :
    deriv (fun s => v p.val.1 s - v p.val.2 s) t ≠ 0 := by
  intro h0
  obtain ⟨u, hu⟩ := h.regular p t heq 1
  rw [← toSpanSingleton_deriv, h0] at hu
  simp at hu

/-- At any crossing of two differentiable paths in a `SimpleValueCrossings`
family, their individual velocities are strictly distinct (F l.587–601). -/
theorem SimpleValueCrossings.deriv_ne_of_eq {n : ℕ} {v : Fin n → ℝ → ℝ}
    (h : SimpleValueCrossings v) (hv : ∀ i, Differentiable ℝ (v i))
    {i j : Fin n} (hij : i ≠ j) {t : ℝ} (heq : v i t = v j t) :
    deriv (v i) t ≠ deriv (v j) t := by
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · have hne := SimpleValueCrossings.deriv_sub_ne_zero h ⟨(i, j), hlt⟩ heq
    intro hd
    apply hne
    rw [deriv_fun_sub (hv i t) (hv j t), hd, sub_self]
  · have hne := SimpleValueCrossings.deriv_sub_ne_zero h ⟨(j, i), hgt⟩ heq.symm
    intro hd
    apply hne
    rw [deriv_fun_sub (hv j t) (hv i t), hd, sub_self]

/-- A `SimpleValueCrossings` family cannot have three pairwise distinct branches
coinciding at a single parameter value `t` (F l.587–601). -/
theorem SimpleValueCrossings.no_triple_coincidence {n : ℕ} {v : Fin n → ℝ → ℝ}
    (h : SimpleValueCrossings v) {i j k : Fin n}
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) {t : ℝ}
    (e1 : v i t = v j t) (e2 : v j t = v k t) : False := by
  let p : ValuePair n := mkValuePair hij
  let q : ValuePair n := mkValuePair hjk
  have hp : v p.val.1 t = v p.val.2 t := by
    dsimp only [p, mkValuePair]
    split_ifs <;> [exact e1; exact e1.symm]
  have hq : v q.val.1 t = v q.val.2 t := by
    dsimp only [q, mkValuePair]
    split_ifs <;> [exact e2; exact e2.symm]
  have hpq : p = q := h.unique p q t hp hq
  dsimp only [p, q, mkValuePair] at hpq
  split_ifs at hpq with h1 h2 h2
  · simp only [Subtype.mk.injEq, Prod.mk.injEq] at hpq
    exact hij hpq.1
  · simp only [Subtype.mk.injEq, Prod.mk.injEq] at hpq
    exact hik hpq.1
  · simp only [Subtype.mk.injEq, Prod.mk.injEq] at hpq
    exact hik hpq.2
  · simp only [Subtype.mk.injEq, Prod.mk.injEq] at hpq
    exact hjk hpq.1

/-- A `SimpleValueCrossings` family cannot have two distinct unordered pairs
crossing at the same parameter value `t` (F l.587–601). -/
theorem SimpleValueCrossings.no_simultaneous_distinct_pairs {n : ℕ} {v : Fin n → ℝ → ℝ}
    (h : SimpleValueCrossings v) {p q : ValuePair n} (hpq : p ≠ q) {t : ℝ}
    (hp : v p.val.1 t = v p.val.2 t) : v q.val.1 t ≠ v q.val.2 t :=
  fun hq => hpq (h.unique p q t hp hq)

/-- Shifting all branches by a common scalar function `g : ℝ → ℝ` preserves
`SimpleValueCrossings` (F l.587–601). -/
theorem SimpleValueCrossings.add_common {n : ℕ} {v : Fin n → ℝ → ℝ}
    (h : SimpleValueCrossings v) (g : ℝ → ℝ) :
    SimpleValueCrossings (fun i t => v i t + g t) where
  regular p t heq := by
    have hdiff : (fun s => v p.val.1 s + g s - (v p.val.2 s + g s)) =
        fun s => v p.val.1 s - v p.val.2 s := funext fun s => by ring
    rw [hdiff]
    exact h.regular p t (add_right_cancel heq)
  unique p q t hp hq := h.unique p q t (add_right_cancel hp) (add_right_cancel hq)

/-- Scaling all branches by a nonzero scalar `c ≠ 0` preserves
`SimpleValueCrossings` (F l.587–601). -/
theorem SimpleValueCrossings.smul_ne_zero {n : ℕ} {v : Fin n → ℝ → ℝ}
    (h : SimpleValueCrossings v) (hv : ∀ i, Differentiable ℝ (v i))
    {c : ℝ} (hc : c ≠ 0) :
    SimpleValueCrossings (fun i t => c * v i t) where
  regular p t heq := by
    have hsub : (fun s => c * v p.val.1 s - c * v p.val.2 s) =
        fun s => c • (v p.val.1 s - v p.val.2 s) := funext fun s => by simp [mul_sub]
    have hdiff : DifferentiableAt ℝ (fun s => v p.val.1 s - v p.val.2 s) t :=
      (hv p.val.1 t).sub (hv p.val.2 t)
    rw [hsub, fderiv_fun_const_smul hdiff]
    intro y
    obtain ⟨u, hu⟩ := h.regular p t (mul_left_cancel₀ hc heq) (y / c)
    exact ⟨u, by simp [hu, mul_div_cancel₀ _ hc]⟩
  unique p q t hp hq :=
    h.unique p q t (mul_left_cancel₀ hc hp) (mul_left_cancel₀ hc hq)

/-- Restricting a `SimpleValueCrossings` family along an order-preserving
embedding `emb : Fin m ↪o Fin n` preserves `SimpleValueCrossings` (F l.587–601). -/
theorem SimpleValueCrossings.restrict_orderEmb {m n : ℕ} {v : Fin n → ℝ → ℝ}
    (h : SimpleValueCrossings v) (emb : Fin m ↪o Fin n) :
    SimpleValueCrossings (fun i => v (emb i)) where
  regular p t heq := h.regular ⟨(emb p.val.1, emb p.val.2), emb.lt_iff_lt.mpr p.property⟩ t heq
  unique p q t hp hq := by
    have he := h.unique ⟨(emb p.val.1, emb p.val.2), emb.lt_iff_lt.mpr p.property⟩
      ⟨(emb q.val.1, emb q.val.2), emb.lt_iff_lt.mpr q.property⟩ t hp hq
    exact Subtype.ext (Prod.ext (emb.injective (congrArg (fun r => r.val.1) he))
      (emb.injective (congrArg (fun r => r.val.2) he)))

/-- Membership characterization of `valueCrossingTimes v K` (F l.599–601). -/
theorem mem_valueCrossingTimes_iff {n : ℕ} {v : Fin n → ℝ → ℝ} {K : Set ℝ} {t : ℝ} :
    t ∈ valueCrossingTimes v K ↔ t ∈ K ∧ ∃ i j : Fin n, i ≠ j ∧ v i t = v j t := by
  simp only [valueCrossingTimes, mem_iUnion, mem_ofPred_eq]
  constructor
  · rintro ⟨p, htK, heq⟩
    exact ⟨htK, p.val.1, p.val.2, ne_of_lt p.property, heq⟩
  · rintro ⟨htK, i, j, hij, heq⟩
    refine ⟨mkValuePair hij, htK, ?_⟩
    dsimp only [mkValuePair]
    split_ifs <;> [exact heq; exact heq.symm]

/-- `valueCrossingTimes v` is monotone in the parameter set `K` (F l.599–601). -/
theorem valueCrossingTimes_mono {n : ℕ} {v : Fin n → ℝ → ℝ} {K₁ K₂ : Set ℝ} (hK : K₁ ⊆ K₂) :
    valueCrossingTimes v K₁ ⊆ valueCrossingTimes v K₂ :=
  iUnion_mono fun _ _ hx => ⟨hK hx.1, hx.2⟩

/-- `valueCrossingTimes v` distributes over unions (F l.599–601). -/
theorem valueCrossingTimes_union {n : ℕ} {v : Fin n → ℝ → ℝ} (K₁ K₂ : Set ℝ) :
    valueCrossingTimes v (K₁ ∪ K₂) = valueCrossingTimes v K₁ ∪ valueCrossingTimes v K₂ := by
  ext t
  simp only [mem_union, mem_valueCrossingTimes_iff]
  constructor
  · rintro ⟨h1 | h2, hex⟩
    · exact Or.inl ⟨h1, hex⟩
    · exact Or.inr ⟨h2, hex⟩
  · rintro (⟨h1, hex⟩ | ⟨h2, hex⟩)
    · exact ⟨Or.inl h1, hex⟩
    · exact ⟨Or.inr h2, hex⟩

/-- `valueCrossingTimes v` on the empty set is empty (F l.599–601). -/
theorem valueCrossingTimes_empty {n : ℕ} (v : Fin n → ℝ → ℝ) :
    valueCrossingTimes v ∅ = ∅ := by
  ext t
  simp [mem_valueCrossingTimes_iff]

/-- Away from `valueCrossingTimes v K`, all branch values at `t ∈ K` are
pairwise distinct (F l.599–601). -/
theorem pairwise_distinct_of_not_mem_valueCrossingTimes {n : ℕ} {v : Fin n → ℝ → ℝ}
    {K : Set ℝ} {t : ℝ} (htK : t ∈ K) (hnot : t ∉ valueCrossingTimes v K)
    {i j : Fin n} (hij : i ≠ j) : v i t ≠ v j t :=
  fun heq => hnot (mem_valueCrossingTimes_iff.mpr ⟨htK, i, j, hij, heq⟩)

/-- Shifting all branches by a common function `g` leaves `valueCrossingTimes`
unchanged (F l.599–601). -/
theorem valueCrossingTimes_add_common {n : ℕ} (v : Fin n → ℝ → ℝ) (g : ℝ → ℝ) (K : Set ℝ) :
    valueCrossingTimes (fun i t => v i t + g t) K = valueCrossingTimes v K := by
  ext t
  simp only [mem_valueCrossingTimes_iff, add_left_inj]

/-- Packaged relative value paths from `exists_relativeValuePaths` (F l.587–601). -/
structure RelativeValuePathsPackage {n : ℕ} (v : Fin n → ℝ → ℝ) (C K T : Set ℝ) (ε : ℝ) where
  /-- Perturbed value branches. -/
  paths : Fin n → ℝ → ℝ
  /-- Every perturbed branch is differentiable. -/
  differentiable : ∀ i, Differentiable ℝ (paths i)
  /-- Exact agreement with `v` on the closed protected set `C`. -/
  eqOn_protected : ∀ i, EqOn (paths i) (v i) C
  /-- Uniform `C^0` error strictly less than `ε`. -/
  uniform_lt : ∀ i t, ‖paths i t - v i t‖ < ε
  /-- Transverse, nonsimultaneous pairwise crossings everywhere. -/
  simple : SimpleValueCrossings paths
  /-- Only finitely many crossing times on `K`. -/
  finite_crossings : (valueCrossingTimes paths K).Finite
  /-- All crossing times on `K` are disjoint from the forbidden countable set `T`. -/
  disjoint_forbidden : Disjoint (valueCrossingTimes paths K) T

/-- Construct a `RelativeValuePathsPackage` from `exists_relativeValuePaths`
(F l.587–601). -/
theorem exists_relativeValuePathsPackage {n : ℕ} {v : Fin n → ℝ → ℝ}
    (hv : ∀ i, Differentiable ℝ (v i)) {C : Set ℝ} (hC : IsClosed C)
    (hfixed : ∀ (p : ValuePair n) (t : ℝ), t ∈ C → v p.val.1 t ≠ v p.val.2 t)
    {K T : Set ℝ} (hK : IsCompact K) (hT : T.Countable) {ε : ℝ} (hε : 0 < ε) :
    Nonempty (RelativeValuePathsPackage v C K T ε) := by
  obtain ⟨w, hwd, hweq, hwlt, hwsimp, hwfin, hwdisj⟩ :=
    exists_relativeValuePaths hv hC hfixed hK hT hε
  exact ⟨⟨w, hwd, hweq, hwlt, hwsimp, hwfin, hwdisj⟩⟩

/-- Cross-leaf unification (`ScalarCerf` + `ValueCrossings` +
`RelativeValueCrossings`): packaged relative scalar Cerf family together with
perturbed relative value paths whose crossing times on `K_t` are strictly
disjoint from all birth–death degenerate times in `K` (F l.587–601). -/
structure CerfAndDisjointValueCrossingsPackage {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {n : ℕ} (f : ℝ → E → ℝ) (K : Set (ℝ × E)) (a b a' b' ε₁ : ℝ)
    (v : Fin n → ℝ → ℝ) (C K_t : Set ℝ) (ε₂ : ℝ) where
  /-- Relative scalar Cerf perturbation package. -/
  cerf : RelativeScalarCerfPackage f K a b a' b' ε₁
  /-- Relative value paths avoiding `degenerateHeightTimes cerf.perturbed K`. -/
  crossings : RelativeValuePathsPackage v C K_t (degenerateHeightTimes cerf.perturbed K) ε₂

/-- Direct cross-leaf existence theorem uniting `ScalarCerf` and
`RelativeValueCrossings`: simultaneously produces a compactly supported relative
Cerf perturbation with finite birth–death times and nearby relative value paths
fixing `C` whose simple crossings on `K_t` completely avoid all birth–death
times (F l.587–601). -/
theorem exists_cerfAndDisjointValueCrossingsPackage {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {n : ℕ} {f : ℝ → E → ℝ} {K : Set (ℝ × E)} (hK : IsCompact K)
    (hf : ∀ z ∈ K, ContDiffAt ℝ 4 (Function.uncurry f) z)
    {a b a' b' ε₁ : ℝ} (ha : a' < a) (hb : b < b') (hε₁ : 0 < ε₁)
    (hbd : HasBirthDeathCriticalPointsOn f (K ∩ {z | z.1 ∉ Ioo a b}))
    {v : Fin n → ℝ → ℝ} (hv : ∀ i, Differentiable ℝ (v i))
    {C : Set ℝ} (hC : IsClosed C)
    (hfixed : ∀ (p : ValuePair n) (t : ℝ), t ∈ C → v p.val.1 t ≠ v p.val.2 t)
    {K_t : Set ℝ} (hKt : IsCompact K_t) {ε₂ : ℝ} (hε₂ : 0 < ε₂) :
    Nonempty (CerfAndDisjointValueCrossingsPackage f K a b a' b' ε₁ v C K_t ε₂) := by
  obtain ⟨cerf⟩ := exists_relativeScalarCerfPackage hK hf ha hb hε₁ hbd
  obtain ⟨crossings⟩ := exists_relativeValuePathsPackage hv hC hfixed hKt
    cerf.finite_degenerate.countable hε₂
  exact ⟨⟨cerf, crossings⟩⟩

/-- Combined finiteness and generic-slice regularity for a
`CerfAndDisjointValueCrossingsPackage`: the combined exceptional set
`degenerateHeightTimes ∪ valueCrossingTimes` is finite, and at every parameter
`t ∈ K_t` outside it, every critical point in `K` is nondegenerate AND all
perturbed branch values are pairwise distinct (F l.587–601). -/
theorem CerfAndDisjointValueCrossingsPackage.combined_regular_slices {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {n : ℕ} {f : ℝ → E → ℝ} {K : Set (ℝ × E)} {a b a' b' ε₁ : ℝ}
    {v : Fin n → ℝ → ℝ} {C K_t : Set ℝ} {ε₂ : ℝ}
    (pkg : CerfAndDisjointValueCrossingsPackage f K a b a' b' ε₁ v C K_t ε₂) :
    let exc := degenerateHeightTimes pkg.cerf.perturbed K ∪
      valueCrossingTimes pkg.crossings.paths K_t
    exc.Finite ∧
    ∀ t ∈ K_t, t ∉ exc →
      (∀ x, (t, x) ∈ K → fderiv ℝ (pkg.cerf.perturbed t) x = 0 →
        IsNondegenerateCriticalPoint (pkg.cerf.perturbed t) x) ∧
      (∀ i j : Fin n, i ≠ j → pkg.crossings.paths i t ≠ pkg.crossings.paths j t) := by
  refine ⟨pkg.cerf.finite_degenerate.union pkg.crossings.finite_crossings,
    fun t htK hnot => ⟨fun x hx hc => ?_, fun i j hij => ?_⟩⟩
  · exact pkg.cerf.nondegenerate_away (fun h => hnot (Or.inl h)) hx hc
  · exact pairwise_distinct_of_not_mem_valueCrossingTimes htK (fun h => hnot (Or.inr h)) hij

end ValueCrossingsTheory

section PolygonProjectionTheory

section AlgebraicPolygon

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Membership characterization of `PolygonFamily.support` (F l.582–586). -/
theorem mem_polygonFamily_support_iff (L : PolygonFamily V) {x : V} :
    x ∈ L.support ↔ ∃ i : Fin L.count, x ∈ (L.component i).boundary ℝ := by
  simp [PolygonFamily.support]

/-- Each component boundary lies in the family support (F l.582–586). -/
theorem component_boundary_subset_support (L : PolygonFamily V) (i : Fin L.count) :
    (L.component i).boundary ℝ ⊆ L.support :=
  subset_iUnion (fun j => (L.component j).boundary ℝ) i

/-- Every double point of a `PolygonFamily` belongs to its support (F l.582–586). -/
theorem doublePoints_subset_support {Q : Type*} (L : PolygonFamily V) (π : V → Q) :
    L.doublePoints π ⊆ L.support :=
  fun _ h => h.1

omit [AddCommGroup V] [Module ℝ V] in
/-- Reindex a polygon along a length equality `n = m` without changing its
vertices or boundary (F l.582–586). -/
def castPolygon {n m : ℕ} (h : n = m) (P : Polygon V n) : Polygon V m :=
  ⟨fun i => P (Fin.cast h.symm i)⟩

/-- Reindexing a polygon preserves its boundary set verbatim (F l.582–586). -/
theorem castPolygon_boundary {n m : ℕ} (h : n = m) (P : Polygon V n) :
    (castPolygon h P).boundary ℝ = P.boundary ℝ := by
  subst h
  rfl

omit [AddCommGroup V] [Module ℝ V] in
/-- Evaluating a reindexed polygon at `Fin.cast h j` recovers `P j` (F l.582–586). -/
theorem castPolygon_apply {n m : ℕ} (h : n = m) (P : Polygon V n) (j : Fin n) :
    castPolygon h P (Fin.cast h j) = P j := by
  subst h
  rfl

/-- Disjoint-union (concatenation) of two `PolygonFamily` objects into a single
multi-component `PolygonFamily` (F l.582–586). -/
def appendPolygonFamily (L₁ L₂ : PolygonFamily V) : PolygonFamily V where
  count := L₁.count + L₂.count
  size i :=
    if h : i.val < L₁.count then L₁.size ⟨i.val, h⟩ else L₂.size ⟨i.val - L₁.count, by omega⟩
  component i :=
    if h : i.val < L₁.count then
      castPolygon (dite_eq_left h).symm (L₁.component ⟨i.val, h⟩)
    else
      castPolygon (dite_eq_right h).symm (L₂.component ⟨i.val - L₁.count, by omega⟩)

/-- The support of `appendPolygonFamily L₁ L₂` is the exact union
`L₁.support ∪ L₂.support` (F l.582–586). -/
theorem appendPolygonFamily_support (L₁ L₂ : PolygonFamily V) :
    (appendPolygonFamily L₁ L₂).support = L₁.support ∪ L₂.support := by
  ext x
  simp only [mem_polygonFamily_support_iff, mem_union]
  constructor
  · rintro ⟨k, hk⟩
    have hklt : k.val < L₁.count + L₂.count := k.isLt
    by_cases h : k.val < L₁.count
    · refine Or.inl ⟨⟨k.val, h⟩, ?_⟩
      simpa [appendPolygonFamily, h, castPolygon_boundary] using hk
    · refine Or.inr ⟨⟨k.val - L₁.count, by omega⟩, ?_⟩
      simpa [appendPolygonFamily, h, castPolygon_boundary] using hk
  · rintro (⟨i, hi⟩ | ⟨j, hj⟩)
    · refine ⟨⟨i.val, by dsimp [appendPolygonFamily]; omega⟩, ?_⟩
      simpa [appendPolygonFamily, i.isLt, castPolygon_boundary] using hi
    · refine ⟨⟨L₁.count + j.val, by dsimp [appendPolygonFamily]; omega⟩, ?_⟩
      have hnot : ¬ L₁.count + j.val < L₁.count := by omega
      have hj' : (⟨L₁.count + j.val - L₁.count, by omega⟩ : Fin L₂.count) = j :=
        Fin.ext (Nat.add_sub_cancel_left _ _)
      simp only [appendPolygonFamily, hnot, ↓reduceDIte, castPolygon_boundary]
      exact hj'.symm ▸ hj

/-- A regular projection of `appendPolygonFamily L₁ L₂` restricts to a regular
projection of `L₁` (F l.582–586). -/
theorem isRegularProjection_append_left {Q : Type*}
    {L₁ L₂ : PolygonFamily V} {π : V → Q}
    (h : (appendPolygonFamily L₁ L₂).IsRegularProjection π) : L₁.IsRegularProjection π where
  eq_or_eq_or_eq_of_apply_eq hx hy hz :=
    h.eq_or_eq_or_eq_of_apply_eq
      ((appendPolygonFamily_support L₁ L₂).symm ▸ Or.inl hx)
      ((appendPolygonFamily_support L₁ L₂).symm ▸ Or.inl hy)
      ((appendPolygonFamily_support L₁ L₂).symm ▸ Or.inl hz)
  eq_vertex_of_apply_eq i j {x} hx heq := by
    let idx : Fin (appendPolygonFamily L₁ L₂).count :=
      ⟨i.val, by dsimp [appendPolygonFamily]; omega⟩
    have hlt : idx.val < L₁.count := i.isLt
    have hsize : L₁.size i = (appendPolygonFamily L₁ L₂).size idx := by
      simp [appendPolygonFamily, idx, hlt]
    have hcomp : (appendPolygonFamily L₁ L₂).component idx (Fin.cast hsize j) =
        L₁.component i j := by
      have h1 : (appendPolygonFamily L₁ L₂).component idx =
          castPolygon hsize (L₁.component i) := by
        simp [appendPolygonFamily, idx, hlt]
      rw [h1, castPolygon_apply]
    have hx' : x ∈ (appendPolygonFamily L₁ L₂).support :=
      (appendPolygonFamily_support L₁ L₂).symm ▸ Or.inl hx
    exact (h.eq_vertex_of_apply_eq idx (Fin.cast hsize j) hx'
      (heq.trans (congrArg π hcomp.symm))).trans hcomp

/-- A regular projection of `appendPolygonFamily L₁ L₂` restricts to a regular
projection of `L₂` (F l.582–586). -/
theorem isRegularProjection_append_right {Q : Type*}
    {L₁ L₂ : PolygonFamily V} {π : V → Q}
    (h : (appendPolygonFamily L₁ L₂).IsRegularProjection π) : L₂.IsRegularProjection π where
  eq_or_eq_or_eq_of_apply_eq hx hy hz :=
    h.eq_or_eq_or_eq_of_apply_eq
      ((appendPolygonFamily_support L₁ L₂).symm ▸ Or.inr hx)
      ((appendPolygonFamily_support L₁ L₂).symm ▸ Or.inr hy)
      ((appendPolygonFamily_support L₁ L₂).symm ▸ Or.inr hz)
  eq_vertex_of_apply_eq i j {x} hx heq := by
    let idx : Fin (appendPolygonFamily L₁ L₂).count :=
      ⟨L₁.count + i.val, by dsimp [appendPolygonFamily]; omega⟩
    have hnot : ¬ idx.val < L₁.count := by dsimp [idx]; omega
    have hsize : L₂.size i = (appendPolygonFamily L₁ L₂).size idx := by
      simp [appendPolygonFamily, idx, hnot]
    have hcomp : (appendPolygonFamily L₁ L₂).component idx (Fin.cast hsize j) =
        L₂.component i j := by
      simp only [appendPolygonFamily, idx, hnot, ↓reduceDIte, castPolygon]
      generalize_proofs pf1 pf2
      have hidx : (⟨L₁.count + i.val - L₁.count, pf1⟩ : Fin L₂.count) = i :=
        Fin.ext (Nat.add_sub_cancel_left _ _)
      revert pf2
      rw [hidx]
      intro pf2 pf
      rfl
    have hx' : x ∈ (appendPolygonFamily L₁ L₂).support :=
      (appendPolygonFamily_support L₁ L₂).symm ▸ Or.inr hx
    exact (h.eq_vertex_of_apply_eq idx (Fin.cast hsize j) hx'
      (heq.trans (congrArg π hcomp.symm))).trans hcomp

/-- Postcomposing a regular polygon-family projection with any injective map
preserves `PolygonFamily.IsRegularProjection` (F l.582–586). -/
theorem PolygonFamily.IsRegularProjection.comp_injective {Q Q' : Type*}
    {L : PolygonFamily V} {π : V → Q} (h : L.IsRegularProjection π)
    {g : Q → Q'} (hg : Injective g) : L.IsRegularProjection (g ∘ π) where
  eq_or_eq_or_eq_of_apply_eq hx hy hz h1 h2 :=
    h.eq_or_eq_or_eq_of_apply_eq hx hy hz (hg h1) (hg h2)
  eq_vertex_of_apply_eq i j {_x} hx heq :=
    h.eq_vertex_of_apply_eq i j hx (hg heq)

/-- Postcomposing with an injective map preserves `PolygonFamily.doublePoints`
verbatim (F l.582–586). -/
theorem PolygonFamily.doublePoints_comp_injective {Q Q' : Type*}
    (L : PolygonFamily V) (π : V → Q) {g : Q → Q'} (hg : Injective g) :
    L.doublePoints (g ∘ π) = L.doublePoints π := by
  ext x
  simp only [PolygonFamily.doublePoints, mem_ofPred_eq, Function.comp_apply, hg.eq_iff]

/-- Under a regular projection of a `PolygonFamily`, no three pairwise distinct
support points lie in a single fiber (F l.582–586). -/
theorem PolygonFamily.IsRegularProjection.no_triple_points {Q : Type*}
    {L : PolygonFamily V} {π : V → Q} (h : L.IsRegularProjection π)
    {x y z : V} (hx : x ∈ L.support) (hy : y ∈ L.support) (hz : z ∈ L.support)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    ¬ (π x = π y ∧ π x = π z) := by
  rintro ⟨e1, e2⟩
  rcases h.eq_or_eq_or_eq_of_apply_eq hx hy hz e1 e2 with rfl | rfl | rfl
  · exact hxy rfl
  · exact hxz rfl
  · exact hyz rfl

/-- Under a regular projection of a `PolygonFamily`, no component vertex can
be a double point (F l.582–586). -/
theorem PolygonFamily.IsRegularProjection.vertex_not_mem_doublePoints {Q : Type*}
    {L : PolygonFamily V} {π : V → Q} (h : L.IsRegularProjection π)
    (i : Fin L.count) (j : Fin (L.size i)) :
    L.component i j ∉ L.doublePoints π := by
  rintro ⟨_, y, hy, hne, heq⟩
  exact hne (h.eq_vertex_of_apply_eq i j hy heq)

/-- Under a regular projection of a `PolygonFamily`, every finite subset of a
single fiber inside `L.support` has cardinality at most two (parallel to the
smooth two-sheet fiber bound of Section 1, F l.582–586). -/
theorem PolygonFamily.IsRegularProjection.finset_fiber_card_le_two {Q : Type*}
    {L : PolygonFamily V} {π : V → Q} (h : L.IsRegularProjection π)
    {q : Q} {F : Finset V} (hmem : ∀ x ∈ F, x ∈ L.support) (hproj : ∀ x ∈ F, π x = q) :
    F.card ≤ 2 := by
  classical
  by_contra hgt
  have h3 : 2 < F.card := Nat.lt_of_not_ge hgt
  obtain ⟨S, hSF, hcard⟩ := Finset.exists_subset_card_eq h3
  obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := Finset.card_eq_three.mp hcard
  have hx : x ∈ F := hSF (by simp)
  have hy : y ∈ F := hSF (by simp)
  have hz : z ∈ F := hSF (by simp)
  exact PolygonFamily.IsRegularProjection.no_triple_points h
    (hmem x hx) (hmem y hy) (hmem z hz) hxy hxz hyz
    ⟨(hproj x hx).trans (hproj y hy).symm, (hproj x hx).trans (hproj z hz).symm⟩

/-- Packaged nonzero regular projection for a `PolygonFamily` in 3-space
(F l.582–586). -/
structure RegularPolygonProjectionPackage (L : PolygonFamily V) (p₀ : V) where
  /-- Projection direction in `V`. -/
  direction : V
  /-- The projection direction is nonzero. -/
  direction_ne_zero : direction ≠ 0
  /-- Global regularity of `Polygon.projAlong ℝ p₀ direction` on `L`. -/
  regular : L.IsRegularProjection (Polygon.projAlong ℝ p₀ direction)
  /-- Only finitely many double points occur on `L.support`. -/
  finite_doublePoints : (L.doublePoints (Polygon.projAlong ℝ p₀ direction)).Finite

/-- Every `PolygonFamily` in a 3-dimensional real vector space admits a
`RegularPolygonProjectionPackage` (F l.582–586). -/
theorem exists_regularPolygonProjectionPackage (L : PolygonFamily V)
    (hV : Module.finrank ℝ V = 3) (p₀ : V) :
    Nonempty (RegularPolygonProjectionPackage L p₀) := by
  obtain ⟨d, hd, hreg, hfin⟩ := L.exists_ne_zero_isRegularProjection hV p₀
  exact ⟨⟨d, hd, hreg, hfin⟩⟩

/-- Two `PolygonFamily`s in a 3-dimensional real vector space share a single
common nonzero regular projection direction whose double points are finite on
their union (and hence on each family individually, F l.582–586). -/
theorem exists_common_regularPolygonProjection (L₁ L₂ : PolygonFamily V)
    (hV : Module.finrank ℝ V = 3) (p₀ : V) :
    ∃ d : V, d ≠ 0 ∧
      (appendPolygonFamily L₁ L₂).IsRegularProjection (Polygon.projAlong ℝ p₀ d) ∧
      L₁.IsRegularProjection (Polygon.projAlong ℝ p₀ d) ∧
      L₂.IsRegularProjection (Polygon.projAlong ℝ p₀ d) ∧
      ((appendPolygonFamily L₁ L₂).doublePoints (Polygon.projAlong ℝ p₀ d)).Finite := by
  obtain ⟨pkg⟩ := exists_regularPolygonProjectionPackage (appendPolygonFamily L₁ L₂) hV p₀
  exact ⟨pkg.direction, pkg.direction_ne_zero, pkg.regular,
    isRegularProjection_append_left pkg.regular,
    isRegularProjection_append_right pkg.regular, pkg.finite_doublePoints⟩

end AlgebraicPolygon

section NormedPolygon

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Density witness for `PolygonFamily`: arbitrarily close to any prescribed
nonzero direction `d₀ ≠ 0` in 3-space lies a nonzero regular projection
direction with finitely many double points (F l.582–586). -/
theorem exists_regularPolygonProjection_near (L : PolygonFamily V)
    (hV : Module.finrank ℝ V = 3) (p₀ : V) {d₀ : V} (hd₀ : d₀ ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ pkg : RegularPolygonProjectionPackage L p₀, ‖pkg.direction - d₀‖ < ε := by
  have hpos : 0 < min ε ‖d₀‖ := lt_min hε (norm_pos_iff.mpr hd₀)
  obtain ⟨d, ⟨hreg, hfin⟩, hdist⟩ :=
    (L.dense_setOf_isRegularProjection hV p₀).exists_dist_lt d₀ hpos
  have hlt_eps : ‖d - d₀‖ < ε := by
    rw [dist_comm, dist_eq_norm] at hdist
    exact lt_of_lt_of_le hdist (min_le_left _ _)
  have hne : d ≠ 0 := by
    intro h0
    rw [h0, dist_zero_right] at hdist
    exact lt_irrefl ‖d₀‖ (lt_of_lt_of_le hdist (min_le_right _ _))
  exact ⟨⟨d, hne, hreg, hfin⟩, hlt_eps⟩

end NormedPolygon

end PolygonProjectionTheory

end CerfCrossingsPolygons

/-! ### Section 5: Master Branch Collision & Critical Heights Unifying Assembly -/

section MasterAssembly

section PillarPackages

/-- Pillar 1 (`BranchFiberBound`, `BranchCollisionLimits`, `ConfluenceGraphRank`,
`ConfluenceHeightExclusion`): bundles unified two-sheet branch fiber bounds,
triple-collision dichotomies, reduced-chart pair neighborhoods, implicit
confluence graph rank transfers, and MM1–MM5 local height exclusions on a
smooth `FlagFamily` `A` (F l.587–601). -/
structure BranchConfluencePillar {M : Type*} [TopologicalSpace M]
    [ChartedSpace FlagSourcePlane M] [IsManifold 𝓘(ℝ, FlagSourcePlane) ∞ M]
    (A : FlagFamily M) : Prop where
  /-- Height-regular transverse branches admit unified two-sheet neighborhoods. -/
  twoSheet_transverse :
    ∀ {s : ℝ} {p : M}, A.IsBranch s p → ¬ A.IsHeightCritical s p →
      A.IsTransverseHeightBranch s p → Nonempty (TwoSheetNeighborhoodPackage A s p)
  /-- MM12/13 Morse-branch critical points admit unified two-sheet neighborhoods. -/
  twoSheet_morseBranch :
    ∀ {s : ℝ} {p : M}, A.IsBranch s p → A.IsHeightCritical s p →
      A.MorseBranchRegular s p → Nonempty (TwoSheetNeighborhoodPackage A s p)
  /-- Strengthened triple-collision dichotomy across regular and critical branches. -/
  triple_dichotomy :
    ∀ {n : ℕ} {z : ℝ × (Fin n → M)}, z ∈ closure (A.multiple n) →
      ∀ (i : Fin 3 ↪ Fin n) {p : M}, (∀ j, z.2 (i j) = p) →
        (¬ A.IsHeightCritical z.1 p ∧ ¬ A.IsTransverseHeightBranch z.1 p) ∨
          (A.IsHeightCritical z.1 p ∧ ¬ A.MorseBranchRegular z.1 p)
  /-- Any MM1/2 fold branch chart yields simultaneous boundary R1 height separation
  and local unordered pair uniqueness. -/
  branchFold_exclusion :
    ∀ {s : ℝ} {p : M} (b : FlagBranchChart A s p), b.reduced.IsBranchFold →
      Nonempty (BranchFoldExclusionPackage b)
  /-- Any MM5 triple track with nonzero height velocity separates nearby R3 heights. -/
  tripleTrack_exclusion :
    ∀ {q : A.multiple 3} (d : FlagStratumChart (A.multiple 3) q ℝ),
      deriv (d.height A 0) 0 ≠ 0 → Nonempty (TripleTrackHeightPackage d)
  /-- Any MM3/4 double stratum chart with implicit confluence equation and non-null
  spatial Hessian separates all nearby fiberwise extrema and regular R2 events. -/
  doubleConfluence_implicit_exclusion :
    ∀ {q : A.multiple 2} (d : FlagStratumChart (A.multiple 2) q FlagSourcePlane)
      {F : ℝ × FlagSourcePlane → ℝ},
      ContDiffAt ℝ 2 F (d.time 0, 0) →
      ((fun x => F (d.time x, x)) =ᶠ[𝓝 0] fun _ => 0) →
      fderiv ℝ F (d.time 0, 0) ≠ 0 → fderiv ℝ d.time 0 = 0 →
      fderiv ℝ (d.height A 0) 0 ≠ 0 →
      (∀ v ≠ 0, fderiv ℝ (d.height A 0) 0 v = 0 →
        fderiv ℝ (fderiv ℝ F) (d.time 0, 0) (0, v) (0, v) ≠ 0) →
      Nonempty (DoubleConfluenceHeightPackage d)

/-- Pillar 1 synthesis theorem: every smooth `FlagFamily` on a smooth surface
canonically satisfies `BranchConfluencePillar A` (F l.587–601). -/
theorem flagship_branch_confluence_pillar {M : Type*} [TopologicalSpace M]
    [ChartedSpace FlagSourcePlane M] [IsManifold 𝓘(ℝ, FlagSourcePlane) ∞ M]
    (A : FlagFamily M) : BranchConfluencePillar A where
  twoSheet_transverse hb hh hr := TwoSheetNeighborhoodPackage.of_transverseHeightBranch hb hh hr
  twoSheet_morseBranch hb hc hr := TwoSheetNeighborhoodPackage.of_morseBranch hb hc hr
  triple_dichotomy := by
    intro n z hit i p atPoint
    exact triple_collision_dichotomy A hit i atPoint
  branchFold_exclusion b hfold := exists_branchFoldExclusionPackage b hfold
  tripleTrack_exclusion d hv := exists_tripleTrackHeightPackage d hv
  doubleConfluence_implicit_exclusion := by
    intro q d F hF root rankF hS hH hnF
    exact exists_doubleConfluenceHeightPackage_of_implicit_equation d hF root rankF hS hH hnF

/-- Pillar 2 (`MorseCollisionHeights`, `CriticalHeights`, `DistantProjectionSites`,
`DistantCriticalHeights`): bundles constrained Morse height-gap construction
from gradient ranks, small ambient distinct-height perturbations preserving
`IsMorseOn`, and simultaneous relative distant projection-tie and
critical-height-comparison packages (F l.587–601, 698–713). -/
structure MorseAndDistantGenericsPillar : Prop where
  /-- Gradient rank in `(0, 1)` and `(1, 0)` plus vertical pivot produces a
  `MorseHeightGapPackage` separating constrained and free heights away from `s = 0`. -/
  morse_height_gap :
    ∀ {H : (ℝ × ℝ) × ℝ → ℝ} {W : Set ((ℝ × ℝ) × ℝ)},
      W ∈ 𝓝 0 → ContDiffOn ℝ ∞ H W → xSlope H 0 = 0 → vSlope H 0 = 0 →
      iteratedDeriv 2 (fun v : ℝ => H (0, v)) 0 ≠ 0 →
      fderiv ℝ (vSlope H) 0 (0, 1) ≠ 0 →
      Surjective (fun k : ℝ × ℝ =>
        (fderiv ℝ (xSlope H) 0 (k.1 • (0, 1), k.2),
         fderiv ℝ (vSlope H) 0 (k.1 • (0, 1), k.2))) →
      Surjective (fun k : ℝ × ℝ =>
        (fderiv ℝ (xSlope H) 0 (k.1 • (1, 0), k.2),
         fderiv ℝ (vSlope H) 0 (k.1 • (1, 0), k.2))) →
      Nonempty (MorseHeightGapPackage H)
  /-- Compactly supported ambient distinct-height bump preserving `IsMorseOn`
  and avoiding any finite cut set on a compact embedded manifold portion. -/
  ambient_distinct_heights :
    ∀ {V E H M : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
      [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] [TopologicalSpace M]
      [ChartedSpace H M] {I : ModelWithCorners ℝ E H} [I.Boundaryless] [IsManifold I ∞ M]
      {e : M → V}, Manifold.IsSmoothEmbedding I 𝓘(ℝ, V) ∞ e →
      ∀ (f : C^∞⟮I, M; 𝓘(ℝ), ℝ⟯) {A : Set M}, IsCompact A → IsMorseOn I f A →
      ∀ {U : Set V}, IsOpen U → criticalPoints I f ∩ A ⊆ e ⁻¹' U →
      ∀ {cuts : Set ℝ}, cuts.Finite → ∀ (ε : ℝ≥0), 0 < ε →
      Nonempty (SmallAmbientDistinctHeightsPackage e f A U cuts ε)
  /-- Simultaneous relative perturbation uniting countable jet atlas,
  `RegularProjectionTiesWithTangents`, and `CriticalHeightComparisons`. -/
  relative_distant_package :
    ∀ {ι I M : Type} [Fintype ι] [Countable I] [TopologicalSpace M]
      [ChartedSpace FlagSourcePlane M] [IsManifold 𝓘(ℝ, FlagSourcePlane) ∞ M]
      (A : FlagFamily M) {r d : ℕ} (C : I → FlagJetChart ι r d 3),
      7 ≤ d → ∀ (e : (ℝ × FlagAmbientSpace) ≃L[ℝ] EuclideanSpace ℝ ι)
      {W : Set (ℝ × FlagAmbientSpace)}, IsOpen W → IsCompact (closure W) →
      closure W ⊆ Ioo (0 : ℝ) 1 ×ˢ univ →
      (∀ i, ∀ p ∈ (C i).domain, ∀ j, e.symm ((C i).centers p.1 j) ∈ W) →
      (∀ i, (C i).RegularEquation) → ∀ {ε : ℝ}, 0 < ε →
      Nonempty (RelativeCriticalProjectionPackage A C e W ε)

/-- Pillar 2 synthesis theorem (F l.587–601, 698–713). -/
theorem flagship_morse_and_distant_generics_pillar : MorseAndDistantGenericsPillar where
  morse_height_gap hW hHW hx hv hpiv hpiv' hrS hrP :=
    exists_morseHeightGapPackage_of_gradient_rank hW hHW hx hv hpiv hpiv' hrS hrP
  ambient_distinct_heights := by
    intro V E H M _ _ _ _ _ _ _ _ I _ _ e he f A hA hm U hU hreg cuts hcuts ε hε
    exact exists_smallAmbientDistinctHeightsPackage he f hA hm hU hreg hcuts ε hε
  relative_distant_package := by
    intro ι I M _ _ _ _ _ A r d C hbud e W ho hc hend hW hR ε hε
    exact exists_relativeCriticalProjectionPackage A C hbud e ho hc hend hW hR hε

/-- Pillar 3 (`ProtectedSourceCollision`, `FrozenCrossing`, `ExtraSheetCollision`):
bundles stationary protected readings, automatic frozen-crossing straightening
for protected transverse pairs, invertible `mapJet` transport, exclusion of R2
doubles on transverse still pairs, simultaneous extra-frozen + extra-active
rank extension, and the full codimension-excess exclusion catalogue
(F l.587–601). -/
structure ProtectedFrozenExtraSheetPillar : Prop where
  /-- Every product-collared reading ball admits a `StationaryProtectedReadingPackage`. -/
  stationary_protected_reading :
    ∀ {X : ClosedSmooth4} {H : FramedLink → Type} {o : X.Orientation} {c₀ : SurfaceData X}
      {S : Syntax.{0, 0} (Filling H X o c₀)} (b : BallReadingContext S)
      {F : Filling H X o c₀}, b.HasProductCollars F →
      Nonempty (StationaryProtectedReadingPackage b F)
  /-- Protected transverse pairs yield straightening coordinates with invertible `mapJet`. -/
  protected_frozen_crossing :
    ∀ {X : ClosedSmooth4} {H : FramedLink → Type} {o : X.Orientation} {c₀ : SurfaceData X}
      {S : Syntax.{0, 0} (Filling H X o c₀)} (b : BallReadingContext S)
      {F : Filling H X o c₀}, b.HasProductCollars F →
      ∀ {M : Type} [TopologicalSpace M] [ChartedSpace FlagSourcePlane M]
        [IsManifold 𝓘(ℝ, FlagSourcePlane) ∞ M] (B : FlagFamily M) (s : ℝ),
        B.embed s '' B.core = ballFlagCoordinates '' (readingSurface b.chart.val F).carrier →
        ∀ {x : Fin 2 → M} {y : FlagProjectionSpace},
          B.IsTransverseStillPair s x → (∀ i, B.projection s (x i) = y) →
          (∀ i, x i ∈ B.core) →
          (∀ i, ∀ᶠ q in 𝓝 (x i),
            F.surface.f (b.chart.val (ballFlagEquiv.symm (B.embed s q))) = 0) →
          (∀ i, b.chart.val (ballFlagEquiv.symm (B.embed s (x i))) ∈
            closure (b.collars : Set X)) →
          ∃ pkg : FrozenCrossingCoordinatesPackage B s x y,
            ∀ j : SheetJet, j.1 = y → (fderiv ℝ (mapJet (pkg.spatialSlice s)) j).IsInvertible
  /-- No frozen transverse still pair is a `FlagConfiguration.regularDouble`. -/
  transverse_not_regularDouble :
    ∀ {M : Type} [TopologicalSpace M] [ChartedSpace FlagSourcePlane M]
      [IsManifold 𝓘(ℝ, FlagSourcePlane) ∞ M] {A : FlagFamily M} {q : A.multiple 2},
      A.IsTransverseStillPair q.val.1 q.val.2 → ¬ FlagConfiguration.regularDouble q
  /-- All eleven canonical extra-sheet collision codimension excesses hold. -/
  codimension_excess_catalogue :
    (4 < (4 + 1 + 0) + 2 * (0 + 0)) ∧ (4 < (3 + 1 + 1) + 2 * (0 + 0)) ∧
    (4 < (2 + 1 + 2) + 2 * (0 + 0)) ∧ (4 < (1 + 1 + 0) + 2 * (2 + 0)) ∧
    (4 < (2 + 1 + 0) + 2 * (1 + 0)) ∧ (4 < (1 + 1 + 1) + 2 * (1 + 0)) ∧
    (4 < (0 + 1 + 2) + 2 * (1 + 0)) ∧ (4 < (2 + 1 + 0) + 2 * (0 + 1)) ∧
    (4 < (1 + 1 + 1) + 2 * (0 + 1)) ∧ (4 < (1 + 1 + 0) + 2 * (1 + 1)) ∧
    (4 < (1 + 1 + 0) + 2 * (0 + 2))
  /-- Surjective normal rows hold for every active/frozen/branch/height-critical marking. -/
  surjective_extra_rows :
    ∀ {k f b h : ℕ} {frozen : FlagProjectionSpace →L[ℝ] (Fin f → ℝ)},
      Surjective frozen → ∀ (mark : (Fin b ⊕ Fin h) ↪ Fin (k + 1))
      (swap : Fin b → Bool) (slope : Fin b → ℝ),
      Surjective (rows frozen mark swap slope)

/-- Pillar 3 synthesis theorem (F l.587–601). -/
theorem flagship_protected_frozen_extra_sheet_pillar : ProtectedFrozenExtraSheetPillar where
  stationary_protected_reading := by
    intro X H o c₀ S b F hprod
    exact exists_stationaryProtectedReadingPackage b hprod
  protected_frozen_crossing := by
    intro X H o c₀ S b F hprod M _ _ _ B s hcar x y hr hc hcore hz hfrz
    exact exists_frozenCrossing_of_protected_pair b hprod B s hcar hr hc hcore hz hfrz
  transverse_not_regularDouble hr := not_regularDouble_of_isTransverseStillPair hr
  codimension_excess_catalogue := extra_sheet_codimension_excess_catalogue
  surjective_extra_rows hf mark swap slope := surjective_rows hf mark swap slope

/-- Pillar 4 (`ScalarCerf`, `ValueCrossings`, `RelativeValueCrossings`,
`PolygonProjection`): bundles simultaneous relative scalar Cerf birth–death
genericity with disjoint transverse relative value crossings, birth–death
Hessian kernel classification, and dense regular multi-component polygon
projections (F l.582–601). -/
structure CerfCrossingsPolygonPillar : Prop where
  /-- Simultaneous relative scalar Cerf perturbation and disjoint transverse
  relative value crossings. -/
  cerf_and_disjoint_crossings :
    ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      {n : ℕ} {f : ℝ → E → ℝ} {K : Set (ℝ × E)}, IsCompact K →
      (∀ z ∈ K, ContDiffAt ℝ 4 (Function.uncurry f) z) →
      ∀ {a b a' b' ε₁ : ℝ}, a' < a → b < b' → 0 < ε₁ →
      HasBirthDeathCriticalPointsOn f (K ∩ {z | z.1 ∉ Ioo a b}) →
      ∀ {v : Fin n → ℝ → ℝ}, (∀ i, Differentiable ℝ (v i)) →
      ∀ {C : Set ℝ}, IsClosed C →
      (∀ (p : ValuePair n) (t : ℝ), t ∈ C → v p.val.1 t ≠ v p.val.2 t) →
      ∀ {K_t : Set ℝ}, IsCompact K_t → ∀ {ε₂ : ℝ}, 0 < ε₂ →
      Nonempty (CerfAndDisjointValueCrossingsPackage f K a b a' b' ε₁ v C K_t ε₂)
  /-- Every birth–death degeneracy has 1-dimensional Hessian kernel with
  simultaneously nonzero cubic and unfolding derivatives. -/
  birthDeath_classification :
    ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      {f : ℝ → E → ℝ} {K : Set (ℝ × E)}, HasBirthDeathCriticalPointsOn f K →
      ∀ {t : ℝ} {x : E}, (t, x) ∈ K → ContDiffAt ℝ 3 (Function.uncurry f) (t, x) →
      fderiv ℝ (f t) x = 0 → ¬ IsNondegenerateCriticalPoint (f t) x →
      Module.finrank ℝ (fderiv ℝ (fderiv ℝ (f t)) x).ker = 1 ∧
      ∃ v : E, v ≠ 0 ∧ (fderiv ℝ (fderiv ℝ (f t)) x).ker = ℝ ∙ v ∧
        fderiv ℝ (fderiv ℝ (fderiv ℝ (f t))) x v v v ≠ 0 ∧
        deriv (fun s => fderiv ℝ (f s) x) t v ≠ 0
  /-- Common nonzero regular projection for any pair of `PolygonFamily`s in 3-space. -/
  common_polygon_projection :
    ∀ {V : Type} [AddCommGroup V] [Module ℝ V] (L₁ L₂ : PolygonFamily V),
      Module.finrank ℝ V = 3 → ∀ p₀ : V,
      ∃ d : V, d ≠ 0 ∧
        (appendPolygonFamily L₁ L₂).IsRegularProjection (Polygon.projAlong ℝ p₀ d) ∧
        L₁.IsRegularProjection (Polygon.projAlong ℝ p₀ d) ∧
        L₂.IsRegularProjection (Polygon.projAlong ℝ p₀ d) ∧
        ((appendPolygonFamily L₁ L₂).doublePoints (Polygon.projAlong ℝ p₀ d)).Finite
  /-- Arbitrarily close nonzero regular projection near any nonzero direction in 3-space. -/
  dense_polygon_projection :
    ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (L : PolygonFamily V),
      Module.finrank ℝ V = 3 → ∀ (p₀ : V) {d₀ : V}, d₀ ≠ 0 → ∀ {ε : ℝ}, 0 < ε →
      ∃ pkg : RegularPolygonProjectionPackage L p₀, ‖pkg.direction - d₀‖ < ε

/-- Pillar 4 synthesis theorem (F l.582–601). -/
theorem flagship_cerf_crossings_polygon_pillar : CerfCrossingsPolygonPillar where
  cerf_and_disjoint_crossings := by
    intro E _ _ _ n f K hK hf a b a' b' ε₁ ha hb hε₁ hbd v hv C hC hfix K_t hKt ε₂ hε₂
    exact exists_cerfAndDisjointValueCrossingsPackage hK hf ha hb hε₁ hbd hv hC hfix hKt hε₂
  birthDeath_classification := by
    intro E _ _ _ f K h t x hz hf hc hnd
    exact ⟨finrank_ker_hessian_eq_one_of_birthDeath h hz hf hc hnd,
      exists_birthDeathDirection_split h hz hf hc hnd⟩
  common_polygon_projection L₁ L₂ hV p₀ :=
    exists_common_regularPolygonProjection L₁ L₂ hV p₀
  dense_polygon_projection := by
    intro V _ _ L hV p₀ d₀ hd₀ ε hε
    exact exists_regularPolygonProjection_near L hV p₀ hd₀ hε

end PillarPackages

section GrandUnification

/-- Master fifteen-leaf unification bundle uniting all four pillars across
`BranchFiberBound`, `BranchCollisionLimits`, `ConfluenceGraphRank`,
`ConfluenceHeightExclusion`, `MorseCollisionHeights`, `CriticalHeights`,
`DistantProjectionSites`, `DistantCriticalHeights`, `ProtectedSourceCollision`,
`FrozenCrossing`, `ExtraSheetCollision`, `ScalarCerf`, `ValueCrossings`,
`RelativeValueCrossings`, and `PolygonProjection`
(Paper F l.582–601, 698–713; GM.1–GM.3; S3-01). -/
structure MasterBranchCollisionCriticalHeightsBundle : Prop where
  /-- Pillar 1 for every smooth `FlagFamily` on every smooth surface. -/
  branchConfluence :
    ∀ {M : Type} [TopologicalSpace M] [ChartedSpace FlagSourcePlane M]
      [IsManifold 𝓘(ℝ, FlagSourcePlane) ∞ M] (A : FlagFamily M),
      BranchConfluencePillar A
  /-- Pillar 2: constrained Morse height gaps, ambient distinct heights, and
  simultaneous relative distant projection & critical-height genericity. -/
  morseAndDistant : MorseAndDistantGenericsPillar
  /-- Pillar 3: protected source regularity, frozen crossing coordinates with
  invertible `mapJet`, and the full extra-sheet exclusion catalogue. -/
  protectedFrozenExtraSheet : ProtectedFrozenExtraSheetPillar
  /-- Pillar 4: relative scalar Cerf with disjoint transverse value crossings
  and dense regular multi-component polygon projections. -/
  cerfCrossingsPolygon : CerfCrossingsPolygonPillar

/-- Unconditional grand-unification capstone theorem assembling all fifteen
branch-collision, Cerf, critical-height, extra-sheet, and polygon-projection
leaves into `MasterBranchCollisionCriticalHeightsBundle`
(Paper F l.582–601, 698–713; GM.1–GM.3; S3-01). -/
theorem master_branch_collision_critical_heights_unification :
    MasterBranchCollisionCriticalHeightsBundle where
  branchConfluence A := flagship_branch_confluence_pillar A
  morseAndDistant := flagship_morse_and_distant_generics_pillar
  protectedFrozenExtraSheet := flagship_protected_frozen_extra_sheet_pillar
  cerfCrossingsPolygon := flagship_cerf_crossings_polygon_pillar

end GrandUnification

end MasterAssembly

end ExoticS4.Lib.Movie.BranchCollisionCriticalHeightsAssembly
