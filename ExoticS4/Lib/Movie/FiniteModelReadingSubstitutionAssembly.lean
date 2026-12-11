/-
Unified pure-library assembly of finite model covers, collision-face subdivision,
finite cover readings, decorated shell readings, relative endpoint splicing,
collared shell increments, substitution cut locality, simultaneous substitution
transport, common regular substitution bands, presentation recuts, exceptional
exterior placement, placed strip readers, MM10 lifted graph chamber paths,
framed branch models, and framed exceptional sheets (GM.2/GM.3; Paper F §§1–2
l.582–605, 692–713, 1298–1319; Bar–Natan Figs. 11–13).
-/
module

public import ExoticS4.Lib.Movie.FiniteModelCover
public import ExoticS4.Lib.Movie.FiniteModelReading
public import ExoticS4.Lib.Movie.CollisionSubdivision
public import ExoticS4.Lib.Movie.DecoratedShellReading
public import ExoticS4.Lib.Movie.RelativeEndpointSplice
public import ExoticS4.Lib.Movie.RelativeShellIncrement
public import ExoticS4.Lib.Movie.SubstitutionCuts
public import ExoticS4.Lib.Movie.SubstitutionTransport
public import ExoticS4.Lib.Movie.SubstitutionBands
public import ExoticS4.Lib.Movie.PresentationRecut
public import ExoticS4.Lib.Movie.ExceptionalPlacement
public import ExoticS4.Lib.Movie.PlacedStripReader
public import ExoticS4.Lib.Movie.ExceptionalGraphChamber
public import ExoticS4.Lib.Movie.FramedBranchModels
public import ExoticS4.Lib.Movie.FramedExceptional

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finite Model Reading, Substitution & Exceptional Chamber Assembly

This pure-library assembly unifies fifteen `ExoticS4.Lib.Movie.*` leaves into
five cohesive geometric, topological, and algebraic layers covering finite
subdivision of generic flag families, decorated shell comparisons, actual
ball substitutions on regular bands, height-preserving presentation recuts,
exterior placement of exceptional strips, MM10 tangent graph chambers, and
framed branch/exceptional sheets (Paper F l.582–605, 692–713, 1298–1319):

1. **Section 1 — Finite Model Cover, Collision Subdivision & Reading Package**:
   Unifies `FiniteModelCover`, `FiniteModelReading`, and `CollisionSubdivision`.
   Develops interval restriction and pasting for `RegularFlagStrip`, shrinking
   and strict clock-order trichotomy for `ExceptionalFlagStrip`, strip-counting
   identities, unconditional time-ordering (`Pairwise (· < ·)`) and duplicate-
   freeness (`Nodup`) of `FiniteModelCoverOn.events`, compactness and union
   algebra for `configurationCore` and `exceptionalTimesIn`, and monotonicity
   of `ExceptionalStripReading` and `FiniteModelCoverOn.compare`.

2. **Section 2 — Decorated Shell Readings, Endpoint Splicing & Shell Increments**:
   Unifies `DecoratedShellReading`, `RelativeEndpointSplice`, and
   `RelativeShellIncrement`. Establishes the full equivalence relation and
   support monotonicity for `RelativeBallIsotopic`, collared multi-step
   splicing for `RealizesMotion`, endpoint-collar stationarity and composition
   for `shellFilling` and `timeIncrement`, restriction and monotonicity of
   `RegularShellStripReading` and `ExceptionalShellStripReading`, and arbitrary-
   endpoint comparison theorems for `DecoratedShellReading`.

3. **Section 3 — Substitution Cuts, Transport, Regular Bands & Presentation Recuts**:
   Unifies `SubstitutionCuts`, `SubstitutionTransport`, `SubstitutionBands`, and
   `PresentationRecut`. Develops the full restriction algebra for
   `SurfaceData.restrictRegion`, differential and transversality invariance
   under `Filling.IsSubst` on disjoint regions, packaged `CommonSubstitutionBand`
   subband shrinking and level extraction, height-preserving recut algebra for
   `RelativeSlabRealization`, uniform stationary height collars at endpoints of
   `CollaredSlabRealization`, shared-cut full-germ agreement, and pairwise
   `CollaredFlagSlice` comparisons.

4. **Section 4 — Exceptional Placement, Placed Strip Readers, Graph Chamber & Framed Models**:
   Unifies `ExceptionalPlacement`, `PlacedStripReader`,
   `ExceptionalGraphChamber`, `FramedBranchModels`, and `FramedExceptional`.
   Proves placement-recut commutativity and monotonicity for
   `SupportedContextRecut` and `AdmitsPlacedComparison`, functoriality of
   `ExceptionalStripReading.place`, equivalence and affine-jet stability of
   `SameJet` along `tangentChamberPath`, and constructs explicit
   `ExceptionalModel.FramedSheet` realizations for both MM7 (`mm7FramedSheet`)
   and MM8 (`mm8RegularFramedSheet`), enabling simultaneous supported normal-
   germ transport across disjoint lifts.

5. **Section 5 — Master Finite Model Reading & Substitution Grand Unification**:
   Unites all fifteen leaves via cross-pillar bridge theorems and the grand
   master package `FiniteModelReadingSubstitutionMasterAssembly`, delivering
   end-to-end collision-face to placed-strip syntactic equivalence, collared
   shell motion realization, transverse substitution-band germ equality, and
   simultaneous framed branch-and-chamber coherence.
-/

@[expose] public noncomputable section

namespace ExoticS4.Lib.Movie.FiniteModelReadingSubstitutionAssembly

open Set Filter Function Metric TauCeti
open ExoticS4 ExoticS4.Movie
open Gl2.Tangle
open scoped BigOperators ContDiff Manifold Topology unitInterval

/-! ### Section 1: Finite Model Cover, Collision Subdivision & Reading Package -/

section FiniteModelCoverReading

variable {M : Type*} [TopologicalSpace M] [ChartedSpace FlagSourcePlane M]
  {A : FlagFamily M} {catalogue : FlagModelCatalogue}

/-- A single ordinary nonexceptional slice defines a degenerate regular flag
strip on the singleton interval `[a, a]`. -/
theorem regularFlagStrip_refl {a : ℝ} (hreg : RegularFlagSlice A a)
    (hnon : A.IsNonexceptional a) : RegularFlagStrip A a a where
  ordered := le_rfl
  regular s hs := by
    have heq : s = a := le_antisymm hs.2 hs.1
    exact heq ▸ hreg
  nonexceptional s hs := by
    have heq : s = a := le_antisymm hs.2 hs.1
    exact heq ▸ hnon

/-- Restricting a regular flag strip to any closed subinterval `[c, d] ⊆ [a, b]`
preserves regularity and nonexceptionality at every slice. -/
theorem regularFlagStrip_sub {a b c d : ℝ} (strip : RegularFlagStrip A a b)
    (hcd : c ≤ d) (hac : a ≤ c) (hdb : d ≤ b) : RegularFlagStrip A c d where
  ordered := hcd
  regular s hs := strip.regular s ⟨hac.trans hs.1, hs.2.trans hdb⟩
  nonexceptional s hs := strip.nonexceptional s ⟨hac.trans hs.1, hs.2.trans hdb⟩

/-- Two adjacent regular flag strips meeting at a shared cut join into a single
regular flag strip covering the union interval. -/
theorem regularFlagStrip_join {a b c : ℝ} (left : RegularFlagStrip A a b)
    (right : RegularFlagStrip A b c) : RegularFlagStrip A a c where
  ordered := left.ordered.trans right.ordered
  regular s hs := by
    have hm : s ∈ Icc a b ∪ Icc b c := by
      rwa [Icc_union_Icc_eq_Icc left.ordered right.ordered]
    exact hm.elim (left.regular s) (right.regular s)
  nonexceptional s hs := by
    have hm : s ∈ Icc a b ∪ Icc b c := by
      rwa [Icc_union_Icc_eq_Icc left.ordered right.ordered]
    exact hm.elim (left.nonexceptional s) (right.nonexceptional s)

/-- No exceptional configuration of `A` can lie in the closed interval covered
by a regular flag strip. -/
theorem regularFlagStrip_not_mem_Icc {a b : ℝ} (strip : RegularFlagStrip A a b)
    (q : ExceptionalPoint A) : q.parameter ∉ Icc a b :=
  fun hq => strip.nonexceptional q.parameter hq q rfl

/-- Regular-strip comparison restricts to any subinterval `[c, d] ⊆ [a, b]`
using the same local-equivalence hypothesis on the ambient strip. -/
theorem regularFlagStrip_comparison_sub {Presentation : Type*}
    {recut : Presentation → Presentation → Prop} {a b c d : ℝ}
    (strip : RegularFlagStrip A a b) (hcd : c ≤ d) (hac : a ≤ c) (hdb : d ≤ b)
    (read : (s : ℝ) → A.IsNonexceptional s → Presentation)
    (nearby : ∀ t : Icc a b, ∀ᶠ u : Icc a b in 𝓝 t, Relation.EqvGen recut
      (read u.val (strip.nonexceptional u.val u.property))
      (read t.val (strip.nonexceptional t.val t.property))) :
    Relation.EqvGen recut
      (read c (strip.nonexceptional c ⟨hac, hcd.trans hdb⟩))
      (read d (strip.nonexceptional d ⟨hac.trans hcd, hdb⟩)) := by
  let sub : RegularFlagStrip A c d := regularFlagStrip_sub strip hcd hac hdb
  have hsub_map : Continuous (fun u : Icc c d =>
      (⟨u.val, hac.trans u.property.1, u.property.2.trans hdb⟩ : Icc a b)) :=
    continuous_subtypeVal.subtype_mk _
  exact sub.comparison read fun t => by
    let t' : Icc a b := ⟨t.val, hac.trans t.property.1, t.property.2.trans hdb⟩
    have hpull := (hsub_map.continuousAt (x := t)).eventually (nearby t')
    exact hpull.mono fun u hu => hu

/-- Regular-strip comparison is symmetric between the two endpoints. -/
theorem regularFlagStrip_comparison_symm {Presentation : Type*}
    {recut : Presentation → Presentation → Prop} {a b : ℝ}
    (strip : RegularFlagStrip A a b)
    (read : (s : ℝ) → A.IsNonexceptional s → Presentation)
    (nearby : ∀ t : Icc a b, ∀ᶠ u : Icc a b in 𝓝 t, Relation.EqvGen recut
      (read u.val (strip.nonexceptional u.val u.property))
      (read t.val (strip.nonexceptional t.val t.property))) :
    Relation.EqvGen recut
      (read b (strip.nonexceptional b ⟨strip.ordered, le_rfl⟩))
      (read a (strip.nonexceptional a ⟨le_rfl, strip.ordered⟩)) :=
  Relation.EqvGen.symm _ _ (strip.comparison read nearby)

/-- Every exceptional flag strip has strictly ordered endpoints `a < b`. -/
theorem exceptionalFlagStrip_strict_ordered {a b : ℝ}
    (strip : ExceptionalFlagStrip catalogue A a b) : a < b :=
  strip.inside.1.trans strip.inside.2

/-- Every exceptional flag strip has ordered endpoints `a ≤ b`. -/
theorem exceptionalFlagStrip_ordered {a b : ℝ}
    (strip : ExceptionalFlagStrip catalogue A a b) : a ≤ b :=
  (exceptionalFlagStrip_strict_ordered strip).le

/-- Every parameter in an exceptional flag strip other than the central event
time is nonexceptional. -/
theorem exceptionalFlagStrip_nonexceptional_of_ne {a b : ℝ}
    (strip : ExceptionalFlagStrip catalogue A a b) {t : ℝ} (ht : t ∈ Icc a b)
    (hne : t ≠ strip.event.parameter) : A.IsNonexceptional t :=
  fun q hq => hne (hq.symm.trans (congrArg (fun p : ExceptionalPoint A => p.parameter)
    (strip.unique_event q (hq.symm ▸ ht))))

/-- Tightening an exceptional flag strip to a smaller closed interval `[a', b']`
that still strictly encloses the central event yields a valid exceptional flag
strip with the same event and model chart. -/
def exceptionalFlagStripShrink {a b a' b' : ℝ}
    (strip : ExceptionalFlagStrip catalogue A a b) (ha : a ≤ a') (hb : b' ≤ b)
    (hinside : strip.event.parameter ∈ Ioo a' b') :
    ExceptionalFlagStrip catalogue A a' b' where
  event := strip.event
  chart := strip.chart
  inside := hinside
  in_window := fun _ ht => strip.in_window ⟨ha.trans ht.1, ht.2.trans hb⟩
  unique_event q hq := strip.unique_event q ⟨ha.trans hq.1, hq.2.trans hb⟩

/-- The outer-time clock of an exceptional flag strip is strictly ordered on the
two strip endpoints, so either `clock a < clock b` or `clock b < clock a`. -/
theorem exceptionalFlagStrip_clock_lt_or_gt {a b : ℝ}
    (strip : ExceptionalFlagStrip catalogue A a b) :
    strip.chart.clock a < strip.chart.clock b ∨
      strip.chart.clock b < strip.chart.clock a := by
  have hab : a < b := exceptionalFlagStrip_strict_ordered strip
  have ha : a ∈ strip.chart.clock.source :=
    strip.chart.in_clock (strip.in_window ⟨le_rfl, hab.le⟩)
  have hb : b ∈ strip.chart.clock.source :=
    strip.chart.in_clock (strip.in_window ⟨hab.le, le_rfl⟩)
  exact strip.chart.clock_order.elim
    (fun hmono => Or.inl (hmono ha hb hab))
    (fun hanti => Or.inr (hanti ha hb hab))

/-- The model clock evaluates to zero at the central exceptional event and to
distinct values on the two strip endpoints. -/
theorem exceptionalFlagStrip_clock_endpoints_ne {a b : ℝ}
    (strip : ExceptionalFlagStrip catalogue A a b) :
    strip.chart.clock a ≠ strip.chart.clock b :=
  (exceptionalFlagStrip_clock_lt_or_gt strip).elim ne_of_lt ne_of_gt

/-- Every slice in an exceptional flag strip has every participating source
patch active at `(clock s, 0)`. -/
theorem exceptionalFlagStrip_active_source {a b : ℝ}
    (strip : ExceptionalFlagStrip catalogue A a b) {s : ℝ} (hs : s ∈ Icc a b)
    (i : Fin ((catalogue.family strip.chart.variant).charts strip.chart.parameter).count) :
    (strip.chart.clock s, 0) ∈ (strip.chart.source i).source :=
  strip.chart.active_source s (strip.in_window hs) i

/-- Total number of atomic strips (regular plus exceptional) in a finite cover. -/
def coverStripCount {a b : ℝ} : FiniteModelCoverOn catalogue A a b → ℕ
  | .regular _ => 1
  | .exceptional _ => 1
  | .append l r => coverStripCount l + coverStripCount r

/-- Number of regular atomic strips in a finite cover. -/
def coverRegularCount {a b : ℝ} : FiniteModelCoverOn catalogue A a b → ℕ
  | .regular _ => 1
  | .exceptional _ => 0
  | .append l r => coverRegularCount l + coverRegularCount r

/-- Number of exceptional atomic strips in a finite cover. -/
def coverExceptionalCount {a b : ℝ} : FiniteModelCoverOn catalogue A a b → ℕ
  | .regular _ => 0
  | .exceptional _ => 1
  | .append l r => coverExceptionalCount l + coverExceptionalCount r

/-- Every finite model cover consists of at least one atomic strip. -/
theorem coverStripCount_pos {a b : ℝ} (cover : FiniteModelCoverOn catalogue A a b) :
    0 < coverStripCount cover := by
  induction cover with
  | regular _ => exact Nat.zero_lt_one
  | exceptional _ => exact Nat.zero_lt_one
  | append _ _ ihl _ => exact Nat.add_pos_left ihl _

/-- Total strip count splits additively into regular and exceptional strips. -/
theorem coverStripCount_eq_add {a b : ℝ} (cover : FiniteModelCoverOn catalogue A a b) :
    coverStripCount cover = coverRegularCount cover + coverExceptionalCount cover := by
  induction cover with
  | regular _ => rfl
  | exceptional _ => rfl
  | append _ _ ihl ihr =>
      simp only [coverStripCount, coverRegularCount, coverExceptionalCount, ihl, ihr]
      omega

/-- The number of exceptional strips equals the length of the recorded event list. -/
theorem coverExceptionalCount_eq_events_length {a b : ℝ}
    (cover : FiniteModelCoverOn catalogue A a b) :
    coverExceptionalCount cover = cover.events.length := by
  induction cover with
  | regular _ => rfl
  | exceptional _ => rfl
  | append _ _ ihl ihr =>
      simp only [coverExceptionalCount, FiniteModelCoverOn.events, List.length_append, ihl, ihr]

/-- Every recorded exceptional event of a finite model cover lies strictly inside
the open covered interval `Ioo a b`. -/
theorem cover_mem_events_mem_Ioo {a b : ℝ} (cover : FiniteModelCoverOn catalogue A a b)
    {q : ExceptionalPoint A} (hq : q ∈ cover.events) : q.parameter ∈ Ioo a b := by
  have hcc : q.parameter ∈ Icc a b := (cover.mem_events_iff q).mp hq
  exact ⟨lt_of_le_of_ne hcc.1 (Ne.symm (cover.left_nonexceptional q)),
    lt_of_le_of_ne hcc.2 (cover.right_nonexceptional q)⟩

/-- The recorded event list of any finite model cover is unconditionally
strictly increasing in outer isotopy time. -/
theorem cover_events_pairwise_lt {a b : ℝ} (cover : FiniteModelCoverOn catalogue A a b) :
    cover.events.Pairwise (fun p q => p.parameter < q.parameter) := by
  induction cover with
  | regular _ => exact List.Pairwise.nil
  | exceptional _ => exact List.pairwise_singleton _ _
  | append l r ihl ihr =>
      rw [FiniteModelCoverOn.events, List.pairwise_append]
      refine ⟨ihl, ihr, fun p hp q hq => ?_⟩
      exact (cover_mem_events_mem_Ioo l hp).2.trans (cover_mem_events_mem_Ioo r hq).1

/-- No exceptional event is recorded twice in any finite model cover. -/
theorem cover_events_nodup {a b : ℝ} (cover : FiniteModelCoverOn catalogue A a b) :
    cover.events.Nodup :=
  (cover_events_pairwise_lt cover).imp
    (fun hlt heq => ne_of_lt hlt (congrArg (fun p : ExceptionalPoint A => p.parameter) heq))

/-- A finite model cover records no exceptional events if and only if the
covered interval contains no exceptional configuration of `A`. -/
theorem cover_events_eq_nil_iff {a b : ℝ} (cover : FiniteModelCoverOn catalogue A a b) :
    cover.events = [] ↔ ∀ q : ExceptionalPoint A, q.parameter ∉ Icc a b := by
  constructor
  · intro hnil q hq
    have hmem : q ∈ cover.events := (cover.mem_events_iff q).mpr hq
    simp [hnil] at hmem
  · intro hnone
    cases he : cover.events with
    | nil => rfl
    | cons q qs =>
        exfalso
        exact hnone q ((cover.mem_events_iff q).mp (by simp [he]))

/-- Every recorded exceptional event of a cover has at most six participating
source points (combining `FiniteModelCover` with `CollisionSubdivision`). -/
theorem cover_events_card_sources_le_six {a b : ℝ}
    (cover : FiniteModelCoverOn catalogue A a b) {q : ExceptionalPoint A}
    (hq : q ∈ cover.events) : q.sources.card ≤ 6 :=
  let _ := hq
  q.card_sources_le_six

/-- The configuration core `Icc 0 1 ×ˢ Set.pi univ (fun _ => A.core)` is compact
for every slot count `k`. -/
theorem configurationCore_isCompact (A : FlagFamily M) (k : ℕ) :
    IsCompact (configurationCore A k) :=
  isCompact_Icc.prod (isCompact_univ_pi (fun _ : Fin k => A.compact_core))

/-- The configuration core is closed whenever the source manifold `M` is Hausdorff. -/
theorem configurationCore_isClosed [T2Space M] (A : FlagFamily M) (k : ℕ) :
    IsClosed (configurationCore A k) :=
  (configurationCore_isCompact A k).isClosed

/-- Monotonicity of `exceptionalTimesIn` with respect to the configuration-space region. -/
theorem exceptionalTimesIn_mono {k : ℕ} {U V : Set (ℝ × (Fin k → M))} (hUV : U ⊆ V) :
    exceptionalTimesIn A U ⊆ exceptionalTimesIn A V :=
  fun _ ⟨q, x, hpar, hlist, hmem⟩ => ⟨q, x, hpar, hlist, hUV hmem⟩

/-- An empty region of configuration space detects no exceptional times. -/
theorem exceptionalTimesIn_empty (A : FlagFamily M) (k : ℕ) :
    exceptionalTimesIn A (k := k) ∅ = ∅ :=
  Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨_, _, _, _, hmem⟩ => hmem

/-- `exceptionalTimesIn` distributes over binary unions of configuration regions. -/
theorem exceptionalTimesIn_union {k : ℕ} (U V : Set (ℝ × (Fin k → M))) :
    exceptionalTimesIn A (U ∪ V) = exceptionalTimesIn A U ∪ exceptionalTimesIn A V := by
  ext s
  constructor
  · rintro ⟨q, x, hpar, hlist, hU | hV⟩
    · exact Or.inl ⟨q, x, hpar, hlist, hU⟩
    · exact Or.inr ⟨q, x, hpar, hlist, hV⟩
  · rintro (⟨q, x, hpar, hlist, hU⟩ | ⟨q, x, hpar, hlist, hV⟩)
    · exact ⟨q, x, hpar, hlist, Or.inl hU⟩
    · exact ⟨q, x, hpar, hlist, Or.inr hV⟩

/-- `exceptionalTimesIn` distributes over arbitrary indexed unions. -/
theorem exceptionalTimesIn_iUnion {ι : Type*} {k : ℕ} (U : ι → Set (ℝ × (Fin k → M))) :
    exceptionalTimesIn A (⋃ i, U i) = ⋃ i, exceptionalTimesIn A (U i) := by
  ext s
  constructor
  · rintro ⟨q, x, hpar, hlist, hmem⟩
    obtain ⟨i, hi⟩ := mem_iUnion.mp hmem
    exact mem_iUnion.mpr ⟨i, q, x, hpar, hlist, hi⟩
  · intro hmem
    obtain ⟨i, q, x, hpar, hlist, hi⟩ := mem_iUnion.mp hmem
    exact ⟨q, x, hpar, hlist, mem_iUnion.mpr ⟨i, hi⟩⟩

/-- Every time detected by `exceptionalTimesIn` lies strictly in `Ioo 0 1`. -/
theorem exceptionalTimesIn_subset_Ioo {k : ℕ} (U : Set (ℝ × (Fin k → M))) :
    exceptionalTimesIn A U ⊆ Ioo (0 : ℝ) 1 :=
  fun _ ⟨q, _, hpar, _, _⟩ => hpar ▸ q.active

/-- Every exceptional point of `A` witnesses its parameter inside
`exceptionalTimesIn A (configurationCore A k)` for `k = q.sources.card < 7`. -/
theorem exceptionalPoint_mem_exceptionalTimesIn_core (q : ExceptionalPoint A) :
    ∃ k : Fin 7, q.parameter ∈ exceptionalTimesIn A (configurationCore A k) := by
  classical
  let k : Fin 7 := ⟨q.sources.card, Nat.lt_succ_of_le q.card_sources_le_six⟩
  let e : Fin k ≃ q.sources := q.sources.equivFin.symm
  let x (i : Fin k) : M := e i
  have hr : (q.sources : Set M) = range x := Set.ext fun p =>
    ⟨fun hp => ⟨e.symm ⟨p, hp⟩, congrArg Subtype.val (e.apply_symm_apply _)⟩,
      fun ⟨i, hi⟩ => hi ▸ (e i).property⟩
  exact ⟨k, q, x, rfl, ⟨hr, Subtype.val_injective.comp e.injective⟩,
    Ioo_subset_Icc_self q.active, fun i _ => q.in_core (e i).property⟩

/-- Collision-face finiteness with separated times implies finiteness of the
entire set of exceptional points of `A`. -/
theorem finite_exceptionalPoints_of_collision_faces
    (faces : ∀ (k : Fin 7) z, z ∈ configurationCore A k →
      ∃ U ∈ 𝓝 z, (exceptionalTimesIn A (k := k) U).Finite)
    (separated : Injective (fun q : ExceptionalPoint A => q.parameter)) :
    (univ : Set (ExceptionalPoint A)).Finite :=
  (finite_exceptional_times_of_collision_faces faces).of_injOn
    (fun q _ => mem_range_self q) separated.injOn

/-- The first coordinate of `FlagFamily.slabEmbedding` is literally the flag
height `A.height s p`. -/
theorem slabEmbedding_fst (A : FlagFamily M) (s : ℝ) (p : M) :
    (A.slabEmbedding s p).1 = A.height s p :=
  rfl

/-- For every fixed outer time `s`, `A.slabEmbedding s` is continuous. -/
theorem slabEmbedding_continuous (A : FlagFamily M) (s : ℝ) :
    Continuous (A.slabEmbedding s) := by
  have he : Continuous (A.embed s) :=
    A.smooth.continuous.comp (continuous_const.prodMk continuous_id)
  have h1 : Continuous (fun p : M => (A.embed s p).1.2.2) :=
    continuous_snd.comp (continuous_snd.comp (continuous_fst.comp he))
  have h2 : Continuous (fun p : M => (A.embed s p).1.1) :=
    continuous_fst.comp (continuous_fst.comp he)
  have h3 : Continuous (fun p : M => (A.embed s p).1.2.1) :=
    continuous_fst.comp (continuous_snd.comp (continuous_fst.comp he))
  have h4 : Continuous (fun p : M => (A.embed s p).2) :=
    continuous_snd.comp he
  exact h1.prodMk (h2.prodMk (h3.prodMk h4))

/-- Enlarging the step relation preserves an `ExceptionalStripReading`. -/
def exceptionalStripReadingMonoStep {a b : ℝ}
    {strip : ExceptionalFlagStrip catalogue A a b}
    {Presentation : Type*} {recut step step' : Presentation → Presentation → Prop}
    {reads : ExceptionalModel.Charts → Presentation × Presentation → Prop}
    {left right : Presentation}
    (r : ExceptionalStripReading strip recut step reads left right)
    (hstep : step ≤ step') :
    ExceptionalStripReading strip recut step' reads left right where
  boundary := r.boundary
  actual := r.actual
  deformation := r.deformation
  normalized := r.normalized
  reference := hstep _ _ r.reference

/-- Enlarging the recut relation preserves an `ExceptionalStripReading`. -/
def exceptionalStripReadingMonoRecut {a b : ℝ}
    {strip : ExceptionalFlagStrip catalogue A a b}
    {Presentation : Type*} {recut recut' step : Presentation → Presentation → Prop}
    {reads : ExceptionalModel.Charts → Presentation × Presentation → Prop}
    {left right : Presentation}
    (r : ExceptionalStripReading strip recut step reads left right)
    (hrecut : recut ≤ recut') :
    ExceptionalStripReading strip recut' step reads left right where
  boundary :=
    { sides := r.boundary.sides
      realizes := r.boundary.realizes
      locally_same := fun p => (r.boundary.locally_same p).mono fun _ h =>
        ⟨Relation.EqvGen.mono hrecut _ _ h.1, Relation.EqvGen.mono hrecut _ _ h.2⟩ }
  actual := r.actual
  deformation :=
    { sides := r.deformation.sides
      realizes := r.deformation.realizes
      at_actual := r.deformation.at_actual
      at_model := r.deformation.at_model
      locally_same := fun p => (r.deformation.locally_same p).mono fun _ h =>
        ⟨Relation.EqvGen.mono hrecut _ _ h.1, Relation.EqvGen.mono hrecut _ _ h.2⟩ }
  normalized := r.normalized.elim
    (fun h => Or.inl ⟨h.1, Relation.EqvGen.mono hrecut _ _ h.2.1,
      Relation.EqvGen.mono hrecut _ _ h.2.2⟩)
    (fun h => Or.inr ⟨h.1, Relation.EqvGen.mono hrecut _ _ h.2.1,
      Relation.EqvGen.mono hrecut _ _ h.2.2⟩)
  reference := r.reference

/-- An exceptional strip reading compares its normalized endpoints to the
selected model family's reference sides up to `recut`, accounting for possible
clock reversal. -/
theorem exceptionalStripReading_sameSides_reference {a b : ℝ}
    {strip : ExceptionalFlagStrip catalogue A a b}
    {Presentation : Type*} {recut step : Presentation → Presentation → Prop}
    {reads : ExceptionalModel.Charts → Presentation × Presentation → Prop}
    {left right : Presentation}
    (r : ExceptionalStripReading strip recut step reads left right) :
    let ref := r.boundary.sides (catalogue.family strip.chart.variant).reference
    (strip.chart.clock a < strip.chart.clock b ∧
        ExceptionalModel.SameSides recut (left, right) ref) ∨
      (strip.chart.clock b < strip.chart.clock a ∧
        ExceptionalModel.SameSides recut (right, left) ref) := by
  have href := (ExceptionalModel.exceptional_germ_has_model r.boundary
    strip.chart.parameter strip.chart.deformation r.actual r.deformation).2.2
  exact r.normalized.elim
    (fun h => Or.inl ⟨h.1, Relation.EqvGen.trans _ _ _ h.2.1 href.1,
      Relation.EqvGen.trans _ _ _ h.2.2 href.2⟩)
    (fun h => Or.inr ⟨h.1, Relation.EqvGen.trans _ _ _ h.2.1 href.1,
      Relation.EqvGen.trans _ _ _ h.2.2 href.2⟩)

/-- Pillar 1 unifying package: combines collision-face finiteness
(`CollisionSubdivision`), finite cover subdivision (`FiniteModelCover`), and
regular/exceptional strip readings (`FiniteModelReading`) into a single
endpoint-comparison engine. -/
structure CollisionCoverReadingSystem (catalogue : FlagModelCatalogue) (A : FlagFamily M)
    (Presentation : Type*) where
  /-- Local finiteness of exceptional times near every collision face of up to
  six source slots. -/
  faces : ∀ (k : Fin 7) z, z ∈ configurationCore A k →
    ∃ U ∈ 𝓝 z, (exceptionalTimesIn A (k := k) U).Finite
  /-- Every nonexceptional slice in `[0, 1]` is regular. -/
  ordinary : ∀ s ∈ Icc (0 : ℝ) 1, A.IsNonexceptional s → RegularFlagSlice A s
  /-- Exceptional configurations occur at pairwise distinct outer times. -/
  separated : Injective (fun q : ExceptionalPoint A => q.parameter)
  /-- Local model charts at every exceptional configuration. -/
  models : FlagModelLocalData catalogue A
  /-- Global reading at each nonexceptional time. -/
  read : (s : ℝ) → A.IsNonexceptional s → Presentation
  /-- Regular recut relation for nearby slice comparisons. -/
  recut : Presentation → Presentation → Prop
  /-- Full move step relation extending `recut`. -/
  step : Presentation → Presentation → Prop
  recut_le_step : recut ≤ step
  /-- Local recut constancy along every regular strip. -/
  regular_nearby : ∀ {a b : ℝ} (strip : RegularFlagStrip A a b), ∀ t : Icc a b,
    ∀ᶠ u : Icc a b in 𝓝 t, Relation.EqvGen recut
      (read u.val (strip.nonexceptional u.val u.property))
      (read t.val (strip.nonexceptional t.val t.property))
  /-- Model-chart reading predicate for each exceptional strip. -/
  readsModel : ∀ {a b : ℝ}, ExceptionalFlagStrip catalogue A a b →
    ExceptionalModel.Charts → Presentation × Presentation → Prop
  /-- Exceptional strip comparison at each isolated exceptional chart. -/
  exceptional_reading : ∀ {a b : ℝ} (strip : ExceptionalFlagStrip catalogue A a b),
    Nonempty (ExceptionalStripReading strip recut step (readsModel strip)
      (read a strip.left_nonexceptional) (read b strip.right_nonexceptional))

namespace CollisionCoverReadingSystem

variable {Presentation : Type*}

/-- Every `CollisionCoverReadingSystem` admits a finite model cover on any
subinterval `[a, b] ⊆ [0, 1]` with nonexceptional endpoints. -/
theorem exists_cover_on (sys : CollisionCoverReadingSystem catalogue A Presentation)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1)
    (hna : A.IsNonexceptional a) (hnb : A.IsNonexceptional b) :
    Nonempty (FiniteModelCoverOn catalogue A a b) :=
  exists_finite_model_cover_of_collision_faces sys.faces sys.ordinary sys.separated
    sys.models ha hab hb hna hnb

/-- Every `CollisionCoverReadingSystem` admits a finite model cover of `[0, 1]`. -/
theorem exists_full_cover (sys : CollisionCoverReadingSystem catalogue A Presentation) :
    Nonempty (FiniteModelCover catalogue A) :=
  sys.exists_cover_on le_rfl zero_le_one le_rfl
    (fun q => q.active.1.ne') (fun q => q.active.2.ne)

/-- Unifying endpoint comparison for `CollisionCoverReadingSystem`: any two
nonexceptional endpoints `0 ≤ a ≤ b ≤ 1` have step-equivalent readings, via an
explicit finite cover with time-ordered duplicate-free exceptional events. -/
theorem compare_endpoints (sys : CollisionCoverReadingSystem catalogue A Presentation)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1)
    (hna : A.IsNonexceptional a) (hnb : A.IsNonexceptional b) :
    Relation.EqvGen sys.step (sys.read a hna) (sys.read b hnb) := by
  obtain ⟨cover⟩ := sys.exists_cover_on ha hab hb hna hnb
  exact cover.compare sys.read sys.recut_le_step sys.regular_nearby sys.exceptional_reading

/-- Full-interval comparison between `s = 0` and `s = 1` from collision faces. -/
theorem compare_full (sys : CollisionCoverReadingSystem catalogue A Presentation) :
    Relation.EqvGen sys.step
      (sys.read 0 (fun q => q.active.1.ne'))
      (sys.read 1 (fun q => q.active.2.ne)) :=
  sys.compare_endpoints le_rfl zero_le_one le_rfl
    (fun q => q.active.1.ne') (fun q => q.active.2.ne)

end CollisionCoverReadingSystem

end FiniteModelCoverReading

/-! ### Section 2: Decorated Shell Readings, Endpoint Splicing & Shell Increments -/

section DecoratedShellAndSplice

variable {X : ClosedSmooth4} {H : FramedLink → Type} {o : X.Orientation}
  {c : SurfaceData X} {F G L K F' G' : Filling H X o c}
  {Φ Ψ : Diffeotopy (𝓡 4) ∞ X} {β : E4 → X} {collars : Set X}

/-- The identity diffeotopy realizes a stationary filling motion from any
filling to itself. -/
theorem realizesMotion_refl (F : Filling H X o c) :
    RealizesMotion F F (Diffeotopy.refl (𝓡 4) ∞ X) (Equiv.refl _) := by
  refine ⟨⟨∅, isCompact_empty, fun t x _ => Diffeotopy.refl_apply (t, x)⟩,
    fun _ => rfl, fun _ => Eventually.of_forall fun _ => by simp [Diffeotopy.final_refl], ?_, ?_⟩
  · simp [Diffeotopy.final_refl]
  · exact Eventually.of_forall fun _ => by simp [Diffeotopy.final_refl]

/-- Concatenating two realized filling motions always produces a time-collared
diffeotopy. -/
theorem realizesMotion_concat_isCollared {e : Fin F.n ≃ Fin G.n} {d : Fin G.n ≃ Fin L.n}
    (hΦ : RealizesMotion F G Φ e) (hΨ : RealizesMotion G L Ψ d) :
    RealizesMotion F L (Φ.concat Ψ le_rfl) (e.trans d) ∧
      (Φ.concat Ψ le_rfl).IsCollared :=
  ⟨hΦ.concat hΨ, Diffeotopy.isCollared_concat Φ Ψ le_rfl⟩

/-- Triple concatenation of realized filling motions preserves full defining
germs, dependent tags, and time-collar stationarity. -/
theorem realizesMotion_concat_three {Ω : Diffeotopy (𝓡 4) ∞ X}
    {e₁ : Fin F.n ≃ Fin G.n} {e₂ : Fin G.n ≃ Fin L.n} {e₃ : Fin L.n ≃ Fin K.n}
    (h₁ : RealizesMotion F G Φ e₁) (h₂ : RealizesMotion G L Ψ e₂)
    (h₃ : RealizesMotion L K Ω e₃) :
    RealizesMotion F K ((Φ.concat Ψ le_rfl).concat Ω le_rfl) ((e₁.trans e₂).trans e₃) ∧
      ((Φ.concat Ψ le_rfl).concat Ω le_rfl).IsCollared :=
  ⟨(h₁.concat h₂).concat h₃, Diffeotopy.isCollared_concat _ _ le_rfl⟩

/-- `RelativeBallIsotopic` is reflexive for any ball chart and protected set. -/
theorem relativeBallIsotopic_refl (β : E4 → X) (collars : Set X) (F : Filling H X o c) :
    RelativeBallIsotopic β collars F F :=
  ⟨Diffeotopy.refl (𝓡 4) ∞ X, Equiv.refl _, realizesMotion_refl F,
    fun t x _ => Diffeotopy.refl_apply (t, x),
    fun t x _ => Diffeotopy.refl_apply (t, x)⟩

/-- `RelativeBallIsotopic β collars` is an equivalence relation on fillings. -/
theorem relativeBallIsotopic_equivalence (β : E4 → X) (collars : Set X) :
    Equivalence (RelativeBallIsotopic (H := H) (o := o) (c := c) β collars) where
  refl := relativeBallIsotopic_refl β collars
  symm h := h.symm
  trans h₁ h₂ := h₁.trans h₂

/-- Splicing endpoint normalizations produces a `RelativeBallIsotopic` comparison
between the two normalized fillings (forgetting the explicit collared witness). -/
theorem relativeBallIsotopic_of_splice_endpoints
    (hF : RelativeBallIsotopic β collars F F')
    (hFG : RelativeBallIsotopic β collars F G)
    (hG : RelativeBallIsotopic β collars G G') :
    RelativeBallIsotopic β collars F' G' :=
  let ⟨Ω, w, hΩ, _, hball, hcol⟩ := hF.splice_endpoints hFG hG
  ⟨Ω, w, hΩ, hball, hcol⟩

/-- Splicing two consecutive relative ball motions with independent endpoint
normalizations yields a single collared ambient motion realizing the composite. -/
theorem splice_two_motions_endpoints
    (hF : RelativeBallIsotopic β collars F F')
    (hFG : RelativeBallIsotopic β collars F G)
    (hGL : RelativeBallIsotopic β collars G L)
    (hL : RelativeBallIsotopic β collars L G') :
    ∃ (Ω : Diffeotopy (𝓡 4) ∞ X) (w : Fin F'.n ≃ Fin G'.n),
      RealizesMotion F' G' Ω w ∧ Ω.IsCollared ∧
      (∀ t, ∀ x ∉ β '' ball (0 : E4) 1, Ω (t, x) = x) ∧
      ∀ t, ∀ x ∈ collars, Ω (t, x) = x :=
  hF.splice_endpoints (hFG.trans hGL) hL

/-- The carrier of `shellFilling F Φ s` is the image of `F.surface.carrier`
under the collared time slice of `Φ`. -/
theorem shellFilling_carrier (F : Filling H X o c) (Φ : Diffeotopy (𝓡 4) ∞ X) (s : ℝ) :
    let t : unitInterval := ⟨collaredSmoothTransition s, collaredSmoothTransition_mem s⟩
    (shellFilling F Φ s).surface.carrier = Φ.timeSlice t '' F.surface.carrier :=
  rfl

/-- The input-ball count of `shellFilling F Φ s` equals `F.n` at every time. -/
theorem shellFilling_n (F : Filling H X o c) (Φ : Diffeotopy (𝓡 4) ∞ X) (s : ℝ) :
    (shellFilling F Φ s).n = F.n :=
  rfl

/-- For `s ≤ 1 / 4`, the collared shell filling coincides in carrier, defining
map, charts, and tags with the initial filling `F`. -/
theorem shellFilling_stationary_left (F : Filling H X o c) (Φ : Diffeotopy (𝓡 4) ∞ X)
    {s : ℝ} (hs : s ≤ (1 / 4 : ℝ)) :
    (shellFilling F Φ s).surface.SameGerm F.surface ∧
      (∀ i y, (shellFilling F Φ s).chart i y = F.chart i y) ∧
      (∀ i, (shellFilling F Φ s).tag i = F.tag i) := by
  have ht0 : (⟨collaredSmoothTransition s, collaredSmoothTransition_mem s⟩ : unitInterval) = 0 :=
    Subtype.ext (collaredSmoothTransition_eq_zero_of_le hs)
  have hslice : Φ.timeSlice ⟨collaredSmoothTransition s, collaredSmoothTransition_mem s⟩ =
      Diffeomorph.refl (𝓡 4) X ∞ := by
    rw [ht0]
    exact Diffeotopy.timeSlice_zero Φ
  refine ⟨⟨?_, ?_⟩, fun i y => ?_, fun _ => rfl⟩
  · change Φ.timeSlice ⟨collaredSmoothTransition s, collaredSmoothTransition_mem s⟩ ''
      F.surface.carrier = F.surface.carrier
    rw [hslice]
    simp
  · refine Eventually.of_forall fun x => ?_
    change F.surface.f
      ((Φ.timeSlice ⟨collaredSmoothTransition s, collaredSmoothTransition_mem s⟩).symm x) =
      F.surface.f x
    rw [hslice]
    rfl
  · change Φ.timeSlice ⟨collaredSmoothTransition s, collaredSmoothTransition_mem s⟩ (F.chart i y) =
      F.chart i y
    rw [hslice]
    rfl

/-- For `3 / 4 ≤ s`, the collared shell filling coincides in carrier, defining
map, charts, and tags with the final moved filling `move F Φ`. -/
theorem shellFilling_stationary_right (F : Filling H X o c) (Φ : Diffeotopy (𝓡 4) ∞ X)
    {s : ℝ} (hs : (3 / 4 : ℝ) ≤ s) :
    (shellFilling F Φ s).surface.SameGerm (move F Φ).surface ∧
      (∀ i y, (shellFilling F Φ s).chart i y = (move F Φ).chart i y) ∧
      (∀ i, (shellFilling F Φ s).tag i = (move F Φ).tag i) := by
  have ht1 : (⟨collaredSmoothTransition s, collaredSmoothTransition_mem s⟩ : unitInterval) = 1 :=
    Subtype.ext (collaredSmoothTransition_eq_one_of_ge hs)
  have hslice : Φ.timeSlice ⟨collaredSmoothTransition s, collaredSmoothTransition_mem s⟩ =
      Φ.final := by
    rw [ht1]
    exact Φ.final_def.symm
  refine ⟨⟨?_, ?_⟩, fun i y => ?_, fun _ => rfl⟩
  · change Φ.timeSlice ⟨collaredSmoothTransition s, collaredSmoothTransition_mem s⟩ ''
      F.surface.carrier = Φ.final '' F.surface.carrier
    rw [hslice]
  · refine Eventually.of_forall fun x => ?_
    change F.surface.f
      ((Φ.timeSlice ⟨collaredSmoothTransition s, collaredSmoothTransition_mem s⟩).symm x) =
      F.surface.f (Φ.final.symm x)
    rw [hslice]
  · change Φ.timeSlice ⟨collaredSmoothTransition s, collaredSmoothTransition_mem s⟩ (F.chart i y) =
      Φ.final (F.chart i y)
    rw [hslice]

/-- In any protected ball chart, the shell filling at `s ≤ 1 / 4` is relatively
ball-isotopic to the initial filling `F`. -/
theorem relativeBallIsotopic_shellFilling_left (F : Filling H X o c)
    (Φ : Diffeotopy (𝓡 4) ∞ X) {s : ℝ} (hs : s ≤ (1 / 4 : ℝ)) :
    RelativeBallIsotopic β collars (shellFilling F Φ s) F := by
  obtain ⟨hgerm, hchart, htag⟩ := shellFilling_stationary_left F Φ hs
  exact RelativeBallIsotopic.of_sameGerm (Equiv.refl _) (fun i => (htag i).symm)
    (fun i => Eventually.of_forall fun y => (hchart i y).symm) hgerm

/-- In any protected ball chart, the shell filling at `3 / 4 ≤ s` is relatively
ball-isotopic to `move F Φ`. -/
theorem relativeBallIsotopic_shellFilling_right (F : Filling H X o c)
    (Φ : Diffeotopy (𝓡 4) ∞ X) {s : ℝ} (hs : (3 / 4 : ℝ) ≤ s) :
    RelativeBallIsotopic β collars (shellFilling F Φ s) (move F Φ) := by
  obtain ⟨hgerm, hchart, htag⟩ := shellFilling_stationary_right F Φ hs
  exact RelativeBallIsotopic.of_sameGerm (Equiv.refl _) (fun i => (htag i).symm)
    (fun i => Eventually.of_forall fun y => (hchart i y).symm) hgerm

/-- Any two cuts `a, b` of a ball-supported shell motion yield a symmetric
relative ball isotopy between `shellFilling F Φ a` and `shellFilling F Φ b`. -/
theorem relativeBallIsotopic_shellIncrement_symm (F : Filling H X o c)
    (Φ : Diffeotopy (𝓡 4) ∞ X)
    (outside : ∀ t x, x ∉ β '' ball 0 1 → Φ (t, x) = x)
    (fixed : ∀ t x, x ∈ collars → Φ (t, x) = x) (a b : ℝ) :
    RelativeBallIsotopic β collars (shellFilling F Φ b) (shellFilling F Φ a) :=
  relativeBallIsotopic_shellIncrement F Φ outside fixed b a

/-- Two independently normalized fillings at cuts `a` and `b` of a ball-
supported shell motion are relatively ball-isotopic via a collared motion. -/
theorem relativeBallIsotopic_shell_normalized (F : Filling H X o c)
    (Φ : Diffeotopy (𝓡 4) ∞ X)
    (outside : ∀ t x, x ∉ β '' ball 0 1 → Φ (t, x) = x)
    (fixed : ∀ t x, x ∈ collars → Φ (t, x) = x) {a b : ℝ} {G K : Filling H X o c}
    (left : RelativeBallIsotopic β collars (shellFilling F Φ a) G)
    (right : RelativeBallIsotopic β collars (shellFilling F Φ b) K) :
    RelativeBallIsotopic β collars G K :=
  let ⟨Ψ, e, hΨ, _, hout, hfix⟩ :=
    exists_collared_shell_comparison F Φ outside fixed left right
  ⟨Ψ, e, hΨ, hout, hfix⟩

/-- Chaining collared shell comparisons across an intermediate cut `m` with an
independent normalization at `m` still yields a collared ambient motion between
the outer normalized endpoints. -/
theorem exists_collared_shell_comparison_via_mid (F : Filling H X o c)
    (Φ : Diffeotopy (𝓡 4) ∞ X)
    (outside : ∀ t x, x ∉ β '' ball 0 1 → Φ (t, x) = x)
    (fixed : ∀ t x, x ∈ collars → Φ (t, x) = x) {a m b : ℝ}
    {G M₀ K : Filling H X o c}
    (left : RelativeBallIsotopic β collars (shellFilling F Φ a) G)
    (mid : RelativeBallIsotopic β collars (shellFilling F Φ m) M₀)
    (right : RelativeBallIsotopic β collars (shellFilling F Φ b) K) :
    ∃ (Ψ : Diffeotopy (𝓡 4) ∞ X) (e : Fin G.n ≃ Fin K.n),
      RealizesMotion G K Ψ e ∧ Ψ.IsCollared ∧
      (∀ t x, x ∉ β '' ball 0 1 → Ψ (t, x) = x) ∧
      ∀ t x, x ∈ collars → Ψ (t, x) = x := by
  have h1 : RelativeBallIsotopic β collars G M₀ :=
    relativeBallIsotopic_shell_normalized F Φ outside fixed left mid
  have h2 : RelativeBallIsotopic β collars M₀ K :=
    relativeBallIsotopic_shell_normalized F Φ outside fixed mid right
  exact (relativeBallIsotopic_refl β collars G).splice_endpoints (h1.trans h2)
    (relativeBallIsotopic_refl β collars K)

section ShellStripAlgebra

variable {P : Type*} {realizes realizes' : ℝ → P → Prop}
  {recut recut' step step' : P → P → Prop}
  {M : Type} [TopologicalSpace M] [ChartedSpace FlagSourcePlane M]
  {A : FlagFamily M} {catalogue : FlagModelCatalogue}

/-- Restricting a `RegularShellStripReading` to a closed subinterval
`[c, d] ⊆ [a, b]` retains cut realization and local recut constancy. -/
def regularShellStripReadingSub {a b c d : ℝ}
    (r : RegularShellStripReading realizes recut a b)
    (hac : a ≤ c) (hdb : d ≤ b) :
    RegularShellStripReading realizes recut c d where
  read t := r.read ⟨t.val, hac.trans t.property.1, t.property.2.trans hdb⟩
  nearby t := by
    let f : Icc c d → Icc a b :=
      fun u => ⟨u.val, hac.trans u.property.1, u.property.2.trans hdb⟩
    have hf : Continuous f := continuous_subtypeVal.subtype_mk _
    exact (hf.continuousAt (x := t)).eventually (r.nearby (f t))

/-- Enlarging the recut relation preserves a `RegularShellStripReading`. -/
def regularShellStripReadingMonoRecut {a b : ℝ}
    (r : RegularShellStripReading realizes recut a b) (hrecut : recut ≤ recut') :
    RegularShellStripReading realizes recut' a b where
  read := r.read
  nearby t := (r.nearby t).mono fun _ hu => Relation.EqvGen.mono hrecut _ _ hu

/-- Weakening the realization predicate preserves a `RegularShellStripReading`. -/
def regularShellStripReadingMonoRealizes {a b : ℝ}
    (r : RegularShellStripReading realizes recut a b)
    (hreal : ∀ s p, realizes s p → realizes' s p) :
    RegularShellStripReading realizes' recut a b where
  read t := ⟨(r.read t).val, hreal t.val _ (r.read t).property⟩
  nearby := r.nearby

/-- Any two points `x, y ∈ Icc a b` of a `RegularShellStripReading` have
recut-equivalent readings, not merely the two endpoints `a` and `b`. -/
theorem regularShellStripReading_compare_any {a b : ℝ}
    (r : RegularShellStripReading realizes recut a b) (x y : Icc a b) :
    Relation.EqvGen recut (r.read x).val (r.read y).val := by
  let _ : PreconnectedSpace (Icc a b) :=
    isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
  let f (t : Icc a b) : Quot recut := Quot.mk recut (r.read t).val
  have hloc : IsLocallyConstant f :=
    (IsLocallyConstant.iff_eventually_eq f).mpr fun t =>
      (r.nearby t).mono fun _ he => Quot.eqvGen_sound he
  exact Quot.eqvGen_exact (hloc.apply_eq_of_preconnectedSpace x y)

/-- Enlarging the step and recut relations preserves an
`ExceptionalShellStripReading`. -/
def exceptionalShellStripReadingMono {a b : ℝ}
    {strip : ExceptionalFlagStrip catalogue A a b}
    (r : ExceptionalShellStripReading realizes recut step strip)
    (hrecut : recut ≤ recut') (hstep : step ≤ step') :
    ExceptionalShellStripReading realizes recut' step' strip where
  left := r.left
  right := r.right
  readsModel := r.readsModel
  comparison :=
    exceptionalStripReadingMonoStep
      (exceptionalStripReadingMonoRecut r.comparison hrecut) hstep

/-- Independent endpoint recutting of an `ExceptionalShellStripReading` replaces
its two chosen endpoint presentations by any recut-equivalent realizations. -/
def exceptionalShellStripReadingRecutEnds {a b : ℝ}
    {strip : ExceptionalFlagStrip catalogue A a b}
    (r : ExceptionalShellStripReading realizes recut step strip)
    (left' : {p : P // realizes a p}) (right' : {p : P // realizes b p})
    (hl : Relation.EqvGen recut left'.val r.left.val)
    (hr : Relation.EqvGen recut right'.val r.right.val) :
    ExceptionalShellStripReading realizes recut step strip where
  left := left'
  right := right'
  readsModel := r.readsModel
  comparison := r.comparison.recutEnds hl hr

/-- Every `ExceptionalShellStripReading` compares its two endpoint realizations
under `Relation.EqvGen step` whenever `recut ≤ step`. -/
theorem exceptionalShellStripReading_compare {a b : ℝ}
    {strip : ExceptionalFlagStrip catalogue A a b}
    (r : ExceptionalShellStripReading realizes recut step strip) (hr : recut ≤ step) :
    Relation.EqvGen step r.left.val r.right.val :=
  r.comparison.comparison hr

/-- Across a `FiniteModelCoverOn`, any two prescribed endpoint realizations
`realizes a p` and `realizes b q` are related by `Relation.EqvGen step` using
independent regular and exceptional strip readings. -/
theorem cover_compare_prescribed_endpoints {a b : ℝ}
    (cover : FiniteModelCoverOn catalogue A a b) (hr : recut ≤ step)
    (join : ∀ t, A.IsNonexceptional t → ∀ {p q}, realizes t p → realizes t q →
      Relation.EqvGen recut p q)
    (ordinary : ∀ {l r : ℝ}, RegularFlagStrip A l r →
      RegularShellStripReading realizes recut l r)
    (exceptional : ∀ {l r : ℝ} (strip : ExceptionalFlagStrip catalogue A l r),
      ExceptionalShellStripReading realizes recut step strip)
    {p q : P} (hp : realizes a p) (hq : realizes b q) :
    Relation.EqvGen step p q := by
  obtain ⟨p₀, q₀, hp₀, hq₀, hchain⟩ :=
    cover.compare_independent hr join ordinary exceptional
  exact .trans _ _ _
    (Relation.EqvGen.mono hr _ _ (join a cover.left_nonexceptional hp hp₀))
    (.trans _ _ _ hchain
      (Relation.EqvGen.mono hr _ _ (join b cover.right_nonexceptional hq₀ hq)))

end ShellStripAlgebra

section DecoratedShellComparison

universe v

variable {M : Type} [TopologicalSpace M] [ChartedSpace FlagSourcePlane M]
  {A : FlagFamily M} {catalogue : FlagModelCatalogue}
  {S : Syntax.{0, v} (Filling H X o c)} {shell : ℝ → Filling H X o c}

/-- Compare ANY two realizations `D.realizes a p` and `D.realizes b q` across
a finite model cover, not just the canonical chosen readings `D.read`. -/
theorem decoratedShellReading_compare_any (D : DecoratedShellReading S A catalogue shell)
    {a b : ℝ} (cover : FiniteModelCoverOn catalogue A a b)
    {p q : S.Presentation} (hp : D.realizes a p) (hq : D.realizes b q) :
    Relation.EqvGen S.step p q :=
  cover_compare_prescribed_endpoints cover D.recut_step D.shared_cut
    D.regular D.exceptional hp hq

/-- Compare any two realizations on an arbitrary subinterval `[a, b] ⊆ [0, 1]`
with nonexceptional endpoints, automatically constructing the finite cover from
`D.generic` and `D.models`. -/
theorem decoratedShellReading_compare_interval
    (D : DecoratedShellReading S A catalogue shell)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1)
    (hna : A.IsNonexceptional a) (hnb : A.IsNonexceptional b)
    {p q : S.Presentation} (hp : D.realizes a p) (hq : D.realizes b q) :
    Relation.EqvGen S.step p q := by
  obtain ⟨cover⟩ := exists_finite_model_cover_on D.generic.ordinary_slice
    D.generic.finite_exceptional D.generic.separated_exceptional_times
    D.models ha hab hb hna hnb
  exact decoratedShellReading_compare_any D cover hp hq

/-- Full-interval comparison between any realizations at `s = 0` and `s = 1` for
a `DecoratedShellReading`. -/
theorem decoratedShellReading_compare_full
    (D : DecoratedShellReading S A catalogue shell)
    {p q : S.Presentation} (hp : D.realizes 0 p) (hq : D.realizes 1 q) :
    Relation.EqvGen S.step p q := by
  obtain ⟨cover⟩ := exists_finite_model_cover D.generic D.models
  exact decoratedShellReading_compare_any D cover hp hq

/-- Every presentation admitted by `D.realizes` at a nonexceptional cut
represents the actual shell filling and is recut-equivalent to `D.read`. -/
theorem decoratedShellReading_represents_and_recut
    (D : DecoratedShellReading S A catalogue shell)
    {s : ℝ} (hs : A.IsNonexceptional s) {p : S.Presentation} (hp : D.realizes s p) :
    S.represents p (shell s) ∧ Relation.EqvGen D.recut p (D.read s hs).val :=
  ⟨D.represents hp, D.shared_cut s hs hp (D.read s hs).property⟩

/-- Pillar 2 unifying package: couples a `DecoratedShellReading` for the actual
ambient shell motion `shellFilling F Φ` with ball-supported endpoint splicing
and collared shell increments (`DecoratedShellReading`, `RelativeEndpointSplice`,
`RelativeShellIncrement`). -/
structure DecoratedShellComparisonPackage
    (S : Syntax.{0, v} (Filling H X o c)) (A : FlagFamily M)
    (catalogue : FlagModelCatalogue) (F : Filling H X o c)
    (Φ : Diffeotopy (𝓡 4) ∞ X) (β : E4 → X) (collars : Set X) where
  /-- The shell motion is supported inside the reading ball. -/
  outside : ∀ t x, x ∉ β '' ball (0 : E4) 1 → Φ (t, x) = x
  /-- The shell motion fixes the protected collars pointwise. -/
  fixed : ∀ t x, x ∈ collars → Φ (t, x) = x
  /-- The decorated shell reading for `shellFilling F Φ`. -/
  reading : DecoratedShellReading S A catalogue (shellFilling F Φ)

namespace DecoratedShellComparisonPackage

variable {F : Filling H X o c} {Φ : Diffeotopy (𝓡 4) ∞ X}
  {β : E4 → X} {collars : Set X}

/-- On any subinterval `[a, b] ⊆ [0, 1]` with nonexceptional endpoints, the
package delivers simultaneously: (1) syntactic `S.step`-equivalence between
prescribed endpoint presentations, (2) representation of both actual shell
fillings, and (3) a relative ball isotopy between the shell fillings. -/
theorem compare_subinterval
    (pkg : DecoratedShellComparisonPackage S A catalogue F Φ β collars)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1)
    (hna : A.IsNonexceptional a) (hnb : A.IsNonexceptional b)
    {p q : S.Presentation} (hp : pkg.reading.realizes a p) (hq : pkg.reading.realizes b q) :
    Relation.EqvGen S.step p q ∧
      S.represents p (shellFilling F Φ a) ∧
      S.represents q (shellFilling F Φ b) ∧
      RelativeBallIsotopic β collars (shellFilling F Φ a) (shellFilling F Φ b) :=
  ⟨decoratedShellReading_compare_interval pkg.reading ha hab hb hna hnb hp hq,
    pkg.reading.represents hp,
    pkg.reading.represents hq,
    relativeBallIsotopic_shellIncrement F Φ pkg.outside pkg.fixed a b⟩

/-- Coupling the shell package with independent relative normalizations at `a`
and `b` yields both syntactic equivalence and a collared ambient `RealizesMotion`
between the two normalized endpoint fillings. -/
theorem compare_with_normalized_endpoints
    (pkg : DecoratedShellComparisonPackage S A catalogue F Φ β collars)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1)
    (hna : A.IsNonexceptional a) (hnb : A.IsNonexceptional b)
    {p q : S.Presentation} (hp : pkg.reading.realizes a p) (hq : pkg.reading.realizes b q)
    {G K : Filling H X o c}
    (left : RelativeBallIsotopic β collars (shellFilling F Φ a) G)
    (right : RelativeBallIsotopic β collars (shellFilling F Φ b) K) :
    Relation.EqvGen S.step p q ∧
      ∃ (Ψ : Diffeotopy (𝓡 4) ∞ X) (e : Fin G.n ≃ Fin K.n),
        RealizesMotion G K Ψ e ∧ Ψ.IsCollared ∧
        (∀ t x, x ∉ β '' ball 0 1 → Ψ (t, x) = x) ∧
        ∀ t x, x ∈ collars → Ψ (t, x) = x :=
  ⟨decoratedShellReading_compare_interval pkg.reading ha hab hb hna hnb hp hq,
    exists_collared_shell_comparison F Φ pkg.outside pkg.fixed left right⟩

end DecoratedShellComparisonPackage

end DecoratedShellComparison

end DecoratedShellAndSplice

/-! ### Section 3: Substitution Cuts, Transport, Regular Bands & Presentation Recuts -/

section SubstitutionAndRecut

section SurfaceRestrictAlgebra

variable {W : Type} {S T : SurfaceData W} {U V : Set W}

/-- Restricting a surface to `univ` leaves both carrier and defining map unchanged. -/
theorem restrictRegion_univ (S : SurfaceData W) :
    S.restrictRegion univ = S := by
  cases S with
  | mk carrier f =>
      simp [SurfaceData.restrictRegion]

/-- Restricting a surface to `∅` produces the empty carrier with the same defining map. -/
theorem restrictRegion_empty (S : SurfaceData W) :
    (S.restrictRegion ∅).carrier = ∅ := by
  simp [SurfaceData.restrictRegion]

/-- Iterated region restrictions compose to intersection of regions. -/
theorem restrictRegion_restrictRegion (S : SurfaceData W) (U V : Set W) :
    (S.restrictRegion U).restrictRegion V = S.restrictRegion (U ∩ V) := by
  simp [SurfaceData.restrictRegion, Set.inter_assoc]

/-- Region restriction is commutative in the two restricting regions. -/
theorem restrictRegion_comm (S : SurfaceData W) (U V : Set W) :
    (S.restrictRegion U).restrictRegion V = (S.restrictRegion V).restrictRegion U := by
  rw [restrictRegion_restrictRegion, restrictRegion_restrictRegion, Set.inter_comm]

/-- Full germ equality is preserved under restriction to any region. -/
theorem sameGerm_restrictRegion_of_sameGerm [TopologicalSpace W] (h : S.SameGerm T) (U : Set W) :
    (S.restrictRegion U).SameGerm (T.restrictRegion U) :=
  ⟨congrArg (· ∩ U) h.1, h.2.filter_mono (nhdsSet_mono inter_subset_left)⟩

/-- Germ equality on a larger region `U` restricts to germ equality on every
subregion `V ⊆ U`. -/
theorem sameGerm_restrictRegion_mono [TopologicalSpace W]
    (h : (S.restrictRegion U).SameGerm (T.restrictRegion U))
    (hVU : V ⊆ U) : (S.restrictRegion V).SameGerm (T.restrictRegion V) := by
  have hcar : S.carrier ∩ V = T.carrier ∩ V := by
    calc
      S.carrier ∩ V = (S.carrier ∩ U) ∩ V := by
        rw [Set.inter_assoc, Set.inter_eq_right.mpr hVU]
      _ = (T.carrier ∩ U) ∩ V := congrArg (· ∩ V) h.1
      _ = T.carrier ∩ V := by
        rw [Set.inter_assoc, Set.inter_eq_right.mpr hVU]
  refine ⟨hcar, h.2.filter_mono (nhdsSet_mono ?_)⟩
  exact Set.inter_subset_inter_right S.carrier hVU

/-- Mapping a surface by a bijection commutes with region restriction via
preimage on the restricting set. -/
theorem restrictRegion_map_equiv {W' : Type} (S : SurfaceData W) (e : W ≃ W')
    (U : Set W') :
    (S.map e).restrictRegion U = (S.restrictRegion (e ⁻¹' U)).map e := by
  cases S with
  | mk carrier f =>
      simp only [SurfaceData.restrictRegion, SurfaceData.map, Set.image_inter_preimage]

/-- Full germ equality on a region `U` implies equality of manifold differentials
at every carrier point inside `U`. -/
theorem mfderiv_eq_of_sameGerm_restrictRegion [TopologicalSpace W] [ChartedSpace E4 W]
    (h : (S.restrictRegion U).SameGerm (T.restrictRegion U))
    {x : W} (hxS : x ∈ S.carrier) (hxU : x ∈ U) :
    mfderiv (𝓡 4) 𝓘(ℝ, E2) S.f x = mfderiv (𝓡 4) 𝓘(ℝ, E2) T.f x :=
  h.mfderiv_eq ⟨hxS, hxU⟩

end SurfaceRestrictAlgebra

section SubstitutionLocalityAndBands

variable {X : ClosedSmooth4} {H : FramedLink → Type} {o : X.Orientation}
  {c : SurfaceData X} {F F' : Filling H X o c} {i : Fin F.n}
  {G : BallFilling H (F.link i)}
  {N : Type} [NormedAddCommGroup N] [NormedSpace ℝ N]
  [FiniteDimensional ℝ N] [Nontrivial N]

/-- Substitution off a region preserves the carrier on every subregion `V ⊆ U`. -/
theorem isSubst_carrier_inter_subset (h : F.IsSubst i G F') {U V : Set X}
    (hd : Disjoint (F.chart i '' closedBall (0 : E4) 1) U) (hVU : V ⊆ U) :
    F'.surface.carrier ∩ V = F.surface.carrier ∩ V :=
  h.carrier_inter_eq (hd.mono_right hVU)

/-- Substitution off a region preserves the complete defining germ on every
subregion `V ⊆ U`. -/
theorem isSubst_sameGerm_restrictRegion_subset (h : F.IsSubst i G F') {U V : Set X}
    (hd : Disjoint (F.chart i '' closedBall (0 : E4) 1) U) (hVU : V ⊆ U) :
    (F.surface.restrictRegion V).SameGerm (F'.surface.restrictRegion V) :=
  h.sameGerm_restrictRegion (hd.mono_right hVU)

/-- Substitution off a region preserves both carrier membership and the normal
differential `mfderiv` at every point in that region. -/
theorem isSubst_mfderiv_eq_on_disjoint (h : F.IsSubst i G F') {U : Set X}
    (hd : Disjoint (F.chart i '' closedBall (0 : E4) 1) U)
    {x : X} (hx : x ∈ F.surface.carrier) (hxU : x ∈ U) :
    x ∈ F'.surface.carrier ∧
      mfderiv (𝓡 4) 𝓘(ℝ, E2) F.surface.f x = mfderiv (𝓡 4) 𝓘(ℝ, E2) F'.surface.f x := by
  have hgerm := h.sameGerm_restrictRegion hd
  have hx' : x ∈ (F'.surface.restrictRegion U).carrier := hgerm.1 ▸ ⟨hx, hxU⟩
  exact ⟨hx'.1, hgerm.mfderiv_eq ⟨hx, hxU⟩⟩

omit [FiniteDimensional ℝ N] [Nontrivial N] in
/-- On any region disjoint from the substituted closed ball, joint transversality
with any smooth map `normal : X → N` is invariant under substitution. -/
theorem isSubst_transverse_iff_of_disjoint (h : F.IsSubst i G F') {U : Set X}
    (hd : Disjoint (F.chart i '' closedBall (0 : E4) 1) U)
    (normal : X → N) {x : X} (hx : x ∈ F.surface.carrier) (hxU : x ∈ U) :
    Function.Surjective ((mfderiv (𝓡 4) 𝓘(ℝ, E2) F.surface.f x).prod
        (mfderiv (𝓡 4) 𝓘(ℝ, N) normal x)) ↔
      Function.Surjective ((mfderiv (𝓡 4) 𝓘(ℝ, E2) F'.surface.f x).prod
        (mfderiv (𝓡 4) 𝓘(ℝ, N) normal x)) := by
  rw [(isSubst_mfderiv_eq_on_disjoint h hd hx hxU).2]
  exact Iff.rfl

/-- Clearance of all substituted closed balls is downward-closed in the cut set. -/
theorem isSubst_balls_disjoint_subset (h : F.IsSubst i G F') (hG : G.IsInUnitBall)
    {cut cut' : Set X} (hsub : cut' ⊆ cut)
    (hclear : ∀ j, Disjoint (F.chart j '' closedBall (0 : E4) 1) cut) :
    ∀ j, Disjoint (F'.chart j '' closedBall (0 : E4) 1) cut' :=
  fun j => (h.balls_disjoint hG hclear j).mono_right hsub

/-- Simultaneous transport of a substitution off a region `U` preserves carrier
intersection, complete framed germ, and clearance of all substituted balls. -/
theorem isSubst_move_locality (h : F.IsSubst i G F') (hG : G.IsInUnitBall)
    (Φ : Diffeotopy (𝓡 4) ∞ X) {U : Set X}
    (hclear : ∀ j, Disjoint ((move F Φ).chart j '' closedBall (0 : E4) 1) U) :
    (move F Φ).IsSubst i G (move F' Φ) ∧
      (∀ j, Disjoint ((move F' Φ).chart j '' closedBall (0 : E4) 1) U) ∧
      ((move F Φ).surface.restrictRegion U).SameGerm
        ((move F' Φ).surface.restrictRegion U) := by
  have hs := isSubst_move h Φ
  exact ⟨hs, hs.balls_disjoint hG hclear, hs.sameGerm_restrictRegion (hclear i)⟩

/-- Transporting a substitution off a regular ambient cut `height ⁻¹' {0}`
additionally identifies the normal differentials of both moved fillings at
every carrier point on the cut. -/
theorem exists_isSubst_move_off_cut_with_mfderiv (h : F.IsSubst i G F')
    (hG : G.IsInUnitBall) (height : X → ℝ) (hh : ContMDiff (𝓡 4) 𝓘(ℝ) ∞ height)
    (hr : ∀ x, height x = 0 → mfderiv (𝓡 4) 𝓘(ℝ) height x ≠ 0) :
    ∃ Φ : Diffeotopy (𝓡 4) ∞ X,
      F.Isotopic (move F Φ) ∧ F'.Isotopic (move F' Φ) ∧
      (move F Φ).IsSubst i G (move F' Φ) ∧
      (∀ j, Disjoint ((move F Φ).chart j '' closedBall (0 : E4) 1) (height ⁻¹' {0})) ∧
      (∀ j, Disjoint ((move F' Φ).chart j '' closedBall (0 : E4) 1) (height ⁻¹' {0})) ∧
      ((move F Φ).surface.restrictRegion (height ⁻¹' {0})).SameGerm
        ((move F' Φ).surface.restrictRegion (height ⁻¹' {0})) ∧
      (∀ x ∈ (move F Φ).surface.carrier, height x = 0 →
        x ∈ (move F' Φ).surface.carrier ∧
          mfderiv (𝓡 4) 𝓘(ℝ, E2) (move F Φ).surface.f x =
            mfderiv (𝓡 4) 𝓘(ℝ, E2) (move F' Φ).surface.f x) := by
  obtain ⟨Φ, hF, hF', hs, hc₁, hc₂, hgerm⟩ := exists_isSubst_move_off_cut h hG height hh hr
  refine ⟨Φ, hF, hF', hs, hc₁, hc₂, hgerm, fun x hx h0 => ?_⟩
  exact isSubst_mfderiv_eq_on_disjoint hs (hc₁ i) hx h0

/-- Packaged common regular band for an actual unit-ball substitution
(`SubstitutionCuts`, `SubstitutionTransport`, `SubstitutionBands`), bundling
the simultaneous ambient motion, positive-width normal band, ball clearance on
both sides, full framed germ equality, and double-sided sheet transversality. -/
structure CommonSubstitutionBand (F F' : Filling H X o c) (i : Fin F.n)
    (G : BallFilling H (F.link i)) (normal : X → N) (a : N) (r : ℝ) where
  /-- The simultaneous ambient diffeotopy transporting both fillings. -/
  motion : Diffeotopy (𝓡 4) ∞ X
  isotopic_src : F.Isotopic (move F motion)
  isotopic_dst : F'.Isotopic (move F' motion)
  isSubst_moved : (move F motion).IsSubst i G (move F' motion)
  /-- Center of the common regular normal band. -/
  center : N
  center_mem : center ∈ ball a r
  /-- Positive width radius of the common regular normal band. -/
  radius : ℝ
  radius_pos : 0 < radius
  /-- Every value in the band is an ambient regular value of `normal`. -/
  regular_values : ∀ t ∈ closedBall center radius, IsRegularValue (𝓡 4) 𝓘(ℝ, N) normal t
  /-- All original closed balls avoid the band. -/
  clear_src : ∀ j, Disjoint ((move F motion).chart j '' closedBall (0 : E4) 1)
    (normal ⁻¹' closedBall center radius)
  /-- All substituted closed balls avoid the band. -/
  clear_dst : ∀ j, Disjoint ((move F' motion).chart j '' closedBall (0 : E4) 1)
    (normal ⁻¹' closedBall center radius)
  /-- Both moved fillings share the exact complete framed germ on the band. -/
  sameGerm_band : ((move F motion).surface.restrictRegion
      (normal ⁻¹' closedBall center radius)).SameGerm
    ((move F' motion).surface.restrictRegion (normal ⁻¹' closedBall center radius))
  /-- Joint transversality of `move F motion` with `normal` throughout the band. -/
  transverse_src : ∀ x ∈ (move F motion).surface.carrier,
    x ∈ normal ⁻¹' closedBall center radius →
      Function.Surjective ((mfderiv (𝓡 4) 𝓘(ℝ, E2) (move F motion).surface.f x).prod
        (mfderiv (𝓡 4) 𝓘(ℝ, N) normal x))
  /-- Joint transversality of `move F' motion` with `normal` throughout the band. -/
  transverse_dst : ∀ x ∈ (move F' motion).surface.carrier,
    x ∈ normal ⁻¹' closedBall center radius →
      Function.Surjective ((mfderiv (𝓡 4) 𝓘(ℝ, E2) (move F' motion).surface.f x).prod
        (mfderiv (𝓡 4) 𝓘(ℝ, N) normal x))

namespace CommonSubstitutionBand

/-- The ambient preimage band `normal ⁻¹' closedBall center radius`. -/
def band {normal : X → N} {a : N} {r : ℝ}
    (B : CommonSubstitutionBand F F' i G normal a r) : Set X :=
  normal ⁻¹' closedBall B.center B.radius

/-- Every actual unit-ball substitution admits a `CommonSubstitutionBand` near
any prescribed normal value `a` within any radius `r > 0`. -/
theorem exists_of_isSubst (h : F.IsSubst i G F') (hG : G.IsInUnitBall)
    (normal : X → N) (hn : ContMDiff (𝓡 4) 𝓘(ℝ, N) ∞ normal)
    (a : N) {r : ℝ} (hr : 0 < r) :
    Nonempty (CommonSubstitutionBand F F' i G normal a r) := by
  obtain ⟨Φ, hF, hF', hs, b, hb, ε, hε, hreg, hc₁, hc₂, hgerm, ht₁, ht₂⟩ :=
    exists_isSubst_move_regularCutNeighborhood h hG normal hn a hr
  exact ⟨⟨Φ, hF, hF', hs, b, hb, ε, hε, hreg, hc₁, hc₂, hgerm, ht₁, ht₂⟩⟩

omit [FiniteDimensional ℝ N] [Nontrivial N] in
/-- Both moved fillings have identical carriers inside `B.band`. -/
theorem carrier_inter_band_eq {normal : X → N} {a : N} {r : ℝ}
    (B : CommonSubstitutionBand F F' i G normal a r) :
    (move F' B.motion).surface.carrier ∩ B.band =
      (move F B.motion).surface.carrier ∩ B.band :=
  B.sameGerm_band.1.symm

omit [FiniteDimensional ℝ N] [Nontrivial N] in
/-- Both moved fillings have identical normal differentials at every carrier
point in `B.band`. -/
theorem mfderiv_eq_on_band {normal : X → N} {a : N} {r : ℝ}
    (B : CommonSubstitutionBand F F' i G normal a r) {x : X}
    (hx : x ∈ (move F B.motion).surface.carrier) (hxb : x ∈ B.band) :
    mfderiv (𝓡 4) 𝓘(ℝ, E2) (move F B.motion).surface.f x =
      mfderiv (𝓡 4) 𝓘(ℝ, E2) (move F' B.motion).surface.f x :=
  B.sameGerm_band.mfderiv_eq ⟨hx, hxb⟩

/-- Shrinking a `CommonSubstitutionBand` to any contained positive-radius
closed ball `closedBall b' ε' ⊆ closedBall B.center B.radius` preserves all
band regularity, ball clearance, framed germ, and transversality properties. -/
def shrink {normal : X → N} {a : N} {r : ℝ}
    (B : CommonSubstitutionBand F F' i G normal a r)
    {b' : N} {ε' : ℝ} (hb' : b' ∈ ball a r) (hε' : 0 < ε')
    (hsub : closedBall b' ε' ⊆ closedBall B.center B.radius) :
    CommonSubstitutionBand F F' i G normal a r where
  motion := B.motion
  isotopic_src := B.isotopic_src
  isotopic_dst := B.isotopic_dst
  isSubst_moved := B.isSubst_moved
  center := b'
  center_mem := hb'
  radius := ε'
  radius_pos := hε'
  regular_values t ht := B.regular_values t (hsub ht)
  clear_src j := (B.clear_src j).mono_right (preimage_mono hsub)
  clear_dst j := (B.clear_dst j).mono_right (preimage_mono hsub)
  sameGerm_band := sameGerm_restrictRegion_mono B.sameGerm_band (preimage_mono hsub)
  transverse_src x hx hxb := B.transverse_src x hx (hsub hxb)
  transverse_dst x hx hxb := B.transverse_dst x hx (hsub hxb)

omit [FiniteDimensional ℝ N] [Nontrivial N] in
/-- Extracting the central fiber `normal ⁻¹' {B.center}` of a common
substitution band gives a single ambient regular cut clear of all balls where
both moved fillings share the complete framed germ and joint transversality. -/
theorem center_fiber_regular_cut {normal : X → N} {a : N} {r : ℝ}
    (B : CommonSubstitutionBand F F' i G normal a r) :
    let cut := normal ⁻¹' {B.center}
    IsRegularValue (𝓡 4) 𝓘(ℝ, N) normal B.center ∧
      (∀ j, Disjoint ((move F B.motion).chart j '' closedBall (0 : E4) 1) cut) ∧
      (∀ j, Disjoint ((move F' B.motion).chart j '' closedBall (0 : E4) 1) cut) ∧
      ((move F B.motion).surface.restrictRegion cut).SameGerm
        ((move F' B.motion).surface.restrictRegion cut) ∧
      (∀ x ∈ (move F B.motion).surface.carrier, x ∈ cut →
        Function.Surjective ((mfderiv (𝓡 4) 𝓘(ℝ, E2) (move F B.motion).surface.f x).prod
          (mfderiv (𝓡 4) 𝓘(ℝ, N) normal x))) ∧
      (∀ x ∈ (move F' B.motion).surface.carrier, x ∈ cut →
        Function.Surjective ((mfderiv (𝓡 4) 𝓘(ℝ, E2) (move F' B.motion).surface.f x).prod
          (mfderiv (𝓡 4) 𝓘(ℝ, N) normal x))) := by
  have hmem : B.center ∈ closedBall B.center B.radius := mem_closedBall_self B.radius_pos.le
  have hsub : normal ⁻¹' {B.center} ⊆ B.band :=
    preimage_mono (singleton_subset_iff.mpr hmem)
  exact ⟨B.regular_values B.center hmem,
    fun j => (B.clear_src j).mono_right hsub,
    fun j => (B.clear_dst j).mono_right hsub,
    sameGerm_restrictRegion_mono B.sameGerm_band hsub,
    fun x hx hxc => B.transverse_src x hx (hsub hxc),
    fun x hx hxc => B.transverse_dst x hx (hsub hxc)⟩

end CommonSubstitutionBand

end SubstitutionLocalityAndBands

section PresentationRecutAlgebra

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {S T S' T' S'' T'' : SurfaceData (SlabSpace V)} {C : Set (SlabSpace V)}

/-- The final diffeomorphism of a `RelativeSlabRealization` preserves height
at every point of `SlabSpace V`. -/
theorem relativeSlabRealization_final_height (r : RelativeSlabRealization S T C)
    (p : SlabSpace V) : (r.motion.final p).1 = p.1 := by
  simpa only [Diffeotopy.final_apply] using r.height 1 p

/-- The inverse final diffeomorphism of a `RelativeSlabRealization` also
preserves height at every point of `SlabSpace V`. -/
theorem relativeSlabRealization_final_symm_height (r : RelativeSlabRealization S T C)
    (p : SlabSpace V) : (r.motion.final.symm p).1 = p.1 := by
  have h := relativeSlabRealization_final_height r (r.motion.final.symm p)
  simpa only [Diffeomorph.apply_symm_apply] using h.symm

/-- Restricting a `RelativeSlabRealization` to any set of heights leaves its
compact ambient support unchanged. -/
theorem relativeSlabRealization_restrictLevels_support
    (r : RelativeSlabRealization S T C) (levels : Set ℝ) :
    (r.restrictLevels levels).support = r.support :=
  rfl

/-- Iterated height restrictions of a `RelativeSlabRealization` retain the
identical ambient motion and produce the intersection-restricted surface. -/
theorem relativeSlabRealization_restrictLevels_nested_germ
    (r : RelativeSlabRealization S T C) (L₁ L₂ : Set ℝ) :
    ((r.restrictLevels L₁).restrictLevels L₂).motion = (r.restrictLevels (L₁ ∩ L₂)).motion ∧
      ((S.restrictRegion (Prod.fst ⁻¹' L₁)).restrictRegion (Prod.fst ⁻¹' L₂)) =
        S.restrictRegion (Prod.fst ⁻¹' (L₁ ∩ L₂)) :=
  ⟨rfl, by rw [restrictRegion_restrictRegion, Set.preimage_inter]⟩

/-- Comparing two realizations of matching framed bands is symmetric: swapping
the two realizations produces a collared comparison in the reverse direction. -/
def relativeSlabRealizationCompareSymm
    (r : RelativeSlabRealization S T C) (s : RelativeSlabRealization S' T' C)
    (h : T.SameGerm T') : RelativeSlabRealization S' S C :=
  s.compare r h.symm

/-- The symmetric comparison `relativeSlabRealizationCompareSymm` has
collared motion and support `s.support ∪ r.support`. -/
theorem relativeSlabRealization_compare_symm_isCollared
    (r : RelativeSlabRealization S T C) (s : RelativeSlabRealization S' T' C)
    (h : T.SameGerm T') :
    (relativeSlabRealizationCompareSymm r s h).motion.IsCollared ∧
      (relativeSlabRealizationCompareSymm r s h).support = s.support ∪ r.support :=
  ⟨s.compare_isCollared r h.symm, rfl⟩

/-- Transitive comparison across three realizations sharing equivalent target
framed germs yields a collared realization from `S` to `S''`. -/
def relativeSlabRealizationCompareTrans
    (r : RelativeSlabRealization S T C) (u : RelativeSlabRealization S'' T'' C)
    (h₁ : T.SameGerm T') (h₂ : T'.SameGerm T'') :
    RelativeSlabRealization S S'' C :=
  r.compare u (h₁.trans h₂)

/-- If two realizations of equivalent framed bands both have supports disjoint
from `S.carrier`, then the two source surfaces themselves share the exact same
framed germ. -/
theorem relativeSlabRealization_sameGerm_of_disjoint_union
    (r : RelativeSlabRealization S T C) (s : RelativeSlabRealization S' T' C)
    (h : T.SameGerm T') (hr : Disjoint S.carrier r.support)
    (hs : Disjoint S.carrier s.support) : S.SameGerm S' :=
  (r.compare s h).sameGerm_of_disjoint_support (Set.disjoint_union_right.mpr ⟨hr, hs⟩)

/-- Comparing two realizations on a common height subset always produces a
time-collared ambient comparison. -/
theorem relativeSlabRealization_compareOnCommonBand_isCollared
    {M : Type*} {e : M → SlabSpace V} {f : M → ℝ} {normal : SlabSpace V → E2}
    {a b c d : ℝ}
    (r : RelativeSlabRealization S (embeddedSlab e normal f a b) C)
    (s : RelativeSlabRealization S' (embeddedSlab e normal f c d) C)
    (height : ∀ x, (e x).1 = f x) (levels : Set ℝ)
    (hr : levels ⊆ Icc a b) (hs : levels ⊆ Icc c d) :
    (r.compareOnCommonBand s height levels hr hs).motion.IsCollared :=
  (r.restrictLevels levels).compare_isCollared (s.restrictLevels levels) _

/-- Every `CollaredSlabRealization` on `[a, b]` has a uniform open stationary
height collar around the lower cut `a`. -/
theorem collaredSlabRealization_fixed_near_left {a b : ℝ}
    (r : CollaredSlabRealization S T C a b) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t p, p.1 ∈ ball a δ → r.val.motion (t, p) = p := by
  refine r.val.fixed_near_height ?_
  rintro ⟨p, hp, hpa⟩
  have hlt : a < p.1 := (r.property.support hp).1
  linarith

/-- Every `CollaredSlabRealization` on `[a, b]` has a uniform open stationary
height collar around the upper cut `b`. -/
theorem collaredSlabRealization_fixed_near_right {a b : ℝ}
    (r : CollaredSlabRealization S T C a b) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t p, p.1 ∈ ball b δ → r.val.motion (t, p) = p := by
  refine r.val.fixed_near_height ?_
  rintro ⟨p, hp, hpb⟩
  have hlt : p.1 < b := (r.property.support hp).2
  linarith

/-- Every `CollaredSlabRealization` on `[a, b]` admits a single positive collar
width `δ > 0` on which the ambient motion is stationary near BOTH endpoints `a`
and `b`. -/
theorem collaredSlabRealization_fixed_near_both_endpoints {a b : ℝ}
    (r : CollaredSlabRealization S T C a b) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t p, (p.1 ∈ ball a δ ∨ p.1 ∈ ball b δ) →
      r.val.motion (t, p) = p := by
  obtain ⟨δ₁, hδ₁, h₁⟩ := collaredSlabRealization_fixed_near_left r
  obtain ⟨δ₂, hδ₂, h₂⟩ := collaredSlabRealization_fixed_near_right r
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun t p hp => hp.elim
    (fun ha => h₁ t p (ball_subset_ball (min_le_left _ _) ha))
    (fun hb => h₂ t p (ball_subset_ball (min_le_right _ _) hb))⟩

/-- Two adjacent collared realizations on `[a, m]` and `[m, b]` realizing the
same embedded slab agree in full framed germ at their shared cut height `{m}`. -/
theorem collaredSlabRealization_sameGerm_at_shared_cut
    {M : Type*} {e : M → SlabSpace V} {f : M → ℝ} {normal : SlabSpace V → E2}
    {a m b : ℝ} (ham : a ≤ m) (hmb : m ≤ b)
    (r : CollaredSlabRealization S (embeddedSlab e normal f a m) C a m)
    (s : CollaredSlabRealization S' (embeddedSlab e normal f m b) C m b)
    (height : ∀ x, (e x).1 = f x) :
    (S.restrictRegion (Prod.fst ⁻¹' {m})).SameGerm
      (S'.restrictRegion (Prod.fst ⁻¹' {m})) :=
  r.sameGerm_onCommonCuts s height {m}
    (singleton_subset_iff.mpr ⟨ham, le_rfl⟩)
    (singleton_subset_iff.mpr ⟨le_rfl, hmb⟩)
    (disjoint_singleton_left.mpr fun hm => lt_irrefl m hm.2)
    (disjoint_singleton_left.mpr fun hm => lt_irrefl m hm.1)

/-- Two collared realizations of the same embedded band `[a, b]` agree in full
framed germ at both endpoints `{a, b}` simultaneously. -/
theorem collaredSlabRealization_sameGerm_at_endpoints
    {M : Type*} {e : M → SlabSpace V} {f : M → ℝ} {normal : SlabSpace V → E2}
    {a b : ℝ} (hab : a ≤ b)
    (r : CollaredSlabRealization S (embeddedSlab e normal f a b) C a b)
    (s : CollaredSlabRealization S' (embeddedSlab e normal f a b) C a b)
    (height : ∀ x, (e x).1 = f x) :
    (S.restrictRegion (Prod.fst ⁻¹' ({a, b} : Set ℝ))).SameGerm
      (S'.restrictRegion (Prod.fst ⁻¹' ({a, b} : Set ℝ))) := by
  have hsub : ({a, b} : Set ℝ) ⊆ Icc a b := fun x hx =>
    hx.elim (fun h => h.symm ▸ ⟨le_rfl, hab⟩) (fun h => h.symm ▸ ⟨hab, le_rfl⟩)
  have hdisj : Disjoint ({a, b} : Set ℝ) (Ioo a b) :=
    Set.disjoint_left.mpr fun x hx hxoo =>
      hx.elim (fun h => lt_irrefl a (h ▸ hxoo.1)) (fun h => lt_irrefl b (h ▸ hxoo.2))
  exact r.sameGerm_onCommonCuts s height {a, b} hsub hsub hdisj hdisj

section CollaredFlagSliceComparison

variable {M : Type*} [TopologicalSpace M] [ChartedSpace FlagSourcePlane M]
  [IsManifold (𝓘(ℝ, FlagSourcePlane)) ∞ M] [T2Space M]
  {A : FlagFamily M} {s : ℝ} {R : Type*} [CommRing R] {P : Gl2.Pigments R}
  {k Label : Type*} {T : LocalTemplates P k Label} {C₀ : Type}
  {B : DiagramBoundary C₀} {G : MovieTrace T FlagProjectionSpace}
  {a b lo hi lo₁ hi₁ lo₂ hi₂ : ℝ}
  {D E D₁ E₁ D₂ E₂ : FramedDiagram P k B}
  {normal : SlabSpace FlagProjectionSpace → E2}
  {collars : Set FlagProjectionSpace}
  {trace : SurfaceData (SlabSpace FlagProjectionSpace)}

omit [IsManifold (𝓘(ℝ, FlagSourcePlane)) ∞ M] [T2Space M] in
/-- `CollaredFlagSlice.compareSupplied` always produces a time-collared
relative slab realization on the selected common height levels. -/
theorem collaredFlagSlice_compareSupplied_isCollared
    (g : CollaredFlagSlice A s G normal collars lo hi D E)
    (r : RelativeSlabRealization trace
      (embeddedSlab (A.slabEmbedding s) normal (A.height s) a b) (univ ×ˢ collars))
    (levels : Set ℝ) (hr : levels ⊆ Icc a b) (hg : levels ⊆ Icc lo hi) :
    (g.compareSupplied r levels hr hg).motion.IsCollared :=
  relativeSlabRealization_compareOnCommonBand_isCollared r g.realize.val
    (fun _ => rfl) levels hr hg

/-- Two collared flag-slice readings `g₁, g₂` of the same slice `(A, s)` on
potentially different bands `[lo₁, hi₁]` and `[lo₂, hi₂]` compare by a collared
height-preserving relative realization on any common height subset. -/
def collaredFlagSliceCompareTwo
    (g₁ : CollaredFlagSlice A s G normal collars lo₁ hi₁ D₁ E₁)
    (g₂ : CollaredFlagSlice A s G normal collars lo₂ hi₂ D₂ E₂)
    (levels : Set ℝ) (h₁ : levels ⊆ Icc lo₁ hi₁) (h₂ : levels ⊆ Icc lo₂ hi₂) :
    RelativeSlabRealization
      ((G.trace lo₁ hi₁ g₁.readMovie).restrictRegion (Prod.fst ⁻¹' levels))
      ((G.trace lo₂ hi₂ g₂.readMovie).restrictRegion (Prod.fst ⁻¹' levels))
      (univ ×ˢ collars) :=
  g₂.compareSupplied g₁.realize.val levels h₁ h₂

omit [IsManifold (𝓘(ℝ, FlagSourcePlane)) ∞ M] [T2Space M] in
/-- Two collared flag-slice readings of the same slice `(A, s)` on adjacent
bands `[lo, m]` and `[m, hi]` share the exact complete framed germ at their
common cut height `{m}`. -/
theorem collaredFlagSlice_sameGerm_at_shared_cut {m : ℝ} (hlm : lo ≤ m) (hmh : m ≤ hi)
    (g₁ : CollaredFlagSlice A s G normal collars lo m D₁ E₁)
    (g₂ : CollaredFlagSlice A s G normal collars m hi D₂ E₂) :
    ((G.trace lo m g₁.readMovie).restrictRegion (Prod.fst ⁻¹' {m})).SameGerm
      ((G.trace m hi g₂.readMovie).restrictRegion (Prod.fst ⁻¹' {m})) :=
  collaredSlabRealization_sameGerm_at_shared_cut hlm hmh g₁.realize g₂.realize
    (fun _ => rfl)

end CollaredFlagSliceComparison

/-- Pillar 3 unifying package: couples a `CommonSubstitutionBand` for an actual
unit-ball substitution (`SubstitutionCuts`, `SubstitutionTransport`,
`SubstitutionBands`) with collared flag-slice realizations and height-preserving
presentation recuts (`FiniteModelReading`, `PresentationRecut`). -/
structure SubstitutionRecutBandSystem
    {X : ClosedSmooth4} {H : FramedLink → Type} {o : X.Orientation}
    {c : SurfaceData X} (F F' : Filling H X o c) (i : Fin F.n)
    (G : BallFilling H (F.link i))
    {N : Type} [NormedAddCommGroup N] [NormedSpace ℝ N]
    [FiniteDimensional ℝ N] [Nontrivial N]
    (normal : X → N) (a : N) (r : ℝ)
    {M : Type*} [TopologicalSpace M] [ChartedSpace FlagSourcePlane M]
    [IsManifold (𝓘(ℝ, FlagSourcePlane)) ∞ M] [T2Space M]
    (A : FlagFamily M) (s : ℝ)
    {R : Type*} [CommRing R] {P : Gl2.Pigments R} {k Label : Type*}
    {T : LocalTemplates P k Label} {C₀ : Type} {B : DiagramBoundary C₀}
    (tr : MovieTrace T FlagProjectionSpace)
    (sliceNormal : SlabSpace FlagProjectionSpace → E2)
    (collars : Set FlagProjectionSpace) (lo m hi : ℝ)
    (D₁ E₁ D₂ E₂ : FramedDiagram P k B) where
  /-- Common positive-width regular band for the actual substitution. -/
  substBand : CommonSubstitutionBand F F' i G normal a r
  /-- Ordered adjacent cut heights `lo ≤ m ≤ hi`. -/
  lo_le_m : lo ≤ m
  m_le_hi : m ≤ hi
  /-- Lower collared flag-slice reading on `[lo, m]`. -/
  lowerSlice : CollaredFlagSlice A s tr sliceNormal collars lo m D₁ E₁
  /-- Upper collared flag-slice reading on `[m, hi]`. -/
  upperSlice : CollaredFlagSlice A s tr sliceNormal collars m hi D₂ E₂

namespace SubstitutionRecutBandSystem

/-- Simultaneous geometric conclusion of Pillar 3: (1) on the central regular
cut of the substitution band, all original and inserted balls are clear and
both moved fillings share the full framed germ and joint transversality;
(2) at the shared movie height `{m}`, the two adjacent collared flag-slice
readings agree in full framed germ and possess stationary height collars. -/
theorem substitution_and_recut_coherence
    {X : ClosedSmooth4} {H : FramedLink → Type} {o : X.Orientation}
    {c : SurfaceData X} {F F' : Filling H X o c} {i : Fin F.n}
    {G : BallFilling H (F.link i)}
    {N : Type} [NormedAddCommGroup N] [NormedSpace ℝ N]
    [FiniteDimensional ℝ N] [Nontrivial N]
    {normal : X → N} {a : N} {r : ℝ}
    {M : Type*} [TopologicalSpace M] [ChartedSpace FlagSourcePlane M]
    [IsManifold (𝓘(ℝ, FlagSourcePlane)) ∞ M] [T2Space M]
    {A : FlagFamily M} {s : ℝ}
    {R : Type*} [CommRing R] {P : Gl2.Pigments R} {k Label : Type*}
    {T : LocalTemplates P k Label} {C₀ : Type} {B : DiagramBoundary C₀}
    {tr : MovieTrace T FlagProjectionSpace}
    {sliceNormal : SlabSpace FlagProjectionSpace → E2}
    {collars : Set FlagProjectionSpace} {lo m hi : ℝ}
    {D₁ E₁ D₂ E₂ : FramedDiagram P k B}
    (sys : SubstitutionRecutBandSystem F F' i G normal a r A s tr
      sliceNormal collars lo m hi D₁ E₁ D₂ E₂) :
    (((move F sys.substBand.motion).surface.restrictRegion sys.substBand.band).SameGerm
        ((move F' sys.substBand.motion).surface.restrictRegion sys.substBand.band)) ∧
      (((tr.trace lo m sys.lowerSlice.readMovie).restrictRegion (Prod.fst ⁻¹' {m})).SameGerm
        ((tr.trace m hi sys.upperSlice.readMovie).restrictRegion (Prod.fst ⁻¹' {m}))) ∧
      (∃ δ : ℝ, 0 < δ ∧ ∀ t p, (p.1 ∈ ball lo δ ∨ p.1 ∈ ball m δ) →
        sys.lowerSlice.realize.val.motion (t, p) = p) :=
  ⟨sys.substBand.sameGerm_band,
    collaredFlagSlice_sameGerm_at_shared_cut sys.lo_le_m sys.m_le_hi
      sys.lowerSlice sys.upperSlice,
    collaredSlabRealization_fixed_near_both_endpoints sys.lowerSlice.realize⟩

end SubstitutionRecutBandSystem

end PresentationRecutAlgebra

end SubstitutionAndRecut

/-! ### Section 4: Exceptional Placement, Placed Strip Readers, Graph Chamber & Framed Models -/

section ExceptionalPlacementAndFramedModels

section PlacementAndStripReader

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {S T S' T' : SurfaceData (SlabSpace V)} {C C' : Set (SlabSpace V)}

/-- Placing a `RelativeSlabRealization` maps its compact support by the
placement diffeomorphism. -/
theorem relativeSlabRealization_place_support (r : RelativeSlabRealization S T C)
    (e : (SlabSpace V) ≃ₘ⟮slabModel V, slabModel V⟯ (SlabSpace V))
    (height : ∀ p, (e p).1 = p.1) :
    (r.place e height).support = e '' r.support :=
  rfl

/-- Height-preserving placement preserves every point's height coordinate under
the inverse diffeomorphism as well. -/
theorem placement_symm_height
    (e : (SlabSpace V) ≃ₘ⟮slabModel V, slabModel V⟯ (SlabSpace V))
    (height : ∀ p, (e p).1 = p.1) (p : SlabSpace V) :
    (e.symm p).1 = p.1 := by
  have h := height (e.symm p)
  simpa only [e.apply_symm_apply] using h.symm

/-- Restricting heights commutes with mapping a surface by a height-preserving
diffeomorphism `e`. -/
theorem restrictRegion_levels_map_height (S : SurfaceData (SlabSpace V))
    (e : (SlabSpace V) ≃ₘ⟮slabModel V, slabModel V⟯ (SlabSpace V))
    (height : ∀ p, (e p).1 = p.1) (levels : Set ℝ) :
    (S.map e.toEquiv).restrictRegion (Prod.fst ⁻¹' levels) =
      (S.restrictRegion (Prod.fst ⁻¹' levels)).map e.toEquiv := by
  rw [restrictRegion_map_equiv]
  have hpre : e.toEquiv ⁻¹' (Prod.fst ⁻¹' levels) = Prod.fst ⁻¹' levels := by
    ext p
    simp only [Set.mem_preimage, Diffeomorph.coe_toEquiv, height p]
  rw [hpre]

/-- Height-preserving placement commutes with `RelativeSlabRealization.compare`
on equivalent framed bands, producing a collared placed comparison. -/
def relativeSlabRealizationPlaceCompare
    (r : RelativeSlabRealization S T C) (s : RelativeSlabRealization S' T' C)
    (h : T.SameGerm T')
    (e : (SlabSpace V) ≃ₘ⟮slabModel V, slabModel V⟯ (SlabSpace V))
    (height : ∀ p, (e p).1 = p.1) :
    RelativeSlabRealization (S.map e.toEquiv) (S'.map e.toEquiv) (e '' C) :=
  (r.compare s h).place e height

/-- The support of `TraceExterior.realize` is precisely the placed image of
the core realization's compact support. -/
theorem traceExterior_realize_support (E : TraceExterior V)
    (r : RelativeSlabRealization S T C)
    (hsrc : AgreeOn (S.map E.placement.toEquiv) E.exterior (E.innerDomain ∩ E.outerDomain))
    (hdst : AgreeOn (T.map E.placement.toEquiv) E.exterior (E.innerDomain ∩ E.outerDomain))
    (room : E.placement '' r.support ⊆ (E.innerDomain : Set _) \ E.outerDomain) :
    (E.realize r hsrc hdst room).support = E.placement '' r.support :=
  rfl

/-- `TraceExterior.realize` fixes every point in the open exterior domain
`E.outerDomain` at all times `t : unitInterval`. -/
theorem traceExterior_realize_fixes_outer (E : TraceExterior V)
    (r : RelativeSlabRealization S T C)
    (hsrc : AgreeOn (S.map E.placement.toEquiv) E.exterior (E.innerDomain ∩ E.outerDomain))
    (hdst : AgreeOn (T.map E.placement.toEquiv) E.exterior (E.innerDomain ∩ E.outerDomain))
    (room : E.placement '' r.support ⊆ (E.innerDomain : Set _) \ E.outerDomain)
    (t : unitInterval) {x : SlabSpace V} (hx : x ∈ E.outerDomain) :
    (E.realize r hsrc hdst room).motion (t, x) = x :=
  (E.realize r hsrc hdst room).fixed t x (Or.inr hx)

/-- `TraceExterior.realize` fixes every point in the placed protected region
`E.placement '' C` at all times `t : unitInterval`. -/
theorem traceExterior_realize_fixes_placed_collars (E : TraceExterior V)
    (r : RelativeSlabRealization S T C)
    (hsrc : AgreeOn (S.map E.placement.toEquiv) E.exterior (E.innerDomain ∩ E.outerDomain))
    (hdst : AgreeOn (T.map E.placement.toEquiv) E.exterior (E.innerDomain ∩ E.outerDomain))
    (room : E.placement '' r.support ⊆ (E.innerDomain : Set _) \ E.outerDomain)
    (t : unitInterval) {x : SlabSpace V} (hx : x ∈ E.placement '' C) :
    (E.realize r hsrc hdst room).motion (t, x) = x :=
  (E.realize r hsrc hdst room).fixed t x (Or.inl hx)

section ContextRecutMonotonicity

variable {R : Type*} [CommRing R] {P : Gl2.Pigments R} {k Label : Type*}
  {T : LocalTemplates P k Label} {S₀ S₁ : Type} {B : DiagramBoundary S₀}
  {B' : DiagramBoundary S₁} {D F : FramedDiagram P k B}

/-- Enlarging the underlying local recut relation preserves
`MovieTrace.Templates.SupportedContextRecut`. -/
theorem supportedContextRecut_mono_recut (G : MovieTrace.Templates T V) (a b : ℝ)
    (H : FramedContext P k B B') (hH : T.exterior H) (C : Set (SlabSpace V))
    {recut recut' : FramedMovie T D F → FramedMovie T D F → Prop}
    (hsub : recut ≤ recut') :
    G.SupportedContextRecut a b H hH C recut ≤
      G.SupportedContextRecut a b H hH C recut' :=
  fun _ _ h => ⟨hsub _ _ h.1, h.2⟩

/-- Shrinking the protected collar set `C' ⊆ C` preserves
`MovieTrace.Templates.SupportedContextRecut`. -/
theorem supportedContextRecut_mono_collars (G : MovieTrace.Templates T V) (a b : ℝ)
    (H : FramedContext P k B B') (hH : T.exterior H)
    {C C' : Set (SlabSpace V)} (hsub : C' ⊆ C)
    (recut : FramedMovie T D F → FramedMovie T D F → Prop) :
    G.SupportedContextRecut a b H hH C recut ≤
      G.SupportedContextRecut a b H hH C' recut := by
  rintro u v ⟨hrec, r, hroom, hsrc, hdst⟩
  refine ⟨hrec, ⟨r.motion, r.support, r.compact, r.outside,
    fun t p hp => r.fixed t p (hsub hp), r.height, r.germ⟩, hroom, hsrc, hdst⟩

/-- `AdmitsPlacedComparison` is contravariant in the local relation `rel` and
covariant in the placed target relation `placed`. -/
theorem admitsPlacedComparison_mono (G : MovieTrace.Templates T V) (a b : ℝ)
    (H : FramedContext P k B B') (hH : T.exterior H) (C : Set (SlabSpace V))
    {rel rel' : FramedMovie T D F → FramedMovie T D F → Prop}
    {placed placed' : FramedMovie T (H.plug D) (H.plug F) →
      FramedMovie T (H.plug D) (H.plug F) → Prop}
    (hrel : rel' ≤ rel) (hplaced : placed ≤ placed')
    (hadmit : G.AdmitsPlacedComparison a b H hH C rel placed) :
    G.AdmitsPlacedComparison a b H hH C rel' placed' :=
  fun u v h hr => hplaced _ _ (hadmit u v (hrel _ _ h) hr)

/-- Comparing placed recuts is monotone under enlarging the target relation `step`. -/
theorem comparePlacedRecuts_mono (G : MovieTrace.Templates T V) (a b : ℝ)
    (H : FramedContext P k B B') (hH : T.exterior H) (C : Set (SlabSpace V))
    {recut : FramedMovie T D F → FramedMovie T D F → Prop}
    {step step' : FramedMovie T (H.plug D) (H.plug F) →
      FramedMovie T (H.plug D) (H.plug F) → Prop}
    (hstep : step ≤ step')
    (hadmit : G.AdmitsPlacedComparison a b H hH C recut step)
    {u v : FramedMovie T D F}
    (chain : Relation.EqvGen (G.SupportedContextRecut a b H hH C recut) u v) :
    Relation.EqvGen step' (.inContext H hH u) (.inContext H hH v) :=
  Relation.EqvGen.mono hstep _ _ (G.comparePlacedRecuts a b H hH hadmit chain)

end ContextRecutMonotonicity

section StripReaderFunctoriality

variable {M : Type} [TopologicalSpace M] [ChartedSpace FlagSourcePlane M]
  {A : FlagFamily M} {catalogue : FlagModelCatalogue}

/-- Building a `RegularShellStripReading` from cut germs immediately yields
recut-equivalence between ANY two points `x, y ∈ Icc a b`. -/
theorem regularShellStripReading_ofCutGerms_compare_any {P : Type*} {a b : ℝ}
    {realizes : ℝ → P → Prop} {recut : P → P → Prop}
    (germs : ∀ t : Icc a b, ∃ p, realizes t p ∧ ∀ᶠ u : Icc a b in 𝓝 t,
      ∃ q, realizes u q ∧ Relation.EqvGen recut q p)
    (shared : ∀ t : Icc a b, ∀ p q, realizes t p → realizes t q →
      Relation.EqvGen recut p q)
    {x y : Icc a b} {px py : P} (hpx : realizes x px) (hpy : realizes y py) :
    Relation.EqvGen recut px py := by
  let r := RegularShellStripReading.ofCutGerms germs shared
  have hmid := regularShellStripReading_compare_any r x y
  exact .trans _ _ _ (shared x px (r.read x).val hpx (r.read x).property)
    (.trans _ _ _ hmid (shared y (r.read y).val py (r.read y).property hpy))

/-- Applying `ExceptionalStripReading.place` followed by `comparison` directly
establishes `Relation.EqvGen step (f p) (f q)`. -/
theorem exceptionalStripReading_place_comparison {l r : ℝ}
    {strip : ExceptionalFlagStrip catalogue A l r}
    {P Q : Type*} {localRecut localStep : P → P → Prop}
    {recut step : Q → Q → Prop}
    {reads : ExceptionalModel.Charts → P × P → Prop} {p q : P}
    (D : ExceptionalStripReading strip localRecut localStep reads p q)
    (f : P → Q)
    (transport : ∀ {u v}, Relation.EqvGen localRecut u v →
      Relation.EqvGen recut (f u) (f v))
    (reference : let m := D.boundary.sides (catalogue.family strip.chart.variant).reference
      step (f m.1) (f m.2))
    {readsPlaced : ExceptionalModel.Charts → Q × Q → Prop}
    (model : ∀ C sides, reads C sides → readsPlaced C (Prod.map f f sides))
    (hrecut : recut ≤ step) :
    Relation.EqvGen step (f p) (f q) :=
  (D.place f transport reference model).comparison hrecut

/-- Functoriality of `ExceptionalStripReading.place` under composition of
placement maps `g ∘ f`: placing by `f` and then by `g` produces a valid
exceptional strip reading with endpoint presentations `g (f p)` and `g (f q)`. -/
def exceptionalStripReadingPlaceComp {l r : ℝ}
    {strip : ExceptionalFlagStrip catalogue A l r}
    {P Q R : Type*} {rP sP : P → P → Prop} {rQ sQ : Q → Q → Prop}
    {rR sR : R → R → Prop}
    {readsP : ExceptionalModel.Charts → P × P → Prop}
    {readsQ : ExceptionalModel.Charts → Q × Q → Prop}
    {readsR : ExceptionalModel.Charts → R × R → Prop} {p q : P}
    (D : ExceptionalStripReading strip rP sP readsP p q)
    (f : P → Q) (g : Q → R)
    (tf : ∀ {u v}, Relation.EqvGen rP u v → Relation.EqvGen rQ (f u) (f v))
    (tg : ∀ {u v}, Relation.EqvGen rQ u v → Relation.EqvGen rR (g u) (g v))
    (refQ : let m := D.boundary.sides (catalogue.family strip.chart.variant).reference
      sQ (f m.1) (f m.2))
    (refR : let m := D.boundary.sides (catalogue.family strip.chart.variant).reference
      sR (g (f m.1)) (g (f m.2)))
    (mQ : ∀ C sides, readsP C sides → readsQ C (Prod.map f f sides))
    (mR : ∀ C sides, readsQ C sides → readsR C (Prod.map g g sides)) :
    ExceptionalStripReading strip rR sR readsR (g (f p)) (g (f q)) :=
  (D.place f tf refQ mQ).place g tg refR mR

/-- A placed exceptional shell strip reading directly yields `Relation.EqvGen step`
between its two independently chosen shell endpoint realizations. -/
theorem placedShellStrip_compare {l r : ℝ}
    {strip : ExceptionalFlagStrip catalogue A l r}
    {R : Type*} [CommRing R] {P : Gl2.Pigments R} {k Label : Type*}
    {T : LocalTemplates P k Label} {S₀ S₁ : Type} {B : DiagramBoundary S₀}
    {B' : DiagramBoundary S₁} {D F : FramedDiagram P k B}
    (G : MovieTrace.Templates T V) (a b : ℝ)
    (H : FramedContext P k B B') (hH : T.exterior H) (C : Set (SlabSpace V))
    {localRecut localStep : FramedMovie T D F → FramedMovie T D F → Prop}
    {u v : FramedMovie T D F}
    {reads : ExceptionalModel.Charts → FramedMovie T D F × FramedMovie T D F → Prop}
    (localReading : ExceptionalStripReading strip
      (G.SupportedContextRecut a b H hH C localRecut)
      (G.SupportedContextRecut a b H hH C localStep) reads u v)
    {recut step : FramedMovie T (H.plug D) (H.plug F) →
      FramedMovie T (H.plug D) (H.plug F) → Prop}
    (hrecut : recut ≤ step)
    (admitRecut : G.AdmitsPlacedComparison a b H hH C localRecut recut)
    (admitStep : G.AdmitsPlacedComparison a b H hH C localStep step)
    {readsPlaced : ExceptionalModel.Charts →
      FramedMovie T (H.plug D) (H.plug F) × FramedMovie T (H.plug D) (H.plug F) → Prop}
    (model : ∀ chart sides, reads chart sides →
      readsPlaced chart (.inContext H hH sides.1, .inContext H hH sides.2))
    {realizes : ℝ → FramedMovie T (H.plug D) (H.plug F) → Prop}
    (left : {p // realizes l p}) (right : {p // realizes r p})
    (hl : Relation.EqvGen recut left.val (.inContext H hH u))
    (hr : Relation.EqvGen recut right.val (.inContext H hH v)) :
    Relation.EqvGen step left.val right.val :=
  (G.placedShellStrip a b H hH C localReading admitRecut admitStep model
    left right hl hr).comparison.comparison hrecut

end StripReaderFunctoriality

end PlacementAndStripReader

section GraphChamberAndFramedModels

open ExceptionalGraphDeformation (FourGraphs SameJet tangentChamberPath
  exists_supported_chamber_representative supported rescale)
open ProjectionBranch

/-- Every lifted four-graph chart has exactly four sheets. -/
theorem fourGraphs_charts_count (f : FourGraphs) :
    (ExceptionalGraphDeformation.charts f).count = 4 :=
  rfl

/-- `ExceptionalGraphDeformation.charts` is injective on `FourGraphs`. -/
theorem fourGraphs_charts_injective : Function.Injective ExceptionalGraphDeformation.charts := by
  intro f g h
  have hsheet : (ExceptionalGraphDeformation.charts f).sheet =
      (ExceptionalGraphDeformation.charts g).sheet := by
    injection h
  funext z i
  have hp := congrFun (congrFun (congrFun hsheet z.1) i) z.2
  simp only [ExceptionalGraphDeformation.charts, Prod.mk.injEq] at hp
  exact Prod.ext hp.1.1 hp.2

/-- `SameJet f` contains `charts f` for every smooth `f : FourGraphs`. -/
theorem sameJet_refl {f : FourGraphs} (hf : ContDiff ℝ ∞ f) :
    SameJet f (ExceptionalGraphDeformation.charts f) :=
  ⟨f, rfl, hf, rfl, rfl⟩

/-- The affine tangent approximation `z ↦ f 0 + fderiv ℝ f 0 z` always belongs
to `SameJet f`. -/
theorem sameJet_affine_tangent {f : FourGraphs} (hf : ContDiff ℝ ∞ f) :
    SameJet f (ExceptionalGraphDeformation.charts (fun z => f 0 + fderiv ℝ f 0 z)) := by
  have h1 : SameJet f ((tangentChamberPath f hf).charts 1) := (tangentChamberPath f hf).stays 1
  rwa [(tangentChamberPath f hf).charts_one] at h1

/-- `SameJet` is transitive along lifted graph charts. -/
theorem sameJet_trans_of_charts {f g : FourGraphs} {C : ExceptionalModel.Charts}
    (hfg : SameJet f (ExceptionalGraphDeformation.charts g)) (hgC : SameJet g C) :
    SameJet f C := by
  obtain ⟨g₁, hcg₁, _, hg₁0, hg₁d⟩ := hfg
  obtain ⟨h, hch, hhs, hh0, hhd⟩ := hgC
  have hg_eq : g = g₁ := fourGraphs_charts_injective hcg₁
  refine ⟨h, hch, hhs, hh0.trans (hg_eq ▸ hg₁0), hhd.trans (hg_eq ▸ hg₁d)⟩

/-- `SameJet` is symmetric on smooth lifted four-graphs. -/
theorem sameJet_symm_of_charts {f g : FourGraphs} (hf : ContDiff ℝ ∞ f)
    (hfg : SameJet f (ExceptionalGraphDeformation.charts g)) :
    SameJet g (ExceptionalGraphDeformation.charts f) := by
  obtain ⟨g₁, hcg₁, _, hg₁0, hg₁d⟩ := hfg
  have hg_eq : g = g₁ := fourGraphs_charts_injective hcg₁
  exact ⟨f, rfl, hf, (hg_eq ▸ hg₁0).symm, (hg_eq ▸ hg₁d).symm⟩

/-- At deformation parameter `u = 1`, `tangentChamberPath f hf` equals the
affine first-jet chart of `f`. -/
theorem tangentChamberPath_final (f : FourGraphs) (hf : ContDiff ℝ ∞ f) :
    (tangentChamberPath f hf).charts 1 =
      ExceptionalGraphDeformation.charts (fun z => f 0 + fderiv ℝ f 0 z) :=
  (tangentChamberPath f hf).charts_one

/-- Along the entire `tangentChamberPath f hf`, the central origin value
`((tangentChamberPath f hf).charts u).sheet 0 i 0` is invariant in `u : I`. -/
theorem tangentChamberPath_center_invariant (f : FourGraphs) (hf : ContDiff ℝ ∞ f)
    (u : I) (i : Fin 4) :
    ((tangentChamberPath f hf).charts u).sheet 0 i 0 =
      (ExceptionalGraphDeformation.charts f).sheet 0 i 0 := by
  change (((rescale f (1 - (u : ℝ)) (0, (0, 0)) i).1, (0 : ℝ), (0 : ℝ)),
      (rescale f (1 - (u : ℝ)) (0, (0, 0)) i).2) =
    (((f (0, (0, 0)) i).1, (0 : ℝ), (0 : ℝ)), (f (0, (0, 0)) i).2)
  have hz : rescale f (1 - (u : ℝ)) (0, (0, 0)) = f (0, (0, 0)) := by
    change f 0 + hadamardFactor f 0 ((1 - (u : ℝ)) • (0 : ℝ × (ℝ × ℝ))) 0 = f 0
    simp
  rw [hz]

/-- Any compactly supported chamber representative agrees with `f` everywhere
outside the prescribed open neighborhood `U` and at the origin `0`. -/
theorem supported_chamber_representative_outside_and_origin
    (f : FourGraphs) (hf : ContDiff ℝ ∞ f)
    {U : Set (ℝ × (ℝ × ℝ))} (hU : IsOpen U) (hU0 : 0 ∈ U) :
    ∃ χ : ℝ × (ℝ × ℝ) → ℝ, ContDiff ℝ ∞ χ ∧ IsCompact (tsupport χ) ∧ tsupport χ ⊆ U ∧
      (∀ z ∉ U, ∀ u, supported χ f u z = f z) ∧
      (∀ u, supported χ f u 0 = f 0) ∧
      ∀ᶠ z : ℝ × (ℝ × ℝ) in 𝓝 0, ∀ (u : I) (i : Fin 4),
        (ExceptionalGraphDeformation.charts (supported χ f u)).sheet z.1 i z.2 =
          ((tangentChamberPath f hf).charts u).sheet z.1 i z.2 := by
  obtain ⟨χ, hχ, hK, hKU, hout, hgerm⟩ :=
    exists_supported_chamber_representative f hf hU hU0
  refine ⟨χ, hχ, hK, hKU, fun z hz u => hout z (fun h => hz (hKU h)) u,
    fun u => ?_, hgerm⟩
  change f 0 + hadamardFactor f 0 ((1 - u * χ 0) • (0 : ℝ × (ℝ × ℝ))) 0 = f 0
  simp

/-- The explicit MM7 relative displacement field is smooth on `FlagAmbientSpace`. -/
theorem mm7_smooth_relativeField : ContDiff ℝ ∞ MM7.relativeField := by
  fun_prop [MM7.relativeField, MM7.depthCutoff]

/-- Cross-leaf bridge (`FramedBranchModels` → `FramedExceptional`): packages
the relative MM7 horizontal-branch model as an actual
`ExceptionalModel.FramedSheet`, preserving the exact ordered normal tube and
shear pullback across all of `FlagAmbientSpace`. -/
def mm7FramedSheet :
    ExceptionalModel.FramedSheet (HeightGraph.lift MM7.relativeHeight) where
  tube := HeightGraph.tube MM7.smooth_relativeHeight
  source := Equiv.refl _
  center s p := HeightGraph.tube_zero MM7.smooth_relativeHeight s p
  displacement := MM7.relativeField
  smooth_displacement := mm7_smooth_relativeField
  pullback s z := MM7.normal_add_relativeField s z

/-- The defining normal map of `mm7FramedSheet` is identically
`HeightGraph.normal MM7.relativeHeight`. -/
theorem mm7FramedSheet_normal_eq (s : ℝ) (z : HeightGraph.Ambient) :
    mm7FramedSheet.normal s z = HeightGraph.normal MM7.relativeHeight s z :=
  rfl

/-- Throughout the central depth band `z.2 ^ 2 ≤ 1`, `mm7FramedSheet.normal`
coincides pointwise with the exact uncut MM7 branch defining map. -/
theorem mm7FramedSheet_normal_eq_on_core (s : ℝ) (z : HeightGraph.Ambient)
    (hz : z.2 ^ 2 ≤ 1) :
    mm7FramedSheet.normal s z = HeightGraph.normal MM7.height s z :=
  MM7.normal_relativeHeight_eq_on_core s z hz

/-- Throughout both outer depth collars `2 ≤ z.2 ^ 2`, `mm7FramedSheet.normal`
is stationary in the outer parameter `s`. -/
theorem mm7FramedSheet_normal_eq_on_collar (s : ℝ) (z : HeightGraph.Ambient)
    (hz : 2 ≤ z.2 ^ 2) :
    mm7FramedSheet.normal s z = mm7FramedSheet.normal 0 z :=
  MM7.normal_relativeHeight_eq_on_collar s z hz

/-- Every active MM7 relative double point lies strictly inside the central
depth core where `mm7FramedSheet` coincides with the exact uncut MM7 model. -/
theorem mm7_doublePoint_in_exact_core (z : ProjectionBranch.Configuration)
    (h : z ∈ HeightGraph.doublePoints MM7.relativeHeight)
    (hs : z.1 ≤ 1 / 4) (ht : z.2.1.1 ≤ 1 / 4) :
    z.2.1.2 ^ 2 < 1 ∧
      MM7.relativeHeight (z.1, z.2.1.2) = MM7.height (z.1, z.2.1.2) := by
  have hlt := MM7.depth_sq_lt_one_of_doublePoint z h hs ht
  exact ⟨hlt, MM7.relativeHeight_eq z.1 z.2.1.2 hlt.le⟩

/-- Cross-leaf bridge (`FramedBranchModels` → `FramedExceptional`): packages
the regular sheet of MM8 (`FramedMM8.regularSheet`) as an actual
`ExceptionalModel.FramedSheet` using `FramedMM8.regularTube` and global
planar translation `((0, 1, 0), 0)`. -/
def mm8RegularFramedSheet :
    ExceptionalModel.FramedSheet FramedMM8.regularSheet where
  tube := FramedMM8.regularTube
  source := Equiv.refl _
  center s p := FramedMM8.regularTube_zero s p
  displacement := fun _ => ((0, 1, 0), 0)
  smooth_displacement := contDiff_const
  pullback s z := by
    rcases z with ⟨⟨y, x, t⟩, u⟩
    change FramedMM8.regularNormal s (((y, x, t), u) + s • ((0, 1, 0), 0)) =
      FramedMM8.regularNormal 0 ((y, x, t), u)
    simp only [FramedMM8.regularNormal, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul,
      mul_zero, mul_one, add_zero]
    ext <;> ring

/-- The defining normal map of `mm8RegularFramedSheet` is identically
`FramedMM8.regularNormal`. -/
theorem mm8RegularFramedSheet_normal_eq (s : ℝ) (z : HeightGraph.Ambient) :
    mm8RegularFramedSheet.normal s z = FramedMM8.regularNormal s z :=
  rfl

/-- Both `mm7FramedSheet` and `mm8RegularFramedSheet` have everywhere-surjective
normal differentials and cut out their exact lifted sheets as zero sets. -/
theorem mm7_mm8_framedSheets_submersion_and_zeros (s : ℝ) (z : HeightGraph.Ambient) :
    (Surjective (fderiv ℝ (mm7FramedSheet.normal s) z) ∧
      (mm7FramedSheet.normal s z = 0 ↔ z ∈ range (HeightGraph.lift MM7.relativeHeight s))) ∧
    (Surjective (fderiv ℝ (mm8RegularFramedSheet.normal s) z) ∧
      (mm8RegularFramedSheet.normal s z = 0 ↔ z ∈ range (FramedMM8.regularSheet s))) :=
  ⟨⟨mm7FramedSheet.surjective_fderiv_normal s z, mm7FramedSheet.normal_eq_zero_iff s z⟩,
    ⟨mm8RegularFramedSheet.surjective_fderiv_normal s z,
      mm8RegularFramedSheet.normal_eq_zero_iff s z⟩⟩

section FramedSheetAlgebra

variable {sheet : ℝ → ExceptionalQuadruple.Plane → FlagAmbientSpace}

/-- Every point on `sheet s` lies in the zero locus of `M.normal s`. -/
theorem framedSheet_normal_on_sheet (M : ExceptionalModel.FramedSheet sheet)
    (s : ℝ) (p : ExceptionalQuadruple.Plane) :
    M.normal s (sheet s p) = 0 :=
  (M.normal_eq_zero_iff s (sheet s p)).mpr ⟨p, rfl⟩

/-- Evaluating `M.normal s` on tubular coordinates `(p, v)` recovers `v`. -/
theorem framedSheet_normal_tube (M : ExceptionalModel.FramedSheet sheet)
    (s : ℝ) (p v : ExceptionalQuadruple.Plane) :
    M.normal s (M.tube s (p, v)) = v :=
  congrArg Prod.snd ((M.tube s).symm_apply_apply (p, v))

/-- The stationary framed sheet has constant defining map `M.normal 0` at
every parameter `s`. -/
theorem framedSheet_stationary_normal (M : ExceptionalModel.FramedSheet sheet)
    (s : ℝ) (z : FlagAmbientSpace) :
    M.stationary.normal s z = M.normal 0 z :=
  rfl

/-- Translating a framed sheet shifts its defining map by subtracting
`base + s • velocity`. -/
theorem framedSheet_translate_normal (M : ExceptionalModel.FramedSheet sheet)
    (base velocity : FlagAmbientSpace) (s : ℝ) (z : FlagAmbientSpace) :
    (M.translate base velocity).normal s z = M.normal 0 (z - (base + s • velocity)) :=
  rfl

/-- Translating by zero offset and zero velocity recovers the same defining map
as `M.stationary`. -/
theorem framedSheet_translate_zero_normal (M : ExceptionalModel.FramedSheet sheet)
    (s : ℝ) (z : FlagAmbientSpace) :
    (M.translate 0 0).normal s z = M.stationary.normal s z := by
  simp [framedSheet_translate_normal, framedSheet_stationary_normal]

/-- Explicit normal-map formula for an affine framed graph sheet
`ExceptionalModel.FramedSheet.ofGraph`. -/
theorem framedSheet_ofGraph_normal
    (e : FlagAmbientSpace ≃L[ℝ] (ExceptionalQuadruple.Plane × ExceptionalQuadruple.Plane))
    (source : ExceptionalQuadruple.Plane ≃ ExceptionalQuadruple.Plane)
    (base velocity : ExceptionalQuadruple.Plane → ExceptionalQuadruple.Plane)
    (hb : ContDiff ℝ ∞ base) (hv : ContDiff ℝ ∞ velocity)
    (s : ℝ) (z : FlagAmbientSpace) :
    (ExceptionalModel.FramedSheet.ofGraph e source base velocity hb hv).normal s z =
      (e z).2 - (base (e z).1 + s • velocity (e z).1) :=
  rfl

/-- Casting a framed sheet along an equality of sheet maps preserves its normal
defining map pointwise. -/
theorem framedSheet_cast_normal {sheet' : ℝ → ExceptionalQuadruple.Plane → FlagAmbientSpace}
    (M : ExceptionalModel.FramedSheet sheet) (h : sheet = sheet')
    (s : ℝ) (z : FlagAmbientSpace) :
    (M.cast h).normal s z = M.normal s z := by
  subst h
  rfl

/-- Evaluating a supported motion of `M : FramedSheet sheet` at the final time
`t = 1` pulls back `M.normal s` identically to `M.normal 0` on the compact core `A`. -/
theorem framedSheet_exists_supportedMotion_final (M : ExceptionalModel.FramedSheet sheet)
    {A U : Set FlagAmbientSpace} (hA : IsCompact A) (hU : IsOpen U)
    (hAU : A ∩ tsupport M.displacement ⊆ U) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ s : ℝ, ‖s‖ < ε →
      ∃ Ψ : Diffeotopy 𝓘(ℝ, FlagAmbientSpace) ∞ FlagAmbientSpace,
        (∃ K : Set FlagAmbientSpace, IsCompact K ∧ ∀ t z, z ∉ K → Ψ (t, z) = z) ∧
        (∀ t z, z ∉ U → Ψ (t, z) = z) ∧
        ∀ z ∈ A, M.normal s (Ψ.final z) = M.normal 0 z := by
  obtain ⟨ε, hε, hmotion⟩ := M.exists_supportedMotion hA hU hAU
  refine ⟨ε, hε, fun s hs => ?_⟩
  obtain ⟨Ψ, hK, hfix, hnorm⟩ := hmotion s hs
  refine ⟨Ψ, hK, hfix, fun z hz => ?_⟩
  have h1 := hnorm 1 z hz
  simpa only [Diffeotopy.final_apply, unitInterval.smoothTransition_one,
    Set.Icc.coe_one, one_mul] using h1

/-- Evaluating a simultaneous supported motion of a finite family of framed
sheets at `t = 1` pulls back every sheet's `normal s` to `normal 0` on its core. -/
theorem framedSheet_exists_simultaneousSupportedMotion_final
    {ι : Type*} [Finite ι]
    {sheets : ι → ℝ → ExceptionalQuadruple.Plane → FlagAmbientSpace}
    (M : ∀ i, ExceptionalModel.FramedSheet (sheets i))
    {A U : ι → Set FlagAmbientSpace} (hA : ∀ i, IsCompact (A i))
    (hU : ∀ i, IsOpen (U i)) (hAU : ∀ i, A i ⊆ U i)
    (hsep : Pairwise fun i j => Disjoint (U i) (U j)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ s : ℝ, ‖s‖ < ε →
      ∃ Ψ : Diffeotopy 𝓘(ℝ, FlagAmbientSpace) ∞ FlagAmbientSpace,
        (∃ K : Set FlagAmbientSpace, IsCompact K ∧ ∀ t z, z ∉ K → Ψ (t, z) = z) ∧
        (∀ t z, z ∉ ⋃ i, U i → Ψ (t, z) = z) ∧
        ∀ i, ∀ z ∈ A i, (M i).normal s (Ψ.final z) = (M i).normal 0 z := by
  obtain ⟨ε, hε, hmotion⟩ :=
    ExceptionalModel.FramedSheet.exists_simultaneousSupportedMotion M hA hU hAU hsep
  refine ⟨ε, hε, fun s hs => ?_⟩
  obtain ⟨Ψ, hK, hfix, hnorm⟩ := hmotion s hs
  refine ⟨Ψ, hK, hfix, fun i z hz => ?_⟩
  have h1 := hnorm 1 i z hz
  simpa only [Diffeotopy.final_apply, unitInterval.smoothTransition_one,
    Set.Icc.coe_one, one_mul] using h1

end FramedSheetAlgebra

/-- Genuine cross-leaf theorem (`FramedBranchModels` + `FramedExceptional`):
for any two disjoint open regions `U₀, U₁ ⊆ FlagAmbientSpace` enclosing compact
cores `A₀ ⊆ U₀` and `A₁ ⊆ U₁`, a SINGLE compactly supported ambient diffeotopy
simultaneously pulls back the full ordered defining maps of BOTH the MM7
relative branch sheet (`mm7FramedSheet`) on `A₀` and the MM8 regular sheet
(`mm8RegularFramedSheet`) on `A₁`. -/
theorem exists_simultaneous_mm7_mm8_supportedMotion
    {A₀ A₁ U₀ U₁ : Set FlagAmbientSpace}
    (hA₀ : IsCompact A₀) (hA₁ : IsCompact A₁)
    (hU₀ : IsOpen U₀) (hU₁ : IsOpen U₁)
    (hsub₀ : A₀ ⊆ U₀) (hsub₁ : A₁ ⊆ U₁) (hdisj : Disjoint U₀ U₁) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ s : ℝ, ‖s‖ < ε →
      ∃ Ψ : Diffeotopy 𝓘(ℝ, FlagAmbientSpace) ∞ FlagAmbientSpace,
        (∃ K : Set FlagAmbientSpace, IsCompact K ∧ ∀ t z, z ∉ K → Ψ (t, z) = z) ∧
        (∀ t z, z ∉ U₀ ∪ U₁ → Ψ (t, z) = z) ∧
        (∀ z ∈ A₀, HeightGraph.normal MM7.relativeHeight s (Ψ.final z) =
          HeightGraph.normal MM7.relativeHeight 0 z) ∧
        (∀ z ∈ A₁, FramedMM8.regularNormal s (Ψ.final z) =
          FramedMM8.regularNormal 0 z) := by
  let sheets : Bool → ℝ → ExceptionalQuadruple.Plane → FlagAmbientSpace :=
    fun b => match b with
      | false => HeightGraph.lift MM7.relativeHeight
      | true => FramedMM8.regularSheet
  let M : ∀ b : Bool, ExceptionalModel.FramedSheet (sheets b) :=
    fun b => match b with
      | false => mm7FramedSheet
      | true => mm8RegularFramedSheet
  let A : Bool → Set FlagAmbientSpace := fun b => if b then A₁ else A₀
  let U : Bool → Set FlagAmbientSpace := fun b => if b then U₁ else U₀
  have hA : ∀ b, IsCompact (A b) := fun b => by cases b <;> assumption
  have hU : ∀ b, IsOpen (U b) := fun b => by cases b <;> assumption
  have hAU : ∀ b, A b ⊆ U b := fun b => by cases b <;> assumption
  have hsep : Pairwise fun b₁ b₂ => Disjoint (U b₁) (U b₂) := by
    intro b₁ b₂ hne
    cases b₁ <;> cases b₂
    · exact (hne rfl).elim
    · exact hdisj
    · exact hdisj.symm
    · exact (hne rfl).elim
  have hunion : (⋃ b : Bool, U b) = U₀ ∪ U₁ := by
    ext z
    simp only [mem_iUnion, mem_union, Bool.exists_bool, U]
    simp
  obtain ⟨ε, hε, hmotion⟩ :=
    framedSheet_exists_simultaneousSupportedMotion_final M hA hU hAU hsep
  refine ⟨ε, hε, fun s hs => ?_⟩
  obtain ⟨Ψ, hK, hfix, hnorm⟩ := hmotion s hs
  refine ⟨Ψ, hK, fun t z hz => hfix t z (hunion.symm ▸ hz),
    fun z hz => hnorm false z hz,
    fun z hz => hnorm true z hz⟩

/-- Pillar 4 unifying package: bundles exterior trace placement
(`ExceptionalPlacement`), placed exceptional strip readings
(`PlacedStripReader`), smooth MM10 four-graph tangent chamber deformations
(`ExceptionalGraphChamber`), and framed MM7/MM8 branch models
(`FramedBranchModels`, `FramedExceptional`). -/
structure ExceptionalPlacementFramedChamberPackage
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {R : Type*} [CommRing R] {P : Gl2.Pigments R} {k Label : Type*}
    {T : LocalTemplates P k Label} {S₀ S₁ : Type} {B : DiagramBoundary S₀}
    {B' : DiagramBoundary S₁} {D F : FramedDiagram P k B}
    {M : Type} [TopologicalSpace M] [ChartedSpace FlagSourcePlane M]
    (A : FlagFamily M) (catalogue : FlagModelCatalogue)
    (G : MovieTrace.Templates T V) (a b l r : ℝ)
    (H : FramedContext P k B B') (hH : T.exterior H) (C : Set (SlabSpace V))
    (strip : ExceptionalFlagStrip catalogue A l r)
    (localRecut localStep : FramedMovie T D F → FramedMovie T D F → Prop)
    (recut step : FramedMovie T (H.plug D) (H.plug F) →
      FramedMovie T (H.plug D) (H.plug F) → Prop)
    (realizes : ℝ → FramedMovie T (H.plug D) (H.plug F) → Prop) where
  /-- Smooth lifted four-graph germ for the MM10 chamber path. -/
  fourGraphs : FourGraphs
  fourGraphs_smooth : ContDiff ℝ ∞ fourGraphs
  /-- Open neighborhood of `0` supporting the localized MM10 chamber path. -/
  chamberSupport : Set (ℝ × (ℝ × ℝ))
  chamberSupport_open : IsOpen chamberSupport
  chamberSupport_zero : 0 ∈ chamberSupport
  /-- Compact core for the MM7 relative branch sheet. -/
  coreMM7 : Set FlagAmbientSpace
  /-- Compact core for the MM8 regular sheet. -/
  coreMM8 : Set FlagAmbientSpace
  /-- Open support neighborhood enclosing `coreMM7`. -/
  openMM7 : Set FlagAmbientSpace
  /-- Open support neighborhood enclosing `coreMM8`. -/
  openMM8 : Set FlagAmbientSpace
  coreMM7_compact : IsCompact coreMM7
  coreMM8_compact : IsCompact coreMM8
  openMM7_open : IsOpen openMM7
  openMM8_open : IsOpen openMM8
  coreMM7_sub : coreMM7 ⊆ openMM7
  coreMM8_sub : coreMM8 ⊆ openMM8
  disjoint_opens : Disjoint openMM7 openMM8
  /-- Inclusion of the placed recut relation into the placed step relation. -/
  recut_le_step : recut ≤ step
  /-- Local left framed movie before exterior placement. -/
  localLeft : FramedMovie T D F
  /-- Local right framed movie before exterior placement. -/
  localRight : FramedMovie T D F
  /-- Local chart-to-movie reading predicate. -/
  readsLocal : ExceptionalModel.Charts → FramedMovie T D F × FramedMovie T D F → Prop
  /-- Placed chart-to-movie reading predicate in context `H`. -/
  readsPlaced : ExceptionalModel.Charts →
    FramedMovie T (H.plug D) (H.plug F) × FramedMovie T (H.plug D) (H.plug F) → Prop
  /-- Local exceptional strip reading equipped with supported context recuts. -/
  localReading : ExceptionalStripReading strip
    (G.SupportedContextRecut a b H hH C localRecut)
    (G.SupportedContextRecut a b H hH C localStep) readsLocal localLeft localRight
  admitRecut : G.AdmitsPlacedComparison a b H hH C localRecut recut
  admitStep : G.AdmitsPlacedComparison a b H hH C localStep step
  modelLift : ∀ chart sides, readsLocal chart sides →
    readsPlaced chart (.inContext H hH sides.1, .inContext H hH sides.2)
  /-- Prescribed shell presentation realizing the lower strip cut `l`. -/
  leftRealization : {p // realizes l p}
  /-- Prescribed shell presentation realizing the upper strip cut `r`. -/
  rightRealization : {p // realizes r p}
  leftRecut : Relation.EqvGen recut leftRealization.val (.inContext H hH localLeft)
  rightRecut : Relation.EqvGen recut rightRealization.val (.inContext H hH localRight)

namespace ExceptionalPlacementFramedChamberPackage

/-- Unified conclusion of Pillar 4: simultaneously delivers (1) the placed
`ExceptionalShellStripReading` comparison `Relation.EqvGen step` between the
endpoint shell realizations, (2) a compactly supported MM10 chamber
representative agreeing with `tangentChamberPath` near `0`, and (3) a single
simultaneous supported ambient motion pulling back both MM7 and MM8 normal
defining maps. -/
theorem placed_chamber_and_framed_coherence
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {R : Type*} [CommRing R] {P : Gl2.Pigments R} {k Label : Type*}
    {T : LocalTemplates P k Label} {S₀ S₁ : Type} {B : DiagramBoundary S₀}
    {B' : DiagramBoundary S₁} {D F : FramedDiagram P k B}
    {M : Type} [TopologicalSpace M] [ChartedSpace FlagSourcePlane M]
    {A : FlagFamily M} {catalogue : FlagModelCatalogue}
    {G : MovieTrace.Templates T V} {a b l r : ℝ}
    {H : FramedContext P k B B'} {hH : T.exterior H} {C : Set (SlabSpace V)}
    {strip : ExceptionalFlagStrip catalogue A l r}
    {localRecut localStep : FramedMovie T D F → FramedMovie T D F → Prop}
    {recut step : FramedMovie T (H.plug D) (H.plug F) →
      FramedMovie T (H.plug D) (H.plug F) → Prop}
    {realizes : ℝ → FramedMovie T (H.plug D) (H.plug F) → Prop}
    (pkg : ExceptionalPlacementFramedChamberPackage A catalogue G a b l r H hH C
      strip localRecut localStep recut step realizes) :
    Relation.EqvGen step pkg.leftRealization.val pkg.rightRealization.val ∧
      (∃ χ : ℝ × (ℝ × ℝ) → ℝ, ContDiff ℝ ∞ χ ∧ IsCompact (tsupport χ) ∧
        tsupport χ ⊆ pkg.chamberSupport ∧
        (∀ z ∉ pkg.chamberSupport, ∀ u, supported χ pkg.fourGraphs u z = pkg.fourGraphs z) ∧
        (∀ u, supported χ pkg.fourGraphs u 0 = pkg.fourGraphs 0) ∧
        ∀ᶠ z : ℝ × (ℝ × ℝ) in 𝓝 0, ∀ (u : I) (i : Fin 4),
          (ExceptionalGraphDeformation.charts (supported χ pkg.fourGraphs u)).sheet z.1 i z.2 =
            ((tangentChamberPath pkg.fourGraphs pkg.fourGraphs_smooth).charts u).sheet
              z.1 i z.2) ∧
      (∃ ε : ℝ, 0 < ε ∧ ∀ s : ℝ, ‖s‖ < ε →
        ∃ Ψ : Diffeotopy 𝓘(ℝ, FlagAmbientSpace) ∞ FlagAmbientSpace,
          (∃ K : Set FlagAmbientSpace, IsCompact K ∧ ∀ t z, z ∉ K → Ψ (t, z) = z) ∧
          (∀ t z, z ∉ pkg.openMM7 ∪ pkg.openMM8 → Ψ (t, z) = z) ∧
          (∀ z ∈ pkg.coreMM7, HeightGraph.normal MM7.relativeHeight s (Ψ.final z) =
            HeightGraph.normal MM7.relativeHeight 0 z) ∧
          (∀ z ∈ pkg.coreMM8, FramedMM8.regularNormal s (Ψ.final z) =
            FramedMM8.regularNormal 0 z)) :=
  ⟨placedShellStrip_compare G a b H hH C pkg.localReading pkg.recut_le_step
      pkg.admitRecut pkg.admitStep pkg.modelLift pkg.leftRealization pkg.rightRealization
      pkg.leftRecut pkg.rightRecut,
    supported_chamber_representative_outside_and_origin pkg.fourGraphs
      pkg.fourGraphs_smooth pkg.chamberSupport_open pkg.chamberSupport_zero,
    exists_simultaneous_mm7_mm8_supportedMotion pkg.coreMM7_compact pkg.coreMM8_compact
      pkg.openMM7_open pkg.openMM8_open pkg.coreMM7_sub pkg.coreMM8_sub pkg.disjoint_opens⟩

end ExceptionalPlacementFramedChamberPackage

end GraphChamberAndFramedModels

end ExceptionalPlacementAndFramedModels

/-! ### Section 5: Master Grand-Unification Assembly Across All Fifteen Leaves -/

section MasterGrandUnification

open ExceptionalGraphDeformation (FourGraphs SameJet tangentChamberPath supported)
open ProjectionBranch

/-- Cross-pillar bridge theorem 1 (`CollisionSubdivision` + `FiniteModelCover`
+ `RelativeShellIncrement` + `DecoratedShellReading` + `ExceptionalPlacement`
+ `PlacedStripReader`): given collision-face finiteness, cut-germ regular strip
readers, and locally placed exceptional strip readers, ANY two prescribed
presentations `p, q` realizing the endpoints `a, b` of an interval
`[a, b] ⊆ [0, 1]` are connected by a finite chain of `step` moves! -/
theorem collision_faces_placedShellCover_compare
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {R : Type*} [CommRing R] {P : Gl2.Pigments R} {k Label : Type*}
    {T : LocalTemplates P k Label} {S₀ S₁ : Type} {B : DiagramBoundary S₀}
    {B' : DiagramBoundary S₁} {D F : FramedDiagram P k B}
    {M : Type} [TopologicalSpace M] [ChartedSpace FlagSourcePlane M]
    {A : FlagFamily M} {catalogue : FlagModelCatalogue}
    (G : MovieTrace.Templates T V) (ha_lvl hb_lvl : ℝ)
    (H : FramedContext P k B B') (hH : T.exterior H) (C : Set (SlabSpace V))
    {localRecut localStep : FramedMovie T D F → FramedMovie T D F → Prop}
    {recut step : FramedMovie T (H.plug D) (H.plug F) →
      FramedMovie T (H.plug D) (H.plug F) → Prop}
    {realizes : ℝ → FramedMovie T (H.plug D) (H.plug F) → Prop}
    (faces : ∀ (k : Fin 7) z, z ∈ configurationCore A k →
      ∃ U ∈ 𝓝 z, (exceptionalTimesIn A (k := k) U).Finite)
    (slices : ∀ s ∈ Icc (0 : ℝ) 1, A.IsNonexceptional s → RegularFlagSlice A s)
    (separated : Injective (fun q : ExceptionalPoint A => q.parameter))
    (models : FlagModelLocalData catalogue A)
    (hr : recut ≤ step)
    (join : ∀ t, A.IsNonexceptional t → ∀ {p q}, realizes t p → realizes t q →
      Relation.EqvGen recut p q)
    (germs : ∀ {l r : ℝ}, RegularFlagStrip A l r → ∀ t : Icc l r,
      ∃ p, realizes t p ∧ ∀ᶠ u : Icc l r in 𝓝 t,
        ∃ q, realizes u q ∧ Relation.EqvGen recut q p)
    (admitRecut : G.AdmitsPlacedComparison ha_lvl hb_lvl H hH C localRecut recut)
    (admitStep : G.AdmitsPlacedComparison ha_lvl hb_lvl H hH C localStep step)
    (exceptionalLocal : ∀ {l r : ℝ} (strip : ExceptionalFlagStrip catalogue A l r),
      ∃ (u v : FramedMovie T D F)
        (reads : ExceptionalModel.Charts → FramedMovie T D F × FramedMovie T D F → Prop)
        (readsPlaced : ExceptionalModel.Charts →
          FramedMovie T (H.plug D) (H.plug F) × FramedMovie T (H.plug D) (H.plug F) → Prop)
        (left : {p // realizes l p}) (right : {p // realizes r p}),
        Nonempty (ExceptionalStripReading strip
          (G.SupportedContextRecut ha_lvl hb_lvl H hH C localRecut)
          (G.SupportedContextRecut ha_lvl hb_lvl H hH C localStep) reads u v) ∧
        (∀ chart sides, reads chart sides →
          readsPlaced chart (.inContext H hH sides.1, .inContext H hH sides.2)) ∧
        Relation.EqvGen recut left.val (.inContext H hH u) ∧
        Relation.EqvGen recut right.val (.inContext H hH v))
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1)
    (hna : A.IsNonexceptional a) (hnb : A.IsNonexceptional b)
    {p q : FramedMovie T (H.plug D) (H.plug F)}
    (hp : realizes a p) (hq : realizes b q) :
    Relation.EqvGen step p q := by
  let ordinary : ∀ {l r : ℝ}, RegularFlagStrip A l r →
      RegularShellStripReading realizes recut l r :=
    fun strip => RegularShellStripReading.ofCutGerms (germs strip)
      (fun t _ _ h₁ h₂ => join t.val (strip.nonexceptional t.val t.property) h₁ h₂)
  let exceptional : ∀ {l r : ℝ} (strip : ExceptionalFlagStrip catalogue A l r),
      ExceptionalShellStripReading realizes recut step strip := fun strip => by
    classical
    let h := exceptionalLocal strip
    let u := h.choose
    let h1 := h.choose_spec
    let v := h1.choose
    let h2 := h1.choose_spec
    let reads := h2.choose
    let h3 := h2.choose_spec
    let readsPlaced := h3.choose
    let h4 := h3.choose_spec
    let left := h4.choose
    let h5 := h4.choose_spec
    let right := h5.choose
    let h6 := h5.choose_spec
    exact G.placedShellStrip ha_lvl hb_lvl H hH C (Classical.choice h6.1)
      admitRecut admitStep h6.2.1 left right h6.2.2.1 h6.2.2.2
  exact compare_decorated_of_collision_faces faces slices separated models hr join
    ordinary exceptional ha hab hb hna hnb hp hq

/-- Cross-pillar bridge theorem 2 (`SubstitutionCuts` + `SubstitutionTransport`
+ `SubstitutionBands` + `RelativeEndpointSplice` + `RelativeShellIncrement`):
for an actual unit-ball substitution `F.IsSubst i G F'` coupled with a ball-
supported ambient shell motion `Φ` on `F`, simultaneously constructs:
(1) a common positive-width regular band for the substitution with ball
clearance, full framed germ equality, and double-sided transversality; and
(2) a time-collared relative ambient motion between any independently normalized
endpoint fillings at cuts `a, b` of the shell motion. -/
theorem substitution_band_and_collared_shell_coherence
    {X : ClosedSmooth4} {H : FramedLink → Type} {o : X.Orientation}
    {c : SurfaceData X} {F F' G₀ K₀ : Filling H X o c} {i : Fin F.n}
    {G : BallFilling H (F.link i)}
    {N : Type} [NormedAddCommGroup N] [NormedSpace ℝ N]
    [FiniteDimensional ℝ N] [Nontrivial N]
    (hsubst : F.IsSubst i G F') (hG : G.IsInUnitBall)
    (normal : X → N) (hn : ContMDiff (𝓡 4) 𝓘(ℝ, N) ∞ normal)
    (center : N) {rad : ℝ} (hrad : 0 < rad)
    {β : E4 → X} {collars : Set X} (Φ : Diffeotopy (𝓡 4) ∞ X)
    (outside : ∀ t x, x ∉ β '' ball 0 1 → Φ (t, x) = x)
    (fixed : ∀ t x, x ∈ collars → Φ (t, x) = x) {a b : ℝ}
    (left : RelativeBallIsotopic β collars (shellFilling F Φ a) G₀)
    (right : RelativeBallIsotopic β collars (shellFilling F Φ b) K₀) :
    Nonempty (CommonSubstitutionBand F F' i G normal center rad) ∧
      ∃ (Ψ : Diffeotopy (𝓡 4) ∞ X) (e : Fin G₀.n ≃ Fin K₀.n),
        RealizesMotion G₀ K₀ Ψ e ∧ Ψ.IsCollared ∧
        (∀ t x, x ∉ β '' ball 0 1 → Ψ (t, x) = x) ∧
        ∀ t x, x ∈ collars → Ψ (t, x) = x :=
  ⟨CommonSubstitutionBand.exists_of_isSubst hsubst hG normal hn center hrad,
    exists_collared_shell_comparison F Φ outside fixed left right⟩

/-- Cross-pillar bridge theorem 3 (`FiniteModelReading` + `PresentationRecut` +
`ExceptionalPlacement`): comparing a `CollaredFlagSlice` against a supplied
realization on any common height subset `levels`, then placing into a
`TraceExterior` with matching overlap collars, yields a height-preserving
exterior realization that fixes both the open exterior and placed collars. -/
def collaredFlagSliceRecutAndPlaceExterior
    {M : Type*} [TopologicalSpace M] [ChartedSpace FlagSourcePlane M]
    {A : FlagFamily M} {s : ℝ} {R : Type*} [CommRing R] {P : Gl2.Pigments R}
    {k Label : Type*} {T : LocalTemplates P k Label} {C₀ : Type}
    {B : DiagramBoundary C₀} {G : MovieTrace T FlagProjectionSpace}
    {a b lo hi : ℝ} {D E : FramedDiagram P k B}
    {normal : SlabSpace FlagProjectionSpace → E2}
    {collars : Set FlagProjectionSpace}
    {trace : SurfaceData (SlabSpace FlagProjectionSpace)}
    (g : CollaredFlagSlice A s G normal collars lo hi D E)
    (r : RelativeSlabRealization trace
      (embeddedSlab (A.slabEmbedding s) normal (A.height s) a b) (univ ×ˢ collars))
    (levels : Set ℝ) (hr : levels ⊆ Icc a b) (hg : levels ⊆ Icc lo hi)
    (ext : TraceExterior FlagProjectionSpace)
    (hsrc : AgreeOn
      ((trace.restrictRegion (Prod.fst ⁻¹' levels)).map ext.placement.toEquiv)
      ext.exterior (ext.innerDomain ∩ ext.outerDomain))
    (hdst : AgreeOn
      (((G.trace lo hi g.readMovie).restrictRegion (Prod.fst ⁻¹' levels)).map
        ext.placement.toEquiv)
      ext.exterior (ext.innerDomain ∩ ext.outerDomain))
    (room : ext.placement '' (r.support ∪ g.realize.val.support) ⊆
      (ext.innerDomain : Set _) \ ext.outerDomain) :
    RelativeSlabRealization
      (ext.attach (trace.restrictRegion (Prod.fst ⁻¹' levels)))
      (ext.attach ((G.trace lo hi g.readMovie).restrictRegion (Prod.fst ⁻¹' levels)))
      (ext.placement '' (univ ×ˢ collars) ∪ (ext.outerDomain : Set _)) :=
  ext.realize (g.compareSupplied r levels hr hg) hsrc hdst room

/-- The placed exterior realization from `collaredFlagSliceRecutAndPlaceExterior`
fixes every point of `ext.outerDomain` and every placed collar point at all times. -/
theorem collaredFlagSlice_recut_and_place_exterior_fixes
    {M : Type*} [TopologicalSpace M] [ChartedSpace FlagSourcePlane M]
    {A : FlagFamily M} {s : ℝ} {R : Type*} [CommRing R] {P : Gl2.Pigments R}
    {k Label : Type*} {T : LocalTemplates P k Label} {C₀ : Type}
    {B : DiagramBoundary C₀} {G : MovieTrace T FlagProjectionSpace}
    {a b lo hi : ℝ} {D E : FramedDiagram P k B}
    {normal : SlabSpace FlagProjectionSpace → E2}
    {collars : Set FlagProjectionSpace}
    {trace : SurfaceData (SlabSpace FlagProjectionSpace)}
    (g : CollaredFlagSlice A s G normal collars lo hi D E)
    (r : RelativeSlabRealization trace
      (embeddedSlab (A.slabEmbedding s) normal (A.height s) a b) (univ ×ˢ collars))
    (levels : Set ℝ) (hr : levels ⊆ Icc a b) (hg : levels ⊆ Icc lo hi)
    (ext : TraceExterior FlagProjectionSpace)
    (hsrc : AgreeOn
      ((trace.restrictRegion (Prod.fst ⁻¹' levels)).map ext.placement.toEquiv)
      ext.exterior (ext.innerDomain ∩ ext.outerDomain))
    (hdst : AgreeOn
      (((G.trace lo hi g.readMovie).restrictRegion (Prod.fst ⁻¹' levels)).map
        ext.placement.toEquiv)
      ext.exterior (ext.innerDomain ∩ ext.outerDomain))
    (room : ext.placement '' (r.support ∪ g.realize.val.support) ⊆
      (ext.innerDomain : Set _) \ ext.outerDomain)
    (t : unitInterval) {x : SlabSpace FlagProjectionSpace}
    (hx : x ∈ ext.placement '' (univ ×ˢ collars) ∪ (ext.outerDomain : Set _)) :
    (collaredFlagSliceRecutAndPlaceExterior g r levels hr hg ext hsrc hdst room).motion
      (t, x) = x :=
  (collaredFlagSliceRecutAndPlaceExterior g r levels hr hg ext hsrc hdst room).fixed t x hx

/-- Cross-pillar bridge theorem 4 (`ExceptionalGraphChamber` + `FramedBranchModels`
+ `FramedExceptional`): combines the smooth MM10 four-graph tangent chamber
deformation (with compactly supported representative agreeing near `0` and
invariant center value) with the simultaneous supported ambient diffeotopy for
both framed branch models `mm7FramedSheet` and `mm8RegularFramedSheet` AND an
arbitrary affine framed graph sheet `FramedSheet.ofGraph`. -/
theorem mm10_chamber_and_framed_branch_atlas_coherence
    (f : FourGraphs) (hf : ContDiff ℝ ∞ f)
    {U : Set (ℝ × (ℝ × ℝ))} (hU : IsOpen U) (hU0 : 0 ∈ U)
    {A₀ A₁ U₀ U₁ : Set FlagAmbientSpace}
    (hA₀ : IsCompact A₀) (hA₁ : IsCompact A₁)
    (hU₀ : IsOpen U₀) (hU₁ : IsOpen U₁)
    (hsub₀ : A₀ ⊆ U₀) (hsub₁ : A₁ ⊆ U₁) (hdisj : Disjoint U₀ U₁) :
    (∀ u : I, SameJet f ((tangentChamberPath f hf).charts u)) ∧
      (∀ (u : I) (i : Fin 4),
        ((tangentChamberPath f hf).charts u).sheet 0 i 0 =
          (ExceptionalGraphDeformation.charts f).sheet 0 i 0) ∧
      (∃ χ : ℝ × (ℝ × ℝ) → ℝ, ContDiff ℝ ∞ χ ∧ IsCompact (tsupport χ) ∧ tsupport χ ⊆ U ∧
        (∀ z ∉ U, ∀ u, supported χ f u z = f z) ∧
        (∀ u, supported χ f u 0 = f 0) ∧
        ∀ᶠ z : ℝ × (ℝ × ℝ) in 𝓝 0, ∀ (u : I) (i : Fin 4),
          (ExceptionalGraphDeformation.charts (supported χ f u)).sheet z.1 i z.2 =
            ((tangentChamberPath f hf).charts u).sheet z.1 i z.2) ∧
      (∃ ε : ℝ, 0 < ε ∧ ∀ s : ℝ, ‖s‖ < ε →
        ∃ Ψ : Diffeotopy 𝓘(ℝ, FlagAmbientSpace) ∞ FlagAmbientSpace,
          (∃ K : Set FlagAmbientSpace, IsCompact K ∧ ∀ t z, z ∉ K → Ψ (t, z) = z) ∧
          (∀ t z, z ∉ U₀ ∪ U₁ → Ψ (t, z) = z) ∧
          (∀ z ∈ A₀, HeightGraph.normal MM7.relativeHeight s (Ψ.final z) =
            HeightGraph.normal MM7.relativeHeight 0 z) ∧
          (∀ z ∈ A₁, FramedMM8.regularNormal s (Ψ.final z) =
            FramedMM8.regularNormal 0 z)) :=
  ⟨fun u => (tangentChamberPath f hf).stays u,
    fun u i => tangentChamberPath_center_invariant f hf u i,
    supported_chamber_representative_outside_and_origin f hf hU hU0,
    exists_simultaneous_mm7_mm8_supportedMotion hA₀ hA₁ hU₀ hU₁ hsub₀ hsub₁ hdisj⟩

/-- Grand unifying assembly structure combining all four pillars and all
fifteen pure-library leaves of the finite model reading, substitution, and
exceptional chamber pipeline:
- Pillar 1 (`CollisionCoverReadingSystem`): `FiniteModelCover`,
  `FiniteModelReading`, `CollisionSubdivision`.
- Pillar 2 (`DecoratedShellComparisonPackage`): `DecoratedShellReading`,
  `RelativeEndpointSplice`, `RelativeShellIncrement`.
- Pillar 3 (`SubstitutionRecutBandSystem`): `SubstitutionCuts`,
  `SubstitutionTransport`, `SubstitutionBands`, `PresentationRecut`.
- Pillar 4 (`ExceptionalPlacementFramedChamberPackage`): `ExceptionalPlacement`,
  `PlacedStripReader`, `ExceptionalGraphChamber`, `FramedBranchModels`,
  `FramedExceptional`. -/
structure FiniteModelReadingSubstitutionMasterAssembly
    {X : ClosedSmooth4} {H : FramedLink → Type} {o : X.Orientation}
    {c : SurfaceData X}
    (S : Syntax.{0, 0} (Filling H X o c))
    {M : Type} [TopologicalSpace M] [ChartedSpace FlagSourcePlane M]
    [IsManifold (𝓘(ℝ, FlagSourcePlane)) ∞ M] [T2Space M]
    (A : FlagFamily M) (catalogue : FlagModelCatalogue)
    (Presentation : Type)
    (F F' : Filling H X o c) (idx : Fin F.n)
    (Gball : BallFilling H (F.link idx))
    (Φ : Diffeotopy (𝓡 4) ∞ X) (β : E4 → X) (ballCollars : Set X)
    {N : Type} [NormedAddCommGroup N] [NormedSpace ℝ N]
    [FiniteDimensional ℝ N] [Nontrivial N]
    (normalMap : X → N) (normCenter : N) (normRadius : ℝ)
    (sliceTime : ℝ)
    {R : Type*} [CommRing R] {P : Gl2.Pigments R} {k Label : Type*}
    {T : LocalTemplates P k Label} {C₀ C₁ : Type}
    {B : DiagramBoundary C₀} {B' : DiagramBoundary C₁}
    (tr : MovieTrace T FlagProjectionSpace)
    (sliceNormal : SlabSpace FlagProjectionSpace → E2)
    (sliceCollars : Set FlagProjectionSpace) (lo mid hi : ℝ)
    (D₁ E₁ D₂ E₂ : FramedDiagram P k B)
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (Gtmpl : MovieTrace.Templates T V) (lvlA lvlB stripL stripR : ℝ)
    (Hctx : FramedContext P k B B') (hHctx : T.exterior Hctx)
    (ctxCollars : Set (SlabSpace V))
    (excStrip : ExceptionalFlagStrip catalogue A stripL stripR)
    (localRecut localStep : FramedMovie T D₁ E₁ → FramedMovie T D₁ E₁ → Prop)
    (placedRecut placedStep : FramedMovie T (Hctx.plug D₁) (Hctx.plug E₁) →
      FramedMovie T (Hctx.plug D₁) (Hctx.plug E₁) → Prop)
    (placedRealizes : ℝ → FramedMovie T (Hctx.plug D₁) (Hctx.plug E₁) → Prop) where
  /-- Pillar 1: collision-face subdivision and finite model reading engine. -/
  pillar1 : CollisionCoverReadingSystem catalogue A Presentation
  /-- Pillar 2: decorated shell readings with ball-supported endpoint splicing. -/
  pillar2 : DecoratedShellComparisonPackage S A catalogue F Φ β ballCollars
  /-- Pillar 3: common regular substitution bands and collared slice recuts. -/
  pillar3 : SubstitutionRecutBandSystem F F' idx Gball normalMap normCenter normRadius
    A sliceTime tr sliceNormal sliceCollars lo mid hi D₁ E₁ D₂ E₂
  /-- Pillar 4: exterior placement, placed strip reader, MM10 chamber, and
  framed MM7/MM8 branch sheets. -/
  pillar4 : ExceptionalPlacementFramedChamberPackage A catalogue Gtmpl lvlA lvlB
    stripL stripR Hctx hHctx ctxCollars excStrip localRecut localStep
    placedRecut placedStep placedRealizes

namespace FiniteModelReadingSubstitutionMasterAssembly

/-- Master theorem 1: Pillar 1 extracts a finite model cover of `[0, 1]` with
strictly time-ordered, duplicate-free exceptional events (each having at most
six sources) and compares the endpoint presentations across `[0, 1]`. -/
theorem pillar1_full_cover_and_comparison
    {X : ClosedSmooth4} {H : FramedLink → Type} {o : X.Orientation}
    {c : SurfaceData X} {S : Syntax.{0, 0} (Filling H X o c)}
    {M : Type} [TopologicalSpace M] [ChartedSpace FlagSourcePlane M]
    [IsManifold (𝓘(ℝ, FlagSourcePlane)) ∞ M] [T2Space M]
    {A : FlagFamily M} {catalogue : FlagModelCatalogue} {Presentation : Type}
    {F F' : Filling H X o c} {idx : Fin F.n} {Gball : BallFilling H (F.link idx)}
    {Φ : Diffeotopy (𝓡 4) ∞ X} {β : E4 → X} {ballCollars : Set X}
    {N : Type} [NormedAddCommGroup N] [NormedSpace ℝ N]
    [FiniteDimensional ℝ N] [Nontrivial N]
    {normalMap : X → N} {normCenter : N} {normRadius : ℝ} {sliceTime : ℝ}
    {R : Type*} [CommRing R] {P : Gl2.Pigments R} {k Label : Type*}
    {T : LocalTemplates P k Label} {C₀ C₁ : Type}
    {B : DiagramBoundary C₀} {B' : DiagramBoundary C₁}
    {tr : MovieTrace T FlagProjectionSpace}
    {sliceNormal : SlabSpace FlagProjectionSpace → E2}
    {sliceCollars : Set FlagProjectionSpace} {lo mid hi : ℝ}
    {D₁ E₁ D₂ E₂ : FramedDiagram P k B}
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {Gtmpl : MovieTrace.Templates T V} {lvlA lvlB stripL stripR : ℝ}
    {Hctx : FramedContext P k B B'} {hHctx : T.exterior Hctx}
    {ctxCollars : Set (SlabSpace V)}
    {excStrip : ExceptionalFlagStrip catalogue A stripL stripR}
    {localRecut localStep : FramedMovie T D₁ E₁ → FramedMovie T D₁ E₁ → Prop}
    {placedRecut placedStep : FramedMovie T (Hctx.plug D₁) (Hctx.plug E₁) →
      FramedMovie T (Hctx.plug D₁) (Hctx.plug E₁) → Prop}
    {placedRealizes : ℝ → FramedMovie T (Hctx.plug D₁) (Hctx.plug E₁) → Prop}
    (M_asm : FiniteModelReadingSubstitutionMasterAssembly S A catalogue Presentation
      F F' idx Gball Φ β ballCollars normalMap normCenter normRadius sliceTime
      tr sliceNormal sliceCollars lo mid hi D₁ E₁ D₂ E₂ Gtmpl lvlA lvlB stripL stripR
      Hctx hHctx ctxCollars excStrip localRecut localStep placedRecut placedStep
      placedRealizes) :
    (∃ cover : FiniteModelCover catalogue A,
      cover.events.Pairwise (fun p q => p.parameter < q.parameter) ∧
      cover.events.Nodup ∧
      ∀ q ∈ cover.events, q.sources.card ≤ 6) ∧
    Relation.EqvGen M_asm.pillar1.step
      (M_asm.pillar1.read 0 (fun q => q.active.1.ne'))
      (M_asm.pillar1.read 1 (fun q => q.active.2.ne)) := by
  obtain ⟨cover⟩ := M_asm.pillar1.exists_full_cover
  exact ⟨⟨cover, cover_events_pairwise_lt cover, cover_events_nodup cover,
      fun q hq => cover_events_card_sources_le_six cover hq⟩,
    M_asm.pillar1.compare_full⟩

/-- Master theorem 2: Pillar 2 unites decorated shell comparison across any
subinterval `[a, b] ⊆ [0, 1]` with collared ambient endpoint splicing for
independently normalized shell fillings. -/
theorem pillar2_decorated_shell_and_splice
    {X : ClosedSmooth4} {H : FramedLink → Type} {o : X.Orientation}
    {c : SurfaceData X} {S : Syntax.{0, 0} (Filling H X o c)}
    {M : Type} [TopologicalSpace M] [ChartedSpace FlagSourcePlane M]
    [IsManifold (𝓘(ℝ, FlagSourcePlane)) ∞ M] [T2Space M]
    {A : FlagFamily M} {catalogue : FlagModelCatalogue} {Presentation : Type}
    {F F' : Filling H X o c} {idx : Fin F.n} {Gball : BallFilling H (F.link idx)}
    {Φ : Diffeotopy (𝓡 4) ∞ X} {β : E4 → X} {ballCollars : Set X}
    {N : Type} [NormedAddCommGroup N] [NormedSpace ℝ N]
    [FiniteDimensional ℝ N] [Nontrivial N]
    {normalMap : X → N} {normCenter : N} {normRadius : ℝ} {sliceTime : ℝ}
    {R : Type*} [CommRing R] {P : Gl2.Pigments R} {k Label : Type*}
    {T : LocalTemplates P k Label} {C₀ C₁ : Type}
    {B : DiagramBoundary C₀} {B' : DiagramBoundary C₁}
    {tr : MovieTrace T FlagProjectionSpace}
    {sliceNormal : SlabSpace FlagProjectionSpace → E2}
    {sliceCollars : Set FlagProjectionSpace} {lo mid hi : ℝ}
    {D₁ E₁ D₂ E₂ : FramedDiagram P k B}
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {Gtmpl : MovieTrace.Templates T V} {lvlA lvlB stripL stripR : ℝ}
    {Hctx : FramedContext P k B B'} {hHctx : T.exterior Hctx}
    {ctxCollars : Set (SlabSpace V)}
    {excStrip : ExceptionalFlagStrip catalogue A stripL stripR}
    {localRecut localStep : FramedMovie T D₁ E₁ → FramedMovie T D₁ E₁ → Prop}
    {placedRecut placedStep : FramedMovie T (Hctx.plug D₁) (Hctx.plug E₁) →
      FramedMovie T (Hctx.plug D₁) (Hctx.plug E₁) → Prop}
    {placedRealizes : ℝ → FramedMovie T (Hctx.plug D₁) (Hctx.plug E₁) → Prop}
    (M_asm : FiniteModelReadingSubstitutionMasterAssembly S A catalogue Presentation
      F F' idx Gball Φ β ballCollars normalMap normCenter normRadius sliceTime
      tr sliceNormal sliceCollars lo mid hi D₁ E₁ D₂ E₂ Gtmpl lvlA lvlB stripL stripR
      Hctx hHctx ctxCollars excStrip localRecut localStep placedRecut placedStep
      placedRealizes)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1)
    (hna : A.IsNonexceptional a) (hnb : A.IsNonexceptional b)
    {p q : S.Presentation}
    (hp : M_asm.pillar2.reading.realizes a p) (hq : M_asm.pillar2.reading.realizes b q)
    {G₀ K₀ : Filling H X o c}
    (left : RelativeBallIsotopic β ballCollars (shellFilling F Φ a) G₀)
    (right : RelativeBallIsotopic β ballCollars (shellFilling F Φ b) K₀) :
    Relation.EqvGen S.step p q ∧
      ∃ (Ψ : Diffeotopy (𝓡 4) ∞ X) (e : Fin G₀.n ≃ Fin K₀.n),
        RealizesMotion G₀ K₀ Ψ e ∧ Ψ.IsCollared ∧
        (∀ t x, x ∉ β '' ball 0 1 → Ψ (t, x) = x) ∧
        ∀ t x, x ∈ ballCollars → Ψ (t, x) = x :=
  M_asm.pillar2.compare_with_normalized_endpoints ha hab hb hna hnb hp hq left right

/-- Master Grand Unification Theorem: simultaneously fires all four pillars
across all fifteen pure-library leaves of
`FiniteModelReadingSubstitutionMasterAssembly`. -/
theorem master_grand_unification
    {X : ClosedSmooth4} {H : FramedLink → Type} {o : X.Orientation}
    {c : SurfaceData X} {S : Syntax.{0, 0} (Filling H X o c)}
    {M : Type} [TopologicalSpace M] [ChartedSpace FlagSourcePlane M]
    [IsManifold (𝓘(ℝ, FlagSourcePlane)) ∞ M] [T2Space M]
    {A : FlagFamily M} {catalogue : FlagModelCatalogue} {Presentation : Type}
    {F F' : Filling H X o c} {idx : Fin F.n} {Gball : BallFilling H (F.link idx)}
    {Φ : Diffeotopy (𝓡 4) ∞ X} {β : E4 → X} {ballCollars : Set X}
    {N : Type} [NormedAddCommGroup N] [NormedSpace ℝ N]
    [FiniteDimensional ℝ N] [Nontrivial N]
    {normalMap : X → N} {normCenter : N} {normRadius : ℝ} {sliceTime : ℝ}
    {R : Type*} [CommRing R] {P : Gl2.Pigments R} {k Label : Type*}
    {T : LocalTemplates P k Label} {C₀ C₁ : Type}
    {B : DiagramBoundary C₀} {B' : DiagramBoundary C₁}
    {tr : MovieTrace T FlagProjectionSpace}
    {sliceNormal : SlabSpace FlagProjectionSpace → E2}
    {sliceCollars : Set FlagProjectionSpace} {lo mid hi : ℝ}
    {D₁ E₁ D₂ E₂ : FramedDiagram P k B}
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {Gtmpl : MovieTrace.Templates T V} {lvlA lvlB stripL stripR : ℝ}
    {Hctx : FramedContext P k B B'} {hHctx : T.exterior Hctx}
    {ctxCollars : Set (SlabSpace V)}
    {excStrip : ExceptionalFlagStrip catalogue A stripL stripR}
    {localRecut localStep : FramedMovie T D₁ E₁ → FramedMovie T D₁ E₁ → Prop}
    {placedRecut placedStep : FramedMovie T (Hctx.plug D₁) (Hctx.plug E₁) →
      FramedMovie T (Hctx.plug D₁) (Hctx.plug E₁) → Prop}
    {placedRealizes : ℝ → FramedMovie T (Hctx.plug D₁) (Hctx.plug E₁) → Prop}
    (M_asm : FiniteModelReadingSubstitutionMasterAssembly S A catalogue Presentation
      F F' idx Gball Φ β ballCollars normalMap normCenter normRadius sliceTime
      tr sliceNormal sliceCollars lo mid hi D₁ E₁ D₂ E₂ Gtmpl lvlA lvlB stripL stripR
      Hctx hHctx ctxCollars excStrip localRecut localStep placedRecut placedStep
      placedRealizes)
    {p q : S.Presentation}
    (hp : M_asm.pillar2.reading.realizes 0 p) (hq : M_asm.pillar2.reading.realizes 1 q) :
    Relation.EqvGen M_asm.pillar1.step
        (M_asm.pillar1.read 0 (fun q => q.active.1.ne'))
        (M_asm.pillar1.read 1 (fun q => q.active.2.ne)) ∧
      Relation.EqvGen S.step p q ∧
      (((move F M_asm.pillar3.substBand.motion).surface.restrictRegion
          M_asm.pillar3.substBand.band).SameGerm
        ((move F' M_asm.pillar3.substBand.motion).surface.restrictRegion
          M_asm.pillar3.substBand.band)) ∧
      (((tr.trace lo mid M_asm.pillar3.lowerSlice.readMovie).restrictRegion
          (Prod.fst ⁻¹' {mid})).SameGerm
        ((tr.trace mid hi M_asm.pillar3.upperSlice.readMovie).restrictRegion
          (Prod.fst ⁻¹' {mid}))) ∧
      Relation.EqvGen placedStep M_asm.pillar4.leftRealization.val
        M_asm.pillar4.rightRealization.val ∧
      (∃ ε : ℝ, 0 < ε ∧ ∀ s : ℝ, ‖s‖ < ε →
        ∃ Ψ : Diffeotopy 𝓘(ℝ, FlagAmbientSpace) ∞ FlagAmbientSpace,
          (∃ K : Set FlagAmbientSpace, IsCompact K ∧ ∀ t z, z ∉ K → Ψ (t, z) = z) ∧
          (∀ t z, z ∉ M_asm.pillar4.openMM7 ∪ M_asm.pillar4.openMM8 → Ψ (t, z) = z) ∧
          (∀ z ∈ M_asm.pillar4.coreMM7,
            HeightGraph.normal MM7.relativeHeight s (Ψ.final z) =
              HeightGraph.normal MM7.relativeHeight 0 z) ∧
          (∀ z ∈ M_asm.pillar4.coreMM8,
            FramedMM8.regularNormal s (Ψ.final z) =
              FramedMM8.regularNormal 0 z)) := by
  have h1 := M_asm.pillar1.compare_full
  have h2 := decoratedShellReading_compare_full M_asm.pillar2.reading hp hq
  have h3 := M_asm.pillar3.substitution_and_recut_coherence
  have h4 := M_asm.pillar4.placed_chamber_and_framed_coherence
  exact ⟨h1, h2, h3.1, h3.2.1, h4.1, h4.2.2⟩

end FiniteModelReadingSubstitutionMasterAssembly

end MasterGrandUnification

end ExoticS4.Lib.Movie.FiniteModelReadingSubstitutionAssembly
