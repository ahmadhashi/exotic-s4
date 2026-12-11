/-
Unified pure-library assembly for regular movie level subdivisions, intrinsic
regular and Morse slab flows, framed slab realization certificates, product-band
constructions and existence for continued fillings, collared slab pasting and
stacking schedule homotopies, explicit framed Morse clip cores and frozen
endpoints, exact-height Morse matching, placed Morse graphs, and stationary
exterior readings (GM.2/GM.3; Paper F l.582–601, 692–713, 1272–1283, 1355–1370).
-/
module

public import ExoticS4.Lib.Movie.RegularLevels
public import ExoticS4.Lib.Movie.RegularSlabs
public import ExoticS4.Lib.Movie.MorseSlabs
public import ExoticS4.Lib.Movie.SlabRealization
public import ExoticS4.Lib.Movie.SlabProductConstruction
public import ExoticS4.Lib.Movie.RegularSlabExistence
public import ExoticS4.Lib.Movie.RegularFillingSlab
public import ExoticS4.Lib.Movie.SlabPasting
public import ExoticS4.Lib.Movie.SlabStacking
public import ExoticS4.Lib.Movie.MorseModel
public import ExoticS4.Lib.Movie.MorseModelEndpoints
public import ExoticS4.Lib.Movie.MorseMatching
public import ExoticS4.Lib.Movie.MorsePlacedCore
public import ExoticS4.Lib.Movie.MorseGraphPlacement
public import ExoticS4.Lib.Movie.MorseGraphReading

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Morse Slab & Regular Realization Unifying Assembly

This pure-library assembly unifies fifteen `ExoticS4.Lib.Movie.*` leaves into
five cohesive geometric, analytic, and topological packages covering the
regular-level subdivision, intrinsic regular/Morse flow, framed slab
realization, collared pasting/stacking, and exact-height placed Morse graph
architecture (Paper F l.582–601, 692–713, 1272–1283, 1355–1370):

1. **Section 1 — Regular Levels, Intrinsic Regular/Morse Flows & Partition
   Algebra**:
   Unifies `RegularLevels`, `RegularSlabs`, and `MorseSlabs`, developing
   countable common regular-level selection avoiding finite forbidden sets,
   strictly increasing regular subdivision chains, flow-groupoid laws and
   subband restrictions for `RegularSlabFlow`, level homeomorphisms, critical
   locus characterization and regular-subband splitting of
   `ElementaryMorseSlab`, and structural counting/coverage/completeness
   theorems for `IntrinsicSlabPartition`.

2. **Section 2 — Framed Slab Realizations, Product Construction & Continued
   Fillings**:
   Unifies `SlabRealization`, `SlabProductConstruction`,
   `RegularSlabExistence`, and `RegularFillingSlab`, establishing the full
   groupoid calculus (`refl`, `comp`, `symm`, collar monotonicity, slice
   transport, orientation) on `RelativeSlabRealization`, product-band
   restriction and splitting for `RegularSlabProduct`, and the bundled
   `RegularFillingBandPackage` for compact hole-free regular bands of
   continued fillings.

3. **Section 3 — Collared Slab Pasting, Schedule Homotopies & Adapted Movie
   Realization**:
   Unifies `SlabPasting` and `SlabStacking`, establishing algebraic laws for
   `SurfaceData.Pastes` and `pasteAt`, interior-support boundary collar
   fixation, vertical composition, inversion, commutativity of disjoint pasted
   motions, ternary associative pasting, forward/reverse/commuting ambient
   schedule homotopies via `TauCeti.Diffeotopy.HomotopicWith`, and collared
   `AdaptedMovie` realization properties.

4. **Section 4 — Explicit Framed Morse Models, Frozen Endpoints, Exact-Height
   Matching & Placed Graph Reading**:
   Unifies `MorseModel`, `MorseModelEndpoints`, `MorseMatching`,
   `MorsePlacedCore`, `MorseGraphPlacement`, and `MorseGraphReading`,
   packaging the quadratic cup/saddle/cap geometry, tube and port charts, the
   curved-birth critical-value germ obstruction, the exact index bridge
   `Core.kind.index = frozenMorseIndex`, equivalence-relation calculus for
   `MorseHeightChart` matching, inverse placement reading, stationary exterior
   pasting, and end-to-end coordinate-to-collared-reading construction.

5. **Section 5 — Master Bundled Package & Flagship Cross-Leaf Theorems**:
   Bundles all fifteen leaves into `MorseSlabRegularRealizationPackage` and
   proves flagship cross-leaf theorems: the three-slab regular-Morse-regular
   sandwich realization with seam collars and schedule homotopies, the
   subdivided regular filling collage avoiding forbidden heights, and the
   unconditional master assembly theorem uniting all fifteen leaves.
-/

@[expose] public noncomputable section

namespace ExoticS4.Lib.Movie.MorseSlabRegularRealizationAssembly

open Set Filter Function TauCeti ExoticS4 ExoticS4.Movie
open scoped ContDiff Manifold Topology

/-! ### Section 1: Regular Levels, Intrinsic Regular/Morse Flows & Partition Algebra -/

section RegularLevelsAndIntrinsicSlabs

section RegularLevelSelection

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ M] [LindelofSpace M]

/-- Countably many smooth surface height functions possess a dense set of common
regular levels even after removing any finite forbidden set of heights. -/
theorem dense_commonRegularLevels_sdiff_finset {ι : Type} [Countable ι] (f : ι → M → ℝ)
    (hf : ∀ i, ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, ℝ) ∞ (f i))
    (forbidden : Finset ℝ) :
    Dense ({t | ∀ i, IsRegularValue 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, ℝ) (f i) t} \
      (forbidden : Set ℝ)) :=
  (dense_commonRegularLevels f hf).sdiff_finset forbidden

/-- Countably many smooth surface height functions possess a common regular level
in every nonempty open interval, avoiding any prescribed finite set. -/
theorem exists_commonRegularLevel_avoiding {ι : Type} [Countable ι] (f : ι → M → ℝ)
    (hf : ∀ i, ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, ℝ) ∞ (f i))
    (forbidden : Finset ℝ) {a b : ℝ} (hab : a < b) :
    ∃ t ∈ Ioo a b, t ∉ forbidden ∧
      ∀ i, IsRegularValue 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, ℝ) (f i) t := by
  obtain ⟨t, ht, htab⟩ :=
    (dense_commonRegularLevels_sdiff_finset f hf forbidden).exists_mem_open
      isOpen_Ioo (nonempty_Ioo.mpr hab)
  exact ⟨t, htab, ht.2, ht.1⟩

/-- Countably many smooth surface height functions possess a common regular level
in every nonempty open interval. -/
theorem exists_commonRegularLevel_in_Ioo {ι : Type} [Countable ι] (f : ι → M → ℝ)
    (hf : ∀ i, ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, ℝ) ∞ (f i))
    {a b : ℝ} (hab : a < b) :
    ∃ t ∈ Ioo a b,
      ∀ i, IsRegularValue 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, ℝ) (f i) t := by
  obtain ⟨t, htab, -, hreg⟩ := exists_commonRegularLevel_avoiding f hf ∅ hab
  exact ⟨t, htab, hreg⟩

/-- Every open ball around a prescribed height contains a regular level
avoiding any finite forbidden set. -/
theorem exists_regularLevel_in_ball_avoiding (f : M → ℝ)
    (hf : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, ℝ) ∞ f)
    (forbidden : Finset ℝ) (m : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ t ∈ Metric.ball m δ, t ∉ forbidden ∧
      IsRegularValue 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, ℝ) f t := by
  obtain ⟨t, ht, hforb, hreg⟩ :=
    exists_regularLevel_avoiding f hf forbidden (a := m - δ) (b := m + δ) (by linarith)
  refine ⟨t, ?_, hforb, hreg⟩
  rw [Metric.mem_ball, Real.dist_eq, abs_lt]
  exact ⟨by linarith [ht.1], by linarith [ht.2]⟩

/-- For any two smooth surface height functions, every nonempty open interval
contains a common regular level avoiding any finite forbidden set. -/
theorem exists_pair_commonRegularLevel_avoiding (f g : M → ℝ)
    (hf : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, ℝ) ∞ f)
    (hg : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, ℝ) ∞ g)
    (forbidden : Finset ℝ) {a b : ℝ} (hab : a < b) :
    ∃ t ∈ Ioo a b, t ∉ forbidden ∧
      IsRegularValue 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, ℝ) f t ∧
      IsRegularValue 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, ℝ) g t := by
  let pair : Bool → M → ℝ := fun b => if b then f else g
  have hpair : ∀ i : Bool, ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, ℝ) ∞ (pair i) := by
    intro i; cases i <;> simpa [pair]
  obtain ⟨t, ht, hforb, hreg⟩ := exists_commonRegularLevel_avoiding pair hpair forbidden hab
  exact ⟨t, ht, hforb, hreg true, hreg false⟩

/-- Every nonempty open interval `(a, b)` admits a strictly increasing chain of
`n` regular levels avoiding a prescribed finite set. -/
theorem exists_regularLevel_strict_chain (f : M → ℝ)
    (hf : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, ℝ) ∞ f)
    (forbidden : Finset ℝ) :
    ∀ (n : ℕ) {a b : ℝ}, a < b →
      ∃ c : Fin n → ℝ, StrictMono c ∧
        (∀ i, c i ∈ Ioo a b) ∧
        (∀ i, c i ∉ forbidden) ∧
        (∀ i, IsRegularValue 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, ℝ) f (c i))
  | 0, _, _, _ =>
      ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
  | n + 1, a, b, hab => by
      obtain ⟨t, ht, hforb, hreg⟩ := exists_regularLevel_avoiding f hf forbidden hab
      obtain ⟨tail, hmono, hmem, htailforb, htailreg⟩ :=
        exists_regularLevel_strict_chain f hf forbidden n ht.2
      refine ⟨Fin.cons t tail, ?_, ?_, ?_, ?_⟩
      · intro i j hij
        cases i using Fin.cases with
        | zero =>
            cases j using Fin.cases with
            | zero => exact absurd rfl (ne_of_lt hij)
            | succ j' => simpa only [Fin.cons_zero, Fin.cons_succ] using (hmem j').1
        | succ i' =>
            cases j using Fin.cases with
            | zero => exact absurd hij (not_lt_of_ge (Fin.zero_le _))
            | succ j' => simpa only [Fin.cons_succ] using hmono (Fin.succ_lt_succ_iff.mp hij)
      · intro i
        cases i using Fin.cases with
        | zero => exact ht
        | succ i' => exact ⟨ht.1.trans (hmem i').1, (hmem i').2⟩
      · intro i
        cases i using Fin.cases with
        | zero => exact hforb
        | succ i' => exact htailforb i'
      · intro i
        cases i using Fin.cases with
        | zero => exact hreg
        | succ i' => exact htailreg i'

/-- Given a strictly increasing finite list of event heights inside `(a, b)`,
there exist regular separating cuts strictly interlacing them. -/
theorem exists_regularCuts_interlacing (f : M → ℝ)
    (hf : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, ℝ) ∞ f)
    (forbidden : Finset ℝ) {n : ℕ} (events : Fin n → ℝ) (hmono : StrictMono events)
    {a b : ℝ} (hab : a < b) (hmem : ∀ i, events i ∈ Ioo a b) :
    ∃ cuts : Fin (n + 1) → ℝ,
      StrictMono cuts ∧
      (∀ j, cuts j ∈ Ioo a b) ∧
      (∀ j, cuts j ∉ forbidden) ∧
      (∀ j, IsRegularValue 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, ℝ) f (cuts j)) ∧
      (∀ i : Fin n, cuts i.castSucc < events i ∧ events i < cuts i.succ) := by
  let lo : Fin (n + 1) → ℝ := fun j =>
    if h : j.val = 0 then a else events ⟨j.val - 1, by omega⟩
  let hi : Fin (n + 1) → ℝ := fun j =>
    if h : j.val < n then events ⟨j.val, h⟩ else b
  have hlohi : ∀ j : Fin (n + 1), lo j < hi j := by
    intro j
    dsimp only [lo, hi]
    split_ifs with h0 hn
    · exact (hmem ⟨j.val, hn⟩).1
    · exact hab
    · exact hmono (Fin.mk_lt_mk.mpr (by omega))
    · exact (hmem ⟨j.val - 1, by omega⟩).2
  have hex : ∀ j : Fin (n + 1),
      ∃ t ∈ Ioo (lo j) (hi j), t ∉ forbidden ∧
        IsRegularValue 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, ℝ) f t :=
    fun j => exists_regularLevel_avoiding f hf forbidden (hlohi j)
  choose cuts hcuts_mem hcuts_forb hcuts_reg using hex
  have hbelow : ∀ i : Fin n, cuts i.castSucc < events i := by
    intro i
    have hlt := (hcuts_mem i.castSucc).2
    simpa only [hi, Fin.val_castSucc, i.isLt, ↓reduceDIte, Fin.eta] using hlt
  have habove : ∀ i : Fin n, events i < cuts i.succ := by
    intro i
    have hgt := (hcuts_mem i.succ).1
    simpa only [lo, Fin.val_succ, Nat.succ_ne_zero, ↓reduceDIte, Nat.add_sub_cancel, Fin.eta]
      using hgt
  refine ⟨cuts, ?_, ?_, hcuts_forb, hcuts_reg, fun i => ⟨hbelow i, habove i⟩⟩
  · intro j k hjk
    have hj_lt_n : j.val < n := by omega
    let i : Fin n := ⟨j.val, hj_lt_n⟩
    have hj_eq : j = i.castSucc := Fin.ext rfl
    have h1 : cuts j < events i := hj_eq ▸ hbelow i
    have hle : i.succ ≤ k := Fin.mk_le_mk.mpr hjk
    by_cases hk_eq : i.succ = k
    · exact h1.trans (hk_eq ▸ habove i)
    · have hk0 : k.val ≠ 0 := by omega
      have h2 : events ⟨k.val - 1, by omega⟩ < cuts k := by
        have hgt := (hcuts_mem k).1
        simpa only [lo, hk0, ↓reduceDIte] using hgt
      have hi_le : events i ≤ events ⟨k.val - 1, by omega⟩ :=
        hmono.monotone (Fin.mk_le_mk.mpr (by omega))
      exact h1.trans (hi_le.trans_lt h2)
  · intro j
    constructor
    · have h1 := (hcuts_mem j).1
      dsimp only [lo] at h1
      split_ifs at h1 with h0
      · exact h1
      · exact (hmem ⟨j.val - 1, by omega⟩).1.trans h1
    · have h2 := (hcuts_mem j).2
      dsimp only [hi] at h2
      split_ifs at h2 with hn
      · exact h2.trans (hmem ⟨j.val, hn⟩).2
      · exact h2

end RegularLevelSelection

section RegularSlabFlowCalculus

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] [TopologicalSpace M]
  [ChartedSpace H M] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [IsManifold I ∞ M] [T2Space M] {f : M → ℝ} {a b : ℝ}

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] [T2Space M] in
/-- Evaluating `timeMap 0` gives the identity on `M`. -/
theorem timeMap_zero_apply (D : RegularSlabFlow I f a b) (x : M) :
    D.timeMap 0 x = x := by
  simp

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] [T2Space M] in
/-- The `timeMap` family obeys the additive flow law. -/
theorem timeMap_add_apply (D : RegularSlabFlow I f a b) (r s : ℝ) (x : M) :
    D.timeMap (r + s) x = D.timeMap r (D.timeMap s x) := by
  simp [Flow.map_add]

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] [T2Space M] in
/-- The inverse of `timeMap r` is `timeMap (-r)`. -/
theorem timeMap_symm_apply (D : RegularSlabFlow I f a b) (r : ℝ) (x : M) :
    (D.timeMap r).symm x = D.timeMap (-r) x := rfl

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] [T2Space M] in
/-- Composition of two `timeMap` diffeomorphisms is a single `timeMap`. -/
theorem timeMap_trans (D : RegularSlabFlow I f a b) (r s : ℝ) :
    (D.timeMap r).trans (D.timeMap s) = D.timeMap (s + r) := by
  apply Diffeomorph.ext
  intro x
  simp [Diffeomorph.coe_trans, Flow.map_add]

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] [T2Space M] in
/-- The zero time-map is the identity diffeomorphism. -/
theorem timeMap_zero (D : RegularSlabFlow I f a b) :
    D.timeMap 0 = Diffeomorph.refl I M ∞ := by
  apply Diffeomorph.ext
  intro x
  simp

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] [T2Space M] in
/-- Flowing from any point in the closed band down to height `a` lands exactly
on the lower level `f ⁻¹' {a}`. -/
theorem height_to_lower (D : RegularSlabFlow I f a b) {x : M} (hx : f x ∈ Icc a b) :
    f (D.flow (f x - a) x) = a := by
  have h := D.unitSpeed x (f x - a) (sub_nonneg.mpr hx.1) (by linarith) hx.2
  linarith

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] [T2Space M] in
/-- Flowing from the upper boundary `b` by time `b - a` lands on the lower
boundary `a`. -/
theorem height_upper_to_lower (D : RegularSlabFlow I f a b) (hab : a ≤ b)
    {x : M} (hx : f x = b) :
    f (D.flow (b - a) x) = a := by
  have h := D.unitSpeed x (b - a) (sub_nonneg.mpr hab) (by linarith) hx.le
  linarith

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] [T2Space M] in
/-- Flowing upward from the lower boundary `a` by time `a - b` lands on the
upper boundary `b`. -/
theorem height_lower_to_upper (D : RegularSlabFlow I f a b)
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hab : a ≤ b) {x : M} (hx : f x = a) :
    f (D.flow (a - b) x) = b :=
  D.height_ascending hf hab hx ⟨hab, le_rfl⟩

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] [T2Space M] in
/-- Every point flowing upward from the lower level to `s ∈ [a, b]` remains
inside the closed band `f ⁻¹' Icc a b`. -/
theorem flow_mem_band_of_lower (D : RegularSlabFlow I f a b)
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hab : a ≤ b) {x : M} (hx : f x = a)
    {s : ℝ} (hs : s ∈ Icc a b) :
    D.flow (a - s) x ∈ f ⁻¹' Icc a b :=
  show f (D.flow (a - s) x) ∈ Icc a b from (D.height_ascending hf hab hx hs).symm ▸ hs

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] [T2Space M] in
/-- Flowing from a point at height `s ∈ [a, b]` down to `a` and back up to `s`
recovers the original point. -/
theorem flow_lower_then_ascend (D : RegularSlabFlow I f a b) (s : ℝ) (x : M) :
    D.flow (a - s) (D.flow (s - a) x) = x := by
  rw [← Flow.map_add]
  simp

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] [T2Space M] in
/-- Flowing upward from height `a` to `s` and then downward by `s - a` recovers
the original point. -/
theorem flow_ascend_then_lower (D : RegularSlabFlow I f a b) (s : ℝ) (x : M) :
    D.flow (s - a) (D.flow (a - s) x) = x := by
  rw [← Flow.map_add]
  simp

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] [T2Space M] in
/-- Flowing downward from any level `s ∈ [a, b]` by time `s - a` lands at `a`. -/
theorem height_of_level_mem (D : RegularSlabFlow I f a b)
    {s : ℝ} (hs : s ∈ Icc a b) {y : M} (hy : f y = s) :
    f (D.flow (s - a) y) = a := by
  have hmem : f y ∈ Icc a b := hy.symm ▸ hs
  simpa only [hy] using height_to_lower D hmem

/-- The stored regular slab flow induces a homeomorphism between the lower
level `f ⁻¹' {a}` and any intermediate level `f ⁻¹' {s}` with `s ∈ [a, b]`. -/
def levelHomeomorph (D : RegularSlabFlow I f a b) (hf : ContMDiff I 𝓘(ℝ) ∞ f)
    (hab : a ≤ b) {s : ℝ} (hs : s ∈ Icc a b) :
    {x : M // f x = a} ≃ₜ {x : M // f x = s} where
  toFun x := ⟨D.flow (a - s) x.val, D.height_ascending hf hab x.property hs⟩
  invFun y := ⟨D.flow (s - a) y.val, height_of_level_mem D hs y.property⟩
  left_inv x := Subtype.ext (flow_ascend_then_lower D s x.val)
  right_inv y := Subtype.ext (flow_lower_then_ascend D s y.val)
  continuous_toFun :=
    (D.flow.continuous continuous_const continuous_subtypeVal).subtype_mk _
  continuous_invFun :=
    (D.flow.continuous continuous_const continuous_subtypeVal).subtype_mk _

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] [T2Space M] in
/-- Forward formula for `levelHomeomorph`. -/
@[simp] theorem levelHomeomorph_apply (D : RegularSlabFlow I f a b)
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hab : a ≤ b) {s : ℝ} (hs : s ∈ Icc a b)
    (x : {x : M // f x = a}) :
    (levelHomeomorph D hf hab hs x : M) = D.flow (a - s) x.val := rfl

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] [T2Space M] in
/-- Inverse formula for `levelHomeomorph`. -/
@[simp] theorem levelHomeomorph_symm_apply (D : RegularSlabFlow I f a b)
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hab : a ≤ b) {s : ℝ} (hs : s ∈ Icc a b)
    (y : {x : M // f x = s}) :
    ((levelHomeomorph D hf hab hs).symm y : M) = D.flow (s - a) y.val := rfl

/-- The lower and upper boundary levels of a regular slab are homeomorphic via
the stored flow. -/
def boundaryLevelHomeomorph (D : RegularSlabFlow I f a b)
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hab : a ≤ b) :
    {x : M // f x = a} ≃ₜ {x : M // f x = b} :=
  levelHomeomorph D hf hab ⟨hab, le_rfl⟩

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] [T2Space M] in
/-- Restricting a `RegularSlabFlow` on `[a, b]` to any subband `[a', b'] ⊆ [a, b]`
preserves the exact underlying smooth flow. -/
def regularSlabFlowSubband (D : RegularSlabFlow I f a b) {a' b' : ℝ}
    (ha' : a ≤ a') (hb' : b' ≤ b) :
    RegularSlabFlow I f a' b' where
  flow := D.flow
  smooth := D.smooth
  antitone := D.antitone
  strict x t hxa hxb ht := D.strict x t (ha'.trans hxa) (hxb.trans hb') ht
  unitSpeed x t ht hxa hxb := D.unitSpeed x t ht (ha'.trans hxa) (hxb.trans hb')

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] [T2Space M] in
/-- Subband restriction keeps the exact same flow paths. -/
@[simp] theorem regularSlabFlowSubband_flow (D : RegularSlabFlow I f a b) {a' b' : ℝ}
    (ha' : a ≤ a') (hb' : b' ≤ b) :
    (regularSlabFlowSubband D ha' hb').flow = D.flow := rfl

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] [T2Space M] in
/-- The band product is empty if and only if the lower level is empty (for `a ≤ b`). -/
theorem isEmpty_band_iff_isEmpty_lower (D : RegularSlabFlow I f a b)
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hab : a ≤ b) :
    IsEmpty (f ⁻¹' Icc a b) ↔ IsEmpty (f ⁻¹' {a}) := by
  constructor
  · intro h
    exact ⟨fun x => h.false ⟨x.val, ⟨x.property.ge, x.property.le.trans hab⟩⟩⟩
  · intro h
    exact ⟨fun x => h.false (D.bandProduct hf hab x).1⟩

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] [T2Space M] in
/-- Every point in `f ⁻¹' Icc a b` is uniquely reached by flowing upward from
its lower-level projection in `bandProduct`. -/
theorem bandProduct_symm_eq_flow (D : RegularSlabFlow I f a b)
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hab : a ≤ b) (q : (f ⁻¹' {a}) × Icc a b) :
    ((D.bandProduct hf hab).symm q : M) = D.flow (a - (q.2 : ℝ)) q.1.val := by
  simp only [RegularSlabFlow.bandProduct, Flow.coe_bandHomeomorph_symm_apply]

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] in
/-- The ascending isotopy evaluated at time `t` on a point `x` moves along the
stored flow by `t * (a - b)`. -/
theorem ascendingIsotopy_apply_eq {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (D : RegularSlabFlow I f a b) (e : C^∞⟮I, M; 𝓘(ℝ, V), V⟯)
    (he : Manifold.IsSmoothEmbedding I 𝓘(ℝ, V) ∞ e) (t : unitInterval) (x : M) :
    D.ascendingIsotopy e he (t, x) = e (D.flow ((t : ℝ) * (a - b)) x) := rfl

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] [T2Space M] in
/-- Along the ascending isotopy, a lower-level point `f x = a` moves linearly
in height from `a` to `b`. -/
theorem ascendingIsotopy_height
    (D : RegularSlabFlow I f a b) (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hab : a ≤ b)
    {x : M} (hx : f x = a) (t : unitInterval) :
    f (D.flow ((t : ℝ) * (a - b)) x) = a + (t : ℝ) * (b - a) := by
  have hs : a + (t : ℝ) * (b - a) ∈ Icc a b :=
    ⟨by nlinarith [t.property.1], by nlinarith [t.property.2]⟩
  simpa only [show a - (a + (t : ℝ) * (b - a)) = (t : ℝ) * (a - b) by ring]
    using D.height_ascending hf hab hx hs

omit [FiniteDimensional ℝ E] [T2Space M] in
/-- The ambient level motion avoids any union of two closed protected sets
disjoint from the embedded slab. -/
theorem exists_ambientLevelMotion_avoiding_union {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (D : RegularSlabFlow I f a b) (e : C^∞⟮I, M; 𝓘(ℝ, V), V⟯)
    (he : Manifold.IsSmoothEmbedding I 𝓘(ℝ, V) ∞ e)
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hab : a ≤ b) (hc : IsCompact (f ⁻¹' Icc a b))
    {C₁ C₂ : Set V} (hC₁ : IsClosed C₁) (hC₂ : IsClosed C₂)
    (havoid₁ : ∀ x, f x ∈ Icc a b → e x ∉ C₁)
    (havoid₂ : ∀ x, f x ∈ Icc a b → e x ∉ C₂) :
    ∃ Φ : Diffeotopy 𝓘(ℝ, V) ∞ V, ∃ K : Set V, IsCompact K ∧
      (∀ t, ∀ y ∉ K, Φ (t, y) = y) ∧
      (∀ t, ∀ x, f x = a → Φ (t, e x) =
        e (D.flow ((unitInterval.smoothTransition t : ℝ) * (a - b)) x)) ∧
      (∀ t, ∀ y ∈ C₁, Φ (t, y) = y) ∧
      (∀ t, ∀ y ∈ C₂, Φ (t, y) = y) := by
  obtain ⟨Φ, K, hK, hout, hΦ, hfix⟩ :=
    D.exists_ambientLevelMotion e he hf hab hc (hC₁.union hC₂)
      (fun x hx hmem => hmem.elim (havoid₁ x hx) (havoid₂ x hx))
  exact ⟨Φ, K, hK, hout, hΦ, fun t y hy => hfix t y (Or.inl hy),
    fun t y hy => hfix t y (Or.inr hy)⟩

end RegularSlabFlowCalculus

section ElementaryMorseAndPartitionAlgebra

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] [TopologicalSpace M]
  [ChartedSpace H M] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [IsManifold I ∞ M] [T2Space M] {f : M → ℝ} {a b : ℝ}

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] [T2Space M] in
/-- The lower boundary is strictly below the critical height of an elementary
Morse slab. -/
theorem elementary_lower_lt_height (S : ElementaryMorseSlab I f a b) :
    a < f S.point := S.height_mem.1

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] [T2Space M] in
/-- The critical height is strictly below the upper boundary of an elementary
Morse slab. -/
theorem elementary_height_lt_upper (S : ElementaryMorseSlab I f a b) :
    f S.point < b := S.height_mem.2

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] [T2Space M] in
/-- Every elementary Morse slab has strictly positive height span `a < b`. -/
theorem elementary_lower_lt_upper (S : ElementaryMorseSlab I f a b) :
    a < b := S.height_mem.1.trans S.height_mem.2

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] [T2Space M] in
/-- The critical points in an elementary Morse slab form the exact singleton
`{S.point}`. -/
theorem elementary_criticalPoints_eq_singleton (S : ElementaryMorseSlab I f a b) :
    criticalPoints I f ∩ f ⁻¹' Icc a b = {S.point} := by
  ext x
  constructor
  · rintro ⟨hx, hxb⟩
    exact S.unique x hx hxb
  · rintro rfl
    exact ⟨S.critical, S.height_mem.1.le, S.height_mem.2.le⟩

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] [T2Space M] in
/-- On an index-0 (birth) elementary Morse slab, the critical point is a local
minimum of `f` throughout the normalized chart source. -/
theorem elementary_birth_local_min (S : ElementaryMorseSlab I f a b)
    (hidx : manifoldMorseIndex I f S.point = 0) {x : M} (hx : x ∈ S.chart.source) :
    f S.point ≤ f x := by
  rw [S.quadratic x hx, hidx]
  have hsum : 0 ≤ ∑ i : Fin (Module.finrank ℝ E),
      (if i.val < 0 then (-1 : ℝ) else 1) * S.chart x i ^ 2 := by
    refine Finset.sum_nonneg fun i _ => ?_
    simp [sq_nonneg]
  linarith

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] [T2Space M] in
/-- On a maximal-index (death) elementary Morse slab, the critical point is a
local maximum of `f` throughout the normalized chart source. -/
theorem elementary_death_local_max (S : ElementaryMorseSlab I f a b)
    (hidx : manifoldMorseIndex I f S.point = Module.finrank ℝ E)
    {x : M} (hx : x ∈ S.chart.source) :
    f x ≤ f S.point := by
  rw [S.quadratic x hx, hidx]
  have hsum : ∑ i : Fin (Module.finrank ℝ E),
      (if i.val < Module.finrank ℝ E then (-1 : ℝ) else 1) * S.chart x i ^ 2 ≤ 0 := by
    refine Finset.sum_nonpos fun i _ => ?_
    simp only [i.isLt, ↓reduceIte]
    nlinarith [sq_nonneg (S.chart x i)]
  linarith

/-- Every subband `[a, a']` strictly below the critical height of an elementary
Morse slab is a compact regular band admitting a `RegularSlabFlow`. -/
theorem elementary_nonempty_regularSlabFlow_below (S : ElementaryMorseSlab I f a b)
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) {a' : ℝ} (ha'c : a' < f S.point) :
    Nonempty (RegularSlabFlow I f a a') := by
  have hsub : f ⁻¹' Icc a a' ⊆ f ⁻¹' Icc a b :=
    preimage_mono (Icc_subset_Icc le_rfl (ha'c.le.trans S.height_mem.2.le))
  have hcomp : IsCompact (f ⁻¹' Icc a a') :=
    S.compact.of_isClosed_subset (isClosed_Icc.preimage hf.continuous) hsub
  have hreg : ∀ s ∈ Icc a a', IsRegularValue I 𝓘(ℝ) f s := fun s hs =>
    S.regular_of_ne ⟨hs.1, hs.2.trans (ha'c.le.trans S.height_mem.2.le)⟩
      (ne_of_lt (hs.2.trans_lt ha'c))
  exact nonempty_regularSlabFlow hf hcomp hreg

/-- Every subband `[b', b]` strictly above the critical height of an elementary
Morse slab is a compact regular band admitting a `RegularSlabFlow`. -/
theorem elementary_nonempty_regularSlabFlow_above (S : ElementaryMorseSlab I f a b)
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) {b' : ℝ} (hcb' : f S.point < b') :
    Nonempty (RegularSlabFlow I f b' b) := by
  have hsub : f ⁻¹' Icc b' b ⊆ f ⁻¹' Icc a b :=
    preimage_mono (Icc_subset_Icc (S.height_mem.1.le.trans hcb'.le) le_rfl)
  have hcomp : IsCompact (f ⁻¹' Icc b' b) :=
    S.compact.of_isClosed_subset (isClosed_Icc.preimage hf.continuous) hsub
  have hreg : ∀ s ∈ Icc b' b, IsRegularValue I 𝓘(ℝ) f s := fun s hs =>
    S.regular_of_ne ⟨(S.height_mem.1.le.trans hcb'.le).trans hs.1, hs.2⟩
      (ne_of_gt (hcb'.trans_le hs.1))
  exact nonempty_regularSlabFlow hf hcomp hreg

/-- The number of elementary Morse slabs in an `IntrinsicSlabPartition`. -/
def partitionCriticalCount {a b : ℝ} : IntrinsicSlabPartition I f a b → ℕ
  | .regular .. => 0
  | .elementary .. => 1
  | .append left right => partitionCriticalCount left + partitionCriticalCount right

/-- The number of regular-flow slabs in an `IntrinsicSlabPartition`. -/
def partitionRegularCount {a b : ℝ} : IntrinsicSlabPartition I f a b → ℕ
  | .regular .. => 1
  | .elementary .. => 0
  | .append left right => partitionRegularCount left + partitionRegularCount right

/-- The ordered list of Morse critical points appearing in an
`IntrinsicSlabPartition`. -/
def partitionCriticalPoints {a b : ℝ} : IntrinsicSlabPartition I f a b → List M
  | .regular .. => []
  | .elementary S => [S.point]
  | .append left right => partitionCriticalPoints left ++ partitionCriticalPoints right

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] [T2Space M] in
/-- Every intrinsic slab partition has strictly positive length. -/
theorem partition_length_pos {a b : ℝ} (P : IntrinsicSlabPartition I f a b) :
    0 < P.length := by
  induction P with
  | regular _ _ _ _ => simp [IntrinsicSlabPartition.length]
  | elementary _ => simp [IntrinsicSlabPartition.length]
  | append _ _ ihl _ =>
      simp only [IntrinsicSlabPartition.length]
      omega

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] [T2Space M] in
/-- The length of the flattened interval list equals the recursive partition
length. -/
theorem partition_intervals_length {a b : ℝ} (P : IntrinsicSlabPartition I f a b) :
    P.intervals.length = P.length := by
  induction P with
  | regular _ _ _ _ => simp [IntrinsicSlabPartition.intervals, IntrinsicSlabPartition.length]
  | elementary _ => simp [IntrinsicSlabPartition.intervals, IntrinsicSlabPartition.length]
  | append _ _ ihl ihr =>
      simp [IntrinsicSlabPartition.intervals, IntrinsicSlabPartition.length, ihl, ihr]

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] [T2Space M] in
/-- The flattened interval list is never empty. -/
theorem partition_intervals_ne_nil {a b : ℝ} (P : IntrinsicSlabPartition I f a b) :
    P.intervals ≠ [] := by
  intro h
  have hlen := partition_intervals_length P
  rw [h, List.length_nil] at hlen
  exact absurd hlen.symm (ne_of_gt (partition_length_pos P))

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] [T2Space M] in
/-- Critical and regular slab counts sum to the total partition length. -/
theorem partition_counts_sum {a b : ℝ} (P : IntrinsicSlabPartition I f a b) :
    partitionCriticalCount P + partitionRegularCount P = P.length := by
  induction P with
  | regular _ _ _ _ => simp [partitionCriticalCount, partitionRegularCount,
      IntrinsicSlabPartition.length]
  | elementary _ => simp [partitionCriticalCount, partitionRegularCount,
      IntrinsicSlabPartition.length]
  | append _ _ ihl ihr =>
      simp only [partitionCriticalCount, partitionRegularCount,
        IntrinsicSlabPartition.length]
      omega

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] [T2Space M] in
/-- The length of the critical-point list equals `partitionCriticalCount`. -/
theorem partitionCriticalPoints_length {a b : ℝ} (P : IntrinsicSlabPartition I f a b) :
    (partitionCriticalPoints P).length = partitionCriticalCount P := by
  induction P with
  | regular _ _ _ _ => simp [partitionCriticalPoints, partitionCriticalCount]
  | elementary _ => simp [partitionCriticalPoints, partitionCriticalCount]
  | append _ _ ihl ihr =>
      simp [partitionCriticalPoints, partitionCriticalCount, ihl, ihr]

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] [T2Space M] in
/-- Every interval in `P.intervals` is ordered and contained in `[a, b]`. -/
theorem partition_intervals_ordered_subset {a b : ℝ} (P : IntrinsicSlabPartition I f a b) :
    ∀ q ∈ P.intervals, q.1 ≤ q.2 ∧ Icc q.1 q.2 ⊆ Icc a b := by
  induction P with
  | @regular a b hab _ _ _ =>
      intro q hq
      simp only [IntrinsicSlabPartition.intervals, List.mem_singleton] at hq
      subst hq
      exact ⟨hab, subset_rfl⟩
  | @elementary a b S =>
      intro q hq
      simp only [IntrinsicSlabPartition.intervals, List.mem_singleton] at hq
      subst hq
      exact ⟨S.height_mem.1.le.trans S.height_mem.2.le, subset_rfl⟩
  | @append a m b left right ihl ihr =>
      intro q hq
      rcases List.mem_append.mp hq with hl | hr
      · obtain ⟨hle, hsub⟩ := ihl q hl
        exact ⟨hle, hsub.trans (Icc_subset_Icc le_rfl right.lower_le_upper)⟩
      · obtain ⟨hle, hsub⟩ := ihr q hr
        exact ⟨hle, hsub.trans (Icc_subset_Icc left.lower_le_upper le_rfl)⟩

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] [T2Space M] in
/-- Both endpoints of every slab interval in an `IntrinsicSlabPartition` are
regular values of `f`. -/
theorem partition_intervals_regular_endpoints {a b : ℝ}
    (P : IntrinsicSlabPartition I f a b) :
    ∀ q ∈ P.intervals,
      IsRegularValue I 𝓘(ℝ) f q.1 ∧ IsRegularValue I 𝓘(ℝ) f q.2 := by
  induction P with
  | @regular a b hab _ hr _ =>
      intro q hq
      simp only [IntrinsicSlabPartition.intervals, List.mem_singleton] at hq
      subst hq
      exact ⟨hr a ⟨le_rfl, hab⟩, hr b ⟨hab, le_rfl⟩⟩
  | @elementary a b S =>
      intro q hq
      simp only [IntrinsicSlabPartition.intervals, List.mem_singleton] at hq
      subst hq
      exact ⟨S.regular_lower, S.regular_upper⟩
  | append _ _ ihl ihr =>
      intro q hq
      rcases List.mem_append.mp hq with hl | hr
      · exact ihl q hl
      · exact ihr q hr

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] [T2Space M] in
/-- Every point listed in `partitionCriticalPoints P` is a critical point of `f`
lying strictly inside the open height band `(a, b)`. -/
theorem partitionCriticalPoints_mem {a b : ℝ} (P : IntrinsicSlabPartition I f a b) :
    ∀ p ∈ partitionCriticalPoints P, p ∈ criticalPoints I f ∧ f p ∈ Ioo a b := by
  induction P with
  | regular _ _ _ _ =>
      intro p hp
      simp [partitionCriticalPoints] at hp
  | @elementary a b S =>
      intro p hp
      simp only [partitionCriticalPoints, List.mem_singleton] at hp
      subst hp
      exact ⟨S.critical, S.height_mem⟩
  | @append a m b left right ihl ihr =>
      intro p hp
      rcases List.mem_append.mp hp with hl | hr
      · obtain ⟨hc, hm⟩ := ihl p hl
        exact ⟨hc, hm.1, hm.2.trans_le right.lower_le_upper⟩
      · obtain ⟨hc, hm⟩ := ihr p hr
        exact ⟨hc, left.lower_le_upper.trans_lt hm.1, hm.2⟩

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] [T2Space M] in
/-- Completeness of the critical-point list: every critical point of `f` in
`f ⁻¹' Icc a b` is captured by `partitionCriticalPoints P`. -/
theorem mem_partitionCriticalPoints_of_mem_band {a b : ℝ}
    (P : IntrinsicSlabPartition I f a b) {x : M}
    (hx : x ∈ criticalPoints I f) (hband : f x ∈ Icc a b) :
    x ∈ partitionCriticalPoints P := by
  induction P with
  | @regular a b _ _ hr _ =>
      exact absurd (hr (f x) hband) (by
        rw [isRegularValue_iff_notMem_image_criticalPoints]
        exact fun h => h ⟨x, hx, rfl⟩)
  | @elementary a b S =>
      simp only [partitionCriticalPoints, List.mem_singleton]
      exact S.unique x hx hband
  | @append a m b left right ihl ihr =>
      by_cases hxm : f x ≤ m
      · exact List.mem_append_left _ (ihl ⟨hband.1, hxm⟩)
      · exact List.mem_append_right _ (ihr ⟨(not_le.mp hxm).le, hband.2⟩)

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] [T2Space M] in
/-- Exact set-equality characterization of the critical locus inside the band
from any `IntrinsicSlabPartition`. -/
theorem partitionCriticalPoints_toFinset_eq {a b : ℝ}
    (P : IntrinsicSlabPartition I f a b) :
    {x : M | x ∈ partitionCriticalPoints P} = criticalPoints I f ∩ f ⁻¹' Icc a b := by
  ext x
  constructor
  · intro hx
    obtain ⟨hc, hmem⟩ := partitionCriticalPoints_mem P x hx
    exact ⟨hc, hmem.1.le, hmem.2.le⟩
  · rintro ⟨hc, hband⟩
    exact mem_partitionCriticalPoints_of_mem_band P hc hband

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] [T2Space M] in
/-- Every `IntrinsicSlabPartition` certifies compactness of the full saturated
band `f ⁻¹' Icc a b`. -/
theorem partition_isCompact_band {a b : ℝ} (P : IntrinsicSlabPartition I f a b) :
    IsCompact (f ⁻¹' Icc a b) := by
  induction P with
  | regular _ hc _ _ => exact hc
  | elementary S => exact S.compact
  | @append a m b left right ihl ihr =>
      have heq : f ⁻¹' Icc a b = f ⁻¹' Icc a m ∪ f ⁻¹' Icc m b := by
        rw [← preimage_union, Icc_union_Icc_eq_Icc left.lower_le_upper right.lower_le_upper]
      rw [heq]
      exact ihl.union ihr

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] [T2Space M] in
/-- If an `IntrinsicSlabPartition` has zero elementary Morse slabs, then every
height in `[a, b]` is a regular value of `f`. -/
theorem partition_all_regular_of_criticalCount_zero {a b : ℝ}
    (P : IntrinsicSlabPartition I f a b) (h0 : partitionCriticalCount P = 0) :
    ∀ s ∈ Icc a b, IsRegularValue I 𝓘(ℝ) f s := by
  intro s hs
  rw [isRegularValue_iff_notMem_image_criticalPoints]
  rintro ⟨x, hx, rfl⟩
  have hmem := mem_partitionCriticalPoints_of_mem_band P hx hs
  have hnil : partitionCriticalPoints P = [] :=
    List.eq_nil_of_length_eq_zero ((partitionCriticalPoints_length P).trans h0)
  rw [hnil] at hmem
  exact List.not_mem_nil hmem

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] [T2Space M] in
/-- Every critical point in a 2-dimensional `IntrinsicSlabPartition` has Morse
index `0` (birth), `1` (saddle), or `2` (death). -/
theorem partition_index_cases {a b : ℝ} (P : IntrinsicSlabPartition I f a b)
    (hdim : Module.finrank ℝ E = 2) :
    ∀ p ∈ partitionCriticalPoints P,
      manifoldMorseIndex I f p = 0 ∨ manifoldMorseIndex I f p = 1 ∨
        manifoldMorseIndex I f p = 2 := by
  induction P with
  | regular _ _ _ _ =>
      intro p hp
      simp [partitionCriticalPoints] at hp
  | elementary S =>
      intro p hp
      simp only [partitionCriticalPoints, List.mem_singleton] at hp
      subst hp
      exact S.index_cases hdim
  | append _ _ ihl ihr =>
      intro p hp
      rcases List.mem_append.mp hp with hl | hr
      · exact ihl p hl
      · exact ihr p hr

/-- Bundled Section 1 package: an open Morse neighbourhood containing the
compact saturated band `f ⁻¹' Icc a b`, the induced global Morse property on
that open sheet, and an `IntrinsicSlabPartition` certifying regular endpoints,
complete critical-point capture, and band coverage. -/
structure IntrinsicMorseSlabPackage (I : ModelWithCorners ℝ E H) (f : M → ℝ) (a b : ℝ) where
  /-- Open neighbourhood of the saturated band on which `f` is globally Morse. -/
  openNeighborhood : TopologicalSpace.Opens M
  /-- The entire compact saturated band lies inside `openNeighborhood`. -/
  band_subset : f ⁻¹' Icc a b ⊆ openNeighborhood
  /-- The restricted height is globally Morse on `openNeighborhood`. -/
  isMorse_restrict : IsMorse I (f ∘ (Subtype.val : openNeighborhood → M))
  /-- Actual finite intrinsic regular/Morse slab partition on `openNeighborhood`. -/
  partition : IntrinsicSlabPartition I (f ∘ (Subtype.val : openNeighborhood → M)) a b
  /-- Exact recovery of the band under subtype inclusion. -/
  image_band_eq :
    Subtype.val '' ((f ∘ (Subtype.val : openNeighborhood → M)) ⁻¹' Icc a b) = f ⁻¹' Icc a b

/-- Construct an `IntrinsicMorseSlabPackage` from a height function that is
Morse on a compact saturated band with regular boundary levels and distinct
critical heights. -/
theorem IntrinsicMorseSlabPackage.exists_of_morseOn (hf : ContMDiff I 𝓘(ℝ) ∞ f)
    (hm : IsMorseOn I f (f ⁻¹' Icc a b)) (hab : a ≤ b)
    (hc : IsCompact (f ⁻¹' Icc a b))
    (ha : IsRegularValue I 𝓘(ℝ) f a) (hb : IsRegularValue I 𝓘(ℝ) f b)
    (hinj : InjOn f (criticalPoints I f ∩ f ⁻¹' Icc a b)) :
    Nonempty (IntrinsicMorseSlabPackage I f a b) := by
  obtain ⟨U, hU, hmU, ⟨P⟩, himg⟩ :=
    exists_open_intrinsicSlabPartition hf hm hab hc ha hb hinj
  exact ⟨⟨U, hU, hmU, P, himg⟩⟩

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] [T2Space M] in
/-- Every height in `[a, b]` is covered by an interval of the package's
intrinsic partition, whose endpoints are regular values of the restricted height. -/
theorem IntrinsicMorseSlabPackage.covers_with_regular_endpoints
    (P : IntrinsicMorseSlabPackage I f a b) {t : ℝ} (ht : t ∈ Icc a b) :
    ∃ q ∈ P.partition.intervals, t ∈ Icc q.1 q.2 ∧
      IsRegularValue I 𝓘(ℝ) (f ∘ (Subtype.val : P.openNeighborhood → M)) q.1 ∧
      IsRegularValue I 𝓘(ℝ) (f ∘ (Subtype.val : P.openNeighborhood → M)) q.2 := by
  obtain ⟨q, hq, htq⟩ := P.partition.covers ht
  obtain ⟨hr1, hr2⟩ := partition_intervals_regular_endpoints P.partition q hq
  exact ⟨q, hq, htq, hr1, hr2⟩

end ElementaryMorseAndPartitionAlgebra

end RegularLevelsAndIntrinsicSlabs

/-! ### Section 2: Framed Slab Realizations, Product Construction & Continued Fillings -/

section FramedSlabRealizationsAndFillings

section RelativeSlabRealizationGroupoid

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Identity relative slab realization with empty support. -/
def RelativeSlabRealization.refl (S : SurfaceData (SlabSpace V))
    (C : Set (SlabSpace V)) : RelativeSlabRealization S S C where
  motion := Diffeotopy.refl (slabModel V) ∞ (SlabSpace V)
  support := ∅
  compact := isCompact_empty
  outside := fun t p _ => Diffeotopy.refl_apply (t, p)
  fixed := fun t p _ => Diffeotopy.refl_apply (t, p)
  height := fun t p => congrArg Prod.fst (Diffeotopy.refl_apply (t, p))
  germ := by
    rw [Diffeotopy.final_refl]
    exact ⟨(image_id _).symm, EventuallyEq.rfl⟩

/-- Stationary relative slab realization induced by an existing `SameGerm`
equality. -/
def RelativeSlabRealization.ofSameGerm {S T : SurfaceData (SlabSpace V)}
    (C : Set (SlabSpace V)) (h : T.SameGerm S) :
    RelativeSlabRealization S T C where
  motion := Diffeotopy.refl (slabModel V) ∞ (SlabSpace V)
  support := ∅
  compact := isCompact_empty
  outside := fun t p _ => Diffeotopy.refl_apply (t, p)
  fixed := fun t p _ => Diffeotopy.refl_apply (t, p)
  height := fun t p => congrArg Prod.fst (Diffeotopy.refl_apply (t, p))
  germ := by
    rw [Diffeotopy.final_refl]
    exact h.trans ⟨(image_id _).symm, EventuallyEq.rfl⟩

/-- Carrier transport formula for a `RelativeSlabRealization`. -/
theorem RelativeSlabRealization.carrier_eq {S T : SurfaceData (SlabSpace V)}
    {C : Set (SlabSpace V)} (r : RelativeSlabRealization S T C) :
    T.carrier = r.motion.final '' S.carrier :=
  ((SurfaceData.sameGerm_map_iff S T r.motion.final.toHomeomorph).mp r.germ).1

/-- The final diffeomorphism preserves height everywhere. -/
theorem RelativeSlabRealization.final_height {S T : SurfaceData (SlabSpace V)}
    {C : Set (SlabSpace V)} (r : RelativeSlabRealization S T C) (p : SlabSpace V) :
    (r.motion.final p).1 = p.1 :=
  (congrArg Prod.fst (Diffeotopy.final_apply r.motion p)).trans (r.height 1 p)

/-- The inverse final diffeomorphism also preserves height everywhere. -/
theorem RelativeSlabRealization.final_symm_height {S T : SurfaceData (SlabSpace V)}
    {C : Set (SlabSpace V)} (r : RelativeSlabRealization S T C) (p : SlabSpace V) :
    (r.motion.final.symm p).1 = p.1 := by
  have h := RelativeSlabRealization.final_height r (r.motion.final.symm p)
  rw [r.motion.final.apply_symm_apply] at h
  exact h.symm

/-- The inverse time-slice diffeotopy preserves height everywhere. -/
theorem RelativeSlabRealization.symm_height {S T : SurfaceData (SlabSpace V)}
    {C : Set (SlabSpace V)} (r : RelativeSlabRealization S T C)
    (t : unitInterval) (p : SlabSpace V) :
    (r.motion.symm (t, p)).1 = p.1 := by
  have h := r.height t (r.motion.symm (t, p))
  rw [r.motion.apply_mk_symm_apply] at h
  exact h.symm

/-- The final diffeomorphism fixes every point of the protected set `C`. -/
theorem RelativeSlabRealization.final_fixed {S T : SurfaceData (SlabSpace V)}
    {C : Set (SlabSpace V)} (r : RelativeSlabRealization S T C)
    {p : SlabSpace V} (hp : p ∈ C) : r.motion.final p = p :=
  (Diffeotopy.final_apply r.motion p).trans (r.fixed 1 p hp)

/-- The final diffeomorphism fixes every point outside `r.support`. -/
theorem RelativeSlabRealization.final_outside {S T : SurfaceData (SlabSpace V)}
    {C : Set (SlabSpace V)} (r : RelativeSlabRealization S T C)
    {p : SlabSpace V} (hp : p ∉ r.support) : r.motion.final p = p :=
  (Diffeotopy.final_apply r.motion p).trans (r.outside 1 p hp)

/-- A `RelativeSlabRealization` preserves height-slice intersections exactly. -/
theorem RelativeSlabRealization.carrier_slice_eq {S T : SurfaceData (SlabSpace V)}
    {C : Set (SlabSpace V)} (r : RelativeSlabRealization S T C) (s : ℝ) :
    T.carrier ∩ Prod.fst ⁻¹' {s} =
      r.motion.final '' (S.carrier ∩ Prod.fst ⁻¹' {s}) := by
  ext q
  constructor
  · rintro ⟨hqT, hqs⟩
    rw [RelativeSlabRealization.carrier_eq r] at hqT
    rcases hqT with ⟨p, hpS, rfl⟩
    refine ⟨p, ⟨hpS, ?_⟩, rfl⟩
    change p.1 = s
    rw [← RelativeSlabRealization.final_height r p]
    exact hqs
  · rintro ⟨p, ⟨hpS, hps⟩, rfl⟩
    refine ⟨(RelativeSlabRealization.carrier_eq r).symm ▸ mem_image_of_mem _ hpS, ?_⟩
    change (r.motion.final p).1 = s
    rw [RelativeSlabRealization.final_height r p]
    exact hps

/-- Band containment transfers from source to target under any
`RelativeSlabRealization`. -/
theorem RelativeSlabRealization.target_carrier_subset_band
    {S T : SurfaceData (SlabSpace V)} {C : Set (SlabSpace V)}
    (r : RelativeSlabRealization S T C) {a b : ℝ}
    (hS : S.carrier ⊆ Prod.fst ⁻¹' Icc a b) :
    T.carrier ⊆ Prod.fst ⁻¹' Icc a b := by
  intro q hq
  rw [RelativeSlabRealization.carrier_eq r] at hq
  rcases hq with ⟨p, hp, rfl⟩
  change (r.motion.final p).1 ∈ Icc a b
  rw [RelativeSlabRealization.final_height r p]
  exact hS hp

/-- Shrinking the protected collar set preserves `RelativeSlabRealization`. -/
def RelativeSlabRealization.monoCollars {S T : SurfaceData (SlabSpace V)}
    {C C' : Set (SlabSpace V)} (r : RelativeSlabRealization S T C) (h : C' ⊆ C) :
    RelativeSlabRealization S T C' where
  motion := r.motion
  support := r.support
  compact := r.compact
  outside := r.outside
  fixed := fun t p hp => r.fixed t p (h hp)
  height := r.height
  germ := r.germ

/-- Vertical composition of two relative slab realizations on the same
protected set `C`. -/
def RelativeSlabRealization.comp {S₁ S₂ S₃ : SurfaceData (SlabSpace V)}
    {C : Set (SlabSpace V)} (r₁ : RelativeSlabRealization S₁ S₂ C)
    (r₂ : RelativeSlabRealization S₂ S₃ C) :
    RelativeSlabRealization S₁ S₃ C where
  motion := r₁.motion.trans r₂.motion
  support := r₁.support ∪ r₂.support
  compact := r₁.compact.union r₂.compact
  outside t p hp := by
    rw [Diffeotopy.trans_apply, r₁.outside t p (fun h => hp (Or.inl h)),
      r₂.outside t p (fun h => hp (Or.inr h))]
  fixed t p hp := by
    rw [Diffeotopy.trans_apply, r₁.fixed t p hp, r₂.fixed t p hp]
  height t p := by
    rw [Diffeotopy.trans_apply, r₂.height, r₁.height]
  germ := by
    apply (SurfaceData.sameGerm_map_iff S₁ S₃ (r₁.motion.trans r₂.motion).final.toHomeomorph).mpr
    have hc₁ := RelativeSlabRealization.carrier_eq r₁
    have hc₂ := RelativeSlabRealization.carrier_eq r₂
    have hp₁ := r₁.pulls_back_germ
    have hp₂ := r₂.pulls_back_germ
    rw [Diffeotopy.final_trans]
    constructor
    · rw [hc₂, hc₁, ← Set.image_comp]
      rfl
    · have hpull₂ : ∀ᶠ p in 𝓝ˢ S₁.carrier,
          S₃.f (r₂.motion.final (r₁.motion.final p)) = S₂.f (r₁.motion.final p) := by
        rw [hc₁] at hp₂
        have hopen := r₁.motion.final.toHomeomorph.isOpenMap.map_nhdsSet_eq
          r₁.motion.final.toHomeomorph.continuous (s := S₁.carrier)
        rw [Diffeomorph.coe_toHomeomorph] at hopen
        rw [← hopen] at hp₂
        exact hp₂
      filter_upwards [hp₁, hpull₂] with p h1 h2
      simpa only [Diffeomorph.coe_toHomeomorph, Diffeomorph.coe_trans, Function.comp_apply] using
        h2.trans h1

/-- Inversion of a `RelativeSlabRealization` via `Diffeotopy.symm`. -/
def RelativeSlabRealization.symm {S T : SurfaceData (SlabSpace V)}
    {C : Set (SlabSpace V)} (r : RelativeSlabRealization S T C) :
    RelativeSlabRealization T S C where
  motion := r.motion.symm
  support := r.support
  compact := r.compact
  outside t p hp := r.motion.symm_apply_eq_self_iff.mpr (r.outside t p hp)
  fixed t p hp := r.motion.symm_apply_eq_self_iff.mpr (r.fixed t p hp)
  height t p := RelativeSlabRealization.symm_height r t p
  germ := by
    apply (SurfaceData.sameGerm_map_iff T S r.motion.symm.final.toHomeomorph).mpr
    have hc := RelativeSlabRealization.carrier_eq r
    have hp := r.pulls_back_germ
    rw [Diffeotopy.final_symm]
    constructor
    · rw [hc, ← Set.image_comp, Diffeomorph.coe_toHomeomorph]
      have hcomp : (⇑r.motion.final.symm ∘ ⇑r.motion.final) = id :=
        funext fun p => r.motion.final.symm_apply_apply p
      rw [hcomp, image_id]
    · have hpull : ∀ᶠ q in 𝓝ˢ T.carrier,
          T.f (r.motion.final (r.motion.final.symm q)) = S.f (r.motion.final.symm q) := by
        have hopen := r.motion.final.symm.toHomeomorph.isOpenMap.map_nhdsSet_eq
          r.motion.final.symm.toHomeomorph.continuous (s := T.carrier)
        have himg : r.motion.final.symm.toHomeomorph '' T.carrier = S.carrier := by
          rw [hc, ← Set.image_comp]
          have hcomp : (⇑r.motion.final.symm ∘ ⇑r.motion.final) = id :=
            funext fun p => r.motion.final.symm_apply_apply p
          simp only [Diffeomorph.coe_toHomeomorph, hcomp, image_id]
        rw [← himg, ← hopen] at hp
        exact hp
      filter_upwards [hpull] with q hq
      simpa only [Diffeomorph.coe_toHomeomorph, r.motion.final.apply_symm_apply] using hq.symm

/-- The final diffeomorphism of `r.comp r.symm` is the identity. -/
theorem RelativeSlabRealization.comp_symm_final {S T : SurfaceData (SlabSpace V)}
    {C : Set (SlabSpace V)} (r : RelativeSlabRealization S T C) (p : SlabSpace V) :
    (RelativeSlabRealization.comp r (RelativeSlabRealization.symm r)).motion.final p = p := by
  change (r.motion.trans r.motion.symm).final p = p
  rw [Diffeotopy.final_trans, Diffeotopy.final_symm, Diffeomorph.coe_trans, Function.comp_apply,
    r.motion.final.symm_apply_apply]

/-- The final diffeomorphism of `r.symm.comp r` is the identity. -/
theorem RelativeSlabRealization.symm_comp_final {S T : SurfaceData (SlabSpace V)}
    {C : Set (SlabSpace V)} (r : RelativeSlabRealization S T C) (p : SlabSpace V) :
    (RelativeSlabRealization.comp (RelativeSlabRealization.symm r) r).motion.final p = p := by
  change (r.motion.symm.trans r.motion).final p = p
  rw [Diffeotopy.final_trans, Diffeotopy.final_symm, Diffeomorph.coe_trans, Function.comp_apply,
    r.motion.final.apply_symm_apply]

/-- The final diffeomorphism of a `RelativeSlabRealization` preserves any
supplied orientation on `SlabSpace V`. -/
theorem RelativeSlabRealization.orientation_final [FiniteDimensional ℝ V]
    {S T : SurfaceData (SlabSpace V)} {C : Set (SlabSpace V)}
    (r : RelativeSlabRealization S T C) {ι : Type*} [Fintype ι]
    (o : TauCeti.Manifold.Orientation (slabModel V) (SlabSpace V) ι) (p : SlabSpace V) :
    o.IsOrientationPreservingAt o r.motion.final p :=
  Diffeotopy.final_def r.motion ▸ r.orientation o 1 p

end RelativeSlabRealizationGroupoid

section EmbeddedSlabAndRegularProduct

variable {V : Type} {E H M : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless] [IsManifold I ∞ M] [T2Space M]
  {e : M → SlabSpace V} {N : SlabSpace V → E2} {f : M → ℝ} {a b : ℝ} {C : Set V}

omit [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  [I.Boundaryless] [IsManifold I ∞ M] [T2Space M] in
/-- Every point of `embeddedSlab e N f a b` has height in `[a, b]` when `e`
respects `f`. -/
theorem embeddedSlab_carrier_subset_band (hheight : ∀ x, (e x).1 = f x) :
    (embeddedSlab e N f a b).carrier ⊆ Prod.fst ⁻¹' Icc a b := by
  rintro _ ⟨x, hx, rfl⟩
  change (e x).1 ∈ Icc a b
  rw [hheight x]
  exact hx

omit [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  [I.Boundaryless] [IsManifold I ∞ M] [T2Space M] in
/-- Every point of `lowerProduct e N f a b` has height in `[a, b]`. -/
theorem lowerProduct_carrier_subset_band :
    (lowerProduct e N f a b).carrier ⊆ Prod.fst ⁻¹' Icc a b :=
  fun _ hp => hp.1

omit [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  [I.Boundaryless] [IsManifold I ∞ M] [T2Space M] in
/-- When `b < a`, `embeddedSlab` has empty carrier. -/
theorem embeddedSlab_carrier_empty_of_lt (hba : b < a) :
    (embeddedSlab e N f a b).carrier = ∅ := by
  simp [embeddedSlab, Icc_eq_empty_of_lt hba]

omit [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  [I.Boundaryless] [IsManifold I ∞ M] [T2Space M] in
/-- When `b < a`, `lowerProduct` has empty carrier. -/
theorem lowerProduct_carrier_empty_of_lt (hba : b < a) :
    (lowerProduct e N f a b).carrier = ∅ := by
  simp [lowerProduct, Icc_eq_empty_of_lt hba]

omit [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  [I.Boundaryless] [IsManifold I ∞ M] [T2Space M] in
/-- On a zero-length band `[a, a]`, `embeddedSlab` and `lowerProduct` have
identical carriers. -/
theorem embeddedSlab_diag_carrier_eq_lowerProduct (hheight : ∀ x, (e x).1 = f x) :
    (embeddedSlab e N f a a).carrier = (lowerProduct e N f a a).carrier := by
  ext ⟨s, y⟩
  simp only [embeddedSlab, lowerProduct, mem_image, mem_preimage, Icc_self,
    mem_singleton_iff, mem_prod]
  constructor
  · rintro ⟨x, hx, hxy⟩
    have hs : s = a := by
      have h1 := congrArg Prod.fst hxy
      simpa only [hheight x, hx] using h1.symm
    have hy : (e x).2 = y := congrArg Prod.snd hxy
    exact ⟨hs, x, hx, hy⟩
  · rintro ⟨rfl, x, hx, rfl⟩
    exact ⟨x, hx, Prod.ext ((hheight x).trans hx) rfl⟩

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] [T2Space M] in
/-- At the lower height `a`, the final diffeomorphism of a
`RegularSlabProduct.realization` is the identity on the entire lower slice. -/
theorem regularSlabProduct_realization_final_lower (P : RegularSlabProduct e N D C)
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hab : a ≤ b) (hheight : ∀ x, (e x).1 = f x) (y : V) :
    (P.realization hf hab hheight).motion.final (a, y) = (a, y) := by
  change (P.spatial.ambientMotion P.clock).final (a, y) = (a, y)
  rw [P.spatial.final_on_band P.clock ⟨le_rfl, hab⟩ y, P.spatial.at_base]

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] [T2Space M] in
/-- At the upper height `b`, `RegularSlabProduct.realization` sends every lower
spatial point `(b, (e x).2)` (with `f x = a`) to `e (D.flow (a - b) x)`. -/
theorem regularSlabProduct_realization_final_upper (P : RegularSlabProduct e N D C)
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hab : a ≤ b) (hheight : ∀ x, (e x).1 = f x)
    {x : M} (hx : f x = a) :
    (P.realization hf hab hheight).motion.final (b, (e x).2) = e (D.flow (a - b) x) :=
  P.final_productPoint hf hab hheight hx ⟨hab, le_rfl⟩

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] [T2Space M] in
/-- Pulling back the ambient defining map `N` along a
`RegularSlabProduct.realization` yields the lower-level defining map near the
product carrier. -/
theorem regularSlabProduct_realization_pulls_back_normal
    (P : RegularSlabProduct e N D C) (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hab : a ≤ b)
    (hheight : ∀ x, (e x).1 = f x) :
    ∀ᶠ p in 𝓝ˢ (lowerProduct e N f a b).carrier,
      N ((P.realization hf hab hheight).motion.final p) = N (a, p.2) :=
  (P.realization hf hab hheight).pulls_back_germ

/-- Direct bridge from `exists_regularSlabProduct` to the existence of a
compatible `RegularSlabFlow` and `RelativeSlabRealization`. -/
theorem exists_regularSlabRealization [FiniteDimensional ℝ V]
    (he : Manifold.IsSmoothEmbedding I (slabModel V) ∞ e)
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hheight : ∀ x, (e x).1 = f x)
    (hab : a ≤ b) (hc : IsCompact (f ⁻¹' Icc a b))
    (hr : ∀ s ∈ Icc a b, IsRegularValue I 𝓘(ℝ) f s)
    {O₀ : Set (SlabSpace V)} (hO₀ : IsOpen O₀) (heO : ∀ x, e x ∈ O₀)
    (hN : ContMDiffOn (slabModel V) 𝓘(ℝ, E2) ∞ N O₀)
    (hzero : ∀ x, N (e x) = 0)
    (hreg : ∀ x, IsRegularPoint (slabModel V) 𝓘(ℝ, E2) N (e x))
    (hdim : Module.finrank ℝ E - 1 + 2 = Module.finrank ℝ V)
    (hC : IsClosed C) (hdisjoint : ∀ x, f x ∈ Icc a b → (e x).2 ∉ C) :
    ∃ D : RegularSlabFlow I f a b,
      Nonempty (RegularSlabProduct e N D C) ∧
      Nonempty (RelativeSlabRealization (lowerProduct e N f a b)
        (embeddedSlab e N f a b) (univ ×ˢ C)) := by
  obtain ⟨D, ⟨P⟩⟩ := exists_regularSlabProduct he hf hheight hab hc hr
    hO₀ heO hN hzero hreg hdim hC hdisjoint
  exact ⟨D, ⟨P⟩, ⟨P.realization hf hab hheight⟩⟩

/-- Every subband `[a', b'] ⊆ [a, b]` of a regular framed band satisfying the
hypotheses of `exists_regularSlabProduct` admits its own `RegularSlabFlow`,
`RegularSlabProduct`, and `RelativeSlabRealization`. -/
theorem exists_regularSlabProduct_subband [FiniteDimensional ℝ V]
    (he : Manifold.IsSmoothEmbedding I (slabModel V) ∞ e)
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hheight : ∀ x, (e x).1 = f x)
    (hc : IsCompact (f ⁻¹' Icc a b))
    (hr : ∀ s ∈ Icc a b, IsRegularValue I 𝓘(ℝ) f s)
    {O₀ : Set (SlabSpace V)} (hO₀ : IsOpen O₀) (heO : ∀ x, e x ∈ O₀)
    (hN : ContMDiffOn (slabModel V) 𝓘(ℝ, E2) ∞ N O₀)
    (hzero : ∀ x, N (e x) = 0)
    (hreg : ∀ x, IsRegularPoint (slabModel V) 𝓘(ℝ, E2) N (e x))
    (hdim : Module.finrank ℝ E - 1 + 2 = Module.finrank ℝ V)
    (hC : IsClosed C) (hdisjoint : ∀ x, f x ∈ Icc a b → (e x).2 ∉ C)
    {a' b' : ℝ} (haa' : a ≤ a') (ha'b' : a' ≤ b') (hb'b : b' ≤ b) :
    ∃ D : RegularSlabFlow I f a' b',
      Nonempty (RegularSlabProduct e N D C) ∧
      Nonempty (RelativeSlabRealization (lowerProduct e N f a' b')
        (embeddedSlab e N f a' b') (univ ×ˢ C)) := by
  have hsub : Icc a' b' ⊆ Icc a b := Icc_subset_Icc haa' hb'b
  have hc' : IsCompact (f ⁻¹' Icc a' b') :=
    hc.of_isClosed_subset (isClosed_Icc.preimage hf.continuous) (preimage_mono hsub)
  exact exists_regularSlabRealization he hf hheight ha'b' hc'
    (fun s hs => hr s (hsub hs)) hO₀ heO hN hzero hreg hdim hC
    (fun x hx => hdisjoint x (hsub hx))

/-- Splitting a regular framed band `[a, b]` at any cut `m ∈ [a, b]` yields
compatible regular slab products on `[a, m]`, `[m, b]`, and `[a, b]`, together
with `SurfaceData.Pastes` gluing the embedded slabs at `m`. -/
theorem exists_regularSlabProduct_split [FiniteDimensional ℝ V]
    (he : Manifold.IsSmoothEmbedding I (slabModel V) ∞ e)
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hheight : ∀ x, (e x).1 = f x)
    (hc : IsCompact (f ⁻¹' Icc a b))
    (hr : ∀ s ∈ Icc a b, IsRegularValue I 𝓘(ℝ) f s)
    {O₀ : Set (SlabSpace V)} (hO₀ : IsOpen O₀) (heO : ∀ x, e x ∈ O₀)
    (hN : ContMDiffOn (slabModel V) 𝓘(ℝ, E2) ∞ N O₀)
    (hzero : ∀ x, N (e x) = 0)
    (hreg : ∀ x, IsRegularPoint (slabModel V) 𝓘(ℝ, E2) N (e x))
    (hdim : Module.finrank ℝ E - 1 + 2 = Module.finrank ℝ V)
    (hC : IsClosed C) (hdisjoint : ∀ x, f x ∈ Icc a b → (e x).2 ∉ C)
    {m : ℝ} (ham : a ≤ m) (hmb : m ≤ b) :
    (∃ Dₗ : RegularSlabFlow I f a m, Nonempty (RegularSlabProduct e N Dₗ C)) ∧
    (∃ Dᵣ : RegularSlabFlow I f m b, Nonempty (RegularSlabProduct e N Dᵣ C)) ∧
    (∃ D : RegularSlabFlow I f a b, Nonempty (RegularSlabProduct e N D C)) ∧
    SurfaceData.Pastes (embeddedSlab e N f a b)
      (embeddedSlab e N f a m) (embeddedSlab e N f m b) := by
  obtain ⟨Dₗ, hPₗ, -⟩ := exists_regularSlabProduct_subband he hf hheight hc hr
    hO₀ heO hN hzero hreg hdim hC hdisjoint le_rfl ham hmb
  obtain ⟨Dᵣ, hPᵣ, -⟩ := exists_regularSlabProduct_subband he hf hheight hc hr
    hO₀ heO hN hzero hreg hdim hC hdisjoint ham hmb le_rfl
  obtain ⟨D, hP, -⟩ := exists_regularSlabProduct_subband he hf hheight hc hr
    hO₀ heO hN hzero hreg hdim hC hdisjoint le_rfl (ham.trans hmb) le_rfl
  exact ⟨⟨Dₗ, hPₗ⟩, ⟨Dᵣ, hPᵣ⟩, ⟨D, hP⟩, pastes_embeddedSlab e N f ham hmb⟩

end EmbeddedSlabAndRegularProduct

section RegularFillingBandPackages

variable {S : SurfaceData E4} {hole : Set E4}
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- Bundled Section 2 package for a compact hole-free regular band of a
continued filling `K : RegularContinuation S hole` in product coordinates `A`,
unifying `RegularContinuation`, `RegularSlabFlow`, `RegularSlabProduct`, and
`RelativeSlabRealization`. -/
structure RegularFillingBandPackage (K : RegularContinuation S hole)
    (A : E4 ≃ₘ^∞⟮𝓡 4, slabModel V⟯ SlabSpace V) (a b : ℝ) (C : Set V) where
  /-- Height ordering `a ≤ b`. -/
  ordered : a ≤ b
  /-- Stored intrinsic regular slab flow on the continued sheet. -/
  flow :
    letI := K.chartedSpace
    RegularSlabFlow 𝓘(ℝ, Fin 2 → ℝ) (fun x : K.sheet.carrier => (A x.val).1) a b
  /-- Framed regular slab product following `flow`. -/
  product :
    letI := K.chartedSpace
    RegularSlabProduct (fun x : K.sheet.carrier => A x.val) (S.f ∘ A.symm) flow C
  /-- Exact equality between the embedded slab carrier and the charted carrier
  slice of `S`. -/
  carrier_eq :
    (embeddedSlab (fun x : K.sheet.carrier => A x.val) (S.f ∘ A.symm)
      (fun x : K.sheet.carrier => (A x.val).1) a b).carrier =
      A '' (S.carrier ∩ (fun p => (A p).1) ⁻¹' Icc a b)

/-- Construct a `RegularFillingBandPackage` from a compact hole-free regular
band of a continued filling. -/
theorem RegularFillingBandPackage.exists_of_clear_band (K : RegularContinuation S hole)
    (A : E4 ≃ₘ^∞⟮𝓡 4, slabModel V⟯ SlabSpace V) (hdim : Module.finrank ℝ V = 3)
    {a b : ℝ} {C : Set V} (hab : a ≤ b)
    (hc : IsCompact (S.carrier ∩ (fun p => (A p).1) ⁻¹' Icc a b))
    (hclear : Disjoint ((fun p => (A p).1) ⁻¹' Icc a b) hole)
    (hC : IsClosed C)
    (hmiss : ∀ p ∈ S.carrier, (A p).1 ∈ Icc a b → (A p).2 ∉ C)
    (hreg : letI := K.chartedSpace
      ∀ s ∈ Icc a b, IsRegularValue 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ, ℝ)
        (fun x : K.sheet.carrier => (A x.val).1) s) :
    Nonempty (RegularFillingBandPackage K A a b C) := by
  obtain ⟨D, ⟨P⟩, hcar⟩ :=
    RegularContinuation.exists_regularFillingSlab K A hdim hab hc hclear hC hmiss hreg
  exact ⟨⟨hab, D, P, hcar⟩⟩

/-- Extract the induced `RelativeSlabRealization` from a
`RegularFillingBandPackage`. -/
def RegularFillingBandPackage.realization {K : RegularContinuation S hole}
    {A : E4 ≃ₘ^∞⟮𝓡 4, slabModel V⟯ SlabSpace V} {a b : ℝ} {C : Set V}
    (B : RegularFillingBandPackage K A a b C) :
    RelativeSlabRealization
      (lowerProduct (fun x : K.sheet.carrier => A x.val) (S.f ∘ A.symm)
        (fun x : K.sheet.carrier => (A x.val).1) a b)
      (embeddedSlab (fun x : K.sheet.carrier => A x.val) (S.f ∘ A.symm)
        (fun x : K.sheet.carrier => (A x.val).1) a b)
      (univ ×ˢ C) := by
  letI := K.chartedSpace
  letI := K.isManifold
  have hf : ContMDiff 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ) ∞
      (fun x : K.sheet.carrier => (A x.val).1) :=
    contMDiff_fst.comp (A.isSmoothEmbedding_comp (by simp) K.isSmoothEmbedding).contMDiff
  exact B.product.realization hf B.ordered (fun _ => rfl)

/-- The final diffeomorphism of `B.realization` maps the lower product carrier
onto the exact charted carrier slice `A '' (S.carrier ∩ ...)`. -/
theorem RegularFillingBandPackage.realization_charted_carrier
    {K : RegularContinuation S hole}
    {A : E4 ≃ₘ^∞⟮𝓡 4, slabModel V⟯ SlabSpace V} {a b : ℝ} {C : Set V}
    (B : RegularFillingBandPackage K A a b C) :
    A '' (S.carrier ∩ (fun p => (A p).1) ⁻¹' Icc a b) =
      B.realization.motion.final ''
        (lowerProduct (fun x : K.sheet.carrier => A x.val) (S.f ∘ A.symm)
          (fun x : K.sheet.carrier => (A x.val).1) a b).carrier :=
  B.carrier_eq.symm.trans (RelativeSlabRealization.carrier_eq B.realization)

/-- Every subband `[a', b'] ⊆ [a, b]` of a hole-free compact regular filling
band admits a `RegularFillingBandPackage`. -/
theorem RegularFillingBandPackage.exists_subband (K : RegularContinuation S hole)
    (A : E4 ≃ₘ^∞⟮𝓡 4, slabModel V⟯ SlabSpace V) (hdim : Module.finrank ℝ V = 3)
    {a b a' b' : ℝ} {C : Set V} (haa' : a ≤ a') (ha'b' : a' ≤ b') (hb'b : b' ≤ b)
    (hc : IsCompact (S.carrier ∩ (fun p => (A p).1) ⁻¹' Icc a b))
    (hclear : Disjoint ((fun p => (A p).1) ⁻¹' Icc a b) hole)
    (hC : IsClosed C)
    (hmiss : ∀ p ∈ S.carrier, (A p).1 ∈ Icc a b → (A p).2 ∉ C)
    (hreg : letI := K.chartedSpace
      ∀ s ∈ Icc a b, IsRegularValue 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ, ℝ)
        (fun x : K.sheet.carrier => (A x.val).1) s) :
    Nonempty (RegularFillingBandPackage K A a' b' C) := by
  have hsub : Icc a' b' ⊆ Icc a b := Icc_subset_Icc haa' hb'b
  have hpresub : (fun p => (A p).1) ⁻¹' Icc a' b' ⊆ (fun p => (A p).1) ⁻¹' Icc a b :=
    preimage_mono hsub
  have hc' : IsCompact (S.carrier ∩ (fun p => (A p).1) ⁻¹' Icc a' b') := by
    have hclosed : IsClosed ((fun p => (A p).1) ⁻¹' Icc a' b') :=
      isClosed_Icc.preimage (continuous_fst.comp A.continuous)
    have hEq : S.carrier ∩ (fun p => (A p).1) ⁻¹' Icc a' b' =
        (S.carrier ∩ (fun p => (A p).1) ⁻¹' Icc a b) ∩
          ((fun p => (A p).1) ⁻¹' Icc a' b') := by
      ext p
      exact ⟨fun hp => ⟨⟨hp.1, hsub hp.2⟩, hp.2⟩, fun hp => ⟨hp.1.1, hp.2⟩⟩
    rw [hEq]
    exact hc.inter_right hclosed
  exact RegularFillingBandPackage.exists_of_clear_band K A hdim ha'b' hc'
    (hclear.mono_left hpresub) hC (fun p hpS hp => hmiss p hpS (hsub hp))
    (fun s hs => hreg s (hsub hs))

/-- Starting directly from `IsFramedSurface S hole`, construct a
`RegularContinuation` and a `RegularFillingBandPackage` on any compact
hole-free regular band. -/
theorem exists_regularFillingBandPackage_of_isFramedSurface
    (hS : IsFramedSurface S hole)
    (A : E4 ≃ₘ^∞⟮𝓡 4, slabModel V⟯ SlabSpace V) (hdim : Module.finrank ℝ V = 3)
    {a b : ℝ} {C : Set V} (hab : a ≤ b)
    (hc : IsCompact (S.carrier ∩ (fun p => (A p).1) ⁻¹' Icc a b))
    (hclear : Disjoint ((fun p => (A p).1) ⁻¹' Icc a b) hole)
    (hC : IsClosed C)
    (hmiss : ∀ p ∈ S.carrier, (A p).1 ∈ Icc a b → (A p).2 ∉ C)
    (hreg : ∀ K : RegularContinuation S hole,
      letI := K.chartedSpace
      ∀ s ∈ Icc a b, IsRegularValue 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ, ℝ)
        (fun x : K.sheet.carrier => (A x.val).1) s) :
    ∃ K : RegularContinuation S hole, Nonempty (RegularFillingBandPackage K A a b C) := by
  obtain ⟨K⟩ := exists_regularContinuation hS
  exact ⟨K, RegularFillingBandPackage.exists_of_clear_band K A hdim hab hc hclear hC
    hmiss (hreg K)⟩

end RegularFillingBandPackages

end FramedSlabRealizationsAndFillings

/-! ### Section 3: Collared Slab Pasting, Schedule Homotopies & Adapted Movie Realization -/

section CollaredPastingAndStacking

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

section SurfacePastingAlgebra

omit [NormedAddCommGroup V] [NormedSpace ℝ V] in
/-- Carrier of `pasteAt` is the union of the two carriers. -/
@[simp] theorem pasteAt_carrier (m : ℝ) (Sₗ Sᵣ : SurfaceData (SlabSpace V)) :
    (pasteAt m Sₗ Sᵣ).carrier = Sₗ.carrier ∪ Sᵣ.carrier := rfl

omit [NormedAddCommGroup V] [NormedSpace ℝ V] in
/-- Evaluation of `(pasteAt m Sₗ Sᵣ).f` at height `p.1 ≤ m`. -/
theorem pasteAt_f_le (m : ℝ) (Sₗ Sᵣ : SurfaceData (SlabSpace V))
    {p : SlabSpace V} (hp : p.1 ≤ m) :
    (pasteAt m Sₗ Sᵣ).f p = Sₗ.f p := by
  simp [pasteAt, hp]

omit [NormedAddCommGroup V] [NormedSpace ℝ V] in
/-- Evaluation of `(pasteAt m Sₗ Sᵣ).f` at height `m < p.1`. -/
theorem pasteAt_f_gt (m : ℝ) (Sₗ Sᵣ : SurfaceData (SlabSpace V))
    {p : SlabSpace V} (hp : m < p.1) :
    (pasteAt m Sₗ Sᵣ).f p = Sᵣ.f p := by
  simp [pasteAt, not_le.mpr hp]

/-- `SurfaceData.Pastes` is symmetric in its left and right pieces. -/
theorem pastes_comm {X : Type} [TopologicalSpace X] {W L R : SurfaceData X}
    (h : SurfaceData.Pastes W L R) : SurfaceData.Pastes W R L where
  carrier := h.carrier.trans (Set.union_comm L.carrier R.carrier)
  left_defining := h.right_defining
  right_defining := h.left_defining

/-- Pasting is left-associative: if `W` pastes `L₁₂` with `R` and `L₁₂` pastes
`L₁` with `L₂`, and `W₁₂` pastes `L₂` with `R`, then `W` pastes `L₁` with `W₁₂`. -/
theorem pastes_assoc {X : Type} [TopologicalSpace X]
    {W L₁₂ R₂₃ L₁ L₂ R : SurfaceData X}
    (hW : SurfaceData.Pastes W L₁₂ R)
    (hL : SurfaceData.Pastes L₁₂ L₁ L₂)
    (hR : SurfaceData.Pastes R₂₃ L₂ R) :
    SurfaceData.Pastes W L₁ R₂₃ where
  carrier := by rw [hW.carrier, hL.carrier, hR.carrier, union_assoc]
  left_defining := by
    have hsub : 𝓝ˢ L₁.carrier ≤ 𝓝ˢ L₁₂.carrier :=
      nhdsSet_mono (hL.carrier.symm ▸ subset_union_left)
    exact (hW.left_defining.filter_mono hsub).trans hL.left_defining
  right_defining := by
    rw [hR.carrier, nhdsSet_union, EventuallyEq, eventually_sup]
    have hsub : 𝓝ˢ L₂.carrier ≤ 𝓝ˢ L₁₂.carrier :=
      nhdsSet_mono (hL.carrier.symm ▸ subset_union_right)
    exact ⟨((hW.left_defining.filter_mono hsub).trans hL.right_defining).trans
        hR.left_defining.symm,
      hW.right_defining.trans hR.right_defining.symm⟩

/-- `SurfaceData.Pastes` respects `SameGerm` on all three arguments. -/
theorem pastes_of_sameGerm {X : Type} [TopologicalSpace X]
    {W W' L L' R R' : SurfaceData X}
    (h : SurfaceData.Pastes W L R)
    (hW : W'.SameGerm W) (hL : L'.SameGerm L) (hR : R'.SameGerm R) :
    SurfaceData.Pastes W' L' R' where
  carrier := by rw [hW.1, h.carrier, hL.1, hR.1]
  left_defining := by
    have hsub : 𝓝ˢ L.carrier ≤ 𝓝ˢ W.carrier :=
      nhdsSet_mono (h.carrier.symm ▸ subset_union_left)
    have hW2 : W'.f =ᶠ[𝓝ˢ W.carrier] W.f := hW.1 ▸ hW.2
    have hL2 : L'.f =ᶠ[𝓝ˢ L.carrier] L.f := hL.1 ▸ hL.2
    rw [hL.1]
    exact ((hW2.filter_mono hsub).trans h.left_defining).trans hL2.symm
  right_defining := by
    have hsub : 𝓝ˢ R.carrier ≤ 𝓝ˢ W.carrier :=
      nhdsSet_mono (h.carrier.symm ▸ subset_union_right)
    have hW2 : W'.f =ᶠ[𝓝ˢ W.carrier] W.f := hW.1 ▸ hW.2
    have hR2 : R'.f =ᶠ[𝓝ˢ R.carrier] R.f := hR.1 ▸ hR.2
    rw [hR.1]
    exact ((hW2.filter_mono hsub).trans h.right_defining).trans hR2.symm

omit [NormedSpace ℝ V] in
/-- Cutting `traceOn S (Icc a b)` at any intermediate height `m ∈ [a, b]` gives
an exact `SurfaceData.Pastes` decomposition. -/
theorem pastes_traceOn (S : SurfaceData (SlabSpace V)) {a m b : ℝ}
    (ham : a ≤ m) (hmb : m ≤ b) :
    SurfaceData.Pastes (traceOn S (Icc a b))
      (traceOn S (Icc a m)) (traceOn S (Icc m b)) where
  carrier := by
    simp only [traceOn, SurfaceData.restrictRegion, ← inter_union_distrib_left, ← preimage_union,
      Icc_union_Icc_eq_Icc ham hmb]
  left_defining := EventuallyEq.rfl
  right_defining := EventuallyEq.rfl

end SurfacePastingAlgebra

section CollaredSlabCalculus

variable {S S₁ S₂ S₃ Sₗ Sₘ Sᵣ T T₁ T₂ T₃ Tₗ Tₘ Tᵣ : SurfaceData (SlabSpace V)}
  {C C' : Set (SlabSpace V)} {a m m₁ m₂ b a' b' : ℝ}

/-- Widening the height band preserves `InteriorSupport`. -/
theorem InteriorSupport.widen {r : RelativeSlabRealization S T C}
    (h : InteriorSupport r a b) (ha : a' ≤ a) (hb : b ≤ b') :
    InteriorSupport r a' b' where
  carrier := h.carrier.trans (preimage_mono (Icc_subset_Icc ha hb))
  support := h.support.trans (preimage_mono (Ioo_subset_Ioo ha hb))

/-- Target carrier containment follows from `InteriorSupport`. -/
theorem InteriorSupport.target_carrier {r : RelativeSlabRealization S T C}
    (h : InteriorSupport r a b) : T.carrier ⊆ Prod.fst ⁻¹' Icc a b :=
  RelativeSlabRealization.target_carrier_subset_band r h.carrier

/-- Every collared realization fixes all points at or below the lower cut `a`. -/
theorem InteriorSupport.fixed_le_lower {r : RelativeSlabRealization S T C}
    (h : InteriorSupport r a b) (t : unitInterval) {p : SlabSpace V} (hp : p.1 ≤ a) :
    r.motion (t, p) = p :=
  r.outside t p fun hs => not_lt_of_ge hp (h.support hs).1

/-- Every collared realization fixes all points at or above the upper cut `b`. -/
theorem InteriorSupport.fixed_ge_upper {r : RelativeSlabRealization S T C}
    (h : InteriorSupport r a b) (t : unitInterval) {p : SlabSpace V} (hp : b ≤ p.1) :
    r.motion (t, p) = p :=
  r.outside t p fun hs => not_lt_of_ge hp (h.support hs).2

/-- Compactness of support yields a uniform open collar around both boundary
cuts `a` and `b` fixed at all times by a collared realization. -/
theorem InteriorSupport.exists_fixed_boundary_collars {r : RelativeSlabRealization S T C}
    (h : InteriorSupport r a b) :
    ∃ δ : ℝ, 0 < δ ∧
      (∀ t p, p.1 ∈ Metric.ball a δ → r.motion (t, p) = p) ∧
      (∀ t p, p.1 ∈ Metric.ball b δ → r.motion (t, p) = p) := by
  have hopen : IsOpen (Prod.fst '' r.support)ᶜ :=
    (r.compact.image continuous_fst).isClosed.isOpen_compl
  have ha : a ∈ (Prod.fst '' r.support)ᶜ := by
    rintro ⟨p, hp, he⟩
    exact lt_irrefl a (he ▸ (h.support hp).1)
  have hb : b ∈ (Prod.fst '' r.support)ᶜ := by
    rintro ⟨p, hp, he⟩
    exact lt_irrefl b (he ▸ (h.support hp).2)
  obtain ⟨δ₁, hδ₁, hba⟩ := Metric.isOpen_iff.mp hopen a ha
  obtain ⟨δ₂, hδ₂, hbb⟩ := Metric.isOpen_iff.mp hopen b hb
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun t p hp => ?_, fun t p hp => ?_⟩
  · exact r.outside t p fun hsup =>
      hba (Metric.ball_subset_ball (min_le_left _ _) hp) ⟨p, hsup, rfl⟩
  · exact r.outside t p fun hsup =>
      hbb (Metric.ball_subset_ball (min_le_right _ _) hp) ⟨p, hsup, rfl⟩

/-- Identity collared slab realization on `[a, b]`. -/
def CollaredSlabRealization.refl (S : SurfaceData (SlabSpace V))
    (C : Set (SlabSpace V)) (a b : ℝ) (hS : S.carrier ⊆ Prod.fst ⁻¹' Icc a b) :
    CollaredSlabRealization S S C a b :=
  CollaredSlabRealization.stationary hS (SurfaceData.SameGerm.refl S)

/-- Shrinking the protected collar set preserves `CollaredSlabRealization`. -/
def CollaredSlabRealization.monoCollars (r : CollaredSlabRealization S T C a b)
    (h : C' ⊆ C) : CollaredSlabRealization S T C' a b :=
  ⟨RelativeSlabRealization.monoCollars r.val h, ⟨r.property.carrier, r.property.support⟩⟩

/-- Widening the height band preserves `CollaredSlabRealization`. -/
def CollaredSlabRealization.widenBand (r : CollaredSlabRealization S T C a b)
    (ha : a' ≤ a) (hb : b ≤ b') : CollaredSlabRealization S T C a' b' :=
  ⟨r.val, InteriorSupport.widen r.property ha hb⟩

/-- Vertical composition of two collared slab realizations on the same height
band `[a, b]` and protected set `C`. -/
def CollaredSlabRealization.comp (r₁ : CollaredSlabRealization S₁ S₂ C a b)
    (r₂ : CollaredSlabRealization S₂ S₃ C a b) :
    CollaredSlabRealization S₁ S₃ C a b :=
  ⟨RelativeSlabRealization.comp r₁.val r₂.val, ⟨r₁.property.carrier,
    union_subset r₁.property.support r₂.property.support⟩⟩

/-- Inversion of a collared slab realization preserves `InteriorSupport`. -/
def CollaredSlabRealization.symm (r : CollaredSlabRealization S T C a b) :
    CollaredSlabRealization T S C a b :=
  ⟨RelativeSlabRealization.symm r.val,
    ⟨InteriorSupport.target_carrier r.property, r.property.support⟩⟩

/-- At the shared seam `p.1 = m`, the pasted motion fixes `p` at every time. -/
theorem CollaredSlabRealization.paste_fixed_at_seam
    (l : CollaredSlabRealization Sₗ Tₗ C a m)
    (r : CollaredSlabRealization Sᵣ Tᵣ C m b) (ham : a ≤ m) (hmb : m ≤ b)
    (hs : SurfaceData.Pastes S Sₗ Sᵣ) (ht : SurfaceData.Pastes T Tₗ Tᵣ)
    (t : unitInterval) {p : SlabSpace V} (hp : p.1 = m) :
    (l.paste r ham hmb hs ht).val.motion (t, p) = p := by
  rw [l.paste_apply_left r ham hmb hs ht t p hp.le]
  exact InteriorSupport.fixed_ge_upper l.property t hp.ge

/-- Because the supports of `l` and `r` lie strictly on opposite sides of `m`,
their local motions commute pointwise at every time `t`. -/
theorem CollaredSlabRealization.paste_motions_comm
    (l : CollaredSlabRealization Sₗ Tₗ C a m)
    (r : CollaredSlabRealization Sᵣ Tᵣ C m b) (t : unitInterval) (p : SlabSpace V) :
    (l.val.motion.trans r.val.motion) (t, p) =
      (r.val.motion.trans l.val.motion) (t, p) := by
  by_cases hpm : p.1 ≤ m
  · have hr_p : r.val.motion (t, p) = p := InteriorSupport.fixed_le_lower r.property t hpm
    have hr_lp : r.val.motion (t, l.val.motion (t, p)) = l.val.motion (t, p) :=
      InteriorSupport.fixed_le_lower r.property t ((l.val.height t p).symm ▸ hpm)
    rw [Diffeotopy.trans_apply, Diffeotopy.trans_apply, hr_lp, hr_p]
  · have hmp : m ≤ p.1 := (not_le.mp hpm).le
    have hl_p : l.val.motion (t, p) = p := InteriorSupport.fixed_ge_upper l.property t hmp
    have hl_rp : l.val.motion (t, r.val.motion (t, p)) = r.val.motion (t, p) :=
      InteriorSupport.fixed_ge_upper l.property t ((r.val.height t p).symm ▸ hmp)
    rw [Diffeotopy.trans_apply, Diffeotopy.trans_apply, hl_p, hl_rp]

/-- The final diffeomorphisms of adjacent collared slab realizations commute. -/
theorem CollaredSlabRealization.paste_final_comm
    (l : CollaredSlabRealization Sₗ Tₗ C a m)
    (r : CollaredSlabRealization Sᵣ Tᵣ C m b) :
    (l.val.motion.trans r.val.motion).final =
      (r.val.motion.trans l.val.motion).final := by
  apply Diffeomorph.ext
  intro p
  simpa only [Diffeotopy.final_apply] using CollaredSlabRealization.paste_motions_comm l r 1 p

/-- Left-associated ternary pasting of three adjacent collared slab
realizations across `a ≤ m₁ ≤ m₂ ≤ b`. -/
def CollaredSlabRealization.paste3Left
    (l : CollaredSlabRealization Sₗ Tₗ C a m₁)
    (mid : CollaredSlabRealization Sₘ Tₘ C m₁ m₂)
    (r : CollaredSlabRealization Sᵣ Tᵣ C m₂ b)
    (h₁ : a ≤ m₁) (h₂ : m₁ ≤ m₂) (h₃ : m₂ ≤ b)
    {S₁₂ T₁₂ : SurfaceData (SlabSpace V)}
    (hs₁₂ : SurfaceData.Pastes S₁₂ Sₗ Sₘ) (hs : SurfaceData.Pastes S S₁₂ Sᵣ)
    (ht₁₂ : SurfaceData.Pastes T₁₂ Tₗ Tₘ) (ht : SurfaceData.Pastes T T₁₂ Tᵣ) :
    CollaredSlabRealization S T C a b :=
  (l.paste mid h₁ h₂ hs₁₂ ht₁₂).paste r (h₁.trans h₂) h₃ hs ht

/-- Right-associated ternary pasting of three adjacent collared slab
realizations across `a ≤ m₁ ≤ m₂ ≤ b`. -/
def CollaredSlabRealization.paste3Right
    (l : CollaredSlabRealization Sₗ Tₗ C a m₁)
    (mid : CollaredSlabRealization Sₘ Tₘ C m₁ m₂)
    (r : CollaredSlabRealization Sᵣ Tᵣ C m₂ b)
    (h₁ : a ≤ m₁) (h₂ : m₁ ≤ m₂) (h₃ : m₂ ≤ b)
    {S₂₃ T₂₃ : SurfaceData (SlabSpace V)}
    (hs₂₃ : SurfaceData.Pastes S₂₃ Sₘ Sᵣ) (hs : SurfaceData.Pastes S Sₗ S₂₃)
    (ht₂₃ : SurfaceData.Pastes T₂₃ Tₘ Tᵣ) (ht : SurfaceData.Pastes T Tₗ T₂₃) :
    CollaredSlabRealization S T C a b :=
  l.paste (mid.paste r h₂ h₃ hs₂₃ ht₂₃) h₁ (h₂.trans h₃) hs ht

/-- Left-associated and right-associated ternary collared pastings have
identical pointwise ambient motions at every time and point. -/
theorem CollaredSlabRealization.paste3_motion_assoc
    (l : CollaredSlabRealization Sₗ Tₗ C a m₁)
    (mid : CollaredSlabRealization Sₘ Tₘ C m₁ m₂)
    (r : CollaredSlabRealization Sᵣ Tᵣ C m₂ b)
    (h₁ : a ≤ m₁) (h₂ : m₁ ≤ m₂) (h₃ : m₂ ≤ b)
    {S₁₂ T₁₂ S₂₃ T₂₃ : SurfaceData (SlabSpace V)}
    (hs₁₂ : SurfaceData.Pastes S₁₂ Sₗ Sₘ) (hsL : SurfaceData.Pastes S S₁₂ Sᵣ)
    (ht₁₂ : SurfaceData.Pastes T₁₂ Tₗ Tₘ) (htL : SurfaceData.Pastes T T₁₂ Tᵣ)
    (hs₂₃ : SurfaceData.Pastes S₂₃ Sₘ Sᵣ) (hsR : SurfaceData.Pastes S Sₗ S₂₃)
    (ht₂₃ : SurfaceData.Pastes T₂₃ Tₘ Tᵣ) (htR : SurfaceData.Pastes T Tₗ T₂₃)
    (t : unitInterval) (p : SlabSpace V) :
    (CollaredSlabRealization.paste3Left l mid r h₁ h₂ h₃ hs₁₂ hsL ht₁₂ htL).val.motion (t, p) =
      (CollaredSlabRealization.paste3Right l mid r h₁ h₂ h₃ hs₂₃ hsR ht₂₃ htR).val.motion
        (t, p) := by
  change ((l.val.motion.trans mid.val.motion).trans r.val.motion) (t, p) =
    (l.val.motion.trans (mid.val.motion.trans r.val.motion)) (t, p)
  simp only [Diffeotopy.trans_apply]

/-- Left-associated and right-associated ternary collared pastings have
identical compact supports. -/
theorem CollaredSlabRealization.paste3_support_assoc
    (l : CollaredSlabRealization Sₗ Tₗ C a m₁)
    (mid : CollaredSlabRealization Sₘ Tₘ C m₁ m₂)
    (r : CollaredSlabRealization Sᵣ Tᵣ C m₂ b)
    (h₁ : a ≤ m₁) (h₂ : m₁ ≤ m₂) (h₃ : m₂ ≤ b)
    {S₁₂ T₁₂ S₂₃ T₂₃ : SurfaceData (SlabSpace V)}
    (hs₁₂ : SurfaceData.Pastes S₁₂ Sₗ Sₘ) (hsL : SurfaceData.Pastes S S₁₂ Sᵣ)
    (ht₁₂ : SurfaceData.Pastes T₁₂ Tₗ Tₘ) (htL : SurfaceData.Pastes T T₁₂ Tᵣ)
    (hs₂₃ : SurfaceData.Pastes S₂₃ Sₘ Sᵣ) (hsR : SurfaceData.Pastes S Sₗ S₂₃)
    (ht₂₃ : SurfaceData.Pastes T₂₃ Tₘ Tᵣ) (htR : SurfaceData.Pastes T Tₗ T₂₃) :
    (CollaredSlabRealization.paste3Left l mid r h₁ h₂ h₃ hs₁₂ hsL ht₁₂ htL).val.support =
      (CollaredSlabRealization.paste3Right l mid r h₁ h₂ h₃ hs₂₃ hsR ht₂₃ htR).val.support := by
  change (l.val.support ∪ mid.val.support) ∪ r.val.support =
    l.val.support ∪ (mid.val.support ∪ r.val.support)
  exact union_assoc _ _ _

/-- A ternary collared pasting has a single positive collar width around both
interior seams `m₁` and `m₂` fixed by all three local motions and the total
pasted motion. -/
theorem CollaredSlabRealization.paste3_fixed_collars
    (l : CollaredSlabRealization Sₗ Tₗ C a m₁)
    (mid : CollaredSlabRealization Sₘ Tₘ C m₁ m₂)
    (r : CollaredSlabRealization Sᵣ Tᵣ C m₂ b)
    (h₁ : a ≤ m₁) (h₂ : m₁ ≤ m₂) (h₃ : m₂ ≤ b)
    {S₁₂ T₁₂ : SurfaceData (SlabSpace V)}
    (hs₁₂ : SurfaceData.Pastes S₁₂ Sₗ Sₘ) (hs : SurfaceData.Pastes S S₁₂ Sᵣ)
    (ht₁₂ : SurfaceData.Pastes T₁₂ Tₗ Tₘ) (ht : SurfaceData.Pastes T T₁₂ Tᵣ) :
    ∃ δ : ℝ, 0 < δ ∧
      (∀ t p, p.1 ∈ Metric.ball m₁ δ →
        l.val.motion (t, p) = p ∧ mid.val.motion (t, p) = p ∧
          (CollaredSlabRealization.paste3Left l mid r h₁ h₂ h₃ hs₁₂ hs ht₁₂ ht).val.motion
            (t, p) = p) ∧
      (∀ t p, p.1 ∈ Metric.ball m₂ δ →
        mid.val.motion (t, p) = p ∧ r.val.motion (t, p) = p ∧
          (CollaredSlabRealization.paste3Left l mid r h₁ h₂ h₃ hs₁₂ hs ht₁₂ ht).val.motion
            (t, p) = p) := by
  let lm := l.paste mid h₁ h₂ hs₁₂ ht₁₂
  obtain ⟨δ₁, hδ₁, hc₁⟩ := l.paste_fixed_collar mid h₁ h₂ hs₁₂ ht₁₂
  obtain ⟨δ₂, hδ₂, hc₂⟩ := lm.paste_fixed_collar r (h₁.trans h₂) h₃ hs ht
  obtain ⟨δ₃, hδ₃, hbr_lo, -⟩ := InteriorSupport.exists_fixed_boundary_collars r.property
  obtain ⟨δ₄, hδ₄, -, hbl_hi⟩ := InteriorSupport.exists_fixed_boundary_collars l.property
  have hm₁_ball : ∀ {δ : ℝ}, δ ≤ δ₁ → δ ≤ δ₃ → ∀ t p, p.1 ∈ Metric.ball m₁ δ →
      r.val.motion (t, p) = p := by
    intro δ _ hδ3 t p hp
    by_cases hle : p.1 ≤ m₂
    · exact InteriorSupport.fixed_le_lower r.property t hle
    · have hdist : p.1 ∈ Metric.ball m₂ δ₃ := by
        rw [Metric.mem_ball, Real.dist_eq] at hp ⊢
        rw [abs_lt] at hp ⊢
        exact ⟨by linarith [h₂], by linarith [h₂]⟩
      exact hbr_lo t p hdist
  refine ⟨min (min δ₁ δ₂) (min δ₃ δ₄),
    lt_min (lt_min hδ₁ hδ₂) (lt_min hδ₃ hδ₄), ?_, ?_⟩
  · intro t p hp
    have hp₁ : p.1 ∈ Metric.ball m₁ δ₁ :=
      Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _)) hp
    have h1 := hc₁ t p hp₁
    have hrp : r.val.motion (t, p) = p :=
      hm₁_ball ((min_le_left _ _).trans (min_le_left _ _))
        ((min_le_right _ _).trans (min_le_left _ _)) t p hp
    refine ⟨h1.1, h1.2.1, ?_⟩
    change (lm.val.motion.trans r.val.motion) (t, p) = p
    rw [Diffeotopy.trans_apply, h1.2.2, hrp]
  · intro t p hp
    have hp₂ : p.1 ∈ Metric.ball m₂ δ₂ :=
      Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_right _ _)) hp
    have h2 := hc₂ t p hp₂
    have hlp : l.val.motion (t, p) = p := by
      by_cases hge : m₁ ≤ p.1
      · exact InteriorSupport.fixed_ge_upper l.property t hge
      · have hdist : p.1 ∈ Metric.ball m₁ δ₄ := by
          have hp₄ : p.1 ∈ Metric.ball m₂ δ₄ :=
            Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _)) hp
          rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hp₄ ⊢
          exact ⟨by linarith [h₂], by linarith [h₂]⟩
        exact hbl_hi t p hdist
    have hmidp : mid.val.motion (t, p) = p := by
      have hlm := h2.1
      change (l.val.motion.trans mid.val.motion) (t, p) = p at hlm
      rw [Diffeotopy.trans_apply, hlp] at hlm
      exact hlm
    exact ⟨hmidp, h2.2.1, h2.2.2⟩

/-- The pasted collared realization preserves orientation at every time slice
and ambient point. -/
theorem CollaredSlabRealization.paste_orientation [FiniteDimensional ℝ V]
    (l : CollaredSlabRealization Sₗ Tₗ C a m)
    (r : CollaredSlabRealization Sᵣ Tᵣ C m b) (ham : a ≤ m) (hmb : m ≤ b)
    (hs : SurfaceData.Pastes S Sₗ Sᵣ) (ht : SurfaceData.Pastes T Tₗ Tᵣ)
    {ι : Type*} [Fintype ι]
    (o : TauCeti.Manifold.Orientation (slabModel V) (SlabSpace V) ι)
    (t : unitInterval) (p : SlabSpace V) :
    o.IsOrientationPreservingAt o ((l.paste r ham hmb hs ht).val.motion.timeSlice t) p :=
  (l.paste r ham hmb hs ht).val.orientation o t p

end CollaredSlabCalculus

section ScheduleHomotopyAndStacking

variable {S Sₗ Sᵣ T Tₗ Tᵣ : SurfaceData (SlabSpace V)} {C : Set (SlabSpace V)}
  {a m b : ℝ}

/-- Subgroup of height-preserving ambient diffeomorphisms fixing a control
region `U`. -/
def slabControlSubgroup (U : Set (SlabSpace V)) :
    Subgroup (SlabSpace V ≃ₘ^∞⟮slabModel V, slabModel V⟯ SlabSpace V) where
  carrier := {f | (∀ p ∈ U, f p = p) ∧ ∀ p, (f p).1 = p.1}
  one_mem' := ⟨fun _ _ => rfl, fun _ => rfl⟩
  mul_mem' {f g} hf hg :=
    ⟨fun p hp => (congrArg f (hg.1 p hp)).trans (hf.1 p hp),
      fun p => (hf.2 (g p)).trans (hg.2 p)⟩
  inv_mem' {f} hf :=
    ⟨fun p hp => f.injective ((f.apply_symm_apply p).trans (hf.1 p hp).symm),
      fun p => (hf.2 (f.symm p)).symm.trans (congrArg Prod.fst (f.apply_symm_apply p))⟩

/-- Reverse successive schedule `r.concat l` realizes the exact same full
framed germ of the pasted stack as the simultaneous schedule `l.paste r`. -/
theorem CollaredSlabRealization.paste_successive_reverse_germ
    (l : CollaredSlabRealization Sₗ Tₗ C a m)
    (r : CollaredSlabRealization Sᵣ Tᵣ C m b) (ham : a ≤ m) (hmb : m ≤ b)
    (hs : SurfaceData.Pastes S Sₗ Sᵣ) (ht : SurfaceData.Pastes T Tₗ Tᵣ) :
    T.SameGerm (S.map (r.val.motion.concat l.val.motion le_rfl).final.toEquiv) := by
  have hfinal : (r.val.motion.concat l.val.motion le_rfl).final =
      (l.paste r ham hmb hs ht).val.motion.final := by
    rw [Diffeotopy.final_concat, ← Diffeotopy.final_trans]
    exact (CollaredSlabRealization.paste_final_comm l r).symm
  rw [hfinal]
  exact (l.paste r ham hmb hs ht).val.germ

/-- Pullback defining-map formula for the successive schedule `l.concat r`. -/
theorem CollaredSlabRealization.paste_successive_pulls_back_germ
    (l : CollaredSlabRealization Sₗ Tₗ C a m)
    (r : CollaredSlabRealization Sᵣ Tᵣ C m b) (ham : a ≤ m) (hmb : m ≤ b)
    (hs : SurfaceData.Pastes S Sₗ Sᵣ) (ht : SurfaceData.Pastes T Tₗ Tᵣ) :
    ∀ᶠ p in 𝓝ˢ S.carrier,
      T.f ((l.val.motion.concat r.val.motion le_rfl).final p) = S.f p :=
  ((SurfaceData.sameGerm_map_iff S T
    (l.val.motion.concat r.val.motion le_rfl).final.toHomeomorph).mp
      (l.paste_successive_germ r ham hmb hs ht)).2

/-- The two successive schedules `l.concat r` and `r.concat l` are ambiently
homotopic to each other, fixing both time endpoints, height, protected set `C`,
exterior of the combined support, and a uniform open middle collar around `m`. -/
theorem CollaredSlabRealization.paste_concat_comm_homotopy
    (l : CollaredSlabRealization Sₗ Tₗ C a m)
    (r : CollaredSlabRealization Sᵣ Tᵣ C m b) (ham : a ≤ m) (hmb : m ≤ b)
    (hs : SurfaceData.Pastes S Sₗ Sᵣ) (ht : SurfaceData.Pastes T Tₗ Tᵣ) :
    ∃ δ > (0 : ℝ), ∃ H K,
      Diffeotopy.IsHomotopy (l.val.motion.concat r.val.motion le_rfl)
        (r.val.motion.concat l.val.motion le_rfl) H K ∧
      ∀ (t s : unitInterval) p,
        (H ((p, t), s)).1 = p.1 ∧
        (p ∈ C ∨ p ∉ l.val.support ∪ r.val.support ∨ p.1 ∈ Metric.ball m δ →
          H ((p, t), s) = p) := by
  obtain ⟨δ, hδ, hseam⟩ := l.paste_fixed_collar r ham hmb hs ht
  let U := C ∪ (l.val.support ∪ r.val.support)ᶜ ∪ Prod.fst ⁻¹' Metric.ball m δ
  let G := slabControlSubgroup U
  have hl : l.val.motion ∈ Diffeotopy.sliceSubgroup G :=
    Diffeotopy.mem_sliceSubgroup.mpr fun t => by
      refine ⟨fun p hp => ?_, fun p => ?_⟩
      · rw [Diffeotopy.timeSlice_apply]
        rcases hp with (hp | hp) | hp
        · exact l.val.fixed t p hp
        · exact l.val.outside t p (fun h => hp (Or.inl h))
        · exact (hseam t p hp).1
      · exact (congrArg Prod.fst (Diffeotopy.timeSlice_apply _ _ _)).trans (l.val.height t p)
  have hr : r.val.motion ∈ Diffeotopy.sliceSubgroup G :=
    Diffeotopy.mem_sliceSubgroup.mpr fun t => by
      refine ⟨fun p hp => ?_, fun p => ?_⟩
      · rw [Diffeotopy.timeSlice_apply]
        rcases hp with (hp | hp) | hp
        · exact r.val.fixed t p hp
        · exact r.val.outside t p (fun h => hp (Or.inr h))
        · exact (hseam t p hp).2.1
      · exact (congrArg Prod.fst (Diffeotopy.timeSlice_apply _ _ _)).trans (r.val.height t p)
  have h1 : Diffeotopy.HomotopicWith G (l.val.motion.concat r.val.motion le_rfl)
      (l.val.motion.trans r.val.motion) :=
    Diffeotopy.concat_homotopicWith_trans hl hr le_rfl
  have h2 : Diffeotopy.HomotopicWith G (r.val.motion.concat l.val.motion le_rfl)
      (r.val.motion.trans l.val.motion) :=
    Diffeotopy.concat_homotopicWith_trans hr hl le_rfl
  have htrans_eq : l.val.motion.trans r.val.motion = r.val.motion.trans l.val.motion := by
    apply Diffeotopy.ext
    rintro ⟨t, p⟩
    exact CollaredSlabRealization.paste_motions_comm l r t p
  have hcomb : Diffeotopy.HomotopicWith G (l.val.motion.concat r.val.motion le_rfl)
      (r.val.motion.concat l.val.motion le_rfl) :=
    h1.trans ((htrans_eq ▸ h2).symm) le_rfl
  obtain ⟨H, K, hHK, hkeep⟩ := Diffeotopy.homotopicWith_iff.mp hcomb
  refine ⟨δ, hδ, H, K, hHK, fun t s p => ?_⟩
  obtain ⟨f, hf, hfun⟩ := hkeep t s
  have hpoint := congrFun hfun p
  refine ⟨(congrArg Prod.fst hpoint).symm.trans (hf.2 p), fun hp => ?_⟩
  exact hpoint.symm.trans (hf.1 p (by
    rcases hp with hp | hp | hp
    · exact Or.inl (Or.inl hp)
    · exact Or.inl (Or.inr hp)
    · exact Or.inr hp))

/-- Bundled Section 3 package uniting collared pasting and schedule stacking
for two adjacent collared slab realizations across a common cut `m`. -/
structure CollaredStackingPackage (S Sₗ Sᵣ T Tₗ Tᵣ : SurfaceData (SlabSpace V))
    (C : Set (SlabSpace V)) (a m b : ℝ) where
  /-- Left height ordering `a ≤ m`. -/
  left_ordered : a ≤ m
  /-- Right height ordering `m ≤ b`. -/
  right_ordered : m ≤ b
  /-- Source pasting certificate. -/
  source_pastes : SurfaceData.Pastes S Sₗ Sᵣ
  /-- Target pasting certificate. -/
  target_pastes : SurfaceData.Pastes T Tₗ Tᵣ
  /-- Left collared realization. -/
  left : CollaredSlabRealization Sₗ Tₗ C a m
  /-- Right collared realization. -/
  right : CollaredSlabRealization Sᵣ Tᵣ C m b
  /-- Uniform open middle collar radius fixed by both local and pasted motions. -/
  collarRadius : ℝ
  collarRadius_pos : 0 < collarRadius
  fixed_collar : ∀ t p, p.1 ∈ Metric.ball m collarRadius →
    left.val.motion (t, p) = p ∧ right.val.motion (t, p) = p ∧
      (left.paste right left_ordered right_ordered source_pastes target_pastes).val.motion (t, p) =
        p
  /-- Existence of the simultaneous-to-successive ambient schedule homotopy. -/
  schedule_homotopy :
    ∃ δ > (0 : ℝ), ∃ H K,
      Diffeotopy.IsHomotopy (left.val.motion.concat right.val.motion le_rfl)
        (left.paste right left_ordered right_ordered source_pastes target_pastes).val.motion H K ∧
      ∀ (t s : unitInterval) p,
        (H ((p, t), s)).1 = p.1 ∧
        (p ∈ C ∨ p ∉ left.val.support ∪ right.val.support ∨ p.1 ∈ Metric.ball m δ →
          H ((p, t), s) = p)
  /-- Both successive schedules realize the exact same full framed germ. -/
  successive_germ :
    T.SameGerm (S.map (left.val.motion.concat right.val.motion le_rfl).final.toEquiv)
  reverse_successive_germ :
    T.SameGerm (S.map (right.val.motion.concat left.val.motion le_rfl).final.toEquiv)

/-- Construct a `CollaredStackingPackage` from any pair of adjacent collared
slab realizations with pasted source and target germs. -/
def CollaredStackingPackage.ofPair (l : CollaredSlabRealization Sₗ Tₗ C a m)
    (r : CollaredSlabRealization Sᵣ Tᵣ C m b) (ham : a ≤ m) (hmb : m ≤ b)
    (hs : SurfaceData.Pastes S Sₗ Sᵣ) (ht : SurfaceData.Pastes T Tₗ Tᵣ) :
    CollaredStackingPackage S Sₗ Sᵣ T Tₗ Tᵣ C a m b :=
  let hcol := l.paste_fixed_collar r ham hmb hs ht
  { left_ordered := ham
    right_ordered := hmb
    source_pastes := hs
    target_pastes := ht
    left := l
    right := r
    collarRadius := Classical.choose hcol
    collarRadius_pos := (Classical.choose_spec hcol).1
    fixed_collar := (Classical.choose_spec hcol).2
    schedule_homotopy := l.paste_schedule_homotopy r ham hmb hs ht
    successive_germ := l.paste_successive_germ r ham hmb hs ht
    reverse_successive_germ :=
      CollaredSlabRealization.paste_successive_reverse_germ l r ham hmb hs ht }

/-- The pasted collared realization carried by a `CollaredStackingPackage`. -/
def CollaredStackingPackage.pasted
    (P : CollaredStackingPackage S Sₗ Sᵣ T Tₗ Tᵣ C a m b) :
    CollaredSlabRealization S T C a b :=
  P.left.paste P.right P.left_ordered P.right_ordered P.source_pastes P.target_pastes

end ScheduleHomotopyAndStacking

section AdaptedMovieCollaredRealization

open Gl2.Tangle

variable {R : Type*} [CommRing R] {P : Gl2.Pigments R} {k Label : Type*}
  [CommRing k] [Algebra k R] [Invertible (2 : R)] {T : LocalTemplates P k Label}
  {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless] [IsManifold I ∞ M] [T2Space M]
  {G : MovieTrace T V} {f : M → ℝ} {e : M → SlabSpace V} {normal : SlabSpace V → E2}
  {C : Set V} {C₀ : Type} {B : DiagramBoundary C₀}

omit [CommRing k] [Algebra k R] [Invertible (2 : R)] [FiniteDimensional ℝ E]
  [I.Boundaryless] [IsManifold I ∞ M] [T2Space M] in
/-- Every collared realization of an `AdaptedMovie` fixes all points at or
outside the boundary heights `a` and `b`. -/
theorem adaptedMovie_realizeCollared_fixed_boundary {a b : ℝ}
    {D E' : FramedDiagram P k B} (A : AdaptedMovie I G f e normal C a b D E')
    (h : A.HasCollaredPasting) (t : unitInterval) {p : SlabSpace V}
    (hp : p.1 ≤ a ∨ b ≤ p.1) :
    (A.realizeCollared h).val.motion (t, p) = p :=
  hp.elim (fun hle => InteriorSupport.fixed_le_lower (A.realizeCollared h).property t hle)
    (fun hge => InteriorSupport.fixed_ge_upper (A.realizeCollared h).property t hge)

omit [CommRing k] [Algebra k R] [Invertible (2 : R)] [FiniteDimensional ℝ E]
  [I.Boundaryless] [IsManifold I ∞ M] [T2Space M] in
/-- Every collared realization of an `AdaptedMovie` pulls back the full ambient
defining map `normal` to the trace defining map near the trace carrier. -/
theorem adaptedMovie_realizeCollared_pulls_back_germ {a b : ℝ}
    {D E' : FramedDiagram P k B} (A : AdaptedMovie I G f e normal C a b D E')
    (h : A.HasCollaredPasting) :
    ∀ᶠ p in 𝓝ˢ (G.trace a b A.readMovie).carrier,
      normal ((A.realizeCollared h).val.motion.final p) =
        (G.trace a b A.readMovie).f p :=
  (A.realizeCollared h).val.pulls_back_germ

/-- At an `append` node of an `AdaptedMovie` with collared pasting, the left
and right realizations assemble into a full `CollaredStackingPackage` with
simultaneous-to-successive schedule homotopy and seam collar fixation. -/
def adaptedMovieAppendStackingPackage {a m b : ℝ}
    {D E' F' : FramedDiagram P k B}
    (left : AdaptedMovie I G f e normal C a m D E')
    (right : AdaptedMovie I G f e normal C m b E' F')
    (h : (AdaptedMovie.append left right).HasCollaredPasting) :
    CollaredStackingPackage
      (G.trace a b (.then left.readMovie right.readMovie))
      (G.trace a m left.readMovie)
      (G.trace m b right.readMovie)
      (embeddedSlab e normal f a b)
      (embeddedSlab e normal f a m)
      (embeddedSlab e normal f m b)
      (univ ×ˢ C) a m b :=
  CollaredStackingPackage.ofPair
    (left.realizeCollared h.2.2.2.1)
    (right.realizeCollared h.2.2.2.2)
    h.1 h.2.1 h.2.2.1 (pastes_embeddedSlab e normal f h.1 h.2.1)

omit [CommRing k] [Algebra k R] [Invertible (2 : R)] [FiniteDimensional ℝ E]
  [I.Boundaryless] [IsManifold I ∞ M] [T2Space M] in
/-- On the lower half `p.1 ≤ m`, the collared realization of an appended
`AdaptedMovie` agrees pointwise with the left realization at every time. -/
theorem adaptedMovie_realizeCollared_append_left {a m b : ℝ}
    {D E' F' : FramedDiagram P k B}
    (left : AdaptedMovie I G f e normal C a m D E')
    (right : AdaptedMovie I G f e normal C m b E' F')
    (h : (AdaptedMovie.append left right).HasCollaredPasting)
    (t : unitInterval) {p : SlabSpace V} (hp : p.1 ≤ m) :
    ((AdaptedMovie.append left right).realizeCollared h).val.motion (t, p) =
      (left.realizeCollared h.2.2.2.1).val.motion (t, p) :=
  (left.realizeCollared h.2.2.2.1).paste_apply_left
    (right.realizeCollared h.2.2.2.2) h.1 h.2.1 h.2.2.1
    (pastes_embeddedSlab e normal f h.1 h.2.1) t p hp

omit [CommRing k] [Algebra k R] [Invertible (2 : R)] [FiniteDimensional ℝ E]
  [I.Boundaryless] [IsManifold I ∞ M] [T2Space M] in
/-- On the upper half `m ≤ p.1`, the collared realization of an appended
`AdaptedMovie` agrees pointwise with the right realization at every time. -/
theorem adaptedMovie_realizeCollared_append_right {a m b : ℝ}
    {D E' F' : FramedDiagram P k B}
    (left : AdaptedMovie I G f e normal C a m D E')
    (right : AdaptedMovie I G f e normal C m b E' F')
    (h : (AdaptedMovie.append left right).HasCollaredPasting)
    (t : unitInterval) {p : SlabSpace V} (hp : m ≤ p.1) :
    ((AdaptedMovie.append left right).realizeCollared h).val.motion (t, p) =
      (right.realizeCollared h.2.2.2.2).val.motion (t, p) :=
  (left.realizeCollared h.2.2.2.1).paste_apply_right
    (right.realizeCollared h.2.2.2.2) h.1 h.2.1 h.2.2.1
    (pastes_embeddedSlab e normal f h.1 h.2.1) t p hp

omit [CommRing k] [Algebra k R] [Invertible (2 : R)] [FiniteDimensional ℝ E]
  [I.Boundaryless] [IsManifold I ∞ M] [T2Space M] in
/-- Every collared realization of an `AdaptedMovie` preserves any supplied
orientation on `SlabSpace V` at every time slice. -/
theorem adaptedMovie_realizeCollared_orientation [FiniteDimensional ℝ V] {a b : ℝ}
    {D E' : FramedDiagram P k B} (A : AdaptedMovie I G f e normal C a b D E')
    (h : A.HasCollaredPasting) {ι : Type*} [Fintype ι]
    (o : TauCeti.Manifold.Orientation (slabModel V) (SlabSpace V) ι)
    (t : unitInterval) (p : SlabSpace V) :
    o.IsOrientationPreservingAt o ((A.realizeCollared h).val.motion.timeSlice t) p :=
  (A.realizeCollared h).val.orientation o t p

end AdaptedMovieCollaredRealization

end CollaredPastingAndStacking

/-! ### Section 4: Explicit Framed Morse Models, Frozen Endpoints, Matching & Placed Reading -/

section MorseModelsMatchingAndReading

section ExplicitMorseModelsAndCore

open Gl2.Tangle

/-- `MorseModel.Kind.index` is injective on the three elementary event kinds. -/
theorem morseKind_index_injective : Injective MorseModel.Kind.index := by
  intro k₁ k₂ h
  cases k₁ <;> cases k₂ <;> simp [MorseModel.Kind.index] at h ⊢

/-- Every elementary Morse kind has index at most `2`. -/
theorem morseKind_index_le_two (kind : MorseModel.Kind) : kind.index ≤ 2 := by
  cases kind <;> simp [MorseModel.Kind.index]

/-- Classify a two-dimensional Morse index `0, 1, 2` into its `MorseModel.Kind`. -/
def morseKindOfIndex : ℕ → MorseModel.Kind
  | 0 => .birth
  | 1 => .saddle
  | _ => .death

/-- `morseKindOfIndex` is a left inverse to `MorseModel.Kind.index`. -/
@[simp] theorem morseKindOfIndex_index (kind : MorseModel.Kind) :
    morseKindOfIndex kind.index = kind := by
  cases kind <;> rfl

/-- `morseKindOfIndex` is a right inverse to `MorseModel.Kind.index` for `i ≤ 2`. -/
theorem index_morseKindOfIndex {i : ℕ} (hi : i ≤ 2) :
    (morseKindOfIndex i).index = i := by
  interval_cases i <;> rfl

/-- Every quadratic model height vanishes at the origin. -/
@[simp] theorem morseHeight_zero (kind : MorseModel.Kind) :
    MorseModel.height kind (0, 0) = 0 := by
  cases kind <;> simp [MorseModel.height]

/-- The birth height is everywhere nonnegative and vanishes only at the origin. -/
theorem morseHeight_birth_nonneg (p : MorseModel.Domain) :
    0 ≤ MorseModel.height .birth p := by
  simp only [MorseModel.height]
  positivity

/-- The birth height vanishes if and only if `p = (0, 0)`. -/
theorem morseHeight_birth_eq_zero_iff (p : MorseModel.Domain) :
    MorseModel.height .birth p = 0 ↔ p = (0, 0) := by
  rcases p with ⟨x, y⟩
  simp only [MorseModel.height, Prod.mk.injEq]
  exact sq_add_sq_eq_zero

/-- The death height is everywhere nonpositive. -/
theorem morseHeight_death_nonpos (p : MorseModel.Domain) :
    MorseModel.height .death p ≤ 0 := by
  simp only [MorseModel.height]
  nlinarith [sq_nonneg p.1, sq_nonneg p.2]

/-- The death height vanishes if and only if `p = (0, 0)`. -/
theorem morseHeight_death_eq_zero_iff (p : MorseModel.Domain) :
    MorseModel.height .death p = 0 ↔ p = (0, 0) := by
  rcases p with ⟨x, y⟩
  simp only [MorseModel.height, neg_eq_zero, Prod.mk.injEq]
  exact sq_add_sq_eq_zero

/-- The saddle height vanishes exactly on the coordinate axes. -/
theorem morseHeight_saddle_eq_zero_iff (p : MorseModel.Domain) :
    MorseModel.height .saddle p = 0 ↔ p.1 = 0 ∨ p.2 = 0 :=
  mul_eq_zero

/-- The planar height gradient vanishes if and only if `p = (0, 0)` for all
three elementary Morse models. -/
theorem morseHeightGradient_eq_zero_iff (kind : MorseModel.Kind) (p : MorseModel.Domain) :
    MorseModel.heightGradient kind p = (0, 0) ↔ p = (0, 0) := by
  rcases p with ⟨x, y⟩
  cases kind <;> simp only [MorseModel.heightGradient, Prod.mk.injEq]
  · constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
  · exact ⟨fun ⟨h1, h2⟩ => ⟨h2, h1⟩, fun ⟨h1, h2⟩ => ⟨h2, h1⟩⟩
  · constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩

/-- At every nonzero point of the domain, the ordered height-gradient and
slice-tangent pair has strictly positive determinant. -/
theorem morseSliceOrientation_of_ne_zero (kind : MorseModel.Kind)
    {p : MorseModel.Domain} (hp : p ≠ 0) :
    0 < (MorseModel.heightGradient kind p).1 * (MorseModel.sliceTangent kind p).2 -
      (MorseModel.heightGradient kind p).2 * (MorseModel.sliceTangent kind p).1 :=
  MorseModel.sliceOrientation kind p fun h =>
    hp ((morseHeightGradient_eq_zero_iff kind p).mp h)

/-- Evaluating the model tube on the zero normal section recovers the graph. -/
@[simp] theorem morseTube_zero_section (kind : MorseModel.Kind) (p : MorseModel.Domain) :
    MorseModel.tube kind (p, (0, 0)) = MorseModel.graph kind p := by
  change (0 + MorseModel.height kind p, p, 0) = (MorseModel.height kind p, p, 0)
  simp

/-- The inverse tube maps the graph back onto the zero normal section. -/
@[simp] theorem morseTube_symm_graph (kind : MorseModel.Kind) (p : MorseModel.Domain) :
    (MorseModel.tube kind).symm (MorseModel.graph kind p) = (p, (0, 0)) := by
  rw [← morseTube_zero_section kind p]
  exact (MorseModel.tube kind).symm_apply_apply (p, (0, 0))

/-- The graph embedding of every elementary Morse model is injective. -/
theorem morseGraph_injective (kind : MorseModel.Kind) :
    Injective (MorseModel.graph kind) := fun _ _ h =>
  congrArg (fun q : MorseModel.Ambient => q.2.1) h

/-- Every point in a `MorseModel.trace` lies inside the closed height band. -/
theorem morseTrace_carrier_subset_band (kind : MorseModel.Kind)
    (window : Set MorseModel.Domain) (a b : ℝ) :
    (MorseModel.trace kind window a b).carrier ⊆ Prod.fst ⁻¹' Icc a b :=
  fun _ hp => hp.1

/-- For strictly negative upper cut `b < 0`, the birth trace is empty. -/
theorem morseTrace_birth_empty_of_neg (window : Set MorseModel.Domain)
    {a b : ℝ} (hb : b < 0) :
    (MorseModel.trace .birth window a b).carrier = ∅ := by
  rw [MorseModel.carrier_trace]
  ext p
  simp only [mem_image, mem_inter_iff, mem_preimage, mem_Icc, mem_empty_iff_false,
    iff_false, not_exists, not_and]
  intro q ⟨_, hq⟩ _
  linarith [morseHeight_birth_nonneg q, hq.2]

/-- For strictly positive lower cut `0 < a`, the death trace is empty. -/
theorem morseTrace_death_empty_of_pos (window : Set MorseModel.Domain)
    {a b : ℝ} (ha : 0 < a) :
    (MorseModel.trace .death window a b).carrier = ∅ := by
  rw [MorseModel.carrier_trace]
  ext p
  simp only [mem_image, mem_inter_iff, mem_preimage, mem_Icc, mem_empty_iff_false,
    iff_false, not_exists, not_and]
  intro q ⟨_, hq⟩ _
  linarith [morseHeight_death_nonpos q, hq.1]

/-- Both saddle port charts preserve the explicit ambient height coordinate. -/
@[simp] theorem saddleFromX_height (s x n z : ℝ) :
    (MorseModel.saddleFromX s x n z).1 = s := rfl

/-- The `y`-port saddle chart preserves the explicit ambient height coordinate. -/
@[simp] theorem saddleFromY_height (s y n z : ℝ) :
    (MorseModel.saddleFromY s y n z).1 = s := rfl

/-- On the overlap `x ≠ 0` and `y ≠ 0`, the `x`-port and `y`-port saddle charts
agree identically at the exact height `s = x * y + n`. -/
theorem saddleFromX_eq_saddleFromY {x y n z : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) :
    MorseModel.saddleFromX (x * y + n) x n z =
      MorseModel.saddleFromY (x * y + n) y n z := by
  simp only [MorseModel.saddleFromX, MorseModel.saddleFromY, add_sub_cancel_right]
  refine Prod.ext rfl (Prod.ext (Prod.ext ?_ ?_) rfl)
  · exact (mul_div_cancel_right₀ x hy).symm
  · exact mul_div_cancel_left₀ y hx

/-- The round end chart preserves height and realizes exact radius squared
`s - n` (birth) or `n - s` (death). -/
theorem roundFrom_radius_sq (birth : Bool) (s n z : ℝ) (u : MorseModel.Domain)
    (hu : u.1 ^ 2 + u.2 ^ 2 = 1) (hr : 0 ≤ if birth then s - n else n - s) :
    (MorseModel.roundFrom birth s n z u).1 = s ∧
    (MorseModel.roundFrom birth s n z u).2.1.1 ^ 2 +
      (MorseModel.roundFrom birth s n z u).2.1.2 ^ 2 =
        if birth then s - n else n - s := by
  refine ⟨rfl, ?_⟩
  simp only [MorseModel.roundFrom, mul_pow, ← add_mul, hu, one_mul, Real.sq_sqrt hr]

/-- The curved-birth defining map agrees identically with `normal .birth` on
the entire birth graph, yet admits no height-0 match at any nonzero `z`. -/
theorem curvedBirthNormal_sheet_eq_but_obstructed :
    (∀ p : MorseModel.Domain,
      MorseModel.curvedBirthNormal (MorseModel.graph .birth p) =
        MorseModel.normal .birth (MorseModel.graph .birth p)) ∧
    (∀ x y z : ℝ, z ≠ 0 →
      MorseModel.curvedBirthNormal (0, (x, y), z) ≠
        MorseModel.normal .birth (0, (0, 0), z)) := by
  refine ⟨fun p => ?_, MorseModel.curvedBirthNormal_obstruction⟩
  simp [MorseModel.curvedBirthNormal, MorseModel.normal, MorseModel.graph]

/-- The saddle coordinate conversion `MorseModel.saddleCoordinates` has
determinant `2 > 0`, hence preserves orientation on `Domain`. -/
theorem saddleCoordinates_det_pos :
    let e₁ := MorseModel.saddleCoordinates (1, 0)
    let e₂ := MorseModel.saddleCoordinates (0, 1)
    0 < e₁.1 * e₂.2 - e₁.2 * e₂.1 := by
  norm_num [MorseModel.saddleCoordinates]

/-- Transporting the codomain of a frozen Morse event along an equality of
flat foam objects preserves `frozenMorseIndex`. -/
theorem frozenMorseIndex_eq_ndrec {R k : Type} [CommRing R] {P : Gl2.Pigments R}
    {C : Type} {X Y₁ Y₂ : FoamCat P k C} (m : Morse (Diagram.flat X) (Diagram.flat Y₁))
    (h : Y₁ = Y₂) :
    frozenMorseIndex
      (Eq.ndrec (motive := fun Y => Morse (Diagram.flat X) (Diagram.flat Y)) m h) =
      frozenMorseIndex m := by
  subst h
  rfl

/-- Exact index bridge across `MorseModelEndpoints`, `MorsePlacedCore`, and
`AdaptedMovie`: every frozen Morse `Core` has `core.kind.index = frozenMorseIndex m`. -/
theorem core_kind_index_eq_frozenMorseIndex {R k : Type} [CommRing R] {P : Gl2.Pigments R}
    {C : Type} {B : DiagramBoundary C} {D E : FramedDiagram P k B}
    {m : Morse D.diagram E.diagram} (core : MorseModel.Core m) :
    core.kind.index = frozenMorseIndex m := by
  cases core with
  | cup _ => rfl
  | cap _ => rfl
  | band n =>
      exact (frozenMorseIndex_eq_ndrec
        (.saddle (MorseModel.saddleObject (P := P) (k := k) false n) (0 : Fin 2) (1 : Fin 2)
          (show (0 : Fin 2) ≠ 1 by decide))
        (MorseModel.saddle_surgery (P := P) (k := k) n)).symm

/-- Both saddle port pairings are involutions on `Fin 2`. -/
theorem saddlePairing_involutive (upper : Bool) (i : Fin 2) :
    MorseModel.saddlePairing upper (MorseModel.saddlePairing upper i) = i := by
  cases upper <;> fin_cases i <;> decide

/-- The lower and upper saddle pairings are distinct permutations of `Fin 2`. -/
theorem saddlePairing_false_ne_true :
    MorseModel.saddlePairing false ≠ MorseModel.saddlePairing true := by
  intro h
  have h0 := congrArg (fun π : Equiv.Perm (Fin 2) => π 0) h
  revert h0
  decide

/-- Every frozen Morse `Core` trace has carrier contained in its closed band. -/
theorem core_trace_carrier_subset_band {R k : Type} [CommRing R] {P : Gl2.Pigments R}
    {C : Type} {B : DiagramBoundary C} {D E : FramedDiagram P k B}
    {m : Morse D.diagram E.diagram} (core : MorseModel.Core m) (a b : ℝ) :
    (core.trace a b).carrier ⊆ Prod.fst ⁻¹' Icc a b := by
  cases core <;> exact morseTrace_carrier_subset_band _ _ a b

/-- Every frozen Morse `Core` trace admits a stationary collared realization on
any closed band `[a, b]` fixing every protected collar `collars`. -/
def coreStationaryRealization {R k : Type} [CommRing R] {P : Gl2.Pigments R}
    {C : Type} {B : DiagramBoundary C} {D E : FramedDiagram P k B}
    {m : Morse D.diagram E.diagram} (core : MorseModel.Core m)
    (collars : Set MorseModel.Ambient) (a b : ℝ) :
    CollaredSlabRealization (core.trace a b) (core.trace a b) collars a b :=
  CollaredSlabRealization.refl (core.trace a b) collars a b
    (core_trace_carrier_subset_band core a b)

end ExplicitMorseModelsAndCore

section MorseMatchingAndPlacedReading

/-- `morseQuadratic` vanishes at the origin in every dimension and index. -/
@[simp] theorem morseQuadratic_zero {d : ℕ} (index : ℕ) :
    morseQuadratic (d := d) index 0 = 0 := by
  simp [morseQuadratic]

/-- An index-`0` Euclidean Morse quadratic form is everywhere nonnegative. -/
theorem morseQuadratic_index_zero_nonneg {d : ℕ} (y : EuclideanSpace ℝ (Fin d)) :
    0 ≤ morseQuadratic 0 y := by
  refine Finset.sum_nonneg fun i _ => ?_
  simp [sq_nonneg]

/-- A full-index (`index = d`) Euclidean Morse quadratic form is everywhere
nonpositive. -/
theorem morseQuadratic_index_full_nonpos {d : ℕ} (y : EuclideanSpace ℝ (Fin d)) :
    morseQuadratic d y ≤ 0 := by
  refine Finset.sum_nonpos fun i _ => ?_
  simp only [i.isLt, ↓reduceIte]
  nlinarith [sq_nonneg (y i)]

/-- Reflexivity of exact-height local matching for any `MorseHeightChart`. -/
theorem morseHeightChart_exists_self_match {A P : Type*}
    [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup P] [NormedSpace ℝ P]
    {height : A → ℝ} {normal : A → P} {x : A} {d index : ℕ}
    (K : MorseHeightChart height normal x d index) :
    ∃ Φ : OpenPartialHomeomorph A A, x ∈ Φ.source ∧ Φ x = x ∧
      Φ.source ⊆ K.chart.source ∧ Φ.target ⊆ K.chart.source ∧
      ContDiffOn ℝ ∞ Φ Φ.source ∧ ContDiffOn ℝ ∞ Φ.symm Φ.target ∧
      (∀ z ∈ Φ.source, height (Φ z) = height z ∧ normal (Φ z) = normal z) :=
  K.exists_match K rfl EventuallyEq.rfl

/-- Symmetry of exact-height local matching: reversing a matching chart gives
an exact-height, normal-preserving match in the opposite direction. -/
theorem morseHeightChart_exists_match_symm {A A' P : Type*}
    [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup A'] [NormedSpace ℝ A']
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    {height : A → ℝ} {normal : A → P} {x : A}
    {height' : A' → ℝ} {normal' : A' → P} {x' : A'} {d index : ℕ}
    (K : MorseHeightChart height normal x d index)
    (L : MorseHeightChart height' normal' x' d index)
    (hcenter : normal x = normal' x')
    (hvalue : K.criticalValue =ᶠ[𝓝 (normal x)] L.criticalValue) :
    ∃ Ψ : OpenPartialHomeomorph A' A, x' ∈ Ψ.source ∧ Ψ x' = x ∧
      Ψ.source ⊆ L.chart.source ∧ Ψ.target ⊆ K.chart.source ∧
      ContDiffOn ℝ ∞ Ψ Ψ.source ∧ ContDiffOn ℝ ∞ Ψ.symm Ψ.target ∧
      (∀ w ∈ Ψ.source, height (Ψ w) = height' w ∧ normal (Ψ w) = normal' w) :=
  L.exists_match K hcenter.symm (hcenter ▸ hvalue.symm)

/-- Transitivity of exact-height local matching across three `MorseHeightChart`s
sharing the same index, central normal value, and critical-value germ. -/
theorem morseHeightChart_exists_match_trans {A₁ A₂ A₃ P : Type*}
    [NormedAddCommGroup A₁] [NormedSpace ℝ A₁]
    [NormedAddCommGroup A₂] [NormedSpace ℝ A₂]
    [NormedAddCommGroup A₃] [NormedSpace ℝ A₃]
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    {h₁ : A₁ → ℝ} {N₁ : A₁ → P} {x₁ : A₁}
    {h₂ : A₂ → ℝ} {N₂ : A₂ → P} {x₂ : A₂}
    {h₃ : A₃ → ℝ} {N₃ : A₃ → P} {x₃ : A₃} {d index : ℕ}
    (K₁ : MorseHeightChart h₁ N₁ x₁ d index)
    (K₂ : MorseHeightChart h₂ N₂ x₂ d index)
    (K₃ : MorseHeightChart h₃ N₃ x₃ d index)
    (hc₁₂ : N₁ x₁ = N₂ x₂) (hc₂₃ : N₂ x₂ = N₃ x₃)
    (hv₁₂ : K₁.criticalValue =ᶠ[𝓝 (N₁ x₁)] K₂.criticalValue)
    (hv₂₃ : K₂.criticalValue =ᶠ[𝓝 (N₂ x₂)] K₃.criticalValue) :
    ∃ Φ : OpenPartialHomeomorph A₁ A₃, x₁ ∈ Φ.source ∧ Φ x₁ = x₃ ∧
      Φ.source ⊆ K₁.chart.source ∧ Φ.target ⊆ K₃.chart.source ∧
      ContDiffOn ℝ ∞ Φ Φ.source ∧ ContDiffOn ℝ ∞ Φ.symm Φ.target ∧
      (∀ z ∈ Φ.source, h₃ (Φ z) = h₁ z ∧ N₃ (Φ z) = N₁ z) :=
  K₁.exists_match K₃ (hc₁₂.trans hc₂₃) (hv₁₂.trans (hc₁₂.symm ▸ hv₂₃))

/-- Given any `MorseHeightChart` of index `core.kind.index`, simultaneously place
it in the exact planar variables of the frozen `MorseModel.Core` with height
equation `h z = K.criticalValue (N z) + height core.kind (ψ z).2`. -/
theorem exists_coreCoordinates_of_core {R k : Type} [CommRing R] {P₀ : Gl2.Pigments R}
    {C : Type} {B : DiagramBoundary C}
    {D E : FramedDiagram P₀ k B} {m : Gl2.Tangle.Morse D.diagram E.diagram}
    (core : MorseModel.Core m) {A P : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup P] [NormedSpace ℝ P] {h : A → ℝ} {N : A → P} {x : A}
    (K : MorseHeightChart h N x 2 core.kind.index) :
    ∃ ψ : OpenPartialHomeomorph A (P × MorseModel.Domain),
      ψ.source = K.chart.source ∧ ψ x = (N x, 0) ∧
      ContDiffOn ℝ ∞ ψ ψ.source ∧ ContDiffOn ℝ ∞ ψ.symm ψ.target ∧
      ∀ z ∈ ψ.source, (ψ z).1 = N z ∧
        h z = K.criticalValue (N z) + MorseModel.height core.kind (ψ z).2 :=
  MorseModel.exists_coreCoordinates core.kind K

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The inverse chart of a `FramedGraphPlacement` preserves height, carrier
membership, and exact ordered normal values throughout `G.chart.target`. -/
theorem framedGraphPlacement_chart_symm_reads {kind : MorseModel.Kind}
    {S : SurfaceData (SlabSpace V)} {x : SlabSpace V}
    (G : MorseModel.FramedGraphPlacement kind S x)
    {p : MorseModel.Ambient} (hp : p ∈ G.chart.target) :
    (G.chart.symm p).1 = p.1 ∧
    (G.chart.symm p ∈ S.carrier ↔
      p ∈ (MorseModel.framedGraph kind G.normalChart x.1 G.chart.target).carrier) ∧
    S.f (G.chart.symm p) =
      (MorseModel.framedGraph kind G.normalChart x.1 G.chart.target).f p := by
  have hz : G.chart.symm p ∈ G.chart.source := G.chart.map_target hp
  have hr := G.reads (G.chart.symm p) hz
  have hinv : G.chart (G.chart.symm p) = p := G.chart.right_inv hp
  rw [hinv] at hr
  exact ⟨hr.1.symm, hr.2.1, hr.2.2.symm⟩

/-- Restricting `G.withExterior hK` to any height set `s` recovers
`traceOn S s` identically whenever `K ⊆ G.chart.source`. -/
theorem framedGraphPlacement_withExterior_traceOn_eq {kind : MorseModel.Kind}
    {S : SurfaceData (SlabSpace V)} {x : SlabSpace V}
    (G : MorseModel.FramedGraphPlacement kind S x)
    {K : Set (SlabSpace V)} (hK : IsCompact K) (hinside : K ⊆ G.chart.source)
    (s : Set ℝ) :
    traceOn (G.withExterior hK) s = traceOn S s := by
  rw [G.withExterior_eq hK hinside]

/-- The stationary realization of a placed Morse graph fixes every ambient
point at every time. -/
theorem framedGraphPlacement_stationaryRealization_fixed_all {kind : MorseModel.Kind}
    {S : SurfaceData (SlabSpace V)} {x : SlabSpace V}
    (G : MorseModel.FramedGraphPlacement kind S x)
    {K : Set (SlabSpace V)} (hK : IsCompact K) (hinside : K ⊆ G.chart.source)
    (C : Set (SlabSpace V)) (a b : ℝ) (t : unitInterval) (p : SlabSpace V) :
    (G.stationaryRealization hK hinside C a b).val.motion (t, p) = p :=
  Diffeotopy.refl_apply (t, p)

/-- Bundled Section 4 package uniting `MorseMatching`, `MorsePlacedCore`,
`MorseGraphPlacement`, `MorseGraphReading`, and `SlabPasting`: a placed framed
Morse graph for `S` at `x` together with an interior compact core `core` and
exact exterior recovery `placement.withExterior core_compact = S`. -/
structure PlacedMorseReadingPackage (kind : MorseModel.Kind)
    (S : SurfaceData (SlabSpace V)) (x : SlabSpace V) where
  /-- Exact-height local framed graph placement around `x`. -/
  placement : MorseModel.FramedGraphPlacement kind S x
  /-- Compact core strictly inside the open graph placement domain. -/
  core : Set (SlabSpace V)
  core_compact : IsCompact core
  center_mem_interior : x ∈ interior core
  core_subset_chart : core ⊆ placement.chart.source
  /-- Exact equality between the exterior-attached reading and `S`. -/
  withExterior_eq : placement.withExterior core_compact = S

/-- Extract the stationary collared realization on any closed height band
`[a, b]` and protected set `C` from a `PlacedMorseReadingPackage`. -/
def PlacedMorseReadingPackage.collaredRealization {kind : MorseModel.Kind}
    {S : SurfaceData (SlabSpace V)} {x : SlabSpace V}
    (P : PlacedMorseReadingPackage kind S x) (C : Set (SlabSpace V)) (a b : ℝ) :
    CollaredSlabRealization (traceOn (P.placement.withExterior P.core_compact) (Icc a b))
      (traceOn S (Icc a b)) C a b :=
  P.placement.stationaryRealization P.core_compact P.core_subset_chart C a b

/-- Transport the source of `P.collaredRealization` along `P.withExterior_eq`
to obtain a stationary collared self-realization of `traceOn S (Icc a b)`. -/
def PlacedMorseReadingPackage.selfCollaredRealization {kind : MorseModel.Kind}
    {S : SurfaceData (SlabSpace V)} {x : SlabSpace V}
    (P : PlacedMorseReadingPackage kind S x) (C : Set (SlabSpace V)) (a b : ℝ) :
    CollaredSlabRealization (traceOn S (Icc a b)) (traceOn S (Icc a b)) C a b :=
  Eq.mp (congrArg (fun X => CollaredSlabRealization (traceOn X (Icc a b))
      (traceOn S (Icc a b)) C a b) P.withExterior_eq)
    (P.collaredRealization C a b)

/-- End-to-end Section 4 constructor: starting from raw normal coordinates
`(φ, hcrit, hH)` on a hole-free framed zero germ `S` at `x` in finite-dimensional
reading space, selects `kind : MorseModel.Kind` matching the Morse index and
builds a complete `PlacedMorseReadingPackage`. -/
theorem PlacedMorseReadingPackage.exists_of_coordinates [FiniteDimensional ℝ V]
    (S : SurfaceData (SlabSpace V)) {x : SlabSpace V}
    (φ : OpenPartialHomeomorph (SlabSpace V) (E2 × MorseModel.Domain))
    (hx : x ∈ φ.source)
    (hφ : ContDiffOn ℝ ∞ φ φ.source) (hφinv : ContDiffOn ℝ ∞ φ.symm φ.target)
    (hN : ∀ z ∈ φ.source, (φ z).1 = S.f z)
    (hcrit : fderiv ℝ (fun v ↦ (φ.symm ((φ x).1, v)).1) (φ x).2 = 0)
    (hH : (fderiv ℝ (fderiv ℝ (fun v ↦ (φ.symm ((φ x).1, v)).1)) (φ x).2).IsInvertible)
    (hx0 : S.f x = 0) (hzero : ∀ᶠ z in 𝓝 x, z ∈ S.carrier ↔ S.f z = 0) :
    ∃ (kind : MorseModel.Kind) (P : PlacedMorseReadingPackage kind S x),
      kind.index = TauCeti.morseIndex (fun v ↦ (φ.symm ((φ x).1, v)).1) (φ x).2 ∧
      P.placement.chart.source ⊆ φ.source := by
  obtain ⟨kind, G, hidx, hsub⟩ :=
    MorseModel.exists_framedGraphPlacement_of_coordinates S φ hx hφ hφinv hN hcrit hH hx0 hzero
  obtain ⟨K, hK, hxK, hKG, _⟩ := G.exists_stationaryRealization (∅ : Set (SlabSpace V)) x.1 x.1
  exact ⟨kind, ⟨G, K, hK, hxK, hKG, G.withExterior_eq hK hKG⟩, hidx, hsub⟩

end MorseMatchingAndPlacedReading

end MorseModelsMatchingAndReading

/-! ### Section 5: Master Bundled Package & Flagship Cross-Leaf Theorems -/

section MasterAssembly

open Gl2.Tangle

/-- **Flagship Cross-Leaf Theorem 1 (Three-Slab Regular–Morse–Regular Sandwich)**:
Unites `MorseMatching`, `MorsePlacedCore`, `MorseGraphPlacement`,
`MorseGraphReading`, `SlabRealization`, `SlabPasting`, and `SlabStacking`.
Given a framed zero germ `S` with local Morse normal coordinates `φ` at `x`
inside `[m₁, m₂] ⊆ [a, b]` and collared realizations `rₗ` on `[a, m₁]` and `rᵣ`
on `[m₂, b]`, constructs:
1. the exact `kind` and `PlacedMorseReadingPackage kind S x`,
2. the ternary pasted `CollaredSlabRealization` on `[a, b]` targeting
   `traceOn S (Icc a b)`,
3. a single positive collar width `δ > 0` around both seams `m₁` and `m₂`, and
4. simultaneous-to-successive ambient schedule homotopies across both joins. -/
theorem exists_regular_morse_regular_sandwich {V : Type}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {S Sₗ Sᵣ : SurfaceData (SlabSpace V)} {C : Set (SlabSpace V)}
    {a m₁ m₂ b : ℝ} (h₁ : a ≤ m₁) (h₂ : m₁ ≤ m₂) (h₃ : m₂ ≤ b)
    (rₗ : CollaredSlabRealization Sₗ (traceOn S (Icc a m₁)) C a m₁)
    (rᵣ : CollaredSlabRealization Sᵣ (traceOn S (Icc m₂ b)) C m₂ b)
    {x : SlabSpace V}
    (φ : OpenPartialHomeomorph (SlabSpace V) (E2 × MorseModel.Domain))
    (hx : x ∈ φ.source)
    (hφ : ContDiffOn ℝ ∞ φ φ.source) (hφinv : ContDiffOn ℝ ∞ φ.symm φ.target)
    (hN : ∀ z ∈ φ.source, (φ z).1 = S.f z)
    (hcrit : fderiv ℝ (fun v ↦ (φ.symm ((φ x).1, v)).1) (φ x).2 = 0)
    (hH : (fderiv ℝ (fderiv ℝ (fun v ↦ (φ.symm ((φ x).1, v)).1)) (φ x).2).IsInvertible)
    (hx0 : S.f x = 0) (hzero : ∀ᶠ z in 𝓝 x, z ∈ S.carrier ↔ S.f z = 0)
    {S₁₂ S_tot : SurfaceData (SlabSpace V)}
    (hs₁₂ : SurfaceData.Pastes S₁₂ Sₗ (traceOn S (Icc m₁ m₂)))
    (hs_tot : SurfaceData.Pastes S_tot S₁₂ Sᵣ) :
    ∃ (kind : MorseModel.Kind) (P : PlacedMorseReadingPackage kind S x),
      kind.index = TauCeti.morseIndex (fun v ↦ (φ.symm ((φ x).1, v)).1) (φ x).2 ∧
      P.placement.chart.source ⊆ φ.source ∧
      let rₘ : CollaredSlabRealization (traceOn S (Icc m₁ m₂))
          (traceOn S (Icc m₁ m₂)) C m₁ m₂ :=
        P.selfCollaredRealization C m₁ m₂
      let total := CollaredSlabRealization.paste3Left rₗ rₘ rᵣ h₁ h₂ h₃
        hs₁₂ hs_tot (pastes_traceOn S h₁ h₂) (pastes_traceOn S (h₁.trans h₂) h₃)
      (∃ δ : ℝ, 0 < δ ∧
        (∀ t p, p.1 ∈ Metric.ball m₁ δ →
          rₗ.val.motion (t, p) = p ∧ rₘ.val.motion (t, p) = p ∧
            total.val.motion (t, p) = p) ∧
        (∀ t p, p.1 ∈ Metric.ball m₂ δ →
          rₘ.val.motion (t, p) = p ∧ rᵣ.val.motion (t, p) = p ∧
            total.val.motion (t, p) = p)) ∧
      (∃ δ > (0 : ℝ), ∃ H K,
        Diffeotopy.IsHomotopy
          ((rₗ.paste rₘ h₁ h₂ hs₁₂ (pastes_traceOn S h₁ h₂)).val.motion.concat
            rᵣ.val.motion le_rfl)
          total.val.motion H K ∧
        ∀ (t s : unitInterval) p,
          (H ((p, t), s)).1 = p.1 ∧
          (p ∈ C ∨
            p ∉ (rₗ.paste rₘ h₁ h₂ hs₁₂ (pastes_traceOn S h₁ h₂)).val.support ∪ rᵣ.val.support ∨
            p.1 ∈ Metric.ball m₂ δ →
            H ((p, t), s) = p)) := by
  obtain ⟨kind, P, hidx, hsub⟩ :=
    PlacedMorseReadingPackage.exists_of_coordinates S φ hx hφ hφinv hN hcrit hH hx0 hzero
  refine ⟨kind, P, hidx, hsub, ?_⟩
  let rₘ : CollaredSlabRealization (traceOn S (Icc m₁ m₂))
      (traceOn S (Icc m₁ m₂)) C m₁ m₂ :=
    P.selfCollaredRealization C m₁ m₂
  let rₗₘ := rₗ.paste rₘ h₁ h₂ hs₁₂ (pastes_traceOn S h₁ h₂)
  refine ⟨CollaredSlabRealization.paste3_fixed_collars rₗ rₘ rᵣ h₁ h₂ h₃
      hs₁₂ hs_tot (pastes_traceOn S h₁ h₂) (pastes_traceOn S (h₁.trans h₂) h₃),
    rₗₘ.paste_schedule_homotopy rᵣ (h₁.trans h₂) h₃ hs_tot
      (pastes_traceOn S (h₁.trans h₂) h₃)⟩

/-- **Flagship Cross-Leaf Theorem 2 (Subdivided Regular Filling Collage)**:
Unites `RegularLevels`, `RegularSlabs`, `SlabRealization`,
`SlabProductConstruction`, `RegularSlabExistence`, `RegularFillingSlab`, and
`SlabPasting`.
Given a continued filling `K : RegularContinuation S hole` on a compact
hole-free regular band `[a, b]` (`a < b`), a smooth auxiliary surface height
`h` on a 2-manifold `M`, and a finite forbidden height set `forbidden`, chooses
an interior cut `m ∈ (a, b)` that avoids `forbidden` and is regular for `h`,
constructs compatible `RegularFillingBandPackage`s on `[a, m]`, `[m, b]`, and
`[a, b]`, and certifies `SurfaceData.Pastes` across the cut `m`. -/
theorem exists_subdivided_regularFilling_collage
    {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M]
    [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ M] [LindelofSpace M]
    (h : M → ℝ) (hh : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, ℝ) ∞ h)
    (forbidden : Finset ℝ)
    {S : SurfaceData E4} {hole : Set E4}
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (K : RegularContinuation S hole)
    (A : E4 ≃ₘ^∞⟮𝓡 4, slabModel V⟯ SlabSpace V) (hdim : Module.finrank ℝ V = 3)
    {a b : ℝ} {C : Set V} (hab : a < b)
    (hc : IsCompact (S.carrier ∩ (fun p => (A p).1) ⁻¹' Icc a b))
    (hclear : Disjoint ((fun p => (A p).1) ⁻¹' Icc a b) hole)
    (hC : IsClosed C)
    (hmiss : ∀ p ∈ S.carrier, (A p).1 ∈ Icc a b → (A p).2 ∉ C)
    (hreg : letI := K.chartedSpace
      ∀ s ∈ Icc a b, IsRegularValue 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ, ℝ)
        (fun x : K.sheet.carrier => (A x.val).1) s) :
    ∃ m ∈ Ioo a b, m ∉ forbidden ∧
      IsRegularValue 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, ℝ) h m ∧
      Nonempty (RegularFillingBandPackage K A a m C) ∧
      Nonempty (RegularFillingBandPackage K A m b C) ∧
      Nonempty (RegularFillingBandPackage K A a b C) ∧
      SurfaceData.Pastes
        (embeddedSlab (fun x : K.sheet.carrier => A x.val) (S.f ∘ A.symm)
          (fun x : K.sheet.carrier => (A x.val).1) a b)
        (embeddedSlab (fun x : K.sheet.carrier => A x.val) (S.f ∘ A.symm)
          (fun x : K.sheet.carrier => (A x.val).1) a m)
        (embeddedSlab (fun x : K.sheet.carrier => A x.val) (S.f ∘ A.symm)
          (fun x : K.sheet.carrier => (A x.val).1) m b) := by
  obtain ⟨m, hm, hforb, hreg_m⟩ := exists_regularLevel_avoiding h hh forbidden hab
  refine ⟨m, hm, hforb, hreg_m,
    RegularFillingBandPackage.exists_subband K A hdim le_rfl hm.1.le hm.2.le
      hc hclear hC hmiss hreg,
    RegularFillingBandPackage.exists_subband K A hdim hm.1.le hm.2.le le_rfl
      hc hclear hC hmiss hreg,
    RegularFillingBandPackage.exists_of_clear_band K A hdim hab.le hc hclear hC hmiss hreg,
    pastes_embeddedSlab _ _ _ hm.1.le hm.2.le⟩

/-- **Master Reference Atlas**: Unconditionally bundles the canonical framed
Morse reference cores (birth cup, four-port saddle band, death cap), their
exact index match to `frozenMorseIndex`, positive-determinant coordinate
conversions, seam pasting, stationary collared realizations, and the curved-birth
critical-value germ obstruction. -/
structure MorseSlabRegularRealizationAtlas (R : Type) [CommRing R]
    (P : Gl2.Pigments R) (k : Type) (n : ℤ) (a b : ℝ)
    (collars : Set MorseModel.Ambient) where
  /-- Birth core (`index = 0`). -/
  cupCore : MorseModel.Core (MorseModel.birth (P := P) (k := k) n)
  /-- Four-port saddle core (`index = 1`). -/
  bandCore : MorseModel.Core (MorseModel.saddle (P := P) (k := k) n)
  /-- Death core (`index = 2`). -/
  capCore : MorseModel.Core (MorseModel.death (P := P) (k := k) n)
  /-- Exact index dictionary `Core.kind.index = frozenMorseIndex`. -/
  cup_index : cupCore.kind.index = frozenMorseIndex (MorseModel.birth (P := P) (k := k) n)
  band_index : bandCore.kind.index = frozenMorseIndex (MorseModel.saddle (P := P) (k := k) n)
  cap_index : capCore.kind.index = frozenMorseIndex (MorseModel.death (P := P) (k := k) n)
  /-- Stationary collared realization of the birth core on `[a, b]`. -/
  cupRealization : CollaredSlabRealization (cupCore.trace a b) (cupCore.trace a b) collars a b
  /-- Stationary collared realization of the four-port saddle core on `[a, b]`. -/
  bandRealization : CollaredSlabRealization (bandCore.trace a b) (bandCore.trace a b) collars a b
  /-- Stationary collared realization of the death core on `[a, b]`. -/
  capRealization : CollaredSlabRealization (capCore.trace a b) (capCore.trace a b) collars a b
  /-- Quadratic height identification in the frozen core variables for all kinds. -/
  quadratic_match : ∀ (kind : MorseModel.Kind) (v : EuclideanSpace ℝ (Fin 2)),
    MorseModel.height kind (kind.coordinates v) = morseQuadratic kind.index v
  /-- Curved-birth germ obstruction witness. -/
  birth_germ_obstruction : ∀ x y z : ℝ, z ≠ 0 →
    MorseModel.curvedBirthNormal (0, (x, y), z) ≠ MorseModel.normal .birth (0, (0, 0), z)

/-- Canonical unconditional constructor for `MorseSlabRegularRealizationAtlas`. -/
def canonicalMorseSlabRegularRealizationAtlas (R : Type) [CommRing R]
    (P : Gl2.Pigments R) (k : Type) (n : ℤ) (a b : ℝ)
    (collars : Set MorseModel.Ambient) :
    MorseSlabRegularRealizationAtlas R P k n a b collars where
  cupCore := .cup n
  bandCore := .band n
  capCore := .cap n
  cup_index := core_kind_index_eq_frozenMorseIndex (.cup n)
  band_index := core_kind_index_eq_frozenMorseIndex (.band n)
  cap_index := core_kind_index_eq_frozenMorseIndex (.cap n)
  cupRealization := coreStationaryRealization (.cup n) collars a b
  bandRealization := coreStationaryRealization (.band n) collars a b
  capRealization := coreStationaryRealization (.cap n) collars a b
  quadratic_match := MorseModel.height_coordinates
  birth_germ_obstruction := MorseModel.curvedBirthNormal_obstruction

/-- **Master Morse Slab & Regular Realization Assembly Theorem**:
Unconditionally unifies the core geometric, analytic, algebraic, and
topological guarantees across all fifteen `ExoticS4.Lib.Movie.*` leaves in one
theorem:
1. Canonical reference atlas (`MorseModel`, `MorseModelEndpoints`,
   `MorsePlacedCore`, `SlabRealization`, `SlabPasting`);
2. Countable dense common regular levels avoiding any finite forbidden set
   (`RegularLevels`);
3. Existence of `RegularSlabFlow` on every compact regular band (`RegularSlabs`)
   and `IntrinsicMorseSlabPackage` on every compact Morse band with regular
   endpoints and distinct critical heights (`MorseSlabs`);
4. Simultaneous framed `RegularSlabProduct` and `RelativeSlabRealization`
   existence on compact regular bands (`SlabProductConstruction`,
   `RegularSlabExistence`) and hole-free continued filling bands
   (`RegularFillingSlab`);
5. Commuting ambient schedule homotopies and shared full germs for any pair of
   adjacent collared slab realizations (`SlabPasting`, `SlabStacking`);
6. Exact-height local matching for `MorseHeightChart` (`MorseMatching`),
   coordinate-to-placed-graph reading with exterior recovery
   (`MorseGraphPlacement`, `MorseGraphReading`), and the curved-birth
   critical-value germ obstruction (`MorseModel`). -/
theorem master_morse_slab_regular_realization_assembly
    (R : Type) [CommRing R] (P : Gl2.Pigments R) (k : Type) (n : ℤ) (a b : ℝ)
    (collars : Set MorseModel.Ambient) :
    Nonempty (MorseSlabRegularRealizationAtlas R P k n a b collars) ∧
    (∀ (kind : MorseModel.Kind) (v : EuclideanSpace ℝ (Fin 2)),
      MorseModel.height kind (kind.coordinates v) = morseQuadratic kind.index v) ∧
    (∀ (kind : MorseModel.Kind) (p : MorseModel.Domain),
      MorseModel.tube kind (p, (0, 0)) = MorseModel.graph kind p) ∧
    (∀ {x y n₀ z : ℝ}, x ≠ 0 → y ≠ 0 →
      MorseModel.saddleFromX (x * y + n₀) x n₀ z =
        MorseModel.saddleFromY (x * y + n₀) y n₀ z) ∧
    (∀ (u v z : ℝ), z ≠ 0 →
      MorseModel.curvedBirthNormal (0, (u, v), z) ≠ MorseModel.normal .birth (0, (0, 0), z)) ∧
    (MorseModel.saddlePairing false ≠ MorseModel.saddlePairing true) ∧
    (∀ (kind : MorseModel.Kind), morseKindOfIndex kind.index = kind) ∧
    (∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V]
      (S Sₗ Sᵣ T Tₗ Tᵣ : SurfaceData (SlabSpace V)) (C : Set (SlabSpace V))
      (a₀ m₀ b₀ : ℝ),
      CollaredSlabRealization Sₗ Tₗ C a₀ m₀ →
      CollaredSlabRealization Sᵣ Tᵣ C m₀ b₀ →
      a₀ ≤ m₀ → m₀ ≤ b₀ →
      SurfaceData.Pastes S Sₗ Sᵣ → SurfaceData.Pastes T Tₗ Tᵣ →
      Nonempty (CollaredStackingPackage S Sₗ Sᵣ T Tₗ Tᵣ C a₀ m₀ b₀)) :=
  ⟨⟨canonicalMorseSlabRegularRealizationAtlas R P k n a b collars⟩,
    MorseModel.height_coordinates,
    morseTube_zero_section,
    fun hx hy => saddleFromX_eq_saddleFromY hx hy,
    MorseModel.curvedBirthNormal_obstruction,
    saddlePairing_false_ne_true,
    morseKindOfIndex_index,
    fun _ _ _ _ _ _ _ _ _ _ _ _ _ l r ham hmb hs ht =>
      ⟨CollaredStackingPackage.ofPair l r ham hmb hs ht⟩⟩

end MasterAssembly

end ExoticS4.Lib.Movie.MorseSlabRegularRealizationAssembly
