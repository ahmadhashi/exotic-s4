/-
Unified Paper F / Paper X assembly of skein width counting, matching and rematching bounds,
packing tensors and asymptotics, annular cocenter comparison, graded cohomology transfer,
radial vacuum charts, blue endpoint motion, polygon detection cap lifts, knot-cap sewing,
and staged heart filtrations.
-/
module

public import ExoticS4.Paper.SkeinWidth.DimensionCount
public import ExoticS4.Paper.SkeinWidth.MatchingCount
public import ExoticS4.Paper.SkeinWidth.PackingAsymptotics
public import ExoticS4.Paper.SkeinWidth.PackingCount
public import ExoticS4.Paper.SkeinWidth.PackingTensors
public import ExoticS4.Paper.SkeinWidth.Rematching
public import ExoticS4.Paper.AnnularCocenterComparison
public import ExoticS4.Paper.AnnularComparisonData
public import ExoticS4.Paper.DetectionCapLift
public import ExoticS4.Paper.PlanarHom.BlueEndpointMotion
public import ExoticS4.Paper.PlanarHom.GradedTransfer
public import ExoticS4.Paper.Sewing.KnotCapBoundary
public import ExoticS4.Paper.Sewing.KnotCapPairing
public import ExoticS4.Paper.Heart.StagedFiltration
public import ExoticS4.Lib.Annular.RadialVacuumCharts

/-!
# Skein width, packing asymptotics, annular comparison, sewing & staged heart assembly

This module unifies fifteen leaves across `Paper.SkeinWidth`, `Paper.PlanarHom`,
`Paper.Sewing`, `Paper.Heart`, top-level `Paper`, and `Lib.Annular` into five cohesive
mathematical pillars and one master assembly interface:

1. **Skein width counting, matching bounds & rematching (`SkeinWidthCountingRematchingPackage`):**
   Unifies `DimensionCount`, `MatchingCount`, and `Rematching`. Establishes opener/closer
   duality (`openers.card = m`), the sharper central binomial bound `Nat.card (Matching m) ≤
   (2 * m).choose m ≤ 4 ^ m`, circle-count symmetry and exact equality characterization
   `a.circleCount b = m ↔ a = b`, rematching defect bounds on opener symmetric differences and
   `Gl2DiskTheory` morphism ranks (`arcRank`), monotonicity and positivity of `barCompositions`
   and `barDegreeLists`, and a combined matching-and-bar dimension bound deriving
   `log (1 + D) ≤ C n² log (2 + n)` with matching-tuple prefactors.

2. **Packing tensors, copy counts, growth exponents & connected-sum periodicity
   (`SkeinWidthPackingAsymptoticsPackage`):**
   Unifies `PackingTensors`, `PackingCount`, and `PackingAsymptotics` together with
   `DimensionCount`. Establishes subset-tensor functoriality, reindexing invariance, copy-count
   exponential bounds directly from `subsetTensor` embeddings and Theorem F:7.1 dimension
   estimates, the sharp upper limsup bound `limsup log log (2 + D m) / log m ≤ 2` from the
   dimension estimate, the two-sided growth-exponent sandwich
   `log b / log (b L) ≤ limsup ≤ 2`, and connected-sum power injectivity from vanishing limsup.

3. **Graded transfer, annular comparison, cocenter bounds & radial vacuum charts
   (`AnnularCocenterRadialPackage`):**
   Unifies `PlanarHom.GradedTransfer`, `AnnularComparisonData`, `AnnularCocenterComparison`,
   and `Lib.Annular.RadialVacuumCharts` together with `MatchingCount` and `Rematching`.
   Establishes functoriality of `QuasiIso.hdegEquiv` and `ChainIso.hdegEquiv`, full
   `coreWinding` parity and `SignedCutIndex` construction, annular degree-zero finite-
   dimensionality and explicit matching rank bound `finrank ≤ 4 ^ m * arcRank m m q ≤ 8 ^ m`,
   exact multiplicity equalities `finrank (power e ⟶ Adj) = halfCount (2 * e) 2` from
   `SignedPowerExcision.adjoint_of_balanced_tests`, and radial vacuum test vanishing criteria
   feeding directly into `AnnularComparisonPlacement.exists_comparison`.

4. **Blue endpoint motion, detection cap lifts & knot-cap sewing
   (`BlueMotionCapSewingPackage`):**
   Unifies `PlanarHom.BlueEndpointMotion`, `DetectionCapLift`, `Sewing.KnotCapBoundary`, and
   `Sewing.KnotCapPairing`. Establishes bijectivity, off-support slot invariance, and smooth
   far-commutativity of `spatialMotion`, concatenation and inverse-return laws for `wordMotion`,
   lift-independence of `CapLift` pairings and bank marks for `polygonPairs`, functorial
   pre- and post-composition of `CompressionBoundaryReading`, and end-to-end vacuum specialization
   and double-bar contraction for `knotCapPairFromBoundary`.

5. **Staged heart filtrations, perverse sorting & graded cohomology transfer
   (`HeartStagedFiltrationPackage`):**
   Unifies `Heart.StagedFiltration` with `PlanarHom.GradedTransfer`. Establishes singleton
   and forward quasi-isomorphism transport of `StagedFiltration`, concatenation across cones,
   direct perverse sorting into `SimpleFiltration L true` and `DGCat.SortedFiltration`, the
   end-to-end Lemma X:11.4 cube-of-resolutions width-drop theorem across `cone_ofElement`,
   and graded cohomology transfer across objectwise quasi-isomorphisms.

6. **Master Grand-Unification Assembly (`SkeinWidthPackingAnnularComparisonMasterAssembly`):**
   Bundles all five pillar packages and proves flagship cross-leaf theorems simultaneously
   uniting all fifteen leaves.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace ExoticS4.Paper.SkeinWidth.SkeinWidthPackingAnnularComparisonAssembly

/-!
## Section 1: Skein width counting, matching bounds, and rematching
-/

section SkeinWidthCountingRematching

open Finset ExoticS4 ExoticS4.SkeinWidth

section MatchingAndRematching

variable {m : ℕ}

/-- The set of right endpoints (closers) `{i | a.σ i < i}` of a crossingless matching
(F l.≈4311-4313). -/
def matchingClosers (a : Matching m) : Finset (Fin (2 * m)) :=
  Finset.univ.filter fun i => a.σ i < i

/-- An index is a closer of `a` if and only if it is not an opener of `a`. -/
theorem mem_matchingClosers_iff_not_mem_openers (a : Matching m) (i : Fin (2 * m)) :
    i ∈ matchingClosers a ↔ i ∉ a.openers := by
  simp only [matchingClosers, Matching.openers, mem_filter, mem_univ, true_and, not_lt]
  exact ⟨fun h => le_of_lt h, fun h => lt_of_le_of_ne h (a.noFix i)⟩

/-- Openers and closers of a crossingless matching are disjoint. -/
theorem disjoint_openers_matchingClosers (a : Matching m) :
    Disjoint a.openers (matchingClosers a) := by
  rw [Finset.disjoint_left]
  intro i hi hci
  exact (mem_matchingClosers_iff_not_mem_openers a i).1 hci hi

/-- Every endpoint of a crossingless matching is either an opener or a closer. -/
theorem openers_union_matchingClosers (a : Matching m) :
    a.openers ∪ matchingClosers a = Finset.univ := by
  ext i
  simp only [mem_union, mem_univ, iff_true, mem_matchingClosers_iff_not_mem_openers]
  exact em (i ∈ a.openers)

/-- The involution `a.σ` maps openers bijectively onto closers, so both sets have equal size. -/
theorem card_openers_eq_card_matchingClosers (a : Matching m) :
    a.openers.card = (matchingClosers a).card := by
  refine Finset.card_bij (fun i _ => a.σ i) ?_ ?_ ?_
  · intro i hi
    simp only [Matching.openers, mem_filter, mem_univ, true_and] at hi
    simp only [matchingClosers, mem_filter, mem_univ, true_and, a.invol]
    exact hi
  · intro i _ j _ hij
    exact a.σ.injective hij
  · intro j hj
    simp only [matchingClosers, mem_filter, mem_univ, true_and] at hj
    refine ⟨a.σ j, ?_, a.invol j⟩
    simp only [Matching.openers, mem_filter, mem_univ, true_and, a.invol]
    exact hj

/-- Every crossingless matching of `2m` points has exactly `m` left endpoints (openers). -/
theorem card_openers_eq (a : Matching m) : a.openers.card = m := by
  have hsum : a.openers.card + (matchingClosers a).card = 2 * m := by
    rw [← Finset.card_union_of_disjoint (disjoint_openers_matchingClosers a),
      openers_union_matchingClosers, Finset.card_univ, Fintype.card_fin]
  have heq := card_openers_eq_card_matchingClosers a
  omega

/-- Every crossingless matching of `2m` points has exactly `m` right endpoints (closers). -/
theorem card_matchingClosers_eq (a : Matching m) : (matchingClosers a).card = m := by
  rw [← card_openers_eq_card_matchingClosers, card_openers_eq]

/-- Sharpening `Matching.natCard_le`: every matching maps injectively to an `m`-element subset
of `Fin (2 * m)`, yielding the central binomial bound `Nat.card (Matching m) ≤ (2 * m).choose m`. -/
theorem natCard_matching_le_choose (m : ℕ) :
    Nat.card (Matching m) ≤ (2 * m).choose m := by
  let f : Matching m → {s : Finset (Fin (2 * m)) // s.card = m} :=
    fun a => ⟨a.openers, card_openers_eq a⟩
  have hf : Function.Injective f := fun a b hab =>
    Matching.openers_injective (congrArg Subtype.val hab)
  calc Nat.card (Matching m)
      ≤ Nat.card {s : Finset (Fin (2 * m)) // s.card = m} :=
        Nat.card_le_card_of_injective f hf
    _ = (Finset.powersetCard m (Finset.univ : Finset (Fin (2 * m)))).card := by
        rw [Nat.card_eq_fintype_card, ← Fintype.card_coe]
        refine Fintype.card_congr ?_
        exact
          { toFun := fun s => ⟨s.val, Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, s.property⟩⟩
            invFun := fun s => ⟨s.val, (Finset.mem_powersetCard.1 s.property).2⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
    _ = (2 * m).choose m := by
        rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- The central binomial bound implies the exponential bound `4 ^ m` of `Matching.natCard_le`. -/
theorem choose_two_mul_le_four_pow (m : ℕ) : (2 * m).choose m ≤ 4 ^ m := by
  have h1 : (2 * m).choose m ≤ 2 ^ (2 * m) := Nat.choose_le_two_pow (2 * m) m
  have h2 : 2 ^ (2 * m) = 4 ^ m := by rw [pow_mul]; norm_num
  omega

/-- The circle count `c(a, b)` of two matchings is symmetric in `a` and `b`. -/
theorem circleCount_symm (a b : Matching m) : a.circleCount b = b.circleCount a := by
  simp only [Matching.circleCount]
  have hset : ({a.σ, b.σ} : Set (Equiv.Perm (Fin (2 * m)))) = {b.σ, a.σ} := Set.pair_comm _ _
  rw [hset]

/-- The rematching defect `m - c(a, b)` measuring the minimal quantum degree between two
matchings `a` and `b` (F l.≈4334-4340). -/
def rematchingDefect (a b : Matching m) : ℕ :=
  m - a.circleCount b

/-- The rematching defect is symmetric. -/
theorem rematchingDefect_symm (a b : Matching m) :
    rematchingDefect a b = rematchingDefect b a := by
  simp [rematchingDefect, circleCount_symm]

/-- The rematching defect of a matching with itself is zero. -/
theorem rematchingDefect_self (a : Matching m) : rematchingDefect a a = 0 := by
  simp [rematchingDefect, Matching.circleCount_self]

/-- Two matchings have `m` circles in their union if and only if they are equal. -/
theorem circleCount_eq_self_iff (a b : Matching m) : a.circleCount b = m ↔ a = b := by
  constructor
  · intro h
    have hle := a.card_ne_add_four_mul_circleCount_le b
    rw [h] at hle
    have hzero : (Finset.univ.filter fun i => a.σ i ≠ b.σ i).card = 0 := by omega
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hzero
    have hσ : a.σ = b.σ := Equiv.ext fun i => by
      have hi := hzero (Finset.mem_univ i)
      exact not_not.1 hi
    cases a
    cases b
    cases hσ
    rfl
  · rintro rfl
    exact a.circleCount_self

/-- The rematching defect vanishes if and only if the two matchings are equal. -/
theorem rematchingDefect_eq_zero_iff (a b : Matching m) :
    rematchingDefect a b = 0 ↔ a = b := by
  have hle := a.circleCount_le b
  rw [← circleCount_eq_self_iff]
  unfold rematchingDefect
  omega

/-- Distinct matchings of `2m` points have strictly fewer than `m` circles in their union. -/
theorem circleCount_lt_of_ne {a b : Matching m} (hne : a ≠ b) : a.circleCount b < m :=
  lt_of_le_of_ne (a.circleCount_le b) fun h => hne ((circleCount_eq_self_iff a b).1 h)

/-- Distinct matchings have strictly positive rematching defect. -/
theorem rematchingDefect_pos_of_ne {a b : Matching m} (hne : a ≠ b) :
    0 < rematchingDefect a b := by
  have hlt := circleCount_lt_of_ne hne
  unfold rematchingDefect
  omega

/-- For `m > 0`, the union of any two matchings of `2m` points has at least one circle. -/
theorem circleCount_pos_of_pos (hm : 0 < m) (a b : Matching m) : 0 < a.circleCount b := by
  classical
  have : Nonempty (Fin (2 * m)) := ⟨⟨0, by omega⟩⟩
  have : Nonempty (MulAction.orbitRel.Quotient
      (Subgroup.closure {a.σ, b.σ}) (Fin (2 * m))) :=
    ⟨Quotient.mk _ ⟨0, by omega⟩⟩
  exact Nat.card_pos

/-- The rematching bound expressed via `rematchingDefect`. -/
theorem card_ne_le_four_mul_rematchingDefect (a b : Matching m) :
    (Finset.univ.filter fun i => a.σ i ≠ b.σ i).card ≤ 4 * rematchingDefect a b :=
  a.card_ne_le b

/-- Every endpoint where `a` and `b` disagree on being an opener is an endpoint where
`a.σ i ≠ b.σ i`, so the symmetric difference of opener sets has size at most
`4 * rematchingDefect a b`. -/
theorem card_openers_symmDiff_le (a b : Matching m) :
    (symmDiff a.openers b.openers).card ≤ 4 * rematchingDefect a b := by
  classical
  refine le_trans (Finset.card_le_card ?_) (a.card_ne_le b)
  intro i hi
  simp only [Finset.mem_symmDiff, Matching.openers, mem_filter, mem_univ, true_and] at hi ⊢
  intro hEq
  rw [hEq] at hi
  rcases hi with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact h2 h1
  · exact h2 h1

/-- The number of endpoints where two matchings agree is at least `4 * c(a, b) - 2 * m`. -/
theorem four_mul_circleCount_le_card_eq_add (a b : Matching m) :
    4 * a.circleCount b ≤
      (Finset.univ.filter fun i => a.σ i = b.σ i).card + 2 * m := by
  classical
  have hpart :
      (Finset.univ.filter fun i => a.σ i = b.σ i).card +
        (Finset.univ.filter fun i => a.σ i ≠ b.σ i).card = 2 * m := by
    have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin (2 * m))))
      (p := fun i : Fin (2 * m) => a.σ i = b.σ i)
    simpa only [Finset.card_univ, Fintype.card_fin] using h
  have hle := a.card_ne_add_four_mul_circleCount_le b
  omega

/-- The `arcRank` formula vanishes whenever the quantum degree lies below `m - c`. -/
theorem arcRank_eq_zero_of_lt (m c : ℕ) {q : ℤ} (hq : q < (m : ℤ) - c) :
    arcRank m c q = 0 := by
  unfold arcRank
  refine Finset.sum_eq_zero fun j hj => ?_
  simp only [Finset.mem_filter, Finset.mem_range] at hj
  omega

/-- The `arcRank` formula vanishes whenever the quantum degree exceeds `m + c`. -/
theorem arcRank_eq_zero_of_gt (m c : ℕ) {q : ℤ} (hq : (m : ℤ) + c < q) :
    arcRank m c q = 0 := by
  unfold arcRank
  refine Finset.sum_eq_zero fun j hj => ?_
  simp only [Finset.mem_filter, Finset.mem_range] at hj
  omega

/-- In degree zero, the self-intersection rank of any matching is `1`. -/
theorem arcRank_self_zero (m : ℕ) : arcRank m m 0 = 1 := by
  unfold arcRank
  have hfilt : (Finset.range (m + 1)).filter (fun j : ℕ => (0 : ℤ) = (m : ℤ) - m + 2 * j) =
      {0} := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
    omega
  rw [hfilt, Finset.sum_singleton, Nat.choose_zero_right]

/-- The `arcRank` at any quantum degree is bounded above by `2 ^ c`. -/
theorem arcRank_le_two_pow (m c : ℕ) (q : ℤ) : arcRank m c q ≤ 2 ^ c := by
  unfold arcRank
  calc ∑ j ∈ (Finset.range (c + 1)).filter (fun j : ℕ => q = (m : ℤ) - c + 2 * j), c.choose j
      ≤ ∑ j ∈ Finset.range (c + 1), c.choose j :=
        Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    _ = 2 ^ c := Nat.sum_range_choose c

/-- Combining `arcRank_le_two_pow` and `Matching.circleCount_le`: for any two matchings `a, b`
of `2m` points, `arcRank m (a.circleCount b) q ≤ 2 ^ m`. -/
theorem arcRank_matching_le_two_pow (a b : Matching m) (q : ℤ) :
    arcRank m (a.circleCount b) q ≤ 2 ^ m :=
  (arcRank_le_two_pow m (a.circleCount b) q).trans
    (Nat.pow_le_pow_right (by norm_num) (a.circleCount_le b))

/-- In any `Gl2DiskTheory`, the degree-zero morphism space between two matching webs has
dimension bounded by `2 ^ m`. -/
theorem hom_finrank_le_two_pow {k : Type} [Field k] (T : Gl2DiskTheory k)
    (a b : Matching m) (q : ℤ) :
    Module.finrank k ↥(((T.disk m).Hom (T.web a) (T.web b)).Hdeg 0 q) ≤ 2 ^ m := by
  rw [T.hom_rank m a b q]
  exact arcRank_matching_le_two_pow a b q

/-- In any `Gl2DiskTheory`, the degree-zero morphism space between two matching webs vanishes
strictly below their rematching defect `m - c(a, b)`. -/
theorem hom_Hdeg_eq_bot_of_lt_rematchingDefect {k : Type} [Field k] (T : Gl2DiskTheory k)
    (a b : Matching m) {q : ℤ} (hq : q < (rematchingDefect a b : ℤ)) :
    ((T.disk m).Hom (T.web a) (T.web b)).Hdeg 0 q = ⊥ := by
  have : Module.Finite k ↥(((T.disk m).Hom (T.web a) (T.web b)).Hdeg 0 q) :=
    T.hom_finite m a b q
  have hrank : Module.finrank k ↥(((T.disk m).Hom (T.web a) (T.web b)).Hdeg 0 q) = 0 := by
    rw [T.hom_rank m a b q]
    have hle := a.circleCount_le b
    have hq' : q < (m : ℤ) - a.circleCount b := by
      unfold rematchingDefect at hq
      omega
    exact arcRank_eq_zero_of_lt m (a.circleCount b) hq'
  have hsub : Subsingleton ↥(((T.disk m).Hom (T.web a) (T.web b)).Hdeg 0 q) :=
    Module.finrank_zero_iff.1 hrank
  exact Submodule.subsingleton_iff_eq_bot.1 hsub

/-- There are at most `4 ^ (r * m)` tuples of `r` crossingless matchings of `2m` points. -/
theorem natCard_matching_tuple_le (r m : ℕ) :
    Nat.card (Fin r → Matching m) ≤ 4 ^ (r * m) := by
  classical
  have : Fintype (Matching m) := Fintype.ofFinite (Matching m)
  rw [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin]
  have hbase : Fintype.card (Matching m) ≤ 4 ^ m := by
    simpa only [Nat.card_eq_fintype_card] using Matching.natCard_le (m := m)
  calc (Fintype.card (Matching m)) ^ r ≤ (4 ^ m) ^ r := Nat.pow_le_pow_left hbase r
    _ = 4 ^ (r * m) := by rw [← pow_mul, mul_comm]

/-- Exponential real form of `natCard_matching_tuple_le`: `Nat.card (Fin r → Matching m) ≤
exp (r * m * log 4)`. -/
theorem natCard_matching_tuple_le_exp (r m : ℕ) :
    (Nat.card (Fin r → Matching m) : ℝ) ≤ Real.exp ((r * m : ℝ) * Real.log 4) := by
  have hnat : (Nat.card (Fin r → Matching m) : ℝ) ≤ (4 : ℝ) ^ (r * m) := by
    exact_mod_cast natCard_matching_tuple_le r m
  have hexp : (4 : ℝ) ^ (r * m) = Real.exp ((r * m : ℝ) * Real.log 4) := by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 4),
      Nat.cast_mul, mul_comm]
  exact hnat.trans hexp.le

end MatchingAndRematching

section BarCompositionsAndDimension

/-- `compositionsUpTo N` is monotone in the total-degree bound `N`. -/
theorem compositionsUpTo_mono {N₁ N₂ : ℕ} (h : N₁ ≤ N₂) :
    compositionsUpTo N₁ ⊆ compositionsUpTo N₂ := by
  intro c hc
  rw [mem_compositionsUpTo] at hc ⊢
  exact hc.trans h

/-- `barCompositions B N` is monotone in the total-degree bound `N`. -/
theorem barCompositions_mono (B : ℕ) {N₁ N₂ : ℕ} (h : N₁ ≤ N₂) :
    barCompositions B N₁ ⊆ barCompositions B N₂ := by
  intro c hc
  rw [mem_barCompositions] at hc ⊢
  exact hc.trans h

/-- `barDegreeLists B N` is monotone in the total-degree bound `N`. -/
theorem barDegreeLists_mono (B : ℕ) {N₁ N₂ : ℕ} (h : N₁ ≤ N₂) :
    barDegreeLists B N₁ ⊆ barDegreeLists B N₂ :=
  fun _ ⟨hpos, hsum⟩ => ⟨hpos, hsum.trans h⟩

/-- The all-empty bar composition always belongs to `barCompositions B N`. -/
theorem empty_mem_barCompositions (B N : ℕ) :
    (fun _ : Fin B => (⟨0, Composition.ones 0⟩ : Σ n, Composition n)) ∈
      barCompositions B N := by
  rw [mem_barCompositions]
  simp

/-- `barCompositions B N` is always nonempty. -/
theorem card_barCompositions_pos (B N : ℕ) : 0 < #(barCompositions B N) :=
  Finset.card_pos.2 ⟨_, empty_mem_barCompositions B N⟩

/-- At total degree zero, `barCompositions B 0` has cardinality exactly `1`. -/
theorem card_barCompositions_zero (B : ℕ) : #(barCompositions B 0) = 1 := by
  refine Finset.card_eq_one.2 ⟨fun _ => ⟨0, Composition.ones 0⟩, ?_⟩
  ext c
  simp only [mem_barCompositions, Finset.mem_singleton, Nat.le_zero, Finset.sum_eq_zero_iff,
    Finset.mem_univ, true_implies]
  constructor
  · intro hc
    funext i
    have hi : (c i).1 = 0 := hc i
    cases hci : c i with
    | mk n comp =>
      rw [hci] at hi
      subst hi
      refine Sigma.ext rfl (heq_of_eq ?_)
      ext
      cases hbl : comp.blocks with
      | nil => simp [Composition.ones]
      | cons d l =>
        have hpos : 0 < d := comp.blocks_pos (by rw [hbl]; exact List.mem_cons_self)
        have hsum := comp.blocks_sum
        rw [hbl, List.sum_cons] at hsum
        omega
  · rintro rfl _
    rfl

/-- The bar sum `∑ c ∈ barCompositions B N, ∏ i, ((c i).2.blocks.map A).prod` is monotone in
the total-degree bound `N` for nonnegative per-arrow counts `A`. -/
theorem sum_prod_blocks_mono_N {B N₁ N₂ : ℕ} (hN : N₁ ≤ N₂) {A : ℕ → ℝ} (hA0 : ∀ d, 0 ≤ A d) :
    ∑ c ∈ barCompositions B N₁, ∏ i, ((c i).2.blocks.map A).prod ≤
      ∑ c ∈ barCompositions B N₂, ∏ i, ((c i).2.blocks.map A).prod :=
  Finset.sum_le_sum_of_subset_of_nonneg (barCompositions_mono B hN) fun c _ _ =>
    prod_blocks_nonneg hA0 c

/-- The bar sum is monotone in the per-arrow bound function `A`. -/
theorem sum_prod_blocks_mono_A {B N : ℕ} {A₁ A₂ : ℕ → ℝ} (hA₁ : ∀ d, 0 ≤ A₁ d)
    (hA : ∀ d, A₁ d ≤ A₂ d) :
    ∑ c ∈ barCompositions B N, ∏ i, ((c i).2.blocks.map A₁).prod ≤
      ∑ c ∈ barCompositions B N, ∏ i, ((c i).2.blocks.map A₂).prod := by
  refine Finset.sum_le_sum fun c _ => ?_
  refine Finset.prod_le_prod₀ (fun i _ => List.prod_nonneg fun y hy => ?_) fun i _ => ?_
  · obtain ⟨d, -, rfl⟩ := List.mem_map.1 hy
    exact hA₁ d
  · induction (c i).2.blocks with
    | nil => simp
    | cons d l ih =>
      simp only [List.map_cons, List.prod_cons]
      exact mul_le_mul (hA d) ih (List.prod_nonneg fun y hy => by
        obtain ⟨b, -, rfl⟩ := List.mem_map.1 hy
        exact hA₁ b) ((hA₁ d).trans (hA d))

/-- **Cross-leaf dimension bound with matching-tuple prefactor (Leaves 1 & 2):**
If the initial prefactor is `F₀ * Nat.card (Fin r → Matching m)` where `F₀ ≤ exp (K₀ * n²)`
and the total matching width satisfies `r * m ≤ M₀ * n²`, then `log (1 + D) ≤
(1 + (K₀ + M₀ * log 4) + 2 a + B + C₁ a) * n² * log (2 + n)`. -/
theorem log_one_add_le_of_matching_and_bar {n a B C₁ N r m M₀ : ℕ} {K₀ F₀ D : ℝ}
    {A : ℕ → ℝ} (hn : 1 ≤ n) (hK₀ : 0 ≤ K₀) (hrm : r * m ≤ M₀ * n ^ 2) (hN : N ≤ a * n ^ 2)
    (hA0 : ∀ d, 0 ≤ A d) (hA : ∀ d, A d ≤ (2 + n : ℝ) ^ (C₁ * d))
    (hF₀ : F₀ ≤ Real.exp (K₀ * n ^ 2)) (hD0 : 0 ≤ D)
    (hD : D ≤ F₀ * (Nat.card (Fin r → Matching m) : ℝ) *
      ∑ c ∈ barCompositions B N, ∏ i, ((c i).2.blocks.map A).prod) :
    Real.log (1 + D) ≤
      (1 + (K₀ + M₀ * Real.log 4) + 2 * a + B + C₁ * a) * n ^ 2 * Real.log (2 + n) := by
  have hlog4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have hK : 0 ≤ K₀ + M₀ * Real.log 4 := by positivity
  have hmatch : (Nat.card (Fin r → Matching m) : ℝ) ≤
      Real.exp ((M₀ * Real.log 4) * (n : ℝ) ^ 2) := by
    refine (natCard_matching_tuple_le_exp r m).trans (Real.exp_le_exp.2 ?_)
    have hrm' : ((r * m : ℕ) : ℝ) ≤ (M₀ : ℝ) * (n : ℝ) ^ 2 := by exact_mod_cast hrm
    push_cast at hrm'
    nlinarith
  have hF : F₀ * (Nat.card (Fin r → Matching m) : ℝ) ≤
      Real.exp ((K₀ + M₀ * Real.log 4) * n ^ 2) := by
    calc F₀ * (Nat.card (Fin r → Matching m) : ℝ)
        ≤ Real.exp (K₀ * n ^ 2) * Real.exp ((M₀ * Real.log 4) * n ^ 2) :=
          mul_le_mul hF₀ hmatch (Nat.cast_nonneg _) (Real.exp_pos _).le
      _ = Real.exp ((K₀ + M₀ * Real.log 4) * n ^ 2) := by
          rw [← Real.exp_add]
          ring_nf
  exact log_one_add_le_of_le_sum_prod hn hK hN hA0 hA hF hD0 hD

/-- Explicit constant extraction for the combined matching-and-bar dimension bound. -/
theorem exists_log_one_add_le_of_matching (a B C₁ M₀ : ℕ) {K₀ : ℝ} (hK₀ : 0 ≤ K₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n N r m : ℕ, ∀ (F₀ D : ℝ) (A : ℕ → ℝ),
      1 ≤ n → r * m ≤ M₀ * n ^ 2 → N ≤ a * n ^ 2 →
      (∀ d, 0 ≤ A d) → (∀ d, A d ≤ (2 + n : ℝ) ^ (C₁ * d)) →
      F₀ ≤ Real.exp (K₀ * n ^ 2) → 0 ≤ D →
      D ≤ F₀ * (Nat.card (Fin r → Matching m) : ℝ) *
        ∑ c ∈ barCompositions B N, ∏ i, ((c i).2.blocks.map A).prod →
      Real.log (1 + D) ≤ C * n ^ 2 * Real.log (2 + n) := by
  have hlog4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  refine ⟨1 + (K₀ + M₀ * Real.log 4) + 2 * a + B + C₁ * a, by positivity, ?_⟩
  intro n N r m F₀ D A hn hrm hN hA0 hA hF₀ hD0 hD
  exact log_one_add_le_of_matching_and_bar hn hK₀ hrm hN hA0 hA hF₀ hD0 hD

/-- **Pillar 1 Package (`SkeinWidthCountingRematchingPackage`):**
Bundles the matching count, rematching defect, bar-composition count, and Theorem F:7.1
dimension-bound parameters for a sequence `D : ℕ → ℝ` (Leaves 1, 2, 6). -/
structure SkeinWidthCountingRematchingPackage where
  /-- Counting sequence `D(n)` (width-zero subspace dimensions). -/
  D : ℕ → ℝ
  /-- Degree-sum quadratic coefficient `a`. -/
  a : ℕ
  /-- Number of gluing bars `B`. -/
  B : ℕ
  /-- Per-arrow exponent `C₁`. -/
  C₁ : ℕ
  /-- Number of disk matching slots `r(n)` and half-endpoints `m(n)`. -/
  r : ℕ → ℕ
  /-- Half-endpoint count `m(n)`. -/
  m : ℕ → ℕ
  /-- Quadratic width coefficient `M₀` bounding `r n * m n`. -/
  M₀ : ℕ
  /-- Total arrow degree bound `N(n)`. -/
  N : ℕ → ℕ
  /-- Prefactor exponent `K₀`. -/
  K₀ : ℝ
  /-- Residual prefactor `F₀(n)` before multiplying by matching choices. -/
  F₀ : ℕ → ℝ
  /-- Per-arrow multiplicity function `A(n, d)`. -/
  A : ℕ → ℕ → ℝ
  /-- Nonnegativity of `K₀`. -/
  hK₀ : 0 ≤ K₀
  /-- Quadratic bound on total matching width `r n * m n ≤ M₀ * n²`. -/
  hrm : ∀ n, 1 ≤ n → r n * m n ≤ M₀ * n ^ 2
  /-- Quadratic bound on total arrow degree `N n ≤ a * n²`. -/
  hN : ∀ n, 1 ≤ n → N n ≤ a * n ^ 2
  /-- Nonnegativity of per-arrow counts. -/
  hA0 : ∀ n d, 0 ≤ A n d
  /-- Per-arrow polynomial bound `(2 + n) ^ (C₁ * d)`. -/
  hA : ∀ n d, A n d ≤ (2 + n : ℝ) ^ (C₁ * d)
  /-- Nonnegativity of `F₀`. -/
  hF₀0 : ∀ n, 0 ≤ F₀ n
  /-- Exponential bound on `F₀`. -/
  hF₀ : ∀ n, 1 ≤ n → F₀ n ≤ Real.exp (K₀ * n ^ 2)
  /-- Nonnegativity of `D`. -/
  hD0 : ∀ n, 0 ≤ D n
  /-- Master bar-sum domination of `D(n)` with matching-tuple prefactor. -/
  hD : ∀ n, 1 ≤ n → D n ≤ F₀ n * (Nat.card (Fin (r n) → Matching (m n)) : ℝ) *
    ∑ c ∈ barCompositions B (N n), ∏ i, ((c i).2.blocks.map (A n)).prod

namespace SkeinWidthCountingRematchingPackage

/-- The explicit Theorem F:7.1 dimension constant for this package. -/
def dimConst (P : SkeinWidthCountingRematchingPackage) : ℝ :=
  1 + (P.K₀ + P.M₀ * Real.log 4) + 2 * P.a + P.B + P.C₁ * P.a

/-- The explicit dimension constant is strictly positive. -/
theorem dimConst_pos (P : SkeinWidthCountingRematchingPackage) : 0 < P.dimConst := by
  unfold dimConst
  have hlog4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have hK₀ := P.hK₀
  positivity

/-- Theorem F:7.1 dimension estimate extracted from the package. -/
theorem log_one_add_le (P : SkeinWidthCountingRematchingPackage) {n : ℕ} (hn : 1 ≤ n) :
    Real.log (1 + P.D n) ≤ P.dimConst * n ^ 2 * Real.log (2 + n) :=
  log_one_add_le_of_matching_and_bar hn P.hK₀ (P.hrm n hn) (P.hN n hn) (P.hA0 n) (P.hA n)
    (P.hF₀ n hn) (P.hD0 n) (P.hD n hn)

/-- Combined summary of Pillar 1: matching count, rematching bound, bar-composition bound,
and explicit Theorem F:7.1 dimension estimate. -/
theorem summary (P : SkeinWidthCountingRematchingPackage) (n : ℕ) (hn : 1 ≤ n) :
    Nat.card (Matching (P.m n)) ≤ (2 * P.m n).choose (P.m n) ∧
    (∀ a b : Matching (P.m n),
      (Finset.univ.filter fun i => a.σ i ≠ b.σ i).card ≤ 4 * rematchingDefect a b) ∧
    #(barCompositions P.B (P.N n)) ≤ 2 ^ (2 * P.N n + P.B) ∧
    Real.log (1 + P.D n) ≤ P.dimConst * n ^ 2 * Real.log (2 + n) :=
  ⟨natCard_matching_le_choose (P.m n), fun a b => a.card_ne_le b,
    card_barCompositions_le P.B (P.N n), P.log_one_add_le hn⟩

end SkeinWidthCountingRematchingPackage

end BarCompositionsAndDimension

end SkeinWidthCountingRematching

/-!
## Section 2: Packing tensors, copy counts, growth exponents, and connected-sum periodicity
-/

section SkeinWidthPackingAsymptotics

open Finset Filter Real Module ExoticS4.SkeinWidth
open scoped TensorProduct

section SubsetTensorsAndPacking

variable {k ι U : Type*} {V : ι → Type*} [Field k] [AddCommGroup U] [Module k U]
  [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]

/-- Scaling the exterior vacuum `u` scales every subset tensor linearly. -/
theorem subsetTensor_smul_left [DecidableEq ι] (c : k) (u : U) (v w : ∀ i, V i)
    (I : Finset ι) :
    subsetTensor k (c • u) v w I = c • subsetTensor k u v w I := by
  simp [subsetTensor, TensorProduct.smul_tmul']

/-- Every subset tensor is nonzero whenever `u ≠ 0` and each pair `(v i, w i)` is linearly
independent. -/
theorem subsetTensor_ne_zero [Finite ι] [DecidableEq ι] {u : U} (hu : u ≠ 0)
    {v w : ∀ i, V i} (hvw : ∀ i, LinearIndependent k ![v i, w i]) (I : Finset ι) :
    subsetTensor k u v w I ≠ 0 :=
  (linearIndependent_subsetTensor hu hvw).ne_zero I

/-- Distinct subsets produce distinct subset tensors. -/
theorem subsetTensor_injective [Finite ι] [DecidableEq ι] {u : U} (hu : u ≠ 0)
    {v w : ∀ i, V i} (hvw : ∀ i, LinearIndependent k ![v i, w i]) :
    Function.Injective (subsetTensor k u v w) :=
  (linearIndependent_subsetTensor hu hvw).injective

/-- Post-composing the excision map `f` with an injective linear map `g` preserves the subset
tensor dimension bound. -/
theorem card_le_finrank_comp [Finite ι] [DecidableEq ι] {W W' : Type*}
    [AddCommGroup W] [Module k W] [AddCommGroup W'] [Module k W']
    {u : U} (hu : u ≠ 0) {v w : ∀ i, V i} (hvw : ∀ i, LinearIndependent k ![v i, w i])
    (f : U ⊗[k] PiTensorProduct k V →ₗ[k] W) (hf : Function.Injective f)
    (g : W →ₗ[k] W') (hg : Function.Injective g)
    (S : Submodule k W') [FiniteDimensional k S] (𝓘 : Finset (Finset ι))
    (hS : ∀ I ∈ 𝓘, g (f (subsetTensor k u v w I)) ∈ S) :
    𝓘.card ≤ Module.finrank k S :=
  card_le_finrank_of_subsetTensor_mem hu hvw (g.comp f) (hg.comp hf) S 𝓘 hS

/-- Monotonicity of the area-filtered subset count in the area threshold `a`. -/
theorem card_filter_sum_mono_area {α : Type*} [Fintype α] (A : α → ℝ) {a₁ a₂ : ℝ}
    (ha : a₁ ≤ a₂) :
    #{I : Finset α | ∑ i ∈ I, A i ≤ a₁} ≤ #{I : Finset α | ∑ i ∈ I, A i ≤ a₂} := by
  refine Finset.card_le_card fun I hI => ?_
  simp only [mem_filter, mem_univ, true_and] at hI ⊢
  exact hI.trans ha

/-- Antimonotonicity of the area-filtered subset count in the area function `A`. -/
theorem card_filter_sum_anti_areas {α : Type*} [Fintype α] {A₁ A₂ : α → ℝ}
    (hA : ∀ i, A₁ i ≤ A₂ i) (a : ℝ) :
    #{I : Finset α | ∑ i ∈ I, A₂ i ≤ a} ≤ #{I : Finset α | ∑ i ∈ I, A₁ i ≤ a} := by
  refine Finset.card_le_card fun I hI => ?_
  simp only [mem_filter, mem_univ, true_and] at hI ⊢
  exact (Finset.sum_le_sum fun i _ => hA i).trans hI

/-- Reindexing copies along a bijection preserves the area-filtered subset count. -/
theorem card_filter_sum_equiv {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β)
    (A : β → ℝ) (a : ℝ) :
    #{I : Finset α | ∑ i ∈ I, A (e i) ≤ a} = #{J : Finset β | ∑ j ∈ J, A j ≤ a} := by
  refine Finset.card_bij (fun I _ => I.map e.toEmbedding) ?_ ?_ ?_
  · intro I hI
    simp only [mem_filter, mem_univ, true_and] at hI ⊢
    simpa only [Finset.sum_map, Equiv.coe_toEmbedding] using hI
  · intro I₁ _ I₂ _ h
    exact Finset.map_injective e.toEmbedding h
  · intro J hJ
    simp only [mem_filter, mem_univ, true_and] at hJ
    refine ⟨J.map e.symm.toEmbedding, ?_, ?_⟩
    · simp only [mem_filter, mem_univ, true_and, Finset.sum_map, Equiv.coe_toEmbedding,
        Equiv.apply_symm_apply]
      exact hJ
    · ext b
      simp

/-- The area-filtered subset count is always at most `2 ^ card α`. -/
theorem card_filter_sum_le_two_pow {α : Type*} [Fintype α] (A : α → ℝ) (a : ℝ) :
    #{I : Finset α | ∑ i ∈ I, A i ≤ a} ≤ 2 ^ Fintype.card α := by
  calc #{I : Finset α | ∑ i ∈ I, A i ≤ a}
      ≤ (Finset.univ : Finset (Finset α)).card := Finset.card_le_card (Finset.filter_subset _ _)
    _ = 2 ^ Fintype.card α := by rw [Finset.card_univ, Fintype.card_finset]

/-- For `a ≥ 0`, the empty subset is counted, so the packing count is at least `1`. -/
theorem one_le_card_filter_sum {α : Type*} [Fintype α] (A : α → ℝ) {a : ℝ} (ha : 0 ≤ a) :
    1 ≤ #{I : Finset α | ∑ i ∈ I, A i ≤ a} := by
  have h := card_filter_add_one_le_card_filter_sum A ha
  omega

/-- **Cross-leaf copy bound from subset tensors and Theorem F:7.1 (Leaves 1, 4, 5):**
Given an injective excision map sending subset tensors of total area `≤ a` into a finite-
dimensional subspace `S` whose dimension satisfies `D ⌊C' * a⌋₊ ≥ finrank k S`, and given the
Theorem F:7.1 dimension estimate on `D`, the number of copies of area `≤ a` satisfies
`#{i | A i ≤ a} + 1 ≤ exp (C * ⌊C' * a⌋₊ ^ 2 * log (2 + ⌊C' * a⌋₊))`. -/
theorem card_filter_add_one_le_exp_of_subsetTensor [Fintype ι] [DecidableEq ι]
    {W : Type*} [AddCommGroup W] [Module k W] {u : U} (hu : u ≠ 0) {v w : ∀ i, V i}
    (hvw : ∀ i, LinearIndependent k ![v i, w i]) (f : U ⊗[k] PiTensorProduct k V →ₗ[k] W)
    (hf : Function.Injective f) (S : Submodule k W) [FiniteDimensional k S]
    {D : ℕ → ℝ} {C C' : ℝ} (A : ι → ℝ) {a : ℝ} (ha : 0 ≤ a)
    (hS : ∀ I : Finset ι, ∑ i ∈ I, A i ≤ a → f (subsetTensor k u v w I) ∈ S)
    (hfin : (Module.finrank k S : ℝ) ≤ D ⌊C' * a⌋₊) (hD0 : D 0 ≤ 1)
    (hlog : ∀ m : ℕ, 0 < m → Real.log (1 + D m) ≤ C * m ^ 2 * Real.log (2 + m)) :
    (#{i | A i ≤ a} : ℝ) + 1 ≤ Real.exp (C * ⌊C' * a⌋₊ ^ 2 * Real.log (2 + ⌊C' * a⌋₊)) := by
  have hpack : (#{I : Finset ι | ∑ i ∈ I, A i ≤ a} : ℝ) ≤ D ⌊C' * a⌋₊ :=
    le_trans (by exact_mod_cast card_filter_sum_le_finrank hu hvw f hf S A a hS) hfin
  exact card_filter_add_one_le_exp A ha hpack hD0 hlog

/-- **Cross-leaf iterated packing from subset tensors (Leaves 3, 4, 5):**
If at each iteration `k` an injective excision map places all `2 ^ (b ^ k)` subset tensors
into a finite-dimensional subspace `S k` with `finrank ≤ D ⌊C' * (A₀ * (b * L) ^ k)⌋₊`, then
`limsup log log (2 + D m) / log m ≥ log b / log (b * L)`. -/
theorem le_limsup_log_log_div_log_of_subsetTensors {D : ℕ → ℝ} {b : ℕ} {L A₀ C' : ℝ}
    (hb : 1 < b) (hL : 1 < L) (hA₀ : 0 ≤ A₀) (hC' : 0 ≤ C')
    (U_k : ℕ → Type*) [∀ j, AddCommGroup (U_k j)] [∀ j, Module k (U_k j)]
    (V_k : ∀ j, Fin (b ^ j) → Type*) [∀ j i, AddCommGroup (V_k j i)]
    [∀ j i, Module k (V_k j i)]
    (W_k : ℕ → Type*) [∀ j, AddCommGroup (W_k j)] [∀ j, Module k (W_k j)]
    (u : ∀ j, U_k j) (hu : ∀ j, u j ≠ 0)
    (v w : ∀ j (i : Fin (b ^ j)), V_k j i)
    (hvw : ∀ j i, LinearIndependent k ![v j i, w j i])
    (f : ∀ j, U_k j ⊗[k] PiTensorProduct k (V_k j) →ₗ[k] W_k j)
    (hf : ∀ j, Function.Injective (f j))
    (S : ∀ j, Submodule k (W_k j)) [∀ j, FiniteDimensional k (S j)]
    (hS : ∀ j (I : Finset (Fin (b ^ j))), f j (subsetTensor k (u j) (v j) (w j) I) ∈ S j)
    (hfin : ∀ j, (Module.finrank k (S j) : ℝ) ≤ D ⌊C' * (A₀ * (b * L) ^ j)⌋₊) :
    ((Real.log b / Real.log (b * L) : ℝ) : EReal) ≤
      Filter.limsup (fun m : ℕ => ((Real.log (Real.log (2 + D m)) / Real.log m : ℝ) : EReal))
        Filter.atTop := by
  refine le_limsup_log_log_div_log_of_packing hb hL hA₀ hC'
    (A := fun j _ => A₀ * L ^ j) (fun _ _ => le_rfl) fun j => ?_
  have hc : 0 ≤ A₀ * L ^ j := by positivity
  have hcard : #{I : Finset (Fin (b ^ j)) | ∑ _i ∈ I, A₀ * L ^ j ≤ A₀ * (b * L) ^ j} =
      2 ^ (b ^ j) := by
    have key := card_filter_sum_le_card_mul (ι := Fin (b ^ j)) (A := fun _ => A₀ * L ^ j)
      hc (fun _ => le_rfl)
    rw [Fintype.card_fin, Nat.cast_pow, ← mul_assoc, mul_comm ((b : ℝ) ^ j) A₀, mul_assoc,
      ← mul_pow] at key
    exact key
  rw [hcard]
  have hdim : 2 ^ (b ^ j) ≤ Module.finrank k (S j) := by
    simpa only [Fintype.card_fin] using
      two_pow_card_le_finrank (hu j) (hvw j) (f j) (hf j) (S j) (hS j)
  exact le_trans (by exact_mod_cast hdim) (hfin j)

end SubsetTensorsAndPacking

section GrowthExponentAndSandwich

/-- For `b > 1` and `L > 1`, the growth exponent `log b / log (b * L)` is strictly positive. -/
theorem growth_exponent_pos {b L : ℝ} (hb : 1 < b) (hL : 1 < L) :
    0 < Real.log b / Real.log (b * L) :=
  div_pos (Real.log_pos hb) (Real.log_pos (by nlinarith))

/-- For `b > 1` and `L > 1`, the growth exponent `log b / log (b * L)` is strictly less than `1`. -/
theorem growth_exponent_lt_one {b L : ℝ} (hb : 1 < b) (hL : 1 < L) :
    Real.log b / Real.log (b * L) < 1 := by
  have hbL : 0 < Real.log (b * L) := Real.log_pos (by nlinarith)
  rw [div_lt_one hbL]
  exact Real.log_lt_log (by linarith) (by nlinarith)

/-- The growth exponent `log b / log (b * L)` is antitone in the Jacobian bound `L > 1`. -/
theorem growth_exponent_anti_L {b L₁ L₂ : ℝ} (hb : 1 < b) (hL₁ : 1 < L₁) (hL : L₁ ≤ L₂) :
    Real.log b / Real.log (b * L₂) ≤ Real.log b / Real.log (b * L₁) := by
  have hlogb : 0 ≤ Real.log b := (Real.log_pos hb).le
  have hlog1 : 0 < Real.log (b * L₁) := Real.log_pos (by nlinarith)
  exact div_le_div_of_nonneg_left hlogb hlog1
    (Real.log_le_log (by nlinarith) (by nlinarith))

/-- Under iterated packing with `b, L > 1`, the limsup growth exponent is strictly positive. -/
theorem limsup_pos_of_packing {D : ℕ → ℝ} {n : ℕ → ℕ} {b L C : ℝ}
    (hb : 1 < b) (hL : 1 < L) (hn : ∀ k, (n k : ℝ) ≤ C * (b * L) ^ k)
    (hD : ∀ k, (2 : ℝ) ^ (b ^ k) ≤ D (n k)) :
    (0 : EReal) <
      Filter.limsup (fun m : ℕ => ((Real.log (Real.log (2 + D m)) / Real.log m : ℝ) : EReal))
        Filter.atTop :=
  lt_of_lt_of_le (EReal.coe_lt_coe_iff.2 (growth_exponent_pos hb hL))
    (le_limsup_log_log_div_log hb hL hn hD)

/-- Elementary logarithmic bound: `log (2 + m) ≤ m` for every `m ≥ 2`. -/
theorem log_two_add_le_self {m : ℕ} (hm : 2 ≤ m) : Real.log (2 + m) ≤ m := by
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have h1 : Real.log (2 + (m : ℝ)) ≤ (2 + (m : ℝ)) - 1 := Real.log_le_sub_one_of_pos (by linarith)
  have h2 : Real.log (2 + (m : ℝ)) ≤ (m : ℝ) := by
    have hlog4 : Real.log 4 < 2 := by
      rw [Real.log_lt_iff_lt_exp (by norm_num)]
      have he : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp (one_ne_zero)]
      have hexp2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      nlinarith
    rcases eq_or_lt_of_le hm with rfl | hgt
    · norm_num at hlog4 ⊢
      linarith
    · have hm3 : (3 : ℝ) ≤ m := by exact_mod_cast hgt
      have hsub : Real.log ((2 + (m : ℝ)) / 2) ≤ (2 + (m : ℝ)) / 2 - 1 :=
        Real.log_le_sub_one_of_pos (by linarith)
      have hlog2 : Real.log 2 ≤ 1 := by
        rw [Real.log_le_iff_le_exp (by norm_num)]
        linarith [Real.add_one_le_exp (1 : ℝ)]
      have hdiv : Real.log ((2 + (m : ℝ)) / 2) = Real.log (2 + (m : ℝ)) - Real.log 2 :=
        Real.log_div (by linarith) (by norm_num)
      linarith
  exact h2

/-- **Cross-leaf upper limsup bound from Theorem F:7.1 (Leaves 1 & 3):**
If `D m ≥ 0` satisfies the Theorem F:7.1 dimension estimate
`log (1 + D m) ≤ C * m² * log (2 + m)` for all `m ≥ 1` (with `C ≥ 0`), then for every
`ε > 0`, eventually `log log (2 + D m) / log m ≤ 2 + ε`. -/
theorem eventually_log_log_div_log_le_two_add {D : ℕ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hD0 : ∀ m, 0 ≤ D m)
    (hdim : ∀ m : ℕ, 1 ≤ m → Real.log (1 + D m) ≤ C * m ^ 2 * Real.log (2 + m))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ m : ℕ in Filter.atTop, Real.log (Real.log (2 + D m)) / Real.log m ≤ 2 + ε := by
  set K : ℝ := C + 1 with hKdef
  have hKpos : 0 < K := by linarith
  -- Choose threshold so that `log K + log (log (2 + m)) ≤ ε * log m`
  have htend_log : Tendsto (fun m : ℕ => Real.log (m : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  -- `log (log (2 + m)) / log m → 0`, more simply `log (2 + m) ≤ m^(ε/2)` eventually.
  have hpow : Tendsto (fun m : ℕ => (m : ℝ) ^ (ε / 2) / Real.log (2 + (m : ℝ))) atTop atTop := by
    have h1 : Tendsto (fun x : ℝ => Real.log x / x ^ (ε / 2)) atTop (nhds 0) :=
      (isLittleO_log_rpow_atTop (show 0 < ε / 2 by linarith)).tendsto_div_nhds_zero
    have hshift : Tendsto (fun m : ℕ => (2 + (m : ℝ))) atTop atTop :=
      Filter.tendsto_atTop_add_const_left _ 2 tendsto_natCast_atTop_atTop
    have h2 : Tendsto (fun m : ℕ => Real.log (2 + (m : ℝ)) / (2 + (m : ℝ)) ^ (ε / 2))
        atTop (nhds 0) := h1.comp hshift
    have hpos : ∀ᶠ m : ℕ in atTop,
        0 < Real.log (2 + (m : ℝ)) / (2 + (m : ℝ)) ^ (ε / 2) := by
      filter_upwards [eventually_ge_atTop 1] with m hm
      have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
      exact div_pos (Real.log_pos (by linarith)) (Real.rpow_pos_of_pos (by linarith) _)
    have hinv : Tendsto (fun m : ℕ => (2 + (m : ℝ)) ^ (ε / 2) / Real.log (2 + (m : ℝ)))
        atTop atTop := by
      have hinv' := Filter.Tendsto.inv_tendsto_nhdsGT_zero
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ h2 (hpos.mono fun _ h => h))
      refine hinv'.congr fun m => ?_
      simp only [Pi.inv_apply, inv_div]
    -- Compare `(m : ℝ)^(ε/2)` and `(2 + m)^(ε/2)` using `2 + m ≤ 2 * m` for `m ≥ 2`
    have hconst : 0 < (2 : ℝ) ^ (-(ε / 2)) := Real.rpow_pos_of_pos two_pos _
    have hscaled : Tendsto (fun m : ℕ =>
        (2 : ℝ) ^ (-(ε / 2)) * ((2 + (m : ℝ)) ^ (ε / 2) / Real.log (2 + (m : ℝ))))
        atTop atTop := Filter.Tendsto.const_mul_atTop hconst hinv
    refine tendsto_atTop_mono' atTop ?_ hscaled
    filter_upwards [eventually_ge_atTop 2] with m hm
    have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
    have hlogp : 0 < Real.log (2 + (m : ℝ)) := Real.log_pos (by linarith)
    have hle : (2 + (m : ℝ)) ^ (ε / 2) ≤ (2 * (m : ℝ)) ^ (ε / 2) :=
      Real.rpow_le_rpow (by linarith) (by linarith) (by linarith)
    rw [Real.mul_rpow (by norm_num) (by linarith)] at hle
    have hmul : (2 : ℝ) ^ (-(ε / 2)) * (2 + (m : ℝ)) ^ (ε / 2) ≤ (m : ℝ) ^ (ε / 2) := by
      calc (2 : ℝ) ^ (-(ε / 2)) * (2 + (m : ℝ)) ^ (ε / 2)
          ≤ (2 : ℝ) ^ (-(ε / 2)) * ((2 : ℝ) ^ (ε / 2) * (m : ℝ) ^ (ε / 2)) :=
            mul_le_mul_of_nonneg_left hle hconst.le
        _ = ((2 : ℝ) ^ (-(ε / 2)) * (2 : ℝ) ^ (ε / 2)) * (m : ℝ) ^ (ε / 2) := by ring
        _ = (m : ℝ) ^ (ε / 2) := by
            rw [← Real.rpow_add two_pos, neg_add_cancel, Real.rpow_zero, one_mul]
    rw [mul_div_assoc']
    exact div_le_div_of_nonneg_right hmul hlogp.le
  filter_upwards [eventually_ge_atTop 2, htend_log.eventually_ge_atTop (2 * Real.log K / ε),
    hpow.eventually_ge_atTop 1] with m hm hlogm hratio
  have hm1 : 1 ≤ m := by omega
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hlogm_pos : 0 < Real.log (m : ℝ) := Real.log_pos (by linarith)
  have hlog2m_pos : 0 < Real.log (2 + (m : ℝ)) := Real.log_pos (by linarith)
  have h1pD : 0 < 1 + D m := by linarith [hD0 m]
  have h2pD : 0 < 2 + D m := by linarith [hD0 m]
  have hlog2D_pos : 0 < Real.log (2 + D m) := Real.log_pos (by linarith [hD0 m])
  have hlog2D_le : Real.log (2 + D m) ≤ K * (m : ℝ) ^ 2 * Real.log (2 + (m : ℝ)) := by
    have hstep1 : Real.log (2 + D m) ≤ Real.log 2 + Real.log (1 + D m) := by
      rw [← Real.log_mul (by norm_num) h1pD.ne']
      exact Real.log_le_log h2pD (by linarith [hD0 m])
    have hstep2 : Real.log 2 ≤ (m : ℝ) ^ 2 * Real.log (2 + (m : ℝ)) := by
      have h1 : Real.log 2 ≤ Real.log (2 + (m : ℝ)) :=
        Real.log_le_log (by norm_num) (by linarith)
      have hm2 : (1 : ℝ) ≤ (m : ℝ) ^ 2 := by nlinarith
      nlinarith
    have hstep3 := hdim m hm1
    rw [hKdef]
    nlinarith
  have hloglog : Real.log (Real.log (2 + D m)) ≤
      Real.log K + 2 * Real.log (m : ℝ) + Real.log (Real.log (2 + (m : ℝ))) := by
    have hprod_pos : 0 < K * (m : ℝ) ^ 2 * Real.log (2 + (m : ℝ)) := by positivity
    calc Real.log (Real.log (2 + D m))
        ≤ Real.log (K * (m : ℝ) ^ 2 * Real.log (2 + (m : ℝ))) :=
          Real.log_le_log hlog2D_pos hlog2D_le
      _ = Real.log K + 2 * Real.log (m : ℝ) + Real.log (Real.log (2 + (m : ℝ))) := by
          rw [Real.log_mul (by positivity) hlog2m_pos.ne',
            Real.log_mul hKpos.ne' (by positivity), Real.log_pow]
          push_cast
          ring
  have hterm1 : Real.log K ≤ (ε / 2) * Real.log (m : ℝ) := by
    have hmul : 2 * Real.log K ≤ Real.log (m : ℝ) * ε := (div_le_iff₀ hε).1 hlogm
    linarith
  have hterm2 : Real.log (Real.log (2 + (m : ℝ))) ≤ (ε / 2) * Real.log (m : ℝ) := by
    have hle : Real.log (2 + (m : ℝ)) ≤ (m : ℝ) ^ (ε / 2) := by
      have := (one_le_div hlog2m_pos).1 hratio
      exact this
    calc Real.log (Real.log (2 + (m : ℝ)))
        ≤ Real.log ((m : ℝ) ^ (ε / 2)) := Real.log_le_log hlog2m_pos hle
      _ = (ε / 2) * Real.log (m : ℝ) := by
          rw [Real.log_rpow (by linarith)]
  rw [div_le_iff₀ hlogm_pos]
  linarith

/-- **Cross-leaf upper limsup bound (Leaves 1 & 3):**
Under the Theorem F:7.1 dimension estimate `log (1 + D m) ≤ C * m² * log (2 + m)`, the
`EReal` limsup of `log log (2 + D m) / log m` is at most `2`. -/
theorem limsup_log_log_div_log_le_two {D : ℕ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hD0 : ∀ m, 0 ≤ D m)
    (hdim : ∀ m : ℕ, 1 ≤ m → Real.log (1 + D m) ≤ C * m ^ 2 * Real.log (2 + m)) :
    Filter.limsup (fun m : ℕ => ((Real.log (Real.log (2 + D m)) / Real.log m : ℝ) : EReal))
        Filter.atTop ≤ (2 : EReal) := by
  by_contra h
  push Not at h
  obtain ⟨θ, h2θ, hθlim⟩ := EReal.lt_iff_exists_real_btwn.1 h
  have h2θ' : (2 : ℝ) < θ := EReal.coe_lt_coe_iff.1 h2θ
  have hev := eventually_log_log_div_log_le_two_add hC hD0 hdim (ε := θ - 2) (by linarith)
  have hle : Filter.limsup
      (fun m : ℕ => ((Real.log (Real.log (2 + D m)) / Real.log m : ℝ) : EReal)) Filter.atTop ≤
      (θ : EReal) := by
    refine Filter.limsup_le_of_le (by isBoundedDefault) ?_
    refine hev.mono fun m hm => EReal.coe_le_coe_iff.2 ?_
    linarith
  exact hθlim.not_ge hle

/-- **Two-sided growth-exponent sandwich (Leaves 1, 3, 4):**
Combining iterated packing from below (`PackingCount` + `PackingAsymptotics`) with the
Theorem F:7.1 dimension estimate from above (`DimensionCount`) traps the limsup growth
exponent cleanly in `[log b / log (b * L), 2]`. -/
theorem limsup_log_log_div_log_sandwich {D : ℕ → ℝ} {b : ℕ} {L A₀ C' C : ℝ}
    (hb : 1 < b) (hL : 1 < L) (hA₀ : 0 ≤ A₀) (hC' : 0 ≤ C') (hC : 0 ≤ C)
    (hD0 : ∀ m, 0 ≤ D m)
    (hdim : ∀ m : ℕ, 1 ≤ m → Real.log (1 + D m) ≤ C * m ^ 2 * Real.log (2 + m))
    (A : ∀ k : ℕ, Fin (b ^ k) → ℝ) (hA : ∀ k i, A k i ≤ A₀ * L ^ k)
    (hpack : ∀ k : ℕ, (#{I : Finset (Fin (b ^ k)) | ∑ i ∈ I, A k i ≤ A₀ * (b * L) ^ k} : ℝ) ≤
      D ⌊C' * (A₀ * (b * L) ^ k)⌋₊) :
    ((Real.log b / Real.log (b * L) : ℝ) : EReal) ≤
      Filter.limsup (fun m : ℕ => ((Real.log (Real.log (2 + D m)) / Real.log m : ℝ) : EReal))
        Filter.atTop ∧
    Filter.limsup (fun m : ℕ => ((Real.log (Real.log (2 + D m)) / Real.log m : ℝ) : EReal))
        Filter.atTop ≤ (2 : EReal) :=
  ⟨le_limsup_log_log_div_log_of_packing hb hL hA₀ hC' A hA hpack,
    limsup_log_log_div_log_le_two hC hD0 hdim⟩

end GrowthExponentAndSandwich

section ConnectedSumPeriodicity

variable {M : Type*} [AddMonoid M]

/-- From a periodicity relation `p • x = (p + d) • x`, any two indices `m₁, m₂ ≥ p` congruent
modulo `d` give equal multiples `m₁ • x = m₂ • x`. -/
theorem nsmul_eq_of_modEq {x : M} {p d m₁ m₂ : ℕ} (h : p • x = (p + d) • x)
    (hm₁ : p ≤ m₁) (hm₂ : p ≤ m₂) (hmod : m₁ ≡ m₂ [MOD d]) :
    m₁ • x = m₂ • x := by
  rcases le_total m₁ m₂ with hle | hle
  · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hle
    have hdvd : d ∣ k := by
      obtain ⟨q, hq⟩ := (Nat.modEq_iff_dvd' hle).1 hmod
      exact ⟨q, by omega⟩
    obtain ⟨j, rfl⟩ := hdvd
    rw [hk, mul_comm]
    exact nsmul_eq_add_mul_nsmul h hm₁ j
  · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hle
    have hdvd : d ∣ k := by
      obtain ⟨q, hq⟩ := (Nat.modEq_iff_dvd' hle).1 hmod.symm
      exact ⟨q, by omega⟩
    obtain ⟨j, rfl⟩ := hdvd
    rw [hk, mul_comm]
    exact (nsmul_eq_add_mul_nsmul h hm₂ j).symm

/-- If two distinct positive powers `i • x = j • x` (`0 < i < j`) coincide in an additive
monoid, then there is a positive multiple `m • x` that is additively idempotent. -/
theorem exists_idempotent_nsmul_of_eq {x : M} {i j : ℕ} (hi : 0 < i) (hij : i < j)
    (heq : i • x = j • x) :
    ∃ m : ℕ, 0 < m ∧ m • x + m • x = m • x := by
  have h : i • x = (i + (j - i)) • x := by rwa [Nat.add_sub_cancel' hij.le]
  refine ⟨i * (j - i), Nat.mul_pos hi (by omega), ?_⟩
  have h2 := nsmul_eq_two_mul_nsmul h (Nat.le_mul_of_pos_right i (by omega))
    (Dvd.intro_left i rfl)
  rw [two_mul, add_nsmul] at h2
  exact h2.symm

/-- **Cross-leaf connected-sum injectivity from packing asymptotics (Leaf 3 Growth +
Periodicity):**
Suppose every element `y : M` carries a width counting sequence `D y : ℕ → ℝ` whose limsup
growth exponent vanishes for every positive power `m • x`, while any additively idempotent
element `y + y = y` admits iterated doubling (`b = 2`, `L > 1`), and no positive power is `0`.
Then all connected-sum powers `m • x` (`m : ℕ`) are pairwise distinct. -/
theorem nsmul_injective_of_limsup_nonpos {x : M} (D : M → ℕ → ℝ)
    (hvanish : ∀ m : ℕ, 0 < m →
      Filter.limsup (fun r : ℕ => ((Real.log (Real.log (2 + D (m • x) r)) /
        Real.log r : ℝ) : EReal)) Filter.atTop ≤ 0)
    (hpack_idem : ∀ y : M, y + y = y →
      ∃ (n : ℕ → ℕ) (L C : ℝ), 1 < L ∧
        (∀ k, (n k : ℝ) ≤ C * (2 * L) ^ k) ∧
        (∀ k, (2 : ℝ) ^ ((2 : ℝ) ^ k) ≤ D y (n k)))
    (hzero : ∀ m : ℕ, 0 < m → m • x ≠ 0) :
    Function.Injective fun m : ℕ => m • x := by
  refine nsmul_injective_of_add_self_ne
    (P := fun y => Filter.limsup (fun r : ℕ =>
      ((Real.log (Real.log (2 + D y r)) / Real.log r : ℝ) : EReal)) Filter.atTop ≤ 0)
    hvanish ?_ hzero
  intro y hy hidem
  obtain ⟨n, L, C, hL, hn, hD⟩ := hpack_idem y hidem
  have hpos := limsup_pos_of_packing (b := 2) (by norm_num) hL hn hD
  exact not_lt_of_ge hy hpos

/-- Transport of connected-sum power injectivity along any additive monoid homomorphism. -/
theorem nsmul_injective_of_map {N : Type*} [AddMonoid N] (φ : M →+ N) {x : M}
    (hinj : Function.Injective fun m : ℕ => m • φ x) :
    Function.Injective fun m : ℕ => m • x := by
  intro i j hij
  apply hinj
  change i • φ x = j • φ x
  rw [← map_nsmul, ← map_nsmul]
  exact congrArg φ hij

/-- **Pillar 2 Package (`SkeinWidthPackingAsymptoticsPackage`):**
Bundles the subset-tensor packing bound, exponential copy count, iterated packing growth
exponent, two-sided limsup sandwich, and additive-monoid connected-sum power distinctness
(Leaves 1, 3, 4, 5). -/
structure SkeinWidthPackingAsymptoticsPackage where
  /-- Width counting sequence `D : ℕ → ℝ`. -/
  D : ℕ → ℝ
  /-- Theorem F:7.1 dimension constant `C`. -/
  C : ℝ
  /-- Area-to-width conversion constant `C'`. -/
  C' : ℝ
  /-- Branching multiplicity `b > 1`. -/
  b : ℕ
  /-- Jacobian factor `L > 1`. -/
  L : ℝ
  /-- Base surface area `A₀ ≥ 0`. -/
  A₀ : ℝ
  /-- Connected-sum monoid `M`. -/
  M : Type
  /-- Additive monoid structure on `M`. -/
  [addMonoidM : AddMonoid M]
  /-- Generator `x : M` (e.g. a manifold whose connected-sum powers are tested). -/
  x : M
  /-- Width sequence associated to each element of `M`. -/
  DM : M → ℕ → ℝ
  /-- Hypotheses on parameters and dimension bounds. -/
  hb : 1 < b
  hL : 1 < L
  hA₀ : 0 ≤ A₀
  hC' : 0 ≤ C'
  hC : 0 ≤ C
  hD0 : ∀ m, 0 ≤ D m
  hDzero : D 0 ≤ 1
  hdim : ∀ m : ℕ, 1 ≤ m → Real.log (1 + D m) ≤ C * m ^ 2 * Real.log (2 + m)
  /-- Iterated copy areas. -/
  areas : ∀ k : ℕ, Fin (b ^ k) → ℝ
  hareas : ∀ k i, areas k i ≤ A₀ * L ^ k
  hpack : ∀ k : ℕ,
    (#{I : Finset (Fin (b ^ k)) | ∑ i ∈ I, areas k i ≤ A₀ * (b * L) ^ k} : ℝ) ≤
      D ⌊C' * (A₀ * (b * L) ^ k)⌋₊
  /-- Vanishing limsup on positive powers of `x`, packing on idempotents, and non-triviality. -/
  hvanish : ∀ m : ℕ, 0 < m →
    Filter.limsup (fun r : ℕ => ((Real.log (Real.log (2 + DM (m • x) r)) /
      Real.log r : ℝ) : EReal)) Filter.atTop ≤ 0
  hpack_idem : ∀ y : M, y + y = y →
    ∃ (n : ℕ → ℕ) (L' C'' : ℝ), 1 < L' ∧
      (∀ k, (n k : ℝ) ≤ C'' * (2 * L') ^ k) ∧
      (∀ k, (2 : ℝ) ^ ((2 : ℝ) ^ k) ≤ DM y (n k))
  hzero : ∀ m : ℕ, 0 < m → m • x ≠ 0

attribute [instance] SkeinWidthPackingAsymptoticsPackage.addMonoidM

namespace SkeinWidthPackingAsymptoticsPackage

/-- The two-sided growth-exponent sandwich for `P.D`. -/
theorem limsup_sandwich (P : SkeinWidthPackingAsymptoticsPackage) :
    ((Real.log P.b / Real.log (P.b * P.L) : ℝ) : EReal) ≤
      Filter.limsup (fun m : ℕ => ((Real.log (Real.log (2 + P.D m)) / Real.log m : ℝ) : EReal))
        Filter.atTop ∧
    Filter.limsup (fun m : ℕ => ((Real.log (Real.log (2 + P.D m)) / Real.log m : ℝ) : EReal))
        Filter.atTop ≤ (2 : EReal) :=
  limsup_log_log_div_log_sandwich P.hb P.hL P.hA₀ P.hC' P.hC P.hD0 P.hdim P.areas P.hareas
    P.hpack

/-- Exponential copy-count bound at every iteration level `k`. -/
theorem copy_count_bound (P : SkeinWidthPackingAsymptoticsPackage) (k : ℕ) :
    (#{i : Fin (P.b ^ k) | P.areas k i ≤ P.A₀ * (P.b * P.L) ^ k} : ℝ) + 1 ≤
      Real.exp (P.C * ⌊P.C' * (P.A₀ * (P.b * P.L) ^ k)⌋₊ ^ 2 *
        Real.log (2 + ⌊P.C' * (P.A₀ * (P.b * P.L) ^ k)⌋₊)) := by
  have hbL : 0 ≤ P.A₀ * (P.b * P.L) ^ k := by
    have hb0 : (0 : ℝ) ≤ P.b := by exact_mod_cast (Nat.zero_le P.b)
    have hL0 : 0 ≤ P.L := by linarith [P.hL]
    have hA0 := P.hA₀
    positivity
  exact card_filter_add_one_le_exp (P.areas k) hbL (P.hpack k) P.hDzero
    fun m hm => P.hdim m hm

/-- All connected-sum powers `m • P.x` are pairwise distinct. -/
theorem powers_injective (P : SkeinWidthPackingAsymptoticsPackage) :
    Function.Injective fun m : ℕ => m • P.x :=
  nsmul_injective_of_limsup_nonpos P.DM P.hvanish P.hpack_idem P.hzero

/-- Combined summary of Pillar 2: two-sided growth-exponent sandwich, exponential copy-count
bound, and connected-sum power distinctness. -/
theorem summary (P : SkeinWidthPackingAsymptoticsPackage) (k : ℕ) :
    ((Real.log P.b / Real.log (P.b * P.L) : ℝ) : EReal) ≤
      Filter.limsup (fun m : ℕ => ((Real.log (Real.log (2 + P.D m)) / Real.log m : ℝ) : EReal))
        Filter.atTop ∧
    Filter.limsup (fun m : ℕ => ((Real.log (Real.log (2 + P.D m)) / Real.log m : ℝ) : EReal))
        Filter.atTop ≤ (2 : EReal) ∧
    (#{i : Fin (P.b ^ k) | P.areas k i ≤ P.A₀ * (P.b * P.L) ^ k} : ℝ) + 1 ≤
      Real.exp (P.C * ⌊P.C' * (P.A₀ * (P.b * P.L) ^ k)⌋₊ ^ 2 *
        Real.log (2 + ⌊P.C' * (P.A₀ * (P.b * P.L) ^ k)⌋₊)) ∧
    Function.Injective (fun m : ℕ => m • P.x) :=
  ⟨P.limsup_sandwich.1, P.limsup_sandwich.2, P.copy_count_bound k, P.powers_injective⟩

end SkeinWidthPackingAsymptoticsPackage

end ConnectedSumPeriodicity

end SkeinWidthPackingAsymptotics

/-!
## Section 3: Graded transfer, annular comparison, cocenter bounds, and radial vacuum charts
-/

section AnnularCocenterRadial

open CategoryTheory ExoticS4 ExoticS4.GComplex ExoticS4.Annular TauCeti

section GradedTransferCalculus

variable {k : Type} [Field k]

/-- Evaluation formula for `GComplex.Hom.QuasiIso.hdegEquiv`. -/
theorem hdegEquiv_val {A B : GComplex k} {φ : GComplex.Hom A B} (hφ : φ.QuasiIso)
    (h q : ℤ) (x : ↥(A.Hdeg h q)) :
    (hφ.hdegEquiv h q x).val = φ.mapH x.val := rfl

/-- `hdegEquiv` of the identity chain map is the identity linear equivalence. -/
theorem hdegEquiv_id (A : GComplex k) (h q : ℤ) :
    (show (GComplex.Hom.id A).QuasiIso from
      ⟨fun _ _ hEq => by simpa only [GComplex.Hom.mapH_id] using hEq,
        fun y => ⟨y, by simp only [GComplex.Hom.mapH_id]⟩⟩).hdegEquiv h q =
      LinearEquiv.refl k ↥(A.Hdeg h q) := by
  ext x
  change (GComplex.Hom.id A).mapH x.val = x.val
  rw [GComplex.Hom.mapH_id]

/-- Functoriality of `hdegEquiv` under composition of quasi-isomorphisms. -/
theorem hdegEquiv_comp {A B D : GComplex k} {φ : GComplex.Hom A B} {ψ : GComplex.Hom B D}
    (hφ : φ.QuasiIso) (hψ : ψ.QuasiIso) (h q : ℤ) :
    (GComplex.Hom.quasiIso_comp hφ hψ).hdegEquiv h q =
      (hφ.hdegEquiv h q).trans (hψ.hdegEquiv h q) := by
  ext x
  change (ψ.comp φ).mapH x.val = ψ.mapH (φ.mapH x.val)
  exact GComplex.Hom.mapH_comp ψ φ x.val

/-- A quasi-isomorphism preserves `finrank` on every bidegree `H^{h, q}`. -/
theorem hdegEquiv_finrank_eq {A B : GComplex k} {φ : GComplex.Hom A B} (hφ : φ.QuasiIso)
    (h q : ℤ) :
    Module.finrank k ↥(A.Hdeg h q) = Module.finrank k ↥(B.Hdeg h q) :=
  (hφ.hdegEquiv h q).finrank_eq

/-- A quasi-isomorphism preserves finite-dimensionality on every bidegree `H^{h, q}`. -/
theorem hdegEquiv_finite_iff {A B : GComplex k} {φ : GComplex.Hom A B} (hφ : φ.QuasiIso)
    (h q : ℤ) :
    Module.Finite k ↥(A.Hdeg h q) ↔ Module.Finite k ↥(B.Hdeg h q) :=
  ⟨fun _ => Module.Finite.equiv (hφ.hdegEquiv h q),
    fun _ => Module.Finite.equiv (hφ.hdegEquiv h q).symm⟩

/-- Direct transfer of `CohGE` along a single quasi-isomorphism. -/
theorem quasiIso_cohGE_iff {A B : GComplex k} {φ : GComplex.Hom A B} (hφ : φ.QuasiIso)
    (n : ℤ) : A.CohGE n ↔ B.CohGE n := by
  simp only [GComplex.cohGE_iff, hφ.Hdeg_eq_bot_iff]

/-- Direct transfer of `CohHLE` along a single quasi-isomorphism. -/
theorem quasiIso_cohHLE_iff {A B : GComplex k} {φ : GComplex.Hom A B} (hφ : φ.QuasiIso)
    (n : ℤ) : A.CohHLE n ↔ B.CohHLE n := by
  simp only [GComplex.cohHLE_iff, hφ.Hdeg_eq_bot_iff]

/-- `QuasiIsomorphic` preserves finite-dimensionality in every bidegree `H^{h, q}`. -/
theorem quasiIsomorphic_finite_Hdeg_iff {A B : GComplex k} (hAB : A.QuasiIsomorphic B)
    (h q : ℤ) :
    Module.Finite k ↥(A.Hdeg h q) ↔ Module.Finite k ↥(B.Hdeg h q) := by
  obtain ⟨Z, f, g, hf, hg⟩ := hAB
  exact (hdegEquiv_finite_iff hf h q).symm.trans (hdegEquiv_finite_iff hg h q)

/-- `QuasiIsomorphic` preserves `Subsingleton` in every bidegree `H^{h, q}`. -/
theorem quasiIsomorphic_subsingleton_Hdeg_iff {A B : GComplex k} (hAB : A.QuasiIsomorphic B)
    (h q : ℤ) :
    Subsingleton ↥(A.Hdeg h q) ↔ Subsingleton ↥(B.Hdeg h q) := by
  rw [Submodule.subsingleton_iff_eq_bot, Submodule.subsingleton_iff_eq_bot]
  exact hAB.Hdeg_eq_bot_iff h q

/-- Every chain isomorphism `GComplex.ChainIso A B` induces a quasi-isomorphism on `hom`. -/
theorem chainIso_hom_quasiIso {A B : GComplex k} (e : GComplex.ChainIso A B) :
    e.hom.QuasiIso :=
  e.hom.quasiIso_of_bijective ⟨e.left_inv.injective, e.right_inv.surjective⟩

/-- Every chain isomorphism `GComplex.ChainIso A B` induces a quasi-isomorphism on `inv`. -/
theorem chainIso_inv_quasiIso {A B : GComplex k} (e : GComplex.ChainIso A B) :
    e.inv.QuasiIso :=
  e.inv.quasiIso_of_bijective ⟨e.right_inv.injective, e.left_inv.surjective⟩

/-- The canonical bidegree linear equivalence induced by a `GComplex.ChainIso`. -/
def chainIsoHdegEquiv {A B : GComplex k} (e : GComplex.ChainIso A B) (h q : ℤ) :
    ↥(A.Hdeg h q) ≃ₗ[k] ↥(B.Hdeg h q) :=
  (chainIso_hom_quasiIso e).hdegEquiv h q

/-- Inverting `chainIsoHdegEquiv` gives the bidegree equivalence of `e.inv`. -/
theorem chainIsoHdegEquiv_symm {A B : GComplex k} (e : GComplex.ChainIso A B) (h q : ℤ) :
    (chainIsoHdegEquiv e h q).symm = (chainIso_inv_quasiIso e).hdegEquiv h q := by
  ext y
  apply (chainIso_hom_quasiIso e).1
  change e.hom.mapH ((chainIsoHdegEquiv e h q).symm y).val =
    e.hom.mapH (e.inv.mapH y.val)
  have h1 : e.hom.mapH ((chainIsoHdegEquiv e h q).symm y).val = y.val :=
    congrArg Subtype.val ((chainIsoHdegEquiv e h q).apply_symm_apply y)
  have h2 : e.hom.mapH (e.inv.mapH y.val) = y.val := by
    rw [← GComplex.Hom.mapH_comp]
    have hcomp : e.hom.comp e.inv = GComplex.Hom.id B := by
      cases e with
      | mk hom inv left_inv right_inv =>
        ext x
        exact right_inv x
    rw [hcomp, GComplex.Hom.mapH_id]
  exact h1.trans h2.symm

/-- If `B.H` is subsingleton and `φ : A → B` is a quasi-isomorphism, then every bidegree
`A.Hdeg h q` vanishes. -/
theorem hdeg_eq_bot_of_quasiIso_subsingleton {A B : GComplex k} {φ : GComplex.Hom A B}
    (hφ : φ.QuasiIso) (hB : Subsingleton B.H) (h q : ℤ) :
    A.Hdeg h q = ⊥ := by
  have hBot : B.Hdeg h q = ⊥ :=
    Submodule.subsingleton_iff_eq_bot.1 (inferInstance : Subsingleton ↥(B.Hdeg h q))
  exact (hφ.Hdeg_eq_bot_iff h q).2 hBot

end GradedTransferCalculus

section AnnularComparisonAndMatchingRank

variable {k : Type} [Field k]

/-- The empty core list has winding zero. -/
theorem coreWinding_nil : coreWinding [] = 0 := by
  simp [coreWinding]

/-- Cons formula for `coreWinding`. -/
theorem coreWinding_cons (b : Bool) (P : List Bool) :
    coreWinding (b :: P) = (if b then 1 else -1) + coreWinding P := by
  simp [coreWinding]

/-- `coreWinding` is additive under list concatenation. -/
theorem coreWinding_append (P Q : List Bool) :
    coreWinding (P ++ Q) = coreWinding P + coreWinding Q := by
  simp [coreWinding]

/-- Reversing the list of cores preserves `coreWinding`. -/
theorem coreWinding_reverse (P : List Bool) :
    coreWinding P.reverse = coreWinding P := by
  simp [coreWinding, List.map_reverse, List.sum_reverse]

/-- Flipping every core orientation negates `coreWinding`. -/
theorem coreWinding_map_not (P : List Bool) :
    coreWinding (P.map (!·)) = -coreWinding P := by
  induction P with
  | nil => simp [coreWinding]
  | cons b P ih =>
    cases b <;> simp [coreWinding_cons, ih] <;> ring

/-- Parity invariant: `coreWinding P + P.length` is always even. -/
theorem even_coreWinding_add_length (P : List Bool) :
    Even (coreWinding P + (P.length : ℤ)) := by
  induction P with
  | nil => exact ⟨0, by simp [coreWinding]⟩
  | cons b P ih =>
    obtain ⟨r, hr⟩ := ih
    cases b
    · refine ⟨r, ?_⟩
      simp only [coreWinding_cons, List.length_cons, Nat.cast_add, Nat.cast_one, Bool.false_eq_true,
        ↓reduceIte]
      omega
    · refine ⟨r + 1, ?_⟩
      simp only [coreWinding_cons, List.length_cons, Nat.cast_add, Nat.cast_one, ↓reduceIte]
      omega

/-- Compatible signed windings always have even total foot count `P.length + Q.length`. -/
theorem even_length_add_of_coreWinding_eq {P Q : List Bool}
    (hw : coreWinding P = coreWinding Q) :
    Even (P.length + Q.length) := by
  obtain ⟨r₁, hr₁⟩ := even_coreWinding_add_length P
  obtain ⟨r₂, hr₂⟩ := even_coreWinding_add_length Q
  have hsum : (P.length + Q.length : ℤ) = 2 * (r₁ + r₂ - coreWinding P) := by omega
  have hmod : (P.length + Q.length) % 2 = 0 := by omega
  exact Nat.even_iff.2 hmod

/-- Any pair `(P, Q)` with equal `coreWinding` canonically defines a `SignedCutIndex P Q`. -/
def signedCutIndexOfWindingEq {P Q : List Bool} (hw : coreWinding P = coreWinding Q) :
    SignedCutIndex P Q where
  pairs := (P.length + Q.length) / 2
  length_eq := by
    obtain ⟨m, hm⟩ := even_length_add_of_coreWinding_eq hw
    omega
  winding_eq := hw

/-- **Cross-leaf bidegree equivalence for `AnnularComparison` (Leaves 8 & 11):**
Gluing along a meridional cut yields an explicit `k`-linear equivalence on every bidegree
`H^{h, q}` between the diagonal Hochschild trace complex and the annular Hom complex. -/
def annularComparisonHdegEquiv {T : Gl2DiskTheory k} {A : AnnularTheory k}
    (C : AnnularComparison T A) (P Q : List Bool) (m : ℕ)
    (hm : P.length + Q.length = 2 * m) (hw : coreWinding P = coreWinding Q) (h q : ℤ) :
    ↥((Strict.Trace.complex (Strict.Bimodule.diagonal (T.disk m))).Hdeg h q) ≃ₗ[k]
      ↥((A.Ann.Hom (A.core P) (A.core Q)).Hdeg h q) :=
  (C.glue_quasiIso P Q m hm hw).hdegEquiv h q

/-- `AnnularComparison` transfers `CohGE` between the diagonal Hochschild trace complex and
the annular Hom complex. -/
theorem annularComparison_cohGE_iff {T : Gl2DiskTheory k} {A : AnnularTheory k}
    (C : AnnularComparison T A) (P Q : List Bool) (m : ℕ)
    (hm : P.length + Q.length = 2 * m) (hw : coreWinding P = coreWinding Q) (n : ℤ) :
    (Strict.Trace.complex (Strict.Bimodule.diagonal (T.disk m))).CohGE n ↔
      (A.Ann.Hom (A.core P) (A.core Q)).CohGE n :=
  quasiIso_cohGE_iff (C.glue_quasiIso P Q m hm hw) n

/-- `AnnularComparison` transfers `CohHLE` between the diagonal Hochschild trace complex and
the annular Hom complex. -/
theorem annularComparison_cohHLE_iff {T : Gl2DiskTheory k} {A : AnnularTheory k}
    (C : AnnularComparison T A) (P Q : List Bool) (m : ℕ)
    (hm : P.length + Q.length = 2 * m) (hw : coreWinding P = coreWinding Q) (n : ℤ) :
    (Strict.Trace.complex (Strict.Bimodule.diagonal (T.disk m))).CohHLE n ↔
      (A.Ann.Hom (A.core P) (A.core Q)).CohHLE n :=
  quasiIso_cohHLE_iff (C.glue_quasiIso P Q m hm hw) n

/-- Incompatible core windings vanish in every bidegree `H^{h, q}`. -/
theorem annularComparison_incompatible_Hdeg {T : Gl2DiskTheory k} {A : AnnularTheory k}
    (C : AnnularComparison T A) {P Q : List Bool} (hw : coreWinding P ≠ coreWinding Q)
    (h q : ℤ) :
    (A.Ann.Hom (A.core P) (A.core Q)).Hdeg h q = ⊥ := by
  have : Subsingleton (A.Ann.Hom (A.core P) (A.core Q)).H := C.incompatible P Q hw
  exact Submodule.subsingleton_iff_eq_bot.1 inferInstance

/-- Cohomological trace identity for `AnnularComparison.closure`: for closed degree-zero
arrows `f : a → b` and `g : b → a`, closing `g ∘ f` and `f ∘ g` give the exact same class
in `(A.Ann.Hom (A.core P) (A.core Q)).H`. -/
theorem annularComparison_closure_trace_cls {T : Gl2DiskTheory k} {A : AnnularTheory k}
    (C : AnnularComparison T A) (P Q : List Bool) (m : ℕ)
    (hm : P.length + Q.length = 2 * m) (hw : coreWinding P = coreWinding Q)
    (a b : (T.disk m).Obj) (q q' : ℤ)
    (f : ((T.disk m).Hom a b).V) (g : ((T.disk m).Hom b a).V)
    (hf : f ∈ ((T.disk m).Hom a b).deg 0 q) (hg : g ∈ ((T.disk m).Hom b a).deg 0 q')
    (hdf : ((T.disk m).Hom a b).d f = 0) (hdg : ((T.disk m).Hom b a).d g = 0)
    (hgf : ((T.disk m).Hom a a).d (((T.disk m).comp a b a).f (g ⊗ₜ[k] f)) = 0)
    (hfg : ((T.disk m).Hom b b).d (((T.disk m).comp b a b).f (f ⊗ₜ[k] g)) = 0) :
    (C.closure P Q m hm hw a).mapH (((T.disk m).Hom a a).cls _ hgf) =
      (C.closure P Q m hm hw b).mapH (((T.disk m).Hom b b).cls _ hfg) := by
  obtain ⟨z, hz⟩ := C.closure_trace P Q m hm hw a b q q' f g hf hg hdf hdg
  rw [GComplex.Hom.mapH_cls, GComplex.Hom.mapH_cls]
  have hsub : (A.Ann.Hom (A.core P) (A.core Q)).cls
      ((C.closure P Q m hm hw a).f (((T.disk m).comp a b a).f (g ⊗ₜ[k] f)))
      (by rw [← (C.closure P Q m hm hw a).comm_apply, hgf, map_zero]) -
      (A.Ann.Hom (A.core P) (A.core Q)).cls
      ((C.closure P Q m hm hw b).f (((T.disk m).comp b a b).f (f ⊗ₜ[k] g)))
      (by rw [← (C.closure P Q m hm hw b).comm_apply, hfg, map_zero]) = 0 := by
    change (A.Ann.Hom (A.core P) (A.core Q)).cls
      ((C.closure P Q m hm hw a).f (((T.disk m).comp a b a).f (g ⊗ₜ[k] f)) -
        (C.closure P Q m hm hw b).f (((T.disk m).comp b a b).f (f ⊗ₜ[k] g))) _ = 0
    rw [GComplex.cls_eq_zero_iff]
    exact ⟨z, hz.symm⟩
  exact sub_eq_zero.1 hsub

/-- **Cross-leaf finite-dimensionality and matching-rank bound for annular Hom
(Leaves 2, 6, 8):**
From `AnnularComparison.closure_span`, `Matching.instFinite`, `Matching.natCard_le`, and
`Gl2DiskTheory.hom_rank`, the homological degree-zero annular cohomology `H^{0, q}` is
finite-dimensional and satisfies
`finrank k H^{0, q} ≤ Nat.card (Matching m) * arcRank m m q ≤ 4 ^ m * arcRank m m q ≤ 8 ^ m`. -/
theorem annularComparison_Hdeg_zero_finite_and_bound {T : Gl2DiskTheory k} {A : AnnularTheory k}
    (C : AnnularComparison T A) (P Q : List Bool) (m : ℕ)
    (hm : P.length + Q.length = 2 * m) (hw : coreWinding P = coreWinding Q) (q : ℤ) :
    Module.Finite k ↥((A.Ann.Hom (A.core P) (A.core Q)).Hdeg 0 q) ∧
    Module.finrank k ↥((A.Ann.Hom (A.core P) (A.core Q)).Hdeg 0 q) ≤
      Nat.card (Matching m) * arcRank m m q ∧
    Nat.card (Matching m) * arcRank m m q ≤ 8 ^ m := by
  classical
  have : Fintype (Matching m) := Fintype.ofFinite (Matching m)
  let S : Matching m → Submodule k (A.Ann.Hom (A.core P) (A.core Q)).H :=
    fun a => (((T.disk m).Hom (T.web a) (T.web a)).Hdeg 0 q).map
      (C.closure P Q m hm hw (T.web a)).mapH
  have hle : (A.Ann.Hom (A.core P) (A.core Q)).Hdeg 0 q ≤ ⨆ a : Matching m, S a :=
    C.closure_span P Q m hm hw q
  have hfinS : ∀ a : Matching m, Module.Finite k ↥(S a) := fun a => by
    have : Module.Finite k ↥(((T.disk m).Hom (T.web a) (T.web a)).Hdeg 0 q) :=
      T.hom_finite m a a q
    exact Module.Finite.map _ _
  have hfinSup : Module.Finite k ↥(⨆ a : Matching m, S a) := by
    have hsup : (⨆ a : Matching m, S a) = Finset.univ.sup S := by
      simp [Finset.sup_eq_iSup]
    rw [hsup]
    refine Finset.induction_on (s := (Finset.univ : Finset (Matching m))) ?_ ?_
    · change Module.Finite k ↥(⊥ : Submodule k _)
      infer_instance
    · intro a s _ ih
      rw [Finset.sup_insert]
      have := hfinS a
      have := ih
      exact Submodule.finite_sup (S a) (s.sup S)
  have hfin : Module.Finite k ↥((A.Ann.Hom (A.core P) (A.core Q)).Hdeg 0 q) := by
    have := hfinSup
    exact Module.Finite.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle)
  have hrankS : ∀ a : Matching m, Module.finrank k ↥(S a) ≤ arcRank m m q := fun a => by
    have : Module.Finite k ↥(((T.disk m).Hom (T.web a) (T.web a)).Hdeg 0 q) :=
      T.hom_finite m a a q
    calc Module.finrank k ↥(S a)
        ≤ Module.finrank k ↥(((T.disk m).Hom (T.web a) (T.web a)).Hdeg 0 q) :=
          Submodule.finrank_map_le _ _
      _ = arcRank m (a.circleCount a) q := T.hom_rank m a a q
      _ = arcRank m m q := by rw [Matching.circleCount_self]
  have hrankSup : Module.finrank k ↥(⨆ a : Matching m, S a) ≤
      ∑ a : Matching m, Module.finrank k ↥(S a) := by
    have hsup : (⨆ a : Matching m, S a) = Finset.univ.sup S := by
      simp [Finset.sup_eq_iSup]
    rw [hsup]
    have hgen : ∀ s : Finset (Matching m),
        Module.Finite k ↥(s.sup S) ∧
        Module.finrank k ↥(s.sup S) ≤ ∑ a ∈ s, Module.finrank k ↥(S a) := by
      intro s
      refine Finset.induction_on s ?_ ?_
      · refine ⟨?_, ?_⟩
        · change Module.Finite k ↥(⊥ : Submodule k _)
          infer_instance
        · simp
      · intro a s ha ⟨hfs, hrs⟩
        rw [Finset.sup_insert, Finset.sum_insert ha]
        have := hfinS a
        have := hfs
        refine ⟨Submodule.finite_sup (S a) (s.sup S), ?_⟩
        have hadd := Submodule.finrank_sup_add_finrank_inf_eq (S a) (s.sup S)
        omega
    exact (hgen Finset.univ).2
  have hrank : Module.finrank k ↥((A.Ann.Hom (A.core P) (A.core Q)).Hdeg 0 q) ≤
      Nat.card (Matching m) * arcRank m m q := by
    calc Module.finrank k ↥((A.Ann.Hom (A.core P) (A.core Q)).Hdeg 0 q)
        ≤ Module.finrank k ↥(⨆ a : Matching m, S a) := Submodule.finrank_mono hle
      _ ≤ ∑ a : Matching m, Module.finrank k ↥(S a) := hrankSup
      _ ≤ ∑ _a : Matching m, arcRank m m q := Finset.sum_le_sum fun a _ => hrankS a
      _ = Nat.card (Matching m) * arcRank m m q := by
          rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, Nat.card_eq_fintype_card]
  have h8 : Nat.card (Matching m) * arcRank m m q ≤ 8 ^ m := by
    calc Nat.card (Matching m) * arcRank m m q
        ≤ 4 ^ m * 2 ^ m := Nat.mul_le_mul Matching.natCard_le (arcRank_le_two_pow m m q)
      _ = 8 ^ m := by rw [← mul_pow]; norm_num
  exact ⟨hfin, hrank, h8⟩

/-- In quantum degree `q = 0`, the degree-zero annular Hom space has dimension at most
`Nat.card (Matching m) ≤ (2 * m).choose m ≤ 4 ^ m`. -/
theorem annularComparison_Hdeg_zero_zero_le_choose {T : Gl2DiskTheory k} {A : AnnularTheory k}
    (C : AnnularComparison T A) (P Q : List Bool) (m : ℕ)
    (hm : P.length + Q.length = 2 * m) (hw : coreWinding P = coreWinding Q) :
    Module.finrank k ↥((A.Ann.Hom (A.core P) (A.core Q)).Hdeg 0 0) ≤ (2 * m).choose m := by
  have h := (annularComparison_Hdeg_zero_finite_and_bound C P Q m hm hw 0).2.1
  rw [arcRank_self_zero, mul_one] at h
  exact h.trans (natCard_matching_le_choose m)

end AnnularComparisonAndMatchingRank

section SignedPowerExcisionAndCocenter

variable {k R : Type} [Field k] [CommRing R] [Invertible (2 : R)] [Algebra k R]
  {pig : Gl2.Pigments R} (hT : Transcendental k pig.teeVal)
  {T : Gl2DiskTheory k} {B : AnnularCoreGeometry k} {irrep : ℕ × ℤ → ModuleCat k}
  {op : SignedCutOperations T} {cut : Annular.GeometricLabelCut B.core B.pure irrep}
  (E : SignedPowerExcision op cut)

include E hT

/-- The `weightTwoEquiv` linear equivalence preserves `finrank` between the positive-arc
presentation and the annular Hom complex. -/
theorem weightTwoEquiv_finrank_eq {P Q : List Bool} (i : SignedCutIndex P Q)
    (r : Matching i.pairs)
    (foamEq : (Hochschild.Unreduced.complex
      (Gl2.Annular.foamMatchingDisk (k := k) pig r)).QuasiIsomorphic (i.chains T)) :
    Module.finrank k ↥((Gl2.Annular.complex hT r).Hdeg 0 2) =
      Module.finrank k ↥((B.Ann.Hom (B.core P) (B.core Q)).Hdeg 0 2) :=
  (E.weightTwoEquiv hT i r foamEq).finrank_eq

/-- Transporting `SignedPowerExcision.weightTwo_bound` along any quasi-isomorphism out of
`B.Ann.Hom (B.core P) (B.core Q)`. -/
theorem weightTwo_bound_of_quasiIsomorphic {P Q : List Bool} (i : SignedCutIndex P Q)
    (r : Matching i.pairs) {Y : GComplex k}
    (foamEq : (Hochschild.Unreduced.complex
      (Gl2.Annular.foamMatchingDisk (k := k) pig r)).QuasiIsomorphic (i.chains T))
    (hY : (B.Ann.Hom (B.core P) (B.core Q)).QuasiIsomorphic Y) :
    Module.Finite k ↥(Y.Hdeg 0 2) ∧
      Module.finrank k ↥(Y.Hdeg 0 2) ≤ halfCount (2 * i.pairs) 2 := by
  obtain ⟨hfin, hle⟩ := E.weightTwo_bound hT i r foamEq
  exact ⟨(quasiIsomorphic_finite_Hdeg_iff hY 0 2).1 hfin,
    by rw [← hY.finrank_Hdeg 0 2]; exact hle⟩

/-- **Exact multiplicity equality under `adjoint_of_balanced_tests` (Leaves 7 & 11):**
When the hypotheses of `SignedPowerExcision.adjoint_of_balanced_tests` hold, not only is
`ι : Adj ⟶ M` an isomorphism, but every rational test space `power e ⟶ Adj`, `power e ⟶ M`,
and `(B.Ann.Hom (B.core (feet e)) (B.core [])).Hdeg 0 2` has dimension **strictly equal** to
`halfCount (2 * e) 2`. -/
theorem adjoint_of_balanced_tests_exact_finrank
    {Adj M : ComoduleCat.{0, 0, 0} k (ProjectiveGeneralLinear.coordinateHopfAlgebra 2 k)}
    (ι : Adj ⟶ M) [Mono ι]
    (power : ℕ → ComoduleCat k (ProjectiveGeneralLinear.coordinateHopfAlgebra 2 k))
    (separates : (ObjectProperty.ofObj power).IsSeparating) (feet : ℕ → List Bool)
    (idx : ∀ e, SignedCutIndex (feet e) []) (arity : ∀ e, (idx e).pairs = e)
    (ref : ∀ e, Matching (idx e).pairs)
    (foamEq : ∀ e, (Hochschild.Unreduced.complex
      (Gl2.Annular.foamMatchingDisk (k := k) pig (ref e))).QuasiIsomorphic ((idx e).chains T))
    (homIso : ∀ e, (power e ⟶ M) ≃ₗ[k] (B.Ann.Hom (B.core (feet e)) (B.core [])).Hdeg 0 2)
    (tensorRule : ∀ e, halfCount (2 * e) 2 ≤ Module.finrank k (power e ⟶ Adj)) :
    IsIso ι ∧
    (∀ e, Module.finrank k (power e ⟶ Adj) = halfCount (2 * e) 2) ∧
    (∀ e, Module.finrank k (power e ⟶ M) = halfCount (2 * e) 2) ∧
    (∀ e, Module.finrank k ↥((B.Ann.Hom (B.core (feet e)) (B.core [])).Hdeg 0 2) =
      halfCount (2 * e) 2) := by
  have hiso : IsIso ι :=
    E.adjoint_of_balanced_tests hT ι power separates feet idx arity ref foamEq homIso tensorRule
  have hcomp : ∀ e, Module.finrank k (power e ⟶ Adj) = Module.finrank k (power e ⟶ M) := by
    intro e
    let eHom : (power e ⟶ Adj) ≃ₗ[k] (power e ⟶ M) :=
      { toFun := fun f => f ≫ ι
        invFun := fun g => g ≫ inv ι
        left_inv := fun f => by simp
        right_inv := fun g => by simp
        map_add' := fun f g => Preadditive.add_comp _ _ _ _ _ _
        map_smul' := fun c f => Linear.smul_comp _ _ _ _ _ _ }
    exact eHom.finrank_eq
  have heqM : ∀ e, Module.finrank k (power e ⟶ M) = halfCount (2 * e) 2 := by
    intro e
    have hupper : Module.finrank k (power e ⟶ M) ≤ halfCount (2 * e) 2 := by
      have h := (E.weightTwo_bound hT (idx e) (ref e) (foamEq e)).2
      rw [arity e] at h
      exact (homIso e).finrank_eq.le.trans h
    have hlower : halfCount (2 * e) 2 ≤ Module.finrank k (power e ⟶ M) := by
      rw [← hcomp e]
      exact tensorRule e
    omega
  refine ⟨hiso, fun e => (hcomp e).trans (heqM e), heqM, fun e => ?_⟩
  rw [← (homIso e).finrank_eq, heqM e]

end SignedPowerExcisionAndCocenter

section RadialVacuumChartsAndCollar

open ExoticS4.Gl2 ExoticS4.Gl2.Tangle

variable {k : Type} [Field k]

/-- `MeridionalCut.collarEquiv` preserves `finrank` on every bidegree `H^{h, q}`. -/
theorem collarEquiv_finrank_eq {J : DGCat k} {x z : J.Obj} {Y : GComplex k}
    (bend : GComplex.ChainIso (J.Hom x z) Y) (h q : ℤ) :
    Module.finrank k ↥((DGCat.barTensor (J.coyoneda z) (J.yoneda x)).Hdeg h q) =
      Module.finrank k ↥(Y.Hdeg h q) :=
  (MeridionalCut.collarEquiv bend h q).finrank_eq

/-- `MeridionalCut.collarEquiv` preserves vanishing in every bidegree `H^{h, q}`. -/
theorem collarEquiv_Hdeg_eq_bot_iff {J : DGCat k} {x z : J.Obj} {Y : GComplex k}
    (bend : GComplex.ChainIso (J.Hom x z) Y) (h q : ℤ) :
    (DGCat.barTensor (J.coyoneda z) (J.yoneda x)).Hdeg h q = ⊥ ↔ Y.Hdeg h q = ⊥ := by
  rw [← Submodule.subsingleton_iff_eq_bot, ← Submodule.subsingleton_iff_eq_bot]
  exact (MeridionalCut.collarEquiv bend h q).toEquiv.subsingleton_congr

/-- `MeridionalCut.collarEquiv` preserves finite-dimensionality in every bidegree. -/
theorem collarEquiv_finite_iff {J : DGCat k} {x z : J.Obj} {Y : GComplex k}
    (bend : GComplex.ChainIso (J.Hom x z) Y) (h q : ℤ) :
    Module.Finite k ↥((DGCat.barTensor (J.coyoneda z) (J.yoneda x)).Hdeg h q) ↔
      Module.Finite k ↥(Y.Hdeg h q) :=
  ⟨fun _ => Module.Finite.equiv (MeridionalCut.collarEquiv bend h q),
    fun _ => Module.Finite.equiv (MeridionalCut.collarEquiv bend h q).symm⟩

/-- The represented vacuum test space is subsingleton iff the degree-`(0, 0)` Hom space from
the geometric representer to the vacuum vanishes. -/
theorem representedVacuumTest_subsingleton_iff {C : DGCat k} {one : C.Obj}
    (D : DefectRealization C one) (X : D.coordinates.Compact) :
    Subsingleton (D.L.obj X ⟶ C.derivedRepresentable one) ↔
      (C.Hom (D.realization X).1 one).Hdeg 0 0 = ⊥ := by
  rw [← Submodule.subsingleton_iff_eq_bot]
  exact (D.representedVacuumTest X).subsingleton_congr

/-- Vanishing of `H^{n - 2q, 2q}(End(one))` forces `Hom(D.L.obj X, 1)` to be subsingleton
whenever a `vacuumTestOfMate` embedding exists. -/
theorem vacuumTestOfMate_subsingleton {C : DGCat k} {one : C.Obj}
    (D : DefectRealization C one) (X : D.coordinates.Compact) (n q : ℤ)
    {A B : GComplex k} (bend : GComplex.ChainIso A B)
    (toOpenHom : ↥((C.Hom (D.realization X).1 one).Hdeg 0 0) ↪
      ↥(A.Hdeg (n - 2 * q) (2 * q)))
    (fromClosedHom : ↥(B.Hdeg (n - 2 * q) (2 * q)) ↪
      ↥((C.Hom one one).Hdeg (n - 2 * q) (2 * q)))
    (hvan : (C.Hom one one).Hdeg (n - 2 * q) (2 * q) = ⊥) :
    Subsingleton (D.L.obj X ⟶ C.derivedRepresentable one) := by
  have : Subsingleton ↥((C.Hom one one).Hdeg (n - 2 * q) (2 * q)) :=
    Submodule.subsingleton_iff_eq_bot.2 hvan
  exact (D.vacuumTestOfMate X n q bend toOpenHom fromClosedHom).injective.subsingleton

/-- Vanishing of `H^{n - 2q, 2q}(End(one))` forces `Hom(D.L.obj X, 1)` to be subsingleton
under a reduced radial foam adjunction embedding (`radialVacuumTest`). -/
theorem radialVacuumTest_subsingleton {C : DGCat k} {one : C.Obj}
    (D : DefectRealization C one) {R B : Type} [CommRing R] [Algebra k R] [Invertible (2 : R)]
    {pig : Gl2.Pigments R} (X : D.coordinates.Compact) (n q : ℤ)
    (K : Cx (FoamCat₀ pig k B)) (L : Cx (FoamCat₀ pig k (B ⊕ Unit)))
    (toOpenHom : ↥((C.Hom (D.realization X).1 one).Hdeg 0 0) ↪
      ↥((FoamCat₀.homComplex ((Cx.map RadialClosure.Fibre.place).obj K) L).Hdeg
        (n - 2 * q) (2 * q)))
    (fromClosedHom :
      ↥((FoamCat₀.homComplex K ((Cx.map RadialClosure.Fibre.close).obj L)).Hdeg
        (n - 2 * q) (2 * q)) ↪
      ↥((C.Hom one one).Hdeg (n - 2 * q) (2 * q)))
    (hvan : (C.Hom one one).Hdeg (n - 2 * q) (2 * q) = ⊥) :
    Subsingleton (D.L.obj X ⟶ C.derivedRepresentable one) :=
  vacuumTestOfMate_subsingleton D X n q (RadialClosure.Fibre.gradedMate K L)
    toOpenHom fromClosedHom hvan

/-- Vanishing of `H^{h, q}(End(one))` forces `Hom(D.L.obj X, 1)` to be subsingleton whenever
a split homogeneous morphism `u : one → realization X` exists. -/
theorem splitCharacterEmbedding_subsingleton {C : DGCat k} {one : C.Obj}
    (D : DefectRealization C one) (X : D.coordinates.Compact) (h q : ℤ)
    (u : ↥((C.Hom one (D.realization X).1).Hdeg h q))
    (v : (C.Hom (D.realization X).1 one).H)
    (split : C.cohomologyCategory.compL _ _ _ u.val v = C.cohomologyCategory.id _)
    (hvan : (C.Hom one one).Hdeg h q = ⊥) :
    Subsingleton (D.L.obj X ⟶ C.derivedRepresentable one) := by
  have : Subsingleton ↥((C.Hom one one).Hdeg h q) :=
    Submodule.subsingleton_iff_eq_bot.2 hvan
  exact (D.splitCharacterEmbedding X h q u v split).injective.subsingleton

/-- **Cross-leaf existence of `AnnularComparison` from radial vacuum test mates
(Leaves 7, 8, 11, 15):**
If an `AnnularComparisonPlacement p` over a characteristic-zero field equips every degree-two
rotation-character lift with a `vacuumTestOfMate` embedding into `End(1)`, then
`p.CharacterLiftsVanish 2` holds and an `AnnularComparison G.gl2 A` exists. -/
theorem exists_annularComparison_of_vacuumTestOfMate [CharZero k]
    (p : AnnularComparisonPlacement k)
    (mates : ∀ q : ℤ,
      ∃ (A B : GComplex k) (_bend : GComplex.ChainIso A B),
        Nonempty (↥((p.base.Ann.Hom
          (p.defect.realization (p.defect.coordinates.vacuumLift 2 q)).1
          (p.base.core [])).Hdeg 0 0) ↪ ↥(A.Hdeg (2 - 2 * q) (2 * q))) ∧
        Nonempty (↥(B.Hdeg (2 - 2 * q) (2 * q)) ↪
          ↥((p.base.Ann.Hom (p.base.core []) (p.base.core [])).Hdeg (2 - 2 * q) (2 * q)))) :
    ∃ (G : DerivedGluingTheory k) (A : AnnularTheory k),
      Nonempty (AnnularComparison G.gl2 A) := by
  apply p.exists_comparison
  intro q
  obtain ⟨A, B, bend, ⟨toOpen⟩, ⟨fromClosed⟩⟩ := mates q
  have hsub := p.subsingleton_end_unit_Hdeg (by decide : (2 : ℤ) ≠ 0) q
  exact (p.defect.vacuumTestOfMate _ 2 q bend toOpen fromClosed).injective.subsingleton

/-- **Pillar 3 Package (`AnnularCocenterRadialPackage`):**
Bundles `AnnularComparison`, `SignedPowerExcision` balanced cocenter tests, a meridional
collar `ChainIso`, and a `DefectRealization` split/mate vacuum chart (Leaves 7, 8, 11, 15). -/
structure AnnularCocenterRadialPackage (k R : Type) [Field k] [CommRing R]
    [Invertible (2 : R)] [Algebra k R] (pig : Gl2.Pigments R)
    (hT : Transcendental k pig.teeVal) where
  /-- Disk theory for the annular comparison and signed excision. -/
  T : Gl2DiskTheory k
  /-- Target annular theory for `AnnularComparison`. -/
  A : AnnularTheory k
  /-- Meridional gluing comparison data (Claim 4.0). -/
  comp : AnnularComparison T A
  /-- Core geometry for the signed power excision. -/
  B : AnnularCoreGeometry k
  /-- Irreducible label functor. -/
  irrep : ℕ × ℤ → ModuleCat k
  /-- Signed cut operations. -/
  op : SignedCutOperations T
  /-- Geometric label cut. -/
  cut : Annular.GeometricLabelCut B.core B.pure irrep
  /-- Signed power excision data. -/
  excision : SignedPowerExcision op cut
  /-- Adjoint representation comodule. -/
  Adj : ComoduleCat.{0, 0, 0} k (ProjectiveGeneralLinear.coordinateHopfAlgebra 2 k)
  /-- Target comodule tested against the adjoint representation. -/
  M : ComoduleCat.{0, 0, 0} k (ProjectiveGeneralLinear.coordinateHopfAlgebra 2 k)
  /-- Detected monomorphism `Adj ⟶ M`. -/
  ι : Adj ⟶ M
  /-- Monomorphism instance on `ι`. -/
  [monoι : Mono ι]
  /-- Separating family of tensor-power test comodules. -/
  power : ℕ → ComoduleCat k (ProjectiveGeneralLinear.coordinateHopfAlgebra 2 k)
  /-- Separating property of the test family `power`. -/
  separates : (ObjectProperty.ofObj power).IsSeparating
  /-- Signed foot sequences for each power index `e`. -/
  feet : ℕ → List Bool
  /-- Compatible signed cut indices for `feet e`. -/
  idx : ∀ e, SignedCutIndex (feet e) []
  /-- Arity matching `(idx e).pairs = e`. -/
  arity : ∀ e, (idx e).pairs = e
  /-- Reference matching at arity `(idx e).pairs`. -/
  ref : ∀ e, Matching (idx e).pairs
  /-- Quasi-isomorphism between the unreduced foam matching complex and `(idx e).chains T`. -/
  foamEq : ∀ e, (Hochschild.Unreduced.complex
    (Gl2.Annular.foamMatchingDisk (k := k) pig (ref e))).QuasiIsomorphic ((idx e).chains T)
  /-- Identification of rational test Homs with weight-two annular cohomology. -/
  homIso : ∀ e, (power e ⟶ M) ≃ₗ[k] (B.Ann.Hom (B.core (feet e)) (B.core [])).Hdeg 0 2
  /-- Tensor-rule lower bound on adjoint multiplicities. -/
  tensorRule : ∀ e, halfCount (2 * e) 2 ≤ Module.finrank k (power e ⟶ Adj)
  /-- Meridional collar dg category. -/
  J : DGCat k
  /-- Source object of the meridional collar Hom complex. -/
  xCollar : J.Obj
  /-- Target object of the meridional collar Hom complex. -/
  zCollar : J.Obj
  /-- Bent comparison complex for the meridional collar. -/
  YCollar : GComplex k
  /-- Chain isomorphism identifying `J.Hom xCollar zCollar` with `YCollar`. -/
  collarBend : GComplex.ChainIso (J.Hom xCollar zCollar) YCollar
  /-- Ambient dg category for radial vacuum defect realization. -/
  CDefect : DGCat k
  /-- Unit object in `CDefect`. -/
  oneDefect : CDefect.Obj
  /-- Defect realization package for radial vacuum charts. -/
  defect : DefectRealization CDefect oneDefect

attribute [instance] AnnularCocenterRadialPackage.monoι

namespace AnnularCocenterRadialPackage

variable {k R : Type} [Field k] [CommRing R] [Invertible (2 : R)] [Algebra k R]
  {pig : Gl2.Pigments R} {hT : Transcendental k pig.teeVal}

/-- Combined summary of Pillar 3: annular degree-zero matching rank bound, exact adjoint
multiplicity equality and `IsIso`, collar bidegree finrank equality, and vacuum test
subsingleton characterization. -/
theorem summary (P : AnnularCocenterRadialPackage k R pig hT)
    (W₁ W₂ : List Bool) (m : ℕ) (hm : W₁.length + W₂.length = 2 * m)
    (hw : coreWinding W₁ = coreWinding W₂) (q : ℤ) (e : ℕ)
    (X : P.defect.coordinates.Compact) :
    Module.Finite k ↥((P.A.Ann.Hom (P.A.core W₁) (P.A.core W₂)).Hdeg 0 q) ∧
    Module.finrank k ↥((P.A.Ann.Hom (P.A.core W₁) (P.A.core W₂)).Hdeg 0 q) ≤ 8 ^ m ∧
    IsIso P.ι ∧
    Module.finrank k (P.power e ⟶ P.Adj) = halfCount (2 * e) 2 ∧
    Module.finrank k ↥((DGCat.barTensor (P.J.coyoneda P.zCollar) (P.J.yoneda P.xCollar)).Hdeg 0 q) =
      Module.finrank k ↥(P.YCollar.Hdeg 0 q) ∧
    (Subsingleton (P.defect.L.obj X ⟶ P.CDefect.derivedRepresentable P.oneDefect) ↔
      (P.CDefect.Hom (P.defect.realization X).1 P.oneDefect).Hdeg 0 0 = ⊥) := by
  have h1 := annularComparison_Hdeg_zero_finite_and_bound P.comp W₁ W₂ m hm hw q
  have h2 := adjoint_of_balanced_tests_exact_finrank hT P.excision P.ι P.power P.separates
    P.feet P.idx P.arity P.ref P.foamEq P.homIso P.tensorRule
  exact ⟨h1.1, h1.2.1.trans h1.2.2, h2.1, h2.2.1 e,
    collarEquiv_finrank_eq P.collarBend 0 q,
    representedVacuumTest_subsingleton_iff P.defect X⟩

end AnnularCocenterRadialPackage

end RadialVacuumChartsAndCollar

end AnnularCocenterRadial

/-!
## Section 4: Blue endpoint motion, detection cap lifts, and knot-cap sewing
-/

section BlueMotionCapSewing

section BlueEndpointMotionCalculus

open Equiv ExoticS4.KnotBar ExoticS4.Gl2.Tangle ExoticS4.Gl2.Tangle.BraidLetter
open scoped ContDiff

variable {n : ℕ}

/-- Every braid letter midpoint lies at squared distance at least `1` from every endpoint slot,
because `2j - (2i + 1)` is an odd integer. -/
theorem one_le_normSq_slot_sub_midpoint (i : Fin n) (j : Fin (n + 1)) :
    (1 : ℝ) ≤ Complex.normSq (slot j - BraidLetter.midpoint i) := by
  have hnorm : Complex.normSq (slot j - BraidLetter.midpoint i) =
      ((2 : ℝ) * j.val - (2 * i.val + 1)) ^ 2 := by
    rw [slot, BraidLetter.midpoint, ← Complex.ofReal_sub, Complex.normSq_ofReal, sq]
  rw [hnorm]
  have hint : |(2 : ℤ) * j.val - (2 * i.val + 1)| ≥ 1 := by
    rcases le_or_gt ((2 : ℤ) * j.val) (2 * i.val + 1) with h | h
    · rw [abs_of_nonpos (by omega)]; omega
    · rw [abs_of_pos (by omega)]; omega
  have hreal : (1 : ℝ) ≤ |(2 : ℝ) * j.val - (2 * i.val + 1)| := by
    have hcast : (((2 : ℤ) * j.val - (2 * i.val + 1) : ℤ) : ℝ) =
        (2 : ℝ) * j.val - (2 * i.val + 1) := by push_cast; ring
    rw [← hcast, ← Int.cast_abs]
    exact_mod_cast hint
  nlinarith [sq_abs ((2 : ℝ) * j.val - (2 * i.val + 1))]

/-- No endpoint slot ever coincides with a crossing midpoint. -/
theorem slot_ne_midpoint (i : Fin n) (j : Fin (n + 1)) : slot j ≠ BraidLetter.midpoint i := by
  intro h
  have h1 := one_le_normSq_slot_sub_midpoint i j
  rw [h, sub_self, map_zero] at h1
  linarith

/-- Taking the inverse of a braid letter twice returns the original letter. -/
theorem braidLetter_inverse_inverse (a : BraidLetter (Fin n)) :
    a.inverse.inverse = a := by
  obtain ⟨i, s⟩ := a
  cases s <;> rfl

/-- The forward spatial motion undoes the inverse spatial motion at the same time. -/
theorem spatialMotion_right_inverse (a : BraidLetter (Fin n)) (t : ℝ) (z : ℂ) :
    spatialMotion a t (spatialMotion a.inverse t z) = z := by
  simpa only [braidLetter_inverse_inverse] using spatialMotion_inverse a.inverse t z

/-- At every time `t`, `spatialMotion a t` is a bijection `ℂ → ℂ`. -/
theorem spatialMotion_bijective (a : BraidLetter (Fin n)) (t : ℝ) :
    Function.Bijective (spatialMotion a t) :=
  ⟨spatialMotion_injective a t,
    fun z => ⟨spatialMotion a.inverse t z, spatialMotion_right_inverse a t z⟩⟩

/-- The smooth planar diffeomorphism `ℂ ≃ ℂ` at time `t` associated to a braid letter. -/
def spatialMotionEquiv (a : BraidLetter (Fin n)) (t : ℝ) : ℂ ≃ ℂ where
  toFun := spatialMotion a t
  invFun := spatialMotion a.inverse t
  left_inv := spatialMotion_inverse a t
  right_inv := spatialMotion_right_inverse a t

/-- `spatialMotion a t` preserves the squared Euclidean distance to `BraidLetter.midpoint a.1`. -/
theorem normSq_spatialMotion_sub_midpoint (a : BraidLetter (Fin n)) (t : ℝ) (z : ℂ) :
    Complex.normSq (spatialMotion a t z - BraidLetter.midpoint a.1) =
      Complex.normSq (z - BraidLetter.midpoint a.1) :=
  normSq_twist_sub (BraidLetter.midpoint a.1) (angle a t) (profile (3 / 2) 2) z

/-- Any slot not among the two active endpoints of `a` stays fixed by `spatialMotion a t` at
**every** time `t : ℝ` (not only on the time collars). -/
theorem spatialMotion_slot_fixed_of_ne (a : BraidLetter (Fin n)) (t : ℝ)
    {j : Fin (n + 1)} (hj₁ : j ≠ a.1.castSucc) (hj₂ : j ≠ a.1.succ) :
    spatialMotion a t (slot j) = slot j := by
  apply spatialMotion_eq_self
  have hnorm : Complex.normSq (slot j - BraidLetter.midpoint a.1) =
      ((2 : ℝ) * j.val - (2 * a.1.val + 1)) ^ 2 := by
    rw [slot, BraidLetter.midpoint, ← Complex.ofReal_sub, Complex.normSq_ofReal, sq]
  rw [hnorm]
  have hleft : j.val ≠ a.1.val := fun e => hj₁ (Fin.ext e)
  have hright : j.val ≠ a.1.val + 1 := fun e => hj₂ (Fin.ext e)
  obtain h | h : j.val + 1 ≤ a.1.val ∨ a.1.val + 2 ≤ j.val := by omega
  · have hr' : (j.val : ℝ) + 1 ≤ a.1.val := by exact_mod_cast h
    nlinarith [sq_nonneg ((2 : ℝ) * j.val - 2 * a.1.val + 2)]
  · have hr' : (a.1.val : ℝ) + 2 ≤ j.val := by exact_mod_cast h
    nlinarith [sq_nonneg ((2 : ℝ) * j.val - 2 * a.1.val - 4)]

/-- **Smooth far-commutativity of `spatialMotion` (Leaf 10):**
If two braid letters `a, b` act on non-adjacent index pairs (`|a.1 - b.1| ≥ 2`), their
support disks of radius `2` around `BraidLetter.midpoint a.1` and `BraidLetter.midpoint b.1`
are disjoint, so `spatialMotion a t₁` and `spatialMotion b t₂` commute pointwise on all of `ℂ`
for all times `t₁, t₂ : ℝ`. -/
theorem spatialMotion_comm_of_far {a b : BraidLetter (Fin n)}
    (hfar : a.1.val + 2 ≤ b.1.val ∨ b.1.val + 2 ≤ a.1.val) (t₁ t₂ : ℝ) (z : ℂ) :
    spatialMotion a t₁ (spatialMotion b t₂ z) =
      spatialMotion b t₂ (spatialMotion a t₁ z) := by
  have hdist : (4 : ℝ) ≤ ‖BraidLetter.midpoint a.1 - BraidLetter.midpoint b.1‖ := by
    have hsub : BraidLetter.midpoint a.1 - BraidLetter.midpoint b.1 =
        (((2 : ℝ) * a.1.val - 2 * b.1.val : ℝ) : ℂ) := by
      simp only [BraidLetter.midpoint, ← Complex.ofReal_sub]
      congr 1
      ring
    rw [hsub, Complex.norm_real, Real.norm_eq_abs]
    rcases hfar with h | h
    · have hr : (a.1.val : ℝ) + 2 ≤ b.1.val := by exact_mod_cast h
      rw [abs_of_nonpos (by linarith)]
      linarith
    · have hr : (b.1.val : ℝ) + 2 ≤ a.1.val := by exact_mod_cast h
      rw [abs_of_nonneg (by linarith)]
      linarith
  have hout : ∀ w : ℂ, Complex.normSq (w - BraidLetter.midpoint a.1) < 2 ^ 2 →
      2 ^ 2 ≤ Complex.normSq (w - BraidLetter.midpoint b.1) := by
    intro w hw
    have hwa : ‖w - BraidLetter.midpoint a.1‖ < 2 := by
      have hsq : ‖w - BraidLetter.midpoint a.1‖ ^ 2 < 2 ^ 2 := by
        simpa only [Complex.normSq_eq_norm_sq] using hw
      nlinarith [norm_nonneg (w - BraidLetter.midpoint a.1)]
    have htri : ‖BraidLetter.midpoint a.1 - BraidLetter.midpoint b.1‖ ≤
        ‖BraidLetter.midpoint a.1 - w‖ + ‖w - BraidLetter.midpoint b.1‖ :=
      norm_sub_le_norm_sub_add_norm_sub _ _ _
    rw [norm_sub_rev (BraidLetter.midpoint a.1) w] at htri
    have hwb : 2 ≤ ‖w - BraidLetter.midpoint b.1‖ := by linarith
    rw [Complex.normSq_eq_norm_sq]
    nlinarith
  have hout' : ∀ w : ℂ, Complex.normSq (w - BraidLetter.midpoint b.1) < 2 ^ 2 →
      2 ^ 2 ≤ Complex.normSq (w - BraidLetter.midpoint a.1) := by
    intro w hw
    have hwb : ‖w - BraidLetter.midpoint b.1‖ < 2 := by
      have hsq : ‖w - BraidLetter.midpoint b.1‖ ^ 2 < 2 ^ 2 := by
        simpa only [Complex.normSq_eq_norm_sq] using hw
      nlinarith [norm_nonneg (w - BraidLetter.midpoint b.1)]
    have htri : ‖BraidLetter.midpoint a.1 - BraidLetter.midpoint b.1‖ ≤
        ‖BraidLetter.midpoint a.1 - w‖ + ‖w - BraidLetter.midpoint b.1‖ :=
      norm_sub_le_norm_sub_add_norm_sub _ _ _
    rw [norm_sub_rev (BraidLetter.midpoint a.1) w] at htri
    have hwa : 2 ≤ ‖w - BraidLetter.midpoint a.1‖ := by linarith
    rw [Complex.normSq_eq_norm_sq]
    nlinarith
  by_cases ha : Complex.normSq (z - BraidLetter.midpoint a.1) < 2 ^ 2
  · have hzb : 2 ^ 2 ≤ Complex.normSq (z - BraidLetter.midpoint b.1) := hout z ha
    have haz_a : Complex.normSq (spatialMotion a t₁ z - BraidLetter.midpoint a.1) < 2 ^ 2 := by
      rwa [normSq_spatialMotion_sub_midpoint]
    have haz_b : 2 ^ 2 ≤ Complex.normSq (spatialMotion a t₁ z - BraidLetter.midpoint b.1) :=
      hout _ haz_a
    rw [spatialMotion_eq_self b t₂ hzb, spatialMotion_eq_self b t₂ haz_b]
  · push Not at ha
    by_cases hb : Complex.normSq (z - BraidLetter.midpoint b.1) < 2 ^ 2
    · have hbz_b : Complex.normSq (spatialMotion b t₂ z - BraidLetter.midpoint b.1) < 2 ^ 2 := by
        rwa [normSq_spatialMotion_sub_midpoint]
      have hbz_a : 2 ^ 2 ≤ Complex.normSq (spatialMotion b t₂ z - BraidLetter.midpoint a.1) :=
        hout' _ hbz_b
      rw [spatialMotion_eq_self a t₁ ha, spatialMotion_eq_self a t₁ hbz_a]
    · push Not at hb
      rw [spatialMotion_eq_self a t₁ ha, spatialMotion_eq_self b t₂ hb,
        spatialMotion_eq_self a t₁ ha]

/-- `cancelPairMotion a u t` is a bijection on `ℂ` for every contraction parameter `u` and
time `t`. -/
theorem cancelPairMotion_bijective (a : BraidLetter (Fin n)) (u t : ℝ) :
    Function.Bijective (cancelPairMotion a u t) := by
  refine ⟨cancelPairMotion_injective a u t, fun z => ?_⟩
  refine ⟨cancelPairMotion a (-u) t z, ?_⟩
  change twist (BraidLetter.midpoint a.1) (u * (angle a (2 * t) - angle a (2 * t - 1))) _
    (twist (BraidLetter.midpoint a.1) (-u * (angle a (2 * t) - angle a (2 * t - 1))) _ z) = z
  rw [neg_mul]
  exact twist_twist_neg _ _ _ z

/-- Concatenation law for `wordMotion`: running word `u ++ v` runs `u` first, then runs `v`
shifted in time by `u.length`. -/
theorem wordMotion_append (u v : List (BraidLetter (Fin n))) (t : ℝ) (z : ℂ) :
    wordMotion (u ++ v) t z = wordMotion v (t - u.length) (wordMotion u t z) := by
  induction u generalizing t z with
  | nil => simp [wordMotion]
  | cons a u ih =>
    simp only [List.cons_append, List.length_cons, Nat.cast_add, Nat.cast_one, wordMotion]
    rw [ih (t - 1) (spatialMotion a t z)]
    congr 1
    ring

/-- At every time `t`, `wordMotion w t` is a bijection `ℂ → ℂ`. -/
theorem wordMotion_bijective (w : List (BraidLetter (Fin n))) (t : ℝ) :
    Function.Bijective (wordMotion w t) := by
  induction w generalizing t with
  | nil => exact Function.bijective_id
  | cons a w ih => exact (ih (t - 1)).comp (spatialMotion_bijective a t)

/-- Running a word followed by its formal inverse word returns every slot to its original
position on the outgoing time collar (`t ≥ 2 * w.length`). -/
theorem wordMotion_double_end (w : List (BraidLetter (Fin n))) {t : ℝ}
    (ht : (2 * w.length : ℝ) ≤ t) (j : Fin (n + 1)) :
    wordMotion (w ++ inverseWord w) t (slot j) = slot j := by
  have hlen : ((w ++ inverseWord w).length : ℝ) ≤ t := by
    simp only [List.length_append, inverseWord, List.length_reverse, List.length_map, Nat.cast_add]
    linarith
  rw [wordMotion_end (w ++ inverseWord w) hlen j, endpointPermutation_append,
    endpointPermutation_inverseWord, inv_mul_cancel, Perm.one_apply]

/-- **Realizing arbitrary endpoint permutations smoothly (Leaf 10 + `BlueEndpointBraid`):**
Every permutation `e : Perm (Fin (n + 1))` is realized by a finite braid word `w` whose
`wordMotion` is jointly `C^∞`, stationary for `t ≤ 1/3`, and places each slot `j` at
`slot (e j)` for `t ≥ w.length`. -/
theorem exists_smooth_wordMotion_of_perm (e : Perm (Fin (n + 1))) :
    ∃ w : List (BraidLetter (Fin n)),
      ContDiff ℝ ∞ (fun p : ℝ × ℂ => wordMotion w p.1 p.2) ∧
      (∀ t ≤ (1 / 3 : ℝ), ∀ z, wordMotion w t z = z) ∧
      (∀ t, (w.length : ℝ) ≤ t → ∀ j, wordMotion w t (slot j) = slot (e j)) := by
  obtain ⟨w, hw⟩ := exists_endpointWord e
  refine ⟨w, contDiff_wordMotion w, fun _ ht z => wordMotion_start w ht z, ?_⟩
  intro t ht j
  rw [wordMotion_end w ht j, hw]

end BlueEndpointMotionCalculus

section DetectionCapLiftInvariance

open Set ExoticS4

variable {k : Type} [Field k] {p₁ p₂ : ℕ} {K : KnotBarSphere p₁ p₂} {L : LasagnaTheory k}

/-- **Unconditional bar-class representation of the polygon torus class (Leaf 9):**
Using the canonical supported lift `CapLift.ofPolygonPairs E j`, the closed evaluation class
`E.torusClass (K.cap 0) j` equals the explicit length-zero bar class pairing
`E.torusPos (K.cap 0) (K.cap_pos 0) j` with `E.emptyNeg`. -/
theorem torusClass_eq_barClass (E : ClosedEvaluation k L K.X K.o K.cutY) (j : ℕ) :
    E.torusClass (K.cap 0) j =
      DGCat.barClass E.capPos E.capNeg E.face.vacObj
        (E.torusPos (K.cap 0) (K.cap_pos 0) j) E.emptyNeg
        (E.torusPos_closed (K.cap 0) (K.cap_pos 0) j) E.emptyNeg_closed E.emptyNeg_deg := by
  let D := CapLift.ofPolygonPairs (K := K) (L := L) E j
  exact (D.pair_eq).symm.trans (D.pair_eq_barClass E j)

/-- **Lift-independence of the cap-supported pairing (Leaf 9):**
Any two `CapLift E j` structures yield the exact same pairing class in `E.caps.pair`. -/
theorem capLift_pair_eq_of_two (E : ClosedEvaluation k L K.X K.o K.cutY) (j : ℕ)
    (D₁ D₂ : CapLift E j) :
    E.caps.pair (K.polygonPairs L j) D₁.transverse D₁.lift =
      E.caps.pair (K.polygonPairs L j) D₂.transverse D₂.lift :=
  D₁.pair_eq.trans D₂.pair_eq.symm

/-- Lift-independence of the negative-bank mark across any two `CapLift E j`. -/
theorem capLift_markNeg_heq_of_two (E : ClosedEvaluation k L K.X K.o K.cutY) (j : ℕ)
    (D₁ D₂ : CapLift E j) :
    HEq (E.caps.markNeg (CutTangle.ofFilling D₁.transverse D₁.lift)
        ((K.polygonPairs L j).restrictBank D₁.transverse .neg)
        ((K.polygonPairs L j).restrictBankLift D₁.transverse E.thom D₁.lift .neg)
        (Filling.BankRestriction.restrict_matches D₁.transverse D₁.lift .neg))
      (E.caps.markNeg (CutTangle.ofFilling D₂.transverse D₂.lift)
        ((K.polygonPairs L j).restrictBank D₂.transverse .neg)
        ((K.polygonPairs L j).restrictBankLift D₂.transverse E.thom D₂.lift .neg)
        (Filling.BankRestriction.restrict_matches D₂.transverse D₂.lift .neg)) :=
  D₁.markNeg_eq_emptyNeg.trans D₂.markNeg_eq_emptyNeg.symm

/-- Lift-independence of the positive-bank mark across any two `CapLift E j`. -/
theorem capLift_markPos_heq_of_two (E : ClosedEvaluation k L K.X K.o K.cutY) (j : ℕ)
    (D₁ D₂ : CapLift E j) :
    HEq (E.caps.markPos (CutTangle.ofFilling D₁.transverse D₁.lift)
        ((K.polygonPairs L j).restrictBank D₁.transverse .pos)
        ((K.polygonPairs L j).restrictBankLift D₁.transverse E.thom D₁.lift .pos)
        (Filling.BankRestriction.restrict_matches D₁.transverse D₁.lift .pos))
      (E.caps.markPos (CutTangle.ofFilling D₂.transverse D₂.lift)
        ((K.polygonPairs L j).restrictBank D₂.transverse .pos)
        ((K.polygonPairs L j).restrictBankLift D₂.transverse E.thom D₂.lift .pos)
        (Filling.BankRestriction.restrict_matches D₂.transverse D₂.lift .pos)) :=
  D₁.markPos_eq_torusPos.trans D₂.markPos_eq_torusPos.symm

/-- The canonical lift `CapLift.ofPolygonPairs E j` selects the designated vacuum object at the
cut face. -/
theorem ofPolygonPairs_vacuum (E : ClosedEvaluation k L K.X K.o K.cutY) (j : ℕ) :
    E.face.obj (CutTangle.ofFilling (CapLift.ofPolygonPairs E j).transverse
      (CapLift.ofPolygonPairs E j).lift) = E.face.vacObj :=
  (CapLift.ofPolygonPairs E j).vacuum

/-- Every point of the polygon pairs surface lies strictly in the positive cut half-space
`0 < K.cutY.f x`. -/
theorem polygonPairs_carrier_cutY_pos (K : KnotBarSphere p₁ p₂) (L : LasagnaTheory k)
    (j : ℕ) {x : K.X} (hx : x ∈ (K.polygonPairs L j).surface.carrier) :
    0 < K.cutY.f x := by
  have hmem : x ∈ (K.cap 0).closedDisk :=
    K.polygonPairs_carrier_subset_closedDisk L j hx
  obtain ⟨p, _, rfl⟩ := hmem
  exact K.cap_pos 0 p

/-- The polygon pairs surface is completely disjoint from the nonpositive cut region
`{x | K.cutY.f x ≤ 0}`. -/
theorem polygonPairs_carrier_disjoint_nonpos (K : KnotBarSphere p₁ p₂)
    (L : LasagnaTheory k) (j : ℕ) :
    Disjoint (K.polygonPairs L j).surface.carrier {x : K.X | K.cutY.f x ≤ 0} := by
  rw [Set.disjoint_left]
  intro x hx hle
  exact not_lt_of_ge hle (polygonPairs_carrier_cutY_pos K L j hx)

/-- Consequence of `TorusCap.onePair_carrier_not_subset_unitDisk`: the uncompressed auxiliary
torus surface explicitly witnesses a point outside the radius-one cap image. -/
theorem exists_onePair_carrier_outside_unitDisk {X : ClosedSmooth4} (cap : TorusCap X) :
    ∃ x ∈ (torusSurface cap.ι 1).carrier, x ∉ cap.ι '' {q | ‖q.2‖ ≤ 1} := by
  by_contra h
  push Not at h
  exact cap.onePair_carrier_not_subset_unitDisk fun x hx => h x hx

end DetectionCapLiftInvariance

section KnotCapSewingFunctoriality

open DGCat Strict TensorProduct ExoticS4.Sewing
open scoped ContDiff

variable {k : Type} [CommRing k]

/-- **Post-composition functoriality for `CompressionBoundaryReading` (Leaf 12):**
Given a strict boundary reading `E : CompressionBoundaryReading P Q R` and a bimodule map
`ψ : R.Hom R'`, composing every local reading with `ψ.app a b` produces a strict
`CompressionBoundaryReading P Q R'`. -/
def compressionReadingPostcomp {T J S : DGCat k} {P : Bimodule T J} {Q : Bimodule J S}
    {R R' : Bimodule T S} (E : CompressionBoundaryReading P Q R) (ψ : R.Hom R') :
    CompressionBoundaryReading P Q R' where
  read a b j := (ψ.app a b).comp (E.read a b j)
  balance a b i j m f x := congrArg (ψ.app a b).f (E.balance a b i j m f x)
  torus a a' b j f m x :=
    (congrArg (ψ.app a b).f (E.torus a a' b j f m x)).trans
      ((ψ.right b).natural a a' f ((E.read a' b j).f (m ⊗ₜ[k] x)))
  splitting a b b' j f m x :=
    (congrArg (ψ.app a b').f (E.splitting a b b' j f m x)).trans
      ((ψ.left a).natural b b' f ((E.read a b j).f (m ⊗ₜ[k] x)))

/-- On every length-zero marked pair, descending `compressionReadingPostcomp E ψ` agrees with
post-composing `E.descend` by `ψ`. -/
theorem compressionReadingPostcomp_descend_pair {T J S : DGCat k} {P : Bimodule T J}
    {Q : Bimodule J S} {R R' : Bimodule T S} (E : CompressionBoundaryReading P Q R)
    (ψ : R.Hom R') (a : T.Obj) (b : S.Obj) (j : J.Obj)
    (m : (Q.obj j b).V) (x : (P.obj a j).V) :
    ((compressionReadingPostcomp E ψ).descend.app a b).f
        ((barPair (Q.right b) (P.left a) j).f (m ⊗ₜ[k] x)) =
      (ψ.app a b).f ((E.descend.app a b).f ((barPair (Q.right b) (P.left a) j).f (m ⊗ₜ[k] x))) := by
  rw [(compressionReadingPostcomp E ψ).descend_pair, E.descend_pair]
  rfl

/-- **Pre-composition functoriality for `CompressionBoundaryReading` (Leaf 12):**
Pulling back a strict boundary reading `E : CompressionBoundaryReading P Q R` along strict
bimodule maps `p' : P'.Hom P` and `q' : Q'.Hom Q` yields a strict
`CompressionBoundaryReading P' Q' R`. -/
def compressionReadingPrecomp {T J S : DGCat k} {P' P : Bimodule T J} {Q' Q : Bimodule J S}
    {R : Bimodule T S} (E : CompressionBoundaryReading P Q R)
    (p' : P'.Hom P) (q' : Q'.Hom Q) :
    CompressionBoundaryReading P' Q' R where
  read a b j := (E.read a b j).comp ((q'.app j b).tensorMap (p'.app a j))
  balance a b i j m f x := by
    change (E.read a b i).f (((q'.right b).app i).f ((Q'.right b).actR i j m f) ⊗ₜ[k]
        (p'.app a i).f x) =
      (E.read a b j).f ((q'.app j b).f m ⊗ₜ[k] ((p'.left a).app j).f ((P'.left a).actL i j f x))
    rw [(q'.right b).app_actR i j f m, (p'.left a).app_actL i j f x]
    exact E.balance a b i j ((q'.app j b).f m) f ((p'.app a i).f x)
  torus a a' b j f m x := by
    change (E.read a b j).f ((q'.app j b).f m ⊗ₜ[k]
        ((p'.right j).app a).f ((P'.right j).actR a a' x f)) =
      (R.right b).actR a a' ((E.read a' b j).f ((q'.app j b).f m ⊗ₜ[k] (p'.app a' j).f x)) f
    rw [(p'.right j).app_actR a a' f x]
    exact E.torus a a' b j f ((q'.app j b).f m) ((p'.app a' j).f x)
  splitting a b b' j f m x := by
    change (E.read a b' j).f (((q'.left j).app b').f ((Q'.left j).actL b b' f m) ⊗ₜ[k]
        (p'.app a j).f x) =
      (R.left a).actL b b' f ((E.read a b j).f ((q'.app j b).f m ⊗ₜ[k] (p'.app a j).f x))
    rw [(q'.left j).app_actL b b' f m]
    exact E.splitting a b b' j f ((q'.app j b).f m) ((p'.app a j).f x)

/-- Evaluation of `CompressionBoundaryReading.product F` after descending on a length-zero
pair. -/
theorem product_descend_pair {J D : DGCat k} (F : DGFunctor J D) (a b j : J.Obj)
    (m : (J.Hom j b).V) (x : (J.Hom a j).V) :
    (((CompressionBoundaryReading.product F).descend.app a b).f
        ((barPair ((Bimodule.diagonal J).right b) ((Bimodule.diagonal J).left a) j).f
          (m ⊗ₜ[k] x))) =
      (F.map a b).f (J.compL a j b m x) := by
  exact (CompressionBoundaryReading.product F).descend_pair a b j m x

/-- Evaluation of `CompressionBoundaryReading.ofHom` after descending on a length-zero pair. -/
theorem ofHom_descend_pair {T J S D : DGCat k} {P : Bimodule T J} {Q : Bimodule J S}
    (G : DGFunctor T D) (H : DGFunctor J D) (F : DGFunctor S D)
    (p : P.Hom ((Bimodule.ofFunctor G).restrictTarget H))
    (q : Q.Hom ((Bimodule.ofFunctor H).restrictTarget F))
    (a : T.Obj) (b : S.Obj) (j : J.Obj) (m : (Q.obj j b).V) (x : (P.obj a j).V) :
    (((CompressionBoundaryReading.ofHom G H F p q).descend.app a b).f
        ((barPair (Q.right b) (P.left a) j).f (m ⊗ₜ[k] x))) =
      ((CompressionBoundaryReading.ofHom G H F p q).read a b j).f (m ⊗ₜ[k] x) :=
  (CompressionBoundaryReading.ofHom G H F p q).descend_pair a b j m x

/-- **Cross-leaf vacuum evaluation of `knotCapPairFromBoundary` (Leaves 12 & 13):**
When the positive cap reads the identity morphism `D.id (F.obj b)` at the marked vacuum,
`knotCapPairFromBoundary` evaluates a length-zero double pair directly to the inner boundary
reading `(read.read a b j).f (y ⊗ₜ x)`. -/
theorem knotCapPairFromBoundary_vacuum {T J S D : DGCat k} {P : Bimodule T J}
    {Q : Bimodule J S} (F : DGFunctor S D) (G : DGFunctor T D) {M : S.RightModule}
    (read : CompressionBoundaryReading P Q ((Bimodule.ofFunctor G).restrictTarget F))
    (b : S.Obj) (positive : M.Hom (F.restrictRight (D.coyoneda (F.obj b))))
    (a : T.Obj) (j : J.Obj) (m : (M.obj b).V) (y : (Q.obj j b).V) (x : (P.obj a j).V)
    (marked : (positive.app b).f m = D.id (F.obj b)) :
    let compression := (barPair (Q.right b) (P.left a) j).f (y ⊗ₜ[k] x)
    ((knotCapPairFromBoundary F G (F.obj b) read positive).app a).f
        ((barPair M ((P.tensor Q).left a) b).f (m ⊗ₜ[k] compression)) =
      (read.read a b j).f (y ⊗ₜ[k] x) := by
  dsimp only
  rw [knotCapPairFromBoundary_pair F G (F.obj b) read positive a b j m y x, marked]
  exact D.id_compL (G.obj a) (F.obj b) ((read.read a b j).f (y ⊗ₜ[k] x))

/-- **Cross-leaf explicit composition formula for `knotCapPairFromBoundary` on `product`
(Leaves 12 & 13):**
Combining `CompressionBoundaryReading.product F` with `knotCapPairFromBoundary_pair`
evaluates the marked double pair as `D.compL ((positive.app b).f m) ((F.map a b).f (J.compL
y x))`. -/
theorem knotCapPairFromBoundary_product_pair {J D : DGCat k}
    (F : DGFunctor J D) (vac : D.Obj) {M : J.RightModule}
    (positive : M.Hom (F.restrictRight (D.coyoneda vac)))
    (a b j : J.Obj) (m : (M.obj b).V) (y : (J.Hom j b).V) (x : (J.Hom a j).V) :
    let compression := (barPair ((Bimodule.diagonal J).right b)
      ((Bimodule.diagonal J).left a) j).f (y ⊗ₜ[k] x)
    ((knotCapPairFromBoundary F F vac
        (CompressionBoundaryReading.product F) positive).app a).f
        ((barPair M (((Bimodule.diagonal J).tensor (Bimodule.diagonal J)).left a) b).f
          (m ⊗ₜ[k] compression)) =
      D.compL (F.obj a) (F.obj b) vac ((positive.app b).f m)
        ((F.map a b).f (J.compL a j b y x)) :=
  knotCapPairFromBoundary_pair F F vac (CompressionBoundaryReading.product F) positive a b j m y x

/-- `knotCapPairApp` vanishes identically on every positive bar layer `n + 1`. -/
theorem knotCapPairApp_incl_succ {T C D : DGCat k}
    (F : DGFunctor C D) (G : DGFunctor T D) (vac : D.Obj)
    {P : Bimodule T C} {M : C.RightModule}
    (inner : P.Hom ((Bimodule.ofFunctor G).restrictTarget F))
    (positive : M.Hom (F.restrictRight (D.coyoneda vac)))
    (a : T.Obj) (n : ℕ) (x : (barLayer M (P.left a) (n + 1)).V) :
    (knotCapPairApp F G vac inner positive a).f (barLayerIncl M (P.left a) (n + 1) x) = 0 :=
  (congrArg (yonedaAug (D.coyoneda vac) (G.obj a)).f
    (F.pushBarTensor_incl (M₂ := D.coyoneda vac) (L₂ := D.yoneda (G.obj a))
      positive (inner.left a) (n + 1) x)).trans
    (yonedaAug_incl_succ (D.coyoneda vac) (G.obj a) n _)

/-- **Double knot-bar contraction from two boundary readings (Leaves 12 & 13):**
Applies `knotCapPairBoth` to the descended inner maps of two independent
`CompressionBoundaryReading`s, retaining both residual torus actions simultaneously. -/
def knotCapPairBothFromBoundary {T J S D T' J' S' D' : DGCat k}
    {P : Bimodule T J} {Q : Bimodule J S} {M : S.RightModule}
    {P' : Bimodule T' J'} {Q' : Bimodule J' S'} {M' : S'.RightModule}
    (F : DGFunctor S D) (G : DGFunctor T D) (vac : D.Obj)
    (read : CompressionBoundaryReading P Q ((Bimodule.ofFunctor G).restrictTarget F))
    (positive : M.Hom (F.restrictRight (D.coyoneda vac)))
    (F' : DGFunctor S' D') (G' : DGFunctor T' D') (vac' : D'.Obj)
    (read' : CompressionBoundaryReading P' Q' ((Bimodule.ofFunctor G').restrictTarget F'))
    (positive' : M'.Hom (F'.restrictRight (D'.coyoneda vac'))) :
    (((P.tensor Q).tensorRight M).boxtimes ((P'.tensor Q').tensorRight M')).Hom
      ((G.tensor G').restrictRight ((D.coyoneda vac).boxtimes (D'.coyoneda vac'))) :=
  knotCapPairBoth F G vac read.descend positive F' G' vac' read'.descend positive'

/-- **Pillar 4 Package (`BlueMotionCapSewingPackage`):**
Bundles smooth blue endpoint braid motion, polygon cap-0 detection lifts, and knot-cap
boundary sewing data (Leaves 9, 10, 12, 13). -/
structure BlueMotionCapSewingPackage (k : Type) [Field k] (p₁ p₂ nBraid : ℕ) where
  /-- Braid permutation to realize smoothly on `nBraid + 1` blue endpoints. -/
  perm : Equiv.Perm (Fin (nBraid + 1))
  /-- Knot-bar sphere carrying the four framed torus caps. -/
  K : KnotBarSphere p₁ p₂
  /-- Ambient lasagna skein theory. -/
  L : LasagnaTheory k
  /-- Closed evaluation structure on `K` across `K.cutY`. -/
  eval : ClosedEvaluation k L K.X K.o K.cutY
  /-- Torus-side dg category for knot-cap sewing. -/
  T : DGCat k
  /-- Intermediate foot-sector dg category. -/
  J : DGCat k
  /-- Splitting-surface dg category. -/
  S : DGCat k
  /-- Target evaluation dg category. -/
  D : DGCat k
  /-- Torus-to-foot compression bimodule. -/
  P : Bimodule T J
  /-- Foot-to-splitting compression bimodule. -/
  Q : Bimodule J S
  /-- Positive handlebody right module over `S`. -/
  M : S.RightModule
  /-- Splitting-surface evaluation dg functor `S → D`. -/
  F : DGFunctor S D
  /-- Torus-side evaluation dg functor `T → D`. -/
  G : DGFunctor T D
  /-- Marked vacuum object in `S`. -/
  bVac : S.Obj
  /-- Strict compression boundary reading on `(P, Q)`. -/
  read : CompressionBoundaryReading P Q ((Bimodule.ofFunctor G).restrictTarget F)
  /-- Positive handlebody evaluation map into the co-Yoneda module of `F.obj bVac`. -/
  positive : M.Hom (F.restrictRight (D.coyoneda (F.obj bVac)))
  /-- Marked vacuum chain in `M.obj bVac`. -/
  mVac : (M.obj bVac).V
  /-- Normalization: `positive` sends `mVac` to `D.id (F.obj bVac)`. -/
  markedVac : (positive.app bVac).f mVac = D.id (F.obj bVac)

namespace BlueMotionCapSewingPackage

variable {k : Type} [Field k] {p₁ p₂ nBraid : ℕ}

/-- Combined summary of Pillar 4: smooth permutation-realizing braid word motion,
unconditional polygon bar-class representation and exterior off-cap vanishing, and vacuum
evaluation of `knotCapPairFromBoundary`. -/
theorem summary (P : BlueMotionCapSewingPackage k p₁ p₂ nBraid) (j : ℕ)
    (a : P.T.Obj) (idx : P.J.Obj) (y : (P.Q.obj idx P.bVac).V) (x : (P.P.obj a idx).V) :
    (∃ w : List (Gl2.Tangle.BraidLetter (Fin nBraid)),
      ContDiff ℝ ∞ (fun p : ℝ × ℂ => Gl2.Tangle.BraidLetter.wordMotion w p.1 p.2) ∧
      ∀ t, (w.length : ℝ) ≤ t → ∀ i,
        Gl2.Tangle.BraidLetter.wordMotion w t (Gl2.Tangle.BraidLetter.slot i) =
          Gl2.Tangle.BraidLetter.slot (P.perm i)) ∧
    P.eval.torusClass (P.K.cap 0) j =
      DGCat.barClass P.eval.capPos P.eval.capNeg P.eval.face.vacObj
        (P.eval.torusPos (P.K.cap 0) (P.K.cap_pos 0) j) P.eval.emptyNeg
        (P.eval.torusPos_closed (P.K.cap 0) (P.K.cap_pos 0) j) P.eval.emptyNeg_closed
        P.eval.emptyNeg_deg ∧
    Disjoint (P.K.polygonPairs P.L j).surface.carrier {z : P.K.X | P.K.cutY.f z ≤ 0} ∧
    ((knotCapPairFromBoundary P.F P.G (P.F.obj P.bVac) P.read P.positive).app a).f
        ((barPair P.M ((P.P.tensor P.Q).left a) P.bVac).f
          (P.mVac ⊗ₜ[k] (barPair (P.Q.right P.bVac) (P.P.left a) idx).f (y ⊗ₜ[k] x))) =
      (P.read.read a P.bVac idx).f (y ⊗ₜ[k] x) := by
  obtain ⟨w, hsm, _, hend⟩ := exists_smooth_wordMotion_of_perm P.perm
  exact ⟨⟨w, hsm, hend⟩, torusClass_eq_barClass P.eval j,
    polygonPairs_carrier_disjoint_nonpos P.K P.L j,
    knotCapPairFromBoundary_vacuum P.F P.G P.read P.bVac P.positive a idx P.mVac y x P.markedVac⟩

end BlueMotionCapSewingPackage

end KnotCapSewingFunctoriality

end BlueMotionCapSewing

/-!
## Section 5: Staged heart filtrations, perverse sorting, and graded cohomology transfer
-/

section HeartStagedFiltration

open ExoticS4 ExoticS4.DGCat ExoticS4.GComplex

section StagedFiltrationCalculus

variable {k : Type} [Field k] {P : DGCat k} {ι : Type} {L : ι → P.Obj}

/-- The identity endomorphism of any left module `M`. -/
def leftModuleId (M : P.LeftModule) : M.Hom M where
  app c := GComplex.Hom.id (M.obj c)
  natural _ _ _ _ := rfl

/-- The cone of the identity morphism on a `GComplex` is acyclic: every closed pair `(y, z)`
satisfies `-d y = 0` and `y + d z = 0`, so `(z, 0)` bounds `(y, z)`. -/
theorem cone_id_acyclic (A : GComplex k) : (GComplex.cone (GComplex.Hom.id A)).Acyclic := by
  intro ξ
  obtain ⟨⟨y, z⟩, hc, rfl⟩ := GComplex.exists_cls ξ
  rw [GComplex.cls_eq_zero_iff]
  rw [GComplex.cone_d_apply] at hc
  have h2 : y + A.d z = 0 := congrArg Prod.snd hc
  refine ⟨(z, 0), ?_⟩
  rw [GComplex.cone_d_apply]
  change (-A.d z, z + A.d 0) = (y, z)
  rw [map_zero, add_zero]
  refine Prod.ext ?_ rfl
  exact (eq_neg_of_add_eq_zero_left h2).symm

/-- A single unsorted `SimpleFiltration` determines a one-stage `StagedFiltration`. -/
theorem stagedFiltration_singleton {l : Multiset (ShiftLabel ι)} {e : ℤ} {M : P.LeftModule}
    (F : SimpleFiltration L false l e M) :
    StagedFiltration L [l] M :=
  StagedFiltration.cons (leftModuleId M) F.bound_irrelevant
    (StagedFiltration.nil fun c => cone_id_acyclic (M.obj c))

/-- Forward transport of `StagedFiltration` along any objectwise quasi-isomorphism of left
modules, preserving the exact list of stage factor multisets. -/
theorem stagedFiltration_of_quasiIso {ls : List (Multiset (ShiftLabel ι))} {M M' : P.LeftModule}
    (ψ : M.Hom M') (hψ : ∀ c, (ψ.app c).QuasiIso) (F : StagedFiltration L ls M) :
    StagedFiltration L ls M' := by
  induction F generalizing M' with
  | nil h =>
    exact StagedFiltration.nil fun c => (ψ.app c).acyclic_of_quasiIso (hψ c) (h c)
  | cons φ hN _ ih =>
    exact StagedFiltration.cons (ψ.comp φ) hN
      (ih (LeftModule.conePush φ ψ) (LeftModule.conePush_quasiIso φ ψ hψ))

/-- Concatenating two `StagedFiltration`s across a module map `φ : N → M` produces a
`SimpleFiltration` whose multiset of factors is `(ls₁ ++ ls₂).sum`. -/
theorem stagedFiltration_append {ls₁ ls₂ : List (Multiset (ShiftLabel ι))}
    {N M : P.LeftModule} (φ : N.Hom M) (F₁ : StagedFiltration L ls₁ N)
    (F₂ : StagedFiltration L ls₂ (LeftModule.cone φ)) (e : ℤ) :
    SimpleFiltration L false (ls₁ ++ ls₂).sum e M := by
  rw [List.sum_append]
  exact SimpleFiltration.append φ (F₁.simpleFiltration e) (F₂.simpleFiltration e)

/-- **Perverse sorting of a `StagedFiltration` (Leaf 14 + `PerverseSorting`):**
Every module with a `StagedFiltration L ls M` admits a sorted filtration
`SimpleFiltration L true l' e' M` whose factors all occur in some stage `m ∈ ls`. -/
theorem stagedFiltration_exists_sorted (S : P.SimpleLabels L)
    {ls : List (Multiset (ShiftLabel ι))} {M : P.LeftModule} (F : StagedFiltration L ls M) :
    ∃ (l' : Multiset (ShiftLabel ι)) (e' : ℤ),
      SimpleFiltration L true l' e' M ∧ ∀ x ∈ l', ∃ m ∈ ls, x ∈ m := by
  obtain ⟨l', e', F', hsub⟩ := (F.simpleFiltration 0).exists_sorted S
  exact ⟨l', e', F', fun x hx => StagedFiltration.exists_mem_of_mem_sum (hsub x hx)⟩

/-- Every `StagedFiltration L ls M` yields a `DGCat.SortedFiltration` once a factor predicate
`fac` holds on all shifted simples appearing in `ls`. -/
theorem stagedFiltration_sortedFiltration (S : P.SimpleLabels L)
    {fac : ℤ → P.LeftModule → Prop} {ls : List (Multiset (ShiftLabel ι))} {M : P.LeftModule}
    (F : StagedFiltration L ls M)
    (hfac : ∀ m ∈ ls, ∀ x ∈ m, fac x.deg (shiftedSimple L x)) :
    ∃ e' : ℤ, SortedFiltration fac e' M := by
  obtain ⟨l', e', F', hsub⟩ := stagedFiltration_exists_sorted S F
  refine ⟨e', F'.sortedFiltration fun x hx => ?_⟩
  obtain ⟨m, hm, hxm⟩ := hsub x hx
  exact hfac m hm x hxm

/-- If every factor in every stage of a `StagedFiltration` has width strictly below `W`, then
every factor of its perverse-sorted filtration has width strictly below `W`. -/
theorem stagedFiltration_sorted_width_lt (S : P.SimpleLabels L) (w : ι → ℕ) (W : ℕ)
    {ls : List (Multiset (ShiftLabel ι))} {M : P.LeftModule} (F : StagedFiltration L ls M)
    (hw : ∀ m ∈ ls, ∀ x ∈ m, w x.1 < W) :
    ∃ (l' : Multiset (ShiftLabel ι)) (e' : ℤ),
      SimpleFiltration L true l' e' M ∧ ∀ x ∈ l', w x.1 < W := by
  obtain ⟨l', e', F', hsub⟩ := stagedFiltration_exists_sorted S F
  refine ⟨l', e', F', fun x hx => ?_⟩
  obtain ⟨m, hm, hxm⟩ := hsub x hx
  exact hw m hm x hxm

/-- **End-to-end Lemma X:11.4 cube-of-resolutions width drop (Leaf 14 + `PerverseSorting`):**
Suppose `P.yoneda X` carries a `StagedFiltration L (states.map fac)` whose unique all-through
state `s₀` has factors `(ν, 0, 0) ::ₘ rest` with every factor of `rest` of width `< w ν`,
and every switched state `s ≠ s₀` has all factors of width `≤ width s < w ν`. Then for any
closed bidegree-`(0, 0)` map `u : X → L ν` whose fiber `LeftModule.cone ((P.yoneda X).ofElement
(L ν) u hu hdeg)` lies in `CohGE 0` on all simples, that fiber admits a **perverse-sorted
filtration** whose simple factors ALL have width strictly less than `w ν`. -/
theorem stagedFiltration_cube_cone_width_drop (S : P.SimpleLabels L)
    {σ : Type} [DecidableEq σ] (states : List σ) (s₀ : σ) (fac : σ → Multiset (ShiftLabel ι))
    {X : P.Obj} {ν : ι} (rest : Multiset (ShiftLabel ι)) (w : ι → ℕ) (width : σ → ℕ)
    (hs : states.count s₀ = 1) (h₀ : fac s₀ = {(ν, 0, 0)} + rest)
    (hrest : ∀ x ∈ rest, w x.1 < w ν)
    (hfac : ∀ s ∈ states, s ≠ s₀ → ∀ x ∈ fac s, w x.1 ≤ width s)
    (hwidth : ∀ s ∈ states, s ≠ s₀ → width s < w ν)
    (F : StagedFiltration L (states.map fac) (P.yoneda X))
    (u : (P.Hom X (L ν)).V) (hu : (P.Hom X (L ν)).d u = 0)
    (hdeg : u ∈ (P.Hom X (L ν)).deg 0 0)
    (hcoh : ∀ μ, ((LeftModule.cone ((P.yoneda X).ofElement (L ν) u hu hdeg)).obj (L μ)).CohGE 0) :
    ∃ (l' : Multiset (ShiftLabel ι)) (e' : ℤ),
      SimpleFiltration L true l' e' (LeftModule.cone ((P.yoneda X).ofElement (L ν) u hu hdeg)) ∧
      ∀ x ∈ l', w x.1 < w ν := by
  obtain ⟨Ffilt, hlt⟩ :=
    F.exists_factors states s₀ fac {(ν, 0, 0)} rest w width (w ν) hs h₀ hrest hfac hwidth 0
  have hcons : SimpleFiltration L false
      ((ν, 0, 0) ::ₘ (rest + ((states.erase s₀).map fac).sum)) 0 (P.yoneda X) := by
    simpa only [Multiset.singleton_add] using Ffilt
  have hne : ∀ x ∈ rest + ((states.erase s₀).map fac).sum, x.1 ≠ ν := by
    intro x hx hEq
    have hlt' := hlt x hx
    rw [hEq] at hlt'
    exact lt_irrefl _ hlt'
  obtain ⟨l', e', F', hsub⟩ :=
    SimpleFiltration.cone_ofElement S u hu hdeg hcons hne hcoh
  exact ⟨l', e', F', fun x hx => hlt x (hsub x hx)⟩

/-- **Cross-leaf graded transfer for `StagedFiltration` (Leaves 11 & 14):**
If `M` and `M'` are linked by an objectwise quasi-isomorphism `ψ : M.Hom M'`, then `CohGE n`
and `CohHLE n` hold on every simple `L μ` for `M` iff they hold for `M'`, and any
`StagedFiltration` on `M` transfers to `M'` with identical perverse-sorted degree bounds. -/
theorem stagedFiltration_graded_transfer (S : P.SimpleLabels L)
    {ls : List (Multiset (ShiftLabel ι))} {M M' : P.LeftModule}
    (ψ : M.Hom M') (hψ : ∀ c, (ψ.app c).QuasiIso) (F : StagedFiltration L ls M) (n : ℤ) :
    StagedFiltration L ls M' ∧
    ((∀ μ, (M.obj (L μ)).CohGE n) ↔ (∀ μ, (M'.obj (L μ)).CohGE n)) ∧
    ((∀ μ, (M.obj (L μ)).CohHLE n) ↔ (∀ μ, (M'.obj (L μ)).CohHLE n)) ∧
    ((∀ μ, (M.obj (L μ)).CohGE n) →
      ∃ (l' : Multiset (ShiftLabel ι)) (e' : ℤ),
        SimpleFiltration L true l' e' M' ∧ ∀ t ∈ l', n ≤ t.deg) := by
  have hF' := stagedFiltration_of_quasiIso ψ hψ F
  have hGE : (∀ μ, (M.obj (L μ)).CohGE n) ↔ (∀ μ, (M'.obj (L μ)).CohGE n) :=
    forall_congr' fun μ => quasiIso_cohGE_iff (hψ (L μ)) n
  have hHLE : (∀ μ, (M.obj (L μ)).CohHLE n) ↔ (∀ μ, (M'.obj (L μ)).CohHLE n) :=
    forall_congr' fun μ => quasiIso_cohHLE_iff (hψ (L μ)) n
  refine ⟨hF', hGE, hHLE, fun hM => ?_⟩
  obtain ⟨l', e', F', _⟩ := stagedFiltration_exists_sorted S hF'
  exact ⟨l', e', F', F'.forall_deg_ge S (hGE.1 hM)⟩

/-- A `SimpleFiltration` with empty factor multiset forces acyclicity and vanishing of every
bidegree `H^{h, q}` at every object `c`. -/
theorem simpleFiltration_zero_Hdeg_eq_bot {sorted : Bool} {e : ℤ} {M : P.LeftModule}
    (F : SimpleFiltration L sorted 0 e M) (c : P.Obj) (h q : ℤ) :
    (M.obj c).Hdeg h q = ⊥ := by
  have hacyc : ∀ c', (M.obj c').Acyclic := by
    generalize hl : (0 : Multiset (ShiftLabel ι)) = l at F
    induction F with
    | zero h => exact h
    | step t _ _ _ _ => exact absurd hl.symm (Multiset.cons_ne_zero)
    | mono _ _ ih => exact ih hl
  have : Subsingleton (M.obj c).H := ⟨fun a b => (hacyc c a).trans (hacyc c b).symm⟩
  exact Submodule.subsingleton_iff_eq_bot.1 inferInstance

/-- If every stage of a `StagedFiltration L ls M` has empty factor multiset `0`, then
`(M.obj c).Hdeg h q = ⊥` for all `c, h, q`. -/
theorem stagedFiltration_all_zero_Hdeg_eq_bot {ls : List (Multiset (ShiftLabel ι))}
    {M : P.LeftModule} (F : StagedFiltration L ls M) (hzero : ∀ m ∈ ls, m = 0)
    (c : P.Obj) (h q : ℤ) :
    (M.obj c).Hdeg h q = ⊥ := by
  have hsum : ls.sum = 0 := by
    clear F
    induction ls with
    | nil => rfl
    | cons m ms ih =>
      rw [List.sum_cons, hzero m List.mem_cons_self, zero_add]
      exact ih fun m' hm' => hzero m' (List.mem_cons_of_mem _ hm')
  have hF := F.simpleFiltration 0
  rw [hsum] at hF
  exact simpleFiltration_zero_Hdeg_eq_bot hF c h q

/-- Total factor count of a `StagedFiltration` is the sum of the stage cardinalities. -/
theorem stagedFiltration_card_sum (ls : List (Multiset (ShiftLabel ι))) :
    ls.sum.card = (ls.map Multiset.card).sum := by
  induction ls with
  | nil => simp
  | cons m ms ih => simp [List.sum_cons, ih]

/-- **Pillar 5 Package (`HeartStagedFiltrationPackage`):**
Bundles a cube-of-resolutions `StagedFiltration`, perverse sorting labels `SimpleLabels`,
the all-through width-drop cone map `u`, and an objectwise quasi-isomorphic target module
`M'` for graded cohomology transfer (Leaves 11 & 14). -/
structure HeartStagedFiltrationPackage (k : Type) [Field k] where
  /-- Ambient dg category `P`. -/
  P : DGCat k
  /-- Index type for simple objects. -/
  ι : Type
  /-- Decidable equality on simple indices. -/
  [decι : DecidableEq ι]
  /-- Simple object family `L : ι → P.Obj`. -/
  L : ι → P.Obj
  /-- Heart simple-label axioms (Proposition X:7.2(2)). -/
  S : P.SimpleLabels L
  /-- State index type for the cube of resolutions. -/
  σ : Type
  /-- Decidable equality on states. -/
  [decσ : DecidableEq σ]
  /-- List of cube states. -/
  states : List σ
  /-- Distinguished all-through state `s₀`. -/
  s₀ : σ
  /-- Factor multiset assigned to each state. -/
  fac : σ → Multiset (ShiftLabel ι)
  /-- Source object `X` of the representable left module. -/
  X : P.Obj
  /-- Top simple label `ν` occurring once in the all-through state. -/
  ν : ι
  /-- Lower-width remainder factors in the all-through state. -/
  rest : Multiset (ShiftLabel ι)
  /-- Width function on simple indices. -/
  w : ι → ℕ
  /-- Width function on cube states. -/
  width : σ → ℕ
  /-- Cube-of-resolutions hypotheses. -/
  hs : states.count s₀ = 1
  h₀ : fac s₀ = {(ν, 0, 0)} + rest
  hrest : ∀ x ∈ rest, w x.1 < w ν
  hfac : ∀ s ∈ states, s ≠ s₀ → ∀ x ∈ fac s, w x.1 ≤ width s
  hwidth : ∀ s ∈ states, s ≠ s₀ → width s < w ν
  /-- Staged filtration of `P.yoneda X`. -/
  F : StagedFiltration L (states.map fac) (P.yoneda X)
  /-- Closed bidegree-`(0, 0)` projection `u : X → L ν`. -/
  u : (P.Hom X (L ν)).V
  hu : (P.Hom X (L ν)).d u = 0
  hdeg : u ∈ (P.Hom X (L ν)).deg 0 0
  /-- Perverse lower bound `CohGE 0` on the fiber of `u`. -/
  hcoh : ∀ μ, ((LeftModule.cone ((P.yoneda X).ofElement (L ν) u hu hdeg)).obj (L μ)).CohGE 0
  /-- Quasi-isomorphic target module `M'` for graded transfer. -/
  M' : P.LeftModule
  /-- Objectwise quasi-isomorphism `(P.yoneda X).Hom M'`. -/
  ψ : (P.yoneda X).Hom M'
  /-- Proof that `ψ` is a quasi-isomorphism at every object `c`. -/
  hψ : ∀ c, (ψ.app c).QuasiIso

attribute [instance] HeartStagedFiltrationPackage.decι HeartStagedFiltrationPackage.decσ

namespace HeartStagedFiltrationPackage

variable {k : Type} [Field k]

/-- Combined summary of Pillar 5: cube-of-resolutions sorted width drop across `cone_ofElement`,
forward transport of `StagedFiltration` to `M'`, and graded transfer of `CohGE` / `CohHLE`. -/
theorem summary (H : HeartStagedFiltrationPackage k) (n : ℤ) :
    (∃ (l' : Multiset (ShiftLabel H.ι)) (e' : ℤ),
      SimpleFiltration H.L true l' e'
        (LeftModule.cone ((H.P.yoneda H.X).ofElement (H.L H.ν) H.u H.hu H.hdeg)) ∧
      ∀ x ∈ l', H.w x.1 < H.w H.ν) ∧
    StagedFiltration H.L (H.states.map H.fac) H.M' ∧
    ((∀ μ, ((H.P.yoneda H.X).obj (H.L μ)).CohGE n) ↔
      (∀ μ, (H.M'.obj (H.L μ)).CohGE n)) ∧
    ((∀ μ, ((H.P.yoneda H.X).obj (H.L μ)).CohHLE n) ↔
      (∀ μ, (H.M'.obj (H.L μ)).CohHLE n)) := by
  have hdrop := stagedFiltration_cube_cone_width_drop H.S H.states H.s₀ H.fac H.rest H.w H.width
    H.hs H.h₀ H.hrest H.hfac H.hwidth H.F H.u H.hu H.hdeg H.hcoh
  have htr := stagedFiltration_graded_transfer H.S H.ψ H.hψ H.F n
  exact ⟨hdrop, htr.1, htr.2.1, htr.2.2.1⟩

end HeartStagedFiltrationPackage

end StagedFiltrationCalculus

end HeartStagedFiltration

/-!
## Section 6: Master Grand-Unification Assembly (All 15 Leaves)
-/

section MasterAssembly

open CategoryTheory Finset Filter Real ExoticS4 ExoticS4.SkeinWidth ExoticS4.DGCat
open ExoticS4.Sewing TauCeti
open scoped ContDiff TensorProduct

/-- **Master Grand-Unification Structure (`SkeinWidthPackingAnnularComparisonMasterAssembly`):**
Unifies all five pillar packages spanning all fifteen leaves:
- Pillar 1 (`counting`): `DimensionCount`, `MatchingCount`, `Rematching`
- Pillar 2 (`packing`): `PackingAsymptotics`, `PackingCount`, `PackingTensors`
- Pillar 3 (`annular`): `AnnularCocenterComparison`, `AnnularComparisonData`,
  `PlanarHom.GradedTransfer`, `Lib.Annular.RadialVacuumCharts`
- Pillar 4 (`sewing`): `DetectionCapLift`, `PlanarHom.BlueEndpointMotion`,
  `Sewing.KnotCapBoundary`, `Sewing.KnotCapPairing`
- Pillar 5 (`heart`): `Heart.StagedFiltration`, `PlanarHom.GradedTransfer`

Moreover, the width counting sequences of Pillar 1 and Pillar 2 are coupled via `hD_eq`
(`packing.D = counting.D`) and `hC_eq` (`packing.C = counting.dimConst`), so the upper
dimension estimate from Pillar 1 directly caps the iterated packing growth exponent of
Pillar 2 in the master sandwich theorem. -/
structure SkeinWidthPackingAnnularComparisonMasterAssembly (k R : Type) [Field k] [CommRing R]
    [Invertible (2 : R)] [Algebra k R] (pig : Gl2.Pigments R)
    (hT : Transcendental k pig.teeVal) (p₁ p₂ nBraid : ℕ) where
  /-- Pillar 1: skein width counting, matching bounds, and rematching. -/
  counting : SkeinWidthCountingRematchingPackage
  /-- Pillar 2: packing tensors, copy counts, growth exponents, and periodicity. -/
  packing : SkeinWidthPackingAsymptoticsPackage
  /-- Coupling between Pillar 1 and Pillar 2: both bound the same width counting sequence `D`. -/
  hD_eq : packing.D = counting.D
  /-- Coupling between Pillar 1 and Pillar 2: Pillar 2 uses Pillar 1's explicit dimension
  constant `counting.dimConst`. -/
  hC_eq : packing.C = counting.dimConst
  /-- Pillar 3: annular comparison, cocenter bounds, graded transfer, and radial vacuum charts. -/
  annular : AnnularCocenterRadialPackage k R pig hT
  /-- Pillar 4: blue endpoint motion, detection cap lifts, and knot-cap sewing. -/
  sewing : BlueMotionCapSewingPackage k p₁ p₂ nBraid
  /-- Pillar 5: staged heart filtrations, perverse sorting, and graded transfer. -/
  heart : HeartStagedFiltrationPackage k

namespace SkeinWidthPackingAnnularComparisonMasterAssembly

variable {k R : Type} [Field k] [CommRing R] [Invertible (2 : R)] [Algebra k R]
  {pig : Gl2.Pigments R} {hT : Transcendental k pig.teeVal} {p₁ p₂ nBraid : ℕ}
  (M : SkeinWidthPackingAnnularComparisonMasterAssembly k R pig hT p₁ p₂ nBraid)

/-- **Flagship Theorem 1 (Skein width counting, rematching & packing sandwich —
Leaves 1, 2, 3, 4, 5, 6):**
Simultaneously establishes for the coupled width counting sequence `D = M.counting.D`:
1. The central binomial matching bound `Nat.card (Matching (M.counting.m n)) ≤
   (2 * M.counting.m n).choose (M.counting.m n) ≤ 4 ^ M.counting.m n`,
2. The rematching defect bound `card_ne ≤ 4 * rematchingDefect a b` and exact equality
   criterion `a.circleCount b = m ↔ a = b`,
3. The bar-composition bound `#(barCompositions B (N n)) ≤ 2 ^ (2 * N n + B)`,
4. The explicit Theorem F:7.1 dimension estimate
   `log (1 + D n) ≤ M.counting.dimConst * n² * log (2 + n)`,
5. The exponential copy-count bound at every iteration level `j`,
6. The two-sided growth-exponent sandwich
   `log b / log (b * L) ≤ limsup log log (2 + D m) / log m ≤ 2`,
7. Pairwise distinctness of connected-sum powers `m ↦ m • M.packing.x`. -/
theorem flagship_skein_width_counting_and_packing_sandwich (n j : ℕ) (hn : 1 ≤ n) :
    Nat.card (Matching (M.counting.m n)) ≤ (2 * M.counting.m n).choose (M.counting.m n) ∧
    (∀ a b : Matching (M.counting.m n),
      (Finset.univ.filter fun i => a.σ i ≠ b.σ i).card ≤ 4 * rematchingDefect a b ∧
      (a.circleCount b = M.counting.m n ↔ a = b)) ∧
    #(barCompositions M.counting.B (M.counting.N n)) ≤
      2 ^ (2 * M.counting.N n + M.counting.B) ∧
    Real.log (1 + M.counting.D n) ≤ M.counting.dimConst * n ^ 2 * Real.log (2 + n) ∧
    (#{i : Fin (M.packing.b ^ j) |
        M.packing.areas j i ≤ M.packing.A₀ * (M.packing.b * M.packing.L) ^ j} : ℝ) + 1 ≤
      Real.exp (M.counting.dimConst *
        ⌊M.packing.C' * (M.packing.A₀ * (M.packing.b * M.packing.L) ^ j)⌋₊ ^ 2 *
        Real.log (2 + ⌊M.packing.C' * (M.packing.A₀ * (M.packing.b * M.packing.L) ^ j)⌋₊)) ∧
    ((Real.log M.packing.b / Real.log (M.packing.b * M.packing.L) : ℝ) : EReal) ≤
      Filter.limsup (fun m : ℕ => ((Real.log (Real.log (2 + M.counting.D m)) /
        Real.log m : ℝ) : EReal)) Filter.atTop ∧
    Filter.limsup (fun m : ℕ => ((Real.log (Real.log (2 + M.counting.D m)) /
      Real.log m : ℝ) : EReal)) Filter.atTop ≤ (2 : EReal) ∧
    Function.Injective (fun m : ℕ => m • M.packing.x) := by
  have h1 := M.counting.summary n hn
  have h2 := M.packing.summary j
  have hsand1 : ((Real.log M.packing.b / Real.log (M.packing.b * M.packing.L) : ℝ) : EReal) ≤
      Filter.limsup (fun m : ℕ => ((Real.log (Real.log (2 + M.counting.D m)) /
        Real.log m : ℝ) : EReal)) Filter.atTop := by
    simpa only [M.hD_eq] using h2.1
  have hsand2 : Filter.limsup (fun m : ℕ => ((Real.log (Real.log (2 + M.counting.D m)) /
      Real.log m : ℝ) : EReal)) Filter.atTop ≤ (2 : EReal) := by
    simpa only [M.hD_eq] using h2.2.1
  have hcopy := h2.2.2.1
  rw [M.hC_eq] at hcopy
  exact ⟨h1.1, fun a b => ⟨h1.2.1 a b, circleCount_eq_self_iff a b⟩, h1.2.2.1, h1.2.2.2,
    hcopy, hsand1, hsand2, h2.2.2.2⟩

/-- **Flagship Theorem 2 (Annular comparison, matching rank, cocenter exhaustion & radial
vacuum charts — Leaves 2, 6, 7, 8, 11, 15):**
Simultaneously establishes:
1. Finite-dimensionality and explicit matching bound `finrank ≤ 8 ^ m` (and `≤ (2m).choose m`
   at `q = 0`) for the degree-zero annular Hom space via `AnnularComparison.closure_span`,
2. Incompatible winding vanishing `Hdeg h q = ⊥` whenever `coreWinding W₁ ≠ coreWinding W₂`,
3. `IsIso M.annular.ι` and exact multiplicity equality
   `finrank k (power e ⟶ Adj) = halfCount (2 * e) 2`,
4. Bidegree `finrank` preservation across `MeridionalCut.collarEquiv`,
5. Represented vacuum test subsingleton equivalence for `M.annular.defect`. -/
theorem flagship_annular_cocenter_radial_and_matching_rank
    (W₁ W₂ : List Bool) (m : ℕ) (hm : W₁.length + W₂.length = 2 * m)
    (hw : coreWinding W₁ = coreWinding W₂) (q : ℤ) (e : ℕ)
    (X : M.annular.defect.coordinates.Compact) :
    Module.Finite k ↥((M.annular.A.Ann.Hom (M.annular.A.core W₁) (M.annular.A.core W₂)).Hdeg 0 q) ∧
    Module.finrank k ↥((M.annular.A.Ann.Hom (M.annular.A.core W₁)
      (M.annular.A.core W₂)).Hdeg 0 q) ≤ 8 ^ m ∧
    Module.finrank k ↥((M.annular.A.Ann.Hom (M.annular.A.core W₁)
      (M.annular.A.core W₂)).Hdeg 0 0) ≤ (2 * m).choose m ∧
    (∀ U₁ U₂ : List Bool, coreWinding U₁ ≠ coreWinding U₂ → ∀ h' q',
      (M.annular.A.Ann.Hom (M.annular.A.core U₁) (M.annular.A.core U₂)).Hdeg h' q' = ⊥) ∧
    IsIso M.annular.ι ∧
    Module.finrank k (M.annular.power e ⟶ M.annular.Adj) = halfCount (2 * e) 2 ∧
    Module.finrank k ↥((DGCat.barTensor (M.annular.J.coyoneda M.annular.zCollar)
      (M.annular.J.yoneda M.annular.xCollar)).Hdeg 0 q) =
      Module.finrank k ↥(M.annular.YCollar.Hdeg 0 q) ∧
    (Subsingleton (M.annular.defect.L.obj X ⟶
        M.annular.CDefect.derivedRepresentable M.annular.oneDefect) ↔
      (M.annular.CDefect.Hom (M.annular.defect.realization X).1
        M.annular.oneDefect).Hdeg 0 0 = ⊥) := by
  have h3 := M.annular.summary W₁ W₂ m hm hw q e X
  exact ⟨h3.1, h3.2.1, annularComparison_Hdeg_zero_zero_le_choose M.annular.comp W₁ W₂ m hm hw,
    fun U₁ U₂ hne h' q' => annularComparison_incompatible_Hdeg M.annular.comp hne h' q',
    h3.2.2.1, h3.2.2.2.1, h3.2.2.2.2.1, h3.2.2.2.2.2⟩

/-- **Flagship Theorem 3 (Blue endpoint motion, detection cap lifts, knot-cap sewing &
staged heart filtrations — Leaves 9, 10, 11, 12, 13, 14):**
Simultaneously establishes:
1. Smooth `C^∞` braid word realization of `M.sewing.perm` on `nBraid + 1` blue endpoints,
2. Unconditional length-zero bar-class identity for `M.sewing.eval.torusClass (M.sewing.K.cap 0) j`
   and disjointness of the polygon pairs surface from the nonpositive cut region,
3. Vacuum evaluation of `knotCapPairFromBoundary` on a marked double pair,
4. Cube-of-resolutions perverse-sorted width drop across `cone_ofElement`,
5. Forward transport of `StagedFiltration` and graded `CohGE`/`CohHLE` transfer along
   `M.heart.ψ`. -/
theorem flagship_blue_motion_cap_lift_sewing_and_staged_heart (j : ℕ) (nDeg : ℤ)
    (a : M.sewing.T.Obj) (idx : M.sewing.J.Obj)
    (y : (M.sewing.Q.obj idx M.sewing.bVac).V) (x : (M.sewing.P.obj a idx).V) :
    (∃ w : List (Gl2.Tangle.BraidLetter (Fin nBraid)),
      ContDiff ℝ ∞ (fun p : ℝ × ℂ => Gl2.Tangle.BraidLetter.wordMotion w p.1 p.2) ∧
      ∀ t, (w.length : ℝ) ≤ t → ∀ i,
        Gl2.Tangle.BraidLetter.wordMotion w t (Gl2.Tangle.BraidLetter.slot i) =
          Gl2.Tangle.BraidLetter.slot (M.sewing.perm i)) ∧
    M.sewing.eval.torusClass (M.sewing.K.cap 0) j =
      DGCat.barClass M.sewing.eval.capPos M.sewing.eval.capNeg M.sewing.eval.face.vacObj
        (M.sewing.eval.torusPos (M.sewing.K.cap 0) (M.sewing.K.cap_pos 0) j) M.sewing.eval.emptyNeg
        (M.sewing.eval.torusPos_closed (M.sewing.K.cap 0) (M.sewing.K.cap_pos 0) j)
        M.sewing.eval.emptyNeg_closed M.sewing.eval.emptyNeg_deg ∧
    Disjoint (M.sewing.K.polygonPairs M.sewing.L j).surface.carrier
      {z : M.sewing.K.X | M.sewing.K.cutY.f z ≤ 0} ∧
    ((knotCapPairFromBoundary M.sewing.F M.sewing.G (M.sewing.F.obj M.sewing.bVac)
        M.sewing.read M.sewing.positive).app a).f
        ((barPair M.sewing.M ((M.sewing.P.tensor M.sewing.Q).left a) M.sewing.bVac).f
          (M.sewing.mVac ⊗ₜ[k]
            (barPair (M.sewing.Q.right M.sewing.bVac) (M.sewing.P.left a) idx).f (y ⊗ₜ[k] x))) =
      (M.sewing.read.read a M.sewing.bVac idx).f (y ⊗ₜ[k] x) ∧
    (∃ (l' : Multiset (ShiftLabel M.heart.ι)) (e' : ℤ),
      SimpleFiltration M.heart.L true l' e'
        (LeftModule.cone ((M.heart.P.yoneda M.heart.X).ofElement (M.heart.L M.heart.ν)
          M.heart.u M.heart.hu M.heart.hdeg)) ∧
      ∀ t ∈ l', M.heart.w t.1 < M.heart.w M.heart.ν) ∧
    StagedFiltration M.heart.L (M.heart.states.map M.heart.fac) M.heart.M' ∧
    ((∀ μ, ((M.heart.P.yoneda M.heart.X).obj (M.heart.L μ)).CohGE nDeg) ↔
      (∀ μ, (M.heart.M'.obj (M.heart.L μ)).CohGE nDeg)) := by
  have h4 := M.sewing.summary j a idx y x
  have h5 := M.heart.summary nDeg
  exact ⟨h4.1, h4.2.1, h4.2.2.1, h4.2.2.2, h5.1, h5.2.1, h5.2.2.1⟩

/-- **Master Unified Theorem (all 15 leaves):**
Combines Flagship Theorems 1, 2, and 3 into one end-to-end verification simultaneously
exercising all fifteen leaves across `Paper.SkeinWidth`, `Paper.PlanarHom`, `Paper.Sewing`,
`Paper.Heart`, top-level `Paper`, and `Lib.Annular`. -/
theorem full_unified_master_theorem (n j e : ℕ) (hn : 1 ≤ n)
    (W₁ W₂ : List Bool) (m : ℕ) (hm : W₁.length + W₂.length = 2 * m)
    (hw : coreWinding W₁ = coreWinding W₂) (q nDeg : ℤ)
    (X : M.annular.defect.coordinates.Compact)
    (a : M.sewing.T.Obj) (idx : M.sewing.J.Obj)
    (y : (M.sewing.Q.obj idx M.sewing.bVac).V) (x : (M.sewing.P.obj a idx).V) :
    Real.log (1 + M.counting.D n) ≤ M.counting.dimConst * n ^ 2 * Real.log (2 + n) ∧
    ((Real.log M.packing.b / Real.log (M.packing.b * M.packing.L) : ℝ) : EReal) ≤
      Filter.limsup (fun r : ℕ => ((Real.log (Real.log (2 + M.counting.D r)) /
        Real.log r : ℝ) : EReal)) Filter.atTop ∧
    Filter.limsup (fun r : ℕ => ((Real.log (Real.log (2 + M.counting.D r)) /
      Real.log r : ℝ) : EReal)) Filter.atTop ≤ (2 : EReal) ∧
    Function.Injective (fun r : ℕ => r • M.packing.x) ∧
    Module.finrank k ↥((M.annular.A.Ann.Hom (M.annular.A.core W₁)
      (M.annular.A.core W₂)).Hdeg 0 q) ≤ 8 ^ m ∧
    IsIso M.annular.ι ∧
    Module.finrank k (M.annular.power e ⟶ M.annular.Adj) = halfCount (2 * e) 2 ∧
    (Subsingleton (M.annular.defect.L.obj X ⟶
        M.annular.CDefect.derivedRepresentable M.annular.oneDefect) ↔
      (M.annular.CDefect.Hom (M.annular.defect.realization X).1
        M.annular.oneDefect).Hdeg 0 0 = ⊥) ∧
    M.sewing.eval.torusClass (M.sewing.K.cap 0) j =
      DGCat.barClass M.sewing.eval.capPos M.sewing.eval.capNeg M.sewing.eval.face.vacObj
        (M.sewing.eval.torusPos (M.sewing.K.cap 0) (M.sewing.K.cap_pos 0) j) M.sewing.eval.emptyNeg
        (M.sewing.eval.torusPos_closed (M.sewing.K.cap 0) (M.sewing.K.cap_pos 0) j)
        M.sewing.eval.emptyNeg_closed M.sewing.eval.emptyNeg_deg ∧
    ((knotCapPairFromBoundary M.sewing.F M.sewing.G (M.sewing.F.obj M.sewing.bVac)
        M.sewing.read M.sewing.positive).app a).f
        ((barPair M.sewing.M ((M.sewing.P.tensor M.sewing.Q).left a) M.sewing.bVac).f
          (M.sewing.mVac ⊗ₜ[k]
            (barPair (M.sewing.Q.right M.sewing.bVac) (M.sewing.P.left a) idx).f (y ⊗ₜ[k] x))) =
      (M.sewing.read.read a M.sewing.bVac idx).f (y ⊗ₜ[k] x) ∧
    (∃ (l' : Multiset (ShiftLabel M.heart.ι)) (e' : ℤ),
      SimpleFiltration M.heart.L true l' e'
        (LeftModule.cone ((M.heart.P.yoneda M.heart.X).ofElement (M.heart.L M.heart.ν)
          M.heart.u M.heart.hu M.heart.hdeg)) ∧
      ∀ t ∈ l', M.heart.w t.1 < M.heart.w M.heart.ν) := by
  have f1 := M.flagship_skein_width_counting_and_packing_sandwich n j hn
  have f2 := M.flagship_annular_cocenter_radial_and_matching_rank W₁ W₂ m hm hw q e X
  have f3 := M.flagship_blue_motion_cap_lift_sewing_and_staged_heart j nDeg a idx y x
  exact ⟨f1.2.2.2.1, f1.2.2.2.2.2.1, f1.2.2.2.2.2.2.1, f1.2.2.2.2.2.2.2,
    f2.2.1, f2.2.2.2.2.1, f2.2.2.2.2.2.1, f2.2.2.2.2.2.2.2,
    f3.2.1, f3.2.2.2.1, f3.2.2.2.2.1⟩

end SkeinWidthPackingAnnularComparisonMasterAssembly

end MasterAssembly

end ExoticS4.Paper.SkeinWidth.SkeinWidthPackingAnnularComparisonAssembly
