/-
Unified Paper X / Paper F assembly of neutral sewing interface & slot charges, rooted
neutral projection, torsion sign actions, match-lattice kernels, Proposition 5.2 charge
torsion (page, polygon, Γ, structure & multi-recipient gradings), and marked-cut sewing
width parity, tuple indexing, and product localization.
-/
module

public import ExoticS4.Paper.NeutralSewing.InterfaceCharge
public import ExoticS4.Paper.NeutralSewing.Projection
public import ExoticS4.Paper.NeutralSewing.SignCharge
public import ExoticS4.Paper.NeutralSewing.SlotCharge
public import ExoticS4.Paper.ChargeRecipients
public import ExoticS4.Paper.ChargeStructure
public import ExoticS4.Paper.ChargeTorsion
public import ExoticS4.Paper.GammaTorsion
public import ExoticS4.Paper.MatchLattice
public import ExoticS4.Paper.PageChargeTorsion
public import ExoticS4.Paper.PageTorsionSum
public import ExoticS4.Paper.SewingWidth
public import ExoticS4.Paper.SewingWidthParity
public import ExoticS4.Paper.SewingWidthProduct
public import ExoticS4.Paper.SewingWidthTuple

/-!
# Charge torsion, neutral sewing & marked-cut sewing width assembly

This module unifies fifteen Paper-layer modules of Paper X and Paper F—sweeping 100% of
the remaining `ExoticS4.Paper.NeutralSewing` leaves together with the complete
Proposition 5.2 charge-group torsion pipeline and the marked-cut sewing-width package—into
five cohesive cross-leaf pillars and one master assembly interface:

1. **Slot relations, sewn interface charges & match-lattice kernel
   (`SlotInterfaceMatchKernelPackage`):**
   Unifies `NeutralSewing.SlotCharge`, `NeutralSewing.InterfaceCharge`, and
   `MatchLattice`. Establishes the full absorption calculus for `leftFace`/`rightFace`
   and `Interface.absorb`, explicit detection on the physical slot `0|6`, the exact
   sequence `0 → (Match → EvenCharge) → I.MatchCharge M → I.IncidenceCharge → 0`,
   injectivity of `forgetMatches` on the torsion subgroup, finite generation of `C₀`,
   `B_Y`, `B_YM`, and `SewingCharge`, free-lattice quotient exactness for `MatchLattice`,
   and the direct instantiation bridging `Interface` into `MatchLattice`.

2. **Rooted sewing models, neutral projection & torsion sign actions
   (`RootedNeutralSignPackage`):**
   Unifies `NeutralSewing.InterfaceCharge`, `NeutralSewing.Projection`, and
   `NeutralSewing.SignCharge`. Proves idempotence and cohomology projection laws for
   `zeroProject`, functoriality of `fixedSubcomplex`, chain-level and cohomology-level
   retraction of `inclNeutral` by `projectNeutral`, idempotent direct-sum splitting of
   unrooted cohomology, quasi-isomorphism of every involutive sign generator, involutive
   commuting `signTorsionEquiv` actions on `AddCommGroup.torsion M.Charge`, and finite
   generation plus free-plus-torsion structure of `M.Charge`.

3. **Page charge torsion, three-page sum & polygon match torsion
   (`PageAndMatchTorsionPackage`):**
   Unifies `PageChargeTorsion`, `PageTorsionSum`, and `ChargeTorsion`. Proves incidence
   independence of `torsionParity`, the exact two-element `{0, oddClass}` classification
   and free-plus-`ℤ/2` structure of a single connected page `G.B`, explicit three-basis
   `(ℤ/2)³` classification and order `8` for `PageSum`, unimodular polygon transport
   identities and the explicit four-element `(ℤ/2)²` classification of both
   `MatchChargeTorsion` and `SlotChargeGroup`.

4. **Proposition 5.2 assembly (`Γ`), abelian group structure & multi-recipient tensor
   gradings (`GammaStructureRecipientsPackage`):**
   Unifies `GammaTorsion`, `ChargeStructure`, and `ChargeRecipients` with the page and
   match torsion modules. Proves the complete structure decomposition
   `Γ ≃+ (Fin r → ℤ) × (Fin 5 → ZMod 2)`, cardinality factorization `32 = 8 * 4 = 2^5`,
   elementary abelian exponent-2 and negation-invariance identities, general free-plus-
   cyclic-torsion splitting, zero-degree idempotent factorization on two-factor and
   finite-family graded tensor products, and the `m`-recipient torsion isomorphism
   `Γ^m_tors ≃+ (Fin m → Fin 5 → ZMod 2)` of order `32^m = 2^(5m)`.

5. **Marked-cut sewing width, even parity, tuple indexing & product localization
   (`MarkedSewingWidthPackage`):**
   Unifies `SewingWidth`, `SewingWidthParity`, `SewingWidthTuple`, and
   `SewingWidthProduct`. Proves empty-tuple disjointness and cohomology pairing
   compatibility, derived cap tensor comparison, per-site and total even parity yielding
   the sharp `0` vs `≥ 2` dichotomy, odd-step diagonal cofiber acyclicity, even-width
   deficits (`widthTuple old i + 2 ≤ widthTuple new i`) at earlier indices, common `≥ 2`
   positive sites at non-acyclic tuple steps, signed four-face leading-factor unitness
   and local nilpotence, and empty localized support on mixed old/new Homs.

6. **Master Assembly (`ChargeTorsionNeutralSewingWidthMasterAssembly`):**
   Bundles all five pillar packages and establishes flagship cross-leaf theorems
   simultaneously uniting all fifteen Paper-layer modules.
-/

@[expose] public noncomputable section

namespace ExoticS4.Paper.ChargeTorsionNeutralSewingWidthAssembly

/-!
## Section 1: Slot relations, sewn interface charges & match-lattice kernel
-/

section SlotInterfaceMatchKernel

open ExoticS4 ExoticS4.NeutralSewing ExoticS4.MatchLattice

section OneSlotCalculus

variable (left right : EvenCharge →+ ℤ)

/-- Left absorption of the zero charge leaves slot data unchanged (X l.2887–2898). -/
theorem leftFace_zero (n : SlotData) : leftFace left n 0 = n := by
  simp [leftFace]

/-- Right absorption of the zero charge leaves slot data unchanged (X l.2887–2898). -/
theorem rightFace_zero (n : SlotData) : rightFace right n 0 = n := by
  simp [rightFace]

/-- Consecutive left absorptions add their even charges (X l.2887–2898). -/
theorem leftFace_add (n : SlotData) (v w : EvenCharge) :
    leftFace left (leftFace left n v) w = leftFace left n (v + w) := by
  ext <;> simp [leftFace, map_add, add_assoc]

/-- Consecutive right absorptions add their even charges (X l.2887–2898). -/
theorem rightFace_add (n : SlotData) (v w : EvenCharge) :
    rightFace right (rightFace right n v) w = rightFace right n (v + w) := by
  ext <;> simp [rightFace, map_add, add_assoc]

/-- Left absorptions commute with each other (X l.2887–2898). -/
theorem leftFace_comm (n : SlotData) (v w : EvenCharge) :
    leftFace left (leftFace left n v) w = leftFace left (leftFace left n w) v := by
  rw [leftFace_add, leftFace_add, add_comm]

/-- Right absorptions commute with each other (X l.2887–2898). -/
theorem rightFace_comm (n : SlotData) (v w : EvenCharge) :
    rightFace right (rightFace right n v) w = rightFace right (rightFace right n w) v := by
  rw [rightFace_add, rightFace_add, add_comm]

/-- Left and right absorptions commute on any slot data (X l.2887–2898). -/
theorem leftFace_rightFace_comm (n : SlotData) (v w : EvenCharge) :
    leftFace left (rightFace right n w) v = rightFace right (leftFace left n v) w := by
  ext <;> simp [leftFace, rightFace, add_right_comm]

/-- Subtracting a right absorption from a left absorption recovers the slot relation
(X l.2770–2774). -/
theorem leftFace_sub_rightFace (n : SlotData) (v : EvenCharge) :
    leftFace left n v - rightFace right n v = slotRelation left right v := by
  simp [leftFace, rightFace, slotRelation, add_sub_add_left_eq_sub, Prod.sub_def]

/-- Left absorption of `v` followed by left absorption of `-v` returns to `n`. -/
theorem leftFace_neg_cancel (n : SlotData) (v : EvenCharge) :
    leftFace left (leftFace left n v) (-v) = n := by
  rw [leftFace_add, add_neg_cancel, leftFace_zero]

/-- Right absorption of `v` followed by right absorption of `-v` returns to `n`. -/
theorem rightFace_neg_cancel (n : SlotData) (v : EvenCharge) :
    rightFace right (rightFace right n v) (-v) = n := by
  rw [rightFace_add, add_neg_cancel, rightFace_zero]

/-- Two slot data differing by a single slot relation have equal classes in `SlotCharge`. -/
theorem slotCharge_mk_add_slotRelation (n : SlotData) (v : EvenCharge) :
    (QuotientAddGroup.mk' (slotRelation left right).range) (n + slotRelation left right v) =
      (QuotientAddGroup.mk' (slotRelation left right).range) n := by
  have hz : (QuotientAddGroup.mk' (slotRelation left right).range)
      (slotRelation left right v) = 0 :=
    (QuotientAddGroup.eq_zero_iff _).mpr ⟨v, rfl⟩
  rw [map_add, hz, add_zero]

/-- In `SlotCharge`, absorbing `v` on the left and `w` on the right agrees with absorbing
`v + w` on the left (X l.2887–2898). -/
theorem faces_same_charge_mixed (n : SlotData) (v w : EvenCharge) :
    (QuotientAddGroup.mk' (slotRelation left right).range)
        (leftFace left (rightFace right n w) v) =
      (QuotientAddGroup.mk' (slotRelation left right).range) (leftFace left n (v + w)) := by
  rw [leftFace_rightFace_comm, ← faces_same_charge left right, leftFace_add]

/-- The slot relation map is injective whenever the left and right offset functionals jointly
detect all even charges (X l.2786–2789). -/
theorem slotRelation_injective_of_detect
    (detect : ∀ v, left v = 0 → right v = 0 → v = 0) :
    Function.Injective (slotRelation left right) := by
  rw [injective_iff_map_eq_zero]
  intro v hv
  exact detect v (congrArg Prod.fst hv)
    (neg_eq_zero.mp (congrArg (fun x : SlotData => x.2.1) hv))

/-- Pure match inclusion into the one-slot quotient `SlotCharge` (X l.2767–2789). -/
def slotPureMatchInclusion :
    (EvenCharge × EvenCharge) →+ SlotCharge left right :=
  (QuotientAddGroup.mk' (slotRelation left right).range).comp
    { toFun := fun p => (0, 0, p.1, p.2)
      map_zero' := rfl
      map_add' := fun _ _ => by ext <;> simp }

/-- Pure match inclusion is injective when the two offset functionals detect all slot charges
(X l.2786–2789). -/
theorem slotPureMatchInclusion_injective
    (detect : ∀ v, left v = 0 → right v = 0 → v = 0) :
    Function.Injective (slotPureMatchInclusion left right) := by
  rw [injective_iff_map_eq_zero]
  rintro ⟨a, b⟩ h
  obtain ⟨ha, hb⟩ := (match_class_eq_zero_iff left right detect a b).mp h
  exact Prod.ext ha hb

/-- One-slot incidence quotient obtained by forgetting the two match coordinates
(X l.2767–2787). -/
abbrev SlotIncidenceQuotient (left right : EvenCharge →+ ℤ) :=
  (ℤ × ℤ) ⧸ (left.prod (-right)).range

/-- Forgetting the two match coordinates on a single slot (X l.2786–2787). -/
def slotForgetMatches :
    SlotCharge left right →+ SlotIncidenceQuotient left right :=
  QuotientAddGroup.lift _
    ((QuotientAddGroup.mk' (left.prod (-right)).range).comp
      { toFun := fun x : SlotData => (x.1, x.2.1)
        map_zero' := rfl
        map_add' := fun _ _ => rfl })
    (by
      rintro _ ⟨v, rfl⟩
      exact (QuotientAddGroup.eq_zero_iff _).mpr ⟨v, rfl⟩)

/-- Forgetting match coordinates on a single slot is surjective (X l.2786–2787). -/
theorem slotForgetMatches_surjective :
    Function.Surjective (slotForgetMatches left right) := by
  intro q
  obtain ⟨⟨a, b⟩, rfl⟩ := QuotientAddGroup.mk'_surjective _ q
  exact ⟨QuotientAddGroup.mk' _ (a, b, 0, 0), rfl⟩

/-- The kernel of forgetting matches on a single slot equals the range of pure match inclusion
(X l.2786–2789). -/
theorem range_slotPureMatchInclusion :
    (slotPureMatchInclusion left right).range = (slotForgetMatches left right).ker := by
  ext q
  obtain ⟨⟨i, j, a, b⟩, rfl⟩ := QuotientAddGroup.mk'_surjective _ q
  constructor
  · rintro ⟨⟨a', b'⟩, h⟩
    rw [← h]
    exact map_zero (QuotientAddGroup.mk' _)
  · intro hq
    obtain ⟨v, hv⟩ := (QuotientAddGroup.eq_zero_iff _).mp hq
    have hi : left v = i := congrArg Prod.fst hv
    have hj : -right v = j := congrArg Prod.snd hv
    refine ⟨(a - v, b + v), ?_⟩
    apply QuotientAddGroup.eq_iff_sub_mem.mpr
    refine ⟨-v, ?_⟩
    simp [slotRelation, hi, hj, sub_eq_add_neg]

/-- On the physical slot `0|6`, `seamZeroOffset` and `seamSixOffset` jointly detect every
even charge (X l.535–539, 583–590). -/
theorem seamZeroSix_detect :
    ∀ v : EvenCharge, seamZeroOffset v = 0 → seamSixOffset v = 0 → v = 0 := by
  rintro ⟨u, w⟩ hu hw
  exact Prod.ext hu hw

/-- On the physical slot `0|6`, the slot relation map is injective (X l.2786–2789). -/
theorem seamZeroSix_slotRelation_injective :
    Function.Injective (slotRelation seamZeroOffset seamSixOffset) :=
  slotRelation_injective_of_detect seamZeroOffset seamSixOffset seamZeroSix_detect

/-- On the physical slot `0|6`, a pure match class vanishes iff both match entries vanish
(X l.2786–2789). -/
theorem seamZeroSix_match_class_eq_zero_iff (a b : EvenCharge) :
    (QuotientAddGroup.mk' (slotRelation seamZeroOffset seamSixOffset).range) (0, 0, a, b) = 0 ↔
      a = 0 ∧ b = 0 :=
  match_class_eq_zero_iff seamZeroOffset seamSixOffset seamZeroSix_detect a b

/-- Generalization of `seamZeroSix_fiber_faces`: for any vertical fiber charge `(0, w)`,
left absorption cancels `(0, 0, -(0, w), 0)` to zero, while right absorption leaves a
nonzero vector whenever `w ≠ 0` yet retains zero quotient charge (X l.2881–2898). -/
theorem seamZeroSix_general_fiber_faces (w : ℤ) (hw : w ≠ 0) :
    let v : EvenCharge := (0, w)
    let n : SlotData := (0, 0, -v, 0)
    leftFace seamZeroOffset n v = 0 ∧
      rightFace seamSixOffset n v ≠ 0 ∧
      (QuotientAddGroup.mk' (slotRelation seamZeroOffset seamSixOffset).range)
        (rightFace seamSixOffset n v) = 0 := by
  dsimp only
  have hleft : leftFace seamZeroOffset (0, 0, -(0, w), 0) (0, w) = 0 := by
    ext <;> simp [leftFace, seamZeroOffset]
  have hright : rightFace seamSixOffset (0, 0, -(0, w), 0) (0, w) ≠ 0 := by
    intro h
    have h2 : w = 0 := by
      have := congrArg (fun x : SlotData => x.2.1) h
      simpa [rightFace, seamSixOffset] using this
    exact hw h2
  exact ⟨hleft, hright, (faces_same_charge seamZeroOffset seamSixOffset _ _).symm.trans
    (by simp only [hleft, map_zero])⟩

end OneSlotCalculus

section MultiSlotInterface

variable {Slot Piece Match : Type} (I : Interface Slot Piece)

/-- Every tuple with all even entries belongs to the incidence subgroup `I.offsets`
(X l.2697–2699). -/
theorem even_mem_offsets {n : Slot × Bool → ℤ} (he : ∀ l, Even (n l)) :
    n ∈ I.offsets := by
  intro l l' _
  obtain ⟨a, ha⟩ := he l
  obtain ⟨b, hb⟩ := he l'
  have ha' : n l = 2 * a := by omega
  have hb' : n l' = 2 * b := by omega
  rw [ha', hb']
  simp [show (2 : ZMod 2) = 0 from by decide]

/-- Doubling any integer tuple lands in `I.offsets` (X l.2697–2699). -/
theorem two_smul_mem_offsets (n : Slot × Bool → ℤ) : (2 : ℤ) • n ∈ I.offsets :=
  even_mem_offsets I fun l => ⟨n l, by simp [two_mul]⟩

/-- The parity at any two banks on the same piece agrees for every element of `I.offsets`. -/
theorem offsets_parity_eq (n : I.offsets) {l l' : Slot × Bool} (h : I.piece l = I.piece l') :
    (n.val l : ZMod 2) = (n.val l' : ZMod 2) :=
  n.property l l' h

/-- The relation coordinate vanishes at the zero charge tuple. -/
theorem relationCoordinate_zero (l : Slot × Bool) :
    I.relationCoordinate 0 l = 0 := by
  rcases l with ⟨s, b⟩
  cases b <;> simp [Interface.relationCoordinate]

/-- The relation coordinate is additive in the slot charge tuple. -/
theorem relationCoordinate_add (v w : Slot → EvenCharge) (l : Slot × Bool) :
    I.relationCoordinate (v + w) l =
      I.relationCoordinate v l + I.relationCoordinate w l := by
  rcases l with ⟨s, b⟩
  cases b
  · simp [Interface.relationCoordinate, mul_add]
  · simp [Interface.relationCoordinate, mul_add]; ring

/-- Negating the slot charge tuple negates every relation coordinate. -/
theorem relationCoordinate_neg (v : Slot → EvenCharge) (l : Slot × Bool) :
    I.relationCoordinate (-v) l = -I.relationCoordinate v l := by
  rcases l with ⟨s, b⟩
  cases b <;> simp [Interface.relationCoordinate]

/-- Every relation coordinate is even (X l.2703–2709). -/
theorem relationCoordinate_even (v : Slot → EvenCharge) (l : Slot × Bool) :
    Even (I.relationCoordinate v l) := by
  rcases l with ⟨s, b⟩
  cases b <;> simp [Interface.relationCoordinate]

/-- Under axis independence, `I.incidenceRelation` is injective (X l.2786–2789). -/
theorem incidenceRelation_injective
    (detect : ∀ s v, I.offset s false v = 0 → I.offset s true v = 0 → v = 0) :
    Function.Injective I.incidenceRelation := by
  rw [injective_iff_map_eq_zero]
  exact fun v hv => I.incidenceRelation_eq_zero detect hv

variable (M : Interface.MatchMarks Slot Match)

/-- Absorbing zero at any bank produces the zero pair in `I.offsets × (Match → EvenCharge)`. -/
theorem absorb_zero (s : Slot) (side : Bool) : I.absorb M s side 0 = 0 := by
  classical
  apply Prod.ext
  · apply Subtype.ext
    funext l
    simp [Interface.absorb]
  · funext m
    simp [Interface.absorb]

/-- Absorbing a sum at a fixed bank equals the sum of the two absorptions (X l.2887–2892). -/
theorem absorb_add (s : Slot) (side : Bool) (v w : EvenCharge) :
    I.absorb M s side (v + w) = I.absorb M s side v + I.absorb M s side w := by
  classical
  apply Prod.ext
  · apply Subtype.ext
    funext l
    change (if l = (s, side) then 2 * I.offset s side (v + w) else 0) =
      (if l = (s, side) then 2 * I.offset s side v else 0) +
      (if l = (s, side) then 2 * I.offset s side w else 0)
    split_ifs <;> simp [map_add, mul_add]
  · funext m
    change (if (if side then M.next s else M.previous s) = m then v + w else 0) =
      (if (if side then M.next s else M.previous s) = m then v else 0) +
      (if (if side then M.next s else M.previous s) = m then w else 0)
    split_ifs <;> simp

/-- Negating the charge negates the absorption vector at any bank. -/
theorem absorb_neg (s : Slot) (side : Bool) (v : EvenCharge) :
    I.absorb M s side (-v) = -I.absorb M s side v := by
  classical
  apply Prod.ext
  · apply Subtype.ext
    funext l
    change (if l = (s, side) then 2 * I.offset s side (-v) else 0) =
      -(if l = (s, side) then 2 * I.offset s side v else 0)
    split_ifs <;> simp
  · funext m
    change (if (if side then M.next s else M.previous s) = m then -v else 0) =
      -(if (if side then M.next s else M.previous s) = m then v else 0)
    split_ifs <;> simp

variable [Fintype Slot]

/-- Absorption of a charge at either bank gives the same class in `I.MatchCharge M`,
starting from the zero element (X l.2895–2905). -/
theorem absorb_same_charge_zero (s : Slot) (v : EvenCharge) :
    (QuotientAddGroup.mk' (I.jointRelation M).range) (I.absorb M s false v) =
      (QuotientAddGroup.mk' (I.jointRelation M).range) (I.absorb M s true v) := by
  simpa using I.absorb_same_charge M 0 s v

/-- Iterated bank swaps along any finite list of `(slot, charge)` pairs preserve the total
exterior charge class in `I.MatchCharge M` (X l.2895–2905). -/
theorem absorb_list_same_charge (n : I.offsets × (Match → EvenCharge))
    (L : List (Slot × EvenCharge)) :
    (QuotientAddGroup.mk' (I.jointRelation M).range)
        (n + (L.map fun p => I.absorb M p.1 false p.2).sum) =
      (QuotientAddGroup.mk' (I.jointRelation M).range)
        (n + (L.map fun p => I.absorb M p.1 true p.2).sum) := by
  induction L with
  | nil => rfl
  | cons hd tl ih =>
    simp only [List.map_cons, List.sum_cons, map_add] at ih ⊢
    rw [← add_assoc, add_comm ((QuotientAddGroup.mk' _) n), add_assoc, ih,
      absorb_same_charge_zero I M hd.1 hd.2, ← add_assoc,
      add_comm ((QuotientAddGroup.mk' _) (I.absorb M hd.1 true hd.2)), add_assoc]

/-- Applying `forgetMatches` to a pure match class always yields zero (X l.2786–2789). -/
theorem forgetMatches_matchInclusion (b : Match → EvenCharge) :
    I.forgetMatches M (I.matchInclusion M b) = 0 :=
  AddMonoidHom.mem_ker.mp (I.range_matchInclusion M ▸ ⟨b, rfl⟩)

/-- Forgetting match variables commutes with quotient projections. -/
theorem forgetMatches_mk (n : I.offsets) (b : Match → EvenCharge) :
    I.forgetMatches M (QuotientAddGroup.mk' (I.jointRelation M).range (n, b)) =
      QuotientAddGroup.mk' I.incidenceRelation.range n :=
  rfl

/-- Applying `forgetMatches` after absorbing a charge on a bank forgets the match coordinate
and retains only the incidence offset (X l.2887–2895). -/
theorem forgetMatches_absorb_same (s : Slot) (v : EvenCharge) :
    I.forgetMatches M (QuotientAddGroup.mk' (I.jointRelation M).range (I.absorb M s false v)) =
      I.forgetMatches M (QuotientAddGroup.mk' (I.jointRelation M).range (I.absorb M s true v)) :=
  congrArg (I.forgetMatches M) (absorb_same_charge_zero I M s v)

/-- `EvenCharge = ℤ × ℤ` is torsion-free as an additive group. -/
theorem evenCharge_torsion_eq_bot : AddCommGroup.torsion EvenCharge = ⊥ := by
  ext x
  simp only [AddCommGroup.mem_torsion, isOfFinAddOrder_iff_nsmul_eq_zero, AddSubgroup.mem_bot]
  constructor
  · rintro ⟨n, hn, h⟩
    have hu : n • x.1 = 0 := congrArg Prod.fst h
    have hw : n • x.2 = 0 := congrArg Prod.snd h
    simp only [nsmul_eq_mul, mul_eq_zero, Nat.cast_eq_zero, hn.ne', false_or] at hu hw
    exact Prod.ext hu hw
  · rintro rfl
    exact ⟨1, one_pos, by simp⟩

/-- The pure match lattice `Match → EvenCharge` is torsion-free (every nonzero element has
infinite additive order). -/
theorem matchLattice_torsion_eq_bot :
    AddCommGroup.torsion (Match → EvenCharge) = ⊥ := by
  ext b
  simp only [AddCommGroup.mem_torsion, isOfFinAddOrder_iff_nsmul_eq_zero, AddSubgroup.mem_bot]
  constructor
  · rintro ⟨n, hn, h⟩
    funext m
    have hm : n • b m = 0 := congrFun h m
    have hmem : b m ∈ AddCommGroup.torsion EvenCharge :=
      (AddCommGroup.mem_torsion _).mpr
        (isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨n, hn, hm⟩)
    rw [evenCharge_torsion_eq_bot, AddSubgroup.mem_bot] at hmem
    exact hmem
  · rintro rfl
    exact ⟨1, one_pos, by simp⟩

/-- **Cross-leaf torsion injectivity theorem**: when the slot axes are independent, the
forgetting homomorphism `forgetMatches : B_YM → B_Y` is **injective on the torsion
subgroup**, because its kernel `Match → EvenCharge` is torsion-free (X l.2786–2796). -/
theorem forgetMatches_injective_on_torsion
    (detect : ∀ s v, I.offset s false v = 0 → I.offset s true v = 0 → v = 0) :
    Function.Injective
      ((I.forgetMatches M).comp (AddCommGroup.torsion (I.MatchCharge M)).subtype) := by
  rw [injective_iff_map_eq_zero]
  rintro ⟨x, hx⟩ hfx
  have hker : x ∈ (I.forgetMatches M).ker := hfx
  rw [← I.range_matchInclusion M] at hker
  obtain ⟨b, rfl⟩ := hker
  obtain ⟨n, hn, hnx⟩ :=
    isOfFinAddOrder_iff_nsmul_eq_zero.mp ((AddCommGroup.mem_torsion _).mp hx)
  rw [← map_nsmul] at hnx
  have hnb : n • b = 0 := (I.matchInclusion_eq_zero_iff M detect (n • b)).mp hnx
  have hbmem : b ∈ AddCommGroup.torsion (Match → EvenCharge) :=
    (AddCommGroup.mem_torsion _).mpr (isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨n, hn, hnb⟩)
  rw [matchLattice_torsion_eq_bot, AddSubgroup.mem_bot] at hbmem
  exact Subtype.ext (by simp [hbmem])

/-- Induced injective homomorphism from `torsion (I.MatchCharge M)` into
`torsion I.IncidenceCharge` (X l.2786–2796). -/
def forgetMatchesTorsionHom :
    AddCommGroup.torsion (I.MatchCharge M) →+ AddCommGroup.torsion I.IncidenceCharge where
  toFun x := ⟨I.forgetMatches M x.val,
    AddCommGroup.le_comap_torsion (I.forgetMatches M) x.property⟩
  map_zero' := Subtype.ext (map_zero _)
  map_add' _ _ := Subtype.ext (map_add _ _ _)

/-- `forgetMatchesTorsionHom` is injective whenever the slot axes are independent. -/
theorem forgetMatchesTorsionHom_injective
    (detect : ∀ s v, I.offset s false v = 0 → I.offset s true v = 0 → v = 0) :
    Function.Injective (forgetMatchesTorsionHom I M) := by
  intro x y h
  exact forgetMatches_injective_on_torsion I M detect (congrArg Subtype.val h)

/-- Evaluating `matchLatticeEquivKer` returns the underlying pure match class. -/
theorem matchLatticeEquivKer_coe
    (detect : ∀ s v, I.offset s false v = 0 → I.offset s true v = 0 → v = 0)
    (b : Match → EvenCharge) :
    ((I.matchLatticeEquivKer M detect b : (I.forgetMatches M).ker) : I.MatchCharge M) =
      I.matchInclusion M b :=
  rfl

/-- Evaluating the inverse of `matchLatticeEquivKer` on `matchInclusion b` recovers `b`. -/
theorem matchLatticeEquivKer_symm_matchInclusion
    (detect : ∀ s v, I.offset s false v = 0 → I.offset s true v = 0 → v = 0)
    (b : Match → EvenCharge) :
    (I.matchLatticeEquivKer M detect).symm
        ⟨I.matchInclusion M b, forgetMatches_matchInclusion I M b⟩ = b :=
  (I.matchLatticeEquivKer M detect).symm_apply_apply b

end MultiSlotInterface

section MatchLatticeBridge

variable {Leg Match ι : Type*}
variable {legN legP : ι → Leg} {matchN matchP : ι → Match} {oN oP : ι → (ℤ × ℤ) →+ ℤ}

/-- `offsetRel` vanishes at `v = 0`. -/
theorem offsetRel_zero (oN0 oP0 : (ℤ × ℤ) →+ ℤ) (lN lP : Leg) :
    offsetRel oN0 oP0 lN lP 0 = 0 := by
  simp [offsetRel]

/-- `offsetRel` is additive in the fiber parameter `v`. -/
theorem offsetRel_add (oN0 oP0 : (ℤ × ℤ) →+ ℤ) (lN lP : Leg) (v w : ℤ × ℤ) :
    offsetRel oN0 oP0 lN lP (v + w) =
      offsetRel oN0 oP0 lN lP v + offsetRel oN0 oP0 lN lP w := by
  simp only [offsetRel, map_add, Finsupp.single_add]
  abel

/-- `matchRel` vanishes at `v = 0`. -/
theorem matchRel_zero (mN mP : Match) : matchRel mN mP 0 = 0 := by
  simp [matchRel]

/-- `matchRel` is additive in the fiber parameter `v`. -/
theorem matchRel_add (mN mP : Match) (v w : ℤ × ℤ) :
    matchRel mN mP (v + w) = matchRel mN mP v + matchRel mN mP w := by
  simp only [matchRel, Finsupp.single_add]
  abel

/-- `slotRel` is additive in the fiber parameter `v`. -/
theorem slotRel_add (lN lP : Leg) (mN mP : Match) (oN0 oP0 : (ℤ × ℤ) →+ ℤ) (v w : ℤ × ℤ) :
    slotRel lN lP mN mP oN0 oP0 (v + w) =
      slotRel lN lP mN mP oN0 oP0 v + slotRel lN lP mN mP oN0 oP0 w :=
  Prod.ext (offsetRel_add oN0 oP0 lN lP v w) (matchRel_add mN mP v w)

/-- Evaluating `offsetRel` at `legN` when the two legs are distinct yields `oN v`. -/
theorem offsetRel_apply_legN (oN0 oP0 : (ℤ × ℤ) →+ ℤ) {lN lP : Leg} (h : lN ≠ lP)
    (v : ℤ × ℤ) : offsetRel oN0 oP0 lN lP v lN = oN0 v := by
  classical
  simp [offsetRel_apply, h.symm]

/-- Evaluating `offsetRel` at `legP` when the two legs are distinct yields `-oP v`. -/
theorem offsetRel_apply_legP (oN0 oP0 : (ℤ × ℤ) →+ ℤ) {lN lP : Leg} (h : lN ≠ lP)
    (v : ℤ × ℤ) : offsetRel oN0 oP0 lN lP v lP = -oP0 v := by
  classical
  simp [offsetRel_apply, h]

/-- `relSum` sends the zero coefficient function to zero. -/
theorem relSum_zero :
    relSum (legN := legN) (legP := legP) (matchN := matchN) (matchP := matchP)
      (oN := oN) (oP := oP) 0 = 0 := by
  simp [relSum]

/-- `relSum` of a single slot-parameter pair is the scaled slot relation. -/
theorem relSum_single (s : ι) (v : ℤ × ℤ) (n : ℤ) :
    relSum (legN := legN) (legP := legP) (matchN := matchN) (matchP := matchP)
      (oN := oN) (oP := oP) (Finsupp.single (s, v) n) =
      n • slotRel (legN s) (legP s) (matchN s) (matchP s) (oN s) (oP s) v := by
  simp [relSum]

/-- Every `relSum f` lies in `relationSubgroup`. -/
theorem relSum_mem_relationSubgroup (f : (ι × (ℤ × ℤ)) →₀ ℤ) :
    relSum (legN := legN) (legP := legP) (matchN := matchN) (matchP := matchP)
      (oN := oN) (oP := oP) f ∈
      relationSubgroup legN legP matchN matchP oN oP := by
  classical
  exact (mem_relationSubgroup _).mpr ⟨f, rfl⟩

/-- The first projection of every element of `relationSubgroup` lies in `junctionSubgroup`. -/
theorem fst_mem_junctionSubgroup {x : (Leg →₀ ℤ) × (Match →₀ (ℤ × ℤ))}
    (hx : x ∈ relationSubgroup legN legP matchN matchP oN oP) :
    x.1 ∈ junctionSubgroup legN legP oN oP := by
  classical
  obtain ⟨f, rfl⟩ := (mem_relationSubgroup x).mp hx
  rw [fst_sum_slotRel, Finsupp.sum]
  refine AddSubgroup.sum_mem _ fun p _ => ?_
  have hp : offsetRel (oN p.1) (oP p.1) (legN p.1) (legP p.1) p.2 ∈
      junctionSubgroup legN legP oN oP :=
    AddSubgroup.subset_closure ⟨p, rfl⟩
  exact zsmul_mem hp (f p)

/-- The free-lattice match quotient `((Leg →₀ ℤ) × (Match →₀ (ℤ × ℤ))) ⧸ R` (X l.2767–2790). -/
abbrev FreeMatchQuotient (legN legP : ι → Leg) (matchN matchP : ι → Match)
    (oN oP : ι → (ℤ × ℤ) →+ ℤ) :=
  ((Leg →₀ ℤ) × (Match →₀ (ℤ × ℤ))) ⧸ relationSubgroup legN legP matchN matchP oN oP

/-- The free-lattice incidence quotient `(Leg →₀ ℤ) ⧸ C₁` (X l.2766–2787). -/
abbrev FreeIncidenceQuotient (legN legP : ι → Leg) (oN oP : ι → (ℤ × ℤ) →+ ℤ) :=
  (Leg →₀ ℤ) ⧸ junctionSubgroup legN legP oN oP

/-- Forgetting the match lattice on `FreeMatchQuotient` (X l.2786–2787). -/
def freeForgetMatches (legN legP : ι → Leg) (matchN matchP : ι → Match)
    (oN oP : ι → (ℤ × ℤ) →+ ℤ) :
    FreeMatchQuotient legN legP matchN matchP oN oP →+
      FreeIncidenceQuotient legN legP oN oP :=
  QuotientAddGroup.lift _
    ((QuotientAddGroup.mk' (junctionSubgroup legN legP oN oP)).comp (AddMonoidHom.fst _ _))
    (fun _ hx => (QuotientAddGroup.eq_zero_iff _).mpr (fst_mem_junctionSubgroup hx))

/-- Pure match inclusion into `FreeMatchQuotient` (X l.2786–2789). -/
def freeMatchInclusion (legN legP : ι → Leg) (matchN matchP : ι → Match)
    (oN oP : ι → (ℤ × ℤ) →+ ℤ) :
    (Match →₀ (ℤ × ℤ)) →+ FreeMatchQuotient legN legP matchN matchP oN oP :=
  (QuotientAddGroup.mk' (relationSubgroup legN legP matchN matchP oN oP)).comp
    ((0 : (Match →₀ (ℤ × ℤ)) →+ (Leg →₀ ℤ)).prod (AddMonoidHom.id _))

/-- `freeForgetMatches` is surjective (X l.2786–2787). -/
theorem freeForgetMatches_surjective :
    Function.Surjective (freeForgetMatches legN legP matchN matchP oN oP) := by
  intro q
  obtain ⟨a, rfl⟩ := QuotientAddGroup.mk'_surjective _ q
  exact ⟨QuotientAddGroup.mk' _ (a, 0), rfl⟩

/-- **Exactness of `MatchLattice` quotient**: the kernel of `freeForgetMatches` equals the
range of `freeMatchInclusion` (X l.2786–2790). -/
theorem range_freeMatchInclusion :
    (freeMatchInclusion legN legP matchN matchP oN oP).range =
      (freeForgetMatches legN legP matchN matchP oN oP).ker := by
  ext q
  obtain ⟨⟨a, b⟩, rfl⟩ := QuotientAddGroup.mk'_surjective _ q
  constructor
  · rintro ⟨c, hc⟩
    rw [← hc]
    exact map_zero (QuotientAddGroup.mk' _)
  · intro hq
    have ha : a ∈ junctionSubgroup legN legP oN oP := (QuotientAddGroup.eq_zero_iff _).mp hq
    have hex : ∀ y ∈ junctionSubgroup legN legP oN oP, ∃ c : Match →₀ (ℤ × ℤ),
        (y, c) ∈ relationSubgroup legN legP matchN matchP oN oP := by
      intro y hy
      induction hy using AddSubgroup.closure_induction with
      | mem z hz =>
        rcases hz with ⟨⟨s, v⟩, rfl⟩
        exact ⟨matchRel (matchN s) (matchP s) v,
          AddSubgroup.subset_closure ⟨(s, v), rfl⟩⟩
      | zero => exact ⟨0, zero_mem _⟩
      | add y z _ _ hy hz =>
        obtain ⟨cy, hcy⟩ := hy
        obtain ⟨cz, hcz⟩ := hz
        exact ⟨cy + cz, add_mem hcy hcz⟩
      | neg y _ hy =>
        obtain ⟨cy, hcy⟩ := hy
        exact ⟨-cy, neg_mem hcy⟩
    obtain ⟨c, hc⟩ := hex a ha
    refine ⟨b - c, ?_⟩
    apply QuotientAddGroup.eq_iff_sub_mem.mpr
    have hsub : ((0 : Leg →₀ ℤ), b - c) - (a, b) = -(a, c) := by
      ext <;> simp [sub_eq_add_neg, add_comm]
    change ((0 : Leg →₀ ℤ), b - c) - (a, b) ∈ relationSubgroup legN legP matchN matchP oN oP
    rw [hsub]
    exact neg_mem hc

/-- **Injectivity of `freeMatchInclusion`** (X l.2786–2790): under disjoint legs and linearly
independent offset functionals, the match lattice `Match →₀ (ℤ × ℤ)` injects into
`FreeMatchQuotient`, identifying it with `ker (freeForgetMatches)`. -/
theorem freeMatchInclusion_injective [DecidableEq Leg]
    (hdisj : ∀ s s' : ι, s ≠ s' →
      Disjoint ({legN s, legP s} : Finset Leg) {legN s', legP s'})
    (hleg : ∀ s : ι, legN s ≠ legP s)
    (hindep : ∀ s : ι, ∀ v : ℤ × ℤ, oN s v = 0 → oP s v = 0 → v = 0) :
    Function.Injective (freeMatchInclusion legN legP matchN matchP oN oP) := by
  classical
  rw [injective_iff_map_eq_zero]
  intro b hb
  have hmem : ((0 : Leg →₀ ℤ), b) ∈ relationSubgroup legN legP matchN matchP oN oP :=
    (QuotientAddGroup.eq_zero_iff _).mp hb
  exact eq_zero_of_fst_eq_zero hdisj hleg hindep hmem rfl

/-- Additive equivalence identifying `Match →₀ (ℤ × ℤ)` with `ker (freeForgetMatches)`
(X l.2786–2790). -/
def freeMatchLatticeEquivKer [DecidableEq Leg]
    (hdisj : ∀ s s' : ι, s ≠ s' →
      Disjoint ({legN s, legP s} : Finset Leg) {legN s', legP s'})
    (hleg : ∀ s : ι, legN s ≠ legP s)
    (hindep : ∀ s : ι, ∀ v : ℤ × ℤ, oN s v = 0 → oP s v = 0 → v = 0) :
    (Match →₀ (ℤ × ℤ)) ≃+ (freeForgetMatches legN legP matchN matchP oN oP).ker :=
  (AddMonoidHom.ofInjective (freeMatchInclusion_injective hdisj hleg hindep)).trans
    (AddEquiv.addSubgroupCongr range_freeMatchInclusion)

/-- **Cross-leaf bridge (`InterfaceCharge` → `MatchLattice`)**: for any `Interface`, the
canonical leg assignment `legN s = (s, false)` and `legP s = (s, true)` automatically has
disjoint legs across distinct slots (X l.2692–2790). -/
theorem interface_disjoint_legs {Slot : Type*} [DecidableEq Slot] (s s' : Slot) (h : s ≠ s') :
    Disjoint ({(s, false), (s, true)} : Finset (Slot × Bool)) {(s', false), (s', true)} := by
  rw [Finset.disjoint_left]
  intro x hx1 hx2
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx1 hx2
  rcases hx1 with rfl | rfl <;> rcases hx2 with h2 | h2 <;>
    exact h (congrArg Prod.fst h2)

/-- For any `Interface`, the two banks `(s, false)` and `(s, true)` of every slot are distinct. -/
theorem interface_legN_ne_legP {Slot : Type*} (s : Slot) : (s, false) ≠ (s, true) := by
  intro h
  exact Bool.false_ne_true (congrArg Prod.snd h)

/-- Instantiating the `MatchLattice` kernel theorem directly on the slot banks and offset
functionals of any `Interface` satisfying `detect` (Leaves 2 & 5). -/
theorem interface_matchLattice_eq_zero_of_fst_eq_zero
    {Slot Piece Match : Type}
    (I : Interface Slot Piece) (M : Interface.MatchMarks Slot Match)
    (detect : ∀ s v, I.offset s false v = 0 → I.offset s true v = 0 → v = 0)
    {x : ((Slot × Bool) →₀ ℤ) × (Match →₀ (ℤ × ℤ))}
    (hx : x ∈ relationSubgroup (fun s => (s, false)) (fun s => (s, true))
      M.previous M.next (fun s => I.offset s false) (fun s => I.offset s true))
    (h0 : x.1 = 0) :
    x.2 = 0 := by
  classical
  exact eq_zero_of_fst_eq_zero interface_disjoint_legs interface_legN_ne_legP detect hx h0

end MatchLatticeBridge

/-- **Pillar 1 Package**: unified slot relations, sewn interface charges, and match-lattice
kernel (Leaves 1, 2, 5). -/
structure SlotInterfaceMatchKernelPackage (Slot Piece Match : Type)
    [Fintype Slot] [Finite Match] where
  /-- The sewn interface assigning pieces and offset functionals to oriented slot banks. -/
  interface : Interface Slot Piece
  /-- The preceding and following polygon match indices at each slot. -/
  marks : Interface.MatchMarks Slot Match
  /-- Linear independence of the two offset functionals at every slot. -/
  detect : ∀ s v, interface.offset s false v = 0 → interface.offset s true v = 0 → v = 0

namespace SlotInterfaceMatchKernelPackage

variable {Slot Piece Match : Type} [Fintype Slot] [Finite Match]
  (P : SlotInterfaceMatchKernelPackage Slot Piece Match)

/-- The canonical identification `(Match → EvenCharge) ≃+ ker forgetMatches`. -/
def kerEquiv : (Match → EvenCharge) ≃+ (P.interface.forgetMatches P.marks).ker :=
  P.interface.matchLatticeEquivKer P.marks P.detect

/-- The free-lattice kernel identification `(Match →₀ (ℤ × ℤ)) ≃+ ker freeForgetMatches`
instantiated directly on `P.interface` and `P.marks`. -/
def freeKerEquiv [DecidableEq Slot] :
    (Match →₀ (ℤ × ℤ)) ≃+
      (freeForgetMatches (fun s => (s, false)) (fun s => (s, true))
        P.marks.previous P.marks.next
        (fun s => P.interface.offset s false) (fun s => P.interface.offset s true)).ker :=
  freeMatchLatticeEquivKer interface_disjoint_legs interface_legN_ne_legP P.detect

/-- Simultaneous summary of Pillar 1 (Leaves 1, 2, 5): exactness of `B_YM → B_Y`,
injectivity of `matchInclusion`, injectivity of `forgetMatches` on torsion, absorption
invariance on both banks, finite generation of `B_Y` and `B_YM`, and the `MatchLattice`
vanishing theorem on the interface banks. -/
theorem summary :
    Function.Surjective (P.interface.forgetMatches P.marks) ∧
    Function.Injective (P.interface.matchInclusion P.marks) ∧
    (P.interface.matchInclusion P.marks).range = (P.interface.forgetMatches P.marks).ker ∧
    Function.Injective (forgetMatchesTorsionHom P.interface P.marks) ∧
    (∀ n s v, (QuotientAddGroup.mk' (P.interface.jointRelation P.marks).range)
        (n + P.interface.absorb P.marks s false v) =
      (QuotientAddGroup.mk' (P.interface.jointRelation P.marks).range)
        (n + P.interface.absorb P.marks s true v)) ∧
    IsAddFG P.interface.IncidenceCharge ∧
    IsAddFG (P.interface.MatchCharge P.marks) ∧
    (∀ x ∈ relationSubgroup (fun s => (s, false)) (fun s => (s, true))
        P.marks.previous P.marks.next
        (fun s => P.interface.offset s false) (fun s => P.interface.offset s true),
      x.1 = 0 → x.2 = 0) :=
  ⟨P.interface.forgetMatches_surjective P.marks,
   P.interface.matchInclusion_injective P.marks P.detect,
   P.interface.range_matchInclusion P.marks,
   forgetMatchesTorsionHom_injective P.interface P.marks P.detect,
   fun n s v => P.interface.absorb_same_charge P.marks n s v,
   Interface.incidenceCharge_fg P.interface,
   Interface.matchCharge_fg P.interface P.marks,
   fun _ hx h0 => interface_matchLattice_eq_zero_of_fst_eq_zero P.interface P.marks P.detect hx h0⟩

end SlotInterfaceMatchKernelPackage

end SlotInterfaceMatchKernel

/-!
## Section 2: Rooted sewing models, neutral projection & torsion sign actions
-/

section RootedNeutralSign

open ExoticS4 ExoticS4.GComplex ExoticS4.NeutralSewing
open ExoticS4.NeutralSewing.RootedModel ExoticS4.ChargeStructure

section ZeroProjectAndSubcomplex

variable {k : Type} [CommRing k]

/-- `zeroProject` fixes every element of the zero-charge summand. -/
theorem zeroProject_apply_sumIncl_zero {Γ : Type} [Zero Γ] (A : Γ → GComplex k)
    (x : (A 0).V) :
    (zeroProject A).f (sumIncl A 0 x) = sumIncl A 0 x := by
  simp

/-- `zeroProject` kills every element of any nonzero-charge summand. -/
theorem zeroProject_apply_sumIncl_ne {Γ : Type} [Zero Γ] (A : Γ → GComplex k)
    {γ : Γ} (hγ : γ ≠ 0) (x : (A γ).V) :
    (zeroProject A).f (sumIncl A γ x) = 0 := by
  simp [hγ]

/-- `zeroProject` is an idempotent chain endomorphism in `GComplex.Hom`. -/
theorem zeroProject_comp_self {Γ : Type} [Zero Γ] (A : Γ → GComplex k) :
    (zeroProject A).comp (zeroProject A) = zeroProject A := by
  apply Hom.ext
  exact LinearMap.ext (zeroProject_idem A)

/-- `zeroProject` induces an idempotent endomorphism on total cohomology. -/
theorem zeroProject_mapH_idem {Γ : Type} [Zero Γ] (A : Γ → GComplex k)
    (ξ : (sum Γ A).H) :
    (zeroProject A).mapH ((zeroProject A).mapH ξ) = (zeroProject A).mapH ξ := by
  rw [← Hom.mapH_comp, zeroProject_comp_self]

/-- Membership in `fixedSubcomplex` holds iff every action fixes the vector. -/
theorem mem_fixedSubcomplex_iff {A : GComplex k} {ι : Type}
    (action : ι → Hom A A) (x : A.V) :
    x ∈ (fixedSubcomplex action).carrier ↔ ∀ i, (action i).f x = x := by
  simp [fixedSubcomplex, Submodule.mem_iInf, LinearMap.mem_eqLocus]

/-- Reindexing an action along `g : ι' → ι` can only enlarge the fixed subcomplex. -/
theorem fixedSubcomplex_le_comp {A : GComplex k} {ι ι' : Type}
    (action : ι → Hom A A) (g : ι' → ι) :
    (fixedSubcomplex action).carrier ≤ (fixedSubcomplex (action ∘ g)).carrier := by
  intro x hx
  rw [mem_fixedSubcomplex_iff] at hx ⊢
  intro i
  exact hx (g i)

/-- The canonical subcomplex inclusion induced by restricting to a subset of symmetries. -/
def fixedSubcomplexMap {A : GComplex k} {ι ι' : Type}
    (action : ι → Hom A A) (g : ι' → ι) :
    Hom (fixedSubcomplex action).complex (fixedSubcomplex (action ∘ g)).complex :=
  (fixedSubcomplex action).mapTo (fixedSubcomplex (action ∘ g))
    (fixedSubcomplex_le_comp action g)

/-- The fixed subcomplex of an empty family of actions is the whole ambient complex. -/
theorem fixedSubcomplex_empty_carrier {A : GComplex k} (action : Empty → Hom A A) :
    (fixedSubcomplex action).carrier = ⊤ := by
  ext x
  simp [mem_fixedSubcomplex_iff]

end ZeroProjectAndSubcomplex

section RootedModelProperties

variable {k : Type} [CommRing k] (M : RootedModel k)

/-- Each sign generator squares to the identity chain map (X l.3052–3070). -/
theorem sign_comp_self (s : M.PageCut ⊕ Fin 4) :
    (M.sign s).comp (M.sign s) = Hom.id M.rooted := by
  apply Hom.ext
  exact LinearMap.ext (M.sign_involution s)

/-- Any two sign generators commute as chain maps (X l.3052–3070). -/
theorem sign_comp_comm (s t : M.PageCut ⊕ Fin 4) :
    (M.sign s).comp (M.sign t) = (M.sign t).comp (M.sign s) := by
  apply Hom.ext
  exact LinearMap.ext (M.sign_commute s t)

/-- Each sign generator is bijective on chains (being an involution). -/
theorem sign_bijective (s : M.PageCut ⊕ Fin 4) :
    Function.Bijective (M.sign s).f :=
  Function.Involutive.bijective (M.sign_involution s)

/-- Every sign generator of a `RootedModel` is a quasi-isomorphism over any commutative ring
(X l.3052–3070). -/
theorem sign_quasiIso (s : M.PageCut ⊕ Fin 4) : (M.sign s).QuasiIso :=
  (M.sign s).quasiIso_of_bijective (sign_bijective M s)

/-- Each sign generator acts involutively on total cohomology of the rooted complex. -/
theorem sign_mapH_involutive (s : M.PageCut ⊕ Fin 4) (ξ : M.rooted.H) :
    (M.sign s).mapH ((M.sign s).mapH ξ) = ξ := by
  rw [← Hom.mapH_comp, sign_comp_self, Hom.mapH_id]

/-- Commuting sign generators induce commuting automorphisms on rooted cohomology. -/
theorem sign_mapH_commute (s t : M.PageCut ⊕ Fin 4) (ξ : M.rooted.H) :
    (M.sign s).mapH ((M.sign t).mapH ξ) = (M.sign t).mapH ((M.sign s).mapH ξ) := by
  rw [← Hom.mapH_comp, sign_comp_comm, Hom.mapH_comp]

/-- The neutral projector commutes with every sign generator as a chain map
(X l.2791–2792, 3068–3070). -/
theorem project_comp_sign (s : M.PageCut ⊕ Fin 4) :
    M.project.comp (M.sign s) = (M.sign s).comp M.project := by
  apply Hom.ext
  exact LinearMap.ext (M.project_sign s)

/-- The neutral projector commutes with every sign generator on rooted cohomology. -/
theorem project_mapH_sign (s : M.PageCut ⊕ Fin 4) (ξ : M.rooted.H) :
    M.project.mapH ((M.sign s).mapH ξ) = (M.sign s).mapH (M.project.mapH ξ) := by
  rw [← Hom.mapH_comp, project_comp_sign, Hom.mapH_comp]

/-- Every sign charge automorphism fixes the zero charge. -/
theorem signCharge_zero (s : M.PageCut ⊕ Fin 4) : M.signCharge s 0 = 0 :=
  map_zero (M.signCharge s)

/-- A charge vanishes iff its image under a sign generator vanishes. -/
theorem signCharge_eq_zero_iff (s : M.PageCut ⊕ Fin 4) (γ : M.Charge) :
    M.signCharge s γ = 0 ↔ γ = 0 :=
  ⟨fun h => (M.signCharge s).injective (h.trans (map_zero _).symm),
   fun h => h.symm ▸ map_zero _⟩

/-- Every sign generator preserves the zero-charge summand `M.sector 0` inside `M.rooted`. -/
theorem sign_zero_sector (s : M.PageCut ⊕ Fin 4) (x : (M.sector 0).V) :
    ∃ y : (M.sector 0).V,
      (M.sign s).f (sumIncl M.sector 0 x) = sumIncl M.sector 0 y := by
  obtain ⟨y, hy⟩ := M.sign_sector s 0 x
  generalize hγ : M.signCharge s 0 = γ at y hy
  rw [signCharge_zero] at hγ
  subst hγ
  exact ⟨y, hy⟩

/-- The composition `projectNeutral ∘ inclNeutral` is the identity chain map on `M.neutral`
(X l.3025–3027). -/
theorem projectNeutral_comp_inclNeutral :
    M.projectNeutral.comp M.inclNeutral = Hom.id M.neutral := by
  apply Hom.ext
  exact LinearMap.ext M.project_include

/-- The neutral inclusion is injective on chains. -/
theorem inclNeutral_injective : Function.Injective M.inclNeutral.f :=
  Function.LeftInverse.injective M.project_include

/-- The neutral projection is surjective on chains. -/
theorem projectNeutral_surjective : Function.Surjective M.projectNeutral.f :=
  Function.RightInverse.surjective M.project_include

/-- On cohomology, `M.projectNeutral` retracts `M.inclNeutral` (X l.3025–3027). -/
theorem projectNeutral_mapH_inclNeutral (ξ : M.neutral.H) :
    M.projectNeutral.mapH (M.inclNeutral.mapH ξ) = ξ := by
  rw [← Hom.mapH_comp, projectNeutral_comp_inclNeutral, Hom.mapH_id]

/-- `M.inclNeutral.mapH` is injective on cohomology: the neutral cohomology embeds as a
direct summand of unrooted cohomology (X l.3024–3027). -/
theorem inclNeutral_mapH_injective : Function.Injective M.inclNeutral.mapH :=
  Function.LeftInverse.injective (projectNeutral_mapH_inclNeutral M)

/-- `M.projectNeutral.mapH` is surjective on cohomology (X l.3025–3027). -/
theorem projectNeutral_mapH_surjective : Function.Surjective M.projectNeutral.mapH :=
  Function.RightInverse.surjective (projectNeutral_mapH_inclNeutral M)

/-- The neutral idempotent endomorphism `inclNeutral ∘ projectNeutral` on `M.unrooted`. -/
def neutralIdempotent : Hom M.unrooted M.unrooted :=
  M.inclNeutral.comp M.projectNeutral

/-- `neutralIdempotent` is idempotent on chains (`e ∘ e = e`). -/
theorem neutralIdempotent_comp_self :
    (neutralIdempotent M).comp (neutralIdempotent M) = neutralIdempotent M := by
  apply Hom.ext
  refine LinearMap.ext fun x => ?_
  change M.inclNeutral.f (M.projectNeutral.f (M.inclNeutral.f (M.projectNeutral.f x))) =
    M.inclNeutral.f (M.projectNeutral.f x)
  rw [M.project_include]

/-- `neutralIdempotent` acts as a projection idempotent on unrooted cohomology. -/
theorem neutralIdempotent_mapH_idem (ξ : M.unrooted.H) :
    (neutralIdempotent M).mapH ((neutralIdempotent M).mapH ξ) =
      (neutralIdempotent M).mapH ξ := by
  rw [← Hom.mapH_comp, neutralIdempotent_comp_self]

/-- Every unrooted cohomology class decomposes uniquely as the sum of a neutral class and a
class in the kernel of `M.projectNeutral.mapH` (X l.3024–3027). -/
theorem unrooted_cohomology_decompose (ξ : M.unrooted.H) :
    ∃ (η : M.neutral.H) (ζ : M.unrooted.H),
      M.projectNeutral.mapH ζ = 0 ∧ ξ = M.inclNeutral.mapH η + ζ := by
  refine ⟨M.projectNeutral.mapH ξ, ξ - M.inclNeutral.mapH (M.projectNeutral.mapH ξ), ?_, ?_⟩
  · rw [map_sub, projectNeutral_mapH_inclNeutral, sub_self]
  · abel

/-- Uniqueness of the direct-sum splitting of `M.unrooted.H` into `M.neutral.H` and
`ker M.projectNeutral.mapH`. -/
theorem unrooted_cohomology_decompose_unique {η₁ η₂ : M.neutral.H} {ζ₁ ζ₂ : M.unrooted.H}
    (hζ₁ : M.projectNeutral.mapH ζ₁ = 0) (hζ₂ : M.projectNeutral.mapH ζ₂ = 0)
    (heq : M.inclNeutral.mapH η₁ + ζ₁ = M.inclNeutral.mapH η₂ + ζ₂) :
    η₁ = η₂ ∧ ζ₁ = ζ₂ := by
  have hη : η₁ = η₂ := by
    have := congrArg M.projectNeutral.mapH heq
    simp only [map_add, projectNeutral_mapH_inclNeutral, hζ₁, hζ₂, add_zero] at this
    exact this
  subst hη
  exact ⟨rfl, add_left_cancel heq⟩

/-- Applying `M.unrootedSubcomplex.incl` after `M.inclNeutral` equals
`M.neutralSubcomplex.incl`. -/
theorem unrootedIncl_comp_inclNeutral :
    M.unrootedSubcomplex.incl.comp M.inclNeutral = M.neutralSubcomplex.incl := by
  apply Hom.ext
  rfl

/-- Applying `M.unrootedSubcomplex.incl` after `neutralIdempotent` equals `M.project`
restricted to `M.unrooted`. -/
theorem unrootedIncl_comp_neutralIdempotent :
    M.unrootedSubcomplex.incl.comp (neutralIdempotent M) =
      M.project.comp M.unrootedSubcomplex.incl := by
  apply Hom.ext
  rfl

end RootedModelProperties

section SignActionOnTorsion

variable {k : Type} [CommRing k] (M : RootedModel k)
variable (h_invol : ∀ s (x : M.Charge), M.signCharge s (M.signCharge s x) = x)

/-- Underlying value of `signTorsionEquiv` is `M.signCharge s` (X l.2791–2792). -/
theorem signTorsionEquiv_coe (s : M.PageCut ⊕ Fin 4)
    (x : AddCommGroup.torsion M.Charge) :
    ((signTorsionEquiv M h_invol s x : AddCommGroup.torsion M.Charge) : M.Charge) =
      M.signCharge s x.val :=
  rfl

/-- Each restricted sign generator is its own inverse equivalence. -/
theorem signTorsionEquiv_symm (s : M.PageCut ⊕ Fin 4) :
    (signTorsionEquiv M h_invol s).symm = signTorsionEquiv M h_invol s :=
  rfl

/-- Composing a restricted sign generator with itself yields the identity equivalence. -/
theorem signTorsionEquiv_trans_self (s : M.PageCut ⊕ Fin 4) :
    (signTorsionEquiv M h_invol s).trans (signTorsionEquiv M h_invol s) =
      AddEquiv.refl (AddCommGroup.torsion M.Charge) :=
  AddEquiv.ext fun x => signTorsionEquiv_involutive M h_invol s x

/-- Each restricted sign generator fixes the zero torsion class. -/
theorem signTorsionEquiv_zero (s : M.PageCut ⊕ Fin 4) :
    signTorsionEquiv M h_invol s 0 = 0 :=
  map_zero _

/-- Each restricted sign generator is bijective on the torsion subgroup. -/
theorem signTorsionEquiv_bijective (s : M.PageCut ⊕ Fin 4) :
    Function.Bijective (signTorsionEquiv M h_invol s) :=
  (signTorsionEquiv M h_invol s).bijective

/-- Commuting sign generators define commuting additive equivalences on torsion. -/
theorem signTorsionEquiv_trans_comm
    (h_comm : ∀ s t (x : M.Charge),
      M.signCharge s (M.signCharge t x) = M.signCharge t (M.signCharge s x))
    (s t : M.PageCut ⊕ Fin 4) :
    (signTorsionEquiv M h_invol s).trans (signTorsionEquiv M h_invol t) =
      (signTorsionEquiv M h_invol t).trans (signTorsionEquiv M h_invol s) :=
  AddEquiv.ext fun x => signTorsionEquiv_commute M h_invol h_comm t s x

/-- **Cross-leaf bridge (`Projection` + `InterfaceCharge` + `ChargeStructure`)**: for a
`RootedModel` with finite cuff and match sets, the total charge group `M.Charge` is finitely
generated (X l.2790–2796). -/
theorem rootedModel_charge_fg [Finite M.Cuff] [Finite M.Match] :
    IsAddFG M.Charge :=
  sewingCharge_fg M.pages M.exterior M.marks

/-- For a `RootedModel` with finite cuff and match sets, `AddCommGroup.torsion M.Charge` is
finite and `M.Charge` splits into a free abelian group of finite rank times its torsion
subgroup (Leaves 2, 3, 4, 10). -/
theorem rootedModel_charge_structure [Finite M.Cuff] [Finite M.Match] :
    Finite (AddCommGroup.torsion M.Charge) ∧
      ∃ r : ℕ, Nonempty (M.Charge ≃+ (Fin r → ℤ) × AddCommGroup.torsion M.Charge) := by
  have : IsAddFG M.Charge := rootedModel_charge_fg M
  exact ⟨fg_torsion_finite M.Charge, free_prod_torsion M.Charge⟩

/-- Every sign generator preserves membership in the torsion subgroup as an exact equivalence. -/
theorem signCharge_mem_torsion_iff (s : M.PageCut ⊕ Fin 4) (x : M.Charge) :
    M.signCharge s x ∈ AddCommGroup.torsion M.Charge ↔ x ∈ AddCommGroup.torsion M.Charge := by
  constructor
  · intro hx
    have h1 := AddCommGroup.le_comap_torsion (M.signCharge s).symm.toAddMonoidHom hx
    simpa using h1
  · exact fun hx => AddCommGroup.le_comap_torsion (M.signCharge s).toAddMonoidHom hx

end SignActionOnTorsion

/-- **Pillar 2 Package**: unified rooted sewing model, neutral projection retraction, and
involutive commuting sign actions on the torsion subgroup (Leaves 2, 3, 4, 10). -/
structure RootedNeutralSignPackage (k : Type) [CommRing k] where
  /-- The rooted one-color sewing chain model. -/
  model : RootedModel k
  /-- Each sign generator acts involutively on total charges. -/
  h_invol : ∀ s (x : model.Charge), model.signCharge s (model.signCharge s x) = x
  /-- Any two sign generators commute on total charges. -/
  h_comm : ∀ s t (x : model.Charge),
    model.signCharge s (model.signCharge t x) = model.signCharge t (model.signCharge s x)

namespace RootedNeutralSignPackage

variable {k : Type} [CommRing k] (P : RootedNeutralSignPackage k)

/-- The restricted involutive sign equivalence on `AddCommGroup.torsion P.model.Charge`. -/
def torsionSign (s : P.model.PageCut ⊕ Fin 4) :
    AddCommGroup.torsion P.model.Charge ≃+ AddCommGroup.torsion P.model.Charge :=
  signTorsionEquiv P.model P.h_invol s

/-- Simultaneous summary of Pillar 2 (Leaves 2, 3, 4): neutral chain & cohomology retraction,
idempotent projection on unrooted cohomology, quasi-isomorphism of every sign generator,
torsion preservation, involutive and commuting `torsionSign` equivalences. -/
theorem summary :
    P.model.projectNeutral.comp P.model.inclNeutral = Hom.id P.model.neutral ∧
    (∀ ξ, P.model.projectNeutral.mapH (P.model.inclNeutral.mapH ξ) = ξ) ∧
    Function.Injective P.model.inclNeutral.mapH ∧
    Function.Surjective P.model.projectNeutral.mapH ∧
    (∀ s, (P.model.sign s).QuasiIso) ∧
    (∀ s, (P.model.signCharge s).toAddMonoidHom ''
        (AddCommGroup.torsion P.model.Charge : Set P.model.Charge) =
      AddCommGroup.torsion P.model.Charge) ∧
    (∀ s x, P.torsionSign s (P.torsionSign s x) = x) ∧
    (∀ s t x, P.torsionSign s (P.torsionSign t x) = P.torsionSign t (P.torsionSign s x)) :=
  ⟨projectNeutral_comp_inclNeutral P.model,
   projectNeutral_mapH_inclNeutral P.model,
   inclNeutral_mapH_injective P.model,
   projectNeutral_mapH_surjective P.model,
   sign_quasiIso P.model,
   sign_map_torsion P.model,
   signTorsionEquiv_involutive P.model P.h_invol,
   signTorsionEquiv_commute P.model P.h_invol P.h_comm⟩

/-- Additional finite-generation and free-plus-torsion splitting summary when cuffs and
matches are finite (uniting Leaves 2, 3, 4, 10). -/
theorem structure_summary [Finite P.model.Cuff] [Finite P.model.Match] :
    IsAddFG P.model.Charge ∧
    Finite (AddCommGroup.torsion P.model.Charge) ∧
    ∃ r : ℕ, Nonempty (P.model.Charge ≃+ (Fin r → ℤ) × AddCommGroup.torsion P.model.Charge) :=
  ⟨rootedModel_charge_fg P.model, rootedModel_charge_structure P.model⟩

end RootedNeutralSignPackage

end RootedNeutralSign

/-!
## Section 3: Page charge torsion, three-page sum & polygon match torsion
-/

section PageAndMatchTorsion

open ExoticS4 ExoticS4.PageCharge ExoticS4.PageTorsionSum ExoticS4.ChargeTorsion
open ExoticS4.ChargeStructure ExoticS4.KnotBar

section SinglePageTorsion

variable {ι P E : Type*} (G : Page ι P E)

/-- The first-incidence map `G.fst` is injective. -/
theorem page_fst_injective : Function.Injective G.fst := fun _ _ h => G.fst_eq_fst.mp h

/-- The second-incidence map `G.snd` is injective. -/
theorem page_snd_injective : Function.Injective G.snd := fun _ _ h => G.snd_eq_snd.mp h

/-- The square of any junction sign on a connected page is `1`. -/
theorem page_sign_sq (e : E) : (G.sign e : ℤ) * G.sign e = 1 := by
  rcases Int.units_eq_one_or (G.sign e) with h | h <;> simp [h]

/-- `G.oFst e` is surjective on every junction `e`, since `G.oSnd e` is surjective and they
differ by a unit sign (X l.2697–2698, 2797). -/
theorem page_oFst_surjective (e : E) : Function.Surjective (G.oFst e) := by
  intro z
  obtain ⟨v, hv⟩ := G.oSnd_surjective e ((G.sign e : ℤ) * z)
  refine ⟨v, ?_⟩
  rw [G.oFst_apply, hv, ← mul_assoc, page_sign_sq, one_mul]

variable [DecidableEq ι]

/-- Evaluating the primitive pair `G.rel e` at `G.fst e` gives `1`. -/
theorem page_rel_fst (e : E) : G.rel e (G.fst e) = 1 := by
  simp [Page.rel, G.fst_ne_snd]

/-- Evaluating the primitive pair `G.rel e` at `G.snd e` gives `-G.sign e`. -/
theorem page_rel_snd (e : E) : G.rel e (G.snd e) = -(G.sign e : ℤ) := by
  simp [Page.rel, (G.fst_ne_snd e e).symm]

/-- Evaluating `G.rel e` at any incidence of a different junction `e' ≠ e` gives `0`. -/
theorem page_rel_fst_ne {e e' : E} (h : e ≠ e') : G.rel e (G.fst e') = 0 := by
  simp [Page.rel, G.fst_eq_fst, h, G.fst_ne_snd]

/-- Evaluating `G.rel e` at `G.snd e'` for `e' ≠ e` gives `0`. -/
theorem page_rel_snd_ne {e e' : E} (h : e ≠ e') : G.rel e (G.snd e') = 0 := by
  simp [Page.rel, G.snd_eq_snd, h, (G.fst_ne_snd e e').symm]

/-- The defect of `G.rel e` vanishes at every junction `e'` (X l.2798–2799). -/
theorem page_defect_rel (e e' : E) : G.defect e' (G.rel e) = 0 := by
  by_cases h : e = e'
  · subst h
    simp [Page.defect, page_rel_fst, page_rel_snd]
  · simp [Page.defect, page_rel_fst_ne G h, page_rel_snd_ne G h]

/-- Every element of `G.C₁` has zero defect at every junction. -/
theorem page_defect_of_mem_C₁ {x : ι → ℤ} (hx : x ∈ G.C₁) (e : E) :
    G.defect e x = 0 :=
  G.C₁_le_ker_defect e hx

/-- Every element of `G.C₁` has zero parity at every incidence. -/
theorem page_parityAt_of_mem_C₁ {x : ι → ℤ} (hx : x ∈ G.C₁) (i : ι) :
    Page.parityAt i x = 0 :=
  G.C₁_le_ker_parityAt i hx

/-- The explicit odd torsion generator in `AddCommGroup.torsion G.B` for a finite connected
page (X l.2801–2802). -/
def pageOddClass [Fintype E] : AddCommGroup.torsion G.B :=
  ⟨QuotientAddGroup.mk ⟨G.oddTuple, G.oddTuple_mem⟩, by
    rw [AddCommGroup.mem_torsion, isOfFinAddOrder_iff_nsmul_eq_zero]
    refine ⟨2, two_pos, ?_⟩
    rw [← QuotientAddGroup.mk_nsmul, Page.mk_eq_zero, AddSubgroup.coe_nsmul]
    exact G.two_nsmul_oddTuple_mem⟩

/-- The parity of `pageOddClass` at any junction is `1 ∈ ZMod 2` (X l.2801–2802). -/
theorem page_torsionParity_oddClass [Fintype E] (e₀ : E) :
    G.torsionParity e₀ (pageOddClass G) = 1 :=
  G.oddTuple_apply (G.fst e₀)

/-- `pageOddClass` is nonzero on every nonempty finite connected page (X l.2801–2802). -/
theorem page_oddClass_ne_zero [Fintype E] [Nonempty E] : pageOddClass G ≠ 0 := by
  intro h
  have e₀ : E := Classical.arbitrary E
  have h1 := page_torsionParity_oddClass G e₀
  rw [h, map_zero] at h1
  exact zero_ne_one h1

/-- Doubling `pageOddClass` gives zero in `AddCommGroup.torsion G.B` (X l.2802). -/
theorem page_two_nsmul_oddClass [Fintype E] : 2 • pageOddClass G = 0 := by
  apply Subtype.ext
  change (2 • QuotientAddGroup.mk ⟨G.oddTuple, G.oddTuple_mem⟩ : G.B) = 0
  rw [← QuotientAddGroup.mk_nsmul, Page.mk_eq_zero, AddSubgroup.coe_nsmul]
  exact G.two_nsmul_oddTuple_mem

/-- Every torsion element of a single connected page quotient is killed by `2`
(X l.2797–2803). -/
theorem page_two_nsmul_torsion [Finite E] [Nonempty E]
    (x : AddCommGroup.torsion G.B) : 2 • x = 0 := by
  apply G.torsionEquiv.injective
  rw [map_nsmul, map_zero]
  simp [show (2 : ZMod 2) = 0 from rfl]

/-- Negation fixes every torsion element of a single connected page quotient. -/
theorem page_neg_torsion [Finite E] [Nonempty E]
    (x : AddCommGroup.torsion G.B) : -x = x := by
  apply Eq.symm
  exact eq_neg_iff_add_eq_zero.mpr
    (by simpa [two_nsmul] using page_two_nsmul_torsion G x)

/-- On a connected page, `G.torsionParity e₀` is independent of the chosen junction `e₀`
(X l.2799–2803). -/
theorem page_torsionParity_eq (e₀ e₁ : E)
    (x : AddCommGroup.torsion G.B) :
    G.torsionParity e₀ x = G.torsionParity e₁ x := by
  rcases x with ⟨q, hq⟩
  obtain ⟨c, rfl⟩ := QuotientAddGroup.mk_surjective q
  obtain ⟨n, hn, hnc⟩ :=
    isOfFinAddOrder_iff_nsmul_eq_zero.mp ((AddCommGroup.mem_torsion _).mp hq)
  rw [← QuotientAddGroup.mk_nsmul, Page.mk_eq_zero, AddSubgroup.coe_nsmul] at hnc
  exact G.parity_eq c.property (G.defect_eq_zero hn.ne' hnc) e₀ e₁

/-- Every torsion element of a nonempty finite connected page is either `0` or `pageOddClass`
(X l.2797–2803). -/
theorem page_torsion_eq_zero_or_oddClass [Fintype E] [Nonempty E]
    (x : AddCommGroup.torsion G.B) :
    x = 0 ∨ x = pageOddClass G := by
  have e₀ : E := Classical.arbitrary E
  have hv : G.torsionParity e₀ x = 0 ∨ G.torsionParity e₀ x = 1 := by
    rcases h : G.torsionParity e₀ x with ⟨val, hlt⟩
    interval_cases val
    · exact Or.inl rfl
    · exact Or.inr rfl
  rcases hv with h0 | h1
  · exact Or.inl (G.torsionParity_injective e₀ (h0.trans (map_zero _).symm))
  · exact Or.inr (G.torsionParity_injective e₀
      (h1.trans (page_torsionParity_oddClass G e₀).symm))

/-- The torsion subgroup of a finite connected page quotient is finite. -/
theorem page_torsion_finite [Finite E] [Nonempty E] :
    Finite (AddCommGroup.torsion G.B) :=
  Finite.of_equiv (ZMod 2) G.torsionEquiv.symm.toEquiv

omit [DecidableEq ι] in
/-- **Cross-leaf structure theorem (`PageChargeTorsion` + `InterfaceCharge` + `ChargeStructure`)**:
for a finite connected page, `G.C₀` and `G.B` are finitely generated, and `G.B` decomposes
additively as `(Fin r → ℤ) × ZMod 2` for some rank `r` (X l.2790–2803). -/
theorem page_C₀_fg [Finite E] : IsAddFG G.C₀ := by
  have : Finite ι := Finite.of_equiv (E ⊕ E) G.inc
  exact NeutralSewing.Interface.addSubgroup_intPi_fg G.C₀

/-- The page quotient `G.B` of a finite connected page is finitely generated. -/
theorem page_B_fg [Finite E] : IsAddFG G.B := by
  have : IsAddFG G.C₀ := page_C₀_fg G
  exact NeutralSewing.Interface.quotient_fg _

/-- Complete additive structure of a single finite connected page quotient `G.B`:
`G.B ≃+ (Fin r → ℤ) × ZMod 2` (Leaves 6 & 10). -/
theorem page_B_structure [Finite E] [Nonempty E] :
    ∃ r : ℕ, Nonempty (G.B ≃+ (Fin r → ℤ) × ZMod 2) := by
  have : IsAddFG G.B := page_B_fg G
  obtain ⟨r, ⟨e⟩⟩ := free_prod_torsion G.B
  exact ⟨r, ⟨e.trans (AddEquiv.prodCongr (AddEquiv.refl _) G.torsionEquiv)⟩⟩

end SinglePageTorsion

section ThreePageSum

variable {ι₁ P₁ E₁ ι₂ P₂ E₂ ι₃ P₃ E₃ : Type*}
variable [Finite E₁] [Nonempty E₁] [Finite E₂] [Nonempty E₂] [Finite E₃] [Nonempty E₃]
variable [DecidableEq ι₁] [DecidableEq ι₂] [DecidableEq ι₃]
variable (G₁ : Page ι₁ P₁ E₁) (G₂ : Page ι₂ P₂ E₂) (G₃ : Page ι₃ P₃ E₃)

/-- The cardinality of the torsion subgroup of a product is the product of the cardinalities. -/
theorem card_torsion_prod {G H : Type*} [AddCommGroup G] [AddCommGroup H] :
    Nat.card (AddCommGroup.torsion (G × H)) =
      Nat.card (AddCommGroup.torsion G) * Nat.card (AddCommGroup.torsion H) := by
  rw [Nat.card_congr torsionProdEquiv.toEquiv, Nat.card_prod]

/-- Every torsion element of the three-page sum `B_Σ = B₁ × B₂ × B₃` is killed by `2`
(X l.2797–2803). -/
theorem pageSum_two_nsmul_torsion (x : AddCommGroup.torsion (PageSum G₁ G₂ G₃)) :
    2 • x = 0 := by
  apply (pageTorsionEquiv G₁ G₂ G₃).injective
  rw [map_nsmul, map_zero]
  ext <;> simp [show (2 : ZMod 2) = 0 from rfl]

/-- Negation fixes every torsion element of the three-page sum `B_Σ`. -/
theorem pageSum_neg_torsion (x : AddCommGroup.torsion (PageSum G₁ G₂ G₃)) : -x = x := by
  apply Eq.symm
  exact eq_neg_iff_add_eq_zero.mpr
    (by simpa [two_nsmul] using pageSum_two_nsmul_torsion G₁ G₂ G₃ x)

/-- The torsion subgroup of `PageSum G₁ G₂ G₃` is finite of order `2 ^ 3 = 8`. -/
theorem pageSum_torsion_finite :
    Finite (AddCommGroup.torsion (PageSum G₁ G₂ G₃)) :=
  Finite.of_equiv (ZMod 2 × ZMod 2 × ZMod 2) (pageTorsionEquiv G₁ G₂ G₃).symm.toEquiv

/-- The order of the three-page torsion factors explicitly as `2 * 2 * 2 = 2 ^ 3 = 8`. -/
theorem card_pageTorsion_factorization :
    Nat.card (AddCommGroup.torsion (PageSum G₁ G₂ G₃)) =
      Nat.card (AddCommGroup.torsion G₁.B) *
      (Nat.card (AddCommGroup.torsion G₂.B) * Nat.card (AddCommGroup.torsion G₃.B)) ∧
    Nat.card (AddCommGroup.torsion (PageSum G₁ G₂ G₃)) = 2 ^ 3 := by
  refine ⟨?_, by rw [card_pageTorsion]; norm_num⟩
  rw [card_pageTorsion, G₁.card_torsion, G₂.card_torsion, G₃.card_torsion]

omit [Nonempty E₁] [Nonempty E₂] [Nonempty E₃] in
/-- The three-page sum `PageSum G₁ G₂ G₃` is finitely generated. -/
theorem pageSum_fg : IsAddFG (PageSum G₁ G₂ G₃) := by
  have : IsAddFG G₁.B := page_B_fg G₁
  have : IsAddFG G₂.B := page_B_fg G₂
  have : IsAddFG G₃.B := page_B_fg G₃
  infer_instance

/-- Complete additive structure of the three-page sum `B_Σ` (Leaves 6, 7, 10):
`PageSum G₁ G₂ G₃ ≃+ (Fin r → ℤ) × (ZMod 2 × ZMod 2 × ZMod 2)`. -/
theorem pageSum_structure :
    ∃ r : ℕ, Nonempty (PageSum G₁ G₂ G₃ ≃+ (Fin r → ℤ) × (ZMod 2 × ZMod 2 × ZMod 2)) := by
  have : IsAddFG (PageSum G₁ G₂ G₃) := pageSum_fg G₁ G₂ G₃
  obtain ⟨r, ⟨e⟩⟩ := free_prod_torsion (PageSum G₁ G₂ G₃)
  exact ⟨r, ⟨e.trans (AddEquiv.prodCongr (AddEquiv.refl _) (pageTorsionEquiv G₁ G₂ G₃))⟩⟩

/-- Explicit basis of the three-page torsion `(ℤ/2)³`: the three elements corresponding to
the odd class on each individual Heegaard page (X l.2797–2803). -/
theorem pageSum_exists_three_basis :
    ∃ e₁ e₂ e₃ : AddCommGroup.torsion (PageSum G₁ G₂ G₃),
      pageTorsionEquiv G₁ G₂ G₃ e₁ = (1, 0, 0) ∧
      pageTorsionEquiv G₁ G₂ G₃ e₂ = (0, 1, 0) ∧
      pageTorsionEquiv G₁ G₂ G₃ e₃ = (0, 0, 1) ∧
      e₁ ≠ 0 ∧ e₂ ≠ 0 ∧ e₃ ≠ 0 := by
  let E := pageTorsionEquiv G₁ G₂ G₃
  refine ⟨E.symm (1, 0, 0), E.symm (0, 1, 0), E.symm (0, 0, 1),
    E.apply_symm_apply _, E.apply_symm_apply _, E.apply_symm_apply _, ?_, ?_, ?_⟩
  · intro h
    have := congrArg E h
    simp only [E.apply_symm_apply, map_zero] at this
    exact one_ne_zero (congrArg Prod.fst this)
  · intro h
    have := congrArg E h
    simp only [E.apply_symm_apply, map_zero] at this
    exact one_ne_zero (congrArg (fun p : ZMod 2 × ZMod 2 × ZMod 2 => p.2.1) this)
  · intro h
    have := congrArg E h
    simp only [E.apply_symm_apply, map_zero] at this
    exact one_ne_zero (congrArg (fun p : ZMod 2 × ZMod 2 × ZMod 2 => p.2.2) this)

end ThreePageSum

section PolygonMatchTorsion

/-- The lengths of the four polygon match lists are `4, 2, 3, 2`, summing to the `11`
exterior slots of `Y` (X l.2823–2829). -/
theorem chargeKList_lengths_sum :
    (∑ j : Fin 4, (chargeKList j).length) = 11 := by
  decide

/-- The zero-step polygon transport is the identity matrix on every polygon. -/
theorem chargeTransport_zero (j : Fin 4) : chargeTransport j 0 = 1 := by
  fin_cases j <;> decide

/-- Every polygon midpoint matrix has determinant `1`. -/
theorem det_chargeMidpoint (j : Fin 4) : (chargeMidpoint j).det = 1 := by
  fin_cases j <;> decide

/-- Every match twist matrix `matchT k` has determinant `1`. -/
theorem det_matchT (k : ℤ) : (matchT k).det = 1 := by
  simp [matchT, Matrix.det_fin_two]

/-- Every single polygon transport step has determinant `1`. -/
theorem det_chargeStep (j : Fin 4) (k : ℤ) : (chargeStep j k).det = 1 := by
  rw [chargeStep, Matrix.det_mul, det_chargeMidpoint, det_matchT, one_mul]

/-- Every partial polygon transport matrix has determinant `1` (in particular, all return
monodromies `-1` lie in `SL₂(ℤ)`). -/
theorem det_chargeTransport (j : Fin 4) (n : ℕ) : (chargeTransport j n).det = 1 := by
  unfold chargeTransport
  have hfold : ∀ (l : List ℤ) (A : Matrix (Fin 2) (Fin 2) ℤ),
      A.det = 1 → (l.foldl (fun P k => chargeStep j k * P) A).det = 1 := by
    intro l
    induction l with
    | nil => intro A hA; exact hA
    | cons k ks ih =>
      intro A hA
      exact ih (chargeStep j k * A) (by rw [Matrix.det_mul, det_chargeStep, hA, mul_one])
  exact hfold _ 1 Matrix.det_one

/-- `slotOffset` vanishes at zero. -/
theorem slotOffset_zero (i : Fin 11) : slotOffset i 0 = 0 := by
  simp [slotOffset]

/-- `evenEmbed` is injective on `Fin 4 → ℤ × ℤ`. -/
theorem evenEmbed_injective : Function.Injective evenEmbed := by
  intro m m' h
  funext j
  have h1 := congrArg Prod.fst (congrFun h j)
  have h2 := congrArg Prod.snd (congrFun h j)
  simp only [evenEmbed, AddMonoidHom.coe_mk, ZeroHom.coe_mk] at h1 h2
  ext
  · exact_mod_cast (mul_right_inj' two_ne_zero).1 h1
  · exact_mod_cast (mul_right_inj' two_ne_zero).1 h2

/-- Every actual slot relation `evenEmbed m` lies in `chargeSaturation`. -/
theorem evenCharges_le_chargeSaturation : evenCharges ≤ chargeSaturation := by
  rintro _ ⟨m, rfl⟩
  refine ⟨0, fun i => ⟨slotRelation m i, slotOffset_evenEmbed m i, ?_⟩⟩
  exact Int.modEq_zero_iff_dvd.2 (dvd_mul_right 2 _)

/-- `chargeRep` is additive in its two integer parameters `(a, w)`. -/
theorem chargeRep_add (a₁ w₁ a₂ w₂ : ℤ) :
    chargeRep (a₁ + a₂) (w₁ + w₂) = chargeRep a₁ w₁ + chargeRep a₂ w₂ := by
  funext j
  fin_cases j <;> ext <;> simp [chargeRep, chargeRepInt]

/-- `chargeRep 0 0` is the zero rational family. -/
theorem chargeRep_zero : chargeRep 0 0 = 0 := by
  funext j
  fin_cases j <;> ext <;> simp [chargeRep, chargeRepInt]

/-- `chargeRep (-a) (-w)` is the negation of `chargeRep a w`. -/
theorem chargeRep_neg (a w : ℤ) : chargeRep (-a) (-w) = -chargeRep a w := by
  funext j
  fin_cases j <;> ext <;> simp [chargeRep, chargeRepInt]

/-- Negation fixes every element of `MatchChargeTorsion` (X l.2843). -/
theorem neg_matchChargeTorsion (x : MatchChargeTorsion) : -x = x := by
  apply Eq.symm
  exact eq_neg_iff_add_eq_zero.mpr
    (by simpa [two_nsmul] using two_nsmul_matchChargeTorsion x)

/-- The four explicit classes in `MatchChargeTorsion` given by `chargeRep a w` for
`(a, w) ∈ {0, 1}²` are pairwise distinct and exhaust `MatchChargeTorsion` (X l.2835–2843). -/
theorem matchChargeTorsion_four_classes :
    let mk (a w : ℤ) : MatchChargeTorsion :=
      QuotientAddGroup.mk ⟨chargeRep a w, chargeRep_mem a w⟩
    (mk 0 0 ≠ mk 1 0 ∧ mk 0 0 ≠ mk 0 1 ∧ mk 0 0 ≠ mk 1 1 ∧
     mk 1 0 ≠ mk 0 1 ∧ mk 1 0 ≠ mk 1 1 ∧ mk 0 1 ≠ mk 1 1) ∧
    ∀ x : MatchChargeTorsion,
      x = mk 0 0 ∨ x = mk 1 0 ∨ x = mk 0 1 ∨ x = mk 1 1 := by
  intro mk
  have hcls : ∀ a w : ℤ,
      matchChargeTorsionEquiv (mk a w) = ((a : ZMod 2), (w : ZMod 2)) := by
    intro a w
    exact chargeClass_chargeRep a w
  have hne : ∀ a₁ w₁ a₂ w₂ : ℤ,
      ((a₁ : ZMod 2), (w₁ : ZMod 2)) ≠ ((a₂ : ZMod 2), (w₂ : ZMod 2)) →
      mk a₁ w₁ ≠ mk a₂ w₂ := by
    intro a₁ w₁ a₂ w₂ h heq
    exact h ((hcls a₁ w₁).symm.trans ((congrArg matchChargeTorsionEquiv heq).trans (hcls a₂ w₂)))
  refine ⟨⟨hne 0 0 1 0 (by decide), hne 0 0 0 1 (by decide), hne 0 0 1 1 (by decide),
           hne 1 0 0 1 (by decide), hne 1 0 1 1 (by decide), hne 0 1 1 1 (by decide)⟩, ?_⟩
  intro x
  rcases hx : matchChargeTorsionEquiv x with ⟨u, v⟩
  fin_cases u <;> fin_cases v
  · left; exact matchChargeTorsionEquiv.injective (hx.trans (hcls 0 0).symm)
  · right; right; left; exact matchChargeTorsionEquiv.injective (hx.trans (hcls 0 1).symm)
  · right; left; exact matchChargeTorsionEquiv.injective (hx.trans (hcls 1 0).symm)
  · right; right; right; exact matchChargeTorsionEquiv.injective (hx.trans (hcls 1 1).symm)

/-- Negation fixes every torsion element of `SlotChargeGroup`. -/
theorem neg_torsion_slotChargeGroup (x : AddCommGroup.torsion SlotChargeGroup) :
    -x = x := by
  apply Eq.symm
  exact eq_neg_iff_add_eq_zero.mpr
    (by simpa [two_nsmul] using slotChargeGroup_structure.2.2 x)

/-- The order of the torsion subgroup of `SlotChargeGroup` is `2 ^ 2 = 4`. -/
theorem card_torsion_slotChargeGroup_eq_pow :
    Nat.card (AddCommGroup.torsion SlotChargeGroup) = 2 ^ 2 := by
  rw [card_torsion_slotChargeGroup]; norm_num

/-- Complete additive structure of `SlotChargeGroup` (Leaves 8 & 10):
`SlotChargeGroup ≃+ (Fin r → ℤ) × (ZMod 2 × ZMod 2)`. -/
theorem slotChargeGroup_structure_zmod :
    ∃ r : ℕ, Nonempty (SlotChargeGroup ≃+ (Fin r → ℤ) × (ZMod 2 × ZMod 2)) := by
  obtain ⟨-, ⟨r, ⟨e⟩⟩, -⟩ := slotChargeGroup_structure
  exact ⟨r, ⟨e.trans (AddEquiv.prodCongr (AddEquiv.refl _) slotChargeTorsionEquivZMod)⟩⟩

end PolygonMatchTorsion

/-- **Pillar 3 Package**: unified single-page torsion, three-page sum `B_Σ`, and polygon/slot
match torsion `B_YM` (Leaves 6, 7, 8, 10). -/
structure PageAndMatchTorsionPackage (ι₁ P₁ E₁ ι₂ P₂ E₂ ι₃ P₃ E₃ : Type*)
    [Finite E₁] [Nonempty E₁] [Finite E₂] [Nonempty E₂] [Finite E₃] [Nonempty E₃]
    [DecidableEq ι₁] [DecidableEq ι₂] [DecidableEq ι₃] where
  /-- First connected Heegaard page. -/
  page₁ : Page ι₁ P₁ E₁
  /-- Second connected Heegaard page. -/
  page₂ : Page ι₂ P₂ E₂
  /-- Third connected Heegaard page. -/
  page₃ : Page ι₃ P₃ E₃

namespace PageAndMatchTorsionPackage

variable {ι₁ P₁ E₁ ι₂ P₂ E₂ ι₃ P₃ E₃ : Type*}
  [Finite E₁] [Nonempty E₁] [Finite E₂] [Nonempty E₂] [Finite E₃] [Nonempty E₃]
  [DecidableEq ι₁] [DecidableEq ι₂] [DecidableEq ι₃]
  (P : PageAndMatchTorsionPackage ι₁ P₁ E₁ ι₂ P₂ E₂ ι₃ P₃ E₃)

/-- Simultaneous summary of Pillar 3 (Leaves 6, 7, 8): single-page torsion orders `2`,
three-page torsion order `8 = 2^3` with exponent `2`, polygon transport return `-1` and
determinant `1`, injectivity of `slotRelation`, match torsion order `4 = 2^2` with exponent
`2`, and complete free-plus-`ZMod 2` structure decompositions of both `PageSum` and
`SlotChargeGroup`. -/
theorem summary :
    (Nat.card (AddCommGroup.torsion P.page₁.B) = 2 ∧
     Nat.card (AddCommGroup.torsion P.page₂.B) = 2 ∧
     Nat.card (AddCommGroup.torsion P.page₃.B) = 2) ∧
    Nat.card (AddCommGroup.torsion (PageSum P.page₁ P.page₂ P.page₃)) = 8 ∧
    (∀ x : AddCommGroup.torsion (PageSum P.page₁ P.page₂ P.page₃), 2 • x = 0) ∧
    (∀ j : Fin 4, chargeTransport j (chargeKList j).length = -1) ∧
    (∀ j : Fin 4, ∀ n : ℕ, (chargeTransport j n).det = 1) ∧
    Function.Injective slotRelation ∧
    Nat.card (AddCommGroup.torsion SlotChargeGroup) = 4 ∧
    (∀ x : AddCommGroup.torsion SlotChargeGroup, 2 • x = 0) ∧
    (∃ r : ℕ, Nonempty (PageSum P.page₁ P.page₂ P.page₃ ≃+
      (Fin r → ℤ) × (ZMod 2 × ZMod 2 × ZMod 2))) ∧
    (∃ r : ℕ, Nonempty (SlotChargeGroup ≃+ (Fin r → ℤ) × (ZMod 2 × ZMod 2))) :=
  ⟨⟨P.page₁.card_torsion, P.page₂.card_torsion, P.page₃.card_torsion⟩,
   card_pageTorsion P.page₁ P.page₂ P.page₃,
   pageSum_two_nsmul_torsion P.page₁ P.page₂ P.page₃,
   chargeTransport_return,
   det_chargeTransport,
   slotRelation_injective,
   card_torsion_slotChargeGroup,
   slotChargeGroup_structure.2.2,
   pageSum_structure P.page₁ P.page₂ P.page₃,
   slotChargeGroup_structure_zmod⟩

end PageAndMatchTorsionPackage

end PageAndMatchTorsion

/-!
## Section 4: Proposition 5.2 assembly (`Γ`), abelian group structure & multi-recipient gradings
-/

section GammaStructureRecipients

open ExoticS4 ExoticS4.PageCharge ExoticS4.PageTorsionSum ExoticS4.ChargeTorsion
open ExoticS4.GammaTorsion ExoticS4.ChargeStructure ExoticS4.ChargeRecipients
open DirectSum TensorProduct

section GeneralAbelianStructure

variable (G : Type*) [AddCommGroup G] [Module.Finite ℤ G]

/-- Every finitely generated abelian group decomposes as a finite-rank free abelian group
times a finite direct sum of cyclic groups `ZMod (d i)` with `1 < d i` (X l.2790–2796). -/
theorem exists_free_prod_directSum_zmod :
    ∃ (r : ℕ) (ι : Type) (_ : Fintype ι) (d : ι → ℕ),
      (∀ i, 1 < d i) ∧ Nonempty (G ≃+ (Fin r → ℤ) × ⨁ i, ZMod (d i)) := by
  obtain ⟨r, ⟨ef⟩⟩ := free_prod_torsion G
  obtain ⟨ι, inst, d, hd, ⟨et⟩⟩ := exists_torsion_equiv_directSum_zmod G
  exact ⟨r, ι, inst, d, hd, ⟨ef.trans (AddEquiv.prodCongr (AddEquiv.refl _) et)⟩⟩

/-- The quotient of a finitely generated abelian group by its torsion subgroup is
torsion-free. -/
theorem torsionQuotient_torsion_eq_bot :
    AddCommGroup.torsion (G ⧸ AddCommGroup.torsion G) = ⊥ := by
  obtain ⟨r, ⟨e⟩⟩ := torsionQuotient_free G
  ext x
  simp only [AddCommGroup.mem_torsion, isOfFinAddOrder_iff_nsmul_eq_zero, AddSubgroup.mem_bot]
  constructor
  · rintro ⟨n, hn, hnx⟩
    apply e.injective
    rw [map_zero]
    funext i
    have hi : n • e x i = 0 := congrFun ((map_nsmul e n x).symm.trans (by rw [hnx, map_zero])) i
    simp only [nsmul_eq_mul, mul_eq_zero, Nat.cast_eq_zero, hn.ne', false_or] at hi
    exact hi
  · rintro rfl
    exact ⟨1, one_pos, by simp⟩

/-- **Cross-leaf structure theorem (`InterfaceCharge` + `ChargeStructure`)**: the one-color
charge group `SewingCharge pages exterior marks` splits into a finite-rank free summand
times a finite torsion subgroup (X l.2790–2796). -/
theorem sewingCharge_structure {Cuff Pants Slot Seam Match : Type}
    [Finite Cuff] [Fintype Slot] [Finite Match]
    (pages : NeutralSewing.Interface Cuff Pants)
    (exterior : NeutralSewing.Interface Slot Seam)
    (marks : NeutralSewing.Interface.MatchMarks Slot Match) :
    Finite (AddCommGroup.torsion (NeutralSewing.SewingCharge pages exterior marks)) ∧
      ∃ r : ℕ, Nonempty (NeutralSewing.SewingCharge pages exterior marks ≃+
        (Fin r → ℤ) × AddCommGroup.torsion (NeutralSewing.SewingCharge pages exterior marks)) := by
  have : IsAddFG (NeutralSewing.SewingCharge pages exterior marks) :=
    NeutralSewing.sewingCharge_fg pages exterior marks
  exact ⟨fg_torsion_finite _, free_prod_torsion _⟩

end GeneralAbelianStructure

section SingleRecipientGamma

variable {ι₁ P₁ E₁ ι₂ P₂ E₂ ι₃ P₃ E₃ : Type*}
variable [Finite E₁] [Nonempty E₁] [Finite E₂] [Nonempty E₂] [Finite E₃] [Nonempty E₃]
variable [DecidableEq ι₁] [DecidableEq ι₂] [DecidableEq ι₃]
variable (G₁ : Page ι₁ P₁ E₁) (G₂ : Page ι₂ P₂ E₂) (G₃ : Page ι₃ P₃ E₃)

/-- Adding any torsion element of `Γ` to itself gives zero (X l.2795–2796). -/
theorem gamma_torsion_add_self (x : AddCommGroup.torsion (Gamma G₁ G₂ G₃)) :
    x + x = 0 := by
  simpa [two_nsmul] using two_nsmul_torsion_gamma G₁ G₂ G₃ x

/-- Subtraction equals addition on the torsion subgroup of `Γ`. -/
theorem gamma_torsion_sub_eq_add (x y : AddCommGroup.torsion (Gamma G₁ G₂ G₃)) :
    x - y = x + y := by
  rw [sub_eq_add_neg, neg_torsion y]

/-- Every even natural multiple kills every torsion element of `Γ`. -/
theorem gamma_torsion_even_nsmul (n : ℕ) (x : AddCommGroup.torsion (Gamma G₁ G₂ G₃)) :
    (2 * n) • x = 0 := by
  rw [mul_comm, mul_nsmul, two_nsmul_torsion_gamma]

/-- Every odd natural multiple fixes every torsion element of `Γ`. -/
theorem gamma_torsion_odd_nsmul (n : ℕ) (x : AddCommGroup.torsion (Gamma G₁ G₂ G₃)) :
    (2 * n + 1) • x = x := by
  rw [add_nsmul, one_nsmul, gamma_torsion_even_nsmul, zero_add]

/-- Every even integer multiple kills every torsion element of `Γ`. -/
theorem gamma_torsion_even_zsmul (n : ℤ) (x : AddCommGroup.torsion (Gamma G₁ G₂ G₃)) :
    (2 * n) • x = 0 := by
  rw [mul_comm, mul_zsmul]
  have h2 : (2 : ℤ) • x = 0 := by
    simpa [two_zsmul, two_nsmul] using two_nsmul_torsion_gamma G₁ G₂ G₃ x
  rw [h2, smul_zero]

/-- Every odd integer multiple fixes every torsion element of `Γ`. -/
theorem gamma_torsion_odd_zsmul (n : ℤ) (x : AddCommGroup.torsion (Gamma G₁ G₂ G₃)) :
    (2 * n + 1) • x = x := by
  rw [add_zsmul, one_zsmul, gamma_torsion_even_zsmul, zero_add]

/-- The torsion subgroup of `Γ` is finite of order `2 ^ 5 = 32`. -/
theorem gamma_torsion_finite : Finite (AddCommGroup.torsion (Gamma G₁ G₂ G₃)) :=
  Finite.of_equiv (Fin 5 → ZMod 2) (gammaTorsionEquivPi G₁ G₂ G₃).symm.toEquiv

/-- The order `32` of `Γ_tors` factors explicitly as `8 * 4 = 2 ^ 3 * 2 ^ 2 = 2 ^ 5`
across the three Heegaard pages and the match presentation (X l.2795–2844). -/
theorem card_torsion_gamma_factorization :
    Nat.card (AddCommGroup.torsion (Gamma G₁ G₂ G₃)) =
      Nat.card (AddCommGroup.torsion (PageSum G₁ G₂ G₃)) *
      Nat.card (AddCommGroup.torsion SlotChargeGroup) ∧
    Nat.card (AddCommGroup.torsion (Gamma G₁ G₂ G₃)) = 2 ^ 5 := by
  refine ⟨?_, by rw [card_torsion_gamma]; norm_num⟩
  rw [card_torsion_gamma, card_pageTorsion, card_torsion_slotChargeGroup]

omit [Nonempty E₁] [Nonempty E₂] [Nonempty E₃] in
/-- The single-recipient charge group `Γ` is finitely generated. -/
theorem gamma_fg : IsAddFG (Gamma G₁ G₂ G₃) := by
  have : IsAddFG (PageSum G₁ G₂ G₃) := pageSum_fg G₁ G₂ G₃
  have : IsAddFG slotLattice := NeutralSewing.Interface.addSubgroup_intPi_fg slotLattice
  have : IsAddFG SlotChargeGroup := NeutralSewing.Interface.quotient_fg _
  infer_instance

/-- **Complete structure of `Γ`** (Proposition 5.2 + `ChargeStructure`, Leaves 6–10):
`Gamma G₁ G₂ G₃ ≃+ (Fin r → ℤ) × (Fin 5 → ZMod 2)` for some finite rank `r`. -/
theorem gamma_structure_pi :
    ∃ r : ℕ, Nonempty (Gamma G₁ G₂ G₃ ≃+ (Fin r → ℤ) × (Fin 5 → ZMod 2)) := by
  have : IsAddFG (Gamma G₁ G₂ G₃) := gamma_fg G₁ G₂ G₃
  obtain ⟨r, ⟨e⟩⟩ := free_prod_torsion (Gamma G₁ G₂ G₃)
  exact ⟨r, ⟨e.trans (AddEquiv.prodCongr (AddEquiv.refl _) (gammaTorsionEquivPi G₁ G₂ G₃))⟩⟩

/-- Reading the five `ZMod 2` coordinates of `gammaTorsionEquivPi` recovers the five
components of `gammaTorsionEquiv`. -/
theorem gammaTorsionEquivPi_coords (x : AddCommGroup.torsion (Gamma G₁ G₂ G₃)) :
    let y := gammaTorsionEquiv G₁ G₂ G₃ x
    let f := gammaTorsionEquivPi G₁ G₂ G₃ x
    f 0 = y.1 ∧ f 1 = y.2.1 ∧ f 2 = y.2.2.1 ∧ f 3 = y.2.2.2.1 ∧ f 4 = y.2.2.2.2 :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Explicit 5-element `ZMod 2`-basis of `AddCommGroup.torsion (Gamma G₁ G₂ G₃)`: the five
basis classes map to `Pi.single j 1` under `gammaTorsionEquivPi` (X l.2795–2844). -/
theorem gamma_torsion_exists_five_basis :
    ∃ b : Fin 5 → AddCommGroup.torsion (Gamma G₁ G₂ G₃),
      (∀ j, gammaTorsionEquivPi G₁ G₂ G₃ (b j) = Pi.single j 1) ∧
      (∀ j, b j ≠ 0) ∧
      (∀ x : AddCommGroup.torsion (Gamma G₁ G₂ G₃),
        x = ∑ j : Fin 5, (gammaTorsionEquivPi G₁ G₂ G₃ x j).val • b j) := by
  let E := gammaTorsionEquivPi G₁ G₂ G₃
  refine ⟨fun j => E.symm (Pi.single j 1), fun j => E.apply_symm_apply _, ?_, ?_⟩
  · intro j hj
    have h0 : E (E.symm (Pi.single j (1 : ZMod 2))) = 0 := by
      simp [hj]
    rw [E.apply_symm_apply] at h0
    have h1 := congrFun h0 j
    simp at h1
  · intro x
    apply E.injective
    rw [map_sum]
    funext i
    simp only [Finset.sum_apply, map_nsmul, E.apply_symm_apply]
    rw [Finset.sum_eq_single i]
    · simp [nsmul_eq_mul]
      rfl
    · intro j _ hji
      simp [hji.symm]
    · intro hi
      exact absurd (Finset.mem_univ i) hi

end SingleRecipientGamma

section MultiRecipientTensorGradings

section ProjAlgebra

variable (R : Type*) [Semiring R] {ι : Type*} [DecidableEq ι] (M : ι → Type*)
  [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)]

/-- `proj R M i` is an idempotent linear endomorphism of `⨁ i, M i` (X l.3092). -/
theorem proj_comp_self (i : ι) :
    proj R M i ∘ₗ proj R M i = proj R M i :=
  LinearMap.ext (proj_proj R M i)

/-- Projections onto distinct degrees are mutually orthogonal (`proj i ∘ proj j = 0`). -/
theorem proj_comp_ne {i j : ι} (h : i ≠ j) :
    proj R M i ∘ₗ proj R M j = 0 := by
  ext k x
  by_cases hk : k = j
  · subst hk
    simp [proj, DirectSum.component.of, h.symm]
  · simp [proj, DirectSum.component.of, hk]

/-- Composing `proj R M i` with the inclusion `lof R ι M i` of degree `i` returns `lof`. -/
theorem proj_comp_lof_same (i : ι) :
    proj R M i ∘ₗ lof R ι M i = lof R ι M i := by
  ext x
  simp [proj]

/-- Composing `proj R M i` with `lof R ι M j` for `j ≠ i` vanishes. -/
theorem proj_comp_lof_ne {i j : ι} (h : j ≠ i) :
    proj R M i ∘ₗ lof R ι M j = 0 := by
  ext x
  simp [proj, DirectSum.component.of, h]

/-- Reading degree `i` after projecting onto degree `i` equals `component R ι M i`. -/
theorem component_comp_proj_same (i : ι) :
    component R ι M i ∘ₗ proj R M i = component R ι M i := by
  ext j x
  by_cases hj : j = i
  · subst hj
    simp [proj]
  · simp [proj, DirectSum.component.of, hj]

/-- Reading degree `i` after projecting onto a different degree `j ≠ i` vanishes. -/
theorem component_comp_proj_ne {i j : ι} (h : j ≠ i) :
    component R ι M i ∘ₗ proj R M j = 0 := by
  ext k x
  by_cases hk : k = j
  · subst hk
    simp [proj, DirectSum.component.of, h]
  · simp [proj, DirectSum.component.of, hk]

end ProjAlgebra

section TwoFactorZeroIdempotent

variable (R : Type*) [CommSemiring R] {ι₁ ι₂ : Type*}
  [Zero ι₁] [Zero ι₂] [DecidableEq ι₁] [DecidableEq ι₂]
  (M₁ : ι₁ → Type*) (M₂ : ι₂ → Type*)
  [∀ i, AddCommMonoid (M₁ i)] [∀ i, Module R (M₁ i)]
  [∀ i, AddCommMonoid (M₂ i)] [∀ i, Module R (M₂ i)]

/-- **Zero-degree idempotent for two recipients** (X l.3089–3093): the tensor product of the
two zero-degree idempotents corresponds under `TensorProduct.directSum` to the zero-degree
idempotent of the `(ι₁ × ι₂)`-graded tensor product. -/
theorem directSum_zero_proj :
    (TensorProduct.directSum R R M₁ M₂).toLinearMap ∘ₗ
        TensorProduct.map (proj R M₁ 0) (proj R M₂ 0) =
      proj R (fun i : ι₁ × ι₂ => M₁ i.1 ⊗[R] M₂ i.2) (0, 0) ∘ₗ
        (TensorProduct.directSum R R M₁ M₂).toLinearMap :=
  directSum_comp_map_proj R M₁ M₂ (0, 0)

/-- The degree-`(0, 0)` component of a tensor product of two graded modules is the tensor
product of their degree-`0` components (X l.3089–3091). -/
theorem component_zero_comp_directSum :
    component R (ι₁ × ι₂) (fun i => M₁ i.1 ⊗[R] M₂ i.2) (0, 0) ∘ₗ
        (TensorProduct.directSum R R M₁ M₂).toLinearMap =
      TensorProduct.map (component R ι₁ M₁ 0) (component R ι₂ M₂ 0) :=
  component_comp_directSum R M₁ M₂ (0, 0)

/-- The tensor product of the two zero-degree projections is itself an idempotent. -/
theorem map_zero_proj_idem :
    TensorProduct.map (proj R M₁ 0) (proj R M₂ 0) ∘ₗ
        TensorProduct.map (proj R M₁ 0) (proj R M₂ 0) =
      TensorProduct.map (proj R M₁ 0) (proj R M₂ 0) := by
  rw [← TensorProduct.map_comp, proj_comp_self, proj_comp_self]

end TwoFactorZeroIdempotent

section FamilyZeroIdempotent

variable (R : Type*) [CommSemiring R] {ι : Type*} {Γ : ι → Type*}
  [∀ j, Zero (Γ j)] (M : ∀ j, Γ j → Type*)
  [∀ j γ, AddCommMonoid (M j γ)] [∀ j γ, Module R (M j γ)]

/-- **Zero-degree idempotent for `m` recipients** (X l.3089–3093): for any finite family of
graded modules, the tensor product of the individual zero-degree projections corresponds
under `PiTensorProduct.ofDirectSumEquiv` to the zero-degree projection of the
`(∀ j, Γ j)`-graded tensor product. -/
theorem ofDirectSumEquiv_zero_proj [Fintype ι] [∀ j, DecidableEq (Γ j)] :
    (PiTensorProduct.ofDirectSumEquiv (R := R) (M := M)).toLinearMap ∘ₗ
        PiTensorProduct.map (fun j => proj R (M j) 0) =
      proj R (fun p : ∀ j, Γ j => ⨂[R] j, M j (p j)) 0 ∘ₗ
        (PiTensorProduct.ofDirectSumEquiv (R := R) (M := M)).toLinearMap :=
  ofDirectSumEquiv_comp_map_proj R M 0

/-- The degree-`0` component of the tensor product of a finite family of graded modules is
the tensor product of the degree-`0` components (X l.3089–3091). -/
theorem component_zero_comp_ofDirectSumEquiv [Finite ι] :
    component R (∀ j, Γ j) (fun p => ⨂[R] j, M j (p j)) 0 ∘ₗ
        (PiTensorProduct.ofDirectSumEquiv (R := R) (M := M)).toLinearMap =
      PiTensorProduct.map (fun j => component R (Γ j) (M j) 0) :=
  component_comp_ofDirectSumEquiv R M 0

end FamilyZeroIdempotent

section GammaPowAssembly

variable {ι₁ P₁ E₁ ι₂ P₂ E₂ ι₃ P₃ E₃ : Type*}
variable [Finite E₁] [Nonempty E₁] [Finite E₂] [Nonempty E₂] [Finite E₃] [Nonempty E₃]
variable [DecidableEq ι₁] [DecidableEq ι₂] [DecidableEq ι₃]
variable (G₁ : Page ι₁ P₁ E₁) (G₂ : Page ι₂ P₂ E₂) (G₃ : Page ι₃ P₃ E₃)

/-- For `m` recipients, the torsion subgroup of `GammaPow m G₁ G₂ G₃` has order
`32 ^ m = 2 ^ (5 * m)` (X l.3096–3097). -/
theorem card_torsion_gamma_pow_eq_32_pow (m : ℕ) :
    Nat.card (AddCommGroup.torsion (GammaPow m G₁ G₂ G₃)) = 32 ^ m :=
  card_torsion_pow m (card_torsion_gamma G₁ G₂ G₃)

/-- Zero recipients have trivial torsion subgroup of order `1`. -/
theorem card_torsion_gamma_pow_zero :
    Nat.card (AddCommGroup.torsion (GammaPow 0 G₁ G₂ G₃)) = 1 := by
  rw [card_torsion_gamma_pow 0 G₁ G₂ G₃]
  norm_num

/-- One recipient recovers the single-recipient order `32`. -/
theorem card_torsion_gamma_pow_one :
    Nat.card (AddCommGroup.torsion (GammaPow 1 G₁ G₂ G₃)) = 32 := by
  rw [card_torsion_gamma_pow_eq_32_pow, pow_one]

/-- Adding one more recipient multiplies the torsion order by `32`. -/
theorem card_torsion_gamma_pow_succ (m : ℕ) :
    Nat.card (AddCommGroup.torsion (GammaPow (m + 1) G₁ G₂ G₃)) =
      32 * Nat.card (AddCommGroup.torsion (GammaPow m G₁ G₂ G₃)) := by
  rw [card_torsion_gamma_pow_eq_32_pow, card_torsion_gamma_pow_eq_32_pow, pow_succ, mul_comm]

/-- Negation fixes every torsion element of the `m`-recipient charge group `Γ^m`. -/
theorem gammaPow_neg_torsion (m : ℕ)
    (x : AddCommGroup.torsion (GammaPow m G₁ G₂ G₃)) : -x = x := by
  apply Eq.symm
  exact eq_neg_iff_add_eq_zero.mpr
    (by simpa [two_nsmul] using two_nsmul_torsion_gamma_pow m G₁ G₂ G₃ x)

/-- Adding any torsion element of `Γ^m` to itself gives zero. -/
theorem gammaPow_torsion_add_self (m : ℕ)
    (x : AddCommGroup.torsion (GammaPow m G₁ G₂ G₃)) : x + x = 0 := by
  simpa [two_nsmul] using two_nsmul_torsion_gamma_pow m G₁ G₂ G₃ x

/-- Subtraction equals addition on the torsion subgroup of `Γ^m`. -/
theorem gammaPow_torsion_sub_eq_add (m : ℕ)
    (x y : AddCommGroup.torsion (GammaPow m G₁ G₂ G₃)) : x - y = x + y := by
  rw [sub_eq_add_neg, gammaPow_neg_torsion]

/-- The torsion subgroup of `Γ^m` is finite. -/
theorem gammaPow_torsion_finite (m : ℕ) :
    Finite (AddCommGroup.torsion (GammaPow m G₁ G₂ G₃)) :=
  Finite.of_equiv (Fin m → Fin 5 → ZMod 2) (gammaPowTorsionEquiv m G₁ G₂ G₃).symm.toEquiv

omit [Nonempty E₁] [Nonempty E₂] [Nonempty E₃] in
/-- The `m`-recipient charge group `Γ^m` is finitely generated. -/
theorem gammaPow_fg (m : ℕ) : IsAddFG (GammaPow m G₁ G₂ G₃) := by
  have : IsAddFG (Gamma G₁ G₂ G₃) := gamma_fg G₁ G₂ G₃
  infer_instance

/-- **Complete additive structure of `Γ^m`** (Leaves 6–11):
`GammaPow m G₁ G₂ G₃ ≃+ (Fin r → ℤ) × (Fin m → Fin 5 → ZMod 2)`. -/
theorem gammaPow_structure (m : ℕ) :
    ∃ r : ℕ, Nonempty (GammaPow m G₁ G₂ G₃ ≃+
      (Fin r → ℤ) × (Fin m → Fin 5 → ZMod 2)) := by
  have : IsAddFG (GammaPow m G₁ G₂ G₃) := gammaPow_fg G₁ G₂ G₃ m
  obtain ⟨r, ⟨e⟩⟩ := free_prod_torsion (GammaPow m G₁ G₂ G₃)
  exact ⟨r, ⟨e.trans (AddEquiv.prodCongr (AddEquiv.refl _)
    (gammaPowTorsionEquiv m G₁ G₂ G₃))⟩⟩

/-- Additive equivalence identifying the torsion of the direct sum `⨁ _ : Fin m, Γ` with
`Fin m → Fin 5 → ZMod 2` (X l.3085–3097). -/
def gammaPowDirectSumTorsionEquiv (m : ℕ) :
    AddCommGroup.torsion (⨁ _ : Fin m, Gamma G₁ G₂ G₃) ≃+
      (Fin m → Fin 5 → ZMod 2) :=
  let e := gammaPowDirectSumEquiv m G₁ G₂ G₃
  let eTors : AddCommGroup.torsion (⨁ _ : Fin m, Gamma G₁ G₂ G₃) ≃+
      AddCommGroup.torsion (GammaPow m G₁ G₂ G₃) :=
    { toFun := fun x => ⟨e x.val, AddCommGroup.le_comap_torsion e.toAddMonoidHom x.property⟩
      invFun := fun y => ⟨e.symm y.val,
        AddCommGroup.le_comap_torsion e.symm.toAddMonoidHom y.property⟩
      left_inv := fun x => Subtype.ext (e.symm_apply_apply x.val)
      right_inv := fun y => Subtype.ext (e.apply_symm_apply y.val)
      map_add' := fun x y => Subtype.ext (map_add e x.val y.val) }
  eTors.trans (gammaPowTorsionEquiv m G₁ G₂ G₃)

/-- Every torsion element of the direct sum `⨁ _ : Fin m, Γ` is killed by `2`. -/
theorem gammaPowDirectSum_two_nsmul_torsion (m : ℕ)
    (x : AddCommGroup.torsion (⨁ _ : Fin m, Gamma G₁ G₂ G₃)) : 2 • x = 0 := by
  apply (gammaPowDirectSumTorsionEquiv G₁ G₂ G₃ m).injective
  rw [map_nsmul, map_zero]
  funext j i
  simp [show (2 : ZMod 2) = 0 from rfl]

/-- The order of the torsion subgroup of `⨁ _ : Fin m, Γ` equals `32 ^ m = 2 ^ (5 * m)`. -/
theorem card_torsion_directSum_gammaPow_eq_32_pow (m : ℕ) :
    Nat.card (AddCommGroup.torsion (⨁ _ : Fin m, Gamma G₁ G₂ G₃)) = 32 ^ m ∧
    Nat.card (AddCommGroup.torsion (⨁ _ : Fin m, Gamma G₁ G₂ G₃)) = 2 ^ (5 * m) := by
  have h := card_torsion_directSum_gammaPow m G₁ G₂ G₃
  refine ⟨?_, h⟩
  rw [h, show (32 : ℕ) = 2 ^ 5 by norm_num, ← pow_mul]

end GammaPowAssembly

end MultiRecipientTensorGradings

/-- **Pillar 4 Package**: unified Proposition 5.2 assembly (`Γ`), abelian group structure,
and `m`-recipient charge-grading package (Leaves 6–11). -/
structure GammaStructureRecipientsPackage (ι₁ P₁ E₁ ι₂ P₂ E₂ ι₃ P₃ E₃ : Type*)
    [Finite E₁] [Nonempty E₁] [Finite E₂] [Nonempty E₂] [Finite E₃] [Nonempty E₃]
    [DecidableEq ι₁] [DecidableEq ι₂] [DecidableEq ι₃] where
  /-- Number of disjoint recipient pieces. -/
  recipients : ℕ
  /-- Underlying three-page and polygon match torsion package. -/
  pageMatch : PageAndMatchTorsionPackage ι₁ P₁ E₁ ι₂ P₂ E₂ ι₃ P₃ E₃

namespace GammaStructureRecipientsPackage

variable {ι₁ P₁ E₁ ι₂ P₂ E₂ ι₃ P₃ E₃ : Type*}
  [Finite E₁] [Nonempty E₁] [Finite E₂] [Nonempty E₂] [Finite E₃] [Nonempty E₃]
  [DecidableEq ι₁] [DecidableEq ι₂] [DecidableEq ι₃]
  (P : GammaStructureRecipientsPackage ι₁ P₁ E₁ ι₂ P₂ E₂ ι₃ P₃ E₃)

/-- The single-recipient charge group `Γ` of this package. -/
abbrev SingleGamma := Gamma P.pageMatch.page₁ P.pageMatch.page₂ P.pageMatch.page₃

/-- The `m`-recipient charge group `Γ^m` of this package. -/
abbrev MultiGamma := GammaPow P.recipients P.pageMatch.page₁ P.pageMatch.page₂ P.pageMatch.page₃

/-- Simultaneous summary of Pillar 4 (Leaves 6–11): single-recipient order `32 = 2^5` and
`Γ ≃+ (Fin r → ℤ) × (Fin 5 → ZMod 2)`, exponent-2 / negation-invariance, multi-recipient
order `32^m = 2^(5m)` for both `Γ^m` and `⨁ _ : Fin m, Γ`, and complete structure of `Γ^m`. -/
theorem summary :
    Nat.card (AddCommGroup.torsion P.SingleGamma) = 32 ∧
    (∀ x : AddCommGroup.torsion P.SingleGamma, 2 • x = 0 ∧ -x = x) ∧
    (∃ r : ℕ, Nonempty (P.SingleGamma ≃+ (Fin r → ℤ) × (Fin 5 → ZMod 2))) ∧
    Nat.card (AddCommGroup.torsion P.MultiGamma) = 32 ^ P.recipients ∧
    Nat.card (AddCommGroup.torsion P.MultiGamma) = 2 ^ (5 * P.recipients) ∧
    (∀ x : AddCommGroup.torsion P.MultiGamma, 2 • x = 0 ∧ -x = x) ∧
    (∃ r : ℕ, Nonempty (P.MultiGamma ≃+ (Fin r → ℤ) × (Fin P.recipients → Fin 5 → ZMod 2))) ∧
    Nat.card (AddCommGroup.torsion (⨁ _ : Fin P.recipients, P.SingleGamma)) =
      2 ^ (5 * P.recipients) :=
  ⟨card_torsion_gamma P.pageMatch.page₁ P.pageMatch.page₂ P.pageMatch.page₃,
   fun x => ⟨two_nsmul_torsion_gamma P.pageMatch.page₁ P.pageMatch.page₂ P.pageMatch.page₃ x,
     neg_torsion x⟩,
   gamma_structure_pi P.pageMatch.page₁ P.pageMatch.page₂ P.pageMatch.page₃,
   card_torsion_gamma_pow_eq_32_pow P.pageMatch.page₁ P.pageMatch.page₂ P.pageMatch.page₃
     P.recipients,
   card_torsion_gamma_pow P.recipients P.pageMatch.page₁ P.pageMatch.page₂ P.pageMatch.page₃,
   fun x => ⟨two_nsmul_torsion_gamma_pow P.recipients P.pageMatch.page₁ P.pageMatch.page₂
       P.pageMatch.page₃ x,
     gammaPow_neg_torsion P.pageMatch.page₁ P.pageMatch.page₂ P.pageMatch.page₃ P.recipients x⟩,
   gammaPow_structure P.pageMatch.page₁ P.pageMatch.page₂ P.pageMatch.page₃ P.recipients,
   card_torsion_directSum_gammaPow P.recipients P.pageMatch.page₁ P.pageMatch.page₂
     P.pageMatch.page₃⟩

end GammaStructureRecipientsPackage

end GammaStructureRecipients

/-!
## Section 5: Marked-cut sewing width, even parity, tuple indexing & product localization
-/

section MarkedSewingWidth

open ExoticS4 ExoticS4.MarkedInitialSewing ExoticS4.DGCat ExoticS4.Strict
open Set TensorProduct CategoryTheory

section SewingWidthCore

variable {k : Type} [Field k] [CharZero k] {p₁ p₂ : ℕ} {K : KnotBarSphere p₁ p₂}
  {T : ThomModel} {F : FaceTheory k K.o K.cutY T} {pin : MatchedPin k K.bars}
  {Y : SweepFaceGeometry F} {P : InitialPageMarking K pin T} (S : MarkedInitialSewing Y P)

/-- Every exterior slot width of the marked empty tuple is zero (X l.2036). -/
theorem slotWidth_empty (e : Fin 11) (i : Fin Y.geometry.numColors) :
    S.slotWidth S.empty e i = 0 :=
  S.empty_zero.1 e i

/-- Every Heegaard page cuff width of the marked empty tuple is zero (X l.2036). -/
theorem cuffWidth_empty (j : Fin 3) (e : Fin (3 * (pin.marking j).genus - 3))
    (i : Fin (P.geometry j).geometry.numColors) :
    S.cuffWidth S.empty j e i = 0 :=
  S.empty_zero.2 j e i

/-- The total width of the marked empty tuple is zero (X l.2036). -/
theorem totalWidth_empty : S.totalWidth S.empty = 0 :=
  Nat.eq_zero_of_le_zero ((S.zero_iff_totalWidth_le_zero S.empty).mp S.empty_zero)

/-- A marked tuple has width zero iff its total width equals zero (X l.2025–2028). -/
theorem zero_iff_totalWidth_eq_zero (a : S.localized.Obj) :
    S.Zero a ↔ S.totalWidth a = 0 :=
  (S.zero_iff_totalWidth_le_zero a).trans Nat.le_zero

/-- Every exterior slot width is bounded above by the total width. -/
theorem slotWidth_le_totalWidth (a : S.localized.Obj) (e : Fin 11)
    (i : Fin Y.geometry.numColors) :
    S.slotWidth a e i ≤ S.totalWidth a := by
  have h1 : S.slotWidth a e i ≤ ∑ i', S.slotWidth a e i' :=
    Finset.single_le_sum (f := fun i' => S.slotWidth a e i')
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  have h2 : (∑ i', S.slotWidth a e i') ≤ ∑ e', ∑ i', S.slotWidth a e' i' :=
    Finset.single_le_sum (f := fun e' => ∑ i', S.slotWidth a e' i')
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ e)
  exact (h1.trans h2).trans (Nat.le_add_right _ _)

/-- Every page cuff width is bounded above by the total width. -/
theorem cuffWidth_le_totalWidth (a : S.localized.Obj) (j : Fin 3)
    (e : Fin (3 * (pin.marking j).genus - 3))
    (i : Fin (P.geometry j).geometry.numColors) :
    S.cuffWidth a j e i ≤ S.totalWidth a := by
  have h1 : S.cuffWidth a j e i ≤ ∑ i', S.cuffWidth a j e i' :=
    Finset.single_le_sum (f := fun i' => S.cuffWidth a j e i')
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  have h2 : (∑ i', S.cuffWidth a j e i') ≤ ∑ e', ∑ i', S.cuffWidth a j e' i' :=
    Finset.single_le_sum (f := fun e' => ∑ i', S.cuffWidth a j e' i')
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ e)
  have h3 : (∑ e', ∑ i', S.cuffWidth a j e' i') ≤
      ∑ j', ∑ e', ∑ i', S.cuffWidth a j' e' i' :=
    Finset.single_le_sum (f := fun j' => ∑ e', ∑ i', S.cuffWidth a j' e' i')
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
  exact ((h1.trans h2).trans h3).trans (Nat.le_add_left _ _)

/-- The marked empty tuple is disjoint from every slot torus and every marked cuff torus
(X l.2025–2036). -/
theorem empty_disjoint_all_cuts :
    (∀ e i, Disjoint ((S.presentation S.empty).1.toLiftedPresentation.wire i)
      (range (S.slotTorus e))) ∧
    (∀ j e i, Disjoint (((S.presentation S.empty).2 j).toLiftedPresentation.wire i)
      (range (fun z : Circle × Circle =>
        P.chart j (z.1, (pin.marking j).embeddedPants.cuff e z.2)))) :=
  (S.zero_iff_disjoint S.empty).mp S.empty_zero

/-- On cohomology, pushing `pasteEmpty` forward along `S.zeroIncl` equals the full bar
pairing at the marked empty tuple (X l.2036, 2251–2252, 8165–8168). -/
theorem zeroIncl_mapH_pasteEmpty (x : (S.pos.obj S.empty).H) (y : (S.neg.obj S.empty).H) :
    S.zeroIncl.mapH (S.pasteEmpty y x) =
      (DGCat.barPair S.pos S.neg S.empty).mapH₂ x y := by
  change S.zeroIncl.mapH (S.emptyPair.mapH₂ x y) = _
  obtain ⟨zx, hzx, rfl⟩ := GComplex.exists_cls x
  obtain ⟨zy, hzy, rfl⟩ := GComplex.exists_cls y
  simp only [GComplex.Hom.mapH₂_cls, GComplex.Hom.mapH_cls, S.zeroIncl_emptyPair]
  rfl

/-- Every total-width step being a quasi-isomorphism via `widthStep_quasiIso_of_resolvedSupport`
implies `S.zeroIncl.QuasiIso` (X l.2221–2245). -/
theorem zeroIncl_quasiIso_of_resolvedSupport_steps
    (hStep : ∀ n : ℕ, ∃ (E C D : DGCat k) (P' : Strict.Bimodule E C)
      (Q' : Strict.Bimodule C D) (a : E.Obj) (b : D.Obj)
      (q : GComplex.Hom
        (GComplex.cone (DGCat.fullBarMap S.pos S.neg
          (P := fun x => S.totalWidth x ≤ n) (Q := fun x => S.totalWidth x ≤ n + 1)
          (fun _ h => h.trans (Nat.le_succ n))))
        ((P'.leftCapResolution.tensor Q').obj a b))
      (R : Type) (_ : CommRing R)
      (_ : Module R (DGCat.barTensor (Q'.right b) (P'.left a)).H),
      q.QuasiIso ∧
      Module.support R (DGCat.barTensor (Q'.right b) (P'.left a)).H = ∅) :
    S.zeroIncl.QuasiIso := by
  apply S.zeroIncl_quasiIso_of_widthBarMaps
  intro n
  obtain ⟨E, C, D, P', Q', a, b, q, R, _, _, hq, hSupp⟩ := hStep n
  exact widthStep_quasiIso_of_resolvedSupport _ P' Q' a b q hq hSupp

end SewingWidthCore

section SewingWidthParityAndTuple

variable {k : Type} [Field k] [CharZero k] {p₁ p₂ : ℕ} {K : KnotBarSphere p₁ p₂}
  {T : ThomModel} {F : FaceTheory k K.o K.cutY T} {pin : MatchedPin k K.bars}
  {Y : SweepFaceGeometry F} {P : InitialPageMarking K pin T} (S : MarkedInitialSewing Y P)

/-- Every exterior slot width is even (X l.2025–2028, 2233–2235). -/
theorem two_dvd_slotWidth (a : S.localized.Obj) (e : Fin 11)
    (i : Fin Y.geometry.numColors) :
    2 ∣ S.slotWidth a e i :=
  (S.presentation a).1.two_dvd_width (S.slotIndex e) i

/-- Every marked pants cuff width is even (X l.2025–2028, 2233–2235). -/
theorem two_dvd_cuffWidth (a : S.localized.Obj) (j : Fin 3)
    (e : Fin (3 * (pin.marking j).genus - 3))
    (i : Fin (P.geometry j).geometry.numColors) :
    2 ∣ S.cuffWidth a j e i :=
  ((S.presentation a).2 j).two_dvd_width (P.cuffIndex j e) i

/-- **Cross-leaf parity theorem (`SewingWidthParity` + `SewingWidthTuple`)**: every
individual site width in `S.widthTuple a` is even (X l.2025–2028, 2233–2235). -/
theorem two_dvd_widthTuple (a : S.localized.Obj) (s : S.WidthSite) :
    2 ∣ S.widthTuple a s := by
  rcases s with ⟨e, i⟩ | ⟨j, e, i⟩
  · exact two_dvd_slotWidth S a e i
  · exact two_dvd_cuffWidth S a j e i

/-- No geometric tuple ever has an odd total width (X l.2223–2228). -/
theorem totalWidth_ne_odd (a : S.localized.Obj) (m : ℕ) :
    S.totalWidth a ≠ 2 * m + 1 := by
  obtain ⟨n, hn⟩ := S.two_dvd_totalWidth a
  omega

/-- **Sharp width dichotomy**: a geometric tuple has positive total width iff its total
width is at least `2` (X l.2223–2235). -/
theorem totalWidth_pos_iff_two_le (a : S.localized.Obj) :
    0 < S.totalWidth a ↔ 2 ≤ S.totalWidth a := by
  obtain ⟨n, hn⟩ := S.two_dvd_totalWidth a
  omega

/-- Every geometric tuple is either width-zero (`S.Zero a`) or has total width at least `2`. -/
theorem zero_or_two_le_totalWidth (a : S.localized.Obj) :
    S.Zero a ∨ 2 ≤ S.totalWidth a := by
  by_cases h : S.totalWidth a = 0
  · exact Or.inl ((zero_iff_totalWidth_eq_zero S a).mpr h)
  · exact Or.inr ((totalWidth_pos_iff_two_le S a).mp (Nat.pos_of_ne_zero h))

/-- A geometric tuple fails `S.Zero` iff its total width is at least `2`. -/
theorem not_zero_iff_two_le_totalWidth (a : S.localized.Obj) :
    ¬ S.Zero a ↔ 2 ≤ S.totalWidth a := by
  rw [zero_iff_totalWidth_eq_zero]
  change S.totalWidth a ≠ 0 ↔ 2 ≤ S.totalWidth a
  rw [← Nat.pos_iff_ne_zero, totalWidth_pos_iff_two_le]

/-- At any width site, positive width forces width at least `2` (Leaves 13 & 14). -/
theorem widthTuple_pos_iff_two_le (a : S.localized.Obj) (s : S.WidthSite) :
    0 < S.widthTuple a s ↔ 2 ≤ S.widthTuple a s := by
  obtain ⟨n, hn⟩ := two_dvd_widthTuple S a s
  omega

/-- The width tuple of the marked empty tuple is identically zero. -/
theorem widthTuple_empty (s : S.WidthSite) : S.widthTuple S.empty s = 0 := by
  rcases s with ⟨e, i⟩ | ⟨j, e, i⟩
  · exact slotWidth_empty S e i
  · exact cuffWidth_empty S j e i

/-- The width index of the marked empty tuple is zero (X l.2036, 2223–2225). -/
theorem widthIndex_empty : S.widthIndex S.empty = 0 :=
  Nat.eq_zero_of_le_zero ((S.zero_iff_widthIndex_le_zero S.empty).mp S.empty_zero)

/-- A geometric tuple has width zero iff its tuple index equals zero. -/
theorem zero_iff_widthIndex_eq_zero (a : S.localized.Obj) :
    S.Zero a ↔ S.widthIndex a = 0 :=
  (S.zero_iff_widthIndex_le_zero a).trans Nat.le_zero

/-- A geometric tuple has positive width index iff it fails `S.Zero`. -/
theorem widthIndex_pos_iff_not_zero (a : S.localized.Obj) :
    0 < S.widthIndex a ↔ ¬ S.Zero a := by
  rw [Nat.pos_iff_ne_zero, zero_iff_widthIndex_eq_zero]

/-- Every site width is bounded above by the total width. -/
theorem widthTuple_le_totalWidth (a : S.localized.Obj) (s : S.WidthSite) :
    S.widthTuple a s ≤ S.totalWidth a := by
  rw [← S.sum_widthTuple a]
  exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ s)

/-- Equal width indices force equal total widths. -/
theorem totalWidth_eq_of_widthIndex_eq {a b : S.localized.Obj}
    (h : S.widthIndex a = S.widthIndex b) :
    S.totalWidth a = S.totalWidth b := by
  rw [← S.sum_widthTuple a, ← S.sum_widthTuple b, S.widthTuple_eq_of_widthIndex_eq h]

/-- Non-strict monotonicity of total width with respect to `widthIndex`. -/
theorem totalWidth_le_of_widthIndex_le {a b : S.localized.Obj}
    (h : S.widthIndex a ≤ S.widthIndex b) :
    S.totalWidth a ≤ S.totalWidth b := by
  by_contra hgt
  push Not at hgt
  exact absurd (S.widthIndex_lt_of_totalWidth_lt hgt) (not_lt_of_ge h)

/-- **Cross-leaf even-deficit theorem (`SewingWidthParity` + `SewingWidthTuple`)**:
at any earlier geometric index `S.widthIndex old < S.widthIndex new`, there exists a width
site where the new width exceeds the old width by at least `2` (`+ 2 ≤`), since both widths
are even (X l.2223–2237). -/
theorem exists_even_width_deficit {old new : S.localized.Obj}
    (h : S.widthIndex old < S.widthIndex new) :
    ∃ s : S.WidthSite, S.widthTuple old s + 2 ≤ S.widthTuple new s := by
  obtain ⟨s, hs⟩ := S.exists_width_deficit h
  obtain ⟨a, ha⟩ := two_dvd_widthTuple S old s
  obtain ⟨b, hb⟩ := two_dvd_widthTuple S new s
  exact ⟨s, by omega⟩

/-- At any surviving Hom of the single-tuple diagonal cofiber `S.tupleCofiber n`, both
endpoints share the exact same width tuple and the exact same total width (X l.2226–2228). -/
theorem new_equal_widthTuple_of_nonacyclic (n : ℕ)
    (a b : (S.localized.fullSubcategory (fun x => S.widthIndex x ≤ n + 1)).Obj)
    (h : ¬ ((S.tupleCofiber n).obj a b).Acyclic) :
    S.widthTuple a.val = S.widthTuple b.val ∧ S.totalWidth a.val = S.totalWidth b.val := by
  obtain ⟨ha, hb⟩ := S.new_indices_of_nonacyclic n a b h
  have hab : S.widthIndex a.val = S.widthIndex b.val := ha.trans hb.symm
  exact ⟨S.widthTuple_eq_of_widthIndex_eq hab, totalWidth_eq_of_widthIndex_eq S hab⟩

/-- **Cross-leaf `≥ 2` positive site theorem**: if pairing `S.tupleCofiber n` with both caps
is non-acyclic, then there exists a single width site that has width at least `2` at EVERY
newly added object of index `n + 1` (Leaves 13 & 14). -/
theorem two_le_site_of_tuplePairing (n : ℕ)
    (M : (S.localized.fullSubcategory (fun x => S.widthIndex x ≤ n + 1)).RightModule)
    (L : (S.localized.fullSubcategory (fun x => S.widthIndex x ≤ n + 1)).LeftModule)
    (h : ¬ (barTensor M ((S.tupleCofiber n).tensorLeft L)).Acyclic) :
    ∃ s : S.WidthSite, ∀ c : S.localized.Obj, S.widthIndex c = n + 1 →
      2 ≤ S.widthTuple c s := by
  obtain ⟨s, hs⟩ := S.positive_site_of_tuplePairing n M L h
  exact ⟨s, fun c hc => (widthTuple_pos_iff_two_le S c s).mp (hs c hc)⟩

/-- Failure of a single-tuple geometric bar map locates a common width site of width at least
`2` across all objects of index `n + 1` (Leaves 13 & 14). -/
theorem two_le_site_of_tupleStep_failure (n : ℕ)
    (h : ¬ (fullBarMap S.pos S.neg
      (P := fun a => S.widthIndex a ≤ n) (Q := fun a => S.widthIndex a ≤ n + 1)
      (fun _ hc => hc.trans (Nat.le_succ n))).QuasiIso) :
    ∃ s : S.WidthSite, ∀ c : S.localized.Obj, S.widthIndex c = n + 1 →
      2 ≤ S.widthTuple c s := by
  obtain ⟨s, hs⟩ := S.positive_site_of_tupleStep_failure n h
  exact ⟨s, fun c hc => (widthTuple_pos_iff_two_le S c s).mp (hs c hc)⟩

/-- Strict drop in total width implies `widthProduct_torsion` directly. -/
theorem widthProduct_torsion_of_totalWidth_lt {old new : S.localized.Obj}
    (h : S.totalWidth old < S.totalWidth new)
    {A V : Type*} [CommRing A] [AddCommGroup V] [Module A V] (θ : S.WidthSite → A)
    (deficit : ∀ i, S.widthTuple old i < S.widthTuple new i →
      ∀ v : V, ∃ n : ℕ, θ i ^ n • v = 0) (v : V) :
    ∃ n : ℕ, (∏ i, θ i) ^ n • v = 0 :=
  S.widthProduct_torsion (S.widthIndex_lt_of_totalWidth_lt h) θ deficit v

/-- Combining `zeroIncl_quasiIso_of_even_widths` with `widthStep_quasiIso_of_resolvedSupport`:
to prove `S.zeroIncl.QuasiIso`, only the positive even jumps `2m + 1 → 2m + 2` need resolved
support vanishing (Leaves 12 & 13). -/
theorem zeroIncl_quasiIso_of_even_resolvedSupport
    (hEven : ∀ m : ℕ, ∃ (E C D : DGCat k) (P' : Strict.Bimodule E C)
      (Q' : Strict.Bimodule C D) (a : E.Obj) (b : D.Obj)
      (q : GComplex.Hom
        (GComplex.cone (DGCat.fullBarMap S.pos S.neg
          (P := fun x => S.totalWidth x ≤ 2 * m + 1)
          (Q := fun x => S.totalWidth x ≤ 2 * m + 2)
          (fun _ h => h.trans (Nat.le_succ _))))
        ((P'.leftCapResolution.tensor Q').obj a b))
      (R : Type) (_ : CommRing R)
      (_ : Module R (DGCat.barTensor (Q'.right b) (P'.left a)).H),
      q.QuasiIso ∧
      Module.support R (DGCat.barTensor (Q'.right b) (P'.left a)).H = ∅) :
    S.zeroIncl.QuasiIso := by
  apply S.zeroIncl_quasiIso_of_even_widths
  intro m
  obtain ⟨E, C, D, P', Q', a, b, q, R, _, _, hq, hSupp⟩ := hEven m
  exact widthStep_quasiIso_of_resolvedSupport _ P' Q' a b q hq hSupp

end SewingWidthParityAndTuple

section SewingWidthProductLocalization

variable {k : Type} [Field k] [CharZero k] {p₁ p₂ : ℕ} {K : KnotBarSphere p₁ p₂}
  {T : ThomModel} {F : FaceTheory k K.o K.cutY T} {pin : MatchedPin k K.bars}
  {Y : SweepFaceGeometry F} {P : InitialPageMarking K pin T} {S : MarkedInitialSewing Y P}
  {E : SweepTheory k F Y} {B : ∀ j, SweepTheory k (P.face j) (P.geometry j)}
  {A : Type} [CommRing A]

/-- At an active (positive-width) site, `leadingFactor` equals the signed collar symbol at
exponent `-(widthTuple x s)`. -/
theorem leadingFactor_of_pos {x : S.localized.Obj} (Z : SignedFourFaces E B x A)
    {s : S.WidthSite} (hs : 0 < S.widthTuple x s) :
    Z.leadingFactor s = Z.collar s (-(S.widthTuple x s : ℤ)) :=
  ite_eq_left hs

/-- At an inactive (zero-width) site, `leadingFactor` equals `1`. -/
theorem leadingFactor_of_zero {x : S.localized.Obj} (Z : SignedFourFaces E B x A)
    {s : S.WidthSite} (hs : S.widthTuple x s = 0) :
    Z.leadingFactor s = 1 :=
  ite_eq_right (by omega)

/-- Every leading factor at the marked empty tuple equals `1` (Leaves 12, 14, 15). -/
theorem leadingFactor_empty (Z : SignedFourFaces E B S.empty A) (s : S.WidthSite) :
    Z.leadingFactor s = 1 :=
  leadingFactor_of_zero Z (widthTuple_empty S s)

/-- The product of all leading factors at the marked empty tuple equals `1`. -/
theorem prod_leadingFactor_empty (Z : SignedFourFaces E B S.empty A) :
    (∏ s, Z.leadingFactor s) = 1 := by
  simp [leadingFactor_empty]

/-- At the marked empty tuple `S.empty`, any positive-width site `s` of another tuple `x`
has zero old symbol at the new leading exponent whenever `PlainAt S.empty s` holds. -/
theorem old_leading_zero_at_empty {x : S.localized.Obj}
    (Z : SignedFourFaces E B S.empty A) {s : S.WidthSite}
    (band : PlainAt S.empty s) (hs : 0 < S.widthTuple x s) :
    Z.collar s (-(S.widthTuple x s : ℤ)) = 0 :=
  Z.old_leading_zero s band (by rw [widthTuple_empty]; exact hs)

/-- On the product localization away from `∏ s, Z.leadingFactor s`, every individual factor
`Z.leadingFactor s` maps to a unit. -/
theorem leadingFactor_isUnit {x : S.localized.Obj} (Z : SignedFourFaces E B x A)
    (U : Type*) [CommRing U] [Algebra A U] [IsLocalization.Away (∏ s, Z.leadingFactor s) U]
    (s : S.WidthSite) :
    IsUnit (algebraMap A U (Z.leadingFactor s)) :=
  IsLocalization.Away.isUnit_of_dvd (S := U) (x := ∏ t, Z.leadingFactor t)
    (Finset.dvd_prod_of_mem Z.leadingFactor (Finset.mem_univ s))

/-- The full leading-factor product itself maps to a unit in the product localization `U`. -/
theorem prod_leadingFactor_isUnit {x : S.localized.Obj} (Z : SignedFourFaces E B x A)
    (U : Type*) [CommRing U] [Algebra A U] [IsLocalization.Away (∏ s, Z.leadingFactor s) U] :
    IsUnit (algebraMap A U (∏ s, Z.leadingFactor s)) :=
  IsLocalization.Away.algebraMap_isUnit (S := U) (∏ s, Z.leadingFactor s)

/-- Strict drop in total width implies local nilpotence of the leading-factor product on any
mixed old/new module satisfying the signed end difference condition (Leaves 12, 14, 15). -/
theorem old_product_torsion_of_totalWidth_lt {old new : S.localized.Obj}
    (Zo : SignedFourFaces E B old A) (Zn : SignedFourFaces E B new A)
    (h : S.totalWidth old < S.totalWidth new)
    (V : Type*) [AddCommGroup V] [Module A V]
    (plain : ∀ s, S.widthTuple old s < S.widthTuple new s → PlainAt old s)
    (ends : ∀ s, 0 < S.widthTuple new s → ∀ v : V, ∃ m : ℕ,
      (Zn.collar s (-(S.widthTuple new s : ℤ)) -
        Zo.collar s (-(S.widthTuple new s : ℤ))) ^ m • v = 0)
    (v : V) : ∃ m : ℕ, (∏ s, Zn.leadingFactor s) ^ m • v = 0 :=
  Zo.old_product_torsion Zn (S.widthIndex_lt_of_totalWidth_lt h) V plain ends v

/-- **Cross-leaf localized support vanishing theorem**: if the leading-factor product acts
locally nilpotently on `V`, then its localization `N` away from `∏ s, Z.leadingFactor s`
has empty support (and hence is subsingleton) (X l.2235–2243). -/
theorem product_support_empty_of_locallyNilpotent {x : S.localized.Obj}
    (Z : SignedFourFaces E B x A)
    {U V N : Type*} [CommRing U] [Algebra A U] [IsLocalization.Away (∏ s, Z.leadingFactor s) U]
    [AddCommGroup V] [Module A V] [AddCommGroup N] [Module A N] [Module U N] [IsScalarTower A U N]
    (f : V →ₗ[A] N) [IsLocalizedModule (Submonoid.powers (∏ s, Z.leadingFactor s)) f]
    (hnil : ∀ v : V, ∃ m : ℕ, (∏ s, Z.leadingFactor s) ^ m • v = 0) :
    Module.support U N = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  intro q hq
  have hp : q.comap (algebraMap A U) ∈ Module.support A V := (Z.product_support f q hq).1
  have hmem : (∏ s, Z.leadingFactor s) ∈ (q.comap (algebraMap A U)).asIdeal :=
    mem_of_mem_support_of_locallyNilpotent hnil hp
  exact Ideal.notMem_of_isUnit q.asIdeal (prod_leadingFactor_isUnit Z U) hmem

/-- **Combined old/new localized support vanishing theorem** (Leaves 12, 14, 15): combining
`old_product_torsion` and `product_support`, any localization away from the new vertex's
leading-factor product of a mixed old/new module with locally nilpotent signed end
differences has empty support and is subsingleton (X l.2235–2243). -/
theorem old_new_product_localization_empty_support {old new : S.localized.Obj}
    (Zo : SignedFourFaces E B old A) (Zn : SignedFourFaces E B new A)
    (earlier : S.widthIndex old < S.widthIndex new)
    {U V N : Type*} [CommRing U] [Algebra A U] [IsLocalization.Away (∏ s, Zn.leadingFactor s) U]
    [AddCommGroup V] [Module A V] [AddCommGroup N] [Module A N] [Module U N] [IsScalarTower A U N]
    (f : V →ₗ[A] N) [IsLocalizedModule (Submonoid.powers (∏ s, Zn.leadingFactor s)) f]
    (plain : ∀ s, S.widthTuple old s < S.widthTuple new s → PlainAt old s)
    (ends : ∀ s, 0 < S.widthTuple new s → ∀ v : V, ∃ m : ℕ,
      (Zn.collar s (-(S.widthTuple new s : ℤ)) -
        Zo.collar s (-(S.widthTuple new s : ℤ))) ^ m • v = 0) :
    Module.support U N = ∅ ∧ Subsingleton N := by
  have hemp : Module.support U N = ∅ :=
    product_support_empty_of_locallyNilpotent Zn f
      (Zo.old_product_torsion Zn earlier V plain ends)
  exact ⟨hemp, (Module.support_eq_empty_iff (R := U)).mp hemp⟩

end SewingWidthProductLocalization

/-- **Pillar 5 Package**: unified marked-cut sewing width, even parity, tuple indexing,
and signed four-face product localization (Leaves 12–15). -/
structure MarkedSewingWidthPackage (k : Type) [Field k] [CharZero k]
    {p₁ p₂ : ℕ} (K : KnotBarSphere p₁ p₂) (T : ThomModel)
    (F : FaceTheory k K.o K.cutY T) (pin : MatchedPin k K.bars)
    (Y : SweepFaceGeometry F) (P : InitialPageMarking K pin T) where
  /-- The localized marked initial sewing on exterior slots and page cuffs. -/
  sewing : MarkedInitialSewing Y P
  /-- The exterior sweep theory on the placed exterior face `Y`. -/
  exteriorSweep : SweepTheory k F Y
  /-- The three Heegaard page sweep theories on the placed pages `P.face j`. -/
  pageSweep : ∀ j, SweepTheory k (P.face j) (P.geometry j)

namespace MarkedSewingWidthPackage

variable {k : Type} [Field k] [CharZero k] {p₁ p₂ : ℕ} {K : KnotBarSphere p₁ p₂}
  {T : ThomModel} {F : FaceTheory k K.o K.cutY T} {pin : MatchedPin k K.bars}
  {Y : SweepFaceGeometry F} {P : InitialPageMarking K pin T}
  (W : MarkedSewingWidthPackage k K T F pin Y P)

/-- Simultaneous summary of Pillar 5 (Leaves 12–15): empty-tuple zero width & disjointness,
derived cap tensor zigzag, cohomology empty-pairing compatibility, even per-site and total
width (`0` vs `≥ 2` dichotomy), odd-step diagonal cofiber acyclicity, even-width deficits
at earlier tuple indices, and leading-factor unitness & old/new product-localization
vanishing. -/
theorem summary :
    (W.sewing.Zero W.sewing.empty ∧
      W.sewing.totalWidth W.sewing.empty = 0 ∧
      W.sewing.widthIndex W.sewing.empty = 0) ∧
    (let N := W.sewing.neg.asBimodule
     let M := W.sewing.pos.asBimodule
     (((Strict.Bimodule.leftCapResolutionAug N).tensor
       (Strict.Bimodule.Hom.id M)).app () ()).QuasiIso ∧
       ((Strict.Bimodule.leftCapTensorComparison N M).app () ()).QuasiIso) ∧
    (∀ x y, W.sewing.zeroIncl.mapH (W.sewing.pasteEmpty y x) =
      (DGCat.barPair W.sewing.pos W.sewing.neg W.sewing.empty).mapH₂ x y) ∧
    (∀ a, (2 ∣ W.sewing.totalWidth a) ∧ (∀ s, 2 ∣ W.sewing.widthTuple a s) ∧
      (W.sewing.Zero a ∨ 2 ≤ W.sewing.totalWidth a)) ∧
    (∀ m : ℕ,
      let D := W.sewing.localized.fullSubcategory (fun a => W.sewing.totalWidth a ≤ 2 * m + 1)
      let J := fullSubcategoryMap (C := W.sewing.localized)
        (P := fun a => W.sewing.totalWidth a ≤ 2 * m)
        (Q := fun a => W.sewing.totalWidth a ≤ 2 * m + 1)
        (fun _ h => h.trans (Nat.le_succ _))
      let inc := W.sewing.localized.fullInclusion (fun a => W.sewing.totalWidth a ≤ 2 * m + 1)
      (barTensor (inc.restrictRight W.sewing.pos)
        ((J.widthCofiber (Bimodule.diagonal D)).tensorLeft
          (inc.restrictLeft W.sewing.neg))).Acyclic) ∧
    (∀ {old new : W.sewing.localized.Obj},
      W.sewing.widthIndex old < W.sewing.widthIndex new →
      ∃ s : W.sewing.WidthSite, W.sewing.widthTuple old s + 2 ≤ W.sewing.widthTuple new s) :=
  ⟨⟨W.sewing.empty_zero, totalWidth_empty W.sewing, widthIndex_empty W.sewing⟩,
   W.sewing.Wini_derivedCapTensor,
   zeroIncl_mapH_pasteEmpty W.sewing,
   fun a => ⟨W.sewing.two_dvd_totalWidth a, two_dvd_widthTuple W.sewing a,
     zero_or_two_le_totalWidth W.sewing a⟩,
   W.sewing.odd_widthPairing_acyclic,
   fun h => exists_even_width_deficit W.sewing h⟩

end MarkedSewingWidthPackage

end MarkedSewingWidth

/-!
## Section 6: Master Assembly & flagship cross-leaf theorems
-/

section MasterAssembly

open ExoticS4 ExoticS4.NeutralSewing ExoticS4.NeutralSewing.RootedModel
open ExoticS4.MatchLattice ExoticS4.PageCharge ExoticS4.PageTorsionSum
open ExoticS4.ChargeTorsion ExoticS4.GammaTorsion ExoticS4.ChargeStructure
open ExoticS4.ChargeRecipients ExoticS4.MarkedInitialSewing
open ExoticS4.DGCat ExoticS4.Strict ExoticS4.GComplex
open DirectSum TensorProduct

/-- **Master Charge Torsion, Neutral Sewing & Sewing Width Assembly**: bundles all five
cross-leaf pillars unifying all fifteen Paper-layer modules:
1. `NeutralSewing.SlotCharge`, `NeutralSewing.InterfaceCharge`, `MatchLattice`
2. `NeutralSewing.Projection`, `NeutralSewing.SignCharge`
3. `PageChargeTorsion`, `PageTorsionSum`, `ChargeTorsion`
4. `GammaTorsion`, `ChargeStructure`, `ChargeRecipients`
5. `SewingWidth`, `SewingWidthParity`, `SewingWidthTuple`, `SewingWidthProduct` -/
structure ChargeTorsionNeutralSewingWidthMasterAssembly
    (k : Type) [Field k] [CharZero k]
    (Slot Piece Match : Type) [Fintype Slot] [Finite Match]
    (ι₁ P₁ E₁ ι₂ P₂ E₂ ι₃ P₃ E₃ : Type*)
    [Finite E₁] [Nonempty E₁] [Finite E₂] [Nonempty E₂] [Finite E₃] [Nonempty E₃]
    [DecidableEq ι₁] [DecidableEq ι₂] [DecidableEq ι₃]
    {p₁ p₂ : ℕ} (K : KnotBarSphere p₁ p₂) (T : ThomModel)
    (F : FaceTheory k K.o K.cutY T) (pin : MatchedPin k K.bars)
    (Y : SweepFaceGeometry F) (P : InitialPageMarking K pin T) where
  /-- Pillar 1: Slot relations, sewn interface charges & match-lattice kernel. -/
  slotInterface : SlotInterfaceMatchKernelPackage Slot Piece Match
  /-- Pillar 2: Rooted sewing model, neutral projection & torsion sign actions. -/
  rootedNeutral : RootedNeutralSignPackage k
  /-- Pillars 3 & 4: Proposition 5.2 charge torsion (`Γ`), structure & `m`-recipient gradings. -/
  gammaRecipients : GammaStructureRecipientsPackage ι₁ P₁ E₁ ι₂ P₂ E₂ ι₃ P₃ E₃
  /-- Pillar 5: Marked-cut sewing width, even parity, tuple indexing & product localization. -/
  sewingWidth : MarkedSewingWidthPackage k K T F pin Y P

namespace ChargeTorsionNeutralSewingWidthMasterAssembly

variable {k : Type} [Field k] [CharZero k]
  {Slot Piece Match : Type} [Fintype Slot] [Finite Match]
  {ι₁ P₁ E₁ ι₂ P₂ E₂ ι₃ P₃ E₃ : Type*}
  [Finite E₁] [Nonempty E₁] [Finite E₂] [Nonempty E₂] [Finite E₃] [Nonempty E₃]
  [DecidableEq ι₁] [DecidableEq ι₂] [DecidableEq ι₃]
  {p₁ p₂ : ℕ} {K : KnotBarSphere p₁ p₂} {T : ThomModel}
  {F : FaceTheory k K.o K.cutY T} {pin : MatchedPin k K.bars}
  {Y : SweepFaceGeometry F} {P : InitialPageMarking K pin T}
  (M : ChargeTorsionNeutralSewingWidthMasterAssembly k Slot Piece Match
    ι₁ P₁ E₁ ι₂ P₂ E₂ ι₃ P₃ E₃ K T F pin Y P)

/-- Extracted Pillar 3 package from the master assembly. -/
def pageMatch : PageAndMatchTorsionPackage ι₁ P₁ E₁ ι₂ P₂ E₂ ι₃ P₃ E₃ :=
  M.gammaRecipients.pageMatch

/-- **Flagship Theorem 1 (Neutral sewing, interface exactness, match-lattice kernel &
torsion sign actions — Leaves 1–5 & 10)**: unites `SlotCharge`, `InterfaceCharge`,
`Projection`, `SignCharge`, `MatchLattice`, and `ChargeStructure` into a simultaneous
verification of one-slot `0|6` absorption and match survival, exactness and torsion
injectivity of `forgetMatches : B_YM → B_Y`, the `MatchLattice` offset-determines-match
kernel theorem, chain & cohomology retraction of `inclNeutral` by `projectNeutral`,
quasi-isomorphism of every sign generator, and involutive commuting `signTorsionEquiv`
actions on the finite torsion subgroup. -/
theorem flagship_neutral_sewing_match_kernel_and_signs
    [Finite M.rootedNeutral.model.Cuff] [Finite M.rootedNeutral.model.Match] :
    (∀ w : ℤ, w ≠ 0 →
      leftFace seamZeroOffset (0, 0, -(0, w), 0) (0, w) = 0 ∧
      rightFace seamSixOffset (0, 0, -(0, w), 0) (0, w) ≠ 0 ∧
      (QuotientAddGroup.mk' (slotRelation seamZeroOffset seamSixOffset).range)
        (rightFace seamSixOffset (0, 0, -(0, w), 0) (0, w)) = 0) ∧
    (Function.Surjective (M.slotInterface.interface.forgetMatches M.slotInterface.marks) ∧
      Function.Injective (M.slotInterface.interface.matchInclusion M.slotInterface.marks) ∧
      (M.slotInterface.interface.matchInclusion M.slotInterface.marks).range =
        (M.slotInterface.interface.forgetMatches M.slotInterface.marks).ker ∧
      Function.Injective (forgetMatchesTorsionHom M.slotInterface.interface
        M.slotInterface.marks)) ∧
    (∀ x ∈ relationSubgroup (fun s => (s, false)) (fun s => (s, true))
        M.slotInterface.marks.previous M.slotInterface.marks.next
        (fun s => M.slotInterface.interface.offset s false)
        (fun s => M.slotInterface.interface.offset s true),
      x.1 = 0 → x.2 = 0) ∧
    (M.rootedNeutral.model.projectNeutral.comp M.rootedNeutral.model.inclNeutral =
      Hom.id M.rootedNeutral.model.neutral ∧
      Function.Injective M.rootedNeutral.model.inclNeutral.mapH ∧
      Function.Surjective M.rootedNeutral.model.projectNeutral.mapH ∧
      (∀ s, (M.rootedNeutral.model.sign s).QuasiIso)) ∧
    ((∀ s x, M.rootedNeutral.torsionSign s (M.rootedNeutral.torsionSign s x) = x) ∧
      (∀ s t x, M.rootedNeutral.torsionSign s (M.rootedNeutral.torsionSign t x) =
        M.rootedNeutral.torsionSign t (M.rootedNeutral.torsionSign s x))) ∧
    (Finite (AddCommGroup.torsion M.rootedNeutral.model.Charge) ∧
      ∃ r : ℕ, Nonempty (M.rootedNeutral.model.Charge ≃+
        (Fin r → ℤ) × AddCommGroup.torsion M.rootedNeutral.model.Charge)) := by
  have h1 := M.slotInterface.summary
  have h2 := M.rootedNeutral.summary
  have h3 := M.rootedNeutral.structure_summary
  exact ⟨fun w hw => seamZeroSix_general_fiber_faces w hw,
    ⟨h1.1, h1.2.1, h1.2.2.1, h1.2.2.2.1⟩,
    h1.2.2.2.2.2.2.2,
    ⟨h2.1, h2.2.2.1, h2.2.2.2.1, h2.2.2.2.2.1⟩,
    h2.2.2.2.2.2.2,
    h3.2⟩

/-- **Flagship Theorem 2 (Proposition 5.2 charge torsion, abelian structure & multi-recipient
gradings — Leaves 6–11)**: unites `PageChargeTorsion`, `PageTorsionSum`, `ChargeTorsion`,
`GammaTorsion`, `ChargeStructure`, and `ChargeRecipients` into the full Proposition 5.2
torsion pipeline: single-page `ℤ/2` (order `2`), three-page `(ℤ/2)³` (order `8`),
unimodular polygon transport return `-1` and slot-presentation `(ℤ/2)²` (order `4`),
single-recipient `Γ_tors ≃+ (ℤ/2)⁵` (order `32 = 8 * 4 = 2^5`), multi-recipient
`Γ^m_tors ≃+ ((ℤ/2)⁵)^m` and `(⨁_m Γ)_tors` of order `32^m = 2^(5m)`, exponent-2 /
negation-invariance, and complete free-plus-torsion structure decompositions. -/
theorem flagship_proposition_5_2_charge_torsion_and_recipients :
    (Nat.card (AddCommGroup.torsion M.pageMatch.page₁.B) = 2 ∧
      Nat.card (AddCommGroup.torsion M.pageMatch.page₂.B) = 2 ∧
      Nat.card (AddCommGroup.torsion M.pageMatch.page₃.B) = 2) ∧
    Nat.card (AddCommGroup.torsion
      (PageSum M.pageMatch.page₁ M.pageMatch.page₂ M.pageMatch.page₃)) = 8 ∧
    (∀ j : Fin 4, chargeTransport j (chargeKList j).length = -1 ∧
      ∀ n : ℕ, (chargeTransport j n).det = 1) ∧
    (Function.Injective ChargeTorsion.slotRelation ∧
      Nat.card (AddCommGroup.torsion SlotChargeGroup) = 4) ∧
    (Nat.card (AddCommGroup.torsion M.gammaRecipients.SingleGamma) = 32 ∧
      (∀ x : AddCommGroup.torsion M.gammaRecipients.SingleGamma, 2 • x = 0 ∧ -x = x) ∧
      ∃ r : ℕ, Nonempty (M.gammaRecipients.SingleGamma ≃+
        (Fin r → ℤ) × (Fin 5 → ZMod 2))) ∧
    (Nat.card (AddCommGroup.torsion M.gammaRecipients.MultiGamma) =
        32 ^ M.gammaRecipients.recipients ∧
      Nat.card (AddCommGroup.torsion (⨁ _ : Fin M.gammaRecipients.recipients,
        M.gammaRecipients.SingleGamma)) = 2 ^ (5 * M.gammaRecipients.recipients) ∧
      (∀ x : AddCommGroup.torsion M.gammaRecipients.MultiGamma, 2 • x = 0 ∧ -x = x) ∧
      ∃ r : ℕ, Nonempty (M.gammaRecipients.MultiGamma ≃+
        (Fin r → ℤ) × (Fin M.gammaRecipients.recipients → Fin 5 → ZMod 2))) := by
  have h3 := M.pageMatch.summary
  have h4 := M.gammaRecipients.summary
  exact ⟨h3.1, h3.2.1,
    fun j => ⟨h3.2.2.2.1 j, h3.2.2.2.2.1 j⟩,
    ⟨h3.2.2.2.2.2.1, h3.2.2.2.2.2.2.1⟩,
    ⟨h4.1, h4.2.1, h4.2.2.1⟩,
    ⟨h4.2.2.2.1, h4.2.2.2.2.2.2.2, h4.2.2.2.2.2.1, h4.2.2.2.2.2.2.1⟩⟩

/-- **Flagship Theorem 3 (Marked-cut sewing width, even parity, tuple deficits & product
localization — Leaves 12–15)**: unites `SewingWidth`, `SewingWidthParity`,
`SewingWidthTuple`, and `SewingWidthProduct` into a simultaneous verification of empty-tuple
disjointness and cohomology pairing, derived cap tensor comparison, per-site and total even
parity (`0` vs `≥ 2` dichotomy), odd-step diagonal cofiber acyclicity, even-width deficits
(`widthTuple old s + 2 ≤ widthTuple new s`) at earlier indices, and empty support /
subsingleton vanishing of localized mixed old/new modules away from the leading-factor
product. -/
theorem flagship_marked_sewing_width_parity_tuple_product :
    (M.sewingWidth.sewing.Zero M.sewingWidth.sewing.empty ∧
      M.sewingWidth.sewing.totalWidth M.sewingWidth.sewing.empty = 0 ∧
      M.sewingWidth.sewing.widthIndex M.sewingWidth.sewing.empty = 0) ∧
    (let N := M.sewingWidth.sewing.neg.asBimodule
     let Pos := M.sewingWidth.sewing.pos.asBimodule
     (((Strict.Bimodule.leftCapResolutionAug N).tensor
       (Strict.Bimodule.Hom.id Pos)).app () ()).QuasiIso ∧
       ((Strict.Bimodule.leftCapTensorComparison N Pos).app () ()).QuasiIso) ∧
    (∀ x y, M.sewingWidth.sewing.zeroIncl.mapH (M.sewingWidth.sewing.pasteEmpty y x) =
      (DGCat.barPair M.sewingWidth.sewing.pos M.sewingWidth.sewing.neg
        M.sewingWidth.sewing.empty).mapH₂ x y) ∧
    (∀ a, (2 ∣ M.sewingWidth.sewing.totalWidth a) ∧
      (∀ s, 2 ∣ M.sewingWidth.sewing.widthTuple a s) ∧
      (M.sewingWidth.sewing.Zero a ∨ 2 ≤ M.sewingWidth.sewing.totalWidth a)) ∧
    (∀ {old new : M.sewingWidth.sewing.localized.Obj},
      M.sewingWidth.sewing.widthIndex old < M.sewingWidth.sewing.widthIndex new →
      ∃ s : M.sewingWidth.sewing.WidthSite,
        M.sewingWidth.sewing.widthTuple old s + 2 ≤ M.sewingWidth.sewing.widthTuple new s) ∧
    (∀ {A : Type} [CommRing A] {old new : M.sewingWidth.sewing.localized.Obj}
      (Zo : SignedFourFaces M.sewingWidth.exteriorSweep M.sewingWidth.pageSweep old A)
      (Zn : SignedFourFaces M.sewingWidth.exteriorSweep M.sewingWidth.pageSweep new A),
      M.sewingWidth.sewing.widthIndex old < M.sewingWidth.sewing.widthIndex new →
      ∀ {U V N : Type} [CommRing U] [Algebra A U]
        [IsLocalization.Away (∏ s, Zn.leadingFactor s) U]
        [AddCommGroup V] [Module A V] [AddCommGroup N] [Module A N]
        [Module U N] [IsScalarTower A U N]
        (f : V →ₗ[A] N) [IsLocalizedModule (Submonoid.powers (∏ s, Zn.leadingFactor s)) f],
        (∀ s, M.sewingWidth.sewing.widthTuple old s < M.sewingWidth.sewing.widthTuple new s →
          PlainAt old s) →
        (∀ s, 0 < M.sewingWidth.sewing.widthTuple new s → ∀ v : V, ∃ m : ℕ,
          (Zn.collar s (-(M.sewingWidth.sewing.widthTuple new s : ℤ)) -
            Zo.collar s (-(M.sewingWidth.sewing.widthTuple new s : ℤ))) ^ m • v = 0) →
        Module.support U N = ∅ ∧ Subsingleton N) := by
  have h5 := M.sewingWidth.summary
  refine ⟨h5.1, h5.2.1, h5.2.2.1, h5.2.2.2.1, h5.2.2.2.2.2, ?_⟩
  intro A _ old new Zo Zn hlt U V N _ _ _ _ _ _ _ _ _ f _ hplain hends
  exact old_new_product_localization_empty_support Zo Zn hlt f hplain hends

/-- **Master Unified Theorem (all 15 leaves)**: combines Flagship Theorems 1, 2, and 3 into
one end-to-end verification simultaneously certifying:
- `SlotCharge` + `InterfaceCharge` + `MatchLattice` (slot absorption, exactness & torsion
  injectivity of `B_YM → B_Y`, free-lattice offset-determines-match kernel),
- `Projection` + `SignCharge` (chain/cohomology neutral retraction, sign quasi-isomorphisms,
  involutive commuting `signTorsionEquiv`),
- `PageChargeTorsion` + `PageTorsionSum` + `ChargeTorsion` + `GammaTorsion` +
  `ChargeStructure` + `ChargeRecipients` (Proposition 5.2 orders `2, 8, 4, 32, 32^m = 2^(5m)`,
  exponent-2 negation invariance, and complete free-plus-`ZMod 2` structure),
- `SewingWidth` + `SewingWidthParity` + `SewingWidthTuple` + `SewingWidthProduct`
  (empty-tuple disjointness & pairing, derived cap zigzag, even per-site & total width,
  even-width deficits, and localized mixed old/new support vanishing). -/
theorem full_unified_theorem
    [Finite M.rootedNeutral.model.Cuff] [Finite M.rootedNeutral.model.Match] :
    (Function.Surjective (M.slotInterface.interface.forgetMatches M.slotInterface.marks) ∧
      Function.Injective (M.slotInterface.interface.matchInclusion M.slotInterface.marks) ∧
      Function.Injective (forgetMatchesTorsionHom M.slotInterface.interface
        M.slotInterface.marks)) ∧
    (M.rootedNeutral.model.projectNeutral.comp M.rootedNeutral.model.inclNeutral =
      Hom.id M.rootedNeutral.model.neutral ∧
      (∀ s, (M.rootedNeutral.model.sign s).QuasiIso) ∧
      (∀ s x, M.rootedNeutral.torsionSign s (M.rootedNeutral.torsionSign s x) = x)) ∧
    (Nat.card (AddCommGroup.torsion
        (PageSum M.pageMatch.page₁ M.pageMatch.page₂ M.pageMatch.page₃)) = 8 ∧
      Nat.card (AddCommGroup.torsion SlotChargeGroup) = 4 ∧
      Nat.card (AddCommGroup.torsion M.gammaRecipients.SingleGamma) = 32 ∧
      Nat.card (AddCommGroup.torsion M.gammaRecipients.MultiGamma) =
        32 ^ M.gammaRecipients.recipients ∧
      Nat.card (AddCommGroup.torsion (⨁ _ : Fin M.gammaRecipients.recipients,
        M.gammaRecipients.SingleGamma)) = 2 ^ (5 * M.gammaRecipients.recipients)) ∧
    (M.sewingWidth.sewing.Zero M.sewingWidth.sewing.empty ∧
      (∀ a, (2 ∣ M.sewingWidth.sewing.totalWidth a) ∧
        (M.sewingWidth.sewing.Zero a ∨ 2 ≤ M.sewingWidth.sewing.totalWidth a)) ∧
      (∀ {old new : M.sewingWidth.sewing.localized.Obj},
        M.sewingWidth.sewing.widthIndex old < M.sewingWidth.sewing.widthIndex new →
        ∃ s : M.sewingWidth.sewing.WidthSite,
          M.sewingWidth.sewing.widthTuple old s + 2 ≤
            M.sewingWidth.sewing.widthTuple new s)) := by
  have h1 := M.flagship_neutral_sewing_match_kernel_and_signs
  have h2 := M.flagship_proposition_5_2_charge_torsion_and_recipients
  have h3 := M.flagship_marked_sewing_width_parity_tuple_product
  exact ⟨⟨h1.2.1.1, h1.2.1.2.1, h1.2.1.2.2.2⟩,
    ⟨h1.2.2.2.1.1, h1.2.2.2.1.2.2.2, h1.2.2.2.2.1.1⟩,
    ⟨h2.2.1, h2.2.2.2.1.2, h2.2.2.2.2.1.1, h2.2.2.2.2.2.1, h2.2.2.2.2.2.2.1⟩,
    ⟨h3.1.1, fun a => ⟨(h3.2.2.2.1 a).1, (h3.2.2.2.1 a).2.2⟩, h3.2.2.2.2.1⟩⟩

end ChargeTorsionNeutralSewingWidthMasterAssembly

end MasterAssembly

end ExoticS4.Paper.ChargeTorsionNeutralSewingWidthAssembly
