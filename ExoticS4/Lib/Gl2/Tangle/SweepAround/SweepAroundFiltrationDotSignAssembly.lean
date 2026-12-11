/-
Unified sweep-around filtration, dual R1 dot-dictionary, mirror-exchange RII, and signed algebraic
sweep assembly (Paper F §4; MWW §3.1–3.6, (3.1), Theorem 3.3, Corollary 3.4, Lemmas 3.8–3.12,
Proposition 3.13, Corollary 3.14).
-/
module

public import ExoticS4.Lib.Gl2.Tangle.SweepAround.WordBeside
public import ExoticS4.Lib.Gl2.Tangle.SweepAround.LastStrand
public import ExoticS4.Lib.Gl2.Tangle.SweepAround.BottomWords
public import ExoticS4.Lib.Gl2.Tangle.SweepAround.DotDictionary
public import ExoticS4.Lib.Gl2.Tangle.SweepAround.BoundaryDots
public import ExoticS4.Lib.Gl2.Tangle.SweepAround.R1Dots
public import ExoticS4.Lib.Gl2.Tangle.SweepAround.R1Shift
public import ExoticS4.Lib.Gl2.Tangle.SweepAround.MirrorExchange
public import ExoticS4.Lib.Gl2.Tangle.SweepAround.StrandCancel
public import ExoticS4.Lib.Gl2.Tangle.SweepAround.ClosedR2
public import ExoticS4.Lib.Gl2.Tangle.SweepAround.Filtration
public import ExoticS4.Lib.Gl2.Tangle.SweepAround.PivotFiltration
public import ExoticS4.Lib.Gl2.Tangle.SweepAround.ParallelEntry
public import ExoticS4.Lib.Gl2.Tangle.SweepAround.SweepMaps
public import ExoticS4.Lib.Gl2.Tangle.SweepAround.AlgebraicSweep

/-!
# Sweep-Around Filtration, Dual R1 Dot Dictionary & Signed Algebraic Assembly

Pure-library assembly unifying all fifteen sweep-around word-splitting, dual R1 dot-dictionary,
boundary-dot transport, framed R1 shift, mirror-exchange strand cancellation, closed top RII,
external/pivot filtration, parallel-resolution normalization, filtered RIII sweep-map, and signed
algebraic sweep leaf modules (`Paper F §4`, Morrison–Walker–Wedrich §3.1–3.6):

1. **Words Beside Parallel Strands, Last-Strand & Bottom-Word Splitting Package**
   (`WordBeside`, `LastStrand`, `BottomWords`):
   - Complete combinatorics and weight/disjointness preservation for `SweepLetter.lift`,
     `strandsBeside`, `strandsRecut`, `letterBeside`, `besideStackIso`, and `wordBeside`.
   - Complete evaluation calculus for `lastStrand` and `firstSplit`, `braidLetters`,
     `alternatingSides`, `SweepLetter.withKind`, `closingLetter`, `closingLetters`,
     `externalRow_succ`, `braidBefore_eq_lift`, and `braidAfter_eq_lift`.
   - Cross-leaf `SweepIso` constructions placing both `braidBefore β` beside the last strand
     (`braidBeforeBeside`) and `braidAfter β` beside the first strand (`braidAfterBeside`),
     together with `braidBeside`, `externalRowTailBeside`, and `closingLettersInitBeside`,
     bundled in `WordBesideBottomPackage`.

2. **Dual R1 Dot Dictionary, Natural Boundary Dots & Framed R1 Shift Package**
   (`DotDictionary`, `BoundaryDots`, `R1Dots`, `R1Shift`):
   - Full `DotConvention` algebra, pigment complementation involutivity, explicit linear bridge
     `r1DotDecoration_eq_linear`, uniqueness of `(dual, ordinary)` from the independent saddle
     kernel and sphere normalization tests, and cup/cap correction duality.
   - Full naturality and linearity calculus for `boundaryDot`, `boundaryDotCx`,
     `boundaryDecorationCx`, movie concatenation transport, closure/reduction transport, and
     homotopy invariance.
   - Complete framed R1 dot comparison (`coreDecoration`, `r1Decoration`, `circleDotDifference`,
     `r1DotComparison`, `r1DotComparisonEquiv`), `negativeCurlTwoRecut`, `dotComparison`,
     `negativeInclusion_sameEntries`, context-placed entry comparison, lifted homotopy
     equivalence, and boundary-dot commutation (`R1DotShiftBoundaryPackage`).

3. **Mirror Exchange, External Strand Cancellation & Closed Top RII Package**
   (`MirrorExchange`, `StrandCancel`, `ClosedR2`):
   - Structural calculus for `IsMirror` (`strands`, `change`, `changeBack`, `stack`), bilateral
     `IsMirror.exchange` agreement, and round-trip mirror cancellation.
   - Complete `StrandCancel` evaluation (`split`, `ofSides`, `ofNeighbours`, `frontWeight` case
     table and balance, `front`, bilateral `agreement`, and context placement).
   - Full `ClosedR2` combinatorics (`pairLetter`, `pairedWord`, `topWord`, `pairedWord_top`,
     `closingCrossingWeight` balance, `unitIso`, `pairInsert_agreement`, `insert_agreement`,
     `top_agreement`), plus the end-to-end cross-leaf bridge `top_to_sweep_agreement` composing
     top RII insertions directly with `ClosedSweep.sweep_agreement` (`MirrorStrandClosedR2Package`).

4. **External & Pivot Filtrations, Parallel Entry, Sweep Maps & Algebraic Sweep Package**
   (`Filtration`, `PivotFiltration`, `ParallelEntry`, `SweepMaps`, `AlgebraicSweep`):
   - Full algebraic/categorical calculus for `Filtered`, `gradePart`, and `FilteredComparison`
     (identity, zero, linearity, symmetry, associativity, grade-negation/shift invariance, and
     equal-grade entry comparison).
   - Gaussian pivot cancellation filtrations (`pivotProjection_filtered`, `pivotInclusion_filtered`,
     `pivotDifferential_filtered`, `pivotEquiv_filtered`), round-trip filtration, and
     coordinate-isomorphism filtration bridges.
   - Parallel-resolution homotopy invariance (`resolution_hom_eq_zero`, `parallel_homotopic`,
     `oriented_colouring`, `oriented_eq_id`, `parallel_of_homotopic_inv`/`_hom`), filtered
     `uprightMap` / `turnedMap` normalization and homotopy equivalence, and `braidSweep`.
   - Full `SignedAlmostBraidComparison` algebra (`front_eq_back`, `front_back_homotopic`,
     `back_reverse_homotopic`, `identityLaw`), `algebraic_sweepAround`, GM.4 collar-turn handoff
     (`leftoverCollarTurn_eval_eq_id`, `leftoverCollarTurn_between_readings`), and boundary-dot
     transport along signed almost-braid comparisons (`FiltrationSweepAlgebraicPackage`).

5. **Master Sweep-Around Filtration, Dot-Dictionary & Signed Algebraic Assembly**:
   - `wordBeside_r1Dot_closedR2_bridge`, `filtration_sweepMaps_algebraic_bridge`,
     `SweepAroundFiltrationDotSignCertificate`, and `sweepAroundFiltrationDotSign_full_assembly`
     unifying all fifteen leaf modules into a single coherent pure-Lib interface.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ExoticS4.Gl2.Tangle.SweepAround.SweepAroundFiltrationDotSignAssembly

open CategoryTheory Equiv
open ExoticS4.Gl2
open ExoticS4.Gl2.Tangle
open ExoticS4.Gl2.Tangle.SweepAround
open ExoticS4.Gl2.Tangle.Diagram
open ExoticS4.Gl2.Tangle.Vertical
open ExoticS4.Gl2.Tangle.MovieTool
open ExoticS4.Gl2.Tangle.ReidemeisterDiagram
open ExoticS4.Gl2.Tangle.ReidemeisterThree
open ExoticS4.Gl2.Tangle.FoamCat
open scoped Web

/-!
### Section 1: Words Beside Parallel Strands, Last-Strand & Bottom-Word Splitting Package
-/

section WordBesideLastAndBottom

/-! #### 1.1 Words beside parallel strands (`WordBeside`) -/

section WordBesideAlgebra

variable {C B S : Type} (e : C ≃ B ⊕ S)

/-- The first strand of a lifted sweep letter is `e.symm (.inl x.fst)`. -/
theorem lift_fst (x : SweepLetter B) : (x.lift e).fst = e.symm (.inl x.fst) := rfl

/-- The second strand of a lifted sweep letter is `e.symm (.inl x.snd)`. -/
theorem lift_snd (x : SweepLetter B) : (x.lift e).snd = e.symm (.inl x.snd) := rfl

/-- Lifting a sweep letter preserves its crossing kind. -/
theorem lift_kind (x : SweepLetter B) : (x.lift e).kind = x.kind := rfl

/-- Lifting a sweep letter preserves the front crossing sign. -/
theorem lift_front_kind (x : SweepLetter B) : (x.lift e).kind.front = x.kind.front := rfl

/-- Lifting a sweep letter preserves the back crossing sign. -/
theorem lift_back_kind (x : SweepLetter B) : (x.lift e).kind.back = x.kind.back := rfl

/-- Lifting a sweep letter commutes with flipping the order of its two strands. -/
theorem lift_flip (x : SweepLetter B) : (x.lift e).flip = x.flip.lift e := rfl

/-- Lifting preserves disjointness of two sweep letters. -/
theorem lift_disjoint {x y : SweepLetter B} (h : x.Disjoint y) :
    (x.lift e).Disjoint (y.lift e) where
  fst_fst heq := h.fst_fst (Sum.inl_injective (e.symm.injective heq))
  fst_snd heq := h.fst_snd (Sum.inl_injective (e.symm.injective heq))
  snd_fst heq := h.snd_fst (Sum.inl_injective (e.symm.injective heq))
  snd_snd heq := h.snd_snd (Sum.inl_injective (e.symm.injective heq))

/-- Lifting a sweep letter is injective. -/
theorem lift_injective : Function.Injective (SweepLetter.lift e) := by
  intro x y h
  cases x with | mk a₁ b₁ h₁ k₁ =>
  cases y with | mk a₂ b₂ h₂ k₂ =>
  simp only [SweepLetter.lift, SweepLetter.mk.injEq] at h
  obtain ⟨ha, hb, hk⟩ := h
  have ha' : a₁ = a₂ := Sum.inl_injective (e.symm.injective ha)
  have hb' : b₁ = b₂ := Sum.inl_injective (e.symm.injective hb)
  subst ha' hb' hk
  rfl

/-- Mapping `SweepLetter.lift` over the empty word yields the empty word. -/
theorem lift_map_nil : ([] : List (SweepLetter B)).map (SweepLetter.lift e) = [] := rfl

/-- Mapping `SweepLetter.lift` over a cons list distributes over cons. -/
theorem lift_map_cons (x : SweepLetter B) (w : List (SweepLetter B)) :
    (x :: w).map (SweepLetter.lift e) = x.lift e :: w.map (SweepLetter.lift e) := rfl

/-- Mapping `SweepLetter.lift` distributes over word concatenation. -/
theorem lift_map_append (w₁ w₂ : List (SweepLetter B)) :
    (w₁ ++ w₂).map (SweepLetter.lift e) =
      w₁.map (SweepLetter.lift e) ++ w₂.map (SweepLetter.lift e) :=
  List.map_append

/-- Mapping `SweepLetter.lift` preserves word length. -/
theorem lift_map_length (w : List (SweepLetter B)) :
    (w.map (SweepLetter.lift e)).length = w.length :=
  List.length_map _

/-- Mapping `SweepLetter.lift` commutes with list reversal. -/
theorem lift_map_reverse (w : List (SweepLetter B)) :
    w.reverse.map (SweepLetter.lift e) = (w.map (SweepLetter.lift e)).reverse :=
  List.map_reverse

/-- Lifting along two nested strand splittings factors through the composite splitting. -/
theorem lift_comp {D T : Type} (e₁ : D ≃ B ⊕ S) (e₂ : C ≃ D ⊕ T) (x : SweepLetter B) :
    (x.lift e₁).lift e₂ =
      x.lift ((e₂.trans (Equiv.sumCongr e₁ (Equiv.refl T))).trans (Equiv.sumAssoc B S T)) := by
  rfl

end WordBesideAlgebra

section WordBesideDiagrams

variable {R : Type} [CommRing R] {P : Pigments R} {k : Type} [CommRing k] [Algebra k R]
  [Invertible (2 : R)] {C B S : Type} [Fintype C] [DecidableEq C] [Fintype B] [DecidableEq B]
  [Fintype S] [DecidableEq S] (e : C ≃ B ⊕ S)

omit [Fintype S] [DecidableEq S] in
/-- Lifting a sweep letter preserves its weight whenever the lifted and base resolutions have the
same turnback bit. -/
theorem lift_weight_of_turnback_eq (x : SweepLetter B)
    (i : ((x.lift e).front (P := P) (k := k)).complex.X.ι)
    (j : (x.front (P := P) (k := k)).complex.X.ι)
    (ht : turnback (x.lift e).ne (x.lift e).kind.front i = turnback x.ne x.kind.front j) :
    (x.lift e).weight (P := P) (k := k) i = x.weight (P := P) (k := k) j :=
  congrArg x.kind.weight ht

omit [Fintype B] [DecidableEq B] [Fintype S] [DecidableEq S] in
/-- Lifting an internal sweep letter yields zero weight at every resolution. -/
theorem lift_weight_internal {a b : B} (h : a ≠ b) (r : Bool)
    (i : ((⟨a, b, h, .internal r⟩ : SweepLetter B).lift e).front.complex.X.ι) :
    ((⟨a, b, h, .internal r⟩ : SweepLetter B).lift e).weight (P := P) (k := k) i = 0 := by
  cases r <;> rfl

omit [CommRing k] [Algebra k R] [Invertible (2 : R)] in
/-- `strandsBeside` uses `e` as its arc equivalence. -/
theorem strandsBeside_arcs :
    (strandsBeside (P := P) (k := k) e).arcs = e := rfl

omit [CommRing k] [Algebra k R] [Invertible (2 : R)] in
/-- `strandsBeside` has zero quantum shift correction. -/
theorem strandsBeside_shift :
    (strandsBeside (P := P) (k := k) e).shift = (add_zero _).symm := rfl

/-- `strandsRecut` preserves homological degree `0`. -/
theorem strandsRecut_degree (i : (strandsDiagram (P := P) (k := k) (C := C)).complex.X.ι) :
    (strandsDiagram (P := P) (k := k) (C := C)).complex.deg i =
      (beside e (strandsDiagram (P := P) (k := k) (C := B))).complex.deg
        ((strandsRecut e).vertex i) :=
  (strandsRecut (P := P) (k := k) e).degree i

/-- Forward-then-backward composition of `strandsRecut.iso` is the identity. -/
theorem strandsRecut_hom_inv :
    (strandsRecut (P := P) (k := k) e).iso.hom ≫ (strandsRecut e).iso.inv = 𝟙 _ :=
  (strandsRecut (P := P) (k := k) e).iso.hom_inv_id

/-- Backward-then-forward composition of `strandsRecut.iso` is the identity. -/
theorem strandsRecut_inv_hom :
    (strandsRecut (P := P) (k := k) e).iso.inv ≫ (strandsRecut e).iso.hom = 𝟙 _ :=
  (strandsRecut (P := P) (k := k) e).iso.inv_hom_id

/-- `letterBeside` yields a forward `SweepAgreement`. -/
theorem letterBeside_agreement (x : SweepLetter B) :
    SweepAgreement ((x.lift e).change (P := P) (k := k)) (besideMatch e x.change)
      (letterBeside e x).front.hom (letterBeside e x).back.hom
      (x.lift e).weight (fun i => x.weight i.1) :=
  (letterBeside (P := P) (k := k) e x).agreement

/-- `letterBeside.symm` yields a backward `SweepAgreement`. -/
theorem letterBeside_symm_agreement (x : SweepLetter B) :
    SweepAgreement (besideMatch e (x.change (P := P) (k := k))) (x.lift e).change
      (letterBeside e x).front.inv (letterBeside e x).back.inv
      (fun i => x.weight i.1) (x.lift e).weight :=
  (letterBeside (P := P) (k := k) e x).symm.agreement

/-- Round-trip composition of `letterBeside` with its inverse is the identity on both sides. -/
theorem letterBeside_roundtrip (x : SweepLetter B) :
    ((letterBeside (P := P) (k := k) e x).trans (letterBeside e x).symm).front.hom = 𝟙 _ ∧
      ((letterBeside (P := P) (k := k) e x).trans (letterBeside e x).symm).back.hom = 𝟙 _ :=
  ⟨(letterBeside e x).front.hom_inv_id, (letterBeside e x).back.hom_inv_id⟩

omit [Fintype C] [DecidableEq C] [Fintype B] [DecidableEq B] in
/-- `besideStackIso` yields a forward `SweepAgreement`. -/
theorem besideStackIso_agreement (q : B → Bool) (t : S → Bool)
    {X X' Y Y' : Diagram P k B} (m : X.Match X') (l : Y.Match Y') (hl : l.SameParity)
    (g : X.complex.X.ι → SweepWeight) (d : Y.complex.X.ι → SweepWeight) :
    SweepAgreement (stackMatch (Sum.elim q t ∘ e) (besideMatch e m) (besideMatch e l))
      (besideMatch e (stackMatch q m l))
      (besideStackIso e q t m l hl g d).front.hom (besideStackIso e q t m l hl g d).back.hom
      (stackWeight _ (fun i => g i.1) fun i => d i.1)
      (fun i => stackWeight q g d i.1) :=
  (besideStackIso e q t m l hl g d).agreement

/-- `wordBeside` on the empty word agrees with `strandsRecut.iso` on both front and back. -/
theorem wordBeside_nil (q : B → Bool) (t : S → Bool) :
    (wordBeside (P := P) (k := k) e q t []).front = (strandsRecut e).iso ∧
      (wordBeside (P := P) (k := k) e q t []).back = (strandsRecut e).iso :=
  ⟨rfl, rfl⟩

/-- `wordBeside` yields a forward `SweepAgreement` for any lifted word. -/
theorem wordBeside_agreement (q : B → Bool) (t : S → Bool) (w : List (SweepLetter B)) :
    SweepAgreement (wordMatch (P := P) (k := k) (Sum.elim q t ∘ e) (w.map (SweepLetter.lift e)))
      (besideMatch e (wordMatch q w))
      (wordBeside e q t w).front.hom (wordBeside e q t w).back.hom
      (wordWeight _ (w.map (SweepLetter.lift e))) (fun i => wordWeight q w i.1) :=
  (wordBeside (P := P) (k := k) e q t w).agreement

/-- `wordBeside.symm` yields the backward `SweepAgreement` for any lifted word. -/
theorem wordBeside_symm_agreement (q : B → Bool) (t : S → Bool) (w : List (SweepLetter B)) :
    SweepAgreement (besideMatch e (wordMatch (P := P) (k := k) q w))
      (wordMatch (Sum.elim q t ∘ e) (w.map (SweepLetter.lift e)))
      (wordBeside e q t w).front.inv (wordBeside e q t w).back.inv
      (fun i => wordWeight q w i.1) (wordWeight _ (w.map (SweepLetter.lift e))) :=
  (wordBeside (P := P) (k := k) e q t w).symm.agreement

/-- Round-trip composition of `wordBeside` with its inverse is the identity on front and back. -/
theorem wordBeside_roundtrip (q : B → Bool) (t : S → Bool) (w : List (SweepLetter B)) :
    ((wordBeside (P := P) (k := k) e q t w).trans (wordBeside e q t w).symm).front.hom = 𝟙 _ ∧
      ((wordBeside (P := P) (k := k) e q t w).trans (wordBeside e q t w).symm).back.hom = 𝟙 _ :=
  ⟨(wordBeside e q t w).front.hom_inv_id, (wordBeside e q t w).back.hom_inv_id⟩

/-- Conjugating any `SweepAgreement` between `beside`-placed words along `wordBeside` lifts it
to a `SweepAgreement` between the lifted words on `C`. -/
theorem wordBeside_conj (q : B → Bool) (t : S → Bool) {w w' : List (SweepLetter B)}
    {φ : (beside e (frontWord (P := P) (k := k) q w)).complex ⟶
      (beside e (frontWord q w')).complex}
    {ψ : (beside e (backWord (P := P) (k := k) q w)).complex ⟶
      (beside e (backWord q w')).complex}
    (h : SweepAgreement (besideMatch e (wordMatch q w)) (besideMatch e (wordMatch q w')) φ ψ
      (fun i => wordWeight q w i.1) (fun i => wordWeight q w' i.1)) :
    SweepAgreement (wordMatch (Sum.elim q t ∘ e) (w.map (SweepLetter.lift e)))
      (wordMatch (Sum.elim q t ∘ e) (w'.map (SweepLetter.lift e)))
      ((wordBeside e q t w).front.hom ≫ φ ≫ (wordBeside e q t w').front.inv)
      ((wordBeside e q t w).back.hom ≫ ψ ≫ (wordBeside e q t w').back.inv)
      (wordWeight (Sum.elim q t ∘ e) (w.map (SweepLetter.lift e)))
      (wordWeight (Sum.elim q t ∘ e) (w'.map (SweepLetter.lift e))) :=
  (wordBeside e q t w).conj (wordBeside e q t w') h

end WordBesideDiagrams

/-! #### 1.2 Last-strand splitting and braid-before lifting (`LastStrand`) -/

section LastStrandAlgebra

variable {n : ℕ}

/-- The inverse of `lastStrand n` sends `.inr ()` to `Fin.last (n + 1)`. -/
theorem lastStrand_symm_inr : (lastStrand n).symm (.inr ()) = Fin.last (n + 1) := rfl

/-- `lastStrand n` sends `0` to `.inl 0`. -/
theorem lastStrand_zero : lastStrand n 0 = .inl 0 := by
  simpa using lastStrand_castSucc (n := n) (0 : Fin (n + 1))

/-- Characterization of the element sent to `.inr ()` by `lastStrand n`. -/
theorem lastStrand_eq_inr_iff (i : Fin (n + 2)) :
    lastStrand n i = .inr () ↔ i = Fin.last (n + 1) := by
  constructor
  · intro h
    have := congrArg (lastStrand n).symm h
    simpa [lastStrand_symm_inr] using this
  · rintro rfl
    exact lastStrand_last

/-- Characterization of the elements sent to `.inl j` by `lastStrand n`. -/
theorem lastStrand_eq_inl_iff (i : Fin (n + 2)) (j : Fin (n + 1)) :
    lastStrand n i = .inl j ↔ i = j.castSucc := by
  constructor
  · intro h
    have := congrArg (lastStrand n).symm h
    simpa using this
  · rintro rfl
    exact lastStrand_castSucc j

/-- `braidLetters` of the empty braid word is empty. -/
theorem braidLetters_nil : braidLetters (n := n) [] = [] := rfl

/-- `braidLetters` on a cons braid word. -/
theorem braidLetters_cons (a : Fin n × Bool) (β : List (Fin n × Bool)) :
    braidLetters (a :: β) =
      ⟨a.1.castSucc, a.1.succ, Fin.castSucc_lt_succ.ne, .internal a.2⟩ :: braidLetters β := rfl

/-- `braidLetters` distributes over braid concatenation. -/
theorem braidLetters_append (β₁ β₂ : List (Fin n × Bool)) :
    braidLetters (β₁ ++ β₂) = braidLetters β₁ ++ braidLetters β₂ :=
  List.map_append

/-- `braidLetters` preserves length. -/
theorem braidLetters_length (β : List (Fin n × Bool)) :
    (braidLetters β).length = β.length :=
  List.length_map _

/-- Every letter in `braidLetters β` is an internal crossing. -/
theorem braidLetters_all_internal (β : List (Fin n × Bool)) {x : SweepLetter (Fin (n + 1))}
    (hx : x ∈ braidLetters β) : ∃ r : Bool, x.kind = .internal r := by
  unfold braidLetters at hx
  rcases List.mem_map.mp hx with ⟨a, _, rfl⟩
  exact ⟨a.2, rfl⟩

/-- `alternatingSides o` at a `castSucc` index. -/
theorem alternatingSides_castSucc (o : Bool) (i : Fin (n + 1)) :
    alternatingSides (n := n) o i.castSucc = (o ^^ i.val.bodd) := rfl

/-- `alternatingSides o` at the last strand. -/
theorem alternatingSides_last (o : Bool) :
    alternatingSides (n := n) o (Fin.last (n + 1)) = (o ^^ (n + 1).bodd) := rfl

/-- `alternatingSides o` at strand `0` equals `o`. -/
theorem alternatingSides_zero (o : Bool) :
    alternatingSides (n := n) o 0 = o := by
  simp [alternatingSides]

/-- Negating the starting orientation negates every alternating side. -/
theorem alternatingSides_not (o : Bool) (i : Fin (n + 2)) :
    alternatingSides (n := n) (!o) i = !(alternatingSides (n := n) o i) := by
  simp only [alternatingSides, Bool.not_xor]

/-- `braidBefore` preserves length. -/
theorem braidBefore_length (β : List (Fin n × Bool)) :
    (braidBefore β).length = β.length := by
  rw [braidBefore_eq_lift, lift_map_length, braidLetters_length]

/-- `braidBefore` distributes over braid concatenation. -/
theorem braidBefore_append (β₁ β₂ : List (Fin n × Bool)) :
    braidBefore (β₁ ++ β₂) = braidBefore β₁ ++ braidBefore β₂ := by
  rw [braidBefore_eq_lift, braidLetters_append, lift_map_append,
    ← braidBefore_eq_lift, ← braidBefore_eq_lift]

end LastStrandAlgebra

section LastStrandDiagrams

variable {R : Type} [CommRing R] {P : Pigments R} {k : Type} [CommRing k] [Algebra k R]
  [Invertible (2 : R)]

/-- Any word whose letters are all internal has zero `wordWeight` on every resolution. -/
theorem wordWeight_eq_zero_of_internal {C : Type} [Fintype C] [DecidableEq C] (s : C → Bool)
    (w : List (SweepLetter C)) (hw : ∀ x ∈ w, ∃ r : Bool, x.kind = .internal r)
    (i : (frontWord (P := P) (k := k) s w).complex.X.ι) :
    wordWeight s w i = 0 := by
  induction w with
  | nil => rfl
  | cons x l ih =>
    obtain ⟨r, hr⟩ := hw x (List.mem_cons_self ..)
    have hx : x.weight (P := P) (k := k) i.1 = 0 := by
      simp [SweepLetter.weight, hr, CrossingKind.weight]
    have hl : wordWeight s l i.2 = 0 :=
      ih (fun y hy => hw y (List.mem_cons_of_mem x hy)) i.2
    simp [wordWeight, hx, hl]

/-- Every resolution of `braidLetters β` has zero `wordWeight`. -/
theorem braidLetters_wordWeight_zero {n : ℕ} (q : Fin (n + 1) → Bool) (β : List (Fin n × Bool))
    (i : (frontWord (P := P) (k := k) q (braidLetters β)).complex.X.ι) :
    wordWeight q (braidLetters β) i = 0 :=
  wordWeight_eq_zero_of_internal q (braidLetters β) (fun _ hx => braidLetters_all_internal β hx) i

/-- `wordBesideOf` yields a forward `SweepAgreement`. -/
theorem wordBesideOf_agreement {C B S : Type} [Fintype C] [DecidableEq C] [Fintype B]
    [DecidableEq B] [Fintype S] [DecidableEq S] (e : C ≃ B ⊕ S) (q : B → Bool) (t : S → Bool)
    {s : C → Bool} {w : List (SweepLetter C)} (w' : List (SweepLetter B))
    (hs : s = Sum.elim q t ∘ e) (hw : w = w'.map (SweepLetter.lift e)) :
    SweepAgreement (wordMatch (P := P) (k := k) s w) (besideMatch e (wordMatch q w'))
      (wordBesideOf e q t w' hs hw).front.hom (wordBesideOf e q t w' hs hw).back.hom
      (wordWeight s w) (fun i => wordWeight q w' i.1) :=
  (wordBesideOf (P := P) (k := k) e q t w' hs hw).agreement

/-- `wordBesideOf.symm` yields the backward `SweepAgreement`. -/
theorem wordBesideOf_symm_agreement {C B S : Type} [Fintype C] [DecidableEq C] [Fintype B]
    [DecidableEq B] [Fintype S] [DecidableEq S] (e : C ≃ B ⊕ S) (q : B → Bool) (t : S → Bool)
    {s : C → Bool} {w : List (SweepLetter C)} (w' : List (SweepLetter B))
    (hs : s = Sum.elim q t ∘ e) (hw : w = w'.map (SweepLetter.lift e)) :
    SweepAgreement (besideMatch e (wordMatch (P := P) (k := k) q w')) (wordMatch s w)
      (wordBesideOf e q t w' hs hw).front.inv (wordBesideOf e q t w' hs hw).back.inv
      (fun i => wordWeight q w' i.1) (wordWeight s w) :=
  (wordBesideOf (P := P) (k := k) e q t w' hs hw).symm.agreement

/-- Explicit `SweepIso` placing `braidBefore β` beside the last strand via `lastStrand n`. -/
def braidBeforeBeside {n : ℕ} (o : Bool) (β : List (Fin n × Bool)) :
    SweepIso (wordMatch (P := P) (k := k) (alternatingSides o) (braidBefore β))
      (besideMatch (lastStrand n) (wordMatch (fun i : Fin (n + 1) => o ^^ i.val.bodd)
        (braidLetters β)))
      (wordWeight (alternatingSides o) (braidBefore β))
      (fun i => wordWeight (fun j : Fin (n + 1) => o ^^ j.val.bodd) (braidLetters β) i.1) :=
  wordBesideOf (lastStrand n) (fun i => o ^^ i.val.bodd) (fun _ => o ^^ (n + 1).bodd)
    (braidLetters β) (alternatingSides_eq o) (braidBefore_eq_lift β)

/-- `braidBeforeBeside` yields a forward `SweepAgreement`. -/
theorem braidBeforeBeside_agreement {n : ℕ} (o : Bool) (β : List (Fin n × Bool)) :
    SweepAgreement (wordMatch (P := P) (k := k) (alternatingSides o) (braidBefore β))
      (besideMatch (lastStrand n) (wordMatch (fun i : Fin (n + 1) => o ^^ i.val.bodd)
        (braidLetters β)))
      (braidBeforeBeside o β).front.hom (braidBeforeBeside o β).back.hom
      (wordWeight (alternatingSides o) (braidBefore β))
      (fun i => wordWeight (fun j : Fin (n + 1) => o ^^ j.val.bodd) (braidLetters β) i.1) :=
  (braidBeforeBeside (P := P) (k := k) o β).agreement

/-- Round-trip composition of `braidBeforeBeside` with its inverse is the identity on both sides. -/
theorem braidBeforeBeside_roundtrip {n : ℕ} (o : Bool) (β : List (Fin n × Bool)) :
    ((braidBeforeBeside (P := P) (k := k) o β).trans
        (braidBeforeBeside o β).symm).front.hom = 𝟙 _ ∧
      ((braidBeforeBeside (P := P) (k := k) o β).trans
        (braidBeforeBeside o β).symm).back.hom = 𝟙 _ :=
  ⟨(braidBeforeBeside o β).front.hom_inv_id, (braidBeforeBeside o β).back.hom_inv_id⟩

/-- `braidBeside` yields a forward `SweepAgreement` inside `restContext`. -/
theorem braidBeside_agreement {n : ℕ} (o : Bool) (x : SweepLetter (Fin (n + 2)))
    (β : List (Fin n × Bool)) :
    SweepAgreement
      ((restMatch (P := P) (k := k) (alternatingSides o) x).plug
        (wordMatch (alternatingSides o) (braidBefore β)))
      ((restMatch (alternatingSides o) x).plug
        (besideMatch (lastStrand n)
          (wordMatch (fun i : Fin (n + 1) => o ^^ i.val.bodd) (braidLetters β))))
      (braidBeside (P := P) (k := k) o x β).front.hom (braidBeside o x β).back.hom
      (SweepAgreement.placedWeight (restContext (alternatingSides o) x)
        (frontWord (alternatingSides o) (braidBefore β))
        (fun i => x.weight i.1) (wordWeight (alternatingSides o) (braidBefore β)))
      (SweepAgreement.placedWeight (restContext (alternatingSides o) x)
        (beside (lastStrand n)
          (frontWord (fun i : Fin (n + 1) => o ^^ i.val.bodd) (braidLetters β)))
        (fun i => x.weight i.1)
        (fun i => wordWeight (fun j : Fin (n + 1) => o ^^ j.val.bodd) (braidLetters β) i.1)) :=
  (braidBeside (P := P) (k := k) o x β).agreement

/-- Round-trip composition of `braidBeside` with its inverse is the identity on both sides. -/
theorem braidBeside_roundtrip {n : ℕ} (o : Bool) (x : SweepLetter (Fin (n + 2)))
    (β : List (Fin n × Bool)) :
    ((braidBeside (P := P) (k := k) o x β).trans (braidBeside o x β).symm).front.hom = 𝟙 _ ∧
      ((braidBeside (P := P) (k := k) o x β).trans (braidBeside o x β).symm).back.hom = 𝟙 _ :=
  ⟨(braidBeside o x β).front.hom_inv_id, (braidBeside o x β).back.hom_inv_id⟩

end LastStrandDiagrams

/-! #### 1.3 First-strand splitting and bottom words (`BottomWords`) -/

section BottomWordsAlgebra

/-- `firstSplit m` sends `0` to `.inr ()`. -/
theorem firstSplit_zero (m : ℕ) : firstSplit m 0 = .inr () := rfl

/-- `firstSplit m` sends `i.succ` to `.inl i`. -/
theorem firstSplit_succ {m : ℕ} (i : Fin m) : firstSplit m i.succ = .inl i := rfl

/-- Characterization of the element sent to `.inr ()` by `firstSplit m`. -/
theorem firstSplit_eq_inr_iff {m : ℕ} (i : Fin (m + 1)) :
    firstSplit m i = .inr () ↔ i = 0 := by
  constructor
  · intro h
    have := congrArg (firstSplit m).symm h
    simpa using this
  · rintro rfl
    rfl

/-- Characterization of the elements sent to `.inl j` by `firstSplit m`. -/
theorem firstSplit_eq_inl_iff {m : ℕ} (i : Fin (m + 1)) (j : Fin m) :
    firstSplit m i = .inl j ↔ i = j.succ := by
  constructor
  · intro h
    have := congrArg (firstSplit m).symm h
    simpa using this
  · rintro rfl
    rfl

/-- `alternatingSides o` splits cleanly along `firstSplit (n + 1)` with flipped orientation `!o`
on the remaining `n + 1` strands. -/
theorem alternatingSides_firstSplit {n : ℕ} (o : Bool) :
    alternatingSides (n := n) o =
      Sum.elim (fun i : Fin (n + 1) => (!o) ^^ i.val.bodd) (fun _ => o) ∘
        firstSplit (n + 1) := by
  funext i
  cases i using Fin.cases with
  | zero =>
    simp [alternatingSides, firstSplit_zero]
  | succ j =>
    simp [alternatingSides, firstSplit_succ, Nat.bodd_succ]

/-- `SweepLetter.withKind` keeps the first strand unchanged. -/
theorem withKind_fst {C : Type} (κ : CrossingKind) (x : SweepLetter C) :
    (x.withKind κ).fst = x.fst := rfl

/-- `SweepLetter.withKind` keeps the second strand unchanged. -/
theorem withKind_snd {C : Type} (κ : CrossingKind) (x : SweepLetter C) :
    (x.withKind κ).snd = x.snd := rfl

/-- `SweepLetter.withKind` sets the crossing kind to `κ`. -/
theorem withKind_kind {C : Type} (κ : CrossingKind) (x : SweepLetter C) :
    (x.withKind κ).kind = κ := rfl

/-- Applying `SweepLetter.withKind` twice keeps the outer kind. -/
theorem withKind_withKind {C : Type} (κ₁ κ₂ : CrossingKind) (x : SweepLetter C) :
    (x.withKind κ₁).withKind κ₂ = x.withKind κ₂ := rfl

/-- Applying `SweepLetter.withKind x.kind` recovers `x`. -/
theorem withKind_self {C : Type} (x : SweepLetter C) : x.withKind x.kind = x := rfl

/-- `SweepLetter.withKind` commutes with `SweepLetter.lift`. -/
theorem withKind_lift {C B S : Type} (e : C ≃ B ⊕ S) (κ : CrossingKind) (x : SweepLetter B) :
    (x.withKind κ).lift e = (x.lift e).withKind κ := rfl

/-- `SweepLetter.withKind` commutes with `SweepLetter.flip`. -/
theorem withKind_flip {C : Type} (κ : CrossingKind) (x : SweepLetter C) :
    (x.withKind κ).flip = x.flip.withKind κ := rfl

/-- `SweepLetter.withKind` preserves disjointness of sweep letters. -/
theorem withKind_disjoint {C : Type} {x y : SweepLetter C} (κ₁ κ₂ : CrossingKind)
    (h : x.Disjoint y) : (x.withKind κ₁).Disjoint (y.withKind κ₂) :=
  ⟨h.fst_fst, h.fst_snd, h.snd_fst, h.snd_snd⟩

/-- The kind of `closingLetter p i` is `.internal p`. -/
theorem closingLetter_kind (p : Bool) {m : ℕ} (i : Fin m) :
    (closingLetter p i).kind = .internal p := rfl

/-- Changing the kind of `closingLetter p i` to `.internal q` yields `closingLetter q i`. -/
theorem closingLetter_withKind (p q : Bool) {m : ℕ} (i : Fin m) :
    (closingLetter p i).withKind (.internal q) = closingLetter q i := rfl

/-- `closingLetters p 0` is the empty word. -/
theorem closingLetters_zero (p : Bool) : closingLetters p 0 = [] := rfl

/-- `closingLetters p m` has length `m`. -/
theorem closingLetters_length (p : Bool) (m : ℕ) : (closingLetters p m).length = m := by
  simp [closingLetters]

/-- Every letter of `closingLetters p m` is internal of sign `p`. -/
theorem closingLetters_all_internal (p : Bool) (m : ℕ) {x : SweepLetter (Fin (m + 2))}
    (hx : x ∈ closingLetters p m) : ∃ r : Bool, x.kind = .internal r := by
  unfold closingLetters at hx
  rcases List.mem_map.mp hx with ⟨i, _, rfl⟩
  exact ⟨p, rfl⟩

/-- `externalRow 0 c` is a single external crossing at strand `0`. -/
theorem externalRow_zero (c : Bool) : externalRow 0 c = [externalCrossing c 0] := rfl

/-- `externalRow m c` has length `m + 1`. -/
theorem externalRow_length_eq (m : ℕ) (c : Bool) : (externalRow m c).length = m + 1 := by
  simp [externalRow]

/-- `braidAfter` preserves length. -/
theorem braidAfter_length {n : ℕ} (β : List (Fin n × Bool)) :
    (braidAfter β).length = β.length := by
  rw [braidAfter_eq_lift, lift_map_length, braidLetters_length]

/-- `braidAfter` distributes over braid concatenation. -/
theorem braidAfter_append {n : ℕ} (β₁ β₂ : List (Fin n × Bool)) :
    braidAfter (β₁ ++ β₂) = braidAfter β₁ ++ braidAfter β₂ := by
  rw [braidAfter_eq_lift, braidLetters_append, lift_map_append,
    ← braidAfter_eq_lift, ← braidAfter_eq_lift]

end BottomWordsAlgebra

section BottomWordsDiagrams

variable {R : Type} [CommRing R] {P : Pigments R} {k : Type} [CommRing k] [Algebra k R]
  [Invertible (2 : R)]

/-- Every resolution of `closingLetters p m` has zero `wordWeight`. -/
theorem closingLetters_wordWeight_zero (p : Bool) (m : ℕ) (s : Fin (m + 2) → Bool)
    (i : (frontWord (P := P) (k := k) s (closingLetters p m)).complex.X.ι) :
    wordWeight s (closingLetters p m) i = 0 :=
  wordWeight_eq_zero_of_internal s (closingLetters p m)
    (fun _ hx => closingLetters_all_internal p m hx) i

/-- **Cross-leaf bridge (`WordBeside` + `LastStrand` + `BottomWords`)**:
After the moving strand has passed, `braidAfter β` lies beside the first strand via
`firstSplit (n + 1)` with flipped alternating orientation `!o`. -/
def braidAfterBeside {n : ℕ} (o : Bool) (β : List (Fin n × Bool)) :
    SweepIso (wordMatch (P := P) (k := k) (alternatingSides o) (braidAfter β))
      (besideMatch (firstSplit (n + 1))
        (wordMatch (fun i : Fin (n + 1) => (!o) ^^ i.val.bodd) (braidLetters β)))
      (wordWeight (alternatingSides o) (braidAfter β))
      (fun i => wordWeight (fun j : Fin (n + 1) => (!o) ^^ j.val.bodd) (braidLetters β) i.1) :=
  wordBesideOf (firstSplit (n + 1)) (fun i => (!o) ^^ i.val.bodd) (fun _ => o)
    (braidLetters β) (alternatingSides_firstSplit o) (braidAfter_eq_lift β)

/-- `braidAfterBeside` yields a forward `SweepAgreement`. -/
theorem braidAfterBeside_agreement {n : ℕ} (o : Bool) (β : List (Fin n × Bool)) :
    SweepAgreement (wordMatch (P := P) (k := k) (alternatingSides o) (braidAfter β))
      (besideMatch (firstSplit (n + 1))
        (wordMatch (fun i : Fin (n + 1) => (!o) ^^ i.val.bodd) (braidLetters β)))
      (braidAfterBeside o β).front.hom (braidAfterBeside o β).back.hom
      (wordWeight (alternatingSides o) (braidAfter β))
      (fun i => wordWeight (fun j : Fin (n + 1) => (!o) ^^ j.val.bodd) (braidLetters β) i.1) :=
  (braidAfterBeside (P := P) (k := k) o β).agreement

/-- Round-trip composition of `braidAfterBeside` with its inverse is the identity on both sides. -/
theorem braidAfterBeside_roundtrip {n : ℕ} (o : Bool) (β : List (Fin n × Bool)) :
    ((braidAfterBeside (P := P) (k := k) o β).trans
        (braidAfterBeside o β).symm).front.hom = 𝟙 _ ∧
      ((braidAfterBeside (P := P) (k := k) o β).trans
        (braidAfterBeside o β).symm).back.hom = 𝟙 _ :=
  ⟨(braidAfterBeside o β).front.hom_inv_id, (braidAfterBeside o β).back.hom_inv_id⟩

/-- Explicit `SweepIso` placing the lifted tail of `externalRow (m + 1) c` beside the first strand
via `firstSplit (m + 2)`. -/
def externalRowTailBeside (m : ℕ) (o c : Bool) :
    SweepIso
      (wordMatch (P := P) (k := k) (alternatingSides (n := m + 1) o)
        ((externalRow m (!c)).map (SweepLetter.lift (firstSplit (m + 2)))))
      (besideMatch (firstSplit (m + 2))
        (wordMatch (alternatingSides (n := m) (!o)) (externalRow m (!c))))
      (wordWeight (alternatingSides (n := m + 1) o)
        ((externalRow m (!c)).map (SweepLetter.lift (firstSplit (m + 2)))))
      (fun i => wordWeight (alternatingSides (n := m) (!o)) (externalRow m (!c)) i.1) :=
  wordBesideOf (firstSplit (m + 2)) (alternatingSides (n := m) (!o)) (fun _ => o)
    (externalRow m (!c)) (alternatingSides_firstSplit (n := m + 1) o) rfl

/-- Explicit `SweepIso` placing the lifted prefix of `closingLetters p (m + 1)` beside the first
strand via `firstSplit (m + 2)`. -/
def closingLettersInitBeside (p : Bool) (m : ℕ) (o : Bool) :
    SweepIso
      (wordMatch (P := P) (k := k) (alternatingSides (n := m + 1) o)
        ((closingLetters p m).map (SweepLetter.lift (firstSplit (m + 2)))))
      (besideMatch (firstSplit (m + 2))
        (wordMatch (alternatingSides (n := m) (!o)) (closingLetters p m)))
      (wordWeight (alternatingSides (n := m + 1) o)
        ((closingLetters p m).map (SweepLetter.lift (firstSplit (m + 2)))))
      (fun i => wordWeight (alternatingSides (n := m) (!o)) (closingLetters p m) i.1) :=
  wordBesideOf (firstSplit (m + 2)) (alternatingSides (n := m) (!o)) (fun _ => o)
    (closingLetters p m) (alternatingSides_firstSplit (n := m + 1) o) rfl

/-! #### 1.4 Bundled Section 1 Package (`WordBesideBottomPackage`) -/

/-- Bundled package uniting `WordBeside`, `LastStrand`, and `BottomWords` for a braid word `β`,
orientation `o`, counting bit `c`, closing sign `p`, and top letter `x`. -/
structure WordBesideBottomPackage {n : ℕ} (o c p : Bool) (x : SweepLetter (Fin (n + 2)))
    (β : List (Fin n × Bool)) where
  /-- `braidBefore β` placed beside the last strand. -/
  beforeIso :
    SweepIso (wordMatch (P := P) (k := k) (alternatingSides o) (braidBefore β))
      (besideMatch (lastStrand n)
        (wordMatch (fun i : Fin (n + 1) => o ^^ i.val.bodd) (braidLetters β)))
      (wordWeight (alternatingSides o) (braidBefore β))
      (fun i => wordWeight (fun j : Fin (n + 1) => o ^^ j.val.bodd) (braidLetters β) i.1)
  /-- `braidAfter β` placed beside the first strand. -/
  afterIso :
    SweepIso (wordMatch (P := P) (k := k) (alternatingSides o) (braidAfter β))
      (besideMatch (firstSplit (n + 1))
        (wordMatch (fun i : Fin (n + 1) => (!o) ^^ i.val.bodd) (braidLetters β)))
      (wordWeight (alternatingSides o) (braidAfter β))
      (fun i => wordWeight (fun j : Fin (n + 1) => (!o) ^^ j.val.bodd) (braidLetters β) i.1)
  /-- `braidBefore β` placed beside the last strand below the first letter `x`. -/
  belowFirstIso :
    SweepIso
      ((restMatch (P := P) (k := k) (alternatingSides o) x).plug
        (wordMatch (alternatingSides o) (braidBefore β)))
      ((restMatch (alternatingSides o) x).plug
        (besideMatch (lastStrand n)
          (wordMatch (fun i : Fin (n + 1) => o ^^ i.val.bodd) (braidLetters β))))
      (SweepAgreement.placedWeight (restContext (alternatingSides o) x)
        (frontWord (alternatingSides o) (braidBefore β))
        (fun i => x.weight i.1) (wordWeight (alternatingSides o) (braidBefore β)))
      (SweepAgreement.placedWeight (restContext (alternatingSides o) x)
        (beside (lastStrand n)
          (frontWord (fun i : Fin (n + 1) => o ^^ i.val.bodd) (braidLetters β)))
        (fun i => x.weight i.1)
        (fun i => wordWeight (fun j : Fin (n + 1) => o ^^ j.val.bodd) (braidLetters β) i.1))
  /-- Lift identities for `braidBefore` and `braidAfter`. -/
  braid_lifts :
    braidBefore β = (braidLetters β).map (SweepLetter.lift (lastStrand n)) ∧
      braidAfter β = (braidLetters β).map (SweepLetter.lift (firstSplit (n + 1)))
  /-- Recursive bottom-word splittings for `externalRow` and `closingLetters`. -/
  bottom_splittings :
    externalRow (n + 1) c =
        externalCrossing c 0 ::
          (externalRow n (!c)).map (SweepLetter.lift (firstSplit (n + 2))) ∧
      closingLetters p (n + 1) =
        (closingLetters p n).map (SweepLetter.lift (firstSplit (n + 2))) ++
          [⟨0, Fin.succ 0, by simp, .internal p⟩]
  /-- Zero internal weights for `braidLetters β` and `closingLetters p n`. -/
  zero_weights :
    (∀ i : (frontWord (P := P) (k := k) (fun j : Fin (n + 1) => o ^^ j.val.bodd)
        (braidLetters β)).complex.X.ι,
      wordWeight (fun j : Fin (n + 1) => o ^^ j.val.bodd) (braidLetters β) i = 0) ∧
    (∀ i : (frontWord (P := P) (k := k) (alternatingSides o)
        (closingLetters p n)).complex.X.ι,
      wordWeight (alternatingSides o) (closingLetters p n) i = 0)

/-- Canonical constructor for `WordBesideBottomPackage`. -/
def wordBesideBottomPackage {n : ℕ} (o c p : Bool) (x : SweepLetter (Fin (n + 2)))
    (β : List (Fin n × Bool)) : WordBesideBottomPackage (P := P) (k := k) o c p x β where
  beforeIso := braidBeforeBeside o β
  afterIso := braidAfterBeside o β
  belowFirstIso := braidBeside o x β
  braid_lifts := ⟨braidBefore_eq_lift β, braidAfter_eq_lift β⟩
  bottom_splittings := ⟨externalRow_succ n c, closingLetters_succ p n⟩
  zero_weights := ⟨braidLetters_wordWeight_zero _ β, closingLetters_wordWeight_zero p n _⟩

end BottomWordsDiagrams

end WordBesideLastAndBottom

/-!
### Section 2: Dual R1 Dot Dictionary, Natural Boundary Dots & Framed R1 Shift Package
-/

section R1DotDictionaryBoundaryAndShift

/-! #### 2.1 Dual dot dictionary and independent R1 tests (`DotDictionary`) -/

section DotDictionaryAlgebra

/-- Involutive flip exchanging `.ordinary` and `.dual` dot conventions. -/
def flipConvention : DotConvention → DotConvention
  | .ordinary => .dual
  | .dual => .ordinary

/-- `flipConvention` is an involution. -/
theorem flipConvention_invol (c : DotConvention) : flipConvention (flipConvention c) = c := by
  cases c <;> rfl

/-- The sign `±1` associated to a `DotConvention` in any ring. -/
def conventionSign {R : Type*} [Ring R] : DotConvention → R
  | .ordinary => 1
  | .dual => -1

/-- Flipping the dot convention negates `conventionSign`. -/
theorem conventionSign_flip {R : Type*} [Ring R] (c : DotConvention) :
    conventionSign (R := R) (flipConvention c) = -conventionSign c := by
  cases c <;> simp [flipConvention, conventionSign]

/-- `conventionSign c` squares to `1`. -/
theorem conventionSign_sq {R : Type*} [Ring R] (c : DotConvention) :
    conventionSign (R := R) c * conventionSign c = 1 := by
  cases c <;> simp [conventionSign]

/-- `conventionSign` is injective over any ring where `2` is invertible and nontrivial. -/
theorem conventionSign_injective {R : Type*} [CommRing R] [Invertible (2 : R)] [Nontrivial R] :
    Function.Injective (conventionSign (R := R)) := by
  intro c₁ c₂ h
  cases c₁ <;> cases c₂
  · rfl
  · exfalso
    have h2 : (2 : R) = 0 := by
      simp only [conventionSign] at h
      linear_combination h
    have h1 : (1 : R) = 0 :=
      (invOf_mul_self (2 : R)).symm.trans ((congrArg (⅟(2 : R) * ·) h2).trans (mul_zero _))
    exact zero_ne_one h1.symm
  · exfalso
    have h2 : (2 : R) = 0 := by
      simp only [conventionSign] at h
      linear_combination -h
    have h1 : (1 : R) = 0 :=
      (invOf_mul_self (2 : R)).symm.trans ((congrArg (⅟(2 : R) * ·) h2).trans (mul_zero _))
    exact zero_ne_one h1.symm
  · rfl

section DotDictionaryMatrices

variable {C E : Type} {R : Type*} [CommRing R] [Fintype E] [DecidableEq E]
  [Invertible (2 : R)] (P : Pigments R)

omit [Fintype E] [DecidableEq E] [Invertible (2 : R)] in
/-- Double pigment negation restores the squared pigment eigenvalue. -/
theorem sq_not_not (s : Bool) : (P.r (!(!s)) : R) ^ 2 = (P.r s : R) ^ 2 := by
  rw [Pigments.sq_not, Pigments.sq_not, neg_neg]

omit [Fintype E] [DecidableEq E] in
/-- Double pigment complementation restores the dot eigenvalue. -/
theorem dot_complement_invol (a : E) (σ : E → Bool) :
    P.dot a (fun p => !(!σ p)) = P.dot a σ := by
  rw [Pigments.dot_complement, Pigments.dot_complement, neg_neg]

omit [DecidableEq E] in
/-- Evaluating `conventionDotMat` scales `W.dotMat P a` by `conventionSign c`. -/
theorem conventionDotMat_eq_smul (W : Web C E) (c : DotConvention) (a : E) :
    W.conventionDotMat P c a = conventionSign (R := R) c • W.dotMat P a := by
  cases c <;> simp [Web.conventionDotMat, conventionSign]

omit [DecidableEq E] in
/-- Flipping the dot convention negates `conventionDotMat`. -/
theorem conventionDotMat_flip (W : Web C E) (c : DotConvention) (a : E) :
    W.conventionDotMat P (flipConvention c) a = -W.conventionDotMat P c a := by
  cases c <;> simp [flipConvention, Web.conventionDotMat]

omit [DecidableEq E] in
/-- `conventionDotMat` is symmetric (its transpose equals itself). -/
theorem conventionDotMat_transpose (W : Web C E) (c : DotConvention) (a : E) :
    (W.conventionDotMat P c a).transpose = W.conventionDotMat P c a := by
  cases c <;> simp [Web.conventionDotMat, Web.dotMat, Matrix.diagonal_transpose]

omit [DecidableEq E] in
/-- Any `r1DotDecoration` is an instance of `r1LinearDecoration` with coefficients `±1`. -/
theorem r1DotDecoration_eq_linear (W : Web C E) (strand circle : DotConvention) (a : E) :
    W.r1DotDecoration P strand circle a =
      W.r1LinearDecoration P (conventionSign strand) (conventionSign circle) a := by
  simp only [Web.r1DotDecoration, Web.r1LinearDecoration, conventionDotMat_eq_smul]

omit [DecidableEq E] in
/-- Both ordinary conventions yield the sum of shaded dots `X + Y`. -/
theorem r1DotDecoration_ordinary_ordinary (W : Web C E) (a : E) :
    W.r1DotDecoration P .ordinary .ordinary a =
      W.addCircle.dotMat P (some a) + W.addCircle.dotMat P none := rfl

omit [DecidableEq E] in
/-- Ordinary strand and dual circle yield the negative of the valid shaded difference `X - Y`. -/
theorem r1DotDecoration_ordinary_dual (W : Web C E) (a : E) :
    W.r1DotDecoration P .ordinary .dual a = -W.r1DotDecoration P .dual .ordinary a := by
  simp only [Web.r1DotDecoration, Web.conventionDotMat]
  abel

omit [DecidableEq E] in
/-- Both dual conventions yield the negative sum `-(X + Y)`. -/
theorem r1DotDecoration_dual_dual (W : Web C E) (a : E) :
    W.r1DotDecoration P .dual .dual a = -W.r1DotDecoration P .ordinary .ordinary a := by
  simp only [Web.r1DotDecoration, Web.conventionDotMat]
  abel

omit [DecidableEq E] in
/-- `r1LinearDecoration` is zero at `(0, 0)`. -/
theorem r1LinearDecoration_zero (W : Web C E) (a : E) :
    W.r1LinearDecoration P 0 0 a = 0 := by
  simp [Web.r1LinearDecoration]

omit [DecidableEq E] in
/-- `r1LinearDecoration` is additive in its pair of scalar coefficients. -/
theorem r1LinearDecoration_add (W : Web C E) (u₁ v₁ u₂ v₂ : R) (a : E) :
    W.r1LinearDecoration P (u₁ + u₂) (v₁ + v₂) a =
      W.r1LinearDecoration P u₁ v₁ a + W.r1LinearDecoration P u₂ v₂ a := by
  simp only [Web.r1LinearDecoration, add_smul]
  abel

omit [DecidableEq E] in
/-- `r1LinearDecoration` is homogeneous in its pair of scalar coefficients. -/
theorem r1LinearDecoration_smul (W : Web C E) (r u v : R) (a : E) :
    W.r1LinearDecoration P (r * u) (r * v) a = r • W.r1LinearDecoration P u v a := by
  simp only [Web.r1LinearDecoration, smul_add, mul_smul]

omit [DecidableEq E] in
/-- `r1LinearDecoration` is symmetric (equals its own transpose). -/
theorem r1LinearDecoration_transpose (W : Web C E) (u v : R) (a : E) :
    (W.r1LinearDecoration P u v a).transpose = W.r1LinearDecoration P u v a := by
  simp [Web.r1LinearDecoration, Web.dotMat, Matrix.diagonal_transpose]

/-- Over a nontrivial ring with `2` invertible, `(dual, ordinary)` is the UNIQUE pair of
dot conventions passing both the saddle kernel test and the sphere normalization test. -/
theorem r1DotDecoration_unique_conventions [Nontrivial R] (W : Web C E)
    (strand circle : DotConvention) (a : E)
    (hkernel : W.birthMat P ⬝ (W.r1DotDecoration P strand circle a ⬝
      W.addCircle.saddleMat P (some a) none) = 0)
    (hnorm : W.birthMat P ⬝ (W.r1DotDecoration P strand circle a ⬝ W.deathMat P) = W.proj) :
    strand = .dual ∧ circle = .ordinary := by
  rw [r1DotDecoration_eq_linear] at hkernel hnorm
  obtain ⟨hu, hv⟩ := Web.r1LinearDecoration_unique P W _ _ a hkernel hnorm
  exact ⟨conventionSign_injective hu, conventionSign_injective hv⟩

/-- Interpreting both dots as ordinary fails the saddle kernel test over any nontrivial ring. -/
theorem r1DotDecoration_ordinary_ordinary_fails_saddle [Nontrivial R] (W : Web C E) (a : E) :
    W.birthMat P ⬝ (W.r1DotDecoration P .ordinary .ordinary a ⬝
      W.addCircle.saddleMat P (some a) none) ≠ 0 := by
  intro h
  rw [r1DotDecoration_eq_linear] at h
  have hsum := Web.r1LinearDecoration_kernel_coeff P W _ _ a h
  simp only [conventionSign] at hsum
  have h2 : (2 : R) = 0 := by linear_combination hsum
  have h1 : (1 : R) = 0 :=
    (invOf_mul_self (2 : R)).symm.trans ((congrArg (⅟(2 : R) * ·) h2).trans (mul_zero _))
  exact zero_ne_one h1.symm

/-- Transposing the cup correction identity recovers the cap correction identity. -/
theorem r1DotDecoration_cup_transpose_eq_cap (W : Web C E) (a : E) :
    (W.birthMat P ⬝ W.r1DotDecoration P .dual .ordinary a).transpose =
      W.r1DotDecoration P .dual .ordinary a ⬝ W.deathMat P := by
  rw [Matrix.transpose_mul, r1DotDecoration_eq_linear, r1LinearDecoration_transpose,
    ← r1DotDecoration_eq_linear]
  rfl

end DotDictionaryMatrices

end DotDictionaryAlgebra

/-! #### 2.2 Natural boundary-dot chain maps and movie transport (`BoundaryDots`) -/

section BoundaryDotsAlgebra

variable {R : Type} [CommRing R] [Invertible (2 : R)]
  {P : Pigments R} {k : Type} [CommRing k] [Algebra k R] {C : Type}

omit [Invertible (2 : R)] [CommRing k] [Algebra k R] in
/-- `boundaryArc (.inl c)` is the outgoing arc `X.web.out c`. -/
theorem boundaryArc_inl (c : C) (X : FoamCat P k C) :
    boundaryArc (.inl c) X = X.web.out c := rfl

omit [Invertible (2 : R)] [CommRing k] [Algebra k R] in
/-- `boundaryArc (.inr c)` is the incoming arc `X.web.next (X.web.out c)`. -/
theorem boundaryArc_inr (c : C) (X : FoamCat P k C) :
    boundaryArc (.inr c) X = X.web.next (X.web.out c) := rfl

/-- Boundary dots commute with composites of foam morphisms. -/
theorem boundaryDot_comp_naturality (b : BoundaryMark C) {X Y Z : FoamCat P k C}
    (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g) ≫ boundaryDot b Z = boundaryDot b X ≫ shiftMap 2 (f ≫ g) :=
  boundaryDot_naturality b (f ≫ g)

/-- Conjugating `boundaryDot b` by a foam isomorphism reproduces `boundaryDot b`. -/
theorem boundaryDot_iso_conj (b : BoundaryMark C) {X Y : FoamCat P k C} (e : X ≅ Y) :
    e.inv ≫ boundaryDot b X ≫ shiftMap 2 e.hom = boundaryDot b Y := by
  rw [← boundaryDot_naturality b e.hom, ← Category.assoc, e.inv_hom_id, Category.id_comp]

/-- `boundaryDotCx` commutes with composites of chain maps. -/
theorem boundaryDotCx_comp_naturality (b : BoundaryMark C) {K L M : Cx (FoamCat P k C)}
    (φ : K ⟶ L) (ψ : L ⟶ M) :
    (φ ≫ ψ) ≫ boundaryDotCx b M = boundaryDotCx b K ≫ (shiftCx 2).map (φ ≫ ψ) :=
  boundaryDotCx_naturality b (φ ≫ ψ)

/-- `boundaryDecorationNatTrans` at `(0, 0)` is the zero natural transformation. -/
theorem boundaryDecorationNatTrans_zero (x y : BoundaryMark C) (X : FoamCat P k C) :
    (boundaryDecorationNatTrans (P := P) (k := k) 0 0 x y).app X = 0 := by
  simp [boundaryDecorationNatTrans]

/-- `boundaryDecorationNatTrans` at `(1, 0)` is `boundaryDot x`. -/
theorem boundaryDecorationNatTrans_one_zero (x y : BoundaryMark C) (X : FoamCat P k C) :
    (boundaryDecorationNatTrans (P := P) (k := k) 1 0 x y).app X = boundaryDot x X := by
  simp [boundaryDecorationNatTrans]

/-- `boundaryDecorationNatTrans` at `(0, 1)` is `boundaryDot y`. -/
theorem boundaryDecorationNatTrans_zero_one (x y : BoundaryMark C) (X : FoamCat P k C) :
    (boundaryDecorationNatTrans (P := P) (k := k) 0 1 x y).app X = boundaryDot y X := by
  simp [boundaryDecorationNatTrans]

/-- Swapping coefficients and boundary marks leaves `boundaryDecorationNatTrans` unchanged. -/
theorem boundaryDecorationNatTrans_swap (a b : k) (x y : BoundaryMark C) (X : FoamCat P k C) :
    (boundaryDecorationNatTrans (P := P) (k := k) a b x y).app X =
      (boundaryDecorationNatTrans b a y x).app X := by
  simp only [boundaryDecorationNatTrans, add_comm]

/-- `boundaryDecorationNatTrans` is additive in its coefficient pair. -/
theorem boundaryDecorationNatTrans_add (a₁ b₁ a₂ b₂ : k) (x y : BoundaryMark C)
    (X : FoamCat P k C) :
    (boundaryDecorationNatTrans (P := P) (k := k) (a₁ + a₂) (b₁ + b₂) x y).app X =
      (boundaryDecorationNatTrans a₁ b₁ x y).app X +
        (boundaryDecorationNatTrans a₂ b₂ x y).app X := by
  simp only [boundaryDecorationNatTrans, add_smul]
  abel

/-- `boundaryDecorationNatTrans` is `k`-homogeneous in its coefficient pair. -/
theorem boundaryDecorationNatTrans_smul (r a b : k) (x y : BoundaryMark C) (X : FoamCat P k C) :
    (boundaryDecorationNatTrans (P := P) (k := k) (r * a) (r * b) x y).app X =
      r • (boundaryDecorationNatTrans a b x y).app X := by
  simp only [boundaryDecorationNatTrans, smul_add, mul_smul]

/-- `boundaryDecorationCx` at `(1, 0)` equals `boundaryDotCx x`. -/
theorem boundaryDecorationCx_one_zero (x y : BoundaryMark C) (K : Cx (FoamCat P k C)) :
    boundaryDecorationCx 1 0 x y K = boundaryDotCx x K :=
  congrArg (fun α => (Cx.mapNatTrans α).app K)
    (NatTrans.ext (funext fun X => boundaryDecorationNatTrans_one_zero x y X))

/-- `boundaryDecorationCx` at `(0, 1)` equals `boundaryDotCx y`. -/
theorem boundaryDecorationCx_zero_one (x y : BoundaryMark C) (K : Cx (FoamCat P k C)) :
    boundaryDecorationCx 0 1 x y K = boundaryDotCx y K :=
  congrArg (fun α => (Cx.mapNatTrans α).app K)
    (NatTrans.ext (funext fun X => boundaryDecorationNatTrans_zero_one x y X))

/-- Swapping coefficients and marks leaves `boundaryDecorationCx` unchanged. -/
theorem boundaryDecorationCx_swap (a b : k) (x y : BoundaryMark C) (K : Cx (FoamCat P k C)) :
    boundaryDecorationCx a b x y K = boundaryDecorationCx b a y x K :=
  congrArg (fun α => (Cx.mapNatTrans α).app K)
    (NatTrans.ext (funext fun X => boundaryDecorationNatTrans_swap a b x y X))

/-- Chain-homotopy invariance of boundary-decoration transport: if `φ` and `ψ` are chain homotopic,
then `φ ≫ boundaryDecorationCx` is homotopic to `boundaryDecorationCx ≫ shiftCx 2 ψ`. -/
theorem boundaryDecorationCx_homotopic (a b : k) (x y : BoundaryMark C)
    {K L : Cx (FoamCat P k C)} {φ ψ : K ⟶ L} (h : Cx.Homotopic φ ψ) :
    Cx.Homotopic (φ ≫ boundaryDecorationCx a b x y L)
      (boundaryDecorationCx a b x y K ≫ (shiftCx 2).map ψ) :=
  (h.comp_left (boundaryDecorationCx a b x y L)).trans
    (.of_eq (boundaryDecorationCx_naturality a b x y ψ))

/-- Boundary-decoration transport commutes with movie concatenation. -/
theorem boundaryDecoration_then
    {Event : {C : Type} → Diagram P k C → Diagram P k C → Type*}
    (eventMap : ∀ {C : Type} {D E : Diagram P k C}, Event D E → (D.complex ⟶ E.complex))
    (a b : k) (x y : BoundaryMark C) {D E F : Diagram P k C}
    (m₁ : Movie Event D E) (m₂ : Movie Event E F) :
    (m₁.then m₂).map eventMap ≫ boundaryDecorationCx a b x y F.complex =
      boundaryDecorationCx a b x y D.complex ≫
        (shiftCx 2).map (m₁.map eventMap) ≫ (shiftCx 2).map (m₂.map eventMap) := by
  rw [Movie.boundaryDecoration_naturality eventMap a b x y (m₁.then m₂),
    Movie.map_then, Functor.map_comp]

end BoundaryDotsAlgebra

/-! #### 2.3 Framed R1 dot comparison and diagram shift (`R1Dots`, `R1Shift`) -/

section R1DotsAndShift

variable {R : Type} [CommRing R] [Invertible (2 : R)]
  {P : Pigments R} {k : Type} [CommRing k] [Algebra k R]

/-- Explicit matrix value of `circleDotDifference`. -/
theorem circleDotDifference_val :
    (circleDotDifference (P := P) (k := k)).val =
      curlCircle.web.dotMat P true - curlCircle.web.dotMat P false := rfl

/-- The `(true, false)` entry of `r1DotComparison` is `eqToHom posCurl_last ≫ r1Decoration`. -/
theorem r1DotComparison_f_true_false :
    (r1DotComparison (P := P) (k := k)).f true false = eqToHom posCurl_last ≫ r1Decoration := rfl

/-- The `(false, false)` entry of `r1DotComparison` vanishes. -/
theorem r1DotComparison_f_false_false :
    (r1DotComparison (P := P) (k := k)).f false false = 0 := rfl

/-- The `(false, true)` entry of `r1DotComparison` vanishes. -/
theorem r1DotComparison_f_false_true :
    (r1DotComparison (P := P) (k := k)).f false true = 0 := rfl

/-- The `(true, true)` entry of `r1DotComparison` vanishes. -/
theorem r1DotComparison_f_true_true :
    (r1DotComparison (P := P) (k := k)).f true true = 0 := rfl

/-- Round-trip composition of `r1DotComparison` with its homotopy inverse is homotopic to `𝟙`. -/
theorem r1DotComparison_hom_inv :
    Cx.Homotopic (r1DotComparison (P := P) (k := k) ≫ r1DotComparisonEquiv.inv) (𝟙 posCurl) :=
  r1DotComparisonEquiv.hom_inv

/-- Reverse round-trip composition of `r1DotComparisonEquiv` is homotopic to `𝟙`. -/
theorem r1DotComparison_inv_hom :
    Cx.Homotopic (r1DotComparisonEquiv.inv ≫ r1DotComparison (P := P) (k := k))
      (𝟙 ((shiftCx 2).obj negCurl)) :=
  r1DotComparisonEquiv.inv_hom

/-- **Cross-leaf bridge (`BoundaryDots` + `R1Dots`)**:
`r1DotComparison` commutes strictly with any marked boundary-dot decoration. -/
theorem r1DotComparison_boundaryDecoration_naturality (a b : k)
    (x y : BoundaryMark Unit) :
    r1DotComparison (P := P) (k := k) ≫
        boundaryDecorationCx a b x y ((shiftCx 2).obj negCurl) =
      boundaryDecorationCx a b x y posCurl ≫
        (shiftCx 2).map (r1DotComparison (P := P) (k := k)) :=
  boundaryDecorationCx_naturality a b x y (r1DotComparison (P := P) (k := k))

/-- `negativeCurlTwoRecut` is a strict isomorphism between `negativeCurlTwo.complex` and
`(shiftCx 2).obj negCurl`. -/
theorem negativeCurlTwoRecut_iso_laws :
    (negativeCurlTwoRecut (P := P) (k := k)).iso.hom ≫ negativeCurlTwoRecut.iso.inv = 𝟙 _ ∧
      (negativeCurlTwoRecut (P := P) (k := k)).iso.inv ≫ negativeCurlTwoRecut.iso.hom = 𝟙 _ :=
  ⟨negativeCurlTwoRecut.iso.hom_inv_id, negativeCurlTwoRecut.iso.inv_hom_id⟩

/-- Composing `dotComparison` with `negativeCurlTwoRecut.iso.hom` recovers `r1DotComparison`. -/
theorem dotComparison_comp_recut :
    dotComparison (P := P) (k := k) ≫ negativeCurlTwoRecut.iso.hom = r1DotComparison := by
  simp only [dotComparison, Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- Exact diagram-level homotopy equivalence between `positiveCurl.complex` and
`negativeCurlTwo.complex`, lifting `r1DotComparisonEquiv` across `negativeCurlTwoRecut`. -/
def dotComparisonEquiv :
    Cx.HEquiv (positiveCurl (P := P) (k := k)).complex negativeCurlTwo.complex :=
  r1DotComparisonEquiv.trans (Cx.HEquiv.ofIso negativeCurlTwoRecut.iso.symm)

/-- The forward map of `dotComparisonEquiv` is `dotComparison`. -/
theorem dotComparisonEquiv_hom :
    (dotComparisonEquiv (P := P) (k := k)).hom = dotComparison := rfl

/-- `strandShift` preserves homological-degree parity. -/
theorem strandShift_sameParity : (strandShift (P := P) (k := k)).SameParity := fun _ => rfl

/-- `curlShift` preserves homological-degree parity. -/
theorem curlShift_sameParity : (curlShift (P := P) (k := k)).SameParity := fun i => by
  cases i <;> rfl

/-- Exact diagram-level factorization of the shifted negative R1 insertion through
`dotComparison`. -/
theorem positiveInclusion_comp_dotComparison :
    (positiveCurlInclusion : (positiveStrand (P := P) (k := k)).complex ⟶ positiveCurl.complex) ≫
        dotComparison =
      (shiftCx 2).map negativeCurlInclusion ≫ negativeCurlTwoRecut.iso.inv := by
  rw [dotComparison, ← Category.assoc, positiveInclusion_dotComparison]

/-- **Cross-leaf bridge (`R1Dots` + `R1Shift` + `DiagramContext`)**:
In any matched exterior `(K, K')`, the placed negative R1 insertion has the exact same entries
as the placed positive R1 insertion followed by `dotComparison`. -/
theorem negativeInclusion_place_sameEntries {D : Type}
    {K K' : DiagramContext P k Unit D} (κ : K.Match K') :
    SameEntries (κ.plug strandShift) (κ.plug curlShift)
      (K.map ((positiveCurlInclusion :
          (positiveStrand (P := P) (k := k)).complex ⟶ positiveCurl.complex) ≫
        dotComparison)).f
      (K'.map (X := negativeStrand) (Y := negativeCurl)
        (negativeCurlInclusion :
          (negativeStrand (P := P) (k := k)).complex ⟶ negativeCurl.complex)).f :=
  SameEntries.map negativeInclusion_sameEntries κ

/-- **Cross-leaf bridge (`BoundaryDots` + `R1Shift`)**:
`dotComparison` commutes strictly with any marked boundary-dot decoration. -/
theorem dotComparison_boundaryDecoration_naturality (a b : k) (x y : BoundaryMark Unit) :
    dotComparison (P := P) (k := k) ≫ boundaryDecorationCx a b x y negativeCurlTwo.complex =
      boundaryDecorationCx a b x y positiveCurl.complex ≫ (shiftCx 2).map dotComparison :=
  boundaryDecorationCx_naturality a b x y dotComparison

/-! #### 2.4 Bundled Section 2 Package (`R1DotShiftBoundaryPackage`) -/

/-- Bundled package uniting `DotDictionary`, `BoundaryDots`, `R1Dots`, and `R1Shift` for a web
`W`, arc `a`, coefficients `(u, v)`, boundary marks `(x, y)`, and matched exterior `κ`. -/
structure R1DotShiftBoundaryPackage {C E D : Type} [Fintype E] [DecidableEq E]
    (W : Web C E) (a : E) (u v : k) (x y : BoundaryMark Unit)
    {K K' : DiagramContext P k Unit D} (κ : K.Match K') where
  /-- Dual strand dot and ordinary circle dot pass both independent R1 tests. -/
  dual_ordinary_tests :
    W.birthMat P ⬝ (W.r1DotDecoration P .dual .ordinary a ⬝
        W.addCircle.saddleMat P (some a) none) = 0 ∧
      W.birthMat P ⬝ (W.r1DotDecoration P .dual .ordinary a ⬝ W.deathMat P) = W.proj
  /-- Cup and cap dot corrections match the rmaps formulas. -/
  cup_cap_corrections :
    W.birthMat P ⬝ W.r1DotDecoration P .dual .ordinary a =
        W.birthMat P ⬝ W.addCircle.dotMat P none - W.dotMat P a ⬝ W.birthMat P ∧
      W.r1DotDecoration P .dual .ordinary a ⬝ W.deathMat P =
        W.addCircle.dotMat P none ⬝ W.deathMat P - W.deathMat P ⬝ W.dotMat P a
  /-- The translated decoration equals `circleDotDifference` and annihilates the curl saddle. -/
  r1_decoration_laws :
    r1Decoration (P := P) (k := k) = circleDotDifference ∧
      (r1Decoration (P := P) (k := k)).val ⬝ ((negCurl (P := P) (k := k)).d false true).val = 0
  /-- Both R1 inclusion and projection factor exactly through `r1DotComparison`. -/
  r1_factorizations :
    positiveCurlInclusion (P := P) (k := k) ≫ r1DotComparison =
        (shiftCx 2).map negativeCurlInclusion ∧
      r1DotComparison (P := P) (k := k) ≫ (shiftCx 2).map negativeCurlProjection =
        positiveCurlProjection
  /-- Diagram-level homotopy equivalence between `positiveCurl` and `negativeCurlTwo`. -/
  diagramEquiv : Cx.HEquiv (positiveCurl (P := P) (k := k)).complex negativeCurlTwo.complex
  /-- Placed matched-coordinate entry equality for the shifted negative R1 insertion. -/
  placed_same_entries :
    SameEntries (κ.plug strandShift) (κ.plug curlShift)
      (K.map ((positiveCurlInclusion :
          (positiveStrand (P := P) (k := k)).complex ⟶ positiveCurl.complex) ≫
        dotComparison)).f
      (K'.map (X := negativeStrand) (Y := negativeCurl)
        (negativeCurlInclusion :
          (negativeStrand (P := P) (k := k)).complex ⟶ negativeCurl.complex)).f
  /-- Boundary-dot decoration naturality across `dotComparison`. -/
  boundary_dot_comm :
    dotComparison (P := P) (k := k) ≫ boundaryDecorationCx u v x y negativeCurlTwo.complex =
      boundaryDecorationCx u v x y positiveCurl.complex ≫ (shiftCx 2).map dotComparison

/-- Canonical constructor for `R1DotShiftBoundaryPackage`. -/
def r1DotShiftBoundaryPackage {C E D : Type} [Fintype E] [DecidableEq E]
    (W : Web C E) (a : E) (u v : k) (x y : BoundaryMark Unit)
    {K K' : DiagramContext P k Unit D} (κ : K.Match K') :
    R1DotShiftBoundaryPackage (P := P) (k := k) W a u v x y κ where
  dual_ordinary_tests := Web.r1DotDecoration_tests P W a
  cup_cap_corrections :=
    ⟨Web.r1DotDecoration_cup_correction P W a, Web.r1DotDecoration_cap_correction P W a⟩
  r1_decoration_laws := ⟨r1Decoration_eq, r1Decoration_saddle⟩
  r1_factorizations := ⟨positiveInclusion_dotComparison, dotComparison_negativeProjection⟩
  diagramEquiv := dotComparisonEquiv
  placed_same_entries := negativeInclusion_place_sameEntries κ
  boundary_dot_comm := dotComparison_boundaryDecoration_naturality u v x y

end R1DotsAndShift

end R1DotDictionaryBoundaryAndShift

/-!
### Section 3: Mirror Exchange, External Strand Cancellation & Closed Top RII Package
-/

section MirrorStrandAndClosedR2

variable {R : Type} [CommRing R] {P : Pigments R} {k : Type} [CommRing k] [Algebra k R]
  [Invertible (2 : R)]

/-! #### 3.1 Mirror exchange theory (`MirrorExchange`) -/

section MirrorExchangeAlgebra

variable {C : Type}

/-- Every `IsMirror` witness identifies the front diagram with the mirror of the back diagram. -/
theorem isMirror_eq_mirror {X X' : Diagram P k C} {m : X'.Match X} (hm : IsMirror m) :
    X.mirror = X' :=
  hm.eq

/-- Triple vertical stack closure for `IsMirror`. -/
theorem isMirror_stack_three (s : C → Bool) {X X' Y Y' Z Z' : Diagram P k C}
    {m : X'.Match X} {l : Y'.Match Y} {q : Z'.Match Z}
    (hm : IsMirror m) (hl : IsMirror l) (hq : IsMirror q) :
    IsMirror (stackMatch s (stackMatch s m l) q) :=
  (hm.stack s hl).stack s hq

/-- The mirror homotopy equivalence `hm.equiv hl e` satisfies `hom ≫ inv ≈ 𝟙`. -/
theorem isMirror_equiv_hom_inv {X X' Y Y' : Diagram P k C} {m : X'.Match X} {l : Y'.Match Y}
    (hm : IsMirror m) (hl : IsMirror l) (e : Cx.HEquiv X.complex Y.complex) :
    Cx.Homotopic ((hm.equiv hl e).hom ≫ (hm.equiv hl e).inv) (𝟙 X'.complex) :=
  (hm.equiv hl e).hom_inv

/-- The mirror homotopy equivalence `hm.equiv hl e` satisfies `inv ≫ hom ≈ 𝟙`. -/
theorem isMirror_equiv_inv_hom {X X' Y Y' : Diagram P k C} {m : X'.Match X} {l : Y'.Match Y}
    (hm : IsMirror m) (hl : IsMirror l) (e : Cx.HEquiv X.complex Y.complex) :
    Cx.Homotopic ((hm.equiv hl e).inv ≫ (hm.equiv hl e).hom) (𝟙 Y'.complex) :=
  (hm.equiv hl e).inv_hom

/-- Forward `SweepAgreement` extracted from `IsMirror.exchange`. -/
theorem isMirror_exchange_hom {X X' Y Y' : Diagram P k C} {m : X'.Match X} {l : Y'.Match Y}
    (hm : IsMirror m) (hl : IsMirror l) (e : Cx.HEquiv X.complex Y.complex)
    {g : X'.complex.X.ι → SweepWeight} {t : X.complex.X.ι → R}
    (h : TransposeSign e.hom.f e.inv.f t)
    (hs : ∀ i j, e.hom.f (m.index i) j ≠ 0 →
      (g i).1 = 0 ∧ (g i).2.1 = 0 ∧ t (m.index i) = ((g i).sign : R)) :
    SweepAgreement m l (hm.equiv hl e).hom e.hom g (fun _ => 0) :=
  (hm.exchange hl e h hs).1

/-- Inverse `SweepAgreement` extracted from `IsMirror.exchange`. -/
theorem isMirror_exchange_inv {X X' Y Y' : Diagram P k C} {m : X'.Match X} {l : Y'.Match Y}
    (hm : IsMirror m) (hl : IsMirror l) (e : Cx.HEquiv X.complex Y.complex)
    {g : X'.complex.X.ι → SweepWeight} {t : X.complex.X.ι → R}
    (h : TransposeSign e.hom.f e.inv.f t)
    (hs : ∀ i j, e.hom.f (m.index i) j ≠ 0 →
      (g i).1 = 0 ∧ (g i).2.1 = 0 ∧ t (m.index i) = ((g i).sign : R)) :
    SweepAgreement l m (hm.equiv hl e).inv e.inv (fun _ => 0) g :=
  (hm.exchange hl e h hs).2

/-- Composing the forward and inverse `SweepAgreement`s from `IsMirror.exchange` gives self
agreement on `X'`/`X` and on `Y'`/`Y`. -/
theorem isMirror_exchange_roundtrip {X X' Y Y' : Diagram P k C} {m : X'.Match X} {l : Y'.Match Y}
    (hm : IsMirror m) (hl : IsMirror l) (e : Cx.HEquiv X.complex Y.complex)
    {g : X'.complex.X.ι → SweepWeight} {t : X.complex.X.ι → R}
    (h : TransposeSign e.hom.f e.inv.f t)
    (hs : ∀ i j, e.hom.f (m.index i) j ≠ 0 →
      (g i).1 = 0 ∧ (g i).2.1 = 0 ∧ t (m.index i) = ((g i).sign : R)) :
    SweepAgreement m m ((hm.equiv hl e).hom ≫ (hm.equiv hl e).inv) (e.hom ≫ e.inv) g g ∧
      SweepAgreement l l ((hm.equiv hl e).inv ≫ (hm.equiv hl e).hom) (e.inv ≫ e.hom)
        (fun _ => 0) (fun _ => 0) :=
  let ⟨h1, h2⟩ := hm.exchange hl e h hs
  ⟨h1.comp h2, h2.comp h1⟩

/-- Vertical stack of a negative external crossing above a positive external crossing is a mirror
pair for `strandChangeBack` and `strandChange`. -/
theorem isMirror_cancelPair [Fintype C] [DecidableEq C] (s : C → Bool) {a b : C} (h : a ≠ b) :
    IsMirror (stackMatch s (strandChangeBack (P := P) (k := k) h) (strandChange h)) :=
  (IsMirror.changeBack h).stack s (IsMirror.change h)

end MirrorExchangeAlgebra

/-! #### 3.2 External strand cancellation (`StrandCancel`) -/

section StrandCancelAlgebra

variable {C : Type} [Fintype C] [DecidableEq C] {s : C → Bool}

omit [Fintype C] in
/-- `StrandCancel.split` maps the first strand `a` to `.inl false`. -/
theorem strandCancel_split_fst {a b : C} (h : a ≠ b) :
    (StrandCancel.split h).val a = .inl false :=
  (StrandCancel.split h).property.1

omit [Fintype C] in
/-- `StrandCancel.split` maps the second strand `b` to `.inl true`. -/
theorem strandCancel_split_snd {a b : C} (h : a ≠ b) :
    (StrandCancel.split h).val b = .inl true :=
  (StrandCancel.split h).property.2

omit [Fintype C] in
/-- The inverse of `StrandCancel.split` maps `.inl false` back to `a`. -/
theorem strandCancel_split_symm_false {a b : C} (h : a ≠ b) :
    (StrandCancel.split h).val.symm (.inl false) = a :=
  (Equiv.symm_apply_eq _).mpr (strandCancel_split_fst h).symm

omit [Fintype C] in
/-- The inverse of `StrandCancel.split` maps `.inl true` back to `b`. -/
theorem strandCancel_split_symm_true {a b : C} (h : a ≠ b) :
    (StrandCancel.split h).val.symm (.inl true) = b :=
  (Equiv.symm_apply_eq _).mpr (strandCancel_split_snd h).symm

/-- Evaluation of `StrandCancel.frontWeight` at `(false, false)`. -/
theorem strandCancel_frontWeight_ff {a b : C} (h : a ≠ b) (c d : Bool)
    (i : (stack s (strandCrossing (P := P) (k := k) h false)
      (strandCrossing h true)).complex.X.ι) (h1 : i.1 = false) (h2 : i.2 = false) :
    StrandCancel.frontWeight h c d i = (1, -1, .ofMul (if d then -1 else 1)) := by
  rcases i with ⟨_ | _, _ | _⟩
  · simp [StrandCancel.frontWeight, turnback, CrossingKind.weight]
  · exact Bool.noConfusion h2
  · exact Bool.noConfusion h1
  · exact Bool.noConfusion h1

/-- Evaluation of `StrandCancel.frontWeight` at `(false, true)`. -/
theorem strandCancel_frontWeight_ft {a b : C} (h : a ≠ b) (c d : Bool)
    (i : (stack s (strandCrossing (P := P) (k := k) h false)
      (strandCrossing h true)).complex.X.ι) (h1 : i.1 = false) (h2 : i.2 = true) :
    StrandCancel.frontWeight h c d i = 0 := by
  rcases i with ⟨_ | _, _ | _⟩
  · exact Bool.noConfusion h2
  · simp [StrandCancel.frontWeight, turnback, CrossingKind.weight]
  · exact Bool.noConfusion h1
  · exact Bool.noConfusion h1

/-- Evaluation of `StrandCancel.frontWeight` at `(true, false)`. -/
theorem strandCancel_frontWeight_tf {a b : C} (h : a ≠ b) (c d : Bool)
    (i : (stack s (strandCrossing (P := P) (k := k) h false)
      (strandCrossing h true)).complex.X.ι) (h1 : i.1 = true) (h2 : i.2 = false) :
    StrandCancel.frontWeight h c d i =
      ((-1, 1, .ofMul (if c then -1 else 1)) : SweepWeight) +
        (1, -1, .ofMul (if d then -1 else 1)) := by
  rcases i with ⟨_ | _, _ | _⟩
  · exact Bool.noConfusion h1
  · exact Bool.noConfusion h1
  · simp [StrandCancel.frontWeight, turnback, CrossingKind.weight]
  · exact Bool.noConfusion h2

/-- Evaluation of `StrandCancel.frontWeight` at `(true, true)`. -/
theorem strandCancel_frontWeight_tt {a b : C} (h : a ≠ b) (c d : Bool)
    (i : (stack s (strandCrossing (P := P) (k := k) h false)
      (strandCrossing h true)).complex.X.ι) (h1 : i.1 = true) (h2 : i.2 = true) :
    StrandCancel.frontWeight h c d i = (-1, 1, .ofMul (if c then -1 else 1)) := by
  rcases i with ⟨_ | _, _ | _⟩
  · exact Bool.noConfusion h1
  · exact Bool.noConfusion h1
  · exact Bool.noConfusion h2
  · simp [StrandCancel.frontWeight, turnback, CrossingKind.weight]

/-- At every resolution, the front and back external degrees of `StrandCancel.frontWeight` sum to
zero (`front + back = 0`). -/
theorem strandCancel_frontWeight_balance {a b : C} (h : a ≠ b) (c d : Bool)
    (i : (stack s (strandCrossing (P := P) (k := k) h false)
      (strandCrossing h true)).complex.X.ι) :
    (StrandCancel.frontWeight h c d i).1 + (StrandCancel.frontWeight h c d i).2.1 = 0 := by
  rcases i with ⟨_ | _, _ | _⟩ <;> cases c <;> cases d <;> rfl

/-- On palindromic resolutions (`i.1 ≠ i.2`) when `d = !c`, `StrandCancel.frontWeight` has
external degree `(0, 0)` and sign equal to `turnbackSign (!i.1, !i.2)`. -/
theorem strandCancel_frontWeight_palindromic {a b : C} (h : a ≠ b) {c d : Bool} (hd : d = !c)
    (i : (stack s (strandCrossing (P := P) (k := k) h false)
      (strandCrossing h true)).complex.X.ι) (hi : i.1 ≠ i.2) :
    (StrandCancel.frontWeight h c d i).1 = 0 ∧
      (StrandCancel.frontWeight h c d i).2.1 = 0 ∧
      (FoamCat.RII.Parallel.turnbackSign (R := R) (!i.1, !i.2)) =
        ((StrandCancel.frontWeight h c d i).sign : R) := by
  subst hd
  rcases i with ⟨_ | _, _ | _⟩
  · exact absurd rfl hi
  · cases c <;> exact ⟨rfl, rfl, by
      simp [FoamCat.RII.Parallel.turnbackSign, StrandCancel.frontWeight, turnback,
        CrossingKind.weight, SweepWeight.sign]⟩
  · cases c <;> exact ⟨rfl, rfl, by
      simp [FoamCat.RII.Parallel.turnbackSign, StrandCancel.frontWeight, turnback,
        CrossingKind.weight, SweepWeight.sign]⟩
  · exact absurd rfl hi

/-- Forward RII removal `SweepAgreement` for two cancelling neighbouring external crossings. -/
theorem strandCancel_removal_agreement {a b : C} (h : a ≠ b) (hs : s b = !s a)
    (c d : Bool) (hd : d = !c) :
    SweepAgreement (stackMatch s (strandChangeBack h) (strandChange h)) (.refl strandsDiagram)
      (StrandCancel.front (P := P) (k := k) h hs).hom
      (StrandCancel.ofNeighbours h hs).equiv.hom (StrandCancel.frontWeight h c d) (fun _ => 0) :=
  (StrandCancel.agreement h hs c d hd).1

/-- Inverse RII insertion `SweepAgreement` for two cancelling neighbouring external crossings. -/
theorem strandCancel_insertion_agreement {a b : C} (h : a ≠ b) (hs : s b = !s a)
    (c d : Bool) (hd : d = !c) :
    SweepAgreement (.refl strandsDiagram) (stackMatch s (strandChangeBack h) (strandChange h))
      (StrandCancel.front (P := P) (k := k) h hs).inv
      (StrandCancel.ofNeighbours h hs).equiv.inv (fun _ => 0) (StrandCancel.frontWeight h c d) :=
  (StrandCancel.agreement h hs c d hd).2

/-- Round-trip composition of RII insertion and removal for neighbouring external crossings
agrees with weight `0` on `strandsDiagram`. -/
theorem strandCancel_roundtrip_agreement {a b : C} (h : a ≠ b) (hs : s b = !s a)
    (c d : Bool) (hd : d = !c) :
    SweepAgreement (.refl (strandsDiagram (P := P) (k := k) (C := C))) (.refl strandsDiagram)
      ((StrandCancel.front h hs).inv ≫ (StrandCancel.front h hs).hom)
      ((StrandCancel.ofNeighbours h hs).equiv.inv ≫
        (StrandCancel.ofNeighbours h hs).equiv.hom)
      (fun _ => 0) (fun _ => 0) :=
  (strandCancel_insertion_agreement h hs c d hd).comp
    (strandCancel_removal_agreement h hs c d hd)

/-- Placing external strand cancellation in any matched exterior `(K, K')` preserves both the
removal and insertion `SweepAgreement`s. -/
theorem strandCancel_agreement_placed {D : Type} {a b : C} (h : a ≠ b) (hs : s b = !s a)
    (c d : Bool) (hd : d = !c) {K K' : DiagramContext P k C D} (κ : K.Match K')
    (wExt : K.SpectatorState → SweepWeight) :
    SweepAgreement (κ.plug (stackMatch s (strandChangeBack h) (strandChange h)))
        (κ.plug (.refl strandsDiagram))
        (K.map (StrandCancel.front (P := P) (k := k) h hs).hom)
        (K'.map (StrandCancel.ofNeighbours h hs).equiv.hom)
        (SweepAgreement.placedWeight K _ wExt (StrandCancel.frontWeight h c d))
        (SweepAgreement.placedWeight K _ wExt (fun _ => 0)) ∧
      SweepAgreement (κ.plug (.refl strandsDiagram))
        (κ.plug (stackMatch s (strandChangeBack h) (strandChange h)))
        (K.map (StrandCancel.front (P := P) (k := k) h hs).inv)
        (K'.map (StrandCancel.ofNeighbours h hs).equiv.inv)
        (SweepAgreement.placedWeight K _ wExt (fun _ => 0))
        (SweepAgreement.placedWeight K _ wExt (StrandCancel.frontWeight h c d)) :=
  let ⟨hrem, hins⟩ := StrandCancel.agreement (P := P) (k := k) h hs c d hd
  ⟨hrem.place κ wExt, hins.place κ wExt⟩

end StrandCancelAlgebra

/-! #### 3.3 Closed top RII insertions and bridge to the RIII sweep (`ClosedR2`) -/

section ClosedR2Algebra

/-- `pairedWord` on the empty list is the identity on the base word. -/
theorem pairedWord_nil {n : ℕ} (w : List (SweepLetter (Fin (n + 2)))) :
    pairedWord [] w = w := rfl

/-- `pairedWord` on a cons list prepends `pairLetter i` to the accumulator. -/
theorem pairedWord_cons {n : ℕ} (i : Fin n) (l : List (Fin n))
    (w : List (SweepLetter (Fin (n + 2)))) :
    pairedWord (i :: l) w = pairedWord l (pairLetter i :: w) := rfl

/-- Length of `pairedWord l w` equals `l.length + w.length`. -/
theorem pairedWord_length {n : ℕ} (l : List (Fin n)) (w : List (SweepLetter (Fin (n + 2)))) :
    (pairedWord l w).length = l.length + w.length := by
  rw [pairedWord_eq, List.length_append, List.length_map, List.length_reverse]

/-- Length of `topWord β` equals `β.length + 1`. -/
theorem topWord_length {n : ℕ} (β : List (Fin n × Bool)) :
    (topWord β).length = β.length + 1 := by
  simp [topWord, braidBefore_length]

/-- Length of `wordAbove β` equals `n + 1 + β.length`. -/
theorem wordAbove_length {n : ℕ} (β : List (Fin n × Bool)) :
    (wordAbove β).length = n + 1 + β.length := by
  rw [← pairedWord_top β, pairedWord_length, List.length_finRange, topWord_length]
  omega

/-- Evaluation of `closingCrossingWeight` at the turnback resolution (`false`). -/
theorem closingCrossingWeight_false {n : ℕ} (i : Fin n) :
    closingCrossingWeight (P := P) (k := k) i false = 0 := by
  simp [closingCrossingWeight, turnback]

/-- Evaluation of `closingCrossingWeight` at the parallel resolution (`true`). -/
theorem closingCrossingWeight_true {n : ℕ} (i : Fin n) :
    closingCrossingWeight (P := P) (k := k) i true =
      (-1, 1, .ofMul (if i.val.bodd then -1 else 1)) := by
  simp [closingCrossingWeight, turnback]

/-- The front and back external degrees of `closingCrossingWeight` always sum to zero. -/
theorem closingCrossingWeight_balance {n : ℕ} (i : Fin n)
    (v : (strandCrossing (P := P) (k := k) (closingPosition_ne i) false).complex.X.ι) :
    (closingCrossingWeight (P := P) (k := k) i v).1 +
      (closingCrossingWeight (P := P) (k := k) i v).2.1 = 0 := by
  cases v <;> cases i.val.bodd <;> rfl

/-- `unitIso` yields a forward `SweepAgreement`. -/
theorem unitIso_agreement {n : ℕ} (o : Bool) {X X' : Diagram P k (Fin (n + 2))} (m : X.Match X')
    (g : X.complex.X.ι → SweepWeight) :
    SweepAgreement m (stackMatch (alternatingSides o) (.refl (.flat Vertical.strands)) m)
      (unitIso o m g).front.hom (unitIso o m g).back.hom
      g (stackWeight (alternatingSides o) (fun _ => 0) g) :=
  (unitIso o m g).agreement

/-- Round-trip composition of `unitIso` with its inverse is the identity on front and back. -/
theorem unitIso_roundtrip {n : ℕ} (o : Bool) {X X' : Diagram P k (Fin (n + 2))} (m : X.Match X')
    (g : X.complex.X.ι → SweepWeight) :
    ((unitIso o m g).trans (unitIso o m g).symm).front.hom = 𝟙 _ ∧
      ((unitIso o m g).trans (unitIso o m g).symm).back.hom = 𝟙 _ :=
  ⟨(unitIso o m g).front.hom_inv_id, (unitIso o m g).back.hom_inv_id⟩

/-- `insertFront` on the empty list is the identity chain map. -/
theorem insertFront_nil {n : ℕ} (o : Bool) (w : List (SweepLetter (Fin (n + 2)))) :
    insertFront (P := P) (k := k) o [] w = 𝟙 _ := rfl

/-- `insertBack` on the empty list is the identity chain map. -/
theorem insertBack_nil {n : ℕ} (o : Bool) (w : List (SweepLetter (Fin (n + 2)))) :
    insertBack (P := P) (k := k) o [] w = 𝟙 _ := rfl

/-- Helper transporting a `SweepAgreement` across an equality of target words via `eqToHom`. -/
theorem sweepAgreement_cast_closed_target {n : ℕ} (o : Bool)
    {X X' : Diagram P k Empty} {m : X.Match X'} {g : X.complex.X.ι → SweepWeight}
    {w₁ w₂ : List (SweepLetter (Fin (n + 2)))} (hw : w₁ = w₂)
    {φ : X.complex ⟶ (closedFront (P := P) (k := k) o w₁).complex}
    {ψ : X'.complex ⟶ (closedBack (P := P) (k := k) o w₁).complex}
    (h : SweepAgreement m (closedMatch o w₁) φ ψ g (closedWeight o w₁)) :
    SweepAgreement m (closedMatch o w₂)
      (φ ≫ eqToHom (congrArg (fun w => (closedFront (P := P) (k := k) o w).complex) hw))
      (ψ ≫ eqToHom (congrArg (fun w => (closedBack (P := P) (k := k) o w).complex) hw))
      g (closedWeight o w₂) := by
  subst hw
  simpa only [eqToHom_refl, Category.comp_id] using h

/-- **Cross-leaf front map (`ClosedR2` + `SweepMaps` + `ClosedSweep`)**:
All top RII insertions followed by all braid RIII moves, ending at `closedFront o (wordBelow β)`. -/
def topFrontThroughSweep {n : ℕ} (o : Bool) (β : List (Fin n × Bool)) :
    ((bareClosure (P := P) (k := k)).plug (frontWord (alternatingSides o) (topWord β))).complex ⟶
      (closedFront o (wordBelow β)).complex :=
  (topFront o β ≫
      eqToHom (congrArg (fun w => (closedFront (P := P) (k := k) o w).complex)
        (pairedWord_top β))) ≫
    frontSweep o β

/-- **Cross-leaf back map (`ClosedR2` + `SweepMaps` + `ClosedSweep`)**:
All top RII insertions followed by all braid RIII moves, ending at `closedBack o (wordBelow β)`. -/
def topBackThroughSweep {n : ℕ} (o : Bool) (β : List (Fin n × Bool)) :
    ((bareClosure (P := P) (k := k)).plug (backWord (alternatingSides o) (topWord β))).complex ⟶
      (closedBack o (wordBelow β)).complex :=
  (topBack o β ≫
      eqToHom (congrArg (fun w => (closedBack (P := P) (k := k) o w).complex)
        (pairedWord_top β))) ≫
    backSweep o β

/-- **Flagship Section 3 Cross-Leaf Bridge (`top_to_sweep_agreement`)**:
Unifies `MirrorExchange`, `StrandCancel`, `ClosedR2`, `SweepMaps`, and `ClosedSweep`: the
composite of all top RII insertions with all braid RIII sweep moves satisfies a single end-to-end
`SweepAgreement` from the bare closure of `topWord β` to `closedFront`/`closedBack` of
`wordBelow β`. -/
theorem top_to_sweep_agreement {n : ℕ} (o : Bool) (β : List (Fin n × Bool)) :
    SweepAgreement
      ((.close _ .hole : (bareClosure (P := P) (k := k)).Match bareClosure).plug
        (wordMatch (alternatingSides o) (topWord β)))
      (closedMatch o (wordBelow β))
      (topFrontThroughSweep o β) (topBackThroughSweep o β)
      (SweepAgreement.placedWeight bareClosure _ (fun _ => 0) (wordWeight _ (topWord β)))
      (closedWeight o (wordBelow β)) :=
  (sweepAgreement_cast_closed_target o (pairedWord_top β) (top_agreement o β)).comp
    (sweep_agreement o β)

/-! #### 3.4 Bundled Section 3 Package (`MirrorStrandClosedR2Package`) -/

/-- Bundled package uniting `MirrorExchange`, `StrandCancel`, and `ClosedR2` (with its handoff
into `ClosedSweep`) for an orientation `o`, closing index `i : Fin n`, and braid word `β`. -/
structure MirrorStrandClosedR2Package {n : ℕ} (o : Bool) (i : Fin n) (β : List (Fin n × Bool)) where
  /-- Explicit `StrandCancel` RII cancellation data for the `i`th closing/paired crossing pair. -/
  cancel : StrandCancel P k (alternatingSides o) (closingPosition_ne i)
  /-- Mirror witness for the `i`th closing/paired external crossing pair. -/
  cancel_mirror :
    IsMirror (stackMatch (alternatingSides o)
      (strandChangeBack (P := P) (k := k) (closingPosition_ne i))
      (strandChange (closingPosition_ne i)))
  /-- Bilateral `StrandCancel` removal and insertion agreement for the `i`th pair. -/
  pair_cancel_agree :
    SweepAgreement (stackMatch (alternatingSides o)
        (strandChangeBack (closingPosition_ne i)) (strandChange (closingPosition_ne i)))
      (.refl strandsDiagram)
      (StrandCancel.front (P := P) (k := k) (closingPosition_ne i) (closing_sides o i)).hom
      (closingCancel o i).equiv.hom
      (StrandCancel.frontWeight (closingPosition_ne i) i.val.bodd
        (n.bodd ^^ (closingPosition i).val.bodd))
      (fun _ => 0) ∧
    SweepAgreement (.refl strandsDiagram)
      (stackMatch (alternatingSides o)
        (strandChangeBack (closingPosition_ne i)) (strandChange (closingPosition_ne i)))
      (StrandCancel.front (P := P) (k := k) (closingPosition_ne i) (closing_sides o i)).inv
      (closingCancel o i).equiv.inv
      (fun _ => 0)
      (StrandCancel.frontWeight (closingPosition_ne i) i.val.bodd
        (n.bodd ^^ (closingPosition i).val.bodd))
  /-- Exact word identification `pairedWord (List.finRange n) (topWord β) = wordAbove β`. -/
  paired_top_eq : pairedWord (List.finRange n) (topWord β) = wordAbove β
  /-- Single-pair top RII insertion agreement. -/
  single_pair_insert :
    SweepAgreement (wordMatch (alternatingSides o) (topWord β))
      (stackMatch (alternatingSides o) (strandChangeBack (closingPosition_ne i))
        (wordMatch (alternatingSides o) (pairLetter i :: topWord β)))
      (pairInsertFront (P := P) (k := k) o i (topWord β)) (pairInsertBack o i (topWord β))
      (wordWeight (alternatingSides o) (topWord β))
      (stackWeight (alternatingSides o) (closingCrossingWeight i)
        (wordWeight (alternatingSides o) (pairLetter i :: topWord β)))
  /-- Full top RII insertion agreement (`ClosedR2.top_agreement`). -/
  top_insert_agree :
    SweepAgreement ((.close _ .hole : (bareClosure (P := P) (k := k)).Match bareClosure).plug
        (wordMatch (alternatingSides o) (topWord β)))
      (closedMatch o (pairedWord (List.finRange n) (topWord β)))
      (topFront (P := P) (k := k) o β) (topBack o β)
      (SweepAgreement.placedWeight bareClosure _ (fun _ => 0) (wordWeight _ (topWord β)))
      (closedWeight o (pairedWord (List.finRange n) (topWord β)))
  /-- End-to-end top RII + braid RIII sweep agreement (`top_to_sweep_agreement`). -/
  top_sweep_agree :
    SweepAgreement ((.close _ .hole : (bareClosure (P := P) (k := k)).Match bareClosure).plug
        (wordMatch (alternatingSides o) (topWord β)))
      (closedMatch o (wordBelow β))
      (topFrontThroughSweep o β) (topBackThroughSweep o β)
      (SweepAgreement.placedWeight bareClosure _ (fun _ => 0) (wordWeight _ (topWord β)))
      (closedWeight o (wordBelow β))

/-- Canonical constructor for `MirrorStrandClosedR2Package`. -/
def mirrorStrandClosedR2Package {n : ℕ} (o : Bool) (i : Fin n) (β : List (Fin n × Bool)) :
    MirrorStrandClosedR2Package (P := P) (k := k) o i β where
  cancel := closingCancel o i
  cancel_mirror := isMirror_cancelPair (alternatingSides o) (closingPosition_ne i)
  pair_cancel_agree := StrandCancel.agreement (closingPosition_ne i) (closing_sides o i)
    i.val.bodd (n.bodd ^^ (closingPosition i).val.bodd) (pairLetter_counted i)
  paired_top_eq := pairedWord_top β
  single_pair_insert := pairInsert_agreement o i (topWord β)
  top_insert_agree := top_agreement o β
  top_sweep_agree := top_to_sweep_agreement o β

end ClosedR2Algebra

end MirrorStrandAndClosedR2

/-!
### Section 4: External & Pivot Filtrations, Parallel Entry, Sweep Maps & Algebraic Sweep Package
-/

section FiltrationPivotParallelAndAlgebraic

/-! #### 4.1 External filtration and `FilteredComparison` algebra (`Filtration`) -/

section FiltrationAlgebra

variable {A : Type*} [Category A] [Preadditive A]
  {M N K L : Mat_ A} {dM : M.ι → ℤ} {dN : N.ι → ℤ} {dK : K.ι → ℤ} {dL : L.ι → ℤ}

/-- The identity matrix is filtered for any grade function. -/
theorem filtered_id (d : M.ι → ℤ) : Filtered d d (𝟙 M) := by
  intro i j h
  by_cases hij : i = j
  · subst hij; exact le_rfl
  · exact (h (Mat_.id_apply_of_ne M i j hij)).elim

/-- The zero matrix is filtered for arbitrary source and target grades. -/
theorem filtered_zero (d₁ : M.ι → ℤ) (d₂ : N.ι → ℤ) : Filtered d₁ d₂ (0 : M ⟶ N) := by
  intro _ _ h
  exact (h rfl).elim

/-- The sum of two filtered matrices is filtered. -/
theorem filtered_add {f g : M ⟶ N} (hf : Filtered dM dN f) (hg : Filtered dM dN g) :
    Filtered dM dN (f + g) := by
  intro i j h
  by_cases hfz : f i j = 0
  · apply hg i j
    intro hgz
    exact h (by change f i j + g i j = 0; rw [hfz, hgz, add_zero])
  · exact hf i j hfz

/-- The negation of a filtered matrix is filtered. -/
theorem filtered_neg {f : M ⟶ N} (hf : Filtered dM dN f) : Filtered dM dN (-f) := by
  intro i j h
  exact hf i j fun hz => h (by change -f i j = 0; rw [hz, neg_zero])

/-- The difference of two filtered matrices is filtered. -/
theorem filtered_sub {f g : M ⟶ N} (hf : Filtered dM dN f) (hg : Filtered dM dN g) :
    Filtered dM dN (f - g) := by
  rw [sub_eq_add_neg]
  exact filtered_add hf (filtered_neg hg)

/-- Scaling a filtered matrix by an integer preserves filtration. -/
theorem filtered_zsmul {f : M ⟶ N} (n : ℤ) (hf : Filtered dM dN f) : Filtered dM dN (n • f) := by
  intro i j h
  exact hf i j fun hz => h (by change n • f i j = 0; rw [hz, smul_zero])

/-- Three-fold composition of filtered matrices is filtered. -/
theorem filtered_comp_three {f : M ⟶ N} {g : N ⟶ K} {h : K ⟶ L}
    (hf : Filtered dM dN f) (hg : Filtered dN dK g) (hh : Filtered dK dL h) :
    Filtered dM dL ((f ≫ g) ≫ h) :=
  (hf.comp hg).comp hh

/-- Weakening source grades downward and target grades upward preserves filtration. -/
theorem filtered_mono {dM' : M.ι → ℤ} {dN' : N.ι → ℤ} {f : M ⟶ N}
    (hM : ∀ i, dM' i ≤ dM i) (hN : ∀ j, dN j ≤ dN' j) (hf : Filtered dM dN f) :
    Filtered dM' dN' f :=
  fun i j h => ((hM i).trans (hf i j h)).trans (hN j)

/-- Shifting both source and target grades by the same constant preserves filtration. -/
theorem filtered_shift (c : ℤ) {f : M ⟶ N} (hf : Filtered dM dN f) :
    Filtered (fun i => dM i + c) (fun j => dN j + c) f :=
  fun i j h => Int.add_le_add_right (hf i j h) c

/-- Strictly grade-decreasing entries of a filtered matrix vanish. -/
theorem filtered_eq_zero_of_lt {f : M ⟶ N} (hf : Filtered dM dN f) {i : M.ι} {j : N.ι}
    (hlt : dN j < dM i) : f i j = 0 :=
  Classical.byContradiction fun hn => (not_le_of_gt hlt) (hf i j hn)

/-- Entry of `gradePart` when source and target grades agree. -/
theorem gradePart_apply_eq (f : M ⟶ N) {i : M.ι} {j : N.ι} (h : dM i = dN j) :
    gradePart dM dN f i j = f i j := by
  simp [gradePart, h]

/-- Entry of `gradePart` when source and target grades differ. -/
theorem gradePart_apply_ne (f : M ⟶ N) {i : M.ι} {j : N.ι} (h : dM i ≠ dN j) :
    gradePart dM dN f i j = 0 := by
  simp [gradePart, h]

/-- `gradePart` of the identity matrix is the identity matrix. -/
theorem gradePart_id (d : M.ι → ℤ) : gradePart d d (𝟙 M) = 𝟙 M := by
  funext i j
  by_cases hij : i = j
  · subst hij; simp [gradePart]
  · simp [gradePart, Mat_.id_apply_of_ne M i j hij]

/-- `gradePart` of the zero matrix is zero. -/
theorem gradePart_zero (d₁ : M.ι → ℤ) (d₂ : N.ι → ℤ) :
    gradePart d₁ d₂ (0 : M ⟶ N) = 0 := by
  funext i j
  change (if d₁ i = d₂ j then (0 : M.X i ⟶ N.X j) else 0) = 0
  exact ite_self _

/-- `gradePart` is additive. -/
theorem gradePart_add (f g : M ⟶ N) :
    gradePart dM dN (f + g) = gradePart dM dN f + gradePart dM dN g := by
  funext i j
  by_cases h : dM i = dN j <;> simp [gradePart, h]

/-- `gradePart` commutes with negation. -/
theorem gradePart_neg_map (f : M ⟶ N) :
    gradePart dM dN (-f) = -gradePart dM dN f := by
  funext i j
  change (if dM i = dN j then -f i j else 0) = -(if dM i = dN j then f i j else 0)
  by_cases h : dM i = dN j <;> simp [h]

/-- `gradePart` commutes with `ℤ`-scalar multiplication. -/
theorem gradePart_zsmul (n : ℤ) (f : M ⟶ N) :
    gradePart dM dN (n • f) = n • gradePart dM dN f := by
  funext i j
  change (if dM i = dN j then n • f i j else 0) = n • (if dM i = dN j then f i j else 0)
  by_cases h : dM i = dN j <;> simp [h]

/-- `gradePart` is idempotent. -/
theorem gradePart_idem (f : M ⟶ N) :
    gradePart dM dN (gradePart dM dN f) = gradePart dM dN f := by
  funext i j
  by_cases h : dM i = dN j <;> simp [gradePart, h]

/-- The grade-preserving part of any matrix is automatically filtered. -/
theorem gradePart_filtered (f : M ⟶ N) : Filtered dM dN (gradePart dM dN f) := by
  intro i j h
  by_cases heq : dM i = dN j
  · exact heq.le
  · exact (h (gradePart_apply_ne f heq)).elim

/-- Translating both grade functions by the same constant leaves `gradePart` unchanged. -/
theorem gradePart_shift (c : ℤ) (f : M ⟶ N) :
    gradePart (fun i => dM i + c) (fun j => dN j + c) f = gradePart dM dN f := by
  funext i j
  simp only [gradePart, add_left_inj]

/-- Three-fold multiplicativity of `gradePart` on filtered matrices. -/
theorem gradePart_comp_three {f : M ⟶ N} {g : N ⟶ K} {h : K ⟶ L}
    (hf : Filtered dM dN f) (hg : Filtered dN dK g) (hh : Filtered dK dL h) :
    gradePart dM dL ((f ≫ g) ≫ h) =
      (gradePart dM dN f ≫ gradePart dN dK g) ≫ gradePart dK dL h := by
  rw [gradePart_comp (hf.comp hg) hh, gradePart_comp hf hg]

section FilteredComparisonOps

variable {pM mM : M.ι → ℤ} {pN mN : N.ι → ℤ} {pK mK : K.ι → ℤ} {pL mL : L.ι → ℤ}

/-- Identity `FilteredComparison`. -/
def filteredComparisonId (p m : M.ι → ℤ) : FilteredComparison p m p m where
  front := 𝟙 M
  back := 𝟙 M
  front_filtered := filtered_id p
  back_filtered := filtered_id m
  agree := (gradePart_id p).trans (gradePart_id m).symm

/-- Zero `FilteredComparison`. -/
def filteredComparisonZero (p₁ m₁ : M.ι → ℤ) (p₂ m₂ : N.ι → ℤ) :
    FilteredComparison p₁ m₁ p₂ m₂ where
  front := 0
  back := 0
  front_filtered := filtered_zero p₁ p₂
  back_filtered := filtered_zero m₁ m₂
  agree := (gradePart_zero p₁ p₂).trans (gradePart_zero m₁ m₂).symm

/-- Sum of two `FilteredComparison`s. -/
def filteredComparisonAdd (f g : FilteredComparison pM mM pN mN) :
    FilteredComparison pM mM pN mN where
  front := f.front + g.front
  back := f.back + g.back
  front_filtered := filtered_add f.front_filtered g.front_filtered
  back_filtered := filtered_add f.back_filtered g.back_filtered
  agree := by
    rw [gradePart_add, gradePart_add, f.agree, g.agree]

/-- Negation of a `FilteredComparison`. -/
def filteredComparisonNeg (f : FilteredComparison pM mM pN mN) :
    FilteredComparison pM mM pN mN where
  front := -f.front
  back := -f.back
  front_filtered := filtered_neg f.front_filtered
  back_filtered := filtered_neg f.back_filtered
  agree := by
    rw [gradePart_neg_map, gradePart_neg_map, f.agree]

/-- `ℤ`-scalar multiple of a `FilteredComparison`. -/
def filteredComparisonZsmul (n : ℤ) (f : FilteredComparison pM mM pN mN) :
    FilteredComparison pM mM pN mN where
  front := n • f.front
  back := n • f.back
  front_filtered := filtered_zsmul n f.front_filtered
  back_filtered := filtered_zsmul n f.back_filtered
  agree := by
    rw [gradePart_zsmul, gradePart_zsmul, f.agree]

/-- Symmetry of `FilteredComparison`: swapping front and back swaps their grades. -/
def filteredComparisonSymm (f : FilteredComparison pM mM pN mN) :
    FilteredComparison mM pM mN pN where
  front := f.back
  back := f.front
  front_filtered := f.back_filtered
  back_filtered := f.front_filtered
  agree := f.agree.symm

/-- Translating front grades by `c₁` and back grades by `c₂` preserves `FilteredComparison`. -/
def filteredComparisonShift (c₁ c₂ : ℤ) (f : FilteredComparison pM mM pN mN) :
    FilteredComparison (fun i => pM i + c₁) (fun i => mM i + c₂)
      (fun j => pN j + c₁) (fun j => mN j + c₂) where
  front := f.front
  back := f.back
  front_filtered := filtered_shift c₁ f.front_filtered
  back_filtered := filtered_shift c₂ f.back_filtered
  agree := by
    rw [gradePart_shift, gradePart_shift, f.agree]

/-- Associativity of `FilteredComparison.comp` on front and back matrices. -/
theorem filteredComparison_comp_assoc (f : FilteredComparison pM mM pN mN)
    (g : FilteredComparison pN mN pK mK) (h : FilteredComparison pK mK pL mL) :
    ((f.comp g).comp h).front = (f.comp (g.comp h)).front ∧
      ((f.comp g).comp h).back = (f.comp (g.comp h)).back :=
  ⟨Category.assoc _ _ _, Category.assoc _ _ _⟩

/-- Equal-grade endpoint entry equality for a composite `FilteredComparison`. -/
theorem filteredComparison_comp_entry_eq (f : FilteredComparison pM mM pN mN)
    (g : FilteredComparison pN mN pK mK) (i : M.ι) (k : K.ι)
    (hp : pM i = pK k) (hm : mM i = mK k) :
    (f.front ≫ g.front) i k = (f.back ≫ g.back) i k :=
  (f.comp g).entry_eq i k hp hm

end FilteredComparisonOps

end FiltrationAlgebra

/-! #### 4.2 Gaussian pivot cancellation and coordinate-iso filtrations (`PivotFiltration`) -/

section PivotFiltrationAlgebra

variable {A : Type*} [Category A] [Preadditive A]
  {K : Cx A} {s t : K.X.ι} {hst : s ≠ t}
  {ht : K.deg t = K.deg s + 1}
  {e : K.X.X s ≅ K.X.X t} {he : K.d s t = e.hom}

/-- For an equal-grade pivot on a filtered complex, the Gaussian projection followed by inclusion
is filtered. -/
theorem pivot_hom_inv_filtered (g : K.X.ι → ℤ) (hd : Filtered g g K.d) (hp : g s = g t) :
    Filtered g g
      ((K.entryPivot s t hst ht e he).homotopyEquiv.hom.f ≫
        (K.entryPivot s t hst ht e he).homotopyEquiv.inv.f) :=
  let ⟨hproj, hincl⟩ := pivotEquiv_filtered (hst := hst) (ht := ht) (e := e) (he := he) g hd hp
  hproj.comp hincl

/-- For an equal-grade pivot on a filtered complex, the Gaussian inclusion followed by projection
is filtered on the complement. -/
theorem pivot_inv_hom_filtered (g : K.X.ι → ℤ) (hd : Filtered g g K.d) (hp : g s = g t) :
    Filtered (fun i : (MatIndex.complement K.X s t).ι => g i.val)
      (fun i : (MatIndex.complement K.X s t).ι => g i.val)
      ((K.entryPivot s t hst ht e he).homotopyEquiv.inv.f ≫
        (K.entryPivot s t hst ht e he).homotopyEquiv.hom.f) :=
  let ⟨hproj, hincl⟩ := pivotEquiv_filtered (hst := hst) (ht := ht) (e := e) (he := he) g hd hp
  hincl.comp hproj

/-- `gradePart` distributes over the round-trip `hom ≫ inv` of an equal-grade Gaussian pivot. -/
theorem pivot_gradePart_hom_inv (g : K.X.ι → ℤ) (hd : Filtered g g K.d) (hp : g s = g t) :
    gradePart g g
        ((K.entryPivot s t hst ht e he).homotopyEquiv.hom.f ≫
          (K.entryPivot s t hst ht e he).homotopyEquiv.inv.f) =
      gradePart g (fun i : (MatIndex.complement K.X s t).ι => g i.val)
          (K.entryPivot s t hst ht e he).homotopyEquiv.hom.f ≫
        gradePart (fun i : (MatIndex.complement K.X s t).ι => g i.val) g
          (K.entryPivot s t hst ht e he).homotopyEquiv.inv.f :=
  let ⟨hproj, hincl⟩ := pivotEquiv_filtered (hst := hst) (ht := ht) (e := e) (he := he) g hd hp
  gradePart_comp hproj hincl

/-- `gradePart` distributes over the reverse round-trip `inv ≫ hom` of an equal-grade pivot. -/
theorem pivot_gradePart_inv_hom (g : K.X.ι → ℤ) (hd : Filtered g g K.d) (hp : g s = g t) :
    gradePart (fun i : (MatIndex.complement K.X s t).ι => g i.val)
        (fun i : (MatIndex.complement K.X s t).ι => g i.val)
        ((K.entryPivot s t hst ht e he).homotopyEquiv.inv.f ≫
          (K.entryPivot s t hst ht e he).homotopyEquiv.hom.f) =
      gradePart (fun i : (MatIndex.complement K.X s t).ι => g i.val) g
          (K.entryPivot s t hst ht e he).homotopyEquiv.inv.f ≫
        gradePart g (fun i : (MatIndex.complement K.X s t).ι => g i.val)
          (K.entryPivot s t hst ht e he).homotopyEquiv.hom.f :=
  let ⟨hproj, hincl⟩ := pivotEquiv_filtered (hst := hst) (ht := ht) (e := e) (he := he) g hd hp
  gradePart_comp hincl hproj

/-- A grade-preserving coordinate isomorphism is filtered in both directions. -/
theorem coordinateIso_filtered {M N : Mat_ A} (cEq : M.ι ≃ N.ι)
    (c : ∀ i, M.X i ≅ N.X (cEq i)) {g : M.ι → ℤ} {g' : N.ι → ℤ}
    (hg : ∀ i, g i = g' (cEq i)) :
    Filtered g g' (MatIndex.coordinateHom cEq c) ∧
      Filtered g' g (MatIndex.coordinateInv cEq c) :=
  ⟨coordinateHom_filtered cEq c fun i => (hg i).le,
   coordinateInv_filtered cEq c fun i => (hg i).symm.le⟩

/-- Composing an equal-grade Gaussian pivot projection with a grade-preserving coordinate change
remains filtered. -/
theorem pivot_with_coordinate_filtered (g : K.X.ι → ℤ) (hd : Filtered g g K.d) (hp : g s = g t)
    {N : Mat_ A} (cEq : (MatIndex.complement K.X s t).ι ≃ N.ι)
    (c : ∀ i, (MatIndex.complement K.X s t).X i ≅ N.X (cEq i))
    {g' : N.ι → ℤ} (hg : ∀ i, g i.val ≤ g' (cEq i)) :
    Filtered g g'
      ((K.entryPivot s t hst ht e he).homotopyEquiv.hom.f ≫ MatIndex.coordinateHom cEq c) :=
  (pivotEquiv_filtered (hst := hst) (ht := ht) (e := e) (he := he) g hd hp).1.comp
    (coordinateHom_filtered cEq c hg)

end PivotFiltrationAlgebra

/-! #### 4.3 Parallel-resolution normalization and filtered RIII sweep maps (`ParallelEntry`,
`SweepMaps`) -/

section ParallelEntryAndSweepMaps

variable {R : Type} [CommRing R] {P : Pigments R} {k : Type} [CommRing k] [Algebra k R]
  [Invertible (2 : R)]

/-- The parallel resolution always sits in homological degree `0`. -/
theorem parallelIndex_deg_zero (w p q r : Bool) :
    (signedWord (P := P) (k := k) w p q r).complex.deg (parallelIndex w p q r) = 0 :=
  parallelIndex_deg w p q r

/-- Definitional evaluation of `uprightMap` at `(true, true)`. -/
theorem uprightMap_tt : uprightMap (P := P) (k := k) true true = positiveInv := rfl

/-- Definitional evaluation of `uprightMap` at `(false, false)`. -/
theorem uprightMap_ff : uprightMap (P := P) (k := k) false false = negativeSweepInv := rfl

/-- Definitional evaluation of `uprightMap` at `(true, false)`. -/
theorem uprightMap_tf :
    uprightMap (P := P) (k := k) true false =
      mixedSweepRepresentative true (sweepEquiv true false).inv := rfl

/-- Definitional evaluation of `uprightMap` at `(false, true)`. -/
theorem uprightMap_ft :
    uprightMap (P := P) (k := k) false true =
      mixedSweepRepresentative false (sweepEquiv false true).inv := rfl

/-- **Cross-leaf bridge (`ParallelEntry` + `SweepMaps`)**:
Every filtered `uprightMap s r` is normalized to the exact identity matrix at the parallel
resolution. -/
theorem uprightMap_parallel_eq_id (s r : Bool) :
    sweepResolutionEntry s r (uprightMap (P := P) (k := k) s r)
        ((false, false), false) ((false, false), false) =
      (𝟙 (R3Input.orientedObject (P := P) (k := k)) : _ ⟶ _).val :=
  parallel_of_homotopic_inv
    (ReidemeisterEvent.r3SignedForward_normalization r s s (.inr rfl))
    (uprightMap_homotopic s r)

/-- Front and back components of `uprightMaps r`. -/
theorem uprightMaps_components (r : Bool) :
    (uprightMaps (P := P) (k := k) r).front = uprightMap true r ∧
      (uprightMaps (P := P) (k := k) r).back = uprightMap false r :=
  ⟨rfl, rfl⟩

/-- Front and back components of `turnedMaps r`. -/
theorem turnedMaps_components (r : Bool) :
    (turnedMaps (P := P) (k := k) r).front = turnedMap true r ∧
      (turnedMaps (P := P) (k := k) r).back = turnedMap false r :=
  ⟨rfl, rfl⟩

/-- **Cross-leaf bridge (`ParallelEntry` + `SweepMaps`)**:
When `algebraMap k R` is injective, `turnedMap s r` and `uprightMap s r` are mutual homotopy
inverses. -/
theorem upright_turned_homotopic_inv (hinj : Function.Injective (algebraMap k R)) (s r : Bool) :
    Cx.Homotopic (turnedMap (P := P) (k := k) s r ≫ uprightMap s r) (𝟙 _) ∧
      Cx.Homotopic (uprightMap (P := P) (k := k) s r ≫ turnedMap s r) (𝟙 _) := by
  have ht := turnedMap_homotopic (P := P) (k := k) hinj s r
  have hu := uprightMap_homotopic (P := P) (k := k) s r
  refine ⟨?_, ?_⟩
  · exact ((ht.comp_left (uprightMap s r)).trans
      (hu.comp_right (sweepEquiv s r).hom)).trans (sweepEquiv s r).hom_inv
  · exact ((hu.comp_left (turnedMap s r)).trans
      (ht.comp_right (sweepEquiv s r).inv)).trans (sweepEquiv s r).inv_hom

/-- Explicit filtered, parallel-normalized RIII homotopy equivalence built from `turnedMap s r`
and `uprightMap s r` when `algebraMap k R` is injective. -/
def filteredSweepR3Equiv (hinj : Function.Injective (algebraMap k R)) (s r : Bool) :
    Cx.HEquiv (signedWord (P := P) (k := k) true r s s).complex
      (signedWord false s s r).complex where
  hom := turnedMap s r
  inv := uprightMap s r
  hom_inv := (upright_turned_homotopic_inv hinj s r).1
  inv_hom := (upright_turned_homotopic_inv hinj s r).2

/-- Both directions of `filteredSweepR3Equiv` are filtered and normalized to the identity at the
parallel resolution. -/
theorem filteredSweepR3Equiv_properties (hinj : Function.Injective (algebraMap k R)) (s r : Bool) :
    Filtered (sweepExternalDegree true r s s ∘ (signedIndex true r s s).symm)
        (sweepExternalDegree false s s r ∘ (signedIndex false s s r).symm)
        (filteredSweepR3Equiv (P := P) (k := k) hinj s r).hom.f ∧
      Filtered (sweepExternalDegree false s s r ∘ (signedIndex false s s r).symm)
        (sweepExternalDegree true r s s ∘ (signedIndex true r s s).symm)
        (filteredSweepR3Equiv (P := P) (k := k) hinj s r).inv.f ∧
      reverseEntry s r (filteredSweepR3Equiv (P := P) (k := k) hinj s r).hom
          ((false, false), false) ((false, false), false) =
        (𝟙 (R3Input.orientedObject (P := P) (k := k)) : _ ⟶ _).val ∧
      sweepResolutionEntry s r (filteredSweepR3Equiv (P := P) (k := k) hinj s r).inv
          ((false, false), false) ((false, false), false) =
        (𝟙 (R3Input.orientedObject (P := P) (k := k)) : _ ⟶ _).val :=
  ⟨turnedMap_filtered s r, uprightMap_filtered s r, turnedMap_parallel s r,
   uprightMap_parallel_eq_id s r⟩

/-- `braidSweep` delivers a full `SweepAgreement` carrying `β` across `externalRow n c`. -/
theorem braidSweep_agreement {n : ℕ} (o c : Bool) (β : List (Fin n × Bool)) :
    SweepAgreement (wordMatch (P := P) (k := k) (alternatingSides o)
        (externalRow n c ++ braidBefore β))
      (wordMatch (alternatingSides o) (braidAfter β ++ externalRow n c))
      (braidSweep o c β).front (braidSweep o c β).back
      (wordWeight (alternatingSides o) (externalRow n c ++ braidBefore β))
      (wordWeight (alternatingSides o) (braidAfter β ++ externalRow n c)) :=
  (braidSweep (P := P) (k := k) o c β).agree

/-- Equal-degree entrywise signed agreement for `braidSweep o c β`. -/
theorem braidSweep_equal_grade_entry {n : ℕ} (o c : Bool) (β : List (Fin n × Bool))
    (i : (frontWord (P := P) (k := k) (alternatingSides o)
        (externalRow n c ++ braidBefore β)).complex.X.ι)
    (j : (frontWord (P := P) (k := k) (alternatingSides o)
        (braidAfter β ++ externalRow n c)).complex.X.ι)
    (hf : (wordWeight (alternatingSides o) (externalRow n c ++ braidBefore β) i).1 =
      (wordWeight (alternatingSides o) (braidAfter β ++ externalRow n c) j).1)
    (hb : (wordWeight (alternatingSides o) (externalRow n c ++ braidBefore β) i).2.1 =
      (wordWeight (alternatingSides o) (braidAfter β ++ externalRow n c) j).2.1) :
    (FoamCat.forgetDegree.mapMat_.map (braidSweep o c β).front.f :
        webs (frontWord (alternatingSides o) (externalRow n c ++ braidBefore β)) ⟶
          webs (frontWord (alternatingSides o) (braidAfter β ++ externalRow n c))) i j =
      ((wordWeight (alternatingSides o) (externalRow n c ++ braidBefore β) i).sign *
          (wordWeight (alternatingSides o) (braidAfter β ++ externalRow n c) j).sign) •
        ((wordMatch (alternatingSides o) (externalRow n c ++ braidBefore β)).pullback
          (wordMatch (alternatingSides o) (braidAfter β ++ externalRow n c))
          (braidSweep o c β).back.f i j) := by
  have h := congrFun (congrFun (braidSweep_agreement o c β).agree i) j
  simpa only [gradePart, hf, hb, ite_true] using h

end ParallelEntryAndSweepMaps

/-! #### 4.4 Signed almost-braid comparison and GM.4 collar-turn handoff (`AlgebraicSweep`) -/

section AlgebraicSweepHandoff

variable {R : Type} [CommRing R] {P : Pigments R} {k : Type} [CommRing k] [Algebra k R]
  [Invertible (2 : R)]
  {Event : {C : Type} → Diagram P k C → Diagram P k C → Type*}

/-- Direct supported-matrix sandwich equality extracted from a `SignedAlmostBraidComparison`. -/
theorem signedAlmostBraid_sandwich_eq {S : TransferPair Event}
    {eventMap : ∀ {C : Type} {D E : Diagram P k C}, Event D E → (D.complex ⟶ E.complex)}
    (H : SignedAlmostBraidComparison S eventMap) :
    (H.entrance ≫ H.middle.front) ≫ H.exit =
      (signedEntrance H.entrance H.sourceHalf ≫ H.middle.back) ≫
        signedExit H.exit H.targetHalf :=
  signed_sweep_sandwich_eq H.middle H.entrance H.exit H.sourceHalf H.targetHalf
    H.entrance_zero H.exit_zero H.preserves_half

/-- Equal-grade middle entry agreement extracted from a `SignedAlmostBraidComparison`. -/
theorem signedAlmostBraid_middle_entry_eq {S : TransferPair Event}
    {eventMap : ∀ {C : Type} {D E : Diagram P k C}, Event D E → (D.complex ⟶ E.complex)}
    (H : SignedAlmostBraidComparison S eventMap) (i : H.source.ι) (j : H.target.ι)
    (hp : H.frontSourceGrade i = H.frontTargetGrade j)
    (hm : H.backSourceGrade i = H.backTargetGrade j) :
    H.middle.front i j = H.middle.back i j :=
  H.middle.entry_eq i j hp hm

/-- The front evaluation composed with the reversed back evaluation is homotopic to `𝟙`. -/
theorem signedAlmostBraid_front_reverse_homotopic {S : TransferPair Event}
    {eventMap : ∀ {C : Type} {D E : Diagram P k C}, Event D E → (D.complex ⟶ E.complex)}
    (H : SignedAlmostBraidComparison S eventMap) :
    Cx.Homotopic (S.front.map eventMap ≫ S.undoBack.map eventMap) (𝟙 S.right.complex) :=
  H.identityLaw

/-- **Cross-leaf bridge (`BoundaryDots` + `AlgebraicSweep`)**:
For any `SignedAlmostBraidComparison`, the front and back movie evaluations transport every
marked boundary decoration identically up to chain homotopy. -/
theorem signedAlmostBraid_boundaryDecoration_homotopic {S : TransferPair Event}
    {eventMap : ∀ {C : Type} {D E : Diagram P k C}, Event D E → (D.complex ⟶ E.complex)}
    (H : SignedAlmostBraidComparison S eventMap) (a b : k)
    (x y : BoundaryMark Empty) :
    Cx.Homotopic
      (S.front.map eventMap ≫ boundaryDecorationCx a b x y S.left.complex)
      (boundaryDecorationCx a b x y S.right.complex ≫
        (shiftCx 2).map (S.back.map eventMap)) :=
  boundaryDecorationCx_homotopic a b x y H.front_back_homotopic

/-- **Cross-leaf bridge (`AlgebraicSweep` + `CollarTurn`)**:
An inserted meridional collar turn inside any composite movie `before.then (turn.then after)` can
be discarded up to chain homotopy once realized by a signed almost-braid sweep. -/
theorem leftoverCollarTurn_between_readings
    (eventMap : ∀ {C : Type} {D E : Diagram P k C}, Event D E → (D.complex ⟶ E.complex))
    {D E F : Diagram P k Empty}
    (before : Movie Event D E) (turn : Movie Event E E) (after : Movie Event E F)
    (sweep almostBraid : TransferPair Event)
    (endpoint : Cx.HEquiv E.complex sweep.right.complex)
    (realizes_sweep : Cx.Homotopic (turn.map eventMap)
      (endpoint.hom ≫ sweep.loop.map eventMap ≫ endpoint.inv))
    (H : SignedAlmostBraidComparison almostBraid eventMap)
    (braidEndpoint : Cx.HEquiv sweep.right.complex almostBraid.right.complex)
    (realizes_conjugacy : Cx.Homotopic (sweep.loop.map eventMap)
      (braidEndpoint.hom ≫ almostBraid.loop.map eventMap ≫ braidEndpoint.inv)) :
    Cx.Homotopic ((before.then (turn.then after)).map eventMap)
      ((before.then after).map eventMap) :=
  ExoticS4.Movie.collarTurn_between_readings eventMap before turn after
    (ExoticS4.Movie.leftoverCollarTurn_eval_eq_id eventMap turn sweep almostBraid endpoint
      realizes_sweep H braidEndpoint realizes_conjugacy)

/-- **Cross-leaf bridge (`BoundaryDots` + `AlgebraicSweep` + `CollarTurn`)**:
A realized leftover collar turn acts trivially on any marked boundary decoration up to homotopy. -/
theorem leftoverCollarTurn_boundaryDecoration_homotopic
    (eventMap : ∀ {C : Type} {D E : Diagram P k C}, Event D E → (D.complex ⟶ E.complex))
    {D : Diagram P k Empty} (turn : Movie Event D D)
    (sweep almostBraid : TransferPair Event)
    (endpoint : Cx.HEquiv D.complex sweep.right.complex)
    (realizes_sweep : Cx.Homotopic (turn.map eventMap)
      (endpoint.hom ≫ sweep.loop.map eventMap ≫ endpoint.inv))
    (H : SignedAlmostBraidComparison almostBraid eventMap)
    (braidEndpoint : Cx.HEquiv sweep.right.complex almostBraid.right.complex)
    (realizes_conjugacy : Cx.Homotopic (sweep.loop.map eventMap)
      (braidEndpoint.hom ≫ almostBraid.loop.map eventMap ≫ braidEndpoint.inv))
    (a b : k) (x y : BoundaryMark Empty) :
    Cx.Homotopic
      (turn.map eventMap ≫ boundaryDecorationCx a b x y D.complex)
      (boundaryDecorationCx a b x y D.complex) := by
  have hid := ExoticS4.Movie.leftoverCollarTurn_eval_eq_id eventMap turn sweep almostBraid
    endpoint realizes_sweep H braidEndpoint realizes_conjugacy
  simpa only [Category.id_comp] using hid.comp_left (boundaryDecorationCx a b x y D.complex)

/-! #### 4.5 Bundled Section 4 Package (`FiltrationSweepAlgebraicPackage`) -/

/-- Bundled package uniting `Filtration`, `PivotFiltration`, `ParallelEntry`, `SweepMaps`, and
`AlgebraicSweep` for a pivot complex, RIII sign pair `(sR3, rR3)`, braid word `β`, and a realized
collar turn. -/
structure FiltrationSweepAlgebraicPackage
    {A : Type*} [Category A] [Preadditive A]
    (K : Cx A) (s t : K.X.ι) (hst : s ≠ t) (ht : K.deg t = K.deg s + 1)
    (ePivot : K.X.X s ≅ K.X.X t) (hePivot : K.d s t = ePivot.hom) (gPivot : K.X.ι → ℤ)
    (sR3 rR3 : Bool) {n : ℕ} (o c : Bool) (β : List (Fin n × Bool))
    (eventMap : ∀ {C : Type} {D E : Diagram P k C}, Event D E → (D.complex ⟶ E.complex))
    {D : Diagram P k Empty} (turn : Movie Event D D)
    (sweep almostBraid : TransferPair Event) where
  /-- Filtered projection, inclusion, and Schur differential for the equal-grade pivot. -/
  pivot_filtered :
    Filtered gPivot (fun i : (MatIndex.complement K.X s t).ι => gPivot i.val)
        (K.entryPivot s t hst ht ePivot hePivot).homotopyEquiv.hom.f ∧
      Filtered (fun i : (MatIndex.complement K.X s t).ι => gPivot i.val) gPivot
        (K.entryPivot s t hst ht ePivot hePivot).homotopyEquiv.inv.f ∧
      Filtered (fun i : (MatIndex.complement K.X s t).ι => gPivot i.val)
        (fun j : (MatIndex.complement K.X s t).ι => gPivot j.val)
        (K.entryPivot s t hst ht ePivot hePivot).complex.d
  /-- Filtered and parallel-normalized upright/turned RIII maps. -/
  r3_filtered_parallel :
    Filtered (sweepExternalDegree false sR3 sR3 rR3 ∘ (signedIndex false sR3 sR3 rR3).symm)
        (sweepExternalDegree true rR3 sR3 sR3 ∘ (signedIndex true rR3 sR3 sR3).symm)
        (uprightMap (P := P) (k := k) sR3 rR3).f ∧
      Filtered (sweepExternalDegree true rR3 sR3 sR3 ∘ (signedIndex true rR3 sR3 sR3).symm)
        (sweepExternalDegree false sR3 sR3 rR3 ∘ (signedIndex false sR3 sR3 rR3).symm)
        (turnedMap (P := P) (k := k) sR3 rR3).f ∧
      sweepResolutionEntry sR3 rR3 (uprightMap (P := P) (k := k) sR3 rR3)
          ((false, false), false) ((false, false), false) =
        (𝟙 (R3Input.orientedObject (P := P) (k := k)) : _ ⟶ _).val ∧
      reverseEntry sR3 rR3 (turnedMap (P := P) (k := k) sR3 rR3)
          ((false, false), false) ((false, false), false) =
        (𝟙 (R3Input.orientedObject (P := P) (k := k)) : _ ⟶ _).val
  /-- Full filtered homotopy equivalence between `121` and `212`. -/
  r3Equiv :
    Cx.HEquiv (signedWord (P := P) (k := k) true rR3 sR3 sR3).complex
      (signedWord false sR3 sR3 rR3).complex
  /-- Full braid-word RIII sweep agreement. -/
  braid_sweep_agree :
    SweepAgreement (wordMatch (P := P) (k := k) (alternatingSides o)
        (externalRow n c ++ braidBefore β))
      (wordMatch (alternatingSides o) (braidAfter β ++ externalRow n c))
      (braidSweep o c β).front (braidSweep o c β).back
      (wordWeight (alternatingSides o) (externalRow n c ++ braidBefore β))
      (wordWeight (alternatingSides o) (braidAfter β ++ externalRow n c))
  /-- Almost-braid identity law (`MWW Theorem 3.3 / Corollary 3.4`). -/
  almostBraid_identity : almostBraid.IdentityLaw eventMap
  /-- Conjugated sweep identity law (`MWW Proposition 3.2`). -/
  sweep_identity : sweep.IdentityLaw eventMap
  /-- Leftover GM.4 collar-turn identity law. -/
  collar_turn_id : Cx.Homotopic (turn.map eventMap) (𝟙 D.complex)

/-- Canonical constructor for `FiltrationSweepAlgebraicPackage`. -/
def filtrationSweepAlgebraicPackage
    {A : Type*} [Category A] [Preadditive A]
    (K : Cx A) (s t : K.X.ι) (hst : s ≠ t) (ht : K.deg t = K.deg s + 1)
    (ePivot : K.X.X s ≅ K.X.X t) (hePivot : K.d s t = ePivot.hom)
    (gPivot : K.X.ι → ℤ) (hdPivot : Filtered gPivot gPivot K.d) (hpPivot : gPivot s = gPivot t)
    (hinj : Function.Injective (algebraMap k R))
    (sR3 rR3 : Bool) {n : ℕ} (o c : Bool) (β : List (Fin n × Bool))
    (eventMap : ∀ {C : Type} {D E : Diagram P k C}, Event D E → (D.complex ⟶ E.complex))
    {D : Diagram P k Empty} (turn : Movie Event D D)
    (sweep almostBraid : TransferPair Event)
    (endpoint : Cx.HEquiv D.complex sweep.right.complex)
    (realizes_sweep : Cx.Homotopic (turn.map eventMap)
      (endpoint.hom ≫ sweep.loop.map eventMap ≫ endpoint.inv))
    (H : SignedAlmostBraidComparison almostBraid eventMap)
    (braidEndpoint : Cx.HEquiv sweep.right.complex almostBraid.right.complex)
    (realizes_conjugacy : Cx.Homotopic (sweep.loop.map eventMap)
      (braidEndpoint.hom ≫ almostBraid.loop.map eventMap ≫ braidEndpoint.inv)) :
    FiltrationSweepAlgebraicPackage (P := P) (k := k) K s t hst ht ePivot hePivot gPivot
      sR3 rR3 o c β eventMap turn sweep almostBraid where
  pivot_filtered :=
    let ⟨hproj, hincl⟩ := pivotEquiv_filtered (hst := hst) (ht := ht) (e := ePivot) (he := hePivot)
      gPivot hdPivot hpPivot
    ⟨hproj, hincl, pivotDifferential_filtered gPivot hdPivot hpPivot⟩
  r3_filtered_parallel :=
    ⟨uprightMap_filtered sR3 rR3, turnedMap_filtered sR3 rR3,
     uprightMap_parallel_eq_id sR3 rR3, turnedMap_parallel sR3 rR3⟩
  r3Equiv := filteredSweepR3Equiv hinj sR3 rR3
  braid_sweep_agree := braidSweep_agreement o c β
  almostBraid_identity := H.identityLaw
  sweep_identity := algebraic_sweepAround sweep almostBraid eventMap H braidEndpoint
    realizes_conjugacy
  collar_turn_id := ExoticS4.Movie.leftoverCollarTurn_eval_eq_id eventMap turn sweep almostBraid
    endpoint realizes_sweep H braidEndpoint realizes_conjugacy

end AlgebraicSweepHandoff

end FiltrationPivotParallelAndAlgebraic

/-!
### Section 5: Master Sweep-Around Filtration, Dot-Dictionary & Signed Algebraic Assembly
-/

section MasterAssembly

variable {R : Type} [CommRing R] {P : Pigments R} {k : Type} [CommRing k] [Algebra k R]
  [Invertible (2 : R)]

/-- **Master Bridge Theorem 1 (`wordBeside_r1Dot_closedR2_bridge`)**:
Unifies all ten leaves from Sections 1–3 (`WordBeside`, `LastStrand`, `BottomWords`,
`DotDictionary`, `BoundaryDots`, `R1Dots`, `R1Shift`, `MirrorExchange`, `StrandCancel`,
`ClosedR2`), delivering simultaneously:
1. Lift splittings of `braidBefore β` beside `lastStrand n` and `braidAfter β` beside
   `firstSplit (n + 1)`, plus recursive `externalRow_succ` and `closingLetters_succ`,
2. Both independent R1 tests for `(dual, ordinary)`, exact R1 inclusion/projection factorizations
   through `r1DotComparison`, placed `negativeInclusion_sameEntries`, and `boundaryDecorationCx`
   commutation across `dotComparison`,
3. Mirror-exchange bilateral `StrandCancel` agreement and the end-to-end top-RII-to-RIII-sweep
   `SweepAgreement` (`top_to_sweep_agreement`). -/
theorem wordBeside_r1Dot_closedR2_bridge {C E D : Type} [Fintype E] [DecidableEq E]
    (W : Web C E) (a : E) (u v : k) (xMark yMark : BoundaryMark Unit)
    {K K' : DiagramContext P k Unit D} (κ : K.Match K')
    {n : ℕ} (o c p : Bool) (i : Fin n) (xLetter : SweepLetter (Fin (n + 2)))
    (β : List (Fin n × Bool)) :
    (braidBefore β = (braidLetters β).map (SweepLetter.lift (lastStrand n)) ∧
      braidAfter β = (braidLetters β).map (SweepLetter.lift (firstSplit (n + 1))) ∧
      externalRow (n + 1) c =
        externalCrossing c 0 ::
          (externalRow n (!c)).map (SweepLetter.lift (firstSplit (n + 2))) ∧
      closingLetters p (n + 1) =
        (closingLetters p n).map (SweepLetter.lift (firstSplit (n + 2))) ++
          [⟨0, Fin.succ 0, by simp, .internal p⟩]) ∧
    (W.birthMat P ⬝ (W.r1DotDecoration P .dual .ordinary a ⬝
        W.addCircle.saddleMat P (some a) none) = 0 ∧
      W.birthMat P ⬝ (W.r1DotDecoration P .dual .ordinary a ⬝ W.deathMat P) = W.proj ∧
      positiveCurlInclusion (P := P) (k := k) ≫ r1DotComparison =
        (shiftCx 2).map negativeCurlInclusion ∧
      SameEntries (κ.plug strandShift) (κ.plug curlShift)
        (K.map ((positiveCurlInclusion :
            (positiveStrand (P := P) (k := k)).complex ⟶ positiveCurl.complex) ≫
          dotComparison)).f
        (K'.map (X := negativeStrand) (Y := negativeCurl)
          (negativeCurlInclusion :
            (negativeStrand (P := P) (k := k)).complex ⟶ negativeCurl.complex)).f ∧
      dotComparison (P := P) (k := k) ≫
          boundaryDecorationCx u v xMark yMark negativeCurlTwo.complex =
        boundaryDecorationCx u v xMark yMark positiveCurl.complex ≫
          (shiftCx 2).map dotComparison) ∧
    (IsMirror (stackMatch (alternatingSides o)
        (strandChangeBack (P := P) (k := k) (closingPosition_ne i))
        (strandChange (closingPosition_ne i))) ∧
      SweepAgreement ((.close _ .hole : (bareClosure (P := P) (k := k)).Match bareClosure).plug
          (wordMatch (alternatingSides o) (topWord β)))
        (closedMatch o (wordBelow β))
        (topFrontThroughSweep o β) (topBackThroughSweep o β)
        (SweepAgreement.placedWeight bareClosure _ (fun _ => 0) (wordWeight _ (topWord β)))
        (closedWeight o (wordBelow β))) := by
  let P₁ := wordBesideBottomPackage (P := P) (k := k) o c p xLetter β
  let P₂ := r1DotShiftBoundaryPackage (P := P) (k := k) W a u v xMark yMark κ
  let P₃ := mirrorStrandClosedR2Package (P := P) (k := k) o i β
  exact ⟨⟨P₁.braid_lifts.1, P₁.braid_lifts.2, P₁.bottom_splittings.1, P₁.bottom_splittings.2⟩,
    ⟨P₂.dual_ordinary_tests.1, P₂.dual_ordinary_tests.2, P₂.r1_factorizations.1,
      P₂.placed_same_entries, P₂.boundary_dot_comm⟩,
    ⟨P₃.cancel_mirror, P₃.top_sweep_agree⟩⟩

/-- **Master Bridge Theorem 2 (`filtration_sweepMaps_algebraic_bridge`)**:
Unifies all five filtration, parallel-entry, sweep-map, and algebraic-sweep leaves (`Filtration`,
`PivotFiltration`, `ParallelEntry`, `SweepMaps`, `AlgebraicSweep`) together with `BoundaryDots`
and `ClosedR2`, delivering simultaneously:
1. Equal-grade Gaussian pivot projection/inclusion/Schur-differential filtrations,
2. Filtered & parallel-normalized upright/turned RIII maps forming a mutual homotopy equivalence,
3. Full `braidSweep` `SweepAgreement`,
4. Strict `front = back.hom` equality, almost-braid and conjugated sweep `IdentityLaw`s,
   leftover GM.4 collar-turn identity law, and boundary-decoration triviality on the collar turn. -/
theorem filtration_sweepMaps_algebraic_bridge
    {A : Type*} [Category A] [Preadditive A]
    (K : Cx A) (s t : K.X.ι) (hst : s ≠ t) (ht : K.deg t = K.deg s + 1)
    (ePivot : K.X.X s ≅ K.X.X t) (hePivot : K.d s t = ePivot.hom)
    (gPivot : K.X.ι → ℤ) (hdPivot : Filtered gPivot gPivot K.d) (hpPivot : gPivot s = gPivot t)
    (hinj : Function.Injective (algebraMap k R))
    (sR3 rR3 : Bool) {n : ℕ} (o c : Bool) (β : List (Fin n × Bool))
    {Event : {C : Type} → Diagram P k C → Diagram P k C → Type*}
    (eventMap : ∀ {C : Type} {D E : Diagram P k C}, Event D E → (D.complex ⟶ E.complex))
    {D : Diagram P k Empty} (turn : Movie Event D D)
    (sweep almostBraid : TransferPair Event)
    (endpoint : Cx.HEquiv D.complex sweep.right.complex)
    (realizes_sweep : Cx.Homotopic (turn.map eventMap)
      (endpoint.hom ≫ sweep.loop.map eventMap ≫ endpoint.inv))
    (H : SignedAlmostBraidComparison almostBraid eventMap)
    (braidEndpoint : Cx.HEquiv sweep.right.complex almostBraid.right.complex)
    (realizes_conjugacy : Cx.Homotopic (sweep.loop.map eventMap)
      (braidEndpoint.hom ≫ almostBraid.loop.map eventMap ≫ braidEndpoint.inv))
    (u v : k) (xMark yMark : BoundaryMark Empty) :
    (Filtered gPivot (fun i : (MatIndex.complement K.X s t).ι => gPivot i.val)
        (K.entryPivot s t hst ht ePivot hePivot).homotopyEquiv.hom.f ∧
      Filtered (fun i : (MatIndex.complement K.X s t).ι => gPivot i.val)
        (fun j : (MatIndex.complement K.X s t).ι => gPivot j.val)
        (K.entryPivot s t hst ht ePivot hePivot).complex.d) ∧
    (Filtered (sweepExternalDegree false sR3 sR3 rR3 ∘ (signedIndex false sR3 sR3 rR3).symm)
        (sweepExternalDegree true rR3 sR3 sR3 ∘ (signedIndex true rR3 sR3 sR3).symm)
        (uprightMap (P := P) (k := k) sR3 rR3).f ∧
      sweepResolutionEntry sR3 rR3 (uprightMap (P := P) (k := k) sR3 rR3)
          ((false, false), false) ((false, false), false) =
        (𝟙 (R3Input.orientedObject (P := P) (k := k)) : _ ⟶ _).val ∧
      Cx.Homotopic (turnedMap (P := P) (k := k) sR3 rR3 ≫ uprightMap sR3 rR3) (𝟙 _)) ∧
    SweepAgreement (wordMatch (P := P) (k := k) (alternatingSides o)
        (externalRow n c ++ braidBefore β))
      (wordMatch (alternatingSides o) (braidAfter β ++ externalRow n c))
      (braidSweep o c β).front (braidSweep o c β).back
      (wordWeight (alternatingSides o) (externalRow n c ++ braidBefore β))
      (wordWeight (alternatingSides o) (braidAfter β ++ externalRow n c)) ∧
    (H.front = H.back.hom ∧
      almostBraid.IdentityLaw eventMap ∧
      sweep.IdentityLaw eventMap ∧
      Cx.Homotopic (turn.map eventMap) (𝟙 D.complex) ∧
      Cx.Homotopic (turn.map eventMap ≫ boundaryDecorationCx u v xMark yMark D.complex)
        (boundaryDecorationCx u v xMark yMark D.complex)) := by
  let P₄ := filtrationSweepAlgebraicPackage (P := P) (k := k) K s t hst ht ePivot hePivot
    gPivot hdPivot hpPivot hinj sR3 rR3 o c β eventMap turn sweep almostBraid endpoint
    realizes_sweep H braidEndpoint realizes_conjugacy
  exact ⟨⟨P₄.pivot_filtered.1, P₄.pivot_filtered.2.2⟩,
    ⟨P₄.r3_filtered_parallel.1, P₄.r3_filtered_parallel.2.2.1, P₄.r3Equiv.hom_inv⟩,
    P₄.braid_sweep_agree,
    ⟨H.front_eq_back, P₄.almostBraid_identity, P₄.sweep_identity, P₄.collar_turn_id,
      leftoverCollarTurn_boundaryDecoration_homotopic eventMap turn sweep almostBraid endpoint
        realizes_sweep H braidEndpoint realizes_conjugacy u v xMark yMark⟩⟩

/-- **Top-Level Master Certificate (`SweepAroundFiltrationDotSignCertificate`)**:
Assembles all four section packages spanning all fifteen `SweepAround` word-splitting, dual R1
dot-dictionary, boundary-dot, framed R1 shift, mirror-exchange strand-cancellation, closed top
RII, external/pivot filtration, parallel-resolution normalization, filtered sweep-map, and signed
algebraic sweep leaf modules into a single typed record. -/
structure SweepAroundFiltrationDotSignCertificate
    {C E D₁ : Type} [Fintype E] [DecidableEq E]
    (W : Web C E) (a : E) (u v : k) (xMark yMark : BoundaryMark Unit)
    {Kctx Kctx' : DiagramContext P k Unit D₁} (κ : Kctx.Match Kctx')
    {n : ℕ} (o c p : Bool) (i : Fin n) (xLetter : SweepLetter (Fin (n + 2)))
    (β : List (Fin n × Bool))
    {A : Type*} [Category A] [Preadditive A]
    (K : Cx A) (s t : K.X.ι) (hst : s ≠ t) (ht : K.deg t = K.deg s + 1)
    (ePivot : K.X.X s ≅ K.X.X t) (hePivot : K.d s t = ePivot.hom) (gPivot : K.X.ι → ℤ)
    (sR3 rR3 : Bool)
    {Event : {C : Type} → Diagram P k C → Diagram P k C → Type*}
    (eventMap : ∀ {C : Type} {D E : Diagram P k C}, Event D E → (D.complex ⟶ E.complex))
    {D₂ : Diagram P k Empty} (turn : Movie Event D₂ D₂)
    (sweep almostBraid : TransferPair Event) where
  /-- Pillar 1: `WordBeside`, `LastStrand`, `BottomWords`. -/
  wordBesideBottom : WordBesideBottomPackage (P := P) (k := k) o c p xLetter β
  /-- Pillar 2: `DotDictionary`, `BoundaryDots`, `R1Dots`, `R1Shift`. -/
  r1DotShiftBoundary : R1DotShiftBoundaryPackage (P := P) (k := k) W a u v xMark yMark κ
  /-- Pillar 3: `MirrorExchange`, `StrandCancel`, `ClosedR2`. -/
  mirrorStrandClosedR2 : MirrorStrandClosedR2Package (P := P) (k := k) o i β
  /-- Pillar 4: `Filtration`, `PivotFiltration`, `ParallelEntry`, `SweepMaps`, `AlgebraicSweep`. -/
  filtrationSweepAlgebraic :
    FiltrationSweepAlgebraicPackage (P := P) (k := k) K s t hst ht ePivot hePivot gPivot
      sR3 rR3 o c β eventMap turn sweep almostBraid

/-- Canonical constructor for `SweepAroundFiltrationDotSignCertificate`. -/
def sweepAroundFiltrationDotSignCertificate
    {C E D₁ : Type} [Fintype E] [DecidableEq E]
    (W : Web C E) (a : E) (u v : k) (xMark yMark : BoundaryMark Unit)
    {Kctx Kctx' : DiagramContext P k Unit D₁} (κ : Kctx.Match Kctx')
    {n : ℕ} (o c p : Bool) (i : Fin n) (xLetter : SweepLetter (Fin (n + 2)))
    (β : List (Fin n × Bool))
    {A : Type*} [Category A] [Preadditive A]
    (K : Cx A) (s t : K.X.ι) (hst : s ≠ t) (ht : K.deg t = K.deg s + 1)
    (ePivot : K.X.X s ≅ K.X.X t) (hePivot : K.d s t = ePivot.hom)
    (gPivot : K.X.ι → ℤ) (hdPivot : Filtered gPivot gPivot K.d) (hpPivot : gPivot s = gPivot t)
    (hinj : Function.Injective (algebraMap k R))
    (sR3 rR3 : Bool)
    {Event : {C : Type} → Diagram P k C → Diagram P k C → Type*}
    (eventMap : ∀ {C : Type} {D E : Diagram P k C}, Event D E → (D.complex ⟶ E.complex))
    {D₂ : Diagram P k Empty} (turn : Movie Event D₂ D₂)
    (sweep almostBraid : TransferPair Event)
    (endpoint : Cx.HEquiv D₂.complex sweep.right.complex)
    (realizes_sweep : Cx.Homotopic (turn.map eventMap)
      (endpoint.hom ≫ sweep.loop.map eventMap ≫ endpoint.inv))
    (H : SignedAlmostBraidComparison almostBraid eventMap)
    (braidEndpoint : Cx.HEquiv sweep.right.complex almostBraid.right.complex)
    (realizes_conjugacy : Cx.Homotopic (sweep.loop.map eventMap)
      (braidEndpoint.hom ≫ almostBraid.loop.map eventMap ≫ braidEndpoint.inv)) :
    SweepAroundFiltrationDotSignCertificate (P := P) (k := k) W a u v xMark yMark κ
      o c p i xLetter β K s t hst ht ePivot hePivot gPivot sR3 rR3
      eventMap turn sweep almostBraid where
  wordBesideBottom := wordBesideBottomPackage o c p xLetter β
  r1DotShiftBoundary := r1DotShiftBoundaryPackage W a u v xMark yMark κ
  mirrorStrandClosedR2 := mirrorStrandClosedR2Package o i β
  filtrationSweepAlgebraic := filtrationSweepAlgebraicPackage K s t hst ht ePivot hePivot
    gPivot hdPivot hpPivot hinj sR3 rR3 o c β eventMap turn sweep almostBraid endpoint
    realizes_sweep H braidEndpoint realizes_conjugacy

/-- **Flagship Master Theorem (`sweepAroundFiltrationDotSign_full_assembly`)**:
Every `SweepAroundFiltrationDotSignCertificate` simultaneously delivers the complete end-to-end
pure-Lib sweep-around suite across all fifteen leaf modules:
1. Braid-before / braid-after lift splittings and recursive bottom-word splittings,
2. Unique dual/ordinary R1 dot tests, framed R1 inclusion/projection factorizations, context-placed
   matched entry equality, and natural boundary-dot transport,
3. Mirror-exchange strand cancellation, top RII insertion agreement, and end-to-end
   top-RII-through-braid-RIII sweep agreement,
4. Equal-grade Gaussian pivot filtrations, filtered & parallel-normalized RIII maps,
   `braidSweep` `SweepAgreement`, and the signed algebraic sweep + GM.4 collar-turn identity law. -/
theorem sweepAroundFiltrationDotSign_full_assembly
    {C E D₁ : Type} [Fintype E] [DecidableEq E]
    {W : Web C E} {a : E} {u v : k} {xMark yMark : BoundaryMark Unit}
    {Kctx Kctx' : DiagramContext P k Unit D₁} {κ : Kctx.Match Kctx'}
    {n : ℕ} {o c p : Bool} {i : Fin n} {xLetter : SweepLetter (Fin (n + 2))}
    {β : List (Fin n × Bool)}
    {A : Type*} [Category A] [Preadditive A]
    {K : Cx A} {s t : K.X.ι} {hst : s ≠ t} {ht : K.deg t = K.deg s + 1}
    {ePivot : K.X.X s ≅ K.X.X t} {hePivot : K.d s t = ePivot.hom} {gPivot : K.X.ι → ℤ}
    {sR3 rR3 : Bool}
    {Event : {C : Type} → Diagram P k C → Diagram P k C → Type*}
    {eventMap : ∀ {C : Type} {D E : Diagram P k C}, Event D E → (D.complex ⟶ E.complex)}
    {D₂ : Diagram P k Empty} {turn : Movie Event D₂ D₂}
    {sweep almostBraid : TransferPair Event}
    (cert : SweepAroundFiltrationDotSignCertificate (P := P) (k := k) W a u v xMark yMark κ
      o c p i xLetter β K s t hst ht ePivot hePivot gPivot sR3 rR3
      eventMap turn sweep almostBraid) :
    (braidBefore β = (braidLetters β).map (SweepLetter.lift (lastStrand n)) ∧
      braidAfter β = (braidLetters β).map (SweepLetter.lift (firstSplit (n + 1))) ∧
      externalRow (n + 1) c =
        externalCrossing c 0 ::
          (externalRow n (!c)).map (SweepLetter.lift (firstSplit (n + 2)))) ∧
    (W.birthMat P ⬝ (W.r1DotDecoration P .dual .ordinary a ⬝
        W.addCircle.saddleMat P (some a) none) = 0 ∧
      W.birthMat P ⬝ (W.r1DotDecoration P .dual .ordinary a ⬝ W.deathMat P) = W.proj ∧
      positiveCurlInclusion (P := P) (k := k) ≫ r1DotComparison =
        (shiftCx 2).map negativeCurlInclusion ∧
      dotComparison (P := P) (k := k) ≫
          boundaryDecorationCx u v xMark yMark negativeCurlTwo.complex =
        boundaryDecorationCx u v xMark yMark positiveCurl.complex ≫
          (shiftCx 2).map dotComparison) ∧
    (IsMirror (stackMatch (alternatingSides o)
        (strandChangeBack (P := P) (k := k) (closingPosition_ne i))
        (strandChange (closingPosition_ne i))) ∧
      SweepAgreement ((.close _ .hole : (bareClosure (P := P) (k := k)).Match bareClosure).plug
          (wordMatch (alternatingSides o) (topWord β)))
        (closedMatch o (wordBelow β))
        (topFrontThroughSweep o β) (topBackThroughSweep o β)
        (SweepAgreement.placedWeight bareClosure _ (fun _ => 0) (wordWeight _ (topWord β)))
        (closedWeight o (wordBelow β))) ∧
    (Filtered gPivot (fun j : (MatIndex.complement K.X s t).ι => gPivot j.val)
        (K.entryPivot s t hst ht ePivot hePivot).homotopyEquiv.hom.f ∧
      Filtered (sweepExternalDegree false sR3 sR3 rR3 ∘ (signedIndex false sR3 sR3 rR3).symm)
        (sweepExternalDegree true rR3 sR3 sR3 ∘ (signedIndex true rR3 sR3 sR3).symm)
        (uprightMap (P := P) (k := k) sR3 rR3).f ∧
      sweepResolutionEntry sR3 rR3 (uprightMap (P := P) (k := k) sR3 rR3)
          ((false, false), false) ((false, false), false) =
        (𝟙 (R3Input.orientedObject (P := P) (k := k)) : _ ⟶ _).val ∧
      SweepAgreement (wordMatch (P := P) (k := k) (alternatingSides o)
          (externalRow n c ++ braidBefore β))
        (wordMatch (alternatingSides o) (braidAfter β ++ externalRow n c))
        (braidSweep o c β).front (braidSweep o c β).back
        (wordWeight (alternatingSides o) (externalRow n c ++ braidBefore β))
        (wordWeight (alternatingSides o) (braidAfter β ++ externalRow n c)) ∧
      almostBraid.IdentityLaw eventMap ∧
      sweep.IdentityLaw eventMap ∧
      Cx.Homotopic (turn.map eventMap) (𝟙 D₂.complex)) :=
  ⟨⟨cert.wordBesideBottom.braid_lifts.1, cert.wordBesideBottom.braid_lifts.2,
    cert.wordBesideBottom.bottom_splittings.1⟩,
   ⟨cert.r1DotShiftBoundary.dual_ordinary_tests.1,
    cert.r1DotShiftBoundary.dual_ordinary_tests.2,
    cert.r1DotShiftBoundary.r1_factorizations.1,
    cert.r1DotShiftBoundary.boundary_dot_comm⟩,
   ⟨cert.mirrorStrandClosedR2.cancel_mirror,
    cert.mirrorStrandClosedR2.top_sweep_agree⟩,
   ⟨cert.filtrationSweepAlgebraic.pivot_filtered.1,
    cert.filtrationSweepAlgebraic.r3_filtered_parallel.1,
    cert.filtrationSweepAlgebraic.r3_filtered_parallel.2.2.1,
    cert.filtrationSweepAlgebraic.braid_sweep_agree,
    cert.filtrationSweepAlgebraic.almostBraid_identity,
    cert.filtrationSweepAlgebraic.sweep_identity,
    cert.filtrationSweepAlgebraic.collar_turn_id⟩⟩

end MasterAssembly

end ExoticS4.Gl2.Tangle.SweepAround.SweepAroundFiltrationDotSignAssembly
