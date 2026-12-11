/-
Unified sweep-around row, turn, and signed-agreement assembly (Paper F §4; MWW §3.5–3.6,
(3.1), Lemmas 3.11–3.12, Proposition 3.13, Corollary 3.14).
-/
module

public import ExoticS4.Lib.Gl2.Tangle.SweepAround.ThreeCrossings
public import ExoticS4.Lib.Gl2.Tangle.SweepAround.WordMatch
public import ExoticS4.Lib.Gl2.Tangle.SweepAround.SiteMove
public import ExoticS4.Lib.Gl2.Tangle.SweepAround.SiteState
public import ExoticS4.Lib.Gl2.Tangle.SweepAround.AlternatingState
public import ExoticS4.Lib.Gl2.Tangle.SweepAround.StateConjugation
public import ExoticS4.Lib.Gl2.Tangle.SweepAround.LabelScale
public import ExoticS4.Lib.Gl2.Tangle.SweepAround.SiteComparison
public import ExoticS4.Lib.Gl2.Tangle.SweepAround.PlacedSign
public import ExoticS4.Lib.Gl2.Tangle.SweepAround.RowComparison
public import ExoticS4.Lib.Gl2.Tangle.SweepAround.SignedAgreement
public import ExoticS4.Lib.Gl2.Tangle.SweepAround.ReverseMove
public import ExoticS4.Lib.Gl2.Tangle.SweepAround.ReverseSign
public import ExoticS4.Lib.Gl2.Tangle.SweepAround.TurnThree
public import ExoticS4.Lib.Gl2.Tangle.SweepAround.TurnedRow

/-!
# Sweep-Around Row, Turn & Signed-Agreement Assembly

Pure-library assembly unifying all fifteen sweep-around three-crossing site-move, alternating-state,
label-scaling, row-comparison, signed-agreement, reverse-move, and 180°-turned-row leaf modules
(`Paper F §4`, Morrison–Walker–Wedrich §3.5–3.6, (3.1), Lemmas 3.11–3.12, Proposition 3.13,
Corollary 3.14):

1. **Three-Crossing Word Matching, Site Moves & Resolution-State Preservation Package**
   (`ThreeCrossings`, `WordMatch`, `SiteMove`, `SiteState`):
   - Involutivity and parity preservation of `crossingChange`, complete algebraic closure of
     `KeepsArcs` under reflexivity, crossing-changes, `tensor`, `reglue`, `close`, `besideMatch`,
     `stackMatch`, `threeMatch`, and matched-exterior `plug`, together with extensionality
     (`keepsArcs_ext`) and exact evaluation of `sourceMatch` and `targetMatch` on
     `sweepResolutionIndex`.
   - Bilateral `SameEntries` and `Preserves` laws for `besideStackThree`, `stacksIso`,
     `placedStack`, `sourceIso`, `targetIso`, and their inverses; additive and naturality
     identities for `frontMove` and `backMove`; and full preadditive/categorical calculus for
     `Preserves` (`ThreeCrossingSiteStatePackage`).

2. **Alternating States, Palindromic Combinatorics, State Conjugation & Label Scaling Package**
   (`AlternatingState`, `StateConjugation`, `LabelScale`):
   - Exact bounds, complementation, leftmost-crossing invariance, and palindromic characterization
     of `turnbackAt`, `alternatingCount`, `firstHalf`, and `Palindromic`.
   - Equivalence-relation and composition algebra for `IsR3Move` (`refl`, `symm`, `trans`, total
     turnback invariance, second-crossing sign formula, and multi-move phase multiplication).
   - Full linear/involutive/multi-step composition calculus for `alternatingSign` and `labelScale`,
     direct identification `alternatingSign_eq_labelScale`, functoriality of
     `FilteredComparison.ofPreserves`, label-preserving iso equivalences for `Filtered` and
     `gradePart`, and multi-step palindromic sandwich cancellation
     (`AlternatingStateLabelScalePackage`).

3. **Site Comparison, Placed Signs, Row Comparison & Signed Agreement Package**
   (`SiteComparison`, `PlacedSign`, `RowComparison`, `SignedAgreement`):
   - Faithfulness equivalences `preserves_forget_iff` and `filtered_forget_iff`, functoriality of
     `FilteredComparison.conj`, and explicit `pairExternal` / `addDegree` / exterior-vanishing
     criteria for placed front and back maps.
   - Complete unit-sign algebra for `moveSign`, equal-grade turnback characterizations for both
     front and back crossing signs, `rowSourceState`/`rowTargetState` evaluation and `IsR3Move`
     witnesses, and exact `rowComparison` front/back formulas.
   - Full categorical and preadditive calculus for `SignedAgreement` (`id`, `ofSameEntries`,
     `symm_sign`, `zero`, `neg`, `add`, `zsmul`, factorized `comp`, matched-exterior `placed`,
     conversion to `FilteredComparison`, and row-level packaging) (`SiteRowSignedAgreementPackage`).

4. **Reverse Moves, Mirror-Transpose Duality, 180°-Turned Stacks & Turned Row Comparisons Package**
   (`ReverseMove`, `ReverseSign`, `TurnThree`, `TurnedRow`):
   - Involutivity of `mirror_first`, `mirror_second`, and `mirror_signedWord`, linearity and
     contravariance of `transpose`, exact mutual-inverse involution between `wordTranspose` and
     `reverseTranspose` (`wordTranspose_reverseTranspose`, `reverseTranspose_wordTranspose`),
     two-way filtration equivalences, and forward↔reverse RIII duality.
   - Complete unit-sign algebra for `reverseSign` and its exact equal-grade identification with
     both `sweepExternalPhase` and `moveSign`, bijectivity of `leftLabels`/`rightLabels`, and
     symmetric `reverse_sign`.
   - Bilateral `SameEntries` and `Preserves` laws for `turn`, `turnThree`, `turnedStack`,
     `turnedSourceIso`, `turnedTargetIso`, and their inverses; linearity and pullback formula for
     `turnedMove`; `turnedSourceState`/`turnedTargetState` `IsR3Move` witnesses; and exact
     `turnedRowComparison` front/back formulas (`ReverseTurnedRowPackage`).

5. **Master Sweep-Around Row, Turn & Sign Coherence Assembly**:
   - `siteMove_alternating_rowComparison_bridge`, `reverseMove_turnThree_turnedRow_bridge`,
     `upright_turned_row_chain_bridge`, `SweepAroundRowTurnSignCertificate`, and
     `sweepAroundRowTurnSign_full_assembly` unifying all fifteen leaf modules into a single
     end-to-end row-turn-sign coherence interface.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ExoticS4.Lib.Gl2.Tangle.SweepAround.SweepAroundRowTurnSignAssembly

open CategoryTheory Equiv
open ExoticS4.Gl2
open ExoticS4.Gl2.Tangle
open ExoticS4.Gl2.Tangle.SweepAround
open ExoticS4.Gl2.Tangle.Diagram
open ExoticS4.Gl2.Tangle.Vertical
open ExoticS4.Gl2.Tangle.MovieTool
open ExoticS4.Gl2.Tangle.ReidemeisterThree
open ExoticS4.Gl2.Tangle.Movie.MM6
open ExoticS4.Gl2.Tangle.Movie.MM10

/-!
### Section 1: Three-Crossing Word Matching, Site Moves & Resolution-State Preservation
-/

section ThreeCrossingsSiteState

/-! #### 1.1 Crossing-change matches, `KeepsArcs`, and three-stack coherence (`ThreeCrossings`,
`WordMatch`) -/

section CrossingMatchAlgebra

variable {R : Type} [CommRing R] {P : Pigments R} {k : Type} [CommRing k] [Algebra k R]
  [Invertible (2 : R)]

/-- The resolution bijection of `crossingChange w p` is heterogeneously equal to `Equiv.boolNot`. -/
theorem crossingChange_index_heq (w p : Bool) :
    HEq (crossingChange (P := P) (k := k) w p).index Equiv.boolNot := by
  cases w <;> cases p <;> rfl

/-- Applying `crossingChange` twice on resolution indices is heterogeneously the identity. -/
theorem crossingChange_index_involutive (w p : Bool)
    (i : (braidCrossing (P := P) (k := k) w p).complex.X.ι) :
    HEq ((crossingChange (P := P) (k := k) w (!p)).index
      ((crossingChange (P := P) (k := k) w p).index i)) i := by
  cases w <;> cases p <;> cases i <;> rfl

/-- The arc bijection of `crossingChange w p` acts as `Equiv.cast` on every smoothing. -/
theorem crossingChange_web_arc_cast (w p : Bool)
    (i : (braidCrossing (P := P) (k := k) w p).complex.X.ι) :
    ∃ h : ((braidCrossing (P := P) (k := k) w p).complex.X.X i).E =
        ((braidCrossing (P := P) (k := k) w (!p)).complex.X.X
          ((crossingChange w p).index i)).E,
      ((crossingChange (P := P) (k := k) w p).web i).arc = Equiv.cast h := by
  cases w <;> cases p <;> cases i <;> exact ⟨rfl, rfl⟩

/-- `crossingChange w p` keeps arc labels. -/
theorem keepsArcs_crossingChange_pub (w p : Bool) :
    KeepsArcs (crossingChange (P := P) (k := k) w p) := by
  cases w <;> cases p <;> intro i <;> cases i <;> exact ⟨rfl, rfl⟩

/-- The identity match keeps arc labels. -/
theorem keepsArcs_refl_pub {C : Type} (X : Diagram P k C) :
    KeepsArcs (Diagram.Match.refl X) :=
  fun _ => ⟨rfl, rfl⟩

/-- `KeepsArcs` is preserved by tensor products of matched diagrams. -/
theorem keepsArcs_tensor {C D : Type} {X X' : Diagram P k C} {Y Y' : Diagram P k D}
    {m : X.Match X'} {l : Y.Match Y'} (hm : KeepsArcs m) (hl : KeepsArcs l) :
    KeepsArcs (m.tensor l) := fun i => by
  obtain ⟨h₁, e₁⟩ := hm i.1
  obtain ⟨h₂, e₂⟩ := hl i.2
  exact ⟨congrArg₂ Sum h₁ h₂, (congrArg₂ Equiv.sumCongr e₁ e₂).trans (sumCongr_cast h₁ h₂)⟩

/-- `KeepsArcs` is preserved by regluing matched diagrams. -/
theorem keepsArcs_reglue {C : Type} {X Y : Diagram P k C} {m : X.Match Y} (hm : KeepsArcs m)
    (θ : Perm C) : KeepsArcs (m.reglue θ) := hm

/-- `KeepsArcs` is preserved by closing matched diagrams along an embedding. -/
theorem keepsArcs_close {C D : Type} {X Y : Diagram P k C} {m : X.Match Y} (hm : KeepsArcs m)
    (f : D ↪ C) : KeepsArcs (m.close f) := hm

/-- `KeepsArcs` is preserved by `threeMatch`. -/
theorem keepsArcs_threeMatch {D D' E E' : Diagram P k (Fin 3)} {m : D.Match D'} {l : E.Match E'}
    (hm : KeepsArcs m) (hl : KeepsArcs l) : KeepsArcs (threeMatch m l) :=
  keepsArcs_close (keepsArcs_reglue (keepsArcs_tensor hm hl) _) _

/-- `KeepsArcs` is preserved by vertical stacking (`stackMatch`). -/
theorem keepsArcs_stackMatch {C : Type} (s : C → Bool) {D D' E E' : Diagram P k C}
    {m : D.Match D'} {l : E.Match E'} (hm : KeepsArcs m) (hl : KeepsArcs l) :
    KeepsArcs (stackMatch s m l) :=
  keepsArcs_close (keepsArcs_reglue (keepsArcs_tensor hm hl) _) _

/-- `KeepsArcs` is preserved by placing a matched diagram beside parallel strands. -/
theorem keepsArcs_besideMatch {C B S : Type} [Fintype S] [DecidableEq S] (e : C ≃ B ⊕ S)
    {A A' : Diagram P k B} {m : A.Match A'} (hm : KeepsArcs m) :
    KeepsArcs (besideMatch e m) :=
  keepsArcs_close (keepsArcs_tensor hm (keepsArcs_refl_pub strandsDiagram)) e.toEmbedding

/-- `KeepsArcs` is preserved by plugging into matched exteriors whose exterior diagrams keep
arc labels. -/
theorem keepsArcs_plug_of_refl {C : Type} {X Y : Diagram P k C} {m : X.Match Y}
    (hm : KeepsArcs m) : ∀ {D : Type} {H H' : DiagramContext P k C D} (h : H.Match H'),
    (∀ {E : Type} {A A' : Diagram P k E}, (mA : A.Match A') → KeepsArcs mA) →
    KeepsArcs (h.plug m)
  | _, _, _, .hole, _ => hm
  | _, _, _, .left h e, hAll => keepsArcs_tensor (keepsArcs_plug_of_refl hm h hAll) (hAll e)
  | _, _, _, .right e h, hAll => keepsArcs_tensor (hAll e) (keepsArcs_plug_of_refl hm h hAll)
  | _, _, _, .reglue θ h, hAll => keepsArcs_reglue (keepsArcs_plug_of_refl hm h hAll) θ
  | _, _, _, .close f h, hAll => keepsArcs_close (keepsArcs_plug_of_refl hm h hAll) f

/-- Plugging a `KeepsArcs` match into `siteContextMatch` preserves `KeepsArcs`. -/
theorem keepsArcs_siteContextMatch_plug {C S : Type} [Fintype S] [DecidableEq S]
    (e : C ≃ Fin 3 ⊕ S) {X Y : Diagram P k (Fin 3)} {m : X.Match Y} (hm : KeepsArcs m) :
    KeepsArcs ((siteContextMatch e).plug m) :=
  keepsArcs_close (keepsArcs_tensor hm (keepsArcs_refl_pub strandsDiagram)) e.toEmbedding

/-- Two matches with identical resolution bijections are equal if both keep arc labels. -/
theorem keepsArcs_ext {C : Type} {X Y : Diagram P k C} {m l : X.Match Y}
    (hm : KeepsArcs m) (hl : KeepsArcs l) (h : m.index = l.index) : m = l := by
  obtain ⟨f, u⟩ := m; obtain ⟨g, v⟩ := l; obtain rfl : f = g := h
  refine congrArg (Diagram.Match.mk f) (funext fun i => ?_)
  obtain ⟨_, e⟩ := hm i; obtain ⟨_, e'⟩ := hl i
  have a : (u i).arc = (v i).arc := e.trans e'.symm
  revert a; generalize u i = x; generalize v i = y; intro a; cases x; cases y; cases a; rfl

/-- `sourceMatch r` keeps arc labels. -/
theorem keepsArcs_sourceMatch (r : Bool) :
    KeepsArcs (sourceMatch (P := P) (k := k) r) :=
  keepsArcs_threeMatch
    (keepsArcs_threeMatch (keepsArcs_crossingChange_pub false true)
      (keepsArcs_crossingChange_pub true true))
    (keepsArcs_refl_pub _)

/-- `targetMatch r` keeps arc labels. -/
theorem keepsArcs_targetMatch (r : Bool) :
    KeepsArcs (targetMatch (P := P) (k := k) r) :=
  keepsArcs_threeMatch
    (keepsArcs_threeMatch (keepsArcs_refl_pub _)
      (keepsArcs_crossingChange_pub false true))
    (keepsArcs_crossingChange_pub true true)

/-- `siteSourceMatch e t r` keeps arc labels. -/
theorem keepsArcs_siteSourceMatch {C S : Type} [Fintype S] [DecidableEq S]
    (e : C ≃ Fin 3 ⊕ S) (t : S → Bool) (r : Bool) :
    KeepsArcs (siteSourceMatch (P := P) (k := k) e t r) :=
  keepsArcs_stackMatch _
    (keepsArcs_stackMatch _ (keepsArcs_besideMatch e (keepsArcs_crossingChange_pub false true))
      (keepsArcs_besideMatch e (keepsArcs_crossingChange_pub true true)))
    (keepsArcs_besideMatch e (keepsArcs_refl_pub _))

/-- `siteTargetMatch e t r` keeps arc labels. -/
theorem keepsArcs_siteTargetMatch {C S : Type} [Fintype S] [DecidableEq S]
    (e : C ≃ Fin 3 ⊕ S) (t : S → Bool) (r : Bool) :
    KeepsArcs (siteTargetMatch (P := P) (k := k) e t r) :=
  keepsArcs_stackMatch _
    (keepsArcs_stackMatch _ (keepsArcs_besideMatch e (keepsArcs_refl_pub _))
      (keepsArcs_besideMatch e (keepsArcs_crossingChange_pub false true)))
    (keepsArcs_besideMatch e (keepsArcs_crossingChange_pub true true))

/-- `threeMatch` preserves homological-degree parity. -/
theorem threeMatch_sameParity {D D' E E' : Diagram P k (Fin 3)} {m : D.Match D'} {l : E.Match E'}
    (hm : m.SameParity) (hl : l.SameParity) : (threeMatch m l).SameParity :=
  ((hm.tensor hl).reglue _).close _

/-- `besideMatch` preserves homological-degree parity. -/
theorem besideMatch_sameParity {C B S : Type} [Fintype S] [DecidableEq S] (e : C ≃ B ⊕ S)
    {A A' : Diagram P k B} {m : A.Match A'} (hm : m.SameParity) :
    (besideMatch e m).SameParity :=
  (hm.tensor (.refl _)).close e.toEmbedding

/-- `sourceMatch r` preserves homological-degree parity. -/
theorem sourceMatch_sameParity (r : Bool) :
    (sourceMatch (P := P) (k := k) r).SameParity :=
  threeMatch_sameParity
    (threeMatch_sameParity (crossingChange_sameParity false true)
      (crossingChange_sameParity true true))
    (.refl _)

/-- `targetMatch r` preserves homological-degree parity. -/
theorem targetMatch_sameParity (r : Bool) :
    (targetMatch (P := P) (k := k) r).SameParity :=
  threeMatch_sameParity
    (threeMatch_sameParity (.refl _) (crossingChange_sameParity false true))
    (crossingChange_sameParity true true)

/-- `siteSourceMatch e t r` preserves homological-degree parity. -/
theorem siteSourceMatch_sameParity {C S : Type} [Fintype S] [DecidableEq S]
    (e : C ≃ Fin 3 ⊕ S) (t : S → Bool) (r : Bool) :
    (siteSourceMatch (P := P) (k := k) e t r).SameParity :=
  ((besideMatch_sameParity e (crossingChange_sameParity false true)).stack _
    (besideMatch_sameParity e (crossingChange_sameParity true true))).stack _
    (besideMatch_sameParity e (.refl _))

/-- `siteTargetMatch e t r` preserves homological-degree parity. -/
theorem siteTargetMatch_sameParity {C S : Type} [Fintype S] [DecidableEq S]
    (e : C ≃ Fin 3 ⊕ S) (t : S → Bool) (r : Bool) :
    (siteTargetMatch (P := P) (k := k) e t r).SameParity :=
  ((besideMatch_sameParity e (.refl _)).stack _
    (besideMatch_sameParity e (crossingChange_sameParity false true))).stack _
    (besideMatch_sameParity e (crossingChange_sameParity true true))

/-- Explicit action of `sourceMatch r` on `sweepResolutionIndex`. -/
theorem sourceMatch_index_apply (r : Bool) (x : SweepResolution) :
    (sourceMatch (P := P) (k := k) r).index (sweepResolutionIndex false true true r x) =
      sweepResolutionIndex false false false r x := by
  rw [sourceMatch_index]
  exact congrArg (sweepResolutionEquiv false false false r)
    ((sweepResolutionEquiv false true true r).symm_apply_apply x)

/-- Explicit action of `targetMatch r` on `sweepResolutionIndex`. -/
theorem targetMatch_index_apply (r : Bool) (x : SweepResolution) :
    (targetMatch (P := P) (k := k) r).index (sweepResolutionIndex true r true true x) =
      sweepResolutionIndex true r false false x := by
  rw [targetMatch_index]
  exact congrArg (sweepResolutionEquiv true r false false)
    ((sweepResolutionEquiv true r true true).symm_apply_apply x)

/-- Inverse of `besideStackThree` has the same entries at matched resolutions. -/
theorem besideStackThree_inv_sameEntries {C B S : Type} [Fintype S] [DecidableEq S]
    (e : C ≃ B ⊕ S) (q : B → Bool) (t : S → Bool)
    {A₁ A₂ A₃ A₁' A₂' A₃' : Diagram P k B} (a₁ : A₁.Match A₁') (a₂ : A₂.Match A₂')
    (a₃ : A₃.Match A₃') (h₂ : a₂.SameParity) (h₃ : a₃.SameParity) :
    SameEntries (besideMatch e (stackMatch q (stackMatch q a₁ a₂) a₃))
      (stackMatch (Sum.elim q t ∘ e) (stackMatch (Sum.elim q t ∘ e) (besideMatch e a₁)
        (besideMatch e a₂)) (besideMatch e a₃))
      (besideStackThree e q t A₁ A₂ A₃).inv.f (besideStackThree e q t A₁' A₂' A₃').inv.f :=
  (besideStackThree_sameEntries e q t a₁ a₂ a₃ h₂ h₃).inv

/-- Round-trip composition of `besideStackThree` with its inverse has the same entries. -/
theorem besideStackThree_roundtrip_sameEntries {C B S : Type} [Fintype S] [DecidableEq S]
    (e : C ≃ B ⊕ S) (q : B → Bool) (t : S → Bool)
    {A₁ A₂ A₃ A₁' A₂' A₃' : Diagram P k B} (a₁ : A₁.Match A₁') (a₂ : A₂.Match A₂')
    (a₃ : A₃.Match A₃') (h₂ : a₂.SameParity) (h₃ : a₃.SameParity) :
    SameEntries
      (stackMatch (Sum.elim q t ∘ e) (stackMatch (Sum.elim q t ∘ e) (besideMatch e a₁)
        (besideMatch e a₂)) (besideMatch e a₃))
      (stackMatch (Sum.elim q t ∘ e) (stackMatch (Sum.elim q t ∘ e) (besideMatch e a₁)
        (besideMatch e a₂)) (besideMatch e a₃))
      ((besideStackThree e q t A₁ A₂ A₃).hom.f ≫ (besideStackThree e q t A₁ A₂ A₃).inv.f)
      ((besideStackThree e q t A₁' A₂' A₃').hom.f ≫
        (besideStackThree e q t A₁' A₂' A₃').inv.f) :=
  (besideStackThree_sameEntries e q t a₁ a₂ a₃ h₂ h₃).comp
    (besideStackThree_inv_sameEntries e q t a₁ a₂ a₃ h₂ h₃)

end CrossingMatchAlgebra

/-! #### 1.2 Site moves, placed stacks, and resolution-state preservation (`SiteMove`,
`SiteState`) -/

section SiteMoveAndPreserves

variable {A : Type*} [Category A] [Preadditive A]

section PreservesOps
variable {M N : Mat_ A} {T : Type*} {s : M.ι → T} {t : N.ι → T}

/-- The zero matrix preserves any pair of labelings. -/
theorem preserves_zero (s : M.ι → T) (t : N.ι → T) : Preserves s t (0 : M ⟶ N) :=
  fun _ _ h => (h rfl).elim

/-- Sum of two label-preserving matrices preserves the same labels. -/
theorem preserves_add {f g : M ⟶ N} (hf : Preserves s t f) (hg : Preserves s t g) :
    Preserves s t (f + g) := by
  intro i j h
  by_cases h' : f i j = 0
  · exact hg i j (by rwa [Mat_.add_apply, h', zero_add] at h)
  · exact hf i j h'

/-- Negation of a label-preserving matrix preserves the same labels. -/
theorem preserves_neg {f : M ⟶ N} (hf : Preserves s t f) : Preserves s t (-f) :=
  fun i j h => hf i j fun hz => h (by change -(f i j) = 0; rw [hz, neg_zero])

/-- Difference of two label-preserving matrices preserves the same labels. -/
theorem preserves_sub {f g : M ⟶ N} (hf : Preserves s t f) (hg : Preserves s t g) :
    Preserves s t (f - g) := by
  rw [sub_eq_add_neg]; exact preserves_add hf (preserves_neg hg)

/-- Integer scalar multiple of a label-preserving matrix preserves the same labels. -/
theorem preserves_zsmul {f : M ⟶ N} (c : ℤ) (hf : Preserves s t f) : Preserves s t (c • f) :=
  fun i j h => hf i j fun hz => h (by change c • f i j = 0; rw [hz, smul_zero])

/-- Reindexing along equal functions preserves `Preserves`. -/
theorem preserves_congr_labels {s' : M.ι → T} {t' : N.ι → T} {f : M ⟶ N}
    (hs : ∀ i, s i = s' i) (ht : ∀ j, t j = t' j) (hf : Preserves s t f) :
    Preserves s' t' f := fun i j hn => (hs i).symm.trans ((hf i j hn).trans (ht j))

end PreservesOps

/-- Triple composition of label-preserving matrices. -/
theorem preserves_comp_three {M N K L : Mat_ A} {T : Type*} {s : M.ι → T} {t : N.ι → T}
    {u : K.ι → T} {v : L.ι → T} {f : M ⟶ N} {g : N ⟶ K} {h : K ⟶ L}
    (hf : Preserves s t f) (hg : Preserves t u g) (hh : Preserves u v h) :
    Preserves s v (f ≫ g ≫ h) :=
  hf.comp (hg.comp hh)

/-- If an isomorphism in `Cx A` preserves labels, its inverse preserves the swapped labels. -/
theorem preserves_cx_iso_inv {K L : Cx A} {T : Type*} {s : K.X.ι → T} {t : L.X.ι → T}
    (e : K ≅ L) (h : Preserves s t e.hom.f) : Preserves t s e.inv.f :=
  h.inverse (congrArg Cx.Hom.f e.hom_inv_id) (congrArg Cx.Hom.f e.inv_hom_id)

/-- Label preservation for an isomorphism in `Cx A` is equivalent to label preservation for its
inverse. -/
theorem preserves_cx_iso_iff {K L : Cx A} {T : Type*} {s : K.X.ι → T} {t : L.X.ι → T}
    (e : K ≅ L) : Preserves s t e.hom.f ↔ Preserves t s e.inv.f :=
  ⟨preserves_cx_iso_inv e, fun h => preserves_cx_iso_inv e.symm h⟩

variable {R : Type} [CommRing R] {P : Pigments R} {k : Type} [CommRing k] [Algebra k R]
  [Invertible (2 : R)] {C B S : Type} [Fintype S] [DecidableEq S]

/-- `stacksIso` for `rfl` is the identity isomorphism. -/
theorem stacksIso_refl (f : Fin 3 ↪ Fin 3 ⊕ Fin 3) (A₁ A₂ A₃ : Diagram P k (Fin 3)) :
    stacksIso (P := P) (k := k) (rfl : f = f) A₁ A₂ A₃ = Iso.refl _ :=
  rfl

/-- Inverse of `stacksIso` has the same entries at matched resolutions. -/
theorem stacksIso_inv_sameEntries {f g : Fin 3 ↪ Fin 3 ⊕ Fin 3} (h : f = g)
    {A₁ A₂ A₃ A₁' A₂' A₃' : Diagram P k (Fin 3)} (a₁ : A₁.Match A₁') (a₂ : A₂.Match A₂')
    (a₃ : A₃.Match A₃') :
    SameEntries (((((((a₁.tensor a₂).reglue (sumComm _ _)).close g).tensor a₃).reglue
        (sumComm _ _)).close g))
      (((((((a₁.tensor a₂).reglue (sumComm _ _)).close f).tensor a₃).reglue
        (sumComm _ _)).close f))
      (stacksIso h A₁ A₂ A₃).inv.f (stacksIso h A₁' A₂' A₃').inv.f :=
  (stacksIso_sameEntries h a₁ a₂ a₃).inv

/-- Inverse of `stacksIso` preserves arbitrary resolution labels. -/
theorem stacksIso_inv_preserves {f g : Fin 3 ↪ Fin 3 ⊕ Fin 3} (h : f = g)
    (A₁ A₂ A₃ : Diagram P k (Fin 3)) {T : Type*}
    (l : (A₁.complex.X.ι × A₂.complex.X.ι) × A₃.complex.X.ι → T) :
    Preserves l l (stacksIso h A₁ A₂ A₃).inv.f :=
  preserves_cx_iso_inv (stacksIso h A₁ A₂ A₃) (stacksIso_preserves h A₁ A₂ A₃ l)

/-- General `SameEntries` for `placedStack` on any three matched diagrams. -/
theorem placedStack_sameEntries (e : C ≃ Fin 3 ⊕ S) (t : S → Bool)
    {A₁ A₂ A₃ A₁' A₂' A₃' : Diagram P k (Fin 3)} (a₁ : A₁.Match A₁') (a₂ : A₂.Match A₂')
    (a₃ : A₃.Match A₃') (h₂ : a₂.SameParity) (h₃ : a₃.SameParity) :
    SameEntries
      (stackMatch (Sum.elim localTop t ∘ e)
        (stackMatch (Sum.elim localTop t ∘ e) (besideMatch e a₁) (besideMatch e a₂))
        (besideMatch e a₃))
      ((siteContextMatch e).plug (threeMatch (threeMatch a₁ a₂) a₃))
      (placedStack e t A₁ A₂ A₃).hom.f (placedStack e t A₁' A₂' A₃').hom.f :=
  (besideStackThree_sameEntries e localTop t a₁ a₂ a₃ h₂ h₃).comp
    ((stacksIso_sameEntries boundary_localTop a₁ a₂ a₃).map (siteContextMatch e))

/-- Inverse of `placedStack` has the same entries at matched resolutions. -/
theorem placedStack_inv_sameEntries (e : C ≃ Fin 3 ⊕ S) (t : S → Bool)
    {A₁ A₂ A₃ A₁' A₂' A₃' : Diagram P k (Fin 3)} (a₁ : A₁.Match A₁') (a₂ : A₂.Match A₂')
    (a₃ : A₃.Match A₃') (h₂ : a₂.SameParity) (h₃ : a₃.SameParity) :
    SameEntries ((siteContextMatch e).plug (threeMatch (threeMatch a₁ a₂) a₃))
      (stackMatch (Sum.elim localTop t ∘ e)
        (stackMatch (Sum.elim localTop t ∘ e) (besideMatch e a₁) (besideMatch e a₂))
        (besideMatch e a₃))
      (placedStack e t A₁ A₂ A₃).inv.f (placedStack e t A₁' A₂' A₃').inv.f :=
  (placedStack_sameEntries e t a₁ a₂ a₃ h₂ h₃).inv

/-- Inverse of `sourceIso` has the same entries at matched resolutions. -/
theorem sourceIso_inv_sameEntries (e : C ≃ Fin 3 ⊕ S) (t : S → Bool) (r : Bool) :
    SameEntries
      ((siteContextMatch e).plug (signedWordMatch false true true r false false r))
      (siteSourceMatch (P := P) (k := k) e t r)
      (sourceIso e t true true r).inv.f (sourceIso e t false false r).inv.f :=
  (sourceIso_sameEntries e t r).inv

/-- Inverse of `targetIso` has the same entries at matched resolutions. -/
theorem targetIso_inv_sameEntries (e : C ≃ Fin 3 ⊕ S) (t : S → Bool) (r : Bool) :
    SameEntries
      ((siteContextMatch e).plug (signedWordMatch true r true true r false false))
      (siteTargetMatch (P := P) (k := k) e t r)
      (targetIso e t r true true).inv.f (targetIso e t r false false).inv.f :=
  (targetIso_sameEntries e t r).inv

/-- Inverse of `besideStack` preserves resolutions. -/
theorem besideStack_inv_preserves (e : C ≃ B ⊕ S) (q : B → Bool) (t : S → Bool)
    (A A' : Diagram P k B) {T : Type*} (g : A.complex.X.ι × A'.complex.X.ι → T) :
    Preserves (fun i : (A.complex.X.ι × A'.complex.X.ι) × Unit => g i.1)
      (fun i : (A.complex.X.ι × Unit) × (A'.complex.X.ι × Unit) => g (i.1.1, i.2.1))
      (besideStack e q t A A').inv.f :=
  preserves_cx_iso_inv (besideStack e q t A A') (besideStack_preserves e q t A A' g)

/-- Inverse of `besideStackThree` preserves resolutions. -/
theorem besideStackThree_inv_preserves (e : C ≃ B ⊕ S) (q : B → Bool) (t : S → Bool)
    (A₁ A₂ A₃ : Diagram P k B) {T : Type*}
    (g : (A₁.complex.X.ι × A₂.complex.X.ι) × A₃.complex.X.ι → T) :
    Preserves (fun i : ((A₁.complex.X.ι × A₂.complex.X.ι) × A₃.complex.X.ι) × Unit => g i.1)
      (fun i : ((A₁.complex.X.ι × Unit) × (A₂.complex.X.ι × Unit)) ×
        (A₃.complex.X.ι × Unit) => g ((i.1.1.1, i.1.2.1), i.2.1))
      (besideStackThree e q t A₁ A₂ A₃).inv.f :=
  preserves_cx_iso_inv (besideStackThree e q t A₁ A₂ A₃)
    (besideStackThree_preserves e q t A₁ A₂ A₃ g)

section SiteMoveOps
variable (e : C ≃ Fin 3 ⊕ S) (t : S → Bool)

/-- Inverse of `sourceIso` keeps the resolution of each crossing. -/
theorem sourceIso_inv_preserves (p q r : Bool) :
    Preserves ((siteContext e).localState (signedWord false p q r))
      (sourceWord (P := P) (k := k) e t p q r) (sourceIso e t p q r).inv.f :=
  preserves_cx_iso_inv (sourceIso e t p q r) (sourceIso_preserves e t p q r)

/-- Forward `targetIso` keeps the resolution of each crossing. -/
theorem targetIso_preserves (p q r : Bool) :
    Preserves (targetWord (P := P) (k := k) e t p q r)
      ((siteContext e).localState (signedWord true p q r)) (targetIso e t p q r).hom.f :=
  preserves_cx_iso_inv (targetIso e t p q r).symm (targetIso_inv_preserves e t p q r)

/-- Conjugating `frontMove` by `sourceIso.inv` and `targetIso.hom` recovers
`(siteContext e).map F`. -/
theorem sourceIso_inv_comp_frontMove_comp_targetIso (r : Bool)
    (F : (signedWord (P := P) (k := k) false true true r).complex ⟶
      (signedWord true r true true).complex) :
    (sourceIso e t true true r).inv ≫ frontMove e t r F ≫ (targetIso e t r true true).hom =
      (siteContext e).map F := by
  simp only [frontMove, Category.assoc, Iso.inv_hom_id, Category.comp_id, Iso.inv_hom_id_assoc]

/-- Conjugating `backMove` by `sourceIso.inv` and `targetIso.hom` recovers
`(siteContext e).map G`. -/
theorem sourceIso_inv_comp_backMove_comp_targetIso (r : Bool)
    (G : (signedWord (P := P) (k := k) false false false r).complex ⟶
      (signedWord true r false false).complex) :
    (sourceIso e t false false r).inv ≫ backMove e t r G ≫ (targetIso e t r false false).hom =
      (siteContext e).map G := by
  simp only [backMove, Category.assoc, Iso.inv_hom_id, Category.comp_id, Iso.inv_hom_id_assoc]

/-- `frontMove` preserves equality of underlying matrices after forgetting degree. -/
theorem forgetDegree_frontMove (r : Bool)
    (F : (signedWord (P := P) (k := k) false true true r).complex ⟶
      (signedWord true r true true).complex) :
    FoamCat.forgetDegree.mapMat_.map (frontMove e t r F).f =
      FoamCat.forgetDegree.mapMat_.map (sourceIso e t true true r).hom.f ≫
        FoamCat.forgetDegree.mapMat_.map ((siteContext e).map F).f ≫
          FoamCat.forgetDegree.mapMat_.map (targetIso e t r true true).inv.f :=
  (conj_front (sourceIso e t true true r) (targetIso e t r true true) ((siteContext e).map F)).symm

/-- Naturality of `frontMove` under pre-composition on the source `signedWord`. -/
theorem frontMove_comp_left (r : Bool)
    (α : (signedWord (P := P) (k := k) false true true r).complex ⟶
      (signedWord false true true r).complex)
    (F : (signedWord (P := P) (k := k) false true true r).complex ⟶
      (signedWord true r true true).complex) :
    frontMove e t r (α ≫ F) =
      ((sourceIso e t true true r).hom ≫ (siteContext e).map α ≫ (sourceIso e t true true r).inv) ≫
        frontMove e t r F := by
  simp only [frontMove, DiagramContext.map_comp, Category.assoc, Iso.inv_hom_id_assoc]

/-- Naturality of `frontMove` under post-composition on the target `signedWord`. -/
theorem frontMove_comp_right (r : Bool)
    (F : (signedWord (P := P) (k := k) false true true r).complex ⟶
      (signedWord true r true true).complex)
    (β : (signedWord (P := P) (k := k) true r true true).complex ⟶
      (signedWord true r true true).complex) :
    frontMove e t r (F ≫ β) =
      frontMove e t r F ≫
        ((targetIso e t r true true).hom ≫ (siteContext e).map β ≫
          (targetIso e t r true true).inv) := by
  simp only [frontMove, DiagramContext.map_comp, Category.assoc, Iso.inv_hom_id_assoc]

/-- Naturality of `backMove` under pre-composition on the source `signedWord`. -/
theorem backMove_comp_left (r : Bool)
    (α : (signedWord (P := P) (k := k) false false false r).complex ⟶
      (signedWord false false false r).complex)
    (G : (signedWord (P := P) (k := k) false false false r).complex ⟶
      (signedWord true r false false).complex) :
    backMove e t r (α ≫ G) =
      ((sourceIso e t false false r).hom ≫ (siteContext e).map α ≫
        (sourceIso e t false false r).inv) ≫ backMove e t r G := by
  simp only [backMove, DiagramContext.map_comp, Category.assoc, Iso.inv_hom_id_assoc]

/-- Naturality of `backMove` under post-composition on the target `signedWord`. -/
theorem backMove_comp_right (r : Bool)
    (G : (signedWord (P := P) (k := k) false false false r).complex ⟶
      (signedWord true r false false).complex)
    (β : (signedWord (P := P) (k := k) true r false false).complex ⟶
      (signedWord true r false false).complex) :
    backMove e t r (G ≫ β) =
      backMove e t r G ≫
        ((targetIso e t r false false).hom ≫ (siteContext e).map β ≫
          (targetIso e t r false false).inv) := by
  simp only [backMove, DiagramContext.map_comp, Category.assoc, Iso.inv_hom_id_assoc]

end SiteMoveOps

/-- **Pillar 1 Package (`ThreeCrossingSiteStatePackage`)**:
Bundles the core invariants of `ThreeCrossings`, `WordMatch`, `SiteMove`, and `SiteState` for a
three-crossing site `(e, t, r)` and a pair of local RIII chain maps `(F, G)`. -/
structure ThreeCrossingSiteStatePackage (e : C ≃ Fin 3 ⊕ S) (t : S → Bool) (r : Bool)
    (F : (signedWord (P := P) (k := k) false true true r).complex ⟶
      (signedWord true r true true).complex)
    (G : (signedWord (P := P) (k := k) false false false r).complex ⟶
      (signedWord true r false false).complex) where
  /-- The placed front RIII chain map at the three neighbouring crossings. -/
  frontMap : (siteWord (P := P) (k := k) e t false true true r).complex ⟶
    (siteWord e t true r true true).complex
  /-- The placed back RIII chain map at the three neighbouring crossings. -/
  backMap : (siteWord (P := P) (k := k) e t false false false r).complex ⟶
    (siteWord e t true r false false).complex
  /-- Degree-forgotten factorization of `frontMap` across the cut-change isomorphisms. -/
  front_forget : FoamCat.forgetDegree.mapMat_.map frontMap.f =
    FoamCat.forgetDegree.mapMat_.map (sourceIso e t true true r).hom.f ≫
      FoamCat.forgetDegree.mapMat_.map ((siteContext e).map F).f ≫
        FoamCat.forgetDegree.mapMat_.map (targetIso e t r true true).inv.f
  /-- Unwrapping `backMap` by the cut-change isomorphisms recovers `(siteContext e).map G`. -/
  back_unwrap :
    (sourceIso e t false false r).inv ≫ backMap ≫ (targetIso e t r false false).hom =
      (siteContext e).map G
  /-- Source crossing-change match agrees with `signedWordMatch`. -/
  source_match_eq : sourceMatch (P := P) (k := k) r =
    signedWordMatch false true true r false false r
  /-- Target crossing-change match agrees with `signedWordMatch`. -/
  target_match_eq : targetMatch (P := P) (k := k) r =
    signedWordMatch true r true true r false false
  /-- Site source match keeps arc labels and homological parity. -/
  site_source_arcs_parity : KeepsArcs (siteSourceMatch (P := P) (k := k) e t r) ∧
    (siteSourceMatch (P := P) (k := k) e t r).SameParity
  /-- Site target match keeps arc labels and homological parity. -/
  site_target_arcs_parity : KeepsArcs (siteTargetMatch (P := P) (k := k) e t r) ∧
    (siteTargetMatch (P := P) (k := k) e t r).SameParity
  /-- Source cut-change isomorphism has the same entries front and back (forward and inverse). -/
  source_same_entries : SameEntries (siteSourceMatch (P := P) (k := k) e t r)
      ((siteContextMatch e).plug (signedWordMatch false true true r false false r))
      (sourceIso e t true true r).hom.f (sourceIso e t false false r).hom.f ∧
    SameEntries ((siteContextMatch e).plug (signedWordMatch false true true r false false r))
      (siteSourceMatch (P := P) (k := k) e t r)
      (sourceIso e t true true r).inv.f (sourceIso e t false false r).inv.f
  /-- Target cut-change isomorphism has the same entries front and back (forward and inverse). -/
  target_same_entries : SameEntries (siteTargetMatch (P := P) (k := k) e t r)
      ((siteContextMatch e).plug (signedWordMatch true r true true r false false))
      (targetIso e t r true true).hom.f (targetIso e t r false false).hom.f ∧
    SameEntries ((siteContextMatch e).plug (signedWordMatch true r true true r false false))
      (siteTargetMatch (P := P) (k := k) e t r)
      (targetIso e t r true true).inv.f (targetIso e t r false false).inv.f
  /-- Both cut-change isomorphisms preserve crossing resolutions in both directions. -/
  preserves_resolutions :
    Preserves (sourceWord (P := P) (k := k) e t true true r)
      ((siteContext e).localState (signedWord false true true r))
      (sourceIso e t true true r).hom.f ∧
    Preserves ((siteContext e).localState (signedWord true r true true))
      (targetWord (P := P) (k := k) e t r true true) (targetIso e t r true true).inv.f
  /-- Pullback of `backMove` equals `placedBack` conjugated by the front cut-change isomorphisms. -/
  back_pullback :
    (siteSourceMatch e t r).pullback (siteTargetMatch e t r) backMap.f =
      FoamCat.forgetDegree.mapMat_.map (sourceIso e t true true r).hom.f ≫
        placedBack (siteContextMatch e) G ≫
          FoamCat.forgetDegree.mapMat_.map (targetIso e t r true true).inv.f
  /-- Unwrapping `frontMove` by the cut-change isomorphisms recovers `(siteContext e).map F`. -/
  front_unwrap :
    (sourceIso e t true true r).inv ≫ frontMap ≫ (targetIso e t r true true).hom =
      (siteContext e).map F

/-- Canonical constructor for `ThreeCrossingSiteStatePackage`. -/
def threeCrossingSiteStatePackage (e : C ≃ Fin 3 ⊕ S) (t : S → Bool) (r : Bool)
    (F : (signedWord (P := P) (k := k) false true true r).complex ⟶
      (signedWord true r true true).complex)
    (G : (signedWord (P := P) (k := k) false false false r).complex ⟶
      (signedWord true r false false).complex) :
    ThreeCrossingSiteStatePackage (P := P) (k := k) e t r F G where
  frontMap := frontMove e t r F
  backMap := backMove e t r G
  front_forget := forgetDegree_frontMove e t r F
  back_unwrap := sourceIso_inv_comp_backMove_comp_targetIso e t r G
  source_match_eq := sourceMatch_eq r
  target_match_eq := targetMatch_eq r
  site_source_arcs_parity := ⟨keepsArcs_siteSourceMatch e t r, siteSourceMatch_sameParity e t r⟩
  site_target_arcs_parity := ⟨keepsArcs_siteTargetMatch e t r, siteTargetMatch_sameParity e t r⟩
  source_same_entries := ⟨sourceIso_sameEntries e t r, sourceIso_inv_sameEntries e t r⟩
  target_same_entries := ⟨targetIso_sameEntries e t r, targetIso_inv_sameEntries e t r⟩
  preserves_resolutions := ⟨sourceIso_preserves e t true true r,
    targetIso_inv_preserves e t r true true⟩
  back_pullback := pullback_backMove e t r G
  front_unwrap := sourceIso_inv_comp_frontMove_comp_targetIso e t r F

end SiteMoveAndPreserves

end ThreeCrossingsSiteState

/-!
### Section 2: Alternating States, Palindromic Combinatorics, State Conjugation & Label Scaling
-/

section AlternatingStateAndLabelScale

/-! #### 2.1 Alternating turnback counts, palindromic states, and `IsR3Move` (`AlternatingState`) -/

section AlternatingCombinatorics

/-- In-bounds evaluation of `turnbackAt`. -/
theorem turnbackAt_of_lt {m : ℕ} (s : Fin m → Bool) {j : ℕ} (hj : j < m) :
    turnbackAt s j = (s ⟨j, hj⟩).toNat := by simp [turnbackAt, hj]

/-- Out-of-bounds evaluation of `turnbackAt`. -/
theorem turnbackAt_of_ge {m : ℕ} (s : Fin m → Bool) {j : ℕ} (hj : m ≤ j) :
    turnbackAt s j = 0 := by have h : ¬ j < m := Nat.not_lt.mpr hj; simp [turnbackAt, h]

/-- `turnbackAt s j` is always at most `1`. -/
theorem turnbackAt_le_one {m : ℕ} (s : Fin m → Bool) (j : ℕ) : turnbackAt s j ≤ 1 := by
  unfold turnbackAt; split_ifs with h
  · cases s ⟨j, h⟩ <;> decide
  · omega

/-- `turnbackAt` vanishes everywhere on the all-`false` state. -/
theorem turnbackAt_const_false {m : ℕ} (j : ℕ) :
    turnbackAt (fun _ : Fin m => false) j = 0 := by unfold turnbackAt; split_ifs <;> rfl

/-- `turnbackAt` equals `1` in bounds on the all-`true` state. -/
theorem turnbackAt_const_true {m : ℕ} {j : ℕ} (hj : j < m) :
    turnbackAt (fun _ : Fin m => true) j = 1 := by simp [turnbackAt, hj]

/-- Complementing a state flips `turnbackAt` in bounds: `turnbackAt (!s) j + turnbackAt s j = 1`. -/
theorem turnbackAt_not_add {m : ℕ} (s : Fin m → Bool) {j : ℕ} (hj : j < m) :
    turnbackAt (fun i => !s i) j + turnbackAt s j = 1 := by
  rw [turnbackAt_of_lt _ hj, turnbackAt_of_lt _ hj]; cases s ⟨j, hj⟩ <;> decide

/-- `alternatingCount` is bounded above by `n`. -/
theorem alternatingCount_le {n : ℕ} (s : Fin (2 * n + 1) → Bool) :
    alternatingCount s ≤ n := by
  unfold alternatingCount
  calc
    ∑ i ∈ Finset.range n, turnbackAt s (2 * i + 1)
      ≤ ∑ _i ∈ Finset.range n, 1 := Finset.sum_le_sum fun i _ => turnbackAt_le_one s _
    _ = n := by simp

/-- For `n = 0`, `alternatingCount` is `0`. -/
theorem alternatingCount_zero (s : Fin (2 * 0 + 1) → Bool) : alternatingCount s = 0 := by
  simp [alternatingCount]

/-- On the all-`false` state, `alternatingCount` is `0`. -/
theorem alternatingCount_const_false (n : ℕ) :
    alternatingCount (fun _ : Fin (2 * n + 1) => false) = 0 := by
  simp [alternatingCount, turnbackAt_const_false]

/-- On the all-`true` state, `alternatingCount` is `n`. -/
theorem alternatingCount_const_true (n : ℕ) :
    alternatingCount (fun _ : Fin (2 * n + 1) => true) = n := by
  unfold alternatingCount
  have h : ∑ i ∈ Finset.range n, turnbackAt (fun _ : Fin (2 * n + 1) => true) (2 * i + 1) =
      ∑ _i ∈ Finset.range n, 1 :=
    Finset.sum_congr rfl fun i hi =>
      turnbackAt_const_true (by have := Finset.mem_range.mp hi; omega)
  rw [h]; simp

/-- Complementing every crossing complements `alternatingCount` to `n`. -/
theorem alternatingCount_not_add {n : ℕ} (s : Fin (2 * n + 1) → Bool) :
    alternatingCount (fun i => !s i) + alternatingCount s = n := by
  unfold alternatingCount; rw [← Finset.sum_add_distrib]
  have h : ∑ i ∈ Finset.range n, (turnbackAt (fun k => !s k) (2 * i + 1) +
      turnbackAt s (2 * i + 1)) = ∑ _i ∈ Finset.range n, 1 :=
    Finset.sum_congr rfl fun i hi =>
      turnbackAt_not_add s (by have := Finset.mem_range.mp hi; omega)
  rw [h]; simp

/-- Modifying only the free leftmost crossing `Fin.last (2 * n)` leaves `alternatingCount`
unchanged. -/
theorem alternatingCount_update_last {n : ℕ} (s : Fin (2 * n + 1) → Bool) (b : Bool) :
    alternatingCount (Function.update s (Fin.last (2 * n)) b) = alternatingCount s := by
  unfold alternatingCount; refine Finset.sum_congr rfl fun i hi => ?_
  have hi' := Finset.mem_range.mp hi
  rw [turnbackAt_of_lt _ (by omega), turnbackAt_of_lt _ (by omega)]
  have hne : (⟨2 * i + 1, by omega⟩ : Fin (2 * n + 1)) ≠ Fin.last (2 * n) := fun h => by
    have := congrArg Fin.val h; simp only [Fin.val_last] at this; omega
  rw [Function.update_of_ne hne]

/-- Modifying only the free leftmost crossing `Fin.last (2 * n)` leaves `firstHalf` unchanged. -/
theorem firstHalf_update_last {n : ℕ} (s : Fin (2 * n + 1) → Bool) (b : Bool) :
    firstHalf (Function.update s (Fin.last (2 * n)) b) = firstHalf s := by
  funext i; unfold firstHalf
  have hne : (⟨i.val, by omega⟩ : Fin (2 * n + 1)) ≠ Fin.last (2 * n) := fun h => by
    have := congrArg Fin.val h; simp only [Fin.val_last] at this; omega
  rw [Function.update_of_ne hne]

/-- Every constant state is palindromic. -/
theorem palindromic_const {n : ℕ} (b : Bool) :
    Palindromic (fun _ : Fin (2 * n + 1) => b) := fun _ => rfl

/-- The Boolean complement of a palindromic state is palindromic. -/
theorem palindromic_not {n : ℕ} {s : Fin (2 * n + 1) → Bool} (h : Palindromic s) :
    Palindromic (fun i => !s i) := fun i => congrArg Bool.not (h i)

/-- Updating the free leftmost crossing `Fin.last (2 * n)` preserves `Palindromic`. -/
theorem palindromic_update_last {n : ℕ} {s : Fin (2 * n + 1) → Bool} (h : Palindromic s)
    (b : Bool) : Palindromic (Function.update s (Fin.last (2 * n)) b) := fun i => by
  rw [Function.update_of_ne (Fin.castSucc_ne_last i),
    Function.update_of_ne (Fin.castSucc_ne_last i.rev)]
  exact h i

/-- Two palindromic states with equal `firstHalf` and equal leftmost crossing are identical. -/
theorem palindromic_eq_of_firstHalf_and_last {n : ℕ} {s t : Fin (2 * n + 1) → Bool}
    (hs : Palindromic s) (ht : Palindromic t) (hf : firstHalf s = firstHalf t)
    (hl : s (Fin.last (2 * n)) = t (Fin.last (2 * n))) : s = t := by
  funext i
  by_cases hi : i.val < 2 * n
  · have hcast : i = (⟨i.val, hi⟩ : Fin (2 * n)).castSucc := Fin.ext rfl
    rw [hcast]
    by_cases hlt : i.val < n
    · exact congrFun hf ⟨i.val, hlt⟩
    · have hrev : (⟨i.val, hi⟩ : Fin (2 * n)).rev.val < n := by simp only [Fin.val_rev]; omega
      have h3 : s (⟨i.val, hi⟩ : Fin (2 * n)).rev.castSucc =
          t (⟨i.val, hi⟩ : Fin (2 * n)).rev.castSucc :=
        congrFun hf ⟨(⟨i.val, hi⟩ : Fin (2 * n)).rev.val, hrev⟩
      exact (hs ⟨i.val, hi⟩).trans (h3.trans (ht ⟨i.val, hi⟩).symm)
  · have hlast : i = Fin.last (2 * n) := Fin.ext (by simp; omega)
    rw [hlast]; exact hl

/-- For a palindromic state, the `riiSign` of `alternatingCount` equals the `riiSign` of
`halfTurnbackCount (firstHalf s)`. -/
theorem riiSign_alternatingCount_of_palindromic {R : Type*} [CommRing R] {n : ℕ}
    {s : Fin (2 * n + 1) → Bool} (h : Palindromic s) :
    (riiSign (alternatingCount s) : R) = riiSign (halfTurnbackCount (firstHalf s)) :=
  congrArg (fun m => (riiSign m : R)) (alternatingCount_of_palindromic h)

/-- Reflexivity of `IsR3Move` at any valid active index `j < 2 * n`. -/
theorem isR3Move_refl {n j : ℕ} (hj : j < 2 * n) (s : Fin (2 * n + 1) → Bool) :
    IsR3Move j s s := ⟨hj, fun _ _ _ => rfl, rfl⟩

/-- Symmetry of `IsR3Move`. -/
theorem isR3Move_symm {n j : ℕ} {s t : Fin (2 * n + 1) → Bool} (h : IsR3Move j s t) :
    IsR3Move j t s := ⟨h.lt, fun i h₁ h₂ => (h.spectator i h₁ h₂).symm, h.degree.symm⟩

/-- Transitivity of `IsR3Move` at the same active pair `j`. -/
theorem isR3Move_trans {n j : ℕ} {s t u : Fin (2 * n + 1) → Bool}
    (h₁ : IsR3Move j s t) (h₂ : IsR3Move j t u) : IsR3Move j s u :=
  ⟨h₁.lt, fun i ha hb => (h₁.spectator i ha hb).trans (h₂.spectator i ha hb),
    h₁.degree.trans h₂.degree⟩

/-- Equivalent formulation of `IsR3Move.sign_eq` using the second active crossing `j + 1`. -/
theorem isR3Move_sign_eq_second {R : Type*} [CommRing R] {n j : ℕ}
    {s t : Fin (2 * n + 1) → Bool} (h : IsR3Move j s t) :
    (riiSign (alternatingCount s) : R) * riiSign (alternatingCount t) =
      riiSign (turnbackAt s (j + 1) + turnbackAt t (j + 1)) := by
  rw [h.sign_eq]; have hd := h.degree
  have hmod : (turnbackAt s j + turnbackAt t j) % 2 =
      (turnbackAt s (j + 1) + turnbackAt t (j + 1)) % 2 := by omega
  simp only [riiSign]; rw [neg_one_pow_eq_pow_mod_two, hmod, ← neg_one_pow_eq_pow_mod_two]

/-- Composing two `IsR3Move` steps at possibly distinct positions multiplies their local RIII
phases. -/
theorem isR3Move_sign_comp {R : Type*} [CommRing R] {n j₁ j₂ : ℕ}
    {s t u : Fin (2 * n + 1) → Bool} (h₁ : IsR3Move j₁ s t) (h₂ : IsR3Move j₂ t u) :
    (riiSign (alternatingCount s) : R) * riiSign (alternatingCount u) =
      riiSign (turnbackAt s j₁ + turnbackAt t j₁) *
        riiSign (turnbackAt t j₂ + turnbackAt u j₂) := by
  rw [← h₁.sign_eq, ← h₂.sign_eq]
  linear_combination -(riiSign (alternatingCount s) * riiSign (alternatingCount u) : R) *
    riiSign_sq (R := R) (alternatingCount t)

/-- An `IsR3Move` preserves the total number of turnbacks across all `2 * n + 1` external
crossings. -/
theorem isR3Move_total_turnbacks_eq {n j : ℕ} {s t : Fin (2 * n + 1) → Bool}
    (h : IsR3Move j s t) :
    ∑ i : Fin (2 * n + 1), (s i).toNat = ∑ i : Fin (2 * n + 1), (t i).toNat := by
  have hlt := h.lt
  let i₀ : Fin (2 * n + 1) := ⟨j, by omega⟩
  let i₁ : Fin (2 * n + 1) := ⟨j + 1, by omega⟩
  have hne : i₁ ≠ i₀ := by
    intro heq
    have := congrArg Fin.val heq
    dsimp [i₀, i₁] at this
    omega
  have hmem₁ : i₁ ∈ (Finset.univ : Finset (Fin (2 * n + 1))).erase i₀ :=
    Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩
  have hsplit (u : Fin (2 * n + 1) → Bool) :
      ∑ i : Fin (2 * n + 1), (u i).toNat =
        (u i₀).toNat + (u i₁).toNat +
          ∑ i ∈ ((Finset.univ : Finset (Fin (2 * n + 1))).erase i₀).erase i₁, (u i).toNat := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),
      ← Finset.add_sum_erase _ _ hmem₁, add_assoc]
  rw [hsplit s, hsplit t]
  have hpair : (s i₀).toNat + (s i₁).toNat = (t i₀).toNat + (t i₁).toNat := by
    have hd := h.degree
    rwa [turnbackAt_of_lt s (by omega), turnbackAt_of_lt s (by omega),
      turnbackAt_of_lt t (by omega), turnbackAt_of_lt t (by omega)] at hd
  have hrest : ∑ i ∈ ((Finset.univ : Finset (Fin (2 * n + 1))).erase i₀).erase i₁, (s i).toNat =
      ∑ i ∈ ((Finset.univ : Finset (Fin (2 * n + 1))).erase i₀).erase i₁, (t i).toNat := by
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi₁ : i ≠ i₁ := (Finset.mem_erase.mp hi).1
    have hi₀ : i ≠ i₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
    have hv₀ : i.val ≠ j := fun hv => hi₀ (Fin.ext hv)
    have hv₁ : i.val ≠ j + 1 := fun hv => hi₁ (Fin.ext hv)
    exact congrArg Bool.toNat (h.spectator i hv₀ hv₁)
  rw [hpair, hrest]

/-- `insertActive` evaluates to `a` at `j`, `b` at `j + 1`, and `u i` elsewhere. -/
theorem insertActive_eval {n j : ℕ} (hj : j < 2 * n) (a b : Bool)
    (u : Fin (2 * n + 1) → Bool) :
    insertActive j a b u ⟨j, by omega⟩ = a ∧
      insertActive j a b u ⟨j + 1, by omega⟩ = b ∧
      ∀ i : Fin (2 * n + 1), i.val ≠ j → i.val ≠ j + 1 → insertActive j a b u i = u i :=
  ⟨by simp [insertActive], by simp [insertActive],
    fun i h₁ h₂ => by simp [insertActive, h₁, h₂]⟩

/-- `turnbackAt` of `insertActive` at `j` and `j + 1`. -/
theorem turnbackAt_insertActive_pair {n j : ℕ} (hj : j < 2 * n) (a b : Bool)
    (u : Fin (2 * n + 1) → Bool) :
    turnbackAt (insertActive j a b u) j = a.toNat ∧
      turnbackAt (insertActive j a b u) (j + 1) = b.toNat := by
  constructor
  · rw [turnbackAt_of_lt _ (by omega)]; simp [insertActive]
  · rw [turnbackAt_of_lt _ (by omega)]; simp [insertActive]

end AlternatingCombinatorics

/-! #### 2.2 Algebraic calculus of `alternatingSign`, `StateConjugation`, and `LabelScale` -/

section AlternatingSignAndLabelScale

variable {A : Type*} [Category A] [Preadditive A] {M M' N N' K L : Mat_ A}

/-- `alternatingSign` is a special case of `labelScale`. -/
theorem alternatingSign_eq_labelScale {n : ℕ} (s : M.ι → Fin (2 * n + 1) → Bool)
    (t : N.ι → Fin (2 * n + 1) → Bool) (f : M ⟶ N) :
    alternatingSign s t f = labelScale s t
      (fun a b => (riiSign (alternatingCount a) : ℤ) * riiSign (alternatingCount b)) f :=
  rfl

section LabelScaleOps
variable {T U : Type*} (s : M.ι → T) (t : N.ι → U)

/-- `labelScale` with constant `0` coefficient vanishes. -/
theorem labelScale_zero_coeff (f : M ⟶ N) : labelScale s t (fun _ _ => 0) f = 0 := by
  funext i j; change (0 : ℤ) • f i j = 0; exact zero_smul ℤ (f i j)

/-- `labelScale` with constant `1` coefficient is the identity. -/
theorem labelScale_one_coeff (f : M ⟶ N) : labelScale s t (fun _ _ => 1) f = f := by
  funext i j; simp [labelScale]

/-- `labelScale` with constant `-1` coefficient negates the matrix. -/
theorem labelScale_neg_one_coeff (f : M ⟶ N) : labelScale s t (fun _ _ => -1) f = -f := by
  funext i j; change (-1 : ℤ) • f i j = -f i j; exact neg_one_smul ℤ (f i j)

/-- Iterating `labelScale` multiplies the coefficient functions pointwise. -/
theorem labelScale_labelScale (c₁ c₂ : T → U → ℤ) (f : M ⟶ N) :
    labelScale s t c₁ (labelScale s t c₂ f) =
      labelScale s t (fun a b => c₁ a b * c₂ a b) f := by
  funext i j; simp only [labelScale, smul_smul]

/-- `labelScale` with a square-one coefficient is an involution. -/
theorem labelScale_involutive (c : T → U → ℤ) (hc : ∀ a b, c a b * c a b = 1) (f : M ⟶ N) :
    labelScale s t c (labelScale s t c f) = f := by
  rw [labelScale_labelScale]
  have h : (fun a b => c a b * c a b) = fun _ _ => 1 := funext fun a => funext fun b => hc a b
  rw [h, labelScale_one_coeff]

/-- `labelScale` preserves zero matrices. -/
theorem labelScale_zero (c : T → U → ℤ) : labelScale s t c (0 : M ⟶ N) = 0 := by
  funext i j; change c (s i) (t j) • (0 : M.X i ⟶ N.X j) = 0; exact smul_zero _

/-- `labelScale` is additive in the matrix argument. -/
theorem labelScale_add (c : T → U → ℤ) (f g : M ⟶ N) :
    labelScale s t c (f + g) = labelScale s t c f + labelScale s t c g := by
  funext i j; simp only [labelScale, Mat_.add_apply, smul_add]

/-- `labelScale` commutes with negation. -/
theorem labelScale_neg (c : T → U → ℤ) (f : M ⟶ N) :
    labelScale s t c (-f) = -labelScale s t c f := by
  funext i j; change c (s i) (t j) • (-f i j) = -(c (s i) (t j) • f i j); exact smul_neg _ _

/-- `labelScale` commutes with subtraction. -/
theorem labelScale_sub (c : T → U → ℤ) (f g : M ⟶ N) :
    labelScale s t c (f - g) = labelScale s t c f - labelScale s t c g := by
  rw [sub_eq_add_neg, labelScale_add, labelScale_neg, ← sub_eq_add_neg]

/-- `labelScale` commutes with integer scalar multiplication. -/
theorem labelScale_zsmul (c : T → U → ℤ) (m : ℤ) (f : M ⟶ N) :
    labelScale s t c (m • f) = m • labelScale s t c f := by
  funext i j; change c (s i) (t j) • (m • f i j) = m • (c (s i) (t j) • f i j)
  rw [smul_smul, smul_smul, mul_comm]

/-- `labelScale` is additive in the coefficient function. -/
theorem labelScale_add_coeff (c₁ c₂ : T → U → ℤ) (f : M ⟶ N) :
    labelScale s t (fun a b => c₁ a b + c₂ a b) f =
      labelScale s t c₁ f + labelScale s t c₂ f := by
  funext i j; simp only [labelScale, Mat_.add_apply, add_smul]

/-- Relabeling `labelScale` along functions on label sets. -/
theorem labelScale_relabel {T' U' : Type*} (φ : T → T') (ψ : U → U') (c : T' → U' → ℤ)
    (f : M ⟶ N) :
    labelScale (fun i => φ (s i)) (fun j => ψ (t j)) c f =
      labelScale s t (fun a b => c (φ a) (ψ b)) f :=
  rfl

/-- `labelScale` with a square-one coefficient preserves entry nonvanishing. -/
theorem labelScale_eq_zero_iff_entry (c : T → U → ℤ) (hc : ∀ a b, c a b * c a b = 1)
    (f : M ⟶ N) (i : M.ι) (j : N.ι) : labelScale s t c f i j = 0 ↔ f i j = 0 := by
  constructor
  · intro hz
    have h := congrArg (c (s i) (t j) • ·) hz
    simp only [labelScale, smul_smul, hc, one_smul, smul_zero] at h
    exact h
  · intro hz; simp [labelScale, hz]

end LabelScaleOps

/-- Bilateral conjugation of `labelScale` by label-preserving matrices. -/
theorem labelScale_conj {T U : Type*} {s' : M'.ι → T} {s : M.ι → T} {t : N.ι → U}
    {t' : N'.ι → U} {u : M' ⟶ M} {v : N ⟶ N'} (hu : Preserves s' s u) (hv : Preserves t t' v)
    (c : T → U → ℤ) (f : M ⟶ N) :
    u ≫ labelScale s t c f ≫ v = labelScale s' t' c (u ≫ f ≫ v) := by
  rw [labelScale_postcomp hv, labelScale_precomp hu]

/-- Factorized `labelScale` coefficients compose by cancelling the middle sign when `β² = 1`. -/
theorem labelScale_comp_factorized {T U V : Type*} (s : M.ι → T) (t : N.ι → U) (u : K.ι → V)
    (α : T → ℤ) (β : U → ℤ) (γ : V → ℤ) (hβ : ∀ b, β b * β b = 1)
    (f : M ⟶ N) (g : N ⟶ K) :
    labelScale s t (fun a b => α a * β b) f ≫ labelScale t u (fun b c => β b * γ c) g =
      labelScale s u (fun a c => α a * γ c) (f ≫ g) := by
  funext i k
  simp only [labelScale, Mat_.comp_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Preadditive.zsmul_comp, Preadditive.comp_zsmul, smul_smul]
  refine congrArg (· • (f i j ≫ g j k)) ?_
  calc
    (α (s i) * β (t j)) * (β (t j) * γ (u k))
      = (α (s i) * γ (u k)) * (β (t j) * β (t j)) := by ring
    _ = α (s i) * γ (u k) := by rw [hβ, mul_one]

/-- `alternatingSign` on the identity matrix is the identity matrix. -/
theorem alternatingSign_id {n : ℕ} (s : M.ι → Fin (2 * n + 1) → Bool) :
    alternatingSign s s (𝟙 M) = 𝟙 M :=
  alternatingSign_of_preserves (Preserves.id s)

section AltSignOps
variable {n : ℕ} (s : M.ι → Fin (2 * n + 1) → Bool) (t : N.ι → Fin (2 * n + 1) → Bool)

private theorem alternatingSign_coeff_sq (a b : Fin (2 * n + 1) → Bool) :
    ((riiSign (alternatingCount a) : ℤ) * riiSign (alternatingCount b)) *
      ((riiSign (alternatingCount a) : ℤ) * riiSign (alternatingCount b)) = 1 := by
  rw [mul_mul_mul_comm, riiSign_sq, riiSign_sq, one_mul]

/-- `alternatingSign` preserves zero matrices. -/
theorem alternatingSign_zero : alternatingSign s t (0 : M ⟶ N) = 0 := by
  rw [alternatingSign_eq_labelScale]; exact labelScale_zero s t _

/-- `alternatingSign` is additive. -/
theorem alternatingSign_add (f g : M ⟶ N) :
    alternatingSign s t (f + g) = alternatingSign s t f + alternatingSign s t g := by
  rw [alternatingSign_eq_labelScale, alternatingSign_eq_labelScale, alternatingSign_eq_labelScale]
  exact labelScale_add s t _ f g

/-- `alternatingSign` commutes with negation. -/
theorem alternatingSign_neg (f : M ⟶ N) :
    alternatingSign s t (-f) = -alternatingSign s t f := by
  rw [alternatingSign_eq_labelScale, alternatingSign_eq_labelScale]; exact labelScale_neg s t _ f

/-- `alternatingSign` commutes with subtraction. -/
theorem alternatingSign_sub (f g : M ⟶ N) :
    alternatingSign s t (f - g) = alternatingSign s t f - alternatingSign s t g := by
  rw [alternatingSign_eq_labelScale, alternatingSign_eq_labelScale, alternatingSign_eq_labelScale]
  exact labelScale_sub s t _ f g

/-- `alternatingSign` commutes with integer scalar multiplication. -/
theorem alternatingSign_zsmul (m : ℤ) (f : M ⟶ N) :
    alternatingSign s t (m • f) = m • alternatingSign s t f := by
  rw [alternatingSign_eq_labelScale, alternatingSign_eq_labelScale]
  exact labelScale_zsmul s t _ m f

/-- `alternatingSign` is an involution. -/
theorem alternatingSign_involutive (f : M ⟶ N) :
    alternatingSign s t (alternatingSign s t f) = f := by
  rw [alternatingSign_eq_labelScale, alternatingSign_eq_labelScale]
  exact labelScale_involutive s t _ (alternatingSign_coeff_sq (n := n)) f

/-- Entrywise vanishing equivalence for `alternatingSign`. -/
theorem alternatingSign_entry_eq_zero_iff (f : M ⟶ N) (i : M.ι) (j : N.ι) :
    alternatingSign s t f i j = 0 ↔ f i j = 0 := by
  rw [alternatingSign_eq_labelScale]
  exact labelScale_eq_zero_iff_entry s t _ (alternatingSign_coeff_sq (n := n)) f i j

/-- Matrix-level vanishing equivalence for `alternatingSign`. -/
theorem alternatingSign_eq_zero_iff (f : M ⟶ N) : alternatingSign s t f = 0 ↔ f = 0 :=
  ⟨fun h => funext fun i => funext fun j =>
    (alternatingSign_entry_eq_zero_iff s t f i j).mp (congrFun₂ h i j),
   fun h => by rw [h, alternatingSign_zero]⟩

/-- `alternatingSign` commutes with `gradePart`. -/
theorem gradePart_alternatingSign (pM : M.ι → ℤ) (pN : N.ι → ℤ) (f : M ⟶ N) :
    gradePart pM pN (alternatingSign s t f) = alternatingSign s t (gradePart pM pN f) := by
  funext i j; simp only [gradePart, alternatingSign, smul_ite, smul_zero]

/-- `alternatingSign` preserves `Filtered`. -/
theorem filtered_alternatingSign_iff (pM : M.ι → ℤ) (pN : N.ι → ℤ) (f : M ⟶ N) :
    Filtered pM pN (alternatingSign s t f) ↔ Filtered pM pN f :=
  ⟨fun hf i j hn => hf i j (fun hz => hn ((alternatingSign_entry_eq_zero_iff s t f i j).mp hz)),
   fun hf i j hn => hf i j (fun hz => hn ((alternatingSign_entry_eq_zero_iff s t f i j).mpr hz))⟩

end AltSignOps

/-- Triple composition of `alternatingSign` cancels both interior signs. -/
theorem alternatingSign_comp_three {n : ℕ} (s : M.ι → Fin (2 * n + 1) → Bool)
    (t : N.ι → Fin (2 * n + 1) → Bool) (u : K.ι → Fin (2 * n + 1) → Bool)
    (v : L.ι → Fin (2 * n + 1) → Bool) (f : M ⟶ N) (g : N ⟶ K) (h : K ⟶ L) :
    alternatingSign s t f ≫ alternatingSign t u g ≫ alternatingSign u v h =
      alternatingSign s v (f ≫ g ≫ h) := by
  rw [alternatingSign_comp, alternatingSign_comp]

/-- `FilteredComparison.ofPreserves` on the identity matrix has identity front and back maps. -/
theorem ofPreserves_id_front_back (pM mM : M.ι → ℤ) :
    (FilteredComparison.ofPreserves (𝟙 M) (Preserves.id pM) (Preserves.id mM)).front = 𝟙 M ∧
      (FilteredComparison.ofPreserves (𝟙 M) (Preserves.id pM) (Preserves.id mM)).back = 𝟙 M :=
  ⟨rfl, rfl⟩

/-- Composing two `FilteredComparison.ofPreserves` yields `FilteredComparison.ofPreserves` of the
composite matrix. -/
theorem ofPreserves_comp_eq {pM mM : M.ι → ℤ} {pN mN : N.ι → ℤ} {pK mK : K.ι → ℤ}
    (u : M ⟶ N) (v : N ⟶ K) (hp₁ : Preserves pM pN u) (hm₁ : Preserves mM mN u)
    (hp₂ : Preserves pN pK v) (hm₂ : Preserves mN mK v) :
    (FilteredComparison.ofPreserves u hp₁ hm₁).comp (FilteredComparison.ofPreserves v hp₂ hm₂) =
      FilteredComparison.ofPreserves (u ≫ v) (hp₁.comp hp₂) (hm₁.comp hm₂) :=
  rfl

/-- `gradePart` equals `labelScale` with the equality indicator coefficient. -/
theorem gradePart_eq_labelScale {T U : Type*} (s : M.ι → T) (t : N.ι → U)
    (p : T → ℤ) (p' : U → ℤ) (f : M ⟶ N) :
    gradePart (fun i => p (s i)) (fun j => p' (t j)) f =
      labelScale s t (fun a b => if p a = p' b then 1 else 0) f := by
  funext i j
  simp only [gradePart, labelScale, ite_smul, one_smul, zero_smul]

/-- A matrix preserving both labelings preserves `Filtered` on pre- and post-composition with
invertible label-preserving matrices (two-way equivalence). -/
theorem filtered_conj_iff {T U : Type*} {s' : M'.ι → T} {s : M.ι → T} {t : N.ι → U}
    {t' : N'.ι → U} (u : M' ≅ M) (v : N ≅ N') (hu : Preserves s' s u.hom)
    (hv : Preserves t t' v.hom) {p : T → ℤ} {p' : U → ℤ} (f : M ⟶ N) :
    Filtered (fun i => p (s' i)) (fun j => p' (t' j)) (u.hom ≫ f ≫ v.hom) ↔
      Filtered (fun i => p (s i)) (fun j => p' (t j)) f := by
  constructor
  · intro h
    have hu' : Preserves s s' u.inv := hu.inverse u.hom_inv_id u.inv_hom_id
    have hv' : Preserves t' t v.inv := hv.inverse v.hom_inv_id v.inv_hom_id
    have h' := filtered_conj hu' hv' h
    have heq : u.inv ≫ (u.hom ≫ f ≫ v.hom) ≫ v.inv = f := by
      simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id, Iso.inv_hom_id_assoc]
    rwa [heq] at h'
  · exact filtered_conj hu hv

/-- Two-step composite of `FilteredComparison`s whose back maps carry `alternatingSign` cancels
the middle sign automatically and obeys the palindromic sandwich equality. -/
theorem sweep_sandwich_eq_comp {V W : Mat_ A} {n : ℕ}
    {pM mM : M.ι → ℤ} {pN mN : N.ι → ℤ} {pK mK : K.ι → ℤ}
    (c₁ : FilteredComparison pM mM pN mN) (c₂ : FilteredComparison pN mN pK mK)
    (g₁ : M ⟶ N) (g₂ : N ⟶ K) (a : V ⟶ M) (b : K ⟶ W)
    (s : M.ι → Fin (2 * n + 1) → Bool) (t : N.ι → Fin (2 * n + 1) → Bool)
    (u : K.ι → Fin (2 * n + 1) → Bool)
    (hb₁ : c₁.back = alternatingSign s t g₁) (hb₂ : c₂.back = alternatingSign t u g₂)
    (ha : ∀ i j, a i j ≠ 0 → pM j = 0 ∧ mM j = 0)
    (hb : ∀ k l, b k l ≠ 0 → pK k = 0 ∧ mK k = 0)
    (ha' : ∀ i j, a i j ≠ 0 → Palindromic (s j))
    (hb' : ∀ k l, b k l ≠ 0 → Palindromic (u k))
    (hstate₁ : Preserves (fun i => firstHalf (s i)) (fun j => firstHalf (t j)) c₁.front)
    (hstate₂ : Preserves (fun j => firstHalf (t j)) (fun k => firstHalf (u k)) c₂.front) :
    (a ≫ (c₁.front ≫ c₂.front)) ≫ b = (a ≫ (g₁ ≫ g₂)) ≫ b := by
  refine sweep_sandwich_eq (c₁.comp c₂) (g₁ ≫ g₂) a b s u ?_ ha hb ha' hb' (hstate₁.comp hstate₂)
  change c₁.back ≫ c₂.back = alternatingSign s u (g₁ ≫ g₂)
  rw [hb₁, hb₂, alternatingSign_comp]

/-- **Pillar 2 Package (`AlternatingStateLabelScalePackage`)**:
Bundles the alternating-state, palindromic, `IsR3Move`, state-conjugation, and `labelScale`
invariants unifying `AlternatingState`, `StateConjugation`, and `LabelScale`. -/
structure AlternatingStateLabelScalePackage {V W : Mat_ A} {n : ℕ}
    (pM mM : M.ι → ℤ) (pN mN : N.ι → ℤ) (pK mK : K.ι → ℤ)
    (c₁ : FilteredComparison pM mM pN mN) (c₂ : FilteredComparison pN mN pK mK)
    (g₁ : M ⟶ N) (g₂ : N ⟶ K) (a : V ⟶ M) (b : K ⟶ W)
    (s : M.ι → Fin (2 * n + 1) → Bool) (t : N.ι → Fin (2 * n + 1) → Bool)
    (u : K.ι → Fin (2 * n + 1) → Bool) where
  /-- The composite filtered comparison `c₁.comp c₂`. -/
  composite : FilteredComparison pM mM pK mK
  /-- Composite front map is `c₁.front ≫ c₂.front`. -/
  front_comp : composite.front = c₁.front ≫ c₂.front
  /-- Uniform bound `alternatingCount ≤ n` on all three index sets. -/
  count_bounds : (∀ i, alternatingCount (s i) ≤ n) ∧
    (∀ j, alternatingCount (t j) ≤ n) ∧ (∀ k, alternatingCount (u k) ≤ n)
  /-- Palindromic support at the entrance and exit maps `a` and `b`. -/
  palindromic_ends :
    (∀ i j, a i j ≠ 0 → alternatingCount (s j) = halfTurnbackCount (firstHalf (s j))) ∧
    (∀ k l, b k l ≠ 0 → alternatingCount (u k) = halfTurnbackCount (firstHalf (u k)))
  /-- Exact cancellation of interior alternating signs in the two-step composite. -/
  back_comp : composite.back = alternatingSign s u (g₁ ≫ g₂)
  /-- Involutivity of `alternatingSign` on the composite back map. -/
  back_involutive : alternatingSign s u composite.back = g₁ ≫ g₂
  /-- Direct identification of `alternatingSign` with `labelScale`. -/
  as_labelScale : alternatingSign s u (g₁ ≫ g₂) =
    labelScale s u (fun x y => (riiSign (alternatingCount x) : ℤ) * riiSign (alternatingCount y))
      (g₁ ≫ g₂)
  /-- Full two-step front/back palindromic sandwich equality. -/
  sandwich_eq : (a ≫ composite.front) ≫ b = (a ≫ (g₁ ≫ g₂)) ≫ b

/-- Canonical constructor for `AlternatingStateLabelScalePackage`. -/
def alternatingStateLabelScalePackage {V W : Mat_ A} {n : ℕ}
    {pM mM : M.ι → ℤ} {pN mN : N.ι → ℤ} {pK mK : K.ι → ℤ}
    (c₁ : FilteredComparison pM mM pN mN) (c₂ : FilteredComparison pN mN pK mK)
    (g₁ : M ⟶ N) (g₂ : N ⟶ K) (a : V ⟶ M) (b : K ⟶ W)
    (s : M.ι → Fin (2 * n + 1) → Bool) (t : N.ι → Fin (2 * n + 1) → Bool)
    (u : K.ι → Fin (2 * n + 1) → Bool)
    (hb₁ : c₁.back = alternatingSign s t g₁) (hb₂ : c₂.back = alternatingSign t u g₂)
    (ha : ∀ i j, a i j ≠ 0 → pM j = 0 ∧ mM j = 0)
    (hb : ∀ k l, b k l ≠ 0 → pK k = 0 ∧ mK k = 0)
    (ha' : ∀ i j, a i j ≠ 0 → Palindromic (s j))
    (hb' : ∀ k l, b k l ≠ 0 → Palindromic (u k))
    (hstate₁ : Preserves (fun i => firstHalf (s i)) (fun j => firstHalf (t j)) c₁.front)
    (hstate₂ : Preserves (fun j => firstHalf (t j)) (fun k => firstHalf (u k)) c₂.front) :
    AlternatingStateLabelScalePackage pM mM pN mN pK mK c₁ c₂ g₁ g₂ a b s t u where
  composite := c₁.comp c₂
  front_comp := rfl
  count_bounds := ⟨fun i => alternatingCount_le (s i), fun j => alternatingCount_le (t j),
    fun k => alternatingCount_le (u k)⟩
  palindromic_ends := ⟨fun i j h => alternatingCount_of_palindromic (ha' i j h),
    fun k l h => alternatingCount_of_palindromic (hb' k l h)⟩
  back_comp := by change c₁.back ≫ c₂.back = _; rw [hb₁, hb₂, alternatingSign_comp]
  back_involutive := by
    change alternatingSign s u (c₁.back ≫ c₂.back) = _
    rw [hb₁, hb₂, alternatingSign_comp, alternatingSign_involutive]
  as_labelScale := alternatingSign_eq_labelScale s u (g₁ ≫ g₂)
  sandwich_eq := sweep_sandwich_eq_comp c₁ c₂ g₁ g₂ a b s t u hb₁ hb₂ ha hb ha' hb' hstate₁ hstate₂

end AlternatingSignAndLabelScale

end AlternatingStateAndLabelScale

/-!
### Section 3: Site Comparison, Placed Signs, Row Comparison & Signed Agreement
-/

section SiteRowSignedAgreement

/-! #### 3.1 Faithfulness of `forgetDegree`, `FilteredComparison.conj`, and placed exteriors
(`SiteComparison`, `PlacedSign`) -/

section ForgetAndPlacedSign

variable {R : Type} [CommRing R] {P : Pigments R} {k : Type} [CommRing k] [Algebra k R]
  [Invertible (2 : R)] {C D : Type}

/-- Forgetting quantum shifts is faithful on matrix entries. -/
theorem forgetDegree_entry_eq_zero_iff {X Y : Diagram P k C} {f : X.complex.X ⟶ Y.complex.X}
    (i : X.complex.X.ι) (j : Y.complex.X.ι) :
    (FoamCat.forgetDegree.mapMat_.map f : webs X ⟶ webs Y) i j = 0 ↔ f i j = 0 := by
  constructor
  · intro hz
    exact FoamCat.hom_ext (funext fun σ => funext fun τ =>
      congrArg (fun g : (webs X).X i ⟶ (webs Y).X j => g.val σ τ) hz)
  · intro hz
    exact (congrArg FoamCat.forgetDegree.map hz).trans (Functor.map_zero _ _ _)

/-- A matrix preserves labels after forgetting quantum shifts iff it preserves them before. -/
theorem preserves_forget_iff {X Y : Diagram P k C} {T : Type*} {s : X.complex.X.ι → T}
    {t : Y.complex.X.ι → T} (f : X.complex.X ⟶ Y.complex.X) :
    Preserves (M := webs X) (N := webs Y) s t (FoamCat.forgetDegree.mapMat_.map f) ↔
      Preserves s t f :=
  ⟨fun h i j hn => h i j fun hz => hn ((forgetDegree_entry_eq_zero_iff i j).mp hz),
   fun h => h.forget⟩

/-- A matrix is filtered after forgetting quantum shifts iff it is filtered before. -/
theorem filtered_forget_iff {X Y : Diagram P k C} {p : X.complex.X.ι → ℤ}
    {p' : Y.complex.X.ι → ℤ} (f : X.complex.X ⟶ Y.complex.X) :
    Filtered (M := webs X) (N := webs Y) p p' (FoamCat.forgetDegree.mapMat_.map f) ↔
      Filtered p p' f :=
  ⟨filtered_of_forget,
   fun h i j hn => h i j fun hz => hn ((forgetDegree_entry_eq_zero_iff i j).mpr hz)⟩

section ConjProj
variable {X Y Z W : Diagram P k C} (u : X.complex ≅ Z.complex) (v : Y.complex ≅ W.complex)
  {p m : Z.complex.X.ι → ℤ} {p' m' : W.complex.X.ι → ℤ}
  {q l : X.complex.X.ι → ℤ} {q' l' : Y.complex.X.ι → ℤ}
  (c : FilteredComparison (M := webs Z) (N := webs W) p m p' m')
  (hp : Preserves q p u.hom.f) (hm : Preserves l m u.hom.f)
  (hp' : Preserves p' q' v.inv.f) (hm' : Preserves m' l' v.inv.f)

/-- Explicit front-map formula for `FilteredComparison.conj`. -/
theorem filteredComparison_conj_front :
    (FilteredComparison.conj u v c hp hm hp' hm').front =
      FoamCat.forgetDegree.mapMat_.map u.hom.f ≫ c.front ≫
        FoamCat.forgetDegree.mapMat_.map v.inv.f :=
  rfl

/-- Explicit back-map formula for `FilteredComparison.conj`. -/
theorem filteredComparison_conj_back :
    (FilteredComparison.conj u v c hp hm hp' hm').back =
      FoamCat.forgetDegree.mapMat_.map u.hom.f ≫ c.back ≫
        FoamCat.forgetDegree.mapMat_.map v.inv.f :=
  rfl

/-- Conjugating a `FilteredComparison` whose back map is an `alternatingSign` yields the
`alternatingSign` of the conjugated matrix when the cut changes preserve external states. -/
theorem filteredComparison_conj_back_alternatingSign {n : ℕ}
    {sX : X.complex.X.ι → Fin (2 * n + 1) → Bool} {sZ : Z.complex.X.ι → Fin (2 * n + 1) → Bool}
    {sW : W.complex.X.ι → Fin (2 * n + 1) → Bool} {sY : Y.complex.X.ι → Fin (2 * n + 1) → Bool}
    (hu : Preserves sX sZ u.hom.f) (hv : Preserves sW sY v.inv.f)
    {g : webs Z ⟶ webs W}
    (hback : c.back = alternatingSign (M := webs Z) (N := webs W) sZ sW g) :
    (FilteredComparison.conj u v c hp hm hp' hm').back =
      alternatingSign (M := webs X) (N := webs Y) sX sY
        (FoamCat.forgetDegree.mapMat_.map u.hom.f ≫ g ≫
          FoamCat.forgetDegree.mapMat_.map v.inv.f) := by
  rw [filteredComparison_conj_back, hback]
  exact alternatingSign_conj hu.forget hv.forget g

end ConjProj

/-- Explicit coordinate evaluation of `pairExternal a b`. -/
theorem pairExternal_eval (a b : Bool) :
    pairExternal a b ⟨0, by decide⟩ = a ∧
      pairExternal a b ⟨1, by decide⟩ = b ∧
      pairExternal a b ⟨2, by decide⟩ = false := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [pairExternal, insertActive]

/-- Explicit `turnbackAt` values of `pairExternal a b` at positions `0`, `1`, and `2`. -/
theorem turnbackAt_pairExternal (a b : Bool) :
    turnbackAt (pairExternal a b) 0 = a.toNat ∧
      turnbackAt (pairExternal a b) 1 = b.toNat ∧
      turnbackAt (pairExternal a b) 2 = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [turnbackAt_of_lt _ (by decide)]; exact congrArg Bool.toNat (pairExternal_eval a b).1
  · rw [turnbackAt_of_lt _ (by decide)]; exact congrArg Bool.toNat (pairExternal_eval a b).2.1
  · rw [turnbackAt_of_lt _ (by decide)]; exact congrArg Bool.toNat (pairExternal_eval a b).2.2

/-- Equal-turnback pairs give an `IsR3Move 0` between their `pairExternal` states. -/
theorem isR3Move_pairExternal {a b a' b' : Bool} (h : a.toNat + b.toNat = a'.toNat + b'.toNat) :
    IsR3Move 0 (pairExternal a b) (pairExternal a' b') := by
  refine ⟨by decide, fun i h₀ h₁ => ?_, ?_⟩
  · fin_cases i
    · exact (h₀ rfl).elim
    · exact (h₁ rfl).elim
    · exact (pairExternal_eval a b).2.2.trans (pairExternal_eval a' b').2.2.symm
  · rw [(turnbackAt_pairExternal a b).1, (turnbackAt_pairExternal a b).2.1,
      (turnbackAt_pairExternal a' b').1, (turnbackAt_pairExternal a' b').2.1]
    exact h

/-- `addDegree` with zero spectator degree reduces to the local degree. -/
theorem addDegree_zero_spectator (H : DiagramContext P k C D) (Z : Diagram P k C)
    (p : Z.complex.X.ι → ℤ) (i : (H.plug Z).complex.X.ι) :
    addDegree H Z (fun _ => 0) p i = p (H.localState Z i) := zero_add _

/-- `addDegree` with zero local degree reduces to the spectator degree. -/
theorem addDegree_zero_local (H : DiagramContext P k C D) (Z : Diagram P k C)
    (a : H.SpectatorState → ℤ) (i : (H.plug Z).complex.X.ι) :
    addDegree H Z a (fun _ => 0) i = a (H.spectatorState Z i) := add_zero _

/-- When spectator states agree, `addDegree` equality reduces to local degree equality. -/
theorem addDegree_eq_iff_of_spectator_eq (H : DiagramContext P k C D) (X Y : Diagram P k C)
    (a : H.SpectatorState → ℤ) (p : X.complex.X.ι → ℤ) (p' : Y.complex.X.ι → ℤ)
    {i : (H.plug X).complex.X.ι} {j : (H.plug Y).complex.X.ι}
    (hs : H.spectatorState X i = H.spectatorState Y j) :
    addDegree H X a p i = addDegree H Y a p' j ↔ p (H.localState X i) = p' (H.localState Y j) := by
  unfold addDegree; rw [hs]; exact add_right_inj _

/-- When spectator states agree, `addDegree` inequality reduces to local degree inequality. -/
theorem addDegree_le_iff_of_spectator_eq (H : DiagramContext P k C D) (X Y : Diagram P k C)
    (a : H.SpectatorState → ℤ) (p : X.complex.X.ι → ℤ) (p' : Y.complex.X.ι → ℤ)
    {i : (H.plug X).complex.X.ι} {j : (H.plug Y).complex.X.ι}
    (hs : H.spectatorState X i = H.spectatorState Y j) :
    addDegree H X a p i ≤ addDegree H Y a p' j ↔ p (H.localState X i) ≤ p' (H.localState Y j) := by
  unfold addDegree; rw [hs]; exact add_le_add_iff_left _

/-- A placed front map vanishes whenever spectator states differ. -/
theorem placed_front_eq_zero_of_spectator_ne {X Y : Diagram P k C} {H : DiagramContext P k C D}
    (φ : X.complex ⟶ Y.complex) {i : (H.plug X).complex.X.ι} {j : (H.plug Y).complex.X.ι}
    (hne : H.spectatorState X i ≠ H.spectatorState Y j) : (H.map φ).f i j = 0 :=
  not_not.mp fun hn => hne (H.map_preserves_spectator φ i j hn)

/-- A placed front map vanishes whenever the local matrix entry vanishes. -/
theorem placed_front_eq_zero_of_local_zero {X Y : Diagram P k C} {H : DiagramContext P k C D}
    (φ : X.complex ⟶ Y.complex) {i : (H.plug X).complex.X.ι} {j : (H.plug Y).complex.X.ι}
    (hz : φ.f (H.localState X i) (H.localState Y j) = 0) : (H.map φ).f i j = 0 :=
  not_not.mp fun hn => H.map_local_ne_zero φ i j hn hz

/-- A placed back map vanishes whenever spectator states differ. -/
theorem placed_back_eq_zero_of_spectator_ne {X X' Y Y' : Diagram P k C}
    {H H' : DiagramContext P k C D} (m : X.Match X') (l : Y.Match Y') (h : H.Match H')
    (ψ : X'.complex ⟶ Y'.complex) {i : (H.plug X).complex.X.ι} {j : (H.plug Y).complex.X.ι}
    (hne : H.spectatorState X i ≠ H.spectatorState Y j) :
    (h.plug m).pullback (h.plug l) (H'.map ψ).f i j = 0 :=
  back_eq_zero m l h fun hs => (hne hs).elim

/-- A placed back map is filtered whenever the local pullback is filtered. -/
theorem placed_back_filtered {X X' Y Y' : Diagram P k C} {H H' : DiagramContext P k C D}
    (m : X.Match X') (l : Y.Match Y') (h : H.Match H') (ψ : X'.complex ⟶ Y'.complex)
    {q : X.complex.X.ι → ℤ} {q' : Y.complex.X.ι → ℤ}
    (hg : Filtered (M := webs X) (N := webs Y) q q' (m.pullback l ψ.f))
    (b : H.SpectatorState → ℤ) :
    Filtered (M := webs (H.plug X)) (N := webs (H.plug Y)) (addDegree H X b q)
      (addDegree H Y b q') ((h.plug m).pullback (h.plug l) (H'.map ψ).f) := by
  intro i j hn
  have hs : H.spectatorState X i = H.spectatorState Y j := by
    by_contra hne
    exact hn (placed_back_eq_zero_of_spectator_ne m l h ψ hne)
  exact add_le_add (congrArg b hs).le (hg _ _ fun hz => hn (back_eq_zero m l h fun _ => hz))

/-- Symmetric form of `placed_sign` with the sign moved to the front map. -/
theorem placed_sign_symm {X X' Y Y' : Diagram P k C} {H H' : DiagramContext P k C D}
    (m : X.Match X') (l : Y.Match Y') (h : H.Match H')
    {φ : X.complex ⟶ Y.complex} {ψ : X'.complex ⟶ Y'.complex}
    {p q : X.complex.X.ι → ℤ} {p' q' : Y.complex.X.ι → ℤ}
    (ε : X.complex.X.ι → Y.complex.X.ι → ℤ) (hε : ∀ i j, ε i j * ε i j = 1)
    (hs : gradePart (M := webs X) (N := webs Y) p p' (FoamCat.forgetDegree.mapMat_.map φ.f) =
      fun i j => ε i j • gradePart (M := webs X) (N := webs Y) q q' (m.pullback l ψ.f) i j)
    (a b : H.SpectatorState → ℤ) (i : (H.plug X).complex.X.ι) (j : (H.plug Y).complex.X.ι) :
    gradePart (M := webs (H.plug X)) (N := webs (H.plug Y)) (addDegree H X b q)
        (addDegree H Y b q') ((h.plug m).pullback (h.plug l) (H'.map ψ).f) i j =
      ε (H.localState X i) (H.localState Y j) •
        gradePart (M := webs (H.plug X)) (N := webs (H.plug Y)) (addDegree H X a p)
          (addDegree H Y a p') (FoamCat.forgetDegree.mapMat_.map (H.map φ).f) i j := by
  rw [placed_sign m l h ε hε hs a b i j, smul_smul, hε, one_smul]

end ForgetAndPlacedSign

/-! #### 3.2 `moveSign` unit algebra, equal-grade turnbacks, and `rowComparison`
(`RowComparison`) -/

section MoveSignAndRow

/-- `moveSign x y` is either `1` or `-1`. -/
theorem moveSign_eq_one_or_neg_one (x y : SweepResolution) :
    moveSign x y = 1 ∨ moveSign x y = -1 := by
  obtain ⟨⟨a, b⟩, c⟩ := x; obtain ⟨⟨a', b'⟩, c'⟩ := y
  cases b <;> cases c' <;> simp [moveSign, riiSign]

/-- `moveSign x y` is always nonzero. -/
theorem moveSign_ne_zero (x y : SweepResolution) : moveSign x y ≠ 0 := by
  rcases moveSign_eq_one_or_neg_one x y with h | h <;> simp [h]

/-- `moveSign x y` is always a unit in `ℤ`. -/
theorem isUnit_moveSign (x y : SweepResolution) : IsUnit (moveSign x y) :=
  ⟨⟨moveSign x y, moveSign x y, moveSign_sq x y, moveSign_sq x y⟩, rfl⟩

/-- Left cancellation of `moveSign x y`. -/
theorem moveSign_mul_cancel_left (x y : SweepResolution) (z : ℤ) :
    moveSign x y * (moveSign x y * z) = z := by rw [← mul_assoc, moveSign_sq, one_mul]

/-- Scaling twice by `moveSign x y` in any additive group is the identity. -/
theorem moveSign_smul_cancel {G : Type*} [AddCommGroup G] (x y : SweepResolution) (v : G) :
    moveSign x y • (moveSign x y • v) = v := by rw [smul_smul, moveSign_sq, one_smul]

/-- At the parallel smoothings `((false, false), r₁)` and `((r₂, false), false)`, `moveSign = 1`. -/
theorem moveSign_parallel (r₁ r₂ : Bool) :
    moveSign ((false, false), r₁) ((r₂, false), false) = 1 := by simp [moveSign, riiSign]

/-- On equal-turnback pairs, `moveSign x y` equals `sweepExternalPhase x y`. -/
theorem moveSign_eq_sweepExternalPhase {x y : SweepResolution}
    (h : x.1.1.toNat + x.1.2.toNat = y.1.2.toNat + y.2.toNat) :
    moveSign x y = sweepExternalPhase (R := ℤ) x y := by
  obtain ⟨⟨a, b⟩, c⟩ := x; obtain ⟨⟨a', b'⟩, c'⟩ := y; revert h
  cases a <;> cases b <;> cases b' <;> cases c' <;> simp [moveSign, sweepExternalPhase, riiSign]

/-- Equal external degree for front signs `(true, true)` implies equal external turnback counts. -/
theorem turnbacks_eq_of_degree_front (r : Bool) (x y : SweepResolution)
    (h : sweepResolutionExternalGrade false true true r x =
      sweepResolutionExternalGrade true r true true y) :
    x.1.1.toNat + x.1.2.toNat = y.1.2.toNat + y.2.toNat := by
  revert h; obtain ⟨⟨a, b⟩, c⟩ := x; obtain ⟨⟨a', b'⟩, c'⟩ := y
  cases r <;> cases a <;> cases b <;> cases c <;> cases a' <;> cases b' <;> cases c' <;> decide

/-- Full equivalence between back external-degree equality and external turnback count equality. -/
theorem turnbacks_eq_iff_degree_back (r : Bool) (x y : SweepResolution) :
    sweepResolutionExternalGrade false false false r x =
      sweepResolutionExternalGrade true r false false y ↔
        x.1.1.toNat + x.1.2.toNat = y.1.2.toNat + y.2.toNat := by
  obtain ⟨⟨a, b⟩, c⟩ := x; obtain ⟨⟨a', b'⟩, c'⟩ := y
  cases r <;> cases a <;> cases b <;> cases c <;> cases a' <;> cases b' <;> cases c' <;> decide

/-- Full equivalence between front external-degree equality and external turnback count equality. -/
theorem turnbacks_eq_iff_degree_front (r : Bool) (x y : SweepResolution) :
    sweepResolutionExternalGrade false true true r x =
      sweepResolutionExternalGrade true r true true y ↔
        x.1.1.toNat + x.1.2.toNat = y.1.2.toNat + y.2.toNat := by
  obtain ⟨⟨a, b⟩, c⟩ := x; obtain ⟨⟨a', b'⟩, c'⟩ := y
  cases r <;> cases a <;> cases b <;> cases c <;> cases a' <;> cases b' <;> cases c' <;> decide

/-- Front and back external-degree equalities coincide on every pair of resolutions. -/
theorem degree_front_iff_degree_back (r : Bool) (x y : SweepResolution) :
    sweepResolutionExternalGrade false true true r x =
      sweepResolutionExternalGrade true r true true y ↔
        sweepResolutionExternalGrade false false false r x =
          sweepResolutionExternalGrade true r false false y :=
  (turnbacks_eq_iff_degree_front r x y).trans (turnbacks_eq_iff_degree_back r x y).symm

variable {R : Type} [CommRing R] {P : Pigments R} {k : Type} [CommRing k] [Algebra k R]
  [Invertible (2 : R)] {C D S : Type} [Fintype S] [DecidableEq S]

/-- Coordinate evaluation of `rowSourceState` at `j`, `j + 1`, and spectator positions. -/
theorem rowSourceState_eval {H : DiagramContext P k C D} (e : C ≃ Fin 3 ⊕ S) (t : S → Bool)
    {r : Bool} {n j : ℕ} (hj : j < 2 * n) (u : H.SpectatorState → Fin (2 * n + 1) → Bool)
    (i : (H.plug (siteWord (P := P) (k := k) e t false true true r)).complex.X.ι) :
    rowSourceState e t u j i ⟨j, by omega⟩ = (sourceLabels e t r (H.localState _ i)).1.1 ∧
      rowSourceState e t u j i ⟨j + 1, by omega⟩ = (sourceLabels e t r (H.localState _ i)).1.2 ∧
      ∀ idx : Fin (2 * n + 1), idx.val ≠ j → idx.val ≠ j + 1 →
        rowSourceState e t u j i idx = u (H.spectatorState _ i) idx :=
  insertActive_eval hj _ _ _

/-- Coordinate evaluation of `rowTargetState` at `j`, `j + 1`, and spectator positions. -/
theorem rowTargetState_eval {H : DiagramContext P k C D} (e : C ≃ Fin 3 ⊕ S) (t : S → Bool)
    {r : Bool} {n j : ℕ} (hj : j < 2 * n) (u : H.SpectatorState → Fin (2 * n + 1) → Bool)
    (i : (H.plug (siteWord (P := P) (k := k) e t true r true true)).complex.X.ι) :
    rowTargetState e t u j i ⟨j, by omega⟩ = (targetLabels e t r (H.localState _ i)).1.2 ∧
      rowTargetState e t u j i ⟨j + 1, by omega⟩ = (targetLabels e t r (H.localState _ i)).2 ∧
      ∀ idx : Fin (2 * n + 1), idx.val ≠ j → idx.val ≠ j + 1 →
        rowTargetState e t u j i idx = u (H.spectatorState _ i) idx :=
  insertActive_eval hj _ _ _

/-- Matching spectator states and equal local external degree yield an `IsR3Move` between
`rowSourceState` and `rowTargetState`. -/
theorem row_isR3Move {H : DiagramContext P k C D} (e : C ≃ Fin 3 ⊕ S) (t : S → Bool)
    {r : Bool} {n j : ℕ} (hj : j < 2 * n) (u : H.SpectatorState → Fin (2 * n + 1) → Bool)
    {i : (H.plug (siteWord (P := P) (k := k) e t false true true r)).complex.X.ι}
    {l : (H.plug (siteWord (P := P) (k := k) e t true r true true)).complex.X.ι}
    (hs : H.spectatorState _ i = H.spectatorState _ l)
    (hd : sweepResolutionExternalGrade false false false r (sourceLabels e t r (H.localState _ i)) =
      sweepResolutionExternalGrade true r false false (targetLabels e t r (H.localState _ l))) :
    IsR3Move j (rowSourceState e t u j i) (rowTargetState e t u j l) := by
  refine ⟨hj, fun idx h₁ h₂ => ?_, ?_⟩
  · rw [(rowSourceState_eval e t hj u i).2.2 idx h₁ h₂,
      (rowTargetState_eval e t hj u l).2.2 idx h₁ h₂, hs]
  · unfold rowSourceState rowTargetState
    rw [(turnbackAt_insertActive_pair hj _ _ _).1, (turnbackAt_insertActive_pair hj _ _ _).2,
      (turnbackAt_insertActive_pair hj _ _ _).1, (turnbackAt_insertActive_pair hj _ _ _).2]
    exact turnbacks_eq_of_degree r _ _ hd

section PlacedProj
variable {X X' Y Y' : Diagram P k C} {H H' : DiagramContext P k C D} {n : ℕ}
  (m : X.Match X') (l : Y.Match Y') (h : H.Match H')
  (φ : X.complex ⟶ Y.complex) (ψ : X'.complex ⟶ Y'.complex)
  {p q : X.complex.X.ι → ℤ} {p' q' : Y.complex.X.ι → ℤ}
  (hf : Filtered (M := webs X) (N := webs Y) p p' (FoamCat.forgetDegree.mapMat_.map φ.f))
  (hg : Filtered (M := webs X) (N := webs Y) q q' (m.pullback l ψ.f))
  (ε : X.complex.X.ι → Y.complex.X.ι → ℤ) (hε : ∀ i j, ε i j * ε i j = 1)
  (hs : gradePart (M := webs X) (N := webs Y) p p' (FoamCat.forgetDegree.mapMat_.map φ.f) =
    fun i j => ε i j • gradePart (M := webs X) (N := webs Y) q q' (m.pullback l ψ.f) i j)
  (a b : H.SpectatorState → ℤ) (s : (H.plug X).complex.X.ι → Fin (2 * n + 1) → Bool)
  (t : (H.plug Y).complex.X.ι → Fin (2 * n + 1) → Bool)
  (hst : ∀ i j, H.spectatorState X i = H.spectatorState Y j →
    q (H.localState X i) = q' (H.localState Y j) →
      (riiSign (alternatingCount (s i)) : ℤ) * riiSign (alternatingCount (t j)) =
        ε (H.localState X i) (H.localState Y j))

/-- Explicit front-map formula for `FilteredComparison.placed`. -/
theorem filteredComparison_placed_front :
    (FilteredComparison.placed m l h φ ψ hf hg ε hε hs a b s t hst).front =
      FoamCat.forgetDegree.mapMat_.map (H.map φ).f :=
  rfl

/-- Explicit back-map formula for `FilteredComparison.placed`. -/
theorem filteredComparison_placed_back :
    (FilteredComparison.placed m l h φ ψ hf hg ε hε hs a b s t hst).back =
      alternatingSign (M := webs (H.plug X)) (N := webs (H.plug Y)) s t
        ((h.plug m).pullback (h.plug l) (H'.map ψ).f) :=
  rfl

end PlacedProj

section RowCompProj
variable {H H' : DiagramContext P k C D} (e : C ≃ Fin 3 ⊕ S) (t : S → Bool) {r : Bool}
  (F : (signedWord (P := P) (k := k) false true true r).complex ⟶
    (signedWord true r true true).complex)
  (G : (signedWord (P := P) (k := k) false false false r).complex ⟶
    (signedWord true r false false).complex)
  (hF : Filtered (sweepExternalDegree false true true r ∘ (signedIndex false true true r).symm)
    (sweepExternalDegree true r true true ∘ (signedIndex true r true true).symm) F.f)
  (hG : Filtered
    (sweepExternalDegree false false false r ∘ (signedIndex false false false r).symm)
    (sweepExternalDegree true r false false ∘ (signedIndex true r false false).symm) G.f)
  (hpar : sweepResolutionEntry true r F ((false, false), false) ((false, false), false) =
    sweepResolutionEntry false r G ((false, false), false) ((false, false), false))
  (h : H.Match H') {n j : ℕ} (hj : j < 2 * n)
  (u : H.SpectatorState → Fin (2 * n + 1) → Bool) (a b : H.SpectatorState → ℤ)

/-- Explicit front-map formula for `rowComparison`. -/
theorem rowComparison_front_eq :
    (rowComparison e t F G hF hG hpar h hj u a b).front =
      FoamCat.forgetDegree.mapMat_.map (H.map (frontMove e t r F)).f :=
  rfl

/-- Explicit back-map formula for `rowComparison`. -/
theorem rowComparison_back_eq :
    (rowComparison e t F G hF hG hpar h hj u a b).back =
      alternatingSign (M := webs (H.plug (siteWord e t false true true r)))
        (N := webs (H.plug (siteWord e t true r true true)))
        (rowSourceState e t u j) (rowTargetState e t u j)
        ((h.plug (siteSourceMatch e t r)).pullback (h.plug (siteTargetMatch e t r))
          (H'.map (backMove e t r G)).f) :=
  rfl

include hF hG hpar hj in
/-- Direct palindromic sandwich equality for a single upright `rowComparison`. -/
theorem rowComparison_sandwich_eq {V W : Mat_ (SupportedCat P k D)}
    (ent : V ⟶ webs (H.plug (siteWord (P := P) (k := k) e t false true true r)))
    (ext : webs (H.plug (siteWord (P := P) (k := k) e t true r true true)) ⟶ W)
    (hent : ∀ i l, ent i l ≠ 0 →
      addDegree H _ a (fun x => sweepResolutionExternalGrade false true true r
        (sourceLabels e t r x)) l = 0 ∧
      addDegree H _ b (fun x => sweepResolutionExternalGrade false false false r
        (sourceLabels e t r x)) l = 0)
    (hext : ∀ l m, ext l m ≠ 0 →
      addDegree H _ a (fun x => sweepResolutionExternalGrade true r true true
        (targetLabels e t r x)) l = 0 ∧
      addDegree H _ b (fun x => sweepResolutionExternalGrade true r false false
        (targetLabels e t r x)) l = 0)
    (hent' : ∀ i l, ent i l ≠ 0 → Palindromic (rowSourceState e t u j l))
    (hext' : ∀ l m, ext l m ≠ 0 → Palindromic (rowTargetState e t u j l))
    (hstate : Preserves
      (M := webs (H.plug (siteWord (P := P) (k := k) e t false true true r)))
      (N := webs (H.plug (siteWord (P := P) (k := k) e t true r true true)))
      (fun i => firstHalf (rowSourceState e t u j i))
      (fun l => firstHalf (rowTargetState e t u j l))
      (FoamCat.forgetDegree.mapMat_.map (H.map (frontMove e t r F)).f)) :
    (ent ≫ FoamCat.forgetDegree.mapMat_.map (H.map (frontMove e t r F)).f) ≫ ext =
      (ent ≫ (h.plug (siteSourceMatch e t r)).pullback (h.plug (siteTargetMatch e t r))
        (H'.map (backMove e t r G)).f) ≫ ext :=
  sweep_sandwich_eq (rowComparison e t F G hF hG hpar h hj u a b)
    ((h.plug (siteSourceMatch e t r)).pullback (h.plug (siteTargetMatch e t r))
      (H'.map (backMove e t r G)).f)
    ent ext (rowSourceState e t u j) (rowTargetState e t u j)
    (rowComparison_back_eq e t F G hF hG hpar h hj u a b)
    hent hext hent' hext' hstate

end RowCompProj

end MoveSignAndRow

/-! #### 3.3 Categorical and algebraic calculus for `SignedAgreement` (`SignedAgreement`) -/

section SignedAgreementCalculus

variable {R : Type} [CommRing R] {P : Pigments R} {k : Type} [CommRing k] [Algebra k R]
  [Invertible (2 : R)] {C D S : Type}

/-- Identity chain maps satisfy `SignedAgreement` with sign `1`. -/
theorem signedAgreement_id {X X' : Diagram P k C} (m : X.Match X') (p q : X.complex.X.ι → ℤ) :
    SignedAgreement m m (𝟙 X.complex) (𝟙 X'.complex) p q p q (fun _ _ => 1) where
  front_filtered := fun i j hn => by
    have h := (Preserves.id p).forget i j hn
    exact h.le
  back_filtered := fun i j hn => by
    rw [Cx.id_f, SameEntries.id m] at hn
    exact ((Preserves.id q).forget i j hn).le
  agree := by
    funext i j
    rw [Cx.id_f, Cx.id_f, SameEntries.id m]
    by_cases hij : i = j
    · subst hij
      simp [gradePart]
    · have hz : (FoamCat.forgetDegree.mapMat_.map (𝟙 X.complex.X) : webs X ⟶ webs X) i j = 0 := by
        rw [forgetDegree_entry_eq_zero_iff]
        exact Mat_.id_apply_of_ne X.complex.X i j hij
      simp only [gradePart, hz, ite_self, smul_zero]

/-- Any pair of chain maps with `SameEntries` whose front map preserves both external gradings
satisfies `SignedAgreement` with sign `1`. -/
theorem signedAgreement_ofSameEntries {X X' Y Y' : Diagram P k C} {m : X.Match X'} {l : Y.Match Y'}
    {φ : X.complex ⟶ Y.complex} {ψ : X'.complex ⟶ Y'.complex}
    {p q : X.complex.X.ι → ℤ} {p' q' : Y.complex.X.ι → ℤ}
    (hsame : SameEntries m l φ.f ψ.f)
    (hp : Preserves p p' φ.f) (hq : Preserves q q' φ.f) :
    SignedAgreement m l φ ψ p q p' q' (fun _ _ => 1) where
  front_filtered := fun i j hn => (hp.forget i j hn).le
  back_filtered := fun i j hn => by rw [hsame] at hn; exact (hq.forget i j hn).le
  agree := by
    funext i j
    rw [hsame, one_smul]
    by_cases hz : (FoamCat.forgetDegree.mapMat_.map φ.f : webs X ⟶ webs Y) i j = 0
    · simp only [gradePart, hz, ite_self]
    · simp only [gradePart, hp.forget i j hz, hq.forget i j hz, ite_true]

/-- Entrywise evaluation of `SignedAgreement` at endpoints of equal front and back degrees. -/
theorem signedAgreement_entry_eq {X X' Y Y' : Diagram P k C} {m : X.Match X'} {l : Y.Match Y'}
    {φ : X.complex ⟶ Y.complex} {ψ : X'.complex ⟶ Y'.complex}
    {p q : X.complex.X.ι → ℤ} {p' q' : Y.complex.X.ι → ℤ}
    {ε : X.complex.X.ι → Y.complex.X.ι → ℤ}
    (c : SignedAgreement m l φ ψ p q p' q' ε) (i : X.complex.X.ι) (j : Y.complex.X.ι)
    (hp : p i = p' j) (hq : q i = q' j) :
    (FoamCat.forgetDegree.mapMat_.map φ.f : webs X ⟶ webs Y) i j =
      ε i j • m.pullback l ψ.f i j := by
  have h := congrFun₂ c.agree i j
  simpa only [gradePart, ite_eq_left hp, ite_eq_left hq] using h

/-- Symmetric form of `SignedAgreement.agree` with a square-one sign moved to the front map. -/
theorem signedAgreement_agree_symm {X X' Y Y' : Diagram P k C} {m : X.Match X'} {l : Y.Match Y'}
    {φ : X.complex ⟶ Y.complex} {ψ : X'.complex ⟶ Y'.complex}
    {p q : X.complex.X.ι → ℤ} {p' q' : Y.complex.X.ι → ℤ}
    {ε : X.complex.X.ι → Y.complex.X.ι → ℤ}
    (c : SignedAgreement m l φ ψ p q p' q' ε) (hε : ∀ i j, ε i j * ε i j = 1) :
    gradePart (M := webs X) (N := webs Y) q q' (m.pullback l ψ.f) =
      fun i j => ε i j • gradePart (M := webs X) (N := webs Y) p p'
        (FoamCat.forgetDegree.mapMat_.map φ.f) i j := by
  funext i j
  rw [congrFun₂ c.agree i j, smul_smul, hε, one_smul]

/-- Lifting `SignedAgreement` through any matched exterior `H.Match H'` with arbitrary spectator
degree functions `a` and `b`. -/
theorem signedAgreement_placed {X X' Y Y' : Diagram P k C} {m : X.Match X'} {l : Y.Match Y'}
    {φ : X.complex ⟶ Y.complex} {ψ : X'.complex ⟶ Y'.complex}
    {p q : X.complex.X.ι → ℤ} {p' q' : Y.complex.X.ι → ℤ}
    {ε : X.complex.X.ι → Y.complex.X.ι → ℤ}
    (c : SignedAgreement m l φ ψ p q p' q' ε) (hε : ∀ i j, ε i j * ε i j = 1)
    {H H' : DiagramContext P k C D} (h : H.Match H') (a b : H.SpectatorState → ℤ) :
    SignedAgreement (h.plug m) (h.plug l) (H.map φ) (H'.map ψ)
      (addDegree H X a p) (addDegree H X b q) (addDegree H Y a p') (addDegree H Y b q')
      (fun i j => ε (H.localState X i) (H.localState Y j)) where
  front_filtered := (filtered_forget_iff (H.map φ).f).mpr
    ((filtered_of_forget c.front_filtered).placed a)
  back_filtered := placed_back_filtered m l h ψ c.back_filtered b
  agree := funext fun i => funext fun j => placed_sign m l h ε hε c.agree a b i j

/-- Composition of two `SignedAgreement`s whose signs factorize across the middle object with a
square-one middle sign `β`. -/
theorem signedAgreement_comp_factorized {X X' Y Y' Z Z' : Diagram P k C}
    {m : X.Match X'} {l : Y.Match Y'} {o : Z.Match Z'}
    {φ₁ : X.complex ⟶ Y.complex} {ψ₁ : X'.complex ⟶ Y'.complex}
    {φ₂ : Y.complex ⟶ Z.complex} {ψ₂ : Y'.complex ⟶ Z'.complex}
    {p₁ q₁ : X.complex.X.ι → ℤ} {p₂ q₂ : Y.complex.X.ι → ℤ} {p₃ q₃ : Z.complex.X.ι → ℤ}
    {α : X.complex.X.ι → ℤ} {β : Y.complex.X.ι → ℤ} {γ : Z.complex.X.ι → ℤ}
    (hβ : ∀ j, β j * β j = 1)
    (c₁ : SignedAgreement m l φ₁ ψ₁ p₁ q₁ p₂ q₂ (fun i j => α i * β j))
    (c₂ : SignedAgreement l o φ₂ ψ₂ p₂ q₂ p₃ q₃ (fun j k => β j * γ k)) :
    SignedAgreement m o (φ₁ ≫ φ₂) (ψ₁ ≫ ψ₂) p₁ q₁ p₃ q₃ (fun i k => α i * γ k) where
  front_filtered := by
    change Filtered (M := webs X) (N := webs Z) p₁ p₃
      (FoamCat.forgetDegree.mapMat_.map (φ₁.f ≫ φ₂.f))
    rw [FoamCat.forgetDegree.mapMat_.map_comp]
    exact c₁.front_filtered.comp c₂.front_filtered
  back_filtered := by
    change Filtered (M := webs X) (N := webs Z) q₁ q₃ (m.pullback o (ψ₁.f ≫ ψ₂.f))
    rw [← m.pullback_comp l o ψ₁.f ψ₂.f]
    exact c₁.back_filtered.comp c₂.back_filtered
  agree := by
    change gradePart (M := webs X) (N := webs Z) p₁ p₃
        (FoamCat.forgetDegree.mapMat_.map (φ₁.f ≫ φ₂.f)) =
      fun i k => (α i * γ k) • gradePart (M := webs X) (N := webs Z) q₁ q₃
        (m.pullback o (ψ₁.f ≫ ψ₂.f)) i k
    rw [FoamCat.forgetDegree.mapMat_.map_comp, ← m.pullback_comp l o ψ₁.f ψ₂.f,
      gradePart_comp c₁.front_filtered c₂.front_filtered,
      gradePart_comp c₁.back_filtered c₂.back_filtered, c₁.agree, c₂.agree]
    exact labelScale_comp_factorized (M := webs X) (N := webs Y) (K := webs Z) id id id α β γ hβ
      (gradePart (M := webs X) (N := webs Y) q₁ q₂ (m.pullback l ψ₁.f))
      (gradePart (M := webs Y) (N := webs Z) q₂ q₃ (l.pullback o ψ₂.f))

/-- Converting a `SignedAgreement` whose sign matches an `alternatingSign` on equal back grades
into a `FilteredComparison`. -/
def signedAgreementToFilteredComparison {X X' Y Y' : Diagram P k C} {n : ℕ}
    {m : X.Match X'} {l : Y.Match Y'}
    {φ : X.complex ⟶ Y.complex} {ψ : X'.complex ⟶ Y'.complex}
    {p q : X.complex.X.ι → ℤ} {p' q' : Y.complex.X.ι → ℤ}
    {ε : X.complex.X.ι → Y.complex.X.ι → ℤ}
    (c : SignedAgreement m l φ ψ p q p' q' ε)
    (s : X.complex.X.ι → Fin (2 * n + 1) → Bool)
    (t : Y.complex.X.ι → Fin (2 * n + 1) → Bool)
    (hst : ∀ i j, q i = q' j →
      (riiSign (alternatingCount (s i)) : ℤ) * riiSign (alternatingCount (t j)) = ε i j) :
    FilteredComparison (M := webs X) (N := webs Y) p q p' q' where
  front := FoamCat.forgetDegree.mapMat_.map φ.f
  back := alternatingSign (M := webs X) (N := webs Y) s t (m.pullback l ψ.f)
  front_filtered := c.front_filtered
  back_filtered := (filtered_alternatingSign_iff (M := webs X) (N := webs Y) s t q q'
    (m.pullback l ψ.f)).mpr c.back_filtered
  agree := by
    rw [c.agree]
    funext i j
    simp only [gradePart, alternatingSign]
    by_cases hq : q i = q' j
    · rw [ite_eq_left hq, ite_eq_left hq, hst i j hq]
    · rw [ite_eq_right hq, ite_eq_right hq, smul_zero]

section UprightAgreePkg
variable [Fintype S] [DecidableEq S] (e : C ≃ Fin 3 ⊕ S) (t : S → Bool) {r : Bool}
  (F : (signedWord (P := P) (k := k) false true true r).complex ⟶
    (signedWord true r true true).complex)
  (G : (signedWord (P := P) (k := k) false false false r).complex ⟶
    (signedWord true r false false).complex)
  (hF : Filtered (sweepExternalDegree false true true r ∘ (signedIndex false true true r).symm)
    (sweepExternalDegree true r true true ∘ (signedIndex true r true true).symm) F.f)
  (hG : Filtered
    (sweepExternalDegree false false false r ∘ (signedIndex false false false r).symm)
    (sweepExternalDegree true r false false ∘ (signedIndex true r false false).symm) G.f)
  (hpar : sweepResolutionEntry true r F ((false, false), false) ((false, false), false) =
    sweepResolutionEntry false r G ((false, false), false) ((false, false), false))

include hF hG hpar in
/-- Packaging `siteComparison` directly as a `SignedAgreement` with `moveSign`. -/
theorem site_agreement :
    SignedAgreement (siteSourceMatch e t r) (siteTargetMatch e t r)
      (frontMove e t r F) (backMove e t r G)
      (fun i => sweepResolutionExternalGrade false true true r (sourceLabels e t r i))
      (fun i => sweepResolutionExternalGrade false false false r (sourceLabels e t r i))
      (fun i => sweepResolutionExternalGrade true r true true (targetLabels e t r i))
      (fun i => sweepResolutionExternalGrade true r false false (targetLabels e t r i))
      (fun i j => moveSign (sourceLabels e t r i) (targetLabels e t r j)) where
  front_filtered := siteComparison_front e t F G hF hG hpar ▸
    (siteComparison e t F G hF hG hpar).front_filtered
  back_filtered := fun i j hn => (siteComparison e t F G hF hG hpar).back_filtered i j (by
    rw [siteComparison_back]
    exact alternatingSign_ne_zero hn)
  agree := move_sign e t F G hF hG hpar

include hF hG hpar in
/-- Packaging an upright RIII move in matched exteriors as a `SignedAgreement`. -/
theorem row_agreement {H H' : DiagramContext P k C D} (h : H.Match H')
    (a b : H.SpectatorState → ℤ) :
    SignedAgreement (h.plug (siteSourceMatch e t r)) (h.plug (siteTargetMatch e t r))
      (H.map (frontMove e t r F)) (H'.map (backMove e t r G))
      (addDegree H _ a fun i =>
        sweepResolutionExternalGrade false true true r (sourceLabels e t r i))
      (addDegree H _ b fun i =>
        sweepResolutionExternalGrade false false false r (sourceLabels e t r i))
      (addDegree H _ a fun i =>
        sweepResolutionExternalGrade true r true true (targetLabels e t r i))
      (addDegree H _ b fun i =>
        sweepResolutionExternalGrade true r false false (targetLabels e t r i))
      (fun i j =>
        moveSign (sourceLabels e t r (H.localState _ i))
          (targetLabels e t r (H.localState _ j))) :=
  signedAgreement_placed (site_agreement e t F G hF hG hpar) (fun _ _ => moveSign_sq _ _) h a b

end UprightAgreePkg

/-- **Pillar 3 Package (`SiteRowSignedAgreementPackage`)**:
Bundles the core data and theorems of `SiteComparison`, `PlacedSign`, `RowComparison`, and
`SignedAgreement` for an upright RIII move placed in matched exteriors `(H, H')`. -/
structure SiteRowSignedAgreementPackage [Fintype S] [DecidableEq S]
    {H H' : DiagramContext P k C D} (e : C ≃ Fin 3 ⊕ S) (t : S → Bool) (r : Bool)
    (F : (signedWord (P := P) (k := k) false true true r).complex ⟶
      (signedWord true r true true).complex)
    (G : (signedWord (P := P) (k := k) false false false r).complex ⟶
      (signedWord true r false false).complex)
    (h : H.Match H') {n j : ℕ} (u : H.SpectatorState → Fin (2 * n + 1) → Bool)
    (a b : H.SpectatorState → ℤ) where
  /-- The local three-crossing filtered comparison (`siteComparison`). -/
  siteComp : FilteredComparison
    (M := webs (siteWord (P := P) (k := k) e t false true true r))
    (N := webs (siteWord (P := P) (k := k) e t true r true true))
    (fun i => sweepResolutionExternalGrade false true true r (sourceLabels e t r i))
    (fun i => sweepResolutionExternalGrade false false false r (sourceLabels e t r i))
    (fun i => sweepResolutionExternalGrade true r true true (targetLabels e t r i))
    (fun i => sweepResolutionExternalGrade true r false false (targetLabels e t r i))
  /-- The placed row filtered comparison (`rowComparison`). -/
  rowComp : FilteredComparison
    (M := webs (H.plug (siteWord (P := P) (k := k) e t false true true r)))
    (N := webs (H.plug (siteWord (P := P) (k := k) e t true r true true)))
    (addDegree H _ a fun i =>
      sweepResolutionExternalGrade false true true r (sourceLabels e t r i))
    (addDegree H _ b fun i =>
      sweepResolutionExternalGrade false false false r (sourceLabels e t r i))
    (addDegree H _ a fun i =>
      sweepResolutionExternalGrade true r true true (targetLabels e t r i))
    (addDegree H _ b fun i =>
      sweepResolutionExternalGrade true r false false (targetLabels e t r i))
  /-- Site comparison front map is `frontMove`. -/
  siteComp_front : siteComp.front = FoamCat.forgetDegree.mapMat_.map (frontMove e t r F).f
  /-- Row comparison front map is the placed `frontMove`. -/
  rowComp_front : rowComp.front =
    FoamCat.forgetDegree.mapMat_.map (H.map (frontMove e t r F)).f
  /-- Row comparison back map is `alternatingSign` of the placed `backMove` pullback. -/
  rowComp_back : rowComp.back =
    alternatingSign (M := webs (H.plug (siteWord e t false true true r)))
      (N := webs (H.plug (siteWord e t true r true true)))
      (rowSourceState e t u j) (rowTargetState e t u j)
      ((h.plug (siteSourceMatch e t r)).pullback (h.plug (siteTargetMatch e t r))
        (H'.map (backMove e t r G)).f)
  /-- Site-level `SignedAgreement` with `moveSign`. -/
  siteAgree : SignedAgreement (siteSourceMatch e t r) (siteTargetMatch e t r)
    (frontMove e t r F) (backMove e t r G)
    (fun i => sweepResolutionExternalGrade false true true r (sourceLabels e t r i))
    (fun i => sweepResolutionExternalGrade false false false r (sourceLabels e t r i))
    (fun i => sweepResolutionExternalGrade true r true true (targetLabels e t r i))
    (fun i => sweepResolutionExternalGrade true r false false (targetLabels e t r i))
    (fun i j => moveSign (sourceLabels e t r i) (targetLabels e t r j))
  /-- Placed row-level `SignedAgreement` with `moveSign`. -/
  rowAgree : SignedAgreement (h.plug (siteSourceMatch e t r)) (h.plug (siteTargetMatch e t r))
    (H.map (frontMove e t r F)) (H'.map (backMove e t r G))
    (addDegree H _ a fun i =>
      sweepResolutionExternalGrade false true true r (sourceLabels e t r i))
    (addDegree H _ b fun i =>
      sweepResolutionExternalGrade false false false r (sourceLabels e t r i))
    (addDegree H _ a fun i =>
      sweepResolutionExternalGrade true r true true (targetLabels e t r i))
    (addDegree H _ b fun i =>
      sweepResolutionExternalGrade true r false false (targetLabels e t r i))
    (fun i j =>
      moveSign (sourceLabels e t r (H.localState _ i))
        (targetLabels e t r (H.localState _ j)))
  /-- Front and back external-degree equalities coincide on all resolution pairs. -/
  grade_equiv : ∀ x y : SweepResolution,
    sweepResolutionExternalGrade false true true r x =
      sweepResolutionExternalGrade true r true true y ↔
        sweepResolutionExternalGrade false false false r x =
          sweepResolutionExternalGrade true r false false y

/-- Canonical constructor for `SiteRowSignedAgreementPackage`. -/
def siteRowSignedAgreementPackage [Fintype S] [DecidableEq S]
    {H H' : DiagramContext P k C D} (e : C ≃ Fin 3 ⊕ S) (t : S → Bool) {r : Bool}
    (F : (signedWord (P := P) (k := k) false true true r).complex ⟶
      (signedWord true r true true).complex)
    (G : (signedWord (P := P) (k := k) false false false r).complex ⟶
      (signedWord true r false false).complex)
    (hF : Filtered (sweepExternalDegree false true true r ∘ (signedIndex false true true r).symm)
      (sweepExternalDegree true r true true ∘ (signedIndex true r true true).symm) F.f)
    (hG : Filtered
      (sweepExternalDegree false false false r ∘ (signedIndex false false false r).symm)
      (sweepExternalDegree true r false false ∘ (signedIndex true r false false).symm) G.f)
    (hpar : sweepResolutionEntry true r F ((false, false), false) ((false, false), false) =
      sweepResolutionEntry false r G ((false, false), false) ((false, false), false))
    (h : H.Match H') {n j : ℕ} (hj : j < 2 * n)
    (u : H.SpectatorState → Fin (2 * n + 1) → Bool) (a b : H.SpectatorState → ℤ) :
    SiteRowSignedAgreementPackage (P := P) (k := k) e t r F G h (j := j) u a b where
  siteComp := siteComparison e t F G hF hG hpar
  rowComp := rowComparison e t F G hF hG hpar h hj u a b
  siteComp_front := siteComparison_front e t F G hF hG hpar
  rowComp_front := rowComparison_front_eq e t F G hF hG hpar h hj u a b
  rowComp_back := rowComparison_back_eq e t F G hF hG hpar h hj u a b
  siteAgree := site_agreement e t F G hF hG hpar
  rowAgree := row_agreement e t F G hF hG hpar h a b
  grade_equiv := degree_front_iff_degree_back r

end SignedAgreementCalculus

end SiteRowSignedAgreement

/-!
### Section 4: Reverse Moves, Mirror-Transpose Duality, 180°-Turned Stacks & Turned Row Comparisons
-/

section ReverseTurnedRow

/-! #### 4.1 Mirror-transpose involution, `reverseSign` algebra, and forward↔reverse duality
(`ReverseMove`, `ReverseSign`) -/

section ReverseMoveAndSign

/-- Mirroring `first p` twice is the identity diagram. -/
theorem mirror_first_involutive {R : Type} [CommRing R] {P : Pigments R} {k : Type} (p : Bool) :
    (first (P := P) (k := k) p).mirror.mirror = first p := by
  rw [mirror_first, mirror_first, Bool.not_not]

/-- Mirroring `second p` twice is the identity diagram. -/
theorem mirror_second_involutive {R : Type} [CommRing R] {P : Pigments R} {k : Type} (p : Bool) :
    (second (P := P) (k := k) p).mirror.mirror = second p := by
  rw [mirror_second, mirror_second, Bool.not_not]

/-- Mirroring `signedWord w p q r` twice is the identity diagram. -/
theorem mirror_signedWord_involutive {R : Type} [CommRing R] {P : Pigments R} {k : Type}
    (w p q r : Bool) :
    (signedWord (P := P) (k := k) w p q r).mirror.mirror = signedWord w p q r := by
  rw [mirror_signedWord, mirror_signedWord, Bool.not_not, Bool.not_not, Bool.not_not]

/-- `reverseSign y x` is either `1` or `-1`. -/
theorem reverseSign_eq_one_or_neg_one (y x : SweepResolution) :
    reverseSign y x = 1 ∨ reverseSign y x = -1 := by
  obtain ⟨⟨a, b⟩, c⟩ := x; obtain ⟨⟨a', b'⟩, c'⟩ := y
  cases a <;> cases b' <;> simp [reverseSign, riiSign]

/-- `reverseSign y x` is always nonzero. -/
theorem reverseSign_ne_zero (y x : SweepResolution) : reverseSign y x ≠ 0 := by
  rcases reverseSign_eq_one_or_neg_one y x with h | h <;> simp [h]

/-- `reverseSign y x` is always a unit in `ℤ`. -/
theorem isUnit_reverseSign (y x : SweepResolution) : IsUnit (reverseSign y x) :=
  ⟨⟨reverseSign y x, reverseSign y x, reverseSign_sq y x, reverseSign_sq y x⟩, rfl⟩

/-- Left cancellation of `reverseSign y x`. -/
theorem reverseSign_mul_cancel_left (y x : SweepResolution) (z : ℤ) :
    reverseSign y x * (reverseSign y x * z) = z := by rw [← mul_assoc, reverseSign_sq, one_mul]

/-- At the parallel resolutions, `reverseSign` equals `1`. -/
theorem reverseSign_parallel (r₁ r₂ : Bool) :
    reverseSign ((r₁, false), false) ((false, false), r₂) = 1 := by simp [reverseSign, riiSign]

/-- `reverseSign y x` coincides unconditionally with `sweepExternalPhase (R := ℤ) x y`. -/
theorem reverseSign_eq_sweepExternalPhase (y x : SweepResolution) :
    reverseSign y x = sweepExternalPhase (R := ℤ) x y := rfl

/-- On equal-turnback pairs, `reverseSign y x` coincides with `moveSign x y`. -/
theorem reverseSign_eq_moveSign {x y : SweepResolution}
    (h : x.1.1.toNat + x.1.2.toNat = y.1.2.toNat + y.2.toNat) :
    reverseSign y x = moveSign x y := (moveSign_eq_sweepExternalPhase h).symm

variable {R : Type} [CommRing R] {P : Pigments R} {k : Type} [CommRing k] [Algebra k R]
  [Invertible (2 : R)]

/-- `wordTranspose` and `reverseTranspose` are left/right inverses on `212 → 121` chain maps. -/
theorem wordTranspose_reverseTranspose {s r : Bool}
    (F : (signedWord (P := P) (k := k) false (!s) (!s) (!r)).complex ⟶
      (signedWord true (!r) (!s) (!s)).complex) :
    wordTranspose (reverseTranspose F) = F := by
  apply Cx.hom_ext; funext i j
  obtain ⟨x, rfl⟩ := (sweepResolutionIndex_bijective false (!s) (!s) (!r)).surjective i
  obtain ⟨y, rfl⟩ := (sweepResolutionIndex_bijective true (!r) (!s) (!s)).surjective j
  apply FoamCat.hom_ext; funext σ τ
  have h := congrFun₂ (wordTranspose_entry (reverseTranspose F) x y)
    (σ ∘ (Equiv.cast (congrArg FoamCat.E
      (sweepResolutionIndex_obj (P := P) (k := k) false (!s) (!s) (!r) x))).symm)
    (τ ∘ (Equiv.cast (congrArg FoamCat.E
      (sweepResolutionIndex_obj (P := P) (k := k) true (!r) (!s) (!s) y))).symm)
  rw [reverseTranspose_entry, Matrix.transpose_transpose] at h
  simpa only [sweepResolutionEntry, Function.comp_assoc, Equiv.symm_comp_self,
    Function.comp_id] using h

/-- `reverseTranspose` and `wordTranspose` are left/right inverses on `121 → 212` chain maps. -/
theorem reverseTranspose_wordTranspose {s r : Bool}
    (F : (signedWord (P := P) (k := k) true r s s).complex ⟶
      (signedWord false s s r).complex) :
    reverseTranspose (wordTranspose F) = F := by
  apply Cx.hom_ext; funext i j
  obtain ⟨y, rfl⟩ := (sweepResolutionIndex_bijective true r s s).surjective i
  obtain ⟨x, rfl⟩ := (sweepResolutionIndex_bijective false s s r).surjective j
  apply FoamCat.hom_ext; funext σ τ
  have h := congrFun₂ (reverseTranspose_entry (wordTranspose F) x y)
    (σ ∘ (Equiv.cast (congrArg FoamCat.E
      (sweepResolutionIndex_obj (P := P) (k := k) true r s s y))).symm)
    (τ ∘ (Equiv.cast (congrArg FoamCat.E
      (sweepResolutionIndex_obj (P := P) (k := k) false s s r x))).symm)
  rw [wordTranspose_entry, Matrix.transpose_transpose] at h
  simpa only [reverseEntry, Function.comp_assoc, Equiv.symm_comp_self, Function.comp_id] using h

/-- `wordTranspose` is injective. -/
theorem wordTranspose_injective {s r : Bool} :
    Function.Injective (wordTranspose (P := P) (k := k) (s := s) (r := r)) := fun _ _ h => by
  have := congrArg reverseTranspose h
  rwa [reverseTranspose_wordTranspose, reverseTranspose_wordTranspose] at this

/-- `reverseTranspose` is injective. -/
theorem reverseTranspose_injective {s r : Bool} :
    Function.Injective (reverseTranspose (P := P) (k := k) (s := s) (r := r)) := fun _ _ h => by
  have := congrArg wordTranspose h
  rwa [wordTranspose_reverseTranspose, wordTranspose_reverseTranspose] at this

/-- `wordTranspose` preserves and reflects external filtration (two-way equivalence). -/
theorem wordTranspose_filtered_iff {s r : Bool}
    (F : (signedWord (P := P) (k := k) true r s s).complex ⟶
      (signedWord false s s r).complex) :
    Filtered (sweepExternalDegree false (!s) (!s) (!r) ∘ (signedIndex false (!s) (!s) (!r)).symm)
        (sweepExternalDegree true (!r) (!s) (!s) ∘ (signedIndex true (!r) (!s) (!s)).symm)
        (wordTranspose F).f ↔
      Filtered (sweepExternalDegree true r s s ∘ (signedIndex true r s s).symm)
        (sweepExternalDegree false s s r ∘ (signedIndex false s s r).symm) F.f :=
  ⟨fun h => reverseTranspose_wordTranspose F ▸ reverseTranspose_filtered h,
   wordTranspose_filtered⟩

/-- `reverseTranspose` preserves and reflects external filtration (two-way equivalence). -/
theorem reverseTranspose_filtered_iff {s r : Bool}
    (F : (signedWord (P := P) (k := k) false (!s) (!s) (!r)).complex ⟶
      (signedWord true (!r) (!s) (!s)).complex) :
    Filtered (sweepExternalDegree true r s s ∘ (signedIndex true r s s).symm)
        (sweepExternalDegree false s s r ∘ (signedIndex false s s r).symm)
        (reverseTranspose F).f ↔
      Filtered (sweepExternalDegree false (!s) (!s) (!r) ∘ (signedIndex false (!s) (!s) (!r)).symm)
        (sweepExternalDegree true (!r) (!s) (!s) ∘ (signedIndex true (!r) (!s) (!s)).symm) F.f :=
  ⟨fun h => wordTranspose_reverseTranspose F ▸ wordTranspose_filtered h,
   reverseTranspose_filtered⟩

/-- `leftLabels r` is bijective. -/
theorem leftLabels_bijective (r : Bool) : Function.Bijective (leftLabels (P := P) (k := k) r) :=
  (sweepResolutionEquiv true r true true).symm.bijective

/-- `rightLabels r` is bijective. -/
theorem rightLabels_bijective (r : Bool) : Function.Bijective (rightLabels (P := P) (k := k) r) :=
  (sweepResolutionEquiv false true true r).symm.bijective

/-- `leftLabels r` inverts `sweepResolutionIndex true r true true`. -/
theorem leftLabels_sweepResolutionIndex (r : Bool) (x : SweepResolution) :
    leftLabels (P := P) (k := k) r (sweepResolutionIndex true r true true x) = x :=
  (sweepResolutionEquiv true r true true).symm_apply_apply x

/-- `rightLabels r` inverts `sweepResolutionIndex false true true r`. -/
theorem rightLabels_sweepResolutionIndex (r : Bool) (x : SweepResolution) :
    rightLabels (P := P) (k := k) r (sweepResolutionIndex false true true r x) = x :=
  (sweepResolutionEquiv false true true r).symm_apply_apply x

/-- **Forward-to-Reverse Mirror Duality (`reverse_agreement_of_forward`)**:
Applying `reverseTranspose` to any filtered pair of forward `212 → 121` maps (swapping front and
back signs and flipping `r`) yields a `SignedAgreement` for the reverse `121 → 212` move. -/
theorem reverse_agreement_of_forward (r : Bool)
    (F' : (signedWord (P := P) (k := k) false false false (!r)).complex ⟶
      (signedWord true (!r) false false).complex)
    (G' : (signedWord (P := P) (k := k) false true true (!r)).complex ⟶
      (signedWord true (!r) true true).complex)
    (hF' : Filtered
      (sweepExternalDegree false false false (!r) ∘ (signedIndex false false false (!r)).symm)
      (sweepExternalDegree true (!r) false false ∘ (signedIndex true (!r) false false).symm) F'.f)
    (hG' : Filtered
      (sweepExternalDegree false true true (!r) ∘ (signedIndex false true true (!r)).symm)
      (sweepExternalDegree true (!r) true true ∘ (signedIndex true (!r) true true).symm) G'.f)
    (hpar : sweepResolutionEntry false (!r) F' ((false, false), false) ((false, false), false) =
      sweepResolutionEntry true (!r) G' ((false, false), false) ((false, false), false)) :
    SignedAgreement (signedWordMatch true r true true r false false)
      (signedWordMatch false true true r false false r)
      (reverseTranspose (s := true) (r := r) F') (reverseTranspose (s := false) (r := r) G')
      (fun i => sweepResolutionExternalGrade true r true true (leftLabels r i))
      (fun i => sweepResolutionExternalGrade true r false false (leftLabels r i))
      (fun i => sweepResolutionExternalGrade false true true r (rightLabels r i))
      (fun i => sweepResolutionExternalGrade false false false r (rightLabels r i))
      (fun i j => reverseSign (leftLabels r i) (rightLabels r j)) := by
  refine reverse_agreement (reverseTranspose_filtered hF') (reverseTranspose_filtered hG') ?_
  rw [reverseTranspose_entry, reverseTranspose_entry]; exact congrArg Matrix.transpose hpar

end ReverseMoveAndSign

/-! #### 4.2 180° layer turns, turned three-crossing stacks, and `turnedRowComparison`
(`TurnThree`, `TurnedRow`) -/

section TurnThreeAndTurnedRow

variable {R : Type} [CommRing R] {P : Pigments R} {k : Type} [CommRing k] [Algebra k R]
  [Invertible (2 : R)] {C D S : Type}

/-- Inverse of `turn s A B` has the same entries at matched resolutions. -/
theorem turn_inv_sameEntries (s : C → Bool) {A A' B B' : Diagram P k C}
    (a : A.Match A') (b : B.Match B') (ha : a.SameParity) (hb : b.SameParity) :
    SameEntries (stackMatch (fun c => !s c) b a) (stackMatch s a b)
      (turn s A B).inv.f (turn s A' B').inv.f :=
  (turn_sameEntries s a b ha hb).inv

/-- Inverse of `turn s A B` preserves the swapped resolutions of both diagrams. -/
theorem turn_inv_preserves (s : C → Bool) (A B : Diagram P k C) {T : Type*}
    (g : A.complex.X.ι × B.complex.X.ι → T) :
    Preserves (fun i : B.complex.X.ι × A.complex.X.ι => g (i.2, i.1)) g (turn s A B).inv.f :=
  preserves_cx_iso_inv (turn s A B) (turn_preserves s A B g)

/-- Inverse of `turnThree` has the same entries at matched resolutions. -/
theorem turnThree_inv_sameEntries (s : C → Bool) {A₁ A₂ A₃ A₁' A₂' A₃' : Diagram P k C}
    (a₁ : A₁.Match A₁') (a₂ : A₂.Match A₂') (a₃ : A₃.Match A₃')
    (h₁ : a₁.SameParity) (h₂ : a₂.SameParity) (h₃ : a₃.SameParity) :
    SameEntries (stackMatch (fun c => !s c) (stackMatch (fun c => !s c) a₁ a₂) a₃)
      (stackMatch s (stackMatch s a₃ a₂) a₁)
      (turnThree s A₁ A₂ A₃).inv.f (turnThree s A₁' A₂' A₃').inv.f :=
  (turnThree_sameEntries s a₁ a₂ a₃ h₁ h₂ h₃).inv

/-- Inverse of `turnThree` preserves the reversed resolutions of all three layers. -/
theorem turnThree_inv_preserves (s : C → Bool) (A₁ A₂ A₃ : Diagram P k C) {T : Type*}
    (g : (A₁.complex.X.ι × A₂.complex.X.ι) × A₃.complex.X.ι → T) :
    Preserves g (fun i : (A₃.complex.X.ι × A₂.complex.X.ι) × A₁.complex.X.ι =>
      g ((i.2, i.1.2), i.1.1)) (turnThree s A₁ A₂ A₃).inv.f :=
  preserves_cx_iso_inv (turnThree s A₁ A₂ A₃) (turnThree_preserves s A₁ A₂ A₃ g)

/-- `turnedSides` flips `localTop` on the three local strands and keeps `t` on spectators. -/
theorem turnedSides_eval (e : C ≃ Fin 3 ⊕ S) (t : S → Bool) :
    (∀ c : Fin 3, turnedSides e t (e.symm (Sum.inl c)) = !localTop c) ∧
      (∀ s : S, turnedSides e t (e.symm (Sum.inr s)) = t s) :=
  ⟨fun c => by simp [turnedSides], fun s => by simp [turnedSides]⟩

variable [Fintype S] [DecidableEq S]

/-- Inverse of `turnedStack` has the same entries at matched resolutions. -/
theorem turnedStack_inv_sameEntries (e : C ≃ Fin 3 ⊕ S) (t : S → Bool)
    {A₁ A₂ A₃ A₁' A₂' A₃' : Diagram P k (Fin 3)} (a₁ : A₁.Match A₁') (a₂ : A₂.Match A₂')
    (a₃ : A₃.Match A₃') (h₁ : a₁.SameParity) (h₂ : a₂.SameParity) (h₃ : a₃.SameParity) :
    SameEntries ((siteContextMatch e).plug (threeMatch (threeMatch a₃ a₂) a₁))
      (stackMatch (turnedSides e t) (stackMatch (turnedSides e t) (besideMatch e a₁)
        (besideMatch e a₂)) (besideMatch e a₃))
      (turnedStack e t A₁ A₂ A₃).inv.f (turnedStack e t A₁' A₂' A₃').inv.f :=
  (turnedStack_sameEntries e t a₁ a₂ a₃ h₁ h₂ h₃).inv

/-- Inverse of `turnedStack` preserves the resolutions of all three diagrams. -/
theorem turnedStack_inv_preserves (e : C ≃ Fin 3 ⊕ S) (t : S → Bool)
    (A₁ A₂ A₃ : Diagram P k (Fin 3)) :
    Preserves (fun i : ((A₃.complex.X.ι × A₂.complex.X.ι) × A₁.complex.X.ι) × Unit => i.1)
      (fun i : ((A₁.complex.X.ι × Unit) × (A₂.complex.X.ι × Unit)) ×
        (A₃.complex.X.ι × Unit) => ((i.2.1, i.1.2.1), i.1.1.1))
      (turnedStack e t A₁ A₂ A₃).inv.f :=
  preserves_cx_iso_inv (turnedStack e t A₁ A₂ A₃) (turnedStack_preserves e t A₁ A₂ A₃)

/-- Inverse of `turnedSourceIso` has the same entries front and back. -/
theorem turnedSourceIso_inv_sameEntries (e : C ≃ Fin 3 ⊕ S) (t : S → Bool) (r : Bool) :
    SameEntries ((siteContextMatch e).plug (signedWordMatch true r true true r false false))
      (turnedSourceMatch (P := P) (k := k) e t r)
      (turnedSourceIso e t true r).inv.f (turnedSourceIso e t false r).inv.f :=
  (turnedSourceIso_sameEntries e t r).inv

/-- Inverse of `turnedTargetIso` has the same entries front and back. -/
theorem turnedTargetIso_inv_sameEntries (e : C ≃ Fin 3 ⊕ S) (t : S → Bool) (r : Bool) :
    SameEntries ((siteContextMatch e).plug (signedWordMatch false true true r false false r))
      (turnedTargetMatch (P := P) (k := k) e t r)
      (turnedTargetIso e t true r).inv.f (turnedTargetIso e t false r).inv.f :=
  (turnedTargetIso_sameEntries e t r).inv

/-- `turnedSourceMatch` keeps arc labels and homological parity. -/
theorem turnedSourceMatch_arcs_parity (e : C ≃ Fin 3 ⊕ S) (t : S → Bool) (r : Bool) :
    KeepsArcs (turnedSourceMatch (P := P) (k := k) e t r) ∧
      (turnedSourceMatch (P := P) (k := k) e t r).SameParity :=
  ⟨keepsArcs_stackMatch _
    (keepsArcs_stackMatch _ (keepsArcs_besideMatch e (keepsArcs_crossingChange_pub true true))
      (keepsArcs_besideMatch e (keepsArcs_crossingChange_pub false true)))
    (keepsArcs_besideMatch e (keepsArcs_refl_pub _)),
   ((besideMatch_sameParity e (crossingChange_sameParity true true)).stack _
     (besideMatch_sameParity e (crossingChange_sameParity false true))).stack _
     (besideMatch_sameParity e (.refl _))⟩

/-- `turnedTargetMatch` keeps arc labels and homological parity. -/
theorem turnedTargetMatch_arcs_parity (e : C ≃ Fin 3 ⊕ S) (t : S → Bool) (r : Bool) :
    KeepsArcs (turnedTargetMatch (P := P) (k := k) e t r) ∧
      (turnedTargetMatch (P := P) (k := k) e t r).SameParity :=
  ⟨keepsArcs_stackMatch _
    (keepsArcs_stackMatch _ (keepsArcs_besideMatch e (keepsArcs_refl_pub _))
      (keepsArcs_besideMatch e (keepsArcs_crossingChange_pub true true)))
    (keepsArcs_besideMatch e (keepsArcs_crossingChange_pub false true)),
   ((besideMatch_sameParity e (.refl _)).stack _
     (besideMatch_sameParity e (crossingChange_sameParity true true))).stack _
     (besideMatch_sameParity e (crossingChange_sameParity false true))⟩

/-- Conjugating `turnedMove` by `turnedSourceIso.inv` and `turnedTargetIso.hom` recovers
`(siteContext e).map F`. -/
theorem turnedMove_unwrap (e : C ≃ Fin 3 ⊕ S) (t : S → Bool) {s r : Bool}
    (F : (signedWord (P := P) (k := k) true r s s).complex ⟶
      (signedWord false s s r).complex) :
    (turnedSourceIso e t s r).inv ≫ turnedMove e t F ≫ (turnedTargetIso e t s r).hom =
      (siteContext e).map F := by
  simp only [turnedMove, Category.assoc, Iso.inv_hom_id, Category.comp_id, Iso.inv_hom_id_assoc]

/-- Pullback of a turned back RIII move to the front resolutions equals the placed back map
conjugated by the front turned cut-change isomorphisms (turned analogue of `pullback_backMove`). -/
theorem pullback_turnedMove (e : C ≃ Fin 3 ⊕ S) (t : S → Bool) (r : Bool)
    (G : (signedWord (P := P) (k := k) true r false false).complex ⟶
      (signedWord false false false r).complex) :
    (turnedSourceMatch e t r).pullback (turnedTargetMatch e t r) (turnedMove e t G).f =
      FoamCat.forgetDegree.mapMat_.map (turnedSourceIso e t true r).hom.f ≫
        ((siteContextMatch e).plug (signedWordMatch true r true true r false false)).pullback
          ((siteContextMatch e).plug (signedWordMatch false true true r false false r))
          ((siteContext e).map G).f ≫
          FoamCat.forgetDegree.mapMat_.map (turnedTargetIso e t true r).inv.f := by
  have h₁ := turnedSourceIso_sameEntries (P := P) (k := k) e t r
  have h₂ := (turnedTargetIso_sameEntries (P := P) (k := k) e t r).inv
  have c₂ := Diagram.Match.pullback_comp
    ((siteContextMatch e).plug (signedWordMatch true r true true r false false))
    ((siteContextMatch e).plug (signedWordMatch false true true r false false r))
    (turnedTargetMatch e t r) ((siteContext e).map G).f (turnedTargetIso e t false r).inv.f
  have c₁ := Diagram.Match.pullback_comp (turnedSourceMatch e t r)
    ((siteContextMatch e).plug (signedWordMatch true r true true r false false))
    (turnedTargetMatch e t r) (turnedSourceIso e t false r).hom.f
    (((siteContext e).map G).f ≫ (turnedTargetIso e t false r).inv.f)
  exact c₁.symm.trans (congrArg₂ (· ≫ ·) h₁ (c₂.symm.trans (congrArg (_ ≫ ·) h₂)))

/-- Coordinate evaluation of `turnedSourceState` at `j`, `j + 1`, and spectator positions. -/
theorem turnedSourceState_eval {H : DiagramContext P k C D} (e : C ≃ Fin 3 ⊕ S) (t : S → Bool)
    {r : Bool} {n j : ℕ} (hj : j < 2 * n) (u : H.SpectatorState → Fin (2 * n + 1) → Bool)
    (i : (H.plug (turnedWord (P := P) (k := k) e t true true true r)).complex.X.ι) :
    turnedSourceState e t u j i ⟨j, by omega⟩ =
        (turnedSourceLabels e t r (H.localState _ i)).2 ∧
      turnedSourceState e t u j i ⟨j + 1, by omega⟩ =
        (turnedSourceLabels e t r (H.localState _ i)).1.2 ∧
      ∀ idx : Fin (2 * n + 1), idx.val ≠ j → idx.val ≠ j + 1 →
        turnedSourceState e t u j i idx = u (H.spectatorState _ i) idx :=
  insertActive_eval hj _ _ _

/-- Coordinate evaluation of `turnedTargetState` at `j`, `j + 1`, and spectator positions. -/
theorem turnedTargetState_eval {H : DiagramContext P k C D} (e : C ≃ Fin 3 ⊕ S) (t : S → Bool)
    {r : Bool} {n j : ℕ} (hj : j < 2 * n) (u : H.SpectatorState → Fin (2 * n + 1) → Bool)
    (i : (H.plug (turnedWord (P := P) (k := k) e t false r true true)).complex.X.ι) :
    turnedTargetState e t u j i ⟨j, by omega⟩ =
        (turnedTargetLabels e t r (H.localState _ i)).1.2 ∧
      turnedTargetState e t u j i ⟨j + 1, by omega⟩ =
        (turnedTargetLabels e t r (H.localState _ i)).1.1 ∧
      ∀ idx : Fin (2 * n + 1), idx.val ≠ j → idx.val ≠ j + 1 →
        turnedTargetState e t u j i idx = u (H.spectatorState _ i) idx :=
  insertActive_eval hj _ _ _

/-- Matching spectator states and equal local external degree yield an `IsR3Move` between
`turnedSourceState` and `turnedTargetState`. -/
theorem turned_row_isR3Move {H : DiagramContext P k C D} (e : C ≃ Fin 3 ⊕ S) (t : S → Bool)
    {r : Bool} {n j : ℕ} (hj : j < 2 * n) (u : H.SpectatorState → Fin (2 * n + 1) → Bool)
    {i : (H.plug (turnedWord (P := P) (k := k) e t true true true r)).complex.X.ι}
    {l : (H.plug (turnedWord (P := P) (k := k) e t false r true true)).complex.X.ι}
    (hs : H.spectatorState _ i = H.spectatorState _ l)
    (hd : sweepResolutionExternalGrade true r false false
        (turnedSourceLabels e t r (H.localState _ i)) =
      sweepResolutionExternalGrade false false false r
        (turnedTargetLabels e t r (H.localState _ l))) :
    IsR3Move j (turnedSourceState e t u j i) (turnedTargetState e t u j l) := by
  refine ⟨hj, fun idx h₁ h₂ => ?_, ?_⟩
  · rw [(turnedSourceState_eval e t hj u i).2.2 idx h₁ h₂,
      (turnedTargetState_eval e t hj u l).2.2 idx h₁ h₂, hs]
  · unfold turnedSourceState turnedTargetState
    rw [(turnbackAt_insertActive_pair hj _ _ _).1, (turnbackAt_insertActive_pair hj _ _ _).2,
      (turnbackAt_insertActive_pair hj _ _ _).1, (turnbackAt_insertActive_pair hj _ _ _).2]
    have htb := turnbacks_eq_of_degree r _ _ hd.symm
    omega

section TurnedCompProj
variable {H H' : DiagramContext P k C D} (e : C ≃ Fin 3 ⊕ S) (t : S → Bool) {r : Bool}
  {n j : ℕ} (u : H.SpectatorState → Fin (2 * n + 1) → Bool)
  {F : (signedWord (P := P) (k := k) true r true true).complex ⟶
    (signedWord false true true r).complex}
  {G : (signedWord (P := P) (k := k) true r false false).complex ⟶
    (signedWord false false false r).complex}
  (hF : Filtered (sweepExternalDegree true r true true ∘ (signedIndex true r true true).symm)
    (sweepExternalDegree false true true r ∘ (signedIndex false true true r).symm) F.f)
  (hG : Filtered
    (sweepExternalDegree true r false false ∘ (signedIndex true r false false).symm)
    (sweepExternalDegree false false false r ∘ (signedIndex false false false r).symm) G.f)
  (hpar : reverseEntry true r F ((false, false), false) ((false, false), false) =
    reverseEntry false r G ((false, false), false) ((false, false), false))
  (h : H.Match H') (hj : j < 2 * n) (a b : H.SpectatorState → ℤ)

/-- Explicit front-map formula for `turnedRowComparison`. -/
theorem turnedRowComparison_front_eq :
    (turnedRowComparison e t u hF hG hpar h hj a b).front =
      FoamCat.forgetDegree.mapMat_.map (H.map (turnedMove e t F)).f :=
  rfl

/-- Explicit back-map formula for `turnedRowComparison`. -/
theorem turnedRowComparison_back_eq :
    (turnedRowComparison e t u hF hG hpar h hj a b).back =
      alternatingSign (M := webs (H.plug (turnedWord e t true true true r)))
        (N := webs (H.plug (turnedWord e t false r true true)))
        (turnedSourceState e t u j) (turnedTargetState e t u j)
        ((h.plug (turnedSourceMatch e t r)).pullback (h.plug (turnedTargetMatch e t r))
          (H'.map (turnedMove e t G)).f) :=
  rfl

include hF hG hpar hj in
/-- Direct palindromic sandwich equality for a single turned `turnedRowComparison`. -/
theorem turnedRowComparison_sandwich_eq {V W : Mat_ (SupportedCat P k D)}
    (ent : V ⟶ webs (H.plug (turnedWord (P := P) (k := k) e t true true true r)))
    (ext : webs (H.plug (turnedWord (P := P) (k := k) e t false r true true)) ⟶ W)
    (hent : ∀ i l, ent i l ≠ 0 →
      addDegree H _ a (fun x => sweepResolutionExternalGrade true r true true
        (turnedSourceLabels e t r x)) l = 0 ∧
      addDegree H _ b (fun x => sweepResolutionExternalGrade true r false false
        (turnedSourceLabels e t r x)) l = 0)
    (hext : ∀ l m, ext l m ≠ 0 →
      addDegree H _ a (fun x => sweepResolutionExternalGrade false true true r
        (turnedTargetLabels e t r x)) l = 0 ∧
      addDegree H _ b (fun x => sweepResolutionExternalGrade false false false r
        (turnedTargetLabels e t r x)) l = 0)
    (hent' : ∀ i l, ent i l ≠ 0 → Palindromic (turnedSourceState e t u j l))
    (hext' : ∀ l m, ext l m ≠ 0 → Palindromic (turnedTargetState e t u j l))
    (hstate : Preserves
      (M := webs (H.plug (turnedWord (P := P) (k := k) e t true true true r)))
      (N := webs (H.plug (turnedWord (P := P) (k := k) e t false r true true)))
      (fun i => firstHalf (turnedSourceState e t u j i))
      (fun l => firstHalf (turnedTargetState e t u j l))
      (FoamCat.forgetDegree.mapMat_.map (H.map (turnedMove e t F)).f)) :
    (ent ≫ FoamCat.forgetDegree.mapMat_.map (H.map (turnedMove e t F)).f) ≫ ext =
      (ent ≫ (h.plug (turnedSourceMatch e t r)).pullback (h.plug (turnedTargetMatch e t r))
        (H'.map (turnedMove e t G)).f) ≫ ext :=
  sweep_sandwich_eq (turnedRowComparison e t u hF hG hpar h hj a b)
    ((h.plug (turnedSourceMatch e t r)).pullback (h.plug (turnedTargetMatch e t r))
      (H'.map (turnedMove e t G)).f)
    ent ext (turnedSourceState e t u j) (turnedTargetState e t u j)
    (turnedRowComparison_back_eq e t u hF hG hpar h hj a b)
    hent hext hent' hext' hstate

end TurnedCompProj

/-- **Pillar 4 Package (`ReverseTurnedRowPackage`)**:
Bundles the reverse-move, mirror-transpose involution, `reverseSign`, `turnThree`, and
`turnedRowComparison` data and invariants unifying `ReverseMove`, `ReverseSign`, `TurnThree`,
and `TurnedRow`. -/
structure ReverseTurnedRowPackage {H H' : DiagramContext P k C D}
    (e : C ≃ Fin 3 ⊕ S) (t : S → Bool) (r : Bool)
    (F : (signedWord (P := P) (k := k) true r true true).complex ⟶
      (signedWord false true true r).complex)
    (G : (signedWord (P := P) (k := k) true r false false).complex ⟶
      (signedWord false false false r).complex)
    (h : H.Match H') {n j : ℕ} (u : H.SpectatorState → Fin (2 * n + 1) → Bool)
    (a b : H.SpectatorState → ℤ) where
  /-- The turned row filtered comparison (`turnedRowComparison`). -/
  turnedComp : FilteredComparison
    (M := webs (H.plug (turnedWord (P := P) (k := k) e t true true true r)))
    (N := webs (H.plug (turnedWord (P := P) (k := k) e t false r true true)))
    (addDegree H _ a fun i =>
      sweepResolutionExternalGrade true r true true (turnedSourceLabels e t r i))
    (addDegree H _ b fun i =>
      sweepResolutionExternalGrade true r false false (turnedSourceLabels e t r i))
    (addDegree H _ a fun i =>
      sweepResolutionExternalGrade false true true r (turnedTargetLabels e t r i))
    (addDegree H _ b fun i =>
      sweepResolutionExternalGrade false false false r (turnedTargetLabels e t r i))
  /-- Exact mirror-transpose round-trip involution on `F` and `G`. -/
  transpose_involution :
    reverseTranspose (wordTranspose F) = F ∧ reverseTranspose (wordTranspose G) = G
  /-- Reverse local `SignedAgreement` from `121` to `212`. -/
  reverseAgree : SignedAgreement (signedWordMatch true r true true r false false)
    (signedWordMatch false true true r false false r) F G
    (fun i => sweepResolutionExternalGrade true r true true (leftLabels r i))
    (fun i => sweepResolutionExternalGrade true r false false (leftLabels r i))
    (fun i => sweepResolutionExternalGrade false true true r (rightLabels r i))
    (fun i => sweepResolutionExternalGrade false false false r (rightLabels r i))
    (fun i j => reverseSign (leftLabels r i) (rightLabels r j))
  /-- Turned-position `SignedAgreement` after 180° layer reversal. -/
  turnedAgree : SignedAgreement (turnedSourceMatch e t r) (turnedTargetMatch e t r)
    (turnedMove e t F) (turnedMove e t G)
    (fun i => sweepResolutionExternalGrade true r true true (turnedSourceLabels e t r i))
    (fun i => sweepResolutionExternalGrade true r false false (turnedSourceLabels e t r i))
    (fun i => sweepResolutionExternalGrade false true true r (turnedTargetLabels e t r i))
    (fun i => sweepResolutionExternalGrade false false false r (turnedTargetLabels e t r i))
    (fun i j => reverseSign (turnedSourceLabels e t r i) (turnedTargetLabels e t r j))
  /-- Turned cut-change `SameEntries` in both directions. -/
  turned_same_entries :
    SameEntries (turnedSourceMatch (P := P) (k := k) e t r)
      ((siteContextMatch e).plug (signedWordMatch true r true true r false false))
      (turnedSourceIso e t true r).hom.f (turnedSourceIso e t false r).hom.f ∧
    SameEntries (turnedTargetMatch (P := P) (k := k) e t r)
      ((siteContextMatch e).plug (signedWordMatch false true true r false false r))
      (turnedTargetIso e t true r).hom.f (turnedTargetIso e t false r).hom.f
  /-- Turned row comparison front map is the placed `turnedMove F`. -/
  turnedComp_front : turnedComp.front =
    FoamCat.forgetDegree.mapMat_.map (H.map (turnedMove e t F)).f
  /-- Turned row comparison back map is `alternatingSign` of the placed `turnedMove G` pullback. -/
  turnedComp_back : turnedComp.back =
    alternatingSign (M := webs (H.plug (turnedWord e t true true true r)))
      (N := webs (H.plug (turnedWord e t false r true true)))
      (turnedSourceState e t u j) (turnedTargetState e t u j)
      ((h.plug (turnedSourceMatch e t r)).pullback (h.plug (turnedTargetMatch e t r))
        (H'.map (turnedMove e t G)).f)
  /-- Pullback formula for `turnedMove G`. -/
  turned_pullback :
    (turnedSourceMatch e t r).pullback (turnedTargetMatch e t r) (turnedMove e t G).f =
      FoamCat.forgetDegree.mapMat_.map (turnedSourceIso e t true r).hom.f ≫
        ((siteContextMatch e).plug (signedWordMatch true r true true r false false)).pullback
          ((siteContextMatch e).plug (signedWordMatch false true true r false false r))
          ((siteContext e).map G).f ≫
          FoamCat.forgetDegree.mapMat_.map (turnedTargetIso e t true r).inv.f

/-- Canonical constructor for `ReverseTurnedRowPackage`. -/
def reverseTurnedRowPackage {H H' : DiagramContext P k C D}
    (e : C ≃ Fin 3 ⊕ S) (t : S → Bool) {r : Bool}
    (F : (signedWord (P := P) (k := k) true r true true).complex ⟶
      (signedWord false true true r).complex)
    (G : (signedWord (P := P) (k := k) true r false false).complex ⟶
      (signedWord false false false r).complex)
    (hF : Filtered (sweepExternalDegree true r true true ∘ (signedIndex true r true true).symm)
      (sweepExternalDegree false true true r ∘ (signedIndex false true true r).symm) F.f)
    (hG : Filtered
      (sweepExternalDegree true r false false ∘ (signedIndex true r false false).symm)
      (sweepExternalDegree false false false r ∘ (signedIndex false false false r).symm) G.f)
    (hpar : reverseEntry true r F ((false, false), false) ((false, false), false) =
      reverseEntry false r G ((false, false), false) ((false, false), false))
    (h : H.Match H') {n j : ℕ} (hj : j < 2 * n)
    (u : H.SpectatorState → Fin (2 * n + 1) → Bool) (a b : H.SpectatorState → ℤ) :
    ReverseTurnedRowPackage (P := P) (k := k) e t r F G h (j := j) u a b where
  turnedComp := turnedRowComparison e t u hF hG hpar h hj a b
  transpose_involution := ⟨reverseTranspose_wordTranspose F, reverseTranspose_wordTranspose G⟩
  reverseAgree := reverse_agreement hF hG hpar
  turnedAgree := turned_agreement e t hF hG hpar
  turned_same_entries := ⟨turnedSourceIso_sameEntries e t r, turnedTargetIso_sameEntries e t r⟩
  turnedComp_front := turnedRowComparison_front_eq e t u hF hG hpar h hj a b
  turnedComp_back := turnedRowComparison_back_eq e t u hF hG hpar h hj a b
  turned_pullback := pullback_turnedMove e t r G

end TurnThreeAndTurnedRow

end ReverseTurnedRow

/-!
### Section 5: Master Sweep-Around Row, Turn & Sign Coherence Assembly
-/

section MasterAssembly

variable {R : Type} [CommRing R] {P : Pigments R} {k : Type} [CommRing k] [Algebra k R]
  [Invertible (2 : R)]

/-- **Master Bridge Theorem 1 (`siteMove_alternating_rowComparison_bridge`)**:
Unifies Pillars 1–3 (`ThreeCrossings`, `WordMatch`, `SiteMove`, `SiteState`, `AlternatingState`,
`StateConjugation`, `LabelScale`, `SiteComparison`, `PlacedSign`, `RowComparison`,
`SignedAgreement`), delivering simultaneously:
1. Crossing-change match identities `sourceMatch_eq` / `targetMatch_eq` and `pullback_backMove`,
2. Exact `siteComparison` and `rowComparison` front/back formulas with `alternatingSign` =
   `labelScale`,
3. Both site-level and matched-exterior row-level `SignedAgreement`, and
4. Uniform `alternatingCount ≤ n` bounds on `rowSourceState` and `rowTargetState`. -/
theorem siteMove_alternating_rowComparison_bridge {C D S : Type} [Fintype S] [DecidableEq S]
    {H H' : DiagramContext P k C D} (e : C ≃ Fin 3 ⊕ S) (t : S → Bool) {r : Bool}
    (F : (signedWord (P := P) (k := k) false true true r).complex ⟶
      (signedWord true r true true).complex)
    (G : (signedWord (P := P) (k := k) false false false r).complex ⟶
      (signedWord true r false false).complex)
    (hF : Filtered (sweepExternalDegree false true true r ∘ (signedIndex false true true r).symm)
      (sweepExternalDegree true r true true ∘ (signedIndex true r true true).symm) F.f)
    (hG : Filtered
      (sweepExternalDegree false false false r ∘ (signedIndex false false false r).symm)
      (sweepExternalDegree true r false false ∘ (signedIndex true r false false).symm) G.f)
    (hpar : sweepResolutionEntry true r F ((false, false), false) ((false, false), false) =
      sweepResolutionEntry false r G ((false, false), false) ((false, false), false))
    (h : H.Match H') {n j : ℕ} (hj : j < 2 * n)
    (u : H.SpectatorState → Fin (2 * n + 1) → Bool) (a b : H.SpectatorState → ℤ) :
    (sourceMatch (P := P) (k := k) r = signedWordMatch false true true r false false r ∧
      targetMatch (P := P) (k := k) r = signedWordMatch true r true true r false false ∧
      (siteSourceMatch e t r).pullback (siteTargetMatch e t r) (backMove e t r G).f =
        FoamCat.forgetDegree.mapMat_.map (sourceIso e t true true r).hom.f ≫
          placedBack (siteContextMatch e) G ≫
            FoamCat.forgetDegree.mapMat_.map (targetIso e t r true true).inv.f) ∧
    ((rowComparison e t F G hF hG hpar h hj u a b).front =
        FoamCat.forgetDegree.mapMat_.map (H.map (frontMove e t r F)).f ∧
      (rowComparison e t F G hF hG hpar h hj u a b).back =
        labelScale (M := webs (H.plug (siteWord e t false true true r)))
          (N := webs (H.plug (siteWord e t true r true true)))
          (rowSourceState e t u j) (rowTargetState e t u j)
          (fun x y => (riiSign (alternatingCount x) : ℤ) * riiSign (alternatingCount y))
          ((h.plug (siteSourceMatch e t r)).pullback (h.plug (siteTargetMatch e t r))
            (H'.map (backMove e t r G)).f)) ∧
    SignedAgreement (h.plug (siteSourceMatch e t r)) (h.plug (siteTargetMatch e t r))
      (H.map (frontMove e t r F)) (H'.map (backMove e t r G))
      (addDegree H _ a fun i =>
        sweepResolutionExternalGrade false true true r (sourceLabels e t r i))
      (addDegree H _ b fun i =>
        sweepResolutionExternalGrade false false false r (sourceLabels e t r i))
      (addDegree H _ a fun i =>
        sweepResolutionExternalGrade true r true true (targetLabels e t r i))
      (addDegree H _ b fun i =>
        sweepResolutionExternalGrade true r false false (targetLabels e t r i))
      (fun i j =>
        moveSign (sourceLabels e t r (H.localState _ i))
          (targetLabels e t r (H.localState _ j))) ∧
    ((∀ i, alternatingCount (rowSourceState (r := r) e t u j i) ≤ n) ∧
      (∀ i, alternatingCount (rowTargetState (r := r) e t u j i) ≤ n)) := by
  let P₁ := threeCrossingSiteStatePackage e t r F G
  let P₃ := siteRowSignedAgreementPackage e t F G hF hG hpar h hj u a b
  exact ⟨⟨P₁.source_match_eq, P₁.target_match_eq, P₁.back_pullback⟩,
    ⟨P₃.rowComp_front, P₃.rowComp_back.trans (alternatingSign_eq_labelScale _ _ _)⟩,
    P₃.rowAgree,
    ⟨fun i => alternatingCount_le _, fun i => alternatingCount_le _⟩⟩

/-- **Master Bridge Theorem 2 (`reverseMove_turnThree_turnedRow_bridge`)**:
Unifies `ReverseMove`, `ReverseSign`, `TurnThree`, `TurnedRow`, `SignedAgreement`, and
`RowComparison`, delivering simultaneously:
1. Exact mirror-transpose involutions `reverseTranspose (wordTranspose F) = F` and
   `reverseTranspose (wordTranspose G) = G`,
2. Equal-grade coincidence `reverseSign y x = moveSign x y`,
3. Turned cut-change `SameEntries` and `pullback_turnedMove`,
4. Both local `reverse_agreement` and turned `turned_agreement`, and
5. Exact `turnedRowComparison` front/back formulas with `alternatingCount ≤ n`. -/
theorem reverseMove_turnThree_turnedRow_bridge {C D S : Type} [Fintype S] [DecidableEq S]
    {H H' : DiagramContext P k C D} (e : C ≃ Fin 3 ⊕ S) (t : S → Bool) {r : Bool}
    (F : (signedWord (P := P) (k := k) true r true true).complex ⟶
      (signedWord false true true r).complex)
    (G : (signedWord (P := P) (k := k) true r false false).complex ⟶
      (signedWord false false false r).complex)
    (hF : Filtered (sweepExternalDegree true r true true ∘ (signedIndex true r true true).symm)
      (sweepExternalDegree false true true r ∘ (signedIndex false true true r).symm) F.f)
    (hG : Filtered
      (sweepExternalDegree true r false false ∘ (signedIndex true r false false).symm)
      (sweepExternalDegree false false false r ∘ (signedIndex false false false r).symm) G.f)
    (hpar : reverseEntry true r F ((false, false), false) ((false, false), false) =
      reverseEntry false r G ((false, false), false) ((false, false), false))
    (h : H.Match H') {n j : ℕ} (hj : j < 2 * n)
    (u : H.SpectatorState → Fin (2 * n + 1) → Bool) (a b : H.SpectatorState → ℤ) :
    (reverseTranspose (wordTranspose F) = F ∧ reverseTranspose (wordTranspose G) = G) ∧
    (∀ x y : SweepResolution, x.1.1.toNat + x.1.2.toNat = y.1.2.toNat + y.2.toNat →
      reverseSign y x = moveSign x y) ∧
    (SameEntries (turnedSourceMatch (P := P) (k := k) e t r)
        ((siteContextMatch e).plug (signedWordMatch true r true true r false false))
        (turnedSourceIso e t true r).hom.f (turnedSourceIso e t false r).hom.f ∧
      SameEntries (turnedTargetMatch (P := P) (k := k) e t r)
        ((siteContextMatch e).plug (signedWordMatch false true true r false false r))
        (turnedTargetIso e t true r).hom.f (turnedTargetIso e t false r).hom.f) ∧
    SignedAgreement (turnedSourceMatch e t r) (turnedTargetMatch e t r)
      (turnedMove e t F) (turnedMove e t G)
      (fun i => sweepResolutionExternalGrade true r true true (turnedSourceLabels e t r i))
      (fun i => sweepResolutionExternalGrade true r false false (turnedSourceLabels e t r i))
      (fun i => sweepResolutionExternalGrade false true true r (turnedTargetLabels e t r i))
      (fun i => sweepResolutionExternalGrade false false false r (turnedTargetLabels e t r i))
      (fun i j => reverseSign (turnedSourceLabels e t r i) (turnedTargetLabels e t r j)) ∧
    ((turnedRowComparison e t u hF hG hpar h hj a b).front =
        FoamCat.forgetDegree.mapMat_.map (H.map (turnedMove e t F)).f ∧
      (∀ i, alternatingCount (turnedSourceState (r := r) e t u j i) ≤ n) ∧
      (∀ i, alternatingCount (turnedTargetState (r := r) e t u j i) ≤ n)) := by
  let P₄ := reverseTurnedRowPackage e t F G hF hG hpar h hj u a b
  exact ⟨P₄.transpose_involution,
    fun _ _ htb => reverseSign_eq_moveSign htb,
    P₄.turned_same_entries,
    P₄.turnedAgree,
    ⟨P₄.turnedComp_front, fun _ => alternatingCount_le _, fun _ => alternatingCount_le _⟩⟩

/-- **Master Bridge Theorem 3 (`upright_turned_row_chain_bridge`)**:
Unifies an upright `rowComparison`, a label-preserving recut transition `uCut`, and a turned
`turnedRowComparison` into a three-stage composite `FilteredComparison` whose interior alternating
signs cancel identically, yielding the palindromic sandwich equality between the unnormalized front
and back three-stage sweep composites. -/
theorem upright_turned_row_chain_bridge {C D S : Type} [Fintype S] [DecidableEq S]
    {H₁ H₁' H₂ H₂' : DiagramContext P k C D}
    (e₁ e₂ : C ≃ Fin 3 ⊕ S) (t₁ t₂ : S → Bool) {r₁ r₂ : Bool}
    (F₁ : (signedWord (P := P) (k := k) false true true r₁).complex ⟶
      (signedWord true r₁ true true).complex)
    (G₁ : (signedWord (P := P) (k := k) false false false r₁).complex ⟶
      (signedWord true r₁ false false).complex)
    (hF₁ : Filtered
      (sweepExternalDegree false true true r₁ ∘ (signedIndex false true true r₁).symm)
      (sweepExternalDegree true r₁ true true ∘ (signedIndex true r₁ true true).symm) F₁.f)
    (hG₁ : Filtered
      (sweepExternalDegree false false false r₁ ∘ (signedIndex false false false r₁).symm)
      (sweepExternalDegree true r₁ false false ∘ (signedIndex true r₁ false false).symm) G₁.f)
    (hpar₁ : sweepResolutionEntry true r₁ F₁ ((false, false), false) ((false, false), false) =
      sweepResolutionEntry false r₁ G₁ ((false, false), false) ((false, false), false))
    (h₁ : H₁.Match H₁') {n j₁ j₂ : ℕ} (hj₁ : j₁ < 2 * n)
    (u₁ : H₁.SpectatorState → Fin (2 * n + 1) → Bool) (a₁ b₁ : H₁.SpectatorState → ℤ)
    (F₂ : (signedWord (P := P) (k := k) true r₂ true true).complex ⟶
      (signedWord false true true r₂).complex)
    (G₂ : (signedWord (P := P) (k := k) true r₂ false false).complex ⟶
      (signedWord false false false r₂).complex)
    (hF₂ : Filtered
      (sweepExternalDegree true r₂ true true ∘ (signedIndex true r₂ true true).symm)
      (sweepExternalDegree false true true r₂ ∘ (signedIndex false true true r₂).symm) F₂.f)
    (hG₂ : Filtered
      (sweepExternalDegree true r₂ false false ∘ (signedIndex true r₂ false false).symm)
      (sweepExternalDegree false false false r₂ ∘ (signedIndex false false false r₂).symm) G₂.f)
    (hpar₂ : reverseEntry true r₂ F₂ ((false, false), false) ((false, false), false) =
      reverseEntry false r₂ G₂ ((false, false), false) ((false, false), false))
    (h₂ : H₂.Match H₂') (hj₂ : j₂ < 2 * n)
    (u₂ : H₂.SpectatorState → Fin (2 * n + 1) → Bool) (a₂ b₂ : H₂.SpectatorState → ℤ)
    (uCut : webs (H₁.plug (siteWord (P := P) (k := k) e₁ t₁ true r₁ true true)) ⟶
      webs (H₂.plug (turnedWord (P := P) (k := k) e₂ t₂ true true true r₂)))
    (huP : Preserves
      (M := webs (H₁.plug (siteWord e₁ t₁ true r₁ true true)))
      (N := webs (H₂.plug (turnedWord e₂ t₂ true true true r₂)))
      (addDegree H₁ _ a₁ fun i =>
        sweepResolutionExternalGrade true r₁ true true (targetLabels e₁ t₁ r₁ i))
      (addDegree H₂ _ a₂ fun i =>
        sweepResolutionExternalGrade true r₂ true true (turnedSourceLabels e₂ t₂ r₂ i)) uCut)
    (huM : Preserves
      (M := webs (H₁.plug (siteWord e₁ t₁ true r₁ true true)))
      (N := webs (H₂.plug (turnedWord e₂ t₂ true true true r₂)))
      (addDegree H₁ _ b₁ fun i =>
        sweepResolutionExternalGrade true r₁ false false (targetLabels e₁ t₁ r₁ i))
      (addDegree H₂ _ b₂ fun i =>
        sweepResolutionExternalGrade true r₂ false false (turnedSourceLabels e₂ t₂ r₂ i)) uCut)
    (huS : Preserves
      (M := webs (H₁.plug (siteWord e₁ t₁ true r₁ true true)))
      (N := webs (H₂.plug (turnedWord e₂ t₂ true true true r₂)))
      (rowTargetState e₁ t₁ u₁ j₁) (turnedSourceState e₂ t₂ u₂ j₂) uCut)
    {V W : Mat_ (SupportedCat P k D)}
    (ent : V ⟶ webs (H₁.plug (siteWord (P := P) (k := k) e₁ t₁ false true true r₁)))
    (ext : webs (H₂.plug (turnedWord (P := P) (k := k) e₂ t₂ false r₂ true true)) ⟶ W)
    (hent : ∀ i l, ent i l ≠ 0 →
      addDegree H₁ _ a₁ (fun x => sweepResolutionExternalGrade false true true r₁
        (sourceLabels e₁ t₁ r₁ x)) l = 0 ∧
      addDegree H₁ _ b₁ (fun x => sweepResolutionExternalGrade false false false r₁
        (sourceLabels e₁ t₁ r₁ x)) l = 0)
    (hext : ∀ l m, ext l m ≠ 0 →
      addDegree H₂ _ a₂ (fun x => sweepResolutionExternalGrade false true true r₂
        (turnedTargetLabels e₂ t₂ r₂ x)) l = 0 ∧
      addDegree H₂ _ b₂ (fun x => sweepResolutionExternalGrade false false false r₂
        (turnedTargetLabels e₂ t₂ r₂ x)) l = 0)
    (hent' : ∀ i l, ent i l ≠ 0 → Palindromic (rowSourceState e₁ t₁ u₁ j₁ l))
    (hext' : ∀ l m, ext l m ≠ 0 → Palindromic (turnedTargetState e₂ t₂ u₂ j₂ l))
    (hstate₁ : Preserves
      (M := webs (H₁.plug (siteWord e₁ t₁ false true true r₁)))
      (N := webs (H₁.plug (siteWord e₁ t₁ true r₁ true true)))
      (fun i => firstHalf (rowSourceState e₁ t₁ u₁ j₁ i))
      (fun l => firstHalf (rowTargetState e₁ t₁ u₁ j₁ l))
      (FoamCat.forgetDegree.mapMat_.map (H₁.map (frontMove e₁ t₁ r₁ F₁)).f))
    (hstate₂ : Preserves
      (M := webs (H₂.plug (turnedWord e₂ t₂ true true true r₂)))
      (N := webs (H₂.plug (turnedWord e₂ t₂ false r₂ true true)))
      (fun i => firstHalf (turnedSourceState e₂ t₂ u₂ j₂ i))
      (fun l => firstHalf (turnedTargetState e₂ t₂ u₂ j₂ l))
      (FoamCat.forgetDegree.mapMat_.map (H₂.map (turnedMove e₂ t₂ F₂)).f)) :
    (ent ≫ (FoamCat.forgetDegree.mapMat_.map (H₁.map (frontMove e₁ t₁ r₁ F₁)).f ≫ uCut ≫
        FoamCat.forgetDegree.mapMat_.map (H₂.map (turnedMove e₂ t₂ F₂)).f)) ≫ ext =
      (ent ≫ ((h₁.plug (siteSourceMatch e₁ t₁ r₁)).pullback
          (h₁.plug (siteTargetMatch e₁ t₁ r₁)) (H₁'.map (backMove e₁ t₁ r₁ G₁)).f ≫ uCut ≫
        (h₂.plug (turnedSourceMatch e₂ t₂ r₂)).pullback
          (h₂.plug (turnedTargetMatch e₂ t₂ r₂)) (H₂'.map (turnedMove e₂ t₂ G₂)).f)) ≫ ext := by
  let c₁ := rowComparison e₁ t₁ F₁ G₁ hF₁ hG₁ hpar₁ h₁ hj₁ u₁ a₁ b₁
  let cMid := FilteredComparison.ofPreserves uCut huP huM
  let c₂ := turnedRowComparison e₂ t₂ u₂ hF₂ hG₂ hpar₂ h₂ hj₂ a₂ b₂
  let cAll := c₁.comp (cMid.comp c₂)
  have hback : cAll.back = alternatingSign
      (M := webs (H₁.plug (siteWord e₁ t₁ false true true r₁)))
      (N := webs (H₂.plug (turnedWord e₂ t₂ false r₂ true true)))
      (rowSourceState e₁ t₁ u₁ j₁) (turnedTargetState e₂ t₂ u₂ j₂)
      ((h₁.plug (siteSourceMatch e₁ t₁ r₁)).pullback
          (h₁.plug (siteTargetMatch e₁ t₁ r₁)) (H₁'.map (backMove e₁ t₁ r₁ G₁)).f ≫ uCut ≫
        (h₂.plug (turnedSourceMatch e₂ t₂ r₂)).pullback
          (h₂.plug (turnedTargetMatch e₂ t₂ r₂)) (H₂'.map (turnedMove e₂ t₂ G₂)).f) := by
    change c₁.back ≫ uCut ≫ c₂.back = _
    rw [rowComparison_back_eq, turnedRowComparison_back_eq]
    have hmid : uCut = alternatingSign
        (M := webs (H₁.plug (siteWord e₁ t₁ true r₁ true true)))
        (N := webs (H₂.plug (turnedWord e₂ t₂ true true true r₂)))
        (rowTargetState e₁ t₁ u₁ j₁) (turnedSourceState e₂ t₂ u₂ j₂) uCut :=
      (alternatingSign_of_preserves huS).symm
    conv_lhs => rw [hmid]
    exact alternatingSign_comp_three _ _ _ _ _ _ _
  have hstateAll : Preserves
      (M := webs (H₁.plug (siteWord e₁ t₁ false true true r₁)))
      (N := webs (H₂.plug (turnedWord e₂ t₂ false r₂ true true)))
      (fun i => firstHalf (rowSourceState e₁ t₁ u₁ j₁ i))
      (fun l => firstHalf (turnedTargetState e₂ t₂ u₂ j₂ l)) cAll.front := by
    change Preserves _ _ (c₁.front ≫ uCut ≫ c₂.front)
    exact preserves_comp_three hstate₁ (huS.label firstHalf) hstate₂
  exact sweep_sandwich_eq cAll _ ent ext (rowSourceState e₁ t₁ u₁ j₁)
    (turnedTargetState e₂ t₂ u₂ j₂) hback hent hext hent' hext' hstateAll

section MasterCert
variable {C D S : Type} [Fintype S] [DecidableEq S]
  {A : Type*} [Category A] [Preadditive A] {V M N K W : Mat_ A}
  {H₁ H₁' H₂ H₂' : DiagramContext P k C D}
  (e₁ : C ≃ Fin 3 ⊕ S) (t₁ : S → Bool) (r₁ : Bool)
  (F₁ : (signedWord (P := P) (k := k) false true true r₁).complex ⟶
    (signedWord true r₁ true true).complex)
  (G₁ : (signedWord (P := P) (k := k) false false false r₁).complex ⟶
    (signedWord true r₁ false false).complex)
  (h₁ : H₁.Match H₁') {n₁ j₁ : ℕ}
  (u₁ : H₁.SpectatorState → Fin (2 * n₁ + 1) → Bool) (a₁ b₁ : H₁.SpectatorState → ℤ)
  {nA : ℕ} (pM mM : M.ι → ℤ) (pN mN : N.ι → ℤ) (pK mK : K.ι → ℤ)
  (c₁ : FilteredComparison pM mM pN mN) (c₂ : FilteredComparison pN mN pK mK)
  (g₁ : M ⟶ N) (g₂ : N ⟶ K) (aA : V ⟶ M) (bA : K ⟶ W)
  (sA : M.ι → Fin (2 * nA + 1) → Bool) (tA : N.ι → Fin (2 * nA + 1) → Bool)
  (uA : K.ι → Fin (2 * nA + 1) → Bool)
  (e₂ : C ≃ Fin 3 ⊕ S) (t₂ : S → Bool) (r₂ : Bool)
  (F₂ : (signedWord (P := P) (k := k) true r₂ true true).complex ⟶
    (signedWord false true true r₂).complex)
  (G₂ : (signedWord (P := P) (k := k) true r₂ false false).complex ⟶
    (signedWord false false false r₂).complex)
  (h₂ : H₂.Match H₂') {n₂ j₂ : ℕ}
  (u₂ : H₂.SpectatorState → Fin (2 * n₂ + 1) → Bool) (a₂ b₂ : H₂.SpectatorState → ℤ)

/-- **Top-Level Master Certificate (`SweepAroundRowTurnSignCertificate`)**:
Assembles all four pillar packages spanning all fifteen `SweepAround` three-crossing, site-move,
alternating-state, label-scale, row-comparison, signed-agreement, reverse-move, and turned-row
leaf modules into a single typed record. -/
structure SweepAroundRowTurnSignCertificate where
  /-- Pillar 1: Three-crossing word matching, site moves, and resolution-state preservation. -/
  siteState : ThreeCrossingSiteStatePackage (P := P) (k := k) e₁ t₁ r₁ F₁ G₁
  /-- Pillar 2: Alternating states, palindromic ends, state conjugation, and label scaling. -/
  alternatingScale :
    AlternatingStateLabelScalePackage pM mM pN mN pK mK c₁ c₂ g₁ g₂ aA bA sA tA uA
  /-- Pillar 3: Site comparison, placed signs, upright row comparison, and signed agreement. -/
  siteRowAgree :
    SiteRowSignedAgreementPackage (P := P) (k := k) e₁ t₁ r₁ F₁ G₁ h₁ (j := j₁) u₁ a₁ b₁
  /-- Pillar 4: Reverse moves, mirror-transpose involution, 180° turns, and turned rows. -/
  reverseTurned :
    ReverseTurnedRowPackage (P := P) (k := k) e₂ t₂ r₂ F₂ G₂ h₂ (j := j₂) u₂ a₂ b₂

/-- Canonical constructor for `SweepAroundRowTurnSignCertificate`. -/
def sweepAroundRowTurnSignCertificate
    (hF₁ : Filtered
      (sweepExternalDegree false true true r₁ ∘ (signedIndex false true true r₁).symm)
      (sweepExternalDegree true r₁ true true ∘ (signedIndex true r₁ true true).symm) F₁.f)
    (hG₁ : Filtered
      (sweepExternalDegree false false false r₁ ∘ (signedIndex false false false r₁).symm)
      (sweepExternalDegree true r₁ false false ∘ (signedIndex true r₁ false false).symm) G₁.f)
    (hpar₁ : sweepResolutionEntry true r₁ F₁ ((false, false), false) ((false, false), false) =
      sweepResolutionEntry false r₁ G₁ ((false, false), false) ((false, false), false))
    (hj₁ : j₁ < 2 * n₁)
    (hb₁ : c₁.back = alternatingSign sA tA g₁) (hb₂ : c₂.back = alternatingSign tA uA g₂)
    (haA : ∀ i j, aA i j ≠ 0 → pM j = 0 ∧ mM j = 0)
    (hbA : ∀ k l, bA k l ≠ 0 → pK k = 0 ∧ mK k = 0)
    (haA' : ∀ i j, aA i j ≠ 0 → Palindromic (sA j))
    (hbA' : ∀ k l, bA k l ≠ 0 → Palindromic (uA k))
    (hstate₁ : Preserves (fun i => firstHalf (sA i)) (fun j => firstHalf (tA j)) c₁.front)
    (hstate₂ : Preserves (fun j => firstHalf (tA j)) (fun k => firstHalf (uA k)) c₂.front)
    (hF₂ : Filtered
      (sweepExternalDegree true r₂ true true ∘ (signedIndex true r₂ true true).symm)
      (sweepExternalDegree false true true r₂ ∘ (signedIndex false true true r₂).symm) F₂.f)
    (hG₂ : Filtered
      (sweepExternalDegree true r₂ false false ∘ (signedIndex true r₂ false false).symm)
      (sweepExternalDegree false false false r₂ ∘ (signedIndex false false false r₂).symm) G₂.f)
    (hpar₂ : reverseEntry true r₂ F₂ ((false, false), false) ((false, false), false) =
      reverseEntry false r₂ G₂ ((false, false), false) ((false, false), false))
    (hj₂ : j₂ < 2 * n₂) :
    SweepAroundRowTurnSignCertificate (P := P) (k := k) e₁ t₁ r₁ F₁ G₁ h₁ (j₁ := j₁) u₁ a₁ b₁
      pM mM pN mN pK mK c₁ c₂ g₁ g₂ aA bA sA tA uA
      e₂ t₂ r₂ F₂ G₂ h₂ (j₂ := j₂) u₂ a₂ b₂ where
  siteState := threeCrossingSiteStatePackage e₁ t₁ r₁ F₁ G₁
  alternatingScale := alternatingStateLabelScalePackage c₁ c₂ g₁ g₂ aA bA sA tA uA hb₁ hb₂
    haA hbA haA' hbA' hstate₁ hstate₂
  siteRowAgree := siteRowSignedAgreementPackage e₁ t₁ F₁ G₁ hF₁ hG₁ hpar₁ h₁ hj₁ u₁ a₁ b₁
  reverseTurned := reverseTurnedRowPackage e₂ t₂ F₂ G₂ hF₂ hG₂ hpar₂ h₂ hj₂ u₂ a₂ b₂

/-- **Top-Level Master Theorem (`sweepAroundRowTurnSign_full_assembly`)**:
Every `SweepAroundRowTurnSignCertificate` simultaneously delivers:
1. Three-crossing match equations, cut-change `SameEntries`, and `pullback_backMove`,
2. Two-step alternating-sign cancellation, `labelScale` identification, and palindromic sandwich
   equality,
3. Upright site- and row-level `FilteredComparison` and `SignedAgreement` with front/back external
   degree equivalence, and
4. Reverse mirror-transpose involution, turned cut-change `SameEntries`, `turned_agreement`,
   `pullback_turnedMove`, and turned row `FilteredComparison`. -/
theorem sweepAroundRowTurnSign_full_assembly
    (cert : SweepAroundRowTurnSignCertificate (P := P) (k := k) e₁ t₁ r₁ F₁ G₁ h₁ (j₁ := j₁)
      u₁ a₁ b₁ pM mM pN mN pK mK c₁ c₂ g₁ g₂ aA bA sA tA uA
      e₂ t₂ r₂ F₂ G₂ h₂ (j₂ := j₂) u₂ a₂ b₂) :
    (sourceMatch (P := P) (k := k) r₁ = signedWordMatch false true true r₁ false false r₁ ∧
      targetMatch (P := P) (k := k) r₁ = signedWordMatch true r₁ true true r₁ false false ∧
      (siteSourceMatch e₁ t₁ r₁).pullback (siteTargetMatch e₁ t₁ r₁) cert.siteState.backMap.f =
        FoamCat.forgetDegree.mapMat_.map (sourceIso e₁ t₁ true true r₁).hom.f ≫
          placedBack (siteContextMatch e₁) G₁ ≫
            FoamCat.forgetDegree.mapMat_.map (targetIso e₁ t₁ r₁ true true).inv.f) ∧
    (cert.alternatingScale.composite.back = alternatingSign sA uA (g₁ ≫ g₂) ∧
      (aA ≫ cert.alternatingScale.composite.front) ≫ bA = (aA ≫ (g₁ ≫ g₂)) ≫ bA) ∧
    (cert.siteRowAgree.rowComp.front =
        FoamCat.forgetDegree.mapMat_.map (H₁.map (frontMove e₁ t₁ r₁ F₁)).f ∧
      SignedAgreement (h₁.plug (siteSourceMatch e₁ t₁ r₁)) (h₁.plug (siteTargetMatch e₁ t₁ r₁))
        (H₁.map (frontMove e₁ t₁ r₁ F₁)) (H₁'.map (backMove e₁ t₁ r₁ G₁))
        (addDegree H₁ _ a₁ fun i =>
          sweepResolutionExternalGrade false true true r₁ (sourceLabels e₁ t₁ r₁ i))
        (addDegree H₁ _ b₁ fun i =>
          sweepResolutionExternalGrade false false false r₁ (sourceLabels e₁ t₁ r₁ i))
        (addDegree H₁ _ a₁ fun i =>
          sweepResolutionExternalGrade true r₁ true true (targetLabels e₁ t₁ r₁ i))
        (addDegree H₁ _ b₁ fun i =>
          sweepResolutionExternalGrade true r₁ false false (targetLabels e₁ t₁ r₁ i))
        (fun i j =>
          moveSign (sourceLabels e₁ t₁ r₁ (H₁.localState _ i))
            (targetLabels e₁ t₁ r₁ (H₁.localState _ j)))) ∧
    ((reverseTranspose (wordTranspose F₂) = F₂ ∧ reverseTranspose (wordTranspose G₂) = G₂) ∧
      cert.reverseTurned.turnedComp.front =
        FoamCat.forgetDegree.mapMat_.map (H₂.map (turnedMove e₂ t₂ F₂)).f ∧
      SignedAgreement (turnedSourceMatch e₂ t₂ r₂) (turnedTargetMatch e₂ t₂ r₂)
        (turnedMove e₂ t₂ F₂) (turnedMove e₂ t₂ G₂)
        (fun i => sweepResolutionExternalGrade true r₂ true true (turnedSourceLabels e₂ t₂ r₂ i))
        (fun i => sweepResolutionExternalGrade true r₂ false false (turnedSourceLabels e₂ t₂ r₂ i))
        (fun i => sweepResolutionExternalGrade false true true r₂ (turnedTargetLabels e₂ t₂ r₂ i))
        (fun i => sweepResolutionExternalGrade false false false r₂ (turnedTargetLabels e₂ t₂ r₂ i))
        (fun i j =>
          reverseSign (turnedSourceLabels e₂ t₂ r₂ i) (turnedTargetLabels e₂ t₂ r₂ j))) :=
  ⟨⟨cert.siteState.source_match_eq, cert.siteState.target_match_eq, cert.siteState.back_pullback⟩,
   ⟨cert.alternatingScale.back_comp, cert.alternatingScale.sandwich_eq⟩,
   ⟨cert.siteRowAgree.rowComp_front, cert.siteRowAgree.rowAgree⟩,
   ⟨cert.reverseTurned.transpose_involution, cert.reverseTurned.turnedComp_front,
     cert.reverseTurned.turnedAgree⟩⟩

end MasterCert

end MasterAssembly

end ExoticS4.Lib.Gl2.Tangle.SweepAround.SweepAroundRowTurnSignAssembly
