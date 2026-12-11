/-
Unified sweep-around partial trace, matched recut/reordering, distant exchange, rotation,
curl beside strands, unpadding, bottom-of-sweep step/level reduction, and final RI curl assembly
(Paper F §4; MWW §3.4–3.6, (3.1), Lemma 3.11, Theorem 3.3, lines 410–752).
-/
module

public import ExoticS4.Lib.Gl2.Tangle.SweepAround.RecutMatch
public import ExoticS4.Lib.Gl2.Tangle.SweepAround.MatchParity
public import ExoticS4.Lib.Gl2.Tangle.SweepAround.Beside
public import ExoticS4.Lib.Gl2.Tangle.SweepAround.ReorderMatch
public import ExoticS4.Lib.Gl2.Tangle.SweepAround.UniformMatch
public import ExoticS4.Lib.Gl2.Tangle.SweepAround.PartialTrace
public import ExoticS4.Lib.Gl2.Tangle.SweepAround.TraceMatch
public import ExoticS4.Lib.Gl2.Tangle.SweepAround.DistantMatch
public import ExoticS4.Lib.Gl2.Tangle.SweepAround.StrandCrossing
public import ExoticS4.Lib.Gl2.Tangle.SweepAround.CurlBeside
public import ExoticS4.Lib.Gl2.Tangle.SweepAround.FinalCurl
public import ExoticS4.Lib.Gl2.Tangle.SweepAround.Unpad
public import ExoticS4.Lib.Gl2.Tangle.SweepAround.BottomStep
public import ExoticS4.Lib.Gl2.Tangle.SweepAround.Rotation
public import ExoticS4.Lib.Gl2.Tangle.SweepAround.BottomLevel

/-!
# Sweep-Around Partial Trace, Rotation & Bottom-Curl Assembly

Pure-library assembly unifying all fifteen sweep-around matched recut, homological parity,
parallel-strand placement, uniform reordering, partial trace closure, closed-stack rotation,
distant crossing exchange, multi-strand crossing, curl-beside-strands, unpadding, bottom-of-sweep
step/level reduction, and final Reidemeister I curl leaf modules (`Paper F §4`,
Morrison–Walker–Wedrich §3.4–3.6, (3.1), Lemma 3.11, Theorem 3.3, lines 410–752):

1. **Matched Recuts, Homological Parity, Parallel-Strand Placement & Uniform Reorderings**
   (`RecutMatch`, `MatchParity`, `Beside`, `ReorderMatch`, `UniformMatch`):
   - Complete parity/Koszul algebra for `negOnePow_mul_congr`, `Diagram.Match.SameParity` closure
     under all diagram and exterior operations (`refl`, `tensor`, `reglue`, `close`, `stack`,
     `mirror`, `beside`, `traceStack`, `closedStack`, `strandChange`, `curlChange`, `wordMatch`,
     and `DiagramContext.Match.plug`), and bilateral inverse recuts (`assoc`, `unitBelow`,
     `unitAbove`, `interchange`).
   - Full categorical and preadditive calculus for `SameEntries` (`entry`, `entry_eq_zero_iff`,
     `id`, `zero`, `add`, `neg`, `zsmul`, `comp`, `comp_three`, `comp_four`, `inv`,
     `recut_inverse`, `map`, `map_iso_inv`, `map_hequiv_hom`, `map_hequiv_inv`, and stacked
     beside-strand reassociation).
   - Uniform-to-reordering bridge (`reordering_sameEntries_of_uniform`), full `Uniform` closure
     algebra, and `wordArcs` uniformity laws (`RecutParityBesideUniformPackage`).

2. **Partial Trace Closure, Trace Matching & Closed-Stack Rotation**
   (`PartialTrace`, `TraceMatch`, `Rotation`):
   - Complete forward/inverse combinatorics of `closedCuts`, `traceSwap`, `traceArcs`,
     `subdividedWeb`, `traceInclusion`, and `recutTail_eq`, plus `TransposeSign`, `Preserves`, and
     off-vertex vanishing for `traceReordering`.
   - Bilateral `traceReordering_sameEntries`, strand-crossing trace-arc invariance, and exact
     Koszul sign evaluation for closed-stack rotation (`rotateReordering_sign`:
     `(A.complex.deg j.2 * D.complex.deg j.1).negOnePow`), yielding the cross-leaf theorem
     `rotateReordering_sameEntries` for any parity-preserving uniform matches, double-rotation
     coherence, and the composite `rotateToTraceIso` pipeline (`PartialTraceRotationPackage`).

3. **Distant Exchange, Multi-Strand Crossings & Closed First Curl Beside Strands**
   (`DistantMatch`, `StrandCrossing`, `CurlBeside`):
   - Complete forward/inverse `SameEntries` and `Preserves` theory for `tensorIso`, `interchange`,
     `leftAbove`, `leftBelow`, and `distant`, including round-trip coherence and distant
     `strandCrossing` exchange.
   - Full Boolean/sign/arc calculus for `turnback`, `strandChange`, `permBeside`, `crossingBeside`,
     and `crossingOrder` (bilateral `SameEntries`, `Preserves`, `TransposeSign`, and composite
     `crossingOrder_comp_crossingBeside`).
   - Complete `curlSplit`/`curlArcs` algebra, `curlReordering` vertex/sign/`TransposeSign`/
     `Preserves`/`SameEntries`, and the composite `traceToCurlIso` pipeline
     (`DistantCrossingCurlPackage`).

4. **Unpadding, Bottom-of-Sweep Step, Level Reduction & Final RI Curl**
   (`Unpad`, `BottomStep`, `BottomLevel`, `FinalCurl`):
   - Bilateral `TransposeSign`, `Preserves`, and cross-leaf `unpad_sameEntries` for `unpad`.
   - Complete `orientedSign` algebra, bilateral `TransposeSign`, vanishing support, and spectator
     preservation for `bottomStep`.
   - Full `levelEntry` resolution-preservation and cross-leaf `levelEntry_sameEntries`, plus
     `bottomLevel` bilateral `TransposeSign`, lifted support, simultaneous `X`/`R` resolution
     preservation, and the composite `levelStepHEquiv` inductive bottom-sweep step.
   - Complete `unitSplit`, `curlRemains`, `curlRemoval`, `finalSides`, and `finalBraid` theory,
     explicit 4-stage `finalCurlIso` decomposition with sign-`1` `TransposeSign`, front/back
     `SameEntries`, and `sweepExit` / `sweepExitBack` factorization
     (`UnpadBottomLevelFinalCurlPackage`).

5. **Master Partial-Trace, Rotation & Bottom-Curl Coherence Assembly**:
   - Cross-pillar bridges `recut_beside_trace_curl_bridge` and
     `distant_unpad_rotation_bottomLevel_bridge`, master record
     `SweepPartialTraceBottomCurlCertificate`, and flagship theorem
     `sweepPartialTraceBottomCurl_full_assembly` uniting all fifteen leaf modules.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ExoticS4.Gl2.Tangle.SweepAround.SweepPartialTraceBottomCurlAssembly

open CategoryTheory Equiv
open ExoticS4.Gl2
open ExoticS4.Gl2.Tangle
open ExoticS4.Gl2.Tangle.SweepAround
open ExoticS4.Gl2.Tangle.Diagram
open ExoticS4.Gl2.Tangle.Vertical
open ExoticS4.Gl2.Tangle.MovieTool
open ExoticS4.Gl2.Tangle.ReidemeisterDiagram
open scoped Web

/-!
### Section 1: Matched Recuts, Homological Parity, Parallel-Strand Placement & Uniform Reorderings
-/

section RecutParityBesideUniform

/-! #### 1.1 Parity & Koszul sign algebra and matched recuts (`RecutMatch`, `MatchParity`) -/

section ParityAlgebra

/-- `negOnePow` of an integer equals that of another iff their difference is even. -/
theorem negOnePow_eq_iff_even_sub (a b : ℤ) : a.negOnePow = b.negOnePow ↔ Even (a - b) :=
  Int.negOnePow_eq_iff a b

/-- Product parity congruence is symmetric in both factors. -/
theorem negOnePow_mul_comm_congr {a b a' b' : ℤ} (h : a.negOnePow = a'.negOnePow)
    (h' : b.negOnePow = b'.negOnePow) : (a * b).negOnePow = (b' * a').negOnePow := by
  rw [mul_comm b' a']
  exact negOnePow_mul_congr h h'

/-- Parity congruence for addition of two integers. -/
theorem negOnePow_add_congr {a b a' b' : ℤ} (h : a.negOnePow = a'.negOnePow)
    (h' : b.negOnePow = b'.negOnePow) : (a + b).negOnePow = (a' + b').negOnePow := by
  rw [Int.negOnePow_add, Int.negOnePow_add, h, h']

/-- Parity congruence for subtraction of two integers. -/
theorem negOnePow_sub_congr {a b a' b' : ℤ} (h : a.negOnePow = a'.negOnePow)
    (h' : b.negOnePow = b'.negOnePow) : (a - b).negOnePow = (a' - b').negOnePow := by
  rw [sub_eq_add_neg, sub_eq_add_neg]
  exact negOnePow_add_congr h (by rw [Int.negOnePow_neg, Int.negOnePow_neg, h'])

/-- Parity of a square is equal to the parity of the base integer. -/
theorem negOnePow_mul_self_eq (a : ℤ) : (a * a).negOnePow = a.negOnePow := by
  rw [Int.negOnePow_eq_iff]
  have h : a * a - a = a * (a - 1) := by ring
  rw [h]
  rcases Int.even_or_odd a with ha | ha
  · exact ha.mul_right (a - 1)
  · exact (ha.sub_odd odd_one).mul_left a

/-- `negOnePow` of a finite sum is the product of the individual `negOnePow` values. -/
theorem negOnePow_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℤ) :
    (∑ x ∈ s, f x).negOnePow = ∏ x ∈ s, (f x).negOnePow := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha, Int.negOnePow_add, ih]

/-- `negOnePow` of a Fintype sum is the product of the individual `negOnePow` values. -/
theorem negOnePow_fintype_sum {ι : Type*} [Fintype ι] (f : ι → ℤ) :
    (∑ x, f x).negOnePow = ∏ x, (f x).negOnePow :=
  negOnePow_finset_sum Finset.univ f

end ParityAlgebra

variable {R : Type} [CommRing R] {P : Pigments R} {k : Type} [CommRing k] [Algebra k R]
  [Invertible (2 : R)]

section ParityAndRecut

/-- `SameParity` is preserved by placing matched diagrams beside parallel strands. -/
theorem besideMatch_sameParity {C B S : Type} [Fintype S] [DecidableEq S] (e : C ≃ B ⊕ S)
    {A A' : Diagram P k B} {m : A.Match A'} (hm : m.SameParity) :
    (besideMatch e m).SameParity :=
  (hm.tensor (.refl strandsDiagram)).close e.toEmbedding

/-- `SameParity` is preserved by three-fold vertical stacking. -/
theorem stackMatch_three_sameParity {C : Type} (s : C → Bool)
    {A A' B B' D D' : Diagram P k C} {a : A.Match A'} {b : B.Match B'} {d : D.Match D'}
    (ha : a.SameParity) (hb : b.SameParity) (hd : d.SameParity) :
    (stackMatch s (stackMatch s a b) d).SameParity :=
  (ha.stack s hb).stack s hd

/-- `SameParity` is preserved by `traceStackMatch`. -/
theorem traceStackMatch_sameParity {C B : Type} (s : C → Bool) (e : C ≃ B ⊕ Unit)
    {A A' : Diagram P k C} {W W' : Diagram P k B} {a : A.Match A'} {w : W.Match W'}
    (ha : a.SameParity) (hw : w.SameParity) :
    (traceStackMatch (s := s) (e := e) a w).SameParity :=
  (ha.stack s (besideMatch_sameParity e hw)).close _

/-- `SameParity` is preserved by `closedStackMatch`. -/
theorem closedStackMatch_sameParity {C B : Type} (s : C → Bool) (e : C ≃ B ⊕ Unit)
    {A A' : Diagram P k C} {W W' : Diagram P k B} {a : A.Match A'} {w : W.Match W'}
    (ha : a.SameParity) (hw : w.SameParity) :
    (closedStackMatch (s := s) (e := e) a w).SameParity :=
  ((ha.close (closedCuts e)).stack _ hw).close _

/-- `SameParity` holds for `curlChange`. -/
theorem curlChange_sameParity : (curlChange (P := P) (k := k)).SameParity :=
  (strandChange_sameParity Bool.false_ne_true).close FoamCat.curlEmb

/-- `SameParity` holds for every single `SweepLetter.change`. -/
theorem sweepLetter_change_sameParity {C : Type} [Fintype C] [DecidableEq C]
    (x : SweepLetter C) : (x.change (P := P) (k := k)).SameParity := by
  obtain ⟨a, b, h, _ | _⟩ := x
  · exact strandChange_sameParity h
  · exact .refl _

/-- `SameParity` holds for every `wordMatch`. -/
theorem wordMatch_sameParity {C : Type} [Fintype C] [DecidableEq C] (s : C → Bool) :
    (w : List (SweepLetter C)) → (wordMatch (P := P) (k := k) s w).SameParity
  | [] => .refl _
  | x :: w => (sweepLetter_change_sameParity x).stack s (wordMatch_sameParity s w)

/-- Reflexive exterior match for any `DiagramContext`. -/
def contextMatchRefl {C : Type} : {D : Type} → (H : DiagramContext P k C D) → H.Match H
  | _, .hole => .hole
  | _, .left H X => .left (contextMatchRefl H) (.refl X)
  | _, .right X H => .right (.refl X) (contextMatchRefl H)
  | _, .reglue θ H => .reglue θ (contextMatchRefl H)
  | _, .close f H => .close f (contextMatchRefl H)

/-- Every diagram outside the hole in an exterior match preserves homological parity. -/
def ContextSameParity {C : Type} : {D : Type} → {H H' : DiagramContext P k C D} →
    H.Match H' → Prop
  | _, _, _, .hole => True
  | _, _, _, .left h e => ContextSameParity h ∧ e.SameParity
  | _, _, _, .right e h => e.SameParity ∧ ContextSameParity h
  | _, _, _, .reglue _ h => ContextSameParity h
  | _, _, _, .close _ h => ContextSameParity h

/-- The reflexive exterior match always satisfies `ContextSameParity`. -/
theorem contextMatchRefl_sameParity {C : Type} : {D : Type} → (H : DiagramContext P k C D) →
    ContextSameParity (contextMatchRefl H)
  | _, .hole => trivial
  | _, .left H X =>
      show ContextSameParity (contextMatchRefl H) ∧ (Diagram.Match.refl X).SameParity from
        ⟨contextMatchRefl_sameParity H, .refl X⟩
  | _, .right X H =>
      show (Diagram.Match.refl X).SameParity ∧ ContextSameParity (contextMatchRefl H) from
        ⟨.refl X, contextMatchRefl_sameParity H⟩
  | _, .reglue _ H => contextMatchRefl_sameParity H
  | _, .close _ H => contextMatchRefl_sameParity H

/-- Plugging a parity-preserving match into a parity-preserving exterior preserves parity. -/
theorem plug_sameParity {C : Type} {X Y : Diagram P k C} {m : X.Match Y} (hm : m.SameParity) :
    {D : Type} → {H H' : DiagramContext P k C D} → {h : H.Match H'} →
    ContextSameParity h → (h.plug m).SameParity
  | _, _, _, .hole, _ => hm
  | _, _, _, .left _ _, hpar => by
      obtain ⟨hh, he⟩ := hpar
      exact (plug_sameParity hm hh).tensor he
  | _, _, _, .right _ _, hpar => by
      obtain ⟨he, hh⟩ := hpar
      exact he.tensor (plug_sameParity hm hh)
  | _, _, _, .reglue θ h, hh => (plug_sameParity hm (h := h) hh).reglue θ
  | _, _, _, .close f h, hh => (plug_sameParity hm (h := h) hh).close f

/-- Special case of `koszul_match` for mirror matches. -/
theorem koszul_match_mirror {C C' : Type} (s : C → Bool) (t : C' → Bool)
    (A A' : Diagram P k C) (B B' : Diagram P k C')
    (p : ((stack s A A').tensor (stack t B B')).complex.X.ι) :
    koszul s t A.mirror B.mirror A'.mirror B'.mirror
        (((stackMatch s A.mirrorMatch A'.mirrorMatch).tensor
          (stackMatch t B.mirrorMatch B'.mirrorMatch)).index p) =
      koszul s t A B A' B' p :=
  koszul_match s t A.mirrorMatch B.mirrorMatch A'.mirrorMatch B'.mirrorMatch
    (.mirror B) (.mirror A') p

/-- The Koszul sign vanishes to `1` when the lower-left diagram is flat. -/
theorem koszul_flat_left {C C' : Type} (s : C → Bool) (t : C' → Bool)
    (A : Diagram P k C) (X : FoamCat P k C) (B B' : Diagram P k C')
    (p : ((stack s A (.flat X)).tensor (stack t B B')).complex.X.ι) :
    koszul s t A B (.flat X) B' p = 1 := by
  change (B.complex.deg p.2.1 * (0 : ℤ)).negOnePow = 1
  simp

/-- The Koszul sign vanishes to `1` when the upper-right diagram is flat. -/
theorem koszul_flat_right {C C' : Type} (s : C → Bool) (t : C' → Bool)
    (A A' : Diagram P k C) (Y : FoamCat P k C') (B' : Diagram P k C')
    (p : ((stack s A A').tensor (stack t (.flat Y) B')).complex.X.ι) :
    koszul s t A (.flat Y) A' B' p = 1 := by
  change ((0 : ℤ) * A'.complex.deg p.1.2).negOnePow = 1
  simp

/-- Inverse stack reassociation has the same entries at matched resolutions. -/
theorem pullback_assoc_inv {C : Type} (s : C → Bool) {D D' E E' F F' : Diagram P k C}
    (m : D.Match D') (l : E.Match E') (q : F.Match F') :
    SameEntries (stackMatch s m (stackMatch s l q)) (stackMatch s (stackMatch s m l) q)
      (assoc s D E F).inverse (assoc s D' E' F').inverse :=
  SameEntries.recut_inverse (pullback_assoc s m l q)

/-- Inverse `unitBelow` has the same entries at matched resolutions. -/
theorem pullback_unitBelow_inv {C : Type} [Fintype C] [DecidableEq C] (s : C → Bool)
    {D D' : Diagram P k C} (m : D.Match D') :
    SameEntries (stackMatch s m (.refl (.flat strands))) m
      (unitBelow s D).inverse (unitBelow s D').inverse :=
  SameEntries.recut_inverse (pullback_unitBelow s m)

/-- Inverse `unitAbove` has the same entries at matched resolutions. -/
theorem pullback_unitAbove_inv {C : Type} [Fintype C] [DecidableEq C] (s : C → Bool)
    {D D' : Diagram P k C} (m : D.Match D') :
    SameEntries (stackMatch s (.refl (.flat strands)) m) m
      (unitAbove s D).inverse (unitAbove s D').inverse :=
  SameEntries.recut_inverse (pullback_unitAbove s m)

/-- Inverse `interchange` has the same entries at matched resolutions. -/
theorem pullback_interchange_inv {C C' : Type} (s : C → Bool) (t : C' → Bool)
    {A A₁ A' A₁' : Diagram P k C} {B B₁ B' B₁' : Diagram P k C'}
    (a : A.Match A₁) (b : B.Match B₁) (a' : A'.Match A₁') (b' : B'.Match B₁')
    (hb : b.SameParity) (ha' : a'.SameParity) :
    SameEntries ((stackMatch s a a').tensor (stackMatch t b b'))
      (stackMatch (Sum.elim s t) (a.tensor b) (a'.tensor b'))
      (interchange s t A B A' B').inv.f (interchange s t A₁ B₁ A₁' B₁').inv.f :=
  SameEntries.inv (pullback_interchange s t a b a' b' hb ha')

/-- Mirror-matched interchange has the same entries in both directions. -/
theorem pullback_interchange_mirror {C C' : Type} (s : C → Bool) (t : C' → Bool)
    (A A' : Diagram P k C) (B B' : Diagram P k C') :
    SameEntries (stackMatch (Sum.elim s t) (A.mirrorMatch.tensor B.mirrorMatch)
        (A'.mirrorMatch.tensor B'.mirrorMatch))
      ((stackMatch s A.mirrorMatch A'.mirrorMatch).tensor
        (stackMatch t B.mirrorMatch B'.mirrorMatch))
      (interchange s t A B A' B').hom.f
      (interchange s t A.mirror B.mirror A'.mirror B'.mirror).hom.f :=
  pullback_interchange s t A.mirrorMatch B.mirrorMatch A'.mirrorMatch B'.mirrorMatch
    (.mirror B) (.mirror A')

end ParityAndRecut

/-! #### 1.2 `SameEntries` categorical/preadditive calculus & `beside` (`Beside`) -/

section SameEntriesAndBeside

variable {C B S : Type}

/-- `SameEntries` preserves morphism-level vanishing at matched resolution pairs. -/
theorem sameEntries_hom_eq_zero_iff {X X' Y Y' : Diagram P k C} {m : X.Match X'} {l : Y.Match Y'}
    {f : X.complex.X ⟶ Y.complex.X} {f' : X'.complex.X ⟶ Y'.complex.X}
    (h : SameEntries m l f f') (i j) :
    f' (m.index i) (l.index j) = 0 ↔ f i j = 0 := by
  constructor
  · intro hz
    apply Subtype.ext
    funext σ τ
    rw [← h.entry i j σ τ, hz]
    rfl
  · intro hz
    apply Subtype.ext
    funext σ' τ'
    have hσ : (σ' ∘ (m.web i).arc) ∘ (m.web i).arc.symm = σ' :=
      funext fun x => congrArg σ' ((m.web i).arc.apply_symm_apply x)
    have hτ : (τ' ∘ (l.web j).arc) ∘ (l.web j).arc.symm = τ' :=
      funext fun x => congrArg τ' ((l.web j).arc.apply_symm_apply x)
    have key := h.entry i j (σ' ∘ (m.web i).arc) (τ' ∘ (l.web j).arc)
    rw [hσ, hτ, hz] at key
    exact key

/-- Zero morphisms have `SameEntries` for any matched diagrams. -/
theorem sameEntries_zero {X X' Y Y' : Diagram P k C} (m : X.Match X') (l : Y.Match Y') :
    SameEntries m l (0 : X.complex.X ⟶ Y.complex.X) (0 : X'.complex.X ⟶ Y'.complex.X) := by
  refine funext fun i => funext fun j => Subtype.ext (funext fun σ => funext fun τ => ?_)
  rfl

/-- `SameEntries` is closed under addition. -/
theorem sameEntries_add {X X' Y Y' : Diagram P k C} {m : X.Match X'} {l : Y.Match Y'}
    {f₁ f₂ : X.complex.X ⟶ Y.complex.X} {f₁' f₂' : X'.complex.X ⟶ Y'.complex.X}
    (h₁ : SameEntries m l f₁ f₁') (h₂ : SameEntries m l f₂ f₂') :
    SameEntries m l (f₁ + f₂) (f₁' + f₂') := by
  refine funext fun i => funext fun j => Subtype.ext (funext fun σ => funext fun τ => ?_)
  exact congrArg₂ (· + ·) (h₁.entry i j σ τ) (h₂.entry i j σ τ)

/-- `SameEntries` is closed under negation. -/
theorem sameEntries_neg {X X' Y Y' : Diagram P k C} {m : X.Match X'} {l : Y.Match Y'}
    {f : X.complex.X ⟶ Y.complex.X} {f' : X'.complex.X ⟶ Y'.complex.X}
    (h : SameEntries m l f f') :
    SameEntries m l (-f) (-f') := by
  refine funext fun i => funext fun j => Subtype.ext (funext fun σ => funext fun τ => ?_)
  exact congrArg Neg.neg (h.entry i j σ τ)

/-- `SameEntries` is closed under subtraction. -/
theorem sameEntries_sub {X X' Y Y' : Diagram P k C} {m : X.Match X'} {l : Y.Match Y'}
    {f₁ f₂ : X.complex.X ⟶ Y.complex.X} {f₁' f₂' : X'.complex.X ⟶ Y'.complex.X}
    (h₁ : SameEntries m l f₁ f₁') (h₂ : SameEntries m l f₂ f₂') :
    SameEntries m l (f₁ - f₂) (f₁' - f₂') := by
  rw [sub_eq_add_neg, sub_eq_add_neg]
  exact sameEntries_add h₁ (sameEntries_neg h₂)

/-- `SameEntries` is closed under integer scalar multiplication. -/
theorem sameEntries_zsmul {X X' Y Y' : Diagram P k C} {m : X.Match X'} {l : Y.Match Y'}
    {f : X.complex.X ⟶ Y.complex.X} {f' : X'.complex.X ⟶ Y'.complex.X}
    (n : ℤ) (h : SameEntries m l f f') :
    SameEntries m l (n • f) (n • f') := by
  refine funext fun i => funext fun j => Subtype.ext (funext fun σ => funext fun τ => ?_)
  exact congrArg (n • ·) (h.entry i j σ τ)

/-- `SameEntries` is closed under three-fold composition. -/
theorem sameEntries_comp_three {W W' X X' Y Y' Z Z' : Diagram P k C}
    {m : W.Match W'} {l : X.Match X'} {q : Y.Match Y'} {r : Z.Match Z'}
    {f : W.complex.X ⟶ X.complex.X} {f' : W'.complex.X ⟶ X'.complex.X}
    {g : X.complex.X ⟶ Y.complex.X} {g' : X'.complex.X ⟶ Y'.complex.X}
    {h : Y.complex.X ⟶ Z.complex.X} {h' : Y'.complex.X ⟶ Z'.complex.X}
    (hf : SameEntries m l f f') (hg : SameEntries l q g g') (hh : SameEntries q r h h') :
    SameEntries m r (f ≫ g ≫ h) (f' ≫ g' ≫ h') :=
  hf.comp (hg.comp hh)

/-- `SameEntries` is closed under four-fold composition. -/
theorem sameEntries_comp_four {V V' W W' X X' Y Y' Z Z' : Diagram P k C}
    {a : V.Match V'} {m : W.Match W'} {l : X.Match X'} {q : Y.Match Y'} {r : Z.Match Z'}
    {e : V.complex.X ⟶ W.complex.X} {e' : V'.complex.X ⟶ W'.complex.X}
    {f : W.complex.X ⟶ X.complex.X} {f' : W'.complex.X ⟶ X'.complex.X}
    {g : X.complex.X ⟶ Y.complex.X} {g' : X'.complex.X ⟶ Y'.complex.X}
    {h : Y.complex.X ⟶ Z.complex.X} {h' : Y'.complex.X ⟶ Z'.complex.X}
    (he : SameEntries a m e e') (hf : SameEntries m l f f')
    (hg : SameEntries l q g g') (hh : SameEntries q r h h') :
    SameEntries a r (e ≫ f ≫ g ≫ h) (e' ≫ f' ≫ g' ≫ h') :=
  he.comp (hf.comp (hg.comp hh))

/-- `SameEntries` for isomorphisms placed in matched exteriors (inverse direction). -/
theorem sameEntries_mapIso_inv {X X' Y Y' : Diagram P k C} {m : X.Match X'} {l : Y.Match Y'}
    {φ : X.complex ≅ Y.complex} {φ' : X'.complex ≅ Y'.complex}
    (h : SameEntries m l φ.hom.f φ'.hom.f) {D : Type} {H H' : DiagramContext P k C D}
    (a : H.Match H') :
    SameEntries (a.plug l) (a.plug m) (H.mapIso φ).inv.f (H'.mapIso φ').inv.f :=
  (h.inv).map a

/-- `SameEntries` for homotopy equivalences placed in matched exteriors (`hom` direction). -/
theorem sameEntries_mapHEquiv_hom {X X' Y Y' : Diagram P k C} {m : X.Match X'} {l : Y.Match Y'}
    {φ : Cx.HEquiv X.complex Y.complex} {φ' : Cx.HEquiv X'.complex Y'.complex}
    (h : SameEntries m l φ.hom.f φ'.hom.f) {D : Type} {H H' : DiagramContext P k C D}
    (a : H.Match H') :
    SameEntries (a.plug m) (a.plug l) (H.mapHEquiv φ).hom.f (H'.mapHEquiv φ').hom.f :=
  h.map a

/-- `SameEntries` for homotopy equivalences placed in matched exteriors (`inv` direction). -/
theorem sameEntries_mapHEquiv_inv {X X' Y Y' : Diagram P k C} {m : X.Match X'} {l : Y.Match Y'}
    {φ : Cx.HEquiv X.complex Y.complex} {φ' : Cx.HEquiv X'.complex Y'.complex}
    (h : SameEntries l m φ.inv.f φ'.inv.f) {D : Type} {H H' : DiagramContext P k C D}
    (a : H.Match H') :
    SameEntries (a.plug l) (a.plug m) (H.mapHEquiv φ).inv.f (H'.mapHEquiv φ').inv.f :=
  h.map a

/-- `SameEntries` lifts through a fixed exterior `H` via `contextMatchRefl`. -/
theorem sameEntries_map_refl {X X' Y Y' : Diagram P k C} {m : X.Match X'} {l : Y.Match Y'}
    {φ : X.complex ⟶ Y.complex} {φ' : X'.complex ⟶ Y'.complex}
    (h : SameEntries m l φ.f φ'.f) {D : Type} (H : DiagramContext P k C D) :
    SameEntries ((contextMatchRefl H).plug m) ((contextMatchRefl H).plug l)
      (H.map φ).f (H.map φ').f :=
  h.map (contextMatchRefl H)

/-- `SameEntries` for inverse reindexing of stacks. -/
theorem sameEntries_reindex_inv {C₁ : Type} (s : C₁ → Bool) (e : C ≃ C₁)
    {D D' E E' : Diagram P k C₁} (m : D.Match D') (l : E.Match E') :
    SameEntries ((stackMatch s m l).close e.toEmbedding)
      (stackMatch (s ∘ e) (m.close e.toEmbedding) (l.close e.toEmbedding))
      (reindexRecut s e D E).inverse (reindexRecut s e D' E').inverse :=
  SameEntries.recut_inverse (sameEntries_reindex s e m l)

/-- `SameEntries` for the inverse of `besideStack`. -/
theorem besideStack_sameEntries_inv [Fintype S] [DecidableEq S] (e : C ≃ B ⊕ S)
    (q : B → Bool) (t : S → Bool) {A A₁ A' A₁' : Diagram P k B}
    (a : A.Match A₁) (a' : A'.Match A₁') (ha' : a'.SameParity) :
    SameEntries (besideMatch e (stackMatch q a a'))
      (stackMatch (Sum.elim q t ∘ e) (besideMatch e a) (besideMatch e a'))
      (besideStack e q t A A').inv.f (besideStack e q t A₁ A₁').inv.f :=
  (besideStack_sameEntries e q t a a' ha').inv

/-- `besideStack` preserves resolutions in the inverse direction as well. -/
theorem besideStack_inv_preserves [Fintype S] [DecidableEq S] (e : C ≃ B ⊕ S)
    (q : B → Bool) (t : S → Bool) (A A' : Diagram P k B) {T : Type*}
    (g : A.complex.X.ι × A'.complex.X.ι → T) :
    Preserves (fun i : (A.complex.X.ι × A'.complex.X.ι) × Unit => g i.1)
      (fun i : (A.complex.X.ι × Unit) × (A'.complex.X.ι × Unit) => g (i.1.1, i.2.1))
      (besideStack e q t A A').inv.f :=
  iso_inv_preserves (besideStack_preserves e q t A A' g)

/-- Three-fold stacking beside parallel strands has `SameEntries` at matched resolutions. -/
theorem besideStackThree_sameEntries [Fintype S] [DecidableEq S] (e : C ≃ B ⊕ S)
    (q : B → Bool) (t : S → Bool) {A₁ A₁' A₂ A₂' A₃ A₃' : Diagram P k B}
    (a₁ : A₁.Match A₁') (a₂ : A₂.Match A₂') (a₃ : A₃.Match A₃')
    (ha₂ : a₂.SameParity) (ha₃ : a₃.SameParity) :
    SameEntries
      (stackMatch (Sum.elim q t ∘ e)
        (stackMatch (Sum.elim q t ∘ e) (besideMatch e a₁) (besideMatch e a₂))
        (besideMatch e a₃))
      (besideMatch e (stackMatch q (stackMatch q a₁ a₂) a₃))
      (besideStackThree e q t A₁ A₂ A₃).hom.f
      (besideStackThree e q t A₁' A₂' A₃').hom.f := by
  let Hmatch : (Vertical.above (Sum.elim q t ∘ e) (beside e A₃)).Match
      (Vertical.above (Sum.elim q t ∘ e) (beside e A₃')) :=
    .close (Vertical.boundary (Sum.elim q t ∘ e))
      (.reglue (sumComm C C) (.left .hole (besideMatch e a₃)))
  have h₁ := (besideStack_sameEntries e q t a₁ a₂ ha₂).map Hmatch
  have h₂ := besideStack_sameEntries e q t (stackMatch q a₁ a₂) a₃ ha₃
  exact h₁.comp h₂

/-- Inverse three-fold stacking beside parallel strands has `SameEntries`. -/
theorem besideStackThree_sameEntries_inv [Fintype S] [DecidableEq S] (e : C ≃ B ⊕ S)
    (q : B → Bool) (t : S → Bool) {A₁ A₁' A₂ A₂' A₃ A₃' : Diagram P k B}
    (a₁ : A₁.Match A₁') (a₂ : A₂.Match A₂') (a₃ : A₃.Match A₃')
    (ha₂ : a₂.SameParity) (ha₃ : a₃.SameParity) :
    SameEntries
      (besideMatch e (stackMatch q (stackMatch q a₁ a₂) a₃))
      (stackMatch (Sum.elim q t ∘ e)
        (stackMatch (Sum.elim q t ∘ e) (besideMatch e a₁) (besideMatch e a₂))
        (besideMatch e a₃))
      (besideStackThree e q t A₁ A₂ A₃).inv.f
      (besideStackThree e q t A₁' A₂' A₃').inv.f :=
  (besideStackThree_sameEntries e q t a₁ a₂ a₃ ha₂ ha₃).inv

/-- Mirror-matched `besideStack` has `SameEntries`. -/
theorem besideStack_sameEntries_mirror [Fintype S] [DecidableEq S] (e : C ≃ B ⊕ S)
    (q : B → Bool) (t : S → Bool) (A A' : Diagram P k B) :
    SameEntries
      (stackMatch (Sum.elim q t ∘ e) (besideMatch e A.mirrorMatch) (besideMatch e A'.mirrorMatch))
      (besideMatch e (stackMatch q A.mirrorMatch A'.mirrorMatch))
      (besideStack e q t A A').hom.f (besideStack e q t A.mirror A'.mirror).hom.f :=
  besideStack_sameEntries e q t A.mirrorMatch A'.mirrorMatch (.mirror A')

end SameEntriesAndBeside

/-! #### 1.3 Uniform matches & reordering comparison (`UniformMatch`, `ReorderMatch`) -/

section UniformAndReorder

variable {C B S : Type}

/-- Forward evaluation of a uniform match on `X.arcs.symm`. -/
theorem uniform_arcs_apply_symm {X Y : Diagram P k C} {m : X.Match Y}
    {α : X.smoothing.E ≃ Y.smoothing.E} (h : m.Uniform α) (i : X.complex.X.ι)
    (y : Y.smoothing.E) :
    (m.web i).arc.symm ((Y.arcs (m.index i)).symm y) = (X.arcs i).symm (α.symm y) := by
  apply (m.web i).arc.injective
  rw [Equiv.apply_symm_apply, h.arc_symm, Equiv.apply_symm_apply]

/-- Uniformity is preserved by `besideMatch`. -/
theorem uniform_besideMatch [Fintype S] [DecidableEq S] (e : C ≃ B ⊕ S)
    {A A' : Diagram P k B} {m : A.Match A'} {α : A.smoothing.E ≃ A'.smoothing.E}
    (hm : m.Uniform α) :
    (besideMatch e m).Uniform (sumCongr α (Equiv.refl S)) :=
  (hm.tensor (Diagram.Match.uniform_refl strandsDiagram)).close e.toEmbedding

/-- Uniformity is preserved by `traceStackMatch`. -/
theorem uniform_traceStackMatch (s : C → Bool) (e : C ≃ B ⊕ Unit)
    {A A' : Diagram P k C} {W W' : Diagram P k B} {a : A.Match A'} {w : W.Match W'}
    {α : A.smoothing.E ≃ A'.smoothing.E} {β : W.smoothing.E ≃ W'.smoothing.E}
    (ha : a.Uniform α) (hw : w.Uniform β) :
    (traceStackMatch (s := s) (e := e) a w).Uniform (sumCongr α (sumCongr β (Equiv.refl Unit))) :=
  (uniform_stackMatch s ha (uniform_besideMatch e hw)).close _

/-- Uniformity is preserved by `closedStackMatch`. -/
theorem uniform_closedStackMatch (s : C → Bool) (e : C ≃ B ⊕ Unit)
    {A A' : Diagram P k C} {W W' : Diagram P k B} {a : A.Match A'} {w : W.Match W'}
    {α : A.smoothing.E ≃ A'.smoothing.E} {β : W.smoothing.E ≃ W'.smoothing.E}
    (ha : a.Uniform α) (hw : w.Uniform β) :
    (closedStackMatch (s := s) (e := e) a w).Uniform (sumCongr α β) :=
  (uniform_stackMatch _ (ha.close _) hw).close _

/-- Uniformity for `curlChange`. -/
theorem uniform_curlChange :
    (curlChange (P := P) (k := k)).Uniform (Equiv.refl Bool) :=
  (uniform_strandChange Bool.false_ne_true).close FoamCat.curlEmb

/-- Uniformity is preserved by three-fold vertical stacking. -/
theorem uniform_stackMatch_three (s : C → Bool) {A A' D D' E E' : Diagram P k C}
    {a : A.Match A'} {d : D.Match D'} {e : E.Match E'}
    {α : A.smoothing.E ≃ A'.smoothing.E} {δ : D.smoothing.E ≃ D'.smoothing.E}
    {ε : E.smoothing.E ≃ E'.smoothing.E}
    (ha : a.Uniform α) (hd : d.Uniform δ) (he : e.Uniform ε) :
    (stackMatch s (stackMatch s a d) e).Uniform (sumCongr (sumCongr α δ) ε) :=
  uniform_stackMatch s (uniform_stackMatch s ha hd) he

/-- `Reordering.sameEntries` in the inverse isomorphism direction. -/
theorem reordering_sameEntries_inv {D D' E E' : Diagram P k C}
    (ρ : D.Reordering E) (ρ' : D'.Reordering E') (m : D.Match D') (l : E.Match E')
    (hv : ∀ i, ρ'.vertex (m.index i) = l.index (ρ.vertex i))
    (hs : ∀ j, ρ'.sign (l.index j) = ρ.sign j) (ν : ρ.right.obj.E ≃ ρ'.right.obj.E)
    (hL : ∀ i x, (D'.arcs (m.index i)).symm (ρ'.left.source (ρ'.arc.symm (ν x))) =
      (m.web i).arc ((D.arcs i).symm (ρ.left.source (ρ.arc.symm x))))
    (hR : ∀ j x, (E'.arcs (l.index j)).symm (ρ'.right.source (ν x)) =
      (l.web j).arc ((E.arcs j).symm (ρ.right.source x))) :
    SameEntries l m ρ.iso.inv.f ρ'.iso.inv.f :=
  (Reordering.sameEntries ρ ρ' m l hv hs ν hL hR).inv

/-- **Uniform-to-Reordering Bridge (`reordering_sameEntries_of_uniform`)**:
For uniform matches `m` (with `α`) and `l` (with `β`), `Reordering.sameEntries` reduces to
resolution-independent intertwining of the common-subdivision source maps with `α` and `β`. -/
theorem reordering_sameEntries_of_uniform {D D' E E' : Diagram P k C}
    (ρ : D.Reordering E) (ρ' : D'.Reordering E') (m : D.Match D') (l : E.Match E')
    {α : D.smoothing.E ≃ D'.smoothing.E} {β : E.smoothing.E ≃ E'.smoothing.E}
    (hm : m.Uniform α) (hl : l.Uniform β)
    (hv : ∀ i, ρ'.vertex (m.index i) = l.index (ρ.vertex i))
    (hs : ∀ j, ρ'.sign (l.index j) = ρ.sign j) (ν : ρ.right.obj.E ≃ ρ'.right.obj.E)
    (hL : ∀ x, ρ'.left.source (ρ'.arc.symm (ν x)) = α (ρ.left.source (ρ.arc.symm x)))
    (hR : ∀ x, ρ'.right.source (ν x) = β (ρ.right.source x)) :
    SameEntries m l ρ.iso.hom.f ρ'.iso.hom.f :=
  Reordering.sameEntries ρ ρ' m l hv hs ν
    (fun i x => by rw [hm.arc_symm, hL x])
    (fun j x => by rw [hl.arc_symm, hR x])

/-- Off-vertex entries of `ρ.iso.hom.f` vanish identically. -/
theorem reordering_hom_of_ne {D E : Diagram P k C} (ρ : D.Reordering E)
    {a : D.complex.X.ι} {b : E.complex.X.ι} (hb : ¬ ρ.vertex a = b) :
    ρ.iso.hom.f a b = 0 := by
  have h : ρ.iso.hom.f a b = ρ.sign b • ρ.recut.matrix a b :=
    Cx.comp_signs (X := D.complex.X) (Y := E.complex.X) ρ.sign ρ.recut.matrix a b
  rw [h, Reordering.matrix_of_ne ρ hb, smul_zero]

/-- Inverse reordering morphisms preserve any label invariant under `ρ.vertex`. -/
theorem reordering_inv_preserves {D E : Diagram P k C} (ρ : D.Reordering E) {T : Type*}
    {s : D.complex.X.ι → T} {t : E.complex.X.ι → T} (h : ∀ i, s i = t (ρ.vertex i)) :
    Preserves t s ρ.iso.inv.f :=
  iso_inv_preserves (preserves_reordering ρ h)

/-- A reordering with `TransposeSign` also satisfies the reverse `TransposeSign` for its inverse. -/
theorem reordering_transposeSign_inv {D E : Diagram P k C} (ρ : D.Reordering E) :
    TransposeSign ρ.iso.inv.f ρ.iso.hom.f (fun _ => 1) := by
  intro j i τ σ
  have h := TransposeSign.reordering ρ i j σ τ
  rw [one_mul] at h
  rw [one_mul, h]

end UniformAndReorder

/-! #### 1.4 Bundled Section 1 Package: `RecutParityBesideUniformPackage` -/

/-- **Section 1 Bundled Package (`RecutParityBesideUniformPackage`)**:
Unifies matched-resolution stack recuts (`RecutMatch`), homological degree parity (`MatchParity`),
parallel-strand `SameEntries`/`besideStack` coherence (`Beside`), uniform matches (`UniformMatch`),
and reordering comparison (`ReorderMatch`). -/
structure RecutParityBesideUniformPackage {C B S : Type} [Fintype C] [DecidableEq C]
    [Fintype S] [DecidableEq S]
    (s : C → Bool) (e : C ≃ B ⊕ S) (q : B → Bool) (t : S → Bool)
    (A A₁ A' A₁' : Diagram P k B) (a : A.Match A₁) (a' : A'.Match A₁')
    (w : List (SweepLetter C)) where
  /-- The front `besideStack` isomorphism. -/
  besideIsoFront : (stack (Sum.elim q t ∘ e) (beside e A) (beside e A')).complex ≅
    (beside e (stack q A A')).complex
  /-- The back `besideStack` isomorphism. -/
  besideIsoBack : (stack (Sum.elim q t ∘ e) (beside e A₁) (beside e A₁')).complex ≅
    (beside e (stack q A₁ A₁')).complex
  /-- Parity preservation of the stacked matched diagrams. -/
  stack_parity : (stackMatch q a a').SameParity
  /-- Parity preservation of `besideMatch` for both matched diagrams. -/
  beside_parity : (besideMatch e a).SameParity ∧ (besideMatch e a').SameParity
  /-- Parity preservation of `wordMatch s w`. -/
  word_parity : (wordMatch (P := P) (k := k) s w).SameParity
  /-- Uniformity of `wordMatch s w` with `wordArcs s w`. -/
  word_uniform : (wordMatch (P := P) (k := k) s w).Uniform (wordArcs s w)
  /-- Forward `SameEntries` for stacking beside parallel strands. -/
  beside_stack_hom : SameEntries
    (stackMatch (Sum.elim q t ∘ e) (besideMatch e a) (besideMatch e a'))
    (besideMatch e (stackMatch q a a'))
    besideIsoFront.hom.f besideIsoBack.hom.f
  /-- Inverse `SameEntries` for stacking beside parallel strands. -/
  beside_stack_inv : SameEntries
    (besideMatch e (stackMatch q a a'))
    (stackMatch (Sum.elim q t ∘ e) (besideMatch e a) (besideMatch e a'))
    besideIsoFront.inv.f besideIsoBack.inv.f
  /-- Matched `unitBelow` recut for `wordMatch s w` (forward and inverse). -/
  word_unitBelow :
    SameEntries (wordMatch (P := P) (k := k) s w)
      (stackMatch s (wordMatch s w) (.refl (.flat strands)))
      (unitBelow s (frontWord s w)).matrix (unitBelow s (backWord s w)).matrix ∧
    SameEntries (stackMatch s (wordMatch s w) (.refl (.flat strands)))
      (wordMatch (P := P) (k := k) s w)
      (unitBelow s (frontWord s w)).inverse (unitBelow s (backWord s w)).inverse
  /-- Matched `unitAbove` recut for `wordMatch s w` (forward and inverse). -/
  word_unitAbove :
    SameEntries (wordMatch (P := P) (k := k) s w)
      (stackMatch s (.refl (.flat strands)) (wordMatch s w))
      (unitAbove s (frontWord s w)).matrix (unitAbove s (backWord s w)).matrix ∧
    SameEntries (stackMatch s (.refl (.flat strands)) (wordMatch s w))
      (wordMatch (P := P) (k := k) s w)
      (unitAbove s (frontWord s w)).inverse (unitAbove s (backWord s w)).inverse

/-- Canonical constructor for `RecutParityBesideUniformPackage`. -/
def recutParityBesideUniformPackage {C B S : Type} [Fintype C] [DecidableEq C]
    [Fintype S] [DecidableEq S]
    (s : C → Bool) (e : C ≃ B ⊕ S) (q : B → Bool) (t : S → Bool)
    {A A₁ A' A₁' : Diagram P k B} (a : A.Match A₁) (a' : A'.Match A₁')
    (ha : a.SameParity) (ha' : a'.SameParity) (w : List (SweepLetter C)) :
    RecutParityBesideUniformPackage (P := P) (k := k) s e q t A A₁ A' A₁' a a' w where
  besideIsoFront := besideStack e q t A A'
  besideIsoBack := besideStack e q t A₁ A₁'
  stack_parity := ha.stack q ha'
  beside_parity := ⟨besideMatch_sameParity e ha, besideMatch_sameParity e ha'⟩
  word_parity := wordMatch_sameParity s w
  word_uniform := uniform_wordMatch s w
  beside_stack_hom := besideStack_sameEntries e q t a a' ha'
  beside_stack_inv := besideStack_sameEntries_inv e q t a a' ha'
  word_unitBelow := ⟨pullback_unitBelow s (wordMatch s w),
    pullback_unitBelow_inv s (wordMatch s w)⟩
  word_unitAbove := ⟨pullback_unitAbove s (wordMatch s w),
    pullback_unitAbove_inv s (wordMatch s w)⟩

end RecutParityBesideUniform

/-!
### Section 2: Partial Trace Closure, Trace Matching & Closed-Stack Rotation
-/

section PartialTraceAndRotation

/-! #### 2.1 Partial trace web, arc, and reordering combinatorics (`PartialTrace`) -/

section PartialTracePure

variable {R : Type} [CommRing R] {P : Pigments R} {k : Type} {C B : Type}

/-- Every open cut is distinct from the closed strand `e.symm (.inr ())`. -/
theorem closedCuts_ne_closedStrand (e : C ≃ B ⊕ Unit) (b : B) :
    closedCuts e b ≠ e.symm (.inr ()) := fun h =>
  Sum.inl_ne_inr (e.symm.injective h)

/-- The closed strand is not in the range of `closedCuts e`. -/
theorem closedStrand_notMem_range_closedCuts (e : C ≃ B ⊕ Unit) :
    e.symm (.inr ()) ∉ Set.range (closedCuts e) := by
  rintro ⟨b, hb⟩
  exact closedCuts_ne_closedStrand e b hb

/-- `traceSwap` is an involution. -/
theorem traceSwap_involutive (e : C ≃ B ⊕ Unit) (A : Diagram P k C) (W : Diagram P k B)
    (x : Option (A.smoothing.E ⊕ W.smoothing.E)) :
    traceSwap e A W (traceSwap e A W x) = x :=
  swap_apply_self _ _ x

/-- `traceArcs` sends the upper trace arc to `none`. -/
theorem traceArcs_inl_traceArc (e : C ≃ B ⊕ Unit) (A : Diagram P k C) (W : Diagram P k B) :
    traceArcs e A W (.inl (traceArc e A)) = none := by
  rw [traceArcs_inl]
  exact traceSwap_point e A W

/-- `traceArcs` fixes every upper arc distinct from `traceArc e A`. -/
theorem traceArcs_inl_ne (e : C ≃ B ⊕ Unit) (A : Diagram P k C) (W : Diagram P k B)
    {x : A.smoothing.E} (hx : x ≠ traceArc e A) :
    traceArcs e A W (.inl x) = some (.inl x) := by
  rw [traceArcs_inl]
  exact traceSwap_some e A W (fun h => hx (Sum.inl_injective h))

/-- `traceArcs` maps every lower-diagram arc `w` to `some (.inr w)`. -/
theorem traceArcs_lower_eq_some (e : C ≃ B ⊕ Unit) (A : Diagram P k C) (W : Diagram P k B)
    (w : W.smoothing.E) :
    traceArcs e A W (.inr (.inl w)) = some (.inr w) := by
  rw [traceArcs_lower]
  exact traceSwap_some e A W (by simp)

/-- Inverse of `traceArcs` at `none`. -/
theorem traceArcs_symm_none (e : C ≃ B ⊕ Unit) (A : Diagram P k C) (W : Diagram P k B) :
    (traceArcs e A W).symm none = .inl (traceArc e A) := by
  apply (traceArcs e A W).injective
  rw [apply_symm_apply, traceArcs_inl_traceArc]

/-- Inverse of `traceArcs` at `some (tracePoint e A W)`. -/
theorem traceArcs_symm_some_point (e : C ≃ B ⊕ Unit) (A : Diagram P k C) (W : Diagram P k B) :
    (traceArcs e A W).symm (some (tracePoint e A W)) = .inr (.inr ()) := by
  apply (traceArcs e A W).injective
  rw [apply_symm_apply, traceArcs_strand]

/-- `traceInclusion` is injective. -/
theorem traceInclusion_injective (A : Diagram P k C) (W : Diagram P k B) :
    Function.Injective (traceInclusion A W) := by
  rintro (x | x) (y | y) h
  · cases h; rfl
  · cases h
  · cases h
  · cases h; rfl

/-- Evaluation of `Web.recutTail` at the trace point itself. -/
theorem recutTail_tracePoint (e : C ≃ B ⊕ Unit) (A : Diagram P k C) (W : Diagram P k B) :
    Web.recutTail (tracePoint e A W) (tracePoint e A W) = none := by
  rw [recutTail_eq]
  exact traceArcs_inl_traceArc e A W

/-- Inverse equivariance of `traceArcs` with respect to web `next`. -/
theorem traceArcs_next_symm (s : C → Bool) (e : C ≃ B ⊕ Unit)
    (A : Diagram P k C) (W : Diagram P k B)
    (y : Option (A.smoothing.E ⊕ W.smoothing.E)) :
    (traceArcs e A W).symm ((subdividedWeb s e A W).next y) =
      (openWeb s e A W).next ((traceArcs e A W).symm y) := by
  apply (traceArcs e A W).injective
  rw [apply_symm_apply, ← traceArcs_next, apply_symm_apply]

/-- Iterated equivariance of `traceArcs` with respect to `n`-fold web `next`. -/
theorem traceArcs_next_iterate (s : C → Bool) (e : C ≃ B ⊕ Unit)
    (A : Diagram P k C) (W : Diagram P k B) (n : ℕ)
    (x : A.smoothing.E ⊕ (W.smoothing.E ⊕ Unit)) :
    (subdividedWeb s e A W).next^[n] (traceArcs e A W x) =
      traceArcs e A W ((openWeb s e A W).next^[n] x) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    simp only [Function.iterate_succ_apply]
    rw [traceArcs_next, ih]

end PartialTracePure

variable {R : Type} [CommRing R] {P : Pigments R} {k : Type} [CommRing k] [Algebra k R]
  [Invertible (2 : R)]

section PartialTraceReordering

variable {C B : Type}

/-- `traceReordering` has `TransposeSign` with sign `1`. -/
theorem traceReordering_transposeSign (s : C → Bool) (e : C ≃ B ⊕ Unit)
    (A : Diagram P k C) (W : Diagram P k B) :
    TransposeSign (traceReordering s e A W).iso.hom.f (traceReordering s e A W).iso.inv.f
      (fun _ => 1) :=
  TransposeSign.reordering (traceReordering s e A W)

/-- `traceReordering` preserves the resolutions of both `A` and `W`. -/
theorem traceReordering_preserves (s : C → Bool) (e : C ≃ B ⊕ Unit)
    (A : Diagram P k C) (W : Diagram P k B) :
    Preserves (fun i : A.complex.X.ι × (W.complex.X.ι × Unit) => (i.1, i.2.1))
      (fun j : A.complex.X.ι × W.complex.X.ι => j)
      (traceReordering s e A W).iso.hom.f :=
  preserves_reordering (traceReordering s e A W) fun i => (traceReordering_vertex s e A W i).symm

/-- Inverse `traceReordering` preserves the resolutions of both `A` and `W`. -/
theorem traceReordering_preserves_inv (s : C → Bool) (e : C ≃ B ⊕ Unit)
    (A : Diagram P k C) (W : Diagram P k B) :
    Preserves (fun j : A.complex.X.ι × W.complex.X.ι => j)
      (fun i : A.complex.X.ι × (W.complex.X.ι × Unit) => (i.1, i.2.1))
      (traceReordering s e A W).iso.inv.f :=
  iso_inv_preserves (traceReordering_preserves s e A W)

/-- Off-vertex entries of `traceReordering` vanish. -/
theorem traceReordering_hom_of_ne (s : C → Bool) (e : C ≃ B ⊕ Unit)
    (A : Diagram P k C) (W : Diagram P k B)
    {i : (traceStack s e A W).complex.X.ι} {j : (closedStack s e A W).complex.X.ι}
    (hij : (i.1, i.2.1) ≠ j) :
    (traceReordering s e A W).iso.hom.f i j = 0 := by
  refine reordering_hom_of_ne (traceReordering s e A W) ?_
  rw [traceReordering_vertex]
  exact hij

end PartialTraceReordering

/-! #### 2.2 Trace matching & uniform compatibility (`TraceMatch`) -/

section TraceMatchAlgebra

variable {C B : Type}

/-- Inverse `SameEntries` for `traceReordering`. -/
theorem traceReordering_sameEntries_inv (s : C → Bool) (e : C ≃ B ⊕ Unit)
    {A A' : Diagram P k C} {W W' : Diagram P k B}
    {a : A.Match A'} {w : W.Match W'}
    {α : A.smoothing.E ≃ A'.smoothing.E} {β : W.smoothing.E ≃ W'.smoothing.E}
    (ha : a.Uniform α) (hw : w.Uniform β) (hp : α (traceArc e A) = traceArc e A') :
    SameEntries (closedStackMatch (s := s) (e := e) a w)
      (traceStackMatch (s := s) (e := e) a w)
      (traceReordering s e A W).iso.inv.f (traceReordering s e A' W').iso.inv.f :=
  (traceReordering_sameEntries ha hw hp).inv

/-- `traceReordering_sameEntries` for reflexive matches. -/
theorem traceReordering_sameEntries_refl (s : C → Bool) (e : C ≃ B ⊕ Unit)
    (A : Diagram P k C) (W : Diagram P k B) :
    SameEntries (traceStackMatch (s := s) (e := e) (.refl A) (.refl W))
      (closedStackMatch (s := s) (e := e) (.refl A) (.refl W))
      (traceReordering s e A W).iso.hom.f (traceReordering s e A W).iso.hom.f :=
  traceReordering_sameEntries (Diagram.Match.uniform_refl A) (Diagram.Match.uniform_refl W) rfl

omit [CommRing k] [Algebra k R] [Invertible (2 : R)] in
/-- Positive and negative `strandCrossing` diagrams share the exact same `traceArc`. -/
theorem traceArc_strandCrossing [Fintype C] [DecidableEq C] (e : C ≃ B ⊕ Unit)
    {a b : C} (h : a ≠ b) :
    traceArc e (strandCrossing (P := P) (k := k) h true) =
      traceArc e (strandCrossing (P := P) (k := k) h false) :=
  rfl

/-- **Cross-Leaf Trace-Matching Theorem (`traceReordering_sameEntries_strandCrossing`)**:
Closing the strand beside any uniform matched lower diagram `W` below a matched positive/negative
`strandCrossing` has identical matrix entries in the front and back diagrams. -/
theorem traceReordering_sameEntries_strandCrossing [Fintype C] [DecidableEq C]
    (s : C → Bool) (e : C ≃ B ⊕ Unit) {a b : C} (h : a ≠ b)
    {W W' : Diagram P k B} {w : W.Match W'} {β : W.smoothing.E ≃ W'.smoothing.E}
    (hw : w.Uniform β) :
    SameEntries (traceStackMatch (s := s) (e := e) (strandChange h) w)
      (closedStackMatch (s := s) (e := e) (strandChange h) w)
      (traceReordering s e (strandCrossing h true) W).iso.hom.f
      (traceReordering s e (strandCrossing h false) W').iso.hom.f :=
  traceReordering_sameEntries (uniform_strandChange h) hw rfl

/-- Inverse direction of `traceReordering_sameEntries_strandCrossing`. -/
theorem traceReordering_sameEntries_strandCrossing_inv [Fintype C] [DecidableEq C]
    (s : C → Bool) (e : C ≃ B ⊕ Unit) {a b : C} (h : a ≠ b)
    {W W' : Diagram P k B} {w : W.Match W'} {β : W.smoothing.E ≃ W'.smoothing.E}
    (hw : w.Uniform β) :
    SameEntries (closedStackMatch (s := s) (e := e) (strandChange h) w)
      (traceStackMatch (s := s) (e := e) (strandChange h) w)
      (traceReordering s e (strandCrossing h true) W).iso.inv.f
      (traceReordering s e (strandCrossing h false) W').iso.inv.f :=
  (traceReordering_sameEntries_strandCrossing s e h hw).inv

/-- Any `Reordering` preserving crossing order has sign `1` at every resolution and its
inverse agrees with its entrywise transpose. -/
theorem reordering_order_preserving_sign_and_transpose {D E : Diagram P k C}
    (ρ : D.Reordering E) (h : ∀ x y, D.Before x y → ρ.order x y) :
    (∀ j, ρ.sign j = 1) ∧ TransposeSign ρ.iso.hom.f ρ.iso.inv.f (fun _ => 1) :=
  ⟨fun j => Reordering.sign_eq_one_of_order ρ h j, TransposeSign.reordering ρ⟩

end TraceMatchAlgebra

/-! #### 2.3 Closed-stack rotation calculus & matched rotation (`Rotation`) -/

section RotationCalculus

variable {C B : Type} [Fintype C]

/-- Applying `rotateReordering_vertex` twice returns to the original resolution. -/
theorem rotateReordering_vertex_involutive (s t : C → Bool) (f : B ↪ C)
    (A D : Diagram P k C) (h : ∀ b, t (f b) = !s (f b))
    (i : (Diagram.close f (stack s A D)).complex.X.ι) :
    (rotateReordering t s f D A (fun b => by rw [h b, Bool.not_not])).vertex
      ((rotateReordering s t f A D h).vertex i) = i := by
  rw [rotateReordering_vertex, rotateReordering_vertex]
  cases i
  rfl

/-- **Exact Koszul Sign of Closed-Stack Rotation (`rotateReordering_sign`)**:
Rotating `A` above `D` to `D` above `A` introduces the exact Koszul sign
`(-1)^(deg A * deg D)` at every resolution. -/
theorem rotateReordering_sign (s t : C → Bool) (f : B ↪ C) (A D : Diagram P k C)
    (h : ∀ b, t (f b) = !s (f b))
    (j : (Diagram.close f (stack t D A)).complex.X.ι) :
    (rotateReordering s t f A D h).sign j =
      (A.complex.deg j.2 * D.complex.deg j.1).negOnePow := by
  classical
  change Koszul.reorderSign (Sum.Lex A.Before D.Before)
    (fun x y => Sum.Lex D.Before A.Before (sumComm A.Crossing D.Crossing x)
      (sumComm A.Crossing D.Crossing y))
    (fun c => (Diagram.close f (stack t D A)).degrees j (sumComm A.Crossing D.Crossing c)) = _
  unfold Koszul.reorderSign
  rw [Fintype.prod_sum_type]
  refine (congrArg₂ (· * ·) ?_ ?_).trans
    ((mul_one (∏ x : A.Crossing, ∏ y : D.Crossing,
      (A.degrees j.2 x * D.degrees j.1 y).negOnePow)).trans ?_)
  · refine Finset.prod_congr rfl fun x _ => ?_
    rw [Fintype.prod_sum_type]
    refine (congrArg₂ (· * ·) ?_ ?_).trans
      (one_mul (∏ y : D.Crossing, (A.degrees j.2 x * D.degrees j.1 y).negOnePow))
    · refine Finset.prod_eq_one fun y _ => ite_eq_right ?_
      rintro ⟨h₁, h₂⟩
      cases h₁ with | inl h₁ => cases h₂ with | inr h₂ => exact asymm h₁ h₂
    · refine Finset.prod_congr rfl fun y _ => ?_
      exact ite_eq_left ⟨Sum.Lex.sep x y, Sum.Lex.sep y x⟩
  · refine Finset.prod_eq_one fun x _ => Finset.prod_eq_one fun y _ => ite_eq_right ?_
    rintro ⟨h₁, h₂⟩
    rcases y with y | y
    · cases h₁
    · cases h₁ with | inr h₁ => cases h₂ with | inl h₂ => exact asymm h₁ h₂
  calc
    (∏ x : A.Crossing, ∏ y : D.Crossing, (A.degrees j.2 x * D.degrees j.1 y).negOnePow)
        = ∏ x : A.Crossing, (∑ y : D.Crossing, A.degrees j.2 x * D.degrees j.1 y).negOnePow := by
          refine Finset.prod_congr rfl fun x _ => (negOnePow_fintype_sum _).symm
    _ = (∑ x : A.Crossing, ∑ y : D.Crossing, A.degrees j.2 x * D.degrees j.1 y).negOnePow :=
          (negOnePow_fintype_sum _).symm
    _ = ((∑ x : A.Crossing, A.degrees j.2 x) * ∑ y : D.Crossing, D.degrees j.1 y).negOnePow := by
          congr 1
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun x _ => (Finset.mul_sum _ _ _).symm
    _ = (A.complex.deg j.2 * D.complex.deg j.1).negOnePow := by
          rw [A.deg_eq_sum j.2, D.deg_eq_sum j.1]

/-- **Cross-Leaf Matched Rotation Theorem (`rotateReordering_sameEntries`)**:
Rotating a closed stack of matched diagrams has identical matrix entries in front and back
diagrams whenever both matches are uniform and preserve homological degree parity. -/
theorem rotateReordering_sameEntries (s t : C → Bool) (f : B ↪ C)
    {A A' D D' : Diagram P k C} (a : A.Match A') (d : D.Match D')
    {α : A.smoothing.E ≃ A'.smoothing.E} {δ : D.smoothing.E ≃ D'.smoothing.E}
    (haU : a.Uniform α) (hdU : d.Uniform δ) (haP : a.SameParity) (hdP : d.SameParity)
    (h : ∀ b, t (f b) = !s (f b)) :
    SameEntries ((stackMatch s a d).close f) ((stackMatch t d a).close f)
      (rotateReordering s t f A D h).iso.hom.f
      (rotateReordering s t f A' D' h).iso.hom.f := by
  refine reordering_sameEntries_of_uniform (rotateReordering s t f A D h)
    (rotateReordering s t f A' D' h) ((stackMatch s a d).close f) ((stackMatch t d a).close f)
    ((uniform_stackMatch s haU hdU).close f) ((uniform_stackMatch t hdU haU).close f)
    (fun i => by rw [rotateReordering_vertex, rotateReordering_vertex]; rfl)
    (fun j => by
      rw [rotateReordering_sign, rotateReordering_sign]
      exact negOnePow_mul_congr (haP j.2) (hdP j.1))
    (sumCongr δ α)
    (fun x => by rcases x with x | x <;> rfl)
    (fun x => by rcases x with x | x <;> rfl)

/-- Inverse direction of `rotateReordering_sameEntries`. -/
theorem rotateReordering_sameEntries_inv (s t : C → Bool) (f : B ↪ C)
    {A A' D D' : Diagram P k C} (a : A.Match A') (d : D.Match D')
    {α : A.smoothing.E ≃ A'.smoothing.E} {δ : D.smoothing.E ≃ D'.smoothing.E}
    (haU : a.Uniform α) (hdU : d.Uniform δ) (haP : a.SameParity) (hdP : d.SameParity)
    (h : ∀ b, t (f b) = !s (f b)) :
    SameEntries ((stackMatch t d a).close f) ((stackMatch s a d).close f)
      (rotateReordering s t f A D h).iso.inv.f
      (rotateReordering s t f A' D' h).iso.inv.f :=
  (rotateReordering_sameEntries s t f a d haU hdU haP hdP h).inv

/-- `rotateReordering` has `TransposeSign` with sign `1`. -/
theorem rotateReordering_transposeSign (s t : C → Bool) (f : B ↪ C)
    (A D : Diagram P k C) (h : ∀ b, t (f b) = !s (f b)) :
    TransposeSign (rotateReordering s t f A D h).iso.hom.f
      (rotateReordering s t f A D h).iso.inv.f (fun _ => 1) :=
  TransposeSign.reordering (rotateReordering s t f A D h)

/-- `rotateReordering` preserves the swapped resolution pair. -/
theorem rotateReordering_preserves (s t : C → Bool) (f : B ↪ C)
    (A D : Diagram P k C) (h : ∀ b, t (f b) = !s (f b)) :
    Preserves (fun i : A.complex.X.ι × D.complex.X.ι => (i.2, i.1))
      (fun j : D.complex.X.ι × A.complex.X.ι => j)
      (rotateReordering s t f A D h).iso.hom.f :=
  preserves_reordering (rotateReordering s t f A D h) fun i =>
    (rotateReordering_vertex s t f A D h i).symm

/-- Inverse `rotateReordering` preserves the swapped resolution pair. -/
theorem rotateReordering_preserves_inv (s t : C → Bool) (f : B ↪ C)
    (A D : Diagram P k C) (h : ∀ b, t (f b) = !s (f b)) :
    Preserves (fun j : D.complex.X.ι × A.complex.X.ι => j)
      (fun i : A.complex.X.ι × D.complex.X.ι => (i.2, i.1))
      (rotateReordering s t f A D h).iso.inv.f :=
  iso_inv_preserves (rotateReordering_preserves s t f A D h)

/-- Double rotation of a closed stack has `TransposeSign` with sign `1` and preserves every
resolution identically. -/
theorem double_rotate_sign_and_preserves (s t : C → Bool) (f : B ↪ C)
    (A D : Diagram P k C) (h : ∀ b, t (f b) = !s (f b)) :
    let r₁ := (rotateReordering s t f A D h).iso
    let r₂ := (rotateReordering t s f D A (fun b => by rw [h b, Bool.not_not])).iso
    TransposeSign (r₁ ≪≫ r₂).hom.f (r₁ ≪≫ r₂).inv.f (fun _ => 1) ∧
    Preserves (id : A.complex.X.ι × D.complex.X.ι → _) id (r₁ ≪≫ r₂).hom.f := by
  refine ⟨?_, ?_⟩
  · have h₁ := rotateReordering_transposeSign s t f A D h
    have h₂ := rotateReordering_transposeSign t s f D A (fun b => by rw [h b, Bool.not_not])
    have hc := h₁.comp h₂ (t := fun _ => 1) fun _ _ _ => rfl
    intro i j σ τ
    exact (hc i j σ τ).trans (congrArg (· * _) (mul_one _))
  · have h₁ : Preserves (id : A.complex.X.ι × D.complex.X.ι → _)
        (fun j : D.complex.X.ι × A.complex.X.ι => (j.2, j.1))
        (rotateReordering s t f A D h).iso.hom.f :=
      (rotateReordering_preserves s t f A D h).postcomp Prod.swap
    exact h₁.comp (rotateReordering_preserves t s f D A (fun b => by rw [h b, Bool.not_not]))

/-- **Composite Rotation-to-Partial-Trace Isomorphism (`rotateToTraceIso`)**:
Rotates a closed stack `(beside e Z)` above `X` to `X` above `(beside e Z)`, then applies
`traceReordering` to close the strand at `X` (the first two steps of `finalCurl`). -/
def rotateToTraceIso (s : C → Bool) (e : C ≃ B ⊕ Unit)
    (X : Diagram P k C) (Z : Diagram P k B) :
    (Diagram.close (Function.Embedding.ofIsEmpty (α := Empty))
      (stack s (beside e Z) X)).complex ≅ (closedStack s e X Z).complex :=
  (rotateReordering s s .ofIsEmpty (beside e Z) X (fun b : Empty => b.elim)).iso ≪≫
    (traceReordering s e X Z).iso

/-- `rotateToTraceIso` has `TransposeSign` with sign `1`. -/
theorem rotateToTraceIso_transposeSign (s : C → Bool) (e : C ≃ B ⊕ Unit)
    (X : Diagram P k C) (Z : Diagram P k B) :
    TransposeSign (rotateToTraceIso s e X Z).hom.f (rotateToTraceIso s e X Z).inv.f
      (fun _ => 1) := by
  have h₁ := rotateReordering_transposeSign s s .ofIsEmpty (beside e Z) X (fun b : Empty => b.elim)
  have h₂ := traceReordering_transposeSign s e X Z
  have hc := h₁.comp h₂ (t := fun _ => 1) fun _ _ _ => rfl
  intro i j σ τ
  exact (hc i j σ τ).trans (congrArg (· * _) (mul_one _))

/-- `rotateToTraceIso` preserves the `(X, Z)` resolution pair. -/
theorem rotateToTraceIso_preserves (s : C → Bool) (e : C ≃ B ⊕ Unit)
    (X : Diagram P k C) (Z : Diagram P k B) :
    Preserves (fun i : (Z.complex.X.ι × Unit) × X.complex.X.ι => (i.2, i.1.1))
      (fun j : X.complex.X.ι × Z.complex.X.ι => j)
      (rotateToTraceIso s e X Z).hom.f := by
  have h₁ : Preserves (fun i : (Z.complex.X.ι × Unit) × X.complex.X.ι => (i.2, i.1.1))
      (fun j : X.complex.X.ι × (Z.complex.X.ι × Unit) => (j.1, j.2.1))
      (rotateReordering s s .ofIsEmpty (beside e Z) X (fun b : Empty => b.elim)).iso.hom.f :=
    (rotateReordering_preserves s s .ofIsEmpty (beside e Z) X
      (fun b : Empty => b.elim)).postcomp fun j => (j.1, j.2.1)
  exact h₁.comp (traceReordering_preserves s e X Z)

/-- **Cross-Leaf Matched Rotation-to-Trace Theorem (`rotateToTraceIso_sameEntries`)**:
For uniform parity-preserving matches `x : X.Match X'` (preserving `traceArc`) and `z : Z.Match Z'`,
the composite rotation-and-partial-trace isomorphism has `SameEntries`. -/
theorem rotateToTraceIso_sameEntries (s : C → Bool) (e : C ≃ B ⊕ Unit)
    {X X' : Diagram P k C} {Z Z' : Diagram P k B}
    (x : X.Match X') (z : Z.Match Z')
    {ξ : X.smoothing.E ≃ X'.smoothing.E} {ζ : Z.smoothing.E ≃ Z'.smoothing.E}
    (hxU : x.Uniform ξ) (hzU : z.Uniform ζ) (hxP : x.SameParity) (hzP : z.SameParity)
    (hp : ξ (traceArc e X) = traceArc e X') :
    SameEntries ((stackMatch s (besideMatch e z) x).close .ofIsEmpty)
      (closedStackMatch (s := s) (e := e) x z)
      (rotateToTraceIso s e X Z).hom.f (rotateToTraceIso s e X' Z').hom.f := by
  have h₁ := rotateReordering_sameEntries s s .ofIsEmpty (besideMatch e z) x
    (uniform_besideMatch e hzU) hxU (besideMatch_sameParity e hzP) hxP
    (fun b : Empty => b.elim)
  have h₂ := traceReordering_sameEntries (s := s) (e := e) hxU hzU hp
  exact h₁.comp h₂

end RotationCalculus

/-! #### 2.4 Bundled Section 2 Package: `PartialTraceRotationPackage` -/

/-- **Section 2 Bundled Package (`PartialTraceRotationPackage`)**:
Unifies partial trace closure (`PartialTrace`), trace matching (`TraceMatch`), and closed-stack
rotation (`Rotation`), together with the matched `rotateToTraceIso` pipeline. -/
structure PartialTraceRotationPackage {C B : Type} [Fintype C]
    (s : C → Bool) (e : C ≃ B ⊕ Unit)
    (X X' : Diagram P k C) (Z Z' : Diagram P k B)
    (x : X.Match X') (z : Z.Match Z') where
  /-- Composite rotation-to-trace isomorphism for the front diagrams. -/
  rotateTraceFront : (Diagram.close (Function.Embedding.ofIsEmpty (α := Empty))
    (stack s (beside e Z) X)).complex ≅ (closedStack s e X Z).complex
  /-- Composite rotation-to-trace isomorphism for the back diagrams. -/
  rotateTraceBack : (Diagram.close (Function.Embedding.ofIsEmpty (α := Empty))
    (stack s (beside e Z') X')).complex ≅ (closedStack s e X' Z').complex
  /-- Equivariance of `traceArcs` with respect to web successors. -/
  trace_next : ∀ y, (subdividedWeb s e X Z).next (traceArcs e X Z y) =
    traceArcs e X Z ((openWeb s e X Z).next y)
  /-- `traceReordering` has Koszul sign `1` at every resolution. -/
  trace_sign_one : ∀ j, (traceReordering s e X Z).sign j = 1
  /-- `traceReordering` has `SameEntries` (forward and inverse). -/
  trace_sameEntries :
    SameEntries (traceStackMatch (s := s) (e := e) x z)
      (closedStackMatch (s := s) (e := e) x z)
      (traceReordering s e X Z).iso.hom.f (traceReordering s e X' Z').iso.hom.f ∧
    SameEntries (closedStackMatch (s := s) (e := e) x z)
      (traceStackMatch (s := s) (e := e) x z)
      (traceReordering s e X Z).iso.inv.f (traceReordering s e X' Z').iso.inv.f
  /-- Exact Koszul sign formula for closed-stack rotation. -/
  rotate_sign : ∀ j,
    (rotateReordering s s .ofIsEmpty (beside e Z) X (fun b : Empty => b.elim)).sign j =
      ((beside e Z).complex.deg j.2 * X.complex.deg j.1).negOnePow
  /-- `rotateReordering` has `SameEntries` for matched `(beside e Z, X)`. -/
  rotate_sameEntries :
    SameEntries ((stackMatch s (besideMatch e z) x).close .ofIsEmpty)
      (traceStackMatch (s := s) (e := e) x z)
      (rotateReordering s s .ofIsEmpty (beside e Z) X (fun b : Empty => b.elim)).iso.hom.f
      (rotateReordering s s .ofIsEmpty (beside e Z') X' (fun b : Empty => b.elim)).iso.hom.f
  /-- Composite `rotateToTraceIso` has `SameEntries`, sign-`1` `TransposeSign`, and resolution
  preservation. -/
  rotate_to_trace :
    SameEntries ((stackMatch s (besideMatch e z) x).close .ofIsEmpty)
      (closedStackMatch (s := s) (e := e) x z)
      rotateTraceFront.hom.f rotateTraceBack.hom.f ∧
    TransposeSign rotateTraceFront.hom.f rotateTraceFront.inv.f (fun _ => 1) ∧
    Preserves (fun i : (Z.complex.X.ι × Unit) × X.complex.X.ι => (i.2, i.1.1))
      (fun j : X.complex.X.ι × Z.complex.X.ι => j)
      rotateTraceFront.hom.f

/-- Canonical constructor for `PartialTraceRotationPackage`. -/
def partialTraceRotationPackage {C B : Type} [Fintype C]
    (s : C → Bool) (e : C ≃ B ⊕ Unit)
    {X X' : Diagram P k C} {Z Z' : Diagram P k B}
    (x : X.Match X') (z : Z.Match Z')
    {ξ : X.smoothing.E ≃ X'.smoothing.E} {ζ : Z.smoothing.E ≃ Z'.smoothing.E}
    (hxU : x.Uniform ξ) (hzU : z.Uniform ζ) (hxP : x.SameParity) (hzP : z.SameParity)
    (hp : ξ (traceArc e X) = traceArc e X') :
    PartialTraceRotationPackage (P := P) (k := k) s e X X' Z Z' x z where
  rotateTraceFront := rotateToTraceIso s e X Z
  rotateTraceBack := rotateToTraceIso s e X' Z'
  trace_next := traceArcs_next s e X Z
  trace_sign_one := traceReordering_sign s e X Z
  trace_sameEntries := ⟨traceReordering_sameEntries hxU hzU hp,
    traceReordering_sameEntries_inv s e hxU hzU hp⟩
  rotate_sign := rotateReordering_sign s s .ofIsEmpty (beside e Z) X (fun b : Empty => b.elim)
  rotate_sameEntries := rotateReordering_sameEntries s s .ofIsEmpty (besideMatch e z) x
    (uniform_besideMatch e hzU) hxU (besideMatch_sameParity e hzP) hxP
    (fun b : Empty => b.elim)
  rotate_to_trace := ⟨rotateToTraceIso_sameEntries s e x z hxU hzU hxP hzP hp,
    rotateToTraceIso_transposeSign s e X Z,
    rotateToTraceIso_preserves s e X Z⟩

end PartialTraceAndRotation

/-!
### Section 3: Distant Exchange, Multi-Strand Crossings & Closed First Curl Beside Strands
-/

section DistantCrossingCurl

variable {R : Type} [CommRing R] {P : Pigments R} {k : Type} [CommRing k] [Algebra k R]
  [Invertible (2 : R)]

/-! #### 3.1 Distant crossing exchange & bilateral preservation (`DistantMatch`) -/

section DistantExchange

variable {C C' : Type}

/-- Inverse `SameEntries` for `tensorIso`. -/
theorem tensorIso_sameEntries_inv {D D' D₁ D₁' : Diagram P k C} {E E' E₁ E₁' : Diagram P k C'}
    {m : D.Match D₁} {m' : D'.Match D₁'} {l : E.Match E₁} {l' : E'.Match E₁'}
    {u : D.complex ≅ D'.complex} {u₁ : D₁.complex ≅ D₁'.complex}
    {v : E.complex ≅ E'.complex} {v₁ : E₁.complex ≅ E₁'.complex}
    (hu : SameEntries m m' u.hom.f u₁.hom.f) (hv : SameEntries l l' v.hom.f v₁.hom.f) :
    SameEntries (m'.tensor l') (m.tensor l) (tensorIso u v).inv.f (tensorIso u₁ v₁).inv.f :=
  (tensorIso_sameEntries hu hv).inv

/-- Inverse `Preserves` for `tensorIso`. -/
theorem tensorIso_inv_preserves {D D' : Diagram P k C} {E E' : Diagram P k C'}
    {u : D.complex ≅ D'.complex} {v : E.complex ≅ E'.complex} {T U : Type*}
    {s : D.complex.X.ι → T} {s' : D'.complex.X.ι → T} {t : E.complex.X.ι → U}
    {t' : E'.complex.X.ι → U} (hu : Preserves s s' u.hom.f) (hv : Preserves t t' v.hom.f) :
    Preserves (fun i : D'.complex.X.ι × E'.complex.X.ι => (s' i.1, t' i.2))
      (fun i : D.complex.X.ι × E.complex.X.ι => (s i.1, t i.2)) (tensorIso u v).inv.f :=
  iso_inv_preserves (tensorIso_preserves hu hv)

/-- Inverse `interchange` preserves all four component resolutions. -/
theorem interchange_inv_preserves_all (s : C → Bool) (t : C' → Bool) (A A' : Diagram P k C)
    (B B' : Diagram P k C') {T : Type*}
    (g : (A.complex.X.ι × A'.complex.X.ι) × (B.complex.X.ι × B'.complex.X.ι) → T) :
    Preserves g
      (fun i : (A.complex.X.ι × B.complex.X.ι) × (A'.complex.X.ι × B'.complex.X.ι) =>
        g ((i.1.1, i.2.1), (i.1.2, i.2.2)))
      (interchange s t A B A' B').inv.f :=
  iso_inv_preserves (interchange_preserves_all s t A A' B B' g)

/-- Equivalence between `Preserves` for an isomorphism and its inverse. -/
theorem iso_preserves_iff {X Y : Cx (FoamCat P k C)} {T : Type*} {x : X.X.ι → T}
    {y : Y.X.ι → T} (u : X ≅ Y) :
    Preserves x y u.hom.f ↔ Preserves y x u.inv.f :=
  ⟨iso_inv_preserves, fun h => iso_inv_preserves (u := u.symm) h⟩

variable [Fintype C] [DecidableEq C] [Fintype C'] [DecidableEq C'] (s : C → Bool) (t : C' → Bool)

/-- Inverse `SameEntries` for `distant`. -/
theorem distant_sameEntries_inv {A A' : Diagram P k C} {B B' : Diagram P k C'}
    (a : A.Match A') (b : B.Match B') (ha : a.SameParity) (hb : b.SameParity) :
    SameEntries
      (stackMatch (Sum.elim s t) (Diagram.Match.tensor (.refl strandsDiagram) b)
        (a.tensor (.refl strandsDiagram)))
      (stackMatch (Sum.elim s t) (a.tensor (.refl strandsDiagram))
        (Diagram.Match.tensor (.refl strandsDiagram) b))
      (distant s t A B).inv.f (distant s t A' B').inv.f :=
  (distant_sameEntries s t a b ha hb).inv

/-- Inverse `distant` also preserves both component resolutions. -/
theorem distant_inv_preserves (A : Diagram P k C) (B : Diagram P k C') :
    Preserves (fun i : (Unit × B.complex.X.ι) × (A.complex.X.ι × Unit) => (i.2.1, i.1.2))
      (fun i : (A.complex.X.ι × Unit) × (Unit × B.complex.X.ι) => (i.1.1, i.2.2))
      (distant s t A B).inv.f :=
  iso_inv_preserves (distant_preserves s t A B)

/-- `leftAbove` preserves both component resolutions. -/
theorem leftAbove_preserves (A : Diagram P k C) (B : Diagram P k C') :
    Preserves (fun i : (A.complex.X.ι × Unit) × (Unit × B.complex.X.ι) => (i.1.1, i.2.2))
      (id : A.complex.X.ι × B.complex.X.ι → _) (leftAbove s t A B).hom.f := by
  have a₁ : Preserves id (fun i : A.complex.X.ι × Unit => i.1) (unitBelow s A).iso.hom.f :=
    preserves_recut (unitBelow s A) fun _ => rfl
  have b₁ : Preserves id (fun i : Unit × B.complex.X.ι => i.2) (unitAbove t B).iso.hom.f :=
    preserves_recut (unitAbove t B) fun _ => rfl
  exact (interchange_preserves_all s t A strandsDiagram strandsDiagram B
    fun i => (i.1.1, i.2.2)).comp (iso_inv_preserves (tensorIso_preserves a₁ b₁))

/-- `leftBelow` preserves both component resolutions. -/
theorem leftBelow_preserves (A : Diagram P k C) (B : Diagram P k C') :
    Preserves (fun i : (Unit × B.complex.X.ι) × (A.complex.X.ι × Unit) => (i.2.1, i.1.2))
      (id : A.complex.X.ι × B.complex.X.ι → _) (leftBelow s t A B).hom.f := by
  have a₂ : Preserves id (fun i : Unit × A.complex.X.ι => i.2) (unitAbove s A).iso.hom.f :=
    preserves_recut (unitAbove s A) fun _ => rfl
  have b₂ : Preserves id (fun i : B.complex.X.ι × Unit => i.1) (unitBelow t B).iso.hom.f :=
    preserves_recut (unitBelow t B) fun _ => rfl
  exact (interchange_preserves_all s t strandsDiagram A B strandsDiagram
    fun i => (i.1.2, i.2.1)).comp (iso_inv_preserves (tensorIso_preserves a₂ b₂))

/-- Exchanging two distant `strandCrossing` diagrams has `SameEntries` between front and back. -/
theorem distant_strandCrossing_sameEntries {a b : C} {c d : C'} (h : a ≠ b) (h' : c ≠ d) :
    SameEntries
      (stackMatch (Sum.elim s t) ((strandChange (P := P) (k := k) h).tensor (.refl strandsDiagram))
        (Diagram.Match.tensor (.refl strandsDiagram) (strandChange (P := P) (k := k) h')))
      (stackMatch (Sum.elim s t)
        (Diagram.Match.tensor (.refl strandsDiagram) (strandChange (P := P) (k := k) h'))
        ((strandChange (P := P) (k := k) h).tensor (.refl strandsDiagram)))
      (distant s t (strandCrossing h true) (strandCrossing h' true)).hom.f
      (distant s t (strandCrossing h false) (strandCrossing h' false)).hom.f :=
  distant_sameEntries s t (strandChange h) (strandChange h')
    (strandChange_sameParity h) (strandChange_sameParity h')

/-- Exchanging a `strandCrossing` with a distant mirror-matched diagram has `SameEntries`. -/
theorem distant_mirror_sameEntries (A : Diagram P k C) (B : Diagram P k C') :
    SameEntries
      (stackMatch (Sum.elim s t) (A.mirrorMatch.tensor (.refl strandsDiagram))
        (Diagram.Match.tensor (.refl strandsDiagram) B.mirrorMatch))
      (stackMatch (Sum.elim s t) (Diagram.Match.tensor (.refl strandsDiagram) B.mirrorMatch)
        (A.mirrorMatch.tensor (.refl strandsDiagram)))
      (distant s t A B).hom.f (distant s t A.mirror B.mirror).hom.f :=
  distant_sameEntries s t A.mirrorMatch B.mirrorMatch (.mirror A) (.mirror B)

/-- Round-trip distant exchange equals identity and preserves resolutions identically. -/
theorem distant_roundtrip (A : Diagram P k C) (B : Diagram P k C') :
    (distant s t A B ≪≫ (distant s t A B).symm).hom.f = 𝟙 _ ∧
    Preserves (fun i : (A.complex.X.ι × Unit) × (Unit × B.complex.X.ι) => (i.1.1, i.2.2))
      (fun i : (A.complex.X.ι × Unit) × (Unit × B.complex.X.ι) => (i.1.1, i.2.2))
      (distant s t A B ≪≫ (distant s t A B).symm).hom.f :=
  ⟨congrArg Cx.Hom.f (distant s t A B).hom_inv_id,
   (distant_preserves s t A B).comp (distant_inv_preserves s t A B)⟩

end DistantExchange

/-! #### 3.2 Multi-strand crossings, `crossingBeside` & `crossingOrder` (`StrandCrossing`) -/

section StrandCrossingCalculus

variable {C B S : Type} [Fintype C] [DecidableEq C] [Fintype B] [DecidableEq B]
  [Fintype S] [DecidableEq S]

/-- Matched resolutions under `strandChange` have identical `turnback` status. -/
theorem turnback_strandChange {a b : C} (h : a ≠ b)
    (i : (strandCrossing (P := P) (k := k) h true).complex.X.ι) :
    turnback (P := P) (k := k) h false ((strandChange h).index i) = turnback h true i := by
  cases i <;> rfl

/-- Inverse `crossingBeside` has `SameEntries` between positive and negative crossings. -/
theorem crossingBeside_sameEntries_inv (e : C ≃ B ⊕ S) {a b : C} {c d : B}
    (h : a ≠ b) (h' : c ≠ d) (ha : e a = .inl c) (hb : e b = .inl d) :
    SameEntries (besideMatch e (strandChange (P := P) (k := k) h')) (strandChange h)
      (crossingBeside e h h' ha hb true).inverse
      (crossingBeside e h h' ha hb false).inverse :=
  SameEntries.recut_inverse (crossingBeside_sameEntries e h h' ha hb)

/-- Inverse `crossingBeside` preserves `turnback`. -/
theorem crossingBeside_inv_preserves (e : C ≃ B ⊕ S) {a b : C} {c d : B}
    (h : a ≠ b) (h' : c ≠ d) (ha : e a = .inl c) (hb : e b = .inl d) (p : Bool) :
    Preserves (M := (beside e (strandCrossing (P := P) (k := k) h' p)).complex.X)
      (N := (strandCrossing (P := P) (k := k) h p).complex.X)
      (fun i => turnback h' p i.1) (turnback h p)
      (crossingBeside e h h' ha hb p).inverse :=
  iso_inv_preserves (u := (crossingBeside e h h' ha hb p).iso)
    (crossingBeside_preserves e h h' ha hb p)

/-- `crossingBeside` has `TransposeSign` with sign `1` in both directions. -/
theorem crossingBeside_transposeSign (e : C ≃ B ⊕ S) {a b : C} {c d : B}
    (h : a ≠ b) (h' : c ≠ d) (ha : e a = .inl c) (hb : e b = .inl d) (p : Bool) :
    TransposeSign (crossingBeside (P := P) (k := k) e h h' ha hb p).matrix
      (crossingBeside e h h' ha hb p).inverse (fun _ => 1) ∧
    TransposeSign (crossingBeside (P := P) (k := k) e h h' ha hb p).inverse
      (crossingBeside e h h' ha hb p).matrix (fun _ => 1) :=
  ⟨TransposeSign.recut _, TransposeSign.recut_inverse _⟩

/-- Inverse `crossingOrder` has `SameEntries`. -/
theorem crossingOrder_sameEntries_inv {a b : C} (h : a ≠ b) :
    SameEntries (strandChange (P := P) (k := k) h.symm) (strandChange h)
      (crossingOrder h true).inverse (crossingOrder h false).inverse :=
  SameEntries.recut_inverse (crossingOrder_sameEntries h)

/-- Inverse `crossingOrder` preserves `turnback`. -/
theorem crossingOrder_inv_preserves {a b : C} (h : a ≠ b) (p : Bool) :
    Preserves (turnback (P := P) (k := k) h.symm p) (turnback h p)
      (crossingOrder h p).inverse :=
  iso_inv_preserves (u := (crossingOrder h p).iso) (crossingOrder_preserves h p)

/-- `crossingOrder` has `TransposeSign` with sign `1` in both directions. -/
theorem crossingOrder_transposeSign {a b : C} (h : a ≠ b) (p : Bool) :
    TransposeSign (crossingOrder (P := P) (k := k) h p).matrix
      (crossingOrder h p).inverse (fun _ => 1) ∧
    TransposeSign (crossingOrder (P := P) (k := k) h p).inverse
      (crossingOrder h p).matrix (fun _ => 1) :=
  ⟨TransposeSign.recut _, TransposeSign.recut_inverse _⟩

/-- Round-trip `crossingOrder` (swapping `a, b` twice) has `SameEntries` and preserves
`turnback`. -/
theorem crossingOrder_roundtrip {a b : C} (h : a ≠ b) :
    SameEntries (strandChange (P := P) (k := k) h) (strandChange h)
      ((crossingOrder h true).iso ≪≫ (crossingOrder h.symm true).iso).hom.f
      ((crossingOrder h false).iso ≪≫ (crossingOrder h.symm false).iso).hom.f ∧
    (∀ p, Preserves (turnback (P := P) (k := k) h p) (turnback h p)
      ((crossingOrder h p).iso ≪≫ (crossingOrder h.symm p).iso).hom.f) :=
  ⟨(crossingOrder_sameEntries h).comp (crossingOrder_sameEntries h.symm),
   fun p => (crossingOrder_preserves h p).comp (crossingOrder_preserves h.symm p)⟩

/-- Composing `crossingOrder` with `crossingBeside` preserves `SameEntries`, `turnback`, and
sign-`1` `TransposeSign`. -/
theorem crossingOrder_comp_crossingBeside (e : C ≃ B ⊕ S) {a b : C} {c d : B}
    (h : a ≠ b) (h' : d ≠ c) (ha : e a = .inl c) (hb : e b = .inl d) :
    let iso := fun p => (crossingOrder (P := P) (k := k) h p).iso ≪≫
      (crossingBeside e h.symm h' hb ha p).iso
    SameEntries (strandChange h) (besideMatch e (strandChange h'))
      (iso true).hom.f (iso false).hom.f ∧
    (∀ p, Preserves (turnback h p)
      (fun i : (strandCrossing (P := P) (k := k) h' p).complex.X.ι × Unit => turnback h' p i.1)
      (iso p).hom.f) ∧
    (∀ p, TransposeSign (iso p).hom.f (iso p).inv.f (fun _ => 1)) := by
  refine ⟨(crossingOrder_sameEntries h).comp (crossingBeside_sameEntries e h.symm h' hb ha),
    fun p => (crossingOrder_preserves h p).comp (crossingBeside_preserves e h.symm h' hb ha p),
    fun p => ?_⟩
  have h₁ := TransposeSign.recut (crossingOrder (P := P) (k := k) h p)
  have h₂ := TransposeSign.recut (crossingBeside (P := P) (k := k) e h.symm h' hb ha p)
  have hc := h₁.comp h₂ (t := fun _ => 1) fun _ _ _ => rfl
  intro i j σ τ
  exact (hc i j σ τ).trans (congrArg (· * _) (mul_one _))

end StrandCrossingCalculus

/-! #### 3.3 Closed first crossing as curl beside strands (`CurlBeside`) -/

section CurlBesideCalculus

variable {C B S : Type}

/-- Whether a curl is resolved by its turnback smoothing. -/
def curlTurnback : (p : Bool) → (curl (P := P) (k := k) p).complex.X.ι → Bool
  | true => Bool.not
  | false => id

/-- `curlChange` preserves `curlTurnback`. -/
theorem curlTurnback_curlChange (i : (curl (P := P) (k := k) true).complex.X.ι) :
    curlTurnback (P := P) (k := k) false ((curlChange (P := P) (k := k)).index i) =
      curlTurnback true i := by
  cases i <;> rfl

/-- Inverse of `curlArcs` at `.inl false` recovers the first strand `a`. -/
theorem curlArcs_symm_first {e : C ≃ B ⊕ Unit} {f : B ≃ Unit ⊕ S} {a : C}
    (ha : e a = .inl (f.symm (.inl ()))) :
    (curlArcs e f).symm (.inl false) = a := by
  apply (curlArcs e f).injective
  rw [apply_symm_apply, curlArcs_first ha]

/-- Inverse of `curlArcs` at `.inl true` recovers the closed strand `b`. -/
theorem curlArcs_symm_closed {e : C ≃ B ⊕ Unit} {f : B ≃ Unit ⊕ S} {b : C}
    (hb : e b = .inr ()) :
    (curlArcs e f).symm (.inl true) = b := by
  apply (curlArcs e f).injective
  rw [apply_symm_apply, curlArcs_closed hb]

variable [Fintype C] [DecidableEq C] [Fintype S] [DecidableEq S]

/-- `curlReordering` always has Koszul sign `1`. -/
theorem curlReordering_sign {e : C ≃ B ⊕ Unit} {f : B ≃ Unit ⊕ S} {a b : C}
    (h : a ≠ b) (ha : e a = .inl (f.symm (.inl ()))) (hb : e b = .inr ()) (p : Bool)
    (j : (beside f (curl (P := P) (k := k) p)).complex.X.ι) :
    (curlReordering (P := P) (k := k) h ha hb p).sign j = 1 := by
  cases p <;> exact Reordering.sign_eq_one_of_order _ (fun _ _ h' => (h' : False).elim) j

/-- `curlReordering` has `TransposeSign` with sign `1` (forward and inverse). -/
theorem curlReordering_transposeSign {e : C ≃ B ⊕ Unit} {f : B ≃ Unit ⊕ S} {a b : C}
    (h : a ≠ b) (ha : e a = .inl (f.symm (.inl ()))) (hb : e b = .inr ()) (p : Bool) :
    TransposeSign (curlReordering (P := P) (k := k) h ha hb p).iso.hom.f
      (curlReordering h ha hb p).iso.inv.f (fun _ => 1) ∧
    TransposeSign (curlReordering (P := P) (k := k) h ha hb p).iso.inv.f
      (curlReordering h ha hb p).iso.hom.f (fun _ => 1) :=
  ⟨TransposeSign.reordering _, reordering_transposeSign_inv _⟩

/-- Inverse `SameEntries` for `curlReordering`. -/
theorem curlReordering_sameEntries_inv {e : C ≃ B ⊕ Unit} {f : B ≃ Unit ⊕ S} {a b : C}
    (h : a ≠ b) (ha : e a = .inl (f.symm (.inl ()))) (hb : e b = .inr ()) :
    SameEntries (besideMatch f (curlChange (P := P) (k := k)))
      ((strandChange h).close (closedCuts e))
      (curlReordering h ha hb true).iso.inv.f (curlReordering h ha hb false).iso.inv.f :=
  (curlReordering_sameEntries h ha hb).inv

/-- `curlReordering` preserves the physical `turnback` resolution into `curlTurnback`. -/
theorem curlReordering_preserves {e : C ≃ B ⊕ Unit} {f : B ≃ Unit ⊕ S} {a b : C}
    (h : a ≠ b) (ha : e a = .inl (f.symm (.inl ()))) (hb : e b = .inr ()) (p : Bool) :
    Preserves
      (M := (Diagram.close (closedCuts e) (strandCrossing (P := P) (k := k) h p)).complex.X)
      (N := (beside f (curl (P := P) (k := k) p)).complex.X)
      (turnback (P := P) (k := k) h p)
      (fun j : (curl (P := P) (k := k) p).complex.X.ι × Unit => curlTurnback p j.1)
      (curlReordering (P := P) (k := k) h ha hb p).iso.hom.f := by
  cases p <;> exact preserves_reordering _ fun i => by cases i <;> rfl

/-- Inverse `curlReordering` preserves the physical `turnback` resolution. -/
theorem curlReordering_inv_preserves {e : C ≃ B ⊕ Unit} {f : B ≃ Unit ⊕ S} {a b : C}
    (h : a ≠ b) (ha : e a = .inl (f.symm (.inl ()))) (hb : e b = .inr ()) (p : Bool) :
    Preserves
      (M := (beside f (curl (P := P) (k := k) p)).complex.X)
      (N := (Diagram.close (closedCuts e) (strandCrossing (P := P) (k := k) h p)).complex.X)
      (fun j : (curl (P := P) (k := k) p).complex.X.ι × Unit => curlTurnback p j.1)
      (turnback (P := P) (k := k) h p)
      (curlReordering (P := P) (k := k) h ha hb p).iso.inv.f :=
  iso_inv_preserves (curlReordering_preserves h ha hb p)

/-- **Composite Trace-to-Curl Isomorphism (`traceToCurlIso`)**:
Closes the strand beside a lower diagram `W` below a crossing `strandCrossing h p` and identifies
the closed crossing with a `curl p` beside the remaining strands. -/
def traceToCurlIso (s : C → Bool) {e : C ≃ B ⊕ Unit} {f : B ≃ Unit ⊕ S} {a b : C}
    (h : a ≠ b) (ha : e a = .inl (f.symm (.inl ()))) (hb : e b = .inr ())
    (p : Bool) (W : Diagram P k B) :
    (traceStack s e (strandCrossing (P := P) (k := k) h p) W).complex ≅
      (Diagram.close (Function.Embedding.ofIsEmpty (α := Empty))
        (stack (s ∘ e.symm ∘ Sum.inl) (beside f (curl p)) W)).complex :=
  (traceReordering s e (strandCrossing h p) W).iso ≪≫
    (DiagramContext.close (Function.Embedding.ofIsEmpty (α := Empty))
      (Vertical.above (s ∘ e.symm ∘ Sum.inl) W)).mapIso
      (X := .close (closedCuts e) (strandCrossing h p)) (Y := beside f (curl p))
      (curlReordering h ha hb p).iso

/-- `traceToCurlIso` has `TransposeSign` with sign `1`. -/
theorem traceToCurlIso_transposeSign (s : C → Bool) {e : C ≃ B ⊕ Unit} {f : B ≃ Unit ⊕ S}
    {a b : C} (h : a ≠ b) (ha : e a = .inl (f.symm (.inl ()))) (hb : e b = .inr ())
    (p : Bool) (W : Diagram P k B) :
    TransposeSign (traceToCurlIso (P := P) (k := k) s h ha hb p W).hom.f
      (traceToCurlIso s h ha hb p W).inv.f (fun _ => 1) := by
  have h₁ := traceReordering_transposeSign s e (strandCrossing (P := P) (k := k) h p) W
  have h₂ := (curlReordering_transposeSign (P := P) (k := k) h ha hb p).1.map
    (.close (Function.Embedding.ofIsEmpty (α := Empty)) (Vertical.above (s ∘ e.symm ∘ Sum.inl) W))
  have hc := h₁.comp h₂ (t := fun _ => 1) fun _ _ _ => rfl
  intro i j σ τ
  exact (hc i j σ τ).trans (congrArg (· * _) (mul_one _))

/-- `traceToCurlIso` preserves both the physical `turnback` bit and `W`'s resolution. -/
theorem traceToCurlIso_preserves (s : C → Bool) {e : C ≃ B ⊕ Unit} {f : B ≃ Unit ⊕ S}
    {a b : C} (h : a ≠ b) (ha : e a = .inl (f.symm (.inl ()))) (hb : e b = .inr ())
    (p : Bool) (W : Diagram P k B) :
    Preserves
      (fun i : (strandCrossing (P := P) (k := k) h p).complex.X.ι × (W.complex.X.ι × Unit) =>
        (turnback h p i.1, i.2.1))
      (fun j : ((curl (P := P) (k := k) p).complex.X.ι × Unit) × W.complex.X.ι =>
        (curlTurnback p j.1.1, j.2))
      (traceToCurlIso (P := P) (k := k) s h ha hb p W).hom.f := by
  let H : DiagramContext P k B Empty :=
    .close (Function.Embedding.ofIsEmpty (α := Empty)) (Vertical.above (s ∘ e.symm ∘ Sum.inl) W)
  have h₁ : Preserves
      (fun i : (strandCrossing (P := P) (k := k) h p).complex.X.ι × (W.complex.X.ι × Unit) =>
        (turnback h p i.1, i.2.1))
      (fun j : (strandCrossing (P := P) (k := k) h p).complex.X.ι × W.complex.X.ι =>
        (turnback h p j.1, j.2))
      (traceReordering s e (strandCrossing (P := P) (k := k) h p) W).iso.hom.f :=
    (traceReordering_preserves s e (strandCrossing (P := P) (k := k) h p) W).postcomp
      fun j => (turnback h p j.1, j.2)
  have h₂ : Preserves
      (fun j : (strandCrossing (P := P) (k := k) h p).complex.X.ι × W.complex.X.ι =>
        (turnback h p j.1, j.2))
      (fun j : ((curl (P := P) (k := k) p).complex.X.ι × Unit) × W.complex.X.ι =>
        (curlTurnback p j.1.1, j.2))
      (H.map (X := .close (closedCuts e) (strandCrossing h p)) (Y := beside f (curl p))
        (curlReordering (P := P) (k := k) h ha hb p).iso.hom).f := by
    intro i j hij
    have hl : turnback h p i.1 = curlTurnback p j.1.1 :=
      preserves_localState (curlReordering_preserves (P := P) (k := k) h ha hb p) H i j hij
    have hs : ((), i.2) = ((), j.2) := H.map_preserves_spectator
      (X := .close (closedCuts e) (strandCrossing h p)) (Y := beside f (curl p))
      (curlReordering (P := P) (k := k) h ha hb p).iso.hom i j hij
    have hs₂ : i.2 = j.2 := congrArg Prod.snd hs
    exact Prod.ext hl hs₂
  exact h₁.comp h₂

/-- **Cross-Leaf Trace-to-Curl Matching Theorem (`traceToCurlIso_sameEntries`)**:
For any uniform matched lower diagram `W`, the composite partial-trace-and-curl isomorphism has
`SameEntries` between front (`true`) and back (`false`) diagrams. -/
theorem traceToCurlIso_sameEntries (s : C → Bool) {e : C ≃ B ⊕ Unit} {f : B ≃ Unit ⊕ S}
    {a b : C} (h : a ≠ b) (ha : e a = .inl (f.symm (.inl ()))) (hb : e b = .inr ())
    {W W' : Diagram P k B} {w : W.Match W'} {β : W.smoothing.E ≃ W'.smoothing.E}
    (hw : w.Uniform β) :
    SameEntries (traceStackMatch (s := s) (e := e) (strandChange h) w)
      ((stackMatch (s ∘ e.symm ∘ Sum.inl) (besideMatch f curlChange) w).close .ofIsEmpty)
      (traceToCurlIso (P := P) (k := k) s h ha hb true W).hom.f
      (traceToCurlIso s h ha hb false W').hom.f := by
  let Hmatch : (DiagramContext.close (Function.Embedding.ofIsEmpty (α := Empty))
      (Vertical.above (s ∘ e.symm ∘ Sum.inl) W)).Match
      (DiagramContext.close (Function.Embedding.ofIsEmpty (α := Empty))
        (Vertical.above (s ∘ e.symm ∘ Sum.inl) W')) :=
    .close (Function.Embedding.ofIsEmpty (α := Empty)) (.close _ (.reglue _ (.left .hole w)))
  have h₁ := traceReordering_sameEntries_strandCrossing s e h hw
  have h₂ := (curlReordering_sameEntries h ha hb).map Hmatch
  exact h₁.comp h₂

end CurlBesideCalculus

/-! #### 3.4 Bundled Section 3 Package: `DistantCrossingCurlPackage` -/

/-- **Section 3 Bundled Package (`DistantCrossingCurlPackage`)**:
Unifies distant crossing exchange (`DistantMatch`), multi-strand crossing recuts and ordering
(`StrandCrossing`), and the closed-first-crossing curl identification (`CurlBeside`). -/
structure DistantCrossingCurlPackage {C B S C' : Type}
    [Fintype C] [DecidableEq C] [Fintype B] [DecidableEq B]
    [Fintype S] [DecidableEq S] [Fintype C'] [DecidableEq C']
    (s : C → Bool) (t : C' → Bool) (e : C ≃ B ⊕ Unit) (f : B ≃ Unit ⊕ S)
    {a b : C} (h : a ≠ b) (ha : e a = .inl (f.symm (.inl ()))) (hb : e b = .inr ())
    {c d : C'} (h' : c ≠ d) (W W' : Diagram P k B) (w : W.Match W') where
  /-- Front composite trace-to-curl isomorphism. -/
  traceCurlFront : (traceStack s e (strandCrossing (P := P) (k := k) h true) W).complex ≅
    (Diagram.close (Function.Embedding.ofIsEmpty (α := Empty))
      (stack (s ∘ e.symm ∘ Sum.inl) (beside f (curl true)) W)).complex
  /-- Back composite trace-to-curl isomorphism. -/
  traceCurlBack : (traceStack s e (strandCrossing (P := P) (k := k) h false) W').complex ≅
    (Diagram.close (Function.Embedding.ofIsEmpty (α := Empty))
      (stack (s ∘ e.symm ∘ Sum.inl) (beside f (curl false)) W')).complex
  /-- Distant crossing exchange `SameEntries` between front and back. -/
  distant_crossings_sameEntries :
    SameEntries
      (stackMatch (Sum.elim s t) ((strandChange (P := P) (k := k) h).tensor (.refl strandsDiagram))
        (Diagram.Match.tensor (.refl strandsDiagram) (strandChange (P := P) (k := k) h')))
      (stackMatch (Sum.elim s t)
        (Diagram.Match.tensor (.refl strandsDiagram) (strandChange (P := P) (k := k) h'))
        ((strandChange (P := P) (k := k) h).tensor (.refl strandsDiagram)))
      (distant s t (strandCrossing h true) (strandCrossing h' true)).hom.f
      (distant s t (strandCrossing h false) (strandCrossing h' false)).hom.f
  /-- Distant crossing exchange preserves both crossing resolutions. -/
  distant_crossings_preserves :
    Preserves
      (fun i : ((strandCrossing (P := P) (k := k) h true).complex.X.ι × Unit) ×
          (Unit × (strandCrossing (P := P) (k := k) h' true).complex.X.ι) => (i.1.1, i.2.2))
      (fun i : (Unit × (strandCrossing (P := P) (k := k) h' true).complex.X.ι) ×
          ((strandCrossing (P := P) (k := k) h true).complex.X.ι × Unit) => (i.2.1, i.1.2))
      (distant s t (strandCrossing (P := P) (k := k) h true)
        (strandCrossing h' true)).hom.f
  /-- `crossingOrder` `SameEntries`, `turnback` preservation, and `TransposeSign`. -/
  order_coherence :
    SameEntries (strandChange (P := P) (k := k) h) (strandChange h.symm)
      (crossingOrder h true).matrix (crossingOrder h false).matrix ∧
    (∀ p, Preserves (turnback (P := P) (k := k) h p) (turnback h.symm p)
      (crossingOrder h p).matrix) ∧
    (∀ p, TransposeSign (crossingOrder (P := P) (k := k) h p).matrix
      (crossingOrder h p).inverse (fun _ => 1))
  /-- `curlReordering` `SameEntries` and sign-`1` `TransposeSign`. -/
  curl_coherence :
    SameEntries ((strandChange (P := P) (k := k) h).close (closedCuts e))
      (besideMatch f curlChange)
      (curlReordering h ha hb true).iso.hom.f (curlReordering h ha hb false).iso.hom.f ∧
    (∀ p, TransposeSign (curlReordering (P := P) (k := k) h ha hb p).iso.hom.f
      (curlReordering h ha hb p).iso.inv.f (fun _ => 1))
  /-- Composite `traceToCurlIso` `SameEntries`, `TransposeSign`, and resolution preservation. -/
  trace_to_curl :
    SameEntries (traceStackMatch (s := s) (e := e) (strandChange h) w)
      ((stackMatch (s ∘ e.symm ∘ Sum.inl) (besideMatch f curlChange) w).close .ofIsEmpty)
      traceCurlFront.hom.f traceCurlBack.hom.f ∧
    TransposeSign traceCurlFront.hom.f traceCurlFront.inv.f (fun _ => 1) ∧
    Preserves
      (fun i : (strandCrossing (P := P) (k := k) h true).complex.X.ι × (W.complex.X.ι × Unit) =>
        (turnback h true i.1, i.2.1))
      (fun j : ((curl (P := P) (k := k) true).complex.X.ι × Unit) × W.complex.X.ι =>
        (curlTurnback true j.1.1, j.2))
      traceCurlFront.hom.f

/-- Canonical constructor for `DistantCrossingCurlPackage`. -/
def distantCrossingCurlPackage {C B S C' : Type}
    [Fintype C] [DecidableEq C] [Fintype B] [DecidableEq B]
    [Fintype S] [DecidableEq S] [Fintype C'] [DecidableEq C']
    (s : C → Bool) (t : C' → Bool) (e : C ≃ B ⊕ Unit) (f : B ≃ Unit ⊕ S)
    {a b : C} (h : a ≠ b) (ha : e a = .inl (f.symm (.inl ()))) (hb : e b = .inr ())
    {c d : C'} (h' : c ≠ d) {W W' : Diagram P k B} (w : W.Match W')
    {β : W.smoothing.E ≃ W'.smoothing.E} (hw : w.Uniform β) :
    DistantCrossingCurlPackage (P := P) (k := k) s t e f h ha hb h' W W' w where
  traceCurlFront := traceToCurlIso s h ha hb true W
  traceCurlBack := traceToCurlIso s h ha hb false W'
  distant_crossings_sameEntries := distant_strandCrossing_sameEntries s t h h'
  distant_crossings_preserves :=
    distant_preserves s t (strandCrossing h true) (strandCrossing h' true)
  order_coherence := ⟨crossingOrder_sameEntries h, crossingOrder_preserves h,
    fun p => (crossingOrder_transposeSign h p).1⟩
  curl_coherence := ⟨curlReordering_sameEntries h ha hb,
    fun p => (curlReordering_transposeSign h ha hb p).1⟩
  trace_to_curl := ⟨traceToCurlIso_sameEntries s h ha hb hw,
    traceToCurlIso_transposeSign s h ha hb true W,
    traceToCurlIso_preserves s h ha hb true W⟩

end DistantCrossingCurl

/-!
### Section 4: Unpadding, Bottom-of-Sweep Step, Level Reduction & Final RI Curl
-/

section UnpadBottomLevelFinalCurl

variable {R : Type} [CommRing R] {P : Pigments R} {k : Type} [CommRing k] [Algebra k R]
  [Invertible (2 : R)]

/-! #### 4.1 Parallel-strand unpadding (`Unpad`) -/

section UnpadCalculus

variable {C B : Type} [Fintype B] [DecidableEq B]

/-- Match on `padded s e W` induced by a match on `W`. -/
def paddedMatch (s : C → Bool) (e : C ≃ B ⊕ Unit) {W W' : Diagram P k B} (w : W.Match W') :
    (padded s e W).Match (padded s e W') :=
  stackMatch (openSides s e) (stackMatch (openSides s e) (.refl strandsDiagram) w)
    (.refl strandsDiagram)

/-- `paddedMatch` preserves homological degree parity. -/
theorem paddedMatch_sameParity (s : C → Bool) (e : C ≃ B ⊕ Unit)
    {W W' : Diagram P k B} {w : W.Match W'} (hw : w.SameParity) :
    (paddedMatch s e w).SameParity :=
  ((Diagram.Match.SameParity.refl strandsDiagram).stack _ hw).stack _ (.refl strandsDiagram)

/-- `paddedMatch` is uniform whenever `w` is uniform. -/
theorem paddedMatch_uniform (s : C → Bool) (e : C ≃ B ⊕ Unit)
    {W W' : Diagram P k B} {w : W.Match W'} {β : W.smoothing.E ≃ W'.smoothing.E}
    (hw : w.Uniform β) :
    (paddedMatch s e w).Uniform (sumCongr (sumCongr (Equiv.refl B) β) (Equiv.refl B)) :=
  uniform_stackMatch (openSides s e)
    (uniform_stackMatch (openSides s e) (Diagram.Match.uniform_refl _) hw)
    (Diagram.Match.uniform_refl _)

/-- **Cross-Leaf Unpadding Matching Theorem (`unpad_sameEntries`)**:
Removing the parallel strands above and below matched diagrams has `SameEntries` in both
directions. -/
theorem unpad_sameEntries (s : C → Bool) (e : C ≃ B ⊕ Unit)
    {W W' : Diagram P k B} (w : W.Match W') :
    SameEntries (paddedMatch s e w) w (unpad s e W).hom.f (unpad s e W').hom.f :=
  (pullback_unitBelow_inv (openSides s e)
    (stackMatch (openSides s e) (.refl strandsDiagram) w)).comp
    (pullback_unitAbove_inv (openSides s e) w)

/-- Inverse direction of `unpad_sameEntries`. -/
theorem unpad_sameEntries_inv (s : C → Bool) (e : C ≃ B ⊕ Unit)
    {W W' : Diagram P k B} (w : W.Match W') :
    SameEntries w (paddedMatch s e w) (unpad s e W).inv.f (unpad s e W').inv.f :=
  SameEntries.comp (pullback_unitAbove (openSides s e) w)
    (pullback_unitBelow (openSides s e) (stackMatch (openSides s e) (.refl strandsDiagram) w))

/-- Inverse `unpad` preserves the resolution of `W`. -/
theorem unpad_inv_preserves (s : C → Bool) (e : C ≃ B ⊕ Unit) (W : Diagram P k B) :
    Preserves (fun j : W.complex.X.ι => j) (fun i : ((Unit × W.complex.X.ι) × Unit) => i.1.2)
      (unpad s e W).inv.f :=
  (preserves_recut (unitAbove (openSides s e) W)
      (s := fun j : W.complex.X.ι => j) (t := fun i : Unit × W.complex.X.ι => i.2)
      fun _ => rfl).comp
    (preserves_recut (unitBelow (openSides s e) (stack (openSides s e) strandsDiagram W))
      (s := fun i : Unit × W.complex.X.ι => i.2)
      (t := fun i : (Unit × W.complex.X.ι) × Unit => i.1.2) fun _ => rfl)

/-- `unpad.hom` and `unpad.inv` vanish simultaneously at transposed resolution pairs. -/
theorem unpad_hom_eq_zero_iff_inv (s : C → Bool) (e : C ≃ B ⊕ Unit)
    (W : Diagram P k B) (i : (padded s e W).complex.X.ι) (j : W.complex.X.ι) :
    (unpad s e W).hom.f i j = 0 ↔ (unpad s e W).inv.f j i = 0 := by
  constructor
  · intro hz
    apply Subtype.ext
    funext τ σ
    have h := unpad_sign (P := P) (k := k) s e W i j σ τ
    rw [one_mul, hz] at h
    exact h
  · intro hz
    apply Subtype.ext
    funext σ τ
    have h := unpad_sign (P := P) (k := k) s e W i j σ τ
    rw [one_mul, hz] at h
    exact h.symm

/-- `unpad` placed inside `closedBesideContext e'` has `TransposeSign` with sign `1`. -/
theorem unpad_closedBeside_sign {B' : Type} (s : C → Bool) (e : C ≃ B ⊕ Unit)
    (e' : B ≃ B' ⊕ Unit) (W : Diagram P k B) :
    TransposeSign ((closedBesideContext e').mapHEquiv (unpad s e W)).hom.f
      ((closedBesideContext e').mapHEquiv (unpad s e W)).inv.f (fun _ => 1) :=
  (unpad_sign (P := P) (k := k) s e W).map (closedBesideContext e')

end UnpadCalculus

/-! #### 4.2 Single bottom-of-sweep cancellation step (`BottomStep`) -/

section BottomStepCalculus

omit [CommRing k] [Algebra k R] [Invertible (2 : R)] in
/-- Explicit evaluation of `FoamCat.RII.orientedSign` on all four Boolean pairs. -/
theorem orientedSign_eval :
    FoamCat.RII.orientedSign (R := R) (false, false) = 1 ∧
    FoamCat.RII.orientedSign (R := R) (false, true) = 1 ∧
    FoamCat.RII.orientedSign (R := R) (true, false) = -1 ∧
    FoamCat.RII.orientedSign (R := R) (true, true) = 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [FoamCat.RII.orientedSign]

omit [CommRing k] [Algebra k R] [Invertible (2 : R)] in
/-- `FoamCat.RII.orientedSign` squares to `1` on every Boolean pair. -/
theorem orientedSign_mul_self (q : Bool × Bool) :
    FoamCat.RII.orientedSign (R := R) q * FoamCat.RII.orientedSign (R := R) q = 1 := by
  rcases q with ⟨_ | _, _ | _⟩ <;> simp [FoamCat.RII.orientedSign]

omit [CommRing k] [Algebra k R] [Invertible (2 : R)] in
/-- `FoamCat.RII.orientedSign` is always a unit in `R`. -/
theorem isUnit_orientedSign (q : Bool × Bool) : IsUnit (FoamCat.RII.orientedSign (R := R) q) :=
  ⟨⟨_, _, orientedSign_mul_self q, orientedSign_mul_self q⟩, rfl⟩

variable {C B B' : Type} [Fintype C] [DecidableEq C] [Fintype B] [DecidableEq B]

/-- Bilateral zero-vanishing equivalence for `bottomStep` via `orientedSign` involutivity. -/
theorem bottomStep_hom_eq_zero_iff_inv (s : C → Bool) (e : C ≃ B ⊕ Unit) (e' : B ≃ B' ⊕ Unit)
    (o p : Bool) (W : Diagram P k B) (hc : s (closedStrand e) = !o)
    (hb : s (openStrand e (closedStrand e')) = o)
    (i : (aroundStack s e (closedStrand e') p W).complex.X.ι)
    (j : (beside e' (.close (closedCuts e') W)).complex.X.ι) :
    (bottomStep s e e' o p W hc hb).hom.f i j = 0 ↔
      (bottomStep s e e' o p W hc hb).inv.f j i = 0 := by
  constructor
  · intro hz
    apply Subtype.ext
    funext τ σ
    have h := bottomStep_sign s e e' o p W hc hb i j σ τ
    rw [hz] at h
    change ((bottomStep s e e' o p W hc hb).inv.f j i).val τ σ = _ at h
    simpa using h
  · intro hz
    apply Subtype.ext
    funext σ τ
    have h := bottomStep_sign s e e' o p W hc hb i j σ τ
    rw [hz] at h
    have h0 : FoamCat.RII.orientedSign (R := R) (bottomState s e e' o p W hc hb i) *
        ((bottomStep s e e' o p W hc hb).hom.f i j).val σ τ = 0 := h.symm
    have hmul := congrArg (FoamCat.RII.orientedSign (R := R)
      (bottomState s e e' o p W hc hb i) * ·) h0
    rw [← mul_assoc, orientedSign_mul_self, one_mul, mul_zero] at hmul
    exact hmul

/-- `bottomStep.hom` vanishes whenever both crossings of the pair share the same smoothing. -/
theorem bottomStep_hom_eq_zero_of_eq_state (s : C → Bool) (e : C ≃ B ⊕ Unit) (e' : B ≃ B' ⊕ Unit)
    (o p : Bool) (W : Diagram P k B) (hc : s (closedStrand e) = !o)
    (hb : s (openStrand e (closedStrand e')) = o)
    {i : (aroundStack s e (closedStrand e') p W).complex.X.ι}
    {j : (beside e' (.close (closedCuts e') W)).complex.X.ι}
    (heq : (bottomState s e e' o p W hc hb i).1 = (bottomState s e e' o p W hc hb i).2) :
    (bottomStep s e e' o p W hc hb).hom.f i j = 0 := by
  by_contra hne
  have hsup := bottomStep_support s e e' o p W hc hb i j hne
  have hneq : (bottomState s e e' o p W hc hb i).1 ≠ (bottomState s e e' o p W hc hb i).2 :=
    of_eq_true hsup
  exact hneq heq

/-- `bottomStep.inv` also vanishes whenever both crossings of the pair share the same smoothing. -/
theorem bottomStep_inv_eq_zero_of_eq_state (s : C → Bool) (e : C ≃ B ⊕ Unit) (e' : B ≃ B' ⊕ Unit)
    (o p : Bool) (W : Diagram P k B) (hc : s (closedStrand e) = !o)
    (hb : s (openStrand e (closedStrand e')) = o)
    {i : (aroundStack s e (closedStrand e') p W).complex.X.ι}
    {j : (beside e' (.close (closedCuts e') W)).complex.X.ι}
    (heq : (bottomState s e e' o p W hc hb i).1 = (bottomState s e e' o p W hc hb i).2) :
    (bottomStep s e e' o p W hc hb).inv.f j i = 0 :=
  (bottomStep_hom_eq_zero_iff_inv s e e' o p W hc hb i j).mp
    (bottomStep_hom_eq_zero_of_eq_state s e e' o p W hc hb heq)

/-- `bottomStep` placed in `levelContext s e R'` preserves both `W`'s resolution and `R'`'s
resolution simultaneously. -/
theorem bottomStep_levelContext_preserves (s : C → Bool) (e : C ≃ B ⊕ Unit) (e' : B ≃ B' ⊕ Unit)
    (o p : Bool) (W R' : Diagram P k B) (hc : s (closedStrand e) = !o)
    (hb : s (openStrand e (closedStrand e')) = o) :
    Preserves
      (fun i : (aroundStack s e (closedStrand e') p W).complex.X.ι × R'.complex.X.ι =>
        (i.1.1.2.1, i.2))
      (fun j : (beside e' (.close (closedCuts e') W)).complex.X.ι × R'.complex.X.ι =>
        (j.1.1, j.2))
      ((levelContext s e R').mapHEquiv (bottomStep s e e' o p W hc hb)).hom.f := by
  intro i j hij
  have hl : i.1.1.2.1 = j.1.1 :=
    preserves_localState (bottomStep_preserves s e e' o p W hc hb)
      (levelContext s e R') i j hij
  have hs : ((), i.2) = ((), j.2) := (levelContext s e R').map_preserves_spectator
    (X := aroundStack s e (closedStrand e') p W) (Y := beside e' (.close (closedCuts e') W))
    (bottomStep s e e' o p W hc hb).hom i j hij
  have hs₂ : i.2 = j.2 := congrArg Prod.snd hs
  exact Prod.ext hl hs₂

end BottomStepCalculus

/-! #### 4.3 Bottom-of-sweep level entry & reduction (`BottomLevel`) -/

section BottomLevelCalculus

variable {C B B' : Type} [Fintype C]

/-- `levelEntry` preserves the resolutions of all four diagrams `(x, Y, x', R')`. -/
theorem levelEntry_preserves (e : C ≃ B ⊕ Unit) (t : C → Bool)
    (x x' : Diagram P k C) (Y R' : Diagram P k B) :
    Preserves
      (fun i : (Y.complex.X.ι × Unit) × (x'.complex.X.ι × ((R'.complex.X.ι × Unit) ×
          x.complex.X.ι)) => (i.2.2.2, i.1.1, i.2.1, i.2.2.1.1))
      (fun j : ((x.complex.X.ι × (Y.complex.X.ι × Unit)) × x'.complex.X.ι) ×
          (R'.complex.X.ι × Unit) => (j.1.1.1, j.1.1.2.1, j.1.2, j.2.1))
      (levelEntry e t x x' Y R').hom.f := by
  let c : DiagramContext P k C C → DiagramContext P k C Empty :=
    .close (Function.Embedding.ofIsEmpty (α := Empty))
  have h₁ : Preserves
      (fun i : (Y.complex.X.ι × Unit) × (x'.complex.X.ι × ((R'.complex.X.ι × Unit) ×
          x.complex.X.ι)) => (i.2.2.2, i.1.1, i.2.1, i.2.2.1.1))
      (fun j : (Y.complex.X.ι × Unit) × ((x'.complex.X.ι × (R'.complex.X.ι × Unit)) ×
          x.complex.X.ι) => (j.2.2, j.1.1, j.2.1.1, j.2.1.2.1))
      ((c (Vertical.below t (beside e Y))).map
        (Vertical.assoc t x' (beside e R') x).iso.inv).f := by
    intro i j hij
    have hl : (i.2.2.2, i.2.1, i.2.2.1.1) = (j.2.2, j.2.1.1, j.2.1.2.1) :=
      preserves_localState (φ := (Vertical.assoc t x' (beside e R') x).iso.inv)
        (preserves_recut_inverse (Vertical.assoc t x' (beside e R') x)
          (s := fun u => (u.2, u.1.1, u.1.2.1)) (t := fun u => (u.2.2, u.1, u.2.1.1))
          fun _ => rfl)
        (c (Vertical.below t (beside e Y))) i j hij
    have hs : (i.1, ()) = (j.1, ()) := (c (Vertical.below t (beside e Y))).map_preserves_spectator
      (Vertical.assoc t x' (beside e R') x).iso.inv i j hij
    have h₁' : i.2.2.2 = j.2.2 := congrArg Prod.fst hl
    have h₂' : i.1.1 = j.1.1 := congrArg (fun p => p.1.1) hs
    have h₃' : i.2.1 = j.2.1.1 := congrArg (fun p => p.2.1) hl
    have h₄' : i.2.2.1.1 = j.2.1.2.1 := congrArg (fun p => p.2.2) hl
    exact Prod.ext h₁' (Prod.ext h₂' (Prod.ext h₃' h₄'))
  have h₂ : Preserves
      (fun i : (Y.complex.X.ι × Unit) × ((x'.complex.X.ι × (R'.complex.X.ι × Unit)) ×
          x.complex.X.ι) => (i.2.2, i.1.1, i.2.1.1, i.2.1.2.1))
      (fun j : ((Y.complex.X.ι × Unit) × (x'.complex.X.ι × (R'.complex.X.ι × Unit))) ×
          x.complex.X.ι => (j.2, j.1.1.1, j.1.2.1, j.1.2.2.1))
      ((c .hole).map
        (Vertical.assoc t (beside e Y) (Vertical.stack t x' (beside e R')) x).iso.inv).f :=
    preserves_localState
      (φ := (Vertical.assoc t (beside e Y) (Vertical.stack t x' (beside e R')) x).iso.inv)
      (preserves_recut_inverse
        (Vertical.assoc t (beside e Y) (Vertical.stack t x' (beside e R')) x)
        (s := fun u => (u.2, u.1.1.1, u.1.2.1, u.1.2.2.1))
        (t := fun u => (u.2.2, u.1.1, u.2.1.1, u.2.1.2.1)) fun _ => rfl)
      (c .hole)
  have h₃ : Preserves
      (fun i : ((Y.complex.X.ι × Unit) × (x'.complex.X.ι × (R'.complex.X.ι × Unit))) ×
          x.complex.X.ι => (i.2, i.1.1.1, i.1.2.1, i.1.2.2.1))
      (fun j : x.complex.X.ι × ((Y.complex.X.ι × Unit) × (x'.complex.X.ι ×
          (R'.complex.X.ι × Unit))) => (j.1, j.2.1.1, j.2.2.1, j.2.2.2.1))
      (rotateReordering t t (Function.Embedding.ofIsEmpty (α := Empty))
        (Vertical.stack t (beside e Y) (Vertical.stack t x' (beside e R'))) x
        fun b : Empty => b.elim).iso.hom.f :=
    (rotateReordering_preserves t t (Function.Embedding.ofIsEmpty (α := Empty))
      (Vertical.stack t (beside e Y) (Vertical.stack t x' (beside e R'))) x
      fun b : Empty => b.elim).postcomp fun j =>
      (j.1, j.2.1.1, j.2.2.1, j.2.2.2.1)
  have h₄ : Preserves
      (fun i : x.complex.X.ι × ((Y.complex.X.ι × Unit) × (x'.complex.X.ι ×
          (R'.complex.X.ι × Unit))) => (i.1, i.2.1.1, i.2.2.1, i.2.2.2.1))
      (fun j : x.complex.X.ι × (((Y.complex.X.ι × Unit) × x'.complex.X.ι) ×
          (R'.complex.X.ι × Unit)) => (j.1, j.2.1.1.1, j.2.1.2, j.2.2.1))
      ((c (Vertical.below t x)).map
        (Vertical.assoc t (beside e Y) x' (beside e R')).iso.inv).f := by
    intro i j hij
    have hl : (i.2.1.1, i.2.2.1, i.2.2.2.1) = (j.2.1.1.1, j.2.1.2, j.2.2.1) :=
      preserves_localState (φ := (Vertical.assoc t (beside e Y) x' (beside e R')).iso.inv)
        (preserves_recut_inverse (Vertical.assoc t (beside e Y) x' (beside e R'))
          (s := fun u => (u.1.1.1, u.1.2, u.2.1)) (t := fun u => (u.1.1, u.2.1, u.2.2.1))
          fun _ => rfl)
        (c (Vertical.below t x)) i j hij
    have hs : (i.1, ()) = (j.1, ()) := (c (Vertical.below t x)).map_preserves_spectator
      (Vertical.assoc t (beside e Y) x' (beside e R')).iso.inv i j hij
    have h₁' : i.1 = j.1 := congrArg Prod.fst hs
    have h₂' : i.2.1.1 = j.2.1.1.1 := congrArg (fun p => p.1) hl
    have h₃' : i.2.2.1 = j.2.1.2 := congrArg (fun p => p.2.1) hl
    have h₄' : i.2.2.2.1 = j.2.2.1 := congrArg (fun p => p.2.2) hl
    exact Prod.ext h₁' (Prod.ext h₂' (Prod.ext h₃' h₄'))
  have h₅ : Preserves
      (fun i : x.complex.X.ι × (((Y.complex.X.ι × Unit) × x'.complex.X.ι) ×
          (R'.complex.X.ι × Unit)) => (i.1, i.2.1.1.1, i.2.1.2, i.2.2.1))
      (fun j : (x.complex.X.ι × ((Y.complex.X.ι × Unit) × x'.complex.X.ι)) ×
          (R'.complex.X.ι × Unit) => (j.1.1, j.1.2.1.1, j.1.2.2, j.2.1))
      ((c .hole).map
        (Vertical.assoc t x (Vertical.stack t (beside e Y) x') (beside e R')).iso.inv).f :=
    preserves_localState
      (φ := (Vertical.assoc t x (Vertical.stack t (beside e Y) x') (beside e R')).iso.inv)
      (preserves_recut_inverse
        (Vertical.assoc t x (Vertical.stack t (beside e Y) x') (beside e R'))
        (s := fun u => (u.1.1, u.1.2.1.1, u.1.2.2, u.2.1))
        (t := fun u => (u.1, u.2.1.1.1, u.2.1.2, u.2.2.1)) fun _ => rfl)
      (c .hole)
  have h₆ : Preserves
      (fun i : (x.complex.X.ι × ((Y.complex.X.ι × Unit) × x'.complex.X.ι)) ×
          (R'.complex.X.ι × Unit) => (i.1.1, i.1.2.1.1, i.1.2.2, i.2.1))
      (fun j : ((x.complex.X.ι × (Y.complex.X.ι × Unit)) × x'.complex.X.ι) ×
          (R'.complex.X.ι × Unit) => (j.1.1.1, j.1.1.2.1, j.1.2, j.2.1))
      ((c (Vertical.above t (beside e R'))).map
        (Vertical.assoc t x (beside e Y) x').iso.inv).f := by
    intro i j hij
    have hl : (i.1.1, i.1.2.1.1, i.1.2.2) = (j.1.1.1, j.1.1.2.1, j.1.2) :=
      preserves_localState (φ := (Vertical.assoc t x (beside e Y) x').iso.inv)
        (preserves_recut_inverse (Vertical.assoc t x (beside e Y) x')
          (s := fun u => (u.1.1, u.1.2.1, u.2)) (t := fun u => (u.1, u.2.1.1, u.2.2))
          fun _ => rfl)
        (c (Vertical.above t (beside e R'))) i j hij
    have hs : ((), i.2) = ((), j.2) := (c (Vertical.above t (beside e R'))).map_preserves_spectator
      (Vertical.assoc t x (beside e Y) x').iso.inv i j hij
    have h₁' : i.1.1 = j.1.1.1 := congrArg Prod.fst hl
    have h₂' : i.1.2.1.1 = j.1.1.2.1 := congrArg (fun p => p.2.1) hl
    have h₃' : i.1.2.2 = j.1.2 := congrArg (fun p => p.2.2) hl
    have h₄' : i.2.1 = j.2.1 := congrArg (fun p => p.2.1) hs
    exact Prod.ext h₁' (Prod.ext h₂' (Prod.ext h₃' h₄'))
  exact h₁.comp (h₂.comp (h₃.comp (h₄.comp (h₅.comp h₆))))

/-- **Cross-Leaf Matched Level-Entry Theorem (`levelEntry_sameEntries`)**:
Carrying the lower crossing around the closure has `SameEntries` between front and back diagrams
for any uniform, parity-preserving matches on `(x, x', Y, R')`. -/
theorem levelEntry_sameEntries (e : C ≃ B ⊕ Unit) (t : C → Bool)
    {x x₁ x' x₁' : Diagram P k C} {Y Y₁ R' R₁' : Diagram P k B}
    (mx : x.Match x₁) (mx' : x'.Match x₁') (mY : Y.Match Y₁) (mR : R'.Match R₁')
    {αx : x.smoothing.E ≃ x₁.smoothing.E} {αx' : x'.smoothing.E ≃ x₁'.smoothing.E}
    {αY : Y.smoothing.E ≃ Y₁.smoothing.E} {αR : R'.smoothing.E ≃ R₁'.smoothing.E}
    (hxU : mx.Uniform αx) (hx'U : mx'.Uniform αx') (hYU : mY.Uniform αY) (hRU : mR.Uniform αR)
    (hxP : mx.SameParity) (hx'P : mx'.SameParity) (hYP : mY.SameParity) (hRP : mR.SameParity) :
    SameEntries
      ((stackMatch t (besideMatch e mY)
        (stackMatch t mx' (stackMatch t (besideMatch e mR) mx))).close .ofIsEmpty)
      (traceStackMatch (s := t) (e := e)
        (stackMatch t (stackMatch t mx (besideMatch e mY)) mx') mR)
      (levelEntry e t x x' Y R').hom.f (levelEntry e t x₁ x₁' Y₁ R₁').hom.f := by
  let c : DiagramContext P k C C → DiagramContext P k C Empty :=
    .close (Function.Embedding.ofIsEmpty (α := Empty))
  let m₁ : (c (Vertical.below t (beside e Y))).Match (c (Vertical.below t (beside e Y₁))) :=
    .close (Function.Embedding.ofIsEmpty (α := Empty))
      (.close (Vertical.boundary t) (.reglue (sumComm C C) (.right (besideMatch e mY) .hole)))
  let m₂ : (c .hole).Match (c .hole) :=
    .close (Function.Embedding.ofIsEmpty (α := Empty)) .hole
  let m₄ : (c (Vertical.below t x)).Match (c (Vertical.below t x₁)) :=
    .close (Function.Embedding.ofIsEmpty (α := Empty))
      (.close (Vertical.boundary t) (.reglue (sumComm C C) (.right mx .hole)))
  let m₆ : (c (Vertical.above t (beside e R'))).Match (c (Vertical.above t (beside e R₁'))) :=
    .close (Function.Embedding.ofIsEmpty (α := Empty))
      (.close (Vertical.boundary t) (.reglue (sumComm C C) (.left .hole (besideMatch e mR))))
  have h₁ := SameEntries.map
    (φ := (Vertical.assoc t x' (beside e R') x).iso.inv)
    (φ' := (Vertical.assoc t x₁' (beside e R₁') x₁).iso.inv)
    (pullback_assoc_inv t mx' (besideMatch e mR) mx) m₁
  have h₂ := SameEntries.map
    (φ := (Vertical.assoc t (beside e Y) (Vertical.stack t x' (beside e R')) x).iso.inv)
    (φ' := (Vertical.assoc t (beside e Y₁) (Vertical.stack t x₁' (beside e R₁')) x₁).iso.inv)
    (pullback_assoc_inv t (besideMatch e mY) (stackMatch t mx' (besideMatch e mR)) mx) m₂
  have h₃ := rotateReordering_sameEntries t t .ofIsEmpty
    (stackMatch t (besideMatch e mY) (stackMatch t mx' (besideMatch e mR))) mx
    (uniform_stackMatch t (uniform_besideMatch e hYU)
      (uniform_stackMatch t hx'U (uniform_besideMatch e hRU)))
    hxU
    ((besideMatch_sameParity e hYP).stack t (hx'P.stack t (besideMatch_sameParity e hRP)))
    hxP (fun b : Empty => b.elim)
  have h₄ := SameEntries.map
    (φ := (Vertical.assoc t (beside e Y) x' (beside e R')).iso.inv)
    (φ' := (Vertical.assoc t (beside e Y₁) x₁' (beside e R₁')).iso.inv)
    (pullback_assoc_inv t (besideMatch e mY) mx' (besideMatch e mR)) m₄
  have h₅ := SameEntries.map
    (φ := (Vertical.assoc t x (Vertical.stack t (beside e Y) x') (beside e R')).iso.inv)
    (φ' := (Vertical.assoc t x₁ (Vertical.stack t (beside e Y₁) x₁') (beside e R₁')).iso.inv)
    (pullback_assoc_inv t mx (stackMatch t (besideMatch e mY) mx') (besideMatch e mR)) m₂
  have h₆ := SameEntries.map
    (φ := (Vertical.assoc t x (beside e Y) x').iso.inv)
    (φ' := (Vertical.assoc t x₁ (beside e Y₁) x₁').iso.inv)
    (pullback_assoc_inv t mx (besideMatch e mY) mx') m₆
  exact h₁.comp (h₂.comp (h₃.comp (h₄.comp (h₅.comp h₆))))

variable [DecidableEq C] [Fintype B] [DecidableEq B]

/-- The bigon state of a resolution in `bottomLevel` (after applying `traceReordering`). -/
def levelBigonState (s : C → Bool) (e : C ≃ B ⊕ Unit) (e' : B ≃ B' ⊕ Unit) (o p : Bool)
    (X R' : Diagram P k B) (hc : s (closedStrand e) = !o)
    (hb : s (openStrand e (closedStrand e')) = o)
    (i : (traceStack s e (aroundPair s e e' p X) R').complex.X.ι) : Bool × Bool :=
  bottomState s e e' o p X hc hb
    ((levelContext s e R').localState (aroundStack s e (closedStrand e') p X)
      ((traceReordering s e (aroundPair s e e' p X) R').vertex i))

/-- `bottomLevel` vanishes unless the two crossings of the pair have distinct smoothings. -/
theorem bottomLevel_support (s : C → Bool) (e : C ≃ B ⊕ Unit) (e' : B ≃ B' ⊕ Unit)
    (o p : Bool) (X R' : Diagram P k B) (hc : s (closedStrand e) = !o)
    (hb : s (openStrand e (closedStrand e')) = o) :
    Preserves
      (fun i => (levelBigonState s e e' o p X R' hc hb i).1 ≠
        (levelBigonState s e e' o p X R' hc hb i).2)
      (fun _ => True) (bottomLevel s e e' o p X R' hc hb).hom.f := by
  have h₁ := preserves_reordering (traceReordering s e (aroundPair s e e' p X) R')
    (s := fun i => (levelBigonState s e e' o p X R' hc hb i).1 ≠
      (levelBigonState s e e' o p X R' hc hb i).2)
    (t := fun j =>
      (bottomState s e e' o p X hc hb
        ((levelContext s e R').localState (aroundStack s e (closedStrand e') p X) j)).1 ≠
      (bottomState s e e' o p X hc hb
        ((levelContext s e R').localState (aroundStack s e (closedStrand e') p X) j)).2)
    fun _ => rfl
  have h₂ := preserves_localState (bottomStep_support s e e' o p X hc hb) (levelContext s e R')
  exact h₁.comp h₂

/-- `bottomLevel` preserves both `X`'s resolution and `R'`'s resolution simultaneously. -/
theorem bottomLevel_preserves (s : C → Bool) (e : C ≃ B ⊕ Unit) (e' : B ≃ B' ⊕ Unit)
    (o p : Bool) (X R' : Diagram P k B) (hc : s (closedStrand e) = !o)
    (hb : s (openStrand e (closedStrand e')) = o) :
    Preserves
      (fun i : (aroundPair s e e' p X).complex.X.ι × (R'.complex.X.ι × Unit) =>
        (i.1.1.2.1, i.2.1))
      (fun j : (beside e' (.close (closedCuts e') X)).complex.X.ι × R'.complex.X.ι =>
        (j.1.1, j.2))
      (bottomLevel s e e' o p X R' hc hb).hom.f := by
  have h₁ : Preserves
      (fun i : (aroundPair s e e' p X).complex.X.ι × (R'.complex.X.ι × Unit) =>
        (i.1.1.2.1, i.2.1))
      (fun j : (aroundStack s e (closedStrand e') p X).complex.X.ι × R'.complex.X.ι =>
        (j.1.1.2.1, j.2))
      (traceReordering s e (aroundPair s e e' p X) R').iso.hom.f :=
    (traceReordering_preserves s e (aroundPair s e e' p X) R').postcomp fun j =>
      (j.1.1.2.1, j.2)
  have h₂ := bottomStep_levelContext_preserves s e e' o p X R' hc hb
  exact h₁.comp h₂

/-- Bilateral vanishing equivalence for `bottomLevel.hom` and `bottomLevel.inv`. -/
theorem bottomLevel_hom_eq_zero_iff_inv (s : C → Bool) (e : C ≃ B ⊕ Unit) (e' : B ≃ B' ⊕ Unit)
    (o p : Bool) (X R' : Diagram P k B) (hc : s (closedStrand e) = !o)
    (hb : s (openStrand e (closedStrand e')) = o)
    (i : (traceStack s e (aroundPair s e e' p X) R').complex.X.ι)
    (j : (Diagram.close .ofIsEmpty (Vertical.stack (openSides s e)
      (beside e' (.close (closedCuts e') X)) R')).complex.X.ι) :
    (bottomLevel s e e' o p X R' hc hb).hom.f i j = 0 ↔
      (bottomLevel s e e' o p X R' hc hb).inv.f j i = 0 := by
  constructor
  · intro hz
    apply Subtype.ext
    funext τ σ
    have h := bottomLevel_sign s e e' o p X R' hc hb i j σ τ
    rw [hz] at h
    simpa using h
  · intro hz
    apply Subtype.ext
    funext σ τ
    have h := bottomLevel_sign s e e' o p X R' hc hb i j σ τ
    rw [hz] at h
    have h0 : FoamCat.RII.orientedSign (R := R) (levelBigonState s e e' o p X R' hc hb i) *
        ((bottomLevel s e e' o p X R' hc hb).hom.f i j).val σ τ = 0 := h.symm
    have hmul := congrArg (FoamCat.RII.orientedSign (R := R)
      (levelBigonState s e e' o p X R' hc hb i) * ·) h0
    rw [← mul_assoc, orientedSign_mul_self, one_mul, mul_zero] at hmul
    exact hmul

/-- **Full Single Inductive Level Reduction (`levelStepHEquiv`)**:
Composes `levelEntry` with `bottomLevel`, carrying the lower crossing around the closure and
cancelling the resulting bigon around the closed strand. -/
def levelStepHEquiv (s : C → Bool) (e : C ≃ B ⊕ Unit) (e' : B ≃ B' ⊕ Unit)
    (o p : Bool) (X R' : Diagram P k B) (hc : s (closedStrand e) = !o)
    (hb : s (openStrand e (closedStrand e')) = o) :
    Cx.HEquiv
      (Diagram.close (Function.Embedding.ofIsEmpty (α := Empty))
        (Vertical.stack s (beside e X)
          (Vertical.stack s (strandCrossing (closedStrand_ne e (closedStrand e')) !p)
            (Vertical.stack s (beside e R')
              (strandCrossing (closedStrand_ne e (closedStrand e')) p))))).complex
      (Diagram.close .ofIsEmpty
        (Vertical.stack (openSides s e) (beside e' (.close (closedCuts e') X)) R')).complex :=
  (Cx.HEquiv.ofIso (levelEntry e s
    (strandCrossing (closedStrand_ne e (closedStrand e')) p)
    (strandCrossing (closedStrand_ne e (closedStrand e')) !p) X R')).trans
    (bottomLevel s e e' o p X R' hc hb)

/-- `levelStepHEquiv` preserves both `X`'s resolution and `R'`'s resolution. -/
theorem levelStepHEquiv_preserves (s : C → Bool) (e : C ≃ B ⊕ Unit) (e' : B ≃ B' ⊕ Unit)
    (o p : Bool) (X R' : Diagram P k B) (hc : s (closedStrand e) = !o)
    (hb : s (openStrand e (closedStrand e')) = o) :
    Preserves
      (fun i : (X.complex.X.ι × Unit) ×
          ((strandCrossing (closedStrand_ne e (closedStrand e')) !p).complex.X.ι ×
            ((R'.complex.X.ι × Unit) ×
              (strandCrossing (closedStrand_ne e (closedStrand e')) p).complex.X.ι)) =>
        (i.1.1, i.2.2.1.1))
      (fun j : (X.complex.X.ι × Unit) × R'.complex.X.ι => (j.1.1, j.2))
      (levelStepHEquiv s e e' o p X R' hc hb).hom.f := by
  have h₁ : Preserves
      (fun i : (X.complex.X.ι × Unit) ×
          ((strandCrossing (closedStrand_ne e (closedStrand e')) !p).complex.X.ι ×
            ((R'.complex.X.ι × Unit) ×
              (strandCrossing (closedStrand_ne e (closedStrand e')) p).complex.X.ι)) =>
        (i.1.1, i.2.2.1.1))
      (fun j : (aroundPair s e e' p X).complex.X.ι × (R'.complex.X.ι × Unit) =>
        (j.1.1.2.1, j.2.1))
      (levelEntry e s
        (strandCrossing (closedStrand_ne e (closedStrand e')) p)
        (strandCrossing (closedStrand_ne e (closedStrand e')) !p) X R').hom.f :=
    (levelEntry_preserves e s
      (strandCrossing (closedStrand_ne e (closedStrand e')) p)
      (strandCrossing (closedStrand_ne e (closedStrand e')) !p) X R').postcomp
      fun q => (q.2.1, q.2.2.2)
  exact h₁.comp (bottomLevel_preserves s e e' o p X R' hc hb)

end BottomLevelCalculus

/-! #### 4.4 Final RI curl decomposition & full sweep exit (`FinalCurl`) -/

section FinalCurlCalculus

/-- Closed-form formula for `finalSides m s` at index `i : Fin 2`. -/
theorem finalSides_apply : (m : ℕ) → (s : Fin (m + 3) → Bool) → (i : Fin 2) →
    finalSides m s i = s ⟨i.val + (m + 1), by omega⟩
  | 0, _, _ => rfl
  | m + 1, s, i => by
    change finalSides m (s ∘ Fin.succ) i = _
    rw [finalSides_apply m (s ∘ Fin.succ) i]
    congr 1

/-- `finalSides` preserves alternating sides. -/
theorem finalSides_alternating : (m : ℕ) → (s : Fin (m + 3) → Bool) →
    (∀ i : Fin (m + 2), s i.succ = !s i.castSucc) →
    finalSides m s (Fin.succ 0) = !finalSides m s 0
  | 0, _, hs => hs (Fin.succ 0)
  | m + 1, s, hs => finalSides_alternating m (s ∘ Fin.succ) (fun i => hs i.succ)

/-- **Pre-RI Four-Stage Isomorphism (`finalCurlIso`)**:
Isolates the exact four-stage change-of-cuts isomorphism inside `finalCurl`
(`rotateReordering ≪≫ traceReordering ≪≫ crossingOrder ≪≫ curlReordering`) before the final RI
curl removal `curlRemoval (!p)`. -/
def finalCurlIso (p : Bool) (t : Fin 2 → Bool) (Z : Diagram P k (Fin 1)) :
    (Diagram.close (Function.Embedding.ofIsEmpty (α := Empty))
      (Vertical.stack t (beside (firstSplit 1) Z) (bottomRest p 0 t))).complex ≅
      (Diagram.close (Function.Embedding.ofIsEmpty (α := Empty))
        (Vertical.stack (t ∘ (firstSplit 1).symm ∘ Sum.inl)
          (beside unitSplit (curl !p)) Z)).complex :=
  let e := firstSplit 1
  let t' := t ∘ e.symm ∘ Sum.inl
  let X : Diagram P k (Fin 2) := bottomRest p 0 t
  let h := closedStrand_ne e (closedStrand (firstSplit 0))
  let below : DiagramContext P k (Fin 1) Empty := .close (Function.Embedding.ofIsEmpty (α := Empty))
    (Vertical.above t' Z)
  let closed : DiagramContext P k (Fin 2) Empty :=
    .close (Function.Embedding.ofIsEmpty (α := Empty))
      (.close (Vertical.boundary t')
        (.reglue (sumComm _ _) (.left (.close (closedCuts e) .hole) Z)))
  (rotateReordering t t (Function.Embedding.ofIsEmpty (α := Empty)) (beside e Z) X
      fun b : Empty => b.elim).iso ≪≫
    (traceReordering t e X Z).iso ≪≫
    closed.mapIso (crossingOrder (P := P) (k := k) h (!p)).iso ≪≫
    below.mapIso (curlReordering (P := P) (k := k) (f := unitSplit) h.symm
      (apply_openStrand (e := e) _) (apply_closedStrand (e := e)) (!p)).iso

/-- `finalCurl` factors definitionally as `finalCurlIso` followed by the RI move `curlRemoval`. -/
theorem finalCurl_eq_iso_trans_removal (p : Bool) (t : Fin 2 → Bool) (Z : Diagram P k (Fin 1)) :
    finalCurl (P := P) (k := k) p t Z =
      (Cx.HEquiv.ofIso (finalCurlIso p t Z)).trans
        ((DiagramContext.close (Function.Embedding.ofIsEmpty (α := Empty))
          (Vertical.above (t ∘ (firstSplit 1).symm ∘ Sum.inl) Z)).mapHEquiv
          ((DiagramContext.close unitSplit.toEmbedding (.left .hole strandsDiagram)).mapHEquiv
            (curlRemoval (P := P) (k := k) (!p)))) :=
  rfl

/-- `finalCurlIso` has `TransposeSign` with sign `1`. -/
theorem finalCurlIso_sign (p : Bool) (t : Fin 2 → Bool) (Z : Diagram P k (Fin 1)) :
    TransposeSign (finalCurlIso (P := P) (k := k) p t Z).hom.f
      (finalCurlIso p t Z).inv.f (fun _ => 1) := by
  let e := firstSplit 1
  let t' := t ∘ e.symm ∘ Sum.inl
  let X : Diagram P k (Fin 2) := bottomRest p 0 t
  let h := closedStrand_ne e (closedStrand (firstSplit 0))
  let below : DiagramContext P k (Fin 1) Empty := .close (Function.Embedding.ofIsEmpty (α := Empty))
    (Vertical.above t' Z)
  let closed : DiagramContext P k (Fin 2) Empty :=
    .close (Function.Embedding.ofIsEmpty (α := Empty))
      (.close (Vertical.boundary t')
        (.reglue (sumComm _ _) (.left (.close (closedCuts e) .hole) Z)))
  have signOne : ∀ {M N K : Mat_ (FoamCat P k Empty)} {f : M ⟶ N} {f' : N ⟶ M}
      {g : N ⟶ K} {g' : K ⟶ N}, TransposeSign f f' (fun _ => 1) →
      TransposeSign g g' (fun _ => 1) → TransposeSign (f ≫ g) (g' ≫ f') (fun _ => 1) := by
    intro M N K f f' g g' hf hg i j σ τ
    exact (hf.comp hg (t := fun _ => 1) (fun _ _ _ => rfl) i j σ τ).trans
      (congrArg (· * _) (mul_one _))
  have h₁ := rotateReordering_transposeSign t t (Function.Embedding.ofIsEmpty (α := Empty))
    (beside e Z) X (fun b : Empty => b.elim)
  have h₂ := traceReordering_transposeSign t e X Z
  have h₃ := TransposeSign.map
    (φ := (crossingOrder (P := P) (k := k) h (!p)).iso.hom)
    (ψ := (crossingOrder (P := P) (k := k) h (!p)).iso.inv)
    (crossingOrder_transposeSign (P := P) (k := k) h (!p)).1 closed
  have h₄ := (curlReordering_transposeSign (P := P) (k := k) (f := unitSplit) h.symm
    (apply_openStrand (e := e) _) (apply_closedStrand (e := e)) (!p)).1.map below
  exact signOne h₁ (signOne h₂ (signOne h₃ h₄))

/-- **Flagship Cross-Leaf Theorem (`finalCurlIso_sameEntries`)**:
The four-stage pre-RI isomorphism `finalCurlIso` (uniting `Rotation`, `PartialTrace`, `TraceMatch`,
`StrandCrossing`, `CurlBeside`, `ReorderMatch`, `UniformMatch`, `MatchParity`, `Beside`, and
`FinalCurl`) has identical matrix entries in the front (`p = false`) and back (`p = true`) sweeps
for any uniform, parity-preserving match `z : Z.Match Z'`! -/
theorem finalCurlIso_sameEntries (t : Fin 2 → Bool)
    {Z Z' : Diagram P k (Fin 1)} (z : Z.Match Z')
    {ζ : Z.smoothing.E ≃ Z'.smoothing.E} (hzU : z.Uniform ζ) (hzP : z.SameParity) :
    let e := firstSplit 1
    let t' := t ∘ e.symm ∘ Sum.inl
    let h := closedStrand_ne e (closedStrand (firstSplit 0))
    SameEntries
      ((stackMatch t (besideMatch e z) (strandChange h)).close .ofIsEmpty)
      ((stackMatch t' (besideMatch unitSplit curlChange) z).close .ofIsEmpty)
      (finalCurlIso (P := P) (k := k) false t Z).hom.f
      (finalCurlIso (P := P) (k := k) true t Z').hom.f := by
  let e := firstSplit 1
  let t' := t ∘ e.symm ∘ Sum.inl
  let h := closedStrand_ne e (closedStrand (firstSplit 0))
  have h₁ := rotateReordering_sameEntries t t .ofIsEmpty (besideMatch e z) (strandChange h)
    (uniform_besideMatch e hzU) (uniform_strandChange h)
    (besideMatch_sameParity e hzP) (strandChange_sameParity h) (fun b : Empty => b.elim)
  have h₂ := traceReordering_sameEntries_strandCrossing t e h hzU
  let closedMatch :
      (DiagramContext.close (Function.Embedding.ofIsEmpty (α := Empty))
        (.close (Vertical.boundary t')
          (.reglue (sumComm _ _) (.left (.close (closedCuts e) .hole) Z)))).Match
      (DiagramContext.close (Function.Embedding.ofIsEmpty (α := Empty))
        (.close (Vertical.boundary t')
          (.reglue (sumComm _ _) (.left (.close (closedCuts e) .hole) Z')))) :=
    .close .ofIsEmpty (.close _ (.reglue _ (.left (.close _ .hole) z)))
  have h₃ := SameEntries.map
    (φ := (crossingOrder (P := P) (k := k) h true).iso.hom)
    (φ' := (crossingOrder (P := P) (k := k) h false).iso.hom)
    (crossingOrder_sameEntries h) closedMatch
  let belowMatch :
      (DiagramContext.close (Function.Embedding.ofIsEmpty (α := Empty))
        (Vertical.above t' Z)).Match
      (DiagramContext.close (Function.Embedding.ofIsEmpty (α := Empty))
        (Vertical.above t' Z')) :=
    .close .ofIsEmpty (.close _ (.reglue _ (.left .hole z)))
  have h₄ := (curlReordering_sameEntries (f := unitSplit) h.symm
    (apply_openStrand (e := e) _) (apply_closedStrand (e := e))).map belowMatch
  exact h₁.comp (h₂.comp (h₃.comp h₄))

/-- Inverse direction of `finalCurlIso_sameEntries`. -/
theorem finalCurlIso_sameEntries_inv (t : Fin 2 → Bool)
    {Z Z' : Diagram P k (Fin 1)} (z : Z.Match Z')
    {ζ : Z.smoothing.E ≃ Z'.smoothing.E} (hzU : z.Uniform ζ) (hzP : z.SameParity) :
    let e := firstSplit 1
    let t' := t ∘ e.symm ∘ Sum.inl
    let h := closedStrand_ne e (closedStrand (firstSplit 0))
    SameEntries
      ((stackMatch t' (besideMatch unitSplit curlChange) z).close .ofIsEmpty)
      ((stackMatch t (besideMatch e z) (strandChange h)).close .ofIsEmpty)
      (finalCurlIso (P := P) (k := k) false t Z).inv.f
      (finalCurlIso (P := P) (k := k) true t Z').inv.f :=
  (finalCurlIso_sameEntries t z hzU hzP).inv

/-- `finalCurlIso` preserves both the physical `turnback` resolution and `Z`'s resolution. -/
theorem finalCurlIso_preserves (p : Bool) (t : Fin 2 → Bool) (Z : Diagram P k (Fin 1)) :
    let h := closedStrand_ne (firstSplit 1) (closedStrand (firstSplit 0))
    Preserves
      (fun i : (Z.complex.X.ι × Unit) × (bottomRest (P := P) (k := k) p 0 t).complex.X.ι =>
        (turnback h (!p) i.2, i.1.1))
      (fun j : ((curl (P := P) (k := k) (!p)).complex.X.ι × Unit) × Z.complex.X.ι =>
        (curlTurnback (!p) j.1.1, j.2))
      (finalCurlIso (P := P) (k := k) p t Z).hom.f := by
  let e := firstSplit 1
  let t' := t ∘ e.symm ∘ Sum.inl
  let X : Diagram P k (Fin 2) := bottomRest p 0 t
  let h := closedStrand_ne e (closedStrand (firstSplit 0))
  let below : DiagramContext P k (Fin 1) Empty := .close (Function.Embedding.ofIsEmpty (α := Empty))
    (Vertical.above t' Z)
  let closed : DiagramContext P k (Fin 2) Empty :=
    .close (Function.Embedding.ofIsEmpty (α := Empty))
      (.close (Vertical.boundary t')
        (.reglue (sumComm _ _) (.left (.close (closedCuts e) .hole) Z)))
  have h₁ : Preserves
      (fun i : (Z.complex.X.ι × Unit) × X.complex.X.ι => (turnback h (!p) i.2, i.1.1))
      (fun j : X.complex.X.ι × (Z.complex.X.ι × Unit) => (turnback h (!p) j.1, j.2.1))
      (rotateReordering t t (Function.Embedding.ofIsEmpty (α := Empty)) (beside e Z) X
        fun b : Empty => b.elim).iso.hom.f :=
    (rotateReordering_preserves t t (Function.Embedding.ofIsEmpty (α := Empty)) (beside e Z) X
      fun b : Empty => b.elim).postcomp fun j => (turnback h (!p) j.1, j.2.1)
  have h₂ : Preserves
      (fun j : X.complex.X.ι × (Z.complex.X.ι × Unit) => (turnback h (!p) j.1, j.2.1))
      (fun j : X.complex.X.ι × Z.complex.X.ι => (turnback h (!p) j.1, j.2))
      (traceReordering t e X Z).iso.hom.f :=
    (traceReordering_preserves t e X Z).postcomp fun j => (turnback h (!p) j.1, j.2)
  have h₃ : Preserves
      (fun j : X.complex.X.ι × Z.complex.X.ι => (turnback h (!p) j.1, j.2))
      (fun j : (strandCrossing (P := P) (k := k) h.symm (!p)).complex.X.ι × Z.complex.X.ι =>
        (turnback h.symm (!p) j.1, j.2))
      (closed.map (crossingOrder (P := P) (k := k) h (!p)).iso.hom).f := by
    intro i j hij
    have hl : turnback h (!p) i.1 = turnback h.symm (!p) j.1 :=
      preserves_localState (φ := (crossingOrder (P := P) (k := k) h (!p)).iso.hom)
        (crossingOrder_preserves (P := P) (k := k) h (!p)) closed i j hij
    have hs : ((), i.2) = ((), j.2) := closed.map_preserves_spectator
      (crossingOrder (P := P) (k := k) h (!p)).iso.hom i j hij
    have hs₂ : i.2 = j.2 := congrArg Prod.snd hs
    exact Prod.ext hl hs₂
  have h₄ : Preserves
      (fun j : (strandCrossing (P := P) (k := k) h.symm (!p)).complex.X.ι × Z.complex.X.ι =>
        (turnback h.symm (!p) j.1, j.2))
      (fun j : ((curl (P := P) (k := k) (!p)).complex.X.ι × Unit) × Z.complex.X.ι =>
        (curlTurnback (!p) j.1.1, j.2))
      (below.map (X := .close (closedCuts e) (strandCrossing h.symm (!p)))
        (Y := beside unitSplit (curl !p))
        (curlReordering (P := P) (k := k) (f := unitSplit) h.symm
          (apply_openStrand (e := e) _) (apply_closedStrand (e := e)) (!p)).iso.hom).f := by
    intro i j hij
    have hl : turnback h.symm (!p) i.1 = curlTurnback (!p) j.1.1 :=
      preserves_localState
        (curlReordering_preserves (P := P) (k := k) (f := unitSplit) h.symm
          (apply_openStrand (e := e) _) (apply_closedStrand (e := e)) (!p)) below i j hij
    have hs : ((), i.2) = ((), j.2) := below.map_preserves_spectator
      (X := .close (closedCuts e) (strandCrossing h.symm (!p)))
      (Y := beside unitSplit (curl !p))
      (curlReordering (P := P) (k := k) (f := unitSplit) h.symm
        (apply_openStrand (e := e) _) (apply_closedStrand (e := e)) (!p)).iso.hom i j hij
    have hs₂ : i.2 = j.2 := congrArg Prod.snd hs
    exact Prod.ext hl hs₂
  exact h₁.comp (h₂.comp (h₃.comp h₄))

/-- Front and back `sweepExit` share the exact same closed braid diagram and final sides, differing
only in the sign of `curlRemains` (`positiveStrand` vs `negativeStrand`). -/
theorem sweepExit_target_match {m : ℕ} (o : Bool) (β : List (Fin (m + 1) × Bool)) :
    let t := finalSides m (alternatingSides o)
    let Z := finalBraid m
      (frontWord (P := P) (k := k) (alternatingSides o ∘ Fin.succ) (braidLetters β))
    Nonempty (Cx.HEquiv (closedFront (P := P) (k := k) o (wordBelow β)).complex
      (Diagram.close (Function.Embedding.ofIsEmpty (α := Empty))
        (Vertical.stack (t ∘ (firstSplit 1).symm ∘ Sum.inl)
          (beside unitSplit (curlRemains true)) Z)).complex) ∧
    Nonempty (Cx.HEquiv (closedBack (P := P) (k := k) o (wordBelow β)).complex
      (Diagram.close (Function.Embedding.ofIsEmpty (α := Empty))
        (Vertical.stack (t ∘ (firstSplit 1).symm ∘ Sum.inl)
          (beside unitSplit (curlRemains false)) Z)).complex) :=
  ⟨⟨sweepExit o β⟩, ⟨sweepExitBack o β⟩⟩

end FinalCurlCalculus

/-! #### 4.5 Bundled Section 4 Package: `UnpadBottomLevelFinalCurlPackage` -/

/-- **Section 4 Bundled Package (`UnpadBottomLevelFinalCurlPackage`)**:
Unifies parallel-strand unpadding (`Unpad`), single bottom-of-sweep bigon cancellation
(`BottomStep`), closed bottom-level entry & reduction (`BottomLevel`), and final RI curl
decomposition & sweep exit (`FinalCurl`). -/
structure UnpadBottomLevelFinalCurlPackage {C B B' : Type}
    [Fintype C] [DecidableEq C] [Fintype B] [DecidableEq B]
    (s : C → Bool) (e : C ≃ B ⊕ Unit) (e' : B ≃ B' ⊕ Unit) (o p : Bool)
    (X X' R' : Diagram P k B) (x : X.Match X')
    (hc : s (closedStrand e) = !o) (hb : s (openStrand e (closedStrand e')) = o)
    (t : Fin 2 → Bool) (Z Z' : Diagram P k (Fin 1)) (z : Z.Match Z')
    (m : ℕ) (oExit : Bool) (β : List (Fin (m + 1) × Bool)) where
  /-- Full single inductive bottom-sweep step homotopy equivalence (`levelEntry ≫ bottomLevel`). -/
  levelStep : Cx.HEquiv
    (Diagram.close (Function.Embedding.ofIsEmpty (α := Empty))
      (Vertical.stack s (beside e X)
        (Vertical.stack s (strandCrossing (closedStrand_ne e (closedStrand e')) !p)
          (Vertical.stack s (beside e R')
            (strandCrossing (closedStrand_ne e (closedStrand e')) p))))).complex
    (Diagram.close .ofIsEmpty
      (Vertical.stack (openSides s e) (beside e' (.close (closedCuts e') X)) R')).complex
  /-- Front pre-RI four-stage isomorphism `finalCurlIso`. -/
  preRIIsoFront : (Diagram.close (Function.Embedding.ofIsEmpty (α := Empty))
      (Vertical.stack t (beside (firstSplit 1) Z) (bottomRest false 0 t))).complex ≅
    (Diagram.close (Function.Embedding.ofIsEmpty (α := Empty))
      (Vertical.stack (t ∘ (firstSplit 1).symm ∘ Sum.inl)
        (beside unitSplit (curl true)) Z)).complex
  /-- Back pre-RI four-stage isomorphism `finalCurlIso`. -/
  preRIIsoBack : (Diagram.close (Function.Embedding.ofIsEmpty (α := Empty))
      (Vertical.stack t (beside (firstSplit 1) Z') (bottomRest true 0 t))).complex ≅
    (Diagram.close (Function.Embedding.ofIsEmpty (α := Empty))
      (Vertical.stack (t ∘ (firstSplit 1).symm ∘ Sum.inl)
        (beside unitSplit (curl false)) Z')).complex
  /-- Full front exit equivalence (`sweepExit`). -/
  exitFront : Cx.HEquiv (closedFront (P := P) (k := k) oExit (wordBelow β)).complex
    (Diagram.close (Function.Embedding.ofIsEmpty (α := Empty))
      (Vertical.stack (finalSides m (alternatingSides oExit) ∘ (firstSplit 1).symm ∘ Sum.inl)
        (beside unitSplit (curlRemains true))
        (finalBraid m
          (frontWord (alternatingSides oExit ∘ Fin.succ) (braidLetters β))))).complex
  /-- Full back exit equivalence (`sweepExitBack`). -/
  exitBack : Cx.HEquiv (closedBack (P := P) (k := k) oExit (wordBelow β)).complex
    (Diagram.close (Function.Embedding.ofIsEmpty (α := Empty))
      (Vertical.stack (finalSides m (alternatingSides oExit) ∘ (firstSplit 1).symm ∘ Sum.inl)
        (beside unitSplit (curlRemains false))
        (finalBraid m
          (frontWord (alternatingSides oExit ∘ Fin.succ) (braidLetters β))))).complex
  /-- `unpad` sign-`1` `TransposeSign`, resolution preservation, and `SameEntries`. -/
  unpad_coherence :
    TransposeSign (unpad s e X).hom.f (unpad s e X).inv.f (fun _ => 1) ∧
    Preserves (fun i : ((Unit × X.complex.X.ι) × Unit) => i.1.2)
      (fun j : X.complex.X.ι => j) (unpad s e X).hom.f ∧
    SameEntries (paddedMatch s e x) x (unpad s e X).hom.f (unpad s e X').hom.f
  /-- `bottomStep` sign, support, and `X`-resolution preservation. -/
  step_coherence :
    TransposeSign (bottomStep s e e' o p X hc hb).hom.f
      (bottomStep s e e' o p X hc hb).inv.f
      (fun i => FoamCat.RII.orientedSign (bottomState s e e' o p X hc hb i)) ∧
    Preserves (fun i => (bottomState s e e' o p X hc hb i).1 ≠
      (bottomState s e e' o p X hc hb i).2)
      (fun _ => True) (bottomStep s e e' o p X hc hb).hom.f ∧
    Preserves (fun i : (aroundStack s e (closedStrand e') p X).complex.X.ι => i.1.2.1)
      (fun j : (beside e' (.close (closedCuts e') X)).complex.X.ι => j.1)
      (bottomStep s e e' o p X hc hb).hom.f
  /-- `bottomLevel` sign, lifted support, and simultaneous `(X, R')` preservation, plus
  `levelStep` preservation. -/
  level_coherence :
    TransposeSign (bottomLevel s e e' o p X R' hc hb).hom.f
      (bottomLevel s e e' o p X R' hc hb).inv.f
      (fun i => FoamCat.RII.orientedSign (levelBigonState s e e' o p X R' hc hb i)) ∧
    Preserves (fun i => (levelBigonState s e e' o p X R' hc hb i).1 ≠
      (levelBigonState s e e' o p X R' hc hb i).2)
      (fun _ => True) (bottomLevel s e e' o p X R' hc hb).hom.f ∧
    Preserves
      (fun i : (X.complex.X.ι × Unit) ×
          ((strandCrossing (closedStrand_ne e (closedStrand e')) !p).complex.X.ι ×
            ((R'.complex.X.ι × Unit) ×
              (strandCrossing (closedStrand_ne e (closedStrand e')) p).complex.X.ι)) =>
        (i.1.1, i.2.2.1.1))
      (fun j : (X.complex.X.ι × Unit) × R'.complex.X.ι => (j.1.1, j.2))
      levelStep.hom.f
  /-- Four-stage `finalCurlIso` `SameEntries` (front vs back), sign-`1` `TransposeSign`, and
  resolution preservation. -/
  final_curl_coherence :
    SameEntries
      ((stackMatch t (besideMatch (firstSplit 1) z)
        (strandChange (closedStrand_ne (firstSplit 1) (closedStrand (firstSplit 0))))).close
          .ofIsEmpty)
      ((stackMatch (t ∘ (firstSplit 1).symm ∘ Sum.inl)
        (besideMatch unitSplit curlChange) z).close .ofIsEmpty)
      preRIIsoFront.hom.f preRIIsoBack.hom.f ∧
    TransposeSign preRIIsoFront.hom.f preRIIsoFront.inv.f (fun _ => 1) ∧
    Preserves
      (fun i : (Z.complex.X.ι × Unit) × (bottomRest (P := P) (k := k) false 0 t).complex.X.ι =>
        (turnback (closedStrand_ne (firstSplit 1) (closedStrand (firstSplit 0))) true i.2, i.1.1))
      (fun j : ((curl (P := P) (k := k) true).complex.X.ι × Unit) × Z.complex.X.ι =>
        (curlTurnback true j.1.1, j.2))
      preRIIsoFront.hom.f

/-- Canonical constructor for `UnpadBottomLevelFinalCurlPackage`. -/
def unpadBottomLevelFinalCurlPackage {C B B' : Type}
    [Fintype C] [DecidableEq C] [Fintype B] [DecidableEq B]
    (s : C → Bool) (e : C ≃ B ⊕ Unit) (e' : B ≃ B' ⊕ Unit) (o p : Bool)
    {X X' : Diagram P k B} (R' : Diagram P k B) (x : X.Match X')
    (hc : s (closedStrand e) = !o) (hb : s (openStrand e (closedStrand e')) = o)
    (t : Fin 2 → Bool) {Z Z' : Diagram P k (Fin 1)} (z : Z.Match Z')
    {ζ : Z.smoothing.E ≃ Z'.smoothing.E} (hzU : z.Uniform ζ) (hzP : z.SameParity)
    (m : ℕ) (oExit : Bool) (β : List (Fin (m + 1) × Bool)) :
    UnpadBottomLevelFinalCurlPackage (P := P) (k := k) s e e' o p X X' R' x hc hb t Z Z' z
      m oExit β where
  levelStep := levelStepHEquiv s e e' o p X R' hc hb
  preRIIsoFront := finalCurlIso false t Z
  preRIIsoBack := finalCurlIso true t Z'
  exitFront := sweepExit oExit β
  exitBack := sweepExitBack oExit β
  unpad_coherence := ⟨unpad_sign s e X, unpad_preserves s e X, unpad_sameEntries s e x⟩
  step_coherence := ⟨bottomStep_sign s e e' o p X hc hb,
    bottomStep_support s e e' o p X hc hb, bottomStep_preserves s e e' o p X hc hb⟩
  level_coherence := ⟨bottomLevel_sign s e e' o p X R' hc hb,
    bottomLevel_support s e e' o p X R' hc hb,
    levelStepHEquiv_preserves s e e' o p X R' hc hb⟩
  final_curl_coherence := ⟨finalCurlIso_sameEntries t z hzU hzP,
    finalCurlIso_sign false t Z, finalCurlIso_preserves false t Z⟩

end UnpadBottomLevelFinalCurl

/-!
### Section 5: Master Partial-Trace, Rotation & Bottom-Curl Coherence Assembly
-/

section MasterAssembly

variable {R : Type} [CommRing R] {P : Pigments R} {k : Type} [CommRing k] [Algebra k R]
  [Invertible (2 : R)]

/-- **Cross-Pillar Bridge 1 (`recut_beside_trace_curl_bridge`)**:
Unites `RecutMatch`, `MatchParity`, `Beside`, `ReorderMatch`, `UniformMatch`, `PartialTrace`,
`TraceMatch`, `StrandCrossing`, `Rotation`, and `CurlBeside`: given any uniform parity-preserving
match on `W` and any `wordMatch`, simultaneously delivers matched `besideStack`, `wordMatch`
uniformity & parity, matched `rotateToTraceIso`, and matched `traceToCurlIso`. -/
theorem recut_beside_trace_curl_bridge {C B S : Type}
    [Fintype C] [DecidableEq C] [Fintype S] [DecidableEq S]
    (s : C → Bool) (e : C ≃ B ⊕ Unit) (f : B ≃ Unit ⊕ S) (q : B → Bool) (tS : S → Bool)
    (eS : C ≃ B ⊕ S) {a b : C} (h : a ≠ b)
    (ha : e a = .inl (f.symm (.inl ()))) (hb : e b = .inr ())
    {W W' A' A₁' : Diagram P k B} (w : W.Match W') (a' : A'.Match A₁')
    {β : W.smoothing.E ≃ W'.smoothing.E}
    (hwU : w.Uniform β) (hwP : w.SameParity) (ha'P : a'.SameParity)
    (word : List (SweepLetter C)) :
    (SameEntries
        (stackMatch (Sum.elim q tS ∘ eS) (besideMatch eS w) (besideMatch eS a'))
        (besideMatch eS (stackMatch q w a'))
        (besideStack eS q tS W A').hom.f (besideStack eS q tS W' A₁').hom.f ∧
      (wordMatch (P := P) (k := k) s word).SameParity ∧
      (wordMatch (P := P) (k := k) s word).Uniform (wordArcs s word)) ∧
    (SameEntries ((stackMatch s (besideMatch e w) (strandChange h)).close .ofIsEmpty)
        (closedStackMatch (s := s) (e := e) (strandChange h) w)
        (rotateToTraceIso s e (strandCrossing h true) W).hom.f
        (rotateToTraceIso s e (strandCrossing h false) W').hom.f ∧
      TransposeSign (rotateToTraceIso s e (strandCrossing h true) W).hom.f
        (rotateToTraceIso s e (strandCrossing h true) W).inv.f (fun _ => 1)) ∧
    (SameEntries (traceStackMatch (s := s) (e := e) (strandChange h) w)
        ((stackMatch (s ∘ e.symm ∘ Sum.inl) (besideMatch f curlChange) w).close .ofIsEmpty)
        (traceToCurlIso (P := P) (k := k) s h ha hb true W).hom.f
        (traceToCurlIso s h ha hb false W').hom.f ∧
      TransposeSign (traceToCurlIso (P := P) (k := k) s h ha hb true W).hom.f
        (traceToCurlIso s h ha hb true W).inv.f (fun _ => 1)) := by
  let P₁ := recutParityBesideUniformPackage (P := P) (k := k) s eS q tS w a' hwP ha'P word
  let P₂ := partialTraceRotationPackage (P := P) (k := k) s e (strandChange h) w
    (uniform_strandChange h) hwU (strandChange_sameParity h) hwP rfl
  exact ⟨⟨P₁.beside_stack_hom, P₁.word_parity, P₁.word_uniform⟩,
    ⟨P₂.rotate_to_trace.1, P₂.rotate_to_trace.2.1⟩,
    ⟨traceToCurlIso_sameEntries s h ha hb hwU,
      traceToCurlIso_transposeSign s h ha hb true W⟩⟩

/-- **Cross-Pillar Bridge 2 (`distant_unpad_rotation_bottomLevel_bridge`)**:
Unites `DistantMatch`, `StrandCrossing`, `Unpad`, `Rotation`, `BottomStep`, `BottomLevel`, and
`FinalCurl`: simultaneously delivers matched distant crossing exchange, matched unpadding,
matched `levelEntry`, `bottomLevel` sign/support/preservation, and matched four-stage
`finalCurlIso`. -/
theorem distant_unpad_rotation_bottomLevel_bridge {C B B' C' : Type}
    [Fintype C] [DecidableEq C] [Fintype B] [DecidableEq B] [Fintype C'] [DecidableEq C']
    (s : C → Bool) (t' : C' → Bool) (e : C ≃ B ⊕ Unit) (e' : B ≃ B' ⊕ Unit)
    (o p : Bool) {a b : C} (h : a ≠ b) {c d : C'} (h' : c ≠ d)
    {X X' R' R₁' : Diagram P k B} (mx : X.Match X') (mR : R'.Match R₁')
    {αX : X.smoothing.E ≃ X'.smoothing.E} {αR : R'.smoothing.E ≃ R₁'.smoothing.E}
    (hxU : mx.Uniform αX) (hRU : mR.Uniform αR) (hxP : mx.SameParity) (hRP : mR.SameParity)
    (hc : s (closedStrand e) = !o) (hb : s (openStrand e (closedStrand e')) = o)
    (tFin : Fin 2 → Bool) {Z Z' : Diagram P k (Fin 1)} (z : Z.Match Z')
    {ζ : Z.smoothing.E ≃ Z'.smoothing.E} (hzU : z.Uniform ζ) (hzP : z.SameParity) :
    (SameEntries
        (stackMatch (Sum.elim s t')
          ((strandChange (P := P) (k := k) h).tensor (.refl strandsDiagram))
          (Diagram.Match.tensor (.refl strandsDiagram) (strandChange (P := P) (k := k) h')))
        (stackMatch (Sum.elim s t')
          (Diagram.Match.tensor (.refl strandsDiagram) (strandChange (P := P) (k := k) h'))
          ((strandChange (P := P) (k := k) h).tensor (.refl strandsDiagram)))
        (distant s t' (strandCrossing h true) (strandCrossing h' true)).hom.f
        (distant s t' (strandCrossing h false) (strandCrossing h' false)).hom.f ∧
      SameEntries (paddedMatch s e mx) mx (unpad s e X).hom.f (unpad s e X').hom.f) ∧
    (SameEntries
        ((stackMatch s (besideMatch e mx)
          (stackMatch s (strandChange h) (stackMatch s (besideMatch e mR) (strandChange h)))).close
            .ofIsEmpty)
        (traceStackMatch (s := s) (e := e)
          (stackMatch s (stackMatch s (strandChange h) (besideMatch e mx)) (strandChange h)) mR)
        (levelEntry e s (strandCrossing h true) (strandCrossing h true) X R').hom.f
        (levelEntry e s (strandCrossing h false) (strandCrossing h false) X' R₁').hom.f ∧
      TransposeSign (bottomLevel s e e' o p X R' hc hb).hom.f
        (bottomLevel s e e' o p X R' hc hb).inv.f
        (fun i => FoamCat.RII.orientedSign (levelBigonState s e e' o p X R' hc hb i)) ∧
      Preserves (fun i => (levelBigonState s e e' o p X R' hc hb i).1 ≠
        (levelBigonState s e e' o p X R' hc hb i).2)
        (fun _ => True) (bottomLevel s e e' o p X R' hc hb).hom.f) ∧
    (SameEntries
        ((stackMatch tFin (besideMatch (firstSplit 1) z)
          (strandChange (closedStrand_ne (firstSplit 1) (closedStrand (firstSplit 0))))).close
            .ofIsEmpty)
        ((stackMatch (tFin ∘ (firstSplit 1).symm ∘ Sum.inl)
          (besideMatch unitSplit curlChange) z).close .ofIsEmpty)
        (finalCurlIso (P := P) (k := k) false tFin Z).hom.f
        (finalCurlIso (P := P) (k := k) true tFin Z').hom.f ∧
      TransposeSign (finalCurlIso (P := P) (k := k) false tFin Z).hom.f
        (finalCurlIso false tFin Z).inv.f (fun _ => 1)) :=
  ⟨⟨distant_strandCrossing_sameEntries s t' h h', unpad_sameEntries s e mx⟩,
   ⟨levelEntry_sameEntries e s (strandChange h) (strandChange h) mx mR
      (uniform_strandChange h) (uniform_strandChange h) hxU hRU
      (strandChange_sameParity h) (strandChange_sameParity h) hxP hRP,
    bottomLevel_sign s e e' o p X R' hc hb,
    bottomLevel_support s e e' o p X R' hc hb⟩,
   ⟨finalCurlIso_sameEntries tFin z hzU hzP, finalCurlIso_sign false tFin Z⟩⟩

/-- **Top-Level Master Certificate (`SweepPartialTraceBottomCurlCertificate`)**:
Assembles all four section packages spanning all fifteen `SweepAround` matched-recut, parity,
parallel-strand, reordering, uniform-match, partial-trace, trace-match, distant-exchange,
multi-strand-crossing, curl-beside, unpadding, bottom-step, rotation, bottom-level, and
final-RI-curl leaf modules into a single typed record. -/
structure SweepPartialTraceBottomCurlCertificate
    {C B B' S C' : Type}
    [Fintype C] [DecidableEq C] [Fintype B] [DecidableEq B]
    [Fintype S] [DecidableEq S] [Fintype C'] [DecidableEq C']
    (s : C → Bool) (eS : C ≃ B ⊕ S) (q : B → Bool) (tS : S → Bool)
    (A A₁ A' A₁' : Diagram P k B) (a : A.Match A₁) (a' : A'.Match A₁')
    (word : List (SweepLetter C))
    (e : C ≃ B ⊕ Unit) (X X' : Diagram P k C) (Z Z' : Diagram P k B)
    (x : X.Match X') (z : Z.Match Z')
    (tC' : C' → Bool) (f : B ≃ Unit ⊕ S)
    {u v : C} (huv : u ≠ v) (hu : e u = .inl (f.symm (.inl ()))) (hv : e v = .inr ())
    {c d : C'} (hcd : c ≠ d)
    (e' : B ≃ B' ⊕ Unit) (o p : Bool) (R' : Diagram P k B)
    (hc : s (closedStrand e) = !o) (hb : s (openStrand e (closedStrand e')) = o)
    (tFin : Fin 2 → Bool) (Z₁ Z₁' : Diagram P k (Fin 1)) (z₁ : Z₁.Match Z₁')
    (m : ℕ) (oExit : Bool) (β : List (Fin (m + 1) × Bool)) where
  /-- Pillar 1: Matched recuts, parity, `SameEntries`/`beside`, reordering & uniform matches. -/
  recutBesideUniform : RecutParityBesideUniformPackage (P := P) (k := k)
    s eS q tS A A₁ A' A₁' a a' word
  /-- Pillar 2: Partial trace closure, trace matching & closed-stack rotation. -/
  partialTraceRotation : PartialTraceRotationPackage (P := P) (k := k)
    s e X X' Z Z' x z
  /-- Pillar 3: Distant exchange, multi-strand crossings & curl beside strands. -/
  distantCrossingCurl : DistantCrossingCurlPackage (P := P) (k := k)
    s tC' e f huv hu hv hcd Z Z' z
  /-- Pillar 4: Unpadding, bottom-of-sweep step, level reduction & final RI curl. -/
  unpadBottomFinalCurl : UnpadBottomLevelFinalCurlPackage (P := P) (k := k)
    s e e' o p Z Z' R' z hc hb tFin Z₁ Z₁' z₁ m oExit β

/-- Canonical constructor for `SweepPartialTraceBottomCurlCertificate`. -/
def sweepPartialTraceBottomCurlCertificate
    {C B B' S C' : Type}
    [Fintype C] [DecidableEq C] [Fintype B] [DecidableEq B]
    [Fintype S] [DecidableEq S] [Fintype C'] [DecidableEq C']
    (s : C → Bool) (eS : C ≃ B ⊕ S) (q : B → Bool) (tS : S → Bool)
    {A A₁ A' A₁' : Diagram P k B} (a : A.Match A₁) (a' : A'.Match A₁')
    (haP : a.SameParity) (ha'P : a'.SameParity) (word : List (SweepLetter C))
    (e : C ≃ B ⊕ Unit) {X X' : Diagram P k C} {Z Z' : Diagram P k B}
    (x : X.Match X') (z : Z.Match Z')
    {ξ : X.smoothing.E ≃ X'.smoothing.E} {ζ : Z.smoothing.E ≃ Z'.smoothing.E}
    (hxU : x.Uniform ξ) (hzU : z.Uniform ζ) (hxP : x.SameParity) (hzP : z.SameParity)
    (hp : ξ (traceArc e X) = traceArc e X')
    (tC' : C' → Bool) (f : B ≃ Unit ⊕ S)
    {u v : C} (huv : u ≠ v) (hu : e u = .inl (f.symm (.inl ()))) (hv : e v = .inr ())
    {c d : C'} (hcd : c ≠ d)
    (e' : B ≃ B' ⊕ Unit) (o p : Bool) (R' : Diagram P k B)
    (hc : s (closedStrand e) = !o) (hb : s (openStrand e (closedStrand e')) = o)
    (tFin : Fin 2 → Bool) {Z₁ Z₁' : Diagram P k (Fin 1)} (z₁ : Z₁.Match Z₁')
    {ζ₁ : Z₁.smoothing.E ≃ Z₁'.smoothing.E} (hz₁U : z₁.Uniform ζ₁) (hz₁P : z₁.SameParity)
    (m : ℕ) (oExit : Bool) (β : List (Fin (m + 1) × Bool)) :
    SweepPartialTraceBottomCurlCertificate (P := P) (k := k)
      s eS q tS A A₁ A' A₁' a a' word e X X' Z Z' x z tC' f huv hu hv hcd
      e' o p R' hc hb tFin Z₁ Z₁' z₁ m oExit β where
  recutBesideUniform := recutParityBesideUniformPackage s eS q tS a a' haP ha'P word
  partialTraceRotation := partialTraceRotationPackage s e x z hxU hzU hxP hzP hp
  distantCrossingCurl := distantCrossingCurlPackage s tC' e f huv hu hv hcd z hzU
  unpadBottomFinalCurl := unpadBottomLevelFinalCurlPackage s e e' o p R' z hc hb
    tFin z₁ hz₁U hz₁P m oExit β

/-- **Top-Level Master Theorem (`sweepPartialTraceBottomCurl_full_assembly`)**:
Every `SweepPartialTraceBottomCurlCertificate` simultaneously delivers:
1. Matched `besideStack` coherence (`SameEntries` in both directions) and `wordMatch` parity &
   uniformity (`RecutMatch`, `MatchParity`, `Beside`, `UniformMatch`),
2. Partial trace web equivariance, unit Koszul sign, exact rotation Koszul sign
   `(-1)^(deg(beside e Z) * deg X)`, and matched `rotateToTraceIso` coherence
   (`PartialTrace`, `TraceMatch`, `ReorderMatch`, `Rotation`),
3. Matched distant crossing exchange, `crossingOrder` coherence, and matched `traceToCurlIso`
   (`DistantMatch`, `StrandCrossing`, `CurlBeside`),
4. Matched `unpad` with sign-`1` `TransposeSign` and `bottomStep` sign/support/preservation
   (`Unpad`, `BottomStep`),
5. Closed `bottomLevel` sign, lifted support, and composite `levelStep` `(Z, R')` preservation
   (`BottomLevel`), and
6. Four-stage `finalCurlIso` front/back `SameEntries`, sign-`1` `TransposeSign`, resolution
   preservation, and full `sweepExit`/`sweepExitBack` equivalences (`FinalCurl`). -/
theorem sweepPartialTraceBottomCurl_full_assembly
    {C B B' S C' : Type}
    [Fintype C] [DecidableEq C] [Fintype B] [DecidableEq B]
    [Fintype S] [DecidableEq S] [Fintype C'] [DecidableEq C']
    {s : C → Bool} {eS : C ≃ B ⊕ S} {q : B → Bool} {tS : S → Bool}
    {A A₁ A' A₁' : Diagram P k B} {a : A.Match A₁} {a' : A'.Match A₁'}
    {word : List (SweepLetter C)}
    {e : C ≃ B ⊕ Unit} {X X' : Diagram P k C} {Z Z' : Diagram P k B}
    {x : X.Match X'} {z : Z.Match Z'}
    {tC' : C' → Bool} {f : B ≃ Unit ⊕ S}
    {u v : C} {huv : u ≠ v} {hu : e u = .inl (f.symm (.inl ()))} {hv : e v = .inr ()}
    {c d : C'} {hcd : c ≠ d}
    {e' : B ≃ B' ⊕ Unit} {o p : Bool} {R' : Diagram P k B}
    {hc : s (closedStrand e) = !o} {hb : s (openStrand e (closedStrand e')) = o}
    {tFin : Fin 2 → Bool} {Z₁ Z₁' : Diagram P k (Fin 1)} {z₁ : Z₁.Match Z₁'}
    {m : ℕ} {oExit : Bool} {β : List (Fin (m + 1) × Bool)}
    (cert : SweepPartialTraceBottomCurlCertificate (P := P) (k := k)
      s eS q tS A A₁ A' A₁' a a' word e X X' Z Z' x z tC' f huv hu hv hcd
      e' o p R' hc hb tFin Z₁ Z₁' z₁ m oExit β) :
    (SameEntries
        (stackMatch (Sum.elim q tS ∘ eS) (besideMatch eS a) (besideMatch eS a'))
        (besideMatch eS (stackMatch q a a'))
        cert.recutBesideUniform.besideIsoFront.hom.f
        cert.recutBesideUniform.besideIsoBack.hom.f ∧
      (wordMatch (P := P) (k := k) s word).SameParity ∧
      (wordMatch (P := P) (k := k) s word).Uniform (wordArcs s word)) ∧
    ((∀ y, (subdividedWeb s e X Z).next (traceArcs e X Z y) =
        traceArcs e X Z ((openWeb s e X Z).next y)) ∧
      (∀ j, (rotateReordering s s .ofIsEmpty (beside e Z) X (fun b : Empty => b.elim)).sign j =
        ((beside e Z).complex.deg j.2 * X.complex.deg j.1).negOnePow) ∧
      SameEntries ((stackMatch s (besideMatch e z) x).close .ofIsEmpty)
        (closedStackMatch (s := s) (e := e) x z)
        cert.partialTraceRotation.rotateTraceFront.hom.f
        cert.partialTraceRotation.rotateTraceBack.hom.f) ∧
    (SameEntries
        (stackMatch (Sum.elim s tC')
          ((strandChange (P := P) (k := k) huv).tensor (.refl strandsDiagram))
          (Diagram.Match.tensor (.refl strandsDiagram) (strandChange (P := P) (k := k) hcd)))
        (stackMatch (Sum.elim s tC')
          (Diagram.Match.tensor (.refl strandsDiagram) (strandChange (P := P) (k := k) hcd))
          ((strandChange (P := P) (k := k) huv).tensor (.refl strandsDiagram)))
        (distant s tC' (strandCrossing huv true) (strandCrossing hcd true)).hom.f
        (distant s tC' (strandCrossing huv false) (strandCrossing hcd false)).hom.f ∧
      SameEntries (traceStackMatch (s := s) (e := e) (strandChange huv) z)
        ((stackMatch (s ∘ e.symm ∘ Sum.inl) (besideMatch f curlChange) z).close .ofIsEmpty)
        cert.distantCrossingCurl.traceCurlFront.hom.f
        cert.distantCrossingCurl.traceCurlBack.hom.f) ∧
    (SameEntries (paddedMatch s e z) z (unpad s e Z).hom.f (unpad s e Z').hom.f ∧
      TransposeSign (bottomStep s e e' o p Z hc hb).hom.f
        (bottomStep s e e' o p Z hc hb).inv.f
        (fun i => FoamCat.RII.orientedSign (bottomState s e e' o p Z hc hb i)) ∧
      Preserves (fun i => (bottomState s e e' o p Z hc hb i).1 ≠
        (bottomState s e e' o p Z hc hb i).2)
        (fun _ => True) (bottomStep s e e' o p Z hc hb).hom.f) ∧
    (TransposeSign (bottomLevel s e e' o p Z R' hc hb).hom.f
        (bottomLevel s e e' o p Z R' hc hb).inv.f
        (fun i => FoamCat.RII.orientedSign (levelBigonState s e e' o p Z R' hc hb i)) ∧
      Preserves
        (fun i : (Z.complex.X.ι × Unit) ×
            ((strandCrossing (closedStrand_ne e (closedStrand e')) !p).complex.X.ι ×
              ((R'.complex.X.ι × Unit) ×
                (strandCrossing (closedStrand_ne e (closedStrand e')) p).complex.X.ι)) =>
          (i.1.1, i.2.2.1.1))
        (fun j : (Z.complex.X.ι × Unit) × R'.complex.X.ι => (j.1.1, j.2))
        cert.unpadBottomFinalCurl.levelStep.hom.f) ∧
    (SameEntries
        ((stackMatch tFin (besideMatch (firstSplit 1) z₁)
          (strandChange (closedStrand_ne (firstSplit 1) (closedStrand (firstSplit 0))))).close
            .ofIsEmpty)
        ((stackMatch (tFin ∘ (firstSplit 1).symm ∘ Sum.inl)
          (besideMatch unitSplit curlChange) z₁).close .ofIsEmpty)
        cert.unpadBottomFinalCurl.preRIIsoFront.hom.f
        cert.unpadBottomFinalCurl.preRIIsoBack.hom.f ∧
      TransposeSign cert.unpadBottomFinalCurl.preRIIsoFront.hom.f
        cert.unpadBottomFinalCurl.preRIIsoFront.inv.f (fun _ => 1)) :=
  ⟨⟨cert.recutBesideUniform.beside_stack_hom,
    cert.recutBesideUniform.word_parity,
    cert.recutBesideUniform.word_uniform⟩,
   ⟨cert.partialTraceRotation.trace_next,
    cert.partialTraceRotation.rotate_sign,
    cert.partialTraceRotation.rotate_to_trace.1⟩,
   ⟨cert.distantCrossingCurl.distant_crossings_sameEntries,
    cert.distantCrossingCurl.trace_to_curl.1⟩,
   ⟨cert.unpadBottomFinalCurl.unpad_coherence.2.2,
    cert.unpadBottomFinalCurl.step_coherence.1,
    cert.unpadBottomFinalCurl.step_coherence.2.1⟩,
   ⟨cert.unpadBottomFinalCurl.level_coherence.1,
    cert.unpadBottomFinalCurl.level_coherence.2.2⟩,
   ⟨cert.unpadBottomFinalCurl.final_curl_coherence.1,
    cert.unpadBottomFinalCurl.final_curl_coherence.2.1⟩⟩

end MasterAssembly

end ExoticS4.Gl2.Tangle.SweepAround.SweepPartialTraceBottomCurlAssembly
