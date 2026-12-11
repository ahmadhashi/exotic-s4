/-
Unified framed movie evaluator, quantum framing transport, adjoint Morse dictionary,
Reidemeister reversal, Type I certificates, ETW normalization audit, crossing-beside/cut-strand
decompositions, state-preserving recut squares, and geometric recut realization assembly
(Paper F l.582–601, 1195–1200, 1272–1283; Bar-Natan §8.3; ETW Lemma 3.18 & §4.3).
-/
module

public import ExoticS4.Lib.Gl2.Tangle.Movie.Basic
public import ExoticS4.Lib.Gl2.Tangle.Movie.Framing
public import ExoticS4.Lib.Gl2.Tangle.Movie.MorseDual
public import ExoticS4.Lib.Gl2.Tangle.Movie.Reidemeister
public import ExoticS4.Lib.Gl2.Tangle.Movie.Reversal
public import ExoticS4.Lib.Gl2.Tangle.Movie.TypeICertificates
public import ExoticS4.Lib.Gl2.Tangle.Movie.NormalizationAudit
public import ExoticS4.Lib.Gl2.Tangle.Movie.CrossingBeside
public import ExoticS4.Lib.Gl2.Tangle.Movie.CutStrand
public import ExoticS4.Lib.Gl2.Tangle.Movie.CutStrands
public import ExoticS4.Lib.Gl2.Tangle.Movie.StateMap
public import ExoticS4.Lib.Gl2.Tangle.Movie.RecutStates
public import ExoticS4.Lib.Gl2.Tangle.Movie.RecutSaddle
public import ExoticS4.Lib.Gl2.Tangle.Movie.RecutGeometry
public import ExoticS4.Lib.Gl2.Tangle.Movie.RecutRealization

/-!
# Unified Framed Movie Evaluator, Boundary Cut, and Finite Recut Assembly

Pure-library flagship assembly unifying all fifteen core framed tangle-movie, framing-transport,
Morse-duality, Reidemeister-reversal, Type I certificate, ETW normalization-audit,
crossing-beside, boundary-strand-cutting, state-bijection, recut-saddle, and geometric
recut-realization leaves under `ExoticS4.Lib.Gl2.Tangle.Movie.*`:

1. **Section 1 — Framed Movie Evaluator, Quantum Framing Transport & Adjoint Morse Dictionary
   (`CoreMovieFramingDualPackage`)**:
   Unifies `Basic`, `Framing`, and `MorseDual`: establishes categorical monoid, context-nesting,
   event-family translation (`mapEvents`), and framing-shift transport laws for `Movie.map`;
   develops the full `ℤ`-action and `k`-linear equivalence algebra of `shiftSingle`,
   `unshiftSingle`, `shiftSimple`, `unshiftSimple`, and `CrossinglessCertificateTarget`; lifts
   `FoamCat.dualObj` / `FoamCat.dualMap` to exact morphism-level adjoint formulas for Morse
   births, deaths, and saddles together with quantum-shift anti-commutation and single-term
   chain-map duality.
2. **Section 2 — Concrete Reidemeister Events, Time Reversal, Type I Certificates & ETW Audit
   (`ReidemeisterReversalAuditPackage`)**:
   Unifies `Reidemeister`, `Reversal`, `TypeICertificates`, and `NormalizationAudit`: proves
   structural involution and equivalence-symmetry calculus for `ReversibleClip`, realizes all
   eight `TypeI.Case` clips (`MM1–MM4`) inside `ReversibleClip` as self-reverse clips, packages
   framing-shifted integral `SimpleLocalHom` certificates and `+1` coefficients uniformly across
   all eight cases, and proves the full `Cx.negatedHEquiv` involution/composition/context/shift
   audit demonstrating that round-trip cancellations are invariant under simultaneous negation
   while `movieCoefficient` and `singleCoefficient` strictly separate `-1` from `+1` whenever
   `2` is invertible in a nontrivial ring.
3. **Section 3 — Crossing Beside a Flat Web & Finite Boundary Strand Cutting
   (`CrossingBesideCutStrandsPackage`)**:
   Unifies `CrossingBeside`, `CutStrand`, and `CutStrands`: develops shift, duality,
   commuting-surgery, and inverse-saddle-square calculus for `FoamCat.Beside` together with
   `CubeRecut` transport of `Beside.crossingLeft`/`Beside.crossingRight`; proves full closure
   laws for `FoamCat.IsPullback` (`id`, `comp`, `shift`, `reglue`, `reindex`, `tensor`) and the
   exact bridge `IsPullback → MapsStates`; extracts canonical finite-set `cutStrandsRecut`
   programs with pullback, state-bijection, `CubeRecut.single`, empty/singleton specialization,
   and successor/source laws.
4. **Section 4 — State-Preserving Maps, Recut State Bijections, Recut Saddle Squares & Geometric
   Realization (`RecutStateSaddleRealizationPackage`)**:
   Unifies `StateMap`, `RecutStates`, `RecutSaddle`, `RecutGeometry`, and `RecutRealization`:
   extends `IsStateBijection`, `MapsStates`, `Sends`, and `Matches` across shifts, duality,
   `DiagramContext` placements, and arbitrary `MovieTool.Recut` programs (constructing the
   canonical `Recut.vertexEquiv` and proving `Recut.matches` by structural induction), proves
   strict `-1`-negation obstruction for `MapsStates`/`Sends`, lifts `Web.insertMat_saddleMat`
   to an explicit crossing-subdivision `CubeRecut` with transpose/signed-edge laws, embeds
   `Movie ReidemeisterEvent` faithfully into `Movie (RecutEvent T)`, and proves framing-shift,
   homotopy, composition, context, coefficient-detection, and sign-separation theorems for
   `RecutRealization`.
5. **Section 5 — Master Framed Movie Evaluator & Cut-Recut Unifying Assembly
   (`FramedMovieEvaluatorCutRecutSystem`, `FramedMovieEvaluatorCutRecutIntegralAssembly`)**:
   Unifies all fifteen leaves under unconditional and `[CharZero R]` integral master structures
   and flagship cross-leaf theorems.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ExoticS4.Gl2.Tangle.Movie.FramedMovieEvaluatorCutRecutAssembly

open CategoryTheory Equiv ReidemeisterDiagram
open ExoticS4.Gl2.Tangle
open ExoticS4.Gl2.Tangle.MovieTool
open ExoticS4.Movie
open scoped Web

/-! ### Section 1: Framed Movie Evaluator, Quantum Framing Transport & Adjoint Morse Dictionary -/

section CoreMovieFramingDual

/-! #### 1.1 Framed movie syntax, event translation, context placement, and framing transport -/

section MovieEval

variable {R : Type*} [CommRing R] {P : Pigments R} {k : Type*} [CommRing k]
  [Algebra k R] [Invertible (2 : R)]

/-- Translate a movie along a family of morphisms of additional local events, keeping every
identity, Morse generator, concatenation, and one-hole exterior context intact. -/
def mapEvents
    {Event₁ Event₂ : {C : Type} → Diagram P k C → Diagram P k C → Type*}
    (F : ∀ {C : Type} {D E : Diagram P k C}, Event₁ D E → Event₂ D E)
    {C : Type} {D E : Diagram P k C} :
    Movie Event₁ D E → Movie Event₂ D E
  | .identity D => .identity D
  | .morse m => .morse m
  | .event e => .event (F e)
  | .then m n => .then (mapEvents F m) (mapEvents F n)
  | .inContext H m => .inContext H (mapEvents F m)

omit [CommRing k] [Algebra k R] [Invertible (2 : R)] in
/-- Translating along the identity event transformation is the identity on movies. -/
@[simp] theorem mapEvents_id
    {Event : {C : Type} → Diagram P k C → Diagram P k C → Type*}
    {C : Type} {D E : Diagram P k C} (m : Movie Event D E) :
    mapEvents (fun e => e) m = m := by
  induction m with
  | identity D => rfl
  | morse m => rfl
  | event e => rfl
  | «then» m n hm hn => simp only [mapEvents, hm, hn]
  | inContext H m hm => simp only [mapEvents, hm]

omit [CommRing k] [Algebra k R] [Invertible (2 : R)] in
/-- Event translation is strictly functorial with respect to composition of event maps. -/
theorem mapEvents_comp
    {Event₁ Event₂ Event₃ : {C : Type} → Diagram P k C → Diagram P k C → Type*}
    (F : ∀ {C : Type} {D E : Diagram P k C}, Event₁ D E → Event₂ D E)
    (G : ∀ {C : Type} {D E : Diagram P k C}, Event₂ D E → Event₃ D E)
    {C : Type} {D E : Diagram P k C} (m : Movie Event₁ D E) :
    mapEvents G (mapEvents F m) = mapEvents (fun e => G (F e)) m := by
  induction m with
  | identity D => rfl
  | morse m => rfl
  | event e => rfl
  | «then» m n hm hn => simp only [mapEvents, hm, hn]
  | inContext H m hm => simp only [mapEvents, hm]

/-- Naturality of `Movie.map` with respect to event-family translation. -/
theorem map_mapEvents
    {Event₁ Event₂ : {C : Type} → Diagram P k C → Diagram P k C → Type*}
    (F : ∀ {C : Type} {D E : Diagram P k C}, Event₁ D E → Event₂ D E)
    (eventMap : ∀ {C : Type} {D E : Diagram P k C}, Event₂ D E → (D.complex ⟶ E.complex))
    {C : Type} {D E : Diagram P k C} (m : Movie Event₁ D E) :
    (mapEvents F m).map eventMap = m.map (fun e => eventMap (F e)) := by
  induction m with
  | identity D => rfl
  | morse m => rfl
  | event e => rfl
  | «then» m n hm hn => simp only [mapEvents, Movie.map, hm, hn]
  | inContext H m hm => simp only [mapEvents, Movie.map, hm]

/-- Two event evaluators that agree pointwise evaluate every movie to the exact same chain map. -/
theorem map_congr_eventMap
    {Event : {C : Type} → Diagram P k C → Diagram P k C → Type*}
    (f g : ∀ {C : Type} {D E : Diagram P k C}, Event D E → (D.complex ⟶ E.complex))
    (hfg : ∀ {C : Type} {D E : Diagram P k C} (e : Event D E), f e = g e)
    {C : Type} {D E : Diagram P k C} (m : Movie Event D E) :
    m.map f = m.map g := by
  induction m with
  | identity D => rfl
  | morse m => rfl
  | event e => exact hfg e
  | «then» m n hm hn => simp only [Movie.map, hm, hn]
  | inContext H m hm => simp only [Movie.map, hm]

/-- Pointwise homotopic event evaluators evaluate every movie to homotopic chain maps. -/
theorem map_homotopic_of_eventMap
    {Event : {C : Type} → Diagram P k C → Diagram P k C → Type*}
    (f g : ∀ {C : Type} {D E : Diagram P k C}, Event D E → (D.complex ⟶ E.complex))
    (hfg : ∀ {C : Type} {D E : Diagram P k C} (e : Event D E), Cx.Homotopic (f e) (g e))
    {C : Type} {D E : Diagram P k C} (m : Movie Event D E) :
    Cx.Homotopic (m.map f) (m.map g) := by
  induction m with
  | identity D => exact Cx.Homotopic.refl _
  | morse m => exact Cx.Homotopic.refl _
  | event e => exact hfg e
  | «then» m n hm hn =>
    exact (hm.comp_left (n.map f)).trans (hn.comp_right (m.map g))
  | inContext H m hm => exact H.map_homotopic hm

variable {Event : {C : Type} → Diagram P k C → Diagram P k C → Type*}
  (eventMap : ∀ {C : Type} {D E : Diagram P k C}, Event D E → (D.complex ⟶ E.complex))

/-- Movie evaluation is strictly associative with respect to concatenation. -/
theorem map_then_assoc {C : Type} {D E F G : Diagram P k C}
    (m : Movie Event D E) (n : Movie Event E F) (p : Movie Event F G) :
    ((m.then n).then p).map eventMap = (m.then (n.then p)).map eventMap :=
  Category.assoc _ _ _

/-- Left identity law for movie concatenation under evaluation. -/
theorem map_identity_then {C : Type} {D E : Diagram P k C} (m : Movie Event D E) :
    ((Movie.identity D).then m).map eventMap = m.map eventMap :=
  Category.id_comp _

/-- Right identity law for movie concatenation under evaluation. -/
theorem map_then_identity {C : Type} {D E : Diagram P k C} (m : Movie Event D E) :
    (m.then (.identity E)).map eventMap = m.map eventMap :=
  Category.comp_id _

/-- Placing the identity movie in any one-hole context evaluates to the identity chain map. -/
theorem map_inContext_identity {C C' : Type} (H : DiagramContext P k C C') (D : Diagram P k C) :
    (Movie.inContext H (.identity (Event := Event) D)).map eventMap =
      𝟙 (H.plug D).complex :=
  H.map_id D

/-- Placing a concatenated movie in a one-hole context evaluates to the composite of placed maps. -/
theorem map_inContext_then {C C' : Type} (H : DiagramContext P k C C')
    {D E F : Diagram P k C} (m : Movie Event D E) (n : Movie Event E F) :
    (Movie.inContext H (m.then n)).map eventMap =
      (Movie.inContext H m).map eventMap ≫ (Movie.inContext H n).map eventMap :=
  H.map_comp _ _

/-- Evaluation of a Morse birth movie is the explicit `FoamCat.birthMap` chain map. -/
@[simp] theorem map_morse_birth {C : Type} (X : FoamCat P k C) :
    (Movie.morse (Event := Event) (.birth X)).map eventMap = X.birthMap := rfl

/-- Evaluation of a Morse death movie is the explicit `FoamCat.deathMap` chain map. -/
@[simp] theorem map_morse_death {C : Type} (X : FoamCat P k C) :
    (Movie.morse (Event := Event) (.death X)).map eventMap = X.deathMap := rfl

/-- Evaluation of a Morse saddle movie is the explicit `FoamCat.saddleMap` chain map. -/
@[simp] theorem map_morse_saddle {C : Type} (X : FoamCat P k C) {a b : X.E} (h : a ≠ b) :
    (Movie.morse (Event := Event) (.saddle X a b h)).map eventMap = X.saddleMap h := rfl

/-- Concatenation respects chain homotopy in both slots. -/
theorem map_then_homotopic {C : Type} {D E F : Diagram P k C}
    {m₁ m₂ : Movie Event D E} {n₁ n₂ : Movie Event E F}
    (hm : Cx.Homotopic (m₁.map eventMap) (m₂.map eventMap))
    (hn : Cx.Homotopic (n₁.map eventMap) (n₂.map eventMap)) :
    Cx.Homotopic ((m₁.then n₁).map eventMap) ((m₂.then n₂).map eventMap) :=
  (hm.comp_left (n₁.map eventMap)).trans (hn.comp_right (m₂.map eventMap))

end MovieEval

/-! #### 1.2 Quantum framing shift calculus and `SimpleLocalHom` groupoid action -/

section FramingCalculus

variable {R : Type} [CommRing R] [Invertible (2 : R)]
  {k : Type} [CommRing k] [Algebra k R] {P : Pigments R} {C : Type}

omit [Invertible (2 : R)] [CommRing k] [Algebra k R] in
/-- Shifting a foam object by `0` is strictly the identity on objects. -/
@[simp] theorem shiftObj_zero (X : FoamCat P k C) :
    FoamCat.shiftObj X 0 = X := by
  cases X
  simp [FoamCat.shiftObj]

omit [Invertible (2 : R)] [CommRing k] [Algebra k R] in
/-- Successive quantum shifts add strictly on objects. -/
theorem shiftObj_add (X : FoamCat P k C) (m n : ℤ) :
    FoamCat.shiftObj (FoamCat.shiftObj X m) n = FoamCat.shiftObj X (m + n) := by
  cases X
  simp [FoamCat.shiftObj, add_assoc]

omit [Invertible (2 : R)] [CommRing k] [Algebra k R] in
/-- Shifting by `n` then `-n` recovers the exact original object. -/
@[simp] theorem shiftObj_neg_cancel (X : FoamCat P k C) (n : ℤ) :
    FoamCat.shiftObj (FoamCat.shiftObj X n) (-n) = X := by
  rw [shiftObj_add, add_neg_cancel, shiftObj_zero]

omit [Invertible (2 : R)] [CommRing k] [Algebra k R] in
/-- Shifting by `-n` then `n` recovers the exact original object. -/
@[simp] theorem shiftObj_neg_cancel_left (X : FoamCat P k C) (n : ℤ) :
    FoamCat.shiftObj (FoamCat.shiftObj X (-n)) n = X := by
  rw [shiftObj_add, neg_add_cancel, shiftObj_zero]

private theorem foam_heq_of_val {E₁ E₂ : Type} [Fintype E₁] [DecidableEq E₁]
    [Fintype E₂] [DecidableEq E₂] {W₁ : Web C E₁} {W₂ : Web C E₂}
    {s₁ s₁' s₂ s₂' : ℤ} (hs₁ : s₁ = s₁') (hs₂ : s₂ = s₂')
    {f : (⟨E₁, W₁, s₁⟩ : FoamCat P k C) ⟶ ⟨E₂, W₂, s₂⟩}
    {g : (⟨E₁, W₁, s₁'⟩ : FoamCat P k C) ⟶ ⟨E₂, W₂, s₂'⟩}
    (hv : f.val = g.val) : HEq f g := by
  subst hs₁ hs₂
  exact heq_of_eq (Subtype.ext hv)

private theorem cx_ext_same_idx {ι : Type} [Fintype ι]
    {X₁ X₂ : ι → FoamCat P k C} (hX : X₁ = X₂)
    {deg₁ deg₂ : ι → ℤ} (hdeg : deg₁ = deg₂)
    {d₁ : (⟨ι, X₁⟩ : Mat_ (FoamCat P k C)) ⟶ ⟨ι, X₁⟩}
    {d₂ : (⟨ι, X₂⟩ : Mat_ (FoamCat P k C)) ⟶ ⟨ι, X₂⟩}
    (hd : HEq d₁ d₂) {hd₁ hd₂ hsq₁ hsq₂} :
    (⟨⟨ι, X₁⟩, deg₁, d₁, hd₁, hsq₁⟩ : Cx (FoamCat P k C)) =
      ⟨⟨ι, X₂⟩, deg₂, d₂, hd₂, hsq₂⟩ := by
  subst hX hdeg
  cases hd
  rfl

/-- `shiftCx 0` acts as the strict identity on complexes. -/
theorem shiftCx_zero_obj (K : Cx (FoamCat P k C)) :
    (FoamCat.shiftCx (P := P) (k := k) (C := C) 0).obj K = K := by
  cases K with
  | mk X deg d d_deg d_sq =>
    cases X with
    | mk ι X =>
      have hX : (fun i => FoamCat.shiftObj (X i) 0) = X := funext fun i => shiftObj_zero (X i)
      refine cx_ext_same_idx hX rfl ?_
      refine Function.hfunext rfl fun i _ hi => ?_
      subst hi
      refine Function.hfunext rfl fun j _ hj => ?_
      subst hj
      exact foam_heq_of_val (add_zero (X i).shift) (add_zero (X j).shift) rfl

/-- Successive `shiftCx` functors compose additively on objects. -/
theorem shiftCx_add_obj (K : Cx (FoamCat P k C)) (m n : ℤ) :
    (FoamCat.shiftCx (P := P) (k := k) (C := C) n).obj
      ((FoamCat.shiftCx (P := P) (k := k) (C := C) m).obj K) =
    (FoamCat.shiftCx (P := P) (k := k) (C := C) (m + n)).obj K := by
  cases K with
  | mk X deg d d_deg d_sq =>
    cases X with
    | mk ι X =>
      have hX : (fun i => FoamCat.shiftObj (FoamCat.shiftObj (X i) m) n) =
          (fun i => FoamCat.shiftObj (X i) (m + n)) :=
        funext fun i => shiftObj_add (X i) m n
      refine cx_ext_same_idx hX rfl ?_
      refine Function.hfunext rfl fun i _ hi => ?_
      subst hi
      refine Function.hfunext rfl fun j _ hj => ?_
      subst hj
      exact foam_heq_of_val (add_assoc (X i).shift m n) (add_assoc (X j).shift m n) rfl

/-- `shiftSingle` preserves composition of single-term chain maps. -/
@[simp] theorem shiftSingle_comp {X Y Z : FoamCat P k C} (n : ℤ)
    (φ : Cx.single X 0 ⟶ Cx.single Y 0) (ψ : Cx.single Y 0 ⟶ Cx.single Z 0) :
    FoamCat.shiftSingle n (φ ≫ ψ) =
      FoamCat.shiftSingle n φ ≫ FoamCat.shiftSingle n ψ :=
  Cx.single_entry_ext (Subtype.ext rfl)

/-- `unshiftSingle` preserves composition of single-term chain maps. -/
@[simp] theorem unshiftSingle_comp {X Y Z : FoamCat P k C} (n : ℤ)
    (φ : Cx.single (FoamCat.shiftObj X n) 0 ⟶ Cx.single (FoamCat.shiftObj Y n) 0)
    (ψ : Cx.single (FoamCat.shiftObj Y n) 0 ⟶ Cx.single (FoamCat.shiftObj Z n) 0) :
    FoamCat.unshiftSingle n (φ ≫ ψ) =
      FoamCat.unshiftSingle n φ ≫ FoamCat.unshiftSingle n ψ :=
  Cx.single_entry_ext (Subtype.ext rfl)

/-- `shiftHomEquiv` preserves addition, zero, and scalar multiplication on foam Hom modules. -/
theorem shiftHomEquiv_linear_laws (X Y : FoamCat P k C) (n : ℤ)
    (f g : FoamCat.shiftObj X n ⟶ FoamCat.shiftObj Y n) (c : k) :
    FoamCat.shiftHomEquiv X Y n (f + g) =
        FoamCat.shiftHomEquiv X Y n f + FoamCat.shiftHomEquiv X Y n g ∧
      FoamCat.shiftHomEquiv X Y n (c • f) = c • FoamCat.shiftHomEquiv X Y n f ∧
      FoamCat.shiftHomEquiv X Y n 0 = 0 :=
  ⟨map_add _ f g, map_smul _ c f, map_zero _⟩

/-- `shiftHomEquiv` is strictly two-sided inverse to `shiftMap n`. -/
theorem shiftHomEquiv_shiftMap (X Y : FoamCat P k C) (n : ℤ)
    (f : X ⟶ Y) (g : FoamCat.shiftObj X n ⟶ FoamCat.shiftObj Y n) :
    FoamCat.shiftHomEquiv X Y n (FoamCat.shiftMap n f) = f ∧
      FoamCat.shiftMap n (FoamCat.shiftHomEquiv X Y n g) = g :=
  ⟨Subtype.ext rfl, Subtype.ext rfl⟩

/-- `shiftSingle` is injective: shifted single-term maps are equal iff originals are equal. -/
theorem shiftSingle_eq_iff {X Y : FoamCat P k C} (n : ℤ)
    {φ ψ : Cx.single X 0 ⟶ Cx.single Y 0} :
    FoamCat.shiftSingle n φ = FoamCat.shiftSingle n ψ ↔ φ = ψ :=
  ⟨fun h => (by
      simpa only [FoamCat.unshiftSingle_shiftSingle] using
        congrArg (FoamCat.unshiftSingle n) h),
    fun h => congrArg (FoamCat.shiftSingle n) h⟩

/-- `unshiftSingle` is injective: unshifted maps are equal iff shifted maps are equal. -/
theorem unshiftSingle_eq_iff {X Y : FoamCat P k C} (n : ℤ)
    {φ ψ : Cx.single (FoamCat.shiftObj X n) 0 ⟶ Cx.single (FoamCat.shiftObj Y n) 0} :
    FoamCat.unshiftSingle n φ = FoamCat.unshiftSingle n ψ ↔ φ = ψ :=
  ⟨fun h => (by
      simpa only [FoamCat.shiftSingle_unshiftSingle] using
        congrArg (FoamCat.shiftSingle n) h),
    fun h => congrArg (FoamCat.unshiftSingle n) h⟩

/-- `shiftCx n` on a single-term map has the exact same matrix entry as `shiftSingle n`. -/
theorem shiftCx_map_single_val {X Y : FoamCat P k C} (n : ℤ)
    (φ : Cx.single X 0 ⟶ Cx.single Y 0) :
    (((FoamCat.shiftCx n).map φ).f () ()).val =
      ((FoamCat.shiftSingle n φ).f () ()).val := rfl

/-- Unshifting preserves every single-term diagonal pigment coefficient. -/
theorem singleCoefficient_unshift (X : FoamCat P k C) (n : ℤ) (σ : X.E → Bool)
    (φ : Cx.single (FoamCat.shiftObj X n) 0 ⟶ Cx.single (FoamCat.shiftObj X n) 0) :
    FoamCat.singleCoefficient X σ (FoamCat.unshiftSingle n φ) =
      FoamCat.singleCoefficient (FoamCat.shiftObj X n) σ φ := rfl

/-- `shiftSimple` followed by `unshiftSimple` recovers the exact generator and coefficient map. -/
theorem unshiftSimple_shiftSimple_data {X Y : FoamCat P k C} (n : ℤ)
    (S : Cx.SimpleLocalHom (k := k) (Cx.single X 0) (Cx.single Y 0)) :
    (FoamCat.unshiftSimple n (FoamCat.shiftSimple n S)).generator = S.generator ∧
    (FoamCat.unshiftSimple n (FoamCat.shiftSimple n S)).coefficient = S.coefficient := by
  refine ⟨FoamCat.unshiftSingle_shiftSingle n S.generator, funext fun φ => ?_⟩
  simp only [FoamCat.unshiftSimple, FoamCat.shiftSimple, FoamCat.unshiftSingle_shiftSingle]

/-- `unshiftSimple` followed by `shiftSimple` recovers the exact generator and coefficient map. -/
theorem shiftSimple_unshiftSimple_data {X Y : FoamCat P k C} (n : ℤ)
    (S : Cx.SimpleLocalHom (k := k)
      (Cx.single (FoamCat.shiftObj X n) 0) (Cx.single (FoamCat.shiftObj Y n) 0)) :
    (FoamCat.shiftSimple n (FoamCat.unshiftSimple n S)).generator = S.generator ∧
    (FoamCat.shiftSimple n (FoamCat.unshiftSimple n S)).coefficient = S.coefficient := by
  refine ⟨FoamCat.shiftSingle_unshiftSingle n S.generator, funext fun φ => ?_⟩
  simp only [FoamCat.shiftSimple, FoamCat.unshiftSimple, FoamCat.shiftSingle_unshiftSingle]

/-- Evaluating a shifted `SimpleLocalHom` on a shifted map recovers the exact original scalar. -/
@[simp] theorem shiftSimple_coefficient_shiftSingle {X Y : FoamCat P k C} (n : ℤ)
    (S : Cx.SimpleLocalHom (k := k) (Cx.single X 0) (Cx.single Y 0))
    (φ : Cx.single X 0 ⟶ Cx.single Y 0) :
    (FoamCat.shiftSimple n S).coefficient (FoamCat.shiftSingle n φ) = S.coefficient φ := by
  simp only [FoamCat.shiftSimple, FoamCat.unshiftSingle_shiftSingle]

/-- Evaluating an unshifted `SimpleLocalHom` on an unshifted map recovers the exact scalar. -/
@[simp] theorem unshiftSimple_coefficient_unshiftSingle {X Y : FoamCat P k C} (n : ℤ)
    (S : Cx.SimpleLocalHom (k := k)
      (Cx.single (FoamCat.shiftObj X n) 0) (Cx.single (FoamCat.shiftObj Y n) 0))
    (φ : Cx.single (FoamCat.shiftObj X n) 0 ⟶ Cx.single (FoamCat.shiftObj Y n) 0) :
    (FoamCat.unshiftSimple n S).coefficient (FoamCat.unshiftSingle n φ) = S.coefficient φ := by
  simp only [FoamCat.unshiftSimple, FoamCat.shiftSingle_unshiftSingle]

/-- Any two quantum shifts of the same web have equivalent `CrossinglessCertificateTarget`s. -/
theorem crossinglessCertificate_shift_eq_iff (X : FoamCat P k C) (m n : ℤ) :
    FoamCat.CrossinglessCertificateTarget (FoamCat.shiftObj X m) ↔
      FoamCat.CrossinglessCertificateTarget (FoamCat.shiftObj X n) :=
  (FoamCat.crossinglessCertificate_shift_iff X m).trans
    (FoamCat.crossinglessCertificate_shift_iff X n).symm

/-- `shiftCx n` commutes with `Cx.smulMap c` on arbitrary foam complexes. -/
theorem shiftCx_map_smul {K L : Cx (FoamCat P k C)} (n : ℤ) (c : k) (φ : K ⟶ L) :
    (FoamCat.shiftCx n).map (Cx.smulMap c φ) =
      Cx.smulMap c ((FoamCat.shiftCx n).map φ) :=
  Cx.hom_ext (Mat_.hom_ext _ _ fun _ _ => Subtype.ext rfl)

/-- Whole-complex framing transport preserves chain homotopy of arbitrary movie maps. -/
theorem movie_map_shiftCx_homotopic
    {Event : {C : Type} → Diagram P k C → Diagram P k C → Type*}
    (eventMap : ∀ {C : Type} {D E : Diagram P k C}, Event D E → (D.complex ⟶ E.complex))
    {D E : Diagram P k C} (m₁ m₂ : Movie Event D E) (n : ℤ)
    (h : Cx.Homotopic (m₁.map eventMap) (m₂.map eventMap)) :
    Cx.Homotopic ((FoamCat.shiftCx n).map (m₁.map eventMap))
      ((FoamCat.shiftCx n).map (m₂.map eventMap)) :=
  h.map (FoamCat.shiftFunctor P k C n)

/-- Whole-complex framing transport respects movie concatenation on the nose. -/
theorem movie_map_then_shiftCx
    {Event : {C : Type} → Diagram P k C → Diagram P k C → Type*}
    (eventMap : ∀ {C : Type} {D E : Diagram P k C}, Event D E → (D.complex ⟶ E.complex))
    {D E F : Diagram P k C} (m : Movie Event D E) (m' : Movie Event E F) (n : ℤ) :
    (FoamCat.shiftCx n).map ((m.then m').map eventMap) =
      (FoamCat.shiftCx n).map (m.map eventMap) ≫
        (FoamCat.shiftCx n).map (m'.map eventMap) :=
  (FoamCat.shiftCx n).map_comp (m.map eventMap) (m'.map eventMap)

/-- Whole-complex framing transport preserves the identity movie on the nose. -/
theorem movie_map_identity_shiftCx
    {Event : {C : Type} → Diagram P k C → Diagram P k C → Type*}
    (eventMap : ∀ {C : Type} {D E : Diagram P k C}, Event D E → (D.complex ⟶ E.complex))
    (D : Diagram P k C) (n : ℤ) :
    (FoamCat.shiftCx n).map ((Movie.identity (Event := Event) D).map eventMap) =
      𝟙 ((FoamCat.shiftCx n).obj D.complex) :=
  (FoamCat.shiftCx n).map_id D.complex

/-- Framing shift commutes with scalar multiplication inside `movieCoefficient`. -/
theorem movieCoefficient_shift_smul {K L : Cx (FoamCat P k C)} (n : ℤ) (c : k)
    (i : K.X.ι) (j : L.X.ι) (σ : (K.X.X i).E → Bool) (τ : (L.X.X j).E → Bool)
    (φ : K ⟶ L) :
    FoamCat.movieCoefficient (K := (FoamCat.shiftCx n).obj K) (L := (FoamCat.shiftCx n).obj L)
      i j σ τ ((FoamCat.shiftCx n).map (Cx.smulMap c φ)) =
      algebraMap k R c * FoamCat.movieCoefficient i j σ τ φ := by
  rw [FoamCat.movieCoefficient_shift, FoamCat.movieCoefficient_smul]

end FramingCalculus

/-! #### 1.3 Adjoint Morse foam dictionary and quantum-shift anti-commutation -/

section MorseDuality

variable {R : Type} [CommRing R] [Invertible (2 : R)]
  {k : Type} [CommRing k] [Algebra k R] {P : Pigments R} {C : Type}

omit [Invertible (2 : R)] [CommRing k] [Algebra k R] in
/-- Foam duality is a strict involution on objects. -/
@[simp] theorem dualObj_dualObj (X : FoamCat P k C) :
    FoamCat.dualObj (FoamCat.dualObj X) = X := by
  cases X
  simp [FoamCat.dualObj]

omit [Invertible (2 : R)] [CommRing k] [Algebra k R] in
/-- Quantum duality anti-commutes with quantum framing shifts on objects. -/
theorem dualObj_shiftObj (X : FoamCat P k C) (n : ℤ) :
    FoamCat.dualObj (FoamCat.shiftObj X n) = FoamCat.shiftObj (FoamCat.dualObj X) (-n) := by
  cases X
  simp [FoamCat.dualObj, FoamCat.shiftObj]
  omega

omit [Invertible (2 : R)] [CommRing k] [Algebra k R] in
/-- Adding a circle commutes strictly with quantum framing shifts. -/
theorem shiftObj_withCircle (X : FoamCat P k C) (m n : ℤ) :
    FoamCat.shiftObj (X.withCircle m) n = (FoamCat.shiftObj X n).withCircle m := by
  cases X
  simp [FoamCat.shiftObj, FoamCat.withCircle, add_right_comm]

omit [Invertible (2 : R)] [CommRing k] [Algebra k R] in
/-- Surgery commutes strictly with quantum framing shifts. -/
theorem shiftObj_surgery (X : FoamCat P k C) (a b : X.E) (n : ℤ) :
    FoamCat.shiftObj (X.surgery a b) n = (FoamCat.shiftObj X n).surgery a b := by
  cases X
  simp [FoamCat.shiftObj, FoamCat.surgery, add_right_comm]

omit [Invertible (2 : R)] [CommRing k] [Algebra k R] in
/-- The adjoint of a death has exactly the birth's shifted target. -/
theorem dual_death_target (X : FoamCat P k C) :
    FoamCat.dualObj (X.withCircle 1) = (FoamCat.dualObj X).withCircle (-1) :=
  FoamCat.dualObj_withCircle X 1

private theorem eqToHom_sameE_comp_val {E : Type} [Fintype E] [DecidableEq E]
    {W₁ W₂ : Web C E} {s₁ s₂ : ℤ} {Z : FoamCat P k C}
    (h : (⟨E, W₁, s₁⟩ : FoamCat P k C) = ⟨E, W₂, s₂⟩)
    (f : (⟨E, W₂, s₂⟩ : FoamCat P k C) ⟶ Z) :
    (eqToHom h ≫ f).val = f.val := by
  cases h
  rw [eqToHom_refl, Category.id_comp]

private theorem comp_eqToHom_sameE_val {E : Type} [Fintype E] [DecidableEq E]
    {X : FoamCat P k C} {W₁ W₂ : Web C E} {s₁ s₂ : ℤ}
    (f : X ⟶ (⟨E, W₁, s₁⟩ : FoamCat P k C))
    (h : (⟨E, W₁, s₁⟩ : FoamCat P k C) = ⟨E, W₂, s₂⟩) :
    (f ≫ eqToHom h).val = f.val := by
  cases h
  rw [eqToHom_refl, Category.comp_id]

/-- Morphism-level adjoint formula for Morse birth: dualizing `X.birth` equals `(dualObj X).death`
conjugated by the strict object identity `dual_birth_source`. -/
theorem dualMap_birth (X : FoamCat P k C) :
    FoamCat.dualMap X.birth =
      eqToHom (FoamCat.dual_birth_source X) ≫ (FoamCat.dualObj X).death := by
  apply Subtype.ext
  exact (FoamCat.dual_birth_val X).trans
    (eqToHom_sameE_comp_val (FoamCat.dual_birth_source X) (FoamCat.dualObj X).death).symm

/-- Morphism-level adjoint formula for Morse death: dualizing `X.death` equals `(dualObj X).birth`
followed by the strict object identity `(dual_death_target X).symm`. -/
theorem dualMap_death (X : FoamCat P k C) :
    FoamCat.dualMap X.death =
      (FoamCat.dualObj X).birth ≫ eqToHom (dual_death_target X).symm := by
  apply Subtype.ext
  exact (FoamCat.dual_death_val X).trans
    (comp_eqToHom_sameE_val (FoamCat.dualObj X).birth (dual_death_target X).symm).symm

/-- Morphism-level adjoint formula for Morse saddle: dualizing `X.saddle h` equals the reverse
saddle on `dualObj (X.surgery a b)` followed by `dual_saddle_target`. -/
theorem dualMap_saddle (X : FoamCat P k C) {a b : X.E} (h : a ≠ b) :
    FoamCat.dualMap (X.saddle h) =
      (FoamCat.dualObj (X.surgery a b)).saddle h ≫
        eqToHom (FoamCat.dual_saddle_target X a b) := by
  apply Subtype.ext
  exact (FoamCat.dual_saddle_val X h).trans
    (comp_eqToHom_sameE_val ((FoamCat.dualObj (X.surgery a b)).saddle h)
      (FoamCat.dual_saddle_target X a b)).symm

/-- Shifting a Morse birth matrix is matrix-identical to birth on the shifted object. -/
theorem shiftMap_birth_val (X : FoamCat P k C) (n : ℤ) :
    (FoamCat.shiftMap n X.birth).val = ((FoamCat.shiftObj X n).birth).val := rfl

/-- Shifting a Morse death matrix is matrix-identical to death on the shifted object. -/
theorem shiftMap_death_val (X : FoamCat P k C) (n : ℤ) :
    (FoamCat.shiftMap n X.death).val = ((FoamCat.shiftObj X n).death).val := rfl

/-- Shifting a Morse saddle matrix is matrix-identical to saddle on the shifted object. -/
theorem shiftMap_saddle_val (X : FoamCat P k C) {a b : X.E} (h : a ≠ b) (n : ℤ) :
    (FoamCat.shiftMap n (X.saddle h)).val = ((FoamCat.shiftObj X n).saddle h).val := rfl

/-- Dualizing a shifted foam morphism yields the exact same underlying matrix as shifting the
dualized morphism by `-n`. -/
theorem dualMap_shiftMap_val {X Y : FoamCat P k C} (n : ℤ) (f : X ⟶ Y) :
    (FoamCat.dualMap (FoamCat.shiftMap n f)).val =
      (FoamCat.shiftMap (-n) (FoamCat.dualMap f)).val := rfl

/-- Double dualization returns the exact original matrix. -/
theorem dualMap_dualMap_val {X Y : FoamCat P k C} (f : X ⟶ Y) :
    (FoamCat.dualMap (FoamCat.dualMap f)).val = f.val :=
  Matrix.transpose_transpose f.val

/-- Lift foam duality to single-term degree-zero chain maps. -/
def dualSingle {X Y : FoamCat P k C} (φ : Cx.single X 0 ⟶ Cx.single Y 0) :
    Cx.single (FoamCat.dualObj Y) 0 ⟶ Cx.single (FoamCat.dualObj X) 0 :=
  Cx.singleMap (FoamCat.dualMap (φ.f () ())) 0

/-- `dualSingle` sends the identity single-term chain map to the dual identity. -/
@[simp] theorem dualSingle_id (X : FoamCat P k C) :
    dualSingle (𝟙 (Cx.single X 0)) = 𝟙 (Cx.single (FoamCat.dualObj X) 0) :=
  Cx.single_entry_ext (by
    simp only [dualSingle, Cx.singleMap, Cx.id_f, Cx.single, Mat_.id_apply_self,
      FoamCat.dualMap_id])

/-- `dualSingle` reverses composition of single-term chain maps. -/
@[simp] theorem dualSingle_comp {X Y Z : FoamCat P k C}
    (φ : Cx.single X 0 ⟶ Cx.single Y 0) (ψ : Cx.single Y 0 ⟶ Cx.single Z 0) :
    dualSingle (φ ≫ ψ) = dualSingle ψ ≫ dualSingle φ :=
  Cx.single_entry_ext (by
    simp only [dualSingle, Cx.singleMap, Cx.comp_f, Cx.single, Mat_.comp_apply,
      Fintype.sum_unique, FoamCat.dualMap_comp])

/-- `dualSingle` preserves scalar multiplication without any sign. -/
@[simp] theorem dualSingle_smul {X Y : FoamCat P k C} (c : k)
    (φ : Cx.single X 0 ⟶ Cx.single Y 0) :
    dualSingle (Cx.smulMap c φ) = Cx.smulMap c (dualSingle φ) :=
  Cx.single_entry_ext (FoamCat.dualMap_smul c (φ.f () ()))

/-- `dualSingle` preserves diagonal pigment coefficients on every colouring. -/
theorem singleCoefficient_dualSingle (X : FoamCat P k C) (σ : X.E → Bool)
    (φ : Cx.single X 0 ⟶ Cx.single X 0) :
    FoamCat.singleCoefficient (FoamCat.dualObj X) σ (dualSingle φ) =
      FoamCat.singleCoefficient X σ φ := rfl

/-- `dualSingle` on a `Movie.morse (.birth X)` chain map has the exact matrix of `deathMap`. -/
theorem dualSingle_morse_birth_val
    {Event : {C : Type} → Diagram P k C → Diagram P k C → Type*}
    (eventMap : ∀ {C : Type} {D E : Diagram P k C}, Event D E → (D.complex ⟶ E.complex))
    (X : FoamCat P k C) :
    ((dualSingle ((Movie.morse (Event := Event) (.birth X)).map eventMap)).f () ()).val =
      (((FoamCat.dualObj X).deathMap).f () ()).val :=
  FoamCat.dual_birth_val X

/-- `dualSingle` on a `Movie.morse (.death X)` chain map has the exact matrix of `birthMap`. -/
theorem dualSingle_morse_death_val
    {Event : {C : Type} → Diagram P k C → Diagram P k C → Type*}
    (eventMap : ∀ {C : Type} {D E : Diagram P k C}, Event D E → (D.complex ⟶ E.complex))
    (X : FoamCat P k C) :
    ((dualSingle ((Movie.morse (Event := Event) (.death X)).map eventMap)).f () ()).val =
      (((FoamCat.dualObj X).birthMap).f () ()).val :=
  FoamCat.dual_death_val X

/-- `dualSingle` on a `Movie.morse (.saddle X a b h)` chain map has the exact reverse saddle
matrix. -/
theorem dualSingle_morse_saddle_val
    {Event : {C : Type} → Diagram P k C → Diagram P k C → Type*}
    (eventMap : ∀ {C : Type} {D E : Diagram P k C}, Event D E → (D.complex ⟶ E.complex))
    (X : FoamCat P k C) {a b : X.E} (h : a ≠ b) :
    ((dualSingle ((Movie.morse (Event := Event) (.saddle X a b h)).map eventMap)).f () ()).val =
      (((FoamCat.dualObj (X.surgery a b)).saddleMap h).f () ()).val :=
  FoamCat.dual_saddle_val X h

end MorseDuality

/-! #### 1.4 Section 1 bundled package -/

/-- Bundled Section 1 package unifying `Basic`, `Framing`, and `MorseDual`: framed movie
evaluation laws, quantum framing transport of single-term and full-complex maps/certificates,
and the exact algebraic adjoint dictionary for Morse generators. -/
structure CoreMovieFramingDualPackage (R : Type) [CommRing R] (P : Pigments R) (k : Type)
    [CommRing k] [Algebra k R] [Invertible (2 : R)] : Type 1 where
  /-- Quantum shift `k`-linear equivalence on degree-zero foam Hom modules. -/
  shiftEquiv : ∀ {C : Type} (X Y : FoamCat P k C) (n : ℤ),
    (FoamCat.shiftObj X n ⟶ FoamCat.shiftObj Y n) ≃ₗ[k] (X ⟶ Y)
  /-- Contravariant foam duality lifted to single-term degree-zero chain maps. -/
  dualSingleMap : ∀ {C : Type} {X Y : FoamCat P k C},
    (Cx.single X 0 ⟶ Cx.single Y 0) →
      (Cx.single (FoamCat.dualObj Y) 0 ⟶ Cx.single (FoamCat.dualObj X) 0)
  /-- Quantum shift round-trip on single-term maps. -/
  shiftSingle_roundTrip : ∀ {C : Type} {X Y : FoamCat P k C} (n : ℤ)
      (φ : Cx.single X 0 ⟶ Cx.single Y 0)
      (ψ : Cx.single (FoamCat.shiftObj X n) 0 ⟶ Cx.single (FoamCat.shiftObj Y n) 0),
    FoamCat.unshiftSingle n (FoamCat.shiftSingle n φ) = φ ∧
      FoamCat.shiftSingle n (FoamCat.unshiftSingle n ψ) = ψ
  /-- Shift-invariance of `CrossinglessCertificateTarget` across arbitrary integer offsets. -/
  certificate_shift_iff : ∀ {C : Type} (X : FoamCat P k C) (m n : ℤ),
    FoamCat.CrossinglessCertificateTarget (FoamCat.shiftObj X m) ↔
      FoamCat.CrossinglessCertificateTarget (FoamCat.shiftObj X n)
  /-- Full-complex coefficient invariance under `shiftCx n`. -/
  movieCoefficient_shift_eq : ∀ {C : Type} {K L : Cx (FoamCat P k C)} (n : ℤ)
      (i : K.X.ι) (j : L.X.ι) (σ : (K.X.X i).E → Bool) (τ : (L.X.X j).E → Bool) (φ : K ⟶ L),
    FoamCat.movieCoefficient (K := (FoamCat.shiftCx n).obj K) (L := (FoamCat.shiftCx n).obj L)
      i j σ τ ((FoamCat.shiftCx n).map φ) = FoamCat.movieCoefficient i j σ τ φ
  /-- Quantum shift anti-commutes with foam duality on objects. -/
  dual_shift_obj : ∀ {C : Type} (X : FoamCat P k C) (n : ℤ),
    FoamCat.dualObj (FoamCat.shiftObj X n) = FoamCat.shiftObj (FoamCat.dualObj X) (-n)
  /-- Exact morphism-level adjoint formulas for Morse births, deaths, and saddles. -/
  morse_adjoints : ∀ {C : Type} (X : FoamCat P k C),
    FoamCat.dualMap X.birth =
        eqToHom (FoamCat.dual_birth_source X) ≫ (FoamCat.dualObj X).death ∧
      FoamCat.dualMap X.death =
        (FoamCat.dualObj X).birth ≫ eqToHom (dual_death_target X).symm ∧
      ∀ {a b : X.E} (h : a ≠ b),
        FoamCat.dualMap (X.saddle h) =
          (FoamCat.dualObj (X.surgery a b)).saddle h ≫
            eqToHom (FoamCat.dual_saddle_target X a b)
  /-- Single-term duality preserves every diagonal pigment coefficient. -/
  dual_single_coeff : ∀ {C : Type} (X : FoamCat P k C) (σ : X.E → Bool)
      (φ : Cx.single X 0 ⟶ Cx.single X 0),
    FoamCat.singleCoefficient (FoamCat.dualObj X) σ (dualSingle φ) =
      FoamCat.singleCoefficient X σ φ

/-- Canonical Section 1 package unifying `Basic`, `Framing`, and `MorseDual`. -/
def coreMovieFramingDualPackage {R : Type} [CommRing R] {P : Pigments R} {k : Type}
    [CommRing k] [Algebra k R] [Invertible (2 : R)] :
    CoreMovieFramingDualPackage R P k where
  shiftEquiv := FoamCat.shiftHomEquiv
  dualSingleMap := dualSingle
  shiftSingle_roundTrip n φ ψ :=
    ⟨FoamCat.unshiftSingle_shiftSingle n φ, FoamCat.shiftSingle_unshiftSingle n ψ⟩
  certificate_shift_iff := crossinglessCertificate_shift_eq_iff
  movieCoefficient_shift_eq := FoamCat.movieCoefficient_shift
  dual_shift_obj := dualObj_shiftObj
  morse_adjoints X := ⟨dualMap_birth X, dualMap_death X, fun h => dualMap_saddle X h⟩
  dual_single_coeff := singleCoefficient_dualSingle

end CoreMovieFramingDual

/-! ### Section 2: Concrete Reidemeister Movies, Time Reversal, Type I Certificates & ETW Audit -/

section ReidemeisterReversalAudit

/-! #### 2.1 Concrete Reidemeister event catalog & `ReversibleClip` groupoid algebra -/

section ReversibleAlgebra

variable {R : Type} [CommRing R] [Invertible (2 : R)]
  {k : Type} [CommRing k] [Algebra k R] {P : Pigments R}

/-- Exact structural involution of `ReversibleClip.reverse`. -/
@[simp] theorem reversibleClip_reverse_reverse {C : Type} {D E : Diagram P k C}
    (m : ReversibleClip D E) : m.reverse.reverse = m := by
  induction m with
  | identity D => rfl
  | event e => simp only [ReversibleClip.reverse, ReidemeisterEvent.reverse_reverse]
  | «then» m n hm hn => simp only [ReversibleClip.reverse, hm, hn]
  | inContext H m hm => simp only [ReversibleClip.reverse, hm]

/-- `ReversibleClip.toMovie` preserves identity, concatenation, and context placement. -/
theorem reversibleClip_toMovie_laws {C C' : Type} (H : DiagramContext P k C C')
    {D E F : Diagram P k C} (m : ReversibleClip D E) (n : ReversibleClip E F) :
    (ReversibleClip.identity D).toMovie = Movie.identity D ∧
      (m.then n).toMovie = m.toMovie.then n.toMovie ∧
      (ReversibleClip.inContext H m).toMovie = Movie.inContext H m.toMovie :=
  ⟨rfl, rfl, rfl⟩

/-- Reversing a `ReversibleClip` exchanges the forward and inverse chain maps of its equivalence
on the nose. -/
theorem reversibleClip_reverse_equiv_maps {C : Type} {D E : Diagram P k C}
    (m : ReversibleClip D E) :
    m.reverse.equiv.hom = m.equiv.inv ∧ m.reverse.equiv.inv = m.equiv.hom := by
  refine ⟨?_, ?_⟩
  · rw [← ReversibleClip.map_eq_hom, ReversibleClip.reverse_map_eq_inv]
  · rw [← ReversibleClip.reverse_map_eq_inv, reversibleClip_reverse_reverse,
      ReversibleClip.map_eq_hom]

/-- Reversing a `ReidemeisterEvent` exchanges the two maps of `timeEquiv` on the nose. -/
theorem reidemeisterEvent_timeEquiv_reverse {C : Type} {D E : Diagram P k C}
    (e : ReidemeisterEvent D E) :
    e.reverse.timeEquiv.hom = e.timeEquiv.inv ∧
      e.reverse.timeEquiv.inv = e.timeEquiv.hom :=
  ⟨rfl, by simp [ReidemeisterEvent.timeEquiv, ReidemeisterEvent.reverse_reverse]⟩

/-- Placing a `ReversibleClip` and its time reversal in any exterior yields both positive-identity
homotopies. -/
theorem reversibleClip_inContext_roundTrips {C C' : Type} (H : DiagramContext P k C C')
    {D E : Diagram P k C} (m : ReversibleClip D E) :
    Cx.Homotopic
        ((ReversibleClip.inContext H (m.then m.reverse)).toMovie.map ReidemeisterEvent.map)
        (𝟙 (H.plug D).complex) ∧
      Cx.Homotopic
        ((ReversibleClip.inContext H (m.reverse.then m)).toMovie.map ReidemeisterEvent.map)
        (𝟙 (H.plug E).complex) := by
  constructor
  · simpa only [ReversibleClip.toMovie, Movie.map, H.map_id] using
      H.map_homotopic m.map_reverse_homotopic
  · simpa only [ReversibleClip.toMovie, Movie.map, H.map_id] using
      H.map_homotopic m.reverse_map_homotopic

/-- Common quantum framing transport preserves both time-reversal round-trip homotopies of every
`ReversibleClip`. -/
theorem reversibleClip_framed_roundTrips {C : Type} {D E : Diagram P k C}
    (m : ReversibleClip D E) (n : ℤ) :
    Cx.Homotopic
        ((FoamCat.shiftCx n).map (m.toMovie.map ReidemeisterEvent.map) ≫
          (FoamCat.shiftCx n).map (m.reverse.toMovie.map ReidemeisterEvent.map))
        (𝟙 ((FoamCat.shiftCx n).obj D.complex)) ∧
      Cx.Homotopic
        ((FoamCat.shiftCx n).map (m.reverse.toMovie.map ReidemeisterEvent.map) ≫
          (FoamCat.shiftCx n).map (m.toMovie.map ReidemeisterEvent.map))
        (𝟙 ((FoamCat.shiftCx n).obj E.complex)) := by
  constructor
  · change Cx.Homotopic
      ((Cx.map (FoamCat.shiftFunctor P k C n)).map (m.toMovie.map ReidemeisterEvent.map) ≫
        (Cx.map (FoamCat.shiftFunctor P k C n)).map
          (m.reverse.toMovie.map ReidemeisterEvent.map))
      (𝟙 ((Cx.map (FoamCat.shiftFunctor P k C n)).obj D.complex))
    simpa only [← (Cx.map (FoamCat.shiftFunctor P k C n)).map_comp,
      ← (Cx.map (FoamCat.shiftFunctor P k C n)).map_id] using
      m.map_reverse_homotopic.map (FoamCat.shiftFunctor P k C n)
  · change Cx.Homotopic
      ((Cx.map (FoamCat.shiftFunctor P k C n)).map
          (m.reverse.toMovie.map ReidemeisterEvent.map) ≫
        (Cx.map (FoamCat.shiftFunctor P k C n)).map (m.toMovie.map ReidemeisterEvent.map))
      (𝟙 ((Cx.map (FoamCat.shiftFunctor P k C n)).obj E.complex))
    simpa only [← (Cx.map (FoamCat.shiftFunctor P k C n)).map_comp,
      ← (Cx.map (FoamCat.shiftFunctor P k C n)).map_id] using
      m.reverse_map_homotopic.map (FoamCat.shiftFunctor P k C n)

/-- Framing-shifted comparison of reversed `ReversibleClip`s follows from comparison of the
original clips. -/
theorem reversibleClip_framed_reverse_comparison {C : Type} {D E : Diagram P k C}
    (m n : ReversibleClip D E) (q : ℤ)
    (h : Cx.Homotopic (m.toMovie.map ReidemeisterEvent.map)
      (n.toMovie.map ReidemeisterEvent.map)) :
    Cx.Homotopic
      ((FoamCat.shiftCx q).map (m.reverse.toMovie.map ReidemeisterEvent.map))
      ((FoamCat.shiftCx q).map (n.reverse.toMovie.map ReidemeisterEvent.map)) :=
  (ReversibleClip.reverse_comparison m n h).map (FoamCat.shiftFunctor P k C q)

/-- Conjugating a `ReversibleClip` loop that is homotopic to identity by any `ReversibleClip`
produces a loop homotopic to identity. -/
theorem reversibleClip_conjugate_homotopic_id {C : Type} {D E : Diagram P k C}
    (g : ReversibleClip D E) (ℓ : ReversibleClip E E)
    (hℓ : Cx.Homotopic (ℓ.toMovie.map ReidemeisterEvent.map) (𝟙 E.complex)) :
    Cx.Homotopic (((g.then ℓ).then g.reverse).toMovie.map ReidemeisterEvent.map)
      (𝟙 D.complex) := by
  have h1 : Cx.Homotopic
      ((g.toMovie.map ReidemeisterEvent.map ≫ ℓ.toMovie.map ReidemeisterEvent.map) ≫
        g.reverse.toMovie.map ReidemeisterEvent.map)
      ((g.toMovie.map ReidemeisterEvent.map ≫ 𝟙 E.complex) ≫
        g.reverse.toMovie.map ReidemeisterEvent.map) :=
    (hℓ.comp_right (g.toMovie.map ReidemeisterEvent.map)).comp_left
      (g.reverse.toMovie.map ReidemeisterEvent.map)
  rw [Category.comp_id] at h1
  exact h1.trans g.map_reverse_homotopic

/-- Concatenating two `ReversibleClip` comparisons preserves chain homotopy in both forward and
time-reversed directions. -/
theorem reversibleClip_then_comparison {C : Type} {D E F : Diagram P k C}
    {m₁ m₂ : ReversibleClip D E} {n₁ n₂ : ReversibleClip E F}
    (hm : Cx.Homotopic (m₁.toMovie.map ReidemeisterEvent.map)
      (m₂.toMovie.map ReidemeisterEvent.map))
    (hn : Cx.Homotopic (n₁.toMovie.map ReidemeisterEvent.map)
      (n₂.toMovie.map ReidemeisterEvent.map)) :
    Cx.Homotopic ((m₁.then n₁).toMovie.map ReidemeisterEvent.map)
        ((m₂.then n₂).toMovie.map ReidemeisterEvent.map) ∧
      Cx.Homotopic ((m₁.then n₁).reverse.toMovie.map ReidemeisterEvent.map)
        ((m₂.then n₂).reverse.toMovie.map ReidemeisterEvent.map) := by
  have hfwd : Cx.Homotopic ((m₁.then n₁).toMovie.map ReidemeisterEvent.map)
      ((m₂.then n₂).toMovie.map ReidemeisterEvent.map) :=
    map_then_homotopic ReidemeisterEvent.map hm hn
  exact ⟨hfwd, ReversibleClip.reverse_comparison (m₁.then n₁) (m₂.then n₂) hfwd⟩

/-- Summary of cube cardinalities and survivor degrees for all local R1 and R2 diagrams. -/
theorem reidemeister_local_cube_summary :
    (Fintype.card (positiveCurl (P := P) (k := k)).complex.X.ι = 2) ∧
    (Fintype.card (negativeCurl (P := P) (k := k)).complex.X.ι = 2) ∧
    (Fintype.card (antiparallelBigon (P := P) (k := k)).complex.X.ι = 4) ∧
    ((positiveCurl (P := P) (k := k)).complex.deg true = 0) ∧
    ((negativeCurl (P := P) (k := k)).complex.deg false = 0) ∧
    ((antiparallelBigon (P := P) (k := k)).complex.deg (false, true) = 0) ∧
    ((parallelBigon (P := P) (k := k)).complex.deg (true, false) = 0) :=
  ⟨(congrArg Prod.fst (cube_sizes (P := P) (k := k))),
   (congrArg Prod.snd (cube_sizes (P := P) (k := k))),
   antiparallel_cube_size,
   rfl, rfl, rfl, rfl⟩

/-- Complete catalog of all six signed braid R3 round-trip homotopies (uniform negative, uniform
positive, and all four mixed-sign triples), in arbitrary exteriors. -/
theorem all_signed_r3_roundTrips_inContext {C : Type}
    (H : DiagramContext P k (Fin 3) C) :
    Cx.Homotopic (H.map ((ReidemeisterEvent.negativeR3LeftRoundTrip (P := P) (k := k)).map
        ReidemeisterEvent.map))
      (H.map ((Movie.identity (ReidemeisterThree.left false)).map ReidemeisterEvent.map)) ∧
    Cx.Homotopic (H.map ((ReidemeisterEvent.negativeR3RightRoundTrip (P := P) (k := k)).map
        ReidemeisterEvent.map))
      (H.map ((Movie.identity (ReidemeisterThree.right false)).map ReidemeisterEvent.map)) ∧
    Cx.Homotopic (H.map ((ReidemeisterEvent.positiveR3LeftRoundTrip (P := P) (k := k)).map
        ReidemeisterEvent.map))
      (H.map ((Movie.identity (ReidemeisterThree.left true)).map ReidemeisterEvent.map)) ∧
    Cx.Homotopic (H.map ((ReidemeisterEvent.positiveR3RightRoundTrip (P := P) (k := k)).map
        ReidemeisterEvent.map))
      (H.map ((Movie.identity (ReidemeisterThree.right true)).map ReidemeisterEvent.map)) ∧
    (∀ p q : Bool,
      Cx.Homotopic (H.map ((ReidemeisterEvent.mixedR3LeftRoundTrip (P := P) (k := k) p q).map
          ReidemeisterEvent.map))
        (H.map ((Movie.identity (mixedR3Left p q)).map ReidemeisterEvent.map)) ∧
      Cx.Homotopic (H.map ((ReidemeisterEvent.mixedR3RightRoundTrip (P := P) (k := k) p q).map
          ReidemeisterEvent.map))
        (H.map ((Movie.identity (mixedR3Right p q)).map ReidemeisterEvent.map))) :=
  ⟨ReidemeisterEvent.negativeR3LeftRoundTrip_inContext H,
   ReidemeisterEvent.negativeR3RightRoundTrip_inContext H,
   ReidemeisterEvent.positiveR3LeftRoundTrip_inContext H,
   ReidemeisterEvent.positiveR3RightRoundTrip_inContext H,
   fun p q => ⟨ReidemeisterEvent.mixedR3LeftRoundTrip_inContext p q H,
     ReidemeisterEvent.mixedR3RightRoundTrip_inContext p q H⟩⟩

end ReversibleAlgebra

/-! #### 2.2 Type I reversible-clip bridge and framed integral certificates -/

section TypeIBridge

variable {R : Type} [CommRing R] [Invertible (2 : R)]
  {k : Type} [CommRing k] [Algebra k R] {P : Pigments R}

/-- Realize every one of the eight `TypeI.Case` clips (`MM1–MM4`) explicitly inside the
`ReversibleClip` fragment. -/
def typeIReversibleClip :
    (c : TypeI.Case) → ReversibleClip (TypeI.endpoint (P := P) (k := k) c) (TypeI.endpoint c)
  | .mm1Positive => .then (.event .r1PositiveInsert) (.event .r1PositiveRemove)
  | .mm1Negative => .then (.event .r1NegativeInsert) (.event .r1NegativeRemove)
  | .mm2Positive => .then (.event .r1PositiveRemove) (.event .r1PositiveInsert)
  | .mm2Negative => .then (.event .r1NegativeRemove) (.event .r1NegativeInsert)
  | .mm3Antiparallel => .then (.event .r2AntiparallelInsert) (.event .r2AntiparallelRemove)
  | .mm3Parallel => .then (.event .r2ParallelInsert) (.event .r2ParallelRemove)
  | .mm4Antiparallel => .then (.event .r2AntiparallelRemove) (.event .r2AntiparallelInsert)
  | .mm4Parallel => .then (.event .r2ParallelRemove) (.event .r2ParallelInsert)

/-- The `ReversibleClip` realization forgets strictly to `TypeI.moving c` in every case. -/
@[simp] theorem typeIReversibleClip_toMovie (c : TypeI.Case) :
    (typeIReversibleClip (P := P) (k := k) c).toMovie = TypeI.moving c := by
  cases c <;> rfl

/-- Every one of the eight Type I clips is strictly its own syntactic time-reversal. -/
@[simp] theorem typeIReversibleClip_reverse (c : TypeI.Case) :
    (typeIReversibleClip (P := P) (k := k) c).reverse = typeIReversibleClip c := by
  cases c <;> rfl

/-- The `ReversibleClip` evaluation of every Type I clip is homotopic to the stationary identity
clip in both forward and reversed directions. -/
theorem typeIReversibleClip_homotopic_id (c : TypeI.Case) :
    Cx.Homotopic ((typeIReversibleClip (P := P) (k := k) c).toMovie.map ReidemeisterEvent.map)
        (𝟙 (TypeI.endpoint c).complex) ∧
      Cx.Homotopic
        ((typeIReversibleClip (P := P) (k := k) c).reverse.toMovie.map ReidemeisterEvent.map)
        (𝟙 (TypeI.endpoint c).complex) := by
  rw [typeIReversibleClip_reverse, typeIReversibleClip_toMovie]
  exact ⟨TypeI.comparison c, TypeI.comparison c⟩

/-- After endpoint cancellation and an arbitrary common quantum framing shift `n`, the moving and
stationary Type I clips agree strictly on the nose. -/
theorem typeI_reduced_comparison_shifted (c : TypeI.Case) (n : ℤ) :
    FoamCat.shiftSingle n
        ((TypeI.reduction (P := P) (k := k) c).bend
          ((TypeI.moving c).map ReidemeisterEvent.map)) =
      FoamCat.shiftSingle n
        ((TypeI.reduction c).bend ((TypeI.stationary c).map ReidemeisterEvent.map)) :=
  congrArg (FoamCat.shiftSingle n) (TypeI.reduced_comparison c)

/-- Both moving and stationary Type I clips evaluate to `+1` at every admissible state and every
common quantum framing offset `n`. -/
theorem typeI_framed_coefficients_both (c : TypeI.Case) (n : ℤ)
    (σ : (TypeI.reducedObject (P := P) (k := k) c).E → Bool)
    (hσ : (TypeI.reducedObject (P := P) (k := k) c).web.Adm σ) :
    FoamCat.singleCoefficient (FoamCat.shiftObj (TypeI.reducedObject c) n) σ
        (FoamCat.shiftSingle n ((TypeI.reduction c).bend
          ((TypeI.moving c).map ReidemeisterEvent.map))) = 1 ∧
      FoamCat.singleCoefficient (FoamCat.shiftObj (TypeI.reducedObject c) n) σ
        (FoamCat.shiftSingle n ((TypeI.reduction c).bend
          ((TypeI.stationary c).map ReidemeisterEvent.map))) = 1 :=
  ⟨TypeI.framed_coefficient c n σ hσ,
   (FoamCat.singleCoefficient_shift (TypeI.reducedObject c) n σ _).trans
     (TypeI.stationary_coefficient c σ hσ)⟩

/-- Shifted integral `SimpleLocalHom` certificate for each Type I case at every quantum offset
`n`. -/
def typeIFramedIntegralSimple [CharZero R] (c : TypeI.Case) (n : ℤ) :
    Cx.SimpleLocalHom (k := ℤ)
      (Cx.single (FoamCat.shiftObj (TypeI.reducedObject (P := P) (k := ℤ) c) n) 0)
      (Cx.single (FoamCat.shiftObj (TypeI.reducedObject (P := P) (k := ℤ) c) n) 0) :=
  FoamCat.shiftSimple n (TypeI.integralSimple (P := P) c)

/-- Under `[CharZero R]`, every Type I case and every quantum shift `n : ℤ` has integral
coordinate `+1` on both the moving and stationary reduced clips. -/
theorem typeI_framed_integral_coefficients [CharZero R] (c : TypeI.Case) (n : ℤ) :
    (typeIFramedIntegralSimple (P := P) c n).coefficient
        (FoamCat.shiftSingle n ((TypeI.reduction c).bend
          ((TypeI.moving c).map ReidemeisterEvent.map))) = 1 ∧
      (typeIFramedIntegralSimple (P := P) c n).coefficient
        (FoamCat.shiftSingle n ((TypeI.reduction c).bend
          ((TypeI.stationary c).map ReidemeisterEvent.map))) = 1 := by
  simp only [typeIFramedIntegralSimple, shiftSimple_coefficient_shiftSingle]
  exact TypeI.integral_coefficients c

/-- All four original integral `CertificateTarget`s (`MM1–MM4`) hold simultaneously over `ℤ`
whenever `CharZero R`. -/
theorem all_typeI_integral_certificates [CharZero R] :
    MM1.CertificateTarget (P := P) (k := ℤ) ∧
    MM2.CertificateTarget (P := P) (k := ℤ) ∧
    MM3.CertificateTarget (P := P) (k := ℤ) ∧
    MM4.CertificateTarget (P := P) (k := ℤ) :=
  ⟨TypeI.mm1_integral_certificate, TypeI.mm2_integral_certificate,
   TypeI.mm3_integral_certificate, TypeI.mm4_integral_certificate⟩

/-- All eight `TypeI.Case` comparisons hold simultaneously in every presented exterior and under
every common quantum framing offset, for both `TypeI.moving` and `typeIReversibleClip`. -/
theorem all_typeI_framed_inContext (c : TypeI.Case) {D : Type}
    (H : DiagramContext P k c.boundary D) (n : ℤ) :
    Cx.Homotopic
      ((FoamCat.shiftCx n).map
        ((Movie.inContext H (typeIReversibleClip c).toMovie).map ReidemeisterEvent.map))
      ((FoamCat.shiftCx n).map
        ((Movie.inContext H (TypeI.stationary c)).map ReidemeisterEvent.map)) := by
  rw [typeIReversibleClip_toMovie]
  exact TypeI.framed_inContext c H n

end TypeIBridge

/-! #### 2.3 ETW normalization sign-ambiguity audit & negated-equivalence calculus -/

section NormalizationAuditCalculus

section GeneralLinearAudit

variable {A : Type*} [Category A] [Preadditive A] {k : Type*} [CommRing k] [Linear k A]

/-- `Cx.smulMap 1` is strictly the identity on chain maps. -/
@[simp] theorem smulMap_one {K L : Cx A} (φ : K ⟶ L) :
    Cx.smulMap (1 : k) φ = φ :=
  Cx.hom_ext (Mat_.hom_ext _ _ fun _ _ => one_smul k _)

/-- `Cx.smulMap` is strictly multiplicative in the scalar. -/
theorem smulMap_smul {K L : Cx A} (a b : k) (φ : K ⟶ L) :
    Cx.smulMap a (Cx.smulMap b φ) = Cx.smulMap (a * b) φ :=
  Cx.hom_ext (Mat_.hom_ext _ _ fun _ _ => smul_smul a b _)

/-- Negating a chain map twice restores the exact original chain map. -/
@[simp] theorem smulMap_neg_one_involutive {K L : Cx A} (φ : K ⟶ L) :
    Cx.smulMap (-1 : k) (Cx.smulMap (-1 : k) φ) = φ := by
  rw [smulMap_smul, neg_mul_neg, one_mul, smulMap_one]

/-- Left composition with a negated chain map pulls `-1` out. -/
theorem smulMap_comp_left {K L N : Cx A} (c : k) (φ : K ⟶ L) (ψ : L ⟶ N) :
    Cx.smulMap c φ ≫ ψ = Cx.smulMap c (φ ≫ ψ) :=
  Cx.hom_ext (Mat_.hom_ext _ _ fun i j => by
    simp only [Cx.comp_f, Mat_.comp_apply, Cx.smulMap, Linear.smul_comp, Finset.smul_sum])

/-- Right composition with a negated chain map pulls `-1` out. -/
theorem smulMap_comp_right {K L N : Cx A} (c : k) (φ : K ⟶ L) (ψ : L ⟶ N) :
    φ ≫ Cx.smulMap c ψ = Cx.smulMap c (φ ≫ ψ) :=
  Cx.hom_ext (Mat_.hom_ext _ _ fun i j => by
    simp only [Cx.comp_f, Mat_.comp_apply, Cx.smulMap, Linear.comp_smul, Finset.smul_sum])

/-- `Cx.negatedHEquiv` is a strict involution on `Cx.HEquiv` (on forward and inverse maps). -/
theorem negatedHEquiv_involutive {K L : Cx A} (e : Cx.HEquiv K L) :
    (Cx.negatedHEquiv (k := k) (Cx.negatedHEquiv (k := k) e)).hom = e.hom ∧
      (Cx.negatedHEquiv (k := k) (Cx.negatedHEquiv (k := k) e)).inv = e.inv :=
  ⟨smulMap_neg_one_involutive e.hom, smulMap_neg_one_involutive e.inv⟩

/-- `Cx.negatedHEquiv` commutes with `Cx.HEquiv.symm` on forward and inverse maps. -/
theorem negatedHEquiv_symm {K L : Cx A} (e : Cx.HEquiv K L) :
    (Cx.negatedHEquiv (k := k) e).symm.hom = (Cx.negatedHEquiv (k := k) e.symm).hom ∧
      (Cx.negatedHEquiv (k := k) e).symm.inv = (Cx.negatedHEquiv (k := k) e.symm).inv :=
  ⟨rfl, rfl⟩

/-- Composing two negated equivalences cancels both signs back to the original composite maps. -/
theorem negatedHEquiv_trans_negated {K L N : Cx A} (e : Cx.HEquiv K L) (f : Cx.HEquiv L N) :
    ((Cx.negatedHEquiv (k := k) e).trans (Cx.negatedHEquiv (k := k) f)).hom =
        (e.trans f).hom ∧
      ((Cx.negatedHEquiv (k := k) e).trans (Cx.negatedHEquiv (k := k) f)).inv =
        (e.trans f).inv :=
  ⟨Cx.negatedMap_comp (k := k) e.hom f.hom, Cx.negatedMap_comp (k := k) f.inv e.inv⟩

/-- Negating only the first factor of a composite equivalence negates the composite maps. -/
theorem negatedHEquiv_trans_left {K L N : Cx A} (e : Cx.HEquiv K L) (f : Cx.HEquiv L N) :
    ((Cx.negatedHEquiv (k := k) e).trans f).hom = (Cx.negatedHEquiv (k := k) (e.trans f)).hom ∧
      ((Cx.negatedHEquiv (k := k) e).trans f).inv =
        (Cx.negatedHEquiv (k := k) (e.trans f)).inv :=
  ⟨smulMap_comp_left (-1 : k) e.hom f.hom, smulMap_comp_right (-1 : k) f.inv e.inv⟩

/-- Negating only the second factor of a composite equivalence negates the composite maps. -/
theorem negatedHEquiv_trans_right {K L N : Cx A} (e : Cx.HEquiv K L) (f : Cx.HEquiv L N) :
    (e.trans (Cx.negatedHEquiv (k := k) f)).hom = (Cx.negatedHEquiv (k := k) (e.trans f)).hom ∧
      (e.trans (Cx.negatedHEquiv (k := k) f)).inv =
        (Cx.negatedHEquiv (k := k) (e.trans f)).inv :=
  ⟨smulMap_comp_right (-1 : k) e.hom f.hom, smulMap_comp_left (-1 : k) f.inv e.inv⟩

end GeneralLinearAudit

section FoamAudit

variable {R : Type} [CommRing R] [Invertible (2 : R)]
  {k : Type} [CommRing k] [Algebra k R] {P : Pigments R}

/-- In any nontrivial commutative ring with invertible `2`, `-1 ≠ 1`. -/
theorem neg_one_ne_one_of_invertible_two [Nontrivial R] : (-1 : R) ≠ (1 : R) := by
  intro h
  have h2 : (2 : R) = 0 := by
    calc
      (2 : R) = 1 + 1 := one_add_one_eq_two.symm
      _ = 1 + (-1) := by rw [h]
      _ = 0 := add_neg_cancel 1
  have h1 : (1 : R) = 0 := by
    calc
      (1 : R) = ⅟(2 : R) * 2 := (invOf_mul_self (2 : R)).symm
      _ = ⅟(2 : R) * 0 := congrArg (⅟(2 : R) * ·) h2
      _ = 0 := mul_zero _
  exact one_ne_zero h1

/-- Negating a chain map negates every `movieCoefficient`. -/
@[simp] theorem movieCoefficient_negated {C : Type} {K L : Cx (FoamCat P k C)}
    (i : K.X.ι) (j : L.X.ι) (σ : (K.X.X i).E → Bool) (τ : (L.X.X j).E → Bool)
    (φ : K ⟶ L) :
    FoamCat.movieCoefficient i j σ τ (Cx.smulMap (-1 : k) φ) =
      -FoamCat.movieCoefficient i j σ τ φ := by
  rw [FoamCat.movieCoefficient_smul, map_neg, map_one, neg_one_mul]

/-- Negating a single-term chain map negates every `singleCoefficient`. -/
@[simp] theorem singleCoefficient_negated {C : Type} (X : FoamCat P k C) (σ : X.E → Bool)
    (φ : Cx.single X 0 ⟶ Cx.single X 0) :
    FoamCat.singleCoefficient X σ (Cx.smulMap (-1 : k) φ) =
      -FoamCat.singleCoefficient X σ φ := by
  change (FoamCat.movieCoefficient () () σ σ (Cx.smulMap (-1 : k) φ)) = _
  exact movieCoefficient_negated () () σ σ φ

/-- Any chain map with a `+1` matrix coefficient is strictly distinct from its `-1`-negation
whenever `R` is nontrivial (generalizing `Cx.negated_integer_map_ne` to all foam complexes). -/
theorem smulMap_neg_one_ne_of_coeff_one [Nontrivial R] {C : Type} {K L : Cx (FoamCat P k C)}
    (φ : K ⟶ L) (i : K.X.ι) (j : L.X.ι)
    (σ : (K.X.X i).E → Bool) (τ : (L.X.X j).E → Bool)
    (h : FoamCat.movieCoefficient i j σ τ φ = 1) :
    Cx.smulMap (-1 : k) φ ≠ φ := by
  intro heq
  have hc := congrArg (FoamCat.movieCoefficient i j σ τ) heq
  rw [movieCoefficient_negated, h] at hc
  exact neg_one_ne_one_of_invertible_two (R := R) hc

/-- Moreover, if `(i, j)` satisfies the terminal/initial differential conditions, a chain map
with coefficient `+1` is not even chain homotopic to its `-1`-negation! -/
theorem not_homotopic_negated_of_coeff_one [Nontrivial R] {C : Type} {K L : Cx (FoamCat P k C)}
    (φ : K ⟶ L) (i : K.X.ι) (j : L.X.ι)
    (σ : (K.X.X i).E → Bool) (τ : (L.X.X j).E → Bool)
    (hK : ∀ t, K.d i t = 0) (hL : ∀ t, L.d t j = 0)
    (h : FoamCat.movieCoefficient i j σ τ φ = 1) :
    ¬ Cx.Homotopic (Cx.smulMap (-1 : k) φ) φ := by
  intro hhom
  have hc := FoamCat.movieCoefficient_homotopic hhom i j σ τ hK hL
  rw [movieCoefficient_negated, h] at hc
  exact neg_one_ne_one_of_invertible_two (R := R) hc

/-- Simultaneous negation of every `ReidemeisterEvent` preserves its exact inverse homotopies
(both `hom_inv` and `inv_hom`), demonstrating formally that round-trip checks alone cannot fix
ETW signs. -/
theorem reidemeisterEvent_negated_roundTrips {C : Type} {D E : Diagram P k C}
    (e : ReidemeisterEvent D E) :
    Cx.Homotopic ((Cx.negatedHEquiv (k := k) e.timeEquiv).hom ≫
        (Cx.negatedHEquiv (k := k) e.timeEquiv).inv) (𝟙 D.complex) ∧
      Cx.Homotopic ((Cx.negatedHEquiv (k := k) e.timeEquiv).inv ≫
        (Cx.negatedHEquiv (k := k) e.timeEquiv).hom) (𝟙 E.complex) :=
  ⟨(Cx.negatedHEquiv (k := k) e.timeEquiv).hom_inv,
   (Cx.negatedHEquiv (k := k) e.timeEquiv).inv_hom⟩

/-- Simultaneous negation of any `ReversibleClip.equiv` preserves both time-reversal homotopies. -/
theorem reversibleClip_negated_roundTrips {C : Type} {D E : Diagram P k C}
    (m : ReversibleClip D E) :
    Cx.Homotopic ((Cx.negatedHEquiv (k := k) m.equiv).hom ≫
        (Cx.negatedHEquiv (k := k) m.equiv).inv) (𝟙 D.complex) ∧
      Cx.Homotopic ((Cx.negatedHEquiv (k := k) m.equiv).inv ≫
        (Cx.negatedHEquiv (k := k) m.equiv).hom) (𝟙 E.complex) :=
  ⟨(Cx.negatedHEquiv (k := k) m.equiv).hom_inv,
   (Cx.negatedHEquiv (k := k) m.equiv).inv_hom⟩

/-- In contrast to round-trip cancellations, the reduced chain map of every one of the eight
`TypeI.Case` clips is strictly separated from its `-1`-negation (both strictly and up to chain
homotopy) over every nontrivial ring with invertible `2`. -/
theorem typeI_reduced_not_homotopic_negated [Nontrivial R] (c : TypeI.Case) :
    let φ := (TypeI.reduction (P := P) (k := k) c).bend
      ((TypeI.moving c).map ReidemeisterEvent.map)
    Cx.smulMap (-1 : k) φ ≠ φ ∧ ¬ Cx.Homotopic (Cx.smulMap (-1 : k) φ) φ := by
  intro φ
  have h1 : FoamCat.movieCoefficient () () (fun _ => false) (fun _ => false) φ = 1 :=
    TypeI.moving_coefficient c (fun _ => false) (fun _ _ => rfl)
  exact ⟨smulMap_neg_one_ne_of_coeff_one φ () () _ _ h1,
    not_homotopic_negated_of_coeff_one φ () () _ _ (fun _ => rfl) (fun _ => rfl) h1⟩

/-- The ETW blue R2 epsilon scalar is `+1` while the integer negation benchmark strictly
separates `-1` from `+1`. -/
theorem etw_normalization_audit_benchmarks :
    ((-1 : ℤ) ^ (min 1 1 * (1 - 1) : ℕ) = 1) ∧
    (Cx.smulMap (-1 : ℤ) (Cx.singleMap (𝟙 (ModuleCat.of ℤ ℤ)) 0) ≠
      Cx.singleMap (𝟙 (ModuleCat.of ℤ ℤ)) 0) :=
  ⟨Cx.etw_blue_r2_epsilon, Cx.negated_integer_map_ne⟩

end FoamAudit

end NormalizationAuditCalculus

/-! #### 2.4 Section 2 bundled package -/

/-- Bundled Section 2 package unifying `Reidemeister`, `Reversal`, `TypeICertificates`, and
`NormalizationAudit`: all local Reidemeister events, `ReversibleClip` involution and framed
context round trips, the eight self-reverse Type I clips with framed `+1` coefficients, and the
ETW sign-ambiguity vs. coefficient-separation audit. -/
structure ReidemeisterReversalAuditPackage (R : Type) [CommRing R] (P : Pigments R) (k : Type)
    [CommRing k] [Algebra k R] [Invertible (2 : R)] : Type 1 where
  /-- Explicit `ReversibleClip` realization of each of the eight `TypeI.Case` clips. -/
  typeIClip : ∀ c : TypeI.Case,
    ReversibleClip (TypeI.endpoint (P := P) (k := k) c) (TypeI.endpoint c)
  /-- Exact involution of `ReversibleClip.reverse`. -/
  reverse_involutive : ∀ {C : Type} {D E : Diagram P k C}
      (m : ReversibleClip (P := P) (k := k) D E),
    m.reverse.reverse = m
  /-- Framed and placed time-reversal round trips for every `ReversibleClip`. -/
  clip_roundTrips : ∀ {C C' : Type} (H : DiagramContext P k C C')
      {D E : Diagram P k C} (m : ReversibleClip D E) (n : ℤ),
    Cx.Homotopic
        ((ReversibleClip.inContext H (m.then m.reverse)).toMovie.map ReidemeisterEvent.map)
        (𝟙 (H.plug D).complex) ∧
      Cx.Homotopic
        ((FoamCat.shiftCx n).map (m.toMovie.map ReidemeisterEvent.map) ≫
          (FoamCat.shiftCx n).map (m.reverse.toMovie.map ReidemeisterEvent.map))
        (𝟙 ((FoamCat.shiftCx n).obj D.complex))
  /-- All six signed braid R3 round trips in arbitrary exteriors. -/
  r3_inContext : ∀ {C : Type} (H : DiagramContext P k (Fin 3) C),
    Cx.Homotopic (H.map ((ReidemeisterEvent.negativeR3LeftRoundTrip (P := P) (k := k)).map
        ReidemeisterEvent.map))
      (H.map ((Movie.identity (ReidemeisterThree.left false)).map ReidemeisterEvent.map)) ∧
    Cx.Homotopic (H.map ((ReidemeisterEvent.positiveR3LeftRoundTrip (P := P) (k := k)).map
        ReidemeisterEvent.map))
      (H.map ((Movie.identity (ReidemeisterThree.left true)).map ReidemeisterEvent.map)) ∧
    ∀ p q : Bool,
      Cx.Homotopic (H.map ((ReidemeisterEvent.mixedR3LeftRoundTrip (P := P) (k := k) p q).map
          ReidemeisterEvent.map))
        (H.map ((Movie.identity (mixedR3Left p q)).map ReidemeisterEvent.map))
  /-- All eight Type I clips realized as self-reverse `ReversibleClip`s with framed `+1`
  coefficients at every admissible state. -/
  typeI_catalog : ∀ (c : TypeI.Case) (n : ℤ),
    (typeIReversibleClip (P := P) (k := k) c).toMovie = TypeI.moving c ∧
    (typeIReversibleClip (P := P) (k := k) c).reverse = typeIReversibleClip c ∧
    ∀ (σ : (TypeI.reducedObject (P := P) (k := k) c).E → Bool),
      (TypeI.reducedObject (P := P) (k := k) c).web.Adm σ →
      FoamCat.singleCoefficient (FoamCat.shiftObj (TypeI.reducedObject c) n) σ
        (FoamCat.shiftSingle n ((TypeI.reduction c).bend
          ((TypeI.moving c).map ReidemeisterEvent.map))) = 1
  /-- Simultaneous negation preserves every `ReversibleClip` round trip. -/
  negated_ambiguity : ∀ {C : Type} {D E : Diagram P k C}
      (m : ReversibleClip (P := P) (k := k) D E),
    Cx.Homotopic ((Cx.negatedHEquiv (k := k) m.equiv).hom ≫
        (Cx.negatedHEquiv (k := k) m.equiv).inv) (𝟙 D.complex) ∧
      Cx.Homotopic ((Cx.negatedHEquiv (k := k) m.equiv).inv ≫
        (Cx.negatedHEquiv (k := k) m.equiv).hom) (𝟙 E.complex)
  /-- ETW scalar and integer sign-separation benchmarks. -/
  etw_benchmarks :
    ((-1 : ℤ) ^ (min 1 1 * (1 - 1) : ℕ) = 1) ∧
    (Cx.smulMap (-1 : ℤ) (Cx.singleMap (𝟙 (ModuleCat.of ℤ ℤ)) 0) ≠
      Cx.singleMap (𝟙 (ModuleCat.of ℤ ℤ)) 0)

/-- Canonical Section 2 package unifying `Reidemeister`, `Reversal`, `TypeICertificates`, and
`NormalizationAudit`. -/
def reidemeisterReversalAuditPackage {R : Type} [CommRing R] {P : Pigments R} {k : Type}
    [CommRing k] [Algebra k R] [Invertible (2 : R)] :
    ReidemeisterReversalAuditPackage R P k where
  typeIClip := typeIReversibleClip
  reverse_involutive := reversibleClip_reverse_reverse
  clip_roundTrips {_ _} H {_ _} m n :=
    ⟨(reversibleClip_inContext_roundTrips H m).1, (reversibleClip_framed_roundTrips m n).1⟩
  r3_inContext H :=
    ⟨(all_signed_r3_roundTrips_inContext H).1,
     (all_signed_r3_roundTrips_inContext H).2.2.1,
     fun p q => ((all_signed_r3_roundTrips_inContext H).2.2.2.2 p q).1⟩
  typeI_catalog c n :=
    ⟨typeIReversibleClip_toMovie c, typeIReversibleClip_reverse c,
     fun σ hσ => TypeI.framed_coefficient c n σ hσ⟩
  negated_ambiguity := reversibleClip_negated_roundTrips
  etw_benchmarks := ⟨Cx.etw_blue_r2_epsilon, Cx.negated_integer_map_ne⟩

end ReidemeisterReversalAudit

/-! ### Section 3: Crossing Beside a Flat Web & Finite Boundary Strand Cutting -/

section CrossingBesideCutStrands

/-! #### 3.1 `FoamCat.Beside` calculus, shift/duality/surgery laws & `CubeRecut` transport -/

section BesideCalculus

variable {R : Type} [CommRing R] {P : Pigments R} {k : Type} {C C₁ C₂ : Type}

/-- Left and right surgeries on a disjoint union of webs strictly commute. -/
theorem web_tensor_surgery_comm {E₁ E₂ : Type} [DecidableEq E₁] [DecidableEq E₂]
    (W : Web C₁ E₁) (V : Web C₂ E₂) (a b : E₁) (c d : E₂) :
    ((W.tensor V).surgery (.inl a) (.inl b)).surgery (.inr c) (.inr d) =
      ((W.tensor V).surgery (.inr c) (.inr d)).surgery (.inl a) (.inl b) := by
  rw [Web.tensor_surgery_left, Web.tensor_surgery_right, Web.tensor_surgery_right,
    Web.tensor_surgery_left]

/-- Relabelling arcs commutes with double surgery in either order. -/
theorem web_surgery_relabel_two {E E' : Type} [DecidableEq E] [DecidableEq E']
    (W : Web C E) (e : E ≃ E') (a b c d : E) :
    ((W.surgery a b).surgery c d).relabel e =
      ((W.relabel e).surgery (e a) (e b)).surgery (e c) (e d) := by
  rw [Web.surgery_relabel, Web.surgery_relabel]

/-- Quantum framing shifts act additively on `FoamCat.Beside` decompositions. -/
def besideShift {X : FoamCat P k C} {Y : FoamCat P k C₁} {Z : FoamCat P k C₂}
    {f : C ≃ C₁ ⊕ C₂} (h : FoamCat.Beside X Y Z f) (n m : ℤ) :
    FoamCat.Beside (FoamCat.shiftObj X (n + m)) (FoamCat.shiftObj Y n) (FoamCat.shiftObj Z m) f
    where
  arcs := h.arcs
  web := h.web
  shift := by
    change X.shift + (n + m) = Y.shift + n + (Z.shift + m)
    rw [h.shift]
    ring

/-- Foam duality preserves `FoamCat.Beside` decompositions without altering the arc bijection. -/
def besideDual {X : FoamCat P k C} {Y : FoamCat P k C₁} {Z : FoamCat P k C₂}
    {f : C ≃ C₁ ⊕ C₂} (h : FoamCat.Beside X Y Z f) :
    FoamCat.Beside (FoamCat.dualObj X) (FoamCat.dualObj Y) (FoamCat.dualObj Z) f where
  arcs := h.arcs
  web := h.web
  shift := by
    change -X.shift = -Y.shift + -Z.shift
    rw [h.shift, neg_add]

/-- Performing independent left and right surgeries on a `Beside` decomposition yields the same
resulting side-by-side web data regardless of order. -/
theorem beside_surgeryLeft_surgeryRight_web {X : FoamCat P k C} {Y : FoamCat P k C₁}
    {Z : FoamCat P k C₂} {f : C ≃ C₁ ⊕ C₂} (h : FoamCat.Beside X Y Z f)
    {a b c d : X.E} {a' b' : Y.E} {c' d' : Z.E}
    (ha : h.arcs a = .inl a') (hb : h.arcs b = .inl b')
    (hc : h.arcs c = .inr c') (hd : h.arcs d = .inr d') :
    ((X.surgery a b).surgery c d).web = ((X.surgery c d).surgery a b).web := by
  have hab_cd : a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d := by
    refine ⟨fun he => ?_, fun he => ?_, fun he => ?_, fun he => ?_⟩
    · exact Sum.inl_ne_inr (ha.symm.trans ((congrArg h.arcs he).trans hc))
    · exact Sum.inl_ne_inr (ha.symm.trans ((congrArg h.arcs he).trans hd))
    · exact Sum.inl_ne_inr (hb.symm.trans ((congrArg h.arcs he).trans hc))
    · exact Sum.inl_ne_inr (hb.symm.trans ((congrArg h.arcs he).trans hd))
  refine Web.ext (Equiv.ext fun x => ?_) rfl
  change swap c d (swap a b (X.web.next x)) = swap a b (swap c d (X.web.next x))
  by_cases h1 : X.web.next x = a
  · rw [h1, Equiv.swap_apply_left,
      Equiv.swap_apply_of_ne_of_ne hab_cd.2.2.1 hab_cd.2.2.2,
      Equiv.swap_apply_of_ne_of_ne hab_cd.1 hab_cd.2.1, Equiv.swap_apply_left]
  · by_cases h2 : X.web.next x = b
    · rw [h2, Equiv.swap_apply_right,
        Equiv.swap_apply_of_ne_of_ne hab_cd.1 hab_cd.2.1,
        Equiv.swap_apply_of_ne_of_ne hab_cd.2.2.1 hab_cd.2.2.2, Equiv.swap_apply_right]
    · by_cases h3 : X.web.next x = c
      · rw [h3, Equiv.swap_apply_of_ne_of_ne hab_cd.1.symm hab_cd.2.2.1.symm, Equiv.swap_apply_left,
          Equiv.swap_apply_of_ne_of_ne hab_cd.2.1.symm hab_cd.2.2.2.symm]
      · by_cases h4 : X.web.next x = d
        · rw [h4, Equiv.swap_apply_of_ne_of_ne hab_cd.2.1.symm hab_cd.2.2.2.symm,
            Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hab_cd.1.symm hab_cd.2.2.1.symm]
        · rw [Equiv.swap_apply_of_ne_of_ne h1 h2, Equiv.swap_apply_of_ne_of_ne h3 h4,
            Equiv.swap_apply_of_ne_of_ne h1 h2]

variable [CommRing k] [Algebra k R] [Invertible (2 : R)]

/-- The finite recut attached to a `FoamCat.Beside` decomposition is a bijection of states. -/
theorem beside_recut_isStateBijection {X : FoamCat P k C} {Y : FoamCat P k C₁}
    {Z : FoamCat P k C₂} {f : C ≃ C₁ ⊕ C₂} (h : FoamCat.Beside X Y Z f) :
    FoamCat.IsStateBijection h.recut.iso :=
  h.recut.isStateBijection

/-- Both directions of a `Beside` recut map admissible states to admissible states. -/
theorem beside_recut_mapsStates {X : FoamCat P k C} {Y : FoamCat P k C₁}
    {Z : FoamCat P k C₂} {f : C ≃ C₁ ⊕ C₂} (h : FoamCat.Beside X Y Z f) :
    FoamCat.MapsStates h.recut.iso.hom ∧ FoamCat.MapsStates h.recut.iso.inv :=
  ⟨h.recut.isStateBijection.hom, h.recut.isStateBijection.inv⟩

/-- Every `FoamCat.Beside` recut is a pullback matrix along the inverse arc relabelling
`h.arcs.symm`, linking `CrossingBeside` directly to `CutStrand.IsPullback`. -/
theorem beside_recut_isPullback {X : FoamCat P k C} {Y : FoamCat P k C₁}
    {Z : FoamCat P k C₂} {f : C ≃ C₁ ⊕ C₂} (h : FoamCat.Beside X Y Z f) :
    FoamCat.IsPullback h.recut.iso.hom h.arcs.symm := by
  intro σ τ
  rw [h.recut_val]
  refine Web.chi_congr (and_congr_right fun _ => ?_)
  constructor
  · rintro rfl
    exact funext fun x => congrArg τ (h.arcs.apply_symm_apply x).symm
  · rintro rfl
    exact funext fun x => congrArg σ (h.arcs.symm_apply_apply x)

/-- Inverse saddle-commutation square for a left saddle in a `Beside` decomposition. -/
theorem beside_saddle_left_inv {X : FoamCat P k C} {Y : FoamCat P k C₁}
    {Z : FoamCat P k C₂} {f : C ≃ C₁ ⊕ C₂} (h : FoamCat.Beside X Y Z f)
    {a b : X.E} {c d : Y.E} (ha : h.arcs a = .inl c) (hb : h.arcs b = .inl d)
    (hab : a ≠ b) (hcd : c ≠ d) :
    h.recut.iso.inv ≫ X.saddle hab =
      (FoamCat.reindex f.toEmbedding).map (FoamCat.tensor.map (Y.saddle hcd) (𝟙 Z)) ≫
        (h.surgeryLeft ha hb).recut.iso.inv := by
  have hs := h.saddle_left ha hb hab hcd
  calc
    h.recut.iso.inv ≫ X.saddle hab
        = h.recut.iso.inv ≫ (X.saddle hab ≫ (h.surgeryLeft ha hb).recut.iso.hom) ≫
            (h.surgeryLeft ha hb).recut.iso.inv := by
          simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
    _ = h.recut.iso.inv ≫
          (h.recut.iso.hom ≫
            (FoamCat.reindex f.toEmbedding).map (FoamCat.tensor.map (Y.saddle hcd) (𝟙 Z))) ≫
          (h.surgeryLeft ha hb).recut.iso.inv := by rw [hs]
    _ = (FoamCat.reindex f.toEmbedding).map (FoamCat.tensor.map (Y.saddle hcd) (𝟙 Z)) ≫
          (h.surgeryLeft ha hb).recut.iso.inv := by
          simp only [Iso.inv_hom_id_assoc, Category.assoc]

/-- Inverse saddle-commutation square for a right saddle in a `Beside` decomposition. -/
theorem beside_saddle_right_inv {X : FoamCat P k C} {Y : FoamCat P k C₁}
    {Z : FoamCat P k C₂} {f : C ≃ C₁ ⊕ C₂} (h : FoamCat.Beside X Y Z f)
    {a b : X.E} {c d : Z.E} (ha : h.arcs a = .inr c) (hb : h.arcs b = .inr d)
    (hab : a ≠ b) (hcd : c ≠ d) :
    h.recut.iso.inv ≫ X.saddle hab =
      (FoamCat.reindex f.toEmbedding).map (FoamCat.tensor.map (𝟙 Y) (Z.saddle hcd)) ≫
        (h.surgeryRight ha hb).recut.iso.inv := by
  have hs := h.saddle_right ha hb hab hcd
  calc
    h.recut.iso.inv ≫ X.saddle hab
        = h.recut.iso.inv ≫ (X.saddle hab ≫ (h.surgeryRight ha hb).recut.iso.hom) ≫
            (h.surgeryRight ha hb).recut.iso.inv := by
          simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
    _ = h.recut.iso.inv ≫
          (h.recut.iso.hom ≫
            (FoamCat.reindex f.toEmbedding).map (FoamCat.tensor.map (𝟙 Y) (Z.saddle hcd))) ≫
          (h.surgeryRight ha hb).recut.iso.inv := by rw [hs]
    _ = (FoamCat.reindex f.toEmbedding).map (FoamCat.tensor.map (𝟙 Y) (Z.saddle hcd)) ≫
          (h.surgeryRight ha hb).recut.iso.inv := by
          simp only [Iso.inv_hom_id_assoc, Category.assoc]

/-- The crossing-beside-flat-web `CubeRecut` on the left matches states at every resolution `i`. -/
theorem beside_crossingLeft_matches {X : FoamCat P k C} {Y : FoamCat P k C₁}
    {Z : FoamCat P k C₂} {f : C ≃ C₁ ⊕ C₂} (h : FoamCat.Beside X Y Z f)
    {a b : X.E} {c d : Y.E} (ha : h.arcs a = .inl c) (hb : h.arcs b = .inl d)
    (hab : a ≠ b) (hcd : c ≠ d) (n : ℤ) (i : Bool) :
    Matches (h.crossingLeft ha hb hab hcd n).iso i (i, ()) :=
  Matches.recut (h.crossingLeft ha hb hab hcd n) i

/-- The crossing-beside-flat-web `CubeRecut` on the right matches states at every resolution
`i`. -/
theorem beside_crossingRight_matches {X : FoamCat P k C} {Y : FoamCat P k C₁}
    {Z : FoamCat P k C₂} {f : C ≃ C₁ ⊕ C₂} (h : FoamCat.Beside X Y Z f)
    {a b : X.E} {c d : Z.E} (ha : h.arcs a = .inr c) (hb : h.arcs b = .inr d)
    (hab : a ≠ b) (hcd : c ≠ d) (n : ℤ) (i : Bool) :
    Matches (h.crossingRight ha hb hab hcd n).iso i ((), i) :=
  Matches.recut (h.crossingRight ha hb hab hcd n) i

/-- Common quantum framing shifts transport `Beside.crossingLeft` while keeping `Matches` at
every resolution. -/
theorem beside_crossingLeft_offset_matches {X : FoamCat P k C} {Y : FoamCat P k C₁}
    {Z : FoamCat P k C₂} {f : C ≃ C₁ ⊕ C₂} (h : FoamCat.Beside X Y Z f)
    {a b : X.E} {c d : Y.E} (ha : h.arcs a = .inl c) (hb : h.arcs b = .inl d)
    (hab : a ≠ b) (hcd : c ≠ d) (n q : ℤ) (i : Bool) :
    Matches ((h.crossingLeft ha hb hab hcd n).offset q).iso i (i, ()) :=
  Matches.recut ((h.crossingLeft ha hb hab hcd n).offset q) i

/-- Common quantum framing shifts transport `Beside.crossingRight` while keeping `Matches` at
every resolution. -/
theorem beside_crossingRight_offset_matches {X : FoamCat P k C} {Y : FoamCat P k C₁}
    {Z : FoamCat P k C₂} {f : C ≃ C₁ ⊕ C₂} (h : FoamCat.Beside X Y Z f)
    {a b : X.E} {c d : Z.E} (ha : h.arcs a = .inr c) (hb : h.arcs b = .inr d)
    (hab : a ≠ b) (hcd : c ≠ d) (n q : ℤ) (i : Bool) :
    Matches ((h.crossingRight ha hb hab hcd n).offset q).iso i ((), i) :=
  Matches.recut ((h.crossingRight ha hb hab hcd n).offset q) i

end BesideCalculus

/-! #### 3.2 Single-strand boundary cutting & `IsPullback` closure algebra -/

section CutStrandCalculus

variable {R : Type} [CommRing R] {P : Pigments R} {k : Type} [CommRing k]
  [Algebra k R] [Invertible (2 : R)] {C C' : Type}

/-- The identity foam morphism is a pullback along `id`. -/
theorem isPullback_id (X : FoamCat P k C) :
    FoamCat.IsPullback (𝟙 X) id := by
  intro σ τ
  change X.web.proj σ τ = Web.chi (X.web.Adm σ ∧ τ = σ)
  rw [Web.proj, Matrix.diagonal_apply]
  by_cases h : σ = τ
  · subst h
    rw [ite_eq_left rfl]
    exact Web.chi_congr (and_iff_left rfl).symm
  · rw [ite_eq_right h, Web.chi_neg fun h' => h h'.2.symm]

/-- `FoamCat.IsPullback` is preserved by every common quantum framing shift `shiftMap n`. -/
theorem isPullback_shift {X Y : FoamCat P k C} {t : X ⟶ Y} {m : Y.E → X.E}
    (ht : FoamCat.IsPullback t m) (n : ℤ) :
    FoamCat.IsPullback (FoamCat.shiftMap n t) m :=
  ht

/-- `FoamCat.IsPullback` is preserved by incoming-end regluing. -/
theorem isPullback_reglue {X Y : FoamCat P k C} {t : X ⟶ Y} {m : Y.E → X.E}
    (ht : FoamCat.IsPullback t m) (θ : Perm C) :
    FoamCat.IsPullback ((FoamCat.reglue θ).map t) m := by
  intro σ τ
  change t.val σ τ = Web.chi ((X.web.reglue θ).Adm σ ∧ τ = σ ∘ m)
  rw [ht, Web.reglue_adm]

/-- `FoamCat.IsPullback` is preserved by closing selected boundary cuts (`reindex`). -/
theorem isPullback_reindex {X Y : FoamCat P k C} {t : X ⟶ Y} {m : Y.E → X.E}
    (ht : FoamCat.IsPullback t m) (ι : C' ↪ C) :
    FoamCat.IsPullback ((FoamCat.reindex ι).map t) m := by
  intro σ τ
  change ((X.web.reindex ι).proj ⬝ t.val) σ τ =
    Web.chi ((X.web.reindex ι).Adm σ ∧ τ = σ ∘ m)
  rw [Web.proj, Matrix.diagonal_mul, ht]
  by_cases h : (X.web.reindex ι).Adm σ
  · rw [Web.chi_pos h, one_mul]
    exact Web.chi_congr (and_congr_left fun _ => iff_of_true ((Web.reindex_adm ι).mp h).1 h)
  · rw [Web.chi_neg h, zero_mul, Web.chi_neg fun h' => h h'.1]

/-- `FoamCat.IsPullback` is preserved by disjoint union (`FoamCat.tensor.map`), pulling back along
`Sum.map m n`. -/
theorem isPullback_tensor {X Y : FoamCat P k C} {X' Y' : FoamCat P k C'}
    {t : X ⟶ Y} {s : X' ⟶ Y'} {m : Y.E → X.E} {n : Y'.E → X'.E}
    (ht : FoamCat.IsPullback t m) (hs : FoamCat.IsPullback s n) :
    FoamCat.IsPullback (FoamCat.tensor.map t s) (Sum.map m n) := by
  intro σ τ
  change t.val (σ ∘ Sum.inl) (τ ∘ Sum.inl) * s.val (σ ∘ Sum.inr) (τ ∘ Sum.inr) =
    Web.chi ((X.web.tensor X'.web).Adm σ ∧ τ = σ ∘ Sum.map m n)
  rw [ht, hs, Web.chi_mul_chi]
  refine Web.chi_congr ⟨fun ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ => ?_, fun ⟨hA, hE⟩ => ?_⟩
  · refine ⟨Web.tensor_adm.mpr ⟨h1, h3⟩, funext fun x => ?_⟩
    rcases x with x | x
    · exact congrFun h2 x
    · exact congrFun h4 x
  · have hA' := Web.tensor_adm.mp hA
    refine ⟨⟨hA'.1, funext fun x => ?_⟩, ⟨hA'.2, funext fun x => ?_⟩⟩
    · exact congrFun hE (.inl x)
    · exact congrFun hE (.inr x)

/-- Cross-leaf bridge (`CutStrand` → `StateMap`): every pullback morphism sends each admissible
state `σ` to the unique pulled-back state `σ ∘ m` with matrix entry `+1`. -/
theorem isPullback_mapsStates {X Y : FoamCat P k C} {t : X ⟶ Y} {m : Y.E → X.E}
    (ht : FoamCat.IsPullback t m) : FoamCat.MapsStates t := by
  intro σ hσ
  refine ⟨σ ∘ m, fun υ => ?_⟩
  rw [ht σ υ]
  exact Web.chi_congr (and_iff_right hσ)

/-- Evaluating a pullback matrix on an admissible state and its pullback gives `+1`. -/
theorem isPullback_val_adm {X Y : FoamCat P k C} {t : X ⟶ Y} {m : Y.E → X.E}
    (ht : FoamCat.IsPullback t m) {σ : X.E → Bool} (hσ : X.web.Adm σ) :
    t.val σ (σ ∘ m) = 1 := by
  rw [ht, Web.chi_pos ⟨hσ, rfl⟩]

/-- Evaluating a pullback matrix at any off-graph colouring gives `0`. -/
theorem isPullback_val_of_ne {X Y : FoamCat P k C} {t : X ⟶ Y} {m : Y.E → X.E}
    (ht : FoamCat.IsPullback t m) {σ : X.E → Bool} {τ : Y.E → Bool} (h : τ ≠ σ ∘ m) :
    t.val σ τ = 0 := by
  rw [ht, Web.chi_neg fun h' => h h'.2]

omit [CommRing k] [Algebra k R] [Invertible (2 : R)] in
/-- Single-strand cutting leaves the stored quantum shift unchanged. -/
@[simp] theorem cutStrand_shift (X : FoamCat P k C) (c : C) (outer : Bool) :
    (X.cutStrand c outer).shift = X.shift := rfl

omit [CommRing R] [CommRing k] [Algebra k R] [Invertible (2 : R)] in
/-- Evaluating `Web.cutSource` on the inserted arc `none` vs. an old arc `some x`. -/
theorem cutSource_eval {E : Type} (W : Web C E) (c : C) (outer : Bool) (x : E) :
    W.cutSource c outer none = (if outer then W.out c else W.next (W.out c)) ∧
      W.cutSource c outer (some x) = x :=
  ⟨rfl, rfl⟩

/-- Both directions of `FoamCat.cutRecut` are state bijections and preserve states. -/
theorem cutRecut_state_laws (X : FoamCat P k C) (c : C) (outer : Bool) :
    FoamCat.IsStateBijection (X.cutRecut c outer).iso ∧
      FoamCat.MapsStates (X.cutRecut c outer).iso.hom ∧
      FoamCat.MapsStates (X.cutRecut c outer).iso.inv :=
  ⟨(X.cutRecut c outer).isStateBijection,
   (X.cutRecut c outer).isStateBijection.hom,
   (X.cutRecut c outer).isStateBijection.inv⟩

/-- Lifting `X.cutRecut c outer` to a single-term `CubeRecut` yields `Matches` at `()`. -/
theorem cutRecut_single_matches (X : FoamCat P k C) (c : C) (outer : Bool) (n : ℤ) :
    Matches (CubeRecut.single (X.cutRecut c outer) n).iso () () :=
  Matches.recut (CubeRecut.single (X.cutRecut c outer) n) ()

end CutStrandCalculus

/-! #### 3.3 Multi-strand finite-set cutting (`CutStrands`) & singleton specialization -/

section CutStrandsCalculus

variable {R : Type} [CommRing R] {P : Pigments R} {k : Type} [CommRing k]
  [Algebra k R] [Invertible (2 : R)] {C : Type}

/-- In `V.cutStrands S outer`, the inserted arc `.inl c` continues directly to the arc
`.inr (V.next (V.out c))` following the cut. -/
theorem cutStrands_next_inl {E : Type} (V : Web C E) (S : Finset C) (outer : C → Bool) (c : S) :
    (V.cutStrands S outer).next (.inl c) = .inr (V.next (V.out c)) := rfl

/-- Evaluation of `Web.cutStrandsSource` on inserted and original arcs. -/
theorem cutStrandsSource_eval {E : Type} (V : Web C E) (S : Finset C) (outer : C → Bool)
    (c : S) (x : E) :
    V.cutStrandsSource S outer (.inl c) = (if outer c then V.out c else V.next (V.out c)) ∧
      V.cutStrandsSource S outer (.inr x) = x :=
  ⟨rfl, rfl⟩

/-- Canonical arc equivalence identifying singleton-set cutting `{c} ⊕ E` with single-strand
cutting `Option E`. -/
def singletonCutEquiv (c : C) (E : Type) : ({c} : Finset C) ⊕ E ≃ Option E where
  toFun
    | .inl _ => none
    | .inr x => some x
  invFun
    | none => .inl ⟨c, Finset.mem_singleton_self c⟩
    | some x => .inr x
  left_inv := by
    rintro (⟨d, hd⟩ | x)
    · exact congrArg Sum.inl (Subtype.ext (Finset.mem_singleton.mp hd).symm)
    · rfl
  right_inv := by
    rintro (_ | x) <;> rfl

/-- Cutting a singleton set `{c}` and relabelling via `singletonCutEquiv` yields the exact
`Web.cutStrand c (outer c)` web, unifying `CutStrands` with `CutStrand`. -/
theorem cutStrands_singleton_relabel {E : Type} [DecidableEq E]
    (V : Web C E) (c : C) (outer : C → Bool) :
    (V.cutStrands {c} outer).relabel (singletonCutEquiv c E) = V.cutStrand c (outer c) := by
  refine Web.ext (Equiv.ext fun x => ?_) (Function.Embedding.ext fun d => ?_)
  · rcases x with _ | p
    · change singletonCutEquiv c E ((V.cutStrands {c} outer).next (.inl ⟨c, _⟩)) =
        (V.cutStrand c (outer c)).next none
      rw [cutStrands_next_inl, Web.cutStrand_next_none]
      rfl
    · by_cases hp : p = V.out c
      · subst hp
        change singletonCutEquiv c E
            ((V.cutStrands {c} outer).next (.inr (V.out c))) =
          (V.cutStrand c (outer c)).next (some (V.out c))
        rw [V.cutStrands_next_out {c} outer ⟨c, Finset.mem_singleton_self c⟩,
          Web.cutStrand_next_out]
        rfl
      · have hnot : ¬ ∃ d : ({c} : Finset C), V.out d = p := by
          rintro ⟨⟨d, hd⟩, rfl⟩
          exact hp (congrArg V.out (Finset.mem_singleton.mp hd))
        change singletonCutEquiv c E ((V.cutStrands {c} outer).next (.inr p)) =
          (V.cutStrand c (outer c)).next (some p)
        rw [V.cutStrands_next_of_notMem {c} outer hnot, Web.cutStrand_next_of_ne V c (outer c) hp]
        rfl
  · by_cases hd : d = c
    · rcases hd with rfl
      change singletonCutEquiv d E ((V.cutStrands {d} outer).out d) =
        (V.cutStrand d (outer d)).out d
      rw [Web.cutStrand_out_self]
      cases ho : outer d
      · rw [V.cutStrands_out_inr {d} outer (by simp [ho])]
        rfl
      · rw [V.cutStrands_out_inl {d} outer (Finset.mem_singleton_self d) ho]
        rfl
    · change singletonCutEquiv c E ((V.cutStrands {c} outer).out d) =
        (V.cutStrand c (outer c)).out d
      rw [Web.cutStrand_out_of_ne V (outer c) hd,
        V.cutStrands_out_inr {c} outer (fun h => hd (Finset.mem_singleton.mp h.1))]
      rfl

/-- Pulling back any admissible state of `X` along `cutStrandsSource` yields an admissible state
of `X.cutStrands S outer`. -/
theorem cutStrands_adm (X : FoamCat P k C) (S : Finset C) (outer : C → Bool)
    {σ : X.E → Bool} (hσ : X.web.Adm σ) :
    (X.web.cutStrands S outer).Adm (σ ∘ X.web.cutStrandsSource S outer) := by
  let : DecidableEq C := Classical.decEq C
  exact (FoamCat.exists_cutStrands X S outer).choose_spec.2 σ hσ

variable [DecidableEq C]

omit [CommRing k] [Algebra k R] [Invertible (2 : R)] in
/-- Multi-strand cutting leaves the stored quantum shift unchanged. -/
@[simp] theorem cutStrands_shift (X : FoamCat P k C) (S : Finset C) (outer : C → Bool) :
    (X.cutStrands S outer).shift = X.shift := rfl

/-- Canonical finite recut program extracted from `FoamCat.exists_cutStrands`. -/
def cutStrandsRecut (X : FoamCat P k C) (S : Finset C) (outer : C → Bool) :
    FoamCat.WebRecut X (X.cutStrands S outer) :=
  (FoamCat.exists_cutStrands X S outer).choose

/-- The canonical `cutStrandsRecut` cylinder is a pullback matrix along `cutStrandsSource`. -/
theorem isPullback_cutStrandsRecut (X : FoamCat P k C) (S : Finset C) (outer : C → Bool) :
    FoamCat.IsPullback (cutStrandsRecut X S outer).iso.hom (X.web.cutStrandsSource S outer) :=
  (FoamCat.exists_cutStrands X S outer).choose_spec.1

/-- The canonical `cutStrandsRecut` induces a state bijection, maps states in both directions,
evaluates to `+1` on every pulled-back admissible state, and yields a single-term `Matches`. -/
theorem cutStrandsRecut_state_laws (X : FoamCat P k C) (S : Finset C) (outer : C → Bool)
    (n : ℤ) :
    FoamCat.IsStateBijection (cutStrandsRecut X S outer).iso ∧
      FoamCat.MapsStates (cutStrandsRecut X S outer).iso.hom ∧
      FoamCat.MapsStates (cutStrandsRecut X S outer).iso.inv ∧
      Matches (CubeRecut.single (cutStrandsRecut X S outer) n).iso () () ∧
      ∀ σ, X.web.Adm σ →
        (cutStrandsRecut X S outer).iso.hom.val σ (σ ∘ X.web.cutStrandsSource S outer) = 1 :=
  ⟨(cutStrandsRecut X S outer).isStateBijection,
   (cutStrandsRecut X S outer).isStateBijection.hom,
   (cutStrandsRecut X S outer).isStateBijection.inv,
   Matches.recut (CubeRecut.single (cutStrandsRecut X S outer) n) (),
   fun _ hσ => isPullback_val_adm (isPullback_cutStrandsRecut X S outer) hσ⟩

end CutStrandsCalculus

/-! #### 3.4 Section 3 bundled package -/

/-- Bundled Section 3 package unifying `CrossingBeside`, `CutStrand`, and `CutStrands`:
side-by-side shift/duality/inverse-saddle/crossing-recut laws, full `IsPullback` closure and
state-mapping bridge, and finite-set boundary strand cutting with singleton specialization. -/
structure CrossingBesideCutStrandsPackage (R : Type) [CommRing R] (P : Pigments R) (k : Type)
    [CommRing k] [Algebra k R] [Invertible (2 : R)] : Type 1 where
  /-- Canonical finite recut program for cutting any finite set of boundary strands. -/
  cutRecutProgram : ∀ {C : Type} [DecidableEq C] (X : FoamCat P k C)
      (S : Finset C) (outer : C → Bool),
    FoamCat.WebRecut X (X.cutStrands S outer)
  /-- Every `FoamCat.Beside` recut is both a state bijection and a pullback along `h.arcs.symm`. -/
  beside_recut_laws : ∀ {C C₁ C₂ : Type} {X : FoamCat P k C} {Y : FoamCat P k C₁}
      {Z : FoamCat P k C₂} {f : C ≃ C₁ ⊕ C₂} (h : FoamCat.Beside X Y Z f),
    FoamCat.IsStateBijection h.recut.iso ∧ FoamCat.IsPullback h.recut.iso.hom h.arcs.symm
  /-- Crossing-beside-flat-web `CubeRecut`s match states at both resolutions, including under
  common quantum framing offsets. -/
  beside_crossing_matches : ∀ {C C₁ C₂ : Type} {X : FoamCat P k C} {Y : FoamCat P k C₁}
      {Z : FoamCat P k C₂} {f : C ≃ C₁ ⊕ C₂} (h : FoamCat.Beside X Y Z f)
      {a b : X.E} {c d : Y.E} (ha : h.arcs a = .inl c) (hb : h.arcs b = .inl d)
      (hab : a ≠ b) (hcd : c ≠ d) (n q : ℤ) (i : Bool),
    Matches ((h.crossingLeft ha hb hab hcd n).offset q).iso i (i, ())
  /-- `IsPullback` implies `MapsStates` and is closed under shift, reglue, reindex, and tensor. -/
  pullback_closure : ∀ {C : Type} {X Y : FoamCat P k C} {t : X ⟶ Y} {m : Y.E → X.E},
    FoamCat.IsPullback t m →
      FoamCat.MapsStates t ∧
      (∀ n : ℤ, FoamCat.IsPullback (FoamCat.shiftMap n t) m) ∧
      (∀ θ : Perm C, FoamCat.IsPullback ((FoamCat.reglue θ).map t) m)
  /-- Single-strand boundary cutting yields a pullback state bijection. -/
  cutStrand_laws : ∀ {C : Type} (X : FoamCat P k C) (c : C) (outer : Bool),
    FoamCat.IsPullback (X.cutRecut c outer).iso.hom (X.web.cutSource c outer) ∧
      FoamCat.IsStateBijection (X.cutRecut c outer).iso
  /-- Finite-set boundary cutting yields a canonical `WebRecut` with pullback, admissibility, and
  state-bijection laws, specializing on singletons to `Web.cutStrand`. -/
  cutStrands_laws : ∀ {C : Type} [DecidableEq C] (X : FoamCat P k C)
      (S : Finset C) (outer : C → Bool),
    FoamCat.IsPullback (cutStrandsRecut X S outer).iso.hom (X.web.cutStrandsSource S outer) ∧
      FoamCat.IsStateBijection (cutStrandsRecut X S outer).iso ∧
      (∀ c : C, (X.web.cutStrands {c} outer).relabel (singletonCutEquiv c X.E) =
        X.web.cutStrand c (outer c))

/-- Canonical Section 3 package unifying `CrossingBeside`, `CutStrand`, and `CutStrands`. -/
def crossingBesideCutStrandsPackage {R : Type} [CommRing R] {P : Pigments R} {k : Type}
    [CommRing k] [Algebra k R] [Invertible (2 : R)] :
    CrossingBesideCutStrandsPackage R P k where
  cutRecutProgram := cutStrandsRecut
  beside_recut_laws h := ⟨beside_recut_isStateBijection h, beside_recut_isPullback h⟩
  beside_crossing_matches {_ _ _ _ _ _ _} h {_ _ _ _} ha hb hab hcd n q i :=
    beside_crossingLeft_offset_matches h ha hb hab hcd n q i
  pullback_closure ht :=
    ⟨isPullback_mapsStates ht, isPullback_shift ht, isPullback_reglue ht⟩
  cutStrand_laws X c outer :=
    ⟨FoamCat.isPullback_cutRecut X c outer, (X.cutRecut c outer).isStateBijection⟩
  cutStrands_laws X S outer :=
    ⟨isPullback_cutStrandsRecut X S outer,
     (cutStrandsRecut X S outer).isStateBijection,
     fun c => cutStrands_singleton_relabel X.web c outer⟩

end CrossingBesideCutStrands

/-! ### Section 4: State-Preserving Maps, Recut Bijections, Recut Saddles & Geometric Realization -/

section RecutStateSaddleRealization

/-! #### 4.1 `IsStateBijection`, `MapsStates`, `Sends`/`Matches`, context lifts & `Recut` -/

section StateAndRecutInduction

variable {R : Type} [CommRing R] {P : Pigments R} {k : Type} [CommRing k]
  [Algebra k R] [Invertible (2 : R)]

/-- The identity isomorphism of any foam object is a bijection of states. -/
theorem isStateBijection_refl {C : Type} (X : FoamCat P k C) :
    FoamCat.IsStateBijection (Iso.refl X) :=
  (FoamCat.WebRecut.identity X).isStateBijection

/-- Common quantum framing shifts preserve `IsStateBijection`. -/
theorem isStateBijection_shift {C : Type} {X Y : FoamCat P k C} {e : X ≅ Y}
    (h : FoamCat.IsStateBijection e) (n : ℤ) :
    FoamCat.IsStateBijection ((FoamCat.shiftFunctor P k C n).mapIso e) :=
  h

/-- Incoming-end regluing preserves `IsStateBijection`. -/
theorem isStateBijection_reglue {C : Type} {X Y : FoamCat P k C} {e : X ≅ Y}
    (h : FoamCat.IsStateBijection e) (θ : Perm C) :
    FoamCat.IsStateBijection ((FoamCat.reglue θ).mapIso e) := by
  obtain ⟨b, h₁, h₂⟩ := h
  refine ⟨(Equiv.subtypeEquivRight fun σ => Web.reglue_adm θ).trans
    (b.trans (Equiv.subtypeEquivRight fun τ => (Web.reglue_adm θ).symm)), ?_, ?_⟩
  · intro σ τ
    exact h₁ ⟨σ.val, (Web.reglue_adm θ).mp σ.property⟩ τ
  · intro τ σ
    exact h₂ ⟨τ.val, (Web.reglue_adm θ).mp τ.property⟩ σ

/-- Foam duality preserves `IsStateBijection` by exchanging `e.hom` and `e.inv` via matrix
transposition. -/
theorem isStateBijection_dual {C : Type} {X Y : FoamCat P k C} {e : X ≅ Y}
    (h : FoamCat.IsStateBijection e) :
    FoamCat.IsStateBijection
      ((FoamCat.dualFunctor (P := P) (k := k) (C := C)).mapIso e.op).symm := by
  obtain ⟨b, h₁, h₂⟩ := h
  refine ⟨b, fun σ τ => ?_, fun τ σ => ?_⟩
  · change e.inv.val τ σ.val = Web.chi (τ = (b σ).val)
    by_cases hτ : Y.web.Adm τ
    · rw [h₂ ⟨τ, hτ⟩ σ.val]
      refine Web.chi_congr ⟨fun hσ => ?_, fun hτ' => ?_⟩
      · have hs : σ = b.symm ⟨τ, hτ⟩ := Subtype.ext hσ
        exact congrArg Subtype.val ((b.eq_symm_apply).mp hs).symm
      · have hs : b σ = ⟨τ, hτ⟩ := Subtype.ext hτ'.symm
        exact congrArg Subtype.val ((b.eq_symm_apply).mpr hs)
    · have hz : e.inv.val τ σ.val = 0 := by
        by_contra hne
        exact hτ (e.inv.property.supported τ σ.val hne).1
      rw [hz]
      exact (Web.chi_neg fun (hEq : τ = (b σ).val) => hτ (hEq ▸ (b σ).property)).symm
  · change e.hom.val σ τ.val = Web.chi (σ = (b.symm τ).val)
    by_cases hσ : X.web.Adm σ
    · rw [h₁ ⟨σ, hσ⟩ τ.val]
      refine Web.chi_congr ⟨fun hτ => ?_, fun hσ' => ?_⟩
      · have hs : b ⟨σ, hσ⟩ = τ := Subtype.ext hτ.symm
        exact congrArg Subtype.val ((b.eq_symm_apply).mpr hs)
      · have hs : ⟨σ, hσ⟩ = b.symm τ := Subtype.ext hσ'
        exact congrArg Subtype.val ((b.eq_symm_apply).mp hs).symm
    · have hz : e.hom.val σ τ.val = 0 := by
        by_contra hne
        exact hσ (e.hom.property.supported σ τ.val hne).1
      rw [hz]
      exact (Web.chi_neg fun (hEq : σ = (b.symm τ).val) => hσ (hEq ▸ (b.symm τ).property)).symm

/-- `FoamCat.MapsStates` is preserved by every quantum framing shift `shiftMap n`. -/
theorem mapsStates_shift {C : Type} {X Y : FoamCat P k C} {f : X ⟶ Y}
    (hf : FoamCat.MapsStates f) (n : ℤ) :
    FoamCat.MapsStates (FoamCat.shiftMap n f) :=
  hf

/-- `Sends` is preserved by whole-complex quantum framing transport `shiftCx n`. -/
theorem sends_shift {C : Type} {K L : Cx (FoamCat P k C)} {f : K ⟶ L}
    {i : K.X.ι} {j : L.X.ι} (hf : Sends f.f i j) (n : ℤ) :
    Sends ((FoamCat.shiftCx n).map f).f i j :=
  ⟨fun l hl => by
      change FoamCat.shiftMap n (f.f i l) = 0
      rw [hf.1 l hl]
      exact Subtype.ext rfl,
    mapsStates_shift hf.2 n⟩

/-- `Matches` is preserved by whole-complex quantum framing transport `shiftCx n`. -/
theorem matches_shift {C : Type} {K L : Cx (FoamCat P k C)} {e : K ≅ L}
    {i : K.X.ι} {j : L.X.ι} (he : Matches e i j) (n : ℤ) :
    Matches ((FoamCat.shiftCx n).mapIso e) i j :=
  ⟨sends_shift he.1 n, sends_shift he.2 n⟩

/-- If `Sends f.f i j`, then every admissible state `σ` at `i` determines a unique state `τ` at
`j` with `movieCoefficient i j σ τ f = 1` and all other entries `0`. -/
theorem sends_unique_movieCoefficient {C : Type} {K L : Cx (FoamCat P k C)} {f : K ⟶ L}
    {i : K.X.ι} {j : L.X.ι} (hf : Sends f.f i j)
    {σ : (K.X.X i).E → Bool} (hσ : (K.X.X i).web.Adm σ) :
    ∃ τ : (L.X.X j).E → Bool,
      FoamCat.movieCoefficient i j σ τ f = 1 ∧
      ∀ υ : (L.X.X j).E → Bool, υ ≠ τ → FoamCat.movieCoefficient i j σ υ f = 0 := by
  obtain ⟨τ, hτ⟩ := hf.2 σ hσ
  refine ⟨τ, ?_, fun υ hυ => ?_⟩
  · change (f.f i j).val σ τ = 1
    rw [hτ τ, Web.chi_pos rfl]
  · change (f.f i j).val σ υ = 0
    rw [hτ υ, Web.chi_neg hυ]

/-- Cross-leaf sign obstruction (`StateMap` × `NormalizationAudit`): over any nontrivial ring with
invertible `2`, `-1`-negating a state-preserving foam morphism destroys `MapsStates`. -/
theorem not_mapsStates_negated [Nontrivial R] {C : Type} {X Y : FoamCat P k C} {f : X ⟶ Y}
    (hf : FoamCat.MapsStates f) : ¬ FoamCat.MapsStates ((-1 : k) • f) := by
  intro hneg
  have hfalse : X.web.Adm (fun _ => false) := fun _ _ => rfl
  obtain ⟨τ, hτ⟩ := hf (fun _ => false) hfalse
  obtain ⟨τ', hτ'⟩ := hneg (fun _ => false) hfalse
  have h1 : ((-1 : k) • f).val (fun _ => false) τ = -1 := by
    rw [FoamCat.smul_val, Matrix.smul_apply, Algebra.smul_def, map_neg, map_one, neg_one_mul,
      hτ τ, Web.chi_pos rfl]
  have h2 : ((-1 : k) • f).val (fun _ => false) τ = Web.chi (τ = τ') := hτ' τ
  by_cases hEq : τ = τ'
  · rw [Web.chi_pos hEq] at h2
    exact neg_one_ne_one_of_invertible_two (R := R) (h1.symm.trans h2)
  · rw [Web.chi_neg hEq] at h2
    have hneg0 : (-1 : R) = 0 := h1.symm.trans h2
    exact one_ne_zero (neg_eq_zero.mp hneg0)

/-- Cross-leaf sign obstruction (`StateMap` × `NormalizationAudit`): over any nontrivial ring with
invertible `2`, `-1`-negating a chain map destroys `Sends` at every resolution. -/
theorem not_sends_negated [Nontrivial R] {C : Type} {K L : Cx (FoamCat P k C)} {f : K ⟶ L}
    {i : K.X.ι} {j : L.X.ι} (hf : Sends f.f i j) :
    ¬ Sends (Cx.smulMap (-1 : k) f).f i j :=
  fun hneg => not_mapsStates_negated hf.2 hneg.2

/-- Lift a resolution bijection `X.complex.X.ι ≃ Y.complex.X.ι` through an arbitrary one-hole
`DiagramContext H` by structural recursion. -/
def contextVertexEquiv {C D : Type} (H : DiagramContext P k C D) {X Y : Diagram P k C}
    (e : X.complex.X.ι ≃ Y.complex.X.ι) :
    (H.plug X).complex.X.ι ≃ (H.plug Y).complex.X.ι :=
  match H with
  | .hole => e
  | .left H' _ => Equiv.prodCongr (contextVertexEquiv H' e) (Equiv.refl _)
  | .right _ H' => Equiv.prodCongr (Equiv.refl _) (contextVertexEquiv H' e)
  | .reglue _ H' => contextVertexEquiv H' e
  | .close _ H' => contextVertexEquiv H' e

/-- `Sends` lifts functorially through every one-hole `DiagramContext H` along
`contextVertexEquiv`. -/
theorem sends_inContext {C D : Type} (H : DiagramContext P k C D) {X Y : Diagram P k C}
    {φ : X.complex ⟶ Y.complex} (e : X.complex.X.ι ≃ Y.complex.X.ι)
    (hφ : ∀ i, Sends φ.f i (e i)) (i : (H.plug X).complex.X.ι) :
    Sends (H.map φ).f i (contextVertexEquiv H e i) := by
  induction H with
  | hole => exact hφ i
  | left H' E ih =>
    rcases i with ⟨i₁, i₂⟩
    exact Sends.tensor (ih i₁) (Sends.id E.complex.X i₂)
  | right E H' ih =>
    rcases i with ⟨i₁, i₂⟩
    exact Sends.tensor (Sends.id E.complex.X i₁) (ih i₂)
  | reglue θ H' ih => exact Sends.reglue θ (ih i)
  | close f H' ih => exact Sends.reindex f (ih i)

/-- `Matches` lifts functorially through every one-hole `DiagramContext H` along
`contextVertexEquiv`. -/
theorem matches_inContext {C D : Type} (H : DiagramContext P k C D) {X Y : Diagram P k C}
    {iso : X.complex ≅ Y.complex} (e : X.complex.X.ι ≃ Y.complex.X.ι)
    (hiso : ∀ i, Matches iso i (e i)) (i : (H.plug X).complex.X.ι) :
    Matches (H.mapIso iso) i (contextVertexEquiv H e i) := by
  refine ⟨sends_inContext H e (fun j => (hiso j).1) i, ?_⟩
  have hinv : ∀ j, Sends iso.inv.f j (e.symm j) := fun j => by
    have hm := (hiso (e.symm j)).2
    simpa only [Equiv.apply_symm_apply] using hm
  have hsym : contextVertexEquiv H e.symm (contextVertexEquiv H e i) = i := by
    induction H with
    | hole => exact e.symm_apply_apply i
    | left H' E ih =>
      rcases i with ⟨i₁, i₂⟩
      exact Prod.ext (ih i₁) rfl
    | right E H' ih =>
      rcases i with ⟨i₁, i₂⟩
      exact Prod.ext rfl (ih i₂)
    | reglue _ H' ih => exact ih i
    | close _ H' ih => exact ih i
  change Sends (H.map iso.inv).f (contextVertexEquiv H e i) i
  simpa only [hsym] using sends_inContext H e.symm hinv (contextVertexEquiv H e i)

/-- Canonical resolution bijection induced by any finite `MovieTool.Recut` program. -/
def recutVertexEquiv {C : Type} {D E : Diagram P k C} :
    MovieTool.Recut D E → (D.complex.X.ι ≃ E.complex.X.ι)
  | .identity _ => Equiv.refl _
  | .cube r => r.vertex
  | .reverse r => (recutVertexEquiv r).symm
  | .then r s => (recutVertexEquiv r).trans (recutVertexEquiv s)
  | .inContext H r => contextVertexEquiv H (recutVertexEquiv r)

/-- Flagship structural theorem unifying `Recut`, `RecutStates`, and `StateMap`: every finite
`MovieTool.Recut` program `r` matches states at every resolution along `recutVertexEquiv r`. -/
theorem recut_matches [Nontrivial R] {C : Type} {D E : Diagram P k C}
    (r : MovieTool.Recut D E) (i : D.complex.X.ι) :
    Matches r.iso i (recutVertexEquiv r i) := by
  induction r with
  | identity D => exact Matches.refl D.complex i
  | cube c => exact Matches.recut c i
  | reverse r ih =>
    change Matches r.iso.symm i ((recutVertexEquiv r).symm i)
    have h := (ih ((recutVertexEquiv r).symm i)).symm
    simpa only [Equiv.apply_symm_apply] using h
  | «then» r s ihr ihs =>
    exact (ihr i).trans (ihs (recutVertexEquiv r i))
  | inContext H r ih =>
    exact matches_inContext H (recutVertexEquiv r) ih i

/-- Every finite `CubeRecut` composition matches states at the composite vertex. -/
theorem cubeRecut_trans_matches {C : Type} {K L M : Cx (FoamCat P k C)}
    (r : CubeRecut K L) (s : CubeRecut L M) (i : K.X.ι) :
    Matches (r.trans s).iso i (s.vertex (r.vertex i)) :=
  Matches.recut (r.trans s) i

end StateAndRecutInduction

/-! #### 4.2 Elementary recut saddle squares & two-term crossing-subdivision `CubeRecut` -/

section RecutSaddleCalculus

variable {R : Type} [CommRing R] {P : Pigments R} {k : Type} {C : Type}

/-- Subdividing before `c` moves `c` itself to the newly inserted arc `none`. -/
@[simp] theorem recutTail_self {E : Type} [DecidableEq E] (c : E) :
    Web.recutTail c c = none := by
  simp [Web.recutTail]

/-- Subdividing before `c` keeps every distinct arc `a ≠ c` at `some a`. -/
theorem recutTail_of_ne {E : Type} [DecidableEq E] {c a : E} (h : a ≠ c) :
    Web.recutTail c a = some a := by
  simp [Web.recutTail, swap_apply_of_ne_of_ne, h]

/-- `Web.recutTail c` is injective on arcs. -/
theorem recutTail_injective {E : Type} [DecidableEq E] (c : E) :
    Function.Injective (Web.recutTail c) :=
  (swap (some c) none).injective.comp (Option.some_injective E)

/-- Distinct surgery tails remain distinct after subdivision. -/
theorem recutTail_ne_recutTail {E : Type} [DecidableEq E] (c : E) {a b : E} (h : a ≠ b) :
    Web.recutTail c a ≠ Web.recutTail c b :=
  (recutTail_injective c).ne h

/-- Object-level identity lifting `Web.subdivide_surgery` into `FoamCat`. -/
theorem foam_subdivide_surgery (X : FoamCat P k C) (c a b : X.E) :
    (X.surgery a b).subdivide c =
      (X.subdivide c).surgery (Web.recutTail c a) (Web.recutTail c b) := by
  simp only [FoamCat.subdivide, FoamCat.surgery, Web.subdivide_surgery]

variable [CommRing k] [Algebra k R] [Invertible (2 : R)]

/-- Morphism-level recut saddle square in `FoamCat`: the forward subdivision cylinder commutes
with the saddle morphism, lifting `Web.insertMat_saddleMat`. -/
theorem subdivisionIso_saddle_square (X : FoamCat P k C) (c : X.E) {a b : X.E} (hab : a ≠ b) :
    (X.subdivisionIso c).hom ≫
        (X.subdivide c).saddle (recutTail_ne_recutTail c hab) =
      X.saddle hab ≫ ((X.surgery a b).subdivisionIso c).hom ≫
        eqToHom (foam_subdivide_surgery X c a b) := by
  apply Subtype.ext
  have hr : (X.saddle hab ≫ ((X.surgery a b).subdivisionIso c).hom ≫
      eqToHom (foam_subdivide_surgery X c a b)).val =
      X.web.saddleMat P a b ⬝ (X.web.surgery a b).insertMat c := by
    rw [← Category.assoc]
    exact comp_eqToHom_sameE_val (X.saddle hab ≫ ((X.surgery a b).subdivisionIso c).hom)
      (foam_subdivide_surgery X c a b)
  exact (Web.insertMat_saddleMat P X.web c a b).trans hr.symm

/-- Morphism-level reverse recut saddle square in `FoamCat`, lifting
`Web.saddleMat_transpose_insertMat`. -/
theorem subdivisionIso_saddle_square_inv (X : FoamCat P k C) (c : X.E) {a b : X.E} (hab : a ≠ b) :
    (X.subdivide c).saddle (recutTail_ne_recutTail c hab) ≫
        eqToHom (foam_subdivide_surgery X c a b).symm ≫
        ((X.surgery a b).subdivisionIso c).inv =
      (X.subdivisionIso c).inv ≫ X.saddle hab := by
  have hs := subdivisionIso_saddle_square X c hab
  calc
    (X.subdivide c).saddle (recutTail_ne_recutTail c hab) ≫
        eqToHom (foam_subdivide_surgery X c a b).symm ≫
        ((X.surgery a b).subdivisionIso c).inv
        = (X.subdivisionIso c).inv ≫
            ((X.subdivisionIso c).hom ≫
              (X.subdivide c).saddle (recutTail_ne_recutTail c hab)) ≫
            eqToHom (foam_subdivide_surgery X c a b).symm ≫
            ((X.surgery a b).subdivisionIso c).inv := by
          simp only [Iso.inv_hom_id_assoc, Category.assoc]
    _ = (X.subdivisionIso c).inv ≫
          (X.saddle hab ≫ ((X.surgery a b).subdivisionIso c).hom ≫
            eqToHom (foam_subdivide_surgery X c a b)) ≫
          eqToHom (foam_subdivide_surgery X c a b).symm ≫
          ((X.surgery a b).subdivisionIso c).inv := by rw [hs]
    _ = (X.subdivisionIso c).inv ≫ X.saddle hab := by
          simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
            Iso.hom_inv_id, Category.comp_id]

/-- Explicit crossing-subdivision `CubeRecut` between two-term saddle complexes built directly from
`Web.subdivide_surgery` and `Web.insertMat_saddleMat`. -/
def subdivideTwoTermRecut (X : FoamCat P k C) (c : X.E) {a b : X.E} (hab : a ≠ b) (n : ℤ) :
    CubeRecut (Cx.twoTerm (X.saddle hab) n)
      (Cx.twoTerm ((X.subdivide c).saddle (recutTail_ne_recutTail c hab)) n) where
  vertex := Equiv.refl Bool
  term i := match i with
    | false => FoamCat.WebRecut.subdivide X c
    | true => (FoamCat.WebRecut.subdivide (X.surgery a b) c).then
        (.identify (foam_subdivide_surgery X c a b))
  degree _ := rfl
  edge i j := by
    cases i <;> cases j
    · exact Limits.zero_comp.trans Limits.comp_zero.symm
    · exact (subdivisionIso_saddle_square X c hab).symm
    · exact Limits.zero_comp.trans Limits.comp_zero.symm
    · exact Limits.zero_comp.trans Limits.comp_zero.symm

/-- `subdivideTwoTermRecut` matches states at both resolutions `false` and `true`, and under
every common quantum framing offset `q`. -/
theorem subdivideTwoTermRecut_matches (X : FoamCat P k C) (c : X.E) {a b : X.E} (hab : a ≠ b)
    (n q : ℤ) (i : Bool) :
    Matches (subdivideTwoTermRecut X c hab n).iso i i ∧
      Matches ((subdivideTwoTermRecut X c hab n).offset q).iso i i :=
  ⟨Matches.recut (subdivideTwoTermRecut X c hab n) i,
   Matches.recut ((subdivideTwoTermRecut X c hab n).offset q) i⟩

omit [Invertible (2 : R)] in
/-- Cross-leaf bridge (`RecutSaddle` × `CutStrand`): cutting a boundary strand with `outer = false`
commutes with every saddle matrix via `Web.subdivide_next_out` and `Web.insertMat_saddleMat`. -/
theorem cutStrand_false_saddleMat {E : Type} [Fintype E] [DecidableEq E]
    (W : Web C E) (c : C) (a b : E) :
    W.insertMat (W.next (W.out c)) ⬝
        (W.cutStrand c false).saddleMat P
          (Web.recutTail (W.next (W.out c)) a) (Web.recutTail (W.next (W.out c)) b) =
      W.saddleMat P a b ⬝ (W.surgery a b).insertMat (W.next (W.out c)) := by
  rw [← Web.subdivide_next_out]
  exact Web.insertMat_saddleMat P W (W.next (W.out c)) a b

end RecutSaddleCalculus

/-! #### 4.3 Witnessed planar recuts (`RecutGeometry`) & realization (`RecutRealization`) -/

section RecutGeometryRealization

variable {R : Type} [CommRing R] {P : Pigments R} {k : Type}
  [CommRing k] [Algebra k R] [Invertible (2 : R)] {Label : Type}

/-- Embed any `ReidemeisterEvent` movie faithfully into `Movie (RecutEvent T)` via
`mapEvents RecutEvent.reidemeister`. -/
def reidemeisterToRecutMovie (T : LocalTemplates P k Label) {C : Type} {D E : Diagram P k C} :
    Movie (ReidemeisterEvent (P := P) (k := k)) D E → Movie (RecutEvent T) D E :=
  mapEvents RecutEvent.reidemeister

/-- Evaluating a Reidemeister movie inside `Movie (RecutEvent T)` recovers the exact original
Reidemeister chain map on the nose. -/
theorem map_reidemeisterToRecutMovie (T : LocalTemplates P k Label) {C : Type}
    {D E : Diagram P k C} (m : Movie (ReidemeisterEvent (P := P) (k := k)) D E) :
    (reidemeisterToRecutMovie T m).map RecutEvent.map = m.map ReidemeisterEvent.map :=
  map_mapEvents RecutEvent.reidemeister RecutEvent.map m

/-- Every `ReversibleClip` comparison and both of its time-reversal homotopies lift verbatim into
`Movie (RecutEvent T)`. -/
theorem reversibleClip_in_recutMovie (T : LocalTemplates P k Label) {C : Type}
    {D E : Diagram P k C} (m : ReversibleClip (P := P) (k := k) D E) :
    Cx.Homotopic
        ((reidemeisterToRecutMovie T (m.then m.reverse).toMovie).map RecutEvent.map)
        (𝟙 D.complex) ∧
      Cx.Homotopic
        ((reidemeisterToRecutMovie T (m.reverse.then m).toMovie).map RecutEvent.map)
        (𝟙 E.complex) := by
  rw [map_reidemeisterToRecutMovie, map_reidemeisterToRecutMovie]
  exact ⟨m.map_reverse_homotopic, m.reverse_map_homotopic⟩

/-- All eight `TypeI.Case` moving/stationary comparisons lift verbatim into `Movie (RecutEvent T)`
in every exterior and at every common quantum framing shift. -/
theorem typeI_in_recutMovie (T : LocalTemplates P k Label) (c : TypeI.Case) {D : Type}
    (H : DiagramContext P k c.boundary D) (n : ℤ) :
    Cx.Homotopic
      ((FoamCat.shiftCx n).map
        ((Movie.inContext H (reidemeisterToRecutMovie T (TypeI.moving c))).map RecutEvent.map))
      ((FoamCat.shiftCx n).map
        ((Movie.inContext H (reidemeisterToRecutMovie T (TypeI.stationary c))).map
          RecutEvent.map)) := by
  have h1 : (Movie.inContext H (reidemeisterToRecutMovie T (TypeI.moving c))).map RecutEvent.map =
      (Movie.inContext H (TypeI.moving c)).map ReidemeisterEvent.map := by
    change H.map ((reidemeisterToRecutMovie T (TypeI.moving c)).map RecutEvent.map) = _
    rw [map_reidemeisterToRecutMovie]
    rfl
  have h2 : (Movie.inContext H (reidemeisterToRecutMovie T (TypeI.stationary c))).map
        RecutEvent.map =
      (Movie.inContext H (TypeI.stationary c)).map ReidemeisterEvent.map := by
    change H.map ((reidemeisterToRecutMovie T (TypeI.stationary c)).map RecutEvent.map) = _
    rw [map_reidemeisterToRecutMovie]
    rfl
  rw [h1, h2]
  exact TypeI.framed_inContext c H n

/-- Every `PlanarRecut` preserves the recorded componentwise normal framing via its stored
`BlackboardTransport` witness. -/
theorem planarRecut_framing_total_preserved {T : LocalTemplates P k Label} {C : Type}
    {B : DiagramBoundary C} {D E : FramedDiagram P k B}
    (r : PlanarRecut T B D E) (i : Fin D.decoration.components) :
    E.ledger.total (r.geometry.framing.component i) = D.ledger.total i :=
  r.geometry.framing.total_preserved i

/-- Every `PlanarRecut` induces a canonical resolution bijection and `Matches`/`Sends` witness on
its evaluated movie map over any nontrivial ring. -/
theorem planarRecut_matches_and_sends [Nontrivial R] {T : LocalTemplates P k Label} {C : Type}
    {B : DiagramBoundary C} {D E : FramedDiagram P k B}
    (r : PlanarRecut T B D E) (i : D.diagram.complex.X.ι) :
    Matches r.algebra.iso i (recutVertexEquiv r.algebra i) ∧
      Sends (r.toMovie.map RecutEvent.map).f i (recutVertexEquiv r.algebra i) :=
  ⟨recut_matches r.algebra i, (recut_matches r.algebra i).1⟩

/-- The `FramedMovie` image of a `PlanarRecut` erases directly to the corresponding
`TemplateEvent.additional .planarIsotopy` movie event. -/
theorem planarRecut_toFramedMovie_toAlgebra {T : LocalTemplates P k Label} {C : Type}
    {B : DiagramBoundary C} {D E : FramedDiagram P k B} (r : PlanarRecut T B D E) :
    r.toFramedMovie.toAlgebra =
      Movie.event (TemplateEvent.additional .planarIsotopy r.geometry) := rfl

/-- Evaluating a `PlanarRecut` in any one-hole context and shifting by any common quantum offset
commutes with `MovieTool.Recut.inContext`. -/
theorem planarRecut_inContext_shift {T : LocalTemplates P k Label} {C C' : Type}
    {B : DiagramBoundary C} {D E : FramedDiagram P k B}
    (H : DiagramContext P k C C') (r : PlanarRecut T B D E) (n : ℤ) :
    (FoamCat.shiftCx n).map ((Movie.inContext H r.toMovie).map RecutEvent.map) =
      (FoamCat.shiftCx n).map (MovieTool.Recut.inContext H r.algebra).iso.hom :=
  congrArg (FoamCat.shiftCx n).map (PlanarRecut.map_inContext H r)

/-- Replacing the geometric evaluator by a pointwise homotopic evaluator preserves
`RecutRealization`. -/
def recutRealizationOfHomotopic {T : LocalTemplates P k Label} {C : Type}
    {B : DiagramBoundary C} {D E : FramedDiagram P k B} {n m : ℤ}
    {K L : Cx (FoamCat P k C)} {r : CubeRecut K L}
    {eval₁ eval₂ : AdditionalTemplate T B .planarIsotopy D E → (K ⟶ L)}
    (R₁ : RecutRealization T D E n m r eval₁)
    (heq : ∀ g, Cx.Homotopic (eval₂ g) (eval₁ g)) :
    RecutRealization T D E n m r eval₂ where
  source := R₁.source
  target := R₁.target
  geometry := R₁.geometry
  cylinder := (heq R₁.geometry).trans R₁.cylinder

/-- Common quantum framing transport shifts a `RecutRealization` from offsets `(n, m)` to
`(n + p, m + p)` on `r.offset p`. -/
def recutRealizationShift {T : LocalTemplates P k Label} {C : Type}
    {B : DiagramBoundary C} {D E : FramedDiagram P k B} {n m : ℤ}
    {K L : Cx (FoamCat P k C)} {r : CubeRecut K L}
    {evaluate : AdditionalTemplate T B .planarIsotopy D E → (K ⟶ L)}
    (R₁ : RecutRealization T D E n m r evaluate) (p : ℤ) :
    RecutRealization T D E (n + p) (m + p) (r.offset p)
      (fun g => (FoamCat.shiftCx p).map (evaluate g)) where
  source := by
    rw [R₁.source, shiftCx_add_obj]
  target := by
    rw [R₁.target, shiftCx_add_obj]
  geometry := R₁.geometry
  cylinder := by
    have hc := R₁.cylinder.map (FoamCat.shiftFunctor P k C p)
    have hr : (FoamCat.shiftCx p).map r.iso.hom = (r.offset p).iso.hom := by
      refine Cx.hom_ext (Mat_.hom_ext _ _ fun i j => ?_)
      classical
      by_cases h : r.vertex i = j
      · subst h
        change FoamCat.shiftMap p (r.matrix i (r.vertex i)) =
          (r.offset p).matrix i (r.vertex i)
        exact (congrArg (FoamCat.shiftMap p) (r.matrix_vertex i)).trans
          ((r.offset p).matrix_vertex i).symm
      · change FoamCat.shiftMap p (if h' : r.vertex i = j then _ else 0) =
          if h' : r.vertex i = j then _ else 0
        rw [dite_eq_right h, dite_eq_right h]
        exact Subtype.ext rfl
    exact hc.trans (Cx.Homotopic.of_eq hr)

/-- Composing two independently realized `CubeRecut`s yields a geometric composite homotopic to
the composite finite cylinder `(r₁.trans r₂).iso.hom`. -/
theorem recutRealization_comp_homotopic {T : LocalTemplates P k Label} {C : Type}
    {B : DiagramBoundary C} {D E F : FramedDiagram P k B} {n m l : ℤ}
    {K L M : Cx (FoamCat P k C)} {r₁ : CubeRecut K L} {r₂ : CubeRecut L M}
    {eval₁ : AdditionalTemplate T B .planarIsotopy D E → (K ⟶ L)}
    {eval₂ : AdditionalTemplate T B .planarIsotopy E F → (L ⟶ M)}
    (R₁ : RecutRealization T D E n m r₁ eval₁)
    (R₂ : RecutRealization T E F m l r₂ eval₂) :
    Cx.Homotopic (eval₁ R₁.geometry ≫ eval₂ R₂.geometry) (r₁.trans r₂).iso.hom := by
  rw [CubeRecut.iso_trans]
  exact (R₁.cylinder.comp_left (eval₂ R₂.geometry)).trans (R₂.cylinder.comp_right r₁.iso.hom)

/-- Placing a zero-offset `RecutRealization` in any one-hole `DiagramContext H` preserves the
homotopy between the geometric evaluator and the finite cylinder. -/
theorem recutRealization_inContext_homotopic {T : LocalTemplates P k Label} {C C' : Type}
    {B : DiagramBoundary C} {D E : FramedDiagram P k B}
    (H : DiagramContext P k C C')
    {r : CubeRecut D.diagram.complex E.diagram.complex}
    {evaluate : AdditionalTemplate T B .planarIsotopy D E →
      (D.diagram.complex ⟶ E.diagram.complex)}
    (R₁ : RecutRealization T D E 0 0 r evaluate) :
    Cx.Homotopic (H.map (evaluate R₁.geometry)) (H.map r.iso.hom) :=
  H.map_homotopic R₁.cylinder

/-- At any terminal/initial resolution pair `(i, j)`, a geometric `RecutRealization` has the
exact same `movieCoefficient` as its finite `CubeRecut` cylinder. -/
theorem recutRealization_movieCoefficient_eq {T : LocalTemplates P k Label} {C : Type}
    {B : DiagramBoundary C} {D E : FramedDiagram P k B} {n m : ℤ}
    {K L : Cx (FoamCat P k C)} {r : CubeRecut K L}
    {evaluate : AdditionalTemplate T B .planarIsotopy D E → (K ⟶ L)}
    (R₁ : RecutRealization T D E n m r evaluate)
    (i : K.X.ι) (j : L.X.ι) (σ : (K.X.X i).E → Bool) (τ : (L.X.X j).E → Bool)
    (hK : ∀ t, K.d i t = 0) (hL : ∀ t, L.d t j = 0) :
    FoamCat.movieCoefficient i j σ τ (evaluate R₁.geometry) =
      FoamCat.movieCoefficient i j σ τ r.iso.hom :=
  FoamCat.movieCoefficient_homotopic R₁.cylinder i j σ τ hK hL

/-- Cross-leaf state detection (`RecutRealization` × `RecutStates` × `StateMap`): at any
terminal/initial pair `(i, r.vertex i)` and admissible state `σ`, the realized geometric cylinder
has a unique `+1` target state `τ` and vanishes on all other colourings. -/
theorem recutRealization_state_one {T : LocalTemplates P k Label} {C : Type}
    {B : DiagramBoundary C} {D E : FramedDiagram P k B} {n m : ℤ}
    {K L : Cx (FoamCat P k C)} {r : CubeRecut K L}
    {evaluate : AdditionalTemplate T B .planarIsotopy D E → (K ⟶ L)}
    (R₁ : RecutRealization T D E n m r evaluate)
    (i : K.X.ι) (hK : ∀ t, K.d i t = 0) (hL : ∀ t, L.d t (r.vertex i) = 0)
    {σ : (K.X.X i).E → Bool} (hσ : (K.X.X i).web.Adm σ) :
    ∃ τ : (L.X.X (r.vertex i)).E → Bool,
      FoamCat.movieCoefficient i (r.vertex i) σ τ (evaluate R₁.geometry) = 1 ∧
      ∀ υ : (L.X.X (r.vertex i)).E → Bool, υ ≠ τ →
        FoamCat.movieCoefficient i (r.vertex i) σ υ (evaluate R₁.geometry) = 0 := by
  obtain ⟨τ, h1, h0⟩ := sends_unique_movieCoefficient (Sends.recut r i) hσ
  refine ⟨τ, ?_, fun υ hυ => ?_⟩
  · rw [recutRealization_movieCoefficient_eq R₁ i (r.vertex i) σ τ hK hL]
    exact h1
  · rw [recutRealization_movieCoefficient_eq R₁ i (r.vertex i) σ υ hK hL]
    exact h0 υ hυ

/-- Cross-leaf sign-rigidity theorem (`RecutRealization` × `RecutStates` × `StateMap` ×
`NormalizationAudit`): over any nontrivial ring with invertible `2`, a realized geometric recut
with a terminal/initial vertex pair `(i, r.vertex i)` can never be homotopic to the `-1`-negated
finite cylinder. -/
theorem recutRealization_not_homotopic_negated [Nontrivial R] {T : LocalTemplates P k Label}
    {C : Type} {B : DiagramBoundary C} {D E : FramedDiagram P k B} {n m : ℤ}
    {K L : Cx (FoamCat P k C)} {r : CubeRecut K L}
    {evaluate : AdditionalTemplate T B .planarIsotopy D E → (K ⟶ L)}
    (R₁ : RecutRealization T D E n m r evaluate)
    (i : K.X.ι) (hK : ∀ t, K.d i t = 0) (hL : ∀ t, L.d t (r.vertex i) = 0) :
    ¬ Cx.Homotopic (evaluate R₁.geometry) (Cx.smulMap (-1 : k) r.iso.hom) := by
  intro hneg
  have hfalse : (K.X.X i).web.Adm (fun _ => false) := fun _ _ => rfl
  obtain ⟨τ, h1, -⟩ := sends_unique_movieCoefficient (Sends.recut r i) hfalse
  have hcomp : Cx.Homotopic (Cx.smulMap (-1 : k) r.iso.hom) r.iso.hom :=
    hneg.symm.trans R₁.cylinder
  exact not_homotopic_negated_of_coeff_one r.iso.hom i (r.vertex i) (fun _ => false) τ
    hK hL h1 hcomp

end RecutGeometryRealization

/-! #### 4.4 Section 4 bundled package -/

/-- Bundled Section 4 package unifying `StateMap`, `RecutStates`, `RecutSaddle`, `RecutGeometry`,
and `RecutRealization`: state-bijection closure under shifts/regluing/duality, `Sends`/`Matches`
context and `Recut` structural induction, crossing-subdivision `CubeRecut` saddle squares,
faithful `ReidemeisterEvent → RecutEvent` embedding, and framing-shift / composition /
coefficient-detection laws for `RecutRealization`. -/
structure RecutStateSaddleRealizationPackage (R : Type) [CommRing R] (P : Pigments R) (k : Type)
    [CommRing k] [Algebra k R] [Invertible (2 : R)] : Type 1 where
  /-- Canonical resolution bijection induced by any finite `MovieTool.Recut` program. -/
  vertexBijection : ∀ {C : Type} {D E : Diagram P k C},
    MovieTool.Recut D E → (D.complex.X.ι ≃ E.complex.X.ι)
  /-- `IsStateBijection` is preserved by shifts, regluing, and foam duality. -/
  stateBijection_closure : ∀ {C : Type} {X Y : FoamCat P k C} {e : X ≅ Y},
    FoamCat.IsStateBijection e →
      (∀ n : ℤ, FoamCat.IsStateBijection ((FoamCat.shiftFunctor P k C n).mapIso e)) ∧
      (∀ θ : Perm C, FoamCat.IsStateBijection ((FoamCat.reglue θ).mapIso e)) ∧
      FoamCat.IsStateBijection
        ((FoamCat.dualFunctor (P := P) (k := k) (C := C)).mapIso e.op).symm
  /-- `Matches` is preserved by `shiftCx n` and lifts through every `DiagramContext H`. -/
  matches_transport : ∀ {C D : Type} (H : DiagramContext P k C D) {X Y : Diagram P k C}
      {iso : X.complex ≅ Y.complex} (e : X.complex.X.ι ≃ Y.complex.X.ι),
    (∀ i, Matches iso i (e i)) →
      (∀ (n : ℤ) (i : X.complex.X.ι), Matches ((FoamCat.shiftCx n).mapIso iso) i (e i)) ∧
      (∀ i : (H.plug X).complex.X.ι, Matches (H.mapIso iso) i (contextVertexEquiv H e i))
  /-- Crossing-subdivision `CubeRecut` saddle squares and `Matches` witnesses at every framing
  offset. -/
  saddle_recut_laws : ∀ {C : Type} (X : FoamCat P k C) (c : X.E) {a b : X.E} (hab : a ≠ b)
      (n q : ℤ) (i : Bool),
    ((X.subdivisionIso c).hom ≫ (X.subdivide c).saddle (recutTail_ne_recutTail c hab) =
        X.saddle hab ≫ ((X.surgery a b).subdivisionIso c).hom ≫
          eqToHom (foam_subdivide_surgery X c a b)) ∧
      Matches ((subdivideTwoTermRecut X c hab n).offset q).iso i i
  /-- Faithful embedding of `ReidemeisterEvent` movies into `RecutEvent T` movies and preservation
  of all Type I comparisons under arbitrary contexts and framing shifts. -/
  recutEvent_embedding : ∀ {Label : Type} (T : LocalTemplates.{0, 0, 0, 0, 0, 0} P k Label),
    (∀ {C : Type} {D E : Diagram P k C} (m : Movie (ReidemeisterEvent (P := P) (k := k)) D E),
      (reidemeisterToRecutMovie T m).map RecutEvent.map = m.map ReidemeisterEvent.map) ∧
    (∀ (c : TypeI.Case) {D : Type} (H : DiagramContext P k c.boundary D) (n : ℤ),
      Cx.Homotopic
        ((FoamCat.shiftCx n).map
          ((Movie.inContext H (reidemeisterToRecutMovie T (TypeI.moving c))).map RecutEvent.map))
        ((FoamCat.shiftCx n).map
          ((Movie.inContext H (reidemeisterToRecutMovie T (TypeI.stationary c))).map
            RecutEvent.map)))
  /-- Componentwise framing preservation of `PlanarRecut` and state-one detection of
  `RecutRealization`. -/
  realization_laws : ∀ {Label : Type} (T : LocalTemplates.{0, 0, 0, 0, 0, 0} P k Label) {C : Type}
      {B : DiagramBoundary C} {D E : FramedDiagram P k B},
    (∀ (r : PlanarRecut T B D E) (i : Fin D.decoration.components),
      E.ledger.total (r.geometry.framing.component i) = D.ledger.total i) ∧
    (∀ {n m : ℤ} {K L : Cx (FoamCat P k C)} {r : CubeRecut K L}
        {evaluate : AdditionalTemplate T B .planarIsotopy D E → (K ⟶ L)}
        (R₁ : RecutRealization T D E n m r evaluate)
        (i : K.X.ι) (_hK : ∀ t, K.d i t = 0) (_hL : ∀ t, L.d t (r.vertex i) = 0)
        {σ : (K.X.X i).E → Bool} (_hσ : (K.X.X i).web.Adm σ),
      ∃ τ : (L.X.X (r.vertex i)).E → Bool,
        FoamCat.movieCoefficient i (r.vertex i) σ τ (evaluate R₁.geometry) = 1 ∧
        ∀ υ : (L.X.X (r.vertex i)).E → Bool, υ ≠ τ →
          FoamCat.movieCoefficient i (r.vertex i) σ υ (evaluate R₁.geometry) = 0)

/-- Canonical Section 4 package unifying `StateMap`, `RecutStates`, `RecutSaddle`,
`RecutGeometry`, and `RecutRealization`. -/
def recutStateSaddleRealizationPackage {R : Type} [CommRing R] {P : Pigments R} {k : Type}
    [CommRing k] [Algebra k R] [Invertible (2 : R)] :
    RecutStateSaddleRealizationPackage R P k where
  vertexBijection := recutVertexEquiv
  stateBijection_closure he :=
    ⟨isStateBijection_shift he, isStateBijection_reglue he, isStateBijection_dual he⟩
  matches_transport {_ _} H {_ _ _} e hiso :=
    ⟨fun n i => matches_shift (hiso i) n, fun i => matches_inContext H e hiso i⟩
  saddle_recut_laws {_} X c {_ _} hab n q i :=
    ⟨subdivisionIso_saddle_square X c hab, (subdivideTwoTermRecut_matches X c hab n q i).2⟩
  recutEvent_embedding T :=
    ⟨map_reidemeisterToRecutMovie T, typeI_in_recutMovie T⟩
  realization_laws _ :=
    ⟨planarRecut_framing_total_preserved,
     fun {_ _ _ _ _ _} R₁ i hK hL {_} hσ => recutRealization_state_one R₁ i hK hL hσ⟩

end RecutStateSaddleRealization

/-! ### Section 5: Master Framed Movie Evaluator & Cut-Recut Unifying Assembly -/

section MasterAssembly

variable {R : Type} [CommRing R] {P : Pigments R} {k : Type}
  [CommRing k] [Algebra k R] [Invertible (2 : R)]

/-- Unconditional master assembly unifying all fifteen leaf modules (`Basic`, `Framing`,
`MorseDual`, `Reidemeister`, `Reversal`, `TypeICertificates`, `NormalizationAudit`,
`CrossingBeside`, `CutStrand`, `CutStrands`, `StateMap`, `RecutStates`, `RecutSaddle`,
`RecutGeometry`, and `RecutRealization`). -/
structure FramedMovieEvaluatorCutRecutSystem (R : Type) [CommRing R] (P : Pigments R) (k : Type)
    [CommRing k] [Algebra k R] [Invertible (2 : R)] : Type 1 where
  /-- Section 1 package (`Basic`, `Framing`, `MorseDual`). -/
  core : CoreMovieFramingDualPackage R P k
  /-- Section 2 package (`Reidemeister`, `Reversal`, `TypeICertificates`, `NormalizationAudit`). -/
  reidemeisterAudit : ReidemeisterReversalAuditPackage R P k
  /-- Section 3 package (`CrossingBeside`, `CutStrand`, `CutStrands`). -/
  besideCuts : CrossingBesideCutStrandsPackage R P k
  /-- Section 4 package (`StateMap`, `RecutStates`, `RecutSaddle`, `RecutGeometry`,
  `RecutRealization`). -/
  recutRealization : RecutStateSaddleRealizationPackage R P k
  /-- Cross-leaf bridge: cutting a boundary strand with `outer = false` satisfies the
  `RecutSaddle` elementary saddle square. -/
  cutStrand_saddle_square : ∀ {C E : Type} [Fintype E] [DecidableEq E]
      (W : Web C E) (c : C) (a b : E),
    W.insertMat (W.next (W.out c)) ⬝
        (W.cutStrand c false).saddleMat P
          (Web.recutTail (W.next (W.out c)) a) (Web.recutTail (W.next (W.out c)) b) =
      W.saddleMat P a b ⬝ (W.surgery a b).insertMat (W.next (W.out c))
  /-- Cross-leaf bridge: `ReversibleClip` time reversal lifts faithfully into `Movie (RecutEvent T)`
  with both positive-identity round-trip homotopies preserved. -/
  reversible_in_recut : ∀ {Label : Type} (T : LocalTemplates.{0, 0, 0, 0, 0, 0} P k Label)
      {C : Type} {D E : Diagram P k C} (m : ReversibleClip (P := P) (k := k) D E),
    Cx.Homotopic
        ((reidemeisterToRecutMovie T (m.then m.reverse).toMovie).map RecutEvent.map)
        (𝟙 D.complex) ∧
      Cx.Homotopic
        ((reidemeisterToRecutMovie T (m.reverse.then m).toMovie).map RecutEvent.map)
        (𝟙 E.complex)

/-- Canonical unconditional master assembly unifying all fifteen leaves. -/
def framedMovieEvaluatorCutRecutSystem : FramedMovieEvaluatorCutRecutSystem R P k where
  core := coreMovieFramingDualPackage
  reidemeisterAudit := reidemeisterReversalAuditPackage
  besideCuts := crossingBesideCutStrandsPackage
  recutRealization := recutStateSaddleRealizationPackage
  cutStrand_saddle_square := cutStrand_false_saddleMat
  reversible_in_recut := reversibleClip_in_recutMovie

/-- Complete integral and nontrivial-ring specialization (`k = ℤ`, `[CharZero R]`) extending
`FramedMovieEvaluatorCutRecutSystem` with all four discharged `MM1–MM4` integral certificate
targets, framing-shifted integral `+1` coordinates across all eight Type I cases, full `Recut`
state-matching induction, and strict `-1`-negation separation across Type I clips, state maps,
and geometric `RecutRealization`s. -/
structure FramedMovieEvaluatorCutRecutIntegralAssembly (R : Type) [CommRing R] [Invertible (2 : R)]
    [CharZero R] (P : Pigments R) : Type 1
    extends FramedMovieEvaluatorCutRecutSystem R P ℤ where
  /-- All four original integral Type I certificate targets (`MM1–MM4`) discharged over `ℤ`. -/
  integral_targets :
    MM1.CertificateTarget (P := P) (k := ℤ) ∧
    MM2.CertificateTarget (P := P) (k := ℤ) ∧
    MM3.CertificateTarget (P := P) (k := ℤ) ∧
    MM4.CertificateTarget (P := P) (k := ℤ)
  /-- Framing-shifted integral coordinate `+1` on all eight Type I clips at every shift `n : ℤ`. -/
  framed_integral_one : ∀ (c : TypeI.Case) (n : ℤ),
    (typeIFramedIntegralSimple (P := P) c n).coefficient
        (FoamCat.shiftSingle n ((TypeI.reduction c).bend
          ((TypeI.moving c).map ReidemeisterEvent.map))) = 1 ∧
      (typeIFramedIntegralSimple (P := P) c n).coefficient
        (FoamCat.shiftSingle n ((TypeI.reduction c).bend
          ((TypeI.stationary c).map ReidemeisterEvent.map))) = 1
  /-- Strict sign-separation on every reduced Type I clip (neither equal nor homotopic to `-1`). -/
  typeI_sign_separation : ∀ c : TypeI.Case,
    let φ := (TypeI.reduction (P := P) (k := ℤ) c).bend
      ((TypeI.moving c).map ReidemeisterEvent.map)
    Cx.smulMap (-1 : ℤ) φ ≠ φ ∧ ¬ Cx.Homotopic (Cx.smulMap (-1 : ℤ) φ) φ
  /-- Full structural `Recut` state matching across arbitrary recut programs and `PlanarRecut`s. -/
  recut_program_matches : ∀ {C : Type} {D E : Diagram P ℤ C}
      (r : MovieTool.Recut D E) (i : D.complex.X.ι),
    Matches r.iso i (recutVertexEquiv r i)
  /-- Strict sign-rigidity of geometric `RecutRealization` against `-1`-negated finite cylinders. -/
  realization_sign_rigidity : ∀ {Label : Type}
      {T : LocalTemplates.{0, 0, 0, 0, 0, 0} P ℤ Label} {C : Type}
      {B : DiagramBoundary C} {D E : FramedDiagram P ℤ B} {n m : ℤ}
      {K L : Cx (FoamCat P ℤ C)} {r : CubeRecut K L}
      {evaluate : AdditionalTemplate T B .planarIsotopy D E → (K ⟶ L)}
      (R₁ : RecutRealization T D E n m r evaluate)
      (i : K.X.ι), (∀ t, K.d i t = 0) → (∀ t, L.d t (r.vertex i) = 0) →
      ¬ Cx.Homotopic (evaluate R₁.geometry) (Cx.smulMap (-1 : ℤ) r.iso.hom)

/-- Canonical complete integral assembly over `k = ℤ` under `[CharZero R]`. -/
def framedMovieEvaluatorCutRecutIntegralAssembly [CharZero R] :
    FramedMovieEvaluatorCutRecutIntegralAssembly R P where
  toFramedMovieEvaluatorCutRecutSystem := framedMovieEvaluatorCutRecutSystem
  integral_targets := all_typeI_integral_certificates
  framed_integral_one := typeI_framed_integral_coefficients
  typeI_sign_separation := typeI_reduced_not_homotopic_negated
  recut_program_matches := recut_matches
  realization_sign_rigidity R₁ i hK hL := recutRealization_not_homotopic_negated R₁ i hK hL

/-- Flagship Master Theorem 1 (`Basic` × `Framing` × `MorseDual`): simultaneous quantum framing
transport of movie evaluations, single-term certificate equivalence, and exact adjoint Morse
foam dictionary. -/
theorem framed_movie_evaluator_shift_dual_master {C : Type} (X : FoamCat P k C) (m n : ℤ)
    {a b : X.E} (hab : a ≠ b) :
    (FoamCat.CrossinglessCertificateTarget (FoamCat.shiftObj X m) ↔
      FoamCat.CrossinglessCertificateTarget (FoamCat.shiftObj X n)) ∧
    (FoamCat.dualObj (FoamCat.shiftObj X n) = FoamCat.shiftObj (FoamCat.dualObj X) (-n)) ∧
    (FoamCat.dualMap X.birth =
      eqToHom (FoamCat.dual_birth_source X) ≫ (FoamCat.dualObj X).death) ∧
    (FoamCat.dualMap X.death =
      (FoamCat.dualObj X).birth ≫ eqToHom (dual_death_target X).symm) ∧
    (FoamCat.dualMap (X.saddle hab) =
      (FoamCat.dualObj (X.surgery a b)).saddle hab ≫
        eqToHom (FoamCat.dual_saddle_target X a b)) :=
  ⟨crossinglessCertificate_shift_eq_iff X m n,
   dualObj_shiftObj X n,
   dualMap_birth X,
   dualMap_death X,
   dualMap_saddle X hab⟩

/-- Flagship Master Theorem 2 (`Reidemeister` × `Reversal` × `TypeICertificates` ×
`NormalizationAudit`): complete self-reverse Type I realization, framing/context transport,
negation-ambiguity vs. strict sign-separation audit over any nontrivial ring with invertible `2`. -/
theorem reidemeister_reversal_typeI_audit_master [Nontrivial R] (c : TypeI.Case)
    {D : Type} (H : DiagramContext P k c.boundary D) (n : ℤ) :
    ((typeIReversibleClip (P := P) (k := k) c).toMovie = TypeI.moving c) ∧
    ((typeIReversibleClip (P := P) (k := k) c).reverse = typeIReversibleClip c) ∧
    Cx.Homotopic
      ((FoamCat.shiftCx n).map
        ((Movie.inContext H (typeIReversibleClip c).toMovie).map ReidemeisterEvent.map))
      ((FoamCat.shiftCx n).map
        ((Movie.inContext H (TypeI.stationary c)).map ReidemeisterEvent.map)) ∧
    (∀ (σ : (TypeI.reducedObject (P := P) (k := k) c).E → Bool),
      (TypeI.reducedObject (P := P) (k := k) c).web.Adm σ →
      FoamCat.singleCoefficient (FoamCat.shiftObj (TypeI.reducedObject c) n) σ
        (FoamCat.shiftSingle n ((TypeI.reduction c).bend
          ((TypeI.moving c).map ReidemeisterEvent.map))) = 1) ∧
    (let φ := (TypeI.reduction (P := P) (k := k) c).bend
        ((TypeI.moving c).map ReidemeisterEvent.map);
      Cx.smulMap (-1 : k) φ ≠ φ ∧ ¬ Cx.Homotopic (Cx.smulMap (-1 : k) φ) φ) ∧
    ((-1 : ℤ) ^ (min 1 1 * (1 - 1) : ℕ) = 1) :=
  ⟨typeIReversibleClip_toMovie c,
   typeIReversibleClip_reverse c,
   all_typeI_framed_inContext c H n,
   fun σ hσ => TypeI.framed_coefficient c n σ hσ,
   typeI_reduced_not_homotopic_negated c,
   Cx.etw_blue_r2_epsilon⟩

/-- Flagship Master Theorem 3 (`CrossingBeside` × `CutStrand` × `CutStrands` × `StateMap` ×
`RecutStates`): unified pullback, state-bijection, singleton specialization, and finite recut
state-matching theorem across side-by-side webs and arbitrary finite sets of boundary cuts. -/
theorem crossing_beside_cut_strands_state_master {C : Type} [DecidableEq C]
    (X : FoamCat P k C) (S : Finset C) (c : C) (outer : C → Bool) (n : ℤ) :
    FoamCat.IsPullback (X.cutRecut c (outer c)).iso.hom (X.web.cutSource c (outer c)) ∧
    FoamCat.IsPullback (cutStrandsRecut X S outer).iso.hom (X.web.cutStrandsSource S outer) ∧
    FoamCat.MapsStates (cutStrandsRecut X S outer).iso.hom ∧
    FoamCat.IsStateBijection (cutStrandsRecut X S outer).iso ∧
    Matches (CubeRecut.single (cutStrandsRecut X S outer) n).iso () () ∧
    ((X.web.cutStrands {c} outer).relabel (singletonCutEquiv c X.E) =
      X.web.cutStrand c (outer c)) :=
  ⟨FoamCat.isPullback_cutRecut X c (outer c),
   isPullback_cutStrandsRecut X S outer,
   (cutStrandsRecut X S outer).isStateBijection.hom,
   (cutStrandsRecut X S outer).isStateBijection,
   Matches.recut (CubeRecut.single (cutStrandsRecut X S outer) n) (),
   cutStrands_singleton_relabel X.web c outer⟩

/-- Flagship Master Theorem 4 (`RecutSaddle` × `RecutGeometry` × `RecutRealization` × `StateMap` ×
`NormalizationAudit`): crossing-subdivision `CubeRecut` matching, faithful `RecutEvent`
embedding, framing-preserving `PlanarRecut`, and sign-rigid `RecutRealization` over any nontrivial
ring with invertible `2`. -/
theorem recut_saddle_geometry_realization_master [Nontrivial R] {Label : Type}
    (T : LocalTemplates P k Label) {C : Type} {B : DiagramBoundary C}
    {D E : FramedDiagram P k B} (r : PlanarRecut T B D E)
    (X : FoamCat P k C) (c : X.E) {a b : X.E} (hab : a ≠ b) (n q : ℤ) :
    (∀ i : Bool, Matches ((subdivideTwoTermRecut X c hab n).offset q).iso i i) ∧
    (∀ i : Fin D.decoration.components,
      E.ledger.total (r.geometry.framing.component i) = D.ledger.total i) ∧
    (∀ i : D.diagram.complex.X.ι,
      Matches r.algebra.iso i (recutVertexEquiv r.algebra i) ∧
        Sends (r.toMovie.map RecutEvent.map).f i (recutVertexEquiv r.algebra i)) ∧
    (∀ {D' E' : Diagram P k C} (m : Movie (ReidemeisterEvent (P := P) (k := k)) D' E'),
      (reidemeisterToRecutMovie T m).map RecutEvent.map = m.map ReidemeisterEvent.map) ∧
    (∀ {n' m' : ℤ} {K L : Cx (FoamCat P k C)} {cr : CubeRecut K L}
        {evaluate : AdditionalTemplate T B .planarIsotopy D E → (K ⟶ L)}
        (R₁ : RecutRealization T D E n' m' cr evaluate) (i : K.X.ι),
      (∀ t, K.d i t = 0) → (∀ t, L.d t (cr.vertex i) = 0) →
      ¬ Cx.Homotopic (evaluate R₁.geometry) (Cx.smulMap (-1 : k) cr.iso.hom)) :=
  ⟨fun i => (subdivideTwoTermRecut_matches X c hab n q i).2,
   planarRecut_framing_total_preserved r,
   planarRecut_matches_and_sends r,
   map_reidemeisterToRecutMovie T,
   fun R₁ i hK hL => recutRealization_not_homotopic_negated R₁ i hK hL⟩

/-- Flagship Complete 15-Leaf Master Theorem (under `[CharZero R]`, `k = ℤ`): simultaneously
unifies all fifteen leaves of `ExoticS4.Lib.Gl2.Tangle.Movie.*` — framed movie evaluation,
quantum shift transport, Morse adjoints, Reidemeister events, `ReversibleClip` reversal, all four
integral `MM1–MM4` certificates with framed `+1` coordinates, ETW normalization sign-separation,
`Beside` crossing recuts, single- and multi-strand boundary cuts, `Recut` state matching,
elementary recut saddle squares, `PlanarRecut` framing preservation, and sign-rigid geometric
`RecutRealization`. -/
theorem framed_movie_evaluator_cut_recut_complete_master [CharZero R] :
    (MM1.CertificateTarget (P := P) (k := ℤ) ∧
      MM2.CertificateTarget (P := P) (k := ℤ) ∧
      MM3.CertificateTarget (P := P) (k := ℤ) ∧
      MM4.CertificateTarget (P := P) (k := ℤ)) ∧
    (∀ (c : TypeI.Case) (n : ℤ),
      (typeIFramedIntegralSimple (P := P) c n).coefficient
          (FoamCat.shiftSingle n ((TypeI.reduction c).bend
            ((TypeI.moving c).map ReidemeisterEvent.map))) = 1 ∧
        let φ := (TypeI.reduction (P := P) (k := ℤ) c).bend
          ((TypeI.moving c).map ReidemeisterEvent.map)
        ¬ Cx.Homotopic (Cx.smulMap (-1 : ℤ) φ) φ) ∧
    (∀ {C : Type} (X : FoamCat P ℤ C),
      FoamCat.dualMap X.birth =
          eqToHom (FoamCat.dual_birth_source X) ≫ (FoamCat.dualObj X).death ∧
        FoamCat.dualMap X.death =
          (FoamCat.dualObj X).birth ≫ eqToHom (dual_death_target X).symm) ∧
    (∀ {C : Type} [DecidableEq C] (X : FoamCat P ℤ C) (S : Finset C) (outer : C → Bool),
      FoamCat.IsPullback (cutStrandsRecut X S outer).iso.hom (X.web.cutStrandsSource S outer) ∧
        FoamCat.IsStateBijection (cutStrandsRecut X S outer).iso) ∧
    (∀ {C : Type} {D E : Diagram P ℤ C} (r : MovieTool.Recut D E) (i : D.complex.X.ι),
      Matches r.iso i (recutVertexEquiv r i)) ∧
    (∀ {C : Type} (X : FoamCat P ℤ C) (c : X.E) {a b : X.E} (hab : a ≠ b) (n : ℤ) (i : Bool),
      Matches (subdivideTwoTermRecut X c hab n).iso i i) ∧
    (∀ {Label : Type} {T : LocalTemplates P ℤ Label} {C : Type} {B : DiagramBoundary C}
        {D E : FramedDiagram P ℤ B} {n m : ℤ} {K L : Cx (FoamCat P ℤ C)} {r : CubeRecut K L}
        {evaluate : AdditionalTemplate T B .planarIsotopy D E → (K ⟶ L)}
        (R₁ : RecutRealization T D E n m r evaluate) (i : K.X.ι),
      (∀ t, K.d i t = 0) → (∀ t, L.d t (r.vertex i) = 0) →
      ¬ Cx.Homotopic (evaluate R₁.geometry) (Cx.smulMap (-1 : ℤ) r.iso.hom)) :=
  ⟨all_typeI_integral_certificates,
   fun c n => ⟨(typeI_framed_integral_coefficients c n).1,
     (typeI_reduced_not_homotopic_negated c).2⟩,
   fun X => ⟨dualMap_birth X, dualMap_death X⟩,
   fun X S outer => ⟨isPullback_cutStrandsRecut X S outer,
     (cutStrandsRecut X S outer).isStateBijection⟩,
   recut_matches,
   fun {_} X c {_ _} hab n i => (subdivideTwoTermRecut_matches X c hab n 0 i).1,
   fun R₁ i hK hL => recutRealization_not_homotopic_negated R₁ i hK hL⟩

end MasterAssembly

end ExoticS4.Gl2.Tangle.Movie.FramedMovieEvaluatorCutRecutAssembly
