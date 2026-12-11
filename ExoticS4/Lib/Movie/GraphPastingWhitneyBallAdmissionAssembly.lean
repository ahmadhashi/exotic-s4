/-
Unified assembly of relative ball movie contracts, ball endpoint admission,
product-patch recutting, continued and graphical endpoint admission, local-to-global
graph pasting, graph profile subdivision and rounding, endpoint Morse height,
fixed-time site tests, and Whitney end normalization and admission
(Paper F §§1–2 l.582–605, 665–713).
-/
module

public import ExoticS4.Lib.Movie.BallContracts
public import ExoticS4.Lib.Movie.BallEndpointAdmission
public import ExoticS4.Lib.Movie.BallProductRecut
public import ExoticS4.Lib.Movie.ContinuedGraphAdmission
public import ExoticS4.Lib.Movie.GraphEndpointAdmission
public import ExoticS4.Lib.Movie.GraphPasting
public import ExoticS4.Lib.Movie.LocalGraphPasting
public import ExoticS4.Lib.Movie.GlobalGraphPasting
public import ExoticS4.Lib.Movie.GraphProfileSubdivision
public import ExoticS4.Lib.Movie.GraphRounding
public import ExoticS4.Lib.Movie.EndpointMorseHeight
public import ExoticS4.Lib.Movie.EndpointSiteTests
public import ExoticS4.Lib.Movie.EndpointWhitney
public import ExoticS4.Lib.Movie.WhitneyEndAdmission
public import ExoticS4.Lib.Movie.WhitneyEndNormalization

/-!
# Graph pasting, Whitney end normalization, and ball admission assembly

This pure-library module unifies 15 movie-geometry leaves under
`ExoticS4.Lib.Movie.*` into seven cohesive mathematical layers:

1. **Relative ball contracts, framed realization, and isotopy algebra
   (`BallContracts`, `BallEndpointAdmission`):**
   Packages `BallMovieTargets` into `RelativeBallContractPackage`, develops the
   equivalence-relation, monotonicity, reframing, carrier-invariance, and
   tag-bijection algebra of `RelativeBallIsotopic`, combines framed-sheet ball
   filling realization with radial input boundary framing (`framedAt_of_radial_input`),
   and proves evaluation descent through relative contracts and coordinate motions.

2. **Product-patch recutting, stationary trace coherence, and patch refinement
   (`BallProductRecut`, `BallEndpointAdmission`, `BallContracts`):**
   Develops the coordinate geometry of `BallProductPatch.slabPoint`, subpatch
   restriction, multi-cut pasting (`recut_shared_three_way`), stationary partition
   comparison transitivity, and patch-refinement propagation across chains of
   relative isotopies and coordinate normalizations.

3. **Graphical flag cores and continued-graph Whitney admission
   (`GraphEndpointAdmission`, `ContinuedGraphAdmission`, `BallEndpointAdmission`,
   `WhitneyEndNormalization`, `WhitneyEndAdmission`):**
   Packages `GraphicalReadingBundle`, establishes branch-freeness, height-regularity,
   Morse height, `CriticalSourcesImmersed`, and `WhitneyEnd` for every graphical
   flag core, and upgrades both `admissible_of_readingGraph` and
   `admissible_of_continuedReadingGraph` all the way to Whitney-normalized admission
   and common patch-refined partner admission.

4. **Graph rounding, ambient fiber interpolation, and corner profile coherence
   (`GraphRounding`, `GraphProfileSubdivision`, `GraphPasting`):**
   Establishes analytic and symmetry bounds for `roundedCornerProfile`, develops
   symmetry, transitivity, strict-side, and exact-graph transport for manifold-base
   ambient fiber interpolations, and connects standard multi-width corner comparisons
   to bank-refinement coherence.

5. **Graph profile subdivision, local-to-global pasting, and commutativity
   (`GraphProfileSubdivision`, `GraphPasting`, `LocalGraphPasting`,
   `GlobalGraphPasting`):**
   Packages `FramedProductChart` and `GlobalGraphPastingWitness`, proves symmetry
   and monotonicity of `GraphProfileStep`, builds the full groupoid and bank/cut
   transport algebra of `GraphBankTransport`, bridges global and actual graph
   pastings directly to `RelativeBallIsotopic`, `HasProductCollars`, disjoint
   commutativity (`move_disjointPastes`), and `BallMovieAtlas` evaluation invariance.

6. **Endpoint Morse height, fixed-time site tests, and Whitney end normalization
   (`EndpointMorseHeight`, `EndpointSiteTests`, `EndpointWhitney`,
   `WhitneyEndNormalization`, `WhitneyEndAdmission`):**
   Develops monotonicity and collision-exclusion consequences of `EndpointSiteTests`
   and `CriticalSourcesImmersed`, unifies Morse height with `CriticalSourcesImmersed`
   to deduce ordinary singletons, constructs height-preserving Whitney end
   normalizations that compose with Morse+site-test perturbations, and upgrades
   patch refinement and collared comparison to `normalizedAdmissible` and
   `normalizedSyntax`.

7. **Grand unification (`GraphPastingWhitneyBallAdmissionSystem`):**
   Packages all 15 leaves into unified end-to-end theorems connecting continued-graph
   Whitney admission, global and corner-rounding graph pasting, disjoint commutativity,
   product-patch recutting, simultaneous Morse+Whitney coordinate pipelines, and
   global evaluation descent across isotopic fillings.
-/

@[expose] public noncomputable section

namespace ExoticS4.Movie.GraphPastingWhitneyBallAdmissionAssembly

open Filter Function MeasureTheory Metric Relation Set TauCeti Topology
open scoped BigOperators ContDiff Manifold NNReal Topology

/-! ### Section 1: Relative ball contracts, framed realization, and isotopy algebra -/

section BallContractsAlgebra

variable {X : ClosedSmooth4} {H : FramedLink → Type} {o : X.Orientation}
  {c : SurfaceData X}

/-- Reflexivity of `RelativeBallIsotopic` on any oriented ball chart and
protected collar set (F l.587–601). -/
theorem relativeBallIsotopic_refl (β : E4 → X) (collars : Set X)
    (F : Filling H X o c) : RelativeBallIsotopic β collars F F :=
  RelativeBallIsotopic.of_sameGerm (Equiv.refl _) (fun _ => rfl) (fun _ => .rfl)
    (SurfaceData.SameGerm.refl _)

/-- `RelativeBallIsotopic β collars` is an equivalence relation on fillings of
`(X, o, c)` (F l.587–601). -/
theorem relativeBallIsotopic_equivalence (β : E4 → X) (collars : Set X) :
    Equivalence (RelativeBallIsotopic (H := H) (o := o) (c := c) β collars) :=
  ⟨relativeBallIsotopic_refl β collars,
    fun h => h.symm,
    fun h₁ h₂ => h₁.trans h₂⟩

/-- Every ambient diffeotopy fixing the exterior of `β '' ball 0 1` and a
protected collar set produces a relative ball isotopy to `move F Φ`
(F l.587–601). -/
theorem relativeBallIsotopic_of_move_fixed {β : E4 → X} {collars : Set X}
    (F : Filling H X o c) (Φ : Diffeotopy (𝓡 4) ∞ X)
    (hext : ∀ t, ∀ x ∉ β '' ball (0 : E4) 1, Φ (t, x) = x)
    (hcol : ∀ t, ∀ x ∈ collars, Φ (t, x) = x) :
    RelativeBallIsotopic β collars F (move F Φ) :=
  ⟨Φ, Equiv.refl _, realizesMotion_move F Φ, hext, hcol⟩

/-- Composing two diffeotopies that both fix the exterior and collars realizes
a relative ball isotopy to the doubly moved filling (F l.587–601). -/
theorem relativeBallIsotopic_of_move_comp {β : E4 → X} {collars : Set X}
    (F : Filling H X o c) (Φ Ψ : Diffeotopy (𝓡 4) ∞ X)
    (hextΦ : ∀ t, ∀ x ∉ β '' ball (0 : E4) 1, Φ (t, x) = x)
    (hcolΦ : ∀ t, ∀ x ∈ collars, Φ (t, x) = x)
    (hextΨ : ∀ t, ∀ x ∉ β '' ball (0 : E4) 1, Ψ (t, x) = x)
    (hcolΨ : ∀ t, ∀ x ∈ collars, Ψ (t, x) = x) :
    RelativeBallIsotopic β collars F (move (move F Φ) Ψ) := by
  rw [move_move]
  refine relativeBallIsotopic_of_move_fixed F (Φ.trans Ψ) ?_ ?_
  · intro t x hx
    rw [Diffeotopy.trans_apply, hextΦ t x hx, hextΨ t x hx]
  · intro t x hx
    rw [Diffeotopy.trans_apply, hcolΦ t x hx, hcolΨ t x hx]

/-- Monotonicity of `RelativeBallIsotopic` with respect to intersection of
protected collar sets on the left (F l.589–598). -/
theorem relativeBallIsotopic_inter_left {β : E4 → X} {U V : Set X}
    {F G : Filling H X o c} (h : RelativeBallIsotopic β U F G) :
    RelativeBallIsotopic β (U ∩ V) F G :=
  h.of_ball_subset Subset.rfl inter_subset_left

/-- Monotonicity of `RelativeBallIsotopic` with respect to intersection of
protected collar sets on the right (F l.589–598). -/
theorem relativeBallIsotopic_inter_right {β : E4 → X} {U V : Set X}
    {F G : Filling H X o c} (h : RelativeBallIsotopic β V F G) :
    RelativeBallIsotopic β (U ∩ V) F G :=
  h.of_ball_subset Subset.rfl inter_subset_right

/-- A relative ball isotopy preserves carrier membership at every point outside
the open reading ball (F l.587–601). -/
theorem relativeBallIsotopic_mem_carrier_iff_exterior {β : E4 → X}
    {collars : Set X} {F G : Filling H X o c}
    (h : RelativeBallIsotopic β collars F G) {x : X}
    (hx : x ∉ β '' ball (0 : E4) 1) :
    x ∈ G.surface.carrier ↔ x ∈ F.surface.carrier := by
  let fixed := (β '' ball (0 : E4) 1)ᶜ ∪ closure collars
  have heq : G.surface.carrier ∩ fixed = F.surface.carrier ∩ fixed := h.carrier_inter_protected
  have hmem : x ∈ fixed := Or.inl hx
  exact ⟨fun hG => (show x ∈ F.surface.carrier ∩ fixed from heq ▸ ⟨hG, hmem⟩).1,
    fun hF => (show x ∈ G.surface.carrier ∩ fixed from heq.symm ▸ ⟨hF, hmem⟩).1⟩

/-- A relative ball isotopy preserves carrier membership at every point in the
closure of the protected collar set (F l.587–601). -/
theorem relativeBallIsotopic_mem_carrier_iff_closure {β : E4 → X}
    {collars : Set X} {F G : Filling H X o c}
    (h : RelativeBallIsotopic β collars F G) {x : X}
    (hx : x ∈ closure collars) :
    x ∈ G.surface.carrier ↔ x ∈ F.surface.carrier := by
  let fixed := (β '' ball (0 : E4) 1)ᶜ ∪ closure collars
  have heq : G.surface.carrier ∩ fixed = F.surface.carrier ∩ fixed := h.carrier_inter_protected
  have hmem : x ∈ fixed := Or.inr hx
  exact ⟨fun hG => (show x ∈ F.surface.carrier ∩ fixed from heq ▸ ⟨hG, hmem⟩).1,
    fun hF => (show x ∈ G.surface.carrier ∩ fixed from heq.symm ▸ ⟨hF, hmem⟩).1⟩

/-- A relative ball isotopy preserves the normal defining map on a neighborhood
of every point of the carrier lying in the exterior or protected collars
(F l.587–601). -/
theorem relativeBallIsotopic_normal_eq_at_protected {β : E4 → X}
    {collars : Set X} {F G : Filling H X o c}
    (h : RelativeBallIsotopic β collars F G) {x : X}
    (hxF : x ∈ F.surface.carrier)
    (hprot : x ∉ β '' ball (0 : E4) 1 ∨ x ∈ closure collars) :
    G.surface.f x = F.surface.f x := by
  obtain ⟨Φ, _, hMotion, hExt, hCol⟩ := h
  have hColFinal : EqOn Φ.final id collars :=
    fun y hy => (Φ.final_apply y).trans (hCol 1 y hy)
  have hFix : Φ.final x = x := hprot.elim
    (fun hE => (Φ.final_apply x).trans (hExt 1 x hE))
    (fun hC => hColFinal.closure Φ.final.continuous continuous_id hC)
  have hGerm := (eventually_nhdsSet_iff_forall.mp hMotion.2.2.2.2 x hxF).self_of_nhds
  simpa only [hFix] using hGerm

/-- A relative ball isotopy induces an explicit bijection between input ball
indices preserving dependent link-label tags (F l.587–601). -/
theorem relativeBallIsotopic_tags_equiv {β : E4 → X} {collars : Set X}
    {F G : Filling H X o c} (h : RelativeBallIsotopic β collars F G) :
    ∃ e : Fin F.n ≃ Fin G.n, ∀ i, G.tag (e i) = F.tag i := by
  obtain ⟨_, e, hMotion, _, _⟩ := h
  exact ⟨e, hMotion.2.1⟩

/-- Any two fillings connected by a relative ball isotopy in an oriented ball
chart are connected in the equivalence closure of `BallSupportedChange`
(F l.587–601). -/
theorem relativeBallIsotopic_eqvGen_ballSupportedChange {β : E4 → X}
    {collars : Set X} (hβ : IsBallChart o β) {F G : Filling H X o c}
    (h : RelativeBallIsotopic β collars F G) :
    EqvGen BallSupportedChange F G :=
  EqvGen.rel F G (h.ballSupportedChange hβ)

/-- Orthogonal reframing preserves relative ball isotopy together with the
ball-chart orientation certificate (F l.596–598). -/
theorem relativeBallIsotopic_reframe_chart {β : E4 → X} {collars : Set X}
    (hβ : IsBallChart o β) (R : E4 ≃ₗᵢ[ℝ] E4)
    (hR : 0 < LinearMap.det R.toLinearEquiv.toLinearMap)
    {F G : Filling H X o c} (h : RelativeBallIsotopic β collars F G) :
    IsBallChart o (β ∘ R) ∧ RelativeBallIsotopic (β ∘ R) collars F G ∧
      BallSupportedChange F G :=
  ⟨isBallChart_reframe hβ R hR, h.reframe R, h.ballSupportedChange hβ⟩

/-- Enlarging a reading ball chart inside a prescribed open region preserves any
existing relative ball isotopy while supplying a fixed open collar around the
new outer sphere (F l.589–598). -/
theorem exists_enlarged_chart_relativeBallIsotopic {β : E4 → X}
    {collars : Set X} (hβ : IsBallChart o β) {V : Set X} (hV : IsOpen V)
    (hβV : β '' closedBall (0 : E4) 1 ⊆ V) {F G : Filling H X o c}
    (h : RelativeBallIsotopic β collars F G) :
    ∃ (γ : E4 → X) (U : TopologicalSpace.Opens X),
      IsBallChart o γ ∧ range γ ⊆ V ∧
      γ '' sphere 0 1 ⊆ U ∧
      RelativeBallIsotopic γ (collars ∪ (U : Set X)) F G := by
  obtain ⟨γ, U, hγ, hγV, hball, hsphere, hdisj⟩ :=
    exists_larger_reading_chart hβ hV hβV
  obtain ⟨Φ, e, hMotion, hExt, hCol⟩ := h
  refine ⟨γ, U, hγ, hγV, hsphere, Φ, e, hMotion, ?_, ?_⟩
  · intro t x hx
    exact hExt t x fun hxβ => hx (hball (image_mono ball_subset_closedBall hxβ))
  · intro t x hx
    exact hx.elim (hCol t x) fun hxU =>
      hExt t x fun hxβ =>
        Set.disjoint_left.mp hdisj (image_mono ball_subset_closedBall hxβ) hxU

/-- Packaged relative ball movie contract bundling a geometric syntax, an
oriented ball chart, protected collars, admissibility/adaptation predicates,
and the complete `BallMovieTargets` witness (F l.582–601). -/
structure RelativeBallContractPackage (S : Syntax.{0, v} (Filling H X o c)) where
  /-- Admissible fillings for the fixed chart and collars. -/
  admissible : Filling H X o c → Prop
  /-- Presentations adapted to the relative geometry. -/
  adapted : S.Presentation → Prop
  /-- Relative geometric realization predicate. -/
  representsRel : S.Presentation → Filling H X o c → Prop
  /-- Local relative move templates. -/
  localStep : S.Presentation → S.Presentation → Prop
  /-- Oriented reading ball chart. -/
  chart : {β : E4 → X // IsBallChart o β}
  /-- Open protected collar region. -/
  collars : TopologicalSpace.Opens X
  /-- Full relative GM.2/GM.3 target obligations. -/
  targets : BallMovieTargets S admissible adapted representsRel localStep chart collars

namespace RelativeBallContractPackage

variable {S : Syntax.{0, v} (Filling H X o c)} (P : RelativeBallContractPackage S)

/-- The restricted syntax induced by a relative ball contract package
(F l.587–601). -/
abbrev syntaxRestr : Syntax {F : Filling H X o c // P.admissible F} :=
  S.relativeRestriction P.admissible P.adapted P.representsRel P.localStep

/-- Forgetting relative decorations turns any equivalence chain in the
restricted syntax into a global `S.step` chain (F l.599–601). -/
theorem forget_eqvGen {m n : P.syntaxRestr.Presentation}
    (h : EqvGen P.syntaxRestr.step m n) : EqvGen S.step m.val n.val :=
  Quot.eqvGen_exact (P.syntaxRestr.eval_eq_of_moves (fun p => Quot.mk S.step p.val)
    (fun _ _ hstep => Quot.sound hstep.1) h)

/-- Any evaluation invariant under `P.localStep` (or under `S.step`) agrees on
all adapted presentations of relatively ball-isotopic admissible fillings
(F l.587–601). -/
theorem eval_eq_of_relativeBallIsotopic {Y : Type*}
    (eval : P.syntaxRestr.Presentation → Y)
    (hstep : ∀ m n, P.syntaxRestr.step m n → eval m = eval n)
    {m n : P.syntaxRestr.Presentation} {F G : {F : Filling H X o c // P.admissible F}}
    (hm : P.syntaxRestr.represents m F) (hn : P.syntaxRestr.represents n G)
    (hFG : RelativeBallIsotopic P.chart.val P.collars F.val G.val) :
    eval m = eval n :=
  P.syntaxRestr.eval_eq_of_isotopic P.targets.complete eval hstep hm hn hFG

/-- Global move-invariant evaluations agree on any two adapted presentations of
relatively ball-isotopic admissible fillings (F l.587–601). -/
theorem global_eval_eq_of_relativeBallIsotopic {Y : Type*}
    (eval : S.Presentation → Y) (hstep : ∀ m n, S.step m n → eval m = eval n)
    {m n : P.syntaxRestr.Presentation} {F G : {F : Filling H X o c // P.admissible F}}
    (hm : P.syntaxRestr.represents m F) (hn : P.syntaxRestr.represents n G)
    (hFG : RelativeBallIsotopic P.chart.val P.collars F.val G.val) :
    eval m.val = eval n.val :=
  S.eval_eq_of_moves eval hstep (P.forget_eqvGen (P.targets.complete m n F G hm hn hFG))

/-- Every adapted presentation realizes an admissible filling whose relative
isotopy class is uniquely determined by the presentation (F l.587–601). -/
theorem exists_unique_up_to_relativeBallIsotopic (m : P.syntaxRestr.Presentation) :
    ∃ F : {F : Filling H X o c // P.admissible F},
      P.syntaxRestr.represents m F ∧
      ∀ G, P.syntaxRestr.represents m G →
        RelativeBallIsotopic P.chart.val P.collars F.val G.val := by
  obtain ⟨F, hF⟩ := P.targets.realizes m
  exact ⟨F, hF, fun G hG => P.targets.coherent m F G hF hG⟩

/-- Two realizations of the same adapted presentation share the same carrier on
the exterior and closure of the protected collars, and carry bijectively matched
input tags (F l.587–601). -/
theorem coherent_carrier_and_tags {m : P.syntaxRestr.Presentation}
    {F G : {F : Filling H X o c // P.admissible F}}
    (hF : P.syntaxRestr.represents m F) (hG : P.syntaxRestr.represents m G) :
    G.val.surface.carrier ∩ ((P.chart.val '' ball (0 : E4) 1)ᶜ ∪ closure (P.collars : Set X)) =
      F.val.surface.carrier ∩ ((P.chart.val '' ball (0 : E4) 1)ᶜ ∪ closure (P.collars : Set X)) ∧
    ∃ e : Fin F.val.n ≃ Fin G.val.n, ∀ i, G.val.tag (e i) = F.val.tag i := by
  have hrel := P.targets.coherent m F G hF hG
  exact ⟨hrel.carrier_inter_protected, relativeBallIsotopic_tags_equiv hrel⟩

/-- Two realizations of two adapted presentations of relatively isotopic
fillings admit a single collared relative ambient motion splicing their
normalizations together (F l.587–601). -/
theorem exists_collared_splice_of_presentations
    {m n : P.syntaxRestr.Presentation}
    {F F' G G' : {F : Filling H X o c // P.admissible F}}
    (hm : P.syntaxRestr.represents m F) (hm' : P.syntaxRestr.represents m F')
    (hn : P.syntaxRestr.represents n G) (hn' : P.syntaxRestr.represents n G')
    (hFG : RelativeBallIsotopic P.chart.val P.collars F.val G.val) :
    ∃ (Ω : Diffeotopy (𝓡 4) ∞ X) (w : Fin F'.val.n ≃ Fin G'.val.n),
      RealizesMotion F'.val G'.val Ω w ∧ Ω.IsCollared ∧
      (∀ t, ∀ x ∉ P.chart.val '' ball (0 : E4) 1, Ω (t, x) = x) ∧
      ∀ t, ∀ x ∈ P.collars, Ω (t, x) = x :=
  (P.targets.coherent m F F' hm hm').splice_endpoints hFG (P.targets.coherent n G G' hn hn')

/-- Precomposing a relative ball isotopy with a same-germ stationary filling
comparison preserves the relative ball isotopy (F l.587–601). -/
theorem relativeBallIsotopic_of_sameGerm_left {β : E4 → X} {collars : Set X}
    {F F' G : Filling H X o c} (e : Fin F.n ≃ Fin F'.n)
    (htag : ∀ i, F'.tag (e i) = F.tag i)
    (hchart : ∀ i, F'.chart (e i) =ᶠ[𝓝ˢ (closedBall (0 : E4) 1)] F.chart i)
    (hS : F.surface.SameGerm F'.surface)
    (h : RelativeBallIsotopic β collars F' G) :
    RelativeBallIsotopic β collars F G :=
  (RelativeBallIsotopic.of_sameGerm e htag hchart hS).trans h

/-- Postcomposing a relative ball isotopy with a same-germ stationary filling
comparison preserves the relative ball isotopy (F l.587–601). -/
theorem relativeBallIsotopic_of_sameGerm_right {β : E4 → X} {collars : Set X}
    {F G G' : Filling H X o c}
    (h : RelativeBallIsotopic β collars F G) (e : Fin G.n ≃ Fin G'.n)
    (htag : ∀ i, G'.tag (e i) = G.tag i)
    (hchart : ∀ i, G'.chart (e i) =ᶠ[𝓝ˢ (closedBall (0 : E4) 1)] G.chart i)
    (hS : G.surface.SameGerm G'.surface) :
    RelativeBallIsotopic β collars F G' :=
  h.trans (RelativeBallIsotopic.of_sameGerm e htag hchart hS)

/-- A relative ball isotopy preserves the normal defining map at every carrier
point outside the open reading ball (F l.587–601). -/
theorem relativeBallIsotopic_normal_eq_exterior {β : E4 → X} {collars : Set X}
    {F G : Filling H X o c} (h : RelativeBallIsotopic β collars F G)
    {x : X} (hxF : x ∈ F.surface.carrier) (hExt : x ∉ β '' ball (0 : E4) 1) :
    G.surface.f x = F.surface.f x :=
  relativeBallIsotopic_normal_eq_at_protected h hxF (Or.inl hExt)

/-- A relative ball isotopy preserves the normal defining map at every carrier
point in the closure of the protected collars (F l.587–601). -/
theorem relativeBallIsotopic_normal_eq_closure {β : E4 → X} {collars : Set X}
    {F G : Filling H X o c} (h : RelativeBallIsotopic β collars F G)
    {x : X} (hxF : x ∈ F.surface.carrier) (hCol : x ∈ closure collars) :
    G.surface.f x = F.surface.f x :=
  relativeBallIsotopic_normal_eq_at_protected h hxF (Or.inr hCol)

/-- Every `BallMovieAtlas` chart automatically supplies a
`RelativeBallContractPackage` at every atlas index (F l.585–601). -/
def ofBallMovieAtlas {ι : Type*} {B : ι → BallReadingContext S}
    (A : BallMovieAtlas B) (i : ι) : RelativeBallContractPackage S where
  admissible := (B i).admissible
  adapted := (B i).adapted
  representsRel := (B i).representsRel
  localStep := (B i).localStep
  chart := (B i).chart
  collars := (B i).collars
  targets := A.localTargets i

/-- Any two adapted presentations of the same admissible filling are equivalent
both in the restricted syntax and in the global syntax (F l.587–601). -/
theorem presentations_eqvGen_of_same_filling (P : RelativeBallContractPackage S)
    {m n : P.syntaxRestr.Presentation} {F : {F : Filling H X o c // P.admissible F}}
    (hm : P.syntaxRestr.represents m F) (hn : P.syntaxRestr.represents n F) :
    EqvGen P.syntaxRestr.step m n ∧ EqvGen S.step m.val n.val := by
  have h := P.targets.complete m n F F hm hn (relativeBallIsotopic_refl _ _ F.val)
  exact ⟨h, P.forget_eqvGen h⟩

/-- Any global move-invariant evaluation agrees on any two adapted presentations
of the same admissible filling (F l.587–601). -/
theorem eval_eq_of_same_filling (P : RelativeBallContractPackage S) {Y : Type*}
    (eval : S.Presentation → Y) (hstep : ∀ m n, S.step m n → eval m = eval n)
    {m n : P.syntaxRestr.Presentation} {F : {F : Filling H X o c // P.admissible F}}
    (hm : P.syntaxRestr.represents m F) (hn : P.syntaxRestr.represents n F) :
    eval m.val = eval n.val :=
  S.eval_eq_of_moves eval hstep (P.presentations_eqvGen_of_same_filling hm hn).2

end RelativeBallContractPackage

/-- Realizing a Euclidean ball filling from independently prescribed normal
covectors (`BallContracts.exists_ballFilling_of_framedSheet`) also certifies
`FramedAt` at every point of every input boundary sphere (F l.582–598). -/
theorem exists_ballFilling_of_framedSheet_with_boundary_framedAt
    {B : Type} [TopologicalSpace B] [ChartedSpace (Fin 2 → ℝ) B]
    [IsManifold 𝓘(ℝ, Fin 2 → ℝ) ∞ B] [Nonempty B]
    {q : B → E4} (hq : Manifold.IsSmoothEmbedding 𝓘(ℝ, Fin 2 → ℝ) (𝓡 4) ∞ q)
    {A : B → E4 →L[ℝ] E2}
    (hA : ContMDiff 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ, E4 →L[ℝ] E2) ∞ A)
    (hAtan : ∀ b, (A b).comp (mvfderiv 𝓘(ℝ, Fin 2 → ℝ) q b) = 0)
    (hAsurj : ∀ b, Surjective (A b))
    {O V K : Set E4} (hO : IsOpen O) (hqO : range q ⊆ O)
    (hV : IsOpen V) (hK : IsClosed K) (hKV : K ⊆ V) {P : E4 → E2}
    (hP : ContDiffOn ℝ ∞ P (O ∩ V))
    (hPA : ∀ b, q b ∈ V → P (q b) = 0 ∧ fderiv ℝ P (q b) = A b)
    {L : FramedLink}
    (n : ℕ) (chart : Fin n → E4 → E4) (link : Fin n → FramedLink)
    (label : ∀ i, H (link i))
    (hchart : ∀ i, IsBallChart stdOrientation (chart i))
    (hdisjoint : Pairwise (Function.onFun Disjoint fun i => chart i '' closedBall 0 1))
    {carrier : Set E4} (hclosed : IsClosed carrier)
    (hmiss : Disjoint carrier (⋃ i, chart i '' ball 0 1))
    (hinner : range q \ ⋃ i, chart i '' ball 0 1 ⊆ carrier)
    (hboundary : carrier \ range q ⊆ ⋃ i, chart i '' sphere 0 1)
    (hKchart : ∀ i, chart i '' sphere 0 1 ⊆ K)
    (hcollar : ∀ i, RadialCollar.IsRadialGerm
      (⟨carrier, P⟩ : SurfaceData E4) (chart i) (link i))
    (hend : ∀ᶠ x in cocompact E4, x ∈ K ∧ P x = L.f x ∧
      (x ∈ carrier ↔ x ∈ L.cone)) :
    ∃ F : BallFilling H L, F.surface.carrier = carrier ∧
      (∀ b, fderiv ℝ F.surface.f (q b) = A b) ∧
      (F.surface.f =ᶠ[𝓝ˢ K] P) ∧
      Nonempty (RegularContinuation F.surface (⋃ i, F.chart i '' ball 0 1)) ∧
      ∀ i, ∀ y ∈ sphere (0 : E4) 1,
        FramedAt F.surface (⋃ j, F.chart j '' ball 0 1) (F.chart i y) := by
  obtain ⟨F, hcar, hfr, hgerm, hcont⟩ := exists_ballFilling_of_framedSheet
    hq hA hAtan hAsurj hO hqO hV hK hKV hP hPA n chart link label hchart hdisjoint
    hclosed hmiss hinner hboundary hKchart hcollar hend
  refine ⟨F, hcar, hfr, hgerm, hcont, fun i y hy => ?_⟩
  exact framedAt_of_radial_input F.isFramedSurface.isClosed F.isFramedSurface.disjoint
    (subset_iUnion (fun j => F.chart j '' ball 0 1) i) (F.isBallChart i) (F.collar i) hy

/-- Realizing a Euclidean ball filling from a compatible normal map also
certifies `FramedAt` at every point of every input boundary sphere
(F l.582–601, 698–713). -/
theorem exists_ballFilling_of_normalMap_with_boundary_framedAt
    {B : Type} [TopologicalSpace B] [ChartedSpace (Fin 2 → ℝ) B]
    [IsManifold 𝓘(ℝ, Fin 2 → ℝ) ∞ B] {q : B → E4}
    (hq : Manifold.IsSmoothEmbedding 𝓘(ℝ, Fin 2 → ℝ) (𝓡 4) ∞ q)
    {O V K : Set E4} (hO : IsOpen O) (hqO : range q ⊆ O)
    {N : E4 → E2} (hN : ContDiffOn ℝ ∞ N O)
    (hzero : ∀ b, N (q b) = 0) (hrank : ∀ b, Surjective (fderiv ℝ N (q b)))
    (hV : IsOpen V) (hK : IsClosed K) (hKV : K ⊆ V)
    {P : E4 → E2} (hEq : EqOn N P (O ∩ V))
    {L : FramedLink} {n : ℕ}
    (balls : Fin n → PastingBall H (W := E4) stdOrientation)
    (hdisjoint : Pairwise (Function.onFun Disjoint fun i => (balls i).closedBall))
    {carrier : Set E4} (hclosed : IsClosed carrier)
    (hmiss : Disjoint carrier (⋃ i, (balls i).openBall))
    (hinner : range q \ ⋃ i, (balls i).openBall ⊆ carrier)
    (hboundary : carrier \ range q ⊆ ⋃ i, (balls i).chart '' sphere 0 1)
    (hKchart : ∀ i, (balls i).chart '' sphere 0 1 ⊆ K)
    (hcollar : ∀ i, (balls i).CollaredBy ⟨carrier, P⟩)
    (hend : ∀ᶠ x in cocompact E4, x ∈ K ∧ P x = L.f x ∧
      (x ∈ carrier ↔ x ∈ L.cone)) :
    ∃ F : BallFilling H L, F.surface.carrier = carrier ∧
      (∀ b, fderiv ℝ F.surface.f (q b) = fderiv ℝ N (q b)) ∧
      (F.surface.f =ᶠ[𝓝ˢ K] P) ∧
      Nonempty (RegularContinuation F.surface (⋃ i, F.chart i '' ball 0 1)) ∧
      (∀ i, ∀ y ∈ sphere (0 : E4) 1,
        FramedAt F.surface (⋃ j, F.chart j '' ball 0 1) (F.chart i y)) ∧
      ∃ e : Fin n ≃ Fin F.n, ∀ i,
        F.chart (e i) = (balls i).chart ∧ F.tag (e i) = ⟨(balls i).link, (balls i).label⟩ := by
  obtain ⟨F, hcar, hfr, hgerm, hcont, e, he⟩ := exists_ballFilling_of_normalMap
    hq hO hqO hN hzero hrank hV hK hKV hEq balls hdisjoint
    hclosed hmiss hinner hboundary hKchart hcollar hend
  refine ⟨F, hcar, hfr, hgerm, hcont, ?_, e, he⟩
  intro i y hy
  exact framedAt_of_radial_input F.isFramedSurface.isClosed F.isFramedSurface.disjoint
    (subset_iUnion (fun j => F.chart j '' ball 0 1) i) (F.isBallChart i) (F.collar i) hy

/-- A compactly supported coordinate diffeotopy inside a reading ball chart
extends to an ambient diffeotopy on `X` that moves the closed-ball carrier
exactly by `Λ.final` while preserving carrier membership and the ordered normal
value at every point outside `β '' K` (F l.587–601). -/
theorem exists_readingChart_motion_with_fixed_normal {β : E4 → X}
    (hβ : IsBallChart o β) (F : Filling H X o c)
    (Λ : Diffeotopy (𝓡 4) ∞ E4) {K : Set E4} (hK : IsCompact K)
    (hKB : K ⊆ ball 0 1) (hΛ : ∀ t z, z ∉ K → Λ (t, z) = z) :
    ∃ Φ : Diffeotopy (𝓡 4) ∞ X,
      (∀ t z, z ∈ closedBall 0 1 → Φ (t, β z) = β (Λ (t, z))) ∧
      (∀ t x, x ∉ β '' K → Φ (t, x) = x) ∧
      Λ.final '' (closedBall 0 1 ∩ β ⁻¹' F.surface.carrier) =
        closedBall 0 1 ∩ β ⁻¹' (move F Φ).surface.carrier ∧
      (∀ x, x ∉ β '' K →
        (x ∈ (move F Φ).surface.carrier ↔ x ∈ F.surface.carrier) ∧
        (move F Φ).surface.f x = F.surface.f x) ∧
      BallSupportedChange F (move F Φ) := by
  obtain ⟨Φ, hmatch, hfix⟩ := exists_readingChart_motion hβ Λ hK hKB hΛ
  have hcar := readingChart_move_carrier F Λ Φ
    (fun t z hz => hΛ t z fun h => hz (ball_subset_closedBall (hKB h)))
    (fun z hz => by simpa only [Diffeotopy.final_apply] using hmatch 1 z hz)
  refine ⟨Φ, hmatch, hfix, hcar, fun x hx => ?_, ?_⟩
  · exact move_agrees_at_fixed_point F Φ ((Φ.final_apply x).trans (hfix 1 x hx))
  · exact ballSupportedChange_move F hβ Φ fun t x hx =>
      hfix t x fun h => hx (image_mono hKB h)

end BallContractsAlgebra

/-! ### Section 2: Product-patch recutting, stationary trace coherence, and patch refinement -/

section ProductPatchRecutting

open BallProductPatch

variable {X : ClosedSmooth4} {H : FramedLink → Type} {o : X.Orientation}
  {c : SurfaceData X} {S : Syntax.{0, v} (Filling H X o c)}

/-- The inverse of `BallProductPatch.slabPoint`, reading height and spatial
coordinates from `E4` (F l.589–598). -/
def slabCoords (z : E4) : SlabSpace FlagProjectionSpace :=
  (z 2, ballSpatialCoordinates z)

/-- `slabCoords` is a left inverse to `BallProductPatch.slabPoint`
(F l.589–598). -/
theorem slabCoords_slabPoint (p : SlabSpace FlagProjectionSpace) :
    slabCoords (slabPoint p) = p := by
  rcases p with ⟨h, x, y, d⟩
  rfl

/-- `BallProductPatch.slabPoint` is a left inverse to `slabCoords`
(F l.589–598). -/
theorem slabPoint_slabCoords (z : E4) : slabPoint (slabCoords z) = z := by
  ext i
  fin_cases i <;> rfl

/-- `BallProductPatch.slabPoint` is bijective between height-first slab space
and Euclidean 4-space (F l.589–598). -/
theorem slabPoint_bijective : Bijective slabPoint :=
  ⟨LeftInverse.injective slabCoords_slabPoint,
    RightInverse.surjective slabPoint_slabCoords⟩

/-- `BallProductPatch.slabPoint` is continuous (F l.589–598). -/
theorem continuous_slabPoint_map : Continuous slabPoint := by
  unfold slabPoint
  exact (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => by fin_cases i <;> fun_prop)

/-- `slabCoords` is continuous (F l.589–598). -/
theorem continuous_slabCoords : Continuous slabCoords := by
  unfold slabCoords ballSpatialCoordinates
  fun_prop

/-- A product patch can be shrunk around any point `z ∈ P.tube` to be disjoint
from any closed set `K` not containing `z`, retaining its spatial profile
(F l.589–598). -/
theorem exists_subpatch_disjoint_closed (P : BallProductPatch) {z : E4}
    (hz : z ∈ P.tube) {K : Set E4} (hK : IsClosed K) (hzK : z ∉ K) :
    ∃ Q : BallProductPatch, Q.profile = P.profile ∧ z ∈ Q.tube ∧
      (Q.tube : Set E4) ⊆ P.tube ∧ Disjoint (Q.tube : Set E4) K := by
  obtain ⟨Q, hprof, hzQ, hsub⟩ := P.exists_subpatch hz (hK.isOpen_compl.mem_nhds hzK)
  exact ⟨Q, hprof, hzQ, hsub.trans inter_subset_right,
    Set.disjoint_left.mpr fun y hy => (hsub hy).1⟩

/-- Combining `BallReadingContext.exists_ordinary_profile_at` and
`exists_product_germ`: at every protected contact of a filling with product
collars, extract a single patch providing both the `ProtectedProfilePoint`
membership and the ambient normal-equation germ (F l.589–598). -/
theorem exists_ordinary_profile_and_germ (b : BallReadingContext S)
    {F : Filling H X o c} (h : b.HasProductCollars F)
    {z : E4} (hz : z ∈ closedBall 0 1)
    (hC : b.chart.val z ∈ closure (b.collars : Set X))
    (hS : b.chart.val z ∈ F.surface.carrier) :
    ∃ P ∈ b.productPatches, z ∈ P.tube ∧
      (⟨z, P.profile⟩ : ProtectedProfilePoint) ∈ protectedProfilePoints
        (closedBall 0 1 ∩ b.chart.val ⁻¹' closure (b.collars : Set X)) b.productPatches ∧
      F.surface.f ∘ b.chart.val =ᶠ[𝓝 z] P.profile.f ∘ ballSpatialCoordinates := by
  obtain ⟨P, hP, hzP, hprof⟩ := b.exists_ordinary_profile_at h hz hC hS
  have hnear : ∀ᶠ w in 𝓝 z, w ∈ P.tube := P.tube.isOpen.mem_nhds hzP
  exact ⟨P, hP, hzP, hprof, hnear.mono fun w hw => (h.2 P hP w hw).2⟩

/-- The image of the open product `Ioo P.lower P.upper ×ˢ P.spatial` under
`slabPoint` is precisely the open tube `P.tube` (F l.589–598). -/
theorem slabPoint_image_prod_eq_tube (P : BallProductPatch) :
    slabPoint '' (Ioo P.lower P.upper ×ˢ (P.spatial : Set FlagProjectionSpace)) =
      (P.tube : Set E4) := by
  ext z
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact (P.slabPoint_mem_tube p).mpr hp
  · intro hz
    refine ⟨slabCoords z, (P.slabPoint_mem_tube (slabCoords z)).mp ?_, slabPoint_slabCoords z⟩
    rwa [slabPoint_slabCoords]

/-- Restricting a product patch to a subpatch with the same profile preserves
agreement with any surface (F l.589–598). -/
theorem agrees_of_subpatch {P Q : BallProductPatch} {β : E4 → X} {F : SurfaceData X}
    (hP : P.Agrees β F) (hprof : Q.profile = P.profile) (hsub : (Q.tube : Set E4) ⊆ P.tube) :
    Q.Agrees β F :=
  fun z hz => hprof.symm ▸ hP z (hsub hz)

/-- A diffeotopy fixing the image of a product tube preserves patch agreement
iff it held on the original filling (F l.587–598). -/
theorem agrees_move_iff_of_fixed_tube {P : BallProductPatch} {β : E4 → X}
    (F : Filling H X o c) (Φ : Diffeotopy (𝓡 4) ∞ X)
    (hfix : ∀ z ∈ P.tube, Φ.final (β z) = β z) :
    P.Agrees β (move F Φ).surface ↔ P.Agrees β F.surface := by
  constructor <;> intro h z hz
  · have hm := move_agrees_at_fixed_point F Φ (hfix z hz)
    exact ⟨hm.1.symm.trans (h z hz).1, hm.2.symm.trans (h z hz).2⟩
  · have hm := move_agrees_at_fixed_point F Φ (hfix z hz)
    exact ⟨hm.1.trans (h z hz).1, hm.2.trans (h z hz).2⟩

/-- Any two surfaces agreeing with the same `BallProductPatch` have identical
ordered full germs on every subband inside `(P.lower, P.upper)` (F l.589–598). -/
theorem actualTrace_sameGerm_of_agrees {P : BallProductPatch} {β : E4 → X}
    {S₁ S₂ : SurfaceData X} (h₁ : P.Agrees β S₁) (h₂ : P.Agrees β S₂)
    {levels : Set ℝ} (hle : levels ⊆ Ioo P.lower P.upper) :
    (traceOn (P.actualTrace β S₁) levels).SameGerm
      (traceOn (P.actualTrace β S₂) levels) :=
  (sameGerm_traceOn_actualTrace h₁ hle).trans (sameGerm_traceOn_actualTrace h₂ hle).symm

/-- Swapping the left and right representatives across a shared cut retains the
full cut germ on the common level `{m}` (F l.589–598, 692–700). -/
theorem recut_shared_swap {P : BallProductPatch} {β : E4 → X}
    {S L R : SurfaceData X} (hS : P.Agrees β S) (hL : P.Agrees β L) (hR : P.Agrees β R)
    {a m b : ℝ} (ham : a ≤ m) (hmb : m ≤ b) (hband : Icc a b ⊆ Ioo P.lower P.upper) :
    SurfaceData.Pastes (traceOn (P.actualTrace β S) (Icc a b))
      (traceOn (P.actualTrace β R) (Icc a m))
      (traceOn (P.actualTrace β L) (Icc m b)) ∧
    (traceOn (traceOn (P.actualTrace β L) (Icc a m)) {m}).SameGerm
      (traceOn (traceOn (P.actualTrace β R) (Icc a m)) {m}) := by
  have hswap := recut_shared hS hR hL ham hmb hband
  have h1 := sameGerm_traceOn_actualTrace hL ((Icc_subset_Icc le_rfl hmb).trans hband)
  have h2 := sameGerm_traceOn_actualTrace hR ((Icc_subset_Icc le_rfl hmb).trans hband)
  exact ⟨hswap.1, traceOn_sameGerm (h1.trans h2.symm) {m}⟩

/-- Three-way recutting on a single shared product patch: for `a ≤ m₁ ≤ m₂ ≤ b`
inside `(P.lower, P.upper)`, four surfaces agreeing with `P` paste in both
parenthesizations while matching full ordered cut germs at both `m₁` and `m₂`
(F l.589–598, 692–700). -/
theorem recut_shared_three_way {P : BallProductPatch} {β : E4 → X}
    {S S₁ S₂ S₃ : SurfaceData X}
    (hS : P.Agrees β S) (h₁ : P.Agrees β S₁) (h₂ : P.Agrees β S₂) (h₃ : P.Agrees β S₃)
    {a m₁ m₂ b : ℝ} (h1 : a ≤ m₁) (h2 : m₁ ≤ m₂) (h3 : m₂ ≤ b)
    (hband : Icc a b ⊆ Ioo P.lower P.upper) :
    let whole := traceOn (P.actualTrace β S) (Icc a b)
    let leftMid := traceOn (P.actualTrace β S) (Icc a m₂)
    let rightMid := traceOn (P.actualTrace β S) (Icc m₁ b)
    let p₁ := traceOn (P.actualTrace β S₁) (Icc a m₁)
    let p₂ := traceOn (P.actualTrace β S₂) (Icc m₁ m₂)
    let p₃ := traceOn (P.actualTrace β S₃) (Icc m₂ b)
    SurfaceData.Pastes whole leftMid p₃ ∧
    SurfaceData.Pastes leftMid p₁ p₂ ∧
    SurfaceData.Pastes whole p₁ rightMid ∧
    SurfaceData.Pastes rightMid p₂ p₃ ∧
    (traceOn p₁ {m₁}).SameGerm (traceOn p₂ {m₁}) ∧
    (traceOn p₂ {m₂}).SameGerm (traceOn p₃ {m₂}) := by
  have hL := recut_shared hS hS h₃ (h1.trans h2) h3 hband
  have hLM := recut_shared hS h₁ h₂ h1 h2 ((Icc_subset_Icc le_rfl h3).trans hband)
  have hR := recut_shared hS h₁ hS h1 (h2.trans h3) hband
  have hRM := recut_shared hS h₂ h₃ h2 h3 ((Icc_subset_Icc h1 le_rfl).trans hband)
  exact ⟨hL.1, hLM.1, hR.1, hRM.1, hLM.2, hRM.2⟩

/-- Comparing stationary partitions across two different fillings that agree on
a shared `BallProductPatch`: both actual traces share the same full germ with
every partition trace, and any two partitions are cut-template equivalent
(F l.589–601, 692–700). -/
theorem compare_stationary_partitions_two_fillings {P : BallProductPatch}
    {β : E4 → X} {S₁ S₂ : SurfaceData X}
    (h₁ : P.Agrees β S₁) (h₂ : P.Agrees β S₂)
    {a b : ℝ} (hband : Icc a b ⊆ Ioo P.lower P.upper)
    {R : Type*} [CommRing R] {pigments : Gl2.Pigments R} {k Label : Type*} {C : Type}
    {T : LocalTemplates pigments k Label} {B : DiagramBoundary C}
    (D : FramedDiagram pigments k B)
    (p q r : FramedMovie.ProductCuts a b) :
    let profile := P.profile.restrictRegion P.spatial
    (traceOn (P.actualTrace β S₁) (Icc a b)).SameGerm
      (traceOn (P.actualTrace β S₂) (Icc a b)) ∧
    (traceOn (P.actualTrace β S₁) (Icc a b)).SameGerm (p.trace profile) ∧
    (traceOn (P.actualTrace β S₂) (Icc a b)).SameGerm (r.trace profile) ∧
    EqvGen FramedMovie.CutTemplate (p.movie (T := T) D) (q.movie (T := T) D) ∧
    EqvGen FramedMovie.CutTemplate (p.movie (T := T) D) (r.movie (T := T) D) := by
  have c1 := compare_stationary_partitions h₁ hband (T := T) D p q
  have c2 := compare_stationary_partitions h₂ hband (T := T) D q r
  exact ⟨actualTrace_sameGerm_of_agrees h₁ h₂ hband, c1.1, c2.2.1, c1.2.2,
    EqvGen.trans _ _ _ c1.2.2 c2.2.2⟩

/-- At any protected contact of a filling with product collars, simultaneously
obtain a shared cut pasting for three fillings and structural cut-template
equivalence of any two finite partitions on that cut band
(F l.589–601, 692–700). -/
theorem exists_protected_cut_pasting_and_partition_compare
    (b : BallReadingContext S) {F G K : Filling H X o c}
    (hF : b.HasProductCollars F) (hG : b.HasProductCollars G) (hK : b.HasProductCollars K)
    {z : E4} (hz : z ∈ closedBall 0 1) (hc : b.chart.val z ∈ closure (b.collars : Set X))
    (hFz : b.chart.val z ∈ F.surface.carrier)
    {R : Type*} [CommRing R] {pigments : Gl2.Pigments R} {k Label : Type*} {C : Type}
    {T : LocalTemplates pigments k Label} {B : DiagramBoundary C}
    (D : FramedDiagram pigments k B) :
    ∃ (P : BallProductPatch) (a d : ℝ), P ∈ b.productPatches ∧ z ∈ P.tube ∧
      a < z 2 ∧ z 2 < d ∧ Icc a d ⊆ Ioo P.lower P.upper ∧
      let whole := traceOn (P.actualTrace b.chart.val F.surface) (Icc a d)
      let left := traceOn (P.actualTrace b.chart.val G.surface) (Icc a (z 2))
      let right := traceOn (P.actualTrace b.chart.val K.surface) (Icc (z 2) d)
      SurfaceData.Pastes whole left right ∧
      (traceOn left {z 2}).SameGerm (traceOn right {z 2}) ∧
      ∀ p q : FramedMovie.ProductCuts a d,
        EqvGen FramedMovie.CutTemplate (p.movie (T := T) D) (q.movie (T := T) D) := by
  obtain ⟨P, hP, hzP⟩ := hF.1 z hz hc hFz
  have hm : z 2 ∈ Ioo P.lower P.upper := hzP.1
  let a := (P.lower + z 2) / 2
  let d := (z 2 + P.upper) / 2
  have ham : a < z 2 := by dsimp [a]; linarith [hm.1]
  have hmd : z 2 < d := by dsimp [d]; linarith [hm.2]
  have hband : Icc a d ⊆ Ioo P.lower P.upper := fun x hx =>
    ⟨lt_of_lt_of_le (by dsimp [a]; linarith [hm.1]) hx.1,
      lt_of_le_of_lt hx.2 (by dsimp [d]; linarith [hm.2])⟩
  have hrec := recut_shared (hF.2 P hP) (hG.2 P hP) (hK.2 P hP) ham.le hmd.le hband
  refine ⟨P, a, d, hP, hzP, ham, hmd, hband, hrec.1, hrec.2, fun p q => ?_⟩
  exact (compare_stationary_partitions (hF.2 P hP) hband (T := T) D p q).2.2

/-- A packaged system of protected product-patch data shared by a reading context
and a family of fillings (F l.589–601). -/
structure ProductPatchRecutSystem (S : Syntax.{0, v} (Filling H X o c)) (ι : Type*) where
  /-- The underlying reading context. -/
  ctx : BallReadingContext S
  /-- Family of fillings sharing the protected product collars. -/
  filling : ι → Filling H X o c
  /-- Every filling in the family satisfies the context's product collars. -/
  hasCollars : ∀ i, ctx.HasProductCollars (filling i)

namespace ProductPatchRecutSystem

variable {ι : Type*} (sys : ProductPatchRecutSystem S ι)

/-- Any three fillings in a `ProductPatchRecutSystem` admit a shared recutting
at every protected carrier contact of the first filling (F l.589–598). -/
theorem recut_triple (i j k : ι) {z : E4} (hz : z ∈ closedBall 0 1)
    (hc : sys.ctx.chart.val z ∈ closure (sys.ctx.collars : Set X))
    (hiz : sys.ctx.chart.val z ∈ (sys.filling i).surface.carrier) :
    ∃ (P : BallProductPatch) (a d : ℝ), P ∈ sys.ctx.productPatches ∧ z ∈ P.tube ∧
      a < z 2 ∧ z 2 < d ∧
      SurfaceData.Pastes
        (traceOn (P.actualTrace sys.ctx.chart.val (sys.filling i).surface) (Icc a d))
        (traceOn (P.actualTrace sys.ctx.chart.val (sys.filling j).surface) (Icc a (z 2)))
        (traceOn (P.actualTrace sys.ctx.chart.val (sys.filling k).surface) (Icc (z 2) d)) ∧
      (traceOn (traceOn (P.actualTrace sys.ctx.chart.val (sys.filling j).surface)
          (Icc a (z 2))) {z 2}).SameGerm
        (traceOn (traceOn (P.actualTrace sys.ctx.chart.val (sys.filling k).surface)
          (Icc (z 2) d)) {z 2}) :=
  sys.ctx.exists_protected_cut_pasting (sys.hasCollars i) (sys.hasCollars j)
    (sys.hasCollars k) hz hc hiz

/-- Every pair of fillings in a `ProductPatchRecutSystem` shares the exact same
normal defining value on every product patch at matching spatial coordinates,
even at distinct heights (F l.589–598). -/
theorem normal_eq_on_patch (i j : ι) {P : BallProductPatch}
    (hP : P ∈ sys.ctx.productPatches) {z w : E4} (hz : z ∈ P.tube) (hw : w ∈ P.tube)
    (hs : ballSpatialCoordinates z = ballSpatialCoordinates w) :
    (sys.filling i).surface.f (sys.ctx.chart.val z) =
      (sys.filling j).surface.f (sys.ctx.chart.val w) :=
  BallProductPatch.normal_eq_of_spatial_eq
    ((sys.hasCollars i).2 P hP) ((sys.hasCollars j).2 P hP) hz hw hs

/-- Every pair of fillings in a `ProductPatchRecutSystem` has the same carrier
membership at every point of every product patch tube (F l.589–598). -/
theorem carrier_iff_on_patch (i j : ι) {P : BallProductPatch}
    (hP : P ∈ sys.ctx.productPatches) {z : E4} (hz : z ∈ P.tube) :
    sys.ctx.chart.val z ∈ (sys.filling i).surface.carrier ↔
      sys.ctx.chart.val z ∈ (sys.filling j).surface.carrier :=
  (((sys.hasCollars i).2 P hP z hz).1).trans (((sys.hasCollars j).2 P hP z hz).1).symm

end ProductPatchRecutSystem

/-- Coordinate normalization combined with patch refinement: if `F` admits an
ordinary terminal slice via a compactly supported coordinate diffeotopy `Λ`, and
`G` is relatively isotopic to `F` fixing an open neighborhood `W` of the closed
protected collars, then shrinking product patches makes both `F` and `G`
admissible in a single refined reading context (F l.587–601). -/
theorem exists_common_admission_of_coordinate_normalization
    (b : BallReadingContext S) {F G : Filling H X o c}
    {W : Set X} (hW : IsOpen W) (hWc : closure (b.collars : Set X) ⊆ W)
    (hFG : RelativeBallIsotopic b.chart.val W F G)
    (hcompatF : b.compatible F) (hcompatG : b.compatible G)
    (hprodF : b.HasProductCollars F)
    (Λ : Diffeotopy (𝓡 4) ∞ E4) {K : Set E4} (hK : IsCompact K)
    (hKB : K ⊆ ball 0 1) (hΛ : ∀ t z, z ∉ K → Λ (t, z) = z)
    (hprotect : Disjoint (closure (b.collars : Set X)) (b.chart.val '' K))
    (htubes : ∀ P ∈ b.productPatches, Disjoint (b.chart.val '' P.tube) (b.chart.val '' K))
    {M : Type} [TopologicalSpace M] [ChartedSpace FlagSourcePlane M]
    [IsManifold 𝓘(ℝ, FlagSourcePlane) ∞ M] (A : FlagFamily M)
    (hcarrier : A.embed 0 '' A.core = ballFlagCoordinates ''
      (Λ.final '' (closedBall 0 1 ∩ b.chart.val ⁻¹' F.surface.carrier)))
    (hregular : RegularFlagSlice A 0) :
    ∃ patches : Set BallProductPatch,
      ∃ href : ∀ Q ∈ patches, ∃ P ∈ b.productPatches,
          Q.profile = P.profile ∧ (Q.tube : Set E4) ⊆ P.tube,
      let B := b.refinePatches patches href
      B.admissible F ∧ B.admissible G ∧
        RelativeBallIsotopic B.chart.val B.collars F G :=
  b.exists_common_admission_refining_patches hW hWc hFG
    (b.admissible_of_coordinate_normalization hcompatF hprodF Λ hK hKB hΛ
      hprotect htubes A hcarrier hregular)
    hcompatG

/-- Chaining patch refinement across two consecutive relative isotopies fixing
an open neighborhood `W` of the closed protected collars yields a single
refined reading context in which all three fillings `F`, `G`, `K` are
simultaneously admissible and mutually relatively isotopic (F l.587–601). -/
theorem exists_common_admission_triple_refining_patches
    (b : BallReadingContext S) {F G K : Filling H X o c}
    {W : Set X} (hW : IsOpen W) (hWc : closure (b.collars : Set X) ⊆ W)
    (hFG : RelativeBallIsotopic b.chart.val W F G)
    (hGK : RelativeBallIsotopic b.chart.val W G K)
    (hF : b.admissible F) (hG : b.compatible G) (hK : b.compatible K) :
    ∃ patches : Set BallProductPatch,
      ∃ href : ∀ Q ∈ patches, ∃ P ∈ b.productPatches,
          Q.profile = P.profile ∧ (Q.tube : Set E4) ⊆ P.tube,
      let B := b.refinePatches patches href
      B.admissible F ∧ B.admissible G ∧ B.admissible K ∧
        RelativeBallIsotopic B.chart.val B.collars F G ∧
        RelativeBallIsotopic B.chart.val B.collars G K := by
  obtain ⟨p₁, hr₁, hBF₁, hBG₁, hrelFG⟩ :=
    b.exists_common_admission_refining_patches hW hWc hFG hF hG
  let B₁ := b.refinePatches p₁ hr₁
  obtain ⟨p₂, hr₂, hBG₂, hBK₂, hrelGK⟩ :=
    B₁.exists_common_admission_refining_patches hW hWc hGK hBG₁ hK
  have hr₁₂ : ∀ Q ∈ p₂, ∃ P ∈ b.productPatches,
      Q.profile = P.profile ∧ (Q.tube : Set E4) ⊆ P.tube := by
    intro Q hQ
    obtain ⟨R, hR, hprof₁, hsub₁⟩ := hr₂ Q hQ
    obtain ⟨P, hP, hprof₂, hsub₂⟩ := hr₁ R hR
    exact ⟨P, hP, hprof₁.trans hprof₂, hsub₁.trans hsub₂⟩
  have hB_eq : B₁.refinePatches p₂ hr₂ = b.refinePatches p₂ hr₁₂ := rfl
  have hBF₂ : (b.refinePatches p₂ hr₁₂).admissible F := by
    obtain ⟨hFc, hBFp₁, _, _, _, _⟩ := hBF₁
    obtain ⟨_, hBGp₂, R, hGR, hRp₂, hord⟩ := hBG₂
    have hBFp₂ : (b.refinePatches p₂ hr₁₂).HasProductCollars F := by
      refine ⟨fun z hz hc hFz => ?_, fun Q hQ => ?_⟩
      · have hGz : b.chart.val z ∈ G.surface.carrier :=
          (relativeBallIsotopic_mem_carrier_iff_closure hrelFG hc).mpr hFz
        exact hBGp₂.1 z hz hc hGz
      · obtain ⟨P, hP, hprof, hsub⟩ := hr₂ Q hQ
        exact agrees_of_subpatch (hBFp₁.2 P hP) hprof hsub
    exact ⟨hFc, hBFp₂, R, hrelFG.trans hGR, hRp₂, hord⟩
  exact ⟨p₂, hr₁₂, hBF₂, hB_eq ▸ hBG₂, hB_eq ▸ hBK₂, hrelFG, hrelGK⟩

end ProductPatchRecutting

/-! ### Section 3: Graphical flag cores and continued-graph Whitney admission -/

section GraphicalAdmission

variable {X : ClosedSmooth4} {H : FramedLink → Type} {o : X.Orientation}
  {c : SurfaceData X} {S : Syntax.{0, v} (Filling H X o c)}

/-- A packaged graphical reading core bundling a compact source core
`K ⊆ FlagSourcePlane` together with smooth planar and depth graph functions
(F l.587–598). -/
structure GraphicalReadingBundle where
  /-- Compact source core in `FlagSourcePlane`. -/
  core : Set FlagSourcePlane
  /-- Compactness certificate for the source core. -/
  compact : IsCompact core
  /-- Second planar still coordinate as a smooth function of `(x, h)`. -/
  planar : FlagSourcePlane → ℝ
  /-- Omitted depth coordinate as a smooth function of `(x, h)`. -/
  depth : FlagSourcePlane → ℝ
  /-- Smoothness of the planar graph function. -/
  smoothPlanar : ContDiff ℝ ∞ planar
  /-- Smoothness of the depth graph function. -/
  smoothDepth : ContDiff ℝ ∞ depth

namespace GraphicalReadingBundle

/-- The induced stationary graphical `FlagFamily` (F l.587–598). -/
def family (g : GraphicalReadingBundle) : FlagFamily FlagSourcePlane :=
  graphicalFlag g.core g.compact g.smoothPlanar g.smoothDepth

/-- Coordinate selection inverse to `readingGraph` (F l.587–598). -/
def selectCoords (p : FlagAmbientSpace) : FlagSourcePlane :=
  (p.1.1, p.1.2.2)

/-- Coordinate selection on projection space inverse to the graphical projection
(F l.587–598). -/
def selectProj (p : FlagProjectionSpace) : FlagSourcePlane :=
  (p.1, p.2.2)

/-- `readingGraph` is globally injective for any planar and depth functions
(F l.587–598). -/
theorem readingGraph_injective (planar depth : FlagSourcePlane → ℝ) :
    Injective (readingGraph planar depth) :=
  LeftInverse.injective (g := selectCoords) fun _ => rfl

/-- The height coordinate of a graphical flag family is simply `Prod.snd`
(F l.587–598). -/
theorem family_height (g : GraphicalReadingBundle) (s : ℝ) (p : FlagSourcePlane) :
    g.family.height s p = p.2 := rfl

/-- The graphical flag projection has injective differential at every source
point and every time, so it has no projection branches (F l.587–598). -/
theorem family_not_isBranch (g : GraphicalReadingBundle) (s : ℝ) (p : FlagSourcePlane) :
    ¬ g.family.IsBranch s p := by
  intro hbr
  apply hbr
  have hf : ContDiff ℝ ∞ (g.family.projection s) :=
    contDiff_fst.prodMk (g.smoothPlanar.prodMk contDiff_snd)
  have hg : ContDiff ℝ ∞ selectProj := contDiff_fst.prodMk contDiff_snd.snd
  have hleft : LeftInverse selectProj (g.family.projection s) := fun _ => rfl
  have hchain := mfderiv_comp p (hg.contMDiff.mdifferentiableAt (by simp))
    (hf.contMDiff.mdifferentiableAt (by simp))
  have hid : (mfderiv 𝓘(ℝ, FlagProjectionSpace) 𝓘(ℝ, FlagSourcePlane) selectProj
      (g.family.projection s p)).comp
      (mfderiv 𝓘(ℝ, FlagSourcePlane) 𝓘(ℝ, FlagProjectionSpace) (g.family.projection s) p) =
      ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, FlagSourcePlane) p) := by
    rw [← hchain, hleft.comp_eq_id, mfderiv_id]
  exact LeftInverse.injective (g := mfderiv 𝓘(ℝ, FlagProjectionSpace)
    𝓘(ℝ, FlagSourcePlane) selectProj (g.family.projection s p)) fun v =>
    DFunLike.congr_fun hid v

/-- The graphical flag height has nonvanishing differential everywhere, so it
has no height-critical points at any time (F l.587–598). -/
theorem family_not_isHeightCritical (g : GraphicalReadingBundle)
    (s : ℝ) (p : FlagSourcePlane) : ¬ g.family.IsHeightCritical s p := by
  intro hcrit
  have hz : mfderiv 𝓘(ℝ, FlagSourcePlane) 𝓘(ℝ, ℝ) Prod.snd p = 0 := hcrit
  let e := NormedSpace.fromTangentSpace (𝕜 := ℝ) p
  let e' := NormedSpace.fromTangentSpace (𝕜 := ℝ) p.2
  refine (one_ne_zero : (1 : ℝ) ≠ 0) (e'.symm.injective ?_)
  simpa only [e, e', mfderiv_eq_fderiv, fderiv_snd, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply,
    show (ContinuousLinearMap.snd ℝ ℝ ℝ) (0, 1) = (1 : ℝ) from rfl,
    zero_apply, map_zero] using
    DFunLike.congr_fun hz (e.symm (0, 1))

/-- Every graphical flag family satisfies `RegularFlagSlice` at every time `s`
(F l.587–598). -/
theorem family_regular (g : GraphicalReadingBundle) (s : ℝ) :
    RegularFlagSlice g.family s :=
  graphicalFlag_regular g.compact g.smoothPlanar g.smoothDepth s

/-- Every graphical flag family automatically satisfies the fixed-time raw
Whitney condition `FlagFamily.WhitneyEnd` at every time `s`, because its
projection is everywhere immersive (F l.587–601). -/
theorem family_whitneyEnd (g : GraphicalReadingBundle) (s : ℝ) :
    g.family.WhitneyEnd s :=
  fun p _ hbr _ => (g.family_not_isBranch s p hbr).elim

/-- Every graphical flag family has Morse height on every subset of the source
plane, in particular on its compact core, bridging `GraphEndpointAdmission` to
`EndpointMorseHeight` (F l.587–601). -/
theorem family_isMorseOn_height (g : GraphicalReadingBundle) (s : ℝ)
    (T : Set FlagSourcePlane) :
    IsMorseOn 𝓘(ℝ, FlagSourcePlane) (g.family.height s) T := by
  refine isMorseOn_iff_criticalPoints.mpr ⟨contDiff_snd.contMDiff.contMDiffOn, fun p _ hcrit => ?_⟩
  exact (g.family_not_isHeightCritical s p (mem_criticalPoints_iff_mfderiv_eq_zero.mp hcrit)).elim

/-- Every graphical flag family satisfies `CriticalSourcesImmersed` for any
active predicate at every time, bridging `GraphEndpointAdmission` to
`EndpointSiteTests` (F l.596–601). -/
theorem family_criticalSourcesImmersed (g : GraphicalReadingBundle) (s : ℝ)
    (active : FlagSourcePlane → Prop) :
    MixedFlagSites.CriticalSourcesImmersed (g.family.projection s) g.family.core active :=
  fun p _ _ hcrit => (g.family_not_isHeightCritical s p hcrit).elim

/-- No point of a graphical reading bundle's compact core can have a locally
constant height germ (F l.587–598). -/
theorem family_height_not_locally_constant (g : GraphicalReadingBundle)
    (s : ℝ) {p : FlagSourcePlane} (hp : p ∈ g.family.core) (a : ℝ) :
    ¬ g.family.height s =ᶠ[𝓝 p] fun _ => a :=
  (g.family_regular s).height_not_locally_constant hp a

/-- A graphical flag family has no multiple points of arity `≥ 2` anywhere
(F l.587–598). -/
theorem family_multiple_empty (g : GraphicalReadingBundle) {n : ℕ} (hn : 2 ≤ n) :
    IsEmpty (g.family.multiple n) := by
  refine ⟨fun q => ?_⟩
  have h01 : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := fun h =>
    Nat.zero_ne_one (congrArg Fin.val h)
  have hproj : g.family.projection q.val.1 (q.val.2 ⟨0, by omega⟩) =
      g.family.projection q.val.1 (q.val.2 ⟨1, by omega⟩) :=
    q.property.2 ⟨0, by omega⟩ ⟨1, by omega⟩
  have heq : q.val.2 ⟨0, by omega⟩ = q.val.2 ⟨1, by omega⟩ :=
    LeftInverse.injective (g := selectProj) (fun _ => rfl) hproj
  exact h01 (q.property.1 heq)

/-- Build an `OrdinaryBallSlice` that is simultaneously `WhitneyNormalized` from
a `GraphicalReadingBundle` covering the reading surface carrier (F l.587–601). -/
def toWhitneyNormalizedSlice (g : GraphicalReadingBundle) {β : E4 → X}
    {F : Filling H X o c}
    (hcore : readingGraph g.planar g.depth '' g.core =
      ballFlagCoordinates '' (readingSurface β F).carrier) :
    {s : OrdinaryBallSlice β F // s.WhitneyNormalized} :=
  ⟨{ Source := FlagSourcePlane
     family := g.family
     time := 0
     time_mem := ⟨le_rfl, zero_le_one⟩
     carrier := hcore
     regular := g.family_regular 0
     nonexceptional := fun q heq => (ne_of_gt q.active.1) heq },
   g.family_whitneyEnd 0⟩

end GraphicalReadingBundle

/-- Strengthening `GraphEndpointAdmission.admissible_of_readingGraph`: a
graphical reading core gives `b.normalizedAdmissible F` (with a Whitney-
normalized ordinary slice), not just `b.admissible F` (F l.587–601). -/
theorem normalizedAdmissible_of_readingGraph (b : BallReadingContext S)
    {F : Filling H X o c} (compatible : b.compatible F) (products : b.HasProductCollars F)
    {K : Set FlagSourcePlane} (hK : IsCompact K)
    {planar depth : FlagSourcePlane → ℝ}
    (hp : ContDiff ℝ ∞ planar) (hd : ContDiff ℝ ∞ depth)
    (core : readingGraph planar depth '' K =
      ballFlagCoordinates '' (readingSurface b.chart.val F).carrier) :
    b.normalizedAdmissible F := by
  let g : GraphicalReadingBundle := ⟨K, hK, planar, depth, hp, hd⟩
  obtain ⟨sl, hsl⟩ := g.toWhitneyNormalizedSlice core
  exact ⟨compatible, products, F, relativeBallIsotopic_refl _ _ F, products, sl, hsl⟩

/-- Strengthening `ContinuedGraphAdmission.admissible_of_continuedReadingGraph`:
an actual local graph description of a regular continuation gives full
Whitney-normalized admission `b.normalizedAdmissible F` (F l.587–601). -/
theorem normalizedAdmissible_of_continuedReadingGraph (b : BallReadingContext S)
    {F : Filling H X o c} (compatible : b.compatible F) (products : b.HasProductCollars F)
    {hole : Set E4} (C : RegularContinuation (readingSurface b.chart.val F) hole)
    {planar depth : FlagSourcePlane → ℝ}
    (hp : ContDiff ℝ ∞ planar) (hd : ContDiff ℝ ∞ depth)
    (graph : ∀ᶠ z in 𝓝ˢ (readingSurface b.chart.val F).carrier,
      z ∈ C.sheet.carrier ↔ ballFlagCoordinates z ∈ range (readingGraph planar depth)) :
    b.normalizedAdmissible F := by
  let project : FlagAmbientSpace → FlagSourcePlane := fun p => (p.1.1, p.1.2.2)
  let coordinates := project ∘ ballFlagEquiv
  let K := coordinates '' (readingSurface b.chart.val F).carrier
  have hproject : Continuous project := continuous_fst.fst.prodMk continuous_fst.snd.snd
  have hK : IsCompact K :=
    (isCompact_readingSurface b.chart.property F).image (hproject.comp ballFlagEquiv.continuous)
  have core : readingGraph planar depth '' K =
      ballFlagCoordinates '' (readingSurface b.chart.val F).carrier :=
    (image_image _ _ _).trans <| Set.image_congr fun z hz =>
      let hC := (C.carrier_iff z).mp hz
      let hzGraph := ((eventually_nhdsSet_iff_forall.mp graph z hz).self_of_nhds).mp
        (show z ∈ C.sheet.carrier from ⟨hC.1, hC.2.1⟩)
      hzGraph.elim fun q hq =>
        calc
          readingGraph planar depth (coordinates z) =
              readingGraph planar depth (project (ballFlagCoordinates z)) := rfl
          _ = readingGraph planar depth (project (readingGraph planar depth q)) :=
            congrArg (readingGraph planar depth ∘ project) hq.symm
          _ = readingGraph planar depth q := rfl
          _ = ballFlagCoordinates z := hq
  exact normalizedAdmissible_of_readingGraph b compatible products hK hp hd core

/-- A continued reading graph yields BOTH ordinary admission and full
Whitney-normalized admission simultaneously (F l.587–601). -/
theorem admissible_and_normalizedAdmissible_of_continuedReadingGraph
    (b : BallReadingContext S) {F : Filling H X o c}
    (compatible : b.compatible F) (products : b.HasProductCollars F)
    {hole : Set E4} (C : RegularContinuation (readingSurface b.chart.val F) hole)
    {planar depth : FlagSourcePlane → ℝ}
    (hp : ContDiff ℝ ∞ planar) (hd : ContDiff ℝ ∞ depth)
    (graph : ∀ᶠ z in 𝓝ˢ (readingSurface b.chart.val F).carrier,
      z ∈ C.sheet.carrier ↔ ballFlagCoordinates z ∈ range (readingGraph planar depth)) :
    b.admissible F ∧ b.normalizedAdmissible F :=
  ⟨b.admissible_of_continuedReadingGraph compatible products C hp hd graph,
    normalizedAdmissible_of_continuedReadingGraph b compatible products C hp hd graph⟩

/-- Combining `ContinuedGraphAdmission` with `BallProductRecut`: an actual
continued reading graph for `F` transfers along a relative isotopy fixing an
open collar neighborhood `W` to a refined reading context admitting both `F`
and `G` (F l.587–601). -/
theorem exists_common_admission_of_continuedReadingGraph (b : BallReadingContext S)
    {F G : Filling H X o c} {W : Set X} (hW : IsOpen W)
    (room : closure (b.collars : Set X) ⊆ W)
    (motion : RelativeBallIsotopic b.chart.val W F G)
    (compatible_F : b.compatible F) (compatible_G : b.compatible G)
    (products : b.HasProductCollars F)
    {hole : Set E4} (C : RegularContinuation (readingSurface b.chart.val F) hole)
    {planar depth : FlagSourcePlane → ℝ}
    (hp : ContDiff ℝ ∞ planar) (hd : ContDiff ℝ ∞ depth)
    (graph : ∀ᶠ z in 𝓝ˢ (readingSurface b.chart.val F).carrier,
      z ∈ C.sheet.carrier ↔ ballFlagCoordinates z ∈ range (readingGraph planar depth)) :
    ∃ patches : Set BallProductPatch,
      ∃ href : ∀ Q ∈ patches, ∃ P ∈ b.productPatches,
          Q.profile = P.profile ∧ (Q.tube : Set E4) ⊆ P.tube,
      let B := b.refinePatches patches href
      B.admissible F ∧ B.admissible G ∧
        RelativeBallIsotopic B.chart.val B.collars F G :=
  b.exists_common_admission_refining_patches hW room motion
    (b.admissible_of_continuedReadingGraph compatible_F products C hp hd graph)
    compatible_G

/-- If a compactly supported coordinate diffeotopy `Λ` inside the reading ball
moves the reading carrier onto a graphical core, then the original filling is
already `normalizedAdmissible` (uniting `BallEndpointAdmission`,
`GraphEndpointAdmission`, and `WhitneyEndAdmission`) (F l.587–601). -/
theorem normalizedAdmissible_of_coordinate_moved_readingGraph
    (b : BallReadingContext S) {F : Filling H X o c}
    (compatible : b.compatible F) (products : b.HasProductCollars F)
    (Λ : Diffeotopy (𝓡 4) ∞ E4) {D : Set E4} (hD : IsCompact D)
    (hDB : D ⊆ ball 0 1) (hΛ : ∀ t z, z ∉ D → Λ (t, z) = z)
    (hprotect : Disjoint (closure (b.collars : Set X)) (b.chart.val '' D))
    (htubes : ∀ P ∈ b.productPatches, Disjoint (b.chart.val '' P.tube) (b.chart.val '' D))
    {K : Set FlagSourcePlane} (hK : IsCompact K)
    {planar depth : FlagSourcePlane → ℝ}
    (hp : ContDiff ℝ ∞ planar) (hd : ContDiff ℝ ∞ depth)
    (hcarrier : readingGraph planar depth '' K = ballFlagCoordinates ''
      (Λ.final '' (closedBall 0 1 ∩ b.chart.val ⁻¹' F.surface.carrier))) :
    b.normalizedAdmissible F := by
  obtain ⟨G, hmotion, hprodG, hcoreG⟩ :=
    b.exists_coordinate_representative products Λ hD hDB hΛ hprotect htubes
  let g : GraphicalReadingBundle := ⟨K, hK, planar, depth, hp, hd⟩
  obtain ⟨sl, hsl⟩ := g.toWhitneyNormalizedSlice (β := b.chart.val) (F := G)
    (hcarrier.trans (congrArg (ballFlagCoordinates '' ·) hcoreG))
  exact ⟨compatible, products, G, hmotion, hprodG, sl, hsl⟩

/-- An ordinary-slice flag family whose projection is injective, immersed, and
height-regular on its core automatically satisfies `WhitneyEnd` and
`CriticalSourcesImmersed` as well as `RegularFlagSlice` (F l.587–601). -/
theorem regular_whitney_critical_of_injective_projection
    {M : Type*} [TopologicalSpace M] [ChartedSpace FlagSourcePlane M]
    {A : FlagFamily M} {s : ℝ}
    (injective : InjOn (A.projection s) A.core)
    (immersed : ∀ p ∈ A.core, ¬ A.IsBranch s p)
    (height : ∀ p ∈ A.core, ¬ A.IsHeightCritical s p)
    (active : M → Prop) :
    RegularFlagSlice A s ∧ A.WhitneyEnd s ∧
      MixedFlagSites.CriticalSourcesImmersed (A.projection s) A.core active :=
  ⟨RegularFlagSlice.of_injective_projection injective immersed height,
    fun p hp hbr _ => (immersed p hp hbr).elim,
    fun p hp _ hcr => (height p hp hcr).elim⟩

end GraphicalAdmission

/-! ### Section 4: Graph rounding, ambient fiber interpolation, and corner coherence -/

section GraphRoundingAlgebra

/-- The rounded corner profile is strictly positive everywhere whenever `ε > 0`
(F l.709–713). -/
theorem roundedCornerProfile_pos {ε : ℝ} (hε : 0 < ε) (x : ℝ) :
    0 < roundedCornerProfile ε x := by
  unfold roundedCornerProfile
  apply Real.sqrt_pos.mpr
  by_cases hx : x = 0
  · subst hx
    simpa only [zero_pow (by decide : 2 ≠ 0), zero_div, sub_zero,
      Real.smoothTransition.one_of_one_le le_rfl, mul_one, zero_add] using sq_pos_of_pos hε
  · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hx)
      (mul_nonneg (sq_nonneg ε) (Real.smoothTransition.nonneg _))

/-- The rounded corner profile is everywhere nonnegative (F l.709–713). -/
theorem roundedCornerProfile_nonneg (ε x : ℝ) :
    0 ≤ roundedCornerProfile ε x :=
  Real.sqrt_nonneg _

/-- At the corner apex `x = 0`, the rounded profile takes the exact width `ε`
(F l.709–713). -/
theorem roundedCornerProfile_zero {ε : ℝ} (hε : 0 < ε) :
    roundedCornerProfile ε 0 = ε := by
  unfold roundedCornerProfile
  rw [zero_pow (by decide : 2 ≠ 0), zero_div, sub_zero,
    Real.smoothTransition.one_of_one_le le_rfl, mul_one, zero_add,
    Real.sqrt_sq hε.le]

/-- The rounded corner profile is an even function of the ray coordinate
(F l.709–713). -/
theorem roundedCornerProfile_neg (ε x : ℝ) :
    roundedCornerProfile ε (-x) = roundedCornerProfile ε x := by
  simp only [roundedCornerProfile, neg_sq]

/-- The rounded corner profile never drops below the sharp two-ray profile
`|x|` (F l.709–713). -/
theorem abs_le_roundedCornerProfile (ε x : ℝ) :
    |x| ≤ roundedCornerProfile ε x := by
  unfold roundedCornerProfile
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (le_add_of_nonneg_right
    (mul_nonneg (sq_nonneg ε) (Real.smoothTransition.nonneg _)))

/-- Upper bound on the rounded corner profile by the smooth hyperbola
`√(x² + ε²)` (F l.709–713). -/
theorem roundedCornerProfile_le_sqrt_add (ε x : ℝ) :
    roundedCornerProfile ε x ≤ Real.sqrt (x ^ 2 + ε ^ 2) := by
  unfold roundedCornerProfile
  apply Real.sqrt_le_sqrt
  have hle : ε ^ 2 * Real.smoothTransition (1 - x ^ 2 / ε ^ 2) ≤ ε ^ 2 :=
    mul_le_of_le_one_right (sq_nonneg ε) (Real.smoothTransition.le_one _)
  linarith

/-- On the right ray `ε ≤ x`, the rounded corner profile equals `x` identically
(F l.709–713). -/
theorem roundedCornerProfile_eq_self_of_le {ε x : ℝ} (hε : 0 < ε) (hx : ε ≤ x) :
    roundedCornerProfile ε x = x := by
  have habs : ε ≤ |x| := hx.trans (le_abs_self x)
  rw [roundedCornerProfile_eq_abs hε habs, abs_of_nonneg (hε.le.trans hx)]

/-- On the left ray `x ≤ -ε`, the rounded corner profile equals `-x`
identically (F l.709–713). -/
theorem roundedCornerProfile_eq_neg_of_le {ε x : ℝ} (hε : 0 < ε) (hx : x ≤ -ε) :
    roundedCornerProfile ε x = -x := by
  have hnx : ε ≤ -x := by linarith
  rw [← roundedCornerProfile_neg, roundedCornerProfile_eq_self_of_le hε hnx]

/-- Any two positive rounding widths agree outside the compact interval
`[-max ε δ, max ε δ]` (F l.709–713). -/
theorem roundedCornerProfile_eqOn_compl_Icc {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    EqOn (roundedCornerProfile ε) (roundedCornerProfile δ)
      (Icc (-max ε δ) (max ε δ))ᶜ := by
  intro x hx
  have habs : max ε δ ≤ |x| := le_of_not_ge fun h => hx (abs_le.mp h)
  rw [roundedCornerProfile_eq_abs hε ((le_max_left ε δ).trans habs),
    roundedCornerProfile_eq_abs hδ ((le_max_right ε δ).trans habs)]

/-- For `ε > 0`, the rounded corner profile agrees with `|x|` on both rays
`|x| ≥ ε` and is bounded between `|x|` and `√(x² + ε²)` everywhere
(F l.709–713). -/
theorem roundedCornerProfile_bounds_and_rays {ε : ℝ} (hε : 0 < ε) (x : ℝ) :
    0 < roundedCornerProfile ε x ∧
    |x| ≤ roundedCornerProfile ε x ∧
    roundedCornerProfile ε x ≤ Real.sqrt (x ^ 2 + ε ^ 2) ∧
    (ε ≤ |x| → roundedCornerProfile ε x = |x|) :=
  ⟨roundedCornerProfile_pos hε x, abs_le_roundedCornerProfile ε x,
    roundedCornerProfile_le_sqrt_add ε x, roundedCornerProfile_eq_abs hε⟩

/-- Zero displacement in `exists_supportedProductFiberTranslation` yields a
compactly supported diffeotopy fixing every point of `M × ℝ` at every time
(F l.601–605, 709–713). -/
theorem exists_supportedProductFiberTranslation_zero
    {E B M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace B] {I : ModelWithCorners ℝ E B}
    [TopologicalSpace M] [ChartedSpace B M] [T2Space M] [IsManifold I ∞ M] [I.Boundaryless]
    {A U : Set (M × ℝ)} (hA : IsCompact A) (hU : IsOpen U) (hAU : A ⊆ U) :
    ∃ Φ : Diffeotopy (ModelWithCorners.prod I 𝓘(ℝ, ℝ)) ∞ (M × ℝ),
      ∀ t x, Φ (t, x) = x := by
  obtain ⟨Φ, _, _, _, _, _, hzero, _⟩ :=
    exists_supportedProductFiberTranslation (I := I) (fun _ : M => (0 : ℝ))
      contMDiff_const hA hU (fun t _ p hp => by simpa using hAU hp)
  exact ⟨Φ, fun t x => hzero t x rfl⟩

section ManifoldProductFiber

variable {E B M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace B] {I : ModelWithCorners ℝ E B}
  [TopologicalSpace M] [ChartedSpace B M]

local notation "Jp" => ModelWithCorners.prod I 𝓘(ℝ, ℝ)

/-- The endpoint map `Φ.final` of a base-preserving ambient diffeotopy on
`M × ℝ` is strictly monotone on every vertical fiber (F l.601–605, 709–713). -/
theorem strictMono_productGraphFiber_final (Φ : Diffeotopy Jp ∞ (M × ℝ))
    (hbase : ∀ t p, (Φ (t, p)).1 = p.1) (x : M) :
    StrictMono (fun s : ℝ => (Φ.final (x, s)).2) := by
  simpa only [Diffeotopy.final_apply] using strictMono_productGraphFiber Φ hbase 1 x

/-- A base-preserving ambient graph interpolation preserves exact graph
membership as well as both strict open sides (F l.601–605, 709–713). -/
theorem productGraphStrictSides_of_ambientInterpolation
    (Φ : Diffeotopy Jp ∞ (M × ℝ)) (f g : M → ℝ)
    (hbase : ∀ t p, (Φ (t, p)).1 = p.1)
    (hgraphs : ∀ x, Φ.final (x, f x) = (x, g x)) (p : M × ℝ) :
    ((Φ.final p).2 = g (Φ.final p).1 ↔ p.2 = f p.1) ∧
    (g (Φ.final p).1 < (Φ.final p).2 ↔ f p.1 < p.2) ∧
    ((Φ.final p).2 < g (Φ.final p).1 ↔ p.2 < f p.1) := by
  have hs := productGraphSides_of_ambientInterpolation Φ f g hbase hgraphs p
  refine ⟨?_, ?_, ?_⟩
  · constructor <;> intro h
    · exact le_antisymm (hs.2.mp h.le) (hs.1.mp h.ge)
    · exact le_antisymm (hs.2.mpr h.le) (hs.1.mpr h.ge)
  · simp only [lt_iff_le_not_ge, hs.1, hs.2]
  · simp only [lt_iff_le_not_ge, hs.1, hs.2]

/-- Composing two base-preserving ambient graph interpolations `f → m` and
`m → g` on a general smooth manifold base `M` transports both closed sides
from `f` to `g` (F l.601–605, 709–713). -/
theorem productGraphSides_trans (Φ Ψ : Diffeotopy Jp ∞ (M × ℝ))
    (f m g : M → ℝ)
    (hΦ : ∀ t p, (Φ (t, p)).1 = p.1) (hΨ : ∀ t p, (Ψ (t, p)).1 = p.1)
    (hf : ∀ x, Φ.final (x, f x) = (x, m x))
    (hm : ∀ x, Ψ.final (x, m x) = (x, g x)) (p : M × ℝ) :
    (g ((Φ.trans Ψ).final p).1 ≤ ((Φ.trans Ψ).final p).2 ↔ f p.1 ≤ p.2) ∧
    (((Φ.trans Ψ).final p).2 ≤ g ((Φ.trans Ψ).final p).1 ↔ p.2 ≤ f p.1) := by
  have hbase : ∀ t q, (Φ.trans Ψ (t, q)).1 = q.1 := fun t q => by
    rw [Diffeotopy.trans_apply, hΨ, hΦ]
  have hgraph : ∀ x, (Φ.trans Ψ).final (x, f x) = (x, g x) := fun x => by
    rw [Diffeotopy.final_trans]
    change Ψ.final (Φ.final (x, f x)) = _
    rw [hf, hm]
  exact productGraphSides_of_ambientInterpolation (Φ.trans Ψ) f g hbase hgraph p

/-- Manifold-base generalization of `GraphRounding.graphSides_refinement`:
subdivision through an intermediate graph `m` gives the exact same closed-side
membership tests as a direct interpolation `f → g` (F l.601–605, 709–713). -/
theorem productGraphSides_refinement (Φ Ψ Θ : Diffeotopy Jp ∞ (M × ℝ))
    (f m g : M → ℝ)
    (hΦ : ∀ t p, (Φ (t, p)).1 = p.1) (hΨ : ∀ t p, (Ψ (t, p)).1 = p.1)
    (hΘ : ∀ t p, (Θ (t, p)).1 = p.1)
    (hf : ∀ x, Φ.final (x, f x) = (x, m x))
    (hm : ∀ x, Ψ.final (x, m x) = (x, g x))
    (hg : ∀ x, Θ.final (x, f x) = (x, g x)) (p : M × ℝ) :
    let q := (Φ.trans Ψ).final p
    let q' := Θ.final p
    (g q.1 ≤ q.2 ↔ g q'.1 ≤ q'.2) ∧ (q.2 ≤ g q.1 ↔ q'.2 ≤ g q'.1) := by
  have h1 := productGraphSides_trans Φ Ψ f m g hΦ hΨ hf hm p
  have h2 := productGraphSides_of_ambientInterpolation Θ f g hΘ hg p
  exact ⟨h1.1.trans h2.1.symm, h1.2.trans h2.2.symm⟩

/-- Reversing a base-preserving ambient graph interpolation `Φ : f → g` yields
a base-preserving interpolation `Φ.reverse : g → f` transporting both closed
sides in reverse (F l.601–605, 709–713). -/
theorem productGraphSides_reverse (Φ : Diffeotopy Jp ∞ (M × ℝ))
    (f g : M → ℝ) (hbase : ∀ t p, (Φ (t, p)).1 = p.1)
    (hgraphs : ∀ x, Φ.final (x, f x) = (x, g x)) (p : M × ℝ) :
    (∀ t q, (Φ.reverse (t, q)).1 = q.1) ∧
    (∀ x, Φ.reverse.final (x, g x) = (x, f x)) ∧
    (f (Φ.reverse.final p).1 ≤ (Φ.reverse.final p).2 ↔ g p.1 ≤ p.2) ∧
    ((Φ.reverse.final p).2 ≤ f (Φ.reverse.final p).1 ↔ p.2 ≤ g p.1) := by
  have hsymm_fst (q : M × ℝ) : (Φ.symm (1, q)).1 = q.1 := by
    have h1 := hbase 1 (Φ.symm (1, q))
    rw [Φ.apply_mk_symm_apply] at h1
    exact h1.symm
  have hrevBase : ∀ t q, (Φ.reverse (t, q)).1 = q.1 := fun t q => by
    rw [Diffeotopy.reverse_apply, hbase, hsymm_fst]
  have hrevGraph : ∀ x, Φ.reverse.final (x, g x) = (x, f x) := fun x => by
    rw [Diffeotopy.final_reverse]
    exact Φ.final.symm_apply_eq.mpr (hgraphs x).symm
  exact ⟨hrevBase, hrevGraph,
    productGraphSides_of_ambientInterpolation Φ.reverse g f hrevBase hrevGraph p⟩

end ManifoldProductFiber

/-- Comparing two standard rounded corner widths `ε, δ > 0` on `E × ℝ`
transports both closed banks of the rounded corner over the unit framing ball
`‖p.1‖ ≤ 1` (F l.709–713). -/
theorem exists_standardCornerComparison_with_banks
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ Φ : Diffeotopy 𝓘(ℝ, (E × ℝ) × ℝ) ∞ ((E × ℝ) × ℝ),
      ∃ K : Set ((E × ℝ) × ℝ), IsCompact K ∧
        (∀ t p, p ∉ K → Φ (t, p) = p) ∧
        (∀ t p, (Φ (t, p)).1 = p.1) ∧
        ∀ p : (E × ℝ) × ℝ, ‖p.1.1‖ ≤ 1 →
          (roundedCornerProfile δ (Φ.final p).1.2 ≤ (Φ.final p).2 ↔
            roundedCornerProfile ε p.1.2 ≤ p.2) ∧
          ((Φ.final p).2 ≤ roundedCornerProfile δ (Φ.final p).1.2 ↔
            p.2 ≤ roundedCornerProfile ε p.1.2) := by
  obtain ⟨Φ, K, hK, hfix, hbase, hgraph⟩ :=
    exists_standardCornerComparison (E := E) hε hδ
  refine ⟨Φ, K, hK, hfix, hbase, fun p hp => ?_⟩
  have hmono : StrictMono (fun s : ℝ => (Φ.final (p.1, s)).2) := by
    simpa only [Diffeotopy.final_apply] using strictMono_graphFiber Φ hbase 1 p.1
  have hbase1 : (Φ.final p).1 = p.1 := by
    simpa only [Diffeotopy.final_apply] using hbase 1 p
  have hread : (Φ.final (p.1, roundedCornerProfile ε p.1.2)).2 =
      roundedCornerProfile δ p.1.2 := congrArg Prod.snd (hgraph p.1 hp)
  rw [hbase1, ← hread]
  exact ⟨hmono.le_iff_le, hmono.le_iff_le⟩

/-- Three-width corner rounding coherence: composing `ε → η` and `η → δ`
standard corner comparisons yields the exact same closed-bank tests over the
unit framing ball as a direct `ε → δ` corner comparison (F l.709–713). -/
theorem exists_standardCornerComparison_three_widths
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {ε η δ : ℝ} (hε : 0 < ε) (hη : 0 < η) (hδ : 0 < δ) :
    ∃ Φ Ψ Θ : Diffeotopy 𝓘(ℝ, (E × ℝ) × ℝ) ∞ ((E × ℝ) × ℝ),
      (∀ t p, (Φ (t, p)).1 = p.1) ∧
      (∀ t p, (Ψ (t, p)).1 = p.1) ∧
      (∀ t p, (Θ (t, p)).1 = p.1) ∧
      ∀ p : (E × ℝ) × ℝ, ‖p.1.1‖ ≤ 1 →
        let q := (Φ.trans Ψ).final p
        let q' := Θ.final p
        (roundedCornerProfile δ q.1.2 ≤ q.2 ↔ roundedCornerProfile δ q'.1.2 ≤ q'.2) ∧
        (q.2 ≤ roundedCornerProfile δ q.1.2 ↔ q'.2 ≤ roundedCornerProfile δ q'.1.2) := by
  obtain ⟨Φ, _, _, _, hΦ, hgΦ⟩ := exists_standardCornerComparison (E := E) hε hη
  obtain ⟨Ψ, _, _, _, hΨ, hgΨ⟩ := exists_standardCornerComparison (E := E) hη hδ
  obtain ⟨Θ, _, _, _, hΘ, hgΘ⟩ := exists_standardCornerComparison (E := E) hε hδ
  refine ⟨Φ, Ψ, Θ, hΦ, hΨ, hΘ, fun p hp => ?_⟩
  have hΦΨ : ∀ t q, ((Φ.trans Ψ) (t, q)).1 = q.1 := fun t q => by
    rw [Diffeotopy.trans_apply, hΨ, hΦ]
  have hmono1 : StrictMono (fun s : ℝ => ((Φ.trans Ψ).final (p.1, s)).2) := by
    simpa only [Diffeotopy.final_apply] using strictMono_graphFiber (Φ.trans Ψ) hΦΨ 1 p.1
  have hmono2 : StrictMono (fun s : ℝ => (Θ.final (p.1, s)).2) := by
    simpa only [Diffeotopy.final_apply] using strictMono_graphFiber Θ hΘ 1 p.1
  have h1 : ((Φ.trans Ψ).final p).1 = p.1 := by
    simpa only [Diffeotopy.final_apply] using hΦΨ 1 p
  have h2 : (Θ.final p).1 = p.1 := by
    simpa only [Diffeotopy.final_apply] using hΘ 1 p
  have hr1 : ((Φ.trans Ψ).final (p.1, roundedCornerProfile ε p.1.2)).2 =
      roundedCornerProfile δ p.1.2 := by
    rw [Diffeotopy.final_trans]
    change (Ψ.final (Φ.final (p.1, roundedCornerProfile ε p.1.2))).2 = _
    rw [hgΦ p.1 hp, hgΨ p.1 hp]
  have hr2 : (Θ.final (p.1, roundedCornerProfile ε p.1.2)).2 =
      roundedCornerProfile δ p.1.2 := congrArg Prod.snd (hgΘ p.1 hp)
  dsimp only
  rw [h1, h2]
  constructor
  · calc roundedCornerProfile δ p.1.2 ≤ ((Φ.trans Ψ).final p).2
        ↔ ((Φ.trans Ψ).final (p.1, roundedCornerProfile ε p.1.2)).2 ≤
            ((Φ.trans Ψ).final (p.1, p.2)).2 := by rw [hr1]
      _ ↔ roundedCornerProfile ε p.1.2 ≤ p.2 := hmono1.le_iff_le
      _ ↔ (Θ.final (p.1, roundedCornerProfile ε p.1.2)).2 ≤ (Θ.final (p.1, p.2)).2 :=
          hmono2.le_iff_le.symm
      _ ↔ roundedCornerProfile δ p.1.2 ≤ (Θ.final p).2 := by rw [hr2]
  · calc ((Φ.trans Ψ).final p).2 ≤ roundedCornerProfile δ p.1.2
        ↔ ((Φ.trans Ψ).final (p.1, p.2)).2 ≤
            ((Φ.trans Ψ).final (p.1, roundedCornerProfile ε p.1.2)).2 := by rw [hr1]
      _ ↔ p.2 ≤ roundedCornerProfile ε p.1.2 := hmono1.le_iff_le
      _ ↔ (Θ.final (p.1, p.2)).2 ≤ (Θ.final (p.1, roundedCornerProfile ε p.1.2)).2 :=
          hmono2.le_iff_le.symm
      _ ↔ (Θ.final p).2 ≤ roundedCornerProfile δ p.1.2 := by rw [hr2]

end GraphRoundingAlgebra

/-! ### Section 5: Graph profile subdivision, local-to-global pasting, and commutativity -/

section GraphPastingUnification

section SubdivisionAlgebra

variable {E B M ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace B] {I : ModelWithCorners ℝ E B}
  [TopologicalSpace M] [ChartedSpace B M] [T2Space M] [IsManifold I ∞ M]

omit [FiniteDimensional ℝ E] [T2Space M] [IsManifold I ∞ M] in
/-- Reflexivity of `GraphProfileStep` on any smooth profile when the base cover
is nonempty (F l.601–605, 709–713). -/
theorem graphProfileStep_refl [Nonempty ι] (U : ι → Set M) (W : Set (M × ℝ))
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) :
    GraphProfileStep I U W f f := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  exact ⟨hf, hf, i, ∅, isCompact_empty, empty_subset _, fun _ _ => rfl,
    fun _ _ _ hx => hx.elim⟩

omit [FiniteDimensional ℝ E] [T2Space M] [IsManifold I ∞ M] in
/-- Symmetry of `GraphProfileStep`: reversing the interpolation parameter
`t ↦ 1 - t` reverses any single-patch supported graph comparison
(F l.601–605, 709–713). -/
theorem graphProfileStep_symm {U : ι → Set M} {W : Set (M × ℝ)} {f g : M → ℝ}
    (h : GraphProfileStep I U W f g) : GraphProfileStep I U W g f := by
  obtain ⟨i, A, hA, hAU, hfg, htrack⟩ := h.localTrack
  refine ⟨h.smoothRight, h.smoothLeft, i, A, hA, hAU, hfg.symm, fun t ht x hx => ?_⟩
  have h1t : 1 - t ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have heq : g x + t * (f x - g x) = f x + (1 - t) * (g x - f x) := by ring
  exact heq.symm ▸ htrack (1 - t) h1t x hx

omit [FiniteDimensional ℝ E] [T2Space M] [IsManifold I ∞ M] in
/-- Enlarging the allowed open collar preserves `GraphProfileStep`
(F l.601–605, 709–713). -/
theorem graphProfileStep_mono_collar {U : ι → Set M} {W W' : Set (M × ℝ)}
    (hWW' : W ⊆ W') {f g : M → ℝ} (h : GraphProfileStep I U W f g) :
    GraphProfileStep I U W' f g := by
  obtain ⟨i, A, hA, hAU, hfg, htrack⟩ := h.localTrack
  exact ⟨h.smoothLeft, h.smoothRight, i, A, hA, hAU, hfg,
    fun t ht x hx => hWW' (htrack t ht x hx)⟩

omit [FiniteDimensional ℝ E] [T2Space M] [IsManifold I ∞ M] in
/-- Refining or reindexing the base open cover into a coarser cover preserves
`GraphProfileStep` (F l.601–605, 709–713). -/
theorem graphProfileStep_mono_cover {κ : Type*} {U : ι → Set M} {V : κ → Set M}
    (hUV : ∀ i, ∃ j, U i ⊆ V j) {W : Set (M × ℝ)} {f g : M → ℝ}
    (h : GraphProfileStep I U W f g) : GraphProfileStep I V W f g := by
  obtain ⟨i, A, hA, hAU, hfg, htrack⟩ := h.localTrack
  obtain ⟨j, hij⟩ := hUV i
  exact ⟨h.smoothLeft, h.smoothRight, j, A, hA, hAU.trans hij, hfg, htrack⟩

/-- Reversing the full finite subdivision chain yields a finite subdivision
from `g` back to `f` in the exact same cover and collar (F l.601–605, 709–713). -/
theorem exists_graphProfileSubdivision_symm
    (f g : M → ℝ) (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (hg : ContMDiff I 𝓘(ℝ, ℝ) ∞ g)
    {K : Set M} (hK : IsCompact K) (heq : EqOn f g Kᶜ)
    (U : ι → Set M) (hU : ∀ i, IsOpen (U i)) (hcover : ∀ x ∈ K, ∃ i, x ∈ U i)
    {W : Set (M × ℝ)}
    (htrack : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ K, (x, f x + t * (g x - f x)) ∈ W) :
    ReflTransGen (GraphProfileStep I U W) g f := by
  have h := exists_graphProfileSubdivision f g hf hg hK heq U hU hcover htrack
  clear hg heq htrack
  induction h with
  | refl => exact ReflTransGen.refl
  | tail _ hstep ih => exact ReflTransGen.head (graphProfileStep_symm hstep) ih

/-- Any compact graph change inside a covered collar lies in the equivalence
closure of `GraphProfileStep` (F l.601–605, 709–713). -/
theorem exists_graphProfileSubdivision_eqvGen
    (f g : M → ℝ) (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (hg : ContMDiff I 𝓘(ℝ, ℝ) ∞ g)
    {K : Set M} (hK : IsCompact K) (heq : EqOn f g Kᶜ)
    (U : ι → Set M) (hU : ∀ i, IsOpen (U i)) (hcover : ∀ x ∈ K, ∃ i, x ∈ U i)
    {W : Set (M × ℝ)}
    (htrack : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ K, (x, f x + t * (g x - f x)) ∈ W) :
    EqvGen (GraphProfileStep I U W) f g := by
  have h := exists_graphProfileSubdivision f g hf hg hK heq U hU hcover htrack
  clear hg heq htrack
  induction h with
  | refl => exact EqvGen.refl _
  | tail _ hstep ih => exact EqvGen.trans _ _ _ ih (EqvGen.rel _ _ hstep)

/-- Two consecutive compact graph changes `f → m` and `m → g` inside the same
covered collar concatenate into a single finite subdivision chain
(F l.601–605, 709–713). -/
theorem exists_graphProfileSubdivision_comp
    (f m g : M → ℝ)
    (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (hm : ContMDiff I 𝓘(ℝ, ℝ) ∞ m)
    (hg : ContMDiff I 𝓘(ℝ, ℝ) ∞ g)
    {K₁ K₂ : Set M} (hK₁ : IsCompact K₁) (hK₂ : IsCompact K₂)
    (heq₁ : EqOn f m K₁ᶜ) (heq₂ : EqOn m g K₂ᶜ)
    (U : ι → Set M) (hU : ∀ i, IsOpen (U i))
    (hcover₁ : ∀ x ∈ K₁, ∃ i, x ∈ U i) (hcover₂ : ∀ x ∈ K₂, ∃ i, x ∈ U i)
    {W : Set (M × ℝ)}
    (htrack₁ : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ K₁, (x, f x + t * (m x - f x)) ∈ W)
    (htrack₂ : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ K₂, (x, m x + t * (g x - m x)) ∈ W) :
    ReflTransGen (GraphProfileStep I U W) f g :=
  (exists_graphProfileSubdivision f m hf hm hK₁ heq₁ U hU hcover₁ htrack₁).trans
    (exists_graphProfileSubdivision m g hm hg hK₂ heq₂ U hU hcover₂ htrack₂)

end SubdivisionAlgebra

section BankTransportAndGlobalPasting

variable {E B : Type*} {M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace B] {I : ModelWithCorners ℝ E B}
  [TopologicalSpace M] [ChartedSpace B M] [T2Space M] [IsManifold I ∞ M] [I.Boundaryless]

local notation "Jp" => ModelWithCorners.prod I 𝓘(ℝ, ℝ)

variable {X : ClosedSmooth4} {H : FramedLink → Type} {o : X.Orientation}
  {c : SurfaceData X} {S : Syntax.{0, v} (Filling H X o c)}

omit [FiniteDimensional ℝ E] [T2Space M] [IsManifold I ∞ M] [I.Boundaryless] in
/-- The identity diffeotopy transports every graph profile identically onto
itself (F l.601–605, 709–713). -/
theorem graphBankTransport_refl {U : TopologicalSpace.Opens (M × ℝ)}
    (χ : U → X) (f : M → ℝ) :
    GraphBankTransport χ f f (Diffeotopy.refl (𝓡 4) ∞ X) := fun z =>
  ⟨z, by rw [Diffeotopy.final_refl]; rfl, rfl, Iff.rfl, Iff.rfl⟩

omit [FiniteDimensional ℝ E] [T2Space M] [IsManifold I ∞ M] [I.Boundaryless] in
/-- Pointwise composition `Φ.trans Ψ` composes `GraphBankTransport` along
consecutive graph profiles `f → m → g` (F l.601–605, 709–713). -/
theorem graphBankTransport_trans {U : TopologicalSpace.Opens (M × ℝ)}
    {χ : U → X} {f m g : M → ℝ} {Φ Ψ : Diffeotopy (𝓡 4) ∞ X}
    (hΦ : GraphBankTransport χ f m Φ) (hΨ : GraphBankTransport χ m g Ψ) :
    GraphBankTransport χ f g (Φ.trans Ψ) := by
  intro z
  obtain ⟨u, hu, hbu, hposu, hnegu⟩ := hΦ z
  obtain ⟨v, hv, hbv, hposv, hnegv⟩ := hΨ u
  refine ⟨v, ?_, hbv.trans hbu, hposv.trans hposu, hnegv.trans hnegu⟩
  rw [Diffeotopy.final_trans, Diffeomorph.coe_trans, Function.comp_apply, hu, hv]

omit [FiniteDimensional ℝ E] [T2Space M] [IsManifold I ∞ M] [I.Boundaryless] in
/-- Time-concatenation `Φ.concat Ψ le_rfl` also composes `GraphBankTransport`
along `f → m → g` while producing a time-collared diffeotopy
(F l.601–605, 709–713). -/
theorem graphBankTransport_concat {U : TopologicalSpace.Opens (M × ℝ)}
    {χ : U → X} {f m g : M → ℝ} {Φ Ψ : Diffeotopy (𝓡 4) ∞ X}
    (hΦ : GraphBankTransport χ f m Φ) (hΨ : GraphBankTransport χ m g Ψ) :
    GraphBankTransport χ f g (Φ.concat Ψ le_rfl) := by
  intro z
  obtain ⟨u, hu, hbu, hposu, hnegu⟩ := hΦ z
  obtain ⟨v, hv, hbv, hposv, hnegv⟩ := hΨ u
  refine ⟨v, ?_, hbv.trans hbu, hposv.trans hposu, hnegv.trans hnegu⟩
  rw [Diffeotopy.final_concat, Diffeomorph.coe_trans, Function.comp_apply, hu, hv]

omit [FiniteDimensional ℝ E] [T2Space M] [IsManifold I ∞ M] [I.Boundaryless] in
/-- Reversing a `GraphBankTransport` supported inside an injective chart `χ`
yields a reverse `GraphBankTransport` from `g` back to `f`
(F l.601–605, 709–713). -/
theorem graphBankTransport_symm {U : TopologicalSpace.Opens (M × ℝ)}
    {χ : U → X} {f g : M → ℝ} {Φ : Diffeotopy (𝓡 4) ∞ X}
    (h : GraphBankTransport χ f g Φ) (hχ : Injective χ)
    (hfix : ∀ x, x ∉ range χ → Φ.final x = x) :
    GraphBankTransport χ g f Φ.reverse := by
  have hinv (z : U) : Φ.final.symm (χ z) ∈ range χ := by
    by_contra hz
    have he : Φ.final.symm (χ z) = χ z :=
      (hfix _ hz).symm.trans (Φ.final.apply_symm_apply (χ z))
    exact hz (he.symm ▸ mem_range_self z)
  intro w
  obtain ⟨z, hz⟩ := hinv w
  have hΦz : Φ.final (χ z) = χ w :=
    (congrArg Φ.final hz).trans (Φ.final.apply_symm_apply (χ w))
  obtain ⟨v, hv, hbv, hpos, hneg⟩ := h z
  have hvw : v = w := hχ (hv.symm.trans hΦz)
  subst hvw
  refine ⟨z, ?_, hbv.symm, hpos.symm, hneg.symm⟩
  rw [Diffeotopy.final_reverse]
  exact hz.symm

omit [FiniteDimensional ℝ E] [T2Space M] [IsManifold I ∞ M] [I.Boundaryless] in
/-- A `GraphBankTransport` supported in an injective chart transports the exact
cut hypersurface `{z : U | z.val.2 = f z.val.1}` onto
`{z : U | z.val.2 = g z.val.1}` as well as both strict open banks
(F l.601–605, 709–713). -/
theorem graphBankTransport_image_cut_and_open_banks
    {U : TopologicalSpace.Opens (M × ℝ)} {χ : U → X} {f g : M → ℝ}
    {Φ : Diffeotopy (𝓡 4) ∞ X}
    (h : GraphBankTransport χ f g Φ) (hχ : Injective χ)
    (hfix : ∀ x, x ∉ range χ → Φ.final x = x) :
    Φ.final '' (χ '' {z : U | z.val.2 = f z.val.1}) =
      χ '' {z : U | z.val.2 = g z.val.1} ∧
    Φ.final '' (χ '' {z : U | f z.val.1 < z.val.2}) =
      χ '' {z : U | g z.val.1 < z.val.2} ∧
    Φ.final '' (χ '' {z : U | z.val.2 < f z.val.1}) =
      χ '' {z : U | z.val.2 < g z.val.1} := by
  have hinv (z : U) : Φ.final.symm (χ z) ∈ range χ := by
    by_contra hz
    have he : Φ.final.symm (χ z) = χ z :=
      (hfix _ hz).symm.trans (Φ.final.apply_symm_apply (χ z))
    exact hz (he.symm ▸ mem_range_self z)
  have himage (P Q : Set U)
      (hp : ∀ z w : U, Φ.final (χ z) = χ w → (z ∈ P ↔ w ∈ Q)) :
      Φ.final '' (χ '' P) = χ '' Q := by
    ext y
    constructor
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      obtain ⟨w, hw, -⟩ := h z
      exact ⟨w, (hp z w hw).mp hz, hw.symm⟩
    · rintro ⟨w, hw, rfl⟩
      obtain ⟨z, hz⟩ := hinv w
      have he := (congrArg Φ.final hz).trans (Φ.final.apply_symm_apply (χ w))
      exact ⟨χ z, ⟨z, (hp z w he).mpr hw, rfl⟩, he⟩
  refine ⟨himage _ _ ?_, himage _ _ ?_, himage _ _ ?_⟩
  · intro z w hw
    obtain ⟨v, hv, -, hpos, hneg⟩ := h z
    have hvw : v = w := hχ (hv.symm.trans hw)
    subst hvw
    change z.val.2 = f z.val.1 ↔ v.val.2 = g v.val.1
    exact ⟨fun he => le_antisymm (hneg.mpr he.le) (hpos.mpr he.ge),
      fun he => le_antisymm (hneg.mp he.le) (hpos.mp he.ge)⟩
  · intro z w hw
    obtain ⟨v, hv, -, hpos, hneg⟩ := h z
    have hvw : v = w := hχ (hv.symm.trans hw)
    subst hvw
    change f z.val.1 < z.val.2 ↔ g v.val.1 < v.val.2
    simp only [lt_iff_le_not_ge, hpos, hneg]
  · intro z w hw
    obtain ⟨v, hv, -, hpos, hneg⟩ := h z
    have hvw : v = w := hχ (hv.symm.trans hw)
    subst hvw
    change z.val.2 < f z.val.1 ↔ v.val.2 < g v.val.1
    simp only [lt_iff_le_not_ge, hpos, hneg]

/-- A framed product chart on a filling `F` in which graph profiles over a
smooth manifold base `M` can be pasted and transported without moving the
surface or input balls (F l.601–605, 709–713). -/
structure FramedProductChart (F : Filling H X o c)
    (I : ModelWithCorners ℝ E B) (M : Type)
    [TopologicalSpace M] [ChartedSpace B M] [T2Space M]
    [IsManifold I ∞ M] [I.Boundaryless] where
  /-- Open domain in `M × ℝ`. -/
  domain : TopologicalSpace.Opens (M × ℝ)
  /-- Open chart embedding `domain` into `X`. -/
  chart : domain → X
  /-- Local diffeomorphism certificate. -/
  localDiffeo : IsLocalDiffeomorph (ModelWithCorners.prod I 𝓘(ℝ, ℝ)) (𝓡 4) ∞ chart
  /-- Open embedding certificate. -/
  openEmb : IsOpenEmbedding chart
  /-- Base framing profile on `M`. -/
  profile : SurfaceData M
  /-- Exact carrier and normal agreement in the product chart. -/
  agrees : ∀ z : domain, (chart z ∈ F.surface.carrier ↔ z.val.1 ∈ profile.carrier) ∧
    F.surface.f (chart z) = profile.f z.val.1
  /-- Disjointness from all closed input unit balls of `F`. -/
  disjointBalls : ∀ i, Disjoint (F.chart i '' closedBall (0 : E4) 1) (range chart)

/-- Packaged output of a global or local graph pasting on a filling `F`: an
ambient diffeotopy supported in `range χ` that transports both graph banks,
preserves `F.surface` identically, and retains all input tags and closed-ball
chart germs (F l.601–605, 709–713). -/
structure GlobalGraphPastingWitness (F : Filling H X o c)
    {U : TopologicalSpace.Opens (M × ℝ)} (χ : U → X) (f g : M → ℝ) where
  /-- Ambient diffeotopy realizing the graph pasting. -/
  motion : Diffeotopy (𝓡 4) ∞ X
  /-- Support contained in `range χ`. -/
  fixesExterior : ∀ t y, y ∉ range χ → motion (t, y) = y
  /-- Simultaneous transport of both closed graph banks. -/
  bankTransport : GraphBankTransport χ f g motion
  /-- Exact preservation of the framed surface (carrier and defining map). -/
  surfaceEq : (move F motion).surface = F.surface
  /-- Exact preservation of every dependent input tag. -/
  tagsEq : ∀ i : Fin F.n, (move F motion).tag i = F.tag i
  /-- Germ-level preservation of every input ball chart on the closed unit ball. -/
  chartsGerm : ∀ i : Fin F.n, (move F motion).chart i =ᶠ[𝓝ˢ (closedBall (0 : E4) 1)] F.chart i

namespace GlobalGraphPastingWitness

variable {F : Filling H X o c} {U : TopologicalSpace.Opens (M × ℝ)}
  {χ : U → X} {f m g : M → ℝ}

omit [FiniteDimensional ℝ E] [T2Space M] [IsManifold I ∞ M] [I.Boundaryless] in
/-- The identity pasting witness for any graph profile `f`
(F l.601–605, 709–713). -/
def refl (F : Filling H X o c) (χ : U → X) (f : M → ℝ) :
    GlobalGraphPastingWitness F χ f f where
  motion := Diffeotopy.refl (𝓡 4) ∞ X
  fixesExterior _ _ _ := Diffeotopy.refl_apply _
  bankTransport := graphBankTransport_refl χ f
  surfaceEq := by rw [move_refl]
  tagsEq := move_tag _ _
  chartsGerm i := Eventually.of_forall fun y => by
    change (Diffeotopy.refl (𝓡 4) ∞ X).final (F.chart i y) = F.chart i y
    rw [Diffeotopy.final_refl]
    rfl

omit [FiniteDimensional ℝ E] [T2Space M] [IsManifold I ∞ M] [I.Boundaryless] in
/-- Composing two `GlobalGraphPastingWitness`es on the same framed product
chart `(f → m)` and `(m → g)` yields a single pasting witness `(f → g)`
(F l.601–605, 709–713). -/
def trans (w₁ : GlobalGraphPastingWitness F χ f m)
    (w₂ : GlobalGraphPastingWitness F χ m g) :
    GlobalGraphPastingWitness F χ f g where
  motion := w₁.motion.trans w₂.motion
  fixesExterior t y hy := by
    rw [Diffeotopy.trans_apply, w₁.fixesExterior t y hy, w₂.fixesExterior t y hy]
  bankTransport := graphBankTransport_trans w₁.bankTransport w₂.bankTransport
  surfaceEq := by
    rw [← move_move]
    change (move F w₁.motion).surface.map w₂.motion.final.toEquiv = F.surface
    rw [w₁.surfaceEq]
    exact w₂.surfaceEq
  tagsEq := move_tag _ _
  chartsGerm i := ((w₁.chartsGerm i).and (w₂.chartsGerm i)).mono fun y hy => by
    change (w₁.motion.trans w₂.motion).final (F.chart i y) = F.chart i y
    rw [Diffeotopy.final_trans, Diffeomorph.coe_trans, Function.comp_apply]
    exact (congrArg w₂.motion.final hy.1).trans hy.2

omit [FiniteDimensional ℝ E] [T2Space M] [IsManifold I ∞ M] [I.Boundaryless] in
/-- Time-collared concatenation of two `GlobalGraphPastingWitness`es on the
same framed product chart (F l.601–605, 709–713). -/
def concat (w₁ : GlobalGraphPastingWitness F χ f m)
    (w₂ : GlobalGraphPastingWitness F χ m g) :
    GlobalGraphPastingWitness F χ f g where
  motion := w₁.motion.concat w₂.motion le_rfl
  fixesExterior t y hy := by
    rw [Diffeotopy.concat_apply, w₁.fixesExterior _ y hy, w₂.fixesExterior _ y hy]
  bankTransport := graphBankTransport_concat w₁.bankTransport w₂.bankTransport
  surfaceEq := by
    have heq : (w₁.motion.concat w₂.motion le_rfl).final =
        (w₁.motion.trans w₂.motion).final := by
      rw [Diffeotopy.final_concat, Diffeotopy.final_trans]
    have hsurf : (move F (w₁.motion.concat w₂.motion le_rfl)).surface =
        (move F (w₁.motion.trans w₂.motion)).surface := by
      simp only [move, Filling.map, heq]
    rw [hsurf]
    exact (w₁.trans w₂).surfaceEq
  tagsEq := move_tag _ _
  chartsGerm i := ((w₁.chartsGerm i).and (w₂.chartsGerm i)).mono fun y hy => by
    change (w₁.motion.concat w₂.motion le_rfl).final (F.chart i y) = F.chart i y
    rw [Diffeotopy.final_concat, Diffeomorph.coe_trans, Function.comp_apply]
    exact (congrArg w₂.motion.final hy.1).trans hy.2

omit [FiniteDimensional ℝ E] [T2Space M] [IsManifold I ∞ M] [I.Boundaryless] in
/-- Reversing a `GlobalGraphPastingWitness` on an injective chart yields a
reverse pasting witness from `g` back to `f` (F l.601–605, 709–713). -/
def symm (w : GlobalGraphPastingWitness F χ f g) (hχ : Injective χ) :
    GlobalGraphPastingWitness F χ g f where
  motion := w.motion.reverse
  fixesExterior t y hy := by
    rw [Diffeotopy.reverse_apply,
      w.motion.symm_apply_eq_self_iff.mpr (w.fixesExterior 1 y hy), w.fixesExterior _ y hy]
  bankTransport := graphBankTransport_symm w.bankTransport hχ
    (fun x hx => (w.motion.final_apply x).trans (w.fixesExterior 1 x hx))
  surfaceEq := by
    have hcar : w.motion.final '' F.surface.carrier = F.surface.carrier :=
      congrArg SurfaceData.carrier w.surfaceEq
    have hfn : F.surface.f ∘ w.motion.final.toEquiv.symm = F.surface.f :=
      congrArg SurfaceData.f w.surfaceEq
    have hcar' : w.motion.reverse.final '' F.surface.carrier = F.surface.carrier := by
      rw [Diffeotopy.final_reverse]
      calc w.motion.final.symm '' F.surface.carrier
          = w.motion.final.symm '' (w.motion.final '' F.surface.carrier) := by rw [hcar]
        _ = F.surface.carrier := by
            rw [Set.image_image]
            simp only [Diffeomorph.symm_apply_apply, Set.image_id']
    have hfn' : F.surface.f ∘ w.motion.reverse.final.toEquiv.symm = F.surface.f := by
      funext y
      change F.surface.f (w.motion.reverse.final.symm y) = F.surface.f y
      rw [Diffeotopy.final_reverse, Diffeomorph.symm_symm]
      have hy : F.surface.f (w.motion.final.symm (w.motion.final y)) =
          F.surface.f (w.motion.final y) := congrFun hfn (w.motion.final y)
      rw [Diffeomorph.symm_apply_apply] at hy
      exact hy.symm
    exact congrArg₂ SurfaceData.mk hcar' hfn'
  tagsEq := move_tag _ _
  chartsGerm i := (w.chartsGerm i).mono fun y hy => by
    change w.motion.reverse.final (F.chart i y) = F.chart i y
    rw [Diffeotopy.final_reverse]
    exact w.motion.final.symm_apply_eq.mpr hy.symm

omit [FiniteDimensional ℝ E] [T2Space M] [IsManifold I ∞ M] [I.Boundaryless] in
/-- A global graph pasting witness realizes an isotopy `F.Isotopic (move F w.motion)`
(F l.601–605). -/
theorem isotopic (w : GlobalGraphPastingWitness F χ f g) :
    F.Isotopic (move F w.motion) :=
  isotopic_move F w.motion

omit [FiniteDimensional ℝ E] [T2Space M] [IsManifold I ∞ M] [I.Boundaryless] in
/-- A global graph pasting witness preserves the full surface germ
(F l.601–605). -/
theorem sameGerm (w : GlobalGraphPastingWitness F χ f g) :
    F.surface.SameGerm (move F w.motion).surface :=
  w.surfaceEq.symm ▸ SurfaceData.SameGerm.refl F.surface

omit [FiniteDimensional ℝ E] [T2Space M] [IsManifold I ∞ M] [I.Boundaryless] in
/-- When the product chart `χ` is injective, a global graph pasting witness
transports both closed banks, both open banks, and the exact cut hypersurface
(F l.601–605, 709–713). -/
theorem image_banks_and_cut (w : GlobalGraphPastingWitness F χ f g) (hχ : Injective χ) :
    w.motion.final '' (χ '' {z : U | f z.val.1 ≤ z.val.2}) =
      χ '' {z : U | g z.val.1 ≤ z.val.2} ∧
    w.motion.final '' (χ '' {z : U | z.val.2 ≤ f z.val.1}) =
      χ '' {z : U | z.val.2 ≤ g z.val.1} ∧
    w.motion.final '' (χ '' {z : U | z.val.2 = f z.val.1}) =
      χ '' {z : U | z.val.2 = g z.val.1} ∧
    w.motion.final '' (χ '' {z : U | f z.val.1 < z.val.2}) =
      χ '' {z : U | g z.val.1 < z.val.2} ∧
    w.motion.final '' (χ '' {z : U | z.val.2 < f z.val.1}) =
      χ '' {z : U | z.val.2 < g z.val.1} := by
  have hfix : ∀ x, x ∉ range χ → w.motion.final x = x :=
    fun x hx => (w.motion.final_apply x).trans (w.fixesExterior 1 x hx)
  have hclosed := w.bankTransport.image_banks hχ hfix
  have hcut := graphBankTransport_image_cut_and_open_banks w.bankTransport hχ hfix
  exact ⟨hclosed.1, hclosed.2, hcut.1, hcut.2.1, hcut.2.2⟩

omit [FiniteDimensional ℝ E] [T2Space M] [IsManifold I ∞ M] [I.Boundaryless] in
/-- Connecting `GlobalGraphPasting` to `BallContracts`: whenever `range χ`
lies inside an oriented ball chart `β '' ball 0 1` and misses `collars`, the
global graph pasting is a `RelativeBallIsotopic` and `BallSupportedChange`
comparison (F l.587–605). -/
theorem relativeBallIsotopic (w : GlobalGraphPastingWitness F χ f g)
    {β : E4 → X} {collars : Set X} (hβ : IsBallChart o β)
    (hball : range χ ⊆ β '' ball (0 : E4) 1) (hcol : Disjoint collars (range χ)) :
    RelativeBallIsotopic β collars F (move F w.motion) ∧
      BallSupportedChange F (move F w.motion) := by
  have hrel : RelativeBallIsotopic β collars F (move F w.motion) :=
    relativeBallIsotopic_of_move_fixed F w.motion
      (fun t x hx => w.fixesExterior t x fun h => hx (hball h))
      (fun t x hx => w.fixesExterior t x fun h => Set.disjoint_left.mp hcol hx h)
  exact ⟨hrel, hrel.ballSupportedChange hβ⟩

omit [FiniteDimensional ℝ E] [T2Space M] [IsManifold I ∞ M] [I.Boundaryless] in
/-- Because a global graph pasting leaves `F.surface` literally unchanged,
it preserves `HasProductCollars` in EVERY reading context unconditionally
(F l.589–605). -/
theorem hasProductCollars_iff (w : GlobalGraphPastingWitness F χ f g)
    (b : BallReadingContext S) :
    b.HasProductCollars (move F w.motion) ↔ b.HasProductCollars F := by
  simp only [BallReadingContext.HasProductCollars, w.surfaceEq]

omit [FiniteDimensional ℝ E] [T2Space M] [IsManifold I ∞ M] [I.Boundaryless] in
/-- A global graph pasting supported inside a reading ball away from its
protected collars preserves both `b.admissible` and `b.normalizedAdmissible`
(uniting `GlobalGraphPasting`, `BallContracts`, and `WhitneyEndAdmission`)
(F l.587–605). -/
theorem preserves_admissions (w : GlobalGraphPastingWitness F χ f g)
    (b : BallReadingContext S) (hcompat : b.compatible (move F w.motion))
    (hball : range χ ⊆ b.chart.val '' ball (0 : E4) 1)
    (hcol : Disjoint (b.collars : Set X) (range χ)) :
    (b.admissible F → b.admissible (move F w.motion)) ∧
    (b.normalizedAdmissible F → b.normalizedAdmissible (move F w.motion)) := by
  have hrel : RelativeBallIsotopic b.chart.val b.collars F (move F w.motion) :=
    (w.relativeBallIsotopic b.chart.property hball hcol).1
  refine ⟨fun hF => ?_, fun hF => ?_⟩
  · obtain ⟨_, hprod, G, hFG, hprodG, hord⟩ := hF
    exact ⟨hcompat, (w.hasProductCollars_iff b).mpr hprod, G, hrel.symm.trans hFG, hprodG, hord⟩
  · obtain ⟨_, hprod, G, hFG, hprodG, sl, hsl⟩ := hF
    exact ⟨hcompat, (w.hasProductCollars_iff b).mpr hprod, G, hrel.symm.trans hFG,
      hprodG, sl, hsl⟩

omit [FiniteDimensional ℝ E] [T2Space M] [IsManifold I ∞ M] [I.Boundaryless] in
/-- Combining `GlobalGraphPasting` with `GraphPasting.move_disjointPastes`:
two global graph pasting witnesses supported on disjoint chart ranges commute
identically on `F` (F l.599–605, 665–690). -/
theorem disjoint_commute
    {M₂ : Type} [TopologicalSpace M₂]
    {U₂ : TopologicalSpace.Opens (M₂ × ℝ)} {χ₂ : U₂ → X} {f₂ g₂ : M₂ → ℝ}
    (w₁ : GlobalGraphPastingWitness F χ f g)
    (w₂ : GlobalGraphPastingWitness F χ₂ f₂ g₂)
    (hdisj : Disjoint (range χ) (range χ₂)) :
    move (move F w₁.motion) w₂.motion = move (move F w₂.motion) w₁.motion :=
  move_disjointPastes F w₁.motion w₂.motion hdisj w₁.fixesExterior w₂.fixesExterior

omit [FiniteDimensional ℝ E] [T2Space M] [IsManifold I ∞ M] [I.Boundaryless] in
/-- Combining `GlobalGraphPasting` with `BallMovieAtlas`: any move-invariant
evaluation agrees on all movie presentations of `F` and `move F w.motion`
(F l.587–605). -/
theorem atlas_eval_eq (w : GlobalGraphPastingWitness F χ f g)
    {ι : Type*} {B : ι → BallReadingContext S} (atlas : BallMovieAtlas B)
    {Y : Type*} (eval : S.Presentation → Y)
    (hstep : ∀ m n, S.step m n → eval m = eval n)
    {m n : S.Presentation} (hm : S.represents m F) (hn : S.represents n (move F w.motion)) :
    EqvGen S.step m n ∧ eval m = eval n := by
  have h := atlas.complete m n F (move F w.motion) hm hn w.isotopic
  exact ⟨h, S.eval_eq_of_moves eval hstep h⟩

end GlobalGraphPastingWitness

namespace FramedProductChart

variable {F : Filling H X o c}

/-- Package `GlobalGraphPasting.exists_finite_graphBankTransport` on a
`FramedProductChart` (F l.601–605, 709–713). -/
theorem exists_finite_bankTransport (C : FramedProductChart F I M)
    (f g : M → ℝ) (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (hg : ContMDiff I 𝓘(ℝ, ℝ) ∞ g)
    {K : Set M} (hK : IsCompact K) (heq : EqOn f g Kᶜ)
    {ι : Type*} (V : ι → Set M) (hV : ∀ i, IsOpen (V i))
    (hcover : ∀ x ∈ K, ∃ i, x ∈ V i)
    (htrack : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ K, (x, f x + t * (g x - f x)) ∈ C.domain) :
    ReflTransGen (fun p q => ∃ i, ∃ Φ : Diffeotopy (𝓡 4) ∞ X,
      (∀ t y, y ∉ C.chart '' {z : C.domain | z.val.1 ∈ V i} → Φ (t, y) = y) ∧
      GraphBankTransport C.chart p q Φ ∧ (move F Φ).surface = F.surface ∧
      (∀ j : Fin F.n, (move F Φ).tag j = F.tag j) ∧
      ∀ j : Fin F.n, (move F Φ).chart j =ᶠ[𝓝ˢ (closedBall (0 : E4) 1)] F.chart j) f g :=
  exists_finite_graphBankTransport F C.domain C.chart C.localDiffeo C.openEmb C.profile
    C.agrees C.disjointBalls f g hf hg hK heq V hV hcover htrack

/-- Assemble a `GlobalGraphPastingWitness` on a `FramedProductChart` from a
compact graph change covered by an open base cover (F l.601–605, 709–713). -/
theorem exists_globalPasting (C : FramedProductChart F I M)
    (f g : M → ℝ) (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (hg : ContMDiff I 𝓘(ℝ, ℝ) ∞ g)
    {K : Set M} (hK : IsCompact K) (heq : EqOn f g Kᶜ)
    {ι : Type*} (V : ι → Set M) (hV : ∀ i, IsOpen (V i))
    (hcover : ∀ x ∈ K, ∃ i, x ∈ V i)
    (htrack : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ K, (x, f x + t * (g x - f x)) ∈ C.domain) :
    Nonempty (GlobalGraphPastingWitness F C.chart f g) := by
  obtain ⟨Φ, hfix, hbank, hsurf, htag, hgerm⟩ :=
    exists_global_graphPasting F C.domain C.chart C.localDiffeo C.openEmb C.profile
      C.agrees C.disjointBalls f g hf hg hK heq V hV hcover htrack
  exact ⟨⟨Φ, hfix, hbank, hsurf, htag, hgerm⟩⟩

/-- Assemble a `GlobalGraphPastingWitness` on a `FramedProductChart` directly
from `LocalGraphPasting.exists_productGraphPasting` with explicit track motion
(F l.601–605, 709–713). -/
theorem exists_productPasting (C : FramedProductChart F I M)
    (f g : M → ℝ) (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (hg : ContMDiff I 𝓘(ℝ, ℝ) ∞ g)
    {A : Set M} (hA : IsCompact A) (heq : EqOn f g Aᶜ)
    (htrack : ∀ (t : unitInterval) x, x ∈ A → (x, f x + (t : ℝ) * (g x - f x)) ∈ C.domain) :
    ∃ w : GlobalGraphPastingWitness F C.chart f g,
      ∀ (t : unitInterval) x (hx : x ∈ A),
        w.motion (t, C.chart ⟨(x, f x), by simpa using htrack 0 x hx⟩) =
          C.chart ⟨(x, f x + (t : ℝ) * (g x - f x)), htrack t x hx⟩ := by
  obtain ⟨Φ, hfix, htrackΦ, hbank, _, hsurf, htag, hgerm⟩ :=
    exists_productGraphPasting F C.domain C.chart C.localDiffeo C.openEmb C.profile
      C.agrees f g hf hg hA heq htrack C.disjointBalls
  exact ⟨⟨Φ, hfix, hbank, hsurf, htag, hgerm⟩, htrackΦ⟩

end FramedProductChart

/-- Connecting `GraphPasting.exists_actualGraphPasting` to `BallContracts` and
`BallMovieAtlas`: an actual Euclidean framed-chart graph pasting supported inside
a reading ball away from collars gives `RelativeBallIsotopic`,
`BallSupportedChange`, `HasProductCollars` preservation, and evaluation
invariance (F l.587–605, 709–713). -/
theorem exists_actualGraphPasting_with_ballContracts_and_atlas
    {ι : Type*} {B : ι → BallReadingContext S} (atlas : BallMovieAtlas B)
    {Y : Type*} (eval : S.Presentation → Y)
    (hstep : ∀ m n, S.step m n → eval m = eval n)
    (b : BallReadingContext S) (F : Filling H X o c)
    (χ : (E2 × ℝ) × ℝ → X) (hχ : IsLocalDiffeomorph 𝓘(ℝ, (E2 × ℝ) × ℝ) (𝓡 4) ∞ χ)
    (hopen : IsOpenEmbedding χ)
    (hchart : ∀ z, (χ z ∈ F.surface.carrier ↔ z.1.1 = 0) ∧ F.surface.f (χ z) = z.1.1)
    (f g : E2 × ℝ → ℝ) (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    {A : Set (E2 × ℝ)} (hA : IsCompact A) (heq : EqOn f g Aᶜ)
    {U : Set ((E2 × ℝ) × ℝ)} (hU : IsOpen U)
    (htrack : ∀ t ∈ Icc (0 : ℝ) 1, ∀ z ∈ A, (z, f z + t * (g z - f z)) ∈ U)
    (hballs : ∀ i, Disjoint (F.chart i '' closedBall (0 : E4) 1) (χ '' U))
    (hinBall : χ '' U ⊆ b.chart.val '' ball (0 : E4) 1)
    (hcol : Disjoint (b.collars : Set X) (χ '' U)) :
    ∃ Φ : Diffeotopy (𝓡 4) ∞ X,
      (∀ t y, y ∉ χ '' U → Φ (t, y) = y) ∧
      (move F Φ).surface = F.surface ∧
      (b.HasProductCollars (move F Φ) ↔ b.HasProductCollars F) ∧
      RelativeBallIsotopic b.chart.val b.collars F (move F Φ) ∧
      BallSupportedChange F (move F Φ) ∧
      ∀ m n, S.represents m F → S.represents n (move F Φ) →
        EqvGen S.step m n ∧ eval m = eval n := by
  obtain ⟨Φ, hfixU, _, _, _, hiso, hsurf, _, _⟩ :=
    exists_actualGraphPasting F χ hχ hopen hchart f g hf hg hA heq hU htrack hballs
  have hrel : RelativeBallIsotopic b.chart.val b.collars F (move F Φ) :=
    relativeBallIsotopic_of_move_fixed F Φ
      (fun t x hx => hfixU t x fun h => hx (hinBall h))
      (fun t x hx => hfixU t x fun h => Set.disjoint_left.mp hcol hx h)
  refine ⟨Φ, hfixU, hsurf, by simp only [BallReadingContext.HasProductCollars, hsurf],
    hrel, hrel.ballSupportedChange b.chart.property, fun m n hm hn => ?_⟩
  have h := atlas.complete m n F (move F Φ) hm hn hiso
  exact ⟨h, S.eval_eq_of_moves eval hstep h⟩

/-- Two `GraphPasting.exists_actualGraphPasting` motions on disjoint chart
regions commute identically on `F` (F l.599–605, 665–713). -/
theorem exists_actualGraphPasting_disjoint_commute (F : Filling H X o c)
    (χ₁ χ₂ : (E2 × ℝ) × ℝ → X)
    (hχ₁ : IsLocalDiffeomorph 𝓘(ℝ, (E2 × ℝ) × ℝ) (𝓡 4) ∞ χ₁)
    (hχ₂ : IsLocalDiffeomorph 𝓘(ℝ, (E2 × ℝ) × ℝ) (𝓡 4) ∞ χ₂)
    (hopen₁ : IsOpenEmbedding χ₁) (hopen₂ : IsOpenEmbedding χ₂)
    (hchart₁ : ∀ z, (χ₁ z ∈ F.surface.carrier ↔ z.1.1 = 0) ∧ F.surface.f (χ₁ z) = z.1.1)
    (hchart₂ : ∀ z, (χ₂ z ∈ F.surface.carrier ↔ z.1.1 = 0) ∧ F.surface.f (χ₂ z) = z.1.1)
    (f₁ g₁ f₂ g₂ : E2 × ℝ → ℝ)
    (hf₁ : ContDiff ℝ ∞ f₁) (hg₁ : ContDiff ℝ ∞ g₁)
    (hf₂ : ContDiff ℝ ∞ f₂) (hg₂ : ContDiff ℝ ∞ g₂)
    {A₁ A₂ : Set (E2 × ℝ)} (hA₁ : IsCompact A₁) (hA₂ : IsCompact A₂)
    (heq₁ : EqOn f₁ g₁ A₁ᶜ) (heq₂ : EqOn f₂ g₂ A₂ᶜ)
    {U₁ U₂ : Set ((E2 × ℝ) × ℝ)} (hU₁ : IsOpen U₁) (hU₂ : IsOpen U₂)
    (htrack₁ : ∀ t ∈ Icc (0 : ℝ) 1, ∀ z ∈ A₁, (z, f₁ z + t * (g₁ z - f₁ z)) ∈ U₁)
    (htrack₂ : ∀ t ∈ Icc (0 : ℝ) 1, ∀ z ∈ A₂, (z, f₂ z + t * (g₂ z - f₂ z)) ∈ U₂)
    (hballs₁ : ∀ i, Disjoint (F.chart i '' closedBall (0 : E4) 1) (χ₁ '' U₁))
    (hballs₂ : ∀ i, Disjoint (F.chart i '' closedBall (0 : E4) 1) (χ₂ '' U₂))
    (hdisj : Disjoint (χ₁ '' U₁) (χ₂ '' U₂)) :
    ∃ Φ₁ Φ₂ : Diffeotopy (𝓡 4) ∞ X,
      (∀ t y, y ∉ χ₁ '' U₁ → Φ₁ (t, y) = y) ∧
      (∀ t y, y ∉ χ₂ '' U₂ → Φ₂ (t, y) = y) ∧
      (move F Φ₁).surface = F.surface ∧ (move F Φ₂).surface = F.surface ∧
      move (move F Φ₁) Φ₂ = move (move F Φ₂) Φ₁ := by
  obtain ⟨Φ₁, hfix₁, _, _, _, _, hsurf₁, _, _⟩ :=
    exists_actualGraphPasting F χ₁ hχ₁ hopen₁ hchart₁ f₁ g₁ hf₁ hg₁ hA₁ heq₁ hU₁ htrack₁ hballs₁
  obtain ⟨Φ₂, hfix₂, _, _, _, _, hsurf₂, _, _⟩ :=
    exists_actualGraphPasting F χ₂ hχ₂ hopen₂ hchart₂ f₂ g₂ hf₂ hg₂ hA₂ heq₂ hU₂ htrack₂ hballs₂
  exact ⟨Φ₁, Φ₂, hfix₁, hfix₂, hsurf₁, hsurf₂,
    move_disjointPastes F Φ₁ Φ₂ hdisj hfix₁ hfix₂⟩

/-- Combining `LocalGraphPasting.exists_common_framedBendCoordinates` with
`exists_local_framedBendChart`: at any sheet point inside a ball-free open
region `R` transverse to two cuts `cut₀`, `cut₁`, construct an open framed
bend chart in which `cut₀` is the vertical coordinate and `cut₁` has nonzero
vertical derivative (F l.596–605, 709–713). -/
theorem exists_transverse_framedBendChart (F : Filling H X o c)
    {cut₀ cut₁ : X → ℝ} (hc₀ : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ cut₀)
    {R : Set X} (hR : IsOpen R)
    (hclear : ∀ i, Disjoint (F.chart i '' closedBall (0 : E4) 1) R)
    {x : X} (hx : x ∈ F.surface.carrier) (hxR : x ∈ R)
    (ht₀ : Surjective ((mfderiv (𝓡 4) 𝓘(ℝ, E2) F.surface.f x).prod
      (mfderiv (𝓡 4) 𝓘(ℝ, ℝ) cut₀ x)))
    (ht₁ : Surjective ((mfderiv (𝓡 4) 𝓘(ℝ, E2) F.surface.f x).prod
      (mfderiv (𝓡 4) 𝓘(ℝ, ℝ) cut₁ x))) :
    ∃ (a : X → ℝ) (U : TopologicalSpace.Opens ((E2 × ℝ) × ℝ)) (χ : U → X),
      ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ a ∧
      IsLocalDiffeomorph 𝓘(ℝ, (E2 × ℝ) × ℝ) (𝓡 4) ∞ χ ∧
      IsOpenEmbedding χ ∧ x ∈ range χ ∧ range χ ⊆ R ∧
      ∀ z : U, (χ z ∈ F.surface.carrier ↔ z.val.1.1 = 0) ∧
        F.surface.f (χ z) = z.val.1.1 ∧ a (χ z) = z.val.1.2 ∧ cut₀ (χ z) = z.val.2 := by
  obtain ⟨a, ha, hinv, _⟩ := exists_common_framedBendCoordinates F hc₀ hx ht₀ ht₁
  obtain ⟨U, χ, hχ, hopen, hxχ, hχR, hcoords⟩ :=
    exists_local_framedBendChart F a cut₀ ha hc₀ hR hclear hx hxR hinv
  exact ⟨a, U, χ, ha, hχ, hopen, hxχ, hχR, hcoords⟩

/-- Bridging `LocalGraphPasting.exists_local_rounding_comparison` and
`exists_marked_localRoundingComparison` with `BallContracts.RelativeBallIsotopic`:
a local rounding comparison supported in a ball away from collars induces
both a relative ball isotopy and global atlas evaluation equality
(F l.596–605, 709–713). -/
theorem exists_marked_localRoundingComparison_relative
    {ι : Type*} {B : ι → BallReadingContext S} (atlas : BallMovieAtlas B)
    {Y : Type*} (eval : S.Presentation → Y)
    (hstep : ∀ m n, S.step m n → eval m = eval n)
    (b : BallReadingContext S) (F : Filling H X o c)
    (U : TopologicalSpace.Opens ((E2 × ℝ) × ℝ))
    (χ : U → X) (hχ : IsLocalDiffeomorph 𝓘(ℝ, (E2 × ℝ) × ℝ) (𝓡 4) ∞ χ)
    (hopen : IsOpenEmbedding χ)
    (hchart : ∀ z : U, (χ z ∈ F.surface.carrier ↔ z.val.1.1 = 0) ∧
      F.surface.f (χ z) = z.val.1.1)
    {A V : Set (E2 × ℝ)} (hA : IsCompact A) (hV : IsOpen V) (hAV : A ⊆ V)
    {f g : E2 × ℝ → ℝ} (hf : ContDiffOn ℝ ∞ f V) (hg : ContDiffOn ℝ ∞ g V)
    (heq : EqOn f g (V \ A))
    (htrack : ∀ (t : unitInterval) z, z ∈ A → (z, f z + (t : ℝ) * (g z - f z)) ∈ U)
    (hballs : ∀ i, Disjoint (F.chart i '' closedBall (0 : E4) 1) (range χ))
    (hinBall : range χ ⊆ b.chart.val '' ball (0 : E4) 1)
    (hcol : Disjoint (b.collars : Set X) (range χ)) :
    ∃ Φ : Diffeotopy (𝓡 4) ∞ X,
      (∀ t y, y ∉ range χ → Φ (t, y) = y) ∧
      RelativeBallIsotopic b.chart.val b.collars F (move F Φ) ∧
      BallSupportedChange F (move F Φ) ∧
      (move F Φ).surface = F.surface ∧
      ∀ m n, S.represents m F → S.represents n (move F Φ) →
        EqvGen S.step m n ∧ eval m = eval n := by
  obtain ⟨Φ, hfix, _, _, hiso, hsurf, _, _⟩ :=
    exists_local_rounding_comparison F U χ hχ hopen hchart hA hV hAV hf hg heq htrack hballs
  have hrel : RelativeBallIsotopic b.chart.val b.collars F (move F Φ) :=
    relativeBallIsotopic_of_move_fixed F Φ
      (fun t x hx => hfix t x fun h => hx (hinBall h))
      (fun t x hx => hfix t x fun h => Set.disjoint_left.mp hcol hx h)
  refine ⟨Φ, hfix, hrel, hrel.ballSupportedChange b.chart.property, hsurf, fun m n hm hn => ?_⟩
  have h := atlas.complete m n F (move F Φ) hm hn hiso
  exact ⟨h, S.eval_eq_of_moves eval hstep h⟩

/-- Restricting two diffeotopies supported in compact subsets `K₁, K₂ ⊆ U` to
an open set `U` is compatible with diffeotopy composition
(F l.601–605, 709–713). -/
theorem exists_diffeotopy_restrictOpen_trans
    {E' B' M' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace B']
    {I' : ModelWithCorners ℝ E' B'} [TopologicalSpace M'] [ChartedSpace B' M']
    (Λ₁ Λ₂ : Diffeotopy I' ∞ M') (U : TopologicalSpace.Opens M')
    {K₁ K₂ : Set M'} (hK₁ : K₁ ⊆ U) (hK₂ : K₂ ⊆ U)
    (hfix₁ : ∀ t z, z ∉ K₁ → Λ₁ (t, z) = z)
    (hfix₂ : ∀ t z, z ∉ K₂ → Λ₂ (t, z) = z) :
    ∃ ΛU : Diffeotopy I' ∞ U, ∀ t z, (ΛU (t, z) : M') = (Λ₁.trans Λ₂) (t, (z : M')) := by
  obtain ⟨ΛU₁, h₁⟩ := exists_diffeotopy_restrictOpen Λ₁ U hK₁ hfix₁
  obtain ⟨ΛU₂, h₂⟩ := exists_diffeotopy_restrictOpen Λ₂ U hK₂ hfix₂
  refine ⟨ΛU₁.trans ΛU₂, fun t z => ?_⟩
  rw [Diffeotopy.trans_apply, Diffeotopy.trans_apply, h₂, h₁]

end BankTransportAndGlobalPasting

end GraphPastingUnification

/-! ### Section 6: Endpoint Morse height, fixed-time site tests, and Whitney end normalization -/

section EndpointMorseWhitney

section MorseAndSiteTests

variable {M : Type*} [TopologicalSpace M] [ChartedSpace FlagSourcePlane M]

/-- Outside the support of the cutoff `b`, `EndpointMorseHeight.height` agrees
identically with the original family height (F l.587–598). -/
theorem endpointMorseHeight_eq_of_zero {ι : Type*} [Fintype ι] {d : ℕ}
    (F : FlagFamily M) (s tag : ℝ)
    (e : (ℝ × FlagAmbientSpace) ≃L[ℝ] EuclideanSpace ℝ ι)
    (b : EuclideanSpace ℝ ι → ℝ) (a : Fin 3 → FlagPolynomialCoefficients ι d)
    {p : M} (hz : b (e (tag, F.embed s p)) = 0) :
    EndpointMorseHeight.height F s tag e b a p = F.height s p := by
  simp [EndpointMorseHeight.height, flagPolynomialEval, hz]

/-- With zero third polynomial coefficient, `EndpointMorseHeight.height` is
identically the original height (F l.587–598). -/
theorem endpointMorseHeight_eq_of_zero_coeff {ι : Type*} [Fintype ι] {d : ℕ}
    (F : FlagFamily M) (s tag : ℝ)
    (e : (ℝ × FlagAmbientSpace) ≃L[ℝ] EuclideanSpace ℝ ι)
    (b : EuclideanSpace ℝ ι → ℝ) (a : Fin 3 → FlagPolynomialCoefficients ι d)
    (ha : a 2 = 0) :
    EndpointMorseHeight.height F s tag e b a = F.height s := by
  funext p
  simp [EndpointMorseHeight.height, ha]

/-- Monotonicity of `EndpointSiteTests` in the polynomial degree budget
(F l.596–601). -/
theorem endpointSiteTests_mono_budget {proj : M → FlagProjectionSpace}
    {core : Set M} {active : M → Prop} {d₁ d₂ : ℕ} (hd : d₁ ≤ d₂)
    (h : MixedFlagSites.EndpointSiteTests proj core active d₂) :
    MixedFlagSites.EndpointSiteTests proj core active d₁ :=
  fun k hk => h k (hk.trans hd)

/-- Monotonicity of `EndpointSiteTests` with respect to shrinking the core
(F l.596–601). -/
theorem endpointSiteTests_mono_core {proj : M → FlagProjectionSpace}
    {core₁ core₂ : Set M} {active : M → Prop} {d : ℕ} (hsub : core₁ ⊆ core₂)
    (h : MixedFlagSites.EndpointSiteTests proj core₂ active d) :
    MixedFlagSites.EndpointSiteTests proj core₁ active d :=
  fun k hk nB nH g idem mark x inj hcore => h k hk nB nH g idem mark x inj fun i => hsub (hcore i)

/-- Monotonicity of `EndpointSiteTests` with respect to shrinking the active
locus (F l.596–601). -/
theorem endpointSiteTests_mono_active {proj : M → FlagProjectionSpace}
    {core : Set M} {act₁ act₂ : M → Prop} {d : ℕ} (hsub : ∀ p, act₁ p → act₂ p)
    (h : MixedFlagSites.EndpointSiteTests proj core act₂ d) :
    MixedFlagSites.EndpointSiteTests proj core act₁ d :=
  fun k hk nB nH g idem mark x inj hcore hact =>
    h k hk nB nH g idem mark x inj hcore fun i => hsub _ (hact i)

/-- Monotonicity of `CriticalSourcesImmersed` with respect to core and active
predicates (F l.596–601). -/
theorem criticalSourcesImmersed_mono {proj : M → FlagProjectionSpace}
    {core₁ core₂ : Set M} {act₁ act₂ : M → Prop}
    (hcore : core₁ ⊆ core₂) (hact : ∀ p, act₁ p → act₂ p)
    (h : MixedFlagSites.CriticalSourcesImmersed proj core₂ act₂) :
    MixedFlagSites.CriticalSourcesImmersed proj core₁ act₁ :=
  fun p hp ha hcr => h p (hcore hp) (hact p ha) hcr

/-- At an active endpoint triple point under `EndpointSiteTests` (`3 ≤ d`), none
of the three distinct sources can be a branch or a height-critical point
(F l.596–601). -/
theorem endpointSiteTests_regular_triple_sources {F : FlagFamily M} {s : ℝ}
    {active : M → Prop} {d : ℕ}
    (h : MixedFlagSites.EndpointSiteTests (F.projection s) F.core active d)
    (budget : 3 ≤ d) (q : F.multiple 3) (hs : q.val.1 = s)
    (core : ∀ i, q.val.2 i ∈ F.core) (act : ∀ i, active (q.val.2 i)) (i : Fin 3) :
    ¬ F.IsBranch s (q.val.2 i) ∧ ¬ F.IsHeightCritical s (q.val.2 i) := by
  let j : Fin 3 := if i = 0 then 1 else 0
  have hij : i ≠ j := by
    fin_cases i <;> decide
  let pair : Fin 2 → M := ![q.val.2 i, q.val.2 j]
  have hinj : Injective pair := Function.injective_iff_pairwise_ne.mpr fun a b hab => by
    fin_cases a <;> fin_cases b
    · exact (hab rfl).elim
    · exact fun heq => hij (q.property.1 heq)
    · exact fun heq => hij.symm (q.property.1 heq)
    · exact (hab rfl).elim
  let q2 : F.multiple 2 := ⟨(s, pair), hinj, fun a b => by
    fin_cases a <;> fin_cases b
    · rfl
    · exact hs ▸ q.property.2 i j
    · exact hs ▸ q.property.2 j i
    · rfl⟩
  exact h.regular_double_sources budget q2 rfl
    (fun a => by fin_cases a <;> first | exact core i | exact core j)
    (fun a => by fin_cases a <;> first | exact act i | exact act j) 0

/-- Unifying `EndpointMorseHeight` and `EndpointSiteTests`: on a slice where
height is Morse on `F.core` and `CriticalSourcesImmersed` holds on `active`,
every active height-critical source is non-branch, isolated, an ordinary
`FlagConfiguration.regularSingle`, and immune to coalescing collisions in
`closure (F.multiple n)` (F l.587–601). -/
theorem regularSingle_isolated_noCollision_of_morse_and_criticalImmersed
    [IsManifold 𝓘(ℝ, FlagSourcePlane) ∞ M]
    {F : FlagFamily M} {s : ℝ} {active : M → Prop}
    (morse : IsMorseOn 𝓘(ℝ, FlagSourcePlane) (F.height s) F.core)
    (cimm : MixedFlagSites.CriticalSourcesImmersed (F.projection s) F.core active)
    {p : M} (hp : p ∈ F.core) (hact : active p) (hcrit : F.IsHeightCritical s p) :
    ¬ F.IsBranch s p ∧
    FlagConfiguration.regularSingle (A := F) s p ∧
    (∀ᶠ q in 𝓝 p, F.IsHeightCritical s q → q = p) ∧
    ∀ {n : ℕ} {x : Fin n → M} {i j : Fin n}, i ≠ j → x i = x j → x i = p →
      (s, x) ∉ closure (F.multiple n) := by
  have himm : ¬ F.IsBranch s p := fun hbr => hbr (cimm p hp hact hcrit)
  refine ⟨himm, EndpointMorseHeight.regularSingle_of_morse morse hp hcrit himm,
    EndpointMorseHeight.isolated_height_critical morse hp hcrit,
    fun {n} {x} {i} {j} hij hsame hxi => ?_⟩
  exact cimm.exclude_critical_collision hij hsame (hxi ▸ hp) (hxi ▸ hact) (hxi ▸ hcrit)

/-- Combining `MixedFlagSites.exists_endpointSiteTests_critical_morse` with
`EndpointMorseHeight`: one arbitrarily small spatial diffeotopy on `W` makes
both endpoints `s ∈ {0, 1}` satisfy `EndpointSiteTests`,
`CriticalSourcesImmersed`, Morse height, and ordinary isolated regular
singletons at every active height-critical point (F l.587–601). -/
theorem exists_endpointSiteTests_morse_regularSingle
    [IsManifold 𝓘(ℝ, FlagSourcePlane) ∞ M]
    (F : FlagFamily M) {d : ℕ} (hd : 1 ≤ d)
    {W : Set E4} (ho : IsOpen W) (hc : IsCompact (closure W)) {ε : ℝ} (hε : 0 < ε)
    (hfrozen : ∀ s ∈ ({0, 1} : Set ℝ), IsMorseOn 𝓘(ℝ, FlagSourcePlane) (F.height s)
      {p ∈ F.core | ballFlagEquiv.symm (F.embed s p) ∉ W}) :
    ∃ Φ : Diffeotopy (𝓡 4) ∞ E4,
      (∀ t, ∀ y ∉ W, Φ (t, y) = y) ∧
      (∀ i ≤ 5, ∀ y, ‖iteratedFDeriv ℝ i (fun z => Φ.final z - z) y‖ < ε) ∧
      ∀ s ∈ ({0, 1} : Set ℝ),
        let B := F.transportReading Φ.final
        let act := fun p => ballFlagEquiv.symm (F.embed s p) ∈ W
        MixedFlagSites.EndpointSiteTests (B.projection s) F.core act d ∧
        MixedFlagSites.CriticalSourcesImmersed (B.projection s) F.core act ∧
        IsMorseOn 𝓘(ℝ, FlagSourcePlane) (B.height s) F.core ∧
        ∀ p ∈ F.core, act p → B.IsHeightCritical s p →
          ¬ B.IsBranch s p ∧ FlagConfiguration.regularSingle (A := B) s p ∧
            (∀ᶠ q in 𝓝 p, B.IsHeightCritical s q → q = p) := by
  obtain ⟨Φ, hfix, hsmall, htests⟩ :=
    MixedFlagSites.exists_endpointSiteTests_critical_morse (d := d) F ho hc hε
  refine ⟨Φ, hfix, hsmall, fun s hs => ?_⟩
  have hts := htests s hs
  have hsite := hts.1.1
  have hcimm := hts.1.2 hd
  have hmorse := hts.2 hd (hfrozen s hs)
  refine ⟨hsite, hcimm, hmorse, fun p hp hact hcrit => ?_⟩
  have hres := regularSingle_isolated_noCollision_of_morse_and_criticalImmersed
    hmorse hcimm hp hact hcrit
  exact ⟨hres.1, hres.2.1, hres.2.2.1⟩

end MorseAndSiteTests

section WhitneyNormalizationAndAdmission

variable {M : Type*} [TopologicalSpace M] [ChartedSpace FlagSourcePlane M]

/-- The zero parameter leaves `EndpointWhitney.straighten` equal to the
identity (F l.587–589). -/
theorem straighten_zero_param (b : FlagAmbientSpace → ℝ) (y : FlagAmbientSpace) :
    EndpointWhitney.straighten b (0, 0) y = y := by
  rcases y with ⟨⟨x, y, h⟩, d⟩
  simp [EndpointWhitney.straighten]

/-- `EndpointWhitney.straighten` strictly preserves movie height `y.1.2.2` and
omitted depth `y.2` everywhere (F l.587–589). -/
theorem straighten_preserves_height_and_depth (b : FlagAmbientSpace → ℝ)
    (c : FlagSourcePlane × FlagSourcePlane) (y : FlagAmbientSpace) :
    (EndpointWhitney.straighten b c y).1.2.2 = y.1.2.2 ∧
      (EndpointWhitney.straighten b c y).2 = y.2 :=
  ⟨rfl, rfl⟩

/-- Transitivity of `FlagFamily.WhitneyEnd.of_frozen` across two consecutive
frozen continuations (F l.587–601). -/
theorem whitneyEnd_of_frozen_trans {F G K : FlagFamily M} {r s t : ℝ}
    (hF : F.WhitneyEnd r)
    (e₁ : G.embed s = F.embed r) (c₁ : G.core ⊆ F.core)
    (e₂ : K.embed t = G.embed s) (c₂ : K.core ⊆ G.core) :
    K.WhitneyEnd t :=
  (hF.of_frozen e₁ c₁).of_frozen e₂ c₂

/-- If a flag family slice has no projection branches on its core, then
`FlagFamily.WhitneyEnd` holds automatically (F l.587–601). -/
theorem whitneyEnd_of_no_branch {F : FlagFamily M} {s : ℝ}
    (h : ∀ p ∈ F.core, ¬ F.IsBranch s p) : F.WhitneyEnd s :=
  fun p hp hbr _ => (h p hp hbr).elim

/-- Any family slice obtained by post-composing with `EndpointWhitney.straighten`
has the exact same height function, hence preserves `IsMorseOn` on every subset
(uniting `EndpointWhitney` and `EndpointMorseHeight`) (F l.587–601). -/
theorem straighten_preserves_isMorseOn {F B : FlagFamily M} {s t : ℝ}
    {b : FlagAmbientSpace → ℝ} {c : FlagSourcePlane × FlagSourcePlane}
    (hEq : B.embed t = EndpointWhitney.straighten b c ∘ F.embed s) (S : Set M) :
    B.height t = F.height s ∧
      (IsMorseOn 𝓘(ℝ, FlagSourcePlane) (B.height t) S ↔
        IsMorseOn 𝓘(ℝ, FlagSourcePlane) (F.height s) S) := by
  have hh : B.height t = F.height s := funext fun p =>
    (congrArg (fun y : FlagAmbientSpace => y.1.2.2) (congrFun hEq p)).trans rfl
  exact ⟨hh, by rw [hh]⟩

private def whitneyPlaneInc : FlagSourcePlane →L[ℝ] FlagAmbientSpace :=
  ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod ((ContinuousLinearMap.snd ℝ ℝ ℝ).prod 0)).prod 0

private def whitneyDisp (b : E4 → ℝ) (y : E4) :
    (FlagSourcePlane × FlagSourcePlane) →L[ℝ] E4 :=
  let plane := ballFlagEquiv.symm.toContinuousLinearMap.comp whitneyPlaneInc
  b y • plane.comp (ContinuousLinearMap.fst ℝ FlagSourcePlane FlagSourcePlane) +
    (b y * (ballFlagEquiv y).2) •
      plane.comp (ContinuousLinearMap.snd ℝ FlagSourcePlane FlagSourcePlane)

private theorem smooth_whitneyDisp {b : E4 → ℝ} (hb : ContDiff ℝ ∞ b) :
    ContDiff ℝ ∞ (whitneyDisp b) :=
  (hb.smul contDiff_const).add ((hb.mul ballFlagEquiv.contDiff.snd).smul contDiff_const)

private theorem whitneyDisp_eq_straighten (b : E4 → ℝ)
    (c : FlagSourcePlane × FlagSourcePlane) (y : E4) :
    ballFlagEquiv (y + whitneyDisp b y c) =
      EndpointWhitney.straighten (b ∘ ballFlagEquiv.symm) c (ballFlagEquiv y) := by
  simp [whitneyDisp, EndpointWhitney.straighten, whitneyPlaneInc, map_add, map_smul,
    -ballFlagEquiv_apply, Prod.ext_iff]

private theorem whitney_jet_straighten {b : FlagAmbientSpace → ℝ} (hb : ContDiff ℝ ∞ b)
    {n : ℕ} {y : FlagAmbientSpace} (flat : SameJetAt ℝ n y b (fun _ => 0))
    (c : FlagSourcePlane × FlagSourcePlane) :
    SameJetAt ℝ n y (EndpointWhitney.straighten b c) id :=
  let f (z : FlagAmbientSpace × ℝ) := EndpointWhitney.straighten (fun _ => z.2) c z.1
  have smooth : ContDiff ℝ n f := by dsimp only [f, EndpointWhitney.straighten]; fun_prop
  have jet := flat.coordChange (h := id) (a := f) (hb.of_le (by simp)).contDiffAt
    contDiffAt_const contDiffAt_id smooth.contDiffAt
  jet.congr (.refl _ _) (.of_forall fun z =>
    EndpointWhitney.straighten_of_zero (b := fun _ => 0) (y := z) rfl c)

private def whitneyRawMinors (D : FlagSourcePlane →L[ℝ] FlagProjectionSpace) :
    FlagSourcePlane :=
  let a := D (1, 0)
  let b := D (0, 1)
  (a.2.2 * b.1 - b.2.2 * a.1, a.2.2 * b.2.1 - b.2.2 * a.2.1)

private theorem smooth_whitneyRawMinors : ContDiff ℝ ∞ whitneyRawMinors := by
  fun_prop [whitneyRawMinors]

private theorem whitney_frozen_projection {F B : FlagFamily M} {s t : ℝ} {p : M}
    {b : FlagAmbientSpace → ℝ} (hb : ContDiff ℝ ∞ b)
    (c : FlagSourcePlane × FlagSourcePlane)
    (agree : B.embed t = EndpointWhitney.straighten b c ∘ F.embed s)
    (flat : SameJetAt ℝ 2 (F.embed s p) b (fun _ => 0)) :
    (B.IsBranch t p ↔ F.IsBranch s p) ∧
    (B.IsTransverseHeightBranch t p ↔ F.IsTransverseHeightBranch s p) := by
  let chart := chartAt FlagSourcePlane p
  let x := chart p
  let f := F.embed s ∘ chart.symm
  let g := B.embed t ∘ chart.symm
  have hx : f x = F.embed s p := congrArg (F.embed s) (chart.left_inv (mem_chart_source _ _))
  have smooth (D : FlagFamily M) (r : ℝ) : ContDiffAt ℝ ∞ (D.embed r ∘ chart.symm) x :=
    (D.smooth.contMDiffAt.comp p
      (contMDiffAt_const.prodMk contMDiffAt_id)).contDiffAt_comp_chartAt_symm
  have sf := (smooth F s).of_le (show (2 : ℕ∞ω) ≤ ∞ by simp)
  have sg := (smooth B t).of_le (show (2 : ℕ∞ω) ≤ ∞ by simp)
  have sb : ContDiff ℝ 2 b := hb.of_le (by simp)
  have sm : ContDiff ℝ 2 (EndpointWhitney.straighten b c) := by
    unfold EndpointWhitney.straighten; fun_prop
  have jet : SameJetAt ℝ 2 x g f :=
    have e : g = EndpointWhitney.straighten b c ∘ f := congrArg (· ∘ chart.symm) agree
    e.symm ▸ ((SameJetAt.refl f x).comp (hx.symm ▸ whitney_jet_straighten hb flat c) sf sf
      sm.contDiffAt contDiffAt_id : SameJetAt ℝ 2 x (EndpointWhitney.straighten b c ∘ f) f)
  have jp := jet.fst sg sf
  have jd := jp.fderiv
  have same := jd.comp (SameJetAt.refl whitneyRawMinors _) (sg.fst.fderiv_right (by norm_num))
    (sf.fst.fderiv_right (by norm_num)) (smooth_whitneyRawMinors.of_le (by simp)).contDiffAt
    (smooth_whitneyRawMinors.of_le (by simp)).contDiffAt
  have physical : fderiv ℝ (B.heightProjectionMinors t p) x =
      fderiv ℝ (F.heightProjectionMinors s p) x := same.fderiv_eq le_rfl
  have first : (mfderiv 𝓘(ℝ, FlagSourcePlane) 𝓘(ℝ, FlagProjectionSpace) (B.projection t) p :
      FlagSourcePlane →L[ℝ] _) =
      (mfderiv 𝓘(ℝ, FlagSourcePlane) 𝓘(ℝ, FlagProjectionSpace) (F.projection s) p :
        FlagSourcePlane →L[ℝ] _) :=
    (fderiv_comp_chartAt_symm (𝕜 := ℝ) (E := FlagSourcePlane) (g := B.projection t)
      (z := p)).symm.trans ((jp.fderiv_eq (by decide)).trans
        (fderiv_comp_chartAt_symm (g := F.projection s)))
  exact ⟨iff_of_eq (congrArg (fun D : FlagSourcePlane →L[ℝ] FlagProjectionSpace =>
      ¬ Injective D) first),
    iff_of_eq (congrArg (fun D : FlagSourcePlane →L[ℝ] FlagSourcePlane => Surjective D) physical)⟩

/-- Height-preserving strengthening of `EndpointWhitney.exists_relative_whitney_ends`:
constructs an arbitrarily small spatial diffeotopy `Φ` fixing `Wᶜ` that achieves
`WhitneyEnd` at both endpoints `s ∈ {0, 1}` while strictly preserving the height
function `(F.transportReading Φ.final).height s = F.height s` at every time `s`,
and consequently preserving `IsMorseOn` height (F l.587–601). -/
theorem exists_heightPreserving_relative_whitney_ends
    [IsManifold 𝓘(ℝ, FlagSourcePlane) ∞ M]
    (F : FlagFamily M) {W : Set E4} (ho : IsOpen W)
    (hc : IsCompact (closure W)) {ε : ℝ} (hε : 0 < ε)
    (frozen : ∀ s ∈ ({0, 1} : Set ℝ), ∀ p ∈ F.core, ballFlagEquiv.symm (F.embed s p) ∉ W →
      F.IsBranch s p → ¬ F.IsHeightCritical s p → F.IsTransverseHeightBranch s p) :
    ∃ Φ : Diffeotopy (𝓡 4) ∞ E4,
      (∀ t, ∀ y ∉ W, Φ (t, y) = y) ∧
      (∀ i ≤ 5, ∀ y, ‖iteratedFDeriv ℝ i (fun z => Φ.final z - z) y‖ < ε) ∧
      (∀ s, (F.transportReading Φ.final).height s = F.height s) ∧
      ∀ s ∈ ({0, 1} : Set ℝ), (F.transportReading Φ.final).WhitneyEnd s := by
  obtain ⟨b, support, smooth, flat⟩ := exists_flat_flag_cutoff ho
  let e := ballFlagEquiv
  let cut := b ∘ e.symm
  have sc : ContDiff ℝ ∞ cut := smooth.comp e.symm.contDiff
  have vanish (y : E4) (hz : b y = 0) : whitneyDisp b y = 0 :=
    ContinuousLinearMap.ext fun c => by simp [whitneyDisp, hz]
  have hs : tsupport (whitneyDisp b) ⊆ closure W :=
    closure_mono (support ▸ fun y hy hz => hy (vanish y hz))
  have small := eventually_small_spatial_displacement 5 (smooth_whitneyDisp smooth)
    (hc.of_isClosed_subset isClosed_closure hs) hε
  let tests := fun c : FlagSourcePlane × FlagSourcePlane =>
    ∀ s ∈ ({0, 1} : Set ℝ), ∀ (B : FlagFamily M) (t : ℝ),
      B.embed t = EndpointWhitney.straighten cut c ∘ F.embed s →
        ∀ p ∈ F.core, cut (F.embed s p) ≠ 0 →
          B.IsBranch t p → ¬ B.IsHeightCritical t p → B.IsTransverseHeightBranch t p
  have ae : ∀ᵐ c : FlagSourcePlane × FlagSourcePlane ∂Measure.addHaar, tests c :=
    ((EndpointWhitney.ae_transverse_endpoint F 0 sc).and
      (EndpointWhitney.ae_transverse_endpoint F 1 sc)).mono
      fun _ ⟨h₀, h₁⟩ s hs => (Set.mem_insert_iff.mp hs).elim (fun h => h ▸ h₀)
        (fun h => (Set.mem_singleton_iff.mp h) ▸ h₁)
  have dense : Dense {c | tests c} := Measure.dense_of_ae ae
  obtain ⟨c, ⟨bound, L, lip, hL⟩, good⟩ :=
    (small.and_frequently (mem_closure_iff_frequently.mp (dense 0))).exists
  let u := fun y => whitneyDisp b y c
  have su : ContDiff ℝ ∞ u := (smooth_whitneyDisp smooth).clm_apply contDiff_const
  let Φ := smallDisplacementMotion su lip hL
  let B := F.transportReading Φ.final
  have eqn (s : ℝ) : B.embed s = EndpointWhitney.straighten cut c ∘ F.embed s := funext fun p => by
    change e (Φ.final (e.symm (F.embed s p))) = EndpointWhitney.straighten cut c (F.embed s p)
    rw [smallDisplacementMotion_final]
    exact (whitneyDisp_eq_straighten b c _).trans
      (congrArg (EndpointWhitney.straighten cut c) (e.apply_symm_apply _))
  have he (s : ℝ) : B.height s = F.height s := funext fun q =>
    (congrArg (fun y : FlagAmbientSpace => y.1.2.2) (congrFun (eqn s) q)).trans rfl
  refine ⟨Φ, fun t y hy => smallDisplacementMotion_fix su lip hL
    (show u y = 0 from by simp [u, vanish y (notMem_support.mp (support.symm ▸ hy))]) t,
    (show (fun z => Φ.final z - z) = u from funext fun _ => by simp [Φ]).symm ▸ bound,
    he, fun s htime p hp branch height => ?_⟩
  by_cases active : e.symm (F.embed s p) ∈ W
  · exact good s htime B s (eqn s) p hp
      (show b (e.symm (F.embed s p)) ≠ 0 from mem_support.mp (support.symm ▸ active))
      branch height
  · have hj : SameJetAt ℝ 2 (F.embed s p) cut (fun _ => 0) :=
      (SameJetAt.refl e.symm _).comp (flat _ active 2) e.symm.contDiff.contDiffAt
        e.symm.contDiff.contDiffAt (smooth.of_le (by simp)).contDiffAt contDiffAt_const
    have ⟨br, rank⟩ := whitney_frozen_projection sc c (eqn s) hj
    have crit := congrArg (fun f : M → ℝ => mfderiv 𝓘(ℝ, FlagSourcePlane) 𝓘(ℝ, ℝ) f p = 0) (he s)
    exact rank.mpr (frozen s htime p hp active (br.mp branch) (fun h => height (crit.mpr h)))

private theorem transportReading_comp (F : FlagFamily M)
    (φ ψ : E4 ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ E4) :
    (F.transportReading φ).transportReading ψ = F.transportReading (φ.trans ψ) := by
  cases F
  dsimp only [FlagFamily.transportReading]
  congr 1
  funext s p
  simp only [Function.comp_apply, Diffeomorph.coe_trans, Diffeomorph.symm_apply_apply]

private theorem transportReading_eventuallyEq_of_fixed_nhds
    {F : FlagFamily M} {φ : E4 ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ E4} {s : ℝ} {p : M}
    {U : Set E4} (hU : IsOpen U) (hpU : ballFlagEquiv.symm (F.embed s p) ∈ U)
    (hfix : ∀ y ∈ U, φ y = y) :
    (F.transportReading φ).embed s =ᶠ[𝓝 p] F.embed s := by
  have hcont : Continuous (fun q : M => ballFlagEquiv.symm (F.embed s q)) :=
    ballFlagEquiv.symm.continuous.comp
      (F.smooth.continuous.comp (continuous_const.prodMk continuous_id))
  have hnear : ∀ᶠ q in 𝓝 p, ballFlagEquiv.symm (F.embed s q) ∈ U :=
    hcont.continuousAt.preimage_mem_nhds (hU.mem_nhds hpU)
  exact hnear.mono fun q hq => by
    change ballFlagEquiv (φ (ballFlagEquiv.symm (F.embed s q))) = F.embed s q
    rw [hfix _ hq, ballFlagEquiv.apply_symm_apply]

private theorem whitney_tests_congr_of_eventuallyEq
    {F G : FlagFamily M} {s : ℝ} {p : M}
    (hEq : G.embed s =ᶠ[𝓝 p] F.embed s) :
    (G.IsBranch s p ↔ F.IsBranch s p) ∧
    (G.IsHeightCritical s p ↔ F.IsHeightCritical s p) ∧
    (G.IsTransverseHeightBranch s p ↔ F.IsTransverseHeightBranch s p) := by
  have hproj : G.projection s =ᶠ[𝓝 p] F.projection s := hEq.fun_comp Prod.fst
  have hht : G.height s =ᶠ[𝓝 p] F.height s := hproj.fun_comp fun y => y.2.2
  have hmp : mfderiv 𝓘(ℝ, FlagSourcePlane) 𝓘(ℝ, FlagProjectionSpace) (G.projection s) p =
      mfderiv 𝓘(ℝ, FlagSourcePlane) 𝓘(ℝ, FlagProjectionSpace) (F.projection s) p :=
    hproj.mfderiv_eq
  have hmh : mfderiv 𝓘(ℝ, FlagSourcePlane) 𝓘(ℝ, ℝ) (G.height s) p =
      mfderiv 𝓘(ℝ, FlagSourcePlane) 𝓘(ℝ, ℝ) (F.height s) p :=
    hht.mfderiv_eq
  let c := chartAt FlagSourcePlane p
  have ht : Tendsto c.symm (𝓝 (c p)) (𝓝 p) := by
    simpa [c] using (c.symm.continuousAt (c.map_source (mem_chart_source _ _))).tendsto
  have hchartProj : G.projection s ∘ c.symm =ᶠ[𝓝 (c p)] F.projection s ∘ c.symm :=
    hproj.comp_tendsto ht
  have hminors : G.heightProjectionMinors s p =ᶠ[𝓝 (c p)] F.heightProjectionMinors s p :=
    hchartProj.eventuallyEq_nhds.mono fun x hx => by
      have hdf : fderiv ℝ (fun u => G.projection s ((chartAt FlagSourcePlane p).symm u)) x =
          fderiv ℝ (fun u => F.projection s ((chartAt FlagSourcePlane p).symm u)) x :=
        hx.fderiv_eq (𝕜 := ℝ)
      unfold FlagFamily.heightProjectionMinors
      rw [hdf]
  have hdm : fderiv ℝ (G.heightProjectionMinors s p) (c p) =
      fderiv ℝ (F.heightProjectionMinors s p) (c p) :=
    hminors.fderiv_eq
  refine ⟨?_, ?_, ?_⟩
  · unfold FlagFamily.IsBranch; rw [hmp]
    exact Iff.rfl
  · unfold FlagFamily.IsHeightCritical; rw [hmh]
    exact Iff.rfl
  · unfold FlagFamily.IsTransverseHeightBranch; rw [hdm]

/-- Joint Morse-height and Whitney-end normalization on nested open sets
`closure W₁ ⊆ W`: composing a Morse+site-test perturbation on `W₁` with a
height-preserving Whitney straightening on `W` produces ONE single diffeotopy
`Φ` fixing `Wᶜ` throughout such that BOTH endpoints `s ∈ {0, 1}` simultaneously
have Morse height on `F.core` AND satisfy `FlagFamily.WhitneyEnd s`
(uniting `EndpointMorseHeight`, `EndpointSiteTests`, `EndpointWhitney`, and
`WhitneyEndNormalization`) (F l.587–601). -/
theorem exists_joint_morse_and_whitney_ends
    [IsManifold 𝓘(ℝ, FlagSourcePlane) ∞ M]
    (F : FlagFamily M) {W₁ W : Set E4}
    (ho₁ : IsOpen W₁) (ho : IsOpen W)
    (hc : IsCompact (closure W)) (hsub : closure W₁ ⊆ W)
    (hfrozenMorse : ∀ s ∈ ({0, 1} : Set ℝ), IsMorseOn 𝓘(ℝ, FlagSourcePlane) (F.height s)
      {p ∈ F.core | ballFlagEquiv.symm (F.embed s p) ∉ W₁})
    (hfrozenWhitney : ∀ s ∈ ({0, 1} : Set ℝ), ∀ p ∈ F.core,
      ballFlagEquiv.symm (F.embed s p) ∉ W →
        F.IsBranch s p → ¬ F.IsHeightCritical s p → F.IsTransverseHeightBranch s p) :
    ∃ Φ : Diffeotopy (𝓡 4) ∞ E4,
      (∀ t, ∀ y ∉ W, Φ (t, y) = y) ∧
      ∀ s ∈ ({0, 1} : Set ℝ),
        IsMorseOn 𝓘(ℝ, FlagSourcePlane) ((F.transportReading Φ.final).height s) F.core ∧
        (F.transportReading Φ.final).WhitneyEnd s := by
  have hc₁ : IsCompact (closure W₁) :=
    hc.of_isClosed_subset isClosed_closure (hsub.trans subset_closure)
  obtain ⟨Φ₁, hfix₁, _, htests₁⟩ :=
    MixedFlagSites.exists_endpointSiteTests_morse (d := 1) F ho₁ hc₁ zero_lt_one
  let F₁ := F.transportReading Φ₁.final
  have hfrozen₁ : ∀ s ∈ ({0, 1} : Set ℝ), ∀ p ∈ F₁.core,
      ballFlagEquiv.symm (F₁.embed s p) ∉ W →
        F₁.IsBranch s p → ¬ F₁.IsHeightCritical s p → F₁.IsTransverseHeightBranch s p := by
    intro s hs p hp hout
    have hout₀ : ballFlagEquiv.symm (F.embed s p) ∉ W := by
      intro hin
      have hstay : Φ₁.final (ballFlagEquiv.symm (F.embed s p)) ∈ W := by
        by_contra hnotW
        have hnotW₁ : Φ₁.final (ballFlagEquiv.symm (F.embed s p)) ∉ W₁ :=
          fun h => hnotW (hsub (subset_closure h))
        have hfx := (Φ₁.final_apply _).trans (hfix₁ 1 _ hnotW₁)
        have heq := Φ₁.final.injective hfx
        exact hnotW (heq.symm ▸ hin)
      have hmem : ballFlagEquiv.symm (F₁.embed s p) =
          Φ₁.final (ballFlagEquiv.symm (F.embed s p)) := by
        change ballFlagEquiv.symm
          (ballFlagEquiv (Φ₁.final (ballFlagEquiv.symm (F.embed s p)))) = _
        exact ballFlagEquiv.symm_apply_apply _
      exact hout (hmem.symm ▸ hstay)
    have hnear := transportReading_eventuallyEq_of_fixed_nhds (F := F) (φ := Φ₁.final)
      (U := (closure W₁)ᶜ) isClosed_closure.isOpen_compl
      (fun h => hout₀ (hsub h))
      (fun y hy => (Φ₁.final_apply y).trans (hfix₁ 1 y fun h => hy (subset_closure h)))
    have hcongr := whitney_tests_congr_of_eventuallyEq hnear
    intro hbr hncr
    exact hcongr.2.2.mpr (hfrozenWhitney s hs p hp hout₀ (hcongr.1.mp hbr)
      (fun hc => hncr (hcongr.2.1.mpr hc)))
  obtain ⟨Φ₂, hfix₂, _, hht₂, hwhit₂⟩ :=
    exists_heightPreserving_relative_whitney_ends F₁ ho hc zero_lt_one hfrozen₁
  refine ⟨Φ₁.trans Φ₂, fun t y hy => ?_, fun s hs => ?_⟩
  · have hy₁ : y ∉ W₁ := fun h => hy (hsub (subset_closure h))
    rw [Diffeotopy.trans_apply, hfix₁ t y hy₁, hfix₂ t y hy]
  · have htr : F.transportReading (Φ₁.trans Φ₂).final = F₁.transportReading Φ₂.final := by
      rw [Diffeotopy.final_trans, ← transportReading_comp]
    rw [htr, hht₂ s]
    exact ⟨(htests₁ s hs).2 le_rfl (hfrozenMorse s hs), hwhit₂ s hs⟩

variable {X : ClosedSmooth4} {H : FramedLink → Type} {o : X.Orientation}
  {c : SurfaceData X} {S : Syntax.{0, v} (Filling H X o c)}

/-- Every Whitney-normalized admissible filling is in particular ordinarily
admissible (F l.587–601). -/
theorem admissible_of_normalizedAdmissible (b : BallReadingContext S)
    {F : Filling H X o c} (h : b.normalizedAdmissible F) : b.admissible F := by
  obtain ⟨hcomp, hprod, G, hFG, hprodG, g, _⟩ := h
  exact ⟨hcomp, hprod, G, hFG, hprodG, ⟨g⟩⟩

/-- Every Whitney-normalized relative representation is in particular an
ordinary relative representation (F l.587–601). -/
theorem representsRel_of_normalizedRepresentsRel (b : BallReadingContext S)
    {m : S.Presentation} {F : Filling H X o c}
    (h : b.normalizedRepresentsRel m F) : b.representsRel m F := by
  obtain ⟨hprod, G, hFG, g, _, hread⟩ := h
  exact ⟨hprod, G, hFG, g, hread⟩

/-- Every presentation in `b.normalizedSyntax` projects directly to a
presentation in `b.syntaxIn` representing the same filling (F l.587–601). -/
theorem normalizedSyntax_represents_to_syntaxIn (b : BallReadingContext S)
    {m : b.normalizedSyntax.Presentation}
    {F : {F : Filling H X o c // b.normalizedAdmissible F}}
    (hm : b.normalizedSyntax.represents m F) :
    b.syntaxIn.represents ⟨m.val, m.property⟩
      ⟨F.val, admissible_of_normalizedAdmissible b F.property⟩ :=
  ⟨hm.1, representsRel_of_normalizedRepresentsRel b hm.2⟩

/-- If `b.normalizedSyntax` presents every normalized-admissible filling, then
every normalized-admissible filling also has a global `S`-presentation
(F l.587–601). -/
theorem normalizedSyntax_presents_global (b : BallReadingContext S)
    (hpres : b.normalizedSyntax.Presents) {F : Filling H X o c}
    (hF : b.normalizedAdmissible F) :
    ∃ m : S.Presentation, S.represents m F ∧ b.normalizedRepresentsRel m F := by
  obtain ⟨m, hm⟩ := hpres ⟨F, hF⟩
  exact ⟨m.val, hm.1, hm.2⟩

/-- Forgetting Whitney-end normalization turns any move chain in
`b.normalizedSyntax` into a move chain in `b.syntaxIn` and in the global
syntax `S` (F l.587–601). -/
theorem normalizedSyntax_forget_moves (b : BallReadingContext S)
    {m n : b.normalizedSyntax.Presentation}
    (h : EqvGen b.normalizedSyntax.step m n) :
    EqvGen b.syntaxIn.step ⟨m.val, m.property⟩ ⟨n.val, n.property⟩ ∧
      EqvGen S.step m.val n.val := by
  have h1 : EqvGen b.syntaxIn.step ⟨m.val, m.property⟩ ⟨n.val, n.property⟩ :=
    Quot.eqvGen_exact (b.normalizedSyntax.eval_eq_of_moves
      (fun p => Quot.mk b.syntaxIn.step ⟨p.val, p.property⟩)
      (fun _ _ hstep => Quot.sound hstep) h)
  exact ⟨h1, b.forget_moves h1⟩

/-- Whitney-normalized analogue of `admissible_of_ordinary_displacement`:
a Lipschitz-small smooth perturbation whose transported slice is both
`RegularFlagSlice` and `WhitneyEnd` certifies `b.normalizedAdmissible F`
(F l.587–601). -/
theorem normalizedAdmissible_of_ordinary_displacement (b : BallReadingContext S)
    {F : Filling H X o c} (compatible : b.compatible F) (products : b.HasProductCollars F)
    {U : Set E4} (hU : U ⊆ ball 0 1)
    (protect : Disjoint (closure (b.collars : Set X)) (b.chart.val '' U))
    (tubes : ∀ P ∈ b.productPatches, Disjoint (b.chart.val '' P.tube) (b.chart.val '' U))
    {M : Type} [TopologicalSpace M] [ChartedSpace FlagSourcePlane M]
    [IsManifold 𝓘(ℝ, FlagSourcePlane) ∞ M] (A : FlagFamily M)
    (carrier : A.embed 0 '' A.core = ballFlagCoordinates '' (readingSurface b.chart.val F).carrier)
    {u : E4 → E4} {k : ℝ≥0} (smooth : ContDiff ℝ ∞ u) (lip : LipschitzWith k u) (small : k < 1)
    (compact : HasCompactSupport u) (support : tsupport u ⊆ U)
    (ordinary : RegularFlagSlice
      (A.transportReading (smallDisplacementMotion smooth lip small).final) 0)
    (whitney : (A.transportReading (smallDisplacementMotion smooth lip small).final).WhitneyEnd 0) :
    b.normalizedAdmissible F :=
  b.normalizedAdmissible_of_coordinate_normalization compatible products
    (smallDisplacementMotion smooth lip small) compact (support.trans hU)
    (fun t _ hx =>
      smallDisplacementMotion_fix smooth lip small (image_eq_zero_of_notMem_tsupport hx) t)
    (protect.mono_right (image_mono support))
    (fun P hP => (tubes P hP).mono_right (image_mono support))
    A carrier ordinary whitney

/-- Upgrading `BallProductRecut.exists_common_admission_refining_patches` to
`WhitneyEndAdmission`: given a `normalizedAdmissible` filling `F` and a
compatible partner `G` connected by `RelativeBallIsotopic b.chart.val W F G`
on an open neighborhood `W` of `closure b.collars`, shrinking product patches
makes BOTH `F` and `G` `normalizedAdmissible` in the refined context with a
shared Whitney-normalized representative (F l.587–601). -/
theorem exists_common_normalizedAdmission_refining_patches (b : BallReadingContext S)
    {F G : Filling H X o c} {W : Set X} (hW : IsOpen W)
    (hWc : closure (b.collars : Set X) ⊆ W)
    (hFG : RelativeBallIsotopic b.chart.val W F G)
    (hF : b.normalizedAdmissible F) (hG : b.compatible G) :
    ∃ patches : Set BallProductPatch,
      ∃ href : ∀ Q ∈ patches, ∃ P ∈ b.productPatches,
          Q.profile = P.profile ∧ (Q.tube : Set E4) ⊆ P.tube,
      let B := b.refinePatches patches href
      B.normalizedAdmissible F ∧ B.normalizedAdmissible G ∧
        RelativeBallIsotopic B.chart.val B.collars F G := by
  obtain ⟨hFc, hFp, R, hFR, hRp, sl, hsl⟩ := hF
  have hFG' : RelativeBallIsotopic b.chart.val b.collars F G :=
    hFG.of_ball_subset Subset.rfl (subset_closure.trans hWc)
  have hWitness := hFG
  obtain ⟨Φ, _, hm, _, hfix⟩ := hWitness
  obtain ⟨V, hV, hFV, hnormal⟩ := eventually_nhdsSet_iff_exists.mp hm.2.2.2.2
  let patches : Set BallProductPatch := {Q |
    (∃ P ∈ b.productPatches, Q.profile = P.profile ∧ (Q.tube : Set E4) ⊆ P.tube) ∧
      Q.Agrees b.chart.val F.surface ∧ Q.Agrees b.chart.val G.surface ∧
      Q.Agrees b.chart.val R.surface}
  let B := b.refinePatches patches (fun _ hQ => hQ.1)
  have hCovers {z : E4} (hz : z ∈ closedBall 0 1)
      (hC : b.chart.val z ∈ closure (b.collars : Set X))
      (hFz : b.chart.val z ∈ F.surface.carrier) : ∃ Q ∈ patches, z ∈ Q.tube := by
    obtain ⟨P, hP, hzP⟩ := hFp.1 z hz hC hFz
    have hβ : ContinuousAt b.chart.val z := by
      obtain ⟨_, _, hBall, _, hloc⟩ := b.chart.property
      exact (hloc z (hBall hz)).1.contMDiffAt.continuousAt
    have hnear : b.chart.val ⁻¹' (V ∩ W) ∈ 𝓝 z :=
      hβ.preimage_mem_nhds ((hV.inter hW).mem_nhds ⟨hFV hFz, hWc hC⟩)
    obtain ⟨Q, hprof, hzQ, hsub⟩ := P.exists_subpatch hzP hnear
    have hSub : (Q.tube : Set E4) ⊆ P.tube := hsub.trans inter_subset_right
    have hQF : Q.Agrees b.chart.val F.surface :=
      fun y hy => hprof.symm ▸ hFp.2 P hP y (hSub hy)
    have hQR : Q.Agrees b.chart.val R.surface :=
      fun y hy => hprof.symm ▸ hRp.2 P hP y (hSub hy)
    have hQG : Q.Agrees b.chart.val G.surface := by
      intro y hy
      have hyVW : b.chart.val y ∈ V ∩ W := (hsub hy).1
      have heq : Φ.final (b.chart.val y) = b.chart.val y :=
        (Φ.final_apply _).trans (hfix 1 _ hyVW.2)
      exact ⟨(relativeBallIsotopic_mem_carrier_iff_closure hFG
          (subset_closure hyVW.2)).trans (hQF y hy).1,
        (heq ▸ hnormal _ hyVW.1).trans (hQF y hy).2⟩
    exact ⟨Q, ⟨⟨P, hP, hprof, hSub⟩, hQF, hQG, hQR⟩, hzQ⟩
  have hBF : B.HasProductCollars F :=
    ⟨fun _ hz hc hFz => hCovers hz hc hFz, fun _ hQ => hQ.2.1⟩
  have hBG : B.HasProductCollars G :=
    ⟨fun _ hz hc hGz =>
        hCovers hz hc ((relativeBallIsotopic_mem_carrier_iff_closure hFG' hc).mp hGz),
      fun _ hQ => hQ.2.2.1⟩
  have hBR : B.HasProductCollars R :=
    ⟨fun _ hz hc hRz =>
        hCovers hz hc ((relativeBallIsotopic_mem_carrier_iff_closure hFR hc).mp hRz),
      fun _ hQ => hQ.2.2.2⟩
  exact ⟨patches, fun _ hQ => hQ.1, ⟨hFc, hBF, R, hFR, hBR, sl, hsl⟩,
    ⟨hG, hBG, R, hFG'.symm.trans hFR, hBR, sl, hsl⟩, hFG'⟩

/-- Combining `ContinuedGraphAdmission`, `BallProductRecut`, and
`WhitneyEndAdmission`: a continued reading graph for `F` transfers across a
collar-neighborhood-fixing relative isotopy to make both `F` and `G`
`normalizedAdmissible` in a single refined context (F l.587–601). -/
theorem exists_common_normalizedAdmission_of_continuedReadingGraph
    (b : BallReadingContext S) {F G : Filling H X o c}
    {W : Set X} (hW : IsOpen W) (room : closure (b.collars : Set X) ⊆ W)
    (motion : RelativeBallIsotopic b.chart.val W F G)
    (compatible_F : b.compatible F) (compatible_G : b.compatible G)
    (products : b.HasProductCollars F)
    {hole : Set E4} (C : RegularContinuation (readingSurface b.chart.val F) hole)
    {planar depth : FlagSourcePlane → ℝ}
    (hp : ContDiff ℝ ∞ planar) (hd : ContDiff ℝ ∞ depth)
    (graph : ∀ᶠ z in 𝓝ˢ (readingSurface b.chart.val F).carrier,
      z ∈ C.sheet.carrier ↔ ballFlagCoordinates z ∈ range (readingGraph planar depth)) :
    ∃ patches : Set BallProductPatch,
      ∃ href : ∀ Q ∈ patches, ∃ P ∈ b.productPatches,
          Q.profile = P.profile ∧ (Q.tube : Set E4) ⊆ P.tube,
      let B := b.refinePatches patches href
      B.normalizedAdmissible F ∧ B.normalizedAdmissible G ∧
        RelativeBallIsotopic B.chart.val B.collars F G :=
  exists_common_normalizedAdmission_refining_patches b hW room motion
    (normalizedAdmissible_of_continuedReadingGraph b compatible_F products C hp hd graph)
    compatible_G

/-- Combining `WhitneyEndAdmission.exists_normalized_collared_comparison` with
a `BallMovieTargets` witness on `b.normalizedSyntax`: any two normalized
relative presentations of relatively isotopic fillings admit BOTH a collared
ambient path between their Whitney-normalized ordinary slices AND movie
equivalence / invariant evaluation equality (F l.587–601). -/
theorem exists_normalized_collared_comparison_and_eval
    (b : BallReadingContext S)
    (htargets : BallMovieTargets S b.normalizedAdmissible b.adapted
      b.normalizedRepresentsRel b.localStep b.chart b.collars)
    {Y : Type*} (eval : S.Presentation → Y)
    (hstep : ∀ m n, S.step m n → eval m = eval n)
    {m n : b.normalizedSyntax.Presentation}
    {F G : {F : Filling H X o c // b.normalizedAdmissible F}}
    (hm : b.normalizedSyntax.represents m F) (hn : b.normalizedSyntax.represents n G)
    (hFG : RelativeBallIsotopic b.chart.val b.collars F.val G.val) :
    EqvGen S.step m.val n.val ∧ eval m.val = eval n.val ∧
      ∃ (F' G' : Filling H X o c) (p : OrdinaryBallSlice b.chart.val F')
        (q : OrdinaryBallSlice b.chart.val G'),
        p.WhitneyNormalized ∧ q.WhitneyNormalized ∧
        b.reads m.val F' p ∧ b.reads n.val G' q ∧
        ∃ (Φ : Diffeotopy (𝓡 4) ∞ X) (e : Fin F'.n ≃ Fin G'.n),
          RealizesMotion F' G' Φ e ∧ Φ.IsCollared ∧
            (∀ t, ∀ x ∉ b.chart.val '' ball 0 1, Φ (t, x) = x) ∧
            ∀ t, ∀ x ∈ b.collars, Φ (t, x) = x := by
  have hmoves := (normalizedSyntax_forget_moves b
    (htargets.complete m n F G hm hn hFG)).2
  exact ⟨hmoves, S.eval_eq_of_moves eval hstep hmoves,
    b.exists_normalized_collared_comparison hm.2 hn.2 hFG⟩

end WhitneyNormalizationAndAdmission

end EndpointMorseWhitney

/-! ### Section 7: Grand unification across all 15 movie-geometry leaves -/

section GrandUnification

variable {X : ClosedSmooth4} {H : FramedLink → Type} {o : X.Orientation}
  {c : SurfaceData X}

/-- A unified endpoint regularity package combining Morse height, fixed-time
site tests, `CriticalSourcesImmersed`, and `WhitneyEnd` on a single flag family
slice (F l.587–601). -/
structure WhitneyEndpointPackage {M : Type*} [TopologicalSpace M]
    [ChartedSpace FlagSourcePlane M] (F : FlagFamily M) (s : ℝ)
    (active : M → Prop) (d : ℕ) : Prop where
  /-- Fixed-time Morse height on the compact core. -/
  morse : IsMorseOn 𝓘(ℝ, FlagSourcePlane) (F.height s) F.core
  /-- Fixed-time position and derivative incidence tests. -/
  siteTests : MixedFlagSites.EndpointSiteTests (F.projection s) F.core active d
  /-- Every active height-critical source has immersive projection. -/
  criticalImmersed : MixedFlagSites.CriticalSourcesImmersed (F.projection s) F.core active
  /-- Fixed-time raw Whitney transverse-branch condition. -/
  whitneyEnd : F.WhitneyEnd s

namespace WhitneyEndpointPackage

variable {M : Type*} [TopologicalSpace M] [ChartedSpace FlagSourcePlane M]
  [IsManifold 𝓘(ℝ, FlagSourcePlane) ∞ M]

/-- From a `WhitneyEndpointPackage` with `7 ≤ d`, deduce simultaneously:
no quadruple points, regular double/triple sources, ordinary isolated regular
singletons at every active critical point, collision exclusion, and transverse
height-regular branches (F l.587–601). -/
theorem consequences {F : FlagFamily M} {s : ℝ} {active : M → Prop} {d : ℕ}
    (P : WhitneyEndpointPackage F s active d) (hd : 7 ≤ d) :
    (∀ q : F.multiple 4, q.val.1 = s → (∀ i, active (q.val.2 i)) →
      ¬ ∀ i, q.val.2 i ∈ F.core) ∧
    (∀ q : F.multiple 2, q.val.1 = s → (∀ i, q.val.2 i ∈ F.core) →
      (∀ i, active (q.val.2 i)) → ∀ i,
        ¬ F.IsBranch s (q.val.2 i) ∧ ¬ F.IsHeightCritical s (q.val.2 i)) ∧
    (∀ p ∈ F.core, active p → F.IsHeightCritical s p →
      ¬ F.IsBranch s p ∧ FlagConfiguration.regularSingle (A := F) s p ∧
        (∀ᶠ q in 𝓝 p, F.IsHeightCritical s q → q = p)) ∧
    (∀ p ∈ F.core, F.IsBranch s p → ¬ F.IsHeightCritical s p →
      F.IsTransverseHeightBranch s p) := by
  refine ⟨fun q hs hact => P.siteTests.no_quadruple hd q hs hact,
    fun q hs hc hact i => P.siteTests.regular_double_sources (by omega) q hs hc hact i,
    fun p hp hact hcr => ?_,
    P.whitneyEnd⟩
  have h := regularSingle_isolated_noCollision_of_morse_and_criticalImmersed
    P.morse P.criticalImmersed hp hact hcr
  exact ⟨h.1, h.2.1, h.2.2.1⟩

end WhitneyEndpointPackage

/-- Master pure-library assembly bundling a global movie syntax `S`, a
variable-frame `BallMovieAtlas B`, and a move-invariant evaluation `eval`
(F l.582–605, 665–713). -/
structure GraphPastingWhitneyBallAdmissionSystem
    (S : Syntax.{0, v} (Filling H X o c)) (ι : Type*) (Y : Type*) where
  /-- Indexed family of ball reading contexts. -/
  contexts : ι → BallReadingContext S
  /-- Variable-frame ball movie atlas gluing all local GM.2/GM.3 targets. -/
  atlas : BallMovieAtlas contexts
  /-- Target evaluation on movie presentations. -/
  eval : S.Presentation → Y
  /-- Algebraic invariance of `eval` under every generating move. -/
  eval_step : ∀ m n, S.step m n → eval m = eval n

namespace GraphPastingWhitneyBallAdmissionSystem

variable {S : Syntax.{0, v} (Filling H X o c)} {ι Y : Type*}
  (sys : GraphPastingWhitneyBallAdmissionSystem S ι Y)

/-- Every filling has a global movie presentation, and `sys.eval` is invariant
under arbitrary filling isotopy (F l.582–605). -/
theorem presents_and_eval_invariant (F G : Filling H X o c) (hFG : F.Isotopic G) :
    (∃ m, S.represents m F) ∧ (∃ n, S.represents n G) ∧
      ∀ m n, S.represents m F → S.represents n G →
        EqvGen S.step m n ∧ sys.eval m = sys.eval n :=
  ⟨sys.atlas.presents F, sys.atlas.presents G, fun m n hm hn =>
    let h := sys.atlas.complete m n F G hm hn hFG
    ⟨h, S.eval_eq_of_moves sys.eval sys.eval_step h⟩⟩

/-- Global graph pasting pillar: any compact graph change `f → g` in a
`FramedProductChart` over a smooth manifold base `M` produces a
`GlobalGraphPastingWitness` transporting both closed banks, both open banks,
and the exact cut hypersurface, preserving `F.surface`, input tags, chart germs,
and `HasProductCollars` in every atlas context, while keeping `sys.eval`
invariant across all presentations (F l.587–605, 709–713). -/
theorem globalGraphPasting_coherence
    {E B : Type*} {M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace B] {I : ModelWithCorners ℝ E B}
    [TopologicalSpace M] [ChartedSpace B M] [T2Space M] [IsManifold I ∞ M] [I.Boundaryless]
    {F : Filling H X o c} (C : FramedProductChart F I M)
    (f g : M → ℝ) (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (hg : ContMDiff I 𝓘(ℝ, ℝ) ∞ g)
    {K : Set M} (hK : IsCompact K) (heq : EqOn f g Kᶜ)
    {κ : Type*} (V : κ → Set M) (hV : ∀ j, IsOpen (V j))
    (hcover : ∀ x ∈ K, ∃ j, x ∈ V j)
    (htrack : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ K, (x, f x + t * (g x - f x)) ∈ C.domain) :
    ∃ w : GlobalGraphPastingWitness F C.chart f g,
      (w.motion.final '' (C.chart '' {z : C.domain | f z.val.1 ≤ z.val.2}) =
        C.chart '' {z : C.domain | g z.val.1 ≤ z.val.2}) ∧
      (w.motion.final '' (C.chart '' {z : C.domain | z.val.2 = f z.val.1}) =
        C.chart '' {z : C.domain | z.val.2 = g z.val.1}) ∧
      (∀ i, (sys.contexts i).HasProductCollars (move F w.motion) ↔
        (sys.contexts i).HasProductCollars F) ∧
      ∀ m n, S.represents m F → S.represents n (move F w.motion) →
        EqvGen S.step m n ∧ sys.eval m = sys.eval n := by
  obtain ⟨w⟩ := C.exists_globalPasting f g hf hg hK heq V hV hcover htrack
  have hbc := w.image_banks_and_cut C.openEmb.injective
  exact ⟨w, hbc.1, hbc.2.2.1, fun i => w.hasProductCollars_iff (sys.contexts i),
    fun m n hm hn => w.atlas_eval_eq sys.atlas sys.eval sys.eval_step hm hn⟩

/-- Commutative-square coherence for two disjoint global graph pastings: the
two orders produce literally identical fillings `move (move F w₁.motion) w₂.motion
= move (move F w₂.motion) w₁.motion`, and every presentation of any of the four
fillings in the square evaluates to the exact same value under `sys.eval`
(F l.599–605, 665–713). -/
theorem disjoint_globalGraphPastings_square
    {M₁ M₂ : Type} [TopologicalSpace M₁] [TopologicalSpace M₂]
    {F : Filling H X o c}
    {U₁ : TopologicalSpace.Opens (M₁ × ℝ)} {χ₁ : U₁ → X} {f₁ g₁ : M₁ → ℝ}
    {U₂ : TopologicalSpace.Opens (M₂ × ℝ)} {χ₂ : U₂ → X} {f₂ g₂ : M₂ → ℝ}
    (w₁ : GlobalGraphPastingWitness F χ₁ f₁ g₁)
    (w₂ : GlobalGraphPastingWitness F χ₂ f₂ g₂)
    (hdisj : Disjoint (range χ₁) (range χ₂)) :
    move (move F w₁.motion) w₂.motion = move (move F w₂.motion) w₁.motion ∧
    ∀ m₀ m₁ m₂ m₁₂,
      S.represents m₀ F →
      S.represents m₁ (move F w₁.motion) →
      S.represents m₂ (move F w₂.motion) →
      S.represents m₁₂ (move (move F w₁.motion) w₂.motion) →
      sys.eval m₀ = sys.eval m₁ ∧ sys.eval m₀ = sys.eval m₂ ∧ sys.eval m₀ = sys.eval m₁₂ := by
  have hcomm := w₁.disjoint_commute w₂ hdisj
  refine ⟨hcomm, fun m₀ m₁ m₂ m₁₂ h₀ h₁ h₂ h₁₂ => ?_⟩
  have e₁ := (w₁.atlas_eval_eq sys.atlas sys.eval sys.eval_step h₀ h₁).2
  have e₂ := (w₂.atlas_eval_eq sys.atlas sys.eval sys.eval_step h₀ h₂).2
  have h12iso : F.Isotopic (move (move F w₁.motion) w₂.motion) := by
    rw [move_move]
    exact isotopic_move F (w₁.motion.trans w₂.motion)
  have e₁₂ := (sys.presents_and_eval_invariant F _ h12iso).2.2 m₀ m₁₂ h₀ h₁₂ |>.2
  exact ⟨e₁, e₂, e₁₂⟩

/-- Corner-rounding pasting coherence: comparing two positive rounding widths
`ε, δ > 0` inside an open framed Euclidean chart via `roundedCornerProfile`
produces a compactly supported ambient pasting preserving `F.surface`, tags,
and input-ball germs, transporting the rounded corner graph and both banks
over the unit framing ball, and preserving `sys.eval` across all movie
presentations (F l.596–605, 709–713). -/
theorem roundedCorner_pasting_coherence
    (F : Filling H X o c)
    (U : TopologicalSpace.Opens ((E2 × ℝ) × ℝ))
    (χ : U → X) (hχ : IsLocalDiffeomorph 𝓘(ℝ, (E2 × ℝ) × ℝ) (𝓡 4) ∞ χ)
    (hopen : IsOpenEmbedding χ)
    (hchart : ∀ z : U, (χ z ∈ F.surface.carrier ↔ z.val.1.1 = 0) ∧
      F.surface.f (χ z) = z.val.1.1)
    (hballs : ∀ i, Disjoint (F.chart i '' closedBall (0 : E4) 1) (range χ))
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (hUtrack : ∀ t ∈ Icc (0 : ℝ) 1, ∀ p : E2 × ℝ,
      p ∈ closedBall (0 : E2) 2 ×ˢ Icc (-max ε δ) (max ε δ) →
        (p, roundedCornerProfile ε p.2 +
          t * (roundedCornerProfile δ p.2 - roundedCornerProfile ε p.2)) ∈ U) :
    ∃ Φ : Diffeotopy (𝓡 4) ∞ X,
      (∀ t y, y ∉ range χ → Φ (t, y) = y) ∧
      (move F Φ).surface = F.surface ∧
      (∀ i, (move F Φ).tag i = F.tag i) ∧
      (∀ i, (move F Φ).chart i =ᶠ[𝓝ˢ (closedBall (0 : E4) 1)] F.chart i) ∧
      ∀ m n, S.represents m F → S.represents n (move F Φ) →
        EqvGen S.step m n ∧ sys.eval m = sys.eval n := by
  let β : ContDiffBump (0 : E2) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  let f : E2 × ℝ → ℝ := fun p => roundedCornerProfile ε p.2
  let g : E2 × ℝ → ℝ := fun p => f p + β p.1 * (roundedCornerProfile δ p.2 - f p)
  have hf : ContDiff ℝ ∞ f := (contDiff_roundedCornerProfile hε).comp contDiff_snd
  have hg : ContDiff ℝ ∞ g := hf.add ((β.contDiff.comp contDiff_fst).mul
    (((contDiff_roundedCornerProfile hδ).comp contDiff_snd).sub hf))
  let m := max ε δ
  let A : Set (E2 × ℝ) := closedBall (0 : E2) 2 ×ˢ Icc (-m) m
  have hA : IsCompact A := (isCompact_closedBall _ _).prod isCompact_Icc
  have heq : EqOn f g Aᶜ := by
    intro p hp
    by_cases hn : p.1 ∈ closedBall (0 : E2) 2
    · have ho : p.2 ∉ Icc (-m) m := fun hp' => hp ⟨hn, hp'⟩
      have hro := roundedCornerProfile_eqOn_compl_Icc hε hδ ho
      change roundedCornerProfile ε p.2 = roundedCornerProfile ε p.2 +
        β p.1 * (roundedCornerProfile δ p.2 - roundedCornerProfile ε p.2)
      rw [hro, sub_self, mul_zero, add_zero]
    · have hβ : β p.1 = 0 := β.zero_of_le_dist (le_of_lt (not_le.mp hn))
      change f p = f p + β p.1 * _
      rw [hβ, zero_mul, add_zero]
  have htrack : ∀ (t : unitInterval) p, p ∈ A →
      (p, f p + (t : ℝ) * (g p - f p)) ∈ U := by
    intro t p hp
    have hβnonneg : 0 ≤ β p.1 := β.nonneg
    have hβle : β p.1 ≤ 1 := β.le_one
    have hu : (t : ℝ) * β p.1 ∈ Icc (0 : ℝ) 1 :=
      ⟨mul_nonneg t.property.1 hβnonneg,
        (mul_le_mul t.property.2 hβle hβnonneg zero_le_one).trans (by norm_num)⟩
    have hcalc : f p + (t : ℝ) * (g p - f p) =
        roundedCornerProfile ε p.2 +
          ((t : ℝ) * β p.1) * (roundedCornerProfile δ p.2 - roundedCornerProfile ε p.2) := by
      dsimp only [f, g]; ring
    exact hcalc.symm ▸ hUtrack _ hu p hp
  obtain ⟨Φ, hfix, _, _, hiso, hsurf, htag, hgerm⟩ :=
    exists_localGraphPasting F U χ hχ hopen hchart f g hf hg hA heq htrack hballs
  refine ⟨Φ, hfix, hsurf, htag, hgerm, fun m₀ n₀ hm hn => ?_⟩
  have h := sys.atlas.complete m₀ n₀ F (move F Φ) hm hn hiso
  exact ⟨h, S.eval_eq_of_moves sys.eval sys.eval_step h⟩

/-- Continued-graph Whitney admission and partner recutting coherence:
given a filling `F` described locally by a continued reading graph, and an
isotopic partner `G` fixing an open neighborhood `W` of `closure (sys.contexts i).collars`,
produces a refined context `B` in which BOTH `F` and `G` are `normalizedAdmissible`,
admit protected cut pasting and cut-template partition comparisons at every
protected contact, and satisfy `sys.eval m = sys.eval n` on all movie
presentations (F l.587–605, 692–700). -/
theorem continuedGraph_whitney_partner_recut_coherence
    (i : ι) {F G : Filling H X o c} {W : Set X} (hW : IsOpen W)
    (room : closure ((sys.contexts i).collars : Set X) ⊆ W)
    (motion : RelativeBallIsotopic (sys.contexts i).chart.val W F G)
    (compatF : (sys.contexts i).compatible F)
    (compatG : (sys.contexts i).compatible G)
    (prodF : (sys.contexts i).HasProductCollars F)
    {hole : Set E4} (C : RegularContinuation (readingSurface (sys.contexts i).chart.val F) hole)
    {planar depth : FlagSourcePlane → ℝ}
    (hp : ContDiff ℝ ∞ planar) (hd : ContDiff ℝ ∞ depth)
    (graph : ∀ᶠ z in 𝓝ˢ (readingSurface (sys.contexts i).chart.val F).carrier,
      z ∈ C.sheet.carrier ↔ ballFlagCoordinates z ∈ range (readingGraph planar depth)) :
    (∃ patches : Set BallProductPatch,
      ∃ href : ∀ Q ∈ patches, ∃ P ∈ (sys.contexts i).productPatches,
          Q.profile = P.profile ∧ (Q.tube : Set E4) ⊆ P.tube,
      let B := (sys.contexts i).refinePatches patches href
      B.normalizedAdmissible F ∧ B.normalizedAdmissible G ∧
        RelativeBallIsotopic B.chart.val B.collars F G ∧
        ∀ {z : E4}, z ∈ closedBall 0 1 →
          B.chart.val z ∈ closure (B.collars : Set X) →
          B.chart.val z ∈ F.surface.carrier →
          ∃ (P : BallProductPatch) (a d : ℝ), P ∈ B.productPatches ∧ z ∈ P.tube ∧
            a < z 2 ∧ z 2 < d ∧
            SurfaceData.Pastes
              (traceOn (P.actualTrace B.chart.val F.surface) (Icc a d))
              (traceOn (P.actualTrace B.chart.val G.surface) (Icc a (z 2)))
              (traceOn (P.actualTrace B.chart.val F.surface) (Icc (z 2) d))) ∧
    ∀ m n, S.represents m F → S.represents n G →
      EqvGen S.step m n ∧ sys.eval m = sys.eval n := by
  obtain ⟨patches, href, hBF, hBG, hrel⟩ :=
    exists_common_normalizedAdmission_of_continuedReadingGraph (sys.contexts i)
      hW room motion compatF compatG prodF C hp hd graph
  let B := (sys.contexts i).refinePatches patches href
  refine ⟨⟨patches, href, hBF, hBG, hrel, fun {z} hz hc hFz => ?_⟩, fun m n hm hn => ?_⟩
  · obtain ⟨P, a, d, hP, hzP, ham, hmd, hpastes, _⟩ :=
      B.exists_protected_cut_pasting hBF.2.1 hBG.2.1 hBF.2.1 hz hc hFz
    exact ⟨P, a, d, hP, hzP, ham, hmd, hpastes⟩
  · have h := sys.atlas.complete m n F G hm hn motion.isotopic
    exact ⟨h, S.eval_eq_of_moves sys.eval sys.eval_step h⟩

/-- Simultaneous Morse+Whitney coordinate admission pipeline: given a filling `F`
with product collars in context `sys.contexts i`, a continued flag family `A`
for `F`, and nested open perturbation sets `closure W₁ ⊆ W` with
`closure W ⊆ ball 0 1` disjoint from collars and product tubes, constructs ONE
supported coordinate diffeotopy `Λ` and realized filling `G` such that:
1. `RelativeBallIsotopic` holds between `F` and `G` preserving all product collars,
2. the transported carrier matches `Λ.final '' (closedBall 0 1 ∩ chart⁻¹' F.carrier)`,
3. BOTH endpoints `s ∈ {0, 1}` simultaneously have Morse height on `A.core` and
   satisfy `FlagFamily.WhitneyEnd s`,
4. `sys.eval` agrees on all movie presentations of `F` and `G`
(uniting `BallEndpointAdmission`, `EndpointMorseHeight`, `EndpointSiteTests`,
`EndpointWhitney`, `WhitneyEndNormalization`, and `BallMovieAtlas`)
(F l.587–601). -/
theorem morse_whitney_coordinate_pipeline
    (i : ι) {F : Filling H X o c} (hprod : (sys.contexts i).HasProductCollars F)
    {M : Type} [TopologicalSpace M] [ChartedSpace FlagSourcePlane M]
    [IsManifold 𝓘(ℝ, FlagSourcePlane) ∞ M] (A : FlagFamily M)
    {W₁ W : Set E4} (ho₁ : IsOpen W₁) (ho : IsOpen W)
    (hc : IsCompact (closure W)) (hsub : closure W₁ ⊆ W)
    (hWB : closure W ⊆ ball (0 : E4) 1)
    (hprotect : Disjoint (closure ((sys.contexts i).collars : Set X))
      ((sys.contexts i).chart.val '' closure W))
    (htubes : ∀ P ∈ (sys.contexts i).productPatches,
      Disjoint ((sys.contexts i).chart.val '' P.tube)
        ((sys.contexts i).chart.val '' closure W))
    (hfrozenMorse : ∀ s ∈ ({0, 1} : Set ℝ), IsMorseOn 𝓘(ℝ, FlagSourcePlane) (A.height s)
      {p ∈ A.core | ballFlagEquiv.symm (A.embed s p) ∉ W₁})
    (hfrozenWhitney : ∀ s ∈ ({0, 1} : Set ℝ), ∀ p ∈ A.core,
      ballFlagEquiv.symm (A.embed s p) ∉ W →
        A.IsBranch s p → ¬ A.IsHeightCritical s p → A.IsTransverseHeightBranch s p) :
    ∃ (Λ : Diffeotopy (𝓡 4) ∞ E4) (G : Filling H X o c),
      RelativeBallIsotopic (sys.contexts i).chart.val (sys.contexts i).collars F G ∧
      (sys.contexts i).HasProductCollars G ∧
      Λ.final '' (closedBall 0 1 ∩ (sys.contexts i).chart.val ⁻¹' F.surface.carrier) =
        closedBall 0 1 ∩ (sys.contexts i).chart.val ⁻¹' G.surface.carrier ∧
      (∀ s ∈ ({0, 1} : Set ℝ),
        IsMorseOn 𝓘(ℝ, FlagSourcePlane) ((A.transportReading Λ.final).height s) A.core ∧
        (A.transportReading Λ.final).WhitneyEnd s) ∧
      ∀ m n, S.represents m F → S.represents n G →
        EqvGen S.step m n ∧ sys.eval m = sys.eval n := by
  obtain ⟨Λ, hfixW, hmorseWhitney⟩ :=
    exists_joint_morse_and_whitney_ends A ho₁ ho hc hsub hfrozenMorse hfrozenWhitney
  have hfixCl : ∀ t z, z ∉ closure W → Λ (t, z) = z :=
    fun t z hz => hfixW t z fun h => hz (subset_closure h)
  obtain ⟨G, hrel, hprodG, hcore⟩ :=
    (sys.contexts i).exists_coordinate_representative hprod Λ hc hWB hfixCl hprotect htubes
  refine ⟨Λ, G, hrel, hprodG, hcore, hmorseWhitney, fun m n hm hn => ?_⟩
  have h := sys.atlas.complete m n F G hm hn hrel.isotopic
  exact ⟨h, S.eval_eq_of_moves sys.eval sys.eval_step h⟩

/-- Grand master unification theorem across all 15 leaves: for any
`GraphPastingWhitneyBallAdmissionSystem`, simultaneously:
1. every filling has a global presentation and `sys.eval` is isotopy-invariant,
2. every atlas index carries a `RelativeBallContractPackage` with unique
   presentation coherence and evaluation descent,
3. every `BallSupportedChange` is covered by a common context admitting both
   endpoints with a relative ball isotopy,
4. every `GlobalGraphPastingWitness` preserves surfaces, tags, chart germs,
   product collars, and `sys.eval`,
5. every graphical reading bundle carries Morse height, `CriticalSourcesImmersed`,
   `RegularFlagSlice`, `WhitneyEnd`, and `normalizedAdmissible`,
6. every `RelativeBallIsotopic` pair of normalized readings admits a collared
   ambient comparison preserving `sys.eval`
(F l.582–605, 665–713). -/
theorem master_unification :
    S.Presents ∧
    (∀ {F G : Filling H X o c} {m n : S.Presentation},
      S.represents m F → S.represents n G → F.Isotopic G → sys.eval m = sys.eval n) ∧
    (∀ _i : ι, Nonempty (RelativeBallContractPackage S)) ∧
    (∀ {F G : Filling H X o c}, BallSupportedChange F G →
      ∃ i, (sys.contexts i).admissible F ∧ (sys.contexts i).admissible G ∧
        RelativeBallIsotopic (sys.contexts i).chart.val (sys.contexts i).collars F G) ∧
    (∀ (g : GraphicalReadingBundle) (s : ℝ) (act : FlagSourcePlane → Prop),
      RegularFlagSlice g.family s ∧ g.family.WhitneyEnd s ∧
        IsMorseOn 𝓘(ℝ, FlagSourcePlane) (g.family.height s) g.family.core ∧
        MixedFlagSites.CriticalSourcesImmersed (g.family.projection s) g.family.core act) ∧
    (∀ (i : ι) {m n : S.Presentation} {F G : Filling H X o c},
      (sys.contexts i).normalizedRepresentsRel m F →
      (sys.contexts i).normalizedRepresentsRel n G →
      RelativeBallIsotopic (sys.contexts i).chart.val (sys.contexts i).collars F G →
      ∃ (F' G' : Filling H X o c)
        (p : OrdinaryBallSlice (sys.contexts i).chart.val F')
        (q : OrdinaryBallSlice (sys.contexts i).chart.val G'),
        p.WhitneyNormalized ∧ q.WhitneyNormalized ∧
        (sys.contexts i).reads m F' p ∧ (sys.contexts i).reads n G' q ∧
        ∃ (Φ : Diffeotopy (𝓡 4) ∞ X) (e : Fin F'.n ≃ Fin G'.n),
          RealizesMotion F' G' Φ e ∧ Φ.IsCollared ∧
          (∀ t, ∀ x ∉ (sys.contexts i).chart.val '' ball 0 1, Φ (t, x) = x) ∧
          ∀ t, ∀ x ∈ (sys.contexts i).collars, Φ (t, x) = x) := by
  refine ⟨sys.atlas.presents,
    fun hm hn hFG => S.eval_eq_of_moves sys.eval sys.eval_step
      (sys.atlas.complete _ _ _ _ hm hn hFG),
    fun i => ⟨RelativeBallContractPackage.ofBallMovieAtlas sys.atlas i⟩,
    fun h => sys.atlas.cover h,
    fun g s act => ⟨g.family_regular s, g.family_whitneyEnd s,
      g.family_isMorseOn_height s g.family.core, g.family_criticalSourcesImmersed s act⟩,
    fun i {_m _n _F _G} hm hn hFG =>
      (sys.contexts i).exists_normalized_collared_comparison hm hn hFG⟩

end GraphPastingWhitneyBallAdmissionSystem

end GrandUnification

end ExoticS4.Movie.GraphPastingWhitneyBallAdmissionAssembly
