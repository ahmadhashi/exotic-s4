/-
Unified pure-library assembly of adapted surface movies, framed diagrams,
movie-syntax contracts, germ transport, surface pasting, ambient lifts, padded
and stationary placed slabs, framed cut templates, parametric and smooth cut
families, relative cut existence, relative smoothing, lifted cylinder ends,
marked boundary mates, and marked collar/graph pasting (Paper F §§1–2
l.220–280, 567–605, 625–651, 692–713, 1272–1283).
-/
module

public import ExoticS4.Lib.Movie.AdaptedMovie
public import ExoticS4.Lib.Movie.AmbientLift
public import ExoticS4.Lib.Movie.Contracts
public import ExoticS4.Lib.Movie.FramedCutTemplates
public import ExoticS4.Lib.Movie.FramedDiagram
public import ExoticS4.Lib.Movie.Geometric
public import ExoticS4.Lib.Movie.GermTransport
public import ExoticS4.Lib.Movie.LiftedCylinderEnds
public import ExoticS4.Lib.Movie.MarkedBoundaryMate
public import ExoticS4.Lib.Movie.MarkedPasting
public import ExoticS4.Lib.Movie.PaddedSlabs
public import ExoticS4.Lib.Movie.ParametricCuts
public import ExoticS4.Lib.Movie.RelativeCutExistence
public import ExoticS4.Lib.Movie.RelativeSmoothing
public import ExoticS4.Lib.Movie.SmoothCutFamilies
public import ExoticS4.Lib.Movie.StationaryPlacedSlabs
public import ExoticS4.Lib.Movie.SurfacePasting

/-!
# Adapted Movie, Smooth Cut, and Pasting Unifying Assembly

This pure-library assembly unifies the seventeen final `ExoticS4.Lib.Movie.*`
leaves into six cohesive layers covering the full movie-reading, smooth-cut,
relative-smoothing, germ-pasting, and marked boundary-mate pipeline:

1. **Section 1 — Framed Diagrams, Component Ledgers, Cut Templates & Movie Contracts**:
   Unifies `FramedDiagram`, `FramedCutTemplates`, `Contracts`, and the syntactic
   fragment of `AdaptedMovie` (`IsRegular`, `frozenMorseIndex`). Establishes
   crossing-sign involution and writhe-change algebra, `FrameLedger` curl/twist
   action laws and transport composition, `Syntax` morphisms, completeness
   monotonicity, relative-presentation invariance, quotient-descended evaluators,
   and the canonical `CutTemplate` movie syntax linking `Contracts.Syntax`
   directly to `FramedMovie.CutTemplate.rawMap_eq_of_moves`.

2. **Section 2 — Germ Transport, Surface Pasting Algebra & Geometric Local Generation**:
   Unifies `GermTransport`, `SurfacePasting`, and `Geometric`. Proves full
   functoriality and inversion duality of `SurfaceData.SameGerm` under
   homeomorphism transport, symmetry/congruence/associativity/homeomorphism-pushforward
   and three-piece disjoint-support transport for `SurfaceData.Pastes`,
   invariance of `TransverseLevel` under `SameGerm`, quantitative pole clearance
   for `linkSupport`, equivalence-relation structure of `Filling.Isotopic` via
   `isotopic_iff_exists_sameGerm`, and descent of `BallSupportedChange`-invariant
   evaluations to `Filling.Isotopic` via `isotopic_local_generation`.

3. **Section 3 — Ambient Lifts, Padded Slabs, Adapted Movies & Stationary Placed Slabs**:
   Unifies `AmbientLift`, `PaddedSlabs`, `AdaptedMovie`, `StationaryPlacedSlabs`,
   and `FramedCutTemplates`. Packages linearity and Lipschitz control for
   supported ambient extensions, chained relative ambient Morse perturbations,
   antitonicity and padded smooth embedding tracks for `RegularSlabFlow.UnitSpeedOn`,
   endpoint ordering and pasting-adapter transfer for `AdaptedMovie`, inductive
   `PlacedSlabs` realizations from `ProductCuts` subdivisions, three-way
   `joinTrace_sameGerm`, and height-preserving comparison realizations between
   independent placed readings of the same sheet.

4. **Section 4 — Parametric Cuts, Smooth Cut Families, Relative Cuts & Smoothing**:
   Unifies `ParametricCuts`, `SmoothCutFamilies`, `RelativeCutExistence`, and
   `RelativeSmoothing`. Establishes monotonicity, finite-union stability, level-shift
   invariance, and finite-family openness for `RegularCutOn` and `AvoidsCutOn`;
   connects `relativeGraphHeight` to `RelativeCutExistence` via sign-flipped
   cutoff translation to obtain smooth regular avoiding cuts fixed on protected
   collars; proves finite smooth relative-graph cut covers; and packages
   germ-preserving relative smoothing with shrinking/intersection stability.

5. **Section 5 — Lifted Cylinder Ends, Marked Boundary Mates & Marked Pasting**:
   Unifies `LiftedCylinderEnds`, `MarkedBoundaryMate`, and `MarkedPasting`.
   Combines simultaneous lower/upper lifted end readings with bank decomposition
   and ball preservation, extends the non-product cylinder obstruction across
   pullbacks and arbitrary `roundingSphere` height pairs, proves categorical
   contraction/pairing/identity/inverse/triple-composition laws for
   `MarkedBoundaryMate.transfer`, and strengthens `MarkedPasting` collar
   transitions and global graph bends with full `SameGerm` transport and
   cross-atlas evaluation invariance.

6. **Section 6 — Cross-Pillar Bridges & Grand Unification**:
   Synthesizes cross-pillar unification theorems connecting adapted stationary
   cuts, padded ambient lifts with relative smoothing, geometric local generation
   with marked pasting, and lifted cylinder ends with marked boundary mates,
   culminating in the master record `AdaptedMovieSmoothCutPastingGrandUnification`
   certifying all seventeen pure-library movie leaves simultaneously.
-/

@[expose] public noncomputable section

namespace ExoticS4.Lib.Movie.AdaptedMovieSmoothCutPastingAssembly

open CategoryTheory Filter Function Metric Relation Set TauCeti
open ExoticS4 ExoticS4.Movie
open Gl2 Gl2.Tangle
open scoped BigOperators ContDiff ContinuousMap Manifold NNReal Topology
open scoped TauCeti.ManifoldWeakWhitney

/-! ### Section 1: Framed Diagrams, Component Ledgers, Cut Templates & Movie Contracts -/

section FramedDiagramsAndContracts

/-- Reflecting a crossing sign twice recovers the original crossing sign. -/
theorem crossingSign_mirror_mirror (s : CrossingSign) :
    s.mirror.mirror = s := by
  cases s <;> rfl

/-- Crossing-sign reflection negates its integer writhe contribution. -/
theorem crossingSign_value_mirror (s : CrossingSign) :
    s.mirror.value = -s.value := by
  cases s <;> decide

/-- Every crossing sign has nonzero integer writhe contribution. -/
theorem crossingSign_value_ne_zero (s : CrossingSign) : s.value ≠ 0 := by
  cases s <;> decide

/-- Every crossing sign has squared writhe value equal to `1`. -/
theorem crossingSign_value_sq (s : CrossingSign) : s.value * s.value = 1 := by
  cases s <;> decide

/-- Two crossing signs are equal iff their integer writhe values coincide. -/
theorem crossingSign_eq_iff_value_eq (s t : CrossingSign) :
    s = t ↔ s.value = t.value := by
  cases s <;> cases t <;> decide

/-- Flipping the creation direction reverses curl creation and removal. -/
def flipCreationDirection : CreationDirection → CreationDirection
  | .create => .remove
  | .remove => .create

/-- Flipping a creation direction twice is the identity. -/
theorem flipCreationDirection_involutive (d : CreationDirection) :
    flipCreationDirection (flipCreationDirection d) = d := by
  cases d <;> rfl

/-- Flipping the creation direction negates the self-writhe change of a curl. -/
theorem writheChange_flip (d : CreationDirection) (s : CrossingSign) :
    (flipCreationDirection d).writheChange s = -d.writheChange s := by
  cases d <;> cases s <;> decide

/-- Mirroring the crossing sign negates the self-writhe change of a curl. -/
theorem writheChange_mirror (d : CreationDirection) (s : CrossingSign) :
    d.writheChange s.mirror = -d.writheChange s := by
  cases d <;> cases s <;> decide

/-- Simultaneously flipping direction and mirroring sign preserves writhe change. -/
theorem writheChange_flip_mirror (d : CreationDirection) (s : CrossingSign) :
    (flipCreationDirection d).writheChange s.mirror = d.writheChange s := by
  rw [writheChange_flip, writheChange_mirror, neg_neg]

/-- Inserting a curl followed by its mirrored curl on the same component restores
the exact `FrameLedger` (both writhe and correction). -/
theorem frameLedger_insertCurl_mirror_cancel {n : ℕ} (f : FrameLedger n)
    (i : Fin n) (s : CrossingSign) :
    (f.insertCurl i s).insertCurl i s.mirror = f := by
  cases f with
  | mk w c =>
    simp only [FrameLedger.insertCurl, FrameLedger.mk.injEq]
    constructor <;> funext j <;> by_cases h : j = i <;>
      simp [h, crossingSign_value_mirror]

/-- Curl insertions on arbitrary components commute on `FrameLedger`. -/
theorem frameLedger_insertCurl_comm {n : ℕ} (f : FrameLedger n)
    (i j : Fin n) (s t : CrossingSign) :
    (f.insertCurl i s).insertCurl j t = (f.insertCurl j t).insertCurl i s := by
  cases f with
  | mk w c =>
    simp only [FrameLedger.insertCurl, FrameLedger.mk.injEq]
    constructor <;> funext k <;> by_cases hi : k = i <;> by_cases hj : k = j <;>
      simp [hi, hj] <;> ring

/-- Twisting by zero leaves a `FrameLedger` unchanged. -/
theorem frameLedger_twist_zero {n : ℕ} (f : FrameLedger n) (i : Fin n) :
    f.twist i 0 = f := by
  cases f with
  | mk w c =>
    simp only [FrameLedger.twist, FrameLedger.mk.injEq, true_and]
    funext j
    by_cases h : j = i <;> simp [h]

/-- Successive twists on the same component add their framing integers. -/
theorem frameLedger_twist_add {n : ℕ} (f : FrameLedger n) (i : Fin n) (m₁ m₂ : ℤ) :
    (f.twist i m₁).twist i m₂ = f.twist i (m₁ + m₂) := by
  cases f with
  | mk w c =>
    simp only [FrameLedger.twist, FrameLedger.mk.injEq, true_and]
    funext j
    by_cases h : j = i <;> simp [h, add_assoc]

/-- Twists on arbitrary components commute on `FrameLedger`. -/
theorem frameLedger_twist_comm {n : ℕ} (f : FrameLedger n) (i j : Fin n) (m₁ m₂ : ℤ) :
    (f.twist i m₁).twist j m₂ = (f.twist j m₂).twist i m₁ := by
  cases f with
  | mk w c =>
    simp only [FrameLedger.twist, FrameLedger.mk.injEq, true_and]
    funext k
    by_cases hi : k = i <;> by_cases hj : k = j <;> simp [hi, hj] <;> ring

/-- Curl insertion and framing twist commute on every `FrameLedger`. -/
theorem frameLedger_insertCurl_twist_comm {n : ℕ} (f : FrameLedger n)
    (i j : Fin n) (s : CrossingSign) (m : ℤ) :
    (f.insertCurl i s).twist j m = (f.twist j m).insertCurl i s := by
  cases f with
  | mk w c =>
    simp only [FrameLedger.insertCurl, FrameLedger.twist, FrameLedger.mk.injEq, true_and]
    funext k
    by_cases hi : k = i <;> by_cases hj : k = j <;> simp [hi, hj] <;> ring

/-- Apply a finite list of compensating curl insertions to a `FrameLedger`. -/
def applyCurls {n : ℕ} (f : FrameLedger n) : List (Fin n × CrossingSign) → FrameLedger n
  | [] => f
  | (i, s) :: rest => applyCurls (f.insertCurl i s) rest

/-- Any finite sequence of compensating curl insertions preserves the total
recorded framing of every component. -/
theorem total_applyCurls {n : ℕ} (f : FrameLedger n) (cs : List (Fin n × CrossingSign))
    (j : Fin n) : (applyCurls f cs).total j = f.total j := by
  induction cs generalizing f with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨i, s⟩
    exact (ih (f.insertCurl i s)).trans (f.total_insertCurl i s j)

/-- Twisting by `m` followed by `-m` on the same component restores the exact
`FrameLedger`. -/
theorem frameLedger_twist_neg_cancel {n : ℕ} (f : FrameLedger n) (i : Fin n) (m : ℤ) :
    (f.twist i m).twist i (-m) = f := by
  rw [frameLedger_twist_add, add_neg_cancel, frameLedger_twist_zero]

/-- Applying two concatenated lists of compensating curl insertions acts
homomorphically on `FrameLedger`. -/
theorem applyCurls_append {n : ℕ} (f : FrameLedger n)
    (cs₁ cs₂ : List (Fin n × CrossingSign)) :
    applyCurls f (cs₁ ++ cs₂) = applyCurls (applyCurls f cs₁) cs₂ := by
  induction cs₁ generalizing f with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨i, s⟩
    exact ih (f.insertCurl i s)

/-- Reversing and mirroring every curl in a list of compensating curls cancels
`applyCurls` identically on every `FrameLedger`. -/
theorem applyCurls_reverse_mirror_cancel {n : ℕ} (f : FrameLedger n)
    (cs : List (Fin n × CrossingSign)) :
    applyCurls (applyCurls f cs) (cs.reverse.map fun p => (p.1, p.2.mirror)) = f := by
  induction cs generalizing f with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨i, s⟩
    simp only [applyCurls, List.reverse_cons, List.map_append, List.map_singleton,
      applyCurls_append]
    rw [ih (f.insertCurl i s)]
    exact frameLedger_insertCurl_mirror_cancel f i s

/-- Crossing-sign mirroring is bijective. -/
theorem crossingSign_mirror_bijective : Function.Bijective CrossingSign.mirror :=
  Function.Involutive.bijective crossingSign_mirror_mirror

/-- The absolute value of any crossing sign's writhe contribution equals `1`. -/
theorem crossingSign_value_abs (s : CrossingSign) : |s.value| = 1 := by
  cases s <;> decide

/-- Identity component transport on a framed diagram. -/
def componentTransportRefl {R : Type*} [CommRing R] {P : Gl2.Pigments R} {k : Type*}
    {C : Type} {B : DiagramBoundary C} (D : FramedDiagram P k B) :
    ComponentTransport D D where
  component := Equiv.refl _
  boundary _ := rfl

/-- Symmetry (inverse) of a component transport between framed diagrams. -/
def componentTransportSymm {R : Type*} [CommRing R] {P : Gl2.Pigments R} {k : Type*}
    {C : Type} {B : DiagramBoundary C} {D E : FramedDiagram P k B}
    (t : ComponentTransport D E) : ComponentTransport E D where
  component := t.component.symm
  boundary p := by
    apply t.component.injective
    rw [t.component.apply_symm_apply, t.boundary]

/-- Composition of component transports between framed diagrams. -/
def componentTransportTrans {R : Type*} [CommRing R] {P : Gl2.Pigments R} {k : Type*}
    {C : Type} {B : DiagramBoundary C} {D E F : FramedDiagram P k B}
    (t₁ : ComponentTransport D E) (t₂ : ComponentTransport E F) :
    ComponentTransport D F where
  component := t₁.component.trans t₂.component
  boundary p := by
    change t₂.component (t₁.component (D.decoration.boundaryComponent p)) = _
    rw [t₁.boundary, t₂.boundary]

/-- Identity blackboard transport on a framed diagram. -/
def blackboardTransportRefl {R : Type*} [CommRing R] {P : Gl2.Pigments R} {k : Type*}
    {C : Type} {B : DiagramBoundary C} (D : FramedDiagram P k B) :
    BlackboardTransport D D where
  toComponentTransport := componentTransportRefl D
  writhe _ := rfl
  correction _ := rfl

/-- Composition of blackboard transports preserves both self-writhe and correction. -/
def blackboardTransportTrans {R : Type*} [CommRing R] {P : Gl2.Pigments R} {k : Type*}
    {C : Type} {B : DiagramBoundary C} {D E F : FramedDiagram P k B}
    (t₁ : BlackboardTransport D E) (t₂ : BlackboardTransport E F) :
    BlackboardTransport D F where
  toComponentTransport := componentTransportTrans t₁.toComponentTransport t₂.toComponentTransport
  writhe i := (t₂.writhe (t₁.component i)).trans (t₁.writhe i)
  correction i := (t₂.correction (t₁.component i)).trans (t₁.correction i)

/-- Symmetry (inverse) of a blackboard transport between framed diagrams. -/
def blackboardTransportSymm {R : Type*} [CommRing R] {P : Gl2.Pigments R} {k : Type*}
    {C : Type} {B : DiagramBoundary C} {D E : FramedDiagram P k B}
    (t : BlackboardTransport D E) : BlackboardTransport E D where
  toComponentTransport := componentTransportSymm t.toComponentTransport
  writhe i := by
    have h := t.writhe (t.component.symm i)
    simpa only [componentTransportSymm, Equiv.apply_symm_apply] using h.symm
  correction i := by
    have h := t.correction (t.component.symm i)
    simpa only [componentTransportSymm, Equiv.apply_symm_apply] using h.symm

/-- Postcomposing a `CurlTransport` with a `BlackboardTransport` yields a
`CurlTransport` with the same active component, crossing sign, and direction. -/
def curlTransportCompBlackboard {R : Type*} [CommRing R] {P : Gl2.Pigments R}
    {k : Type*} {C : Type} {B : DiagramBoundary C} {D E F : FramedDiagram P k B}
    {sign : CrossingSign} {direction : CreationDirection}
    (t₁ : CurlTransport D E sign direction) (t₂ : BlackboardTransport E F) :
    CurlTransport D F sign direction where
  toComponentTransport := componentTransportTrans t₁.toComponentTransport t₂.toComponentTransport
  active := t₁.active
  writhe i := (t₂.writhe (t₁.component i)).trans (t₁.writhe i)
  correction i := (t₂.correction (t₁.component i)).trans (t₁.correction i)

/-- Precomposing a `CurlTransport` with a `BlackboardTransport` yields a
`CurlTransport` whose active component is pulled back along the blackboard
component bijection. -/
def blackboardCompCurlTransport {R : Type*} [CommRing R] {P : Gl2.Pigments R}
    {k : Type*} {C : Type} {B : DiagramBoundary C} {D E F : FramedDiagram P k B}
    {sign : CrossingSign} {direction : CreationDirection}
    (t₁ : BlackboardTransport D E) (t₂ : CurlTransport E F sign direction) :
    CurlTransport D F sign direction where
  toComponentTransport := componentTransportTrans t₁.toComponentTransport t₂.toComponentTransport
  active := t₁.component.symm t₂.active
  writhe i := by
    have h := (t₂.writhe (t₁.component i)).trans (by rw [t₁.writhe i])
    have heq : (t₁.component i = t₂.active) ↔ (i = t₁.component.symm t₂.active) :=
      (Equiv.eq_symm_apply t₁.component).symm
    simpa only [componentTransportTrans, Equiv.trans_apply, heq] using h
  correction i := by
    have h := (t₂.correction (t₁.component i)).trans (by rw [t₁.correction i])
    have heq : (t₁.component i = t₂.active) ↔ (i = t₁.component.symm t₂.active) :=
      (Equiv.eq_symm_apply t₁.component).symm
    simpa only [componentTransportTrans, Equiv.trans_apply, heq] using h

/-- Every flat (crossing-free) diagram has zero self-writhe on every component. -/
theorem selfWrithe_flat {R : Type*} [CommRing R] {P : Gl2.Pigments R} {k : Type*}
    {C : Type} {B : DiagramBoundary C} (W : FoamCat P k C)
    (d : DiagramDecoration B (Gl2.Tangle.Diagram.flat W)) (i : Fin d.components) :
    d.selfWrithe i = 0 :=
  Finset.sum_eq_zero fun x _ => Fin.elim0 x

/-- If every crossing of a decorated diagram connects distinct components, then
every component has zero blackboard self-writhe. -/
theorem selfWrithe_eq_zero_of_all_mixed {R : Type*} [CommRing R] {P : Gl2.Pigments R}
    {k : Type*} {C : Type} {B : DiagramBoundary C} {D : Gl2.Tangle.Diagram P k C}
    (d : DiagramDecoration B D)
    (hmixed : ∀ x : Fin D.crossings, d.overComponent x ≠ d.underComponent x)
    (i : Fin d.components) : d.selfWrithe i = 0 := by
  unfold DiagramDecoration.selfWrithe
  exact Finset.sum_eq_zero fun x _ => d.crossingContribution_of_mixed i x (hmixed x)

/-- Under the all-mixed hypothesis, the total framing ledger equals the normal
correction on every component. -/
theorem ledger_total_eq_correction_of_all_mixed {R : Type*} [CommRing R]
    {P : Gl2.Pigments R} {k : Type*} {C : Type} {B : DiagramBoundary C}
    (D : FramedDiagram P k B)
    (hmixed : ∀ x : Fin D.diagram.crossings,
      D.decoration.overComponent x ≠ D.decoration.underComponent x)
    (i : Fin D.decoration.components) :
    D.ledger.total i = D.decoration.correction i := by
  simp [FrameLedger.total, FramedDiagram.ledger,
    selfWrithe_eq_zero_of_all_mixed D.decoration hmixed i]

/-- Every frozen Morse constructor has ascending Morse index at most `2`. -/
theorem frozenMorseIndex_le_two {R : Type*} [CommRing R] {P : Gl2.Pigments R}
    {k : Type*} {C₀ : Type} {D E : Gl2.Tangle.Diagram P k C₀} (m : Morse D E) :
    frozenMorseIndex m ≤ 2 := by
  cases m <;> simp [frozenMorseIndex]

/-- Regularity of a `FramedMovie` is preserved by `ProductCuts.movie` for every
finite stationary subdivision. -/
theorem productCuts_movie_isRegular {R : Type*} [CommRing R] {P : Gl2.Pigments R}
    {k Label : Type*} {T : LocalTemplates P k Label} {C : Type} {B : DiagramBoundary C}
    (D : FramedDiagram P k B) {a b : ℝ} (cuts : FramedMovie.ProductCuts a b) :
    (cuts.movie (T := T) D).IsRegular := by
  induction cuts with
  | single => trivial
  | split l r ihl ihr => exact ⟨ihl, ihr⟩

/-- Every `ProductCuts` subdivision has a positive leaf count measuring the number
of atomic stationary strips. -/
def productCutsLeafCount {a b : ℝ} : FramedMovie.ProductCuts a b → ℕ
  | .single _ => 1
  | .split l r => productCutsLeafCount l + productCutsLeafCount r

/-- Every `ProductCuts` subdivision has at least one stationary strip. -/
theorem productCutsLeafCount_pos {a b : ℝ} (cuts : FramedMovie.ProductCuts a b) :
    0 < productCutsLeafCount cuts := by
  induction cuts with
  | single => exact Nat.one_pos
  | split _ _ ihl ihr => exact Nat.add_pos_left ihl _

/-- Every `ProductCuts` stationary movie evaluates to the identity morphism on
`D.diagram.complex`, regardless of how finely the band `[a, b]` is subdivided. -/
theorem productCuts_rawMap_eq_id {R : Type*} [CommRing R] {P : Gl2.Pigments R}
    {k Label : Type*} [CommRing k] [Algebra k R] [Invertible (2 : R)]
    {T : LocalTemplates P k Label} {C : Type} {B : DiagramBoundary C}
    (D : FramedDiagram P k B) {a b : ℝ} (cuts : FramedMovie.ProductCuts a b)
    (eventMap : ∀ {C₀ : Type} {D₀ E₀ : Gl2.Tangle.Diagram P k C₀},
      TemplateEvent T D₀ E₀ → (D₀.complex ⟶ E₀.complex)) :
    (cuts.movie (T := T) D).rawMap eventMap = 𝟙 D.diagram.complex :=
  (FramedMovie.CutTemplate.rawMap_eq_of_moves eventMap (cuts.compare D)).symm

/-- A morphism between movie syntax contracts mapping presentations and preserving
both geometric realization and generating comparison steps. -/
structure SyntaxHom {G : Type*} (S₁ S₂ : Syntax G) where
  /-- Map on movie presentations. -/
  map : S₁.Presentation → S₂.Presentation
  /-- Preservation of geometric realization. -/
  map_represents : ∀ m g, S₁.represents m g → S₂.represents (map m) g
  /-- Preservation of generating comparison moves. -/
  map_step : ∀ m n, S₁.step m n → S₂.step (map m) (map n)

namespace SyntaxHom

/-- The identity syntax morphism. -/
def id {G : Type*} (S : Syntax G) : SyntaxHom S S where
  map := _root_.id
  map_represents _ _ h := h
  map_step _ _ h := h

/-- Composition of syntax morphisms. -/
def comp {G : Type*} {S₁ S₂ S₃ : Syntax G}
    (f : SyntaxHom S₁ S₂) (g : SyntaxHom S₂ S₃) : SyntaxHom S₁ S₃ where
  map := g.map ∘ f.map
  map_represents m x h := g.map_represents _ x (f.map_represents m x h)
  map_step m n h := g.map_step _ _ (f.map_step m n h)

/-- A syntax morphism preserves the equivalence closure of generating steps. -/
theorem map_eqvGen {G : Type*} {S₁ S₂ : Syntax G} (f : SyntaxHom S₁ S₂)
    {m n : S₁.Presentation} (h : Relation.EqvGen S₁.step m n) :
    Relation.EqvGen S₂.step (f.map m) (f.map n) := by
  induction h with
  | rel x y hxy => exact .rel _ _ (f.map_step x y hxy)
  | refl x => exact .refl _
  | symm x y _ ih => exact .symm _ _ ih
  | trans x y z _ _ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂

/-- Presentation pushes forward along any syntax morphism. -/
theorem presents {G : Type*} {S₁ S₂ : Syntax G} (f : SyntaxHom S₁ S₂)
    (hp : S₁.Presents) : S₂.Presents := fun g =>
  let ⟨m, hm⟩ := hp g
  ⟨f.map m, f.map_represents m g hm⟩

/-- Pulling back a move-invariant evaluator along a syntax morphism yields a
move-invariant evaluator on the source syntax. -/
theorem pullback_eval_eq_of_moves {G V : Type*} {S₁ S₂ : Syntax G}
    (f : SyntaxHom S₁ S₂) (eval : S₂.Presentation → V)
    (hstep : ∀ m n, S₂.step m n → eval m = eval n)
    {m n : S₁.Presentation} (hmn : Relation.EqvGen S₁.step m n) :
    eval (f.map m) = eval (f.map n) :=
  S₂.eval_eq_of_moves eval hstep (f.map_eqvGen hmn)

end SyntaxHom

/-- Completeness is antitone in the isotopy relation: a complete syntax for a
coarser isotopy relation is complete for any finer relation. -/
theorem syntax_complete_of_subrelation {G : Type*} (S : Syntax G)
    {iso₁ iso₂ : G → G → Prop} (hsub : ∀ g h, iso₁ g h → iso₂ g h)
    (hc : S.Complete iso₂) : S.Complete iso₁ :=
  fun m n g h hm hn hgh => hc m n g h hm hn (hsub g h hgh)

/-- Given a presenting and complete syntax together with a move-invariant
presentation evaluator, define the descended evaluator directly on geometric
objects `G` and prove it is invariant under `isotopic`. -/
def descendSyntaxEval {G V : Type*} (S : Syntax G) (hp : S.Presents)
    (eval : S.Presentation → V) (g : G) : V :=
  eval (Classical.choose (hp g))

/-- The descended evaluator agrees with `eval` on every presentation of `g`,
provided `S` is complete for a reflexive isotopy relation. -/
theorem descendSyntaxEval_eq {G V : Type*} (S : Syntax G)
    {isotopic : G → G → Prop} (hrefl : ∀ g, isotopic g g)
    (hp : S.Presents) (hc : S.Complete isotopic)
    (eval : S.Presentation → V)
    (hstep : ∀ m n, S.step m n → eval m = eval n)
    {m : S.Presentation} {g : G} (hm : S.represents m g) :
    descendSyntaxEval S hp eval g = eval m :=
  S.eval_eq_of_isotopic hc eval hstep (Classical.choose_spec (hp g)) hm (hrefl g)

/-- The descended evaluator assigns equal values to isotopic geometric inputs. -/
theorem descendSyntaxEval_isotopic {G V : Type*} (S : Syntax G)
    {isotopic : G → G → Prop} (hp : S.Presents) (hc : S.Complete isotopic)
    (eval : S.Presentation → V)
    (hstep : ∀ m n, S.step m n → eval m = eval n)
    {g h : G} (hgh : isotopic g h) :
    descendSyntaxEval S hp eval g = descendSyntaxEval S hp eval h :=
  S.eval_eq_of_isotopic hc eval hstep
    (Classical.choose_spec (hp g)) (Classical.choose_spec (hp h)) hgh

/-- Relative presentation combined with completeness ensures that any two
relative presentations of isotopic admissible inputs have equal move-invariant
evaluations. -/
theorem relative_eval_eq_of_isotopic {G B V : Type*} (S : Syntax G)
    {isotopic : G → G → Prop} (hc : S.Complete isotopic)
    {admissible : B → G → Prop} {representsRel : B → S.Presentation → G → Prop}
    (hrel : S.Relative admissible representsRel)
    (eval : S.Presentation → V)
    (hstep : ∀ m n, S.step m n → eval m = eval n)
    {b₁ b₂ : B} {g h : G} (hg : admissible b₁ g) (hh : admissible b₂ h)
    (hgh : isotopic g h) :
    eval (Classical.choose (hrel b₁ g hg)) = eval (Classical.choose (hrel b₂ h hh)) :=
  S.eval_eq_of_isotopic hc eval hstep
    (Classical.choose_spec (hrel b₁ g hg)).1
    (Classical.choose_spec (hrel b₂ h hh)).1 hgh

/-- The canonical `Contracts.Syntax` whose presentations are `FramedMovie`s
between fixed decorated endpoints, whose geometric target is `SurfaceData` on
`SlabSpace V` via a `MovieTrace`, and whose generating steps are the structural
`FramedMovie.CutTemplate` rules. -/
def cutTemplateSyntax {R : Type*} [CommRing R] {P : Gl2.Pigments R}
    {k Label : Type*} {T : LocalTemplates P k Label} {V : Type}
    [NormedAddCommGroup V] (G : MovieTrace T V) (a b : ℝ)
    {C : Type} {B : DiagramBoundary C} (D E : FramedDiagram P k B) :
    Syntax (SurfaceData (SlabSpace V)) where
  Presentation := FramedMovie T D E
  represents m S := (G.trace a b m).SameGerm S
  step := FramedMovie.CutTemplate

/-- Evaluating a `cutTemplateSyntax` presentation via `FramedMovie.rawMap` is
invariant under the equivalence closure of `CutTemplate` steps, directly linking
`Contracts.Syntax.eval_eq_of_moves` to `FramedMovie.CutTemplate.rawMap_eq`. -/
theorem cutTemplateSyntax_rawMap_eq_of_moves {R : Type*} [CommRing R]
    {P : Gl2.Pigments R} {k Label : Type*} [CommRing k] [Algebra k R]
    [Invertible (2 : R)] {T : LocalTemplates P k Label} {V : Type}
    [NormedAddCommGroup V] (G : MovieTrace T V) (a b : ℝ)
    {C : Type} {B : DiagramBoundary C} {D E : FramedDiagram P k B}
    (eventMap : ∀ {C₀ : Type} {D₀ E₀ : Gl2.Tangle.Diagram P k C₀},
      TemplateEvent T D₀ E₀ → (D₀.complex ⟶ E₀.complex))
    {u v : (cutTemplateSyntax G a b D E).Presentation}
    (h : Relation.EqvGen (cutTemplateSyntax G a b D E).step u v) :
    u.rawMap eventMap = v.rawMap eventMap :=
  (cutTemplateSyntax G a b D E).eval_eq_of_moves
    (FramedMovie.rawMap eventMap) (fun _ _ hst => hst.rawMap_eq eventMap) h

/-- Any two `ProductCuts` stationary subdivisions of `[a, b]` produce equal
geometric traces and equal raw chain maps under `cutTemplateSyntax`. -/
theorem productCuts_trace_and_rawMap_eq {R : Type*} [CommRing R]
    {P : Gl2.Pigments R} {k Label : Type*} [CommRing k] [Algebra k R]
    [Invertible (2 : R)] {T : LocalTemplates P k Label} {V : Type}
    [NormedAddCommGroup V] (G : MovieTrace T V)
    (S : SurfaceData V) {C : Type} {B : DiagramBoundary C}
    (D : FramedDiagram P k B) {a b : ℝ}
    (p q : FramedMovie.ProductCuts a b)
    (eventMap : ∀ {C₀ : Type} {D₀ E₀ : Gl2.Tangle.Diagram P k C₀},
      TemplateEvent T D₀ E₀ → (D₀.complex ⟶ E₀.complex)) :
    p.trace S = q.trace S ∧
      (p.movie (T := T) D).rawMap eventMap = (q.movie (T := T) D).rawMap eventMap := by
  have hcmp := FramedMovie.ProductCuts.compare_partitions (T := T) S D p q
  exact ⟨hcmp.1, cutTemplateSyntax_rawMap_eq_of_moves G a b eventMap hcmp.2⟩

/-- Pillar 1 package unifying framed diagrams, component framing ledgers,
stationary cut templates, and complete movie-syntax contracts. -/
structure FramedDiagramContractSystem.{uR, uk, uL, uG, v} {R : Type uR} [CommRing R]
    {P : Gl2.Pigments R} {k : Type uk} {Label : Type uL} [CommRing k] [Algebra k R]
    [Invertible (2 : R)] (T : LocalTemplates P k Label) (V : Type)
    [NormedAddCommGroup V] [NormedSpace ℝ V] (G : Type uG) where
  /-- Ambient movie trace interpreting frozen framed movies. -/
  movieTrace : MovieTrace T V
  /-- Chain-map assignment for additional local templates. -/
  eventMap : ∀ {C : Type} {D E : Gl2.Tangle.Diagram P k C},
    TemplateEvent T D E → (D.complex ⟶ E.complex)
  /-- Global movie syntax on geometric inputs `G`. -/
  syntaxContract : Syntax.{uG, v} G
  /-- Ambient geometric isotopy relation on `G`. -/
  isotopic : G → G → Prop
  /-- Reflexivity of the geometric isotopy relation. -/
  isotopic_refl : ∀ g, isotopic g g
  /-- Presentation certificate for the global syntax. -/
  presents : syntaxContract.Presents
  /-- Completeness certificate for the global syntax. -/
  complete : syntaxContract.Complete isotopic

/-- Every `FramedDiagramContractSystem` simultaneously certifies: (1) isotopy
invariance of every descended move-invariant evaluator on `G`, and (2) exact
geometric-trace and chain-map invariance across arbitrary stationary
`ProductCuts` subdivisions. -/
theorem FramedDiagramContractSystem.unify_eval_and_productCuts
    {R : Type*} [CommRing R] {P : Gl2.Pigments R} {k Label : Type*}
    [CommRing k] [Algebra k R] [Invertible (2 : R)]
    {T : LocalTemplates P k Label} {V : Type} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {G W : Type*}
    (sys : FramedDiagramContractSystem T V G)
    (eval : sys.syntaxContract.Presentation → W)
    (hstep : ∀ m n, sys.syntaxContract.step m n → eval m = eval n)
    {g₁ g₂ : G} (hiso : sys.isotopic g₁ g₂)
    (S : SurfaceData V) {C : Type} {B : DiagramBoundary C}
    (D : FramedDiagram P k B) {a b : ℝ}
    (p q : FramedMovie.ProductCuts a b) :
    descendSyntaxEval sys.syntaxContract sys.presents eval g₁ =
      descendSyntaxEval sys.syntaxContract sys.presents eval g₂ ∧
    p.trace S = q.trace S ∧
    (p.movie (T := T) D).rawMap sys.eventMap =
      (q.movie (T := T) D).rawMap sys.eventMap :=
  ⟨descendSyntaxEval_isotopic sys.syntaxContract sys.presents sys.complete eval hstep hiso,
    productCuts_trace_and_rawMap_eq sys.movieTrace S D p q sys.eventMap⟩

end FramedDiagramsAndContracts

/-! ### Section 2: Germ Transport, Surface Pasting Algebra & Geometric Local Generation -/

section GermTransportAndSurfacePasting

/-- Transporting a surface along the identity homeomorphism preserves its full germ. -/
theorem sameGerm_map_refl {W : Type} [TopologicalSpace W] (S : SurfaceData W) :
    S.SameGerm (S.map (Homeomorph.refl W).toEquiv) :=
  (SurfaceData.sameGerm_map_iff S S (Homeomorph.refl W)).mpr
    ⟨(Set.image_id S.carrier).symm, Filter.Eventually.of_forall fun _ => rfl⟩

/-- `SurfaceData.SameGerm` is preserved under pushforward along any homeomorphism. -/
theorem sameGerm_map_congr {W W' : Type} [TopologicalSpace W] [TopologicalSpace W']
    {S₁ S₂ : SurfaceData W} (h : S₁.SameGerm S₂) (φ : W ≃ₜ W') :
    (S₁.map φ.toEquiv).SameGerm (S₂.map φ.toEquiv) := by
  refine (SurfaceData.sameGerm_map_iff S₂ (S₁.map φ.toEquiv) φ).mpr ⟨?_, ?_⟩
  · change φ '' S₁.carrier = φ '' S₂.carrier
    exact congrArg (φ '' ·) h.1
  · rw [← h.1]
    exact h.2.mono fun x hx => by
      change S₁.f (φ.symm (φ x)) = S₂.f x
      rw [φ.symm_apply_apply]
      exact hx

/-- Inversion duality for germ transport: `T` agrees with the `φ`-pushforward of `S`
iff `S` agrees with the `φ.symm`-pushforward of `T`. -/
theorem sameGerm_map_symm_iff {W W' : Type} [TopologicalSpace W] [TopologicalSpace W']
    (S : SurfaceData W) (T : SurfaceData W') (φ : W ≃ₜ W') :
    T.SameGerm (S.map φ.toEquiv) ↔ S.SameGerm (T.map φ.symm.toEquiv) := by
  constructor
  · intro h
    obtain ⟨hc, hf⟩ := (SurfaceData.sameGerm_map_iff S T φ).mp h
    refine (SurfaceData.sameGerm_map_iff T S φ.symm).mpr ⟨?_, ?_⟩
    · simpa only [Set.image_image, Homeomorph.symm_apply_apply, Set.image_id'] using
        congrArg (φ.symm '' ·) hc.symm
    · have hmem := eventually_nhdsSet_image_symm φ (p := fun x => T.f (φ x) = S.f x) hf
      rw [← hc] at hmem
      exact hmem.mono fun y hy => by
        simpa only [Homeomorph.apply_symm_apply] using hy.symm
  · intro h
    obtain ⟨hc, hf⟩ := (SurfaceData.sameGerm_map_iff T S φ.symm).mp h
    refine (SurfaceData.sameGerm_map_iff S T φ).mpr ⟨?_, ?_⟩
    · simpa only [Set.image_image, Homeomorph.apply_symm_apply, Set.image_id'] using
        congrArg (φ '' ·) hc.symm
    · have hmem := eventually_nhdsSet_image_symm φ.symm (p := fun y => S.f (φ.symm y) = T.f y) hf
      rw [← hc] at hmem
      exact hmem.mono fun x hx => by
        simpa only [Homeomorph.symm_symm, Homeomorph.symm_apply_apply] using hx.symm

/-- Functorial composition of germ transport along two successive homeomorphisms. -/
theorem sameGerm_map_trans {W₁ W₂ W₃ : Type} [TopologicalSpace W₁]
    [TopologicalSpace W₂] [TopologicalSpace W₃]
    {S₁ : SurfaceData W₁} {S₂ : SurfaceData W₂} {S₃ : SurfaceData W₃}
    (φ : W₁ ≃ₜ W₂) (ψ : W₂ ≃ₜ W₃)
    (h₁ : S₂.SameGerm (S₁.map φ.toEquiv))
    (h₂ : S₃.SameGerm (S₂.map ψ.toEquiv)) :
    S₃.SameGerm (S₁.map (φ.trans ψ).toEquiv) := by
  obtain ⟨hc₁, hf₁⟩ := (SurfaceData.sameGerm_map_iff S₁ S₂ φ).mp h₁
  obtain ⟨hc₂, hf₂⟩ := (SurfaceData.sameGerm_map_iff S₂ S₃ ψ).mp h₂
  refine (SurfaceData.sameGerm_map_iff S₁ S₃ (φ.trans ψ)).mpr ⟨?_, ?_⟩
  · rw [hc₂, hc₁, Set.image_image]
    rfl
  · have hf₂' : ∀ᶠ x in 𝓝ˢ S₁.carrier, S₃.f (ψ (φ x)) = S₂.f (φ x) := by
      have hm := eventually_nhdsSet_image_symm φ.symm (p := fun y => S₃.f (ψ y) = S₂.f y) hf₂
      have hi : φ.symm '' S₂.carrier = S₁.carrier := by
        simpa only [Set.image_image, Homeomorph.symm_apply_apply, Set.image_id'] using
          congrArg (φ.symm '' ·) hc₁
      rw [hi] at hm
      simpa only [Homeomorph.symm_symm] using hm
    exact (hf₂'.and hf₁).mono fun x hx => hx.1.trans hx.2

/-- `SurfaceData.Pastes` is symmetric in its left and right pieces. -/
theorem pastes_symm {W : Type} [TopologicalSpace W] {S L R : SurfaceData W}
    (h : SurfaceData.Pastes S L R) : SurfaceData.Pastes S R L where
  carrier := h.carrier.trans (Set.union_comm L.carrier R.carrier)
  left_defining := h.right_defining
  right_defining := h.left_defining

/-- Replacing the whole surface in `SurfaceData.Pastes` by a same-germ surface
preserves pasting. -/
theorem pastes_congr_whole {W : Type} [TopologicalSpace W] {S S' L R : SurfaceData W}
    (h : SurfaceData.Pastes S L R) (hSS' : S.SameGerm S') :
    SurfaceData.Pastes S' L R where
  carrier := hSS'.1.symm.trans h.carrier
  left_defining :=
    (hSS'.2.symm.filter_mono (nhdsSet_mono (h.carrier ▸ subset_union_left))).trans
      h.left_defining
  right_defining :=
    (hSS'.2.symm.filter_mono (nhdsSet_mono (h.carrier ▸ subset_union_right))).trans
      h.right_defining

/-- Replacing the left piece in `SurfaceData.Pastes` by a same-germ surface
preserves pasting. -/
theorem pastes_congr_left {W : Type} [TopologicalSpace W] {S L L' R : SurfaceData W}
    (h : SurfaceData.Pastes S L R) (hLL' : L.SameGerm L') :
    SurfaceData.Pastes S L' R where
  carrier := h.carrier.trans (congrArg (· ∪ R.carrier) hLL'.1)
  left_defining := hLL'.1 ▸ h.left_defining.trans hLL'.2
  right_defining := h.right_defining

/-- Replacing the right piece in `SurfaceData.Pastes` by a same-germ surface
preserves pasting. -/
theorem pastes_congr_right {W : Type} [TopologicalSpace W] {S L R R' : SurfaceData W}
    (h : SurfaceData.Pastes S L R) (hRR' : R.SameGerm R') :
    SurfaceData.Pastes S L R' where
  carrier := h.carrier.trans (congrArg (L.carrier ∪ ·) hRR'.1)
  left_defining := h.left_defining
  right_defining := hRR'.1 ▸ h.right_defining.trans hRR'.2

/-- General associativity of `SurfaceData.Pastes` in any topological space:
two bracketings of the same three pieces yield surfaces with the exact same germ. -/
theorem pastes_assoc_sameGerm {W : Type} [TopologicalSpace W]
    {S T L M R LM MR : SurfaceData W}
    (hS : SurfaceData.Pastes S LM R) (hLM : SurfaceData.Pastes LM L M)
    (hT : SurfaceData.Pastes T L MR) (hMR : SurfaceData.Pastes MR M R) :
    S.SameGerm T := by
  have hL : L.carrier ⊆ LM.carrier := hLM.carrier.symm ▸ subset_union_left
  have hML : M.carrier ⊆ LM.carrier := hLM.carrier.symm ▸ subset_union_right
  have hMR' : M.carrier ⊆ MR.carrier := hMR.carrier.symm ▸ subset_union_left
  have hR : R.carrier ⊆ MR.carrier := hMR.carrier.symm ▸ subset_union_right
  refine ⟨by rw [hS.carrier, hLM.carrier, hT.carrier, hMR.carrier, union_assoc], ?_⟩
  simp only [EventuallyEq, hS.carrier, hLM.carrier, nhdsSet_union, eventually_sup]
  exact ⟨⟨((hS.left_defining.filter_mono (nhdsSet_mono hL)).trans
      hLM.left_defining).trans hT.left_defining.symm,
    ((hS.left_defining.filter_mono (nhdsSet_mono hML)).trans hLM.right_defining).trans
      ((hT.right_defining.filter_mono (nhdsSet_mono hMR')).trans hMR.left_defining).symm⟩,
    hS.right_defining.trans
      ((hT.right_defining.filter_mono (nhdsSet_mono hR)).trans hMR.right_defining).symm⟩

/-- Pushforward of a `SurfaceData.Pastes` decomposition along any homeomorphism. -/
theorem pastes_map {W W' : Type} [TopologicalSpace W] [TopologicalSpace W']
    {S L R : SurfaceData W} (h : SurfaceData.Pastes S L R) (φ : W ≃ₜ W') :
    SurfaceData.Pastes (S.map φ.toEquiv) (L.map φ.toEquiv) (R.map φ.toEquiv) where
  carrier := by
    change φ '' S.carrier = φ '' L.carrier ∪ φ '' R.carrier
    rw [h.carrier, Set.image_union]
  left_defining := by
    have hm := eventually_nhdsSet_image_symm φ (p := fun x => S.f x = L.f x) h.left_defining
    exact hm
  right_defining := by
    have hm := eventually_nhdsSet_image_symm φ (p := fun x => S.f x = R.f x) h.right_defining
    exact hm

/-- Three-piece disjoint-support transport for iterated `SurfaceData.Pastes`:
three local homeomorphisms with pairwise disjoint closed supports transport a
three-piece pasted surface germ simultaneously. -/
theorem pastes_transport_three {W : Type} [TopologicalSpace W]
    {S S₁₂ S₁ S₂ S₃ T T₁₂ T₁ T₂ T₃ : SurfaceData W}
    (hS : SurfaceData.Pastes S S₁₂ S₃) (hS₁₂ : SurfaceData.Pastes S₁₂ S₁ S₂)
    (hT : SurfaceData.Pastes T T₁₂ T₃) (hT₁₂ : SurfaceData.Pastes T₁₂ T₁ T₂)
    (φ₁ φ₂ φ₃ : W ≃ₜ W) {K₁ K₂ K₃ : Set W}
    (hK₁ : IsClosed K₁) (hK₂ : IsClosed K₂) (hK₃ : IsClosed K₃)
    (h₁₂ : Disjoint K₁ K₂) (h₁₃ : Disjoint K₁ K₃) (h₂₃ : Disjoint K₂ K₃)
    (hφ₁ : ∀ x ∉ K₁, φ₁ x = x) (hφ₂ : ∀ x ∉ K₂, φ₂ x = x) (hφ₃ : ∀ x ∉ K₃, φ₃ x = x)
    (hS₁K₂ : Disjoint S₁.carrier K₂) (hS₁K₃ : Disjoint S₁.carrier K₃)
    (hS₂K₁ : Disjoint S₂.carrier K₁) (hS₂K₃ : Disjoint S₂.carrier K₃)
    (hS₃K₁ : Disjoint S₃.carrier K₁) (hS₃K₂ : Disjoint S₃.carrier K₂)
    (ht₁ : T₁.SameGerm (S₁.map φ₁.toEquiv))
    (ht₂ : T₂.SameGerm (S₂.map φ₂.toEquiv))
    (ht₃ : T₃.SameGerm (S₃.map φ₃.toEquiv)) :
    T.SameGerm (S.map ((φ₁.trans φ₂).trans φ₃).toEquiv) := by
  have ht₁₂ : T₁₂.SameGerm (S₁₂.map (φ₁.trans φ₂).toEquiv) :=
    hS₁₂.transport hT₁₂ φ₁ φ₂ hK₁ hK₂ h₁₂ hφ₁ hφ₂ hS₁K₂ hS₂K₁ ht₁ ht₂
  have hφ₁₂ : ∀ x ∉ K₁ ∪ K₂, (φ₁.trans φ₂) x = x := by
    intro x hx
    change φ₂ (φ₁ x) = x
    rw [hφ₁ x (fun h => hx (Or.inl h)), hφ₂ x (fun h => hx (Or.inr h))]
  have hS₁₂K₃ : Disjoint S₁₂.carrier K₃ := by
    rw [hS₁₂.carrier]
    exact Disjoint.union_left hS₁K₃ hS₂K₃
  exact hS.transport hT (φ₁.trans φ₂) φ₃ (hK₁.union hK₂) hK₃
    (Disjoint.union_left h₁₃ h₂₃) hφ₁₂ hφ₃ hS₁₂K₃
    (Disjoint.union_right hS₃K₁ hS₃K₂) ht₁₂ ht₃

/-- `TransverseLevel` is invariant under `SurfaceData.SameGerm`, because same-germ
surfaces have identical carriers and identical rank-two differentials everywhere
along the carrier. -/
theorem transverseLevel_congr_sameGerm {X : ClosedSmooth4}
    {S T : SurfaceData X} (hST : S.SameGerm T) (height : X → ℝ) (t : ℝ)
    (h : TransverseLevel S height t) : TransverseLevel T height t := by
  intro x hx hxt
  have hxS : x ∈ S.carrier := hST.1.symm ▸ hx
  rw [← hST.mfderiv_eq hxS]
  exact h x hxS hxt

/-- `TransverseLevel` equivalence across same-germ framed surfaces. -/
theorem transverseLevel_congr_sameGerm_iff {X : ClosedSmooth4}
    {S T : SurfaceData X} (hST : S.SameGerm T) (height : X → ℝ) (t : ℝ) :
    TransverseLevel S height t ↔ TransverseLevel T height t :=
  ⟨transverseLevel_congr_sameGerm hST height t,
    transverseLevel_congr_sameGerm hST.symm height t⟩

/-- `IsFramedSurface` is invariant across `SurfaceData.SameGerm` in both directions. -/
theorem isFramedSurface_congr_sameGerm_iff {W : Type} [TopologicalSpace W]
    [ChartedSpace E4 W] {S T : SurfaceData W} {hole : Set W}
    (hST : S.SameGerm T) :
    IsFramedSurface S hole ↔ IsFramedSurface T hole :=
  ⟨fun h => h.congr hST, fun h => h.congr hST.symm⟩

/-- Restricting a surface to a union of two ambient regions always pastes its
two individual restrictions with the unchanged defining map. -/
theorem pastes_restrictRegion_union {W : Type} [TopologicalSpace W]
    (S : SurfaceData W) (U V : Set W) :
    SurfaceData.Pastes (S.restrictRegion (U ∪ V))
      (S.restrictRegion U) (S.restrictRegion V) where
  carrier := by
    simp only [SurfaceData.restrictRegion, Set.inter_union_distrib_left]
  left_defining := Filter.EventuallyEq.rfl
  right_defining := Filter.EventuallyEq.rfl

/-- Inverse germ transport for `SurfaceData.Pastes.transport`: the composite
disjoint-support homeomorphism also transports `T` back to `S` via its inverse. -/
theorem pastes_transport_symm {W : Type} [TopologicalSpace W]
    {S Sₗ Sᵣ T Tₗ Tᵣ : SurfaceData W}
    (hS : SurfaceData.Pastes S Sₗ Sᵣ) (hT : SurfaceData.Pastes T Tₗ Tᵣ)
    (φ ψ : W ≃ₜ W) {K L : Set W}
    (hK : IsClosed K) (hL : IsClosed L) (hKL : Disjoint K L)
    (hφ : ∀ x ∉ K, φ x = x) (hψ : ∀ x ∉ L, ψ x = x)
    (hSl : Disjoint Sₗ.carrier L) (hSr : Disjoint Sᵣ.carrier K)
    (hl : Tₗ.SameGerm (Sₗ.map φ.toEquiv)) (hr : Tᵣ.SameGerm (Sᵣ.map ψ.toEquiv)) :
    S.SameGerm (T.map (φ.trans ψ).symm.toEquiv) :=
  (sameGerm_map_symm_iff S T (φ.trans ψ)).mp
    (hS.transport hT φ ψ hK hL hKL hφ hψ hSl hSr hl hr)

/-- Restricting `SameGerm` surfaces to any common ambient subset preserves
`SameGerm`. -/
theorem sameGerm_restrictRegion {W : Type} [TopologicalSpace W]
    {S T : SurfaceData W} (hST : S.SameGerm T) (R : Set W) :
    (S.restrictRegion R).SameGerm (T.restrictRegion R) :=
  ⟨congrArg (· ∩ R) hST.1, hST.2.filter_mono (nhdsSet_mono inter_subset_left)⟩

/-- Every framed link admits a spherical pole together with a positive clearance
radius whose entire ball avoids the link support. -/
theorem exists_link_pole_ball_disjoint (L : FramedLink) :
    ∃ p : E4, ∃ r : ℝ, p ∈ sphere (0 : E4) 1 ∧ 0 < r ∧
      Disjoint (ball p r) (linkSupport L) := by
  obtain ⟨p, hpS, hpL⟩ := exists_link_pole L
  have hclosed : IsClosed (linkSupport L) := L.isClosed
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hclosed.isOpen_compl p hpL
  exact ⟨p, r, hpS, hr, Set.disjoint_left.mpr fun y hy => hball hy⟩

/-- Every framed surface without holes admits transverse height levels arbitrarily
close to any prescribed target level `t₀`. -/
theorem exists_transverseLevel_near {X : ClosedSmooth4}
    (S : SurfaceData X) (hS : IsFramedSurface S ∅)
    (height : X → ℝ) (hh : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ height)
    (t₀ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ t : ℝ, |t - t₀| < ε ∧ TransverseLevel S height t := by
  obtain ⟨t, ht, hdist⟩ := (dense_transverseLevels S hS height hh).exists_mem_open
    isOpen_ball ⟨t₀, mem_ball_self hε⟩
  exact ⟨t, by simpa only [Metric.mem_ball, Real.dist_eq] using hdist, ht⟩

/-- Reflexivity of `Filling.Isotopic` via `isotopic_iff_exists_sameGerm`. -/
theorem filling_isotopic_refl {W : Type} [TopologicalSpace W] [ChartedSpace E4 W]
    [IsManifold (𝓡 4) ∞ W] {H : FramedLink → Type}
    {o : TauCeti.Manifold.Orientation (𝓡 4) W (Fin 4)} {c : SurfaceData W}
    (F : Filling H W o c) : F.Isotopic F :=
  Filling.isotopic_of_sameGerm F F (Equiv.refl _) (fun _ => rfl)
    (fun _ => Filter.EventuallyEq.rfl) (SurfaceData.SameGerm.refl F.surface)

/-- Every `Filling.Isotopic` relation automatically transports the full framed
surface germ along the final diffeomorphism of a compactly supported diffeotopy. -/
theorem filling_isotopic_sameGerm_witness {W : Type} [TopologicalSpace W]
    [ChartedSpace E4 W] [IsManifold (𝓡 4) ∞ W] {H : FramedLink → Type}
    {o : TauCeti.Manifold.Orientation (𝓡 4) W (Fin 4)} {c : SurfaceData W}
    {F G : Filling H W o c} (h : F.Isotopic G) :
    ∃ (Φ : TauCeti.Diffeotopy (𝓡 4) ∞ W) (e : Fin F.n ≃ Fin G.n),
      (∀ i, G.tag (e i) = F.tag i) ∧
      G.surface.SameGerm (F.surface.map Φ.final.toEquiv) := by
  obtain ⟨Φ, e, -, htag, -, hS⟩ := (Filling.isotopic_iff_exists_sameGerm F G).mp h
  exact ⟨Φ, e, htag, hS⟩

/-- Any evaluation on closed-manifold fillings that is invariant under
`BallSupportedChange` is automatically invariant under all ambient
`Filling.Isotopic` motions, unifying `Geometric.isotopic_local_generation` with
`Contracts.Syntax`. -/
theorem eval_eq_of_ballSupportedChange_invariant {X : ClosedSmooth4}
    {H : FramedLink → Type} {o : X.Orientation} {c : SurfaceData X}
    {V : Type*} (eval : Filling H X o c → V)
    (hball : ∀ F G : Filling H X o c, BallSupportedChange F G → eval F = eval G)
    {F G : Filling H X o c} (hFG : F.Isotopic G) : eval F = eval G := by
  let S : Syntax (Filling H X o c) :=
    { Presentation := Filling H X o c
      represents := Eq
      step := BallSupportedChange }
  exact S.eval_eq_of_moves eval hball (isotopic_local_generation F G hFG)

/-- Moving all input balls off a regular cut level produces an isotopic filling
whose surface germ is transported by a compactly supported diffeotopy and which
is connected to the original filling by finitely many ball-supported changes. -/
theorem exists_isotopic_balls_off_cut_with_germ_and_generation
    {X : ClosedSmooth4} {H : FramedLink → Type} {o : X.Orientation}
    {c : SurfaceData X} (F : Filling H X o c) (height : X → ℝ)
    (hh : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ height)
    (hr : ∀ x, height x = 0 → mfderiv (𝓡 4) 𝓘(ℝ, ℝ) height x ≠ 0) :
    ∃ G : Filling H X o c, F.Isotopic G ∧
      Relation.EqvGen BallSupportedChange F G ∧
      (∃ (Φ : TauCeti.Diffeotopy (𝓡 4) ∞ X) (e : Fin F.n ≃ Fin G.n),
        (∀ i, G.tag (e i) = F.tag i) ∧
        G.surface.SameGerm (F.surface.map Φ.final.toEquiv)) ∧
      ∀ i, Disjoint (G.chart i '' closedBall (0 : E4) 1) (height ⁻¹' {0}) := by
  obtain ⟨G, hFG, hclear⟩ := exists_isotopic_balls_off_cut F height hh hr
  exact ⟨G, hFG, isotopic_local_generation F G hFG,
    filling_isotopic_sameGerm_witness hFG, hclear⟩

/-- Pillar 2 package unifying germ transport, pasted-surface transport, dense
transverse levels, pole clearance, and ball-supported local generation on a
closed smooth 4-manifold. -/
structure GeometricGermPastingSystem (X : ClosedSmooth4) (H : FramedLink → Type)
    (o : X.Orientation) (c : SurfaceData X) where
  /-- Reference ambient height function on `X`. -/
  height : X → ℝ
  /-- Smoothness of the ambient height function. -/
  smooth_height : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ height
  /-- Regularity of the height function along its zero cut. -/
  regular_zero : ∀ x, height x = 0 → mfderiv (𝓡 4) 𝓘(ℝ, ℝ) height x ≠ 0
  /-- Existence of an oriented reading ball on `X`. -/
  ballChart : E4 → X
  /-- Ball-chart orientation certificate. -/
  isBallChart : IsBallChart o ballChart

/-- Construct a `GeometricGermPastingSystem` from any smooth height function
regular at zero, using `Geometric.exists_ballChart`. -/
def GeometricGermPastingSystem.ofHeight {X : ClosedSmooth4} {H : FramedLink → Type}
    {o : X.Orientation} {c : SurfaceData X} (height : X → ℝ)
    (hh : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ height)
    (hr : ∀ x, height x = 0 → mfderiv (𝓡 4) 𝓘(ℝ, ℝ) height x ≠ 0) :
    GeometricGermPastingSystem X H o c :=
  let hβ := exists_ballChart o
  { height := height
    smooth_height := hh
    regular_zero := hr
    ballChart := Classical.choose hβ
    isBallChart := Classical.choose_spec hβ }

/-- Every `GeometricGermPastingSystem` simultaneously moves balls off its zero
cut with full germ transport and local generation, certifies dense transverse
levels for every hole-free framed surface, and supplies cleared poles for every
input ball link of a filling. -/
theorem GeometricGermPastingSystem.unify_cut_and_poles
    {X : ClosedSmooth4} {H : FramedLink → Type} {o : X.Orientation}
    {c : SurfaceData X} (sys : GeometricGermPastingSystem X H o c)
    (F : Filling H X o c) (S : SurfaceData X) (hS : IsFramedSurface S ∅) :
    (∃ G : Filling H X o c, F.Isotopic G ∧
      Relation.EqvGen BallSupportedChange F G ∧
      ∀ i, Disjoint (G.chart i '' closedBall (0 : E4) 1) (sys.height ⁻¹' {0})) ∧
    Dense {t | TransverseLevel S sys.height t} ∧
    ∀ i : Fin F.n, ∃ p : E4, ∃ r : ℝ,
      p ∈ sphere (0 : E4) 1 ∧ 0 < r ∧ Disjoint (ball p r) (linkSupport (F.link i)) := by
  obtain ⟨G, hFG, hgen, -, hclear⟩ :=
    exists_isotopic_balls_off_cut_with_germ_and_generation F sys.height
      sys.smooth_height sys.regular_zero
  exact ⟨⟨G, hFG, hgen, hclear⟩,
    dense_transverseLevels S hS sys.height sys.smooth_height,
    fun i => exists_link_pole_ball_disjoint (F.link i)⟩

end GermTransportAndSurfacePasting

/-! ### Section 3: Ambient Lifts, Padded Slabs, Adapted Movies & Stationary Placed Slabs -/

section AmbientLiftsAndAdaptedSlabs

/-- A packaged supported ambient extension of compactly supported smooth data
along a smooth embedding, carrying explicit compact support inside a target
open neighbourhood `U`. -/
structure SupportedAmbientExtension {E H M V F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    (I : ModelWithCorners ℝ E H)
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (e : M → V) (f : M → F) (U : Set V) where
  /-- Ambient extension map on `V`. -/
  ext : V → F
  /-- Ambient smoothness of the extension. -/
  smooth : ContDiff ℝ ∞ ext
  /-- Compactness of the ambient support. -/
  compact : HasCompactSupport ext
  /-- Ambient support containment inside the allowed open set `U`. -/
  support_subset : tsupport ext ⊆ U
  /-- Exact pullback agreement along the embedding `e`. -/
  comp_eq : ext ∘ e = f

/-- Any compactly supported smooth map on a locally compact boundaryless
embedded manifold admits a packaged `SupportedAmbientExtension` inside any open
neighbourhood of its embedded support. -/
theorem exists_packaged_supportedAmbientExtension {E H M V F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless] [LocallyCompactSpace M]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {e : M → V} (he : Manifold.IsSmoothEmbedding I 𝓘(ℝ, V) ∞ e)
    {f : M → F} (hf : ContMDiff I 𝓘(ℝ, F) ∞ f) (hc : HasCompactSupport f)
    {U : Set V} (hU : IsOpen U) (hs : e '' tsupport f ⊆ U) :
    Nonempty (SupportedAmbientExtension I e f U) := by
  obtain ⟨G, hG, hGc, hGs, hGe⟩ := exists_supportedAmbientExtension he hf hc hU hs
  exact ⟨⟨G, hG, hGc, hGs, hGe⟩⟩

/-- Pointwise addition of two `SupportedAmbientExtension`s extends the sum of the
source maps with support inside the union of the target open sets. -/
def SupportedAmbientExtension.add {E H M V F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {e : M → V} {f₁ f₂ : M → F} {U₁ U₂ : Set V}
    (E₁ : SupportedAmbientExtension I e f₁ U₁)
    (E₂ : SupportedAmbientExtension I e f₂ U₂) :
    SupportedAmbientExtension I e (f₁ + f₂) (U₁ ∪ U₂) where
  ext := E₁.ext + E₂.ext
  smooth := E₁.smooth.add E₂.smooth
  compact := E₁.compact.add E₂.compact
  support_subset := (tsupport_add E₁.ext E₂.ext).trans
    (union_subset_union E₁.support_subset E₂.support_subset)
  comp_eq := funext fun x => by
    change E₁.ext (e x) + E₂.ext (e x) = f₁ x + f₂ x
    have h₁ : E₁.ext (e x) = f₁ x := congrFun E₁.comp_eq x
    have h₂ : E₂.ext (e x) = f₂ x := congrFun E₂.comp_eq x
    rw [h₁, h₂]

/-- Scalar multiplication of a `SupportedAmbientExtension` preserves smoothness,
compact support, and support containment. -/
def SupportedAmbientExtension.smul {E H M V F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {e : M → V} {f : M → F} {U : Set V}
    (c : ℝ) (E₀ : SupportedAmbientExtension I e f U) :
    SupportedAmbientExtension I e (fun x => c • f x) U where
  ext := fun y => c • E₀.ext y
  smooth := contDiff_const.smul E₀.smooth
  compact := E₀.compact.smul_left
  support_subset := (tsupport_smul_subset_right (fun _ : V => c) E₀.ext).trans
    E₀.support_subset
  comp_eq := funext fun x => by
    change c • E₀.ext (e x) = c • f x
    have h₀ : E₀.ext (e x) = f x := congrFun E₀.comp_eq x
    rw [h₀]

/-- Every `SupportedAmbientExtension` vanishes identically outside its target
open set `U`. -/
theorem SupportedAmbientExtension.eq_zero_of_notMem {E H M V F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {e : M → V} {f : M → F} {U : Set V}
    (E₀ : SupportedAmbientExtension I e f U) {y : V} (hy : y ∉ U) :
    E₀.ext y = 0 :=
  image_eq_zero_of_notMem_tsupport fun h => hy (E₀.support_subset h)

/-- Enlarging the target open set preserves a `SupportedAmbientExtension`. -/
def SupportedAmbientExtension.mono {E H M V F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {e : M → V} {f : M → F} {U U' : Set V}
    (E₀ : SupportedAmbientExtension I e f U) (hU : U ⊆ U') :
    SupportedAmbientExtension I e f U' where
  ext := E₀.ext
  smooth := E₀.smooth
  compact := E₀.compact
  support_subset := E₀.support_subset.trans hU
  comp_eq := E₀.comp_eq

/-- Zero supported ambient extension of the zero map on any open set `U`. -/
def SupportedAmbientExtension.zero {E H M V F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    (I : ModelWithCorners ℝ E H)
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (e : M → V) (U : Set V) :
    SupportedAmbientExtension I e (0 : M → F) U where
  ext := 0
  smooth := contDiff_const
  compact := HasCompactSupport.zero
  support_subset := by simp [tsupport]
  comp_eq := rfl

/-- Pointwise subtraction of two `SupportedAmbientExtension`s extends the
difference of the source maps with support inside the union of their open sets. -/
def SupportedAmbientExtension.sub {E H M V F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {e : M → V} {f₁ f₂ : M → F} {U₁ U₂ : Set V}
    (E₁ : SupportedAmbientExtension I e f₁ U₁)
    (E₂ : SupportedAmbientExtension I e f₂ U₂) :
    SupportedAmbientExtension I e (f₁ - f₂) (U₁ ∪ U₂) where
  ext := E₁.ext - E₂.ext
  smooth := E₁.smooth.sub E₂.smooth
  compact := E₁.compact.sub E₂.compact
  support_subset := (tsupport_sub E₁.ext E₂.ext).trans
    (union_subset_union E₁.support_subset E₂.support_subset)
  comp_eq := funext fun x => by
    change E₁.ext (e x) - E₂.ext (e x) = f₁ x - f₂ x
    have h₁ : E₁.ext (e x) = f₁ x := congrFun E₁.comp_eq x
    have h₂ : E₂.ext (e x) = f₂ x := congrFun E₂.comp_eq x
    rw [h₁, h₂]

/-- Controlled ambient covectors deliver arbitrarily small Lipschitz scalar
perturbations for any covector `a : F →L[ℝ] ℝ` whose operator norm lies below
a prescribed positive budget. -/
theorem exists_controlledAmbientCovectors_with_budget {E H M V F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless] [LocallyCompactSpace M]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {e : M → V} (he : Manifold.IsSmoothEmbedding I 𝓘(ℝ, V) ∞ e)
    {f : M → F} (hf : ContMDiff I 𝓘(ℝ, F) ∞ f) (hc : HasCompactSupport f)
    {U : Set V} (hU : IsOpen U) (hs : e '' tsupport f ⊆ U)
    {ε : ℝ≥0} (hε : 0 < ε) :
    ∃ B : V → F, ∃ η : ℝ≥0, 0 < η ∧ ContDiff ℝ ∞ B ∧ HasCompactSupport B ∧
      tsupport B ⊆ U ∧ B ∘ e = f ∧
      ∀ a : F →L[ℝ] ℝ, ‖a‖₊ < η → ∃ k : ℝ≥0, k < ε ∧ LipschitzWith k (a ∘ B) := by
  obtain ⟨B, hB, hBc, hBs, hBe, L, hL⟩ := exists_controlledAmbientCovectors he hf hc hU hs
  refine ⟨B, ε / (L + 1), div_pos hε (by positivity), hB, hBc, hBs, hBe, fun a ha => ?_⟩
  refine ⟨‖a‖₊ * L, ?_, hL a⟩
  have h1 : ‖a‖₊ * L ≤ ‖a‖₊ * (L + 1) :=
    mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) (by positivity)
  have h2 : ‖a‖₊ * (L + 1) < ε := (lt_div_iff₀ (show (0 : ℝ≥0) < L + 1 by positivity)).mp ha
  exact lt_of_le_of_lt h1 h2

/-- Relative ambient Morse perturbation over a compact set `K` automatically
restricts to every compact subset `K' ⊆ K` while keeping the same ambient
support and Lipschitz bound. -/
theorem exists_smallRelativeAmbientMorseOn_of_subset {E H M V : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless] [LocallyCompactSpace M]
    [IsManifold I ∞ M] [T2Space M]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {e : M → V} (he : Manifold.IsSmoothEmbedding I 𝓘(ℝ, V) ∞ e)
    (f : C^∞⟮I, M; 𝓘(ℝ), ℝ⟯) {K K' : Set M} (hK : IsCompact K) (hKK' : K' ⊆ K)
    {U : Set V} (hU : IsOpen U) (hfKC : IsMorseOn I f (K \ e ⁻¹' U))
    (ε : ℝ≥0) (hε : 0 < ε) :
    ∃ δ : V → ℝ, ∃ k : ℝ≥0, ContDiff ℝ ∞ δ ∧ HasCompactSupport δ ∧
      tsupport δ ⊆ U ∧ LipschitzWith k δ ∧ k < ε ∧
      IsMorseOn I (fun x => f x + δ (e x)) K' ∧
      ∀ x, e x ∉ U → f x + δ (e x) = f x := by
  obtain ⟨δ, k, hδ, hδc, hδs, hδlip, hk, hm⟩ :=
    exists_smallRelativeAmbientMorseOn he f hK hU hfKC ε hε
  refine ⟨δ, k, hδ, hδc, hδs, hδlip, hk, hm.mono hKK', fun x hx => ?_⟩
  have hzero : δ (e x) = 0 := image_eq_zero_of_notMem_tsupport fun h => hx (hδs h)
  rw [hzero, add_zero]

/-- On a compact boundaryless embedded manifold, a small relative ambient Morse
perturbation fixes the height identically outside the allowed open set `U`. -/
theorem exists_smallRelativeAmbientMorse_fixing_compl {E H M V : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless] [CompactSpace M]
    [IsManifold I ∞ M] [T2Space M]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {e : M → V} (he : Manifold.IsSmoothEmbedding I 𝓘(ℝ, V) ∞ e)
    (f : C^∞⟮I, M; 𝓘(ℝ), ℝ⟯) {U : Set V} (hU : IsOpen U)
    (hfC : IsMorseOn I f (e ⁻¹' U)ᶜ) (ε : ℝ≥0) (hε : 0 < ε) :
    ∃ δ : V → ℝ, ∃ k : ℝ≥0, ContDiff ℝ ∞ δ ∧ HasCompactSupport δ ∧
      tsupport δ ⊆ U ∧ LipschitzWith k δ ∧ k < ε ∧
      IsMorse I (fun x => f x + δ (e x)) ∧
      ∀ x, e x ∉ U → f x + δ (e x) = f x := by
  obtain ⟨δ, k, hδ, hδc, hδs, hδlip, hk, hm⟩ :=
    exists_smallRelativeAmbientMorse he f hU hfC ε hε
  refine ⟨δ, k, hδ, hδc, hδs, hδlip, hk, hm, fun x hx => ?_⟩
  have hzero : δ (e x) = 0 := image_eq_zero_of_notMem_tsupport fun h => hx (hδs h)
  rw [hzero, add_zero]

/-- `RegularSlabFlow.UnitSpeedOn` is antitone with respect to the open region `U`. -/
theorem unitSpeedOn_mono {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} {f : M → ℝ} {a b : ℝ}
    {D : RegularSlabFlow I f a b} {U V : Set M}
    (hUV : V ⊆ U) (hU : D.UnitSpeedOn U) : D.UnitSpeedOn V :=
  fun x r t hrt hV => hU x r t hrt fun s hs => hUV (hV s hs)

/-- Along an orbit segment inside a unit-speed region `U`, the height drop
across `r ≤ m ≤ t` equals the sum of the two sub-segment drops. -/
theorem unitSpeedOn_height_split {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} {f : M → ℝ} {a b : ℝ}
    {D : RegularSlabFlow I f a b} {U : Set M} (hU : D.UnitSpeedOn U)
    (x : M) {r m t : ℝ} (hrm : r ≤ m) (hmt : m ≤ t)
    (htrack : ∀ s ∈ Icc r t, D.flow s x ∈ U) :
    f (D.flow r x) - f (D.flow t x) =
      (f (D.flow r x) - f (D.flow m x)) + (f (D.flow m x) - f (D.flow t x)) ∧
    f (D.flow r x) - f (D.flow m x) = m - r ∧
    f (D.flow m x) - f (D.flow t x) = t - m := by
  have h1 := hU x r m hrm fun s hs => htrack s ⟨hs.1, hs.2.trans hmt⟩
  have h2 := hU x m t hmt fun s hs => htrack s ⟨hrm.trans hs.1, hs.2⟩
  exact ⟨by ring, by linarith, by linarith⟩

/-- From a compact saturated regular band on an embedded manifold with exact
height coordinate `(e x).1 = f x`, `PaddedSlabs` constructs a padded regular
slab flow together with: (1) a positive padding margin `δ > 0`, (2) smoothness
of `spatialLevelPath`, (3) smooth slice embeddings at every height in
`[a - δ, b + δ]`, and (4) a joint smooth level-track embedding on the open
padded window `(a - δ, b + δ)`. -/
theorem exists_paddedRegularSlabFlow_with_embeddings {E H M V : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless] [IsManifold I ∞ M] [T2Space M]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {f : M → ℝ} {a b : ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hab : a ≤ b)
    (hc : IsCompact (f ⁻¹' Icc a b))
    (hr : ∀ s ∈ Icc a b, IsRegularValue I 𝓘(ℝ) f s)
    {e : M → ℝ × V} (he : Manifold.IsSmoothEmbedding I (𝓘(ℝ, ℝ).prod 𝓘(ℝ, V)) ∞ e)
    (hheight : ∀ x, (e x).1 = f x)
    {n : ℕ} (hn : Module.finrank ℝ E - Module.finrank ℝ ℝ = n) :
    let ha : IsRegularValue I 𝓘(ℝ) f a := hr a ⟨le_rfl, hab⟩
    letI := regularLevelChartedSpace (fun _ _ => hf.contMDiffAt.of_le (by simp)) ha hn
    ∃ (D : RegularSlabFlow I f a b) (δ : ℝ), 0 < δ ∧
      (∀ x, f x = a → ∀ s ∈ Icc (a - δ) (b + δ), f (D.flow (a - s) x) = s) ∧
      ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin n → ℝ)) 𝓘(ℝ, V) ∞ (D.spatialLevelPath e) ∧
      (∀ s ∈ Icc (a - δ) (b + δ),
        Manifold.IsSmoothEmbedding 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, V) ∞
          (fun x => D.spatialLevelPath e (s, x))) ∧
      Manifold.IsSmoothEmbedding (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin n → ℝ))
        (𝓘(ℝ, ℝ).prod 𝓘(ℝ, V)) ∞
        (fun p : (⟨Ioo (a - δ) (b + δ), isOpen_Ioo⟩ : TopologicalSpace.Opens ℝ) ×
          {x : M // f x = a} => (p.1, D.spatialLevelPath e (p.1, p.2))) := by
  have ha : IsRegularValue I 𝓘(ℝ) f a := hr a ⟨le_rfl, hab⟩
  obtain ⟨D, δ, hδ, hpad⟩ := exists_paddedRegularSlabFlow hf hab hc hr
  refine ⟨D, δ, hδ, hpad,
    D.contMDiff_spatialLevelPath he.contMDiff hf ha hn,
    fun s hs => D.isSmoothEmbedding_spatialLevelPath he hf ha hn s hheight
      (fun x hx => hpad x hx s hs),
    D.isSmoothEmbedding_levelTrack he hf ha hn
      ⟨Ioo (a - δ) (b + δ), isOpen_Ioo⟩ hheight
      (fun t x hx => hpad x hx t.val ⟨t.property.1.le, t.property.2.le⟩)⟩

/-- Every `AdaptedMovie` spans an ordered closed height interval `a ≤ b`. -/
theorem adaptedMovie_ordered {R : Type*} [CommRing R] {P : Gl2.Pigments R}
    {k Label : Type*} {T : LocalTemplates P k Label} {V : Type}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M]
    [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
    {G : MovieTrace T V} {f : M → ℝ} {e : M → SlabSpace V}
    {normal : SlabSpace V → E2} {C : Set V}
    {a b : ℝ} {C₀ : Type} {B : DiagramBoundary C₀}
    {D E₀ : FramedDiagram P k B}
    (A : AdaptedMovie I G f e normal C a b D E₀) : a ≤ b := by
  induction A with
  | regular hab _ _ _ _ _ _ _ => exact hab
  | morse slab _ _ _ _ _ _ => exact slab.height_mem.1.le.trans slab.height_mem.2.le
  | append _ _ ihl ihr => exact ihl.trans ihr

/-- Both endpoints `a` and `b` of any `AdaptedMovie` are covered by some leaf
interval of its intrinsic slab partition. -/
theorem adaptedMovie_covers_endpoints {R : Type*} [CommRing R] {P : Gl2.Pigments R}
    {k Label : Type*} {T : LocalTemplates P k Label} {V : Type}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M]
    [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
    {G : MovieTrace T V} {f : M → ℝ} {e : M → SlabSpace V}
    {normal : SlabSpace V → E2} {C : Set V}
    {a b : ℝ} {C₀ : Type} {B : DiagramBoundary C₀}
    {D E₀ : FramedDiagram P k B}
    (A : AdaptedMovie I G f e normal C a b D E₀) :
    (∃ q ∈ A.partition.intervals, a ∈ Icc q.1 q.2) ∧
      (∃ q ∈ A.partition.intervals, b ∈ Icc q.1 q.2) := by
  have hab := adaptedMovie_ordered A
  exact ⟨A.covers ⟨le_rfl, hab⟩, A.covers ⟨hab, le_rfl⟩⟩

/-- Counting regular and Morse leaves in an `AdaptedMovie`. -/
def adaptedMovieLeafCount {R : Type*} [CommRing R] {P : Gl2.Pigments R}
    {k Label : Type*} {T : LocalTemplates P k Label} {V : Type}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] [TopologicalSpace M]
    [ChartedSpace H M] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    [IsManifold I ∞ M] [T2Space M]
    {G : MovieTrace T V} {f : M → ℝ} {e : M → SlabSpace V}
    {normal : SlabSpace V → E2} {C : Set V}
    {a b : ℝ} {C₀ : Type} {B : DiagramBoundary C₀}
    {D E₀ : FramedDiagram P k B} :
    AdaptedMovie I G f e normal C a b D E₀ → ℕ
  | .regular .. => 1
  | .morse .. => 1
  | .append l r => adaptedMovieLeafCount l + adaptedMovieLeafCount r

/-- Every `AdaptedMovie` contains at least one elementary or regular leaf. -/
theorem adaptedMovieLeafCount_pos {R : Type*} [CommRing R] {P : Gl2.Pigments R}
    {k Label : Type*} {T : LocalTemplates P k Label} {V : Type}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] [TopologicalSpace M]
    [ChartedSpace H M] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    [IsManifold I ∞ M] [T2Space M]
    {G : MovieTrace T V} {f : M → ℝ} {e : M → SlabSpace V}
    {normal : SlabSpace V → E2} {C : Set V}
    {a b : ℝ} {C₀ : Type} {B : DiagramBoundary C₀}
    {D E₀ : FramedDiagram P k B}
    (A : AdaptedMovie I G f e normal C a b D E₀) :
    0 < adaptedMovieLeafCount A := by
  induction A with
  | regular _ _ _ _ _ _ _ _ => exact Nat.one_pos
  | morse _ _ _ _ _ _ _ => exact Nat.one_pos
  | append _ _ ihl _ => exact Nat.add_pos_left ihl _

/-- Counting Morse leaves in an `AdaptedMovie`. -/
def adaptedMovieMorseCount {R : Type*} [CommRing R] {P : Gl2.Pigments R}
    {k Label : Type*} {T : LocalTemplates P k Label} {V : Type}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] [TopologicalSpace M]
    [ChartedSpace H M] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    [IsManifold I ∞ M] [T2Space M]
    {G : MovieTrace T V} {f : M → ℝ} {e : M → SlabSpace V}
    {normal : SlabSpace V → E2} {C : Set V}
    {a b : ℝ} {C₀ : Type} {B : DiagramBoundary C₀}
    {D E₀ : FramedDiagram P k B} :
    AdaptedMovie I G f e normal C a b D E₀ → ℕ
  | .regular .. => 0
  | .morse .. => 1
  | .append l r => adaptedMovieMorseCount l + adaptedMovieMorseCount r

/-- An `AdaptedMovie` with zero Morse leaves always reads as a regular
`FramedMovie` (free of Morse and coupon constructors). -/
theorem readMovie_isRegular_of_morseCount_eq_zero {R : Type*} [CommRing R]
    {P : Gl2.Pigments R} {k Label : Type*} {T : LocalTemplates P k Label}
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] [TopologicalSpace M]
    [ChartedSpace H M] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    [IsManifold I ∞ M] [T2Space M]
    {G : MovieTrace T V} {f : M → ℝ} {e : M → SlabSpace V}
    {normal : SlabSpace V → E2} {C : Set V}
    {a b : ℝ} {C₀ : Type} {B : DiagramBoundary C₀}
    {D E₀ : FramedDiagram P k B}
    (A : AdaptedMovie I G f e normal C a b D E₀)
    (h0 : adaptedMovieMorseCount A = 0) : A.readMovie.IsRegular := by
  induction A with
  | regular _ _ _ _ _ _ hreg _ => exact hreg
  | morse _ _ _ _ _ _ _ => simp [adaptedMovieMorseCount] at h0
  | append l r ihl ihr =>
    have hlr : adaptedMovieMorseCount l = 0 ∧ adaptedMovieMorseCount r = 0 :=
      Nat.add_eq_zero_iff.mp h0
    exact ⟨ihl hlr.1, ihr hlr.2⟩

/-- Every leaf in `AdaptedMovie.regularProducts` plus `adaptedMovieMorseCount`
accounts for the total leaf count of the adapted movie. -/
theorem length_regularProducts_add_morseCount {R : Type*} [CommRing R]
    {P : Gl2.Pigments R} {k Label : Type*} {T : LocalTemplates P k Label}
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] [TopologicalSpace M]
    [ChartedSpace H M] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    [IsManifold I ∞ M] [T2Space M]
    {G : MovieTrace T V} {f : M → ℝ} {e : M → SlabSpace V}
    {normal : SlabSpace V → E2} {C : Set V}
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hheight : ∀ x, (e x).1 = f x)
    {a b : ℝ} {C₀ : Type} {B : DiagramBoundary C₀}
    {D E₀ : FramedDiagram P k B}
    (A : AdaptedMovie I G f e normal C a b D E₀) :
    (A.regularProducts hf hheight).length + adaptedMovieMorseCount A =
      adaptedMovieLeafCount A := by
  induction A with
  | regular _ _ _ _ _ _ _ _ =>
    simp [AdaptedMovie.regularProducts, adaptedMovieMorseCount, adaptedMovieLeafCount]
  | morse _ _ _ _ _ _ _ =>
    simp [AdaptedMovie.regularProducts, adaptedMovieMorseCount, adaptedMovieLeafCount]
  | append l r ihl ihr =>
    simp only [AdaptedMovie.regularProducts, List.length_append,
      adaptedMovieMorseCount, adaptedMovieLeafCount]
    omega

/-- Compatibility of an `AdaptedMovie` transfers monotonically from a stronger
`SlabTracePasting` seam condition to any weaker one. -/
theorem adaptedMovie_compatible_mono {R : Type*} [CommRing R]
    {P : Gl2.Pigments R} {k Label : Type*} {T : LocalTemplates P k Label}
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M]
    [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
    {G : MovieTrace T V} {f : M → ℝ} {e : M → SlabSpace V}
    {normal : SlabSpace V → E2} {C : Set V}
    (J₁ J₂ : SlabTracePasting G f e normal C)
    (himp : ∀ {C₁ : Type} {B₁ : DiagramBoundary C₁} (a m b : ℝ)
      {D₁ E₁ F₁ : FramedDiagram P k B₁}
      (l : FramedMovie T D₁ E₁) (r : FramedMovie T E₁ F₁),
      J₁.Compatible a m b l r → J₂.Compatible a m b l r)
    {a b : ℝ} {C₀ : Type} {B : DiagramBoundary C₀}
    {D E₀ : FramedDiagram P k B}
    (A : AdaptedMovie I G f e normal C a b D E₀)
    (hA : A.Compatible J₁) : A.Compatible J₂ := by
  induction A with
  | regular _ _ _ _ _ _ _ _ => trivial
  | morse _ _ _ _ _ _ _ => trivial
  | append l r ihl ihr =>
    exact ⟨ihl hA.1, ihr hA.2.1, himp _ _ _ _ _ hA.2.2⟩

/-- Iterated three-way `joinTrace_sameGerm`: three independently placed closed
bands reading one continuation produce the full germ of the entire band. -/
theorem joinTrace_three_sameGerm {V : Type} [NormedAddCommGroup V]
    {S L M R : SurfaceData (SlabSpace V)} {a m₁ m₂ b : ℝ}
    (ha : a ≤ m₁) (hm : m₁ ≤ m₂) (hb : m₂ ≤ b)
    (hL : (traceOn L (Icc a m₁)).SameGerm (traceOn S (Icc a m₁)))
    (hM : (traceOn M (Icc m₁ m₂)).SameGerm (traceOn S (Icc m₁ m₂)))
    (hR : (traceOn R (Icc m₂ b)).SameGerm (traceOn S (Icc m₂ b))) :
    (traceOn (joinTrace (joinTrace L M m₁) R m₂) (Icc a b)).SameGerm
      (traceOn S (Icc a b)) :=
  joinTrace_sameGerm (ha.trans hm) hb (joinTrace_sameGerm ha hm hL hM) hR

/-- `PlacedSlabs` is stable under replacing the ambient continuation `S` by any
same-germ surface `S'`. -/
theorem placedSlabs_congr_sameGerm {R : Type*} [CommRing R] {P : Gl2.Pigments R}
    {k Label : Type*} {T : LocalTemplates P k Label} {V : Type}
    [NormedAddCommGroup V] [NormedSpace ℝ V] {ι : Type} {B : DiagramBoundary ι}
    {G : MovieTrace.Templates T V} {S S' : SurfaceData (SlabSpace V)}
    (hSS' : S.SameGerm S') {D E : FramedDiagram P k B} {a b : ℝ}
    {clip : FramedMovie T D E} (h : G.PlacedSlabs S a b clip) :
    G.PlacedSlabs S' a b clip := by
  induction h with
  | leaf germ => exact .leaf (germ.trans (traceOn_sameGerm hSS' _))
  | append ham hmb cut _ _ ihl ihr => exact .append ham hmb cut ihl ihr

/-- Any two `PlacedSlabs` readings of the same continuation `S` over `[a, b]`
produce traces with the exact same germ and admit a collared height-preserving
ambient comparison realization between their traces. -/
theorem placedSlabs_compare {R : Type*} [CommRing R] {P : Gl2.Pigments R}
    {k Label : Type*} {T : LocalTemplates P k Label} {V : Type}
    [NormedAddCommGroup V] [NormedSpace ℝ V] {ι : Type} {B : DiagramBoundary ι}
    {G : MovieTrace.Templates T V} {S : SurfaceData (SlabSpace V)}
    {D E : FramedDiagram P k B} {a b : ℝ}
    {clip₁ clip₂ : FramedMovie T D E}
    (h₁ : G.PlacedSlabs S a b clip₁) (h₂ : G.PlacedSlabs S a b clip₂)
    (C : Set (SlabSpace V)) :
    ((MovieTrace.ofTemplates G).trace a b clip₁).SameGerm
      ((MovieTrace.ofTemplates G).trace a b clip₂) ∧
    Nonempty (RelativeSlabRealization
      ((MovieTrace.ofTemplates G).trace a b clip₁)
      ((MovieTrace.ofTemplates G).trace a b clip₂) C) :=
  ⟨h₁.sameGerm.trans h₂.sameGerm.symm,
    ⟨(h₁.realize C).val.compare (h₂.realize C).val (SurfaceData.SameGerm.refl _)⟩⟩

/-- Every `ProductCuts` stationary subdivision whose internal cuts match the
chosen `Templates.cut` function induces a `Templates.PlacedSlabs` certificate
for the stationary product surface `productTrace (G.still D) univ`. -/
def ProductCutsMatches {R : Type*} [CommRing R] {P : Gl2.Pigments R}
    {k Label : Type*} {T : LocalTemplates P k Label} {V : Type}
    [NormedAddCommGroup V] [NormedSpace ℝ V] {ι : Type} {B : DiagramBoundary ι}
    (G : MovieTrace.Templates T V) (D : FramedDiagram P k B) :
    {a b : ℝ} → FramedMovie.ProductCuts a b → Prop
  | _, _, .single _ => True
  | a, b, .split (m := m) l r =>
      G.cut a b (l.movie (T := T) D) (r.movie (T := T) D) = m ∧
        ProductCutsMatches G D l ∧ ProductCutsMatches G D r

/-- Inductive construction of a `PlacedSlabs` reading from any matching
`ProductCuts` subdivision, bridging `FramedCutTemplates` and
`StationaryPlacedSlabs`. -/
theorem placedSlabs_of_productCuts {R : Type*} [CommRing R] {P : Gl2.Pigments R}
    {k Label : Type*} {T : LocalTemplates P k Label} {V : Type}
    [NormedAddCommGroup V] [NormedSpace ℝ V] {ι : Type} {B : DiagramBoundary ι}
    (G : MovieTrace.Templates T V) (D : FramedDiagram P k B) {a b : ℝ}
    (cuts : FramedMovie.ProductCuts a b) (hm : ProductCutsMatches G D cuts) :
    G.PlacedSlabs (productTrace (G.still D) univ) a b (cuts.movie (T := T) D) := by
  induction cuts with
  | single =>
    refine .leaf ?_
    rw [FramedMovie.ProductCuts.movie, MovieTrace.ofTemplates_identity,
      traceOn_productTrace_of_subset _ (subset_univ _)]
  | split l r ihl ihr =>
    exact .append l.ordered r.ordered hm.1 (ihl hm.2.1) (ihr hm.2.2)

/-- For any matching `ProductCuts` subdivision, the `PlacedSlabs` trace has the
exact same germ as `cuts.trace (G.still D)` and admits a stationary
`CollaredSlabRealization` fixing any protected collar `C`. -/
theorem productCuts_placedSlabs_realization {R : Type*} [CommRing R]
    {P : Gl2.Pigments R} {k Label : Type*} {T : LocalTemplates P k Label}
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {ι : Type}
    {B : DiagramBoundary ι} (G : MovieTrace.Templates T V)
    (D : FramedDiagram P k B) {a b : ℝ}
    (cuts : FramedMovie.ProductCuts a b) (hm : ProductCutsMatches G D cuts)
    (C : Set (SlabSpace V)) :
    ((MovieTrace.ofTemplates G).trace a b (cuts.movie (T := T) D)).SameGerm
      (cuts.trace (G.still D)) ∧
    Nonempty (CollaredSlabRealization
      ((MovieTrace.ofTemplates G).trace a b (cuts.movie (T := T) D))
      (traceOn (productTrace (G.still D) univ) (Icc a b)) C a b) := by
  have hp := placedSlabs_of_productCuts G D cuts hm
  have hgerm := hp.sameGerm
  rw [traceOn_productTrace_of_subset (G.still D) (subset_univ _),
    ← cuts.trace_eq (G.still D)] at hgerm
  exact ⟨hgerm, ⟨hp.realize C⟩⟩

/-- A `RegularSlabProduct` produces both a `RelativeSlabRealization` of the
lower product and a stationary `CollaredSlabRealization` after ambient
placement, whose final germ equals the embedded slab. -/
theorem regularSlabProduct_dual_realizations {V : Type}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M]
    [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
    {f : M → ℝ} {a b : ℝ} {e : M → SlabSpace V} {N : SlabSpace V → E2}
    {C : Set V} {D : RegularSlabFlow I f a b} (P : RegularSlabProduct e N D C)
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hab : a ≤ b) (hheight : ∀ x, (e x).1 = f x) :
    Nonempty (RelativeSlabRealization (lowerProduct e N f a b)
      (embeddedSlab e N f a b) (univ ×ˢ C)) ∧
    Nonempty (CollaredSlabRealization
      ((lowerProduct e N f a b).map (P.spatial.ambientMotion P.clock).final.toEquiv)
      (embeddedSlab e N f a b) (univ ×ˢ C) a b) :=
  ⟨⟨P.realization hf hab hheight⟩, ⟨P.stationaryAfterPlacement hf hab hheight⟩⟩

/-- Pillar 3 package unifying adapted surface movies, pasting adapters,
template-based placed slabs, and regular-band flow padding. -/
structure AmbientSlabAdaptedMovieSystem {R : Type*} [CommRing R]
    {P : Gl2.Pigments R} {k Label : Type*} (T : LocalTemplates P k Label)
    (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] [TopologicalSpace M]
    [ChartedSpace H M] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
    [IsManifold I ∞ M] [T2Space M]
    (a b : ℝ) {C₀ : Type} (B : DiagramBoundary C₀) (D₀ D₁ : FramedDiagram P k B) where
  /-- Geometric template family generating the `MovieTrace`. -/
  templates : MovieTrace.Templates T V
  /-- The adapted surface movie over the band `[a, b]`. -/
  surfaceMovie : AdaptedSurfaceMovie (I := I) (M := M)
    (MovieTrace.ofTemplates templates) a b B D₀ D₁
  /-- Global pasting adapter for assembling clip realizations. -/
  pasting : SlabTracePasting (MovieTrace.ofTemplates templates)
    surfaceMovie.height surfaceMovie.embedding surfaceMovie.normal surfaceMovie.collars
  /-- Seam-compatibility certificate for the adapted movie reading. -/
  compatible : surfaceMovie.reading.Compatible pasting

/-- The number of Morse leaves in an `AdaptedMovie` never exceeds its total
leaf count. -/
theorem adaptedMovieMorseCount_le_leafCount {R : Type*} [CommRing R]
    {P : Gl2.Pigments R} {k Label : Type*} {T : LocalTemplates P k Label}
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] [TopologicalSpace M]
    [ChartedSpace H M] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    [IsManifold I ∞ M] [T2Space M]
    {G : MovieTrace T V} {f : M → ℝ} {e : M → SlabSpace V}
    {normal : SlabSpace V → E2} {C : Set V}
    {a b : ℝ} {C₀ : Type} {B : DiagramBoundary C₀}
    {D E₀ : FramedDiagram P k B}
    (A : AdaptedMovie I G f e normal C a b D E₀) :
    adaptedMovieMorseCount A ≤ adaptedMovieLeafCount A := by
  induction A with
  | regular _ _ _ _ _ _ _ _ => simp [adaptedMovieMorseCount, adaptedMovieLeafCount]
  | morse _ _ _ _ _ _ _ => simp [adaptedMovieMorseCount, adaptedMovieLeafCount]
  | append _ _ ihl ihr =>
    simp only [adaptedMovieMorseCount, adaptedMovieLeafCount]
    omega

/-- Reassociating three appended `AdaptedMovie`s is related on the nose by a
single `FramedMovie.CutTemplate.reassociate` move on their read movies. -/
theorem adaptedMovie_readMovie_append_reassociate {R : Type*} [CommRing R]
    {P : Gl2.Pigments R} {k Label : Type*} {T : LocalTemplates P k Label}
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M]
    [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
    {G : MovieTrace T V} {f : M → ℝ} {e : M → SlabSpace V}
    {normal : SlabSpace V → E2} {C : Set V}
    {a m₁ m₂ b : ℝ} {C₀ : Type} {B : DiagramBoundary C₀}
    {D E₀ F₀ K₀ : FramedDiagram P k B}
    (A₁ : AdaptedMovie I G f e normal C a m₁ D E₀)
    (A₂ : AdaptedMovie I G f e normal C m₁ m₂ E₀ F₀)
    (A₃ : AdaptedMovie I G f e normal C m₂ b F₀ K₀) :
    FramedMovie.CutTemplate
      ((A₁.append A₂).append A₃).readMovie
      (A₁.append (A₂.append A₃)).readMovie :=
  FramedMovie.CutTemplate.reassociate A₁.readMovie A₂.readMovie A₃.readMovie

/-- Every `PlacedSlabs` subdivision induces both a `SurfaceData.Pastes`
decomposition of the joined trace and exact full-germ agreement of its two
children along the shared cut level `m`. -/
theorem placedSlabs_subdivision_pastes_and_seam {R : Type*} [CommRing R]
    {P : Gl2.Pigments R} {k Label : Type*} {T : LocalTemplates P k Label}
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {ι : Type}
    {B : DiagramBoundary ι} {G : MovieTrace.Templates T V}
    {S : SurfaceData (SlabSpace V)} {D E F : FramedDiagram P k B}
    {a m b : ℝ} {left : FramedMovie T D E} {right : FramedMovie T E F}
    (ham : a ≤ m) (hmb : m ≤ b) (cut : G.cut a b left right = m)
    (l : G.PlacedSlabs S a m left) (r : G.PlacedSlabs S m b right) :
    SurfaceData.Pastes
      ((MovieTrace.ofTemplates G).trace a b (.then left right))
      ((MovieTrace.ofTemplates G).trace a m left)
      ((MovieTrace.ofTemplates G).trace m b right) ∧
    (traceOn ((MovieTrace.ofTemplates G).trace a m left) {m}).SameGerm
      (traceOn ((MovieTrace.ofTemplates G).trace m b right) {m}) :=
  (MovieTrace.Templates.PlacedSlabs.subdivision ham hmb cut l r).pastes

/-- Every `AmbientSlabAdaptedMovieSystem` yields: (1) ordered band endpoints
`a ≤ b`, (2) full coverage of `[a, b]` by its intrinsic partition, and (3) a
global `RelativeSlabRealization` of its read movie onto the embedded slab. -/
theorem AmbientSlabAdaptedMovieSystem.unify_realization {R : Type*} [CommRing R]
    {P : Gl2.Pigments R} {k Label : Type*} {T : LocalTemplates P k Label}
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] [TopologicalSpace M]
    [ChartedSpace H M] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    [IsManifold I ∞ M] [T2Space M]
    {a b : ℝ} {C₀ : Type} {B : DiagramBoundary C₀} {D₀ D₁ : FramedDiagram P k B}
    (sys : AmbientSlabAdaptedMovieSystem T V (M := M) I a b B D₀ D₁) :
    a ≤ b ∧
    (∀ t ∈ Icc a b, ∃ q ∈ sys.surfaceMovie.reading.partition.intervals, t ∈ Icc q.1 q.2) ∧
    Nonempty (RelativeSlabRealization
      ((MovieTrace.ofTemplates sys.templates).trace a b sys.surfaceMovie.reading.readMovie)
      (embeddedSlab sys.surfaceMovie.embedding sys.surfaceMovie.normal sys.surfaceMovie.height a b)
      (univ ×ˢ sys.surfaceMovie.collars)) :=
  ⟨adaptedMovie_ordered sys.surfaceMovie.reading,
    fun _ ht => sys.surfaceMovie.reading.covers ht,
    sys.surfaceMovie.reading.readMovie_represents sys.pasting sys.compatible⟩

end AmbientLiftsAndAdaptedSlabs

/-! ### Section 4: Parametric Cuts, Smooth Cut Families, Relative Cuts & Smoothing -/

section ParametricSmoothCutsAndSmoothing

/-- `RegularCutOn` is antitone in the reference carrier set. -/
theorem regularCutOn_mono {P X E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {height : P × X → ℝ} {joint : P × X → E →L[ℝ] F}
    {K₁ K₂ : Set X} (hsub : K₁ ⊆ K₂) {p : P} {a : ℝ}
    (h : RegularCutOn height joint K₂ p a) :
    RegularCutOn height joint K₁ p a :=
  fun x hx => h x (hsub hx)

/-- `RegularCutOn` holds on a union of carriers iff it holds on both pieces. -/
theorem regularCutOn_union_iff {P X E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {height : P × X → ℝ} {joint : P × X → E →L[ℝ] F}
    {K₁ K₂ : Set X} {p : P} {a : ℝ} :
    RegularCutOn height joint (K₁ ∪ K₂) p a ↔
      RegularCutOn height joint K₁ p a ∧ RegularCutOn height joint K₂ p a :=
  ⟨fun h => ⟨regularCutOn_mono subset_union_left h, regularCutOn_mono subset_union_right h⟩,
    fun ⟨h₁, h₂⟩ x hx => hx.elim (h₁ x) (h₂ x)⟩

/-- `AvoidsCutOn` is antitone in the avoided ball region. -/
theorem avoidsCutOn_mono {P X : Type*} {height : P × X → ℝ}
    {B₁ B₂ : Set X} (hsub : B₁ ⊆ B₂) {p : P} {a : ℝ}
    (h : AvoidsCutOn height B₂ p a) : AvoidsCutOn height B₁ p a :=
  fun x hx => h x (hsub hx)

/-- `AvoidsCutOn` holds on a union of avoided sets iff it holds on both. -/
theorem avoidsCutOn_union_iff {P X : Type*} {height : P × X → ℝ}
    {B₁ B₂ : Set X} {p : P} {a : ℝ} :
    AvoidsCutOn height (B₁ ∪ B₂) p a ↔
      AvoidsCutOn height B₁ p a ∧ AvoidsCutOn height B₂ p a :=
  ⟨fun h => ⟨avoidsCutOn_mono subset_union_left h, avoidsCutOn_mono subset_union_right h⟩,
    fun ⟨h₁, h₂⟩ x hx => hx.elim (h₁ x) (h₂ x)⟩

/-- Shifting the height family and target level by the same constant `c`
preserves both `RegularCutOn` and `AvoidsCutOn`. -/
theorem regularCutOn_and_avoids_shift {P X E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (height : P × X → ℝ) (joint : P × X → E →L[ℝ] F)
    (K B : Set X) (p : P) (a c : ℝ) :
    (RegularCutOn (fun z => height z + c) joint K p (a + c) ↔
      RegularCutOn height joint K p a) ∧
    (AvoidsCutOn (fun z => height z + c) B p (a + c) ↔
      AvoidsCutOn height B p a) := by
  constructor
  · exact ⟨fun h x hx hxa => h x hx (by linarith),
      fun h x hx hxa => h x hx (by linarith)⟩
  · exact ⟨fun h x hx hxa => h x hx (by linarith),
      fun h x hx hxa => h x hx (by linarith)⟩

/-- Simultaneous regularity and ball-avoidance over a finite family of compact
carriers and ball sets is open in parameter-level space. -/
theorem isOpen_regularCutOn_avoids_finset {P X E F ι : Type*}
    [TopologicalSpace P] [TopologicalSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (s : Finset ι) (height : ι → P × X → ℝ) (joint : ι → P × X → E →L[ℝ] F)
    (hh : ∀ i ∈ s, Continuous (height i)) (hj : ∀ i ∈ s, Continuous (joint i))
    (K B : ι → Set X) (hK : ∀ i ∈ s, IsCompact (K i)) (hB : ∀ i ∈ s, IsCompact (B i)) :
    IsOpen {z : P × ℝ | ∀ i ∈ s,
      RegularCutOn (height i) (joint i) (K i) z.1 z.2 ∧
        AvoidsCutOn (height i) (B i) z.1 z.2} := by
  have heq : {z : P × ℝ | ∀ i ∈ s,
      RegularCutOn (height i) (joint i) (K i) z.1 z.2 ∧
        AvoidsCutOn (height i) (B i) z.1 z.2} =
      ⋂ i ∈ s, ({z : P × ℝ | RegularCutOn (height i) (joint i) (K i) z.1 z.2} ∩
        {z : P × ℝ | AvoidsCutOn (height i) (B i) z.1 z.2}) := by
    ext z
    simp
  rw [heq]
  exact isOpen_biInter_finset fun i hi =>
    (isOpen_regularCutOn (height i) (joint i) (hh i hi) (hj i hi) (hK i hi)).inter
      (isOpen_avoidsCutOn (height i) (hh i hi) (hB i hi))

/-- Evaluating `relativeGraphHeight` at parameter `0` recovers `base`. -/
theorem relativeGraphHeight_zero (base bump : E4 → ℝ) (x : E4) :
    relativeGraphHeight base bump (0, x) = base x := by
  simp [relativeGraphHeight]

/-- `relativeGraphHeight` translates additively in its scalar parameter. -/
theorem relativeGraphHeight_add_param (base bump : E4 → ℝ) (s t : ℝ) (x : E4) :
    relativeGraphHeight base bump (s + t, x) =
      relativeGraphHeight (fun y => relativeGraphHeight base bump (s, y)) bump (t, x) := by
  simp only [relativeGraphHeight]
  ring

/-- On the zero set of `bump`, `relativeGraphHeight` agrees identically with
`base` at every deformation parameter `s`. -/
theorem relativeGraphHeight_eq_on_zeroSet (base bump : E4 → ℝ) (s : ℝ) :
    EqOn (fun x => relativeGraphHeight base bump (s, x)) base {x | bump x = 0} :=
  relativeGraphHeight_eq_on base bump (fun _ hx => hx) s

/-- Combining `SmoothCutFamilies` and `ParametricCuts`: for a smooth framing
and smooth `relativeGraphHeight` cut family, the set of parameters and levels
that are jointly regular on compact `K` and avoid compact `B` is open. -/
theorem isOpen_smoothRegularCuts_avoids_relativeGraph
    (framing : ℝ × E4 → E2) (base bump : E4 → ℝ)
    (hf : ContDiff ℝ ∞ framing) (hb : ContDiff ℝ ∞ base) (hbu : ContDiff ℝ ∞ bump)
    {K B : Set E4} (hK : IsCompact K) (hB : IsCompact B) :
    IsOpen {z : ℝ × ℝ |
      (∀ x ∈ K, relativeGraphHeight base bump (z.1, x) = z.2 →
        Function.Surjective
          (fderiv ℝ (fun y => (framing (z.1, y), relativeGraphHeight base bump (z.1, y))) x)) ∧
      AvoidsCutOn (relativeGraphHeight base bump) B z.1 z.2} :=
  (isOpen_smoothRegularCuts framing (relativeGraphHeight base bump) hf
    (contDiff_relativeGraphHeight base bump hb hbu) hK).inter
    (isOpen_avoidsCutOn (relativeGraphHeight base bump)
      (contDiff_relativeGraphHeight base bump hb hbu).continuous hB)

/-- Finite smooth regular-cut cover: on a compact parameter set `T`, a family
of smooth framings and smooth heights with pointwise regular ball-avoiding cuts
admits a finite subcover retaining the actual spatial Fréchet derivatives. -/
theorem exists_finite_smoothRegularCut_cover {P ι : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    (framing : ι → P × E4 → E2) (height : ι → P × E4 → ℝ) (level : ι → ℝ)
    (hf : ∀ i, ContDiff ℝ ∞ (framing i)) (hh : ∀ i, ContDiff ℝ ∞ (height i))
    {K B : Set E4} (hK : IsCompact K) (hB : IsCompact B)
    {T : Set P} (hT : IsCompact T)
    (hex : ∀ p ∈ T, ∃ i,
      (∀ x ∈ K, height i (p, x) = level i →
        Function.Surjective
          (fderiv ℝ (fun y => (framing i (p, y), height i (p, y))) x)) ∧
      AvoidsCutOn (height i) B p (level i)) :
    ∃ I : Finset ι, ∀ p ∈ T, ∃ i ∈ I,
      (∀ x ∈ K, height i (p, x) = level i →
        Function.Surjective
          (fderiv ℝ (fun y => (framing i (p, y), height i (p, y))) x)) ∧
      AvoidsCutOn (height i) B p (level i) := by
  have hhex : ∀ p ∈ T, ∃ i,
      RegularCutOn (height i) (spatialJointDifferential (framing i) (height i)) K p (level i) ∧
      AvoidsCutOn (height i) B p (level i) := by
    intro p hp
    obtain ⟨i, hreg, hav⟩ := hex p hp
    refine ⟨i, fun x hx hxl => ?_, hav⟩
    rw [spatialJointDifferential_eq_fderiv (framing i) (height i) (hf i) (hh i) p x]
    exact hreg x hx hxl
  obtain ⟨I, hI⟩ := exists_finite_regularCut_cover height
    (fun i => spatialJointDifferential (framing i) (height i)) level
    (fun i => (hh i).continuous)
    (fun i => continuous_spatialJointDifferential (framing i) (height i) (hf i) (hh i))
    hK hB hT hhex
  refine ⟨I, fun p hp => ?_⟩
  obtain ⟨i, hiI, hreg, hav⟩ := hI p hp
  refine ⟨i, hiI, fun x hx hxl => ?_, hav⟩
  rw [← spatialJointDifferential_eq_fderiv (framing i) (height i) (hf i) (hh i) p x]
  exact hreg x hx hxl

/-- Unification of `RelativeCutExistence` and `SmoothCutFamilies`: an arbitrarily
small parameter `s` gives a smooth `relativeGraphHeight base bump (s, ·)` whose
zero cut is regular along an embedded/immersed sheet `ι : M → E4`, avoids a
compact ambient region `B`, and agrees identically with `base` on the protected
zero set of `bump`. -/
theorem exists_relativeGraphHeight_regular_avoiding {E H M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [LindelofSpace M]
    (ι : M → E4) (base bump : E4 → ℝ)
    (hι : ContMDiff I 𝓘(ℝ, E4) ∞ ι)
    (hb : ContDiff ℝ ∞ base) (hbu : ContDiff ℝ ∞ bump)
    (hnonneg : ∀ x : M, 0 ≤ bump (ι x))
    (hgood : ∀ x, bump (ι x) = 0 → base (ι x) = 0 →
      IsRegularPoint I 𝓘(ℝ) (base ∘ ι) x)
    {B : Set E4} (hB : IsCompact B) (haway : ∀ y ∈ B, base y ≠ 0)
    {r : ℝ} (hr : 0 < r) :
    ∃ s : ℝ, ‖s‖ < r ∧
      IsRegularValue I 𝓘(ℝ) (fun x => relativeGraphHeight base bump (s, ι x)) 0 ∧
      AvoidsCutOn (relativeGraphHeight base bump) B s 0 ∧
      EqOn (fun y => relativeGraphHeight base bump (s, y)) base {y | bump y = 0} := by
  obtain ⟨a, har, hreg, hav, _⟩ := exists_relativeRegularCut_avoiding (I := I) ι base bump
    (hb.contMDiff.comp hι) (hbu.contMDiff.comp hι) hb.continuous hbu.continuous
    hnonneg hgood hB haway hr
  refine ⟨-a, by simpa only [norm_neg] using har, ?_, ?_,
    relativeGraphHeight_eq_on_zeroSet base bump (-a)⟩
  · have heq : (fun x => relativeGraphHeight base bump (-a, ι x)) =
        (fun x => base (ι x) + bump (ι x) * a) := funext fun x => by
      simp only [relativeGraphHeight]
      ring
    exact heq ▸ hreg
  · intro y hy
    have heq : relativeGraphHeight base bump (-a, y) = base y + bump y * a := by
      simp only [relativeGraphHeight]
      ring
    exact heq ▸ hav y hy

/-- At any fixed cut level `a`, `RegularCutOn` is an open condition in the
parameter space `P`. -/
theorem isOpen_regularCutOn_fixedLevel {P X E F : Type*}
    [TopologicalSpace P] [TopologicalSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (height : P × X → ℝ) (joint : P × X → E →L[ℝ] F)
    (hh : Continuous height) (hj : Continuous joint) {K : Set X} (hK : IsCompact K)
    (a : ℝ) : IsOpen {p : P | RegularCutOn height joint K p a} :=
  (isOpen_regularCutOn height joint hh hj hK).preimage
    (continuous_id.prodMk continuous_const)

/-- At any fixed cut level `a`, `AvoidsCutOn` is an open condition in the
parameter space `P`. -/
theorem isOpen_avoidsCutOn_fixedLevel {P X : Type*}
    [TopologicalSpace P] [TopologicalSpace X]
    (height : P × X → ℝ) (hh : Continuous height) {B : Set X} (hB : IsCompact B)
    (a : ℝ) : IsOpen {p : P | AvoidsCutOn height B p a} :=
  (isOpen_avoidsCutOn height hh hB).preimage (continuous_id.prodMk continuous_const)

/-- `RegularCutOn` holds on a finite indexed union of carriers iff it holds on
every member of the finite index set. -/
theorem regularCutOn_biUnion_finset_iff {P X E F ι : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {height : P × X → ℝ} {joint : P × X → E →L[ℝ] F}
    (s : Finset ι) (K : ι → Set X) {p : P} {a : ℝ} :
    RegularCutOn height joint (⋃ i ∈ s, K i) p a ↔
      ∀ i ∈ s, RegularCutOn height joint (K i) p a := by
  constructor
  · intro h i hi x hx
    exact h x (Set.mem_biUnion hi hx)
  · intro h x hx
    rcases Set.mem_iUnion₂.mp hx with ⟨i, hi, hxi⟩
    exact h i hi x hxi

/-- `AvoidsCutOn` holds on a finite indexed union of ball regions iff it holds
on every member of the finite index set. -/
theorem avoidsCutOn_biUnion_finset_iff {P X ι : Type*}
    {height : P × X → ℝ} (s : Finset ι) (B : ι → Set X) {p : P} {a : ℝ} :
    AvoidsCutOn height (⋃ i ∈ s, B i) p a ↔
      ∀ i ∈ s, AvoidsCutOn height (B i) p a := by
  constructor
  · intro h i hi x hx
    exact h x (Set.mem_biUnion hi hx)
  · intro h x hx
    rcases Set.mem_iUnion₂.mp hx with ⟨i, hi, hxi⟩
    exact h i hi x hxi

/-- Negating the bump function in `relativeGraphHeight` is equivalent to
negating the scalar deformation parameter. -/
theorem relativeGraphHeight_neg_bump (base bump : E4 → ℝ) (s : ℝ) (x : E4) :
    relativeGraphHeight base (-bump) (s, x) = relativeGraphHeight base bump (-s, x) := by
  simp only [relativeGraphHeight, Pi.neg_apply]
  ring

/-- At any fixed cut level `a`, smooth regular cuts with the actual spatial
Fréchet derivative form an open subset of parameter space `P`. -/
theorem isOpen_smoothRegularCuts_fixedLevel {P : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    (framing : P × E4 → E2) (height : P × E4 → ℝ)
    (hf : ContDiff ℝ ∞ framing) (hh : ContDiff ℝ ∞ height)
    {K : Set E4} (hK : IsCompact K) (a : ℝ) :
    IsOpen {p : P | ∀ x ∈ K, height (p, x) = a →
      Function.Surjective
        (fderiv ℝ (fun y => (framing (p, y), height (p, y))) x)} :=
  (isOpen_smoothRegularCuts framing height hf hh hK).preimage
    (continuous_id.prodMk continuous_const)

/-- Shifting a height function extends `dense_relativeRegularCuts` from level `0`
to any target cut level `c : ℝ`. -/
theorem dense_relativeRegularCuts_at_level {E H M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [LindelofSpace M]
    (height cutoff : M → ℝ) (c : ℝ)
    (hh : ContMDiff I 𝓘(ℝ) ∞ height) (hc : ContMDiff I 𝓘(ℝ) ∞ cutoff)
    (hnonneg : ∀ x, 0 ≤ cutoff x)
    (hgood : ∀ x, cutoff x = 0 → height x = c → IsRegularPoint I 𝓘(ℝ) height x) :
    Dense {a : ℝ | IsRegularValue I 𝓘(ℝ) (fun x => height x + cutoff x * a) c} := by
  have hsub_reg : ∀ (g : M → ℝ) (x : M),
      MDifferentiableAt I 𝓘(ℝ) g x →
      (IsRegularPoint I 𝓘(ℝ) (fun y => g y - c) x ↔ IsRegularPoint I 𝓘(ℝ) g x) := by
    intro g x hg
    have hcomp : HasMFDerivAt I 𝓘(ℝ) ((fun r : ℝ => r - c) ∘ g) x
        ((ContinuousLinearMap.id ℝ ℝ).comp (mfderiv I 𝓘(ℝ) g x)) :=
      ((hasFDerivAt_id (g x)).sub_const c).hasMFDerivAt.comp x hg.hasMFDerivAt
    have hd : mfderiv I 𝓘(ℝ) (fun y => g y - c) x =
        (ContinuousLinearMap.id ℝ ℝ).comp (mfderiv I 𝓘(ℝ) g x) := hcomp.mfderiv
    rw [isRegularPoint_iff, isRegularPoint_iff, hd]
    rfl
  have hshift := dense_relativeRegularCuts (I := I) (fun x => height x - c) cutoff
    (hh.sub contMDiff_const) hc hnonneg fun x hcx hxc =>
      (hsub_reg height x (hh.mdifferentiable (by simp) x)).mpr
        (hgood x hcx (sub_eq_zero.mp hxc))
  refine hshift.mono fun a ha => ?_
  refine isRegularValue_iff.mpr fun x hxa => ?_
  have hxa0 : height x - c + cutoff x * a = 0 := by linarith
  have hreg := ha.isRegularPoint hxa0
  have hdiff : MDifferentiableAt I 𝓘(ℝ) (fun y => height y + cutoff y * a) x :=
    (hh.add (hc.mul contMDiff_const)).mdifferentiable (by simp) x
  have hfun : (fun y => height y - c + cutoff y * a) =
      (fun y => (height y + cutoff y * a) - c) := funext fun y => by ring
  rw [hfun] at hreg
  exact (hsub_reg _ x hdiff).mp hreg

/-- Packaged relative smooth approximation certificate retaining the smooth
approximant, its weak Whitney neighbourhood membership, and the open protected
collar where the germ is fixed identically. -/
structure RelativeSmoothingResult {E F H M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    [TopologicalSpace M] [ChartedSpace H M] {N : ℕ∞}
    (f : C^N⟮I, M; 𝓘(ℝ, F), F⟯) (P : Set M) (W : Set C^N⟮I, M; 𝓘(ℝ, F), F⟯) where
  /-- The globally `C^∞` approximant inside `C^N`. -/
  approx : C^N⟮I, M; 𝓘(ℝ, F), F⟯
  /-- Global smoothness of the approximant. -/
  smooth : ContMDiff I 𝓘(ℝ, F) ∞ approx
  /-- Membership in the prescribed weak Whitney neighbourhood. -/
  mem_nhds : approx ∈ W
  /-- Open neighbourhood of the protected compact set `P`. -/
  collar : Set M
  /-- Openness of the protected collar. -/
  open_collar : IsOpen collar
  /-- Containment of the protected set `P` inside `collar`. -/
  subset_collar : P ⊆ collar
  /-- Exact agreement of `approx` with `f` throughout `collar`. -/
  eqOn_collar : EqOn approx f collar

/-- Every relative smoothing result enforces exact equality of germs along the
entire protected compact set `P`. -/
theorem RelativeSmoothingResult.eventuallyEq_nhdsSet {E F H M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] {N : ℕ∞}
    {f : C^N⟮I, M; 𝓘(ℝ, F), F⟯} {P : Set M} {W : Set C^N⟮I, M; 𝓘(ℝ, F), F⟯}
    (res : RelativeSmoothingResult I f P W) :
    (res.approx : M → F) =ᶠ[𝓝ˢ P] (f : M → F) :=
  Filter.Eventually.mono (res.open_collar.mem_nhdsSet.mpr res.subset_collar) res.eqOn_collar

/-- Simultaneous relative smooth approximation inside the intersection of two
weak Whitney neighbourhoods `W₁` and `W₂` of `f`. -/
theorem exists_relativeSmoothApproximation_inter {E F H M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M] [SigmaCompactSpace M] {N : ℕ∞}
    (f : C^N⟮I, M; 𝓘(ℝ, F), F⟯) {P O : Set M}
    (hP : IsCompact P) (hO : IsOpen O) (hPO : P ⊆ O)
    (hfO : ContMDiffOn I 𝓘(ℝ, F) ∞ f O)
    {W₁ W₂ : Set C^N⟮I, M; 𝓘(ℝ, F), F⟯} (hW₁ : W₁ ∈ 𝓝 f) (hW₂ : W₂ ∈ 𝓝 f) :
    Nonempty (RelativeSmoothingResult I f P (W₁ ∩ W₂)) := by
  obtain ⟨g, hg, hgW, V, hV, hPV, hEq⟩ :=
    exists_relativeSmoothApproximation f hP hO hPO hfO (Filter.inter_mem hW₁ hW₂)
  exact ⟨⟨g, hg, hgW, V, hV, hPV, hEq⟩⟩

/-- Relative smooth approximation over a finite intersection of weak Whitney
neighbourhoods and shrinking to any compact subset `P' ⊆ P`. -/
theorem exists_relativeSmoothApproximation_biInter {E F H M ι : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M] [SigmaCompactSpace M] {N : ℕ∞}
    (f : C^N⟮I, M; 𝓘(ℝ, F), F⟯) {P P' O : Set M}
    (hP : IsCompact P) (hP'P : P' ⊆ P) (hO : IsOpen O) (hPO : P ⊆ O)
    (hfO : ContMDiffOn I 𝓘(ℝ, F) ∞ f O)
    (s : Finset ι) (W : ι → Set C^N⟮I, M; 𝓘(ℝ, F), F⟯)
    (hW : ∀ i ∈ s, W i ∈ 𝓝 f) :
    Nonempty (RelativeSmoothingResult I f P' (⋂ i ∈ s, W i)) := by
  obtain ⟨g, hg, hgW, V, hV, hPV, hEq⟩ :=
    exists_relativeSmoothApproximation f hP hO hPO hfO
      ((Filter.biInter_finset_mem s).mpr hW)
  exact ⟨⟨g, hg, hgW, V, hV, hP'P.trans hPV, hEq⟩⟩

/-- Pillar 4 package unifying smooth relative-graph cut families, compact
parameter cut stability, relative regular cut existence, and relative smoothing. -/
structure SmoothRelativeCutSmoothingSystem {E H M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M] [SigmaCompactSpace M] where
  /-- Embedded/immersed sheet map into Euclidean 4-space. -/
  sheet : M → E4
  /-- Smoothness of the sheet map. -/
  smooth_sheet : ContMDiff I 𝓘(ℝ, E4) ∞ sheet
  /-- Smooth ambient base cut height function. -/
  baseHeight : E4 → ℝ
  /-- Smoothness of `baseHeight`. -/
  smooth_base : ContDiff ℝ ∞ baseHeight
  /-- Nonnegative smooth ambient cutoff supported away from protected collars. -/
  bump : E4 → ℝ
  /-- Smoothness of `bump`. -/
  smooth_bump : ContDiff ℝ ∞ bump
  /-- Nonnegativity of `bump` along the sheet. -/
  bump_nonneg : ∀ x : M, 0 ≤ bump (sheet x)
  /-- Regularity of the base zero cut along the protected zero set of `bump`. -/
  regular_protected : ∀ x, bump (sheet x) = 0 → baseHeight (sheet x) = 0 →
    IsRegularPoint I 𝓘(ℝ) (baseHeight ∘ sheet) x
  /-- Smooth ambient framing family parametrized by the deformation scalar. -/
  framing : ℝ × E4 → E2
  /-- Smoothness of the framing family. -/
  smooth_framing : ContDiff ℝ ∞ framing

/-- Every `SmoothRelativeCutSmoothingSystem` simultaneously certifies:
(1) existence of an arbitrarily small regular ball-avoiding `relativeGraphHeight`
cut fixed on `{y | bump y = 0}`, (2) openness of smooth regular avoiding cuts
in `(parameter, level)` space, and (3) germ-preserving relative smooth
approximation of any `C^N` perturbation on `M` smooth near a protected compact set. -/
theorem SmoothRelativeCutSmoothingSystem.unify_cuts_and_smoothing {E F H M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M] [SigmaCompactSpace M] [LindelofSpace M]
    (sys : SmoothRelativeCutSmoothingSystem I (M := M))
    {K B : Set E4} (hK : IsCompact K) (hB : IsCompact B)
    (haway : ∀ y ∈ B, sys.baseHeight y ≠ 0) {r : ℝ} (hr : 0 < r)
    {N : ℕ∞} (g : C^N⟮I, M; 𝓘(ℝ, F), F⟯) {P O : Set M}
    (hP : IsCompact P) (hO : IsOpen O) (hPO : P ⊆ O)
    (hgO : ContMDiffOn I 𝓘(ℝ, F) ∞ g O)
    {W : Set C^N⟮I, M; 𝓘(ℝ, F), F⟯} (hW : W ∈ 𝓝 g) :
    (∃ s : ℝ, ‖s‖ < r ∧
      IsRegularValue I 𝓘(ℝ)
        (fun x => relativeGraphHeight sys.baseHeight sys.bump (s, sys.sheet x)) 0 ∧
      AvoidsCutOn (relativeGraphHeight sys.baseHeight sys.bump) B s 0 ∧
      EqOn (fun y => relativeGraphHeight sys.baseHeight sys.bump (s, y))
        sys.baseHeight {y | sys.bump y = 0}) ∧
    IsOpen {z : ℝ × ℝ |
      (∀ x ∈ K, relativeGraphHeight sys.baseHeight sys.bump (z.1, x) = z.2 →
        Function.Surjective (fderiv ℝ
          (fun y => (sys.framing (z.1, y),
            relativeGraphHeight sys.baseHeight sys.bump (z.1, y))) x)) ∧
      AvoidsCutOn (relativeGraphHeight sys.baseHeight sys.bump) B z.1 z.2} ∧
    Nonempty (RelativeSmoothingResult I g P W) := by
  refine ⟨exists_relativeGraphHeight_regular_avoiding (I := I) sys.sheet
      sys.baseHeight sys.bump sys.smooth_sheet sys.smooth_base sys.smooth_bump
      sys.bump_nonneg sys.regular_protected hB haway hr,
    isOpen_smoothRegularCuts_avoids_relativeGraph sys.framing sys.baseHeight sys.bump
      sys.smooth_framing sys.smooth_base sys.smooth_bump hK hB, ?_⟩
  obtain ⟨g', hg', hg'W, V, hV, hPV, hEq⟩ :=
    exists_relativeSmoothApproximation g hP hO hPO hgO hW
  exact ⟨⟨g', hg', hg'W, V, hV, hPV, hEq⟩⟩

end ParametricSmoothCutsAndSmoothing

/-! ### Section 5: Lifted Cylinder Ends, Marked Boundary Mates & Marked Pasting -/

section LiftedEndsMatesAndMarkedPasting

/-- The time-slice inclusion `OrderedCutCylinder.endSlice` is injective for every
height parameter `t ∈ unitInterval`. -/
theorem endSlice_injective {M : Type} [TopologicalSpace M] (t : unitInterval) :
    Function.Injective (OrderedCutCylinder.endSlice (M := M) t) := fun _ _ h =>
  congrArg Prod.fst h

/-- Simultaneous lower and upper lifted end readings of a ball-free intervening
cylinder between two transverse cuts, together with bank decomposition and
equality of the restricted input balls on both sides. -/
theorem lift_reads_at_both_ends {M : Type} [TopologicalSpace M]
    {X : ClosedSmooth4} {H : FramedLink → Type} {o : X.Orientation}
    {c : SurfaceData X} (F : Filling H X o c) {T : ThomModel}
    (L : FramedLift T (F.surface.pullback (Subtype.val : F.Exterior → X)))
    (embed : C(M × ℝ, X)) (lower upper : M → ℝ)
    (hl : Continuous lower) (hu : Continuous upper)
    (clear : ∀ p : M × unitInterval,
      embed (OrderedCutCylinder.place lower upper (p.1, p.2)) ∈ F.Exterior)
    {cut₀ cut₁ : Cut X} (hcut₀ : F.TransverseAt cut₀) (hcut₁ : F.TransverseAt cut₁)
    (param₀ : C(M, cut₀.Face)) (param₁ : C(M, cut₁.Face))
    (hp₀ : ∀ x, embed (x, lower x) = (param₀ x : X))
    (hp₁ : ∀ x, embed (x, upper x) = (param₁ x : X))
    (hn : cut₀.bank .neg ⊆ cut₁.bank .neg)
    (hp : cut₁.bank .pos ⊆ cut₀.bank .pos)
    (hballs : ∀ i, F.chart i 0 ∉ OrderedCutCylinder.between cut₀ cut₁) :
    Cut.Seam.ProductCollar.Reads (OrderedCutCylinder.endSlice 0)
      (OrderedCutCylinder.lift F L embed lower upper hl hu clear)
      ((CutTangle.ofFilling hcut₀ L).lift.pullback param₀) ∧
    Cut.Seam.ProductCollar.Reads (OrderedCutCylinder.endSlice 1)
      (OrderedCutCylinder.lift F L embed lower upper hl hu clear)
      ((CutTangle.ofFilling hcut₁ L).lift.pullback param₁) ∧
    (cut₀.bank .neg ∪ OrderedCutCylinder.between cut₀ cut₁ = cut₁.bank .neg ∧
      OrderedCutCylinder.between cut₀ cut₁ ∪ cut₁.bank .pos = cut₀.bank .pos) ∧
    ∀ side : Cut.Side,
      (F.restrictBank hcut₀ side).balls = (F.restrictBank hcut₁ side).balls := by
  have h0 : ∀ x, embed (OrderedCutCylinder.place lower upper (x, (0 : unitInterval))) =
      (param₀ x : X) := fun x => by
    simpa only [Set.Icc.coe_zero, OrderedCutCylinder.place_zero] using hp₀ x
  have h1 : ∀ x, embed (OrderedCutCylinder.place lower upper (x, (1 : unitInterval))) =
      (param₁ x : X) := fun x => by
    simpa only [Set.Icc.coe_one, OrderedCutCylinder.place_one] using hp₁ x
  have hbd := OrderedCutCylinder.bank_decomposition hn hp
  exact ⟨OrderedCutCylinder.lift_reads_at_end F L embed lower upper hl hu clear hcut₀ param₀ 0 h0,
    OrderedCutCylinder.lift_reads_at_end F L embed lower upper hl hu clear hcut₁ param₁ 1 h1,
    ⟨hbd.1, hbd.2.1⟩,
    fun side => OrderedCutCylinder.restrictBank_balls_eq F hcut₀ hcut₁ hn hp hballs side⟩

/-- Non-product obstruction from a single witness point belonging to the upper
end carrier but missing the lower end carrier. -/
theorem no_product_of_upper_only_point {M W : Type} (S : SurfaceData W)
    (embed : M × ℝ → W) (lower upper : M → ℝ) (x : M)
    (hlo : embed (x, lower x) ∉ S.carrier)
    (hhi : embed (x, upper x) ∈ S.carrier)
    (A : SurfaceData M) :
    OrderedCutCylinder.surface S embed lower upper ≠ A.pullback Prod.fst := by
  apply OrderedCutCylinder.no_product_of_different_ends
  intro heq
  have hx : x ∈ (S.pullback (fun y => embed (y, upper y))).carrier := hhi
  rw [← heq] at hx
  exact hlo hx

/-- Non-product obstruction from a single witness point belonging to the lower
end carrier but missing the upper end carrier. -/
theorem no_product_of_lower_only_point {M W : Type} (S : SurfaceData W)
    (embed : M × ℝ → W) (lower upper : M → ℝ) (x : M)
    (hlo : embed (x, lower x) ∈ S.carrier)
    (hhi : embed (x, upper x) ∉ S.carrier)
    (A : SurfaceData M) :
    OrderedCutCylinder.surface S embed lower upper ≠ A.pullback Prod.fst := by
  apply OrderedCutCylinder.no_product_of_different_ends
  intro heq
  have hx : x ∈ (S.pullback (fun y => embed (y, lower y))).carrier := hlo
  rw [heq] at hx
  exact hhi hx

/-- Generalizing `roundingSphere_strip_ne_product`: any strip of `roundingSphere`
between a height strictly below `-1` (missing the unit sphere) and the equatorial
height `0` (meeting `(1, 0, 0)`) cannot be read as a stationary product. -/
theorem roundingSphere_strip_ne_product_of_below {h : ℝ} (hh : h < -1)
    (A : SurfaceData (ℝ × ℝ × ℝ)) :
    OrderedCutCylinder.surface OrderedCutCylinder.roundingSphere id
      (fun _ => h) (fun _ => 0) ≠ A.pullback Prod.fst := by
  apply no_product_of_upper_only_point OrderedCutCylinder.roundingSphere id
    (fun _ => h) (fun _ => 0) ((1 : ℝ), (0 : ℝ), (0 : ℝ))
  · intro hmem
    have hsq : (1 : ℝ) ^ 2 + (0 : ℝ) ^ 2 + h ^ 2 = 1 := hmem.2
    nlinarith
  · simp [OrderedCutCylinder.roundingSphere]

/-- Any strip of `roundingSphere` from the equator `0` to a height strictly
above `1` (above the north pole) cannot be read as a stationary product. -/
theorem roundingSphere_strip_ne_product_of_above {h : ℝ} (hh : 1 < h)
    (A : SurfaceData (ℝ × ℝ × ℝ)) :
    OrderedCutCylinder.surface OrderedCutCylinder.roundingSphere id
      (fun _ => 0) (fun _ => h) ≠ A.pullback Prod.fst := by
  apply no_product_of_lower_only_point OrderedCutCylinder.roundingSphere id
    (fun _ => 0) (fun _ => h) ((1 : ℝ), (0 : ℝ), (0 : ℝ))
  · simp [OrderedCutCylinder.roundingSphere]
  · intro hmem
    have hsq : (1 : ℝ) ^ 2 + (0 : ℝ) ^ 2 + h ^ 2 = 1 := hmem.2
    nlinarith

/-- Reversing a non-product cylinder between unequal ends preserves the
non-product obstruction. -/
theorem no_product_reverse_of_different_ends {M W : Type} (S : SurfaceData W)
    (embed : M × ℝ → W) (lower upper : M → ℝ)
    (hne : (S.pullback (fun x => embed (x, lower x))).carrier ≠
      (S.pullback (fun x => embed (x, upper x))).carrier)
    (A : SurfaceData M) :
    OrderedCutCylinder.surface S embed upper lower ≠ A.pullback Prod.fst :=
  OrderedCutCylinder.no_product_of_different_ends S embed upper lower hne.symm A

/-- Every point of the `roundingSphere` carrier has height in `[-1, 1]` and
vanishing third spatial coordinate. -/
theorem roundingSphere_height_mem_Icc {p : (ℝ × ℝ × ℝ) × ℝ}
    (hp : p ∈ OrderedCutCylinder.roundingSphere.carrier) :
    p.1.2.2 = 0 ∧ p.2 ∈ Icc (-1 : ℝ) 1 := by
  refine ⟨hp.1, ?_, ?_⟩ <;> nlinarith [hp.2, sq_nonneg p.1.1, sq_nonneg p.1.2.1]

/-- For every height strictly outside `[-1, 1]`, the constant-height slice of
`roundingSphere` has empty carrier. -/
theorem roundingSphere_slice_empty_of_abs_gt_one {h : ℝ} (hh : 1 < |h|) :
    (OrderedCutCylinder.roundingSphere.pullback (fun x => (x, h))).carrier = ∅ := by
  ext x
  simp only [SurfaceData.pullback, mem_preimage, mem_empty_iff_false, iff_false]
  intro hx
  have hmem := (roundingSphere_height_mem_Icc hx).2
  have habs : |h| ≤ 1 := abs_le.mpr hmem
  linarith

/-- Reversing the height bounds of an `OrderedCutCylinder.surface` swaps its
lower and upper endpoint pullbacks. -/
theorem orderedCutCylinder_surface_ends_swap {M W : Type} (S : SurfaceData W)
    (embed : M × ℝ → W) (lower upper : M → ℝ) :
    (OrderedCutCylinder.surface S embed upper lower).pullback (fun x => (x, 0)) =
      (OrderedCutCylinder.surface S embed lower upper).pullback (fun x => (x, 1)) ∧
    (OrderedCutCylinder.surface S embed upper lower).pullback (fun x => (x, 1)) =
      (OrderedCutCylinder.surface S embed lower upper).pullback (fun x => (x, 0)) := by
  have h1 := OrderedCutCylinder.surface_ends S embed lower upper
  have h2 := OrderedCutCylinder.surface_ends S embed upper lower
  exact ⟨h2.1.trans h1.2.symm, h2.2.trans h1.1.symm⟩

/-- Pairing with the left identity arrow in `MarkedBoundaryMate.SeamObject`
inverts `MarkedBoundaryMate.contract`. -/
theorem markedBoundaryMate_pair_id_left {k : Type} [CommRing k] {C : DGCat k}
    {u v : MarkedBoundaryMate.SeamObject C} (m : u ⟶ v) :
    MarkedBoundaryMate.pair (𝟙 u) m =
      (MarkedBoundaryMate.contract C u.obj v.obj).symm m := by
  apply (MarkedBoundaryMate.contract C u.obj v.obj).injective
  rw [MarkedBoundaryMate.contract_pair, Category.id_comp, LinearEquiv.apply_symm_apply]

/-- Pairing with the right identity arrow in `MarkedBoundaryMate.SeamObject`
also inverts `MarkedBoundaryMate.contract`. -/
theorem markedBoundaryMate_pair_id_right {k : Type} [CommRing k] {C : DGCat k}
    {u v : MarkedBoundaryMate.SeamObject C} (x : u ⟶ v) :
    MarkedBoundaryMate.pair x (𝟙 v) =
      (MarkedBoundaryMate.contract C u.obj v.obj).symm x := by
  apply (MarkedBoundaryMate.contract C u.obj v.obj).injective
  rw [MarkedBoundaryMate.contract_pair, Category.comp_id, LinearEquiv.apply_symm_apply]

/-- Associativity of `MarkedBoundaryMate.pair`: moving a middle morphism across
the cut produces the exact same bar-tensor cohomology class. -/
theorem markedBoundaryMate_pair_assoc {k : Type} [CommRing k] {C : DGCat k}
    {u w₁ w₂ v : MarkedBoundaryMate.SeamObject C}
    (x : u ⟶ w₁) (y : w₁ ⟶ w₂) (m : w₂ ⟶ v) :
    MarkedBoundaryMate.pair (x ≫ y) m = MarkedBoundaryMate.pair x (y ≫ m) := by
  apply (MarkedBoundaryMate.contract C u.obj v.obj).injective
  simp only [MarkedBoundaryMate.contract_pair, Category.assoc]

/-- The identity adjunction induces the identity equivalence under
`MarkedBoundaryMate.transfer`. -/
theorem markedBoundaryMate_transfer_id {k : Type} [CommRing k] {C : DGCat k}
    (u v : MarkedBoundaryMate.SeamObject C) :
    MarkedBoundaryMate.transfer (Adjunction.id (C := MarkedBoundaryMate.SeamObject C)) u v =
      Equiv.refl _ := by
  ext x
  simp only [MarkedBoundaryMate.transfer, Equiv.trans_apply, Equiv.refl_apply]
  have hid : ∀ f : u ⟶ v, (Adjunction.id.homEquiv u v) f = f := fun f => by
    rw [Adjunction.homEquiv_unit]
    exact Category.id_comp f
  rw [hid]
  exact (MarkedBoundaryMate.contract C u.obj v.obj).symm_apply_apply x

/-- Inverse of composite transfer: reversing `transfer (adj.comp adj')` equals
the reversed composite of the two inverse transfers. -/
theorem markedBoundaryMate_transfer_symm_comp {k : Type} [CommRing k]
    {C D E : DGCat k}
    {F : MarkedBoundaryMate.SeamObject C ⥤ MarkedBoundaryMate.SeamObject D}
    {G : MarkedBoundaryMate.SeamObject D ⥤ MarkedBoundaryMate.SeamObject C}
    {F' : MarkedBoundaryMate.SeamObject D ⥤ MarkedBoundaryMate.SeamObject E}
    {G' : MarkedBoundaryMate.SeamObject E ⥤ MarkedBoundaryMate.SeamObject D}
    (adj : F ⊣ G) (adj' : F' ⊣ G')
    (u : MarkedBoundaryMate.SeamObject C) (v : MarkedBoundaryMate.SeamObject E) :
    (MarkedBoundaryMate.transfer (adj.comp adj') u v).symm =
      (MarkedBoundaryMate.transfer adj u (G'.obj v)).symm.trans
        (MarkedBoundaryMate.transfer adj' (F.obj u) v).symm := by
  rw [MarkedBoundaryMate.transfer_comp adj adj' u v]
  rfl

/-- Applying `MarkedBoundaryMate.contract` to a length-zero pair followed by
inverting recovers the exact same bar-tensor class. -/
theorem markedBoundaryMate_contract_symm_comp {k : Type} [CommRing k] {C : DGCat k}
    {u w v : MarkedBoundaryMate.SeamObject C} (x : u ⟶ w) (m : w ⟶ v) :
    (MarkedBoundaryMate.contract C u.obj v.obj).symm (x ≫ m) =
      MarkedBoundaryMate.pair x m := by
  rw [← MarkedBoundaryMate.contract_pair x m, LinearEquiv.symm_apply_apply]

/-- Applying `MarkedBoundaryMate.transfer` to a bare pair `(h, m)` (with trivial
lower factor `x = 𝟙 u`) moves `h` across the adjunction and reflects `m` by `G`. -/
theorem markedBoundaryMate_transfer_pair_left_id {k : Type} [CommRing k]
    {C D : DGCat k}
    {F : MarkedBoundaryMate.SeamObject C ⥤ MarkedBoundaryMate.SeamObject D}
    {G : MarkedBoundaryMate.SeamObject D ⥤ MarkedBoundaryMate.SeamObject C}
    (adj : F ⊣ G) {u : MarkedBoundaryMate.SeamObject C}
    {z v : MarkedBoundaryMate.SeamObject D} (h : F.obj u ⟶ z) (m : z ⟶ v) :
    MarkedBoundaryMate.transfer adj u v (MarkedBoundaryMate.pair h m) =
      MarkedBoundaryMate.pair (𝟙 u) (adj.homEquiv u z h ≫ G.map m) := by
  have h1 : F.map (𝟙 u) ≫ h = h := by rw [F.map_id, Category.id_comp]
  simpa only [h1] using MarkedBoundaryMate.transfer_pair adj (𝟙 u) h m

/-- Applying `MarkedBoundaryMate.transfer` to a pair `(F.map x ≫ h, 𝟙 z)` (with
trivial upper mark) sends `h` directly to its right adjoint mate. -/
theorem markedBoundaryMate_transfer_pair_right_id {k : Type} [CommRing k]
    {C D : DGCat k}
    {F : MarkedBoundaryMate.SeamObject C ⥤ MarkedBoundaryMate.SeamObject D}
    {G : MarkedBoundaryMate.SeamObject D ⥤ MarkedBoundaryMate.SeamObject C}
    (adj : F ⊣ G) {u w : MarkedBoundaryMate.SeamObject C}
    {z : MarkedBoundaryMate.SeamObject D} (x : u ⟶ w) (h : F.obj w ⟶ z) :
    MarkedBoundaryMate.transfer adj u z (MarkedBoundaryMate.pair (F.map x ≫ h) (𝟙 z)) =
      MarkedBoundaryMate.pair x (adj.homEquiv w z h) := by
  simpa only [G.map_id, Category.comp_id] using
    MarkedBoundaryMate.transfer_pair adj x h (𝟙 z)

/-- Inverse formula for `MarkedBoundaryMate.transfer`: transferring backwards
from `C` to `D` takes a right-adjoint mate back to the original strip class. -/
theorem markedBoundaryMate_transfer_symm_pair {k : Type} [CommRing k]
    {C D : DGCat k}
    {F : MarkedBoundaryMate.SeamObject C ⥤ MarkedBoundaryMate.SeamObject D}
    {G : MarkedBoundaryMate.SeamObject D ⥤ MarkedBoundaryMate.SeamObject C}
    (adj : F ⊣ G) {u w : MarkedBoundaryMate.SeamObject C}
    {z v : MarkedBoundaryMate.SeamObject D}
    (x : u ⟶ w) (k' : w ⟶ G.obj z) (m : z ⟶ v) :
    (MarkedBoundaryMate.transfer adj u v).symm (MarkedBoundaryMate.pair x (k' ≫ G.map m)) =
      MarkedBoundaryMate.pair (F.map x ≫ (adj.homEquiv w z).symm k') m := by
  apply (MarkedBoundaryMate.transfer adj u v).injective
  rw [Equiv.apply_symm_apply, MarkedBoundaryMate.transfer_pair, Equiv.apply_symm_apply]

/-- Iterating `MarkedBoundaryMate.transfer_pair` across two composed adjunctions
matches `MarkedBoundaryMate.transfer_comp` explicitly on every length-zero class. -/
theorem markedBoundaryMate_transfer_comp_pair {k : Type} [CommRing k]
    {C D E : DGCat k}
    {F : MarkedBoundaryMate.SeamObject C ⥤ MarkedBoundaryMate.SeamObject D}
    {G : MarkedBoundaryMate.SeamObject D ⥤ MarkedBoundaryMate.SeamObject C}
    {F' : MarkedBoundaryMate.SeamObject D ⥤ MarkedBoundaryMate.SeamObject E}
    {G' : MarkedBoundaryMate.SeamObject E ⥤ MarkedBoundaryMate.SeamObject D}
    (adj : F ⊣ G) (adj' : F' ⊣ G')
    {u w : MarkedBoundaryMate.SeamObject C} {z v : MarkedBoundaryMate.SeamObject E}
    (x : u ⟶ w) (h : F'.obj (F.obj w) ⟶ z) (m : z ⟶ v) :
    MarkedBoundaryMate.transfer adj u (G'.obj v)
      (MarkedBoundaryMate.transfer adj' (F.obj u) v
        (MarkedBoundaryMate.pair (F'.map (F.map x) ≫ h) m)) =
      MarkedBoundaryMate.pair x ((adj.comp adj').homEquiv w z h ≫ G.map (G'.map m)) := by
  have hcomp := congrArg (fun e => e (MarkedBoundaryMate.pair (F'.map (F.map x) ≫ h) m))
    (MarkedBoundaryMate.transfer_comp adj adj' u v)
  rw [Equiv.trans_apply] at hcomp
  rw [← hcomp]
  exact MarkedBoundaryMate.transfer_pair (adj.comp adj') x h m

/-- Triple composition coherence for `MarkedBoundaryMate.transfer`: three
successive boundary strips compose associatively on every bar-tensor class. -/
theorem markedBoundaryMate_transfer_triple_comp {k : Type} [CommRing k]
    {C D E K : DGCat k}
    {F₁ : MarkedBoundaryMate.SeamObject C ⥤ MarkedBoundaryMate.SeamObject D}
    {G₁ : MarkedBoundaryMate.SeamObject D ⥤ MarkedBoundaryMate.SeamObject C}
    {F₂ : MarkedBoundaryMate.SeamObject D ⥤ MarkedBoundaryMate.SeamObject E}
    {G₂ : MarkedBoundaryMate.SeamObject E ⥤ MarkedBoundaryMate.SeamObject D}
    {F₃ : MarkedBoundaryMate.SeamObject E ⥤ MarkedBoundaryMate.SeamObject K}
    {G₃ : MarkedBoundaryMate.SeamObject K ⥤ MarkedBoundaryMate.SeamObject E}
    (adj₁ : F₁ ⊣ G₁) (adj₂ : F₂ ⊣ G₂) (adj₃ : F₃ ⊣ G₃)
    (u : MarkedBoundaryMate.SeamObject C) (v : MarkedBoundaryMate.SeamObject K) :
    MarkedBoundaryMate.transfer ((adj₁.comp adj₂).comp adj₃) u v =
      (MarkedBoundaryMate.transfer adj₃ (F₂.obj (F₁.obj u)) v).trans
        ((MarkedBoundaryMate.transfer adj₂ (F₁.obj u) (G₃.obj v)).trans
          (MarkedBoundaryMate.transfer adj₁ u (G₂.obj (G₃.obj v)))) := by
  rw [MarkedBoundaryMate.transfer_comp (adj₁.comp adj₂) adj₃ u v,
    MarkedBoundaryMate.transfer_comp adj₁ adj₂ u (G₃.obj v)]
  rfl

/-- Cross-atlas isotopy invariance: two independent `BallMovieAtlas` atlases on
a common global syntax assign the exact same move-invariant evaluation to any
pair of isotopic fillings. -/
theorem ballMovieAtlas_eval_eq_of_isotopic_across_atlases
    {X : ClosedSmooth4} {H : FramedLink → Type} {o : X.Orientation}
    {c : SurfaceData X} {S : Syntax (Filling H X o c)}
    {ι : Type*} {B : ι → BallReadingContext S} (atlas : BallMovieAtlas B)
    {ι' : Type*} {B' : ι' → BallReadingContext S} (atlas' : BallMovieAtlas B')
    {F G : Filling H X o c} (hFG : F.Isotopic G)
    {Y : Type*} (eval : S.Presentation → Y)
    (hstep : ∀ m n, S.step m n → eval m = eval n) :
    eval (Classical.choose (atlas.presents F)) =
      eval (Classical.choose (atlas'.presents G)) :=
  S.eval_eq_of_moves eval hstep
    (atlas.complete _ _ F G (Classical.choose_spec (atlas.presents F))
      (Classical.choose_spec (atlas'.presents G)) hFG)

/-- Stationary germ agreement of fillings (with matching tags and ball-chart
germs) implies equal move-invariant evaluations across independent atlases. -/
theorem ballMovieAtlas_eval_eq_of_sameGerm_across_atlases
    {X : ClosedSmooth4} {H : FramedLink → Type} {o : X.Orientation}
    {c : SurfaceData X} {S : Syntax (Filling H X o c)}
    {ι : Type*} {B : ι → BallReadingContext S} (atlas : BallMovieAtlas B)
    {ι' : Type*} {B' : ι' → BallReadingContext S} (atlas' : BallMovieAtlas B')
    {F G : Filling H X o c} (e : Fin F.n ≃ Fin G.n)
    (htag : ∀ i, G.tag (e i) = F.tag i)
    (hchart : ∀ i, G.chart (e i) =ᶠ[𝓝ˢ (Metric.closedBall (0 : E4) 1)] F.chart i)
    (hS : F.surface.SameGerm G.surface)
    {Y : Type*} (eval : S.Presentation → Y)
    (hstep : ∀ m n, S.step m n → eval m = eval n) :
    eval (Classical.choose (atlas.presents F)) =
      eval (Classical.choose (atlas'.presents G)) :=
  ballMovieAtlas_eval_eq_of_isotopic_across_atlases atlas atlas'
    (Filling.isotopic_of_sameGerm F G e htag hchart hS) eval hstep

/-- Comparing two supplied relative readings in independent contexts `left` and
`right` yields equal move-invariant evaluations on isotopic endpoints. -/
theorem ballMovieAtlas_eval_supplied_readings {X : ClosedSmooth4}
    {H : FramedLink → Type} {o : X.Orientation} {c : SurfaceData X}
    {S : Syntax (Filling H X o c)} {ι : Type*} {B : ι → BallReadingContext S}
    (atlas : BallMovieAtlas B) {F G : Filling H X o c} (hFG : F.Isotopic G)
    {left right : BallReadingContext S}
    {hF : left.admissible F} {hG : right.admissible G}
    {p : left.syntaxIn.Presentation} {q : right.syntaxIn.Presentation}
    (hp : left.syntaxIn.represents p ⟨F, hF⟩)
    (hq : right.syntaxIn.represents q ⟨G, hG⟩)
    {Y : Type*} (eval : S.Presentation → Y)
    (hstep : ∀ m n, S.step m n → eval m = eval n) :
    eval p.val = eval q.val :=
  S.eval_eq_of_moves eval hstep (atlas.compare_supplied_readings hFG hp hq)

/-- Strengthening `exists_marked_ambient_collarTransition` with `GermTransport`
and `Geometric`: the collar-transition diffeotopy simultaneously transports the
full framed germ (`SameGerm`), factors into finitely many `BallSupportedChange`
steps, and preserves every move-invariant presentation evaluator. -/
theorem exists_marked_ambient_collarTransition_with_germ_and_generation
    {X : ClosedSmooth4} {H : FramedLink → Type} {o : X.Orientation}
    {c : SurfaceData X} {S : Syntax (Filling H X o c)}
    {ι : Type*} {B : ι → BallReadingContext S} (atlas : BallMovieAtlas B)
    {Y : Type*} (eval : S.Presentation → Y)
    (hstep : ∀ m n, S.step m n → eval m = eval n)
    {E N M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace N] {I : ModelWithCorners ℝ E N}
    [TopologicalSpace M] [ChartedSpace N M] [CompactSpace M]
    (F : Filling H X o c)
    (C₀ C₁ : PartialDiffeomorph (ModelWithCorners.prod I 𝓘(ℝ, ℝ)) (𝓡 4) (M × ℝ) X ∞)
    (h₀ : ∀ b, (b, 0) ∈ C₀.source) (h₁ : ∀ b, (b, 0) ∈ C₁.source)
    (hbase : ∀ b, C₀ (b, 0) = C₁ (b, 0))
    (height : X → ℝ) (hh₀ : ∀ p ∈ C₀.source, height (C₀ p) = p.2)
    (hh₁ : ∀ p ∈ C₁.source, height (C₁ p) = p.2)
    {R : Set X} (hR : IsOpen R) (hcut : ∀ b, C₀ (b, 0) ∈ R) :
    ∃ Φ : Diffeotopy (𝓡 4) ∞ X,
      (∀ t x, x ∉ R → Φ (t, x) = x) ∧
      (∀ x, height (Φ.final x) = height x) ∧
      (move F Φ).surface.SameGerm (F.surface.map Φ.final.toEquiv) ∧
      Relation.EqvGen BallSupportedChange F (move F Φ) ∧
      ∀ m n, S.represents m F → S.represents n (move F Φ) →
        Relation.EqvGen S.step m n ∧ eval m = eval n := by
  obtain ⟨Φ, hfix, hheight, -, -, hmark⟩ :=
    exists_marked_ambient_collarTransition atlas eval hstep F C₀ C₁
      h₀ h₁ hbase height hh₀ hh₁ hR hcut
  exact ⟨Φ, hfix, hheight, SurfaceData.SameGerm.refl _,
    isotopic_local_generation F (move F Φ) (isotopic_move F Φ), hmark⟩

/-- Strengthening `exists_marked_global_graphPasting` with cross-atlas
invariance and `Geometric.isotopic_local_generation`: a global graphical bend
preserves the exact surface germ, generates a finite ball-supported change
chain, and yields equal evaluations across any two independent atlases. -/
theorem exists_marked_global_graphPasting_cross_atlas
    {X : ClosedSmooth4} {H : FramedLink → Type} {o : X.Orientation}
    {c : SurfaceData X} {S : Syntax (Filling H X o c)}
    {ι ι' : Type*} {B : ι → BallReadingContext S} {B' : ι' → BallReadingContext S}
    (atlas : BallMovieAtlas B) (atlas' : BallMovieAtlas B')
    {Y : Type*} (eval : S.Presentation → Y)
    (hstep : ∀ m n, S.step m n → eval m = eval n)
    {E N ι₀ : Type*} {M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace N] {I : ModelWithCorners ℝ E N}
    [TopologicalSpace M] [ChartedSpace N M] [T2Space M] [IsManifold I ∞ M]
    [I.Boundaryless]
    (F : Filling H X o c) (U : TopologicalSpace.Opens (M × ℝ)) (χ : U → X)
    (hχ : IsLocalDiffeomorph (I.prod 𝓘(ℝ, ℝ)) (𝓡 4) ∞ χ)
    (hopen : Topology.IsOpenEmbedding χ)
    (profile : SurfaceData M)
    (hchart : ∀ z : U, (χ z ∈ F.surface.carrier ↔ z.val.1 ∈ profile.carrier) ∧
      F.surface.f (χ z) = profile.f z.val.1)
    (hballs : ∀ i, Disjoint (F.chart i '' closedBall (0 : E4) 1) (range χ))
    (f g : M → ℝ) (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (hg : ContMDiff I 𝓘(ℝ, ℝ) ∞ g)
    {K : Set M} (hK : IsCompact K) (heq : EqOn f g Kᶜ)
    (V : ι₀ → Set M) (hV : ∀ i, IsOpen (V i)) (hcover : ∀ x ∈ K, ∃ i, x ∈ V i)
    (htrack : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ K, (x, f x + t * (g x - f x)) ∈ U) :
    ∃ Φ : Diffeotopy (𝓡 4) ∞ X,
      (∀ t y, y ∉ range χ → Φ (t, y) = y) ∧
      GraphBankTransport χ f g Φ ∧
      (move F Φ).surface.SameGerm F.surface ∧
      Relation.EqvGen BallSupportedChange F (move F Φ) ∧
      eval (Classical.choose (atlas.presents F)) =
        eval (Classical.choose (atlas'.presents (move F Φ))) := by
  obtain ⟨Φ, hfix, hbanks, hsurf, -, -⟩ :=
    exists_marked_global_graphPasting atlas eval hstep F U χ hχ hopen profile hchart
      hballs f g hf hg hK heq V hV hcover htrack
  exact ⟨Φ, hfix, hbanks, hsurf ▸ SurfaceData.SameGerm.refl F.surface,
    isotopic_local_generation F (move F Φ) (isotopic_move F Φ),
    ballMovieAtlas_eval_eq_of_isotopic_across_atlases atlas atlas'
      (isotopic_move F Φ) eval hstep⟩

/-- Pillar 5 package unifying lifted cylinder ends, homological marked boundary
mates, and marked ball-movie atlases on a closed 4-manifold. -/
structure MarkedCylinderMatePastingSystem.{v, w} {X : ClosedSmooth4}
    {H : FramedLink → Type} {o : X.Orientation} {c : SurfaceData X}
    {S : Syntax.{0, v} (Filling H X o c)} {ι : Type w}
    (B : ι → BallReadingContext S) (k : Type) [CommRing k]
    (C D : DGCat k) where
  /-- Ball-movie atlas supplying presentations and completeness on fillings. -/
  atlas : BallMovieAtlas B
  /-- Left adjoint seam functor from `SeamObject C` to `SeamObject D`. -/
  leftSeam : MarkedBoundaryMate.SeamObject C ⥤ MarkedBoundaryMate.SeamObject D
  /-- Right adjoint seam functor from `SeamObject D` to `SeamObject C`. -/
  rightSeam : MarkedBoundaryMate.SeamObject D ⥤ MarkedBoundaryMate.SeamObject C
  /-- Shifted boundary adjunction relating the two seam categories. -/
  adjunction : leftSeam ⊣ rightSeam

/-- Every `MarkedCylinderMatePastingSystem` simultaneously certifies:
(1) cross-context evaluation invariance for isotopic fillings, (2) exact
bar-tensor adjunction transfer on every length-zero marked pair, and (3) the
non-product obstruction for `OrderedCutCylinder.roundingSphere`. -/
theorem MarkedCylinderMatePastingSystem.unify_mate_and_pasting
    {X : ClosedSmooth4} {H : FramedLink → Type} {o : X.Orientation}
    {c : SurfaceData X} {S : Syntax (Filling H X o c)}
    {ι : Type*} {B : ι → BallReadingContext S} {k : Type} [CommRing k]
    {C D : DGCat k} (sys : MarkedCylinderMatePastingSystem B k C D)
    {F G : Filling H X o c} (hFG : F.Isotopic G)
    {Y : Type*} (eval : S.Presentation → Y)
    (hstep : ∀ m n, S.step m n → eval m = eval n)
    {u w : MarkedBoundaryMate.SeamObject C}
    {z v : MarkedBoundaryMate.SeamObject D}
    (x : u ⟶ w) (h : sys.leftSeam.obj w ⟶ z) (m : z ⟶ v)
    (A : SurfaceData (ℝ × ℝ × ℝ)) :
    (eval (Classical.choose (sys.atlas.presents F)) =
      eval (Classical.choose (sys.atlas.presents G))) ∧
    (MarkedBoundaryMate.transfer sys.adjunction u v
      (MarkedBoundaryMate.pair (sys.leftSeam.map x ≫ h) m) =
        MarkedBoundaryMate.pair x (sys.adjunction.homEquiv w z h ≫ sys.rightSeam.map m)) ∧
    OrderedCutCylinder.surface OrderedCutCylinder.roundingSphere id
      (fun _ => -2) (fun _ => 0) ≠ A.pullback Prod.fst :=
  ⟨ballMovieAtlas_eval_eq_of_isotopic_across_atlases sys.atlas sys.atlas hFG eval hstep,
    MarkedBoundaryMate.transfer_pair sys.adjunction x h m,
    OrderedCutCylinder.roundingSphere_strip_ne_product A⟩

end LiftedEndsMatesAndMarkedPasting

/-! ### Section 6: Cross-Pillar Bridges & Grand Unification of All 17 Pure-Lib Movie Leaves -/

section CrossPillarBridgesAndGrandUnification

/-- Cross-Pillar Bridge 1 (`AdaptedMovie` + `StationaryPlacedSlabs` +
`FramedCutTemplates` + `Contracts` + `FramedDiagram`):
For any two matching stationary `ProductCuts` subdivisions `p, q` of `[a, b]`
over a framed diagram `D`, the template interpreter `MovieTrace.ofTemplates G`
produces:
1. Equal geometric traces `p.trace (G.still D) = q.trace (G.still D)`,
2. Full-germ `SameGerm` agreement between both interpreted traces and the
   product trace,
3. A collared height-preserving comparison realization between the two
   interpreted traces fixing any protected collar `C`,
4. Equal evaluated chain maps `(p.movie D).rawMap eventMap = (q.movie D).rawMap eventMap`
   certified via `cutTemplateSyntax`, and
5. Preserved component framing ledgers under arbitrary compensating curl lists. -/
theorem bridge_adapted_stationary_cut_unification
    {R : Type*} [CommRing R] {P : Gl2.Pigments R} {k Label : Type*}
    [CommRing k] [Algebra k R] [Invertible (2 : R)]
    {T : LocalTemplates P k Label} {V : Type} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {ι : Type} {B : DiagramBoundary ι}
    (G : MovieTrace.Templates T V) (D : FramedDiagram P k B) {a b : ℝ}
    (p q : FramedMovie.ProductCuts a b)
    (hp : ProductCutsMatches G D p) (hq : ProductCutsMatches G D q)
    (C : Set (SlabSpace V))
    (eventMap : ∀ {C₀ : Type} {D₀ E₀ : Gl2.Tangle.Diagram P k C₀},
      TemplateEvent T D₀ E₀ → (D₀.complex ⟶ E₀.complex))
    (curls : List (Fin D.decoration.components × CrossingSign)) :
    p.trace (G.still D) = q.trace (G.still D) ∧
    ((MovieTrace.ofTemplates G).trace a b (p.movie (T := T) D)).SameGerm
      ((MovieTrace.ofTemplates G).trace a b (q.movie (T := T) D)) ∧
    Nonempty (RelativeSlabRealization
      ((MovieTrace.ofTemplates G).trace a b (p.movie (T := T) D))
      ((MovieTrace.ofTemplates G).trace a b (q.movie (T := T) D)) C) ∧
    (p.movie (T := T) D).rawMap eventMap = (q.movie (T := T) D).rawMap eventMap ∧
    ∀ j : Fin D.decoration.components,
      (applyCurls D.ledger curls).total j = D.ledger.total j := by
  have hpp := placedSlabs_of_productCuts G D p hp
  have hqq := placedSlabs_of_productCuts G D q hq
  have hcmp := placedSlabs_compare hpp hqq C
  have hraw := productCuts_trace_and_rawMap_eq (MovieTrace.ofTemplates G)
    (G.still D) D p q eventMap
  exact ⟨hraw.1, hcmp.1, hcmp.2, hraw.2, fun j => total_applyCurls D.ledger curls j⟩

/-- Cross-Pillar Bridge 2 (`PaddedSlabs` + `AmbientLift` + `RelativeSmoothing` +
`ParametricCuts`):
Unifies padded regular-slab embeddings on an embedded band `(a - δ, b + δ)`
with compactly supported ambient extensions, small relative ambient Morse
perturbations, and germ-preserving relative smooth approximation. -/
theorem bridge_padded_ambient_lift_smoothing_unification
    {E H M V F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless] [IsManifold I ∞ M]
    [T2Space M] [SigmaCompactSpace M]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {f : M → ℝ} {a b : ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hab : a ≤ b)
    (hc : IsCompact (f ⁻¹' Icc a b))
    (hr : ∀ s ∈ Icc a b, IsRegularValue I 𝓘(ℝ) f s)
    {e : M → ℝ × V} (he : Manifold.IsSmoothEmbedding I (𝓘(ℝ, ℝ).prod 𝓘(ℝ, V)) ∞ e)
    (hheight : ∀ x, (e x).1 = f x)
    {n : ℕ} (hn : Module.finrank ℝ E - Module.finrank ℝ ℝ = n)
    {φ : M → F} (hφ : ContMDiff I 𝓘(ℝ, F) ∞ φ) (hφc : HasCompactSupport φ)
    {U : Set (ℝ × V)} (hU : IsOpen U) (hsupp : e '' tsupport φ ⊆ U)
    {N : ℕ∞} (g : C^N⟮I, M; 𝓘(ℝ, F), F⟯) {P O : Set M}
    (hP : IsCompact P) (hO : IsOpen O) (hPO : P ⊆ O)
    (hgO : ContMDiffOn I 𝓘(ℝ, F) ∞ g O)
    {W : Set C^N⟮I, M; 𝓘(ℝ, F), F⟯} (hW : W ∈ 𝓝 g) :
    (∃ (D : RegularSlabFlow I f a b) (δ : ℝ), 0 < δ ∧
      ∀ x, f x = a → ∀ s ∈ Icc (a - δ) (b + δ), f (D.flow (a - s) x) = s) ∧
    Nonempty (SupportedAmbientExtension I e φ U) ∧
    Nonempty (RelativeSmoothingResult I g P W) := by
  have : LocallyCompactSpace H := I.locallyCompactSpace
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  have heVec : Manifold.IsSmoothEmbedding I 𝓘(ℝ, ℝ × V) ∞ e := by
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
    exact he
  obtain ⟨D, δ, hδ, hpad, -, -, -⟩ :=
    exists_paddedRegularSlabFlow_with_embeddings hf hab hc hr he hheight hn
  obtain ⟨ext⟩ := exists_packaged_supportedAmbientExtension heVec hφ hφc hU hsupp
  obtain ⟨g', hg', hg'W, V₀, hV₀, hPV₀, hEq⟩ :=
    exists_relativeSmoothApproximation g hP hO hPO hgO hW
  exact ⟨⟨D, δ, hδ, hpad⟩, ⟨ext⟩, ⟨⟨g', hg', hg'W, V₀, hV₀, hPV₀, hEq⟩⟩⟩

/-- Cross-Pillar Bridge 3 (`Geometric` + `GermTransport` + `SurfacePasting` +
`MarkedPasting` + `Contracts`):
For any two isotopic fillings `F, G` on a closed smooth 4-manifold `X` equipped
with two independent `BallMovieAtlas` atlases on a common syntax `S` and a
smooth height function regular at zero:
1. `F` and `G` are linked by ambient `SameGerm` transport (`GermTransport`),
2. `F` and `G` are connected by finitely many `BallSupportedChange` steps
   (`Geometric`),
3. Every `BallSupportedChange`-invariant filling function and every
   `S.step`-invariant presentation evaluator agree on `F` and `G` across both
   atlases (`Contracts` + `MarkedPasting`), and
4. `G` can be further moved off the regular zero cut while keeping full germ
   transport and local generation. -/
theorem bridge_geometric_germ_marked_pasting_unification
    {X : ClosedSmooth4} {H : FramedLink → Type} {o : X.Orientation}
    {c : SurfaceData X} {S : Syntax (Filling H X o c)}
    {ι ι' : Type*} {B : ι → BallReadingContext S} {B' : ι' → BallReadingContext S}
    (atlas : BallMovieAtlas B) (atlas' : BallMovieAtlas B')
    {Y Z : Type*} (eval : S.Presentation → Y)
    (hstep : ∀ m n, S.step m n → eval m = eval n)
    (fEval : Filling H X o c → Z)
    (hball : ∀ F₁ F₂ : Filling H X o c, BallSupportedChange F₁ F₂ → fEval F₁ = fEval F₂)
    {F G : Filling H X o c} (hFG : F.Isotopic G)
    (height : X → ℝ) (hh : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ height)
    (hr : ∀ x, height x = 0 → mfderiv (𝓡 4) 𝓘(ℝ, ℝ) height x ≠ 0) :
    (∃ (Φ : TauCeti.Diffeotopy (𝓡 4) ∞ X) (e : Fin F.n ≃ Fin G.n),
      (∀ i, G.tag (e i) = F.tag i) ∧
      G.surface.SameGerm (F.surface.map Φ.final.toEquiv)) ∧
    Relation.EqvGen BallSupportedChange F G ∧
    fEval F = fEval G ∧
    eval (Classical.choose (atlas.presents F)) =
      eval (Classical.choose (atlas'.presents G)) ∧
    ∃ G' : Filling H X o c, G.Isotopic G' ∧
      Relation.EqvGen BallSupportedChange G G' ∧
      ∀ i, Disjoint (G'.chart i '' closedBall (0 : E4) 1) (height ⁻¹' {0}) := by
  obtain ⟨G', hGG', hgen', -, hclear⟩ :=
    exists_isotopic_balls_off_cut_with_germ_and_generation G height hh hr
  exact ⟨filling_isotopic_sameGerm_witness hFG,
    isotopic_local_generation F G hFG,
    eval_eq_of_ballSupportedChange_invariant fEval hball hFG,
    ballMovieAtlas_eval_eq_of_isotopic_across_atlases atlas atlas' hFG eval hstep,
    ⟨G', hGG', hgen', hclear⟩⟩

/-- Cross-Pillar Bridge 4 (`LiftedCylinderEnds` + `MarkedBoundaryMate` +
`RelativeCutExistence` + `SmoothCutFamilies` + `ParametricCuts`):
Simultaneously certifies:
1. A small smooth `relativeGraphHeight` cut that is regular along a sheet
   `ι : M → E4`, avoids a compact ambient set `B`, and fixes `{y | bump y = 0}`,
2. Functorial transfer of length-zero marked boundary classes across a
   composite pair of seam adjunctions (`MarkedBoundaryMate`), and
3. The geometric non-product obstruction for `OrderedCutCylinder.roundingSphere`
   across both lower-below-south-pole and upper-above-north-pole height bands. -/
theorem bridge_lifted_cylinder_mate_relative_cut_unification
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [LindelofSpace M]
    (ι : M → E4) (base bump : E4 → ℝ)
    (hι : ContMDiff I 𝓘(ℝ, E4) ∞ ι)
    (hb : ContDiff ℝ ∞ base) (hbu : ContDiff ℝ ∞ bump)
    (hnonneg : ∀ x : M, 0 ≤ bump (ι x))
    (hgood : ∀ x, bump (ι x) = 0 → base (ι x) = 0 →
      IsRegularPoint I 𝓘(ℝ) (base ∘ ι) x)
    {B : Set E4} (hB : IsCompact B) (haway : ∀ y ∈ B, base y ≠ 0)
    {r : ℝ} (hr : 0 < r)
    {k : Type} [CommRing k] {C D E' : DGCat k}
    {F : MarkedBoundaryMate.SeamObject C ⥤ MarkedBoundaryMate.SeamObject D}
    {G : MarkedBoundaryMate.SeamObject D ⥤ MarkedBoundaryMate.SeamObject C}
    {F' : MarkedBoundaryMate.SeamObject D ⥤ MarkedBoundaryMate.SeamObject E'}
    {G' : MarkedBoundaryMate.SeamObject E' ⥤ MarkedBoundaryMate.SeamObject D}
    (adj : F ⊣ G) (adj' : F' ⊣ G')
    {u w : MarkedBoundaryMate.SeamObject C}
    {z v : MarkedBoundaryMate.SeamObject E'}
    (x : u ⟶ w) (h : F'.obj (F.obj w) ⟶ z) (m : z ⟶ v)
    {hlo hhi : ℝ} (hhlo : hlo < -1) (hhhi : 1 < hhi)
    (A : SurfaceData (ℝ × ℝ × ℝ)) :
    (∃ s : ℝ, ‖s‖ < r ∧
      IsRegularValue I 𝓘(ℝ) (fun q => relativeGraphHeight base bump (s, ι q)) 0 ∧
      AvoidsCutOn (relativeGraphHeight base bump) B s 0 ∧
      EqOn (fun y => relativeGraphHeight base bump (s, y)) base {y | bump y = 0}) ∧
    (MarkedBoundaryMate.transfer adj u (G'.obj v)
      (MarkedBoundaryMate.transfer adj' (F.obj u) v
        (MarkedBoundaryMate.pair (F'.map (F.map x) ≫ h) m)) =
      MarkedBoundaryMate.pair x ((adj.comp adj').homEquiv w z h ≫ G.map (G'.map m))) ∧
    (OrderedCutCylinder.surface OrderedCutCylinder.roundingSphere id
      (fun _ => hlo) (fun _ => 0) ≠ A.pullback Prod.fst ∧
     OrderedCutCylinder.surface OrderedCutCylinder.roundingSphere id
      (fun _ => 0) (fun _ => hhi) ≠ A.pullback Prod.fst) :=
  ⟨exists_relativeGraphHeight_regular_avoiding (I := I) ι base bump hι hb hbu
      hnonneg hgood hB haway hr,
    markedBoundaryMate_transfer_comp_pair adj adj' x h m,
    ⟨roundingSphere_strip_ne_product_of_below hhlo A,
      roundingSphere_strip_ne_product_of_above hhhi A⟩⟩

/-- Master Grand Unification structure combining all five pillar systems
spanning all seventeen pure-library `ExoticS4.Lib.Movie.*` leaves:
- Pillar 1 (`FramedDiagramContractSystem`): `FramedDiagram`, `FramedCutTemplates`,
  `Contracts`, `AdaptedMovie`.
- Pillar 2 (`GeometricGermPastingSystem`): `Geometric`, `GermTransport`,
  `SurfacePasting`.
- Pillar 3 (`AmbientSlabAdaptedMovieSystem`): `AdaptedMovie`,
  `StationaryPlacedSlabs`, `PaddedSlabs`, `AmbientLift`.
- Pillar 4 (`SmoothRelativeCutSmoothingSystem`): `ParametricCuts`,
  `SmoothCutFamilies`, `RelativeCutExistence`, `RelativeSmoothing`.
- Pillar 5 (`MarkedCylinderMatePastingSystem`): `LiftedCylinderEnds`,
  `MarkedBoundaryMate`, `MarkedPasting`. -/
structure AdaptedMovieSmoothCutPastingGrandUnification.{v₁, v₂, w₂}
    {R : Type*} [CommRing R] {P : Gl2.Pigments R} {k Label : Type*}
    [CommRing k] [Algebra k R] [Invertible (2 : R)]
    (T : LocalTemplates P k Label) (V : Type) [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] [TopologicalSpace M]
    [ChartedSpace H M] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
    [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
    (a b : ℝ) {C₀ : Type} (B₀ : DiagramBoundary C₀) (D₀ D₁ : FramedDiagram P k B₀)
    (X : ClosedSmooth4) (HLink : FramedLink → Type) (o : X.Orientation)
    (c : SurfaceData X) (S : Syntax.{0, v₂} (Filling HLink X o c))
    {ι : Type w₂} (B : ι → BallReadingContext S)
    (kDG : Type) [CommRing kDG] (C D : DGCat kDG) where
  /-- Pillar 1: framed diagram ledgers, cut templates, and movie contracts. -/
  pillarContracts : FramedDiagramContractSystem.{_, _, _, _, v₁} T V (Filling HLink X o c)
  /-- Pillar 2: germ transport, surface pasting, and geometric local generation. -/
  pillarGeometric : GeometricGermPastingSystem X HLink o c
  /-- Pillar 3: adapted surface movies, ambient slabs, and placed realizations. -/
  pillarAdapted : AmbientSlabAdaptedMovieSystem T V (M := M) I a b B₀ D₀ D₁
  /-- Pillar 4: smooth relative-graph cuts, parametric stability, and smoothing. -/
  pillarCuts : SmoothRelativeCutSmoothingSystem I (M := M)
  /-- Pillar 5: lifted cylinder ends, marked boundary mates, and marked atlases. -/
  pillarMarked : MarkedCylinderMatePastingSystem B kDG C D

/-- Master Grand Unification Theorem: every
`AdaptedMovieSmoothCutPastingGrandUnification` simultaneously delivers:
1. Isotopy-invariant descended contract evaluation and `ProductCuts` chain-map
   invariance (Pillar 1),
2. Ball-off-cut isotopy with `BallSupportedChange` factorization, dense
   transverse levels, and cleared link poles (Pillar 2),
3. Ordered band endpoints, full intrinsic partition coverage, and global
   `RelativeSlabRealization` of the adapted movie reading (Pillar 3),
4. Arbitrarily small regular ball-avoiding smooth `relativeGraphHeight` cuts,
   open cut stability, and germ-preserving relative smooth approximation
   (Pillar 4), and
5. Cross-atlas evaluation invariance, bar-tensor adjunction mate transfer, and
   the `roundingSphere` non-product obstruction (Pillar 5). -/
theorem AdaptedMovieSmoothCutPastingGrandUnification.master_unification
    {R : Type*} [CommRing R] {P : Gl2.Pigments R} {k Label : Type*}
    [CommRing k] [Algebra k R] [Invertible (2 : R)]
    {T : LocalTemplates P k Label} {V : Type} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {E H M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] [TopologicalSpace H] [TopologicalSpace M]
    [ChartedSpace H M] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M] [LindelofSpace M]
    {a b : ℝ} {C₀ : Type} {B₀ : DiagramBoundary C₀} {D₀ D₁ : FramedDiagram P k B₀}
    {X : ClosedSmooth4} {HLink : FramedLink → Type} {o : X.Orientation}
    {c : SurfaceData X} {S : Syntax (Filling HLink X o c)}
    {ι : Type*} {B : ι → BallReadingContext S}
    {kDG : Type} [CommRing kDG] {C D : DGCat kDG}
    (U : AdaptedMovieSmoothCutPastingGrandUnification T V (M := M) I a b B₀ D₀ D₁
      X HLink o c S B kDG C D)
    {W₁ W₂ : Type*}
    (eval₁ : U.pillarContracts.syntaxContract.Presentation → W₁)
    (hstep₁ : ∀ m n, U.pillarContracts.syntaxContract.step m n → eval₁ m = eval₁ n)
    (eval₂ : S.Presentation → W₂)
    (hstep₂ : ∀ m n, S.step m n → eval₂ m = eval₂ n)
    {F₁ F₂ : Filling HLink X o c}
    (hiso₁ : U.pillarContracts.isotopic F₁ F₂) (hiso₂ : F₁.Isotopic F₂)
    (SurfV : SurfaceData V) (p q : FramedMovie.ProductCuts a b)
    (SurfX : SurfaceData X) (hSurfX : IsFramedSurface SurfX ∅)
    {K B₄ : Set E4} (hK : IsCompact K) (hB₄ : IsCompact B₄)
    (haway : ∀ y ∈ B₄, U.pillarCuts.baseHeight y ≠ 0) {r : ℝ} (hr : 0 < r)
    {N : ℕ∞} (g : C^N⟮I, M; 𝓘(ℝ, F), F⟯) {Prot O : Set M}
    (hProt : IsCompact Prot) (hO : IsOpen O) (hProtO : Prot ⊆ O)
    (hgO : ContMDiffOn I 𝓘(ℝ, F) ∞ g O)
    {Wnhds : Set C^N⟮I, M; 𝓘(ℝ, F), F⟯} (hWnhds : Wnhds ∈ 𝓝 g)
    {u w : MarkedBoundaryMate.SeamObject C}
    {z v : MarkedBoundaryMate.SeamObject D}
    (x : u ⟶ w) (h : U.pillarMarked.leftSeam.obj w ⟶ z) (m : z ⟶ v)
    (A : SurfaceData (ℝ × ℝ × ℝ)) :
    (descendSyntaxEval U.pillarContracts.syntaxContract U.pillarContracts.presents eval₁ F₁ =
      descendSyntaxEval U.pillarContracts.syntaxContract U.pillarContracts.presents eval₁ F₂ ∧
      p.trace SurfV = q.trace SurfV ∧
      (p.movie (T := T) D₀).rawMap U.pillarContracts.eventMap =
        (q.movie (T := T) D₀).rawMap U.pillarContracts.eventMap) ∧
    ((∃ G' : Filling HLink X o c, F₁.Isotopic G' ∧
        Relation.EqvGen BallSupportedChange F₁ G' ∧
        ∀ i, Disjoint (G'.chart i '' closedBall (0 : E4) 1)
          (U.pillarGeometric.height ⁻¹' {0})) ∧
      Dense {t | TransverseLevel SurfX U.pillarGeometric.height t}) ∧
    (a ≤ b ∧
      Nonempty (RelativeSlabRealization
        ((MovieTrace.ofTemplates U.pillarAdapted.templates).trace a b
          U.pillarAdapted.surfaceMovie.reading.readMovie)
        (embeddedSlab U.pillarAdapted.surfaceMovie.embedding
          U.pillarAdapted.surfaceMovie.normal U.pillarAdapted.surfaceMovie.height a b)
        (univ ×ˢ U.pillarAdapted.surfaceMovie.collars))) ∧
    ((∃ s : ℝ, ‖s‖ < r ∧
        IsRegularValue I 𝓘(ℝ)
          (fun q₀ => relativeGraphHeight U.pillarCuts.baseHeight U.pillarCuts.bump
            (s, U.pillarCuts.sheet q₀)) 0 ∧
        AvoidsCutOn (relativeGraphHeight U.pillarCuts.baseHeight U.pillarCuts.bump) B₄ s 0) ∧
      Nonempty (RelativeSmoothingResult I g Prot Wnhds)) ∧
    (eval₂ (Classical.choose (U.pillarMarked.atlas.presents F₁)) =
        eval₂ (Classical.choose (U.pillarMarked.atlas.presents F₂)) ∧
      MarkedBoundaryMate.transfer U.pillarMarked.adjunction u v
        (MarkedBoundaryMate.pair (U.pillarMarked.leftSeam.map x ≫ h) m) =
        MarkedBoundaryMate.pair x
          (U.pillarMarked.adjunction.homEquiv w z h ≫ U.pillarMarked.rightSeam.map m) ∧
      OrderedCutCylinder.surface OrderedCutCylinder.roundingSphere id
        (fun _ => -2) (fun _ => 0) ≠ A.pullback Prod.fst) := by
  have h1 := U.pillarContracts.unify_eval_and_productCuts eval₁ hstep₁ hiso₁ SurfV D₀ p q
  have h2 := U.pillarGeometric.unify_cut_and_poles F₁ SurfX hSurfX
  have h3 := U.pillarAdapted.unify_realization
  have h4 := U.pillarCuts.unify_cuts_and_smoothing hK hB₄ haway hr g hProt hO hProtO hgO hWnhds
  have h5 := U.pillarMarked.unify_mate_and_pasting hiso₂ eval₂ hstep₂ x h m A
  refine ⟨h1, ⟨h2.1, h2.2.1⟩, ⟨h3.1, h3.2.2⟩, ⟨?_, h4.2.2⟩, h5⟩
  obtain ⟨s, hsr, hreg, hav, -⟩ := h4.1
  exact ⟨s, hsr, hreg, hav⟩

end CrossPillarBridgesAndGrandUnification

end ExoticS4.Lib.Movie.AdaptedMovieSmoothCutPastingAssembly
