module

public import ExoticS4.Lib.Gl2.Tangle.Movie.DiskMotion
public import ExoticS4.Lib.Gl2.Tangle.Movie.GridEventSigns
public import ExoticS4.Lib.Gl2.Tangle.Movie.GridRegionSampling
public import ExoticS4.Lib.Gl2.Tangle.Movie.GridWinding
public import ExoticS4.Lib.Gl2.Tangle.Movie.R3PlacedBlocks
public import ExoticS4.Lib.Gl2.Tangle.Movie.SignedR3Events
public import ExoticS4.Lib.Gl2.Tangle.Movie.SplitKunneth
public import ExoticS4.Lib.Gl2.Tangle.Movie.SplitKunnethCoherence
public import ExoticS4.Lib.Gl2.Tangle.Movie.TransportedDiskClips
public import ExoticS4.Lib.Gl2.Tangle.Movie.VacuumComparison
public import ExoticS4.Lib.Gl2.Tangle.Movie.VacuumHomology
public import ExoticS4.Lib.Gl2.Tangle.SweepAround.BigonRemoval
public import ExoticS4.Lib.Gl2.Tangle.SweepAround.ContextGrading
public import ExoticS4.Lib.Gl2.Tangle.SweepAround.R2AntiparallelSign
public import ExoticS4.Lib.Gl2.Tangle.SweepAround.RemovalSign
public import ExoticS4.Lib.Gl2.Tangle.SweepAround.ZeroCrossing

/-!
# Grid Winding, Split Künneth Coherence, and Sweep-Around Unification Assembly

Pure-library flagship assembly unifying the sixteen remaining `Gl2.Tangle.Movie` and
`Gl2.Tangle.SweepAround` leaf modules into five coherent mathematical pillars:

1. **Grid Winding, BHPW Grid Event Signs & Simultaneous Grid Region Sampling**
   (`GridWinding`, `GridEventSigns`, `GridRegionSampling`):
   - Group action of lattice translations on `Outline`, `Red`, and `Drawing`, edge reversal and
     path concatenation additivity, cyclic basepoint invariance, collinear subdivision invariance,
     and involutive parity algebra for `dark`.
   - Permutation, translation, recontouring, and reference-arc rereading invariance for BHPW
     `dotSign`, `morseSign`, `edgeCompletion`, and all five signed `FoamCat` event morphisms
     (`Grid.dot`, `Grid.cup`, `Grid.cap`, `Grid.saddle`, `Grid.decoratedCup`).
   - Additivity and translation invariance of `regionWinding`, monotonicity and union laws for
     `occupied`, congruence and permutation invariance of `markedRead`/`markedEdge`, transverse
     boundary winding jumps, local planar chart invariance `common_mesh_chart_signs`, and
     `GridBhpwSamplingPackage`.

2. **Disk Motion Readings, Transported Disk Clips, R3 Placed Blocks & Signed R3 Events**
   (`DiskMotion`, `TransportedDiskClips`, `R3PlacedBlocks`, `SignedR3Events`):
   - Functoriality, associativity, context distribution, inverse homotopy uniqueness, and
     horizontal/vertical pasting calculus for `DiskMotionReading` and `LeeSquare`.
   - Ambient filling transport transitivity, subdivision signed-isotopy chains, context
     distribution for `clipComposite`, and end-to-end rounded-clip `LeeSquare` assembly.
   - `ProductBlock` composition/identity algebra, uniform placed R3 spectator orthogonality,
     exact `Spectators H ≃ H.SpectatorState` bridge to `ContextGrading`, and embedding of all six
     compatible signed braid R3 MM5 retracings into `DiskMotionReading` with `LeeSquare` proofs.

3. **Vacuum Homology, Arc Vacuum Comparison, Split Künneth & Symmetric Monoidal Coherence**
   (`VacuumHomology`, `VacuumComparison`, `SplitKunneth`, `SplitKunnethCoherence`):
   - Exact identification of `FunctorialGl2Theory.vacuumClass` with `vacuumUnitEquiv 1`,
     one-dimensional scalar rigidity of `T.linkHomology FramedLink.empty`, and `ofArc` vacuum
     comparison transport.
   - Naturality, inverse naturality, Koszul swap involutivity and parity laws, Mac Lane pentagon
     and triangle coherence on homology, inverse `S_n` permutation and block-append laws, and
     zero/one-inner grafting specializations (`VacuumSplitKunnethCoherencePackage`).

4. **Sweep-Around Bigon Removal, Context Grading, Antiparallel R2 Sign, Removal Sign & Zero
   Crossing** (`BigonRemoval`, `ContextGrading`, `R2AntiparallelSign`, `RemovalSign`,
   `ZeroCrossing`):
   - Equivariance of `removalEquiv`, `SignOne` for `removalReordering` in arbitrary contexts,
     internal/external/total MWW degree preservation and transpose duality, bilateral antiparallel
     RII transpose sign laws, `wordSplitEquiv`, involutivity of `frontRemovalSign` and
     `backRemovalSign`, dot-power sliding past birth/death, and `SweepBigonGradingSignPackage`.

5. **Master Cross-Leaf Unification & Grand Assembly**:
   - Cross-pillar theorems uniting disk motions, placed R3 blocks, context grading, split Künneth
     homotopy invariance, `SignOne` homology automorphisms, vacuum units, grid contour sampling,
     and zero-crossing normalization into `GridWindingSplitKunnethSweepCertificate`.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ExoticS4.Lib.Gl2.Tangle.Movie.GridWindingSplitKunnethSweepAssembly

open CategoryTheory Equiv Filter Set DirectSum TensorProduct
open ExoticS4
open ExoticS4.Gl2
open ExoticS4.Gl2.Tangle
open ExoticS4.Gl2.Tangle.MovieMove.Grid
open ExoticS4.Gl2.Tangle.MovieTool
open ExoticS4.Gl2.Tangle.MovieTool.R3Placement
open ExoticS4.Gl2.Tangle.ReidemeisterEvent
open ExoticS4.Gl2.Tangle.ReidemeisterThree
open ExoticS4.Gl2.Tangle.SweepAround
open scoped Web Topology TensorProduct

/-!
### Section 1: Grid Winding, BHPW Grid Event Signs & Simultaneous Grid Region Sampling
-/

section GridWindingAndSampling

/-! #### 1.1 Rectilinear edge, path, and outline algebra -/

/-- Translating both coordinates leaves the horizontal ray level test unchanged. -/
theorem level_translate (q y t : ℤ) : level (q + t) (y + t) = level q y := by
  simp [level]

/-- The eastward ray level test takes values in `{0, 1}`. -/
theorem level_zero_or_one (q y : ℤ) : level q y = 0 ∨ level q y = 1 := by
  unfold level
  split_ifs
  · exact Or.inr rfl
  · exact Or.inl rfl

/-- A degenerate segment from a point to itself contributes zero to ray winding. -/
theorem edge_self (p a : Point) : edge p a a = 0 := by
  simp [edge]

/-- Any horizontal grid segment contributes zero to the eastward ray count. -/
theorem edge_horizontal (p a b : Point) (h : a.2 = b.2) : edge p a b = 0 := by
  simp [edge, h]

/-- Reversing a vertical grid segment negates its eastward ray crossing contribution. -/
theorem edge_vertical_reverse (p a b : Point) (h : a.1 = b.1) :
    edge p b a = -edge p a b := by
  simp only [edge, ← h]
  split_ifs <;> omega

/-- Reversing any rectilinear (axis-aligned) segment negates its ray contribution. -/
theorem edge_rectilinear_reverse (p a b : Point) (h : a.1 = b.1 ∨ a.2 = b.2) :
    edge p b a = -edge p a b := by
  rcases h with hx | hy
  · exact edge_vertical_reverse p a b hx
  · rw [edge_horizontal p b a hy.symm, edge_horizontal p a b hy, neg_zero]

/-- Collinearity of three lattice points is symmetric in the two endpoints. -/
theorem sameLine_symm {a m b : Point} (h : SameLine a m b) : SameLine b m a := by
  rcases h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · exact Or.inl ⟨h₂.symm, h₁.symm⟩
  · exact Or.inr ⟨h₂.symm, h₁.symm⟩

/-- Collinearity holds trivially when the midpoint equals the initial point. -/
theorem sameLine_refl_left (a b : Point) (h : a.1 = b.1 ∨ a.2 = b.2) : SameLine a a b := by
  rcases h with hx | hy
  · exact Or.inl ⟨rfl, hx⟩
  · exact Or.inr ⟨rfl, hy⟩

/-- Collinearity holds trivially when the midpoint equals the terminal point. -/
theorem sameLine_refl_right (a b : Point) (h : a.1 = b.1 ∨ a.2 = b.2) : SameLine a b b := by
  rcases h with hx | hy
  · exact Or.inl ⟨hx, rfl⟩
  · exact Or.inr ⟨hy, rfl⟩

/-- Lattice translation preserves rectilinear collinearity. -/
theorem sameLine_translate {a m b : Point} (h : SameLine a m b) (t : Point) :
    SameLine (a + t) (m + t) (b + t) := by
  rcases h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · left
    exact ⟨by simp [h₁], by simp [h₂]⟩
  · right
    exact ⟨by simp [h₁], by simp [h₂]⟩

/-- Open polygonal path intersection counts are additive under concatenation at a shared vertex. -/
theorem path_append (p a b : Point) (l₁ l₂ : List Point) :
    path p a (l₁ ++ b :: l₂) = path p a (l₁ ++ [b]) + path p b l₂ := by
  induction l₁ generalizing a with
  | nil => simp [path]
  | cons x xs ih => simp [path, ih, add_assoc]

/-- Translating an outline by `(0, 0)` is the identity. -/
theorem outline_translate_zero (o : Outline) : o.translate (0 : Point) = o := by
  rcases o with ⟨base, corners⟩
  simp [Outline.translate]

/-- Lattice translation defines an additive action on closed outlines. -/
theorem outline_translate_add (o : Outline) (t₁ t₂ : Point) :
    (o.translate t₁).translate t₂ = o.translate (t₁ + t₂) := by
  rcases o with ⟨base, corners⟩
  simp [Outline.translate, List.map_map, Function.comp_def, add_assoc]

/-- Winding numbers are invariant under successive lattice translations. -/
theorem outline_winding_translate_add (o : Outline) (t₁ t₂ p : Point) :
    ((o.translate t₁).translate t₂).winding (p + t₁ + t₂) = o.winding p := by
  rw [Outline.winding_translate, Outline.winding_translate]

/-- Subdividing an interior edge of a closed outline preserves the `inside` predicate. -/
theorem inside_subdivide (a x m y p : Point) (pre post : List Point) (h : SameLine x m y) :
    (Outline.mk a (pre ++ x :: m :: y :: post)).inside p =
      (Outline.mk a (pre ++ x :: y :: post)).inside p := by
  simp only [Outline.inside, winding_subdivide a x m y p pre post h]

/-- Subdividing the first edge of a closed outline preserves the `inside` predicate. -/
theorem inside_first_subdivide (a m b p : Point) (post : List Point) (h : SameLine a m b) :
    (Outline.mk a (m :: b :: post)).inside p = (Outline.mk a (b :: post)).inside p := by
  simp only [Outline.inside, winding_first_subdivide a m b p post h]

/-- Subdividing the closing edge of a closed outline preserves the `inside` predicate. -/
theorem inside_close_subdivide (a x m p : Point) (pre : List Point) (h : SameLine x m a) :
    (Outline.mk a (pre ++ [x, m])).inside p = (Outline.mk a (pre ++ [x])).inside p := by
  simp only [Outline.inside, winding_close_subdivide a x m p pre h]

/-- Cyclically rotating the basepoint of a closed outline preserves the `inside` predicate. -/
theorem inside_rotate (a b p : Point) (rest : List Point) :
    (Outline.mk a (b :: rest)).inside p = (Outline.mk b (rest ++ [a])).inside p := by
  simp only [Outline.inside, winding_rotate a b p rest]

/-- Iterating basepoint rotation across a prefix of corners preserves the winding number. -/
theorem winding_rotate_append (a : Point) (pre post : List Point) (p : Point) :
    (Outline.mk a (pre ++ post)).winding p =
      match pre with
      | [] => (Outline.mk a post).winding p
      | b :: pre' => (Outline.mk b (pre' ++ post ++ [a])).winding p := by
  cases pre with
  | nil => rfl
  | cons b pre' =>
    simpa only [List.cons_append, List.append_assoc] using winding_rotate a b p (pre' ++ post)

/-- Reversing the cardinal direction of a distinguished red unit edge. -/
def directionOpposite : Direction → Direction
  | .east => .west
  | .north => .south
  | .west => .east
  | .south => .north

/-- Direction reversal is an involution on the four cardinal directions. -/
theorem directionOpposite_involutive (d : Direction) :
    directionOpposite (directionOpposite d) = d := by
  cases d <;> rfl

/-- Every cardinal step displacement is nonzero. -/
theorem direction_step_ne_zero (d : Direction) : d.step ≠ (0 : Point) := by
  cases d <;> decide

/-- Reversing a cardinal direction negates its unit step displacement. -/
theorem direction_step_opposite (d : Direction) :
    (directionOpposite d).step = -d.step := by
  cases d <;> decide

/-- Translating a marked red contour by `(0, 0)` is the identity. -/
theorem red_translate_zero (r : Red) : r.translate (0 : Point) = r := by
  rcases r with ⟨start, dir, rest⟩
  simp [Red.translate]

/-- Lattice translation defines an additive action on marked red contours. -/
theorem red_translate_add (r : Red) (t₁ t₂ : Point) :
    (r.translate t₁).translate t₂ = r.translate (t₁ + t₂) := by
  rcases r with ⟨start, dir, rest⟩
  simp [Red.translate, List.map_map, Function.comp_def, add_assoc]

/-- Parity shading of a concatenated list of outlines is the boolean XOR of the two parities. -/
theorem dark_append (os₁ os₂ : List Outline) (p : Point) :
    dark (os₁ ++ os₂) p = (dark os₁ p ^^ dark os₂ p) := by
  induction os₁ with
  | nil => simp [dark]
  | cons o os ih => simp [dark, ih]

/-- Reversing the list of contours does not change the modulo-two shading parity. -/
theorem dark_reverse (os : List Outline) (p : Point) :
    dark os.reverse p = dark os p :=
  dark_perm (List.reverse_perm os) p

/-- Two identical copies of an outline cancel in the modulo-two shading parity. -/
theorem dark_self_cancel (o : Outline) (os : List Outline) (p : Point) :
    dark (o :: o :: os) p = dark os p := by
  simp [dark]

/-- Double lattice translation preserves parity shading. -/
theorem dark_translate_add (os : List Outline) (t₁ t₂ p : Point) :
    dark ((os.map (·.translate t₁)).map (·.translate t₂)) (p + t₁ + t₂) = dark os p := by
  rw [dark_translate, dark_translate]

/-! #### 1.2 BHPW grid event signs & `FoamCat` morphism invariance -/

/-- Translating a completed rectilinear drawing by `(0, 0)` is the identity. -/
theorem drawing_translate_zero (d : Drawing) : d.translate (0 : Point) = d := by
  rcases d with ⟨blue, red⟩
  simp only [Drawing.translate, Drawing.mk.injEq]
  exact ⟨by simpa using List.map_congr_left fun o _ => outline_translate_zero o,
    by simpa using List.map_congr_left fun r _ => red_translate_zero r⟩

/-- Lattice translation defines an additive action on completed rectilinear drawings. -/
theorem drawing_translate_add (d : Drawing) (t₁ t₂ : Point) :
    (d.translate t₁).translate t₂ = d.translate (t₁ + t₂) := by
  rcases d with ⟨blue, red⟩
  simp only [Drawing.translate, List.map_map, Function.comp_def, Drawing.mk.injEq]
  exact ⟨List.map_congr_left fun o _ => outline_translate_add o t₁ t₂,
    List.map_congr_left fun r _ => red_translate_add r t₁ t₂⟩

/-- Two-color white shading is invariant under arbitrary permutations of blue and red lists. -/
theorem drawing_white_perm {blue blue' : List Outline} {red red' : List Red}
    (hb : blue.Perm blue') (hr : red.Perm red') (p : Point) :
    (Drawing.mk blue red).white p = (Drawing.mk blue' red').white p := by
  simp only [Drawing.white, dark_perm hb, dark_perm (hr.map Red.outline)]

/-- Survival (solidness) of a marked red arc is invariant under blue and red list permutations. -/
theorem drawing_solid_perm {blue blue' : List Outline} {red red' : List Red}
    (hb : blue.Perm blue') (hr : red.Perm red') (r : Red) :
    (Drawing.mk blue red).solid r = (Drawing.mk blue' red').solid r :=
  drawing_white_perm hb hr r.sample

/-- The BHPW surrounding-loop measurement is invariant under blue and red list permutations. -/
theorem drawing_measure_perm {blue blue' : List Outline} {red red' : List Red}
    (hb : blue.Perm blue') (hr : red.Perm red') (p : Point) (r : Red) :
    (Drawing.mk blue red).measure p r = (Drawing.mk blue' red').measure p r := by
  simp only [Drawing.measure, dark_perm hb, drawing_solid_perm hb hr]

/-- The BHPW dot exponent is invariant under permutations of the red contour list. -/
theorem drawing_dotExponent_perm {blue blue' : List Outline} {red red' : List Red}
    (hr : red.Perm red') (p : Point) :
    (Drawing.mk blue red).dotExponent p = (Drawing.mk blue' red').dotExponent p :=
  hr.countP_eq _

/-- The BHPW Morse exponent is invariant under arbitrary permutations of blue and red lists. -/
theorem drawing_morseExponent_perm {blue blue' : List Outline} {red red' : List Red}
    (hb : blue.Perm blue') (hr : red.Perm red') (p : Point) :
    (Drawing.mk blue red).morseExponent p = (Drawing.mk blue' red').morseExponent p := by
  unfold Drawing.morseExponent
  have hfn :
      (fun r : Red => r.outline.inside p && ((Drawing.mk blue red).measure p r).contributes) =
      (fun r : Red => r.outline.inside p && ((Drawing.mk blue' red').measure p r).contributes) := by
    funext r
    rw [drawing_measure_perm hb hr]
  rw [hfn]
  exact hr.countP_eq _

/-- Both BHPW plain-event signs are invariant under arbitrary permutations of blue and red
contours. -/
theorem drawing_signs_perm {blue blue' : List Outline} {red red' : List Red}
    (hb : blue.Perm blue') (hr : red.Perm red') (p : Point) :
    (Drawing.mk blue red).dotSign p = (Drawing.mk blue' red').dotSign p ∧
      (Drawing.mk blue red).morseSign p = (Drawing.mk blue' red').morseSign p := by
  simp only [Drawing.dotSign, Drawing.morseSign, drawing_dotExponent_perm (blue := blue)
    (blue' := blue') hr, drawing_morseExponent_perm hb hr, and_self]

/-- The BHPW dot sign squares to `1`. -/
theorem drawing_dotSign_sq (d : Drawing) (p : Point) :
    d.dotSign p * d.dotSign p = 1 := by
  simp only [Drawing.dotSign, ← pow_add, ← two_mul, pow_mul]
  norm_num

/-- The BHPW Morse sign squares to `1`. -/
theorem drawing_morseSign_sq (d : Drawing) (p : Point) :
    d.morseSign p * d.morseSign p = 1 := by
  simp only [Drawing.morseSign, ← pow_add, ← two_mul, pow_mul]
  norm_num

/-- The BHPW dot sign is always `1` or `-1`, hence nonzero. -/
theorem drawing_dotSign_ne_zero (d : Drawing) (p : Point) : d.dotSign p ≠ 0 := by
  intro h
  have hsq := drawing_dotSign_sq d p
  rw [h, zero_mul] at hsq
  exact zero_ne_one hsq

/-- The BHPW Morse sign is always `1` or `-1`, hence nonzero. -/
theorem drawing_morseSign_ne_zero (d : Drawing) (p : Point) : d.morseSign p ≠ 0 := by
  intro h
  have hsq := drawing_morseSign_sq d p
  rw [h, zero_mul] at hsq
  exact zero_ne_one hsq

/-- Permuting the blue contours leaves the active/passive edge completion data unchanged. -/
theorem edgeCompletion_perm_blue {blue blue' : List Outline} (hb : blue.Perm blue')
    (active : Red) (passive : List Red) (p : Point) :
    edgeCompletion blue active passive p = edgeCompletion blue' active passive p := by
  unfold edgeCompletion
  dsimp only
  congr 1
  · exact List.map_congr_left fun r _ => drawing_measure_perm hb List.Perm.rfl p r
  · exact drawing_measure_perm hb List.Perm.rfl p active

section SignedFoamEvents

variable {R : Type} [CommRing R] {P : Pigments R} {k : Type}
  [CommRing k] [Algebra k R] [Invertible (2 : R)] {C : Type}

/-- The signed foam dot morphism is strictly invariant under lattice translation of the slice. -/
theorem grid_dot_translate (d : Drawing) (t p : Point) (X : FoamCat P k C) (a : X.E) :
    MovieMove.Grid.dot (d.translate t) (p + t) X a = MovieMove.Grid.dot d p X a := by
  simp only [MovieMove.Grid.dot, (d.signs_translate t p).1]

/-- The signed foam cup morphism is strictly invariant under lattice translation of the slice. -/
theorem grid_cup_translate (d : Drawing) (t p : Point) (X : FoamCat P k C) :
    MovieMove.Grid.cup (d.translate t) (p + t) X = MovieMove.Grid.cup d p X := by
  simp only [MovieMove.Grid.cup, (d.signs_translate t p).2]

/-- The signed foam cap morphism is strictly invariant under lattice translation of the slice. -/
theorem grid_cap_translate (d : Drawing) (t p : Point) (X : FoamCat P k C) :
    MovieMove.Grid.cap (d.translate t) (p + t) X = MovieMove.Grid.cap d p X := by
  simp only [MovieMove.Grid.cap, (d.signs_translate t p).2]

/-- The signed foam saddle morphism is strictly invariant under lattice translation. -/
theorem grid_saddle_translate (d : Drawing) (t p : Point) (X : FoamCat P k C)
    {a b : X.E} (h : a ≠ b) :
    MovieMove.Grid.saddle (d.translate t) (p + t) X h = MovieMove.Grid.saddle d p X h := by
  simp only [MovieMove.Grid.saddle, (d.signs_translate t p).2]

/-- The signed `h = 0` decorated cup morphism is strictly invariant under lattice translation. -/
theorem grid_decoratedCup_translate (birth marking : Drawing) (t atBirth circle strand : Point)
    (X : FoamCat P k C) (a : X.E) :
    MovieMove.Grid.decoratedCup (birth.translate t) (marking.translate t)
        (atBirth + t) (circle + t) (strand + t) X a =
      MovieMove.Grid.decoratedCup birth marking atBirth circle strand X a := by
  simp only [MovieMove.Grid.decoratedCup, (birth.signs_translate t atBirth).2,
    (marking.signs_translate t circle).1, (marking.signs_translate t strand).1]

/-- All four plain signed foam event morphisms are invariant under contour list permutations. -/
theorem grid_plain_events_perm {blue blue' : List Outline} {red red' : List Red}
    (hb : blue.Perm blue') (hr : red.Perm red') (p : Point) (X : FoamCat P k C)
    (a : X.E) {u v : X.E} (huv : u ≠ v) :
    MovieMove.Grid.dot ⟨blue, red⟩ p X a = MovieMove.Grid.dot ⟨blue', red'⟩ p X a ∧
      MovieMove.Grid.cup ⟨blue, red⟩ p X = MovieMove.Grid.cup ⟨blue', red'⟩ p X ∧
      MovieMove.Grid.cap ⟨blue, red⟩ p X = MovieMove.Grid.cap ⟨blue', red'⟩ p X ∧
      MovieMove.Grid.saddle ⟨blue, red⟩ p X huv =
        MovieMove.Grid.saddle ⟨blue', red'⟩ p X huv := by
  have h := drawing_signs_perm hb hr p
  simp only [MovieMove.Grid.dot, MovieMove.Grid.cup, MovieMove.Grid.cap, MovieMove.Grid.saddle,
    h.1, h.2, and_self]

/-- All four plain signed foam event morphisms are invariant under red recontouring and
shading-preserving blue changes. -/
theorem grid_plain_events_recontour (blue blue' : List Outline) (rs : List Red) (f : Red → Red)
    (hb : ∀ q, dark blue' q = dark blue q) (hr : ∀ r q, (f r).outline.inside q = r.outline.inside q)
    (hs : ∀ r, (f r).sample = r.sample) (p : Point) (X : FoamCat P k C)
    (a : X.E) {u v : X.E} (huv : u ≠ v) :
    MovieMove.Grid.dot ⟨blue', rs.map f⟩ p X a = MovieMove.Grid.dot ⟨blue, rs⟩ p X a ∧
      MovieMove.Grid.cup ⟨blue', rs.map f⟩ p X = MovieMove.Grid.cup ⟨blue, rs⟩ p X ∧
      MovieMove.Grid.cap ⟨blue', rs.map f⟩ p X = MovieMove.Grid.cap ⟨blue, rs⟩ p X ∧
      MovieMove.Grid.saddle ⟨blue', rs.map f⟩ p X huv =
        MovieMove.Grid.saddle ⟨blue, rs⟩ p X huv := by
  have h := recontour_signs blue blue' rs f hb hr hs p
  simp only [MovieMove.Grid.dot, MovieMove.Grid.cup, MovieMove.Grid.cap, MovieMove.Grid.saddle,
    h.1, h.2, and_self]

/-- All four plain signed foam event morphisms are invariant under changing the distinguished
reference arc on a red loop with equal cell winding and equal enclosing parity of other red
loops. -/
theorem grid_plain_events_reread (blue : List Outline) (r r' : Red) (other : List Red)
    (p : Point) (same : ∀ q, r.outline.inside q = r'.outline.inside q)
    (marks : dark (other.map Red.outline) r.sample = dark (other.map Red.outline) r'.sample)
    (X : FoamCat P k C) (a : X.E) {u v : X.E} (huv : u ≠ v) :
    MovieMove.Grid.dot ⟨blue, r :: other⟩ p X a =
        MovieMove.Grid.dot ⟨blue, r' :: other⟩ p X a ∧
      MovieMove.Grid.cup ⟨blue, r :: other⟩ p X =
        MovieMove.Grid.cup ⟨blue, r' :: other⟩ p X ∧
      MovieMove.Grid.cap ⟨blue, r :: other⟩ p X =
        MovieMove.Grid.cap ⟨blue, r' :: other⟩ p X ∧
      MovieMove.Grid.saddle ⟨blue, r :: other⟩ p X huv =
        MovieMove.Grid.saddle ⟨blue, r' :: other⟩ p X huv := by
  have h := reread_signs blue r r' other p same marks
  simp only [MovieMove.Grid.dot, MovieMove.Grid.cup, MovieMove.Grid.cap, MovieMove.Grid.saddle,
    h.1, h.2, and_self]

/-- Scaling an event morphism twice by the same BHPW dot sign recovers the unsigned morphism. -/
theorem grid_dot_sign_cancel (d : Drawing) (p : Point) (X : FoamCat P k C) (a : X.E) :
    d.dotSign p • MovieMove.Grid.dot d p X a = MovieMove.R10.dot X a := by
  rw [MovieMove.Grid.dot, smul_smul, drawing_dotSign_sq, one_smul]

/-- Scaling an event morphism twice by the same BHPW Morse sign recovers the unsigned cup, cap,
and saddle morphisms. -/
theorem grid_morse_sign_cancel (d : Drawing) (p : Point) (X : FoamCat P k C)
    {u v : X.E} (huv : u ≠ v) :
    d.morseSign p • MovieMove.Grid.cup d p X = X.circleCup ∧
      d.morseSign p • MovieMove.Grid.cap d p X = X.circleCap ∧
      d.morseSign p • MovieMove.Grid.saddle d p X huv = X.saddle huv := by
  simp only [MovieMove.Grid.cup, MovieMove.Grid.cap, MovieMove.Grid.saddle, smul_smul,
    drawing_morseSign_sq, one_smul, and_self]

end SignedFoamEvents

/-! #### 1.3 Simultaneous grid region sampling & contour reading -/

/-- A unit-square cell boundary encloses precisely its own cell. -/
theorem cellBoundary_inside_iff (p q : Point) :
    (cellBoundary p).inside q = decide (q = p) := by
  simp only [Outline.inside, cell_winding]
  split_ifs <;> simp_all

/-- Translating a unit-square cell boundary yields the cell boundary of the translated cell. -/
theorem cellBoundary_translate (p t : Point) :
    (cellBoundary p).translate t = cellBoundary (p + t) := by
  rcases p with ⟨x, y⟩
  rcases t with ⟨u, v⟩
  simp only [cellBoundary, Outline.translate, List.map_cons, List.map_nil, Prod.mk_add_mk,
    Outline.mk.injEq, List.cons.injEq, Prod.mk.injEq, and_true, true_and]
  omega

/-- The empty set of cells has identically zero region winding. -/
theorem regionWinding_empty (q : Point) : regionWinding ∅ q = 0 := by
  simp [regionWinding]

/-- A singleton cell set has region winding equal to the indicator of that cell. -/
theorem regionWinding_singleton (p q : Point) :
    regionWinding {p} q = if q = p then 1 else 0 := by
  simp [regionWinding, cell_winding]

/-- Region winding is additive on disjoint finite cell collections. -/
theorem regionWinding_union_of_disjoint {s t : Finset Point} (h : Disjoint s t) (q : Point) :
    regionWinding (s ∪ t) q = regionWinding s q + regionWinding t q := by
  simp only [regionWinding, Finset.sum_union h]

/-- Nonzero region winding coincides with cell membership. -/
theorem regionWinding_ne_zero_iff (cells : Finset Point) (q : Point) :
    regionWinding cells q ≠ 0 ↔ q ∈ cells := by
  rw [regionWinding_eq]
  split_ifs with h <;> simp [h]

/-- Region winding takes values in `{0, 1}`. -/
theorem regionWinding_zero_or_one (cells : Finset Point) (q : Point) :
    regionWinding cells q = 0 ∨ regionWinding cells q = 1 := by
  rw [regionWinding_eq]
  split_ifs
  · exact Or.inr rfl
  · exact Or.inl rfl

/-- Region winding is invariant under simultaneous lattice translation of cells and probe. -/
theorem regionWinding_translate (cells : Finset Point) (t q : Point) :
    regionWinding (cells.image (· + t)) (q + t) = regionWinding cells q := by
  rw [regionWinding_eq, regionWinding_eq]
  have hmem : q + t ∈ cells.image (· + t) ↔ q ∈ cells := by
    simp
  simp only [hmem]

/-- Smaller compact regions occupy a subset of grid cells at any mesh size `δ > 0`. -/
theorem occupied_mono {K₁ K₂ : Set ℂ} (hK₁ : IsCompact K₁) (hK₂ : IsCompact K₂)
    (hsub : K₁ ⊆ K₂) {δ : ℝ} (hδ : 0 < δ) :
    occupied hK₁ hδ ⊆ occupied hK₂ hδ := by
  intro q hq
  simp only [occupied, Set.Finite.mem_toFinset, TauCeti.Contour.mem_gridIndices] at hq ⊢
  obtain ⟨z, hzq, hzK⟩ := hq
  exact ⟨z, hzq, hsub hzK⟩

/-- The cells occupied by a union of two compact sets equal the union of their occupied cells. -/
theorem occupied_union {K₁ K₂ : Set ℂ} (hK₁ : IsCompact K₁) (hK₂ : IsCompact K₂)
    {δ : ℝ} (hδ : 0 < δ) :
    occupied (hK₁.union hK₂) hδ = occupied hK₁ hδ ∪ occupied hK₂ hδ := by
  ext q
  simp only [occupied, Finset.mem_union, Set.Finite.mem_toFinset, TauCeti.Contour.mem_gridIndices]
  constructor
  · rintro ⟨z, hzq, hz₁ | hz₂⟩
    · exact Or.inl ⟨z, hzq, hz₁⟩
    · exact Or.inr ⟨z, hzq, hz₂⟩
  · rintro (⟨z, hzq, hz⟩ | ⟨z, hzq, hz⟩)
    · exact ⟨z, hzq, Or.inl hz⟩
    · exact ⟨z, hzq, Or.inr hz⟩

/-- Pointwise agreement of containment predicates preserves `markedLoop`. -/
theorem markedLoop_congr {ι μ : Type*} {inside inside' : ι → μ → Bool}
    (h : ∀ i j, inside i j = inside' i j) (blue : List ι) (red : List (ι × μ))
    (p : μ) (r : ι × μ) :
    markedLoop inside blue red p r = markedLoop inside' blue red p r := by
  have heq : inside = inside' := funext fun i => funext fun j => h i j
  rw [heq]

/-- Pointwise agreement of containment predicates preserves `markedRead`. -/
theorem markedRead_congr {ι μ : Type*} {inside inside' : ι → μ → Bool}
    (h : ∀ i j, inside i j = inside' i j) (blue : List ι) (red : List (ι × μ)) (p : μ) :
    markedRead inside blue red p = markedRead inside' blue red p := by
  have heq : inside = inside' := funext fun i => funext fun j => h i j
  rw [heq]

/-- Pointwise agreement of containment predicates preserves `markedEdge`. -/
theorem markedEdge_congr {ι μ : Type*} {inside inside' : ι → μ → Bool}
    (h : ∀ i j, inside i j = inside' i j) (blue : List ι) (active : ι × μ)
    (passive : List (ι × μ)) (p : μ) :
    markedEdge inside blue active passive p = markedEdge inside' blue active passive p := by
  have heq : inside = inside' := funext fun i => funext fun j => h i j
  rw [heq]

/-- Both signs produced by `markedRead` square to `1`. -/
theorem markedRead_sq {ι μ : Type*} (inside : ι → μ → Bool) (blue : List ι)
    (red : List (ι × μ)) (p : μ) :
    (markedRead inside blue red p).1 * (markedRead inside blue red p).1 = 1 ∧
      (markedRead inside blue red p).2 * (markedRead inside blue red p).2 = 1 := by
  simp only [markedRead, ← pow_add, ← two_mul, pow_mul]
  norm_num

private theorem foldr_xor_perm {ι : Type*} (f : ι → Bool) {l₁ l₂ : List ι} (h : l₁.Perm l₂) :
    l₁.foldr (fun i rest => f i ^^ rest) false = l₂.foldr (fun i rest => f i ^^ rest) false := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp only [List.foldr_cons, ih]
  | swap x y l => simp only [List.foldr_cons, Bool.xor_left_comm]
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Abstract sampled `markedRead` is invariant under arbitrary permutations of blue and red
contour lists. -/
theorem markedRead_perm {ι μ : Type*} (inside : ι → μ → Bool)
    {blue blue' : List ι} {red red' : List (ι × μ)}
    (hb : blue.Perm blue') (hr : red.Perm red') (p : μ) :
    markedRead inside blue red p = markedRead inside blue' red' p := by
  have hloop : ∀ r, markedLoop inside blue red p r = markedLoop inside blue' red' p r := fun r => by
    unfold markedLoop
    dsimp only
    rw [foldr_xor_perm (fun i => inside i p) hb, foldr_xor_perm (fun i => inside i r.2) hb,
      foldr_xor_perm (fun i => inside i r.2) (hr.map Prod.fst)]
  unfold markedRead
  refine Prod.ext (congrArg ((-1 : ℤ) ^ ·) (hr.countP_eq _)) (congrArg ((-1 : ℤ) ^ ·) ?_)
  have hpred : (fun r : ι × μ => inside r.1 p && (markedLoop inside blue red p r).contributes) =
      (fun r : ι × μ => inside r.1 p && (markedLoop inside blue' red' p r).contributes) := by
    funext r
    rw [hloop r]
  rw [hpred]
  exact hr.countP_eq _

/-- Translating a completed rectilinear drawing leaves both `markedRead` and `markedEdge`
invariant when evaluated on the translated contours and probe. -/
theorem markedRead_drawing_translate (d : Drawing) (t p : Point) :
    markedRead Outline.inside (d.translate t).blue
        ((d.translate t).red.map fun r => (r.outline, r.sample)) (p + t) =
      markedRead Outline.inside d.blue (d.red.map fun r => (r.outline, r.sample)) p := by
  rw [markedRead_drawing, markedRead_drawing]
  exact Prod.ext (d.signs_translate t p).1 (d.signs_translate t p).2

/-- Translating a completed rectilinear pocket leaves `markedEdge` invariant. -/
theorem markedEdge_drawing_translate (blue : List Outline) (active : Red) (passive : List Red)
    (t p : Point) :
    markedEdge Outline.inside (blue.map (·.translate t))
        ((active.translate t).outline, (active.translate t).sample)
        ((passive.map (·.translate t)).map fun r => (r.outline, r.sample)) (p + t) =
      markedEdge Outline.inside blue (active.outline, active.sample)
        (passive.map fun r => (r.outline, r.sample)) p := by
  rw [markedEdge_drawing, markedEdge_drawing]
  exact edge_translate_data blue active passive t p

/-- Along a transverse bracket crossing the boundary of a compact face, the selected horizontal
mesh edge jumps from `regionWinding = 0` on the south cell to `regionWinding = 1` on the north
cell. -/
theorem marked_boundary_edge_winding {K : Set ℂ} (compact : IsCompact K) (x lo hi : ℝ)
    (order : lo ≤ hi) (outside : (⟨x, lo⟩ : ℂ) ∉ K) (inside : (⟨x, hi⟩ : ℂ) ∈ K) :
    ∀ᶠ δ in 𝓝[>] 0, ∀ hδ : 0 < δ, ∃ j : ℤ,
      regionWinding (occupied compact hδ) (⌊x / δ⌋, j) = 0 ∧
        regionWinding (occupied compact hδ) (⌊x / δ⌋, j + 1) = 1 := by
  filter_upwards [marked_boundary_edge compact x lo hi order outside inside] with δ h hδ
  obtain ⟨j, _, _, hsouth, hnorth, _, _⟩ := h hδ
  exact ⟨j, by simp [regionWinding_eq, hsouth], by simp [regionWinding_eq, hnorth]⟩

/-- Transporting finitely many compact faces and marked probes along a local planar chart
`e : OpenPartialHomeomorph ℂ ℂ` preserves all simultaneous `markedRead` and `markedEdge` signs on
every sufficiently fine mesh. -/
theorem common_mesh_chart_signs {ι μ : Type*} [Finite ι] [Finite μ]
    (e : OpenPartialHomeomorph ℂ ℂ) (K : ι → Set ℂ)
    (compact : ∀ i, IsCompact (K i)) (covered : ∀ i, K i ⊆ e.source)
    (z : μ → ℂ) (marks : ∀ j, z j ∈ e.source) :
    ∀ᶠ δ in 𝓝[>] 0, ∀ hδ : 0 < δ, ∀ q q' : μ → Point,
      (∀ j, z j ∈ TauCeti.Contour.gridSquare δ (q j)) →
      (∀ j, e (z j) ∈ TauCeti.Contour.gridSquare δ (q' j)) →
      let src i j := decide (regionWinding (occupied (compact i) hδ) (q j) ≠ 0)
      let dst i j := decide (regionWinding (occupied
        ((compact i).image_of_continuousOn (e.continuousOn.mono (covered i))) hδ) (q' j) ≠ 0)
      ∀ blue red active p,
        markedRead src blue red p = markedRead dst blue red p ∧
          markedEdge src blue active red p = markedEdge dst blue active red p := by
  filter_upwards [common_mesh_chart e K compact covered z marks] with δ h hδ q q' hq hq'
  have hpred : ∀ i j,
      decide (regionWinding (occupied (compact i) hδ) (q j) ≠ 0) =
      decide (regionWinding (occupied
        ((compact i).image_of_continuousOn (e.continuousOn.mono (covered i))) hδ) (q' j) ≠ 0) :=
    fun i j => congrArg (fun n : ℤ => decide (n ≠ 0)) (h hδ i j (q j) (q' j) (hq j) (hq' j))
  dsimp only
  intro blue red active p
  exact ⟨markedRead_congr hpred blue red p, markedEdge_congr hpred blue active red p⟩

/-- Unified package for a completed rectilinear BHPW slice combining `GridWinding`,
`GridEventSigns`, and `GridRegionSampling`. -/
structure GridBhpwSamplingPackage where
  /-- The completed rectilinear slice of blue and marked red contours. -/
  drawing : Drawing
  /-- The event probe cell. -/
  probe : Point
  /-- Translation invariance of both plain BHPW signs. -/
  signs_translate : ∀ t : Point,
    (drawing.translate t).dotSign (probe + t) = drawing.dotSign probe ∧
      (drawing.translate t).morseSign (probe + t) = drawing.morseSign probe
  /-- Permutation invariance of both plain BHPW signs. -/
  signs_perm : ∀ {blue' : List Outline} {red' : List Red},
    drawing.blue.Perm blue' → drawing.red.Perm red' →
    drawing.dotSign probe = (Drawing.mk blue' red').dotSign probe ∧
      drawing.morseSign probe = (Drawing.mk blue' red').morseSign probe
  /-- Agreement between the abstract sampled `markedRead` and the concrete drawing signs. -/
  markedRead_eq :
    markedRead Outline.inside drawing.blue
      (drawing.red.map fun r => (r.outline, r.sample)) probe =
      (drawing.dotSign probe, drawing.morseSign probe)
  /-- Both BHPW signs are `±1` units (square to `1`). -/
  signs_sq :
    drawing.dotSign probe * drawing.dotSign probe = 1 ∧
      drawing.morseSign probe * drawing.morseSign probe = 1

/-- Canonical instantiation of `GridBhpwSamplingPackage` for any rectilinear drawing and probe. -/
def GridBhpwSamplingPackage.ofDrawing (d : Drawing) (p : Point) : GridBhpwSamplingPackage where
  drawing := d
  probe := p
  signs_translate t := d.signs_translate t p
  signs_perm hb hr := drawing_signs_perm hb hr p
  markedRead_eq := markedRead_drawing d p
  signs_sq := ⟨drawing_dotSign_sq d p, drawing_morseSign_sq d p⟩

end GridWindingAndSampling

/-!
### Section 2: Disk Motion Readings, Transported Disk Clips, R3 Placed Blocks & Signed R3 Events
-/

section DiskMotionAndR3

variable {k R : Type} [CommRing k] [CommRing R] [Algebra k R] [Invertible (2 : R)]
  {P : Pigments R}

/-! #### 2.1 Disk motion reading calculus and Lee transport squares -/

section ReadingCalculus

variable {Event : {E : Type} → Diagram P k E → Diagram P k E → Type*}
  (readEvent : ∀ {E : Type} {D D' : Diagram P k E},
    Event D D' → Cx.HEquiv D.complex D'.complex)

/-- Evaluating the inverse of a concatenated disk motion reading reverses composition order. -/
theorem diskMotion_equiv_inv_then {E : Type} {D D' D'' : Diagram P k E}
    (m : DiskMotionReading Event D D') (n : DiskMotionReading Event D' D'') :
    ((m.then n).equiv readEvent).inv = (n.equiv readEvent).inv ≫ (m.equiv readEvent).inv := rfl

/-- Evaluating the inverse of a contextual disk motion applies the context functor to the
inverse. -/
theorem diskMotion_equiv_inv_inContext {E E' : Type} (H : DiagramContext P k E E')
    {D D' : Diagram P k E} (m : DiskMotionReading Event D D') :
    ((m.inContext H).equiv readEvent).inv = H.map (m.equiv readEvent).inv := rfl

/-- Evaluating a recut step recovers the forward recut isomorphism. -/
theorem diskMotion_equiv_hom_recut {E : Type} {D D' : Diagram P k E} (r : MovieTool.Recut D D') :
    ((DiskMotionReading.recut (Event := Event) r).equiv readEvent).hom = r.iso.hom := rfl

/-- Evaluating a recut step's inverse recovers the inverse recut isomorphism. -/
theorem diskMotion_equiv_inv_recut {E : Type} {D D' : Diagram P k E} (r : MovieTool.Recut D D') :
    ((DiskMotionReading.recut (Event := Event) r).equiv readEvent).inv = r.iso.inv := rfl

/-- Concatenation of disk motion readings is strictly associative on evaluated forward maps. -/
theorem diskMotion_equiv_hom_then_assoc {E : Type} {D₀ D₁ D₂ D₃ : Diagram P k E}
    (m₁ : DiskMotionReading Event D₀ D₁) (m₂ : DiskMotionReading Event D₁ D₂)
    (m₃ : DiskMotionReading Event D₂ D₃) :
    (((m₁.then m₂).then m₃).equiv readEvent).hom =
      ((m₁.then (m₂.then m₃)).equiv readEvent).hom := by
  simp only [DiskMotionReading.equiv_hom_then, Category.assoc]

/-- Concatenation of disk motion readings is strictly associative on evaluated inverse maps. -/
theorem diskMotion_equiv_inv_then_assoc {E : Type} {D₀ D₁ D₂ D₃ : Diagram P k E}
    (m₁ : DiskMotionReading Event D₀ D₁) (m₂ : DiskMotionReading Event D₁ D₂)
    (m₃ : DiskMotionReading Event D₂ D₃) :
    (((m₁.then m₂).then m₃).equiv readEvent).inv =
      ((m₁.then (m₂.then m₃)).equiv readEvent).inv := by
  simp only [diskMotion_equiv_inv_then, Category.assoc]

/-- Context placement distributes strictly over disk motion concatenation on forward maps. -/
theorem diskMotion_equiv_hom_inContext_then {E E' : Type} (H : DiagramContext P k E E')
    {D₀ D₁ D₂ : Diagram P k E}
    (m₁ : DiskMotionReading Event D₀ D₁) (m₂ : DiskMotionReading Event D₁ D₂) :
    (((m₁.then m₂).inContext H).equiv readEvent).hom =
      (((m₁.inContext H).then (m₂.inContext H)).equiv readEvent).hom := by
  simp only [DiskMotionReading.equiv_hom_inContext, DiskMotionReading.equiv_hom_then,
    DiagramContext.map_comp]

/-- Context placement distributes strictly over disk motion concatenation on inverse maps. -/
theorem diskMotion_equiv_inv_inContext_then {E E' : Type} (H : DiagramContext P k E E')
    {D₀ D₁ D₂ : Diagram P k E}
    (m₁ : DiskMotionReading Event D₀ D₁) (m₂ : DiskMotionReading Event D₁ D₂) :
    (((m₁.then m₂).inContext H).equiv readEvent).inv =
      (((m₁.inContext H).then (m₂.inContext H)).equiv readEvent).inv := by
  simp only [diskMotion_equiv_inv_inContext, diskMotion_equiv_inv_then, DiagramContext.map_comp]

/-- Agreement of two local signed evaluators on forward maps implies homotopy agreement of their
evaluated inverses across every disk motion reading. -/
theorem diskMotion_equiv_homotopic_inv
    (readEvent' : ∀ {E : Type} {D D' : Diagram P k E},
      Event D D' → Cx.HEquiv D.complex D'.complex)
    (agree : ∀ {E : Type} {D D' : Diagram P k E} (e : Event D D'),
      Cx.Homotopic (readEvent e).hom (readEvent' e).hom)
    {E : Type} {D D' : Diagram P k E} (m : DiskMotionReading Event D D') :
    Cx.Homotopic (m.equiv readEvent).inv (m.equiv readEvent').inv :=
  Cx.HEquiv.inv_homotopic (m.equiv readEvent) (m.equiv readEvent')
    (DiskMotionReading.equiv_homotopic readEvent readEvent' agree m)

/-- Endpoint transport commutes with sequential concatenation of disk motion readings. -/
theorem diskMotion_atEndpoints_then_hom {E : Type} {D₀ D₁ D₂ : Diagram P k E}
    (m₁ : DiskMotionReading Event D₀ D₁) (m₂ : DiskMotionReading Event D₁ D₂)
    {K₀ K₁ K₂ : Cx (FoamCat P k E)}
    (h₀ : D₀.complex = K₀) (h₁ : D₁.complex = K₁) (h₂ : D₂.complex = K₂) :
    ((m₁.then m₂).atEndpoints readEvent h₀ h₂).hom =
      (m₁.atEndpoints readEvent h₀ h₁).hom ≫ (m₂.atEndpoints readEvent h₁ h₂).hom := by
  subst h₀ h₁ h₂
  rfl

/-- Endpoint transport preserves homotopy agreement when changing the local signed evaluator. -/
theorem diskMotion_atEndpoints_homotopic
    (readEvent' : ∀ {E : Type} {D D' : Diagram P k E},
      Event D D' → Cx.HEquiv D.complex D'.complex)
    (agree : ∀ {E : Type} {D D' : Diagram P k E} (e : Event D D'),
      Cx.Homotopic (readEvent e).hom (readEvent' e).hom)
    {E : Type} {D D' : Diagram P k E} (m : DiskMotionReading Event D D')
    {K L : Cx (FoamCat P k E)} (hK : D.complex = K) (hL : D'.complex = L) :
    Cx.Homotopic (m.atEndpoints readEvent hK hL).hom (m.atEndpoints readEvent' hK hL).hom := by
  subst hK hL
  exact DiskMotionReading.equiv_homotopic readEvent readEvent' agree m

section LeeSquares

variable {S : Type} [CommRing S] [Algebra k S] [Invertible (2 : S)] (φ : R →ₐ[k] S)

local notation "Lee[" φ "]" => Cx.map (FoamCat.readSpecialization P φ)

/-- The identity recut square for any filling arrow commutes strictly up to homotopy. -/
theorem leeSquare_id_recut {E : Type} {D₀ D₀' : Diagram P k E}
    (f : Lee[φ].obj D₀.complex ⟶ Lee[φ].obj D₀'.complex) :
    DiskMotionReading.LeeSquare readEvent φ
      (.recut (MovieTool.Recut.identity D₀))
      (.recut (MovieTool.Recut.identity D₀')) f f := by
  change Cx.Homotopic (Lee[φ].map (𝟙 D₀.complex) ≫ f) (f ≫ Lee[φ].map (𝟙 D₀'.complex))
  exact Cx.Homotopic.of_eq <|
    ((congrArg (· ≫ f) (Lee[φ].map_id D₀.complex)).trans (Category.id_comp _)).trans
      (((congrArg (f ≫ ·) (Lee[φ].map_id D₀'.complex)).trans (Category.comp_id _)).symm)

/-- Every motion reading forms a self-Lee-square with identity vertical maps. -/
theorem leeSquare_self_id {E : Type} {D₀ D₁ : Diagram P k E}
    (m : DiskMotionReading Event D₀ D₁) :
    DiskMotionReading.LeeSquare readEvent φ m m
      (𝟙 (Lee[φ].obj D₀.complex)) (𝟙 (Lee[φ].obj D₁.complex)) := by
  unfold DiskMotionReading.LeeSquare
  exact Cx.Homotopic.of_eq ((Category.comp_id _).trans (Category.id_comp _).symm)

/-- Replacing the start and end vertical maps by homotopic maps preserves a `LeeSquare`. -/
theorem leeSquare_of_homotopic_vertical {E : Type} {D₀ D₁ D₀' D₁' : Diagram P k E}
    {left : DiskMotionReading Event D₀ D₁} {right : DiskMotionReading Event D₀' D₁'}
    {f₀ g₀ : Lee[φ].obj D₀.complex ⟶ Lee[φ].obj D₀'.complex}
    {f₁ g₁ : Lee[φ].obj D₁.complex ⟶ Lee[φ].obj D₁'.complex}
    (hsq : DiskMotionReading.LeeSquare readEvent φ left right f₀ f₁)
    (h₀ : Cx.Homotopic f₀ g₀) (h₁ : Cx.Homotopic f₁ g₁) :
    DiskMotionReading.LeeSquare readEvent φ left right g₀ g₁ :=
  (h₁.symm.comp_right _).trans (hsq.trans (h₀.comp_left _))

/-- Vertical pasting of two `LeeSquare`s along a common middle motion reading. -/
theorem leeSquare_vertical_comp {E : Type}
    {D₀ D₁ D₀' D₁' D₀'' D₁'' : Diagram P k E}
    {m₀ : DiskMotionReading Event D₀ D₁}
    {m₁ : DiskMotionReading Event D₀' D₁'}
    {m₂ : DiskMotionReading Event D₀'' D₁''}
    {f₀ : Lee[φ].obj D₀.complex ⟶ Lee[φ].obj D₀'.complex}
    {f₁ : Lee[φ].obj D₁.complex ⟶ Lee[φ].obj D₁'.complex}
    {g₀ : Lee[φ].obj D₀'.complex ⟶ Lee[φ].obj D₀''.complex}
    {g₁ : Lee[φ].obj D₁'.complex ⟶ Lee[φ].obj D₁''.complex}
    (h₁ : DiskMotionReading.LeeSquare readEvent φ m₀ m₁ f₀ f₁)
    (h₂ : DiskMotionReading.LeeSquare readEvent φ m₁ m₂ g₀ g₁) :
    DiskMotionReading.LeeSquare readEvent φ m₀ m₂ (f₀ ≫ g₀) (f₁ ≫ g₁) := by
  change Cx.Homotopic (Lee[φ].map (m₀.equiv readEvent).hom ≫ (f₁ ≫ g₁))
    ((f₀ ≫ g₀) ≫ Lee[φ].map (m₂.equiv readEvent).hom)
  have step1 : Cx.Homotopic (Lee[φ].map (m₀.equiv readEvent).hom ≫ (f₁ ≫ g₁))
      ((f₀ ≫ Lee[φ].map (m₁.equiv readEvent).hom) ≫ g₁) :=
    (Cx.Homotopic.of_eq (Category.assoc _ _ _).symm).trans (h₁.comp_left g₁)
  have step2 : Cx.Homotopic ((f₀ ≫ Lee[φ].map (m₁.equiv readEvent).hom) ≫ g₁)
      ((f₀ ≫ g₀) ≫ Lee[φ].map (m₂.equiv readEvent).hom) :=
    (Cx.Homotopic.of_eq (Category.assoc _ _ _)).trans
      ((h₂.comp_right f₀).trans (Cx.Homotopic.of_eq (Category.assoc _ _ _).symm))
  exact step1.trans step2

/-- Replacing the local signed evaluator by a homotopic evaluator preserves every `LeeSquare`. -/
theorem leeSquare_change_evaluator
    (readEvent' : ∀ {E : Type} {D D' : Diagram P k E},
      Event D D' → Cx.HEquiv D.complex D'.complex)
    (agree : ∀ {E : Type} {D D' : Diagram P k E} (e : Event D D'),
      Cx.Homotopic (readEvent e).hom (readEvent' e).hom)
    {E : Type} {D₀ D₁ D₀' D₁' : Diagram P k E}
    {left : DiskMotionReading Event D₀ D₁} {right : DiskMotionReading Event D₀' D₁'}
    {atStart : Lee[φ].obj D₀.complex ⟶ Lee[φ].obj D₀'.complex}
    {atEnd : Lee[φ].obj D₁.complex ⟶ Lee[φ].obj D₁'.complex}
    (hsq : DiskMotionReading.LeeSquare readEvent φ left right atStart atEnd) :
    DiskMotionReading.LeeSquare readEvent' φ left right atStart atEnd := by
  have hL := (Cx.Homotopic.map (F := FoamCat.readSpecialization P φ)
    (DiskMotionReading.equiv_homotopic readEvent readEvent' agree left)).symm
  have hR := Cx.Homotopic.map (F := FoamCat.readSpecialization P φ)
    (DiskMotionReading.equiv_homotopic readEvent readEvent' agree right)
  exact (hL.comp_left atEnd).trans (hsq.trans (hR.comp_right atStart))

/-- Concatenated `clipComposite` readings satisfy `equiv.hom` recursion at each step. -/
theorem clipComposite_equiv_hom_succ {E : Type} (D : ℕ → Diagram P k E)
    (clips : ∀ i, DiskMotionReading Event (D i) (D (i + 1))) (n : ℕ) :
    ((DiskMotionReading.clipComposite D clips (n + 1)).equiv readEvent).hom =
      ((DiskMotionReading.clipComposite D clips n).equiv readEvent).hom ≫
        ((clips n).equiv readEvent).hom := rfl

/-- Placing a `clipComposite` reading inside a context agrees on evaluated forward maps with
composing the individually placed clips. -/
theorem clipComposite_inContext_equiv_hom {E E' : Type} (H : DiagramContext P k E E')
    (D : ℕ → Diagram P k E) (clips : ∀ i, DiskMotionReading Event (D i) (D (i + 1))) :
    ∀ n : ℕ,
      (((DiskMotionReading.clipComposite D clips n).inContext H).equiv readEvent).hom =
        ((DiskMotionReading.clipComposite (fun i => H.plug (D i))
          (fun i => (clips i).inContext H) n).equiv readEvent).hom
  | 0 => by
    change H.map (𝟙 (D 0).complex) = 𝟙 (H.plug (D 0)).complex
    exact H.map_id (D 0)
  | n + 1 => by
    rw [DiskMotionReading.clipComposite, diskMotion_equiv_hom_inContext_then,
      DiskMotionReading.equiv_hom_then, clipComposite_inContext_equiv_hom H D clips n]
    rfl

/-- Changing the signed evaluator preserves homotopy class of every `clipComposite`. -/
theorem clipComposite_homotopic
    (readEvent' : ∀ {E : Type} {D D' : Diagram P k E},
      Event D D' → Cx.HEquiv D.complex D'.complex)
    (agree : ∀ {E : Type} {D D' : Diagram P k E} (e : Event D D'),
      Cx.Homotopic (readEvent e).hom (readEvent' e).hom)
    {E : Type} (D : ℕ → Diagram P k E)
    (clips : ∀ i, DiskMotionReading Event (D i) (D (i + 1))) (n : ℕ) :
    Cx.Homotopic ((DiskMotionReading.clipComposite D clips n).equiv readEvent).hom
      ((DiskMotionReading.clipComposite D clips n).equiv readEvent').hom :=
  DiskMotionReading.equiv_homotopic readEvent readEvent' agree _

end LeeSquares

end ReadingCalculus

/-! #### 2.2 Ambient transported disk clips & rounded-clip pasting -/

section AmbientTransportedClips

open scoped Manifold ContDiff

/-- Moving a transported filling by the zero-length time increment at `a` leaves it unchanged. -/
theorem fillingAt_move_self {X : ClosedSmooth4} {H : FramedLink → Type} {o : X.Orientation}
    {c : SurfaceData X} (F : ExoticS4.Filling H X o c)
    (Φ : TauCeti.Diffeotopy (𝓡 4) ∞ X) (a : unitInterval) :
    ExoticS4.Movie.move (ExoticS4.Movie.fillingAt F Φ a)
      (ExoticS4.Movie.timeIncrement Φ a a) = ExoticS4.Movie.fillingAt F Φ a :=
  ExoticS4.Movie.move_fillingAt_increment F Φ a a

/-- Two consecutive time increments compose on `fillingAt` to transport directly from `a` to `c`. -/
theorem fillingAt_increment_trans {X : ClosedSmooth4} {H : FramedLink → Type} {o : X.Orientation}
    {c : SurfaceData X} (F : ExoticS4.Filling H X o c)
    (Φ : TauCeti.Diffeotopy (𝓡 4) ∞ X) (a b d : unitInterval) :
    ExoticS4.Movie.move
        (ExoticS4.Movie.move (ExoticS4.Movie.fillingAt F Φ a)
          (ExoticS4.Movie.timeIncrement Φ a b))
        (ExoticS4.Movie.timeIncrement Φ b d) =
      ExoticS4.Movie.fillingAt F Φ d := by
  rw [ExoticS4.Movie.move_fillingAt_increment, ExoticS4.Movie.move_fillingAt_increment]

/-- Every finite time subdivision carries a sign-one `SignedIsotopy` on each clip and
end-to-end from `F` to `move F Φ`. -/
theorem fillingAt_subdivision_signed_chain {X : ClosedSmooth4} {o : X.Orientation}
    {c : SurfaceData X} (A : LasagnaAlgebra k)
    (F : ExoticS4.Filling A.H X o c) (Φ : TauCeti.Diffeotopy (𝓡 4) ∞ X)
    (N : ℕ) (τ : ℕ → unitInterval) (h0 : τ 0 = 0) (hN : τ N = 1) :
    (∀ i < N, (ExoticS4.Movie.fillingAt F Φ (τ i)).SignedIsotopy A.grade
        (ExoticS4.Movie.fillingAt F Φ (τ (i + 1))) 1) ∧
      F.SignedIsotopy A.grade (ExoticS4.Movie.move F Φ) 1 := by
  refine ⟨fun i _ => ExoticS4.Movie.fillingAt_signed_increment A F Φ (τ i) (τ (i + 1)), ?_⟩
  have h := ExoticS4.Movie.fillingAt_signed_increment A F Φ (τ 0) (τ N)
  simpa only [h0, hN, ExoticS4.Movie.fillingAt_zero, ExoticS4.Movie.fillingAt_one] using h

universe w

/-- End-to-end Lee comparison square obtained by pasting `N` rounded transported disk clips
along a time subdivision `τ` of an ambient diffeotopy `Φ`. -/
theorem leeSquare_clipComposite_of_rounded {RLee : Type} [CommRing RLee] [Algebra k RLee]
    [Invertible (2 : RLee)] {E : Type}
    {Event : {E' : Type} → Diagram P k E' → Diagram P k E' → Type*}
    (readEvent : ∀ {E' : Type} {D D' : Diagram P k E'},
      Event D D' → Cx.HEquiv D.complex D'.complex)
    (φ : R →ₐ[k] RLee)
    {X : ClosedSmooth4} {H : FramedLink → Type} {o : X.Orientation}
    {c : SurfaceData X} {S : ExoticS4.Movie.Syntax.{0, w} (ExoticS4.Filling H X o c)}
    {ι : Type w} {B : ι → ExoticS4.Movie.BallReadingContext S}
    (atlas : ExoticS4.Movie.BallMovieAtlas B)
    (F : ExoticS4.Filling H X o c) (Φ : TauCeti.Diffeotopy (𝓡 4) ∞ X)
    (N : ℕ) (τ : ℕ → unitInterval)
    (D D' : ℕ → Diagram P k E)
    (left : ∀ i, DiskMotionReading Event (D i) (D (i + 1)))
    (right : ∀ i, DiskMotionReading Event (D' i) (D' (i + 1)))
    (filling : ∀ i, (Cx.map (FoamCat.readSpecialization P φ)).obj (D i).complex ⟶
      (Cx.map (FoamCat.readSpecialization P φ)).obj (D' i).complex)
    (eval : ∀ i, ExoticS4.Movie.SignedBallEvaluator S
      ((Cx.map (FoamCat.readSpecialization P φ)).obj (D i).complex)
      ((Cx.map (FoamCat.readSpecialization P φ)).obj (D' (i + 1)).complex))
    (pres : ℕ → S.Presentation)
    (hrep : ∀ i ≤ N, S.represents (pres i) (ExoticS4.Movie.fillingAt F Φ (τ i)))
    (hL : ∀ i < N, Cx.Homotopic
      ((Cx.map (FoamCat.readSpecialization P φ)).map ((left i).equiv readEvent).hom ≫
        filling (i + 1))
      ((eval i).read (pres i)))
    (hR : ∀ i < N, Cx.Homotopic
      (filling i ≫ (Cx.map (FoamCat.readSpecialization P φ)).map ((right i).equiv readEvent).hom)
      ((eval i).read (pres (i + 1)))) :
    DiskMotionReading.LeeSquare readEvent φ
      (DiskMotionReading.clipComposite D left N)
      (DiskMotionReading.clipComposite D' right N) (filling 0) (filling N) :=
  DiskMotionReading.LeeSquare.clipComposite readEvent φ filling N fun i hi =>
    DiskMotionReading.LeeSquare.of_rounded_clip readEvent φ (eval i) atlas F Φ
      (τ i) (τ (i + 1)) (hrep i (Nat.le_of_lt hi)) (hrep (i + 1) hi) (hL i hi) (hR i hi)

end AmbientTransportedClips

/-! #### 2.3 R3 placed blocks, `ProductBlock` algebra, and `ContextGrading` bridge -/

section R3PlacedBlocksBridge

/-- Every identity morphism is a `ProductBlock`. -/
theorem productBlock_id {A : Type*} [Category A] (X : A) :
    ProductBlock (𝟙 X) :=
  ⟨rfl, rfl⟩

/-- Every `eqToHom` morphism is a `ProductBlock`. -/
theorem productBlock_eqToHom {A : Type*} [Category A] {X Y : A} (h : X = Y) :
    ProductBlock (eqToHom h) :=
  ⟨h, rfl⟩

/-- Composition of two `ProductBlock` morphisms is a `ProductBlock`. -/
theorem productBlock_comp {A : Type*} [Category A] {X Y Z : A}
    {f : X ⟶ Y} {g : Y ⟶ Z} (hf : ProductBlock f) (hg : ProductBlock g) :
    ProductBlock (f ≫ g) := by
  obtain ⟨rfl, rfl⟩ := hf
  obtain ⟨rfl, rfl⟩ := hg
  exact ⟨rfl, Category.id_comp _⟩

/-- On an endomorphism, `ProductBlock` characterizes the identity arrow exactly. -/
theorem productBlock_end_iff {A : Type*} [Category A] {X : A} (f : X ⟶ X) :
    ProductBlock f ↔ f = 𝟙 X := by
  constructor
  · rintro ⟨_, rfl⟩
    rfl
  · rintro rfl
    exact ⟨rfl, rfl⟩

/-- Explicit isomorphism translating `R3Placement.Spectators H` (from `R3PlacedBlocks`) to
`DiagramContext.SpectatorState H` (from `SweepAround/ContextGrading`). -/
def spectatorsEquivSpectatorState {C : Type} :
    {D : Type} → (H : DiagramContext P k C D) → Spectators H ≃ H.SpectatorState
  | _, .hole => Equiv.refl Unit
  | _, .left H E =>
      Equiv.prodCongr (spectatorsEquivSpectatorState H) (Equiv.refl E.complex.X.ι)
  | _, .right E H =>
      Equiv.prodCongr (Equiv.refl E.complex.X.ι) (spectatorsEquivSpectatorState H)
  | _, .reglue _ H => spectatorsEquivSpectatorState H
  | _, .close _ H => spectatorsEquivSpectatorState H

/-- Reading the hole state of `R3Placement.vertex H i s` via `ContextGrading.localState` recovers
the interior vertex `i` exactly. -/
theorem localState_vertex {C : Type} {X : Diagram P k C} :
    {D : Type} → (H : DiagramContext P k C D) → (i : X.complex.X.ι) → (s : Spectators H) →
      H.localState X (vertex H i s) = i
  | _, .hole, _, _ => rfl
  | _, .left H _, i, s => localState_vertex H i s.1
  | _, .right _ H, i, s => localState_vertex H i s.2
  | _, .reglue _ H, i, s => localState_vertex H i s
  | _, .close _ H, i, s => localState_vertex H i s

/-- Reading the spectator state of `R3Placement.vertex H i s` via `ContextGrading.spectatorState`
agrees with `spectatorsEquivSpectatorState H s`. -/
theorem spectatorState_vertex {C : Type} {X : Diagram P k C} :
    {D : Type} → (H : DiagramContext P k C D) → (i : X.complex.X.ι) → (s : Spectators H) →
      H.spectatorState X (vertex H i s) = spectatorsEquivSpectatorState H s
  | _, .hole, _, _ => rfl
  | _, .left H _, i, s => Prod.ext (spectatorState_vertex H i s.1) rfl
  | _, .right _ H, i, s => Prod.ext rfl (spectatorState_vertex H i s.2)
  | _, .reglue _ H, i, s => spectatorState_vertex H i s
  | _, .close _ H, i, s => spectatorState_vertex H i s

/-- The external MWW degree at `R3Placement.vertex H i s` equals `-X.complex.deg i`,
independent of the spectator resolution `s`. -/
theorem externalDegree_vertex {C : Type} {X : Diagram P k C} {D : Type}
    (H : DiagramContext P k C D) (i : X.complex.X.ι) (s : Spectators H) :
    H.externalDegree X (vertex H i s) = -X.complex.deg i := by
  simp only [DiagramContext.externalDegree, localState_vertex]

/-- The internal MWW degree at `R3Placement.vertex H i s` depends solely on the spectator
resolution `s`, independent of the interior diagram `X` and vertex `i`. -/
theorem internalDegree_vertex {C : Type} {X : Diagram P k C} {D : Type}
    (H : DiagramContext P k C D) (i : X.complex.X.ι) (s : Spectators H) :
    H.internalDegree X (vertex H i s) =
      -H.spectatorDegree (spectatorsEquivSpectatorState H s) := by
  simp only [DiagramContext.internalDegree, spectatorState_vertex]

/-- Total MWW degree splitting at an explicit placed vertex `vertex H i s`. -/
theorem degree_split_vertex {C : Type} {X : Diagram P k C} {D : Type}
    (H : DiagramContext P k C D) (i : X.complex.X.ι) (s : Spectators H) :
    -(H.plug X).complex.deg (vertex H i s) =
      -H.spectatorDegree (spectatorsEquivSpectatorState H s) + -X.complex.deg i := by
  rw [H.degree_split, internalDegree_vertex, externalDegree_vertex]

/-- Distinct spectator resolutions vanish on both forward and backward uniform R3 placed maps. -/
theorem uniform_blocks_distinct_spectators (b : Bool) {D : Type}
    (H : DiagramContext P k (Fin 3) D) {s t : Spectators H} (hne : s ≠ t) :
    (H.map (X := R3Input.leftSigned b b b) (Y := R3Input.rightSigned b b b)
        (braidEquiv b).hom).f
      (vertex (X := R3Input.leftSigned b b b) H (R3Input.leftOriented b b b) s)
      (vertex (X := R3Input.rightSigned b b b) H (R3Input.rightOriented b b b) t) = 0 ∧
    (H.map (X := R3Input.rightSigned b b b) (Y := R3Input.leftSigned b b b)
        (braidEquiv b).inv).f
      (vertex (X := R3Input.rightSigned b b b) H (R3Input.rightOriented b b b) s)
      (vertex (X := R3Input.leftSigned b b b) H (R3Input.leftOriented b b b) t) = 0 :=
  ⟨distinct_spectators (braidEquiv b).hom _ _ H s t hne,
    distinct_spectators (braidEquiv b).inv _ _ H s t hne⟩

/-- Uniform R3 placed maps preserve both internal and external MWW degrees in every exterior. -/
theorem uniform_braidEquiv_preserves_degrees (b : Bool) {D : Type}
    (H : DiagramContext P k (Fin 3) D) :
    Preserves (H.internalDegree (R3Input.leftSigned b b b))
      (H.internalDegree (R3Input.rightSigned b b b))
      (H.map (braidEquiv b).hom).f ∧
    Preserves (H.externalDegree (R3Input.leftSigned b b b))
      (H.externalDegree (R3Input.rightSigned b b b))
      (H.map (braidEquiv b).hom).f ∧
    Preserves (H.internalDegree (R3Input.rightSigned b b b))
      (H.internalDegree (R3Input.leftSigned b b b))
      (H.map (braidEquiv b).inv).f ∧
    Preserves (H.externalDegree (R3Input.rightSigned b b b))
      (H.externalDegree (R3Input.leftSigned b b b))
      (H.map (braidEquiv b).inv).f :=
  ⟨H.map_preserves_internal (braidEquiv b).hom,
    H.map_preserves_external (braidEquiv b).hom,
    H.map_preserves_internal (braidEquiv b).inv,
    H.map_preserves_external (braidEquiv b).inv⟩

end R3PlacedBlocksBridge

/-! #### 2.4 Signed braid R3 events embedded into `DiskMotionReading` -/

section SignedR3InDiskMotion

/-- The forward signed braid R3 event embedded as a single-event `DiskMotionReading`. -/
def r3ForwardReading (p q r : Bool) (h : R3Input.Compatible p q r) :
    DiskMotionReading (ReidemeisterEvent (P := P) (k := k))
      (R3Input.leftSigned p q r) (R3Input.rightSigned p q r) :=
  .event (r3SignedForward p q r h)

/-- The backward signed braid R3 event embedded as a single-event `DiskMotionReading`. -/
def r3BackwardReading (p q r : Bool) (h : R3Input.Compatible p q r) :
    DiskMotionReading (ReidemeisterEvent (P := P) (k := k))
      (R3Input.rightSigned p q r) (R3Input.leftSigned p q r) :=
  .event (r3SignedBackward p q r h)

/-- The left MM5 signed braid R3 round-trip reading inside `DiskMotionReading`. -/
def r3LeftRoundTripReading (p q r : Bool) (h : R3Input.Compatible p q r) :
    DiskMotionReading (ReidemeisterEvent (P := P) (k := k))
      (R3Input.leftSigned p q r) (R3Input.leftSigned p q r) :=
  (r3ForwardReading p q r h).then (r3BackwardReading p q r h)

/-- The right MM5 signed braid R3 round-trip reading inside `DiskMotionReading`. -/
def r3RightRoundTripReading (p q r : Bool) (h : R3Input.Compatible p q r) :
    DiskMotionReading (ReidemeisterEvent (P := P) (k := k))
      (R3Input.rightSigned p q r) (R3Input.rightSigned p q r) :=
  (r3BackwardReading p q r h).then (r3ForwardReading p q r h)

/-- Reversing `r3SignedBackward` recovers `r3SignedForward` strictly. -/
theorem r3SignedBackward_reverse (p q r : Bool) (h : R3Input.Compatible p q r) :
    (r3SignedBackward (P := P) (k := k) p q r h).reverse = r3SignedForward p q r h :=
  ReidemeisterEvent.reverse_reverse _

/-- Evaluating `r3LeftRoundTripReading` with `ReidemeisterEvent.timeEquiv` agrees on forward maps
with the shared movie `signedR3LeftRoundTrip` and is homotopic to the identity. -/
theorem r3LeftRoundTripReading_homotopic_id (p q r : Bool) (h : R3Input.Compatible p q r) :
    Cx.Homotopic
      ((r3LeftRoundTripReading (P := P) (k := k) p q r h).equiv
        (fun e => e.timeEquiv)).hom
      (𝟙 (R3Input.leftSigned p q r).complex) :=
  map_signedR3LeftRoundTrip p q r h

/-- Evaluating `r3RightRoundTripReading` with `ReidemeisterEvent.timeEquiv` is homotopic to the
identity on all six compatible sign patterns. -/
theorem r3RightRoundTripReading_homotopic_id (p q r : Bool) (h : R3Input.Compatible p q r) :
    Cx.Homotopic
      ((r3RightRoundTripReading (P := P) (k := k) p q r h).equiv
        (fun e => e.timeEquiv)).hom
      (𝟙 (R3Input.rightSigned p q r).complex) :=
  map_signedR3RightRoundTrip p q r h

/-- Placing either signed R3 round-trip reading in any presented exterior `H` yields a map
homotopic to the identity on `(H.plug _).complex`. -/
theorem r3RoundTripReadings_inContext_homotopic_id (p q r : Bool) (h : R3Input.Compatible p q r)
    {C : Type} (H : DiagramContext P k (Fin 3) C) :
    Cx.Homotopic
        (((r3LeftRoundTripReading (P := P) (k := k) p q r h).inContext H).equiv
          (fun e => e.timeEquiv)).hom
        (𝟙 (H.plug (R3Input.leftSigned p q r)).complex) ∧
      Cx.Homotopic
        (((r3RightRoundTripReading (P := P) (k := k) p q r h).inContext H).equiv
          (fun e => e.timeEquiv)).hom
        (𝟙 (H.plug (R3Input.rightSigned p q r)).complex) :=
  ⟨signedR3LeftRoundTrip_inContext p q r h H, signedR3RightRoundTrip_inContext p q r h H⟩

/-- Both signed R3 round-trip readings satisfy a `LeeSquare` against the identity recut in any
presented exterior and under any specialization `φ : R →ₐ[k] S`. -/
theorem r3LeftRoundTripReading_leeSquare_id {S : Type} [CommRing S] [Algebra k S]
    [Invertible (2 : S)] (φ : R →ₐ[k] S) (p q r : Bool) (h : R3Input.Compatible p q r)
    {C : Type} (H : DiagramContext P k (Fin 3) C) :
    DiskMotionReading.LeeSquare (fun e => e.timeEquiv) φ
      ((r3LeftRoundTripReading (P := P) (k := k) p q r h).inContext H)
      (.recut (MovieTool.Recut.identity (H.plug (R3Input.leftSigned p q r))))
      (𝟙 _) (𝟙 _) := by
  change Cx.Homotopic
    ((Cx.map (FoamCat.readSpecialization P φ)).map _ ≫ 𝟙 _)
    (𝟙 _ ≫ (Cx.map (FoamCat.readSpecialization P φ)).map (𝟙 _))
  have hm : Cx.Homotopic
      ((Cx.map (FoamCat.readSpecialization P φ)).map
        (((r3LeftRoundTripReading (P := P) (k := k) p q r h).inContext H).equiv
          (fun e => e.timeEquiv)).hom)
      ((Cx.map (FoamCat.readSpecialization P φ)).map
        (𝟙 (H.plug (R3Input.leftSigned p q r)).complex)) :=
    Cx.Homotopic.map (F := FoamCat.readSpecialization P φ)
      (signedR3LeftRoundTrip_inContext (P := P) (k := k) p q r h H)
  exact (Cx.Homotopic.of_eq (Category.comp_id _)).trans
    (hm.trans (Cx.Homotopic.of_eq (Category.id_comp _).symm))

/-- Every compatible triple of braid signs is one of the six explicit patterns (excluding
`(false, true, false)` and `(true, false, true)`). -/
theorem compatible_iff_six_patterns (p q r : Bool) :
    R3Input.Compatible p q r ↔
      (p, q, r) ≠ (false, true, false) ∧ (p, q, r) ≠ (true, false, true) := by
  cases p <;> cases q <;> cases r <;> decide

/-- For uniform signs `(b, b, b)`, the evaluated forward and backward events of `SignedR3Events`
match `R3Placement.braidEquiv b` identically. -/
theorem r3SignedForward_uniform_equiv (b : Bool) (h : R3Input.Compatible b b b) :
    (r3SignedForward (P := P) (k := k) b b b h).map = (braidEquiv b).hom ∧
      (r3SignedBackward (P := P) (k := k) b b b h).map = (braidEquiv b).inv := by
  cases b <;> exact ⟨rfl, rfl⟩

/-- Unified package bundling a compatible signed braid R3 pattern in an arbitrary exterior `H`,
connecting `DiskMotion`, `R3PlacedBlocks`, `SignedR3Events`, and `ContextGrading`. -/
structure DiskMotionR3PlacementPackage (P : Pigments R) (k : Type) [CommRing k] [Algebra k R]
    (D : Type) (H : DiagramContext P k (Fin 3) D) (b : Bool) where
  /-- Compatibility witness for the uniform triple `(b, b, b)`. -/
  compat : R3Input.Compatible b b b
  /-- The placed chain homotopy equivalence for the uniform signed braid R3 move. -/
  placedEquiv : Cx.HEquiv (H.plug (R3Input.leftSigned b b b)).complex
    (H.plug (R3Input.rightSigned b b b)).complex
  /-- Positive `+1` oriented normalization in both directions for all colorings. -/
  coeffs_one : ∀ σ : Fin 3 → Bool,
    R3Input.forwardCoefficient (r3SignedForward (P := P) (k := k) b b b compat).map σ = 1 ∧
      R3Input.backwardCoefficient (r3SignedBackward (P := P) (k := k) b b b compat).map σ = 1
  /-- Placed oriented diagonal blocks are `ProductBlock`s at every spectator resolution `s`. -/
  diagonal_blocks : ∀ s : Spectators H,
    ProductBlock ((H.map (X := R3Input.leftSigned b b b) (Y := R3Input.rightSigned b b b)
        (braidEquiv b).hom).f
      (vertex (X := R3Input.leftSigned b b b) H (R3Input.leftOriented b b b) s)
      (vertex (X := R3Input.rightSigned b b b) H (R3Input.rightOriented b b b) s)) ∧
    ProductBlock ((H.map (X := R3Input.rightSigned b b b) (Y := R3Input.leftSigned b b b)
        (braidEquiv b).inv).f
      (vertex (X := R3Input.rightSigned b b b) H (R3Input.rightOriented b b b) s)
      (vertex (X := R3Input.leftSigned b b b) H (R3Input.leftOriented b b b) s))
  /-- Off-diagonal distinct spectator entries vanish identically. -/
  off_diagonal_zero : ∀ {s t : Spectators H}, s ≠ t →
    (H.map (X := R3Input.leftSigned b b b) (Y := R3Input.rightSigned b b b)
        (braidEquiv b).hom).f
      (vertex (X := R3Input.leftSigned b b b) H (R3Input.leftOriented b b b) s)
      (vertex (X := R3Input.rightSigned b b b) H (R3Input.rightOriented b b b) t) = 0
  /-- Both left and right placed round-trip disk-motion readings are homotopic to the identity. -/
  roundTrips_id :
    Cx.Homotopic
        (((r3LeftRoundTripReading (P := P) (k := k) b b b compat).inContext H).equiv
          (fun e => e.timeEquiv)).hom
        (𝟙 (H.plug (R3Input.leftSigned b b b)).complex) ∧
      Cx.Homotopic
        (((r3RightRoundTripReading (P := P) (k := k) b b b compat).inContext H).equiv
          (fun e => e.timeEquiv)).hom
        (𝟙 (H.plug (R3Input.rightSigned b b b)).complex)
  /-- Internal and external MWW degrees are preserved by the placed forward map. -/
  preserves_degrees :
    Preserves (H.internalDegree (R3Input.leftSigned b b b))
      (H.internalDegree (R3Input.rightSigned b b b))
      (H.map (braidEquiv b).hom).f ∧
    Preserves (H.externalDegree (R3Input.leftSigned b b b))
      (H.externalDegree (R3Input.rightSigned b b b))
      (H.map (braidEquiv b).hom).f

/-- Canonical construction of `DiskMotionR3PlacementPackage` for any exterior `H` and uniform
braid sign `b`. -/
def DiskMotionR3PlacementPackage.build {D : Type}
    (H : DiagramContext P k (Fin 3) D) (b : Bool) :
    DiskMotionR3PlacementPackage P k D H b :=
  let hc : R3Input.Compatible b b b := by cases b <;> decide
  { compat := hc
    placedEquiv := H.mapHEquiv (braidEquiv b)
    coeffs_one := fun σ =>
      ⟨r3SignedForward_coefficient (P := P) (k := k) b b b hc σ,
        r3SignedBackward_coefficient (P := P) (k := k) b b b hc σ⟩
    diagonal_blocks := fun s => uniform_blocks b H s
    off_diagonal_zero := fun hne => (uniform_blocks_distinct_spectators b H hne).1
    roundTrips_id := r3RoundTripReadings_inContext_homotopic_id (P := P) (k := k) b b b hc H
    preserves_degrees :=
      ⟨(uniform_braidEquiv_preserves_degrees b H).1,
        (uniform_braidEquiv_preserves_degrees b H).2.1⟩ }

end SignedR3InDiskMotion

end DiskMotionAndR3

/-!
### Section 3: Vacuum Homology, Arc Vacuum Comparison, Split Künneth & Monoidal Coherence
-/

section VacuumAndSplitKunneth

/-! #### 3.1 Vacuum homology & arc vacuum comparison bridge -/

section VacuumBridge

variable {k : Type} [Field k]

/-- The vacuum identity class `T.vacuumClass` coincides with
`vacuumUnitEquiv T.tee_transcendental 1` from `SplitKunneth`. -/
theorem vacuumClass_eq_vacuumUnitEquiv_one (T : FunctorialGl2Theory k) :
    T.vacuumClass = vacuumUnitEquiv (P := T.pigments) T.tee_transcendental 1 :=
  (vacuumUnitEquiv_one (P := T.pigments) T.tee_transcendental).symm

/-- Applying the inverse of `vacuumUnitEquiv` to `T.vacuumClass` recovers `1 : k`. -/
theorem vacuumUnitEquiv_symm_vacuumClass (T : FunctorialGl2Theory k) :
    (vacuumUnitEquiv (P := T.pigments) T.tee_transcendental).symm T.vacuumClass = 1 := by
  rw [vacuumClass_eq_vacuumUnitEquiv_one, LinearEquiv.symm_apply_apply]

/-- Scalar multiples of `T.vacuumClass` are faithfully parameterized by `k`. -/
theorem vacuumClass_smul_eq_iff (T : FunctorialGl2Theory k) (a b : k) :
    a • T.vacuumClass = b • T.vacuumClass ↔ a = b :=
  (smul_left_injective k T.vacuumClass_ne_zero).eq_iff

/-- Every `k`-linear endomorphism of `T.vacuumComplex.H` is multiplication by a unique scalar. -/
theorem vacuum_endomorphism_unique_scalar (T : FunctorialGl2Theory k)
    (f : T.vacuumComplex.H →ₗ[k] T.vacuumComplex.H) :
    ∃! c : k, f = c • LinearMap.id := by
  obtain ⟨c, hc⟩ := T.vacuumClass_spans (f T.vacuumClass)
  refine ⟨c, ?_, ?_⟩
  · refine LinearMap.ext fun x => ?_
    obtain ⟨a, rfl⟩ := T.vacuumClass_spans x
    rw [map_smul, hc, LinearMap.smul_apply, LinearMap.id_apply, smul_comm]
  · intro c' hc'
    have h := LinearMap.congr_fun hc' T.vacuumClass
    rw [hc, LinearMap.smul_apply, LinearMap.id_apply] at h
    exact (vacuumClass_smul_eq_iff T c' c).mp h.symm

/-- The geometric empty link homology is linearly isomorphic to the ground field `k` whenever the
empty link diagram is normalized to `Diagram.vacuum`. -/
def emptyLinkEquivScalar (T : FunctorialGl2Theory k)
    (normalization : (T.spherical.diagram FramedLink.empty).diagram.complex = Diagram.vacuum) :
    T.linkHomology FramedLink.empty ≃ₗ[k] k :=
  (T.emptyLinkEquivVacuum normalization).trans
    (vacuumUnitEquiv (P := T.pigments) T.tee_transcendental).symm

/-- The geometric empty link homology has `k`-dimension `1`. -/
theorem finrank_emptyLink (T : FunctorialGl2Theory k)
    (normalization : (T.spherical.diagram FramedLink.empty).diagram.complex = Diagram.vacuum) :
    Module.finrank k (T.linkHomology FramedLink.empty) = 1 :=
  (T.emptyLinkEquivVacuum normalization).finrank_eq.trans T.finrank_vacuum

/-- Every element of `T.linkHomology FramedLink.empty` is a unique scalar multiple of the empty-link
unit class. -/
theorem emptyLink_unique_scalar (T : FunctorialGl2Theory k)
    (normalization : (T.spherical.diagram FramedLink.empty).diagram.complex = Diagram.vacuum)
    (x : T.linkHomology FramedLink.empty) :
    ∃! c : k, x = c • (T.emptyLinkEquivVacuum normalization).symm T.vacuumClass := by
  refine ⟨emptyLinkEquivScalar T normalization x, ?_, ?_⟩
  · have h := (emptyLinkEquivScalar T normalization).symm_apply_apply x
    refine h.symm.trans ?_
    simp only [emptyLinkEquivScalar, LinearEquiv.symm_trans_apply, LinearEquiv.symm_symm]
    rw [← (T.emptyLinkEquivVacuum normalization).symm.map_smul]
    rfl
  · intro c hc
    rw [hc, (emptyLinkEquivScalar T normalization).map_smul, emptyLinkEquivScalar,
      LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply, vacuumUnitEquiv_symm_vacuumClass,
      smul_eq_mul, mul_one]

/-- For the arc disk theory `Gl2DiskTheory.arc P hT`, the vacuum comparison map on cohomology is
bijective and preserves `finrank` (hence both sides have dimension `1`). -/
theorem arcVacuumComparison_finrank_one {R : Type} [CommRing R] [Invertible (2 : R)]
    [Algebra k R] (P : Pigments R) (hT : Transcendental k P.teeVal) :
    Module.finrank k
      (((Gl2DiskTheory.arc P hT).disk 0).Hom
        ((Gl2DiskTheory.arc P hT).web Matching.empty)
        ((Gl2DiskTheory.arc P hT).web Matching.empty)).H = 1 ∧
    Module.finrank k ((vacuumDG (k := k) P).Hom () ()).H = 1 := by
  have h1 : Module.finrank k
      (((Gl2DiskTheory.arc P hT).disk 0).Hom
        ((Gl2DiskTheory.arc P hT).web Matching.empty)
        ((Gl2DiskTheory.arc P hT).web Matching.empty)).H = 1 :=
    (Gl2DiskTheory.arc P hT).finrank_empty
  have hbij := Gl2DiskTheory.arcVacuumComparison_isQuasiFullyFaithful P hT
    ((Gl2DiskTheory.arc P hT).web Matching.empty)
    ((Gl2DiskTheory.arc P hT).web Matching.empty)
  exact ⟨h1, (LinearEquiv.ofBijective _ hbij).finrank_eq.symm.trans h1⟩

/-- The `n = 0` case of `closedSplitKunnethN` evaluates the empty pure tensor to `T.vacuumClass`. -/
theorem closedSplitKunnethN_zero_eq_vacuumClass (T : FunctorialGl2Theory k)
    (K : Fin 0 → Cx (FoamCat T.pigments k Empty))
    (x : ∀ i : Fin 0, (FoamCat.Reduced.homComplex Diagram.vacuum (K i)).H) :
    closedSplitKunnethN T.tee_transcendental K (PiTensorProduct.tprod k x) = T.vacuumClass :=
  closedSplitKunnethN_zero_tprod T.tee_transcendental K x

end VacuumBridge

/-! #### 3.2 Binary & `n`-ary Split Künneth functoriality and Koszul parity laws -/

section SplitKunnethAlgebra

variable {R : Type} [CommRing R] [Invertible (2 : R)]
  {k : Type} [Field k] [Algebra k R] {P : Pigments R}

/-- `closedTensorIso` preserves identity isomorphisms. -/
theorem closedTensorIso_refl (K L : Cx (FoamCat P k Empty)) :
    closedTensorIso (Iso.refl K) (Iso.refl L) = Iso.refl (closedTensor.tensor K L) := by
  ext1
  exact closedTensor.tensorMap_id K L

/-- `closedTensorIso` commutes with inversion of chain isomorphisms. -/
theorem closedTensorIso_symm {K K' L L' : Cx (FoamCat P k Empty)}
    (e₁ : K ≅ K') (e₂ : L ≅ L') :
    (closedTensorIso e₁ e₂).symm = closedTensorIso e₁.symm e₂.symm := rfl

/-- `closedTensorIso` is functorial under composition of chain isomorphisms. -/
theorem closedTensorIso_trans {K K' K'' L L' L'' : Cx (FoamCat P k Empty)}
    (e₁ : K ≅ K') (e₁' : K' ≅ K'') (e₂ : L ≅ L') (e₂' : L' ≅ L'') :
    (closedTensorIso e₁ e₂).trans (closedTensorIso e₁' e₂') =
      closedTensorIso (e₁.trans e₁') (e₂.trans e₂') := by
  ext1
  exact (closedTensor.tensorMap_comp e₁.hom e₁'.hom e₂.hom e₂'.hom).symm

/-- The inverse of `closedTensorSwapIso K L` is `closedTensorSwapIso L K`. -/
theorem closedTensorSwapIso_symm (K L : Cx (FoamCat P k Empty)) :
    (closedTensorSwapIso K L).symm = closedTensorSwapIso L K := rfl

/-- `disjointUnionMap` sends identities to the identity chain map. -/
theorem disjointUnionMap_id :
    ∀ {n : ℕ} (K : Fin n → Cx (FoamCat P k Empty)),
      disjointUnionMap (fun i => 𝟙 (K i)) = 𝟙 (disjointUnion K)
  | 0, _ => rfl
  | _ + 1, K => by
    simp only [disjointUnionMap, disjointUnionMap_id (fun i => K i.succ)]
    exact closedTensor.tensorMap_id (K 0) (disjointUnion (fun i => K i.succ))

/-- `disjointUnionMap` preserves composition of tuples of chain maps. -/
theorem disjointUnionMap_comp :
    ∀ {n : ℕ} {K L M : Fin n → Cx (FoamCat P k Empty)}
      (φ : ∀ i, K i ⟶ L i) (ψ : ∀ i, L i ⟶ M i),
      disjointUnionMap (fun i => φ i ≫ ψ i) =
        disjointUnionMap φ ≫ disjointUnionMap ψ
  | 0, _, _, _, _, _ => (Category.id_comp _).symm
  | _ + 1, _, _, _, φ, ψ => by
    simp only [disjointUnionMap, disjointUnionMap_comp (fun i => φ i.succ) (fun i => ψ i.succ)]
    exact closedTensor.tensorMap_comp (φ 0) (ψ 0)
      (disjointUnionMap (fun i => φ i.succ)) (disjointUnionMap (fun i => ψ i.succ))

/-- Iterated disjoint union of an `n`-tuple of chain isomorphisms. -/
def disjointUnionIso {n : ℕ} {K L : Fin n → Cx (FoamCat P k Empty)}
    (e : ∀ i, K i ≅ L i) : disjointUnion K ≅ disjointUnion L where
  hom := disjointUnionMap (fun i => (e i).hom)
  inv := disjointUnionMap (fun i => (e i).inv)
  hom_inv_id := by
    rw [← disjointUnionMap_comp]
    simpa only [Iso.hom_inv_id] using disjointUnionMap_id K
  inv_hom_id := by
    rw [← disjointUnionMap_comp]
    simpa only [Iso.inv_hom_id] using disjointUnionMap_id L

/-- Naturality of the inverse binary split Künneth equivalence
`(closedSplitKunneth hT K L).symm`. -/
theorem closedSplitKunneth_symm_natural (hT : Transcendental k P.teeVal)
    {K K' L L' : Cx (FoamCat P k Empty)} (φ : K ⟶ K') (ψ : L ⟶ L') :
    (closedSplitKunneth hT K' L').symm.toLinearMap ∘ₗ
        FoamCat.Reduced.mapFrom Diagram.vacuum (closedTensor.tensorMap φ ψ) =
      TensorProduct.map
          (FoamCat.Reduced.mapFrom Diagram.vacuum φ)
          (FoamCat.Reduced.mapFrom Diagram.vacuum ψ) ∘ₗ
        (closedSplitKunneth hT K L).symm.toLinearMap := by
  refine LinearMap.ext fun v => ?_
  obtain ⟨u, rfl⟩ := (closedSplitKunneth hT K L).surjective v
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply]
  have h := LinearMap.congr_fun (closedSplitKunneth_natural hT φ ψ) u
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] at h
  rw [h, LinearEquiv.symm_apply_apply]

/-- Naturality of the inverse `n`-ary split Künneth equivalence
`(closedSplitKunnethN hT K).symm`. -/
theorem closedSplitKunnethN_symm_natural (hT : Transcendental k P.teeVal)
    {n : ℕ} {K L : Fin n → Cx (FoamCat P k Empty)} (φ : ∀ i, K i ⟶ L i) :
    (closedSplitKunnethN hT L).symm.toLinearMap ∘ₗ
        FoamCat.Reduced.mapFrom Diagram.vacuum (disjointUnionMap φ) =
      PiTensorProduct.map (fun i => FoamCat.Reduced.mapFrom Diagram.vacuum (φ i)) ∘ₗ
        (closedSplitKunnethN hT K).symm.toLinearMap := by
  refine LinearMap.ext fun v => ?_
  obtain ⟨u, rfl⟩ := (closedSplitKunnethN hT K).surjective v
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply]
  have h := LinearMap.congr_fun (closedSplitKunnethN_natural hT φ) u
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] at h
  rw [h, LinearEquiv.symm_apply_apply]

/-- When either homological degree `h₁` or `h₂` is even, the Koszul swap acts on
`closedSplitKunneth` with sign `+1`. -/
theorem closedSplitKunneth_koszul_even (hT : Transcendental k P.teeVal)
    (K L : Cx (FoamCat P k Empty)) {h₁ h₂ : ℤ} (heven : Even h₁ ∨ Even h₂)
    {x : (FoamCat.Reduced.homComplex Diagram.vacuum K).H}
    {y : (FoamCat.Reduced.homComplex Diagram.vacuum L).H}
    (hx : x ∈ (FoamCat.Reduced.homComplex Diagram.vacuum K).homologicalPiece h₁)
    (hy : y ∈ (FoamCat.Reduced.homComplex Diagram.vacuum L).homologicalPiece h₂) :
    FoamCat.Reduced.mapFrom Diagram.vacuum (closedTensorSwap K L)
        (closedSplitKunneth hT K L (x ⊗ₜ[k] y)) =
      closedSplitKunneth hT L K (y ⊗ₜ[k] x) := by
  rw [closedSplitKunneth_koszul_homologicalPiece hT K L hx hy]
  have hprod : Even (h₁ * h₂) := by
    rcases heven with h₁e | h₂e
    · exact h₁e.mul_right h₂
    · exact h₂e.mul_left h₁
  rw [Int.negOnePow_even _ hprod]
  simp

/-- When both homological degrees `h₁` and `h₂` are odd, the Koszul swap negates
`closedSplitKunneth`. -/
theorem closedSplitKunneth_koszul_odd_odd (hT : Transcendental k P.teeVal)
    (K L : Cx (FoamCat P k Empty)) {h₁ h₂ : ℤ} (h₁o : Odd h₁) (h₂o : Odd h₂)
    {x : (FoamCat.Reduced.homComplex Diagram.vacuum K).H}
    {y : (FoamCat.Reduced.homComplex Diagram.vacuum L).H}
    (hx : x ∈ (FoamCat.Reduced.homComplex Diagram.vacuum K).homologicalPiece h₁)
    (hy : y ∈ (FoamCat.Reduced.homComplex Diagram.vacuum L).homologicalPiece h₂) :
    FoamCat.Reduced.mapFrom Diagram.vacuum (closedTensorSwap K L)
        (closedSplitKunneth hT K L (x ⊗ₜ[k] y)) =
      -closedSplitKunneth hT L K (y ⊗ₜ[k] x) := by
  rw [closedSplitKunneth_koszul_homologicalPiece hT K L hx hy,
    Int.negOnePow_odd _ (h₁o.mul h₂o)]
  simp

/-- Inverse left unitor formula for `closedSplitKunneth`. -/
theorem closedSplitKunneth_leftUnitor_inv (hT : Transcendental k P.teeVal)
    (K : Cx (FoamCat P k Empty))
    (x : (FoamCat.Reduced.homComplex Diagram.vacuum K).H) :
    FoamCat.Reduced.mapFrom Diagram.vacuum (closedTensorLeftUnitor K).inv x =
      closedSplitKunneth hT Diagram.vacuum K
        (FoamCat.Reduced.chainClass (𝟙 Diagram.vacuum) ⊗ₜ[k] x) := by
  have h := congrArg (FoamCat.Reduced.mapFrom Diagram.vacuum (closedTensorLeftUnitor K).inv)
    (closedSplitKunneth_leftUnitor hT K x)
  rw [← LinearMap.comp_apply, ← FoamCat.Reduced.mapFrom_comp,
    (closedTensorLeftUnitor K).hom_inv_id, FoamCat.Reduced.mapFrom_id,
    LinearMap.id_apply] at h
  exact h.symm

/-- Inverse right unitor formula for `closedSplitKunneth`. -/
theorem closedSplitKunneth_rightUnitor_inv (hT : Transcendental k P.teeVal)
    (K : Cx (FoamCat P k Empty))
    (x : (FoamCat.Reduced.homComplex Diagram.vacuum K).H) :
    FoamCat.Reduced.mapFrom Diagram.vacuum (closedTensorRightUnitor K).inv x =
      closedSplitKunneth hT K Diagram.vacuum
        (x ⊗ₜ[k] FoamCat.Reduced.chainClass (𝟙 Diagram.vacuum)) := by
  have h := congrArg (FoamCat.Reduced.mapFrom Diagram.vacuum (closedTensorRightUnitor K).inv)
    (closedSplitKunneth_rightUnitor hT K x)
  rw [← LinearMap.comp_apply, ← FoamCat.Reduced.mapFrom_comp,
    (closedTensorRightUnitor K).hom_inv_id, FoamCat.Reduced.mapFrom_id,
    LinearMap.id_apply] at h
  exact h.symm

/-! #### 3.3 Symmetric monoidal coherence: Mac Lane pentagon, triangle, `S_n` inverses & grafting -/

/-- **Mac Lane pentagon identity on homology** for `closedSplitKunneth`: the two associator paths
from `((K ⊔ L) ⊔ M) ⊔ N` to `K ⊔ (L ⊔ (M ⊔ N))` induce identical `k`-linear maps on reduced
link homology. -/
theorem closedSplitKunneth_pentagon_on_homology (hT : Transcendental k P.teeVal)
    (K L M N : Cx (FoamCat P k Empty)) :
    FoamCat.Reduced.mapFrom Diagram.vacuum
        ((closedTensorAssoc (closedTensor.tensor K L) M N).hom ≫
          (closedTensorAssoc K L (closedTensor.tensor M N)).hom) =
      FoamCat.Reduced.mapFrom Diagram.vacuum
        (closedTensor.tensorMap (closedTensorAssoc K L M).hom (𝟙 N) ≫
          (closedTensorAssoc K (closedTensor.tensor L M) N).hom ≫
          closedTensor.tensorMap (𝟙 K) (closedTensorAssoc L M N).hom) := by
  let eL :=
    ((TensorProduct.congr
        ((TensorProduct.congr (closedSplitKunneth hT K L) (LinearEquiv.refl k _)).trans
          (closedSplitKunneth hT (closedTensor.tensor K L) M))
        (LinearEquiv.refl k _)).trans
      (closedSplitKunneth hT (closedTensor.tensor (closedTensor.tensor K L) M) N))
  suffices h :
      FoamCat.Reduced.mapFrom Diagram.vacuum
          ((closedTensorAssoc (closedTensor.tensor K L) M N).hom ≫
            (closedTensorAssoc K L (closedTensor.tensor M N)).hom) ∘ₗ eL.toLinearMap =
        FoamCat.Reduced.mapFrom Diagram.vacuum
          (closedTensor.tensorMap (closedTensorAssoc K L M).hom (𝟙 N) ≫
            (closedTensorAssoc K (closedTensor.tensor L M) N).hom ≫
            closedTensor.tensorMap (𝟙 K) (closedTensorAssoc L M N).hom) ∘ₗ eL.toLinearMap by
    refine LinearMap.ext fun v => ?_
    obtain ⟨u, rfl⟩ := eL.surjective v
    exact LinearMap.congr_fun h u
  refine TensorProduct.ext' fun u n => ?_
  refine TensorProduct.inductionOn u ?_ (fun a b ha hb => by
    simp only [TensorProduct.add_tmul, map_add] at ha hb ⊢
    rw [ha, hb])
  intro w m
  refine TensorProduct.inductionOn w ?_ (fun a b ha hb => by
    simp only [TensorProduct.add_tmul, map_add] at ha hb ⊢
    rw [ha, hb])
  intro x y
  simp only [eL, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.trans_apply,
    TensorProduct.congr_tmul, LinearEquiv.refl_apply, FoamCat.Reduced.mapFrom_comp]
  rw [closedSplitKunneth_assoc hT (closedTensor.tensor K L) M N,
    closedSplitKunneth_assoc hT K L (closedTensor.tensor M N)]
  have hnat1 := LinearMap.congr_fun
    (closedSplitKunneth_natural hT (closedTensorAssoc K L M).hom (𝟙 N))
    (closedSplitKunneth hT (closedTensor.tensor K L) M
      (closedSplitKunneth hT K L (x ⊗ₜ[k] y) ⊗ₜ[k] m) ⊗ₜ[k] n)
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, TensorProduct.map_tmul,
    FoamCat.Reduced.mapFrom_id, LinearMap.id_apply, closedSplitKunneth_assoc] at hnat1
  rw [hnat1, closedSplitKunneth_assoc hT K (closedTensor.tensor L M) N]
  have hnat2 := LinearMap.congr_fun
    (closedSplitKunneth_natural hT (𝟙 K) (closedTensorAssoc L M N).hom)
    (x ⊗ₜ[k] closedSplitKunneth hT (closedTensor.tensor L M) N
      (closedSplitKunneth hT L M (y ⊗ₜ[k] m) ⊗ₜ[k] n))
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, TensorProduct.map_tmul,
    FoamCat.Reduced.mapFrom_id, LinearMap.id_apply, closedSplitKunneth_assoc] at hnat2
  rw [hnat2]

/-- **Mac Lane triangle identity on homology** for `closedSplitKunneth`: associating
`(K ⊔ vacuum) ⊔ L` then cancelling `vacuum` on the right agrees on homology with cancelling
`vacuum` on the left directly. -/
theorem closedSplitKunneth_triangle_on_homology (hT : Transcendental k P.teeVal)
    (K L : Cx (FoamCat P k Empty)) :
    FoamCat.Reduced.mapFrom Diagram.vacuum
        ((closedTensorAssoc K Diagram.vacuum L).hom ≫
          closedTensor.tensorMap (𝟙 K) (closedTensorLeftUnitor L).hom) =
      FoamCat.Reduced.mapFrom Diagram.vacuum
        (closedTensor.tensorMap (closedTensorRightUnitor K).hom (𝟙 L)) := by
  let eL :=
    (TensorProduct.congr (closedSplitKunneth hT K Diagram.vacuum) (LinearEquiv.refl k _)).trans
      (closedSplitKunneth hT (closedTensor.tensor K Diagram.vacuum) L)
  suffices h :
      FoamCat.Reduced.mapFrom Diagram.vacuum
          ((closedTensorAssoc K Diagram.vacuum L).hom ≫
            closedTensor.tensorMap (𝟙 K) (closedTensorLeftUnitor L).hom) ∘ₗ eL.toLinearMap =
        FoamCat.Reduced.mapFrom Diagram.vacuum
          (closedTensor.tensorMap (closedTensorRightUnitor K).hom (𝟙 L)) ∘ₗ eL.toLinearMap by
    refine LinearMap.ext fun v => ?_
    obtain ⟨u, rfl⟩ := eL.surjective v
    exact LinearMap.congr_fun h u
  refine TensorProduct.ext' fun w y => ?_
  refine TensorProduct.inductionOn w ?_ (fun a b ha hb => by
    simp only [TensorProduct.add_tmul, map_add] at ha hb ⊢
    rw [ha, hb])
  intro x u
  obtain ⟨c, rfl⟩ := (vacuumUnitEquiv (P := P) hT).surjective u
  simp only [eL, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.trans_apply,
    TensorProduct.congr_tmul, LinearEquiv.refl_apply, FoamCat.Reduced.mapFrom_comp]
  rw [closedSplitKunneth_assoc hT K Diagram.vacuum L]
  have hnatL := LinearMap.congr_fun
    (closedSplitKunneth_natural hT (𝟙 K) (closedTensorLeftUnitor L).hom)
    (x ⊗ₜ[k] closedSplitKunneth hT Diagram.vacuum L (vacuumUnitEquiv hT c ⊗ₜ[k] y))
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, TensorProduct.map_tmul,
    FoamCat.Reduced.mapFrom_id, LinearMap.id_apply, closedSplitKunneth_leftUnitor_unit] at hnatL
  have hnatR := LinearMap.congr_fun
    (closedSplitKunneth_natural hT (closedTensorRightUnitor K).hom (𝟙 L))
    (closedSplitKunneth hT K Diagram.vacuum (x ⊗ₜ[k] vacuumUnitEquiv hT c) ⊗ₜ[k] y)
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, TensorProduct.map_tmul,
    FoamCat.Reduced.mapFrom_id, LinearMap.id_apply, closedSplitKunneth_rightUnitor_unit] at hnatR
  rw [hnatL, hnatR, TensorProduct.tmul_smul, TensorProduct.smul_tmul']

/-- Swapping `vacuum ⊔ K` to `K ⊔ vacuum` and applying the right unitor agrees on homology with
the left unitor. -/
theorem closedSplitKunneth_swap_unitors_on_homology (hT : Transcendental k P.teeVal)
    (K : Cx (FoamCat P k Empty)) :
    FoamCat.Reduced.mapFrom Diagram.vacuum
        (closedTensorSwap Diagram.vacuum K ≫ (closedTensorRightUnitor K).hom) =
      FoamCat.Reduced.mapFrom Diagram.vacuum (closedTensorLeftUnitor K).hom := by
  suffices h :
      FoamCat.Reduced.mapFrom Diagram.vacuum
          (closedTensorSwap Diagram.vacuum K ≫ (closedTensorRightUnitor K).hom) ∘ₗ
          (closedSplitKunneth hT Diagram.vacuum K).toLinearMap =
        FoamCat.Reduced.mapFrom Diagram.vacuum (closedTensorLeftUnitor K).hom ∘ₗ
          (closedSplitKunneth hT Diagram.vacuum K).toLinearMap by
    refine LinearMap.ext fun v => ?_
    obtain ⟨u, rfl⟩ := (closedSplitKunneth hT Diagram.vacuum K).surjective v
    exact LinearMap.congr_fun h u
  refine TensorProduct.ext' fun u x => ?_
  obtain ⟨c, rfl⟩ := (vacuumUnitEquiv (P := P) hT).surjective u
  obtain ⟨s, hs⟩ := (FoamCat.Reduced.homComplex Diagram.vacuum K).exists_sum_HProj x
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, FoamCat.Reduced.mapFrom_comp]
  have hsum : ∀ (f : ℤ × ℤ →
      (FoamCat.Reduced.homComplex Diagram.vacuum Diagram.vacuum).H ⊗[k]
        (FoamCat.Reduced.homComplex Diagram.vacuum K).H),
      (closedSplitKunneth hT Diagram.vacuum K) (∑ a ∈ s, f a) =
        ∑ a ∈ s, (closedSplitKunneth hT Diagram.vacuum K) (f a) :=
    fun f => map_sum (closedSplitKunneth hT Diagram.vacuum K).toLinearMap f s
  rw [hs, TensorProduct.tmul_sum, hsum, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun pq _ => ?_
  have hvac : vacuumUnitEquiv hT c ∈
      (FoamCat.Reduced.homComplex Diagram.vacuum Diagram.vacuum).homologicalPiece 0 := by
    have h1 : vacuumUnitEquiv hT c = c • FoamCat.Reduced.chainClass (𝟙 Diagram.vacuum) := by
      rw [← vacuumUnitEquiv_one hT, ← map_smul, smul_eq_mul, mul_one]
    rw [h1]
    exact Submodule.smul_mem _ c
      (le_iSup ((FoamCat.Reduced.homComplex Diagram.vacuum Diagram.vacuum).Hdeg 0) 0
        ((FoamCat.Reduced.homComplex Diagram.vacuum Diagram.vacuum).cls_mem_Hdeg _
          (FoamCat.Reduced.homId_deg Diagram.vacuum)))
  have hmem : (FoamCat.Reduced.homComplex Diagram.vacuum K).HProj pq x ∈
      (FoamCat.Reduced.homComplex Diagram.vacuum K).homologicalPiece pq.1 :=
    le_iSup ((FoamCat.Reduced.homComplex Diagram.vacuum K).Hdeg pq.1) pq.2
      ((FoamCat.Reduced.homComplex Diagram.vacuum K).HProj_mem pq x)
  have hev : Even (0 : ℤ) := ⟨0, rfl⟩
  rw [closedSplitKunneth_koszul_even hT Diagram.vacuum K (Or.inl hev) hvac hmem,
    closedSplitKunneth_rightUnitor_unit, closedSplitKunneth_leftUnitor_unit]

/-- Inverse block-append formula for `closedSplitKunnethN`. -/
theorem closedSplitKunnethN_append_inv (hT : Transcendental k P.teeVal)
    {m n : ℕ} (K : Fin m → Cx (FoamCat P k Empty)) (L : Fin n → Cx (FoamCat P k Empty))
    (x : ∀ i : Fin m, (FoamCat.Reduced.homComplex Diagram.vacuum (K i)).H)
    (y : ∀ j : Fin n, (FoamCat.Reduced.homComplex Diagram.vacuum (L j)).H) :
    FoamCat.Reduced.mapFrom Diagram.vacuum (disjointUnionAppendIso K L).inv
        (closedSplitKunnethN hT (Fin.append K L)
          (PiTensorProduct.tprod k
            (finAppendDep (fun C => (FoamCat.Reduced.homComplex Diagram.vacuum C).H) x y))) =
      closedSplitKunneth hT (disjointUnion K) (disjointUnion L)
        (closedSplitKunnethN hT K (PiTensorProduct.tprod k x) ⊗ₜ[k]
          closedSplitKunnethN hT L (PiTensorProduct.tprod k y)) := by
  have h := congrArg (FoamCat.Reduced.mapFrom Diagram.vacuum (disjointUnionAppendIso K L).inv)
    (closedSplitKunnethN_append hT K L x y)
  rw [← LinearMap.comp_apply, ← FoamCat.Reduced.mapFrom_comp,
    (disjointUnionAppendIso K L).hom_inv_id, FoamCat.Reduced.mapFrom_id,
    LinearMap.id_apply] at h
  exact h.symm

/-- Inverse-direction `S_n` Koszul permutation coherence for `(disjointUnionPermIso K e).inv`. -/
theorem closedSplitKunnethN_perm_inv (hT : Transcendental k P.teeVal)
    {m n : ℕ} (K : Fin n → Cx (FoamCat P k Empty)) (e : Fin m ≃ Fin n)
    (degree : Fin m → ℤ)
    (x : ∀ i : Fin n, (FoamCat.Reduced.homComplex Diagram.vacuum (K i)).H)
    (hx : ∀ j : Fin m, x (e j) ∈
      (FoamCat.Reduced.homComplex Diagram.vacuum (K (e j))).homologicalPiece (degree j)) :
    FoamCat.Reduced.mapFrom Diagram.vacuum (disjointUnionPermIso K e).inv
        (closedSplitKunnethN hT K (PiTensorProduct.tprod k x)) =
      ((Lasagna.SignedInputs.signOfPositions degree Fin.val (Fin.val ∘ e) : ℤ) : k) •
        closedSplitKunnethN hT (K ∘ e) (PiTensorProduct.tprod k (fun j => x (e j))) := by
  let ε : ℤˣ := Lasagna.SignedInputs.signOfPositions degree Fin.val (Fin.val ∘ e)
  have hsq : ((ε : ℤ) : k) * ((ε : ℤ) : k) = 1 := by
    rcases Int.units_eq_one_or ε with hε | hε <;> rw [hε] <;> simp
  have hfwd := congrArg
    (FoamCat.Reduced.mapFrom Diagram.vacuum (disjointUnionPermIso K e).inv)
    (closedSplitKunnethN_perm_comp hT K e degree x hx)
  rw [← LinearMap.comp_apply, ← FoamCat.Reduced.mapFrom_comp,
    (disjointUnionPermIso K e).hom_inv_id, FoamCat.Reduced.mapFrom_id,
    LinearMap.id_apply, map_smul] at hfwd
  have hmul := congrArg (((ε : ℤ) : k) • ·) hfwd
  rw [smul_smul, hsq, one_smul] at hmul
  exact hmul.symm

/-- Inverse-direction ordered substitution / grafting compatibility for `closedSplitKunnethN`. -/
theorem closedSplitKunnethN_subst_ordered_inv (hT : Transcendental k P.teeVal)
    {n m : ℕ} (K : Fin (n + 1) → Cx (FoamCat P k Empty)) (i : Fin (n + 1))
    (G : Fin m → Cx (FoamCat P k Empty))
    (x : ∀ j : {j : Fin (n + 1) // j ≠ i},
      (FoamCat.Reduced.homComplex Diagram.vacuum (K j.val)).H)
    (y : ∀ a : Fin m, (FoamCat.Reduced.homComplex Diagram.vacuum (G a)).H) :
    FoamCat.Reduced.mapFrom Diagram.vacuum (disjointUnionSubstIso K i G).inv
        (closedSplitKunnethN hT (Function.update K i (disjointUnion G))
          (PiTensorProduct.tprod k
            (updateDep (fun C => (FoamCat.Reduced.homComplex Diagram.vacuum C).H) i x
              (closedSplitKunnethN hT G (PiTensorProduct.tprod k y))))) =
      closedSplitKunnethN hT (graftTuple K i G)
        (PiTensorProduct.tprod k
          (graftTupleDep (fun C => (FoamCat.Reduced.homComplex Diagram.vacuum C).H) i x y)) := by
  have h := congrArg (FoamCat.Reduced.mapFrom Diagram.vacuum (disjointUnionSubstIso K i G).inv)
    (closedSplitKunnethN_subst_ordered hT K i G x y)
  rw [← LinearMap.comp_apply, ← FoamCat.Reduced.mapFrom_comp,
    (disjointUnionSubstIso K i G).hom_inv_id, FoamCat.Reduced.mapFrom_id,
    LinearMap.id_apply] at h
  exact h.symm

/-- Grafting an empty inner family (`m = 0`) into slot `i` inserts the vacuum identity class at
slot `i` without sign. -/
theorem closedSplitKunnethN_subst_zero_inner (hT : Transcendental k P.teeVal)
    {n : ℕ} (K : Fin (n + 1) → Cx (FoamCat P k Empty)) (i : Fin (n + 1))
    (G : Fin 0 → Cx (FoamCat P k Empty))
    (x : ∀ j : {j : Fin (n + 1) // j ≠ i},
      (FoamCat.Reduced.homComplex Diagram.vacuum (K j.val)).H)
    (y : ∀ a : Fin 0, (FoamCat.Reduced.homComplex Diagram.vacuum (G a)).H) :
    FoamCat.Reduced.mapFrom Diagram.vacuum (disjointUnionSubstIso K i G).hom
        (closedSplitKunnethN hT (graftTuple K i G)
          (PiTensorProduct.tprod k
            (graftTupleDep (fun C => (FoamCat.Reduced.homComplex Diagram.vacuum C).H) i x y))) =
      closedSplitKunnethN hT (Function.update K i Diagram.vacuum)
        (PiTensorProduct.tprod k
          (updateDep (fun C => (FoamCat.Reduced.homComplex Diagram.vacuum C).H) i x
            (FoamCat.Reduced.chainClass (𝟙 Diagram.vacuum)))) := by
  have h0 := closedSplitKunnethN_zero_tprod (P := P) hT G y
  rw [← h0]
  exact closedSplitKunnethN_subst_ordered hT K i G x y

/-- Unified symmetric monoidal split-Künneth and vacuum coherence package uniting
`VacuumHomology`, `VacuumComparison`, `SplitKunneth`, and `SplitKunnethCoherence`. -/
structure VacuumSplitKunnethCoherencePackage (T : FunctorialGl2Theory k) where
  /-- The canonical linear equivalence `k ≃ₗ[k] T.vacuumComplex.H`. -/
  unitEquiv : k ≃ₗ[k] T.vacuumComplex.H
  /-- One-dimensionality of the vacuum homology. -/
  finrank_vacuum : Module.finrank k T.vacuumComplex.H = 1
  /-- Agreement of `T.vacuumClass` with `unitEquiv 1`. -/
  vacuum_unit_eq : T.vacuumClass = unitEquiv 1
  /-- Mac Lane pentagon identity on reduced link homology for any four closed foam complexes. -/
  pentagon : ∀ K L M N : Cx (FoamCat T.pigments k Empty),
    FoamCat.Reduced.mapFrom Diagram.vacuum
        ((closedTensorAssoc (closedTensor.tensor K L) M N).hom ≫
          (closedTensorAssoc K L (closedTensor.tensor M N)).hom) =
      FoamCat.Reduced.mapFrom Diagram.vacuum
        (closedTensor.tensorMap (closedTensorAssoc K L M).hom (𝟙 N) ≫
          (closedTensorAssoc K (closedTensor.tensor L M) N).hom ≫
          closedTensor.tensorMap (𝟙 K) (closedTensorAssoc L M N).hom)
  /-- Mac Lane triangle identity on reduced link homology for any two closed foam complexes. -/
  triangle : ∀ K L : Cx (FoamCat T.pigments k Empty),
    FoamCat.Reduced.mapFrom Diagram.vacuum
        ((closedTensorAssoc K Diagram.vacuum L).hom ≫
          closedTensor.tensorMap (𝟙 K) (closedTensorLeftUnitor L).hom) =
      FoamCat.Reduced.mapFrom Diagram.vacuum
        (closedTensor.tensorMap (closedTensorRightUnitor K).hom (𝟙 L))
  /-- Compatibility of swap with left and right unitors on homology. -/
  swap_unitors : ∀ K : Cx (FoamCat T.pigments k Empty),
    FoamCat.Reduced.mapFrom Diagram.vacuum
        (closedTensorSwap Diagram.vacuum K ≫ (closedTensorRightUnitor K).hom) =
      FoamCat.Reduced.mapFrom Diagram.vacuum (closedTensorLeftUnitor K).hom
  /-- Exact `n = 0` evaluation of `closedSplitKunnethN` to `T.vacuumClass`. -/
  kunneth_zero : ∀ (K : Fin 0 → Cx (FoamCat T.pigments k Empty))
    (x : ∀ i : Fin 0, (FoamCat.Reduced.homComplex Diagram.vacuum (K i)).H),
    closedSplitKunnethN T.tee_transcendental K (PiTensorProduct.tprod k x) = T.vacuumClass

/-- Canonical construction of `VacuumSplitKunnethCoherencePackage` for any
`FunctorialGl2Theory k`. -/
def VacuumSplitKunnethCoherencePackage.ofTheory (T : FunctorialGl2Theory k) :
    VacuumSplitKunnethCoherencePackage T where
  unitEquiv := vacuumUnitEquiv (P := T.pigments) T.tee_transcendental
  finrank_vacuum := T.finrank_vacuum
  vacuum_unit_eq := vacuumClass_eq_vacuumUnitEquiv_one T
  pentagon := closedSplitKunneth_pentagon_on_homology T.tee_transcendental
  triangle := closedSplitKunneth_triangle_on_homology T.tee_transcendental
  swap_unitors := closedSplitKunneth_swap_unitors_on_homology T.tee_transcendental
  kunneth_zero := closedSplitKunnethN_zero_eq_vacuumClass T

end SplitKunnethAlgebra

end VacuumAndSplitKunneth

/-!
### Section 4: Sweep-Around Bigon Removal, Context Grading, Antiparallel R2 & Removal Signs,
### and Zero-Crossing Normalization
-/

section SweepAroundUnification

/-! #### 4.1 Bigon removal combinatorics & `SignOne` for `removalReordering` -/

section BigonRemovalSection

variable {R : Type} [CommRing R] {P : Pigments R} {k : Type}

/-- The arc equivalence `removalEquiv` is equivariant with respect to the web `next` maps. -/
theorem removalEquiv_next {B B' F : Type} [DecidableEq B] [DecidableEq F]
    (e : B ≃ B' ⊕ Unit) (g : Bool) (V : Web B F) (x : Bool ⊕ F) :
    (closedBeside e V).next (removalEquiv e g V x) =
      removalEquiv e g V ((removedWeb e g V).next x) :=
  (removalMap_next (e := e) (g := g) (V := V) x).symm

/-- The inverse equivalence `(removalEquiv e g V).symm` is also equivariant with respect to the
web `next` maps. -/
theorem removalEquiv_symm_next {B B' F : Type} [DecidableEq B] [DecidableEq F]
    (e : B ≃ B' ⊕ Unit) (g : Bool) (V : Web B F) (y : Option (F ⊕ Unit)) :
    (removedWeb e g V).next ((removalEquiv e g V).symm y) =
      (removalEquiv e g V).symm ((closedBeside e V).next y) := by
  apply (removalEquiv e g V).injective
  rw [Equiv.apply_symm_apply, ← removalEquiv_next, Equiv.apply_symm_apply]

/-- `removalEquiv` maps the active bigon strand `g` to the isolated strand `some (.inr ())`. -/
theorem removalEquiv_inl_eq {B B' F : Type} [DecidableEq F]
    (e : B ≃ B' ⊕ Unit) (g : Bool) (V : Web B F) :
    removalEquiv e g V (.inl g) = some (.inr ()) := by
  simp [removalEquiv, removalMap]

/-- `removalEquiv` maps the opposite bigon strand `!g` to the closed-strand arc of `V`. -/
theorem removalEquiv_inl_not {B B' F : Type} [DecidableEq F]
    (e : B ≃ B' ⊕ Unit) (g : Bool) (V : Web B F) :
    removalEquiv e g V (.inl !g) = some (.inl (V.out (closedStrand e))) := by
  cases g <;> simp [removalEquiv, removalMap]

/-- `removalEquiv` maps the closed-strand outgoing arc of `V` to the newly inserted subdivision
arc `none`. -/
theorem removalEquiv_inr_out {B B' F : Type} [DecidableEq F]
    (e : B ≃ B' ⊕ Unit) (g : Bool) (V : Web B F) :
    removalEquiv e g V (.inr (V.out (closedStrand e))) = none := by
  simp [removalEquiv, removalMap]

/-- `removalEquiv` fixes every other arc of `V` inside `some (.inl ·)`. -/
theorem removalEquiv_inr_ne {B B' F : Type} [DecidableEq F]
    (e : B ≃ B' ⊕ Unit) (g : Bool) (V : Web B F) {x : F}
    (hx : x ≠ V.out (closedStrand e)) :
    removalEquiv e g V (.inr x) = some (.inl x) := by
  simp [removalEquiv, removalMap, hx]

/-- The bigon removal reordering isomorphism has its transpose as its inverse (`SignOne`),
bridging `BigonRemoval` directly with `RemovalSign`. -/
theorem removalReordering_signOne [CommRing k] [Algebra k R] [Invertible (2 : R)]
    {B B' : Type} [DecidableEq B]
    (e : B ≃ B' ⊕ Unit) (g : Bool) (X : Diagram P k B) :
    SignOne (Cx.HEquiv.ofIso (removalReordering (P := P) (k := k) e g X).iso) :=
  SignOne.reordering (removalReordering (P := P) (k := k) e g X)

/-- The inverse of `removalReordering` also has its transpose as inverse (`SignOne`). -/
theorem removalReordering_symm_signOne [CommRing k] [Algebra k R] [Invertible (2 : R)]
    {B B' : Type} [DecidableEq B]
    (e : B ≃ B' ⊕ Unit) (g : Bool) (X : Diagram P k B) :
    SignOne (Cx.HEquiv.ofIso (removalReordering (P := P) (k := k) e g X).iso.symm) :=
  SignOne.ofIso_symm (removalReordering_signOne e g X)

/-- Placing `removalReordering` in any exterior context `H` preserves `SignOne`. -/
theorem removalReordering_inContext_signOne [CommRing k] [Algebra k R] [Invertible (2 : R)]
    {B B' D : Type} [DecidableEq B]
    (e : B ≃ B' ⊕ Unit) (g : Bool) (X : Diagram P k B) (H : DiagramContext P k B D) :
    SignOne (Cx.HEquiv.ofIso (H.mapIso (removalReordering (P := P) (k := k) e g X).iso)) :=
  SignOne.mapIso (removalReordering_signOne e g X) H

end BigonRemovalSection

/-! #### 4.2 Context grading: internal/external/total MWW degrees & transpose duality -/

section ContextGradingSection

variable {R : Type} [CommRing R] {P : Pigments R} {k : Type}
  [CommRing k] [Algebra k R] [Invertible (2 : R)] {C : Type}

/-- In the trivial hole context, internal degree vanishes identically. -/
theorem internalDegree_hole (X : Diagram P k C) (p : X.complex.X.ι) :
    (DiagramContext.hole (P := P) (k := k)).internalDegree X p = 0 := by
  simp [DiagramContext.internalDegree, DiagramContext.spectatorDegree]

/-- In the trivial hole context, external degree equals `-X.complex.deg p`. -/
theorem externalDegree_hole (X : Diagram P k C) (p : X.complex.X.ι) :
    (DiagramContext.hole (P := P) (k := k)).externalDegree X p = -X.complex.deg p := rfl

/-- The Lean cohomological degree of a plugged diagram is the negative of the sum of MWW
internal and external degrees. -/
theorem cohomological_deg_eq_neg_split {D : Type} (H : DiagramContext P k C D)
    (X : Diagram P k C) (p : (H.plug X).complex.X.ι) :
    (H.plug X).complex.deg p = -(H.internalDegree X p + H.externalDegree X p) := by
  rw [← H.degree_split X p, neg_neg]

/-- Every placed chain map preserves total MWW homological degree. -/
theorem map_preserves_total_mww_degree {D : Type} (H : DiagramContext P k C D)
    {X Y : Diagram P k C} (φ : X.complex ⟶ Y.complex) :
    Preserves (fun p => -(H.plug X).complex.deg p) (fun q => -(H.plug Y).complex.deg q)
      (H.map φ).f := by
  intro i j hij
  dsimp only
  rw [H.degree_split X i, H.degree_split Y j, H.map_preserves_internal φ i j hij,
    H.map_preserves_external φ i j hij]

/-- Composition of two local chain maps inside a context preserves both internal and external
MWW degrees. -/
theorem map_comp_preserves_internal_external {D : Type} (H : DiagramContext P k C D)
    {X Y Z : Diagram P k C} (φ : X.complex ⟶ Y.complex) (ψ : Y.complex ⟶ Z.complex) :
    Preserves (H.internalDegree X) (H.internalDegree Z) (H.map (φ ≫ ψ)).f ∧
      Preserves (H.externalDegree X) (H.externalDegree Z) (H.map (φ ≫ ψ)).f :=
  ⟨H.map_preserves_internal (φ ≫ ψ), H.map_preserves_external (φ ≫ ψ)⟩

/-- If two composable local chain maps are each supported in degree zero, then their placed
composite has external degree zero on both endpoints. -/
theorem map_external_zero_comp {D : Type} (H : DiagramContext P k C D)
    {X Y Z : Diagram P k C} (φ : X.complex ⟶ Y.complex) (ψ : Y.complex ⟶ Z.complex)
    (hφ : ∀ i j, φ.f i j ≠ 0 → X.complex.deg i = 0 ∧ Y.complex.deg j = 0)
    (hψ : ∀ j l, ψ.f j l ≠ 0 → Y.complex.deg j = 0 ∧ Z.complex.deg l = 0)
    (i : (H.plug X).complex.X.ι) (l : (H.plug Z).complex.X.ι)
    (h : (H.map (φ ≫ ψ)).f i l ≠ 0) :
    H.externalDegree X i = 0 ∧ H.externalDegree Z l = 0 := by
  refine H.map_external_zero (φ ≫ ψ) ?_ i l h
  intro a c hac
  have hsum : (∑ b : Y.complex.X.ι, φ.f a b ≫ ψ.f b c) ≠ 0 := by
    simpa only [Cx.comp_f, Mat_.comp_apply] using hac
  obtain ⟨b, _, hb⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum
  have hφab : φ.f a b ≠ 0 := fun hz => hb (by rw [hz, Limits.zero_comp])
  have hψbc : ψ.f b c ≠ 0 := fun hz => hb (by rw [hz, Limits.comp_zero])
  exact ⟨(hφ a b hφab).1, (hψ b c hψbc).2⟩

/-- For any `SignOne` equivalence `e`, placing `e` in a context `H` yields an inverse map that
preserves internal, external, and total MWW degrees (bridging `ContextGrading` and
`RemovalSign` via `Preserves.transpose`). -/
theorem signOne_inContext_inv_preserves_degrees {D : Type} (H : DiagramContext P k C D)
    {X Y : Diagram P k C} {e : Cx.HEquiv X.complex Y.complex} (h : SignOne e) :
    Preserves (H.internalDegree Y) (H.internalDegree X) (H.mapHEquiv e).inv.f ∧
      Preserves (H.externalDegree Y) (H.externalDegree X) (H.mapHEquiv e).inv.f :=
  ⟨Preserves.transpose (H.map_preserves_internal e.hom) (h.map H),
    Preserves.transpose (H.map_preserves_external e.hom) (h.map H)⟩

/-- Any `DiskMotionReading` evaluated inside a context `H` preserves both internal and external
MWW degrees in both forward and backward directions (bridging `DiskMotion` and
`ContextGrading`). -/
theorem diskMotion_inContext_preserves_degrees
    {Event : {E : Type} → Diagram P k E → Diagram P k E → Type*}
    (readEvent : ∀ {E : Type} {D D' : Diagram P k E},
      Event D D' → Cx.HEquiv D.complex D'.complex)
    {D : Type} (H : DiagramContext P k C D) {X Y : Diagram P k C}
    (m : DiskMotionReading Event X Y) :
    Preserves (H.internalDegree X) (H.internalDegree Y)
        (((m.inContext H).equiv readEvent).hom).f ∧
      Preserves (H.externalDegree X) (H.externalDegree Y)
        (((m.inContext H).equiv readEvent).hom).f ∧
      Preserves (H.internalDegree Y) (H.internalDegree X)
        (((m.inContext H).equiv readEvent).inv).f ∧
      Preserves (H.externalDegree Y) (H.externalDegree X)
        (((m.inContext H).equiv readEvent).inv).f :=
  ⟨H.map_preserves_internal (m.equiv readEvent).hom,
    H.map_preserves_external (m.equiv readEvent).hom,
    H.map_preserves_internal (m.equiv readEvent).inv,
    H.map_preserves_external (m.equiv readEvent).inv⟩

end ContextGradingSection

/-! #### 4.3 Antiparallel RII sign, transpose symmetry & bottom removal signs -/

section AntiparallelAndRemovalSigns

variable {R : Type} [CommRing R] {P : Pigments R} {k : Type}
  [CommRing k] [Algebra k R] [Invertible (2 : R)]

omit [Invertible (2 : R)] in
/-- The antiparallel RII oriented sign squares to `1` on every resolution of the bigon. -/
theorem orientedSign_sq (p : Bool × Bool) :
    (FoamCat.RII.orientedSign (R := R) p) * (FoamCat.RII.orientedSign (R := R) p) = 1 := by
  unfold FoamCat.RII.orientedSign
  split_ifs <;> ring

omit [Invertible (2 : R)] in
/-- Explicit evaluation of `FoamCat.RII.orientedSign` on all four resolutions of the antiparallel
bigon. -/
theorem orientedSign_cases :
    FoamCat.RII.orientedSign (R := R) (false, false) = 1 ∧
      FoamCat.RII.orientedSign (R := R) (false, true) = 1 ∧
      FoamCat.RII.orientedSign (R := R) (true, false) = -1 ∧
      FoamCat.RII.orientedSign (R := R) (true, true) = 1 := by
  simp [FoamCat.RII.orientedSign]

/-- Dual transpose identity for the antiparallel RII removal map: every component of
`antiparallelProjection` equals `orientedSign p` times the transpose of `antiparallelInclusion`. -/
theorem antiparallelProjection_val (p : Bool × Bool) :
    ((FoamCat.RII.antiparallelProjection (P := P) (k := k)).f p ()).val =
      (FoamCat.RII.orientedSign p : R) •
        ((FoamCat.RII.antiparallelInclusion (P := P) (k := k)).f () p).val.transpose := by
  rw [FoamCat.RII.antiparallelInclusion_val, Matrix.transpose_smul, Matrix.transpose_transpose,
    smul_smul, orientedSign_sq, one_smul]

/-- The antiparallel RII removal and insertion maps satisfy the `TransposeSign` relation with sign
function `FoamCat.RII.orientedSign` (bridging `R2AntiparallelSign` and `RemovalSign`). -/
theorem antiparallel_transposeSign :
    TransposeSign
      (FoamCat.RII.antiparallelProjection (P := P) (k := k)).f
      (FoamCat.RII.antiparallelInclusion (P := P) (k := k)).f
      (FoamCat.RII.orientedSign (R := R)) := by
  intro p u σ τ
  cases u
  have h := congrFun₂ (FoamCat.RII.antiparallelInclusion_val (P := P) (k := k) p) τ σ
  simpa only [Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply] using h

/-- At the two unoriented smoothings `(false, false)` and `(true, true)`, both antiparallel RII
insertion and removal components vanish identically. -/
theorem antiparallel_zero_unoriented :
    ((FoamCat.RII.antiparallelInclusion (P := P) (k := k)).f () (false, false)).val = 0 ∧
      ((FoamCat.RII.antiparallelInclusion (P := P) (k := k)).f () (true, true)).val = 0 := by
  refine ⟨?_, ?_⟩
  · rw [FoamCat.RII.antiparallelInclusion_val]
    change (1 : R) • (0 : Matrix _ _ R).transpose = 0
    simp
  · rw [FoamCat.RII.antiparallelInclusion_val]
    change (1 : R) • (0 : Matrix _ _ R).transpose = 0
    simp

/-- The identity chain homotopy equivalence satisfies `SignOne`. -/
theorem signOne_refl {C : Type} (K : Cx (FoamCat P k C)) :
    SignOne (Cx.HEquiv.refl K) := by
  intro i j σ τ
  rw [one_mul]
  exact TransposeSign.id_val K.X i j σ τ

/-- Whenever `TransposeSign f g u` holds with involutive signs `u i * u i = 1`, the transpose
relation holds bilaterally in the reverse direction with the exact same sign `u i`. -/
theorem transposeSign_bilateral {C : Type} {M N : Mat_ (FoamCat P k C)}
    {f : M ⟶ N} {g : N ⟶ M} {u : M.ι → R}
    (h : TransposeSign f g u) (hsq : ∀ i, u i * u i = 1)
    (i : M.ι) (j : N.ι) (σ τ) :
    (f i j).val σ τ = u i * (g j i).val τ σ := by
  rw [h i j σ τ, ← mul_assoc, hsq i, one_mul]

/-- Every single-pair bottom removal sign squares to `1`. -/
theorem pairSign_sq (m : ℕ) (p : Bool)
    (a : (firstCrossing (P := P) (k := k) m p).complex.X.ι)
    (b : (firstCrossing (P := P) (k := k) m !p).complex.X.ι) :
    (pairSign (P := P) (k := k) m p a b : R) * pairSign m p a b = 1 := by
  cases p <;> exact orientedSign_sq _

/-- Every iterated `restSign` across the bottom of the sweep squares to `1`. -/
theorem restSign_sq (p : Bool) :
    ∀ (m : ℕ) (s : Fin (m + 2) → Bool)
      (r : (bottomRest (P := P) (k := k) p m s).complex.X.ι),
      (restSign (P := P) (k := k) p m s r : R) * restSign p m s r = 1
  | 0, _, _ => mul_one 1
  | m + 1, s, r => by
    change (pairSign (m + 1) p r.2.2 r.1 * restSign p m (s ∘ Fin.succ) r.2.1.1) *
        (pairSign (m + 1) p r.2.2 r.1 * restSign p m (s ∘ Fin.succ) r.2.1.1) = 1
    have h1 := pairSign_sq (P := P) (k := k) (m + 1) p r.2.2 r.1
    have h2 := restSign_sq p m (s ∘ Fin.succ) r.2.1.1
    calc (pairSign (m + 1) p r.2.2 r.1 * restSign p m (s ∘ Fin.succ) r.2.1.1) *
            (pairSign (m + 1) p r.2.2 r.1 * restSign p m (s ∘ Fin.succ) r.2.1.1)
        = (pairSign (m + 1) p r.2.2 r.1 * pairSign (m + 1) p r.2.2 r.1) *
            (restSign p m (s ∘ Fin.succ) r.2.1.1 * restSign p m (s ∘ Fin.succ) r.2.1.1) := by ring
      _ = 1 * 1 := by rw [h1, h2]
      _ = 1 := mul_one 1

/-- The front bottom removal sign squares to `1` on every resolution of the closed braid. -/
theorem frontRemovalSign_sq {m : ℕ} (o : Bool) (β : List (Fin (m + 1) × Bool))
    (i : (closedFront (P := P) (k := k) o (wordBelow β)).complex.X.ι) :
    frontRemovalSign (P := P) (k := k) o β i * frontRemovalSign o β i = 1 :=
  restSign_sq false (m + 1) (alternatingSides o) _

/-- The back bottom removal sign squares to `1` on every resolution of the closed braid. -/
theorem backRemovalSign_sq {m : ℕ} (o : Bool) (β : List (Fin (m + 1) × Bool))
    (i : (closedBack (P := P) (k := k) o (wordBelow β)).complex.X.ι) :
    backRemovalSign (P := P) (k := k) o β i * backRemovalSign o β i = 1 :=
  restSign_sq true (m + 1) (alternatingSides o) _

/-- Bilateral transpose symmetry for `bottomRemovals`: both `.inv` in terms of `.hom` and
`.hom` in terms of `.inv` hold with `frontRemovalSign o β`. -/
theorem bottomRemovals_bilateral {m : ℕ} (o : Bool) (β : List (Fin (m + 1) × Bool)) :
    (∀ i j σ τ, ((bottomRemovals (P := P) (k := k) o β).inv.f j i).val τ σ =
        frontRemovalSign o β i * ((bottomRemovals o β).hom.f i j).val σ τ) ∧
      (∀ i j σ τ, ((bottomRemovals (P := P) (k := k) o β).hom.f i j).val σ τ =
        frontRemovalSign o β i * ((bottomRemovals o β).inv.f j i).val τ σ) :=
  ⟨bottomRemovals_sign o β,
    transposeSign_bilateral (bottomRemovals_sign o β) (frontRemovalSign_sq o β)⟩

/-- Bilateral transpose symmetry for `bottomRemovalsBack`: both `.inv` in terms of `.hom` and
`.hom` in terms of `.inv` hold with `backRemovalSign o β`. -/
theorem bottomRemovalsBack_bilateral {m : ℕ} (o : Bool) (β : List (Fin (m + 1) × Bool)) :
    (∀ i j σ τ, ((bottomRemovalsBack (P := P) (k := k) o β).inv.f j i).val τ σ =
        backRemovalSign o β i * ((bottomRemovalsBack o β).hom.f i j).val σ τ) ∧
      (∀ i j σ τ, ((bottomRemovalsBack (P := P) (k := k) o β).hom.f i j).val σ τ =
        backRemovalSign o β i * ((bottomRemovalsBack o β).inv.f j i).val τ σ) :=
  ⟨bottomRemovalsBack_sign o β,
    transposeSign_bilateral (bottomRemovalsBack_sign o β) (backRemovalSign_sq o β)⟩

/-- `wordSplit` is a left inverse to `wordJoin` on resolution pairs of concatenated words. -/
theorem wordSplit_join {C : Type} [Fintype C] [DecidableEq C] (s : C → Bool) :
    ∀ (A B : List (SweepLetter C))
      (q : (frontWord (P := P) (k := k) s A).complex.X.ι ×
        (frontWord (P := P) (k := k) s B).complex.X.ι),
      wordSplit (P := P) (k := k) s A B (wordJoin s A B q) = q
  | [], _, ⟨u, v⟩ => by
    change ((), v) = (u, v)
    cases u
    rfl
  | _ :: A, B, q => by
    rcases q with ⟨q₁, v⟩
    change ((q₁.1, (wordSplit s A B (wordJoin s A B (q₁.2, v))).1),
      (wordSplit s A B (wordJoin s A B (q₁.2, v))).2) = (q₁, v)
    rw [wordSplit_join s A B (q₁.2, v)]
    rfl

/-- Explicit bijection between resolutions of `frontWord s (A ++ B)` and pairs of resolutions of
`frontWord s A` and `frontWord s B`. -/
def wordSplitEquiv {C : Type} [Fintype C] [DecidableEq C] (s : C → Bool)
    (A B : List (SweepLetter C)) :
    (frontWord (P := P) (k := k) s (A ++ B)).complex.X.ι ≃
      (frontWord (P := P) (k := k) s A).complex.X.ι ×
        (frontWord (P := P) (k := k) s B).complex.X.ι where
  toFun := wordSplit s A B
  invFun := wordJoin s A B
  left_inv := wordJoin_split s A B
  right_inv := wordSplit_join s A B

/-- The inverse of `frontAppend` preserves word-splitting resolutions back to `wordSplit`. -/
theorem frontAppend_inv_preserves {C : Type} [Fintype C] [DecidableEq C] (s : C → Bool)
    (A B : List (SweepLetter C)) :
    Preserves
      (fun j : (frontWord (P := P) (k := k) s A).complex.X.ι ×
        (frontWord (P := P) (k := k) s B).complex.X.ι => (j.1, j.2))
      (wordSplit (P := P) (k := k) s A B) (frontAppend s A B).inv.f :=
  Preserves.transpose (frontAppend_preserves s A B) (frontAppend_sign s A B)

/-- The inverse of `restIso` preserves `restState` resolutions back to the bottom word. -/
theorem restIso_inv_preserves (p : Bool) (m : ℕ) (c : Bool) (s : Fin (m + 2) → Bool) :
    Preserves id (restState (P := P) (k := k) p m c s)
      (restIso (P := P) (k := k) p m c s).inv.f :=
  Preserves.transpose (restIso_preserves p m c s) (restIso_sign p m c s)

/-- The inverse of `bottomStart` transports the `bottomRest` factor back to `startState`. -/
theorem bottomStart_inv_preserves (p : Bool) {m : ℕ} (o : Bool)
    (β : List (Fin (m + 1) × Bool)) :
    Preserves
      (fun j : (Diagram.close (Function.Embedding.ofIsEmpty (α := Empty))
        (Vertical.stack (alternatingSides o) (beside (firstSplit (m + 2))
          (frontWord (alternatingSides o ∘ Fin.succ) (braidLetters β)))
          (bottomRest (P := P) (k := k) p (m + 1) (alternatingSides o)))).complex.X.ι => j.2)
      (fun i => startState (P := P) (k := k) p o β
        (cast (congrArg (fun Z : Diagram P k Empty => Z.complex.X.ι) (closedStart_eq p o β)) i))
      (bottomStart p o β).inv.f :=
  Preserves.transpose (bottomStart_preserves p o β) (bottomStart_sign p o β)

end AntiparallelAndRemovalSigns

/-! #### 4.4 Zero-crossing normalization & dot-power sliding past birth and death -/

section ZeroCrossingSection

variable {C E : Type} {R : Type} [CommRing R] [Invertible (2 : R)]

/-- Any power of an old-strand dot slides past a circle birth without sign. -/
theorem birthMat_dotMat_some_pow [Fintype E] [DecidableEq E]
    (P : Pigments R) (W : Web C E) (a : E) :
    ∀ n : ℕ, W.birthMat P ⬝ (W.addCircle.dotMat P (some a)) ^ n =
      (W.dotMat P a) ^ n ⬝ W.birthMat P
  | 0 => by
    simp only [pow_zero, Matrix.mul_one, Matrix.one_mul]
  | n + 1 => by
    rw [pow_succ, pow_succ, ← Matrix.mul_assoc, birthMat_dotMat_some_pow P W a n,
      Matrix.mul_assoc, Web.birthMat_dotMat_some, ← Matrix.mul_assoc]

/-- Capping off any power of an old-strand dot on a circle birth vanishes identically. -/
theorem birthMat_dotMat_some_pow_deathMat [Fintype E] [DecidableEq E]
    (P : Pigments R) (W : Web C E) (a : E) (n : ℕ) :
    (W.birthMat P ⬝ (W.addCircle.dotMat P (some a)) ^ n) ⬝ W.deathMat P = 0 := by
  rw [birthMat_dotMat_some_pow, Matrix.mul_assoc, Web.birthMat_mul_deathMat, Matrix.mul_zero]

/-- An old-strand dot slides past a circle death without sign. -/
theorem dotMat_some_deathMat [Fintype E] [DecidableEq E]
    (P : Pigments R) (W : Web C E) (a : E) :
    W.addCircle.dotMat P (some a) ⬝ W.deathMat P = W.deathMat P ⬝ W.dotMat P a := by
  ext σ τ
  simp only [Web.dotMat, Matrix.mul_diagonal, Matrix.diagonal_mul, Web.deathMat]
  by_cases hs : σ ∘ some = τ
  · have ha : σ (some a) = τ a := congrFun hs a
    simp only [Web.addCircle_adm, hs, and_true, Pigments.dot, ha]
    ring
  · simp [hs, Web.chi]

/-- Any power of an old-strand dot slides past a circle death without sign. -/
theorem dotMat_some_pow_deathMat [Fintype E] [DecidableEq E]
    (P : Pigments R) (W : Web C E) (a : E) :
    ∀ n : ℕ, (W.addCircle.dotMat P (some a)) ^ n ⬝ W.deathMat P =
      W.deathMat P ⬝ (W.dotMat P a) ^ n
  | 0 => by
    simp only [pow_zero, Matrix.one_mul, Matrix.mul_one]
  | n + 1 => by
    rw [pow_succ', pow_succ', Matrix.mul_assoc, dotMat_some_pow_deathMat P W a n,
      ← Matrix.mul_assoc, dotMat_some_deathMat, Matrix.mul_assoc]

/-- The difference `Y - X` also gives `+W.proj` on the zero-crossing normalization test,
confirming that the empty-braid test alone cannot distinguish `X + Y` from `Y - X`. -/
theorem cup_decoratedCap_diff [Fintype E] [DecidableEq E]
    (P : Pigments R) (W : Web C E) (a : E) :
    W.birthMat P ⬝ ((W.addCircle.dotMat P none - W.addCircle.dotMat P (some a)) ⬝
      W.deathMat P) = W.proj := by
  simp only [Matrix.mul_sub, Matrix.sub_mul, ← Matrix.mul_assoc,
    Web.birthMat_dotMat_some_deathMat, Web.birthMat_mul_dotMat_mul_deathMat, sub_zero]

/-- Both front and back zero-crossing sweep normalizations hold simultaneously on any `FoamCat`
object `X` and arc `a : X.E`. -/
theorem sweep_zeroCrossing_both {k : Type} [CommRing k] [Algebra k R] {P : Pigments R}
    (X : FoamCat P k C) (a : X.E) :
    X.birth ≫ X.sweepDecoratedCap a = 𝟙 X ∧ X.sweepDecoratedCup a ≫ X.death = 𝟙 X :=
  ⟨X.birth_sweepDecoratedCap a, X.sweepDecoratedCup_death a⟩

/-- Unified sweep-around package uniting `BigonRemoval`, `ContextGrading`, `R2AntiparallelSign`,
`RemovalSign`, and `ZeroCrossing` for a closed braid word `β` and orientation `o`. -/
structure SweepBigonGradingSignPackage {P : Pigments R} {k : Type} [CommRing k] [Algebra k R]
    {m : ℕ} (o : Bool) (β : List (Fin (m + 1) × Bool)) where
  /-- Front bottom-removal chain homotopy equivalence. -/
  frontEquiv : Cx.HEquiv (closedFront (P := P) (k := k) o (wordBelow β)).complex
    (bottomEnd false m (alternatingSides o)
      (frontWord (alternatingSides o ∘ Fin.succ) (braidLetters β))).complex
  /-- Front bottom removal bilateral transpose sign relation with involutive `frontRemovalSign`. -/
  front_bilateral :
    (∀ i j σ τ, ((bottomRemovals (P := P) (k := k) o β).inv.f j i).val τ σ =
        frontRemovalSign o β i * ((bottomRemovals o β).hom.f i j).val σ τ) ∧
      (∀ i j σ τ, ((bottomRemovals (P := P) (k := k) o β).hom.f i j).val σ τ =
        frontRemovalSign o β i * ((bottomRemovals o β).inv.f j i).val τ σ)
  /-- Back bottom removal bilateral transpose sign relation with involutive `backRemovalSign`. -/
  back_bilateral :
    (∀ i j σ τ, ((bottomRemovalsBack (P := P) (k := k) o β).inv.f j i).val τ σ =
        backRemovalSign o β i * ((bottomRemovalsBack o β).hom.f i j).val σ τ) ∧
      (∀ i j σ τ, ((bottomRemovalsBack (P := P) (k := k) o β).hom.f i j).val σ τ =
        backRemovalSign o β i * ((bottomRemovalsBack o β).inv.f j i).val τ σ)
  /-- Antiparallel RII transpose sign relation with `FoamCat.RII.orientedSign`. -/
  antiparallel_sign :
    TransposeSign
      (FoamCat.RII.antiparallelProjection (P := P) (k := k)).f
      (FoamCat.RII.antiparallelInclusion (P := P) (k := k)).f
      (FoamCat.RII.orientedSign (R := R))
  /-- Front and back `bottomStart` maps satisfy `SignOne`. -/
  bottomStart_signs :
    SignOne (bottomStart (P := P) (k := k) false o β) ∧
      SignOne (bottomStart (P := P) (k := k) true o β)
  /-- Zero-crossing normalization on every closed foam object and arc. -/
  zeroCrossing_norm : ∀ (X : FoamCat P k Empty) (a : X.E),
    X.birth ≫ X.sweepDecoratedCap a = 𝟙 X ∧ X.sweepDecoratedCup a ≫ X.death = 𝟙 X

/-- Canonical construction of `SweepBigonGradingSignPackage` for any closed braid word `β`. -/
def SweepBigonGradingSignPackage.ofBraid {P : Pigments R} {k : Type} [CommRing k] [Algebra k R]
    {m : ℕ} (o : Bool) (β : List (Fin (m + 1) × Bool)) :
    SweepBigonGradingSignPackage (P := P) (k := k) o β where
  frontEquiv := bottomRemovals o β
  front_bilateral := bottomRemovals_bilateral o β
  back_bilateral := bottomRemovalsBack_bilateral o β
  antiparallel_sign := antiparallel_transposeSign
  bottomStart_signs := ⟨bottomStart_sign false o β, bottomStart_sign true o β⟩
  zeroCrossing_norm := fun X a => sweep_zeroCrossing_both X a

end ZeroCrossingSection

end SweepAroundUnification

/-!
### Section 5: Master Cross-Leaf Unification & Grand Assembly
-/

section MasterCrossLeafAssembly

/-! #### 5.1 Closed disk-motion homology invariance & split-Künneth naturality -/

section DiskMotionKunnethBridge

variable {R : Type} [CommRing R] [Invertible (2 : R)]
  {k : Type} [Field k] [Algebra k R] {P : Pigments R}

/-- On closed diagrams, replacing the local signed evaluator of a `DiskMotionReading` by a
homotopic evaluator induces the exact same `k`-linear map on reduced link homology (both forward
and inverse). -/
theorem closed_diskMotion_mapFrom_eq
    {Event : {E : Type} → Diagram P k E → Diagram P k E → Type*}
    (readEvent readEvent' : ∀ {E : Type} {D D' : Diagram P k E},
      Event D D' → Cx.HEquiv D.complex D'.complex)
    (agree : ∀ {E : Type} {D D' : Diagram P k E} (e : Event D D'),
      Cx.Homotopic (readEvent e).hom (readEvent' e).hom)
    {D D' : Diagram P k Empty} (m : DiskMotionReading Event D D') :
    FoamCat.Reduced.mapFrom Diagram.vacuum (m.equiv readEvent).hom =
        FoamCat.Reduced.mapFrom Diagram.vacuum (m.equiv readEvent').hom ∧
      FoamCat.Reduced.mapFrom Diagram.vacuum (m.equiv readEvent).inv =
        FoamCat.Reduced.mapFrom Diagram.vacuum (m.equiv readEvent').inv :=
  ⟨FoamCat.Reduced.mapFrom_homotopic Diagram.vacuum
      (DiskMotionReading.equiv_homotopic readEvent readEvent' agree m),
    FoamCat.Reduced.mapFrom_homotopic Diagram.vacuum
      (diskMotion_equiv_homotopic_inv readEvent readEvent' agree m)⟩

/-- Binary split Künneth naturality for two closed `DiskMotionReading`s, simultaneously invariant
under changing the local signed evaluator up to chain homotopy. -/
theorem closed_diskMotion_splitKunneth_natural (hT : Transcendental k P.teeVal)
    {Event : {E : Type} → Diagram P k E → Diagram P k E → Type*}
    (readEvent readEvent' : ∀ {E : Type} {D D' : Diagram P k E},
      Event D D' → Cx.HEquiv D.complex D'.complex)
    (agree : ∀ {E : Type} {D D' : Diagram P k E} (e : Event D D'),
      Cx.Homotopic (readEvent e).hom (readEvent' e).hom)
    {D₁ D₁' D₂ D₂' : Diagram P k Empty}
    (m₁ : DiskMotionReading Event D₁ D₁') (m₂ : DiskMotionReading Event D₂ D₂') :
    FoamCat.Reduced.mapFrom Diagram.vacuum
        (closedTensor.tensorMap (m₁.equiv readEvent).hom (m₂.equiv readEvent).hom) ∘ₗ
        (closedSplitKunneth hT D₁.complex D₂.complex).toLinearMap =
      (closedSplitKunneth hT D₁'.complex D₂'.complex).toLinearMap ∘ₗ
        TensorProduct.map
          (FoamCat.Reduced.mapFrom Diagram.vacuum (m₁.equiv readEvent').hom)
          (FoamCat.Reduced.mapFrom Diagram.vacuum (m₂.equiv readEvent').hom) := by
  rw [(closed_diskMotion_mapFrom_eq readEvent readEvent' agree m₁).1.symm,
    (closed_diskMotion_mapFrom_eq readEvent readEvent' agree m₂).1.symm]
  exact closedSplitKunneth_natural hT (m₁.equiv readEvent).hom (m₂.equiv readEvent).hom

/-- `n`-ary split Künneth naturality for `n` closed `clipComposite` disk-motion readings, invariant
under homotopy replacement of the local signed evaluator. -/
theorem closed_clipComposite_splitKunnethN_natural (hT : Transcendental k P.teeVal)
    {Event : {E : Type} → Diagram P k E → Diagram P k E → Type*}
    (readEvent readEvent' : ∀ {E : Type} {D D' : Diagram P k E},
      Event D D' → Cx.HEquiv D.complex D'.complex)
    (agree : ∀ {E : Type} {D D' : Diagram P k E} (e : Event D D'),
      Cx.Homotopic (readEvent e).hom (readEvent' e).hom)
    {n : ℕ} (N : Fin n → ℕ) (D : Fin n → ℕ → Diagram P k Empty)
    (clips : ∀ i j, DiskMotionReading Event (D i j) (D i (j + 1))) :
    FoamCat.Reduced.mapFrom Diagram.vacuum
        (disjointUnionMap fun i =>
          ((DiskMotionReading.clipComposite (D i) (clips i) (N i)).equiv readEvent).hom) ∘ₗ
        (closedSplitKunnethN hT (fun i => (D i 0).complex)).toLinearMap =
      (closedSplitKunnethN hT (fun i => (D i (N i)).complex)).toLinearMap ∘ₗ
        PiTensorProduct.map (fun i =>
          FoamCat.Reduced.mapFrom Diagram.vacuum
            ((DiskMotionReading.clipComposite (D i) (clips i) (N i)).equiv readEvent').hom) := by
  have heq :
      (fun i => FoamCat.Reduced.mapFrom Diagram.vacuum
        ((DiskMotionReading.clipComposite (D i) (clips i) (N i)).equiv readEvent').hom) =
      (fun i => FoamCat.Reduced.mapFrom Diagram.vacuum
        ((DiskMotionReading.clipComposite (D i) (clips i) (N i)).equiv readEvent).hom) := by
    funext i
    exact (closed_diskMotion_mapFrom_eq readEvent readEvent' agree _).1.symm
  rw [heq]
  exact closedSplitKunnethN_natural hT (fun i =>
    ((DiskMotionReading.clipComposite (D i) (clips i) (N i)).equiv readEvent).hom)

/-- Every closed `SignOne` homotopy equivalence induces a `k`-linear equivalence on reduced link
homology that commutes with binary `closedSplitKunneth`. -/
theorem closed_signOne_kunneth_equiv (hT : Transcendental k P.teeVal)
    {K₁ K₁' K₂ K₂' : Cx (FoamCat P k Empty)}
    (e₁ : Cx.HEquiv K₁ K₁') (e₂ : Cx.HEquiv K₂ K₂')
    (_h₁ : SignOne e₁) (_h₂ : SignOne e₂) :
    FoamCat.Reduced.mapFrom Diagram.vacuum (closedTensor.tensorMap e₁.hom e₂.hom) ∘ₗ
        (closedSplitKunneth hT K₁ K₂).toLinearMap =
      (closedSplitKunneth hT K₁' K₂').toLinearMap ∘ₗ
        TensorProduct.map
          (FoamCat.Reduced.mapFromEquiv Diagram.vacuum e₁).toLinearMap
          (FoamCat.Reduced.mapFromEquiv Diagram.vacuum e₂).toLinearMap :=
  closedSplitKunneth_natural hT e₁.hom e₂.hom

/-- Both `bottomRemovals o β` and `bottomRemovalsBack o β` induce `k`-linear equivalences on
reduced link homology whose inverses are given by `mapFrom` of their bilateral-sign transposes. -/
theorem bottomRemovals_linkHomology_equiv {m : ℕ} (o : Bool) (β : List (Fin (m + 1) × Bool)) :
    (FoamCat.Reduced.mapFrom Diagram.vacuum (bottomRemovals (P := P) (k := k) o β).inv ∘ₗ
        FoamCat.Reduced.mapFrom Diagram.vacuum (bottomRemovals o β).hom = LinearMap.id) ∧
      (FoamCat.Reduced.mapFrom Diagram.vacuum (bottomRemovalsBack (P := P) (k := k) o β).inv ∘ₗ
        FoamCat.Reduced.mapFrom Diagram.vacuum (bottomRemovalsBack o β).hom = LinearMap.id) := by
  refine ⟨?_, ?_⟩
  · rw [← FoamCat.Reduced.mapFrom_comp,
      FoamCat.Reduced.mapFrom_homotopic Diagram.vacuum (bottomRemovals o β).hom_inv,
      FoamCat.Reduced.mapFrom_id]
  · rw [← FoamCat.Reduced.mapFrom_comp,
      FoamCat.Reduced.mapFrom_homotopic Diagram.vacuum (bottomRemovalsBack o β).hom_inv,
      FoamCat.Reduced.mapFrom_id]

end DiskMotionKunnethBridge

/-! #### 5.2 Cross-pillar master theorems & grand unification certificate -/

section GrandUnification

variable {k : Type} [Field k]

/-- Cross-pillar master theorem uniting `GridWinding`, `GridEventSigns`, `GridRegionSampling`,
and `ZeroCrossing`: simultaneous fine-mesh contour sampling preserves both `markedRead` and
`markedEdge` signs, agrees with rectilinear drawing signs under all translations and permutations,
and every foam object satisfies bilateral `+1` zero-crossing sweep normalization. -/
theorem grid_sampling_zeroCrossing_master {R : Type} [CommRing R] [Invertible (2 : R)]
    [Algebra k R] {P : Pigments R} {ι μ : Type*} [Finite ι] [Finite μ]
    (C : ι → TauCeti.Contour.Cycle) (z : μ → ℂ) (regular : ∀ i j, z j ∉ (C i).trace)
    (d : Drawing) (p t : Point) (X : FoamCat P k Empty) (a : X.E) :
    (∀ᶠ δ in 𝓝[>] 0, ∀ hδ : 0 < δ, ∃ q : μ → Point,
        (∀ j, z j ∈ TauCeti.Contour.gridSquare δ (q j)) ∧
        let grid i j := decide (regionWinding (occupied (contourRegion_compact (C i)) hδ) (q j) ≠ 0)
        let physical i j := decide (TauCeti.Contour.Cycle.windingNumber (z j) (C i) ≠ 0)
        ∀ blue red active p₀, markedRead grid blue red p₀ = markedRead physical blue red p₀ ∧
          markedEdge grid blue active red p₀ = markedEdge physical blue active red p₀) ∧
      ((d.translate t).dotSign (p + t) = d.dotSign p ∧
        (d.translate t).morseSign (p + t) = d.morseSign p) ∧
      (X.birth ≫ X.sweepDecoratedCap a = 𝟙 X ∧ X.sweepDecoratedCup a ≫ X.death = 𝟙 X) :=
  ⟨contour_signs C z regular, d.signs_translate t p, sweep_zeroCrossing_both X a⟩

/-- Cross-pillar master theorem uniting `DiskMotion`, `SignedR3Events`, `R3PlacedBlocks`,
`ContextGrading`, and `SplitKunneth`: in any closed exterior `H : DiagramContext P k (Fin 3) Empty`,
both uniform R3 round-trip disk-motion readings act as the identity on reduced link homology,
preserve internal and external MWW degrees, have diagonal `ProductBlock` entries with zero
off-diagonal spectator entries, and commute with binary `closedSplitKunneth`. -/
theorem diskMotion_r3_contextGrading_kunneth_master
    {R : Type} [CommRing R] [Invertible (2 : R)] [Algebra k R] {P : Pigments R}
    (hT : Transcendental k P.teeVal) (H : DiagramContext P k (Fin 3) Empty) (b : Bool)
    (L : Cx (FoamCat P k Empty)) :
    let hc : R3Input.Compatible b b b := by cases b <;> decide
    let m := (r3LeftRoundTripReading (P := P) (k := k) b b b hc).inContext H
    FoamCat.Reduced.mapFrom Diagram.vacuum (m.equiv (fun e => e.timeEquiv)).hom = LinearMap.id ∧
      (∀ s : Spectators H,
        ProductBlock ((H.map (X := R3Input.leftSigned b b b) (Y := R3Input.rightSigned b b b)
          (braidEquiv b).hom).f
          (vertex (X := R3Input.leftSigned b b b) H (R3Input.leftOriented b b b) s)
          (vertex (X := R3Input.rightSigned b b b) H (R3Input.rightOriented b b b) s))) ∧
      (FoamCat.Reduced.mapFrom Diagram.vacuum
          (closedTensor.tensorMap (m.equiv (fun e => e.timeEquiv)).hom (𝟙 L)) ∘ₗ
          (closedSplitKunneth hT (H.plug (R3Input.leftSigned b b b)).complex L).toLinearMap =
        (closedSplitKunneth hT (H.plug (R3Input.leftSigned b b b)).complex L).toLinearMap) := by
  let hc : R3Input.Compatible b b b := by cases b <;> decide
  let m := (r3LeftRoundTripReading (P := P) (k := k) b b b hc).inContext H
  have hhom : Cx.Homotopic (m.equiv (fun e => e.timeEquiv)).hom
      (𝟙 (H.plug (R3Input.leftSigned b b b)).complex) :=
    (r3RoundTripReadings_inContext_homotopic_id (P := P) (k := k) b b b hc H).1
  have hmap : FoamCat.Reduced.mapFrom Diagram.vacuum (m.equiv (fun e => e.timeEquiv)).hom =
      LinearMap.id := by
    rw [FoamCat.Reduced.mapFrom_homotopic Diagram.vacuum hhom, FoamCat.Reduced.mapFrom_id]
  refine ⟨hmap, fun s => (uniform_blocks b H s).1, ?_⟩
  have hnat := closedSplitKunneth_natural hT (m.equiv (fun e => e.timeEquiv)).hom (𝟙 L)
  rw [hmap, FoamCat.Reduced.mapFrom_id] at hnat
  simpa only [TensorProduct.map_id, LinearMap.comp_id] using hnat

/-- Grand unification certificate assembling all four pillars (all sixteen leaf modules of
`Gl2.Tangle.Movie` and `Gl2.Tangle.SweepAround`) into one coherent algebraic-geometric interface. -/
structure GridWindingSplitKunnethSweepCertificate (T : FunctorialGl2Theory k)
    (d : Drawing) (p : Point) (H : DiagramContext T.pigments k (Fin 3) Empty) (b : Bool)
    {m : ℕ} (o : Bool) (β : List (Fin (m + 1) × Bool)) where
  /-- Pillar 1: Grid winding, BHPW grid event signs, and simultaneous grid region sampling. -/
  gridSampling : GridBhpwSamplingPackage
  /-- Pillar 2: Disk motion readings, R3 placed blocks, signed R3 events, and context grading. -/
  r3Placement : DiskMotionR3PlacementPackage T.pigments k Empty H b
  /-- Pillar 3: Vacuum homology, arc vacuum comparison, split Künneth & monoidal coherence. -/
  kunnethCoherence : VacuumSplitKunnethCoherencePackage T
  /-- Pillar 4: Bigon removal, context grading, antiparallel R2 & bottom removal signs,
  and zero-crossing normalization. -/
  sweepSigns : SweepBigonGradingSignPackage (P := T.pigments) (k := k) o β
  /-- Cross-pillar consistency: `gridSampling` tracks the exact drawing and probe `(d, p)`. -/
  grid_eq : gridSampling.drawing = d ∧ gridSampling.probe = p
  /-- Cross-pillar consistency: the placed R3 round-trip reading acts as identity on reduced
  link homology of `H.plug (leftSigned b b b)`. -/
  r3_homology_id :
    FoamCat.Reduced.mapFrom Diagram.vacuum
      (((r3LeftRoundTripReading (P := T.pigments) (k := k) b b b r3Placement.compat).inContext
        H).equiv (fun e => e.timeEquiv)).hom = LinearMap.id
  /-- Cross-pillar consistency: front and back bottom removals induce invertible homology maps. -/
  removals_invertible :
    (FoamCat.Reduced.mapFrom Diagram.vacuum
        (bottomRemovals (P := T.pigments) (k := k) o β).inv ∘ₗ
      FoamCat.Reduced.mapFrom Diagram.vacuum
        (bottomRemovals (P := T.pigments) (k := k) o β).hom = LinearMap.id) ∧
    (FoamCat.Reduced.mapFrom Diagram.vacuum
        (bottomRemovalsBack (P := T.pigments) (k := k) o β).inv ∘ₗ
      FoamCat.Reduced.mapFrom Diagram.vacuum
        (bottomRemovalsBack (P := T.pigments) (k := k) o β).hom = LinearMap.id)

/-- Canonical grand-assembly constructor uniting all sixteen `Gl2.Tangle` movie and sweep-around
leaves for any `FunctorialGl2Theory k`, rectilinear slice `(d, p)`, closed R3 exterior `H`,
uniform sign `b`, and closed braid word `β`. -/
def GridWindingSplitKunnethSweepCertificate.build (T : FunctorialGl2Theory k)
    (d : Drawing) (p : Point) (H : DiagramContext T.pigments k (Fin 3) Empty) (b : Bool)
    {m : ℕ} (o : Bool) (β : List (Fin (m + 1) × Bool)) :
    GridWindingSplitKunnethSweepCertificate T d p H b o β where
  gridSampling := GridBhpwSamplingPackage.ofDrawing d p
  r3Placement := DiskMotionR3PlacementPackage.build H b
  kunnethCoherence := VacuumSplitKunnethCoherencePackage.ofTheory T
  sweepSigns := SweepBigonGradingSignPackage.ofBraid o β
  grid_eq := ⟨rfl, rfl⟩
  r3_homology_id := by
    let P3 := DiskMotionR3PlacementPackage.build H b
    rw [FoamCat.Reduced.mapFrom_homotopic Diagram.vacuum P3.roundTrips_id.1,
      FoamCat.Reduced.mapFrom_id]
  removals_invertible := bottomRemovals_linkHomology_equiv o β

end GrandUnification

end MasterCrossLeafAssembly

end ExoticS4.Lib.Gl2.Tangle.Movie.GridWindingSplitKunnethSweepAssembly
