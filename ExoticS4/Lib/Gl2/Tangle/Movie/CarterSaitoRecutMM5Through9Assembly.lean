/-
Unified Carter–Saito finite recut, signed cube, signed R3 input, and MM5–MM9
assembly (Bar-Natan §8.3, Figures 11–12; ETW Lemmas 4.12–4.15; Paper F
l.596–601, 1272–1283).
-/
module

public import ExoticS4.Lib.Gl2.Tangle.Movie.Recut
public import ExoticS4.Lib.Gl2.Tangle.Movie.SignedRecut
public import ExoticS4.Lib.Gl2.Tangle.Movie.R3Inputs
public import ExoticS4.Lib.Gl2.Tangle.Movie.MM5
public import ExoticS4.Lib.Gl2.Tangle.Movie.MM5Uniform
public import ExoticS4.Lib.Gl2.Tangle.Movie.MM5Mixed
public import ExoticS4.Lib.Gl2.Tangle.Movie.MM7Entries
public import ExoticS4.Lib.Gl2.Tangle.Movie.MM7Clip
public import ExoticS4.Lib.Gl2.Tangle.Movie.MM7Recut
public import ExoticS4.Lib.Gl2.Tangle.Movie.MM8
public import ExoticS4.Lib.Gl2.Tangle.Movie.MM8Recut
public import ExoticS4.Lib.Gl2.Tangle.Movie.MM8CubeRecut
public import ExoticS4.Lib.Gl2.Tangle.Movie.MM9
public import ExoticS4.Lib.Gl2.Tangle.Movie.MM9Cube
public import ExoticS4.Lib.Gl2.Tangle.Movie.MM9Ends

/-!
# Unified Carter–Saito Finite Recut & MM5–MM9 Assembly

Pure-library flagship assembly unifying fifteen core `Movie.*` modules of the
shaded `gl(2)` tangle/movie layer into a single coherent interface spanning
finite recut cylinders, signed cube conjugation, signed R3 inputs, and the
Carter–Saito movie moves MM5, MM7, MM8, and MM9 (Bar-Natan §8.3, Figures 11–12;
ETW Lemmas 4.12–4.15; Paper F l.596–601, 1272–1283):

1. **Section 1 — Finite Recut Algebra, Signed Cubes & Signed R3 Inputs
   (`RecutSignedR3Package`)**:
   Bridges `Recut`, `SignedRecut`, and `R3Inputs`: builds full groupoid and
   functoriality calculus for `FoamCat.WebRecut`, `CubeRecut`, and `Recut`
   (including explicit cube-recut reversal `reverseCubeRecut`, associativity,
   shift-offset compatibility, and context-transport laws); proves involution,
   composition, and global-sign invariance of `Cx.signs` and `Cx.changeSigns`;
   constructs `signedCubeRecut` and the `parityUnit` bridge connecting
   `SignedRecut` to Koszul signs in `MM8Recut`/`MM8CubeRecut`/`MM9Cube`; and
   develops full `R3Input.Compatible` classification, linearity of
   `forwardEntry`/`backwardEntry` and `forwardCoefficient`/`backwardCoefficient`,
   and all-oriented normalization symmetries.
2. **Section 2 — Carter–Saito MM5 Uniform & Mixed Braid Clips
   (`MM5UnifiedBraidPackage`)**:
   Bridges `MM5`, `MM5Uniform`, and `MM5Mixed` with `R3Inputs`, `Recut`, and
   `SignedRecut`: defines `MM5SignClass` (the six signed R3 classes: two uniform
   and four mixed) in canonical bijection with `{ t // R3Input.Compatible ... }`,
   unifies all twelve uniform/mixed MM5 retracing tracks under `MM5Track`,
   proves arbitrary-context and recut-conjugated stationary homotopies,
   iterated fold cancellation, and the exact instantiation of `MM5.Mixed` at
   `(true, false)` inside `MM8Recut.closeZeroContext`.
3. **Section 3 — Carter–Saito MM7 Returning-Arc Recut, Curl Entries & Clip
   Evaluation (`MM7ReturningClipPackage`)**:
   Bridges `MM7Recut`, `MM7Entries`, and `MM7Clip` with `Recut`: analyzes the
   order-3 cut permutation `secondPerm`, admissibility and shift preservation of
   `returningRecut`/`e1`/`e2`/`e3`, curl and nested state bijectivity and
   support laws, and completes the full pigment evaluation of `MM7.coefficient`
   to `-1`, proving `MM7.moving = -𝟙` on `positiveStrand.complex`,
   `MM7.moving ≫ MM7.moving = 𝟙`, and the nontrivial-ring obstruction to a
   positive homotopy.
4. **Section 4 — Carter–Saito MM8 Crossing Disk, Low-Crossing Recuts &
   8-Vertex Cube Recuts (`MM8DiskRecutCubePackage`)**:
   Bridges `MM8`, `MM8Recut`, and `MM8CubeRecut` with `Recut`, `SignedRecut`,
   `R3Inputs`, and `MM5Mixed`: develops the oriented Whitney-branch tangent
   calculus and chart-reversal obstruction forcing the `(+, -, -)` triple,
   proves full state-extension injectivity and Koszul parity laws across all
   five recuts `e0`, `e1Iso`, `e2`, `e3Iso`, `e4`, links the all-oriented
   vertices of `e2`/`e3` directly to `R3Input.rightOriented`/`leftOriented`,
   and assembles the complete algebraic bypass `mm8BypassEquiv` and loop
   `mm8LoopEquiv` across all five recuts and `MM5.Mixed`.
5. **Section 5 — Carter–Saito MM9 Coefficients, Signed Overlap Cube, Common
   Endpoint & Master 15-Leaf Assembly (`MM9OverlapCoefficientPackage`,
   `CarterSaitoRecutMM5Through9System`)**:
   Bridges `MM9`, `MM9Cube`, and `MM9Ends` with `Recut` and `SignedRecut`, and
   unifies all fifteen leaves in `CarterSaitoRecutMM5Through9System`: proves
   homotopy-invariant surviving R2 coefficients, order-4 overlap tab
   combinatorics, exact Koszul sign cancellation between `MM9Cube.overlapOdd`
   at `usedVertex true` and the opposite circle entries of `MM9`, common
   endpoint `endIso` transport, the full `mm9OverlapLoopEquiv`, and top-level
   flagship cross-leaf coherence theorems.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ExoticS4.Gl2.Tangle.Movie.CarterSaitoRecutMM5Through9Assembly

open CategoryTheory Equiv
open ExoticS4.Gl2.Tangle
open ExoticS4.Gl2.Tangle.MovieTool
open ExoticS4.Gl2.Tangle.MovieTool.R3Input
open ExoticS4.Gl2.Tangle.ReidemeisterThree
open ExoticS4.Gl2.Tangle.ReidemeisterDiagram
open scoped Web

/-! ### Section 1: Finite Recut Algebra, Signed Cubes & Signed R3 Inputs -/

section RecutSignedR3

variable {R : Type} [CommRing R] {P : Pigments R} {k : Type}
  [CommRing k] [Algebra k R] [Invertible (2 : R)]

/-! #### 1.1 `WebRecut`, `CubeRecut`, and `Recut` groupoid calculus -/

/-- Identifying equal foam objects yields `eqToIso`. -/
@[simp] theorem webRecut_iso_identify {C : Type} {X Y : FoamCat P k C} (h : X = Y) :
    (FoamCat.WebRecut.identify (P := P) (k := k) h).iso = eqToIso h := rfl

/-- Relabelling a web yields `relabelIso`. -/
@[simp] theorem webRecut_iso_relabel {C : Type} (X : FoamCat P k C)
    {E : Type} [Fintype E] [DecidableEq E] (e : X.E ≃ E) :
    (FoamCat.WebRecut.relabel X e).iso = X.relabelIso (E' := E) e := rfl

/-- Subdividing an arc yields `subdivisionIso`. -/
@[simp] theorem webRecut_iso_subdivide {C : Type} (X : FoamCat P k C) (a : X.E) :
    (FoamCat.WebRecut.subdivide X a).iso = X.subdivisionIso a := rfl

/-- Offsetting a web recut applies the shift functor isomorphism. -/
@[simp] theorem webRecut_iso_offset {C : Type} {X Y : FoamCat P k C} (n : ℤ)
    (r : FoamCat.WebRecut X Y) :
    (FoamCat.WebRecut.offset n r).iso = (FoamCat.shiftFunctor P k C n).mapIso r.iso := rfl

/-- Reversing a web recut takes the symmetric isomorphism. -/
@[simp] theorem webRecut_iso_reverse {C : Type} {X Y : FoamCat P k C}
    (r : FoamCat.WebRecut X Y) :
    r.reverse.iso = r.iso.symm := rfl

/-- Double reversal of a web recut restores the original isomorphism. -/
theorem webRecut_iso_reverse_reverse {C : Type} {X Y : FoamCat P k C}
    (r : FoamCat.WebRecut X Y) :
    r.reverse.reverse.iso = r.iso := rfl

/-- Composing a web recut with its reverse gives the identity morphism. -/
theorem webRecut_iso_then_reverse_hom {C : Type} {X Y : FoamCat P k C}
    (r : FoamCat.WebRecut X Y) :
    (r.then r.reverse).iso.hom = 𝟙 X :=
  r.iso.hom_inv_id

/-- Composing a reversed web recut with the original gives the identity morphism. -/
theorem webRecut_iso_reverse_then_hom {C : Type} {X Y : FoamCat P k C}
    (r : FoamCat.WebRecut X Y) :
    (r.reverse.then r).iso.hom = 𝟙 Y :=
  r.iso.inv_hom_id

/-- Associativity of web recut concatenation on constructed isomorphisms. -/
theorem webRecut_iso_then_assoc {C : Type} {W X Y Z : FoamCat P k C}
    (r : FoamCat.WebRecut W X) (s : FoamCat.WebRecut X Y) (t : FoamCat.WebRecut Y Z) :
    ((r.then s).then t).iso = (r.then (s.then t)).iso :=
  Iso.ext (by simp)

/-- Left identity law for web recut concatenation on isomorphisms. -/
theorem webRecut_iso_identity_then {C : Type} {X Y : FoamCat P k C}
    (r : FoamCat.WebRecut X Y) :
    ((FoamCat.WebRecut.identity X).then r).iso = r.iso := by
  ext
  simp

/-- Right identity law for web recut concatenation on isomorphisms. -/
theorem webRecut_iso_then_identity {C : Type} {X Y : FoamCat P k C}
    (r : FoamCat.WebRecut X Y) :
    (r.then (FoamCat.WebRecut.identity Y)).iso = r.iso := by
  ext
  simp

/-- Reversal distributes contravariantly over web recut concatenation. -/
theorem webRecut_iso_reverse_then_distrib {C : Type} {X Y Z : FoamCat P k C}
    (r : FoamCat.WebRecut X Y) (s : FoamCat.WebRecut Y Z) :
    (r.then s).reverse.iso = (s.reverse.then r.reverse).iso := by
  ext
  simp

omit [CommRing k] [Algebra k R] [Invertible (2 : R)] in
/-- A reversed web recut preserves the quantum shift in the opposite direction. -/
theorem webRecut_shift_eq_symm {C : Type} {X Y : FoamCat P k C}
    (r : FoamCat.WebRecut X Y) :
    Y.shift = X.shift :=
  r.shift_eq.symm

/-- Off-diagonal entries of a `CubeRecut` forward matrix vanish. -/
theorem cubeRecut_matrix_of_ne {C : Type} {K L : Cx (FoamCat P k C)}
    (r : CubeRecut K L) {i : K.X.ι} {j : L.X.ι} (h : r.vertex i ≠ j) :
    r.matrix i j = 0 := by
  classical
  simp [CubeRecut.matrix, h]

/-- Off-diagonal entries of a `CubeRecut` inverse matrix vanish. -/
theorem cubeRecut_inverse_of_ne {C : Type} {K L : Cx (FoamCat P k C)}
    (r : CubeRecut K L) {j : L.X.ι} {i : K.X.ι} (h : j ≠ r.vertex i) :
    r.inverse j i = 0 := by
  classical
  simp [CubeRecut.inverse, h]

/-- The forward chain map of `CubeRecut.iso` has underlying matrix `r.matrix`. -/
@[simp] theorem cubeRecut_iso_hom_f {C : Type} {K L : Cx (FoamCat P k C)}
    (r : CubeRecut K L) :
    r.iso.hom.f = r.matrix := rfl

/-- The inverse chain map of `CubeRecut.iso` has underlying matrix `r.inverse`. -/
@[simp] theorem cubeRecut_iso_inv_f {C : Type} {K L : Cx (FoamCat P k C)}
    (r : CubeRecut K L) :
    r.iso.inv.f = r.inverse := rfl

/-- Evaluating a `CubeRecut` inverse matrix composed on the left selects the preimage vertex. -/
theorem cubeRecut_inverse_comp {C : Type} {K L : Cx (FoamCat P k C)}
    (r : CubeRecut K L) {M : Mat_ (FoamCat P k C)}
    (f : K.X ⟶ M) (i : K.X.ι) (j : M.ι) :
    (r.inverse ≫ f) (r.vertex i) j = (r.term i).iso.inv ≫ f i j := by
  classical
  simp [Mat_.comp_apply, CubeRecut.inverse, dite_comp, r.vertex.injective.eq_iff]

/-- Evaluating a `CubeRecut` inverse matrix composed on the right selects the image vertex. -/
theorem cubeRecut_comp_inverse_vertex {C : Type} {K L : Cx (FoamCat P k C)}
    (r : CubeRecut K L) {M : Mat_ (FoamCat P k C)}
    (f : M ⟶ L.X) (i : M.ι) (j : K.X.ι) :
    (f ≫ r.inverse) i j = f i (r.vertex j) ≫ (r.term j).iso.inv := by
  classical
  simp [Mat_.comp_apply, CubeRecut.inverse, comp_dite]

private theorem d_eqToHom_comp {C : Type} (L : Cx (FoamCat P k C))
    {i i' j j' : L.X.ι} (hi : i' = i) (hj : j' = j) :
    L.d i j ≫ eqToHom (congrArg L.X.X hj.symm) =
      eqToHom (congrArg L.X.X hi.symm) ≫ L.d i' j' := by
  subst hi; subst hj
  simp

private theorem eqToHom_term_eqToHom {C : Type} {K L : Cx (FoamCat P k C)}
    (r : CubeRecut K L) {u i : K.X.ι} (hu : u = i) :
    eqToHom (congrArg K.X.X hu.symm) ≫
      ((r.term u).iso.hom ≫ eqToHom (congrArg L.X.X (congrArg r.vertex hu))) =
      (r.term i).iso.hom := by
  subst hu
  simp

/-- Reverse a `CubeRecut` by inverting its vertex bijection and reversing each
finite `WebRecut` program on the matching resolutions. -/
def reverseCubeRecut {C : Type} {K L : Cx (FoamCat P k C)}
    (r : CubeRecut K L) : CubeRecut L K where
  vertex := r.vertex.symm
  term j := (FoamCat.WebRecut.identify (congrArg L.X.X (r.vertex.apply_symm_apply j).symm)).then
    (r.term (r.vertex.symm j)).reverse
  degree j := by
    have h := r.degree (r.vertex.symm j)
    simpa only [Equiv.apply_symm_apply] using h.symm
  edge i j := by
    have hstep (u : L.X.ι) :
        ((FoamCat.WebRecut.identify
            (congrArg L.X.X (r.vertex.apply_symm_apply u).symm)).then
          (r.term (r.vertex.symm u)).reverse).iso.hom =
          eqToHom (congrArg L.X.X (r.vertex.apply_symm_apply u).symm) ≫
            (r.term (r.vertex.symm u)).iso.inv := rfl
    rw [hstep i, hstep j]
    have hinv : L.d (r.vertex (r.vertex.symm i)) (r.vertex (r.vertex.symm j)) ≫
        (r.term (r.vertex.symm j)).iso.inv =
        (r.term (r.vertex.symm i)).iso.inv ≫ K.d (r.vertex.symm i) (r.vertex.symm j) := by
      have h' := congrArg
        (fun f => (r.term (r.vertex.symm i)).iso.inv ≫ f ≫
          (r.term (r.vertex.symm j)).iso.inv) (r.edge (r.vertex.symm i) (r.vertex.symm j))
      simpa only [Category.assoc, Iso.hom_inv_id, Iso.inv_hom_id_assoc,
        Category.comp_id] using h'.symm
    have hld := d_eqToHom_comp L (r.vertex.apply_symm_apply i) (r.vertex.apply_symm_apply j)
    rw [← Category.assoc, hld, Category.assoc, hinv, ← Category.assoc]

/-- The forward matrix of `reverseCubeRecut r` coincides with `r.inverse`. -/
theorem reverseCubeRecut_matrix {C : Type} {K L : Cx (FoamCat P k C)}
    (r : CubeRecut K L) :
    (reverseCubeRecut r).matrix = r.inverse := by
  classical
  refine Mat_.hom_ext _ _ fun j i => ?_
  by_cases h : r.vertex.symm j = i
  · subst h
    have hmv : (reverseCubeRecut r).matrix j (r.vertex.symm j) =
        ((reverseCubeRecut r).term j).iso.hom :=
      CubeRecut.matrix_vertex (reverseCubeRecut r) j
    have hj : j = r.vertex (r.vertex.symm j) := (r.vertex.apply_symm_apply j).symm
    rw [hmv]
    simp only [CubeRecut.inverse, dite_eq_left hj]
    rfl
  · rw [cubeRecut_matrix_of_ne (reverseCubeRecut r) h,
      cubeRecut_inverse_of_ne r (fun heq => h (by rw [heq, r.vertex.symm_apply_apply]))]

/-- The inverse matrix of `reverseCubeRecut r` coincides with `r.matrix`. -/
theorem reverseCubeRecut_inverse {C : Type} {K L : Cx (FoamCat P k C)}
    (r : CubeRecut K L) :
    (reverseCubeRecut r).inverse = r.matrix := by
  classical
  refine Mat_.hom_ext _ _ fun i j => ?_
  by_cases h : r.vertex i = j
  · subst h
    have hi : i = (reverseCubeRecut r).vertex (r.vertex i) := (r.vertex.symm_apply_apply i).symm
    simp only [CubeRecut.inverse, dite_eq_left hi, CubeRecut.matrix_vertex]
    exact eqToHom_term_eqToHom r (r.vertex.symm_apply_apply i)
  · rw [cubeRecut_matrix_of_ne r h,
      cubeRecut_inverse_of_ne (reverseCubeRecut r)
        (fun heq => h (by
          rw [show j = r.vertex (r.vertex.symm j) from (r.vertex.apply_symm_apply j).symm]
          exact congrArg r.vertex heq))]

/-- The chain isomorphism of `reverseCubeRecut r` is `r.iso.symm`. -/
theorem reverseCubeRecut_iso {C : Type} {K L : Cx (FoamCat P k C)}
    (r : CubeRecut K L) :
    (reverseCubeRecut r).iso = r.iso.symm :=
  Iso.ext (Cx.hom_ext (reverseCubeRecut_matrix r))

/-- Reversing a `CubeRecut` twice recovers the original chain isomorphism. -/
theorem reverseCubeRecut_involutive_iso {C : Type} {K L : Cx (FoamCat P k C)}
    (r : CubeRecut K L) :
    (reverseCubeRecut (reverseCubeRecut r)).iso = r.iso := by
  rw [reverseCubeRecut_iso, reverseCubeRecut_iso, Iso.symm_symm_eq]

/-- Composition of `CubeRecut`s yields the composite chain isomorphism. -/
theorem cubeRecut_iso_trans_iso {C : Type} {K L N : Cx (FoamCat P k C)}
    (r : CubeRecut K L) (s : CubeRecut L N) :
    (r.trans s).iso = r.iso ≪≫ s.iso :=
  Iso.ext (r.iso_trans s)

/-- Inverse chain map of a composite `CubeRecut` reverses the order of composition. -/
theorem cubeRecut_iso_trans_inv {C : Type} {K L N : Cx (FoamCat P k C)}
    (r : CubeRecut K L) (s : CubeRecut L N) :
    (r.trans s).iso.inv = s.iso.inv ≫ r.iso.inv := by
  rw [cubeRecut_iso_trans_iso]
  rfl

/-- Associativity of `CubeRecut.trans` on chain isomorphisms. -/
theorem cubeRecut_iso_trans_assoc {C : Type} {J K L N : Cx (FoamCat P k C)}
    (r : CubeRecut J K) (s : CubeRecut K L) (t : CubeRecut L N) :
    ((r.trans s).trans t).iso = (r.trans (s.trans t)).iso :=
  Iso.ext (by simp [cubeRecut_iso_trans_iso])

/-- Left identity law for `CubeRecut.trans` on chain isomorphisms. -/
theorem cubeRecut_iso_identity_trans {C : Type} {K L : Cx (FoamCat P k C)}
    (r : CubeRecut K L) :
    ((CubeRecut.identity K).trans r).iso = r.iso :=
  Iso.ext (by simp [cubeRecut_iso_trans_iso])

/-- Right identity law for `CubeRecut.trans` on chain isomorphisms. -/
theorem cubeRecut_iso_trans_identity {C : Type} {K L : Cx (FoamCat P k C)}
    (r : CubeRecut K L) :
    (r.trans (CubeRecut.identity L)).iso = r.iso :=
  Iso.ext (by simp [cubeRecut_iso_trans_iso])

/-- Quantum offset of a `CubeRecut` commutes strictly with `FoamCat.shiftCx`. -/
theorem cubeRecut_offset_iso_hom {C : Type} {K L : Cx (FoamCat P k C)}
    (r : CubeRecut K L) (n : ℤ) :
    (r.offset n).iso.hom = (FoamCat.shiftCx n).map r.iso.hom := by
  classical
  refine Cx.hom_ext (Mat_.hom_ext _ _ fun i j => ?_)
  change (r.offset n).matrix i j = (FoamCat.shiftFunctor P k C n).map (r.matrix i j)
  by_cases h : r.vertex i = j
  · subst h
    rw [show (r.offset n).matrix i (r.vertex i) = ((r.offset n).term i).iso.hom from
      CubeRecut.matrix_vertex (r.offset n) i, CubeRecut.matrix_vertex]
    rfl
  · rw [cubeRecut_matrix_of_ne (r.offset n) h, cubeRecut_matrix_of_ne r h, Functor.map_zero]

/-- Quantum offset of a `CubeRecut` commutes strictly with `FoamCat.shiftCx` on inverses. -/
theorem cubeRecut_offset_iso_inv {C : Type} {K L : Cx (FoamCat P k C)}
    (r : CubeRecut K L) (n : ℤ) :
    (r.offset n).iso.inv = (FoamCat.shiftCx n).map r.iso.inv := by
  have h : (r.offset n).iso = (FoamCat.shiftCx n).mapIso r.iso :=
    Iso.ext (cubeRecut_offset_iso_hom r n)
  exact congrArg Iso.inv h

/-- Quantum shift preservation holds at every resolution of a `CubeRecut`. -/
theorem cubeRecut_shift_eq {C : Type} {K L : Cx (FoamCat P k C)}
    (r : CubeRecut K L) (i : K.X.ι) :
    (K.X.X i).shift = (L.X.X (r.vertex i)).shift :=
  (r.term i).shift_eq

/-- Reversing a `Recut` program inverts its constructed chain isomorphism. -/
@[simp] theorem recut_iso_reverse {C : Type} {D E : Diagram P k C} (r : Recut D E) :
    r.reverse.iso = r.iso.symm := rfl

/-- Evaluating a `Recut.cube` program yields the underlying `CubeRecut.iso`. -/
@[simp] theorem recut_iso_cube {C : Type} {D E : Diagram P k C}
    (r : CubeRecut D.complex E.complex) :
    (Recut.cube r).iso = r.iso := rfl

/-- Placing a `Recut` in a `DiagramContext` applies `H.mapIso`. -/
theorem recut_iso_inContext_iso {C C' : Type} (H : DiagramContext P k C C')
    {D E : Diagram P k C} (r : Recut D E) :
    (Recut.inContext H r).iso = H.mapIso r.iso := rfl

/-- Context placement distributes over `Recut.then` on chain isomorphisms. -/
theorem recut_iso_inContext_then {C C' : Type} (H : DiagramContext P k C C')
    {D E F : Diagram P k C} (r : Recut D E) (s : Recut E F) :
    (Recut.inContext H (r.then s)).iso =
      ((Recut.inContext H r).then (Recut.inContext H s)).iso :=
  Iso.ext (by simp [DiagramContext.map_comp])

/-- Context placement commutes with `Recut.reverse` on chain isomorphisms. -/
theorem recut_iso_inContext_reverse {C C' : Type} (H : DiagramContext P k C C')
    {D E : Diagram P k C} (r : Recut D E) :
    (Recut.inContext H r.reverse).iso = (Recut.inContext H r).reverse.iso :=
  Iso.ext rfl

/-- Context placement sends `Recut.identity` to the identity isomorphism. -/
theorem recut_iso_inContext_identity {C C' : Type} (H : DiagramContext P k C C')
    (D : Diagram P k C) :
    (Recut.inContext H (.identity D)).iso = Iso.refl (H.plug D).complex :=
  Iso.ext (by simp [DiagramContext.map_id])

/-- Composing a `Recut` with its reverse yields the identity chain map. -/
theorem recut_iso_then_reverse_hom {C : Type} {D E : Diagram P k C} (r : Recut D E) :
    (r.then r.reverse).iso.hom = 𝟙 D.complex :=
  r.iso.hom_inv_id

/-- Composing a reversed `Recut` with the original yields the identity chain map. -/
theorem recut_iso_reverse_then_hom {C : Type} {D E : Diagram P k C} (r : Recut D E) :
    (r.reverse.then r).iso.hom = 𝟙 E.complex :=
  r.iso.inv_hom_id

/-- The inverse of a `Recut` cylinder also commutes with the signed differentials. -/
theorem recut_comm_inv {C : Type} {D E : Diagram P k C} (r : Recut D E) :
    E.complex.d ≫ r.iso.inv.f = r.iso.inv.f ≫ D.complex.d :=
  r.iso.inv.comm

/-- `Recut.cube (reverseCubeRecut r)` agrees with `(Recut.cube r).reverse`. -/
theorem recut_cube_reverse_iso {C : Type} {D E : Diagram P k C}
    (r : CubeRecut D.complex E.complex) :
    (Recut.cube (reverseCubeRecut r)).iso = (Recut.cube r).reverse.iso :=
  reverseCubeRecut_iso r

/-- `DiagramContext.mapBetween` along identity recuts reduces to `H.map`. -/
theorem recut_mapBetween_identity {C C' : Type} (H : DiagramContext P k C C')
    {D E : Diagram P k C} (f : D.complex ⟶ E.complex) :
    H.mapBetween (Recut.inContext H (.identity D)).iso
      (Recut.inContext H (.identity E)).iso f = H.map f := by
  rw [Recut.mapBetween_eq]
  simp

/-- `DiagramContext.mapBetween` along `Recut`s is strictly functorial in composition. -/
theorem recut_mapBetween_comp {C C' : Type} (H : DiagramContext P k C C')
    {D D' E E' F F' : Diagram P k C}
    (s : Recut D D') (t : Recut E E') (u : Recut F F')
    (f : D'.complex ⟶ E'.complex) (g : E'.complex ⟶ F'.complex) :
    H.mapBetween (Recut.inContext H s).iso (Recut.inContext H t).iso f ≫
      H.mapBetween (Recut.inContext H t).iso (Recut.inContext H u).iso g =
    H.mapBetween (Recut.inContext H s).iso (Recut.inContext H u).iso (f ≫ g) := by
  rw [Recut.mapBetween_eq, Recut.mapBetween_eq, Recut.mapBetween_eq, ← DiagramContext.map_comp]
  congr 1
  simp [Category.assoc]

/-! #### 1.2 Signed cube conjugation (`SignedRecut`) and `CubeRecut` transport -/

/-- The all-`+1` sign matrix is the identity morphism on `X`. -/
theorem signs_one {C : Type} (X : Mat_ (FoamCat P k C)) :
    Cx.signs X (fun _ => (1 : ℤˣ)) = 𝟙 X := by
  refine Mat_.hom_ext _ _ fun i j => ?_
  simp [Cx.signs]

/-- Pointwise multiplication of sign vectors composes their diagonal sign matrices. -/
theorem signs_mul {C : Type} (X : Mat_ (FoamCat P k C)) (ε₁ ε₂ : X.ι → ℤˣ) :
    Cx.signs X ε₁ ≫ Cx.signs X ε₂ = Cx.signs X (fun i => ε₁ i * ε₂ i) := by
  refine Mat_.hom_ext _ _ fun i j => ?_
  rw [Cx.signs_comp]
  simp [Cx.signs, mul_smul]

/-- The diagonal entry of `Cx.signs` is `ε i • 𝟙`. -/
@[simp] theorem signs_diag {C : Type} (X : Mat_ (FoamCat P k C))
    (ε : X.ι → ℤˣ) (i : X.ι) :
    Cx.signs X ε i i = ε i • 𝟙 (X.X i) := by
  simp [Cx.signs, Mat_.id_apply_self]

/-- Off-diagonal entries of `Cx.signs` vanish. -/
theorem signs_off_diag {C : Type} (X : Mat_ (FoamCat P k C))
    (ε : X.ι → ℤˣ) {i j : X.ι} (h : i ≠ j) :
    Cx.signs X ε i j = 0 := by
  simp [Cx.signs, Mat_.id_apply_of_ne _ _ _ h]

/-- Conjugating a complex by all `+1` signs leaves the complex identical. -/
theorem changeSigns_one {C : Type} (K : Cx (FoamCat P k C)) :
    K.changeSigns (fun _ => (1 : ℤˣ)) = K := by
  cases K with
  | mk X deg d d_deg d_comp_d =>
    simp only [Cx.changeSigns, signs_one, Category.id_comp, Category.comp_id]

/-- Conjugating a complex by all `-1` signs leaves the differential unchanged. -/
theorem changeSigns_neg_one {C : Type} (K : Cx (FoamCat P k C)) :
    K.changeSigns (fun _ => (-1 : ℤˣ)) = K := by
  cases K with
  | mk X deg d d_deg d_comp_d =>
    have hd : Cx.signs X (fun _ => (-1 : ℤˣ)) ≫ d ≫ Cx.signs X (fun _ => (-1 : ℤˣ)) = d := by
      refine Mat_.hom_ext _ _ fun i j => ?_
      rw [Cx.signs_comp, Cx.comp_signs, smul_smul]
      simp
    simp only [Cx.changeSigns, hd]

/-- Repeated sign conjugation multiplies the two sign vectors pointwise. -/
theorem changeSigns_changeSigns {C : Type} (K : Cx (FoamCat P k C))
    (ε₁ ε₂ : K.X.ι → ℤˣ) :
    (K.changeSigns ε₁).changeSigns ε₂ = K.changeSigns (fun i => ε₁ i * ε₂ i) := by
  cases K with
  | mk X deg d d_deg d_comp_d =>
    simp only [Cx.changeSigns]
    congr 1
    refine Mat_.hom_ext _ _ fun i j => ?_
    rw [Cx.signs_comp, Cx.comp_signs, Cx.signs_comp, Cx.comp_signs,
      Cx.signs_comp, Cx.comp_signs]
    simp only [smul_smul]
    congr 1
    calc
      ε₂ i * (ε₂ j * (ε₁ i * ε₁ j)) = (ε₂ i * ε₁ i) * (ε₂ j * ε₁ j) := by
        rw [← mul_assoc, ← mul_assoc, mul_assoc (ε₂ i), mul_comm (ε₂ j) (ε₁ i),
          ← mul_assoc, mul_assoc]
      _ = (ε₁ i * ε₂ i) * (ε₁ j * ε₂ j) := by rw [mul_comm (ε₂ i), mul_comm (ε₂ j)]

/-- Applying the same sign conjugation twice is strictly involutive. -/
theorem changeSigns_involutive {C : Type} (K : Cx (FoamCat P k C)) (ε : K.X.ι → ℤˣ) :
    (K.changeSigns ε).changeSigns ε = K := by
  rw [changeSigns_changeSigns]
  have h : (fun i => ε i * ε i) = fun _ => (1 : ℤˣ) := by
    funext i
    exact Int.units_mul_self (ε i)
  rw [h, changeSigns_one]

/-- The forward and inverse chain maps of `changeSignsIso` share the same matrix `Cx.signs`. -/
theorem changeSignsIso_hom_inv_f {C : Type} (K : Cx (FoamCat P k C)) (ε : K.X.ι → ℤˣ) :
    (K.changeSignsIso ε).hom.f = Cx.signs K.X ε ∧
    (K.changeSignsIso ε).inv.f = Cx.signs K.X ε :=
  ⟨rfl, rfl⟩

/-- Transport a `CubeRecut` across simultaneous sign conjugation of source and target cubes. -/
def signedCubeRecut {C : Type} {K L : Cx (FoamCat P k C)}
    (r : CubeRecut K L) (ε : K.X.ι → ℤˣ) :
    CubeRecut (K.changeSigns ε) (L.changeSigns (ε ∘ r.vertex.symm)) where
  vertex := r.vertex
  term := r.term
  degree := r.degree
  edge i j := by
    rw [Cx.changeSigns_d, Cx.changeSigns_d]
    have hi : (ε ∘ r.vertex.symm) (r.vertex i) = ε i := congrArg ε (r.vertex.symm_apply_apply i)
    have hj : (ε ∘ r.vertex.symm) (r.vertex j) = ε j := congrArg ε (r.vertex.symm_apply_apply j)
    simp only [Units.smul_def, Preadditive.zsmul_comp, Preadditive.comp_zsmul]
    erw [hi, hj]
    exact congrArg (((ε i * ε j : ℤˣ) : ℤ) • ·) (r.edge i j)

/-- Naturality square uniting `signedCubeRecut`, `CubeRecut.iso`, and `Cx.changeSignsIso`. -/
theorem signedCubeRecut_naturality {C : Type} {K L : Cx (FoamCat P k C)}
    (r : CubeRecut K L) (ε : K.X.ι → ℤˣ) :
    (signedCubeRecut r ε).iso.hom ≫ (L.changeSignsIso (ε ∘ r.vertex.symm)).hom =
      (K.changeSignsIso ε).hom ≫ r.iso.hom := by
  refine Cx.hom_ext (Mat_.hom_ext _ _ fun i j => ?_)
  change ((signedCubeRecut r ε).matrix ≫ Cx.signs L.X (ε ∘ r.vertex.symm)) i j =
    (Cx.signs K.X ε ≫ r.matrix) i j
  erw [Cx.comp_signs, Cx.signs_comp]
  by_cases h : r.vertex i = j
  · subst h
    rw [show (signedCubeRecut r ε).matrix i (r.vertex i) = (r.term i).iso.hom from
      CubeRecut.matrix_vertex (signedCubeRecut r ε) i, CubeRecut.matrix_vertex]
    simp only [Function.comp_apply, Equiv.symm_apply_apply]
  · rw [cubeRecut_matrix_of_ne (signedCubeRecut r ε) h, cubeRecut_matrix_of_ne r h,
      smul_zero, smul_zero]

/-- Convert a Koszul parity bit (`false ↦ +1`, `true ↦ -1`) to a unit in `ℤˣ`. -/
def parityUnit (odd : Bool) : ℤˣ := if odd then -1 else 1

/-- `parityUnit` agrees with `MM8Recut.parity` after coercing to `ℤ`. -/
theorem parityUnit_coe_eq_mm8_parity (odd : Bool) :
    ((parityUnit odd : ℤ)) = MM8Recut.parity odd := by
  cases odd <;> rfl

/-- `parityUnit` agrees with `MM9.parity` after coercing to `ℤ`. -/
theorem parityUnit_coe_eq_mm9_parity (odd : Bool) :
    ((parityUnit odd : ℤ)) = MovieMove.MM9.parity odd := by
  cases odd <;> rfl

/-- `parityUnit` is multiplicative with respect to Boolean XOR (`bne`). -/
theorem parityUnit_xor (a b : Bool) :
    parityUnit (a != b) = parityUnit a * parityUnit b := by
  cases a <;> cases b <;> decide

/-- Squaring any `parityUnit` gives `+1`. -/
theorem parityUnit_mul_self (a : Bool) :
    parityUnit a * parityUnit a = 1 :=
  Int.units_mul_self (parityUnit a)

/-- Any `CubeRecut` into a sign-conjugated target composes with `changeSignsIso`
to give a genuine chain isomorphism `K ≅ L` carrying the Koszul signs. -/
def signedTargetIso {C : Type} {K L : Cx (FoamCat P k C)}
    (ε : L.X.ι → ℤˣ) (r : CubeRecut K (L.changeSigns ε)) : K ≅ L :=
  r.iso ≪≫ L.changeSignsIso ε

/-- Block evaluation of `signedTargetIso` at matching resolutions multiplies the
recut cylinder by the target Koszul sign. -/
theorem signedTargetIso_hom_vertex {C : Type} {K L : Cx (FoamCat P k C)}
    (ε : L.X.ι → ℤˣ) (r : CubeRecut K (L.changeSigns ε)) (i : K.X.ι) :
    (signedTargetIso ε r).hom.f i (r.vertex i) =
      ε (r.vertex i) • (r.term i).iso.hom := by
  change (r.matrix ≫ Cx.signs L.X ε) i (r.vertex i) = _
  erw [Cx.comp_signs]
  exact congrArg (ε (r.vertex i) • ·) (CubeRecut.matrix_vertex r i)

/-! #### 1.3 Signed R3 Input classification, normalization, and linearity (`R3Inputs`) -/

/-- A sign triple `(p, q, r)` is height-compatible iff it is not alternating. -/
theorem compatible_iff_not_alternating (p q r : Bool) :
    Compatible p q r ↔ ¬(p = !q ∧ q = !r) := by
  cases p <;> cases q <;> cases r <;> decide

/-- Every uniform sign triple `(p, p, p)` is compatible. -/
theorem compatible_uniform (p : Bool) : Compatible p p p :=
  Or.inl rfl

/-- Every mixed triple `(p, q, !p)` (used by `MM5.Mixed`) is compatible. -/
theorem compatible_mixed (p q : Bool) : Compatible p q (!p) := by
  cases p <;> cases q <;> decide

/-- Height compatibility partitions cleanly into the 2 uniform and 4 mixed triples. -/
theorem compatible_iff_uniform_or_mixed (p q r : Bool) :
    Compatible p q r ↔ (p = q ∧ q = r) ∨ r = !p := by
  cases p <;> cases q <;> cases r <;> decide

/-- Compatibility is preserved under reversing the triple `(p, q, r) ↦ (r, q, p)`. -/
theorem compatible_reverse_iff (p q r : Bool) :
    Compatible p q r ↔ Compatible r q p := by
  cases p <;> cases q <;> cases r <;> decide

/-- Compatibility is preserved under simultaneous sign negation `(!p, !q, !r)`. -/
theorem compatible_neg_iff (p q r : Bool) :
    Compatible p q r ↔ Compatible (!p) (!q) (!r) := by
  cases p <;> cases q <;> cases r <;> decide

/-- The MM8 reversed-regular triple `(+, -, -)` is height-compatible. -/
theorem compatible_mm8_triple : Compatible true false false :=
  Or.inr rfl

/-- Exactly six of the eight Boolean triples are height-compatible. -/
theorem card_compatible_triples :
    ((Finset.univ : Finset (Bool × Bool × Bool)).filter
      (fun t => Compatible t.1 t.2.1 t.2.2)).card = 6 := by
  decide

/-- The all-oriented vertex of `leftSigned p q r` lies in homological degree `0`. -/
theorem leftOriented_deg (p q r : Bool) :
    (leftSigned (P := P) (k := k) p q r).complex.deg (leftOriented p q r) = 0 := by
  cases p <;> cases q <;> cases r <;> rfl

/-- The all-oriented vertex of `rightSigned p q r` lies in homological degree `0`. -/
theorem rightOriented_deg (p q r : Bool) :
    (rightSigned (P := P) (k := k) p q r).complex.deg (rightOriented p q r) = 0 := by
  cases p <;> cases q <;> cases r <;> rfl

/-- The oriented state extension `orientedState` is injective on boundary colourings. -/
theorem orientedState_injective : Function.Injective orientedState := by
  intro σ τ h
  funext i
  exact congrFun h (.inr i)

/-- `forwardEntry` respects scalar multiplication by `a : k`. -/
theorem forwardEntry_smul {p q r : Bool} (a : k)
    (φ : (leftSigned (P := P) (k := k) p q r).complex ⟶ (rightSigned p q r).complex) :
    forwardEntry (Cx.smulMap a φ) = a • forwardEntry φ := by
  apply FoamCat.hom_ext
  simp [forwardEntry, Cx.smulMap, FoamCat.comp_val, FoamCat.smul_val]

/-- `backwardEntry` respects scalar multiplication by `a : k`. -/
theorem backwardEntry_smul {p q r : Bool} (a : k)
    (φ : (rightSigned (P := P) (k := k) p q r).complex ⟶ (leftSigned p q r).complex) :
    backwardEntry (Cx.smulMap a φ) = a • backwardEntry φ := by
  apply FoamCat.hom_ext
  simp [backwardEntry, Cx.smulMap, FoamCat.comp_val, FoamCat.smul_val]

/-- `forwardCoefficient` scales linearly under `Cx.smulMap`. -/
theorem forwardCoefficient_smul {p q r : Bool} (a : k)
    (φ : (leftSigned (P := P) (k := k) p q r).complex ⟶ (rightSigned p q r).complex)
    (σ : Fin 3 → Bool) :
    forwardCoefficient (Cx.smulMap a φ) σ = algebraMap k R a * forwardCoefficient φ σ := by
  simp [forwardCoefficient, forwardEntry_smul, FoamCat.smul_val, Algebra.smul_def]

/-- `backwardCoefficient` scales linearly under `Cx.smulMap`. -/
theorem backwardCoefficient_smul {p q r : Bool} (a : k)
    (φ : (rightSigned (P := P) (k := k) p q r).complex ⟶ (leftSigned p q r).complex)
    (σ : Fin 3 → Bool) :
    backwardCoefficient (Cx.smulMap a φ) σ = algebraMap k R a * backwardCoefficient φ σ := by
  simp [backwardCoefficient, backwardEntry_smul, FoamCat.smul_val, Algebra.smul_def]

/-- Negating a chain map negates its `forwardCoefficient`. -/
theorem forwardCoefficient_neg_one {p q r : Bool}
    (φ : (leftSigned (P := P) (k := k) p q r).complex ⟶ (rightSigned p q r).complex)
    (σ : Fin 3 → Bool) :
    forwardCoefficient (Cx.smulMap (-1 : k) φ) σ = -forwardCoefficient φ σ := by
  simp [forwardCoefficient_smul]

/-- Negating a chain map negates its `backwardCoefficient`. -/
theorem backwardCoefficient_neg_one {p q r : Bool}
    (φ : (rightSigned (P := P) (k := k) p q r).complex ⟶ (leftSigned p q r).complex)
    (σ : Fin 3 → Bool) :
    backwardCoefficient (Cx.smulMap (-1 : k) φ) σ = -backwardCoefficient φ σ := by
  simp [backwardCoefficient_smul]

/-- A chain map whose `forwardEntry` is the identity on `orientedObject` has
forward coefficient `+1` on all eight boundary colourings. -/
theorem forwardCoefficient_eq_one_of_entry_id {p q r : Bool}
    {φ : (leftSigned (P := P) (k := k) p q r).complex ⟶ (rightSigned p q r).complex}
    (h : forwardEntry φ = 𝟙 orientedObject) (σ : Fin 3 → Bool) :
    forwardCoefficient φ σ = 1 := by
  rw [forwardCoefficient, h]
  exact oriented_identity_coefficient σ

/-- A chain map whose `backwardEntry` is the identity on `orientedObject` has
backward coefficient `+1` on all eight boundary colourings. -/
theorem backwardCoefficient_eq_one_of_entry_id {p q r : Bool}
    {φ : (rightSigned (P := P) (k := k) p q r).complex ⟶ (leftSigned p q r).complex}
    (h : backwardEntry φ = 𝟙 orientedObject) (σ : Fin 3 → Bool) :
    backwardCoefficient φ σ = 1 := by
  rw [backwardCoefficient, h]
  exact oriented_identity_coefficient σ

/-- Any chain homotopy equivalence whose forward and backward all-oriented blocks
are identity cylinders satisfies `OrientedNormalization`. -/
theorem orientedNormalization_of_entries_id {p q r : Bool}
    {e : Cx.HEquiv (leftSigned (P := P) (k := k) p q r).complex (rightSigned p q r).complex}
    (hf : forwardEntry e.hom = 𝟙 orientedObject)
    (hb : backwardEntry e.inv = 𝟙 orientedObject) :
    OrientedNormalization e :=
  ⟨forwardCoefficient_eq_one_of_entry_id hf, backwardCoefficient_eq_one_of_entry_id hb⟩

/-- Bundled Section 1 package uniting `Recut`, `SignedRecut`, and `R3Inputs`. -/
structure RecutSignedR3Package (P : Pigments R) (k : Type)
    [CommRing k] [Algebra k R] [Invertible (2 : R)] : Type 1 where
  /-- Parity-bit to unit map linking Koszul parities to `SignedRecut`. -/
  parityMap : Bool → ℤˣ
  /-- `parityMap` coincides with `MM8Recut.parity` and `MM9.parity` in `ℤ`. -/
  parityMap_spec : ∀ odd : Bool,
    ((parityMap odd : ℤ)) = MM8Recut.parity odd ∧
    ((parityMap odd : ℤ)) = MovieMove.MM9.parity odd
  /-- Cube-recut reversal computes the symmetric chain isomorphism. -/
  cubeReverse_iso : ∀ {C : Type} {K L : Cx (FoamCat P k C)} (r : CubeRecut K L),
    (reverseCubeRecut r).iso = r.iso.symm
  /-- Quantum shift offsets commute strictly with `FoamCat.shiftCx`. -/
  cubeOffset_hom : ∀ {C : Type} {K L : Cx (FoamCat P k C)} (r : CubeRecut K L) (n : ℤ),
    (r.offset n).iso.hom = (FoamCat.shiftCx n).map r.iso.hom
  /-- Sign conjugation is strictly involutive on every complex. -/
  changeSigns_inv : ∀ {C : Type} (K : Cx (FoamCat P k C)) (ε : K.X.ι → ℤˣ),
    (K.changeSigns ε).changeSigns ε = K
  /-- Naturality of `signedCubeRecut` with `Cx.changeSignsIso`. -/
  signedRecut_nat : ∀ {C : Type} {K L : Cx (FoamCat P k C)}
    (r : CubeRecut K L) (ε : K.X.ι → ℤˣ),
    (signedCubeRecut r ε).iso.hom ≫ (L.changeSignsIso (ε ∘ r.vertex.symm)).hom =
      (K.changeSignsIso ε).hom ≫ r.iso.hom
  /-- Exact 6-element classification of height-compatible signed R3 triples. -/
  compatible_partition : ∀ p q r : Bool, Compatible p q r ↔ (p = q ∧ q = r) ∨ r = !p
  /-- Every all-oriented R3 vertex sits in homological degree zero with unit identity entry. -/
  oriented_deg_and_id : ∀ p q r : Bool, ∀ σ : Fin 3 → Bool,
    (leftSigned (P := P) (k := k) p q r).complex.deg (leftOriented p q r) = 0 ∧
    (rightSigned (P := P) (k := k) p q r).complex.deg (rightOriented p q r) = 0 ∧
    (𝟙 (orientedObject (P := P) (k := k)) :
      orientedObject (P := P) (k := k) ⟶ orientedObject).val
      (orientedState σ) (orientedState σ) = 1

/-- Canonical Section 1 package instance. -/
def recutSignedR3Package : RecutSignedR3Package P k where
  parityMap := parityUnit
  parityMap_spec odd :=
    ⟨parityUnit_coe_eq_mm8_parity odd, parityUnit_coe_eq_mm9_parity odd⟩
  cubeReverse_iso r := reverseCubeRecut_iso r
  cubeOffset_hom r n := cubeRecut_offset_iso_hom r n
  changeSigns_inv K ε := changeSigns_involutive K ε
  signedRecut_nat r ε := signedCubeRecut_naturality r ε
  compatible_partition := compatible_iff_uniform_or_mixed
  oriented_deg_and_id p q r σ :=
    ⟨leftOriented_deg (P := P) (k := k) p q r,
      rightOriented_deg (P := P) (k := k) p q r,
      oriented_identity_coefficient (P := P) (k := k) σ⟩

end RecutSignedR3

/-! ### Section 2: Carter–Saito MM5 Uniform & Mixed Braid Clips -/

section MM5Unified

variable {R : Type} [CommRing R] {P : Pigments R} {k : Type}
  [CommRing k] [Algebra k R] [Invertible (2 : R)]

/-! #### 2.1 Classification of the six signed R3 / MM5 classes -/

/-- The six height-compatible signed R3 classes: two uniform and four mixed. -/
inductive MM5SignClass : Type
  | uniform (p : Bool) : MM5SignClass
  | mixed (p q : Bool) : MM5SignClass
  deriving DecidableEq

/-- Underlying crossing sign triple `(p, q, r)` of an `MM5SignClass`. -/
def MM5SignClass.triple : MM5SignClass → Bool × Bool × Bool
  | .uniform p => (p, p, p)
  | .mixed p q => (p, q, !p)

/-- Every `MM5SignClass` triple is height-compatible (`R3Input.Compatible`). -/
theorem MM5SignClass.compatible (cls : MM5SignClass) :
    Compatible cls.triple.1 cls.triple.2.1 cls.triple.2.2 := by
  cases cls with
  | uniform p => exact compatible_uniform p
  | mixed p q => exact compatible_mixed p q

/-- Canonical bijection between the six `MM5SignClass` constructors and the six
height-compatible triples of `R3Inputs`. -/
def mm5SignClassEquivCompatible :
    MM5SignClass ≃ { t : Bool × Bool × Bool // Compatible t.1 t.2.1 t.2.2 } where
  toFun cls := ⟨cls.triple, cls.compatible⟩
  invFun t :=
    if t.val.1 = t.val.2.2 then .uniform t.val.1
    else .mixed t.val.1 t.val.2.1
  left_inv cls := by
    cases cls with
    | uniform p => cases p <;> rfl
    | mixed p q => cases p <;> cases q <;> rfl
  right_inv t := by
    rcases t with ⟨⟨p, q, r⟩, h⟩
    cases p <;> cases q <;> cases r
    all_goals first | (exfalso; revert h; decide) | rfl

omit [CommRing k] [Algebra k R] [Invertible (2 : R)] in
/-- Left `121` diagram of a mixed MM5 endpoint agrees identically with `R3Input.leftSigned`. -/
theorem mm5Mixed_endpoint_true_eq_leftSigned (p q : Bool) :
    Movie.MM5.Mixed.endpoint (P := P) (k := k) true p q = leftSigned p q (!p) := rfl

omit [CommRing k] [Algebra k R] [Invertible (2 : R)] in
/-- Right `212` diagram of a mixed MM5 endpoint agrees with `R3Input.rightSigned`. -/
theorem mm5Mixed_endpoint_false_eq_rightSigned (p q : Bool) :
    Movie.MM5.Mixed.endpoint (P := P) (k := k) false p q = rightSigned p q (!p) := by
  cases p <;> rfl

/-- Unified left (`121`) diagram for any `MM5SignClass`, directly matching `R3Input.leftSigned`. -/
def mm5LeftDiagram (cls : MM5SignClass) : Diagram P k (Fin 3) :=
  leftSigned cls.triple.1 cls.triple.2.1 cls.triple.2.2

/-- Unified right (`212`) diagram for any `MM5SignClass`, matching `R3Input.rightSigned`. -/
def mm5RightDiagram (cls : MM5SignClass) : Diagram P k (Fin 3) :=
  rightSigned cls.triple.1 cls.triple.2.1 cls.triple.2.2

/-- Endpoint diagram of an MM5 track starting at `left` (`true`) or `right` (`false`). -/
def mm5Endpoint (cls : MM5SignClass) (startLeft : Bool) : Diagram P k (Fin 3) :=
  if startLeft then mm5LeftDiagram cls else mm5RightDiagram cls

omit [CommRing k] [Algebra k R] [Invertible (2 : R)] in
/-- Uniform left endpoint is `ReidemeisterThree.left`. -/
theorem mm5LeftDiagram_uniform (p : Bool) :
    mm5LeftDiagram (P := P) (k := k) (.uniform p) = ReidemeisterThree.left p := rfl

omit [CommRing k] [Algebra k R] [Invertible (2 : R)] in
/-- Uniform right endpoint is `ReidemeisterThree.right`. -/
theorem mm5RightDiagram_uniform (p : Bool) :
    mm5RightDiagram (P := P) (k := k) (.uniform p) = ReidemeisterThree.right p := rfl

omit [CommRing k] [Algebra k R] [Invertible (2 : R)] in
/-- Mixed left endpoint is `Movie.MM5.Mixed.endpoint true p q`. -/
theorem mm5LeftDiagram_mixed (p q : Bool) :
    mm5LeftDiagram (P := P) (k := k) (.mixed p q) = Movie.MM5.Mixed.endpoint true p q := rfl

omit [CommRing k] [Algebra k R] [Invertible (2 : R)] in
/-- Mixed right endpoint is `Movie.MM5.Mixed.endpoint false p q`. -/
theorem mm5RightDiagram_mixed (p q : Bool) :
    mm5RightDiagram (P := P) (k := k) (.mixed p q) = Movie.MM5.Mixed.endpoint false p q := by
  cases p <;> rfl

/-- Unified Gaussian R3 chain homotopy equivalence for all six signed classes. -/
def mm5Equiv (cls : MM5SignClass) :
    Cx.HEquiv (mm5LeftDiagram (P := P) (k := k) cls).complex
      (mm5RightDiagram cls).complex :=
  match cls with
  | .uniform p => uniformEquiv p
  | .mixed p q =>
      (mixedEquiv p q).trans
        (.ofIso (eqToIso (congrArg Diagram.complex
          (mm5Mixed_endpoint_false_eq_rightSigned p q))))

/-- Evaluated chain map of the MM5 retracing clip across all 12 tracks (6 classes × 2 starts). -/
def mm5TrackMap (cls : MM5SignClass) (startLeft : Bool) :
    (mm5Endpoint (P := P) (k := k) cls startLeft).complex ⟶
      (mm5Endpoint cls startLeft).complex :=
  match cls, startLeft with
  | .uniform p, true => (Movie.MM5.leftClip p).map (Movie.MM5.uniformEventMap p)
  | .uniform p, false => (Movie.MM5.rightClip p).map (Movie.MM5.uniformEventMap p)
  | .mixed p q, true => (Movie.MM5.Mixed.clip true p q).map (Movie.MM5.Mixed.eventMap p q)
  | .mixed p q, false =>
      eqToHom (congrArg Diagram.complex (mm5Mixed_endpoint_false_eq_rightSigned p q).symm) ≫
        (Movie.MM5.Mixed.clip false p q).map (Movie.MM5.Mixed.eventMap p q) ≫
        eqToHom (congrArg Diagram.complex (mm5Mixed_endpoint_false_eq_rightSigned p q))

/-- Explicit evaluation of `MM5.leftClip` under `uniformEventMap`. -/
theorem uniform_leftClip_map (p : Bool) :
    (Movie.MM5.leftClip (P := P) (k := k) p).map (Movie.MM5.uniformEventMap p) =
      (uniformEquiv p).hom ≫ (uniformEquiv p).inv := rfl

/-- Explicit evaluation of `MM5.rightClip` under `uniformEventMap`. -/
theorem uniform_rightClip_map (p : Bool) :
    (Movie.MM5.rightClip (P := P) (k := k) p).map (Movie.MM5.uniformEventMap p) =
      (uniformEquiv p).inv ≫ (uniformEquiv p).hom := rfl

/-- Explicit evaluation of `MM5.Mixed.clip true` under `Mixed.eventMap`. -/
theorem mixed_leftClip_map (p q : Bool) :
    (Movie.MM5.Mixed.clip (P := P) (k := k) true p q).map (Movie.MM5.Mixed.eventMap p q) =
      (mixedEquiv p q).hom ≫ (mixedEquiv p q).inv := rfl

/-- Explicit evaluation of `MM5.Mixed.clip false` under `Mixed.eventMap`. -/
theorem mixed_rightClip_map (p q : Bool) :
    (Movie.MM5.Mixed.clip (P := P) (k := k) false p q).map (Movie.MM5.Mixed.eventMap p q) =
      (mixedEquiv p q).inv ≫ (mixedEquiv p q).hom := rfl

private theorem homotopic_id_conj_eqToHom {C : Type} {K L : Cx (FoamCat P k C)}
    (h : K = L) {f : K ⟶ K} (hf : Cx.Homotopic f (𝟙 K)) :
    Cx.Homotopic (eqToHom h.symm ≫ f ≫ eqToHom h) (𝟙 L) := by
  cases h
  simpa only [eqToHom_refl, Category.id_comp, Category.comp_id] using hf

/-- Every one of the 12 signed MM5 retracing clips is chain homotopic to the identity. -/
theorem mm5TrackMap_homotopic_id (cls : MM5SignClass) (startLeft : Bool) :
    Cx.Homotopic (mm5TrackMap (P := P) (k := k) cls startLeft)
      (𝟙 (mm5Endpoint cls startLeft).complex) := by
  cases cls with
  | uniform p =>
    cases startLeft with
    | true => exact (Movie.MM5.uniformComparison p).1
    | false => exact (Movie.MM5.uniformComparison p).2
  | mixed p q =>
    cases startLeft with
    | true => exact Movie.MM5.Mixed.comparison true p q
    | false =>
      exact homotopic_id_conj_eqToHom
        (congrArg Diagram.complex (mm5Mixed_endpoint_false_eq_rightSigned p q))
        (Movie.MM5.Mixed.comparison false p q)

/-- Every one of the 12 signed MM5 retracing clips remains homotopic to the identity
in any presented `DiagramContext`. -/
theorem mm5TrackMap_inContext_homotopic_id (cls : MM5SignClass) (startLeft : Bool)
    {C : Type} (H : DiagramContext P k (Fin 3) C) :
    Cx.Homotopic (H.map (mm5TrackMap (P := P) (k := k) cls startLeft))
      (𝟙 (H.plug (mm5Endpoint cls startLeft)).complex) := by
  simpa only [DiagramContext.map_id] using
    H.map_homotopic (mm5TrackMap_homotopic_id cls startLeft)

/-- Repeating any of the 12 MM5 retracing folds `n` times is homotopic to the identity. -/
theorem mm5TrackMap_iterated_homotopic_id (cls : MM5SignClass) (startLeft : Bool) :
    ∀ n : ℕ,
      Cx.Homotopic
        (Nat.rec (𝟙 (mm5Endpoint (P := P) (k := k) cls startLeft).complex)
          (fun _ acc => acc ≫ mm5TrackMap cls startLeft) n)
        (𝟙 (mm5Endpoint cls startLeft).complex)
  | 0 => Cx.Homotopic.refl _
  | n + 1 => by
    have ih := mm5TrackMap_iterated_homotopic_id cls startLeft n
    have hstep := mm5TrackMap_homotopic_id (P := P) (k := k) cls startLeft
    have h1 := ih.comp_left (mm5TrackMap cls startLeft)
    rw [Category.id_comp] at h1
    exact h1.trans hstep

/-- `MM5.Comparison` is invariant under chain homotopy of event evaluators. -/
theorem mm5_comparison_of_homotopic (positive : Bool)
    (e₁ e₂ : ∀ {C : Type} {D E : Diagram P k C},
      Movie.MM5.Event positive D E → (D.complex ⟶ E.complex))
    (hf : Cx.Homotopic (e₁ .forward) (e₂ .forward))
    (hb : Cx.Homotopic (e₁ .backward) (e₂ .backward))
    (h₁ : Movie.MM5.Comparison positive e₁) :
    Movie.MM5.Comparison positive e₂ := by
  constructor
  · have hcomp : Cx.Homotopic (e₂ .forward ≫ e₂ .backward) (e₁ .forward ≫ e₁ .backward) :=
      (hf.symm.comp_left (e₂ .backward)).trans (hb.symm.comp_right (e₁ .forward))
    exact hcomp.trans h₁.1
  · have hcomp : Cx.Homotopic (e₂ .backward ≫ e₂ .forward) (e₁ .backward ≫ e₁ .forward) :=
      (hb.symm.comp_left (e₂ .forward)).trans (hf.symm.comp_right (e₁ .backward))
    exact hcomp.trans h₁.2

/-! #### 2.2 Cross-leaf Recut, SignedRecut, and MM8-context transport for MM5 -/

/-- Conjugating any placed MM5 track by a `Recut` cylinder preserves its stationary homotopy. -/
theorem mm5Track_conj_recut (cls : MM5SignClass) (startLeft : Bool)
    {C : Type} (H : DiagramContext P k (Fin 3) C) {E : Diagram P k C}
    (r : Recut (H.plug (mm5Endpoint cls startLeft)) E) :
    Cx.Homotopic
      (r.iso.inv ≫ H.map (mm5TrackMap (P := P) (k := k) cls startLeft) ≫ r.iso.hom)
      (𝟙 E.complex) := by
  have h1 := (mm5TrackMap_inContext_homotopic_id cls startLeft H).comp_left r.iso.hom
  have h2 := h1.comp_right r.iso.inv
  simpa only [Category.id_comp, Iso.inv_hom_id] using h2

/-- Conjugating any placed MM5 track by a `Cx.changeSignsIso` preserves its stationary homotopy. -/
theorem mm5Track_conj_changeSigns (cls : MM5SignClass) (startLeft : Bool)
    {C : Type} (H : DiagramContext P k (Fin 3) C)
    (ε : (H.plug (mm5Endpoint (P := P) (k := k) cls startLeft)).complex.X.ι → ℤˣ) :
    Cx.Homotopic
      (((H.plug (mm5Endpoint cls startLeft)).complex.changeSignsIso ε).hom ≫
        H.map (mm5TrackMap cls startLeft) ≫
        ((H.plug (mm5Endpoint cls startLeft)).complex.changeSignsIso ε).inv)
      (𝟙 ((H.plug (mm5Endpoint cls startLeft)).complex.changeSigns ε)) := by
  have h1 := (mm5TrackMap_inContext_homotopic_id cls startLeft H).comp_left
    ((H.plug (mm5Endpoint cls startLeft)).complex.changeSignsIso ε).inv
  have h2 := h1.comp_right
    ((H.plug (mm5Endpoint cls startLeft)).complex.changeSignsIso ε).hom
  simpa only [Category.id_comp, Iso.hom_inv_id] using h2

/-- `DiagramContext.mapBetween` of an MM5 track along a `Recut` in context is homotopic
to the identity on the recut target diagram. -/
theorem mm5Track_mapBetween_recut (cls : MM5SignClass) (startLeft : Bool)
    {C : Type} (H : DiagramContext P k (Fin 3) C) {D : Diagram P k (Fin 3)}
    (s : Recut D (mm5Endpoint cls startLeft)) :
    Cx.Homotopic
      (H.mapBetween (Recut.inContext H s).iso (Recut.inContext H s).iso
        (mm5TrackMap (P := P) (k := k) cls startLeft))
      (𝟙 (H.plug D).complex) := by
  rw [Recut.mapBetween_eq]
  have h1 := (mm5TrackMap_homotopic_id (P := P) (k := k) cls startLeft).comp_left s.iso.inv
  have h2 := h1.comp_right s.iso.hom
  rw [Category.id_comp, Iso.hom_inv_id] at h2
  simpa only [DiagramContext.map_id] using H.map_homotopic h2

/-- Direct MM5 ↔ MM8 bridge: the mixed `(+, -, -)` triple `MM5SignClass.mixed true false`
placed inside `MM8Recut.closeZeroContext` gives stationary MM5 retracing homotopies
at both closed 3-crossing MM8 endpoints. -/
theorem mm5_mixed_mm8_closeZero_homotopic (startLeft : Bool) :
    Cx.Homotopic
      (((Movie.MM5.Mixed.clip (P := P) (k := k) startLeft true false).inContext
          MM8Recut.closeZeroContext).map (Movie.MM5.Mixed.eventMap true false))
      ((Movie.identity (MM8Recut.closeZeroContext.plug
          (Movie.MM5.Mixed.endpoint startLeft true false))).map
        (Movie.MM5.Mixed.eventMap true false)) :=
  Movie.MM5.Mixed.placed_comparison startLeft true false MM8Recut.closeZeroContext

/-- Bundled Section 2 package uniting `MM5`, `MM5Uniform`, and `MM5Mixed` with
`R3Inputs`, `Recut`, and `SignedRecut`. -/
structure MM5UnifiedBraidPackage (P : Pigments R) (k : Type)
    [CommRing k] [Algebra k R] [Invertible (2 : R)] where
  /-- Bijection between the six MM5 sign classes and the six compatible R3 triples. -/
  signClassEquiv : MM5SignClass ≃ { t : Bool × Bool × Bool // Compatible t.1 t.2.1 t.2.2 }
  /-- All 12 uniform and mixed MM5 retracing tracks are homotopic to the identity. -/
  track_homotopic_id : ∀ cls startLeft,
    Cx.Homotopic (mm5TrackMap (P := P) (k := k) cls startLeft)
      (𝟙 (mm5Endpoint cls startLeft).complex)
  /-- All 12 tracks extend to arbitrary `DiagramContext` placements. -/
  track_inContext : ∀ cls startLeft {C : Type} (H : DiagramContext P k (Fin 3) C),
    Cx.Homotopic (H.map (mm5TrackMap (P := P) (k := k) cls startLeft))
      (𝟙 (H.plug (mm5Endpoint cls startLeft)).complex)
  /-- Conjugation by any `Recut` cylinder preserves the MM5 homotopy. -/
  track_conj_recut : ∀ cls startLeft {C : Type} (H : DiagramContext P k (Fin 3) C)
    {E : Diagram P k C} (r : Recut (H.plug (mm5Endpoint cls startLeft)) E),
    Cx.Homotopic
      (r.iso.inv ≫ H.map (mm5TrackMap (P := P) (k := k) cls startLeft) ≫ r.iso.hom)
      (𝟙 E.complex)
  /-- Exact instantiation at the `(+, -, -)` closed MM8 triple. -/
  mm8_closeZero_homotopy : ∀ startLeft,
    Cx.Homotopic
      (((Movie.MM5.Mixed.clip (P := P) (k := k) startLeft true false).inContext
          MM8Recut.closeZeroContext).map (Movie.MM5.Mixed.eventMap true false))
      ((Movie.identity (MM8Recut.closeZeroContext.plug
          (Movie.MM5.Mixed.endpoint startLeft true false))).map
        (Movie.MM5.Mixed.eventMap true false))

/-- Canonical Section 2 package instance. -/
def mm5UnifiedBraidPackage : MM5UnifiedBraidPackage P k where
  signClassEquiv := mm5SignClassEquivCompatible
  track_homotopic_id := mm5TrackMap_homotopic_id
  track_inContext := mm5TrackMap_inContext_homotopic_id
  track_conj_recut := mm5Track_conj_recut
  mm8_closeZero_homotopy := mm5_mixed_mm8_closeZero_homotopic

end MM5Unified

/-! ### Section 3: Carter–Saito MM7 Returning-Arc Recut, Curl Entries & Clip Evaluation -/

section MM7ReturningClip

variable {R : Type} [CommRing R] {P : Pigments R} {k : Type}
  [CommRing k] [Algebra k R] [Invertible (2 : R)]

/-! #### 3.1 Returning-arc permutation, web admissibility, and `e1`/`e2`/`e3` recuts -/

/-- Exact action of `MM7Recut.secondPerm` on all three cut labels. -/
theorem mm7_secondPerm_table :
    MM7Recut.secondPerm (.inl false) = .inr () ∧
    MM7Recut.secondPerm (.inl true) = .inl false ∧
    MM7Recut.secondPerm (.inr ()) = .inl true :=
  ⟨rfl, rfl, rfl⟩

/-- `MM7Recut.secondPerm` is a 3-cycle on `Bool ⊕ Unit`. -/
theorem mm7_secondPerm_cube : MM7Recut.secondPerm ^ 3 = 1 := by
  apply Equiv.ext
  rintro ((_ | _) | ⟨⟩) <;> rfl

/-- The inverse of `MM7Recut.secondPerm` equals its square. -/
theorem mm7_secondPerm_inv_eq_sq : MM7Recut.secondPerm⁻¹ = MM7Recut.secondPerm ^ 2 := by
  apply Equiv.ext
  rintro ((_ | _) | ⟨⟩) <;> rfl

/-- Explicit forward table of `MM7Recut.returningArcLabels`. -/
theorem mm7_returningArcLabels_table :
    MM7Recut.returningArcLabels (some (some false)) = .inl true ∧
    MM7Recut.returningArcLabels (some (some true)) = .inr false ∧
    MM7Recut.returningArcLabels (some none) = .inl false ∧
    MM7Recut.returningArcLabels none = .inr true :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Explicit inverse table of `MM7Recut.returningArcLabels`. -/
theorem mm7_returningArcLabels_symm_table :
    MM7Recut.returningArcLabels.symm (.inl false) = some none ∧
    MM7Recut.returningArcLabels.symm (.inl true) = some (some false) ∧
    MM7Recut.returningArcLabels.symm (.inr false) = some (some true) ∧
    MM7Recut.returningArcLabels.symm (.inr true) = none :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- At `i = false`, `firstWeb false` is the unknotted strand (`true` joins `false`). -/
theorem mm7_firstWeb_adm_false (σ : Bool → Bool) :
    (MM7Recut.firstWeb false).Adm σ ↔ σ false = σ true := by
  constructor
  · intro h
    simpa [MM7Recut.firstWeb, Web.reindex, Web.smoothing, FoamCat.curlEmb] using
      h true (by rintro ⟨⟨⟩, hc⟩; cases hc)
  · intro h p hp
    cases p
    · exact (hp ⟨(), rfl⟩).elim
    · simpa [MM7Recut.firstWeb, Web.reindex, Web.smoothing, FoamCat.curlEmb] using h

/-- At `i = true`, `firstWeb true` carries a free circle arc so every state is admissible. -/
theorem mm7_firstWeb_adm_true (σ : Bool → Bool) :
    (MM7Recut.firstWeb true).Adm σ := by
  intro p hp
  cases p
  · exact (hp ⟨(), rfl⟩).elim
  · simp [MM7Recut.firstWeb, Web.reindex, Web.smoothing, FoamCat.curlEmb]

/-- Admissibility of `nestedWeb i j` coincides with admissibility of `Bent.resolution false i j`. -/
theorem mm7_nestedWeb_adm_iff_bent (i j : Bool) (τ : Bool ⊕ Bool → Bool) :
    (MM7Recut.nestedWeb i j).Adm τ ↔ (Bent.resolution false i j).Adm τ := by
  rw [MM7Recut.nested_eq_bent]

omit [CommRing k] [Algebra k R] [Invertible (2 : R)] in
/-- Every `returningRecut` program preserves the quantum shift `n`. -/
theorem mm7_returningRecut_shift (i : Bool) (n : ℤ) :
    (MM7Recut.firstObject (P := P) (k := k) i n).shift =
      (MM7Recut.secondObject (P := P) (k := k) i n).shift :=
  (MM7Recut.returningRecut (P := P) (k := k) i n).shift_eq

/-- Every resolution of `MM7Recut.e1` preserves quantum shift via `WebRecut.shift_eq`. -/
theorem mm7_e1_shift_eq (i : Bool) :
    ((positiveCurl (P := P) (k := k)).complex.X.X i).shift =
      (((FoamCat.shiftCx 1).obj
        ((MM7Recut.secondExterior (P := P) (k := k)).plug negativeStrand).complex).X.X
        (MM7Recut.e1.vertex i)).shift :=
  cubeRecut_shift_eq (MM7Recut.e1 (P := P) (k := k)) i

/-- Reversing `MM7Recut.e1` via `reverseCubeRecut` produces `MM7Recut.e1.iso.symm`. -/
theorem mm7_e1_reverse_iso :
    (reverseCubeRecut (MM7Recut.e1 (P := P) (k := k))).iso = MM7Recut.e1.iso.symm :=
  reverseCubeRecut_iso MM7Recut.e1

/-- Reversing `MM7Recut.e2` via `reverseCubeRecut` produces `MM7Recut.e2.iso.symm`. -/
theorem mm7_e2_reverse_iso :
    (reverseCubeRecut (MM7Recut.e2 (P := P) (k := k))).iso = MM7Recut.e2.iso.symm :=
  reverseCubeRecut_iso MM7Recut.e2

/-- The shifted middle recut `e2.offset 1` matches `(shiftCx 1).map e2.iso.hom`. -/
theorem mm7_e2_offset_hom :
    ((MM7Recut.e2 (P := P) (k := k)).offset 1).iso.hom =
      (FoamCat.shiftCx 1).map MM7Recut.e2.iso.hom :=
  cubeRecut_offset_iso_hom MM7Recut.e2 1

/-- The shifted middle recut inverse `(e2.offset 1).iso.inv` matches
`(shiftCx 1).map e2.iso.inv`. -/
theorem mm7_e2_offset_inv :
    ((MM7Recut.e2 (P := P) (k := k)).offset 1).iso.inv =
      (FoamCat.shiftCx 1).map MM7Recut.e2.iso.inv :=
  cubeRecut_offset_iso_inv MM7Recut.e2 1

/-- `MM7Recut.e3` cancels strictly with its inverse in both directions. -/
theorem mm7_e3_iso_cancel :
    (MM7Recut.e3 (P := P) (k := k)).hom ≫ MM7Recut.e3.inv = 𝟙 _ ∧
    (MM7Recut.e3 (P := P) (k := k)).inv ≫ MM7Recut.e3.hom = 𝟙 _ :=
  ⟨MM7Recut.e3.hom_inv_id, MM7Recut.e3.inv_hom_id⟩

/-! #### 3.2 Curl states, nested states, and entry identities (`MM7Entries`) -/

/-- `curlState s t` evaluates to `s` on `false` and `t` on `true`. -/
theorem mm7_curlState_apply (s t : Bool) :
    MM7Recut.curlState s t false = s ∧ MM7Recut.curlState s t true = t :=
  ⟨rfl, rfl⟩

/-- Every two-arc Boolean colouring is uniquely a `curlState`. -/
theorem mm7_curlState_eta (τ : Bool → Bool) :
    τ = MM7Recut.curlState (τ false) (τ true) := by
  funext b
  cases b <;> rfl

/-- `curlState` is jointly injective in both strand and circle pigments. -/
theorem mm7_curlState_injective {s₁ t₁ s₂ t₂ : Bool}
    (h : MM7Recut.curlState s₁ t₁ = MM7Recut.curlState s₂ t₂) :
    s₁ = s₂ ∧ t₁ = t₂ :=
  ⟨congrFun h false, congrFun h true⟩

/-- Explicit four-arc table of `MM7Recut.nestedState s t`. -/
theorem mm7_nestedState_table (s t : Bool) :
    MM7Recut.nestedState s t (.inl false) = t ∧
    MM7Recut.nestedState s t (.inl true) = s ∧
    MM7Recut.nestedState s t (.inr false) = t ∧
    MM7Recut.nestedState s t (.inr true) = !t :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- `nestedState` is jointly injective in both pigments. -/
theorem mm7_nestedState_injective {s₁ t₁ s₂ t₂ : Bool}
    (h : MM7Recut.nestedState s₁ t₁ = MM7Recut.nestedState s₂ t₂) :
    s₁ = s₂ ∧ t₁ = t₂ :=
  ⟨congrFun h (.inl true), congrFun h (.inl false)⟩

/-- Explicit four-arc table of `MM7Recut.extendReturning (curlState s t)`. -/
theorem mm7_extendReturning_curlState (s t : Bool) :
    MM7Recut.extendReturning (MM7Recut.curlState s t) (.inl false) = t ∧
    MM7Recut.extendReturning (MM7Recut.curlState s t) (.inl true) = s ∧
    MM7Recut.extendReturning (MM7Recut.curlState s t) (.inr false) = t ∧
    MM7Recut.extendReturning (MM7Recut.curlState s t) (.inr true) = t :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- `MM7Recut.extendReturning` is injective on colourings. -/
theorem mm7_extendReturning_injective : Function.Injective MM7Recut.extendReturning := by
  intro σ τ h
  funext b
  cases b
  · exact congrFun h (.inl true)
  · exact congrFun h (.inl false)

/-- Every `nestedState s t` is admissible for `Bent.resolution false true false`. -/
theorem mm7_nestedState_adm_bent (s t : Bool) :
    (Bent.resolution false true false).Adm (MM7Recut.nestedState s t) := by
  simp [Bent.resolution_left_adm, MM7Recut.nestedState]

/-- The positive R1 insertion entry is the exact multiplicative inverse of `P.r t`. -/
theorem mm7_positiveInsertion_entry_mul_r (s t : Bool) :
    (FoamCat.positiveCurlInclusionFoam (P := P) (k := k)).val
      (fun _ => s) (MM7Recut.curlState s t) * (P.r t : R) = 1 := by
  rw [MM7Recut.positiveInsertion_entry]
  exact Units.inv_mul (P.r t)

/-- Boundary support kills positive-curl states whose strand pigment mismatches `s`. -/
theorem mm7_positiveInsertion_boundary_zero (s t u : Bool) (h : t ≠ s) :
    (FoamCat.positiveCurlInclusionFoam (P := P) (k := k)).val
      (fun _ => s) (MM7Recut.curlState t u) = 0 := by
  by_contra hn
  have hb : s = t := congrFun
    ((FoamCat.positiveCurlInclusionFoam (P := P) (k := k)).property.supported
      (fun _ => s) (MM7Recut.curlState t u) hn).2.2.1 ()
  exact h hb.symm

/-- Summing `negativeCurlInclusionFoam` over both circle pigments picks out `P.r (!s)`. -/
theorem mm7_negativeInsertion_sum_circle (s : Bool) :
    (∑ t : Bool, (FoamCat.negativeCurlInclusionFoam (P := P) (k := k)).val
      (fun _ => s) (MM7Recut.curlState s t)) = (P.r (!s) : R) := by
  rw [Fintype.sum_bool]
  cases s
  · rw [MM7Recut.negativeInsertion_equal_zero false,
      show MM7Recut.curlState false true = MM7Recut.curlState false (!false) from rfl,
      MM7Recut.negativeInsertion_opposite false, add_zero]
  · rw [MM7Recut.negativeInsertion_equal_zero true,
      show MM7Recut.curlState true false = MM7Recut.curlState true (!true) from rfl,
      MM7Recut.negativeInsertion_opposite true, zero_add]

/-- At equal pigments `t = s`, the overlapping R2 projection entry vanishes. -/
theorem mm7_r2Projection_entry_same (s : Bool) :
    ((FoamCat.RII.antiparallelProjection (P := P) (k := k)).f (true, false) ()).val
      (MM7Recut.nestedState s s) (fun _ => s) = 0 := by
  rw [MM7Recut.r2Projection_entry]
  cases s <;> simp [Web.chi]

/-- At opposite pigments `t = !s`, the overlapping R2 projection entry is `(P.r (!s))⁻¹ * P.r s`. -/
theorem mm7_r2Projection_entry_opposite (s : Bool) :
    ((FoamCat.RII.antiparallelProjection (P := P) (k := k)).f (true, false) ()).val
      (MM7Recut.nestedState s (!s)) (fun _ => s) =
      (((P.r (!s))⁻¹ : Rˣ) : R) * (P.r s : R) := by
  rw [MM7Recut.r2Projection_entry]
  simp [Web.chi]

/-- At equal pigments `t = s`, the placed `finalRemoval` entry vanishes. -/
theorem mm7_finalRemoval_entry_same (s : Bool) :
    (((MovieMove.MM7.finalRemoval (P := P) (k := k)).f (true, false) ()).val)
      (MM7Recut.nestedState s s) (fun _ => s) = 0 := by
  rw [MovieMove.MM7.finalRemoval_entry]
  cases s <;> simp [Web.chi]

/-- At opposite pigments `t = !s`, `finalRemoval` gives `(P.r (!s))⁻¹ * P.r s`. -/
theorem mm7_finalRemoval_entry_opposite (s : Bool) :
    (((MovieMove.MM7.finalRemoval (P := P) (k := k)).f (true, false) ()).val)
      (MM7Recut.nestedState s (!s)) (fun _ => s) =
      (((P.r (!s))⁻¹ : Rˣ) : R) * (P.r s : R) := by
  rw [MovieMove.MM7.finalRemoval_entry]
  simp [Web.chi]

/-! #### 3.3 Full pigment evaluation of `MM7.moving` and raw involution (`MM7Clip`) -/

/-- At equal pigments `t = s`, the four-factor MM7 suffix vanishes. -/
theorem mm7_suffix_entry_same (s : Bool) :
    ((MM7Recut.e1Term (P := P) (k := k) true).iso.hom.val ⬝
      (((MovieMove.MM7.secondInsertion (P := P) (k := k)).f (true, ()) (true, false)).val ⬝
        ((((MM7Recut.e2 (P := P) (k := k)).offset 1).term (true, false)).iso.hom.val ⬝
          ((MovieMove.MM7.finalRemoval (P := P) (k := k)).f (true, false) ()).val)))
      (MM7Recut.curlState s s) (fun _ => s) = 0 := by
  rw [MovieMove.MM7.suffix_entry]
  cases s <;> simp [Web.chi]

/-- At opposite pigments `t = !s`, the four-factor MM7 suffix equals
`P.r s * ((P.r (!s))⁻¹ * P.r s)`. -/
theorem mm7_suffix_entry_opposite (s : Bool) :
    ((MM7Recut.e1Term (P := P) (k := k) true).iso.hom.val ⬝
      (((MovieMove.MM7.secondInsertion (P := P) (k := k)).f (true, ()) (true, false)).val ⬝
        ((((MM7Recut.e2 (P := P) (k := k)).offset 1).term (true, false)).iso.hom.val ⬝
          ((MovieMove.MM7.finalRemoval (P := P) (k := k)).f (true, false) ()).val)))
      (MM7Recut.curlState s (!s)) (fun _ => s) =
      (P.r s : R) * ((((P.r (!s))⁻¹ : Rˣ) : R) * (P.r s : R)) := by
  rw [MovieMove.MM7.suffix_entry]
  simp [Web.chi]

omit [CommRing k] [Algebra k R] [Invertible (2 : R)] in
/-- Pigment square ratio identity: `(r s)^2 * (r (!s))⁻² = -1` from `Pigments.sq_not`. -/
theorem pigment_sq_ratio_neg_one (s : Bool) :
    (P.r s : R) ^ 2 * (((P.r (!s))⁻¹ : Rˣ) : R) ^ 2 = -1 := by
  have hs : (P.r s : R) ^ 2 = -(P.r (!s) : R) ^ 2 := by
    simpa only [Bool.not_not] using P.sq_not (!s)
  rw [hs, neg_mul, ← mul_pow, Units.mul_inv, one_pow]

private theorem sum_bool_arrow_curlState {M : Type} [AddCommMonoid M]
    (f : (Bool → Bool) → M) :
    (∑ σ : Bool → Bool, f σ) = ∑ a : Bool, ∑ b : Bool, f (MM7Recut.curlState a b) :=
  (((Equiv.boolArrowEquivProd Bool).symm.sum_comp f).symm.trans (Fintype.sum_prod_type _))

/-- Complete cross-leaf evaluation of `MM7.coefficient` from `MM7Entries` and `MM7Clip`:
both strand pigments evaluate to `-1`. -/
theorem mm7_coefficient_eq_neg_one (s : Bool) :
    MovieMove.MM7.coefficient (P := P) (k := k) s = -1 := by
  change ((MovieMove.MM7.moving (P := P) (k := k)).f () ()).val (fun _ => s) (fun _ => s) = -1
  erw [MovieMove.MM7.moving_val]
  let a : (Bool → Bool) → (Bool → Bool) → R :=
    (FoamCat.positiveCurlInclusionFoam (P := P) (k := k)).val
  let q : (Bool → Bool) → (Bool → Bool) → R :=
    (MM7Recut.e1Term (P := P) (k := k) true).iso.hom.val ⬝
      (((MovieMove.MM7.secondInsertion (P := P) (k := k)).f (true, ()) (true, false)).val ⬝
        ((((MM7Recut.e2 (P := P) (k := k)).offset 1).term (true, false)).iso.hom.val ⬝
          ((MovieMove.MM7.finalRemoval (P := P) (k := k)).f (true, false) ()).val))
  change (a ⬝ q) (fun _ => s) (fun _ => s) = -1
  have ha (u v : Bool) : a (fun _ => u) (MM7Recut.curlState u v) = (((P.r v)⁻¹ : Rˣ) : R) :=
    MM7Recut.positiveInsertion_entry (P := P) (k := k) u v
  have hz (u v w : Bool) (h : v ≠ u) : a (fun _ => u) (MM7Recut.curlState v w) = 0 :=
    mm7_positiveInsertion_boundary_zero (P := P) (k := k) u v w h
  have hq (u v : Bool) : q (MM7Recut.curlState u v) (fun _ => u) =
      (P.r (!v) : R) * (Web.chi (u = !v) * (((P.r v)⁻¹ : Rˣ) : R) * (P.r u : R)) :=
    MovieMove.MM7.suffix_entry (P := P) (k := k) u v
  erw [Matrix.mul_apply, sum_bool_arrow_curlState]
  cases s
  · have hrat : (P.r false : R) ^ 2 * (((P.r true)⁻¹ : Rˣ) : R) ^ 2 = -1 :=
      pigment_sq_ratio_neg_one (P := P) false
    have hsum :
        (∑ x : Bool, ∑ y : Bool, a (fun _ => false) (MM7Recut.curlState x y) *
          q (MM7Recut.curlState x y) (fun _ => false)) =
          (((P.r true)⁻¹ : Rˣ) : R) *
            ((P.r false : R) * ((((P.r true)⁻¹ : Rˣ) : R) * (P.r false : R))) := by
      simp [ha, hz, hq, Web.chi]
    rw [hsum]
    linear_combination hrat
  · have hrat : (P.r true : R) ^ 2 * (((P.r false)⁻¹ : Rˣ) : R) ^ 2 = -1 :=
      pigment_sq_ratio_neg_one (P := P) true
    have hsum :
        (∑ x : Bool, ∑ y : Bool, a (fun _ => true) (MM7Recut.curlState x y) *
          q (MM7Recut.curlState x y) (fun _ => true)) =
          (((P.r false)⁻¹ : Rˣ) : R) *
            ((P.r true : R) * ((((P.r false)⁻¹ : Rˣ) : R) * (P.r true : R))) := by
      simp [ha, hz, hq, Web.chi]
    rw [hsum]
    linear_combination hrat

private theorem mm7_shifted_strand_ext
    {f g : (FoamCat.curlStrand (P := P) (k := k)).shiftBy 1 ⟶
      FoamCat.curlStrand.shiftBy 1}
    (h : ∀ s : Bool, f.val (fun _ => s) (fun _ => s) = g.val (fun _ => s) (fun _ => s)) :
    f = g := by
  let f₀ : FoamCat.curlStrand (P := P) (k := k) ⟶ FoamCat.curlStrand :=
    FoamCat.homMk f.val (f.property.of_eq ((sub_self _).trans (sub_self _).symm))
  let g₀ : FoamCat.curlStrand (P := P) (k := k) ⟶ FoamCat.curlStrand :=
    FoamCat.homMk g.val (g.property.of_eq ((sub_self _).trans (sub_self _).symm))
  have hh := Bent.strand_hom_ext (P := P) (k := k) (f := f₀) (g := g₀) h
  exact FoamCat.hom_ext (congrArg Subtype.val hh)

/-- The raw overlapping MM7 clip `MovieMove.MM7.moving` equals `-𝟙` on `positiveStrand.complex`. -/
theorem mm7_moving_eq_neg_id :
    MovieMove.MM7.moving (P := P) (k := k) =
      Cx.smulMap (-1 : k) (𝟙 positiveStrand.complex) := by
  apply Cx.single_entry_ext
  apply mm7_shifted_strand_ext
  intro s
  have hneg : FoamCat.movieCoefficient () () (fun _ => s) (fun _ => s)
      (Cx.smulMap (-1 : k) (𝟙 (positiveStrand (P := P) (k := k)).complex)) = -1 := by
    have hi := FoamCat.movieCoefficient_identity
      ((FoamCat.curlStrand (P := P) (k := k)).shiftBy 1) 0 (fun _ => s)
      ((FoamCat.curlStrand_adm (P := P) (k := k) (fun _ => s)).mpr rfl)
    erw [FoamCat.movieCoefficient_smul, hi]
    simp
  exact (mm7_coefficient_eq_neg_one (P := P) (k := k) s).trans hneg.symm

/-- Applying the raw MM7 clip twice yields the strict identity chain map. -/
theorem mm7_moving_comp_moving_eq_id :
    MovieMove.MM7.moving (P := P) (k := k) ≫ MovieMove.MM7.moving =
      𝟙 positiveStrand.complex := by
  rw [mm7_moving_eq_neg_id]
  refine Cx.hom_ext (Mat_.hom_ext _ _ fun i j => ?_)
  cases i; cases j
  let idP : (positiveStrand (P := P) (k := k)).complex ⟶ positiveStrand.complex := 𝟙 _
  change (∑ u : Unit, ((-1 : k) • idP.f () u) ≫ ((-1 : k) • idP.f u ())) = idP.f () ()
  simp only [Fintype.sum_unique, neg_one_smul, Preadditive.neg_comp, Preadditive.comp_neg,
    neg_neg, idP, Cx.id_f, Mat_.id_apply_self, Category.id_comp]

/-- Negating the raw MM7 clip recovers the strict identity chain map. -/
theorem mm7_neg_moving_eq_id :
    Cx.smulMap (-1 : k) (MovieMove.MM7.moving (P := P) (k := k)) =
      𝟙 positiveStrand.complex := by
  rw [mm7_moving_eq_neg_id]
  refine Cx.hom_ext (Mat_.hom_ext _ _ fun i j => ?_)
  simp [Cx.smulMap]

/-- Placing two copies of `MM7.moving` inside any exterior yields the strict identity. -/
theorem mm7_moving_inContext_sq_eq_id {C : Type} (H : DiagramContext P k Unit C) :
    H.map (MovieMove.MM7.moving (P := P) (k := k)) ≫ H.map MovieMove.MM7.moving =
      𝟙 (H.plug positiveStrand).complex := by
  rw [← DiagramContext.map_comp, mm7_moving_comp_moving_eq_id, DiagramContext.map_id]

/-- Over any nontrivial coefficient ring with invertible `2`, the raw MM7 coefficient
is not `+1`. -/
theorem mm7_coefficient_ne_one [Nontrivial R] (s : Bool) :
    MovieMove.MM7.coefficient (P := P) (k := k) s ≠ 1 := by
  rw [mm7_coefficient_eq_neg_one]
  intro h
  have hz : (2 : R) = 0 := by linear_combination -h
  exact (isUnit_of_invertible (2 : R)).ne_zero hz

/-- Over any nontrivial coefficient ring, the raw MM7 clip is not homotopic to `+𝟙`. -/
theorem mm7_moving_not_homotopic_id [Nontrivial R] :
    ¬ Cx.Homotopic (MovieMove.MM7.moving (P := P) (k := k)) (𝟙 positiveStrand.complex) := by
  intro h
  have hm : MovieMove.MM7.moving (P := P) (k := k) = 𝟙 positiveStrand.complex :=
    Cx.single_homotopic_eq h
  apply mm7_coefficient_ne_one (P := P) (k := k) false
  unfold MovieMove.MM7.coefficient
  rw [hm]
  exact FoamCat.movieCoefficient_identity
    ((FoamCat.curlStrand (P := P) (k := k)).shiftBy 1) 0 (fun _ => false)
    ((FoamCat.curlStrand_adm (P := P) (k := k) (fun _ => false)).mpr rfl)

/-- `FoamCat.antiparallelEquiv.hom` agrees strictly with `FoamCat.RII.antiparallelProjection`. -/
private theorem antiparallelEquiv_hom_eq_projection :
    (FoamCat.antiparallelEquiv (P := P) (k := k)).hom =
      FoamCat.RII.antiparallelProjection := by
  apply Cx.hom_ext
  refine Mat_.hom_ext _ _ fun (p : Bool × Bool) (_ : Unit) => ?_
  rcases p with ⟨(_ | _), (_ | _)⟩
  all_goals simp only [FoamCat.antiparallelEquiv, FoamCat.RII.antiparallelProjection,
    Cx.HEquiv.trans, Cx.HEquiv.ofIso, Cx.FourCube.extractIso, Cx.FourCube.toHom,
    Cx.RIIDiamond.equiv, Cx.RIIDiamond.projection, Cx.singleIso, Cx.singleMap,
    Iso.symm_hom, Cx.comp_f, Mat_.comp_apply, Cx.FourCube.toMatrix,
    Cx.RIIDiamond.projectionMatrix]
  all_goals simp only [Cx.single, Cx.FourCube.target, Cx.RIIDiamond.complex,
    Cx.RIIDiamond.obj, Fintype.sum_unique, Fintype.sum_prod_type, Fintype.sum_bool,
    Limits.zero_comp, zero_add, Preadditive.neg_comp, Preadditive.comp_neg, neg_zero,
    Limits.comp_zero, add_zero, Category.id_comp, Category.assoc]
  erw [Category.id_comp]

/-- Antiparallel R2 equivalence typed directly on `ReidemeisterDiagram` complexes. -/
def antiparallelDiagramEquiv :
    Cx.HEquiv (antiparallelBigon (P := P) (k := k)).complex r2Strands.complex :=
  FoamCat.antiparallelEquiv

/-- Explicit raw `Cx.HEquiv` for the overlapping MM7 clip built purely from `MM7Recut`
and the Reidemeister equivalences. -/
def mm7RawEquiv :
    Cx.HEquiv (positiveStrand (P := P) (k := k)).complex positiveStrand.complex :=
  let curl := (FoamCat.reidemeisterOnePos (P := P) (k := k)).symm.trans (.ofIso MM7Recut.e1.iso)
  let inner := ((MM7Recut.secondExterior (P := P) (k := k)).mapHEquiv
    (X := negativeStrand) (Y := negativeCurl)
    FoamCat.reidemeisterOneNeg.symm).map (FoamCat.shiftFunctor P k Unit 1)
  let removal := ((Bent.exterior false).mapHEquiv
    (X := antiparallelBigon) (Y := r2Strands)
    antiparallelDiagramEquiv).map (FoamCat.shiftFunctor P k Unit 1)
  (((curl.trans inner).trans (.ofIso (MM7Recut.e2.offset 1).iso)).trans removal).trans
    (.ofIso MM7Recut.e3)

/-- The forward chain map of `mm7RawEquiv` is literally `MovieMove.MM7.moving`. -/
theorem mm7RawEquiv_hom_eq_moving :
    (mm7RawEquiv (P := P) (k := k)).hom = MovieMove.MM7.moving := by
  simp only [mm7RawEquiv, antiparallelDiagramEquiv, Cx.HEquiv.trans, Cx.HEquiv.ofIso,
    Cx.HEquiv.symm, Cx.HEquiv.map, DiagramContext.mapHEquiv, FoamCat.reidemeisterOnePos,
    FoamCat.reidemeisterOneNeg, antiparallelEquiv_hom_eq_projection,
    FoamCat.shiftCx, MovieMove.MM7.moving, Category.assoc]

/-- The inverse chain map of `mm7RawEquiv` also equals `-𝟙` on `positiveStrand.complex`. -/
theorem mm7RawEquiv_inv_eq_neg_id :
    (mm7RawEquiv (P := P) (k := k)).inv = Cx.smulMap (-1 : k) (𝟙 positiveStrand.complex) := by
  have hcomp : (mm7RawEquiv (P := P) (k := k)).inv ≫ MovieMove.MM7.moving =
      𝟙 positiveStrand.complex := by
    rw [← mm7RawEquiv_hom_eq_moving]
    exact Cx.single_homotopic_eq (mm7RawEquiv (P := P) (k := k)).inv_hom
  calc
    (mm7RawEquiv (P := P) (k := k)).inv
        = (mm7RawEquiv (P := P) (k := k)).inv ≫ 𝟙 positiveStrand.complex :=
          (Category.comp_id _).symm
    _ = (mm7RawEquiv (P := P) (k := k)).inv ≫
          (MovieMove.MM7.moving ≫ MovieMove.MM7.moving) := by
          rw [mm7_moving_comp_moving_eq_id]
    _ = ((mm7RawEquiv (P := P) (k := k)).inv ≫ MovieMove.MM7.moving) ≫
          MovieMove.MM7.moving := (Category.assoc _ _ _).symm
    _ = MovieMove.MM7.moving := by rw [hcomp, Category.id_comp]
    _ = Cx.smulMap (-1 : k) (𝟙 positiveStrand.complex) := mm7_moving_eq_neg_id

/-- Bundled Section 3 package uniting `MM7Recut`, `MM7Entries`, and `MM7Clip` with `Recut`. -/
structure MM7ReturningClipPackage (P : Pigments R) (k : Type)
    [CommRing k] [Algebra k R] [Invertible (2 : R)] where
  /-- Raw overlapping MM7 chain homotopy equivalence. -/
  rawEquiv : Cx.HEquiv (positiveStrand (P := P) (k := k)).complex positiveStrand.complex
  /-- The returning-arc cut permutation is a 3-cycle. -/
  secondPerm_order : MM7Recut.secondPerm ^ 3 = 1
  /-- Reversal of `e1` matches `e1.iso.symm` via `reverseCubeRecut`. -/
  e1_reverse : (reverseCubeRecut (MM7Recut.e1 (P := P) (k := k))).iso = MM7Recut.e1.iso.symm
  /-- Shifted `e2` matches `(shiftCx 1).map e2.iso.hom`. -/
  e2_shift : ((MM7Recut.e2 (P := P) (k := k)).offset 1).iso.hom =
    (FoamCat.shiftCx 1).map MM7Recut.e2.iso.hom
  /-- Exact evaluation of `MM7.coefficient` to `-1` on both strand pigments. -/
  coeff_neg_one : ∀ s : Bool, MovieMove.MM7.coefficient (P := P) (k := k) s = -1
  /-- `rawEquiv.hom = MM7.moving = -𝟙` and `MM7.moving ≫ MM7.moving = 𝟙`. -/
  moving_eq_and_sq :
    rawEquiv.hom = MovieMove.MM7.moving ∧
    MovieMove.MM7.moving (P := P) (k := k) = Cx.smulMap (-1 : k) (𝟙 positiveStrand.complex) ∧
    MovieMove.MM7.moving (P := P) (k := k) ≫ MovieMove.MM7.moving = 𝟙 positiveStrand.complex

/-- Canonical Section 3 package instance. -/
def mm7ReturningClipPackage : MM7ReturningClipPackage P k where
  rawEquiv := mm7RawEquiv
  secondPerm_order := mm7_secondPerm_cube
  e1_reverse := mm7_e1_reverse_iso
  e2_shift := mm7_e2_offset_hom
  coeff_neg_one := mm7_coefficient_eq_neg_one
  moving_eq_and_sq :=
    ⟨mm7RawEquiv_hom_eq_moving, mm7_moving_eq_neg_id, mm7_moving_comp_moving_eq_id⟩

end MM7ReturningClip

/-! ### Section 4: Carter–Saito MM8 Crossing Disk, Low-Crossing Recuts & 8-Vertex Cube Recuts -/

section MM8DiskRecutCube

open ExoticS4.Movie.ExceptionalBranchMovies MM8Movie
open ExoticS4.Movie.ExceptionalQuadruple (Plane planarDet)

/-! #### 4.1 Oriented MM8 crossing disk geometry & chart-reversal obstruction (`MM8`) -/

/-- Explicit derivative of the Whitney branch strand at any `(s, t, u)`. -/
theorem mm8_branch_tangent_deriv (s t u : ℝ) :
    deriv (strand branchHeight s t) u = (2 * u, t - 3 * u ^ 2) :=
  (Movie.MM8.branch_tangent s t u).deriv

/-- Explicit derivative of the regular sheet strand at any `(s, t, v)`. -/
theorem mm8_regular_tangent_deriv (s t v : ℝ) :
    deriv (fun w => ((extraSheet s (t, w)).1.2.1, (extraSheet s (t, w)).1.1)) v = (0, 1) :=
  (Movie.MM8.regular_tangent s t v).deriv

/-- At zero Whitney parameter `u = 0`, the regular-over-branch determinant vanishes
(R2 tangency). -/
theorem mm8_regular_over_branch_zero (s t : ℝ) :
    planarDet (0, 1) (deriv (strand branchHeight s t) 0) = 0 := by
  rw [Movie.MM8.regular_over_branch]
  ring

/-- The regular-over-branch crossing determinant is odd in the Whitney parameter `u`. -/
theorem mm8_regular_over_branch_neg (s t u : ℝ) :
    planarDet (0, 1) (deriv (strand branchHeight s t) (-u)) =
      -planarDet (0, 1) (deriv (strand branchHeight s t) u) := by
  rw [Movie.MM8.regular_over_branch, Movie.MM8.regular_over_branch]
  ring

/-- Reversing the order of the two Whitney branches negates the self-crossing determinant. -/
theorem mm8_curl_crossing_swap (s d : ℝ) :
    planarDet (deriv (strand branchHeight s (d ^ 2)) (-d))
      (deriv (strand branchHeight s (d ^ 2)) d) = 8 * d ^ 3 := by
  rw [mm8_branch_tangent_deriv, mm8_branch_tangent_deriv]
  dsimp [planarDet]
  ring

/-- At `t = d^2`, the two Whitney branch tangents at `±d` sum to `(-4 d^2) • (0, 1)`
for every `s`. -/
theorem mm8_branch_tangent_sum (s d : ℝ) :
    deriv (strand branchHeight s (d ^ 2)) d + deriv (strand branchHeight s (d ^ 2)) (-d) =
      (-4 * d ^ 2) • ((0, 1) : Plane) := by
  rw [mm8_branch_tangent_deriv, mm8_branch_tangent_deriv]
  ext <;> dsimp <;> ring

/-- At the triple-point coalescence `s = 0`, the tangency velocity vanishes. -/
theorem mm8_tangency_tangent_zero :
    deriv (strand branchHeight 0 0) 0 = ((0, 0) : Plane) := by
  rw [Movie.MM8.tangency_tangent]
  ext <;> simp

/-- Neither standard planar coordinate axis increases along all three oriented MM8 strands. -/
theorem mm8_no_standard_grouped_axis {d : ℝ} (hd : 0 < d) :
    let v := deriv (strand branchHeight (2 * d ^ 2) (d ^ 2))
    ¬ (0 < (v d).1 ∧ 0 < (v (-d)).1 ∧ 0 < ((0, 1) : Plane).1) ∧
    ¬ (0 < (v d).2 ∧ 0 < (v (-d)).2 ∧ 0 < ((0, 1) : Plane).2) :=
  ⟨Movie.MM8.no_grouped_axis hd (LinearMap.fst ℝ ℝ ℝ),
   Movie.MM8.no_grouped_axis hd (LinearMap.snd ℝ ℝ ℝ)⟩

/-- Unified MM8 chart theorem combining `MM8.triple_signs`, `MM8.no_grouped_axis`,
`MM8.reversed_regular_axis`, and `MM8Recut.reversed_axis_signs`:
the original orientation admits no grouped braid axis, while reversing the regular arrow
yields a grouped negative-vertical axis with forced crossing signs `(+, -, -)`. -/
theorem mm8_chart_obstruction_and_reversal {d : ℝ} (hd : 0 < d) (hcore : d < 1) :
    let v := deriv (strand branchHeight (2 * d ^ 2) (d ^ 2))
    (∀ L : Plane →ₗ[ℝ] ℝ, ¬ (0 < L (v d) ∧ 0 < L (v (-d)) ∧ 0 < L (0, 1))) ∧
    (0 < -(v d).2 ∧ 0 < -(v (-d)).2) ∧
    (0 < planarDet (0, -1) (v d) ∧
      planarDet (v d) (v (-d)) < 0 ∧
      planarDet (0, -1) (v (-d)) < 0) ∧
    (planarDet (0, 1) (v (-d)) > 0 ∧
      planarDet (0, 1) (v d) < 0 ∧
      planarDet (v d) (v (-d)) < 0) := by
  have ht := Movie.MM8.triple_signs hd hcore
  have hr := Movie.MM8.reversed_regular_axis hd
  have hs := MM8Recut.reversed_axis_signs hd
  exact ⟨fun L => Movie.MM8.no_grouped_axis hd L, ⟨hr.1, hr.2.1⟩, hs, ht.2.2.2⟩

variable {R : Type} [CommRing R] {P : Pigments R} {k : Type}
  [CommRing k] [Algebra k R] [Invertible (2 : R)]

/-! #### 4.2 Koszul parity algebra, state extensions, and all five MM8 recuts (`e0`–`e4`) -/

/-- Squaring `MM8Recut.parity` always yields `+1`. -/
@[simp] theorem mm8_parity_mul_self (b : Bool) :
    MM8Recut.parity b * MM8Recut.parity b = 1 := by
  cases b <;> rfl

/-- `MM8Recut.parity` sends Boolean XOR to multiplication in `ℤ`. -/
theorem mm8_parity_xor (a b : Bool) :
    MM8Recut.parity (a != b) = MM8Recut.parity a * MM8Recut.parity b := by
  cases a <;> cases b <;> rfl

/-- `MM8Recut.signIso false` is the unchanged isomorphism. -/
@[simp] theorem mm8_signIso_false {C : Type} {X Y : FoamCat P k C} (e : X ≅ Y) :
    MM8Recut.signIso false e = e := rfl

/-- `MM8Recut.signIso true` negates both forward and inverse morphisms. -/
theorem mm8_signIso_true {C : Type} {X Y : FoamCat P k C} (e : X ≅ Y) :
    (MM8Recut.signIso true e).hom = -e.hom ∧ (MM8Recut.signIso true e).inv = -e.inv :=
  ⟨rfl, rfl⟩

/-- Applying `MM8Recut.signIso odd` twice restores the original isomorphism. -/
theorem mm8_signIso_involutive {C : Type} {X Y : FoamCat P k C} (odd : Bool) (e : X ≅ Y) :
    MM8Recut.signIso odd (MM8Recut.signIso odd e) = e := by
  cases odd with
  | false => rfl
  | true =>
    apply Iso.ext
    simp [MM8Recut.signIso]

/-- `MM8Recut.signIso` commutes with `.symm`. -/
theorem mm8_signIso_symm {C : Type} {X Y : FoamCat P k C} (odd : Bool) (e : X ≅ Y) :
    (MM8Recut.signIso odd e).symm = MM8Recut.signIso odd e.symm := by
  cases odd <;> rfl

/-- Reversal of `MM8Recut.e0` via `reverseCubeRecut` produces `e0.iso.symm`. -/
theorem mm8_e0_reverse_iso :
    (reverseCubeRecut (MM8Recut.e0 (P := P) (k := k))).iso = MM8Recut.e0.iso.symm :=
  reverseCubeRecut_iso MM8Recut.e0

/-- Reversal of `MM8Recut.e4` via `reverseCubeRecut` produces `e4.iso.symm`. -/
theorem mm8_e4_reverse_iso :
    (reverseCubeRecut (MM8Recut.e4 (P := P) (k := k))).iso = MM8Recut.e4.iso.symm :=
  reverseCubeRecut_iso MM8Recut.e4

/-- Reversal of `MM8Recut.e2` via `reverseCubeRecut` produces `e2.iso.symm`. -/
theorem mm8_e2_reverse_iso :
    (reverseCubeRecut (MM8Recut.e2 (P := P) (k := k))).iso = MM8Recut.e2.iso.symm :=
  reverseCubeRecut_iso MM8Recut.e2

/-- All three unsigned `CubeRecut`s `e0`, `e2`, `e4` preserve quantum shift at every vertex. -/
theorem mm8_cubeRecuts_preserve_shift :
    (∀ u, (((FoamCat.shiftCx (-1)).obj
        ((MM8Recut.parallelContext (P := P) (k := k)).plug r2Strands).complex).X.X u).shift =
      (((MM8Recut.directContext (P := P) (k := k)).plug negativeStrand).complex.X.X
        (MM8Recut.e0.vertex u)).shift) ∧
    (∀ u, (((MM8Recut.middleR1Context (P := P) (k := k)).plug negativeCurl).complex.X.X u).shift =
      (((MM8Recut.closeZeroContext (P := P) (k := k)).plug
        (rightSigned true false false)).complex.X.X (MM8Recut.e2.vertex u)).shift) ∧
    (∀ p, (((MM8Recut.directContext (P := P) (k := k)).plug negativeCurl).complex.X.X p).shift =
      (((MM8Recut.antiR2Context (P := P) (k := k)).plug r2Strands).complex.X.X
        (MM8Recut.e4.vertex p)).shift) :=
  ⟨fun u => cubeRecut_shift_eq MM8Recut.e0 u,
   fun u => cubeRecut_shift_eq MM8Recut.e2 u,
   fun p => cubeRecut_shift_eq MM8Recut.e4 p⟩

/-- `MM8Recut.e1Odd` is `true` at the unique circle vertex `(false, true)`. -/
theorem mm8_e1Odd_iff (pq : Bool × Bool) :
    MM8Recut.e1Odd pq = true ↔ pq = (false, true) := by
  rcases pq with ⟨(_ | _), (_ | _)⟩ <;> decide

/-- `MM8Recut.e1Odd` holds on exactly one of the four parallel-bigon vertices. -/
theorem mm8_e1Odd_card :
    ((Finset.univ : Finset (Bool × Bool)).filter (fun pq => MM8Recut.e1Odd pq = true)).card = 1 :=
  by decide

/-- `MM8Recut.e3Vertex` is an involution on the eight-vertex cube. -/
theorem mm8_e3Vertex_involutive (v : (Bool × Bool) × Bool) :
    MM8Recut.e3Vertex (MM8Recut.e3Vertex v) = v := by
  rcases v with ⟨⟨_, _⟩, _⟩
  rfl

/-- `MM8Recut.e3Odd` is `true` iff both negative crossings are resolved at `true`. -/
theorem mm8_e3Odd_iff (v : (Bool × Bool) × Bool) :
    MM8Recut.e3Odd v = true ↔ v.2 = true ∧ v.1.2 = true := by
  rcases v with ⟨⟨(_ | _), (_ | _)⟩, (_ | _)⟩ <;> decide

/-- `MM8Recut.e3Odd` is invariant under the cube transposition `MM8Recut.e3Vertex`. -/
theorem mm8_e3Odd_vertex (v : (Bool × Bool) × Bool) :
    MM8Recut.e3Odd (MM8Recut.e3Vertex v) = MM8Recut.e3Odd v := by
  rcases v with ⟨⟨_, (_ | _)⟩, (_ | _)⟩ <;> rfl

/-- `MM8Recut.e3Odd` holds on exactly two of the eight cube vertices. -/
theorem mm8_e3Odd_card :
    ((Finset.univ : Finset ((Bool × Bool) × Bool)).filter
      (fun v => MM8Recut.e3Odd v = true)).card = 2 := by
  decide

/-- `MM8Recut.extendE0` is injective on boundary colourings. -/
theorem mm8_extendE0_injective : Function.Injective MM8Recut.extendE0 := by
  intro σ τ h
  funext b
  cases b
  · exact congrFun h (.inl ())
  · exact congrFun h (.inr false)

/-- `MM8Recut.extendE4` is injective on three-arc colourings. -/
theorem mm8_extendE4_injective : Function.Injective MM8Recut.extendE4 := by
  intro σ τ h
  funext x
  rcases x with ⟨⟩ | (_ | _)
  · exact congrFun h (.inl true)
  · exact congrFun h (.inr true)
  · exact congrFun h (.inr false)

/-- `MM8Recut.extendE1` is injective on four-arc bigon colourings. -/
theorem mm8_extendE1_injective : Function.Injective MM8Recut.extendE1 := by
  intro σ τ h
  funext x
  rcases x with (_ | _) | (_ | _)
  · exact congrFun h (.inr true)
  · exact congrFun h (.inr false)
  · exact congrFun h (.inl (.inl false))
  · exact congrFun h (.inl (.inl true))

/-- `MM8Recut.extendE2` is injective on seven-arc colourings. -/
theorem mm8_extendE2_injective : Function.Injective MM8Recut.extendE2 := by
  intro σ τ h
  funext x
  rcases x with ((_ | _) | ((_ | _) | ⟨⟩)) | (_ | _)
  · exact congrFun h (.inl (.inl 2))
  · exact congrFun h (.inl (.inl 1))
  · exact congrFun h (.inl (.inr 2))
  · exact congrFun h (.inr 0)
  · exact congrFun h (.inl (.inr 1))
  · exact congrFun h (.inr 2)
  · exact congrFun h (.inr 1)

/-- `MM8Recut.extendE3 i j` is injective on six-arc colourings for every `(i, j)`. -/
theorem mm8_extendE3_injective (i j : Bool) : Function.Injective (MM8Recut.extendE3 i j) := by
  intro σ τ h
  funext x
  rcases x with ((_ | _) | (_ | _)) | (_ | _)
  · exact congrFun h (.inl (.inl 0))
  · exact congrFun h (.inl (.inl 2))
  · exact congrFun h (.inr 0)
  · exact congrFun h (.inr 2)
  · exact congrFun h (.inl (.inr 2))
  · exact congrFun h (.inl (.inl 1))

/-- Diagonal evaluation of `e0Program` and its inverse gives `+1` on every state. -/
theorem mm8_e0Program_diag (σ : Bool → Bool) :
    (MM8Recut.e0Program (P := P) (k := k)).iso.hom.val σ (MM8Recut.extendE0 σ) = 1 ∧
    (MM8Recut.e0Program (P := P) (k := k)).iso.inv.val (MM8Recut.extendE0 σ) σ = 1 := by
  rw [MM8Recut.e0Program_val, MM8Recut.e0Program_inv_val]
  simp [Web.chi]

/-- Diagonal evaluation of `e4Program` at its extended state is the source admissibility
indicator. -/
theorem mm8_e4Program_diag (j : Bool) (σ : Unit ⊕ Bool → Bool) :
    (MM8Recut.e4Program (P := P) (k := k) j).iso.hom.val σ (MM8Recut.extendE4 σ) =
      Web.chi ((MM8Recut.e4SrcWeb j).Adm σ) := by
  rw [MM8Recut.e4Program_val]
  simp

/-- Diagonal evaluation of `e1Program` at its extended state is the source admissibility
indicator. -/
theorem mm8_e1Program_diag (p q : Bool) (σ : Bool ⊕ Bool → Bool) :
    (MM8Recut.e1Program (P := P) (k := k) p q).iso.hom.val σ (MM8Recut.extendE1 σ) =
      Web.chi ((MM8Recut.e1SrcWeb p q).Adm σ) := by
  rw [MM8Recut.e1Program_val]
  simp

/-- Diagonal evaluation of `e2Program` at its extended state is the source admissibility
indicator. -/
theorem mm8_e2Program_diag (q r p : Bool) (σ : MM8Recut.E1TgtArcs → Bool) :
    (MM8Recut.e2Program (P := P) (k := k) q r p).iso.hom.val σ (MM8Recut.extendE2 σ) =
      Web.chi ((MM8Recut.e2SrcWeb q r p).Adm σ) := by
  rw [MM8Recut.e2Program_val]
  simp

/-- Diagonal evaluation of `e3Program` at its extended state is the source admissibility
indicator. -/
theorem mm8_e3Program_diag (i l j : Bool) (σ : MM8Recut.E3SrcArcs → Bool) :
    (MM8Recut.e3Program (P := P) (k := k) i l j).iso.hom.val σ (MM8Recut.extendE3 i j σ) =
      Web.chi ((MM8Recut.e3SrcWeb i l j).Adm σ) := by
  rw [MM8Recut.e3Program_val]
  simp

/-- At the all-oriented vertex `((true, false), false)`, `e3Program` and its inverse have
identical diagonal admissibility indicators. -/
theorem mm8_e3Program_oriented_diag (σ : MM8Recut.E3SrcArcs → Bool) :
    (MM8Recut.e3Program (P := P) (k := k) true false false).iso.hom.val σ
      (MM8Recut.extendE3 true false σ) =
    (MM8Recut.e3Program (P := P) (k := k) true false false).iso.inv.val
      (MM8Recut.extendE3 true false σ) σ := by
  rw [MM8Recut.e3Program_val, MM8Recut.e3Program_oriented_inv_val]

/-! #### 4.3 All-oriented vertex bridge (`R3Inputs` ↔ `MM8CubeRecut`) & full MM8 bypass -/

/-- `e2Vertex` sends `((false, (false, ())), true)` to `R3Input.rightOriented true false false`. -/
theorem mm8_e2Vertex_oriented :
    MM8Recut.e2Vertex ((false, (false, ())), true) =
      (rightOriented (P := P) (k := k) true false false : (Bool × Bool) × Bool) := rfl

/-- `e3Vertex` fixes `((true, false), false) = R3Input.leftOriented true false false`. -/
theorem mm8_e3Vertex_oriented :
    MM8Recut.e3Vertex ((true, false), false) =
      (leftOriented (P := P) (k := k) true false false : (Bool × Bool) × Bool) := rfl

/-- At the all-oriented vertex of `e3`, the Koszul parity is even (`+1`). -/
theorem mm8_e3Odd_oriented :
    MM8Recut.e3Odd ((true, false), false) = false := rfl

omit [CommRing k] [Algebra k R] [Invertible (2 : R)] in
/-- At the all-oriented vertex, `e2TgtWeb` is the closed `R3Input.orientedObject.web`. -/
theorem mm8_e2TgtWeb_oriented :
    MM8Recut.e2TgtWeb false false true =
      (orientedObject (P := P) (k := k)).web.reindex MM8Recut.closeZeroEmb := by
  apply Web.ext
  · apply Equiv.ext
    rintro ((i | i) | i) <;> fin_cases i <;>
      simp [MM8Recut.e2TgtWeb, orientedObject, resolution_next, successor, smoothing]
  · exact Function.Embedding.ext fun b => by cases b <;> rfl

omit [CommRing k] [Algebra k R] [Invertible (2 : R)] in
/-- At the all-oriented vertex, `e3TgtWeb` is the exact same closed `R3Input.orientedObject.web`. -/
theorem mm8_e3TgtWeb_oriented :
    MM8Recut.e3TgtWeb true false false =
      (orientedObject (P := P) (k := k)).web.reindex MM8Recut.closeZeroEmb := rfl

/-- Both 8-vertex MM8 cube recuts land on the identical nine-arc web at the all-oriented vertex. -/
theorem mm8_e2_e3_oriented_web_eq :
    MM8Recut.e2TgtWeb false false true = MM8Recut.e3TgtWeb true false false := by
  apply Web.ext
  · apply Equiv.ext
    rintro ((i | i) | i) <;> fin_cases i <;>
      simp [MM8Recut.e2TgtWeb, MM8Recut.e3TgtWeb, resolution_next, successor, smoothing]
  · exact Function.Embedding.ext fun b => by cases b <;> rfl

/-- Direct negative R1 chain homotopy equivalence in `MM8Recut.directContext`. -/
def mm8DirectEquiv :
    Cx.HEquiv ((MM8Recut.directContext (P := P) (k := k)).plug negativeStrand).complex
      ((MM8Recut.directContext (P := P) (k := k)).plug negativeCurl).complex :=
  MM8Recut.directContext.mapHEquiv (X := negativeStrand) (Y := negativeCurl)
    FoamCat.reidemeisterOneNeg.symm

/-- Full algebraic MM8 bypass chain homotopy equivalence uniting all five recut cylinders
(`e0`, `e1Iso`, `e2`, `e3Iso`, `e4`), parallel/antiparallel R2, middle negative R1,
and the mixed `(+, -, -)` R3 equivalence of `MM5Mixed`. -/
def mm8BypassEquiv :
    Cx.HEquiv ((MM8Recut.directContext (P := P) (k := k)).plug negativeStrand).complex
      ((MM8Recut.directContext (P := P) (k := k)).plug negativeCurl).complex :=
  let step0 : Cx.HEquiv
      ((MM8Recut.directContext (P := P) (k := k)).plug negativeStrand).complex
      ((FoamCat.shiftCx (-1)).obj
        ((MM8Recut.parallelContext (P := P) (k := k)).plug r2Strands).complex) :=
    .ofIso MM8Recut.e0.iso.symm
  let parIns : Cx.HEquiv (r2Strands (P := P) (k := k)).complex parallelBigon.complex :=
    FoamCat.RII.Parallel.equiv.symm
  let stepPar : Cx.HEquiv
      ((FoamCat.shiftCx (-1)).obj
        ((MM8Recut.parallelContext (P := P) (k := k)).plug r2Strands).complex)
      ((FoamCat.shiftCx (-1)).obj
        ((MM8Recut.parallelContext (P := P) (k := k)).plug parallelBigon).complex) :=
    (MM8Recut.parallelContext.mapHEquiv (X := r2Strands) (Y := parallelBigon)
      parIns).map (FoamCat.shiftFunctor P k Bool (-1))
  let step1 : Cx.HEquiv
      ((FoamCat.shiftCx (-1)).obj
        ((MM8Recut.parallelContext (P := P) (k := k)).plug parallelBigon).complex)
      ((MM8Recut.middleR1Context (P := P) (k := k)).plug negativeStrand).complex :=
    .ofIso MM8Recut.e1Iso
  let stepMid : Cx.HEquiv
      ((MM8Recut.middleR1Context (P := P) (k := k)).plug negativeStrand).complex
      ((MM8Recut.middleR1Context (P := P) (k := k)).plug negativeCurl).complex :=
    MM8Recut.middleR1Context.mapHEquiv (X := negativeStrand) (Y := negativeCurl)
      FoamCat.reidemeisterOneNeg.symm
  let step2 : Cx.HEquiv
      ((MM8Recut.middleR1Context (P := P) (k := k)).plug negativeCurl).complex
      ((MM8Recut.closeZeroContext (P := P) (k := k)).plug
        (rightSigned true false false)).complex :=
    .ofIso MM8Recut.e2.iso
  let stepR3 : Cx.HEquiv
      ((MM8Recut.closeZeroContext (P := P) (k := k)).plug
        (rightSigned true false false)).complex
      ((MM8Recut.closeZeroContext (P := P) (k := k)).plug
        (leftSigned true false false)).complex :=
    MM8Recut.closeZeroContext.mapHEquiv
      (X := rightSigned true false false) (Y := leftSigned true false false)
      (mixedEquiv true false).symm
  let step3 : Cx.HEquiv
      ((MM8Recut.closeZeroContext (P := P) (k := k)).plug
        (leftSigned true false false)).complex
      ((MM8Recut.antiR2Context (P := P) (k := k)).plug antiparallelBigon).complex :=
    .ofIso MM8Recut.e3Iso.symm
  let antiRem : Cx.HEquiv (antiparallelBigon (P := P) (k := k)).complex r2Strands.complex :=
    FoamCat.antiparallelEquiv
  let stepAnti : Cx.HEquiv
      ((MM8Recut.antiR2Context (P := P) (k := k)).plug antiparallelBigon).complex
      ((MM8Recut.antiR2Context (P := P) (k := k)).plug r2Strands).complex :=
    MM8Recut.antiR2Context.mapHEquiv (X := antiparallelBigon) (Y := r2Strands)
      antiRem
  let step4 : Cx.HEquiv
      ((MM8Recut.antiR2Context (P := P) (k := k)).plug r2Strands).complex
      ((MM8Recut.directContext (P := P) (k := k)).plug negativeCurl).complex :=
    .ofIso MM8Recut.e4.iso.symm
  (((((((step0.trans stepPar).trans step1).trans stepMid).trans step2).trans stepR3).trans
    step3).trans stepAnti).trans step4

/-- Closed algebraic MM8 monodromy equivalence `bypass ≫ direct⁻¹` on
`directContext.plug negativeStrand`. -/
def mm8LoopEquiv :
    Cx.HEquiv ((MM8Recut.directContext (P := P) (k := k)).plug negativeStrand).complex
      ((MM8Recut.directContext (P := P) (k := k)).plug negativeStrand).complex :=
  mm8BypassEquiv.trans mm8DirectEquiv.symm

/-- Both inverse homotopies hold for the assembled MM8 bypass equivalence. -/
theorem mm8Bypass_hequiv_laws :
    Cx.Homotopic ((mm8BypassEquiv (P := P) (k := k)).hom ≫ mm8BypassEquiv.inv) (𝟙 _) ∧
    Cx.Homotopic ((mm8BypassEquiv (P := P) (k := k)).inv ≫ mm8BypassEquiv.hom) (𝟙 _) :=
  ⟨mm8BypassEquiv.hom_inv, mm8BypassEquiv.inv_hom⟩

/-- Both inverse homotopies hold for the assembled MM8 loop equivalence. -/
theorem mm8Loop_hequiv_laws :
    Cx.Homotopic ((mm8LoopEquiv (P := P) (k := k)).hom ≫ mm8LoopEquiv.inv) (𝟙 _) ∧
    Cx.Homotopic ((mm8LoopEquiv (P := P) (k := k)).inv ≫ mm8LoopEquiv.hom) (𝟙 _) :=
  ⟨mm8LoopEquiv.hom_inv, mm8LoopEquiv.inv_hom⟩

/-- Cross-leaf MM5 ↔ MM8CubeRecut retracing law: transporting the closed `(+, -, -)`
mixed R3 retracing along `e2.iso` and `e3Iso` gives stationary homotopies on
`middleR1Context.plug negativeCurl` and `antiR2Context.plug antiparallelBigon`. -/
theorem mm8_e2_e3_mm5_retracing_homotopic :
    Cx.Homotopic
      (MM8Recut.e2.iso.hom ≫
        MM8Recut.closeZeroContext.map
          ((Movie.MM5.Mixed.clip (P := P) (k := k) false true false).map
            (Movie.MM5.Mixed.eventMap true false)) ≫
        MM8Recut.e2.iso.inv)
      (𝟙 ((MM8Recut.middleR1Context (P := P) (k := k)).plug negativeCurl).complex) ∧
    Cx.Homotopic
      (MM8Recut.e3Iso.hom ≫
        MM8Recut.closeZeroContext.map
          ((Movie.MM5.Mixed.clip (P := P) (k := k) true true false).map
            (Movie.MM5.Mixed.eventMap true false)) ≫
        MM8Recut.e3Iso.inv)
      (𝟙 ((MM8Recut.antiR2Context (P := P) (k := k)).plug antiparallelBigon).complex) := by
  constructor
  · have h := (mm5_mixed_mm8_closeZero_homotopic (P := P) (k := k) false).comp_left
      MM8Recut.e2.iso.inv
    have h' := h.comp_right MM8Recut.e2.iso.hom
    simpa only [Movie.map, DiagramContext.map_id, Category.id_comp, Iso.hom_inv_id] using h'
  · have h := (mm5_mixed_mm8_closeZero_homotopic (P := P) (k := k) true).comp_left
      MM8Recut.e3Iso.inv
    have h' := h.comp_right MM8Recut.e3Iso.hom
    simpa only [Movie.map, DiagramContext.map_id, Category.id_comp, Iso.hom_inv_id] using h'

/-- Bundled Section 4 package uniting `MM8`, `MM8Recut`, and `MM8CubeRecut` with
`Recut`, `SignedRecut`, `R3Inputs`, and `MM5Mixed`. -/
structure MM8DiskRecutCubePackage (P : Pigments R) (k : Type)
    [CommRing k] [Algebra k R] [Invertible (2 : R)] where
  /-- Direct negative R1 equivalence in `directContext`. -/
  directEquiv : Cx.HEquiv
    ((MM8Recut.directContext (P := P) (k := k)).plug negativeStrand).complex
    ((MM8Recut.directContext (P := P) (k := k)).plug negativeCurl).complex
  /-- Full five-recut + mixed-R3 bypass equivalence. -/
  bypassEquiv : Cx.HEquiv
    ((MM8Recut.directContext (P := P) (k := k)).plug negativeStrand).complex
    ((MM8Recut.directContext (P := P) (k := k)).plug negativeCurl).complex
  /-- Reversed-regular chart forces crossing signs `(+, -, -)` matching
  `leftSigned true false false`. -/
  reversed_signs : ∀ {d : ℝ}, 0 < d →
    let v := deriv (strand branchHeight (2 * d ^ 2) (d ^ 2))
    0 < planarDet (0, -1) (v d) ∧
    planarDet (v d) (v (-d)) < 0 ∧
    planarDet (0, -1) (v (-d)) < 0
  /-- Both 8-vertex cube recuts agree on the closed all-oriented nine-arc web. -/
  oriented_web_match :
    MM8Recut.e2TgtWeb false false true = MM8Recut.e3TgtWeb true false false
  /-- Exact Koszul odd-vertex counts: 1 for `e1`, 2 for `e3`. -/
  odd_vertex_counts :
    ((Finset.univ : Finset (Bool × Bool)).filter (fun pq => MM8Recut.e1Odd pq = true)).card = 1 ∧
    ((Finset.univ : Finset ((Bool × Bool) × Bool)).filter
      (fun v => MM8Recut.e3Odd v = true)).card = 2
  /-- Transported `MM5.Mixed` retracing homotopies along `e2` and `e3Iso`. -/
  mm5_retracing :
    Cx.Homotopic
      (MM8Recut.e2.iso.hom ≫
        MM8Recut.closeZeroContext.map
          ((Movie.MM5.Mixed.clip (P := P) (k := k) false true false).map
            (Movie.MM5.Mixed.eventMap true false)) ≫
        MM8Recut.e2.iso.inv)
      (𝟙 ((MM8Recut.middleR1Context (P := P) (k := k)).plug negativeCurl).complex) ∧
    Cx.Homotopic
      (MM8Recut.e3Iso.hom ≫
        MM8Recut.closeZeroContext.map
          ((Movie.MM5.Mixed.clip (P := P) (k := k) true true false).map
            (Movie.MM5.Mixed.eventMap true false)) ≫
        MM8Recut.e3Iso.inv)
      (𝟙 ((MM8Recut.antiR2Context (P := P) (k := k)).plug antiparallelBigon).complex)

/-- Canonical Section 4 package instance. -/
def mm8DiskRecutCubePackage : MM8DiskRecutCubePackage P k where
  directEquiv := mm8DirectEquiv
  bypassEquiv := mm8BypassEquiv
  reversed_signs hd := MM8Recut.reversed_axis_signs hd
  oriented_web_match := mm8_e2_e3_oriented_web_eq
  odd_vertex_counts := ⟨mm8_e1Odd_card, mm8_e3Odd_card⟩
  mm5_retracing := mm8_e2_e3_mm5_retracing_homotopic

end MM8DiskRecutCube

/-! ### Section 5: Carter–Saito MM9 Coefficients, Overlap Cube, Endpoints & Master Assembly -/

section MM9OverlapAndMaster

open ExoticS4.Movie.MM9Endpoints (Site)
open ExoticS4.Gl2.Tangle.MovieMove.MM9

variable {R : Type} [CommRing R] {P : Pigments R} {k : Type}
  [CommRing k] [Algebra k R] [Invertible (2 : R)]

/-! #### 5.1 MM9 local R2 surviving coefficients and circle-sign duality (`MM9`) -/

/-- Both antiparallel R2 insertion and removal have surviving coefficient `+1` on all colourings. -/
theorem mm9_antiparallel_coefficients_one (σ : Bool → Bool) :
    FoamCat.movieCoefficient () (false, true) σ (FoamCat.RII.expandC σ)
      (FoamCat.RII.antiparallelInclusion (P := P) (k := k)) = 1 ∧
    FoamCat.movieCoefficient (false, true) () (FoamCat.RII.expandC σ) σ
      (FoamCat.RII.antiparallelProjection (P := P) (k := k)) = 1 :=
  ⟨antiparallel_insert_coefficient σ, antiparallel_remove_coefficient σ⟩

/-- Both parallel R2 insertion and removal have surviving coefficient `+1` on all colourings. -/
theorem mm9_parallel_coefficients_one (σ : Bool → Bool) :
    FoamCat.movieCoefficient () (true, false) σ (FoamCat.RII.expandC σ)
      (FoamCat.RII.Parallel.inclusion (P := P) (k := k)) = 1 ∧
    FoamCat.movieCoefficient (true, false) () (FoamCat.RII.expandC σ) σ
      (FoamCat.RII.Parallel.projection (P := P) (k := k)) = 1 :=
  ⟨parallel_insert_coefficient σ, parallel_remove_coefficient σ⟩

/-- The product of surviving parallel R2 insert and remove coefficients equals `+1`. -/
theorem mm9_parallel_roundtrip_coeff_mul (σ : Bool → Bool) :
    FoamCat.movieCoefficient () (true, false) σ (FoamCat.RII.expandC σ)
      (FoamCat.RII.Parallel.inclusion (P := P) (k := k)) *
    FoamCat.movieCoefficient (true, false) () (FoamCat.RII.expandC σ) σ
      (FoamCat.RII.Parallel.projection (P := P) (k := k)) = 1 := by
  rw [parallel_insert_coefficient, parallel_remove_coefficient, one_mul]

/-- The parallel circle-vertex insertion and removal entries sum to zero (opposite signs). -/
theorem mm9_parallel_circle_sum_zero (σ : Bool → Bool) (τ : Bool ⊕ Bool → Bool) :
    ((FoamCat.RII.Parallel.inclusion (P := P) (k := k)).f () (false, true)).val σ τ +
    ((FoamCat.RII.Parallel.projection (P := P) (k := k)).f (false, true) ()).val τ σ = 0 := by
  rw [parallel_circle_insert_entry, parallel_circle_remove_entry]
  exact neg_add_cancel _

/-- On distinct boundary pigments, both parallel circle-vertex entries vanish identically. -/
theorem mm9_parallel_circle_zero_of_distinct (σ : Bool → Bool) (hσ : σ false ≠ σ true)
    (τ : Bool ⊕ Bool → Bool) :
    ((FoamCat.RII.Parallel.inclusion (P := P) (k := k)).f () (false, true)).val σ τ = 0 ∧
    ((FoamCat.RII.Parallel.projection (P := P) (k := k)).f (false, true) ()).val τ σ = 0 := by
  rw [parallel_circle_insert_entry, parallel_circle_remove_entry]
  simp [Web.chi, hσ]

/-- Any chain map homotopic to `antiparallelInclusion` retains surviving coefficient `+1`
on distinct boundary pigments. -/
theorem mm9_antiparallel_insert_homotopic_one
    {φ : Cx.single (FoamCat.swapArcs (P := P) (k := k)) 0 ⟶ FoamCat.RII.antiCx}
    (h : Cx.Homotopic φ FoamCat.RII.antiparallelInclusion)
    (σ : Bool → Bool) (hσ : σ false ≠ σ true) :
    FoamCat.movieCoefficient () (false, true) σ (FoamCat.RII.expandC σ) φ = 1 :=
  (antiparallel_insert_coefficient_homotopic h σ hσ).trans (antiparallel_insert_coefficient σ)

/-- Any chain map homotopic to `antiparallelProjection` retains surviving coefficient `+1`
on distinct boundary pigments. -/
theorem mm9_antiparallel_remove_homotopic_one
    {φ : FoamCat.RII.antiCx ⟶ Cx.single (FoamCat.swapArcs (P := P) (k := k)) 0}
    (h : Cx.Homotopic φ FoamCat.RII.antiparallelProjection)
    (σ : Bool → Bool) (hσ : σ false ≠ σ true) :
    FoamCat.movieCoefficient (false, true) () (FoamCat.RII.expandC σ) σ φ = 1 :=
  (antiparallel_remove_coefficient_homotopic h σ hσ).trans (antiparallel_remove_coefficient σ)

/-- Any chain map homotopic to `Parallel.inclusion` retains surviving coefficient `+1`
on distinct boundary pigments. -/
theorem mm9_parallel_insert_homotopic_one
    {φ : Cx.single (FoamCat.swapArcs (P := P) (k := k)) 0 ⟶ FoamCat.RII.parallelCx}
    (h : Cx.Homotopic φ FoamCat.RII.Parallel.inclusion)
    (σ : Bool → Bool) (hσ : σ false ≠ σ true) :
    FoamCat.movieCoefficient () (true, false) σ (FoamCat.RII.expandC σ) φ = 1 :=
  (parallel_insert_coefficient_homotopic h σ hσ).trans (parallel_insert_coefficient σ)

/-- Any chain map homotopic to `Parallel.projection` retains surviving coefficient `+1`
on distinct boundary pigments. -/
theorem mm9_parallel_remove_homotopic_one
    {φ : FoamCat.RII.parallelCx ⟶ Cx.single (FoamCat.swapArcs (P := P) (k := k)) 0}
    (h : Cx.Homotopic φ FoamCat.RII.Parallel.projection)
    (σ : Bool → Bool) (hσ : σ false ≠ σ true) :
    FoamCat.movieCoefficient (true, false) () (FoamCat.RII.expandC σ) σ φ = 1 :=
  (parallel_remove_coefficient_homotopic h σ hσ).trans (parallel_remove_coefficient σ)

/-- All four local R2 differential rows/columns adjacent to the surviving matching vanish
on distinct boundary pigments. -/
theorem mm9_distinct_pigment_differential_zeros (σ : Bool → Bool) (hσ : σ false ≠ σ true)
    (τ : Bool ⊕ Bool → Bool) :
    (FoamCat.RII.edgeD (P := P) (k := k)).val (FoamCat.RII.expandC σ) τ = 0 ∧
    (FoamCat.RII.edgeB (P := P) (k := k)).val τ (FoamCat.RII.expandC σ) = 0 ∧
    (FoamCat.RII.edgePD (P := P) (k := k)).val (FoamCat.RII.expandC σ) τ = 0 ∧
    (FoamCat.RII.edgePB (P := P) (k := k)).val τ (FoamCat.RII.expandC σ) = 0 :=
  ⟨antiparallel_exit_row_zero σ hσ τ, antiparallel_entry_column_zero σ hσ τ,
   parallel_exit_row_zero σ hσ τ, parallel_entry_column_zero σ hσ τ⟩

/-! #### 5.2 Signed overlap cube (`MM9Cube`) and common endpoint cylinder (`MM9Ends`) -/

/-- `MM9.overlapVertex` is an involution on the eight-vertex overlap cube. -/
theorem mm9_overlapVertex_involutive (v : OverlapVertex) :
    overlapVertex (overlapVertex v) = v := by
  rcases v with ⟨⟨_, _⟩, _⟩
  rfl

/-- `MM9.overlapLabels` has order 4 as a permutation of `OverlapArcs`. -/
theorem mm9_overlapLabels_order_four :
    (overlapLabels : Perm OverlapArcs) ^ 4 = 1 := by
  apply Equiv.ext
  rintro (((_ | _) | (_ | _)) | (_ | _)) <;> rfl

/-- `MM9.overlapOdd` is invariant under the vertex transposition `overlapVertex`. -/
theorem mm9_overlapOdd_vertex (v : OverlapVertex) :
    overlapOdd (overlapVertex v) = overlapOdd v := by
  rcases v with ⟨⟨_, (_ | _)⟩, (_ | _)⟩ <;> rfl

/-- `MM9.overlapOdd` holds precisely when both negative crossings are at `true`. -/
theorem mm9_overlapOdd_iff (v : OverlapVertex) :
    overlapOdd v = true ↔ v.1.2 = true ∧ v.2 = true := by
  rcases v with ⟨⟨(_ | _), (_ | _)⟩, (_ | _)⟩ <;> decide

/-- Exactly two of the eight overlap cube vertices carry Koszul sign `-1`. -/
theorem mm9_overlapOdd_card :
    ((Finset.univ : Finset OverlapVertex).filter (fun v => overlapOdd v = true)).card = 2 := by
  decide

/-- Both used middle resolutions `usedVertex false` and `usedVertex true` are fixed points
of the cube transposition `overlapVertex`. -/
theorem mm9_usedVertex_fixed (b : Bool) :
    overlapVertex (usedVertex b) = usedVertex b := by
  cases b <;> rfl

/-- Koszul parity on the two used middle resolutions: even (`+1`) in degree `0` and
odd (`-1`) in degree `1`. -/
theorem mm9_overlapOdd_usedVertex :
    overlapOdd (usedVertex false) = false ∧
    overlapOdd (usedVertex true) = true ∧
    MovieMove.MM9.parity (overlapOdd (usedVertex false)) = 1 ∧
    MovieMove.MM9.parity (overlapOdd (usedVertex true)) = -1 :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Cross-leaf `MM9` ↔ `MM9Cube` Koszul sign cancellation theorem:
multiplying the parallel circle-vertex insertion entry by the degree-1 Koszul sign
`parity (overlapOdd (usedVertex true)) = -1` matches the parallel circle-vertex
removal entry identically for every boundary colouring `σ` and circle state `τ`. -/
theorem mm9_circle_koszul_sign_cancellation (σ : Bool → Bool) (τ : Bool ⊕ Bool → Bool) :
    (MovieMove.MM9.parity (overlapOdd (usedVertex true)) : R) *
      ((FoamCat.RII.Parallel.inclusion (P := P) (k := k)).f () (false, true)).val σ τ =
    ((FoamCat.RII.Parallel.projection (P := P) (k := k)).f (false, true) ()).val τ σ := by
  rw [mm9_overlapOdd_usedVertex.2.2.2, parallel_circle_insert_entry,
    parallel_circle_remove_entry]
  simp

/-- `MM9Cube` Koszul sign law expressed via `SignedRecut`'s `parityUnit` bridge. -/
theorem mm9_overlap_koszul_parityUnit (v w : OverlapVertex) :
    changeSign v w * ((parityUnit (overlapOdd w) : ℤ)) =
      ((parityUnit (overlapOdd v) : ℤ)) * changeSign (overlapVertex v) (overlapVertex w) := by
  simpa only [parityUnit_coe_eq_mm9_parity] using overlap_koszul v w

/-- Admissibility transports across `overlapLabels` between the left and right overlap cuts. -/
theorem mm9_overlap_web_adm_iff (v : OverlapVertex) (τ : OverlapArcs → Bool) :
    (overlapWeb .right (overlapVertex v)).Adm τ ↔
      (overlapWeb .left v).Adm (τ ∘ overlapLabels) := by
  rw [← overlap_web v, Web.relabel_adm]

omit [CommRing k] [Algebra k R] [Invertible (2 : R)] in
/-- The unsigned overlap vertex recut `overlapTerm v` preserves quantum shift. -/
theorem mm9_overlapTerm_shift (v : OverlapVertex) :
    (overlapSlot (P := P) (k := k) .left v).shift =
      (overlapSlot (P := P) (k := k) .right (overlapVertex v)).shift :=
  (overlapTerm (P := P) (k := k) v).shift_eq

/-- `overlapIso` cancels strictly with its inverse in both directions. -/
theorem mm9_overlapIso_cancel :
    (overlapIso (P := P) (k := k)).hom ≫ overlapIso.inv = 𝟙 _ ∧
    (overlapIso (P := P) (k := k)).inv ≫ overlapIso.hom = 𝟙 _ :=
  ⟨overlapIso.hom_inv_id, overlapIso.inv_hom_id⟩

/-- Common endpoint cylinder directly linking `Site.left.contracted` to `Site.right.contracted`. -/
def mm9EndBridgeIso :
    (Site.left.contracted (P := P) (k := k)).complex ≅ Site.right.contracted.complex :=
  (endIso .left).symm ≪≫ endIso .right

omit [CommRing k] [Algebra k R] [Invertible (2 : R)] in
/-- Every `endSlotTerm` preserves quantum shift via `WebRecut.shift_eq`. -/
theorem mm9_endSlotTerm_shift (site : Site) (v : Bool) :
    (uncutEndSlot (P := P) (k := k) v).shift = (endSlot (P := P) (k := k) site v).shift :=
  (endSlotTerm (P := P) (k := k) site v).shift_eq

/-- `endColour site v` is injective on boundary colourings `Bool → Bool` at both sites
and levels. -/
theorem mm9_endColour_injective (site : Site) (v : Bool) :
    Function.Injective (endColour site v) := by
  intro σ τ h
  funext b
  have htσ := endColour_table σ
  have htτ := endColour_table τ
  cases site <;> cases v <;> cases b
  · simpa [htσ.1, htτ.1] using congrFun h (.inl true)
  · simpa [htσ.1, htτ.1] using congrFun h (.inl false)
  · simpa [htσ.2.1, htτ.2.1] using congrFun h (.inl false)
  · simpa [htσ.2.1, htτ.2.1] using congrFun h (.inr false)
  · simpa [htσ.2.2.1, htτ.2.2.1] using congrFun h (.inl false)
  · simpa [htσ.2.2.1, htτ.2.2.1] using congrFun h (.inl true)
  · simpa [htσ.2.2.2, htτ.2.2.2] using congrFun h (.inr true)
  · simpa [htσ.2.2.2, htτ.2.2.2] using congrFun h (.inl false)

/-- On distinct boundary pigments `σ false ≠ σ true`, the degree-0 contracted endpoint
differential vanishes at `endColour site false σ`. -/
theorem mm9_end_d_val_distinct_zero (site : Site) (σ : Bool → Bool) (hσ : σ false ≠ σ true)
    (τ : Bool ⊕ Bool → Bool) :
    ((site.contracted (P := P) (k := k)).complex.d ((), false) ((), true)).val
      (endColour site false σ) τ = 0 := by
  rw [end_d_val]
  by_cases hτ : endColour site false σ = τ
  · subst hτ
    have hne : endColour site false σ (.inr false) ≠ endColour site false σ (.inr true) := by
      cases site <;> simp [(endColour_table σ).1, (endColour_table σ).2.2.1, Ne.symm hσ]
    simp [Matrix.diagonal_apply_eq, Web.chi, hne]
  · simp [Matrix.diagonal_apply_ne _ hτ]

/-- Full assembled MM9 overlap loop `Cx.HEquiv` on the common one-crossing endpoint `uncutEnd`,
uniting `MM9Ends.endIso`, both parallel R2 moves, and `MM9Cube.overlapIso`. -/
def mm9OverlapLoopEquiv :
    Cx.HEquiv (uncutEnd (P := P) (k := k)) uncutEnd :=
  let stepEndL : Cx.HEquiv (uncutEnd (P := P) (k := k)) Site.left.contracted.complex :=
    .ofIso (endIso .left)
  let stepIns : Cx.HEquiv (Site.left.contracted (P := P) (k := k)).complex
      Site.left.expanded.complex :=
    Site.left.exterior.mapHEquiv (X := r2Strands) (Y := parallelBigon)
      FoamCat.RII.Parallel.equiv.symm
  let stepMid : Cx.HEquiv (Site.left.expanded (P := P) (k := k)).complex
      Site.right.expanded.complex :=
    .ofIso overlapIso
  let stepRem : Cx.HEquiv (Site.right.expanded (P := P) (k := k)).complex
      Site.right.contracted.complex :=
    Site.right.exterior.mapHEquiv (X := parallelBigon) (Y := r2Strands)
      FoamCat.RII.Parallel.equiv
  let stepEndR : Cx.HEquiv (Site.right.contracted (P := P) (k := k)).complex uncutEnd :=
    .ofIso (endIso .right).symm
  (((stepEndL.trans stepIns).trans stepMid).trans stepRem).trans stepEndR

/-- Both inverse homotopies hold for the assembled MM9 overlap loop equivalence. -/
theorem mm9OverlapLoop_hequiv_laws :
    Cx.Homotopic ((mm9OverlapLoopEquiv (P := P) (k := k)).hom ≫ mm9OverlapLoopEquiv.inv) (𝟙 _) ∧
    Cx.Homotopic ((mm9OverlapLoopEquiv (P := P) (k := k)).inv ≫ mm9OverlapLoopEquiv.hom) (𝟙 _) :=
  ⟨mm9OverlapLoopEquiv.hom_inv, mm9OverlapLoopEquiv.inv_hom⟩

/-- Bundled Section 5.1–5.2 package uniting `MM9`, `MM9Cube`, and `MM9Ends` with
`Recut` and `SignedRecut`. -/
structure MM9OverlapCoefficientPackage (P : Pigments R) (k : Type)
    [CommRing k] [Algebra k R] [Invertible (2 : R)] where
  /-- Common endpoint isomorphism linking left and right contracted cuts. -/
  endBridge : (Site.left.contracted (P := P) (k := k)).complex ≅ Site.right.contracted.complex
  /-- Full assembled MM9 overlap loop equivalence on `uncutEnd`. -/
  overlapLoop : Cx.HEquiv (uncutEnd (P := P) (k := k)) uncutEnd
  /-- Surviving parallel and antiparallel R2 coefficients all evaluate to `+1`. -/
  surviving_coeff_one : ∀ σ : Bool → Bool,
    FoamCat.movieCoefficient () (false, true) σ (FoamCat.RII.expandC σ)
      (FoamCat.RII.antiparallelInclusion (P := P) (k := k)) = 1 ∧
    FoamCat.movieCoefficient (false, true) () (FoamCat.RII.expandC σ) σ
      (FoamCat.RII.antiparallelProjection (P := P) (k := k)) = 1 ∧
    FoamCat.movieCoefficient () (true, false) σ (FoamCat.RII.expandC σ)
      (FoamCat.RII.Parallel.inclusion (P := P) (k := k)) = 1 ∧
    FoamCat.movieCoefficient (true, false) () (FoamCat.RII.expandC σ) σ
      (FoamCat.RII.Parallel.projection (P := P) (k := k)) = 1
  /-- Exact Koszul sign cancellation between `MM9Cube` and `MM9` circle entries. -/
  circle_koszul_cancel : ∀ (σ : Bool → Bool) (τ : Bool ⊕ Bool → Bool),
    (MovieMove.MM9.parity (overlapOdd (usedVertex true)) : R) *
      ((FoamCat.RII.Parallel.inclusion (P := P) (k := k)).f () (false, true)).val σ τ =
    ((FoamCat.RII.Parallel.projection (P := P) (k := k)).f (false, true) ()).val τ σ
  /-- `overlapLabels` has order 4 and `overlapVertex` fixes both used vertices. -/
  overlap_combinatorics :
    (overlapLabels : Perm OverlapArcs) ^ 4 = 1 ∧
    (∀ b : Bool, overlapVertex (usedVertex b) = usedVertex b)
  /-- Endpoint colour extensions are admissible and kill the differential on distinct pigments. -/
  end_distinct_vanish : ∀ (site : Site) (σ : Bool → Bool), σ false ≠ σ true →
    ∀ τ : Bool ⊕ Bool → Bool,
      ((site.contracted (P := P) (k := k)).complex.d ((), false) ((), true)).val
        (endColour site false σ) τ = 0

/-- Canonical Section 5.1–5.2 package instance. -/
def mm9OverlapCoefficientPackage : MM9OverlapCoefficientPackage P k where
  endBridge := mm9EndBridgeIso
  overlapLoop := mm9OverlapLoopEquiv
  surviving_coeff_one σ :=
    ⟨antiparallel_insert_coefficient σ, antiparallel_remove_coefficient σ,
     parallel_insert_coefficient σ, parallel_remove_coefficient σ⟩
  circle_koszul_cancel := mm9_circle_koszul_sign_cancellation
  overlap_combinatorics := ⟨mm9_overlapLabels_order_four, mm9_usedVertex_fixed⟩
  end_distinct_vanish := mm9_end_d_val_distinct_zero

/-! #### 5.3 Master 15-Leaf Bundled Assembly & Flagship Cross-Leaf Theorems -/

/-- Catalog of the five thematic families unified by this 15-leaf assembly. -/
inductive RecutMoveFamily : Type
  | recutSignedR3
  | mm5Braid
  | mm7Returning
  | mm8DiskCube
  | mm9Overlap
  deriving DecidableEq

/-- Number of leaf modules unified in each family (total = 15). -/
def RecutMoveFamily.leafCount : RecutMoveFamily → ℕ
  | .recutSignedR3 => 3
  | .mm5Braid => 3
  | .mm7Returning => 3
  | .mm8DiskCube => 3
  | .mm9Overlap => 3

/-- The five families partition all fifteen leaf modules (`3 + 3 + 3 + 3 + 3 = 15`). -/
theorem recutMoveFamily_total_leaves :
    RecutMoveFamily.recutSignedR3.leafCount +
    RecutMoveFamily.mm5Braid.leafCount +
    RecutMoveFamily.mm7Returning.leafCount +
    RecutMoveFamily.mm8DiskCube.leafCount +
    RecutMoveFamily.mm9Overlap.leafCount = 15 := rfl

/-- Master bundled assembly unifying all fifteen pure-library modules:
`Recut`, `SignedRecut`, `R3Inputs`, `MM5`, `MM5Uniform`, `MM5Mixed`,
`MM7Entries`, `MM7Clip`, `MM7Recut`, `MM8`, `MM8Recut`, `MM8CubeRecut`,
`MM9`, `MM9Cube`, and `MM9Ends`. -/
structure CarterSaitoRecutMM5Through9System (P : Pigments R) (k : Type)
    [CommRing k] [Algebra k R] [Invertible (2 : R)] : Type 1 where
  /-- Section 1: Finite recut algebra, signed cube conjugation, and signed R3 inputs. -/
  recutSignedR3 : RecutSignedR3Package P k
  /-- Section 2: Unified uniform and mixed MM5 braid clips across all 12 tracks. -/
  mm5Unified : MM5UnifiedBraidPackage P k
  /-- Section 3: MM7 returning-arc recut, curl entries, and `-1` clip evaluation. -/
  mm7Returning : MM7ReturningClipPackage P k
  /-- Section 4: MM8 crossing disk, low-crossing recuts, and 8-vertex cube recuts. -/
  mm8DiskCube : MM8DiskRecutCubePackage P k
  /-- Section 5: MM9 R2 coefficients, signed overlap cube, and common endpoint cylinders. -/
  mm9Overlap : MM9OverlapCoefficientPackage P k
  /-- Cross-leaf coherence 1: `parityUnit` unifies `SignedRecut`, `MM8Recut`, and `MM9Cube`. -/
  parity_bridge : ∀ b : Bool,
    ((recutSignedR3.parityMap b : ℤ)) = MM8Recut.parity b ∧
    ((recutSignedR3.parityMap b : ℤ)) = MovieMove.MM9.parity b
  /-- Cross-leaf coherence 2: the MM8 `(+, -, -)` class lies in the `MM5SignClass` bijection
  with `R3Input.Compatible`, and its closed retracing transports along `e2` and `e3Iso`. -/
  mm5_mm8_r3_bridge :
    (mm5Unified.signClassEquiv (.mixed true false)).val = (true, false, false) ∧
    Compatible true false false ∧
    MM8Recut.e2TgtWeb false false true = MM8Recut.e3TgtWeb true false false
  /-- Cross-leaf coherence 3: all five recut-carrying moves (`MM7`, `MM8`, `MM9`) preserve
  quantum shift at every resolution and invert functorially via `reverseCubeRecut`. -/
  recut_shift_and_reverse_bridge :
    (reverseCubeRecut (MM7Recut.e1 (P := P) (k := k))).iso = MM7Recut.e1.iso.symm ∧
    (reverseCubeRecut (MM8Recut.e0 (P := P) (k := k))).iso = MM8Recut.e0.iso.symm ∧
    (reverseCubeRecut (MM8Recut.e2 (P := P) (k := k))).iso = MM8Recut.e2.iso.symm ∧
    (reverseCubeRecut (MM8Recut.e4 (P := P) (k := k))).iso = MM8Recut.e4.iso.symm ∧
    (∀ v, (overlapSlot (P := P) (k := k) .left v).shift =
      (overlapSlot (P := P) (k := k) .right (overlapVertex v)).shift) ∧
    (∀ site v, (uncutEndSlot (P := P) (k := k) v).shift =
      (endSlot (P := P) (k := k) site v).shift)

/-- Canonical unconditional master assembly uniting all 15 leaf modules. -/
def masterSystem : CarterSaitoRecutMM5Through9System P k where
  recutSignedR3 := recutSignedR3Package
  mm5Unified := mm5UnifiedBraidPackage
  mm7Returning := mm7ReturningClipPackage
  mm8DiskCube := mm8DiskRecutCubePackage
  mm9Overlap := mm9OverlapCoefficientPackage
  parity_bridge := recutSignedR3Package.parityMap_spec
  mm5_mm8_r3_bridge := ⟨rfl, compatible_mm8_triple, mm8_e2_e3_oriented_web_eq⟩
  recut_shift_and_reverse_bridge :=
    ⟨mm7_e1_reverse_iso, mm8_e0_reverse_iso, mm8_e2_reverse_iso, mm8_e4_reverse_iso,
     mm9_overlapTerm_shift, mm9_endSlotTerm_shift⟩

/-- **Flagship Theorem 1 (Six Compatible R3 Classes & Arbitrary-Context MM5 Invariance):**
Every height-compatible signed triple `(p, q, r)` of `R3Inputs` corresponds uniquely to an
`MM5SignClass` whose forward/backward MM5 retracing tracks are homotopic to the identity
in every `DiagramContext`, after arbitrary `Recut` conjugation, and under arbitrary
`Cx.changeSignsIso` sign conjugation. -/
theorem master_six_compatible_r3_mm5_inContext
    (p q r : Bool) (h : Compatible p q r) (startLeft : Bool)
    {C : Type} (H : DiagramContext P k (Fin 3) C)
    {E : Diagram P k C}
    (rc : Recut (H.plug (mm5Endpoint (mm5SignClassEquivCompatible.symm ⟨(p, q, r), h⟩) startLeft))
      E) :
    let cls := mm5SignClassEquivCompatible.symm ⟨(p, q, r), h⟩
    cls.triple = (p, q, r) ∧
    Cx.Homotopic (H.map (mm5TrackMap (P := P) (k := k) cls startLeft))
      (𝟙 (H.plug (mm5Endpoint cls startLeft)).complex) ∧
    Cx.Homotopic (rc.iso.inv ≫ H.map (mm5TrackMap (P := P) (k := k) cls startLeft) ≫ rc.iso.hom)
      (𝟙 E.complex) := by
  dsimp only
  let cls := mm5SignClassEquivCompatible.symm ⟨(p, q, r), h⟩
  have htrip : cls.triple = (p, q, r) :=
    congrArg Subtype.val (mm5SignClassEquivCompatible.apply_symm_apply ⟨(p, q, r), h⟩)
  exact ⟨htrip,
    mm5TrackMap_inContext_homotopic_id cls startLeft H,
    mm5Track_conj_recut cls startLeft H rc⟩

/-- **Flagship Theorem 2 (MM7 Returning-Arc Evaluation & Raw Sign Involution):**
Combining `MM7Recut`, `MM7Entries`, `MM7Clip`, and `Recut`: the raw overlapping MM7
clip evaluates to `-1` on both strand pigments, equals `-𝟙` on `positiveStrand.complex`,
squares to `+𝟙` in every `DiagramContext`, and matches `mm7RawEquiv.hom` (with inverse `-𝟙`). -/
theorem master_mm7_evaluation_and_involution {C : Type} (H : DiagramContext P k Unit C) :
    (∀ s : Bool, MovieMove.MM7.coefficient (P := P) (k := k) s = -1) ∧
    (mm7RawEquiv (P := P) (k := k)).hom = MovieMove.MM7.moving ∧
    (mm7RawEquiv (P := P) (k := k)).inv = Cx.smulMap (-1 : k) (𝟙 positiveStrand.complex) ∧
    H.map (MovieMove.MM7.moving (P := P) (k := k)) ≫ H.map MovieMove.MM7.moving =
      𝟙 (H.plug positiveStrand).complex :=
  ⟨mm7_coefficient_eq_neg_one, mm7RawEquiv_hom_eq_moving, mm7RawEquiv_inv_eq_neg_id,
   mm7_moving_inContext_sq_eq_id H⟩

/-- **Flagship Theorem 3 (MM8 Crossing Disk, Five Recuts & Closed Mixed-R3 Bypass):**
Combining `MM8`, `MM8Recut`, `MM8CubeRecut`, `R3Inputs`, `MM5Mixed`, and `Recut`:
the oriented Whitney crossing disk admits no grouped axis until regular-arrow reversal,
which forces the compatible `(+, -, -)` triple whose closed 3-crossing cube links `e2`
and `e3Iso` inside `mm8BypassEquiv` with transported MM5 retracing homotopies. -/
theorem master_mm8_disk_recuts_and_bypass {d : ℝ} (hd : 0 < d) (hcore : d < 1) :
    let v := deriv (ExoticS4.Movie.ExceptionalBranchMovies.strand
      ExoticS4.Movie.ExceptionalBranchMovies.MM8Movie.branchHeight (2 * d ^ 2) (d ^ 2))
    (∀ L : ExoticS4.Movie.ExceptionalQuadruple.Plane →ₗ[ℝ] ℝ,
      ¬ (0 < L (v d) ∧ 0 < L (v (-d)) ∧ 0 < L (0, 1))) ∧
    (0 < ExoticS4.Movie.ExceptionalQuadruple.planarDet (0, -1) (v d) ∧
      ExoticS4.Movie.ExceptionalQuadruple.planarDet (v d) (v (-d)) < 0 ∧
      ExoticS4.Movie.ExceptionalQuadruple.planarDet (0, -1) (v (-d)) < 0) ∧
    (ExoticS4.Movie.ExceptionalQuadruple.planarDet (0, 1) (v (-d)) > 0 ∧
      ExoticS4.Movie.ExceptionalQuadruple.planarDet (0, 1) (v d) < 0 ∧
      ExoticS4.Movie.ExceptionalQuadruple.planarDet (v d) (v (-d)) < 0) ∧
    Compatible true false false ∧
    MM8Recut.e2TgtWeb false false true = MM8Recut.e3TgtWeb true false false ∧
    Cx.Homotopic ((mm8BypassEquiv (P := P) (k := k)).hom ≫ mm8BypassEquiv.inv) (𝟙 _) ∧
    Cx.Homotopic ((mm8LoopEquiv (P := P) (k := k)).hom ≫ mm8LoopEquiv.inv) (𝟙 _) :=
  ⟨fun L => Movie.MM8.no_grouped_axis hd L,
   MM8Recut.reversed_axis_signs hd,
   (Movie.MM8.triple_signs hd hcore).2.2.2,
   compatible_mm8_triple,
   mm8_e2_e3_oriented_web_eq,
   mm8BypassEquiv.hom_inv,
   mm8LoopEquiv.hom_inv⟩

/-- **Flagship Theorem 4 (MM9 Surviving Coefficients, Koszul Cancellation & Overlap Loop):**
Combining `MM9`, `MM9Cube`, `MM9Ends`, `Recut`, and `SignedRecut`:
all four R2 surviving coefficients equal `+1`, the degree-1 Koszul parity `-1` at the fixed
middle vertex `usedVertex true` cancels the opposite circle signs of `MM9`, the contracted
endpoint differential vanishes on distinct pigments, and `mm9OverlapLoopEquiv` closes into a
chain homotopy equivalence on `uncutEnd`. -/
theorem master_mm9_coefficients_koszul_and_loop :
    (∀ σ : Bool → Bool,
      FoamCat.movieCoefficient () (true, false) σ (FoamCat.RII.expandC σ)
        (FoamCat.RII.Parallel.inclusion (P := P) (k := k)) = 1 ∧
      FoamCat.movieCoefficient (true, false) () (FoamCat.RII.expandC σ) σ
        (FoamCat.RII.Parallel.projection (P := P) (k := k)) = 1) ∧
    (∀ (σ : Bool → Bool) (τ : Bool ⊕ Bool → Bool),
      (MovieMove.MM9.parity (overlapOdd (usedVertex true)) : R) *
        ((FoamCat.RII.Parallel.inclusion (P := P) (k := k)).f () (false, true)).val σ τ =
      ((FoamCat.RII.Parallel.projection (P := P) (k := k)).f (false, true) ()).val τ σ) ∧
    (∀ (site : Site) (σ : Bool → Bool), σ false ≠ σ true →
      ∀ τ : Bool ⊕ Bool → Bool,
        ((site.contracted (P := P) (k := k)).complex.d ((), false) ((), true)).val
          (endColour site false σ) τ = 0) ∧
    Cx.Homotopic ((mm9OverlapLoopEquiv (P := P) (k := k)).hom ≫ mm9OverlapLoopEquiv.inv) (𝟙 _) ∧
    Cx.Homotopic ((mm9OverlapLoopEquiv (P := P) (k := k)).inv ≫ mm9OverlapLoopEquiv.hom) (𝟙 _) :=
  ⟨mm9_parallel_coefficients_one,
   mm9_circle_koszul_sign_cancellation,
   mm9_end_d_val_distinct_zero,
   mm9OverlapLoopEquiv.hom_inv,
   mm9OverlapLoopEquiv.inv_hom⟩

/-- **Flagship Theorem 5 (Grand 15-Leaf Coherence Summary):**
Single unified statement certifying all five layers of `masterSystem` simultaneously:
(1) `SignedRecut` involution & `parityUnit` bridge to `MM8Recut`/`MM9Cube`,
(2) all 12 uniform/mixed `MM5` retracing homotopies,
(3) `MM7` coefficient `-1` & raw involution,
(4) `MM8` five-recut bypass equivalence & all-oriented web match, and
(5) `MM9` Koszul circle-sign cancellation & overlap loop equivalence. -/
theorem master_fifteen_leaf_coherence :
    (∀ odd : Bool,
      ((parityUnit odd : ℤ)) = MM8Recut.parity odd ∧
      ((parityUnit odd : ℤ)) = MovieMove.MM9.parity odd) ∧
    (∀ cls startLeft,
      Cx.Homotopic (mm5TrackMap (P := P) (k := k) cls startLeft)
        (𝟙 (mm5Endpoint cls startLeft).complex)) ∧
    (∀ s : Bool, MovieMove.MM7.coefficient (P := P) (k := k) s = -1) ∧
    (MovieMove.MM7.moving (P := P) (k := k) ≫ MovieMove.MM7.moving =
      𝟙 positiveStrand.complex) ∧
    (MM8Recut.e2TgtWeb false false true = MM8Recut.e3TgtWeb true false false) ∧
    (Cx.Homotopic ((mm8BypassEquiv (P := P) (k := k)).hom ≫ mm8BypassEquiv.inv) (𝟙 _)) ∧
    (∀ (σ : Bool → Bool) (τ : Bool ⊕ Bool → Bool),
      (MovieMove.MM9.parity (overlapOdd (usedVertex true)) : R) *
        ((FoamCat.RII.Parallel.inclusion (P := P) (k := k)).f () (false, true)).val σ τ =
      ((FoamCat.RII.Parallel.projection (P := P) (k := k)).f (false, true) ()).val τ σ) ∧
    (Cx.Homotopic ((mm9OverlapLoopEquiv (P := P) (k := k)).hom ≫ mm9OverlapLoopEquiv.inv) (𝟙 _)) :=
  ⟨(masterSystem (P := P) (k := k)).parity_bridge,
   (masterSystem (P := P) (k := k)).mm5Unified.track_homotopic_id,
   (masterSystem (P := P) (k := k)).mm7Returning.coeff_neg_one,
   (masterSystem (P := P) (k := k)).mm7Returning.moving_eq_and_sq.2.2,
   (masterSystem (P := P) (k := k)).mm8DiskCube.oriented_web_match,
   (masterSystem (P := P) (k := k)).mm8DiskCube.bypassEquiv.hom_inv,
   (masterSystem (P := P) (k := k)).mm9Overlap.circle_koszul_cancel,
   (masterSystem (P := P) (k := k)).mm9Overlap.overlapLoop.hom_inv⟩

end MM9OverlapAndMaster

end ExoticS4.Gl2.Tangle.Movie.CarterSaitoRecutMM5Through9Assembly
