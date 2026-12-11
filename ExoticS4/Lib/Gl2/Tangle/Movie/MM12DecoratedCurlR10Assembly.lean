/-
Unified MM11/MM12 decorated curl transport, algebraic symmetry orbit, R10
comparison/detection, and R1 bordered left/right collar event assembly
(ETW Lemma 4.18, l.2288–2320; BHPW §4–5; Bar-Natan §8.3, Figure 13;
Paper F l.1272–1302).
-/
module

public import ExoticS4.Lib.Gl2.Tangle.Movie.MM11
public import ExoticS4.Lib.Gl2.Tangle.Movie.MM12
public import ExoticS4.Lib.Gl2.Tangle.Movie.MM12Transport
public import ExoticS4.Lib.Gl2.Tangle.Movie.MM12Decorated
public import ExoticS4.Lib.Gl2.Tangle.Movie.MM11MM12Symmetry
public import ExoticS4.Lib.Gl2.Tangle.Movie.R10
public import ExoticS4.Lib.Gl2.Tangle.Movie.R10Comparison
public import ExoticS4.Lib.Gl2.Tangle.Movie.R10Detection
public import ExoticS4.Lib.Gl2.Tangle.Movie.R1Bordered
public import ExoticS4.Lib.Gl2.Tangle.Movie.R1RightCollar
public import ExoticS4.Lib.Gl2.Tangle.Movie.R1LeftCollar
public import ExoticS4.Lib.Gl2.Tangle.Movie.R10RightEvents
public import ExoticS4.Lib.Gl2.Tangle.Movie.R10LeftEvents

/-!
# Unified MM11/MM12 Decorated Curl & R10 Collar-Event Assembly

Pure-library flagship assembly unifying all thirteen MM11/MM12 decorated curl,
algebraic symmetry, R10 comparison/detection, and R1 bordered left/right collar
event modules of the shaded `gl(2)` tangle/movie layer:

1. **Section 1 — MM11 Bidirectional Birth–Saddle / Saddle–Death Cancellation
   & Cylinder Calculus (`MM11CancellationPackage`)**:
   Unifies downward and upward `MM11` clips, proves the exact presentation
   identity `MM11.target X a = X.subdivide a`, links `MM11.cylinderIso` with
   `FoamCat.subdivisionIso` and `R10.up`, proves round-trip cancellation of the
   downward and upward movies, develops complete coefficient linearity, scalar
   rigidity (`c = 1` iff homotopic), context-functorial equality, and packages
   the bidirectional MM11 pillar.
2. **Section 2 — MM12 Closed Undotted & Decorated Curl Transport, Antisymmetry,
   and Duality (`MM12TransportDecoratedPackage`)**:
   Bridges `MM12`, `MM12Transport`, and `MM12Decorated` with `R10` and
   `R10RightEvents`: constructs the self-inverse circle-exchange automorphism
   `mm12ExchangeIso` and lifts it via `R10.RightEvents.ofSquare` to a chain
   automorphism of `MM12.negativeCurl.complex` intertwining left and right
   placements; proves closed-core transport and orthogonality equations in
   `MM12Transport`; identifies `MM12Decorated.insertFoam` with `R10.insert`
   on the bare closed core and proves the exact cap contractions and
   off-diagonal swap kernel; establishes downward positive MM12 homotopy
   invariance, non-nullhomotopy, and unique `+1` scalar rigidity alongside
   decorated homotopy invariance, strict non-homotopy of raw clips, and unique
   `-1` scalar rigidity.
3. **Section 3 — Algebraic Symmetry Orbits, Duality, and Context Functoriality
   (`SymmetryOrbitPackage`)**:
   Extends `MM11MM12Symmetry` with orbit transitivity, comparison symmetry,
   explicit duality/context/functor/endpoint-iso preservation across all five
   canonical MM11/MM12 comparisons, dualized raw decorated non-homotopy, and
   lifts the entire `R10` comparison and left/right event family into the same
   `Movie.SymmetryOrbit` framework.
4. **Section 4 — R10 Curl–Saddle Algebra, Reversed-Circle Comparison, and
   Local Hom Detection (`R10ComparisonDetectionPackage`)**:
   Unifies `R10`, `R10Comparison`, and `R10Detection`: proves the cocycle law
   `down X a b + down X b c = down X a c`, diagonality, dot-cap contractions,
   self-adjointness, normal-chart reflection/reversal calculus, reversed-circle
   involution identities, exact chain-level identification
   `downComparisonChain = Cx.smulMap (-1) downChain`, downward and upward
   homotopy-equals-strict-equality rigidity (`Cx.Homotopic φ ψ ↔ φ = ψ`),
   unique `+1` scalar detection, non-nullhomotopy, and exact downward–upward
   composite evaluation.
5. **Section 5 — R1 Bordered Completed-Cup Differentials & Left/Right Doubled
   Collar Geometry (`R1BorderedCollarPackage`)**:
   Unifies `R1Bordered`, `R1RightCollar`, and `R1LeftCollar` (with cross-links
   to `MM12Transport` and `R10RightEvents`): establishes zip/unzip exponent
   arithmetic, `blueMerge`/`blueSplit` transpose duality and orthogonality to
   the R1 insertions/removals, exact differential agreement between
   `leftCurlCompletion` and `RightCollar.completion`, monotonicity of collar
   slices, exterior color agreement, and the complete BHPW sign-product and
   sign-cancellation laws across both collars.
6. **Section 6 — R10 Left/Right Completed-Collar Event Factorizations & Master
   Thirteen-Leaf Grand Unification (`R10EventFactorizationPackage`,
   `MM12DecoratedCurlR10System`, `MM12DecoratedCurlR10RigidSystem`)**:
   Unifies `R10RightEvents` and `R10LeftEvents` with all eleven preceding
   leaves: develops `ofSquare` algebra, identifies both collar cups with
   `R10.insertionComparison`, generalizes the left/right downward and upward
   two-event factorization equalities from `twoArcs` to arbitrary `FoamCat P k C`
   webs, proves context-functorial and dualized event agreement, downward–upward
   event round-trips, both-collar dotted-sphere normalizations, and packages
   the unconditional and rigid thirteen-leaf grand-unification systems.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ExoticS4.Lib.Gl2.Tangle.Movie.MM12DecoratedCurlR10Assembly

open CategoryTheory Equiv
open ExoticS4.Gl2 ExoticS4.Gl2.Tangle ExoticS4.Gl2.Tangle.MovieMove
open scoped Web

/-! ### Private Helpers -/

section Helpers

variable {R : Type} [CommRing R] {P : Pigments R} {k : Type} [CommRing k]
  [Algebra k R] [Invertible (2 : R)] {C : Type}

/-- Transporting a foam morphism across a pure shift equality preserves its matrix. -/
private theorem comp_eqToHom_shift_val {E : Type} [Fintype E] [DecidableEq E]
    {W : Web C E} {n m : ℤ} (h : n = m) {X : FoamCat P k C}
    (f : X ⟶ (⟨E, W, n⟩ : FoamCat P k C)) :
    (f ≫ eqToHom (congrArg (fun s => (⟨E, W, s⟩ : FoamCat P k C)) h)).val = f.val := by
  cases h
  exact congrArg Subtype.val (Category.comp_id f)

/-- Precomposing a foam morphism with a pure shift equality preserves its matrix. -/
private theorem eqToHom_shift_comp_val {E : Type} [Fintype E] [DecidableEq E]
    {W : Web C E} {n m : ℤ} (h : n = m) {Z : FoamCat P k C}
    (f : (⟨E, W, m⟩ : FoamCat P k C) ⟶ Z) :
    (eqToHom (congrArg (fun s => (⟨E, W, s⟩ : FoamCat P k C)) h) ≫ f).val = f.val := by
  cases h
  exact congrArg Subtype.val (Category.id_comp f)

/-- Transporting a foam morphism across a pure web equality on a fixed arc set
preserves its underlying matrix. -/
private theorem comp_eqToHom_web_val {E : Type} [Fintype E] [DecidableEq E]
    {W W' : Web C E} (h : W = W') {n : ℤ} {X : FoamCat P k C}
    (f : X ⟶ (⟨E, W, n⟩ : FoamCat P k C)) :
    (f ≫ eqToHom (congrArg (fun V => (⟨E, V, n⟩ : FoamCat P k C)) h)).val = f.val := by
  cases h
  exact congrArg Subtype.val (Category.comp_id f)

/-- Scaling any chain map by `1 : k` is the identity. -/
private theorem cx_smulMap_one {K L : Cx (FoamCat P k C)} (φ : K ⟶ L) :
    Cx.smulMap (1 : k) φ = φ :=
  Cx.hom_ext (funext fun i => funext fun j => one_smul k (φ.f i j))

/-- Scaling a chain map twice multiplies the scalars. -/
private theorem cx_smulMap_smulMap {K L : Cx (FoamCat P k C)} (a b : k) (φ : K ⟶ L) :
    Cx.smulMap a (Cx.smulMap b φ) = Cx.smulMap (a * b) φ :=
  Cx.hom_ext (funext fun i => funext fun j => smul_smul a b (φ.f i j))

end Helpers

/-! ### Section 1: MM11 Bidirectional Cancellation & Cylinder Calculus -/

section MM11Section

variable {R : Type} [CommRing R] {P : Pigments R} {k : Type} [CommRing k]
  [Algebra k R] [Invertible (2 : R)] {C : Type}

/-- Direction selector unifying downward birth–saddle and upward saddle–death MM11 clips. -/
inductive MM11Direction
  /-- Downward birth followed by merging saddle (`MM11.left` / `MM11.right`). -/
  | down
  /-- Upward splitting saddle followed by death (`MM11.reverseLeft` / `MM11.reverseRight`). -/
  | up
  deriving DecidableEq

omit [CommRing k] [Algebra k R] [Invertible (2 : R)] in
/-- The target object of downward MM11 equals `X.subdivide a` on the nose, since
the birth shift `-1` and saddle shift `+1` cancel identically in `ℤ`. -/
theorem mm11_target_eq_subdivide (X : FoamCat P k C) (a : X.E) :
    MM11.target X a = X.subdivide a :=
  congrArg (fun s => (⟨Option X.E, X.web.subdivide a, s⟩ : FoamCat P k C))
    (show X.shift + (-1) + 1 = X.shift by omega)

/-- Composing the downward MM11 cylinder with the shift identification recovers the
canonical subdivision isomorphism `X.subdivisionIso a`. -/
theorem mm11_cylinder_comp_eqToHom (X : FoamCat P k C) (a : X.E) :
    MM11.cylinder X a ≫ eqToHom (mm11_target_eq_subdivide X a) =
      (X.subdivisionIso a).hom := by
  apply FoamCat.hom_ext
  exact comp_eqToHom_shift_val (W := X.web.subdivide a)
    (show X.shift + (-1) + 1 = X.shift by omega) (MM11.cylinder X a)

/-- Transporting the inverse of `MM11.cylinderIso` across `mm11_target_eq_subdivide`
equals `MM11.inverseCylinder`. -/
theorem mm11_eqToHom_comp_cylinderIso_inv (X : FoamCat P k C) (a : X.E) :
    eqToHom (mm11_target_eq_subdivide X a).symm ≫ (MM11.cylinderIso X a).inv =
      MM11.inverseCylinder X a := by
  apply FoamCat.hom_ext
  exact eqToHom_shift_comp_val (W := X.web.subdivide a)
    (show X.shift = X.shift + (-1) + 1 by omega) (MM11.cylinderIso X a).inv

/-- The downward MM11 cylinder and upward MM11 inverse cylinder cancel on the nose
after identifying `MM11.target X a = X.subdivide a`. -/
theorem mm11_cylinder_comp_inverseCylinder (X : FoamCat P k C) (a : X.E) :
    MM11.cylinder X a ≫ eqToHom (mm11_target_eq_subdivide X a) ≫
        MM11.inverseCylinder X a = 𝟙 X := by
  rw [← Category.assoc, mm11_cylinder_comp_eqToHom, MM11.inverseCylinder,
    Iso.hom_inv_id]

/-- The reverse composition of upward and downward MM11 cylinders is the identity on
the subdivided web. -/
theorem mm11_inverseCylinder_comp_cylinder (X : FoamCat P k C) (a : X.E) :
    MM11.inverseCylinder X a ≫ MM11.cylinder X a ≫
        eqToHom (mm11_target_eq_subdivide X a) = 𝟙 (X.subdivide a) := by
  rw [mm11_cylinder_comp_eqToHom, MM11.inverseCylinder, Iso.inv_hom_id]

/-- Downward birth–saddle MM11 composed with upward saddle–death MM11 cancels strictly
to the identity chain map on `(Diagram.flat X).complex`. -/
theorem mm11_left_comp_reverseLeft (X : FoamCat P k C) (a : X.E) :
    (MM11.left X a).map MM11.Event.map ≫
        Cx.singleMap (eqToHom (mm11_target_eq_subdivide X a)) 0 ≫
        (MM11.reverseLeft X a).map MM11.Event.map =
      𝟙 (Diagram.flat X).complex := by
  rw [MM11.map_left_eq_right, MM11.map_reverseLeft_eq_reverseRight]
  apply Cx.hom_ext
  refine Mat_.hom_ext _ _ fun ⟨⟩ ⟨⟩ => ?_
  rw [show (Cx.Hom.f (𝟙 (Diagram.flat X).complex)) () () = 𝟙 X from
    Mat_.id_apply_self (Diagram.flat X).complex.X ()]
  change (∑ _ : Unit, MM11.cylinder X a ≫
      (∑ _ : Unit, eqToHom (mm11_target_eq_subdivide X a) ≫ MM11.inverseCylinder X a)) = 𝟙 X
  simp only [Fintype.sum_unique]
  exact mm11_cylinder_comp_inverseCylinder X a

/-- Upward saddle–death MM11 composed with downward birth–saddle MM11 cancels strictly
to the identity chain map on `(Diagram.flat (X.subdivide a)).complex`. -/
theorem mm11_reverseLeft_comp_left (X : FoamCat P k C) (a : X.E) :
    (MM11.reverseLeft X a).map MM11.Event.map ≫
        (MM11.left X a).map MM11.Event.map ≫
        Cx.singleMap (eqToHom (mm11_target_eq_subdivide X a)) 0 =
      𝟙 (Diagram.flat (X.subdivide a)).complex := by
  rw [MM11.map_left_eq_right, MM11.map_reverseLeft_eq_reverseRight]
  apply Cx.hom_ext
  refine Mat_.hom_ext _ _ fun ⟨⟩ ⟨⟩ => ?_
  rw [show (Cx.Hom.f (𝟙 (Diagram.flat (X.subdivide a)).complex)) () () = 𝟙 (X.subdivide a) from
    Mat_.id_apply_self (Diagram.flat (X.subdivide a)).complex.X ()]
  change (∑ _ : Unit, MM11.inverseCylinder X a ≫
      (∑ _ : Unit, MM11.cylinder X a ≫ eqToHom (mm11_target_eq_subdivide X a))) =
    𝟙 (X.subdivide a)
  simp only [Fintype.sum_unique]
  exact mm11_inverseCylinder_comp_cylinder X a

/-- Cross-leaf bridge (`MM11` ↔ `R10`): precomposing the degree-zero component of
upward `MM11.reverseLeft` with `(X.subdivisionIso a).hom` recovers `R10.up X a = 𝟙 X`. -/
theorem mm11_reverseLeft_eq_r10_up (X : FoamCat P k C) (a : X.E) :
    (X.subdivisionIso a).hom ≫ ((MM11.reverseLeft X a).map MM11.Event.map).f () () =
      R10.up X a := by
  rw [MM11.map_reverseLeft_eq_reverseRight, R10.up_eq]
  change (X.subdivisionIso a).hom ≫ MM11.inverseCylinder X a = 𝟙 X
  exact (X.subdivisionIso a).hom_inv_id

/-- Cross-leaf bridge (`MM11` ↔ `R10RightEvents`): postcomposing the degree-zero
component of downward `MM11.left` with the shift identification and inverse subdivision
recovers `X.circleCup ≫ R10.RightEvents.merge X a = 𝟙 (X.shiftBy 1)`. -/
theorem mm11_left_bridge_r10_cup_merge (X : FoamCat P k C) (a : X.E) :
    ((MM11.left (X.shiftBy 1) a).map MM11.Event.map).f () () ≫
        eqToHom (mm11_target_eq_subdivide (X.shiftBy 1) a) ≫
        ((X.shiftBy 1).subdivisionIso a).inv =
      X.circleCup ≫ R10.RightEvents.merge X a := by
  rw [MM11.map_left_eq_right, R10.RightEvents.cup_merge]
  change MM11.cylinder (X.shiftBy 1) a ≫
      eqToHom (mm11_target_eq_subdivide (X.shiftBy 1) a) ≫
      MM11.inverseCylinder (X.shiftBy 1) a = 𝟙 (X.shiftBy 1)
  exact mm11_cylinder_comp_inverseCylinder (X.shiftBy 1) a

/-- Downward MM11 coefficient evaluation is `k`-linear under `Cx.smulMap`. -/
theorem mm11_coefficient_smul (X : FoamCat P k C) (a : X.E) (c : k)
    (φ : (Diagram.flat X).complex ⟶ (Diagram.flat (MM11.target X a)).complex)
    (σ : X.E → Bool) :
    MM11.coefficient X a (Cx.smulMap c φ) σ =
      algebraMap k R c * MM11.coefficient X a φ σ := by
  simp only [MM11.coefficient, Cx.smulMap, FoamCat.smul_val, Matrix.smul_apply, Algebra.smul_def]

/-- Downward MM11 coefficient evaluation vanishes on `Cx.smulMap (0 : k) φ`. -/
theorem mm11_coefficient_smul_zero (X : FoamCat P k C) (a : X.E)
    (φ : (Diagram.flat X).complex ⟶ (Diagram.flat (MM11.target X a)).complex)
    (σ : X.E → Bool) :
    MM11.coefficient X a (Cx.smulMap (0 : k) φ) σ = 0 := by
  rw [mm11_coefficient_smul, map_zero, zero_mul]

/-- Downward MM11 coefficient vanishes on inadmissible states for the actual clips. -/
theorem mm11_coefficient_left_of_not_adm (X : FoamCat P k C) (a : X.E)
    (σ : X.E → Bool) (hσ : ¬ X.web.Adm σ) :
    MM11.coefficient X a ((MM11.left X a).map MM11.Event.map) σ = 0 := by
  rw [MM11.map_left_eq_right]
  exact Web.chi_neg (fun h => hσ h.1)

/-- Upward MM11 coefficient evaluation is `k`-linear under `Cx.smulMap`. -/
theorem mm11_reverseCoefficient_smul (X : FoamCat P k C) (a : X.E) (c : k)
    (φ : (Diagram.flat (X.subdivide a)).complex ⟶ (Diagram.flat X).complex)
    (σ : X.E → Bool) :
    MM11.reverseCoefficient X a (Cx.smulMap c φ) σ =
      algebraMap k R c * MM11.reverseCoefficient X a φ σ := by
  simp only [MM11.reverseCoefficient, Cx.smulMap, FoamCat.smul_val, Matrix.smul_apply,
    Algebra.smul_def]

/-- Upward MM11 coefficient evaluation vanishes on `Cx.smulMap (0 : k) φ`. -/
theorem mm11_reverseCoefficient_smul_zero (X : FoamCat P k C) (a : X.E)
    (φ : (Diagram.flat (X.subdivide a)).complex ⟶ (Diagram.flat X).complex)
    (σ : X.E → Bool) :
    MM11.reverseCoefficient X a (Cx.smulMap (0 : k) φ) σ = 0 := by
  rw [mm11_reverseCoefficient_smul, map_zero, zero_mul]

/-- Upward MM11 coefficient vanishes on inadmissible states for the actual clips. -/
theorem mm11_reverseCoefficient_left_of_not_adm (X : FoamCat P k C) (a : X.E)
    (σ : X.E → Bool) (hσ : ¬ X.web.Adm σ) :
    MM11.reverseCoefficient X a ((MM11.reverseLeft X a).map MM11.Event.map) σ = 0 := by
  rw [MM11.map_reverseLeft_eq_reverseRight]
  exact Web.chi_neg (fun h => hσ h.1)

/-- Over faithful scalars, the downward MM11 clip is homotopic to `c • right` if and
only if `c = 1`. -/
theorem mm11_homotopic_smul_iff [FaithfulSMul k R] (X : FoamCat P k C) (a : X.E) (c : k) :
    Cx.Homotopic ((MM11.left X a).map MM11.Event.map)
        (Cx.smulMap c ((MM11.right X a).map MM11.Event.map)) ↔ c = 1 := by
  constructor
  · exact MM11.scalar_one X a
  · rintro rfl
    exact (MM11.homotopic X a).trans (.of_eq (cx_smulMap_one _).symm)

/-- Over faithful scalars, the upward MM11 clip is homotopic to `c • reverseRight` if
and only if `c = 1`. -/
theorem mm11_reverseHomotopic_smul_iff [FaithfulSMul k R] (X : FoamCat P k C) (a : X.E) (c : k) :
    Cx.Homotopic ((MM11.reverseLeft X a).map MM11.Event.map)
        (Cx.smulMap c ((MM11.reverseRight X a).map MM11.Event.map)) ↔ c = 1 := by
  constructor
  · exact MM11.reverse_scalar_one X a
  · rintro rfl
    exact (MM11.reverseHomotopic X a).trans (.of_eq (cx_smulMap_one _).symm)

/-- Downward MM11 maps agree strictly (not merely up to homotopy) after insertion
into any presented `DiagramContext`. -/
theorem mm11_inContext_eq {C' : Type} (H : DiagramContext P k C C')
    (X : FoamCat P k C) (a : X.E) :
    (Movie.inContext H (MM11.left X a)).map MM11.Event.map =
      (Movie.inContext H (MM11.right X a)).map MM11.Event.map :=
  congrArg H.map (MM11.map_left_eq_right X a)

/-- Upward MM11 maps likewise agree strictly after insertion into any `DiagramContext`. -/
theorem mm11_reverseInContext_eq {C' : Type} (H : DiagramContext P k C C')
    (X : FoamCat P k C) (a : X.E) :
    (Movie.inContext H (MM11.reverseLeft X a)).map MM11.Event.map =
      (Movie.inContext H (MM11.reverseRight X a)).map MM11.Event.map :=
  congrArg H.map (MM11.map_reverseLeft_eq_reverseRight X a)

/-- Dualizing the downward MM11 comparison preserves exact chain-map equality. -/
theorem mm11_dualChain_eq (X : FoamCat P k C) (a : X.E) :
    FoamCat.dualChain ((MM11.left X a).map MM11.Event.map) =
      FoamCat.dualChain ((MM11.right X a).map MM11.Event.map) :=
  congrArg FoamCat.dualChain (MM11.map_left_eq_right X a)

/-- Dualizing the upward MM11 comparison preserves exact chain-map equality. -/
theorem mm11_reverse_dualChain_eq (X : FoamCat P k C) (a : X.E) :
    FoamCat.dualChain ((MM11.reverseLeft X a).map MM11.Event.map) =
      FoamCat.dualChain ((MM11.reverseRight X a).map MM11.Event.map) :=
  congrArg FoamCat.dualChain (MM11.map_reverseLeft_eq_reverseRight X a)

/-- Packaged pillar structure for the bidirectional MM11 cancellation theory,
bridging `MM11`, `MM11MM12Symmetry`, `R10`, and `R10RightEvents`. -/
structure MM11CancellationPackage (X : FoamCat P k C) (a : X.E) : Prop where
  /-- Exact presentation equality between `MM11.target X a` and `X.subdivide a`. -/
  targetEq : MM11.target X a = X.subdivide a
  /-- Exact chain-map equality of downward birth–saddle and stationary clips. -/
  downEq : (MM11.left X a).map MM11.Event.map = (MM11.right X a).map MM11.Event.map
  /-- Exact chain-map equality of upward saddle–death and stationary clips. -/
  upEq : (MM11.reverseLeft X a).map MM11.Event.map =
    (MM11.reverseRight X a).map MM11.Event.map
  /-- Downward cancellation reduces the birth–saddle clip to `+𝟙`. -/
  cancelledDown : (MM11.cancellation X a).bend ((MM11.left X a).map MM11.Event.map) =
    𝟙 (Diagram.flat X).complex
  /-- Upward cancellation reduces the saddle–death clip to `+𝟙`. -/
  cancelledUp : (MM11.reverseCancellation X a).bend
      ((MM11.reverseLeft X a).map MM11.Event.map) =
    𝟙 (Diagram.flat X).complex
  /-- Round-trip downward-then-upward cancellation on `(Diagram.flat X).complex`. -/
  roundTripDownUp : (MM11.left X a).map MM11.Event.map ≫
      Cx.singleMap (eqToHom targetEq) 0 ≫
      (MM11.reverseLeft X a).map MM11.Event.map =
    𝟙 (Diagram.flat X).complex
  /-- Round-trip upward-then-downward cancellation on `(Diagram.flat (X.subdivide a)).complex`. -/
  roundTripUpDown : (MM11.reverseLeft X a).map MM11.Event.map ≫
      (MM11.left X a).map MM11.Event.map ≫
      Cx.singleMap (eqToHom targetEq) 0 =
    𝟙 (Diagram.flat (X.subdivide a)).complex
  /-- Bridge to `R10.up X a`. -/
  r10UpBridge : (X.subdivisionIso a).hom ≫
      ((MM11.reverseLeft X a).map MM11.Event.map).f () () = R10.up X a
  /-- Admissible downward coefficient normalization `+1`. -/
  downCoeff : ∀ σ, X.web.Adm σ →
    MM11.coefficient X a ((MM11.left X a).map MM11.Event.map) σ = 1
  /-- Admissible upward coefficient normalization `+1`. -/
  upCoeff : ∀ σ, X.web.Adm σ →
    MM11.reverseCoefficient X a ((MM11.reverseLeft X a).map MM11.Event.map) σ = 1
  /-- Downward algebraic symmetry orbit closure. -/
  downOrbit : ∀ {d : Movie.ComparisonData (P := P) (k := k)},
    Movie.SymmetryOrbit (MM11MM12Symmetry.mm11 X a) d → d.Holds
  /-- Upward algebraic symmetry orbit closure. -/
  upOrbit : ∀ {d : Movie.ComparisonData (P := P) (k := k)},
    Movie.SymmetryOrbit (MM11MM12Symmetry.mm11Reverse X a) d → d.Holds

/-- Canonical witness of `MM11CancellationPackage` for any foam object and arc. -/
theorem MM11CancellationPackage.canonical (X : FoamCat P k C) (a : X.E) :
    MM11CancellationPackage (P := P) (k := k) X a where
  targetEq := mm11_target_eq_subdivide X a
  downEq := MM11.map_left_eq_right X a
  upEq := MM11.map_reverseLeft_eq_reverseRight X a
  cancelledDown := MM11.cancelled_left X a
  cancelledUp := MM11.reverseCancelled_left X a
  roundTripDownUp := mm11_left_comp_reverseLeft X a
  roundTripUpDown := mm11_reverseLeft_comp_left X a
  r10UpBridge := mm11_reverseLeft_eq_r10_up X a
  downCoeff := MM11.coefficient_left X a
  upCoeff := MM11.reverseCoefficient_left X a
  downOrbit := MM11MM12Symmetry.mm11_orbit X a
  upOrbit := MM11MM12Symmetry.mm11Reverse_orbit X a

end MM11Section

/-! ### Section 2: MM12 Closed Undotted & Decorated Curl Transport, Antisymmetry, and Duality -/

section MM12Section

variable {R : Type} [CommRing R] {P : Pigments R} {k : Type} [CommRing k]
  [Algebra k R] [Invertible (2 : R)]

omit [CommRing k] [Algebra k R] [Invertible (2 : R)] in
/-- The circle-exchange permutation on `MM12.pair` is its own inverse. -/
theorem mm12_exchange_symm :
    (MM12.exchange (P := P) (k := k)).symm = MM12.exchange :=
  Equiv.symm_swap _ _

omit [CommRing k] [Algebra k R] [Invertible (2 : R)] in
/-- Applying `MM12.exchange` twice is the identity on `MM12.pair.E`. -/
theorem mm12_exchange_involutive (a : (MM12.pair (P := P) (k := k)).E) :
    MM12.exchange (MM12.exchange a) = a :=
  Equiv.swap_apply_self _ _ a

/-- The circle-exchange cylinder `MM12.exchangeFoam` squares to the identity morphism. -/
theorem mm12_exchangeFoam_sq :
    MM12.exchangeFoam (P := P) (k := k) ≫ MM12.exchangeFoam = 𝟙 MM12.pair := by
  apply FoamCat.hom_ext
  ext σ τ
  change ((MM12.exchangeFoam (P := P) (k := k)).val ⬝ MM12.exchangeFoam.val) σ τ =
    MM12.pair.web.proj σ τ
  rw [MM12.exchangeFoam_mul_apply]
  simp only [MM12.exchangeFoam, FoamCat.homMk_val, Web.relabelMat,
    MM12.pair_adm, true_and, Web.proj, Matrix.diagonal_apply]
  have hcomp : τ ∘ MM12.exchange = σ ∘ MM12.exchange.symm ↔ σ = τ := by
    constructor
    · intro h
      funext a
      have ha := congrFun h (MM12.exchange a)
      simp only [Function.comp_apply, mm12_exchange_symm (P := P) (k := k),
        mm12_exchange_involutive (P := P) (k := k)] at ha
      exact ha.symm
    · rintro rfl
      rw [mm12_exchange_symm]
  by_cases h : σ = τ
  · subst h
    simp only [mm12_exchange_symm (P := P) (k := k), Web.chi_pos trivial, ↓reduceIte]
  · simp only [hcomp, h, ↓reduceIte, Web.chi_neg not_false]

/-- Self-inverse isomorphism exchanging the two closed circles of `MM12.pair`. -/
def mm12ExchangeIso : MM12.pair (P := P) (k := k) ≅ MM12.pair where
  hom := MM12.exchangeFoam
  inv := MM12.exchangeFoam
  hom_inv_id := mm12_exchangeFoam_sq
  inv_hom_id := mm12_exchangeFoam_sq

/-- Precomposing `MM12.oppositeCap` with `MM12.exchangeFoam` recovers `MM12.circle.death`. -/
theorem mm12_exchangeFoam_oppositeCap :
    MM12.exchangeFoam (P := P) (k := k) ≫ MM12.oppositeCap = MM12.circle.death := by
  rw [MM12.oppositeCap, ← Category.assoc, mm12_exchangeFoam_sq, Category.id_comp]

/-- Postcomposing `MM12.oppositeCup` (transported to `MM12.pair`) with `MM12.exchangeFoam`
recovers `MM12.newborn.birth`. -/
theorem mm12_oppositeCup_exchangeFoam :
    MM12.oppositeCup (P := P) (k := k) ≫ eqToHom MM12.positive_last ≫
        MM12.exchangeFoam = MM12.newborn.birth := by
  simp only [MM12.oppositeCup, Category.assoc]
  rw [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  exact (congrArg (MM12.newborn.birth ≫ ·) (mm12_exchangeFoam_sq (P := P) (k := k))).trans
    (Category.comp_id _)

/-- Exchanging the two closed circles commutes strictly with the merging saddle
differential of `MM12.negativeCurl`. -/
theorem mm12_exchangeFoam_saddle :
    MM12.exchangeFoam (P := P) (k := k) ≫
        MM12.pair.saddle (Option.some_ne_none none) =
      MM12.pair.saddle (Option.some_ne_none none) := by
  apply FoamCat.hom_ext
  ext σ τ
  change ((MM12.exchangeFoam (P := P) (k := k)).val ⬝
      (MM12.pair.saddle (Option.some_ne_none none)).val) σ τ =
    (MM12.pair.saddle (Option.some_ne_none none)).val σ τ
  rw [MM12.exchangeFoam_mul_apply]
  simp only [FoamCat.saddle, FoamCat.homMk_val, Web.saddleMat, Matrix.diagonal_apply,
    MM12.pair_adm, true_and]
  have hswap : (σ ∘ MM12.exchange.symm) MM12.oldArc = σ none ∧
      (σ ∘ MM12.exchange.symm) none = σ MM12.oldArc := by
    simp [MM12.exchange]
  by_cases hc : σ MM12.oldArc = σ none
  · have heq : σ ∘ MM12.exchange.symm = σ := by
      funext a
      match a with
      | none => simpa [MM12.exchange] using hc
      | some none => simpa [MM12.exchange, MM12.oldArc] using hc.symm
      | some (some e) => nomatch e
    rw [heq]
  · have hc' : (σ ∘ MM12.exchange.symm) (some none) ≠ (σ ∘ MM12.exchange.symm) none := by
      rw [hswap.1, hswap.2]
      exact Ne.symm hc
    have h0 : Web.chi ((σ ∘ MM12.exchange.symm) (some none) =
        (σ ∘ MM12.exchange.symm) none) = (0 : R) := Web.chi_neg hc'
    have h0' : Web.chi (σ (some none) = σ none) = (0 : R) := Web.chi_neg hc
    rw [h0, h0', zero_mul, zero_mul]
    simp only [ite_self]

/-- Cross-leaf construction (`MM12` + `R10RightEvents.ofSquare`): self-inverse chain
endomorphism of `MM12.negativeCurl.complex` swapping the two closed circles in degree
zero and acting as the identity in degree one. -/
def mm12NegativeCurlExchangeHom :
    (MM12.negativeCurl (P := P) (k := k)).complex ⟶
      (MM12.negativeCurl (P := P) (k := k)).complex :=
  R10.RightEvents.ofSquare (MM12.pair.saddle (Option.some_ne_none none))
    (MM12.pair.saddle (Option.some_ne_none none))
    MM12.exchangeFoam (𝟙 (MM12.pair.surgery MM12.oldArc none))
    ((Category.comp_id _).trans (mm12_exchangeFoam_saddle (P := P) (k := k)).symm)

/-- The chain endomorphism `mm12NegativeCurlExchangeHom` is involutive. -/
theorem mm12NegativeCurlExchangeHom_sq :
    mm12NegativeCurlExchangeHom (P := P) (k := k) ≫ mm12NegativeCurlExchangeHom =
      𝟙 (MM12.negativeCurl (P := P) (k := k)).complex := by
  apply Cx.hom_ext
  refine Mat_.hom_ext _ _ fun (i : Bool) (j : Bool) => ?_
  cases i <;> cases j
  · rw [show (Cx.Hom.f (𝟙 (MM12.negativeCurl (P := P) (k := k)).complex)) false false =
        𝟙 MM12.pair from
      Mat_.id_apply_self (MM12.negativeCurl (P := P) (k := k)).complex.X false]
    change (∑ l : Bool, (mm12NegativeCurlExchangeHom (P := P) (k := k)).f false l ≫
        (mm12NegativeCurlExchangeHom (P := P) (k := k)).f l false) = 𝟙 MM12.pair
    rw [Fintype.sum_bool]
    dsimp only [mm12NegativeCurlExchangeHom, R10.RightEvents.ofSquare,
      R10.RightEvents.squareEntries]
    rw [Limits.zero_comp, zero_add, mm12_exchangeFoam_sq]
  · rw [show (Cx.Hom.f (𝟙 (MM12.negativeCurl (P := P) (k := k)).complex)) false true = 0 from
      Mat_.id_apply_of_ne (MM12.negativeCurl (P := P) (k := k)).complex.X false true
        Bool.false_ne_true]
    change (∑ l : Bool, (mm12NegativeCurlExchangeHom (P := P) (k := k)).f false l ≫
        (mm12NegativeCurlExchangeHom (P := P) (k := k)).f l true) = 0
    rw [Fintype.sum_bool]
    dsimp only [mm12NegativeCurlExchangeHom, R10.RightEvents.ofSquare,
      R10.RightEvents.squareEntries]
    rw [Limits.zero_comp, Limits.comp_zero, zero_add]
  · rw [show (Cx.Hom.f (𝟙 (MM12.negativeCurl (P := P) (k := k)).complex)) true false = 0 from
      Mat_.id_apply_of_ne (MM12.negativeCurl (P := P) (k := k)).complex.X true false
        Bool.false_ne_true.symm]
    change (∑ l : Bool, (mm12NegativeCurlExchangeHom (P := P) (k := k)).f true l ≫
        (mm12NegativeCurlExchangeHom (P := P) (k := k)).f l false) = 0
    rw [Fintype.sum_bool]
    dsimp only [mm12NegativeCurlExchangeHom, R10.RightEvents.ofSquare,
      R10.RightEvents.squareEntries]
    rw [Limits.comp_zero, Limits.zero_comp, zero_add]
  · rw [show (Cx.Hom.f (𝟙 (MM12.negativeCurl (P := P) (k := k)).complex)) true true =
        𝟙 (MM12.pair.surgery MM12.oldArc none) from
      Mat_.id_apply_self (MM12.negativeCurl (P := P) (k := k)).complex.X true]
    change (∑ l : Bool, (mm12NegativeCurlExchangeHom (P := P) (k := k)).f true l ≫
        (mm12NegativeCurlExchangeHom (P := P) (k := k)).f l true) =
      𝟙 (MM12.pair.surgery MM12.oldArc none)
    rw [Fintype.sum_bool]
    dsimp only [mm12NegativeCurlExchangeHom, R10.RightEvents.ofSquare,
      R10.RightEvents.squareEntries]
    rw [Limits.zero_comp, add_zero]
    exact Category.id_comp _

/-- Self-inverse chain automorphism of `MM12.negativeCurl.complex` induced by exchanging
the two closed circles. -/
def mm12NegativeCurlExchangeIso :
    (MM12.negativeCurl (P := P) (k := k)).complex ≅
      (MM12.negativeCurl (P := P) (k := k)).complex where
  hom := mm12NegativeCurlExchangeHom
  inv := mm12NegativeCurlExchangeHom
  hom_inv_id := mm12NegativeCurlExchangeHom_sq
  inv_hom_id := mm12NegativeCurlExchangeHom_sq

/-- The circle-exchange chain automorphism strictly intertwines `MM12.Event.removeLeft`
and `MM12.Event.removeRight`. -/
theorem mm12_exchangeIso_removeLeft :
    (mm12NegativeCurlExchangeIso (P := P) (k := k)).hom ≫
        MM12.Event.map (P := P) (k := k) MM12.Event.removeLeft =
      MM12.Event.map MM12.Event.removeRight := by
  apply Cx.hom_ext
  refine Mat_.hom_ext _ _ fun (i : Bool) (_ : Unit) => ?_
  change (∑ l : Bool, (mm12NegativeCurlExchangeHom (P := P) (k := k)).f i l ≫
      (MM12.Event.map (P := P) (k := k) MM12.Event.removeLeft).f l ()) = _
  rw [Fintype.sum_bool]
  cases i
  · dsimp only [mm12NegativeCurlExchangeHom, R10.RightEvents.ofSquare,
      R10.RightEvents.squareEntries, MM12.Event.map, MM12.firstProjection]
    rw [Limits.comp_zero, zero_add]
    rfl
  · dsimp only [mm12NegativeCurlExchangeHom, R10.RightEvents.ofSquare,
      R10.RightEvents.squareEntries, MM12.Event.map, MM12.firstProjection]
    rw [Limits.comp_zero, Limits.zero_comp, zero_add]

/-- The circle-exchange chain automorphism likewise strictly intertwines the two
decorated negative insertions `MM12Decorated.Event.insertLeft` and `insertRight`. -/
theorem mm12Decorated_insertLeft_exchangeIso :
    MM12Decorated.Event.map (P := P) (k := k) MM12Decorated.Event.insertLeft ≫
        (mm12NegativeCurlExchangeIso (P := P) (k := k)).hom =
      MM12Decorated.Event.map MM12Decorated.Event.insertRight := by
  apply Cx.hom_ext
  refine Mat_.hom_ext _ _ fun (_ : Unit) (j : Bool) => ?_
  change (∑ l : Bool,
      (MM12Decorated.Event.map (P := P) (k := k) MM12Decorated.Event.insertLeft).f () l ≫
      (mm12NegativeCurlExchangeHom (P := P) (k := k)).f l j) = _
  rw [Fintype.sum_bool]
  cases j
  · dsimp only [mm12NegativeCurlExchangeHom, R10.RightEvents.ofSquare,
      R10.RightEvents.squareEntries, MM12Decorated.Event.map, MM12Decorated.firstInclusion]
    rw [Limits.zero_comp, zero_add]
    rfl
  · dsimp only [mm12NegativeCurlExchangeHom, R10.RightEvents.ofSquare,
      R10.RightEvents.squareEntries, MM12Decorated.Event.map, MM12Decorated.firstInclusion]
    rw [Limits.comp_zero, Limits.zero_comp, zero_add]

/-- Explicit matrix entry formula for the downward positive double birth
`MM12.birthSource.birth ≫ MM12.newborn.birth`. -/
theorem mm12_doubleCup_entry (σ : Empty → Bool)
    (τ : (MM12.pair (P := P) (k := k)).E → Bool) :
    ((MM12.birthSource (P := P) (k := k)).birth ≫ MM12.newborn.birth).val σ τ =
      (((P.r (τ none))⁻¹ : Rˣ) : R) * (((P.r (τ MM12.oldArc))⁻¹ : Rˣ) : R) := by
  rw [MM12.doubleCup_val, Matrix.transpose_apply, MM12.doubleCap_entry]

/-- `MM12.reverseCoefficient` vanishes on `Cx.smulMap (0 : k) φ`. -/
theorem mm12_reverseCoefficient_smul_zero
    (φ : (MM12.negativeCurl (P := P) (k := k)).complex ⟶ (Diagram.flat MM12.empty).complex)
    (σ : (MM12.pair (P := P) (k := k)).E → Bool) :
    MM12.reverseCoefficient (Cx.smulMap (0 : k) φ) σ = 0 := by
  rw [MM12.reverseCoefficient_smul, map_zero, zero_mul]

/-- `MM12.coefficient` is `k`-linear under `Cx.smulMap`. -/
theorem mm12_coefficient_smul
    (φ : (Diagram.flat (MM12.birthSource (P := P) (k := k))).complex ⟶
      MM12.positiveCurl.complex)
    (c : k) (σ : (MM12.pair (P := P) (k := k)).E → Bool) :
    MM12.coefficient (Cx.smulMap c φ) σ =
      algebraMap k R c * MM12.coefficient φ σ := by
  have h : (Cx.smulMap c φ).f () true ≫ eqToHom (MM12.positive_last (P := P) (k := k)) =
      c • (φ.f () true ≫ eqToHom MM12.positive_last) := by
    apply FoamCat.hom_ext
    ext α β
    simp only [Cx.smulMap, FoamCat.comp_val, FoamCat.smul_val, Matrix.smul_mul,
      Matrix.smul_apply]
  simp only [MM12.coefficient, h, FoamCat.smul_val, Matrix.smul_apply,
    Algebra.smul_def, mul_left_comm, mul_assoc]

/-- The incoming saddle differential of `MM12.positiveCurl` has a zero column at
every mixed-pigment state `σ oldArc ≠ σ none`. -/
theorem mm12_positiveCurl_saddle_col_zero
    (σ : (MM12.pair (P := P) (k := k)).E → Bool)
    (hne : σ MM12.oldArc ≠ σ none) (τ : (MM12.pair (P := P) (k := k)).E → Bool) :
    ((MM12.positiveCurl (P := P) (k := k)).complex.d false true ≫
      eqToHom MM12.positive_last).val τ σ = 0 := by
  have hval : ((MM12.positiveCurl (P := P) (k := k)).complex.d false true ≫
      eqToHom MM12.positive_last).val =
      (MM12.positiveOther (P := P) (k := k)).web.saddleMat P MM12.oldArc none :=
    comp_eqToHom_web_val (Web.surgery_surgery MM12.pair.web MM12.oldArc none)
      ((MM12.positiveCurl (P := P) (k := k)).complex.d false true)
  rw [hval, Web.saddleMat, Matrix.diagonal_apply]
  by_cases h : τ = σ
  · subst h
    simp [Web.chi, hne]
  · simp [h]

/-- Downward positive `MM12.coefficient` is homotopy invariant at every mixed-pigment
state `σ oldArc ≠ σ none` (dual to `MM12.reverseCoefficient_homotopic`). -/
theorem mm12_coefficient_homotopic
    {φ ψ : (Diagram.flat (MM12.birthSource (P := P) (k := k))).complex ⟶
      (MM12.positiveCurl (P := P) (k := k)).complex}
    (h : Cx.Homotopic φ ψ) (σ : (MM12.pair (P := P) (k := k)).E → Bool)
    (hne : σ MM12.oldArc ≠ σ none) :
    MM12.coefficient φ σ = MM12.coefficient ψ σ := by
  have he := congrFun (congrFun h.some.eq ()) true
  let T := (MM12.positiveCurl (P := P) (k := k)).complex.X.X true
  let h₀ : MM12.birthSource (P := P) (k := k) ⟶
      (MM12.positiveCurl (P := P) (k := k)).complex.X.X false := h.some.h () false
  let h₁ : MM12.birthSource (P := P) (k := k) ⟶ T := h.some.h () true
  let φ₁ : MM12.birthSource (P := P) (k := k) ⟶ T := φ.f () true
  let ψ₁ : MM12.birthSource (P := P) (k := k) ⟶ T := ψ.f () true
  simp only [Mat_.add_apply, Mat_.comp_apply] at he
  change φ₁ =
    ((∑ _ : Unit, (0 : MM12.birthSource (P := P) (k := k) ⟶ MM12.birthSource) ≫ h₁) +
      (∑ j : Bool,
        (show MM12.birthSource (P := P) (k := k) ⟶
            (MM12.positiveCurl (P := P) (k := k)).complex.X.X j from h.some.h () j) ≫
        (show (MM12.positiveCurl (P := P) (k := k)).complex.X.X j ⟶ T from
          (MM12.positiveCurl (P := P) (k := k)).complex.d j true))) + ψ₁ at he
  rw [Fintype.sum_unique, Fintype.sum_bool] at he
  change φ₁ =
    ((0 : MM12.birthSource (P := P) (k := k) ⟶ MM12.birthSource) ≫ h₁ +
      (h₁ ≫ (0 : T ⟶ T) +
        h₀ ≫ (MM12.positiveCurl (P := P) (k := k)).complex.d false true)) + ψ₁ at he
  simp only [Limits.zero_comp, Limits.comp_zero, zero_add] at he
  have hcomp := congrArg (fun f : MM12.birthSource (P := P) (k := k) ⟶ T =>
      f ≫ eqToHom (MM12.positive_last (P := P) (k := k))) he
  simp only [Preadditive.add_comp, Category.assoc] at hcomp
  have hcol : ∀ τ : (MM12.pair (P := P) (k := k)).E → Bool,
      ((MM12.positiveCurl (P := P) (k := k)).complex.d false true ≫
        eqToHom (MM12.positive_last (P := P) (k := k))).val τ σ = 0 :=
    mm12_positiveCurl_saddle_col_zero σ hne
  have hzero : (h₀ ≫ ((MM12.positiveCurl (P := P) (k := k)).complex.d false true ≫
      eqToHom (MM12.positive_last (P := P) (k := k)))).val (fun e => nomatch e) σ = 0 := by
    rw [FoamCat.comp_val, Matrix.mul_apply]
    simp only [hcol, mul_zero, Finset.sum_const_zero]
  have hc := congrArg (fun f : MM12.birthSource (P := P) (k := k) ⟶ MM12.pair =>
    f.val (fun e => nomatch e) σ) hcomp
  rw [FoamCat.add_val, Matrix.add_apply, hzero, zero_add] at hc
  dsimp only [φ₁, ψ₁] at hc
  unfold MM12.coefficient
  congr 2
  convert hc using 2 <;> exact funext fun e => Empty.elim e

/-- Downward positive MM12 forces any homotopy scalar to `+1` over faithful scalars. -/
theorem mm12_scalar_one [FaithfulSMul k R]
    {φ : (Diagram.flat (MM12.birthSource (P := P) (k := k))).complex ⟶
      MM12.positiveCurl.complex}
    {c : k} (h : Cx.Homotopic φ (Cx.smulMap c (MM12.left.map MM12.Event.map)))
    (σ : (MM12.pair (P := P) (k := k)).E → Bool) (hne : σ MM12.oldArc ≠ σ none)
    (hφ : MM12.coefficient φ σ = 1) : c = 1 :=
  FaithfulSMul.algebraMap_injective k R (by
    simpa only [mm12_coefficient_smul, MM12.coefficient_left, mul_one, hφ, map_one]
      using (mm12_coefficient_homotopic h σ hne).symm)

/-- Downward positive MM12 admits the unique homotopy scalar `c = 1`. -/
theorem mm12_existsUnique_scalar [FaithfulSMul k R] :
    ∃! c : k, Cx.Homotopic ((MM12.left (P := P) (k := k)).map MM12.Event.map)
      (Cx.smulMap c (MM12.right.map MM12.Event.map)) := by
  refine ⟨1, MM12.homotopic.trans (.of_eq (cx_smulMap_one _).symm), fun c hc => ?_⟩
  have hc' : Cx.Homotopic ((MM12.left (P := P) (k := k)).map MM12.Event.map)
      (Cx.smulMap c (MM12.left.map MM12.Event.map)) :=
    hc.trans (.of_eq (congrArg (Cx.smulMap c) MM12.map_left_eq_right.symm))
  exact mm12_scalar_one hc' (fun a => a.isNone) Bool.false_ne_true
    (MM12.coefficient_left (fun a => a.isNone))

/-- Upward negative MM12 likewise admits the unique homotopy scalar `c = 1`. -/
theorem mm12_reverse_existsUnique_scalar [FaithfulSMul k R] :
    ∃! c : k, Cx.Homotopic ((MM12.reverseLeft (P := P) (k := k)).map MM12.Event.map)
      (Cx.smulMap c (MM12.reverseRight.map MM12.Event.map)) := by
  refine ⟨1, MM12.reverseHomotopic.trans (.of_eq (cx_smulMap_one _).symm), fun c hc => ?_⟩
  have hc' : Cx.Homotopic ((MM12.reverseLeft (P := P) (k := k)).map MM12.Event.map)
      (Cx.smulMap c (MM12.reverseLeft.map MM12.Event.map)) :=
    hc.trans (.of_eq (congrArg (Cx.smulMap c) MM12.map_reverseLeft_eq_reverseRight.symm))
  exact MM12.reverse_scalar_one hc' (fun a => a.isNone) Bool.false_ne_true
    (MM12.reverseCoefficient_left (fun a => a.isNone))

/-- The downward positive MM12 clip is not nullhomotopic over any nontrivial ring. -/
theorem mm12_left_not_nullhomotopic [Nontrivial R] :
    ¬ Cx.Homotopic ((MM12.left (P := P) (k := k)).map MM12.Event.map)
      (Cx.smulMap (0 : k) (MM12.left.map MM12.Event.map)) :=
  fun h => one_ne_zero ((MM12.coefficient_left (fun a => a.isNone)).symm.trans
    ((mm12_coefficient_homotopic h (fun a => a.isNone) Bool.false_ne_true).trans (by
      simp only [mm12_coefficient_smul, map_zero, zero_mul])))

/-- Closed-core transport (`MM12Transport`): positive projection equals the bare
closed dot-difference `circle.circleDotCap - circle.circleCap ≫ coreDot`. -/
theorem mm12Transport_positiveProjection_bare :
    (MovieTool.BentMorse.circlePairIso (P := P) (k := k) 0).hom ≫
      (FoamCat.reindex (MovieTool.BentMorse.noCuts Unit)).map
        (eqToHom FoamCat.posCurl_last.symm) ≫
      (FoamCat.reindex (MovieTool.BentMorse.noCuts Unit)).map
        FoamCat.positiveCurlProjectionFoam ≫
      (MovieTool.BentMorse.dividedCircleIso 1).inv =
    MovieTool.BentMorse.circle.circleDotCap -
      MovieTool.BentMorse.circle.circleCap ≫ MM12Transport.coreDot := by
  rw [MM12Transport.positiveProjection_dotDifference, MM12Transport.dotCap_eq]

/-- Closed-core transport (`MM12Transport`): negative inclusion equals the bare
closed dot-difference `circle.circleDotCup - coreDot ≫ circle.circleCup`. -/
theorem mm12Transport_negativeInclusion_bare :
    (MovieTool.BentMorse.dividedCircleIso (P := P) (k := k) (-1)).hom ≫
      (FoamCat.reindex (MovieTool.BentMorse.noCuts Unit)).map
        FoamCat.negativeCurlInclusionFoam ≫
      (FoamCat.reindex (MovieTool.BentMorse.noCuts Unit)).map
        (eqToHom FoamCat.negCurl_first) ≫
      (MovieTool.BentMorse.circlePairIso 0).inv =
    MovieTool.BentMorse.circle.circleDotCup -
      MM12Transport.coreDot ≫ MovieTool.BentMorse.circle.circleCup := by
  rw [MM12Transport.negativeInclusion_dotDifference, MM12Transport.dotCup_eq]

/-- Closed-core dotted-sphere normalization for `MM12Transport.dotCup` and `dotCap`. -/
theorem mm12Transport_dotCup_cap_and_cup_dotCap :
    MM12Transport.dotCup (P := P) (k := k) ≫ MovieTool.BentMorse.circle.circleCap =
        𝟙 (MovieTool.BentMorse.circle.shiftBy (-1)) ∧
      MovieTool.BentMorse.circle.circleCup ≫ MM12Transport.dotCap (P := P) (k := k) =
        𝟙 (MovieTool.BentMorse.circle.shiftBy 1) := by
  rw [MM12Transport.dotCup_eq, MM12Transport.dotCap_eq]
  exact ⟨FoamCat.circleDotCup_cap _, FoamCat.circleCup_dotCap _⟩

/-- In the closed bare-core coordinates of `MM12Transport`, the decorated negative R1
inclusion is orthogonal to the closed blue-merge sum `dotCap + circleCap ≫ coreDot`. -/
theorem mm12Transport_inclusion_orthogonal_merge :
    (MM12Transport.dotCup (P := P) (k := k) -
        MM12Transport.coreDot ≫ MovieTool.BentMorse.circle.circleCup) ≫
      (MM12Transport.dotCap +
        MovieTool.BentMorse.circle.circleCap ≫ MM12Transport.coreDot) = 0 := by
  rw [MM12Transport.dotCup_eq, MM12Transport.dotCap_eq, Preadditive.sub_comp,
    Preadditive.comp_add, Preadditive.comp_add]
  have h1 : (MovieTool.BentMorse.circle (P := P) (k := k)).circleDotCup ≫
      MovieTool.BentMorse.circle.circleDotCap = 0 := FoamCat.circleDotCup_dotCap _
  have h2 : (MovieTool.BentMorse.circle (P := P) (k := k)).circleDotCup ≫
      (MovieTool.BentMorse.circle.circleCap ≫ MM12Transport.coreDot) =
      MM12Transport.coreDot := by
    rw [← Category.assoc, FoamCat.circleDotCup_cap, Category.id_comp]
  have h3 : (MM12Transport.coreDot (P := P) (k := k) ≫
      MovieTool.BentMorse.circle.circleCup) ≫
      MovieTool.BentMorse.circle.circleDotCap = MM12Transport.coreDot := by
    rw [Category.assoc, FoamCat.circleCup_dotCap, Category.comp_id]
  have h4 : (MM12Transport.coreDot (P := P) (k := k) ≫
      MovieTool.BentMorse.circle.circleCup) ≫
      (MovieTool.BentMorse.circle.circleCap ≫ MM12Transport.coreDot) = 0 := by
    rw [Category.assoc, ← Category.assoc MovieTool.BentMorse.circle.circleCup,
      FoamCat.circleCup_cap, Limits.zero_comp, Limits.comp_zero]
  rw [h1, h2, h3, h4, zero_add, add_zero, sub_self]

/-- Closed-core retraction: capping the closed negative R1 inclusion recovers the
identity on the bare closed circle. -/
theorem mm12Transport_inclusion_cap :
    (MM12Transport.dotCup (P := P) (k := k) -
        MM12Transport.coreDot ≫ MovieTool.BentMorse.circle.circleCup) ≫
      MovieTool.BentMorse.circle.circleCap =
    𝟙 (MovieTool.BentMorse.circle.shiftBy (-1)) := by
  rw [MM12Transport.dotCup_eq, Preadditive.sub_comp, Category.assoc,
    FoamCat.circleDotCup_cap, FoamCat.circleCup_cap, Limits.comp_zero, sub_zero]

/-- Closed-core section: cupping into the closed positive R1 projection recovers
the identity on the shifted bare closed circle. -/
theorem mm12Transport_cup_projection :
    MovieTool.BentMorse.circle.circleCup ≫
      (MM12Transport.dotCap (P := P) (k := k) -
        MovieTool.BentMorse.circle.circleCap ≫ MM12Transport.coreDot) =
    𝟙 (MovieTool.BentMorse.circle.shiftBy 1) := by
  rw [MM12Transport.dotCap_eq, Preadditive.comp_sub, ← Category.assoc,
    FoamCat.circleCup_dotCap, FoamCat.circleCup_cap, Limits.zero_comp, sub_zero]

/-- Cross-leaf bridge (`MM12Decorated` ↔ `R10`): `MM12Decorated.insertFoam` equals
`R10.insert` on `MM12Decorated.core` at arc `none`. -/
theorem mm12Decorated_insertFoam_eq_r10_insert :
    MM12Decorated.insertFoam (P := P) (k := k) =
      eqToHom (by rfl : MM12.circle (P := P) (k := k) = MM12Decorated.core.shiftBy (-1)) ≫
      R10.insert (MM12Decorated.core (P := P) (k := k)) none ≫
      eqToHom (by rfl : MM12Decorated.core.circleObject = MM12.pair (P := P) (k := k)) := by
  apply FoamCat.hom_ext
  ext σ τ
  have hadm : (MM12Decorated.core (P := P) (k := k)).web.Adm σ :=
    fun p _ => match p with | none => rfl | some e => nomatch e
  simp only [MM12Decorated.insertFoam_entry, eqToHom_refl, Category.id_comp, Category.comp_id,
    R10.insert_entry, hadm, true_and]

/-- Capping the first-placement decorated negative insertion with `MM12.circle.death`
gives `+𝟙 MM12.circle`. -/
theorem mm12Decorated_insertFoam_death :
    MM12Decorated.insertFoam (P := P) (k := k) ≫ MM12.circle.death = 𝟙 MM12.circle := by
  have hdeath : MM12.circle.death (P := P) (k := k) =
      MM12Decorated.core.circleCap := by
    apply FoamCat.hom_ext
    rfl
  rw [MM12Decorated.insertFoam, hdeath]
  simp only [eqToHom_refl, Category.id_comp, Preadditive.sub_comp,
    Category.assoc, FoamCat.circleDotCup_cap, FoamCat.circleCup_cap, Limits.comp_zero, sub_zero]
  rfl

/-- Capping the second-placement decorated negative insertion with `MM12.oppositeCap`
gives `+𝟙 MM12.circle`. -/
theorem mm12Decorated_oppositeInsertFoam_oppositeCap :
    MM12Decorated.oppositeInsertFoam (P := P) (k := k) ≫ MM12.oppositeCap =
      𝟙 MM12.circle := by
  rw [MM12Decorated.oppositeInsertFoam, MM12.oppositeCap, Category.assoc,
    ← Category.assoc MM12.exchangeFoam, mm12_exchangeFoam_sq, Category.id_comp,
    mm12Decorated_insertFoam_death]

/-- Exact entry formula for capping the second-placement decorated insertion with the
first cap `MM12.circle.death`: an antisymmetric off-diagonal kernel vanishing on `σ = τ`. -/
theorem mm12Decorated_oppositeInsertFoam_death_entry
    (σ τ : (MM12.circle (P := P) (k := k)).E → Bool) :
    (MM12Decorated.oppositeInsertFoam (P := P) (k := k) ≫ MM12.circle.death).val σ τ =
      (((P.r (τ none))⁻¹ : Rˣ) : R) * (((P.r (σ none))⁻¹ : Rˣ) : R) *
        (P.dot none τ - P.dot none σ) := by
  change ((MM12Decorated.oppositeInsertFoam (P := P) (k := k)).val ⬝
    MM12.circle.web.deathMat P) σ τ = _
  rw [Matrix.mul_apply]
  erw [Finset.sum_eq_single (Web.extend (σ none) τ)]
  · simp only [MM12Decorated.oppositeInsertFoam_entry, MM12Decorated.insertFoam_entry,
      Web.deathMat, MM12.circle_adm, true_and, Web.extend_comp_some, Web.extend_none,
      Web.chi_pos trivial, one_mul]
    have hcomp : (Web.extend (σ none) τ ∘ MM12.exchange) ∘ some = σ := by
      funext a
      match a with
      | none => simp [MM12.exchange, MM12.oldArc]
      | some e => nomatch e
    have hdot : P.dot none (Web.extend (σ none) τ ∘ MM12.exchange) = P.dot none τ := by
      simp [Pigments.dot, MM12.exchange, MM12.oldArc, Web.extend]
    have hr : (Web.extend (σ none) τ ∘ MM12.exchange) none = τ none := by
      simp [MM12.exchange, MM12.oldArc, Web.extend]
    rw [Web.chi_pos hcomp, one_mul, hdot, hr]
    ring
  · intro b _ hb
    by_cases h1 : b ∘ some = τ
    · have hne : b none ≠ σ none := fun h2 => hb ((Web.eq_extend_iff b (σ none) τ).mpr ⟨h2, h1⟩)
      have hne' : (b ∘ MM12.exchange) ∘ some ≠ σ := by
        intro heq
        have hb0 : b none = σ none := by
          simpa only [Function.comp_apply, MM12.exchange, Equiv.swap_apply_left] using
            congrFun heq none
        exact hne hb0
      simp [MM12Decorated.oppositeInsertFoam_entry, MM12Decorated.insertFoam_entry,
        Web.chi_neg hne']
    · simp [Web.deathMat, Web.chi_neg (fun h : MM12.circle.web.Adm τ ∧ b ∘ some = τ => h1 h.2)]
  · exact fun h => (h (Finset.mem_univ _)).elim

/-- Precomposing the first decorated insertion + first cap with `MM12Decorated.source.birth`
recovers `+MM12Decorated.source.birth`, whereas the second placement gives
`-MM12Decorated.source.birth`. -/
theorem mm12Decorated_birth_insert_death_signs :
    MM12Decorated.source.birth (P := P) (k := k) ≫
        (MM12Decorated.insertFoam ≫ MM12.circle.death) = MM12Decorated.source.birth ∧
      MM12Decorated.source.birth (P := P) (k := k) ≫
        (MM12Decorated.oppositeInsertFoam ≫ MM12.circle.death) =
        -MM12Decorated.source.birth := by
  constructor
  · exact (congrArg (MM12Decorated.source.birth ≫ ·) mm12Decorated_insertFoam_death).trans
      (Category.comp_id _)
  · rw [← Category.assoc, MM12Decorated.birth_oppositeInsertFoam, Preadditive.neg_comp,
      Category.assoc]
    exact congrArg Neg.neg
      ((congrArg (MM12Decorated.source.birth ≫ ·) mm12Decorated_insertFoam_death).trans
        (Category.comp_id _))

/-- `MM12Decorated.coefficient` is `k`-linear under `Cx.smulMap`. -/
theorem mm12Decorated_coefficient_smul
    (φ : (Diagram.flat (MM12Decorated.source (P := P) (k := k))).complex ⟶
      MM12.negativeCurl.complex) (c : k) :
    MM12Decorated.coefficient (Cx.smulMap c φ) =
      algebraMap k R c * MM12Decorated.coefficient φ := by
  simp only [MM12Decorated.coefficient, Cx.smulMap, FoamCat.smul_val, Matrix.smul_apply,
    Algebra.smul_def]
  ring

/-- `MM12Decorated.coefficient` vanishes on `Cx.smulMap (0 : k) φ`. -/
theorem mm12Decorated_coefficient_smul_zero
    (φ : (Diagram.flat (MM12Decorated.source (P := P) (k := k))).complex ⟶
      MM12.negativeCurl.complex) :
    MM12Decorated.coefficient (Cx.smulMap (0 : k) φ) = 0 := by
  rw [mm12Decorated_coefficient_smul, map_zero, zero_mul]

/-- Any two homotopic chain maps `source ⟶ negativeCurl` have identical degree-zero
components, because no differential enters homological degree zero. -/
theorem mm12Decorated_homotopic_f_false
    {φ ψ : (Diagram.flat (MM12Decorated.source (P := P) (k := k))).complex ⟶
      MM12.negativeCurl.complex}
    (h : Cx.Homotopic φ ψ) : φ.f () false = ψ.f () false :=
  Cx.homotopic_entry h () false (fun _ => rfl) (fun j => by cases j <;> rfl)

/-- `MM12Decorated.coefficient` is strictly invariant under chain homotopy. -/
theorem mm12Decorated_coefficient_homotopic
    {φ ψ : (Diagram.flat (MM12Decorated.source (P := P) (k := k))).complex ⟶
      MM12.negativeCurl.complex}
    (h : Cx.Homotopic φ ψ) :
    MM12Decorated.coefficient φ = MM12Decorated.coefficient ψ := by
  simp only [MM12Decorated.coefficient, mm12Decorated_homotopic_f_false h]

/-- Neither raw decorated clip is nullhomotopic over any nontrivial ring. -/
theorem mm12Decorated_not_nullhomotopic [Nontrivial R] :
    ¬ Cx.Homotopic ((MM12Decorated.left (P := P) (k := k)).map MM12Decorated.Event.map)
        (Cx.smulMap (0 : k) (MM12Decorated.left.map MM12Decorated.Event.map)) ∧
      ¬ Cx.Homotopic ((MM12Decorated.right (P := P) (k := k)).map MM12Decorated.Event.map)
        (Cx.smulMap (0 : k) (MM12Decorated.right.map MM12Decorated.Event.map)) := by
  constructor
  · intro h
    exact one_ne_zero (MM12Decorated.coefficient_left.symm.trans
      ((mm12Decorated_coefficient_homotopic h).trans (mm12Decorated_coefficient_smul_zero _)))
  · intro h
    have hneg : (-1 : R) = 0 := MM12Decorated.coefficient_right.symm.trans
      ((mm12Decorated_coefficient_homotopic h).trans (mm12Decorated_coefficient_smul_zero _))
    exact one_ne_zero (neg_eq_zero.mp hneg)

/-- Over any nontrivial ring (with `Invertible (2 : R)`), the two *raw* decorated
MM12 clips are strictly NOT homotopic: the relative minus sign is a genuine
homotopy-class obstruction. -/
theorem mm12Decorated_raw_not_homotopic [Nontrivial R] :
    ¬ Cx.Homotopic ((MM12Decorated.left (P := P) (k := k)).map MM12Decorated.Event.map)
      (MM12Decorated.right.map MM12Decorated.Event.map) := by
  intro h
  have h1 : (1 : R) = -1 :=
    MM12Decorated.coefficient_left.symm.trans
      ((mm12Decorated_coefficient_homotopic h).trans MM12Decorated.coefficient_right)
  exact Invertible.ne_zero (2 : R) (by linear_combination h1)

/-- Over faithful scalars, `c = -1` is the UNIQUE scalar relating the raw decorated
MM12 clips up to homotopy. -/
theorem mm12Decorated_existsUnique_scalar [FaithfulSMul k R] :
    ∃! c : k, Cx.Homotopic
      ((MM12Decorated.left (P := P) (k := k)).map MM12Decorated.Event.map)
      (Cx.smulMap c (MM12Decorated.right.map MM12Decorated.Event.map)) := by
  refine ⟨-1, .of_eq MM12Decorated.map_left_eq_corrected_right, fun c hc => ?_⟩
  have hval := mm12Decorated_coefficient_homotopic hc
  rw [MM12Decorated.coefficient_left, mm12Decorated_coefficient_smul,
    MM12Decorated.coefficient_right, mul_neg_one] at hval
  exact FaithfulSMul.algebraMap_injective k R (by
    rw [map_neg, map_one]
    linear_combination hval)

/-- Both equal-pigment entries of `source.birth ≫ insertFoam` vanish identically. -/
theorem mm12Decorated_birth_insertFoam_equal_zero (σ : Empty → Bool)
    (τ : (MM12.pair (P := P) (k := k)).E → Bool)
    (heq : τ MM12.oldArc = τ none) :
    ((MM12Decorated.source (P := P) (k := k)).birth ≫ MM12Decorated.insertFoam).val σ τ = 0 := by
  rw [MM12Decorated.birth_insertFoam_entry]
  simp [Pigments.dot, heq]

/-- Packaged pillar structure for MM12 closed undotted and decorated curl transport,
unifying `MM12`, `MM12Transport`, and `MM12Decorated` (with cross-links to `R10`). -/
structure MM12TransportDecoratedPackage : Prop where
  /-- Exact chain-map equality of downward positive undotted MM12 clips. -/
  undottedDownEq :
    (MM12.left (P := P) (k := k)).map MM12.Event.map = MM12.right.map MM12.Event.map
  /-- Exact chain-map equality of upward negative undotted MM12 clips. -/
  undottedUpEq :
    (MM12.reverseLeft (P := P) (k := k)).map MM12.Event.map =
      MM12.reverseRight.map MM12.Event.map
  /-- Involutive circle-exchange automorphism intertwines `removeLeft` and `removeRight`. -/
  exchangeRemoveIntertwine :
    (mm12NegativeCurlExchangeIso (P := P) (k := k)).hom ≫
        MM12.Event.map MM12.Event.removeLeft =
      MM12.Event.map MM12.Event.removeRight
  /-- Involutive circle-exchange automorphism intertwines decorated insertions. -/
  exchangeInsertIntertwine :
    MM12Decorated.Event.map MM12Decorated.Event.insertLeft ≫
        (mm12NegativeCurlExchangeIso (P := P) (k := k)).hom =
      MM12Decorated.Event.map MM12Decorated.Event.insertRight
  /-- Closed-core transport formula for positive projection (`MM12Transport`). -/
  transportPosProj :
    (MovieTool.BentMorse.circlePairIso (P := P) (k := k) 0).hom ≫
      (FoamCat.reindex (MovieTool.BentMorse.noCuts Unit)).map
        (eqToHom FoamCat.posCurl_last.symm) ≫
      (FoamCat.reindex (MovieTool.BentMorse.noCuts Unit)).map
        FoamCat.positiveCurlProjectionFoam ≫
      (MovieTool.BentMorse.dividedCircleIso 1).inv =
    MovieTool.BentMorse.circle.circleDotCap -
      MovieTool.BentMorse.circle.circleCap ≫ MM12Transport.coreDot
  /-- Closed-core transport formula for negative inclusion (`MM12Transport`). -/
  transportNegIncl :
    (MovieTool.BentMorse.dividedCircleIso (P := P) (k := k) (-1)).hom ≫
      (FoamCat.reindex (MovieTool.BentMorse.noCuts Unit)).map
        FoamCat.negativeCurlInclusionFoam ≫
      (FoamCat.reindex (MovieTool.BentMorse.noCuts Unit)).map
        (eqToHom FoamCat.negCurl_first) ≫
      (MovieTool.BentMorse.circlePairIso 0).inv =
    MovieTool.BentMorse.circle.circleDotCup -
      MM12Transport.coreDot ≫ MovieTool.BentMorse.circle.circleCup
  /-- Closed-core orthogonality of negative inclusion and blue merge (`MM12Transport`). -/
  transportOrthogonal :
    (MM12Transport.dotCup (P := P) (k := k) -
        MM12Transport.coreDot ≫ MovieTool.BentMorse.circle.circleCup) ≫
      (MM12Transport.dotCap +
        MovieTool.BentMorse.circle.circleCap ≫ MM12Transport.coreDot) = 0
  /-- Raw decorated negative-sign identity (`MM12Decorated`). -/
  decoratedRawSign :
    (MM12Decorated.right (P := P) (k := k)).map MM12Decorated.Event.map =
      Cx.smulMap (-1 : k) (MM12Decorated.left.map MM12Decorated.Event.map)
  /-- Explicitly sign-corrected decorated comparison (`MM12Decorated`). -/
  decoratedCorrected :
    (MM12Decorated.left (P := P) (k := k)).map MM12Decorated.Event.map =
      Cx.smulMap (-1 : k) (MM12Decorated.right.map MM12Decorated.Event.map)
  /-- Decorated cap retraction at both placements. -/
  decoratedRetractions :
    MM12Decorated.insertFoam (P := P) (k := k) ≫ MM12.circle.death = 𝟙 MM12.circle ∧
      MM12Decorated.oppositeInsertFoam (P := P) (k := k) ≫ MM12.oppositeCap = 𝟙 MM12.circle
  /-- Cross-leaf identification of `MM12Decorated.insertFoam` with `R10.insert`. -/
  r10InsertBridge :
    MM12Decorated.insertFoam (P := P) (k := k) =
      eqToHom (by rfl : MM12.circle (P := P) (k := k) = MM12Decorated.core.shiftBy (-1)) ≫
      R10.insert (MM12Decorated.core (P := P) (k := k)) none ≫
      eqToHom (by rfl : MM12Decorated.core.circleObject = MM12.pair (P := P) (k := k))

/-- Canonical witness of `MM12TransportDecoratedPackage`. -/
theorem MM12TransportDecoratedPackage.canonical :
    MM12TransportDecoratedPackage (P := P) (k := k) where
  undottedDownEq := MM12.map_left_eq_right
  undottedUpEq := MM12.map_reverseLeft_eq_reverseRight
  exchangeRemoveIntertwine := mm12_exchangeIso_removeLeft
  exchangeInsertIntertwine := mm12Decorated_insertLeft_exchangeIso
  transportPosProj := mm12Transport_positiveProjection_bare
  transportNegIncl := mm12Transport_negativeInclusion_bare
  transportOrthogonal := mm12Transport_inclusion_orthogonal_merge
  decoratedRawSign := MM12Decorated.map_right_eq_neg_left
  decoratedCorrected := MM12Decorated.map_left_eq_corrected_right
  decoratedRetractions := ⟨mm12Decorated_insertFoam_death,
    mm12Decorated_oppositeInsertFoam_oppositeCap⟩
  r10InsertBridge := mm12Decorated_insertFoam_eq_r10_insert

end MM12Section

/-! ### Section 3: Algebraic Symmetry Orbits, Duality, and Context Functoriality -/

section SymmetrySection

variable {R : Type} [CommRing R] {P : Pigments R} {k : Type} [CommRing k]
  [Algebra k R] [Invertible (2 : R)]

/-- Swap the left and right evaluated clips of a `Movie.ComparisonData`. -/
def comparisonSwap (d : Movie.ComparisonData (P := P) (k := k)) :
    Movie.ComparisonData (P := P) (k := k) :=
  ⟨d.boundary, d.source, d.target, d.right, d.left⟩

/-- Swapping `left` and `right` in `ComparisonData` is involutive. -/
theorem comparisonSwap_involutive (d : Movie.ComparisonData (P := P) (k := k)) :
    comparisonSwap (comparisonSwap d) = d := rfl

/-- Honest homotopy of a comparison is symmetric under swapping `left` and `right`. -/
theorem comparisonHolds_swap {d : Movie.ComparisonData (P := P) (k := k)}
    (h : d.Holds) : (comparisonSwap d).Holds :=
  h.symm

/-- Scaling both sides of a `ComparisonData` by any scalar `c : k`. -/
def comparisonSmul (c : k) (d : Movie.ComparisonData (P := P) (k := k)) :
    Movie.ComparisonData (P := P) (k := k) :=
  ⟨d.boundary, d.source, d.target, Cx.smulMap c d.left, Cx.smulMap c d.right⟩

/-- Scaling a chain homotopy by any scalar `c : k` preserves honest homotopy. -/
theorem cx_homotopic_smul {C : Type} {K L : Cx (FoamCat P k C)}
    {φ ψ : K ⟶ L} (c : k) (h : Cx.Homotopic φ ψ) :
    Cx.Homotopic (Cx.smulMap c φ) (Cx.smulMap c ψ) := by
  refine ⟨⟨fun i j => c • h.some.h i j, ?_, ?_⟩⟩
  · intro i j hne
    have h0 : h.some.h i j ≠ 0 := fun hz => hne (by dsimp only; rw [hz, smul_zero])
    exact h.some.deg i j h0
  · refine Mat_.hom_ext _ _ fun i j => ?_
    have he := congrArg (fun m => c • m) (congrFun (congrFun h.some.eq i) j)
    simp only [Mat_.add_apply, Mat_.comp_apply, smul_add, Finset.smul_sum] at he
    change c • φ.f i j =
      ((∑ l, K.d i l ≫ (c • h.some.h l j)) +
        (∑ l, (c • h.some.h i l) ≫ L.d l j)) + c • ψ.f i j
    have hcomp1 : ∀ l, K.d i l ≫ (c • h.some.h l j) = c • (K.d i l ≫ h.some.h l j) :=
      fun l => FoamCat.hom_ext (Matrix.mul_smul _ _ _)
    have hcomp2 : ∀ l, (c • h.some.h i l) ≫ L.d l j = c • (h.some.h i l ≫ L.d l j) :=
      fun l => FoamCat.hom_ext (Matrix.smul_mul _ _ _)
    simp only [hcomp1, hcomp2]
    exact he

/-- Scaling both clips of a valid comparison preserves `ComparisonData.Holds`. -/
theorem comparisonHolds_smul {d : Movie.ComparisonData (P := P) (k := k)}
    (c : k) (h : d.Holds) : (comparisonSmul c d).Holds :=
  cx_homotopic_smul c h

/-- Algebraic symmetry orbits are transitive: composing two finite orbit paths
yields a single finite orbit path. -/
def symmetryOrbitTrans {a b c : Movie.ComparisonData (P := P) (k := k)}
    (o₁ : Movie.SymmetryOrbit a b) (o₂ : Movie.SymmetryOrbit b c) :
    Movie.SymmetryOrbit a c := by
  induction o₂ with
  | refl => exact o₁
  | dual _ ih => exact .dual ih
  | map F _ ih => exact .map F ih
  | between s t _ ih => exact .between s t ih
  | place H _ ih => exact .place H ih

/-- Composing a symmetry orbit with a base validity proof preserves `Holds` across
the transitive closure. -/
theorem symmetryOrbitTrans_holds {a b c : Movie.ComparisonData (P := P) (k := k)}
    (o₁ : Movie.SymmetryOrbit a b) (o₂ : Movie.SymmetryOrbit b c) (ha : a.Holds) :
    c.Holds :=
  (symmetryOrbitTrans o₁ o₂).holds ha

/-- Dualized downward MM11 comparison holds via the algebraic symmetry orbit. -/
theorem mm11_dual_holds {C : Type} (X : FoamCat P k C) (a : X.E) :
    (MM11MM12Symmetry.mm11 (P := P) (k := k) X a).dual.Holds :=
  MM11MM12Symmetry.mm11_orbit X a (.dual .refl)

/-- Dualized upward MM11 comparison holds via the algebraic symmetry orbit. -/
theorem mm11Reverse_dual_holds {C : Type} (X : FoamCat P k C) (a : X.E) :
    (MM11MM12Symmetry.mm11Reverse (P := P) (k := k) X a).dual.Holds :=
  MM11MM12Symmetry.mm11Reverse_orbit X a (.dual .refl)

/-- Dualized downward undotted MM12 comparison holds via the symmetry orbit. -/
theorem mm12_dual_holds :
    (MM11MM12Symmetry.mm12 (P := P) (k := k)).dual.Holds :=
  MM11MM12Symmetry.mm12_orbit (.dual .refl)

/-- Dualized upward undotted MM12 comparison holds via the symmetry orbit. -/
theorem mm12Reverse_dual_holds :
    (MM11MM12Symmetry.mm12Reverse (P := P) (k := k)).dual.Holds :=
  MM11MM12Symmetry.mm12Reverse_orbit (.dual .refl)

/-- Dualized sign-corrected decorated MM12 comparison holds via the symmetry orbit. -/
theorem mm12Decorated_dual_holds :
    (MM11MM12Symmetry.mm12Decorated (P := P) (k := k)).dual.Holds :=
  MM11MM12Symmetry.mm12Decorated_orbit (.dual .refl)

/-- Any additive functor transports all five canonical MM11/MM12 comparisons while
preserving scalar `+1`. -/
theorem mm11_mm12_map_holds {C D : Type} (X : FoamCat P k C) (a : X.E)
    (F : FoamCat P k C ⥤ FoamCat P k D) [F.Additive]
    (G : FoamCat P k Empty ⥤ FoamCat P k D) [G.Additive] :
    ((MM11MM12Symmetry.mm11 X a).map F).Holds ∧
      ((MM11MM12Symmetry.mm11Reverse X a).map F).Holds ∧
      ((MM11MM12Symmetry.mm12 (P := P) (k := k)).map G).Holds ∧
      ((MM11MM12Symmetry.mm12Reverse (P := P) (k := k)).map G).Holds ∧
      ((MM11MM12Symmetry.mm12Decorated (P := P) (k := k)).map G).Holds :=
  ⟨MM11MM12Symmetry.mm11_orbit X a (.map (d := MM11MM12Symmetry.mm11 X a) F .refl),
    MM11MM12Symmetry.mm11Reverse_orbit X a (.map (d := MM11MM12Symmetry.mm11Reverse X a) F .refl),
    MM11MM12Symmetry.mm12_orbit (.map (d := MM11MM12Symmetry.mm12) G .refl),
    MM11MM12Symmetry.mm12Reverse_orbit (.map (d := MM11MM12Symmetry.mm12Reverse) G .refl),
    MM11MM12Symmetry.mm12Decorated_orbit (.map (d := MM11MM12Symmetry.mm12Decorated) G .refl)⟩

/-- Any endpoint chain isomorphisms preserve downward positive MM12 with scalar `+1`. -/
theorem mm12_between_holds {K L : Cx (FoamCat P k Empty)}
    (s : K ≅ (Diagram.flat (MM12.birthSource (P := P) (k := k))).complex)
    (t : L ≅ (MM12.positiveCurl (P := P) (k := k)).complex) :
    ((MM11MM12Symmetry.mm12 (P := P) (k := k)).between s t).Holds :=
  MM11MM12Symmetry.mm12_orbit (.between (d := MM11MM12Symmetry.mm12) s t .refl)

/-- Any endpoint chain isomorphisms preserve upward negative MM12 with scalar `+1`. -/
theorem mm12Reverse_between_holds {K L : Cx (FoamCat P k Empty)}
    (s : K ≅ (MM12.negativeCurl (P := P) (k := k)).complex)
    (t : L ≅ (Diagram.flat (MM12.empty (P := P) (k := k))).complex) :
    ((MM11MM12Symmetry.mm12Reverse (P := P) (k := k)).between s t).Holds :=
  MM11MM12Symmetry.mm12Reverse_orbit (.between (d := MM11MM12Symmetry.mm12Reverse) s t .refl)

/-- Any endpoint chain isomorphisms preserve corrected decorated MM12 with scalar `+1`. -/
theorem mm12Decorated_between_holds {K L : Cx (FoamCat P k Empty)}
    (s : K ≅ (Diagram.flat (MM12Decorated.source (P := P) (k := k))).complex)
    (t : L ≅ (MM12.negativeCurl (P := P) (k := k)).complex) :
    ((MM11MM12Symmetry.mm12Decorated (P := P) (k := k)).between s t).Holds :=
  MM11MM12Symmetry.mm12Decorated_orbit (.between (d := MM11MM12Symmetry.mm12Decorated) s t .refl)

/-- Downward positive MM12 maps agree strictly after insertion into any `DiagramContext`. -/
theorem mm12_inContext_eq {C : Type} (H : DiagramContext P k Empty C) :
    (Movie.inContext H (MM12.left (P := P) (k := k))).map MM12.Event.map =
      (Movie.inContext H MM12.right).map MM12.Event.map :=
  congrArg H.map MM12.map_left_eq_right

/-- Upward negative MM12 maps agree strictly after insertion into any `DiagramContext`. -/
theorem mm12_reverseInContext_eq {C : Type} (H : DiagramContext P k Empty C) :
    (Movie.inContext H (MM12.reverseLeft (P := P) (k := k))).map MM12.Event.map =
      (Movie.inContext H MM12.reverseRight).map MM12.Event.map :=
  congrArg H.map MM12.map_reverseLeft_eq_reverseRight

/-- Corrected decorated MM12 maps agree strictly after insertion into any `DiagramContext`. -/
theorem mm12Decorated_corrected_inContext_eq {C : Type} (H : DiagramContext P k Empty C) :
    H.map ((MM12Decorated.left (P := P) (k := k)).map MM12Decorated.Event.map) =
      H.map (Cx.smulMap (-1 : k) (MM12Decorated.right.map MM12Decorated.Event.map)) :=
  congrArg H.map MM12Decorated.map_left_eq_corrected_right

/-- The dualized corrected decorated MM12 clips agree strictly as chain maps. -/
theorem mm12Decorated_dual_corrected :
    FoamCat.dualChain ((MM12Decorated.left (P := P) (k := k)).map MM12Decorated.Event.map) =
      Cx.smulMap (-1 : k)
        (FoamCat.dualChain (MM12Decorated.right.map MM12Decorated.Event.map)) :=
  (congrArg FoamCat.dualChain MM12Decorated.map_left_eq_corrected_right).trans
    (FoamCat.dualChain_smul _ _)

/-- The dualized raw decorated MM12 left and right clips are strictly unequal over any
nontrivial coefficient ring: duality retains the relative minus sign as a genuine
obstruction. -/
theorem mm12Decorated_dual_raw_ne [Nontrivial R] :
    FoamCat.dualChain ((MM12Decorated.left (P := P) (k := k)).map MM12Decorated.Event.map) ≠
      FoamCat.dualChain (MM12Decorated.right.map MM12Decorated.Event.map) := by
  intro heq
  have hraw := MM11MM12Symmetry.decorated_dual_raw (P := P) (k := k)
  let L := (MM12Decorated.left (P := P) (k := k)).map MM12Decorated.Event.map
  have heq' : FoamCat.dualChain L = Cx.smulMap (-1 : k) (FoamCat.dualChain L) :=
    heq.trans hraw
  have hcoef := congrArg
    (fun φ => FoamCat.movieCoefficient
      (K := FoamCat.dualCx (MM12.negativeCurl (P := P) (k := k)).complex)
      (L := FoamCat.dualCx (Diagram.flat (MM12Decorated.source (P := P) (k := k))).complex)
      false () MM12Decorated.mixed (fun e => nomatch e) φ) heq'
  have h1 : FoamCat.movieCoefficient
      (K := FoamCat.dualCx (MM12.negativeCurl (P := P) (k := k)).complex)
      (L := FoamCat.dualCx (Diagram.flat (MM12Decorated.source (P := P) (k := k))).complex)
      false () MM12Decorated.mixed (fun e => nomatch e) (FoamCat.dualChain L) =
      (((P.r false)⁻¹ : Rˣ) : R) * (P.r true : R) := by
    change (L.f () false).val (fun e => nomatch e) MM12Decorated.mixed = _
    dsimp only [L]
    rw [MM12Decorated.left_component, MM12Decorated.birth_insertFoam_mixed]
  have h2 : FoamCat.movieCoefficient
      (K := FoamCat.dualCx (MM12.negativeCurl (P := P) (k := k)).complex)
      (L := FoamCat.dualCx (Diagram.flat (MM12Decorated.source (P := P) (k := k))).complex)
      false () MM12Decorated.mixed (fun e => nomatch e)
      (Cx.smulMap (-1 : k) (FoamCat.dualChain L)) =
      -((((P.r false)⁻¹ : Rˣ) : R) * (P.r true : R)) := by
    rw [← FoamCat.dualChain_smul]
    change ((-1 : k) • L.f () false).val (fun e => nomatch e) MM12Decorated.mixed = _
    dsimp only [L]
    rw [neg_one_smul, FoamCat.neg_val, Matrix.neg_apply, MM12Decorated.left_component,
      MM12Decorated.birth_insertFoam_mixed]
  rw [h1, h2] at hcoef
  have hunit : IsUnit ((((P.r false)⁻¹ : Rˣ) : R) * (P.r true : R)) :=
    ((P.r false)⁻¹).isUnit.mul (P.r true).isUnit
  have hzero : (2 : R) * ((((P.r false)⁻¹ : Rˣ) : R) * (P.r true : R)) = 0 := by
    linear_combination hcoef
  exact Invertible.ne_zero (2 : R) (hunit.mul_left_eq_zero.mp hzero)

/-- Package the downward `R10Comparison` left/right comparison as a `Movie.ComparisonData`
inside the algebraic symmetry orbit framework. -/
def r10DownComparisonData {C : Type} (X : FoamCat P k C) {a b : X.E} (hab : a ≠ b) :
    Movie.ComparisonData (P := P) (k := k) :=
  .ofMaps (R10.downComparisonChain X hab false) (R10.downComparisonChain X hab true)

/-- Package the upward `R10Comparison` left/right comparison as a `Movie.ComparisonData`. -/
def r10UpComparisonData {C : Type} (X : FoamCat P k C) {a b : X.E} (hab : a ≠ b) :
    Movie.ComparisonData (P := P) (k := k) :=
  .ofMaps (R10.upComparisonChain X hab false) (R10.upComparisonChain X hab true)

/-- Package the downward two-event left/right collar factorization comparison
(`R10LeftEvents.downward`) as a `Movie.ComparisonData`. -/
def r10LeftRightDownData : Movie.ComparisonData (P := P) (k := k) :=
  .ofMaps
    (R10.LeftEvents.insertion (FoamCat.twoArcs (P := P) (k := k)) false ≫
      R10.LeftEvents.saddleDown FoamCat.twoArcs Bool.false_ne_true)
    (R10.RightEvents.insertion (FoamCat.twoArcs (P := P) (k := k)) true ≫
      R10.RightEvents.saddleDown FoamCat.twoArcs Bool.false_ne_true)

/-- Package the upward two-event left/right collar factorization comparison
(`R10LeftEvents.upward`) as a `Movie.ComparisonData`. -/
def r10LeftRightUpData : Movie.ComparisonData (P := P) (k := k) :=
  .ofMaps
    (R10.LeftEvents.saddleUp (P := P) (k := k) ≫
      R10.LeftEvents.removal FoamCat.twoArcs false)
    (R10.RightEvents.saddleUp (FoamCat.twoArcs (P := P) (k := k)) Bool.false_ne_true ≫
      R10.RightEvents.removal FoamCat.twoArcs true)

/-- Cross-leaf orbit closure (`MM11MM12Symmetry` + `R10Comparison`): every member of the
algebraic symmetry orbit of `r10DownComparisonData` holds with scalar `+1`. -/
theorem r10DownComparison_orbit {C : Type} (X : FoamCat P k C) {a b : X.E} (hab : a ≠ b)
    {d : Movie.ComparisonData (P := P) (k := k)}
    (o : Movie.SymmetryOrbit (r10DownComparisonData X hab) d) : d.Holds :=
  o.holds (.of_eq (R10.downComparisonChain_eq X hab))

/-- Cross-leaf orbit closure (`MM11MM12Symmetry` + `R10Comparison`): every member of the
algebraic symmetry orbit of `r10UpComparisonData` holds with scalar `+1`. -/
theorem r10UpComparison_orbit {C : Type} (X : FoamCat P k C) {a b : X.E} (hab : a ≠ b)
    {d : Movie.ComparisonData (P := P) (k := k)}
    (o : Movie.SymmetryOrbit (r10UpComparisonData X hab) d) : d.Holds :=
  o.holds (.of_eq (R10.upComparisonChain_eq X hab))

/-- Cross-leaf orbit closure (`MM11MM12Symmetry` + `R10LeftEvents`/`R10RightEvents`):
every member of the symmetry orbit of the downward left/right collar event comparison
holds with scalar `+1`. -/
theorem r10LeftRightDown_orbit {d : Movie.ComparisonData (P := P) (k := k)}
    (o : Movie.SymmetryOrbit (r10LeftRightDownData (P := P) (k := k)) d) : d.Holds :=
  o.holds (.of_eq R10.LeftEvents.downward)

/-- Cross-leaf orbit closure (`MM11MM12Symmetry` + `R10LeftEvents`/`R10RightEvents`):
every member of the symmetry orbit of the upward left/right collar event comparison
holds with scalar `+1`. -/
theorem r10LeftRightUp_orbit {d : Movie.ComparisonData (P := P) (k := k)}
    (o : Movie.SymmetryOrbit (r10LeftRightUpData (P := P) (k := k)) d) : d.Holds :=
  o.holds (.of_eq R10.LeftEvents.upward)

/-- Dualizing the downward and upward R10 comparisons and left/right event comparisons
yields strict chain-map equalities in `FoamCat.dualCx`. -/
theorem r10_dualChain_equalities {C : Type} (X : FoamCat P k C) {a b : X.E} (hab : a ≠ b) :
    FoamCat.dualChain (R10.downComparisonChain X hab false) =
        FoamCat.dualChain (R10.downComparisonChain X hab true) ∧
      FoamCat.dualChain (R10.upComparisonChain X hab false) =
        FoamCat.dualChain (R10.upComparisonChain X hab true) ∧
      FoamCat.dualChain (r10LeftRightDownData (P := P) (k := k)).left =
        FoamCat.dualChain (r10LeftRightDownData (P := P) (k := k)).right ∧
      FoamCat.dualChain (r10LeftRightUpData (P := P) (k := k)).left =
        FoamCat.dualChain (r10LeftRightUpData (P := P) (k := k)).right :=
  ⟨congrArg FoamCat.dualChain (R10.downComparisonChain_eq X hab),
    congrArg FoamCat.dualChain (R10.upComparisonChain_eq X hab),
    congrArg FoamCat.dualChain R10.LeftEvents.downward,
    congrArg FoamCat.dualChain R10.LeftEvents.upward⟩

/-- Unified selector indexing all seven boundary-independent canonical comparisons
across `MM11MM12Symmetry`, `R10Comparison`, `R10RightEvents`, and `R10LeftEvents`. -/
inductive CanonicalClosedOrTwoArcComparison
  /-- Downward undotted positive MM12. -/
  | mm12Down
  /-- Upward undotted negative MM12. -/
  | mm12Up
  /-- Sign-corrected decorated negative MM12. -/
  | mm12DecoratedCorrected
  /-- Downward `R10Comparison` on `twoArcs`. -/
  | r10DownComparison
  /-- Upward `R10Comparison` on `twoArcs`. -/
  | r10UpComparison
  /-- Downward left vs. right completed-collar event factorization on `twoArcs`. -/
  | r10LeftRightDown
  /-- Upward left vs. right completed-collar event factorization on `twoArcs`. -/
  | r10LeftRightUp
  deriving DecidableEq

/-- Evaluate a `CanonicalClosedOrTwoArcComparison` tag to its `Movie.ComparisonData`. -/
def CanonicalClosedOrTwoArcComparison.data :
    CanonicalClosedOrTwoArcComparison → Movie.ComparisonData (P := P) (k := k)
  | .mm12Down => MM11MM12Symmetry.mm12
  | .mm12Up => MM11MM12Symmetry.mm12Reverse
  | .mm12DecoratedCorrected => MM11MM12Symmetry.mm12Decorated
  | .r10DownComparison => r10DownComparisonData FoamCat.twoArcs Bool.false_ne_true
  | .r10UpComparison => r10UpComparisonData FoamCat.twoArcs Bool.false_ne_true
  | .r10LeftRightDown => r10LeftRightDownData
  | .r10LeftRightUp => r10LeftRightUpData

/-- Unified orbit-closure theorem: every one of the seven canonical MM12/R10 comparisons
retains scalar `+1` throughout its entire algebraic symmetry orbit. -/
theorem CanonicalClosedOrTwoArcComparison.orbit_holds
    (tag : CanonicalClosedOrTwoArcComparison)
    {d : Movie.ComparisonData (P := P) (k := k)}
    (o : Movie.SymmetryOrbit (tag.data (P := P) (k := k)) d) : d.Holds := by
  cases tag with
  | mm12Down => exact MM11MM12Symmetry.mm12_orbit o
  | mm12Up => exact MM11MM12Symmetry.mm12Reverse_orbit o
  | mm12DecoratedCorrected => exact MM11MM12Symmetry.mm12Decorated_orbit o
  | r10DownComparison => exact r10DownComparison_orbit _ _ o
  | r10UpComparison => exact r10UpComparison_orbit _ _ o
  | r10LeftRightDown => exact r10LeftRightDown_orbit o
  | r10LeftRightUp => exact r10LeftRightUp_orbit o

/-- Packaged pillar structure for algebraic symmetry orbit closure across MM11, MM12,
MM12Decorated, R10Comparison, R10RightEvents, and R10LeftEvents. -/
structure SymmetryOrbitPackage : Prop where
  /-- All seven canonical MM12/R10 comparisons hold throughout their symmetry orbits. -/
  canonicalOrbit : ∀ (tag : CanonicalClosedOrTwoArcComparison)
      {d : Movie.ComparisonData (P := P) (k := k)},
      Movie.SymmetryOrbit (tag.data (P := P) (k := k)) d → d.Holds
  /-- Downward and upward MM11 comparisons hold throughout their symmetry orbits for all webs. -/
  mm11Orbit : ∀ {C : Type} (X : FoamCat P k C) (a : X.E)
      {d : Movie.ComparisonData (P := P) (k := k)},
      (Movie.SymmetryOrbit (MM11MM12Symmetry.mm11 X a) d → d.Holds) ∧
      (Movie.SymmetryOrbit (MM11MM12Symmetry.mm11Reverse X a) d → d.Holds)
  /-- Downward and upward R10 comparisons hold throughout their symmetry orbits for all webs. -/
  r10GeneralOrbit : ∀ {C : Type} (X : FoamCat P k C) {a b : X.E} (hab : a ≠ b)
      {d : Movie.ComparisonData (P := P) (k := k)},
      (Movie.SymmetryOrbit (r10DownComparisonData X hab) d → d.Holds) ∧
      (Movie.SymmetryOrbit (r10UpComparisonData X hab) d → d.Holds)
  /-- Raw decorated minus sign survives algebraic duality. -/
  decoratedDualRaw :
    FoamCat.dualChain ((MM12Decorated.right (P := P) (k := k)).map MM12Decorated.Event.map) =
      Cx.smulMap (-1 : k)
        (FoamCat.dualChain (MM12Decorated.left.map MM12Decorated.Event.map))
  /-- Corrected decorated comparison survives algebraic duality. -/
  decoratedDualCorrected :
    FoamCat.dualChain ((MM12Decorated.left (P := P) (k := k)).map MM12Decorated.Event.map) =
      Cx.smulMap (-1 : k)
        (FoamCat.dualChain (MM12Decorated.right.map MM12Decorated.Event.map))

/-- Canonical witness of `SymmetryOrbitPackage`. -/
theorem SymmetryOrbitPackage.canonical :
    SymmetryOrbitPackage (P := P) (k := k) where
  canonicalOrbit := fun tag _ o => tag.orbit_holds o
  mm11Orbit := fun X a _ =>
    ⟨MM11MM12Symmetry.mm11_orbit X a, MM11MM12Symmetry.mm11Reverse_orbit X a⟩
  r10GeneralOrbit := fun X _ _ hab _ =>
    ⟨r10DownComparison_orbit X hab, r10UpComparison_orbit X hab⟩
  decoratedDualRaw := MM11MM12Symmetry.decorated_dual_raw
  decoratedDualCorrected := mm12Decorated_dual_corrected

end SymmetrySection

/-! ### Section 4: R10 Curl–Saddle Algebra, Reversed-Circle Comparison & Local Hom Detection -/

section R10Section

variable {R : Type} [CommRing R] {P : Pigments R} {k : Type} [CommRing k]
  [Algebra k R] [Invertible (2 : R)] {C : Type}

/-- Inserting a negative curl on an arc and immediately saddling into the same arc
vanishes identically. -/
theorem r10_down_self (X : FoamCat P k C) (a : X.E) :
    R10.down X a a = 0 := by
  rw [R10.down_eq, sub_self]

/-- One-cocycle (coboundary) law for `R10.down`: curling on `a` into `b` plus curling
on `b` into `c` equals curling on `a` into `c`. -/
theorem r10_down_cocycle (X : FoamCat P k C) (a b c : X.E) :
    R10.down X a b + R10.down X b c = R10.down X a c := by
  simp only [R10.down_eq, sub_add_sub_cancel']

/-- On any state assigning equal pigments to `a` and `b`, the diagonal entry of
`R10.down X a b` vanishes. -/
theorem r10_down_equal_zero (X : FoamCat P k C) (a b : X.E) (σ : X.E → Bool)
    (heq : σ a = σ b) : (R10.down X a b).val σ σ = 0 := by
  by_cases hA : X.web.Adm σ
  · rw [R10.down_entry X a b σ hA]
    simp [Pigments.dot, heq]
  · simp [R10.down_eq, R10.dot, sub_eq_add_neg, Web.dotMat, hA, Web.chi]

/-- `R10.down X a b` is strictly diagonal: all off-diagonal entries vanish. -/
theorem r10_down_offDiag_zero (X : FoamCat P k C) (a b : X.E)
    {σ τ : X.E → Bool} (hne : σ ≠ τ) : (R10.down X a b).val σ τ = 0 := by
  simp [R10.down_eq, R10.dot, sub_eq_add_neg, Web.dotMat, hne]

/-- Capping the shaded negative R1 insertion `R10.insert X a` with `X.circleCap`
recovers `+𝟙 (X.shiftBy (-1))` for every foam object `X` and arc `a`. -/
theorem r10_insert_cap (X : FoamCat P k C) (a : X.E) :
    R10.insert X a ≫ X.circleCap = 𝟙 (X.shiftBy (-1)) := by
  rw [R10.insert, Preadditive.sub_comp, Category.assoc, FoamCat.circleDotCup_cap,
    FoamCat.circleCup_cap, Limits.comp_zero, sub_zero]

/-- Capping `R10.insert X a` with the dotted cap `X.circleDotCap` extracts the
negative arc dot `-R10.dot X a`. -/
theorem r10_insert_dotCap (X : FoamCat P k C) (a : X.E) :
    R10.insert X a ≫ X.circleDotCap = -R10.dot X a := by
  rw [R10.insert, Preadditive.sub_comp, Category.assoc, FoamCat.circleDotCup_dotCap,
    FoamCat.circleCup_dotCap, Category.comp_id, zero_sub]

/-- Because `R10.down X a b` is a diagonal matrix, its algebraic adjoint `R10.adjoint`
has the exact same underlying matrix. -/
theorem r10_adjoint_val (X : FoamCat P k C) (a b : X.E) :
    (R10.adjoint X a b).val = (R10.down X a b).val := by
  ext σ τ
  by_cases h : σ = τ
  · subst h
    exact R10.adjoint_entry X a b σ
  · change (R10.down X a b).val τ σ = (R10.down X a b).val σ τ
    rw [r10_down_offDiag_zero X a b (Ne.symm h), r10_down_offDiag_zero X a b h]

/-- Exchanging arc placements negates the algebraic adjoint `R10.adjoint`. -/
theorem r10_adjoint_exchange (X : FoamCat P k C) (a b : X.E) :
    R10.adjoint X b a = -R10.adjoint X a b := by
  apply FoamCat.hom_ext
  rw [r10_adjoint_val, FoamCat.neg_val, r10_adjoint_val, R10.down_exchange, FoamCat.neg_val]

/-- The algebraic adjoint vanishes when both placements coincide. -/
theorem r10_adjoint_self (X : FoamCat P k C) (a : X.E) :
    R10.adjoint X a a = 0 := by
  apply FoamCat.hom_ext
  rw [r10_adjoint_val, r10_down_self]
  rfl

/-- Exact chain-level relation between `R10.downComparisonChain` and `R10.downChain`:
both oriented placements of `downComparisonChain` equal `-1 • downChain`. -/
theorem r10_downComparisonChain_eq_neg_downChain (X : FoamCat P k C)
    {a b : X.E} (hab : a ≠ b) (right : Bool) :
    R10.downComparisonChain X hab right =
      Cx.smulMap (-1 : k) (R10.downChain X hab) := by
  apply Cx.hom_ext
  refine Mat_.hom_ext _ _ fun (_ : Unit) (j : Bool) => ?_
  cases j
  · change R10.downComparison X a b right = (-1 : k) • R10.down X a b
    rw [R10.downComparison_eq, R10.down_exchange, neg_one_smul]
  · change (0 : X.shiftBy (-1) ⟶ (X.shiftBy 1).surgery a b) = (-1 : k) • 0
    rw [smul_zero]

/-- `R10.reversedCircleIso X` is its own inverse isomorphism. -/
theorem r10_reversedCircleIso_symm (X : FoamCat P k C) :
    (R10.reversedCircleIso X).symm = R10.reversedCircleIso X := rfl

/-- In the left placement (`right = false`), `circleComparisonIso` is `reversedCircleIso`;
in the right placement (`right = true`), it is `Iso.refl`. -/
theorem r10_circleComparisonIso_cases (X : FoamCat P k C) :
    R10.circleComparisonIso X false = R10.reversedCircleIso X ∧
      R10.circleComparisonIso X true = Iso.refl X.circleObject := by
  simp only [R10.circleComparisonIso, (R10.chart_conventions false).2,
    (R10.chart_conventions true).2, Bool.false_eq_true, ite_false, ite_true, and_self]

/-- For both placements, `circleComparisonIso` is an involutive automorphism of
`X.circleObject`. -/
theorem r10_circleComparisonIso_sq (X : FoamCat P k C) (right : Bool) :
    (R10.circleComparisonIso X right).hom ≫ (R10.circleComparisonIso X right).hom =
      𝟙 X.circleObject := by
  cases right
  · rw [(r10_circleComparisonIso_cases X).1]
    exact R10.reversedCircle_sq X
  · rw [(r10_circleComparisonIso_cases X).2]
    exact Category.id_comp _

/-- Postcomposing `R10.insert X a` with `R10.reversedCircle X` flips the sign of the
dotted cup while keeping the core-dot cup, yielding `-(circleDotCup + dot ≫ circleCup)`. -/
theorem r10_insert_reversedCircle (X : FoamCat P k C) (a : X.E) :
    R10.insert X a ≫ R10.reversedCircle X =
      -(X.circleDotCup + R10.dot X a ≫ X.circleCup) := by
  rw [R10.insert, Preadditive.sub_comp, Category.assoc,
    R10.circleDotCup_reversedCircle, R10.circleCup_reversedCircle]
  abel

/-- Toggling `right` negates `R10.insertionComparison X a right`. -/
theorem r10_insertionComparison_not (X : FoamCat P k C) (a : X.E) (right : Bool) :
    R10.insertionComparison X a (!right) = -R10.insertionComparison X a right := by
  cases right <;> simp [R10.insertionComparison_left, R10.insertionComparison_right]

/-- Capping `R10.insertionComparison X a right` with `X.circleCap` yields `+𝟙` on the
right placement and `-𝟙` on the left placement. -/
theorem r10_insertionComparison_cap (X : FoamCat P k C) (a : X.E) (right : Bool) :
    R10.insertionComparison X a right ≫ X.circleCap =
      if right then 𝟙 (X.shiftBy (-1)) else -𝟙 (X.shiftBy (-1)) := by
  cases right
  · simp only [Bool.false_eq_true, ite_false, R10.insertionComparison_left,
      Preadditive.neg_comp, r10_insert_cap]
  · simp only [ite_true, R10.insertionComparison_right, r10_insert_cap]

/-- Within each placement, the strand and circle normal charts carry opposite dot
conventions; toggling the placement flips both conventions simultaneously. -/
theorem r10_chart_convention_relations (right : Bool) :
    (R10.strandChart right).convention = (R10.circleChart right).convention.flip ∧
      (R10.strandChart (!right)).convention = (R10.strandChart right).convention.flip ∧
      (R10.circleChart (!right)).convention = (R10.circleChart right).convention.flip := by
  cases right <;>
    simp only [(R10.chart_conventions false).1, (R10.chart_conventions false).2,
      (R10.chart_conventions true).1, (R10.chart_conventions true).2,
      Bool.not_false, Bool.not_true, Bool.false_eq_true, ite_false, ite_true,
      DotConvention.flip, and_self]

/-- Horizontal reflection `(x, y) ↦ (-x, y)` in the diagram plane. -/
def horizontalReflection : PlaneChange := ⟨-1, 0, 0, 1⟩

/-- Horizontal reflection has determinant `-1 < 0` and swaps `strandChart false` with
`strandChart true`, toggling its dot convention. -/
theorem r10_horizontalReflection_strandChart (right : Bool) :
    horizontalReflection.det = -1 ∧
      ((R10.strandChart right).map horizontalReflection (by
          norm_num [horizontalReflection, PlaneChange.det])).convention =
        (R10.strandChart (!right)).convention := by
  have hdet : horizontalReflection.det = -1 := by
    norm_num [horizontalReflection, PlaneChange.det]
  refine ⟨hdet, ?_⟩
  rw [PlanarNormalChart.convention_map_neg _ _ (by linarith [hdet]),
    (r10_chart_convention_relations right).2.1]

/-- Reversing the blue tangent of `circleChart right` reverses its dot convention and
matches `circleChart (!right)`. -/
theorem r10_circleChart_reverse_convention (right : Bool) :
    (R10.circleChart right).reverse.convention = (R10.circleChart (!right)).convention := by
  rw [PlanarNormalChart.convention_reverse, (r10_chart_convention_relations right).2.2]

/-- Over any nontrivial ring, transporting only the cap in `R10.up_capOnly` gives a
strictly different morphism from `R10.up X b` (because `-𝟙 ≠ 𝟙`). -/
theorem r10_up_capOnly_ne_up [Nontrivial R] (X : FoamCat P k C) (b : X.E) :
    (X.subdivisionIso b).hom ≫ R10.unjoin X b ≫
        (R10.reversedCircle (X.shiftBy 1) ≫ R10.cap X) ≠
      R10.up X b := by
  rw [R10.up_capOnly, R10.up_eq]
  intro heq
  have h0 := congrArg (fun f : X ⟶ X => f.val (fun _ => false) (fun _ => false)) heq
  have hadm : X.web.Adm (fun _ => false) := fun _ _ => rfl
  simp only [FoamCat.neg_val, Matrix.neg_apply, FoamCat.id_val, Web.proj_apply_self,
    Web.chi_pos hadm] at h0
  exact Invertible.ne_zero (2 : R) (by linear_combination -h0)

/-- Upward `R10.upComparisonChain` equality holds in every presented `DiagramContext`. -/
theorem r10_upComparisonChain_inContext {D : Type} (H : DiagramContext P k C D)
    (X : FoamCat P k C) {a b : X.E} (hab : a ≠ b) :
    H.map (X := .negative X a b hab) (Y := .flat X)
        (by simpa only [Diagram.complex] using R10.upComparisonChain X hab false) =
      H.map (X := .negative X a b hab) (Y := .flat X)
        (by simpa only [Diagram.complex] using R10.upComparisonChain X hab true) :=
  congrArg (fun f => H.map (X := .negative X a b hab) (Y := .flat X)
    (by simpa only [Diagram.complex] using f)) (R10.upComparisonChain_eq X hab)

/-- Exact round-trip composition of `R10.downComparisonChain` and `R10.upComparisonChain`:
composing downward and upward MM13 comparison maps across the negative crossing yields
the single-term chain map `Cx.singleMap (R10.down X b a) 0`. -/
theorem r10_downComparison_comp_upComparison (X : FoamCat P k C)
    {a b : X.E} (hab : a ≠ b) (r₁ r₂ : Bool) :
    R10.downComparisonChain X hab r₁ ≫ R10.upComparisonChain (X.shiftBy 1) hab r₂ =
      Cx.singleMap (R10.down X b a) 0 := by
  apply Cx.hom_ext
  refine Mat_.hom_ext _ _ fun ⟨⟩ ⟨⟩ => ?_
  change (∑ l : Bool, (R10.downComparisonChain X hab r₁).f () l ≫
      (R10.upComparisonChain (X.shiftBy 1) hab r₂).f l ()) = R10.down X b a
  rw [Fintype.sum_bool]
  dsimp only [R10.downComparisonChain, R10.firstInclusion, R10.upComparisonChain,
    MM12.firstProjection]
  rw [R10.downComparison_eq, R10.upComparison_eq, Limits.zero_comp, zero_add]
  exact Category.comp_id (R10.down X b a)

/-- Cross-leaf rigidity (`R10` + `R10Detection`): at the downward MM13 two-arc endpoints,
chain homotopy coincides with strict chain-map equality (`Cx.Homotopic φ ψ ↔ φ = ψ`). -/
theorem r10_downChain_homotopic_iff_eq
    (φ ψ : Cx.single ((FoamCat.twoArcs (P := P) (k := k)).shiftBy (-1)) 0 ⟶
      (FoamCat.twoArcs.shiftBy 1).negCrossing Bool.false_ne_true) :
    Cx.Homotopic φ ψ ↔ φ = ψ := by
  constructor
  · intro h
    exact R10.downCoefficient_injective
      (R10.crossing_entry_homotopic FoamCat.twoArcs Bool.false_ne_true h id id)
  · exact Cx.Homotopic.of_eq

/-- Any downward MM13 chain map on `twoArcs` whose T1-normalized `(id, id)` entry equals
`algebraMap k R c` is strictly equal to `Cx.smulMap c (downComparisonChain false)`. -/
theorem r10_downChain_eq_smul_of_entry
    (φ : Cx.single ((FoamCat.twoArcs (P := P) (k := k)).shiftBy (-1)) 0 ⟶
      (FoamCat.twoArcs.shiftBy 1).negCrossing Bool.false_ne_true)
    (c : k)
    (h : (((P.r false)⁻¹ : Rˣ) : R) ^ 2 * (φ.f () false).val id id = algebraMap k R c) :
    φ = Cx.smulMap c (R10.downComparisonChain FoamCat.twoArcs Bool.false_ne_true false) := by
  apply R10.downCoefficient_injective
  apply (((P.r false)⁻¹).isUnit.pow 2).mul_right_inj.mp
  have hrhs : (((P.r false)⁻¹ : Rˣ) : R) ^ 2 *
      ((R10.downComparisonChain (FoamCat.twoArcs (P := P) (k := k))
        Bool.false_ne_true false).f () false).val id id = 1 :=
    R10.downComparisonChain_coefficient (P := P) (k := k) false id Bool.false_ne_true
  dsimp only
  simp only [Cx.smulMap, FoamCat.smul_val, Matrix.smul_apply, Algebra.smul_def]
  calc
    (((P.r false)⁻¹ : Rˣ) : R) ^ 2 * (φ.f () false).val id id = algebraMap k R c := h
    _ = algebraMap k R c * 1 := (mul_one _).symm
    _ = algebraMap k R c *
        ((((P.r false)⁻¹ : Rˣ) : R) ^ 2 *
          ((R10.downComparisonChain (FoamCat.twoArcs (P := P) (k := k))
            Bool.false_ne_true false).f () false).val id id) := by rw [hrhs]
    _ = (((P.r false)⁻¹ : Rˣ) : R) ^ 2 *
        (algebraMap k R c *
          ((R10.downComparisonChain (FoamCat.twoArcs (P := P) (k := k))
            Bool.false_ne_true false).f () false).val id id) := by ring

/-- The downward `R10.downComparisonChain` is not nullhomotopic over any nontrivial ring. -/
theorem r10_downComparisonChain_not_nullhomotopic [Nontrivial R] (right : Bool) :
    ¬ Cx.Homotopic
      (R10.downComparisonChain (FoamCat.twoArcs (P := P) (k := k)) Bool.false_ne_true right)
      (Cx.smulMap (0 : k)
        (R10.downComparisonChain FoamCat.twoArcs Bool.false_ne_true right)) := by
  intro h
  have heq := R10.crossing_entry_homotopic FoamCat.twoArcs Bool.false_ne_true h id id
  have h1 : (((P.r false)⁻¹ : Rˣ) : R) ^ 2 *
      ((R10.downComparisonChain (FoamCat.twoArcs (P := P) (k := k))
        Bool.false_ne_true right).f () false).val id id = 1 :=
    R10.downComparisonChain_coefficient (P := P) (k := k) right id Bool.false_ne_true
  have h0 : ((Cx.smulMap (0 : k)
      (R10.downComparisonChain (FoamCat.twoArcs (P := P) (k := k))
        Bool.false_ne_true right)).f () false).val id id = 0 := by
    simp only [Cx.smulMap, FoamCat.smul_val, Matrix.smul_apply, Algebra.smul_def,
      map_zero, zero_mul]
  rw [heq, h0, mul_zero] at h1
  exact zero_ne_one h1

/-- Over faithful scalars, `c = 1` is the unique scalar relating `downComparisonChain false`
and `downComparisonChain true` up to homotopy. -/
theorem r10_downComparisonChain_existsUnique_scalar [FaithfulSMul k R] :
    ∃! c : k, Cx.Homotopic
      (R10.downComparisonChain (FoamCat.twoArcs (P := P) (k := k)) Bool.false_ne_true false)
      (Cx.smulMap c
        (R10.downComparisonChain FoamCat.twoArcs Bool.false_ne_true true)) := by
  refine ⟨1, .of_eq ((R10.downComparisonChain_eq _ _).trans (cx_smulMap_one _).symm),
    fun c hc => ?_⟩
  have heq := R10.crossing_entry_homotopic FoamCat.twoArcs Bool.false_ne_true hc id id
  have hmul := congrArg (fun x : R => (((P.r false)⁻¹ : Rˣ) : R) ^ 2 * x) heq
  have hl : (((P.r false)⁻¹ : Rˣ) : R) ^ 2 *
      ((R10.downComparisonChain (FoamCat.twoArcs (P := P) (k := k))
        Bool.false_ne_true false).f () false).val id id = 1 :=
    R10.downComparisonChain_coefficient (P := P) (k := k) false id Bool.false_ne_true
  have hr : (((P.r false)⁻¹ : Rˣ) : R) ^ 2 *
      ((R10.downComparisonChain (FoamCat.twoArcs (P := P) (k := k))
        Bool.false_ne_true true).f () false).val id id = 1 :=
    R10.downComparisonChain_coefficient (P := P) (k := k) true id Bool.false_ne_true
  simp only [Cx.smulMap, FoamCat.smul_val, Matrix.smul_apply, Algebra.smul_def] at hmul
  have h1 : (1 : R) = algebraMap k R c := by
    calc
      (1 : R) = (((P.r false)⁻¹ : Rˣ) : R) ^ 2 *
          ((R10.downComparisonChain (FoamCat.twoArcs (P := P) (k := k))
            Bool.false_ne_true false).f () false).val id id := hl.symm
      _ = (((P.r false)⁻¹ : Rˣ) : R) ^ 2 *
          (algebraMap k R c *
            ((R10.downComparisonChain (FoamCat.twoArcs (P := P) (k := k))
              Bool.false_ne_true true).f () false).val id id) := hmul
      _ = algebraMap k R c *
          ((((P.r false)⁻¹ : Rˣ) : R) ^ 2 *
            ((R10.downComparisonChain (FoamCat.twoArcs (P := P) (k := k))
              Bool.false_ne_true true).f () false).val id id) := by ring
      _ = algebraMap k R c * 1 := by rw [hr]
      _ = algebraMap k R c := mul_one _
  exact FaithfulSMul.algebraMap_injective k R (h1.symm.trans (map_one _).symm)

/-- The `id`-row of `twoArcs.saddle Bool.false_ne_true` vanishes identically because
`id false ≠ id true`. -/
theorem r10_twoArcs_saddle_id_row_zero (τ : Bool → Bool) :
    ((FoamCat.twoArcs (P := P) (k := k)).saddle Bool.false_ne_true).val id τ = 0 := by
  change (FoamCat.twoArcs (P := P) (k := k)).web.saddleMat P false true id τ = 0
  simp [Web.saddleMat, Matrix.diagonal_apply, Web.chi]

/-- Upward MM13 homotopy invariance: any two homotopic chain maps
`twoArcs.negCrossing Bool.false_ne_true ⟶ Cx.single twoArcs 0` agree at `(id, id)`. -/
theorem r10_upChain_homotopic_entry_id
    {φ ψ : (FoamCat.twoArcs (P := P) (k := k)).negCrossing Bool.false_ne_true ⟶
      Cx.single FoamCat.twoArcs 0}
    (h : Cx.Homotopic φ ψ) :
    (φ.f false ()).val id id = (ψ.f false ()).val id id := by
  have he := congrFun (congrFun h.some.eq false) ()
  let X := FoamCat.twoArcs (P := P) (k := k)
  let h₁ : X.surgery false true ⟶ X := h.some.h true ()
  let h₀ : X ⟶ X := h.some.h false ()
  let φ₀ : X ⟶ X := φ.f false ()
  let ψ₀ : X ⟶ X := ψ.f false ()
  simp only [Mat_.add_apply, Mat_.comp_apply] at he
  change φ₀ =
    ((∑ j : Bool,
      (show X ⟶ (X.negCrossing Bool.false_ne_true).X.X j from
        (X.negCrossing Bool.false_ne_true).d false j) ≫
      (show (X.negCrossing Bool.false_ne_true).X.X j ⟶ X from h.some.h j ())) +
      (∑ _ : Unit, h₀ ≫ (0 : X ⟶ X))) + ψ₀ at he
  rw [Fintype.sum_bool, Fintype.sum_unique] at he
  change φ₀ =
    ((X.saddle Bool.false_ne_true ≫ h₁ + (0 : X ⟶ X) ≫ h₀) +
      h₀ ≫ (0 : X ⟶ X)) + ψ₀ at he
  simp only [Limits.zero_comp, Limits.comp_zero, add_zero] at he
  have hc := congrArg (fun f : X ⟶ X => f.val id id) he
  dsimp only [X] at hc
  simp only [FoamCat.add_val, Matrix.add_apply, FoamCat.comp_val, Matrix.mul_apply,
    r10_twoArcs_saddle_id_row_zero, zero_mul, Finset.sum_const_zero, zero_add] at hc
  exact hc

/-- Upward MM13 coefficient injectivity: the single `(id, id)` entry determines any
chain map `twoArcs.negCrossing Bool.false_ne_true ⟶ Cx.single twoArcs 0` completely. -/
theorem r10_upCoefficient_injective :
    Function.Injective
      (fun (φ : (FoamCat.twoArcs (P := P) (k := k)).negCrossing Bool.false_ne_true ⟶
        Cx.single FoamCat.twoArcs 0) => (φ.f false ()).val id id) := by
  intro φ ψ h
  have h1 : φ.f false () = ψ.f false () := by
    obtain ⟨c₁, hc₁⟩ := FoamCat.matching_scalar (⟨1⟩ : Arc P k Bool) 0 (φ.f false ())
    obtain ⟨c₂, hc₂⟩ := FoamCat.matching_scalar (⟨1⟩ : Arc P k Bool) 0 (ψ.f false ())
    change φ.f false () = c₁ • 𝟙 (FoamCat.twoArcs (P := P) (k := k)) at hc₁
    change ψ.f false () = c₂ • 𝟙 (FoamCat.twoArcs (P := P) (k := k)) at hc₂
    have hv₁ := congrArg (fun f : FoamCat.twoArcs (P := P) (k := k) ⟶ FoamCat.twoArcs =>
      f.val id id) hc₁
    have hv₂ := congrArg (fun f : FoamCat.twoArcs (P := P) (k := k) ⟶ FoamCat.twoArcs =>
      f.val id id) hc₂
    have hadm := R10.twoArcs_adm (P := P) (k := k) id
    simp only [FoamCat.smul_val, Matrix.smul_apply, Algebra.smul_def, FoamCat.id_val,
      Web.proj_apply_self, Web.chi_pos hadm, mul_one] at hv₁ hv₂
    have hcoeff : algebraMap k R c₁ = algebraMap k R c₂ :=
      hv₁.symm.trans (h.trans hv₂)
    rw [hc₁, hc₂]
    apply FoamCat.hom_ext
    ext σ τ
    simp only [FoamCat.smul_val, Matrix.smul_apply, Algebra.smul_def, hcoeff]
  have offDeg (m : (FoamCat.twoArcs (P := P) (k := k)).negCrossing Bool.false_ne_true ⟶
      Cx.single FoamCat.twoArcs 0) : m.f true () = 0 :=
    Classical.byContradiction fun hn =>
      (by decide : (0 : ℤ) ≠ 1 + 0) (m.deg true () hn)
  exact Cx.hom_ext (Mat_.hom_ext _ _ fun i ⟨⟩ => by
    cases i
    · exact h1
    · rw [offDeg φ, offDeg ψ])

/-- Upward MM13 homotopy-equals-equality rigidity (`Cx.Homotopic φ ψ ↔ φ = ψ`). -/
theorem r10_upChain_homotopic_iff_eq
    (φ ψ : (FoamCat.twoArcs (P := P) (k := k)).negCrossing Bool.false_ne_true ⟶
      Cx.single FoamCat.twoArcs 0) :
    Cx.Homotopic φ ψ ↔ φ = ψ :=
  ⟨fun h => r10_upCoefficient_injective (r10_upChain_homotopic_entry_id h),
    Cx.Homotopic.of_eq⟩

/-- The upward `R10.upComparisonChain` is not nullhomotopic over any nontrivial ring. -/
theorem r10_upComparisonChain_not_nullhomotopic [Nontrivial R] (right : Bool) :
    ¬ Cx.Homotopic
      (R10.upComparisonChain (FoamCat.twoArcs (P := P) (k := k)) Bool.false_ne_true right)
      (Cx.smulMap (0 : k)
        (R10.upComparisonChain FoamCat.twoArcs Bool.false_ne_true right)) := by
  intro h
  have heq := r10_upChain_homotopic_entry_id h
  rw [R10.upComparisonChain_coefficient] at heq
  simp only [Cx.smulMap, FoamCat.smul_val, Matrix.smul_apply, Algebra.smul_def,
    map_zero, zero_mul] at heq
  exact one_ne_zero heq

/-- Over faithful scalars, `c = 1` is the unique scalar relating `upComparisonChain false`
and `upComparisonChain true` up to homotopy. -/
theorem r10_upComparisonChain_existsUnique_scalar [FaithfulSMul k R] :
    ∃! c : k, Cx.Homotopic
      (R10.upComparisonChain (FoamCat.twoArcs (P := P) (k := k)) Bool.false_ne_true false)
      (Cx.smulMap c
        (R10.upComparisonChain FoamCat.twoArcs Bool.false_ne_true true)) := by
  refine ⟨1, .of_eq ((R10.upComparisonChain_eq _ _).trans (cx_smulMap_one _).symm),
    fun c hc => ?_⟩
  have heq := r10_upChain_homotopic_entry_id hc
  simp only [R10.upComparisonChain_coefficient, Cx.smulMap, FoamCat.smul_val,
    Matrix.smul_apply, Algebra.smul_def, mul_one] at heq
  exact FaithfulSMul.algebraMap_injective k R (heq.symm.trans (map_one _).symm)

/-- Packaged pillar structure for `R10`, `R10Comparison`, and `R10Detection`. -/
structure R10ComparisonDetectionPackage : Prop where
  /-- One-cocycle law of curl–saddle composites for all webs and triples of arcs. -/
  cocycle : ∀ {C : Type} (X : FoamCat P k C) (a b c : X.E),
    R10.down X a b + R10.down X b c = R10.down X a c
  /-- Antisymmetry of curl–saddle composites under exchanging placements. -/
  exchange : ∀ {C : Type} (X : FoamCat P k C) (a b : X.E),
    R10.down X b a = -R10.down X a b
  /-- Shaded negative R1 insertion contracts with `circleCap` to `+𝟙`. -/
  insertCap : ∀ {C : Type} (X : FoamCat P k C) (a : X.E),
    R10.insert X a ≫ X.circleCap = 𝟙 (X.shiftBy (-1))
  /-- Reversed-circle comparison is involutive for all webs. -/
  reversedCircleSq : ∀ {C : Type} (X : FoamCat P k C),
    R10.reversedCircle X ≫ R10.reversedCircle X = 𝟙 X.circleObject
  /-- Downward oriented comparison equality on full two-term negative crossings. -/
  downCompEq : ∀ {C : Type} (X : FoamCat P k C) {a b : X.E} (hab : a ≠ b),
    R10.downComparisonChain X hab false = R10.downComparisonChain X hab true
  /-- Upward oriented comparison equality on full two-term negative crossings. -/
  upCompEq : ∀ {C : Type} (X : FoamCat P k C) {a b : X.E} (hab : a ≠ b),
    R10.upComparisonChain X hab false = R10.upComparisonChain X hab true
  /-- Exact downward–upward round-trip composition across the negative crossing. -/
  downUpRoundTrip : ∀ {C : Type} (X : FoamCat P k C) {a b : X.E} (hab : a ≠ b) (r₁ r₂ : Bool),
    R10.downComparisonChain X hab r₁ ≫ R10.upComparisonChain (X.shiftBy 1) hab r₂ =
      Cx.singleMap (R10.down X b a) 0
  /-- Downward homotopy-equals-equality rigidity on `twoArcs`. -/
  downHomotopicIffEq :
    ∀ φ ψ : Cx.single ((FoamCat.twoArcs (P := P) (k := k)).shiftBy (-1)) 0 ⟶
        (FoamCat.twoArcs.shiftBy 1).negCrossing Bool.false_ne_true,
      Cx.Homotopic φ ψ ↔ φ = ψ
  /-- Upward homotopy-equals-equality rigidity on `twoArcs`. -/
  upHomotopicIffEq :
    ∀ φ ψ : (FoamCat.twoArcs (P := P) (k := k)).negCrossing Bool.false_ne_true ⟶
        Cx.single FoamCat.twoArcs 0,
      Cx.Homotopic φ ψ ↔ φ = ψ

/-- Canonical witness of `R10ComparisonDetectionPackage`. -/
theorem R10ComparisonDetectionPackage.canonical :
    R10ComparisonDetectionPackage (P := P) (k := k) where
  cocycle := fun X a b c => r10_down_cocycle X a b c
  exchange := fun X a b => R10.down_exchange X a b
  insertCap := fun X a => r10_insert_cap X a
  reversedCircleSq := fun X => R10.reversedCircle_sq X
  downCompEq := fun X _ _ hab => R10.downComparisonChain_eq X hab
  upCompEq := fun X _ _ hab => R10.upComparisonChain_eq X hab
  downUpRoundTrip := fun X _ _ hab r₁ r₂ => r10_downComparison_comp_upComparison X hab r₁ r₂
  downHomotopicIffEq := r10_downChain_homotopic_iff_eq
  upHomotopicIffEq := r10_upChain_homotopic_iff_eq

end R10Section

/-! ### Section 5: R1 Bordered Completed-Cup Differentials & Left/Right Doubled Collar Geometry -/

section R1BorderedCollarSection

variable {R : Type} [CommRing R] {P : Pigments R} {k : Type} [CommRing k]
  [Algebra k R] [Invertible (2 : R)]

/-- A surrounding red loop contributes to the BHPW sign count precisely when its
orientation (`anticlockwise`) agrees with its blue-distance parity (`oddDistance`). -/
theorem r1Bordered_contributes_iff (loop : R1Bordered.SurroundingLoop) :
    loop.contributes = true ↔ loop.anticlockwise = loop.oddDistance := by
  simp [R1Bordered.SurroundingLoop.contributes]

/-- Reversing both winding orientation and blue-distance parity preserves the
BHPW contribution bit of a surrounding red loop. -/
theorem r1Bordered_contributes_flip_both (loop : R1Bordered.SurroundingLoop) :
    (R1Bordered.SurroundingLoop.mk (!loop.anticlockwise) (!loop.oddDistance)).contributes =
      loop.contributes := by
  cases loop with
  | mk a d => cases a <;> cases d <;> rfl

/-- The BHPW unzip exponent never exceeds the zip exponent, and differs from it by
at most one. -/
theorem r1Bordered_unzipExponent_le_zipExponent (c : R1Bordered.Completion) :
    c.unzipExponent ≤ c.zipExponent ∧ c.zipExponent ≤ c.unzipExponent + 1 := by
  simp only [R1Bordered.Completion.zipExponent, R1Bordered.Completion.unzipExponent]
  split_ifs <;> omega

/-- Whenever the active edge loop is clockwise (`anticlockwise = false`), the zip
and unzip exponents coincide identically. -/
theorem r1Bordered_zipExponent_eq_unzip_of_clockwise (c : R1Bordered.Completion)
    (h : c.edgeLoop.anticlockwise = false) :
    c.zipExponent = c.unzipExponent := by
  simp [R1Bordered.Completion.zipExponent, R1Bordered.Completion.unzipExponent, h]

/-- Whenever the active edge loop is anticlockwise and at odd blue distance, the zip
exponent exceeds the unzip exponent by exactly one (introducing a relative minus sign). -/
theorem r1Bordered_zipExponent_eq_unzip_add_one (c : R1Bordered.Completion)
    (h : c.edgeLoop = ⟨true, true⟩) :
    c.zipExponent = c.unzipExponent + 1 := by
  simp [R1Bordered.Completion.zipExponent, R1Bordered.Completion.unzipExponent,
    R1Bordered.SurroundingLoop.contributes, h]

/-- The bare blue merge of `R1Bordered` is left-inverted by the undotted cup
`FoamCat.curlCore.circleCup`. -/
theorem r1Bordered_cup_blueMerge :
    (FoamCat.curlCore (P := P) (k := k)).circleCup ≫ R1Bordered.blueMerge =
      𝟙 (FoamCat.curlCore.shiftBy 1) := by
  simp only [R1Bordered.blueMerge, Preadditive.comp_add, ← Category.assoc,
    FoamCat.circleCup_dotCap, FoamCat.circleCup_cap, Limits.zero_comp, add_zero]

/-- The bare blue split of `R1Bordered` is right-inverted by the undotted cap
`FoamCat.curlCore.circleCap`. -/
theorem r1Bordered_blueSplit_cap :
    R1Bordered.blueSplit (P := P) (k := k) ≫ FoamCat.curlCore.circleCap =
      𝟙 (FoamCat.curlCore.shiftBy (-1)) := by
  simp only [R1Bordered.blueSplit, Preadditive.add_comp, Category.assoc,
    FoamCat.circleDotCup_cap, FoamCat.circleCup_cap, Limits.comp_zero, add_zero]

/-- Cross-leaf orthogonality (`R1Bordered` ↔ `Reidemeister.OneCoefficients`):
`FoamCat.RI.negativeInsertion` lies in the kernel of `R1Bordered.blueMerge`. -/
theorem r1Bordered_negInsertion_blueMerge :
    FoamCat.RI.negativeInsertion (P := P) (k := k) ≫ R1Bordered.blueMerge = 0 := by
  rw [FoamCat.RI.negativeInsertion_eq, R1Bordered.blueMerge, Preadditive.sub_comp,
    Preadditive.comp_add, Preadditive.comp_add]
  have h1 : (FoamCat.curlCore (P := P) (k := k)).circleDotCup ≫
      FoamCat.curlCore.circleDotCap = 0 := FoamCat.circleDotCup_dotCap _
  have h2 : (FoamCat.curlCore (P := P) (k := k)).circleDotCup ≫
      (FoamCat.curlCore.circleCap ≫ FoamCat.curlCoreDot) = FoamCat.curlCoreDot := by
    rw [← Category.assoc, FoamCat.circleDotCup_cap, Category.id_comp]
  have h3 : (FoamCat.curlCoreDot (P := P) (k := k) ≫ FoamCat.curlCore.circleCup) ≫
      FoamCat.curlCore.circleDotCap = FoamCat.curlCoreDot := by
    rw [Category.assoc, FoamCat.circleCup_dotCap, Category.comp_id]
  have h4 : (FoamCat.curlCoreDot (P := P) (k := k) ≫ FoamCat.curlCore.circleCup) ≫
      (FoamCat.curlCore.circleCap ≫ FoamCat.curlCoreDot) = 0 := by
    rw [Category.assoc, ← Category.assoc FoamCat.curlCore.circleCup,
      FoamCat.circleCup_cap, Limits.zero_comp, Limits.comp_zero]
  rw [h1, h2, h3, h4, zero_add, add_zero, sub_self]

/-- Cross-leaf orthogonality (`R1Bordered` ↔ `Reidemeister.OneCoefficients`):
`R1Bordered.blueSplit` is annihilated by `FoamCat.RI.positiveRemoval`. -/
theorem r1Bordered_blueSplit_posRemoval :
    R1Bordered.blueSplit (P := P) (k := k) ≫ FoamCat.RI.positiveRemoval = 0 := by
  rw [FoamCat.RI.positiveRemoval_eq, R1Bordered.blueSplit, Preadditive.add_comp,
    Preadditive.comp_sub, Preadditive.comp_sub]
  have h1 : (FoamCat.curlCore (P := P) (k := k)).circleDotCup ≫
      FoamCat.curlCore.circleDotCap = 0 := FoamCat.circleDotCup_dotCap _
  have h2 : (FoamCat.curlCore (P := P) (k := k)).circleDotCup ≫
      (FoamCat.curlCore.circleCap ≫ FoamCat.curlCoreDot) = FoamCat.curlCoreDot := by
    rw [← Category.assoc, FoamCat.circleDotCup_cap, Category.id_comp]
  have h3 : (FoamCat.curlCoreDot (P := P) (k := k) ≫ FoamCat.curlCore.circleCup) ≫
      FoamCat.curlCore.circleDotCap = FoamCat.curlCoreDot := by
    rw [Category.assoc, FoamCat.circleCup_dotCap, Category.comp_id]
  have h4 : (FoamCat.curlCoreDot (P := P) (k := k) ≫ FoamCat.curlCore.circleCup) ≫
      (FoamCat.curlCore.circleCap ≫ FoamCat.curlCoreDot) = 0 := by
    rw [Category.assoc, ← Category.assoc FoamCat.curlCore.circleCup,
      FoamCat.circleCup_cap, Limits.zero_comp, Limits.comp_zero]
  rw [h1, h2, h3, h4, zero_sub, sub_zero, neg_add_cancel]

/-- Transpose duality between `R1Bordered.blueSplit` and `R1Bordered.blueMerge`. -/
theorem r1Bordered_blueSplit_transpose :
    (R1Bordered.blueSplit (P := P) (k := k)).val.transpose =
      (R1Bordered.blueMerge (P := P) (k := k)).val := by
  simp only [R1Bordered.blueSplit, R1Bordered.blueMerge, FoamCat.add_val,
    Matrix.transpose_add, FoamCat.comp_val, Matrix.transpose_mul,
    FoamCat.circleDotCup, FoamCat.circleDotCap, FoamCat.circleCup, FoamCat.circleCap,
    FoamCat.curlCoreDot, FoamCat.homMk_val, Web.dotMat, Matrix.diagonal_transpose]
  rfl

/-- Cross-leaf closure bridge (`R1Bordered` ↔ `MM12Transport`): closing `blueMerge`
via `FoamCat.reindex (noCuts Unit)` yields `MM12Transport.dotCap + circleCap ≫ coreDot`. -/
theorem r1Bordered_reindex_blueMerge :
    (FoamCat.reindex (MovieTool.BentMorse.noCuts Unit)).map
        (R1Bordered.blueMerge (P := P) (k := k)) =
      MM12Transport.dotCap + MovieTool.BentMorse.circle.circleCap ≫ MM12Transport.coreDot := by
  simp only [R1Bordered.blueMerge, Functor.map_add, Functor.map_comp,
    MM12Transport.dotCap, MM12Transport.coreDot, MovieTool.BentMorse.reindex_circleCap,
    MovieTool.BentMorse.circle]

/-- Cross-leaf closure bridge (`R1Bordered` ↔ `MM12Transport`): closing `blueSplit`
via `FoamCat.reindex (noCuts Unit)` yields `MM12Transport.dotCup + coreDot ≫ circleCup`. -/
theorem r1Bordered_reindex_blueSplit :
    (FoamCat.reindex (MovieTool.BentMorse.noCuts Unit)).map
        (R1Bordered.blueSplit (P := P) (k := k)) =
      MM12Transport.dotCup + MM12Transport.coreDot ≫ MovieTool.BentMorse.circle.circleCup := by
  simp only [R1Bordered.blueSplit, Functor.map_add, Functor.map_comp,
    MM12Transport.dotCup, MM12Transport.coreDot, MovieTool.BentMorse.reindex_circleCup,
    MovieTool.BentMorse.circle]

/-- Cross-leaf differential agreement (`R1Bordered` ↔ `R1RightCollar`): the abstract
left-curl completion and the rectilinear right-collar completion yield identical
signed zip and unzip differentials on both `negCurl` and `posCurl`. -/
theorem r1Bordered_leftCurl_eq_rightCollar_differentials (edgeOddDistance : Bool) :
    R1Bordered.mergingZip (P := P) (k := k) (R1Bordered.leftCurlCompletion edgeOddDistance) =
        R1Bordered.mergingZip R1Bordered.RightCollar.completion ∧
      R1Bordered.splittingUnzip (P := P) (k := k) (R1Bordered.leftCurlCompletion edgeOddDistance) =
        R1Bordered.splittingUnzip R1Bordered.RightCollar.completion :=
  ⟨(R1Bordered.leftCurl_differentials edgeOddDistance).1.trans
      R1Bordered.RightCollar.differentials.1.symm,
    (R1Bordered.leftCurl_differentials edgeOddDistance).2.trans
      R1Bordered.RightCollar.differentials.2.symm⟩

/-- Detecting the right-collar differentials by undotted cup and cap contractions
gives `+𝟙` on both `negCurl` and `posCurl`. -/
theorem rightCollar_contraction_signs :
    FoamCat.negativeCurlContractionFoam (P := P) (k := k) ≫
        R1Bordered.mergingZip R1Bordered.RightCollar.completion =
        𝟙 (FoamCat.negCurl.X.X true) ∧
      R1Bordered.splittingUnzip (P := P) (k := k) R1Bordered.RightCollar.completion ≫
        FoamCat.positiveCurlContractionFoam =
        𝟙 (FoamCat.posCurl.X.X false) := by
  refine ⟨?_, ?_⟩
  · rw [R1Bordered.cup_mergingZip, R1Bordered.RightCollar.completion_data.2.1,
      pow_zero, one_smul]
  · rw [R1Bordered.splittingUnzip_cap, R1Bordered.RightCollar.completion_data.2.2,
      pow_zero, one_smul]

/-- Monotonicity of the right-collar inner blue region across the three time slices
`parallel → pocket → zipped`. -/
theorem rightCollar_inner_mono (x y : ℤ) :
    (R1Bordered.RightCollar.inner .parallel x y →
        R1Bordered.RightCollar.inner .pocket x y) ∧
      (R1Bordered.RightCollar.inner .pocket x y →
        R1Bordered.RightCollar.inner .zipped x y) := by
  constructor
  · intro h
    rcases h with h1 | h2 | h3
    · exact Or.inl h1
    · exact Or.inr (Or.inl h2)
    · exact False.elim h3
  · intro h
    rcases h with h1 | h2 | h3
    · exact Or.inl h1
    · exact Or.inr (Or.inl h2)
    · refine Or.inr (Or.inr ?_)
      simp only [R1Bordered.RightCollar.rect] at h3 ⊢
      omega

/-- Every BHPW sign in the right collar (`dotSign`, `morseSign`) is a unit of square `1`. -/
theorem rightCollar_signs_sq (s : R1Bordered.RightCollar.Slice) (x : ℤ) :
    R1Bordered.RightCollar.dotSign x ^ 2 = 1 ∧
      R1Bordered.RightCollar.morseSign s x ^ 2 = 1 := by
  constructor <;> simp only [R1Bordered.RightCollar.dotSign, R1Bordered.RightCollar.morseSign] <;>
    split_ifs <;> norm_num

/-- Exact support characterization of `RightCollar.dotSign`: it equals `-1` precisely
on the half-open interval `0 ≤ x < 4` under the collar red disk. -/
theorem rightCollar_dotSign_eq_neg_one_iff (x : ℤ) :
    R1Bordered.RightCollar.dotSign x = -1 ↔ 0 ≤ x ∧ x < 4 := by
  by_cases h : 0 ≤ x ∧ x < 4
  · simp [R1Bordered.RightCollar.dotSign, R1Bordered.RightCollar.rect, h]
  · simp [R1Bordered.RightCollar.dotSign, R1Bordered.RightCollar.rect, h]

/-- The right-collar active edge loop is clockwise (`anticlockwise = false`) at odd
blue distance (`oddDistance = true`), so it does not contribute to the BHPW sign. -/
theorem rightCollar_completion_not_contributes :
    R1Bordered.RightCollar.completion.edgeLoop.anticlockwise = false ∧
      R1Bordered.RightCollar.completion.edgeLoop.oddDistance = true ∧
      R1Bordered.RightCollar.completion.edgeLoop.contributes = false := by
  rw [R1Bordered.RightCollar.completion_data.1]
  exact ⟨rfl, rfl, rfl⟩

/-- The extended left-collar red disk strictly contains the right-collar red rectangle. -/
theorem leftCollar_red_of_rightRed (x y : ℤ)
    (h : R1Bordered.RightCollar.rect 0 4 (-6) 6 x y) :
    R1Bordered.LeftCollar.red x y :=
  Or.inl h

/-- Every BHPW sign in the left collar (`dotSign`, `morseSign`) has square `1`. -/
theorem leftCollar_signs_sq (s : R1Bordered.RightCollar.Slice) (circle band : Bool) (x : ℤ) :
    R1Bordered.LeftCollar.dotSign x ^ 2 = 1 ∧
      R1Bordered.LeftCollar.morseSign s circle band x ^ 2 = 1 := by
  constructor <;> simp only [R1Bordered.LeftCollar.dotSign, R1Bordered.LeftCollar.morseSign] <;>
    split_ifs <;> norm_num

/-- Cross-leaf sign comparison (`R1LeftCollar` ↔ `R1RightCollar`): outside the
extension strip `-6 ≤ x < 0`, `LeftCollar.dotSign` and `RightCollar.dotSign` agree;
inside `-6 ≤ x < 0`, they have opposite signs. -/
theorem leftCollar_dotSign_vs_rightCollar (x : ℤ) :
    (0 ≤ x → R1Bordered.LeftCollar.dotSign x = R1Bordered.RightCollar.dotSign x) ∧
      (x < -6 → R1Bordered.LeftCollar.dotSign x = R1Bordered.RightCollar.dotSign x) ∧
      (-6 ≤ x ∧ x < 0 →
        R1Bordered.LeftCollar.dotSign x = -R1Bordered.RightCollar.dotSign x) := by
  refine ⟨fun hx => ?_, fun hx => ?_, fun ⟨h1, h2⟩ => ?_⟩ <;>
    simp only [R1Bordered.LeftCollar.dotSign, R1Bordered.RightCollar.dotSign,
      R1Bordered.LeftCollar.red, R1Bordered.RightCollar.rect] <;>
    split_ifs <;> omega

/-- Cross-leaf exterior agreement (`R1LeftCollar` ↔ `R1RightCollar`): along the entire
east closing return (`x = 4`) and the outer west blue boundary (`x = -9`), both
completed collars produce identical shading across all slices. -/
theorem leftCollar_rightCollar_exterior_return (s : R1Bordered.RightCollar.Slice) (y : ℤ) :
    (R1Bordered.LeftCollar.white s 4 y ↔ R1Bordered.RightCollar.white s 4 y) ∧
      (R1Bordered.LeftCollar.white s (-10) y ↔ R1Bordered.RightCollar.white s (-10) y) :=
  ⟨R1Bordered.LeftCollar.exterior s 4 y (Or.inr (Or.inl (by omega))),
    R1Bordered.LeftCollar.exterior s (-10) y (Or.inl (by omega))⟩

/-- Exact BHPW sign-product laws in `R1LeftCollar`:
1. Birth vs. death at `x = -3` have opposite signs (`product = -1`).
2. Reverse split at `x = 0` and cap at `x = -3` cancel (`product = +1`).
3. Forward birth at `x = -3` with circle dot at `x = -3` gives `-1` while with
   through dot at `x = -8` gives `+1`. -/
theorem leftCollar_sign_products (s : R1Bordered.RightCollar.Slice) :
    R1Bordered.LeftCollar.morseSign .parallel false false (-3) *
        R1Bordered.LeftCollar.morseSign .parallel true false (-3) = -1 ∧
      R1Bordered.LeftCollar.morseSign s true true 0 *
        R1Bordered.LeftCollar.morseSign .parallel true false (-3) = 1 ∧
      R1Bordered.LeftCollar.morseSign .parallel false false (-3) *
        R1Bordered.LeftCollar.dotSign (-3) = -1 ∧
      R1Bordered.LeftCollar.morseSign .parallel false false (-3) *
        R1Bordered.LeftCollar.dotSign (-8) = 1 := by
  have h := R1Bordered.LeftCollar.event_signs s
  have hp := R1Bordered.LeftCollar.event_signs .parallel
  rw [h.1, h.2.1, hp.2.2.1, hp.2.2.2.1, h.2.2.2.2.2]
  norm_num

/-- Exact surviving vertical-edge comparison in the zipped slice: both collars have
solid east return on `-3 ≤ y < 3` and solid interior red edge precisely on `-1 ≤ y < 1`. -/
theorem collars_zipped_vertical_edges (y : ℤ) (lo : -3 ≤ y) (hi : y < 3) :
    R1Bordered.RightCollar.white .zipped 4 y ∧
      (R1Bordered.RightCollar.white .zipped (-1) y ↔ -1 ≤ y ∧ y < 1) ∧
      R1Bordered.LeftCollar.white .zipped 4 y ∧
      (R1Bordered.LeftCollar.white .zipped (-7) y ↔ -1 ≤ y ∧ y < 1) := by
  have hr := R1Bordered.RightCollar.vertical_edges .zipped y (by omega) (by omega)
  have hl := R1Bordered.LeftCollar.vertical_edges .zipped y lo hi
  refine ⟨hr.1.mpr ⟨by omega, by omega⟩, ?_, hl.1, ?_⟩
  · simpa using hr.2
  · simpa using hl.2

/-- Packaged pillar structure for `R1Bordered`, `R1RightCollar`, and `R1LeftCollar`
(with cross-links to `MM12Transport` and `Reidemeister.OneCoefficients`). -/
structure R1BorderedCollarPackage : Prop where
  /-- Left-curl and right-collar completions yield identical signed differentials. -/
  differentialAgreement : ∀ edgeOddDistance : Bool,
    R1Bordered.mergingZip (P := P) (k := k) (R1Bordered.leftCurlCompletion edgeOddDistance) =
        FoamCat.negCurl.d false true ∧
      R1Bordered.splittingUnzip (P := P) (k := k) (R1Bordered.leftCurlCompletion edgeOddDistance) =
        FoamCat.posCurl.d false true ∧
      R1Bordered.mergingZip (P := P) (k := k) R1Bordered.RightCollar.completion =
        FoamCat.negCurl.d false true ∧
      R1Bordered.splittingUnzip (P := P) (k := k) R1Bordered.RightCollar.completion =
        FoamCat.posCurl.d false true
  /-- Orthogonality of `blueMerge`/`blueSplit` to `RI.negativeInsertion`/`positiveRemoval`. -/
  orthogonality :
    FoamCat.RI.negativeInsertion (P := P) (k := k) ≫ R1Bordered.blueMerge = 0 ∧
      R1Bordered.blueSplit (P := P) (k := k) ≫ FoamCat.RI.positiveRemoval = 0
  /-- Transpose duality between `blueSplit` and `blueMerge`. -/
  transposeDuality :
    (R1Bordered.blueSplit (P := P) (k := k)).val.transpose =
      (R1Bordered.blueMerge (P := P) (k := k)).val
  /-- Closure bridge from `R1Bordered` into `MM12Transport`. -/
  transportClosureBridge :
    (FoamCat.reindex (MovieTool.BentMorse.noCuts Unit)).map
        (R1Bordered.blueMerge (P := P) (k := k)) =
      MM12Transport.dotCap + MovieTool.BentMorse.circle.circleCap ≫ MM12Transport.coreDot ∧
    (FoamCat.reindex (MovieTool.BentMorse.noCuts Unit)).map
        (R1Bordered.blueSplit (P := P) (k := k)) =
      MM12Transport.dotCup + MM12Transport.coreDot ≫ MovieTool.BentMorse.circle.circleCup
  /-- Exterior agreement of `LeftCollar` and `RightCollar` shading outside the movie box. -/
  exteriorAgreement : ∀ (s : R1Bordered.RightCollar.Slice) (x y : ℤ),
    (x < -9 ∨ 3 ≤ x ∨ y < -3 ∨ 3 ≤ y) →
      (R1Bordered.LeftCollar.white s x y ↔ R1Bordered.RightCollar.white s x y)
  /-- Left-collar BHPW sign-product and split–cap cancellation laws. -/
  leftCollarSignProducts : ∀ s : R1Bordered.RightCollar.Slice,
    R1Bordered.LeftCollar.morseSign .parallel false false (-3) *
        R1Bordered.LeftCollar.morseSign .parallel true false (-3) = -1 ∧
      R1Bordered.LeftCollar.morseSign s true true 0 *
        R1Bordered.LeftCollar.morseSign .parallel true false (-3) = 1

/-- Canonical witness of `R1BorderedCollarPackage`. -/
theorem R1BorderedCollarPackage.canonical :
    R1BorderedCollarPackage (P := P) (k := k) where
  differentialAgreement := fun b =>
    ⟨(R1Bordered.leftCurl_differentials b).1, (R1Bordered.leftCurl_differentials b).2,
      R1Bordered.RightCollar.differentials.1, R1Bordered.RightCollar.differentials.2⟩
  orthogonality := ⟨r1Bordered_negInsertion_blueMerge, r1Bordered_blueSplit_posRemoval⟩
  transposeDuality := r1Bordered_blueSplit_transpose
  transportClosureBridge := ⟨r1Bordered_reindex_blueMerge, r1Bordered_reindex_blueSplit⟩
  exteriorAgreement := R1Bordered.LeftCollar.exterior
  leftCollarSignProducts := fun s =>
    ⟨(leftCollar_sign_products s).1, (leftCollar_sign_products s).2.1⟩

end R1BorderedCollarSection

/-! ### Section 6: R10 Completed-Collar Event Factorizations & Master Thirteen-Leaf Unification -/

section R10EventsAndMasterSection

variable {R : Type} [CommRing R] {P : Pigments R} {k : Type} [CommRing k]
  [Algebra k R] [Invertible (2 : R)] {C : Type}

/-- `R10.RightEvents.ofSquare` applied to identity morphisms is the identity chain map. -/
theorem ofSquare_id {A : Type*} [Category A] [Preadditive A] {U V : A} (d : U ⟶ V) :
    R10.RightEvents.ofSquare d d (𝟙 U) (𝟙 V)
        ((Category.comp_id d).trans (Category.id_comp d).symm) =
      𝟙 (Cx.twoTerm d 0) := by
  apply Cx.hom_ext
  refine Mat_.hom_ext _ _ fun (i : Bool) (j : Bool) => ?_
  cases i <;> cases j
  · exact (Mat_.id_apply_self (Cx.twoTerm d 0).X false).symm
  · exact (Mat_.id_apply_of_ne (Cx.twoTerm d 0).X false true Bool.false_ne_true).symm
  · exact (Mat_.id_apply_of_ne (Cx.twoTerm d 0).X true false Bool.false_ne_true.symm).symm
  · exact (Mat_.id_apply_self (Cx.twoTerm d 0).X true).symm

/-- `R10.RightEvents.ofSquare` is strictly functorial with respect to horizontal
composition of commuting squares. -/
theorem ofSquare_comp {A : Type*} [Category A] [Preadditive A]
    {U₁ V₁ U₂ V₂ U₃ V₃ : A}
    {d₁ : U₁ ⟶ V₁} {d₂ : U₂ ⟶ V₂} {d₃ : U₃ ⟶ V₃}
    {f₁ : U₁ ⟶ U₂} {g₁ : V₁ ⟶ V₂} {f₂ : U₂ ⟶ U₃} {g₂ : V₂ ⟶ V₃}
    (h₁ : d₁ ≫ g₁ = f₁ ≫ d₂) (h₂ : d₂ ≫ g₂ = f₂ ≫ d₃) :
    R10.RightEvents.ofSquare d₁ d₂ f₁ g₁ h₁ ≫ R10.RightEvents.ofSquare d₂ d₃ f₂ g₂ h₂ =
      R10.RightEvents.ofSquare d₁ d₃ (f₁ ≫ f₂) (g₁ ≫ g₂) (by
        rw [← Category.assoc, h₁, Category.assoc, h₂, Category.assoc]) := by
  apply Cx.hom_ext
  refine Mat_.hom_ext _ _ fun (i : Bool) (j : Bool) => ?_
  cases i <;> cases j
  · change (∑ l : Bool, (R10.RightEvents.ofSquare d₁ d₂ f₁ g₁ h₁).f false l ≫
        (R10.RightEvents.ofSquare d₂ d₃ f₂ g₂ h₂).f l false) = f₁ ≫ f₂
    rw [Fintype.sum_bool]
    dsimp only [R10.RightEvents.ofSquare, R10.RightEvents.squareEntries]
    rw [Limits.zero_comp, zero_add]
  · change (∑ l : Bool, (R10.RightEvents.ofSquare d₁ d₂ f₁ g₁ h₁).f false l ≫
        (R10.RightEvents.ofSquare d₂ d₃ f₂ g₂ h₂).f l true) = 0
    rw [Fintype.sum_bool]
    dsimp only [R10.RightEvents.ofSquare, R10.RightEvents.squareEntries]
    rw [Limits.zero_comp, Limits.comp_zero, zero_add]
  · change (∑ l : Bool, (R10.RightEvents.ofSquare d₁ d₂ f₁ g₁ h₁).f true l ≫
        (R10.RightEvents.ofSquare d₂ d₃ f₂ g₂ h₂).f l false) = 0
    rw [Fintype.sum_bool]
    dsimp only [R10.RightEvents.ofSquare, R10.RightEvents.squareEntries]
    rw [Limits.comp_zero, Limits.zero_comp, zero_add]
  · change (∑ l : Bool, (R10.RightEvents.ofSquare d₁ d₂ f₁ g₁ h₁).f true l ≫
        (R10.RightEvents.ofSquare d₂ d₃ f₂ g₂ h₂).f l true) = g₁ ≫ g₂
    rw [Fintype.sum_bool]
    dsimp only [R10.RightEvents.ofSquare, R10.RightEvents.squareEntries]
    rw [Limits.zero_comp, add_zero]

/-- Cross-leaf identification (`R10RightEvents` ↔ `R1Bordered`): on the one-strand core
`FoamCat.curlCore`, `R10.RightEvents.merge` equals `R1Bordered.blueMerge`. -/
theorem rightEvents_merge_curlCore :
    R10.RightEvents.merge (FoamCat.curlCore (P := P) (k := k)) () =
      R1Bordered.blueMerge := by
  rw [R10.RightEvents.merge_expansion]
  rfl

/-- Cross-leaf identification (`R10RightEvents` ↔ `R1Bordered` ↔ `R1RightCollar`):
transporting `RightEvents.merge curlCore ()` by the curl presentation cylinders
recovers the exact negative curl differential `FoamCat.negCurl.d false true`. -/
theorem rightEvents_presented_merge_eq_negCurl_d :
    (FoamCat.curlCircleIso (P := P) (k := k) 0).inv ≫
        R10.RightEvents.merge FoamCat.curlCore () ≫ (FoamCat.curlStrandIso 1).hom =
      FoamCat.negCurl.d false true :=
  R10.RightEvents.presented_zip.symm.trans R1Bordered.RightCollar.differentials.1

/-- Splitting a circle off arc `a` via `RightEvents.splitCircle` and immediately capping
it with `R10.cap` equals `R10.up X a = 𝟙 X`. -/
theorem rightEvents_splitCircle_cap (X : FoamCat P k C) (a : X.E) :
    R10.RightEvents.splitCircle X a ≫ R10.cap X = 𝟙 X := by
  simpa only [R10.RightEvents.splitCircle, Category.assoc, R10.up] using R10.up_eq X a

/-- Cross-leaf bridge (`R10RightEvents` ↔ `R10LeftEvents` ↔ `R10Comparison`):
the right-collar decorated cup equals `R10.insertionComparison X a true`, the
left-collar cup equals `R10.insertionComparison X a false`, and the two collar cups
are exact negatives of each other. -/
theorem collarCups_eq_insertionComparison (X : FoamCat P k C) (a : X.E) :
    R10.RightEvents.decoratedCup X a = R10.insertionComparison X a true ∧
      R10.LeftEvents.cup X a = R10.insertionComparison X a false ∧
      R10.LeftEvents.cup X a = -R10.RightEvents.decoratedCup X a := by
  rw [R10.RightEvents.decoratedCup_eq, R10.LeftEvents.cup_eq,
    R10.insertionComparison_right, R10.insertionComparison_left]
  exact ⟨rfl, rfl, rfl⟩

/-- Both collar cups lie in the kernel of `RightEvents.merge X a` and contract with
`X.circleCap` to `+𝟙` (right) and `-𝟙` (left). -/
theorem collarCups_merge_and_cap (X : FoamCat P k C) (a : X.E) :
    R10.LeftEvents.cup X a ≫ R10.RightEvents.merge X a = 0 ∧
      R10.RightEvents.decoratedCup X a ≫ X.circleCap = 𝟙 (X.shiftBy (-1)) ∧
      R10.LeftEvents.cup X a ≫ X.circleCap = -𝟙 (X.shiftBy (-1)) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [R10.LeftEvents.cup_eq, ← R10.RightEvents.decoratedCup_eq, Preadditive.neg_comp,
      R10.RightEvents.decoratedCup_merge, neg_zero]
  · rw [R10.RightEvents.decoratedCup_eq, r10_insert_cap]
  · rw [R10.LeftEvents.cup_eq, Preadditive.neg_comp, r10_insert_cap]

/-- Right-collar counterpart to `R10.LeftEvents.dotted_sphere`: both collars evaluate
the independently signed once-dotted sphere to `+𝟙 (X.shiftBy (-1))`. -/
theorem bothCollars_dotted_sphere (X : FoamCat P k C) :
    (R1Bordered.RightCollar.morseSign .parallel (-3) •
        (R1Bordered.RightCollar.dotSign (-2) • X.circleDotCup)) ≫
      (R1Bordered.RightCollar.morseSign .parallel (-3) • X.circleCap) =
        𝟙 (X.shiftBy (-1)) ∧
      (R1Bordered.LeftCollar.morseSign .parallel false false (-3) •
        (R1Bordered.LeftCollar.dotSign (-3) • X.circleDotCup)) ≫
      (R1Bordered.LeftCollar.morseSign .parallel true false (-3) • X.circleCap) =
        𝟙 (X.shiftBy (-1)) := by
  refine ⟨?_, R10.LeftEvents.dotted_sphere X⟩
  have h := R1Bordered.RightCollar.event_signs .parallel
  rw [h.2.1, h.2.2.1]
  simp only [one_smul, FoamCat.circleDotCup_cap]

/-- General-web downward right-event factorization (`R10RightEvents` ↔ `R10Comparison`):
for EVERY foam object `X` and EVERY distinct pair `a ≠ b`, the two-event composite
`RightEvents.insertion X b ≫ RightEvents.saddleDown X h` equals `R10.downComparisonChain X h false`
(generalizing `R10RightEvents.downward` from `twoArcs` to arbitrary webs!). -/
theorem rightEvents_downward_general (X : FoamCat P k C) {a b : X.E} (h : a ≠ b) :
    R10.RightEvents.insertion X b ≫ R10.RightEvents.saddleDown X h =
      R10.downComparisonChain X h false := by
  apply Cx.hom_ext
  refine Mat_.hom_ext _ _ fun ⟨⟩ (j : Bool) => ?_
  cases j
  · rw [R10.RightEvents.down_entry_eq X h]
    change R10.down X b a = R10.downComparison X a b false
    exact (R10.downComparison_eq X a b false).symm
  · have hdeg (m : Cx.single (X.shiftBy (-1)) 0 ⟶ (X.shiftBy 1).negCrossing h) :
        m.f () true = 0 :=
      Classical.byContradiction fun hn => (by decide : (1 : ℤ) ≠ 0 + 0) (m.deg () true hn)
    rw [hdeg _, hdeg _]

/-- General-web downward left-event factorization (`R10LeftEvents` ↔ `R10Comparison`):
for EVERY foam object `X` and EVERY distinct pair `a ≠ b`, the two-event composite
`LeftEvents.insertion X a ≫ LeftEvents.saddleDown X h` equals `R10.downComparisonChain X h false`
(generalizing `R10LeftEvents.downward` from `twoArcs` to arbitrary webs!). -/
theorem leftEvents_downward_general (X : FoamCat P k C) {a b : X.E} (h : a ≠ b) :
    R10.LeftEvents.insertion X a ≫ R10.LeftEvents.saddleDown X h =
      R10.downComparisonChain X h false := by
  apply Cx.hom_ext
  refine Mat_.hom_ext _ _ fun ⟨⟩ (j : Bool) => ?_
  cases j
  · rw [R10.LeftEvents.down_entry_eq X h]
    change R10.down X b a = R10.downComparison X a b false
    exact (R10.downComparison_eq X a b false).symm
  · have hdeg (m : Cx.single (X.shiftBy (-1)) 0 ⟶ (X.shiftBy 1).negCrossing h) :
        m.f () true = 0 :=
      Classical.byContradiction fun hn => (by decide : (1 : ℤ) ≠ 0 + 0) (m.deg () true hn)
    rw [hdeg _, hdeg _]

/-- General-web downward left-vs-right event equality: for EVERY foam object `X` and
EVERY distinct pair `a ≠ b`, all four downward two-term chain maps coincide on the nose. -/
theorem left_right_downward_all_four_general (X : FoamCat P k C) {a b : X.E} (h : a ≠ b) :
    R10.LeftEvents.insertion X a ≫ R10.LeftEvents.saddleDown X h =
        R10.RightEvents.insertion X b ≫ R10.RightEvents.saddleDown X h ∧
      R10.RightEvents.insertion X b ≫ R10.RightEvents.saddleDown X h =
        R10.downComparisonChain X h false ∧
      R10.downComparisonChain X h false = R10.downComparisonChain X h true :=
  ⟨(leftEvents_downward_general X h).trans (rightEvents_downward_general X h).symm,
    rightEvents_downward_general X h, R10.downComparisonChain_eq X h⟩

/-- General-web upward right-event factorization (`R10RightEvents` ↔ `R10Comparison`):
for EVERY foam object `X` and EVERY distinct pair `a ≠ b`, the upward composite
`RightEvents.saddleUp X h ≫ RightEvents.removal X b` equals `R10.upComparisonChain X h false`
(generalizing `R10RightEvents.upward` from `twoArcs` to arbitrary webs!). -/
theorem rightEvents_upward_general (X : FoamCat P k C) {a b : X.E} (h : a ≠ b) :
    R10.RightEvents.saddleUp X h ≫ R10.RightEvents.removal X b =
      R10.upComparisonChain X h false := by
  apply Cx.hom_ext
  refine Mat_.hom_ext _ _ fun (i : Bool) ⟨⟩ => ?_
  cases i
  · rw [R10.RightEvents.up_entry_eq X h]
    change 𝟙 X = R10.upComparison X b false
    exact (R10.upComparison_eq X b false).symm
  · have hdeg (m : X.negCrossing h ⟶ Cx.single X 0) : m.f true () = 0 :=
      Classical.byContradiction fun hn => (by decide : (0 : ℤ) ≠ 1 + 0) (m.deg true () hn)
    rw [hdeg _, hdeg _]

/-- On `twoArcs`, all four upward two-term chain maps (`LeftEvents`, `RightEvents`,
`upComparisonChain false`, `upComparisonChain true`) coincide on the nose. -/
theorem left_right_upward_all_four_twoArcs :
    R10.LeftEvents.saddleUp (P := P) (k := k) ≫ R10.LeftEvents.removal FoamCat.twoArcs false =
        R10.RightEvents.saddleUp FoamCat.twoArcs Bool.false_ne_true ≫
          R10.RightEvents.removal FoamCat.twoArcs true ∧
      R10.RightEvents.saddleUp (FoamCat.twoArcs (P := P) (k := k)) Bool.false_ne_true ≫
          R10.RightEvents.removal FoamCat.twoArcs true =
        R10.upComparisonChain FoamCat.twoArcs Bool.false_ne_true false ∧
      R10.upComparisonChain (FoamCat.twoArcs (P := P) (k := k)) Bool.false_ne_true false =
        R10.upComparisonChain FoamCat.twoArcs Bool.false_ne_true true :=
  ⟨R10.LeftEvents.upward, R10.RightEvents.upward,
    R10.upComparisonChain_eq FoamCat.twoArcs Bool.false_ne_true⟩

/-- General-web downward–upward two-event round-trip: composing the downward right-event
movie with the shifted upward right-event movie across the negative crossing yields
`Cx.singleMap (R10.down X b a) 0`. -/
theorem rightEvents_down_comp_up_general (X : FoamCat P k C) {a b : X.E} (h : a ≠ b) :
    (R10.RightEvents.insertion X b ≫ R10.RightEvents.saddleDown X h) ≫
        (R10.RightEvents.saddleUp (X.shiftBy 1) h ≫
          R10.RightEvents.removal (X.shiftBy 1) b) =
      Cx.singleMap (R10.down X b a) 0 := by
  rw [rightEvents_downward_general X h, rightEvents_upward_general (X.shiftBy 1) h]
  exact r10_downComparison_comp_upComparison X h false false

/-- General-web left-event downward followed by right-event upward round-trip also
yields `Cx.singleMap (R10.down X b a) 0`. -/
theorem leftEvents_down_comp_rightUp_general (X : FoamCat P k C) {a b : X.E} (h : a ≠ b) :
    (R10.LeftEvents.insertion X a ≫ R10.LeftEvents.saddleDown X h) ≫
        (R10.RightEvents.saddleUp (X.shiftBy 1) h ≫
          R10.RightEvents.removal (X.shiftBy 1) b) =
      Cx.singleMap (R10.down X b a) 0 := by
  rw [(left_right_downward_all_four_general X h).1]
  exact rightEvents_down_comp_up_general X h

/-- General-web context stability: the left-vs-right downward two-event equality
survives insertion into every presented `DiagramContext P k C D`. -/
theorem left_right_downward_inContext {D : Type} (H : DiagramContext P k C D)
    (X : FoamCat P k C) {a b : X.E} (h : a ≠ b) :
    H.map (X := .flat (X.shiftBy (-1))) (Y := .negative (X.shiftBy 1) a b h)
        (by simpa only [Diagram.complex] using
          (R10.LeftEvents.insertion X a ≫ R10.LeftEvents.saddleDown X h)) =
      H.map (X := .flat (X.shiftBy (-1))) (Y := .negative (X.shiftBy 1) a b h)
        (by simpa only [Diagram.complex] using
          (R10.RightEvents.insertion X b ≫ R10.RightEvents.saddleDown X h)) :=
  congrArg (fun f => H.map (X := .flat (X.shiftBy (-1)))
      (Y := .negative (X.shiftBy 1) a b h) (by simpa only [Diagram.complex] using f))
    (left_right_downward_all_four_general X h).1

/-- Context stability for the upward two-event left-vs-right equality on `twoArcs`. -/
theorem left_right_upward_inContext {D : Type} (H : DiagramContext P k Bool D) :
    H.map (X := .negative FoamCat.twoArcs false true Bool.false_ne_true)
        (Y := .flat FoamCat.twoArcs)
        (by simpa only [Diagram.complex] using
          (R10.LeftEvents.saddleUp (P := P) (k := k) ≫
            R10.LeftEvents.removal FoamCat.twoArcs false)) =
      H.map (X := .negative FoamCat.twoArcs false true Bool.false_ne_true)
        (Y := .flat FoamCat.twoArcs)
        (by simpa only [Diagram.complex] using
          (R10.RightEvents.saddleUp FoamCat.twoArcs Bool.false_ne_true ≫
            R10.RightEvents.removal FoamCat.twoArcs true)) :=
  congrArg (fun f => H.map (X := .negative FoamCat.twoArcs false true Bool.false_ne_true)
      (Y := .flat FoamCat.twoArcs) (by simpa only [Diagram.complex] using f))
    R10.LeftEvents.upward

/-- General-web symmetry-orbit closure for the downward left-vs-right collar event
comparison on ANY foam object `X` and distinct pair `a ≠ b`. -/
theorem left_right_downward_general_orbit (X : FoamCat P k C) {a b : X.E} (h : a ≠ b)
    {d : Movie.ComparisonData (P := P) (k := k)}
    (o : Movie.SymmetryOrbit
      (.ofMaps (R10.LeftEvents.insertion X a ≫ R10.LeftEvents.saddleDown X h)
        (R10.RightEvents.insertion X b ≫ R10.RightEvents.saddleDown X h)) d) :
    d.Holds :=
  o.holds (.of_eq (left_right_downward_all_four_general X h).1)

/-- Non-nullhomotopy of both the downward and upward two-event completed-collar
composites on `twoArcs` over any nontrivial ring. -/
theorem r10Events_not_nullhomotopic [Nontrivial R] :
    ¬ Cx.Homotopic
        (R10.LeftEvents.insertion (FoamCat.twoArcs (P := P) (k := k)) false ≫
          R10.LeftEvents.saddleDown FoamCat.twoArcs Bool.false_ne_true)
        (Cx.smulMap (0 : k)
          (R10.LeftEvents.insertion FoamCat.twoArcs false ≫
            R10.LeftEvents.saddleDown FoamCat.twoArcs Bool.false_ne_true)) ∧
      ¬ Cx.Homotopic
        (R10.LeftEvents.saddleUp (P := P) (k := k) ≫
          R10.LeftEvents.removal FoamCat.twoArcs false)
        (Cx.smulMap (0 : k)
          (R10.LeftEvents.saddleUp ≫ R10.LeftEvents.removal FoamCat.twoArcs false)) := by
  constructor
  · rw [R10.LeftEvents.downward, R10.RightEvents.downward]
    exact r10_downComparisonChain_not_nullhomotopic false
  · rw [R10.LeftEvents.upward, R10.RightEvents.upward]
    exact r10_upComparisonChain_not_nullhomotopic false

/-- Over faithful scalars, `c = 1` is the unique homotopy scalar relating the left
and right two-event composites in both the downward and upward directions. -/
theorem r10Events_existsUnique_scalars [FaithfulSMul k R] :
    (∃! c : k, Cx.Homotopic
      (R10.LeftEvents.insertion (FoamCat.twoArcs (P := P) (k := k)) false ≫
        R10.LeftEvents.saddleDown FoamCat.twoArcs Bool.false_ne_true)
      (Cx.smulMap c
        (R10.RightEvents.insertion FoamCat.twoArcs true ≫
          R10.RightEvents.saddleDown FoamCat.twoArcs Bool.false_ne_true))) ∧
    (∃! c : k, Cx.Homotopic
      (R10.LeftEvents.saddleUp (P := P) (k := k) ≫
        R10.LeftEvents.removal FoamCat.twoArcs false)
      (Cx.smulMap c
        (R10.RightEvents.saddleUp FoamCat.twoArcs Bool.false_ne_true ≫
          R10.RightEvents.removal FoamCat.twoArcs true))) := by
  constructor
  · rw [R10.LeftEvents.downward, R10.RightEvents.downward,
      R10.downComparisonChain_eq FoamCat.twoArcs Bool.false_ne_true]
    simpa only [R10.downComparisonChain_eq FoamCat.twoArcs Bool.false_ne_true] using
      (r10_downComparisonChain_existsUnique_scalar (P := P) (k := k))
  · rw [R10.LeftEvents.upward, R10.RightEvents.upward,
      R10.upComparisonChain_eq FoamCat.twoArcs Bool.false_ne_true]
    simpa only [R10.upComparisonChain_eq FoamCat.twoArcs Bool.false_ne_true] using
      (r10_upComparisonChain_existsUnique_scalar (P := P) (k := k))

/-- Packaged pillar structure for `R10RightEvents` and `R10LeftEvents` unified with
`R10`, `R10Comparison`, `R10Detection`, `R1Bordered`, `R1RightCollar`, and `R1LeftCollar`. -/
structure R10EventFactorizationPackage : Prop where
  /-- Core merge matches `R1Bordered.blueMerge` and presents `FoamCat.negCurl.d false true`. -/
  presentedZip :
    R10.RightEvents.merge (FoamCat.curlCore (P := P) (k := k)) () = R1Bordered.blueMerge ∧
      (FoamCat.curlCircleIso (P := P) (k := k) 0).inv ≫
        R10.RightEvents.merge FoamCat.curlCore () ≫ (FoamCat.curlStrandIso 1).hom =
        FoamCat.negCurl.d false true
  /-- Collar cups match `R10.insertionComparison` on both sides and are opposite. -/
  collarCups : ∀ {C : Type} (X : FoamCat P k C) (a : X.E),
    R10.RightEvents.decoratedCup X a = R10.insertionComparison X a true ∧
      R10.LeftEvents.cup X a = R10.insertionComparison X a false ∧
      R10.LeftEvents.cup X a = -R10.RightEvents.decoratedCup X a
  /-- Both completed collars evaluate the independently signed dotted sphere to `+𝟙`. -/
  dottedSpheres : ∀ {C : Type} (X : FoamCat P k C),
    (R1Bordered.RightCollar.morseSign .parallel (-3) •
        (R1Bordered.RightCollar.dotSign (-2) • X.circleDotCup)) ≫
      (R1Bordered.RightCollar.morseSign .parallel (-3) • X.circleCap) =
        𝟙 (X.shiftBy (-1)) ∧
      (R1Bordered.LeftCollar.morseSign .parallel false false (-3) •
        (R1Bordered.LeftCollar.dotSign (-3) • X.circleDotCup)) ≫
      (R1Bordered.LeftCollar.morseSign .parallel true false (-3) • X.circleCap) =
        𝟙 (X.shiftBy (-1))
  /-- General-web downward four-way equality (left events = right events = comparisons). -/
  downwardGeneral : ∀ {C : Type} (X : FoamCat P k C) {a b : X.E} (h : a ≠ b),
    R10.LeftEvents.insertion X a ≫ R10.LeftEvents.saddleDown X h =
        R10.RightEvents.insertion X b ≫ R10.RightEvents.saddleDown X h ∧
      R10.RightEvents.insertion X b ≫ R10.RightEvents.saddleDown X h =
        R10.downComparisonChain X h false
  /-- General-web upward right-event factorization and two-arc four-way upward equality. -/
  upwardGeneral :
    (∀ {C : Type} (X : FoamCat P k C) {a b : X.E} (h : a ≠ b),
      R10.RightEvents.saddleUp X h ≫ R10.RightEvents.removal X b =
        R10.upComparisonChain X h false) ∧
    (R10.LeftEvents.saddleUp (P := P) (k := k) ≫ R10.LeftEvents.removal FoamCat.twoArcs false =
      R10.RightEvents.saddleUp FoamCat.twoArcs Bool.false_ne_true ≫
        R10.RightEvents.removal FoamCat.twoArcs true)
  /-- General-web downward–upward event round-trip across the negative crossing. -/
  eventRoundTrip : ∀ {C : Type} (X : FoamCat P k C) {a b : X.E} (h : a ≠ b),
    (R10.LeftEvents.insertion X a ≫ R10.LeftEvents.saddleDown X h) ≫
        (R10.RightEvents.saddleUp (X.shiftBy 1) h ≫
          R10.RightEvents.removal (X.shiftBy 1) b) =
      Cx.singleMap (R10.down X b a) 0
  /-- General-web context stability of downward left-vs-right event equality. -/
  downwardInContext : ∀ {C D : Type} (H : DiagramContext P k C D)
      (X : FoamCat P k C) {a b : X.E} (h : a ≠ b),
    H.map (X := .flat (X.shiftBy (-1))) (Y := .negative (X.shiftBy 1) a b h)
        (by simpa only [Diagram.complex] using
          (R10.LeftEvents.insertion X a ≫ R10.LeftEvents.saddleDown X h)) =
      H.map (X := .flat (X.shiftBy (-1))) (Y := .negative (X.shiftBy 1) a b h)
        (by simpa only [Diagram.complex] using
          (R10.RightEvents.insertion X b ≫ R10.RightEvents.saddleDown X h))

/-- Canonical witness of `R10EventFactorizationPackage`. -/
theorem R10EventFactorizationPackage.canonical :
    R10EventFactorizationPackage (P := P) (k := k) where
  presentedZip := ⟨rightEvents_merge_curlCore, rightEvents_presented_merge_eq_negCurl_d⟩
  collarCups := fun X a => collarCups_eq_insertionComparison X a
  dottedSpheres := fun X => bothCollars_dotted_sphere X
  downwardGeneral := fun X _ _ h =>
    ⟨(left_right_downward_all_four_general X h).1, (left_right_downward_all_four_general X h).2.1⟩
  upwardGeneral := ⟨fun X _ _ h => rightEvents_upward_general X h, R10.LeftEvents.upward⟩
  eventRoundTrip := fun X _ _ h => leftEvents_down_comp_rightUp_general X h
  downwardInContext := fun H X _ _ h => left_right_downward_inContext H X h

/-! #### Master Grand Unification Across All Thirteen Leaves -/

/-- Master unconditional assembly unifying all thirteen `Movie` leaves:
`MM11`, `MM12`, `MM12Transport`, `MM12Decorated`, `MM11MM12Symmetry`, `R10`,
`R10Comparison`, `R10Detection`, `R1Bordered`, `R1RightCollar`, `R1LeftCollar`,
`R10RightEvents`, and `R10LeftEvents`. -/
structure MM12DecoratedCurlR10System : Prop where
  /-- Pillar 1: Bidirectional MM11 cancellation and cylinder calculus for all webs. -/
  mm11 : ∀ {C : Type} (X : FoamCat P k C) (a : X.E),
    MM11CancellationPackage (P := P) (k := k) X a
  /-- Pillar 2: Closed undotted and decorated MM12 transport, exchange, and duality. -/
  mm12 : MM12TransportDecoratedPackage (P := P) (k := k)
  /-- Pillar 3: Algebraic symmetry orbit closure across all MM11/MM12/R10 comparisons. -/
  symmetry : SymmetryOrbitPackage (P := P) (k := k)
  /-- Pillar 4: R10 curl–saddle algebra, reversed-circle comparison, and local Hom detection. -/
  r10 : R10ComparisonDetectionPackage (P := P) (k := k)
  /-- Pillar 5: R1 bordered completed-cup differentials and left/right doubled collars. -/
  collar : R1BorderedCollarPackage (P := P) (k := k)
  /-- Pillar 6: Left/right completed-collar event factorizations for arbitrary webs. -/
  events : R10EventFactorizationPackage (P := P) (k := k)

/-- Canonical witness of the unconditional thirteen-leaf master system. -/
theorem MM12DecoratedCurlR10System.canonical :
    MM12DecoratedCurlR10System (P := P) (k := k) where
  mm11 := fun X a => MM11CancellationPackage.canonical X a
  mm12 := MM12TransportDecoratedPackage.canonical
  symmetry := SymmetryOrbitPackage.canonical
  r10 := R10ComparisonDetectionPackage.canonical
  collar := R1BorderedCollarPackage.canonical
  events := R10EventFactorizationPackage.canonical

/-- Master rigid assembly over `[Nontrivial R] [FaithfulSMul k R]`, upgrading the
unconditional thirteen-leaf system with full non-nullhomotopy, strict raw decorated
non-homotopy, dualized raw separation, and unique scalar determination (`+1` for
MM11, undotted MM12, and R10 left/right events; `-1` for raw decorated MM12). -/
structure MM12DecoratedCurlR10RigidSystem [Nontrivial R] [FaithfulSMul k R] : Prop where
  /-- Underlying unconditional thirteen-leaf system. -/
  base : MM12DecoratedCurlR10System (P := P) (k := k)
  /-- Unique `+1` scalar rigidity and non-nullhomotopy for downward and upward MM11. -/
  mm11Rigid : ∀ {C : Type} (X : FoamCat P k C) (a : X.E),
    (∃! c : k, Cx.Homotopic ((MM11.left X a).map MM11.Event.map)
        (Cx.smulMap c ((MM11.right X a).map MM11.Event.map))) ∧
      (∃! c : k, Cx.Homotopic ((MM11.reverseLeft X a).map MM11.Event.map)
        (Cx.smulMap c ((MM11.reverseRight X a).map MM11.Event.map))) ∧
      ¬ Cx.Homotopic ((MM11.left X a).map MM11.Event.map)
        (Cx.singleMap (0 : X ⟶ MM11.target X a) 0) ∧
      ¬ Cx.Homotopic ((MM11.reverseLeft X a).map MM11.Event.map)
        (Cx.singleMap (0 : X.subdivide a ⟶ X) 0)
  /-- Unique `+1` scalar rigidity and non-nullhomotopy for undotted MM12 (both directions). -/
  mm12UndottedRigid :
    (∃! c : k, Cx.Homotopic ((MM12.left (P := P) (k := k)).map MM12.Event.map)
        (Cx.smulMap c (MM12.right.map MM12.Event.map))) ∧
      (∃! c : k, Cx.Homotopic ((MM12.reverseLeft (P := P) (k := k)).map MM12.Event.map)
        (Cx.smulMap c (MM12.reverseRight.map MM12.Event.map))) ∧
      ¬ Cx.Homotopic ((MM12.left (P := P) (k := k)).map MM12.Event.map)
        (Cx.smulMap (0 : k) (MM12.left.map MM12.Event.map)) ∧
      ¬ Cx.Homotopic ((MM12.reverseLeft (P := P) (k := k)).map MM12.Event.map)
        (Cx.smulMap (0 : k) (MM12.reverseLeft.map MM12.Event.map))
  /-- Strict raw non-homotopy, dualized separation, and unique `-1` scalar for decorated MM12. -/
  mm12DecoratedRigid :
    ¬ Cx.Homotopic ((MM12Decorated.left (P := P) (k := k)).map MM12Decorated.Event.map)
        (MM12Decorated.right.map MM12Decorated.Event.map) ∧
      FoamCat.dualChain ((MM12Decorated.left (P := P) (k := k)).map MM12Decorated.Event.map) ≠
        FoamCat.dualChain (MM12Decorated.right.map MM12Decorated.Event.map) ∧
      (∃! c : k, Cx.Homotopic ((MM12Decorated.left (P := P) (k := k)).map MM12Decorated.Event.map)
        (Cx.smulMap c (MM12Decorated.right.map MM12Decorated.Event.map)))
  /-- Non-nullhomotopy and unique `+1` scalar rigidity for downward and upward R10 events. -/
  r10EventsRigid :
    ¬ Cx.Homotopic
        (R10.LeftEvents.insertion (FoamCat.twoArcs (P := P) (k := k)) false ≫
          R10.LeftEvents.saddleDown FoamCat.twoArcs Bool.false_ne_true)
        (Cx.smulMap (0 : k)
          (R10.LeftEvents.insertion FoamCat.twoArcs false ≫
            R10.LeftEvents.saddleDown FoamCat.twoArcs Bool.false_ne_true)) ∧
      ¬ Cx.Homotopic
        (R10.LeftEvents.saddleUp (P := P) (k := k) ≫
          R10.LeftEvents.removal FoamCat.twoArcs false)
        (Cx.smulMap (0 : k)
          (R10.LeftEvents.saddleUp ≫ R10.LeftEvents.removal FoamCat.twoArcs false)) ∧
      (∃! c : k, Cx.Homotopic
        (R10.LeftEvents.insertion (FoamCat.twoArcs (P := P) (k := k)) false ≫
          R10.LeftEvents.saddleDown FoamCat.twoArcs Bool.false_ne_true)
        (Cx.smulMap c
          (R10.RightEvents.insertion FoamCat.twoArcs true ≫
            R10.RightEvents.saddleDown FoamCat.twoArcs Bool.false_ne_true))) ∧
      (∃! c : k, Cx.Homotopic
        (R10.LeftEvents.saddleUp (P := P) (k := k) ≫
          R10.LeftEvents.removal FoamCat.twoArcs false)
        (Cx.smulMap c
          (R10.RightEvents.saddleUp FoamCat.twoArcs Bool.false_ne_true ≫
            R10.RightEvents.removal FoamCat.twoArcs true)))

/-- Canonical witness of the rigid thirteen-leaf master system. -/
theorem MM12DecoratedCurlR10RigidSystem.canonical [Nontrivial R] [FaithfulSMul k R] :
    MM12DecoratedCurlR10RigidSystem (P := P) (k := k) where
  base := MM12DecoratedCurlR10System.canonical
  mm11Rigid := fun X a =>
    ⟨MM11.existsUnique_scalar X a, MM11.reverse_existsUnique_scalar X a,
      MM11.not_nullhomotopic X a, MM11.reverse_not_nullhomotopic X a⟩
  mm12UndottedRigid :=
    ⟨mm12_existsUnique_scalar, mm12_reverse_existsUnique_scalar,
      mm12_left_not_nullhomotopic, MM12.reverseLeft_not_nullhomotopic⟩
  mm12DecoratedRigid :=
    ⟨mm12Decorated_raw_not_homotopic, mm12Decorated_dual_raw_ne,
      mm12Decorated_existsUnique_scalar⟩
  r10EventsRigid :=
    ⟨r10Events_not_nullhomotopic.1, r10Events_not_nullhomotopic.2,
      r10Events_existsUnique_scalars.1, r10Events_existsUnique_scalars.2⟩

/-- **Master Grand-Unification Theorem (Unconditional, all 13 leaves)**:
Every algebraic, transport, symmetry-orbit, local-Hom detection, bordered-collar,
and left/right event-factorization coherence across all thirteen `Movie` leaves
holds simultaneously over any `CommRing R` with `[Invertible (2 : R)]` and `k`-algebra. -/
theorem grand_unification_all_thirteen_leaves :
    MM12DecoratedCurlR10System (P := P) (k := k) :=
  MM12DecoratedCurlR10System.canonical

/-- **Master Rigid Grand-Unification Theorem (all 13 leaves, faithful nontrivial scalars)**:
Every non-nullhomotopy, strict raw decorated separation, homotopy-equals-equality
detection, and unique scalar determination across all thirteen leaves holds simultaneously. -/
theorem grand_rigid_unification_all_thirteen_leaves [Nontrivial R] [FaithfulSMul k R] :
    MM12DecoratedCurlR10RigidSystem (P := P) (k := k) :=
  MM12DecoratedCurlR10RigidSystem.canonical

/-- **Grand Context-Stability Theorem**: Every principal comparison across MM11, MM12,
corrected MM12Decorated, R10Comparison, and R10 left/right collar events holds strictly
after insertion into any compatible presented `DiagramContext`. -/
theorem grand_context_stability {C₁ C₂ C₃ C₄ : Type}
    (H₁ : DiagramContext P k C C₁) (X : FoamCat P k C) (a : X.E)
    (H₂ : DiagramContext P k Empty C₂)
    (H₃ : DiagramContext P k C C₃) {u v : X.E} (huv : u ≠ v)
    (H₄ : DiagramContext P k Bool C₄) :
    (Movie.inContext H₁ (MM11.left X a)).map MM11.Event.map =
        (Movie.inContext H₁ (MM11.right X a)).map MM11.Event.map ∧
      (Movie.inContext H₂ (MM12.left (P := P) (k := k))).map MM12.Event.map =
        (Movie.inContext H₂ MM12.right).map MM12.Event.map ∧
      H₂.map ((MM12Decorated.left (P := P) (k := k)).map MM12Decorated.Event.map) =
        H₂.map (Cx.smulMap (-1 : k) (MM12Decorated.right.map MM12Decorated.Event.map)) ∧
      H₃.map (X := .flat (X.shiftBy (-1))) (Y := .negative (X.shiftBy 1) u v huv)
          (by simpa only [Diagram.complex] using
            (R10.LeftEvents.insertion X u ≫ R10.LeftEvents.saddleDown X huv)) =
        H₃.map (X := .flat (X.shiftBy (-1))) (Y := .negative (X.shiftBy 1) u v huv)
          (by simpa only [Diagram.complex] using
            (R10.RightEvents.insertion X v ≫ R10.RightEvents.saddleDown X huv)) ∧
      H₄.map (X := .negative FoamCat.twoArcs false true Bool.false_ne_true)
          (Y := .flat FoamCat.twoArcs)
          (by simpa only [Diagram.complex] using
            (R10.LeftEvents.saddleUp (P := P) (k := k) ≫
              R10.LeftEvents.removal FoamCat.twoArcs false)) =
        H₄.map (X := .negative FoamCat.twoArcs false true Bool.false_ne_true)
          (Y := .flat FoamCat.twoArcs)
          (by simpa only [Diagram.complex] using
            (R10.RightEvents.saddleUp FoamCat.twoArcs Bool.false_ne_true ≫
              R10.RightEvents.removal FoamCat.twoArcs true)) :=
  ⟨mm11_inContext_eq H₁ X a,
    mm12_inContext_eq H₂,
    mm12Decorated_corrected_inContext_eq H₂,
    left_right_downward_inContext H₃ X huv,
    left_right_upward_inContext H₄⟩

end R10EventsAndMasterSection

end ExoticS4.Lib.Gl2.Tangle.Movie.MM12DecoratedCurlR10Assembly
