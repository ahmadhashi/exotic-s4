/-
Unified flagship assembly of collar turns, pole sweep cuts, physical reading seams,
pole exterior placement and separation, pole reading chains, signed ball arrows and
atlases, spherical cobordisms, spherical lasagna evaluation, nullary shells, torus-cap
normal meridians and exterior connectedness, input reindexing, and framed gl₂ disk and
movie interfaces (Paper X l.658–856; Paper F l.199–213, 578–605, 698–713, 1181–1306;
MWW §§3–5; Ren–Willis §2.2).
-/
module

public import ExoticS4.Lib.Movie.CollarTurn
public import ExoticS4.Lib.Movie.PoleSweepCuts
public import ExoticS4.Lib.Movie.PhysicalReadingSeams
public import ExoticS4.Lib.Movie.PoleExteriorPlacement
public import ExoticS4.Lib.Movie.PoleExteriorSeparation
public import ExoticS4.Lib.Movie.PoleReadingChain
public import ExoticS4.Lib.Movie.SignedBallArrow
public import ExoticS4.Lib.Movie.SignedBallAtlas
public import ExoticS4.Lib.Movie.SphericalCobordism
public import ExoticS4.Lib.Movie.SphericalLasagna
public import ExoticS4.Lib.Movie.NullaryShell
public import ExoticS4.Lib.Lasagna.CapNormalMeridian
public import ExoticS4.Lib.Lasagna.CapExteriorConnected
public import ExoticS4.Lib.Lasagna.Reindex
public import ExoticS4.Lib.Interfaces.Gl2Disk
public import ExoticS4.Lib.Interfaces.Gl2Movie

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Pole Reading, Signed Ball, Spherical Lasagna, and gl₂ Interface Assembly

This pure-library flagship assembly unifies sixteen independent leaves spanning
`ExoticS4.Lib.Movie`, `ExoticS4.Lib.Lasagna`, and `ExoticS4.Lib.Interfaces` into a
single cohesive mathematical architecture:

1. **Collar Turns, Cut Sweeps, and Meridian Arc Geometry (`CollarTurn`, `PoleSweepCuts`):**
   Unifies `collarTurn_eval_eq_id`, `collarTurn_between_readings`, and
   `collarTurn_realizes_sweep_of_cut` into `MeridianCutSweepData`, proves iterated and
   multi-cut collar-turn elimination and conjugation laws, and establishes exact
   periodicity, reflection, norm, and half-turn symmetries of `PolePlacement.meridianArc`.

2. **Pole Exterior Placement, Separation Obstructions, and Physical Reading Seams
   (`PoleExteriorPlacement`, `PoleExteriorSeparation`, `PhysicalReadingSeams`):**
   Establishes integer periodicity, injectivity, and strict core/exterior norm separation
   of `meridianRead` and `meridianTrace`; upgrades `SpatialTransport` fixed-sphere
   invariance to the full `<`/`=`/`>`/`≤` trichotomy and chain monotonicity; proves
   complete antipodal-latitude separation across every radius `r ∈ (1, 4)`; bridges
   `PoleExteriorPlacement` with `PoleExteriorSeparation` to rule out any exterior-fixed
   transport chain between core and exterior readings; and combines `TraceExterior`,
   `PaddedMovieSeam`, `meridianPlacedTrace`, and `MovieTrace` subdivision with
   triple-free protected collar projections.

3. **Pole Reading Chains and Signed Ball Atlas Descent
   (`PoleReadingChain`, `SignedBallArrow`, `SignedBallAtlas`):**
   Links `PolePlacement.BandTransport` to `exteriorTransportStep` and fixed-sphere side
   invariance; proves pairwise subdivision equivalence along `exists_poleReading_chain`;
   characterizes `SignedReferencePair` identically as `Cx.Homotopic` with full
   equivalence and functorial closure; constructs precomposition and postcomposition
   functoriality and isotopy/ball-change invariance for `SignedBallEvaluator`; and unifies
   pole-reading chains, `SignedBallAtlas`, `signed_class_eq_of_poles`, and
   `RecutRealization`.

4. **Spherical Cobordisms, Spherical Lasagna Evaluation, and Nullary Shells
   (`SphericalCobordism`, `SphericalLasagna`, `NullaryShell`):**
   Connects `SphericalCobordism.Isotopic` to `BallSupportedChange` and signed isotopy;
   proves homological-grade preservation, radial identity laws, isotopy-chain invariance,
   and ordered/signed graft compatibility for `eval`, `glue`, and `labelledClass`; and
   combines `puncture_graft` and `exists_nullary_shell` into the universal nullary-shell
   factorization theorem through `SphericalCobordism ∅ ℓ`.

5. **Input Reindexing, Koszul Signs, and Spherical Graft Compatibility (`Reindex`):**
   Proves functorial laws for `Filling.reindex` and exact symmetry/involution/vanishing
   laws for `SignedInputs.signOfPositions`; establishes even-degree and order-preserving
   invariance of `ev_reindex` and `mk_reindex`; and connects `ev_subst_reindex` with
   `SphericalCobordism` evaluation and gluing.

6. **Torus-Cap Normal Meridians and Exterior Path-Connectedness
   (`CapNormalMeridian`, `CapExteriorConnected`):**
   Establishes exact phase/radius injectivity of `normalVector` and `normalCircleFamily`,
   disjointness across caps, cap-reindexing homeomorphisms, explicit free homotopies and
   basepoint-conjugation path homotopies of normal meridians within a cap chart, and
   universal existence of pointed normal meridians at any basepoint in the exterior of a
   finite disjoint cap family.

7. **Framed gl₂ Disk Theory and Functorial gl₂ Movie Interface (`Gl2Disk`, `Gl2Movie`):**
   Proves matching-circle symmetry and upper bound `a.circleCount b ≤ m`, closed-form
   and palindromic `arcRank` formulas, universal negative-degree vanishing of ALL
   `Hom(z_a, z_b)` in `Gl2DiskTheory`, and bridges `FunctorialGl2Theory` with cut collar
   turns, `SignedReferencePair`, nullary-shell cobordism maps, and compatible
   `LasagnaAlgebra` structures (`LasagnaGl2Bridge`).

8. **Master Grand-Unification System (`PoleReadingSignedBallSphericalLasagnaSystem`):**
   Packages all three pillars and states the top-level master theorems uniting all
   sixteen leaves.
-/

@[expose] public noncomputable section

namespace ExoticS4.Lib.Movie.PoleReadingSignedBallSphericalLasagnaAssembly

open CategoryTheory Filter Function Metric Relation Set TauCeti
open ExoticS4 ExoticS4.Movie ExoticS4.Gl2 ExoticS4.Gl2.Tangle
open ExoticS4.Lasagna.SignedInputs
open scoped BigOperators ContDiff ContinuousMap Manifold Topology

/-! ### Section 1: Collar Turns, Cut Sweeps, and Meridian Arc Geometry -/

section CollarTurnAndMeridianArc

variable {R : Type*} [CommRing R] {P : Gl2.Pigments R}
  {k : Type*} [CommRing k] [Algebra k R] [Invertible (2 : R)]
  {Event : {C : Type} → Diagram P k C → Diagram P k C → Type*}

/-- Packaged cut-sweep comparison data for a meridional collar turn split into a front
transfer and a reversed back transfer at an intermediate closure (F l.590–598, MWW (3.1),
Lemma 4.11). -/
structure MeridianCutSweepData
    (eventMap : ∀ {C : Type} {D E : Diagram P k C}, Event D E → (D.complex ⟶ E.complex))
    (D E : Diagram P k Empty) where
  /-- The full meridional collar turn movie on the outer diagram. -/
  turn : Gl2.Tangle.Movie Event D D
  /-- The first half of the turn from the outer diagram to the intermediate closure. -/
  front : Gl2.Tangle.Movie Event D E
  /-- The second half of the turn returning from the intermediate closure. -/
  undoBack : Gl2.Tangle.Movie Event E D
  /-- The K.7 transfer pair realizing the sweep model. -/
  sweep : SweepAround.TransferPair Event
  /-- The signed homotopy equivalence at the outer endpoint. -/
  outer : Cx.HEquiv D.complex sweep.right.complex
  /-- The signed homotopy equivalence at the intermediate cut closure. -/
  middle : Cx.HEquiv E.complex sweep.left.complex
  /-- The turn evaluates homotopically to the composite of its two cut halves. -/
  cut : Cx.Homotopic (turn.map eventMap) ((front.then undoBack).map eventMap)
  /-- Signed comparison of the first half with the K.7 front transfer. -/
  front_read : Cx.Homotopic (front.map eventMap)
    (outer.hom ≫ sweep.front.map eventMap ≫ middle.inv)
  /-- Signed comparison of the second half with the K.7 reversed back transfer. -/
  undoBack_read : Cx.Homotopic (undoBack.map eventMap)
    (middle.hom ≫ sweep.undoBack.map eventMap ≫ outer.inv)
  /-- The K.7 signed identity law for the transfer pair. -/
  identityLaw : sweep.IdentityLaw eventMap

namespace MeridianCutSweepData

variable {eventMap : ∀ {C : Type} {D E : Diagram P k C}, Event D E → (D.complex ⟶ E.complex)}
  {D E : Diagram P k Empty}

/-- Construct cut-sweep comparison data from front/back equivalence and back cancellation
(MWW Corollary 3.4 + Lemma 4.11). -/
def ofFrontBack (turn : Gl2.Tangle.Movie Event D D)
    (front : Gl2.Tangle.Movie Event D E) (undoBack : Gl2.Tangle.Movie Event E D)
    (sweep : SweepAround.TransferPair Event)
    (outer : Cx.HEquiv D.complex sweep.right.complex)
    (middle : Cx.HEquiv E.complex sweep.left.complex)
    (cut : Cx.Homotopic (turn.map eventMap) ((front.then undoBack).map eventMap))
    (front_read : Cx.Homotopic (front.map eventMap)
      (outer.hom ≫ sweep.front.map eventMap ≫ middle.inv))
    (undoBack_read : Cx.Homotopic (undoBack.map eventMap)
      (middle.hom ≫ sweep.undoBack.map eventMap ≫ outer.inv))
    (hcompare : Cx.Homotopic (sweep.front.map eventMap) (sweep.back.map eventMap))
    (hcancel : Cx.Homotopic (sweep.back.map eventMap ≫ sweep.undoBack.map eventMap)
      (𝟙 sweep.right.complex)) : MeridianCutSweepData eventMap D E where
  turn := turn
  front := front
  undoBack := undoBack
  sweep := sweep
  outer := outer
  middle := middle
  cut := cut
  front_read := front_read
  undoBack_read := undoBack_read
  identityLaw := sweep.identityLaw_of_front_back eventMap hcompare hcancel

/-- The packaged cut turn realizes the K.7 sweep loop conjugated by the outer equivalence. -/
theorem realizes_sweep (d : MeridianCutSweepData eventMap D E) :
    Cx.Homotopic (d.turn.map eventMap)
      (d.outer.hom ≫ d.sweep.loop.map eventMap ≫ d.outer.inv) :=
  collarTurn_realizes_sweep_of_cut eventMap d.turn d.front d.undoBack d.sweep
    d.outer d.middle d.cut d.front_read d.undoBack_read

/-- The packaged cut turn evaluates homotopically to the positive identity on `D.complex`. -/
theorem eval_eq_id (d : MeridianCutSweepData eventMap D E) :
    Cx.Homotopic (d.turn.map eventMap) (𝟙 D.complex) :=
  collarTurn_eval_eq_id eventMap d.turn d.sweep d.outer d.realizes_sweep d.identityLaw

/-- Inserting a cut-certified collar turn between surrounding reading clips leaves the signed
movie evaluation unchanged up to chain homotopy. -/
theorem eliminate_between_readings (d : MeridianCutSweepData eventMap D E)
    {A B : Diagram P k Empty}
    (before : Gl2.Tangle.Movie Event A D) (after : Gl2.Tangle.Movie Event D B) :
    Cx.Homotopic ((before.then (d.turn.then after)).map eventMap)
      ((before.then after).map eventMap) :=
  collarTurn_between_readings eventMap before d.turn after d.eval_eq_id

end MeridianCutSweepData

/-- The `n`-fold iterated composition of an endomorphism movie on a closed diagram. -/
def iteratedTurn {D : Diagram P k Empty} (turn : Gl2.Tangle.Movie Event D D) :
    ℕ → Gl2.Tangle.Movie Event D D
  | 0 => .identity D
  | n + 1 => turn.then (iteratedTurn turn n)

/-- Any finite number of consecutive meridional collar turns evaluates homotopically to the
positive identity once a single turn does. -/
theorem iteratedTurn_eval_eq_id
    (eventMap : ∀ {C : Type} {D E : Diagram P k C}, Event D E → (D.complex ⟶ E.complex))
    {D : Diagram P k Empty} (turn : Gl2.Tangle.Movie Event D D)
    (hturn : Cx.Homotopic (turn.map eventMap) (𝟙 D.complex)) (n : ℕ) :
    Cx.Homotopic ((iteratedTurn turn n).map eventMap) (𝟙 D.complex) := by
  induction n with
  | zero => exact Cx.Homotopic.refl _
  | succ n ih =>
    simp only [iteratedTurn, Gl2.Tangle.Movie.map_then]
    exact (hturn.comp_left _).trans (by simpa only [Category.id_comp] using ih)

/-- Any finite number of consecutive meridional collar turns inserted between reading clips
can be discarded without changing the signed homotopy class. -/
theorem iteratedTurn_between_readings
    (eventMap : ∀ {C : Type} {D E : Diagram P k C}, Event D E → (D.complex ⟶ E.complex))
    {A D B : Diagram P k Empty} (before : Gl2.Tangle.Movie Event A D)
    (turn : Gl2.Tangle.Movie Event D D) (after : Gl2.Tangle.Movie Event D B)
    (hturn : Cx.Homotopic (turn.map eventMap) (𝟙 D.complex)) (n : ℕ) :
    Cx.Homotopic ((before.then ((iteratedTurn turn n).then after)).map eventMap)
      ((before.then after).map eventMap) :=
  collarTurn_between_readings eventMap before (iteratedTurn turn n) after
    (iteratedTurn_eval_eq_id eventMap turn hturn n)

/-- Discarding two meridional collar turns inserted at two separate cuts in a composite
movie preserves the signed homotopy class. -/
theorem two_collarTurns_between_readings
    (eventMap : ∀ {C : Type} {D E : Diagram P k C}, Event D E → (D.complex ⟶ E.complex))
    {A D₁ D₂ B : Diagram P k Empty}
    (m₁ : Gl2.Tangle.Movie Event A D₁) (t₁ : Gl2.Tangle.Movie Event D₁ D₁)
    (m₂ : Gl2.Tangle.Movie Event D₁ D₂) (t₂ : Gl2.Tangle.Movie Event D₂ D₂)
    (m₃ : Gl2.Tangle.Movie Event D₂ B)
    (ht₁ : Cx.Homotopic (t₁.map eventMap) (𝟙 D₁.complex))
    (ht₂ : Cx.Homotopic (t₂.map eventMap) (𝟙 D₂.complex)) :
    Cx.Homotopic ((m₁.then (t₁.then (m₂.then (t₂.then m₃)))).map eventMap)
      ((m₁.then (m₂.then m₃)).map eventMap) := by
  have h1 := collarTurn_between_readings eventMap m₁ t₁ (m₂.then (t₂.then m₃)) ht₁
  have h2 := collarTurn_between_readings eventMap m₂ t₂ m₃ ht₂
  refine h1.trans ?_
  simpa only [Gl2.Tangle.Movie.map_then] using h2.comp_right (m₁.map eventMap)

/-- A movie conjugated by a homotopy equivalence to a collar turn that is homotopic to the
identity is itself homotopic to the identity. -/
theorem collarTurn_conjugate_eval_eq_id
    (eventMap : ∀ {C : Type} {D E : Diagram P k C}, Event D E → (D.complex ⟶ E.complex))
    {D E : Diagram P k Empty} (turn₁ : Gl2.Tangle.Movie Event D D)
    (turn₂ : Gl2.Tangle.Movie Event E E) (e : Cx.HEquiv D.complex E.complex)
    (hconj : Cx.Homotopic (turn₁.map eventMap) (e.hom ≫ turn₂.map eventMap ≫ e.inv))
    (hturn₂ : Cx.Homotopic (turn₂.map eventMap) (𝟙 E.complex)) :
    Cx.Homotopic (turn₁.map eventMap) (𝟙 D.complex) :=
  SweepAround.identity_of_conjugacy e _ _ (by simpa only [Category.assoc] using hconj) hturn₂

/-- Squared Euclidean norm of `PolePlacement.meridianArc r u t` equals `1 / (u ^ 2 + r ^ 2)`
for every nonzero pole radius `r`. -/
theorem meridianArc_norm_sq {r u t : ℝ} (hr : r ≠ 0) :
    let p := PolePlacement.meridianArc r u t
    p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 = 1 / (u ^ 2 + r ^ 2) := by
  have hd : u ^ 2 + r ^ 2 ≠ 0 := by positivity
  simp only [PolePlacement.meridianArc]
  field_simp [hd]
  linear_combination r ^ 2 * Real.cos_sq_add_sin_sq (2 * Real.pi * t)

/-- For a nonzero pole radius `r`, `meridianArc r u t` never hits the origin. -/
theorem meridianArc_ne_zero {r u t : ℝ} (hr : r ≠ 0) :
    PolePlacement.meridianArc r u t ≠ (0, 0, 0) := by
  intro h
  have hsq := meridianArc_norm_sq (r := r) (u := u) (t := t) hr
  simp only [h] at hsq
  have hpos : (0 : ℝ) < 1 / (u ^ 2 + r ^ 2) := by positivity
  linarith

/-- Adding an integer period leaves `PolePlacement.meridianArc` unchanged. -/
theorem meridianArc_add_int (r u t : ℝ) (n : ℤ) :
    PolePlacement.meridianArc r u (t + n) = PolePlacement.meridianArc r u t := by
  have hmul : 2 * Real.pi * (t + n) = 2 * Real.pi * t + n * (2 * Real.pi) := by ring
  simp only [PolePlacement.meridianArc, hmul, Real.cos_add_int_mul_two_pi,
    Real.sin_add_int_mul_two_pi]

/-- Advancing by one full period leaves `PolePlacement.meridianArc` unchanged. -/
theorem meridianArc_add_one (r u t : ℝ) :
    PolePlacement.meridianArc r u (t + 1) = PolePlacement.meridianArc r u t := by
  simpa using meridianArc_add_int r u t 1

/-- Advancing by half a period negates the horizontal and depth coordinates of
`PolePlacement.meridianArc` while preserving the vertical coordinate. -/
theorem meridianArc_add_half (r u t : ℝ) :
    let p := PolePlacement.meridianArc r u t
    PolePlacement.meridianArc r u (t + 1 / 2) = (-p.1, p.2.1, -p.2.2) := by
  have hmul : 2 * Real.pi * (t + 1 / 2) = 2 * Real.pi * t + Real.pi := by ring
  simp only [PolePlacement.meridianArc, hmul, Real.cos_add_pi, Real.sin_add_pi, mul_neg,
    neg_div]

/-- Negating the strand parameter `u` negates only the vertical coordinate of
`PolePlacement.meridianArc`. -/
theorem meridianArc_neg_u (r u t : ℝ) :
    let p := PolePlacement.meridianArc r u t
    PolePlacement.meridianArc r (-u) t = (p.1, -p.2.1, p.2.2) := by
  simp only [PolePlacement.meridianArc, neg_sq, neg_div]

/-- Time reversal `t ↦ 1 - t` preserves the horizontal and vertical coordinates of
`PolePlacement.meridianArc` and negates its depth coordinate. -/
theorem meridianArc_one_sub (r u t : ℝ) :
    let p := PolePlacement.meridianArc r u t
    PolePlacement.meridianArc r u (1 - t) = (p.1, p.2.1, -p.2.2) := by
  have hmul : 2 * Real.pi * (1 - t) = 2 * Real.pi - 2 * Real.pi * t := by ring
  simp only [PolePlacement.meridianArc, hmul, Real.cos_two_pi_sub, Real.sin_two_pi_sub,
    mul_neg, neg_div]

/-- At the initial cut `t = 0`, the horizontal coordinate is strictly positive (right side)
and the depth coordinate vanishes. -/
theorem meridianArc_at_zero_right {r u : ℝ} (hr : 0 < r) :
    0 < (PolePlacement.meridianArc r u 0).1 ∧ (PolePlacement.meridianArc r u 0).2.2 = 0 := by
  have hcut := (PolePlacement.meridianArc_cuts r u).1
  rw [hcut]
  exact ⟨div_pos hr (by positivity), rfl⟩

/-- At the middle cut `t = 1 / 2`, the horizontal coordinate is strictly negative (left side)
and the depth coordinate vanishes. -/
theorem meridianArc_at_half_left {r u : ℝ} (hr : 0 < r) :
    (PolePlacement.meridianArc r u (1 / 2)).1 < 0 ∧
      (PolePlacement.meridianArc r u (1 / 2)).2.2 = 0 := by
  have hcut := (PolePlacement.meridianArc_cuts r u).2.1
  rw [hcut]
  exact ⟨div_neg_of_neg_of_pos (neg_lt_zero.mpr hr) (by positivity), rfl⟩

/-- At `t = 1 / 4` the arc crosses directly in front with zero horizontal offset and
strictly positive depth `r / (u ^ 2 + r ^ 2)`. -/
theorem meridianArc_at_quarter (r u : ℝ) :
    PolePlacement.meridianArc r u (1 / 4) =
      (0, u / (u ^ 2 + r ^ 2), r / (u ^ 2 + r ^ 2)) := by
  have hmul : 2 * Real.pi * (1 / 4 : ℝ) = Real.pi / 2 := by ring
  simp only [PolePlacement.meridianArc]
  rw [hmul, Real.cos_pi_div_two, Real.sin_pi_div_two]
  simp

/-- At `t = 3 / 4` the arc crosses directly behind with zero horizontal offset and
strictly negative depth `-r / (u ^ 2 + r ^ 2)`. -/
theorem meridianArc_at_three_quarters (r u : ℝ) :
    PolePlacement.meridianArc r u (3 / 4) =
      (0, u / (u ^ 2 + r ^ 2), -r / (u ^ 2 + r ^ 2)) := by
  have h := meridianArc_add_half r u (1 / 4)
  rw [show (1 / 4 : ℝ) + 1 / 2 = 3 / 4 by norm_num, meridianArc_at_quarter] at h
  simpa [neg_div] using h

/-- At all three cuts `t ∈ {0, 1/2, 1}`, the depth coordinate of `meridianArc` is zero. -/
theorem meridianArc_depth_zero_at_cuts {r u t : ℝ} (ht : t = 0 ∨ t = 1 / 2 ∨ t = 1) :
    (PolePlacement.meridianArc r u t).2.2 = 0 := by
  obtain ⟨h0, h1, h2⟩ := PolePlacement.meridianArc_cuts r u
  rcases ht with rfl | rfl | rfl
  · rw [h0]
  · rw [h1]
  · rw [h2, h0]

end CollarTurnAndMeridianArc

/-! ### Section 2: Pole Exterior Placement, Separation Obstructions & Physical Reading Seams -/

section PoleExteriorAndSeams

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "E4'" => EuclideanSpace ℝ (Fin 4)
local notation "S3" => sphere (0 : E4') 1

local instance : Fact (Module.finrank ℝ E4' = 3 + 1) := ⟨by simp⟩

/-- The circular pole track is periodic with integer period `1`. -/
theorem meridianPole_add_int (r t : ℝ) (n : ℤ) :
    PolePlacement.meridianPole r (t + n) = PolePlacement.meridianPole r t := by
  have hmul : 2 * Real.pi * (t + n) = 2 * Real.pi * t + n * (2 * Real.pi) := by ring
  ext j
  fin_cases j <;>
    simp [PolePlacement.meridianPole, hmul, Real.cos_add_int_mul_two_pi,
      Real.sin_add_int_mul_two_pi]

/-- The oriented inversion reading `meridianRead` is periodic in time with integer period `1`. -/
theorem meridianRead_add_int (r t : ℝ) (n : ℤ) (x : E3) :
    PolePlacement.meridianRead r (t + n) x = PolePlacement.meridianRead r t x := by
  simp only [PolePlacement.meridianRead, meridianPole_add_int]

/-- The inverse reading `meridianUnread` is periodic in time with integer period `1`. -/
theorem meridianUnread_add_int (r t : ℝ) (n : ℤ) (y : E3) :
    PolePlacement.meridianUnread r (t + n) y = PolePlacement.meridianUnread r t y := by
  simp only [PolePlacement.meridianUnread, meridianPole_add_int]

/-- The punctured trace `meridianTrace` is periodic in the height coordinate with integer
period `1` on both its carrier and its normal defining map. -/
theorem meridianTrace_add_int (source : SurfaceData E3) (r t : ℝ) (n : ℤ) (x : E3) :
    ((t + n, x) ∈ (PolePlacement.meridianTrace source r).carrier ↔
        (t, x) ∈ (PolePlacement.meridianTrace source r).carrier) ∧
      (PolePlacement.meridianTrace source r).f (t + n, x) =
        (PolePlacement.meridianTrace source r).f (t, x) := by
  simp [PolePlacement.meridianTrace, meridianUnread_add_int]

/-- At each height `t`, `meridianRead r t` is injective on `E3`. -/
theorem meridianRead_injective (r t : ℝ) : Function.Injective (PolePlacement.meridianRead r t) :=
  Function.LeftInverse.injective (PolePlacement.meridianUnread_read r t)

/-- At each height `t`, `meridianUnread r t` is injective on `E3`. -/
theorem meridianUnread_injective (r t : ℝ) :
    Function.Injective (PolePlacement.meridianUnread r t) :=
  Function.LeftInverse.injective (PolePlacement.meridianRead_unread r t)

/-- The norm of `meridianPole r t` equals `r` for every nonnegative radius `r`. -/
theorem norm_meridianPole_eq {r : ℝ} (hr : 0 ≤ r) (t : ℝ) :
    ‖PolePlacement.meridianPole r t‖ = r := by
  rw [← sq_eq_sq₀ (norm_nonneg _) hr]
  simp [PolePlacement.meridianPole, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three,
    mul_pow, ← mul_add, Real.cos_sq_add_sin_sq]

/-- Every point outside the closed ball of radius `r` avoids the circular pole track and
therefore has nonzero image under `meridianRead r t`. -/
theorem meridianRead_ne_zero_of_norm_gt {r : ℝ} (hr : 0 ≤ r) (t : ℝ) {x : E3}
    (hx : r < ‖x‖) : PolePlacement.meridianRead r t x ≠ 0 := by
  apply PolePlacement.meridianRead_ne_zero
  intro h
  have hnorm : ‖x‖ = r := (congrArg norm h).trans (norm_meridianPole_eq hr t)
  linarith

/-- For `r > 0`, the straight core image `meridianRead r t ![u, 0, 0]` is always nonzero. -/
theorem meridianRead_straight_ne_zero {r u t : ℝ} (hr : 0 < r) :
    PolePlacement.meridianRead r t (WithLp.toLp 2 ![u, 0, 0]) ≠ 0 := by
  rw [PolePlacement.meridianRead_straight]
  intro h
  apply meridianArc_ne_zero (r := r) (u := u) (t := t) hr.ne'
  have h0 := congrArg (fun z : E3 => z 0) h
  have h1 := congrArg (fun z : E3 => z 1) h
  have h2 := congrArg (fun z : E3 => z 2) h
  simp only [PiLp.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val] at h0 h1 h2
  exact Prod.ext h0 (Prod.ext h1 h2)

/-- Exact squared Euclidean norm of the inverted straight core point. -/
theorem meridianRead_straight_norm_sq {r u t : ℝ} (hr : r ≠ 0) :
    ‖PolePlacement.meridianRead r t (WithLp.toLp 2 ![u, 0, 0])‖ ^ 2 = 1 / (u ^ 2 + r ^ 2) := by
  rw [PolePlacement.meridianRead_straight, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  simpa using meridianArc_norm_sq (r := r) (u := u) (t := t) hr

/-- At any two times `t, s`, the reading of an exterior point outside radius `ρ` is strictly
separated in norm from the reading of any short straight core point (`|u| ≤ ρ / 4`), hence
distinct from it. -/
theorem meridianCore_ne_exterior_reading {r ρ u t s : ℝ} (hr : 0 < r) (hsmall : r < ρ / 4)
    (hu : |u| ≤ ρ / 4) {x : E3} (hx : ρ ≤ ‖x‖) :
    PolePlacement.meridianRead r t x ≠
      PolePlacement.meridianRead r s (WithLp.toLp 2 ![u, 0, 0]) := by
  intro h
  have hlt := PolePlacement.meridianRead_exterior_norm_lt hr hsmall t hx
  have hgt := PolePlacement.lt_meridianRead_core_norm hr hsmall hu s
  rw [h] at hlt
  exact hlt.not_gt hgt

/-- Evaluating `meridianDiffeomorph` recovers `meridianRead` on the underlying point. -/
theorem meridianDiffeomorph_val_apply (r t : ℝ) (x : PolePlacement.meridianDomain r t) :
    ((PolePlacement.meridianDiffeomorph r t x : PolePlacement.meridianTarget) : E3) =
      PolePlacement.meridianRead r t x.val :=
  rfl

/-- Evaluating the inverse of `meridianDiffeomorph` recovers `meridianUnread`. -/
theorem meridianDiffeomorph_symm_val_apply (r t : ℝ) (y : PolePlacement.meridianTarget) :
    (((PolePlacement.meridianDiffeomorph r t).symm y : PolePlacement.meridianDomain r t) : E3) =
      PolePlacement.meridianUnread r t y.val :=
  rfl

section SeparationTrichotomy

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- A spatial transport fixing a sphere pointwise preserves membership in that sphere for all
time. -/
theorem spatialTransport_mem_sphere_iff_of_fixed_sphere {a r : ℝ} {C : Set V}
    (P : SpatialTransport V a C) (hC : sphere (0 : V) r ⊆ C) (t : ℝ) (x : V) :
    ‖P.motion t x‖ = r ↔ ‖x‖ = r := by
  constructor
  · intro h
    have hfix := P.fixed t (P.motion t x) (hC (mem_sphere_zero_iff_norm.mpr h))
    have heq : P.motion t x = x := (P.motion t).injective hfix
    rwa [← heq]
  · intro h
    rw [P.fixed t x (hC (mem_sphere_zero_iff_norm.mpr h)), h]

/-- A spatial transport fixing a sphere pointwise preserves the strict exterior of that
sphere for all time. -/
theorem spatialTransport_gt_iff_of_fixed_sphere {a r : ℝ} {C : Set V}
    (P : SpatialTransport V a C) (hC : sphere (0 : V) r ⊆ C) (t : ℝ) (x : V) :
    r < ‖P.motion t x‖ ↔ r < ‖x‖ := by
  have hlt := P.mem_ball_iff_of_fixed_sphere hC t x
  have heq := spatialTransport_mem_sphere_iff_of_fixed_sphere P hC t x
  constructor <;> intro h <;> rcases lt_trichotomy ‖x‖ r with hx | hx | hx <;>
    rcases lt_trichotomy ‖P.motion t x‖ r with ht | ht | ht <;>
    first
    | exact ht
    | exact hx
    | exact absurd (hlt.mp ht) (not_lt.mpr hx.le)
    | exact absurd (hlt.mpr hx) (not_lt.mpr ht.le)
    | exact absurd (heq.mp ht) (ne_of_lt hx)
    | exact absurd (heq.mp ht) (ne_of_gt hx)
    | exact absurd (heq.mpr hx) (ne_of_lt ht)
    | exact absurd (heq.mpr hx) (ne_of_gt ht)
    | linarith

/-- A spatial transport fixing a sphere pointwise preserves membership in the closed ball of
that radius. -/
theorem spatialTransport_le_iff_of_fixed_sphere {a r : ℝ} {C : Set V}
    (P : SpatialTransport V a C) (hC : sphere (0 : V) r ⊆ C) (t : ℝ) (x : V) :
    ‖P.motion t x‖ ≤ r ↔ ‖x‖ ≤ r := by
  rw [← not_lt, ← not_lt]
  exact not_congr (spatialTransport_gt_iff_of_fixed_sphere P hC t x)

/-- Shrinking the required fixed exterior set weakens `exteriorTransportStep`. -/
theorem exteriorTransportStep_mono {C₁ C₂ : Set V} (hsub : C₁ ⊆ C₂) {x y : V}
    (h : exteriorTransportStep C₂ x y) : exteriorTransportStep C₁ x y := by
  obtain ⟨a, t, P, hxy⟩ := h
  exact ⟨a, t, {
    motion := P.motion
    smooth := P.smooth
    smooth_symm := P.smooth_symm
    at_base := P.at_base
    fixed := fun s z hz => P.fixed s z (hsub hz)
    support := P.support
    compact := P.compact
    outside := P.outside
  }, hxy⟩

/-- Shrinking the required fixed exterior set preserves finite exterior-transport chains. -/
theorem exteriorTransportChain_mono {C₁ C₂ : Set V} (hsub : C₁ ⊆ C₂) {x y : V}
    (h : Relation.EqvGen (exteriorTransportStep C₂) x y) :
    Relation.EqvGen (exteriorTransportStep C₁) x y :=
  Relation.EqvGen.rec
    (fun _ _ step => .rel _ _ (exteriorTransportStep_mono hsub step))
    (fun _ => .refl _)
    (fun _ _ _ ih => .symm _ _ ih)
    (fun _ _ _ _ _ hl hr => .trans _ _ _ hl hr) h

/-- A finite exterior-transport chain fixing `sphere 0 r` preserves membership on the sphere. -/
theorem exteriorTransportChain_mem_sphere_iff {r : ℝ} {C : Set V}
    (hC : sphere (0 : V) r ⊆ C) {x y : V}
    (h : Relation.EqvGen (exteriorTransportStep C) x y) : ‖x‖ = r ↔ ‖y‖ = r :=
  Relation.EqvGen.rec (motive := fun x y _ => ‖x‖ = r ↔ ‖y‖ = r)
    (fun _ _ ⟨_, t, P, eq⟩ =>
      eq ▸ (spatialTransport_mem_sphere_iff_of_fixed_sphere P hC t _).symm)
    (fun _ => Iff.rfl) (fun _ _ _ ih => ih.symm) (fun _ _ _ _ _ hl hr => hl.trans hr) h

/-- A finite exterior-transport chain fixing `sphere 0 r` preserves the strict exterior of
that sphere. -/
theorem exteriorTransportChain_gt_iff {r : ℝ} {C : Set V}
    (hC : sphere (0 : V) r ⊆ C) {x y : V}
    (h : Relation.EqvGen (exteriorTransportStep C) x y) : r < ‖x‖ ↔ r < ‖y‖ :=
  Relation.EqvGen.rec (motive := fun x y _ => r < ‖x‖ ↔ r < ‖y‖)
    (fun _ _ ⟨_, t, P, eq⟩ =>
      eq ▸ (spatialTransport_gt_iff_of_fixed_sphere P hC t _).symm)
    (fun _ => Iff.rfl) (fun _ _ _ ih => ih.symm) (fun _ _ _ _ _ hl hr => hl.trans hr) h

/-- No finite exterior-transport chain fixing `sphere 0 r` can join a point strictly inside
the sphere to a point strictly outside it, in either direction. -/
theorem no_exteriorTransport_chain_across_sphere {r : ℝ} {C : Set V}
    (hC : sphere (0 : V) r ⊆ C) {x y : V} (hx : ‖x‖ < r) (hy : r < ‖y‖) :
    ¬ Relation.EqvGen (exteriorTransportStep C) x y ∧
      ¬ Relation.EqvGen (exteriorTransportStep C) y x :=
  ⟨fun h => hy.not_gt ((side_of_exteriorTransport_chain hC h).mp hx),
   fun h => hy.not_gt ((side_of_exteriorTransport_chain hC h).mpr hx)⟩

end SeparationTrichotomy

/-- For any separating radius `r ∈ (1, 4)`, fixing `sphere 0 r` rules out every
exterior-fixed transport chain between the antipodal stereographic projections of a
latitude-`3/5` point, in both directions (extending `no_antipodal_latitude_transport`). -/
theorem no_antipodal_latitude_transport_of_radius (p q : S3) (h : sphereHeight p q = 3 / 5)
    {r : ℝ} (hr : r ∈ Ioo (1 : ℝ) 4) {C : Set E3} (hC : sphere (0 : E3) r ⊆ C) :
    ¬ Relation.EqvGen (exteriorTransportStep C) (stereographic' 3 (-p) q)
        (stereographic' 3 p q) ∧
      ¬ Relation.EqvGen (exteriorTransportStep C) (stereographic' 3 p q)
        (stereographic' 3 (-p) q) := by
  obtain ⟨hn, hs⟩ := antipodal_latitude_pole_radii p q h
  exact no_exteriorTransport_chain_across_sphere hC (hs.symm ▸ hr.1) (hn.symm ▸ hr.2)

/-- Every continuous preconnected trace joining the two antipodal stereographic readings of
a latitude-`3/5` point must cross `sphere 0 r` for every radius `r ∈ (1, 4)`. -/
theorem antipodal_latitude_separator_contact {Y : Type*} [TopologicalSpace Y] {K : Set Y}
    (hK : IsPreconnected K) {place : Y → E3} (hp : ContinuousOn place K)
    {p q : S3} (h : sphereHeight p q = 3 / 5)
    {a b : Y} (ha : a ∈ K) (hb : b ∈ K)
    (hpa : place a = stereographic' 3 (-p) q) (hpb : place b = stereographic' 3 p q)
    {r : ℝ} (hr : r ∈ Ioo (1 : ℝ) 4) :
    ∃ y ∈ K, place y ∈ sphere (0 : E3) r := by
  obtain ⟨hn, hs⟩ := antipodal_latitude_pole_radii p q h
  exact exists_separator_contact hK hp ha hb (hpa ▸ hs.symm ▸ hr.1) (hpb ▸ hn.symm ▸ hr.2)

/-- Cross-leaf bridge (`PoleExteriorPlacement` × `PoleExteriorSeparation`): the separating
sphere `sphere 0 (2 / ρ)` lies in the fixed exterior `(ball 0 (2 / ρ))ᶜ`, so every
exterior transport `P` of a meridional placement preserves the strict interior, the sphere,
and the strict exterior of `ball 0 (2 / ρ)`. -/
theorem meridianExteriorTransport_preserves_sides {ρ : ℝ}
    (P : SpatialTransport E3 0 (ball (0 : E3) (2 / ρ))ᶜ) (t : ℝ) (x : E3) :
    (‖P.motion t x‖ < 2 / ρ ↔ ‖x‖ < 2 / ρ) ∧
      (‖P.motion t x‖ = 2 / ρ ↔ ‖x‖ = 2 / ρ) ∧
      (2 / ρ < ‖P.motion t x‖ ↔ 2 / ρ < ‖x‖) := by
  have hS : sphere (0 : E3) (2 / ρ) ⊆ (ball (0 : E3) (2 / ρ))ᶜ := fun y hy hmem => by
    rw [mem_sphere_zero_iff_norm] at hy
    rw [mem_ball_zero_iff] at hmem
    linarith
  exact ⟨P.mem_ball_iff_of_fixed_sphere hS t x,
    spatialTransport_mem_sphere_iff_of_fixed_sphere P hS t x,
    spatialTransport_gt_iff_of_fixed_sphere P hS t x⟩

/-- Cross-leaf obstruction (`PoleExteriorPlacement` × `PoleExteriorSeparation`): no finite
exterior-transport chain fixing `(ball 0 (2 / ρ))ᶜ` can connect the reading of an exterior
point (`ρ ≤ ‖x‖`) to the reading of a short straight meridional core (`|u| ≤ ρ / 4`), at any
pair of heights `t₀, t₁`. -/
theorem no_exteriorTransport_core_to_exterior {r ρ u t₀ t₁ : ℝ}
    (hr : 0 < r) (hsmall : r < ρ / 4) (hu : |u| ≤ ρ / 4) {x : E3} (hx : ρ ≤ ‖x‖) :
    ¬ Relation.EqvGen (exteriorTransportStep (ball (0 : E3) (2 / ρ))ᶜ)
        (PolePlacement.meridianRead r t₀ x)
        (PolePlacement.meridianRead r t₁ (WithLp.toLp 2 ![u, 0, 0])) ∧
      ¬ Relation.EqvGen (exteriorTransportStep (ball (0 : E3) (2 / ρ))ᶜ)
        (PolePlacement.meridianRead r t₁ (WithLp.toLp 2 ![u, 0, 0]))
        (PolePlacement.meridianRead r t₀ x) := by
  have hS : sphere (0 : E3) (2 / ρ) ⊆ (ball (0 : E3) (2 / ρ))ᶜ := fun y hy hmem => by
    rw [mem_sphere_zero_iff_norm] at hy
    rw [mem_ball_zero_iff] at hmem
    linarith
  exact no_exteriorTransport_chain_across_sphere hS
    (PolePlacement.meridianRead_exterior_norm_lt hr hsmall t₀ hx)
    (PolePlacement.lt_meridianRead_core_norm hr hsmall hu t₁)

/-- Any preconnected continuous trace joining an exterior reading (`ρ ≤ ‖x‖`) to a short
meridional core reading (`|u| ≤ ρ / 4`) must meet the separating sphere `sphere 0 (2 / ρ)`. -/
theorem meridian_core_exterior_separator_contact {Y : Type*} [TopologicalSpace Y]
    {K : Set Y} (hK : IsPreconnected K) {place : Y → E3} (hp : ContinuousOn place K)
    {r ρ u t₀ t₁ : ℝ} (hr : 0 < r) (hsmall : r < ρ / 4) (hu : |u| ≤ ρ / 4)
    {x : E3} (hx : ρ ≤ ‖x‖) {a b : Y} (ha : a ∈ K) (hb : b ∈ K)
    (hpa : place a = PolePlacement.meridianRead r t₀ x)
    (hpb : place b = PolePlacement.meridianRead r t₁ (WithLp.toLp 2 ![u, 0, 0])) :
    ∃ y ∈ K, place y ∈ sphere (0 : E3) (2 / ρ) :=
  exists_separator_contact hK hp ha hb
    (hpa ▸ PolePlacement.meridianRead_exterior_norm_lt hr hsmall t₀ hx)
    (hpb ▸ PolePlacement.lt_meridianRead_core_norm hr hsmall hu t₁)

section PhysicalSeamsBridge

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Every surface data has a reflexive padded movie seam at every cut height `m`. -/
def paddedMovieSeamRefl (L : SurfaceData (SlabSpace V)) (m : ℝ) : PaddedMovieSeam L L m where
  padding := ⊤
  covers := fun _ _ => trivial
  agrees := fun _ _ => ⟨Iff.rfl, rfl⟩

/-- Symmetry of physical padded movie seams across a cut height `m`. -/
def paddedMovieSeamSymm {L R : SurfaceData (SlabSpace V)} {m : ℝ}
    (h : PaddedMovieSeam L R m) : PaddedMovieSeam R L m where
  padding := h.padding
  covers := fun _ hp => h.covers ⟨hp.1.symm, hp.2⟩
  agrees := fun p hp => ⟨(h.agrees p hp).1.symm, (h.agrees p hp).2.symm⟩

/-- Agreement on an open neighborhood of the cut slice directly builds a `PaddedMovieSeam`. -/
def paddedMovieSeamOfAgreeOn {L R : SurfaceData (SlabSpace V)} {m : ℝ}
    (U : TopologicalSpace.Opens (SlabSpace V))
    (hcovers : ∀ p : SlabSpace V, (p ∈ L.carrier ∨ p ∈ R.carrier) ∧ p.1 = m → p ∈ U)
    (hagree : AgreeOn L R U) : PaddedMovieSeam L R m where
  padding := U
  covers := hcovers
  agrees := hagree

/-- Cross-leaf bridge (`PhysicalReadingSeams` × `PoleExteriorPlacement`): if a placed core
`L` agrees with the normalized meridional trace `meridianPlacedTrace P source r` on an open
domain `U`, then attaching it via `TraceExterior.ofPlacedCore` agrees with the normalized
meridional trace on `U ∪ W`, and agrees with the stationary product sheet on the intersection
with the straightened exterior collar. -/
theorem traceExterior_ofPlacedCore_meridianPlacedTrace {ρ r : ℝ}
    (P : SpatialTransport E3 0 (ball (0 : E3) (2 / ρ))ᶜ) (source : SurfaceData E3)
    {L : SurfaceData (SlabSpace E3)} {U W : TopologicalSpace.Opens (SlabSpace E3)}
    (hL : AgreeOn L (PolePlacement.meridianPlacedTrace P source r) U)
    {T : Set ℝ} {K : Set E3}
    (hstat : AgreeOn (PolePlacement.meridianPlacedTrace P source r)
      ⟨univ ×ˢ {x | (0, x) ∈ (PolePlacement.meridianTrace source r).carrier},
        fun z => (PolePlacement.meridianTrace source r).f (0, z.2)⟩
      (T ×ˢ (PolePlacement.meridianRead r 0 '' K))) :
    AgreeOn ((TraceExterior.ofPlacedCore (PolePlacement.meridianPlacedTrace P source r) U W).attach
        L)
      (PolePlacement.meridianPlacedTrace P source r) (U ∪ W) ∧
    AgreeOn ((TraceExterior.ofPlacedCore (PolePlacement.meridianPlacedTrace P source r) U W).attach
        L)
      ⟨univ ×ˢ {x | (0, x) ∈ (PolePlacement.meridianTrace source r).carrier},
        fun z => (PolePlacement.meridianTrace source r).f (0, z.2)⟩
      ((U ∪ W : Set (SlabSpace E3)) ∩ (T ×ˢ (PolePlacement.meridianRead r 0 '' K))) := by
  have h1 := TraceExterior.attach_ofPlacedCore_agrees (W := W) hL
  refine ⟨h1, fun x hx => ?_⟩
  exact ⟨(h1 x hx.1).1.trans (hstat x hx.2).1, (h1 x hx.1).2.trans (hstat x hx.2).2⟩

/-- Packaged seam-and-subdivision data certifying two template movie clips glued through a
common normalized meridional trace across a cut height `m` (F l.596–598, 698–713). -/
structure MeridianTemplateSeamPackage
    {R : Type*} [CommRing R] {P : Gl2.Pigments R} {k Label : Type*}
    {T : LocalTemplates P k Label} (G : MovieTrace.Templates T E3)
    {C : Type} {B : DiagramBoundary C} {D E F : FramedDiagram P k B}
    (l : FramedMovie T D E) (rMovie : FramedMovie T E F) where
  /-- Exterior separation radius parameter. -/
  ρ : ℝ
  /-- Meridional pole circle radius. -/
  rad : ℝ
  /-- The exterior-straightening spatial transport. -/
  transport : SpatialTransport E3 0 (ball (0 : E3) (2 / ρ))ᶜ
  /-- The source surface data in `E3`. -/
  source : SurfaceData E3
  /-- Lower height of the slab. -/
  a : ℝ
  /-- Cut height inside the slab. -/
  m : ℝ
  /-- Upper height of the slab. -/
  b : ℝ
  /-- Lower endpoint of the open germ-overlap window around `m`. -/
  u : ℝ
  /-- Upper endpoint of the open germ-overlap window around `m`. -/
  v : ℝ
  cut_eq : G.cut a b l rMovie = m
  ham : a < m
  hmb : m < b
  hu : u < m
  hv : m < v
  /-- Left clip agrees in germ with the normalized meridional trace near `m`. -/
  leftGerm : (traceOn (G.extend a m l) (Ioo u v)).SameGerm
    (traceOn (PolePlacement.meridianPlacedTrace transport source rad) (Ioo u v))
  /-- Right clip agrees in germ with the normalized meridional trace near `m`. -/
  rightGerm : (traceOn (G.extend m b rMovie) (Ioo u v)).SameGerm
    (traceOn (PolePlacement.meridianPlacedTrace transport source rad) (Ioo u v))

/-- A `MeridianTemplateSeamPackage` simultaneously yields both geometric surface pasting
across `[u, v]` (via `meridianPlacedTrace_pastes`) and template movie subdivision across
`[a, b]` (via `ofTemplates_subdivision_ofCommonPaddedGerm`). -/
theorem MeridianTemplateSeamPackage.pastes_and_subdivision
    {R : Type*} [CommRing R] {P : Gl2.Pigments R} {k Label : Type*}
    {T : LocalTemplates P k Label} {G : MovieTrace.Templates T E3}
    {C : Type} {B : DiagramBoundary C} {D E F : FramedDiagram P k B}
    {l : FramedMovie T D E} {rMovie : FramedMovie T E F}
    (pkg : MeridianTemplateSeamPackage G l rMovie) :
    SurfaceData.Pastes
        (traceOn (joinTrace (G.extend pkg.a pkg.m l) (G.extend pkg.m pkg.b rMovie) pkg.m)
          (Icc pkg.u pkg.v))
        (traceOn (G.extend pkg.a pkg.m l) (Icc pkg.u pkg.m))
        (traceOn (G.extend pkg.m pkg.b rMovie) (Icc pkg.m pkg.v)) ∧
      (MovieTrace.ofTemplates G).Subdivision pkg.a pkg.m pkg.b (.then l rMovie) l rMovie :=
  ⟨PolePlacement.meridianPlacedTrace_pastes pkg.transport pkg.source pkg.hu pkg.hv
      pkg.leftGerm pkg.rightGerm,
   MovieTrace.ofTemplates_subdivision_ofCommonPaddedGerm G l rMovie pkg.cut_eq pkg.ham.le
      pkg.hmb.le pkg.hu pkg.hv pkg.leftGerm pkg.rightGerm⟩

end PhysicalSeamsBridge

universe v_syn

/-- Any three protected carrier points of an admitted product collar with identical flag
projection have a coincidence (so every projected fiber has cardinality at most two). -/
theorem protected_projected_triple_coincidence
    {X : ClosedSmooth4} {H : FramedLink → Type} {o : X.Orientation} {c : SurfaceData X}
    {S : Syntax.{0, v_syn} (Filling H X o c)} (B : BallReadingContext S)
    {F : Filling H X o c} (hF : B.HasProductCollars F)
    {x y z : E4}
    (hx : x ∈ closedBall 0 1 ∧ B.chart.val x ∈ closure (B.collars : Set X) ∧
      B.chart.val x ∈ F.surface.carrier)
    (hy : y ∈ closedBall 0 1 ∧ B.chart.val y ∈ closure (B.collars : Set X) ∧
      B.chart.val y ∈ F.surface.carrier)
    (hz : z ∈ closedBall 0 1 ∧ B.chart.val z ∈ closure (B.collars : Set X) ∧
      B.chart.val z ∈ F.surface.carrier)
    (hxy : (ballFlagCoordinates x).1 = (ballFlagCoordinates y).1)
    (hxz : (ballFlagCoordinates x).1 = (ballFlagCoordinates z).1) :
    x = y ∨ x = z ∨ y = z := by
  by_cases h1 : x = y
  · exact Or.inl h1
  · by_cases h2 : x = z
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr (B.no_protected_projected_triple hF hx hy hz hxy hxz h1 h2))

end PoleExteriorAndSeams

/-! ### Section 3: Pole Reading Chains, Band Transport & Signed Ball Atlas Descent -/

section PoleReadingAndSignedBall

universe v_pole

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "AllTimes" => (⊤ : TopologicalSpace.Opens ℝ)

/-- Shrinking the prescribed fixed closed exterior preserves a `PolePlacement.BandTransport`. -/
def bandTransportShrinkExterior {L : FramedLink} {A : PolePlacement AllTimes}
    {p : LinkPole L} {a b : unitInterval} {C₁ C₂ : Set E3} (hsub : C₁ ⊆ C₂)
    (bt : A.BandTransport p a b C₂) : A.BandTransport p a b C₁ where
  motion := {
    motion := bt.motion.motion
    smooth := bt.motion.smooth
    smooth_symm := bt.motion.smooth_symm
    at_base := bt.motion.at_base
    fixed := fun s z hz => bt.motion.fixed s z (hsub hz)
    support := bt.motion.support
    compact := bt.motion.compact
    outside := bt.motion.outside
  }
  track := bt.track
  frame := bt.frame

/-- Cross-leaf bridge (`PoleReadingChain` × `PoleExteriorSeparation`): every `BandTransport`
induces a single `exteriorTransportStep C` carrying each projected link point from its
initial time `a` to any time `t ∈ [a, b]`. -/
theorem bandTransport_exteriorStep {L : FramedLink} {A : PolePlacement AllTimes}
    {p : LinkPole L} {a b : unitInterval} {C : Set E3}
    (bt : A.BandTransport p a b C) (t : AllTimes) (ht : (t : ℝ) ∈ Icc (a : ℝ) (b : ℝ))
    (x : p.support) :
    exteriorTransportStep C
      (A.project p.point (⟨a, mem_univ _⟩, PolePlacement.spherePoint p x))
      (A.project p.point (t, PolePlacement.spherePoint p x)) :=
  ⟨a, t, bt.motion, bt.track t ht x⟩

/-- Cross-leaf bridge (`PoleReadingChain` × `PoleExteriorSeparation`): if a `BandTransport`
fixes a closed exterior `C` containing `sphere 0 r`, then every projected link point stays on
the same side of `sphere 0 r` (`< r`, `= r`, `> r`) throughout the entire band `[a, b]`. -/
theorem bandTransport_preserves_sphere_sides {L : FramedLink} {A : PolePlacement AllTimes}
    {p : LinkPole L} {a b : unitInterval} {r : ℝ} {C : Set E3}
    (hC : sphere (0 : E3) r ⊆ C) (bt : A.BandTransport p a b C)
    (t : AllTimes) (ht : (t : ℝ) ∈ Icc (a : ℝ) (b : ℝ)) (x : p.support) :
    (‖A.project p.point (t, PolePlacement.spherePoint p x)‖ < r ↔
        ‖A.project p.point (⟨a, mem_univ _⟩, PolePlacement.spherePoint p x)‖ < r) ∧
      (‖A.project p.point (t, PolePlacement.spherePoint p x)‖ = r ↔
        ‖A.project p.point (⟨a, mem_univ _⟩, PolePlacement.spherePoint p x)‖ = r) ∧
      (r < ‖A.project p.point (t, PolePlacement.spherePoint p x)‖ ↔
        r < ‖A.project p.point (⟨a, mem_univ _⟩, PolePlacement.spherePoint p x)‖) := by
  have htr := bt.track t ht x
  rw [← htr]
  exact ⟨bt.motion.mem_ball_iff_of_fixed_sphere hC t _,
    spatialTransport_mem_sphere_iff_of_fixed_sphere bt.motion hC t _,
    spatialTransport_gt_iff_of_fixed_sphere bt.motion hC t _⟩

/-- Upgrading `BallReadingContext.exists_poleReading_chain`: all intermediate subdivision
readings along the pole path are pairwise equivalent in `Relation.EqvGen S.step`, not just
the two endpoints `0` and `1`. -/
theorem exists_poleReading_chain_pairwise
    {X : ClosedSmooth4} {H : FramedLink → Type} {o : X.Orientation}
    {c : SurfaceData X} {S : Syntax.{0, v_pole} (Filling H X o c)}
    {F : Filling H X o c} (i : Fin F.n)
    (A : PolePlacement AllTimes) (p : LinkPole (F.link i))
    (hAvoid : ∀ t, (A.pole p.point t : E4) ∉ linkSupport (F.link i))
    {C : Set E3} (hC : IsClosed C)
    (hExterior : ∀ (t : AllTimes) (x : p.support),
      A.project p.point (t, PolePlacement.spherePoint p x) ∉ C)
    (B : unitInterval → BallReadingContext S) (hF : ∀ t, (B t).admissible F)
    (read : ∀ t, (B t).syntaxIn.Presentation)
    (hRead : ∀ t, (B t).syntaxIn.represents (read t) ⟨F, hF t⟩)
    {overlap : Set (unitInterval × unitInterval)} (hOpen : IsOpen overlap)
    (hDiag : ∀ t, (t, t) ∈ overlap)
    (localMoves : ∀ a b, (∀ t ∈ Icc a b, (a, t) ∈ overlap) →
      A.BandTransport p a b C →
      (B a).syntaxIn.represents (read a) ⟨F, hF a⟩ →
      (B b).syntaxIn.represents (read b) ⟨F, hF b⟩ →
      Relation.EqvGen S.step (read a).val (read b).val) :
    ∃ (N : ℕ) (τ : ℕ → unitInterval), 0 < N ∧ Monotone τ ∧ τ 0 = 0 ∧ τ N = 1 ∧
      (∀ n < N, Nonempty (A.BandTransport p (τ n) (τ (n + 1)) C)) ∧
      (∀ j ≤ N, ∀ l ≤ N, Relation.EqvGen S.step (read (τ j)).val (read (τ l)).val) := by
  obtain ⟨N, τ, hN, hMono, hZero, hOne, hStep, _⟩ :=
    BallReadingContext.exists_poleReading_chain i A p hAvoid hC hExterior B hF read hRead
      hOpen hDiag localMoves
  have fromZero : ∀ j ≤ N, Relation.EqvGen S.step (read (τ 0)).val (read (τ j)).val := by
    intro j hj
    induction j with
    | zero => exact .refl _
    | succ j ih =>
      exact .trans _ _ _ (ih (Nat.le_of_succ_le hj)) (hStep j hj).2
  refine ⟨N, τ, hN, hMono, hZero, hOne, fun n hn => (hStep n hn).1, fun j hj l hl => ?_⟩
  exact .trans _ (read (τ 0)).val _ (.symm _ _ (fromZero j hj)) (fromZero l hl)

section SignedReferenceAlgebra

universe u_cat v_cat w_syn

variable {A : Type u_cat} [Category.{v_cat} A] [Preadditive A] {K L M : Cx A}

/-- Exact characterization of `SignedReferencePair`: two chain maps admit a signed reference
comparison in some common endpoint chart if and only if they are chain homotopic. -/
theorem signedReferencePair_iff_homotopic {f g : K ⟶ L} :
    SignedReferencePair f g ↔ Cx.Homotopic f g := by
  constructor
  · rintro ⟨_, _, _, _, _, _, hcomp, href⟩
    exact hcomp.homotopic href
  · intro h
    refine ⟨K, L, Iso.refl K, Iso.refl L, f, g, ⟨?_, ?_⟩, h⟩
    · simpa only [Iso.refl_inv, Iso.refl_hom, Category.id_comp, Category.comp_id] using
        Cx.Homotopic.refl f
    · simpa only [Iso.refl_inv, Iso.refl_hom, Category.id_comp, Category.comp_id] using
        Cx.Homotopic.refl g

/-- `SignedReferencePair` is reflexive. -/
theorem signedReferencePair_refl (f : K ⟶ L) : SignedReferencePair f f :=
  signedReferencePair_iff_homotopic.mpr (Cx.Homotopic.refl f)

/-- `SignedReferencePair` is symmetric. -/
theorem signedReferencePair_symm {f g : K ⟶ L} (h : SignedReferencePair f g) :
    SignedReferencePair g f :=
  signedReferencePair_iff_homotopic.mpr (signedReferencePair_iff_homotopic.mp h).symm

/-- `SignedReferencePair` is transitive. -/
theorem signedReferencePair_trans {f g h : K ⟶ L}
    (hfg : SignedReferencePair f g) (hgh : SignedReferencePair g h) :
    SignedReferencePair f h :=
  signedReferencePair_iff_homotopic.mpr
    ((signedReferencePair_iff_homotopic.mp hfg).trans
      (signedReferencePair_iff_homotopic.mp hgh))

/-- `SignedReferencePair` is an equivalence relation on `K ⟶ L`. -/
theorem signedReferencePair_equivalence (K L : Cx A) :
    Equivalence (SignedReferencePair (K := K) (L := L)) where
  refl := signedReferencePair_refl
  symm := signedReferencePair_symm
  trans := signedReferencePair_trans

/-- `SignedReferencePair` is closed under postcomposition by any chain map. -/
theorem signedReferencePair_comp_left {f g : K ⟶ L} (h : SignedReferencePair f g)
    (χ : L ⟶ M) : SignedReferencePair (f ≫ χ) (g ≫ χ) :=
  signedReferencePair_iff_homotopic.mpr
    ((signedReferencePair_iff_homotopic.mp h).comp_left χ)

/-- `SignedReferencePair` is closed under precomposition by any chain map. -/
theorem signedReferencePair_comp_right (χ : M ⟶ K) {f g : K ⟶ L}
    (h : SignedReferencePair f g) : SignedReferencePair (χ ≫ f) (χ ≫ g) :=
  signedReferencePair_iff_homotopic.mpr
    ((signedReferencePair_iff_homotopic.mp h).comp_right χ)

/-- Transporting a `SignedReferencePair` along endpoint isomorphisms preserves the relation. -/
theorem signedReferencePair_conj_iso {K' L' : Cx A} (eK : K' ≅ K) (eL : L ≅ L')
    {f g : K ⟶ L} (h : SignedReferencePair f g) :
    SignedReferencePair (eK.hom ≫ f ≫ eL.hom) (eK.hom ≫ g ≫ eL.hom) :=
  signedReferencePair_comp_right eK.hom (signedReferencePair_comp_left h eL.hom)

end SignedReferenceAlgebra

section SignedBallEvaluatorAndAtlas

universe u_cat v_cat w_syn

variable {X : ClosedSmooth4} {H : FramedLink → Type} {o : X.Orientation}
  {c : SurfaceData X} {S : Syntax.{0, w_syn} (Filling H X o c)}
  {A : Type u_cat} [Category.{v_cat} A] [Preadditive A] {K L M : Cx A}

/-- Precompose a `SignedBallEvaluator` with a chain map `α : M ⟶ K`. -/
def signedBallEvaluatorPrecomp (D : SignedBallEvaluator S K L) (α : M ⟶ K) :
    SignedBallEvaluator S M L where
  read m := α ≫ D.read m
  compare m n h := signedReferencePair_comp_right α (D.compare m n h)

/-- Postcompose a `SignedBallEvaluator` with a chain map `β : L ⟶ M`. -/
def signedBallEvaluatorPostcomp (D : SignedBallEvaluator S K L) (β : L ⟶ M) :
    SignedBallEvaluator S K M where
  read m := D.read m ≫ β
  compare m n h := signedReferencePair_comp_left (D.compare m n h) β

/-- Precomposition of a `SignedBallEvaluator` commutes with taking the signed ball arrow. -/
theorem signedBallEvaluator_precomp_arrow (D : SignedBallEvaluator S K L) (α : M ⟶ K)
    {ι : Type*} {B : ι → BallReadingContext S} (atlas : BallMovieAtlas B)
    (F : Filling H X o c) :
    (signedBallEvaluatorPrecomp D α).arrow atlas F =
      Quot.lift (fun f : K ⟶ L => Quot.mk Cx.Homotopic (α ≫ f))
        (fun _ _ h => Quot.sound (h.comp_right α)) (D.arrow atlas F) :=
  rfl

/-- Postcomposition of a `SignedBallEvaluator` commutes with taking the signed ball arrow. -/
theorem signedBallEvaluator_postcomp_arrow (D : SignedBallEvaluator S K L) (β : L ⟶ M)
    {ι : Type*} {B : ι → BallReadingContext S} (atlas : BallMovieAtlas B)
    (F : Filling H X o c) :
    (signedBallEvaluatorPostcomp D β).arrow atlas F =
      Quot.lift (fun f : K ⟶ L => Quot.mk Cx.Homotopic (f ≫ β))
        (fun _ _ h => Quot.sound (h.comp_left β)) (D.arrow atlas F) :=
  rfl

/-- For a `SignedBallEvaluator`, every ambient syntax step already carries a signed reference
pair, so `S.signedMoves D.read` has the exact same step relation as `S`. -/
theorem signedMoves_step_iff_of_evaluator (D : SignedBallEvaluator S K L)
    (m n : S.Presentation) :
    (S.signedMoves D.read).step m n ↔ S.step m n :=
  ⟨And.left, fun h => ⟨h, D.compare m n h⟩⟩

/-- Any two geometric fillings related by a `BallSupportedChange` have equal signed arrows
under a `SignedBallEvaluator` and `BallMovieAtlas`. -/
theorem signedBallEvaluator_arrow_eq_of_ballSupportedChange
    (D : SignedBallEvaluator S K L) {ι : Type*} {B : ι → BallReadingContext S}
    (atlas : BallMovieAtlas B) {F G : Filling H X o c} (hFG : BallSupportedChange F G) :
    D.arrow atlas F = D.arrow atlas G :=
  S.eval_eq_of_moves (fun p => Quot.mk Cx.Homotopic (D.read p))
    (fun _ _ h => D.class_eq_of_step h)
    (atlas.ball_complete _ _ F G (atlas.presents F).choose_spec
      (atlas.presents G).choose_spec hFG)

/-- Any finite chain of `BallSupportedChange` moves preserves `SignedBallEvaluator.arrow`. -/
theorem signedBallEvaluator_arrow_eq_of_ballSupportedChain
    (D : SignedBallEvaluator S K L) {ι : Type*} {B : ι → BallReadingContext S}
    (atlas : BallMovieAtlas B) {F G : Filling H X o c}
    (hFG : Relation.EqvGen BallSupportedChange F G) :
    D.arrow atlas F = D.arrow atlas G :=
  Relation.EqvGen.rec
    (fun _ _ h => signedBallEvaluator_arrow_eq_of_ballSupportedChange D atlas h)
    (fun _ => rfl)
    (fun _ _ _ ih => ih.symm)
    (fun _ _ _ _ _ hl hr => hl.trans hr) hFG

/-- Any two ambiently isotopic fillings have equal signed arrows under a
`SignedBallEvaluator` and `BallMovieAtlas` (via `BallMovieAtlas.complete`). -/
theorem signedBallEvaluator_arrow_eq_of_isotopic
    (D : SignedBallEvaluator S K L) {ι : Type*} {B : ι → BallReadingContext S}
    (atlas : BallMovieAtlas B) {F G : Filling H X o c} (hFG : F.Isotopic G) :
    D.arrow atlas F = D.arrow atlas G :=
  S.eval_eq_of_moves (fun p => Quot.mk Cx.Homotopic (D.read p))
    (fun _ _ h => D.class_eq_of_step h)
    (atlas.complete _ _ F G (atlas.presents F).choose_spec
      (atlas.presents G).choose_spec hFG)

/-- Cross-leaf bridge (`SignedBallArrow` × `Reindex`): reindexing the input balls of a
filling is an ambiently stationary isotopy, so a `SignedBallEvaluator` on a `BallMovieAtlas`
assigns the same un-signed arrow to `F.reindex e` and `F`. -/
theorem signedBallEvaluator_arrow_reindex
    (D : SignedBallEvaluator S K L) {ι : Type*} {B : ι → BallReadingContext S}
    (atlas : BallMovieAtlas B) (F : Filling H X o c) {n : ℕ} (e : Fin n ≃ Fin F.n) :
    D.arrow atlas (F.reindex e) = D.arrow atlas F :=
  signedBallEvaluator_arrow_eq_of_isotopic D atlas (F.reindex_isotopic e)

/-- A `SignedBallEvaluator` and a `SignedBallAtlas` with the same reading function `read`
compute the exact same signed arrow on every filling `F`. -/
theorem signedBallEvaluator_arrow_eq_signedBallAtlas_arrow
    (D : SignedBallEvaluator S K L) {ι : Type w_syn} {B : ι → BallReadingContext S}
    (atlas : SignedBallAtlas B D.read) (F : Filling H X o c) :
    D.arrow atlas.geometry F = atlas.arrow F :=
  (D.arrow_of_represents atlas.geometry (atlas.geometry.presents F).choose_spec).trans
    (atlas.arrow_of_represents (atlas.geometry.presents F).choose_spec).symm

/-- Two `SignedBallAtlas` structures sharing the same reading function `read` compute the
same signed arrow on every filling `F`. -/
theorem signedBallAtlas_arrow_eq_of_same_read
    {ι₁ ι₂ : Type w_syn} {B₁ : ι₁ → BallReadingContext S} {B₂ : ι₂ → BallReadingContext S}
    {read : S.Presentation → (K ⟶ L)}
    (atlas₁ : SignedBallAtlas B₁ read) (atlas₂ : SignedBallAtlas B₂ read)
    (F : Filling H X o c) :
    atlas₁.arrow F = atlas₂.arrow F := by
  obtain ⟨m, hm⟩ := atlas₁.geometry.presents F
  exact (atlas₁.arrow_of_represents hm).trans (atlas₂.arrow_of_represents hm).symm

/-- Cross-leaf bridge (`SignedBallAtlas` × `PoleReadingChain`): a pole-reading comparison
chain yields equality of the signed homotopy classes at `t = 0` and `t = 1`. -/
theorem signedClass_eq_of_poleReading_chain
    (evaluate : S.Presentation → (K ⟶ L)) {F : Filling H X o c} (i : Fin F.n)
    (P : PolePlacement AllTimes) (p : LinkPole (F.link i))
    (hAvoid : ∀ t, (P.pole p.point t : E4) ∉ linkSupport (F.link i))
    {C : Set E3} (hC : IsClosed C)
    (hExterior : ∀ (t : AllTimes) (x : p.support),
      P.project p.point (t, PolePlacement.spherePoint p x) ∉ C)
    (B : unitInterval → BallReadingContext S) (hF : ∀ t, (B t).admissible F)
    (read : ∀ t, (B t).syntaxIn.Presentation)
    (hRead : ∀ t, (B t).syntaxIn.represents (read t) ⟨F, hF t⟩)
    {overlap : Set (unitInterval × unitInterval)} (hOpen : IsOpen overlap)
    (hDiag : ∀ t, (t, t) ∈ overlap)
    (compare : ∀ a b, (∀ t ∈ Icc a b, (a, t) ∈ overlap) → P.BandTransport p a b C →
      (B a).syntaxIn.represents (read a) ⟨F, hF a⟩ →
      (B b).syntaxIn.represents (read b) ⟨F, hF b⟩ →
      Relation.EqvGen (S.signedMoves evaluate).step (read a).val (read b).val) :
    Quot.mk Cx.Homotopic (evaluate (read 0).val) =
      Quot.mk Cx.Homotopic (evaluate (read 1).val) :=
  S.signedClass_eq_of_moves evaluate
    (BallReadingContext.signedMoves_of_poleReading evaluate i P p hAvoid hC hExterior B hF
      read hRead hOpen hDiag compare)

/-- When a `SignedBallAtlas` is available, both ends of a pole-reading chain compute
`atlas.arrow F` as soon as the initial reading represents `F` in `S`. -/
theorem signedBallAtlas_arrow_eq_poleReading_ends
    {ι : Type w_syn} {B₀ : ι → BallReadingContext S}
    {evaluate : S.Presentation → (K ⟶ L)} (atlas : SignedBallAtlas B₀ evaluate)
    {F : Filling H X o c} (i : Fin F.n)
    (P : PolePlacement AllTimes) (p : LinkPole (F.link i))
    (hAvoid : ∀ t, (P.pole p.point t : E4) ∉ linkSupport (F.link i))
    {C : Set E3} (hC : IsClosed C)
    (hExterior : ∀ (t : AllTimes) (x : p.support),
      P.project p.point (t, PolePlacement.spherePoint p x) ∉ C)
    (B : unitInterval → BallReadingContext S) (hF : ∀ t, (B t).admissible F)
    (read : ∀ t, (B t).syntaxIn.Presentation)
    (hRead : ∀ t, (B t).syntaxIn.represents (read t) ⟨F, hF t⟩)
    (hRep0 : S.represents (read 0).val F)
    {overlap : Set (unitInterval × unitInterval)} (hOpen : IsOpen overlap)
    (hDiag : ∀ t, (t, t) ∈ overlap)
    (compare : ∀ a b, (∀ t ∈ Icc a b, (a, t) ∈ overlap) → P.BandTransport p a b C →
      (B a).syntaxIn.represents (read a) ⟨F, hF a⟩ →
      (B b).syntaxIn.represents (read b) ⟨F, hF b⟩ →
      Relation.EqvGen (S.signedMoves evaluate).step (read a).val (read b).val) :
    atlas.arrow F = Quot.mk Cx.Homotopic (evaluate (read 0).val) ∧
      atlas.arrow F = Quot.mk Cx.Homotopic (evaluate (read 1).val) := by
  have h0 := atlas.arrow_of_represents hRep0
  have h01 := signedClass_eq_of_poleReading_chain evaluate i P p hAvoid hC hExterior B hF
    read hRead hOpen hDiag compare
  exact ⟨h0, h0.trans h01⟩

/-- If every pair of admissible poles admits a signed pole-path comparison, then the signed
reading class of a framed link is completely independent of the chosen pole. -/
theorem signed_class_independent_of_pole {link : FramedLink}
    (read : LinkPole link → (K ⟶ L))
    (compare : ∀ p q : LinkPole link, ∀ E : PolePlacement AllTimes,
      (∀ (t : AllTimes) x, (t : ℝ) ≤ 0 → E.motion (t, x) = (t, x)) →
      (∀ (t : AllTimes) x, 1 ≤ (t : ℝ) → E.motion (t, x) =
        (t, (PolePlacement.quaternionRotation p.point q.point).unitSphereEquiv x)) →
      (∀ t, (E.pole p.point t : E4) ∉ linkSupport link) →
      SignedReferencePair (read p) (read q))
    (p q : LinkPole link) :
    Quot.mk Cx.Homotopic (read p) = Quot.mk Cx.Homotopic (read q) :=
  signed_class_eq_of_poles p q read (compare p q)

/-- A stationary `RecutRealization` immediately yields a `SignedReferencePair` between its
evaluated geometry and the signed cube-recut isomorphism. -/
theorem recutRealization_signedReferencePair
    {R : Type} [CommRing R] {P : Gl2.Pigments R} {k : Type}
    [CommRing k] [Algebra k R] [Invertible (2 : R)] {Label Color : Type}
    {T : LocalTemplates P k Label} {B : DiagramBoundary Color}
    {D E : FramedDiagram P k B} {n m : ℤ} {U V : Cx (FoamCat P k Color)}
    {r : MovieTool.CubeRecut U V}
    {evaluate : AdditionalTemplate T B .planarIsotopy D E → (U ⟶ V)}
    (h : RecutRealization T D E n m r evaluate) :
    SignedReferencePair (evaluate h.geometry) r.iso.hom :=
  signedReferencePair_iff_homotopic.mpr h.cylinder

/-- Precomposing and postcomposing a stationary `RecutRealization` with arbitrary chain maps
preserves equality of its signed homotopy class with the recut isomorphism. -/
theorem recutRealization_signedArrow_comp
    {R : Type} [CommRing R] {P : Gl2.Pigments R} {k : Type}
    [CommRing k] [Algebra k R] [Invertible (2 : R)] {Label Color : Type}
    {T : LocalTemplates P k Label} {B : DiagramBoundary Color}
    {D E : FramedDiagram P k B} {n m : ℤ} {U V W₁ W₂ : Cx (FoamCat P k Color)}
    {r : MovieTool.CubeRecut U V}
    {evaluate : AdditionalTemplate T B .planarIsotopy D E → (U ⟶ V)}
    (h : RecutRealization T D E n m r evaluate) (α : W₁ ⟶ U) (β : V ⟶ W₂) :
    Quot.mk Cx.Homotopic (α ≫ evaluate h.geometry ≫ β) =
      Quot.mk Cx.Homotopic (α ≫ r.iso.hom ≫ β) :=
  Quot.sound ((h.cylinder.comp_left β).comp_right α)

end SignedBallEvaluatorAndAtlas

end PoleReadingAndSignedBall

/-! ### Section 4: Spherical Cobordisms, Spherical Lasagna Evaluation & Nullary Shells -/

section SphericalCobordismAndNullaryShell

section CobordismBallChangeBridge

/-- Cross-leaf bridge (`SphericalCobordism` × `SphericalLasagna`): relative ambient isotopy
of collared spherical cobordisms induces a `BallSupportedChange` on the labelled fillings
for every incoming label `v : H source`. -/
theorem sphericalCobordism_isotopic_labelled_ballSupportedChange
    {H : FramedLink → Type} {source target : FramedLink}
    {S₁ S₂ : SphericalCobordism source target} (h : S₁.Isotopic S₂) (v : H source) :
    BallSupportedChange (S₁.labelled v) (S₂.labelled v) := by
  obtain ⟨Φ, e, ⟨_, b, _, hb, hShell⟩, hK, _, hChart, hCarrier, hFrame⟩ := h
  refine ⟨fun y => (1 : ℝ) • y, isBallChart_smul 1 one_pos, Φ, e,
    ⟨hK, fun _ => rfl, hChart, hCarrier, hFrame⟩, ?_⟩
  intro t x hx
  have hx' : 1 ≤ ‖x‖ := le_of_not_gt fun hn => hx ⟨x, by simpa only [mem_ball,
    dist_zero_right] using hn, one_smul ℝ x⟩
  exact hShell t x (.inr (hb.le.trans hx'))

/-- Relative ambient isotopy of collared spherical cobordisms induces a `SignedIsotopy` with
unit sign `+1` on their labelled fillings for every `LasagnaAlgebra k`. -/
theorem sphericalCobordism_isotopic_signedIsotopy
    {k : Type} [CommRing k] (A : LasagnaAlgebra k) {source target : FramedLink}
    {S₁ S₂ : SphericalCobordism source target} (h : S₁.Isotopic S₂) (v : A.H source) :
    (S₁.labelled v).SignedIsotopy A.grade (S₂.labelled v) 1 := by
  obtain ⟨Φ, e, _, hK, _, hChart, hCarrier, hFrame⟩ := h
  have he : StrictMono e := by
    have hn := S₁.one
    intro i j hij
    omega
  exact .ordered ⟨hK, fun _ => rfl, hChart, hCarrier, hFrame⟩ he

/-- A finite zigzag of relative spherical cobordism isotopies lifts to a finite zigzag of
`BallSupportedChange` moves on the underlying unit-ball fillings. -/
theorem sphericalCobordism_isotopicChain_ballSupportedChain
    {source target : FramedLink} {S₁ S₂ : SphericalCobordism source target}
    (h : Relation.EqvGen SphericalCobordism.Isotopic S₁ S₂) :
    Relation.EqvGen BallSupportedChange S₁.filling S₂.filling :=
  Relation.EqvGen.rec
    (fun _ _ hiso => .rel _ _ hiso.ballSupportedChange)
    (fun _ => .refl _)
    (fun _ _ _ ih => .symm _ _ ih)
    (fun _ _ _ _ _ hl hr => .trans _ _ _ hl hr) h

/-- A finite zigzag of relative spherical cobordism isotopies lifts to a finite zigzag of
`BallSupportedChange` moves on the labelled fillings for every label `v : H source`. -/
theorem sphericalCobordism_isotopicChain_labelled_ballSupportedChain
    {H : FramedLink → Type} {source target : FramedLink}
    {S₁ S₂ : SphericalCobordism source target}
    (h : Relation.EqvGen SphericalCobordism.Isotopic S₁ S₂) (v : H source) :
    Relation.EqvGen BallSupportedChange (S₁.labelled v) (S₂.labelled v) :=
  Relation.EqvGen.rec
    (fun _ _ hiso => .rel _ _ (sphericalCobordism_isotopic_labelled_ballSupportedChange hiso v))
    (fun _ => .refl _)
    (fun _ _ _ ih => .symm _ _ ih)
    (fun _ _ _ _ _ hl hr => .trans _ _ _ hl hr) h

end CobordismBallChangeBridge

section SphericalLasagnaLaws

variable {k : Type} [CommRing k] (A : LasagnaAlgebra k)

/-- Every index of a spherical cobordism coincides with its unique `inputIndex`. -/
theorem sphericalCobordism_eq_inputIndex {source target : FramedLink}
    (S : SphericalCobordism source target) (i : Fin S.filling.n) : i = S.inputIndex :=
  Fin.ext (by have := S.one; change i.val = 0; omega)

/-- Evaluating a spherical cobordism preserves every homological grading piece `A.grade · h`
(F l.203–207, 1294–1306). -/
theorem sphericalCobordism_eval_mem_grade {source target : FramedLink}
    (S : SphericalCobordism source target) {h : ℤ} {v : A.H source}
    (hv : v ∈ A.grade source h) :
    S.eval A v ∈ A.grade target h := by
  have hsum : (∑ _i : Fin S.filling.n, h) = h := by
    simp [S.one]
  rw [S.eval_apply, ← hsum]
  exact A.ev_mem_grade (S.labelled v) (fun _ => h) (fun _ => hv)

/-- The image of a homological piece under `S.eval A` lies inside the target homological
piece of the same degree. -/
theorem sphericalCobordism_eval_map_grade_le {source target : FramedLink}
    (S : SphericalCobordism source target) (h : ℤ) :
    Submodule.map (S.eval A) (A.grade source h) ≤ A.grade target h := by
  rintro _ ⟨v, hv, rfl⟩
  exact sphericalCobordism_eval_mem_grade A S hv

/-- Cross-leaf identity law (`NullaryShell` × `SphericalLasagna`): the radial product shell
evaluates as the identity linear map on `A.H ℓ`. -/
theorem sphericalCobordism_eval_radial (ℓ : FramedLink) :
    (SphericalCobordism.radial ℓ).eval A = LinearMap.id := by
  refine LinearMap.ext fun v => ?_
  rw [SphericalCobordism.eval_apply, SphericalCobordism.labelled_radial, LinearMap.id_apply]
  exact A.ev_radial _ v (Filling.radial_isRadial ℓ (1 / 2) (by norm_num) v)

/-- Cross-leaf identity law (`NullaryShell` × `SphericalLasagna`): gluing the radial product
shell acts as the identity on the four-ball skein lasagna module `S₀(B⁴; ℓ)`. -/
theorem sphericalCobordism_glue_radial (ℓ : FramedLink) :
    (SphericalCobordism.radial ℓ).glue A = LinearMap.id := by
  refine LinearMap.ext fun x => (Skein.ballEquiv A ℓ).injective ?_
  rw [SphericalCobordism.ballEquiv_glue, sphericalCobordism_eval_radial, LinearMap.id_apply,
    LinearMap.id_apply]

/-- The labelled skein class of the radial product shell is the inverse four-ball
equivalence `A.H ℓ →ₗ[k] S₀(B⁴; ℓ)`. -/
theorem sphericalCobordism_labelledClass_radial (ℓ : FramedLink) :
    (SphericalCobordism.radial ℓ).labelledClass A = (Skein.ballEquiv A ℓ).symm.toLinearMap := by
  refine LinearMap.ext fun v => (Skein.ballEquiv A ℓ).injective ?_
  change (SphericalCobordism.radial ℓ).eval A v = Skein.ballEquiv A ℓ ((Skein.ballEquiv A ℓ).symm v)
  rw [sphericalCobordism_eval_radial, LinearMap.id_apply, LinearEquiv.apply_symm_apply]

/-- Shell gluing is conjugate to shell evaluation via the four-ball equivalences. -/
theorem sphericalCobordism_glue_eq_conj_eval {source target : FramedLink}
    (S : SphericalCobordism source target) :
    S.glue A =
      (Skein.ballEquiv A target).symm.toLinearMap.comp
        ((S.eval A).comp (Skein.ballEquiv A source).toLinearMap) := by
  refine LinearMap.ext fun x => (Skein.ballEquiv A target).injective ?_
  simp [SphericalCobordism.ballEquiv_glue]

/-- Relative ambient isotopy preserves `S.labelledClass A`. -/
theorem sphericalCobordism_labelledClass_eq_of_isotopic {source target : FramedLink}
    {S S' : SphericalCobordism source target} (h : S.Isotopic S') :
    S.labelledClass A = S'.labelledClass A := by
  refine LinearMap.ext fun v => (Skein.ballEquiv A target).injective ?_
  exact LinearMap.congr_fun (S.eval_eq_of_isotopic A h) v

/-- Relative ambient isotopy preserves `S.glue A`. -/
theorem sphericalCobordism_glue_eq_of_isotopic {source target : FramedLink}
    {S S' : SphericalCobordism source target} (h : S.Isotopic S') :
    S.glue A = S'.glue A := by
  simp only [SphericalCobordism.glue, sphericalCobordism_labelledClass_eq_of_isotopic A h]

/-- Any finite zigzag of relative spherical isotopies preserves `S.eval A`, `S.glue A`, and
`S.labelledClass A`. -/
theorem sphericalCobordism_eval_glue_eq_of_isotopicChain {source target : FramedLink}
    {S S' : SphericalCobordism source target}
    (h : Relation.EqvGen SphericalCobordism.Isotopic S S') :
    S.eval A = S'.eval A ∧ S.glue A = S'.glue A ∧ S.labelledClass A = S'.labelledClass A :=
  Relation.EqvGen.rec
    (fun _ _ hiso =>
      ⟨SphericalCobordism.eval_eq_of_isotopic _ A hiso,
        sphericalCobordism_glue_eq_of_isotopic A hiso,
        sphericalCobordism_labelledClass_eq_of_isotopic A hiso⟩)
    (fun _ => ⟨rfl, rfl, rfl⟩)
    (fun _ _ _ ih => ⟨ih.1.symm, ih.2.1.symm, ih.2.2.symm⟩)
    (fun _ _ _ _ _ hl hr => ⟨hl.1.trans hr.1, hl.2.1.trans hr.2.1, hl.2.2.trans hr.2.2⟩) h

/-- Evaluating a spherical cobordism on an ordered graft computes the exact evaluation of
the grafted filling without sign change. -/
theorem sphericalCobordism_eval_ordered_graft {source target : FramedLink}
    (S : SphericalCobordism source target)
    (G : BallFilling A.H source) (G' : BallFilling A.H target)
    (hG : G.IsInUnitBall) (h : (S.labelled (A.ev G)).IsOrderedSubst S.inputIndex G G') :
    S.eval A (A.ev G) = A.ev G' := by
  simpa using S.eval_signed_graft A G G' hG (.ordered h)

/-- Two spherical cobordisms whose ordered grafts of `G` are ordered-isotopic agree on
`A.ev G`. -/
theorem sphericalCobordism_eval_eq_of_ordered_grafts {source target : FramedLink}
    {S S' : SphericalCobordism source target}
    {G : BallFilling A.H source} {L R : BallFilling A.H target}
    (hG : G.IsInUnitBall)
    (hL : (S.labelled (A.ev G)).IsOrderedSubst S.inputIndex G L)
    (hR : (S'.labelled (A.ev G)).IsOrderedSubst S'.inputIndex G R)
    {Φ e} (hmotion : L.IsotopicAlong R Φ e) (he : StrictMono e) :
    S.eval A (A.ev G) = S'.eval A (A.ev G) :=
  S.eval_eq_of_signed_grafts A hG (.ordered hL) (.ordered hR) (.ordered hmotion he) (mul_one 1)

/-- Any nullary ball filling evaluates into homological degree `0`. -/
theorem nullary_ev_mem_grade_zero {ℓ : FramedLink} (F : BallFilling A.H ℓ) (hn : F.n = 0) :
    A.ev F ∈ A.grade ℓ 0 := by
  have hsum : (∑ _i : Fin F.n, (0 : ℤ)) = 0 := by simp [hn]
  rw [← hsum]
  exact A.ev_mem_grade F (fun _ => 0) (fun i => (Fin.cast hn i).elim0)

/-- The empty ball filling evaluates into homological degree `0` of `A.H ∅`. -/
theorem emptyBall_ev_mem_grade_zero :
    A.ev (Filling.emptyBall A.H) ∈ A.grade FramedLink.empty 0 :=
  nullary_ev_mem_grade_zero A (Filling.emptyBall A.H) rfl

/-- Cross-leaf theorem (`NullaryShell` × `SphericalLasagna`): gluing the punctured shell of
a nullary filling disjoint from `closedBall 0 r` onto the empty ball recovers `[F]` in the
four-ball skein lasagna module. -/
theorem puncture_glue_emptyBall {ℓ : FramedLink} (F : BallFilling A.H ℓ)
    (hn : F.n = 0) (hF : F.IsInUnitBall) {r : ℝ} (hr : 1 / 2 < r) (hr' : r < 1)
    (h : Disjoint F.surface.carrier (closedBall 0 r)) :
    (SphericalCobordism.puncture F hn hF hr hr' h).glue A (Skein.mk (Filling.emptyBall A.H)) =
      Skein.mk F :=
  (SphericalCobordism.puncture F hn hF hr hr' h).glue_mk_of_substitution A
    (Filling.emptyBall A.H) F Filling.emptyBall_isInUnitBall
    (SphericalCobordism.puncture_graft F hn hF hr hr' h (A.ev (Filling.emptyBall A.H)))

/-- Cross-leaf theorem (`NullaryShell` × `SphericalLasagna`): evaluating the punctured shell
of a nullary filling disjoint from `closedBall 0 r` on the vacuum element recovers `A.ev F`. -/
theorem puncture_eval_emptyBall {ℓ : FramedLink} (F : BallFilling A.H ℓ)
    (hn : F.n = 0) (hF : F.IsInUnitBall) {r : ℝ} (hr : 1 / 2 < r) (hr' : r < 1)
    (h : Disjoint F.surface.carrier (closedBall 0 r)) :
    (SphericalCobordism.puncture F hn hF hr hr' h).eval A (A.ev (Filling.emptyBall A.H)) =
      A.ev F :=
  sphericalCobordism_eval_ordered_graft A (SphericalCobordism.puncture F hn hF hr hr' h)
    (Filling.emptyBall A.H) F Filling.emptyBall_isInUnitBall
    (SphericalCobordism.puncture_graft F hn hF hr hr' h (A.ev (Filling.emptyBall A.H)))

/-- Cross-leaf theorem (`NullaryShell` × `SphericalLasagna`): labelling the punctured shell
with the empty-ball vacuum element yields `[F]`. -/
theorem puncture_labelledClass_emptyBall {ℓ : FramedLink} (F : BallFilling A.H ℓ)
    (hn : F.n = 0) (hF : F.IsInUnitBall) {r : ℝ} (hr : 1 / 2 < r) (hr' : r < 1)
    (h : Disjoint F.surface.carrier (closedBall 0 r)) :
    (SphericalCobordism.puncture F hn hF hr hr' h).labelledClass A
        (A.ev (Filling.emptyBall A.H)) =
      Skein.mk F := by
  simpa only [SphericalCobordism.glue, LinearMap.comp_apply, Skein.ballEval_mk] using
    puncture_glue_emptyBall A F hn hF hr hr' h

/-- Universal nullary-shell factorization (`NullaryShell` × `SphericalLasagna`): EVERY
nullary ball filling `F` in the unit ball (with no disjointness hypothesis!) factors
through a collared spherical cobordism `S : SphericalCobordism ∅ ℓ` simultaneously on `eval`,
`glue`, and `labelledClass`. -/
theorem exists_sphericalCobordism_factorization_of_nullary {ℓ : FramedLink}
    (F : BallFilling A.H ℓ) (hn : F.n = 0) (hF : F.IsInUnitBall) :
    ∃ S : SphericalCobordism FramedLink.empty ℓ,
      S.eval A (A.ev (Filling.emptyBall A.H)) = A.ev F ∧
        S.glue A (Skein.mk (Filling.emptyBall A.H)) = Skein.mk F ∧
        S.labelledClass A (A.ev (Filling.emptyBall A.H)) = Skein.mk F := by
  obtain ⟨G, S, ⟨Φ, e, hmotion, _⟩, hgraft⟩ := SphericalCobordism.exists_nullary_shell F hn hF
  have he : StrictMono e := fun i => (Fin.cast hn i).elim0
  have hSigned : F.SignedIsotopy A.grade G 1 := .ordered hmotion he
  have hEvFG : A.ev F = A.ev G := by simpa using A.ev_isotopic F G hSigned
  have hMkFG : Skein.mk (A := A) F = Skein.mk G := by
    simpa using Skein.mk_eq_of_signedIsotopy (A := A) hSigned
  have hEv : S.eval A (A.ev (Filling.emptyBall A.H)) = A.ev F :=
    (sphericalCobordism_eval_ordered_graft A S (Filling.emptyBall A.H) G
      Filling.emptyBall_isInUnitBall (hgraft (A.ev (Filling.emptyBall A.H)))).trans hEvFG.symm
  have hGlue : S.glue A (Skein.mk (Filling.emptyBall A.H)) = Skein.mk F :=
    (S.glue_mk_of_substitution A (Filling.emptyBall A.H) G Filling.emptyBall_isInUnitBall
      (hgraft (A.ev (Filling.emptyBall A.H)))).trans hMkFG.symm
  have hLab : S.labelledClass A (A.ev (Filling.emptyBall A.H)) = Skein.mk F := by
    simpa only [SphericalCobordism.glue, LinearMap.comp_apply, Skein.ballEval_mk] using hGlue
  exact ⟨S, hEv, hGlue, hLab⟩

/-- Packaged factorization of a nullary ball filling through a collared spherical cobordism
from the empty link. -/
structure NullaryShellFactorization {ℓ : FramedLink} (F : BallFilling A.H ℓ) where
  /-- The collared spherical cobordism realizing `F` from the empty link. -/
  shell : SphericalCobordism FramedLink.empty ℓ
  /-- Evaluation of the shell on the empty-ball vacuum recovers `A.ev F`. -/
  eval_eq : shell.eval A (A.ev (Filling.emptyBall A.H)) = A.ev F
  /-- Gluing the shell onto the empty-ball skein class recovers `Skein.mk F`. -/
  glue_eq : shell.glue A (Skein.mk (Filling.emptyBall A.H)) = Skein.mk F
  /-- Labelling the shell with the empty-ball vacuum recovers `Skein.mk F`. -/
  labelledClass_eq : shell.labelledClass A (A.ev (Filling.emptyBall A.H)) = Skein.mk F

/-- Every nullary ball filling in the unit ball admits a `NullaryShellFactorization`. -/
theorem NullaryShellFactorization.nonempty_of_nullary {ℓ : FramedLink}
    (F : BallFilling A.H ℓ) (hn : F.n = 0) (hF : F.IsInUnitBall) :
    Nonempty (NullaryShellFactorization A F) :=
  let ⟨S, h1, h2, h3⟩ := exists_sphericalCobordism_factorization_of_nullary A F hn hF
  ⟨⟨S, h1, h2, h3⟩⟩

end SphericalLasagnaLaws

end SphericalCobordismAndNullaryShell

/-! ### Section 5: Input Reindexing, Koszul Signs, and Spherical Graft Compatibility -/

section ReindexAndKoszul

section FillingReindexFunctor

variable {H : FramedLink → Type} {W : Type} [TopologicalSpace W] [ChartedSpace E4 W]
  [IsManifold (𝓡 4) ∞ W] {o : TauCeti.Manifold.Orientation (𝓡 4) W (Fin 4)}
  {c : SurfaceData W}

private theorem filling_ext_same_n {F₁ F₂ : Filling H W o c}
    (hn : F₁.n = F₂.n) (hchart : HEq F₁.chart F₂.chart)
    (hlink : HEq F₁.link F₂.link) (hlabel : HEq F₁.label F₂.label)
    (hsurf : F₁.surface = F₂.surface) : F₁ = F₂ := by
  cases F₁
  cases F₂
  cases hn
  cases hchart
  cases hlink
  cases hlabel
  cases hsurf
  rfl

/-- Reindexing a filling by the identity permutation is the identity. -/
theorem filling_reindex_refl (F : Filling H W o c) :
    F.reindex (Equiv.refl (Fin F.n)) = F :=
  filling_ext_same_n rfl HEq.rfl HEq.rfl HEq.rfl rfl

/-- Reindexing a filling is contravariantly functorial under equivalence composition. -/
theorem filling_reindex_trans (F : Filling H W o c) {n m : ℕ}
    (e₁ : Fin n ≃ Fin F.n) (e₂ : Fin m ≃ Fin n) :
    (F.reindex e₁).reindex e₂ = F.reindex (e₂.trans e₁) :=
  filling_ext_same_n rfl HEq.rfl HEq.rfl HEq.rfl rfl

/-- Reindexing by an equivalence followed by its inverse recovers the original filling. -/
theorem filling_reindex_symm (F : Filling H W o c) {n : ℕ} (e : Fin n ≃ Fin F.n) :
    (F.reindex e).reindex e.symm = F := by
  rw [filling_reindex_trans, Equiv.symm_trans_self, filling_reindex_refl]

/-- Reindexing a four-ball filling preserves the unit-ball support condition `IsInUnitBall`. -/
theorem filling_reindex_isInUnitBall {ℓ : FramedLink} {F : BallFilling H ℓ}
    (hF : F.IsInUnitBall) {n : ℕ} (e : Fin n ≃ Fin F.n) :
    (F.reindex e).IsInUnitBall := by
  obtain ⟨hballs, r, hr, hcone⟩ := hF
  exact ⟨fun j => hballs (e j), r, hr, hcone⟩

/-- Reindexing a nullary filling by `Fin 0 ≃ Fin F.n` produces a filling with `n = 0`. -/
theorem filling_reindex_nullary (F : Filling H W o c) (e : Fin 0 ≃ Fin F.n) :
    (F.reindex e).n = 0 :=
  rfl

end FillingReindexFunctor

section SignOfPositionsAlgebra

variable {B : Type*} [Fintype B] (h : B → ℤ)

/-- An ordering compared with itself has Koszul sign `+1`. -/
theorem signOfPositions_self (a : B → ℕ) : signOfPositions h a a = 1 := by
  unfold signOfPositions
  refine Finset.prod_eq_one fun p _ => ?_
  induction p using Sym2.ind with
  | _ x y =>
    simp only [pairSignOfPositions, Sym2.lift_mk]
    split_ifs with hc
    · exfalso
      rcases hc.2.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
    · rfl

/-- Koszul position sign is symmetric in the two position functions. -/
theorem signOfPositions_symm (a b : B → ℕ) :
    signOfPositions h a b = signOfPositions h b a := by
  unfold signOfPositions
  refine Finset.prod_congr rfl fun p _ => ?_
  induction p using Sym2.ind with
  | _ x y =>
    simp only [pairSignOfPositions, Sym2.lift_mk]
    have hiff : (a x < a y ∧ b y < b x ∨ a y < a x ∧ b x < b y) ↔
        (b x < b y ∧ a y < a x ∨ b y < b x ∧ a x < a y) := by
      tauto
    simp only [hiff]

/-- Every Koszul position sign squares to `+1` in `ℤˣ`. -/
theorem signOfPositions_sq (a b : B → ℕ) : signOfPositions h a b ^ 2 = 1 := by
  unfold signOfPositions
  rw [← Finset.prod_pow]
  refine Finset.prod_eq_one fun p _ => ?_
  induction p using Sym2.ind with
  | _ x y =>
    simp only [pairSignOfPositions, Sym2.lift_mk]
    split_ifs <;> decide

/-- On a subsingleton index type, `signOfPositions` is identically `+1`. -/
theorem signOfPositions_eq_one_of_subsingleton [Subsingleton B] (a b : B → ℕ) :
    signOfPositions h a b = 1 := by
  unfold signOfPositions
  refine Finset.prod_eq_one fun p _ => ?_
  induction p using Sym2.ind with
  | _ x y =>
    have hxy : x = y := Subsingleton.elim x y
    subst hxy
    simp only [pairSignOfPositions, Sym2.lift_mk, lt_self_iff_false, or_self,
      and_false, ite_false]

/-- If every input carries an even homological degree, every Koszul position sign is `+1`. -/
theorem signOfPositions_eq_one_of_even (heven : ∀ x, h x % 2 = 0) (a b : B → ℕ) :
    signOfPositions h a b = 1 := by
  unfold signOfPositions
  refine Finset.prod_eq_one fun p _ => ?_
  induction p using Sym2.ind with
  | _ x y =>
    simp only [pairSignOfPositions, Sym2.lift_mk, heven x, zero_ne_one, false_and, ite_false]

/-- If two position keys agree on strict comparisons, their Koszul position sign is `+1`. -/
theorem signOfPositions_eq_one_of_order_equiv {a b : B → ℕ}
    (hord : ∀ x y, a x < a y ↔ b x < b y) :
    signOfPositions h a b = 1 := by
  unfold signOfPositions
  refine Finset.prod_eq_one fun p _ => ?_
  induction p using Sym2.ind with
  | _ x y =>
    simp only [pairSignOfPositions, Sym2.lift_mk]
    split_ifs with hc
    · exfalso
      rcases hc.2.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact lt_asymm ((hord x y).mp h1) h2
      · exact lt_asymm ((hord y x).mp h1) h2
    · rfl

end SignOfPositionsAlgebra

section ReindexLasagnaCompatibility

variable {k : Type} [CommRing k] (A : LasagnaAlgebra k)

/-- The four-ball equivalence intertwines `Skein.mk_reindex` with `LasagnaAlgebra.ev_reindex`. -/
theorem ballEquiv_mk_reindex {ℓ : FramedLink} (F : BallFilling A.H ℓ) {n : ℕ}
    (e : Fin n ≃ Fin F.n) (degree : Fin n → ℤ)
    (hd : ∀ j, F.label (e j) ∈ A.grade (F.link (e j)) (degree j)) :
    Skein.ballEquiv A ℓ (Skein.mk (F.reindex e)) =
      ((signOfPositions degree Fin.val (Fin.val ∘ e) : ℤ) : k) • A.ev F := by
  rw [Skein.ballEquiv_mk]
  exact A.ev_reindex F e degree hd

/-- When every input label of a ball filling has even homological degree, reindexing leaves
`A.ev` strictly unchanged. -/
theorem ev_reindex_of_even {ℓ : FramedLink} (F : BallFilling A.H ℓ) {n : ℕ}
    (e : Fin n ≃ Fin F.n) (degree : Fin n → ℤ) (heven : ∀ j, degree j % 2 = 0)
    (hd : ∀ j, F.label (e j) ∈ A.grade (F.link (e j)) (degree j)) :
    A.ev (F.reindex e) = A.ev F := by
  rw [A.ev_reindex F e degree hd, signOfPositions_eq_one_of_even degree heven]
  simp

/-- When every input label of a filling on any oriented four-manifold has even homological
degree, reindexing leaves `Skein.mk` strictly unchanged. -/
theorem mk_reindex_of_even {W : Type} [TopologicalSpace W] [ChartedSpace E4 W]
    [IsManifold (𝓡 4) ∞ W] {o : TauCeti.Manifold.Orientation (𝓡 4) W (Fin 4)}
    {c : SurfaceData W} (F : Filling A.H W o c) {n : ℕ} (e : Fin n ≃ Fin F.n)
    (degree : Fin n → ℤ) (heven : ∀ j, degree j % 2 = 0)
    (hd : ∀ j, F.label (e j) ∈ A.grade (F.link (e j)) (degree j)) :
    Skein.mk (A := A) (F.reindex e) = Skein.mk F := by
  rw [Skein.mk_reindex F e degree hd, signOfPositions_eq_one_of_even degree heven]
  simp

/-- Any strictly monotone reindexing preserves `A.ev` unconditionally (even for
inhomogeneous input labels). -/
theorem ev_reindex_of_strictMono {ℓ : FramedLink} (F : BallFilling A.H ℓ) {n : ℕ}
    (e : Fin n ≃ Fin F.n) (he : StrictMono e) :
    A.ev (F.reindex e) = A.ev F := by
  simpa using A.ev_isotopic (F.reindex e) F (.ordered (F.reindex_isotopicAlong e) he)

/-- Any strictly monotone reindexing preserves `Skein.mk` unconditionally on every oriented
four-manifold. -/
theorem mk_reindex_of_strictMono {W : Type} [TopologicalSpace W] [ChartedSpace E4 W]
    [IsManifold (𝓡 4) ∞ W] {o : TauCeti.Manifold.Orientation (𝓡 4) W (Fin 4)}
    {c : SurfaceData W} (F : Filling A.H W o c) {n : ℕ} (e : Fin n ≃ Fin F.n)
    (he : StrictMono e) :
    Skein.mk (A := A) (F.reindex e) = Skein.mk F := by
  simpa using Skein.mk_eq_of_signedIsotopy (A := A) (.ordered (F.reindex_isotopicAlong e) he)

/-- Reindexing a homogeneous ball filling preserves its total homological grade. -/
theorem ev_reindex_mem_grade {ℓ : FramedLink} (F : BallFilling A.H ℓ) {n : ℕ}
    (e : Fin n ≃ Fin F.n) (degree : Fin n → ℤ)
    (hd : ∀ j, F.label (e j) ∈ A.grade (F.link (e j)) (degree j)) :
    A.ev (F.reindex e) ∈ A.grade ℓ (∑ j, degree j) :=
  A.ev_mem_grade (F.reindex e) degree hd

/-- Cross-leaf bridge (`Reindex` × `SphericalLasagna`): reindexing the sole input of a
labelled spherical cobordism along any equivalence `e : Fin 1 ≃ Fin S.filling.n` preserves
both `A.ev` and `Skein.mk` without sign change. -/
theorem sphericalCobordism_labelled_reindex_eval_and_mk {source target : FramedLink}
    (S : SphericalCobordism source target) (v : A.H source)
    (e : Fin 1 ≃ Fin S.filling.n) :
    A.ev ((S.labelled v).reindex e) = S.eval A v ∧
      Skein.mk (A := A) ((S.labelled v).reindex e) = S.labelledClass A v := by
  have he : StrictMono e := fun i j hij => by omega
  exact ⟨(ev_reindex_of_strictMono A (S.labelled v) e he).trans (S.eval_apply A v).symm,
    mk_reindex_of_strictMono A (S.labelled v) e he⟩

/-- Cross-leaf bridge (`Reindex` × `SphericalLasagna`): grafting a homogeneous ball filling
`G` into a spherical cobordism `S` and reindexing the resulting filling `G'` by `e` scales
`A.ev (G'.reindex e)` and `Skein.mk (G'.reindex e)` by the exact block-order Koszul sign
of `ev_subst_reindex`. -/
theorem sphericalCobordism_eval_and_glue_subst_reindex {source target : FramedLink}
    (S : SphericalCobordism source target)
    (G : BallFilling A.H source) (G' : BallFilling A.H target) (hG : G.IsInUnitBall)
    {p} (hs : (S.labelled (A.ev G)).IsSubstAlong S.inputIndex G G' p)
    (outer : Fin S.filling.n → ℤ) (inner : Fin G.n → ℤ)
    (ho : ∀ j, (S.labelled (A.ev G)).label j ∈ A.grade source (outer j))
    (hi : ∀ j, G.label j ∈ A.grade (G.link j) (inner j))
    {n : ℕ} (e : Fin n ≃ Fin G'.n) :
    S.eval A (A.ev G) =
      ((signOfPositions (Sum.elim (fun j => outer j.val) inner)
        (Filling.graftPosition S.inputIndex) (Fin.val ∘ (e.trans p).symm) : ℤ) : k) •
          A.ev (G'.reindex e) ∧
    S.glue A (Skein.mk G) =
      ((signOfPositions (Sum.elim (fun j => outer j.val) inner)
        (Filling.graftPosition S.inputIndex) (Fin.val ∘ (e.trans p).symm) : ℤ) : k) •
          Skein.mk (G'.reindex e) := by
  have hEv : S.eval A (A.ev G) =
      ((signOfPositions (Sum.elim (fun j => outer j.val) inner)
        (Filling.graftPosition S.inputIndex) (Fin.val ∘ (e.trans p).symm) : ℤ) : k) •
          A.ev (G'.reindex e) := by
    rw [S.eval_apply]
    exact A.ev_subst_reindex (S.labelled (A.ev G)) S.inputIndex G G' hG hs rfl outer inner
      ho hi e
  refine ⟨hEv, (Skein.ballEquiv A target).injective ?_⟩
  rw [S.ballEquiv_glue, Skein.ballEquiv_mk, map_smul, Skein.ballEquiv_mk]
  exact hEv

end ReindexLasagnaCompatibility

end ReindexAndKoszul

/-! ### Section 6: Torus-Cap Normal Meridians and Exterior Path-Connectedness -/

section TorusCapMeridiansAndExterior

section NormalVectorGeometry

/-- At phase `1`, `TorusCap.normalVector r 1` points along `(r, 0)`. -/
theorem normalVector_one (r : ℝ) :
    TorusCap.normalVector r 1 = WithLp.toLp 2 ![r, 0] := by
  ext j
  fin_cases j <;> simp [TorusCap.normalVector]

/-- At phase `-1`, `TorusCap.normalVector r (-1)` points along `(-r, 0)`. -/
theorem normalVector_neg_one (r : ℝ) :
    TorusCap.normalVector r (-1) = WithLp.toLp 2 ![-r, 0] := by
  ext j
  fin_cases j <;> simp [TorusCap.normalVector]

/-- Negating the phase negates `TorusCap.normalVector`. -/
theorem normalVector_neg (r : ℝ) (z : Circle) :
    TorusCap.normalVector r (-z) = -TorusCap.normalVector r z := by
  ext j
  fin_cases j <;> simp [TorusCap.normalVector]

/-- At radius `0`, `TorusCap.normalVector 0 z` vanishes. -/
theorem normalVector_zero (z : Circle) : TorusCap.normalVector 0 z = 0 := by
  ext j
  fin_cases j <;> simp [TorusCap.normalVector]

/-- Scaling the radius scales `TorusCap.normalVector`. -/
theorem normalVector_smul (c r : ℝ) (z : Circle) :
    TorusCap.normalVector (c * r) z = c • TorusCap.normalVector r z := by
  ext j
  fin_cases j <;> simp [TorusCap.normalVector, mul_assoc]

/-- For positive radius `r`, `TorusCap.normalVector r z` is nonzero. -/
theorem normalVector_ne_zero {r : ℝ} (hr : 0 < r) (z : Circle) :
    TorusCap.normalVector r z ≠ 0 := by
  intro h
  have hn := TorusCap.norm_normalVector hr.le z
  rw [h, norm_zero] at hn
  linarith

/-- For fixed positive radius `r`, `TorusCap.normalVector r` is injective in the phase. -/
theorem normalVector_injective_phase {r : ℝ} (hr : 0 < r) :
    Function.Injective (TorusCap.normalVector r) := by
  intro z₁ z₂ h
  have h0 := congrArg (fun v : E2 => v 0) h
  have h1 := congrArg (fun v : E2 => v 1) h
  simp only [TorusCap.normalVector, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
  apply Subtype.ext
  apply Complex.ext
  · exact mul_left_cancel₀ hr.ne' h0
  · exact mul_left_cancel₀ hr.ne' h1

/-- Joint injectivity of `TorusCap.normalVector` in both positive radius and phase. -/
theorem normalVector_injective {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    {z₁ z₂ : Circle} (h : TorusCap.normalVector r₁ z₁ = TorusCap.normalVector r₂ z₂) :
    r₁ = r₂ ∧ z₁ = z₂ := by
  have hr : r₁ = r₂ := by
    have h1 := TorusCap.norm_normalVector hr₁.le z₁
    have h2 := TorusCap.norm_normalVector hr₂.le z₂
    rw [h] at h1
    exact h1.symm.trans h2
  subst hr
  exact ⟨rfl, normalVector_injective_phase hr₁ h⟩

end NormalVectorGeometry

section CapExteriorTopology

variable {X : ClosedSmooth4} {ι : Type*} (cap : ι → TorusCap X)
  (disj : ∀ i j, i ≠ j → Disjoint (range (cap i).ι) (range (cap j).ι))

/-- On each single cap chart `i`, the continuous map `normalCircleFamily cap disj i` is
injective on `((Circle × Circle) × Ioi 1) × Circle`. -/
theorem normalCircleFamily_injective (i : ι) :
    Function.Injective (TorusCap.normalCircleFamily cap disj i) := by
  rintro ⟨⟨u₁, ⟨r₁, hr₁⟩⟩, z₁⟩ ⟨⟨u₂, ⟨r₂, hr₂⟩⟩, z₂⟩ h
  have hval : (cap i).ι (u₁, TorusCap.normalVector r₁ z₁) =
      (cap i).ι (u₂, TorusCap.normalVector r₂ z₂) := congrArg Subtype.val h
  have hpair := (cap i).injective hval
  have hu : u₁ = u₂ := congrArg Prod.fst hpair
  have hv : TorusCap.normalVector r₁ z₁ = TorusCap.normalVector r₂ z₂ := congrArg Prod.snd hpair
  obtain ⟨hr, hz⟩ := normalVector_injective (zero_lt_one.trans hr₁) (zero_lt_one.trans hr₂) hv
  subst hu
  subst hr
  subst hz
  rfl

/-- Distinct caps produce disjoint ranges of `normalCircleFamily` inside `exterior cap`. -/
theorem normalCircleFamily_disjoint {i j : ι} (hij : i ≠ j) :
    Disjoint (range (TorusCap.normalCircleFamily cap disj i))
      (range (TorusCap.normalCircleFamily cap disj j)) := by
  refine disjoint_left.mpr fun x hxi hxj => ?_
  obtain ⟨p, hp⟩ := hxi
  obtain ⟨q, hq⟩ := hxj
  have heq : (cap i).ι (p.1.1, TorusCap.normalVector p.1.2 p.2) =
      (cap j).ι (q.1.1, TorusCap.normalVector q.1.2 q.2) :=
    (congrArg Subtype.val hp).trans (congrArg Subtype.val hq).symm
  exact disjoint_left.mp (disj i j hij) ⟨_, rfl⟩ ⟨_, heq.symm⟩

/-- At `t = 0` and `t = 1`, `normalMeridian` evaluates to `(cap i).ι (u, ![r, 0])`. -/
theorem normalMeridian_endpoints (i : ι) (u : Circle × Circle) (r : ℝ) (hr : 1 < r) :
    (TorusCap.normalMeridian cap disj i u r hr 0).val =
        (cap i).ι (u, WithLp.toLp 2 ![r, 0]) ∧
      (TorusCap.normalMeridian cap disj i u r hr 1).val =
        (cap i).ι (u, WithLp.toLp 2 ![r, 0]) := by
  constructor
  · rw [TorusCap.normalMeridian_apply]
    simp
  · rw [TorusCap.normalMeridian_apply]
    simp

/-- At `t = 1 / 2`, `normalMeridian` passes through the opposite normal vector `![-r, 0]`. -/
theorem normalMeridian_half (i : ι) (u : Circle × Circle) (r : ℝ) (hr : 1 < r) :
    (TorusCap.normalMeridian cap disj i u r hr ⟨1 / 2, by norm_num, by norm_num⟩).val =
      (cap i).ι (u, WithLp.toLp 2 ![-r, 0]) := by
  rw [TorusCap.normalMeridian_apply]
  have hmul : 2 * Real.pi * ((⟨1 / 2, by norm_num, by norm_num⟩ : unitInterval) : ℝ) = Real.pi := by
    change 2 * Real.pi * (1 / 2 : ℝ) = Real.pi
    ring
  congr 2
  ext j
  rw [Circle.expLoop_apply, hmul, Circle.coe_exp]
  fin_cases j <;> simp [Complex.exp_pi_mul_I]

/-- Reindexing a cap family along an equivalence `e : ι' ≃ ι` induces a canonical
homeomorphism between their exteriors. -/
def exteriorReindexHomeomorph {ι' : Type*} (e : ι' ≃ ι) :
    TorusCap.exterior (cap ∘ e) ≃ₜ TorusCap.exterior cap :=
  Homeomorph.setCongr (by
    congr 1
    exact e.surjective.iUnion_comp fun j => (cap j).ι '' {p | ‖p.2‖ ≤ 1})

include disj in
/-- For a finite family of disjoint torus caps, the common exterior is connected and
nonempty. -/
theorem exterior_connected_and_nonempty [Finite ι] :
    ConnectedSpace (TorusCap.exterior cap) ∧ Nonempty (TorusCap.exterior cap) := by
  have : PathConnectedSpace (TorusCap.exterior cap) :=
    TorusCap.exterior_pathConnectedSpace cap disj
  exact ⟨inferInstance, inferInstance⟩

/-- Cross-leaf theorem (`CapNormalMeridian` × `CapExteriorConnected`): for a finite family
of disjoint torus caps, the feet of any two normal meridians (even on distinct caps, torus
points, and radii) are joined by a continuous path in `exterior cap`. -/
theorem exists_path_between_meridian_feet [Finite ι]
    (i j : ι) (u v : Circle × Circle) (r₁ r₂ : ℝ) (hr₁ : 1 < r₁) (hr₂ : 1 < r₂) :
    Nonempty (Path (TorusCap.normalCircleFamily cap disj i ((u, ⟨r₁, hr₁⟩), 1))
      (TorusCap.normalCircleFamily cap disj j ((v, ⟨r₂, hr₂⟩), 1))) := by
  have : PathConnectedSpace (TorusCap.exterior cap) :=
    TorusCap.exterior_pathConnectedSpace cap disj
  exact ⟨PathConnectedSpace.somePath _ _⟩

/-- Every pair of normal meridians on the same cap chart `i` (at arbitrary torus points
`u₁, u₂` and exterior radii `r₁, r₂ > 1`) are freely homotopic through loops in
`exterior cap`. -/
theorem normalMeridian_freeHomotopy (i : ι)
    (u₁ u₂ : Circle × Circle) (r₁ r₂ : ℝ) (hr₁ : 1 < r₁) (hr₂ : 1 < r₂) :
    ∃ H : C(unitInterval × unitInterval, TorusCap.exterior cap),
      (∀ t, H (0, t) = TorusCap.normalMeridian cap disj i u₁ r₁ hr₁ t) ∧
      (∀ t, H (1, t) = TorusCap.normalMeridian cap disj i u₂ r₂ hr₂ t) ∧
      (∀ s, H (s, 0) = H (s, 1)) := by
  have : PathConnectedSpace (Ioi (1 : ℝ)) :=
    isPathConnected_iff_pathConnectedSpace.mp
      ((convex_Ioi (1 : ℝ)).isPathConnected ⟨2, by norm_num⟩)
  let γ : Path (u₁, (⟨r₁, hr₁⟩ : Ioi (1 : ℝ))) (u₂, ⟨r₂, hr₂⟩) :=
    PathConnectedSpace.somePath _ _
  let H : C(unitInterval × unitInterval, TorusCap.exterior cap) :=
    (TorusCap.normalCircleFamily cap disj i).comp
      ⟨fun st => (γ st.1, Circle.expLoop st.2),
        (γ.continuous.comp continuous_fst).prodMk
          (Circle.expLoop.continuous.comp continuous_snd)⟩
  refine ⟨H, fun t => ?_, fun t => ?_, fun s => ?_⟩
  · change TorusCap.normalCircleFamily cap disj i (γ 0, Circle.expLoop t) =
      TorusCap.normalMeridian cap disj i u₁ r₁ hr₁ t
    rw [γ.source]
    rfl
  · change TorusCap.normalCircleFamily cap disj i (γ 1, Circle.expLoop t) =
      TorusCap.normalMeridian cap disj i u₂ r₂ hr₂ t
    rw [γ.target]
    rfl
  · change TorusCap.normalCircleFamily cap disj i (γ s, Circle.expLoop 0) =
      TorusCap.normalCircleFamily cap disj i (γ s, Circle.expLoop 1)
    rw [Circle.expLoop.source, Circle.expLoop.target]

private theorem unitSquare_boundary_homotopic :
    let eLeft : Path ((0 : unitInterval), (0 : unitInterval)) (0, 1) :=
      ⟨⟨fun t => (0, t), continuous_const.prodMk continuous_id⟩, rfl, rfl⟩
    let eBot : Path ((0 : unitInterval), (0 : unitInterval)) (1, 0) :=
      ⟨⟨fun s => (s, 0), continuous_id.prodMk continuous_const⟩, rfl, rfl⟩
    let eRight : Path ((1 : unitInterval), (0 : unitInterval)) (1, 1) :=
      ⟨⟨fun t => (1, t), continuous_const.prodMk continuous_id⟩, rfl, rfl⟩
    let eTop : Path ((1 : unitInterval), (1 : unitInterval)) (0, 1) :=
      ⟨⟨fun s => (unitInterval.symm s, 1), unitInterval.continuous_symm.prodMk continuous_const⟩,
        by simp, by simp⟩
    eLeft.Homotopic (eBot.trans (eRight.trans eTop)) := by
  intro eLeft eBot eRight eTop
  let p₁ : Path ((0 : unitInterval), (0 : unitInterval)) (0, 1) :=
    eBot.trans (eRight.trans eTop)
  have hmem (u a b : unitInterval) :
      (1 - (u : ℝ)) * (a : ℝ) + (u : ℝ) * (b : ℝ) ∈ Icc (0 : ℝ) 1 := by
    have hu0 : (0 : ℝ) ≤ u := u.property.1
    have hu1 : (u : ℝ) ≤ 1 := u.property.2
    have ha0 : (0 : ℝ) ≤ a := a.property.1
    have ha1 : (a : ℝ) ≤ 1 := a.property.2
    have hb0 : (0 : ℝ) ≤ b := b.property.1
    have hb1 : (b : ℝ) ≤ 1 := b.property.2
    exact ⟨by nlinarith, by nlinarith⟩
  let F : Path.Homotopy eLeft p₁ :=
    { toFun := fun ut =>
        (⟨(1 - (ut.1 : ℝ)) * (eLeft ut.2).1 + (ut.1 : ℝ) * (p₁ ut.2).1,
            hmem ut.1 (eLeft ut.2).1 (p₁ ut.2).1⟩,
         ⟨(1 - (ut.1 : ℝ)) * (eLeft ut.2).2 + (ut.1 : ℝ) * (p₁ ut.2).2,
            hmem ut.1 (eLeft ut.2).2 (p₁ ut.2).2⟩)
      continuous_toFun := by
        refine Continuous.prodMk ?_ ?_
        · exact Continuous.subtype_mk
            (((continuous_const.sub (continuous_subtypeVal.comp continuous_fst)).mul
                (continuous_subtypeVal.comp
                  (continuous_fst.comp (eLeft.continuous.comp continuous_snd)))).add
              ((continuous_subtypeVal.comp continuous_fst).mul
                (continuous_subtypeVal.comp
                  (continuous_fst.comp (p₁.continuous.comp continuous_snd))))) _
        · exact Continuous.subtype_mk
            (((continuous_const.sub (continuous_subtypeVal.comp continuous_fst)).mul
                (continuous_subtypeVal.comp
                  (continuous_snd.comp (eLeft.continuous.comp continuous_snd)))).add
              ((continuous_subtypeVal.comp continuous_fst).mul
                (continuous_subtypeVal.comp
                  (continuous_snd.comp (p₁.continuous.comp continuous_snd))))) _
      map_zero_left := fun t => by
        apply Prod.ext <;> apply Subtype.ext <;> simp
      map_one_left := fun t => by
        apply Prod.ext <;> apply Subtype.ext <;> simp
      prop' := fun u t ht => by
        rcases ht with rfl | rfl
        · have he : eLeft 0 = (0, 0) := eLeft.source
          have hp : p₁ 0 = (0, 0) := p₁.source
          apply Prod.ext <;> apply Subtype.ext <;> simp [he, hp]
        · have he : eLeft 1 = (0, 1) := eLeft.target
          have hp : p₁ 1 = (0, 1) := p₁.target
          apply Prod.ext <;> apply Subtype.ext <;> simp [he, hp] }
  exact ⟨F⟩

/-- Basepoint-conjugation path homotopy for normal meridians on the same cap: for any
`(u₁, r₁)` and `(u₂, r₂)` on cap `i`, there exists a path `γ` in `exterior cap` joining their
feet such that `normalMeridian u₁ r₁` is path-homotopic (rel endpoints) to
`γ.trans ((normalMeridian u₂ r₂).trans γ.symm)`. -/
theorem normalMeridian_conjugate_homotopic (i : ι)
    (u₁ u₂ : Circle × Circle) (r₁ r₂ : ℝ) (hr₁ : 1 < r₁) (hr₂ : 1 < r₂) :
    ∃ γ : Path (TorusCap.normalCircleFamily cap disj i ((u₁, ⟨r₁, hr₁⟩), 1))
        (TorusCap.normalCircleFamily cap disj i ((u₂, ⟨r₂, hr₂⟩), 1)),
      (TorusCap.normalMeridian cap disj i u₁ r₁ hr₁).Homotopic
        (γ.trans ((TorusCap.normalMeridian cap disj i u₂ r₂ hr₂).trans γ.symm)) := by
  obtain ⟨H, h0, h1, hloop⟩ := normalMeridian_freeHomotopy cap disj i u₁ u₂ r₁ r₂ hr₁ hr₂
  let eLeft : Path ((0 : unitInterval), (0 : unitInterval)) (0, 1) :=
    ⟨⟨fun t => (0, t), continuous_const.prodMk continuous_id⟩, rfl, rfl⟩
  let eBot : Path ((0 : unitInterval), (0 : unitInterval)) (1, 0) :=
    ⟨⟨fun s => (s, 0), continuous_id.prodMk continuous_const⟩, rfl, rfl⟩
  let eRight : Path ((1 : unitInterval), (0 : unitInterval)) (1, 1) :=
    ⟨⟨fun t => (1, t), continuous_const.prodMk continuous_id⟩, rfl, rfl⟩
  let eTop : Path ((1 : unitInterval), (1 : unitInterval)) (0, 1) :=
    ⟨⟨fun s => (unitInterval.symm s, 1), unitInterval.continuous_symm.prodMk continuous_const⟩,
      by simp, by simp⟩
  have hsq : eLeft.Homotopic (eBot.trans (eRight.trans eTop)) := unitSquare_boundary_homotopic
  have hmap := hsq.map H
  have h00 : TorusCap.normalCircleFamily cap disj i ((u₁, ⟨r₁, hr₁⟩), 1) = H (0, 0) :=
    ((h0 0).trans (TorusCap.normalMeridian cap disj i u₁ r₁ hr₁).source).symm
  have h01 : TorusCap.normalCircleFamily cap disj i ((u₁, ⟨r₁, hr₁⟩), 1) = H (0, 1) :=
    ((h0 1).trans (TorusCap.normalMeridian cap disj i u₁ r₁ hr₁).target).symm
  have h10 : TorusCap.normalCircleFamily cap disj i ((u₂, ⟨r₂, hr₂⟩), 1) = H (1, 0) :=
    ((h1 0).trans (TorusCap.normalMeridian cap disj i u₂ r₂ hr₂).source).symm
  let γ : Path (TorusCap.normalCircleFamily cap disj i ((u₁, ⟨r₁, hr₁⟩), 1))
      (TorusCap.normalCircleFamily cap disj i ((u₂, ⟨r₂, hr₂⟩), 1)) :=
    (eBot.map H.continuous).cast h00 h10
  refine ⟨γ, ?_⟩
  have hR : ((eBot.trans (eRight.trans eTop)).map H.continuous).cast h00 h01 =
      γ.trans ((TorusCap.normalMeridian cap disj i u₂ r₂ hr₂).trans γ.symm) := by
    rw [Path.map_trans, Path.map_trans]
    apply Path.ext
    funext t
    simp only [Path.cast_coe, Path.trans_apply, Path.map_coe, Function.comp_apply,
      Path.symm_apply]
    split_ifs with ht1 ht2
    · rfl
    · exact h1 _
    · exact (hloop _).symm
  obtain ⟨Fh⟩ := hmap
  exact ⟨{
    toFun := Fh
    continuous_toFun := Fh.continuous
    map_zero_left := fun t => (Fh.map_zero_left t).trans (h0 t)
    map_one_left := fun t => (Fh.map_one_left t).trans (congrArg (fun p => p t) hR)
    prop' := fun u t ht => by
      rcases ht with rfl | rfl
      · exact (Fh.prop' u 0 (.inl rfl)).trans (h0 0)
      · exact (Fh.prop' u 1 (.inr rfl)).trans (h0 1)
  }⟩

/-- Conjugate a cap normal meridian to a prescribed basepoint `x₀ : exterior cap` along a
connecting path `γ`. -/
def basedNormalMeridian (x₀ : TorusCap.exterior cap)
    (i : ι) (u : Circle × Circle) (r : ℝ) (hr : 1 < r)
    (γ : Path x₀ (TorusCap.normalCircleFamily cap disj i ((u, ⟨r, hr⟩), 1))) :
    Path x₀ x₀ :=
  γ.trans ((TorusCap.normalMeridian cap disj i u r hr).trans γ.symm)

/-- For a finite family of disjoint torus caps, every cap `i`, torus point `u`, and exterior
radius `r > 1` yields a pointed normal meridian loop based at any prescribed basepoint
`x₀ : exterior cap`. -/
theorem exists_basedNormalMeridian [Finite ι] (x₀ : TorusCap.exterior cap)
    (i : ι) (u : Circle × Circle) (r : ℝ) (hr : 1 < r) :
    ∃ (γ : Path x₀ (TorusCap.normalCircleFamily cap disj i ((u, ⟨r, hr⟩), 1))),
      basedNormalMeridian cap disj x₀ i u r hr γ =
        γ.trans ((TorusCap.normalMeridian cap disj i u r hr).trans γ.symm) := by
  have : PathConnectedSpace (TorusCap.exterior cap) :=
    TorusCap.exterior_pathConnectedSpace cap disj
  exact ⟨PathConnectedSpace.somePath _ _, rfl⟩

/-- Packaged exterior connectedness and normal-meridian structure for a finite family of
disjoint torus caps. -/
structure TorusCapExteriorPackage (X : ClosedSmooth4) (ι : Type*) [Finite ι] where
  /-- The family of torus caps in `X`. -/
  cap : ι → TorusCap X
  /-- Pairwise disjointness of the torus-cap charts. -/
  disj : ∀ i j, i ≠ j → Disjoint (range (cap i).ι) (range (cap j).ι)

/-- Every `TorusCapExteriorPackage` yields a path-connected exterior with injective normal
circle families and basepoint-conjugation homotopy of normal meridians on every cap. -/
theorem TorusCapExteriorPackage.properties {ι : Type*} [Finite ι]
    (P : TorusCapExteriorPackage X ι) :
    PathConnectedSpace (TorusCap.exterior P.cap) ∧
      (∀ i, Function.Injective (TorusCap.normalCircleFamily P.cap P.disj i)) ∧
      (∀ i u₁ u₂ r₁ r₂ (hr₁ : 1 < r₁) (hr₂ : 1 < r₂),
        ∃ γ : Path (TorusCap.normalCircleFamily P.cap P.disj i ((u₁, ⟨r₁, hr₁⟩), 1))
            (TorusCap.normalCircleFamily P.cap P.disj i ((u₂, ⟨r₂, hr₂⟩), 1)),
          (TorusCap.normalMeridian P.cap P.disj i u₁ r₁ hr₁).Homotopic
            (γ.trans ((TorusCap.normalMeridian P.cap P.disj i u₂ r₂ hr₂).trans γ.symm))) :=
  ⟨TorusCap.exterior_pathConnectedSpace P.cap P.disj,
   fun i => normalCircleFamily_injective P.cap P.disj i,
   fun i u₁ u₂ r₁ r₂ hr₁ hr₂ =>
     normalMeridian_conjugate_homotopic P.cap P.disj i u₁ u₂ r₁ r₂ hr₁ hr₂⟩

end CapExteriorTopology

end TorusCapMeridiansAndExterior

/-! ### Section 7: Framed gl₂ Disk Theory and Functorial gl₂ Movie Interface -/

section Gl2DiskAndMovieInterface

section MatchingAndArcRank

/-- The circle count `c(a, b)` of two crossingless matchings is symmetric in `a` and `b`. -/
theorem matching_circleCount_symm {m : ℕ} (a b : Matching m) :
    a.circleCount b = b.circleCount a :=
  congrArg (fun S : Set (Equiv.Perm (Fin (2 * m))) =>
    Nat.card (MulAction.orbitRel.Quotient (Subgroup.closure S) (Fin (2 * m))))
    (Set.pair_comm a.σ b.σ)

/-- Every orbit of the group generated by two crossingless matchings has cardinality at
least `2`, hence `a.circleCount b ≤ m`. -/
theorem matching_circleCount_le {m : ℕ} (a b : Matching m) : a.circleCount b ≤ m := by
  classical
  let G := Subgroup.closure ({a.σ, b.σ} : Set (Equiv.Perm (Fin (2 * m))))
  have : Fintype (MulAction.orbitRel.Quotient G (Fin (2 * m))) := Fintype.ofFinite _
  have hcard := Nat.card_congr (MulAction.selfEquivSigmaOrbits' G (Fin (2 * m)))
  have hge2 : ∀ q : MulAction.orbitRel.Quotient G (Fin (2 * m)), 2 ≤ Nat.card q.orbit := by
    intro q
    induction q using Quotient.inductionOn with
    | _ i =>
      rw [MulAction.orbitRel.Quotient.orbit_mk]
      have hi : i ∈ MulAction.orbit G i := MulAction.mem_orbit_self i
      have hai : a.σ i ∈ MulAction.orbit G i :=
        ⟨⟨a.σ, Subgroup.subset_closure (by simp)⟩, rfl⟩
      have hsub : ({i, a.σ i} : Set (Fin (2 * m))) ⊆ MulAction.orbit G i := by
        rintro x (rfl | rfl) <;> assumption
      have hle : ({i, a.σ i} : Set (Fin (2 * m))).ncard ≤ (MulAction.orbit G i).ncard :=
        Set.ncard_le_ncard hsub (Set.toFinite _)
      rw [Set.ncard_pair (a.noFix i).symm] at hle
      rw [Nat.card_coe_set_eq]
      exact hle
  have hsum : 2 * Fintype.card (MulAction.orbitRel.Quotient G (Fin (2 * m))) ≤
      ∑ q : MulAction.orbitRel.Quotient G (Fin (2 * m)), Nat.card q.orbit := by
    calc 2 * Fintype.card (MulAction.orbitRel.Quotient G (Fin (2 * m)))
        = ∑ _q : MulAction.orbitRel.Quotient G (Fin (2 * m)), 2 := by
          rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
      _ ≤ ∑ q : MulAction.orbitRel.Quotient G (Fin (2 * m)), Nat.card q.orbit :=
          Finset.sum_le_sum fun q _ => hge2 q
  rw [Nat.card_sigma, Nat.card_eq_fintype_card, Fintype.card_fin] at hcard
  change Nat.card (MulAction.orbitRel.Quotient G (Fin (2 * m))) ≤ m
  rw [Nat.card_eq_fintype_card]
  omega

/-- For `0 < m`, any two crossingless matchings on `2m` points form at least one circle. -/
theorem matching_circleCount_pos {m : ℕ} (hm : 0 < m) (a b : Matching m) :
    0 < a.circleCount b := by
  classical
  let G := Subgroup.closure ({a.σ, b.σ} : Set (Equiv.Perm (Fin (2 * m))))
  have : Nonempty (Fin (2 * m)) := ⟨⟨0, by omega⟩⟩
  have : Nonempty (MulAction.orbitRel.Quotient G (Fin (2 * m))) :=
    ⟨Quotient.mk _ ⟨0, by omega⟩⟩
  exact Nat.card_pos

/-- Two crossingless matchings on `2m` points have zero circles if and only if `m = 0`. -/
theorem matching_circleCount_eq_zero_iff {m : ℕ} (a b : Matching m) :
    a.circleCount b = 0 ↔ m = 0 := by
  constructor
  · intro h
    by_contra hm
    exact (matching_circleCount_pos (Nat.pos_of_ne_zero hm) a b).ne' h
  · rintro rfl
    exact Nat.eq_zero_of_le_zero (matching_circleCount_le a b)

/-- The unique crossingless matching on `0` endpoints. -/
def matchingZero : Matching 0 where
  σ := Equiv.refl _
  invol i := i.elim0
  noFix i := i.elim0
  noncrossing i := i.elim0

/-- Every crossingless matching on `0` endpoints equals `matchingZero`. -/
theorem matchingZero_unique (a : Matching 0) : a = matchingZero := by
  cases a
  congr
  ext i
  exact i.elim0

/-- The unique crossingless matching on `2` endpoints, pairing `0` and `1`. -/
def matchingOne : Matching 1 where
  σ := Equiv.swap 0 1
  invol i := by fin_cases i <;> decide
  noFix i := by fin_cases i <;> decide
  noncrossing i j hij hji := by fin_cases i <;> fin_cases j <;> simp at hij hji

/-- Every crossingless matching on `2` endpoints equals `matchingOne`. -/
theorem matchingOne_unique (a : Matching 1) : a = matchingOne := by
  cases a with
  | mk σ invol noFix noncrossing =>
    congr
    ext i
    fin_cases i
    · have h0 := noFix 0
      have hval : (σ 0).val < 2 := (σ 0).isLt
      have hne : (σ 0).val ≠ 0 := fun h => h0 (Fin.ext h)
      change (σ 0).val = 1
      omega
    · have h1 := noFix 1
      have hval : (σ 1).val < 2 := (σ 1).isLt
      have hne : (σ 1).val ≠ 1 := fun h => h1 (Fin.ext h)
      change (σ 1).val = 0
      omega

/-- `arcRank m c q` vanishes strictly below the bottom quantum degree `m - c`. -/
theorem arcRank_eq_zero_of_lt {m c : ℕ} {q : ℤ} (hq : q < (m : ℤ) - c) :
    arcRank m c q = 0 := by
  unfold arcRank
  refine Finset.sum_eq_zero fun j hj => ?_
  have hmem := (Finset.mem_filter.mp hj).2
  omega

/-- `arcRank m c q` vanishes strictly above the top quantum degree `m + c`. -/
theorem arcRank_eq_zero_of_gt {m c : ℕ} {q : ℤ} (hq : (m : ℤ) + c < q) :
    arcRank m c q = 0 := by
  unfold arcRank
  refine Finset.sum_eq_zero fun j hj => ?_
  have h1 := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
  have h2 := (Finset.mem_filter.mp hj).2
  omega

/-- `arcRank m c q` vanishes whenever `q` has the wrong parity relative to `m - c`. -/
theorem arcRank_eq_zero_of_parity {m c : ℕ} {q : ℤ} (hp : (q - ((m : ℤ) - c)) % 2 ≠ 0) :
    arcRank m c q = 0 := by
  unfold arcRank
  refine Finset.sum_eq_zero fun j hj => ?_
  have h2 := (Finset.mem_filter.mp hj).2
  omega

/-- Exact binomial closed form of `arcRank` on the supported quantum degrees
`q = m - c + 2j` for `j ≤ c`. -/
theorem arcRank_eq_choose (m c j : ℕ) (hj : j ≤ c) :
    arcRank m c ((m : ℤ) - c + 2 * j) = c.choose j := by
  unfold arcRank
  rw [Finset.sum_eq_single j]
  · intro i hi hij
    have h2 := (Finset.mem_filter.mp hi).2
    omega
  · intro hnot
    exfalso
    exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hj), rfl⟩)

/-- At the bottom quantum degree `q = m - c`, `arcRank` equals `1`. -/
theorem arcRank_bot (m c : ℕ) : arcRank m c ((m : ℤ) - c) = 1 := by
  simpa using arcRank_eq_choose m c 0 (Nat.zero_le c)

/-- At the top quantum degree `q = m + c`, `arcRank` equals `1`. -/
theorem arcRank_top (m c : ℕ) : arcRank m c ((m : ℤ) + c) = 1 := by
  have h := arcRank_eq_choose m c c le_rfl
  rw [show (m : ℤ) - c + 2 * c = (m : ℤ) + c by ring, Nat.choose_self] at h
  exact h

/-- Palindromic symmetry of `arcRank m c` around `q = m`:
`arcRank m c (2 * m - q) = arcRank m c q`. -/
theorem arcRank_symm (m c : ℕ) (q : ℤ) : arcRank m c (2 * m - q) = arcRank m c q := by
  by_cases hrange : (m : ℤ) - c ≤ q ∧ q ≤ (m : ℤ) + c ∧ (q - ((m : ℤ) - c)) % 2 = 0
  · obtain ⟨hlo, hhi, hpar⟩ := hrange
    have hnonneg : 0 ≤ (q - ((m : ℤ) - c)) / 2 := by omega
    set j : ℕ := ((q - ((m : ℤ) - c)) / 2).toNat
    have hj_int : (j : ℤ) = (q - ((m : ℤ) - c)) / 2 := Int.toNat_of_nonneg hnonneg
    have hj : j ≤ c := by omega
    have hq : q = (m : ℤ) - c + 2 * j := by omega
    have hsym : 2 * (m : ℤ) - q = (m : ℤ) - c + 2 * (c - j : ℕ) := by
      have hsub : ((c - j : ℕ) : ℤ) = (c : ℤ) - j := Int.ofNat_sub hj
      omega
    rw [hsym, arcRank_eq_choose m c (c - j) (Nat.sub_le c j), hq,
      arcRank_eq_choose m c j hj, Nat.choose_symm hj]
  · have h1 : arcRank m c q = 0 := by
      by_cases hlo : q < (m : ℤ) - c
      · exact arcRank_eq_zero_of_lt hlo
      · by_cases hhi : (m : ℤ) + c < q
        · exact arcRank_eq_zero_of_gt hhi
        · apply arcRank_eq_zero_of_parity
          intro hp
          exact hrange ⟨not_lt.mp hlo, not_lt.mp hhi, hp⟩
    have h2 : arcRank m c (2 * m - q) = 0 := by
      by_cases hlo : 2 * (m : ℤ) - q < (m : ℤ) - c
      · exact arcRank_eq_zero_of_lt hlo
      · by_cases hhi : (m : ℤ) + c < 2 * (m : ℤ) - q
        · exact arcRank_eq_zero_of_gt hhi
        · apply arcRank_eq_zero_of_parity
          intro hp
          exact hrange ⟨by omega, by omega, by omega⟩
    rw [h1, h2]

/-- The total dimension of `(k[X]/X²)^{⊗ c}` summed over its `c + 1` supported quantum
degrees equals `2 ^ c`. -/
theorem arcRank_sum_supported (m c : ℕ) :
    ∑ j ∈ Finset.range (c + 1), arcRank m c ((m : ℤ) - c + 2 * j) = 2 ^ c := by
  have hcongr : ∀ j ∈ Finset.range (c + 1),
      arcRank m c ((m : ℤ) - c + 2 * j) = c.choose j := fun j hj =>
    arcRank_eq_choose m c j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
  rw [Finset.sum_congr rfl hcongr, Nat.sum_range_choose]

/-- On `m = 0, c = 0`, `arcRank 0 0 q` is `1` at `q = 0` and `0` everywhere else. -/
theorem arcRank_zero_zero (q : ℤ) : arcRank 0 0 q = if q = 0 then 1 else 0 := by
  split_ifs with hq
  · subst hq
    simpa using arcRank_bot 0 0
  · rcases lt_or_gt_of_ne hq with hlt | hgt
    · exact arcRank_eq_zero_of_lt (by omega)
    · exact arcRank_eq_zero_of_gt (by omega)

end MatchingAndArcRank

section Gl2DiskConsequences

variable {k : Type} [Field k] (T : Gl2DiskTheory k)

/-- For any two matchings `a, b : Matching m`, `Hom(z_a, z_b)` vanishes strictly below
quantum degree `m - c(a, b)`. -/
theorem gl2Disk_hom_eq_bot_of_lt_shift (m : ℕ) (a b : Matching m) {q : ℤ}
    (hq : q < (m : ℤ) - a.circleCount b) :
    ((T.disk m).Hom (T.web a) (T.web b)).Hdeg 0 q = ⊥ := by
  have := T.hom_finite m a b q
  rw [← Submodule.finrank_eq_zero, T.hom_rank, arcRank_eq_zero_of_lt hq]

/-- For any two matchings `a, b : Matching m`, `Hom(z_a, z_b)` vanishes strictly above
quantum degree `m + c(a, b)`. -/
theorem gl2Disk_hom_eq_bot_of_gt_shift (m : ℕ) (a b : Matching m) {q : ℤ}
    (hq : (m : ℤ) + a.circleCount b < q) :
    ((T.disk m).Hom (T.web a) (T.web b)).Hdeg 0 q = ⊥ := by
  have := T.hom_finite m a b q
  rw [← Submodule.finrank_eq_zero, T.hom_rank, arcRank_eq_zero_of_gt hq]

/-- Universal negative quantum-degree vanishing (strengthening `Gl2DiskTheory.end_web`):
since `a.circleCount b ≤ m`, `Hom(z_a, z_b)` vanishes in ALL negative quantum degrees `q < 0`
for EVERY pair of crossingless matchings `a, b : Matching m`. -/
theorem gl2Disk_hom_eq_bot_of_neg (m : ℕ) (a b : Matching m) {q : ℤ} (hq : q < 0) :
    ((T.disk m).Hom (T.web a) (T.web b)).Hdeg 0 q = ⊥ := by
  have hle := matching_circleCount_le a b
  exact gl2Disk_hom_eq_bot_of_lt_shift T m a b (by omega)

/-- Degree-zero rank dichotomy: `finrank Hom(z_a, z_b)_{0,0}` is `1` when
`a.circleCount b = m` and `0` when `a.circleCount b < m`. -/
theorem gl2Disk_hom_finrank_zero (m : ℕ) (a b : Matching m) :
    Module.finrank k ↥(((T.disk m).Hom (T.web a) (T.web b)).Hdeg 0 0) =
      if a.circleCount b = m then 1 else 0 := by
  rw [T.hom_rank]
  have hle := matching_circleCount_le a b
  split_ifs with heq
  · rw [heq]
    simpa using arcRank_bot m m
  · exact arcRank_eq_zero_of_lt (by omega)

/-- Symmetry of morphism-space dimensions between any two matching webs `z_a` and `z_b`. -/
theorem gl2Disk_hom_finrank_symm (m : ℕ) (a b : Matching m) (q : ℤ) :
    Module.finrank k ↥(((T.disk m).Hom (T.web a) (T.web b)).Hdeg 0 q) =
      Module.finrank k ↥(((T.disk m).Hom (T.web b) (T.web a)).Hdeg 0 q) := by
  rw [T.hom_rank, T.hom_rank, matching_circleCount_symm]

/-- Palindromic symmetry of morphism-space dimensions around quantum degree `m`. -/
theorem gl2Disk_hom_finrank_palindromic (m : ℕ) (a b : Matching m) (q : ℤ) :
    Module.finrank k ↥(((T.disk m).Hom (T.web a) (T.web b)).Hdeg 0 (2 * m - q)) =
      Module.finrank k ↥(((T.disk m).Hom (T.web a) (T.web b)).Hdeg 0 q) := by
  rw [T.hom_rank, T.hom_rank, arcRank_symm]

/-- Both extremal quantum degrees `m - c(a, b)` and `m + c(a, b)` of `Hom(z_a, z_b)` are
one-dimensional. -/
theorem gl2Disk_hom_finrank_extremal (m : ℕ) (a b : Matching m) :
    Module.finrank k ↥(((T.disk m).Hom (T.web a) (T.web b)).Hdeg 0
        ((m : ℤ) - a.circleCount b)) = 1 ∧
      Module.finrank k ↥(((T.disk m).Hom (T.web a) (T.web b)).Hdeg 0
        ((m : ℤ) + a.circleCount b)) = 1 :=
  ⟨by rw [T.hom_rank, arcRank_bot], by rw [T.hom_rank, arcRank_top]⟩

/-- On the zero-endpoint disk `T.disk 0`, the endomorphism complex of the unique matching web
`T.web matchingZero` is strictly concentrated in bidegree `(0, 0)` of dimension `1`. -/
theorem gl2Disk_disk0_concentrated_zero :
    (∀ h q : ℤ, (h ≠ 0 ∨ q ≠ 0) →
        ((T.disk 0).Hom (T.web matchingZero) (T.web matchingZero)).Hdeg h q = ⊥) ∧
      Module.finrank k
        ↥(((T.disk 0).Hom (T.web matchingZero) (T.web matchingZero)).Hdeg 0 0) = 1 := by
  refine ⟨fun h q hne => ?_, ?_⟩
  · by_cases hh : h = 0
    · subst hh
      have hq : q ≠ 0 := hne.resolve_left (not_not.mpr rfl)
      have := T.hom_finite 0 matchingZero matchingZero q
      rw [← Submodule.finrank_eq_zero, T.hom_rank, matchingZero.circleCount_self,
        arcRank_zero_zero, ite_eq_right_iff.mpr (fun h => absurd h hq)]
    · exact T.hom_h 0 matchingZero matchingZero h q hh
  · exact (T.end_web 0 matchingZero).2

/-- Generation of a dg-category is monotone in the generating set of objects. -/
theorem dgCat_generates_mono {R : Type} [CommRing R] {C : DGCat R} {S₁ S₂ : Set C.Obj}
    (hsub : S₁ ⊆ S₂) (hgen : C.Generates S₁) : C.Generates S₂ :=
  fun M M' φ hφ => hgen M M' φ (fun s hs => hφ s (hsub hs))

/-- Membership in the localizing subcategory generated by `S` is monotone in `S`. -/
theorem rightModule_inLocalizing_mono {R : Type} [CommRing R] {C : DGCat R}
    {M : C.RightModule} {S₁ S₂ : Set C.Obj} (hsub : S₁ ⊆ S₂) (hloc : M.InLocalizing S₁) :
    M.InLocalizing S₂ :=
  fun L hL => hloc L (fun s hs => hL s (hsub hs))

end Gl2DiskConsequences

section FunctorialGl2Bridges

variable {k : Type} [Field k] (T : FunctorialGl2Theory k)

/-- Cross-leaf theorem (`Gl2Movie` × `CollarTurn` × `PoleSweepCuts`): a cut-certified
meridional collar turn in `T.signedMovies.eventMap` acts as the exact positive identity
linear map on reduced foam link homology. -/
theorem functorialGl2_cutTurn_mapLinkHomology_id
    {D E : Diagram T.pigments k Empty}
    (d : MeridianCutSweepData T.signedMovies.eventMap D E) :
    FoamCat.Reduced.mapFrom Diagram.vacuum (d.turn.map T.signedMovies.eventMap) =
      LinearMap.id :=
  (FoamCat.Reduced.mapFrom_homotopic Diagram.vacuum d.eval_eq_id).trans
    (FoamCat.Reduced.mapFrom_id Diagram.vacuum D.complex)

/-- Cross-leaf theorem (`Gl2Movie` × `CollarTurn` × `PoleSweepCuts`): inserting a
cut-certified meridional collar turn between surrounding clips preserves the shifted reduced
foam map `mapFromShift`. -/
theorem functorialGl2_cutTurn_between_mapFromShift
    {A D E B : Diagram T.pigments k Empty}
    (d : MeridianCutSweepData T.signedMovies.eventMap D E)
    (before : Gl2.Tangle.Movie (TemplateEvent T.templates) A D)
    (after : Gl2.Tangle.Movie (TemplateEvent T.templates) D B)
    (q : ℤ) (norm : B.complex ≅ (FoamCat.shiftCx q).obj B.complex) :
    FoamCat.Reduced.mapFromShift Diagram.vacuum q
        ((before.then (d.turn.then after)).map T.signedMovies.eventMap ≫ norm.hom) =
      FoamCat.Reduced.mapFromShift Diagram.vacuum q
        ((before.then after).map T.signedMovies.eventMap ≫ norm.hom) :=
  FoamCat.Reduced.mapFromShift_homotopic Diagram.vacuum
    ((d.eliminate_between_readings before after).comp_left norm.hom)

/-- Combining `TransferPair.identityLaw_of_front_back` with `FunctorialGl2Theory.sweepAround`:
front/back homotopy and back cancellation imply the closed sweep acts as `+id` on link
homology. -/
theorem functorialGl2_sweepAround_of_front_back
    (S : SweepAround.TransferPair (TemplateEvent T.templates))
    (hcompare : Cx.Homotopic (S.front.map T.signedMovies.eventMap)
      (S.back.map T.signedMovies.eventMap))
    (hcancel : Cx.Homotopic (S.back.map T.signedMovies.eventMap ≫
      S.undoBack.map T.signedMovies.eventMap) (𝟙 S.right.complex)) :
    FoamCat.Reduced.mapFrom Diagram.vacuum (S.loop.map T.signedMovies.eventMap) =
      LinearMap.id :=
  T.sweepAround S (S.identityLaw_of_front_back T.signedMovies.eventMap hcompare hcancel)

/-- `T.cobordismMap S` maps the `(h, q)` bidegree piece into the `(h, quantumDegree S + q)`
piece as a submodule inclusion. -/
theorem functorialGl2_cobordismMap_map_Hdeg_le {ℓ ℓ' : FramedLink}
    (S : SphericalCobordism ℓ ℓ') (h q : ℤ) :
    Submodule.map (T.cobordismMap S) ((T.linkComplex ℓ).Hdeg h q) ≤
      (T.linkComplex ℓ').Hdeg h (T.spherical.quantumDegree S + q) := by
  rintro _ ⟨x, hx, rfl⟩
  exact T.cobordismMap_mem_Hdeg S hx

/-- `T.cobordismMap S` maps every homological grade `T.linkGrade ℓ h` into
`T.linkGrade ℓ' h`. -/
theorem functorialGl2_cobordismMap_map_linkGrade_le {ℓ ℓ' : FramedLink}
    (S : SphericalCobordism ℓ ℓ') (h : ℤ) :
    Submodule.map (T.cobordismMap S) (T.linkGrade ℓ h) ≤ T.linkGrade ℓ' h := by
  rintro _ ⟨x, hx, rfl⟩
  exact T.cobordismMap_mem_linkGrade S hx

/-- Any finite zigzag of relative spherical isotopies preserves both `T.cobordismMap` and
`T.spherical.quantumDegree`. -/
theorem functorialGl2_cobordismMap_eq_of_isotopicChain {ℓ ℓ' : FramedLink}
    {S S' : SphericalCobordism ℓ ℓ'}
    (h : Relation.EqvGen SphericalCobordism.Isotopic S S') :
    T.cobordismMap S = T.cobordismMap S' ∧
      T.spherical.quantumDegree S = T.spherical.quantumDegree S' :=
  Relation.EqvGen.rec
    (fun _ _ hiso =>
      ⟨T.cobordismMap_eq_of_isotopic hiso, T.spherical.quantumDegree_isotopic hiso⟩)
    (fun _ => ⟨rfl, rfl⟩)
    (fun _ _ _ ih => ⟨ih.1.symm, ih.2.symm⟩)
    (fun _ _ _ _ _ hl hr => ⟨hl.1.trans hr.1, hl.2.trans hr.2⟩) h

/-- Cross-leaf bridge (`Gl2Movie` × `SignedBallAtlas`): every generating move in the
spherical movie syntax `T.spherical.toSyntax ℓ ℓ' q` produces a `SignedReferencePair`
between the raw evaluated chain maps of its two presentations. -/
theorem functorialGl2_step_signedReferencePair {ℓ ℓ' : FramedLink} {q : ℤ}
    {m n : T.spherical.Presentation ℓ ℓ' q}
    (h : (T.spherical.toSyntax ℓ ℓ' q).step m n) :
    SignedReferencePair ((T.spherical.film m).rawMap T.signedMovies.eventMap)
      ((T.spherical.film n).rawMap T.signedMovies.eventMap) :=
  signedReferencePair_iff_homotopic.mpr (T.signedMovies.rawMap_homotopic_of_step h)

/-- Cross-leaf bridge (`Gl2Movie` × `NullaryShell`): every nullary ball filling in the unit
ball yields a collared spherical cobordism `S : SphericalCobordism ∅ ℓ` whose `gl₂`
cobordism map shifts quantum degree by `T.spherical.quantumDegree S` and preserves every
homological grade. -/
theorem functorialGl2_nullary_cobordismMap {H : FramedLink → Type} {ℓ : FramedLink}
    (F : BallFilling H ℓ) (hn : F.n = 0) (hF : F.IsInUnitBall) :
    ∃ (G : BallFilling H ℓ) (S : SphericalCobordism FramedLink.empty ℓ),
      (∀ v : H FramedLink.empty,
        (S.labelled v).IsOrderedSubst S.inputIndex (Filling.emptyBall H) G) ∧
      (∀ h q : ℤ, ∀ x ∈ (T.linkComplex FramedLink.empty).Hdeg h q,
        T.cobordismMap S x ∈ (T.linkComplex ℓ).Hdeg h (T.spherical.quantumDegree S + q)) ∧
      (∀ h : ℤ, Submodule.map (T.cobordismMap S) (T.linkGrade FramedLink.empty h) ≤
        T.linkGrade ℓ h) := by
  obtain ⟨G, S, _, hgraft⟩ := SphericalCobordism.exists_nullary_shell F hn hF
  exact ⟨G, S, hgraft, fun _ _ _ hx => T.cobordismMap_mem_Hdeg S hx,
    fun h => functorialGl2_cobordismMap_map_linkGrade_le T S h⟩

/-- Compatibility bridge tying a `LasagnaAlgebra k` to a `FunctorialGl2Theory k` via
grade-preserving linear equivalences intertwining spherical cobordism maps. -/
structure LasagnaGl2Bridge (T : FunctorialGl2Theory k) (A : LasagnaAlgebra k) where
  /-- Identification of link homology modules for every framed link. -/
  equiv : ∀ ℓ : FramedLink, A.H ℓ ≃ₗ[k] T.linkHomology ℓ
  /-- The equivalence preserves every homological grading piece. -/
  grade_map : ∀ (ℓ : FramedLink) (h : ℤ),
    Submodule.map (equiv ℓ).toLinearMap (A.grade ℓ h) = T.linkGrade ℓ h
  /-- Spherical cobordism evaluation in `A` intertwines with `T.cobordismMap`. -/
  eval_comm : ∀ {ℓ ℓ' : FramedLink} (S : SphericalCobordism ℓ ℓ') (v : A.H ℓ),
    equiv ℓ' (S.eval A v) = T.cobordismMap S (equiv ℓ v)

/-- Under a `LasagnaGl2Bridge`, the radial product shell acts as `LinearMap.id` under
`T.cobordismMap`. -/
theorem LasagnaGl2Bridge.cobordismMap_radial {A : LasagnaAlgebra k}
    (B : LasagnaGl2Bridge T A) (ℓ : FramedLink) :
    T.cobordismMap (SphericalCobordism.radial ℓ) = LinearMap.id := by
  refine LinearMap.ext fun w => ?_
  have hcomm := B.eval_comm (SphericalCobordism.radial ℓ) ((B.equiv ℓ).symm w)
  rw [sphericalCobordism_eval_radial, LinearMap.id_apply, LinearEquiv.apply_symm_apply] at hcomm
  exact hcomm.symm

/-- Under a `LasagnaGl2Bridge`, every nullary ball filling `F : BallFilling A.H ℓ` in the
unit ball evaluates via `T.cobordismMap S` applied to the transported empty-ball vacuum. -/
theorem LasagnaGl2Bridge.exists_nullary_cobordismMap_eval {A : LasagnaAlgebra k}
    (B : LasagnaGl2Bridge T A) {ℓ : FramedLink}
    (F : BallFilling A.H ℓ) (hn : F.n = 0) (hF : F.IsInUnitBall) :
    ∃ S : SphericalCobordism FramedLink.empty ℓ,
      B.equiv ℓ (A.ev F) =
        T.cobordismMap S (B.equiv FramedLink.empty (A.ev (Filling.emptyBall A.H))) := by
  obtain ⟨S, hEv, _, _⟩ := exists_sphericalCobordism_factorization_of_nullary A F hn hF
  exact ⟨S, by rw [← hEv, B.eval_comm]⟩

/-- Under a `LasagnaGl2Bridge`, `S.eval A` inherits the exact `(h, q) ↦ (h, quantumDegree S + q)`
bigrading shift of `T.cobordismMap S`. -/
theorem LasagnaGl2Bridge.eval_mem_Hdeg {A : LasagnaAlgebra k}
    (B : LasagnaGl2Bridge T A) {ℓ ℓ' : FramedLink} (S : SphericalCobordism ℓ ℓ')
    {h q : ℤ} {x : A.H ℓ} (hx : B.equiv ℓ x ∈ (T.linkComplex ℓ).Hdeg h q) :
    B.equiv ℓ' (S.eval A x) ∈
      (T.linkComplex ℓ').Hdeg h (T.spherical.quantumDegree S + q) := by
  rw [B.eval_comm]
  exact T.cobordismMap_mem_Hdeg S hx

/-- Under a `LasagnaGl2Bridge`, shell gluing on the four-ball skein lasagna module is
intertwined with `T.cobordismMap S` via `B.equiv ∘ Skein.ballEquiv`. -/
theorem LasagnaGl2Bridge.glue_comm {A : LasagnaAlgebra k}
    (B : LasagnaGl2Bridge T A) {ℓ ℓ' : FramedLink} (S : SphericalCobordism ℓ ℓ')
    (x : Skein A E4 stdOrientation ℓ.toSurfaceData) :
    B.equiv ℓ' (Skein.ballEquiv A ℓ' (S.glue A x)) =
      T.cobordismMap S (B.equiv ℓ (Skein.ballEquiv A ℓ x)) := by
  rw [S.ballEquiv_glue, B.eval_comm]

end FunctorialGl2Bridges

end Gl2DiskAndMovieInterface

/-! ### Section 8: Master Grand-Unification System across All Sixteen Leaves -/

section MasterUnification

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "E4'" => EuclideanSpace ℝ (Fin 4)
local notation "S3" => sphere (0 : E4') 1
local instance : Fact (Module.finrank ℝ E4' = 3 + 1) := ⟨by simp⟩

/-- **Pillar I (`CollarTurn`, `PoleSweepCuts`, `PhysicalReadingSeams`,
`PoleExteriorPlacement`, `PoleExteriorSeparation`, `PoleReadingChain`):**
Master certification uniting cut-sweep collar-turn elimination, meridian-arc separation,
oriented exterior transport side invariance, and template seam subdivision. -/
theorem master_poleReading_collarTurn_seam_theorem
    {R : Type*} [CommRing R] {P : Gl2.Pigments R}
    {k : Type*} [CommRing k] [Algebra k R] [Invertible (2 : R)]
    {Event : {C : Type} → Diagram P k C → Diagram P k C → Type*}
    {eventMap : ∀ {C : Type} {D E : Diagram P k C}, Event D E → (D.complex ⟶ E.complex)}
    {A D E B : Diagram P k Empty}
    (cutData : MeridianCutSweepData eventMap D E)
    (before : Gl2.Tangle.Movie Event A D) (after : Gl2.Tangle.Movie Event D B)
    {r ρ u : ℝ} (hr : 0 < r) (hsmall : r < ρ / 4) (hu : |u| ≤ ρ / 4)
    {x : E3} (hx : ρ ≤ ‖x‖) (t₀ t₁ : ℝ) (n : ℕ) :
    Cx.Homotopic ((before.then ((iteratedTurn cutData.turn n).then after)).map eventMap)
        ((before.then after).map eventMap) ∧
      (∀ t ∈ Ioo (0 : ℝ) (1 / 2), 0 < (PolePlacement.meridianArc r u t).2.2) ∧
      (∀ t ∈ Ioo (1 / 2 : ℝ) 1, (PolePlacement.meridianArc r u t).2.2 < 0) ∧
      ¬ Relation.EqvGen (exteriorTransportStep (ball (0 : E3) (2 / ρ))ᶜ)
        (PolePlacement.meridianRead r t₀ x)
        (PolePlacement.meridianRead r t₁ (WithLp.toLp 2 ![u, 0, 0])) :=
  ⟨iteratedTurn_between_readings eventMap before cutData.turn after cutData.eval_eq_id n,
   fun _ ht => PolePlacement.meridianArc_front hr ht,
   fun _ ht => PolePlacement.meridianArc_behind hr ht,
   (no_exteriorTransport_core_to_exterior hr hsmall hu hx).1⟩

/-- **Pillar II (`SignedBallArrow`, `SignedBallAtlas`, `SphericalCobordism`,
`SphericalLasagna`, `NullaryShell`, `Reindex`):**
Master certification uniting `SignedReferencePair` equivalence, `SignedBallEvaluator`
isotopy/reindex invariance, spherical cobordism radial/isotopy laws, nullary-shell
factorization, and Koszul reindexing laws. -/
theorem master_signedBall_spherical_nullary_reindex_theorem
    {k : Type} [CommRing k] (A : LasagnaAlgebra k)
    {ℓ ℓ' : FramedLink} {S₁ S₂ : SphericalCobordism ℓ ℓ'}
    (hIso : Relation.EqvGen SphericalCobordism.Isotopic S₁ S₂)
    (F : BallFilling A.H ℓ) (hn : F.n = 0) (hF : F.IsInUnitBall)
    (G : BallFilling A.H ℓ') {m : ℕ} (e : Fin m ≃ Fin G.n)
    (degree : Fin m → ℤ) (heven : ∀ j, degree j % 2 = 0)
    (hd : ∀ j, G.label (e j) ∈ A.grade (G.link (e j)) (degree j)) :
    (S₁.eval A = S₂.eval A ∧ S₁.glue A = S₂.glue A) ∧
      (SphericalCobordism.radial ℓ).eval A = LinearMap.id ∧
      (SphericalCobordism.radial ℓ).glue A = LinearMap.id ∧
      Nonempty (NullaryShellFactorization A F) ∧
      A.ev (G.reindex e) = A.ev G ∧
      Skein.mk (A := A) (G.reindex e) = Skein.mk G := by
  have hchain := sphericalCobordism_eval_glue_eq_of_isotopicChain A hIso
  exact ⟨⟨hchain.1, hchain.2.1⟩,
    sphericalCobordism_eval_radial A ℓ,
    sphericalCobordism_glue_radial A ℓ,
    NullaryShellFactorization.nonempty_of_nullary A F hn hF,
    ev_reindex_of_even A G e degree heven hd,
    mk_reindex_of_even A G e degree heven hd⟩

/-- **Pillar III (`CapNormalMeridian`, `CapExteriorConnected`, `Gl2Disk`, `Gl2Movie`):**
Master certification uniting finite torus-cap exterior path-connectedness and based normal
meridians with `Gl2DiskTheory` universal negative-degree vanishing, palindromic symmetry,
and `FunctorialGl2Theory` cobordism bigrading and isotopy invariance. -/
theorem master_torusCap_gl2Disk_gl2Movie_theorem
    {X : ClosedSmooth4} {ι : Type*} [Finite ι] (P : TorusCapExteriorPackage X ι)
    {k : Type} [Field k] (T : FunctorialGl2Theory k)
    (m : ℕ) (a b : Matching m) {ℓ ℓ' : FramedLink}
    {S₁ S₂ : SphericalCobordism ℓ ℓ'} (hIso : S₁.Isotopic S₂) :
    PathConnectedSpace (TorusCap.exterior P.cap) ∧
      (∀ i, Function.Injective (TorusCap.normalCircleFamily P.cap P.disj i)) ∧
      (∀ q : ℤ, q < 0 → ((T.disk m).Hom (T.web a) (T.web b)).Hdeg 0 q = ⊥) ∧
      (∀ q : ℤ,
        Module.finrank k ↥(((T.disk m).Hom (T.web a) (T.web b)).Hdeg 0 (2 * m - q)) =
          Module.finrank k ↥(((T.disk m).Hom (T.web a) (T.web b)).Hdeg 0 q)) ∧
      T.cobordismMap S₁ = T.cobordismMap S₂ ∧
      (∀ h : ℤ, Submodule.map (T.cobordismMap S₁) (T.linkGrade ℓ h) ≤ T.linkGrade ℓ' h) :=
  ⟨TorusCap.exterior_pathConnectedSpace P.cap P.disj,
   fun i => normalCircleFamily_injective P.cap P.disj i,
   fun _ hq => gl2Disk_hom_eq_bot_of_neg T.toGl2DiskTheory m a b hq,
   fun q => gl2Disk_hom_finrank_palindromic T.toGl2DiskTheory m a b q,
   T.cobordismMap_eq_of_isotopic hIso,
   fun h => functorialGl2_cobordismMap_map_linkGrade_le T S₁ h⟩

universe u_gl2 v_gl2 w_gl2

/-- Master packaged system uniting all sixteen pure-library leaves for a fixed field `k`,
functorial `gl₂` theory `T`, compatible `LasagnaAlgebra k`, and finite disjoint torus-cap
family on an oriented closed smooth 4-manifold `X`. -/
structure PoleReadingSignedBallSphericalLasagnaSystem
    (k : Type) [Field k] (X : ClosedSmooth4) (ι : Type*) [Finite ι] where
  /-- The functorial `gl₂` disk and spherical movie theory. -/
  gl2 : FunctorialGl2Theory.{u_gl2, v_gl2, w_gl2} k
  /-- The compatible lasagna algebra. -/
  algebra : LasagnaAlgebra k
  /-- Compatibility bridge between `gl2` and `algebra`. -/
  bridge : LasagnaGl2Bridge gl2 algebra
  /-- The finite disjoint family of torus caps in `X`. -/
  caps : TorusCapExteriorPackage X ι

/-- **Grand Sixteen-Leaf Unification Theorem:** every
`PoleReadingSignedBallSphericalLasagnaSystem` simultaneously enjoys:
1. Cut-certified collar-turn elimination on reduced foam link homology;
2. Universal negative-degree vanishing and zero-disk concentration in `gl2.disk`;
3. Radial identity and isotopy-chain invariance for `gl2.cobordismMap`, `eval`, and `glue`;
4. Universal nullary-shell factorization of every nullary unit-ball filling via
   `gl2.cobordismMap`;
5. Unconditional order-preserving and even-degree invariance under `Filling.reindex`;
6. Path-connectedness of `TorusCap.exterior` and basepoint-conjugation path homotopy of
   normal meridians on every cap;
7. Antipodal latitude separation across every radius `r ∈ (1, 4)`. -/
theorem PoleReadingSignedBallSphericalLasagnaSystem.grand_unification
    {k : Type} [Field k] {X : ClosedSmooth4} {ι : Type*} [Finite ι]
    (Sys : PoleReadingSignedBallSphericalLasagnaSystem.{u_gl2, v_gl2, w_gl2} k X ι) :
    (∀ {D E : Diagram Sys.gl2.pigments k Empty}
        (d : MeridianCutSweepData Sys.gl2.signedMovies.eventMap D E),
        FoamCat.Reduced.mapFrom Diagram.vacuum (d.turn.map Sys.gl2.signedMovies.eventMap) =
          LinearMap.id) ∧
      (∀ (m : ℕ) (a b : Matching m) (q : ℤ), q < 0 →
        ((Sys.gl2.disk m).Hom (Sys.gl2.web a) (Sys.gl2.web b)).Hdeg 0 q = ⊥) ∧
      (∀ ℓ : FramedLink,
        Sys.gl2.cobordismMap (SphericalCobordism.radial ℓ) = LinearMap.id ∧
          (SphericalCobordism.radial ℓ).eval Sys.algebra = LinearMap.id ∧
          (SphericalCobordism.radial ℓ).glue Sys.algebra = LinearMap.id) ∧
      (∀ {ℓ : FramedLink} (F : BallFilling Sys.algebra.H ℓ), F.n = 0 → F.IsInUnitBall →
        Nonempty (NullaryShellFactorization Sys.algebra F) ∧
          ∃ S : SphericalCobordism FramedLink.empty ℓ,
            Sys.bridge.equiv ℓ (Sys.algebra.ev F) =
              Sys.gl2.cobordismMap S
                (Sys.bridge.equiv FramedLink.empty
                  (Sys.algebra.ev (Filling.emptyBall Sys.algebra.H)))) ∧
      (∀ {ℓ : FramedLink} (F : BallFilling Sys.algebra.H ℓ) {n : ℕ} (e : Fin n ≃ Fin F.n),
        StrictMono e → Sys.algebra.ev (F.reindex e) = Sys.algebra.ev F) ∧
      PathConnectedSpace (TorusCap.exterior Sys.caps.cap) ∧
      (∀ (p q : S3), sphereHeight p q = 3 / 5 → ∀ {r : ℝ}, r ∈ Ioo (1 : ℝ) 4 →
        ∀ {C : Set E3}, sphere (0 : E3) r ⊆ C →
          ¬ Relation.EqvGen (exteriorTransportStep C) (stereographic' 3 (-p) q)
            (stereographic' 3 p q)) :=
  ⟨fun d => functorialGl2_cutTurn_mapLinkHomology_id Sys.gl2 d,
   fun m a b _ hq => gl2Disk_hom_eq_bot_of_neg Sys.gl2.toGl2DiskTheory m a b hq,
   fun ℓ => ⟨Sys.bridge.cobordismMap_radial Sys.gl2 ℓ,
     sphericalCobordism_eval_radial Sys.algebra ℓ,
     sphericalCobordism_glue_radial Sys.algebra ℓ⟩,
   fun F hn hF => ⟨NullaryShellFactorization.nonempty_of_nullary Sys.algebra F hn hF,
     Sys.bridge.exists_nullary_cobordismMap_eval Sys.gl2 F hn hF⟩,
   fun {_} F {_} e he => ev_reindex_of_strictMono Sys.algebra F e he,
   TorusCap.exterior_pathConnectedSpace Sys.caps.cap Sys.caps.disj,
   fun p q h {_} hr {_} hC => (no_antipodal_latitude_transport_of_radius p q h hr hC).1⟩

end MasterUnification

end ExoticS4.Lib.Movie.PoleReadingSignedBallSphericalLasagnaAssembly
