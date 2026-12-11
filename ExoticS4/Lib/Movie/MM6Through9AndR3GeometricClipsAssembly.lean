/-
Unified pure-library assembly for MM6 geometric incidence & quadratic height
exclusion, MM7 endpoints, boundary comparison, local R1/R2 clips & stationary
product cylinders, MM8 mixed Morse coordinates, separate-sheet equations,
geometric incidence & linear height exclusion, MM9 overlap endpoints, and
bordered braid R3 placement, oriented strips, framed endpoints & grouped
evaluation (Paper F l.578–601, 1272–1319; Bar–Natan Fig. 12; ETW 1473–1626).
-/
module

public import ExoticS4.Lib.Movie.MM6GeometricIncidence
public import ExoticS4.Lib.Movie.MM6HeightExclusion
public import ExoticS4.Lib.Movie.MM7BoundaryComparison
public import ExoticS4.Lib.Movie.MM7Endpoints
public import ExoticS4.Lib.Movie.MM7LocalClips
public import ExoticS4.Lib.Movie.MM7ProductCylinder
public import ExoticS4.Lib.Movie.MM8GeometricIncidence
public import ExoticS4.Lib.Movie.MM8HeightExclusion
public import ExoticS4.Lib.Movie.MM8MixedMorseCoordinates
public import ExoticS4.Lib.Movie.MM8SeparateSheet
public import ExoticS4.Lib.Movie.MM9Endpoints
public import ExoticS4.Lib.Movie.R3FramedEndpoints
public import ExoticS4.Lib.Movie.R3GroupedEvaluation
public import ExoticS4.Lib.Movie.R3OrientedStrips
public import ExoticS4.Lib.Movie.R3Placement

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# MM6–MM9 & Bordered Braid R3 Geometric Clips Assembly

This pure-library assembly unifies fifteen `ExoticS4.Lib.Movie.*` leaves into
five cohesive geometric, analytic, and algebraic packages covering the local
height-exclusion and bordered geometric-clip architecture for MM6, MM7, MM8,
MM9, and uniform/alternating braid R3 (Paper F l.578–601, 1272–1319; Bar–Natan
Fig. 12; ETW 1473–1626):

1. **Section 1 — MM6 Geometric Incidence & Quadratic Height Exclusion**:
   Unifies `MM6HeightExclusion` and `MM6GeometricIncidence`, proving
   sign-definite quantitative quadratic height lower bounds, nonvanishing
   relative passage velocity, functorial chart symmetries (height negation,
   height scaling, time-dependent offset, time shift, and time reversal
   preserving the quadratic coefficient), packaged solved passages
   (`MM6SolvedPassage`), flag-stratum isolation packages
   (`MM6PassageIsolationPackage`), and passage-witnessed diagonal excision.

2. **Section 2 — MM7 Endpoints, Boundary Placement, Local R1/R2 Clips &
   Stationary Product Cylinders**:
   Unifies `MM7Endpoints`, `MM7BoundaryComparison`, `MM7LocalClips`, and
   `MM7ProductCylinder`, establishing the multiplicative dilation group action,
   composed framed-placement normal gauges, the bottom-strip diffeomorphism
   groupoid, upper-crossing identification with the curl overpass, explicit R1
   and R2 local clip charts on the reference scenes with bijective triangular
   normal gauges, mark-readout product cylinders along stationary recut paths,
   isomorphism certificates for `firstMap` and `bigonMap`, and the packaged
   `MM7GeometricClipsPackage`.

3. **Section 3 — MM8 Mixed Morse Coordinates, Separate Sheet Equations,
   Geometric Incidence, Height Exclusion & MM9 Overlap Endpoints**:
   Unifies `MM8MixedMorseCoordinates`, `MM8SeparateSheet`,
   `MM8GeometricIncidence`, `MM8HeightExclusion`, and `MM9Endpoints`, chaining
   mixed Morse splitting directly into physical-height inversion
   (`MM8MixedMorseChart`), pairing regular separate-sheet equations with their
   normal-annihilator and branch-minor certificates (`MM8SeparateSheetPackage`),
   proving one-sided physical-triple trichotomy and chart symmetries on
   `MM8HeightChart`, linking odd-equation germ readings to three-way linear
   height separation (`MM8GermReadingPackage`), and establishing MM9 cubic
   tangency interleaving, site crossing-position permutations, zero self-writhe,
   and explicit overlap/contraction blackboard transports (`MM9OverlapPackage`).

4. **Section 4 — Bordered Braid R3 Placement, Oriented Strips, Framed Endpoints
   & Grouped Evaluation**:
   Unifies `R3Placement`, `R3OrientedStrips`, `R3FramedEndpoints`, and
   `R3GroupedEvaluation`, establishing tube/normal equivalences, depth duality
   and crossing-level trichotomy matching top-to-bottom pair words, Jacobian
   multiplicativity and the orientation-preserving `Chart` group, convexity of
   `Smoothing` space, chart- and smoothing-invariant idempotent strip projectors
   (`entry`), framed transport composition, `groupedMap` isomorphisms, and the
   packaged `R3GeometricClipsPackage`.

5. **Section 5 — Master Grand-Unification Assembly**:
   Synthesizes all fifteen leaves into comparative crossing-sign and
   framed-ledger censuses across MM7/MM9/R3, the comparative quadratic/linear/
   constant height-separation hierarchy across MM6/MM8/MM9, the unconditional
   `GeometricClipsReferenceAtlas`, and the end-to-end
   `MM6Through9AndR3MasterPackage`.
-/

@[expose] public noncomputable section

namespace ExoticS4.Lib.Movie.MM6Through9AndR3GeometricClipsAssembly

open Set Filter Function CategoryTheory TauCeti
open ExoticS4.Movie
open scoped ContDiff Manifold Topology unitInterval

/-! ### Section 1: MM6 Geometric Incidence & Quadratic Height Exclusion -/

section MM6IncidenceAndExclusion

/-- The relative velocity of the triple branch past the moving R2 critical
point at an MM6 collision is nonzero (Paper F l.599–601). -/
theorem mm6_speed_ne_zero {s₀ : ℝ} (c : MM6HeightChart s₀) : c.speed ≠ 0 :=
  fun h => c.transverse (by simp [c.slope_deriv_eq, h])

/-- The leading quadratic coefficient of the MM6 height gap
`H(s, r(s)) - H(s, a(s))` at `s₀`, equal to half the fiber Hessian times the
squared relative velocity. -/
def mm6QuadraticCoeff {s₀ : ℝ} (c : MM6HeightChart s₀) : ℝ :=
  iteratedDeriv 2 (c.height s₀) (c.pair s₀) * c.speed ^ 2 / 2

/-- The leading quadratic coefficient of an MM6 height chart is nonzero. -/
theorem mm6QuadraticCoeff_ne_zero {s₀ : ℝ} (c : MM6HeightChart s₀) :
    mm6QuadraticCoeff c ≠ 0 :=
  div_ne_zero (mul_ne_zero c.morse (pow_ne_zero 2 (mm6_speed_ne_zero c))) (by norm_num)

/-- The sign of the leading quadratic coefficient agrees with the sign of the
fiber Hessian at the collision. -/
theorem mm6QuadraticCoeff_pos_iff {s₀ : ℝ} (c : MM6HeightChart s₀) :
    0 < mm6QuadraticCoeff c ↔ 0 < iteratedDeriv 2 (c.height s₀) (c.pair s₀) := by
  have hs : 0 < c.speed ^ 2 / 2 := by
    have hsp := sq_pos_of_ne_zero (mm6_speed_ne_zero c)
    positivity
  unfold mm6QuadraticCoeff
  rw [mul_div_assoc, mul_pos_iff_of_pos_right hs]

/-- Negative-curvature characterization of the leading MM6 quadratic
coefficient. -/
theorem mm6QuadraticCoeff_neg_iff {s₀ : ℝ} (c : MM6HeightChart s₀) :
    mm6QuadraticCoeff c < 0 ↔ iteratedDeriv 2 (c.height s₀) (c.pair s₀) < 0 := by
  have hs : 0 < c.speed ^ 2 / 2 := by
    have hsp := sq_pos_of_ne_zero (mm6_speed_ne_zero c)
    positivity
  unfold mm6QuadraticCoeff
  rw [mul_div_assoc, mul_neg_iff]
  constructor
  · rintro (⟨_, h2⟩ | ⟨h1, _⟩)
    · linarith
    · exact h1
  · intro h
    exact Or.inr ⟨h, hs⟩

/-- Quantitative quadratic lower bound on the MM6 height separation on a full
neighborhood of the collision time `s₀`. -/
theorem exists_mm6_quadratic_lower_bound {s₀ : ℝ} (c : MM6HeightChart s₀) :
    ∃ k > 0, ∀ᶠ s in 𝓝 s₀,
      k * (s - s₀) ^ 2 ≤ |c.height s (c.triple s) - c.height s (c.pair s)| := by
  let L := mm6QuadraticCoeff c
  have hL : L ≠ 0 := mm6QuadraticCoeff_ne_zero c
  have hlim : Tendsto
      (fun s => |c.height s (c.triple s) - c.height s (c.pair s)| / (s - s₀) ^ 2)
      (𝓝[≠] s₀) (𝓝 |L|) := by
    have h := c.tendsto_height_gap.abs
    refine h.congr' (Filter.Eventually.of_forall fun s => ?_)
    rw [abs_div, abs_of_nonneg (sq_nonneg (s - s₀))]
  have hhalf : |L| / 2 < |L| := half_lt_self (abs_pos.mpr hL)
  have hev := eventually_nhdsWithin_iff.mp (hlim.eventually_const_lt hhalf)
  refine ⟨|L| / 2, by positivity, hev.mono fun s hs => ?_⟩
  rcases eq_or_ne s s₀ with rfl | hne
  · simp [c.collision]
  · have hpos : 0 < (s - s₀) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
    exact ((lt_div_iff₀ hpos).mp (hs hne)).le

/-- Near an MM6 collision with positive fiber Hessian, the triple height lies
strictly above the moving R2 critical height on both sides of `s₀`. -/
theorem mm6_eventually_height_gt_of_morse_pos {s₀ : ℝ} (c : MM6HeightChart s₀)
    (hm : 0 < iteratedDeriv 2 (c.height s₀) (c.pair s₀)) :
    ∀ᶠ s in 𝓝[≠] s₀, c.height s (c.pair s) < c.height s (c.triple s) := by
  have hpos : 0 < mm6QuadraticCoeff c := (mm6QuadraticCoeff_pos_iff c).mpr hm
  have hlt := c.tendsto_height_gap.eventually_const_lt hpos
  filter_upwards [hlt, self_mem_nhdsWithin] with s hs hne
  have hsq : 0 < (s - s₀) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
  have hdiff : 0 < c.height s (c.triple s) - c.height s (c.pair s) :=
    (div_pos_iff_of_pos_right hsq).mp hs
  linarith

/-- Near an MM6 collision with negative fiber Hessian, the triple height lies
strictly below the moving R2 critical height on both sides of `s₀`. -/
theorem mm6_eventually_height_lt_of_morse_neg {s₀ : ℝ} (c : MM6HeightChart s₀)
    (hm : iteratedDeriv 2 (c.height s₀) (c.pair s₀) < 0) :
    ∀ᶠ s in 𝓝[≠] s₀, c.height s (c.triple s) < c.height s (c.pair s) := by
  have hneg : mm6QuadraticCoeff c < 0 := (mm6QuadraticCoeff_neg_iff c).mpr hm
  have hlt := c.tendsto_height_gap.eventually_lt_const (show mm6QuadraticCoeff c < 0 from hneg)
  filter_upwards [hlt, self_mem_nhdsWithin] with s hs hne
  have hsq : 0 < (s - s₀) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
  have hdiff : c.height s (c.triple s) - c.height s (c.pair s) < 0 :=
    (div_neg_iff.mp hs).elim (fun h => absurd h.2 (not_lt_of_ge hsq.le)) And.left
  linarith

/-- On a punctured neighborhood of `s₀`, the sign of the height gap always
matches the sign of the fiber Hessian at the collision. -/
theorem mm6_eventually_height_sign_matches_morse {s₀ : ℝ} (c : MM6HeightChart s₀) :
    ∀ᶠ s in 𝓝[≠] s₀,
      0 < iteratedDeriv 2 (c.height s₀) (c.pair s₀) *
        (c.height s (c.triple s) - c.height s (c.pair s)) := by
  rcases lt_or_gt_of_ne c.morse with hneg | hpos
  · filter_upwards [mm6_eventually_height_lt_of_morse_neg c hneg] with s hs
    exact mul_pos_of_neg_of_neg hneg (sub_neg.mpr hs)
  · filter_upwards [mm6_eventually_height_gt_of_morse_pos c hpos] with s hs
    exact mul_pos hpos (sub_pos.mpr hs)

/-- On a punctured neighborhood of `s₀`, the triple and pair heights are
strictly distinct. -/
theorem mm6_eventually_height_ne {s₀ : ℝ} (c : MM6HeightChart s₀) :
    ∀ᶠ s in 𝓝[≠] s₀, c.height s (c.triple s) ≠ c.height s (c.pair s) := by
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds c.eventually_height_eq_imp,
    self_mem_nhdsWithin] with s hs hne heq
  exact hne (hs heq)

/-- On a punctured neighborhood of `s₀`, the triple fiber coordinate is
distinct from the moving R2 critical fiber coordinate. -/
theorem mm6_eventually_triple_ne_pair {s₀ : ℝ} (c : MM6HeightChart s₀) :
    ∀ᶠ s in 𝓝[≠] s₀, c.triple s ≠ c.pair s := by
  filter_upwards [mm6_eventually_height_ne c] with s hs htp
  exact hs (congrArg (c.height s) htp)

/-- Quantitative sign-definite quadratic height bound on a full neighborhood
of `s₀`. -/
theorem exists_mm6_signed_quadratic_bound {s₀ : ℝ} (c : MM6HeightChart s₀) :
    ∃ k > 0, ∀ᶠ s in 𝓝 s₀,
      k * (s - s₀) ^ 2 ≤
        iteratedDeriv 2 (c.height s₀) (c.pair s₀) *
          (c.height s (c.triple s) - c.height s (c.pair s)) := by
  obtain ⟨k, hk, hbound⟩ := exists_mm6_quadratic_lower_bound c
  have hsign := eventually_nhdsWithin_iff.mp (mm6_eventually_height_sign_matches_morse c)
  have hcurv : 0 < |iteratedDeriv 2 (c.height s₀) (c.pair s₀)| := abs_pos.mpr c.morse
  refine ⟨|iteratedDeriv 2 (c.height s₀) (c.pair s₀)| * k, mul_pos hcurv hk, ?_⟩
  filter_upwards [hbound, hsign] with s hb hs
  rcases eq_or_ne s s₀ with rfl | hne
  · simp [c.collision]
  · have hpos := hs hne
    rw [← abs_of_pos hpos, abs_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left hb (abs_nonneg _)

/-- Negating the physical movie height preserves the `MM6HeightChart`
structure while reversing the sign of the fiber Hessian. -/
def mm6NegHeight {s₀ : ℝ} (c : MM6HeightChart s₀) : MM6HeightChart s₀ where
  height s x := -(c.height s x)
  pair := c.pair
  triple := c.triple
  collision := c.collision
  pair_diff := c.pair_diff
  triple_diff := c.triple_diff
  slope_diff := by
    have hEq : (fun p : ℝ × ℝ => deriv (fun x => -(c.height p.1 x)) p.2) =
        fun p : ℝ × ℝ => -(deriv (c.height p.1) p.2) := by
      funext p
      exact deriv.fun_neg
    rw [hEq]
    exact c.slope_diff.neg
  transverse := by
    have hEq : (fun s => deriv (fun x => -(c.height s x)) (c.triple s)) =
        fun s => -(deriv (c.height s) (c.triple s)) := by
      funext s
      exact deriv.fun_neg
    rw [hEq, deriv.fun_neg]
    exact neg_ne_zero.mpr c.transverse
  smooth_fiber := c.smooth_fiber.mono fun _ hs => hs.neg
  critical := c.critical.mono fun _ hc => by simpa only [neg_zero] using hc.fun_neg
  curvature_cont := by
    have hEq : (fun p : ℝ × ℝ => iteratedDeriv 2 (fun x => -(c.height p.1 x)) p.2) =
        fun p : ℝ × ℝ => -(iteratedDeriv 2 (c.height p.1) p.2) := by
      funext p
      simp only [iteratedDeriv_succ, iteratedDeriv_zero]
      have h1 : deriv (fun x => -(c.height p.1 x)) = fun x => -(deriv (c.height p.1) x) := by
        funext x; exact deriv.fun_neg
      rw [h1]
      exact deriv.fun_neg
    rw [hEq]
    exact c.curvature_cont.neg
  morse := by
    simp only [iteratedDeriv_succ, iteratedDeriv_zero]
    have h1 : deriv (fun x => -(c.height s₀ x)) = fun x => -(deriv (c.height s₀) x) := by
      funext x; exact deriv.fun_neg
    rw [h1, deriv.fun_neg]
    exact neg_ne_zero.mpr (by simpa [iteratedDeriv_succ] using c.morse)

/-- Negating the height preserves relative velocity and negates the leading
quadratic coefficient. -/
theorem mm6NegHeight_invariants {s₀ : ℝ} (c : MM6HeightChart s₀) :
    (mm6NegHeight c).speed = c.speed ∧
      mm6QuadraticCoeff (mm6NegHeight c) = -mm6QuadraticCoeff c := by
  refine ⟨rfl, ?_⟩
  unfold mm6QuadraticCoeff mm6NegHeight MM6HeightChart.speed
  simp only [iteratedDeriv_succ, iteratedDeriv_zero]
  have h1 : deriv (fun x => -(c.height s₀ x)) = fun x => -(deriv (c.height s₀) x) := by
    funext x; exact deriv.fun_neg
  rw [h1, deriv.fun_neg]
  ring

/-- Adding an arbitrary time-dependent height offset `f s` leaves every fiber
derivative, critical point, and MM6 height gap unchanged. -/
def mm6AddOffset {s₀ : ℝ} (c : MM6HeightChart s₀) (f : ℝ → ℝ) : MM6HeightChart s₀ where
  height s x := c.height s x + f s
  pair := c.pair
  triple := c.triple
  collision := c.collision
  pair_diff := c.pair_diff
  triple_diff := c.triple_diff
  slope_diff := by
    have hEq : (fun p : ℝ × ℝ => deriv (fun x => c.height p.1 x + f p.1) p.2) =
        fun p : ℝ × ℝ => deriv (c.height p.1) p.2 := by
      funext p
      exact deriv_add_const (f p.1)
    rw [hEq]
    exact c.slope_diff
  transverse := by
    have hEq : (fun s => deriv (fun x => c.height s x + f s) (c.triple s)) =
        fun s => deriv (c.height s) (c.triple s) := by
      funext s
      exact deriv_add_const (f s)
    rw [hEq]
    exact c.transverse
  smooth_fiber := c.smooth_fiber.mono fun s hs => hs.add contDiffOn_const
  critical := c.critical.mono fun s hc => by simpa using hc.add_const (f s)
  curvature_cont := by
    have hEq : (fun p : ℝ × ℝ => iteratedDeriv 2 (fun x => c.height p.1 x + f p.1) p.2) =
        fun p : ℝ × ℝ => iteratedDeriv 2 (c.height p.1) p.2 := by
      funext p
      simp only [iteratedDeriv_succ, iteratedDeriv_zero]
      have h1 : deriv (fun x => c.height p.1 x + f p.1) = deriv (c.height p.1) := by
        funext x; exact deriv_add_const (f p.1)
      rw [h1]
    rw [hEq]
    exact c.curvature_cont
  morse := by
    simp only [iteratedDeriv_succ, iteratedDeriv_zero]
    have h1 : deriv (fun x => c.height s₀ x + f s₀) = deriv (c.height s₀) := by
      funext x; exact deriv_add_const (f s₀)
    rw [h1]
    simpa [iteratedDeriv_succ] using c.morse

/-- Adding a time-dependent height offset preserves speed, quadratic
coefficient, and the exact pointwise height difference. -/
theorem mm6AddOffset_invariants {s₀ : ℝ} (c : MM6HeightChart s₀) (f : ℝ → ℝ) (s : ℝ) :
    (mm6AddOffset c f).speed = c.speed ∧
      mm6QuadraticCoeff (mm6AddOffset c f) = mm6QuadraticCoeff c ∧
      (mm6AddOffset c f).height s ((mm6AddOffset c f).triple s) -
        (mm6AddOffset c f).height s ((mm6AddOffset c f).pair s) =
        c.height s (c.triple s) - c.height s (c.pair s) := by
  refine ⟨rfl, ?_, by simp [mm6AddOffset]⟩
  unfold mm6QuadraticCoeff mm6AddOffset MM6HeightChart.speed
  simp only [iteratedDeriv_succ, iteratedDeriv_zero]
  have h1 : deriv (fun x => c.height s₀ x + f s₀) = deriv (c.height s₀) := by
    funext x; exact deriv_add_const (f s₀)
  rw [h1]

/-- Scaling the physical movie height by any nonzero constant `α` preserves
the `MM6HeightChart` structure. -/
def mm6ScaleHeight {s₀ : ℝ} (c : MM6HeightChart s₀) {α : ℝ} (hα : α ≠ 0) :
    MM6HeightChart s₀ where
  height s x := α * c.height s x
  pair := c.pair
  triple := c.triple
  collision := c.collision
  pair_diff := c.pair_diff
  triple_diff := c.triple_diff
  slope_diff := by
    have hEq : (fun p : ℝ × ℝ => deriv (fun x => α * c.height p.1 x) p.2) =
        fun p : ℝ × ℝ => α * deriv (c.height p.1) p.2 := by
      funext p
      exact deriv_const_mul_field α
    rw [hEq]
    exact c.slope_diff.const_mul α
  transverse := by
    have hEq : (fun s => deriv (fun x => α * c.height s x) (c.triple s)) =
        fun s => α * deriv (c.height s) (c.triple s) := by
      funext s
      exact deriv_const_mul_field α
    rw [hEq, deriv_const_mul_field α]
    exact mul_ne_zero hα c.transverse
  smooth_fiber := c.smooth_fiber.mono fun _ hs => contDiffOn_const.mul hs
  critical := c.critical.mono fun _ hc => by simpa using hc.const_mul α
  curvature_cont := by
    have hEq : (fun p : ℝ × ℝ => iteratedDeriv 2 (fun x => α * c.height p.1 x) p.2) =
        fun p : ℝ × ℝ => α * iteratedDeriv 2 (c.height p.1) p.2 := by
      funext p
      simp only [iteratedDeriv_succ, iteratedDeriv_zero]
      have h1 : deriv (fun x => α * c.height p.1 x) = fun x => α * deriv (c.height p.1) x := by
        funext x; exact deriv_const_mul_field α
      rw [h1]
      exact deriv_const_mul_field α
    rw [hEq]
    exact continuousAt_const.mul c.curvature_cont
  morse := by
    simp only [iteratedDeriv_succ, iteratedDeriv_zero]
    have h1 : deriv (fun x => α * c.height s₀ x) = fun x => α * deriv (c.height s₀) x := by
      funext x; exact deriv_const_mul_field α
    rw [h1, deriv_const_mul_field α]
    exact mul_ne_zero hα (by simpa [iteratedDeriv_succ] using c.morse)

/-- Scaling the height by `α ≠ 0` preserves relative velocity and scales the
quadratic coefficient by `α`. -/
theorem mm6ScaleHeight_invariants {s₀ : ℝ} (c : MM6HeightChart s₀) {α : ℝ} (hα : α ≠ 0) :
    (mm6ScaleHeight c hα).speed = c.speed ∧
      mm6QuadraticCoeff (mm6ScaleHeight c hα) = α * mm6QuadraticCoeff c := by
  refine ⟨rfl, ?_⟩
  unfold mm6QuadraticCoeff mm6ScaleHeight MM6HeightChart.speed
  simp only [iteratedDeriv_succ, iteratedDeriv_zero]
  have h1 : deriv (fun x => α * c.height s₀ x) = fun x => α * deriv (c.height s₀) x := by
    funext x; exact deriv_const_mul_field α
  rw [h1, deriv_const_mul_field α]
  ring

/-- Translating outer time by `δ` transports an `MM6HeightChart s₀` to an
`MM6HeightChart (s₀ + δ)`. -/
def mm6ShiftTime {s₀ : ℝ} (c : MM6HeightChart s₀) (δ : ℝ) : MM6HeightChart (s₀ + δ) where
  height s x := c.height (s - δ) x
  pair s := c.pair (s - δ)
  triple s := c.triple (s - δ)
  collision := by simpa using c.collision
  pair_diff := by
    have h : DifferentiableAt ℝ (fun s => s - δ) (s₀ + δ) :=
      differentiableAt_id.sub (differentiableAt_const δ)
    have hc : DifferentiableAt ℝ c.pair (s₀ + δ - δ) := by simpa using c.pair_diff
    exact hc.comp (s₀ + δ) h
  triple_diff := by
    have h : DifferentiableAt ℝ (fun s => s - δ) (s₀ + δ) :=
      differentiableAt_id.sub (differentiableAt_const δ)
    have hc : DifferentiableAt ℝ c.triple (s₀ + δ - δ) := by simpa using c.triple_diff
    exact hc.comp (s₀ + δ) h
  slope_diff := by
    have hmap : DifferentiableAt ℝ (fun p : ℝ × ℝ => (p.1 - δ, p.2))
        (s₀ + δ, c.pair (s₀ + δ - δ)) :=
      (differentiableAt_fst.sub (differentiableAt_const δ)).prodMk differentiableAt_snd
    have hc : DifferentiableAt ℝ (fun p : ℝ × ℝ => deriv (c.height p.1) p.2)
        ((s₀ + δ) - δ, c.pair ((s₀ + δ) - δ)) := by simpa using c.slope_diff
    exact hc.comp (s₀ + δ, c.pair (s₀ + δ - δ)) hmap
  transverse := by
    have heq : deriv (fun s => deriv (c.height (s - δ)) (c.triple (s - δ))) (s₀ + δ) =
        deriv (fun s => deriv (c.height s) (c.triple s)) s₀ := by
      have hcomp := deriv_comp_sub_const (f := fun s => deriv (c.height s) (c.triple s)) δ (s₀ + δ)
      simpa using hcomp
    rw [heq]
    exact c.transverse
  smooth_fiber := by
    have ht : Tendsto (fun s => s - δ) (𝓝 (s₀ + δ)) (𝓝 s₀) := by
      have h : ContinuousAt (fun s => s - δ) (s₀ + δ) :=
        continuousAt_id.sub continuousAt_const
      simpa only [add_sub_cancel_right] using h.tendsto
    exact ht.eventually c.smooth_fiber
  critical := by
    have ht : Tendsto (fun s => s - δ) (𝓝 (s₀ + δ)) (𝓝 s₀) := by
      have h : ContinuousAt (fun s => s - δ) (s₀ + δ) :=
        continuousAt_id.sub continuousAt_const
      simpa only [add_sub_cancel_right] using h.tendsto
    exact ht.eventually c.critical
  curvature_cont := by
    have hmap : ContinuousAt (fun p : ℝ × ℝ => (p.1 - δ, p.2))
        (s₀ + δ, c.pair (s₀ + δ - δ)) :=
      (continuousAt_fst.sub continuousAt_const).prodMk continuousAt_snd
    have hc : ContinuousAt (fun p : ℝ × ℝ => iteratedDeriv 2 (c.height p.1) p.2)
        ((s₀ + δ) - δ, c.pair ((s₀ + δ) - δ)) := by simpa using c.curvature_cont
    exact ContinuousAt.comp (f := fun p : ℝ × ℝ => (p.1 - δ, p.2)) hc hmap
  morse := by simpa using c.morse

/-- Translating outer time preserves both the relative velocity and the leading
quadratic coefficient. -/
theorem mm6ShiftTime_invariants {s₀ : ℝ} (c : MM6HeightChart s₀) (δ : ℝ) :
    (mm6ShiftTime c δ).speed = c.speed ∧
      mm6QuadraticCoeff (mm6ShiftTime c δ) = mm6QuadraticCoeff c := by
  have hsp : (mm6ShiftTime c δ).speed = c.speed := by
    unfold MM6HeightChart.speed mm6ShiftTime
    simp only [deriv_comp_sub_const, add_sub_cancel_right]
  refine ⟨hsp, ?_⟩
  unfold mm6QuadraticCoeff
  rw [hsp]
  simp [mm6ShiftTime]

/-- Reversing outer time about `s₀` (`s ↦ 2 * s₀ - s`) preserves the
`MM6HeightChart s₀` structure. -/
def mm6ReverseTime {s₀ : ℝ} (c : MM6HeightChart s₀) : MM6HeightChart s₀ where
  height s x := c.height (2 * s₀ - s) x
  pair s := c.pair (2 * s₀ - s)
  triple s := c.triple (2 * s₀ - s)
  collision := by simpa [two_mul] using c.collision
  pair_diff := by
    have h : DifferentiableAt ℝ (fun s => 2 * s₀ - s) s₀ :=
      (differentiableAt_const _).sub differentiableAt_id
    have hc : DifferentiableAt ℝ c.pair (2 * s₀ - s₀) := by simpa [two_mul] using c.pair_diff
    exact hc.comp s₀ h
  triple_diff := by
    have h : DifferentiableAt ℝ (fun s => 2 * s₀ - s) s₀ :=
      (differentiableAt_const _).sub differentiableAt_id
    have hc : DifferentiableAt ℝ c.triple (2 * s₀ - s₀) := by simpa [two_mul] using c.triple_diff
    exact hc.comp s₀ h
  slope_diff := by
    have hmap : DifferentiableAt ℝ (fun p : ℝ × ℝ => (2 * s₀ - p.1, p.2))
        (s₀, c.pair (2 * s₀ - s₀)) :=
      ((differentiableAt_const _).sub differentiableAt_fst).prodMk differentiableAt_snd
    have hc : DifferentiableAt ℝ (fun p : ℝ × ℝ => deriv (c.height p.1) p.2)
        (2 * s₀ - s₀, c.pair (2 * s₀ - s₀)) := by simpa [two_mul] using c.slope_diff
    exact hc.comp (s₀, c.pair (2 * s₀ - s₀)) hmap
  transverse := by
    have hrev : HasDerivAt (fun s => 2 * s₀ - s) (-1) s₀ :=
      (hasDerivAt_id s₀).const_sub (2 * s₀)
    have h2 : 2 * s₀ - s₀ = s₀ := by ring
    have hF : DifferentiableAt ℝ (fun s => deriv (c.height s) (c.triple s)) (2 * s₀ - s₀) := by
      rw [h2]
      have ht : DifferentiableAt ℝ (fun s => (s, c.triple s)) s₀ :=
        differentiableAt_id.prodMk c.triple_diff
      have hsc : DifferentiableAt ℝ (fun p : ℝ × ℝ => deriv (c.height p.1) p.2)
          (s₀, c.triple s₀) := c.collision.symm ▸ c.slope_diff
      exact hsc.comp s₀ ht
    have hc := (hF.hasDerivAt.comp s₀ hrev).deriv
    rw [h2] at hc
    change deriv (fun s => deriv (c.height (2 * s₀ - s)) (c.triple (2 * s₀ - s))) s₀ ≠ 0
    rw [show (fun s => deriv (c.height (2 * s₀ - s)) (c.triple (2 * s₀ - s))) =
      (fun s => deriv (c.height s) (c.triple s)) ∘ (fun s => 2 * s₀ - s) from rfl, hc]
    exact mul_ne_zero c.transverse (by norm_num)
  smooth_fiber := by
    have ht : Tendsto (fun s => 2 * s₀ - s) (𝓝 s₀) (𝓝 s₀) := by
      have h : ContinuousAt (fun s => 2 * s₀ - s) s₀ :=
        continuousAt_const.sub continuousAt_id
      have h2 : 2 * s₀ - s₀ = s₀ := by ring
      simpa only [h2] using h.tendsto
    exact ht.eventually c.smooth_fiber
  critical := by
    have ht : Tendsto (fun s => 2 * s₀ - s) (𝓝 s₀) (𝓝 s₀) := by
      have h : ContinuousAt (fun s => 2 * s₀ - s) s₀ :=
        continuousAt_const.sub continuousAt_id
      have h2 : 2 * s₀ - s₀ = s₀ := by ring
      simpa only [h2] using h.tendsto
    exact ht.eventually c.critical
  curvature_cont := by
    have hmap : ContinuousAt (fun p : ℝ × ℝ => (2 * s₀ - p.1, p.2))
        (s₀, c.pair (2 * s₀ - s₀)) :=
      (continuousAt_const.sub continuousAt_fst).prodMk continuousAt_snd
    have hc : ContinuousAt (fun p : ℝ × ℝ => iteratedDeriv 2 (c.height p.1) p.2)
        (2 * s₀ - s₀, c.pair (2 * s₀ - s₀)) := by simpa [two_mul] using c.curvature_cont
    exact ContinuousAt.comp (f := fun p : ℝ × ℝ => (2 * s₀ - p.1, p.2)) hc hmap
  morse := by simpa [two_mul] using c.morse

/-- Time reversal negates the relative velocity while leaving the fiber
Hessian and the leading quadratic coefficient invariant, reflecting the
two-sided sign-definiteness of the MM6 height gap. -/
theorem mm6ReverseTime_invariants {s₀ : ℝ} (c : MM6HeightChart s₀) :
    (mm6ReverseTime c).speed = -c.speed ∧
      mm6QuadraticCoeff (mm6ReverseTime c) = mm6QuadraticCoeff c := by
  have hrev : HasDerivAt (fun s => 2 * s₀ - s) (-1) s₀ :=
    (hasDerivAt_id s₀).const_sub (2 * s₀)
  have h2 : 2 * s₀ - s₀ = s₀ := by ring
  have hpt : deriv (fun s => c.pair (2 * s₀ - s)) s₀ = -deriv c.pair s₀ := by
    have hd : HasDerivAt c.pair (deriv c.pair s₀) (2 * s₀ - s₀) := by
      rw [h2]; exact c.pair_diff.hasDerivAt
    simpa [Function.comp_def] using (hd.comp s₀ hrev).deriv
  have htt : deriv (fun s => c.triple (2 * s₀ - s)) s₀ = -deriv c.triple s₀ := by
    have hd : HasDerivAt c.triple (deriv c.triple s₀) (2 * s₀ - s₀) := by
      rw [h2]; exact c.triple_diff.hasDerivAt
    simpa [Function.comp_def] using (hd.comp s₀ hrev).deriv
  have hsp : (mm6ReverseTime c).speed = -c.speed := by
    unfold MM6HeightChart.speed mm6ReverseTime
    dsimp only
    rw [hpt, htt]
    ring
  refine ⟨hsp, ?_⟩
  unfold mm6QuadraticCoeff
  rw [hsp, neg_sq]
  simp [mm6ReverseTime, h2]

/-- Recenter any `MM6HeightChart s₀` to collision time `0`. -/
def mm6Center {s₀ : ℝ} (c : MM6HeightChart s₀) : MM6HeightChart 0 :=
  by simpa only [add_neg_cancel] using mm6ShiftTime c (-s₀)

/-- Packaged solved MM6 passage chart bundling `exists_mm6Chart_of_passage`
with critical-point uniqueness on a neighborhood of the origin. -/
structure MM6SolvedPassage (H : ℝ × ℝ → ℝ) (r : ℝ → ℝ) where
  /-- Solved MM6 height chart centered at `0`. -/
  chart : MM6HeightChart 0
  /-- The chart height is the supplied double-stratum height. -/
  height_eq : chart.height = fun s x => H (s, x)
  /-- The chart triple branch is the supplied transverse triple track. -/
  triple_eq : chart.triple = r
  /-- The moving R2 critical branch passes through the origin. -/
  pair_zero : chart.pair 0 = 0
  /-- Every nearby fiber critical point lies on the moving R2 branch. -/
  unique_critical : ∀ᶠ z : ℝ × ℝ in 𝓝 0,
    deriv (chart.height z.1) z.2 = 0 ↔ z.2 = chart.pair z.1

/-- Construct a solved MM6 passage package from smooth Morse double height and
transverse crossing data (Paper F l.587–601). -/
theorem nonempty_mm6SolvedPassage {H : ℝ × ℝ → ℝ} (hH : ContDiffAt ℝ ∞ H 0)
    {r : ℝ → ℝ} (hr : ContDiffAt ℝ ∞ r 0) (hr0 : r 0 = 0)
    (hm : FlagConfiguration.IsMorseDoubleHeight H)
    (hp : FlagConfiguration.CrossesDoubleExtremum H r) :
    Nonempty (MM6SolvedPassage H r) := by
  obtain ⟨c, hh, ht, hp0, huniq⟩ := exists_mm6Chart_of_passage hH hr hr0 hm hp
  exact ⟨⟨c, hh, ht, hp0, huniq⟩⟩

/-- In a solved MM6 passage, the triple track collides with the origin at
`s = 0`. -/
theorem MM6SolvedPassage.triple_zero {H : ℝ × ℝ → ℝ} {r : ℝ → ℝ}
    (P : MM6SolvedPassage H r) : r 0 = 0 := by
  rw [← P.triple_eq, P.chart.collision, P.pair_zero]

/-- In a solved MM6 passage, the physical height gap between the triple track
and the moving R2 critical branch satisfies a quantitative quadratic lower
bound. -/
theorem MM6SolvedPassage.exists_quadratic_gap {H : ℝ × ℝ → ℝ} {r : ℝ → ℝ}
    (P : MM6SolvedPassage H r) :
    ∃ k > 0, ∀ᶠ s in 𝓝 (0 : ℝ),
      k * s ^ 2 ≤ |H (s, r s) - H (s, P.chart.pair s)| := by
  obtain ⟨k, hk, hb⟩ := exists_mm6_quadratic_lower_bound P.chart
  refine ⟨k, hk, hb.mono fun s hs => ?_⟩
  simpa [P.height_eq, P.triple_eq] using hs

/-- In a solved MM6 passage, the physical height at the triple track differs
from the moving R2 height at every nearby nonzero time, and `r s` is never a
fiber critical point for `s ≠ 0` near `0`. -/
theorem MM6SolvedPassage.eventually_triple_noncritical_and_separated
    {H : ℝ × ℝ → ℝ} {r : ℝ → ℝ} (P : MM6SolvedPassage H r) :
    ∀ᶠ s in 𝓝[≠] (0 : ℝ),
      H (s, r s) ≠ H (s, P.chart.pair s) ∧
        deriv (fun x => H (s, x)) (r s) ≠ 0 := by
  have htr : Tendsto (fun s => (s, r s)) (𝓝 0) (𝓝 0) := by
    have hc : ContinuousAt r 0 := by
      rw [← P.triple_eq]
      exact P.chart.triple_diff.continuousAt
    have h0 : r 0 = 0 := P.triple_zero
    exact tendsto_id.prodMk_nhds (by simpa [h0] using hc.tendsto)
  have huc : ∀ᶠ s in 𝓝[≠] (0 : ℝ),
      deriv (P.chart.height s) (r s) = 0 ↔ r s = P.chart.pair s :=
    eventually_nhdsWithin_of_eventually_nhds (htr.eventually P.unique_critical)
  filter_upwards [mm6_eventually_height_ne P.chart, mm6_eventually_triple_ne_pair P.chart, huc]
    with s hne htp hcr
  refine ⟨by simpa [P.height_eq, P.triple_eq] using hne, ?_⟩
  intro hd
  have hcr' : deriv (P.chart.height s) (r s) = 0 := by simpa [P.height_eq] using hd
  exact htp (by simpa [P.triple_eq] using hcr.mp hcr')

/-- Packaged geometric-incidence isolation data at an actual triple crossing an
R2 in a `FlagFamily` (Paper F l.587–601). -/
structure MM6PassageIsolationPackage {M : Type*} [TopologicalSpace M]
    [ChartedSpace FlagSourcePlane M] [IsManifold 𝓘(ℝ, FlagSourcePlane) ∞ M]
    (A : FlagFamily M) (q : A.multiple 3) where
  /-- Selection of the double-sheet pair inside the triple. -/
  pick : Fin 2 ↪ Fin 3
  /-- The selected double configuration. -/
  double : A.multiple 2
  /-- Time-normalized double chart at `double`. -/
  doubleChart : FlagDoubleTimeChart A double
  /-- Triple stratum chart at `q`. -/
  tripleChart : FlagStratumChart (A.multiple 3) q ℝ
  /-- Solved MM6 height chart on the double fiber. -/
  chart : MM6HeightChart 0
  /-- The double configuration is the selected pair of `q`. -/
  double_eq : double.val = (q.val.1, q.val.2 ∘ pick)
  /-- The moving R2 branch passes through `0`. -/
  pair_zero : chart.pair 0 = 0
  /-- The chart height is the double-chart physical movie height. -/
  height_eq : chart.height = fun s x => doubleChart.chart.height A 0 (s, x)
  /-- Uniqueness of nearby fiber critical points on the double chart. -/
  unique_critical : ∀ᶠ z : FlagSourcePlane in 𝓝 0,
    deriv (chart.height z.1) z.2 = 0 ↔ z.2 = chart.pair z.1
  /-- Near `0`, times track `q.val.1 + s`, the triple height agrees with the
  chart triple branch, and height equality forces `s = 0`. -/
  tracks_and_isolates : ∀ᶠ s in 𝓝 0,
    doubleChart.chart.time (s, chart.pair s) = q.val.1 + s ∧
    tripleChart.time s = q.val.1 + s ∧
    tripleChart.height A (pick 0) s = chart.height s (chart.triple s) ∧
    (tripleChart.height A (pick 0) s = chart.height s (chart.pair s) → s = 0)

/-- Construct an `MM6PassageIsolationPackage` from any geometric
`FlagConfiguration.mm6Passage q`. -/
theorem nonempty_mm6PassageIsolationPackage {M : Type*} [TopologicalSpace M]
    [ChartedSpace FlagSourcePlane M] [IsManifold 𝓘(ℝ, FlagSourcePlane) ∞ M]
    {A : FlagFamily M} {q : A.multiple 3} (h : FlagConfiguration.mm6Passage q) :
    Nonempty (MM6PassageIsolationPackage A q) := by
  obtain ⟨pick, d, D, T, c, hd, hc0, hc, huniq, htracks⟩ := h.exists_isolated_heights
  exact ⟨⟨pick, d, D, T, c, hd, hc0, hc, huniq, htracks⟩⟩

/-- On an actual flag triple stratum crossing an R2, the physical height gap
between the triple stratum and the moving R2 critical branch satisfies a
quantitative quadratic lower bound. -/
theorem MM6PassageIsolationPackage.exists_quadratic_gap_on_stratum {M : Type*}
    [TopologicalSpace M] [ChartedSpace FlagSourcePlane M]
    [IsManifold 𝓘(ℝ, FlagSourcePlane) ∞ M] {A : FlagFamily M} {q : A.multiple 3}
    (P : MM6PassageIsolationPackage A q) :
    ∃ k > 0, ∀ᶠ s in 𝓝 (0 : ℝ),
      k * s ^ 2 ≤ |P.tripleChart.height A (P.pick 0) s - P.chart.height s (P.chart.pair s)| := by
  obtain ⟨k, hk, hb⟩ := exists_mm6_quadratic_lower_bound P.chart
  refine ⟨k, hk, (hb.and P.tracks_and_isolates).mono fun s ⟨h1, h2⟩ => ?_⟩
  simpa [h2.2.2.1] using h1

/-- Any event set whose members near `z` are located by time and force equality
of the triple-stratum height and the moving R2 height is locally subsingleton
near `z`. -/
theorem MM6PassageIsolationPackage.subsingleton_events_near {M : Type*}
    [TopologicalSpace M] [ChartedSpace FlagSourcePlane M]
    [IsManifold 𝓘(ℝ, FlagSourcePlane) ∞ M] {A : FlagFamily M} {q : A.multiple 3}
    (P : MM6PassageIsolationPackage A q) {X : Type*} [TopologicalSpace X]
    {z : X} {E : Set X} {time : X → ℝ} (ht : Tendsto time (𝓝 z) (𝓝 0))
    (locate : ℝ → X)
    (hread : ∀ᶠ y in 𝓝 z, y ∈ E →
      y = locate (time y) ∧
        P.tripleChart.height A (P.pick 0) (time y) =
          P.chart.height (time y) (P.chart.pair (time y))) :
    ∃ U ∈ 𝓝 z, (E ∩ U).Subsingleton := by
  have hread' : ∀ᶠ y in 𝓝 z, y ∈ E →
      y = locate (time y) ∧
        P.chart.height (time y) (P.chart.triple (time y)) =
          P.chart.height (time y) (P.chart.pair (time y)) := by
    filter_upwards [hread, ht.eventually P.tracks_and_isolates] with y hy htr he
    exact ⟨(hy he).1, htr.2.2.1.symm.trans (hy he).2⟩
  exact P.chart.subsingleton_near_collision ht locate hread'

/-- Diagonal excision finiteness when the MM6 diagonal face is witnessed by
solved passage packages centered at `0` via shifted time `y ↦ time y - time z`. -/
theorem finite_of_mm6_solvedPassage_diagonal_excision {X : Type*} [TopologicalSpace X]
    {K D C E M : Set X} (time : X → ℝ) (hK : IsCompact K) (hEK : E ⊆ K)
    (hD : IsClosed D) (hC : IsClosed C) (hclosed : E \ D = C ∩ (K \ D))
    (hmm6 : ∀ z ∈ K ∩ D, z ∈ M →
      ∃ (H : ℝ × ℝ → ℝ) (r : ℝ → ℝ) (P : MM6SolvedPassage H r),
        ContinuousAt time z ∧
        ∃ locate : ℝ → X, ∀ᶠ y in 𝓝 z, y ∈ E →
          y = locate (time y) ∧
            H (time y - time z, r (time y - time z)) =
              H (time y - time z, P.chart.pair (time y - time z)))
    (hother : ∀ z ∈ K ∩ D, z ∉ M → ∃ U ∈ 𝓝 z, (E ∩ U).Finite)
    (hisolated : ∀ z ∈ E \ D, ∃ U ∈ 𝓝 z, (E ∩ U).Subsingleton) : E.Finite := by
  refine finite_of_mm6_diagonal_excision time hK hEK hD hC hclosed ?_ hother hisolated
  intro z hz hm
  obtain ⟨H, r, P, ht, locate, hread⟩ := hmm6 z hz hm
  have h0 : (0 : ℝ) + time z = time z := zero_add (time z)
  let cShift : MM6HeightChart (time z) := h0 ▸ mm6ShiftTime P.chart (time z)
  have hval : ∀ s,
      cShift.height s (cShift.triple s) = H (s - time z, r (s - time z)) ∧
      cShift.height s (cShift.pair s) = H (s - time z, P.chart.pair (s - time z)) := by
    intro s
    have : ∀ (t : ℝ) (ht' : (0 : ℝ) + time z = t),
        (ht' ▸ mm6ShiftTime P.chart (time z)).height s
          ((ht' ▸ mm6ShiftTime P.chart (time z)).triple s) = H (s - time z, r (s - time z)) ∧
        (ht' ▸ mm6ShiftTime P.chart (time z)).height s
          ((ht' ▸ mm6ShiftTime P.chart (time z)).pair s) =
            H (s - time z, P.chart.pair (s - time z)) := by
      rintro _ rfl
      simp [mm6ShiftTime, P.height_eq, P.triple_eq]
    exact this (time z) h0
  refine ⟨cShift, ht, locate, ?_⟩
  filter_upwards [hread] with y hy he
  refine ⟨(hy he).1, ?_⟩
  rw [(hval (time y)).1, (hval (time y)).2]
  exact (hy he).2

/-- At the central collision time `s₀`, the triple and pair heights agree and
the fiber slope vanishes at `c.pair s₀`. -/
theorem mm6_center_collision_and_slope {s₀ : ℝ} (c : MM6HeightChart s₀) :
    c.height s₀ (c.triple s₀) = c.height s₀ (c.pair s₀) ∧
      deriv (c.height s₀) (c.pair s₀) = 0 :=
  ⟨congrArg (c.height s₀) c.collision, c.critical.self_of_nhds.deriv⟩

/-- Negating the height twice restores the height function, relative velocity,
and leading quadratic coefficient identically. -/
theorem mm6NegHeight_involutive {s₀ : ℝ} (c : MM6HeightChart s₀) (s x : ℝ) :
    (mm6NegHeight (mm6NegHeight c)).height s x = c.height s x ∧
    (mm6NegHeight (mm6NegHeight c)).speed = c.speed ∧
    mm6QuadraticCoeff (mm6NegHeight (mm6NegHeight c)) = mm6QuadraticCoeff c := by
  refine ⟨neg_neg (c.height s x), rfl, ?_⟩
  rw [(mm6NegHeight_invariants (mm6NegHeight c)).2, (mm6NegHeight_invariants c).2, neg_neg]

/-- Reversing outer time twice about `s₀` restores the height function,
relative velocity, and leading quadratic coefficient. -/
theorem mm6ReverseTime_involutive {s₀ : ℝ} (c : MM6HeightChart s₀) (s x : ℝ) :
    (mm6ReverseTime (mm6ReverseTime c)).height s x = c.height s x ∧
    (mm6ReverseTime (mm6ReverseTime c)).speed = c.speed ∧
    mm6QuadraticCoeff (mm6ReverseTime (mm6ReverseTime c)) = mm6QuadraticCoeff c := by
  refine ⟨by change c.height (2 * s₀ - (2 * s₀ - s)) x = _; ring_nf, ?_, ?_⟩
  · rw [(mm6ReverseTime_invariants (mm6ReverseTime c)).1, (mm6ReverseTime_invariants c).1, neg_neg]
  · rw [(mm6ReverseTime_invariants (mm6ReverseTime c)).2, (mm6ReverseTime_invariants c).2]

/-- Successive time shifts compose additively on heights while preserving
relative velocity and leading quadratic coefficient. -/
theorem mm6ShiftTime_compose {s₀ : ℝ} (c : MM6HeightChart s₀) (δ₁ δ₂ s x : ℝ) :
    (mm6ShiftTime (mm6ShiftTime c δ₁) δ₂).height s x =
      (mm6ShiftTime c (δ₁ + δ₂)).height s x ∧
    (mm6ShiftTime (mm6ShiftTime c δ₁) δ₂).speed = c.speed ∧
    mm6QuadraticCoeff (mm6ShiftTime (mm6ShiftTime c δ₁) δ₂) = mm6QuadraticCoeff c := by
  refine ⟨by change c.height (s - δ₂ - δ₁) x = c.height (s - (δ₁ + δ₂)) x; ring_nf, ?_, ?_⟩
  · rw [(mm6ShiftTime_invariants (mm6ShiftTime c δ₁) δ₂).1, (mm6ShiftTime_invariants c δ₁).1]
  · rw [(mm6ShiftTime_invariants (mm6ShiftTime c δ₁) δ₂).2, (mm6ShiftTime_invariants c δ₁).2]

/-- Scaling the height by `α ≠ 0` followed by `α⁻¹` restores the height,
relative velocity, and leading quadratic coefficient. -/
theorem mm6ScaleHeight_inv {s₀ : ℝ} (c : MM6HeightChart s₀) {α : ℝ} (hα : α ≠ 0) (s x : ℝ) :
    (mm6ScaleHeight (mm6ScaleHeight c hα) (inv_ne_zero hα)).height s x = c.height s x ∧
    (mm6ScaleHeight (mm6ScaleHeight c hα) (inv_ne_zero hα)).speed = c.speed ∧
    mm6QuadraticCoeff (mm6ScaleHeight (mm6ScaleHeight c hα) (inv_ne_zero hα)) =
      mm6QuadraticCoeff c := by
  refine ⟨by change α⁻¹ * (α * c.height s x) = _; field_simp [hα], rfl, ?_⟩
  rw [(mm6ScaleHeight_invariants (mm6ScaleHeight c hα) (inv_ne_zero hα)).2,
    (mm6ScaleHeight_invariants c hα).2]
  field_simp [hα]

/-- In an actual flag triple passage package, on a punctured neighborhood of
`0`, the triple stratum height differs from the moving R2 height and the
triple fiber point is noncritical. -/
theorem MM6PassageIsolationPackage.eventually_stratum_ne_critical {M : Type*}
    [TopologicalSpace M] [ChartedSpace FlagSourcePlane M]
    [IsManifold 𝓘(ℝ, FlagSourcePlane) ∞ M] {A : FlagFamily M} {q : A.multiple 3}
    (P : MM6PassageIsolationPackage A q) :
    ∀ᶠ s in 𝓝[≠] (0 : ℝ),
      P.tripleChart.height A (P.pick 0) s ≠ P.chart.height s (P.chart.pair s) ∧
        deriv (P.chart.height s) (P.chart.triple s) ≠ 0 := by
  have htr : Tendsto (fun s => (s, P.chart.triple s)) (𝓝 0) (𝓝 0) := by
    have h0 : P.chart.triple 0 = 0 := P.chart.collision.trans P.pair_zero
    exact tendsto_id.prodMk_nhds (by simpa [h0] using P.chart.triple_diff.continuousAt.tendsto)
  have huc : ∀ᶠ s in 𝓝[≠] (0 : ℝ),
      deriv (P.chart.height s) (P.chart.triple s) = 0 ↔ P.chart.triple s = P.chart.pair s :=
    eventually_nhdsWithin_of_eventually_nhds (htr.eventually P.unique_critical)
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds P.tracks_and_isolates,
    mm6_eventually_height_ne P.chart, mm6_eventually_triple_ne_pair P.chart, huc]
    with s htr' hne htp hcr
  refine ⟨by rw [htr'.2.2.1]; exact hne, fun hd => htp (hcr.mp hd)⟩

end MM6IncidenceAndExclusion

/-! ### Section 2: MM7 Endpoints, Boundary Placement, Local R1/R2 Clips & Product Cylinders -/

section MM7GeometricClips

open MM7Endpoints
open ProjectionBranch
open HeightGraph (Ambient)
open ExceptionalQuadruple (Plane planarDet)
open Gl2.Tangle

/-- Weighted ambient dilation by `1` is the identity. -/
theorem dilate_one (z : Ambient) : dilate 1 z = z := by
  ext <;> simp [dilate]

/-- Weighted ambient dilations form a multiplicative action of `ℝ` on
`Ambient`. -/
theorem dilate_mul (a b : ℝ) (z : Ambient) :
    dilate a (dilate b z) = dilate (a * b) z := by
  ext <;> simp [dilate, mul_pow] <;> ring

/-- Inverse law for weighted dilation by a nonzero scale. -/
theorem dilate_inv_left {a : ℝ} (ha : a ≠ 0) (z : Ambient) :
    dilate a⁻¹ (dilate a z) = z := by
  rw [dilate_mul, inv_mul_cancel₀ ha, dilate_one]

/-- Right inverse law for weighted dilation by a nonzero scale. -/
theorem dilate_inv_right {a : ℝ} (ha : a ≠ 0) (z : Ambient) :
    dilate a (dilate a⁻¹ z) = z := by
  rw [dilate_mul, mul_inv_cancel₀ ha, dilate_one]

/-- Smooth ambient dilations compose multiplicatively as diffeomorphisms. -/
theorem dilation_trans {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (dilation b hb).trans (dilation a ha) = dilation (a * b) (mul_pos ha hb) := by
  apply Diffeomorph.ext
  intro z
  exact dilate_mul a b z

/-- The inverse diffeomorphism of `dilation a ha` is `dilation a⁻¹`. -/
theorem dilation_symm {a : ℝ} (ha : 0 < a) :
    (dilation a ha).symm = dilation a⁻¹ (inv_pos.mpr ha) := by
  apply Diffeomorph.ext
  intro z
  rfl

/-- `dilation 1` is the identity diffeomorphism of `Ambient`. -/
theorem dilation_one : dilation 1 zero_lt_one = Diffeomorph.refl _ _ _ := by
  apply Diffeomorph.ext
  intro z
  exact dilate_one z

/-- Positive weighted dilation preserves strict positivity of the mirrored
crossing determinant at every depth parameter. -/
theorem placedMirror_det_pos_iff (scene : Scene) {a : ℝ} (ha : 0 < a) (u : ℝ) :
    0 < planarDet (deriv (scene.placedMirror a) u) (deriv (scene.placedMirror a) (-u)) ↔
      0 < scene.crossingDet u := by
  rw [scene.placedMirror_det a u, mul_pos_iff_of_pos_left (pow_pos ha 7)]

/-- Positive weighted dilation preserves strict negativity of the mirrored
crossing determinant at every depth parameter. -/
theorem placedMirror_det_neg_iff (scene : Scene) {a : ℝ} (ha : 0 < a) (u : ℝ) :
    planarDet (deriv (scene.placedMirror a) u) (deriv (scene.placedMirror a) (-u)) < 0 ↔
      scene.crossingDet u < 0 := by
  rw [scene.placedMirror_det a u]
  have ha7 : 0 < a ^ 7 := pow_pos ha 7
  constructor
  · intro h
    by_contra hle
    push Not at hle
    exact absurd h (not_lt_of_ge (mul_nonneg ha7.le hle))
  · intro h
    exact mul_neg_of_pos_of_neg ha7 h

/-- At any positive dilation scale, all three placed reference crossings retain
their exact signs (`+` on the curl, `-` and `+` on the bigon). -/
theorem placedMirror_crossing_signs {a : ℝ} (ha : 0 < a) :
    0 < planarDet (deriv (Scene.curl.placedMirror a) (1 / 4))
        (deriv (Scene.curl.placedMirror a) (-(1 / 4))) ∧
    planarDet (deriv (Scene.bigon.placedMirror a) (1 / 8))
        (deriv (Scene.bigon.placedMirror a) (-(1 / 8))) < 0 ∧
    0 < planarDet (deriv (Scene.bigon.placedMirror a) (1 / 4))
        (deriv (Scene.bigon.placedMirror a) (-(1 / 4))) := by
  obtain ⟨h1, h2, h3⟩ := Scene.crossing_signs
  exact ⟨(placedMirror_det_pos_iff .curl ha _).mpr h1,
    (placedMirror_det_neg_iff .bigon ha _).mpr h2,
    (placedMirror_det_pos_iff .bigon ha _).mpr h3⟩

/-- Composing weighted dilation with framed placement transforms the full
ordered defining coordinates of the relative MM7 model by the product linear
gauge on the central depth band `z.2 ^ 2 ≤ 1`. -/
theorem normal_framedPlacement_dilate {φ : ℝ → ℝ} {s a r κ : ℝ} (hk : κ ≠ 0)
    (hφ : φ s = a ^ 2 * r) (ε d : ℝ) (z : Ambient) (hu : z.2 ^ 2 ≤ 1) :
    HeightGraph.normal (MM7.framedModelHeight φ ε κ d) s
        (framedPlacement ε κ (d * s) (dilate a z)) =
      let n := HeightGraph.normal MM7.relativeHeight r z
      (ε * (a ^ 5 * n.1) / κ, a ^ 2 * n.2 / κ ^ 2) := by
  rw [normal_framedPlacement hk hφ ε d (dilate a z), normal_dilate a r z hu]

/-- For every MM7 recut, framed placement sends both source and target lifted
arcs to the identical lifted arc of the framed model. -/
theorem framedPlacement_recut_arc {φ : ℝ → ℝ} {s a κ : ℝ} (r : Recut) (hk : κ ≠ 0)
    (hφ : φ s = a ^ 2 * r.source.scene.level.1) (ε d u : ℝ) (hu : u ^ 2 ≤ 1) :
    framedPlacement ε κ (d * s) (dilate a (r.source.scene.arc u)) =
      framedPlacement ε κ (d * s) (dilate a (r.target.scene.arc u)) ∧
    framedPlacement ε κ (d * s) (dilate a (r.source.scene.arc u)) =
      HeightGraph.lift (MM7.framedModelHeight φ ε κ d) s
        (d * s + ε * a ^ 4 * r.source.scene.level.2, a * u / κ) :=
  ⟨by rw [r.same_scene], framedPlacement_arc r.source.scene hk hφ ε d u hu⟩

/-- Simultaneous framed placement of all four MM7 recuts inside an arbitrary
germ neighborhood `U ∈ 𝓝 0`, with exact lift identification on `[-1, 1]`. -/
theorem exists_framed_recut_placement {φ : ℝ → ℝ} (hφ : ContDiffAt ℝ ∞ φ 0)
    (hφ0 : φ 0 = 0) (hφD : deriv φ 0 ≠ 0) (ε : ℝ) {κ : ℝ} (hk : κ ≠ 0) (d : ℝ)
    {U : Set (ℝ × Ambient)} (hU : U ∈ 𝓝 0) :
    ∃ a > 0, ∃ time : Scene → ℝ, ∀ r : Recut,
      φ (time r.source.scene) = a ^ 2 * r.source.scene.level.1 ∧
      time r.source.scene = time r.target.scene ∧
      ∀ u ∈ Icc (-1 : ℝ) 1,
        (time r.source.scene,
          framedPlacement ε κ (d * time r.source.scene) (dilate a (r.source.scene.arc u))) ∈ U ∧
        framedPlacement ε κ (d * time r.source.scene) (dilate a (r.source.scene.arc u)) =
          HeightGraph.lift (MM7.framedModelHeight φ ε κ d) (time r.source.scene)
            (d * time r.source.scene + ε * a ^ 4 * r.source.scene.level.2, a * u / κ) := by
  obtain ⟨a, ha, time, hplace⟩ := exists_framed_scene_placement hφ hφ0 hφD ε κ d hU
  refine ⟨a, ha, time, fun r => ?_⟩
  obtain ⟨hφr, hmem⟩ := hplace r.source.scene
  refine ⟨hφr, congrArg time r.same_scene, fun u hu => ⟨hmem u hu, ?_⟩⟩
  have hu2 : u ^ 2 ≤ 1 := by
    have h1 : -1 ≤ u := hu.1
    have h2 : u ≤ 1 := hu.2
    nlinarith
  exact framedPlacement_arc r.source.scene hk hφr ε d u hu2

/-- The lower-strip diffeomorphism `bottomChart` from a parameter to itself is
the identity diffeomorphism. -/
theorem bottomChart_refl {s : ℝ} (h : |s| ≤ 1 / 4) :
    bottomChart s s h h = Diffeomorph.refl _ _ _ := by
  ext p
  · change p.1 * bottomCoefficient s p.2 / bottomCoefficient s p.2 = p.1
    have hneg : bottomCoefficient s p.2 ≠ 0 := by
      have hsy : Real.smoothTransition (2 - p.2) * s * p.2 ≤ |p.2| / 4 := by
        calc
          _ ≤ |Real.smoothTransition (2 - p.2) * s * p.2| := le_abs_self _
          _ ≤ 1 * (1 / 4) * |p.2| := by
            rw [abs_mul, abs_mul, abs_of_nonneg (Real.smoothTransition.nonneg _)]
            gcongr
            exact Real.smoothTransition.le_one _
          _ = |p.2| / 4 := by ring
      unfold bottomCoefficient
      have : -1 / 16 - p.2 ^ 2 + Real.smoothTransition (2 - p.2) * s * p.2 < 0 := by
        nlinarith [sq_nonneg (|p.2| - 1 / 8), sq_abs p.2]
      exact ne_of_lt this
    exact mul_div_cancel_right₀ p.1 hneg
  · rfl

/-- Inverting `bottomChart s₀ s₁` yields `bottomChart s₁ s₀`. -/
theorem bottomChart_symm {s₀ s₁ : ℝ} (h₀ : |s₀| ≤ 1 / 4) (h₁ : |s₁| ≤ 1 / 4) :
    (bottomChart s₀ s₁ h₀ h₁).symm = bottomChart s₁ s₀ h₁ h₀ := by
  ext p <;> rfl

/-- The lower-strip charts compose as a transitive groupoid on `[-1/4, 1/4]`. -/
theorem bottomChart_trans {s₀ s₁ s₂ : ℝ} (h₀ : |s₀| ≤ 1 / 4) (h₁ : |s₁| ≤ 1 / 4)
    (h₂ : |s₂| ≤ 1 / 4) :
    (bottomChart s₀ s₁ h₀ h₁).trans (bottomChart s₁ s₂ h₁ h₂) = bottomChart s₀ s₂ h₀ h₂ := by
  ext p
  · change (p.1 * bottomCoefficient s₁ p.2 / bottomCoefficient s₀ p.2) *
        bottomCoefficient s₂ p.2 / bottomCoefficient s₁ p.2 =
      p.1 * bottomCoefficient s₂ p.2 / bottomCoefficient s₀ p.2
    have h1ne : bottomCoefficient s₁ p.2 ≠ 0 := by
      have hsy : Real.smoothTransition (2 - p.2) * s₁ * p.2 ≤ |p.2| / 4 := by
        calc
          _ ≤ |Real.smoothTransition (2 - p.2) * s₁ * p.2| := le_abs_self _
          _ ≤ 1 * (1 / 4) * |p.2| := by
            rw [abs_mul, abs_mul, abs_of_nonneg (Real.smoothTransition.nonneg _)]
            gcongr
            exact Real.smoothTransition.le_one _
          _ = |p.2| / 4 := by ring
      unfold bottomCoefficient
      exact ne_of_lt (by nlinarith [sq_nonneg (|p.2| - 1 / 8), sq_abs p.2])
    field_simp [h1ne]
  · rfl

/-- The lower-strip chart starting from `Scene.strand` transports the mirrored
strand arc to any lower-strip parameter `|s₁| ≤ 1/4` while fixing the planar
depth collar `y ≥ 2`. -/
theorem bottomChart_from_strand {s₁ : ℝ} (h₁ : |s₁| ≤ 1 / 4) (u : ℝ) :
    bottomChart Scene.strand.level.1 s₁ (by norm_num [Scene.level]) h₁
        (Scene.strand.mirror u) =
      ((ExceptionalBranchMovies.strand MM7.relativeHeight s₁ (-1 / 16) u).2,
        (ExceptionalBranchMovies.strand MM7.relativeHeight s₁ (-1 / 16) u).1) :=
  bottomChart_maps Scene.strand.level.1 s₁ (by norm_num [Scene.level]) h₁ u

/-- All three MM7 reference scenes are strictly regular: none of them occurs at
a branch level or a two-sheet tangency level. -/
theorem mm7_scenes_regular (scene : Scene) :
    ¬ BranchLevel scene.level.1 scene.level.2 ∧
      ¬ TangencyLevel scene.level.1 scene.level.2 := by
  rw [branchLevel_iff]
  have hs : scene.level.1 ≤ 1 / 4 := by cases scene <;> norm_num [Scene.level]
  have ht : scene.level.2 ≤ 1 / 4 := by cases scene <;> norm_num [Scene.level]
  rw [tangencyLevel_iff hs ht]
  cases scene <;> norm_num [Scene.level]

/-- The smooth upper-crossing depth formula `upperCrossingDepth` recovers the
exact unique overpass `1 / 4` of `Scene.curl` (`MM7Endpoints` ↔ `MM7LocalClips`). -/
theorem upperCrossingDepth_curl :
    upperCrossingDepth Scene.curl.level.1 Scene.curl.level.2 = 1 / 4 := by
  have hiff := upper_crossing_iff (s := Scene.curl.level.1) (t := Scene.curl.level.2)
    (by norm_num [Scene.level]) (by norm_num [Scene.level]) (by norm_num [Scene.level]) (1 / 4)
  have hov : Scene.curl.OverDepth (1 / 4) := (Scene.overDepths .curl (1 / 4)).mpr rfl
  have hEq : ExceptionalBranchMovies.strand MM7.relativeHeight
      Scene.curl.level.1 Scene.curl.level.2 (1 / 4) =
      ExceptionalBranchMovies.strand MM7.relativeHeight
      Scene.curl.level.1 Scene.curl.level.2 (-(1 / 4)) := by
    have hrel : MM7.relativeHeight (Scene.curl.level.1, (1 / 4 : ℝ)) = Scene.curl.level.2 := by
      rw [MM7.relativeHeight_eq _ _ (by norm_num)]
      norm_num [Scene.level, MM7.height]
    simp only [ExceptionalBranchMovies.strand, MM7.even_relativeHeight, neg_sq, hrel, sub_self,
      zero_mul]
  exact (hiff.mp ⟨by norm_num, hEq⟩).symm

/-- On `Scene.curl`, the upper-crossing characterization of `MM7LocalClips`
coincides with `Scene.OverDepth` of `MM7Endpoints`. -/
theorem upper_crossing_iff_curl_overDepth (u : ℝ) :
    (0 < u ∧ Scene.curl.plane u = Scene.curl.plane (-u)) ↔ Scene.curl.OverDepth u := by
  have h1 := upper_crossing_iff (s := Scene.curl.level.1) (t := Scene.curl.level.2)
    (by norm_num [Scene.level]) (by norm_num [Scene.level]) (by norm_num [Scene.level]) u
  rw [upperCrossingDepth_curl] at h1
  exact h1.trans (Scene.overDepths .curl u).symm

/-- The local R2 clip chart maps the negative-depth and positive-depth branches
of `Scene.bigon` onto the lower and upper sheets of `ExceptionalModel.ordinary .r2`
at translated height `9 / 16384 > 0`. -/
theorem r2Chart_bigon_sheets (u : ℝ) (hu : 0 < u) (hcore : u ^ 2 ≤ 1) :
    r2Chart Scene.bigon.level.1 (Scene.bigon.arc (-u)) =
      (ExceptionalModel.ordinary .r2).sheet 0 (0 : Fin 2) (9 / 16384, u ^ 2 - 5 / 128) ∧
    r2Chart Scene.bigon.level.1 (Scene.bigon.arc u) =
      (ExceptionalModel.ordinary .r2).sheet 0 (1 : Fin 2) (9 / 16384, u ^ 2 - 5 / 128) := by
  have ht : Scene.bigon.level.2 + Scene.bigon.level.1 ^ 2 / 4 = 9 / 16384 := by
    norm_num [Scene.level]
  have hs : Scene.bigon.level.1 / 2 = 5 / 128 := by norm_num [Scene.level]
  refine ⟨?_, ?_⟩
  · simpa only [Scene.arc, ht, hs] using
      r2Chart_lower Scene.bigon.level.1 Scene.bigon.level.2 u hu hcore
  · simpa only [Scene.arc, ht, hs] using
      r2Chart_upper Scene.bigon.level.1 Scene.bigon.level.2 u hu hcore

/-- At both actual crossings `u = 1 / 8` and `u = 1 / 4` of `Scene.bigon`, the
R2 clip chart sends the underpass and overpass to the exact same projected point
on the `0`- and `1`-sheets of `ExceptionalModel.ordinary .r2`. -/
theorem r2Chart_bigon_crossings_aligned :
    ((r2Chart Scene.bigon.level.1 (Scene.bigon.arc (-(1 / 8)))).1 =
      (r2Chart Scene.bigon.level.1 (Scene.bigon.arc (1 / 8))).1 ∧
     (r2Chart Scene.bigon.level.1 (Scene.bigon.arc (-(1 / 8)))).2 = 0 ∧
     (r2Chart Scene.bigon.level.1 (Scene.bigon.arc (1 / 8))).2 = 1) ∧
    ((r2Chart Scene.bigon.level.1 (Scene.bigon.arc (-(1 / 4)))).1 =
      (r2Chart Scene.bigon.level.1 (Scene.bigon.arc (1 / 4))).1 ∧
     (r2Chart Scene.bigon.level.1 (Scene.bigon.arc (-(1 / 4)))).2 = 0 ∧
     (r2Chart Scene.bigon.level.1 (Scene.bigon.arc (1 / 4))).2 = 1) := by
  obtain ⟨hl1, hu1⟩ := r2Chart_bigon_sheets (1 / 8) (by norm_num) (by norm_num)
  obtain ⟨hl2, hu2⟩ := r2Chart_bigon_sheets (1 / 4) (by norm_num) (by norm_num)
  rw [hl1, hu1, hl2, hu2]
  simp [ExceptionalModel.ordinary, ExceptionalModel.doubleGraph]
  norm_num

/-- On both branches of `Scene.bigon` (`0 < u ≤ 1`), the defining normal map
`r2Normal` vanishes identically on the R2-charted lifted arc. -/
theorem r2Normal_vanishes_on_bigon_arc (u : ℝ) (hu : 0 < u) (hcore : u ^ 2 ≤ 1) :
    r2Normal false (r2Chart Scene.bigon.level.1 (Scene.bigon.arc (-u))) = 0 ∧
    r2Normal true (r2Chart Scene.bigon.level.1 (Scene.bigon.arc u)) = 0 := by
  have hy_neg : 0 < (Scene.bigon.arc (-u)).1.2.1 := by
    change 0 < (-u) ^ 2
    rw [neg_sq]
    exact sq_pos_of_pos hu
  have hy_pos : 0 < (Scene.bigon.arc u).1.2.1 := by
    change 0 < u ^ 2
    exact sq_pos_of_pos hu
  have hne_neg : (Scene.bigon.arc (-u)).2 + (-1) * Real.sqrt (Scene.bigon.arc (-u)).1.2.1 ≠ 0 := by
    simp only [Scene.arc, HeightGraph.lift, HeightGraph.projection, neg_sq, Real.sqrt_sq hu.le]
    linarith
  have hne_pos : (Scene.bigon.arc u).2 + 1 * Real.sqrt (Scene.bigon.arc u).1.2.1 ≠ 0 := by
    simp only [Scene.arc, HeightGraph.lift, HeightGraph.projection, Real.sqrt_sq hu.le]
    linarith
  have hn_neg : HeightGraph.normal MM7.relativeHeight Scene.bigon.level.1
      (Scene.bigon.arc (-u)) = 0 := by
    rw [HeightGraph.normal_eq_zero_iff MM7.smooth_relativeHeight]
    exact ⟨(Scene.bigon.level.2, -u), rfl⟩
  have hn_pos : HeightGraph.normal MM7.relativeHeight Scene.bigon.level.1
      (Scene.bigon.arc u) = 0 := by
    rw [HeightGraph.normal_eq_zero_iff MM7.smooth_relativeHeight]
    exact ⟨(Scene.bigon.level.2, u), rfl⟩
  refine ⟨?_, ?_⟩
  · rw [r2Normal_r2Chart Scene.bigon.level.1 false _ hy_neg
      (by simpa [Scene.arc, HeightGraph.lift] using hcore) (by simpa using hne_neg), hn_neg]
    simp [r2NormalGauge]
  · rw [r2Normal_r2Chart Scene.bigon.level.1 true _ hy_pos
      (by simpa [Scene.arc, HeightGraph.lift] using hcore) (by simpa using hne_pos), hn_pos]
    simp [r2NormalGauge]

/-- The triangular normal gauge `r1NormalGauge` of the signed R1 clip chart is
bijective whenever the positive-scale condition `0 < ε * (z.1.2.1 - s)` holds. -/
theorem r1NormalGauge_bijective (s ε : ℝ) (z : Ambient)
    (hscale : 0 < ε * (z.1.2.1 - s)) :
    Bijective (r1NormalGauge s ε z) := by
  let c := ε * (z.1.2.1 - s)
  have hc : c ≠ 0 := hscale.ne'
  have hsq : Real.sqrt c ≠ 0 := (Real.sqrt_pos.2 hscale).ne'
  constructor
  · intro p q h
    have h2 : c * p.2 = c * q.2 := congrArg Prod.snd h
    have hp2 : p.2 = q.2 := mul_left_cancel₀ hc h2
    have h1 : Real.sqrt c * (p.1 + p.2 * z.2 ^ 3) = Real.sqrt c * (q.1 + q.2 * z.2 ^ 3) :=
      congrArg Prod.fst h
    have h1' := mul_left_cancel₀ hsq h1
    rw [hp2] at h1'
    exact Prod.ext (by linarith) hp2
  · intro p
    let n₂ := p.2 / c
    let n₁ := p.1 / Real.sqrt c - n₂ * z.2 ^ 3
    refine ⟨(n₁, n₂), ?_⟩
    change (Real.sqrt c * (n₁ + n₂ * z.2 ^ 3), c * n₂) = p
    ext
    · dsimp only [n₁, n₂]
      field_simp [hsq]
      ring
    · dsimp only [n₂]
      field_simp [hc]

/-- On `Scene.curl` (`s = -1/16 < 0`), the entire central depth band `u ^ 2 ≤ 1`
lies inside the source of `r1Chart (-1/16) 1` and maps onto the positive
quadratic R1 branch model with vanishing R1 normal coordinates. -/
theorem r1Chart_curl_arc (u : ℝ) (hcore : u ^ 2 ≤ 1) :
    Scene.curl.arc u ∈ (r1Chart Scene.curl.level.1 1 (by norm_num)).source ∧
    r1Chart Scene.curl.level.1 1 (by norm_num) (Scene.curl.arc u) =
      HeightGraph.lift (r1Height 1) 0
        (Scene.curl.level.2, Real.sqrt (u ^ 2 + 1 / 16) * u) ∧
    HeightGraph.normal (r1Height 1) 0 (r1Coords Scene.curl.level.1 1 (Scene.curl.arc u)) = 0 := by
  have hscale : 0 < (1 : ℝ) * (u ^ 2 - Scene.curl.level.1) := by
    norm_num [Scene.level]; positivity
  have hmono : 0 < (1 : ℝ) * (2 * u ^ 2 - Scene.curl.level.1) := by
    norm_num [Scene.level]; positivity
  have hsrc : Scene.curl.arc u ∈ (r1Chart Scene.curl.level.1 1 (by norm_num)).source := by
    change 0 < (1 : ℝ) * (u ^ 2 - Scene.curl.level.1) ∧
      0 < (1 : ℝ) * (2 * u ^ 2 - Scene.curl.level.1)
    exact ⟨hscale, hmono⟩
  have hlift := r1Chart_lift Scene.curl.level.1 1 Scene.curl.level.2 u (by norm_num) hscale hcore
  have hnorm := r1Normal_r1Coords Scene.curl.level.1 1 (Scene.curl.arc u) (by norm_num)
    (by simpa [Scene.arc, HeightGraph.lift, HeightGraph.projection] using hscale)
    (by simpa [Scene.arc, HeightGraph.lift] using hcore)
  have hzero : HeightGraph.normal MM7.relativeHeight Scene.curl.level.1 (Scene.curl.arc u) = 0 := by
    rw [HeightGraph.normal_eq_zero_iff MM7.smooth_relativeHeight]
    exact ⟨(Scene.curl.level.2, u), rfl⟩
  rw [hzero] at hnorm
  refine ⟨hsrc, ?_, ?_⟩
  · have hsimp : (1 : ℝ) * (u ^ 2 - Scene.curl.level.1) = u ^ 2 + 1 / 16 := by
      norm_num [Scene.level]
    simpa only [Scene.arc, hsimp] using hlift
  · simpa [r1NormalGauge, Prod.zero_eq_mk] using hnorm

/-- On `Scene.bigon` (`s = 5/64 > 0`), the branch point (`u = 0`) lies inside
the source of the negative-sign R1 chart `r1Chart (5/64) (-1)` and maps to the
origin of the negative quadratic R1 branch model. -/
theorem r1Chart_bigon_branch_point :
    Scene.bigon.arc 0 ∈ (r1Chart Scene.bigon.level.1 (-1) (by norm_num)).source ∧
    r1Chart Scene.bigon.level.1 (-1) (by norm_num) (Scene.bigon.arc 0) =
      HeightGraph.lift (r1Height (-1)) 0 (Scene.bigon.level.2, 0) := by
  have hscale : 0 < (-1 : ℝ) * ((0 : ℝ) ^ 2 - Scene.bigon.level.1) := by
    norm_num [Scene.level]
  have hmono : 0 < (-1 : ℝ) * (2 * (0 : ℝ) ^ 2 - Scene.bigon.level.1) := by
    norm_num [Scene.level]
  refine ⟨?_, ?_⟩
  · change 0 < (-1 : ℝ) * ((0 : ℝ) ^ 2 - Scene.bigon.level.1) ∧
      0 < (-1 : ℝ) * (2 * (0 : ℝ) ^ 2 - Scene.bigon.level.1)
    exact ⟨hscale, hmono⟩
  · simpa [Scene.arc] using
      r1Chart_lift Scene.bigon.level.1 (-1) Scene.bigon.level.2 0 (by norm_num) hscale (by norm_num)

/-- The four ribbon labels of `MM7ProductCylinder.refined` are surjective,
witnessed by the four explicit depth marks. -/
theorem mm7_refined_surjective : Surjective ProductCylinder.refined :=
  fun b => ⟨ProductCylinder.mark b, ProductCylinder.mark_label b⟩

/-- The four depth marks of `MM7ProductCylinder` are pairwise distinct. -/
theorem mm7_mark_injective : Function.Injective ProductCylinder.mark := by
  intro a b h
  have := congrArg ProductCylinder.refined h
  simpa only [ProductCylinder.mark_label] using this

/-- The coarse returning-arc predicate selects precisely the three internal
marks and rejects the external mark. -/
theorem mm7_coarse_on_marks :
    ProductCylinder.coarse (ProductCylinder.mark (.inl true)) = false ∧
    ProductCylinder.coarse (ProductCylinder.mark (.inl false)) = true ∧
    ProductCylinder.coarse (ProductCylinder.mark (.inr true)) = true ∧
    ProductCylinder.coarse (ProductCylinder.mark (.inr false)) = true := by
  norm_num [ProductCylinder.coarse, ProductCylinder.mark]

/-- Along the stationary recut path `Recut.path`, every depth mark retains its
exact refined ribbon label at all times `t ∈ [0, 1]`. -/
theorem mm7_carried_mark_label (r : Recut) (t : unitInterval) (b : Bool ⊕ Bool) :
    ProductCylinder.refined
        ((Recut.path (t, r.source.scene.arc (ProductCylinder.mark b))).2) = b := by
  rw [ProductCylinder.carried_depth r t (ProductCylinder.mark b), ProductCylinder.mark_label]

section ProductCylinderAlgebra

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {R : Type} [CommRing R] {P : Gl2.Pigments R} {k : Type}
  [CommRing k] [Algebra k R] [Invertible (2 : R)]

/-- Evaluating `firstBlockAlong` along the carried depth map of the stationary
recut path `Recut.path` reproduces `firstBlock` identically at every `t ∈ [0, 1]`. -/
theorem mm7_firstBlockAlong_carried_depth (t : unitInterval) :
    ProductCylinder.firstBlockAlong (P := P) (k := k)
        (fun u => (Recut.path (t, Recut.e1.source.scene.arc u)).2) =
      ProductCylinder.firstBlock (P := P) (k := k) := by
  have hc : (fun u => (Recut.path (t, Recut.e1.source.scene.arc u)).2) = id :=
    funext fun u => ProductCylinder.carried_depth .e1 t u
  rw [hc]

/-- Evaluating `bigonBlockAlong` along the carried depth map of the stationary
recut path `Recut.path` reproduces `bigonBlock` identically at every `t ∈ [0, 1]`. -/
theorem mm7_bigonBlockAlong_carried_depth (t : unitInterval) :
    ProductCylinder.bigonBlockAlong (P := P) (k := k)
        (fun u => (Recut.path (t, Recut.e2.source.scene.arc u)).2) =
      ProductCylinder.bigonBlock (P := P) (k := k) := by
  have hc : (fun u => (Recut.path (t, Recut.e2.source.scene.arc u)).2) = id :=
    funext fun u => ProductCylinder.carried_depth .e2 t u
  rw [hc]

/-- The geometrically read chain map `firstMap` equals the algebraic subdivision
cylinder `e1.iso.hom` and is therefore an isomorphism. -/
theorem mm7_firstMap_eq_e1 :
    ProductCylinder.firstMap (P := P) (k := k) =
      (MovieTool.MM7Recut.e1 (P := P) (k := k)).iso.hom :=
  ProductCylinder.ofEntries_eq _ _ ProductCylinder.firstBlock_eq

/-- `ProductCylinder.firstMap` is an isomorphism in `Cx (FoamCat P k Unit)`. -/
theorem mm7_isIso_firstMap : IsIso (ProductCylinder.firstMap (P := P) (k := k)) := by
  rw [mm7_firstMap_eq_e1]
  infer_instance

/-- The geometrically read chain map `bigonMap` equals the algebraic bigon
cylinder `e2.iso.hom` and is therefore an isomorphism. -/
theorem mm7_bigonMap_eq_e2 :
    ProductCylinder.bigonMap (P := P) (k := k) =
      (MovieTool.MM7Recut.e2 (P := P) (k := k)).iso.hom :=
  ProductCylinder.ofEntries_eq _ _ ProductCylinder.bigonBlock_eq

/-- `ProductCylinder.bigonMap` is an isomorphism in `Cx (FoamCat P k Unit)`. -/
theorem mm7_isIso_bigonMap : IsIso (ProductCylinder.bigonMap (P := P) (k := k)) := by
  rw [mm7_bigonMap_eq_e2]
  infer_instance

/-- Exact blackboard self-writhe of each of the six MM7 presentations on the
unique oriented branch component. -/
theorem mm7_presentation_selfWrithe (p : Presentation) (ref : ℤ) (i : Fin 1) :
    (p.decorated (P := P) (k := k) ref).decoration.selfWrithe i =
      match p.scene with
      | .strand => 0
      | .curl => 1
      | .bigon => 0 := by
  have hsum : (p.decorated (P := P) (k := k) ref).decoration.selfWrithe i =
      ((List.ofFn (Movie.Diagram.crossingSign (p.diagram (P := P) (k := k)))).map
        CrossingSign.value).sum := by
    rw [List.map_ofFn, List.sum_ofFn]
    simp [Presentation.decorated, DiagramDecoration.selfWrithe,
      DiagramDecoration.crossingContribution, Subsingleton.elim (0 : Fin 1) i]
  rw [hsum, p.signs]
  cases p.scene <;> rfl

/-- Every MM7 recut preserves the crossing-sign list, the scene, and the total
framing ledger on the unique component. -/
theorem mm7_recut_preserves_signs_and_ledger (r : Recut) (ref : ℤ) (i : Fin 1) :
    List.ofFn (Movie.Diagram.crossingSign (r.source.diagram (P := P) (k := k))) =
      List.ofFn (Movie.Diagram.crossingSign (r.target.diagram (P := P) (k := k))) ∧
    (r.source.decorated (P := P) (k := k) ref).ledger.total i = ref ∧
    (r.target.decorated (P := P) (k := k) ref).ledger.total i = ref := by
  refine ⟨?_, r.source.total ref i, r.target.total ref i⟩
  rw [r.source.signs, r.target.signs, r.same_scene]

/-- Packaged MM7 geometric-clips unification structure combining endpoints,
boundary dilation placement, local R1/R2 clip charts, bottom-strip transport,
and stationary product-cylinder chain isomorphisms. -/
structure MM7GeometricClipsPackage (P : Gl2.Pigments R) (k : Type) [CommRing k]
    [Algebra k R] [Invertible (2 : R)] where
  /-- Framing transports for all four recuts at every closure reference. -/
  recutFraming : ∀ (r : Recut) (ref : ℤ),
    BlackboardTransport (r.source.decorated (P := P) (k := k) ref) (r.target.decorated ref)
  /-- Stationary product-cylinder chain map for the curl subdivision recut. -/
  curlCylinder : ProductCylinder.firstSource (P := P) (k := k) ⟶ ProductCylinder.firstTarget
  /-- Stationary product-cylinder chain map for the bigon recut. -/
  bigonCylinder : ProductCylinder.bigonSource (P := P) (k := k) ⟶ ProductCylinder.bigonTarget
  /-- Isomorphism certificate for `curlCylinder`. -/
  isIso_curlCylinder : IsIso curlCylinder
  /-- Isomorphism certificate for `bigonCylinder`. -/
  isIso_bigonCylinder : IsIso bigonCylinder
  /-- Regularity of all three MM7 reference scenes. -/
  scenes_regular : ∀ scene : Scene,
    ¬ BranchLevel scene.level.1 scene.level.2 ∧ ¬ TangencyLevel scene.level.1 scene.level.2
  /-- Positive dilation preserves all three actual crossing signs. -/
  dilation_crossing_signs : ∀ {a : ℝ}, 0 < a →
    0 < planarDet (deriv (Scene.curl.placedMirror a) (1 / 4))
        (deriv (Scene.curl.placedMirror a) (-(1 / 4))) ∧
    planarDet (deriv (Scene.bigon.placedMirror a) (1 / 8))
        (deriv (Scene.bigon.placedMirror a) (-(1 / 8))) < 0 ∧
    0 < planarDet (deriv (Scene.bigon.placedMirror a) (1 / 4))
        (deriv (Scene.bigon.placedMirror a) (-(1 / 4)))
  /-- Local R2 chart alignment of both crossings of `Scene.bigon`. -/
  r2_alignment :
    ((r2Chart Scene.bigon.level.1 (Scene.bigon.arc (-(1 / 8)))).1 =
      (r2Chart Scene.bigon.level.1 (Scene.bigon.arc (1 / 8))).1 ∧
     (r2Chart Scene.bigon.level.1 (Scene.bigon.arc (-(1 / 8)))).2 = 0 ∧
     (r2Chart Scene.bigon.level.1 (Scene.bigon.arc (1 / 8))).2 = 1) ∧
    ((r2Chart Scene.bigon.level.1 (Scene.bigon.arc (-(1 / 4)))).1 =
      (r2Chart Scene.bigon.level.1 (Scene.bigon.arc (1 / 4))).1 ∧
     (r2Chart Scene.bigon.level.1 (Scene.bigon.arc (-(1 / 4)))).2 = 0 ∧
     (r2Chart Scene.bigon.level.1 (Scene.bigon.arc (1 / 4))).2 = 1)
  /-- Local R1 chart immersion of the entire central curl arc. -/
  r1_curl_immersion : ∀ u : ℝ, u ^ 2 ≤ 1 →
    Scene.curl.arc u ∈ (r1Chart Scene.curl.level.1 1 (by norm_num)).source

/-- Canonical realization of `MM7GeometricClipsPackage`. -/
def mm7GeometricClipsPackage : MM7GeometricClipsPackage P k where
  recutFraming r ref := r.framing ref
  curlCylinder := ProductCylinder.firstMap
  bigonCylinder := ProductCylinder.bigonMap
  isIso_curlCylinder := mm7_isIso_firstMap
  isIso_bigonCylinder := mm7_isIso_bigonMap
  scenes_regular := mm7_scenes_regular
  dilation_crossing_signs ha := placedMirror_crossing_signs ha
  r2_alignment := r2Chart_bigon_crossings_aligned
  r1_curl_immersion u hu := (r1Chart_curl_arc u hu).1

/-- All actual overpasses of all three MM7 reference scenes lie strictly
inside the central depth band `(0, 1)`, and `Scene.strand` is crossingless. -/
theorem mm7_overDepths_in_unit_core (scene : Scene) (u : ℝ) (hu : scene.OverDepth u) :
    0 < u ∧ u < 1 := by
  rw [scene.overDepths] at hu
  cases scene
  · exact hu.elim
  · rw [hu]; norm_num
  · rcases hu with rfl | rfl <;> norm_num

/-- At scale `0`, every placed MM7 scene collapses to the origin; at scale `1`,
it recovers the unscaled `(level.1, arc u)`. -/
theorem mm7_placed_at_zero_and_one (scene : Scene) (u : ℝ) :
    scene.placed 0 u = 0 ∧ scene.placed 1 u = (scene.level.1, scene.arc u) := by
  refine ⟨by simp [Scene.placed, dilate, Prod.zero_eq_mk], ?_⟩
  simp only [Scene.placed, one_pow, one_mul, dilate_one]

/-- Every lower-strip chart `bottomChart` fixes the planar depth collar
`{p : Plane | 2 ≤ p.2}` pointwise in both forward and inverse directions,
hence maps the collar onto itself. -/
theorem mm7_bottomChart_preserves_collar {s₀ s₁ : ℝ} (h₀ : |s₀| ≤ 1 / 4) (h₁ : |s₁| ≤ 1 / 4) :
    bottomChart s₀ s₁ h₀ h₁ '' {p : Plane | 2 ≤ p.2} = {p : Plane | 2 ≤ p.2} := by
  ext p
  constructor
  · rintro ⟨q, hq, rfl⟩
    rwa [bottomChart_fixed s₀ s₁ h₀ h₁ q hq]
  · intro hp
    exact ⟨p, hp, bottomChart_fixed s₀ s₁ h₀ h₁ p hp⟩

/-- On both positive and negative branches of `Scene.bigon` (`0 < u`), the
local R2 clip coordinates and their inverse cancel identically. -/
theorem mm7_r2Chart_roundtrip_bigon (u : ℝ) (hu : 0 < u) :
    r2CoordsInv Scene.bigon.level.1 (r2Coords Scene.bigon.level.1 (Scene.bigon.arc u)) =
      Scene.bigon.arc u ∧
    r2CoordsInv Scene.bigon.level.1 (r2Coords Scene.bigon.level.1 (Scene.bigon.arc (-u))) =
      Scene.bigon.arc (-u) := by
  have hpos : (Scene.bigon.arc u) ∈ (r2Chart Scene.bigon.level.1).source := by
    change 0 < u ^ 2
    exact sq_pos_of_pos hu
  have hneg : (Scene.bigon.arc (-u)) ∈ (r2Chart Scene.bigon.level.1).source := by
    change 0 < (-u) ^ 2
    rw [neg_sq]
    exact sq_pos_of_pos hu
  exact ⟨(r2Chart Scene.bigon.level.1).left_inv hpos,
    (r2Chart Scene.bigon.level.1).left_inv hneg⟩

/-- On the entire central depth band `u ^ 2 ≤ 1` of `Scene.curl`, the local
R1 clip coordinates and their inverse cancel identically. -/
theorem mm7_r1Chart_roundtrip_curl (u : ℝ) (hcore : u ^ 2 ≤ 1) :
    r1CoordsInv Scene.curl.level.1 1 (r1Coords Scene.curl.level.1 1 (Scene.curl.arc u)) =
      Scene.curl.arc u :=
  (r1Chart Scene.curl.level.1 1 (by norm_num)).left_inv (r1Chart_curl_arc u hcore).1

omit [Invertible (2 : R)] in
/-- Exact support characterization of the stationary product-cylinder readout
entries `firstEntry` and `bigonEntry`. -/
theorem mm7_product_cylinder_entries_eq (i j : Bool)
    (col₁ : Bool → Bool) (col₂ col₃ : Bool ⊕ Bool → Bool) :
    ProductCylinder.firstEntry (R := R) i col₁ col₂ =
      Web.chi ((MovieTool.MM7Recut.firstWeb i).Adm col₁ ∧
        col₂ = MovieTool.MM7Recut.extendReturning col₁) ∧
    ProductCylinder.bigonEntry (R := R) i j col₂ col₃ =
      Web.chi ((MovieTool.Bent.resolution false i j).Adm col₂ ∧ col₂ = col₃) :=
  ⟨Web.chi_congr (and_congr_right fun _ => ProductCylinder.same_first col₁ col₂),
   Web.chi_congr (and_congr_right fun _ => ProductCylinder.same_bigon col₂ col₃)⟩

end ProductCylinderAlgebra

end MM7GeometricClips

/-! ### Section 3: MM8 Mixed Morse, Separate Sheet, Incidence, Exclusion & MM9 Overlap -/

section MM8AndMM9Geometry

/-- Complete mixed Morse splitting and physical-height inversion chart for a
separate-sheet pullback `F : (ℝ × ℝ) × ℝ → ℝ` (combining
`MM8MixedMorseCoordinates` and `MM8GeometricIncidence`). -/
structure MM8MixedMorseChart (F : (ℝ × ℝ) × ℝ → ℝ) where
  /-- Fiber-preserving Morse splitting diffeomorphism. -/
  ψ : OpenPartialHomeomorph ((ℝ × ℝ) × ℝ)
    ((ℝ × ℝ) × EuclideanSpace ℝ (Fin (Module.finrank ℝ ℝ)))
  /-- Critical-value movie height `τ(s, t)` on the base. -/
  τ : ℝ × ℝ → ℝ
  /-- Inverted physical height `T(s, τ)` solving `τ(s, t) = τ_val`. -/
  physHeight : ℝ × ℝ → ℝ
  /-- Signed Morse quadratic coefficient `±1`. -/
  e : ℝ
  /-- `e` is either `1` or `-1`. -/
  e_pm : e = 1 ∨ e = -1
  /-- The origin lies in the source of `ψ`. -/
  zero_mem_source : 0 ∈ ψ.source
  /-- `ψ` fixes the origin. -/
  ψ_zero : ψ 0 = 0
  /-- `ψ` preserves outer time and height `(s, t)`. -/
  base_eq : ∀ z, (ψ z).1 = z.1
  /-- Smoothness of `ψ` on its open source. -/
  smooth_ψ : ContDiffOn ℝ ∞ ψ ψ.source
  /-- Smoothness of `ψ.symm` on its open target. -/
  smooth_ψ_symm : ContDiffOn ℝ ∞ ψ.symm ψ.target
  /-- Smoothness of `τ` on a neighborhood of `0`. -/
  smooth_τ : ∃ U ∈ 𝓝 (0 : ℝ × ℝ), ContDiffOn ℝ ∞ τ U
  /-- `τ` vanishes at `0`. -/
  τ_zero : τ 0 = 0
  /-- The vertical derivative of `τ` agrees with that of `F` at `0`. -/
  fderiv_τ_eq : fderiv ℝ τ 0 (0, 1) = fderiv ℝ F 0 ((0, 1), 0)
  /-- Nonvanishing vertical derivative of `τ` at `0`. -/
  fderiv_τ_ne : fderiv ℝ τ 0 (0, 1) ≠ 0
  /-- Morse splitting identity on `ψ.source`. -/
  splitting : ∀ z ∈ ψ.source, F z = τ z.1 + e * (ψ z).2 ⟨0, by simp⟩ ^ 2
  /-- `physHeight` vanishes at `0`. -/
  physHeight_zero : physHeight 0 = 0
  /-- Smoothness of `physHeight` on a neighborhood of `0`. -/
  smooth_physHeight : ∃ V ∈ 𝓝 (0 : ℝ × ℝ), ContDiffOn ℝ ∞ physHeight V
  /-- Graph equivalence inverting `τ` at fixed outer time. -/
  physHeight_iff : ∀ᶠ z : MM8Germ.Coordinates in 𝓝 0,
    τ (z.1.1, z.2) = z.1.2 ↔ physHeight z.1 = z.2

/-- Chain `MM8Germ.exists_mixedMorseCoordinates` directly into
`MM8Germ.exists_physicalHeight` to obtain both the Morse splitting chart and
its inverted physical movie height on one germ. -/
theorem nonempty_mm8MixedMorseChart {F : (ℝ × ℝ) × ℝ → ℝ}
    {W : Set ((ℝ × ℝ) × ℝ)} (hW : W ∈ 𝓝 0) (hF : ContDiffOn ℝ ∞ F W)
    (h0 : F 0 = 0) (hc : deriv (fun y => F (0, y)) 0 = 0)
    (hm : iteratedDeriv 2 (fun y => F (0, y)) 0 ≠ 0)
    (ht : fderiv ℝ F 0 ((0, 1), 0) ≠ 0) :
    Nonempty (MM8MixedMorseChart F) := by
  obtain ⟨ψ, τ, e, he, hsrc, hψ0, hbase, hψ, hψi, ⟨U, hU, hτ⟩, hτ0, hft, hftne, hsplit⟩ :=
    MM8Germ.exists_mixedMorseCoordinates hW hF h0 hc hm ht
  obtain ⟨T, hT0, hTsmooth, hTiff⟩ := MM8Germ.exists_physicalHeight hU hτ hτ0 hftne
  exact ⟨⟨ψ, τ, T, e, he, hsrc, hψ0, hbase, hψ, hψi, ⟨U, hU, hτ⟩, hτ0, hft, hftne,
    hsplit, hT0, hTsmooth, hTiff⟩⟩

/-- In a mixed Morse chart, `e ^ 2 = 1` and `e ≠ 0`. -/
theorem MM8MixedMorseChart.e_sq_and_ne {F : (ℝ × ℝ) × ℝ → ℝ}
    (M : MM8MixedMorseChart F) : M.e ^ 2 = 1 ∧ M.e ≠ 0 := by
  rcases M.e_pm with h | h <;> rw [h] <;> norm_num

/-- On a neighborhood of the origin, the zero locus of the pullback `F` is
explicitly resolved as the graph of `M.physHeight` evaluated at the negated
quadratic Morse coordinate `-e * v ^ 2`. -/
theorem MM8MixedMorseChart.pullback_eq_zero_iff {F : (ℝ × ℝ) × ℝ → ℝ}
    (M : MM8MixedMorseChart F) :
    ∀ᶠ z : (ℝ × ℝ) × ℝ in 𝓝 0,
      F z = 0 ↔ M.physHeight (z.1.1, -(M.e * (M.ψ z).2 ⟨0, by simp⟩ ^ 2)) = z.1.2 := by
  let read (z : (ℝ × ℝ) × ℝ) : MM8Germ.Coordinates :=
    ((z.1.1, -(M.e * (M.ψ z).2 ⟨0, by simp⟩ ^ 2)), z.1.2)
  have hψc : ContinuousAt M.ψ 0 := M.ψ.continuousAt M.zero_mem_source
  have hv : ContinuousAt (fun z => (M.ψ z).2 ⟨0, by simp⟩) 0 := by
    have hproj : Continuous (fun w : EuclideanSpace ℝ (Fin (Module.finrank ℝ ℝ)) =>
        w ⟨0, by simp⟩) :=
      PiLp.continuous_apply 2 (fun _ => ℝ) (⟨0, by simp⟩ : Fin (Module.finrank ℝ ℝ))
    exact (hproj.continuousAt.comp (continuousAt_snd.comp hψc))
  have hread_cont : ContinuousAt read 0 :=
    ((continuousAt_fst.comp continuousAt_fst).prodMk
      ((continuousAt_const.mul (hv.pow 2)).neg)).prodMk
      (continuousAt_snd.comp continuousAt_fst)
  have hread0 : read 0 = 0 := by
    simp [read, M.ψ_zero, Prod.mk_zero_zero]
  have hread_tendsto : Tendsto read (𝓝 0) (𝓝 0) := by
    simpa only [hread0] using hread_cont.tendsto
  filter_upwards [M.ψ.open_source.mem_nhds M.zero_mem_source,
    hread_tendsto.eventually M.physHeight_iff] with z hz hiff
  rw [M.splitting z hz]
  have h1 : M.τ z.1 + M.e * (M.ψ z).2 ⟨0, by simp⟩ ^ 2 = 0 ↔
      M.τ (z.1.1, z.1.2) = -(M.e * (M.ψ z).2 ⟨0, by simp⟩ ^ 2) := by
    constructor <;> intro h <;> linarith
  exact h1.trans hiff

/-- Packaged regular separate-sheet equation and its normal-annihilator minor
for a `FlagFamily` (`MM8SeparateSheet`). -/
structure MM8SeparateSheetPackage {M : Type*} [TopologicalSpace M]
    [ChartedSpace FlagSourcePlane M] [IsManifold 𝓘(ℝ, FlagSourcePlane) ∞ M]
    (A : FlagFamily M) (s : ℝ) (p : M) where
  /-- Planar shear slope selected by the braid chart. -/
  slope : ℝ
  /-- Height-axis braid chart on the regular separate sheet. -/
  braidChart : FlagFamily.BraidChart A s p slope
  /-- Smooth defining equation `Q` on physical projected space-time. -/
  equation : ℝ × FlagProjectionSpace → ℝ
  /-- Global smoothness of `equation`. -/
  smooth_equation : ContDiff ℝ ∞ equation
  /-- Unit directional shift in the planar vector `(-slope, 1, 0)`. -/
  shift_eq : ∀ (z : ℝ × FlagProjectionSpace) (u : ℝ),
    equation (z.1, (z.2.1 - slope * u, z.2.2.1 + u, z.2.2.2)) = equation z + u
  /-- Exact local zero-locus characterization via `braidChart.source`. -/
  zero_iff : ∀ᶠ z in 𝓝 (s, A.projection s p),
    equation z = 0 ↔
      (A.sourceLift p (z.1, braidChart.source (z.1, FlagFamily.heightAxis slope z.2))).1 = z.2
  /-- Vanishing of `equation` along the separate sheet. -/
  vanishes_on_sheet : ∀ᶠ w in 𝓝 (s, chartAt FlagSourcePlane p p),
    equation (w.1, (A.sourceLift p w).1) = 0
  /-- Unit lateral minor of the normal derivative at `(s, A.projection s p)`. -/
  normal_shear_eq_one :
    fderiv ℝ (fun z => equation (s, z)) (A.projection s p) (-slope, 1, 0) = 1
  /-- The normal derivative annihilates the projected sheet derivative. -/
  normal_annihilates_sheet :
    (fderiv ℝ (fun z => equation (s, z)) (A.projection s p)).comp
      (A.projectedSheetDerivative s p) = 0

/-- Construct a complete `MM8SeparateSheetPackage` from intrinsic regularity
(non-branch, non-height-critical) of the separate sheet. -/
theorem nonempty_mm8SeparateSheetPackage {M : Type*} [TopologicalSpace M]
    [ChartedSpace FlagSourcePlane M] [IsManifold 𝓘(ℝ, FlagSourcePlane) ∞ M]
    (A : FlagFamily M) {s : ℝ} {p : M}
    (hp : ¬ A.IsBranch s p) (ht : ¬ A.IsHeightCritical s p) :
    Nonempty (MM8SeparateSheetPackage A s p) := by
  obtain ⟨c, B, Q, hQ, hshift, hzero, hsheet⟩ := A.exists_separateSheetEquation hp ht
  obtain ⟨hone, hker⟩ := A.separateSheet_normal hQ hshift hsheet
  exact ⟨⟨c, B, Q, hQ, hshift, hzero, hsheet, hone, hker⟩⟩

/-- When a regular separate-sheet package meets a branch sheet at a regular
multiple point, its normal derivative is nonzero on every nonzero projected
branch velocity. -/
theorem MM8SeparateSheetPackage.branch_normal_ne_zero {M : Type*}
    [TopologicalSpace M] [ChartedSpace FlagSourcePlane M]
    [IsManifold 𝓘(ℝ, FlagSourcePlane) ∞ M] {A : FlagFamily M} {s : ℝ}
    {x : Fin 2 → M} (P : MM8SeparateSheetPackage A s (x 1))
    (hr : A.IsRegularMultipleAtTime s x) (hb : A.IsBranch s (x 0))
    (hco : A.projection s (x 0) = A.projection s (x 1))
    {u : FlagSourcePlane} (hu : A.projectedSheetDerivative s (x 0) u ≠ 0) :
    fderiv ℝ (fun z => P.equation (s, z)) (A.projection s (x 0))
      (A.projectedSheetDerivative s (x 0) u) ≠ 0 :=
  (A.mixed_minor_of_separateSheetEquation hr hb hco P.smooth_equation P.shift_eq
    P.vanishes_on_sheet).2 u hu

/-- The signed separation speed of an `MM8HeightChart` is nonzero. -/
theorem mm8_speed_ne_zero (c : MM8HeightChart) : c.speed ≠ 0 :=
  div_ne_zero (neg_ne_zero.mpr c.boundary) c.inward

/-- At the central outer time `s = 0`, all three MM8 event heights collapse
to zero. -/
theorem mm8_central_heights_zero (c : MM8HeightChart) :
    c.r1 0 = 0 ∧ c.r3 0 = 0 ∧ c.r3 (c.separation 0) = 0 := by
  refine ⟨c.collision, by simp [MM8HeightChart.r3], by simp [MM8HeightChart.r3]⟩

/-- Near `0`, on the non-physical punctured side (`c.speed * s < 0`), squared
separation is strictly negative, so no real signed depth `v` satisfies
`c.separation s = v ^ 2`. -/
theorem mm8_eventually_separation_neg_on_nonphysical_side (c : MM8HeightChart) :
    ∀ᶠ s in 𝓝[≠] (0 : ℝ), c.speed * s < 0 →
      c.separation s < 0 ∧ ∀ v : ℝ, c.separation s ≠ v ^ 2 := by
  have hl : Tendsto (fun s => c.separation s / s) (𝓝[≠] 0) (𝓝 c.speed) := by
    simpa [slope_def_field] using (show Tendsto (fun s => slope c.separation 0 s) _ _ from
      c.hasDerivAt_separation.tendsto_slope)
  have hp := (hl.mul_const c.speed).eventually_const_lt (mul_self_pos.mpr (mm8_speed_ne_zero c))
  filter_upwards [hp, self_mem_nhdsWithin] with s h hs hneg
  have he : c.separation s / s * c.speed * s ^ 2 = c.separation s * (c.speed * s) := by
    field_simp
  have hprod : 0 < c.separation s * (c.speed * s) := he ▸ mul_pos h (sq_pos_of_ne_zero hs)
  have hsep_neg : c.separation s < 0 := by
    rcases mul_pos_iff.mp hprod with ⟨_, hpos⟩ | ⟨hsep, _⟩
    · linarith
    · exact hsep
  exact ⟨hsep_neg, fun v heq => by nlinarith [sq_nonneg v]⟩

/-- On the physical punctured side (`0 < c.speed * s`), squared separation is
strictly positive and `v = √(c.separation s) > 0` realizes an actual projected
triple intersection at height `c.r3 (c.separation s)`. -/
theorem mm8_eventually_exists_triple_on_physical_side (c : MM8HeightChart) :
    ∀ᶠ s in 𝓝[≠] (0 : ℝ), 0 < c.speed * s →
      0 < c.separation s ∧
      ∃ v > 0, c.still s (c.r3 (v ^ 2)) v = c.still s (c.r3 (v ^ 2)) (-v) ∧
        (c.still s (c.r3 (v ^ 2)) v).1 = 0 ∧
        v ^ 2 = c.separation s := by
  have hcont : ContinuousAt c.separation 0 :=
    (c.smooth.contDiffAt_implicitFunction (by simp) c.invertible).continuousAt
  have hgraph : Tendsto (fun s => (s, c.separation s)) (𝓝 0) (𝓝 0) :=
    tendsto_id.prodMk_nhds (by simpa [c.separation_zero] using hcont.tendsto)
  have hinc : ∀ᶠ s in 𝓝[≠] (0 : ℝ), c.incidence (s, c.separation s) = 0 :=
    eventually_nhdsWithin_of_eventually_nhds
      ((hgraph.eventually c.eventually_incidence_iff).mono fun s hs => hs.mpr rfl)
  filter_upwards [c.eventually_physical_side, hinc] with s hside hzero hpos
  have hsep : 0 < c.separation s := hside.mpr hpos
  refine ⟨hsep, Real.sqrt (c.separation s), Real.sqrt_pos.2 hsep, ?_⟩
  have hsq : Real.sqrt (c.separation s) ^ 2 = c.separation s := Real.sq_sqrt hsep.le
  have htr := (c.triple_iff s (c.r3 (Real.sqrt (c.separation s) ^ 2))
    (Real.sqrt (c.separation s))).mpr ⟨(Real.sqrt_pos.2 hsep).ne', by rw [hsq]; exact hzero, rfl⟩
  exact ⟨htr.2.1, htr.2.2, hsq⟩

/-- On the physical punctured side, the three event heights (`0` for mixed R2,
`c.r1 s` for R1, and `c.r3 (c.separation s)` for R3) are pairwise distinct
with a single uniform linear lower bound `k * |s|`. -/
theorem mm8_eventually_three_distinct_heights (c : MM8HeightChart) :
    ∃ k > 0, ∀ᶠ s in 𝓝[≠] (0 : ℝ),
      c.r1 s ≠ 0 ∧ c.r3 (c.separation s) ≠ 0 ∧ c.r3 (c.separation s) ≠ c.r1 s ∧
      k * |s| ≤ |c.r1 s| ∧ k * |s| ≤ |c.r3 (c.separation s)| ∧
      k * |s| ≤ |c.r3 (c.separation s) - c.r1 s| := by
  obtain ⟨k, hk, hgap⟩ := c.exists_linear_gap
  refine ⟨k, hk, ?_⟩
  filter_upwards [hgap, self_mem_nhdsWithin] with s ⟨h1, h3, h31⟩ hs
  have hpos : 0 < k * |s| := mul_pos hk (abs_pos.mpr hs)
  exact ⟨abs_pos.mp (hpos.trans_le h1), abs_pos.mp (hpos.trans_le h3),
    sub_ne_zero.mp (abs_pos.mp (hpos.trans_le h31)), h1, h3, h31⟩

/-- Time-reversal symmetry `s ↦ -s` on `MM8HeightChart`: preserves all four
nondegeneracy tests while reversing the physical side. -/
def mm8NegTime (c : MM8HeightChart) : MM8HeightChart where
  incidence z := c.incidence (-z.1, z.2)
  e := c.e
  smooth := by
    let L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
      (-ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)
    have hL0 : L 0 = 0 := map_zero L
    exact (hL0.symm ▸ c.smooth).comp 0 L.contDiff.contDiffAt
  collision := by simpa [Prod.mk_zero_zero] using c.collision
  morse := c.morse
  boundary := by
    let L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
      (-ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)
    have hbase : HasFDerivAt c.incidence (fderiv ℝ c.incidence 0) (L 0) := by
      rw [map_zero]; exact (c.smooth.differentiableAt (by simp)).hasFDerivAt
    have hF : HasFDerivAt (fun z : ℝ × ℝ => c.incidence (L z))
        ((fderiv ℝ c.incidence 0).comp L) 0 := hbase.comp 0 L.hasFDerivAt
    have hv : fderiv ℝ (fun z : ℝ × ℝ => c.incidence (-z.1, z.2)) 0 (1, 0) =
        -(fderiv ℝ c.incidence 0 (1, 0)) := by
      change fderiv ℝ (fun z : ℝ × ℝ => c.incidence (L z)) 0 (1, 0) = _
      rw [hF.fderiv]
      change fderiv ℝ c.incidence 0 (-1, 0) = -(fderiv ℝ c.incidence 0 (1, 0))
      rw [show ((-1 : ℝ), (0 : ℝ)) = -((1 : ℝ), (0 : ℝ)) by simp, map_neg]
    rw [hv]
    exact neg_ne_zero.mpr c.boundary
  inward := by
    let L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
      (-ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)
    have hbase : HasFDerivAt c.incidence (fderiv ℝ c.incidence 0) (L 0) := by
      rw [map_zero]; exact (c.smooth.differentiableAt (by simp)).hasFDerivAt
    have hF : HasFDerivAt (fun z : ℝ × ℝ => c.incidence (L z))
        ((fderiv ℝ c.incidence 0).comp L) 0 := hbase.comp 0 L.hasFDerivAt
    have hv : fderiv ℝ (fun z : ℝ × ℝ => c.incidence (-z.1, z.2)) 0 (0, 1) =
        fderiv ℝ c.incidence 0 (0, 1) := by
      change fderiv ℝ (fun z : ℝ × ℝ => c.incidence (L z)) 0 (0, 1) = _
      rw [hF.fderiv]
      simp [L]
    rw [hv]
    exact c.inward
  branch := by
    let L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
      (-ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)
    have hbase : HasFDerivAt c.incidence (fderiv ℝ c.incidence 0) (L 0) := by
      rw [map_zero]; exact (c.smooth.differentiableAt (by simp)).hasFDerivAt
    have hF : HasFDerivAt (fun z : ℝ × ℝ => c.incidence (L z))
        ((fderiv ℝ c.incidence 0).comp L) 0 := hbase.comp 0 L.hasFDerivAt
    have hv : fderiv ℝ (fun z : ℝ × ℝ => c.incidence (-z.1, z.2)) 0 (0, 1) =
        fderiv ℝ c.incidence 0 (0, 1) := by
      change fderiv ℝ (fun z : ℝ × ℝ => c.incidence (L z)) 0 (0, 1) = _
      rw [hF.fderiv]
      simp [L]
    rw [hv]
    exact c.branch

/-- Time reversal on an `MM8HeightChart` negates its separation speed,
exchanging the physical and non-physical time sides. -/
theorem mm8NegTime_speed (c : MM8HeightChart) : (mm8NegTime c).speed = -c.speed := by
  let L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
    (-ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)
  have hbase : HasFDerivAt c.incidence (fderiv ℝ c.incidence 0) (L 0) := by
    rw [map_zero]; exact (c.smooth.differentiableAt (by simp)).hasFDerivAt
  have hF : HasFDerivAt (fun z : ℝ × ℝ => c.incidence (L z))
      ((fderiv ℝ c.incidence 0).comp L) 0 := hbase.comp 0 L.hasFDerivAt
  have h1 : fderiv ℝ (mm8NegTime c).incidence 0 (1, 0) = -(fderiv ℝ c.incidence 0 (1, 0)) := by
    change fderiv ℝ (fun z : ℝ × ℝ => c.incidence (L z)) 0 (1, 0) = _
    rw [hF.fderiv]
    change fderiv ℝ c.incidence 0 (-1, 0) = _
    rw [show ((-1 : ℝ), (0 : ℝ)) = -((1 : ℝ), (0 : ℝ)) by simp, map_neg]
  have h2 : fderiv ℝ (mm8NegTime c).incidence 0 (0, 1) = fderiv ℝ c.incidence 0 (0, 1) := by
    change fderiv ℝ (fun z : ℝ × ℝ => c.incidence (L z)) 0 (0, 1) = _
    rw [hF.fderiv]
    simp [L]
  unfold MM8HeightChart.speed
  rw [h1, h2]
  ring

/-- Negating both the reduced incidence equation and the quadratic Morse sign
`e` yields a dual `MM8HeightChart` with identical separation speed. -/
def mm8NegScale (c : MM8HeightChart) : MM8HeightChart where
  incidence z := -(c.incidence z)
  e := -c.e
  smooth := c.smooth.neg
  collision := by simp [c.collision]
  morse := neg_ne_zero.mpr c.morse
  boundary := by
    have hF := (c.smooth.differentiableAt (by simp)).hasFDerivAt.neg
    have hv : fderiv ℝ (fun z => -(c.incidence z)) 0 (1, 0) =
        -(fderiv ℝ c.incidence 0 (1, 0)) := by
      rw [show (fun z => -(c.incidence z)) = -c.incidence from rfl, hF.fderiv]
      rfl
    rw [hv]
    exact neg_ne_zero.mpr c.boundary
  inward := by
    have hF := (c.smooth.differentiableAt (by simp)).hasFDerivAt.neg
    have hv : fderiv ℝ (fun z => -(c.incidence z)) 0 (0, 1) =
        -(fderiv ℝ c.incidence 0 (0, 1)) := by
      rw [show (fun z => -(c.incidence z)) = -c.incidence from rfl, hF.fderiv]
      rfl
    rw [hv]
    exact neg_ne_zero.mpr c.inward
  branch := by
    have hF := (c.smooth.differentiableAt (by simp)).hasFDerivAt.neg
    have hv : fderiv ℝ (fun z => -(c.incidence z)) 0 (0, 1) =
        -(fderiv ℝ c.incidence 0 (0, 1)) := by
      rw [show (fun z => -(c.incidence z)) = -c.incidence from rfl, hF.fderiv]
      rfl
    rw [hv]
    exact fun h => c.branch (neg_injective h)

/-- Negating both `incidence` and `e` leaves the separation speed invariant
while negating both `r1` and `r3`. -/
theorem mm8NegScale_invariants (c : MM8HeightChart) (s ξ : ℝ) :
    (mm8NegScale c).speed = c.speed ∧
    (mm8NegScale c).r1 s = -c.r1 s ∧
    (mm8NegScale c).r3 ξ = -c.r3 ξ := by
  have hF := (c.smooth.differentiableAt (by simp)).hasFDerivAt.neg
  have h1 : fderiv ℝ (mm8NegScale c).incidence 0 (1, 0) = -(fderiv ℝ c.incidence 0 (1, 0)) := by
    change fderiv ℝ (-c.incidence) 0 (1, 0) = _
    rw [hF.fderiv]; rfl
  have h2 : fderiv ℝ (mm8NegScale c).incidence 0 (0, 1) = -(fderiv ℝ c.incidence 0 (0, 1)) := by
    change fderiv ℝ (-c.incidence) 0 (0, 1) = _
    rw [hF.fderiv]; rfl
  refine ⟨?_, rfl, by simp [MM8HeightChart.r3, mm8NegScale]⟩
  unfold MM8HeightChart.speed
  rw [h1, h2]
  field_simp [c.inward]

/-- Packaged MM8 germ-reading data uniting an odd lateral equation
(`MM8GeometricIncidence`) with its solved `MM8HeightChart`
(`MM8HeightExclusion`). -/
structure MM8GermReadingPackage (Y : MM8Germ.Coordinates → ℝ)
    (B : MM8Germ.Equation) (e : ℝ) where
  /-- Solved MM8 height chart built from the odd equation `B`. -/
  chart : MM8HeightChart
  /-- The chart's Morse sign matches the supplied `e`. -/
  e_eq : chart.e = e
  /-- Simultaneous germ reading of boundary R1 and interior R3 coincidences. -/
  readings : ∀ᶠ z : MM8Germ.Coordinates in 𝓝 0,
    (z.2 = 0 → (fderiv ℝ Y (z.1, 0) (0, 1) = 0 ↔ z.1.2 = chart.r1 z.1.1)) ∧
    (z.2 ≠ 0 → (Y z = Y (z.1, -z.2) ∧ z.1.2 + e * z.2 ^ 2 = 0 ↔
      chart.incidence (z.1.1, z.2 ^ 2) = 0 ∧ z.1.2 = chart.r3 (z.2 ^ 2)))

/-- Construct an `MM8GermReadingPackage` directly from raw jet minors of a
smooth lateral coordinate `Y` and its odd equation `B`. -/
theorem nonempty_mm8GermReadingPackage {Y : MM8Germ.Coordinates → ℝ}
    (hY : ContDiff ℝ ∞ Y) {B : MM8Germ.Equation} (hB : ContDiffAt ℝ ∞ B 0)
    (hOdd : MM8Germ.IsOddEquation Y B) (h0 : B 0 = 0) {e : ℝ} (he : e ≠ 0)
    (ht : fderiv ℝ B 0 (0, 1) ≠ 0) (hs : fderiv ℝ B 0 ((1, 0), 0) ≠ 0)
    (hx : fderiv ℝ B 0 ((0, 1), 0) ≠ 0)
    (hi : fderiv ℝ B 0 ((0, 1), 0) ≠ e * fderiv ℝ B 0 (0, 1)) :
    Nonempty (MM8GermReadingPackage Y B e) := by
  obtain ⟨c, hce, hread⟩ := MM8Germ.exists_readings hY hB hOdd h0 he ht hs hx hi
  exact ⟨⟨c, hce, hread⟩⟩

/-- Every actual nonzero-depth coincidence in an `MM8GermReadingPackage` at
nonzero outer time has R3 height strictly separated from both the mixed R2
height `0` and the boundary R1 height `chart.r1 s`. -/
theorem MM8GermReadingPackage.eventually_triple_height_separated
    {Y : MM8Germ.Coordinates → ℝ} {B : MM8Germ.Equation} {e : ℝ}
    (P : MM8GermReadingPackage Y B e) :
    ∀ᶠ z : MM8Germ.Coordinates in 𝓝 0,
      z.1.1 ≠ 0 → z.2 ≠ 0 →
      Y z = Y (z.1, -z.2) → z.1.2 + e * z.2 ^ 2 = 0 →
      z.1.2 ≠ 0 ∧ z.1.2 ≠ P.chart.r1 z.1.1 ∧ P.chart.r1 z.1.1 ≠ 0 := by
  let proj (z : MM8Germ.Coordinates) : ℝ × ℝ := (z.1.1, z.2 ^ 2)
  have hproj : Tendsto proj (𝓝 0) (𝓝 0) := by
    have hc : Continuous proj := (continuous_fst.comp continuous_fst).prodMk (continuous_snd.pow 2)
    simpa [proj, Prod.mk_zero_zero] using hc.tendsto 0
  filter_upwards [P.readings, hproj.eventually P.chart.eventually_no_exchange]
    with z hread hno hs hv hYeq hQ
  obtain ⟨hinc, htau⟩ := (hread.2 hv).mp ⟨hYeq, hQ⟩
  obtain ⟨hr1, htriple⟩ := hno hs
  obtain ⟨hr3_0, hr3_1⟩ := htriple (sq_pos_of_ne_zero hv) hinc
  rw [htau]
  exact ⟨hr3_0, hr3_1, hr1⟩

/-- On a regular `FlagBranchChart`, any two distinct nearby signed sources
with the same time and physical height must have equal time-coordinate and
strictly opposite signed depths. -/
theorem flagBranchChart_distinct_sources_eq_neg {M : Type*} [TopologicalSpace M]
    [ChartedSpace FlagSourcePlane M] {A : FlagFamily M} {s : ℝ} {p : M}
    (b : FlagBranchChart A s p) (hj : b.reduced.jacobian 0 ≠ 0) :
    ∃ U ∈ 𝓝 (0 : FlagSourcePlane), ∀ z ∈ U, ∀ w ∈ U,
      z ≠ w → b.signed.time z = b.signed.time w →
      b.signed.height A 0 z = b.signed.height A 0 w →
      z.1 = w.1 ∧ z.2 = -w.2 := by
  obtain ⟨U, hU, heq⟩ := b.exists_equal_squared_coordinates hj
  refine ⟨U, hU, fun z hz w hw hne ht hh => ?_⟩
  have hsq := heq z hz w hw ht hh
  have h1 : z.1 = w.1 := (Prod.mk.inj hsq).1
  have h2 : z.2 ^ 2 = w.2 ^ 2 := (Prod.mk.inj hsq).2
  refine ⟨h1, ?_⟩
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp h2 with he | hn
  · exact absurd (Prod.ext h1 he) hne
  · exact hn

/-- The horizontal coincidence counterexample of `MM8HeightExclusion` has
inward slope equal to `e = 1`, certifying why the ordinary branch test
`∂_ξ I ≠ e` is necessary for R1/R3 height separation. -/
theorem mm8_horizontal_coincidence_witness (s : ℝ) (hs : s < 0) :
    let H₀ (t ξ : ℝ) := t + ξ * (ξ + t)
    let I₀ (t ξ : ℝ) := H₀ t ξ + ξ
    I₀ s (-s) = 0 ∧ 0 < -s ∧ H₀ s 0 = -(-s) ∧
      deriv (I₀ 0) 0 = 1 ∧ deriv (fun t => I₀ t 0) 0 = 1 := by
  have hc := mm8_horizontal_coincidence s hs
  exact ⟨(hc.1 (-s) hc.2.1.le).mpr rfl, hc.2.1, hc.2.2.1,
    hc.2.2.2.2.2.2.2, hc.2.2.2.2.2.2.1⟩

/-- The three regular MM9 reference movie heights are strictly increasing
around the central overlap height `0`. -/
theorem mm9_scene_height_strict_order :
    MM9Endpoints.Scene.before.height < MM9Endpoints.Scene.middle.height ∧
    MM9Endpoints.Scene.middle.height < MM9Endpoints.Scene.after.height := by
  norm_num [MM9Endpoints.Scene.height]

/-- The two cubic R2 tangencies of the MM9 model occur at opposite parameters
`u = ± 1 / (8 * √3)` with heights strictly interleaved between the three
regular MM9 reference scenes `before < t₊ < middle < t₋ < after`. -/
theorem mm9_tangency_interleaving :
    let u₀ : ℝ := 1 / (8 * Real.sqrt 3)
    let tRight : ℝ := -(2 * u₀ ^ 3)
    let tLeft : ℝ := -(2 * (-u₀) ^ 3)
    (tRight - ExceptionalModel.cubicHeight (1 / 64) u₀ = 0 ∧
      deriv (fun v => tRight - ExceptionalModel.cubicHeight (1 / 64) v) u₀ = 0) ∧
    (tLeft - ExceptionalModel.cubicHeight (1 / 64) (-u₀) = 0 ∧
      deriv (fun v => tLeft - ExceptionalModel.cubicHeight (1 / 64) v) (-u₀) = 0) ∧
    MM9Endpoints.Scene.before.height < tRight ∧
    tRight < MM9Endpoints.Scene.middle.height ∧
    MM9Endpoints.Scene.middle.height < tLeft ∧
    tLeft < MM9Endpoints.Scene.after.height := by
  dsimp only
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs3pos : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  have hu0pos : 0 < (1 : ℝ) / (8 * Real.sqrt 3) := by positivity
  have h3u2 : 3 * ((1 : ℝ) / (8 * Real.sqrt 3)) ^ 2 = 1 / 64 := by
    rw [div_pow, one_pow, mul_pow, hsq3]
    norm_num
  have h3neg : 3 * (-(1 / (8 * Real.sqrt 3))) ^ 2 = 1 / 64 := by
    rw [neg_sq]; exact h3u2
  have hR := (MM9Endpoints.tangencies (t := -(2 * (1 / (8 * Real.sqrt 3)) ^ 3))
    (u := 1 / (8 * Real.sqrt 3))).mpr (Or.inl ⟨hu0pos, rfl, h3u2⟩)
  have hL := (MM9Endpoints.tangencies (t := -(2 * (-(1 / (8 * Real.sqrt 3))) ^ 3))
    (u := -(1 / (8 * Real.sqrt 3)))).mpr (Or.inr ⟨neg_lt_zero.mpr hu0pos, rfl, h3neg⟩)
  have hcu : (1 / (8 * Real.sqrt 3)) ^ 3 < 3 / 512 := by
    have hsq : ((1 : ℝ) / (8 * Real.sqrt 3)) ^ 2 = 1 / 192 := by linarith
    have h1 : (1 / (8 * Real.sqrt 3)) ^ 3 = (1 / 192) * (1 / (8 * Real.sqrt 3)) := by
      calc
        (1 / (8 * Real.sqrt 3)) ^ 3 = (1 / (8 * Real.sqrt 3)) ^ 2 * (1 / (8 * Real.sqrt 3)) := by
          ring
        _ = (1 / 192) * (1 / (8 * Real.sqrt 3)) := by rw [hsq]
    have h2 : (1 : ℝ) / (8 * Real.sqrt 3) < 1 / 8 := by
      have hgt1 : 1 < Real.sqrt 3 := by
        rw [Real.lt_sqrt (by norm_num)]
        norm_num
      have : (8 : ℝ) < 8 * Real.sqrt 3 := by linarith
      exact one_div_lt_one_div_of_lt (by norm_num) this
    rw [h1]
    linarith
  have hcu_pos : 0 < (1 / (8 * Real.sqrt 3)) ^ 3 := pow_pos hu0pos 3
  refine ⟨hR, hL, ?_, ?_, ?_, ?_⟩
  · unfold MM9Endpoints.Scene.height; linarith
  · unfold MM9Endpoints.Scene.height; linarith
  · unfold MM9Endpoints.Scene.height
    have : -(2 * (-(1 / (8 * Real.sqrt 3))) ^ 3) = 2 * (1 / (8 * Real.sqrt 3)) ^ 3 := by ring
    linarith
  · unfold MM9Endpoints.Scene.height
    have : -(2 * (-(1 / (8 * Real.sqrt 3))) ^ 3) = 2 * (1 / (8 * Real.sqrt 3)) ^ 3 := by ring
    linarith

/-- None of the three MM9 regular reference scenes (`before`, `middle`, `after`)
contains a cubic R2 tangency. -/
theorem mm9_scenes_regular_no_tangency (scene : MM9Endpoints.Scene) (u : ℝ) :
    ¬ (scene.height - ExceptionalModel.cubicHeight (1 / 64) u = 0 ∧
      deriv (fun v => scene.height - ExceptionalModel.cubicHeight (1 / 64) v) u = 0) := by
  intro h
  rw [MM9Endpoints.tangencies] at h
  have hsq : ∀ (ht : scene.height = -(2 * u ^ 3)) (hu : 3 * u ^ 2 = 1 / 64), False := by
    intro ht hu
    have hu6 : (2 * u ^ 3) ^ 2 = 4 * (u ^ 2) ^ 3 := by ring
    have hu2 : u ^ 2 = 1 / 192 := by linarith
    have htsq : scene.height ^ 2 = 4 * (1 / 192) ^ 3 := by
      rw [ht, neg_sq, hu6, hu2]
    cases scene <;> norm_num [MM9Endpoints.Scene.height] at htsq
  rcases h with ⟨_, ht, hu⟩ | ⟨_, ht, hu⟩
  · exact hsq ht hu
  · exact hsq ht hu

/-- The MM9 crossing determinant is an even function of the graph coordinate
`u`, and is strictly positive precisely inside the tangency interval
`u ^ 2 < 1 / 192`. -/
theorem mm9_crossingDet_even_and_pos_iff (scene : MM9Endpoints.Scene) (u : ℝ) :
    scene.crossingDet (-u) = scene.crossingDet u ∧
    (0 < scene.crossingDet u ↔ u ^ 2 < 1 / 192) := by
  rw [scene.crossingDet_eq (-u), scene.crossingDet_eq u, neg_sq]
  refine ⟨rfl, ?_⟩
  constructor <;> intro h <;> linarith

/-- The left and right MM9 expanded crossing-position lists are permutations
of each other, fixing the shared middle positive crossing `0` and swapping the
two outer negative crossings `± 1 / 8`. -/
theorem mm9_site_crossingPositions_perm :
    MM9Endpoints.Site.left.crossingPositions.Perm MM9Endpoints.Site.right.crossingPositions := by
  unfold MM9Endpoints.Site.crossingPositions
  exact List.Perm.cons 0 (List.Perm.swap (1 / 8) (-1 / 8) [])

section MM9FramedAlgebra

variable {R : Type} [CommRing R] {P : Gl2.Pigments R} {k : Type}

/-- Every crossing in either expanded or contracted MM9 presentation is mixed
between distinct components, so the blackboard self-writhe vanishes identically. -/
theorem mm9_decorate_selfWrithe_zero (site : MM9Endpoints.Site) (withBigon : Bool)
    (framing : Fin 2 → ℤ) (i : Fin 2) :
    (site.decorate (P := P) (k := k) withBigon framing).decoration.selfWrithe i = 0 := by
  unfold DiagramDecoration.selfWrithe
  apply Finset.sum_eq_zero
  intro j _
  apply DiagramDecoration.crossingContribution_of_mixed
  change (1 : Fin 2) ≠ 0
  decide

/-- The framing ledger total of any decorated MM9 endpoint equals the supplied
closure-reference framing on both sheets. -/
theorem mm9_decorate_ledger_total (site : MM9Endpoints.Site) (withBigon : Bool)
    (framing : Fin 2 → ℤ) (i : Fin 2) :
    (site.decorate (P := P) (k := k) withBigon framing).ledger.total i = framing i := by
  simp only [FramedDiagram.ledger, FrameLedger.total,
    mm9_decorate_selfWrithe_zero site withBigon framing i, zero_add]
  rfl

/-- Explicit blackboard transport between the left and right expanded
presentations of the shared MM9 middle three-crossing scene. -/
def mm9OverlapTransport (framing : Fin 2 → ℤ) :
    BlackboardTransport
      (MM9Endpoints.Site.left.decorate (P := P) (k := k) true framing)
      (MM9Endpoints.Site.right.decorate (P := P) (k := k) true framing) where
  component := Equiv.refl _
  boundary _ := rfl
  writhe i := (mm9_decorate_selfWrithe_zero (P := P) (k := k) .right true framing i).trans
    (mm9_decorate_selfWrithe_zero (P := P) (k := k) .left true framing i).symm
  correction _ := rfl

/-- Explicit blackboard transport across the R2 contraction at either site of
the MM9 overlap, preserving both components, boundary attachments, zero
self-writhe, and the closure framing. -/
def mm9ContractionTransport (site : MM9Endpoints.Site) (framing : Fin 2 → ℤ) :
    BlackboardTransport
      (site.decorate (P := P) (k := k) true framing)
      (site.decorate (P := P) (k := k) false framing) where
  component := Equiv.refl _
  boundary _ := rfl
  writhe i := (mm9_decorate_selfWrithe_zero (P := P) (k := k) site false framing i).trans
    (mm9_decorate_selfWrithe_zero (P := P) (k := k) site true framing i).symm
  correction _ := rfl

/-- Packaged MM9 overlap unification structure bundling the three regular
scenes, cubic tangency interleaving, crossing-position permutation, overlap
blackboard transport, and site R2 contraction transports. -/
structure MM9OverlapPackage (P : Gl2.Pigments R) (k : Type) where
  /-- Blackboard transport exchanging the left and right expanded presentations
  of the common middle scene. -/
  overlapTransport : ∀ framing : Fin 2 → ℤ,
    BlackboardTransport
      (MM9Endpoints.Site.left.decorate (P := P) (k := k) true framing)
      (MM9Endpoints.Site.right.decorate (P := P) (k := k) true framing)
  /-- Blackboard transport for contracting either R2 pair in the overlap. -/
  contractionTransport : ∀ (site : MM9Endpoints.Site) (framing : Fin 2 → ℤ),
    BlackboardTransport
      (site.decorate (P := P) (k := k) true framing)
      (site.decorate (P := P) (k := k) false framing)
  /-- Strict height order of the three regular scenes. -/
  height_order : MM9Endpoints.Scene.before.height < MM9Endpoints.Scene.middle.height ∧
    MM9Endpoints.Scene.middle.height < MM9Endpoints.Scene.after.height
  /-- None of the three regular scenes contains a cubic tangency. -/
  regular_no_tangency : ∀ (scene : MM9Endpoints.Scene) (u : ℝ),
    ¬ (scene.height - ExceptionalModel.cubicHeight (1 / 64) u = 0 ∧
      deriv (fun v => scene.height - ExceptionalModel.cubicHeight (1 / 64) v) u = 0)
  /-- Permutation invariance of the expanded crossing positions. -/
  positions_perm :
    MM9Endpoints.Site.left.crossingPositions.Perm MM9Endpoints.Site.right.crossingPositions
  /-- Agreement of tensor crossing signs with actual mirrored determinants. -/
  expanded_geometry : ∀ site : MM9Endpoints.Site,
    site.crossingPositions.map (fun u => if 0 < MM9Endpoints.Scene.middle.crossingDet u
      then CrossingSign.positive else CrossingSign.negative) =
      List.ofFn (Movie.Diagram.crossingSign (site.expanded (P := P) (k := k)))

/-- Canonical realization of `MM9OverlapPackage`. -/
def mm9OverlapPackage : MM9OverlapPackage (R := R) P k where
  overlapTransport := mm9OverlapTransport
  contractionTransport := mm9ContractionTransport
  height_order := mm9_scene_height_strict_order
  regular_no_tangency := mm9_scenes_regular_no_tangency
  positions_perm := mm9_site_crossingPositions_perm
  expanded_geometry site := site.expanded_geometry

/-- On the zero Morse section `ψ z = ((s, t), 0)` inside `ψ.source`, the
separate-sheet pullback `F` equals the critical-value height `τ(s, t)`. -/
theorem MM8MixedMorseChart.pullback_on_zero_section {F : (ℝ × ℝ) × ℝ → ℝ}
    (M : MM8MixedMorseChart F) {z : (ℝ × ℝ) × ℝ} (hz : z ∈ M.ψ.source)
    (h0 : (M.ψ z).2 = 0) : F z = M.τ z.1 := by
  rw [M.splitting z hz, h0]
  simp

/-- Exact first-order asymptotic slopes of `c.r1 s`, `c.r3 (c.separation s)`,
and `c.r3 (c.separation s) - c.r1 s` as outer time `s → 0` (`s ≠ 0`). -/
theorem mm8_height_slopes_tendsto (c : MM8HeightChart) :
    Tendsto (fun s => c.r1 s / s) (𝓝[≠] (0 : ℝ)) (𝓝 (fderiv ℝ c.incidence 0 (1, 0))) ∧
    Tendsto (fun s => c.r3 (c.separation s) / s) (𝓝[≠] (0 : ℝ)) (𝓝 (-c.e * c.speed)) ∧
    Tendsto (fun s => (c.r3 (c.separation s) - c.r1 s) / s) (𝓝[≠] (0 : ℝ))
      (𝓝 ((fderiv ℝ c.incidence 0 (0, 1) - c.e) * c.speed)) := by
  have h1 := c.hasDerivAt_r1.tendsto_slope
  have h3 := c.hasDerivAt_r3.tendsto_slope
  have h31 := c.hasDerivAt_r3_sub_r1.tendsto_slope
  have h01 : c.r1 0 = 0 := c.collision
  refine ⟨?_, ?_, ?_⟩
  · simpa [slope_def_field, h01] using
      (show Tendsto (fun s => slope c.r1 0 s) (𝓝[≠] (0 : ℝ))
        (𝓝 (fderiv ℝ c.incidence 0 (1, 0))) from h1)
  · simpa [slope_def_field, MM8HeightChart.r3] using
      (show Tendsto (fun s => slope (fun t => c.r3 (c.separation t)) 0 s) (𝓝[≠] (0 : ℝ))
        (𝓝 (-c.e * c.speed)) from h3)
  · simpa [slope_def_field, h01, MM8HeightChart.r3] using
      (show Tendsto (fun s => slope (fun t => c.r3 (c.separation t) - c.r1 t) 0 s) (𝓝[≠] (0 : ℝ))
        (𝓝 ((fderiv ℝ c.incidence 0 (0, 1) - c.e) * c.speed)) from h31)

/-- Near `s = 0` (`s ≠ 0`), the boundary R1 height `c.r1 s` is always nonzero,
even on the time side where no physical triple exists. -/
theorem mm8_eventually_r1_ne_zero (c : MM8HeightChart) :
    ∀ᶠ s in 𝓝[≠] (0 : ℝ), c.r1 s ≠ 0 := by
  obtain ⟨_, _, he⟩ := mm8_eventually_three_distinct_heights c
  exact he.mono fun _ h => h.1

/-- For any outer time `s`, the unique mixed critical point of `c.still s` on
the separate sheet `Q = 0` is `(τ, v) = (0, 0)`. -/
theorem mm8_mixed_critical_unique (c : MM8HeightChart) (s τ v : ℝ) :
    ((c.still s τ v).1 = 0 ∧ deriv (fun w => (c.still s τ w).1) v = 0) ↔
      (τ, v) = (0, 0) := by
  rw [c.mixed_critical_iff s τ v, Prod.mk.injEq, and_comm]

/-- All three MM9 overlap scenes have strictly ordered crossings with upper
sheet strictly above lower sheet in ambient depth. -/
theorem mm9_crossings_depth_and_order :
    MM9Endpoints.Scene.mirror (MM9Endpoints.Scene.before.lower (-1 / 4)) =
      MM9Endpoints.Scene.mirror (MM9Endpoints.Scene.before.upper (-1 / 4)) ∧
    MM9Endpoints.Scene.mirror (MM9Endpoints.Scene.middle.lower (-1 / 8)) =
      MM9Endpoints.Scene.mirror (MM9Endpoints.Scene.middle.upper (-1 / 8)) ∧
    MM9Endpoints.Scene.mirror (MM9Endpoints.Scene.middle.lower 0) =
      MM9Endpoints.Scene.mirror (MM9Endpoints.Scene.middle.upper 0) ∧
    MM9Endpoints.Scene.mirror (MM9Endpoints.Scene.middle.lower (1 / 8)) =
      MM9Endpoints.Scene.mirror (MM9Endpoints.Scene.middle.upper (1 / 8)) ∧
    MM9Endpoints.Scene.mirror (MM9Endpoints.Scene.after.lower (1 / 4)) =
      MM9Endpoints.Scene.mirror (MM9Endpoints.Scene.after.upper (1 / 4)) ∧
    ((-1 / 8 : ℝ) < 0 ∧ (0 : ℝ) < 1 / 8) ∧
    (∀ (scene : MM9Endpoints.Scene) (u : ℝ), (scene.lower u).2 < (scene.upper u).2) :=
  ⟨(MM9Endpoints.Scene.crossings .before _).mpr rfl,
   (MM9Endpoints.Scene.crossings .middle _).mpr (Or.inl rfl),
   (MM9Endpoints.Scene.crossings .middle _).mpr (Or.inr (Or.inl rfl)),
   (MM9Endpoints.Scene.crossings .middle _).mpr (Or.inr (Or.inr rfl)),
   (MM9Endpoints.Scene.crossings .after _).mpr rfl,
   by norm_num,
   fun scene u => scene.depth_order u u⟩

/-- Exact crossing counts of the expanded (`3`) and contracted (`1`) MM9
diagrams at both sites. -/
theorem mm9_site_crossing_counts (site : MM9Endpoints.Site) :
    (site.expanded (P := P) (k := k)).crossings = 3 ∧
    (site.contracted (P := P) (k := k)).crossings = 1 := by
  have h1 := congrArg List.length (site.expanded_signs (P := P) (k := k))
  have h2 := congrArg List.length (site.contracted_sign (P := P) (k := k))
  simp only [List.length_ofFn, List.length_cons, List.length_nil] at h1 h2
  exact ⟨h1, h2⟩

end MM9FramedAlgebra

end MM8AndMM9Geometry

/-! ### Section 4: Bordered Braid R3 Placement, Oriented Strips, Framed Endpoints & Evaluation -/

section R3GeometricClips

open R3Placement
open ExceptionalQuadruple (Plane planarDet)
open Gl2.Tangle

/-- The tubular coordinates `(y, n) ↦ tube b s y i n` form an explicit global
equivalence `ℝ × Plane ≃ Plane × ℝ` for every sheet `i : Fin 3`. -/
def r3TubeEquiv (b : Bool) (s : ℝ) (i : Fin 3) : (ℝ × Plane) ≃ (Plane × ℝ) where
  toFun p := tube b s p.1 i p.2
  invFun z := (z.1.2, normal b s i z)
  left_inv p := by
    ext
    · rfl
    · exact congrArg Prod.fst (normal_tube b s p.1 i p.2)
    · exact congrArg Prod.snd (normal_tube b s p.1 i p.2)
  right_inv z := tube_normal b s i z

/-- Distinct lifted R3 strands (`n = 0`) are disjoint in three-dimensional
space at every outer time `s` and every pair of heights `y, y'`. -/
theorem r3_tube_sheets_disjoint (b : Bool) (s y y' : ℝ) {i j : Fin 3} (hij : i ≠ j) :
    tube b s y i 0 ≠ tube b s y' j 0 := by
  intro h
  have hd : depth b i = depth b j := by
    have := congrArg Prod.snd h
    simpa [tube] using this
  cases b
  · simp only [depth, Bool.false_eq_true, ite_false] at hd
    exact hij (Fin.ext (Nat.cast_injective hd))
  · simp only [depth, ite_true] at hd
    exact hij (Fin.ext (Nat.cast_injective (neg_injective hd)))

/-- Flipping the uniform sign parameter `b` negates all three constant sheet
depths. -/
theorem r3_depth_flip (b : Bool) (i : Fin 3) : depth (!b) i = -(depth b i) := by
  cases b <;> simp [depth]

/-- For `b = true` the sheet depths are strictly decreasing (`0 > -1 > -2`),
while for `b = false` they are strictly increasing (`0 < 1 < 2`). -/
theorem r3_depth_monotonicity :
    StrictAnti (depth true) ∧ StrictMono (depth false) := by
  refine ⟨fun i j h => ?_, fun i j h => ?_⟩
  · simp only [depth, ite_true, neg_lt_neg_iff]
    exact Nat.cast_lt.mpr h
  · simp only [depth, Bool.false_eq_true, ite_false]
    exact Nat.cast_lt.mpr h

/-- Reading `heightSigns` on the constant R3 depths `depth b` recovers the
uniform triple `(b, b, b)` and therefore satisfies `R3Input.Compatible`. -/
theorem r3_heightSigns_depth (b : Bool) :
    heightSigns (depth b) = (b, b, b) ∧
      Gl2.Tangle.MovieTool.R3Input.Compatible b b b := by
  have h1 : heightSigns (depth b) = (b, b, b) := by
    cases b <;> norm_num [heightSigns, depth]
  refine ⟨h1, ?_⟩
  have hc := heights_compatible (depth b)
  rwa [h1] at hc

/-- For `down = false` (all three blue arrows pointing upward), the actual
planar crossing signs match `heightSigns (depth b)` identically. -/
theorem r3_crossing_signs_match_heightSigns (b : Bool) :
    (positiveCrossing b false 0 1, positiveCrossing b false 0 2,
      positiveCrossing b false 1 2) = heightSigns (depth b) := by
  rw [crossing_signs, (r3_heightSigns_depth b).1]
  simp

/-- Flipping all three depths reverses every crossing sign for any blue
orientation `down`. -/
theorem r3_crossing_signs_flip_depth (b down : Bool) :
    (positiveCrossing (!b) down 0 1, positiveCrossing (!b) down 0 2,
      positiveCrossing (!b) down 1 2) =
    (!(positiveCrossing b down 0 1), !(positiveCrossing b down 0 2),
      !(positiveCrossing b down 1 2)) := by
  have h1 := crossing_signs (!b) down
  have h2 := crossing_signs b down
  cases b <;> cases down <;> simp_all

/-- Trichotomy of the three R3 crossing heights across `s < 0`, `s = 0`, and
`0 < s` (matching the top-to-bottom pair orders `pairs true` and `pairs false`
of `R3FramedEndpoints`). -/
theorem r3_crossing_levels_trichotomy {s : ℝ} (hs : |s| ≤ 1 / 8) :
    (s < 0 → s < 0 ∧ (0 : ℝ) < -s ∧
      horizontal s (-s) 1 = horizontal s (-s) 2 ∧
      horizontal s 0 0 = horizontal s 0 2 ∧
      horizontal s s 0 = horizontal s s 1) ∧
    (s = 0 → horizontal s 0 0 = horizontal s 0 1 ∧
      horizontal s 0 1 = horizontal s 0 2) ∧
    (0 < s → -s < 0 ∧ (0 : ℝ) < s ∧
      horizontal s s 0 = horizontal s s 1 ∧
      horizontal s 0 0 = horizontal s 0 2 ∧
      horizontal s (-s) 1 = horizontal s (-s) 2) := by
  have h01 := (crossing_levels s s hs).1.mpr rfl
  have h02 := (crossing_levels s 0 hs).2.1.mpr rfl
  have h12 := (crossing_levels s (-s) hs).2.2.mpr rfl
  refine ⟨fun hneg => ⟨hneg, neg_pos.mpr hneg, h12, h02, h01⟩,
    fun h0 => ?_,
    fun hpos => ⟨neg_lt_zero.mpr hpos, hpos, h01, h02, h12⟩⟩
  subst h0
  exact ⟨h01, h01.symm.trans h02⟩

/-- The uniform upward orientation used by `R3FramedEndpoints.framed` has the
grouped ETW boundary type and is not alternating, whereas reversing only the
middle strand produces the alternating ETW boundary type. -/
theorem r3_boundary_type_examples :
    hasBoundary (fun _ => true) false ∧ ¬ hasBoundary (fun _ => true) true ∧
    hasBoundary ![true, false, true] true ∧ ¬ hasBoundary ![true, false, true] false := by
  have h1 := classify_boundary (fun _ : Fin 3 => true)
  have h2 := classify_boundary ![true, false, true]
  refine ⟨h1.2.mpr (by decide), fun h => by have := h1.1.mp h; exact this.2 rfl,
    h2.1.mpr (by decide), fun h => h2.2.mp h (by decide)⟩

/-- The planar Jacobian of the identity linear map is `1`. -/
theorem r3_jacobian_id : jacobian (ContinuousLinearMap.id ℝ Plane) = 1 := by
  norm_num [jacobian, planarDet]

/-- The planar Jacobian is multiplicative under composition of continuous
linear maps on `Plane`. -/
theorem r3_jacobian_comp (L M : Plane →L[ℝ] Plane) :
    jacobian (L.comp M) = jacobian L * jacobian M := by
  unfold jacobian
  change planarDet (L (M (1, 0))) (L (M (0, 1))) = jacobian L * planarDet (M (1, 0)) (M (0, 1))
  exact transformed_area L (M (1, 0)) (M (0, 1))

/-- Composition of two orientation-preserving R3 evaluation charts is again an
orientation-preserving R3 evaluation chart (`R3Placement` + `R3GroupedEvaluation`). -/
def r3ChartComp (c₂ c₁ : Chart) : Chart where
  plane := c₁.plane.trans c₂.plane
  smooth := c₂.smooth.comp c₁.smooth
  smooth_inv := c₁.smooth_inv.comp c₂.smooth_inv
  positive p := by
    have h1 := (c₁.smooth.differentiable (by simp) p).hasFDerivAt
    have h2 := (c₂.smooth.differentiable (by simp) (c₁.plane p)).hasFDerivAt
    have hcomp := (h2.comp p h1).fderiv
    change 0 < jacobian (fderiv ℝ (c₂.plane ∘ c₁.plane) p)
    rw [hcomp, r3_jacobian_comp]
    exact mul_pos (c₂.positive (c₁.plane p)) (c₁.positive p)

/-- The inverse of an orientation-preserving R3 evaluation chart is again an
orientation-preserving R3 evaluation chart. -/
def r3ChartSymm (c : Chart) : Chart where
  plane := c.plane.symm
  smooth := c.smooth_inv
  smooth_inv := c.smooth
  positive p := by
    let q := c.plane.symm p
    have h1 : HasFDerivAt (fun x => c.plane.symm x) (fderiv ℝ c.plane.symm p) p :=
      (c.smooth_inv.differentiable (by simp) p).hasFDerivAt
    have h2 : HasFDerivAt (fun x => c.plane x) (fderiv ℝ c.plane q) q :=
      (c.smooth.differentiable (by simp) q).hasFDerivAt
    have hcomp : HasFDerivAt (fun x => c.plane (c.plane.symm x))
        ((fderiv ℝ c.plane q).comp (fderiv ℝ c.plane.symm p)) p := h2.comp p h1
    have hid : (fun x => c.plane (c.plane.symm x)) = id :=
      funext fun x => c.plane.apply_symm_apply x
    rw [hid] at hcomp
    have heq : (fderiv ℝ c.plane q).comp (fderiv ℝ c.plane.symm p) =
        ContinuousLinearMap.id ℝ Plane := hcomp.unique (hasFDerivAt_id p)
    have hjac : jacobian (fderiv ℝ c.plane q) * jacobian (fderiv ℝ c.plane.symm p) = 1 := by
      rw [← r3_jacobian_comp, heq, r3_jacobian_id]
    have hpos := c.positive q
    by_contra hle
    push Not at hle
    have : jacobian (fderiv ℝ c.plane q) * jacobian (fderiv ℝ c.plane.symm p) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hpos.le hle
    linarith

/-- Left and right identity laws for `referenceChart` under `r3ChartComp`. -/
theorem r3ChartComp_reference (c : Chart) (p : Plane) :
    (r3ChartComp referenceChart c).plane p = c.plane p ∧
    (r3ChartComp c referenceChart).plane p = c.plane p ∧
    (r3ChartComp c (r3ChartSymm c)).plane p = p ∧
    (r3ChartComp (r3ChartSymm c) c).plane p = p := by
  refine ⟨rfl, rfl, c.plane.apply_symm_apply p, c.plane.symm_apply_apply p⟩

/-- In any orientation-preserving chart `c`, at all three actual crossing
levels `y ∈ {s, 0, -s}` (for `|s| ≤ 1 / 8`), the placed crossing determinant
has the exact same sign as the reference planar determinant. -/
theorem r3_chart_preserves_all_crossing_signs (c : Chart) {s : ℝ} (hs : |s| ≤ 1 / 8) :
    (0 < planarDet (deriv (fun v => c.plane (horizontal s v 0, v)) s)
        (deriv (fun v => c.plane (horizontal s v 1, v)) s) ↔
      0 < planarDet (tangent false 0) (tangent false 1)) ∧
    (0 < planarDet (deriv (fun v => c.plane (horizontal s v 0, v)) 0)
        (deriv (fun v => c.plane (horizontal s v 2, v)) 0) ↔
      0 < planarDet (tangent false 0) (tangent false 2)) ∧
    (0 < planarDet (deriv (fun v => c.plane (horizontal s v 1, v)) (-s))
        (deriv (fun v => c.plane (horizontal s v 2, v)) (-s)) ↔
      0 < planarDet (tangent false 1) (tangent false 2)) := by
  have hs2 : s ^ 2 < 1 / 16 := by
    have ha := abs_le.mp hs
    nlinarith [ha.1, ha.2]
  have hns2 : (-s) ^ 2 < 1 / 16 := by simpa only [neg_sq] using hs2
  exact ⟨placed_positive_iff c s s hs2 0 1 ((crossing_levels s s hs).1.mpr rfl),
    placed_positive_iff c s 0 (by norm_num) 0 2 ((crossing_levels s 0 hs).2.1.mpr rfl),
    placed_positive_iff c s (-s) hns2 1 2 ((crossing_levels s (-s) hs).2.2.mpr rfl)⟩

/-- Convex combination of any two R3 graph smoothings at `t ∈ [0, 1]` is again
a valid `Smoothing`, showing that the space of oriented smoothings is convex. -/
def r3SmoothingConvexComb (A B : Smoothing) (t : unitInterval) : Smoothing where
  x i y := (trace A B t i y).1
  smooth i := by
    change ContDiff ℝ ∞ (fun y => (1 - (t : ℝ)) * A.x i y + (t : ℝ) * B.x i y)
    exact (contDiff_const.mul (A.smooth i)).add (contDiff_const.mul (B.smooth i))
  ordered y := trace_ordered A B t y
  collar i y h := congrArg Prod.fst (trace_collar A B t i y h)

/-- Endpoint and time-reversal symmetry identities for the linear smoothing
interpolation `trace A B`. -/
theorem r3_trace_endpoints_and_symm (A B : Smoothing) (t : unitInterval) (i : Fin 3) (y : ℝ) :
    trace A B 0 i y = (A.x i y, y) ∧
    trace A B 1 i y = (B.x i y, y) ∧
    trace B A (unitInterval.symm t) i y = trace A B t i y := by
  refine ⟨by simp [trace], by simp [trace], ?_⟩
  ext
  · change (1 - (1 - (t : ℝ))) * B.x i y + (1 - (t : ℝ)) * A.x i y =
      (1 - (t : ℝ)) * A.x i y + (t : ℝ) * B.x i y
    ring
  · rfl

/-- Outside the central disk `1 / 8 ≤ y ^ 2`, the standard straightening
`R3Placement.standard` agrees with the exact lower and upper end positions
`±1, 0, ∓1` of `R3Placement.end_positions`. -/
theorem r3_standard_ends_match_horizontal (s : ℝ) :
    (standard.x 0 (-1), standard.x 1 (-1), standard.x 2 (-1)) =
      (horizontal s (-1) 0, horizontal s (-1) 1, horizontal s (-1) 2) ∧
    (standard.x 0 1, standard.x 1 1, standard.x 2 1) =
      (horizontal s 1 2, horizontal s 1 1, horizontal s 1 0) := by
  obtain ⟨hbot, htop⟩ := end_positions s
  have ht0 : horizontal s 1 0 = 1 := (Prod.mk.inj htop).1
  have ht1 : horizontal s 1 1 = 0 := (Prod.mk.inj (Prod.mk.inj htop).2).1
  have ht2 : horizontal s 1 2 = -1 := (Prod.mk.inj (Prod.mk.inj htop).2).2
  rw [hbot, ht0, ht1, ht2]
  simp only [standard.collar _ _ (by norm_num : (1 / 8 : ℝ) ≤ (-1 : ℝ) ^ 2),
    standard.collar _ _ (by norm_num : (1 / 8 : ℝ) ≤ (1 : ℝ) ^ 2)]
  norm_num

/-- `sameStrip` is completely independent of the planar embedding and both
boundary smoothings, and therefore defines an equivalence relation on `Arcs`. -/
theorem r3_sameStrip_invariant_and_equiv {Z₁ Z₂ : Type}
    (place₁ : Plane ↪ Z₁) (place₂ : Plane ↪ Z₂) (A₁ B₁ A₂ B₂ : Smoothing) :
    (∀ a b, sameStrip place₁ A₁ B₁ a b ↔ sameStrip place₂ A₂ B₂ a b) ∧
    (∀ a, sameStrip place₁ A₁ B₁ a a) ∧
    (∀ a b, sameStrip place₁ A₁ B₁ a b → sameStrip place₁ B₁ A₁ b a) ∧
    (∀ a b c, sameStrip place₁ A₁ B₁ a b → sameStrip place₁ B₁ A₂ b c →
      sameStrip place₁ A₁ A₂ a c) := by
  refine ⟨fun a b => (sameStrip_iff place₁ A₁ B₁ a b).trans (sameStrip_iff place₂ A₂ B₂ a b).symm,
    fun a => (sameStrip_iff place₁ A₁ B₁ a a).mpr rfl,
    fun a b h => (sameStrip_iff place₁ B₁ A₁ b a).mpr ((sameStrip_iff place₁ A₁ B₁ a b).mp h).symm,
    fun a b c hab hbc => (sameStrip_iff place₁ A₁ A₂ a c).mpr
      (((sameStrip_iff place₁ A₁ B₁ a b).mp hab).trans
        ((sameStrip_iff place₁ B₁ A₂ b c).mp hbc))⟩

section R3FramedAndGroupedAlgebra

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- The BHPW oriented-strip product matrix `entry place A B` is completely
invariant under changing the planar embedding and both smoothings. -/
theorem r3_entry_invariant {R : Type} [CommRing R] {Z₁ Z₂ : Type}
    (place₁ : Plane ↪ Z₁) (place₂ : Plane ↪ Z₂) (A₁ B₁ A₂ B₂ : Smoothing) :
    (entry (R := R) place₁ A₁ B₁ : Matrix _ _ R) = entry place₂ A₂ B₂ := by
  funext col₁ col₂
  exact Web.chi_congr (forall_congr' fun a => forall_congr' fun b =>
    imp_congr_left ((sameStrip_iff place₁ A₁ B₁ a b).trans (sameStrip_iff place₂ A₂ B₂ a b).symm))

/-- Explicit diagonal formula for `entry place A B`: it vanishes off the
diagonal and on the diagonal equals the indicator of rank-constant colorings. -/
theorem r3_entry_apply {R : Type} [CommRing R] {Z : Type}
    (place : Plane ↪ Z) (A B : Smoothing)
    (col₁ col₂ : ReidemeisterThree.Arcs → Bool) :
    entry (R := R) place A B col₁ col₂ =
      if col₁ = col₂ then Web.chi (∀ a b, rank a = rank b → col₁ a = col₁ b) else 0 := by
  by_cases h : col₁ = col₂
  · subst col₂
    simp only [↓reduceIte]
    exact Web.chi_congr (forall_congr' fun a => forall_congr' fun b =>
      imp_congr_left (sameStrip_iff place A B a b))
  · rw [ite_eq_right h]
    apply Web.chi_neg
    intro hall
    exact h (funext fun a => hall a a ((sameStrip_iff place A B a a).mpr rfl))

/-- The oriented-strip product matrix `entry place A B` is symmetric under
matrix transpose and under swapping the two boundary smoothings. -/
theorem r3_entry_symm_and_transpose {R : Type} [CommRing R] {Z : Type}
    (place : Plane ↪ Z) (A B : Smoothing) :
    Matrix.transpose (entry (R := R) place A B) = entry place A B ∧
    (entry (R := R) place A B : Matrix _ _ R) = entry place B A := by
  refine ⟨?_, r3_entry_invariant place place A B B A⟩
  ext col₁ col₂
  simp only [Matrix.transpose_apply, r3_entry_apply]
  by_cases h : col₁ = col₂
  · subst col₂; simp
  · rw [ite_eq_right (Ne.symm h), ite_eq_right h]

/-- The oriented-strip product matrix `entry place A B` is idempotent under
matrix multiplication (`(entry A B) * (entry B C) = entry A C`) over any
commutative ring, reflecting cancellation of intermediate product cylinders. -/
theorem r3_entry_idempotent {R : Type} [CommRing R] {Z : Type}
    (place : Plane ↪ Z) (A B C : Smoothing) :
    (Matrix.of (entry (R := R) place A B)) * (Matrix.of (entry (R := R) place B C)) =
      Matrix.of (entry (R := R) place A C) := by
  classical
  ext col₁ col₂
  rw [Matrix.mul_apply, Finset.sum_eq_single col₁]
  · change entry (R := R) place A B col₁ col₁ * entry place B C col₁ col₂ =
      entry place A C col₁ col₂
    rw [r3_entry_apply, r3_entry_apply, r3_entry_apply]
    simp only [↓reduceIte]
    by_cases h : col₁ = col₂
    · subst col₂
      simp only [↓reduceIte]
      unfold Web.chi
      split_ifs <;> simp
    · rw [ite_eq_right h, mul_zero]
  · intro mid _ hne
    change entry (R := R) place A B col₁ mid * entry place B C mid col₂ = 0
    rw [r3_entry_apply, ite_eq_right hne.symm, zero_mul]
  · intro hmem
    exact (hmem (Finset.mem_univ col₁)).elim

/-- The smooth R3 cutoff function is bounded in `[0, 1]` and even in `y`. -/
theorem r3_cutoff_bounds_and_even (y : ℝ) :
    0 ≤ cutoff y ∧ cutoff y ≤ 1 ∧ cutoff (-y) = cutoff y :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _, by simp [cutoff]⟩

/-- Reflecting vertical height `y ↦ -y` swaps the two outer R3 strands `0 ↔ 2`
while fixing the moving middle strand `1`. -/
theorem r3_horizontal_neg_y (s y : ℝ) :
    horizontal s (-y) 0 = horizontal s y 2 ∧
    horizontal s (-y) 1 = horizontal s y 1 ∧
    horizontal s (-y) 2 = horizontal s y 0 := by
  simp [horizontal, (r3_cutoff_bounds_and_even y).2.2]

/-- At `u = 0`, the oriented blue curve passes through `(horizontal s 0 i, 0)`
with exact derivative `tangent down i`. -/
theorem r3_blueCurve_zero_and_deriv (s : ℝ) (down : Bool) (i : Fin 3) :
    blueCurve s down i 0 = (horizontal s 0 i, 0) ∧
    HasDerivAt (blueCurve s down i) (tangent down i) 0 := by
  refine ⟨?_, blue_derivative s 0 (by norm_num) down i⟩
  unfold blueCurve
  cases down <;> fin_cases i <;> simp

/-- The convex combination `r3SmoothingConvexComb` recovers `A` at `t = 0`,
`B` at `t = 1`, and is idempotent on identical smoothings (`A = B`). -/
theorem r3_smoothingConvexComb_endpoints (A B : Smoothing) (t : unitInterval)
    (i : Fin 3) (y : ℝ) :
    (r3SmoothingConvexComb A B 0).x i y = A.x i y ∧
    (r3SmoothingConvexComb A B 1).x i y = B.x i y ∧
    (r3SmoothingConvexComb A A t).x i y = A.x i y := by
  refine ⟨by simp [r3SmoothingConvexComb, trace], by simp [r3SmoothingConvexComb, trace], ?_⟩
  change (1 - (t : ℝ)) * A.x i y + (t : ℝ) * A.x i y = A.x i y
  ring

/-- The framing ledger total of any uniform framed R3 endpoint recovers the
exact supplied reference framing on all three physical strands. -/
theorem r3_framed_ledger_total {R : Type} [CommRing R] {P : Gl2.Pigments R} {k : Type}
    (left b : Bool) (ref : Fin 3 → ℤ) (i : Fin 3) :
    (framed (P := P) (k := k) left b ref).ledger.total i = ref i := by
  simp only [FramedDiagram.ledger, FrameLedger.total, self_writhe left b ref i, zero_add]
  rfl

/-- Composing the forward and backward framed R3 transports preserves every
component label, boundary attachment, self-writhe, and framing correction. -/
theorem r3_transport_roundtrip {R : Type} [CommRing R] {P : Gl2.Pigments R} {k : Type}
    (l b : Bool) (ref : Fin 3 → ℤ) :
    let t₁ := transport (P := P) (k := k) l b ref
    let t₂ := transport (P := P) (k := k) (!l) b ref
    (∀ i, t₂.component (t₁.component i) = i) ∧
    (∀ p,
      t₂.component (t₁.component
        ((framed (P := P) (k := k) l b ref).decoration.boundaryComponent p)) =
      (framed (P := P) (k := k) l b ref).decoration.boundaryComponent p) ∧
    (∀ i, (framed (P := P) (k := k) (!l) b ref).ledger.total (t₁.component i) = ref i) :=
  ⟨fun _ => rfl, fun _ => rfl, fun i => r3_framed_ledger_total (!l) b ref i⟩

section R3GroupedChainAlgebra

variable {R : Type} [CommRing R] {P : Gl2.Pigments R} {k : Type} [CommRing k]
  [Algebra k R] [Invertible (2 : R)]

/-- Forward and backward evaluated grouped R3 chain maps are chain-homotopy
inverses in `Cx (FoamCat P k (Fin 3))`. -/
theorem r3_groupedMap_homotopy_inverses (b : Bool) (ref : Fin 3 → ℤ)
    (place₁ place₂ : Chart) (A B C D : Smoothing) :
    Cx.Homotopic
      (groupedMap (Grouped.braid (P := P) (k := k) b true ref place₁ A B) ≫
        groupedMap (Grouped.braid (P := P) (k := k) b false ref place₂ C D)) (𝟙 _) ∧
    Cx.Homotopic
      (groupedMap (Grouped.braid (P := P) (k := k) b false ref place₂ C D) ≫
        groupedMap (Grouped.braid (P := P) (k := k) b true ref place₁ A B)) (𝟙 _) := by
  simp only [groupedMap]
  exact ⟨(MovieTool.R3Placement.braidEquiv (P := P) (k := k) b).hom_inv,
    (MovieTool.R3Placement.braidEquiv (P := P) (k := k) b).inv_hom⟩

/-- Package the forward and backward evaluated grouped R3 generators as an
explicit chain homotopy equivalence `Cx.HEquiv` between the two uniform framed
endpoints. -/
def r3GroupedHEquiv (b : Bool) (ref : Fin 3 → ℤ)
    (place₁ place₂ : Chart) (A B C D : Smoothing) :
    Cx.HEquiv
      ((framed (P := P) (k := k) true b ref).diagram.complex)
      ((framed (P := P) (k := k) false b ref).diagram.complex) where
  hom := groupedMap (Grouped.braid (P := P) (k := k) b true ref place₁ A B)
  inv := groupedMap (Grouped.braid (P := P) (k := k) b false ref place₂ C D)
  hom_inv := (r3_groupedMap_homotopy_inverses b ref place₁ place₂ A B C D).1
  inv_hom := (r3_groupedMap_homotopy_inverses b ref place₁ place₂ A B C D).2

/-- The evaluated grouped R3 primitive blocks are invariant under arbitrary
chart composition (`r3ChartComp`), chart inversion (`r3ChartSymm`), and
convex combinations of boundary smoothings (`r3SmoothingConvexComb`). -/
theorem r3_grouped_primitive_chart_and_smoothing_invariant
    (c₁ c₂ : Chart) (A B : Smoothing) (t : unitInterval) (b : Bool) (ref : Fin 3 → ℤ) :
    entry (R := R) (r3ChartComp c₂ c₁).plane.toEmbedding A (r3SmoothingConvexComb A B t) =
      (MovieTool.R3Input.forwardEntry (p := b) (q := b) (r := b)
        (groupedMap (groupedTemplate (P := P) (k := k) b true ref
          (r3ChartComp c₂ c₁) A (r3SmoothingConvexComb A B t)).model)).val ∧
    entry (R := R) (r3ChartSymm c₁).plane.toEmbedding (r3SmoothingConvexComb A B t) A =
      (MovieTool.R3Input.backwardEntry (p := b) (q := b) (r := b)
        (groupedMap (groupedTemplate (P := P) (k := k) b false ref
          (r3ChartSymm c₁) (r3SmoothingConvexComb A B t) A).model)).val :=
  ⟨(grouped_primitive (P := P) (k := k) (r3ChartComp c₂ c₁) A
      (r3SmoothingConvexComb A B t) b ref).1,
   (grouped_primitive (P := P) (k := k) (r3ChartSymm c₁) A
      (r3SmoothingConvexComb A B t) b ref).2⟩

/-- Packaged bordered braid R3 geometric-clips unification structure combining
tube/normal geometry, crossing-level trichotomy, the orientation-preserving
`Chart` group, `Smoothing` convexity, idempotent chart-invariant strip
projectors, framed endpoints with zero self-writhe, and `groupedMap` chain
homotopy equivalences. -/
structure R3GeometricClipsPackage (P : Gl2.Pigments R) (k : Type) [CommRing k]
    [Algebra k R] [Invertible (2 : R)] where
  /-- Global tubular coordinate equivalences for every depth sign, time, and sheet. -/
  tubeEquiv : Bool → ℝ → Fin 3 → (ℝ × Plane) ≃ (Plane × ℝ)
  /-- Orientation-preserving chart composition. -/
  chartComp : Chart → Chart → Chart
  /-- Orientation-preserving chart inversion. -/
  chartSymm : Chart → Chart
  /-- Convex combination of graph smoothings. -/
  smoothingComb : Smoothing → Smoothing → unitInterval → Smoothing
  /-- Framed blackboard transports across uniform R3 moves. -/
  framedTransport : ∀ (l b : Bool) (ref : Fin 3 → ℤ),
    BlackboardTransport (framed (P := P) (k := k) l b ref) (framed (!l) b ref)
  /-- Local R3 template generator family. -/
  template : ∀ (b left : Bool) (ref : Fin 3 → ℤ), Chart → Smoothing → Smoothing →
    AdditionalTemplate (groupedTemplates (P := P) (k := k)) (boundary fun _ => true)
      .reidemeisterThree (framed left b ref) (framed (!left) b ref)
  /-- Explicit chain homotopy equivalence between the uniform framed endpoints. -/
  groupedHEquiv : ∀ (b : Bool) (ref : Fin 3 → ℤ), Chart → Chart →
    Smoothing → Smoothing → Smoothing → Smoothing →
    Cx.HEquiv
      ((framed (P := P) (k := k) true b ref).diagram.complex)
      ((framed (P := P) (k := k) false b ref).diagram.complex)
  /-- Exact agreement between oriented-strip projectors and evaluated grouped
  primitive blocks in every chart. -/
  primitive_agreement : ∀ (place : Chart) (A B : Smoothing) (b : Bool) (ref : Fin 3 → ℤ),
    entry place.plane.toEmbedding A B =
      (MovieTool.R3Input.forwardEntry (p := b) (q := b) (r := b)
        (groupedMap (template b true ref place A B).model)).val ∧
    entry place.plane.toEmbedding B A =
      (MovieTool.R3Input.backwardEntry (p := b) (q := b) (r := b)
        (groupedMap (template b false ref place B A).model)).val
  /-- Idempotency of the oriented-strip product matrix. -/
  entry_idempotent : ∀ (place : Chart) (A B C : Smoothing),
    (Matrix.of (entry (R := R) place.plane.toEmbedding A B)) *
      (Matrix.of (entry (R := R) place.plane.toEmbedding B C)) =
      Matrix.of (entry (R := R) place.plane.toEmbedding A C)

/-- Canonical realization of `R3GeometricClipsPackage`. -/
def r3GeometricClipsPackage : R3GeometricClipsPackage P k where
  tubeEquiv := r3TubeEquiv
  chartComp := r3ChartComp
  chartSymm := r3ChartSymm
  smoothingComb := r3SmoothingConvexComb
  framedTransport := transport
  template := groupedTemplate
  groupedHEquiv := r3GroupedHEquiv
  primitive_agreement := grouped_primitive
  entry_idempotent place A B C :=
    r3_entry_idempotent place.plane.toEmbedding A B C

/-- Reversing `r3GroupedHEquiv` exchanges the forward and backward evaluated
grouped R3 chain maps while preserving the homotopy equivalence. -/
theorem r3GroupedHEquiv_symm (b : Bool) (ref : Fin 3 → ℤ)
    (place₁ place₂ : Chart) (A B C D : Smoothing) :
    (r3GroupedHEquiv (P := P) (k := k) b ref place₁ place₂ A B C D).symm.hom =
      groupedMap (Grouped.braid (P := P) (k := k) b false ref place₂ C D) ∧
    (r3GroupedHEquiv (P := P) (k := k) b ref place₁ place₂ A B C D).symm.inv =
      groupedMap (Grouped.braid (P := P) (k := k) b true ref place₁ A B) :=
  ⟨rfl, rfl⟩

end R3GroupedChainAlgebra

end R3FramedAndGroupedAlgebra

end R3GeometricClips

/-! ### Section 5: Master Grand-Unification Assembly -/

section MasterUnification

/-- Simultaneous height-separation theorem uniting an MM6 quadratic chart and an
MM8 linear chart on one common punctured neighborhood of `0`: MM6 exhibits
two-sided quadratic separation while MM8 exhibits three-way linear separation
with one-sided physical triple emergence. -/
theorem mm6_mm8_simultaneous_height_exclusion
    (c₆ : MM6HeightChart 0) (c₈ : MM8HeightChart) :
    ∃ (k₆ k₈ : ℝ), 0 < k₆ ∧ 0 < k₈ ∧
      ∀ᶠ s in 𝓝[≠] (0 : ℝ),
        k₆ * s ^ 2 ≤ |c₆.height s (c₆.triple s) - c₆.height s (c₆.pair s)| ∧
        c₆.height s (c₆.triple s) ≠ c₆.height s (c₆.pair s) ∧
        k₈ * |s| ≤ |c₈.r1 s| ∧
        k₈ * |s| ≤ |c₈.r3 (c₈.separation s)| ∧
        k₈ * |s| ≤ |c₈.r3 (c₈.separation s) - c₈.r1 s| ∧
        (0 < c₈.separation s ↔ 0 < c₈.speed * s) := by
  obtain ⟨k₆, hk₆, hb₆⟩ := exists_mm6_quadratic_lower_bound c₆
  obtain ⟨k₈, hk₈, hb₈⟩ := c₈.exists_linear_gap
  refine ⟨k₆, k₈, hk₆, hk₈, ?_⟩
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds hb₆,
    mm6_eventually_height_ne c₆, hb₈, c₈.eventually_physical_side]
    with s h6 hne6 ⟨h81, h83, h831⟩ hside
  refine ⟨by simpa only [sub_zero] using h6, hne6, h81, h83, h831, hside⟩

/-- Comparative height-separation hierarchy across MM6 (two-sided quadratic),
MM8 (one-sided three-way linear), and MM9 (strict constant interleaving of
regular levels around the two cubic R2 tangencies). -/
theorem mm6_mm8_mm9_height_separation_hierarchy
    (c₆ : MM6HeightChart 0) (c₈ : MM8HeightChart) :
    (∃ k₆ > 0, ∀ᶠ s in 𝓝 (0 : ℝ),
      k₆ * s ^ 2 ≤ |c₆.height s (c₆.triple s) - c₆.height s (c₆.pair s)|) ∧
    (∃ k₈ > 0, ∀ᶠ s in 𝓝[≠] (0 : ℝ),
      k₈ * |s| ≤ |c₈.r1 s| ∧ k₈ * |s| ≤ |c₈.r3 (c₈.separation s)| ∧
      k₈ * |s| ≤ |c₈.r3 (c₈.separation s) - c₈.r1 s|) ∧
    (MM9Endpoints.Scene.before.height < -(2 * (1 / (8 * Real.sqrt 3)) ^ 3) ∧
      -(2 * (1 / (8 * Real.sqrt 3)) ^ 3) < MM9Endpoints.Scene.middle.height ∧
      MM9Endpoints.Scene.middle.height < -(2 * (-(1 / (8 * Real.sqrt 3))) ^ 3) ∧
      -(2 * (-(1 / (8 * Real.sqrt 3))) ^ 3) < MM9Endpoints.Scene.after.height) := by
  obtain ⟨k₆, hk₆, h₆⟩ := exists_mm6_quadratic_lower_bound c₆
  obtain ⟨k₈, hk₈, h₈⟩ := c₈.exists_linear_gap
  obtain ⟨_, _, h1, h2, h3, h4⟩ := mm9_tangency_interleaving
  exact ⟨⟨k₆, hk₆, h₆.mono fun s hs => by simpa only [sub_zero] using hs⟩,
    ⟨k₈, hk₈, h₈⟩, ⟨h1, h2, h3, h4⟩⟩

/-- Unified geometric crossing-sign census across all three bordered clip
families: MM7 (positive curl, negative/positive bigon), MM9 (negative outer
stills, `-, +, -` middle overlap), and R3 (uniform `+++`/`---` and alternating
`+-+`/`-+-`). -/
theorem geometric_clips_crossing_sign_census :
    (0 < MM7Endpoints.Scene.curl.crossingDet (1 / 4) ∧
      MM7Endpoints.Scene.bigon.crossingDet (1 / 8) < 0 ∧
      0 < MM7Endpoints.Scene.bigon.crossingDet (1 / 4)) ∧
    (MM9Endpoints.Scene.before.crossingDet (-1 / 4) < 0 ∧
      MM9Endpoints.Scene.middle.crossingDet (-1 / 8) < 0 ∧
      0 < MM9Endpoints.Scene.middle.crossingDet 0 ∧
      MM9Endpoints.Scene.middle.crossingDet (1 / 8) < 0 ∧
      MM9Endpoints.Scene.after.crossingDet (1 / 4) < 0) ∧
    (∀ b down : Bool,
      (R3Placement.positiveCrossing b down 0 1,
        R3Placement.positiveCrossing b down 0 2,
        R3Placement.positiveCrossing b down 1 2) =
      (if down then !b else b, b, if down then !b else b)) :=
  ⟨MM7Endpoints.Scene.crossing_signs, MM9Endpoints.Scene.crossing_signs,
    R3Placement.crossing_signs⟩

section MasterAtlasAlgebra

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {R : Type} [CommRing R] {P : Gl2.Pigments R} {k : Type} [CommRing k]
  [Algebra k R] [Invertible (2 : R)]

/-- Unified framed-ledger theorem across MM7 (1 component), MM9 (2 components),
and R3 (3 components): in all three geometric clip families, every decorated
presentation recovers the exact supplied closure-reference framing on every
component. -/
theorem geometric_clips_framed_ledger_unification
    (ref₁ : ℤ) (ref₂ : Fin 2 → ℤ) (ref₃ : Fin 3 → ℤ) :
    (∀ (p : MM7Endpoints.Presentation) (i : Fin 1),
      (p.decorated (P := P) (k := k) ref₁).ledger.total i = ref₁) ∧
    (∀ (site : MM9Endpoints.Site) (withBigon : Bool) (i : Fin 2),
      (site.decorate (P := P) (k := k) withBigon ref₂).ledger.total i = ref₂ i) ∧
    (∀ (left b : Bool) (i : Fin 3),
      (R3Placement.framed (P := P) (k := k) left b ref₃).ledger.total i = ref₃ i) :=
  ⟨fun p i => p.total ref₁ i,
   fun site wb i => mm9_decorate_ledger_total site wb ref₂ i,
   fun l b i => r3_framed_ledger_total l b ref₃ i⟩

/-- Master unconditional reference atlas uniting the MM7, MM9, and bordered
braid R3 geometric-clip pillars. -/
structure GeometricClipsReferenceAtlas (P : Gl2.Pigments R) (k : Type) [CommRing k]
    [Algebra k R] [Invertible (2 : R)] where
  /-- Complete MM7 endpoints, boundary placement, local R1/R2 clips, and
  stationary product-cylinder package. -/
  mm7 : MM7GeometricClipsPackage P k
  /-- Complete MM9 overlap scenes, cubic tangencies, and blackboard transport
  package. -/
  mm9 : MM9OverlapPackage P k
  /-- Complete bordered braid R3 placement, chart group, smoothing convexity,
  framed endpoints, and grouped evaluation package. -/
  r3 : R3GeometricClipsPackage P k
  /-- Unified geometric crossing-sign census across MM7, MM9, and R3. -/
  crossing_census :
    (0 < MM7Endpoints.Scene.curl.crossingDet (1 / 4) ∧
      MM7Endpoints.Scene.bigon.crossingDet (1 / 8) < 0 ∧
      0 < MM7Endpoints.Scene.bigon.crossingDet (1 / 4)) ∧
    (MM9Endpoints.Scene.before.crossingDet (-1 / 4) < 0 ∧
      MM9Endpoints.Scene.middle.crossingDet (-1 / 8) < 0 ∧
      0 < MM9Endpoints.Scene.middle.crossingDet 0 ∧
      MM9Endpoints.Scene.middle.crossingDet (1 / 8) < 0 ∧
      MM9Endpoints.Scene.after.crossingDet (1 / 4) < 0) ∧
    (∀ b down : Bool,
      (R3Placement.positiveCrossing b down 0 1,
        R3Placement.positiveCrossing b down 0 2,
        R3Placement.positiveCrossing b down 1 2) =
      (if down then !b else b, b, if down then !b else b))

/-- Canonical unconditional realization of `GeometricClipsReferenceAtlas`. -/
def geometricClipsReferenceAtlas : GeometricClipsReferenceAtlas P k where
  mm7 := mm7GeometricClipsPackage
  mm9 := mm9OverlapPackage
  r3 := r3GeometricClipsPackage
  crossing_census := geometric_clips_crossing_sign_census

/-- Grand master unification package combining all fifteen leaves:
1. MM6 solved passage (`MM6GeometricIncidence`, `MM6HeightExclusion`),
2. MM8 mixed Morse + physical-height chart (`MM8MixedMorseCoordinates`,
   `MM8GeometricIncidence`),
3. MM8 separate-sheet equation & normal minor (`MM8SeparateSheet`),
4. MM8 odd-equation germ reading & linear exclusion (`MM8GeometricIncidence`,
   `MM8HeightExclusion`),
5. The complete MM7 + MM9 + R3 geometric-clips reference atlas
   (`MM7*`, `MM9Endpoints`, `R3*`). -/
structure MM6Through9AndR3MasterPackage {M : Type*} [TopologicalSpace M]
    [ChartedSpace FlagSourcePlane M] [IsManifold 𝓘(ℝ, FlagSourcePlane) ∞ M]
    (P : Gl2.Pigments R) (k : Type) [CommRing k] [Algebra k R] [Invertible (2 : R)]
    (H : ℝ × ℝ → ℝ) (r : ℝ → ℝ) (F : (ℝ × ℝ) × ℝ → ℝ)
    (Y : MM8Germ.Coordinates → ℝ) (B : MM8Germ.Equation) (e : ℝ)
    (A : FlagFamily M) (s : ℝ) (p : M) where
  /-- Solved MM6 passage with unique moving R2 critical branch and quadratic
  height gap. -/
  mm6 : MM6SolvedPassage H r
  /-- Solved MM8 mixed Morse splitting and inverted physical height chart. -/
  mm8Morse : MM8MixedMorseChart F
  /-- Solved MM8 odd-equation germ reading and linear height exclusion chart. -/
  mm8Reading : MM8GermReadingPackage Y B e
  /-- Regular MM8 separate-sheet defining equation and normal annihilator. -/
  mm8Sheet : MM8SeparateSheetPackage A s p
  /-- Unconditional MM7, MM9, and bordered braid R3 geometric-clips atlas. -/
  atlas : GeometricClipsReferenceAtlas P k
  /-- Simultaneous MM6 quadratic and MM8 three-way linear separation witness. -/
  simultaneous_exclusion :
    ∃ (k₆ k₈ : ℝ), 0 < k₆ ∧ 0 < k₈ ∧
      ∀ᶠ t in 𝓝[≠] (0 : ℝ),
        k₆ * t ^ 2 ≤ |mm6.chart.height t (mm6.chart.triple t) -
          mm6.chart.height t (mm6.chart.pair t)| ∧
        k₈ * |t| ≤ |mm8Reading.chart.r1 t| ∧
        k₈ * |t| ≤ |mm8Reading.chart.r3 (mm8Reading.chart.separation t)| ∧
        k₈ * |t| ≤ |mm8Reading.chart.r3 (mm8Reading.chart.separation t) -
          mm8Reading.chart.r1 t|

/-- Grand unification existence theorem: from the local geometric hypotheses
for MM6 passage, MM8 mixed Morse splitting, MM8 odd-equation jet minors, and
regular MM8 separate sheet, construct a complete
`MM6Through9AndR3MasterPackage` uniting all fifteen leaves. -/
theorem nonempty_mm6Through9AndR3MasterPackage {M : Type*} [TopologicalSpace M]
    [ChartedSpace FlagSourcePlane M] [IsManifold 𝓘(ℝ, FlagSourcePlane) ∞ M]
    {H : ℝ × ℝ → ℝ} (hH : ContDiffAt ℝ ∞ H 0)
    {r : ℝ → ℝ} (hr : ContDiffAt ℝ ∞ r 0) (hr0 : r 0 = 0)
    (hm₆ : FlagConfiguration.IsMorseDoubleHeight H)
    (hp₆ : FlagConfiguration.CrossesDoubleExtremum H r)
    {F : (ℝ × ℝ) × ℝ → ℝ} {W : Set ((ℝ × ℝ) × ℝ)} (hW : W ∈ 𝓝 0)
    (hF : ContDiffOn ℝ ∞ F W) (hF0 : F 0 = 0)
    (hc₈ : deriv (fun y => F (0, y)) 0 = 0)
    (hm₈ : iteratedDeriv 2 (fun y => F (0, y)) 0 ≠ 0)
    (ht₈ : fderiv ℝ F 0 ((0, 1), 0) ≠ 0)
    {Y : MM8Germ.Coordinates → ℝ} (hY : ContDiff ℝ ∞ Y)
    {B : MM8Germ.Equation} (hB : ContDiffAt ℝ ∞ B 0)
    (hOdd : MM8Germ.IsOddEquation Y B) (hB0 : B 0 = 0)
    {e : ℝ} (he : e ≠ 0) (hBt : fderiv ℝ B 0 (0, 1) ≠ 0)
    (hBs : fderiv ℝ B 0 ((1, 0), 0) ≠ 0) (hBx : fderiv ℝ B 0 ((0, 1), 0) ≠ 0)
    (hBi : fderiv ℝ B 0 ((0, 1), 0) ≠ e * fderiv ℝ B 0 (0, 1))
    (A : FlagFamily M) {s : ℝ} {p : M}
    (hp : ¬ A.IsBranch s p) (ht : ¬ A.IsHeightCritical s p) :
    Nonempty (MM6Through9AndR3MasterPackage P k H r F Y B e A s p) := by
  obtain ⟨m6⟩ := nonempty_mm6SolvedPassage hH hr hr0 hm₆ hp₆
  obtain ⟨m8m⟩ := nonempty_mm8MixedMorseChart hW hF hF0 hc₈ hm₈ ht₈
  obtain ⟨m8r⟩ := nonempty_mm8GermReadingPackage hY hB hOdd hB0 he hBt hBs hBx hBi
  obtain ⟨m8s⟩ := nonempty_mm8SeparateSheetPackage A hp ht
  obtain ⟨k₆, k₈, hk₆, hk₈, hsim⟩ := mm6_mm8_simultaneous_height_exclusion m6.chart m8r.chart
  exact ⟨⟨m6, m8m, m8r, m8s, geometricClipsReferenceAtlas,
    ⟨k₆, k₈, hk₆, hk₈, hsim.mono fun t ht => ⟨ht.1, ht.2.2.1, ht.2.2.2.1, ht.2.2.2.2.1⟩⟩⟩⟩

/-- Time-reversal duality between MM6 and MM8: reversing outer time leaves the
MM6 leading quadratic coefficient invariant (preserving two-sided separation),
whereas reversing outer time on MM8 negates the separation speed (exchanging
the physical and non-physical sides). -/
theorem mm6_mm8_time_reversal_duality {s₀ : ℝ} (c₆ : MM6HeightChart s₀)
    (c₈ : MM8HeightChart) :
    mm6QuadraticCoeff (mm6ReverseTime c₆) = mm6QuadraticCoeff c₆ ∧
    (mm6ReverseTime c₆).speed = -c₆.speed ∧
    (mm8NegTime c₈).speed = -c₈.speed :=
  ⟨(mm6ReverseTime_invariants c₆).2, (mm6ReverseTime_invariants c₆).1, mm8NegTime_speed c₈⟩

/-- Unified blackboard-transport preservation theorem across MM7, MM9, and R3:
every recut, overlap, contraction, and braid transport preserves the total
framing ledger componentwise. -/
theorem geometric_clips_blackboard_transport_preservation
    (ref₁ : ℤ) (ref₂ : Fin 2 → ℤ) (ref₃ : Fin 3 → ℤ) :
    (∀ (r : MM7Endpoints.Recut) (i : Fin 1),
      (r.target.decorated (P := P) (k := k) ref₁).ledger.total
        ((r.framing (P := P) (k := k) ref₁).component i) =
      (r.source.decorated (P := P) (k := k) ref₁).ledger.total i) ∧
    (∀ (i : Fin 2),
      (MM9Endpoints.Site.right.decorate (P := P) (k := k) true ref₂).ledger.total
        ((mm9OverlapTransport (P := P) (k := k) ref₂).component i) =
      (MM9Endpoints.Site.left.decorate (P := P) (k := k) true ref₂).ledger.total i) ∧
    (∀ (site : MM9Endpoints.Site) (i : Fin 2),
      (site.decorate (P := P) (k := k) false ref₂).ledger.total
        ((mm9ContractionTransport (P := P) (k := k) site ref₂).component i) =
      (site.decorate (P := P) (k := k) true ref₂).ledger.total i) ∧
    (∀ (l b : Bool) (i : Fin 3),
      (R3Placement.framed (P := P) (k := k) (!l) b ref₃).ledger.total
        ((R3Placement.transport (P := P) (k := k) l b ref₃).component i) =
      (R3Placement.framed (P := P) (k := k) l b ref₃).ledger.total i) :=
  ⟨fun r i => (r.framing ref₁).total_preserved i,
   fun i => (mm9OverlapTransport ref₂).total_preserved i,
   fun site i => (mm9ContractionTransport site ref₂).total_preserved i,
   fun l b i => (R3Placement.transport l b ref₃).total_preserved i⟩

/-- Unified chain-level equivalence certificate extracted from
`GeometricClipsReferenceAtlas`: the two MM7 stationary product-cylinder maps
are strict isomorphisms, while the uniform R3 grouped generators form a chain
homotopy equivalence whose primitive block equals the idempotent strip
projector in every orientation-preserving chart. -/
theorem geometric_clips_chain_equivalences (atlas : GeometricClipsReferenceAtlas P k)
    (b : Bool) (ref : Fin 3 → ℤ) (place : R3Placement.Chart)
    (A B : R3Placement.Smoothing) :
    IsIso atlas.mm7.curlCylinder ∧
    IsIso atlas.mm7.bigonCylinder ∧
    Nonempty (Gl2.Tangle.Cx.HEquiv
      ((R3Placement.framed (P := P) (k := k) true b ref).diagram.complex)
      ((R3Placement.framed (P := P) (k := k) false b ref).diagram.complex)) ∧
    R3Placement.entry (R := R) place.plane.toEmbedding A B =
      (Gl2.Tangle.MovieTool.R3Input.forwardEntry (p := b) (q := b) (r := b)
        (R3Placement.groupedMap (atlas.r3.template b true ref place A B).model)).val :=
  ⟨atlas.mm7.isIso_curlCylinder, atlas.mm7.isIso_bigonCylinder,
   ⟨atlas.r3.groupedHEquiv b ref place place A B B A⟩,
   (atlas.r3.primitive_agreement place A B b ref).1⟩

/-- Master readout theorem on `MM6Through9AndR3MasterPackage`: extracts the
MM6 quadratic separation, the MM8 mixed Morse zero-locus graph equivalence,
the MM8 separate-sheet unit normal minor, the MM8 triple height separation,
and the complete MM7/MM9/R3 crossing-sign census in a single statement. -/
theorem MM6Through9AndR3MasterPackage.master_summary {M : Type*} [TopologicalSpace M]
    [ChartedSpace FlagSourcePlane M] [IsManifold 𝓘(ℝ, FlagSourcePlane) ∞ M]
    {H : ℝ × ℝ → ℝ} {r : ℝ → ℝ} {F : (ℝ × ℝ) × ℝ → ℝ}
    {Y : MM8Germ.Coordinates → ℝ} {B : MM8Germ.Equation} {e : ℝ}
    {A : FlagFamily M} {s : ℝ} {p : M}
    (pkg : MM6Through9AndR3MasterPackage P k H r F Y B e A s p) :
    (∃ k₆ > 0, ∀ᶠ t in 𝓝 (0 : ℝ), k₆ * t ^ 2 ≤ |H (t, r t) - H (t, pkg.mm6.chart.pair t)|) ∧
    (∀ᶠ z : (ℝ × ℝ) × ℝ in 𝓝 0,
      F z = 0 ↔
        pkg.mm8Morse.physHeight
          (z.1.1, -(pkg.mm8Morse.e * (pkg.mm8Morse.ψ z).2 ⟨0, by simp⟩ ^ 2)) = z.1.2) ∧
    (fderiv ℝ (fun z => pkg.mm8Sheet.equation (s, z)) (A.projection s p)
      (-pkg.mm8Sheet.slope, 1, 0) = 1) ∧
    (∀ᶠ z : MM8Germ.Coordinates in 𝓝 0,
      z.1.1 ≠ 0 → z.2 ≠ 0 → Y z = Y (z.1, -z.2) → z.1.2 + e * z.2 ^ 2 = 0 →
      z.1.2 ≠ 0 ∧ z.1.2 ≠ pkg.mm8Reading.chart.r1 z.1.1 ∧
        pkg.mm8Reading.chart.r1 z.1.1 ≠ 0) ∧
    (IsIso pkg.atlas.mm7.curlCylinder ∧ IsIso pkg.atlas.mm7.bigonCylinder) :=
  ⟨pkg.mm6.exists_quadratic_gap,
   pkg.mm8Morse.pullback_eq_zero_iff,
   pkg.mm8Sheet.normal_shear_eq_one,
   pkg.mm8Reading.eventually_triple_height_separated,
   ⟨pkg.atlas.mm7.isIso_curlCylinder, pkg.atlas.mm7.isIso_bigonCylinder⟩⟩

end MasterAtlasAlgebra

end MasterUnification

end ExoticS4.Lib.Movie.MM6Through9AndR3GeometricClipsAssembly
