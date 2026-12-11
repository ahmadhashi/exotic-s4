/-
Paper X & Paper F (Pants Shear, Cable-Orbit Inversion, Hole Slots, Cuff Movies &
Annular Front Isotopy Assembly):
Unifying all 15 `Paper.Manifold` leaf modules for smooth fiberwise pair-of-pants shears
and boundary degrees, planar twist diffeomorphisms, smooth cable-orbit annulus radius
and end inversion, outer/fixed/exchanged/node hole slot coordinates, stationary leg
sections and fixed-hole fundamental-group transport, cuff dot-movie disk actions and
simplicial strand substitution, and annular face-chart front isotopy.
-/
module

public import ExoticS4.Paper.Manifold.AnnularFaceCharts
public import ExoticS4.Paper.Manifold.AnnularFrontIsotopy
public import ExoticS4.Paper.Manifold.CableOrbitInversion
public import ExoticS4.Paper.Manifold.CableSmoothRadius
public import ExoticS4.Paper.Manifold.ExchangedHoleCoordinates
public import ExoticS4.Paper.Manifold.FixedHoleSlots
public import ExoticS4.Paper.Manifold.FixedHoleTransport
public import ExoticS4.Paper.Manifold.NodeSlots
public import ExoticS4.Paper.Manifold.OuterSlots
public import ExoticS4.Paper.Manifold.PantsCuffDiskAction
public import ExoticS4.Paper.Manifold.PantsCuffSubstitution
public import ExoticS4.Paper.Manifold.PantsDegree
public import ExoticS4.Paper.Manifold.PantsShear
public import ExoticS4.Paper.Manifold.StationarySections
public import ExoticS4.Paper.Manifold.Twist

/-!
# Pants Shear, Cable-Orbit Inversion, Hole Slots, Cuff Movies & Annular Front Isotopy Assembly

This flagship Paper-layer assembly unifies all 15 `Paper.Manifold` leaf modules into four
thematic geometric-algebraic packages and a top-level master unifying interface covering
Paper X (§2.1–§2.3, §5.9, Table 1 & Table 2) and Paper F (l.263–266, 354–368, 498–505,
578–586, 745–754, 1206–1283):

1. **Section 1 — Smooth Fiberwise Pants Shears, Boundary Degrees & Planar Twists
   (`PantsShearTwistPackage`)**:
   Unifies `PantsShear`, `PantsDegree`, and `Twist`. Develops the multiplicative group
   algebra of normalized complex phases and pants multipliers, the additive `ℤ × ℤ` action
   and annular-collar restrictions of smooth fiberwise shears `shearHomeomorph`, exact
   uniqueness and existence of zero-sum boundary degree realizations (`existsUnique_shear_degrees`,
   `existsUnique_coefficientChange_shear`, `sectionCoefficient_shear_unique`), four-region
   circle-loop degree evaluations, the planar twist diffeomorphism group (`twistHomeomorph`,
   radial-profile bounds, translation conjugation, inner half-turn reflection), and the
   exact commutation between fiberwise twists and pants shears.

2. **Section 2 — Cable Smooth Radius & Cable-Orbit End Inversion
   (`CableOrbitInversionPackage`)**:
   Unifies `CableSmoothRadius` and `CableOrbitInversion` (bridged to `PantsShear` and
   `PantsDegree`). Proves sharp uniform approximation bounds `|smoothPositive r - max 0 r| ≤ 1/100`,
   monotonicity, differentiability, and asymptotic laws for `smoothPositive`; constructs the
   smooth open partial homeomorphism `swapOrbitsHomeomorph` between the B and C punctured orbit
   disks, verifies cone-point matching and inverse polar-inversion laws, proves phase
   factorization via `PantsShear.phase`, maps the `1/4`-puncture ball into the fixed outer C
   cuff, and evaluates exact orientation-reversing winding degrees on the B-node orbit circle.

3. **Section 3 — Stationary Outer, Fixed-Hole, Exchanged-Hole & Node Slots, Leg Sections
   & Fundamental-Group Transport (`HoleSlotsSectionsTransportPackage`)**:
   Unifies `OuterSlots`, `FixedHoleSlots`, `StationarySections`, `FixedHoleTransport`,
   `ExchangedHoleCoordinates`, and `NodeSlots` (bridged to `PantsShear` and `PantsDegree`).
   Develops outer-slot and outer-base coordinate inversions, exact `OSpace` seam-overlap
   agreements (`seamTwo = seamFour` at `2|4`, `seamTwo = seamFive` at `2|5`), the `Circle × ℤ²`
   torus-slope action and iterated midpoint relations on `fixedHoleSlotBlock`, exact Table-1
   stationary leg-section fiber/base degrees and their transformation under `PantsShear.shear`,
   fixed-hole fundamental-group transport in `BundleSpace` and `OSpace` (including its
   abelianized homology check), deck-involution symmetry of double-cover exchanged-hole
   coordinates, and unified inner/outer seam matching for the B and C node charts (expressing
   the C-node inner phase explicitly via `PantsShear.phase`).

4. **Section 4 — Cuff Dot-Movie Disk Actions, Simplicial Strand Substitution & Annular
   Face-Chart Front Isotopy (`CuffMovieAnnularFrontPackage`)**:
   Unifies `PantsCuffDiskAction`, `PantsCuffSubstitution`, `AnnularFaceCharts`, and
   `AnnularFrontIsotopy` (bridged to `Twist`). Establishes chain-level double-dot
   annihilation (`two_movies`, `postDot_twice`, `placed_twice`, `signed_movies_twice`) and
   radial-closure bend/slide commutation; develops the functoriality, basis evaluation,
   spatial refinement, and collision null-homotopy (`collision_evaluation`, `collisionNull`,
   `chart_collision`) of simplicial strand substitution; proves front/back annular face-chart
   duality, quarter-turn inner/outer radial projections, exact identification of transverse
   disk rotation with `Twist.twist`, ray invariance of `frontPlacement` about `-1`, and
   boundary-fixed front/back solid-torus ambient isotopies descending through meridional
   closure while preserving signed crossings and positive normal-frame orientation.

5. **Section 5 — Master Unifying Assembly & Flagship Cross-Leaf Theorems
   (`PantsShearFixedHoleOrbitMasterAssembly`)**:
   Bundles all four section packages with explicit coherence fields and proves four flagship
   master theorems unifying all 15 `Paper.Manifold` leaf modules end to end.
-/

set_option autoImplicit false

open Set Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff unitInterval BigOperators

@[expose] public noncomputable section

namespace ExoticS4.Paper.Manifold.PantsShearFixedHoleOrbitAssembly

/-! ## Section 1: Smooth Fiberwise Pants Shears, Boundary Degrees & Planar Twists -/

section PantsShearTwist

open ExoticS4.KnotBar
open ExoticS4.KnotBar.PantsShear

/-! ### Normalized Complex Phase & Multiplier Algebra (`PantsShear`) -/

/-- The phase of `1` is `1`. -/
@[simp] theorem phase_one : phase (1 : ℂ) = 1 := by
  simp [phase]

/-- The phase of a unit-norm complex number is itself. -/
theorem phase_of_norm_eq_one {z : ℂ} (hz : ‖z‖ = 1) : phase z = z := by
  simp [phase, hz]

/-- Phase is idempotent on nonzero complex numbers. -/
theorem phase_phase {z : ℂ} (hz : z ≠ 0) : phase (phase z) = phase z :=
  phase_of_norm_eq_one (norm_phase hz)

/-- The phase of `-z` is the negative of the phase of `z`. -/
theorem phase_neg (z : ℂ) : phase (-z) = -phase z := by
  simp [phase, neg_div]

/-- The phase of `z⁻¹` is the inverse of the phase of `z`. -/
theorem phase_inv (z : ℂ) : phase z⁻¹ = (phase z)⁻¹ := by
  simp [phase, div_eq_mul_inv, mul_comm]

/-- Phase commutes with integer powers on nonzero complex numbers. -/
theorem phase_zpow {z : ℂ} (hz : z ≠ 0) (n : ℤ) : phase (z ^ n) = phase z ^ n := by
  induction n using Int.induction_on with
  | zero => simp
  | succ k ih =>
    rw [zpow_add_one₀ hz, zpow_add_one₀ (phase_ne_zero hz), phase_mul, ih]
  | pred k ih =>
    rw [zpow_sub_one₀ hz, zpow_sub_one₀ (phase_ne_zero hz), phase_mul, phase_inv, ih]

/-- Scaling by a positive real number preserves the phase of any complex number. -/
theorem phase_pos_real_mul {r : ℝ} (hr : 0 < r) (z : ℂ) :
    phase ((r : ℂ) * z) = phase z := by
  rw [phase_mul]
  have h1 : phase (r : ℂ) = 1 := by
    simp [phase, Complex.norm_real, Real.norm_of_nonneg hr.le, hr.ne']
  rw [h1, one_mul]

/-- Reconstructing a nonzero complex number from its norm and phase. -/
theorem norm_mul_phase {z : ℂ} (hz : z ≠ 0) : (‖z‖ : ℂ) * phase z = z := by
  rw [phase, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz))]

/-- The phase of the complex conjugate is the conjugate of the phase. -/
theorem phase_conj (z : ℂ) : phase ((starRingEnd ℂ) z) = (starRingEnd ℂ) (phase z) := by
  simp [phase, map_div₀]

/-- A unit-norm complex number's phase equals its coercion from `Circle`. -/
theorem coe_circlePhase (z : ℂ) (hz : z ≠ 0) : (circlePhase z hz : ℂ) = phase z := rfl

/-- The zero-exponent multiplier is identically `1`. -/
@[simp] theorem multiplier_zero (z : ℂ) : multiplier 0 0 z = 1 := by
  simp [multiplier]

/-- Subtracting exponent pairs divides the corresponding multipliers on `pants`. -/
theorem multiplier_sub (a b c d : ℤ) {z : ℂ} (hz : z ∈ pants) :
    multiplier (a - c) (b - d) z = multiplier a b z / multiplier c d z := by
  rw [sub_eq_add_neg, sub_eq_add_neg, multiplier_add a b (-c) (-d) hz,
    multiplier_neg c d z, div_eq_mul_inv]

/-- Multiplying two multipliers on `pants` is commutative. -/
theorem multiplier_comm (a b c d : ℤ) (z : ℂ) :
    multiplier a b z * multiplier c d z = multiplier c d z * multiplier a b z :=
  mul_comm _ _

/-- Integer powers of a multiplier scale both exponents. -/
theorem multiplier_zpow (a b n : ℤ) (z : ℂ) :
    multiplier a b z ^ n = multiplier (n * a) (n * b) z := by
  simp only [multiplier, mul_zpow, ← zpow_mul, mul_comm a n, mul_comm b n]

/-- The circle-valued multiplier map on the pair of pants. -/
def circleMultiplier (a b : ℤ) (z : pants) : Circle :=
  ⟨multiplier a b z.val, mem_sphere_zero_iff_norm.mpr (norm_multiplier a b z.property)⟩

/-- Coercing `circleMultiplier` back to `ℂ` recovers `multiplier`. -/
@[simp] theorem coe_circleMultiplier (a b : ℤ) (z : pants) :
    (circleMultiplier a b z : ℂ) = multiplier a b z.val := rfl

/-- `circleMultiplier` is multiplicative in the exponent pair `(a, b)`. -/
theorem circleMultiplier_add (a b c d : ℤ) (z : pants) :
    circleMultiplier (a + c) (b + d) z =
      circleMultiplier a b z * circleMultiplier c d z :=
  Circle.ext (multiplier_add a b c d z.property)

/-- Negating exponents inverts `circleMultiplier`. -/
theorem circleMultiplier_neg (a b : ℤ) (z : pants) :
    circleMultiplier (-a) (-b) z = (circleMultiplier a b z)⁻¹ := by
  apply Circle.ext
  rw [coe_circleMultiplier, Circle.coe_inv, coe_circleMultiplier, multiplier_neg]

/-- The zero exponent pair gives the identity in `Circle`. -/
@[simp] theorem circleMultiplier_zero (z : pants) :
    circleMultiplier 0 0 z = 1 :=
  Circle.ext (multiplier_zero z.val)

/-! ### Fiberwise Shear Groupoid & Annular Collar Restriction (`PantsShear`) -/

/-- The `(0, 0)` shear is the identity on `ℂ × ℂ`. -/
@[simp] theorem shear_zero (p : ℂ × ℂ) : shear 0 0 p = p := by
  simp [shear]

/-- A fiberwise shear fixes the base coordinate in the pants. -/
@[simp] theorem shear_snd (a b : ℤ) (p : ℂ × ℂ) : (shear a b p).2 = p.2 := rfl

/-- Any two fiberwise shears commute on `domain`. -/
theorem shear_comm (a b c d : ℤ) {p : ℂ × ℂ} (hp : p ∈ domain) :
    shear a b (shear c d p) = shear c d (shear a b p) := by
  rw [shear_add a b c d hp, shear_add c d a b hp, add_comm a c, add_comm b d]

/-- Composing a shear with the inverse of another subtracts their exponent pairs. -/
theorem shear_sub (a b c d : ℤ) {p : ℂ × ℂ} (hp : p ∈ domain) :
    shear a b (shear (-c) (-d) p) = shear (a - c) (b - d) p := by
  rw [shear_add a b (-c) (-d) hp, ← sub_eq_add_neg, ← sub_eq_add_neg]

/-- Every shear is injective on `domain`. -/
theorem shear_injOn (a b : ℤ) : Set.InjOn (shear a b) domain :=
  fun p hp q hq h ↦ by
    have := congrArg (shear (-a) (-b)) h
    rwa [shear_neg_shear a b hp, shear_neg_shear a b hq] at this

/-- Every shear maps `domain` bijectively onto `domain`. -/
theorem shear_bijOn (a b : ℤ) : Set.BijOn (shear a b) domain domain :=
  ⟨fun _ hp ↦ shear_mem a b hp, shear_injOn a b,
    fun p hp ↦ ⟨shear (-a) (-b) p, shear_mem (-a) (-b) hp, shear_shear_neg a b hp⟩⟩

/-- Basic source, target, and evaluation identities for `shearHomeomorph`. -/
@[simp] theorem shearHomeomorph_source (a b : ℤ) :
    (shearHomeomorph a b).source = domain := rfl

@[simp] theorem shearHomeomorph_target (a b : ℤ) :
    (shearHomeomorph a b).target = domain := rfl

@[simp] theorem shearHomeomorph_apply (a b : ℤ) (p : ℂ × ℂ) :
    shearHomeomorph a b p = shear a b p := rfl

@[simp] theorem shearHomeomorph_symm_apply (a b : ℤ) (p : ℂ × ℂ) :
    (shearHomeomorph a b).symm p = shear (-a) (-b) p := rfl

/-- The inverse of `shearHomeomorph a b` is `shearHomeomorph (-a) (-b)`. -/
theorem shearHomeomorph_symm_eq (a b : ℤ) :
    (shearHomeomorph a b).symm = shearHomeomorph (-a) (-b) := by
  ext p <;> simp [shearHomeomorph]

/-- A fiberwise shear preserves any open fiber annulus `r₁ < ‖p.1‖ < r₂` over `pants`. -/
def shearAnnulus (r₁ r₂ : ℝ) : Set (ℂ × ℂ) :=
  {p | r₁ < ‖p.1‖ ∧ ‖p.1‖ < r₂ ∧ p.2 ∈ pants}

/-- Every fiber annulus with `0 ≤ r₁` lies inside `domain`. -/
theorem shearAnnulus_subset_domain {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) :
    shearAnnulus r₁ r₂ ⊆ domain :=
  fun _ hp ↦ ⟨norm_pos_iff.mp (hr₁.trans_lt hp.1), hp.2.2⟩

/-- The open fiber annulus over `pants` is open. -/
theorem isOpen_shearAnnulus (r₁ r₂ : ℝ) : IsOpen (shearAnnulus r₁ r₂) :=
  (isOpen_lt continuous_const (continuous_norm.comp continuous_fst)).inter
    ((isOpen_lt (continuous_norm.comp continuous_fst) continuous_const).inter
      (isOpen_pants.preimage continuous_snd))

/-- A fiberwise shear maps any nonnegatively bounded fiber annulus into itself. -/
theorem shear_mem_annulus (a b : ℤ) {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) {p : ℂ × ℂ}
    (hp : p ∈ shearAnnulus r₁ r₂) : shear a b p ∈ shearAnnulus r₁ r₂ := by
  have hd : p ∈ domain := shearAnnulus_subset_domain hr₁ hp
  refine ⟨?_, ?_, hp.2.2⟩
  · rw [norm_shear_fst a b hd]; exact hp.1
  · rw [norm_shear_fst a b hd]; exact hp.2.1

/-- Explicit restriction of `shearHomeomorph a b` to any open fiber annulus over `pants`. -/
def shearAnnulusHomeomorph (a b : ℤ) (r₁ r₂ : ℝ) (hr₁ : 0 ≤ r₁) :
    OpenPartialHomeomorph (ℂ × ℂ) (ℂ × ℂ) where
  toFun := shear a b
  invFun := shear (-a) (-b)
  source := shearAnnulus r₁ r₂
  target := shearAnnulus r₁ r₂
  map_source' _ hp := shear_mem_annulus a b hr₁ hp
  map_target' _ hp := shear_mem_annulus (-a) (-b) hr₁ hp
  left_inv' _ hp := shear_neg_shear a b (shearAnnulus_subset_domain hr₁ hp)
  right_inv' _ hp := shear_shear_neg a b (shearAnnulus_subset_domain hr₁ hp)
  open_source := isOpen_shearAnnulus r₁ r₂
  open_target := isOpen_shearAnnulus r₁ r₂
  continuousOn_toFun :=
    ((contDiffOn_shear a b).mono (shearAnnulus_subset_domain hr₁)).continuousOn
  continuousOn_invFun :=
    ((contDiffOn_shear (-a) (-b)).mono (shearAnnulus_subset_domain hr₁)).continuousOn

/-- Both directions of the annular collar restriction of a pants shear are smooth. -/
theorem shearAnnulusHomeomorph_smooth (a b : ℤ) (r₁ r₂ : ℝ) (hr₁ : 0 ≤ r₁) :
    ContDiffOn ℝ ∞ (shearAnnulusHomeomorph a b r₁ r₂ hr₁)
      (shearAnnulusHomeomorph a b r₁ r₂ hr₁).source ∧
    ContDiffOn ℝ ∞ (shearAnnulusHomeomorph a b r₁ r₂ hr₁).symm
      (shearAnnulusHomeomorph a b r₁ r₂ hr₁).target :=
  ⟨(contDiffOn_shear a b).mono (shearAnnulus_subset_domain hr₁),
    (contDiffOn_shear (-a) (-b)).mono (shearAnnulus_subset_domain hr₁)⟩

/-! ### Boundary Loop Winding, Uniqueness & Table-1 Euler Realization (`PantsDegree`) -/

/-- `boundaryExponent` vanishes at `(0, 0)`. -/
@[simp] theorem boundaryExponent_zero (r : Fin 3) : boundaryExponent 0 0 r = 0 := by
  fin_cases r <;> simp [boundaryExponent]

/-- `boundaryExponent` is additive in the two shear coefficients. -/
theorem boundaryExponent_add (a b c d : ℤ) (r : Fin 3) :
    boundaryExponent (a + c) (b + d) r =
      boundaryExponent a b r + boundaryExponent c d r := by
  fin_cases r <;> simp [boundaryExponent]
  ring

/-- Negating shear coefficients negates `boundaryExponent`. -/
theorem boundaryExponent_neg (a b : ℤ) (r : Fin 3) :
    boundaryExponent (-a) (-b) r = -boundaryExponent a b r := by
  fin_cases r <;> simp [boundaryExponent]
  ring

/-- `boundaryExponent` is injective: the boundary degree triple determines `(a, b)` uniquely. -/
theorem boundaryExponent_injective :
    Function.Injective (fun p : ℤ × ℤ ↦ boundaryExponent p.1 p.2) := by
  rintro ⟨a, b⟩ ⟨c, d⟩ h
  have h0 : boundaryExponent a b 0 = boundaryExponent c d 0 := congrFun h 0
  have h1 : boundaryExponent a b 1 = boundaryExponent c d 1 := congrFun h 1
  simp only [boundaryExponent, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
  exact Prod.ext h0 h1

/-- The boundary degrees of the `(0, 0)` shear vanish on all three legs. -/
theorem degree_boundaryLoop_zero (r : Fin 3) :
    Circle.degree (boundaryLoop 0 0 r) = 0 := by
  rw [degree_boundaryLoop, boundaryExponent_zero]

/-- Boundary degrees add under addition of shear exponents. -/
theorem degree_boundaryLoop_add (a b c d : ℤ) (r : Fin 3) :
    Circle.degree (boundaryLoop (a + c) (b + d) r) =
      Circle.degree (boundaryLoop a b r) + Circle.degree (boundaryLoop c d r) := by
  simp only [degree_boundaryLoop, boundaryExponent_add]

/-- Boundary degrees negate under negation of shear exponents. -/
theorem degree_boundaryLoop_neg (a b : ℤ) (r : Fin 3) :
    Circle.degree (boundaryLoop (-a) (-b) r) = -Circle.degree (boundaryLoop a b r) := by
  simp only [degree_boundaryLoop, boundaryExponent_neg]

/-- The actual `Circle.degree` triple of any pants shear sums to zero over the three legs. -/
theorem degree_boundaryLoop_sum (a b : ℤ) :
    ∑ r : Fin 3, Circle.degree (boundaryLoop a b r) = 0 := by
  simp only [degree_boundaryLoop, boundaryExponent_sum]

/-- **Uniqueness and existence of pants-shear degree realizations (X l.644–646):**
Every zero-sum triple `d : Fin 3 → ℤ` is realized by a *unique* pair of integer shear
exponents `(a, b) : ℤ × ℤ`. -/
theorem existsUnique_shear_degrees (d : Fin 3 → ℤ) (hd : ∑ r, d r = 0) :
    ∃! p : ℤ × ℤ, ∀ r, Circle.degree (boundaryLoop p.1 p.2 r) = d r := by
  obtain ⟨a, b, hab⟩ := exists_shear_degrees d hd
  refine ⟨(a, b), hab, ?_⟩
  rintro ⟨c, e⟩ hce
  apply boundaryExponent_injective
  ext r
  dsimp only
  rw [← degree_boundaryLoop c e r, ← degree_boundaryLoop a b r, hce r, hab r]

/-- **Uniqueness and existence of Euler-preserving coefficient-change shears:**
Any two leg-coefficient triples with equal Euler sum are connected by a unique smooth pants
shear. -/
theorem existsUnique_coefficientChange_shear (h h' : Fin 3 → ℤ)
    (he : ∑ r, h r = ∑ r, h' r) :
    ∃! p : ℤ × ℤ, ∀ r, Circle.degree (boundaryLoop p.1 p.2 r) = h r - h' r :=
  existsUnique_shear_degrees _ (coefficientChange_sum h h' he)

/-- **Unique Table-1 seam shear realization:**
For each of the 8 seams `i : Fin 8`, there is a unique smooth fiberwise shear realizing the
transition from `referenceCoefficient (seamEulerNumber i)` to `sectionCoefficient i`, with
explicit exponents `(sectionCoefficient i 0, sectionCoefficient i 1)`. -/
theorem sectionCoefficient_shear_unique (i : Fin 8) :
    ∃! p : ℤ × ℤ, ∀ r, Circle.degree (boundaryLoop p.1 p.2 r) =
      sectionCoefficient i r - referenceCoefficient (seamEulerNumber i) r :=
  existsUnique_coefficientChange_shear _ _
    ((sectionCoefficient_sum i).trans (referenceCoefficient_sum _).symm)

/-- Explicit exponent formula for the unique Table-1 seam shear on seam `i`. -/
theorem sectionCoefficient_shear_explicit (i : Fin 8) (r : Fin 3) :
    Circle.degree (boundaryLoop (sectionCoefficient i 0) (sectionCoefficient i 1) r) =
      sectionCoefficient i r - referenceCoefficient (seamEulerNumber i) r := by
  rw [degree_boundaryLoop]
  have hsum : sectionCoefficient i 0 + sectionCoefficient i 1 + sectionCoefficient i 2 =
      seamEulerNumber i := by
    simpa [Fin.sum_univ_three, add_assoc] using sectionCoefficient_sum i
  fin_cases r <;> simp [boundaryExponent, referenceCoefficient]
  omega

/-- Winding degree of a pants multiplier on a counterclockwise circle enclosing both `0` and `1`. -/
theorem degree_multiplierLoop_circle_both (a b : ℤ) {c : ℂ} {r : ℝ} (hr : 0 < r)
    (h₀ : ‖c‖ < r) (h₁ : ‖c - 1‖ < r) :
    Circle.degree (multiplierLoop a b (circleLoop c r)
      (circleLoop_ne_zero (by simpa [abs_of_pos hr] using h₀.ne))
      (fun t hz ↦ circleLoop_ne_zero (by simpa [abs_of_pos hr] using h₁.ne) t
        ((circleLoop_sub c 1 r t).symm.trans hz))) = a + b := by
  rw [degree_multiplierLoop, degree_phaseLoop_inside hr h₀,
    degree_phaseLoop_subOne_circle (by simpa [abs_of_pos hr] using h₁.ne),
    degree_phaseLoop_inside hr h₁]
  ring

/-- Winding degree of a pants multiplier on a counterclockwise circle enclosing only `0`. -/
theorem degree_multiplierLoop_circle_zero_only (a b : ℤ) {c : ℂ} {r : ℝ} (hr : 0 < r)
    (h₀ : ‖c‖ < r) (h₁ : r < ‖c - 1‖) :
    Circle.degree (multiplierLoop a b (circleLoop c r)
      (circleLoop_ne_zero (by simpa [abs_of_pos hr] using h₀.ne))
      (fun t hz ↦ circleLoop_ne_zero (by simpa [abs_of_pos hr] using h₁.ne.symm) t
        ((circleLoop_sub c 1 r t).symm.trans hz))) = a := by
  rw [degree_multiplierLoop, degree_phaseLoop_inside hr h₀,
    degree_phaseLoop_subOne_circle (by simpa [abs_of_pos hr] using h₁.ne.symm),
    degree_phaseLoop_outside hr h₁]
  ring

/-- Winding degree of a pants multiplier on a counterclockwise circle enclosing only `1`. -/
theorem degree_multiplierLoop_circle_one_only (a b : ℤ) {c : ℂ} {r : ℝ} (hr : 0 < r)
    (h₀ : r < ‖c‖) (h₁ : ‖c - 1‖ < r) :
    Circle.degree (multiplierLoop a b (circleLoop c r)
      (circleLoop_ne_zero (by simpa [abs_of_pos hr] using h₀.ne.symm))
      (fun t hz ↦ circleLoop_ne_zero (by simpa [abs_of_pos hr] using h₁.ne) t
        ((circleLoop_sub c 1 r t).symm.trans hz))) = b := by
  rw [degree_multiplierLoop, degree_phaseLoop_outside hr h₀,
    degree_phaseLoop_subOne_circle (by simpa [abs_of_pos hr] using h₁.ne),
    degree_phaseLoop_inside hr h₁]
  ring

/-- Winding degree of a pants multiplier on a circle enclosing neither `0` nor `1`. -/
theorem degree_multiplierLoop_circle_neither (a b : ℤ) {c : ℂ} {r : ℝ} (hr : 0 < r)
    (h₀ : r < ‖c‖) (h₁ : r < ‖c - 1‖) :
    Circle.degree (multiplierLoop a b (circleLoop c r)
      (circleLoop_ne_zero (by simpa [abs_of_pos hr] using h₀.ne.symm))
      (fun t hz ↦ circleLoop_ne_zero (by simpa [abs_of_pos hr] using h₁.ne.symm) t
        ((circleLoop_sub c 1 r t).symm.trans hz))) = 0 := by
  rw [degree_multiplierLoop, degree_phaseLoop_outside hr h₀,
    degree_phaseLoop_subOne_circle (by simpa [abs_of_pos hr] using h₁.ne.symm),
    degree_phaseLoop_outside hr h₁]
  ring

/-! ### Planar Twist Diffeomorphism Group & Smooth Radial Profiles (`Twist`) -/

/-- A twist by angle `0` is the identity. -/
@[simp] theorem twist_zero (c : ℂ) (ρ : ℝ → ℝ) (z : ℂ) : twist c 0 ρ z = z := by
  simp [twist]

/-- Every twist fixes its center `c`. -/
@[simp] theorem twist_center (c : ℂ) (θ : ℝ) (ρ : ℝ → ℝ) : twist c θ ρ c = c := by
  simp [twist]

/-- A twist preserves the Euclidean distance `‖z - c‖` to its center. -/
theorem norm_twist_sub (c : ℂ) (θ : ℝ) (ρ : ℝ → ℝ) (z : ℂ) :
    ‖twist c θ ρ z - c‖ = ‖z - c‖ := by
  have h := normSq_twist_sub c θ ρ z
  rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq] at h
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h

/-- Twists with the same center and profile form a one-parameter additive group. -/
theorem twist_add (c : ℂ) (θ₁ θ₂ : ℝ) (ρ : ℝ → ℝ) (z : ℂ) :
    twist c θ₁ ρ (twist c θ₂ ρ z) = twist c (θ₁ + θ₂) ρ z := by
  have h := normSq_twist_sub c θ₂ ρ z
  rw [twist, h, twist_sub, mul_assoc, ← Complex.exp_add]
  congr 2
  congr 1
  push_cast
  ring

/-- Twists with the same center and profile commute. -/
theorem twist_comm (c : ℂ) (θ₁ θ₂ : ℝ) (ρ : ℝ → ℝ) (z : ℂ) :
    twist c θ₁ ρ (twist c θ₂ ρ z) = twist c θ₂ ρ (twist c θ₁ ρ z) := by
  rw [twist_add, twist_add, add_comm]

/-- Every twist is surjective and hence bijective. -/
theorem twist_surjective (c : ℂ) (θ : ℝ) (ρ : ℝ → ℝ) : Function.Surjective (twist c θ ρ) :=
  fun z ↦ ⟨twist c (-θ) ρ z, twist_twist_neg c θ ρ z⟩

theorem twist_bijective (c : ℂ) (θ : ℝ) (ρ : ℝ → ℝ) : Function.Bijective (twist c θ ρ) :=
  ⟨twist_injective c θ ρ, twist_surjective c θ ρ⟩

/-- Translating the center conjugates a twist by translation. -/
theorem twist_translate (c d : ℂ) (θ : ℝ) (ρ : ℝ → ℝ) (z : ℂ) :
    twist (c + d) θ ρ (z + d) = twist c θ ρ z + d := by
  simp only [twist, add_sub_add_right_eq_sub]
  ring

/-- A smooth twist as a global homeomorphism of `ℂ`. -/
def twistHomeomorph (c : ℂ) (θ : ℝ) {ρ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ) : ℂ ≃ₜ ℂ where
  toFun := twist c θ ρ
  invFun := twist c (-θ) ρ
  left_inv := twist_neg_twist c θ ρ
  right_inv := twist_twist_neg c θ ρ
  continuous_toFun := (contDiff_twist c θ hρ).continuous
  continuous_invFun := (contDiff_twist c (-θ) hρ).continuous

/-- Both directions of `twistHomeomorph` are `C^∞`. -/
theorem twistHomeomorph_smooth (c : ℂ) (θ : ℝ) {ρ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ) :
    ContDiff ℝ ∞ (twistHomeomorph c θ hρ) ∧
    ContDiff ℝ ∞ (twistHomeomorph c θ hρ).symm :=
  ⟨contDiff_twist c θ hρ, contDiff_twist c (-θ) hρ⟩

/-- The smooth radial profile takes values in `[0, 1]`. -/
theorem profile_mem_Icc (r₀ r₁ s : ℝ) : profile r₀ r₁ s ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

/-- The smooth radial profile is antitone in squared radius when `r₀² < r₁²`. -/
theorem profile_antitone {r₀ r₁ : ℝ} (h : r₀ ^ 2 < r₁ ^ 2) : Antitone (profile r₀ r₁) := by
  intro s₁ s₂ hs
  apply Real.smoothTransition.monotone
  exact div_le_div_of_nonneg_right (by linarith) (sub_pos.mpr h).le

/-- Inside the inner disk, a half-twist (`θ = π`) acts as point reflection `2c - z`. -/
theorem twist_pi_of_le (c : ℂ) {r₀ r₁ : ℝ} (h : r₀ ^ 2 < r₁ ^ 2) {z : ℂ}
    (hz : Complex.normSq (z - c) ≤ r₀ ^ 2) :
    twist c Real.pi (profile r₀ r₁) z = 2 * c - z := by
  rw [twist_of_le c Real.pi h hz, Complex.exp_pi_mul_I]
  ring

/-- Inside the inner disk, a full twist (`θ = 2π`) acts as the identity. -/
theorem twist_two_pi_of_le (c : ℂ) {r₀ r₁ : ℝ} (h : r₀ ^ 2 < r₁ ^ 2) {z : ℂ}
    (hz : Complex.normSq (z - c) ≤ r₀ ^ 2) :
    twist c (2 * Real.pi) (profile r₀ r₁) z = z := by
  rw [twist_of_le c (2 * Real.pi) h hz]
  have hexp : Complex.exp (((2 * Real.pi : ℝ) : ℂ) * Complex.I) = 1 := by
    push_cast
    exact Complex.exp_two_pi_mul_I
  rw [hexp, mul_one, add_sub_cancel]

/-- A twist centered at `c` maps any open annulus about `c` onto itself. -/
theorem twist_mem_annulus (c : ℂ) (θ : ℝ) (ρ : ℝ → ℝ) {r₁ r₂ : ℝ} {z : ℂ}
    (hz : r₁ < ‖z - c‖ ∧ ‖z - c‖ < r₂) :
    r₁ < ‖twist c θ ρ z - c‖ ∧ ‖twist c θ ρ z - c‖ < r₂ := by
  rw [norm_twist_sub]
  exact hz

/-! ### Cross-Leaf Bridge: `PantsShear` ↔ `Twist` -/

/-- Inside the inner disk of a profile twist, the phase about `c` rotates rigidly by `exp(iθ)`. -/
theorem phase_twist_of_le (c : ℂ) (θ : ℝ) {r₀ r₁ : ℝ} (h : r₀ ^ 2 < r₁ ^ 2) {z : ℂ}
    (hz : Complex.normSq (z - c) ≤ r₀ ^ 2) :
    phase (twist c θ (profile r₀ r₁) z - c) =
      phase (z - c) * Complex.exp ((θ : ℂ) * Complex.I) := by
  rw [twist_of_le c θ h hz, add_sub_cancel_left, phase_mul,
    phase_of_norm_eq_one (Complex.norm_exp_ofReal_mul_I θ)]

/-- Outside the outer disk of a profile twist, the phase about `c` is unchanged. -/
theorem phase_twist_of_ge (c : ℂ) (θ : ℝ) {r₀ r₁ : ℝ} (h : r₀ ^ 2 < r₁ ^ 2) {z : ℂ}
    (hz : r₁ ^ 2 ≤ Complex.normSq (z - c)) :
    phase (twist c θ (profile r₀ r₁) z - c) = phase (z - c) := by
  rw [twist_of_ge c θ h hz]

/-- **Cross-Leaf Commutation Theorem (`PantsShear` ↔ `Twist`):**
Applying a radial twist centered at `0` in the fiber variable commutes with every smooth
fiberwise pants shear `shear a b` on `domain`. -/
theorem shear_comm_fiber_twist (a b : ℤ) (θ : ℝ) (ρ : ℝ → ℝ) {p : ℂ × ℂ} (hp : p ∈ domain) :
    shear a b (twist 0 θ ρ p.1, p.2) =
      (twist 0 θ ρ (shear a b p).1, (shear a b p).2) := by
  have hnorm : Complex.normSq (p.1 * multiplier a b p.2 - 0) = Complex.normSq (p.1 - 0) := by
    simp only [sub_zero, map_mul, Complex.normSq_eq_norm_sq (multiplier a b p.2),
      norm_multiplier a b hp.2, one_pow, mul_one]
  apply Prod.ext
  · simp only [shear, twist, sub_zero, zero_add] at hnorm ⊢
    rw [hnorm]
    ring
  · rfl

/-- Bundled Section 1 package uniting `PantsShear`, `PantsDegree`, and `Twist`. -/
structure PantsShearTwistPackage where
  /-- Smooth fiberwise shear partial homeomorphism for each exponent pair. -/
  shearChart : ℤ → ℤ → OpenPartialHomeomorph (ℂ × ℂ) (ℂ × ℂ)
  /-- Both directions of every shear chart are `C^∞`. -/
  shear_smooth : ∀ a b : ℤ,
    ContDiffOn ℝ ∞ (shearChart a b) (shearChart a b).source ∧
    ContDiffOn ℝ ∞ (shearChart a b).symm (shearChart a b).target
  /-- Shears compose additively on `domain`. -/
  shear_compose : ∀ a b c d : ℤ, ∀ {p : ℂ × ℂ}, p ∈ domain →
    shearChart a b (shearChart c d p) = shearChart (a + c) (b + d) p
  /-- Shears preserve fiber norms. -/
  shear_norm : ∀ a b : ℤ, ∀ {p : ℂ × ℂ}, p ∈ domain →
    ‖(shearChart a b p).1‖ = ‖p.1‖
  /-- Every zero-sum triple is realized by a unique smooth pants shear. -/
  unique_degree_realization : ∀ d : Fin 3 → ℤ, (∑ r, d r = 0) →
    ∃! p : ℤ × ℤ, ∀ r, Circle.degree (boundaryLoop p.1 p.2 r) = d r
  /-- All 8 Table-1 seams admit unique smooth shears from their reference markings. -/
  tableOne_shear_unique : ∀ i : Fin 8,
    ∃! p : ℤ × ℤ, ∀ r, Circle.degree (boundaryLoop p.1 p.2 r) =
      sectionCoefficient i r - referenceCoefficient (seamEulerNumber i) r
  /-- Smooth planar profile twist homeomorphism. -/
  profileTwist : ℂ → ℝ → ℝ → ℝ → (ℂ ≃ₜ ℂ)
  /-- Profile twists are smooth in both directions. -/
  profileTwist_smooth : ∀ c θ r₀ r₁,
    ContDiff ℝ ∞ (profileTwist c θ r₀ r₁) ∧
    ContDiff ℝ ∞ (profileTwist c θ r₀ r₁).symm
  /-- Fiberwise twists centered at `0` commute with all pants shears on `domain`. -/
  shear_twist_comm : ∀ a b : ℤ, ∀ θ r₀ r₁ : ℝ, ∀ {p : ℂ × ℂ}, p ∈ domain →
    shearChart a b (profileTwist 0 θ r₀ r₁ p.1, p.2) =
      (profileTwist 0 θ r₀ r₁ (shearChart a b p).1, (shearChart a b p).2)

/-- Canonical Section 1 package uniting `PantsShear`, `PantsDegree`, and `Twist`. -/
def canonicalPantsShearTwistPackage : PantsShearTwistPackage where
  shearChart := shearHomeomorph
  shear_smooth := shearHomeomorph_smooth
  shear_compose := fun a b c d _ hp ↦ shear_add a b c d hp
  shear_norm := fun a b _ hp ↦ norm_shear_fst a b hp
  unique_degree_realization := existsUnique_shear_degrees
  tableOne_shear_unique := sectionCoefficient_shear_unique
  profileTwist := fun c θ r₀ r₁ ↦ twistHomeomorph c θ (contDiff_profile r₀ r₁)
  profileTwist_smooth := fun c θ r₀ r₁ ↦ twistHomeomorph_smooth c θ (contDiff_profile r₀ r₁)
  shear_twist_comm := fun a b θ r₀ r₁ _ hp ↦
    shear_comm_fiber_twist a b θ (profile r₀ r₁) hp

end PantsShearTwist

/-! ## Section 2: Cable Smooth Radius & Cable-Orbit End Inversion Package -/

section CableOrbitInversionSection

open ExoticS4.KnotBar
open ExoticS4.KnotBar.CableBar
open ExoticS4.KnotBar.PantsShear

/-! ### Smooth Positive Ramp & Uniform Approximation Bounds (`CableSmoothRadius`) -/

/-- `smoothPositive` vanishes at `0`. -/
@[simp] theorem smoothPositive_zero : smoothPositive 0 = 0 :=
  smoothPositive_zero_of_nonpos le_rfl

/-- `smoothPositive` equals `1` at `1`. -/
@[simp] theorem smoothPositive_one : smoothPositive 1 = 1 :=
  smoothPositive_eq_self (by norm_num)

/-- `smoothPositive` is continuous on `ℝ`. -/
theorem continuous_smoothPositive : Continuous smoothPositive :=
  contDiff_smoothPositive.continuous

/-- `smoothPositive` is everywhere differentiable on `ℝ`. -/
theorem differentiable_smoothPositive : Differentiable ℝ smoothPositive :=
  contDiff_smoothPositive.differentiable (by simp)

/-- Its derivative is everywhere nonnegative by monotonicity. -/
theorem deriv_smoothPositive_nonneg (r : ℝ) : 0 ≤ deriv smoothPositive r :=
  monotone_smoothPositive.deriv_nonneg

/-- `smoothPositive r` is bounded above by `max 0 r` everywhere on `ℝ`. -/
theorem smoothPositive_le_max (r : ℝ) : smoothPositive r ≤ max 0 r := by
  rcases le_or_gt r 0 with h | h
  · rw [smoothPositive_zero_of_nonpos h]
    exact le_max_left 0 r
  · exact (smoothPositive_le_self h.le).trans (le_max_right 0 r)

/-- For `r ≥ 0`, the approximation error `r - smoothPositive r` lies in `[0, 1/100]`. -/
theorem smoothPositive_error_nonneg_le {r : ℝ} (hr : 0 ≤ r) :
    0 ≤ r - smoothPositive r ∧ r - smoothPositive r ≤ 1 / 100 := by
  refine ⟨sub_nonneg.mpr (smoothPositive_le_self hr), ?_⟩
  rcases le_or_gt (1 / 100 : ℝ) r with h | h
  · rw [smoothPositive_eq_self h, sub_self]
    norm_num
  · linarith [smoothPositive_nonneg r]

/-- **Sharp global uniform approximation bound (`CableSmoothRadius`):**
Across the entire real line, `smoothPositive` approximates `max 0 r` uniformly within `1 / 100`. -/
theorem abs_smoothPositive_sub_max_le (r : ℝ) :
    |smoothPositive r - max 0 r| ≤ 1 / 100 := by
  rcases le_or_gt r 0 with h | h
  · rw [smoothPositive_zero_of_nonpos h, max_eq_left h, sub_self, abs_zero]
    norm_num
  · rw [max_eq_right h.le, abs_of_nonpos (sub_nonpos.mpr (smoothPositive_le_self h.le)),
      neg_sub]
    exact (smoothPositive_error_nonneg_le h.le).2

/-- Outside the transition band `(0, 1 / 100)`, `smoothPositive` is idempotent. -/
theorem smoothPositive_idempotent_outside {r : ℝ} (h : r ≤ 0 ∨ 1 / 100 ≤ r) :
    smoothPositive (smoothPositive r) = smoothPositive r := by
  rcases h with h | h
  · rw [smoothPositive_zero_of_nonpos h, smoothPositive_zero]
  · rw [smoothPositive_eq_self h, smoothPositive_eq_self h]

/-- `smoothPositive` maps `Icc 0 a` into `Icc 0 a` for every `a : ℝ`. -/
theorem smoothPositive_mapsTo_Icc (a : ℝ) :
    MapsTo smoothPositive (Icc 0 a) (Icc 0 a) :=
  fun _ hr ↦ ⟨smoothPositive_nonneg _, (smoothPositive_le_self hr.1).trans hr.2⟩

/-- `smoothPositive` diverges to `+∞` as `r → +∞`. -/
theorem smoothPositive_tendsto_atTop : Tendsto smoothPositive atTop atTop := by
  refine tendsto_atTop_mono' atTop ?_ tendsto_id
  filter_upwards [eventually_ge_atTop (1 / 100 : ℝ)] with r hr
  exact (smoothPositive_eq_self hr).ge

/-! ### Punctured Orbit Disks, Polar Inversion & Smooth Chart (`CableOrbitInversion`) -/

/-- The punctured B-orbit disk `ball 0 (9/4) \ {1}` is open. -/
theorem isOpen_bOrbitDisk : IsOpen (ball (0 : ℂ) (9 / 4) \ {1}) :=
  isOpen_ball.sdiff isClosed_singleton

/-- The punctured C-orbit disk `ball 1 (3/2) \ {2}` is open. -/
theorem isOpen_cOrbitDisk : IsOpen (ball (1 : ℂ) (3 / 2) \ {2}) :=
  isOpen_ball.sdiff isClosed_singleton

/-- The B-cone point `0` lies in the punctured B-orbit disk. -/
def bConePoint : ↥(ball (0 : ℂ) (9 / 4) \ {1}) :=
  ⟨0, by simp⟩

/-- The C-cone point `0` lies in the punctured C-orbit disk. -/
def cConePoint : ↥(ball (1 : ℂ) (3 / 2) \ {2}) :=
  ⟨0, by norm_num [mem_ball, dist_eq_norm]⟩

/-- The centered B-orbit coordinate of the B-cone point `0` is `-4 / 9`. -/
theorem bOrbitCoordinates_cone_val :
    (bOrbitCoordinates bConePoint).val = -(4 / 9 : ℂ) := by
  rw [bOrbitCoordinates_val]
  change ((4 / 9 : ℂ) * (0 - 1)) / (1 - (16 / 81 : ℂ) * 0) = _
  ring

/-- The centered B-orbit norm of the B-cone point `0` is `4 / 9`. -/
theorem norm_bOrbitCoordinates_cone_val :
    ‖(bOrbitCoordinates bConePoint).val‖ = 4 / 9 := by
  rw [bOrbitCoordinates_cone_val, norm_neg]
  norm_num [norm_div, Complex.norm_ofNat]

/-- The centered C-orbit coordinate `-12 / 13` maps to the C-cone point `0`. -/
theorem cOrbitCoordinates_symm_cone_val :
    (cOrbitCoordinates.symm ⟨-(12 / 13 : ℂ), by
      refine ⟨mem_ball_zero_iff.mpr ?_, by norm_num⟩
      rw [norm_neg]
      norm_num [norm_div, Complex.norm_ofNat]⟩).val = 0 := by
  rw [cOrbitCoordinates_symm_val]
  norm_num

/-- `swappedOrbitDisks` maps `bConePoint` to `cConePoint`. -/
theorem swappedOrbitDisks_bCone : swappedOrbitDisks bConePoint = cConePoint :=
  Subtype.ext (swappedOrbitDisks_zero bConePoint rfl)

/-- The inverse `swappedOrbitDisks.symm` maps `cConePoint` back to `bConePoint`. -/
theorem swappedOrbitDisks_symm_cCone : swappedOrbitDisks.symm cConePoint = bConePoint := by
  rw [← swappedOrbitDisks_bCone, Homeomorph.symm_apply_apply]

/-- `swapOrbits` vanishes at the B-cone point `0`. -/
@[simp] theorem swapOrbits_zero : swapOrbits 0 = 0 :=
  (swappedOrbitDisks_eq bConePoint).symm.trans (swappedOrbitDisks_zero bConePoint rfl)

/-- `swapOrbitsInv` vanishes at the C-cone point `0`. -/
@[simp] theorem swapOrbitsInv_zero : swapOrbitsInv 0 = 0 :=
  (swappedOrbitDisks_symm_eq cConePoint).symm.trans
    (congrArg Subtype.val swappedOrbitDisks_symm_cCone)

/-- Across the entire punctured B-orbit disk, `swapOrbits z = z * swapOrbitFactor z`. -/
theorem swapOrbits_eq_mul_factor {z : ℂ} (hz : z ∈ ball (0 : ℂ) (9 / 4) \ {1}) :
    swapOrbits z = z * swapOrbitFactor z := by
  let x : ↥(ball (0 : ℂ) (9 / 4) \ {1}) := ⟨z, hz⟩
  rw [← swappedOrbitDisks_eq x, swappedOrbitDisks_eq_mul x, swappedOrbitMultiplier_eq x]

/-- `swapOrbits` maps the punctured B-orbit disk into the punctured C-orbit disk. -/
theorem swapOrbits_mapsTo :
    MapsTo swapOrbits (ball (0 : ℂ) (9 / 4) \ {1}) (ball (1 : ℂ) (3 / 2) \ {2}) := by
  intro z hz
  rw [← swappedOrbitDisks_eq ⟨z, hz⟩]
  exact (swappedOrbitDisks ⟨z, hz⟩).property

/-- `swapOrbitsInv` maps the punctured C-orbit disk into the punctured B-orbit disk. -/
theorem swapOrbitsInv_mapsTo :
    MapsTo swapOrbitsInv (ball (1 : ℂ) (3 / 2) \ {2}) (ball (0 : ℂ) (9 / 4) \ {1}) := by
  intro z hz
  rw [← swappedOrbitDisks_symm_eq ⟨z, hz⟩]
  exact (swappedOrbitDisks.symm ⟨z, hz⟩).property

/-- `swapOrbitsInv` is a left inverse to `swapOrbits` on the punctured B-orbit disk. -/
theorem swapOrbits_left_inv {z : ℂ} (hz : z ∈ ball (0 : ℂ) (9 / 4) \ {1}) :
    swapOrbitsInv (swapOrbits z) = z := by
  let x : ↥(ball (0 : ℂ) (9 / 4) \ {1}) := ⟨z, hz⟩
  have h1 : swapOrbits z = (swappedOrbitDisks x).val := (swappedOrbitDisks_eq x).symm
  rw [h1, ← swappedOrbitDisks_symm_eq (swappedOrbitDisks x), Homeomorph.symm_apply_apply]

/-- `swapOrbitsInv` is a right inverse to `swapOrbits` on the punctured C-orbit disk. -/
theorem swapOrbits_right_inv {z : ℂ} (hz : z ∈ ball (1 : ℂ) (3 / 2) \ {2}) :
    swapOrbits (swapOrbitsInv z) = z := by
  let y : ↥(ball (1 : ℂ) (3 / 2) \ {2}) := ⟨z, hz⟩
  have h1 : swapOrbitsInv z = (swappedOrbitDisks.symm y).val := (swappedOrbitDisks_symm_eq y).symm
  rw [h1, ← swappedOrbitDisks_eq (swappedOrbitDisks.symm y), Homeomorph.apply_symm_apply]

/-- `swapOrbits` is `C^∞` on the punctured B-orbit disk. -/
theorem contDiffOn_swapOrbits :
    ContDiffOn ℝ ∞ swapOrbits (ball (0 : ℂ) (9 / 4) \ {1}) :=
  fun _ hz ↦ (contDiffAt_swapOrbits hz).contDiffWithinAt

/-- `swapOrbitsInv` is `C^∞` on the punctured C-orbit disk. -/
theorem contDiffOn_swapOrbitsInv :
    ContDiffOn ℝ ∞ swapOrbitsInv (ball (1 : ℂ) (3 / 2) \ {2}) :=
  fun _ hz ↦ (contDiffAt_swapOrbitsInv hz).contDiffWithinAt

/-- `swapOrbitFactor` is `C^∞` on the entire punctured B-orbit disk (including the cone `0`). -/
theorem contDiffOn_swapOrbitFactor :
    ContDiffOn ℝ ∞ swapOrbitFactor (ball (0 : ℂ) (9 / 4) \ {1}) :=
  fun _ hz ↦ (contDiffAt_swapOrbitFactor hz).contDiffWithinAt

/-- `swapOrbitFactor` never vanishes on the punctured B-orbit disk. -/
theorem swapOrbitFactor_ne_zero {z : ℂ} (hz : z ∈ ball (0 : ℂ) (9 / 4) \ {1}) :
    swapOrbitFactor z ≠ 0 := by
  rw [← swappedOrbitMultiplier_eq ⟨z, hz⟩]
  exact swappedOrbitMultiplier_ne_zero ⟨z, hz⟩

/-- The cable-orbit end exchange as a smooth `OpenPartialHomeomorph ℂ ℂ`. -/
def swapOrbitsHomeomorph : OpenPartialHomeomorph ℂ ℂ where
  toFun := swapOrbits
  invFun := swapOrbitsInv
  source := ball (0 : ℂ) (9 / 4) \ {1}
  target := ball (1 : ℂ) (3 / 2) \ {2}
  map_source' _ hz := swapOrbits_mapsTo hz
  map_target' _ hz := swapOrbitsInv_mapsTo hz
  left_inv' _ hz := swapOrbits_left_inv hz
  right_inv' _ hz := swapOrbits_right_inv hz
  open_source := isOpen_bOrbitDisk
  open_target := isOpen_cOrbitDisk
  continuousOn_toFun := contDiffOn_swapOrbits.continuousOn
  continuousOn_invFun := contDiffOn_swapOrbitsInv.continuousOn

/-- Both directions of `swapOrbitsHomeomorph` are `C^∞`. -/
theorem swapOrbitsHomeomorph_smooth :
    ContDiffOn ℝ ∞ swapOrbitsHomeomorph swapOrbitsHomeomorph.source ∧
    ContDiffOn ℝ ∞ swapOrbitsHomeomorph.symm swapOrbitsHomeomorph.target :=
  ⟨contDiffOn_swapOrbits, contDiffOn_swapOrbitsInv⟩

/-- Polar angle projection of `swappedOrbitDisks`: exact inversion in `Circle`. -/
theorem swappedOrbitDisks_polar_fst (z : ↥(ball (0 : ℂ) (9 / 4) \ {1})) :
    (TauCeti.Complex.UnitDisc.puncturedPolar (cOrbitCoordinates (swappedOrbitDisks z))).1 =
      ((TauCeti.Complex.UnitDisc.puncturedPolar (bOrbitCoordinates z)).1)⁻¹ :=
  congrArg Prod.fst (swappedOrbitDisks_polar z)

/-- Polar radius projection of `swappedOrbitDisks`: exact `radiusInversion` on `(0, 1)`. -/
theorem swappedOrbitDisks_polar_snd (z : ↥(ball (0 : ℂ) (9 / 4) \ {1})) :
    (TauCeti.Complex.UnitDisc.puncturedPolar (cOrbitCoordinates (swappedOrbitDisks z))).2 =
      radiusInversion (TauCeti.Complex.UnitDisc.puncturedPolar (bOrbitCoordinates z)).2 :=
  congrArg Prod.snd (swappedOrbitDisks_polar z)

/-- Inverse polar formula: `swappedOrbitDisks.symm` also reverses the angle and applies
`radiusInversion.symm`. -/
theorem swappedOrbitDisks_symm_polar (w : ↥(ball (1 : ℂ) (3 / 2) \ {2})) :
    TauCeti.Complex.UnitDisc.puncturedPolar (bOrbitCoordinates (swappedOrbitDisks.symm w)) =
      (((TauCeti.Complex.UnitDisc.puncturedPolar (cOrbitCoordinates w)).1)⁻¹,
        radiusInversion.symm
          (TauCeti.Complex.UnitDisc.puncturedPolar (cOrbitCoordinates w)).2) := by
  have h := swappedOrbitDisks_polar (swappedOrbitDisks.symm w)
  rw [Homeomorph.apply_symm_apply] at h
  apply Prod.ext
  · have h1 := congrArg Prod.fst h
    dsimp only at h1
    rw [h1, inv_inv]
  · have h2 := congrArg Prod.snd h
    dsimp only at h2
    rw [h2, Homeomorph.symm_apply_apply]

/-! ### Cross-Leaf Bridges: `CableOrbitInversion` ↔ `PantsShear` & `PantsDegree` -/

/-- **Norm factorization of the cable-orbit exchange:**
`‖swappedOrbitDisks z‖ = ‖z‖ * ‖swappedOrbitMultiplier z‖`. -/
theorem swappedOrbitDisks_norm_eq_mul (z : ↥(ball (0 : ℂ) (9 / 4) \ {1})) :
    ‖(swappedOrbitDisks z).val‖ = ‖z.val‖ * ‖swappedOrbitMultiplier z‖ := by
  rw [swappedOrbitDisks_eq_mul, norm_mul]

/-- **Phase factorization (`CableOrbitInversion` ↔ `PantsShear`):**
The normalized phase of `swappedOrbitDisks z` factors into the phase of `z` times the
nonvanishing phase of `swappedOrbitMultiplier z`. -/
theorem swappedOrbitDisks_phase_mul (z : ↥(ball (0 : ℂ) (9 / 4) \ {1})) :
    phase (swappedOrbitDisks z).val = phase z.val * phase (swappedOrbitMultiplier z) := by
  rw [swappedOrbitDisks_eq_mul, phase_mul]

/-- The `1/4`-puncture ball about `1` in the B-disk lands strictly inside the outer cuff
`5 / 4 < ‖w - 1‖ < 3 / 2` on the C side. -/
theorem swappedOrbitDisks_fixedCuff_annulus (z : ↥(ball (0 : ℂ) (9 / 4) \ {1}))
    (hz : ‖z.val - 1‖ < 1 / 4) :
    5 / 4 < ‖(swappedOrbitDisks z).val - 1‖ ∧ ‖(swappedOrbitDisks z).val - 1‖ < 3 / 2 := by
  obtain ⟨hpos, hle⟩ := swappedOrbitDisks_fixedCuff_depth z hz
  exact ⟨by linarith, by linarith⟩

/-- Any point on the B-node circle `‖z‖ = 121/64` avoids the ordinary C puncture `2` and has
real part strictly greater than `1` after exchange. -/
theorem swappedOrbitDisks_nodeCircle_props (z : ↥(ball (0 : ℂ) (9 / 4) \ {1}))
    (hz : ‖z.val‖ = 121 / 64) :
    1 < (swappedOrbitDisks z).val.re ∧ (swappedOrbitDisks z).val ≠ 2 :=
  ⟨swappedOrbitDisks_re_gt z hz,
    fun h ↦ (swappedOrbitDisks z).property.2 (mem_singleton_iff.mpr h)⟩

/-- Basepoint `121 / 64` on the B-node orbit circle inside the punctured B-orbit disk. -/
def bNodeBasePoint : ↥(ball (0 : ℂ) (9 / 4) \ {1}) :=
  ⟨(121 / 64 : ℂ), by
    refine ⟨mem_ball_zero_iff.mpr ?_, by norm_num⟩
    norm_num [norm_div, Complex.norm_ofNat]⟩

/-- Degree-`k` loop traversing the B-node orbit circle `‖z‖ = 121 / 64`. -/
def bNodeOrbitLoop (k : ℤ) : Path bNodeBasePoint bNodeBasePoint where
  toFun t := ⟨(121 / 64 : ℂ) * (fixedHoleExponentLoop k t : ℂ), by
    have hnorm : ‖(121 / 64 : ℂ) * (fixedHoleExponentLoop k t : ℂ)‖ = 121 / 64 := by
      rw [norm_mul, Circle.norm_coe, mul_one]
      norm_num [norm_div, Complex.norm_ofNat]
    refine ⟨mem_ball_zero_iff.mpr (by rw [hnorm]; norm_num), fun h ↦ ?_⟩
    rw [mem_singleton_iff] at h
    rw [h, norm_one] at hnorm
    norm_num at hnorm⟩
  continuous_toFun :=
    (continuous_const.mul
      (continuous_subtypeVal.comp (fixedHoleExponentLoop k).continuous)).subtype_mk _
  source' := Subtype.ext (by simp [fixedHoleExponentLoop, bNodeBasePoint])
  target' := Subtype.ext (by simp [fixedHoleExponentLoop, bNodeBasePoint])

/-- Helper showing that the swapped image of `bNodeBasePoint` avoids the C puncture `2`. -/
theorem swappedOrbitDisks_bNodeBase_sub_two_ne_zero :
    (swappedOrbitDisks bNodeBasePoint).val - 2 ≠ 0 :=
  sub_ne_zero.mpr (fun h ↦ (swappedOrbitDisks bNodeBasePoint).property.2 (mem_singleton_iff.mpr h))

/-- Normalized phase loop about the ordinary C puncture `2` induced by `swappedOrbitDisks`
along `bNodeOrbitLoop k`. -/
def bNodeOrbitImagePhaseLoop (k : ℤ) :
    Path (circlePhase ((swappedOrbitDisks bNodeBasePoint).val - 2)
        swappedOrbitDisks_bNodeBase_sub_two_ne_zero)
      (circlePhase ((swappedOrbitDisks bNodeBasePoint).val - 2)
        swappedOrbitDisks_bNodeBase_sub_two_ne_zero) where
  toFun t := circlePhase ((swappedOrbitDisks (bNodeOrbitLoop k t)).val - 2)
    (sub_ne_zero.mpr
      (fun h ↦ (swappedOrbitDisks (bNodeOrbitLoop k t)).property.2 (mem_singleton_iff.mpr h)))
  continuous_toFun := by
    have hc : Continuous (fun t : I ↦ (swappedOrbitDisks (bNodeOrbitLoop k t)).val - 2) :=
      (continuous_subtypeVal.comp
        (swappedOrbitDisks.continuous.comp (bNodeOrbitLoop k).continuous)).sub continuous_const
    exact (contDiffOn_phase.continuousOn.comp_continuous hc (fun t ↦
      sub_ne_zero.mpr (fun h ↦ (swappedOrbitDisks (bNodeOrbitLoop k t)).property.2
        (mem_singleton_iff.mpr h)))).subtype_mk _
  source' := by
    apply Circle.ext
    change phase ((swappedOrbitDisks (bNodeOrbitLoop k 0)).val - 2) =
      phase ((swappedOrbitDisks bNodeBasePoint).val - 2)
    rw [(bNodeOrbitLoop k).source]
  target' := by
    apply Circle.ext
    change phase ((swappedOrbitDisks (bNodeOrbitLoop k 1)).val - 2) =
      phase ((swappedOrbitDisks bNodeBasePoint).val - 2)
    rw [(bNodeOrbitLoop k).target]

/-- **Explicit winding-degree reversal on the B-node orbit circle
(`CableOrbitInversion` ↔ `PantsDegree` ↔ `FixedHoleSlots`):**
Traversing the B-node orbit circle `bNodeOrbitLoop k` of degree `k` pushes forward under
`swappedOrbitDisks` to `bNodeOrbitImagePhaseLoop k` of exact degree `-k`. -/
theorem degree_swappedOrbitDisks_zpow (k : ℤ) :
    Circle.degree (bNodeOrbitImagePhaseLoop k) = -k := by
  have hdeg := degree_swappedOrbitDisks (bNodeOrbitLoop k) (fixedHoleExponentLoop k)
    (bNodeOrbitImagePhaseLoop k) (fun _ ↦ rfl) (fun _ ↦ rfl)
  rw [hdeg, degree_fixedHoleExponentLoop]

/-- Bundled Section 2 package uniting `CableSmoothRadius` and `CableOrbitInversion`. -/
structure CableOrbitInversionPackage where
  /-- The smooth positive ramp approximating `max 0 r`. -/
  ramp : ℝ → ℝ
  /-- The ramp is `C^∞`, monotone, and uniformly within `1/100` of `max 0 r`. -/
  ramp_props : ContDiff ℝ ∞ ramp ∧ Monotone ramp ∧ ∀ r, |ramp r - max 0 r| ≤ 1 / 100
  /-- The smooth cable-orbit end-exchange partial homeomorphism on `ℂ`. -/
  orbitChart : OpenPartialHomeomorph ℂ ℂ
  /-- Both directions of the orbit exchange are `C^∞`. -/
  orbitChart_smooth :
    ContDiffOn ℝ ∞ orbitChart orbitChart.source ∧
    ContDiffOn ℝ ∞ orbitChart.symm orbitChart.target
  /-- The orbit exchange fixes the cone point `0` in both directions. -/
  cone_match : orbitChart 0 = 0 ∧ orbitChart.symm 0 = 0
  /-- Polar coordinates invert angle and apply `radiusInversion`. -/
  polar_law : ∀ z : ↥(ball (0 : ℂ) (9 / 4) \ {1}),
    TauCeti.Complex.UnitDisc.puncturedPolar (cOrbitCoordinates (swappedOrbitDisks z)) =
      (((TauCeti.Complex.UnitDisc.puncturedPolar (bOrbitCoordinates z)).1)⁻¹,
        radiusInversion (TauCeti.Complex.UnitDisc.puncturedPolar (bOrbitCoordinates z)).2)
  /-- Nonvanishing smooth extended orbit factor at the cone. -/
  factor_smooth : ContDiffOn ℝ ∞ swapOrbitFactor (ball (0 : ℂ) (9 / 4) \ {1}) ∧
    ∀ z ∈ ball (0 : ℂ) (9 / 4) \ {1}, swapOrbitFactor z ≠ 0
  /-- The `1/4`-puncture ball lands in the outer cuff `5/4 < ‖w - 1‖ < 3/2`. -/
  cuff_bound : ∀ z : ↥(ball (0 : ℂ) (9 / 4) \ {1}), ‖z.val - 1‖ < 1 / 4 →
    5 / 4 < ‖(swappedOrbitDisks z).val - 1‖ ∧ ‖(swappedOrbitDisks z).val - 1‖ < 3 / 2
  /-- Approaching the B puncture sends the C radius to `3 / 2`. -/
  tendsto_outer : ∀ (z : ℕ → ↥(ball (0 : ℂ) (9 / 4) \ {1})),
    Tendsto (fun j ↦ (z j).val) atTop (𝓝 1) →
    Tendsto (fun j ↦ ‖(swappedOrbitDisks (z j)).val - 1‖) atTop (𝓝 (3 / 2 : ℝ))

/-- Canonical Section 2 package uniting `CableSmoothRadius` and `CableOrbitInversion`. -/
def canonicalCableOrbitInversionPackage : CableOrbitInversionPackage where
  ramp := smoothPositive
  ramp_props := ⟨contDiff_smoothPositive, monotone_smoothPositive, abs_smoothPositive_sub_max_le⟩
  orbitChart := swapOrbitsHomeomorph
  orbitChart_smooth := swapOrbitsHomeomorph_smooth
  cone_match := ⟨swapOrbits_zero, swapOrbitsInv_zero⟩
  polar_law := swappedOrbitDisks_polar
  factor_smooth := ⟨contDiffOn_swapOrbitFactor, fun _ hz ↦ swapOrbitFactor_ne_zero hz⟩
  cuff_bound := swappedOrbitDisks_fixedCuff_annulus
  tendsto_outer := fun z hz ↦ swappedOrbitDisks_tendsto_outer z hz

end CableOrbitInversionSection

/-! ## Section 3: Hole Slot Coordinates, Stationary Leg Sections & Fixed-Hole Transport -/

section HoleSlotsSectionsTransport

open ExoticS4.KnotBar
open ExoticS4.KnotBar.PantsShear
open ExoticS4.KnotBar.StationarySections

/-! ### Outer-Slot & Outer-Base Coordinate Inversions (`OuterSlots`, `FixedHoleSlots`) -/

/-- `outerSlotMap (-d)` is a two-sided inverse to `outerSlotMap d` on `ℂ × ℂ`. -/
@[simp] theorem outerSlotMap_inv_left (d : ℂ) (p : ℂ × ℂ) :
    outerSlotMap (-d) (outerSlotMap d p) = p := by
  simp [outerSlotMap]

@[simp] theorem outerSlotMap_inv_right (d : ℂ) (p : ℂ × ℂ) :
    outerSlotMap d (outerSlotMap (-d) p) = p := by
  simp [outerSlotMap]

/-- Evaluation and source of `outerSlotCoordinates`. -/
@[simp] theorem outerSlotCoordinates_apply (d : ℂ) (p : ℂ × ℂ) :
    outerSlotCoordinates d p = outerSlotMap d p := rfl

@[simp] theorem outerSlotCoordinates_source (d : ℂ) :
    (outerSlotCoordinates d).source = {p : ℂ × ℂ | p.1 ≠ 0} := rfl

/-- Both directions of `outerSlotCoordinates d` are `C^∞`. -/
theorem outerSlotCoordinates_smooth (d : ℂ) :
    ContDiffOn ℝ ∞ (outerSlotCoordinates d) (outerSlotCoordinates d).source ∧
    ContDiffOn ℝ ∞ (outerSlotCoordinates d).symm (outerSlotCoordinates d).target :=
  ⟨contDiffOn_outerSlotMap d, contDiffOn_outerSlotMap (-d)⟩

/-- `outerBaseCoordinates` is an involution on `ℂ × ℂ`. -/
@[simp] theorem outerBaseCoordinates_apply (p : ℂ × ℂ) :
    outerBaseCoordinates p = (p.1, p.2⁻¹) := rfl

@[simp] theorem outerBaseCoordinates_symm_eq :
    outerBaseCoordinates.symm = outerBaseCoordinates := rfl

theorem outerBaseCoordinates_inv (p : ℂ × ℂ) :
    outerBaseCoordinates (outerBaseCoordinates p) = p := by
  simp [outerBaseCoordinates]

/-- Both directions of `outerBaseCoordinates` are `C^∞`. -/
theorem outerBaseCoordinates_smooth :
    ContDiffOn ℝ ∞ outerBaseCoordinates outerBaseCoordinates.source ∧
    ContDiffOn ℝ ∞ outerBaseCoordinates.symm outerBaseCoordinates.target :=
  ⟨contDiffOn_outerBaseCoordinates, contDiffOn_outerBaseCoordinates⟩

/-- **Overlap coherence at slot `2|4` (`OuterSlots`):**
On the outer-slot punctured-disk product over B, the seam-2 and seam-4 inverse charts agree
identically in `OSpace`, both matching `slotTwoFourChart.symm`. -/
theorem slotTwoFour_seamTwo_eq_seamFour (p : ℂ × ℂ)
    (hp : p ∈ {u : ℂ | 0 < ‖u‖ ∧ ‖u‖ < 1 / 8} ×ˢ (baseEndAnnulus 0 : Set ℂ)) :
    seamTwoChart.symm ((outerSlotCoordinates 0).symm p) =
      seamFourChart.symm ((outerSlotCoordinates 0).symm p) :=
  (slotTwoFourChart_symm_eq_seamTwo p hp).symm.trans (slotTwoFourChart_symm_eq_seamFour p hp)

/-- **Overlap coherence at slot `2|5` (`OuterSlots`):**
On the outer-slot punctured-disk product over C, the seam-2 and seam-5 inverse charts agree
identically in `OSpace`, both matching `slotTwoFiveChart.symm`. -/
theorem slotTwoFive_seamTwo_eq_seamFive (p : ℂ × ℂ)
    (hp : p ∈ {u : ℂ | 0 < ‖u‖ ∧ ‖u‖ < 1 / 8} ×ˢ (baseEndAnnulus 0 : Set ℂ)) :
    seamTwoChart.symm ((outerSlotCoordinates 1).symm p) =
      seamFiveChart.symm ((outerSlotCoordinates 1).symm p) :=
  (slotTwoFiveChart_symm_eq_seamTwo p hp).symm.trans (slotTwoFiveChart_symm_eq_seamFive p hp)

/-- At slot `2|4`, applying `slotTwoFourChart` to `seamTwoChart.symm (p.1⁻¹, p.2)` recovers `p`. -/
theorem slotTwoFourChart_of_seamTwo (p : ℂ × ℂ)
    (hp : p ∈ {u : ℂ | 0 < ‖u‖ ∧ ‖u‖ < 1 / 8} ×ˢ (baseEndAnnulus 0 : Set ℂ)) :
    slotTwoFourChart (seamTwoChart.symm ((outerSlotCoordinates 0).symm p)) = p := by
  rw [← slotTwoFourChart_symm_eq_seamTwo p hp]
  exact slotTwoFourChart.right_inv (slotTwoFourChart_target.symm ▸ hp)

/-- At slot `2|5`, applying `slotTwoFiveChart` to `seamTwoChart.symm (p.1⁻¹, p.2 + 1)`
recovers `p`. -/
theorem slotTwoFiveChart_of_seamTwo (p : ℂ × ℂ)
    (hp : p ∈ {u : ℂ | 0 < ‖u‖ ∧ ‖u‖ < 1 / 8} ×ˢ (baseEndAnnulus 0 : Set ℂ)) :
    slotTwoFiveChart (seamTwoChart.symm ((outerSlotCoordinates 1).symm p)) = p := by
  rw [← slotTwoFiveChart_symm_eq_seamTwo p hp]
  exact slotTwoFiveChart.right_inv (slotTwoFiveChart_target.symm ▸ hp)

/-! ### Fixed-Hole Torus Slope Action & Midpoint Algebra (`FixedHoleSlots`) -/

/-- The `(0, 0)` torus slope acts trivially on `fixedHoleSlotBlock`. -/
@[simp] theorem fixedHoleSlope_zero (u : Circle) (p : fixedHoleSlotBlock) :
    fixedHoleSlope 0 0 u p = p :=
  Subtype.ext (by simp [fixedHoleSlope])

/-- The identity `1 ∈ Circle` acts trivially for every slope `(a, b)`. -/
@[simp] theorem fixedHoleSlope_one (a b : ℤ) (p : fixedHoleSlotBlock) :
    fixedHoleSlope a b 1 p = p :=
  Subtype.ext (by simp [fixedHoleSlope])

/-- `fixedHoleSlope a b` is a `Circle`-action on `fixedHoleSlotBlock`. -/
theorem fixedHoleSlope_mul (a b : ℤ) (u v : Circle) (p : fixedHoleSlotBlock) :
    fixedHoleSlope a b (u * v) p = fixedHoleSlope a b u (fixedHoleSlope a b v p) :=
  Subtype.ext (by
    simp only [fixedHoleSlope, Circle.coe_mul, mul_zpow]
    ext <;> ring)

/-- Composing two torus slopes at the same `u : Circle` adds their slope pairs. -/
theorem fixedHoleSlope_add (a b c d : ℤ) (u : Circle) (p : fixedHoleSlotBlock) :
    fixedHoleSlope a b u (fixedHoleSlope c d u p) = fixedHoleSlope (a + c) (b + d) u p :=
  Subtype.ext (by
    simp only [fixedHoleSlope, zpow_add₀ u.coe_ne_zero]
    ext <;> ring)

/-- Negating both slope exponents inverts the action at `u : Circle`. -/
theorem fixedHoleSlope_neg (a b : ℤ) (u : Circle) (p : fixedHoleSlotBlock) :
    fixedHoleSlope (-a) (-b) u (fixedHoleSlope a b u p) = p := by
  rw [fixedHoleSlope_add, neg_add_cancel, neg_add_cancel, fixedHoleSlope_zero]

/-- Inversing `u ∈ Circle` matches negating the slope exponents. -/
theorem fixedHoleSlope_inv (a b : ℤ) (u : Circle) (p : fixedHoleSlotBlock) :
    fixedHoleSlope a b u⁻¹ p = fixedHoleSlope (-a) (-b) u p :=
  Subtype.ext (by simp [fixedHoleSlope, Circle.coe_inv, zpow_neg])

/-- Every torus slope preserves both fiber and base radii in `fixedHoleSlotBlock`. -/
theorem fixedHoleSlope_norms (a b : ℤ) (u : Circle) (p : fixedHoleSlotBlock) :
    ‖(fixedHoleSlope a b u p).val.1‖ = ‖p.val.1‖ ∧
    ‖(fixedHoleSlope a b u p).val.2‖ = ‖p.val.2‖ := by
  simp [fixedHoleSlope, norm_zpow]

/-- Generalized midpoint law: multiplying any slope `(a, b)` by `2` decomposes into
`(a, 0) + (a, 2b)`, generalizing `fixedHole_midpoint` (X l.530–535). -/
theorem fixedHole_midpoint_general (a b : ℤ) (u : Circle) (p : fixedHoleSlotBlock) :
    fixedHoleSlope a b u (fixedHoleSlope a b u p) =
      fixedHoleSlope a 0 u (fixedHoleSlope a (2 * b) u p) := by
  rw [fixedHoleSlope_add, fixedHoleSlope_add, zero_add, two_mul]

/-- The pushed-in fixed-hole loop at `1|3` stays in `slotOneThreeChart.source`. -/
theorem slotOneThreeLoop_mem_source (a b : ℤ) (p : fixedHoleSlotBlock) (t : I) :
    slotOneThreeLoop a b p t ∈ slotOneThreeChart.source :=
  slotOneThreeChart.map_target (fixedHoleSlotBlock_target_one (fixedHoleSlopeLoop a b p t).property)

/-- The pushed-in fixed-hole loop at `2|3` stays in `slotTwoThreeChart.source`. -/
theorem slotTwoThreeLoop_mem_source (a b : ℤ) (p : fixedHoleSlotBlock) (t : I) :
    slotTwoThreeLoop a b p t ∈ slotTwoThreeChart.source :=
  slotTwoThreeChart.map_target (fixedHoleSlotBlock_target_two (fixedHoleSlopeLoop a b p t).property)

/-- Both coordinates of `slotOneThreeLoop a b p` have exact norms `‖p.val.1‖` and `‖p.val.2‖`. -/
theorem slotOneThreeLoop_norms (a b : ℤ) (p : fixedHoleSlotBlock) (t : I) :
    ‖(slotOneThreeChart (slotOneThreeLoop a b p t)).1‖ = ‖p.val.1‖ ∧
    ‖(slotOneThreeChart (slotOneThreeLoop a b p t)).2‖ = ‖p.val.2‖ := by
  rw [slotOneThreeLoop_coordinates]
  simp

/-- Both coordinates of `slotTwoThreeLoop a b p` have exact norms `‖p.val.1‖` and `‖p.val.2‖`. -/
theorem slotTwoThreeLoop_norms (a b : ℤ) (p : fixedHoleSlotBlock) (t : I) :
    ‖(slotTwoThreeChart (slotTwoThreeLoop a b p t)).1‖ = ‖p.val.1‖ ∧
    ‖(slotTwoThreeChart (slotTwoThreeLoop a b p t)).2‖ = ‖p.val.2‖ := by
  rw [slotTwoThreeLoop_coordinates]
  simp

/-- The degree pair of the two coordinate factors `(fixedHoleExponentLoop a, b)` is `(a, b)`. -/
theorem degree_fixedHoleExponentLoop_pair (a b : ℤ) :
    Circle.degree (fixedHoleExponentLoop a) = a ∧
    Circle.degree (fixedHoleExponentLoop b) = b :=
  ⟨degree_fixedHoleExponentLoop a, degree_fixedHoleExponentLoop b⟩

/-! ### Stationary Leg Sections & Pants-Shear Winding Bridge
(`StationarySections` ↔ `PantsDegree` ↔ `PantsShear`) -/

/-- Every stationary leg section loop stays in the source of its receiving seam chart. -/
theorem sectionLoop_mem_source (i : Fin 2) (r : Fin 3) (t : I) :
    sectionLoop i r t ∈ (StationarySections.seamChart i).source :=
  (StationarySections.seamChart i).map_target (coordinateTrack_mem i r t)

/-- The measured normal radius along `sectionLoop i r` is constant and equal to `fiberRadius i`. -/
theorem section_fiber_norm (i : Fin 2) (r : Fin 3) (t : I) :
    ‖fiberCoord i (StationarySections.seamChart i (sectionLoop i r t)).1‖ = fiberRadius i := by
  rw [section_fiber, norm_fiberTrack]

/-- The measured fiber degrees on the three Table-1 legs `(A, B, C)` are `(1, 0, 0)`. -/
theorem section_fiber_degree_tuple (i : Fin 2) :
    Circle.degree (phaseLoop (fiberTrack i 0) (fiberTrack_ne_zero i 0)) = 1 ∧
    Circle.degree (phaseLoop (fiberTrack i 1) (fiberTrack_ne_zero i 1)) = 0 ∧
    Circle.degree (phaseLoop (fiberTrack i 2) (fiberTrack_ne_zero i 2)) = 0 :=
  ⟨section_fiber_degree i 0, section_fiber_degree i 1, section_fiber_degree i 2⟩

/-- **Cross-Leaf Bridge (`StationarySections` ↔ `PantsDegree`):**
Evaluating the smooth pants-shear multiplier `multiplierLoop a b` on the Table-1 ordered
base tracks `baseTrack r` (`r = 0, 1, 2` for `A, B, C`) yields exact degrees `(-a - b, a, b)`. -/
theorem degree_multiplierLoop_baseTrack (a b : ℤ) (r : Fin 3) :
    Circle.degree (multiplierLoop a b (baseTrack r)
      (fun t ↦ (baseTrack_mem r t).1)
      (fun t ↦ sub_ne_zero.mpr (baseTrack_mem r t).2)) =
      (![-a - b, a, b] : Fin 3 → ℤ) r := by
  rw [degree_multiplierLoop, (section_base_degree r).1, (section_base_degree r).2]
  fin_cases r <;> simp
  ring

/-- The sum of the shear multiplier degrees over the three Table-1 base tracks vanishes. -/
theorem degree_multiplierLoop_baseTrack_sum (a b : ℤ) :
    ∑ r : Fin 3, Circle.degree (multiplierLoop a b (baseTrack r)
      (fun t ↦ (baseTrack_mem r t).1)
      (fun t ↦ sub_ne_zero.mpr (baseTrack_mem r t).2)) = 0 := by
  simp [degree_multiplierLoop_baseTrack, Fin.sum_univ_three]
  ring

/-- **Cross-Leaf Bridge (`StationarySections` ↔ `PantsShear` ↔ `PantsDegree`):**
Shearing the measured fiber degrees `(1, 0, 0)` of stationary seam `i` (`1` or `2`) by
`PantsShear.shear a b` preserves the total Table-1 Euler number
`seamEulerNumber (if i = 0 then 1 else 2)`. -/
theorem stationary_section_shear_euler_preserved (i : Fin 2) (a b : ℤ) :
    ∑ r : Fin 3,
      (Circle.degree (phaseLoop (fiberTrack i r) (fiberTrack_ne_zero i r)) +
        Circle.degree (multiplierLoop a b (baseTrack r)
          (fun t ↦ (baseTrack_mem r t).1)
          (fun t ↦ sub_ne_zero.mpr (baseTrack_mem r t).2))) =
      seamEulerNumber (if i = 0 then 1 else 2) := by
  rw [Finset.sum_add_distrib, section_euler i, degree_multiplierLoop_baseTrack_sum, add_zero]

/-- Complete Table-1 boundary matching for all 6 marked leg sections of seams 1 and 2,
identifying every A/B/C section pointwise with its corresponding `OSpace` slot chart. -/
theorem stationary_all_six_slot_identifications (t : I) :
    sectionLoop 0 0 t = slotOneThreeLoop 1 1 fixedHoleYMark t ∧
    sectionLoop 1 0 t = slotTwoThreeLoop 1 1 fixedHoleZMark t ∧
    sectionLoop 0 1 t = slotOneFourChart.symm (1 / 8, circleLoop 0 (1 / 8) t) ∧
    sectionLoop 0 2 t = slotOneSevenChart.symm (1 / 8, circleLoop 0 (1 / 8) t) ∧
    sectionLoop 1 1 t = slotTwoFourChart.symm (1 / 10, circleLoop 0 (1 / 8) t) ∧
    sectionLoop 1 2 t = slotTwoFiveChart.symm (1 / 10, circleLoop 0 (1 / 8) t) :=
  ⟨section_one_midpoint t, section_two_midpoint t, section_one_B t, section_one_C t,
    section_two_B t, section_two_C t⟩

/-! ### Fixed-Hole Fundamental Group Transport (`FixedHoleTransport`) -/

/-- The inverse of the algebraic fixed-hole transport identity in any group `G`. -/
theorem fixedHole_transport_inv {G : Type*} [Group G] (p q y b c d : G)
    (hbq : b⁻¹ * q * b = p) (hby : Commute b y) (hcp : Commute c p)
    (hd : d = c * (q * y)) (hdy : Commute d y) :
    (b * d) ^ 2 * y⁻¹ = (b * c) ^ 2 * (p * q * y) := by
  have h := fixedHole_transport p q y b c d hbq hby hcp hd hdy
  calc
    (b * d) ^ 2 * y⁻¹ = (y * ((b * d)⁻¹) ^ 2)⁻¹ := by simp only [pow_two]; group
    _ = ((p * q * y)⁻¹ * ((b * c)⁻¹) ^ 2)⁻¹ := by rw [h]
    _ = (b * c) ^ 2 * (p * q * y) := by simp only [pow_two]; group

/-- Conjugating the algebraic fixed-hole transport identity by any group element `g`. -/
theorem fixedHole_transport_conj {G : Type*} [Group G] (g p q y b c d : G)
    (hbq : b⁻¹ * q * b = p) (hby : Commute b y) (hcp : Commute c p)
    (hd : d = c * (q * y)) (hdy : Commute d y) :
    g * (y * ((b * d)⁻¹) ^ 2) * g⁻¹ =
      g * ((p * q * y)⁻¹ * ((b * c)⁻¹) ^ 2) * g⁻¹ := by
  rw [fixedHole_transport p q y b c d hbq hby hcp hd hdy]

/-- **Abelianized homology shadow of fixed-hole transport:**
In any commutative additive group `A`, the relations `q = p` and `d = c + q + y` force
`y - 2(b + d) = -(p + q + y) - 2(b + c)`. -/
theorem fixedHole_transport_abelian {A : Type*} [AddCommGroup A] (p q y b c d : A)
    (hpq : q = p) (hd : d = c + (q + y)) :
    y - 2 • (b + d) = -(p + q + y) - 2 • (b + c) := by
  subst hpq
  subst hd
  simp only [two_nsmul]
  abel

/-- `fixedHoleTwiceAround` respects path homotopy in all three input loops. -/
theorem fixedHoleTwiceAround_homotopic_congr {X : Type*} [TopologicalSpace X] {x : X}
    {m₁ m₂ b₁ b₂ c₁ c₂ : Path x x}
    (hm : m₁.Homotopic m₂) (hb : b₁.Homotopic b₂) (hc : c₁.Homotopic c₂) :
    (fixedHoleTwiceAround m₁ b₁ c₁).Homotopic (fixedHoleTwiceAround m₂ b₂ c₂) := by
  have ha : (b₁.trans c₁).symm.Homotopic (b₂.trans c₂).symm := (hb.hcomp hc).symm₂
  exact hm.hcomp (ha.hcomp ha)

/-- Both based fixed-hole twice-around tracks in `BundleSpace` agree with the common outer
meridian class `bundleEnclosingCircle.symm * ((loopB * loopC)⁻¹)^2`. -/
theorem fixedHoleTracks_common_class :
    pathClass (basedLoop fixedHoleYTail fixedHoleYTrack) =
      pathClass bundleEnclosingCircle.symm * ((pathClass loopB * pathClass loopC)⁻¹) ^ 2 ∧
    pathClass (basedLoop fixedHoleZTail fixedHoleZTrack) =
      pathClass bundleEnclosingCircle.symm * ((pathClass loopB * pathClass loopC)⁻¹) ^ 2 :=
  ⟨fixedHoleTracks_agree.trans fixedHoleZTrack_class, fixedHoleZTrack_class⟩

/-- Both fixed-hole tracks push into `OSpace` as homotopic loops. -/
theorem fixedHoleTracks_agree_inO :
    ((basedLoop fixedHoleYTail fixedHoleYTrack).map bundleInclusion.continuous).Homotopic
      ((basedLoop fixedHoleZTail fixedHoleZTrack).map bundleInclusion.continuous) :=
  fixedHoleTracks_homotopic_inO

/-! ### Exchanged-Hole Double-Cover Coordinates & Node Slots
(`ExchangedHoleCoordinates`, `NodeSlots`) -/

/-- **Deck-involution symmetry of exchanged-hole coordinates:**
Negating the fiber coordinate `f ↦ -f` fixes the normal coordinate `a = f² - 1` and flips
the sign of the lifted double-cover sheet coordinate `s`. -/
theorem exchangedCoordinates_neg_fiber (root : ℂ → ℂ) (f w : ℂ) :
    exchangedCoordinates root (-f, w) =
      ((exchangedCoordinates root (f, w)).1, -(exchangedCoordinates root (f, w)).2) := by
  simp [exchangedCoordinates, neg_mul, neg_div]

/-- **Sheet-flip symmetry of inverse exchanged-hole coordinates:**
Negating the lifted sheet coordinate `s ↦ -s` negates the recovered fiber `f` while fixing
the projected base coordinate `w = s²`. -/
theorem exchangedCoordinatesInv_neg_sheet (root : ℂ → ℂ) (a s : ℂ) :
    exchangedCoordinatesInv root (a, -s) =
      (-(exchangedCoordinatesInv root (a, s)).1, (exchangedCoordinatesInv root (a, s)).2) := by
  simp [exchangedCoordinatesInv, neg_div, neg_mul]

/-- The squared norm of the sheet coordinate equals the norm of the base coordinate. -/
theorem norm_exchangedCoordinates_snd_sq (root : ℂ → ℂ) (p : ℂ × ℂ)
    (ha : p.1 ^ 2 - 1 ∈ exchangedDisk) (hr : root p.2 ^ 2 = p.2) :
    ‖(exchangedCoordinates root p).2‖ ^ 2 = ‖p.2‖ := by
  rw [← norm_pow, exchangedCoordinates_base_sq root p ha hr]

/-- The squared norm of the recovered fiber equals `‖1 + a‖`. -/
theorem norm_exchangedCoordinatesInv_fst_sq (root : ℂ → ℂ) (q : ℂ × ℂ)
    (hs : q.2 ^ 2 ≠ 0) (hr : root (q.2 ^ 2) ^ 2 = q.2 ^ 2) :
    ‖(exchangedCoordinatesInv root q).1‖ ^ 2 = ‖1 + q.1‖ := by
  rw [← norm_pow, exchangedCoordinatesInv_fiber_sq root q hs hr]

/-- Left and right inverse laws for `exchangedChart` written directly in coordinates. -/
theorem exchangedChart_inv_laws (V : TopologicalSpace.Opens ℂ) (root : ℂ → ℂ)
    (hne : ∀ w ∈ V, w ≠ (0 : ℂ)) (hsq : ∀ w ∈ V, root w ^ 2 = w)
    (hroot : ContDiffOn ℝ ∞ root V) :
    (∀ p : ℂ × ℂ, p.1 ^ 2 - 1 ∈ exchangedDisk → p.2 ∈ V →
      exchangedCoordinatesInv root (exchangedCoordinates root p) = p) ∧
    (∀ q : ℂ × ℂ, q.1 ∈ exchangedDisk → q.2 ^ 2 ∈ V →
      exchangedCoordinates root (exchangedCoordinatesInv root q) = q) := by
  refine ⟨fun p h1 h2 ↦ ?_, fun q h1 h2 ↦ ?_⟩
  · have hp : p ∈ (exchangedChart V root hne hsq hroot).source := by
      rw [exchangedChart_source]; exact ⟨h1, h2⟩
    have hl := (exchangedChart V root hne hsq hroot).left_inv hp
    rwa [exchangedChart_apply, exchangedChart_symm_apply] at hl
  · have hq : q ∈ (exchangedChart V root hne hsq hroot).target := by
      rw [exchangedChart_target]; exact ⟨h1, h2⟩
    have hr := (exchangedChart V root hne hsq hroot).right_inv hq
    rwa [exchangedChart_apply, exchangedChart_symm_apply] at hr

/-- **Cross-Leaf Bridge (`NodeSlots` ↔ `PantsShear`):**
On the rotating inner annulus of the C-node (`5|7`), `slotFiveSevenChart.symm` agrees with
`seamSevenProductChart.symm` after rotating the fiber displacement `p.1 - 2` by the exact
normalized base phase `PantsShear.phase (p.2 - 1)`. -/
theorem slotFiveSevenChart_symm_inner_phase {p : ℂ × ℂ} (ha : p.1 ∈ nodeAnnulus 2)
    (hp : p ∈ seamSevenRegion) :
    slotFiveSevenChart.symm (2 + (p.1 - 2) * phase (p.2 - 1), p.2) =
      seamSevenProductChart.symm p :=
  slotFiveSevenChart_symm_inner ha hp

/-- **Unified inner/outer seam matching at the B node (`4|6`):**
`slotFourSixChart` is smooth with exact product target `nodeAnnulus 0 ×ˢ baseEndAnnulus 0`,
matches `seamFourChart.symm` on the stationary side, and matches `seamSixChart.symm` after
radial rescaling by `√‖q.2‖` on the rotating inner side. -/
theorem slotFourSix_inner_outer_bridge :
    (ContMDiffOn 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ slotFourSixChart slotFourSixChart.source ∧
      ContMDiffOn 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ slotFourSixChart.symm slotFourSixChart.target) ∧
    slotFourSixChart.target = (nodeAnnulus 0 : Set ℂ) ×ˢ (baseEndAnnulus 0 : Set ℂ) ∧
    (∀ {q : ℂ × ℂ}, q.1 ∈ nodeAnnulus 0 → q ∈ seamFourRegion →
      slotFourSixChart.symm q = seamFourChart.symm q) ∧
    (∀ {q : ℂ × ℂ}, q.1 ∈ nodeAnnulus 0 → ‖q.1‖ < 3 / 2 → q.2 ∈ baseEndAnnulus 0 →
      slotFourSixChart.symm q = seamSixChart.symm ((Real.sqrt ‖q.2‖ : ℂ) * q.1, q.2)) :=
  ⟨slotFourSixChart_smooth, slotFourSixChart_target,
    fun ha hq ↦ slotFourSixChart_symm_outer ha hq,
    fun ha hf hw ↦ slotFourSixChart_symm_inner ha hf hw⟩

/-- **Unified inner/outer seam matching at the C node (`5|7`):**
`slotFiveSevenChart` is smooth with exact product target `nodeAnnulus 2 ×ˢ baseEndAnnulus 1`,
matches `seamFiveChart.symm` on the stationary side, and matches `seamSevenProductChart.symm`
after phase rotation by `PantsShear.phase (p.2 - 1)` on the rotating inner side. -/
theorem slotFiveSeven_inner_outer_bridge :
    (ContMDiffOn 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ slotFiveSevenChart slotFiveSevenChart.source ∧
      ContMDiffOn 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ slotFiveSevenChart.symm
        slotFiveSevenChart.target) ∧
    slotFiveSevenChart.target = (nodeAnnulus 2 : Set ℂ) ×ˢ (baseEndAnnulus 1 : Set ℂ) ∧
    (∀ {q : ℂ × ℂ}, q.1 ∈ nodeAnnulus 2 → q ∈ seamFiveRegion →
      slotFiveSevenChart.symm q = seamFiveChart.symm q) ∧
    (∀ {p : ℂ × ℂ}, p.1 ∈ nodeAnnulus 2 → p ∈ seamSevenRegion →
      slotFiveSevenChart.symm (2 + (p.1 - 2) * phase (p.2 - 1), p.2) =
        seamSevenProductChart.symm p) :=
  ⟨slotFiveSevenChart_smooth, slotFiveSevenChart_target,
    fun ha hq ↦ slotFiveSevenChart_symm_outer ha hq,
    fun ha hp ↦ slotFiveSevenChart_symm_inner_phase ha hp⟩

/-- Bundled Section 3 package uniting `OuterSlots`, `FixedHoleSlots`, `StationarySections`,
`FixedHoleTransport`, `ExchangedHoleCoordinates`, and `NodeSlots`. -/
structure HoleSlotsSectionsTransportPackage where
  /-- Outer slot `2|4` and `2|5` charts in `OSpace`. -/
  outerCharts : OpenPartialHomeomorph OSpace (ℂ × ℂ) × OpenPartialHomeomorph OSpace (ℂ × ℂ)
  /-- Fixed-hole A-end slot `1|3` and `2|3` charts in `OSpace`. -/
  fixedHoleCharts : OpenPartialHomeomorph OSpace (ℂ × ℂ) × OpenPartialHomeomorph OSpace (ℂ × ℂ)
  /-- B-node `4|6` and C-node `5|7` charts in `OSpace`. -/
  nodeCharts : OpenPartialHomeomorph OSpace (ℂ × ℂ) × OpenPartialHomeomorph OSpace (ℂ × ℂ)
  /-- Both outer-slot charts are smooth in both directions. -/
  outer_smooth :
    (ContMDiffOn 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ outerCharts.1 outerCharts.1.source ∧
      ContMDiffOn 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ outerCharts.1.symm outerCharts.1.target) ∧
    (ContMDiffOn 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ outerCharts.2 outerCharts.2.source ∧
      ContMDiffOn 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ outerCharts.2.symm outerCharts.2.target)
  /-- Both fixed-hole A-end charts are smooth in both directions. -/
  fixedHole_smooth :
    (ContMDiffOn 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ fixedHoleCharts.1 fixedHoleCharts.1.source ∧
      ContMDiffOn 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ fixedHoleCharts.1.symm fixedHoleCharts.1.target) ∧
    (ContMDiffOn 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ fixedHoleCharts.2 fixedHoleCharts.2.source ∧
      ContMDiffOn 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ fixedHoleCharts.2.symm fixedHoleCharts.2.target)
  /-- Both node charts are smooth in both directions. -/
  node_smooth :
    (ContMDiffOn 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ nodeCharts.1 nodeCharts.1.source ∧
      ContMDiffOn 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ nodeCharts.1.symm nodeCharts.1.target) ∧
    (ContMDiffOn 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ nodeCharts.2 nodeCharts.2.source ∧
      ContMDiffOn 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ nodeCharts.2.symm nodeCharts.2.target)
  /-- Measured stationary fiber degrees are `(1, 0, 0)` with Euler sum `1`. -/
  stationary_euler : ∀ i : Fin 2,
    ∑ r : Fin 3, Circle.degree (phaseLoop (fiberTrack i r) (fiberTrack_ne_zero i r)) =
      seamEulerNumber (if i = 0 then 1 else 2)
  /-- Measured stationary base windings sum to `0` about both B and C. -/
  stationary_base_zero :
    (∑ r : Fin 3, Circle.degree (phaseLoop (baseTrack r) (fun t ↦ (baseTrack_mem r t).1))) = 0 ∧
    (∑ r : Fin 3, Circle.degree (phaseLoop (subOneLoop (baseTrack r))
      (fun t ↦ sub_ne_zero.mpr (baseTrack_mem r t).2))) = 0
  /-- Based fixed-hole twice-around tracks agree in `π₁(BundleSpace)` and in `OSpace`. -/
  fixedHole_transport_agree :
    pathClass (basedLoop fixedHoleYTail fixedHoleYTrack) =
      pathClass (basedLoop fixedHoleZTail fixedHoleZTrack) ∧
    ((basedLoop fixedHoleYTail fixedHoleYTrack).map bundleInclusion.continuous).Homotopic
      ((basedLoop fixedHoleZTail fixedHoleZTrack).map bundleInclusion.continuous)
  /-- Deck-involution symmetry of exchanged-hole double-cover coordinates. -/
  exchanged_deck_symmetry : ∀ (root : ℂ → ℂ) (f w : ℂ),
    exchangedCoordinates root (-f, w) =
      ((exchangedCoordinates root (f, w)).1, -(exchangedCoordinates root (f, w)).2)
  /-- Node-slot inner/outer matching on both B (`4|6`) and C (`5|7`) nodes. -/
  node_seam_matching :
    (∀ {q : ℂ × ℂ}, q.1 ∈ nodeAnnulus 0 → q ∈ seamFourRegion →
      nodeCharts.1.symm q = seamFourChart.symm q) ∧
    (∀ {p : ℂ × ℂ}, p.1 ∈ nodeAnnulus 2 → p ∈ seamSevenRegion →
      nodeCharts.2.symm (2 + (p.1 - 2) * phase (p.2 - 1), p.2) =
        seamSevenProductChart.symm p)

/-- Canonical Section 3 package uniting all 6 hole-slot, section, and transport leaves. -/
def canonicalHoleSlotsSectionsTransportPackage : HoleSlotsSectionsTransportPackage where
  outerCharts := (slotTwoFourChart, slotTwoFiveChart)
  fixedHoleCharts := (slotOneThreeChart, slotTwoThreeChart)
  nodeCharts := (slotFourSixChart, slotFiveSevenChart)
  outer_smooth := ⟨slotTwoFourChart_smooth, slotTwoFiveChart_smooth⟩
  fixedHole_smooth := ⟨slotOneThreeChart_smooth, slotTwoThreeChart_smooth⟩
  node_smooth := ⟨slotFourSixChart_smooth, slotFiveSevenChart_smooth⟩
  stationary_euler := section_euler
  stationary_base_zero := section_base_sum
  fixedHole_transport_agree := ⟨fixedHoleTracks_agree, fixedHoleTracks_homotopic_inO⟩
  exchanged_deck_symmetry := exchangedCoordinates_neg_fiber
  node_seam_matching :=
    ⟨fun ha hq ↦ slotFourSixChart_symm_outer ha hq,
      fun ha hp ↦ slotFiveSevenChart_symm_inner_phase ha hp⟩

end HoleSlotsSectionsTransport

/-! ## Section 4: Cuff Dot-Movie Disk Actions, Strand Substitution & Annular Front Isotopy -/

section CuffMovieAnnularFront

/-! ### Cuff Dot-Movie Disk Actions & Radial Closure Bends (`PantsCuffDiskAction`) -/

section CuffDiskAction

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory Gl2 Tangle MatchingModel FoamCat.Reduced
open Annular.MeridionalCut Annular.LiftedBandCorner
open ExoticS4.PantsCuffMovie.StrandDisk

variable {k R : Type} [Field k] [CommRing R] [Algebra k R] [Invertible (2 : R)]
  {P : Pigments R} (hT : Transcendental k P.teeVal) (r a : Matching 1)

local notation "arcM" => Matching.toArc P k r a
local notation "KM" => matchingCx P arcM
local notation "AM" => homComplex KM KM

include hT in
/-- Any single degree-two dot movie squares to zero on reduced foam chains. -/
theorem two_movies_self {f : (AM).V} (hf : f ∈ (AM).deg 0 2) :
    homCompL KM KM KM f f = 0 :=
  two_movies hT r a hf hf

include hT in
/-- Two degree-two dot movies have zero composite in both orders. -/
theorem two_movies_both_orders {f g : (AM).V} (hf : f ∈ (AM).deg 0 2) (hg : g ∈ (AM).deg 0 2) :
    homCompL KM KM KM g f = 0 ∧ homCompL KM KM KM f g = 0 :=
  ⟨two_movies hT r a hf hg, two_movies hT r a hg hf⟩

include hT in
/-- Repeating the same signed disk action twice vanishes on every test complex and degree. -/
theorem postDot_twice_self (W : Cx (FoamCat P k (Matching.Evens 1)))
    {f : (AM).V} (hf : f ∈ (AM).deg 0 2) (q : ℤ) :
    postDot r a W hf q ≫ postDot r a W hf (q + 2) = 0 :=
  postDot_twice hT r a W hf hf q

include hT in
/-- Composing three degree-two signed disk actions vanishes trivially. -/
theorem postDot_triple_zero (W : Cx (FoamCat P k (Matching.Evens 1)))
    {f g h : (AM).V} (hf : f ∈ (AM).deg 0 2) (hg : g ∈ (AM).deg 0 2) (hh : h ∈ (AM).deg 0 2)
    (q : ℤ) :
    postDot r a W hf q ≫ postDot r a W hg (q + 2) ≫ postDot r a W hh (q + 2 + 2) = 0 := by
  rw [← Category.assoc, postDot_twice hT r a W hf hg q, Limits.zero_comp]

include hT in
/-- Repeating a placed dot movie along the identity family vanishes on every singular simplex. -/
theorem placed_id_twice (W : Cx (FoamCat P k (Matching.Evens 1)))
    (X : TopCat.{0}) {f g : (AM).V} (hf : f ∈ (AM).deg 0 2) (hg : g ∈ (AM).deg 0 2) (q : ℤ) :
    placed (𝟙 X) (postDot r a W hf q) ≫ placed (𝟙 X) (postDot r a W hg (q + 2)) = 0 :=
  placed_twice hT r a W (𝟙 X) (𝟙 X) hf hg q

include hT in
/-- Three placed dot movies along composable topological families vanish identically. -/
theorem placed_triple_zero (W : Cx (FoamCat P k (Matching.Evens 1)))
    {X Y Z T : TopCat.{0}} (u : X ⟶ Y) (v : Y ⟶ Z) (w : Z ⟶ T)
    {f g h : (AM).V} (hf : f ∈ (AM).deg 0 2) (hg : g ∈ (AM).deg 0 2) (hh : h ∈ (AM).deg 0 2)
    (q : ℤ) :
    placed u (postDot r a W hf q) ≫ placed v (postDot r a W hg (q + 2)) ≫
      placed w (postDot r a W hh (q + 2 + 2)) = 0 := by
  rw [← Category.assoc, placed_twice hT r a W u v hf hg q, Limits.zero_comp]

include hT in
/-- Applying a single signed filling movie twice to any test chain yields zero. -/
theorem signed_movies_twice_self (W : Cx (FoamCat P k (Matching.Evens 1)))
    (f : KM ⟶ (FoamCat.shiftCx 2).obj KM) (x : (homComplex W KM).V) :
    (fillingAction W 2 f).f ((fillingAction W 2 f).f x) = 0 :=
  signed_movies_twice hT r a W f f x

/-- Composing two radial-closure bends respects both right-closure and left-closure equivalences. -/
theorem signed_bends_comp {B : Type} {X : FoamCat P k B}
    {Y Z W : FoamCat P k (B ⊕ Unit)}
    (d₁ : Y ⟶ Z) (d₂ : Z ⟶ W)
    (incoming : ExoticS4.Annular.RadialClosure.place.obj X ⟶ Y)
    (outgoing : W ⟶ ExoticS4.Annular.RadialClosure.place.obj X) :
    ExoticS4.Annular.RadialClosure.homEquiv X W (incoming ≫ d₁ ≫ d₂) =
      ExoticS4.Annular.RadialClosure.homEquiv X Y incoming ≫
        ExoticS4.Annular.RadialClosure.close.map d₁ ≫
        ExoticS4.Annular.RadialClosure.close.map d₂ ∧
    (ExoticS4.Annular.RadialClosure.leftHomEquiv Y X).symm ((d₁ ≫ d₂) ≫ outgoing) =
      ExoticS4.Annular.RadialClosure.leftClose.map d₁ ≫
        ExoticS4.Annular.RadialClosure.leftClose.map d₂ ≫
        (ExoticS4.Annular.RadialClosure.leftHomEquiv W X).symm outgoing := by
  have h1 := (signed_bends (d := d₁ ≫ d₂) incoming outgoing).1
  have h2 := (signed_bends (d := d₁ ≫ d₂) incoming outgoing).2
  rw [Functor.map_comp] at h1 h2
  exact ⟨by simpa only [Category.assoc] using h1, by simpa only [Category.assoc] using h2⟩

end CuffDiskAction

/-! ### Simplicial Strand Substitution & Collision Null-Homotopy (`PantsCuffSubstitution`) -/

section CuffSubstitution

open CategoryTheory AlgebraicTopology ModuleCat
open ExoticS4.PantsCuffMovie.StrandSubstitution

variable (k : Type) [CommRing k] (j : ℕ)

/-- On a nodup configuration `s`, `productState k j s` is the basis vector `freeMk ⟨s, h⟩`. -/
theorem productState_of_nodup {Idx : Type} (s : Sym Idx j) (h : s.val.Nodup) :
    productState k j s = freeMk ⟨s, h⟩ :=
  dite_eq_left h

/-- `substitute k j id` is the identity morphism on `(free k).obj (Occupied j Idx)`. -/
theorem substitute_id (Idx : Type) :
    substitute k j (id : Idx → Idx) = 𝟙 ((free k).obj (Occupied j Idx)) :=
  (strandFactors k j).map_id Idx

/-- `substitute` is functorial under composition of aperture-index maps. -/
theorem substitute_comp {Idx J K : Type} (f : Idx → J) (g : J → K) :
    substitute k j (g ∘ f) = substitute k j f ≫ substitute k j g :=
  free_hom_ext fun s ↦
    (substitute_basis k j (g ∘ f) s).trans
      ((congrArg (productState k j) (Sym.map_map g f s.val).symm).trans
        ((substitute_product k j g (Sym.map f s.val)).symm.trans
          (congrArg (substitute k j g) (substitute_basis k j f s).symm)))

/-- If an index map `f : Idx → J` merges two occupied dots of `s`, then `substitute k j f`
annihilates the basis element `freeMk s`. -/
theorem substitute_basis_collision {Idx J : Type} (f : Idx → J) (s : Occupied j Idx)
    (hcol : ¬ (Sym.map f s.val).val.Nodup) :
    substitute k j f (freeMk s) = 0 :=
  (substitute_basis k j f s).trans (productState_collision k j (Sym.map f s.val) hcol)

/-- Evaluating `StrandSubstitution.evaluation` on a basis element `freeMk s` yields
`productState k j s`. -/
theorem evaluation_app_freeMk {Idx : Type} (s : Sym Idx j) :
    ((evaluation k j).app Idx) (freeMk s) = productState k j s :=
  freeDesc_apply _ _

/-- Naturality of `StrandSubstitution.evaluation` evaluated on any `s : Sym Idx j`. -/
theorem evaluation_naturality_freeMk {Idx J : Type} (f : Idx → J) (s : Sym Idx j) :
    ((evaluation k j).app J)
        (((free k).map ((positions j).map (↾f))) (freeMk s)) =
      substitute k j f (((evaluation k j).app Idx) (freeMk s)) := by
  have h := (evaluation k j).naturality (↾f)
  exact congrArg (fun φ ↦ φ (freeMk s)) h

/-- In every homological degree, colliding simplices are annihilated by `evaluateChains`. -/
theorem collision_evaluation_at_degree (S : SSet.{0}) (n : ℕ) :
    (collisionChains k j S).f n ≫ (evaluateChains k j S).f n = 0 :=
  congrArg (fun φ ↦ φ.f n) (collision_evaluation k j S)

/-- Any colliding physical simplex in an aperture chart `c : C(X, Idx)` evaluates to `0` under
`chartStates k j c`. -/
theorem chartStates_collision_zero {X Idx : Type} [TopologicalSpace X] [TopologicalSpace Idx]
    [DiscreteTopology Idx] (c : C(X, Idx)) (n : SimplexCategoryᵒᵖ)
    (s : (TopCat.toSSet.obj (TopCat.of (Sym X j))).obj n)
    (hcol : ¬ ((chartLabels j c).app n s).val.Nodup) :
    (chartStates k j c).app n (freeMk s) = 0 :=
  (chartStates_simplex k j c n s).trans (productState_collision k j _ hcol)

/-- **Two-step spatial chart refinement (`PantsCuffSubstitution`):**
Refining `X → Y → Z` across three aperture charts `c, d, e` with index maps `f : Idx → J` and
`g : J → K` agrees with the single composite substitution `substitute k j (g ∘ f)`. -/
theorem chart_refinement_comp {X Y Z Idx J K : Type}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    [TopologicalSpace Idx] [TopologicalSpace J] [TopologicalSpace K]
    [DiscreteTopology Idx] [DiscreteTopology K]
    (c : C(X, Idx)) (d : C(Y, J)) (e : C(Z, K))
    (u : C(X, Y)) (v : C(Y, Z)) (f : Idx → J) (g : J → K)
    (hcd : ∀ x, d (u x) = f (c x)) (hde : ∀ y, e (v y) = g (d y))
    (n : SimplexCategoryᵒᵖ) (s : (TopCat.toSSet.obj (TopCat.of (Sym X j))).obj n) :
    let move := TopCat.toSSet.map
      (TopCat.ofHom ⟨Sym.map (v.comp u), Sym.continuous_map (v.comp u).continuous⟩)
    (chartStates k j e).app n (freeMk (move.app n s)) =
      substitute k j (g ∘ f) ((chartStates k j c).app n (freeMk s)) :=
  chart_refinement k j c e (v.comp u) (g ∘ f) (fun x ↦ (hde (u x)).trans (congrArg g (hcd x))) n s

end CuffSubstitution

/-! ### Annular Face Charts, Transverse Rotation & Supported Front Isotopy
(`AnnularFaceCharts`, `AnnularFrontIsotopy` ↔ `Twist`) -/

section AnnularFaceFront

open ExoticS4.AnnularFaceCharts
open ExoticS4.KnotBar
open ExoticS4.Annular.MeridionalCut (Disk SolidTorus)

/-- `boundaryHeight u` is always nonnegative. -/
theorem boundaryHeight_nonneg (u : ℝ) : 0 ≤ boundaryHeight u :=
  Real.sqrt_nonneg _

/-- `boundaryHeight` is an even function of `u`. -/
@[simp] theorem boundaryHeight_neg (u : ℝ) : boundaryHeight (-u) = boundaryHeight u := by
  simp [boundaryHeight]

/-- At `u = 0`, the front boundary height of the unit disk is `1`. -/
@[simp] theorem boundaryHeight_zero : boundaryHeight 0 = 1 := by
  simp [boundaryHeight]

/-- At `u = 1` or `u = -1`, the front boundary height vanishes. -/
@[simp] theorem boundaryHeight_one : boundaryHeight 1 = 0 := by
  simp [boundaryHeight]

/-- For `u² ≤ 1`, `boundaryHeight u ^ 2 + u ^ 2 = 1`. -/
theorem boundaryHeight_sq_add {u : ℝ} (hu : u ^ 2 ≤ 1) :
    boundaryHeight u ^ 2 + u ^ 2 = 1 := by
  rw [boundaryHeight, Real.sq_sqrt (sub_nonneg.mpr hu)]
  ring

/-- `boundaryHeight u ≤ 1` for all `u : ℝ`. -/
theorem boundaryHeight_le_one (u : ℝ) : boundaryHeight u ≤ 1 := by
  rw [boundaryHeight]
  calc
    Real.sqrt (1 - u ^ 2) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg u])
    _ = 1 := Real.sqrt_one

/-- Component projections of `front u s` and `back u s`. -/
@[simp] theorem front_re (u s : ℝ) : (front u s).re = u := rfl
@[simp] theorem front_im (u s : ℝ) : (front u s).im = boundaryHeight u - s := rfl
@[simp] theorem back_re (u s : ℝ) : (back u s).re = -u := rfl
@[simp] theorem back_im (u s : ℝ) : (back u s).im = -boundaryHeight u + s := rfl

/-- Antipodal norm equality: `‖back u s‖ = ‖front u s‖`. -/
theorem norm_back_eq_norm_front (u s : ℝ) : ‖back u s‖ = ‖front u s‖ := by
  rw [back_eq_neg_front, norm_neg]

/-- **Front/back overlay duality:**
At fixed projection coordinate `u`, depth order `s < t` is equivalent to strictly decreasing
front height and to strictly increasing back height. -/
theorem front_back_overlay_duality (u s t : ℝ) :
    (s < t ↔ (front u t).im < (front u s).im) ∧
    (s < t ↔ (back u s).im < (back u t).im) := by
  constructor
  · exact ⟨front_overlay_order, fun h ↦ by simp only [front_im] at h; linarith⟩
  · exact ⟨back_overlay_order, fun h ↦ by simp only [back_im] at h; linarith⟩

/-- At fixed `u`, `front u` and `back u` are injective in depth `s`. -/
theorem front_injective_depth (u : ℝ) : Function.Injective (front u) := fun s t h ↦ by
  have hi := congrArg Complex.im h
  simp only [front_im] at hi
  linarith

theorem back_injective_depth (u : ℝ) : Function.Injective (back u) := fun s t h ↦ by
  have hi := congrArg Complex.im h
  simp only [back_im] at hi
  linarith

/-- `rotate` is an additive one-parameter group action on `ℂ`. -/
theorem rotate_add (s t : ℝ) (z : ℂ) : rotate s (rotate t z) = rotate (s + t) z := by
  simp only [rotate, ← mul_assoc, mul_add]
  congr 1
  rw [← Circle.coe_mul, Circle.exp_add]

/-- Rotating by `-t` inverts rotating by `t`. -/
theorem rotate_neg_cancel (t : ℝ) (z : ℂ) : rotate (-t) (rotate t z) = z := by
  rw [rotate_add, neg_add_cancel, rotate_zero]

/-- Rotating by `2` is a full turn (the identity). -/
@[simp] theorem rotate_two (z : ℂ) : rotate 2 z = z := by
  rw [show (2 : ℝ) = 1 + 1 by norm_num, ← rotate_add, rotate_one, rotate_one, neg_neg]

/-- Rotating by `1 / 2` is multiplication by `I` (the quarter-turn connecting front to inner). -/
theorem rotate_half (z : ℂ) : rotate (1 / 2) z = Complex.I * z := by
  rw [rotate, Circle.coe_exp]
  congr 1
  rw [show ((Real.pi * (1 / 2 : ℝ) : ℝ) : ℂ) * Complex.I = (Real.pi / 2 : ℂ) * Complex.I by
    push_cast; ring, Complex.exp_pi_div_two_mul_I]

/-- Rotating the front face by `1` produces the back face, and vice versa. -/
theorem rotate_one_front (u s : ℝ) : rotate 1 (front u s) = back u s := by
  rw [rotate_one, back_eq_neg_front]

theorem rotate_one_back (u s : ℝ) : rotate 1 (back u s) = front u s := by
  rw [rotate_one, back_eq_neg_front, neg_neg]

/-- Quarter-turn of the front/back charts recovers the inner/outer radial projections. -/
theorem project_rotate_half_front (x : Circle) (u s : ℝ) :
    project (x, rotate (1 / 2) (front u s)) = (x, s - boundaryHeight u) := by
  rw [rotate_half, project_inner]

theorem project_rotate_half_back (x : Circle) (u s : ℝ) :
    project (x, rotate (1 / 2) (back u s)) = (x, boundaryHeight u - s) := by
  rw [rotate_half, project_outer]

/-- **Cross-Leaf Bridge (`AnnularFaceCharts` ↔ `Twist`):**
On the closed unit disk `‖z‖ ≤ 1`, the transverse disk rotation `AnnularFaceCharts.rotate t`
agrees identically with the smooth planar profile twist `twist 0 (Real.pi * t) (profile 1 2)`. -/
theorem rotate_eq_twist_on_unitDisk (t : ℝ) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    rotate t z = twist 0 (Real.pi * t) (profile 1 2) z := by
  have hnsq : Complex.normSq (z - 0) ≤ (1 : ℝ) ^ 2 := by
    rw [sub_zero, Complex.normSq_eq_norm_sq, one_pow]
    nlinarith [norm_nonneg z]
  rw [twist_of_le 0 (Real.pi * t) (by norm_num : (1 : ℝ) ^ 2 < 2 ^ 2) hnsq,
    zero_add, sub_zero, rotate, Circle.coe_exp, mul_comm]

/-- `frontChart` and its inverse evaluate cleanly on `(u, s)` and `z`. -/
@[simp] theorem frontChart_apply (p : ℝ × ℝ) : frontChart p = front p.1 p.2 := rfl

@[simp] theorem frontChart_symm_front (u s : ℝ) : frontChart.symm (front u s) = (u, s) :=
  frontChart.left_inv (u, s)

/-- `frontPlacement t` fixes the ray anchor `-1` at every time `t`. -/
@[simp] theorem frontPlacement_neg_one (t : ℝ) : frontPlacement t (-1) = -1 := by
  apply Complex.ext <;> simp [frontPlacement]

/-- Component formulas for `frontPlacement t z`. -/
theorem frontPlacement_re_im (t : ℝ) (z : ℂ) :
    (frontPlacement t z).re = (1 - t / 2) * z.re - t / 2 ∧
    (frontPlacement t z).im = (1 - t / 2) * z.im := by
  constructor <;> simp [frontPlacement]

/-- **Geometric ray invariance (`AnnularFaceCharts` ↔ `AnnularFrontIsotopy`):**
For every `z` with `1 / 2 < z.im` and `t ≤ 1`, `frontPlacement t` moves `z` strictly along the
ray from `-1`, preserving `frontRay z` identically. -/
theorem frontRay_frontPlacement {t : ℝ} {z : ℂ} (ht : t ≤ 1) (hz : 1 / 2 < z.im) :
    frontRay (frontPlacement t z) = frontRay z := by
  have h1 : 1 / 4 < (frontPlacement t z).im := frontPlacement_above ht hz
  have h2 : 1 / 4 ≤ z.im := by linarith
  have hc : 0 < 1 - t / 2 := by linarith
  have hzpos : 0 < z.im := by linarith
  rw [frontRay, frontRay, max_eq_left h1.le, max_eq_left h2,
    (frontPlacement_re_im t z).1, (frontPlacement_re_im t z).2]
  have hnum : (1 - t / 2) * z.re - t / 2 + 1 = (1 - t / 2) * (z.re + 1) := by ring
  rw [hnum, mul_div_mul_left _ _ hc.ne']

/-- Every point of `FrontPatch` lies strictly in the interior of the unit disk with
`1 / 2 < z.im`. -/
theorem frontPatch_above_half {z : ℂ} (hz : FrontPatch z) : 1 / 2 < z.im := by
  linarith [hz.2.2.1]

/-- At `t = 0`, `frontDiskIsotopy`, `backDiskIsotopy`, `frontSolidTorusIsotopy`, and
`frontCutIsotopy` are all the identity. -/
theorem annular_isotopies_at_zero (z : Disk) (p : SolidTorus) (q : I × Disk) :
    frontDiskIsotopy.toContinuousMap (0, z) = z ∧
    backDiskIsotopy.toContinuousMap (0, z) = z ∧
    frontSolidTorusIsotopy.toContinuousMap (0, p) = p ∧
    frontCutIsotopy.toContinuousMap (0, q) = q :=
  ⟨frontDiskIsotopy.map_zero_left z, backDiskIsotopy.map_zero_left z,
    frontSolidTorusIsotopy.map_zero_left p, frontCutIsotopy.map_zero_left q⟩

/-- **Endpoint placement test (`AnnularFrontIsotopy` ↔ `AnnularFaceCharts`):**
At time `t = 1`, `supportedFront` carries the front parallel `front 0 (1 / 4)` to the exact
inner compression `(1 / 2) • (front 0 (1 / 4) - 1)`, which has a strictly different annular
projection from `front 0 (1 / 4)`. -/
theorem supportedFront_one_moves_parallel (x : Circle) :
    supportedFront 1 (front 0 (1 / 4)) = (1 / 2 : ℝ) • (front 0 (1 / 4) - 1) ∧
    project (x, supportedFront 1 (front 0 (1 / 4))) ≠ project (x, front 0 (1 / 4)) := by
  have heq : supportedFront 1 (front 0 (1 / 4)) = (1 / 2 : ℝ) • (front 0 (1 / 4) - 1) := by
    have h := supportedFront_eq_frontPlacement 1 frontPatch_contains_parallel
    simpa only [Set.Icc.coe_one, frontPlacement_one] using h
  exact ⟨heq, heq ▸ inner_compression_moves_front_parallel x⟩

/-- At `t = 1` on any point `z : Disk` whose antipode `-z` lies in `FrontPatch`,
`backDiskIsotopy` acts by the reflected inner compression `(1 / 2) • (z + 1)`. -/
theorem backDiskIsotopy_one_patch (z : Disk) (hz : FrontPatch (-z.val)) :
    (backDiskIsotopy.toContinuousMap (1, z)).val = (1 / 2 : ℝ) • (z.val + 1) := by
  have h := backDiskIsotopy_patch 1 z hz
  simp only [Set.Icc.coe_one, frontPlacement_one] at h
  rw [h]
  module

/-- At time `t = 0`, pulling back any solid-torus subset `L` along `frontSolidTorusIsotopy`
matches `close ⁻¹' L` via `frontIsotopy_cut_support`. -/
theorem frontIsotopy_cut_support_zero (L : Set SolidTorus) :
    ExoticS4.Annular.MeridionalCut.close ⁻¹'
        ((fun p ↦ frontSolidTorusIsotopy.toContinuousMap (0, p)) '' L) =
      ExoticS4.Annular.MeridionalCut.close ⁻¹' L := by
  have h : (fun p : SolidTorus ↦ frontSolidTorusIsotopy.toContinuousMap (0, p)) = id :=
    funext fun p ↦ frontSolidTorusIsotopy.map_zero_left p
  rw [h, Set.image_id]

/-- Meridional closure commutes with the cut isotopy at every point `(s, z)` of `I × Disk`,
and at `t = 0` both sides equal `close (s, z)`. -/
theorem frontIsotopy_close_at_zero (s : I) (z : Disk) :
    ExoticS4.Annular.MeridionalCut.close (frontCutIsotopy.toContinuousMap (0, (s, z))) =
      ExoticS4.Annular.MeridionalCut.close (s, z) := by
  rw [frontIsotopy_close, frontSolidTorusIsotopy.map_zero_left]

end AnnularFaceFront

open CategoryTheory in
/-- Bundled Section 4 package uniting `PantsCuffDiskAction`, `PantsCuffSubstitution`,
`AnnularFaceCharts`, and `AnnularFrontIsotopy`. -/
structure CuffMovieAnnularFrontPackage where
  /-- Simplicial collision chains vanish identically after evaluation (for any `k` and `j`). -/
  simplicial_collision_zero : ∀ (k : Type) [CommRing k] (j : ℕ) (S : SSet.{0}),
    ExoticS4.PantsCuffMovie.StrandSubstitution.collisionChains k j S ≫
      ExoticS4.PantsCuffMovie.StrandSubstitution.evaluateChains k j S = 0
  /-- Physical colliding simplices vanish identically in every discrete aperture chart. -/
  physical_collision_zero : ∀ (k : Type) [CommRing k] (j : ℕ)
    {X Idx : Type} [TopologicalSpace X] [TopologicalSpace Idx] [DiscreteTopology Idx]
    (c : C(X, Idx)),
    (AlgebraicTopology.alternatingFaceMapComplex _).map
      (Functor.whiskerRight
        (TopCat.toSSet.map
          (ExoticS4.PantsCuffMovie.StrandSubstitution.physicalCollision j X))
        (ModuleCat.free k)) ≫
      ExoticS4.PantsCuffMovie.StrandSubstitution.chartChains k j c = 0
  /-- Transverse disk rotation preserves oriented frame area `1` and matches `Twist.twist`
  on the unit disk. -/
  transverse_rotation_twist : ∀ t : ℝ,
    ((ExoticS4.AnnularFaceCharts.rotate t 1).re *
        (ExoticS4.AnnularFaceCharts.rotate t Complex.I).im -
      (ExoticS4.AnnularFaceCharts.rotate t 1).im *
        (ExoticS4.AnnularFaceCharts.rotate t Complex.I).re = 1) ∧
    (∀ {z : ℂ}, ‖z‖ ≤ 1 →
      ExoticS4.AnnularFaceCharts.rotate t z =
        ExoticS4.KnotBar.twist 0 (Real.pi * t) (ExoticS4.KnotBar.profile 1 2) z)
  /-- Boundary-fixed disk ambient isotopy matching `frontPlacement` on `FrontPatch`. -/
  diskIsotopy : TauCeti.AmbientIsotopy ExoticS4.Annular.MeridionalCut.Disk
  /-- Boundary fixation and low-region fixation of `diskIsotopy`. -/
  diskIsotopy_fix :
    (∀ t z, ‖z.val‖ = 1 → diskIsotopy.toContinuousMap (t, z) = z) ∧
    (∀ t z, z.val.im ≤ 1 / 4 → diskIsotopy.toContinuousMap (t, z) = z)
  /-- Exact affine compression and positive frame determinant on `FrontPatch`. -/
  frontPatch_affine_pos :
    (∀ t z, ExoticS4.AnnularFaceCharts.FrontPatch z.val →
      (diskIsotopy.toContinuousMap (t, z)).val =
        ExoticS4.AnnularFaceCharts.frontPlacement t z.val) ∧
    (∀ (t : I) z, ExoticS4.AnnularFaceCharts.FrontPatch z →
      0 < LinearMap.det (fderiv ℝ (ExoticS4.AnnularFaceCharts.supportedFront t) z).toLinearMap)
  /-- Meridional bank closure commutation and signed-crossing invariance. -/
  meridional_descent :
    (∀ t p, ExoticS4.Annular.MeridionalCut.close
        (ExoticS4.AnnularFaceCharts.frontCutIsotopy.toContinuousMap (t, p)) =
      ExoticS4.AnnularFaceCharts.frontSolidTorusIsotopy.toContinuousMap
        (t, ExoticS4.Annular.MeridionalCut.close p)) ∧
    (∀ (t : I) {x y : ExoticS4.Annular.MeridionalCut.Disk}
        (w : ExoticS4.Annular.MeridionalCut.ArcWalk ExoticS4.Annular.MeridionalCut.Disk x y),
      (w.place (ExoticS4.AnnularFaceCharts.frontDiskIsotopy.toContinuousMap.comp
        ⟨fun z ↦ (t, z), continuous_const.prodMk continuous_id⟩)).signedCrossing =
        w.signedCrossing)

/-- Canonical Section 4 package uniting cuff dot movies, strand substitution, annular face
charts, and front isotopy. -/
def canonicalCuffMovieAnnularFrontPackage : CuffMovieAnnularFrontPackage where
  simplicial_collision_zero := fun k _ j S ↦
    ExoticS4.PantsCuffMovie.StrandSubstitution.collision_evaluation k j S
  physical_collision_zero := fun k _ j _ _ _ _ _ c ↦
    ExoticS4.PantsCuffMovie.StrandSubstitution.chart_collision k j c
  transverse_rotation_twist := fun t ↦
    ⟨ExoticS4.AnnularFaceCharts.frame_det t, fun hz ↦ rotate_eq_twist_on_unitDisk t hz⟩
  diskIsotopy := ExoticS4.AnnularFaceCharts.frontDiskIsotopy
  diskIsotopy_fix :=
    ⟨ExoticS4.AnnularFaceCharts.frontDiskIsotopy_boundary,
      ExoticS4.AnnularFaceCharts.frontDiskIsotopy_fixed_low⟩
  frontPatch_affine_pos :=
    ⟨ExoticS4.AnnularFaceCharts.frontDiskIsotopy_patch,
      fun t _ hz ↦ ExoticS4.AnnularFaceCharts.supportedFront_frame_det_pos t hz⟩
  meridional_descent :=
    ⟨ExoticS4.AnnularFaceCharts.frontIsotopy_close,
      fun t _ _ w ↦ ExoticS4.AnnularFaceCharts.frontIsotopy_signedCrossing t w⟩

end CuffMovieAnnularFront

/-! ## Section 5: Master Unifying Assembly & Flagship Cross-Leaf Theorems -/

section MasterAssembly

open ExoticS4.KnotBar
open ExoticS4.KnotBar.PantsShear
open ExoticS4.KnotBar.CableBar
open ExoticS4.KnotBar.StationarySections
open ExoticS4.AnnularFaceCharts

/-- Cross-leaf synthesis linking smooth pants shears (`PantsShear`, `PantsDegree`), planar twists
(`Twist`), stationary leg sections (`StationarySections`), and cable-orbit inversion
(`CableOrbitInversion`) through the common normalized complex phase `PantsShear.phase`. -/
structure PhaseShearOrbitSynthesis where
  /-- Fiberwise twists centered at `0` commute with all pants shears. -/
  twist_comm_shear : ∀ (a b : ℤ) (θ r₀ r₁ : ℝ) {p : ℂ × ℂ}, p ∈ domain →
    shear a b (twist 0 θ (profile r₀ r₁) p.1, p.2) =
      (twist 0 θ (profile r₀ r₁) (shear a b p).1, (shear a b p).2)
  /-- Cable-orbit exchange factors multiplicatively in `PantsShear.phase`. -/
  orbit_phase_factor : ∀ z : ↥(ball (0 : ℂ) (9 / 4) \ {1}),
    phase (swappedOrbitDisks z).val = phase z.val * phase (swappedOrbitMultiplier z)
  /-- Stationary leg sections on seams 1 and 2 have Euler sum preserved under any pants shear. -/
  stationary_shear_euler : ∀ (i : Fin 2) (a b : ℤ),
    ∑ r : Fin 3,
      (Circle.degree (phaseLoop (fiberTrack i r) (fiberTrack_ne_zero i r)) +
        Circle.degree (multiplierLoop a b (baseTrack r)
          (fun t ↦ (baseTrack_mem r t).1)
          (fun t ↦ sub_ne_zero.mpr (baseTrack_mem r t).2))) =
      seamEulerNumber (if i = 0 then 1 else 2)
  /-- C-node inner chart agrees with `seamSevenProductChart` after rotation by
  `PantsShear.phase (p.2 - 1)`. -/
  cNode_inner_phase : ∀ {p : ℂ × ℂ}, p.1 ∈ nodeAnnulus 2 → p ∈ seamSevenRegion →
    slotFiveSevenChart.symm (2 + (p.1 - 2) * phase (p.2 - 1), p.2) =
      seamSevenProductChart.symm p
  /-- Annular transverse rotation `rotate t` agrees with `Twist.twist` on the unit disk. -/
  annular_rotate_twist : ∀ (t : ℝ) {z : ℂ}, ‖z‖ ≤ 1 →
    rotate t z = twist 0 (Real.pi * t) (profile 1 2) z

/-- Canonical cross-leaf phase/shear/orbit synthesis. -/
theorem canonicalPhaseShearOrbitSynthesis : PhaseShearOrbitSynthesis where
  twist_comm_shear := fun a b θ r₀ r₁ _ hp ↦ shear_comm_fiber_twist a b θ (profile r₀ r₁) hp
  orbit_phase_factor := swappedOrbitDisks_phase_mul
  stationary_shear_euler := stationary_section_shear_euler_preserved
  cNode_inner_phase := fun ha hp ↦ slotFiveSevenChart_symm_inner_phase ha hp
  annular_rotate_twist := fun t _ hz ↦ rotate_eq_twist_on_unitDisk t hz

/-- **Master Unifying Assembly (`PantsShearFixedHoleOrbitMasterAssembly`):**
Unifies all 15 `Paper.Manifold` leaf modules (`PantsShear`, `PantsDegree`, `CableSmoothRadius`,
`CableOrbitInversion`, `OuterSlots`, `FixedHoleSlots`, `StationarySections`,
`FixedHoleTransport`, `ExchangedHoleCoordinates`, `NodeSlots`, `PantsCuffDiskAction`,
`PantsCuffSubstitution`, `Twist`, `AnnularFaceCharts`, `AnnularFrontIsotopy`) with explicit
cross-section coherence witnesses. -/
structure PantsShearFixedHoleOrbitMasterAssembly where
  /-- Section 1: smooth fiberwise pants shears, boundary degrees, and planar twists. -/
  shearTwist : PantsShearTwistPackage
  /-- Section 2: smooth positive radius ramp and cable-orbit end inversion. -/
  cableOrbit : CableOrbitInversionPackage
  /-- Section 3: outer, fixed-hole, exchanged-hole, and node slots, sections, and transport. -/
  holeSlots : HoleSlotsSectionsTransportPackage
  /-- Section 4: cuff dot-movie disk actions, strand substitution, and annular front isotopy. -/
  cuffAnnular : CuffMovieAnnularFrontPackage
  /-- Cross-leaf phase/shear/orbit synthesis. -/
  synthesis : PhaseShearOrbitSynthesis
  /-- Coherence: Section 1's shear chart is `shearHomeomorph`. -/
  shear_coherent : shearTwist.shearChart = shearHomeomorph
  /-- Coherence: Section 2's ramp is `smoothPositive`. -/
  ramp_coherent : cableOrbit.ramp = smoothPositive
  /-- Coherence: Section 2's orbit exchange chart is `swapOrbitsHomeomorph`. -/
  orbit_coherent : cableOrbit.orbitChart = swapOrbitsHomeomorph
  /-- Coherence: Section 3's outer/fixed/node charts are the canonical `OSpace` slot charts. -/
  charts_coherent :
    holeSlots.outerCharts = (slotTwoFourChart, slotTwoFiveChart) ∧
    holeSlots.fixedHoleCharts = (slotOneThreeChart, slotTwoThreeChart) ∧
    holeSlots.nodeCharts = (slotFourSixChart, slotFiveSevenChart)
  /-- Coherence: Section 4's disk isotopy is `frontDiskIsotopy`. -/
  isotopy_coherent : cuffAnnular.diskIsotopy = frontDiskIsotopy

/-- Canonical master assembly combining all 15 `Paper.Manifold` leaf modules. -/
def canonicalPantsShearFixedHoleOrbitMasterAssembly :
    PantsShearFixedHoleOrbitMasterAssembly where
  shearTwist := canonicalPantsShearTwistPackage
  cableOrbit := canonicalCableOrbitInversionPackage
  holeSlots := canonicalHoleSlotsSectionsTransportPackage
  cuffAnnular := canonicalCuffMovieAnnularFrontPackage
  synthesis := canonicalPhaseShearOrbitSynthesis
  shear_coherent := rfl
  ramp_coherent := rfl
  orbit_coherent := rfl
  charts_coherent := ⟨rfl, rfl, rfl⟩
  isotopy_coherent := rfl

/-- **Flagship Master Theorem 1 (Pants Shears, Boundary Degrees, Planar Twists & Stationary
Leg Sections):**
Unifies `PantsShear`, `PantsDegree`, `Twist`, `OuterSlots`, `FixedHoleSlots`, and
`StationarySections`:
1. Every zero-sum degree triple is realized by a unique smooth fiberwise pants shear, including
   all 8 Table-1 seams relative to their reference markings.
2. Smooth fiberwise shears preserve fiber norms and commute with every radial planar twist
   centered at `0`.
3. The measured leg sections on stationary seams 1 and 2 have fiber degrees `(1, 0, 0)`,
   zero-sum base windings about B and C, Euler sum `1` preserved under arbitrary pants shears,
   and exact pointwise agreement with all six `OSpace` slot charts (`1|3`, `2|3`, `1|4`, `1|7`,
   `2|4`, `2|5`). -/
theorem pants_shear_twist_and_stationary_winding_master :
    (∀ d : Fin 3 → ℤ, (∑ r, d r = 0) →
      ∃! p : ℤ × ℤ, ∀ r, Circle.degree (boundaryLoop p.1 p.2 r) = d r) ∧
    (∀ i : Fin 8, ∃! p : ℤ × ℤ, ∀ r, Circle.degree (boundaryLoop p.1 p.2 r) =
      sectionCoefficient i r - referenceCoefficient (seamEulerNumber i) r) ∧
    (∀ (a b : ℤ) (θ r₀ r₁ : ℝ) {p : ℂ × ℂ}, p ∈ domain →
      shear a b (twist 0 θ (profile r₀ r₁) p.1, p.2) =
        (twist 0 θ (profile r₀ r₁) (shear a b p).1, (shear a b p).2)) ∧
    (∀ (i : Fin 2) (a b : ℤ),
      ∑ r : Fin 3,
        (Circle.degree (phaseLoop (fiberTrack i r) (fiberTrack_ne_zero i r)) +
          Circle.degree (multiplierLoop a b (baseTrack r)
            (fun t ↦ (baseTrack_mem r t).1)
            (fun t ↦ sub_ne_zero.mpr (baseTrack_mem r t).2))) =
        seamEulerNumber (if i = 0 then 1 else 2)) ∧
    (∀ t : I,
      sectionLoop 0 0 t = slotOneThreeLoop 1 1 fixedHoleYMark t ∧
      sectionLoop 1 0 t = slotTwoThreeLoop 1 1 fixedHoleZMark t ∧
      sectionLoop 0 1 t = slotOneFourChart.symm (1 / 8, circleLoop 0 (1 / 8) t) ∧
      sectionLoop 0 2 t = slotOneSevenChart.symm (1 / 8, circleLoop 0 (1 / 8) t) ∧
      sectionLoop 1 1 t = slotTwoFourChart.symm (1 / 10, circleLoop 0 (1 / 8) t) ∧
      sectionLoop 1 2 t = slotTwoFiveChart.symm (1 / 10, circleLoop 0 (1 / 8) t)) := by
  let M := canonicalPantsShearFixedHoleOrbitMasterAssembly
  exact ⟨M.shearTwist.unique_degree_realization, M.shearTwist.tableOne_shear_unique,
    M.synthesis.twist_comm_shear, M.synthesis.stationary_shear_euler,
    stationary_all_six_slot_identifications⟩

/-- **Flagship Master Theorem 2 (Cable-Orbit End Inversion, Hole Slots, Double-Cover
Coordinates & Fixed-Hole Transport):**
Unifies `CableSmoothRadius`, `CableOrbitInversion`, `OuterSlots`, `FixedHoleSlots`,
`FixedHoleTransport`, `ExchangedHoleCoordinates`, and `NodeSlots`:
1. `smoothPositive` is `C^∞`, monotone, and uniformly within `1/100` of `max 0 r`.
2. `swapOrbitsHomeomorph` is a smooth end-reversing diffeomorphism matching the B and C cone
   points, factoring in `PantsShear.phase`, sending the `1/4`-puncture ball into the fixed outer
   C cuff `5/4 < ‖w - 1‖ < 3/2`, and reversing `Circle.degree` on the B-node orbit circle.
3. The based fixed-hole twice-around tracks agree in `π₁(BundleSpace)` and as homotopic loops
   in `OSpace`.
4. The double-cover exchanged-hole coordinates satisfy deck-involution symmetry, and the smooth
   B/C node charts (`4|6`, `5|7`) match both stationary (`seamFour`, `seamFive`) and rotating
   (`seamSix`, `seamSeven`) collars in `OSpace`. -/
theorem cable_orbit_inversion_and_hole_slots_master :
    (ContDiff ℝ ∞ smoothPositive ∧ Monotone smoothPositive ∧
      ∀ r, |smoothPositive r - max 0 r| ≤ 1 / 100) ∧
    (ContDiffOn ℝ ∞ swapOrbitsHomeomorph swapOrbitsHomeomorph.source ∧
      ContDiffOn ℝ ∞ swapOrbitsHomeomorph.symm swapOrbitsHomeomorph.target) ∧
    (swapOrbits 0 = 0 ∧ swapOrbitsInv 0 = 0) ∧
    (∀ z : ↥(ball (0 : ℂ) (9 / 4) \ {1}), ‖z.val - 1‖ < 1 / 4 →
      5 / 4 < ‖(swappedOrbitDisks z).val - 1‖ ∧ ‖(swappedOrbitDisks z).val - 1‖ < 3 / 2) ∧
    (pathClass (basedLoop fixedHoleYTail fixedHoleYTrack) =
        pathClass (basedLoop fixedHoleZTail fixedHoleZTrack) ∧
      ((basedLoop fixedHoleYTail fixedHoleYTrack).map bundleInclusion.continuous).Homotopic
        ((basedLoop fixedHoleZTail fixedHoleZTrack).map bundleInclusion.continuous)) ∧
    (∀ (root : ℂ → ℂ) (f w : ℂ),
      exchangedCoordinates root (-f, w) =
        ((exchangedCoordinates root (f, w)).1, -(exchangedCoordinates root (f, w)).2)) ∧
    (∀ {q : ℂ × ℂ}, q.1 ∈ nodeAnnulus 0 → q ∈ seamFourRegion →
      slotFourSixChart.symm q = seamFourChart.symm q) ∧
    (∀ {p : ℂ × ℂ}, p.1 ∈ nodeAnnulus 2 → p ∈ seamSevenRegion →
      slotFiveSevenChart.symm (2 + (p.1 - 2) * phase (p.2 - 1), p.2) =
        seamSevenProductChart.symm p) := by
  let M := canonicalPantsShearFixedHoleOrbitMasterAssembly
  have hramp := M.cableOrbit.ramp_props
  rw [M.ramp_coherent] at hramp
  have horb := M.cableOrbit.orbitChart_smooth
  rw [M.orbit_coherent] at horb
  have hcone := M.cableOrbit.cone_match
  rw [M.orbit_coherent] at hcone
  have hnode := M.holeSlots.node_seam_matching
  rw [M.charts_coherent.2.2] at hnode
  exact ⟨hramp, horb, hcone, M.cableOrbit.cuff_bound, M.holeSlots.fixedHole_transport_agree,
    M.holeSlots.exchanged_deck_symmetry, hnode.1, hnode.2⟩

section MasterCuffIsotopy

open CategoryTheory ExoticS4.Gl2 ExoticS4.Gl2.Tangle ExoticS4.Gl2.Tangle.MatchingModel
  ExoticS4.Gl2.Tangle.FoamCat.Reduced

/-- **Flagship Master Theorem 3 (Cuff Double-Dot Annihilation, Simplicial Strand Substitution
& Annular Face-Chart Front Isotopy):**
Unifies `PantsCuffDiskAction`, `PantsCuffSubstitution`, `AnnularFaceCharts`,
`AnnularFrontIsotopy`, and `Twist`:
1. On any reduced two-foot matching complex with transcendental pigment `T`, two degree-two
   dot movies compose to zero on chains (`two_movies`), annihilating double `postDot` and
   double `placed` actions and double `fillingAction` maps.
2. On any simplicial index set or discrete aperture chart, colliding dot configurations vanish
   identically under `evaluateChains` and `chartChains`.
3. The transverse disk rotation `rotate t` preserves oriented area `1` and coincides with
   `Twist.twist 0 (π t) (profile 1 2)` on the closed unit disk.
4. `frontDiskIsotopy` fixes the disk boundary and low region `im ≤ 1/4`, acts by the affine
   positive-determinant compression `frontPlacement` on `FrontPatch`, and descends through
   meridional closure while preserving all signed crossings. -/
theorem cuff_double_dot_and_annular_front_isotopy_master :
    (∀ {k R : Type} [Field k] [CommRing R] [Algebra k R] [Invertible (2 : R)]
      {P : Pigments R} (_hT : Transcendental k P.teeVal)
      (r a : Matching 1)
      (W : Cx (FoamCat P k (Matching.Evens 1)))
      {f g : (homComplex (matchingCx P (Matching.toArc P k r a))
        (matchingCx P (Matching.toArc P k r a))).V}
      (hf : f ∈ (homComplex (matchingCx P (Matching.toArc P k r a))
        (matchingCx P (Matching.toArc P k r a))).deg 0 2)
      (hg : g ∈ (homComplex (matchingCx P (Matching.toArc P k r a))
        (matchingCx P (Matching.toArc P k r a))).deg 0 2)
      (q : ℤ),
      ExoticS4.PantsCuffMovie.StrandDisk.postDot r a W hf q ≫
        ExoticS4.PantsCuffMovie.StrandDisk.postDot r a W hg (q + 2) = 0) ∧
    (∀ (k : Type) [CommRing k] (j : ℕ) (S : SSet.{0}),
      ExoticS4.PantsCuffMovie.StrandSubstitution.collisionChains k j S ≫
        ExoticS4.PantsCuffMovie.StrandSubstitution.evaluateChains k j S = 0) ∧
    (∀ (t : ℝ) {z : ℂ}, ‖z‖ ≤ 1 →
      rotate t z = twist 0 (Real.pi * t) (profile 1 2) z) ∧
    (∀ (t : I) (z : ExoticS4.Annular.MeridionalCut.Disk),
      ‖z.val‖ = 1 → frontDiskIsotopy.toContinuousMap (t, z) = z) ∧
    (∀ (t : I) (z : ExoticS4.Annular.MeridionalCut.Disk),
      FrontPatch z.val →
        (frontDiskIsotopy.toContinuousMap (t, z)).val = frontPlacement t z.val) ∧
    (∀ (t : I) (p : I × ExoticS4.Annular.MeridionalCut.Disk),
      ExoticS4.Annular.MeridionalCut.close (frontCutIsotopy.toContinuousMap (t, p)) =
        frontSolidTorusIsotopy.toContinuousMap (t, ExoticS4.Annular.MeridionalCut.close p)) := by
  let M := canonicalPantsShearFixedHoleOrbitMasterAssembly
  have hfix := M.cuffAnnular.diskIsotopy_fix.1
  rw [M.isotopy_coherent] at hfix
  have hpatch := M.cuffAnnular.frontPatch_affine_pos.1
  rw [M.isotopy_coherent] at hpatch
  refine ⟨fun {_ _ _ _ _ _ _} hT r a W {_ _} hf hg q ↦
      ExoticS4.PantsCuffMovie.StrandDisk.postDot_twice hT r a W hf hg q,
    M.cuffAnnular.simplicial_collision_zero,
    fun t _ hz ↦ (M.cuffAnnular.transverse_rotation_twist t).2 hz,
    hfix, hpatch, M.cuffAnnular.meridional_descent.1⟩

end MasterCuffIsotopy

/-- **Flagship Master Theorem 4 (Grand 15-Leaf Unification):**
Simultaneously instantiates all 15 `Paper.Manifold` leaf modules through
`canonicalPantsShearFixedHoleOrbitMasterAssembly`, certifying:
- smooth pants-shear uniqueness for all 8 Table-1 seams (`PantsShear`, `PantsDegree`),
- smooth planar twist commutation with pants shears and unit-disk annular rotations (`Twist`),
- smooth uniform ramp approximation & end-reversing cable-orbit diffeomorphism
  (`CableSmoothRadius`, `CableOrbitInversion`),
- smooth `OSpace` outer, fixed-hole, exchanged-hole, and node charts with exact seam overlaps,
  stationary Euler numbers, and fixed-hole `π₁` transport (`OuterSlots`, `FixedHoleSlots`,
  `StationarySections`, `FixedHoleTransport`, `ExchangedHoleCoordinates`, `NodeSlots`),
- chain-level double-dot annihilation, simplicial collision vanishing, and boundary-fixed
  meridionally descending annular front isotopy (`PantsCuffDiskAction`,
  `PantsCuffSubstitution`, `AnnularFaceCharts`, `AnnularFrontIsotopy`). -/
theorem pants_shear_fixed_hole_orbit_grand_unification :
    ∃ M : PantsShearFixedHoleOrbitMasterAssembly,
      M.shearTwist.shearChart = shearHomeomorph ∧
      M.cableOrbit.ramp = smoothPositive ∧
      M.cableOrbit.orbitChart = swapOrbitsHomeomorph ∧
      M.holeSlots.outerCharts = (slotTwoFourChart, slotTwoFiveChart) ∧
      M.holeSlots.fixedHoleCharts = (slotOneThreeChart, slotTwoThreeChart) ∧
      M.holeSlots.nodeCharts = (slotFourSixChart, slotFiveSevenChart) ∧
      M.cuffAnnular.diskIsotopy = frontDiskIsotopy ∧
      (∀ i : Fin 8, ∃! p : ℤ × ℤ, ∀ r, Circle.degree (boundaryLoop p.1 p.2 r) =
        sectionCoefficient i r - referenceCoefficient (seamEulerNumber i) r) ∧
      (∀ (x : Circle),
        project (x, supportedFront 1 (front 0 (1 / 4))) ≠ project (x, front 0 (1 / 4))) :=
  ⟨canonicalPantsShearFixedHoleOrbitMasterAssembly, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    canonicalPantsShearFixedHoleOrbitMasterAssembly.shearTwist.tableOne_shear_unique,
    fun x ↦ (supportedFront_one_moves_parallel x).2⟩

end MasterAssembly

end ExoticS4.Paper.Manifold.PantsShearFixedHoleOrbitAssembly
