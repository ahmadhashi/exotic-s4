/-
Unified pure-library assembly for flag polynomial jets, reduced boundary
height jets, simultaneous supported multijet perturbations, immersed source-jet
pullbacks, parametric & source-jet & atlas transversality, relative flag
families, mixed active-site bounds, continued reading-flag sources, inverse
reading-ball rotations, flag-change comparisons, enlarged shell reading cores,
and shell endpoint realizations (Paper F l.585–601; S8 §§5.1–5.2; T4b).
-/
module

public import ExoticS4.Lib.Movie.FlagPolynomialJets
public import ExoticS4.Lib.Movie.FlagReducedJets
public import ExoticS4.Lib.Movie.FlagMultijetPerturbation
public import ExoticS4.Lib.Movie.FlagJetPullback
public import ExoticS4.Lib.Movie.FlagPolynomialTransversality
public import ExoticS4.Lib.Movie.FlagSourceJetTransversality
public import ExoticS4.Lib.Movie.FlagAtlasTransversality
public import ExoticS4.Lib.Movie.RelativeFlagFamily
public import ExoticS4.Lib.Movie.MixedFlagSites
public import ExoticS4.Lib.Movie.ReadingFlagSource
public import ExoticS4.Lib.Movie.FlagRotation
public import ExoticS4.Lib.Movie.FlagChange
public import ExoticS4.Lib.Movie.FlagShellCore
public import ExoticS4.Lib.Movie.FlagShellEndpoints

import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Flag Jet Transversality & Shell Assembly

This pure-library assembly unifies fourteen `ExoticS4.Lib.Movie.*` leaves into
five cohesive packages covering flag jets, transversality, relative families,
reading rotations, and shell realizations (Paper F l.585–601; S8 §§5.1–5.2; T4b):

1. **Section 1 — Polynomial, Reduced, Multijet & Pullback Flag-Jet Foundations:**
   Unifies `FlagPolynomialJets`, `FlagReducedJets`, `FlagMultijetPerturbation`,
   and `FlagJetPullback` (degree budgets, Hermite realization, MM7 inward-jet
   calculus in squared coordinates, supported multijet diffeomorphism suites,
   immersed track retractions, and projected source-jet / incidence submersions).
2. **Section 2 — Parametric, Source-Jet & Atlas Transversality and Relative
   Flag Families:**
   Unifies `FlagPolynomialTransversality`, `FlagSourceJetTransversality`,
   `FlagAtlasTransversality`, and `RelativeFlagFamily` (configuration-jet and
   source-pullback submersions, countable Morse genericity, flat open-support
   cutoffs, `FlagJetChart` restrictions, `projectedPolynomialMotion` coordinate
   readout, and `OrdinaryBallSlice` carrier persistence under atlas motions).
3. **Section 3 — Mixed Active-Site Bounds, Reading-Flag Continuation & Inverse
   Ball Rotations:**
   Unifies `MixedFlagSites`, `ReadingFlagSource`, and `FlagRotation` (explicit
   codimension exclusions from `MixedComparisons`, stationary reading flags and
   perturbed reading families, `ReadingRotation` path algebra, radial clock laws,
   `AmbientShellPackage`, and dense common reference poles).
4. **Section 4 — Flag Change, Enlarged Shell Reading Cores & Shell Endpoint
   Realizations:**
   Unifies `FlagChange`, `FlagShellCore`, and `FlagShellEndpoints` (`retime`
   functoriality, collared end-band carriers, reading-window lattice algebra,
   constant radial windows, `ShellReadingCorePackage`, `ShellExteriorPackage`,
   and three-regime `ShellInputGermsClassification`).
5. **Section 5 — Master Flag Jet Transversality & Shell Unifying Assembly:**
   Combines all fourteen leaves into top-level bundled suites and flagship
   end-to-end synthesis theorems (`MasterFlagJetTransversalityShellBundle`).
-/

@[expose] public noncomputable section

namespace ExoticS4.Lib.Movie.FlagJetTransversalityShellAssembly

open ContinuousLinearMap Filter Function MeasureTheory Metric Set TauCeti
open ExoticS4.Movie
open scoped ContDiff Manifold NNReal Topology

/-! ### Section 1: Polynomial, Reduced, Multijet & Pullback Flag-Jet Foundations -/

section JetInterpolationPullback

/-! #### 1.1 Polynomial degree budgets, evaluation algebra & Hermite realization -/

/-- The minimum total polynomial degree budget `r + (r + 1) * k` required for
simultaneous order-`r` Hermite jet interpolation at `k + 1` distinct centres
in ambient space-time (`FlagPolynomialJets`). -/
def flagPolynomialDegreeBudget (k r : ℕ) : ℕ := r + (r + 1) * k

@[simp] theorem flagPolynomialDegreeBudget_zero_left (r : ℕ) :
    flagPolynomialDegreeBudget 0 r = r := by simp [flagPolynomialDegreeBudget]

@[simp] theorem flagPolynomialDegreeBudget_zero_right (k : ℕ) :
    flagPolynomialDegreeBudget k 0 = k := by simp [flagPolynomialDegreeBudget]

@[simp] theorem flagPolynomialDegreeBudget_order_one (k : ℕ) :
    flagPolynomialDegreeBudget k 1 = 1 + 2 * k := by simp [flagPolynomialDegreeBudget]

theorem flagPolynomialDegreeBudget_mono_left {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) (r : ℕ) :
    flagPolynomialDegreeBudget k₁ r ≤ flagPolynomialDegreeBudget k₂ r :=
  Nat.add_le_add_left (Nat.mul_le_mul_left (r + 1) hk) r

theorem flagPolynomialDegreeBudget_mono_right (k : ℕ) {r₁ r₂ : ℕ} (hr : r₁ ≤ r₂) :
    flagPolynomialDegreeBudget k r₁ ≤ flagPolynomialDegreeBudget k r₂ :=
  Nat.add_le_add hr (Nat.mul_le_mul_right k (Nat.succ_le_succ hr))

theorem flagPolynomialDegreeBudget_mono {k₁ k₂ r₁ r₂ : ℕ} (hk : k₁ ≤ k₂) (hr : r₁ ≤ r₂) :
    flagPolynomialDegreeBudget k₁ r₁ ≤ flagPolynomialDegreeBudget k₂ r₂ :=
  (flagPolynomialDegreeBudget_mono_left hk r₁).trans
    (flagPolynomialDegreeBudget_mono_right k₂ hr)

/-- Concrete degree-budget checkpoints matching the active-site counts used in
`MixedFlagSites` (`k = 3 → 7`, `k = 4 → 9` at jet order `r = 1`). -/
theorem flagPolynomialDegreeBudget_checkpoints :
    flagPolynomialDegreeBudget 1 1 = 3 ∧ flagPolynomialDegreeBudget 2 1 = 5 ∧
    flagPolynomialDegreeBudget 3 1 = 7 ∧ flagPolynomialDegreeBudget 4 1 = 9 ∧
    flagPolynomialDegreeBudget 4 5 = 29 := by decide

private theorem iteratedFDeriv_const_zero {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (k : ℕ) (x : F) :
    iteratedFDeriv ℝ k (fun _ : F => (0 : ℝ)) x = 0 := by
  cases k with
  | zero => ext v; simp
  | succ n =>
    exact congrFun (iteratedFDeriv_const_of_ne (𝕜 := ℝ) (E := F) (c := (0 : ℝ))
      (Nat.succ_ne_zero n)) x

section PolynomialEvalAlgebra

variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

/-- When the ambient cutoff vanishes at `x`, the entire supported polynomial
evaluation operator vanishes at `x`. -/
theorem flagPolynomialEval_eq_zero_of_cutoff_eq_zero (d : ℕ) {b : E → ℝ} {x : E}
    (hx : b x = 0) : flagPolynomialEval d b x = 0 := by
  simp [flagPolynomialEval, hx]

/-- Outside the closed support of `b`, supported polynomial evaluation vanishes. -/
theorem flagPolynomialEval_eq_zero_of_notMem_tsupport (d : ℕ) {b : E → ℝ} {x : E}
    (hx : x ∉ tsupport b) : flagPolynomialEval d b x = 0 :=
  flagPolynomialEval_eq_zero_of_cutoff_eq_zero d (image_eq_zero_of_notMem_tsupport hx)

/-- Pointwise evaluation vanishes for the zero coefficient vector. -/
@[simp] theorem flagPolynomialEval_zero_coeff (d : ℕ) (b : E → ℝ) (x : E) :
    flagPolynomialEval d b x 0 = 0 :=
  map_zero _

/-- Pointwise evaluation is additive in the polynomial coefficient vector. -/
theorem flagPolynomialEval_add_coeff (d : ℕ) (b : E → ℝ) (x : E)
    (a₁ a₂ : FlagPolynomialCoefficients ι d) :
    flagPolynomialEval d b x (a₁ + a₂) =
      flagPolynomialEval d b x a₁ + flagPolynomialEval d b x a₂ :=
  map_add _ a₁ a₂

/-- Pointwise evaluation is ℝ-homogeneous in the polynomial coefficient vector. -/
theorem flagPolynomialEval_smul_coeff (d : ℕ) (b : E → ℝ) (x : E)
    (c : ℝ) (a : FlagPolynomialCoefficients ι d) :
    flagPolynomialEval d b x (c • a) = c * flagPolynomialEval d b x a := by
  simp [smul_eq_mul]

/-- For every fixed coefficient vector, the supported displacement is smooth. -/
theorem contDiff_flagPolynomialEval_apply (d : ℕ) {b : E → ℝ} (hb : ContDiff ℝ ∞ b)
    (a : FlagPolynomialCoefficients ι d) :
    ContDiff ℝ ∞ (fun x => flagPolynomialEval d b x a) :=
  (contDiff_flagPolynomialEval d hb).clm_apply contDiff_const

/-- The closed support of every individual coefficient displacement lies inside
`tsupport b`. -/
theorem tsupport_flagPolynomialEval_apply (d : ℕ) (b : E → ℝ)
    (a : FlagPolynomialCoefficients ι d) :
    tsupport (fun x => flagPolynomialEval d b x a) ⊆ tsupport b := by
  have hsub : support (fun x => flagPolynomialEval d b x a) ⊆ support (flagPolynomialEval d b) :=
    fun x hx => mem_support.mpr fun h => mem_support.mp hx (by simp [h])
  exact (closure_mono hsub).trans (tsupport_flagPolynomialEval d b)

/-- Outside `tsupport b`, the entire order-`r` polynomial jet operator vanishes. -/
theorem flagPolynomialJet_eq_zero_of_notMem_tsupport (r d : ℕ) {b : E → ℝ}
    (hb : ContDiff ℝ ∞ b) {x : E} (hx : x ∉ tsupport b) :
    flagPolynomialJet r d b x = 0 := by
  refine ContinuousLinearMap.ext fun a => SymmetricJet.toJets_injective ?_
  rw [flagPolynomialJet_derivatives r d hb x a]
  funext k
  have hopen : IsOpen (tsupport b)ᶜ := isClosed_closure.isOpen_compl
  have hev : (fun y => flagPolynomialEval d b y a) =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) := by
    filter_upwards [hopen.mem_nhds hx] with y hy
    simp [flagPolynomialEval_eq_zero_of_notMem_tsupport d hy]
  have h0 : iteratedFDeriv ℝ k.val (fun y => flagPolynomialEval d b y a) x =
      iteratedFDeriv ℝ k.val (fun _ : E => (0 : ℝ)) x :=
    (hev.iteratedFDeriv ℝ k.val).eq_of_nhds
  rw [h0, iteratedFDeriv_const_zero]
  simp

/-- Zero-order readout of `flagPolynomialJet` recovers `flagPolynomialEval`. -/
theorem flagPolynomialJet_valueL (r d : ℕ) {b : E → ℝ} (hb : ContDiff ℝ ∞ b)
    (x : E) (a : FlagPolynomialCoefficients ι d) :
    SymmetricJet.valueL ℝ E ℝ r (flagPolynomialJet r d b x a) =
      flagPolynomialEval d b x a := by
  rw [SymmetricJet.valueL_apply, flagPolynomialJet_derivatives r d hb x a]
  exact iteratedFDeriv_zero_apply 0

/-- First-order derivative readout of `flagPolynomialJet` for `1 ≤ r` recovers
the Fréchet derivative of `y ↦ flagPolynomialEval d b y a`. -/
theorem flagPolynomialJet_fderiv {r d : ℕ} (hr : 1 ≤ r) {b : E → ℝ} (hb : ContDiff ℝ ∞ b)
    (x : E) (a : FlagPolynomialCoefficients ι d) (v : E) :
    SymmetricJet.toJets ℝ E ℝ r (flagPolynomialJet r d b x a) ⟨1, Nat.lt_succ_of_le hr⟩
      (fun _ => v) = fderiv ℝ (fun y => flagPolynomialEval d b y a) x v := by
  rw [flagPolynomialJet_derivatives r d hb x a]
  exact iteratedFDeriv_one_apply (fun _ => v)

/-- Bundled Hermite realization and multi-site jet surjectivity package for a
fixed ambient polynomial space `FlagPolynomialCoefficients ι d` at `k + 1`
distinct active centres (`FlagPolynomialJets`). -/
structure PolynomialJetRealizationPackage (ι : Type*) [Fintype ι] (k r d : ℕ) where
  /-- Ambient cutoff controlling the support of all displacements. -/
  cutoff : EuclideanSpace ℝ ι → ℝ
  /-- Smoothness of the cutoff. -/
  smooth_cutoff : ContDiff ℝ ∞ cutoff
  /-- The `k + 1` active configuration centres. -/
  centers : Fin (k + 1) → EuclideanSpace ℝ ι
  /-- Pairwise distinctness of the centres. -/
  injective_centers : Injective centers
  /-- Nonvanishing of the cutoff at every active centre. -/
  active_centers : ∀ i, cutoff (centers i) ≠ 0
  /-- Degree budget sufficient for order-`r` Hermite interpolation. -/
  budget : flagPolynomialDegreeBudget k r ≤ d

namespace PolynomialJetRealizationPackage

variable {k r d : ℕ}

/-- Canonical construction from distinct active centres and a valid budget. -/
def ofBudget {b : E → ℝ} (hb : ContDiff ℝ ∞ b) (z : Fin (k + 1) → E)
    (hz : Injective z) (hbz : ∀ i, b (z i) ≠ 0) (hd : flagPolynomialDegreeBudget k r ≤ d) :
    PolynomialJetRealizationPackage ι k r d :=
  ⟨b, hb, z, hz, hbz, hd⟩

/-- Enlarging the degree budget preserves the entire realization package. -/
def weakenDegree (P : PolynomialJetRealizationPackage ι k r d) {d' : ℕ} (hd : d ≤ d') :
    PolynomialJetRealizationPackage ι k r d' :=
  ⟨P.cutoff, P.smooth_cutoff, P.centers, P.injective_centers, P.active_centers, P.budget.trans hd⟩

/-- Lowering the requested jet order preserves the realization package. -/
def weakenOrder (P : PolynomialJetRealizationPackage ι k r d) {r' : ℕ} (hr : r' ≤ r) :
    PolynomialJetRealizationPackage ι k r' d :=
  ⟨P.cutoff, P.smooth_cutoff, P.centers, P.injective_centers, P.active_centers,
    (flagPolynomialDegreeBudget_mono_right k hr).trans P.budget⟩

/-- Restricting to any subset of centres indexed by an embedding preserves the
realization package with the same degree budget `d`. -/
def reindex (P : PolynomialJetRealizationPackage ι k r d) {k' : ℕ}
    (e : Fin (k' + 1) ↪ Fin (k + 1)) :
    PolynomialJetRealizationPackage ι k' r d :=
  ⟨P.cutoff, P.smooth_cutoff, P.centers ∘ e, P.injective_centers.comp e.injective,
    fun i => P.active_centers (e i), by
      have hcard : k' + 1 ≤ k + 1 := by simpa using Fintype.card_le_of_injective e e.injective
      exact (flagPolynomialDegreeBudget_mono_left (Nat.le_of_succ_le_succ hcard) r).trans P.budget⟩

/-- The continuous linear multi-site jet evaluation map on the fixed polynomial
coefficient space. -/
def multiJetCLM (P : PolynomialJetRealizationPackage ι k r d) :
    FlagPolynomialCoefficients ι d →L[ℝ] (Fin (k + 1) → SymmetricJet ℝ E ℝ r) :=
  ContinuousLinearMap.pi fun i => flagPolynomialJet r d P.cutoff (P.centers i)

/-- Simultaneous Hermite jet realization of arbitrary smooth germs at all
active centres. -/
theorem realizes_sameJets (P : PolynomialJetRealizationPackage ι k r d)
    (g : Fin (k + 1) → E → ℝ) (hg : ∀ i, ContDiffAt ℝ r (g i) (P.centers i)) :
    ∃ a : FlagPolynomialCoefficients ι d, ∀ i,
      SameJetAt ℝ r (P.centers i) (fun x => flagPolynomialEval d P.cutoff x a) (g i) :=
  exists_flagPolynomialEval_sameJets P.budget P.centers P.injective_centers
    (P.smooth_cutoff.of_le (by simp)) P.active_centers g hg

/-- Multi-site jet evaluation is surjective onto all symmetric jet tuples. -/
theorem surjective_multiJetCLM (P : PolynomialJetRealizationPackage ι k r d) :
    Surjective P.multiJetCLM :=
  surjective_flagPolynomialJet P.budget P.centers P.injective_centers
    P.smooth_cutoff P.active_centers

/-- Derivative surjectivity of the multi-site jet evaluation map at every
coefficient vector. -/
theorem surjective_fderiv_multiJetCLM (P : PolynomialJetRealizationPackage ι k r d)
    (a : FlagPolynomialCoefficients ι d) :
    Surjective (fderiv ℝ P.multiJetCLM a) :=
  P.multiJetCLM.hasFDerivAt.fderiv.symm ▸ P.surjective_multiJetCLM

/-- When `1 ≤ r`, one coefficient vector simultaneously prescribes arbitrary
values `val i` and Fréchet derivatives `slope i` at all active centres. -/
theorem exists_prescribed_value_and_fderiv (P : PolynomialJetRealizationPackage ι k r d)
    (hr : 1 ≤ r) (val : Fin (k + 1) → ℝ) (slope : Fin (k + 1) → E →L[ℝ] ℝ) :
    ∃ a : FlagPolynomialCoefficients ι d, ∀ i,
      flagPolynomialEval d P.cutoff (P.centers i) a = val i ∧
      fderiv ℝ (fun x => flagPolynomialEval d P.cutoff x a) (P.centers i) = slope i := by
  let g (i : Fin (k + 1)) (x : E) : ℝ := val i + slope i (x - P.centers i)
  have hg (i : Fin (k + 1)) : ContDiffAt ℝ r (g i) (P.centers i) :=
    (contDiff_const.add ((slope i).contDiff.comp (contDiff_id.sub contDiff_const))).contDiffAt
  obtain ⟨a, ha⟩ := P.realizes_sameJets g hg
  refine ⟨a, fun i => ⟨?_, ?_⟩⟩
  · have h0 := (ha i).iteratedFDeriv_eq (Nat.zero_le r)
    have hv := congrArg (fun L : E [×0]→L[ℝ] ℝ => L 0) h0
    simpa [g, iteratedFDeriv_zero_apply] using hv
  · have h1 := (ha i).iteratedFDeriv_eq hr
    have hdg : fderiv ℝ (g i) (P.centers i) = slope i := by
      have hg_eq : g i = fun x => val i + slope i x - slope i (P.centers i) :=
        funext fun x => by simp [g, map_sub]; ring
      rw [hg_eq]
      exact (((slope i).hasFDerivAt.const_add (val i)).sub_const
        (slope i (P.centers i))).fderiv
    ext v
    have hv := congrArg (fun L : E [×1]→L[ℝ] ℝ => L (fun _ => v)) h1
    simpa [iteratedFDeriv_one_apply, hdg] using hv

end PolynomialJetRealizationPackage

end PolynomialEvalAlgebra

/-! #### 1.2 Reduced boundary height jets in squared coordinates (MM7 calculus) -/

/-- First derivative of a smooth squared-coordinate germ `u ↦ f (u ^ 2)`
vanishes at `0`. -/
theorem deriv_comp_sq_zero {f : ℝ → ℝ} (hf : ContDiffAt ℝ ∞ f 0) :
    deriv (fun u => f (u ^ 2)) 0 = 0 := by
  have hd : DifferentiableAt ℝ f ((0 : ℝ) ^ 2) := by
    simpa using hf.differentiableAt (by simp)
  have hcomp := hd.hasDerivAt.comp (h := fun u : ℝ => u ^ 2) (0 : ℝ) (hasDerivAt_pow 2 (0 : ℝ))
  simpa [Function.comp_def] using hcomp.deriv

/-- Exact third derivative of `u ↦ f (u ^ 2)` vanishes at `0` by symmetry of
the squared coordinate (`FlagReducedJets`). -/
theorem iteratedDeriv_three_comp_sq_zero {f : ℝ → ℝ} (hf : ContDiffAt ℝ ∞ f 0) :
    iteratedDeriv 3 (fun u => f (u ^ 2)) 0 = 0 := by
  have hdf : ContDiffAt ℝ ∞ (deriv f) 0 := hf.derivWithin (by simp)
  have hsq : Tendsto (fun u : ℝ => u ^ 2) (𝓝 0) (𝓝 0) := by
    have hc : Continuous (fun u : ℝ => u ^ 2) := by fun_prop
    simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto
  have hev : deriv (fun u => f (u ^ 2)) =ᶠ[𝓝 0] fun u => (2 * u) * deriv f (u ^ 2) := by
    have hd := (hf.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).eventually (by simp)
    exact (hsq.eventually hd).mono fun u hu => by
      simpa [Function.comp_def, mul_comm] using
        ((hu.differentiableAt (by simp)).hasDerivAt.comp (h := fun u : ℝ => u ^ 2) u
          (hasDerivAt_pow 2 u)).deriv
  have hg : ContDiffAt ℝ ∞ (fun u : ℝ => deriv f (u ^ 2)) 0 := by
    have hdf' : ContDiffAt ℝ ∞ (deriv f) ((0 : ℝ) ^ 2) := by simpa using hdf
    exact hdf'.comp (f := fun u : ℝ => u ^ 2) 0 (contDiffAt_id.pow 2)
  have hprod := iteratedDeriv_fun_mul (n := 2) (x := (0 : ℝ))
    (f := id) (g := fun u => 2 * deriv f (u ^ 2)) contDiffAt_id
    (contDiffAt_const.mul (hg.of_le (by simp)))
  rw [show (3 : ℕ) = 2 + 1 from rfl, iteratedDeriv_succ' (n := 2), hev.iteratedDeriv_eq 2]
  have he : (fun u : ℝ => (2 * u) * deriv f (u ^ 2)) =
      fun u => id u * (2 * deriv f (u ^ 2)) :=
    funext fun u => by dsimp only [id]; ring
  rw [he, hprod]
  norm_num [Finset.sum_range_succ, iteratedDeriv_id, iteratedDeriv_const_mul_field]
  have hd0 := deriv_comp_sq_zero hdf
  simp [hd0]

/-- Equivalent multiplicative form of the MM7 inward-derivative identity:
the fourth derivative of the signed height `u ↦ f (u ^ 2)` is twelve times
the second derivative of the reduced height `f`. -/
theorem iteratedDeriv_four_comp_sq_zero {f : ℝ → ℝ} (hf : ContDiffAt ℝ ∞ f 0) :
    iteratedDeriv 4 (fun u => f (u ^ 2)) 0 = 12 * iteratedDeriv 2 f 0 := by
  have h := iteratedDeriv_two_eq_four_comp_sq_div_twelve hf
  linarith

/-- Nonvanishing of the reduced linear slope is equivalent to nonvanishing of
the signed quadratic height jet. -/
theorem deriv_ne_zero_iff_iteratedDeriv_two_comp_sq {f : ℝ → ℝ}
    (hf : ContDiffAt ℝ ∞ f 0) :
    deriv f 0 ≠ 0 ↔ iteratedDeriv 2 (fun u => f (u ^ 2)) 0 ≠ 0 := by
  rw [iteratedDeriv_two_comp_sq_zero hf]
  simp

/-- Positivity of the reduced linear slope is equivalent to positivity of the
signed quadratic height jet. -/
theorem deriv_pos_iff_iteratedDeriv_two_comp_sq {f : ℝ → ℝ}
    (hf : ContDiffAt ℝ ∞ f 0) :
    0 < deriv f 0 ↔ 0 < iteratedDeriv 2 (fun u => f (u ^ 2)) 0 := by
  rw [iteratedDeriv_two_comp_sq_zero hf]
  constructor <;> intro h <;> linarith

/-- Nonvanishing of the reduced inward second derivative is equivalent to
nonvanishing of the signed fourth derivative. -/
theorem iteratedDeriv_two_ne_zero_iff_four_comp_sq {f : ℝ → ℝ}
    (hf : ContDiffAt ℝ ∞ f 0) :
    iteratedDeriv 2 f 0 ≠ 0 ↔ iteratedDeriv 4 (fun u => f (u ^ 2)) 0 ≠ 0 := by
  rw [iteratedDeriv_four_comp_sq_zero hf]
  simp

/-- Positivity of the reduced inward second derivative is equivalent to
positivity of the signed fourth derivative. -/
theorem iteratedDeriv_two_pos_iff_four_comp_sq {f : ℝ → ℝ}
    (hf : ContDiffAt ℝ ∞ f 0) :
    0 < iteratedDeriv 2 f 0 ↔ 0 < iteratedDeriv 4 (fun u => f (u ^ 2)) 0 := by
  rw [iteratedDeriv_four_comp_sq_zero hf]
  constructor <;> intro h <;> linarith

/-- Complete fourth-order reduced/signed jet comparison package at a horizontal
branch (`FlagReducedJets`). -/
structure ReducedSquaredJetPackage (f : ℝ → ℝ) : Prop where
  smooth : ContDiffAt ℝ ∞ f 0
  deriv_one_zero : deriv (fun u => f (u ^ 2)) 0 = 0
  deriv_two_eq : iteratedDeriv 2 (fun u => f (u ^ 2)) 0 = 2 * deriv f 0
  deriv_three_zero : iteratedDeriv 3 (fun u => f (u ^ 2)) 0 = 0
  deriv_four_eq : iteratedDeriv 4 (fun u => f (u ^ 2)) 0 = 12 * iteratedDeriv 2 f 0
  inward_eq : iteratedDeriv 2 f 0 = iteratedDeriv 4 (fun u => f (u ^ 2)) 0 / 12

/-- Every smooth germ at `0` carries its canonical `ReducedSquaredJetPackage`. -/
theorem reducedSquaredJetPackage_of_contDiffAt {f : ℝ → ℝ} (hf : ContDiffAt ℝ ∞ f 0) :
    ReducedSquaredJetPackage f :=
  ⟨hf, deriv_comp_sq_zero hf, iteratedDeriv_two_comp_sq_zero hf,
    iteratedDeriv_three_comp_sq_zero hf, iteratedDeriv_four_comp_sq_zero hf,
    iteratedDeriv_two_eq_four_comp_sq_div_twelve hf⟩

/-- Additivity of the squared-coordinate fourth derivative at `0`. -/
theorem iteratedDeriv_four_comp_sq_add {f g : ℝ → ℝ}
    (hf : ContDiffAt ℝ ∞ f 0) (hg : ContDiffAt ℝ ∞ g 0) :
    iteratedDeriv 4 (fun u => f (u ^ 2) + g (u ^ 2)) 0 =
      iteratedDeriv 4 (fun u => f (u ^ 2)) 0 + iteratedDeriv 4 (fun u => g (u ^ 2)) 0 := by
  have hfg : ContDiffAt ℝ ∞ (fun t => f t + g t) 0 := hf.add hg
  rw [iteratedDeriv_four_comp_sq_zero hfg, iteratedDeriv_four_comp_sq_zero hf,
    iteratedDeriv_four_comp_sq_zero hg]
  have hadd : iteratedDeriv 2 (fun t => f t + g t) 0 =
      iteratedDeriv 2 f 0 + iteratedDeriv 2 g 0 :=
    iteratedDeriv_add (hf.of_le (by simp)) (hg.of_le (by simp))
  rw [hadd]
  ring

/-- Scalar homogeneity of the squared-coordinate fourth derivative at `0`. -/
theorem iteratedDeriv_four_comp_sq_const_mul {f : ℝ → ℝ} (hf : ContDiffAt ℝ ∞ f 0) (c : ℝ) :
    iteratedDeriv 4 (fun u => c * f (u ^ 2)) 0 =
      c * iteratedDeriv 4 (fun u => f (u ^ 2)) 0 := by
  have hcf : ContDiffAt ℝ ∞ (fun t => c * f t) 0 := contDiffAt_const.mul hf
  rw [iteratedDeriv_four_comp_sq_zero hcf, iteratedDeriv_four_comp_sq_zero hf,
    iteratedDeriv_const_mul_field]
  ring

/-- Cross-leaf realization (`FlagPolynomialJets` × `FlagReducedJets`): on a
1D Euclidean line with active smooth cutoff at `0` and degree budget `2 ≤ d`,
one polynomial coefficient vector prescribes arbitrary reduced height value
`c₀`, linear slope `c₁`, and inward second derivative `c₂`, automatically
fixing the signed derivatives `(0, 2 * c₁, 0, 12 * c₂)` of `u ↦ g (u ^ 2)`. -/
theorem exists_polynomial_reduced_inward_jet {d : ℕ} (hd : 2 ≤ d)
    {b : EuclideanSpace ℝ (Fin 1) → ℝ} (hb : ContDiff ℝ ∞ b) (hb0 : b 0 ≠ 0)
    (c₀ c₁ c₂ : ℝ) :
    ∃ a : FlagPolynomialCoefficients (Fin 1) d,
      let f : ℝ → ℝ := fun t => flagPolynomialEval d b (WithLp.toLp 2 ![t]) a
      f 0 = c₀ ∧
      deriv f 0 = c₁ ∧
      iteratedDeriv 2 f 0 = c₂ ∧
      deriv (fun u => f (u ^ 2)) 0 = 0 ∧
      iteratedDeriv 2 (fun u => f (u ^ 2)) 0 = 2 * c₁ ∧
      iteratedDeriv 3 (fun u => f (u ^ 2)) 0 = 0 ∧
      iteratedDeriv 4 (fun u => f (u ^ 2)) 0 = 12 * c₂ := by
  let e1 : ℝ ≃L[ℝ] EuclideanSpace ℝ (Fin 1) :=
    (show ℝ ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 1) from
      { toFun := fun t => WithLp.toLp 2 ![t]
        invFun := fun x => x 0
        left_inv := fun _ => rfl
        right_inv := fun x => by ext i; fin_cases i; rfl
        map_add' := fun _ _ => by ext i; fin_cases i; rfl
        map_smul' := fun _ _ => by ext i; fin_cases i; rfl }).toContinuousLinearEquiv
  let q : EuclideanSpace ℝ (Fin 1) → ℝ := fun x =>
    c₀ + c₁ * (x 0) + (c₂ / 2) * (x 0) ^ 2
  have hq : ContDiff ℝ ∞ q := by
    have hcoord : ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 1) => x 0) := e1.symm.contDiff
    exact (contDiff_const.add (contDiff_const.mul hcoord)).add
      (contDiff_const.mul (hcoord.pow 2))
  obtain ⟨a, ha⟩ := exists_flagPolynomialEval_sameJets (k := 0) (r := 2) (d := d)
    (by simpa using hd) (fun _ : Fin 1 => (0 : EuclideanSpace ℝ (Fin 1)))
    (fun i j _ => (Fin.eq_zero i).trans (Fin.eq_zero j).symm)
    (hb.of_le (by simp)) (fun _ => hb0) (fun _ => q) (fun _ => (hq.of_le (by simp)).contDiffAt)
  let F := fun x => flagPolynomialEval d b x a
  let f : ℝ → ℝ := fun t => F (e1 t)
  have hF : ContDiff ℝ ∞ F := contDiff_flagPolynomialEval_apply d hb a
  have hf : ContDiff ℝ ∞ f := hF.comp e1.contDiff
  have h0e : e1 0 = 0 := map_zero e1
  have hsame : SameJetAt ℝ 2 0 f (q ∘ e1) :=
    (SameJetAt.refl (e1 : ℝ → EuclideanSpace ℝ (Fin 1)) 0).comp (h0e.symm ▸ ha 0)
      (e1.contDiff.of_le (by simp : (2 : ℕ∞ω) ≤ ∞)).contDiffAt
      (e1.contDiff.of_le (by simp : (2 : ℕ∞ω) ≤ ∞)).contDiffAt
      (hF.of_le (by simp : (2 : ℕ∞ω) ≤ ∞)).contDiffAt
      (hq.of_le (by simp : (2 : ℕ∞ω) ≤ ∞)).contDiffAt
  have hqe1 : q ∘ e1 = fun t : ℝ => c₀ + c₁ * t + (c₂ / 2) * t ^ 2 := rfl
  have hf0 : f 0 = c₀ := by
    have h0 := congrArg (fun L : ℝ [×0]→L[ℝ] ℝ => L 0) (hsame.iteratedFDeriv_eq (Nat.zero_le 2))
    simpa [hqe1, iteratedFDeriv_zero_apply] using h0
  have hf1 : deriv f 0 = c₁ := by
    have h1 := congrArg (fun L : ℝ [×1]→L[ℝ] ℝ => L (fun _ => 1))
      (hsame.iteratedFDeriv_eq (by decide : 1 ≤ 2))
    have hdg : deriv (q ∘ e1) 0 = c₁ := by
      have hd1 : HasDerivAt (fun t : ℝ => c₀ + c₁ * t + (c₂ / 2) * t ^ 2)
          (0 + c₁ * 1 + (c₂ / 2) * ((2 : ℕ) * (0 : ℝ) ^ (2 - 1))) 0 :=
        ((hasDerivAt_const (0 : ℝ) c₀).add ((hasDerivAt_id (0 : ℝ)).const_mul c₁)).add
          ((hasDerivAt_pow 2 (0 : ℝ)).const_mul (c₂ / 2))
      simpa [hqe1] using hd1.deriv
    have hEq : iteratedDeriv 1 f 0 = iteratedDeriv 1 (q ∘ e1) 0 := by
      simpa [iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod] using h1
    simpa [iteratedDeriv_one] using hEq.trans (by simpa [iteratedDeriv_one] using hdg)
  have hf2 : iteratedDeriv 2 f 0 = c₂ := by
    have h2 := congrArg (fun L : ℝ [×2]→L[ℝ] ℝ => L (fun _ => 1))
      (hsame.iteratedFDeriv_eq le_rfl)
    have hEq : iteratedDeriv 2 f 0 = iteratedDeriv 2 (q ∘ e1) 0 := by
      simpa [iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod] using h2
    have hd2 : iteratedDeriv 2 (q ∘ e1) 0 = c₂ := by
      have hderiv : deriv (q ∘ e1) = fun t : ℝ => c₁ + c₂ * t := by
        funext t
        have hd1 : HasDerivAt (fun s : ℝ => c₀ + c₁ * s + (c₂ / 2) * s ^ 2)
            (0 + c₁ * 1 + (c₂ / 2) * ((2 : ℕ) * t ^ (2 - 1))) t :=
          ((hasDerivAt_const t c₀).add ((hasDerivAt_id t).const_mul c₁)).add
            ((hasDerivAt_pow 2 t).const_mul (c₂ / 2))
        have hval := hd1.deriv
        have hsimp : (0 : ℝ) + c₁ * 1 + c₂ / 2 * ((2 : ℕ) * t ^ (2 - 1)) = c₁ + c₂ * t := by
          norm_num; ring
        exact hval.trans hsimp
      rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ', iteratedDeriv_one, hderiv]
      have hd2' : HasDerivAt (fun t : ℝ => c₁ + c₂ * t) (0 + c₂ * 1) 0 :=
        (hasDerivAt_const (0 : ℝ) c₁).add ((hasDerivAt_id (0 : ℝ)).const_mul c₂)
      simp [hd2'.deriv]
    exact hEq.trans hd2
  have hpkg := reducedSquaredJetPackage_of_contDiffAt hf.contDiffAt
  exact ⟨a, hf0, hf1, hf2, hpkg.deriv_one_zero, hpkg.deriv_two_eq.trans (by rw [hf1]),
    hpkg.deriv_three_zero, hpkg.deriv_four_eq.trans (by rw [hf2])⟩

/-! #### 1.3 Supported multijet perturbations, uniform budgets & relative diffeomorphisms -/

section SupportedMultijetAlgebra

variable {E V ι : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]

/-- The coefficient-to-jet map of any `SupportedFlagJets` is literally `id`. -/
theorem supportedFlagJets_jetMap_eq_id {r : ℕ} {z : ι → E} {U : Set E}
    (F : SupportedFlagJets (V := V) r z U) :
    F.jetMap = id :=
  funext fun b => funext fun i => Subtype.ext (funext fun k => F.interpolate b i k)

/-- Consequently `F.jetMap` is bijective. -/
theorem supportedFlagJets_jetMap_bijective {r : ℕ} {z : ι → E} {U : Set E}
    (F : SupportedFlagJets (V := V) r z U) :
    Bijective F.jetMap := by
  rw [supportedFlagJets_jetMap_eq_id]
  exact bijective_id

/-- The Fréchet derivative of `F.jetMap` at every coefficient vector is the
identity continuous linear map. -/
theorem supportedFlagJets_fderiv_jetMap_eq_id {r : ℕ} {z : ι → E} {U : Set E}
    (F : SupportedFlagJets (V := V) r z U) (a : FlagJetCoefficients E V ι r) :
    fderiv ℝ F.jetMap a = ContinuousLinearMap.id ℝ _ := by
  rw [supportedFlagJets_jetMap_eq_id]
  exact (hasFDerivAt_id a).fderiv

/-- Outside the permitted region `U`, every displacement in `F` vanishes. -/
theorem supportedFlagJets_family_eq_zero_of_notMem {r : ℕ} {z : ι → E} {U : Set E}
    (F : SupportedFlagJets (V := V) r z U) {x : E} (hx : x ∉ U)
    (a : FlagJetCoefficients E V ι r) :
    F.family x a = 0 :=
  image_eq_zero_of_notMem_tsupport (f := fun y => F.family y a)
    (fun h => hx (F.support_displacement a h))

/-- Enlarging the permitted support region preserves `SupportedFlagJets`. -/
def supportedFlagJetsRetarget {r : ℕ} {z : ι → E} {U U' : Set E}
    (F : SupportedFlagJets (V := V) r z U) (hsub : U ⊆ U') :
    SupportedFlagJets (V := V) r z U' :=
  ⟨F.family, F.smooth, F.compact, F.support.trans hsub, F.interpolate⟩

/-- Complete relative multijet perturbation suite over a space-time tube
`Ioo 0 1 ×ˢ U`, bundling exact interpolation, `C^r` and Lipschitz norm budgets,
open parameter end collars around `0` and `1`, and slice diffeomorphism
realizability (`FlagMultijetPerturbation`). -/
structure SupportedMultijetSuite (V ι : Type*)
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V] [Fintype ι]
    (r : ℕ) (z : ι → ℝ × V) (U : Set V) where
  /-- Underlying compactly supported interpolating displacement family. -/
  jets : SupportedFlagJets (V := V) r z (Ioo (0 : ℝ) 1 ×ˢ U)
  /-- Uniform `C^r` coefficient-to-derivative norm constant. -/
  crBound : ℝ
  crBound_nonneg : 0 ≤ crBound
  cr_estimate : ∀ (a : FlagJetCoefficients (ℝ × V) V ι r) (k : ℕ), k ≤ r → ∀ x,
    ‖iteratedFDeriv ℝ k (fun y => jets.family y a) x‖ ≤ crBound * ‖a‖
  /-- Uniform coefficient-to-Lipschitz constant. -/
  lipBound : ℝ≥0
  lip_estimate : ∀ a : FlagJetCoefficients (ℝ × V) V ι r,
    LipschitzWith (‖a‖₊ * lipBound) (fun x => jets.family x a)
  /-- Common open parameter end collar containing `0` and `1`. -/
  endCollar : Set ℝ
  endCollar_open : IsOpen endCollar
  zero_mem_endCollar : (0 : ℝ) ∈ endCollar
  one_mem_endCollar : (1 : ℝ) ∈ endCollar
  vanishes_on_endCollar : ∀ s ∈ endCollar, ∀ y a, jets.family (s, y) a = 0

namespace SupportedMultijetSuite

variable [CompleteSpace V]

/-- Construct a `SupportedMultijetSuite` from any `SupportedFlagJets` supported
in `Ioo 0 1 ×ˢ U`. -/
theorem exists_of_jets {r : ℕ} {z : ι → ℝ × V} {U : Set V}
    (F : SupportedFlagJets (V := V) r z (Ioo (0 : ℝ) 1 ×ˢ U)) :
    Nonempty (SupportedMultijetSuite V ι r z U) := by
  obtain ⟨C, hC, hCr⟩ := F.exists_Cr_bound
  obtain ⟨L, hL⟩ := F.exists_lipschitz_bound
  obtain ⟨T, hTo, h0, h1, hT⟩ := F.exists_parameter_end_collars
  exact ⟨⟨F, C, hC, hCr, L, hL, T, hTo, h0, h1, hT⟩⟩

/-- Construct a `SupportedMultijetSuite` directly from distinct active centres
in the open space-time tube `Ioo 0 1 ×ˢ U`. -/
theorem exists_of_injective [FiniteDimensional ℝ V] {r : ℕ} {z : ι → ℝ × V}
    (hz : Injective z) {U : Set V} (hU : IsOpen U)
    (hmem : ∀ i, z i ∈ Ioo (0 : ℝ) 1 ×ˢ U) :
    Nonempty (SupportedMultijetSuite V ι r z U) := by
  obtain ⟨F⟩ := exists_supportedFlagJets_of_injective (V := V) r z hz
    (isOpen_Ioo.prod hU) hmem
  exact exists_of_jets F

/-- On a neighbourhood of `0` in coefficient space, every coefficient vector
yields an actual smooth slice diffeomorphism `Φ` satisfying the `C^r` bound
`< ε`, fixing `s ∉ (0, 1)`, `y ∉ U`, and the entire open end collar
`endCollar`. -/
theorem eventually_small_diffeomorphism {r : ℕ} {z : ι → ℝ × V} {U : Set V}
    (S : SupportedMultijetSuite V ι r z U) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    ∀ᶠ a : FlagJetCoefficients (ℝ × V) V ι r in 𝓝 0,
      ‖a‖ < δ ∧
      (∀ k ≤ r, ∀ x, ‖iteratedFDeriv ℝ k (fun y => S.jets.family y a) x‖ < ε) ∧
      ∃ Φ : ℝ → V ≃ₘ^∞⟮𝓘(ℝ, V), 𝓘(ℝ, V)⟯ V,
        (∀ s y, Φ s y = y + S.jets.family (s, y) a) ∧
        (∀ s y, s ∉ Ioo (0 : ℝ) 1 ∨ y ∉ U → Φ s y = y) ∧
        (∀ s ∈ S.endCollar, ∀ y, Φ s y = y) ∧
        ContDiff ℝ ∞ (fun q : ℝ × V => Φ q.1 q.2) := by
  have hball : ∀ᶠ a : FlagJetCoefficients (ℝ × V) V ι r in 𝓝 0, ‖a‖ < δ :=
    Metric.ball_mem_nhds 0 hδ |> Filter.mem_of_superset <| fun a ha => by
      simpa [Metric.mem_ball, dist_zero_right] using ha
  filter_upwards [hball, S.jets.eventually_relative_diffeomorphisms hε] with a haδ ⟨hCr, Φ, hΦ,
    hfix, hsm⟩
  exact ⟨haδ, hCr, Φ, hΦ, hfix,
    fun s hs y => (hΦ s y).trans (by simp [S.vanishes_on_endCollar s hs y a]), hsm⟩

/-- Scaling any desired jet direction `a₀` by a sufficiently small positive
factor `t > 0` produces a genuinely non-zero (when `a₀ ≠ 0`) small relative
diffeomorphism prescribing `t • a₀` on all active centres and fixing the
exterior and end collars. -/
theorem exists_scaled_direction_diffeomorphism {r : ℕ} {z : ι → ℝ × V} {U : Set V}
    (S : SupportedMultijetSuite V ι r z U) (a₀ : FlagJetCoefficients (ℝ × V) V ι r)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ t : ℝ, 0 < t ∧
      ‖t • a₀‖ < δ ∧
      (∀ k ≤ r, ∀ x, ‖iteratedFDeriv ℝ k (fun y => S.jets.family y (t • a₀)) x‖ < ε) ∧
      (∀ i (k : Fin (r + 1)),
        iteratedFDeriv ℝ k.val (fun y => S.jets.family y (t • a₀)) (z i) =
          ((t • a₀) i).val k) ∧
      ∃ Φ : ℝ → V ≃ₘ^∞⟮𝓘(ℝ, V), 𝓘(ℝ, V)⟯ V,
        (∀ s y, Φ s y = y + S.jets.family (s, y) (t • a₀)) ∧
        (∀ s y, s ∉ Ioo (0 : ℝ) 1 ∨ y ∉ U → Φ s y = y) ∧
        (∀ s ∈ S.endCollar, ∀ y, Φ s y = y) ∧
        ContDiff ℝ ∞ (fun q : ℝ × V => Φ q.1 q.2) := by
  have htend : Tendsto (fun t : ℝ => t • a₀) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous (fun t : ℝ => t • a₀) := continuous_id.smul continuous_const
    have ht0 : Tendsto (fun t : ℝ => t • a₀) (𝓝 0) (𝓝 ((0 : ℝ) • a₀)) :=
      (hc.continuousAt (x := (0 : ℝ))).tendsto
    rw [zero_smul] at ht0
    exact ht0.mono_left nhdsWithin_le_nhds
  have hev := htend.eventually (S.eventually_small_diffeomorphism hε hδ)
  have hpos : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  obtain ⟨t, htpos, hprop⟩ := (hpos.and hev).exists
  exact ⟨t, htpos, hprop.1, hprop.2.1, fun i k => S.jets.interpolate (t • a₀) i k, hprop.2.2⟩

end SupportedMultijetSuite

end SupportedMultijetAlgebra

/-! #### 1.4 Immersed track retractions, projected source jets & joint incidence rank -/

section PullbackSubmersion

variable {X E V W ι : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  [Fintype ι]

/-- Smooth local left inverse (retraction germ) for an immersed track `e : X → E`
at a point `p : X` (`FlagJetPullback`). -/
structure ImmersedTrackRetraction (e : X → E) (p : X) where
  /-- Smooth local left inverse germ at `e p`. -/
  retract : E → X
  smooth_retract : ContDiffAt ℝ ∞ retract (e p)
  left_inv_eventually : (retract ∘ e) =ᶠ[𝓝 p] id

namespace ImmersedTrackRetraction

/-- Every smooth finite-dimensional immersion at `p` admits an
`ImmersedTrackRetraction`. -/
theorem exists_of_immersion [FiniteDimensional ℝ X] [FiniteDimensional ℝ E]
    {e : X → E} {p : X} (he : ContDiffAt ℝ ∞ e p)
    (hinj : Injective (fderiv ℝ e p)) :
    Nonempty (ImmersedTrackRetraction e p) := by
  obtain ⟨ρ, hρ, hret⟩ := exists_smooth_local_leftInverse he hinj
  exact ⟨⟨ρ, hρ, hret⟩⟩

/-- Pointwise left-inverse identity `ρ (e p) = p`. -/
theorem retract_apply_self {e : X → E} {p : X} (R : ImmersedTrackRetraction e p) :
    R.retract (e p) = p :=
  R.left_inv_eventually.self_of_nhds

/-- On derivatives, `fderiv ρ (e p)` is a left inverse to `fderiv e p`. -/
theorem fderiv_comp_eq_id {e : X → E} {p : X} (he : ContDiffAt ℝ ∞ e p)
    (R : ImmersedTrackRetraction e p) :
    (fderiv ℝ R.retract (e p)).comp (fderiv ℝ e p) = ContinuousLinearMap.id ℝ X := by
  have hd : HasFDerivAt (R.retract ∘ e)
      ((fderiv ℝ R.retract (e p)).comp (fderiv ℝ e p)) p :=
    (R.smooth_retract.differentiableAt (by simp)).hasFDerivAt.comp p
      (he.differentiableAt (by simp)).hasFDerivAt
  calc
    (fderiv ℝ R.retract (e p)).comp (fderiv ℝ e p)
        = fderiv ℝ (R.retract ∘ e) p := hd.fderiv.symm
    _ = fderiv ℝ id p := R.left_inv_eventually.fderiv_eq
    _ = ContinuousLinearMap.id ℝ X := (hasFDerivAt_id p).fderiv

/-- In particular, `fderiv ℝ R.retract (e p)` is surjective. -/
theorem surjective_fderiv_retract {e : X → E} {p : X} (he : ContDiffAt ℝ ∞ e p)
    (R : ImmersedTrackRetraction e p) :
    Surjective (fderiv ℝ R.retract (e p)) := fun v =>
  ⟨fderiv ℝ e p v, by
    simpa using congrArg (fun L : X →L[ℝ] X => L v) (R.fderiv_comp_eq_id he)⟩

/-- Functoriality: composing two smooth local retractions gives a smooth local
retraction for the composite track `e₂ ∘ e₁`. -/
def comp {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {e₁ : X → Y} {e₂ : Y → E} {p : X} (he₁ : ContDiffAt ℝ ∞ e₁ p)
    (R₁ : ImmersedTrackRetraction e₁ p) (R₂ : ImmersedTrackRetraction e₂ (e₁ p)) :
    ImmersedTrackRetraction (e₂ ∘ e₁) p where
  retract := R₁.retract ∘ R₂.retract
  smooth_retract := by
    have hρ₂ : R₂.retract (e₂ (e₁ p)) = e₁ p := R₂.retract_apply_self
    exact (hρ₂.symm ▸ R₁.smooth_retract).comp (e₂ (e₁ p)) R₂.smooth_retract
  left_inv_eventually := by
    have hpull := (he₁.continuousAt.eventually R₂.left_inv_eventually)
    filter_upwards [hpull, R₁.left_inv_eventually] with x hx₂ hx₁
    change R₂.retract (e₂ (e₁ x)) = e₁ x at hx₂
    change R₁.retract (R₂.retract (e₂ (e₁ x))) = x
    rw [hx₂]
    exact hx₁

end ImmersedTrackRetraction

/-- Unified package bundling a `SupportedFlagJets` family on immersed tracks
together with its continuous linear projected-source-jet submersion
(`FlagMultijetPerturbation` × `FlagJetPullback`). -/
structure ProjectedSourceJetPackage (r : ℕ) (e : ι → X → E) (p : ι → X)
    (U : Set E) (π : V →L[ℝ] W) where
  /-- Supported ambient multijet displacement family at the track centres. -/
  jets : SupportedFlagJets (V := V) r (fun i => e i (p i)) U
  /-- Continuous linear coefficient-to-projected-source-jet submersion. -/
  submersion : FlagJetCoefficients E V ι r →L[ℝ] FlagJetCoefficients X W ι r
  surjective_fderiv : ∀ a, Surjective (fderiv ℝ submersion a)
  derivatives : ∀ a i (k : Fin (r + 1)), (submersion a i).val k =
    iteratedFDeriv ℝ k.val (fun x => π (jets.family (e i x) a)) (p i)

namespace ProjectedSourceJetPackage

/-- Surjectivity of the linear submersion itself follows from derivative
surjectivity at `0`. -/
theorem surjective_submersion {r : ℕ} {e : ι → X → E} {p : ι → X} {U : Set E}
    {π : V →L[ℝ] W} (P : ProjectedSourceJetPackage r e p U π) :
    Surjective P.submersion :=
  P.submersion.hasFDerivAt.fderiv ▸ P.surjective_fderiv 0

/-- Construct a `ProjectedSourceJetPackage` from any `SupportedFlagJets` on
immersed tracks and any surjective linear projection `π`. -/
theorem exists_of_supportedJets
    [FiniteDimensional ℝ X] [FiniteDimensional ℝ E] [FiniteDimensional ℝ W]
    {r : ℕ} {e : ι → X → E} {p : ι → X} {U : Set E}
    (F : SupportedFlagJets (V := V) r (fun i => e i (p i)) U)
    (he : ∀ i, ContDiffAt ℝ ∞ (e i) (p i))
    (hinj : ∀ i, Injective (fderiv ℝ (e i) (p i)))
    (π : V →L[ℝ] W) (hπ : Surjective π) :
    Nonempty (ProjectedSourceJetPackage r e p U π) := by
  obtain ⟨J, hJs, hJ⟩ := F.exists_projectedSourceJetSubmersion he hinj π hπ
  exact ⟨⟨F, J, hJs, hJ⟩⟩

/-- Construct a `ProjectedSourceJetPackage` purely from distinct ambient centres
in an open region `U`, without pre-building a `SupportedFlagJets` family. -/
theorem exists_of_injective_tracks
    [FiniteDimensional ℝ X] [FiniteDimensional ℝ E] [FiniteDimensional ℝ W]
    {r : ℕ} {e : ι → X → E} {p : ι → X} {U : Set E}
    (hU : IsOpen U) (hmem : ∀ i, e i (p i) ∈ U)
    (hsep : Injective (fun i => e i (p i)))
    (he : ∀ i, ContDiffAt ℝ ∞ (e i) (p i))
    (hinj : ∀ i, Injective (fderiv ℝ (e i) (p i)))
    (π : V →L[ℝ] W) (hπ : Surjective π) :
    Nonempty (ProjectedSourceJetPackage r e p U π) := by
  obtain ⟨F⟩ := exists_supportedFlagJets_of_injective (V := V) r (fun i => e i (p i))
    hsep hU hmem
  exact exists_of_supportedJets F he hinj π hπ

end ProjectedSourceJetPackage

/-- Joint order-1 incidence-and-height submersion package for `k + 1` distinct
immersed tracks, combining `SupportedFlagJets`, `ProjectedSourceJetPackage`,
and `surjective_fderiv_projectedIncidenceHeight` (`FlagJetPullback`). -/
structure JointIncidenceHeightPackage {k : ℕ} (e : Fin (k + 1) → X → E)
    (p : Fin (k + 1) → X) (U : Set E) (π : V →L[ℝ] W) (height : W →L[ℝ] ℝ)
    (base : Fin (k + 1) → X → W) where
  /-- Order-1 projected source-jet submersion package. -/
  sourceJets : ProjectedSourceJetPackage 1 e p U π
  surjective_incidence_height : ∀ a : FlagJetCoefficients E V (Fin (k + 1)) 1,
    let displaced b i x := base i x + π (sourceJets.jets.family (e i x) b)
    Surjective (fderiv ℝ (fun b =>
      ((fun i : Fin k => displaced b i.succ (p i.succ) - displaced b 0 (p 0)),
        fun i : Fin (k + 1) => fderiv ℝ (fun x => height (displaced b i x)) (p i))) a)

/-- Existence of a `JointIncidenceHeightPackage` from distinct immersed tracks
in an open set `U`. -/
theorem JointIncidenceHeightPackage.exists_of_injective_tracks
    [FiniteDimensional ℝ X] [FiniteDimensional ℝ E] [FiniteDimensional ℝ W]
    {k : ℕ} {e : Fin (k + 1) → X → E} {p : Fin (k + 1) → X} {U : Set E}
    (hU : IsOpen U) (hmem : ∀ i, e i (p i) ∈ U)
    (hsep : Injective (fun i => e i (p i)))
    (he : ∀ i, ContDiffAt ℝ ∞ (e i) (p i))
    (hinj : ∀ i, Injective (fderiv ℝ (e i) (p i)))
    (π : V →L[ℝ] W) (hπ : Surjective π)
    (height : W →L[ℝ] ℝ) (hheight : Surjective height)
    (base : Fin (k + 1) → X → W) (hbase : ∀ i, DifferentiableAt ℝ (base i) (p i)) :
    Nonempty (JointIncidenceHeightPackage e p U π height base) := by
  obtain ⟨P⟩ := ProjectedSourceJetPackage.exists_of_injective_tracks
    hU hmem hsep he hinj π hπ
  exact ⟨⟨P, fun a => P.jets.surjective_fderiv_projectedIncidenceHeight
    he hinj π hπ height hheight base hbase a⟩⟩

end PullbackSubmersion

/-- Section 1 Synthesis Theorem: unifies `FlagPolynomialJets`, `FlagReducedJets`,
`FlagMultijetPerturbation`, and `FlagJetPullback` by constructing simultaneously
a polynomial jet realization package, a reduced squared-coordinate jet package,
a supported multijet diffeomorphism suite, and a joint incidence–height
pullback submersion package. -/
theorem section1_jet_interpolation_pullback_synthesis
    {ι X V W : Type*} [Fintype ι]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [CompleteSpace V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    {k r d : ℕ} (hd : flagPolynomialDegreeBudget k r ≤ d)
    {b : EuclideanSpace ℝ ι → ℝ} (hb : ContDiff ℝ ∞ b)
    (z : Fin (k + 1) → EuclideanSpace ℝ ι) (hz : Injective z) (hbz : ∀ i, b (z i) ≠ 0)
    {f : ℝ → ℝ} (hf : ContDiffAt ℝ ∞ f 0)
    {e : Fin (k + 1) → X → ℝ × V} {p : Fin (k + 1) → X} {U : Set V} (hU : IsOpen U)
    (hmem : ∀ i, e i (p i) ∈ Ioo (0 : ℝ) 1 ×ˢ U)
    (hsep : Injective (fun i => e i (p i)))
    (he : ∀ i, ContDiffAt ℝ ∞ (e i) (p i))
    (hinj : ∀ i, Injective (fderiv ℝ (e i) (p i)))
    (π : V →L[ℝ] W) (hπ : Surjective π)
    (height : W →L[ℝ] ℝ) (hheight : Surjective height)
    (base : Fin (k + 1) → X → W) (hbase : ∀ i, DifferentiableAt ℝ (base i) (p i)) :
    Nonempty (PolynomialJetRealizationPackage ι k r d) ∧
    ReducedSquaredJetPackage f ∧
    Nonempty (SupportedMultijetSuite V (Fin (k + 1)) r (fun i => e i (p i)) U) ∧
    Nonempty (JointIncidenceHeightPackage e p (Ioo (0 : ℝ) 1 ×ˢ U) π height base) :=
  ⟨⟨PolynomialJetRealizationPackage.ofBudget hb z hz hbz hd⟩,
    reducedSquaredJetPackage_of_contDiffAt hf,
    SupportedMultijetSuite.exists_of_injective hsep hU hmem,
    JointIncidenceHeightPackage.exists_of_injective_tracks
      (isOpen_Ioo.prod hU) hmem hsep he hinj π hπ height hheight base hbase⟩

end JetInterpolationPullback

/-! ### Section 2: Parametric, Source-Jet & Atlas Transversality and Relative Flag Families -/

section TransversalityRelativeFamily

/-! #### 2.1 Configuration-jet submersions & countable parametric regularity -/

section ConfigurationJets

variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

/-- Component readout of `flagConfigurationJets` at active site `i` and
displacement component `j`. -/
@[simp] theorem flagConfigurationJets_apply {k m : ℕ} (r d : ℕ) (b : E → ℝ)
    (z : Fin k → E) (a : Fin m → FlagPolynomialCoefficients ι d) (i : Fin k) (j : Fin m) :
    flagConfigurationJets r d b z a i j = flagPolynomialJet r d b (z i) (a j) :=
  rfl

/-- All derivatives read off from `flagConfigurationJets` agree with the
iterated Fréchet derivatives of the corresponding supported polynomial
displacement component (`FlagPolynomialJets` × `FlagPolynomialTransversality`). -/
theorem flagConfigurationJets_derivatives {k m : ℕ} (r d : ℕ) {b : E → ℝ}
    (hb : ContDiff ℝ ∞ b) (z : Fin k → E)
    (a : Fin m → FlagPolynomialCoefficients ι d) (i : Fin k) (j : Fin m) :
    SymmetricJet.toJets ℝ E ℝ r (flagConfigurationJets r d b z a i j) =
      fun n : Fin (r + 1) =>
        iteratedFDeriv ℝ n.val (fun y => flagPolynomialEval d b y (a j)) (z i) :=
  flagPolynomialJet_derivatives r d hb (z i) (a j)

/-- Whenever site `z i` lies outside `tsupport b`, the `i`-th row of
`flagConfigurationJets` vanishes for every coefficient array. -/
theorem flagConfigurationJets_row_eq_zero_of_notMem_tsupport {k m : ℕ} (r d : ℕ)
    {b : E → ℝ} (hb : ContDiff ℝ ∞ b) (z : Fin k → E)
    (a : Fin m → FlagPolynomialCoefficients ι d) {i : Fin k} (hi : z i ∉ tsupport b)
    (j : Fin m) :
    flagConfigurationJets r d b z a i j = 0 := by
  change flagPolynomialJet r d b (z i) (a j) = 0
  rw [flagPolynomialJet_eq_zero_of_notMem_tsupport r d hb hi]
  rfl

/-- Derivative surjectivity of `flagConfigurationJets` at every coefficient array
when the degree budget suffices on distinct active centres. -/
theorem surjective_fderiv_flagConfigurationJets {k r d m : ℕ}
    (hd : flagPolynomialDegreeBudget k r ≤ d) {b : E → ℝ} (hb : ContDiff ℝ ∞ b)
    (z : Fin (k + 1) → E) (hz : Injective z) (hbz : ∀ i, b (z i) ≠ 0)
    (a : Fin m → FlagPolynomialCoefficients ι d) :
    Surjective (fderiv ℝ (flagConfigurationJets (m := m) r d b z) a) :=
  (flagConfigurationJets r d b z).hasFDerivAt.fderiv.symm ▸
    surjective_flagConfigurationJets hd hb z hz hbz

/-- Countable intersection version of `ae_regular_flagJetEquation`: a countable
family of regular configuration-jet equations on possibly varying dimensions
and codimensions is simultaneously regular for almost every common polynomial
coefficient array (`FlagPolynomialTransversality`). -/
theorem ae_regular_flagJetEquation_countable {I : Type*} [Countable I] {r d m : ℕ}
    {b : E → ℝ} (hb : ContDiff ℝ ∞ b)
    (k : I → ℕ) (hd : ∀ i, flagPolynomialDegreeBudget (k i) r ≤ d)
    (X Y : I → Type*)
    [∀ i, NormedAddCommGroup (X i)] [∀ i, NormedSpace ℝ (X i)] [∀ i, FiniteDimensional ℝ (X i)]
    [∀ i, NormedAddCommGroup (Y i)] [∀ i, NormedSpace ℝ (Y i)] [∀ i, FiniteDimensional ℝ (Y i)]
    (z : ∀ i, X i → Fin (k i + 1) → E)
    (R : ∀ i, X i × (Fin (k i + 1) → Fin m → SymmetricJet ℝ E ℝ r) → Y i)
    (U : ∀ i, Set (X i × (Fin m → FlagPolynomialCoefficients ι d)))
    (hz : ∀ i, ∀ p ∈ U i, ∀ l, ContDiffAt ℝ ∞ (z i · l) p.1)
    (hsep : ∀ i, ∀ p ∈ U i, Injective (z i p.1))
    (hbz : ∀ i, ∀ p ∈ U i, ∀ l, b (z i p.1 l) ≠ 0)
    (hR : ∀ i, ∀ p ∈ U i,
      let w := (p.1, flagConfigurationJets r d b (z i p.1) p.2)
      R i w = 0 → ContDiffAt ℝ ∞ (R i) w ∧ Surjective (fderiv ℝ (R i) w)) :
    ∀ᵐ a ∂Measure.addHaar, ∀ i,
      IsRegularParameterOn
        (fun p => R i (p.1, flagConfigurationJets r d b (z i p.1) p.2)) (U i) 0 a :=
  ae_all_iff.mpr fun i =>
    ae_regular_flagJetEquation (hd i) hb (z i) (R i) (U i)
      (hz i) (hsep i) (hbz i) (hR i)

/-- Bundled small relative polynomial motion satisfying a countable collection of
full-measure coefficient tests (`FlagPolynomialTransversality`). -/
structure SmallRelativeMotionPackage {V I : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [CompleteSpace V] (d m : ℕ) (e : (ℝ × V) ≃L[ℝ] E)
    (v : Fin m → V) (b : E → ℝ) (U : Set V)
    (tests : I → Set (Fin m → FlagPolynomialCoefficients ι d)) (ε : ℝ) where
  /-- Selected polynomial coefficient array satisfying all tests. -/
  coeff : Fin m → FlagPolynomialCoefficients ι d
  satisfies_tests : ∀ i, coeff ∈ tests i
  support_subset : tsupport (fun q : ℝ × V => ∑ j, flagPolynomialEval d b (e q) (coeff j) • v j)
    ⊆ tsupport (b ∘ e)
  small_C5 : ∀ k ≤ 5, ∀ q : ℝ × V,
    ‖iteratedFDeriv ℝ k (fun r : ℝ × V => ∑ j, flagPolynomialEval d b (e r) (coeff j) • v j) q‖ <
      ε
  /-- Smooth family of ambient slice diffeomorphisms. -/
  diffeo : ℝ → V ≃ₘ^∞⟮𝓘(ℝ, V), 𝓘(ℝ, V)⟯ V
  diffeo_apply : ∀ s y, diffeo s y =
    y + ∑ j, flagPolynomialEval d b (e (s, y)) (coeff j) • v j
  diffeo_fixed : ∀ s y, s ∉ Ioo (0 : ℝ) 1 ∨ y ∉ U → diffeo s y = y
  smooth_diffeo : ContDiff ℝ ∞ (fun q : ℝ × V => diffeo q.1 q.2)

/-- Every countable family of full-measure coefficient tests admits a
`SmallRelativeMotionPackage` for any positive `C^5` margin `ε`. -/
theorem SmallRelativeMotionPackage.exists_of_ae {V I : Type*} [Countable I]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V] {d m : ℕ}
    (e : (ℝ × V) ≃L[ℝ] E) (v : Fin m → V) {b : E → ℝ} (hb : ContDiff ℝ ∞ b)
    (hc : HasCompactSupport (b ∘ e)) {U : Set V}
    (hU : tsupport (b ∘ e) ⊆ Ioo (0 : ℝ) 1 ×ˢ U)
    (tests : I → Set (Fin m → FlagPolynomialCoefficients ι d))
    (h : ∀ i, ∀ᵐ a ∂Measure.addHaar, a ∈ tests i) {ε : ℝ} (hε : 0 < ε) :
    Nonempty (SmallRelativeMotionPackage d m e v b U tests ε) := by
  obtain ⟨a, ha, hsupp, hsmall, Φ, hΦ, hfix, hsm⟩ :=
    exists_small_relative_flagPolynomial e v hb hc hU tests h hε
  exact ⟨⟨a, ha, hsupp, hsmall, Φ, hΦ, hfix, hsm⟩⟩

end ConfigurationJets

/-! #### 2.2 Immersed source-jet pullbacks & countable Morse perturbation suites -/

section SourceJetTransversality

variable {ι S : Type*} [Fintype ι]
  [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
local notation "E" => EuclideanSpace ℝ ι

omit [FiniteDimensional ℝ S] in
/-- Component readout of `flagSourcePullback` at site `i` and displacement
component `j`. -/
@[simp] theorem flagSourcePullback_apply {k m : ℕ} (r : ℕ) (e : Fin k → S → E)
    (p : Fin k → S) (J : Fin k → Fin m → SymmetricJet ℝ E ℝ r) (i : Fin k) (j : Fin m) :
    flagSourcePullback r e p J i j =
      symmetricJetCoordChange r (e i) (fun _ => ContinuousLinearMap.id ℝ ℝ) (p i) (J i j) :=
  rfl

/-- Simultaneous surjectivity of `flagSourcePullback` across all `k` immersed
tracks and all `m` displacement components (`FlagSourceJetTransversality`). -/
theorem surjective_flagSourcePullback {k m : ℕ} (r : ℕ) (e : Fin k → S → E)
    (p : Fin k → S) (he : ∀ i, ContDiffAt ℝ ∞ (e i) (p i))
    (hinj : ∀ i, Injective (fderiv ℝ (e i) (p i))) :
    Surjective (flagSourcePullback (m := m) r e p) := by
  intro T
  choose lift hlift using fun i j =>
    surjective_immersedFlagJetPullback r (he i) (hinj i) (T i j)
  exact ⟨lift, funext fun i => funext fun j => hlift i j⟩

/-- End-to-end linear surjectivity from the fixed polynomial coefficient space
onto all pulled-back order-`r` source jets on `k + 1` distinct active immersed
tracks (`FlagPolynomialJets` × `FlagPolynomialTransversality` ×
`FlagSourceJetTransversality`). -/
theorem surjective_flagSourcePullback_comp_configurationJets {k m r d : ℕ}
    (hd : flagPolynomialDegreeBudget k r ≤ d) {b : E → ℝ} (hb : ContDiff ℝ ∞ b)
    (e : Fin (k + 1) → S → E) (p : Fin (k + 1) → S)
    (he : ∀ i, ContDiffAt ℝ ∞ (e i) (p i))
    (hinj : ∀ i, Injective (fderiv ℝ (e i) (p i)))
    (hsep : Injective (fun i => e i (p i)))
    (hbz : ∀ i, b (e i (p i)) ≠ 0) :
    Surjective ((flagSourcePullback (m := m) r e p).comp
      (flagConfigurationJets r d b (fun i => e i (p i)))) :=
  (surjective_flagSourcePullback r e p he hinj).comp
    (surjective_flagConfigurationJets hd hb (fun i => e i (p i)) hsep hbz)

/-- Countable simultaneous Morse genericity on immersed source charts: one
common polynomial coefficient array makes countably many displaced heights
simultaneously Morse on their respective active immersed charts
(`FlagSourceJetTransversality`). -/
theorem ae_morse_flagPolynomial_countable {I : Type*} [Countable I] {m d : ℕ}
    (hd : 1 ≤ d) {b : E → ℝ} (hb : ContDiff ℝ ∞ b)
    (j : I → Fin m) (e : I → S → E) (he : ∀ i, ContDiff ℝ ∞ (e i))
    (H : I → S → ℝ) (hH : ∀ i, ContDiff ℝ ∞ (H i)) (U : I → Set S)
    (hi : ∀ i, ∀ x ∈ U i, Injective (fderiv ℝ (e i) x))
    (ha : ∀ i, ∀ x ∈ U i, b (e i x) ≠ 0) :
    ∀ᵐ a : Fin m → FlagPolynomialCoefficients ι d ∂Measure.addHaar,
      ∀ i, HasNondegenerateCriticalPointsOn
        (fun x => H i x + flagPolynomialEval d b (e i x) (a (j i))) (U i) :=
  ae_all_iff.mpr fun i =>
    ae_morse_flagPolynomial_on_immersedSource hd (j i) hb (he i) (hH i) (U i) (hi i) (ha i)

/-- Simultaneous source-equation transversality and Morse criticality on a
single full-measure set of polynomial coefficients. -/
theorem ae_sourceEquation_and_morse {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    {k m r d : ℕ} (hd : flagPolynomialDegreeBudget k r ≤ d) (hd1 : 1 ≤ d)
    {b : E → ℝ} (hb : ContDiff ℝ ∞ b)
    (e : Fin (k + 1) → S → E) (p : X → Fin (k + 1) → S)
    (R : X × (Fin (k + 1) → Fin m → SymmetricJet ℝ S ℝ r) → Y)
    (U : Set (X × (Fin m → FlagPolynomialCoefficients ι d)))
    (hp : ∀ z ∈ U, ∀ i, ContDiffAt ℝ ∞ (p · i) z.1)
    (he : ∀ z ∈ U, ∀ i, ContDiffAt ℝ ∞ (e i) (p z.1 i))
    (hi : ∀ z ∈ U, ∀ i, Injective (fderiv ℝ (e i) (p z.1 i)))
    (hsep : ∀ z ∈ U, Injective (fun i => e i (p z.1 i)))
    (hactive : ∀ z ∈ U, ∀ i, b (e i (p z.1 i)) ≠ 0)
    (hR : ∀ z ∈ U, let w := (z.1, flagSourcePullback r e (p z.1)
      (flagConfigurationJets r d b (fun i => e i (p z.1 i)) z.2))
      R w = 0 → ContDiffAt ℝ ∞ R w ∧ Surjective (fderiv ℝ R w))
    (j : Fin m) {eM : S → E} (heM : ContDiff ℝ ∞ eM)
    {H : S → ℝ} (hH : ContDiff ℝ ∞ H) (UM : Set S)
    (hiM : ∀ x ∈ UM, Injective (fderiv ℝ eM x))
    (haM : ∀ x ∈ UM, b (eM x) ≠ 0) :
    ∀ᵐ a : Fin m → FlagPolynomialCoefficients ι d ∂Measure.addHaar,
      IsRegularParameterOn (fun z => R (z.1, flagSourcePullback r e (p z.1)
        (flagConfigurationJets r d b (fun i => e i (p z.1 i)) z.2))) U 0 a ∧
      HasNondegenerateCriticalPointsOn
        (fun x => H x + flagPolynomialEval d b (eM x) (a j)) UM :=
  (ae_regular_flagSourceEquation hd hb e p R U hp he hi hsep hactive hR).and
    (ae_morse_flagPolynomial_on_immersedSource hd1 j hb heM hH UM hiM haM)

end SourceJetTransversality

/-! #### 2.3 Flat open-support cutoffs, `FlagJetChart` operations & projected motions -/

section AtlasTransversality

/-- Smooth cutoff function with exact open support `W` and flat (all-order
vanishing) jets everywhere on `Wᶜ` (`FlagAtlasTransversality`). -/
structure FlatFlagCutoff {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (W : Set X) where
  /-- Smooth flat cutoff function supported on `W`. -/
  fn : X → ℝ
  support_eq : support fn = W
  smooth : ContDiff ℝ ∞ fn
  flat_outside : ∀ x ∉ W, ∀ n : ℕ, SameJetAt ℝ n x fn (fun _ => 0)

namespace FlatFlagCutoff

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Every open set in a finite-dimensional real normed space admits a
`FlatFlagCutoff`. -/
theorem exists_of_isOpen [FiniteDimensional ℝ X] {W : Set X} (hW : IsOpen W) :
    Nonempty (FlatFlagCutoff W) := by
  obtain ⟨f, hsupp, hsm, hflat⟩ := exists_flat_flag_cutoff hW
  exact ⟨⟨f, hsupp, hsm, hflat⟩⟩

/-- Outside `W`, the flat cutoff vanishes identically. -/
theorem eq_zero_of_notMem {W : Set X} (B : FlatFlagCutoff W) {x : X} (hx : x ∉ W) :
    B.fn x = 0 :=
  notMem_support.mp (B.support_eq.symm ▸ hx)

/-- Inside `W`, the flat cutoff is strictly nonzero. -/
theorem ne_zero_of_mem {W : Set X} (B : FlatFlagCutoff W) {x : X} (hx : x ∈ W) :
    B.fn x ≠ 0 :=
  mem_support.mp (B.support_eq.symm ▸ hx)

/-- Every iterated Fréchet derivative vanishes at every point outside `W`. -/
theorem iteratedFDeriv_eq_zero_of_notMem {W : Set X} (B : FlatFlagCutoff W)
    {x : X} (hx : x ∉ W) (n : ℕ) :
    iteratedFDeriv ℝ n B.fn x = 0 := by
  have h := (B.flat_outside x hx n).iteratedFDeriv_eq le_rfl
  exact h.trans (iteratedFDeriv_const_zero n x)

/-- The topological support `tsupport B.fn` equals `closure W`. -/
theorem tsupport_eq_closure {W : Set X} (B : FlatFlagCutoff W) :
    tsupport B.fn = closure W := by
  rw [tsupport, B.support_eq]

/-- Pulling back a `FlatFlagCutoff` along a continuous linear equivalence
preserves smoothness, exact open support, and all-order flatness outside the
pulled-back open set. -/
def compEquiv {W : Set X} (B : FlatFlagCutoff W) (e : Y ≃L[ℝ] X) :
    FlatFlagCutoff (e ⁻¹' W) where
  fn := B.fn ∘ e
  support_eq := by
    ext y
    simp only [mem_support, comp_apply, mem_preimage]
    rw [← mem_support, B.support_eq]
  smooth := B.smooth.comp e.contDiff
  flat_outside := fun y hy n =>
    (SameJetAt.refl (e : Y → X) y).comp (B.flat_outside (e y) hy n)
      (e.contDiff.of_le (by simp : (n : ℕ∞ω) ≤ ∞)).contDiffAt
      (e.contDiff.of_le (by simp : (n : ℕ∞ω) ≤ ∞)).contDiffAt
      (B.smooth.of_le (by simp : (n : ℕ∞ω) ≤ ∞)).contDiffAt
      contDiffAt_const

end FlatFlagCutoff

variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

/-- The restricted `familyDomain` of a `FlagJetChart` always lies inside
`C.domain`. -/
theorem flagJetChart_familyDomain_subset {r d m : ℕ} (C : FlagJetChart ι r d m)
    (b : E → ℝ) : C.familyDomain b ⊆ C.domain :=
  fun _ hp => hp.1

/-- Shrinking the domain of a `FlagJetChart` preserves `RegularEquation`. -/
def flagJetChartRestrictDomain {r d m : ℕ} (C : FlagJetChart ι r d m)
    (D : Set ((Fin C.dim → ℝ) × (Fin m → FlagPolynomialCoefficients ι d)))
    (hD : D ⊆ C.domain) : FlagJetChart ι r d m :=
  ⟨C.k, C.degree, C.dim, C.codim, C.centers, D, fun p hp => C.smooth p (hD hp),
    fun p hp => C.distinct p (hD hp), C.jetDomain, C.equation⟩

theorem flagJetChart_restrictDomain_regular {r d m : ℕ} (C : FlagJetChart ι r d m)
    {D : Set ((Fin C.dim → ℝ) × (Fin m → FlagPolynomialCoefficients ι d))}
    (hD : D ⊆ C.domain) (hR : C.RegularEquation) :
    (flagJetChartRestrictDomain C D hD).RegularEquation :=
  hR

/-- Shrinking the jet stratum domain `jetDomain` of a `FlagJetChart` preserves
`RegularEquation`. -/
def flagJetChartRestrictJetDomain {r d m : ℕ} (C : FlagJetChart ι r d m)
    (J : Set ((Fin C.dim → ℝ) × (Fin (C.k + 1) → Fin m → SymmetricJet ℝ E ℝ r))) :
    FlagJetChart ι r d m :=
  ⟨C.k, C.degree, C.dim, C.codim, C.centers, C.domain, C.smooth, C.distinct,
    C.jetDomain ∩ J, C.equation⟩

theorem flagJetChart_restrictJetDomain_regular {r d m : ℕ} (C : FlagJetChart ι r d m)
    (J : Set ((Fin C.dim → ℝ) × (Fin (C.k + 1) → Fin m → SymmetricJet ℝ E ℝ r)))
    (hR : C.RegularEquation) :
    (flagJetChartRestrictJetDomain C J).RegularEquation :=
  fun p hp h0 => hR p hp.1 h0

/-- Exact coordinate readout of the three physical projection components of
`projectedPolynomialMotion`. -/
theorem projectedPolynomialMotion_fst {d : ℕ} (e : (ℝ × FlagAmbientSpace) ≃L[ℝ] E)
    (b : E → ℝ) (a : Fin 3 → FlagPolynomialCoefficients ι d) (q : ℝ × FlagAmbientSpace) :
    (projectedPolynomialMotion e b a q).1 =
      (flagPolynomialEval d b (e q) (a 0),
        flagPolynomialEval d b (e q) (a 1),
        flagPolynomialEval d b (e q) (a 2)) := by
  simp [projectedPolynomialMotion, Fin.sum_univ_three]

/-- The omitted fourth (depth) coordinate of `projectedPolynomialMotion` is
identically zero everywhere. -/
@[simp] theorem projectedPolynomialMotion_snd {d : ℕ}
    (e : (ℝ × FlagAmbientSpace) ≃L[ℝ] E) (b : E → ℝ)
    (a : Fin 3 → FlagPolynomialCoefficients ι d) (q : ℝ × FlagAmbientSpace) :
    (projectedPolynomialMotion e b a q).2 = 0 := by
  simp [projectedPolynomialMotion, Fin.sum_univ_three]

/-- Exact physical height component of `projectedPolynomialMotion`. -/
theorem projectedPolynomialMotion_height {d : ℕ}
    (e : (ℝ × FlagAmbientSpace) ≃L[ℝ] E) (b : E → ℝ)
    (a : Fin 3 → FlagPolynomialCoefficients ι d) (q : ℝ × FlagAmbientSpace) :
    (projectedPolynomialMotion e b a q).1.2.2 = flagPolynomialEval d b (e q) (a 2) := by
  simp [projectedPolynomialMotion, Fin.sum_univ_three]

/-- `projectedPolynomialMotion` vanishes whenever the cutoff vanishes at `e q`. -/
theorem projectedPolynomialMotion_eq_zero_of_cutoff_eq_zero {d : ℕ}
    (e : (ℝ × FlagAmbientSpace) ≃L[ℝ] E) {b : E → ℝ}
    (a : Fin 3 → FlagPolynomialCoefficients ι d) {q : ℝ × FlagAmbientSpace}
    (hq : b (e q) = 0) :
    projectedPolynomialMotion e b a q = 0 := by
  simp [projectedPolynomialMotion, flagPolynomialEval, hq]

/-- `projectedPolynomialMotion` vanishes for the zero coefficient triple. -/
theorem projectedPolynomialMotion_zero_coeff (d : ℕ)
    (e : (ℝ × FlagAmbientSpace) ≃L[ℝ] E) (b : E → ℝ) (q : ℝ × FlagAmbientSpace) :
    projectedPolynomialMotion (d := d) e b 0 q = 0 := by
  simp [projectedPolynomialMotion]

/-- Additivity of `projectedPolynomialMotion` in the coefficient triple. -/
theorem projectedPolynomialMotion_add_coeff {d : ℕ}
    (e : (ℝ × FlagAmbientSpace) ≃L[ℝ] E) (b : E → ℝ)
    (a₁ a₂ : Fin 3 → FlagPolynomialCoefficients ι d) (q : ℝ × FlagAmbientSpace) :
    projectedPolynomialMotion e b (a₁ + a₂) q =
      projectedPolynomialMotion e b a₁ q + projectedPolynomialMotion e b a₂ q := by
  simp [projectedPolynomialMotion, map_add, add_smul, Finset.sum_add_distrib]

/-- Scalar homogeneity of `projectedPolynomialMotion` in the coefficient triple. -/
theorem projectedPolynomialMotion_smul_coeff {d : ℕ}
    (e : (ℝ × FlagAmbientSpace) ≃L[ℝ] E) (b : E → ℝ)
    (c : ℝ) (a : Fin 3 → FlagPolynomialCoefficients ι d) (q : ℝ × FlagAmbientSpace) :
    projectedPolynomialMotion e b (c • a) q = c • projectedPolynomialMotion e b a q := by
  simp [projectedPolynomialMotion, Finset.smul_sum, smul_smul]

/-- The support of `projectedPolynomialMotion e b a` is contained in `support (b ∘ e)`. -/
theorem support_projectedPolynomialMotion_subset {d : ℕ}
    (e : (ℝ × FlagAmbientSpace) ≃L[ℝ] E) (b : E → ℝ)
    (a : Fin 3 → FlagPolynomialCoefficients ι d) :
    support (projectedPolynomialMotion e b a) ⊆ support (b ∘ e) := by
  intro q hq
  by_contra h
  exact hq (projectedPolynomialMotion_eq_zero_of_cutoff_eq_zero e a (notMem_support.mp h))

/-- Smoothness of `projectedPolynomialMotion e b a` when `b` is smooth. -/
theorem contDiff_projectedPolynomialMotion {d : ℕ}
    (e : (ℝ × FlagAmbientSpace) ≃L[ℝ] E) {b : E → ℝ} (hb : ContDiff ℝ ∞ b)
    (a : Fin 3 → FlagPolynomialCoefficients ι d) :
    ContDiff ℝ ∞ (projectedPolynomialMotion e b a) := by
  unfold projectedPolynomialMotion
  exact ContDiff.sum fun j _ =>
    ((contDiff_flagPolynomialEval_apply d hb (a j)).comp e.contDiff).smul contDiff_const

/-- Bundled relative polynomial atlas perturbation package for a `FlagFamily M`
and countable collection of regular `FlagJetChart`s (`FlagAtlasTransversality`). -/
structure RelativeAtlasMotionPackage {I M : Type*} [TopologicalSpace M]
    [ChartedSpace FlagSourcePlane M] (A : FlagFamily M) {r d : ℕ}
    (C : I → FlagJetChart ι r d 3) (e : (ℝ × FlagAmbientSpace) ≃L[ℝ] EuclideanSpace ℝ ι)
    (W : Set (ℝ × FlagAmbientSpace)) (ε : ℝ) where
  /-- Flat ambient space-time cutoff function. -/
  cutoff : EuclideanSpace ℝ ι → ℝ
  /-- Selected physical polynomial coefficient triple. -/
  coeff : Fin 3 → FlagPolynomialCoefficients ι d
  /-- Perturbed smooth flag family. -/
  family : FlagFamily M
  regular_atlas : ∀ i, IsRegularParameterOn ((C i).family cutoff) ((C i).familyDomain cutoff)
    0 coeff
  small_C5 : ∀ k ≤ 5, ∀ z,
    ‖iteratedFDeriv ℝ k (projectedPolynomialMotion e cutoff coeff) z‖ < ε
  core_eq : family.core = A.core
  embed_eq : ∀ s p,
    family.embed s p = A.embed s p + projectedPolynomialMotion e cutoff coeff (s, A.embed s p)
  fixed_outside : ∀ s p, (s, A.embed s p) ∉ W → family.embed s p = A.embed s p
  /-- Open parameter end band containing `0` and `1` where `family` agrees with `A`. -/
  endBand : Set ℝ
  endBand_open : IsOpen endBand
  zero_mem_endBand : (0 : ℝ) ∈ endBand
  one_mem_endBand : (1 : ℝ) ∈ endBand
  fixed_endBand : ∀ s ∈ endBand, family.embed s = A.embed s

namespace RelativeAtlasMotionPackage

variable {I M : Type*} [TopologicalSpace M] [ChartedSpace FlagSourcePlane M]
  {A : FlagFamily M} {r d : ℕ} {C : I → FlagJetChart ι r d 3}
  {e : (ℝ × FlagAmbientSpace) ≃L[ℝ] EuclideanSpace ℝ ι}
  {W : Set (ℝ × FlagAmbientSpace)} {ε : ℝ}

/-- Every countable regular `FlagJetChart` atlas supported in a relatively
compact open active region `W` inside `(0, 1) × FlagAmbientSpace` produces a
`RelativeAtlasMotionPackage`. -/
theorem exists_of_atlas [Countable I]
    (ho : IsOpen W) (hc : IsCompact (closure W)) (hend : closure W ⊆ Ioo (0 : ℝ) 1 ×ˢ univ)
    (hW : ∀ i, ∀ p ∈ (C i).domain, ∀ j, e.symm ((C i).centers p.1 j) ∈ W)
    (hR : ∀ i, (C i).RegularEquation) (hε : 0 < ε) :
    Nonempty (RelativeAtlasMotionPackage A C e W ε) := by
  obtain ⟨b, a, A', hreg, hsmall, hcore, hembed, hout, T, hTo, h0, h1, hT⟩ :=
    A.exists_relative_jetChart_family C e ho hc hend hW hR hε
  exact ⟨⟨b, a, A', hreg, hsmall, hcore, hembed, hout, T, hTo, h0, h1, hT⟩⟩

/-- Omitted depth is preserved pointwise across the entire surface and all times. -/
theorem depth_eq (P : RelativeAtlasMotionPackage A C e W ε) (s : ℝ) (p : M) :
    (P.family.embed s p).2 = (A.embed s p).2 := by
  rw [P.embed_eq s p]
  simp

/-- Exact physical height displacement formula for the perturbed family. -/
theorem height_eq (P : RelativeAtlasMotionPackage A C e W ε) (s : ℝ) (p : M) :
    P.family.height s p =
      A.height s p + flagPolynomialEval d P.cutoff (e (s, A.embed s p)) (P.coeff 2) := by
  change (P.family.embed s p).1.2.2 = _
  rw [P.embed_eq s p]
  simp [FlagFamily.height, FlagFamily.projection, projectedPolynomialMotion, Fin.sum_univ_three]

/-- Exact agreement of projections on the open end bands `endBand ∋ 0, 1`. -/
theorem projection_eq_on_endBand (P : RelativeAtlasMotionPackage A C e W ε)
    {s : ℝ} (hs : s ∈ P.endBand) :
    P.family.projection s = A.projection s := by
  funext p
  simp [FlagFamily.projection, P.fixed_endBand s hs]

/-- Exact agreement of physical heights on the open end bands `endBand ∋ 0, 1`. -/
theorem height_eq_on_endBand (P : RelativeAtlasMotionPackage A C e W ε)
    {s : ℝ} (hs : s ∈ P.endBand) :
    P.family.height s = A.height s := by
  funext p
  simp [FlagFamily.height, P.projection_eq_on_endBand hs]

/-- Exact agreement of the core image on the open end bands `endBand ∋ 0, 1`. -/
theorem carrier_eq_on_endBand (P : RelativeAtlasMotionPackage A C e W ε)
    {s : ℝ} (hs : s ∈ P.endBand) :
    P.family.embed s '' P.family.core = A.embed s '' A.core := by
  rw [P.core_eq, P.fixed_endBand s hs]

end RelativeAtlasMotionPackage

end AtlasTransversality

/-! #### 2.4 Relative flag-family displacement algebra & ordinary ball-slice persistence -/

section RelativeFamilyAlgebra

variable {M : Type*} [TopologicalSpace M] [ChartedSpace FlagSourcePlane M]

/-- Displacing a `FlagFamily` preserves its compact source core verbatim. -/
@[simp] theorem flagFamily_displace_core (A : FlagFamily M)
    (u : ℝ × FlagAmbientSpace → FlagAmbientSpace) (hu : ContDiff ℝ ∞ u)
    (hφ : ∀ s, ∃ φ : FlagAmbientSpace ≃ₘ^∞⟮𝓘(ℝ, FlagAmbientSpace), 𝓘(ℝ, FlagAmbientSpace)⟯
      FlagAmbientSpace, ⇑φ = fun y => y + u (s, y)) :
    (A.displace u hu hφ).core = A.core :=
  rfl

/-- Displacing by the zero vector field leaves `embed` unchanged. -/
theorem flagFamily_displace_zero_embed (A : FlagFamily M) :
    (A.displace (fun _ => 0) contDiff_const
      (fun _ => ⟨Diffeomorph.refl (𝓘(ℝ, FlagAmbientSpace)) FlagAmbientSpace ∞,
        funext fun y => (add_zero y).symm⟩)).embed = A.embed := by
  funext s p
  simp [FlagFamily.displace]

/-- Pointwise projection formula for a displaced `FlagFamily`. -/
theorem flagFamily_displace_projection (A : FlagFamily M)
    (u : ℝ × FlagAmbientSpace → FlagAmbientSpace) (hu : ContDiff ℝ ∞ u)
    (hφ : ∀ s, ∃ φ : FlagAmbientSpace ≃ₘ^∞⟮𝓘(ℝ, FlagAmbientSpace), 𝓘(ℝ, FlagAmbientSpace)⟯
      FlagAmbientSpace, ⇑φ = fun y => y + u (s, y))
    (s : ℝ) (p : M) :
    (A.displace u hu hφ).projection s p = A.projection s p + (u (s, A.embed s p)).1 :=
  rfl

/-- Pointwise height formula for a displaced `FlagFamily`. -/
theorem flagFamily_displace_height (A : FlagFamily M)
    (u : ℝ × FlagAmbientSpace → FlagAmbientSpace) (hu : ContDiff ℝ ∞ u)
    (hφ : ∀ s, ∃ φ : FlagAmbientSpace ≃ₘ^∞⟮𝓘(ℝ, FlagAmbientSpace), 𝓘(ℝ, FlagAmbientSpace)⟯
      FlagAmbientSpace, ⇑φ = fun y => y + u (s, y))
    (s : ℝ) (p : M) :
    (A.displace u hu hφ).height s p = A.height s p + (u (s, A.embed s p)).1.2.2 :=
  rfl

/-- If a displacement fixes every point of `A.core` at slice `s`, then the
displaced slice has the exact same embedded carrier image as `A`. -/
theorem flagFamily_displace_image_core_eq (A : FlagFamily M)
    {u : ℝ × FlagAmbientSpace → FlagAmbientSpace} (hu : ContDiff ℝ ∞ u)
    (hφ : ∀ s, ∃ φ : FlagAmbientSpace ≃ₘ^∞⟮𝓘(ℝ, FlagAmbientSpace), 𝓘(ℝ, FlagAmbientSpace)⟯
      FlagAmbientSpace, ⇑φ = fun y => y + u (s, y))
    {s : ℝ} (hfix : ∀ p ∈ A.core, (s, A.embed s p) ∉ tsupport u) :
    (A.displace u hu hφ).embed s '' (A.displace u hu hφ).core = A.embed s '' A.core :=
  Set.image_congr fun p hp => A.displace_embed_eq_of_notMem_tsupport hu hφ (hfix p hp)

/-- Cross-leaf bridge (`FlagAtlasTransversality` × `RelativeFlagFamily`):
applying a countable regular `FlagJetChart` perturbation to an
`OrdinaryBallSlice β F` whose embedding is stationary on the end band around
`p.time` yields a perturbed family `A'` that satisfies all atlas transversality
tests AND preserves the exact raw ball-chart carrier on `T` (in particular at
`0` and `1` whenever the slice is stationary there). -/
theorem ordinaryBallSlice_exists_relative_jetChart_preserving_carrier
    {ι I : Type*} [Fintype ι] [Countable I]
    {X : ClosedSmooth4} {H : FramedLink → Type} {o : X.Orientation}
    {c : SurfaceData X} {β : E4 → X} {F : Filling H X o c}
    (p : OrdinaryBallSlice β F) {r d : ℕ}
    (C : I → FlagJetChart ι r d 3)
    (e : (ℝ × FlagAmbientSpace) ≃L[ℝ] EuclideanSpace ℝ ι)
    {W : Set (ℝ × FlagAmbientSpace)}
    (ho : IsOpen W) (hc : IsCompact (closure W)) (hend : closure W ⊆ Ioo (0 : ℝ) 1 ×ˢ univ)
    (hW : ∀ i, ∀ q ∈ (C i).domain, ∀ j, e.symm ((C i).centers q.1 j) ∈ W)
    (hR : ∀ i, (C i).RegularEquation) {ε : ℝ} (hε : 0 < ε) :
    letI : TopologicalSpace p.Source := p.topology
    letI : ChartedSpace FlagSourcePlane p.Source := p.charts
    ∃ P : RelativeAtlasMotionPackage p.family C e W ε,
      ∀ s ∈ P.endBand, p.family.embed s = p.family.embed p.time →
        P.family.embed s '' P.family.core =
          ballFlagCoordinates '' (Metric.closedBall 0 1 ∩ β ⁻¹' F.surface.carrier) := by
  let : TopologicalSpace p.Source := p.topology
  let : ChartedSpace FlagSourcePlane p.Source := p.charts
  obtain ⟨P⟩ := RelativeAtlasMotionPackage.exists_of_atlas
    (A := p.family) (C := C) (e := e) ho hc hend hW hR hε
  refine ⟨P, fun s hs hstat => ?_⟩
  rw [P.carrier_eq_on_endBand hs, hstat, p.carrier]

end RelativeFamilyAlgebra

/-- Section 2 Synthesis Theorem: unifies `FlagPolynomialTransversality`,
`FlagSourceJetTransversality`, `FlagAtlasTransversality`, and
`RelativeFlagFamily` into one simultaneous package on a smooth family `A` and
countable regular jet-chart atlas `C`. -/
theorem section2_transversality_relative_family_synthesis
    {ι I S M : Type*} [Fintype ι] [Countable I]
    [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
    [TopologicalSpace M] [ChartedSpace FlagSourcePlane M]
    (A : FlagFamily M) {r d : ℕ} (C : I → FlagJetChart ι r d 3)
    (e : (ℝ × FlagAmbientSpace) ≃L[ℝ] EuclideanSpace ℝ ι)
    {W : Set (ℝ × FlagAmbientSpace)}
    (ho : IsOpen W) (hc : IsCompact (closure W)) (hend : closure W ⊆ Ioo (0 : ℝ) 1 ×ˢ univ)
    (hW : ∀ i, ∀ p ∈ (C i).domain, ∀ j, e.symm ((C i).centers p.1 j) ∈ W)
    (hR : ∀ i, (C i).RegularEquation) {ε : ℝ} (hε : 0 < ε)
    {k : ℕ} (hd : flagPolynomialDegreeBudget k r ≤ d) (hd1 : 1 ≤ d)
    (eTrack : Fin (k + 1) → S → EuclideanSpace ℝ ι) (pTrack : Fin (k + 1) → S)
    (heTrack : ∀ i, ContDiffAt ℝ ∞ (eTrack i) (pTrack i))
    (hinjTrack : ∀ i, Injective (fderiv ℝ (eTrack i) (pTrack i)))
    (hsepTrack : Injective (fun i => eTrack i (pTrack i)))
    (hmemTrack : ∀ i, e.symm (eTrack i (pTrack i)) ∈ W)
    {eM : S → EuclideanSpace ℝ ι} (heM : ContDiff ℝ ∞ eM)
    {H : S → ℝ} (hH : ContDiff ℝ ∞ H) (UM : Set S)
    (hiM : ∀ x ∈ UM, Injective (fderiv ℝ eM x))
    (hUM : ∀ x ∈ UM, e.symm (eM x) ∈ W) :
    Nonempty (FlatFlagCutoff W) ∧
    (∀ B : FlatFlagCutoff W,
      let b := B.fn ∘ e.symm
      Surjective ((flagSourcePullback (m := 3) r eTrack pTrack).comp
        (flagConfigurationJets r d b (fun i => eTrack i (pTrack i)))) ∧
      (∀ᵐ a : Fin 3 → FlagPolynomialCoefficients ι d ∂Measure.addHaar,
        (∀ i, IsRegularParameterOn ((C i).family b) ((C i).familyDomain b) 0 a) ∧
        HasNondegenerateCriticalPointsOn
          (fun x => H x + flagPolynomialEval d b (eM x) (a 2)) UM)) ∧
    Nonempty (RelativeAtlasMotionPackage A C e W ε) := by
  refine ⟨FlatFlagCutoff.exists_of_isOpen ho, fun B => ?_,
    RelativeAtlasMotionPackage.exists_of_atlas ho hc hend hW hR hε⟩
  let b := B.fn ∘ e.symm
  have hb : ContDiff ℝ ∞ b := B.smooth.comp e.symm.contDiff
  have hbe : support (b ∘ e) = W := by
    have hcomp : b ∘ e = B.fn := funext fun q => congrArg B.fn (e.symm_apply_apply q)
    rw [hcomp, B.support_eq]
  have hactTrack : ∀ i, b (eTrack i (pTrack i)) ≠ 0 :=
    fun i => B.ne_zero_of_mem (hmemTrack i)
  have hactM : ∀ x ∈ UM, b (eM x) ≠ 0 :=
    fun x hx => B.ne_zero_of_mem (hUM x hx)
  exact ⟨surjective_flagSourcePullback_comp_configurationJets hd hb eTrack pTrack
      heTrack hinjTrack hsepTrack hactTrack,
    (FlagJetChart.ae_regular_atlas C e hb hbe hW hR).and
      (ae_morse_flagPolynomial_on_immersedSource hd1 2 hb heM hH UM hiM hactM)⟩

end TransversalityRelativeFamily

/-! ### Section 3: Mixed Active-Site Bounds, Reading-Flag Continuation & Inverse Ball Rotations -/

section MixedReadingRotation

/-! #### 3.1 Mixed-site dimension arithmetic & concrete codimension exclusions -/

section MixedSiteExclusions

variable {M Y : Type*} [TopologicalSpace M] [ChartedSpace FlagSourcePlane M]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Shrinking the source core preserves `MixedSiteBoundAt`. -/
theorem mixedSiteBoundAt_mono_core {k nB nH timeDim : ℕ}
    {project : M → FlagProjectionSpace} {core₁ core₂ : Set M} (hsub : core₁ ⊆ core₂)
    {active : M → Prop} {L : (Fin (k + 1) → FlagProjectionSpace) →L[ℝ] Y}
    {mark : (Fin nB ⊕ Fin nH) ↪ Fin (k + 1)}
    (h : MixedFlagSites.MixedSiteBoundAt timeDim project core₂ active L mark) :
    MixedFlagSites.MixedSiteBoundAt timeDim project core₁ active L mark :=
  fun x hinj hcore hact hbr hcr htie =>
    h x hinj (fun i => hsub (hcore i)) hact hbr hcr htie

/-- Strengthening the active predicate preserves `MixedSiteBoundAt`. -/
theorem mixedSiteBoundAt_mono_active {k nB nH timeDim : ℕ}
    {project : M → FlagProjectionSpace} {core : Set M} {active₁ active₂ : M → Prop}
    (himp : ∀ p, active₁ p → active₂ p)
    {L : (Fin (k + 1) → FlagProjectionSpace) →L[ℝ] Y}
    {mark : (Fin nB ⊕ Fin nH) ↪ Fin (k + 1)}
    (h : MixedFlagSites.MixedSiteBoundAt timeDim project core active₂ L mark) :
    MixedFlagSites.MixedSiteBoundAt timeDim project core active₁ L mark :=
  fun x hinj hcore hact hbr hcr htie =>
    h x hinj hcore (fun i => himp _ (hact i)) hbr hcr htie

/-- Increasing `timeDim` weakens `MixedSiteBoundAt`. -/
theorem mixedSiteBoundAt_mono_timeDim {k nB nH t₁ t₂ : ℕ} (ht : t₁ ≤ t₂)
    {project : M → FlagProjectionSpace} {core : Set M} {active : M → Prop}
    {L : (Fin (k + 1) → FlagProjectionSpace) →L[ℝ] Y}
    {mark : (Fin nB ⊕ Fin nH) ↪ Fin (k + 1)}
    (h : MixedFlagSites.MixedSiteBoundAt t₁ project core active L mark) :
    MixedFlagSites.MixedSiteBoundAt t₂ project core active L mark :=
  fun x hinj hcore hact hbr hcr htie =>
    (h x hinj hcore hact hbr hcr htie).trans (Nat.add_le_add_right ht _)

/-- Lowering the polynomial degree budget preserves `MixedComparisons`. -/
theorem mixedComparisons_mono_budget {project : ℝ → M → FlagProjectionSpace}
    {core : Set M} {active : ℝ → M → Prop} {d₁ d₂ : ℕ} (hd : d₁ ≤ d₂)
    (h : MixedFlagSites.MixedComparisons project core active d₂) :
    MixedFlagSites.MixedComparisons project core active d₁ :=
  fun k hk => h k (hk.trans hd)

/-- Strengthening the active predicate preserves `MixedComparisons`. -/
theorem mixedComparisons_mono_active {project : ℝ → M → FlagProjectionSpace}
    {core : Set M} {active₁ active₂ : ℝ → M → Prop} {d : ℕ}
    (himp : ∀ s p, active₁ s p → active₂ s p)
    (h : MixedFlagSites.MixedComparisons project core active₂ d) :
    MixedFlagSites.MixedComparisons project core active₁ d :=
  fun k hk nB nH g hg mark s =>
    mixedSiteBoundAt_mono_active (himp s) (h k hk nB nH g hg mark s)

/-- All-to-zero anchor partition tying all three projection coordinates of
`k + 1` active sheets to slot `0`. -/
def commonProjectionAnchors (k : ℕ) : ProjectionAnchors (k + 1) :=
  fun _ _ => 0

theorem commonProjectionAnchors_idempotent (k : ℕ) :
    ∀ j i, commonProjectionAnchors k j (commonProjectionAnchors k j i) =
      commonProjectionAnchors k j i :=
  fun _ _ => rfl

/-- When all `k + 1` sheets share the same projection as slot `0`, every
`projectionRows (commonProjectionAnchors k)` equation vanishes. -/
theorem projectionRows_commonProjectionAnchors_eq_zero {k : ℕ}
    {f : Fin (k + 1) → FlagProjectionSpace} (hf : ∀ i, f i = f 0) :
    projectionRows (commonProjectionAnchors k) f = 0 := by
  funext p
  rcases p with ⟨⟨j, i⟩, _⟩
  change flagCoordinate j (f i - f 0) = 0
  rw [hf i, sub_self, map_zero]

/-- Concrete exclusion 1 (`MixedFlagSites`): `MixedComparisons` with degree
budget `9 ≤ d` rules out any 5-sheet projection collision on the active core. -/
theorem mixedComparisons_no_five_sheet_collision {F : FlagFamily M}
    {active : ℝ → M → Prop} {d : ℕ}
    (h : MixedFlagSites.MixedComparisons F.projection F.core active d) (hd : 9 ≤ d)
    (s : ℝ) (x : Fin 5 → M) (hinj : Injective x) (hcore : ∀ i, x i ∈ F.core)
    (hact : ∀ i, active s (x i))
    (hproj : ∀ i : Fin 5, F.projection s (x i) = F.projection s (x 0)) :
    False := by
  let emptyMark : (Fin 0 ⊕ Fin 0) ↪ Fin 5 :=
    ⟨Sum.elim Fin.elim0 Fin.elim0, fun a => by
      cases a with | inl u => exact u.elim0 | inr u => exact u.elim0⟩
  have hrows : projectionRows (commonProjectionAnchors 4) (F.projection s ∘ x) = 0 :=
    projectionRows_commonProjectionAnchors_eq_zero hproj
  have hbound := h 4 hd 0 0 (commonProjectionAnchors 4)
    (commonProjectionAnchors_idempotent 4) emptyMark s x hinj hcore hact
    (fun i => i.elim0) (fun i => i.elim0) hrows
  have hcard : Fintype.card (commonProjectionAnchors 4).Row = 12 := by decide
  simp [hcard] at hbound

/-- Concrete exclusion 2 (`MixedFlagSites`): at a fixed time (`timeDim = 0`),
`MixedSiteBoundAt 0` on `commonProjectionAnchors 3` rules out any 4-sheet
projection collision on the active core. -/
theorem mixedSiteBoundAt_no_quadruple_at_fixed_time {project : M → FlagProjectionSpace}
    {core : Set M} {active : M → Prop}
    (h : MixedFlagSites.MixedSiteBoundAt 0 project core active
      (projectionRows (commonProjectionAnchors 3))
      ⟨Sum.elim Fin.elim0 Fin.elim0, fun a => by
        cases a with | inl u => exact u.elim0 | inr u => exact u.elim0⟩)
    (x : Fin 4 → M) (hinj : Injective x) (hcore : ∀ i, x i ∈ core)
    (hact : ∀ i, active (x i)) (hproj : ∀ i : Fin 4, project (x i) = project (x 0)) :
    False := by
  have hrows : projectionRows (commonProjectionAnchors 3) (project ∘ x) = 0 :=
    projectionRows_commonProjectionAnchors_eq_zero hproj
  have hbound := h x hinj hcore hact (fun i => i.elim0) (fun i => i.elim0) hrows
  have hcard : Fintype.card (commonProjectionAnchors 3).Row = 9 := by decide
  simp [hcard] at hbound

/-- Concrete exclusion 3 (`MixedFlagSites`): with budget `7 ≤ d`, no 4-sheet
projection collision on the active core can contain a projection branch. -/
theorem mixedComparisons_no_quadruple_with_branch {F : FlagFamily M}
    {active : ℝ → M → Prop} {d : ℕ}
    (h : MixedFlagSites.MixedComparisons F.projection F.core active d) (hd : 7 ≤ d)
    (s : ℝ) (x : Fin 4 → M) (hinj : Injective x) (hcore : ∀ i, x i ∈ F.core)
    (hact : ∀ i, active s (x i))
    (hproj : ∀ i : Fin 4, F.projection s (x i) = F.projection s (x 0))
    (hbr : F.IsBranch s (x 0)) :
    False := by
  let mark : (Fin 1 ⊕ Fin 0) ↪ Fin 4 :=
    ⟨Sum.elim (fun _ => 0) Fin.elim0, by
      intro a b hab
      cases a with
      | inl i =>
        cases b with
        | inl j => exact congrArg Sum.inl (Subsingleton.elim i j)
        | inr j => exact j.elim0
      | inr i => exact i.elim0⟩
  have hrows := projectionRows_commonProjectionAnchors_eq_zero hproj
  have hbound := h 3 hd 1 0 (commonProjectionAnchors 3)
    (commonProjectionAnchors_idempotent 3) mark s x hinj hcore hact
    (fun _ => hbr) (fun i => i.elim0) hrows
  have hcard : Fintype.card (commonProjectionAnchors 3).Row = 9 := by decide
  simp [hcard] at hbound

/-- Concrete exclusion 4 (`MixedFlagSites`): with budget `7 ≤ d`, no 4-sheet
projection collision on the active core can contain a height-critical point. -/
theorem mixedComparisons_no_quadruple_with_critical {F : FlagFamily M}
    {active : ℝ → M → Prop} {d : ℕ}
    (h : MixedFlagSites.MixedComparisons F.projection F.core active d) (hd : 7 ≤ d)
    (s : ℝ) (x : Fin 4 → M) (hinj : Injective x) (hcore : ∀ i, x i ∈ F.core)
    (hact : ∀ i, active s (x i))
    (hproj : ∀ i : Fin 4, F.projection s (x i) = F.projection s (x 0))
    (hcr : F.IsHeightCritical s (x 0)) :
    False := by
  let mark : (Fin 0 ⊕ Fin 1) ↪ Fin 4 :=
    ⟨Sum.elim Fin.elim0 (fun _ => 0), by
      intro a b hab
      cases a with
      | inl i => exact i.elim0
      | inr i =>
        cases b with
        | inl j => exact j.elim0
        | inr j => exact congrArg Sum.inr (Subsingleton.elim i j)⟩
  have hrows := projectionRows_commonProjectionAnchors_eq_zero hproj
  have hbound := h 3 hd 0 1 (commonProjectionAnchors 3)
    (commonProjectionAnchors_idempotent 3) mark s x hinj hcore hact
    (fun i => i.elim0) (fun _ => hcr) hrows
  have hcard : Fintype.card (commonProjectionAnchors 3).Row = 9 := by decide
  simp [hcard] at hbound

/-- Concrete exclusion 5 (`MixedFlagSites`): with budget `3 ≤ d`, two distinct
active sheets sharing a projection cannot both be branch points. -/
theorem mixedComparisons_no_double_branch_same_projection {F : FlagFamily M}
    {active : ℝ → M → Prop} {d : ℕ}
    (h : MixedFlagSites.MixedComparisons F.projection F.core active d) (hd : 3 ≤ d)
    (s : ℝ) {p q : M} (hpq : p ≠ q) (hp : p ∈ F.core) (hq : q ∈ F.core)
    (hactp : active s p) (hactq : active s q)
    (hproj : F.projection s q = F.projection s p)
    (hbp : F.IsBranch s p) (hbq : F.IsBranch s q) :
    False := by
  let x : Fin 2 → M := ![p, q]
  have hinj : Injective x := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [x, hpq.symm]
  let mark : (Fin 2 ⊕ Fin 0) ↪ Fin 2 :=
    ⟨Sum.elim id Fin.elim0, by
      intro a b hab
      cases a with
      | inl i =>
        cases b with
        | inl j => exact congrArg Sum.inl hab
        | inr j => exact j.elim0
      | inr i => exact i.elim0⟩
  have hrows : projectionRows (commonProjectionAnchors 1) (F.projection s ∘ x) = 0 :=
    projectionRows_commonProjectionAnchors_eq_zero fun i => by fin_cases i <;> simp [x, hproj]
  have hbound := h 1 hd 2 0 (commonProjectionAnchors 1)
    (commonProjectionAnchors_idempotent 1) mark s x hinj
    (fun i => by fin_cases i <;> assumption) (fun i => by fin_cases i <;> assumption)
    (fun i => by fin_cases i <;> simpa [mark, x]) (fun i => i.elim0) hrows
  have hcard : Fintype.card (commonProjectionAnchors 1).Row = 3 := by decide
  simp [hcard] at hbound

/-- Concrete exclusion 6 (`MixedFlagSites`): with budget `3 ≤ d`, two distinct
active sheets sharing a projection cannot both be height-critical points. -/
theorem mixedComparisons_no_double_critical_same_projection {F : FlagFamily M}
    {active : ℝ → M → Prop} {d : ℕ}
    (h : MixedFlagSites.MixedComparisons F.projection F.core active d) (hd : 3 ≤ d)
    (s : ℝ) {p q : M} (hpq : p ≠ q) (hp : p ∈ F.core) (hq : q ∈ F.core)
    (hactp : active s p) (hactq : active s q)
    (hproj : F.projection s q = F.projection s p)
    (hcp : F.IsHeightCritical s p) (hcq : F.IsHeightCritical s q) :
    False := by
  let x : Fin 2 → M := ![p, q]
  have hinj : Injective x := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [x, hpq.symm]
  let mark : (Fin 0 ⊕ Fin 2) ↪ Fin 2 :=
    ⟨Sum.elim Fin.elim0 id, by
      intro a b hab
      cases a with
      | inl i => exact i.elim0
      | inr i =>
        cases b with
        | inl j => exact j.elim0
        | inr j => exact congrArg Sum.inr hab⟩
  have hrows : projectionRows (commonProjectionAnchors 1) (F.projection s ∘ x) = 0 :=
    projectionRows_commonProjectionAnchors_eq_zero fun i => by fin_cases i <;> simp [x, hproj]
  have hbound := h 1 hd 0 2 (commonProjectionAnchors 1)
    (commonProjectionAnchors_idempotent 1) mark s x hinj
    (fun i => by fin_cases i <;> assumption) (fun i => by fin_cases i <;> assumption)
    (fun i => i.elim0) (fun i => by fin_cases i <;> simpa [mark, x]) hrows
  have hcard : Fintype.card (commonProjectionAnchors 1).Row = 3 := by decide
  simp [hcard] at hbound

/-- Concrete exclusion 7 (`MixedFlagSites`): with budget `3 ≤ d`, a branch
point and a distinct height-critical point cannot share the same projection. -/
theorem mixedComparisons_no_branch_and_critical_same_projection {F : FlagFamily M}
    {active : ℝ → M → Prop} {d : ℕ}
    (h : MixedFlagSites.MixedComparisons F.projection F.core active d) (hd : 3 ≤ d)
    (s : ℝ) {p q : M} (hpq : p ≠ q) (hp : p ∈ F.core) (hq : q ∈ F.core)
    (hactp : active s p) (hactq : active s q)
    (hproj : F.projection s q = F.projection s p)
    (hbp : F.IsBranch s p) (hcq : F.IsHeightCritical s q) :
    False := by
  let x : Fin 2 → M := ![p, q]
  have hinj : Injective x := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [x, hpq.symm]
  let mark : (Fin 1 ⊕ Fin 1) ↪ Fin 2 :=
    ⟨Sum.elim (fun _ => 0) (fun _ => 1), by decide⟩
  have hrows : projectionRows (commonProjectionAnchors 1) (F.projection s ∘ x) = 0 :=
    projectionRows_commonProjectionAnchors_eq_zero fun i => by fin_cases i <;> simp [x, hproj]
  have hbound := h 1 hd 1 1 (commonProjectionAnchors 1)
    (commonProjectionAnchors_idempotent 1) mark s x hinj
    (fun i => by fin_cases i <;> assumption) (fun i => by fin_cases i <;> assumption)
    (fun _ => hbp) (fun _ => hcq) hrows
  have hcard : Fintype.card (commonProjectionAnchors 1).Row = 3 := by decide
  simp [hcard] at hbound

/-- At a prescribed fixed time `s`, almost every physical polynomial coefficient
array (with `7 ≤ d`) simultaneously rules out both critical branches and
4-sheet projection collisions on the active core (`MixedFlagSites`). -/
theorem ae_fixed_time_no_criticalBranch_and_no_quadruple [IsManifold 𝓘(ℝ, FlagSourcePlane) ∞ M]
    {ι : Type*} [Fintype ι] {d : ℕ} (hd : 7 ≤ d) (s : ℝ) (F : FlagFamily M)
    (e : (ℝ × FlagAmbientSpace) ≃L[ℝ] EuclideanSpace ℝ ι)
    {b : EuclideanSpace ℝ ι → ℝ} (hb : ContDiff ℝ ∞ b) :
    ∀ᵐ a : Fin 3 → FlagPolynomialCoefficients ι d ∂Measure.addHaar,
      (∀ p ∈ F.core, b (e (s, F.embed s p)) ≠ 0 →
        mfderiv 𝓘(ℝ, FlagSourcePlane) 𝓘(ℝ) (fun q => (MixedFlagSites.displaced F e b a s q).2.2) p
          = 0 →
        Injective (mfderiv 𝓘(ℝ, FlagSourcePlane) 𝓘(ℝ, FlagProjectionSpace)
          (MixedFlagSites.displaced F e b a s) p)) ∧
      (∀ x : Fin 4 → M, Injective x → (∀ i, x i ∈ F.core) →
        (∀ i, b (e (s, F.embed s (x i))) ≠ 0) →
        ¬ ∀ i : Fin 4, MixedFlagSites.displaced F e b a s (x i) =
          MixedFlagSites.displaced F e b a s (x 0)) := by
  let emptyMark : (Fin 0 ⊕ Fin 0) ↪ Fin 4 :=
    ⟨Sum.elim Fin.elim0 Fin.elim0, fun a => by
      cases a with | inl u => exact u.elim0 | inr u => exact u.elim0⟩
  have hL : Surjective (projectionRows (commonProjectionAnchors 3)) := fun y =>
    let ⟨w, hw, _⟩ := (commonProjectionAnchors 3).exists_row_lift
      (commonProjectionAnchors_idempotent 3) y
    ⟨w, hw⟩
  have h1 := MixedFlagSites.ae_no_criticalBranch_at_time (d := d) s F e hb (by omega)
  have h2 := MixedFlagSites.ae_mixedSiteBound_at_time (k := 3) (d := d) s F e hb (by omega)
    (projectionRows (commonProjectionAnchors 3)) hL emptyMark
  filter_upwards [h1, h2] with a ha1 ha2
  exact ⟨ha1, fun x hinj hcore hact hproj =>
    mixedSiteBoundAt_no_quadruple_at_fixed_time ha2 x hinj hcore hact hproj⟩

/-- Complete mixed-site, critical-height, frozen-tangent, and countable jet-chart
perturbation package for a `FlagFamily M` (`MixedFlagSites` ×
`FlagAtlasTransversality`). -/
structure MixedSitesPerturbationPackage {ι I : Type*} [Fintype ι]
    (F : FlagFamily M) {r d : ℕ} (C : I → FlagJetChart ι r d 3)
    (e : (ℝ × FlagAmbientSpace) ≃L[ℝ] EuclideanSpace ℝ ι)
    (W : Set (ℝ × FlagAmbientSpace)) (ε : ℝ) where
  /-- Flat ambient space-time cutoff function. -/
  cutoff : EuclideanSpace ℝ ι → ℝ
  /-- Selected physical polynomial coefficient triple. -/
  coeff : Fin 3 → FlagPolynomialCoefficients ι d
  /-- Perturbed smooth flag family satisfying mixed-site and atlas bounds. -/
  family : FlagFamily M
  mixed : MixedFlagSites.MixedComparisons family.projection family.core
    (fun s p => (s, F.embed s p) ∈ W) d
  criticalHeights : CriticalHeightComparisons family.height family.core
    (fun s p => (s, F.embed s p) ∈ W)
  regular_atlas : ∀ i, IsRegularParameterOn ((C i).family cutoff)
    ((C i).familyDomain cutoff) 0 coeff
  projectionTies : RegularProjectionTiesWithTangents family.projection family.core
    (fun s p => (s, F.embed s p) ∈ W) d
  frozen_tangents : ∀ s p, (s, F.embed s p) ∉ W →
    mvfderiv 𝓘(ℝ, FlagSourcePlane) (family.projection s) p =
      mvfderiv 𝓘(ℝ, FlagSourcePlane) (F.projection s) p
  small_C5 : ∀ k ≤ 5, ∀ z,
    ‖iteratedFDeriv ℝ k (projectedPolynomialMotion e cutoff coeff) z‖ < ε
  core_eq : family.core = F.core
  embed_eq : ∀ s p,
    family.embed s p = F.embed s p + projectedPolynomialMotion e cutoff coeff (s, F.embed s p)
  fixed_outside : ∀ s p, (s, F.embed s p) ∉ W → family.embed s p = F.embed s p
  /-- Open parameter end band containing `0` and `1` where `family` agrees with `F`. -/
  endBand : Set ℝ
  endBand_open : IsOpen endBand
  zero_mem_endBand : (0 : ℝ) ∈ endBand
  one_mem_endBand : (1 : ℝ) ∈ endBand
  fixed_endBand : ∀ s ∈ endBand, family.embed s = F.embed s

namespace MixedSitesPerturbationPackage

/-- Existence of a `MixedSitesPerturbationPackage` for any countable regular
atlas `C` with degree budget `7 ≤ d`. -/
theorem exists_of_atlas [IsManifold 𝓘(ℝ, FlagSourcePlane) ∞ M]
    {ι I : Type*} [Fintype ι] [Countable I]
    (F : FlagFamily M) {r d : ℕ} (C : I → FlagJetChart ι r d 3) (hd : 7 ≤ d)
    (e : (ℝ × FlagAmbientSpace) ≃L[ℝ] EuclideanSpace ℝ ι)
    {W : Set (ℝ × FlagAmbientSpace)}
    (ho : IsOpen W) (hc : IsCompact (closure W)) (hend : closure W ⊆ Ioo (0 : ℝ) 1 ×ˢ univ)
    (hW : ∀ i, ∀ p ∈ (C i).domain, ∀ j, e.symm ((C i).centers p.1 j) ∈ W)
    (hR : ∀ i, (C i).RegularEquation) {ε : ℝ} (hε : 0 < ε) :
    Nonempty (MixedSitesPerturbationPackage F C e W ε) := by
  obtain ⟨b, a, F', hmix, hcrit, hatlas, hproj, hfro, hsmall, hcore, hembed, hout,
    T, hTo, h0, h1, hT⟩ :=
    MixedFlagSites.exists_relative_family_mixedComparisons F C hd e ho hc hend hW hR hε
  exact ⟨⟨b, a, F', hmix, hcrit, hatlas, hproj, hfro, hsmall, hcore, hembed, hout,
    T, hTo, h0, h1, hT⟩⟩

/-- Forget the extra mixed/critical/tangent guarantees to recover a
`RelativeAtlasMotionPackage`. -/
def toRelativeAtlasMotionPackage {ι I : Type*} [Fintype ι]
    {F : FlagFamily M} {r d : ℕ} {C : I → FlagJetChart ι r d 3}
    {e : (ℝ × FlagAmbientSpace) ≃L[ℝ] EuclideanSpace ℝ ι}
    {W : Set (ℝ × FlagAmbientSpace)} {ε : ℝ}
    (P : MixedSitesPerturbationPackage F C e W ε) :
    RelativeAtlasMotionPackage F C e W ε :=
  ⟨P.cutoff, P.coeff, P.family, P.regular_atlas, P.small_C5, P.core_eq, P.embed_eq,
    P.fixed_outside, P.endBand, P.endBand_open, P.zero_mem_endBand, P.one_mem_endBand,
    P.fixed_endBand⟩

/-- At degree budget `9 ≤ d`, the perturbed family `P.family` simultaneously
forbids 5-sheet projection collisions and triple-critical-branch height ties
on the active core. -/
theorem active_codimension_exclusions {ι I : Type*} [Fintype ι]
    {F : FlagFamily M} {r d : ℕ} {C : I → FlagJetChart ι r d 3}
    {e : (ℝ × FlagAmbientSpace) ≃L[ℝ] EuclideanSpace ℝ ι}
    {W : Set (ℝ × FlagAmbientSpace)} {ε : ℝ}
    (P : MixedSitesPerturbationPackage F C e W ε) (hd : 9 ≤ d) :
    (∀ s (x : Fin 5 → M), Injective x → (∀ i, x i ∈ P.family.core) →
      (∀ i, (s, F.embed s (x i)) ∈ W) →
      ¬ ∀ i : Fin 5, P.family.projection s (x i) = P.family.projection s (x 0)) ∧
    (∀ s (x : Fin 5 → M), Injective x → (∀ i, x i ∈ P.family.core) →
      (∀ i, (s, F.embed s (x i)) ∈ W) →
      P.family.projection s (x 1) = P.family.projection s (x 0) →
      P.family.projection s (x 2) = P.family.projection s (x 0) →
      P.family.IsHeightCritical s (x 3) → P.family.IsBranch s (x 4) →
      P.family.height s (x 3) = P.family.height s (x 0) →
      P.family.height s (x 4) ≠ P.family.height s (x 0)) :=
  ⟨fun s x hinj hcore hact hproj =>
      mixedComparisons_no_five_sheet_collision P.mixed hd s x hinj hcore hact hproj,
    fun s x hinj hcore hact ht1 ht2 hcr hbr hh3 hh4 =>
      P.mixed.no_triple_critical_branch hd s x hinj hcore hact ht1 ht2 hcr hbr hh3 hh4⟩

end MixedSitesPerturbationPackage

end MixedSiteExclusions

/-! #### 3.2 Reading-ball coordinates, surface continuation & stationary reading flags -/

section ReadingSourcePackage

/-- Explicit inverse formula of `ballFlagEquiv`. -/
@[simp] theorem ballFlagEquiv_symm_apply (p : FlagAmbientSpace) :
    ballFlagEquiv.symm p = WithLp.toLp 2 ![p.1.1, p.1.2.1, p.1.2.2, p.2] :=
  rfl

/-- `ballFlagCoordinates` is bijective via `ballFlagEquiv`. -/
theorem ballFlagCoordinates_bijective : Bijective ballFlagCoordinates :=
  ballFlagEquiv.bijective

/-- The raw reading-ball surface carrier always lies inside the closed unit
ball `closedBall 0 1`. -/
theorem readingSurface_carrier_subset_closedBall {X : ClosedSmooth4}
    {H : FramedLink → Type} {o : X.Orientation} {c : SurfaceData X}
    (β : E4 → X) (F : Filling H X o c) :
    (readingSurface β F).carrier ⊆ closedBall (0 : E4) 1 :=
  inter_subset_left

/-- The raw reading-ball surface carrier is closed in `E4`. -/
theorem readingSurface_carrier_isClosed {X : ClosedSmooth4}
    {H : FramedLink → Type} {o : X.Orientation} {c : SurfaceData X}
    {β : E4 → X} (hβ : IsBallChart o β) (F : Filling H X o c) :
    IsClosed (readingSurface β F).carrier :=
  (isCompact_readingSurface hβ F).isClosed

/-- Bundled stationary reading flag constructed from a framed filling `F` in
an oriented ball chart `β` (`ReadingFlagSource`). -/
structure StationaryReadingFlagPackage {X : ClosedSmooth4} {H : FramedLink → Type}
    {o : X.Orientation} {c : SurfaceData X} (β : E4 → X) (F : Filling H X o c) where
  /-- Continued smooth 2-manifold source of the reading sheet. -/
  Source : Type
  [topology : TopologicalSpace Source]
  [charts : ChartedSpace FlagSourcePlane Source]
  [manifold : IsManifold 𝓘(ℝ, FlagSourcePlane) ∞ Source]
  /-- Stationary flag family embedding `Source` into `FlagAmbientSpace`. -/
  family : FlagFamily Source
  stationary : ∀ s, family.embed s = family.embed 0
  zero_equation : ∀ s p, F.surface.f (β (ballFlagEquiv.symm (family.embed s p))) = 0
  carrier_eq : ∀ s, family.embed s '' family.core =
    ballFlagCoordinates '' (readingSurface β F).carrier

attribute [instance] StationaryReadingFlagPackage.topology
  StationaryReadingFlagPackage.charts StationaryReadingFlagPackage.manifold

/-- Every oriented ball chart `β` and framed filling `F` canonically produce
a `StationaryReadingFlagPackage β F` whose defining equation vanishes and whose
carrier matches `readingSurface β F` at every time `s : ℝ`. -/
theorem StationaryReadingFlagPackage.exists_of_ballChart {X : ClosedSmooth4}
    {H : FramedLink → Type} {o : X.Orientation} {c : SurfaceData X}
    {β : E4 → X} (hβ : IsBallChart o β) (F : Filling H X o c) :
    Nonempty (StationaryReadingFlagPackage β F) := by
  obtain ⟨M, top, charts, sm, A, hstat, hzero, hcar⟩ := exists_stationary_readingFlag_zero hβ F
  exact ⟨@StationaryReadingFlagPackage.mk X H o c β F M top charts sm A hstat
    (fun s p => by rw [hstat s]; exact hzero p)
    (fun s => by rw [hstat s]; exact hcar)⟩

/-- Cross-leaf bridge (`ReadingFlagSource` × `MixedFlagSites` ×
`FlagAtlasTransversality`): from any oriented ball chart `β` and framed filling
`F`, construct the continued stationary reading flag `A` and apply a countable
relative jet-chart + mixed-site perturbation, retaining the exact raw ball-chart
carrier on open end bands around `0` and `1`. -/
theorem exists_perturbed_readingFlag_mixedComparisons
    {ι I : Type*} [Fintype ι] [Countable I]
    {X : ClosedSmooth4} {H : FramedLink → Type} {o : X.Orientation}
    {c : SurfaceData X} {β : E4 → X} (hβ : IsBallChart o β) (F : Filling H X o c)
    {r d : ℕ} (C : I → FlagJetChart ι r d 3) (hd : 7 ≤ d)
    (e : (ℝ × FlagAmbientSpace) ≃L[ℝ] EuclideanSpace ℝ ι)
    {W : Set (ℝ × FlagAmbientSpace)}
    (ho : IsOpen W) (hc : IsCompact (closure W)) (hend : closure W ⊆ Ioo (0 : ℝ) 1 ×ˢ univ)
    (hW : ∀ i, ∀ p ∈ (C i).domain, ∀ j, e.symm ((C i).centers p.1 j) ∈ W)
    (hR : ∀ i, (C i).RegularEquation) {ε : ℝ} (hε : 0 < ε) :
    ∃ (S : StationaryReadingFlagPackage β F)
      (P : MixedSitesPerturbationPackage S.family C e W ε),
        ∀ s ∈ P.endBand, P.family.embed s '' P.family.core =
          ballFlagCoordinates '' (readingSurface β F).carrier := by
  obtain ⟨S⟩ := StationaryReadingFlagPackage.exists_of_ballChart hβ F
  obtain ⟨P⟩ := MixedSitesPerturbationPackage.exists_of_atlas
    S.family C hd e ho hc hend hW hR hε
  refine ⟨S, P, fun s hs => ?_⟩
  rw [P.core_eq, P.fixed_endBand s hs, S.carrier_eq s]

end ReadingSourcePackage

/-! #### 3.3 `ReadingRotation` path algebra, radial clocks, ambient shells & poles -/

section ReadingRotationAlgebra

/-- The constant identity reading rotation path. -/
def readingRotationRefl : ReadingRotation where
  frame _ := LinearIsometryEquiv.refl ℝ E4
  smooth := contDiff_snd
  initial := rfl

@[simp] theorem readingRotationRefl_frame (t : ℝ) :
    readingRotationRefl.frame t = LinearIsometryEquiv.refl ℝ E4 :=
  rfl

@[simp] theorem readingRotationRefl_slice (a b s : ℝ) (x : E4) :
    readingRotationRefl.slice a b s x = x :=
  rfl

/-- Smooth reparameterization of a `ReadingRotation` by any smooth clock `τ`
fixing `0`. -/
def readingRotationReparam (R : ReadingRotation) (τ : ℝ → ℝ)
    (hτ : ContDiff ℝ ∞ τ) (hτ0 : τ 0 = 0) : ReadingRotation where
  frame s := R.frame (τ s)
  smooth := R.smooth.comp ((hτ.comp contDiff_fst).prodMk contDiff_snd)
  initial := by rw [hτ0, R.initial]

@[simp] theorem readingRotationReparam_frame (R : ReadingRotation) (τ : ℝ → ℝ)
    (hτ : ContDiff ℝ ∞ τ) (hτ0 : τ 0 = 0) (s : ℝ) :
    (readingRotationReparam R τ hτ hτ0).frame s = R.frame (τ s) :=
  rfl

/-- Radial clock properties: vanishing at `s = 0`, exact inner/outer values,
radial invariance, and interval containment for `0 ≤ s`. -/
@[simp] theorem readingRotation_clock_zero (a b : ℝ) (x : E4) :
    ReadingRotation.clock a b 0 x = 0 := by
  simp [ReadingRotation.clock]

theorem readingRotation_clock_inner {a b : ℝ} (hab : a < b) (s : ℝ) {x : E4}
    (hx : ‖x‖ ^ 2 ≤ a) : ReadingRotation.clock a b s x = s := by
  simp [ReadingRotation.clock, Real.smoothTransition.one_of_one_le
    ((one_le_div (sub_pos.mpr hab)).mpr (sub_le_sub_left hx b))]

theorem readingRotation_clock_outer {a b : ℝ} (hab : a < b) (s : ℝ) {x : E4}
    (hx : b ≤ ‖x‖ ^ 2) : ReadingRotation.clock a b s x = 0 := by
  simp [ReadingRotation.clock, Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx) (sub_nonneg.mpr hab.le))]

theorem readingRotation_clock_eq_of_norm_eq (a b s : ℝ) {x y : E4} (h : ‖x‖ = ‖y‖) :
    ReadingRotation.clock a b s x = ReadingRotation.clock a b s y := by
  simp [ReadingRotation.clock, h]

theorem readingRotation_clock_mem_Icc_of_nonneg (a b : ℝ) {s : ℝ} (hs : 0 ≤ s) (x : E4) :
    ReadingRotation.clock a b s x ∈ Icc 0 s := by
  unfold ReadingRotation.clock
  constructor
  · exact mul_nonneg hs (Real.smoothTransition.nonneg _)
  · calc
      s * Real.smoothTransition ((b - ‖x‖ ^ 2) / (b - a)) ≤ s * 1 :=
        mul_le_mul_of_nonneg_left (Real.smoothTransition.le_one _) hs
      _ = s := mul_one s

/-- Basic algebraic & geometric invariances of `ReadingRotation.slice`. -/
@[simp] theorem readingRotation_slice_zero_time (R : ReadingRotation) (a b : ℝ) (x : E4) :
    R.slice a b 0 x = x := by
  change (R.frame (ReadingRotation.clock a b 0 x)).symm x = x
  simp [R.initial]; rfl

@[simp] theorem readingRotation_slice_zero_vec (R : ReadingRotation) (a b s : ℝ) :
    R.slice a b s 0 = 0 := by
  change (R.frame (ReadingRotation.clock a b s 0)).symm 0 = 0
  exact map_zero _

theorem readingRotation_slice_symm_apply (R : ReadingRotation) (a b s : ℝ) (x : E4) :
    (R.slice a b s).symm x = R.frame (ReadingRotation.clock a b s x) x :=
  rfl

theorem readingRotation_norm_slice_symm (R : ReadingRotation) (a b s : ℝ) (x : E4) :
    ‖(R.slice a b s).symm x‖ = ‖x‖ :=
  (R.frame (ReadingRotation.clock a b s x)).norm_map x

theorem readingRotation_slice_symm_inner (R : ReadingRotation) {a b : ℝ} (hab : a < b)
    (s : ℝ) {x : E4} (hx : ‖x‖ ^ 2 ≤ a) :
    (R.slice a b s).symm x = R.frame s x := by
  change R.frame (ReadingRotation.clock a b s x) x = R.frame s x
  rw [readingRotation_clock_inner hab s hx]

theorem readingRotation_slice_symm_outer (R : ReadingRotation) {a b : ℝ} (hab : a < b)
    (s : ℝ) {x : E4} (hx : b ≤ ‖x‖ ^ 2) :
    (R.slice a b s).symm x = x := by
  change R.frame (ReadingRotation.clock a b s x) x = x
  rw [readingRotation_clock_outer hab s hx, R.initial]
  rfl

/-- Every `R.slice a b s` preserves every closed ball, open ball, and sphere
centred at the origin in `E4`. -/
theorem readingRotation_slice_mem_closedBall_iff (R : ReadingRotation) (a b s r : ℝ) (x : E4) :
    R.slice a b s x ∈ closedBall (0 : E4) r ↔ x ∈ closedBall (0 : E4) r := by
  simp only [mem_closedBall_zero_iff, R.norm_slice]

theorem readingRotation_slice_mem_ball_iff (R : ReadingRotation) (a b s r : ℝ) (x : E4) :
    R.slice a b s x ∈ ball (0 : E4) r ↔ x ∈ ball (0 : E4) r := by
  simp only [mem_ball_zero_iff, R.norm_slice]

theorem readingRotation_slice_mem_sphere_iff (R : ReadingRotation) (a b s r : ℝ) (x : E4) :
    R.slice a b s x ∈ sphere (0 : E4) r ↔ x ∈ sphere (0 : E4) r := by
  simp only [mem_sphere_zero_iff_norm, R.norm_slice]

/-- Bundled ambient transition shell realizing a `ReadingRotation` inside an
open neighbourhood `V` of `β '' closedBall 0 1` (`FlagRotation`). -/
structure AmbientShellPackage {X : ClosedSmooth4}
    (R : ReadingRotation) (β : E4 → X) (V : Set X) where
  /-- Inner rigid-rotation radius (`1 < innerRadius`). -/
  innerRadius : ℝ
  /-- Outer support radius (`innerRadius < outerRadius`). -/
  outerRadius : ℝ
  one_lt_inner : 1 < innerRadius
  inner_lt_outer : innerRadius < outerRadius
  compact_outer : IsCompact (β '' closedBall 0 outerRadius)
  outer_subset : β '' closedBall 0 outerRadius ⊆ V
  /-- Ambient 4-manifold diffeotopy realizing the shell transition. -/
  diffeotopy : Diffeotopy (𝓡 4) ∞ X
  inner_rigid : ∀ t z, z ∈ closedBall 0 innerRadius →
    diffeotopy (t, β z) = β ((R.frame t).symm z)
  shell_formula : ∀ t z, z ∈ closedBall 0 outerRadius →
    diffeotopy (t, β z) = β (R.slice (innerRadius ^ 2) (outerRadius ^ 2) t z)
  fixed_outside : ∀ t x, x ∉ β '' closedBall 0 outerRadius → diffeotopy (t, x) = x

namespace AmbientShellPackage

/-- Every oriented ball chart `β` and open neighbourhood `V ⊇ β '' closedBall 0 1`
admits an `AmbientShellPackage` for any `ReadingRotation`. -/
theorem exists_of_ballChart {X : ClosedSmooth4} {o : X.Orientation} {β : E4 → X}
    (R : ReadingRotation) (hβ : IsBallChart o β) {V : Set X} (hV : IsOpen V)
    (hcover : β '' closedBall 0 1 ⊆ V) :
    Nonempty (AmbientShellPackage R β V) := by
  obtain ⟨u, w, hu, huw, hcomp, hsub, Φ, hinner, hshell, hout⟩ :=
    R.exists_ambient_shell hβ hV hcover
  exact ⟨⟨u, w, hu, huw, hcomp, hsub, Φ, hinner, hshell, hout⟩⟩

/-- On the entire closed unit ball `closedBall 0 1`, the ambient shell realizes
the exact rigid inverse rotation `β ((R.frame t).symm z)`. -/
theorem unitBall_rigid {X : ClosedSmooth4}
    {R : ReadingRotation} {β : E4 → X} {V : Set X}
    (P : AmbientShellPackage R β V) (t : unitInterval) {z : E4} (hz : z ∈ closedBall 0 1) :
    P.diffeotopy (t, β z) = β ((R.frame t).symm z) :=
  P.inner_rigid t z (closedBall_subset_closedBall P.one_lt_inner.le hz)

/-- Outside `V`, the ambient shell is the identity at all times. -/
theorem fixed_compl_V {X : ClosedSmooth4}
    {R : ReadingRotation} {β : E4 → X} {V : Set X}
    (P : AmbientShellPackage R β V) (t : unitInterval) {x : X} (hx : x ∉ V) :
    P.diffeotopy (t, x) = x :=
  P.fixed_outside t x fun hm => hx (P.outer_subset hm)

end AmbientShellPackage

/-- Extract a concrete common reference pole on the unit 3-sphere avoiding
countably many framed links along countably many reading-rotation paths
(`FlagRotation`). -/
theorem exists_common_pole_avoiding {ι : Type*} [Countable ι]
    (frames : ι → ReadingRotation) (links : ι → FramedLink) :
    ∃ p : sphere (0 : E4) 1, ∀ i s, (frames i).frame s p ∉ linkSupport (links i) := by
  have hne : Nonempty (sphere (0 : E4) 1) :=
    ⟨⟨WithLp.toLp 2 ![1, 0, 0, 0], by
      rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq]
      norm_num [Fin.sum_univ_four]⟩⟩
  exact (ReadingRotation.dense_common_poles frames links).nonempty

end ReadingRotationAlgebra

/-- Section 3 Synthesis Theorem: unifies `MixedFlagSites`, `ReadingFlagSource`,
and `FlagRotation` — starting from any determinant-1 orthogonal endpoint `Q`,
oriented ball chart `β`, open neighbourhood `V`, and framed filling `F`,
simultaneously constructs an end-banded `ReadingRotation` reaching `Q`, an
`AmbientShellPackage` in `V`, a perturbed reading flag with `MixedComparisons`
and exact end-band carrier, and a common reference pole avoiding any countable
family of links. -/
theorem section3_mixed_sites_reading_rotation_synthesis
    {ι I J : Type*} [Fintype ι] [Countable I] [Countable J]
    {X : ClosedSmooth4} {H : FramedLink → Type} {o : X.Orientation}
    {c : SurfaceData X} {β : E4 → X} (hβ : IsBallChart o β) (F : Filling H X o c)
    {V : Set X} (hV : IsOpen V) (hcover : β '' closedBall 0 1 ⊆ V)
    (Q : E4 ≃ₗᵢ[ℝ] E4) (hQ : (LinearEquiv.det Q.toLinearEquiv : ℝ) = 1)
    (links : J → FramedLink)
    {r d : ℕ} (C : I → FlagJetChart ι r d 3) (hd : 9 ≤ d)
    (e : (ℝ × FlagAmbientSpace) ≃L[ℝ] EuclideanSpace ℝ ι)
    {W : Set (ℝ × FlagAmbientSpace)}
    (ho : IsOpen W) (hc : IsCompact (closure W)) (hend : closure W ⊆ Ioo (0 : ℝ) 1 ×ˢ univ)
    (hW : ∀ i, ∀ p ∈ (C i).domain, ∀ j, e.symm ((C i).centers p.1 j) ∈ W)
    (hR : ∀ i, (C i).RegularEquation) {ε : ℝ} (hε : 0 < ε) :
    ∃ (R : ReadingRotation),
      (∀ s ≤ (1 / 4 : ℝ), R.frame s = LinearIsometryEquiv.refl ℝ E4) ∧
      (∀ s ≥ (3 / 4 : ℝ), R.frame s = Q) ∧
      (∀ s, IsBallChart o (β ∘ R.frame s)) ∧
      Nonempty (AmbientShellPackage R β V) ∧
      (∃ p : sphere (0 : E4) 1, ∀ j s, R.frame s p ∉ linkSupport (links j)) ∧
      ∃ (S : StationaryReadingFlagPackage β F)
        (P : MixedSitesPerturbationPackage S.family C e W ε),
          (∀ s ∈ P.endBand, P.family.embed s '' P.family.core =
            ballFlagCoordinates '' (readingSurface β F).carrier) ∧
          (∀ s (x : Fin 5 → S.Source), Injective x → (∀ i, x i ∈ P.family.core) →
            (∀ i, (s, S.family.embed s (x i)) ∈ W) →
            ¬ ∀ i : Fin 5, P.family.projection s (x i) = P.family.projection s (x 0)) := by
  obtain ⟨R, hR0, hR1⟩ := ReadingRotation.exists_with_end_bands Q hQ
  obtain ⟨S, P, hcar⟩ := exists_perturbed_readingFlag_mixedComparisons
    hβ F C (by omega) e ho hc hend hW hR hε
  obtain ⟨p, hp⟩ := exists_common_pole_avoiding (fun _ : J => R) links
  exact ⟨R, hR0, hR1, fun s => R.reframe_chart hβ s,
    AmbientShellPackage.exists_of_ballChart R hβ hV hcover, ⟨p, hp⟩, S, P, hcar,
    (P.active_codimension_exclusions hd).1⟩

end MixedReadingRotation

/-! ### Section 4: Flag Change, Enlarged Shell Reading Cores & Shell Endpoint Realizations -/

section FlagChangeShellEndpoints

/-! #### 4.1 Retiming functoriality, collared flag-change families & endpoint moves -/

section RetimeAndFlagChange

variable {M : Type*} [TopologicalSpace M] [ChartedSpace FlagSourcePlane M]

/-- Retiming by the identity preserves `embed` verbatim. -/
theorem flagFamily_retime_id (A : FlagFamily M) :
    (A.retime id contDiff_id).embed = A.embed :=
  rfl

/-- Retiming is contravariantly functorial under smooth clock composition. -/
theorem flagFamily_retime_comp (A : FlagFamily M) {τ₁ τ₂ : ℝ → ℝ}
    (h₁ : ContDiff ℝ ∞ τ₁) (h₂ : ContDiff ℝ ∞ τ₂) :
    ((A.retime τ₁ h₁).retime τ₂ h₂).embed = (A.retime (τ₁ ∘ τ₂) (h₁.comp h₂)).embed :=
  rfl

/-- Retiming preserves the compact source core verbatim. -/
@[simp] theorem flagFamily_retime_core (A : FlagFamily M) (τ : ℝ → ℝ) (hτ : ContDiff ℝ ∞ τ) :
    (A.retime τ hτ).core = A.core :=
  rfl

/-- Retiming a stationary family leaves every slice equal to `A.embed 0`. -/
theorem flagFamily_retime_stationary (A : FlagFamily M) (hstat : ∀ s, A.embed s = A.embed 0)
    (τ : ℝ → ℝ) (hτ : ContDiff ℝ ∞ τ) (s : ℝ) :
    (A.retime τ hτ).embed s = A.embed 0 :=
  hstat (τ s)

/-- `ReadingRotation.family` preserves the compact source core verbatim. -/
@[simp] theorem readingRotation_family_core (R : ReadingRotation) (a b : ℝ) (A : FlagFamily M) :
    (R.family a b A).core = A.core :=
  rfl

/-- At parameter `0`, `ReadingRotation.family` agrees identically with `A.embed 0`. -/
theorem readingRotation_family_embed_zero (R : ReadingRotation) (a b : ℝ) (A : FlagFamily M) :
    (R.family a b A).embed 0 = A.embed 0 := by
  funext p
  change ballFlagEquiv (R.slice a b 0 (ballFlagEquiv.symm (A.embed 0 p))) = A.embed 0 p
  rw [readingRotation_slice_zero_time, ballFlagEquiv.apply_symm_apply]

/-- On the initial collar `s ≤ 1 / 4`, `R.collaredFamily a b A` equals `A.embed 0`. -/
theorem readingRotation_collaredFamily_embed_initial (R : ReadingRotation) (a b : ℝ)
    (A : FlagFamily M) {s : ℝ} (hs : s ≤ (1 / 4 : ℝ)) :
    (R.collaredFamily a b A).embed s = A.embed 0 :=
  ((R.collaredFamily_end_bands a b A).1 s hs).trans (readingRotation_family_embed_zero R a b A)

/-- On the terminal collar `3 / 4 ≤ s`, `R.collaredFamily a b A` equals
`(R.family a b A).embed 1`. -/
theorem readingRotation_collaredFamily_embed_terminal (R : ReadingRotation) (a b : ℝ)
    (A : FlagFamily M) {s : ℝ} (hs : (3 / 4 : ℝ) ≤ s) :
    (R.collaredFamily a b A).embed s = (R.family a b A).embed 1 :=
  (R.collaredFamily_end_bands a b A).2 s hs

/-- For `1 < b` and a stationary family `A` covering `closedBall 0 1 ∩ β ⁻¹' Z`,
the initial collar of `R.collaredFamily 1 b A` reads `β` and the terminal collar
reads `β ∘ R.frame 1` (`FlagChange`). -/
theorem readingRotation_collaredFamily_carrier_ends (R : ReadingRotation) {b : ℝ} (hb : 1 < b)
    (A : FlagFamily M) (hstat : ∀ t, A.embed t = A.embed 0)
    {Y : Type*} {β : E4 → Y} {Z : Set Y}
    (hA : A.embed 0 '' A.core = ballFlagCoordinates '' (closedBall 0 1 ∩ β ⁻¹' Z)) :
    (∀ s ≤ (1 / 4 : ℝ), (R.collaredFamily 1 b A).embed s '' (R.collaredFamily 1 b A).core =
      ballFlagCoordinates '' (closedBall 0 1 ∩ β ⁻¹' Z)) ∧
    (∀ s ≥ (3 / 4 : ℝ), (R.collaredFamily 1 b A).embed s '' (R.collaredFamily 1 b A).core =
      ballFlagCoordinates '' (closedBall 0 1 ∩ (β ∘ R.frame 1) ⁻¹' Z)) := by
  refine ⟨fun s hs => ?_, fun s hs => ?_⟩
  · change (R.collaredFamily 1 b A).embed s '' A.core = _
    rw [readingRotation_collaredFamily_embed_initial R 1 b A hs, hA]
  · change (R.collaredFamily 1 b A).embed s '' A.core = _
    rw [readingRotation_collaredFamily_embed_terminal R 1 b A hs]
    exact R.family_carrier hb A 1 (by rw [hstat 1, hA])

/-- Symmetry of the Design B flag-change move equivalence (`FlagChange`). -/
theorem flag_change_by_moves_symm {X : ClosedSmooth4} {H : FramedLink → Type}
    {o : X.Orientation} {c : SurfaceData X} {S : Syntax.{0, v} (Filling H X o c)}
    {b₀ b₁ : BallReadingContext S}
    (T₀ : BallMovieTargets S b₀.admissible b₀.adapted b₀.representsRel b₀.localStep
      b₀.chart b₀.collars)
    (T₁ : BallMovieTargets S b₁.admissible b₁.adapted b₁.representsRel b₁.localStep
      b₁.chart b₁.collars)
    {F : Filling H X o c} {h₀ : b₀.admissible F} {h₁ : b₁.admissible F}
    {p : b₀.syntaxIn.Presentation} {q : b₁.syntaxIn.Presentation}
    (hp : b₀.syntaxIn.represents p ⟨F, h₀⟩) (hq : b₁.syntaxIn.represents q ⟨F, h₁⟩)
    {R : ReadingRotation} {a b : ℝ} {A : FlagFamily M} {catalogue : FlagModelCatalogue}
    (D : FlagChangeReading S (R.collaredFamily a b A) catalogue)
    (left : ∀ h, ∃ hadapt, b₀.syntaxIn.represents ⟨D.read 0 h, hadapt⟩ ⟨F, h₀⟩)
    (right : ∀ h, ∃ hadapt, b₁.syntaxIn.represents ⟨D.read 1 h, hadapt⟩ ⟨F, h₁⟩) :
    Relation.EqvGen S.step q.val p.val :=
  (flag_change_by_moves T₀ T₁ hp hq D left right).symm

end RetimeAndFlagChange

/-! #### 4.2 Reading windows, radial-band invariance & enlarged shell reading cores -/

section ShellReadingCore

variable {M : Type*} [TopologicalSpace M] [ChartedSpace FlagSourcePlane M]

/-- Lattice and monotonicity algebra for `FlagFamily.readingWindow` (`FlagShellCore`). -/
theorem readingWindow_subset_core (A : FlagFamily M) (s : ℝ) (W : Set E4) :
    A.readingWindow s W ⊆ A.core :=
  inter_subset_left

@[simp] theorem readingWindow_univ (A : FlagFamily M) (s : ℝ) :
    A.readingWindow s univ = A.core := by
  ext p
  simp [FlagFamily.mem_readingWindow]

@[simp] theorem readingWindow_empty (A : FlagFamily M) (s : ℝ) :
    A.readingWindow s ∅ = ∅ := by
  ext p
  simp [FlagFamily.mem_readingWindow]

theorem readingWindow_mono (A : FlagFamily M) (s : ℝ) {W₁ W₂ : Set E4} (h : W₁ ⊆ W₂) :
    A.readingWindow s W₁ ⊆ A.readingWindow s W₂ :=
  fun _ hp => FlagFamily.mem_readingWindow.mpr
    ⟨(FlagFamily.mem_readingWindow.mp hp).1, h (FlagFamily.mem_readingWindow.mp hp).2⟩

theorem readingWindow_inter (A : FlagFamily M) (s : ℝ) (W₁ W₂ : Set E4) :
    A.readingWindow s (W₁ ∩ W₂) = A.readingWindow s W₁ ∩ A.readingWindow s W₂ := by
  ext p
  simp [FlagFamily.mem_readingWindow, and_assoc, and_left_comm]

theorem readingWindow_union (A : FlagFamily M) (s : ℝ) (W₁ W₂ : Set E4) :
    A.readingWindow s (W₁ ∪ W₂) = A.readingWindow s W₁ ∪ A.readingWindow s W₂ := by
  ext p
  simp [FlagFamily.mem_readingWindow, and_or_left]

theorem readingWindow_retime (A : FlagFamily M) (τ : ℝ → ℝ) (hτ : ContDiff ℝ ∞ τ)
    (s : ℝ) (W : Set E4) :
    (A.retime τ hτ).readingWindow s W = A.readingWindow (τ s) W :=
  rfl

/-- Closed balls, spheres, and closed annuli always cut out compact source windows. -/
theorem readingWindow_closedBall_compact (A : FlagFamily M) (s r : ℝ) :
    IsCompact (A.readingWindow s (closedBall (0 : E4) r)) :=
  A.compact_readingWindow s isClosed_closedBall

theorem readingWindow_sphere_compact (A : FlagFamily M) (s r : ℝ) :
    IsCompact (A.readingWindow s (sphere (0 : E4) r)) :=
  A.compact_readingWindow s isClosed_sphere

theorem readingWindow_annulus_compact (A : FlagFamily M) (s r₁ r₂ : ℝ) :
    IsCompact (A.readingWindow s {z : E4 | ‖z‖ ∈ Icc r₁ r₂}) :=
  A.compact_readingWindow s (isClosed_Icc.preimage continuous_norm)

/-- Under a collared reading rotation of a stationary input sheet, the inner
closed ball, the gluing sphere, and the closed transition annulus all keep
the exact same source points at every time `s : ℝ` (`FlagShellCore`). -/
theorem collaredFamily_standard_radial_windows (R : ReadingRotation) (a b : ℝ)
    (A : FlagFamily M) (hA : ∀ t, A.embed t = A.embed 0) (s r₁ r₂ : ℝ) :
    (R.collaredFamily a b A).readingWindow s (closedBall (0 : E4) r₁) =
      A.readingWindow 0 (closedBall (0 : E4) r₁) ∧
    (R.collaredFamily a b A).readingWindow s (sphere (0 : E4) 1) =
      A.readingWindow 0 (sphere (0 : E4) 1) ∧
    (R.collaredFamily a b A).readingWindow s {z : E4 | ‖z‖ ∈ Icc r₁ r₂} =
      A.readingWindow 0 {z : E4 | ‖z‖ ∈ Icc r₁ r₂} := by
  refine ⟨?_, ?_, R.collaredFamily_radial_window a b A hA s (Icc r₁ r₂)⟩
  · have hcb : closedBall (0 : E4) r₁ = {z : E4 | ‖z‖ ∈ Iic r₁} := by
      ext z; simp
    rw [hcb]
    exact R.collaredFamily_radial_window a b A hA s (Iic r₁)
  · have hsp : sphere (0 : E4) 1 = {z : E4 | ‖z‖ ∈ ({1} : Set ℝ)} := by
      ext z; simp
    rw [hsp]
    exact R.collaredFamily_radial_window a b A hA s {1}

/-- Bundled enlarged shell reading core for a `ReadingRotation` with squared
cutoffs `a < b < 1` in an oriented ball chart `β` (`FlagShellCore`). -/
structure ShellReadingCorePackage {X : ClosedSmooth4} {H : FramedLink → Type}
    {o : X.Orientation} {c : SurfaceData X}
    (R : ReadingRotation) (β : E4 → X) (F : Filling H X o c) (a b : ℝ) where
  /-- Ambient diffeotopy supported inside `β '' closedBall 0 (Real.sqrt b)`. -/
  diffeotopy : Diffeotopy (𝓡 4) ∞ X
  match_unitBall : ∀ t z, z ∈ closedBall 0 1 → diffeotopy (t, β z) = β (R.slice a b t z)
  match_inner : ∀ t z, ‖z‖ ^ 2 ≤ a → diffeotopy (t, β z) = β ((R.frame t).symm z)
  fixed_outer : ∀ t x, x ∉ β '' closedBall 0 (Real.sqrt b) → diffeotopy (t, x) = x
  /-- Continued smooth 2-manifold source for the enlarged reading ball. -/
  Source : Type
  [topology : TopologicalSpace Source]
  [charts : ChartedSpace FlagSourcePlane Source]
  [manifold : IsManifold 𝓘(ℝ, FlagSourcePlane) ∞ Source]
  /-- Stationary flag family of the unperturbed reading surface. -/
  stationaryFamily : FlagFamily Source
  stationary : ∀ s, stationaryFamily.embed s = stationaryFamily.embed 0
  core_carrier : stationaryFamily.embed 0 '' stationaryFamily.core =
    ballFlagCoordinates '' (readingSurface β F).carrier
  window_realization : ∀ s : ℝ, ∀ W : Set E4,
    let t : unitInterval := ⟨collaredSmoothTransition s, collaredSmoothTransition_mem s⟩
    let B := R.collaredFamily a b stationaryFamily
    let G := F.surface.map (diffeotopy.timeSlice t).toEquiv
    B.embed s '' B.readingWindow s W =
      ballFlagCoordinates '' ((closedBall 0 1 ∩ β ⁻¹' G.carrier) ∩ W)
  normal_realization : ∀ s : ℝ, ∀ z ∈ closedBall (0 : E4) 1,
    let t : unitInterval := ⟨collaredSmoothTransition s, collaredSmoothTransition_mem s⟩
    let G := F.surface.map (diffeotopy.timeSlice t).toEquiv
    ((readingSurface β F).map (R.slice a b t).toEquiv).f z = G.f (β z)

attribute [instance] ShellReadingCorePackage.topology
  ShellReadingCorePackage.charts ShellReadingCorePackage.manifold

/-- Every `ReadingRotation`, oriented ball chart `β`, framed filling `F`, and
squared shell cutoffs `a < b < 1` admit a `ShellReadingCorePackage`. -/
theorem ShellReadingCorePackage.exists_of_cutoffs {X : ClosedSmooth4} {H : FramedLink → Type}
    {o : X.Orientation} {c : SurfaceData X}
    (R : ReadingRotation) {β : E4 → X} (hβ : IsBallChart o β) (F : Filling H X o c)
    {a b : ℝ} (hab : a < b) (hb : b < 1) :
    Nonempty (ShellReadingCorePackage R β F a b) := by
  obtain ⟨Φ, hΦ, hinner, hfix, M, top, charts, sm, A, hstat, hcar, hreal⟩ :=
    R.exists_shell_reading_core hβ F hab hb
  exact ⟨@ShellReadingCorePackage.mk X H o c R β F a b Φ hΦ hinner hfix M top charts sm A
    hstat hcar (fun s W => (hreal s).1 W) (fun s z hz => (hreal s).2 z hz)⟩

end ShellReadingCore

/-! #### 4.3 Shell endpoints, stationary exteriors & three-regime input classification -/

section ShellEndpoints

variable {X : ClosedSmooth4} {H : FramedLink → Type} {o : X.Orientation}
  {c : SurfaceData X} {S : Syntax.{0, v} (Filling H X o c)}

/-- On the initial band `s ≤ 1 / 4`, `shellFilling F Φ s` has surface `F.surface`;
on the terminal band `3 / 4 ≤ s`, it has surface `(move F Φ).surface`. -/
theorem shellFilling_surface_ends (F : Filling H X o c) (Φ : Diffeotopy (𝓡 4) ∞ X) :
    (∀ s ≤ (1 / 4 : ℝ), (shellFilling F Φ s).surface = F.surface) ∧
    (∀ s ≥ (3 / 4 : ℝ), (shellFilling F Φ s).surface = (move F Φ).surface) :=
  ⟨fun _ hs => congrArg Filling.surface (shellFilling_eq_initial F Φ hs),
   fun _ hs => congrArg Filling.surface (shellFilling_eq_terminal F Φ hs)⟩

/-- Monotonicity of `shellFilling_agrees_on_fixed` under shrinking the fixed set. -/
theorem shellFilling_agrees_on_subset (F : Filling H X o c) (Φ : Diffeotopy (𝓡 4) ∞ X)
    {U V : Set X} (hVU : V ⊆ U) (fixed : ∀ t x, x ∈ U → Φ (t, x) = x) (s : ℝ) :
    AgreeOn (shellFilling F Φ s).surface F.surface V :=
  fun x hx => shellFilling_agrees_on_fixed F Φ fixed s x (hVU hx)

/-- Bundled exterior invariance package for a shell diffeotopy fixing the
complement of `β '' closedBall 0 (Real.sqrt b)` (`FlagShellEndpoints`). -/
structure ShellExteriorPackage (β : E4 → X) (b : ℝ)
    (F : Filling H X o c) (Φ : Diffeotopy (𝓡 4) ∞ X) : Prop where
  exterior_open : IsOpen (β '' closedBall (0 : E4) (Real.sqrt b))ᶜ
  gluing_sphere_mem : β '' sphere (0 : E4) 1 ⊆ (β '' closedBall (0 : E4) (Real.sqrt b))ᶜ
  sameGerm_all_times : ∀ s : ℝ,
    ((shellFilling F Φ s).surface.restrictRegion
      (β '' closedBall (0 : E4) (Real.sqrt b))ᶜ).SameGerm
      (F.surface.restrictRegion (β '' closedBall (0 : E4) (Real.sqrt b))ᶜ)
  exterior_inputs : ∀ i : Fin F.n,
    F.chart i '' closedBall 0 1 ⊆ (β '' closedBall (0 : E4) (Real.sqrt b))ᶜ →
    ∀ s : ℝ, (shellFilling F Φ s).tag i = F.tag i ∧
      (shellFilling F Φ s).chart i =ᶠ[𝓝ˢ (closedBall (0 : E4) 1)] F.chart i
  product_collars_preserved : ∀ (B : BallReadingContext S),
    B.HasProductCollars F →
    closure (B.collars : Set X) ⊆ (β '' closedBall (0 : E4) (Real.sqrt b))ᶜ →
    (∀ P ∈ B.productPatches, B.chart.val '' P.tube ⊆ (β '' closedBall (0 : E4) (Real.sqrt b))ᶜ) →
    ∀ s : ℝ, B.HasProductCollars (shellFilling F Φ s)

/-- Every shell diffeotopy fixed outside `β '' closedBall 0 (Real.sqrt b)`
with `b < 1` carries the complete `ShellExteriorPackage`. -/
theorem shellExteriorPackage_of_fixed {β : E4 → X} (hβ : IsBallChart o β)
    {b : ℝ} (hb : b < 1) (F : Filling H X o c) (Φ : Diffeotopy (𝓡 4) ∞ X)
    (fixed : ∀ t x, x ∉ β '' closedBall 0 (Real.sqrt b) → Φ (t, x) = x) :
    ShellExteriorPackage (S := S) β b F Φ := by
  obtain ⟨hopen, hsph, hgerm⟩ := shellFilling_exterior hβ hb F Φ fixed
  exact ⟨hopen, hsph, hgerm,
    fun i hi s => shellFilling_chart_germ_exterior F Φ hopen fixed i hi s,
    fun B hprod hcol htub s =>
      B.hasProductCollars_shellFilling hprod Φ fixed hcol htub s⟩

/-- Three-regime classification of input-ball chart germs and dependent tags
throughout a `ShellReadingCorePackage`: exterior inputs stay fixed, enlarged-ball
inputs factor and follow `R.slice`, and rigid-interior inputs factor and follow
the pure rigid inverse frame `(R.frame (collaredSmoothTransition s)).symm`
(`FlagShellCore` × `FlagShellEndpoints`). -/
structure ShellInputGermsClassification (R : ReadingRotation) (β : E4 → X)
    (F : Filling H X o c) (Φ : Diffeotopy (𝓡 4) ∞ X) (a b : ℝ) : Prop where
  exterior_regime : ∀ i : Fin F.n,
    F.chart i '' closedBall 0 1 ⊆ (β '' closedBall (0 : E4) (Real.sqrt b))ᶜ →
    ∀ s : ℝ, (shellFilling F Φ s).tag i = F.tag i ∧
      (shellFilling F Φ s).chart i =ᶠ[𝓝ˢ (closedBall (0 : E4) 1)] F.chart i
  transition_regime : ∀ i : Fin F.n,
    F.chart i '' closedBall 0 1 ⊆ β '' ball 0 1 →
    ∃ γ : E4 → E4, IsBallChart stdOrientation γ ∧ γ '' closedBall 0 1 ⊆ ball 0 1 ∧
      ∀ s : ℝ, (shellFilling F Φ s).tag i = F.tag i ∧
        (shellFilling F Φ s).chart i =ᶠ[𝓝ˢ (closedBall (0 : E4) 1)]
          fun y => β (R.slice a b (collaredSmoothTransition s) (γ y))
  rigid_interior_regime : ∀ (i : Fin F.n) {ρ : ℝ}, ρ ≤ 1 → ρ ^ 2 ≤ a →
    F.chart i '' closedBall 0 1 ⊆ β '' ball 0 ρ →
    ∃ γ : E4 → E4, IsBallChart stdOrientation γ ∧ γ '' closedBall 0 1 ⊆ ball 0 ρ ∧
      ∀ s : ℝ, (shellFilling F Φ s).tag i = F.tag i ∧
        (shellFilling F Φ s).chart i =ᶠ[𝓝ˢ (closedBall (0 : E4) 1)]
          fun y => β ((R.frame (collaredSmoothTransition s)).symm (γ y))

/-- Every `ShellReadingCorePackage R β F a b` with `b < 1` satisfies the full
three-regime `ShellInputGermsClassification`. -/
theorem ShellReadingCorePackage.inputGermsClassification
    {R : ReadingRotation} {β : E4 → X} (hβ : IsBallChart o β) {F : Filling H X o c}
    {a b : ℝ} (hb : b < 1) (C : ShellReadingCorePackage R β F a b) :
    ShellInputGermsClassification R β F C.diffeotopy a b where
  exterior_regime := by
    have hopen := (shellFilling_exterior hβ hb F C.diffeotopy C.fixed_outer).1
    exact fun i hi s => shellFilling_chart_germ_exterior F C.diffeotopy hopen C.fixed_outer i hi s
  transition_regime := fun i hi =>
    R.exists_shellFilling_chart_germ hβ F C.diffeotopy C.match_unitBall i hi
  rigid_interior_regime := by
    intro i ρ hρ hρa hi
    exact R.exists_shellFilling_chart_germ_inner hβ F C.diffeotopy hρ hρa C.match_inner i hi

/-- Section 4 Synthesis Theorem: unifies `FlagChange`, `FlagShellCore`,
`FlagShellEndpoints`, `MixedFlagSites`, and `FlagAtlasTransversality` —
from any `ReadingRotation`, oriented ball chart `β`, framed filling `F`, and
cutoffs `a < b < 1`, builds the `ShellReadingCorePackage`, the
`ShellExteriorPackage`, the three-regime `ShellInputGermsClassification`, and a
small relative `MixedSitesPerturbationPackage` of the collared shell family
preserving both end bands (`s = 0` matching `F`, `s = 1` matching `move F Φ`). -/
theorem section4_flag_change_shell_core_endpoints_synthesis
    {ι I : Type*} [Fintype ι] [Countable I]
    (R : ReadingRotation) {β : E4 → X} (hβ : IsBallChart o β) (F : Filling H X o c)
    {a b : ℝ} (hab : a < b) (hb : b < 1)
    {r d : ℕ} (C : I → FlagJetChart ι r d 3) (hd : 9 ≤ d)
    (e : (ℝ × FlagAmbientSpace) ≃L[ℝ] EuclideanSpace ℝ ι)
    {W : Set (ℝ × FlagAmbientSpace)}
    (ho : IsOpen W) (hc : IsCompact (closure W)) (hend : closure W ⊆ Ioo (0 : ℝ) 1 ×ˢ univ)
    (hW : ∀ i, ∀ p ∈ (C i).domain, ∀ j, e.symm ((C i).centers p.1 j) ∈ W)
    (hR : ∀ i, (C i).RegularEquation) {ε : ℝ} (hε : 0 < ε) :
    ∃ (core : ShellReadingCorePackage R β F a b),
      ShellExteriorPackage (S := S) β b F core.diffeotopy ∧
      ShellInputGermsClassification R β F core.diffeotopy a b ∧
      (∀ s ≤ (1 / 4 : ℝ), shellFilling F core.diffeotopy s = F) ∧
      (∀ s ≥ (3 / 4 : ℝ), shellFilling F core.diffeotopy s = move F core.diffeotopy) ∧
      let B := R.collaredFamily a b core.stationaryFamily
      ∃ (P : MixedSitesPerturbationPackage B C e W ε),
        (∀ s ∈ P.endBand, P.family.embed s = B.embed s) ∧
        (P.family.embed 0 '' P.family.core =
          ballFlagCoordinates '' (readingSurface β F).carrier) ∧
        (∀ s (x : Fin 5 → core.Source), Injective x → (∀ i, x i ∈ P.family.core) →
          (∀ i, (s, B.embed s (x i)) ∈ W) →
          ¬ ∀ i : Fin 5, P.family.projection s (x i) = P.family.projection s (x 0)) := by
  obtain ⟨core⟩ := ShellReadingCorePackage.exists_of_cutoffs R hβ F hab hb
  let B := R.collaredFamily a b core.stationaryFamily
  obtain ⟨P⟩ := MixedSitesPerturbationPackage.exists_of_atlas
    B C (by omega) e ho hc hend hW hR hε
  refine ⟨core,
    shellExteriorPackage_of_fixed (S := S) hβ hb F core.diffeotopy core.fixed_outer,
    core.inputGermsClassification hβ hb,
    fun s hs => shellFilling_eq_initial F core.diffeotopy hs,
    fun s hs => shellFilling_eq_terminal F core.diffeotopy hs,
    P, P.fixed_endBand, ?_, (P.active_codimension_exclusions hd).1⟩
  rw [P.core_eq, P.fixed_endBand 0 P.zero_mem_endBand]
  change (R.collaredFamily a b core.stationaryFamily).embed 0 '' core.stationaryFamily.core = _
  rw [readingRotation_collaredFamily_embed_initial R a b core.stationaryFamily (by norm_num),
    core.core_carrier]

end ShellEndpoints

end FlagChangeShellEndpoints

/-! ### Section 5: Master Flag Jet Transversality & Shell Unifying Assembly -/

section MasterAssembly

/-- Bundled Suite 1 uniting Leaves 1–4 (`FlagPolynomialJets`, `FlagReducedJets`,
`FlagMultijetPerturbation`, `FlagJetPullback`). -/
structure FlagJetInterpolationSuite : Prop where
  /-- Polynomial degree-budget checkpoints for active flag configurations. -/
  budget_checkpoints :
    flagPolynomialDegreeBudget 1 1 = 3 ∧ flagPolynomialDegreeBudget 3 1 = 7 ∧
    flagPolynomialDegreeBudget 4 1 = 9 ∧ flagPolynomialDegreeBudget 4 5 = 29
  /-- Simultaneous Hermite jet realization and surjective multi-site jet map
  on any distinct active configuration within budget. -/
  polynomial_realization :
    ∀ {ι : Type} [Fintype ι] {k r d : ℕ}, flagPolynomialDegreeBudget k r ≤ d →
      ∀ {b : EuclideanSpace ℝ ι → ℝ}, ContDiff ℝ ∞ b →
      ∀ (z : Fin (k + 1) → EuclideanSpace ℝ ι), Injective z → (∀ i, b (z i) ≠ 0) →
      Nonempty (PolynomialJetRealizationPackage ι k r d)
  /-- Complete fourth-order squared-coordinate inward-derivative calculus at
  every smooth germ `f` at `0`. -/
  reduced_squared_jets :
    ∀ {f : ℝ → ℝ}, ContDiffAt ℝ ∞ f 0 → ReducedSquaredJetPackage f
  /-- Simultaneous supported multijet diffeomorphism suites on any distinct
  space-time configuration in `Ioo 0 1 ×ˢ U`. -/
  supported_multijet_suites :
    ∀ {V ι : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
      [CompleteSpace V] [Fintype ι] {r : ℕ} (z : ι → ℝ × V), Injective z →
      ∀ {U : Set V}, IsOpen U → (∀ i, z i ∈ Ioo (0 : ℝ) 1 ×ˢ U) →
      Nonempty (SupportedMultijetSuite V ι r z U)
  /-- Projected source-jet submersion on any distinct immersed tracks. -/
  projected_source_jets :
    ∀ {X E V W ι : Type}
      [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
      [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      [NormedAddCommGroup V] [NormedSpace ℝ V]
      [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] [Fintype ι]
      {r : ℕ} {e : ι → X → E} {p : ι → X} {U : Set E}, IsOpen U →
      (∀ i, e i (p i) ∈ U) → Injective (fun i => e i (p i)) →
      (∀ i, ContDiffAt ℝ ∞ (e i) (p i)) → (∀ i, Injective (fderiv ℝ (e i) (p i))) →
      ∀ (π : V →L[ℝ] W), Surjective π →
      Nonempty (ProjectedSourceJetPackage r e p U π)

/-- Bundled Suite 2 uniting Leaves 5–8 (`FlagPolynomialTransversality`,
`FlagSourceJetTransversality`, `FlagAtlasTransversality`, `RelativeFlagFamily`). -/
structure FlagTransversalityAtlasSuite : Prop where
  /-- Flat open-support cutoffs with vanishing jets of all orders on `Wᶜ`. -/
  flat_cutoffs :
    ∀ {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
      {W : Set X}, IsOpen W → Nonempty (FlatFlagCutoff W)
  /-- Surjectivity of pulled-back configuration jets on distinct active
  immersed source tracks. -/
  source_pullback_surjective :
    ∀ {ι S : Type} [Fintype ι] [NormedAddCommGroup S] [NormedSpace ℝ S]
      [FiniteDimensional ℝ S] {k m r d : ℕ}, flagPolynomialDegreeBudget k r ≤ d →
      ∀ {b : EuclideanSpace ℝ ι → ℝ}, ContDiff ℝ ∞ b →
      ∀ (e : Fin (k + 1) → S → EuclideanSpace ℝ ι) (p : Fin (k + 1) → S),
      (∀ i, ContDiffAt ℝ ∞ (e i) (p i)) →
      (∀ i, Injective (fderiv ℝ (e i) (p i))) →
      Injective (fun i => e i (p i)) → (∀ i, b (e i (p i)) ≠ 0) →
      Surjective ((flagSourcePullback (m := m) r e p).comp
        (flagConfigurationJets r d b (fun i => e i (p i))))
  /-- Simultaneous Morse genericity on immersed source charts. -/
  ae_morse_source :
    ∀ {ι S : Type} [Fintype ι] [NormedAddCommGroup S] [NormedSpace ℝ S]
      [FiniteDimensional ℝ S] {m d : ℕ}, 1 ≤ d → ∀ (j : Fin m)
      {b : EuclideanSpace ℝ ι → ℝ}, ContDiff ℝ ∞ b →
      ∀ {e : S → EuclideanSpace ℝ ι}, ContDiff ℝ ∞ e →
      ∀ {H : S → ℝ}, ContDiff ℝ ∞ H → ∀ (U : Set S),
      (∀ x ∈ U, Injective (fderiv ℝ e x)) → (∀ x ∈ U, b (e x) ≠ 0) →
      ∀ᵐ a : Fin m → FlagPolynomialCoefficients ι d ∂Measure.addHaar,
        HasNondegenerateCriticalPointsOn
          (fun x => H x + flagPolynomialEval d b (e x) (a j)) U
  /-- Countable overlapping `FlagJetChart` relative motions with carrier
  preservation on stationary `OrdinaryBallSlice` end bands. -/
  relative_atlas_and_carrier :
    ∀ {ι I : Type} [Fintype ι] [Countable I]
      {X : ClosedSmooth4} {H : FramedLink → Type} {o : X.Orientation}
      {c : SurfaceData X} {β : E4 → X} {F : Filling H X o c}
      (p : OrdinaryBallSlice β F) {r d : ℕ} (C : I → FlagJetChart ι r d 3)
      (e : (ℝ × FlagAmbientSpace) ≃L[ℝ] EuclideanSpace ℝ ι)
      {W : Set (ℝ × FlagAmbientSpace)},
      IsOpen W → IsCompact (closure W) → closure W ⊆ Ioo (0 : ℝ) 1 ×ˢ univ →
      (∀ i, ∀ q ∈ (C i).domain, ∀ j, e.symm ((C i).centers q.1 j) ∈ W) →
      (∀ i, (C i).RegularEquation) → ∀ {ε : ℝ}, 0 < ε →
      letI : TopologicalSpace p.Source := p.topology
      letI : ChartedSpace FlagSourcePlane p.Source := p.charts
      ∃ P : RelativeAtlasMotionPackage p.family C e W ε,
        ∀ s ∈ P.endBand, p.family.embed s = p.family.embed p.time →
          P.family.embed s '' P.family.core =
            ballFlagCoordinates '' (Metric.closedBall 0 1 ∩ β ⁻¹' F.surface.carrier)

/-- Bundled Suite 3 uniting Leaves 9–11 (`MixedFlagSites`, `ReadingFlagSource`,
`FlagRotation`). -/
structure FlagMixedReadingRotationSuite : Prop where
  /-- Determinant-1 orthogonal endpoints are reachable by end-banded
  `ReadingRotation`s, preserving ball-chart orientation at every time. -/
  det_one_reading_rotations :
    ∀ (Q : E4 ≃ₗᵢ[ℝ] E4), (LinearEquiv.det Q.toLinearEquiv : ℝ) = 1 →
      ∃ R : ReadingRotation,
        (∀ s ≤ (1 / 4 : ℝ), R.frame s = LinearIsometryEquiv.refl ℝ E4) ∧
        (∀ s ≥ (3 / 4 : ℝ), R.frame s = Q) ∧
        (∀ t : ℝ, 0 < LinearMap.det (R.frame t).toLinearEquiv.toLinearMap)
  /-- Ambient transition shells in any open neighbourhood of `β '' closedBall 0 1`. -/
  ambient_shells :
    ∀ {X : ClosedSmooth4} {o : X.Orientation} {β : E4 → X}
      (R : ReadingRotation), IsBallChart o β → ∀ {V : Set X}, IsOpen V →
      β '' closedBall 0 1 ⊆ V → Nonempty (AmbientShellPackage R β V)
  /-- Dense common reference poles avoiding countably many links along
  countably many frame paths. -/
  common_poles :
    ∀ {J : Type} [Countable J] (frames : J → ReadingRotation) (links : J → FramedLink),
      ∃ p : sphere (0 : E4) 1, ∀ j s, (frames j).frame s p ∉ linkSupport (links j)
  /-- Stationary continued reading flags for every oriented ball chart and filling. -/
  stationary_reading_flags :
    ∀ {X : ClosedSmooth4} {H : FramedLink → Type} {o : X.Orientation}
      {c : SurfaceData X} {β : E4 → X}, IsBallChart o β → ∀ (F : Filling H X o c),
      Nonempty (StationaryReadingFlagPackage β F)
  /-- Fixed-time simultaneous noncritical-branch and no-quadruple genericity. -/
  fixed_time_exclusions :
    ∀ {M ι : Type} [TopologicalSpace M] [ChartedSpace FlagSourcePlane M]
      [IsManifold 𝓘(ℝ, FlagSourcePlane) ∞ M] [Fintype ι] {d : ℕ}, 7 ≤ d →
      ∀ (s : ℝ) (F : FlagFamily M)
      (e : (ℝ × FlagAmbientSpace) ≃L[ℝ] EuclideanSpace ℝ ι)
      {b : EuclideanSpace ℝ ι → ℝ}, ContDiff ℝ ∞ b →
      ∀ᵐ a : Fin 3 → FlagPolynomialCoefficients ι d ∂Measure.addHaar,
        (∀ p ∈ F.core, b (e (s, F.embed s p)) ≠ 0 →
          mfderiv 𝓘(ℝ, FlagSourcePlane) 𝓘(ℝ)
            (fun q => (MixedFlagSites.displaced F e b a s q).2.2) p = 0 →
          Injective (mfderiv 𝓘(ℝ, FlagSourcePlane) 𝓘(ℝ, FlagProjectionSpace)
            (MixedFlagSites.displaced F e b a s) p)) ∧
        (∀ x : Fin 4 → M, Injective x → (∀ i, x i ∈ F.core) →
          (∀ i, b (e (s, F.embed s (x i))) ≠ 0) →
          ¬ ∀ i : Fin 4, MixedFlagSites.displaced F e b a s (x i) =
            MixedFlagSites.displaced F e b a s (x 0))

/-- Bundled Suite 4 uniting Leaves 12–14 (`FlagChange`, `FlagShellCore`,
`FlagShellEndpoints`). -/
structure FlagChangeShellEndpointSuite : Prop where
  /-- Enlarged shell reading cores exist for every `ReadingRotation` and
  squared cutoffs `a < b < 1`. -/
  shell_reading_cores :
    ∀ {X : ClosedSmooth4} {H : FramedLink → Type} {o : X.Orientation}
      {c : SurfaceData X} (R : ReadingRotation) {β : E4 → X}, IsBallChart o β →
      ∀ (F : Filling H X o c) {a b : ℝ}, a < b → b < 1 →
      Nonempty (ShellReadingCorePackage R β F a b)
  /-- Constant source radial windows (inner ball, gluing sphere, transition
  annulus) under collared reading rotations of stationary sheets. -/
  constant_radial_windows :
    ∀ {M : Type} [TopologicalSpace M] [ChartedSpace FlagSourcePlane M]
      (R : ReadingRotation) (a b : ℝ) (A : FlagFamily M),
      (∀ t, A.embed t = A.embed 0) → ∀ (s r₁ r₂ : ℝ),
      (R.collaredFamily a b A).readingWindow s (closedBall (0 : E4) r₁) =
        A.readingWindow 0 (closedBall (0 : E4) r₁) ∧
      (R.collaredFamily a b A).readingWindow s (sphere (0 : E4) 1) =
        A.readingWindow 0 (sphere (0 : E4) 1) ∧
      (R.collaredFamily a b A).readingWindow s {z : E4 | ‖z‖ ∈ Icc r₁ r₂} =
        A.readingWindow 0 {z : E4 | ‖z‖ ∈ Icc r₁ r₂}
  /-- Complete exterior invariance and three-regime input-germ classification
  on every enlarged shell reading core. -/
  exterior_and_input_germs :
    ∀ {X : ClosedSmooth4} {H : FramedLink → Type} {o : X.Orientation}
      {c : SurfaceData X} {S : Syntax.{0, 0} (Filling H X o c)}
      (R : ReadingRotation) {β : E4 → X}, IsBallChart o β →
      ∀ (F : Filling H X o c) {a b : ℝ}, b < 1 →
      ∀ (core : ShellReadingCorePackage R β F a b),
      ShellExteriorPackage (S := S) β b F core.diffeotopy ∧
      ShellInputGermsClassification R β F core.diffeotopy a b ∧
      (∀ s ≤ (1 / 4 : ℝ), shellFilling F core.diffeotopy s = F) ∧
      (∀ s ≥ (3 / 4 : ℝ), shellFilling F core.diffeotopy s = move F core.diffeotopy)

/-- Flagship End-to-End 14-Leaf Synthesis Theorem: given any determinant-1
orthogonal rotation `Q`, oriented ball chart `β`, framed filling `F`, shell
cutoffs `a < b < 1`, countable family of links, countable regular `FlagJetChart`
atlas `C` with budget `9 ≤ d`, smooth reduced height germ `f` at `0`, and
positive `C^5` margin `ε`, simultaneously constructs:
- an end-banded `ReadingRotation` `R` reaching `Q`,
- an enlarged `ShellReadingCorePackage` with `ShellExteriorPackage` and full
  three-regime `ShellInputGermsClassification`,
- a common reference pole avoiding all links along `R`,
- a small relative `MixedSitesPerturbationPackage` of `R.collaredFamily a b A`
  preserving both end bands (`shellFilling` = `F` on `s ≤ 1/4` and `move F Φ`
  on `s ≥ 3/4`) while achieving countable atlas transversality, critical-height
  comparisons, regular projection ties with tangents, 5-sheet exclusion, and
  triple-critical-branch exclusion, AND
- the fourth-order `ReducedSquaredJetPackage f` for horizontal-branch inward
  derivatives (Paper F l.585–601; S8 §§5.1–5.2; T4b). -/
theorem flagship_end_to_end_det_one_shell_perturbation_synthesis
    {ι I J : Type*} [Fintype ι] [Countable I] [Countable J]
    {X : ClosedSmooth4} {H : FramedLink → Type} {o : X.Orientation}
    {c : SurfaceData X} {S : Syntax.{0, v} (Filling H X o c)}
    {β : E4 → X} (hβ : IsBallChart o β) (F : Filling H X o c)
    (Q : E4 ≃ₗᵢ[ℝ] E4) (hQ : (LinearEquiv.det Q.toLinearEquiv : ℝ) = 1)
    {a b : ℝ} (hab : a < b) (hb : b < 1) (links : J → FramedLink)
    {r d : ℕ} (C : I → FlagJetChart ι r d 3) (hd : 9 ≤ d)
    (e : (ℝ × FlagAmbientSpace) ≃L[ℝ] EuclideanSpace ℝ ι)
    {W : Set (ℝ × FlagAmbientSpace)}
    (ho : IsOpen W) (hc : IsCompact (closure W)) (hend : closure W ⊆ Ioo (0 : ℝ) 1 ×ˢ univ)
    (hW : ∀ i, ∀ p ∈ (C i).domain, ∀ j, e.symm ((C i).centers p.1 j) ∈ W)
    (hR : ∀ i, (C i).RegularEquation) {ε : ℝ} (hε : 0 < ε)
    {f : ℝ → ℝ} (hf : ContDiffAt ℝ ∞ f 0) :
    ReducedSquaredJetPackage f ∧
    ∃ (R : ReadingRotation),
      (∀ s ≤ (1 / 4 : ℝ), R.frame s = LinearIsometryEquiv.refl ℝ E4) ∧
      (∀ s ≥ (3 / 4 : ℝ), R.frame s = Q) ∧
      (∃ p : sphere (0 : E4) 1, ∀ j s, R.frame s p ∉ linkSupport (links j)) ∧
      ∃ (core : ShellReadingCorePackage R β F a b),
        ShellExteriorPackage (S := S) β b F core.diffeotopy ∧
        ShellInputGermsClassification R β F core.diffeotopy a b ∧
        (∀ s ≤ (1 / 4 : ℝ), shellFilling F core.diffeotopy s = F) ∧
        (∀ s ≥ (3 / 4 : ℝ), shellFilling F core.diffeotopy s = move F core.diffeotopy) ∧
        let B := R.collaredFamily a b core.stationaryFamily
        ∃ (P : MixedSitesPerturbationPackage B C e W ε),
          (∀ s ∈ P.endBand, P.family.embed s = B.embed s) ∧
          (P.family.embed 0 '' P.family.core =
            ballFlagCoordinates '' (readingSurface β F).carrier) ∧
          (∀ s (x : Fin 5 → core.Source), Injective x → (∀ i, x i ∈ P.family.core) →
            (∀ i, (s, B.embed s (x i)) ∈ W) →
            ¬ ∀ i : Fin 5, P.family.projection s (x i) = P.family.projection s (x 0)) := by
  obtain ⟨R, hR0, hR1⟩ := ReadingRotation.exists_with_end_bands Q hQ
  obtain ⟨p, hp⟩ := exists_common_pole_avoiding (fun _ : J => R) links
  obtain ⟨core, hext, hgerms, hinit, hterm, P, hfix, hcar0, hno5⟩ :=
    section4_flag_change_shell_core_endpoints_synthesis (S := S)
      R hβ F hab hb C hd e ho hc hend hW hR hε
  exact ⟨reducedSquaredJetPackage_of_contDiffAt hf,
    R, hR0, hR1, ⟨p, hp⟩, core, hext, hgerms, hinit, hterm, P, hfix, hcar0, hno5⟩

/-- Top-level master bundle unifying all fourteen `ExoticS4.Lib.Movie.*` leaves
(`FlagPolynomialJets`, `FlagReducedJets`, `FlagMultijetPerturbation`,
`FlagJetPullback`, `FlagPolynomialTransversality`,
`FlagSourceJetTransversality`, `FlagAtlasTransversality`, `RelativeFlagFamily`,
`MixedFlagSites`, `ReadingFlagSource`, `FlagRotation`, `FlagChange`,
`FlagShellCore`, `FlagShellEndpoints`). -/
structure MasterFlagJetTransversalityShellBundle : Prop where
  jetInterpolation : FlagJetInterpolationSuite
  transversalityAtlas : FlagTransversalityAtlasSuite
  mixedReadingRotation : FlagMixedReadingRotationSuite
  changeShellEndpoints : FlagChangeShellEndpointSuite

/-- Unconditional capstone theorem: the complete fourteen-leaf
`MasterFlagJetTransversalityShellBundle` holds unconditionally in the pure
library layer (Paper F l.585–601; S8 §§5.1–5.2; T4b). -/
theorem master_flag_jet_transversality_shell_unification :
    MasterFlagJetTransversalityShellBundle where
  jetInterpolation :=
    { budget_checkpoints :=
        ⟨flagPolynomialDegreeBudget_checkpoints.1, flagPolynomialDegreeBudget_checkpoints.2.2.1,
         flagPolynomialDegreeBudget_checkpoints.2.2.2.1,
         flagPolynomialDegreeBudget_checkpoints.2.2.2.2⟩
      polynomial_realization := fun {_ _ _ _ _} hd {_} hb z hz hbz =>
        ⟨PolynomialJetRealizationPackage.ofBudget hb z hz hbz hd⟩
      reduced_squared_jets := fun {_} hf => reducedSquaredJetPackage_of_contDiffAt hf
      supported_multijet_suites := fun {_ _ _ _ _ _ _ _} z hz {_} hU hmem =>
        SupportedMultijetSuite.exists_of_injective hz hU hmem
      projected_source_jets := fun {_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _} hU hmem hsep he
          hinj π hπ =>
        ProjectedSourceJetPackage.exists_of_injective_tracks hU hmem hsep he hinj π hπ }
  transversalityAtlas :=
    { flat_cutoffs := fun {_ _ _ _ _} hW => FlatFlagCutoff.exists_of_isOpen hW
      source_pullback_surjective := fun {_ _ _ _ _ _ _ _ _ _} hd {_} hb e p he hinj hsep hbz =>
        surjective_flagSourcePullback_comp_configurationJets hd hb e p he hinj hsep hbz
      ae_morse_source := fun {_ _ _ _ _ _ _ _} hd j {_} hb {_} he {_} hH U hi ha =>
        ae_morse_flagPolynomial_on_immersedSource hd j hb he hH U hi ha
      relative_atlas_and_carrier := fun {_ _ _ _ _ _ _ _ _ _} p {_ _} C e {_} ho hc hend hW hR
          {_} hε =>
        ordinaryBallSlice_exists_relative_jetChart_preserving_carrier
          p C e ho hc hend hW hR hε }
  mixedReadingRotation :=
    { det_one_reading_rotations := fun Q hQ => by
        obtain ⟨R, h0, h1⟩ := ReadingRotation.exists_with_end_bands Q hQ
        exact ⟨R, h0, h1, R.det_pos⟩
      ambient_shells := fun {_ _ _} R hβ {_} hV hcov =>
        AmbientShellPackage.exists_of_ballChart R hβ hV hcov
      common_poles := fun {_ _} frames links => exists_common_pole_avoiding frames links
      stationary_reading_flags := fun {_ _ _ _ _} hβ F =>
        StationaryReadingFlagPackage.exists_of_ballChart hβ F
      fixed_time_exclusions := fun {_ _ _ _ _ _ _} hd s F e {_} hb =>
        ae_fixed_time_no_criticalBranch_and_no_quadruple hd s F e hb }
  changeShellEndpoints :=
    { shell_reading_cores := fun {_ _ _ _} R {_} hβ F {_ _} hab hb =>
        ShellReadingCorePackage.exists_of_cutoffs R hβ F hab hb
      constant_radial_windows := fun {_ _ _} R a b A hA s r₁ r₂ =>
        collaredFamily_standard_radial_windows R a b A hA s r₁ r₂
      exterior_and_input_germs := fun {_ _ _ _ _} R {_} hβ F {_ _} hb core =>
        ⟨shellExteriorPackage_of_fixed hβ hb F core.diffeotopy core.fixed_outer,
         core.inputGermsClassification hβ hb,
         fun s hs => shellFilling_eq_initial F core.diffeotopy hs,
         fun s hs => shellFilling_eq_terminal F core.diffeotopy hs⟩ }

end MasterAssembly

end ExoticS4.Lib.Movie.FlagJetTransversalityShellAssembly
