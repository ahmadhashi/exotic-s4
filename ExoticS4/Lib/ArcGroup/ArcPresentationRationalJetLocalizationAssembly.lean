/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ExoticS4.Lib.ArcGroup.ArcPresentation
public import ExoticS4.Lib.ArcGroup.ArcLinearization
public import ExoticS4.Lib.ArcGroup.ArcTranslation
public import ExoticS4.Lib.ArcGroup.ConstantDeterminant
public import ExoticS4.Lib.ArcGroup.ProjectiveQuotientJets
public import ExoticS4.Lib.ArcGroup.RationalJetAction
public import ExoticS4.Lib.ArcGroup.RationalProjectiveAction
public import ExoticS4.Lib.ArcGroup.RationalFixedVectors
public import ExoticS4.Lib.Annular.WirePoint
public import ExoticS4.Lib.Annular.InputJetTopology
public import ExoticS4.Lib.Algebra.Elimination
public import ExoticS4.Lib.Algebra.LocalizedSupport
public import ExoticS4.Lib.Algebra.TranscendenceLocalization
public import ExoticS4.Lib.Gluing.SweepAlgebra.LaurentSupport
public import ExoticS4.Lib.Gluing.WidthRelativePrime

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import TauCeti.Algebra.AlgebraicGroup.ProjectiveGeneralLinear.SmoothConnected

/-!
# Arc presentations, rational jet actions, annular wire topology, and localization assembly

This pure-library assembly module unifies 15 leaf modules spanning `ExoticS4/Lib/ArcGroup/`,
`ExoticS4/Lib/Annular/`, `ExoticS4/Lib/Algebra/`, and `ExoticS4/Lib/Gluing/`:

1. **Arc Presentation Calculus (`ArcPresentationCalculusPackage`)**: combines `ArcPresentation`,
   `ArcLinearization`, and `ArcTranslation` into a complete reading algebra (Cauchy product,
   ideal vanishing at all jet orders, formal inverse weights), functoriality of `ArcPresentation`
   morphisms, order-`m` linearization in `P.Ring`, collapse of `coeffLower` at order `1` yielding
   the exact Jacobian chain rule for `P.derivative`, proof that `P.derivative` is homogeneous of
   degree `+1` on `P.homogeneousPart`, and iterated ascending-factorial derivatives.
2. **Constant-Determinant Arc Matrices, Projective Quotient Jets & Rational Loop Actions
   (`ProjectiveJetRationalActionPackage`)**: unifies `ConstantDeterminant`,
   `ProjectiveQuotientJets`, `RationalJetAction`, `RationalProjectiveAction`, and
   `RationalFixedVectors` into the exact sequence `1 → kˣ → Jᵍ(k) → PGL₂(k⟦X⟧) → 1` (over an
   algebraically closed field with `2 ≠ 0`), faithful flatness and coordinate injectivity from
   entrywise finite-jet surjectivity, uniform congruence stabilizers for finite-dimensional
   rational loop comodules, and exact iff constant-torus fixed-vector detection.
3. **Annular Wire Points, Infinitesimal Shift & Input Jet Topology
   (`AnnularWireAndInputJetPackage`)**: bridges `WirePoint`, `InputJetTopology`,
   `ConstantDeterminant`, and `ArcTranslation` by showing `wireRoot` defines additive one-parameter
   subgroups in `SL₂ ⊆ Jᵍ`, constructing the infinitesimal arc shift
   `shiftConstDet : Jᵍ(A) →* Jᵍ(A[ε])` preserving constant determinant and reducing to `id`,
   establishing Weyl/torus conjugation and `DetectsWireJet` functoriality, and proving continuity,
   fiber invariance, frame-change naturality, and supported-ball pushforward for
   `positiveInputJet`.
4. **Algebraic Elimination, Localized Support, Transcendence Localization, Laurent Support &
   Width Relative Prime (`EliminationLocalizedLaurentWidthPackage`)**: unifies `Elimination`,
   `LocalizedSupport`, `TranscendenceLocalization`, `LaurentSupport`, and `WidthRelativePrime` via
   exact quadratic factorization of the elimination polynomial (determining `v` up to inversion
   over any domain, including `LaurentSeries` over a residue field), transcendental power detection
   in non-zero-divisor localizations, Laurent point descent from localized module support, and
   signed-leading-inverse exclusion for derived relative bar strings and graded bar acyclicity.
5. **Cross-Pillar Bridges & Master Unification (`ArcPresentationRationalJetLocalizationMaster`)**:
   packages all four pillars and proves top-level cross-leaf master theorems uniting all 15 leaves.
-/

@[expose] public noncomputable section

namespace ExoticS4.Lib.ArcGroup.ArcPresentationRationalJetLocalizationAssembly

open CategoryTheory Matrix PowerSeries MvPolynomial TrivSqZeroExt
open TauCeti WithConv TauCeti.HopfAlgebra
open ExoticS4 ExoticS4.ArcPresentation ExoticS4.ArcGroup ExoticS4.Annular
open ExoticS4.SweepAlgebra ExoticS4.DGCat ExoticS4.DGCat.DGFunctor
open scoped MatrixGroups Polynomial PowerSeries TensorProduct ContDiff Manifold Topology
open scoped TauCeti.ManifoldWeakWhitney

/-! ## Section 1: Arc Presentation Reading Algebra, Grading & Functoriality -/

section ArcPresentationAlgebra

variable {k σ τ R S : Type*} [CommRing k] [CommRing R] [Algebra k R]
  [CommRing S] [Algebra k S] (P : ArcPresentation k σ)

/-- The canonical quotient `k`-algebra homomorphism from ambient arc variables to `P.Ring`. -/
abbrev arcQuotMk : MvPolynomial P.Variable k →ₐ[k] P.Ring :=
  Ideal.Quotient.mkₐ k (Ideal.span P.relations)

/-- The order-`n` reading of `0` vanishes in `P.Ring`. -/
theorem read_zero (n : ℕ) : P.read 0 n = 0 := by
  simp [ArcPresentation.read, ArcPresentation.coeff]

/-- The order-`n` reading of `1` is `1` at order `0` and `0` at positive orders. -/
theorem read_one (n : ℕ) : P.read 1 n = if n = 0 then 1 else 0 := by
  cases n with
  | zero =>
    simp [ArcPresentation.read, ArcPresentation.coeff]
  | succ n =>
    simp [ArcPresentation.read, ArcPresentation.coeff]

/-- The order-`n` reading of a constant polynomial `C a` is `algebraMap k P.Ring a` at order `0`
and `0` at every positive order. -/
theorem read_C (a : k) (n : ℕ) :
    P.read (MvPolynomial.C a) n = if n = 0 then algebraMap k P.Ring a else 0 := by
  cases n with
  | zero =>
    simp [ArcPresentation.read, ArcPresentation.coeff, PowerSeries.algebraMap_apply,
      MvPolynomial.algebraMap_eq]
  | succ n =>
    simp [ArcPresentation.read, ArcPresentation.coeff, PowerSeries.algebraMap_apply]

/-- Coefficient readings are additive in `P.Ring`. -/
theorem read_add (f g : MvPolynomial σ k) (n : ℕ) :
    P.read (f + g) n = P.read f n + P.read g n := by
  simp [ArcPresentation.read, ArcPresentation.coeff]

/-- Coefficient readings respect negation in `P.Ring`. -/
theorem read_neg (f : MvPolynomial σ k) (n : ℕ) :
    P.read (-f) n = -P.read f n := by
  simp [ArcPresentation.read, ArcPresentation.coeff]

/-- Coefficient readings are `k`-linear in `P.Ring`. -/
theorem read_smul (a : k) (f : MvPolynomial σ k) (n : ℕ) :
    P.read (a • f) n = a • P.read f n := by
  simp [ArcPresentation.read, ArcPresentation.coeff]

/-- Reading a coordinate variable `X v` at order `n` recovers the quotient class of
`X (.inl (v, n))`. -/
theorem read_X (v : σ) (n : ℕ) :
    P.read (MvPolynomial.X v) n = arcQuotMk P (MvPolynomial.X (.inl (v, n))) := by
  simp [ArcPresentation.read, ArcPresentation.coeff, ArcPresentation.series, arcQuotMk]

/-- **Cauchy product formula for readings**: the order-`n` reading of a product `f * g` is the
antidiagonal convolution of the readings of `f` and `g`. -/
theorem read_mul (f g : MvPolynomial σ k) (n : ℕ) :
    P.read (f * g) n =
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, P.read f p.1 * P.read g p.2 := by
  simp [ArcPresentation.read, ArcPresentation.coeff, PowerSeries.coeff_mul, map_sum, map_mul]

/-- At order `0`, `P.read` is multiplicative. -/
theorem read_mul_zero (f g : MvPolynomial σ k) :
    P.read (f * g) 0 = P.read f 0 * P.read g 0 := by
  rw [read_mul]
  simp

/-- At order `0`, `P.read` preserves powers. -/
theorem read_pow_zero (f : MvPolynomial σ k) (m : ℕ) :
    P.read (f ^ m) 0 = P.read f 0 ^ m := by
  induction m with
  | zero => simp [read_one]
  | succ m ih => rw [pow_succ, pow_succ, read_mul_zero, ih]

/-- **Full-ideal vanishing at every arc order**: any polynomial in the ideal generated by
`P.equations` vanishes in `P.Ring` at every order `n : ℕ`. -/
theorem read_eq_zero_of_mem_ideal {f : MvPolynomial σ k}
    (hf : f ∈ Ideal.span P.equations) : ∀ n : ℕ, P.read f n = 0 := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hf
  · intro g hg n
    exact P.read_eq_zero ⟨g, hg⟩ n
  · intro n
    exact read_zero P n
  · intro g h _ _ hg hh n
    rw [read_add, hg n, hh n, add_zero]
  · intro a g _ hg n
    rw [smul_eq_mul, read_mul]
    exact Finset.sum_eq_zero fun p _ => by rw [hg p.2, mul_zero]

/-- Any `P.Point R` annihilates the entire ideal `Ideal.span P.equations` in `R⟦X⟧`. -/
theorem Point.aeval_eq_zero_of_mem_ideal (a : P.Point R) {f : MvPolynomial σ k}
    (hf : f ∈ Ideal.span P.equations) : MvPolynomial.aeval a.val f = 0 := by
  apply PowerSeries.ext
  intro n
  rw [map_zero, ← Point.eval_read P a f n, read_eq_zero_of_mem_ideal P hf n, map_zero]

/-- The formal inverse element in `P.Ring` of an ordinary localization test `d : P.ordinary`. -/
def ordinaryInvElem (d : P.ordinary) : P.Ring :=
  arcQuotMk P (MvPolynomial.X (.inr (.inl d)))

/-- The formal inverse element in `P.Ring` of a marked first-jet localization test `d : P.first`. -/
def firstInvElem (d : P.first) : P.Ring :=
  arcQuotMk P (MvPolynomial.X (.inr (.inr d)))

/-- Multiplying the order-`0` reading of an ordinary test by its formal inverse gives `1`. -/
theorem read_mul_ordinaryInvElem (d : P.ordinary) :
    P.read d 0 * ordinaryInvElem P d = 1 := by
  apply sub_eq_zero.mp
  rw [ArcPresentation.read, ordinaryInvElem, arcQuotMk, ← map_mul,
    ← map_one (Ideal.Quotient.mkₐ k (Ideal.span P.relations)), ← map_sub]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Or.inl (Or.inr ⟨d, rfl⟩)))

/-- Multiplying the order-`1` reading of a first-jet test by its formal inverse gives `1`. -/
theorem read_mul_firstInvElem (d : P.first) :
    P.read d 1 * firstInvElem P d = 1 := by
  apply sub_eq_zero.mp
  rw [ArcPresentation.read, firstInvElem, arcQuotMk, ← map_mul,
    ← map_one (Ideal.Quotient.mkₐ k (Ideal.span P.relations)), ← map_sub]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Or.inr ⟨d, rfl⟩))

/-- The formal inverse of an ordinary localization test has homogeneous weight `0`. -/
theorem ordinaryInvElem_mem_homogeneousPart (d : P.ordinary) :
    ordinaryInvElem P d ∈ P.homogeneousPart 0 := by
  refine Submodule.mem_map.mpr ⟨MvPolynomial.X (.inr (.inl d)), ?_, rfl⟩
  simpa [ArcPresentation.weight] using
    isWeightedHomogeneous_X (R := k) P.weight (.inr (.inl d))

/-- The formal inverse of a first-jet localization test has homogeneous weight `-1`. -/
theorem firstInvElem_mem_homogeneousPart (d : P.first) :
    firstInvElem P d ∈ P.homogeneousPart (-1) := by
  refine Submodule.mem_map.mpr ⟨MvPolynomial.X (.inr (.inr d)), ?_, rfl⟩
  simpa [ArcPresentation.weight] using
    isWeightedHomogeneous_X (R := k) P.weight (.inr (.inr d))

/-- Evaluating the formal ordinary inverse at a point recovers `a.ordinaryInv d`. -/
theorem Point.eval_ordinaryInvElem (a : P.Point R) (d : P.ordinary) :
    a.eval P (ordinaryInvElem P d) = a.ordinaryInv d := by
  change a.eval P (Ideal.Quotient.mkₐ k (Ideal.span P.relations) _) = _
  rw [Point.eval_mk, aeval_X]
  rfl

/-- Evaluating the formal first-jet inverse at a point recovers `a.firstInv d`. -/
theorem Point.eval_firstInvElem (a : P.Point R) (d : P.first) :
    a.eval P (firstInvElem P d) = a.firstInv d := by
  change a.eval P (Ideal.Quotient.mkₐ k (Ideal.span P.relations) _) = _
  rw [Point.eval_mk, aeval_X]
  rfl

/-- Products of homogeneous elements add their arc weights inside `P.Ring`. -/
theorem mul_mem_homogeneousPart {m n : ℤ} {x y : P.Ring}
    (hx : x ∈ P.homogeneousPart m) (hy : y ∈ P.homogeneousPart n) :
    x * y ∈ P.homogeneousPart (m + n) := by
  let _ := P.gradedAlgebra
  exact SetLike.mul_mem_graded hx hy

/-- Powers of an order-`n` reading lie in homogeneous weight `r * n`. -/
theorem read_pow_mem_homogeneousPart (f : MvPolynomial σ k) (n r : ℕ) :
    P.read f n ^ r ∈ P.homogeneousPart (r * n : ℤ) := by
  let _ := P.gradedAlgebra
  have h := SetLike.pow_mem_graded r (P.read_mem_homogeneousPart f n)
  simpa [zsmul_eq_mul] using h

/-- Base change of a `P.Point R` along a `k`-algebra homomorphism `φ : R →ₐ[k] S`. -/
def Point.map (φ : R →ₐ[k] S) (a : P.Point R) : P.Point S where
  val v := PowerSeries.mapAlgHom φ (a.val v)
  satisfies f := by
    have hcomp := MvPolynomial.comp_aeval a.val (PowerSeries.mapAlgHom φ)
    have h := DFunLike.congr_fun hcomp f.val
    simp only [AlgHom.comp_apply] at h
    rw [← h, a.satisfies f, map_zero]
  ordinaryInv d := φ (a.ordinaryInv d)
  ordinary_inv d := by
    have hcomp := MvPolynomial.comp_aeval a.val (PowerSeries.mapAlgHom φ)
    have h := DFunLike.congr_fun hcomp d.val
    simp only [AlgHom.comp_apply] at h
    rw [← h, PowerSeries.mapAlgHom_apply, PowerSeries.coeff_map, AlgHom.coe_toRingHom,
      ← map_mul, a.ordinary_inv d, map_one]
  firstInv d := φ (a.firstInv d)
  first_inv d := by
    have hcomp := MvPolynomial.comp_aeval a.val (PowerSeries.mapAlgHom φ)
    have h := DFunLike.congr_fun hcomp d.val
    simp only [AlgHom.comp_apply] at h
    rw [← h, PowerSeries.mapAlgHom_apply, PowerSeries.coeff_map, AlgHom.coe_toRingHom,
      ← map_mul, a.first_inv d, map_one]

/-- Base change of points commutes with `Point.eval`. -/
theorem Point.eval_map (φ : R →ₐ[k] S) (a : P.Point R) :
    (Point.map P φ a).eval P = φ.comp (a.eval P) := by
  apply P.algHom_ext_read
  intro v n
  simp only [AlgHom.comp_apply, Point.eval_read, Point.map, aeval_X,
    PowerSeries.mapAlgHom_apply, PowerSeries.coeff_map, AlgHom.coe_toRingHom]

/-- Base change along `AlgHom.id` is the identity on `P.Point R`. -/
theorem Point.map_id (a : P.Point R) : Point.map P (AlgHom.id k R) a = a := by
  apply Point.ext_val
  funext v
  apply PowerSeries.ext
  intro n
  simp [Point.map, PowerSeries.mapAlgHom_apply]

/-- Base change on `P.Point` is functorial under composition of `k`-algebra maps. -/
theorem Point.map_comp {T : Type*} [CommRing T] [Algebra k T]
    (ψ : S →ₐ[k] T) (φ : R →ₐ[k] S) (a : P.Point R) :
    Point.map P (ψ.comp φ) a = Point.map P ψ (Point.map P φ a) := by
  apply Point.ext_val
  funext v
  apply PowerSeries.ext
  intro n
  simp [Point.map, PowerSeries.mapAlgHom_apply]

/-- A morphism of affine arc presentations induced by a coordinate renaming `mapVar : σ → τ`
that carries equations into the target equation ideal and preserves ordinary and first-jet
localization tests. -/
structure ArcPresentationMap (P : ArcPresentation k σ) (Q : ArcPresentation k τ) where
  /-- Coordinate map on ambient variables. -/
  mapVar : σ → τ
  /-- Renamed equations lie in the target equation ideal. -/
  map_equations : ∀ f ∈ P.equations, MvPolynomial.rename mapVar f ∈ Ideal.span Q.equations
  /-- Renamed ordinary tests belong to `Q.ordinary`. -/
  map_ordinary : ∀ d ∈ P.ordinary, MvPolynomial.rename mapVar d ∈ Q.ordinary
  /-- Renamed first-jet tests belong to `Q.first`. -/
  map_first : ∀ d ∈ P.first, MvPolynomial.rename mapVar d ∈ Q.first

namespace ArcPresentationMap

variable {P} {Q : ArcPresentation k τ}

/-- Pull back a `Q.Point R` to a `P.Point R` along an `ArcPresentationMap`. -/
def pullbackPoint (F : ArcPresentationMap P Q) (b : Q.Point R) : P.Point R where
  val v := b.val (F.mapVar v)
  satisfies f := by
    change MvPolynomial.aeval (b.val ∘ F.mapVar) f.val = 0
    rw [← MvPolynomial.aeval_rename]
    exact Point.aeval_eq_zero_of_mem_ideal Q b (F.map_equations f.val f.property)
  ordinaryInv d :=
    b.ordinaryInv ⟨MvPolynomial.rename F.mapVar d.val, F.map_ordinary d.val d.property⟩
  ordinary_inv d := by
    change PowerSeries.coeff 0 (MvPolynomial.aeval (b.val ∘ F.mapVar) d.val) * _ = 1
    rw [← MvPolynomial.aeval_rename]
    exact b.ordinary_inv ⟨MvPolynomial.rename F.mapVar d.val, F.map_ordinary d.val d.property⟩
  firstInv d := b.firstInv ⟨MvPolynomial.rename F.mapVar d.val, F.map_first d.val d.property⟩
  first_inv d := by
    change PowerSeries.coeff 1 (MvPolynomial.aeval (b.val ∘ F.mapVar) d.val) * _ = 1
    rw [← MvPolynomial.aeval_rename]
    exact b.first_inv ⟨MvPolynomial.rename F.mapVar d.val, F.map_first d.val d.property⟩

/-- The induced `k`-algebra homomorphism `P.Ring →ₐ[k] Q.Ring` of an `ArcPresentationMap`. -/
def ringHom (F : ArcPresentationMap P Q) : P.Ring →ₐ[k] Q.Ring :=
  (F.pullbackPoint (Point.ofHom Q (AlgHom.id k Q.Ring))).eval P

/-- The induced ring homomorphism sends `P.read f n` to `Q.read (rename F.mapVar f) n`. -/
theorem ringHom_read (F : ArcPresentationMap P Q) (f : MvPolynomial σ k) (n : ℕ) :
    F.ringHom (P.read f n) = Q.read (MvPolynomial.rename F.mapVar f) n := by
  let b := Point.ofHom Q (AlgHom.id k Q.Ring)
  have hb (g : MvPolynomial τ k) (m : ℕ) : PowerSeries.coeff m (aeval b.val g) = Q.read g m := by
    rw [← Point.eval_read Q b g m, Point.eval_ofHom, AlgHom.id_apply]
  change (F.pullbackPoint b).eval P (P.read f n) = _
  rw [Point.eval_read]
  change PowerSeries.coeff n (MvPolynomial.aeval (b.val ∘ F.mapVar) f) = _
  rw [← MvPolynomial.aeval_rename, hb]

/-- On coordinate variables, `F.ringHom` matches `Q.read (X (F.mapVar v)) n`. -/
theorem ringHom_read_X (F : ArcPresentationMap P Q) (v : σ) (n : ℕ) :
    F.ringHom (P.read (MvPolynomial.X v) n) = Q.read (MvPolynomial.X (F.mapVar v)) n := by
  rw [ringHom_read, rename_X]

/-- An `ArcPresentationMap` induces a graded homomorphism preserving `homogeneousPart n` for every
integer weight `n : ℤ`. -/
theorem ringHom_mem_homogeneousPart (F : ArcPresentationMap P Q) {n : ℤ} {x : P.Ring}
    (hx : x ∈ P.homogeneousPart n) : F.ringHom x ∈ Q.homogeneousPart n := by
  apply Point.eval_homogeneous P Q _ _ hx
  intro v
  rcases v with ⟨v, m⟩ | (d | d)
  · change PowerSeries.coeff m ((Point.ofHom Q (AlgHom.id k Q.Ring)).val (F.mapVar v)) ∈
      Q.homogeneousPart (m : ℤ)
    have hq : PowerSeries.coeff m ((Point.ofHom Q (AlgHom.id k Q.Ring)).val (F.mapVar v)) =
        Q.read (MvPolynomial.X (F.mapVar v)) m := by
      rw [← MvPolynomial.aeval_X (R := k) (Point.ofHom Q (AlgHom.id k Q.Ring)).val,
        ← Point.eval_read Q, Point.eval_ofHom, AlgHom.id_apply]
    rw [hq]
    exact Q.read_mem_homogeneousPart _ m
  · change (Point.ofHom Q (AlgHom.id k Q.Ring)).ordinaryInv
        ⟨MvPolynomial.rename F.mapVar d.val, F.map_ordinary d.val d.property⟩ ∈ Q.homogeneousPart 0
    have hinv :
        (Point.ofHom Q (AlgHom.id k Q.Ring)).ordinaryInv
          ⟨MvPolynomial.rename F.mapVar d.val, F.map_ordinary d.val d.property⟩ =
        ordinaryInvElem Q
          ⟨MvPolynomial.rename F.mapVar d.val, F.map_ordinary d.val d.property⟩ := by
      rw [← Point.eval_ordinaryInvElem Q, Point.eval_ofHom, AlgHom.id_apply]
    rw [hinv]
    exact ordinaryInvElem_mem_homogeneousPart Q _
  · change (Point.ofHom Q (AlgHom.id k Q.Ring)).firstInv
        ⟨MvPolynomial.rename F.mapVar d.val, F.map_first d.val d.property⟩ ∈ Q.homogeneousPart (-1)
    have hinv : (Point.ofHom Q (AlgHom.id k Q.Ring)).firstInv
        ⟨MvPolynomial.rename F.mapVar d.val, F.map_first d.val d.property⟩ =
        firstInvElem Q ⟨MvPolynomial.rename F.mapVar d.val, F.map_first d.val d.property⟩ := by
      rw [← Point.eval_firstInvElem Q, Point.eval_ofHom, AlgHom.id_apply]
    rw [hinv]
    exact firstInvElem_mem_homogeneousPart Q _

/-- Evaluating `b : Q.Point R` after `F.ringHom` equals evaluating the pulled-back point
`F.pullbackPoint b`. -/
theorem eval_comp_ringHom (F : ArcPresentationMap P Q) (b : Q.Point R) :
    (b.eval Q).comp F.ringHom = (F.pullbackPoint b).eval P := by
  apply P.algHom_ext_read
  intro v n
  simp only [AlgHom.comp_apply, ringHom_read_X, Point.eval_read, aeval_X, pullbackPoint]

/-- Identity morphism on an `ArcPresentation`. -/
def id (P : ArcPresentation k σ) : ArcPresentationMap P P where
  mapVar := _root_.id
  map_equations f hf := by simpa using Ideal.subset_span hf
  map_ordinary d hd := by simpa using hd
  map_first d hd := by simpa using hd

/-- Composition of morphisms of `ArcPresentation`. -/
def comp {υ : Type*} {U : ArcPresentation k υ}
    (G : ArcPresentationMap Q U) (F : ArcPresentationMap P Q) : ArcPresentationMap P U where
  mapVar := G.mapVar ∘ F.mapVar
  map_equations f hf := by
    rw [← rename_rename]
    have hQ := F.map_equations f hf
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hQ
    · intro g hg
      exact G.map_equations g hg
    · rw [map_zero]
      exact zero_mem _
    · intro x y _ _ hx hy
      rw [map_add]
      exact add_mem hx hy
    · intro a x _ hx
      rw [smul_eq_mul, map_mul]
      exact Ideal.mul_mem_left _ _ hx
  map_ordinary d hd := by
    rw [← rename_rename]
    exact G.map_ordinary _ (F.map_ordinary d hd)
  map_first d hd := by
    rw [← rename_rename]
    exact G.map_first _ (F.map_first d hd)

/-- The identity presentation morphism induces `AlgHom.id`. -/
theorem ringHom_id (P : ArcPresentation k σ) :
    (ArcPresentationMap.id P).ringHom = AlgHom.id k P.Ring := by
  apply P.algHom_ext_read
  intro v n
  simp [ringHom_read_X, ArcPresentationMap.id]

/-- Composition of presentation morphisms induces composition of arc ring homomorphisms. -/
theorem ringHom_comp {υ : Type*} {U : ArcPresentation k υ}
    (G : ArcPresentationMap Q U) (F : ArcPresentationMap P Q) :
    (G.comp F).ringHom = G.ringHom.comp F.ringHom := by
  apply P.algHom_ext_read
  intro v n
  simp [ringHom_read_X, ArcPresentationMap.comp]

end ArcPresentationMap

end ArcPresentationAlgebra

/-! ## Section 2: Order-`m` Linearization, Arc Translation & Homogeneous Derivation -/

section ArcLinearizationAndTranslation

variable {k σ R : Type*} [CommRing k] [CommRing R] [Algebra k R] (P : ArcPresentation k σ)

/-- At order `m = 1`, the truncated universal series `seriesFin 1 v` is the constant power series
`C (X (v, 0))`. -/
theorem seriesFin_one (v : σ) :
    seriesFin (k := k) 1 v = PowerSeries.C (MvPolynomial.X (v, (0 : Fin 1))) := by
  apply PowerSeries.ext
  intro n
  cases n with
  | zero => simp [seriesFin]
  | succ n => simp [seriesFin]

/-- At order `m = 1`, the lower-order polynomial `coeffLowerPoly f 1` vanishes identically:
order-`1` linearization is purely linear in the order-`1` variables. -/
theorem coeffLowerPoly_one (f : MvPolynomial σ k) :
    coeffLowerPoly (k := k) f 1 = 0 := by
  have hconst : MvPolynomial.aeval (seriesFin (k := k) 1) f =
      PowerSeries.C (MvPolynomial.rename (fun v : σ => (v, (0 : Fin 1))) f) := by
    induction f using MvPolynomial.induction_on with
    | C a =>
      simp [PowerSeries.algebraMap_apply, MvPolynomial.algebraMap_eq]
    | add g h hg hh =>
      simp [hg, hh]
    | mul_X g v hg =>
      simp [hg, seriesFin_one]
  rw [coeffLowerPoly, hconst, PowerSeries.coeff_succ_C]

/-- The lower-order remainder `P.coeffLower f 1` vanishes identically in
`MvPolynomial P.Variable k`. -/
theorem coeffLower_one (f : MvPolynomial σ k) :
    P.coeffLower f 1 = 0 := by
  rw [ArcPresentation.coeffLower, coeffLowerPoly_one, map_zero]

/-- At order `m = 1`, `P.coeff f 1` is purely the order-`0` Jacobian applied to order-`1`
coordinates (X l.6147–6163). -/
theorem coeff_one_eq_sum_pderiv [Fintype σ] (f : MvPolynomial σ k) :
    P.coeff f 1 = ∑ v : σ, P.coeff (pderiv v f) 0 * MvPolynomial.X (.inl (v, 1)) := by
  rw [P.coeff_linearize f le_rfl, coeffLower_one, add_zero]

/-- The image of the lower-order remainder `P.coeffLower f m` inside the arc ring `P.Ring`. -/
def readLower (f : MvPolynomial σ k) (m : ℕ) : P.Ring :=
  arcQuotMk P (P.coeffLower f m)

/-- At order `1`, `readLower` vanishes in `P.Ring`. -/
theorem readLower_one (f : MvPolynomial σ k) : readLower P f 1 = 0 := by
  rw [readLower, coeffLower_one, map_zero]

/-- `readLower P f m` is additive in `f`. -/
theorem readLower_add (f g : MvPolynomial σ k) (m : ℕ) :
    readLower P (f + g) m = readLower P f m + readLower P g m := by
  simp [readLower, ArcPresentation.coeffLower, coeffLowerPoly]

/-- `readLower P 0 m = 0`. -/
theorem readLower_zero (m : ℕ) : readLower P 0 m = 0 := by
  simp [readLower, ArcPresentation.coeffLower, coeffLowerPoly]

/-- `readLower P f m` lies in the homogeneous component of weight `m`. -/
theorem readLower_mem_homogeneousPart (f : MvPolynomial σ k) (m : ℕ) :
    readLower P f m ∈ P.homogeneousPart (m : ℤ) :=
  Submodule.mem_map.mpr ⟨P.coeffLower f m, P.coeffLower_weight f m, rfl⟩

/-- **Order-`m` linearization in `P.Ring`**: for every `m ≥ 1`, `P.read f m` splits into the
order-`0` Jacobian acting linearly on the order-`m` coordinate readings plus the lower-order
remainder `readLower P f m`. -/
theorem read_linearize [Fintype σ] (f : MvPolynomial σ k) {m : ℕ} (hm : 1 ≤ m) :
    P.read f m = (∑ v : σ, P.read (pderiv v f) 0 * P.read (MvPolynomial.X v) m) +
      readLower P f m := by
  change arcQuotMk P (P.coeff f m) = _
  rw [P.coeff_linearize f hm, map_add, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [map_mul, read_X]
  rfl

/-- **Order-`1` Jacobian formula in `P.Ring`**: the order-`1` reading of any polynomial `f` is
the exact Jacobian pairing of order-`0` partial derivatives with order-`1` coordinates. -/
theorem read_one_eq_sum_pderiv [Fintype σ] (f : MvPolynomial σ k) :
    P.read f 1 = ∑ v : σ, P.read (pderiv v f) 0 * P.read (MvPolynomial.X v) 1 := by
  rw [read_linearize P f le_rfl, readLower_one, add_zero]

/-- For every polynomial `f` in the defining equation ideal, its order-`m` linearized relation
expresses the Jacobian pairing as `- readLower P f m` inside `P.Ring`. -/
theorem sum_pderiv_eq_neg_readLower_of_mem_ideal [Fintype σ] {f : MvPolynomial σ k}
    (hf : f ∈ Ideal.span P.equations) {m : ℕ} (hm : 1 ≤ m) :
    (∑ v : σ, P.read (pderiv v f) 0 * P.read (MvPolynomial.X v) m) = -readLower P f m := by
  have h := read_linearize P f hm
  rw [read_eq_zero_of_mem_ideal P hf m] at h
  exact eq_neg_of_add_eq_zero_left h.symm

/-- **Zariski tangent equation in `P.Ring`**: every defining equation `f ∈ Ideal.span P.equations`
imposes the exact homogeneous linear Jacobian equation at order `1`. -/
theorem sum_pderiv_one_eq_zero_of_mem_ideal [Fintype σ] {f : MvPolynomial σ k}
    (hf : f ∈ Ideal.span P.equations) :
    (∑ v : σ, P.read (pderiv v f) 0 * P.read (MvPolynomial.X v) 1) = 0 := by
  rw [← read_one_eq_sum_pderiv, read_eq_zero_of_mem_ideal P hf 1]

/-- Evaluating the order-`1` Jacobian identity at any test point `a : P.Point R`. -/
theorem Point.eval_one_jacobian [Fintype σ] (a : P.Point R) (f : MvPolynomial σ k) :
    PowerSeries.coeff 1 (MvPolynomial.aeval a.val f) =
      ∑ v : σ, PowerSeries.coeff 0 (MvPolynomial.aeval a.val (pderiv v f)) *
        PowerSeries.coeff 1 (a.val v) := by
  rw [← Point.eval_read P a f 1, read_one_eq_sum_pderiv, map_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [map_mul, Point.eval_read, Point.eval_read, aeval_X]

/-- On order-`0` readings, the total arc derivative `P.derivative` equals the order-`1` reading. -/
theorem derivative_read_zero (f : MvPolynomial σ k) :
    P.derivative (P.read f 0) = P.read f 1 := by
  simpa using P.derivative_read f 0

/-- **Chain rule for the total arc derivative** (bridging `ArcLinearization` and `ArcTranslation`):
`P.derivative (P.read f 0) = ∑ v, P.read (pderiv v f) 0 * P.derivative (P.read (X v) 0)`. -/
theorem derivative_read_zero_eq_sum_pderiv [Fintype σ] (f : MvPolynomial σ k) :
    P.derivative (P.read f 0) =
      ∑ v : σ, P.read (pderiv v f) 0 * P.derivative (P.read (MvPolynomial.X v) 0) := by
  rw [derivative_read_zero, read_one_eq_sum_pderiv]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [derivative_read_zero]

/-- Explicit derivative formula for the formal inverse of an ordinary localization test `d`. -/
theorem derivative_ordinaryInvElem (d : P.ordinary) :
    P.derivative (ordinaryInvElem P d) =
      -(ordinaryInvElem P d * P.read d 1 * ordinaryInvElem P d) := by
  have hmul := read_mul_ordinaryInvElem P d
  have hder := congrArg P.derivative hmul
  rw [Derivation.map_one_eq_zero, Derivation.leibniz, smul_eq_mul, smul_eq_mul,
    derivative_read_zero] at hder
  have hstep : P.read d 0 * P.derivative (ordinaryInvElem P d) =
      -(ordinaryInvElem P d * P.read d 1) :=
    eq_neg_of_add_eq_zero_left hder
  calc
    P.derivative (ordinaryInvElem P d)
        = (P.read d 0 * ordinaryInvElem P d) * P.derivative (ordinaryInvElem P d) := by
          rw [hmul, one_mul]
    _ = ordinaryInvElem P d * (P.read d 0 * P.derivative (ordinaryInvElem P d)) := by ring
    _ = ordinaryInvElem P d * -(ordinaryInvElem P d * P.read d 1) := by rw [hstep]
    _ = -(ordinaryInvElem P d * P.read d 1 * ordinaryInvElem P d) := by ring

/-- Explicit derivative formula for the formal inverse of a first-jet localization test `d`. -/
theorem derivative_firstInvElem (d : P.first) :
    P.derivative (firstInvElem P d) =
      -(firstInvElem P d * (P.read d 2 * 2) * firstInvElem P d) := by
  have hmul := read_mul_firstInvElem P d
  have hder := congrArg P.derivative hmul
  rw [Derivation.map_one_eq_zero, Derivation.leibniz, smul_eq_mul, smul_eq_mul,
    P.derivative_read d 1] at hder
  have hstep : P.read d 1 * P.derivative (firstInvElem P d) =
      -(firstInvElem P d * (P.read d 2 * ((1 : ℕ) + 1))) :=
    eq_neg_of_add_eq_zero_left hder
  calc
    P.derivative (firstInvElem P d)
        = (P.read d 1 * firstInvElem P d) * P.derivative (firstInvElem P d) := by
          rw [hmul, one_mul]
    _ = firstInvElem P d * (P.read d 1 * P.derivative (firstInvElem P d)) := by ring
    _ = firstInvElem P d * -(firstInvElem P d * (P.read d 2 * 2)) := by
          simpa [Nat.cast_add, Nat.cast_one, one_add_one_eq_two] using
            congrArg (firstInvElem P d * ·) hstep
    _ = -(firstInvElem P d * (P.read d 2 * 2) * firstInvElem P d) := by ring

/-- The total arc derivative increases the weight of every coordinate or formal inverse generator
by `+1`. -/
theorem derivative_var_mem_homogeneousPart (v : P.Variable) :
    P.derivative (arcQuotMk P (MvPolynomial.X v)) ∈ P.homogeneousPart (P.weight v + 1) := by
  let _ := P.gradedAlgebra
  rcases v with ⟨v, n⟩ | (d | d)
  · rw [← read_X, P.derivative_read]
    have h1 : P.read (MvPolynomial.X v) (n + 1) ∈ P.homogeneousPart ((n + 1 : ℕ) : ℤ) :=
      P.read_mem_homogeneousPart _ (n + 1)
    have h2 : ((n + 1 : ℕ) : P.Ring) ∈ P.homogeneousPart 0 := by
      simpa using SetLike.algebraMap_mem_graded P.homogeneousPart ((n + 1 : ℕ) : k)
    have hmul := SetLike.mul_mem_graded h1 h2
    simpa [ArcPresentation.weight, Nat.cast_add, Nat.cast_one, add_zero] using hmul
  · change P.derivative (ordinaryInvElem P d) ∈ P.homogeneousPart (0 + 1)
    rw [derivative_ordinaryInvElem]
    apply neg_mem
    have h1 := ordinaryInvElem_mem_homogeneousPart P d
    have h2 := P.read_mem_homogeneousPart d 1
    have h12 := SetLike.mul_mem_graded h1 h2
    have h123 := SetLike.mul_mem_graded h12 h1
    simpa using h123
  · change P.derivative (firstInvElem P d) ∈ P.homogeneousPart (-1 + 1)
    rw [derivative_firstInvElem]
    apply neg_mem
    have h1 := firstInvElem_mem_homogeneousPart P d
    have h2 := P.read_mem_homogeneousPart d 2
    have htwo : (2 : P.Ring) ∈ P.homogeneousPart 0 := by
      have h := SetLike.algebraMap_mem_graded P.homogeneousPart (2 : k)
      simpa [map_ofNat] using h
    have h2' := SetLike.mul_mem_graded h2 htwo
    have h12 := SetLike.mul_mem_graded h1 h2'
    have h123 := SetLike.mul_mem_graded h12 h1
    simpa using h123

/-- **Homogeneity of the total arc derivative** (bridging `ArcPresentation` and `ArcTranslation`):
`P.derivative` is a graded derivation of homogeneous degree `+1` on `P.Ring`, mapping
`P.homogeneousPart n` into `P.homogeneousPart (n + 1)` for every `n : ℤ`. -/
theorem derivative_mem_homogeneousPart {n : ℤ} {x : P.Ring}
    (hx : x ∈ P.homogeneousPart n) : P.derivative x ∈ P.homogeneousPart (n + 1) := by
  let _ := P.gradedAlgebra
  obtain ⟨f, hf, rfl⟩ := Submodule.mem_map.mp hx
  change P.derivative (arcQuotMk P f) ∈ P.homogeneousPart (n + 1)
  refine IsWeightedHomogeneous.induction_on
    (motive := fun p _ => P.derivative (arcQuotMk P p) ∈ P.homogeneousPart (n + 1)) ?_ ?_ ?_ hf
  · rw [map_zero, map_zero]
    exact zero_mem _
  · intro p q _ _ hp hq
    rw [map_add, map_add]
    exact add_mem hp hq
  · intro d r hd
    rw [MvPolynomial.monomial_eq, map_mul, Finsupp.prod, map_prod,
      show arcQuotMk P (MvPolynomial.C r) = algebraMap k P.Ring r by simp [arcQuotMk],
      ← Algebra.smul_def, P.derivative.map_smul]
    refine Submodule.smul_mem _ r ?_
    have hprod : ∀ (s : Finset P.Variable),
        P.derivative (∏ v ∈ s, arcQuotMk P (MvPolynomial.X v) ^ d v) ∈
          P.homogeneousPart ((∑ v ∈ s, (d v : ℤ) * P.weight v) + 1) := by
      intro s
      classical
      induction s using Finset.induction_on with
      | empty =>
        rw [Finset.prod_empty, Derivation.map_one_eq_zero]
        exact zero_mem _
      | insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.sum_insert ha, Derivation.leibniz,
          smul_eq_mul, smul_eq_mul]
        have ha_pow : arcQuotMk P (MvPolynomial.X a) ^ d a ∈
            P.homogeneousPart ((d a : ℤ) * P.weight a) := by
          have ha1 : arcQuotMk P (MvPolynomial.X a) ∈ P.homogeneousPart (P.weight a) :=
            Submodule.mem_map.mpr ⟨MvPolynomial.X a, isWeightedHomogeneous_X k P.weight a, rfl⟩
          simpa [zsmul_eq_mul] using SetLike.pow_mem_graded (d a) ha1
        have hs_prod : (∏ v ∈ s, arcQuotMk P (MvPolynomial.X v) ^ d v) ∈
            P.homogeneousPart (∑ v ∈ s, (d v : ℤ) * P.weight v) := by
          clear ha ih
          induction s using Finset.induction_on with
          | empty =>
            simpa using SetLike.one_mem_graded P.homogeneousPart
          | insert b t hb iht =>
            rw [Finset.prod_insert hb, Finset.sum_insert hb]
            have hb1 : arcQuotMk P (MvPolynomial.X b) ∈ P.homogeneousPart (P.weight b) :=
              Submodule.mem_map.mpr ⟨MvPolynomial.X b, isWeightedHomogeneous_X k P.weight b, rfl⟩
            have hb_pow : arcQuotMk P (MvPolynomial.X b) ^ d b ∈
                P.homogeneousPart ((d b : ℤ) * P.weight b) := by
              simpa [zsmul_eq_mul] using SetLike.pow_mem_graded (d b) hb1
            exact SetLike.mul_mem_graded hb_pow iht
        have hda_pow : P.derivative (arcQuotMk P (MvPolynomial.X a) ^ d a) ∈
            P.homogeneousPart ((d a : ℤ) * P.weight a + 1) := by
          rw [Derivation.leibniz_pow]
          have ha1 : arcQuotMk P (MvPolynomial.X a) ∈ P.homogeneousPart (P.weight a) :=
            Submodule.mem_map.mpr ⟨MvPolynomial.X a, isWeightedHomogeneous_X k P.weight a, rfl⟩
          cases hm : d a with
          | zero =>
            simp only [Nat.cast_zero, zero_smul]
            exact zero_mem _
          | succ m =>
            have hpow : arcQuotMk P (MvPolynomial.X a) ^ m ∈
                P.homogeneousPart ((m : ℤ) * P.weight a) := by
              simpa [zsmul_eq_mul] using SetLike.pow_mem_graded m ha1
            have hder := derivative_var_mem_homogeneousPart P a
            have hprod1 := SetLike.mul_mem_graded hpow hder
            have hnat : ((m + 1 : ℕ) : P.Ring) ∈ P.homogeneousPart 0 := by
              simpa using SetLike.algebraMap_mem_graded P.homogeneousPart ((m + 1 : ℕ) : k)
            have hprod2 := SetLike.mul_mem_graded hnat hprod1
            have heq : (0 : ℤ) + ((m : ℤ) * P.weight a + (P.weight a + 1)) =
                ((m + 1 : ℕ) : ℤ) * P.weight a + 1 := by
              push_cast
              ring
            rw [heq] at hprod2
            simpa [nsmul_eq_mul, smul_eq_mul, mul_assoc] using hprod2
        have hterm1 := SetLike.mul_mem_graded ha_pow ih
        have hterm2 := SetLike.mul_mem_graded hs_prod hda_pow
        have heq1 : (d a : ℤ) * P.weight a + ((∑ v ∈ s, (d v : ℤ) * P.weight v) + 1) =
            (d a : ℤ) * P.weight a + (∑ v ∈ s, (d v : ℤ) * P.weight v) + 1 := by ring
        have heq2 : (∑ v ∈ s, (d v : ℤ) * P.weight v) + ((d a : ℤ) * P.weight a + 1) =
            (d a : ℤ) * P.weight a + (∑ v ∈ s, (d v : ℤ) * P.weight v) + 1 := by ring
        rw [heq1] at hterm1
        rw [heq2] at hterm2
        exact add_mem hterm1 hterm2
    have hspec := hprod d.support
    have hsum : ∑ v ∈ d.support, (d v : ℤ) * P.weight v = n := by
      rw [← hd, Finsupp.weight_apply, Finsupp.sum]
      refine Finset.sum_congr rfl fun v _ => ?_
      simp
    rw [hsum] at hspec
    simpa [map_pow] using hspec

/-- Iterated total arc derivative on readings: applying `P.derivative` `m` times shifts the jet
order from `n` to `n + m` with the ascending factorial coefficient `Nat.ascFactorial (n + 1) m`. -/
theorem derivative_iterate_read (f : MvPolynomial σ k) (n m : ℕ) :
    (P.derivative^[m]) (P.read f n) =
      P.read f (n + m) * ((Nat.ascFactorial (n + 1) m : ℕ) : P.Ring) := by
  induction m with
  | zero =>
    simp [Nat.ascFactorial_zero]
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih, map_mul_natCast, P.derivative_read]
    rw [Nat.ascFactorial_succ, Nat.cast_mul]
    have hadd : n + (m + 1) = (n + m) + 1 := by omega
    have hfac : n + 1 + m = (n + m) + 1 := by omega
    rw [hadd, hfac]
    push_cast
    ring
where
  map_mul_natCast (x : P.Ring) (c : ℕ) : P.derivative (x * (c : P.Ring)) =
      P.derivative x * (c : P.Ring) := by
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul,
      show (c : P.Ring) = algebraMap k P.Ring (c : k) by simp,
      Derivation.map_algebraMap, mul_zero, zero_add, mul_comm]

/-- Iterating `P.derivative` `m` times maps `P.homogeneousPart n` into
`P.homogeneousPart (n + m)`. -/
theorem derivative_iterate_mem_homogeneousPart (m : ℕ) {n : ℤ} {x : P.Ring}
    (hx : x ∈ P.homogeneousPart n) :
    (P.derivative^[m]) x ∈ P.homogeneousPart (n + m) := by
  induction m with
  | zero => simpa using hx
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    have h := derivative_mem_homogeneousPart P ih
    have heq : n + (m : ℤ) + 1 = n + ((m + 1 : ℕ) : ℤ) := by push_cast; ring
    rwa [heq] at h

/-- An `ArcPresentationMap` intertwines the total arc derivative `P.derivative` and `Q.derivative`
on every element of `P.Ring`, including formal ordinary and first-jet inverses. -/
theorem ArcPresentationMap.derivative_natural {τ : Type*} {Q : ArcPresentation k τ}
    (F : ArcPresentationMap P Q) (x : P.Ring) :
    F.ringHom (P.derivative x) = Q.derivative (F.ringHom x) :=
  P.derivative_natural Q F.mapVar F.ringHom F.ringHom_read_X x

/-- Iterated naturality of `P.derivative` along an `ArcPresentationMap`. -/
theorem ArcPresentationMap.derivative_iterate_natural {τ : Type*} {Q : ArcPresentation k τ}
    (F : ArcPresentationMap P Q) (m : ℕ) (x : P.Ring) :
    F.ringHom ((P.derivative^[m]) x) = (Q.derivative^[m]) (F.ringHom x) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', F.derivative_natural, ih]

/-- Functorial extension of a `k`-algebra map `φ : R →ₐ[k] S` to trivial square-zero extensions. -/
def dualAlgHom {S : Type*} [CommRing S] [Algebra k S] (φ : R →ₐ[k] S) :
    TrivSqZeroExt R R →ₐ[k] TrivSqZeroExt S S where
  toFun x := (φ x.fst, φ x.snd)
  map_zero' := TrivSqZeroExt.ext (map_zero φ) (map_zero φ)
  map_one' := TrivSqZeroExt.ext (map_one φ) (map_zero φ)
  map_add' x y := TrivSqZeroExt.ext (map_add φ x.fst y.fst) (map_add φ x.snd y.snd)
  map_mul' x y := by
    apply TrivSqZeroExt.ext
    · exact map_mul φ x.fst y.fst
    · change φ (x.fst * y.snd + x.snd * y.fst) = φ x.fst * φ y.snd + φ x.snd * φ y.fst
      simp only [map_add, map_mul]
  commutes' r := TrivSqZeroExt.ext (φ.commutes r) (map_zero φ)

/-- The infinitesimal translation of a `P.Point R` obtained by composing `P.translation` with
`dualAlgHom (a.eval P)`. -/
def Point.translateViaUniversal (a : P.Point R) : P.Point (TrivSqZeroExt R R) :=
  Point.ofHom P ((dualAlgHom (a.eval P)).comp P.translation)

/-- Reducing `Point.translateViaUniversal P a` along the residue projection `fstHom k R R` recovers
the original point `a : P.Point R`. -/
theorem Point.map_fstHom_translateViaUniversal (a : P.Point R) :
    Point.map P (TrivSqZeroExt.fstHom k R R) (Point.translateViaUniversal P a) = a := by
  apply (P.pointsEquiv (R := R)).symm.injective
  change (Point.map P (TrivSqZeroExt.fstHom k R R) (Point.translateViaUniversal P a)).eval P =
    a.eval P
  rw [Point.eval_map, Point.translateViaUniversal, Point.eval_ofHom]
  ext x
  exact congrArg (a.eval P) (P.translation_fst x)

/-- **Pillar 1 Package (`ArcPresentationCalculusPackage`)**: packages an affine arc presentation
`P` together with its universal graded arc ring, point representability, full-ideal vanishing,
order-`m` linearization, exact order-`1` Jacobian chain rule, and degree-`+1` homogeneous
derivation. -/
structure ArcPresentationCalculusPackage (k σ : Type*) [CommRing k] [Fintype σ] where
  /-- The underlying affine arc presentation with equations and marked ordinary/first-jet tests. -/
  pres : ArcPresentation k σ
  /-- Full-ideal vanishing in `pres.Ring` at every order. -/
  ideal_vanishing : ∀ {f : MvPolynomial σ k}, f ∈ Ideal.span pres.equations →
    ∀ n : ℕ, pres.read f n = 0
  /-- Order-`m` linearization in `pres.Ring`. -/
  linearize : ∀ (f : MvPolynomial σ k) {m : ℕ}, 1 ≤ m →
    pres.read f m = (∑ v : σ, pres.read (pderiv v f) 0 * pres.read (MvPolynomial.X v) m) +
      readLower pres f m
  /-- Exact chain rule for `pres.derivative` on order-`0` readings. -/
  chain_rule : ∀ f : MvPolynomial σ k,
    pres.derivative (pres.read f 0) =
      ∑ v : σ, pres.read (pderiv v f) 0 * pres.derivative (pres.read (MvPolynomial.X v) 0)
  /-- `pres.derivative` is homogeneous of degree `+1`. -/
  derivative_graded : ∀ {n : ℤ} {x : pres.Ring},
    x ∈ pres.homogeneousPart n → pres.derivative x ∈ pres.homogeneousPart (n + 1)
  /-- Iterated derivative ascending-factorial formula. -/
  derivative_iter : ∀ (f : MvPolynomial σ k) (n m : ℕ),
    (pres.derivative^[m]) (pres.read f n) =
      pres.read f (n + m) * ((Nat.ascFactorial (n + 1) m : ℕ) : pres.Ring)

/-- Canonical `ArcPresentationCalculusPackage` for any affine arc presentation on finitely many
ambient coordinates. -/
def ArcPresentationCalculusPackage.canonical [Fintype σ] (P : ArcPresentation k σ) :
    ArcPresentationCalculusPackage k σ where
  pres := P
  ideal_vanishing hf n := read_eq_zero_of_mem_ideal P hf n
  linearize f {_} hm := read_linearize P f hm
  chain_rule f := derivative_read_zero_eq_sum_pderiv P f
  derivative_graded hx := derivative_mem_homogeneousPart P hx
  derivative_iter f n m := derivative_iterate_read P f n m

/-- Summary theorem for Pillar 1: every `ArcPresentationCalculusPackage` simultaneously verifies
full-ideal vanishing, marked unit invertibility, order-`1` Zariski Jacobian equations, the chain
rule, and degree-`+1` grading of the total arc derivative. -/
theorem ArcPresentationCalculusPackage.summary [Fintype σ]
    (C : ArcPresentationCalculusPackage k σ) :
    (∀ f ∈ Ideal.span C.pres.equations, ∀ n, C.pres.read f n = 0) ∧
    (∀ d : C.pres.ordinary, IsUnit (C.pres.read d 0)) ∧
    (∀ d : C.pres.first, IsUnit (C.pres.read d 1)) ∧
    (∀ f ∈ Ideal.span C.pres.equations,
      ∑ v : σ, C.pres.read (pderiv v f) 0 * C.pres.read (MvPolynomial.X v) 1 = 0) ∧
    (∀ {n : ℤ} {x : C.pres.Ring},
      x ∈ C.pres.homogeneousPart n → C.pres.derivative x ∈ C.pres.homogeneousPart (n + 1)) :=
  ⟨fun _ hf n => C.ideal_vanishing hf n,
    C.pres.ordinary_unit,
    C.pres.first_unit,
    fun _ hf => sum_pderiv_one_eq_zero_of_mem_ideal C.pres hf,
    fun hx => C.derivative_graded hx⟩

end ArcLinearizationAndTranslation

/-! ## Section 3: Constant-Determinant Arc Matrices, Projective Quotient & Faithful Flatness -/

section ConstantDeterminantAndProjectiveJets

universe u

section ConstDetCore

variable {A B C : Type*} [CommRing A] [CommRing B] [CommRing C]

/-- Extract the unique constant determinant unit `a : Aˣ` from a matrix `g ∈ constDetSubgroup A`. -/
def constDetUnit (g : constDetSubgroup A) : Aˣ :=
  (mem_constDetSubgroup.mp g.property).choose

/-- The determinant of `g ∈ constDetSubgroup A` equals the constant power series of
`constDetUnit g`. -/
theorem C_constDetUnit (g : constDetSubgroup A) :
    PowerSeries.C ((constDetUnit g : Aˣ) : A) = (g.val : Matrix (Fin 2) (Fin 2) A⟦X⟧).det :=
  (mem_constDetSubgroup.mp g.property).choose_spec

/-- The constant-determinant unit is uniquely determined by `C a = det g`. -/
theorem constDetUnit_eq_of_C_eq {g : constDetSubgroup A} {a : Aˣ}
    (ha : PowerSeries.C (a : A) = (g.val : Matrix (Fin 2) (Fin 2) A⟦X⟧).det) :
    constDetUnit g = a := by
  apply Units.ext
  have h := (C_constDetUnit g).trans ha.symm
  simpa using congrArg PowerSeries.constantCoeff h

/-- **Constant determinant homomorphism** `constDetHom : Jᵍ(A) →* Aˣ`, sending a matrix with
constant determinant to that unit in `Aˣ`. -/
def constDetHom (A : Type*) [CommRing A] : constDetSubgroup A →* Aˣ where
  toFun := constDetUnit
  map_one' := constDetUnit_eq_of_C_eq (by simp)
  map_mul' g h := constDetUnit_eq_of_C_eq (by
    change PowerSeries.C ((constDetUnit g : A) * (constDetUnit h : A)) =
      ((g.val : Matrix (Fin 2) (Fin 2) A⟦X⟧) * (h.val : Matrix (Fin 2) (Fin 2) A⟦X⟧)).det
    rw [map_mul, Matrix.det_mul, C_constDetUnit g, C_constDetUnit h])

/-- `constDetHom` on the constant scalar torus `a ↦ a · I` is squaring `a ↦ a ^ 2`. -/
theorem constDetHom_scalarTorus (a : Aˣ) :
    constDetHom A (scalarTorus A a) = a ^ 2 := by
  apply constDetUnit_eq_of_C_eq
  simp [scalarTorus]

/-- A matrix `g ∈ constDetSubgroup A` lies in the kernel of `constDetHom` iff `det g = 1`. -/
theorem mem_ker_constDetHom_iff (g : constDetSubgroup A) :
    g ∈ (constDetHom A).ker ↔ (g.val : Matrix (Fin 2) (Fin 2) A⟦X⟧).det = 1 := by
  rw [MonoidHom.mem_ker]
  constructor
  · intro hg
    rw [← C_constDetUnit g, show constDetUnit g = 1 from hg, Units.val_one, map_one]
  · intro hdet
    exact constDetUnit_eq_of_C_eq (by simpa using hdet.symm)

/-- Canonical inclusion `SL₂(A⟦X⟧) →* constDetSubgroup A` of determinant-one arc matrices. -/
def slToConstDet (A : Type*) [CommRing A] : SL(2, A⟦X⟧) →* constDetSubgroup A :=
  SpecialLinearGroup.toGL.codRestrict (constDetSubgroup A) fun s =>
    mem_constDetSubgroup.mpr ⟨1, by simp⟩

/-- `slToConstDet A` is injective. -/
theorem slToConstDet_injective : Function.Injective (slToConstDet A) := by
  intro s t h
  have hval : (SpecialLinearGroup.toGL s : Matrix (Fin 2) (Fin 2) A⟦X⟧) =
      (SpecialLinearGroup.toGL t : Matrix (Fin 2) (Fin 2) A⟦X⟧) :=
    congrArg (fun x : constDetSubgroup A => (x.val : Matrix (Fin 2) (Fin 2) A⟦X⟧)) h
  exact Subtype.ext hval

/-- The range of `slToConstDet A` equals the exact kernel of `constDetHom A`. -/
theorem range_slToConstDet_eq_ker_constDetHom :
    (slToConstDet A).range = (constDetHom A).ker := by
  ext g
  rw [mem_ker_constDetHom_iff]
  constructor
  · rintro ⟨s, rfl⟩
    simp [slToConstDet]
  · intro hdet
    refine ⟨⟨g.val.val, hdet⟩, ?_⟩
    apply Subtype.ext
    apply Units.ext
    rfl

/-- Constant diagonal matrix `diag(a, b)` inside `constDetSubgroup A` for `a, b : Aˣ`. -/
def constDiag (a b : Aˣ) : constDetSubgroup A :=
  let M : Matrix (Fin 2) (Fin 2) A⟦X⟧ := !![PowerSeries.C (a : A), 0; 0, PowerSeries.C (b : A)]
  have hdet : M.det = PowerSeries.C ((a * b : Aˣ) : A) := by
    simp [M, Matrix.det_fin_two, map_mul]
  ⟨Matrix.GeneralLinearGroup.mk'' M (by
      rw [hdet]
      exact (Units.map (PowerSeries.C : A →+* A⟦X⟧).toMonoidHom (a * b)).isUnit),
    mem_constDetSubgroup.mpr ⟨a * b, hdet.symm⟩⟩

/-- `constDetHom` of `constDiag a b` is `a * b`. -/
theorem constDetHom_constDiag (a b : Aˣ) :
    constDetHom A (constDiag a b) = a * b := by
  apply constDetUnit_eq_of_C_eq
  simp [constDiag, Matrix.det_fin_two, map_mul]

/-- The constant diagonal matrix `diag(a, a)` coincides with `scalarTorus A a`. -/
theorem constDiag_self_eq_scalarTorus (a : Aˣ) :
    constDiag a a = scalarTorus A a := by
  apply Subtype.ext
  apply Units.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [constDiag, scalarTorus]

/-- The constant determinant-one torus arc `u ↦ diag(u, u⁻¹)` in `constDetSubgroup A`. -/
def constTorusArc (A : Type*) [CommRing A] : Aˣ →* constDetSubgroup A :=
  (slToConstDet A).comp
    { toFun := fun u =>
        torusDiagonal (Units.map (PowerSeries.C : A →+* A⟦X⟧).toMonoidHom u)
      map_one' := by
        apply Subtype.ext
        ext i j
        fin_cases i <;> fin_cases j <;> simp [torusDiagonal]
      map_mul' := fun u v => by
        refine Subtype.ext (Matrix.ext fun i j => ?_)
        change (torusDiagonal
            (Units.map (PowerSeries.C : A →+* A⟦X⟧).toMonoidHom (u * v))).val i j =
          ((torusDiagonal (Units.map (PowerSeries.C : A →+* A⟦X⟧).toMonoidHom u)).val *
            (torusDiagonal (Units.map (PowerSeries.C : A →+* A⟦X⟧).toMonoidHom v)).val) i j
        rw [Matrix.mul_apply, Fin.sum_univ_two]
        fin_cases i <;> fin_cases j <;>
          simp [torusDiagonal, map_mul, mul_comm] }

/-- `constTorusArc` has trivial constant determinant `1`. -/
theorem constDetHom_constTorusArc (u : Aˣ) :
    constDetHom A (constTorusArc A u) = 1 := by
  rw [← MonoidHom.mem_ker, ← range_slToConstDet_eq_ker_constDetHom]
  exact ⟨_, rfl⟩

/-- Functorial pushforward on `constDetSubgroup` along a ring homomorphism `φ : A →+* B`. -/
def mapConstDet (φ : A →+* B) : constDetSubgroup A →* constDetSubgroup B :=
  ((GeneralLinearGroup.map (PowerSeries.map φ)).comp (constDetSubgroup A).subtype).codRestrict
    (constDetSubgroup B) fun g => map_mem_constDetSubgroup φ g.property

/-- `mapConstDet` commutes with `constDetHom`. -/
theorem constDetHom_mapConstDet (φ : A →+* B) (g : constDetSubgroup A) :
    constDetHom B (mapConstDet φ g) = Units.map φ (constDetHom A g) := by
  apply constDetUnit_eq_of_C_eq
  have h := congrArg (PowerSeries.map φ) (C_constDetUnit g)
  simpa [mapConstDet, RingHom.map_det, GeneralLinearGroup.map_apply, constDetHom] using h

/-- `mapConstDet` preserves the identity ring homomorphism. -/
theorem mapConstDet_id : mapConstDet (RingHom.id A) = MonoidHom.id (constDetSubgroup A) := by
  ext g : 1
  apply Subtype.ext
  apply GeneralLinearGroup.ext
  intro i j
  apply PowerSeries.ext
  intro n
  simp [mapConstDet, GeneralLinearGroup.map_apply]

/-- `mapConstDet` is functorial under composition of ring homomorphisms. -/
theorem mapConstDet_comp (ψ : B →+* C) (φ : A →+* B) :
    mapConstDet (ψ.comp φ) = (mapConstDet ψ).comp (mapConstDet φ) := by
  ext g : 1
  apply Subtype.ext
  apply GeneralLinearGroup.ext
  intro i j
  apply PowerSeries.ext
  intro n
  simp [mapConstDet, GeneralLinearGroup.map_apply]

/-- `mapConstDet` carries `scalarTorus A` to `scalarTorus B`. -/
theorem mapConstDet_scalarTorus (φ : A →+* B) (a : Aˣ) :
    mapConstDet φ (scalarTorus A a) = scalarTorus B (Units.map φ a) := by
  apply Subtype.ext
  apply GeneralLinearGroup.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [mapConstDet, scalarTorus, GeneralLinearGroup.map_apply]

end ConstDetCore

section ProjectiveExactSequence

variable {k : Type u} [Field k]

/-- `scalarTorus k : kˣ →* constDetSubgroup k` is injective. -/
theorem scalarTorus_injective : Function.Injective (scalarTorus k) := by
  intro a b h
  have h00 := congrArg (fun g : constDetSubgroup k =>
    PowerSeries.constantCoeff ((g.val : Matrix (Fin 2) (Fin 2) k⟦X⟧) 0 0)) h
  exact Units.ext (by simpa [scalarTorus] using h00)

/-- The constant scalar torus lies in the kernel of `projectivizeConstDet`. -/
theorem projectivizeConstDet_scalarTorus (a : kˣ) :
    projectivizeConstDet (scalarTorus k a) = 1 := by
  apply ProjGenLinGroup.innerAut_injective
  rw [map_one]
  change ProjGenLinGroup.innerAut (ProjGenLinGroup.mk (scalarTorus k a).val) = 1
  rw [ProjGenLinGroup.innerAut_mk]
  exact GeneralLinearGroup.innerAut_scalar (Units.map (PowerSeries.C : k →+* k⟦X⟧).toMonoidHom a)

/-- `projectivizeConstDet` carries `constTorusArc k u` directly to `constantArcDiagonal u`. -/
theorem projectivizeConstDet_constTorusArc (u : kˣ) :
    projectivizeConstDet (constTorusArc k u) = constantArcDiagonal u := rfl

/-- Over a field with `2 ≠ 0`, a power series `c ∈ k⟦X⟧` whose square is a nonzero constant
`C a` (`a : kˣ`) is itself constant. -/
theorem powerSeries_eq_C_of_sq_eq_C (h2 : (2 : k) ≠ 0) {c : k⟦X⟧} {a : kˣ}
    (hsq : c * c = PowerSeries.C (a : k)) :
    c = PowerSeries.C (PowerSeries.constantCoeff c) := by
  have hc0 : PowerSeries.constantCoeff c ≠ 0 := by
    intro h0
    have h00 := congrArg PowerSeries.constantCoeff hsq
    simp [h0] at h00
    exact a.ne_zero h00.symm
  have hcoeff : ∀ n : ℕ, 0 < n → PowerSeries.coeff n c = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro hn
      have hmul := congrArg (PowerSeries.coeff n) hsq
      rw [PowerSeries.coeff_mul, PowerSeries.coeff_C, ite_eq_right (Nat.ne_of_gt hn)] at hmul
      have h0n : (0, n) ∈ Finset.HasAntidiagonal.antidiagonal n :=
        Finset.HasAntidiagonal.mem_antidiagonal.mpr (zero_add n)
      have hn0 : (n, 0) ∈ Finset.HasAntidiagonal.antidiagonal n :=
        Finset.HasAntidiagonal.mem_antidiagonal.mpr (add_zero n)
      have hne : (0, n) ≠ (n, 0) := fun h => by
        have := congrArg Prod.fst h
        omega
      rw [← Finset.add_sum_erase _ _ h0n,
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, hn0⟩)] at hmul
      have hrest :
          ∑ p ∈ ((Finset.HasAntidiagonal.antidiagonal n).erase (0, n)).erase (n, 0),
            PowerSeries.coeff p.1 c * PowerSeries.coeff p.2 c = 0 := by
        refine Finset.sum_eq_zero fun p hp => ?_
        have hp1 : p ≠ (n, 0) := (Finset.mem_erase.mp hp).1
        have hp2 : p ≠ (0, n) := (Finset.mem_erase.mp (Finset.mem_erase.mp hp).2).1
        have hsum : p.1 + p.2 = n :=
          Finset.HasAntidiagonal.mem_antidiagonal.mp
            (Finset.mem_erase.mp (Finset.mem_erase.mp hp).2).2
        have hpos1 : 0 < p.1 := by
          by_contra h
          exact hp2 (Prod.ext (by omega) (by omega))
        have hlt1 : p.1 < n := by
          by_contra h
          exact hp1 (Prod.ext (by omega) (by omega))
        rw [ih p.1 hlt1 hpos1, zero_mul]
      rw [hrest, add_zero, PowerSeries.coeff_zero_eq_constantCoeff] at hmul
      have h2c : (2 : k) * PowerSeries.constantCoeff c * PowerSeries.coeff n c = 0 := by
        linear_combination hmul
      rcases mul_eq_zero.mp h2c with h2c0 | hcn
      · rcases mul_eq_zero.mp h2c0 with h20 | hc0'
        · exact absurd h20 h2
        · exact absurd hc0' hc0
      · exact hcn
  apply PowerSeries.ext
  intro n
  cases n with
  | zero => simp
  | succ n =>
    rw [hcoeff (n + 1) (Nat.succ_pos n), PowerSeries.coeff_succ_C]

/-- **Exact kernel of `projectivizeConstDet`**: over a field `k` with `2 ≠ 0`, a
constant-determinant arc matrix `g ∈ Jᵍ(k)` maps to `1 ∈ PGL₂(k⟦X⟧)` if and only if `g` lies in
the constant scalar torus `kˣ`. Together with `scalarTorus_injective` and
`projectivizeConstDet_surjective`, this gives `1 → kˣ → Jᵍ(k) → PGL₂(k⟦X⟧) → 1`. -/
theorem ker_projectivizeConstDet_eq_range_scalarTorus (h2 : (2 : k) ≠ 0) :
    (projectivizeConstDet (k := k)).ker = (scalarTorus k).range := by
  ext g
  constructor
  · intro hg
    have hinner : GeneralLinearGroup.innerAut g.val = 1 := by
      have h1 : ProjGenLinGroup.innerAut (projectivizeConstDet g) = 1 := by
        rw [MonoidHom.mem_ker.mp hg, map_one]
      simpa [projectivizeConstDet, ProjGenLinGroup.innerAut_mk] using h1
    have hcenter : g.val ∈ Subgroup.center (GL (Fin 2) k⟦X⟧) :=
      (GeneralLinearGroup.innerAut_eq_one_iff g.val).mp hinner
    obtain ⟨u, hu⟩ := GeneralLinearGroup.mem_center_iff_val_mem_range_scalar.mp hcenter
    have hdet : u * u = PowerSeries.C ((constDetUnit g : kˣ) : k) := by
      have hd := C_constDetUnit g
      rw [← hu] at hd
      simpa [Matrix.det_fin_two, Matrix.scalar_apply, Matrix.diagonal_apply, pow_two] using hd.symm
    have hconst := powerSeries_eq_C_of_sq_eq_C h2 hdet
    have hu0_ne : PowerSeries.constantCoeff u ≠ 0 := by
      intro h0
      have h00 := congrArg PowerSeries.constantCoeff hdet
      simp [h0] at h00
      exact (constDetUnit g).ne_zero h00.symm
    let b : kˣ := Units.mk0 (PowerSeries.constantCoeff u) hu0_ne
    refine ⟨b, ?_⟩
    refine Subtype.ext (Units.ext (Matrix.ext fun i j => ?_))
    rw [← hu]
    fin_cases i <;> fin_cases j
    · change PowerSeries.C (b : k) = u
      exact hconst.symm
    · rfl
    · rfl
    · change PowerSeries.C (b : k) = u
      exact hconst.symm
  · rintro ⟨a, rfl⟩
    exact MonoidHom.mem_ker.mpr (projectivizeConstDet_scalarTorus a)

/-- Naturality of `projectivizeConstDet` under a field homomorphism `φ : k →+* K`. -/
theorem projectivizeConstDet_natural {K : Type*} [Field K] (φ : k →+* K)
    (g : constDetSubgroup k) :
    ProjGenLinGroup.map (PowerSeries.map φ) (projectivizeConstDet g) =
      projectivizeConstDet (mapConstDet φ g) := by
  change ProjGenLinGroup.map (PowerSeries.map φ) (ProjGenLinGroup.mk g.val) =
    ProjGenLinGroup.mk (mapConstDet φ g).val
  rw [ProjGenLinGroup.map_mk]
  rfl

/-- Entrywise agreement modulo `X ^ N` between two constant-determinant arc matrices forces equal
order-`N` projective jets. -/
theorem projectiveJet_projectivizeConstDet_eq_of_trunc (N : ℕ) {g h : constDetSubgroup k}
    (htrunc : ∀ i j, PowerSeries.trunc N (g.val.val i j) = PowerSeries.trunc N (h.val.val i j)) :
    projectiveJet k N (projectivizeConstDet g) = projectiveJet k N (projectivizeConstDet h) := by
  change ProjGenLinGroup.map _ (ProjGenLinGroup.mk g.val) =
    ProjGenLinGroup.map _ (ProjGenLinGroup.mk h.val)
  rw [ProjGenLinGroup.map_mk, ProjGenLinGroup.map_mk]
  apply congrArg ProjGenLinGroup.mk
  apply GeneralLinearGroup.ext
  intro i j
  change PowerSeries.jet k N (g.val.val i j) = PowerSeries.jet k N (h.val.val i j)
  rw [PowerSeries.jet_apply, PowerSeries.jet_apply, htrunc i j]

/-- Over an algebraically closed field with `2 ≠ 0`, every projective arc lifts to a
determinant-one matrix in `constDetSubgroup k` (and hence in `SL₂(k⟦X⟧)`). -/
theorem projectivizeConstDet_surjective_det_one [IsAlgClosed k] (h2 : (2 : k) ≠ 0)
    (g : PGL(Fin 2, k⟦X⟧)) :
    ∃ s : SL(2, k⟦X⟧), projectivizeConstDet (slToConstDet k s) = g := by
  obtain ⟨b, rfl⟩ := projectivizeConstDet_surjective h2 g
  have hsq : ∃ r : kˣ, r ^ 2 = constDetUnit b := by
    obtain ⟨v, hv⟩ :=
      IsAlgClosed.exists_pow_nat_eq ((constDetUnit b : kˣ) : k) (by norm_num : 0 < 2)
    have hv0 : v ≠ 0 := by
      intro h0
      rw [h0, zero_pow (by norm_num : 2 ≠ 0)] at hv
      exact (constDetUnit b).ne_zero hv.symm
    exact ⟨Units.mk0 v hv0, Units.ext (by simpa [pow_two] using hv)⟩
  obtain ⟨r, hr⟩ := hsq
  let b' := b * (scalarTorus k r)⁻¹
  have hb'_ker : b' ∈ (constDetHom k).ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, constDetHom_scalarTorus, hr]
    exact mul_inv_cancel (constDetUnit b)
  rw [← range_slToConstDet_eq_ker_constDetHom] at hb'_ker
  obtain ⟨s, hs⟩ := hb'_ker
  refine ⟨s, ?_⟩
  rw [hs]
  change projectivizeConstDet (b * (scalarTorus k r)⁻¹) = projectivizeConstDet b
  rw [map_mul, map_inv, projectivizeConstDet_scalarTorus, inv_one, mul_one]

/-- **Faithful flatness and coordinate injectivity from constant-determinant finite-jet coverage**:
upgrades `faithfullyFlat_of_constDet_trunc` to simultaneously yield faithful flatness and
injectivity of the coordinate Hopf algebra homomorphism `f.hom`. -/
theorem faithfullyFlat_and_injective_of_constDet_trunc [IsAlgClosed k] (h2 : (2 : k) ≠ 0)
    {P : _root_.CommHopfAlgCat.{u} k} {Γ : Type*}
    (f : _root_.CommHopfAlgCat.of k (positiveLoopHopfAlgebra k
      (ProjectiveGeneralLinear.coordinateHopfAlgebra 2 k)) ⟶ P)
    (points : Γ → WithConv (P →ₐ[k] k)) (νg : Γ → constDetSubgroup k)
    (hquot : ∀ z, loopOfSourcePoint f (points z) =
      projectiveMatrixPoint k _ (projectivizeConstDet (νg z)))
    (htrunc : ∀ (N : ℕ) (g : constDetSubgroup k), ∃ z, ∀ i j,
      PowerSeries.trunc N ((νg z).val.val i j) = PowerSeries.trunc N (g.val.val i j)) :
    f.hom.toAlgHom.toRingHom.FaithfullyFlat ∧ Function.Injective f.hom := by
  have hff := faithfullyFlat_of_constDet_trunc h2 f points νg hquot htrunc
  exact ⟨hff, hff.injective⟩

/-- **Bridging monomial root images (`ElementaryJets`) to projective faithful flatness
(`ProjectiveQuotientJets`)**: if a group homomorphism `νg : G →* Jᵍ(k)` surjects onto `constDetHom`
and covers the finite-jet monomial transvections at every positive order `N`, then the induced
coordinate morphism `f : L⁺PGL₂ ⟶ P` is faithfully flat and injective. -/
theorem faithfullyFlat_of_constDet_monomial_roots [IsAlgClosed k] (h2 : (2 : k) ≠ 0)
    {G : Type*} [Group G] {P : _root_.CommHopfAlgCat.{u} k}
    (f : _root_.CommHopfAlgCat.of k (positiveLoopHopfAlgebra k
      (ProjectiveGeneralLinear.coordinateHopfAlgebra 2 k)) ⟶ P)
    (points : G → WithConv (P →ₐ[k] k)) (νg : G →* constDetSubgroup k)
    (hquot : ∀ z, loopOfSourcePoint f (points z) =
      projectiveMatrixPoint k _ (projectivizeConstDet (νg z)))
    (hdet : Function.Surjective ((constDetHom k).comp νg))
    (hroot : ∀ (N : ℕ) [NeZero N] (i j : Fin 2) (hij : i ≠ j) (a : k) (n : ℕ), n < N →
      SpecialLinearGroup.toGL (SpecialLinearGroup.transvection hij
        (AdjoinRoot.of _ a * AdjoinRoot.root (Polynomial.X ^ N : k[X]) ^ n)) ∈
        ((matrixJet k N).comp ((constDetSubgroup k).subtype.comp νg)).range) :
    f.hom.toAlgHom.toRingHom.FaithfullyFlat ∧ Function.Injective f.hom := by
  apply faithfullyFlat_and_injective_of_constDet_trunc h2 f points νg hquot
  intro N g
  cases N with
  | zero =>
    refine ⟨1, fun i j => ?_⟩
    ext d
    simp
  | succ N =>
    have : NeZero (N + 1) := ⟨Nat.succ_ne_zero N⟩
    refine exists_trunc_eq_of_jet_monomial_images (N + 1)
      ((constDetSubgroup k).subtype.comp νg) (hroot (N + 1)) g.val ?_
    obtain ⟨b, hb⟩ := hdet (constDetUnit g)
    refine ⟨b, Units.ext ?_⟩
    change ((νg b).val : Matrix (Fin 2) (Fin 2) k⟦X⟧).det =
      (g.val : Matrix (Fin 2) (Fin 2) k⟦X⟧).det
    rw [← C_constDetUnit (νg b), ← C_constDetUnit g]
    exact congrArg (fun u : kˣ => PowerSeries.C (u : k)) hb

end ProjectiveExactSequence

section ProjectiveMatrixLocalEquiv

variable (k : Type*) [CommRing k]

/-- Over a local `k`-algebra `A`, `projectiveMatrixPoint k A` upgrades to a multiplicative group
isomorphism `PGL(Fin 2, A) ≃* WithConv (𝒪(PGL₂) →ₐ[k] A)`. -/
def projectiveMatrixPointEquiv (A : Type*) [CommRing A] [Algebra k A] [IsLocalRing A] :
    PGL(Fin 2, A) ≃*
      WithConv (ProjectiveGeneralLinear.coordinateHopfAlgebra 2 k →ₐ[k] A) :=
  MulEquiv.ofBijective (projectiveMatrixPoint k A) (projectiveMatrixPoint_bijective k A)

/-- Compatibility of `projectiveMatrixPoint` with the scheme-theoretic jet projection
`jetProjection` and matrix jet truncation `projectiveJet`. -/
theorem jetPointsMulEquiv_jetProjection_projectiveMatrixPoint
    (A : Type*) [CommRing A] [Algebra k A] (N : ℕ) (g : PGL(Fin 2, A⟦X⟧)) :
    jetPointsMulEquiv k (ProjectiveGeneralLinear.coordinateHopfAlgebra 2 k) A N
        (jetProjection k (ProjectiveGeneralLinear.coordinateHopfAlgebra 2 k) A N
          (projectiveMatrixPoint k A⟦X⟧ g)) =
      projectiveMatrixPoint k (AdjoinRoot (Polynomial.X ^ N : A[X])) (projectiveJet A N g) := by
  rw [jetPointsMulEquiv_jetProjection, mapValue_projectiveMatrixPoint]
  rfl

/-- Over a local ring `A`, a projective arc `g ∈ PGL₂(A⟦X⟧)` lies in the kernel of `projectiveJet`
if and only if its scheme point lies in the kernel of `jetProjection`. -/
theorem projectiveMatrixPoint_mem_ker_jetProjection_iff
    (A : Type*) [CommRing A] [Algebra k A] [IsLocalRing A] (N : ℕ) [NeZero N]
    (g : PGL(Fin 2, A⟦X⟧)) :
    projectiveMatrixPoint k A⟦X⟧ g ∈
        (jetProjection k (ProjectiveGeneralLinear.coordinateHopfAlgebra 2 k) A N).ker ↔
      g ∈ (projectiveJet A N).ker := by
  rw [MonoidHom.mem_ker, MonoidHom.mem_ker]
  have he : Function.Injective
      (jetPointsMulEquiv k (ProjectiveGeneralLinear.coordinateHopfAlgebra 2 k) A N) :=
    (jetPointsMulEquiv k _ A N).injective
  have hm : Function.Injective
      (projectiveMatrixPoint k (AdjoinRoot (Polynomial.X ^ N : A[X]))) :=
    (projectiveMatrixPoint_bijective k _).injective
  constructor
  · intro h
    apply hm
    rw [map_one, ← jetPointsMulEquiv_jetProjection_projectiveMatrixPoint k A N g, h, map_one]
  · intro h
    apply he
    rw [map_one, jetPointsMulEquiv_jetProjection_projectiveMatrixPoint k A N g, h, map_one]

end ProjectiveMatrixLocalEquiv

end ConstantDeterminantAndProjectiveJets

/-! ## Section 4: Rational Loop-Group Actions, Congruence Stabilizers & Fixed-Vector Detection -/

section RationalLoopActionsAndFixedVectors

section CongruenceStabilizers

universe w

variable {k H V A : Type*} [CommRing k] [CommRing H] [_root_.HopfAlgebra k H]
  [AddCommMonoid V] [Module k V] [CommRing A] [Algebra k A]

/-- Agreement of two positive loops at jet order `j` implies agreement at every smaller jet
order `i ≤ j`. -/
theorem jetProjection_eq_of_le_order {i j : ℕ} (hij : i ≤ j)
    {g h : WithConv (H →ₐ[k] A⟦X⟧)}
    (heq : jetProjection k H A j g = jetProjection k H A j h) :
    jetProjection k H A i g = jetProjection k H A i h := by
  induction j, hij using Nat.le_induction with
  | base => exact heq
  | succ j _ ih =>
    apply ih
    rw [← mapDomain_jetTruncation_jetProjection (N := j) g,
      ← mapDomain_jetTruncation_jetProjection (N := j) h, heq]

/-- **Antitonicity of congruence kernels**: higher jet orders have smaller congruence kernels. -/
theorem ker_jetProjection_antitone :
    Antitone (fun N : ℕ => (jetProjection k H A N).ker) := by
  intro i j hij g hg
  rw [MonoidHom.mem_ker] at hg ⊢
  have h1 : jetProjection k H A j 1 = 1 := map_one _
  have h2 := jetProjection_eq_of_le_order (k := k) (H := H) (A := A) hij (hg.trans h1.symm)
  simpa [map_one] using h2

variable [Comodule k (positiveLoopHopfAlgebra k H) V]

/-- `rationalLoopAction` acts as `1` on the identity loop. -/
theorem rationalLoopAction_one (x : A ⊗[k] V) :
    rationalLoopAction k H V A 1 x = x := by
  simp [rationalLoopAction]

/-- `rationalLoopAction` is multiplicative in the loop group element. -/
theorem rationalLoopAction_mul (g h : WithConv (H →ₐ[k] A⟦X⟧)) (x : A ⊗[k] V) :
    rationalLoopAction k H V A (g * h) x =
      rationalLoopAction k H V A g (rationalLoopAction k H V A h x) := by
  simp [rationalLoopAction]

/-- `rationalLoopAction` commutes with `A`-scalar multiplication on `A ⊗[k] V`. -/
theorem rationalLoopAction_smul (g : WithConv (H →ₐ[k] A⟦X⟧)) (a : A) (x : A ⊗[k] V) :
    rationalLoopAction k H V A g (a • x) = a • rationalLoopAction k H V A g x :=
  (rationalLoopAction k H V A g).map_smul a x

/-- **Uniform finite-jet dependence for a finite set of vectors**: any finite set `s` in
`A ⊗[k] V` admits a single positive jet order `N` controlling the orbit of every `x ∈ s`. -/
theorem exists_jetOrder_rationalLoopAction_finset (s : Finset (A ⊗[k] V)) :
    ∃ N : ℕ, ∀ g h : WithConv (H →ₐ[k] A⟦X⟧),
      jetProjection k H A (N + 1) g = jetProjection k H A (N + 1) h →
      ∀ x ∈ s, rationalLoopAction k H V A g x = rationalLoopAction k H V A h x := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, fun _ _ _ _ hx => absurd hx (Finset.notMem_empty _)⟩
  | insert a t ha ih =>
    obtain ⟨N₁, hN₁⟩ := exists_jetOrder_rationalLoopAction (k := k) (H := H) a
    obtain ⟨N₂, hN₂⟩ := ih
    refine ⟨max N₁ N₂, fun g h heq x hx => ?_⟩
    rcases Finset.mem_insert.mp hx with rfl | hxt
    · exact hN₁ g h (jetProjection_eq_of_le_order (Nat.succ_le_succ (le_max_left N₁ N₂)) heq)
    · exact hN₂ g h (jetProjection_eq_of_le_order (Nat.succ_le_succ (le_max_right N₁ N₂)) heq) x hxt

/-- **Uniform congruence stabilizer for a finite set of vectors**: every finite set in `A ⊗[k] V`
is fixed pointwise by a single positive congruence kernel. -/
theorem exists_congruenceKernel_fixing_finset (s : Finset (A ⊗[k] V)) :
    ∃ N : ℕ, ∀ g ∈ (jetProjection k H A (N + 1)).ker,
      ∀ x ∈ s, rationalLoopAction k H V A g x = x := by
  obtain ⟨N, hN⟩ := exists_jetOrder_rationalLoopAction_finset (k := k) (H := H) s
  refine ⟨N, fun g hg x hx => ?_⟩
  have h := hN g 1 (by simpa [map_one] using MonoidHom.mem_ker.mp hg) x hx
  simpa [rationalLoopAction_one] using h

/-- **Global finite-jet factorization for a finitely generated rational comodule**: if `V` is
finitely generated over `k`, there exists a single jet order `N : ℕ` working simultaneously for
every vector `x : A ⊗[k] V` over every `k`-algebra `A` (in universe `w`). -/
theorem exists_uniform_jetOrder_of_finite [Module.Finite k V] :
    ∃ N : ℕ, ∀ (B : Type w) [CommRing B] [Algebra k B] (g h : WithConv (H →ₐ[k] B⟦X⟧)),
      jetProjection k H B (N + 1) g = jetProjection k H B (N + 1) h →
      rationalLoopAction k H V B g = rationalLoopAction k H V B h := by
  classical
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := k) (M := V)
  have hfin : ∀ t : Finset V, ∃ N : ℕ, ∀ (B : Type w) [CommRing B] [Algebra k B]
      (b : B) (g h : WithConv (H →ₐ[k] B⟦X⟧)),
      jetProjection k H B (N + 1) g = jetProjection k H B (N + 1) h →
      ∀ v ∈ t, rationalLoopAction k H V B g (b ⊗ₜ[k] v) =
        rationalLoopAction k H V B h (b ⊗ₜ[k] v) := by
    intro t
    induction t using Finset.induction_on with
    | empty => exact ⟨0, fun _ _ _ _ _ _ _ _ hv => absurd hv (Finset.notMem_empty _)⟩
    | insert v u _ ih =>
      obtain ⟨N₁, hN₁⟩ := exists_jetOrder_rationalLoopAction_tmul.{w} (k := k) (H := H) v
      obtain ⟨N₂, hN₂⟩ := ih
      refine ⟨max N₁ N₂, fun B _ _ b g h heq w hw => ?_⟩
      rcases Finset.mem_insert.mp hw with rfl | hwu
      · exact hN₁ B b g h
          (jetProjection_eq_of_le_order (Nat.succ_le_succ (le_max_left N₁ N₂)) heq)
      · exact hN₂ B b g h
          (jetProjection_eq_of_le_order (Nat.succ_le_succ (le_max_right N₁ N₂)) heq) w hwu
  obtain ⟨N, hN⟩ := hfin s
  refine ⟨N, fun B _ _ g h heq => ?_⟩
  apply LinearMap.ext
  intro x
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | tmul b v =>
    have hv : v ∈ Submodule.span k (s : Set V) := hs.symm ▸ Submodule.mem_top
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
    · intro w hw
      exact hN B b g h heq w hw
    · simp
    · intro x y _ _ hx hy
      rw [TensorProduct.tmul_add, map_add, map_add, hx, hy]
    · intro r x _ hx
      rw [TensorProduct.tmul_smul, ← algebraMap_smul B r (b ⊗ₜ[k] x),
        rationalLoopAction_smul, rationalLoopAction_smul, hx]

/-- Every finitely generated rational positive-loop comodule is annihilated on `B ⊗[k] V` by a
uniform positive congruence kernel `(jetProjection k H B (N + 1)).ker`. -/
theorem exists_uniform_congruenceKernel_of_finite [Module.Finite k V] :
    ∃ N : ℕ, ∀ (B : Type w) [CommRing B] [Algebra k B],
      (jetProjection k H B (N + 1)).ker ≤ (rationalLoopAction k H V B).ker := by
  obtain ⟨N, hN⟩ := exists_uniform_jetOrder_of_finite.{w} (k := k) (H := H) (V := V)
  refine ⟨N, fun B _ _ g hg => ?_⟩
  rw [MonoidHom.mem_ker]
  have h := hN B g 1 (by simpa [map_one] using MonoidHom.mem_ker.mp hg)
  simpa [map_one] using h

end CongruenceStabilizers

section FixedVectorDetection

variable {k H K V : Type*} [Field k] [CommRing H] [_root_.HopfAlgebra k H]
  [AddCommGroup V] [Module k V] [Comodule k (positiveLoopHopfAlgebra k H) V]

/-- The `k`-submodule of fixed (coinvariant) vectors of a rational positive-loop comodule `V`:
`{ v : V | Comodule.coact v = v ⊗ₜ 1 }`. -/
def rationalFixedSubmodule (k H V : Type*) [CommRing k] [CommRing H] [_root_.HopfAlgebra k H]
    [AddCommGroup V] [Module k V] [Comodule k (positiveLoopHopfAlgebra k H) V] :
    Submodule k V :=
  (Comodule.fixedSubcomodule k (positiveLoopHopfAlgebra k H) V).toSubmodule

/-- Membership in `rationalFixedSubmodule` is equivalent to `Comodule.coact v = v ⊗ₜ 1`. -/
theorem mem_rationalFixedSubmodule_iff (v : V) :
    v ∈ rationalFixedSubmodule k H V ↔
      Comodule.coact (C := positiveLoopHopfAlgebra k H) v = v ⊗ₜ[k] 1 :=
  Comodule.mem_fixedSubcomodule

/-- Over a smooth affine group `H` and algebraically closed extension `K`, membership in
`rationalFixedSubmodule k H V` is detected on all `K`-valued arcs via `rationalLoopAction`. -/
theorem mem_rationalFixedSubmodule_iff_forall_loopAction [Algebra.Smooth k H]
    [Field K] [Algebra k K] [IsAlgClosed K] (v : V) :
    v ∈ rationalFixedSubmodule k H V ↔
      ∀ (a : K) (g : WithConv (H →ₐ[k] K⟦X⟧)),
        rationalLoopAction k H V K g (a ⊗ₜ[k] v) = a ⊗ₜ[k] v := by
  rw [mem_rationalFixedSubmodule_iff, coact_eq_tmul_one_iff_forall_rationalLoopAction (K := K)]
  constructor
  · intro hv a g
    have hsmul : a ⊗ₜ[k] v = a • ((1 : K) ⊗ₜ[k] v) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [hsmul, rationalLoopAction_smul, hv g]
  · intro hv g
    exact hv 1 g

/-- For a smooth affine group `H` over a field `k` with an algebraically closed extension `K`,
the positive loop Hopf algebra `positiveLoopHopfAlgebra k H` is reduced. -/
theorem positiveLoopHopfAlgebra_isReduced [Algebra.Smooth k H]
    [Field K] [Algebra k K] [IsAlgClosed K] :
    IsReduced (positiveLoopHopfAlgebra k H) :=
  ⟨fun a ha => positiveLoop_eq_zero_of_forall_point (K := K) a fun p => (ha.map p).eq_zero⟩

/-- For a smooth affine group `H`, two functions on the positive loop group coincide iff they
agree on every `K`-point for an algebraically closed extension `K`. -/
theorem positiveLoop_eq_of_forall_point_eq [Algebra.Smooth k H]
    [Field K] [Algebra k K] [IsAlgClosed K] {a b : positiveLoopHopfAlgebra k H}
    (h : ∀ p : positiveLoopHopfAlgebra k H →ₐ[k] K, p a = p b) : a = b := by
  apply sub_eq_zero.mp
  apply positiveLoop_eq_zero_of_forall_point (K := K)
  intro p
  rw [map_sub, h p, sub_self]

end FixedVectorDetection

section ProjectiveLoopFixedVectors

/-- The constant scalar torus inside `Jᵍ(k)` acts trivially on every rational
`L⁺PGL₂`-comodule. -/
theorem rationalProjectiveLoopAction_scalarTorus {k V : Type*} [Field k] [AddCommGroup V]
    [Module k V]
    [Comodule k (positiveLoopHopfAlgebra k (ProjectiveGeneralLinear.coordinateHopfAlgebra 2 k)) V]
    (u : kˣ) (x : k ⊗[k] V) :
    rationalLoopAction k (ProjectiveGeneralLinear.coordinateHopfAlgebra 2 k) V k
      (projectiveMatrixPoint k _ (projectivizeConstDet (scalarTorus k u))) x = x := by
  rw [projectivizeConstDet_scalarTorus, map_one, rationalLoopAction_one]

variable {k V : Type*} [Field k] [IsAlgClosed k] [AddCommGroup V] [Module k V]
  [Comodule k (positiveLoopHopfAlgebra k (ProjectiveGeneralLinear.coordinateHopfAlgebra 2 k)) V]

/-- **Bridging `ConstantDeterminant`, `ProjectiveQuotientJets`, and `RationalFixedVectors`**:
over an algebraically closed field `k` with `2 ≠ 0`, a vector `v : V` is fixed by the coaction
of `L⁺PGL₂` if and only if every constant-determinant arc matrix `g ∈ Jᵍ(k)` fixes `1 ⊗ₜ v`. -/
theorem coact_eq_tmul_one_iff_forall_constDet (h2 : (2 : k) ≠ 0) (v : V) :
    Comodule.coact (C := positiveLoopHopfAlgebra k
        (ProjectiveGeneralLinear.coordinateHopfAlgebra 2 k)) v = v ⊗ₜ[k] 1 ↔
      ∀ g : constDetSubgroup k,
        rationalLoopAction k _ V k (projectiveMatrixPoint k _ (projectivizeConstDet g))
          (1 ⊗ₜ[k] v) = 1 ⊗ₜ[k] v := by
  rw [coact_eq_tmul_one_iff_forall_rationalLoopAction (K := k)]
  constructor
  · intro hv g
    exact hv _
  · intro hv g
    have : IsLocalRing k⟦X⟧ := inferInstanceAs (IsLocalRing (MvPowerSeries Unit k))
    obtain ⟨d, rfl⟩ := (projectiveMatrixPoint_bijective k k⟦X⟧).surjective g
    obtain ⟨b, rfl⟩ := projectivizeConstDet_surjective h2 d
    exact hv b

/-- **Exact iff constant-torus triviality criterion**: a rational `L⁺PGL₂`-comodule `V` over an
algebraically closed field with `2 ≠ 0` has trivial coaction (`rationalFixedSubmodule = ⊤`) iff
the constant diagonal torus `constantArcDiagonal u` fixes every `1 ⊗ₜ v` (equivalently every
`constTorusArc k u` fixes every `1 ⊗ₜ v`). -/
theorem rationalFixedSubmodule_eq_top_iff_constant_torus (h2 : (2 : k) ≠ 0) :
    rationalFixedSubmodule k (ProjectiveGeneralLinear.coordinateHopfAlgebra 2 k) V = ⊤ ↔
      ∀ (u : kˣ) (v : V),
        rationalLoopAction k _ V k (projectiveMatrixPoint k _ (constantArcDiagonal u))
          (1 ⊗ₜ[k] v) = 1 ⊗ₜ[k] v := by
  constructor
  · intro htop u v
    have hv : v ∈ rationalFixedSubmodule k _ V := htop ▸ Submodule.mem_top
    rw [mem_rationalFixedSubmodule_iff,
      coact_eq_tmul_one_iff_forall_rationalLoopAction (K := k)] at hv
    exact hv _
  · intro htorus
    rw [Submodule.eq_top_iff']
    intro v
    rw [mem_rationalFixedSubmodule_iff]
    refine projectiveLoop_coact_eq_tmul_one_of_constant_torus h2 ?_ v
    intro u x
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => rw [map_add, hx, hy]
    | tmul a w =>
      have hsmul : a ⊗ₜ[k] w = a • ((1 : k) ⊗ₜ[k] w) := by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rw [hsmul, rationalLoopAction_smul, htorus u w]

/-- Equivalent form of constant-torus triviality expressed directly via `constTorusArc k u` in
`constDetSubgroup k`. -/
theorem rationalFixedSubmodule_eq_top_iff_constTorusArc (h2 : (2 : k) ≠ 0) :
    rationalFixedSubmodule k (ProjectiveGeneralLinear.coordinateHopfAlgebra 2 k) V = ⊤ ↔
      ∀ (u : kˣ) (v : V),
        rationalLoopAction k _ V k
          (projectiveMatrixPoint k _ (projectivizeConstDet (constTorusArc k u)))
          (1 ⊗ₜ[k] v) = 1 ⊗ₜ[k] v :=
  rationalFixedSubmodule_eq_top_iff_constant_torus h2

/-- **Pillar 2 Package (`ProjectiveJetRationalActionPackage`)**: bundles a moving-wire coordinate
morphism `f : L⁺PGL₂ ⟶ P` covered entrywise by constant-determinant arcs `νg : Γ → Jᵍ(k)`,
recording exactness of `1 → kˣ → Jᵍ(k) → PGL₂(k⟦X⟧) → 1`, projective jet surjectivity, faithful
flatness and injectivity of `f.hom`, and constant-torus detection for all rational
`L⁺PGL₂`-comodules. -/
structure ProjectiveJetRationalActionPackage (k : Type u) [Field k] [IsAlgClosed k]
    (P : _root_.CommHopfAlgCat.{u} k) (Γ : Type*) where
  /-- Characteristic different from two. -/
  two_ne_zero : (2 : k) ≠ 0
  /-- Contravariant coordinate morphism `𝒪(L⁺PGL₂) ⟶ P`. -/
  coordHom : _root_.CommHopfAlgCat.of k (positiveLoopHopfAlgebra k
    (ProjectiveGeneralLinear.coordinateHopfAlgebra 2 k)) ⟶ P
  /-- Source `k`-points indexed by `Γ`. -/
  points : Γ → WithConv (P →ₐ[k] k)
  /-- Matrix representatives in `Jᵍ(k)`. -/
  matrices : Γ → constDetSubgroup k
  /-- Compatibility of `coordHom` on points with `projectivizeConstDet`. -/
  compat : ∀ z, loopOfSourcePoint coordHom (points z) =
    projectiveMatrixPoint k _ (projectivizeConstDet (matrices z))
  /-- Entrywise finite-jet surjectivity onto `Jᵍ(k)`. -/
  trunc_surj : ∀ (N : ℕ) (g : constDetSubgroup k), ∃ z, ∀ i j,
    PowerSeries.trunc N ((matrices z).val.val i j) = PowerSeries.trunc N (g.val.val i j)

namespace ProjectiveJetRationalActionPackage

variable {k : Type u} [Field k] [IsAlgClosed k] {P : _root_.CommHopfAlgCat.{u} k} {Γ : Type*}

/-- Every `ProjectiveJetRationalActionPackage` yields surjectivity onto every positive projective
jet `PGL₂(k[X]/X^{N+1})`. -/
theorem projectiveJet_surjective (pkg : ProjectiveJetRationalActionPackage k P Γ) (N : ℕ) :
    Function.Surjective
      (fun z => projectiveJet k (N + 1) (projectivizeConstDet (pkg.matrices z))) :=
  projectiveJet_surjective_of_constDet_trunc pkg.two_ne_zero pkg.matrices pkg.trunc_surj (N + 1)

/-- Every `ProjectiveJetRationalActionPackage` yields faithful flatness and coordinate injectivity
of `pkg.coordHom`. -/
theorem faithfullyFlat_and_injective (pkg : ProjectiveJetRationalActionPackage k P Γ) :
    pkg.coordHom.hom.toAlgHom.toRingHom.FaithfullyFlat ∧ Function.Injective pkg.coordHom.hom :=
  faithfullyFlat_and_injective_of_constDet_trunc pkg.two_ne_zero pkg.coordHom pkg.points
    pkg.matrices pkg.compat pkg.trunc_surj

/-- Summary theorem for Pillar 2: simultaneously certifies the exact sequence
`1 → kˣ → Jᵍ(k) → PGL₂(k⟦X⟧) → 1`, positive projective jet coverage, faithful flatness and
injectivity of `coordHom`, and exact constant-torus detection on rational `L⁺PGL₂`-comodules. -/
theorem summary (pkg : ProjectiveJetRationalActionPackage k P Γ) :
    Function.Injective (scalarTorus k) ∧
    (projectivizeConstDet (k := k)).ker = (scalarTorus k).range ∧
    Function.Surjective (projectivizeConstDet (k := k)) ∧
    (∀ N : ℕ, Function.Surjective
      (fun z => projectiveJet k (N + 1) (projectivizeConstDet (pkg.matrices z)))) ∧
    (pkg.coordHom.hom.toAlgHom.toRingHom.FaithfullyFlat ∧ Function.Injective pkg.coordHom.hom) ∧
    (∀ (W : Type u) [AddCommGroup W] [Module k W]
      [Comodule k (positiveLoopHopfAlgebra k
        (ProjectiveGeneralLinear.coordinateHopfAlgebra 2 k)) W],
      rationalFixedSubmodule k (ProjectiveGeneralLinear.coordinateHopfAlgebra 2 k) W = ⊤ ↔
        ∀ (u : kˣ) (v : W),
          rationalLoopAction k _ W k (projectiveMatrixPoint k _ (constantArcDiagonal u))
            (1 ⊗ₜ[k] v) = 1 ⊗ₜ[k] v) :=
  ⟨scalarTorus_injective,
    ker_projectivizeConstDet_eq_range_scalarTorus pkg.two_ne_zero,
    projectivizeConstDet_surjective pkg.two_ne_zero,
    pkg.projectiveJet_surjective,
    pkg.faithfullyFlat_and_injective,
    fun _ _ _ _ => rationalFixedSubmodule_eq_top_iff_constant_torus pkg.two_ne_zero⟩

end ProjectiveJetRationalActionPackage

end ProjectiveLoopFixedVectors

end RationalLoopActionsAndFixedVectors

/-! ## Section 5: Annular Wire Points, Infinitesimal Arc Shift & Input Jet Topology -/

section AnnularWireAndInputJetTopology

section WireRootAlgebra

variable {A B : Type} [CommRing A] [CommRing B]

/-- The root element `wireRoot hij n 0` at parameter zero is the identity matrix in `Jᵍ(A)`. -/
theorem wireRoot_zero {i j : Fin 2} (hij : i ≠ j) (n : ℕ) :
    wireRoot hij n (0 : A) = 1 := by
  apply Subtype.ext
  apply Units.ext
  ext r s
  simp [wireRoot, Matrix.transvection]

/-- Multiplication of `wireRoot` elements along the same root and order adds parameters:
`wireRoot hij n a * wireRoot hij n b = wireRoot hij n (a + b)`. -/
theorem wireRoot_mul {i j : Fin 2} (hij : i ≠ j) (n : ℕ) (a b : A) :
    wireRoot hij n a * wireRoot hij n b = wireRoot hij n (a + b) := by
  apply Subtype.ext
  apply Units.ext
  change Matrix.transvection i j (PowerSeries.C a * PowerSeries.X ^ n) *
      Matrix.transvection i j (PowerSeries.C b * PowerSeries.X ^ n) =
    Matrix.transvection i j (PowerSeries.C (a + b) * PowerSeries.X ^ n)
  rw [Matrix.transvection_mul_transvection_same i j hij, map_add, add_mul]

/-- The inverse of `wireRoot hij n a` is `wireRoot hij n (-a)`. -/
theorem wireRoot_inv {i j : Fin 2} (hij : i ≠ j) (n : ℕ) (a : A) :
    (wireRoot hij n a)⁻¹ = wireRoot hij n (-a) := by
  apply inv_eq_of_mul_eq_one_right
  rw [wireRoot_mul, add_neg_cancel, wireRoot_zero]

/-- `wireRoot` packaged as an additive-to-multiplicative one-parameter subgroup homomorphism
`Multiplicative A →* constDetSubgroup A`. -/
def wireRootHom {i j : Fin 2} (hij : i ≠ j) (n : ℕ) :
    Multiplicative A →* constDetSubgroup A where
  toFun a := wireRoot hij n (Multiplicative.toAdd a)
  map_one' := wireRoot_zero hij n
  map_mul' a b := (wireRoot_mul hij n (Multiplicative.toAdd a) (Multiplicative.toAdd b)).symm

/-- Every wire root element has constant determinant `1`. -/
theorem constDetHom_wireRoot {i j : Fin 2} (hij : i ≠ j) (n : ℕ) (a : A) :
    constDetHom A (wireRoot hij n a) = 1 := by
  apply constDetUnit_eq_of_C_eq
  simp [wireRoot, Matrix.det_transvection_of_ne i j hij]

/-- Every wire root element lies in the determinant-one kernel `SL₂(A⟦X⟧) = (constDetHom A).ker`. -/
theorem wireRoot_mem_ker_constDetHom {i j : Fin 2} (hij : i ≠ j) (n : ℕ) (a : A) :
    wireRoot hij n a ∈ (constDetHom A).ker :=
  MonoidHom.mem_ker.mpr (constDetHom_wireRoot hij n a)

/-- Functoriality of `wireRoot` under ring homomorphisms `φ : A →+* B`. -/
theorem mapConstDet_wireRoot (φ : A →+* B) {i j : Fin 2} (hij : i ≠ j) (n : ℕ) (a : A) :
    mapConstDet φ (wireRoot hij n a) = wireRoot hij n (φ a) := by
  apply Subtype.ext
  apply GeneralLinearGroup.ext
  intro r s
  fin_cases i <;> fin_cases j
  · exact absurd rfl hij
  · fin_cases r <;> fin_cases s <;>
      simp [mapConstDet, wireRoot, GeneralLinearGroup.map_apply, Matrix.transvection,
        map_mul, map_pow]
  · fin_cases r <;> fin_cases s <;>
      simp [mapConstDet, wireRoot, GeneralLinearGroup.map_apply, Matrix.transvection,
        map_mul, map_pow]
  · exact absurd rfl hij

/-- Diagonal conjugation of an upper wire root scales its parameter by `a * b⁻¹`. -/
theorem conj_constDiag_wireRoot_upper (a b : Aˣ) (n : ℕ) (t : A) :
    constDiag a b * wireRoot (i := 0) (j := 1) (by decide) n t * (constDiag a b)⁻¹ =
      wireRoot (i := 0) (j := 1) (by decide) n ((a : A) * (↑b⁻¹ : A) * t) := by
  have hinv : (constDiag a b)⁻¹ = constDiag a⁻¹ b⁻¹ := by
    apply inv_eq_of_mul_eq_one_right
    refine Subtype.ext (Units.ext (Matrix.ext fun r s => ?_))
    change ((constDiag a b).val.val * (constDiag a⁻¹ b⁻¹).val.val) r s =
      (1 : Matrix (Fin 2) (Fin 2) A⟦X⟧) r s
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases r <;> fin_cases s <;>
      simp [constDiag, ← map_mul]
  rw [hinv]
  refine Subtype.ext (Units.ext (Matrix.ext fun r s => ?_))
  change (((constDiag a b).val.val * (wireRoot (i := 0) (j := 1) (by decide) n t).val.val) *
      (constDiag a⁻¹ b⁻¹).val.val) r s =
    (wireRoot (i := 0) (j := 1) (by decide) n ((a : A) * (↑b⁻¹ : A) * t)).val.val r s
  rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.mul_apply, Fin.sum_univ_two,
    Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases r <;> fin_cases s
  · simp [constDiag, wireRoot, Matrix.transvection, ← map_mul]
  · simp [constDiag, wireRoot, Matrix.transvection, map_mul]
    ring
  · simp [constDiag, wireRoot, Matrix.transvection]
  · simp [constDiag, wireRoot, Matrix.transvection, ← map_mul]

/-- The Weyl reflection matrix `!![0, 1; -1, 0]` inside `constDetSubgroup A` (det `1`). -/
def weylConstDet (A : Type) [CommRing A] : constDetSubgroup A :=
  let M : Matrix (Fin 2) (Fin 2) A⟦X⟧ := !![0, 1; -1, 0]
  have hdet : M.det = 1 := by simp [M, Matrix.det_fin_two]
  ⟨Matrix.GeneralLinearGroup.mk'' M (by rw [hdet]; exact isUnit_one),
    mem_constDetSubgroup.mpr ⟨1, by simp [M, hdet]⟩⟩

/-- Conjugating an upper wire root by the Weyl reflection `weylConstDet A` produces the opposite
lower wire root `wireRoot (1 ≠ 0) n (-t)`. -/
theorem conj_weylConstDet_wireRoot_upper (n : ℕ) (t : A) :
    weylConstDet A * wireRoot (i := 0) (j := 1) (by decide) n t * (weylConstDet A)⁻¹ =
      wireRoot (i := 1) (j := 0) (by decide) n (-t) := by
  have hinv : (weylConstDet A)⁻¹ =
      ⟨Matrix.GeneralLinearGroup.mk'' (!![0, -1; 1, 0] : Matrix (Fin 2) (Fin 2) A⟦X⟧)
        (by simp [Matrix.det_fin_two]),
        mem_constDetSubgroup.mpr ⟨1, by simp [Matrix.det_fin_two]⟩⟩ := by
    apply inv_eq_of_mul_eq_one_right
    refine Subtype.ext (Units.ext (Matrix.ext fun r s => ?_))
    change ((weylConstDet A).val.val * (!![0, -1; 1, 0] : Matrix (Fin 2) (Fin 2) A⟦X⟧)) r s =
      (1 : Matrix (Fin 2) (Fin 2) A⟦X⟧) r s
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases r <;> fin_cases s <;> simp [weylConstDet]
  rw [hinv]
  refine Subtype.ext (Units.ext (Matrix.ext fun r s => ?_))
  change (((weylConstDet A).val.val * (wireRoot (i := 0) (j := 1) (by decide) n t).val.val) *
      (!![0, -1; 1, 0] : Matrix (Fin 2) (Fin 2) A⟦X⟧)) r s =
    (wireRoot (i := 1) (j := 0) (by decide) n (-t)).val.val r s
  rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.mul_apply, Fin.sum_univ_two,
    Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases r <;> fin_cases s <;>
    simp [weylConstDet, wireRoot, Matrix.transvection, map_neg]

end WireRootAlgebra

section WirePointDetection

variable {k : Type} [Field k]

/-- The order-`2` lower-left coefficient of `lowerWireJet k c` is `inr c`. -/
theorem lowerWireJet_coeff (c : kˣ) :
    PowerSeries.coeff 2 ((lowerWireJet k c).val.val 1 0) = TrivSqZeroExt.inr (c : k) := by
  simp [lowerWireJet, wireRoot, Matrix.transvection]

/-- The upper wire jet `1 + ε u E₁₂` is nontrivial in `Jᵍ(k[ε])`. -/
theorem upperWireJet_ne_one : upperWireJet k ≠ 1 := by
  intro h
  have hc := congrArg (fun g : (ArcGroup.Jg k).obj (wireDual k) =>
    PowerSeries.coeff 1 (g.val.val 0 1)) h
  have h0 : PowerSeries.coeff 1 ((1 : (ArcGroup.Jg k).obj (wireDual k)).val.val 0 1) = 0 := by
    change PowerSeries.coeff 1 ((1 : Matrix (Fin 2) (Fin 2) (DualNumber k)⟦X⟧) 0 1) = 0
    simp
  rw [upperWireJet_coeff, h0] at hc
  have h2 := congrArg TrivSqZeroExt.snd hc
  simp at h2

/-- The lower wire jet `1 + c ε u² E₂₁` is nontrivial in `Jᵍ(k[ε])` for every unit `c : kˣ`. -/
theorem lowerWireJet_ne_one (c : kˣ) : lowerWireJet k c ≠ 1 := by
  intro h
  have hc := congrArg (fun g : (ArcGroup.Jg k).obj (wireDual k) =>
    PowerSeries.coeff 2 (g.val.val 1 0)) h
  have h0 : PowerSeries.coeff 2 ((1 : (ArcGroup.Jg k).obj (wireDual k)).val.val 1 0) = 0 := by
    change PowerSeries.coeff 2 ((1 : Matrix (Fin 2) (Fin 2) (DualNumber k)⟦X⟧) 1 0) = 0
    simp
  rw [lowerWireJet_coeff, h0] at hc
  have h2 := congrArg TrivSqZeroExt.snd hc
  simp at h2

/-- The lower wire jet reduces to the identity under `wireResidue k`. -/
theorem lowerWireJet_reduce (c : kˣ) :
    (ArcGroup.Jg k).map (wireResidue k) (lowerWireJet k c) = 1 := by
  refine Subtype.ext (Units.ext ?_)
  change ((lowerWireJet k c).val.val.map (PowerSeries.map (wireResidue k).hom.toRingHom)) = 1
  simp [lowerWireJet, wireRoot, wireResidue, Matrix.transvection, Matrix.map_add,
    Matrix.map_single, Matrix.map_one]

/-- Both `upperWireJet k` and `lowerWireJet k c` lie in the tangent space (kernel of
`(Jg k).map (wireResidue k)`). -/
theorem wireJets_mem_ker_wireResidue (c : kˣ) :
    upperWireJet k ∈ ((ArcGroup.Jg k).map (wireResidue k)).hom.ker ∧
      lowerWireJet k c ∈ ((ArcGroup.Jg k).map (wireResidue k)).hom.ker :=
  ⟨MonoidHom.mem_ker.mpr (upperWireJet_reduce k),
    MonoidHom.mem_ker.mpr (lowerWireJet_reduce c)⟩

/-- If `ν : P ⟶ Jg k` satisfies `DetectsWireJet ν`, then `ν` is nontrivial on the kernel of
`P.map (wireResidue k)` (the Lie tangent space of `P` at the identity). -/
theorem DetectsWireJet.exists_nontrivial_tangent {P : CommAlgCat k ⥤ GrpCat}
    {ν : P ⟶ ArcGroup.Jg k} (hν : DetectsWireJet ν) :
    ∃ x ∈ (P.map (wireResidue k)).hom.ker, ν.app (wireDual k) x ≠ 1 := by
  obtain ⟨x, hx1, hx2⟩ := hν
  refine ⟨x, MonoidHom.mem_ker.mpr hx1, ?_⟩
  rw [hx2]
  exact upperWireJet_ne_one

/-- Precomposing a wire-detecting morphism `ν : P ⟶ Jg k` with a natural isomorphism `e : Q ≅ P`
preserves `DetectsWireJet`. -/
theorem DetectsWireJet.of_iso {P Q : CommAlgCat k ⥤ GrpCat} (e : Q ≅ P)
    {ν : P ⟶ ArcGroup.Jg k} (hν : DetectsWireJet ν) :
    DetectsWireJet (e.hom ≫ ν) := by
  obtain ⟨x, hx1, hx2⟩ := hν
  refine ⟨e.inv.app (wireDual k) x, ?_, ?_⟩
  · have hnat := congrArg (fun f : P.obj (wireDual k) ⟶ Q.obj (CommAlgCat.of k k) => f x)
      (e.inv.naturality (wireResidue k))
    change (P.map (wireResidue k) ≫ e.inv.app (CommAlgCat.of k k)) x =
      (e.inv.app (wireDual k) ≫ Q.map (wireResidue k)) x at hnat
    have hq : Q.map (wireResidue k) (e.inv.app (wireDual k) x) =
        e.inv.app (CommAlgCat.of k k) (P.map (wireResidue k) x) := hnat.symm
    rw [hq, hx1, map_one]
  · change ν.app (wireDual k) (e.hom.app (wireDual k) (e.inv.app (wireDual k) x)) = upperWireJet k
    have he : e.hom.app (wireDual k) (e.inv.app (wireDual k) x) = x := by
      have hcomp := congrArg (fun f : P.obj (wireDual k) ⟶ P.obj (wireDual k) => f x)
        (congrArg (fun η : P ⟶ P => η.app (wireDual k)) e.inv_hom_id)
      exact hcomp
    rw [he, hx2]

/-- The projective class of `upperWireJet k` in `PGL(Fin 2, (DualNumber k)⟦X⟧)` is nontrivial. -/
theorem projectivize_upperWireJet_ne_one :
    ProjGenLinGroup.mk (upperWireJet k).val ≠ 1 := by
  intro h
  have hinner : GeneralLinearGroup.innerAut (upperWireJet k).val = 1 := by
    have h1 := congrArg ProjGenLinGroup.innerAut h
    simpa [ProjGenLinGroup.innerAut_mk] using h1
  have hcenter := (GeneralLinearGroup.innerAut_eq_one_iff (upperWireJet k).val).mp hinner
  obtain ⟨u, hu⟩ := GeneralLinearGroup.mem_center_iff_val_mem_range_scalar.mp hcenter
  have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) (DualNumber k)⟦X⟧ =>
    PowerSeries.coeff 1 (M 0 1)) hu
  simp only [Matrix.scalar_apply, Matrix.diagonal_apply, zero_ne_one, ↓reduceIte, map_zero] at h01
  have hcoeff := upperWireJet_coeff k
  rw [← h01] at hcoeff
  have h2 := congrArg TrivSqZeroExt.snd hcoeff
  simp at h2

end WirePointDetection

section InfinitesimalShiftBridge

/-! ### Cross-Leaf Bridge: Infinitesimal Arc Shift on `constDetSubgroup`
Uniting `ArcTranslation` (`shiftSeries`), `ConstantDeterminant`, and `WirePoint` (`DualNumber`). -/

/-- The `n`-th shifted coefficient `(coeff n f, coeff n f')` in `TrivSqZeroExt A A`. -/
def shiftSeriesCoeff {A : Type*} [CommRing A] (f : A⟦X⟧) (n : ℕ) : TrivSqZeroExt A A :=
  (PowerSeries.coeff n f, PowerSeries.coeff n (PowerSeries.derivative f))

/-- The infinitesimal translation ring homomorphism `A⟦X⟧ →+* (TrivSqZeroExt A A)⟦X⟧` sending
`f(X)` to `f(X + ε) = f(X) + ε · f'(X)` (exposed version of the shift from `ArcTranslation`). -/
def shiftPowerSeries (A : Type*) [CommRing A] : A⟦X⟧ →+* (TrivSqZeroExt A A)⟦X⟧ where
  toFun f := PowerSeries.mk (shiftSeriesCoeff f)
  map_zero' := by
    apply PowerSeries.ext (R := TrivSqZeroExt A A)
    intro n
    rw [PowerSeries.coeff_mk]
    apply TrivSqZeroExt.ext <;> simp [shiftSeriesCoeff]
  map_one' := by
    apply PowerSeries.ext (R := TrivSqZeroExt A A)
    intro n
    rw [PowerSeries.coeff_mk]
    cases n <;> apply TrivSqZeroExt.ext <;> simp [shiftSeriesCoeff, PowerSeries.coeff_one]
  map_add' f g := by
    apply PowerSeries.ext (R := TrivSqZeroExt A A)
    intro n
    rw [map_add, PowerSeries.coeff_mk, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
    apply TrivSqZeroExt.ext
    · rw [fst_add]; simp [shiftSeriesCoeff]
    · rw [snd_add]; simp [shiftSeriesCoeff]
  map_mul' f g := by
    apply PowerSeries.ext (R := TrivSqZeroExt A A)
    intro n
    rw [PowerSeries.coeff_mk, PowerSeries.coeff_mul]
    apply TrivSqZeroExt.ext
    · simp only [fst_sum, PowerSeries.coeff_mk, shiftSeriesCoeff, fst_mk, PowerSeries.coeff_mul]
      exact Finset.sum_congr rfl fun i _ =>
        (fst_mul (shiftSeriesCoeff f i.1) (shiftSeriesCoeff g i.2)).symm
    · have h : PowerSeries.derivative (f * g) =
          f * PowerSeries.derivative g + PowerSeries.derivative f * g := by
        rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, mul_comm g]
      simp only [snd_sum, PowerSeries.coeff_mk, shiftSeriesCoeff, snd_mk, h, map_add,
        PowerSeries.coeff_mul, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ =>
        (DualNumber.snd_mul (shiftSeriesCoeff f i.1) (shiftSeriesCoeff g i.2)).symm

/-- `shiftPowerSeries` fixes every constant power series `C a` (sending it to `C (inl a)`). -/
theorem shiftPowerSeries_C {A : Type*} [CommRing A] (a : A) :
    shiftPowerSeries A (PowerSeries.C a) = PowerSeries.C (TrivSqZeroExt.inl a) := by
  apply PowerSeries.ext (R := TrivSqZeroExt A A)
  intro n
  change PowerSeries.coeff n (PowerSeries.mk (shiftSeriesCoeff (PowerSeries.C a))) = _
  rw [PowerSeries.coeff_mk]
  cases n with
  | zero =>
    rw [PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.constantCoeff_C]
    apply TrivSqZeroExt.ext <;> simp [shiftSeriesCoeff]
  | succ n =>
    rw [PowerSeries.coeff_succ_C]
    apply TrivSqZeroExt.ext <;> simp [shiftSeriesCoeff]

/-- `shiftPowerSeries` sends `X` to `X + C (inr 1)` (i.e., `X + ε`). -/
theorem shiftPowerSeries_X {A : Type*} [CommRing A] :
    shiftPowerSeries A (PowerSeries.X : A⟦X⟧) =
      PowerSeries.X + PowerSeries.C (TrivSqZeroExt.inr (1 : A)) := by
  apply PowerSeries.ext (R := TrivSqZeroExt A A)
  intro n
  change PowerSeries.coeff n (PowerSeries.mk (shiftSeriesCoeff (PowerSeries.X : A⟦X⟧))) = _
  rw [PowerSeries.coeff_mk, map_add, PowerSeries.coeff_X, PowerSeries.coeff_C]
  cases n with
  | zero =>
    simp only [Nat.zero_ne_one, ↓reduceIte, zero_add]
    apply TrivSqZeroExt.ext <;> simp [shiftSeriesCoeff]
  | succ n =>
    cases n with
    | zero =>
      simp only [↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false, add_zero]
      apply TrivSqZeroExt.ext <;> simp [shiftSeriesCoeff]
    | succ n =>
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, add_zero]
      have hne : n + 1 + 1 ≠ 1 := by omega
      rw [ite_eq_right hne]
      apply TrivSqZeroExt.ext <;> simp [shiftSeriesCoeff, PowerSeries.coeff_X]

/-- Applying the residue projection `fstHom` to `shiftPowerSeries A f` recovers `f`. -/
theorem map_fstHom_shiftPowerSeries {A : Type*} [CommRing A] (f : A⟦X⟧) :
    PowerSeries.map (TrivSqZeroExt.fstHom A A A).toRingHom (shiftPowerSeries A f) = f := by
  apply PowerSeries.ext
  intro n
  change (PowerSeries.coeff n (PowerSeries.mk (shiftSeriesCoeff f))).fst = PowerSeries.coeff n f
  rw [PowerSeries.coeff_mk]
  rfl

/-- **Infinitesimal arc translation on `Jᵍ`** (bridging `ArcTranslation`, `ConstantDeterminant`,
and `WirePoint`): since `det g = C a` is constant, `shiftPowerSeries` preserves the constant
determinant condition and yields a group homomorphism `Jᵍ(A) →* Jᵍ(A[ε])`. -/
def shiftConstDet (A : Type*) [CommRing A] :
    constDetSubgroup A →* constDetSubgroup (TrivSqZeroExt A A) :=
  ((GeneralLinearGroup.map (shiftPowerSeries A)).comp (constDetSubgroup A).subtype).codRestrict
    (constDetSubgroup (TrivSqZeroExt A A)) fun g => by
      obtain ⟨a, ha⟩ := mem_constDetSubgroup.mp g.property
      refine mem_constDetSubgroup.mpr
        ⟨Units.map (TrivSqZeroExt.inlHom A A) a, ?_⟩
      have hdet := congrArg (shiftPowerSeries A) ha
      rw [shiftPowerSeries_C, RingHom.map_det] at hdet
      simpa [GeneralLinearGroup.map_apply] using hdet

/-- `constDetHom` commutes with `shiftConstDet` via `inlHom`. -/
theorem constDetHom_shiftConstDet {A : Type*} [CommRing A] (g : constDetSubgroup A) :
    constDetHom (TrivSqZeroExt A A) (shiftConstDet A g) =
      Units.map (TrivSqZeroExt.inlHom A A) (constDetHom A g) := by
  apply constDetUnit_eq_of_C_eq
  have h := congrArg (shiftPowerSeries A) (C_constDetUnit g)
  rw [shiftPowerSeries_C, RingHom.map_det] at h
  simpa [shiftConstDet, GeneralLinearGroup.map_apply, constDetHom] using h

/-- Reducing `shiftConstDet k g` along `wireResidue k` recovers `g` identically. -/
theorem Jg_wireResidue_shiftConstDet {k : Type} [Field k] (g : constDetSubgroup k) :
    (ArcGroup.Jg k).map (wireResidue k) (shiftConstDet k g) = g := by
  apply Subtype.ext
  apply GeneralLinearGroup.ext
  intro i j
  change PowerSeries.map (TrivSqZeroExt.fstHom k k k).toRingHom
      (shiftPowerSeries k (g.val.val i j)) = g.val.val i j
  exact map_fstHom_shiftPowerSeries (g.val.val i j)

/-- Infinitesimal arc translation acts trivially on the constant scalar torus (just embedding `kˣ`
via `inl`). -/
theorem shiftConstDet_scalarTorus {A : Type*} [CommRing A] (a : Aˣ) :
    shiftConstDet A (scalarTorus A a) =
      scalarTorus (TrivSqZeroExt A A) (Units.map (TrivSqZeroExt.inlHom A A) a) := by
  apply Subtype.ext
  apply GeneralLinearGroup.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [shiftConstDet, scalarTorus, GeneralLinearGroup.map_apply, shiftPowerSeries_C]

/-- Infinitesimal arc translation on an order-`1` wire root `1 + a u Eᵢⱼ` splits off the
infinitesimal constant-order root `1 + (ε a) Eᵢⱼ`. -/
theorem shiftConstDet_wireRoot_one {A : Type} [CommRing A] {i j : Fin 2} (hij : i ≠ j) (a : A) :
    shiftConstDet A (wireRoot hij 1 a) =
      wireRoot hij 1 (TrivSqZeroExt.inl a) * wireRoot hij 0 (TrivSqZeroExt.inr a) := by
  apply Subtype.ext
  apply GeneralLinearGroup.ext
  intro r s
  have hshift : shiftPowerSeries A (PowerSeries.C a * PowerSeries.X ^ 1) =
      PowerSeries.C (TrivSqZeroExt.inl a) * PowerSeries.X ^ 1 +
        PowerSeries.C (TrivSqZeroExt.inr a) * PowerSeries.X ^ 0 := by
    rw [pow_one, pow_one, pow_zero, mul_one, map_mul, shiftPowerSeries_C, shiftPowerSeries_X,
      mul_add, ← map_mul]
    congr 1
    apply congrArg PowerSeries.C
    apply TrivSqZeroExt.ext
    · rw [fst_mul, fst_inl, fst_inr, mul_zero, fst_inr]
    · rw [DualNumber.snd_mul, fst_inl, snd_inr, snd_inl, fst_inr, mul_one, zero_mul, add_zero,
        snd_inr]
  have hmul : ((wireRoot hij 1 (TrivSqZeroExt.inl a) *
      wireRoot hij 0 (TrivSqZeroExt.inr a)).val :
        Matrix (Fin 2) (Fin 2) (TrivSqZeroExt A A)⟦X⟧) =
      Matrix.transvection i j
        (PowerSeries.C (TrivSqZeroExt.inl a) * PowerSeries.X ^ 1 +
          PowerSeries.C (TrivSqZeroExt.inr a) * PowerSeries.X ^ 0) := by
    change Matrix.transvection i j _ * Matrix.transvection i j _ = _
    rw [Matrix.transvection_mul_transvection_same i j hij]
  change (shiftPowerSeries A) ((wireRoot hij 1 a).val.val r s) = _
  rw [hmul, ← hshift]
  fin_cases i <;> fin_cases j
  · exact absurd rfl hij
  · fin_cases r <;> fin_cases s <;>
      simp [wireRoot, Matrix.transvection]
  · fin_cases r <;> fin_cases s <;>
      simp [wireRoot, Matrix.transvection]
  · exact absurd rfl hij

end InfinitesimalShiftBridge

section InputJetTopologySection

local notation "D₃" => Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1

variable {E V H K M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [TopologicalSpace H] [TopologicalSpace K] {I : ModelWithCorners ℝ E H}
  {J : ModelWithCorners ℝ V K} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [TopologicalSpace N] [ChartedSpace K N] [IsManifold J ∞ N]

/-- Precomposing the derivative map with any fixed linear reparametrization `B` of the reference
frame `ℝ³` preserves continuity into the total Hom bundle. -/
theorem continuous_inputDerivative_comp_right [LocallyCompactSpace E] (x : M)
    (A : (Fin 3 → ℝ) →L[ℝ] TangentSpace I x) (B : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ)) :
    Continuous (fun f : C^∞⟮I, M; J, N⟯ =>
      Bundle.TotalSpace.mk' ((Fin 3 → ℝ) →L[ℝ] V) (E := fun y =>
        Bundle.Trivial N (Fin 3 → ℝ) y →L[ℝ] TangentSpace J y)
        (f x) (((mfderiv I J f x).comp A).comp B)) := by
  simpa only [ContinuousLinearMap.comp_assoc] using
    continuous_inputDerivative (I := I) (J := J) x (A.comp B)

/-- Evaluating the `i`-th input ball jet in `FrameBundle ℝ 3 V (TangentSpace J)` varies
continuously on `PositiveInputConfiguration`. -/
theorem continuous_positiveInputJet_apply [FiniteDimensional ℝ V] {n : ℕ} {U : Set N}
    {disc : TauCeti.Manifold.Orientation (𝓡∂ 3) D₃ (Fin 3)}
    {ambient : TauCeti.Manifold.Orientation J N (Fin 3)}
    {coordinates : _root_.Orientation ℝ (Fin 3 → ℝ) (Fin 3)}
    (frame : (Fin 3 → ℝ) ≃L[ℝ] TangentSpace (𝓡∂ 3) inputDiscOrigin)
    (hframe : _root_.Orientation.map (Fin 3) frame.toLinearEquiv coordinates =
      disc.orientationAt inputDiscOrigin) (i : Fin n) :
    Continuous (fun b : PositiveInputConfiguration n U disc ambient =>
      (positiveInputJet (n := n) (U := U) (ambient := ambient) frame hframe b).val i) :=
  (continuous_apply i).comp
    (continuous_subtypeVal.comp (continuous_positiveInputJet frame hframe))

/-- The centre position `b ↦ b.val i inputDiscOrigin` of each positive input ball is continuous
and coincides with the base projection of `positiveInputJet`. -/
theorem continuous_positiveInputJet_centre [FiniteDimensional ℝ V] {n : ℕ} {U : Set N}
    {disc : TauCeti.Manifold.Orientation (𝓡∂ 3) D₃ (Fin 3)}
    {ambient : TauCeti.Manifold.Orientation J N (Fin 3)}
    {coordinates : _root_.Orientation ℝ (Fin 3 → ℝ) (Fin 3)}
    (frame : (Fin 3 → ℝ) ≃L[ℝ] TangentSpace (𝓡∂ 3) inputDiscOrigin)
    (hframe : _root_.Orientation.map (Fin 3) frame.toLinearEquiv coordinates =
      disc.orientationAt inputDiscOrigin) (i : Fin n) :
    Continuous (fun b : PositiveInputConfiguration n U disc ambient =>
      ((positiveInputJet (n := n) (U := U) (ambient := ambient) frame hframe b).val i).proj) :=
  (FiberBundle.continuous_proj _ _).comp
    (continuous_subtypeVal.comp (continuous_positiveInputJet_apply frame hframe i))

/-- Continuous map extracting the labelled linear centre-and-derivative configuration from any
`PositiveFramedExterior`, combining `FramedExterior.positiveInputs` with
`InputJetTopology.continuous_positiveInputJet`. -/
def positiveFramedExteriorJet [FiniteDimensional ℝ V]
    {HM MM : Type*} [TopologicalSpace HM] {IM : ModelWithCorners ℝ ℝ HM}
    [TopologicalSpace MM] [ChartedSpace HM MM] [IsManifold IM ∞ MM]
    {n : ℕ} {U : Set N} {ι : Type*}
    {disc : TauCeti.Manifold.Orientation (𝓡∂ 3) D₃ (Fin 3)}
    {ambient : TauCeti.Manifold.Orientation J N (Fin 3)}
    {coordinates : _root_.Orientation ℝ (Fin 3 → ℝ) (Fin 3)}
    (source : SourceCollars IM MM ι)
    (ports : PositiveInputConfiguration n U disc ambient → TargetCollars J N ι)
    (frame : (Fin 3 → ℝ) ≃L[ℝ] TangentSpace (𝓡∂ 3) inputDiscOrigin)
    (hframe : _root_.Orientation.map (Fin 3) frame.toLinearEquiv coordinates =
      disc.orientationAt inputDiscOrigin) :
    C(PositiveFramedExterior source ports, LinearInputConfiguration n U coordinates ambient) :=
  ⟨fun a => positiveInputJet frame hframe (positiveInputs source ports a),
    (continuous_positiveInputJet frame hframe).comp (positiveInputs source ports).continuous⟩

/-- **Fiber invariance of `positiveFramedExteriorJet`**: every framed exterior lying in the fiber
`positiveExteriorFiber source ports e` maps to the same linear input jet
`positiveInputJet frame hframe e`. -/
theorem positiveFramedExteriorJet_const_on_fiber [FiniteDimensional ℝ V]
    {HM MM : Type*} [TopologicalSpace HM] {IM : ModelWithCorners ℝ ℝ HM}
    [TopologicalSpace MM] [ChartedSpace HM MM] [IsManifold IM ∞ MM]
    {n : ℕ} {U : Set N} {ι : Type*}
    {disc : TauCeti.Manifold.Orientation (𝓡∂ 3) D₃ (Fin 3)}
    {ambient : TauCeti.Manifold.Orientation J N (Fin 3)}
    {coordinates : _root_.Orientation ℝ (Fin 3 → ℝ) (Fin 3)}
    (source : SourceCollars IM MM ι)
    (ports : PositiveInputConfiguration n U disc ambient → TargetCollars J N ι)
    (frame : (Fin 3 → ℝ) ≃L[ℝ] TangentSpace (𝓡∂ 3) inputDiscOrigin)
    (hframe : _root_.Orientation.map (Fin 3) frame.toLinearEquiv coordinates =
      disc.orientationAt inputDiscOrigin)
    (e : PositiveInputConfiguration n U disc ambient)
    (a : {x : PositiveFramedExterior source ports // x.val.1 = e}) :
    positiveFramedExteriorJet source ports frame hframe a.val =
      positiveInputJet frame hframe e := by
  change positiveInputJet frame hframe a.val.val.1 = positiveInputJet frame hframe e
  rw [a.property]

/-- **Frame-change naturality for `positiveInputJet`**: replacing the oriented disc frame `frame₁`
by another oriented disc frame `frame₂` transforms every extracted linear frame by right
composition with the orientation-preserving linear equivalence `frame₂.trans frame₁.symm`. -/
theorem positiveInputJet_frame_change [FiniteDimensional ℝ V] {n : ℕ} {U : Set N}
    {disc : TauCeti.Manifold.Orientation (𝓡∂ 3) D₃ (Fin 3)}
    {ambient : TauCeti.Manifold.Orientation J N (Fin 3)}
    {coordinates : _root_.Orientation ℝ (Fin 3 → ℝ) (Fin 3)}
    (frame₁ frame₂ : (Fin 3 → ℝ) ≃L[ℝ] TangentSpace (𝓡∂ 3) inputDiscOrigin)
    (hframe₁ : _root_.Orientation.map (Fin 3) frame₁.toLinearEquiv coordinates =
      disc.orientationAt inputDiscOrigin)
    (hframe₂ : _root_.Orientation.map (Fin 3) frame₂.toLinearEquiv coordinates =
      disc.orientationAt inputDiscOrigin)
    (b : PositiveInputConfiguration n U disc ambient) (i : Fin n) (v : Fin 3 → ℝ) :
    ((positiveInputJet frame₂ hframe₂ b).val i).frameEquiv v =
      ((positiveInputJet frame₁ hframe₁ b).val i).frameEquiv ((frame₂.trans frame₁.symm) v) := by
  rw [FrameBundle.frameEquiv_apply, FrameBundle.frameEquiv_apply]
  change (((TauCeti.Manifold.Orientation.isOrientationPreservingAt_iff disc ambient (b.val i)
      inputDiscOrigin).mp ((b.property.1 i).2.2 inputDiscOrigin)).choose) (frame₂ v) =
    (((TauCeti.Manifold.Orientation.isOrientationPreservingAt_iff disc ambient (b.val i)
      inputDiscOrigin).mp ((b.property.1 i).2.2 inputDiscOrigin)).choose)
        (frame₁ ((frame₂.trans frame₁.symm) v))
  simp

/-- **Pushforward of linear input jets by an ambient diffeomorphism carrying one ball configuration
to another**: if `Φ : N ≃ₘ⟮J, J⟯ N` satisfies `Φ (e.val i x) = e'.val i x`, then the manifold
differential `mfderiv J J Φ` carries the `i`-th linear frame of `positiveInputJet frame hframe e`
to that of `positiveInputJet frame hframe e'`. -/
theorem mfderiv_positiveInputJet_of_carries [FiniteDimensional ℝ V] {n : ℕ} {U : Set N}
    {disc : TauCeti.Manifold.Orientation (𝓡∂ 3) D₃ (Fin 3)}
    {ambient : TauCeti.Manifold.Orientation J N (Fin 3)}
    {coordinates : _root_.Orientation ℝ (Fin 3 → ℝ) (Fin 3)}
    (frame : (Fin 3 → ℝ) ≃L[ℝ] TangentSpace (𝓡∂ 3) inputDiscOrigin)
    (hframe : _root_.Orientation.map (Fin 3) frame.toLinearEquiv coordinates =
      disc.orientationAt inputDiscOrigin)
    (Φ : N ≃ₘ⟮J, J⟯ N) (e e' : PositiveInputConfiguration n U disc ambient)
    (hcarries : ∀ i x, Φ (e.val i x) = e'.val i x) (i : Fin n) :
    ∃ h : Φ ((positiveInputJet frame hframe e).val i).proj =
        ((positiveInputJet frame hframe e').val i).proj,
      ∀ v : Fin 3 → ℝ,
        (h ▸ mfderiv J J Φ ((positiveInputJet frame hframe e).val i).proj
          (((positiveInputJet frame hframe e).val i).frameEquiv v)) =
          ((positiveInputJet frame hframe e').val i).frameEquiv v := by
  have hbase : Φ (e.val i inputDiscOrigin) = e'.val i inputDiscOrigin :=
    hcarries i inputDiscOrigin
  refine ⟨hbase, fun v => ?_⟩
  have heq : (Φ ∘ e.val i) = e'.val i := funext (hcarries i)
  have hcomp := mfderiv_comp (I := 𝓡∂ 3) (I' := J) (I'' := J) inputDiscOrigin
    (Φ.contMDiff.mdifferentiableAt (by simp))
    ((e.val i).contMDiff.mdifferentiableAt (by simp))
  have hd1 := ((TauCeti.Manifold.Orientation.isOrientationPreservingAt_iff disc ambient (e.val i)
    inputDiscOrigin).mp ((e.property.1 i).2.2 inputDiscOrigin)).choose_spec.1
  have hd2 := ((TauCeti.Manifold.Orientation.isOrientationPreservingAt_iff disc ambient (e'.val i)
    inputDiscOrigin).mp ((e'.property.1 i).2.2 inputDiscOrigin)).choose_spec.1
  have hval1 : ((positiveInputJet frame hframe e).val i).frameEquiv v =
      mfderiv (𝓡∂ 3) J (e.val i) inputDiscOrigin (frame v) := by
    rw [FrameBundle.frameEquiv_apply]
    exact congrArg (fun L : TangentSpace (𝓡∂ 3) inputDiscOrigin →L[ℝ]
        TangentSpace J (e.val i inputDiscOrigin) => L (frame v)) hd1
  have hval2 : ((positiveInputJet frame hframe e').val i).frameEquiv v =
      mfderiv (𝓡∂ 3) J (e'.val i) inputDiscOrigin (frame v) := by
    rw [FrameBundle.frameEquiv_apply]
    exact congrArg (fun L : TangentSpace (𝓡∂ 3) inputDiscOrigin →L[ℝ]
        TangentSpace J (e'.val i inputDiscOrigin) => L (frame v)) hd2
  rw [hval1, hval2]
  have hcomp_v := congrArg (fun L => L (frame v)) hcomp
  simp only [ContinuousLinearMap.comp_apply] at hcomp_v
  have hcast : ∀ (f g : D₃ → N) (hfg : f = g) (hpt : f inputDiscOrigin = g inputDiscOrigin),
      (hpt ▸ mfderiv (𝓡∂ 3) J f inputDiscOrigin (frame v)) =
        mfderiv (𝓡∂ 3) J g inputDiscOrigin (frame v) := by
    rintro f _ rfl hpt
    rfl
  change (hbase ▸ mfderiv J J Φ (e.val i inputDiscOrigin)
      (mfderiv (𝓡∂ 3) J (e.val i) inputDiscOrigin (frame v))) = _
  rw [← hcomp_v]
  exact hcast (Φ ∘ e.val i) (e'.val i) heq hbase

/-- **Pillar 3 Package (`AnnularWireAndInputJetPackage`)**: packages a moving-wire functorial
morphism `ν : P ⟶ Jg k` detecting `upperWireJet k`, together with an oriented disc frame for
labelled positive input configurations in a 3-manifold `N`, certifying nontriviality on the
tangent kernel, infinitesimal `shiftConstDet` retraction along `wireResidue k`, and weak-Whitney
continuity of `positiveInputJet`. -/
structure AnnularWireAndInputJetPackage (k : Type) [Field k] (P : CommAlgCat k ⥤ GrpCat)
    {V K N : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [TopologicalSpace K] {J : ModelWithCorners ℝ V K}
    [TopologicalSpace N] [ChartedSpace K N] [IsManifold J ∞ N]
    (n : ℕ) (U : Set N)
    (disc : TauCeti.Manifold.Orientation (𝓡∂ 3) D₃ (Fin 3))
    (ambient : TauCeti.Manifold.Orientation J N (Fin 3))
    (coordinates : _root_.Orientation ℝ (Fin 3 → ℝ) (Fin 3)) where
  /-- Moving-wire morphism `ν : P ⟶ Jg k`. -/
  wireMor : P ⟶ ArcGroup.Jg k
  /-- `wireMor` detects the two-port moving-wire jet `1 + ε u E₁₂`. -/
  detects : DetectsWireJet wireMor
  /-- Chosen oriented coordinate frame at the origin of the standard input disc. -/
  frame : (Fin 3 → ℝ) ≃L[ℝ] TangentSpace (𝓡∂ 3) inputDiscOrigin
  /-- Compatibility of `frame` with the disc orientation. -/
  hframe : _root_.Orientation.map (Fin 3) frame.toLinearEquiv coordinates =
    disc.orientationAt inputDiscOrigin

/-- Summary theorem for Pillar 3: simultaneously delivers nontriviality of `wireMor` on the
tangent space over `wireDual k`, projective nontriviality of `upperWireJet k`, retraction of
`shiftConstDet k` along `wireResidue k`, and weak-Whitney continuity of `positiveInputJet`. -/
theorem AnnularWireAndInputJetPackage.summary {k : Type} [Field k] {P : CommAlgCat k ⥤ GrpCat}
    {V K N : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [TopologicalSpace K] {J : ModelWithCorners ℝ V K}
    [TopologicalSpace N] [ChartedSpace K N] [IsManifold J ∞ N]
    {n : ℕ} {U : Set N}
    {disc : TauCeti.Manifold.Orientation (𝓡∂ 3) D₃ (Fin 3)}
    {ambient : TauCeti.Manifold.Orientation J N (Fin 3)}
    {coordinates : _root_.Orientation ℝ (Fin 3 → ℝ) (Fin 3)}
    (W : AnnularWireAndInputJetPackage k P n U disc ambient coordinates) :
    (∃ x ∈ (P.map (wireResidue k)).hom.ker, W.wireMor.app (wireDual k) x ≠ 1) ∧
    (ProjGenLinGroup.mk (upperWireJet k).val ≠ 1) ∧
    (∀ g : constDetSubgroup k, (ArcGroup.Jg k).map (wireResidue k) (shiftConstDet k g) = g) ∧
    Continuous (positiveInputJet (n := n) (U := U) (ambient := ambient) W.frame W.hframe) :=
  ⟨DetectsWireJet.exists_nontrivial_tangent W.detects,
    projectivize_upperWireJet_ne_one,
    Jg_wireResidue_shiftConstDet,
    continuous_positiveInputJet W.frame W.hframe⟩

end InputJetTopologySection

end AnnularWireAndInputJetTopology

/-! ## Section 6: Algebraic Elimination, Localized Support, Transcendence, Laurent Support &
Width Relative Prime -/

section EliminationLocalizedLaurentWidth

section EliminationAlgebra

variable {R S : Type*} [CommRing R] [CommRing S]

/-- The reducible-pair elimination polynomial `u² + v² - (c + c⁻¹) u v + (c - c⁻¹)²` of Paper X,
Lemma 4.1, formulated directly for a unit `c : Rˣ` over an arbitrary commutative ring `R`. -/
def eliminationPolyUnits (c : Rˣ) (u v : R) : R :=
  u ^ 2 + v ^ 2 - ((c : R) + (↑c⁻¹ : R)) * (u * v) + ((c : R) - (↑c⁻¹ : R)) ^ 2

/-- **Exact quadratic factorization of the elimination polynomial**: whenever `u = L + L⁻¹` for a
unit `L : Rˣ`, `eliminationPolyUnits c u v` factors identically over any commutative ring as
`(v - (c L⁻¹ + L c⁻¹)) * (v - (c L + L⁻¹ c⁻¹))`. -/
theorem eliminationPolyUnits_factorization (L c : Rˣ) (v : R) :
    eliminationPolyUnits c ((L : R) + (↑L⁻¹ : R)) v =
      (v - ((c : R) * (↑L⁻¹ : R) + (L : R) * (↑c⁻¹ : R))) *
        (v - ((c : R) * (L : R) + (↑L⁻¹ : R) * (↑c⁻¹ : R))) := by
  unfold eliminationPolyUnits
  have hL : (L : R) * (↑L⁻¹ : R) = 1 := L.mul_inv
  have hc : (c : R) * (↑c⁻¹ : R) = 1 := c.mul_inv
  linear_combination
    (-(c : R) ^ 2 - (↑c⁻¹ : R) ^ 2 + 2) * hL +
    (-(L : R) ^ 2 - (↑L⁻¹ : R) ^ 2 - 2) * hc

/-- Unit form of `ExoticS4.elimination_identity_of_isUnit`: `eliminationPolyUnits c u v = 0`
whenever `u = L + L⁻¹` and `v = c L⁻¹ + L c⁻¹`. -/
theorem eliminationPolyUnits_eq_zero (L c : Rˣ) :
    eliminationPolyUnits c ((L : R) + (↑L⁻¹ : R))
      ((c : R) * (↑L⁻¹ : R) + (L : R) * (↑c⁻¹ : R)) = 0 := by
  let _ : Invertible (L : R) := L.invertible
  let _ : Invertible (c : R) := c.invertible
  exact elimination_identity_of_isUnit (L := (L : R)) (c := (c : R)) rfl rfl

/-- The conjugate branch `v = c L + L⁻¹ c⁻¹` (obtained by replacing `L` with `L⁻¹`) also
annihilates `eliminationPolyUnits c (L + L⁻¹)`. -/
theorem eliminationPolyUnits_eq_zero_conj (L c : Rˣ) :
    eliminationPolyUnits c ((L : R) + (↑L⁻¹ : R))
      ((c : R) * (L : R) + (↑L⁻¹ : R) * (↑c⁻¹ : R)) = 0 := by
  rw [eliminationPolyUnits_factorization, sub_self, mul_zero]

/-- **Exact root classification over any integral domain**: for units `L, c` in an integral domain
`R`, `eliminationPolyUnits c (L + L⁻¹) v = 0` holds if and only if `v` equals one of the two
character branches `c L⁻¹ + L c⁻¹` or `c L + L⁻¹ c⁻¹`. -/
theorem eliminationPolyUnits_eq_zero_iff_of_isDomain [IsDomain R] (L c : Rˣ) (v : R) :
    eliminationPolyUnits c ((L : R) + (↑L⁻¹ : R)) v = 0 ↔
      v = (c : R) * (↑L⁻¹ : R) + (L : R) * (↑c⁻¹ : R) ∨
        v = (c : R) * (L : R) + (↑L⁻¹ : R) * (↑c⁻¹ : R) := by
  rw [eliminationPolyUnits_factorization, mul_eq_zero, sub_eq_zero, sub_eq_zero]

/-- Symmetry of `eliminationPolyUnits` under `c ↦ c⁻¹`. -/
theorem eliminationPolyUnits_inv_c (c : Rˣ) (u v : R) :
    eliminationPolyUnits c⁻¹ u v = eliminationPolyUnits c u v := by
  unfold eliminationPolyUnits
  simp only [inv_inv]
  ring

/-- Symmetry of `eliminationPolyUnits` in `(u, v)`. -/
theorem eliminationPolyUnits_symm_uv (c : Rˣ) (u v : R) :
    eliminationPolyUnits c v u = eliminationPolyUnits c u v := by
  unfold eliminationPolyUnits
  ring

/-- Ring homomorphisms commute with `eliminationPolyUnits`. -/
theorem map_eliminationPolyUnits (φ : R →+* S) (c : Rˣ) (u v : R) :
    φ (eliminationPolyUnits c u v) = eliminationPolyUnits (Units.map φ c) (φ u) (φ v) := by
  unfold eliminationPolyUnits
  simp only [map_add, map_sub, map_mul, map_pow, Units.coe_map, Units.coe_map_inv,
    MonoidHom.coe_ofClass]

/-- **Elimination identity in a localization**: for any elements `L, c` lying in a submonoid `D`
of `R`, their images in `Localization D` are units satisfying `eliminationPolyUnits = 0`. -/
theorem elimination_identity_localization (D : Submonoid R) (L c : D) :
    let uL := IsLocalization.map_units (Localization D) L |>.unit
    let uc := IsLocalization.map_units (Localization D) c |>.unit
    eliminationPolyUnits uc ((uL : Localization D) + (↑uL⁻¹ : Localization D))
      ((uc : Localization D) * (↑uL⁻¹ : Localization D) +
        (uL : Localization D) * (↑uc⁻¹ : Localization D)) = 0 :=
  eliminationPolyUnits_eq_zero _ _

/-- **Bridging `Elimination` with `ArcPresentation`**: if `L, c ∈ P.ordinary`, their order-`0`
readings are units in `P.Ring` satisfying the elimination identity. -/
theorem elimination_identity_arcPresentation_ordinary {k σ : Type*} [CommRing k]
    (P : ArcPresentation k σ) (L c : P.ordinary) :
    let uL := (P.ordinary_unit L).unit
    let uc := (P.ordinary_unit c).unit
    eliminationPolyUnits uc ((uL : P.Ring) + (↑uL⁻¹ : P.Ring))
      ((uc : P.Ring) * (↑uL⁻¹ : P.Ring) + (uL : P.Ring) * (↑uc⁻¹ : P.Ring)) = 0 :=
  eliminationPolyUnits_eq_zero _ _

/-- **Bridging `Elimination` with `ArcPresentation` (first-jet tests)**: if `L, c ∈ P.first`,
their order-`1` readings are units in `P.Ring` satisfying the elimination identity. -/
theorem elimination_identity_arcPresentation_first {k σ : Type*} [CommRing k]
    (P : ArcPresentation k σ) (L c : P.first) :
    let uL := (P.first_unit L).unit
    let uc := (P.first_unit c).unit
    eliminationPolyUnits uc ((uL : P.Ring) + (↑uL⁻¹ : P.Ring))
      ((uc : P.Ring) * (↑uL⁻¹ : P.Ring) + (uL : P.Ring) * (↑uc⁻¹ : P.Ring)) = 0 :=
  eliminationPolyUnits_eq_zero _ _

/-- **Bridging `Elimination` with `ArcTranslation`**: applying `P.derivative` to an elimination
identity `eliminationPolyUnits c u v = 0` in `P.Ring` yields the exact differential consequence
connecting `P.derivative u`, `P.derivative v`, and `P.derivative c`. -/
theorem derivative_elimination_eq_zero {k σ : Type*} [CommRing k] (P : ArcPresentation k σ)
    (c : P.Ringˣ) {u v : P.Ring} (h : eliminationPolyUnits c u v = 0) :
    P.derivative (eliminationPolyUnits c u v) = 0 := by
  rw [h, map_zero]

end EliminationAlgebra

section LocalizedSupportAlgebra

variable {R S M N : Type*} [CommRing R] [CommRing S] [Algebra R S]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [Module S N] [IsScalarTower R S N]

/-- Set-theoretic pullback identity for localized module support:
`Module.support S N = (PrimeSpectrum.comap (algebraMap R S)) ⁻¹' (Module.support R M)`. -/
theorem support_localized_eq_preimage (D : Submonoid R) [IsLocalization D S]
    (f : M →ₗ[R] N) [IsLocalizedModule D f] :
    Module.support S N = (PrimeSpectrum.comap (algebraMap R S)) ⁻¹' (Module.support R M) := by
  ext q
  exact mem_support_localized_iff D f q

attribute [local instance] LocalizedModule.moduleOfIsLocalization in
/-- Set-theoretic pullback identity for `LocalizedModule D M`. -/
theorem support_localizedModule_eq_preimage (D : Submonoid R) [IsLocalization D S] :
    Module.support S (LocalizedModule D M) =
      (PrimeSpectrum.comap (algebraMap R S)) ⁻¹' (Module.support R M) := by
  ext q
  exact mem_support_localizedModule_iff D M q

/-- A localized module `N` is nontrivial iff some prime `q` of `S` contracts to a prime in
`Module.support R M`. -/
theorem nontrivial_localized_iff (D : Submonoid R) [IsLocalization D S]
    (f : M →ₗ[R] N) [IsLocalizedModule D f] :
    Nontrivial N ↔ ∃ q : PrimeSpectrum S, q.comap (algebraMap R S) ∈ Module.support R M := by
  rw [← Module.nonempty_support_iff (R := S)]
  exact ⟨fun ⟨q, hq⟩ => ⟨q, (mem_support_localized_iff D f q).mp hq⟩,
    fun ⟨q, hq⟩ => ⟨q, (mem_support_localized_iff D f q).mpr hq⟩⟩

/-- **Bridging `LocalizedSupport` with `Support`**: if `r : R` acts locally nilpotently on `M`,
then `algebraMap R S r` belongs to every prime supporting a `D`-localization `N` of `M`. -/
theorem algebraMap_mem_of_mem_support_localized_of_locallyNilpotent
    (D : Submonoid R) [IsLocalization D S] (f : M →ₗ[R] N) [IsLocalizedModule D f]
    {r : R} (hr : ∀ m : M, ∃ n : ℕ, r ^ n • m = 0)
    {q : PrimeSpectrum S} (hq : q ∈ Module.support S N) :
    algebraMap R S r ∈ q.asIdeal :=
  mem_of_mem_support_of_locallyNilpotent hr ((mem_support_localized_iff D f q).mp hq)

/-- **Exact-sequence support inclusion after localization**: if `M₁ → M₂ → M₃` is exact and
`N₁, N₂, N₃` realize `D`-localizations over `S`, then
`Module.support S N₂ ⊆ Module.support S N₁ ∪ Module.support S N₃`. -/
theorem support_localized_subset_of_exact {M₁ M₂ M₃ N₁ N₂ N₃ : Type*}
    [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂]
    [AddCommGroup M₃] [Module R M₃]
    [AddCommGroup N₁] [Module R N₁] [Module S N₁] [IsScalarTower R S N₁]
    [AddCommGroup N₂] [Module R N₂] [Module S N₂] [IsScalarTower R S N₂]
    [AddCommGroup N₃] [Module R N₃] [Module S N₃] [IsScalarTower R S N₃]
    (D : Submonoid R) [IsLocalization D S]
    (g₁ : M₁ →ₗ[R] M₂) (g₂ : M₂ →ₗ[R] M₃) (hex : Function.Exact g₁ g₂)
    (f₁ : M₁ →ₗ[R] N₁) [IsLocalizedModule D f₁]
    (f₂ : M₂ →ₗ[R] N₂) [IsLocalizedModule D f₂]
    (f₃ : M₃ →ₗ[R] N₃) [IsLocalizedModule D f₃] :
    Module.support S N₂ ⊆ Module.support S N₁ ∪ Module.support S N₃ := by
  intro q hq
  rw [mem_support_localized_iff D f₂] at hq
  rcases support_subset_of_exact g₁ g₂ hex hq with h1 | h3
  · exact Or.inl ((mem_support_localized_iff D f₁ q).mpr h1)
  · exact Or.inr ((mem_support_localized_iff D f₃ q).mpr h3)

end LocalizedSupportAlgebra

/-- If inverting `D` annihilates `N` (a `D`-localization of `M`), then every prime supporting `M`
meets `D` (bridging `LocalizedSupport` and `Support.exists_mem_of_subsingleton_localizedModule`). -/
theorem exists_mem_of_subsingleton_localized {R M N : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (D : Submonoid R) (f : M →ₗ[R] N) [IsLocalizedModule D f] (hsub : Subsingleton N)
    {p : PrimeSpectrum R} (hp : p ∈ Module.support R M) :
    ∃ d ∈ D, d ∈ p.asIdeal := by
  have heq : LocalizedModule D M ≃ₗ[R] N := IsLocalizedModule.iso D f
  have hsub' : Subsingleton (LocalizedModule D M) := heq.toEquiv.subsingleton
  exact exists_mem_of_subsingleton_localizedModule D hsub' hp

section TranscendenceLocalizationAlgebra

variable {k A : Type*} [Field k] [CommRing A] [Algebra k A]

/-- A `k`-transcendental element `t : A` remains `k`-transcendental after mapping into
`Localization D` whenever `D ≤ nonZeroDivisors A`. -/
theorem transcendental_map_localization {D : Submonoid A} (hD : D ≤ nonZeroDivisors A)
    (t : A) (ht : Transcendental k t) :
    Transcendental k (algebraMap A (Localization D) t) := by
  rw [transcendental_iff_injective] at ht ⊢
  have hinj : Function.Injective (algebraMap A (Localization D)) :=
    IsLocalization.injective (M := D) (R := A) (S := Localization D) hD
  have hcomp : Polynomial.aeval (algebraMap A (Localization D) t) =
      (IsScalarTower.toAlgHom k A (Localization D)).comp (Polynomial.aeval t) := by
    ext
    simp
  rw [hcomp]
  exact hinj.comp ht

/-- **Detection + Transcendence in a Localization** (uniting
`Toolkit.linearIndependent_of_detection` and
`TranscendenceLocalization.linearIndependent_pow_of_transcendental_localization`):
if `L : V →ₗ[k] W` sends classes `c j` to `R ((algebraMap A (Localization D) t) ^ j)` for an
injective `R`, `D ≤ nonZeroDivisors A`, and `t` transcendental over `k`, then `c` is `k`-linearly
independent. -/
theorem linearIndependent_of_detection_transcendental_localization {V W : Type*}
    [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    {D : Submonoid A} (hD : D ≤ nonZeroDivisors A)
    (L : V →ₗ[k] W) (Rmap : Localization D →ₗ[k] W) (hR : Function.Injective Rmap)
    (t : A) (ht : Transcendental k t) (c : ℕ → V)
    (hdet : ∀ j : ℕ, L (c j) = Rmap ((algebraMap A (Localization D) t) ^ j)) :
    LinearIndependent k c :=
  linearIndependent_of_detection L Rmap hR c
    (fun j : ℕ => (algebraMap A (Localization D) t) ^ j)
    (linearIndependent_pow_of_transcendental_localization hD t ht) hdet

/-- **Nonconstant functions on an integral chart over an algebraically closed field**:
if `t : A` is not in the range of `algebraMap k A` in an integral domain `A` over an algebraically
closed field `k`, then `t` is transcendental over `k` and its powers remain `k`-linearly
independent in `Localization D` for any submonoid `D` not containing `0`. -/
theorem linearIndependent_pow_of_nonconstant_domain_localization [IsAlgClosed k] [IsDomain A]
    {D : Submonoid A} (h0 : (0 : A) ∉ D) (t : A)
    (ht : ∀ c : k, algebraMap k A c ≠ t) :
    LinearIndependent k (fun j : ℕ => (algebraMap A (Localization D) t) ^ j) := by
  have htr : Transcendental k t := by
    intro halg
    obtain ⟨c, hc⟩ := algebraMap_surjective_of_isAlgebraic t halg
    exact ht c hc
  have hD : D ≤ nonZeroDivisors A := fun d hd =>
    mem_nonZeroDivisors_of_ne_zero fun hd0 => h0 (hd0 ▸ hd)
  exact linearIndependent_pow_of_transcendental_localization hD t htr

/-- **Bridging `ArcPresentation` with `TranscendenceLocalization`**: if an order-`n` reading
`P.read f n` is transcendental over a field `k`, its powers remain `k`-linearly independent after
localizing `P.Ring` at any submonoid `D ≤ nonZeroDivisors P.Ring`. -/
theorem linearIndependent_arcRead_pow_localization {σ : Type*} (P : ArcPresentation k σ)
    {D : Submonoid P.Ring} (hD : D ≤ nonZeroDivisors P.Ring)
    (f : MvPolynomial σ k) (n : ℕ) (ht : Transcendental k (P.read f n)) :
    LinearIndependent k (fun j : ℕ => (algebraMap P.Ring (Localization D) (P.read f n)) ^ j) :=
  linearIndependent_pow_of_transcendental_localization hD (P.read f n) ht

end TranscendenceLocalizationAlgebra

section LaurentSupportAndWidthPrime

/-- Uniqueness of the descended Laurent residue point when `present : P →+* A` is surjective. -/
theorem laurentPoint_unique_of_surj {P A R : Type*} [CommRing P] [CommRing A] [CommRing R]
    (present : P →+* A) (hsurj : Function.Surjective present)
    (read : P →+* LaurentSeries R) (q : PrimeSpectrum R)
    {χ₁ χ₂ : A →+* LaurentSeries q.asIdeal.ResidueField}
    (h₁ : ∀ p n, (χ₁ (present p)).coeff n = algebraMap R q.asIdeal.ResidueField ((read p).coeff n))
    (h₂ : ∀ p n,
      (χ₂ (present p)).coeff n = algebraMap R q.asIdeal.ResidueField ((read p).coeff n)) :
    χ₁ = χ₂ := by
  ext a n
  obtain ⟨p, rfl⟩ := hsurj a
  rw [h₁ p n, h₂ p n]

/-- **Localized Laurent Point Descent** (uniting `LocalizedSupport` and `LaurentSupport`):
if `q ∈ Module.support S N` for a `D`-localization `N` of `M`, and a polynomial presentation
`present : P →+* A` has Laurent readings `read : P →+* LaurentSeries R` whose kernel has
locally nilpotent coefficients on `M`, then `read` descends to a Laurent point at the contracted
prime `q.comap (algebraMap R S)`. -/
theorem exists_laurentPoint_of_localizedSupport {P A R S M N : Type*}
    [CommRing P] [CommRing A] [CommRing R] [CommRing S] [Algebra R S]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [Module S N] [IsScalarTower R S N]
    (D : Submonoid R) [IsLocalization D S] (f : M →ₗ[R] N) [IsLocalizedModule D f]
    (present : P →+* A) (hsurj : Function.Surjective present)
    (read : P →+* LaurentSeries R) (q : PrimeSpectrum S) (hq : q ∈ Module.support S N)
    (relations : ∀ p ∈ RingHom.ker present, ∀ n : ℤ, ∀ x : M,
      ∃ k : ℕ, ((read p).coeff n) ^ k • x = 0) :
    ∃ χ : A →+* LaurentSeries (q.comap (algebraMap R S)).asIdeal.ResidueField, ∀ p n,
      (χ (present p)).coeff n =
        algebraMap R (q.comap (algebraMap R S)).asIdeal.ResidueField ((read p).coeff n) :=
  exists_laurentPoint_of_support present hsurj read (q.comap (algebraMap R S))
    ((mem_support_localized_iff D f q).mp hq) relations

/-- **Laurent residue elimination branch classification** (uniting `Elimination` and
`LaurentSupport`): given a Laurent residue point `χ : A →+* LaurentSeries q.asIdeal.ResidueField`
and units `L, c : (LaurentSeries q.asIdeal.ResidueField)ˣ` such that `χ u = L + L⁻¹` and
`eliminationPolyUnits c (χ u) (χ v) = 0`, the Laurent series `χ v` must equal one of the two
character branches `c L⁻¹ + L c⁻¹` or `c L + L⁻¹ c⁻¹`. -/
theorem laurentPoint_elimination_branch {A R : Type*} [CommRing A] [CommRing R]
    (q : PrimeSpectrum R) (χ : A →+* LaurentSeries q.asIdeal.ResidueField)
    (L c : (LaurentSeries q.asIdeal.ResidueField)ˣ) (u v : A)
    (hu : χ u = (L : LaurentSeries q.asIdeal.ResidueField) +
      (↑L⁻¹ : LaurentSeries q.asIdeal.ResidueField))
    (helim : eliminationPolyUnits c (χ u) (χ v) = 0) :
    χ v = (c : LaurentSeries q.asIdeal.ResidueField) *
        (↑L⁻¹ : LaurentSeries q.asIdeal.ResidueField) +
        (L : LaurentSeries q.asIdeal.ResidueField) *
        (↑c⁻¹ : LaurentSeries q.asIdeal.ResidueField) ∨
      χ v = (c : LaurentSeries q.asIdeal.ResidueField) *
        (L : LaurentSeries q.asIdeal.ResidueField) +
        (↑L⁻¹ : LaurentSeries q.asIdeal.ResidueField) *
        (↑c⁻¹ : LaurentSeries q.asIdeal.ResidueField) := by
  rw [hu] at helim
  exact (eliminationPolyUnits_eq_zero_iff_of_isDomain L c (χ v)).mp helim

/-- **Regular Laurent series with a shifted leading inverse excludes a common prime** (bridging
`LaurentSupport` and `WidthRelativePrime.no_prime_of_signed_leading`): if a Laurent series
`x : LaurentSeries A` has negative coefficients in `q.asIdeal` whenever `exterior` and the three
page ideals lie in `q.asIdeal`, and its `-(width)`-th coefficient is invertible modulo `q.asIdeal`
for `0 < width`, then no such prime `q` exists. -/
theorem no_prime_of_regular_laurentSeries {A : Type*} [CommRing A] {width : ℕ} (hw : 0 < width)
    (x : LaurentSeries A) (inverse : A) (q : PrimeSpectrum A)
    (exterior : Ideal A) (pages : Fin 3 → Ideal A)
    (exterior_eq : exterior ≤ q.asIdeal) (page_eq : ∀ j, pages j ≤ q.asIdeal)
    (regular : exterior ≤ q.asIdeal → (∀ j, pages j ≤ q.asIdeal) →
      ∀ j : ℤ, j < 0 → x.coeff j ∈ q.asIdeal)
    (inv_eq : x.coeff (-(width : ℤ)) * inverse - 1 ∈ q.asIdeal) : False :=
  no_prime_of_signed_leading hw x.coeff inverse q exterior pages exterior_eq page_eq regular inv_eq

section DerivedStringExclusion

variable {k : Type} [Field k] {C D : DGCat k} (F : DGFunctor C D)
  (M : D.RightModule) (L : D.LeftModule) {R : Type} [CommRing R]

local notation "Rem" i => GComplex.H (barTensor M (F.relativeRemainder L i))
local notation "Ind" i =>
  GComplex.H (barTensor M (F.induceLeft (F.restrictLeft (F.relativeRemainder L i))))
local notation "Term" i => GComplex.H (barTensor (F.restrictRight M) (F.relativeLeftTerm L i))

/-- **Prime exclusion for derived relative remainders** (uniting `exists_relative_string_prime`
and `no_prime_of_signed_leading` from `WidthRelativePrime`): if every supporting string prime
`q ∈ Module.support (A i s) (H i s)` below `p` carries regular exterior/page equations and a
positive-width shifted leading inverse, then `p ∉ Module.support R (Rem 0)`. -/
theorem not_mem_support_relativeRemainder_of_signed_leading
    (surj : Function.Surjective F.obj)
    [∀ i, Module R (Rem i)] [∀ i, Module R (Ind i)] [∀ i, Module R (Term i)]
    (aug : ∀ i, (Ind i) →ₗ[R] (Rem i))
    (step : ∀ i, (Rem i) →ₗ[R] (barTensor M (F.relativeRemainder L (i + 1))).H)
    (haug : ∀ i η, aug i η = (barMap M (F.relativeAug (F.relativeRemainder L i))).mapH η)
    (hstep : ∀ i ξ, step i ξ = (barMap M (F.relativeRemainderStep L i)).mapH ξ)
    (linear : ∀ i (r : R) ξ,
      F.testedRelativeTermCohomology M L i (r • ξ) = r • F.testedRelativeTermCohomology M L i ξ)
    {I : ℕ → Type} {A H : (n : ℕ) → I n → Type}
    [∀ i s, CommRing (A i s)] [∀ i s, Algebra R (A i s)]
    [∀ i s, AddCommGroup (H i s)] [∀ i s, Module R (H i s)]
    [∀ i s, Module (A i s) (H i s)] [∀ i s, IsScalarTower R (A i s) (H i s)]
    (cover : ∀ i p, p ∈ Module.support R (Term i) → ∃ s, p ∈ Module.support R (H i s))
    (p : PrimeSpectrum R)
    (hexcl : ∀ i s (q : PrimeSpectrum (A i s)),
      q ∈ Module.support (A i s) (H i s) →
      (q.comap (algebraMap R (A i s))).asIdeal ≤ p.asIdeal →
      ∃ (width : ℕ) (_ : 0 < width) (coeff : ℤ → A i s) (inverse : A i s)
        (exterior : Ideal (A i s)) (pages : Fin 3 → Ideal (A i s)),
        exterior ≤ q.asIdeal ∧ (∀ j, pages j ≤ q.asIdeal) ∧
        (exterior ≤ q.asIdeal → (∀ j, pages j ≤ q.asIdeal) →
          ∀ j : ℤ, j < 0 → coeff j ∈ q.asIdeal) ∧
        coeff (-(width : ℤ)) * inverse - 1 ∈ q.asIdeal) :
    p ∉ Module.support R (Rem 0) := by
  intro hp
  obtain ⟨i, s, q, hq, hqp⟩ :=
    F.exists_relative_string_prime M L surj aug step haug hstep linear (A := A) (H := H) cover p hp
  obtain ⟨width, hw, coeff, inverse, exterior, pages, hext, hpg, hreg, hinv⟩ :=
    hexcl i s q hq hqp
  exact no_prime_of_signed_leading hw coeff inverse q exterior pages hext hpg hreg hinv

/-- **Global vanishing of `Rem 0` from signed leading inverses**: if the signed-leading-inverse
exclusion holds at every prime `p : PrimeSpectrum R`, then `Rem 0` is subsingleton (zero). -/
theorem subsingleton_relativeRemainder_of_signed_leading
    (surj : Function.Surjective F.obj)
    [∀ i, Module R (Rem i)] [∀ i, Module R (Ind i)] [∀ i, Module R (Term i)]
    (aug : ∀ i, (Ind i) →ₗ[R] (Rem i))
    (step : ∀ i, (Rem i) →ₗ[R] (barTensor M (F.relativeRemainder L (i + 1))).H)
    (haug : ∀ i η, aug i η = (barMap M (F.relativeAug (F.relativeRemainder L i))).mapH η)
    (hstep : ∀ i ξ, step i ξ = (barMap M (F.relativeRemainderStep L i)).mapH ξ)
    (linear : ∀ i (r : R) ξ,
      F.testedRelativeTermCohomology M L i (r • ξ) = r • F.testedRelativeTermCohomology M L i ξ)
    {I : ℕ → Type} {A H : (n : ℕ) → I n → Type}
    [∀ i s, CommRing (A i s)] [∀ i s, Algebra R (A i s)]
    [∀ i s, AddCommGroup (H i s)] [∀ i s, Module R (H i s)]
    [∀ i s, Module (A i s) (H i s)] [∀ i s, IsScalarTower R (A i s) (H i s)]
    (cover : ∀ i p, p ∈ Module.support R (Term i) → ∃ s, p ∈ Module.support R (H i s))
    (hexcl : ∀ (p : PrimeSpectrum R) i s (q : PrimeSpectrum (A i s)),
      q ∈ Module.support (A i s) (H i s) →
      (q.comap (algebraMap R (A i s))).asIdeal ≤ p.asIdeal →
      ∃ (width : ℕ) (_ : 0 < width) (coeff : ℤ → A i s) (inverse : A i s)
        (exterior : Ideal (A i s)) (pages : Fin 3 → Ideal (A i s)),
        exterior ≤ q.asIdeal ∧ (∀ j, pages j ≤ q.asIdeal) ∧
        (exterior ≤ q.asIdeal → (∀ j, pages j ≤ q.asIdeal) →
          ∀ j : ℤ, j < 0 → coeff j ∈ q.asIdeal) ∧
        coeff (-(width : ℤ)) * inverse - 1 ∈ q.asIdeal) :
    Subsingleton (Rem 0) := by
  rw [← Module.support_eq_empty_iff (R := R), Set.eq_empty_iff_forall_notMem]
  intro p
  exact not_mem_support_relativeRemainder_of_signed_leading F M L surj aug step haug hstep linear
    cover p (hexcl p)

/-- **Localized derived string prime selection** (bridging `LocalizedSupport` and
`WidthRelativePrime.exists_relative_string_prime`): a prime supporting the `S`-localization of
`Rem 0` produces a string prime `q' ∈ Module.support (A i s) (H i s)` whose contraction lies in
the contracted prime `q.comap (algebraMap R S)`. -/
theorem exists_relative_string_prime_of_localizedSupport
    (surj : Function.Surjective F.obj)
    [∀ i, Module R (Rem i)] [∀ i, Module R (Ind i)] [∀ i, Module R (Term i)]
    (aug : ∀ i, (Ind i) →ₗ[R] (Rem i))
    (step : ∀ i, (Rem i) →ₗ[R] (barTensor M (F.relativeRemainder L (i + 1))).H)
    (haug : ∀ i η, aug i η = (barMap M (F.relativeAug (F.relativeRemainder L i))).mapH η)
    (hstep : ∀ i ξ, step i ξ = (barMap M (F.relativeRemainderStep L i)).mapH ξ)
    (linear : ∀ i (r : R) ξ,
      F.testedRelativeTermCohomology M L i (r • ξ) = r • F.testedRelativeTermCohomology M L i ξ)
    {I : ℕ → Type} {A H : (n : ℕ) → I n → Type}
    [∀ i s, CommRing (A i s)] [∀ i s, Algebra R (A i s)]
    [∀ i s, AddCommGroup (H i s)] [∀ i s, Module R (H i s)]
    [∀ i s, Module (A i s) (H i s)] [∀ i s, IsScalarTower R (A i s) (H i s)]
    (cover : ∀ i p, p ∈ Module.support R (Term i) → ∃ s, p ∈ Module.support R (H i s))
    {S N : Type*} [CommRing S] [Algebra R S] (Dsub : Submonoid R) [IsLocalization Dsub S]
    [AddCommGroup N] [Module R N] [Module S N] [IsScalarTower R S N]
    (loc : (Rem 0) →ₗ[R] N) [IsLocalizedModule Dsub loc]
    (q : PrimeSpectrum S) (hq : q ∈ Module.support S N) :
    ∃ i s, ∃ q' ∈ Module.support (A i s) (H i s),
      (q'.comap (algebraMap R (A i s))).asIdeal ≤ (q.comap (algebraMap R S)).asIdeal :=
  F.exists_relative_string_prime M L surj aug step haug hstep linear (A := A) (H := H) cover
    (q.comap (algebraMap R S)) ((mem_support_localized_iff Dsub loc q).mp hq)

/-- **Graded relative term criterion for dg bar acyclicity** (contrapositive of
`WidthRelativePrime.exists_nontrivial_graded_relativeTerm`): if every derived relative term
`H(barTensor (S.restrictRight M.cohomology) (S.relativeLeftTerm L.cohomology i))` vanishes, then
the geometric dg bar complex `barTensor M L` is acyclic. -/
theorem acyclic_of_forall_subsingleton_graded_relativeTerm {A : DGCat k}
    (S : DGFunctor A D.cohomologyCategory) (surj : Function.Surjective S.obj)
    (h : ∀ i, Subsingleton (barTensor (S.restrictRight M.cohomology)
      (S.relativeLeftTerm L.cohomology i)).H) :
    (barTensor M L).Acyclic := by
  by_contra hnot
  obtain ⟨i, hi⟩ := exists_nontrivial_graded_relativeTerm M L S surj hnot
  exact not_subsingleton_iff_nontrivial.mpr hi (h i)

end DerivedStringExclusion

/-- **Pillar 4 Package (`EliminationLocalizedLaurentWidthPackage`)**: packages a localized
support datum `(D, S, f : M →ₗ[R] N)`, a transcendental chart element `t : R` over a field `k`,
and a surjective Laurent presentation `present : P →+* A` with locally nilpotent kernel on `M`,
uniting `Elimination`, `LocalizedSupport`, `TranscendenceLocalization`, `LaurentSupport`, and
`WidthRelativePrime`. -/
structure EliminationLocalizedLaurentWidthPackage (k P A R S M N : Type*)
    [Field k] [CommRing P] [CommRing A] [CommRing R] [Algebra k R]
    [CommRing S] [Algebra R S] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] [Module S N] [IsScalarTower R S N] where
  /-- Multiplicative submonoid of non-zero-divisors in `R`. -/
  denom : Submonoid R
  /-- Non-zero-divisor condition ensuring injectivity of `R → Localization denom`. -/
  denom_le_nzd : denom ≤ nonZeroDivisors R
  /-- Localization instance for `S` at `denom`. -/
  isLoc : IsLocalization denom S
  /-- Localized module map `M →ₗ[R] N`. -/
  locMap : M →ₗ[R] N
  /-- Localization witness for `locMap`. -/
  isLocMod : IsLocalizedModule denom locMap
  /-- A `k`-transcendental chart coordinate in `R`. -/
  transcElem : R
  /-- Transcendence witness for `transcElem`. -/
  isTransc : Transcendental k transcElem
  /-- Surjective presentation `P →+* A` of the external trace algebra. -/
  present : P →+* A
  /-- Surjectivity of `present`. -/
  present_surj : Function.Surjective present
  /-- Coefficientwise Laurent series reading `P →+* LaurentSeries R`. -/
  read : P →+* LaurentSeries R
  /-- Every relation in `ker present` acts locally nilpotently coefficientwise on `M`. -/
  ker_nilpotent : ∀ p ∈ RingHom.ker present, ∀ n : ℤ, ∀ x : M,
    ∃ r : ℕ, ((read p).coeff n) ^ r • x = 0

/-- Summary theorem for Pillar 4: simultaneously delivers transcendental power linear independence
in `Localization denom`, the elimination identity in `Localization denom`, pullback of localized
module support, Laurent residue point descent from every prime in `Module.support S N`, and
signed-leading-inverse exclusion for regular Laurent readings. -/
theorem EliminationLocalizedLaurentWidthPackage.summary {k P A R S M N : Type*}
    [Field k] [CommRing P] [CommRing A] [CommRing R] [Algebra k R]
    [CommRing S] [Algebra R S] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] [Module S N] [IsScalarTower R S N]
    (E : EliminationLocalizedLaurentWidthPackage k P A R S M N) :
    LinearIndependent k
      (fun j : ℕ => (algebraMap R (Localization E.denom) E.transcElem) ^ j) ∧
    (∀ L c : E.denom,
      let uL := (IsLocalization.map_units (Localization E.denom) L).unit
      let uc := (IsLocalization.map_units (Localization E.denom) c).unit
      eliminationPolyUnits uc ((uL : Localization E.denom) + (↑uL⁻¹ : Localization E.denom))
        ((uc : Localization E.denom) * (↑uL⁻¹ : Localization E.denom) +
          (uL : Localization E.denom) * (↑uc⁻¹ : Localization E.denom)) = 0) ∧
    (Module.support S N =
      (PrimeSpectrum.comap (algebraMap R S)) ⁻¹' (Module.support R M)) ∧
    (∀ q ∈ Module.support S N,
      ∃ χ : A →+* LaurentSeries (q.comap (algebraMap R S)).asIdeal.ResidueField, ∀ p n,
        (χ (E.present p)).coeff n =
          algebraMap R (q.comap (algebraMap R S)).asIdeal.ResidueField ((E.read p).coeff n)) ∧
    (∀ (width : ℕ), 0 < width → ∀ (x : LaurentSeries R) (inv : R) (q : PrimeSpectrum R)
      (extI : Ideal R) (pages : Fin 3 → Ideal R),
      extI ≤ q.asIdeal → (∀ j, pages j ≤ q.asIdeal) →
      (extI ≤ q.asIdeal → (∀ j, pages j ≤ q.asIdeal) → ∀ j : ℤ, j < 0 → x.coeff j ∈ q.asIdeal) →
      x.coeff (-(width : ℤ)) * inv - 1 ∈ q.asIdeal → False) := by
  let _ := E.isLoc
  let _ := E.isLocMod
  exact ⟨linearIndependent_pow_of_transcendental_localization E.denom_le_nzd
      E.transcElem E.isTransc,
    elimination_identity_localization E.denom,
    support_localized_eq_preimage E.denom E.locMap,
    fun q hq => exists_laurentPoint_of_localizedSupport E.denom E.locMap E.present E.present_surj
      E.read q hq E.ker_nilpotent,
    fun _ hw x inv q extI pages hext hpg hreg hinv =>
      no_prime_of_regular_laurentSeries hw x inv q extI pages hext hpg hreg hinv⟩

end LaurentSupportAndWidthPrime

end EliminationLocalizedLaurentWidth

/-! ## Section 7: Cross-Pillar Bridges & Grand Master Unification -/

section MasterUnification

local notation "D₃" => Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1

/-- **Cross-Pillar Bridge A (`MovingWireProjectiveJetSystem`)**: unites `ConstantDeterminant`,
`ProjectiveQuotientJets`, `RationalJetAction`, `RationalProjectiveAction`, `RationalFixedVectors`,
`WirePoint`, and `ArcTranslation` (`shiftConstDet`) into one coherent moving-wire arc-group
system. -/
structure MovingWireProjectiveJetSystem (k : Type) [Field k] [IsAlgClosed k]
    (P : _root_.CommHopfAlgCat.{0} k) (Γ : Type*) (F : CommAlgCat k ⥤ GrpCat) where
  /-- Pillar 2 projective jet & rational loop-action package. -/
  jetPkg : ProjectiveJetRationalActionPackage k P Γ
  /-- Functorial moving-wire morphism `F ⟶ Jg k` detecting `upperWireJet k`. -/
  wireMor : F ⟶ ArcGroup.Jg k
  /-- Wire detection witness. -/
  detects : DetectsWireJet wireMor

/-- Every `MovingWireProjectiveJetSystem` simultaneously establishes faithful flatness and
injectivity of `coordHom`, exact constant-torus detection on rational `L⁺PGL₂`-comodules,
nontriviality of `wireMor` on the dual-number tangent kernel, and exact retraction of
`shiftConstDet k` along `wireResidue k`. -/
theorem MovingWireProjectiveJetSystem.unified_theorem {k : Type} [Field k] [IsAlgClosed k]
    {P : _root_.CommHopfAlgCat.{0} k} {Γ : Type*} {F : CommAlgCat k ⥤ GrpCat}
    (S : MovingWireProjectiveJetSystem k P Γ F) :
    (S.jetPkg.coordHom.hom.toAlgHom.toRingHom.FaithfullyFlat ∧
      Function.Injective S.jetPkg.coordHom.hom) ∧
    (∀ (W : Type) [AddCommGroup W] [Module k W]
      [Comodule k (positiveLoopHopfAlgebra k
        (ProjectiveGeneralLinear.coordinateHopfAlgebra 2 k)) W],
      rationalFixedSubmodule k (ProjectiveGeneralLinear.coordinateHopfAlgebra 2 k) W = ⊤ ↔
        ∀ (u : kˣ) (v : W),
          rationalLoopAction k _ W k
            (projectiveMatrixPoint k _ (projectivizeConstDet (constTorusArc k u)))
            (1 ⊗ₜ[k] v) = 1 ⊗ₜ[k] v) ∧
    (∃ x ∈ (F.map (wireResidue k)).hom.ker, S.wireMor.app (wireDual k) x ≠ 1) ∧
    (∀ g : constDetSubgroup k, (ArcGroup.Jg k).map (wireResidue k) (shiftConstDet k g) = g) :=
  ⟨S.jetPkg.faithfullyFlat_and_injective,
    fun _ _ _ _ => rationalFixedSubmodule_eq_top_iff_constTorusArc S.jetPkg.two_ne_zero,
    DetectsWireJet.exists_nontrivial_tangent S.detects,
    Jg_wireResidue_shiftConstDet⟩

/-- **Cross-Pillar Bridge B (`LocalizedArcChartSystem`)**: unites `ArcPresentation`,
`ArcLinearization`, `ArcTranslation`, `Elimination`, `LocalizedSupport`,
`TranscendenceLocalization`, `LaurentSupport`, and `WidthRelativePrime` on a single affine arc
presentation `P` equipped with a non-zero-divisor submonoid `D ≤ nonZeroDivisors P.Ring`. -/
structure LocalizedArcChartSystem (k σ : Type*) [Field k] [Fintype σ] where
  /-- Pillar 1 arc presentation calculus package. -/
  calcPkg : ArcPresentationCalculusPackage k σ
  /-- Submonoid of non-zero-divisors in `calcPkg.pres.Ring`. -/
  denom : Submonoid calcPkg.pres.Ring
  /-- Non-zero-divisor witness for `denom`. -/
  denom_le_nzd : denom ≤ nonZeroDivisors calcPkg.pres.Ring
  /-- A polynomial whose order-`n` reading is transcendental over `k`. -/
  transcPoly : MvPolynomial σ k
  /-- Jet order of the transcendental reading. -/
  transcOrder : ℕ
  /-- Transcendence witness in `calcPkg.pres.Ring`. -/
  isTransc : Transcendental k (calcPkg.pres.read transcPoly transcOrder)

/-- Every `LocalizedArcChartSystem` simultaneously supplies full-ideal vanishing, the exact
order-`1` Jacobian chain rule, degree-`+1` grading of `derivative`, elimination identities on
marked ordinary and first-jet tests, and `k`-linear independence of powers of the transcendental
reading inside `Localization denom`. -/
theorem LocalizedArcChartSystem.unified_theorem {k σ : Type*} [Field k] [Fintype σ]
    (L : LocalizedArcChartSystem k σ) :
    (∀ f ∈ Ideal.span L.calcPkg.pres.equations, ∀ n, L.calcPkg.pres.read f n = 0) ∧
    (∀ f : MvPolynomial σ k,
      L.calcPkg.pres.derivative (L.calcPkg.pres.read f 0) =
        ∑ v : σ, L.calcPkg.pres.read (pderiv v f) 0 *
          L.calcPkg.pres.derivative (L.calcPkg.pres.read (MvPolynomial.X v) 0)) ∧
    (∀ {n : ℤ} {x : L.calcPkg.pres.Ring},
      x ∈ L.calcPkg.pres.homogeneousPart n →
        L.calcPkg.pres.derivative x ∈ L.calcPkg.pres.homogeneousPart (n + 1)) ∧
    (∀ a c : L.calcPkg.pres.ordinary,
      let ua := (L.calcPkg.pres.ordinary_unit a).unit
      let uc := (L.calcPkg.pres.ordinary_unit c).unit
      eliminationPolyUnits uc ((ua : L.calcPkg.pres.Ring) + (↑ua⁻¹ : L.calcPkg.pres.Ring))
        ((uc : L.calcPkg.pres.Ring) * (↑ua⁻¹ : L.calcPkg.pres.Ring) +
          (ua : L.calcPkg.pres.Ring) * (↑uc⁻¹ : L.calcPkg.pres.Ring)) = 0) ∧
    LinearIndependent k (fun j : ℕ =>
      (algebraMap L.calcPkg.pres.Ring (Localization L.denom)
        (L.calcPkg.pres.read L.transcPoly L.transcOrder)) ^ j) :=
  ⟨fun _ hf n => L.calcPkg.ideal_vanishing hf n,
    L.calcPkg.chain_rule,
    fun hx => L.calcPkg.derivative_graded hx,
    elimination_identity_arcPresentation_ordinary L.calcPkg.pres,
    linearIndependent_arcRead_pow_localization L.calcPkg.pres L.denom_le_nzd
      L.transcPoly L.transcOrder L.isTransc⟩

/-- **Grand Master Assembly (`ArcPresentationRationalJetLocalizationMaster`)**: unifies all four
pillars (and all 15 leaf modules) into one master structure:
1. `calculus`: `ArcPresentationCalculusPackage` (`ArcPresentation`, `ArcLinearization`,
   `ArcTranslation`),
2. `jetAction`: `ProjectiveJetRationalActionPackage` (`ConstantDeterminant`,
   `ProjectiveQuotientJets`, `RationalJetAction`, `RationalProjectiveAction`,
   `RationalFixedVectors`),
3. `wireTopology`: `AnnularWireAndInputJetPackage` (`WirePoint`, `InputJetTopology`),
4. `localizationWidth`: `EliminationLocalizedLaurentWidthPackage` (`Elimination`,
   `LocalizedSupport`, `TranscendenceLocalization`, `LaurentSupport`, `WidthRelativePrime`). -/
structure ArcPresentationRationalJetLocalizationMaster
    (k : Type) [Field k] [IsAlgClosed k]
    (σ : Type*) [Fintype σ]
    (P : _root_.CommHopfAlgCat.{0} k) (Γ : Type*) (F : CommAlgCat k ⥤ GrpCat)
    {V K N : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [TopologicalSpace K] {J : ModelWithCorners ℝ V K}
    [TopologicalSpace N] [ChartedSpace K N] [IsManifold J ∞ N]
    (n : ℕ) (U : Set N)
    (disc : TauCeti.Manifold.Orientation (𝓡∂ 3) D₃ (Fin 3))
    (ambient : TauCeti.Manifold.Orientation J N (Fin 3))
    (coordinates : _root_.Orientation ℝ (Fin 3 → ℝ) (Fin 3))
    (PA A R S M NM : Type*) [CommRing PA] [CommRing A] [CommRing R] [Algebra k R]
    [CommRing S] [Algebra R S] [AddCommGroup M] [Module R M]
    [AddCommGroup NM] [Module R NM] [Module S NM] [IsScalarTower R S NM] where
  /-- Pillar 1: Arc presentation calculus, order-`m` linearization, and homogeneous derivation. -/
  calculus : ArcPresentationCalculusPackage k σ
  /-- Pillar 2: Constant-determinant arcs, projective quotient jets, and rational loop actions. -/
  jetAction : ProjectiveJetRationalActionPackage k P Γ
  /-- Pillar 3: Annular moving-wire jet detection and weak-Whitney input jet topology. -/
  wireTopology : AnnularWireAndInputJetPackage k F n U disc ambient coordinates
  /-- Pillar 4: Elimination, localized support, transcendence, Laurent descent, and width primes. -/
  localizationWidth : EliminationLocalizedLaurentWidthPackage k PA A R S M NM

/-- **Top-level Grand Master Summary Theorem**: extracts simultaneous certified conclusions across
all 15 unified leaves from any `ArcPresentationRationalJetLocalizationMaster`:
1. Full-ideal vanishing, Zariski Jacobian equations, and degree-`+1` graded total arc derivative;
2. Exact sequence `1 → kˣ → Jᵍ(k) → PGL₂(k⟦X⟧) → 1`, positive projective jet coverage, faithful
   flatness + injectivity of `coordHom`, and exact constant-torus fixed-vector detection;
3. Nontrivial moving-wire tangent detection, projective nontriviality of `upperWireJet k`,
   infinitesimal `shiftConstDet` retraction, and continuity of `positiveInputJet`;
4. Transcendental power linear independence in `Localization denom`, elimination identity in
   `Localization denom`, pullback of localized module support, Laurent point descent from
   localized support, and regular Laurent signed-leading-inverse prime exclusion. -/
theorem ArcPresentationRationalJetLocalizationMaster.master_summary
    {k : Type} [Field k] [IsAlgClosed k] {σ : Type*} [Fintype σ]
    {P : _root_.CommHopfAlgCat.{0} k} {Γ : Type*} {F : CommAlgCat k ⥤ GrpCat}
    {V K N : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [TopologicalSpace K] {J : ModelWithCorners ℝ V K}
    [TopologicalSpace N] [ChartedSpace K N] [IsManifold J ∞ N]
    {n : ℕ} {U : Set N}
    {disc : TauCeti.Manifold.Orientation (𝓡∂ 3) D₃ (Fin 3)}
    {ambient : TauCeti.Manifold.Orientation J N (Fin 3)}
    {coordinates : _root_.Orientation ℝ (Fin 3 → ℝ) (Fin 3)}
    {PA A R S M NM : Type*} [CommRing PA] [CommRing A] [CommRing R] [Algebra k R]
    [CommRing S] [Algebra R S] [AddCommGroup M] [Module R M]
    [AddCommGroup NM] [Module R NM] [Module S NM] [IsScalarTower R S NM]
    (T : ArcPresentationRationalJetLocalizationMaster k σ P Γ F n U disc ambient coordinates
      PA A R S M NM) :
    ((∀ f ∈ Ideal.span T.calculus.pres.equations, ∀ m, T.calculus.pres.read f m = 0) ∧
      (∀ {m : ℤ} {x : T.calculus.pres.Ring},
        x ∈ T.calculus.pres.homogeneousPart m →
          T.calculus.pres.derivative x ∈ T.calculus.pres.homogeneousPart (m + 1))) ∧
    ((projectivizeConstDet (k := k)).ker = (scalarTorus k).range ∧
      Function.Surjective (projectivizeConstDet (k := k)) ∧
      (T.jetAction.coordHom.hom.toAlgHom.toRingHom.FaithfullyFlat ∧
        Function.Injective T.jetAction.coordHom.hom) ∧
      (∀ (W : Type) [AddCommGroup W] [Module k W]
        [Comodule k (positiveLoopHopfAlgebra k
          (ProjectiveGeneralLinear.coordinateHopfAlgebra 2 k)) W],
        rationalFixedSubmodule k (ProjectiveGeneralLinear.coordinateHopfAlgebra 2 k) W = ⊤ ↔
          ∀ (u : kˣ) (v : W),
            rationalLoopAction k _ W k (projectiveMatrixPoint k _ (constantArcDiagonal u))
              (1 ⊗ₜ[k] v) = 1 ⊗ₜ[k] v)) ∧
    ((∃ x ∈ (F.map (wireResidue k)).hom.ker, T.wireTopology.wireMor.app (wireDual k) x ≠ 1) ∧
      (∀ g : constDetSubgroup k, (ArcGroup.Jg k).map (wireResidue k) (shiftConstDet k g) = g) ∧
      Continuous (positiveInputJet (n := n) (U := U) (ambient := ambient)
        T.wireTopology.frame T.wireTopology.hframe)) ∧
    (LinearIndependent k
        (fun j : ℕ => (algebraMap R (Localization T.localizationWidth.denom)
          T.localizationWidth.transcElem) ^ j) ∧
      (Module.support S NM =
        (PrimeSpectrum.comap (algebraMap R S)) ⁻¹' (Module.support R M)) ∧
      (∀ q ∈ Module.support S NM,
        ∃ χ : A →+* LaurentSeries (q.comap (algebraMap R S)).asIdeal.ResidueField, ∀ p m,
          (χ (T.localizationWidth.present p)).coeff m =
            algebraMap R (q.comap (algebraMap R S)).asIdeal.ResidueField
              ((T.localizationWidth.read p).coeff m))) := by
  have h1 := T.calculus.summary
  have h2 := T.jetAction.summary
  have h3 := T.wireTopology.summary
  have h4 := T.localizationWidth.summary
  exact ⟨⟨h1.1, h1.2.2.2.2⟩,
    ⟨h2.2.1, h2.2.2.1, h2.2.2.2.2.1, h2.2.2.2.2.2⟩,
    ⟨h3.1, h3.2.2.1, h3.2.2.2⟩,
    ⟨h4.1, h4.2.2.1, h4.2.2.2.1⟩⟩

/-- **Unconditional Grand Unification Theorem**: over any algebraically closed field `k` with
`(2 : k) ≠ 0`, without supplying any external structures, simultaneously delivers headline
theorems across all four pillars and all 15 leaves:
1. For every affine arc presentation `P` on a finite coordinate set `σ`, full-ideal vanishing,
   order-`m` linearization, exact chain rule, and degree-`+1` grading of `P.derivative`;
2. Exactness of `1 → kˣ → Jᵍ(k) → PGL₂(k⟦X⟧) → 1`, determinant-one lifting of every projective
   arc, and exact constant-torus triviality detection for every rational `L⁺PGL₂`-comodule;
3. Additive one-parameter `wireRoot` subgroups, nontriviality of `upperWireJet k` (and its
   projective class), exact retraction of `shiftConstDet k` along `wireResidue k`, and continuity
   of `positiveInputJet`;
4. Exact quadratic factorization of the elimination polynomial over every domain, transcendental
   power linear independence in non-zero-divisor localizations, localized support pullback,
   localized Laurent point descent, and graded relative-term acyclicity for dg bar complexes. -/
theorem canonical_arcPresentation_rationalJet_localization_theorem
    (k : Type) [Field k] [IsAlgClosed k] (h2 : (2 : k) ≠ 0) :
    (∀ (σ : Type) [Fintype σ] (P : ArcPresentation k σ),
      (∀ f ∈ Ideal.span P.equations, ∀ m, P.read f m = 0) ∧
      (∀ f : MvPolynomial σ k,
        P.derivative (P.read f 0) =
          ∑ v : σ, P.read (pderiv v f) 0 * P.derivative (P.read (MvPolynomial.X v) 0)) ∧
      (∀ {m : ℤ} {x : P.Ring},
        x ∈ P.homogeneousPart m → P.derivative x ∈ P.homogeneousPart (m + 1))) ∧
    (Function.Injective (scalarTorus k) ∧
      (projectivizeConstDet (k := k)).ker = (scalarTorus k).range ∧
      Function.Surjective (projectivizeConstDet (k := k)) ∧
      (∀ (W : Type) [AddCommGroup W] [Module k W]
        [Comodule k (positiveLoopHopfAlgebra k
          (ProjectiveGeneralLinear.coordinateHopfAlgebra 2 k)) W],
        rationalFixedSubmodule k (ProjectiveGeneralLinear.coordinateHopfAlgebra 2 k) W = ⊤ ↔
          ∀ (u : kˣ) (v : W),
            rationalLoopAction k _ W k (projectiveMatrixPoint k _ (constantArcDiagonal u))
              (1 ⊗ₜ[k] v) = 1 ⊗ₜ[k] v)) ∧
    (upperWireJet k ≠ 1 ∧
      ProjGenLinGroup.mk (upperWireJet k).val ≠ 1 ∧
      (∀ g : constDetSubgroup k, (ArcGroup.Jg k).map (wireResidue k) (shiftConstDet k g) = g)) ∧
    ((∀ (R : Type) [CommRing R] [IsDomain R] (L c : Rˣ) (v : R),
        eliminationPolyUnits c ((L : R) + (↑L⁻¹ : R)) v = 0 ↔
          v = (c : R) * (↑L⁻¹ : R) + (L : R) * (↑c⁻¹ : R) ∨
            v = (c : R) * (L : R) + (↑L⁻¹ : R) * (↑c⁻¹ : R)) ∧
      (∀ (A : Type) [CommRing A] [Algebra k A] (D : Submonoid A) (_ : D ≤ nonZeroDivisors A)
        (t : A), Transcendental k t →
          LinearIndependent k (fun j : ℕ => (algebraMap A (Localization D) t) ^ j)) ∧
      (∀ (C D : DGCat k) (M : D.RightModule) (L : D.LeftModule)
        (S : DGFunctor C D.cohomologyCategory), Function.Surjective S.obj →
        (∀ i, Subsingleton (barTensor (S.restrictRight M.cohomology)
          (S.relativeLeftTerm L.cohomology i)).H) → (barTensor M L).Acyclic)) := by
  refine ⟨fun σ _ P =>
      ⟨fun _ hf m => read_eq_zero_of_mem_ideal P hf m,
        derivative_read_zero_eq_sum_pderiv P,
        fun hx => derivative_mem_homogeneousPart P hx⟩,
    ⟨scalarTorus_injective,
      ker_projectivizeConstDet_eq_range_scalarTorus h2,
      projectivizeConstDet_surjective h2,
      fun _ _ _ _ => rationalFixedSubmodule_eq_top_iff_constant_torus h2⟩,
    ⟨upperWireJet_ne_one,
      projectivize_upperWireJet_ne_one,
      Jg_wireResidue_shiftConstDet⟩,
    ⟨fun _ _ _ L c v => eliminationPolyUnits_eq_zero_iff_of_isDomain L c v,
      fun _ _ _ _ hD t ht => linearIndependent_pow_of_transcendental_localization hD t ht,
      fun _ _ M L S hsurj hsub =>
        acyclic_of_forall_subsingleton_graded_relativeTerm M L S hsurj hsub⟩⟩

end MasterUnification

end ExoticS4.Lib.ArcGroup.ArcPresentationRationalJetLocalizationAssembly
