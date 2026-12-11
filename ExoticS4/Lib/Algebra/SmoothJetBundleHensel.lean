/-
Multivariate Taylor expansion modulo square-zero ideals, multivariate Hensel lifting to nilpotent
extensions and formal power series, algebraic jet rings, and Paper X Lemma 10.1 (smooth jet bundles
as polynomial algebras and domain transfer to infinite arc rings).
-/
module

public import Mathlib.Algebra.Algebra.Basic
public import Mathlib.Algebra.Algebra.Equiv
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.Algebra.MvPolynomial.Nilpotent
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Algebra.MvPolynomial.Rename
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.TrivSqZeroExt.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.PNat.Basic
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.Ideal.Maps
public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.MvPolynomial.Basic
public import Mathlib.RingTheory.PowerSeries.Basic

import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Smooth Jet Bundles, Multivariate Taylor Expansion, and Hensel Lifting (Paper X §10.1, Lemma 10.1)

This self-contained pure-Mathlib module formalizes the commutative algebra underlying smooth jet
bundles, multivariate Hensel lifting, and arc-ring domain transfer (Paper X §10.1, Lemma 10.1):

1. **Multivariate Jacobian Matrix, Chain Rule, and First-Order Taylor Expansion:**
   For a polynomial system `F : Fin m → MvPolynomial (Fin n) R`, we define the Jacobian matrix
   `jacobianMatrix F`, its evaluation `evalJacobian F a`, and prove the polynomial chain rule
   (`pderiv_aeval`, `jacobianMatrix_comp`, `evalJacobian_comp_poly`). We establish the universal
   polynomial Taylor identity `mvPoly_taylor_in_mvPoly` modulo the square of the increment ideal,
   deducing the exact Taylor expansion modulo `I ^ 2` (`mvPoly_taylor_mod_ideal_sq`), modulo any
   square-zero ideal (`mvPoly_taylor_mod_sq`), and over `TrivSqZeroExt S M`
   (`mvPoly_aeval_trivSqZeroExt`, `trivSqZeroExt_sol_iff`).

2. **Multivariate Hensel Lifting:**
   - *Square-zero lifting (`hensel_lift_sq_zero`, `hensel_lift_sq_zero_unique`,
     `hensel_lift_sq_zero_split`):* given a square-zero ideal `I`, an approximate zero `a`, and a
     right inverse `B` to `evalJacobian F a`, the Newton step `a' = a - B · F(a)` yields an exact
     zero, unique in the column span of `B`, globally unique when `evalJacobian F a` is invertible,
     and uniquely parametrized by arbitrary free-coordinate perturbations along a smooth minor
     split.
   - *Arbitrary nilpotent ideals (`hensel_lift_mod_pow`, `hensel_lift_nilpotent`,
     `hensel_lift_nilpotent_unique`):* quadratic Newton–Schulz iteration lifting both `a` and `B`
     from `I` to `I ^ (2 ^ r)` (and hence to exact zeros modulo any nilpotent ideal `I ^ N = ⊥`).
   - *Formal power series (`hensel_powerSeries_lift`, `hensel_powerSeries_lift_unique`,
     `hensel_powerSeries_lift_param`, `hensel_powerSeries_lift_param_unique`):* order-by-order
     lifting of `S`-solutions of a power-series system `G(x, T) = 0` to `S[[T]]`-solutions,
     uniqueness when the base Jacobian is left-invertible, and unique parametric lifting of
     arbitrary free-coordinate power series on a smooth minor locus.

3. **Algebraic Jet Rings `JetRing F N` and Top-Order Linearity (`jetEq_linear_top`):**
   We define the jet polynomial ring `JetPoly R n N := MvPolynomial (Fin n × Fin (N + 1)) R`,
   the universal jet equations `jetEq p k`, and prove `jetEq_linear_top` (for `k ≥ 1`, `jetEq p k`
   is affine-linear in the order-`k` variables with coefficients given by the order-`0` partial
   derivatives of `p` and lower-order term depending only on variables of order `< k`). We define
   `JetRing F N := JetPoly R n N ⧸ jetIdeal F N`, transition homomorphisms `jetTransition`,
   constant-arc augmentation `jetAugment`, and prove the universal property `jetRingHomEquiv`
   identifying `JetRing F N →ₐ[R] S` with `(S[T]/(T^{N+1}))`-valued points of `V(F)`.

4. **Paper X Lemma 10.1 — Smooth Jet Bundles & Domain Transfer to Arc Rings:**
   Over the localization `JetRingLoc F e N` away from an `m × m` Jacobian minor `Δ` associated to
   a coordinate split `e : Fin m ⊕ Fin d ≃ Fin n`, we prove the one-step polynomial elimination
   `jetRingLocSuccEquivMvPolynomial` and by induction Paper X Lemma 10.1:
   `jetRingLocEquivMvPolynomial : JetRingLoc F e N ≃ₐ[JetRingLoc F e 0]
   MvPolynomial (Fin d × Fin N) (JetRingLoc F e 0)` (together with the leading-minor specialization
   `jetRingEquivMvPolynomial` for `d = n - m`). We deduce freeness (`jetRingLoc_free`), flatness
   (`jetRingLoc_flat`), injectivity of all transitions (`jetTrunc_injective`), and domain/reduced
   transfer (`isDomain_jetRingLoc_of_isDomain`). Finally, we construct the infinite arc ring
   `ArcRing F` with universal `S[[T]]`-point property (`arcRingHomEquiv`) and colimit property, and
   prove for its smooth localization `ArcRingLoc F e` that
   `arcRingEquivMvPolynomial : ArcRingLoc F e ≃ₐ[JetRingLoc F e 0]
   MvPolynomial (Fin d × ℕ) (JetRingLoc F e 0)` and `isDomain_arcRing_of_isDomain`.
-/

@[expose] public noncomputable section

namespace ExoticS4.SmoothJetBundleHensel

open scoped BigOperators
open MvPolynomial

/-! ### Section 1: Multivariate Jacobian Matrix, Chain Rule, and First-Order Taylor Expansion -/

section JacobianAndTaylor

variable {R : Type*} [CommRing R]

/-- The `m × n` Jacobian matrix of a polynomial system `F : Fin m → MvPolynomial (Fin n) R`,
with `(i, j)`-entry `∂F_i / ∂X_j`. -/
def jacobianMatrix {m n : ℕ} (F : Fin m → MvPolynomial (Fin n) R) :
    Matrix (Fin m) (Fin n) (MvPolynomial (Fin n) R) :=
  Matrix.of fun i j => MvPolynomial.pderiv j (F i)

/-- Evaluation of a polynomial system `F : Fin m → MvPolynomial (Fin n) R` at a point
`a : Fin n → S` over an `R`-algebra `S`. -/
def evalSystem {m n : ℕ} {S : Type*} [CommRing S] [Algebra R S]
    (F : Fin m → MvPolynomial (Fin n) R) (a : Fin n → S) : Fin m → S :=
  fun i => MvPolynomial.aeval a (F i)

/-- Evaluation of the Jacobian matrix of `F` at a point `a : Fin n → S` over an `R`-algebra `S`. -/
def evalJacobian {m n : ℕ} {S : Type*} [CommRing S] [Algebra R S]
    (F : Fin m → MvPolynomial (Fin n) R) (a : Fin n → S) : Matrix (Fin m) (Fin n) S :=
  (jacobianMatrix F).map (MvPolynomial.aeval a)

@[simp]
theorem jacobianMatrix_apply {m n : ℕ} (F : Fin m → MvPolynomial (Fin n) R)
    (i : Fin m) (j : Fin n) :
    jacobianMatrix F i j = MvPolynomial.pderiv j (F i) :=
  rfl

@[simp]
theorem evalSystem_apply {m n : ℕ} {S : Type*} [CommRing S] [Algebra R S]
    (F : Fin m → MvPolynomial (Fin n) R) (a : Fin n → S) (i : Fin m) :
    evalSystem F a i = MvPolynomial.aeval a (F i) :=
  rfl

@[simp]
theorem evalJacobian_apply {m n : ℕ} {S : Type*} [CommRing S] [Algebra R S]
    (F : Fin m → MvPolynomial (Fin n) R) (a : Fin n → S) (i : Fin m) (j : Fin n) :
    evalJacobian F a i j = MvPolynomial.aeval a (MvPolynomial.pderiv j (F i)) :=
  rfl

@[simp]
theorem jacobianMatrix_zero {m n : ℕ} :
    jacobianMatrix (0 : Fin m → MvPolynomial (Fin n) R) = 0 := by
  ext i j
  simp [jacobianMatrix]

theorem jacobianMatrix_add {m n : ℕ} (F G : Fin m → MvPolynomial (Fin n) R) :
    jacobianMatrix (F + G) = jacobianMatrix F + jacobianMatrix G := by
  ext i j
  simp [jacobianMatrix]

theorem jacobianMatrix_neg {m n : ℕ} (F : Fin m → MvPolynomial (Fin n) R) :
    jacobianMatrix (-F) = -jacobianMatrix F := by
  ext i j
  simp [jacobianMatrix]

theorem jacobianMatrix_sub {m n : ℕ} (F G : Fin m → MvPolynomial (Fin n) R) :
    jacobianMatrix (F - G) = jacobianMatrix F - jacobianMatrix G := by
  ext i j
  simp [jacobianMatrix]

theorem jacobianMatrix_smul {m n : ℕ} (r : R) (F : Fin m → MvPolynomial (Fin n) R) :
    jacobianMatrix (r • F) = r • jacobianMatrix F := by
  ext i j
  simp [jacobianMatrix]

@[simp]
theorem jacobianMatrix_C {m n : ℕ} (c : Fin m → R) :
    jacobianMatrix (fun i => MvPolynomial.C (c i) : Fin m → MvPolynomial (Fin n) R) = 0 := by
  ext i j
  simp [jacobianMatrix]

@[simp]
theorem jacobianMatrix_X {n : ℕ} :
    jacobianMatrix (fun i : Fin n => (MvPolynomial.X i : MvPolynomial (Fin n) R)) = 1 := by
  ext i j
  by_cases h : i = j
  · subst h
    simp [jacobianMatrix]
  · simp [jacobianMatrix, h]

theorem evalSystem_comp {m n : ℕ} {S T : Type*} [CommRing S] [CommRing T]
    [Algebra R S] [Algebra R T] (φ : S →ₐ[R] T)
    (F : Fin m → MvPolynomial (Fin n) R) (a : Fin n → S) :
    evalSystem F (φ ∘ a) = φ ∘ evalSystem F a := by
  ext i
  exact (MvPolynomial.comp_aeval_apply a φ (F i)).symm

theorem evalJacobian_comp {m n : ℕ} {S T : Type*} [CommRing S] [CommRing T]
    [Algebra R S] [Algebra R T] (φ : S →ₐ[R] T)
    (F : Fin m → MvPolynomial (Fin n) R) (a : Fin n → S) :
    evalJacobian F (φ ∘ a) = (evalJacobian F a).map φ := by
  ext i j
  exact (MvPolynomial.comp_aeval_apply a φ (MvPolynomial.pderiv j (F i))).symm

theorem evalJacobian_add {m n : ℕ} {S : Type*} [CommRing S] [Algebra R S]
    (F G : Fin m → MvPolynomial (Fin n) R) (a : Fin n → S) :
    evalJacobian (F + G) a = evalJacobian F a + evalJacobian G a := by
  ext i j
  simp [evalJacobian]

theorem evalJacobian_sub {m n : ℕ} {S : Type*} [CommRing S] [Algebra R S]
    (F G : Fin m → MvPolynomial (Fin n) R) (a : Fin n → S) :
    evalJacobian (F - G) a = evalJacobian F a - evalJacobian G a := by
  ext i j
  simp [evalJacobian]

/-- Multivariate chain rule for `MvPolynomial.pderiv` and polynomial substitution
`MvPolynomial.aeval`: `∂_j (p(g_1, ..., g_k)) = ∑ l, (∂_l p)(g_1, ..., g_k) * ∂_j (g_l)`. -/
theorem pderiv_aeval {k n : ℕ} (g : Fin k → MvPolynomial (Fin n) R)
    (p : MvPolynomial (Fin k) R) (j : Fin n) :
    MvPolynomial.pderiv j (MvPolynomial.aeval g p) =
      ∑ l : Fin k,
        MvPolynomial.aeval g (MvPolynomial.pderiv l p) * MvPolynomial.pderiv j (g l) := by
  induction p using MvPolynomial.induction_on with
  | C r =>
    simp
  | add p q hp hq =>
    simp only [map_add, hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p l hp =>
    simp only [map_mul, MvPolynomial.aeval_X, MvPolynomial.pderiv_mul, hp, Finset.sum_mul]
    have hX : ∀ t : Fin k,
        MvPolynomial.aeval g (p * MvPolynomial.pderiv t (MvPolynomial.X l)) *
          MvPolynomial.pderiv j (g t) =
        if t = l then MvPolynomial.aeval g p * MvPolynomial.pderiv j (g l) else 0 := by
      intro t
      by_cases ht : t = l
      · subst ht
        simp
      · simp [MvPolynomial.pderiv_X_of_ne (Ne.symm ht), ht]
    calc
      (∑ t : Fin k,
          MvPolynomial.aeval g (MvPolynomial.pderiv t p) * MvPolynomial.pderiv j (g t) * g l) +
        MvPolynomial.aeval g p * MvPolynomial.pderiv j (g l)
          = (∑ t : Fin k,
              MvPolynomial.aeval g (MvPolynomial.pderiv t p) * g l *
                MvPolynomial.pderiv j (g t)) +
            ∑ t : Fin k,
              (if t = l then MvPolynomial.aeval g p * MvPolynomial.pderiv j (g l) else 0) := by
            congr 1
            · apply Finset.sum_congr rfl
              intro t _
              ring
            · simp
      _ = ∑ t : Fin k,
            (MvPolynomial.aeval g (MvPolynomial.pderiv t p) * g l * MvPolynomial.pderiv j (g t) +
              MvPolynomial.aeval g (p * MvPolynomial.pderiv t (MvPolynomial.X l)) *
                MvPolynomial.pderiv j (g t)) := by
            rw [← Finset.sum_add_distrib]
            apply Finset.sum_congr rfl
            intro t _
            rw [hX t]
      _ = ∑ t : Fin k,
            (MvPolynomial.aeval g (MvPolynomial.pderiv t p) * g l +
              MvPolynomial.aeval g (p * MvPolynomial.pderiv t (MvPolynomial.X l))) *
              MvPolynomial.pderiv j (g t) := by
            apply Finset.sum_congr rfl
            intro t _
            ring
      _ = ∑ t : Fin k,
            MvPolynomial.aeval g
              (MvPolynomial.pderiv t p * MvPolynomial.X l +
                p * MvPolynomial.pderiv t (MvPolynomial.X l)) *
              MvPolynomial.pderiv j (g t) := by
            apply Finset.sum_congr rfl
            intro t _
            rw [map_add, map_mul, map_mul, MvPolynomial.aeval_X]

/-- Matrix chain rule for `jacobianMatrix` under polynomial composition `F ∘ g`. -/
theorem jacobianMatrix_comp {m k n : ℕ}
    (F : Fin m → MvPolynomial (Fin k) R) (g : Fin k → MvPolynomial (Fin n) R) :
    jacobianMatrix (fun i => MvPolynomial.aeval g (F i)) =
      (jacobianMatrix F).map (MvPolynomial.aeval g) * jacobianMatrix g := by
  ext i j
  simp [jacobianMatrix, Matrix.mul_apply, pderiv_aeval]

/-- Chain rule for evaluated Jacobian matrices `J(F ∘ g)(a) = J(F)(g(a)) * J(g)(a)`. -/
theorem evalJacobian_comp_poly {m k n : ℕ} {S : Type*} [CommRing S] [Algebra R S]
    (F : Fin m → MvPolynomial (Fin k) R) (g : Fin k → MvPolynomial (Fin n) R)
    (a : Fin n → S) :
    evalJacobian (fun i => MvPolynomial.aeval g (F i)) a =
      evalJacobian F (evalSystem g a) * evalJacobian g a := by
  ext i j
  simp only [evalJacobian, Matrix.map_apply, jacobianMatrix_comp, Matrix.mul_apply,
    map_sum, map_mul, jacobianMatrix_apply]
  apply Finset.sum_congr rfl
  intro l _
  congr 1
  exact MvPolynomial.comp_aeval_apply g (MvPolynomial.aeval a) (MvPolynomial.pderiv l (F i))

/-- The increment ideal `(H_0, ..., H_{n-1})` inside `MvPolynomial (Fin n ⊕ Fin n) R`, where
`Sum.inl j` are the base variables `X_j` and `Sum.inr j` are the increment variables `H_j`. -/
def incrementIdeal (R : Type*) [CommRing R] (n : ℕ) :
    Ideal (MvPolynomial (Fin n ⊕ Fin n) R) :=
  Ideal.span
    (Set.range fun j : Fin n => (MvPolynomial.X (Sum.inr j) : MvPolynomial (Fin n ⊕ Fin n) R))

theorem X_inr_mem_incrementIdeal {n : ℕ} (j : Fin n) :
    (MvPolynomial.X (Sum.inr j) : MvPolynomial (Fin n ⊕ Fin n) R) ∈ incrementIdeal R n :=
  Ideal.subset_span ⟨j, rfl⟩

/-- **Universal polynomial Taylor identity**: in `MvPolynomial (Fin n ⊕ Fin n) R`,
`p(X + H) - p(X) - ∑ j, (∂_j p)(X) * H_j` lies in the square of the increment ideal `(H)^2`. -/
theorem mvPoly_taylor_in_mvPoly {n : ℕ} (p : MvPolynomial (Fin n) R) :
    MvPolynomial.aeval
        (fun j : Fin n =>
          (MvPolynomial.X (Sum.inl j) : MvPolynomial (Fin n ⊕ Fin n) R) +
            MvPolynomial.X (Sum.inr j)) p -
      MvPolynomial.rename Sum.inl p -
      ∑ j : Fin n,
        MvPolynomial.rename Sum.inl (MvPolynomial.pderiv j p) *
          MvPolynomial.X (Sum.inr j) ∈
      incrementIdeal R n ^ 2 := by
  set I := incrementIdeal R n
  set φ : MvPolynomial (Fin n) R →ₐ[R] MvPolynomial (Fin n ⊕ Fin n) R :=
    MvPolynomial.aeval (fun j => MvPolynomial.X (Sum.inl j) + MvPolynomial.X (Sum.inr j))
  set ι : MvPolynomial (Fin n) R →ₐ[R] MvPolynomial (Fin n ⊕ Fin n) R :=
    MvPolynomial.rename Sum.inl
  change φ p - ι p - ∑ j : Fin n, ι (MvPolynomial.pderiv j p) * MvPolynomial.X (Sum.inr j) ∈ I ^ 2
  induction p using MvPolynomial.induction_on with
  | C r =>
    simp [φ, ι]
  | add p q hp hq =>
    have hsum :
        φ (p + q) - ι (p + q) -
            ∑ j : Fin n, ι (MvPolynomial.pderiv j (p + q)) * MvPolynomial.X (Sum.inr j) =
          (φ p - ι p - ∑ j : Fin n, ι (MvPolynomial.pderiv j p) * MvPolynomial.X (Sum.inr j)) +
          (φ q - ι q - ∑ j : Fin n, ι (MvPolynomial.pderiv j q) * MvPolynomial.X (Sum.inr j)) := by
      simp only [map_add, add_mul, Finset.sum_add_distrib]
      ring
    rw [hsum]
    exact Ideal.add_mem _ hp hq
  | mul_X p k hp =>
    set r := φ p - ι p - ∑ j : Fin n, ι (MvPolynomial.pderiv j p) * MvPolynomial.X (Sum.inr j)
    have hφp :
        φ p =
          ι p + (∑ j : Fin n, ι (MvPolynomial.pderiv j p) * MvPolynomial.X (Sum.inr j)) + r := by
      simp only [r]
      ring
    have hlin :
        ∑ j : Fin n, ι (MvPolynomial.pderiv j (p * MvPolynomial.X k)) * MvPolynomial.X (Sum.inr j) =
          (∑ j : Fin n, ι (MvPolynomial.pderiv j p) * MvPolynomial.X (Sum.inr j)) *
            MvPolynomial.X (Sum.inl k) +
          ι p * MvPolynomial.X (Sum.inr k) := by
      have hterm : ∀ j : Fin n,
          ι (MvPolynomial.pderiv j (p * MvPolynomial.X k)) * MvPolynomial.X (Sum.inr j) =
            ι (MvPolynomial.pderiv j p) * MvPolynomial.X (Sum.inr j) * MvPolynomial.X (Sum.inl k) +
              if j = k then ι p * MvPolynomial.X (Sum.inr k) else 0 := by
        intro j
        rw [MvPolynomial.pderiv_mul]
        by_cases hj : j = k
        · subst hj
          simp only [MvPolynomial.pderiv_X_self, mul_one, map_add, map_mul, ι,
            MvPolynomial.rename_X, ↓reduceIte]
          ring
        · simp only [MvPolynomial.pderiv_X_of_ne (Ne.symm hj), mul_zero, add_zero, map_mul, ι,
            MvPolynomial.rename_X, hj, ↓reduceIte]
          ring
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
        Finset.sum_mul]
    have hdecomp :
        φ (p * MvPolynomial.X k) - ι (p * MvPolynomial.X k) -
            ∑ j : Fin n,
              ι (MvPolynomial.pderiv j (p * MvPolynomial.X k)) * MvPolynomial.X (Sum.inr j) =
          (∑ j : Fin n,
              ι (MvPolynomial.pderiv j p) *
                (MvPolynomial.X (Sum.inr j) * MvPolynomial.X (Sum.inr k))) +
            r * (MvPolynomial.X (Sum.inl k) + MvPolynomial.X (Sum.inr k)) := by
      rw [hlin, map_mul, map_mul]
      have hφX : φ (MvPolynomial.X k) = MvPolynomial.X (Sum.inl k) + MvPolynomial.X (Sum.inr k) :=
        MvPolynomial.aeval_X _ k
      have hιX : ι (MvPolynomial.X k) = MvPolynomial.X (Sum.inl k) :=
        MvPolynomial.rename_X _ k
      rw [hφX, hιX, hφp]
      have hsum_mul :
          (∑ j : Fin n, ι (MvPolynomial.pderiv j p) * MvPolynomial.X (Sum.inr j)) *
              MvPolynomial.X (Sum.inr k) =
            ∑ j : Fin n,
              ι (MvPolynomial.pderiv j p) *
                (MvPolynomial.X (Sum.inr j) * MvPolynomial.X (Sum.inr k)) := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro j _
        ring
      rw [← hsum_mul]
      ring
    rw [hdecomp]
    apply Ideal.add_mem
    · apply Ideal.sum_mem
      intro j _
      rw [sq]
      exact Ideal.mul_mem_left _ _
        (Ideal.mul_mem_mul (X_inr_mem_incrementIdeal j) (X_inr_mem_incrementIdeal k))
    · exact Ideal.mul_mem_right _ _ hp

/-- **First-order multivariate Taylor expansion modulo `I ^ 2`**: for any ideal `I` of an
`R`-algebra `S` and increment `h : Fin n → S` with `∀ j, h j ∈ I`,
`p(a + h) - p(a) - ∑ j, (∂_j p)(a) * h_j ∈ I ^ 2`. -/
theorem mvPoly_taylor_mod_ideal_sq {n : ℕ} {S : Type*} [CommRing S] [Algebra R S]
    (I : Ideal S) (p : MvPolynomial (Fin n) R) (a h : Fin n → S) (hh : ∀ j, h j ∈ I) :
    MvPolynomial.aeval (a + h) p - MvPolynomial.aeval a p -
      ∑ j : Fin n, MvPolynomial.aeval a (MvPolynomial.pderiv j p) * h j ∈ I ^ 2 := by
  let ψ : MvPolynomial (Fin n ⊕ Fin n) R →ₐ[R] S :=
    MvPolynomial.aeval (Sum.elim a h)
  have hmap : Ideal.map ψ.toRingHom (incrementIdeal R n) ≤ I := by
    rw [incrementIdeal, Ideal.map_span]
    rw [Ideal.span_le]
    rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
    simpa [ψ] using hh j
  have hmap2 : Ideal.map ψ.toRingHom (incrementIdeal R n ^ 2) ≤ I ^ 2 := by
    rw [Ideal.map_pow]
    exact Ideal.pow_right_mono hmap 2
  have hmem := hmap2 (Ideal.mem_map_of_mem ψ.toRingHom (mvPoly_taylor_in_mvPoly p))
  have hcomp1 :
      ψ (MvPolynomial.aeval
          (fun j : Fin n =>
            (MvPolynomial.X (Sum.inl j) : MvPolynomial (Fin n ⊕ Fin n) R) +
              MvPolynomial.X (Sum.inr j)) p) =
        MvPolynomial.aeval (a + h) p := by
    rw [MvPolynomial.comp_aeval_apply]
    congr 1
    ext j
    simp [ψ]
  have hcomp2 : ∀ q : MvPolynomial (Fin n) R,
      ψ (MvPolynomial.rename Sum.inl q) = MvPolynomial.aeval a q := by
    intro q
    simp [ψ, MvPolynomial.aeval_rename]
  have heq :
      ψ (MvPolynomial.aeval
            (fun j : Fin n =>
              (MvPolynomial.X (Sum.inl j) : MvPolynomial (Fin n ⊕ Fin n) R) +
                MvPolynomial.X (Sum.inr j)) p -
          MvPolynomial.rename Sum.inl p -
          ∑ j : Fin n,
            MvPolynomial.rename Sum.inl (MvPolynomial.pderiv j p) *
              MvPolynomial.X (Sum.inr j)) =
        MvPolynomial.aeval (a + h) p - MvPolynomial.aeval a p -
          ∑ j : Fin n, MvPolynomial.aeval a (MvPolynomial.pderiv j p) * h j := by
    simp only [map_sub, map_sum, map_mul, hcomp1, hcomp2]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    simp [ψ]
  rwa [← heq]

/-- Vectorized first-order Taylor expansion modulo `I ^ 2` for a polynomial system `F`. -/
theorem evalSystem_taylor_mod_ideal_sq {m n : ℕ} {S : Type*} [CommRing S] [Algebra R S]
    (I : Ideal S) (F : Fin m → MvPolynomial (Fin n) R) (a h : Fin n → S) (hh : ∀ j, h j ∈ I)
    (i : Fin m) :
    evalSystem F (a + h) i - evalSystem F a i - (evalJacobian F a).mulVec h i ∈ I ^ 2 := by
  simpa [evalSystem, evalJacobian, Matrix.mulVec, dotProduct] using
    mvPoly_taylor_mod_ideal_sq I (F i) a h hh

/-- If `a' - a ∈ I`, then `p(a') - p(a) ∈ I` for every polynomial `p`. -/
theorem aeval_sub_mem_of_sub_mem {n : ℕ} {S : Type*} [CommRing S] [Algebra R S]
    (I : Ideal S) (p : MvPolynomial (Fin n) R) {a a' : Fin n → S} (ha : ∀ j, a' j - a j ∈ I) :
    MvPolynomial.aeval a' p - MvPolynomial.aeval a p ∈ I := by
  have h1 := mvPoly_taylor_mod_ideal_sq I p a (a' - a) ha
  have hle : I ^ 2 ≤ I := by
    rw [sq]
    exact Ideal.mul_le_left
  have h2 : MvPolynomial.aeval (a + (a' - a)) p - MvPolynomial.aeval a p -
      ∑ j : Fin n, MvPolynomial.aeval a (MvPolynomial.pderiv j p) * (a' j - a j) ∈ I :=
    hle h1
  have hsum : ∑ j : Fin n, MvPolynomial.aeval a (MvPolynomial.pderiv j p) * (a' j - a j) ∈ I :=
    Ideal.sum_mem _ fun j _ => Ideal.mul_mem_left _ _ (ha j)
  have hadd := Ideal.add_mem _ h2 hsum
  have ha' : a + (a' - a) = a' := by ext j; simp
  rw [ha', sub_add_cancel] at hadd
  exact hadd

/-- If `a' - a ∈ I`, then `evalSystem F a' - evalSystem F a ∈ I`. -/
theorem evalSystem_sub_mem_of_sub_mem {m n : ℕ} {S : Type*} [CommRing S] [Algebra R S]
    (I : Ideal S) (F : Fin m → MvPolynomial (Fin n) R) {a a' : Fin n → S}
    (ha : ∀ j, a' j - a j ∈ I) (i : Fin m) :
    evalSystem F a' i - evalSystem F a i ∈ I :=
  aeval_sub_mem_of_sub_mem I (F i) ha

/-- If `a' - a ∈ I`, then every entry of `evalJacobian F a' - evalJacobian F a` lies in `I`. -/
theorem evalJacobian_sub_mem_of_sub_mem {m n : ℕ} {S : Type*} [CommRing S] [Algebra R S]
    (I : Ideal S) (F : Fin m → MvPolynomial (Fin n) R) {a a' : Fin n → S}
    (ha : ∀ j, a' j - a j ∈ I) (i : Fin m) (j : Fin n) :
    evalJacobian F a' i j - evalJacobian F a i j ∈ I :=
  aeval_sub_mem_of_sub_mem I (MvPolynomial.pderiv j (F i)) ha

/-- Characterization of a square-zero ideal `I ^ 2 = ⊥` in terms of pairwise products. -/
theorem ideal_sq_eq_bot_iff {S : Type*} [CommRing S] (I : Ideal S) :
    I ^ 2 = ⊥ ↔ ∀ x ∈ I, ∀ y ∈ I, x * y = 0 := by
  rw [← le_bot_iff, sq, Ideal.mul_le]
  simp only [Ideal.mem_bot]

/-- **Exact first-order multivariate Taylor expansion modulo a square-zero ideal `I ^ 2 = ⊥`**:
for `∀ j, h j ∈ I`, `p(a + h) = p(a) + ∑ j, (∂_j p)(a) * h_j`. -/
theorem mvPoly_taylor_mod_sq {n : ℕ} {S : Type*} [CommRing S] [Algebra R S]
    (I : Ideal S) (hI : I ^ 2 = ⊥) (p : MvPolynomial (Fin n) R) (a h : Fin n → S)
    (hh : ∀ j, h j ∈ I) :
    MvPolynomial.aeval (a + h) p =
      MvPolynomial.aeval a p +
        ∑ j : Fin n, MvPolynomial.aeval a (MvPolynomial.pderiv j p) * h j := by
  have hmem := mvPoly_taylor_mod_ideal_sq I p a h hh
  rw [hI, Ideal.mem_bot] at hmem
  exact eq_of_sub_eq_zero (by linear_combination hmem)

/-- Pairwise-product formulation of exact first-order Taylor expansion modulo a square-zero
ideal. -/
theorem mvPoly_taylor_mod_sq_of_mul_eq_zero {n : ℕ} {S : Type*} [CommRing S] [Algebra R S]
    (I : Ideal S) (hI : ∀ x ∈ I, ∀ y ∈ I, x * y = 0) (p : MvPolynomial (Fin n) R)
    (a h : Fin n → S) (hh : ∀ j, h j ∈ I) :
    MvPolynomial.aeval (a + h) p =
      MvPolynomial.aeval a p +
        ∑ j : Fin n, MvPolynomial.aeval a (MvPolynomial.pderiv j p) * h j :=
  mvPoly_taylor_mod_sq I ((ideal_sq_eq_bot_iff I).2 hI) p a h hh

/-- Vectorized exact Taylor expansion for a polynomial system modulo a square-zero ideal. -/
theorem evalSystem_taylor_mod_sq {m n : ℕ} {S : Type*} [CommRing S] [Algebra R S]
    (I : Ideal S) (hI : I ^ 2 = ⊥) (F : Fin m → MvPolynomial (Fin n) R)
    (a h : Fin n → S) (hh : ∀ j, h j ∈ I) :
    evalSystem F (a + h) = evalSystem F a + (evalJacobian F a).mulVec h := by
  ext i
  simpa [evalSystem, evalJacobian, Matrix.mulVec, dotProduct] using
    mvPoly_taylor_mod_sq I hI (F i) a h hh

/-- Exact first-order Taylor expansion in the quotient ring `S ⧸ I ^ 2`. -/
theorem mvPoly_taylor_quotient_sq {n : ℕ} {S : Type*} [CommRing S] [Algebra R S]
    (I : Ideal S) (p : MvPolynomial (Fin n) R) (a h : Fin n → S) (hh : ∀ j, h j ∈ I) :
    MvPolynomial.aeval (Ideal.Quotient.mk (I ^ 2) ∘ (a + h)) p =
      MvPolynomial.aeval (Ideal.Quotient.mk (I ^ 2) ∘ a) p +
        ∑ j : Fin n,
          MvPolynomial.aeval (Ideal.Quotient.mk (I ^ 2) ∘ a) (MvPolynomial.pderiv j p) *
            Ideal.Quotient.mk (I ^ 2) (h j) := by
  let q : S →ₐ[R] S ⧸ I ^ 2 := Ideal.Quotient.mkₐ R (I ^ 2)
  have hmem := mvPoly_taylor_mod_ideal_sq I p a h hh
  have hzero : q (MvPolynomial.aeval (a + h) p - MvPolynomial.aeval a p -
      ∑ j : Fin n, MvPolynomial.aeval a (MvPolynomial.pderiv j p) * h j) = 0 :=
    (Ideal.Quotient.eq_zero_iff_mem).2 hmem
  have hcomp : ∀ (b : Fin n → S) (f : MvPolynomial (Fin n) R),
      q (MvPolynomial.aeval b f) = MvPolynomial.aeval (Ideal.Quotient.mk (I ^ 2) ∘ b) f := by
    intro b f
    exact MvPolynomial.comp_aeval_apply b q f
  simp only [map_sub, map_sum, map_mul, hcomp] at hzero
  have hq : ∀ s : S, q s = Ideal.Quotient.mk (I ^ 2) s := fun _ => rfl
  simp only [hq] at hzero
  exact eq_of_sub_eq_zero (by linear_combination hzero)

/-- Exact first-order Taylor expansion in the trivial square-zero extension `TrivSqZeroExt S M`
for any `S`-module `M`. -/
theorem mvPoly_aeval_trivSqZeroExt {n : ℕ} {S M : Type*} [CommRing S] [Algebra R S]
    [AddCommGroup M] [Module S M] [Module Sᵐᵒᵖ M] [IsCentralScalar S M]
    [Module R M] [IsScalarTower R S M]
    (p : MvPolynomial (Fin n) R) (a : Fin n → S) (h : Fin n → M) :
    MvPolynomial.aeval (fun j => TrivSqZeroExt.inl (a j) + TrivSqZeroExt.inr (h j)) p =
      TrivSqZeroExt.inl (MvPolynomial.aeval a p) +
        TrivSqZeroExt.inr
          (∑ j : Fin n, MvPolynomial.aeval a (MvPolynomial.pderiv j p) • h j) := by
  let I : Ideal (TrivSqZeroExt S M) := RingHom.ker (TrivSqZeroExt.fstHom R S M).toRingHom
  have hI : I ^ 2 = ⊥ := by
    rw [ideal_sq_eq_bot_iff]
    intro x hx y hy
    have hxf : x.fst = 0 := hx
    have hyf : y.fst = 0 := hy
    ext
    · simp [hxf, hyf]
    · simp [hxf, hyf]
  have hh : ∀ j, (TrivSqZeroExt.inr (h j) : TrivSqZeroExt S M) ∈ I := by
    intro j
    change (TrivSqZeroExt.inr (h j) : TrivSqZeroExt S M).fst = 0
    simp
  have htaylor := mvPoly_taylor_mod_sq I hI p
    (fun j => TrivSqZeroExt.inl (a j)) (fun j => TrivSqZeroExt.inr (h j)) hh
  have hinl : ∀ q : MvPolynomial (Fin n) R,
      MvPolynomial.aeval (fun j => (TrivSqZeroExt.inl (a j) : TrivSqZeroExt S M)) q =
        TrivSqZeroExt.inl (MvPolynomial.aeval a q) := by
    intro q
    exact (MvPolynomial.comp_aeval_apply a (TrivSqZeroExt.inlAlgHom R S M) q).symm
  have hadd : (fun j => (TrivSqZeroExt.inl (a j) : TrivSqZeroExt S M)) +
      (fun j => TrivSqZeroExt.inr (h j)) =
      fun j => TrivSqZeroExt.inl (a j) + TrivSqZeroExt.inr (h j) := rfl
  rw [hadd, hinl p] at htaylor
  rw [htaylor]
  congr 1
  rw [show TrivSqZeroExt.inr (∑ j : Fin n, MvPolynomial.aeval a (MvPolynomial.pderiv j p) • h j) =
      ∑ j : Fin n, TrivSqZeroExt.inr (MvPolynomial.aeval a (MvPolynomial.pderiv j p) • h j) from
    map_sum (TrivSqZeroExt.inrHom S M) _ _]
  apply Finset.sum_congr rfl
  intro j _
  rw [hinl (MvPolynomial.pderiv j p)]
  simp [TrivSqZeroExt.inl_mul_inr]

/-- Characterization of `TrivSqZeroExt S M`-valued points of `V(F)` as pairs `(a, h)` where
`a ∈ V(F)(S)` and `h` lies in the kernel of `evalJacobian F a` (the Zariski tangent space). -/
theorem trivSqZeroExt_sol_iff {m n : ℕ} {S M : Type*} [CommRing S] [Algebra R S]
    [AddCommGroup M] [Module S M] [Module Sᵐᵒᵖ M] [IsCentralScalar S M]
    [Module R M] [IsScalarTower R S M]
    (F : Fin m → MvPolynomial (Fin n) R) (a : Fin n → S) (h : Fin n → M) :
    (∀ i, MvPolynomial.aeval
        (fun j => TrivSqZeroExt.inl (a j) + TrivSqZeroExt.inr (h j)) (F i) = 0) ↔
      (∀ i, evalSystem F a i = 0) ∧
        (∀ i, ∑ j : Fin n, evalJacobian F a i j • h j = 0) := by
  constructor
  · intro hsol
    refine ⟨fun i => ?_, fun i => ?_⟩
    · have hi := hsol i
      rw [mvPoly_aeval_trivSqZeroExt] at hi
      have := congrArg TrivSqZeroExt.fst hi
      simpa [evalSystem] using this
    · have hi := hsol i
      rw [mvPoly_aeval_trivSqZeroExt] at hi
      have := congrArg TrivSqZeroExt.snd hi
      simpa [evalJacobian] using this
  · rintro ⟨ha, htan⟩ i
    rw [mvPoly_aeval_trivSqZeroExt]
    have ha_i : MvPolynomial.aeval a (F i) = 0 := ha i
    have htan_i : ∑ j : Fin n, MvPolynomial.aeval a (MvPolynomial.pderiv j (F i)) • h j = 0 :=
      htan i
    rw [ha_i, htan_i]
    simp

/-! #### Coordinate Splittings and Jacobian Block Decomposition -/

/-- Canonical coordinate splitting `Fin m ⊕ Fin (n - m) ≃ Fin n` placing the first `m` coordinates
as dependent coordinates and the remaining `n - m` coordinates as free coordinates. -/
def leadingSplit {m n : ℕ} (hmn : m ≤ n) : Fin m ⊕ Fin (n - m) ≃ Fin n :=
  finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hmn))

/-- The `m × m` dependent Jacobian submatrix associated to a coordinate splitting
`e : Fin m ⊕ Fin d ≃ Fin n`. -/
def splitJacobianDep {m n d : ℕ} (F : Fin m → MvPolynomial (Fin n) R)
    (e : Fin m ⊕ Fin d ≃ Fin n) : Matrix (Fin m) (Fin m) (MvPolynomial (Fin n) R) :=
  Matrix.of fun i i' => MvPolynomial.pderiv (e (Sum.inl i')) (F i)

/-- The `m × d` free-coordinate Jacobian submatrix associated to a coordinate splitting
`e : Fin m ⊕ Fin d ≃ Fin n`. -/
def splitJacobianFree {m n d : ℕ} (F : Fin m → MvPolynomial (Fin n) R)
    (e : Fin m ⊕ Fin d ≃ Fin n) : Matrix (Fin m) (Fin d) (MvPolynomial (Fin n) R) :=
  Matrix.of fun i l => MvPolynomial.pderiv (e (Sum.inr l)) (F i)

/-- The `m × m` Jacobian minor determinant `det (∂F_i / ∂X_{e(inl i')})`. -/
def jacobianMinor {m n d : ℕ} (F : Fin m → MvPolynomial (Fin n) R)
    (e : Fin m ⊕ Fin d ≃ Fin n) : MvPolynomial (Fin n) R :=
  (splitJacobianDep F e).det

/-- Evaluation of the dependent `m × m` Jacobian submatrix at `a : Fin n → S`. -/
def evalJacobianDep {m n d : ℕ} {S : Type*} [CommRing S] [Algebra R S]
    (F : Fin m → MvPolynomial (Fin n) R) (e : Fin m ⊕ Fin d ≃ Fin n) (a : Fin n → S) :
    Matrix (Fin m) (Fin m) S :=
  (splitJacobianDep F e).map (MvPolynomial.aeval a)

/-- Evaluation of the free `m × d` Jacobian submatrix at `a : Fin n → S`. -/
def evalJacobianFree {m n d : ℕ} {S : Type*} [CommRing S] [Algebra R S]
    (F : Fin m → MvPolynomial (Fin n) R) (e : Fin m ⊕ Fin d ≃ Fin n) (a : Fin n → S) :
    Matrix (Fin m) (Fin d) S :=
  (splitJacobianFree F e).map (MvPolynomial.aeval a)

@[simp]
theorem evalJacobianDep_apply {m n d : ℕ} {S : Type*} [CommRing S] [Algebra R S]
    (F : Fin m → MvPolynomial (Fin n) R) (e : Fin m ⊕ Fin d ≃ Fin n) (a : Fin n → S)
    (i i' : Fin m) :
    evalJacobianDep F e a i i' = evalJacobian F a i (e (Sum.inl i')) :=
  rfl

@[simp]
theorem evalJacobianFree_apply {m n d : ℕ} {S : Type*} [CommRing S] [Algebra R S]
    (F : Fin m → MvPolynomial (Fin n) R) (e : Fin m ⊕ Fin d ≃ Fin n) (a : Fin n → S)
    (i : Fin m) (l : Fin d) :
    evalJacobianFree F e a i l = evalJacobian F a i (e (Sum.inr l)) :=
  rfl

theorem evalJacobianDep_det {m n d : ℕ} {S : Type*} [CommRing S] [Algebra R S]
    (F : Fin m → MvPolynomial (Fin n) R) (e : Fin m ⊕ Fin d ≃ Fin n) (a : Fin n → S) :
    (evalJacobianDep F e a).det = MvPolynomial.aeval a (jacobianMinor F e) := by
  simpa [evalJacobianDep, jacobianMinor] using
    ((MvPolynomial.aeval a).toRingHom.map_det (splitJacobianDep F e)).symm

/-- Block decomposition of `evalJacobian F a *ᵥ h` along a coordinate split
`e : Fin m ⊕ Fin d ≃ Fin n`. -/
theorem evalJacobian_mulVec_split {m n d : ℕ} {S : Type*} [CommRing S] [Algebra R S]
    (F : Fin m → MvPolynomial (Fin n) R) (e : Fin m ⊕ Fin d ≃ Fin n)
    (a h : Fin n → S) (i : Fin m) :
    (evalJacobian F a).mulVec h i =
      (evalJacobianDep F e a).mulVec (fun i' => h (e (Sum.inl i'))) i +
        (evalJacobianFree F e a).mulVec (fun l => h (e (Sum.inr l))) i := by
  simp only [Matrix.mulVec, dotProduct, evalJacobianDep_apply, evalJacobianFree_apply]
  rw [← Fintype.sum_equiv e (fun s => evalJacobian F a i (e s) * h (e s))
    (fun j => evalJacobian F a i j * h j) (fun _ => rfl)]
  rw [Fintype.sum_sum_type]

/-- Extension of an `m × m` matrix `B_dep` to an `n × m` matrix via a coordinate split `e`,
putting `B_dep` in the dependent rows and `0` in the free rows. -/
def liftDepMatrix {m n d : ℕ} {S : Type*} [Zero S] (e : Fin m ⊕ Fin d ≃ Fin n)
    (B_dep : Matrix (Fin m) (Fin m) S) : Matrix (Fin n) (Fin m) S :=
  Matrix.of fun j i =>
    match e.symm j with
    | Sum.inl i' => B_dep i' i
    | Sum.inr _ => 0

theorem evalJacobian_mul_liftDepMatrix {m n d : ℕ} {S : Type*} [CommRing S] [Algebra R S]
    (F : Fin m → MvPolynomial (Fin n) R) (e : Fin m ⊕ Fin d ≃ Fin n) (a : Fin n → S)
    (B_dep : Matrix (Fin m) (Fin m) S) :
    evalJacobian F a * liftDepMatrix e B_dep = evalJacobianDep F e a * B_dep := by
  ext i k
  simp only [Matrix.mul_apply]
  rw [← Fintype.sum_equiv e
    (fun s => evalJacobian F a i (e s) * liftDepMatrix e B_dep (e s) k)
    (fun j => evalJacobian F a i j * liftDepMatrix e B_dep j k) (fun _ => rfl)]
  rw [Fintype.sum_sum_type]
  simp [liftDepMatrix, evalJacobianDep_apply]

end JacobianAndTaylor

/-! ### Section 2: Multivariate Hensel Lifting (Square-Zero, Nilpotent, and Power Series) -/

section MultivariateHensel

variable {R : Type*} [CommRing R]

/-! #### 2.1 Square-Zero Multivariate Hensel Lifting -/

/-- Explicit multivariate Newton increment `h = -B *ᵥ F(a)`. -/
def newtonIncrement {m n : ℕ} {S : Type*} [CommRing S] [Algebra R S]
    (F : Fin m → MvPolynomial (Fin n) R) (a : Fin n → S) (B : Matrix (Fin n) (Fin m) S) :
    Fin n → S :=
  -(B.mulVec (evalSystem F a))

/-- One Newton update `a' = a - B *ᵥ F(a)`. -/
def newtonUpdate {m n : ℕ} {S : Type*} [CommRing S] [Algebra R S]
    (F : Fin m → MvPolynomial (Fin n) R) (a : Fin n → S) (B : Matrix (Fin n) (Fin m) S) :
    Fin n → S :=
  a + newtonIncrement F a B

theorem newtonIncrement_mem {m n : ℕ} {S : Type*} [CommRing S] [Algebra R S]
    (I : Ideal S) (F : Fin m → MvPolynomial (Fin n) R) (a : Fin n → S)
    (B : Matrix (Fin n) (Fin m) S) (ha : ∀ i, evalSystem F a i ∈ I) (j : Fin n) :
    newtonIncrement F a B j ∈ I := by
  simp only [newtonIncrement, Pi.neg_apply, Matrix.mulVec, dotProduct]
  exact I.neg_mem (Ideal.sum_mem _ fun i _ => Ideal.mul_mem_left _ _ (ha i))

/-- **Square-zero multivariate Hensel lifting (explicit Newton step)**: given a square-zero ideal
`I ^ 2 = ⊥`, an approximate zero `a` with `F(a) ∈ I`, and a right inverse `B` to
`evalJacobian F a`, the Newton update `a' = a - B *ᵥ F(a)` satisfies `a' - a ∈ I` and
`F(a') = 0`. -/
theorem hensel_lift_sq_zero_step {m n : ℕ} {S : Type*} [CommRing S] [Algebra R S]
    (I : Ideal S) (hI : I ^ 2 = ⊥) (F : Fin m → MvPolynomial (Fin n) R) (a : Fin n → S)
    (B : Matrix (Fin n) (Fin m) S) (ha : ∀ i, evalSystem F a i ∈ I)
    (hB : evalJacobian F a * B = 1) :
    (∀ j, newtonUpdate F a B j - a j ∈ I) ∧ (∀ i, evalSystem F (newtonUpdate F a B) i = 0) := by
  have hh : ∀ j, newtonIncrement F a B j ∈ I := newtonIncrement_mem I F a B ha
  refine ⟨fun j => ?_, fun i => ?_⟩
  · simpa [newtonUpdate] using hh j
  · have htaylor := evalSystem_taylor_mod_sq I hI F a (newtonIncrement F a B) hh
    have hi := congr_fun htaylor i
    rw [newtonUpdate, hi]
    simp only [Pi.add_apply, newtonIncrement, Matrix.mulVec_neg, Matrix.mulVec_mulVec, hB,
      Matrix.one_mulVec, Pi.neg_apply, add_neg_cancel]

/-- **Column-span uniqueness for square-zero Hensel lifting**: among lifts of the form
`a + B *ᵥ v` with `v ∈ I`, the Newton update is the unique exact zero of `F`. -/
theorem hensel_lift_sq_zero_unique_colSpan {m n : ℕ} {S : Type*} [CommRing S] [Algebra R S]
    (I : Ideal S) (hI : I ^ 2 = ⊥) (F : Fin m → MvPolynomial (Fin n) R) (a : Fin n → S)
    (B : Matrix (Fin n) (Fin m) S) (hB : evalJacobian F a * B = 1)
    {v : Fin m → S} (hv : ∀ i, v i ∈ I) (hsol : ∀ i, evalSystem F (a + B.mulVec v) i = 0) :
    v = -(evalSystem F a) ∧ a + B.mulVec v = newtonUpdate F a B := by
  have hBv : ∀ j, B.mulVec v j ∈ I := fun j => by
    rw [Matrix.mulVec, dotProduct]
    exact Ideal.sum_mem _ fun i _ => Ideal.mul_mem_left _ _ (hv i)
  have htaylor := evalSystem_taylor_mod_sq I hI F a (B.mulVec v) hBv
  have hv_eq : v = -(evalSystem F a) := by
    ext i
    have hi := congr_fun htaylor i
    rw [hsol i, Pi.add_apply, Matrix.mulVec_mulVec, hB, Matrix.one_mulVec] at hi
    exact eq_neg_of_add_eq_zero_right hi.symm
  refine ⟨hv_eq, ?_⟩
  rw [hv_eq, newtonUpdate, newtonIncrement, Matrix.mulVec_neg]

/-- **Square-zero multivariate Hensel lifting (existential + column-span uniqueness form)**. -/
theorem hensel_lift_sq_zero {m n : ℕ} {S : Type*} [CommRing S] [Algebra R S]
    (I : Ideal S) (hI : I ^ 2 = ⊥) (F : Fin m → MvPolynomial (Fin n) R) (a : Fin n → S)
    (B : Matrix (Fin n) (Fin m) S) (ha : ∀ i, evalSystem F a i ∈ I)
    (hB : evalJacobian F a * B = 1) :
    ∃ a' : Fin n → S,
      (∀ j, a' j - a j ∈ I) ∧
      (∀ i, evalSystem F a' i = 0) ∧
      (∃ v : Fin m → S, (∀ i, v i ∈ I) ∧ a' = a + B.mulVec v) ∧
      (∀ v : Fin m → S, (∀ i, v i ∈ I) → (∀ i, evalSystem F (a + B.mulVec v) i = 0) →
        a + B.mulVec v = a') := by
  refine ⟨newtonUpdate F a B, (hensel_lift_sq_zero_step I hI F a B ha hB).1,
    (hensel_lift_sq_zero_step I hI F a B ha hB).2, ?_, ?_⟩
  · refine ⟨-(evalSystem F a), fun i => I.neg_mem (ha i), ?_⟩
    simp [newtonUpdate, newtonIncrement, Matrix.mulVec_neg]
  · intro v hv hsol
    exact (hensel_lift_sq_zero_unique_colSpan I hI F a B hB hv hsol).2

/-- **Global uniqueness for square-zero Hensel lifting** when `evalJacobian F a` has a left
inverse `L` (in particular when `m = n` and `evalJacobian F a` is invertible). -/
theorem hensel_lift_sq_zero_unique {m n : ℕ} {S : Type*} [CommRing S] [Algebra R S]
    (I : Ideal S) (hI : I ^ 2 = ⊥) (F : Fin m → MvPolynomial (Fin n) R) (a : Fin n → S)
    (L : Matrix (Fin n) (Fin m) S) (hL : L * evalJacobian F a = 1)
    {a₁ a₂ : Fin n → S}
    (ha₁ : ∀ j, a₁ j - a j ∈ I) (ha₂ : ∀ j, a₂ j - a j ∈ I)
    (hsol₁ : ∀ i, evalSystem F a₁ i = 0) (hsol₂ : ∀ i, evalSystem F a₂ i = 0) :
    a₁ = a₂ := by
  have h1 := evalSystem_taylor_mod_sq I hI F a (a₁ - a) ha₁
  have h2 := evalSystem_taylor_mod_sq I hI F a (a₂ - a) ha₂
  have hadd₁ : a + (a₁ - a) = a₁ := by ext j; simp
  have hadd₂ : a + (a₂ - a) = a₂ := by ext j; simp
  rw [hadd₁] at h1
  rw [hadd₂] at h2
  have hJ : (evalJacobian F a).mulVec (a₁ - a₂) = 0 := by
    ext i
    have hi1 := congr_fun h1 i
    have hi2 := congr_fun h2 i
    rw [hsol₁ i, Pi.add_apply] at hi1
    rw [hsol₂ i, Pi.add_apply] at hi2
    have hdiff : (evalJacobian F a).mulVec (a₁ - a) i -
        (evalJacobian F a).mulVec (a₂ - a) i = 0 := by
      linear_combination hi2 - hi1
    have hsub : (a₁ - a) - (a₂ - a) = a₁ - a₂ := by
      ext j
      simp only [Pi.sub_apply]
      ring
    rw [← hsub, Matrix.mulVec_sub]
    exact hdiff
  have hmul := congrArg (L.mulVec) hJ
  rw [Matrix.mulVec_mulVec, hL, Matrix.one_mulVec, Matrix.mulVec_zero] at hmul
  ext j
  exact sub_eq_zero.1 (congr_fun hmul j)

/-- Existence and global uniqueness of a square-zero Hensel lift for a square system (`m = n`)
whose Jacobian determinant is a unit. -/
theorem hensel_lift_sq_zero_of_isUnit_det {n : ℕ} {S : Type*} [CommRing S] [Algebra R S]
    (I : Ideal S) (hI : I ^ 2 = ⊥) (F : Fin n → MvPolynomial (Fin n) R) (a : Fin n → S)
    (ha : ∀ i, evalSystem F a i ∈ I) (hdet : IsUnit (evalJacobian F a).det) :
    ∃! a' : Fin n → S, (∀ j, a' j - a j ∈ I) ∧ (∀ i, evalSystem F a' i = 0) := by
  obtain ⟨u, hu⟩ := hdet
  let B : Matrix (Fin n) (Fin n) S := ((u⁻¹ : Sˣ) : S) • (evalJacobian F a).adjugate
  have hJB : evalJacobian F a * B = 1 := by
    simp only [B, Matrix.mul_smul, Matrix.mul_adjugate, ← hu, smul_smul,
      Units.inv_mul, one_smul]
  have hBJ : B * evalJacobian F a = 1 := by
    simp only [B, Matrix.smul_mul, Matrix.adjugate_mul, ← hu, smul_smul,
      Units.inv_mul, one_smul]
  refine ⟨newtonUpdate F a B, hensel_lift_sq_zero_step I hI F a B ha hJB, ?_⟩
  rintro a' ⟨ha', hsol'⟩
  exact hensel_lift_sq_zero_unique I hI F a B hBJ ha'
    (hensel_lift_sq_zero_step I hI F a B ha hJB).1 hsol'
    (hensel_lift_sq_zero_step I hI F a B ha hJB).2

/-- **Parametrized square-zero Hensel lifting** along a coordinate splitting
`e : Fin m ⊕ Fin d ≃ Fin n`: when the `m × m` dependent Jacobian `evalJacobianDep F e a` is
invertible, any prescribed perturbation `w : Fin d → S` in `I` on the free coordinates extends
uniquely to an exact zero `a'` of `F` with `a' - a ∈ I`. -/
theorem hensel_lift_sq_zero_split {m n d : ℕ} {S : Type*} [CommRing S] [Algebra R S]
    (I : Ideal S) (hI : I ^ 2 = ⊥) (F : Fin m → MvPolynomial (Fin n) R)
    (e : Fin m ⊕ Fin d ≃ Fin n) (a : Fin n → S) (B_dep : Matrix (Fin m) (Fin m) S)
    (ha : ∀ i, evalSystem F a i ∈ I)
    (hJB : evalJacobianDep F e a * B_dep = 1) (hBJ : B_dep * evalJacobianDep F e a = 1)
    (w : Fin d → S) (hw : ∀ l, w l ∈ I) :
    ∃! a' : Fin n → S,
      (∀ j, a' j - a j ∈ I) ∧
      (∀ l, a' (e (Sum.inr l)) = a (e (Sum.inr l)) + w l) ∧
      (∀ i, evalSystem F a' i = 0) := by
  let h_dep : Fin m → S :=
    -(B_dep.mulVec (evalSystem F a + (evalJacobianFree F e a).mulVec w))
  have hh_dep : ∀ i, h_dep i ∈ I := by
    intro i
    dsimp only [h_dep]
    rw [Pi.neg_apply, Matrix.mulVec, dotProduct]
    apply I.neg_mem
    apply Ideal.sum_mem
    intro k _
    apply Ideal.mul_mem_left
    rw [Pi.add_apply, Matrix.mulVec, dotProduct]
    exact I.add_mem (ha k) (Ideal.sum_mem _ fun l _ => Ideal.mul_mem_left _ _ (hw l))
  let h : Fin n → S := fun j =>
    match e.symm j with
    | Sum.inl i => h_dep i
    | Sum.inr l => w l
  have hh : ∀ j, h j ∈ I := by
    intro j
    dsimp only [h]
    cases e.symm j with
    | inl i => exact hh_dep i
    | inr l => exact hw l
  have h_inl : ∀ i, h (e (Sum.inl i)) = h_dep i := fun i => by simp [h]
  have h_inr : ∀ l, h (e (Sum.inr l)) = w l := fun l => by simp [h]
  refine ⟨a + h, ⟨fun j => by simpa using hh j, fun l => by simp [h_inr], fun i => ?_⟩, ?_⟩
  · have htaylor := evalSystem_taylor_mod_sq I hI F a h hh
    rw [congr_fun htaylor i, Pi.add_apply, evalJacobian_mulVec_split F e a h i]
    have hfun1 : (fun i' => h (e (Sum.inl i'))) = h_dep := funext h_inl
    have hfun2 : (fun l => h (e (Sum.inr l))) = w := funext h_inr
    rw [hfun1, hfun2]
    dsimp only [h_dep]
    rw [Matrix.mulVec_neg, Matrix.mulVec_mulVec, hJB, Matrix.one_mulVec]
    simp only [Pi.neg_apply, Pi.add_apply]
    ring
  · rintro a' ⟨ha', hfree', hsol'⟩
    have htaylor := evalSystem_taylor_mod_sq I hI F a (a' - a) ha'
    have hadd' : a + (a' - a) = a' := by ext j; simp
    rw [hadd'] at htaylor
    have hdiff_inr : ∀ l, (a' - a) (e (Sum.inr l)) = w l := fun l => by
      simp [hfree' l]
    have hdep_eq : (fun i => (a' - a) (e (Sum.inl i))) = h_dep := by
      have hvec : (evalJacobianDep F e a).mulVec (fun i => (a' - a) (e (Sum.inl i))) =
          -(evalSystem F a + (evalJacobianFree F e a).mulVec w) := by
        ext i
        have hi := congr_fun htaylor i
        rw [hsol' i, Pi.add_apply, evalJacobian_mulVec_split F e a (a' - a) i] at hi
        have hfun2 : (fun l => (a' - a) (e (Sum.inr l))) = w := funext hdiff_inr
        rw [hfun2] at hi
        simp only [Pi.neg_apply, Pi.add_apply]
        linear_combination -hi
      have hmul := congrArg B_dep.mulVec hvec
      rw [Matrix.mulVec_mulVec, hBJ, Matrix.one_mulVec, Matrix.mulVec_neg] at hmul
      exact hmul
    ext j
    have hj := e.apply_symm_apply j
    rw [← hj]
    cases e.symm j with
    | inl i =>
      have := congr_fun hdep_eq i
      simp only [Pi.sub_apply] at this
      simp only [Pi.add_apply, h_inl]
      linear_combination this
    | inr l =>
      simp [hfree' l, h_inr]

/-! #### 2.2 Quadratic Newton–Schulz Iteration and Arbitrary Nilpotent Lifting -/

/-- One combined Newton–Schulz step updating both the approximate zero `a` and the approximate
right inverse `B`:
- `a' = a - B *ᵥ F(a)`
- `B' = B * (2 • 1 - J(a') * B)`. -/
def newtonSchulzStep {m n : ℕ} {S : Type*} [CommRing S] [Algebra R S]
    (F : Fin m → MvPolynomial (Fin n) R) (p : (Fin n → S) × Matrix (Fin n) (Fin m) S) :
    (Fin n → S) × Matrix (Fin n) (Fin m) S :=
  let a' := newtonUpdate F p.1 p.2
  let B' := p.2 * ((2 : S) • (1 : Matrix (Fin m) (Fin m) S) - evalJacobian F a' * p.2)
  (a', B')

/-- `r`-fold iterate of `newtonSchulzStep`, lifting approximations from `I` to `I ^ (2 ^ r)`. -/
def newtonSchulzIter {m n : ℕ} {S : Type*} [CommRing S] [Algebra R S]
    (F : Fin m → MvPolynomial (Fin n) R) :
    ℕ → (Fin n → S) × Matrix (Fin n) (Fin m) S → (Fin n → S) × Matrix (Fin n) (Fin m) S
  | 0, p => p
  | r + 1, p => newtonSchulzStep F (newtonSchulzIter F r p)

/-- Helper: product of two matrices with entries in `J` has entries in `J ^ 2`. -/
private theorem matrix_mul_mem_sq {m k n : ℕ} {S : Type*} [CommRing S] (J : Ideal S)
    (A : Matrix (Fin m) (Fin k) S) (B : Matrix (Fin k) (Fin n) S)
    (hA : ∀ i l, A i l ∈ J) (hB : ∀ l j, B l j ∈ J) (i : Fin m) (j : Fin n) :
    (A * B) i j ∈ J ^ 2 := by
  rw [Matrix.mul_apply, sq]
  exact Ideal.sum_mem _ fun l _ => Ideal.mul_mem_mul (hA i l) (hB l j)

/-- Helper: `A *ᵥ v` has entries in `J ^ 2` when `A` and `v` have entries in `J`. -/
private theorem matrix_mulVec_mem_sq {m k : ℕ} {S : Type*} [CommRing S] (J : Ideal S)
    (A : Matrix (Fin m) (Fin k) S) (v : Fin k → S)
    (hA : ∀ i l, A i l ∈ J) (hv : ∀ l, v l ∈ J) (i : Fin m) :
    A.mulVec v i ∈ J ^ 2 := by
  rw [Matrix.mulVec, dotProduct, sq]
  exact Ideal.sum_mem _ fun l _ => Ideal.mul_mem_mul (hA i l) (hv l)

/-- **Quadratic convergence of one Newton–Schulz step**: if `F(a) ∈ J` and `J(a) * B - 1 ∈ J`,
then `(a', B') = newtonSchulzStep F (a, B)` satisfies `a' - a ∈ J`, `F(a') ∈ J ^ 2`, and
`J(a') * B' - 1 ∈ J ^ 2`. -/
theorem newtonSchulzStep_spec {m n : ℕ} {S : Type*} [CommRing S] [Algebra R S]
    (J : Ideal S) (F : Fin m → MvPolynomial (Fin n) R)
    (a : Fin n → S) (B : Matrix (Fin n) (Fin m) S)
    (ha : ∀ i, evalSystem F a i ∈ J)
    (hB : ∀ i k, (evalJacobian F a * B - (1 : Matrix (Fin m) (Fin m) S)) i k ∈ J) :
    let p' := newtonSchulzStep F (a, B)
    (∀ j, p'.1 j - a j ∈ J) ∧
    (∀ i, evalSystem F p'.1 i ∈ J ^ 2) ∧
    (∀ i k, (evalJacobian F p'.1 * p'.2 - (1 : Matrix (Fin m) (Fin m) S)) i k ∈ J ^ 2) := by
  dsimp only [newtonSchulzStep]
  set a' := newtonUpdate F a B
  set B' := B * ((2 : S) • (1 : Matrix (Fin m) (Fin m) S) - evalJacobian F a' * B)
  have hh : ∀ j, newtonIncrement F a B j ∈ J := newtonIncrement_mem J F a B ha
  have ha'_sub : ∀ j, a' j - a j ∈ J := fun j => by simpa [a', newtonUpdate] using hh j
  refine ⟨ha'_sub, ?_, ?_⟩
  · intro i
    have htaylor := evalSystem_taylor_mod_ideal_sq J F a (newtonIncrement F a B) hh i
    have herr : ((evalJacobian F a * B - 1).mulVec (evalSystem F a)) i ∈ J ^ 2 :=
      matrix_mulVec_mem_sq J (evalJacobian F a * B - 1) (evalSystem F a) hB ha i
    have hident :
        evalSystem F a' i =
          (evalSystem F (a + newtonIncrement F a B) i - evalSystem F a i -
            (evalJacobian F a).mulVec (newtonIncrement F a B) i) -
          ((evalJacobian F a * B - 1).mulVec (evalSystem F a)) i := by
      simp only [a', newtonUpdate, newtonIncrement, Matrix.mulVec_neg, Matrix.mulVec_mulVec,
        Matrix.sub_mulVec, Matrix.one_mulVec, Pi.neg_apply, Pi.sub_apply]
      ring
    rw [hident]
    exact (J ^ 2).sub_mem htaylor herr
  · intro i k
    set E' : Matrix (Fin m) (Fin m) S := evalJacobian F a' * B - 1
    have hE' : ∀ r t, E' r t ∈ J := by
      intro r t
      have hdecomp : E' = (evalJacobian F a' - evalJacobian F a) * B +
          (evalJacobian F a * B - 1) := by
        simp only [E', Matrix.sub_mul]
        abel
      rw [hdecomp, Matrix.add_apply]
      refine J.add_mem ?_ (hB r t)
      rw [Matrix.mul_apply]
      exact Ideal.sum_mem _ fun j _ =>
        Ideal.mul_mem_right _ _ (evalJacobian_sub_mem_of_sub_mem J F ha'_sub r j)
    have hident : evalJacobian F a' * B' - 1 = -(E' * E') := by
      have hJB : evalJacobian F a' * B = 1 + E' := by
        simp only [E']
        abel
      have htwo :
          (2 : S) • (1 : Matrix (Fin m) (Fin m) S) = (1 : Matrix (Fin m) (Fin m) S) + 1 := by
        rw [two_smul]
      calc
        evalJacobian F a' * B' - 1
            = (evalJacobian F a' * B) * ((1 + 1) - evalJacobian F a' * B) - 1 := by
              simp only [B', ← Matrix.mul_assoc, htwo]
        _ = (1 + E') * (1 - E') - 1 := by
              rw [hJB]
              have h1 : (1 : Matrix (Fin m) (Fin m) S) + 1 - (1 + E') = 1 - E' := by abel
              rw [h1]
        _ = -(E' * E') := by
              rw [Matrix.mul_sub, Matrix.add_mul, Matrix.add_mul, Matrix.one_mul, Matrix.mul_one,
                Matrix.one_mul]
              abel
    rw [hident, Matrix.neg_apply]
    exact (J ^ 2).neg_mem (matrix_mul_mem_sq J E' E' hE' hE' i k)

/-- `r` iterations of `newtonSchulzStep` lift an approximate zero and approximate right inverse
from `I` to `I ^ (2 ^ r)`. -/
theorem newtonSchulzIter_spec {m n : ℕ} {S : Type*} [CommRing S] [Algebra R S]
    (I : Ideal S) (F : Fin m → MvPolynomial (Fin n) R)
    (a : Fin n → S) (B : Matrix (Fin n) (Fin m) S)
    (ha : ∀ i, evalSystem F a i ∈ I)
    (hB : ∀ i k, (evalJacobian F a * B - (1 : Matrix (Fin m) (Fin m) S)) i k ∈ I) (r : ℕ) :
    let p := newtonSchulzIter F r (a, B)
    (∀ j, p.1 j - a j ∈ I) ∧
    (∀ i, evalSystem F p.1 i ∈ I ^ (2 ^ r)) ∧
    (∀ i k, (evalJacobian F p.1 * p.2 - (1 : Matrix (Fin m) (Fin m) S)) i k ∈ I ^ (2 ^ r)) := by
  induction r with
  | zero =>
    refine ⟨fun j => by simp [newtonSchulzIter], ?_, ?_⟩
    · simpa [newtonSchulzIter] using ha
    · simpa [newtonSchulzIter] using hB
  | succ r ih =>
    obtain ⟨hdiff, hres, hinv⟩ := ih
    have hstep := newtonSchulzStep_spec (I ^ (2 ^ r)) F
      (newtonSchulzIter F r (a, B)).1 (newtonSchulzIter F r (a, B)).2 hres hinv
    have hpow : (I ^ (2 ^ r)) ^ 2 = I ^ (2 ^ (r + 1)) := by
      rw [← pow_mul, pow_succ]
    have hle : I ^ (2 ^ r) ≤ I := Ideal.pow_le_self (Nat.ne_of_gt (Nat.two_pow_pos r))
    refine ⟨fun j => ?_, ?_, ?_⟩
    · have h1 := hle (hstep.1 j)
      have h2 := hdiff j
      have := I.add_mem h1 h2
      simpa [newtonSchulzIter, sub_add_sub_cancel] using this
    · simpa [newtonSchulzIter, hpow] using hstep.2.1
    · simpa [newtonSchulzIter, hpow] using hstep.2.2

/-- **Arbitrary power multivariate Hensel lifting (`hensel_lift_mod_pow`)**: for any ideal `I`
and any `N : ℕ`, an approximate zero `a` and approximate right inverse `B` modulo `I` lift to
`a', B'` modulo `I ^ N` with `a' - a ∈ I`. -/
theorem hensel_lift_mod_pow {m n : ℕ} {S : Type*} [CommRing S] [Algebra R S]
    (I : Ideal S) (F : Fin m → MvPolynomial (Fin n) R)
    (a : Fin n → S) (B : Matrix (Fin n) (Fin m) S)
    (ha : ∀ i, evalSystem F a i ∈ I)
    (hB : ∀ i k, (evalJacobian F a * B - (1 : Matrix (Fin m) (Fin m) S)) i k ∈ I) (N : ℕ) :
    ∃ (a' : Fin n → S) (B' : Matrix (Fin n) (Fin m) S),
      (∀ j, a' j - a j ∈ I) ∧
      (∀ i, evalSystem F a' i ∈ I ^ N) ∧
      (∀ i k, (evalJacobian F a' * B' - (1 : Matrix (Fin m) (Fin m) S)) i k ∈ I ^ N) := by
  have hle : N ≤ 2 ^ N := Nat.le_of_lt (Nat.lt_two_pow_self)
  have hpow : I ^ (2 ^ N) ≤ I ^ N := Ideal.pow_le_pow_right hle
  obtain ⟨hdiff, hres, hinv⟩ := newtonSchulzIter_spec I F a B ha hB N
  exact ⟨(newtonSchulzIter F N (a, B)).1, (newtonSchulzIter F N (a, B)).2,
    hdiff, fun i => hpow (hres i), fun i k => hpow (hinv i k)⟩

/-- **Nilpotent multivariate Hensel lifting (`hensel_lift_nilpotent`)**: if `I ^ N = ⊥`, any
approximate zero `a` with approximate right inverse `B` modulo `I` lifts to an exact zero `a'`
with exact right inverse `B'` and `a' - a ∈ I`. -/
theorem hensel_lift_nilpotent {m n : ℕ} {S : Type*} [CommRing S] [Algebra R S]
    (I : Ideal S) {N : ℕ} (hI : I ^ N = ⊥) (F : Fin m → MvPolynomial (Fin n) R)
    (a : Fin n → S) (B : Matrix (Fin n) (Fin m) S)
    (ha : ∀ i, evalSystem F a i ∈ I)
    (hB : ∀ i k, (evalJacobian F a * B - (1 : Matrix (Fin m) (Fin m) S)) i k ∈ I) :
    ∃ (a' : Fin n → S) (B' : Matrix (Fin n) (Fin m) S),
      (∀ j, a' j - a j ∈ I) ∧
      (∀ i, evalSystem F a' i = 0) ∧
      evalJacobian F a' * B' = 1 := by
  obtain ⟨a', B', hdiff, hres, hinv⟩ := hensel_lift_mod_pow I F a B ha hB N
  refine ⟨a', B', hdiff, fun i => ?_, ?_⟩
  · have := hres i
    rwa [hI, Ideal.mem_bot] at this
  · ext i k
    have := hinv i k
    rw [hI, Ideal.mem_bot] at this
    exact sub_eq_zero.1 this

/-- **Uniqueness modulo `I ^ N`** for Hensel lifting when `evalJacobian F a` has an approximate
left inverse `L` modulo `I` (in particular for square invertible systems `m = n`). -/
theorem hensel_lift_mod_pow_unique {m n : ℕ} {S : Type*} [CommRing S] [Algebra R S]
    (I : Ideal S) (F : Fin m → MvPolynomial (Fin n) R)
    (a : Fin n → S) (L : Matrix (Fin n) (Fin m) S)
    (hL : ∀ j k, (L * evalJacobian F a - (1 : Matrix (Fin n) (Fin n) S)) j k ∈ I)
    {a₁ a₂ : Fin n → S} (ha₁ : ∀ j, a₁ j - a j ∈ I) (ha₂ : ∀ j, a₂ j - a j ∈ I)
    (N : ℕ) (hsol₁ : ∀ i, evalSystem F a₁ i ∈ I ^ N) (hsol₂ : ∀ i, evalSystem F a₂ i ∈ I ^ N) :
    ∀ j : Fin n, a₁ j - a₂ j ∈ I ^ N := by
  induction N with
  | zero =>
    intro j
    simp
  | succ k ih =>
    intro j
    cases k with
    | zero =>
      rw [pow_one]
      have := I.sub_mem (ha₁ j) (ha₂ j)
      simpa [sub_sub_sub_cancel_right] using this
    | succ r =>
      set k := r + 1
      have hle : I ^ (k + 1) ≤ I ^ k := Ideal.pow_le_pow_right (Nat.le_succ k)
      have hdiff_k : ∀ l, a₁ l - a₂ l ∈ I ^ k := fun l =>
        ih (fun i => hle (hsol₁ i)) (fun i => hle (hsol₂ i)) l
      have hsq_le : (I ^ k) ^ 2 ≤ I ^ (k + 1) := by
        rw [← pow_mul]
        apply Ideal.pow_le_pow_right
        omega
      have hJ_vec : ∀ i, (evalJacobian F a₂).mulVec (a₁ - a₂) i ∈ I ^ (k + 1) := by
        intro i
        have htaylor := hsq_le (evalSystem_taylor_mod_ideal_sq (I ^ k) F a₂ (a₁ - a₂) hdiff_k i)
        have hadd : a₂ + (a₁ - a₂) = a₁ := by ext l; simp
        rw [hadd] at htaylor
        have hsub : evalSystem F a₁ i - evalSystem F a₂ i ∈ I ^ (k + 1) :=
          (I ^ (k + 1)).sub_mem (hsol₁ i) (hsol₂ i)
        have := (I ^ (k + 1)).sub_mem hsub htaylor
        simpa using this
      have hL2 : ∀ l t, (L * evalJacobian F a₂ - (1 : Matrix (Fin n) (Fin n) S)) l t ∈ I := by
        intro l t
        have hdecomp : L * evalJacobian F a₂ - 1 =
            L * (evalJacobian F a₂ - evalJacobian F a) + (L * evalJacobian F a - 1) := by
          rw [Matrix.mul_sub]
          abel
        rw [hdecomp, Matrix.add_apply]
        refine I.add_mem ?_ (hL l t)
        rw [Matrix.mul_apply]
        exact Ideal.sum_mem _ fun i _ =>
          Ideal.mul_mem_left _ _ (evalJacobian_sub_mem_of_sub_mem I F ha₂ i t)
      have hterm1 : ((L * evalJacobian F a₂ - 1).mulVec (a₁ - a₂)) j ∈ I ^ (k + 1) := by
        rw [Matrix.mulVec, dotProduct, pow_succ']
        exact Ideal.sum_mem _ fun t _ => Ideal.mul_mem_mul (hL2 j t) (hdiff_k t)
      have hterm2 : (L.mulVec ((evalJacobian F a₂).mulVec (a₁ - a₂))) j ∈ I ^ (k + 1) := by
        rw [Matrix.mulVec, dotProduct]
        exact Ideal.sum_mem _ fun i _ => Ideal.mul_mem_left _ _ (hJ_vec i)
      have hident : a₁ j - a₂ j =
          (L.mulVec ((evalJacobian F a₂).mulVec (a₁ - a₂))) j -
            ((L * evalJacobian F a₂ - 1).mulVec (a₁ - a₂)) j := by
        rw [Matrix.mulVec_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply]
        simp only [Pi.sub_apply]
        ring
      rw [hident]
      exact (I ^ (k + 1)).sub_mem hterm2 hterm1

/-- **Global uniqueness for nilpotent Hensel lifting**: if `I ^ N = ⊥` and `evalJacobian F a` has
an approximate left inverse `L` modulo `I`, any two exact zeros congruent to `a` modulo `I` are
equal. -/
theorem hensel_lift_nilpotent_unique {m n : ℕ} {S : Type*} [CommRing S] [Algebra R S]
    (I : Ideal S) {N : ℕ} (hI : I ^ N = ⊥) (F : Fin m → MvPolynomial (Fin n) R)
    (a : Fin n → S) (L : Matrix (Fin n) (Fin m) S)
    (hL : ∀ j k, (L * evalJacobian F a - (1 : Matrix (Fin n) (Fin n) S)) j k ∈ I)
    {a₁ a₂ : Fin n → S} (ha₁ : ∀ j, a₁ j - a j ∈ I) (ha₂ : ∀ j, a₂ j - a j ∈ I)
    (hsol₁ : ∀ i, evalSystem F a₁ i = 0) (hsol₂ : ∀ i, evalSystem F a₂ i = 0) :
    a₁ = a₂ := by
  ext j
  have hmem := hensel_lift_mod_pow_unique I F a L hL ha₁ ha₂ N
    (fun i => by rw [hsol₁ i]; exact (I ^ N).zero_mem)
    (fun i => by rw [hsol₂ i]; exact (I ^ N).zero_mem) j
  rw [hI, Ideal.mem_bot] at hmem
  exact sub_eq_zero.1 hmem

/-! #### 2.3 Coefficient-Level Taylor Formulas for `PowerSeries` and `Polynomial` -/

/-- `coeff (k + r) (X ^ k * f) = coeff r f` in `PowerSeries S`. -/
theorem powerSeries_coeff_X_pow_mul {S : Type*} [CommRing S] (k r : ℕ) (f : PowerSeries S) :
    PowerSeries.coeff (k + r) (PowerSeries.X ^ k * f) = PowerSeries.coeff r f := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_assoc, Nat.succ_add, PowerSeries.coeff_succ_X_mul, ih]

/-- `coeff m (X ^ k * f) = 0` for `m < k` in `PowerSeries S`. -/
theorem powerSeries_coeff_X_pow_mul_of_lt {S : Type*} [CommRing S] {m k : ℕ} (hmk : m < k)
    (f : PowerSeries S) :
    PowerSeries.coeff m (PowerSeries.X ^ k * f) = 0 := by
  induction k generalizing m with
  | zero => omega
  | succ k ih =>
    cases m with
    | zero =>
      rw [pow_succ', mul_assoc, PowerSeries.coeff_zero_X_mul]
    | succ m =>
      rw [pow_succ', mul_assoc, PowerSeries.coeff_succ_X_mul]
      exact ih (Nat.lt_of_succ_lt_succ hmk)

/-- Any element of `Ideal.span {PowerSeries.X ^ k}` has `coeff m = 0` for all `m < k`. -/
theorem powerSeries_coeff_eq_zero_of_mem_span_X_pow {S : Type*} [CommRing S] {m k : ℕ}
    (hmk : m < k) {f : PowerSeries S} (hf : f ∈ Ideal.span {(PowerSeries.X : PowerSeries S) ^ k}) :
    PowerSeries.coeff m f = 0 := by
  rw [Ideal.mem_span_singleton] at hf
  obtain ⟨q, rfl⟩ := hf
  exact powerSeries_coeff_X_pow_mul_of_lt hmk q

/-- A formal power series whose coefficients of degree `< k` vanish is divisible by `X ^ k`. -/
theorem powerSeries_eq_X_pow_mul_of_coeff_lt {S : Type*} [CommRing S] (k : ℕ)
    (f : PowerSeries S) (hf : ∀ r < k, PowerSeries.coeff r f = 0) :
    f = PowerSeries.X ^ k * PowerSeries.mk (fun r => PowerSeries.coeff (k + r) f) := by
  ext m
  by_cases hmk : m < k
  · rw [hf m hmk, powerSeries_coeff_X_pow_mul_of_lt hmk]
  · push Not at hmk
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hmk
    rw [powerSeries_coeff_X_pow_mul, PowerSeries.coeff_mk]

/-- Constant term of evaluating a `PowerSeries S`-coefficient polynomial at `f : Fin n → S⟦X⟧`. -/
theorem powerSeries_constantCoeff_aeval {n : ℕ} {S : Type*} [CommRing S]
    (p : MvPolynomial (Fin n) (PowerSeries S)) (f : Fin n → PowerSeries S) :
    PowerSeries.constantCoeff (MvPolynomial.aeval f p) =
      MvPolynomial.aeval (fun j => PowerSeries.constantCoeff (f j))
        (MvPolynomial.map PowerSeries.constantCoeff p) := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    simp
  | add p q hp hq =>
    rw [map_add, map_add, map_add, map_add, hp, hq]
  | mul_X p j hp =>
    rw [map_mul, map_mul, map_mul, map_mul, hp]
    simp

/-- Constant term of evaluating an `R`-coefficient polynomial at `f : Fin n → S⟦X⟧`. -/
theorem powerSeries_constantCoeff_aeval_base {n : ℕ} {S : Type*} [CommRing S] [Algebra R S]
    (p : MvPolynomial (Fin n) R) (f : Fin n → PowerSeries S) :
    PowerSeries.constantCoeff (MvPolynomial.aeval f p) =
      MvPolynomial.aeval (fun j => PowerSeries.constantCoeff (f j)) p := by
  let φ : PowerSeries S →ₐ[R] S :=
    { toRingHom := PowerSeries.constantCoeff
      commutes' := fun r => by
        change PowerSeries.constantCoeff (algebraMap R (PowerSeries S) r) = algebraMap R S r
        rw [IsScalarTower.algebraMap_apply R S (PowerSeries S), PowerSeries.algebraMap_eq,
          PowerSeries.constantCoeff_C] }
  exact MvPolynomial.comp_aeval_apply f φ p

/-- **Exact `k`-th coefficient Taylor formula for `PowerSeries S`** (`k ≥ 1`):
if `f, g : Fin n → PowerSeries S` agree in all degrees `< k`, then
`coeff k (p(f)) = coeff k (p(g)) + ∑ j, (∂_j p₀)(g₀) * (coeff k (f j) - coeff k (g j))`,
where `p₀ = map constantCoeff p` and `g₀ = constantCoeff ∘ g`. -/
theorem powerSeries_coeff_aeval_add_X_pow {n : ℕ} {S : Type*} [CommRing S]
    (p : MvPolynomial (Fin n) (PowerSeries S)) {k : ℕ} (hk : 0 < k)
    (f g : Fin n → PowerSeries S)
    (hfg : ∀ j, ∀ r < k, PowerSeries.coeff r (f j) = PowerSeries.coeff r (g j)) :
    PowerSeries.coeff k (MvPolynomial.aeval f p) =
      PowerSeries.coeff k (MvPolynomial.aeval g p) +
        ∑ j : Fin n,
          MvPolynomial.aeval (fun l => PowerSeries.constantCoeff (g l))
            (MvPolynomial.pderiv j (MvPolynomial.map PowerSeries.constantCoeff p)) *
            (PowerSeries.coeff k (f j) - PowerSeries.coeff k (g j)) := by
  let I : Ideal (PowerSeries S) := Ideal.span {(PowerSeries.X : PowerSeries S) ^ k}
  have hmem : ∀ j, f j - g j ∈ I := by
    intro j
    rw [Ideal.mem_span_singleton]
    refine ⟨PowerSeries.mk (fun r => PowerSeries.coeff (k + r) (f j - g j)), ?_⟩
    exact powerSeries_eq_X_pow_mul_of_coeff_lt k (f j - g j) fun r hr => by
      simp [map_sub, hfg j r hr]
  have htaylor := mvPoly_taylor_mod_ideal_sq (R := PowerSeries S) (S := PowerSeries S) I p g (f - g)
    hmem
  have hadd : g + (f - g) = f := by ext j; simp
  rw [hadd] at htaylor
  have hI2 : I ^ 2 = Ideal.span {(PowerSeries.X : PowerSeries S) ^ (2 * k)} := by
    simp only [I, Ideal.span_singleton_pow, ← pow_mul, mul_comm k 2]
  rw [hI2] at htaylor
  have hzero := powerSeries_coeff_eq_zero_of_mem_span_X_pow (by omega : k < 2 * k) htaylor
  simp only [map_sub, map_sum] at hzero
  have hterm : ∀ j : Fin n,
      PowerSeries.coeff k (MvPolynomial.aeval g (MvPolynomial.pderiv j p) * (f - g) j) =
        MvPolynomial.aeval (fun l => PowerSeries.constantCoeff (g l))
          (MvPolynomial.pderiv j (MvPolynomial.map PowerSeries.constantCoeff p)) *
          (PowerSeries.coeff k (f j) - PowerSeries.coeff k (g j)) := by
    intro j
    set h_j : PowerSeries S := PowerSeries.mk (fun r => PowerSeries.coeff (k + r) (f j - g j))
    have hfac : (f - g) j = PowerSeries.X ^ k * h_j :=
      powerSeries_eq_X_pow_mul_of_coeff_lt k (f j - g j) fun r hr => by
        simp [map_sub, hfg j r hr]
    rw [hfac, mul_left_comm]
    have hck :=
      powerSeries_coeff_X_pow_mul k 0 (MvPolynomial.aeval g (MvPolynomial.pderiv j p) * h_j)
    rw [add_zero] at hck
    rw [hck, PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul,
      powerSeries_constantCoeff_aeval, MvPolynomial.pderiv_map]
    dsimp only [h_j]
    rw [PowerSeries.constantCoeff_mk, add_zero, map_sub]
  simp_rw [hterm] at hzero
  exact eq_of_sub_eq_zero (by linear_combination hzero)

/-- `Polynomial` analogue of `powerSeries_coeff_X_pow_mul_of_lt`: elements of
`Ideal.span {Polynomial.X ^ k}` have `coeff m = 0` for all `m < k`. -/
theorem poly_coeff_eq_zero_of_mem_span_X_pow {S : Type*} [CommRing S] {m k : ℕ}
    (hmk : m < k) {f : Polynomial S} (hf : f ∈ Ideal.span {(Polynomial.X : Polynomial S) ^ k}) :
    f.coeff m = 0 := by
  rw [Ideal.mem_span_singleton] at hf
  obtain ⟨q, rfl⟩ := hf
  rw [Polynomial.coeff_X_pow_mul', ite_eq_right (Nat.not_le.2 hmk)]

/-- A polynomial whose coefficients of degree `< k` vanish is divisible by `X ^ k`. -/
theorem poly_mem_span_X_pow_of_coeff_lt {S : Type*} [CommRing S] (k : ℕ)
    (f : Polynomial S) (hf : ∀ r < k, f.coeff r = 0) :
    f ∈ Ideal.span {(Polynomial.X : Polynomial S) ^ k} := by
  rw [Ideal.mem_span_singleton, Polynomial.X_pow_dvd_iff]
  exact hf

/-- Constant term of evaluating an `R`-coefficient polynomial at `f : Fin n → Polynomial S`. -/
theorem poly_coeff_zero_aeval {n : ℕ} {S : Type*} [CommRing S] [Algebra R S]
    (p : MvPolynomial (Fin n) R) (f : Fin n → Polynomial S) :
    (MvPolynomial.aeval f p).coeff 0 = MvPolynomial.aeval (fun j => (f j).coeff 0) p := by
  let φ : Polynomial S →ₐ[R] S :=
    { toRingHom := Polynomial.evalRingHom 0
      commutes' := fun r => by
        change Polynomial.eval 0 (algebraMap R (Polynomial S) r) = algebraMap R S r
        rw [IsScalarTower.algebraMap_apply R S (Polynomial S)]
        simp }
  have hcomp := MvPolynomial.comp_aeval_apply f φ p
  rw [Polynomial.coeff_zero_eq_eval_zero]
  refine hcomp.trans ?_
  exact congrArg (fun fn => MvPolynomial.aeval fn p)
    (funext fun j => (Polynomial.coeff_zero_eq_eval_zero (f j)).symm)

/-- **Exact `k`-th coefficient Taylor formula for `Polynomial S`** (`k ≥ 1`):
if `f, g : Fin n → Polynomial S` agree in all degrees `< k`, then
`coeff k (p(f)) = coeff k (p(g)) + ∑ j, (∂_j p)(g₀) * (coeff k (f j) - coeff k (g j))`. -/
theorem poly_coeff_aeval_add_X_pow {n : ℕ} {S : Type*} [CommRing S] [Algebra R S]
    (p : MvPolynomial (Fin n) R) {k : ℕ} (hk : 0 < k)
    (f g : Fin n → Polynomial S)
    (hfg : ∀ j, ∀ r < k, (f j).coeff r = (g j).coeff r) :
    (MvPolynomial.aeval f p).coeff k =
      (MvPolynomial.aeval g p).coeff k +
        ∑ j : Fin n,
          MvPolynomial.aeval (fun l => (g l).coeff 0) (MvPolynomial.pderiv j p) *
            ((f j).coeff k - (g j).coeff k) := by
  let I : Ideal (Polynomial S) := Ideal.span {(Polynomial.X : Polynomial S) ^ k}
  have hmem : ∀ j, f j - g j ∈ I := fun j =>
    poly_mem_span_X_pow_of_coeff_lt k (f j - g j) fun r hr => by
      simp [hfg j r hr]
  have htaylor := mvPoly_taylor_mod_ideal_sq I p g (f - g) hmem
  have hadd : g + (f - g) = f := by ext j; simp
  rw [hadd] at htaylor
  have hI2 : I ^ 2 = Ideal.span {(Polynomial.X : Polynomial S) ^ (2 * k)} := by
    simp only [I, Ideal.span_singleton_pow, ← pow_mul, mul_comm k 2]
  rw [hI2] at htaylor
  have hzero := poly_coeff_eq_zero_of_mem_span_X_pow (by omega : k < 2 * k) htaylor
  rw [Polynomial.coeff_sub, Polynomial.coeff_sub] at hzero
  rw [show (∑ j : Fin n, MvPolynomial.aeval g (MvPolynomial.pderiv j p) * (f - g) j).coeff k =
      ∑ j : Fin n, (MvPolynomial.aeval g (MvPolynomial.pderiv j p) * (f - g) j).coeff k from
    map_sum (Polynomial.lcoeff S k) _ _] at hzero
  have hterm : ∀ j : Fin n,
      (MvPolynomial.aeval g (MvPolynomial.pderiv j p) * (f - g) j).coeff k =
        MvPolynomial.aeval (fun l => (g l).coeff 0) (MvPolynomial.pderiv j p) *
          ((f j).coeff k - (g j).coeff k) := by
    intro j
    have hdvd : (Polynomial.X : Polynomial S) ^ k ∣ (f j - g j) :=
      (Ideal.mem_span_singleton).1 (hmem j)
    obtain ⟨q, hq⟩ := hdvd
    have hq0 : q.coeff 0 = (f j).coeff k - (g j).coeff k := by
      have := congrArg (fun u : Polynomial S => u.coeff k) hq
      rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow_mul', ite_eq_left le_rfl,
        Nat.sub_self] at this
      exact this.symm
    change (MvPolynomial.aeval g (MvPolynomial.pderiv j p) * (f j - g j)).coeff k = _
    rw [hq, mul_left_comm, Polynomial.coeff_X_pow_mul', ite_eq_left le_rfl, Nat.sub_self,
      Polynomial.mul_coeff_zero, poly_coeff_zero_aeval, hq0]
  simp_rw [hterm] at hzero
  exact eq_of_sub_eq_zero (by linear_combination hzero)

/-! #### 2.4 Full Formal Power Series Multivariate Hensel Lifting -/

/-- Auxiliary polynomial truncation of a sequence of coefficient vectors up to degree `< k`. -/
def truncSeriesPrefix {n : ℕ} {S : Type*} [CommRing S] {k : ℕ}
    (c : ∀ r : ℕ, r < k → Fin n → S) : Fin n → PowerSeries S :=
  fun j => PowerSeries.mk fun r => if hr : r < k then c r hr j else 0

theorem coeff_truncSeriesPrefix {n : ℕ} {S : Type*} [CommRing S] {k : ℕ}
    (c : ∀ r : ℕ, r < k → Fin n → S) (j : Fin n) (r : ℕ) :
    PowerSeries.coeff r (truncSeriesPrefix c j) = if hr : r < k then c r hr j else 0 :=
  PowerSeries.coeff_mk r _

/-- Recursive degree-`k` partial sum of the formal power series Hensel lift for a system
`G : Fin m → MvPolynomial (Fin n) (PowerSeries S)` with base solution `a₀` and right inverse
`B`. -/
def henselSeriesPrefix {m n : ℕ} {S : Type*} [CommRing S]
    (G : Fin m → MvPolynomial (Fin n) (PowerSeries S))
    (a₀ : Fin n → S) (B : Matrix (Fin n) (Fin m) S) : ℕ → Fin n → PowerSeries S
  | 0 => fun j => PowerSeries.C (a₀ j)
  | k + 1 =>
    let g := henselSeriesPrefix G a₀ B k
    let c := -(B.mulVec fun i => PowerSeries.coeff (k + 1) (MvPolynomial.aeval g (G i)))
    fun j => g j + PowerSeries.monomial (k + 1) (c j)

/-- All coefficients of `henselSeriesPrefix G a₀ B k` of degree strictly greater than `k` vanish. -/
theorem coeff_henselSeriesPrefix_of_gt {m n : ℕ} {S : Type*} [CommRing S]
    (G : Fin m → MvPolynomial (Fin n) (PowerSeries S))
    (a₀ : Fin n → S) (B : Matrix (Fin n) (Fin m) S) (k : ℕ) {r : ℕ} (hkr : k < r) (j : Fin n) :
    PowerSeries.coeff r (henselSeriesPrefix G a₀ B k j) = 0 := by
  induction k with
  | zero =>
    exact PowerSeries.coeff_C_of_ne_zero (Nat.ne_of_gt hkr)
  | succ k ih =>
    simp only [henselSeriesPrefix, map_add, PowerSeries.coeff_monomial]
    rw [ih (Nat.lt_of_succ_lt hkr), ite_eq_right (Nat.ne_of_gt hkr), add_zero]

/-- Coefficients of degree `≤ k` stabilize along `henselSeriesPrefix`. -/
theorem coeff_henselSeriesPrefix_eq_of_le {m n : ℕ} {S : Type*} [CommRing S]
    (G : Fin m → MvPolynomial (Fin n) (PowerSeries S))
    (a₀ : Fin n → S) (B : Matrix (Fin n) (Fin m) S) {r k : ℕ} (hrk : r ≤ k) (j : Fin n) :
    PowerSeries.coeff r (henselSeriesPrefix G a₀ B k j) =
      PowerSeries.coeff r (henselSeriesPrefix G a₀ B r j) := by
  induction k with
  | zero =>
    obtain rfl : r = 0 := Nat.eq_zero_of_le_zero hrk
    rfl
  | succ k ih =>
    by_cases h : r = k + 1
    · subst h
      rfl
    · have hrk' : r ≤ k := Nat.le_of_lt_succ (Nat.lt_of_le_of_ne hrk h)
      simp only [henselSeriesPrefix, map_add, PowerSeries.coeff_monomial, ite_eq_right h, add_zero]
      exact ih hrk'

/-- The `k`-th coefficient vector of the formal power series Hensel lift. -/
def henselSeriesCoeffs {m n : ℕ} {S : Type*} [CommRing S]
    (G : Fin m → MvPolynomial (Fin n) (PowerSeries S))
    (a₀ : Fin n → S) (B : Matrix (Fin n) (Fin m) S) (k : ℕ) (j : Fin n) : S :=
  PowerSeries.coeff k (henselSeriesPrefix G a₀ B k j)

/-- The formal power series tuple built from `henselSeriesCoeffs`. -/
def henselSeries {m n : ℕ} {S : Type*} [CommRing S]
    (G : Fin m → MvPolynomial (Fin n) (PowerSeries S))
    (a₀ : Fin n → S) (B : Matrix (Fin n) (Fin m) S) : Fin n → PowerSeries S :=
  fun j => PowerSeries.mk fun k => henselSeriesCoeffs G a₀ B k j

@[simp]
theorem henselSeries_constantCoeff {m n : ℕ} {S : Type*} [CommRing S]
    (G : Fin m → MvPolynomial (Fin n) (PowerSeries S))
    (a₀ : Fin n → S) (B : Matrix (Fin n) (Fin m) S) (j : Fin n) :
    PowerSeries.constantCoeff (henselSeries G a₀ B j) = a₀ j := by
  simp [henselSeries, henselSeriesCoeffs, henselSeriesPrefix]

/-- **Full formal power series multivariate Hensel lifting (`hensel_powerSeries_lift`)**:
given a polynomial system `G : Fin m → MvPolynomial (Fin n) (PowerSeries S)` with constant-term
reduction `G₀ i = (G i).map constantCoeff`, a base solution `a₀` with `G₀(a₀) = 0`, and a right
inverse `B` to `evalJacobian G₀ a₀`, `henselSeries G a₀ B` is an exact formal power series zero
of `G` with constant term `a₀`. -/
theorem hensel_powerSeries_lift {m n : ℕ} {S : Type*} [CommRing S]
    (G : Fin m → MvPolynomial (Fin n) (PowerSeries S))
    (a₀ : Fin n → S) (B : Matrix (Fin n) (Fin m) S)
    (ha₀ : ∀ i, evalSystem (fun t => MvPolynomial.map PowerSeries.constantCoeff (G t)) a₀ i = 0)
    (hB : evalJacobian (fun t => MvPolynomial.map PowerSeries.constantCoeff (G t)) a₀ * B = 1) :
    (∀ j, PowerSeries.constantCoeff (henselSeries G a₀ B j) = a₀ j) ∧
    (∀ i, MvPolynomial.aeval (henselSeries G a₀ B) (G i) = 0) := by
  refine ⟨fun j => henselSeries_constantCoeff G a₀ B j, fun i => ?_⟩
  ext k
  rw [map_zero]
  cases k with
  | zero =>
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, powerSeries_constantCoeff_aeval]
    have hconst : (fun j => PowerSeries.constantCoeff (henselSeries G a₀ B j)) = a₀ :=
      funext (henselSeries_constantCoeff G a₀ B)
    rw [hconst]
    exact ha₀ i
  | succ k =>
    let g := henselSeriesPrefix G a₀ B k
    have hfg : ∀ j, ∀ r < k + 1,
        PowerSeries.coeff r (henselSeries G a₀ B j) = PowerSeries.coeff r (g j) := by
      intro j r hr
      simp only [henselSeries, henselSeriesCoeffs, PowerSeries.coeff_mk]
      exact (coeff_henselSeriesPrefix_eq_of_le G a₀ B (Nat.le_of_lt_succ hr) j).symm
    have htaylor := powerSeries_coeff_aeval_add_X_pow (G i) (Nat.succ_pos k)
      (henselSeries G a₀ B) g hfg
    have hg0 : (fun l => PowerSeries.constantCoeff (g l)) = a₀ := by
      ext l
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
      simpa [henselSeriesPrefix] using
        coeff_henselSeriesPrefix_eq_of_le G a₀ B (Nat.zero_le k) l
    have hck : ∀ j,
        PowerSeries.coeff (k + 1) (henselSeries G a₀ B j) - PowerSeries.coeff (k + 1) (g j) =
          -(B.mulVec fun t => PowerSeries.coeff (k + 1) (MvPolynomial.aeval g (G t))) j := by
      intro j
      have hgk : PowerSeries.coeff (k + 1) (g j) = 0 :=
        coeff_henselSeriesPrefix_of_gt G a₀ B k (Nat.lt_succ_self k) j
      rw [hgk, sub_zero]
      simp only [henselSeries, henselSeriesCoeffs, PowerSeries.coeff_mk, henselSeriesPrefix,
        map_add, PowerSeries.coeff_monomial_same]
      rw [show PowerSeries.coeff (k + 1) (henselSeriesPrefix G a₀ B k j) = 0 from hgk, zero_add]
      rfl
    rw [htaylor, hg0]
    simp_rw [hck]
    have hsum :
        (∑ j : Fin n,
          MvPolynomial.aeval a₀
            (MvPolynomial.pderiv j (MvPolynomial.map PowerSeries.constantCoeff (G i))) *
            -(B.mulVec fun t => PowerSeries.coeff (k + 1) (MvPolynomial.aeval g (G t))) j) =
          -((evalJacobian (fun t => MvPolynomial.map PowerSeries.constantCoeff (G t)) a₀ * B).mulVec
            (fun t => PowerSeries.coeff (k + 1) (MvPolynomial.aeval g (G t)))) i := by
      rw [← Matrix.mulVec_mulVec]
      simp only [evalJacobian, Matrix.mulVec, dotProduct, Matrix.map_apply, jacobianMatrix_apply,
        mul_neg, Finset.sum_neg_distrib]
    rw [hsum, hB, Matrix.one_mulVec]
    simp

/-- **Uniqueness of formal power series Hensel lifting (`hensel_powerSeries_lift_unique`)**:
if `evalJacobian G₀ a₀` has a left inverse `L` (in particular when `m = n` and invertible), then
there is at most one formal power series solution `f : Fin n → PowerSeries S` of `G(f) = 0` with
constant term `a₀`. -/
theorem hensel_powerSeries_lift_unique {m n : ℕ} {S : Type*} [CommRing S]
    (G : Fin m → MvPolynomial (Fin n) (PowerSeries S))
    (a₀ : Fin n → S) (L : Matrix (Fin n) (Fin m) S)
    (hL : L * evalJacobian (fun t => MvPolynomial.map PowerSeries.constantCoeff (G t)) a₀ = 1)
    {f₁ f₂ : Fin n → PowerSeries S}
    (hf₁0 : ∀ j, PowerSeries.constantCoeff (f₁ j) = a₀ j)
    (hf₂0 : ∀ j, PowerSeries.constantCoeff (f₂ j) = a₀ j)
    (hsol₁ : ∀ i, MvPolynomial.aeval f₁ (G i) = 0)
    (hsol₂ : ∀ i, MvPolynomial.aeval f₂ (G i) = 0) :
    f₁ = f₂ := by
  have hcoeff : ∀ k : ℕ, ∀ j : Fin n,
      PowerSeries.coeff k (f₁ j) = PowerSeries.coeff k (f₂ j) := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      cases k with
      | zero =>
        intro j
        simp [PowerSeries.coeff_zero_eq_constantCoeff_apply, hf₁0 j, hf₂0 j]
      | succ k =>
        have hlt : ∀ j, ∀ r < k + 1, PowerSeries.coeff r (f₁ j) = PowerSeries.coeff r (f₂ j) :=
          fun j r hr => ih r hr j
        have hJ :
            (evalJacobian (fun t => MvPolynomial.map PowerSeries.constantCoeff (G t)) a₀).mulVec
              (fun j => PowerSeries.coeff (k + 1) (f₁ j) - PowerSeries.coeff (k + 1) (f₂ j)) =
              0 := by
          ext i
          have htaylor := powerSeries_coeff_aeval_add_X_pow (G i) (Nat.succ_pos k) f₁ f₂ hlt
          rw [hsol₁ i, hsol₂ i, map_zero] at htaylor
          have hf₂0_fn : (fun l => PowerSeries.constantCoeff (f₂ l)) = a₀ := funext hf₂0
          rw [hf₂0_fn] at htaylor
          simpa [evalJacobian, Matrix.mulVec, dotProduct] using htaylor.symm
        have hmul := congrArg L.mulVec hJ
        rw [Matrix.mulVec_mulVec, hL, Matrix.one_mulVec, Matrix.mulVec_zero] at hmul
        intro j
        exact sub_eq_zero.1 (congr_fun hmul j)
  ext j k
  exact hcoeff k j

/-- Substitution of free-coordinate power series `u : Fin d → PowerSeries S` into a system
`F : Fin m → MvPolynomial (Fin n) R` along a coordinate split `e : Fin m ⊕ Fin d ≃ Fin n`,
producing a `PowerSeries S`-coefficient polynomial system in the `m` dependent variables. -/
def substFreeSeries {m n d : ℕ} {S : Type*} [CommRing S] [Algebra R S]
    (F : Fin m → MvPolynomial (Fin n) R) (e : Fin m ⊕ Fin d ≃ Fin n)
    (u : Fin d → PowerSeries S) : Fin m → MvPolynomial (Fin m) (PowerSeries S) :=
  fun i =>
    MvPolynomial.aeval
      (fun j : Fin n =>
        match e.symm j with
        | Sum.inl i' => MvPolynomial.X i'
        | Sum.inr l => MvPolynomial.C (u l))
      (F i)

theorem aeval_substFreeSeries {m n d : ℕ} {S : Type*} [CommRing S] [Algebra R S]
    (F : Fin m → MvPolynomial (Fin n) R) (e : Fin m ⊕ Fin d ≃ Fin n)
    (u : Fin d → PowerSeries S) (v : Fin m → PowerSeries S) (i : Fin m) :
    MvPolynomial.aeval v (substFreeSeries F e u i) =
      MvPolynomial.aeval (fun j => Sum.elim v u (e.symm j)) (F i) := by
  let ψ : MvPolynomial (Fin m) (PowerSeries S) →ₐ[R] PowerSeries S :=
    (MvPolynomial.aeval v).restrictScalars R
  have hcomp := MvPolynomial.comp_aeval_apply
    (fun j : Fin n =>
      match e.symm j with
      | Sum.inl i' => (MvPolynomial.X i' : MvPolynomial (Fin m) (PowerSeries S))
      | Sum.inr l => MvPolynomial.C (u l)) ψ (F i)
  refine hcomp.trans ?_
  congr 1
  ext j
  cases h : e.symm j <;> simp [ψ, h]

theorem map_constantCoeff_substFreeSeries {m n d : ℕ} {S : Type*} [CommRing S] [Algebra R S]
    (F : Fin m → MvPolynomial (Fin n) R) (e : Fin m ⊕ Fin d ≃ Fin n)
    (u : Fin d → PowerSeries S) (i : Fin m) :
    MvPolynomial.map PowerSeries.constantCoeff (substFreeSeries F e u i) =
      MvPolynomial.aeval
        (fun j : Fin n =>
          match e.symm j with
          | Sum.inl i' => (MvPolynomial.X i' : MvPolynomial (Fin m) S)
          | Sum.inr l => MvPolynomial.C (PowerSeries.constantCoeff (u l)))
        (F i) := by
  let φ : MvPolynomial (Fin m) (PowerSeries S) →ₐ[R] MvPolynomial (Fin m) S :=
    { toRingHom := MvPolynomial.map PowerSeries.constantCoeff
      commutes' := fun r => by
        rw [IsScalarTower.algebraMap_apply R (PowerSeries S) (MvPolynomial (Fin m) (PowerSeries S)),
          IsScalarTower.algebraMap_apply R S (MvPolynomial (Fin m) S),
          IsScalarTower.algebraMap_apply R S (PowerSeries S)]
        simp [PowerSeries.algebraMap_eq] }
  have hcomp := MvPolynomial.comp_aeval_apply
    (fun j : Fin n =>
      match e.symm j with
      | Sum.inl i' => (MvPolynomial.X i' : MvPolynomial (Fin m) (PowerSeries S))
      | Sum.inr l => MvPolynomial.C (u l)) φ (F i)
  refine hcomp.trans ?_
  congr 1
  ext j
  cases h : e.symm j <;> simp [φ, h]

/-- Helper: partial derivative of `substFreeSeries` specialized at `t = 0` recovers the dependent
Jacobian submatrix `evalJacobianDep F e a₀`. -/
theorem evalJacobian_substFreeSeries_zero {m n d : ℕ} {S : Type*} [CommRing S] [Algebra R S]
    (F : Fin m → MvPolynomial (Fin n) R) (e : Fin m ⊕ Fin d ≃ Fin n)
    (a₀ : Fin n → S) (u : Fin d → PowerSeries S)
    (hu : ∀ l, PowerSeries.constantCoeff (u l) = a₀ (e (Sum.inr l))) :
    evalJacobian (fun t => MvPolynomial.map PowerSeries.constantCoeff (substFreeSeries F e u t))
        (fun i => a₀ (e (Sum.inl i))) =
      evalJacobianDep F e a₀ := by
  let g : Fin n → MvPolynomial (Fin m) S := fun j =>
    match e.symm j with
    | Sum.inl i' => MvPolynomial.X i'
    | Sum.inr l => MvPolynomial.C (PowerSeries.constantCoeff (u l))
  have hg_eval : ∀ j, MvPolynomial.aeval (fun i => a₀ (e (Sum.inl i))) (g j) = a₀ j := by
    intro j
    have hj := e.apply_symm_apply j
    rw [← hj]
    cases h : e.symm j with
    | inl i' => simp [g]
    | inr l => simp [g, hu l]
  ext i i'
  simp only [evalJacobian_apply, evalJacobianDep_apply, map_constantCoeff_substFreeSeries]
  have hmap : ∀ p : MvPolynomial (Fin n) R,
      MvPolynomial.aeval g p = MvPolynomial.aeval g (MvPolynomial.map (algebraMap R S) p) := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C r => simp
    | add p q hp hq => simp [map_add, hp, hq]
    | mul_X p j hp => simp [map_mul, hp]
  rw [hmap (F i), pderiv_aeval (R := S) g (MvPolynomial.map (algebraMap R S) (F i)) i']
  rw [map_sum]
  have hterm : ∀ j : Fin n,
      MvPolynomial.aeval (fun k => a₀ (e (Sum.inl k)))
        (MvPolynomial.aeval g (MvPolynomial.pderiv j (MvPolynomial.map (algebraMap R S) (F i))) *
          MvPolynomial.pderiv i' (g j)) =
      if j = e (Sum.inl i') then evalJacobian F a₀ i (e (Sum.inl i')) else 0 := by
    intro j
    rw [map_mul]
    by_cases hj : j = e (Sum.inl i')
    · subst hj
      have hpg : MvPolynomial.pderiv i' (g (e (Sum.inl i'))) = 1 := by simp [g]
      rw [hpg, map_one, mul_one, ite_eq_left rfl]
      rw [MvPolynomial.comp_aeval_apply]
      have hfun : (fun k => MvPolynomial.aeval (fun t => a₀ (e (Sum.inl t))) (g k)) = a₀ :=
        funext hg_eval
      rw [hfun, MvPolynomial.pderiv_map]
      simp only [evalJacobian_apply, MvPolynomial.aeval_def, MvPolynomial.eval₂_map]
      rfl
    · have hpg : MvPolynomial.pderiv i' (g j) = 0 := by
        dsimp only [g]
        cases h : e.symm j with
        | inl k =>
          have hne : k ≠ i' := by
            intro hk
            subst hk
            exact hj (e.symm.injective (by simp [h]))
          exact MvPolynomial.pderiv_X_of_ne hne
        | inr l =>
          exact MvPolynomial.pderiv_C
      rw [hpg, map_zero, mul_zero, ite_eq_right hj]
  simp_rw [hterm]
  simp

/-- **Parametric formal power series multivariate Hensel lifting**
(`hensel_powerSeries_lift_param`):
given `F : Fin m → MvPolynomial (Fin n) R`, a coordinate split `e : Fin m ⊕ Fin d ≃ Fin n`, a base
zero `a₀` of `F` over `S` where the `m × m` dependent Jacobian `evalJacobianDep F e a₀` is
invertible, and ANY prescribed free-coordinate power series `u : Fin d → PowerSeries S` with
`constantCoeff (u l) = a₀ (e (Sum.inr l))`, there exists a UNIQUE formal power series solution
`f : Fin n → PowerSeries S` of `F(f) = 0` with `constantCoeff (f j) = a₀ j` and
`f (e (Sum.inr l)) = u l`. -/
theorem hensel_powerSeries_lift_param {m n d : ℕ} {S : Type*} [CommRing S] [Algebra R S]
    (F : Fin m → MvPolynomial (Fin n) R) (e : Fin m ⊕ Fin d ≃ Fin n)
    (a₀ : Fin n → S) (B_dep : Matrix (Fin m) (Fin m) S)
    (ha₀ : ∀ i, evalSystem F a₀ i = 0)
    (hJB : evalJacobianDep F e a₀ * B_dep = 1) (hBJ : B_dep * evalJacobianDep F e a₀ = 1)
    (u : Fin d → PowerSeries S)
    (hu : ∀ l, PowerSeries.constantCoeff (u l) = a₀ (e (Sum.inr l))) :
    ∃! f : Fin n → PowerSeries S,
      (∀ j, PowerSeries.constantCoeff (f j) = a₀ j) ∧
      (∀ l, f (e (Sum.inr l)) = u l) ∧
      (∀ i, MvPolynomial.aeval f (F i) = 0) := by
  let G := substFreeSeries F e u
  let v₀ : Fin m → S := fun i => a₀ (e (Sum.inl i))
  have hG₀ : ∀ i,
      evalSystem (fun t => MvPolynomial.map PowerSeries.constantCoeff (G t)) v₀ i = 0 := by
    intro i
    simp only [evalSystem_apply, G, map_constantCoeff_substFreeSeries]
    let ψ : MvPolynomial (Fin m) S →ₐ[R] S := (MvPolynomial.aeval v₀).restrictScalars R
    change ψ _ = 0
    rw [MvPolynomial.comp_aeval_apply]
    have hfun : (fun j : Fin n =>
        ψ
          (match e.symm j with
          | Sum.inl i' => (MvPolynomial.X i' : MvPolynomial (Fin m) S)
          | Sum.inr l => MvPolynomial.C (PowerSeries.constantCoeff (u l)))) = a₀ := by
      ext j
      have hj := e.apply_symm_apply j
      rw [← hj]
      cases h : e.symm j with
      | inl i' => simp [ψ, v₀]
      | inr l => simp [ψ, hu l]
    rw [hfun]
    exact ha₀ i
  have hJG : evalJacobian (fun t => MvPolynomial.map PowerSeries.constantCoeff (G t)) v₀ =
      evalJacobianDep F e a₀ :=
    evalJacobian_substFreeSeries_zero F e a₀ u hu
  have hlift := hensel_powerSeries_lift G v₀ B_dep hG₀ (by rw [hJG]; exact hJB)
  let v := henselSeries G v₀ B_dep
  let f : Fin n → PowerSeries S := fun j => Sum.elim v u (e.symm j)
  refine ⟨f, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro j
    have hj := e.apply_symm_apply j
    rw [← hj]
    cases h : e.symm j with
    | inl i' => simp [f, v, v₀]
    | inr l => simp [f, hu l]
  · intro l
    simp [f]
  · intro i
    rw [← aeval_substFreeSeries F e u v i]
    exact hlift.2 i
  · rintro f' ⟨hf'0, hf'u, hf'sol⟩
    let v' : Fin m → PowerSeries S := fun i => f' (e (Sum.inl i))
    have hf'_eq : f' = fun j => Sum.elim v' u (e.symm j) := by
      ext j
      have hj := e.apply_symm_apply j
      rw [← hj]
      cases h : e.symm j with
      | inl i' => simp [v']
      | inr l => simp [hf'u l]
    have hv'sol : ∀ i, MvPolynomial.aeval v' (G i) = 0 := fun i => by
      rw [aeval_substFreeSeries, ← hf'_eq]
      exact hf'sol i
    have hv'_eq : v' = v :=
      hensel_powerSeries_lift_unique G v₀ B_dep (by rw [hJG]; exact hBJ)
        (fun i => hf'0 (e (Sum.inl i))) hlift.1 hv'sol hlift.2
    rw [hf'_eq, hv'_eq]

end MultivariateHensel

/-! ### Section 3: Algebraic Jet Rings `JetRing F N`, `jetEq_linear_top`, and Universal Property -/

section JetRings

variable {R : Type*} [CommRing R]

/-- The `N`-th jet polynomial ring `R[X_{j, k} | j < n, 0 ≤ k ≤ N]`. -/
abbrev JetPoly (R : Type*) [CommRing R] (n N : ℕ) : Type _ :=
  MvPolynomial (Fin n × Fin (N + 1)) R

/-- The universal `N`-jet substitution `j ↦ ∑_{k=0}^N X_{j,k} T^k ∈ (JetPoly R n N)[T]`. -/
def jetSubst (R : Type*) [CommRing R] (n N : ℕ) : Fin n → Polynomial (JetPoly R n N) :=
  fun j => ∑ k : Fin (N + 1), Polynomial.C (MvPolynomial.X (j, k)) * Polynomial.X ^ (k : ℕ)

/-- Exact coefficient formula for `jetSubst`. -/
theorem coeff_jetSubst {n N : ℕ} (j : Fin n) (r : ℕ) :
    (jetSubst R n N j).coeff r =
      if hr : r < N + 1 then MvPolynomial.X (j, ⟨r, hr⟩) else 0 := by
  unfold jetSubst
  change (Polynomial.lcoeff (JetPoly R n N) r) _ = _
  rw [map_sum]
  simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
    mul_ite, mul_one, mul_zero]
  by_cases hr : r < N + 1
  · rw [dite_eq_left hr]
    have hsum :
        (∑ k : Fin (N + 1), if r = (k : ℕ) then (MvPolynomial.X (j, k) : JetPoly R n N) else 0) =
          ∑ k : Fin (N + 1),
            if k = ⟨r, hr⟩ then (MvPolynomial.X (j, k) : JetPoly R n N) else 0 := by
      apply Finset.sum_congr rfl
      intro k _
      by_cases hk : k = ⟨r, hr⟩
      · subst hk
        simp
      · have hne : r ≠ (k : ℕ) := fun heq => hk (Fin.ext heq.symm)
        simp [hk, hne]
    rw [hsum, Finset.sum_ite_eq']
    simp
  · rw [dite_eq_right hr]
    apply Finset.sum_eq_zero
    intro k _
    have hne : r ≠ (k : ℕ) := fun heq => hr (heq ▸ k.isLt)
    simp [hne]

@[simp]
theorem coeff_jetSubst_fin {n N : ℕ} (j : Fin n) (k : Fin (N + 1)) :
    (jetSubst R n N j).coeff (k : ℕ) = MvPolynomial.X (j, k) := by
  rw [coeff_jetSubst, dite_eq_left k.isLt]

@[simp]
theorem coeff_zero_jetSubst {n N : ℕ} (j : Fin n) :
    (jetSubst R n N j).coeff 0 = MvPolynomial.X (j, 0) :=
  coeff_jetSubst_fin j 0

/-- The `k`-th jet equation `jetEq p k` of a polynomial `p : MvPolynomial (Fin n) R`,
defined as the coefficient of `T^k` in `p(jetSubst)`. -/
def jetEq {n N : ℕ} (p : MvPolynomial (Fin n) R) (k : Fin (N + 1)) : JetPoly R n N :=
  (MvPolynomial.aeval (jetSubst R n N) p).coeff (k : ℕ)

/-- Embedding `R[X_0, ..., X_{n-1}] →ₐ[R] JetPoly R n N` into the order-`0` variables `X_{j, 0}`. -/
def lowerEval {n N : ℕ} : MvPolynomial (Fin n) R →ₐ[R] JetPoly R n N :=
  MvPolynomial.rename fun j => (j, (0 : Fin (N + 1)))

@[simp]
theorem lowerEval_X {n N : ℕ} (j : Fin n) :
    lowerEval (R := R) (N := N) (MvPolynomial.X j) = MvPolynomial.X (j, 0) :=
  MvPolynomial.rename_X _ j

@[simp]
theorem jetEq_zero {n N : ℕ} (k : Fin (N + 1)) :
    jetEq (R := R) (n := n) (N := N) 0 k = 0 := by
  simp [jetEq]

theorem jetEq_add {n N : ℕ} (p q : MvPolynomial (Fin n) R) (k : Fin (N + 1)) :
    jetEq (p + q) k = jetEq p k + jetEq q k := by
  simp [jetEq]

theorem jetEq_neg {n N : ℕ} (p : MvPolynomial (Fin n) R) (k : Fin (N + 1)) :
    jetEq (-p) k = -jetEq p k := by
  simp [jetEq]

theorem jetEq_sub {n N : ℕ} (p q : MvPolynomial (Fin n) R) (k : Fin (N + 1)) :
    jetEq (p - q) k = jetEq p k - jetEq q k := by
  simp [jetEq]

theorem jetEq_smul {n N : ℕ} (r : R) (p : MvPolynomial (Fin n) R) (k : Fin (N + 1)) :
    jetEq (r • p) k = r • jetEq p k := by
  simp [jetEq]

@[simp]
theorem jetEq_X {n N : ℕ} (j : Fin n) (k : Fin (N + 1)) :
    jetEq (R := R) (n := n) (N := N) (MvPolynomial.X j) k = MvPolynomial.X (j, k) := by
  simp [jetEq]

theorem jetEq_C {n N : ℕ} (r : R) (k : Fin (N + 1)) :
    jetEq (R := R) (n := n) (N := N) (MvPolynomial.C r) k =
      if (k : ℕ) = 0 then MvPolynomial.C r else 0 := by
  simp only [jetEq, MvPolynomial.aeval_C]
  rw [IsScalarTower.algebraMap_apply R (JetPoly R n N) (Polynomial (JetPoly R n N))]
  simp [Polynomial.coeff_C]

/-- Order-`0` jet equation `jetEq p 0` coincides with `lowerEval p`. -/
theorem jetEq_zero_order {n N : ℕ} (p : MvPolynomial (Fin n) R) :
    jetEq (R := R) (n := n) (N := N) p 0 = lowerEval p := by
  rw [jetEq, Fin.val_zero, poly_coeff_zero_aeval]
  simp only [coeff_zero_jetSubst]
  induction p using MvPolynomial.induction_on with
  | C r => simp [lowerEval]
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p j hp => simp [map_mul, hp, lowerEval]

/-- Auxiliary lemma: `(aeval f p).coeff k` depends only on `(f j).coeff r` for `r ≤ k`. -/
theorem poly_coeff_aeval_eq_of_coeff_le {n : ℕ} {S : Type*} [CommRing S] [Algebra R S]
    (p : MvPolynomial (Fin n) R) (k : ℕ) (f g : Fin n → Polynomial S)
    (hfg : ∀ j, ∀ r ≤ k, (f j).coeff r = (g j).coeff r) :
    (MvPolynomial.aeval f p).coeff k = (MvPolynomial.aeval g p).coeff k := by
  let I : Ideal (Polynomial S) := Ideal.span {(Polynomial.X : Polynomial S) ^ (k + 1)}
  have hmem : ∀ j, f j - g j ∈ I := fun j =>
    poly_mem_span_X_pow_of_coeff_lt (k + 1) (f j - g j) fun r hr => by
      simp [hfg j r (Nat.le_of_lt_succ hr)]
  have hsub := aeval_sub_mem_of_sub_mem I p hmem
  have hzero := poly_coeff_eq_zero_of_mem_span_X_pow (Nat.lt_succ_self k) hsub
  rw [Polynomial.coeff_sub] at hzero
  exact sub_eq_zero.1 hzero

/-- Canonical inclusion of jet polynomial rings `JetPoly R n M →ₐ[R] JetPoly R n N` for `M ≤ N`,
sending `X (j, k)` to `X (j, Fin.castLE _ k)`. -/
def jetEmbedPoly {n M N : ℕ} (hMN : M ≤ N) : JetPoly R n M →ₐ[R] JetPoly R n N :=
  MvPolynomial.rename fun jk => (jk.1, Fin.castLE (Nat.succ_le_succ hMN) jk.2)

@[simp]
theorem jetEmbedPoly_X {n M N : ℕ} (hMN : M ≤ N) (j : Fin n) (k : Fin (M + 1)) :
    jetEmbedPoly (R := R) hMN (MvPolynomial.X (j, k)) =
      MvPolynomial.X (j, Fin.castLE (Nat.succ_le_succ hMN) k) :=
  MvPolynomial.rename_X _ (j, k)

theorem jetEmbedPoly_refl {n N : ℕ} :
    jetEmbedPoly (R := R) (n := n) (le_refl N) = AlgHom.id R (JetPoly R n N) := by
  apply MvPolynomial.algHom_ext
  rintro ⟨j, k⟩
  simp

theorem jetEmbedPoly_comp {n L M N : ℕ} (hLM : L ≤ M) (hMN : M ≤ N) :
    (jetEmbedPoly (R := R) (n := n) hMN).comp (jetEmbedPoly hLM) =
      jetEmbedPoly (le_trans hLM hMN) := by
  apply MvPolynomial.algHom_ext
  rintro ⟨j, k⟩
  simp

/-- Helper: applying a coefficient homomorphism `φ : A →ₐ[R] B` commutes with polynomial
evaluation and taking the `k`-th coefficient. -/
theorem map_coeff_aeval_poly {n : ℕ} {A B : Type*} [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] (φ : A →ₐ[R] B) (f : Fin n → Polynomial A)
    (p : MvPolynomial (Fin n) R) (k : ℕ) :
    φ ((MvPolynomial.aeval f p).coeff k) =
      (MvPolynomial.aeval (fun j => (f j).map φ.toRingHom) p).coeff k := by
  let ψ : Polynomial A →ₐ[R] Polynomial B := Polynomial.mapAlgHom φ
  have hcomp := MvPolynomial.comp_aeval_apply f ψ p
  have hcoeff : ∀ q : Polynomial A, φ (q.coeff k) = (ψ q).coeff k := fun q => by
    simp [ψ, Polynomial.coeff_map]
  rw [hcoeff, hcomp]
  rfl

/-- `jetEmbedPoly` sends `jetEq p k` at level `M` to `jetEq p (castLE k)` at level `N`. -/
theorem jetEmbedPoly_jetEq {n M N : ℕ} (hMN : M ≤ N) (p : MvPolynomial (Fin n) R)
    (k : Fin (M + 1)) :
    jetEmbedPoly hMN (jetEq p k) = jetEq p (Fin.castLE (Nat.succ_le_succ hMN) k) := by
  unfold jetEq
  rw [map_coeff_aeval_poly]
  apply poly_coeff_aeval_eq_of_coeff_le p (k : ℕ)
  intro j r hr
  have hrM : r < M + 1 := Nat.lt_of_le_of_lt hr k.isLt
  have hrN : r < N + 1 := Nat.lt_of_lt_of_le hrM (Nat.succ_le_succ hMN)
  rw [Polynomial.coeff_map, coeff_jetSubst, dite_eq_left hrM, coeff_jetSubst, dite_eq_left hrN]
  exact jetEmbedPoly_X hMN j ⟨r, hrM⟩

/-! #### 3.1 Fundamental Top-Order Linearity Theorem (`jetEq_linear_top`) -/

/-- Truncated universal jet substitution retaining only variables of order strictly less than
`k`. -/
def jetLowerSubst (R : Type*) [CommRing R] (n N k : ℕ) : Fin n → Polynomial (JetPoly R n N) :=
  fun j =>
    ∑ r : Fin (N + 1),
      if (r : ℕ) < k then Polynomial.C (MvPolynomial.X (j, r)) * Polynomial.X ^ (r : ℕ) else 0

theorem coeff_jetLowerSubst {n N k : ℕ} (j : Fin n) (m : ℕ) :
    (jetLowerSubst R n N k j).coeff m =
      if hm : m < N + 1 then if m < k then MvPolynomial.X (j, ⟨m, hm⟩) else 0 else 0 := by
  unfold jetLowerSubst
  change (Polynomial.lcoeff (JetPoly R n N) m) _ = _
  rw [map_sum]
  simp only [Polynomial.lcoeff_apply]
  by_cases hm : m < N + 1
  · rw [dite_eq_left hm]
    have hsum :
        (∑ r : Fin (N + 1),
            (if (r : ℕ) < k then
              Polynomial.C (MvPolynomial.X (j, r)) * Polynomial.X ^ (r : ℕ)
            else (0 : Polynomial (JetPoly R n N))).coeff m) =
          ∑ r : Fin (N + 1),
            if r = ⟨m, hm⟩ then (if m < k then MvPolynomial.X (j, r) else 0) else 0 := by
      apply Finset.sum_congr rfl
      intro r _
      by_cases hrm : r = ⟨m, hm⟩
      · subst hrm
        by_cases hmk : m < k <;> simp [hmk]
      · have hne : m ≠ (r : ℕ) := fun heq => hrm (Fin.ext heq.symm)
        by_cases hrk : (r : ℕ) < k <;> simp [hrm, hrk, hne]
    rw [hsum, Finset.sum_ite_eq']
    simp
  · rw [dite_eq_right hm]
    apply Finset.sum_eq_zero
    intro r _
    have hne : m ≠ (r : ℕ) := fun heq => hm (heq ▸ r.isLt)
    by_cases hrk : (r : ℕ) < k <;> simp [hrk, hne]

/-- The lower-order (nonlinear) part of the `k`-th jet equation `jetEq p k`, depending only on
variables `X_{j, r}` with `r < k`. -/
def jetLowerTerm {n N : ℕ} (p : MvPolynomial (Fin n) R) (k : Fin (N + 1)) : JetPoly R n N :=
  (MvPolynomial.aeval (jetLowerSubst R n N (k : ℕ)) p).coeff (k : ℕ)

/-- **Fundamental Top-Order Linearity Theorem (`jetEq_linear_top`)**: for every `k ≥ 1`,
`jetEq p k = ∑ j, lowerEval (pderiv j p) * X (j, k) + jetLowerTerm p k`,
where `jetLowerTerm p k` involves only variables of order `< k`. -/
theorem jetEq_linear_top {n N : ℕ} (p : MvPolynomial (Fin n) R)
    (k : Fin (N + 1)) (hk : 0 < (k : ℕ)) :
    jetEq p k =
      (∑ j : Fin n, lowerEval (MvPolynomial.pderiv j p) * MvPolynomial.X (j, k)) +
        jetLowerTerm p k := by
  have hfg : ∀ j, ∀ r < (k : ℕ),
      (jetSubst R n N j).coeff r = (jetLowerSubst R n N (k : ℕ) j).coeff r := by
    intro j r hr
    have hrN : r < N + 1 := Nat.lt_trans hr k.isLt
    rw [coeff_jetSubst, dite_eq_left hrN, coeff_jetLowerSubst, dite_eq_left hrN, ite_eq_left hr]
  have htaylor := poly_coeff_aeval_add_X_pow p hk (jetSubst R n N) (jetLowerSubst R n N (k : ℕ)) hfg
  have hlow0 : (fun l => (jetLowerSubst R n N (k : ℕ) l).coeff 0) =
      fun l => (MvPolynomial.X (l, (0 : Fin (N + 1))) : JetPoly R n N) := by
    ext l
    rw [coeff_jetLowerSubst, dite_eq_left (Nat.succ_pos N), ite_eq_left hk]
    rfl
  have hdiff : ∀ j,
      (jetSubst R n N j).coeff (k : ℕ) - (jetLowerSubst R n N (k : ℕ) j).coeff (k : ℕ) =
        MvPolynomial.X (j, k) := by
    intro j
    rw [coeff_jetSubst_fin, coeff_jetLowerSubst, dite_eq_left k.isLt, ite_eq_right (lt_irrefl _),
      sub_zero]
  have hlowEval : ∀ q : MvPolynomial (Fin n) R,
      MvPolynomial.aeval (fun l => (MvPolynomial.X (l, (0 : Fin (N + 1))) : JetPoly R n N)) q =
        lowerEval q := by
    intro q
    induction q using MvPolynomial.induction_on with
    | C r => simp [lowerEval]
    | add q₁ q₂ h₁ h₂ => simp [map_add, h₁, h₂]
    | mul_X q₁ j h₁ => simp [map_mul, h₁, lowerEval]
  unfold jetEq jetLowerTerm
  rw [htaylor, hlow0]
  simp_rw [hdiff, hlowEval]
  rw [add_comm]

/-- `jetLowerTerm p k` lies in the `R`-subalgebra of `JetPoly R n N` generated by variables of
order strictly less than `k`. -/
theorem jetLowerTerm_mem_lowerSubalgebra {n N : ℕ} (p : MvPolynomial (Fin n) R)
    (k : Fin (N + 1)) :
    jetLowerTerm p k ∈
      Algebra.adjoin R
        { x : JetPoly R n N | ∃ (j : Fin n) (r : Fin (N + 1)), (r : ℕ) < (k : ℕ) ∧
            x = MvPolynomial.X (j, r) } := by
  set A : Subalgebra R (JetPoly R n N) :=
    Algebra.adjoin R
      { x : JetPoly R n N | ∃ (j : Fin n) (r : Fin (N + 1)), (r : ℕ) < (k : ℕ) ∧
          x = MvPolynomial.X (j, r) }
  let g : Fin n → Polynomial A := fun j =>
    ∑ r : Fin (N + 1),
      if hr : (r : ℕ) < (k : ℕ) then
        Polynomial.C ⟨MvPolynomial.X (j, r), Algebra.subset_adjoin ⟨j, r, hr, rfl⟩⟩ *
          Polynomial.X ^ (r : ℕ)
      else 0
  have hmap : ∀ j, (g j).map A.val.toRingHom = jetLowerSubst R n N (k : ℕ) j := by
    intro j
    dsimp only [g, jetLowerSubst]
    rw [Polynomial.map_sum]
    apply Finset.sum_congr rfl
    intro r _
    by_cases hr : (r : ℕ) < (k : ℕ)
    · rw [dite_eq_left hr, ite_eq_left hr]
      simp
    · rw [dite_eq_right hr, ite_eq_right hr]
      simp
  have hval := map_coeff_aeval_poly A.val g p (k : ℕ)
  simp_rw [hmap] at hval
  change ((MvPolynomial.aeval (jetLowerSubst R n N (k : ℕ)) p).coeff (k : ℕ)) ∈ A
  rw [← hval]
  exact ((MvPolynomial.aeval g p).coeff (k : ℕ)).property

/-- Lower-order term at order `N + 1` computed directly inside the level-`N` polynomial ring
`JetPoly R n N`. -/
def jetLowerTermPrev {n : ℕ} (p : MvPolynomial (Fin n) R) (N : ℕ) : JetPoly R n N :=
  (MvPolynomial.aeval (jetSubst R n N) p).coeff (N + 1)

/-- **Top-order linearity at `Fin.last (N + 1)`**: inside `JetPoly R n (N + 1)`, the top jet
equation `jetEq p (Fin.last (N + 1))` equals
`∑ j, lowerEval (pderiv j p) * X (j, last) + jetEmbedPoly (le_succ N) (jetLowerTermPrev p N)`. -/
theorem jetEq_linear_top_last {n : ℕ} (p : MvPolynomial (Fin n) R) (N : ℕ) :
    jetEq (R := R) (n := n) (N := N + 1) p (Fin.last (N + 1)) =
      (∑ j : Fin n,
          lowerEval (MvPolynomial.pderiv j p) * MvPolynomial.X (j, Fin.last (N + 1))) +
        jetEmbedPoly (Nat.le_succ N) (jetLowerTermPrev p N) := by
  have htop := jetEq_linear_top (N := N + 1) p (Fin.last (N + 1)) (Nat.succ_pos N)
  rw [htop]
  congr 1
  unfold jetLowerTerm jetLowerTermPrev
  rw [map_coeff_aeval_poly]
  apply poly_coeff_aeval_eq_of_coeff_le p (N + 1)
  intro j r hr
  rw [Polynomial.coeff_map, coeff_jetLowerSubst, coeff_jetSubst]
  have hrN2 : r < N + 2 := Nat.lt_succ_of_le hr
  rw [dite_eq_left hrN2, Fin.val_last]
  by_cases hrN1 : r < N + 1
  · rw [ite_eq_left hrN1, dite_eq_left hrN1]
    exact (jetEmbedPoly_X (Nat.le_succ N) j ⟨r, hrN1⟩).symm
  · rw [ite_eq_right hrN1, dite_eq_right hrN1, map_zero]

/-! #### 3.2 Algebraic Jet Rings `JetRing F N`, Transitions, Augmentation, and Universal Property -/

/-- The `N`-th jet ideal of `F : Fin m → MvPolynomial (Fin n) R` in `JetPoly R n N`, generated by
all jet equations `jetEq (F i) k` for `i : Fin m` and `k : Fin (N + 1)`. -/
def jetIdeal {m n : ℕ} (F : Fin m → MvPolynomial (Fin n) R) (N : ℕ) : Ideal (JetPoly R n N) :=
  Ideal.span { p : JetPoly R n N | ∃ (i : Fin m) (k : Fin (N + 1)), p = jetEq (F i) k }

/-- The `N`-th algebraic jet ring `JetRing F N := JetPoly R n N ⧸ jetIdeal F N`. -/
abbrev JetRing {m n : ℕ} (F : Fin m → MvPolynomial (Fin n) R) (N : ℕ) : Type _ :=
  JetPoly R n N ⧸ jetIdeal F N

/-- Canonical quotient `R`-algebra homomorphism `JetPoly R n N →ₐ[R] JetRing F N`. -/
def jetRingMk {m n : ℕ} (F : Fin m → MvPolynomial (Fin n) R) (N : ℕ) :
    JetPoly R n N →ₐ[R] JetRing F N :=
  Ideal.Quotient.mkₐ R (jetIdeal F N)

/-- The image of the jet variable `X_{j, k}` in `JetRing F N`. -/
def jetRingVar {m n : ℕ} (F : Fin m → MvPolynomial (Fin n) R) (N : ℕ)
    (j : Fin n) (k : Fin (N + 1)) : JetRing F N :=
  jetRingMk F N (MvPolynomial.X (j, k))

theorem jetEq_mem_jetIdeal {m n : ℕ} (F : Fin m → MvPolynomial (Fin n) R) (N : ℕ)
    (i : Fin m) (k : Fin (N + 1)) :
    jetEq (F i) k ∈ jetIdeal F N :=
  Ideal.subset_span ⟨i, k, rfl⟩

@[simp]
theorem jetRingMk_jetEq {m n : ℕ} (F : Fin m → MvPolynomial (Fin n) R) (N : ℕ)
    (i : Fin m) (k : Fin (N + 1)) :
    jetRingMk F N (jetEq (F i) k) = 0 :=
  (Ideal.Quotient.eq_zero_iff_mem).2 (jetEq_mem_jetIdeal F N i k)

theorem jetRingMk_surjective {m n : ℕ} (F : Fin m → MvPolynomial (Fin n) R) (N : ℕ) :
    Function.Surjective (jetRingMk F N) :=
  Ideal.Quotient.mk_surjective

/-- Universal lift of an `R`-algebra homomorphism out of `JetRing F N`. -/
def jetRingLift {m n : ℕ} {S : Type*} [CommRing S] [Algebra R S]
    (F : Fin m → MvPolynomial (Fin n) R) (N : ℕ) (φ : JetPoly R n N →ₐ[R] S)
    (hφ : ∀ i k, φ (jetEq (F i) k) = 0) : JetRing F N →ₐ[R] S :=
  Ideal.Quotient.liftₐ (jetIdeal F N) φ fun p hp => by
    have hle : jetIdeal F N ≤ RingHom.ker φ.toRingHom := by
      rw [jetIdeal, Ideal.span_le]
      rintro _ ⟨i, k, rfl⟩
      exact hφ i k
    exact hle hp

@[simp]
theorem jetRingLift_mk {m n : ℕ} {S : Type*} [CommRing S] [Algebra R S]
    (F : Fin m → MvPolynomial (Fin n) R) (N : ℕ) (φ : JetPoly R n N →ₐ[R] S)
    (hφ : ∀ i k, φ (jetEq (F i) k) = 0) (p : JetPoly R n N) :
    jetRingLift F N φ hφ (jetRingMk F N p) = φ p :=
  rfl

theorem jetRing_algHom_ext {m n : ℕ} {S : Type*} [CommRing S] [Algebra R S]
    (F : Fin m → MvPolynomial (Fin n) R) (N : ℕ) {φ ψ : JetRing F N →ₐ[R] S}
    (h : ∀ j k, φ (jetRingVar F N j k) = ψ (jetRingVar F N j k)) :
    φ = ψ := by
  have hcomp : φ.comp (jetRingMk F N) = ψ.comp (jetRingMk F N) := by
    apply MvPolynomial.algHom_ext
    rintro ⟨j, k⟩
    exact h j k
  ext x
  obtain ⟨p, rfl⟩ := jetRingMk_surjective F N x
  exact AlgHom.congr_fun hcomp p

/-- Canonical transition homomorphism `JetRing F M →ₐ[R] JetRing F N` for `M ≤ N` (pullback of
geometric jet truncation `J_N(V) → J_M(V)`). -/
def jetTransition {m n M N : ℕ} (F : Fin m → MvPolynomial (Fin n) R) (hMN : M ≤ N) :
    JetRing F M →ₐ[R] JetRing F N :=
  jetRingLift F M ((jetRingMk F N).comp (jetEmbedPoly hMN)) fun i k => by
    simp only [AlgHom.comp_apply, jetEmbedPoly_jetEq, jetRingMk_jetEq]

@[simp]
theorem jetTransition_mk {m n M N : ℕ} (F : Fin m → MvPolynomial (Fin n) R) (hMN : M ≤ N)
    (p : JetPoly R n M) :
    jetTransition F hMN (jetRingMk F M p) = jetRingMk F N (jetEmbedPoly hMN p) :=
  rfl

@[simp]
theorem jetTransition_var {m n M N : ℕ} (F : Fin m → MvPolynomial (Fin n) R) (hMN : M ≤ N)
    (j : Fin n) (k : Fin (M + 1)) :
    jetTransition F hMN (jetRingVar F M j k) =
      jetRingVar F N j (Fin.castLE (Nat.succ_le_succ hMN) k) := by
  simp [jetRingVar]

theorem jetTransition_refl {m n N : ℕ} (F : Fin m → MvPolynomial (Fin n) R) :
    jetTransition F (le_refl N) = AlgHom.id R (JetRing F N) := by
  apply jetRing_algHom_ext
  intro j k
  simp

theorem jetTransition_comp {m n L M N : ℕ} (F : Fin m → MvPolynomial (Fin n) R)
    (hLM : L ≤ M) (hMN : M ≤ N) :
    (jetTransition F hMN).comp (jetTransition F hLM) = jetTransition F (le_trans hLM hMN) := by
  apply jetRing_algHom_ext
  intro j k
  simp

/-- Constant-arc augmentation `JetRing F N →ₐ[R] JetRing F 0` sending all higher-order jet
variables `X_{j, k}` (`k ≥ 1`) to `0` and `X_{j, 0}` to `X_{j, 0}`. -/
def jetAugment {m n N : ℕ} (F : Fin m → MvPolynomial (Fin n) R) :
    JetRing F N →ₐ[R] JetRing F 0 :=
  jetRingLift F N
    (MvPolynomial.aeval fun jk : Fin n × Fin (N + 1) =>
      if (jk.2 : ℕ) = 0 then jetRingVar F 0 jk.1 0 else 0)
    fun i k => by
      let ψ : JetPoly R n N →ₐ[R] JetRing F 0 :=
        MvPolynomial.aeval fun jk : Fin n × Fin (N + 1) =>
          if (jk.2 : ℕ) = 0 then jetRingVar F 0 jk.1 0 else 0
      change ψ (jetEq (F i) k) = 0
      unfold jetEq
      rw [map_coeff_aeval_poly]
      have hconst : ∀ j : Fin n,
          (jetSubst R n N j).map ψ.toRingHom = Polynomial.C (jetRingVar F 0 j 0) := by
        intro j
        ext r
        rw [Polynomial.coeff_map, coeff_jetSubst, Polynomial.coeff_C]
        by_cases hr0 : r = 0
        · subst hr0
          rw [dite_eq_left (Nat.succ_pos N), ite_eq_left rfl]
          simp [ψ]
        · rw [ite_eq_right hr0]
          by_cases hrN : r < N + 1
          · rw [dite_eq_left hrN]
            simp [ψ, hr0]
          · rw [dite_eq_right hrN, map_zero]
      simp_rw [hconst]
      have haevalC :
          MvPolynomial.aeval (fun j : Fin n => Polynomial.C (jetRingVar F 0 j 0)) (F i) =
            Polynomial.C (MvPolynomial.aeval (fun j : Fin n => jetRingVar F 0 j 0) (F i)) := by
        exact (MvPolynomial.comp_aeval_apply (fun j : Fin n => jetRingVar F 0 j 0)
          (Polynomial.CAlgHom (R := R) (A := JetRing F 0)) (F i)).symm
      rw [haevalC, Polynomial.coeff_C]
      by_cases hk0 : (k : ℕ) = 0
      · rw [ite_eq_left hk0]
        have h0 : MvPolynomial.aeval (fun j : Fin n => jetRingVar F 0 j 0) (F i) =
            jetRingMk F 0 (jetEq (F i) 0) := by
          rw [jetEq_zero_order]
          exact (MvPolynomial.comp_aeval_apply (fun j => (MvPolynomial.X (j, 0) : JetPoly R n 0))
            (jetRingMk F 0) (F i)).symm.trans (by
            congr 1
            induction (F i) using MvPolynomial.induction_on with
            | C r => simp [lowerEval]
            | add p q hp hq => simp [map_add, hp, hq]
            | mul_X p j hp => simp [map_mul, hp, lowerEval])
        rw [h0, jetRingMk_jetEq]
      · rw [ite_eq_right hk0]

theorem jetAugment_comp_transition {m n N : ℕ} (F : Fin m → MvPolynomial (Fin n) R) :
    (jetAugment (N := N) F).comp (jetTransition F (Nat.zero_le N)) =
      AlgHom.id R (JetRing F 0) := by
  apply jetRing_algHom_ext
  intro j k
  obtain rfl : k = 0 := Fin.eq_zero k
  simp [jetAugment, jetRingVar]

/-- The `0`-th jet ring `JetRing F 0` is canonically `R`-algebra isomorphic to the coordinate ring
`MvPolynomial (Fin n) R ⧸ Ideal.span (Set.range F)`. -/
def jetRingZeroEquiv {m n : ℕ} (F : Fin m → MvPolynomial (Fin n) R) :
    JetRing F 0 ≃ₐ[R] MvPolynomial (Fin n) R ⧸ Ideal.span (Set.range F) :=
  let toCoord : JetRing F 0 →ₐ[R] MvPolynomial (Fin n) R ⧸ Ideal.span (Set.range F) :=
    jetRingLift F 0
      ((Ideal.Quotient.mkₐ R (Ideal.span (Set.range F))).comp (MvPolynomial.rename Prod.fst))
      fun i k => by
        obtain rfl : k = 0 := Fin.eq_zero k
        rw [AlgHom.comp_apply, jetEq_zero_order]
        have hren : MvPolynomial.rename Prod.fst (lowerEval (R := R) (N := 0) (F i)) = F i := by
          change MvPolynomial.rename Prod.fst
            (MvPolynomial.rename (fun j => (j, (0 : Fin 1))) (F i)) = F i
          rw [MvPolynomial.rename_rename]
          exact AlgHom.congr_fun MvPolynomial.rename_id (F i)
        rw [hren]
        exact (Ideal.Quotient.eq_zero_iff_mem).2 (Ideal.subset_span ⟨i, rfl⟩)
  let fromCoord : MvPolynomial (Fin n) R ⧸ Ideal.span (Set.range F) →ₐ[R] JetRing F 0 :=
    Ideal.Quotient.liftₐ (Ideal.span (Set.range F))
      ((jetRingMk F 0).comp (lowerEval (R := R) (N := 0))) fun p hp => by
        have hle : Ideal.span (Set.range F) ≤
            RingHom.ker ((jetRingMk F 0).comp (lowerEval (R := R) (N := 0))).toRingHom := by
          rw [Ideal.span_le]
          rintro _ ⟨i, rfl⟩
          change jetRingMk F 0 (lowerEval (F i)) = 0
          rw [← jetEq_zero_order]
          exact jetRingMk_jetEq F 0 i 0
        exact hle hp
  AlgEquiv.ofAlgHom toCoord fromCoord
    (by
      ext x
      obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
      change toCoord (fromCoord (Ideal.Quotient.mk (Ideal.span (Set.range F)) p)) =
        Ideal.Quotient.mk (Ideal.span (Set.range F)) p
      have hf : fromCoord (Ideal.Quotient.mk (Ideal.span (Set.range F)) p) =
          jetRingMk F 0 (lowerEval p) := rfl
      rw [hf]
      have ht : toCoord (jetRingMk F 0 (lowerEval p)) =
          Ideal.Quotient.mk (Ideal.span (Set.range F))
            (MvPolynomial.rename Prod.fst (lowerEval p)) := rfl
      rw [ht]
      congr 1
      change MvPolynomial.rename Prod.fst (MvPolynomial.rename (fun j => (j, (0 : Fin 1))) p) = p
      rw [MvPolynomial.rename_rename]
      exact AlgHom.congr_fun MvPolynomial.rename_id p)
    (by
      apply jetRing_algHom_ext
      intro j k
      obtain rfl : k = 0 := Fin.eq_zero k
      change fromCoord (toCoord (jetRingVar F 0 j 0)) = jetRingVar F 0 j 0
      have ht : toCoord (jetRingVar F 0 j 0) =
          Ideal.Quotient.mk (Ideal.span (Set.range F)) (MvPolynomial.X j) := by
        change Ideal.Quotient.mk (Ideal.span (Set.range F))
          (MvPolynomial.rename Prod.fst (MvPolynomial.X (j, (0 : Fin 1)))) = _
        rw [MvPolynomial.rename_X]
      rw [ht]
      change jetRingMk F 0 (lowerEval (MvPolynomial.X j)) = jetRingVar F 0 j 0
      rw [lowerEval_X]
      rfl)

/-! #### 3.3 Truncated Polynomial Rings `TruncPoly S N` and Universal Property `jetRingHomEquiv` -/

/-- The truncated polynomial ring `S[T] / (T^{N+1})`. -/
abbrev TruncPoly (S : Type*) [CommRing S] (N : ℕ) : Type _ :=
  Polynomial S ⧸ Ideal.span {(Polynomial.X : Polynomial S) ^ (N + 1)}

/-- Canonical quotient `R`-algebra map `Polynomial S →ₐ[R] TruncPoly S N`. -/
def truncPolyMk {S : Type*} [CommRing S] [Algebra R S] (N : ℕ) :
    Polynomial S →ₐ[R] TruncPoly S N :=
  Ideal.Quotient.mkₐ R (Ideal.span {(Polynomial.X : Polynomial S) ^ (N + 1)})

/-- Coefficient extraction `TruncPoly S N →ₗ[R] S` at order `k : Fin (N + 1)`, well-defined since
multiples of `T^{N+1}` have zero coefficients in degrees `≤ N`. -/
def truncPolyCoeff {S : Type*} [CommRing S] [Algebra R S] (N : ℕ) (k : Fin (N + 1)) :
    TruncPoly S N →ₗ[R] S :=
  Submodule.liftQ (Ideal.span {(Polynomial.X : Polynomial S) ^ (N + 1)} |>.restrictScalars R)
    ((Polynomial.lcoeff S (k : ℕ)).restrictScalars R)
    fun _ hf => poly_coeff_eq_zero_of_mem_span_X_pow k.isLt hf

@[simp]
theorem truncPolyCoeff_mk {S : Type*} [CommRing S] [Algebra R S] (N : ℕ) (k : Fin (N + 1))
    (f : Polynomial S) :
    truncPolyCoeff (R := R) N k (truncPolyMk (R := R) N f) = f.coeff (k : ℕ) :=
  rfl

/-- Extensionality in `TruncPoly S N`: two truncated polynomials are equal iff all their
coefficients of order `0 ≤ k ≤ N` agree. -/
theorem truncPoly_ext {S : Type*} [CommRing S] [Algebra R S] {N : ℕ}
    {x y : TruncPoly S N} (h : ∀ k : Fin (N + 1), truncPolyCoeff (R := R) N k x =
      truncPolyCoeff (R := R) N k y) :
    x = y := by
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective y
  apply Ideal.Quotient.eq.2
  apply poly_mem_span_X_pow_of_coeff_lt (N + 1)
  intro r hr
  rw [Polynomial.coeff_sub]
  exact sub_eq_zero.2 (h ⟨r, hr⟩)

/-- Helper: extracting the `k`-th coefficient of a finite polynomial `∑ r, C (c r) * X ^ r`. -/
theorem coeff_sum_C_mul_X_pow {S : Type*} [CommRing S] {N : ℕ} (c : Fin (N + 1) → S)
    (k : Fin (N + 1)) :
    (∑ r : Fin (N + 1), Polynomial.C (c r) * Polynomial.X ^ (r : ℕ)).coeff (k : ℕ) = c k := by
  change (Polynomial.lcoeff S (k : ℕ)) _ = _
  rw [map_sum]
  simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
    mul_ite, mul_one, mul_zero]
  have hsum :
      (∑ r : Fin (N + 1), if (k : ℕ) = (r : ℕ) then c r else 0) =
        ∑ r : Fin (N + 1), if r = k then c r else 0 := by
    apply Finset.sum_congr rfl
    intro r _
    by_cases h : r = k
    · subst h; simp
    · have hne : (k : ℕ) ≠ (r : ℕ) := fun heq => h (Fin.ext heq.symm)
      simp [h, hne]
  rw [hsum, Finset.sum_ite_eq']
  simp

/-- Canonical `R`-linear isomorphism `TruncPoly S N ≃ₗ[R] (Fin (N + 1) → S)`. -/
def truncPolyEquivPi {S : Type*} [CommRing S] [Algebra R S] (N : ℕ) :
    TruncPoly S N ≃ₗ[R] (Fin (N + 1) → S) where
  toFun x k := truncPolyCoeff (R := R) N k x
  invFun c :=
    truncPolyMk (R := R) N
      (∑ k : Fin (N + 1), Polynomial.C (c k) * Polynomial.X ^ (k : ℕ))
  map_add' x y := by ext k; simp
  map_smul' r x := by ext k; simp
  left_inv x := by
    apply truncPoly_ext (R := R)
    intro k
    rw [truncPolyCoeff_mk, coeff_sum_C_mul_X_pow]
  right_inv c := by
    ext k
    dsimp only
    rw [truncPolyCoeff_mk, coeff_sum_C_mul_X_pow]

/-- Truncation `R`-algebra homomorphism `TruncPoly S N →ₐ[R] TruncPoly S M` for `M ≤ N`. -/
def truncPolyTrunc {S : Type*} [CommRing S] [Algebra R S] {M N : ℕ} (hMN : M ≤ N) :
    TruncPoly S N →ₐ[R] TruncPoly S M :=
  Ideal.Quotient.liftₐ (Ideal.span {(Polynomial.X : Polynomial S) ^ (N + 1)})
    (truncPolyMk (R := R) M)
    fun f hf => by
      have hle : Ideal.span {(Polynomial.X : Polynomial S) ^ (N + 1)} ≤
          Ideal.span {(Polynomial.X : Polynomial S) ^ (M + 1)} := by
        rw [Ideal.span_singleton_le_span_singleton]
        exact pow_dvd_pow Polynomial.X (Nat.succ_le_succ hMN)
      exact (Ideal.Quotient.eq_zero_iff_mem).2 (hle hf)

@[simp]
theorem truncPolyCoeff_truncPolyTrunc {S : Type*} [CommRing S] [Algebra R S] {M N : ℕ}
    (hMN : M ≤ N) (x : TruncPoly S N) (k : Fin (M + 1)) :
    truncPolyCoeff (R := R) M k (truncPolyTrunc (R := R) hMN x) =
      truncPolyCoeff (R := R) N (Fin.castLE (Nat.succ_le_succ hMN) k) x := by
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
  rfl

/-- An `(S[T]/(T^{N+1}))`-valued point of `V(F)`. -/
abbrev JetPoint {m n : ℕ} (F : Fin m → MvPolynomial (Fin n) R) (N : ℕ)
    (S : Type*) [CommRing S] [Algebra R S] : Type _ :=
  { a : Fin n → TruncPoly S N // ∀ i : Fin m, MvPolynomial.aeval a (F i) = 0 }

/-- **Universal property of the `N`-th jet ring (`jetRingHomEquiv`)**:
`R`-algebra homomorphisms `JetRing F N →ₐ[R] S` correspond bijectively to
`(S[T]/(T^{N+1}))`-valued points of `V(F)`. -/
def jetRingHomEquiv {m n : ℕ} (F : Fin m → MvPolynomial (Fin n) R) (N : ℕ)
    (S : Type*) [CommRing S] [Algebra R S] :
    (JetRing F N →ₐ[R] S) ≃ JetPoint F N S where
  toFun φ :=
    ⟨fun j =>
        truncPolyMk (R := R) N
          (∑ k : Fin (N + 1), Polynomial.C (φ (jetRingVar F N j k)) * Polynomial.X ^ (k : ℕ)),
      fun i => by
        let f : Fin n → Polynomial S := fun j =>
          ∑ k : Fin (N + 1), Polynomial.C (φ (jetRingVar F N j k)) * Polynomial.X ^ (k : ℕ)
        have hcomp :
            MvPolynomial.aeval (fun j => truncPolyMk (R := R) N (f j)) (F i) =
              truncPolyMk (R := R) N (MvPolynomial.aeval f (F i)) :=
          (MvPolynomial.comp_aeval_apply f (truncPolyMk (R := R) N) (F i)).symm
        rw [hcomp]
        apply truncPoly_ext (R := R)
        intro k
        rw [truncPolyCoeff_mk, map_zero]
        have hf : ∀ j, (jetSubst R n N j).map (φ.comp (jetRingMk F N)).toRingHom = f j := by
          intro j
          dsimp only [jetSubst, f]
          rw [Polynomial.map_sum]
          apply Finset.sum_congr rfl
          intro r _
          simp [jetRingVar]
        have hval := map_coeff_aeval_poly (φ.comp (jetRingMk F N)) (jetSubst R n N) (F i) (k : ℕ)
        simp_rw [hf] at hval
        rw [← hval, AlgHom.comp_apply]
        change φ (jetRingMk F N (jetEq (F i) k)) = 0
        rw [jetRingMk_jetEq, map_zero]⟩
  invFun a :=
    jetRingLift F N
      (MvPolynomial.aeval fun jk : Fin n × Fin (N + 1) =>
        truncPolyCoeff (R := R) N jk.2 (a.val jk.1))
      fun i k => by
        let ψ : JetPoly R n N →ₐ[R] S :=
          MvPolynomial.aeval fun jk : Fin n × Fin (N + 1) =>
            truncPolyCoeff (R := R) N jk.2 (a.val jk.1)
        change ψ (jetEq (F i) k) = 0
        unfold jetEq
        rw [map_coeff_aeval_poly]
        let f : Fin n → Polynomial S := fun j => (jetSubst R n N j).map ψ.toRingHom
        have ha : ∀ j, truncPolyMk (R := R) N (f j) = a.val j := by
          intro j
          apply truncPoly_ext (R := R)
          intro r
          rw [truncPolyCoeff_mk]
          simp [f, Polynomial.coeff_map, ψ]
        have hcomp :
            truncPolyMk (R := R) N (MvPolynomial.aeval f (F i)) =
              MvPolynomial.aeval a.val (F i) := by
          rw [MvPolynomial.comp_aeval_apply]
          simp_rw [ha]
        have hzero :
            truncPolyCoeff (R := R) N k (truncPolyMk (R := R) N (MvPolynomial.aeval f (F i))) =
              0 := by
          rw [hcomp, a.property i, map_zero]
        exact hzero
  left_inv φ := by
    apply jetRing_algHom_ext
    intro j k
    simp only [jetRingVar, jetRingLift_mk, MvPolynomial.aeval_X, truncPolyCoeff_mk,
      coeff_sum_C_mul_X_pow]
  right_inv a := by
    apply Subtype.ext
    ext j
    apply truncPoly_ext (R := R)
    intro k
    simp only [truncPolyCoeff_mk, jetRingVar, jetRingLift_mk, MvPolynomial.aeval_X,
      coeff_sum_C_mul_X_pow]

/-- Compatibility of `jetRingHomEquiv` with transitions: precomposing `φ : JetRing F N →ₐ[R] S`
with `jetTransition F hMN` truncates the corresponding `TruncPoly S N`-point to `TruncPoly S M`. -/
theorem jetRingHomEquiv_transition {m n M N : ℕ} {S : Type*} [CommRing S] [Algebra R S]
    (F : Fin m → MvPolynomial (Fin n) R) (hMN : M ≤ N) (φ : JetRing F N →ₐ[R] S) (j : Fin n) :
    (jetRingHomEquiv F M S (φ.comp (jetTransition F hMN))).val j =
      truncPolyTrunc (R := R) hMN ((jetRingHomEquiv F N S φ).val j) := by
  apply truncPoly_ext (R := R)
  intro k
  rw [truncPolyCoeff_truncPolyTrunc]
  have h1 : truncPolyCoeff (R := R) M k
      ((jetRingHomEquiv F M S (φ.comp (jetTransition F hMN))).val j) =
      (φ.comp (jetTransition F hMN)) (jetRingVar F M j k) := by
    have hinv := AlgHom.congr_fun ((jetRingHomEquiv F M S).left_inv (φ.comp (jetTransition F hMN)))
      (jetRingVar F M j k)
    simpa [jetRingHomEquiv, jetRingVar] using hinv
  have h2 : truncPolyCoeff (R := R) N (Fin.castLE (Nat.succ_le_succ hMN) k)
      ((jetRingHomEquiv F N S φ).val j) =
      φ (jetRingVar F N j (Fin.castLE (Nat.succ_le_succ hMN) k)) := by
    have hinv := AlgHom.congr_fun ((jetRingHomEquiv F N S).left_inv φ)
      (jetRingVar F N j (Fin.castLE (Nat.succ_le_succ hMN) k))
    simpa [jetRingHomEquiv, jetRingVar] using hinv
  rw [h1, h2, AlgHom.comp_apply, jetTransition_var]

end JetRings

/-! ### Section 4: Paper X Lemma 10.1 — Smooth Jet Bundles & Polynomial Isomorphism -/

section SmoothJetBundles

variable {R : Type*} [CommRing R]

/-- The order-`0` Jacobian minor element `Δ₀ ∈ JetRing F 0` associated to a coordinate split
`e : Fin m ⊕ Fin d ≃ Fin n`. -/
def jetMinor₀ {m n d : ℕ} (F : Fin m → MvPolynomial (Fin n) R)
    (e : Fin m ⊕ Fin d ≃ Fin n) : JetRing F 0 :=
  jetRingMk F 0 (lowerEval (jacobianMinor F e))

/-- The Jacobian minor element `Δ_N ∈ JetRing F N` pulled back from `Δ₀ ∈ JetRing F 0`. -/
def jetMinor {m n d : ℕ} (F : Fin m → MvPolynomial (Fin n) R)
    (e : Fin m ⊕ Fin d ≃ Fin n) (N : ℕ) : JetRing F N :=
  jetTransition F (Nat.zero_le N) (jetMinor₀ F e)

theorem jetMinor_eq_mk {m n d : ℕ} (F : Fin m → MvPolynomial (Fin n) R)
    (e : Fin m ⊕ Fin d ≃ Fin n) (N : ℕ) :
    jetMinor F e N = jetRingMk F N (lowerEval (jacobianMinor F e)) := by
  unfold jetMinor jetMinor₀
  rw [jetTransition_mk]
  congr 1
  change MvPolynomial.rename _ (MvPolynomial.rename _ (jacobianMinor F e)) = _
  rw [MvPolynomial.rename_rename]
  rfl

@[simp]
theorem jetTransition_jetMinor {m n d M N : ℕ} (F : Fin m → MvPolynomial (Fin n) R)
    (e : Fin m ⊕ Fin d ≃ Fin n) (hMN : M ≤ N) :
    jetTransition F hMN (jetMinor F e M) = jetMinor F e N := by
  unfold jetMinor
  rw [← AlgHom.comp_apply, jetTransition_comp]

/-- The localized `N`-th jet ring `JetRingLoc F e N := Localization.Away (jetMinor F e N)` over
the smooth Jacobian minor locus `{Δ ≠ 0}`. -/
abbrev JetRingLoc {m n d : ℕ} (F : Fin m → MvPolynomial (Fin n) R)
    (e : Fin m ⊕ Fin d ≃ Fin n) (N : ℕ) : Type _ :=
  Localization.Away (jetMinor F e N)

/-- Canonical localization `R`-algebra map `JetRing F N →ₐ[R] JetRingLoc F e N`. -/
def jetLocMk {m n d : ℕ} (F : Fin m → MvPolynomial (Fin n) R)
    (e : Fin m ⊕ Fin d ≃ Fin n) (N : ℕ) : JetRing F N →ₐ[R] JetRingLoc F e N :=
  IsScalarTower.toAlgHom R (JetRing F N) (JetRingLoc F e N)

/-- The image of the jet variable `X_{j, k}` in `JetRingLoc F e N`. -/
def jetLocVar {m n d : ℕ} (F : Fin m → MvPolynomial (Fin n) R)
    (e : Fin m ⊕ Fin d ≃ Fin n) (N : ℕ) (j : Fin n) (k : Fin (N + 1)) : JetRingLoc F e N :=
  jetLocMk F e N (jetRingVar F N j k)

/-- Extensionality for `R`-algebra homomorphisms out of `JetRingLoc F e N`: two homomorphisms
are equal iff they agree on all jet variables `jetLocVar F e N j k`. -/
theorem jetRingLoc_algHom_ext {m n d : ℕ} {S : Type*} [CommRing S] [Algebra R S]
    (F : Fin m → MvPolynomial (Fin n) R) (e : Fin m ⊕ Fin d ≃ Fin n) (N : ℕ)
    {φ ψ : JetRingLoc F e N →ₐ[R] S}
    (h : ∀ j k, φ (jetLocVar F e N j k) = ψ (jetLocVar F e N j k)) :
    φ = ψ := by
  have hjet : φ.comp (jetLocMk F e N) = ψ.comp (jetLocMk F e N) :=
    jetRing_algHom_ext F N h
  have hring : φ.toRingHom.comp (algebraMap (JetRing F N) (JetRingLoc F e N)) =
      ψ.toRingHom.comp (algebraMap (JetRing F N) (JetRingLoc F e N)) :=
    congrArg AlgHom.toRingHom hjet
  exact AlgHom.toRingHom_injective
    (IsLocalization.ringHom_ext (Submonoid.powers (jetMinor F e N)) hring)

/-- Canonical `R`-algebra transition homomorphism `JetRingLoc F e M →ₐ[R] JetRingLoc F e N`
for `M ≤ N`. -/
def jetTransitionLoc {m n d M N : ℕ} (F : Fin m → MvPolynomial (Fin n) R)
    (e : Fin m ⊕ Fin d ≃ Fin n) (hMN : M ≤ N) :
    JetRingLoc F e M →ₐ[R] JetRingLoc F e N :=
  IsLocalization.Away.liftAlgHom (jetMinor F e M)
    (f := (jetLocMk F e N).comp (jetTransition F hMN))
    (by
      rw [AlgHom.comp_apply, jetTransition_jetMinor]
      exact IsLocalization.Away.algebraMap_isUnit (jetMinor F e N))

@[simp]
theorem jetTransitionLoc_mk {m n d M N : ℕ} (F : Fin m → MvPolynomial (Fin n) R)
    (e : Fin m ⊕ Fin d ≃ Fin n) (hMN : M ≤ N) (x : JetRing F M) :
    jetTransitionLoc F e hMN (jetLocMk F e M x) = jetLocMk F e N (jetTransition F hMN x) := by
  unfold jetTransitionLoc jetLocMk
  exact IsLocalization.Away.lift_eq (jetMinor F e M)
    (g := ((jetLocMk F e N).comp (jetTransition F hMN)).toRingHom)
    (by
      change IsUnit (jetLocMk F e N (jetTransition F hMN (jetMinor F e M)))
      rw [jetTransition_jetMinor]
      exact IsLocalization.Away.algebraMap_isUnit (jetMinor F e N)) x

@[simp]
theorem jetTransitionLoc_var {m n d M N : ℕ} (F : Fin m → MvPolynomial (Fin n) R)
    (e : Fin m ⊕ Fin d ≃ Fin n) (hMN : M ≤ N) (j : Fin n) (k : Fin (M + 1)) :
    jetTransitionLoc F e hMN (jetLocVar F e M j k) =
      jetLocVar F e N j (Fin.castLE (Nat.succ_le_succ hMN) k) := by
  simp [jetLocVar]

theorem jetTransitionLoc_refl {m n d N : ℕ} (F : Fin m → MvPolynomial (Fin n) R)
    (e : Fin m ⊕ Fin d ≃ Fin n) :
    jetTransitionLoc F e (le_refl N) = AlgHom.id R (JetRingLoc F e N) := by
  apply jetRingLoc_algHom_ext
  intro j k
  simp

theorem jetTransitionLoc_comp {m n d L M N : ℕ} (F : Fin m → MvPolynomial (Fin n) R)
    (e : Fin m ⊕ Fin d ≃ Fin n) (hLM : L ≤ M) (hMN : M ≤ N) :
    (jetTransitionLoc F e hMN).comp (jetTransitionLoc F e hLM) =
      jetTransitionLoc F e (le_trans hLM hMN) := by
  apply jetRingLoc_algHom_ext
  intro j k
  simp

/-- Diamond-free `JetRingLoc F e 0`-algebra structure on `JetRingLoc F e N`:
definitionally `Algebra.id` at `N = 0` and induced by `jetTransitionLoc (Nat.zero_le (N + 1))`
for `N + 1`. -/
instance instAlgebraJetRingLocBase {m n d : ℕ} (F : Fin m → MvPolynomial (Fin n) R)
    (e : Fin m ⊕ Fin d ≃ Fin n) : (N : ℕ) → Algebra (JetRingLoc F e 0) (JetRingLoc F e N)
  | 0 => Algebra.id (JetRingLoc F e 0)
  | N + 1 => (jetTransitionLoc F e (Nat.zero_le (N + 1))).toRingHom.toAlgebra

theorem algebraMap_jetRingLocBase_apply {m n d : ℕ} (F : Fin m → MvPolynomial (Fin n) R)
    (e : Fin m ⊕ Fin d ≃ Fin n) (N : ℕ) (x : JetRingLoc F e 0) :
    algebraMap (JetRingLoc F e 0) (JetRingLoc F e N) x =
      jetTransitionLoc F e (Nat.zero_le N) x := by
  cases N with
  | zero =>
    rw [jetTransitionLoc_refl]
    rfl
  | succ N =>
    rfl

instance instIsScalarTowerJetRingLocBase {m n d : ℕ} (F : Fin m → MvPolynomial (Fin n) R)
    (e : Fin m ⊕ Fin d ≃ Fin n) (N : ℕ) :
    IsScalarTower R (JetRingLoc F e 0) (JetRingLoc F e N) :=
  IsScalarTower.of_algebraMap_eq fun r => by
    rw [algebraMap_jetRingLocBase_apply, (jetTransitionLoc F e (Nat.zero_le N)).commutes]

/-- Transition homomorphism `JetRingLoc F e M →ₐ[JetRingLoc F e 0] JetRingLoc F e N` as a
`JetRingLoc F e 0`-algebra homomorphism. -/
def jetTransitionLocBase {m n d M N : ℕ} (F : Fin m → MvPolynomial (Fin n) R)
    (e : Fin m ⊕ Fin d ≃ Fin n) (hMN : M ≤ N) :
    JetRingLoc F e M →ₐ[JetRingLoc F e 0] JetRingLoc F e N where
  toRingHom := (jetTransitionLoc F e hMN).toRingHom
  commutes' x := by
    rw [algebraMap_jetRingLocBase_apply, algebraMap_jetRingLocBase_apply]
    change (jetTransitionLoc F e hMN).comp (jetTransitionLoc F e (Nat.zero_le M)) x = _
    rw [jetTransitionLoc_comp]

@[simp]
theorem jetTransitionLocBase_apply {m n d M N : ℕ} (F : Fin m → MvPolynomial (Fin n) R)
    (e : Fin m ⊕ Fin d ≃ Fin n) (hMN : M ≤ N) (x : JetRingLoc F e M) :
    jetTransitionLocBase F e hMN x = jetTransitionLoc F e hMN x :=
  rfl

/-- `JetRingLoc F e 0`-algebra extensionality out of `JetRingLoc F e N`. -/
theorem jetRingLoc_baseAlgHom_ext {m n d : ℕ} {S : Type*} [CommRing S]
    [Algebra R S] (F : Fin m → MvPolynomial (Fin n) R) (e : Fin m ⊕ Fin d ≃ Fin n) (N : ℕ)
    [Algebra (JetRingLoc F e 0) S] [IsScalarTower R (JetRingLoc F e 0) S]
    {φ ψ : JetRingLoc F e N →ₐ[JetRingLoc F e 0] S}
    (h : ∀ j k, φ (jetLocVar F e N j k) = ψ (jetLocVar F e N j k)) :
    φ = ψ := by
  have hR : φ.restrictScalars R = ψ.restrictScalars R := jetRingLoc_algHom_ext F e N h
  ext x
  exact AlgHom.congr_fun hR x

/-! #### 4.1 Dependent Jacobian Invertibility inside `JetRingLoc F e N` -/

/-- The `m × m` dependent Jacobian matrix evaluated at the order-`0` jet variables inside
`JetRingLoc F e N`. -/
def jetDepJac {m n d : ℕ} (F : Fin m → MvPolynomial (Fin n) R)
    (e : Fin m ⊕ Fin d ≃ Fin n) (N : ℕ) : Matrix (Fin m) (Fin m) (JetRingLoc F e N) :=
  evalJacobianDep F e fun j => jetLocVar F e N j 0

/-- The `m × d` free Jacobian matrix evaluated at the order-`0` jet variables inside
`JetRingLoc F e N`. -/
def jetFreeJac {m n d : ℕ} (F : Fin m → MvPolynomial (Fin n) R)
    (e : Fin m ⊕ Fin d ≃ Fin n) (N : ℕ) : Matrix (Fin m) (Fin d) (JetRingLoc F e N) :=
  evalJacobianFree F e fun j => jetLocVar F e N j 0

/-- Evaluating any `p : MvPolynomial (Fin n) R` at the order-`0` variables in `JetRingLoc F e N`
agrees with `jetLocMk (jetRingMk (lowerEval p))`. -/
theorem aeval_jetLocVar_zero {m n d : ℕ} (F : Fin m → MvPolynomial (Fin n) R)
    (e : Fin m ⊕ Fin d ≃ Fin n) (N : ℕ) (p : MvPolynomial (Fin n) R) :
    MvPolynomial.aeval (fun j => jetLocVar F e N j 0) p =
      jetLocMk F e N (jetRingMk F N (lowerEval p)) := by
  induction p using MvPolynomial.induction_on with
  | C r => simp [lowerEval]
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p j hp =>
    rw [map_mul, map_mul, map_mul, map_mul, hp, MvPolynomial.aeval_X, lowerEval_X]
    rfl

theorem jetDepJac_det {m n d : ℕ} (F : Fin m → MvPolynomial (Fin n) R)
    (e : Fin m ⊕ Fin d ≃ Fin n) (N : ℕ) :
    (jetDepJac F e N).det = jetLocMk F e N (jetMinor F e N) := by
  rw [jetDepJac, evalJacobianDep_det, aeval_jetLocVar_zero]
  exact congrArg (jetLocMk F e N) (jetMinor_eq_mk F e N).symm

/-- The explicit inverse of the `m × m` dependent Jacobian matrix inside `JetRingLoc F e N`,
given by `Δ_N⁻¹ • adjugate (jetDepJac F e N)`. -/
def jetDepJacInv {m n d : ℕ} (F : Fin m → MvPolynomial (Fin n) R)
    (e : Fin m ⊕ Fin d ≃ Fin n) (N : ℕ) : Matrix (Fin m) (Fin m) (JetRingLoc F e N) :=
  IsLocalization.Away.invSelf (S := JetRingLoc F e N) (jetMinor F e N) •
    (jetDepJac F e N).adjugate

theorem jetDepJac_mul_inv {m n d : ℕ} (F : Fin m → MvPolynomial (Fin n) R)
    (e : Fin m ⊕ Fin d ≃ Fin n) (N : ℕ) :
    jetDepJac F e N * jetDepJacInv F e N = 1 := by
  unfold jetDepJacInv
  rw [Matrix.mul_smul, Matrix.mul_adjugate, jetDepJac_det, smul_smul, mul_comm]
  have hmul : algebraMap (JetRing F N) (JetRingLoc F e N) (jetMinor F e N) *
      IsLocalization.Away.invSelf (S := JetRingLoc F e N) (jetMinor F e N) = 1 :=
    IsLocalization.Away.mul_invSelf (jetMinor F e N)
  change (algebraMap (JetRing F N) (JetRingLoc F e N) (jetMinor F e N) *
    IsLocalization.Away.invSelf (S := JetRingLoc F e N) (jetMinor F e N)) • (1 : Matrix _ _ _) = 1
  rw [hmul, one_smul]

theorem jetDepJacInv_mul {m n d : ℕ} (F : Fin m → MvPolynomial (Fin n) R)
    (e : Fin m ⊕ Fin d ≃ Fin n) (N : ℕ) :
    jetDepJacInv F e N * jetDepJac F e N = 1 := by
  unfold jetDepJacInv
  rw [Matrix.smul_mul, Matrix.adjugate_mul, jetDepJac_det, smul_smul, mul_comm]
  have hmul : algebraMap (JetRing F N) (JetRingLoc F e N) (jetMinor F e N) *
      IsLocalization.Away.invSelf (S := JetRingLoc F e N) (jetMinor F e N) = 1 :=
    IsLocalization.Away.mul_invSelf (jetMinor F e N)
  change (algebraMap (JetRing F N) (JetRingLoc F e N) (jetMinor F e N) *
    IsLocalization.Away.invSelf (S := JetRingLoc F e N) (jetMinor F e N)) • (1 : Matrix _ _ _) = 1
  rw [hmul, one_smul]

theorem jetTransitionLoc_jetDepJac {m n d M N : ℕ} (F : Fin m → MvPolynomial (Fin n) R)
    (e : Fin m ⊕ Fin d ≃ Fin n) (hMN : M ≤ N) (i i' : Fin m) :
    jetTransitionLoc F e hMN (jetDepJac F e M i i') = jetDepJac F e N i i' := by
  simp only [jetDepJac, evalJacobianDep_apply, evalJacobian_apply, aeval_jetLocVar_zero,
    jetTransitionLoc_mk, jetTransition_mk]
  congr 2
  change MvPolynomial.rename _ (MvPolynomial.rename _ _) = _
  rw [MvPolynomial.rename_rename]
  rfl

theorem jetTransitionLoc_jetFreeJac {m n d M N : ℕ} (F : Fin m → MvPolynomial (Fin n) R)
    (e : Fin m ⊕ Fin d ≃ Fin n) (hMN : M ≤ N) (i : Fin m) (l : Fin d) :
    jetTransitionLoc F e hMN (jetFreeJac F e M i l) = jetFreeJac F e N i l := by
  simp only [jetFreeJac, evalJacobianFree_apply, evalJacobian_apply, aeval_jetLocVar_zero,
    jetTransitionLoc_mk, jetTransition_mk]
  congr 2
  change MvPolynomial.rename _ (MvPolynomial.rename _ _) = _
  rw [MvPolynomial.rename_rename]
  rfl

theorem jetTransitionLoc_jetDepJacInv {m n d M N : ℕ} (F : Fin m → MvPolynomial (Fin n) R)
    (e : Fin m ⊕ Fin d ≃ Fin n) (hMN : M ≤ N) (i i' : Fin m) :
    jetTransitionLoc F e hMN (jetDepJacInv F e M i i') = jetDepJacInv F e N i i' := by
  have hmap : (jetDepJacInv F e M).map (jetTransitionLoc F e hMN) * jetDepJac F e N = 1 := by
    have h1 := congrArg (Matrix.map · (jetTransitionLoc F e hMN)) (jetDepJacInv_mul F e M)
    rw [Matrix.map_mul, Matrix.map_one (jetTransitionLoc F e hMN) (map_zero _) (map_one _)] at h1
    have h2 : (jetDepJac F e M).map (jetTransitionLoc F e hMN) = jetDepJac F e N := by
      ext r t
      exact jetTransitionLoc_jetDepJac F e hMN r t
    rwa [h2] at h1
  have heq : (jetDepJacInv F e M).map (jetTransitionLoc F e hMN) = jetDepJacInv F e N := by
    calc
      (jetDepJacInv F e M).map (jetTransitionLoc F e hMN)
          = (jetDepJacInv F e M).map (jetTransitionLoc F e hMN) * 1 := (Matrix.mul_one _).symm
      _ = (jetDepJacInv F e M).map (jetTransitionLoc F e hMN) *
            (jetDepJac F e N * jetDepJacInv F e N) := by rw [jetDepJac_mul_inv]
      _ = ((jetDepJacInv F e M).map (jetTransitionLoc F e hMN) * jetDepJac F e N) *
            jetDepJacInv F e N := (Matrix.mul_assoc _ _ _).symm
      _ = jetDepJacInv F e N := by rw [hmap, Matrix.one_mul]
  exact congrFun (congrFun heq i) i'

/-! #### 4.2 One-Step Polynomial Elimination (`jetRingLocSuccEquivMvPolynomial`) -/

/-- Explicit polynomial expression for the top-order dependent variable `X_{e(inl i), N+1}` in
`MvPolynomial (Fin d) (JetRingLoc F e N)` obtained by linearly inverting `jetDepJac F e N`. -/
def jetTopDepElim {m n d : ℕ} (F : Fin m → MvPolynomial (Fin n) R)
    (e : Fin m ⊕ Fin d ≃ Fin n) (N : ℕ) (i : Fin m) :
    MvPolynomial (Fin d) (JetRingLoc F e N) :=
  -∑ i' : Fin m,
    MvPolynomial.C (jetDepJacInv F e N i i') *
      ((∑ l : Fin d, MvPolynomial.C (jetFreeJac F e N i' l) * MvPolynomial.X l) +
        MvPolynomial.C (jetLocMk F e N (jetRingMk F N (jetLowerTermPrev (F i') N))))

/-- The `R`-algebra homomorphism `JetPoly R n (N + 1) →ₐ[R] MvPolynomial (Fin d) (JetRingLoc F e N)`
that retains variables of order `≤ N` as constants, sends top-order free variables to `X l`, and
eliminates top-order dependent variables via `jetTopDepElim`. -/
def jetSuccToPolyRaw {m n d : ℕ} (F : Fin m → MvPolynomial (Fin n) R)
    (e : Fin m ⊕ Fin d ≃ Fin n) (N : ℕ) :
    JetPoly R n (N + 1) →ₐ[R] MvPolynomial (Fin d) (JetRingLoc F e N) :=
  MvPolynomial.aeval fun jk : Fin n × Fin (N + 2) =>
    if hk : (jk.2 : ℕ) < N + 1 then
      MvPolynomial.C (jetLocVar F e N jk.1 ⟨jk.2, hk⟩)
    else
      match e.symm jk.1 with
      | Sum.inl i => jetTopDepElim F e N i
      | Sum.inr l => MvPolynomial.X l

theorem jetSuccToPolyRaw_comp_embed {m n d : ℕ} (F : Fin m → MvPolynomial (Fin n) R)
    (e : Fin m ⊕ Fin d ≃ Fin n) (N : ℕ) (p : JetPoly R n N) :
    jetSuccToPolyRaw F e N (jetEmbedPoly (Nat.le_succ N) p) =
      MvPolynomial.C (jetLocMk F e N (jetRingMk F N p)) := by
  let ψ₁ : JetPoly R n N →ₐ[R] MvPolynomial (Fin d) (JetRingLoc F e N) :=
    (jetSuccToPolyRaw F e N).comp (jetEmbedPoly (Nat.le_succ N))
  let cHom : JetRingLoc F e N →ₐ[R] MvPolynomial (Fin d) (JetRingLoc F e N) :=
    IsScalarTower.toAlgHom R (JetRingLoc F e N) (MvPolynomial (Fin d) (JetRingLoc F e N))
  let ψ₂ : JetPoly R n N →ₐ[R] MvPolynomial (Fin d) (JetRingLoc F e N) :=
    cHom.comp ((jetLocMk F e N).comp (jetRingMk F N))
  have h : ψ₁ = ψ₂ := by
    apply MvPolynomial.algHom_ext
    rintro ⟨j, k⟩
    simp only [ψ₁, ψ₂, cHom, AlgHom.comp_apply, jetEmbedPoly_X, jetSuccToPolyRaw,
      MvPolynomial.aeval_X, Fin.val_castLE, dite_eq_left k.isLt]
    rfl
  exact AlgHom.congr_fun h p

theorem jetSuccToPolyRaw_lowerEval {m n d : ℕ} (F : Fin m → MvPolynomial (Fin n) R)
    (e : Fin m ⊕ Fin d ≃ Fin n) (N : ℕ) (p : MvPolynomial (Fin n) R) :
    jetSuccToPolyRaw F e N (lowerEval p) =
      MvPolynomial.C (jetLocMk F e N (jetRingMk F N (lowerEval p))) := by
  have h : lowerEval (R := R) (N := N + 1) p =
      jetEmbedPoly (Nat.le_succ N) (lowerEval (R := R) (N := N) p) := by
    change MvPolynomial.rename _ p = MvPolynomial.rename _ (MvPolynomial.rename _ p)
    rw [MvPolynomial.rename_rename]
    rfl
  rw [h, jetSuccToPolyRaw_comp_embed]

theorem jetSuccToPolyRaw_kills_jetEq {m n d : ℕ} (F : Fin m → MvPolynomial (Fin n) R)
    (e : Fin m ⊕ Fin d ≃ Fin n) (N : ℕ) (i : Fin m) (k : Fin (N + 2)) :
    jetSuccToPolyRaw F e N (jetEq (F i) k) = 0 := by
  by_cases hk : (k : ℕ) < N + 1
  · have hk_eq : k = Fin.castLE (Nat.succ_le_succ (Nat.le_succ N)) ⟨k.val, hk⟩ := rfl
    rw [hk_eq, ← jetEmbedPoly_jetEq (Nat.le_succ N), jetSuccToPolyRaw_comp_embed,
      jetRingMk_jetEq, map_zero, map_zero]
  · have hk_last : k = Fin.last (N + 1) := by
      ext
      simp only [Fin.val_last]
      omega
    subst hk_last
    rw [jetEq_linear_top_last, map_add, map_sum, jetSuccToPolyRaw_comp_embed]
    have hterm : ∀ j : Fin n,
        jetSuccToPolyRaw F e N
            (lowerEval (MvPolynomial.pderiv j (F i)) * MvPolynomial.X (j, Fin.last (N + 1))) =
          MvPolynomial.C
              (jetLocMk F e N (jetRingMk F N (lowerEval (MvPolynomial.pderiv j (F i))))) *
            (match e.symm j with
            | Sum.inl i' => jetTopDepElim F e N i'
            | Sum.inr l => MvPolynomial.X l) := by
      intro j
      rw [map_mul, jetSuccToPolyRaw_lowerEval]
      congr 1
      simp only [jetSuccToPolyRaw, MvPolynomial.aeval_X, Fin.val_last,
        dite_eq_right (lt_irrefl (N + 1))]
    simp_rw [hterm]
    have hsum_split :
        (∑ j : Fin n,
          MvPolynomial.C
            (jetLocMk F e N (jetRingMk F N (lowerEval (MvPolynomial.pderiv j (F i))))) *
            (match e.symm j with
            | Sum.inl i' => jetTopDepElim F e N i'
            | Sum.inr l => MvPolynomial.X l)) =
          (∑ i' : Fin m,
            MvPolynomial.C
              (jetLocMk F e N
                (jetRingMk F N (lowerEval (MvPolynomial.pderiv (e (Sum.inl i')) (F i))))) *
              jetTopDepElim F e N i') +
          (∑ l : Fin d,
            MvPolynomial.C
              (jetLocMk F e N
                (jetRingMk F N (lowerEval (MvPolynomial.pderiv (e (Sum.inr l)) (F i))))) *
              MvPolynomial.X l) := by
      have hsum_eq := Fintype.sum_equiv e
        (fun s =>
          MvPolynomial.C
            (jetLocMk F e N (jetRingMk F N (lowerEval (MvPolynomial.pderiv (e s) (F i))))) *
            (match s with
            | Sum.inl i' => jetTopDepElim F e N i'
            | Sum.inr l => MvPolynomial.X l))
        (fun j =>
          MvPolynomial.C
            (jetLocMk F e N (jetRingMk F N (lowerEval (MvPolynomial.pderiv j (F i))))) *
            (match e.symm j with
            | Sum.inl i' => jetTopDepElim F e N i'
            | Sum.inr l => MvPolynomial.X l))
        (fun s => by simp)
      rw [← hsum_eq, Fintype.sum_sum_type]
    rw [hsum_split]
    set rhs : Fin m → MvPolynomial (Fin d) (JetRingLoc F e N) := fun i' =>
      (∑ l : Fin d, MvPolynomial.C (jetFreeJac F e N i' l) * MvPolynomial.X l) +
        MvPolynomial.C (jetLocMk F e N (jetRingMk F N (jetLowerTermPrev (F i') N)))
    have hdep_sum :
        (∑ i' : Fin m,
            MvPolynomial.C
              (jetLocMk F e N
                (jetRingMk F N (lowerEval (MvPolynomial.pderiv (e (Sum.inl i')) (F i))))) *
              jetTopDepElim F e N i') = -rhs i := by
      have hcoeff : ∀ i' : Fin m,
          jetLocMk F e N
            (jetRingMk F N (lowerEval (MvPolynomial.pderiv (e (Sum.inl i')) (F i)))) =
            jetDepJac F e N i i' := fun i' =>
        (aeval_jetLocVar_zero F e N (MvPolynomial.pderiv (e (Sum.inl i')) (F i))).symm
      simp_rw [hcoeff, jetTopDepElim, mul_neg, Finset.sum_neg_distrib]
      congr 1
      calc
        ∑ i' : Fin m, MvPolynomial.C (jetDepJac F e N i i') *
              ∑ r : Fin m, MvPolynomial.C (jetDepJacInv F e N i' r) * rhs r
            = ∑ i' : Fin m, ∑ r : Fin m,
                MvPolynomial.C (jetDepJac F e N i i' * jetDepJacInv F e N i' r) * rhs r := by
              apply Finset.sum_congr rfl
              intro i' _
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro r _
              rw [map_mul, mul_assoc]
        _ = ∑ r : Fin m,
              (∑ i' : Fin m, MvPolynomial.C (jetDepJac F e N i i' * jetDepJacInv F e N i' r)) *
                rhs r := by
              rw [Finset.sum_comm]
              apply Finset.sum_congr rfl
              intro r _
              rw [Finset.sum_mul]
        _ = ∑ r : Fin m, MvPolynomial.C ((jetDepJac F e N * jetDepJacInv F e N) i r) * rhs r := by
              apply Finset.sum_congr rfl
              intro r _
              rw [← map_sum, Matrix.mul_apply]
        _ = rhs i := by
              rw [jetDepJac_mul_inv]
              have h1 : ∀ r : Fin m,
                  MvPolynomial.C ((1 : Matrix (Fin m) (Fin m) (JetRingLoc F e N)) i r) * rhs r =
                    if r = i then rhs i else 0 := by
                intro r
                by_cases hr : r = i
                · subst hr; simp
                · simp [Ne.symm hr, hr]
              simp_rw [h1, Finset.sum_ite_eq']
              simp
    have hfree_eq : ∀ l : Fin d,
        jetLocMk F e N
          (jetRingMk F N (lowerEval (MvPolynomial.pderiv (e (Sum.inr l)) (F i)))) =
          jetFreeJac F e N i l := fun l =>
      (aeval_jetLocVar_zero F e N (MvPolynomial.pderiv (e (Sum.inr l)) (F i))).symm
    rw [hdep_sum]
    simp_rw [hfree_eq]
    rw [add_assoc]
    exact neg_add_cancel (rhs i)

/-- The `R`-algebra homomorphism
`JetRingLoc F e (N + 1) →ₐ[R] MvPolynomial (Fin d) (JetRingLoc F e N)`
eliminating top-order dependent jet variables. -/
def jetSuccToPolyR {m n d : ℕ} (F : Fin m → MvPolynomial (Fin n) R)
    (e : Fin m ⊕ Fin d ≃ Fin n) (N : ℕ) :
    JetRingLoc F e (N + 1) →ₐ[R] MvPolynomial (Fin d) (JetRingLoc F e N) :=
  IsLocalization.Away.liftAlgHom (jetMinor F e (N + 1))
    (f := jetRingLift F (N + 1) (jetSuccToPolyRaw F e N) (jetSuccToPolyRaw_kills_jetEq F e N))
    (by
      have h1 : jetRingLift F (N + 1) (jetSuccToPolyRaw F e N)
          (jetSuccToPolyRaw_kills_jetEq F e N) (jetMinor F e (N + 1)) =
          MvPolynomial.C (jetLocMk F e N (jetMinor F e N)) := by
        rw [jetMinor_eq_mk F e (N + 1), jetRingLift_mk, jetSuccToPolyRaw_lowerEval]
        exact congrArg (fun z => MvPolynomial.C (jetLocMk F e N z)) (jetMinor_eq_mk F e N).symm
      rw [h1]
      exact (IsLocalization.Away.algebraMap_isUnit (jetMinor F e N)).map MvPolynomial.C)

theorem jetSuccToPolyR_mk {m n d : ℕ} (F : Fin m → MvPolynomial (Fin n) R)
    (e : Fin m ⊕ Fin d ≃ Fin n) (N : ℕ) (p : JetPoly R n (N + 1)) :
    jetSuccToPolyR F e N (jetLocMk F e (N + 1) (jetRingMk F (N + 1) p)) =
      jetSuccToPolyRaw F e N p := by
  unfold jetSuccToPolyR jetLocMk
  rw [IsLocalization.Away.liftAlgHom_apply]
  exact IsLocalization.Away.lift_eq (jetMinor F e (N + 1))
    (g := (jetRingLift F (N + 1) (jetSuccToPolyRaw F e N)
      (jetSuccToPolyRaw_kills_jetEq F e N)).toRingHom)
    (by
      have h1 : jetRingLift F (N + 1) (jetSuccToPolyRaw F e N)
          (jetSuccToPolyRaw_kills_jetEq F e N) (jetMinor F e (N + 1)) =
          MvPolynomial.C (jetLocMk F e N (jetMinor F e N)) := by
        rw [jetMinor_eq_mk F e (N + 1), jetRingLift_mk, jetSuccToPolyRaw_lowerEval]
        exact congrArg (fun z => MvPolynomial.C (jetLocMk F e N z)) (jetMinor_eq_mk F e N).symm
      change IsUnit (jetRingLift F (N + 1) (jetSuccToPolyRaw F e N)
        (jetSuccToPolyRaw_kills_jetEq F e N) (jetMinor F e (N + 1)))
      rw [h1]
      exact (IsLocalization.Away.algebraMap_isUnit (jetMinor F e N)).map MvPolynomial.C)
    (jetRingMk F (N + 1) p)

theorem jetSuccToPolyR_comp_transition {m n d : ℕ} (F : Fin m → MvPolynomial (Fin n) R)
    (e : Fin m ⊕ Fin d ≃ Fin n) (N : ℕ) (x : JetRingLoc F e N) :
    jetSuccToPolyR F e N (jetTransitionLoc F e (Nat.le_succ N) x) = MvPolynomial.C x := by
  let ψ₁ : JetRingLoc F e N →ₐ[R] MvPolynomial (Fin d) (JetRingLoc F e N) :=
    (jetSuccToPolyR F e N).comp (jetTransitionLoc F e (Nat.le_succ N))
  let ψ₂ : JetRingLoc F e N →ₐ[R] MvPolynomial (Fin d) (JetRingLoc F e N) :=
    IsScalarTower.toAlgHom R (JetRingLoc F e N) (MvPolynomial (Fin d) (JetRingLoc F e N))
  have h : ψ₁ = ψ₂ := by
    apply jetRingLoc_algHom_ext
    intro j k
    change jetSuccToPolyR F e N (jetTransitionLoc F e (Nat.le_succ N) (jetLocVar F e N j k)) =
      MvPolynomial.C (jetLocVar F e N j k)
    rw [jetTransitionLoc_var, jetLocVar, jetRingVar, jetSuccToPolyR_mk]
    simp only [jetSuccToPolyRaw, MvPolynomial.aeval_X, Fin.val_castLE, dite_eq_left k.isLt]
  exact AlgHom.congr_fun h x

theorem jetSuccToPolyR_freeVar {m n d : ℕ} (F : Fin m → MvPolynomial (Fin n) R)
    (e : Fin m ⊕ Fin d ≃ Fin n) (N : ℕ) (l : Fin d) :
    jetSuccToPolyR F e N (jetLocVar F e (N + 1) (e (Sum.inr l)) (Fin.last (N + 1))) =
      MvPolynomial.X l := by
  rw [jetLocVar, jetRingVar, jetSuccToPolyR_mk]
  simp only [jetSuccToPolyRaw, MvPolynomial.aeval_X, Fin.val_last,
    dite_eq_right (lt_irrefl (N + 1)), Equiv.symm_apply_apply]

theorem jetSuccToPolyR_depVar {m n d : ℕ} (F : Fin m → MvPolynomial (Fin n) R)
    (e : Fin m ⊕ Fin d ≃ Fin n) (N : ℕ) (i : Fin m) :
    jetSuccToPolyR F e N (jetLocVar F e (N + 1) (e (Sum.inl i)) (Fin.last (N + 1))) =
      jetTopDepElim F e N i := by
  rw [jetLocVar, jetRingVar, jetSuccToPolyR_mk]
  simp only [jetSuccToPolyRaw, MvPolynomial.aeval_X, Fin.val_last,
    dite_eq_right (lt_irrefl (N + 1)), Equiv.symm_apply_apply]

/-- The inverse `R`-algebra homomorphism
`MvPolynomial (Fin d) (JetRingLoc F e N) →ₐ[R] JetRingLoc F e (N + 1)`
sending constants via `jetTransitionLoc (Nat.le_succ N)` and `X l` to the top-order free jet
variable `X_{e(inr l), N+1}`. -/
def jetSuccFromPolyR {m n d : ℕ} (F : Fin m → MvPolynomial (Fin n) R)
    (e : Fin m ⊕ Fin d ≃ Fin n) (N : ℕ) :
    MvPolynomial (Fin d) (JetRingLoc F e N) →ₐ[R] JetRingLoc F e (N + 1) where
  toRingHom :=
    MvPolynomial.eval₂Hom (jetTransitionLoc F e (Nat.le_succ N)).toRingHom
      fun l => jetLocVar F e (N + 1) (e (Sum.inr l)) (Fin.last (N + 1))
  commutes' r := by
    change MvPolynomial.eval₂Hom _ _ (MvPolynomial.C (algebraMap R (JetRingLoc F e N) r)) = _
    simp [(jetTransitionLoc F e (Nat.le_succ N)).commutes]

@[simp]
theorem jetSuccFromPolyR_C {m n d : ℕ} (F : Fin m → MvPolynomial (Fin n) R)
    (e : Fin m ⊕ Fin d ≃ Fin n) (N : ℕ) (x : JetRingLoc F e N) :
    jetSuccFromPolyR F e N (MvPolynomial.C x) = jetTransitionLoc F e (Nat.le_succ N) x :=
  MvPolynomial.eval₂Hom_C _ _ x

@[simp]
theorem jetSuccFromPolyR_X {m n d : ℕ} (F : Fin m → MvPolynomial (Fin n) R)
    (e : Fin m ⊕ Fin d ≃ Fin n) (N : ℕ) (l : Fin d) :
    jetSuccFromPolyR F e N (MvPolynomial.X l) =
      jetLocVar F e (N + 1) (e (Sum.inr l)) (Fin.last (N + 1)) :=
  MvPolynomial.eval₂Hom_X' _ _ l

/-- **One-step polynomial elimination isomorphism (`jetRingLocSuccEquivMvPolynomial`)**:
for every `N : ℕ`, `JetRingLoc F e (N + 1)` is canonically `JetRingLoc F e 0`-algebra isomorphic
to `MvPolynomial (Fin d) (JetRingLoc F e N)`, intertwining `jetTransitionLoc (le_succ N)` with
`MvPolynomial.C` and sending each top-order free jet variable `X_{e(inr l), N+1}` to `X l`. -/
def jetRingLocSuccEquivMvPolynomial {m n d : ℕ} (F : Fin m → MvPolynomial (Fin n) R)
    (e : Fin m ⊕ Fin d ≃ Fin n) (N : ℕ) :
    JetRingLoc F e (N + 1) ≃ₐ[JetRingLoc F e 0] MvPolynomial (Fin d) (JetRingLoc F e N) :=
  AlgEquiv.ofAlgHom
    { toRingHom := (jetSuccToPolyR F e N).toRingHom
      commutes' := fun x => by
        rw [algebraMap_jetRingLocBase_apply]
        change jetSuccToPolyR F e N (jetTransitionLoc F e (Nat.zero_le (N + 1)) x) =
          MvPolynomial.C (algebraMap (JetRingLoc F e 0) (JetRingLoc F e N) x)
        have htr : jetTransitionLoc F e (Nat.zero_le (N + 1)) x =
            jetTransitionLoc F e (Nat.le_succ N) (jetTransitionLoc F e (Nat.zero_le N) x) := by
          rw [← AlgHom.comp_apply, jetTransitionLoc_comp]
        rw [htr, jetSuccToPolyR_comp_transition, algebraMap_jetRingLocBase_apply] }
    { toRingHom := (jetSuccFromPolyR F e N).toRingHom
      commutes' := fun x => by
        rw [algebraMap_jetRingLocBase_apply]
        change jetSuccFromPolyR F e N
            (MvPolynomial.C (algebraMap (JetRingLoc F e 0) (JetRingLoc F e N) x)) = _
        rw [jetSuccFromPolyR_C, algebraMap_jetRingLocBase_apply, ← AlgHom.comp_apply,
          jetTransitionLoc_comp] }
    (by
      apply AlgHom.ext
      intro p
      induction p using MvPolynomial.induction_on with
      | C x =>
        simp only [AlgHom.comp_apply, AlgHom.id_apply, AlgHom.coe_mk]
        change jetSuccToPolyR F e N (jetSuccFromPolyR F e N (MvPolynomial.C x)) = MvPolynomial.C x
        rw [jetSuccFromPolyR_C, jetSuccToPolyR_comp_transition]
      | add p q hp hq =>
        simp only [map_add, hp, hq]
      | mul_X p l hp =>
        simp only [map_mul, hp]
        congr 1
        change jetSuccToPolyR F e N (jetSuccFromPolyR F e N (MvPolynomial.X l)) = MvPolynomial.X l
        rw [jetSuccFromPolyR_X, jetSuccToPolyR_freeVar])
    (by
      apply jetRingLoc_baseAlgHom_ext F e (N + 1)
      intro j k
      simp only [AlgHom.comp_apply, AlgHom.id_apply, AlgHom.coe_mk]
      change jetSuccFromPolyR F e N (jetSuccToPolyR F e N (jetLocVar F e (N + 1) j k)) =
        jetLocVar F e (N + 1) j k
      by_cases hk : (k : ℕ) < N + 1
      · have hk_eq : k = Fin.castLE (Nat.succ_le_succ (Nat.le_succ N)) ⟨k.val, hk⟩ := rfl
        rw [hk_eq, ← jetTransitionLoc_var F e (Nat.le_succ N),
          jetSuccToPolyR_comp_transition, jetSuccFromPolyR_C, jetTransitionLoc_var]
      · have hk_last : k = Fin.last (N + 1) := by
          ext
          simp only [Fin.val_last]
          omega
        subst hk_last
        have hj := e.apply_symm_apply j
        rw [← hj]
        cases e.symm j with
        | inr l =>
          rw [jetSuccToPolyR_freeVar, jetSuccFromPolyR_X]
        | inl i =>
          rw [jetSuccToPolyR_depVar]
          -- Use the top-order jet relation in `JetRingLoc F e (N + 1)` to express `x_dep`
          have hrel : ∀ i' : Fin m,
              (∑ r : Fin m, jetDepJac F e (N + 1) i' r *
                  jetLocVar F e (N + 1) (e (Sum.inl r)) (Fin.last (N + 1))) =
                -((∑ l : Fin d, jetFreeJac F e (N + 1) i' l *
                    jetLocVar F e (N + 1) (e (Sum.inr l)) (Fin.last (N + 1))) +
                  jetLocMk F e (N + 1)
                    (jetRingMk F (N + 1)
                      (jetEmbedPoly (Nat.le_succ N) (jetLowerTermPrev (F i') N)))) := by
            intro i'
            have hzero : jetLocMk F e (N + 1)
                (jetRingMk F (N + 1) (jetEq (F i') (Fin.last (N + 1)))) = 0 := by
              rw [jetRingMk_jetEq, map_zero]
            rw [jetEq_linear_top_last, map_add, map_add, map_sum, map_sum] at hzero
            have hsplit :
                (∑ t : Fin n,
                    jetLocMk F e (N + 1)
                      (jetRingMk F (N + 1)
                        (lowerEval (MvPolynomial.pderiv t (F i')) *
                          MvPolynomial.X (t, Fin.last (N + 1))))) =
                  (∑ r : Fin m, jetDepJac F e (N + 1) i' r *
                      jetLocVar F e (N + 1) (e (Sum.inl r)) (Fin.last (N + 1))) +
                  (∑ l : Fin d, jetFreeJac F e (N + 1) i' l *
                      jetLocVar F e (N + 1) (e (Sum.inr l)) (Fin.last (N + 1))) := by
              rw [← Fintype.sum_equiv e
                (fun s =>
                  jetLocMk F e (N + 1)
                    (jetRingMk F (N + 1)
                      (lowerEval (MvPolynomial.pderiv (e s) (F i')) *
                        MvPolynomial.X (e s, Fin.last (N + 1)))))
                (fun t =>
                  jetLocMk F e (N + 1)
                    (jetRingMk F (N + 1)
                      (lowerEval (MvPolynomial.pderiv t (F i')) *
                        MvPolynomial.X (t, Fin.last (N + 1)))))
                (fun _ => rfl)]
              rw [Fintype.sum_sum_type]
              congr 1
              · apply Finset.sum_congr rfl
                intro r _
                rw [map_mul, map_mul, ← aeval_jetLocVar_zero]
                rfl
              · apply Finset.sum_congr rfl
                intro l _
                rw [map_mul, map_mul, ← aeval_jetLocVar_zero]
                rfl
            rw [hsplit] at hzero
            exact eq_neg_of_add_eq_zero_left (by linear_combination hzero)
          have hfrom :
              jetSuccFromPolyR F e N (jetTopDepElim F e N i) =
                -∑ i' : Fin m,
                  jetDepJacInv F e (N + 1) i i' *
                    ((∑ l : Fin d, jetFreeJac F e (N + 1) i' l *
                        jetLocVar F e (N + 1) (e (Sum.inr l)) (Fin.last (N + 1))) +
                      jetLocMk F e (N + 1)
                        (jetRingMk F (N + 1)
                          (jetEmbedPoly (Nat.le_succ N) (jetLowerTermPrev (F i') N)))) := by
            unfold jetTopDepElim
            simp only [map_neg, map_sum, map_mul, map_add, jetSuccFromPolyR_C, jetSuccFromPolyR_X,
              jetTransitionLoc_jetDepJacInv, jetTransitionLoc_jetFreeJac, jetTransitionLoc_mk,
              jetTransition_mk]
          rw [hfrom]
          calc
            -∑ i' : Fin m,
                jetDepJacInv F e (N + 1) i i' *
                  ((∑ l : Fin d, jetFreeJac F e (N + 1) i' l *
                      jetLocVar F e (N + 1) (e (Sum.inr l)) (Fin.last (N + 1))) +
                    jetLocMk F e (N + 1)
                      (jetRingMk F (N + 1)
                        (jetEmbedPoly (Nat.le_succ N) (jetLowerTermPrev (F i') N))))
                = ∑ i' : Fin m,
                    jetDepJacInv F e (N + 1) i i' *
                      (-((∑ l : Fin d, jetFreeJac F e (N + 1) i' l *
                          jetLocVar F e (N + 1) (e (Sum.inr l)) (Fin.last (N + 1))) +
                        jetLocMk F e (N + 1)
                          (jetRingMk F (N + 1)
                            (jetEmbedPoly (Nat.le_succ N) (jetLowerTermPrev (F i') N))))) := by
                  rw [← Finset.sum_neg_distrib]
                  apply Finset.sum_congr rfl
                  intro i' _
                  ring
            _ = ∑ i' : Fin m,
                  jetDepJacInv F e (N + 1) i i' *
                    ∑ r : Fin m, jetDepJac F e (N + 1) i' r *
                      jetLocVar F e (N + 1) (e (Sum.inl r)) (Fin.last (N + 1)) := by
                  apply Finset.sum_congr rfl
                  intro i' _
                  rw [hrel i']
            _ = ∑ r : Fin m,
                  (jetDepJacInv F e (N + 1) * jetDepJac F e (N + 1)) i r *
                    jetLocVar F e (N + 1) (e (Sum.inl r)) (Fin.last (N + 1)) := by
                  simp_rw [Finset.mul_sum, ← mul_assoc]
                  rw [Finset.sum_comm]
                  apply Finset.sum_congr rfl
                  intro r _
                  rw [← Finset.sum_mul, Matrix.mul_apply]
            _ = jetLocVar F e (N + 1) (e (Sum.inl i)) (Fin.last (N + 1)) := by
                  rw [jetDepJacInv_mul]
                  have h1 : ∀ r : Fin m,
                      (1 : Matrix (Fin m) (Fin m) (JetRingLoc F e (N + 1))) i r *
                          jetLocVar F e (N + 1) (e (Sum.inl r)) (Fin.last (N + 1)) =
                        if r = i then
                          jetLocVar F e (N + 1) (e (Sum.inl i)) (Fin.last (N + 1))
                        else 0 := by
                    intro r
                    by_cases hr : r = i
                    · subst hr; simp
                    · simp [Ne.symm hr, hr]
                  simp_rw [h1, Finset.sum_ite_eq']
                  simp)

@[simp]
theorem jetRingLocSuccEquivMvPolynomial_transition {m n d : ℕ}
    (F : Fin m → MvPolynomial (Fin n) R) (e : Fin m ⊕ Fin d ≃ Fin n) (N : ℕ)
    (x : JetRingLoc F e N) :
    jetRingLocSuccEquivMvPolynomial F e N (jetTransitionLoc F e (Nat.le_succ N) x) =
      MvPolynomial.C x :=
  jetSuccToPolyR_comp_transition F e N x

@[simp]
theorem jetRingLocSuccEquivMvPolynomial_freeVar {m n d : ℕ}
    (F : Fin m → MvPolynomial (Fin n) R) (e : Fin m ⊕ Fin d ≃ Fin n) (N : ℕ) (l : Fin d) :
    jetRingLocSuccEquivMvPolynomial F e N
        (jetLocVar F e (N + 1) (e (Sum.inr l)) (Fin.last (N + 1))) =
      MvPolynomial.X l :=
  jetSuccToPolyR_freeVar F e N l

@[simp]
theorem jetRingLocSuccEquivMvPolynomial_symm_C {m n d : ℕ}
    (F : Fin m → MvPolynomial (Fin n) R) (e : Fin m ⊕ Fin d ≃ Fin n) (N : ℕ)
    (x : JetRingLoc F e N) :
    (jetRingLocSuccEquivMvPolynomial F e N).symm (MvPolynomial.C x) =
      jetTransitionLoc F e (Nat.le_succ N) x :=
  jetSuccFromPolyR_C F e N x

@[simp]
theorem jetRingLocSuccEquivMvPolynomial_symm_X {m n d : ℕ}
    (F : Fin m → MvPolynomial (Fin n) R) (e : Fin m ⊕ Fin d ≃ Fin n) (N : ℕ) (l : Fin d) :
    (jetRingLocSuccEquivMvPolynomial F e N).symm (MvPolynomial.X l) =
      jetLocVar F e (N + 1) (e (Sum.inr l)) (Fin.last (N + 1)) :=
  jetSuccFromPolyR_X F e N l

/-- The `JetRingLoc F e N`-algebra structure on `JetRingLoc F e (N + 1)` given by
`jetTransitionLoc (Nat.le_succ N)`. -/
@[instance_reducible]
def jetRingLocSuccAlgebra {m n d : ℕ} (F : Fin m → MvPolynomial (Fin n) R)
    (e : Fin m ⊕ Fin d ≃ Fin n) (N : ℕ) :
    Algebra (JetRingLoc F e N) (JetRingLoc F e (N + 1)) :=
  (jetTransitionLoc F e (Nat.le_succ N)).toRingHom.toAlgebra

/-- One-step polynomial isomorphism stated directly as a `JetRingLoc F e N`-algebra equivalence:
`JetRingLoc F e (N + 1) ≃ₐ[JetRingLoc F e N] MvPolynomial (Fin d) (JetRingLoc F e N)`. -/
def jetRingLocSuccEquivMvPolynomialOver {m n d : ℕ} (F : Fin m → MvPolynomial (Fin n) R)
    (e : Fin m ⊕ Fin d ≃ Fin n) (N : ℕ) :
    letI : Algebra (JetRingLoc F e N) (JetRingLoc F e (N + 1)) := jetRingLocSuccAlgebra F e N
    JetRingLoc F e (N + 1) ≃ₐ[JetRingLoc F e N] MvPolynomial (Fin d) (JetRingLoc F e N) := by
  letI : Algebra (JetRingLoc F e N) (JetRingLoc F e (N + 1)) := jetRingLocSuccAlgebra F e N
  exact AlgEquiv.ofCommutes (jetRingLocSuccEquivMvPolynomial F e N).toRingEquiv
    fun x => jetRingLocSuccEquivMvPolynomial_transition F e N x

/-! #### 4.3 Paper X Lemma 10.1: Full `N`-th Jet Bundle Polynomial Isomorphism & Corollaries -/

/-- Index equivalence `Fin d ⊕ (Fin d × Fin N) ≃ Fin d × Fin (N + 1)` mapping `Sum.inl l` to
`(l, Fin.last N)` and `Sum.inr (l, k)` to `(l, k.castSucc)`. -/
def finProdSuccEquiv (d N : ℕ) : Fin d ⊕ (Fin d × Fin N) ≃ Fin d × Fin (N + 1) where
  toFun
    | Sum.inl l => (l, Fin.last N)
    | Sum.inr (l, k) => (l, k.castSucc)
  invFun lk :=
    if h : (lk.2 : ℕ) < N then Sum.inr (lk.1, ⟨lk.2, h⟩) else Sum.inl lk.1
  left_inv
    | Sum.inl l => by simp
    | Sum.inr (l, k) => by simp [k.isLt]
  right_inv lk := by
    by_cases h : (lk.2 : ℕ) < N
    · simp [h]
    · have hlast : lk.2 = Fin.last N := by
        ext
        simp only [Fin.val_last]
        omega
      dsimp only
      rw [dite_eq_right h]
      exact Prod.ext rfl hlast.symm

/-- Helper for `jetRingLocEquivMvPolynomial_succ_transition`. -/
private theorem rename_finProdSuccEquiv_sumAlgEquiv_symm_C {A : Type*} [CommRing A]
    (d N : ℕ) (p : MvPolynomial (Fin d × Fin N) A) :
    MvPolynomial.renameEquiv A (finProdSuccEquiv d N)
        ((MvPolynomial.sumAlgEquiv A (Fin d) (Fin d × Fin N)).symm (MvPolynomial.C p)) =
      MvPolynomial.rename (Prod.map id Fin.castSucc) p := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    rw [MvPolynomial.sumAlgEquiv_symm_C_C, MvPolynomial.renameEquiv_apply, MvPolynomial.rename_C,
      MvPolynomial.rename_C]
  | add p q hp hq =>
    simp only [map_add, hp, hq]
  | mul_X p lk hp =>
    rw [map_mul, map_mul, map_mul, map_mul, hp]
    congr 1
    rw [MvPolynomial.sumAlgEquiv_symm_C_X, MvPolynomial.renameEquiv_apply, MvPolynomial.rename_X,
      MvPolynomial.rename_X]
    rfl

/-- **Paper X Lemma 10.1 (`jetRingLocEquivMvPolynomial`)**:
over the smooth Jacobian minor locus `JetRingLoc F e 0`, the localized `N`-th jet ring
`JetRingLoc F e N` is canonically `JetRingLoc F e 0`-algebra isomorphic to the polynomial ring
`MvPolynomial (Fin d × Fin N) (JetRingLoc F e 0)` in `d * N` variables. -/
def jetRingLocEquivMvPolynomial {m n d : ℕ} (F : Fin m → MvPolynomial (Fin n) R)
    (e : Fin m ⊕ Fin d ≃ Fin n) :
    (N : ℕ) →
      JetRingLoc F e N ≃ₐ[JetRingLoc F e 0] MvPolynomial (Fin d × Fin N) (JetRingLoc F e 0)
  | 0 => (MvPolynomial.isEmptyAlgEquiv (JetRingLoc F e 0) (Fin d × Fin 0)).symm
  | N + 1 =>
    (jetRingLocSuccEquivMvPolynomial F e N).trans <|
      (MvPolynomial.mapAlgEquiv (Fin d) (jetRingLocEquivMvPolynomial F e N)).trans <|
        ((MvPolynomial.sumAlgEquiv (JetRingLoc F e 0) (Fin d) (Fin d × Fin N)).symm).trans <|
          MvPolynomial.renameEquiv (JetRingLoc F e 0) (finProdSuccEquiv d N)

/-- Compatibility of `jetRingLocEquivMvPolynomial` with the one-step transition `N → N + 1`:
it intertwines `jetTransitionLoc (Nat.le_succ N)` with
`MvPolynomial.rename (Prod.map id Fin.castSucc)`. -/
theorem jetRingLocEquivMvPolynomial_succ_transition {m n d : ℕ}
    (F : Fin m → MvPolynomial (Fin n) R) (e : Fin m ⊕ Fin d ≃ Fin n) (N : ℕ)
    (x : JetRingLoc F e N) :
    jetRingLocEquivMvPolynomial F e (N + 1) (jetTransitionLoc F e (Nat.le_succ N) x) =
      MvPolynomial.rename (Prod.map id Fin.castSucc) (jetRingLocEquivMvPolynomial F e N x) := by
  simp only [jetRingLocEquivMvPolynomial, AlgEquiv.trans_apply,
    jetRingLocSuccEquivMvPolynomial_transition, MvPolynomial.mapAlgEquiv_apply,
    MvPolynomial.map_C]
  exact rename_finProdSuccEquiv_sumAlgEquiv_symm_C d N (jetRingLocEquivMvPolynomial F e N x)

/-- Explicit image of every positive-order free jet variable under `jetRingLocEquivMvPolynomial`:
`jetLocVar F e N (e (Sum.inr l)) k.succ` maps to `MvPolynomial.X (l, k)`. -/
theorem jetRingLocEquivMvPolynomial_freeVar {m n d : ℕ} (F : Fin m → MvPolynomial (Fin n) R)
    (e : Fin m ⊕ Fin d ≃ Fin n) (N : ℕ) (l : Fin d) (k : Fin N) :
    jetRingLocEquivMvPolynomial F e N (jetLocVar F e N (e (Sum.inr l)) k.succ) =
      MvPolynomial.X (l, k) := by
  induction N with
  | zero =>
    exact Fin.elim0 k
  | succ N ih =>
    by_cases hk : (k : ℕ) < N
    · let k' : Fin N := ⟨k.val, hk⟩
      have hsucc_eq : k.succ = Fin.castLE (Nat.succ_le_succ (Nat.le_succ N)) k'.succ := rfl
      rw [hsucc_eq, ← jetTransitionLoc_var F e (Nat.le_succ N),
        jetRingLocEquivMvPolynomial_succ_transition, ih k', MvPolynomial.rename_X]
      rfl
    · have hlast : k = Fin.last N := by
        ext
        simp only [Fin.val_last]
        omega
      subst hlast
      have hsucc_last : (Fin.last N).succ = Fin.last (N + 1) := rfl
      rw [hsucc_last]
      simp only [jetRingLocEquivMvPolynomial, AlgEquiv.trans_apply,
        jetRingLocSuccEquivMvPolynomial_freeVar, MvPolynomial.mapAlgEquiv_apply,
        MvPolynomial.map_X, MvPolynomial.sumAlgEquiv_symm_X, MvPolynomial.renameEquiv_apply,
        MvPolynomial.rename_X]
      rfl

theorem jetRingLocEquivMvPolynomial_symm_X {m n d : ℕ} (F : Fin m → MvPolynomial (Fin n) R)
    (e : Fin m ⊕ Fin d ≃ Fin n) (N : ℕ) (l : Fin d) (k : Fin N) :
    (jetRingLocEquivMvPolynomial F e N).symm (MvPolynomial.X (l, k)) =
      jetLocVar F e N (e (Sum.inr l)) k.succ := by
  rw [← jetRingLocEquivMvPolynomial_freeVar F e N l k, AlgEquiv.symm_apply_apply]

/-- Full transition compatibility of `jetRingLocEquivMvPolynomial`: for all `M ≤ N`,
`jetTransitionLoc F e hMN` corresponds under `jetRingLocEquivMvPolynomial` to
`MvPolynomial.rename (Prod.map id (Fin.castLE hMN))`. -/
theorem jetRingLocEquivMvPolynomial_transition {m n d M N : ℕ}
    (F : Fin m → MvPolynomial (Fin n) R) (e : Fin m ⊕ Fin d ≃ Fin n) (hMN : M ≤ N)
    (x : JetRingLoc F e M) :
    jetRingLocEquivMvPolynomial F e N (jetTransitionLoc F e hMN x) =
      MvPolynomial.rename (Prod.map id (Fin.castLE hMN))
        (jetRingLocEquivMvPolynomial F e M x) := by
  induction N with
  | zero =>
    obtain rfl : M = 0 := Nat.eq_zero_of_le_zero hMN
    rw [jetTransitionLoc_refl, AlgHom.id_apply]
    have hfun : (Prod.map (id : Fin d → Fin d) (Fin.castLE (le_refl 0))) = id := by
      ext ⟨l, k⟩
      · rfl
      · exact Fin.elim0 k
    rw [hfun]
    exact (AlgHom.congr_fun MvPolynomial.rename_id _).symm
  | succ N ih =>
    by_cases h : M = N + 1
    · subst h
      rw [jetTransitionLoc_refl, AlgHom.id_apply]
      have hfun : (Prod.map (id : Fin d → Fin d) (Fin.castLE (le_refl (N + 1)))) = id := by
        ext ⟨l, k⟩ <;> rfl
      rw [hfun]
      exact (AlgHom.congr_fun MvPolynomial.rename_id _).symm
    · have hMN' : M ≤ N := Nat.le_of_lt_succ (Nat.lt_of_le_of_ne hMN h)
      have hcomp : jetTransitionLoc F e hMN x =
          jetTransitionLoc F e (Nat.le_succ N) (jetTransitionLoc F e hMN' x) := by
        rw [← AlgHom.comp_apply, jetTransitionLoc_comp]
      rw [hcomp, jetRingLocEquivMvPolynomial_succ_transition, ih hMN',
        MvPolynomial.rename_rename]
      rfl

/-- **Paper X Lemma 10.1 (leading `m × m` minor specialization, `jetRingEquivMvPolynomial`)**:
when `m ≤ n`, over the localization away from the leading `m × m` Jacobian minor, the `N`-th jet
ring is canonically isomorphic to `MvPolynomial (Fin (n - m) × Fin N) (JetRingLoc F _ 0)`. -/
def jetRingEquivMvPolynomial {m n : ℕ} (F : Fin m → MvPolynomial (Fin n) R)
    (hmn : m ≤ n) (N : ℕ) :
    JetRingLoc F (leadingSplit hmn) N ≃ₐ[JetRingLoc F (leadingSplit hmn) 0]
      MvPolynomial (Fin (n - m) × Fin N) (JetRingLoc F (leadingSplit hmn) 0) :=
  jetRingLocEquivMvPolynomial F (leadingSplit hmn) N

/-- **Freeness corollary (`jetRingLoc_free`)**: `JetRingLoc F e N` is a free module over
`JetRingLoc F e 0` for every `N : ℕ`. -/
theorem jetRingLoc_free {m n d : ℕ} (F : Fin m → MvPolynomial (Fin n) R)
    (e : Fin m ⊕ Fin d ≃ Fin n) (N : ℕ) :
    Module.Free (JetRingLoc F e 0) (JetRingLoc F e N) :=
  Module.Free.of_equiv (jetRingLocEquivMvPolynomial F e N).symm.toLinearEquiv

/-- **Flatness corollary (`jetRingLoc_flat`)**: `JetRingLoc F e N` is a flat module over
`JetRingLoc F e 0` for every `N : ℕ`. -/
theorem jetRingLoc_flat {m n d : ℕ} (F : Fin m → MvPolynomial (Fin n) R)
    (e : Fin m ⊕ Fin d ≃ Fin n) (N : ℕ) :
    Module.Flat (JetRingLoc F e 0) (JetRingLoc F e N) := by
  have := jetRingLoc_free F e N
  exact Module.Flat.of_free

/-- **One-step freeness**: `JetRingLoc F e (N + 1)` is a free module over `JetRingLoc F e N`. -/
theorem jetRingLoc_succ_free {m n d : ℕ} (F : Fin m → MvPolynomial (Fin n) R)
    (e : Fin m ⊕ Fin d ≃ Fin n) (N : ℕ) :
    letI : Algebra (JetRingLoc F e N) (JetRingLoc F e (N + 1)) := jetRingLocSuccAlgebra F e N
    Module.Free (JetRingLoc F e N) (JetRingLoc F e (N + 1)) := by
  let _ : Algebra (JetRingLoc F e N) (JetRingLoc F e (N + 1)) := jetRingLocSuccAlgebra F e N
  exact Module.Free.of_equiv (jetRingLocSuccEquivMvPolynomialOver F e N).symm.toLinearEquiv

/-- **Injectivity of all smooth jet transition maps (`jetTrunc_injective`)**:
for every `M ≤ N`, `jetTransitionLoc F e hMN : JetRingLoc F e M →ₐ[R] JetRingLoc F e N` is
injective. -/
theorem jetTrunc_injective {m n d M N : ℕ} (F : Fin m → MvPolynomial (Fin n) R)
    (e : Fin m ⊕ Fin d ≃ Fin n) (hMN : M ≤ N) :
    Function.Injective (jetTransitionLoc F e hMN) := by
  intro x y hxy
  have h1 := congrArg (jetRingLocEquivMvPolynomial F e N) hxy
  rw [jetRingLocEquivMvPolynomial_transition, jetRingLocEquivMvPolynomial_transition] at h1
  have hinj : Function.Injective (Prod.map (id : Fin d → Fin d) (Fin.castLE hMN)) :=
    Function.Injective.prodMap Function.injective_id (Fin.castLE_injective hMN)
  exact (jetRingLocEquivMvPolynomial F e M).injective (MvPolynomial.rename_injective _ hinj h1)

/-- **Domain transfer to all jet orders (`isDomain_jetRingLoc_of_isDomain`)**:
if the smooth base ring `JetRingLoc F e 0` is an integral domain, then `JetRingLoc F e N` is an
integral domain for ALL `N : ℕ`. -/
theorem isDomain_jetRingLoc_of_isDomain {m n d : ℕ} (F : Fin m → MvPolynomial (Fin n) R)
    (e : Fin m ⊕ Fin d ≃ Fin n) [IsDomain (JetRingLoc F e 0)] (N : ℕ) :
    IsDomain (JetRingLoc F e N) :=
  (jetRingLocEquivMvPolynomial F e N).toRingEquiv.isDomain_iff.2 inferInstance

/-- If the base coordinate ring `JetRing F 0` is an integral domain and `jetMinor₀ F e ≠ 0`,
then `JetRingLoc F e N` is an integral domain for ALL `N : ℕ`. -/
theorem isDomain_jetRingLoc_of_base_isDomain {m n d : ℕ} (F : Fin m → MvPolynomial (Fin n) R)
    (e : Fin m ⊕ Fin d ≃ Fin n) [IsDomain (JetRing F 0)] (hΔ : jetMinor₀ F e ≠ 0) (N : ℕ) :
    IsDomain (JetRingLoc F e N) := by
  have hΔ' : jetMinor F e 0 ≠ 0 := by
    simpa [jetMinor, jetTransition_refl] using hΔ
  have : IsDomain (JetRingLoc F e 0) :=
    IsLocalization.Away.isDomain (S := JetRingLoc F e 0) hΔ'
  exact isDomain_jetRingLoc_of_isDomain F e N

/-- **Reducedness transfer to all jet orders (`isReduced_jetRingLoc_of_isReduced`)**:
if `JetRingLoc F e 0` is reduced, then `JetRingLoc F e N` is reduced for ALL `N : ℕ`. -/
theorem isReduced_jetRingLoc_of_isReduced {m n d : ℕ} (F : Fin m → MvPolynomial (Fin n) R)
    (e : Fin m ⊕ Fin d ≃ Fin n) [IsReduced (JetRingLoc F e 0)] (N : ℕ) :
    IsReduced (JetRingLoc F e N) := by
  rw [isReduced_iff]
  intro x ⟨k, hk⟩
  have hmap : ((jetRingLocEquivMvPolynomial F e N) x) ^ k = 0 := by
    rw [← map_pow, hk, map_zero]
  have hzero : (jetRingLocEquivMvPolynomial F e N) x = 0 :=
    (isReduced_iff _).1 inferInstance _ ⟨k, hmap⟩
  exact (jetRingLocEquivMvPolynomial F e N).injective (by rwa [map_zero])

end SmoothJetBundles

/-! ### Section 5: Infinite Arc Rings `ArcRing F`, Smooth Localization, and Domain Transfer -/

section ArcRings

variable {R : Type*} [CommRing R]

/-- The infinite-order arc polynomial ring `R[X_{j, k} | j < n, k ∈ ℕ]`. -/
abbrev ArcPoly (R : Type*) [CommRing R] (n : ℕ) : Type _ :=
  MvPolynomial (Fin n × ℕ) R

/-- The universal formal power series substitution `j ↦ ∑_{k=0}^∞ X_{j,k} T^k`. -/
def arcSubst (R : Type*) [CommRing R] (n : ℕ) : Fin n → PowerSeries (ArcPoly R n) :=
  fun j => PowerSeries.mk fun k => MvPolynomial.X (j, k)

/-- The `k`-th arc equation `arcEq p k` of a polynomial `p : MvPolynomial (Fin n) R`, defined as
the coefficient of `T^k` in `p(arcSubst)`. -/
def arcEq {n : ℕ} (p : MvPolynomial (Fin n) R) (k : ℕ) : ArcPoly R n :=
  PowerSeries.coeff k (MvPolynomial.aeval (arcSubst R n) p)

/-- Canonical inclusion `JetPoly R n N →ₐ[R] ArcPoly R n` sending `X (j, k)` to `X (j, k.val)`. -/
def jetToArcPoly {n : ℕ} (N : ℕ) : JetPoly R n N →ₐ[R] ArcPoly R n :=
  MvPolynomial.rename fun jk => (jk.1, (jk.2 : ℕ))

@[simp]
theorem jetToArcPoly_X {n : ℕ} (N : ℕ) (j : Fin n) (k : Fin (N + 1)) :
    jetToArcPoly (R := R) N (MvPolynomial.X (j, k)) = MvPolynomial.X (j, (k : ℕ)) :=
  MvPolynomial.rename_X _ (j, k)

theorem jetToArcPoly_comp_embed {n M N : ℕ} (hMN : M ≤ N) :
    (jetToArcPoly (R := R) (n := n) N).comp (jetEmbedPoly hMN) = jetToArcPoly M := by
  apply MvPolynomial.algHom_ext
  rintro ⟨j, k⟩
  simp

/-- Helper: `PowerSeries.coeff k (aeval f p)` depends only on `PowerSeries.coeff r (f j)` for
`r ≤ k`. -/
theorem powerSeries_coeff_aeval_eq_of_coeff_le {n : ℕ} {S : Type*} [CommRing S] [Algebra R S]
    (p : MvPolynomial (Fin n) R) (k : ℕ) (f g : Fin n → PowerSeries S)
    (hfg : ∀ j, ∀ r ≤ k, PowerSeries.coeff r (f j) = PowerSeries.coeff r (g j)) :
    PowerSeries.coeff k (MvPolynomial.aeval f p) =
      PowerSeries.coeff k (MvPolynomial.aeval g p) := by
  let I : Ideal (PowerSeries S) := Ideal.span {(PowerSeries.X : PowerSeries S) ^ (k + 1)}
  have hmem : ∀ j, f j - g j ∈ I := by
    intro j
    rw [Ideal.mem_span_singleton]
    refine ⟨PowerSeries.mk fun r => PowerSeries.coeff (k + 1 + r) (f j - g j), ?_⟩
    exact powerSeries_eq_X_pow_mul_of_coeff_lt (k + 1) (f j - g j) fun r hr => by
      simp [map_sub, hfg j r (Nat.le_of_lt_succ hr)]
  have hsub := aeval_sub_mem_of_sub_mem I p hmem
  have hzero := powerSeries_coeff_eq_zero_of_mem_span_X_pow (Nat.lt_succ_self k) hsub
  rw [map_sub] at hzero
  exact sub_eq_zero.1 hzero

/-- Helper: applying a coefficient homomorphism `φ : A →ₐ[R] B` commutes with evaluating an
`R`-polynomial at `f : Fin n → PowerSeries A` and extracting the `k`-th coefficient. -/
theorem map_coeff_aeval_powerSeries {n : ℕ} {A B : Type*} [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] (φ : A →ₐ[R] B) (f : Fin n → PowerSeries A)
    (p : MvPolynomial (Fin n) R) (k : ℕ) :
    φ (PowerSeries.coeff k (MvPolynomial.aeval f p)) =
      PowerSeries.coeff k (MvPolynomial.aeval (fun j => PowerSeries.map φ.toRingHom (f j)) p) := by
  let ψ : PowerSeries A →ₐ[R] PowerSeries B :=
    { toRingHom := PowerSeries.map φ.toRingHom
      commutes' := fun r => by
        change PowerSeries.map φ.toRingHom (algebraMap R (PowerSeries A) r) =
          algebraMap R (PowerSeries B) r
        rw [IsScalarTower.algebraMap_apply R A (PowerSeries A),
          IsScalarTower.algebraMap_apply R B (PowerSeries B), PowerSeries.algebraMap_eq,
          PowerSeries.algebraMap_eq, PowerSeries.map_C]
        exact congrArg PowerSeries.C (φ.commutes r) }
  have hcomp := MvPolynomial.comp_aeval_apply f ψ p
  have hcoeff : ∀ q : PowerSeries A, φ (PowerSeries.coeff k q) = PowerSeries.coeff k (ψ q) :=
    fun q => (PowerSeries.coeff_map φ.toRingHom k q).symm
  rw [hcoeff, hcomp]
  rfl

/-- Helper: evaluating an `R`-polynomial at polynomials coerced to `PowerSeries` matches its
evaluation in `Polynomial`. -/
theorem powerSeries_coeff_aeval_coe_poly {n : ℕ} {S : Type*} [CommRing S] [Algebra R S]
    (p : MvPolynomial (Fin n) R) (f : Fin n → Polynomial S) (k : ℕ) :
    PowerSeries.coeff k (MvPolynomial.aeval (fun j => (f j : PowerSeries S)) p) =
      (MvPolynomial.aeval f p).coeff k := by
  let ι : Polynomial S →ₐ[R] PowerSeries S :=
    { toRingHom := Polynomial.coeToPowerSeries.ringHom
      commutes' := fun r => by
        change ((algebraMap R (Polynomial S) r : Polynomial S) : PowerSeries S) =
          algebraMap R (PowerSeries S) r
        rw [IsScalarTower.algebraMap_apply R S (Polynomial S),
          IsScalarTower.algebraMap_apply R S (PowerSeries S)]
        simp [Polynomial.coe_C, PowerSeries.algebraMap_eq] }
  have hcomp := MvPolynomial.comp_aeval_apply f ι p
  change PowerSeries.coeff k (MvPolynomial.aeval (fun j => ι (f j)) p) = _
  rw [← hcomp]
  exact Polynomial.coeff_coe (MvPolynomial.aeval f p) k

/-- `jetToArcPoly N` sends the `k`-th jet equation `jetEq p k` to the `k`-th arc equation
`arcEq p k.val`. -/
theorem jetToArcPoly_jetEq {n : ℕ} (N : ℕ) (p : MvPolynomial (Fin n) R) (k : Fin (N + 1)) :
    jetToArcPoly (R := R) N (jetEq p k) = arcEq p (k : ℕ) := by
  unfold jetEq arcEq
  rw [map_coeff_aeval_poly, ← powerSeries_coeff_aeval_coe_poly]
  apply powerSeries_coeff_aeval_eq_of_coeff_le p (k : ℕ)
  intro j r hr
  have hrN : r < N + 1 := Nat.lt_of_le_of_lt hr k.isLt
  rw [Polynomial.coeff_coe, Polynomial.coeff_map, coeff_jetSubst, dite_eq_left hrN,
    arcSubst, PowerSeries.coeff_mk]
  exact jetToArcPoly_X N j ⟨r, hrN⟩

/-- The infinite-order arc ideal of `F : Fin m → MvPolynomial (Fin n) R` in `ArcPoly R n`,
generated by all arc equations `arcEq (F i) k` for `i : Fin m` and `k : ℕ`. -/
def arcIdeal {m n : ℕ} (F : Fin m → MvPolynomial (Fin n) R) : Ideal (ArcPoly R n) :=
  Ideal.span { p : ArcPoly R n | ∃ (i : Fin m) (k : ℕ), p = arcEq (F i) k }

/-- The infinite-order algebraic arc ring `ArcRing F := ArcPoly R n ⧸ arcIdeal F`. -/
abbrev ArcRing {m n : ℕ} (F : Fin m → MvPolynomial (Fin n) R) : Type _ :=
  ArcPoly R n ⧸ arcIdeal F

/-- Canonical quotient `R`-algebra map `ArcPoly R n →ₐ[R] ArcRing F`. -/
def arcRingMk {m n : ℕ} (F : Fin m → MvPolynomial (Fin n) R) : ArcPoly R n →ₐ[R] ArcRing F :=
  Ideal.Quotient.mkₐ R (arcIdeal F)

/-- The image of the arc variable `X_{j, k}` in `ArcRing F`. -/
def arcRingVar {m n : ℕ} (F : Fin m → MvPolynomial (Fin n) R) (j : Fin n) (k : ℕ) : ArcRing F :=
  arcRingMk F (MvPolynomial.X (j, k))

@[simp]
theorem arcRingMk_arcEq {m n : ℕ} (F : Fin m → MvPolynomial (Fin n) R) (i : Fin m) (k : ℕ) :
    arcRingMk F (arcEq (F i) k) = 0 :=
  (Ideal.Quotient.eq_zero_iff_mem).2 (Ideal.subset_span ⟨i, k, rfl⟩)

/-- Universal lift of an `R`-algebra homomorphism out of `ArcRing F`. -/
def arcRingLift {m n : ℕ} {S : Type*} [CommRing S] [Algebra R S]
    (F : Fin m → MvPolynomial (Fin n) R) (φ : ArcPoly R n →ₐ[R] S)
    (hφ : ∀ i k, φ (arcEq (F i) k) = 0) : ArcRing F →ₐ[R] S :=
  Ideal.Quotient.liftₐ (arcIdeal F) φ fun p hp => by
    have hle : arcIdeal F ≤ RingHom.ker φ.toRingHom := by
      rw [arcIdeal, Ideal.span_le]
      rintro _ ⟨i, k, rfl⟩
      exact hφ i k
    exact hle hp

@[simp]
theorem arcRingLift_mk {m n : ℕ} {S : Type*} [CommRing S] [Algebra R S]
    (F : Fin m → MvPolynomial (Fin n) R) (φ : ArcPoly R n →ₐ[R] S)
    (hφ : ∀ i k, φ (arcEq (F i) k) = 0) (p : ArcPoly R n) :
    arcRingLift F φ hφ (arcRingMk F p) = φ p :=
  rfl

theorem arcRing_algHom_ext {m n : ℕ} {S : Type*} [CommRing S] [Algebra R S]
    (F : Fin m → MvPolynomial (Fin n) R) {φ ψ : ArcRing F →ₐ[R] S}
    (h : ∀ j k, φ (arcRingVar F j k) = ψ (arcRingVar F j k)) :
    φ = ψ := by
  have hcomp : φ.comp (arcRingMk F) = ψ.comp (arcRingMk F) := by
    apply MvPolynomial.algHom_ext
    rintro ⟨j, k⟩
    exact h j k
  ext x
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
  exact AlgHom.congr_fun hcomp p

/-- Canonical map `jetToArc F N : JetRing F N →ₐ[R] ArcRing F` from the `N`-th jet ring into
the infinite-order arc ring. -/
def jetToArc {m n : ℕ} (F : Fin m → MvPolynomial (Fin n) R) (N : ℕ) :
    JetRing F N →ₐ[R] ArcRing F :=
  jetRingLift F N ((arcRingMk F).comp (jetToArcPoly N)) fun i k => by
    simp only [AlgHom.comp_apply, jetToArcPoly_jetEq, arcRingMk_arcEq]

@[simp]
theorem jetToArc_mk {m n : ℕ} (F : Fin m → MvPolynomial (Fin n) R) (N : ℕ) (p : JetPoly R n N) :
    jetToArc F N (jetRingMk F N p) = arcRingMk F (jetToArcPoly N p) :=
  rfl

@[simp]
theorem jetToArc_var {m n : ℕ} (F : Fin m → MvPolynomial (Fin n) R) (N : ℕ)
    (j : Fin n) (k : Fin (N + 1)) :
    jetToArc F N (jetRingVar F N j k) = arcRingVar F j (k : ℕ) := by
  simp [jetRingVar, arcRingVar]

theorem jetToArc_comp_transition {m n M N : ℕ} (F : Fin m → MvPolynomial (Fin n) R)
    (hMN : M ≤ N) :
    (jetToArc F N).comp (jetTransition F hMN) = jetToArc F M := by
  apply jetRing_algHom_ext
  intro j k
  simp

/-- Every element of `ArcPoly R n` lifts to `JetPoly R n N` for some finite jet order `N`. -/
theorem arcPoly_exists_jet_lift {n : ℕ} (p : ArcPoly R n) :
    ∃ (N : ℕ) (q : JetPoly R n N), jetToArcPoly N q = p := by
  induction p using MvPolynomial.induction_on with
  | C r =>
    exact ⟨0, MvPolynomial.C r, by simp⟩
  | add p₁ p₂ h₁ h₂ =>
    obtain ⟨N₁, q₁, rfl⟩ := h₁
    obtain ⟨N₂, q₂, rfl⟩ := h₂
    let N := max N₁ N₂
    refine ⟨N, jetEmbedPoly (le_max_left N₁ N₂) q₁ + jetEmbedPoly (le_max_right N₁ N₂) q₂, ?_⟩
    rw [map_add, ← AlgHom.comp_apply, jetToArcPoly_comp_embed, ← AlgHom.comp_apply,
      jetToArcPoly_comp_embed]
  | mul_X p jk hp =>
    obtain ⟨N₁, q₁, rfl⟩ := hp
    let N := max N₁ jk.2
    have hlt : jk.2 < N + 1 := Nat.lt_succ_of_le (le_max_right N₁ jk.2)
    refine ⟨N, jetEmbedPoly (le_max_left N₁ jk.2) q₁ * MvPolynomial.X (jk.1, ⟨jk.2, hlt⟩), ?_⟩
    rw [map_mul, ← AlgHom.comp_apply, jetToArcPoly_comp_embed, jetToArcPoly_X]

/-- Every element of `ArcRing F` lies in the image of `jetToArc F N` for some finite `N`. -/
theorem arcRing_exists_jet_lift {m n : ℕ} (F : Fin m → MvPolynomial (Fin n) R) (x : ArcRing F) :
    ∃ (N : ℕ) (y : JetRing F N), jetToArc F N y = x := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨N, q, rfl⟩ := arcPoly_exists_jet_lift p
  exact ⟨N, jetRingMk F N q, rfl⟩

/-- **Colimit universal property of `ArcRing F`**: any compatible family of `R`-algebra
homomorphisms `φ N : JetRing F N →ₐ[R] S` factors through `ArcRing F →ₐ[R] S`. -/
def arcRingColimitLift {m n : ℕ} {S : Type*} [CommRing S] [Algebra R S]
    (F : Fin m → MvPolynomial (Fin n) R) (φ : ∀ N : ℕ, JetRing F N →ₐ[R] S)
    (hφ : ∀ M N (hMN : M ≤ N), (φ N).comp (jetTransition F hMN) = φ M) :
    ArcRing F →ₐ[R] S :=
  arcRingLift F
    (MvPolynomial.aeval fun jk : Fin n × ℕ => φ jk.2 (jetRingVar F jk.2 jk.1 (Fin.last jk.2)))
    fun i k => by
      let ψ : ArcPoly R n →ₐ[R] S :=
        MvPolynomial.aeval fun jk : Fin n × ℕ => φ jk.2 (jetRingVar F jk.2 jk.1 (Fin.last jk.2))
      have hcomp : ψ.comp (jetToArcPoly k) = (φ k).comp (jetRingMk F k) := by
        apply MvPolynomial.algHom_ext
        rintro ⟨j, r⟩
        simp only [AlgHom.comp_apply, jetToArcPoly_X, ψ, MvPolynomial.aeval_X]
        have hle : (r : ℕ) ≤ k := Nat.le_of_lt_succ r.isLt
        have htr := AlgHom.congr_fun (hφ (r : ℕ) k hle) (jetRingVar F (r : ℕ) j (Fin.last (r : ℕ)))
        rw [AlgHom.comp_apply, jetTransition_var] at htr
        rw [← htr]
        congr 1
      have heq := AlgHom.congr_fun hcomp (jetEq (F i) (Fin.last k))
      simp only [AlgHom.comp_apply, jetToArcPoly_jetEq, Fin.val_last, jetRingMk_jetEq,
        map_zero] at heq
      exact heq

theorem arcRingColimitLift_comp {m n : ℕ} {S : Type*} [CommRing S] [Algebra R S]
    (F : Fin m → MvPolynomial (Fin n) R) (φ : ∀ N : ℕ, JetRing F N →ₐ[R] S)
    (hφ : ∀ M N (hMN : M ≤ N), (φ N).comp (jetTransition F hMN) = φ M) (N : ℕ) :
    (arcRingColimitLift F φ hφ).comp (jetToArc F N) = φ N := by
  apply jetRing_algHom_ext
  intro j k
  simp only [AlgHom.comp_apply, jetToArc_var, arcRingVar, arcRingColimitLift, arcRingLift_mk,
    MvPolynomial.aeval_X]
  have hle : (k : ℕ) ≤ N := Nat.le_of_lt_succ k.isLt
  have htr := AlgHom.congr_fun (hφ (k : ℕ) N hle) (jetRingVar F (k : ℕ) j (Fin.last (k : ℕ)))
  rw [AlgHom.comp_apply, jetTransition_var] at htr
  rw [← htr]
  congr 1

theorem arcRingColimitLift_unique {m n : ℕ} {S : Type*} [CommRing S] [Algebra R S]
    (F : Fin m → MvPolynomial (Fin n) R) {Φ₁ Φ₂ : ArcRing F →ₐ[R] S}
    (h : ∀ N : ℕ, Φ₁.comp (jetToArc F N) = Φ₂.comp (jetToArc F N)) :
    Φ₁ = Φ₂ := by
  apply arcRing_algHom_ext
  intro j k
  have hk := AlgHom.congr_fun (h k) (jetRingVar F k j (Fin.last k))
  simpa [jetToArc_var] using hk

/-- An `S[[T]]`-valued formal arc on `V(F)`. -/
abbrev ArcPoint {m n : ℕ} (F : Fin m → MvPolynomial (Fin n) R)
    (S : Type*) [CommRing S] [Algebra R S] : Type _ :=
  { a : Fin n → PowerSeries S // ∀ i : Fin m, MvPolynomial.aeval a (F i) = 0 }

/-- **Universal property of the infinite arc ring (`arcRingHomEquiv`)**:
`R`-algebra homomorphisms `ArcRing F →ₐ[R] S` correspond bijectively to `S[[T]]`-valued formal
arcs on `V(F)`. -/
def arcRingHomEquiv {m n : ℕ} (F : Fin m → MvPolynomial (Fin n) R)
    (S : Type*) [CommRing S] [Algebra R S] :
    (ArcRing F →ₐ[R] S) ≃ ArcPoint F S where
  toFun φ :=
    ⟨fun j => PowerSeries.mk fun k => φ (arcRingVar F j k),
      fun i => by
        ext k
        rw [map_zero]
        have hf : ∀ j,
            PowerSeries.map (φ.comp (arcRingMk F)).toRingHom (arcSubst R n j) =
              PowerSeries.mk fun r => φ (arcRingVar F j r) := by
          intro j
          ext r
          rw [PowerSeries.coeff_map, arcSubst, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
          rfl
        have hval := map_coeff_aeval_powerSeries (φ.comp (arcRingMk F)) (arcSubst R n) (F i) k
        simp_rw [hf] at hval
        rw [← hval, AlgHom.comp_apply]
        change φ (arcRingMk F (arcEq (F i) k)) = 0
        rw [arcRingMk_arcEq, map_zero]⟩
  invFun a :=
    arcRingLift F
      (MvPolynomial.aeval fun jk : Fin n × ℕ => PowerSeries.coeff jk.2 (a.val jk.1))
      fun i k => by
        let ψ : ArcPoly R n →ₐ[R] S :=
          MvPolynomial.aeval fun jk : Fin n × ℕ => PowerSeries.coeff jk.2 (a.val jk.1)
        change ψ (arcEq (F i) k) = 0
        unfold arcEq
        rw [map_coeff_aeval_powerSeries]
        have ha : ∀ j, PowerSeries.map ψ.toRingHom (arcSubst R n j) = a.val j := by
          intro j
          ext r
          rw [PowerSeries.coeff_map, arcSubst, PowerSeries.coeff_mk]
          simp [ψ]
        simp_rw [ha]
        rw [a.property i, map_zero]
  left_inv φ := by
    apply arcRing_algHom_ext
    intro j k
    simp [arcRingVar]
  right_inv a := by
    apply Subtype.ext
    ext j k
    simp [arcRingVar]

/-! #### 5.1 Smooth Localized Arc Ring `ArcRingLoc F e`, Polynomial Isomorphism & Domain Transfer -/

/-- The Jacobian minor element in the infinite arc ring `ArcRing F`, pulled back from
`JetRing F 0`. -/
def arcMinor {m n d : ℕ} (F : Fin m → MvPolynomial (Fin n) R) (e : Fin m ⊕ Fin d ≃ Fin n) :
    ArcRing F :=
  jetToArc F 0 (jetMinor₀ F e)

@[simp]
theorem jetToArc_jetMinor {m n d : ℕ} (F : Fin m → MvPolynomial (Fin n) R)
    (e : Fin m ⊕ Fin d ≃ Fin n) (N : ℕ) :
    jetToArc F N (jetMinor F e N) = arcMinor F e := by
  unfold jetMinor arcMinor
  rw [← AlgHom.comp_apply, jetToArc_comp_transition]

/-- The smooth localized infinite-order arc ring
`ArcRingLoc F e := Localization.Away (arcMinor F e)`. -/
abbrev ArcRingLoc {m n d : ℕ} (F : Fin m → MvPolynomial (Fin n) R)
    (e : Fin m ⊕ Fin d ≃ Fin n) : Type _ :=
  Localization.Away (arcMinor F e)

/-- Canonical localization map `ArcRing F →ₐ[R] ArcRingLoc F e`. -/
def arcLocMk {m n d : ℕ} (F : Fin m → MvPolynomial (Fin n) R) (e : Fin m ⊕ Fin d ≃ Fin n) :
    ArcRing F →ₐ[R] ArcRingLoc F e :=
  IsScalarTower.toAlgHom R (ArcRing F) (ArcRingLoc F e)

/-- The image of the arc variable `X_{j, k}` in `ArcRingLoc F e`. -/
def arcLocVar {m n d : ℕ} (F : Fin m → MvPolynomial (Fin n) R) (e : Fin m ⊕ Fin d ≃ Fin n)
    (j : Fin n) (k : ℕ) : ArcRingLoc F e :=
  arcLocMk F e (arcRingVar F j k)

theorem arcRingLoc_algHom_ext {m n d : ℕ} {S : Type*} [CommRing S] [Algebra R S]
    (F : Fin m → MvPolynomial (Fin n) R) (e : Fin m ⊕ Fin d ≃ Fin n)
    {φ ψ : ArcRingLoc F e →ₐ[R] S}
    (h : ∀ j k, φ (arcLocVar F e j k) = ψ (arcLocVar F e j k)) :
    φ = ψ := by
  have harc : φ.comp (arcLocMk F e) = ψ.comp (arcLocMk F e) := arcRing_algHom_ext F h
  have hring : φ.toRingHom.comp (algebraMap (ArcRing F) (ArcRingLoc F e)) =
      ψ.toRingHom.comp (algebraMap (ArcRing F) (ArcRingLoc F e)) :=
    congrArg AlgHom.toRingHom harc
  exact AlgHom.toRingHom_injective
    (IsLocalization.ringHom_ext (Submonoid.powers (arcMinor F e)) hring)

/-- Canonical `R`-algebra map `jetToArcLoc F e N : JetRingLoc F e N →ₐ[R] ArcRingLoc F e`. -/
def jetToArcLoc {m n d : ℕ} (F : Fin m → MvPolynomial (Fin n) R) (e : Fin m ⊕ Fin d ≃ Fin n)
    (N : ℕ) : JetRingLoc F e N →ₐ[R] ArcRingLoc F e :=
  IsLocalization.Away.liftAlgHom (jetMinor F e N)
    (f := (arcLocMk F e).comp (jetToArc F N))
    (by
      rw [AlgHom.comp_apply, jetToArc_jetMinor]
      exact IsLocalization.Away.algebraMap_isUnit (arcMinor F e))

@[simp]
theorem jetToArcLoc_mk {m n d : ℕ} (F : Fin m → MvPolynomial (Fin n) R)
    (e : Fin m ⊕ Fin d ≃ Fin n) (N : ℕ) (x : JetRing F N) :
    jetToArcLoc F e N (jetLocMk F e N x) = arcLocMk F e (jetToArc F N x) := by
  unfold jetToArcLoc jetLocMk
  exact IsLocalization.Away.lift_eq (jetMinor F e N)
    (g := ((arcLocMk F e).comp (jetToArc F N)).toRingHom)
    (by
      change IsUnit (arcLocMk F e (jetToArc F N (jetMinor F e N)))
      rw [jetToArc_jetMinor]
      exact IsLocalization.Away.algebraMap_isUnit (arcMinor F e)) x

@[simp]
theorem jetToArcLoc_var {m n d : ℕ} (F : Fin m → MvPolynomial (Fin n) R)
    (e : Fin m ⊕ Fin d ≃ Fin n) (N : ℕ) (j : Fin n) (k : Fin (N + 1)) :
    jetToArcLoc F e N (jetLocVar F e N j k) = arcLocVar F e j (k : ℕ) := by
  simp [jetLocVar, arcLocVar]

theorem jetToArcLoc_comp_transition {m n d M N : ℕ} (F : Fin m → MvPolynomial (Fin n) R)
    (e : Fin m ⊕ Fin d ≃ Fin n) (hMN : M ≤ N) :
    (jetToArcLoc F e N).comp (jetTransitionLoc F e hMN) = jetToArcLoc F e M := by
  apply jetRingLoc_algHom_ext
  intro j k
  simp

/-- Canonical `JetRingLoc F e 0`-algebra structure on `ArcRingLoc F e` via `jetToArcLoc F e 0`. -/
instance instAlgebraArcRingLocBase {m n d : ℕ} (F : Fin m → MvPolynomial (Fin n) R)
    (e : Fin m ⊕ Fin d ≃ Fin n) : Algebra (JetRingLoc F e 0) (ArcRingLoc F e) :=
  (jetToArcLoc F e 0).toRingHom.toAlgebra

instance instIsScalarTowerArcRingLocBase {m n d : ℕ} (F : Fin m → MvPolynomial (Fin n) R)
    (e : Fin m ⊕ Fin d ≃ Fin n) :
    IsScalarTower R (JetRingLoc F e 0) (ArcRingLoc F e) :=
  IsScalarTower.of_algebraMap_eq fun r => ((jetToArcLoc F e 0).commutes r).symm

/-- `JetRingLoc F e 0`-algebra homomorphism
`JetRingLoc F e N →ₐ[JetRingLoc F e 0] ArcRingLoc F e`. -/
def jetToArcLocBase {m n d : ℕ} (F : Fin m → MvPolynomial (Fin n) R) (e : Fin m ⊕ Fin d ≃ Fin n)
    (N : ℕ) : JetRingLoc F e N →ₐ[JetRingLoc F e 0] ArcRingLoc F e where
  toRingHom := (jetToArcLoc F e N).toRingHom
  commutes' x := by
    rw [algebraMap_jetRingLocBase_apply]
    change (jetToArcLoc F e N).comp (jetTransitionLoc F e (Nat.zero_le N)) x = jetToArcLoc F e 0 x
    rw [jetToArcLoc_comp_transition]

/-- Compatibility of a `JetRingLoc F e 0`-algebra cocone after restricting to `JetRing F N`. -/
theorem arcRingLoc_colimit_compat {m n d : ℕ} {S : Type*} [CommRing S] [Algebra R S]
    (F : Fin m → MvPolynomial (Fin n) R) (e : Fin m ⊕ Fin d ≃ Fin n)
    [Algebra (JetRingLoc F e 0) S] [IsScalarTower R (JetRingLoc F e 0) S]
    (φ : ∀ N : ℕ, JetRingLoc F e N →ₐ[JetRingLoc F e 0] S)
    (hφ : ∀ M N (hMN : M ≤ N), (φ N).comp (jetTransitionLocBase F e hMN) = φ M)
    (M N : ℕ) (hMN : M ≤ N) :
    (((φ N).restrictScalars R).comp (jetLocMk F e N)).comp (jetTransition F hMN) =
      ((φ M).restrictScalars R).comp (jetLocMk F e M) := by
  apply jetRing_algHom_ext
  intro j k
  have htr := AlgHom.congr_fun (hφ M N hMN) (jetLocVar F e M j k)
  simpa [jetLocVar] using htr

/-- The image of `arcMinor F e` under an `ArcRing F` colimit lift from `JetRingLoc F e N` is a
unit. -/
theorem arcRingLoc_colimit_isUnit {m n d : ℕ} {S : Type*} [CommRing S] [Algebra R S]
    (F : Fin m → MvPolynomial (Fin n) R) (e : Fin m ⊕ Fin d ≃ Fin n)
    [Algebra (JetRingLoc F e 0) S] [IsScalarTower R (JetRingLoc F e 0) S]
    (φ : ∀ N : ℕ, JetRingLoc F e N →ₐ[JetRingLoc F e 0] S)
    (hφ : ∀ M N (hMN : M ≤ N), (φ N).comp (jetTransitionLocBase F e hMN) = φ M) :
    IsUnit
      (arcRingColimitLift F (fun N => ((φ N).restrictScalars R).comp (jetLocMk F e N))
        (arcRingLoc_colimit_compat F e φ hφ) (arcMinor F e)) := by
  have hcomp := AlgHom.congr_fun
    (arcRingColimitLift_comp F (fun N => ((φ N).restrictScalars R).comp (jetLocMk F e N))
      (arcRingLoc_colimit_compat F e φ hφ) 0)
    (jetMinor F e 0)
  rw [AlgHom.comp_apply, AlgHom.comp_apply, AlgHom.coe_restrictScalars', jetToArc_jetMinor] at hcomp
  rw [hcomp]
  exact (IsLocalization.Away.algebraMap_isUnit (jetMinor F e 0)).map (φ 0)

/-- Colimit lift out of `ArcRingLoc F e` as a `JetRingLoc F e 0`-algebra homomorphism. -/
def arcRingLocColimitLift {m n d : ℕ} {S : Type*} [CommRing S] [Algebra R S]
    (F : Fin m → MvPolynomial (Fin n) R) (e : Fin m ⊕ Fin d ≃ Fin n)
    [Algebra (JetRingLoc F e 0) S] [IsScalarTower R (JetRingLoc F e 0) S]
    (φ : ∀ N : ℕ, JetRingLoc F e N →ₐ[JetRingLoc F e 0] S)
    (hφ : ∀ M N (hMN : M ≤ N), (φ N).comp (jetTransitionLocBase F e hMN) = φ M) :
    ArcRingLoc F e →ₐ[JetRingLoc F e 0] S :=
  let Φ₀ : ArcRing F →ₐ[R] S :=
    arcRingColimitLift F (fun N => ((φ N).restrictScalars R).comp (jetLocMk F e N))
      (arcRingLoc_colimit_compat F e φ hφ)
  let ΦR : ArcRingLoc F e →ₐ[R] S :=
    IsLocalization.Away.liftAlgHom (arcMinor F e) (f := Φ₀) (arcRingLoc_colimit_isUnit F e φ hφ)
  { toRingHom := ΦR.toRingHom
    commutes' := fun x => by
      have h0 : ΦR.comp (jetToArcLoc F e 0) = (φ 0).restrictScalars R := by
        apply jetRingLoc_algHom_ext
        intro j k
        have h1 : ΦR (arcLocMk F e (arcRingVar F j (k : ℕ))) = Φ₀ (arcRingVar F j (k : ℕ)) :=
          IsLocalization.Away.lift_eq (arcMinor F e) (arcRingLoc_colimit_isUnit F e φ hφ)
            (arcRingVar F j (k : ℕ))
        have h2 := AlgHom.congr_fun
          (arcRingColimitLift_comp F (fun N => ((φ N).restrictScalars R).comp (jetLocMk F e N))
            (arcRingLoc_colimit_compat F e φ hφ) 0)
          (jetRingVar F 0 j k)
        simp only [AlgHom.comp_apply, jetToArcLoc_var, arcLocVar]
        rw [h1]
        simpa [Φ₀, jetToArc_var, jetLocVar] using h2
      have hx := AlgHom.congr_fun h0 x
      change ΦR (jetToArcLoc F e 0 x) = algebraMap (JetRingLoc F e 0) S x
      rw [AlgHom.comp_apply] at hx
      rw [hx]
      exact (φ 0).commutes x }

theorem arcRingLocColimitLift_comp {m n d : ℕ} {S : Type*} [CommRing S] [Algebra R S]
    (F : Fin m → MvPolynomial (Fin n) R) (e : Fin m ⊕ Fin d ≃ Fin n)
    [Algebra (JetRingLoc F e 0) S] [IsScalarTower R (JetRingLoc F e 0) S]
    (φ : ∀ N : ℕ, JetRingLoc F e N →ₐ[JetRingLoc F e 0] S)
    (hφ : ∀ M N (hMN : M ≤ N), (φ N).comp (jetTransitionLocBase F e hMN) = φ M) (N : ℕ) :
    (arcRingLocColimitLift F e φ hφ).comp (jetToArcLocBase F e N) = φ N := by
  apply jetRingLoc_baseAlgHom_ext F e N
  intro j k
  simp only [AlgHom.comp_apply]
  change (arcRingLocColimitLift F e φ hφ) (jetToArcLoc F e N (jetLocVar F e N j k)) = _
  rw [jetToArcLoc_var, arcLocVar]
  have h1 : (arcRingLocColimitLift F e φ hφ) (arcLocMk F e (arcRingVar F j (k : ℕ))) =
      arcRingColimitLift F (fun M => ((φ M).restrictScalars R).comp (jetLocMk F e M))
        (arcRingLoc_colimit_compat F e φ hφ) (arcRingVar F j (k : ℕ)) :=
    IsLocalization.Away.lift_eq (arcMinor F e) (arcRingLoc_colimit_isUnit F e φ hφ)
      (arcRingVar F j (k : ℕ))
  rw [h1]
  have hcomp := AlgHom.congr_fun
    (arcRingColimitLift_comp F (fun M => ((φ M).restrictScalars R).comp (jetLocMk F e M))
      (arcRingLoc_colimit_compat F e φ hφ) N)
    (jetRingVar F N j k)
  simpa [jetToArc_var, jetLocVar] using hcomp

theorem arcRingLocColimitLift_unique {m n d : ℕ} {S : Type*} [CommRing S] [Algebra R S]
    (F : Fin m → MvPolynomial (Fin n) R) (e : Fin m ⊕ Fin d ≃ Fin n)
    [Algebra (JetRingLoc F e 0) S] [IsScalarTower R (JetRingLoc F e 0) S]
    {Φ₁ Φ₂ : ArcRingLoc F e →ₐ[JetRingLoc F e 0] S}
    (h : ∀ N : ℕ, Φ₁.comp (jetToArcLocBase F e N) = Φ₂.comp (jetToArcLocBase F e N)) :
    Φ₁ = Φ₂ := by
  have hR : Φ₁.restrictScalars R = Φ₂.restrictScalars R := by
    apply arcRingLoc_algHom_ext F e
    intro j k
    have hk := AlgHom.congr_fun (h k) (jetLocVar F e k j (Fin.last k))
    simpa [jetToArcLocBase, jetToArcLoc_var] using hk
  ext x
  exact AlgHom.congr_fun hR x

/-- Compatibility of the polynomial embeddings `JetRingLoc F e N → MvPolynomial (Fin d × ℕ) A₀`
with the smooth jet transitions `jetTransitionLocBase`. -/
theorem arcToPoly_compat {m n d : ℕ} (F : Fin m → MvPolynomial (Fin n) R)
    (e : Fin m ⊕ Fin d ≃ Fin n) (M N : ℕ) (hMN : M ≤ N) :
    ((MvPolynomial.rename (Prod.map (id : Fin d → Fin d) (Fin.val : Fin N → ℕ))).comp
        (jetRingLocEquivMvPolynomial F e N).toAlgHom).comp (jetTransitionLocBase F e hMN) =
      (MvPolynomial.rename (Prod.map (id : Fin d → Fin d) (Fin.val : Fin M → ℕ))).comp
        (jetRingLocEquivMvPolynomial F e M).toAlgHom := by
  apply AlgHom.ext
  intro x
  change MvPolynomial.rename (Prod.map id Fin.val)
      (jetRingLocEquivMvPolynomial F e N (jetTransitionLoc F e hMN x)) =
    MvPolynomial.rename (Prod.map id Fin.val) (jetRingLocEquivMvPolynomial F e M x)
  rw [jetRingLocEquivMvPolynomial_transition, MvPolynomial.rename_rename]
  rfl

/-- **Infinite-order smooth arc polynomial isomorphism (`arcRingEquivMvPolynomial`)**:
over the smooth Jacobian minor locus `JetRingLoc F e 0`, the localized infinite arc ring
`ArcRingLoc F e` is canonically `JetRingLoc F e 0`-algebra isomorphic to the polynomial ring
`MvPolynomial (Fin d × ℕ) (JetRingLoc F e 0)` in countably many free-jet variables. -/
def arcRingEquivMvPolynomial {m n d : ℕ} (F : Fin m → MvPolynomial (Fin n) R)
    (e : Fin m ⊕ Fin d ≃ Fin n) :
    ArcRingLoc F e ≃ₐ[JetRingLoc F e 0] MvPolynomial (Fin d × ℕ) (JetRingLoc F e 0) :=
  let toPoly : ArcRingLoc F e →ₐ[JetRingLoc F e 0] MvPolynomial (Fin d × ℕ) (JetRingLoc F e 0) :=
    arcRingLocColimitLift F e
      (fun N =>
        (MvPolynomial.rename (Prod.map (id : Fin d → Fin d) (Fin.val : Fin N → ℕ))).comp
          (jetRingLocEquivMvPolynomial F e N).toAlgHom)
      (arcToPoly_compat F e)
  let fromPoly : MvPolynomial (Fin d × ℕ) (JetRingLoc F e 0) →ₐ[JetRingLoc F e 0] ArcRingLoc F e :=
    MvPolynomial.aeval fun lk : Fin d × ℕ => arcLocVar F e (e (Sum.inr lk.1)) (lk.2 + 1)
  AlgEquiv.ofAlgHom toPoly fromPoly
    (by
      apply MvPolynomial.algHom_ext
      rintro ⟨l, k⟩
      simp only [AlgHom.comp_apply, AlgHom.id_apply, fromPoly, MvPolynomial.aeval_X]
      have hvar : arcLocVar F e (e (Sum.inr l)) (k + 1) =
          jetToArcLocBase F e (k + 1)
            (jetLocVar F e (k + 1) (e (Sum.inr l)) (Fin.last k).succ) := by
        change arcLocVar F e (e (Sum.inr l)) (k + 1) =
          jetToArcLoc F e (k + 1) (jetLocVar F e (k + 1) (e (Sum.inr l)) (Fin.last k).succ)
        rw [jetToArcLoc_var]
        rfl
      rw [hvar]
      have hcomp := AlgHom.congr_fun
        (arcRingLocColimitLift_comp F e
          (fun N =>
            (MvPolynomial.rename (Prod.map (id : Fin d → Fin d) (Fin.val : Fin N → ℕ))).comp
              (jetRingLocEquivMvPolynomial F e N).toAlgHom)
          (arcToPoly_compat F e) (k + 1))
        (jetLocVar F e (k + 1) (e (Sum.inr l)) (Fin.last k).succ)
      rw [AlgHom.comp_apply] at hcomp
      change toPoly (jetToArcLocBase F e (k + 1) _) = _
      rw [hcomp]
      change MvPolynomial.rename (Prod.map id Fin.val)
          (jetRingLocEquivMvPolynomial F e (k + 1)
            (jetLocVar F e (k + 1) (e (Sum.inr l)) (Fin.last k).succ)) = MvPolynomial.X (l, k)
      rw [jetRingLocEquivMvPolynomial_freeVar, MvPolynomial.rename_X]
      rfl)
    (by
      apply arcRingLocColimitLift_unique F e
      intro N
      rw [AlgHom.comp_assoc]
      have hcomp := arcRingLocColimitLift_comp F e
        (fun M =>
          (MvPolynomial.rename (Prod.map (id : Fin d → Fin d) (Fin.val : Fin M → ℕ))).comp
            (jetRingLocEquivMvPolynomial F e M).toAlgHom)
        (arcToPoly_compat F e) N
      change fromPoly.comp (toPoly.comp (jetToArcLocBase F e N)) =
        (AlgHom.id _ _).comp (jetToArcLocBase F e N)
      rw [hcomp, AlgHom.id_comp]
      apply AlgHom.ext
      intro x
      set p := jetRingLocEquivMvPolynomial F e N x
      have hx : x = (jetRingLocEquivMvPolynomial F e N).symm p := by
        simp [p]
      rw [hx]
      change fromPoly (MvPolynomial.rename (Prod.map id Fin.val)
          (jetRingLocEquivMvPolynomial F e N ((jetRingLocEquivMvPolynomial F e N).symm p))) =
        jetToArcLocBase F e N ((jetRingLocEquivMvPolynomial F e N).symm p)
      rw [AlgEquiv.apply_symm_apply]
      induction p using MvPolynomial.induction_on with
      | C c =>
        rw [MvPolynomial.rename_C]
        change fromPoly (algebraMap (JetRingLoc F e 0) _ c) =
          jetToArcLocBase F e N ((jetRingLocEquivMvPolynomial F e N).symm
            (algebraMap (JetRingLoc F e 0) _ c))
        rw [AlgHom.commutes, AlgEquiv.commutes, AlgHom.commutes]
      | add p q hp hq =>
        simp only [map_add, hp, hq]
      | mul_X p lk hp =>
        rw [map_mul, map_mul, map_mul, map_mul, hp]
        congr 1
        rw [MvPolynomial.rename_X, jetRingLocEquivMvPolynomial_symm_X]
        change fromPoly (MvPolynomial.X (lk.1, (lk.2 : ℕ))) =
          jetToArcLoc F e N (jetLocVar F e N (e (Sum.inr lk.1)) lk.2.succ)
        rw [jetToArcLoc_var]
        simp [fromPoly])

/-- Compatibility of `arcRingEquivMvPolynomial` with `jetToArcLoc F e N`. -/
theorem arcRingEquivMvPolynomial_jetToArcLoc {m n d : ℕ}
    (F : Fin m → MvPolynomial (Fin n) R) (e : Fin m ⊕ Fin d ≃ Fin n) (N : ℕ)
    (x : JetRingLoc F e N) :
    arcRingEquivMvPolynomial F e (jetToArcLoc F e N x) =
      MvPolynomial.rename (Prod.map (id : Fin d → Fin d) (Fin.val : Fin N → ℕ))
        (jetRingLocEquivMvPolynomial F e N x) := by
  have hcomp := AlgHom.congr_fun
    (arcRingLocColimitLift_comp F e
      (fun M =>
        (MvPolynomial.rename (Prod.map (id : Fin d → Fin d) (Fin.val : Fin M → ℕ))).comp
          (jetRingLocEquivMvPolynomial F e M).toAlgHom)
      (arcToPoly_compat F e) N) x
  exact hcomp

/-- `ℕ+`-indexed version of `arcRingEquivMvPolynomial` matching positive jet orders `k ∈ ℕ+`. -/
def arcRingEquivMvPolynomialPNat {m n d : ℕ} (F : Fin m → MvPolynomial (Fin n) R)
    (e : Fin m ⊕ Fin d ≃ Fin n) :
    ArcRingLoc F e ≃ₐ[JetRingLoc F e 0] MvPolynomial (Fin d × ℕ+) (JetRingLoc F e 0) :=
  (arcRingEquivMvPolynomial F e).trans <|
    MvPolynomial.renameEquiv (JetRingLoc F e 0)
      (Equiv.prodCongr (Equiv.refl (Fin d)) Equiv.pnatEquivNat.symm)

/-- Leading-minor specialization of `arcRingEquivMvPolynomial` for `m ≤ n` (`d = n - m`). -/
def arcRingLeadingEquivMvPolynomial {m n : ℕ} (F : Fin m → MvPolynomial (Fin n) R)
    (hmn : m ≤ n) :
    ArcRingLoc F (leadingSplit hmn) ≃ₐ[JetRingLoc F (leadingSplit hmn) 0]
      MvPolynomial (Fin (n - m) × ℕ) (JetRingLoc F (leadingSplit hmn) 0) :=
  arcRingEquivMvPolynomial F (leadingSplit hmn)

/-- **Injectivity of `jetToArcLoc F e N`**: every smooth jet ring embeds injectively into the
smooth infinite-order arc ring `ArcRingLoc F e`. -/
theorem jetToArcLoc_injective {m n d : ℕ} (F : Fin m → MvPolynomial (Fin n) R)
    (e : Fin m ⊕ Fin d ≃ Fin n) (N : ℕ) :
    Function.Injective (jetToArcLoc F e N) := by
  intro x y hxy
  have h1 := congrArg (arcRingEquivMvPolynomial F e) hxy
  rw [arcRingEquivMvPolynomial_jetToArcLoc, arcRingEquivMvPolynomial_jetToArcLoc] at h1
  have hinj : Function.Injective (Prod.map (id : Fin d → Fin d) (Fin.val : Fin N → ℕ)) :=
    Function.Injective.prodMap Function.injective_id Fin.val_injective
  exact (jetRingLocEquivMvPolynomial F e N).injective (MvPolynomial.rename_injective _ hinj h1)

/-- **Freeness of the smooth arc ring (`arcRingLoc_free`)**: `ArcRingLoc F e` is a free module
over `JetRingLoc F e 0`. -/
theorem arcRingLoc_free {m n d : ℕ} (F : Fin m → MvPolynomial (Fin n) R)
    (e : Fin m ⊕ Fin d ≃ Fin n) :
    Module.Free (JetRingLoc F e 0) (ArcRingLoc F e) :=
  Module.Free.of_equiv (arcRingEquivMvPolynomial F e).symm.toLinearEquiv

/-- **Flatness of the smooth arc ring (`arcRingLoc_flat`)**: `ArcRingLoc F e` is a flat module
over `JetRingLoc F e 0`. -/
theorem arcRingLoc_flat {m n d : ℕ} (F : Fin m → MvPolynomial (Fin n) R)
    (e : Fin m ⊕ Fin d ≃ Fin n) :
    Module.Flat (JetRingLoc F e 0) (ArcRingLoc F e) := by
  have := arcRingLoc_free F e
  exact Module.Flat.of_free

/-- **Paper X Lemma 10.1 — Domain transfer to the infinite arc ring**
(`isDomain_arcRing_of_isDomain`):
if the smooth locus base ring `JetRingLoc F e 0` is an integral domain, then the entire
infinite-order arc ring `ArcRingLoc F e` is an integral domain. -/
theorem isDomain_arcRing_of_isDomain {m n d : ℕ} (F : Fin m → MvPolynomial (Fin n) R)
    (e : Fin m ⊕ Fin d ≃ Fin n) [IsDomain (JetRingLoc F e 0)] :
    IsDomain (ArcRingLoc F e) :=
  (arcRingEquivMvPolynomial F e).toRingEquiv.isDomain_iff.2 inferInstance

/-- If the base coordinate ring `JetRing F 0` is an integral domain and the Jacobian minor
`jetMinor₀ F e` is nonzero, then the smooth infinite-order arc ring `ArcRingLoc F e` is an
integral domain. -/
theorem isDomain_arcRing_of_base_isDomain {m n d : ℕ} (F : Fin m → MvPolynomial (Fin n) R)
    (e : Fin m ⊕ Fin d ≃ Fin n) [IsDomain (JetRing F 0)] (hΔ : jetMinor₀ F e ≠ 0) :
    IsDomain (ArcRingLoc F e) := by
  have hΔ' : jetMinor F e 0 ≠ 0 := by
    simpa [jetMinor, jetTransition_refl] using hΔ
  have : IsDomain (JetRingLoc F e 0) :=
    IsLocalization.Away.isDomain (S := JetRingLoc F e 0) hΔ'
  exact isDomain_arcRing_of_isDomain F e

/-- **Reducedness transfer to the infinite arc ring (`isReduced_arcRing_of_isReduced`)**:
if `JetRingLoc F e 0` is reduced, then `ArcRingLoc F e` is reduced. -/
theorem isReduced_arcRing_of_isReduced {m n d : ℕ} (F : Fin m → MvPolynomial (Fin n) R)
    (e : Fin m ⊕ Fin d ≃ Fin n) [IsReduced (JetRingLoc F e 0)] :
    IsReduced (ArcRingLoc F e) := by
  rw [isReduced_iff]
  intro x ⟨k, hk⟩
  have hmap : ((arcRingEquivMvPolynomial F e) x) ^ k = 0 := by
    rw [← map_pow, hk, map_zero]
  have hzero : (arcRingEquivMvPolynomial F e) x = 0 :=
    (isReduced_iff _).1 inferInstance _ ⟨k, hmap⟩
  exact (arcRingEquivMvPolynomial F e).injective (by rwa [map_zero])

/-- **Hensel–Arc Ring Bijection (`arcRingLocHomEquivFreeSeries`)**:
for any `JetRingLoc F e 0`-algebra `S`, `JetRingLoc F e 0`-algebra homomorphisms
`ArcRingLoc F e →ₐ[JetRingLoc F e 0] S` correspond bijectively to arbitrary higher-order
free-coordinate Taylor coefficients `Fin d × ℕ → S`. -/
def arcRingLocHomEquivFreeSeries {m n d : ℕ} {S : Type*} [CommRing S]
    (F : Fin m → MvPolynomial (Fin n) R) (e : Fin m ⊕ Fin d ≃ Fin n)
    [Algebra (JetRingLoc F e 0) S] :
    (ArcRingLoc F e →ₐ[JetRingLoc F e 0] S) ≃ (Fin d × ℕ → S) where
  toFun φ lk := φ (arcLocVar F e (e (Sum.inr lk.1)) (lk.2 + 1))
  invFun c := (MvPolynomial.aeval c).comp (arcRingEquivMvPolynomial F e).toAlgHom
  left_inv φ := by
    apply AlgHom.ext
    intro x
    set p := arcRingEquivMvPolynomial F e x
    have hx : x = (arcRingEquivMvPolynomial F e).symm p := by simp [p]
    rw [hx]
    change MvPolynomial.aeval (fun lk => φ (arcLocVar F e (e (Sum.inr lk.1)) (lk.2 + 1)))
        (arcRingEquivMvPolynomial F e ((arcRingEquivMvPolynomial F e).symm p)) =
      φ ((arcRingEquivMvPolynomial F e).symm p)
    rw [AlgEquiv.apply_symm_apply]
    induction p using MvPolynomial.induction_on with
    | C a =>
      simp only [MvPolynomial.aeval_C]
      change algebraMap (JetRingLoc F e 0) S a =
        φ ((arcRingEquivMvPolynomial F e).symm (algebraMap (JetRingLoc F e 0) _ a))
      rw [AlgEquiv.commutes, AlgHom.commutes]
    | add p q hp hq =>
      simp only [map_add, hp, hq]
    | mul_X p lk hp =>
      rw [map_mul, map_mul, map_mul, hp]
      congr 1
      rw [MvPolynomial.aeval_X]
      congr 1
      symm
      rw [AlgEquiv.symm_apply_eq]
      have hvar : arcLocVar F e (e (Sum.inr lk.1)) (lk.2 + 1) =
          jetToArcLoc F e (lk.2 + 1)
            (jetLocVar F e (lk.2 + 1) (e (Sum.inr lk.1)) (Fin.last lk.2).succ) := by
        rw [jetToArcLoc_var]
        rfl
      rw [hvar, arcRingEquivMvPolynomial_jetToArcLoc,
        jetRingLocEquivMvPolynomial_freeVar, MvPolynomial.rename_X]
      rfl
  right_inv c := by
    ext ⟨l, k⟩
    change MvPolynomial.aeval c
      (arcRingEquivMvPolynomial F e (arcLocVar F e (e (Sum.inr l)) (k + 1))) = c (l, k)
    have hvar : arcLocVar F e (e (Sum.inr l)) (k + 1) =
        jetToArcLoc F e (k + 1)
          (jetLocVar F e (k + 1) (e (Sum.inr l)) (Fin.last k).succ) := by
      rw [jetToArcLoc_var]
      rfl
    rw [hvar, arcRingEquivMvPolynomial_jetToArcLoc,
      jetRingLocEquivMvPolynomial_freeVar, MvPolynomial.rename_X, MvPolynomial.aeval_X]
    rfl

end ArcRings

end ExoticS4.SmoothJetBundleHensel
