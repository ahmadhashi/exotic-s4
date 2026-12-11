/-
Presentations of SL₂(ℤ) and PSL₂(ℤ) ≃ ℤ/2 * ℤ/3, the integer-cone Ping-Pong lemma,
universal properties, abelianizations ℤ/12 and ℤ/6, and the Artin 3-strand braid group B₃.
-/
module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Abelianization.Defs
public import Mathlib.GroupTheory.Coprod.Basic
public import Mathlib.GroupTheory.PresentedGroup
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.GroupTheory.Subgroup.Center
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Presentations of `SL₂(ℤ)`, `PSL₂(ℤ) ≃ ℤ/2 ∗ ℤ/3`, Abelianizations, and `B₃ → SL₂(ℤ)`

This file formalizes the classical algebraic and geometric presentations of the modular group
`SL₂(ℤ)` and `PSL₂(ℤ) = SL₂(ℤ) / {±I}`, together with their abelianizations and the exact
epimorphism from the 3-strand Artin braid group `B₃`, supporting Paper X §§2.2, 8.6, 11.5.

## Main declarations

### 1. Generators, relations, center, and Euclidean generation
* `SL2Z`: alias for `Matrix.SpecialLinearGroup (Fin 2) ℤ`.
* `S`, `T`, `U`, `W`, `A`, `B`: standard generators (`S = [[0, -1], [1, 0]]`,
  `T = A = [[1, 1], [0, 1]]`, `U = S * T`, `W = T * S = [[1, -1], [1, 0]]`,
  `B = [[1, 0], [-1, 1]]`) with exact relations `S ^ 2 = -1`, `S ^ 4 = 1`, `U ^ 3 = -1`,
  `W ^ 3 = -1`, `S ^ 2 = U ^ 3`, `A * B * A = B * A * B = S⁻¹`.
* `mem_center_SL2Z_iff`, `center_SL2Z_eq_zpowers`, `center_SL2Z_eq_pmOne`:
  `Subgroup.center SL2Z = {1, -1} = Subgroup.zpowers (-1)`.
* `SL2Z_generated_by_S_T`, `SL2Z_generated_by_S_U`, `SL2Z_generated_by_S_W`,
  `SL2Z_generated_by_A_B`: Euclidean descent generation of `SL₂(ℤ)`.

### 2. Integer-cone Ping-Pong lemma and `PSL₂(ℤ) ≃* (ℤ/2) ∗ (ℤ/3)`
* `PSL2Z`: quotient `SL2Z ⧸ Subgroup.center SL2Z`.
* `AltLetter`, `IsAlt`, `evalSL2Z`: alternating words in `S` and `{W, W²}`.
* `pingPong_nonempty_word_ne_pmOne`: every nonempty alternating word maps an integer vector
  between the positive cone `{(p, q) | p * q > 0}` and negative cone `{(p, q) | p * q < 0}`,
  so it cannot equal `±1`.
* `psl2ZEquivFreeProduct`:
  `PSL2Z ≃* Monoid.Coprod (Multiplicative (ZMod 2)) (Multiplicative (ZMod 3))`.

### 3. Universal property of `SL₂(ℤ)`
* `sl2ZLiftSW`, `sl2ZLift`, `sl2ZLiftOfBraid`: universal property of `SL₂(ℤ)` as
  `⟨S, W | S² = W³, S⁴ = 1⟩ ≅ ⟨S, U | S² = U³, S⁴ = 1⟩ ≅ ⟨A, B | ABA = BAB, (ABA)⁴ = 1⟩`.

### 4. Abelianizations
* `abelianizationSL2ZEquiv`: `Group.Abelianization SL2Z ≃* Multiplicative (ZMod 12)`
  (sending `[T] ↦ 1`, `[A] ↦ 1`, `[B] ↦ 1`, `[S] ↦ 9 = -3`, `[U] = [W] ↦ 10 = -2`, `[-1] ↦ 6`).
* `abelianizationPSL2ZEquiv`: `Group.Abelianization PSL2Z ≃* Multiplicative (ZMod 6)`
  (sending `[proj T] ↦ 1`, `[proj S] ↦ 3`, `[proj W] ↦ 4 = -2`).

### 5. Artin 3-strand braid group `B₃`
* `ArtinB3`: `PresentedGroup` on two generators `σ₁, σ₂` with single relation `σ₁ σ₂ σ₁ = σ₂ σ₁ σ₂`.
* `garsideDelta`, `garsideDelta_sq_eq_cube`, `garsideDelta_sq_mem_center`: the Garside half-twist
  `Δ = σ₁ σ₂ σ₁` satisfies `Δ² = (σ₁ σ₂)³ ∈ Z(B₃)`.
* `artinB3ToSL2Z`, `artinB3ToSL2Z_surjective_ker`: the epimorphism `B₃ → SL₂(ℤ)` sending
  `σ₁ ↦ A`, `σ₂ ↦ B` is surjective with exact kernel `Subgroup.zpowers (Δ ^ 4)`.
* `artinB3QuotEquivSL2Z`: `ArtinB3 ⧸ Subgroup.zpowers (Δ ^ 4) ≃* SL2Z`.
* `artinB3QuotCenterEquivPSL2Z`: `ArtinB3 ⧸ Subgroup.zpowers (Δ ^ 2) ≃* PSL2Z`.
-/

@[expose] public noncomputable section

namespace ExoticS4.ModularGroupPresentation

open Matrix Matrix.SpecialLinearGroup Monoid

open scoped MatrixGroups

/-! ### Helper for cyclic homomorphisms `Multiplicative (ZMod n) →* G` -/

/-- Given `x : G` with `x ^ n = 1` (`n ≠ 0`), the canonical homomorphism
`Multiplicative (ZMod n) →* G` sending `Multiplicative.ofAdd (k : ZMod n)` to `x ^ k`. -/
def zmodHom {G : Type*} [Group G] {n : ℕ} [NeZero n] (x : G) (hx : x ^ n = 1) :
    Multiplicative (ZMod n) →* G where
  toFun a := x ^ (ZMod.val (Multiplicative.toAdd a))
  map_one' := by simp
  map_mul' a b := by
    have hval : ZMod.val (Multiplicative.toAdd (a * b)) =
        (ZMod.val (Multiplicative.toAdd a) + ZMod.val (Multiplicative.toAdd b)) % n := by
      simp [ZMod.val_add]
    rw [hval, ← pow_add]
    set k := ZMod.val (Multiplicative.toAdd a) + ZMod.val (Multiplicative.toAdd b)
    have hk := Nat.div_add_mod k n
    conv_rhs => rw [← hk, pow_add, pow_mul, hx, one_pow, one_mul]

lemma zmodHom_ofAdd_natCast {G : Type*} [Group G] {n : ℕ} [NeZero n] (x : G) (hx : x ^ n = 1)
    (k : ℕ) : zmodHom x hx (Multiplicative.ofAdd (k : ZMod n)) = x ^ k := by
  change x ^ (ZMod.val (k : ZMod n)) = x ^ k
  rw [ZMod.val_natCast]
  have hk := Nat.div_add_mod k n
  conv_rhs => rw [← hk, pow_add, pow_mul, hx, one_pow, one_mul]

@[simp]
lemma zmodHom_ofAdd_one {G : Type*} [Group G] {n : ℕ} [NeZero n] (x : G) (hx : x ^ n = 1) :
    zmodHom x hx (Multiplicative.ofAdd (1 : ZMod n)) = x := by
  simpa using zmodHom_ofAdd_natCast x hx 1

lemma zmodHom_ext {G : Type*} [Group G] {n : ℕ} [NeZero n]
    {f g : Multiplicative (ZMod n) →* G}
    (h : f (Multiplicative.ofAdd (1 : ZMod n)) = g (Multiplicative.ofAdd (1 : ZMod n))) :
    f = g := by
  refine MonoidHom.ext fun a => ?_
  have ha : a = Multiplicative.ofAdd (1 : ZMod n) ^ ZMod.val (Multiplicative.toAdd a) := by
    change a = Multiplicative.ofAdd (ZMod.val (Multiplicative.toAdd a) • (1 : ZMod n))
    simp
  rw [ha, map_pow, map_pow, h]

/-! ### 1. Generators, relations, center, and Euclidean generation of `SL₂(ℤ)` -/

/-- The modular group `SL₂(ℤ)`. -/
abbrev SL2Z : Type := Matrix.SpecialLinearGroup (Fin 2) ℤ

/-- Standard order-4 generator `S = [[0, -1], [1, 0]] ∈ SL₂(ℤ)`. -/
def S : SL2Z := ModularGroup.S

/-- Standard parabolic shear generator `T = [[1, 1], [0, 1]] ∈ SL₂(ℤ)`. -/
def T : SL2Z := ModularGroup.T

/-- Standard order-6 generator `U = S * T = [[0, -1], [1, 1]] ∈ SL₂(ℤ)`. -/
def U : SL2Z := S * T

/-- Conjugate order-6 generator `W = T * S = [[1, -1], [1, 0]] ∈ SL₂(ℤ)` used for Ping-Pong. -/
def W : SL2Z := T * S

/-- First braid generator `A = T = [[1, 1], [0, 1]] ∈ SL₂(ℤ)`. -/
def A : SL2Z := T

/-- Second braid generator `B = [[1, 0], [-1, 1]] ∈ SL₂(ℤ)`. -/
def B : SL2Z := ⟨!![1, 0; -1, 1], by simp [det_fin_two_of]⟩

@[simp] lemma coe_S : (S : Matrix (Fin 2) (Fin 2) ℤ) = !![0, -1; 1, 0] := rfl
@[simp] lemma coe_T : (T : Matrix (Fin 2) (Fin 2) ℤ) = !![1, 1; 0, 1] := rfl
@[simp] lemma coe_A : (A : Matrix (Fin 2) (Fin 2) ℤ) = !![1, 1; 0, 1] := rfl
@[simp] lemma coe_B : (B : Matrix (Fin 2) (Fin 2) ℤ) = !![1, 0; -1, 1] := rfl

lemma coe_U : (U : Matrix (Fin 2) (Fin 2) ℤ) = !![0, -1; 1, 1] := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

lemma coe_W : (W : Matrix (Fin 2) (Fin 2) ℤ) = !![1, -1; 1, 0] := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

lemma coe_W_sq : ((W ^ 2 : SL2Z) : Matrix (Fin 2) (Fin 2) ℤ) = !![0, -1; 1, -1] := by
  rw [sq]
  ext i j; fin_cases i <;> fin_cases j <;> rfl

lemma one_ne_neg_one_SL2Z : (1 : SL2Z) ≠ -1 := by
  intro h
  have h00 := congr_arg (fun g : SL2Z => (g : Matrix (Fin 2) (Fin 2) ℤ) 0 0) h
  norm_num at h00

lemma neg_one_sq_SL2Z : (-1 : SL2Z) ^ 2 = 1 := by
  rw [sq]; simp

lemma S_sq : S ^ 2 = -1 := by
  rw [sq]
  ext i j; fin_cases i <;> fin_cases j <;> rfl

lemma S_pow_four : S ^ 4 = 1 := by
  have h : S ^ 4 = (S ^ 2) ^ 2 := by rw [← pow_mul]
  rw [h, S_sq, neg_one_sq_SL2Z]

lemma S_inv_eq_neg_S : S⁻¹ = -S := by
  apply inv_eq_of_mul_eq_one_right
  ext i j; fin_cases i <;> fin_cases j <;> rfl

lemma U_cube : U ^ 3 = -1 := by
  rw [pow_succ, sq]
  ext i j; fin_cases i <;> fin_cases j <;> rfl

lemma U_pow_six : U ^ 6 = 1 := by
  have h : U ^ 6 = (U ^ 3) ^ 2 := by rw [← pow_mul]
  rw [h, U_cube, neg_one_sq_SL2Z]

lemma S_sq_eq_U_cube : S ^ 2 = U ^ 3 := by
  rw [S_sq, U_cube]

lemma W_cube : W ^ 3 = -1 := by
  rw [pow_succ, sq]
  ext i j; fin_cases i <;> fin_cases j <;> rfl

lemma W_pow_six : W ^ 6 = 1 := by
  have h : W ^ 6 = (W ^ 3) ^ 2 := by rw [← pow_mul]
  rw [h, W_cube, neg_one_sq_SL2Z]

lemma S_sq_eq_W_cube : S ^ 2 = W ^ 3 := by
  rw [S_sq, W_cube]

lemma T_eq_S_inv_mul_U : T = S⁻¹ * U := by
  simp [U]

lemma T_eq_W_mul_S_inv : T = W * S⁻¹ := by
  simp [W]

lemma U_eq_S_mul_W_mul_S_inv : U = S * W * S⁻¹ := by
  simp [U, W, mul_assoc]

lemma A_eq_W_mul_S_inv : A = W * S⁻¹ := by
  simp [A, W]

lemma B_eq_S_inv_mul_W : B = S⁻¹ * W := by
  apply eq_inv_mul_of_mul_eq
  ext i j; fin_cases i <;> fin_cases j <;> rfl

lemma A_mul_B_eq_W_inv : A * B = W⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  ext i j; fin_cases i <;> fin_cases j <;> rfl

lemma braid_rel_SL2Z : A * B * A = B * A * B := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

lemma A_mul_B_mul_A_eq_S_inv : A * B * A = S⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  ext i j; fin_cases i <;> fin_cases j <;> rfl

lemma A_mul_B_mul_A_sq : (A * B * A) ^ 2 = -1 := by
  rw [A_mul_B_mul_A_eq_S_inv, inv_pow, S_sq, inv_neg, inv_one]

lemma A_mul_B_mul_A_pow_four : (A * B * A) ^ 4 = 1 := by
  have h : (A * B * A) ^ 4 = ((A * B * A) ^ 2) ^ 2 := by rw [← pow_mul]
  rw [h, A_mul_B_mul_A_sq, neg_one_sq_SL2Z]

lemma neg_one_mem_center_SL2Z : (-1 : SL2Z) ∈ Subgroup.center SL2Z := by
  rw [Subgroup.mem_center_iff]
  intro g
  simp

/-- An element of `SL₂(ℤ)` is central if and only if it is `1` or `-1`. -/
theorem mem_center_SL2Z_iff (g : SL2Z) : g ∈ Subgroup.center SL2Z ↔ g = 1 ∨ g = -1 := by
  constructor
  · intro hg
    rw [Subgroup.mem_center_iff] at hg
    have hT := hg T
    have hS := hg S
    have hT00 := congr_arg (fun m : SL2Z => (m : Matrix (Fin 2) (Fin 2) ℤ) 0 0) hT
    have hT01 := congr_arg (fun m : SL2Z => (m : Matrix (Fin 2) (Fin 2) ℤ) 0 1) hT
    have hS00 := congr_arg (fun m : SL2Z => (m : Matrix (Fin 2) (Fin 2) ℤ) 0 0) hS
    simp only [coe_mul, coe_T, coe_S, Matrix.mul_apply, Fin.sum_univ_two, of_apply,
      cons_val', cons_val_zero, cons_val_one] at hT00 hT01 hS00
    have hc : (g : Matrix (Fin 2) (Fin 2) ℤ) 1 0 = 0 := by linarith
    have had : (g : Matrix (Fin 2) (Fin 2) ℤ) 0 0 = (g : Matrix (Fin 2) (Fin 2) ℤ) 1 1 := by
      linarith
    have hb : (g : Matrix (Fin 2) (Fin 2) ℤ) 0 1 = 0 := by linarith
    have hdet : (g : Matrix (Fin 2) (Fin 2) ℤ).det = 1 := g.prop
    rw [Matrix.det_fin_two, hc, had] at hdet
    have ha_sq : ((g : Matrix (Fin 2) (Fin 2) ℤ) 1 1) ^ 2 = 1 := by nlinarith
    rcases sq_eq_one_iff.mp ha_sq with h1 | hm1
    · left
      ext i j
      fin_cases i <;> fin_cases j <;> simp [h1, had, hb, hc]
    · right
      ext i j
      fin_cases i <;> fin_cases j <;> simp [hm1, had, hb, hc]
  · rintro (rfl | rfl)
    · exact Subgroup.one_mem _
    · exact neg_one_mem_center_SL2Z

/-- The center of `SL₂(ℤ)` is the cyclic subgroup of order 2 generated by `-1`. -/
theorem center_SL2Z_eq_zpowers : Subgroup.center SL2Z = Subgroup.zpowers (-1 : SL2Z) := by
  ext g
  rw [mem_center_SL2Z_iff]
  constructor
  · rintro (rfl | rfl)
    · exact Subgroup.one_mem _
    · exact Subgroup.mem_zpowers (-1)
  · rintro ⟨k, rfl⟩
    dsimp only
    rcases Int.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · left
      have h2 : m + m = 2 * m := by ring
      rw [h2, zpow_mul, zpow_two, neg_mul_neg, one_mul, one_zpow]
    · right
      rw [zpow_add, zpow_mul, zpow_two, neg_mul_neg, one_mul, one_zpow, zpow_one, one_mul]

/-- The underlying set of `Subgroup.center SL2Z` is `{1, -1}`. -/
theorem center_SL2Z_eq_pmOne : (Subgroup.center SL2Z : Set SL2Z) = {1, -1} := by
  ext g
  simp [mem_center_SL2Z_iff]

lemma coe_T_zpow (n : ℤ) : ((T ^ n : SL2Z) : Matrix (Fin 2) (Fin 2) ℤ) = !![1, n; 0, 1] :=
  ModularGroup.coe_T_zpow n

/-- Euclidean descent: `SL₂(ℤ)` is generated by `S` and `T`. -/
theorem SL2Z_generated_by_S_T : Subgroup.closure ({S, T} : Set SL2Z) = ⊤ := by
  set H := Subgroup.closure ({S, T} : Set SL2Z)
  have hS : S ∈ H := Subgroup.subset_closure (by simp)
  have hT : T ∈ H := Subgroup.subset_closure (by simp)
  rw [eq_top_iff]
  intro g _
  suffices ∀ n : ℕ, ∀ m : SL2Z, ((m : Matrix (Fin 2) (Fin 2) ℤ) 1 0).natAbs = n → m ∈ H from
    this _ g rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro m hm
    by_cases hc : (m : Matrix (Fin 2) (Fin 2) ℤ) 1 0 = 0
    · have hdet : (m : Matrix (Fin 2) (Fin 2) ℤ).det = 1 := m.prop
      rw [Matrix.det_fin_two, hc] at hdet
      have hprod : (m : Matrix (Fin 2) (Fin 2) ℤ) 0 0 * (m : Matrix (Fin 2) (Fin 2) ℤ) 1 1 = 1 :=
        by linarith
      rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hprod with ⟨ha, hd⟩ | ⟨ha, hd⟩
      · have hm_eq : m = T ^ ((m : Matrix (Fin 2) (Fin 2) ℤ) 0 1) := by
          ext i j
          rw [coe_T_zpow]
          fin_cases i <;> fin_cases j <;> simp [ha, hc, hd]
        rw [hm_eq]
        exact Subgroup.zpow_mem H hT _
      · have hm_eq : m = S ^ 2 * T ^ (-((m : Matrix (Fin 2) (Fin 2) ℤ) 0 1)) := by
          rw [S_sq]
          ext i j
          simp only [coe_mul, coe_neg, coe_one, coe_T_zpow, Matrix.neg_mul, Matrix.one_mul,
            Matrix.neg_apply]
          fin_cases i <;> fin_cases j <;> simp [ha, hc, hd]
        rw [hm_eq]
        exact Subgroup.mul_mem H (Subgroup.pow_mem H hS 2) (Subgroup.zpow_mem H hT _)
    · set a := (m : Matrix (Fin 2) (Fin 2) ℤ) 0 0
      set c := (m : Matrix (Fin 2) (Fin 2) ℤ) 1 0
      set q : ℤ := a / c
      set m' : SL2Z := S * (T ^ (-q) * m)
      have hm'10 : (m' : Matrix (Fin 2) (Fin 2) ℤ) 1 0 = a % c := by
        simp only [m', coe_mul, coe_S, coe_T_zpow, Matrix.mul_apply, Fin.sum_univ_two, of_apply,
          cons_val', cons_val_zero, cons_val_one, zero_mul, one_mul, zero_add, neg_mul, a, c, q]
        have hdiv := Int.ediv_mul_add_emod a c
        linarith
      have hlt : ((m' : Matrix (Fin 2) (Fin 2) ℤ) 1 0).natAbs < n := by
        rw [← hm, hm'10]
        have h0 : 0 ≤ a % c := Int.emod_nonneg a hc
        have hlt_abs : a % c < (c.natAbs : ℤ) := Int.emod_lt a hc
        omega
      have hm'_mem : m' ∈ H := ih _ hlt m' rfl
      have hm_eq : m = T ^ q * (S⁻¹ * m') := by
        simp [m']
      rw [hm_eq]
      exact Subgroup.mul_mem H (Subgroup.zpow_mem H hT q)
        (Subgroup.mul_mem H (Subgroup.inv_mem H hS) hm'_mem)

/-- `SL₂(ℤ)` is generated by `S` and `U = S * T`. -/
theorem SL2Z_generated_by_S_U : Subgroup.closure ({S, U} : Set SL2Z) = ⊤ := by
  rw [eq_top_iff, ← SL2Z_generated_by_S_T, Subgroup.closure_le]
  intro x hx
  rcases hx with rfl | rfl
  · exact Subgroup.subset_closure (by simp)
  · rw [T_eq_S_inv_mul_U]
    exact Subgroup.mul_mem _ (Subgroup.inv_mem _ (Subgroup.subset_closure (by simp)))
      (Subgroup.subset_closure (by simp))

/-- `SL₂(ℤ)` is generated by `S` and `W = T * S`. -/
theorem SL2Z_generated_by_S_W : Subgroup.closure ({S, W} : Set SL2Z) = ⊤ := by
  rw [eq_top_iff, ← SL2Z_generated_by_S_T, Subgroup.closure_le]
  intro x hx
  rcases hx with rfl | rfl
  · exact Subgroup.subset_closure (by simp)
  · rw [T_eq_W_mul_S_inv]
    exact Subgroup.mul_mem _ (Subgroup.subset_closure (by simp))
      (Subgroup.inv_mem _ (Subgroup.subset_closure (by simp)))

/-- `SL₂(ℤ)` is generated by the braid generators `A` and `B`. -/
theorem SL2Z_generated_by_A_B : Subgroup.closure ({A, B} : Set SL2Z) = ⊤ := by
  rw [eq_top_iff, ← SL2Z_generated_by_S_T, Subgroup.closure_le]
  intro x hx
  rcases hx with rfl | rfl
  · have hS : S = (A * B * A)⁻¹ := by rw [A_mul_B_mul_A_eq_S_inv, inv_inv]
    rw [hS]
    exact Subgroup.inv_mem _ (Subgroup.mul_mem _
      (Subgroup.mul_mem _ (Subgroup.subset_closure (by simp))
        (Subgroup.subset_closure (by simp)))
      (Subgroup.subset_closure (by simp)))
  · exact Subgroup.subset_closure (by simp [A])

/-! ### 2. Integer-cone Ping-Pong lemma and `PSL₂(ℤ) ≃* (ℤ/2) ∗ (ℤ/3)` -/

/-- The projective modular group `PSL₂(ℤ) = SL₂(ℤ) / Z(SL₂(ℤ))`. -/
abbrev PSL2Z : Type := SL2Z ⧸ Subgroup.center SL2Z

/-- Canonical projection `SL₂(ℤ) →* PSL₂(ℤ)`. -/
def proj : SL2Z →* PSL2Z := QuotientGroup.mk' (Subgroup.center SL2Z)

lemma proj_surjective : Function.Surjective proj :=
  QuotientGroup.mk'_surjective _

lemma ker_proj : proj.ker = Subgroup.center SL2Z :=
  QuotientGroup.ker_mk' _

lemma proj_eq_one_iff (g : SL2Z) : proj g = 1 ↔ g = 1 ∨ g = -1 := by
  rw [← MonoidHom.mem_ker, ker_proj, mem_center_SL2Z_iff]

lemma proj_neg_one : proj (-1) = 1 :=
  (proj_eq_one_iff (-1)).mpr (Or.inr rfl)

/-- Image of `S` in `PSL₂(ℤ)`. -/
def sBar : PSL2Z := proj S

/-- Image of `W = T * S` in `PSL₂(ℤ)`. -/
def wBar : PSL2Z := proj W

lemma sBar_sq : sBar ^ 2 = 1 := by
  rw [sBar, ← map_pow, S_sq, proj_neg_one]

lemma wBar_cube : wBar ^ 3 = 1 := by
  rw [wBar, ← map_pow, W_cube, proj_neg_one]

/-- Cyclic group of order 2, written multiplicatively. -/
abbrev C2 : Type := Multiplicative (ZMod 2)

/-- Cyclic group of order 3, written multiplicatively. -/
abbrev C3 : Type := Multiplicative (ZMod 3)

/-- Generator of `C2`. -/
def genC2 : C2 := Multiplicative.ofAdd (1 : ZMod 2)

/-- Generator of `C3`. -/
def genC3 : C3 := Multiplicative.ofAdd (1 : ZMod 3)

lemma genC2_sq : genC2 ^ 2 = 1 := by decide
lemma genC3_cube : genC3 ^ 3 = 1 := by decide

/-- Canonical homomorphism `(ℤ/2) ∗ (ℤ/3) →* PSL₂(ℤ)` sending `genC2 ↦ sBar` and `genC3 ↦ wBar`. -/
def freeProdToPSL2Z : Monoid.Coprod C2 C3 →* PSL2Z :=
  Monoid.Coprod.lift (zmodHom sBar sBar_sq) (zmodHom wBar wBar_cube)

@[simp]
lemma freeProdToPSL2Z_inl_gen : freeProdToPSL2Z (Monoid.Coprod.inl genC2) = sBar := by
  simp [freeProdToPSL2Z, genC2]

@[simp]
lemma freeProdToPSL2Z_inr_gen : freeProdToPSL2Z (Monoid.Coprod.inr genC3) = wBar := by
  simp [freeProdToPSL2Z, genC3]

lemma freeProdToPSL2Z_surjective : Function.Surjective freeProdToPSL2Z := by
  rw [← MonoidHom.range_eq_top, eq_top_iff]
  intro y _
  rcases proj_surjective y with ⟨g, rfl⟩
  have hg : g ∈ Subgroup.closure ({S, W} : Set SL2Z) := by
    rw [SL2Z_generated_by_S_W]; trivial
  have hle : Subgroup.closure ({S, W} : Set SL2Z) ≤ freeProdToPSL2Z.range.comap proj := by
    rw [Subgroup.closure_le]
    intro x hx
    rcases hx with rfl | rfl
    · exact ⟨Monoid.Coprod.inl genC2, freeProdToPSL2Z_inl_gen⟩
    · exact ⟨Monoid.Coprod.inr genC3, freeProdToPSL2Z_inr_gen⟩
  exact hle hg

/-! #### Alternating words in `C2 ∗ C3` and integer-cone Ping-Pong in `SL₂(ℤ)` -/

/-- Letters of reduced alternating words in `C2 ∗ C3`:
- `s` represents the unique nontrivial element of `C2` (`S`);
- `w1` represents `genC3` (`W`);
- `w2` represents `genC3 ^ 2` (`W²`). -/
inductive AltLetter : Type
  | s
  | w1
  | w2
  deriving DecidableEq

/-- True when two consecutive letters belong to different free factors (`C2` vs `C3`). -/
def AltLetter.diffFactor : AltLetter → AltLetter → Prop
  | .s, .w1 => True
  | .s, .w2 => True
  | .w1, .s => True
  | .w2, .s => True
  | _, _ => False

/-- Predicate that a word of `AltLetter`s alternates between the `C2` and `C3` factors. -/
def IsAlt : List AltLetter → Prop
  | [] => True
  | [_] => True
  | a :: b :: t => a.diffFactor b ∧ IsAlt (b :: t)

/-- Evaluation of a single letter in `C2 ∗ C3`. -/
def AltLetter.toCoprod : AltLetter → Monoid.Coprod C2 C3
  | .s => Monoid.Coprod.inl genC2
  | .w1 => Monoid.Coprod.inr genC3
  | .w2 => Monoid.Coprod.inr (genC3 ^ 2)

/-- Evaluation of a single letter in `SL₂(ℤ)`. -/
def AltLetter.toSL2Z : AltLetter → SL2Z
  | .s => S
  | .w1 => W
  | .w2 => W ^ 2

/-- Evaluation of a word of `AltLetter`s in `C2 ∗ C3`. -/
def evalCoprod : List AltLetter → Monoid.Coprod C2 C3
  | [] => 1
  | a :: t => a.toCoprod * evalCoprod t

/-- Evaluation of a word of `AltLetter`s in `SL₂(ℤ)`. -/
def evalSL2Z : List AltLetter → SL2Z
  | [] => 1
  | a :: t => a.toSL2Z * evalSL2Z t

lemma evalSL2Z_append (l₁ l₂ : List AltLetter) :
    evalSL2Z (l₁ ++ l₂) = evalSL2Z l₁ * evalSL2Z l₂ := by
  induction l₁ with
  | nil => simp [evalSL2Z]
  | cons a t ih => simp [evalSL2Z, ih, mul_assoc]

lemma freeProdToPSL2Z_evalCoprod (l : List AltLetter) :
    freeProdToPSL2Z (evalCoprod l) = proj (evalSL2Z l) := by
  induction l with
  | nil => simp [evalCoprod, evalSL2Z]
  | cons a t ih =>
    cases a <;> simp [evalCoprod, evalSL2Z, AltLetter.toCoprod, AltLetter.toSL2Z, ih, sBar, wBar]

lemma exists_alt_word (x : Monoid.Coprod C2 C3) :
    ∃ l : List AltLetter, IsAlt l ∧ evalCoprod l = x := by
  induction x using Monoid.Coprod.induction_on' with
  | one => exact ⟨[], trivial, rfl⟩
  | inl_mul a y ih =>
    rcases ih with ⟨l, hl, rfl⟩
    have ha : a = 1 ∨ a = genC2 := by
      revert a; decide
    rcases ha with rfl | rfl
    · exact ⟨l, hl, by simp⟩
    · cases l with
      | nil => exact ⟨[.s], trivial, by simp [evalCoprod, AltLetter.toCoprod]⟩
      | cons b t =>
        cases b with
        | s =>
          have ht : IsAlt t := by
            cases t with
            | nil => trivial
            | cons c r => exact hl.2
          refine ⟨t, ht, ?_⟩
          simp only [evalCoprod, AltLetter.toCoprod, ← mul_assoc, ← map_mul]
          have hsq : genC2 * genC2 = 1 := by decide
          simp [hsq]
        | w1 => exact ⟨.s :: .w1 :: t, ⟨trivial, hl⟩, rfl⟩
        | w2 => exact ⟨.s :: .w2 :: t, ⟨trivial, hl⟩, rfl⟩
  | inr_mul b y ih =>
    rcases ih with ⟨l, hl, rfl⟩
    have hb : b = 1 ∨ b = genC3 ∨ b = genC3 ^ 2 := by
      revert b; decide
    rcases hb with rfl | rfl | rfl
    · exact ⟨l, hl, by simp⟩
    · cases l with
      | nil => exact ⟨[.w1], trivial, by simp [evalCoprod, AltLetter.toCoprod]⟩
      | cons c t =>
        cases c with
        | s => exact ⟨.w1 :: .s :: t, ⟨trivial, hl⟩, rfl⟩
        | w1 =>
          have ht : IsAlt (.w2 :: t) := by
            cases t with
            | nil => trivial
            | cons d r =>
              cases d with
              | s => exact ⟨trivial, hl.2⟩
              | w1 => exact False.elim hl.1
              | w2 => exact False.elim hl.1
          refine ⟨.w2 :: t, ht, ?_⟩
          simp only [evalCoprod, AltLetter.toCoprod, ← mul_assoc, ← map_mul, sq]
        | w2 =>
          have ht : IsAlt t := by
            cases t with
            | nil => trivial
            | cons d r => exact hl.2
          refine ⟨t, ht, ?_⟩
          simp only [evalCoprod, AltLetter.toCoprod, ← mul_assoc, ← map_mul]
          have h3 : genC3 * genC3 ^ 2 = 1 := by decide
          simp [h3]
    · cases l with
      | nil => exact ⟨[.w2], trivial, by simp [evalCoprod, AltLetter.toCoprod]⟩
      | cons c t =>
        cases c with
        | s => exact ⟨.w2 :: .s :: t, ⟨trivial, hl⟩, rfl⟩
        | w1 =>
          have ht : IsAlt t := by
            cases t with
            | nil => trivial
            | cons d r => exact hl.2
          refine ⟨t, ht, ?_⟩
          simp only [evalCoprod, AltLetter.toCoprod, ← mul_assoc, ← map_mul]
          have h3 : genC3 ^ 2 * genC3 = 1 := by decide
          simp [h3]
        | w2 =>
          have ht : IsAlt (.w1 :: t) := by
            cases t with
            | nil => trivial
            | cons d r =>
              cases d with
              | s => exact ⟨trivial, hl.2⟩
              | w1 => exact False.elim hl.1
              | w2 => exact False.elim hl.1
          refine ⟨.w1 :: t, ht, ?_⟩
          simp only [evalCoprod, AltLetter.toCoprod, ← mul_assoc, ← map_mul]
          have h4 : genC3 ^ 2 * genC3 ^ 2 = genC3 := by decide
          rw [h4]

/-- Standard linear action of `SL₂(ℤ)` on `ℤ × ℤ`. -/
def actSL2Z (g : SL2Z) (p : ℤ × ℤ) : ℤ × ℤ :=
  ((g : Matrix (Fin 2) (Fin 2) ℤ) 0 0 * p.1 + (g : Matrix (Fin 2) (Fin 2) ℤ) 0 1 * p.2,
   (g : Matrix (Fin 2) (Fin 2) ℤ) 1 0 * p.1 + (g : Matrix (Fin 2) (Fin 2) ℤ) 1 1 * p.2)

lemma actSL2Z_mul (g h : SL2Z) (p : ℤ × ℤ) :
    actSL2Z (g * h) p = actSL2Z g (actSL2Z h p) := by
  ext <;>
  · simp only [actSL2Z, coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
    ring

lemma actSL2Z_one (p : ℤ × ℤ) : actSL2Z 1 p = p := by
  ext <;> simp [actSL2Z]

lemma actSL2Z_neg_one (p : ℤ × ℤ) : actSL2Z (-1) p = (-p.1, -p.2) := by
  ext <;> simp [actSL2Z]

lemma actSL2Z_S (p : ℤ × ℤ) : actSL2Z S p = (-p.2, p.1) := by
  ext <;> simp [actSL2Z]

lemma actSL2Z_W (p : ℤ × ℤ) : actSL2Z W p = (p.1 - p.2, p.1) := by
  rw [actSL2Z, coe_W]
  ext <;> simp [sub_eq_add_neg]

lemma actSL2Z_W_sq (p : ℤ × ℤ) : actSL2Z (W ^ 2) p = (-p.2, p.1 - p.2) := by
  rw [actSL2Z, coe_W_sq]
  ext <;> simp [sub_eq_add_neg]

/-- Positive Ping-Pong cone `{(x, y) ∈ ℤ² | x * y > 0}` (strict quadrants I and III). -/
def PosCone (p : ℤ × ℤ) : Prop := 0 < p.1 * p.2

/-- Negative Ping-Pong cone `{(x, y) ∈ ℤ² | x * y < 0}` (strict quadrants II and IV). -/
def NegCone (p : ℤ × ℤ) : Prop := p.1 * p.2 < 0

lemma actSL2Z_S_pos_to_neg {p : ℤ × ℤ} (hp : PosCone p) : NegCone (actSL2Z S p) := by
  simp only [NegCone, actSL2Z_S]
  unfold PosCone at hp
  nlinarith

lemma actSL2Z_W_neg_to_pos {p : ℤ × ℤ} (hp : NegCone p) : PosCone (actSL2Z W p) := by
  simp only [PosCone, actSL2Z_W]
  unfold NegCone at hp
  nlinarith [sq_nonneg p.1]

lemma actSL2Z_W_sq_neg_to_pos {p : ℤ × ℤ} (hp : NegCone p) : PosCone (actSL2Z (W ^ 2) p) := by
  simp only [PosCone, actSL2Z_W_sq]
  unfold NegCone at hp
  nlinarith [sq_nonneg p.2]

lemma actSL2Z_neg_one_pos {p : ℤ × ℤ} (hp : PosCone p) : PosCone (actSL2Z (-1) p) := by
  simp only [PosCone, actSL2Z_neg_one]
  unfold PosCone at hp
  nlinarith

lemma actSL2Z_neg_one_neg {p : ℤ × ℤ} (hp : NegCone p) : NegCone (actSL2Z (-1) p) := by
  simp only [NegCone, actSL2Z_neg_one]
  unfold NegCone at hp
  nlinarith

private lemma isAlt_tail {a : AltLetter} {t : List AltLetter} (h : IsAlt (a :: t)) : IsAlt t := by
  cases t with
  | nil => trivial
  | cons b r => exact h.2

private lemma isAlt_append_of_last_s {t : List AltLetter} {w : AltLetter}
    (ht : IsAlt t) (hne : t ≠ []) (hlast : t.getLast? = some .s)
    (hw : w = .w1 ∨ w = .w2) : IsAlt (t ++ [w]) := by
  induction t with
  | nil => exact absurd rfl hne
  | cons d r ih =>
    cases r with
    | nil =>
      have hd : d = .s := by simpa using hlast
      subst hd
      rcases hw with rfl | rfl <;> exact ⟨trivial, trivial⟩
    | cons e s =>
      exact ⟨ht.1, ih ht.2 (List.cons_ne_nil e s) (by simpa using hlast)⟩

private lemma act_evalSL2Z_s_to_s :
    ∀ (l : List AltLetter), IsAlt l → l.head? = some .s → l.getLast? = some .s →
      ∀ p, PosCone p → NegCone (actSL2Z (evalSL2Z l) p)
  | [], _, hhead, _, _, _ => by simp at hhead
  | [.s], _, _, _, p, hp => by
    simpa [evalSL2Z, AltLetter.toSL2Z] using actSL2Z_S_pos_to_neg hp
  | .s :: .s :: _, h, _, _, _, _ => False.elim h.1
  | .s :: .w1 :: [], _, _, hlast, _, _ => by simp at hlast
  | .s :: .w2 :: [], _, _, hlast, _, _ => by simp at hlast
  | .s :: .w1 :: c :: r, h, _, hlast, p, hp => by
    cases c with
    | s =>
      have ih := act_evalSL2Z_s_to_s (.s :: r) (isAlt_tail h.2) rfl (by simpa using hlast) p hp
      rw [evalSL2Z, AltLetter.toSL2Z, actSL2Z_mul, evalSL2Z, AltLetter.toSL2Z, actSL2Z_mul]
      exact actSL2Z_S_pos_to_neg (actSL2Z_W_neg_to_pos ih)
    | w1 => exact False.elim h.2.1
    | w2 => exact False.elim h.2.1
  | .s :: .w2 :: c :: r, h, _, hlast, p, hp => by
    cases c with
    | s =>
      have ih := act_evalSL2Z_s_to_s (.s :: r) (isAlt_tail h.2) rfl (by simpa using hlast) p hp
      rw [evalSL2Z, AltLetter.toSL2Z, actSL2Z_mul, evalSL2Z, AltLetter.toSL2Z, actSL2Z_mul]
      exact actSL2Z_S_pos_to_neg (actSL2Z_W_sq_neg_to_pos ih)
    | w1 => exact False.elim h.2.1
    | w2 => exact False.elim h.2.1
  | .w1 :: _, _, hhead, _, _, _ => by simp at hhead
  | .w2 :: _, _, hhead, _, _, _ => by simp at hhead

private lemma act_evalSL2Z_w_to_w :
    ∀ (l : List AltLetter), IsAlt l →
      (l.head? = some .w1 ∨ l.head? = some .w2) →
      (l.getLast? = some .w1 ∨ l.getLast? = some .w2) →
      ∀ p, NegCone p → PosCone (actSL2Z (evalSL2Z l) p)
  | [], _, hhead, _, _, _ => by simp at hhead
  | [.w1], _, _, _, p, hp => by
    simpa [evalSL2Z, AltLetter.toSL2Z] using actSL2Z_W_neg_to_pos hp
  | [.w2], _, _, _, p, hp => by
    simpa [evalSL2Z, AltLetter.toSL2Z] using actSL2Z_W_sq_neg_to_pos hp
  | .w1 :: .w1 :: _, h, _, _, _, _ => False.elim h.1
  | .w1 :: .w2 :: _, h, _, _, _, _ => False.elim h.1
  | .w2 :: .w1 :: _, h, _, _, _, _ => False.elim h.1
  | .w2 :: .w2 :: _, h, _, _, _, _ => False.elim h.1
  | .w1 :: .s :: [], _, _, hlast, _, _ => by simp at hlast
  | .w2 :: .s :: [], _, _, hlast, _, _ => by simp at hlast
  | .w1 :: .s :: c :: r, h, _, hlast, p, hp => by
    cases c with
    | s => exact False.elim h.2.1
    | w1 =>
      have ih := act_evalSL2Z_w_to_w (.w1 :: r) (isAlt_tail h.2) (Or.inl rfl)
        (by simpa using hlast) p hp
      rw [evalSL2Z, AltLetter.toSL2Z, actSL2Z_mul, evalSL2Z, AltLetter.toSL2Z, actSL2Z_mul]
      exact actSL2Z_W_neg_to_pos (actSL2Z_S_pos_to_neg ih)
    | w2 =>
      have ih := act_evalSL2Z_w_to_w (.w2 :: r) (isAlt_tail h.2) (Or.inr rfl)
        (by simpa using hlast) p hp
      rw [evalSL2Z, AltLetter.toSL2Z, actSL2Z_mul, evalSL2Z, AltLetter.toSL2Z, actSL2Z_mul]
      exact actSL2Z_W_neg_to_pos (actSL2Z_S_pos_to_neg ih)
  | .w2 :: .s :: c :: r, h, _, hlast, p, hp => by
    cases c with
    | s => exact False.elim h.2.1
    | w1 =>
      have ih := act_evalSL2Z_w_to_w (.w1 :: r) (isAlt_tail h.2) (Or.inl rfl)
        (by simpa using hlast) p hp
      rw [evalSL2Z, AltLetter.toSL2Z, actSL2Z_mul, evalSL2Z, AltLetter.toSL2Z, actSL2Z_mul]
      exact actSL2Z_W_sq_neg_to_pos (actSL2Z_S_pos_to_neg ih)
    | w2 =>
      have ih := act_evalSL2Z_w_to_w (.w2 :: r) (isAlt_tail h.2) (Or.inr rfl)
        (by simpa using hlast) p hp
      rw [evalSL2Z, AltLetter.toSL2Z, actSL2Z_mul, evalSL2Z, AltLetter.toSL2Z, actSL2Z_mul]
      exact actSL2Z_W_sq_neg_to_pos (actSL2Z_S_pos_to_neg ih)
  | .s :: _, _, hhead, _, _, _ => by simp at hhead

private lemma isAlt_dropLast {l : List AltLetter} (h : IsAlt l) : IsAlt l.dropLast := by
  match l with
  | [] => trivial
  | [_] => trivial
  | [_, _] => trivial
  | a :: b :: c :: r =>
    exact ⟨h.1, isAlt_dropLast h.2⟩

private lemma getLast_dropLast_of_isAlt_s {l : List AltLetter}
    (hl : IsAlt l) (hlen : 2 ≤ l.length)
    (hlast : l.getLast? = some .w1 ∨ l.getLast? = some .w2) :
    l.dropLast.getLast? = some .s := by
  match l with
  | [] => simp at hlen
  | [_] => simp at hlen
  | [a, b] =>
    have hb : b = .w1 ∨ b = .w2 := by simpa using hlast
    cases a with
    | s => simp
    | w1 => rcases hb with rfl | rfl <;> exact False.elim hl.1
    | w2 => rcases hb with rfl | rfl <;> exact False.elim hl.1
  | a :: b :: c :: r =>
    have hrec := getLast_dropLast_of_isAlt_s hl.2 (by simp) (by simpa using hlast)
    simpa [List.dropLast] using hrec

private lemma pingPong_s_to_w {l : List AltLetter} (hl : IsAlt l)
    (hhead : l.head? = some .s) (hlast : l.getLast? = some .w1 ∨ l.getLast? = some .w2) :
    evalSL2Z l ≠ 1 ∧ evalSL2Z l ≠ -1 := by
  have hne : l ≠ [] := by intro h; simp [h] at hhead
  have hlen : 2 ≤ l.length := by
    cases l with
    | nil => exact absurd rfl hne
    | cons a t =>
      cases t with
      | nil =>
        have ha : a = .s := by simpa using hhead
        subst ha; simp at hlast
      | cons _ _ => simp
  set t := l.dropLast
  set b := l.getLast hne
  have hl_eq : l = t ++ [b] := (List.dropLast_append_getLast hne).symm
  have ht_alt : IsAlt t := isAlt_dropLast hl
  have ht_ne : t ≠ [] := by
    intro ht0
    have := congr_arg List.length hl_eq
    simp [ht0] at this
    omega
  have ht_head : t.head? = some .s := by
    rw [hl_eq, List.head?_append_of_ne_nil _ ht_ne] at hhead
    exact hhead
  have ht_last : t.getLast? = some .s := getLast_dropLast_of_isAlt_s hl hlen hlast
  have hb : b = .w1 ∨ b = .w2 := by
    rw [List.getLast?_eq_some_getLast hne] at hlast
    simpa using hlast
  have heval : evalSL2Z l = evalSL2Z t * b.toSL2Z := by
    rw [hl_eq, evalSL2Z_append]; simp [evalSL2Z]
  set p : ℤ × ℤ := actSL2Z b.toSL2Z (-1, 1)
  have hneg0 : NegCone (-1, 1) := by unfold NegCone; norm_num
  have hp_pos : PosCone p := by
    rcases hb with hb1 | hb2
    · simpa [p, hb1, AltLetter.toSL2Z] using actSL2Z_W_neg_to_pos hneg0
    · simpa [p, hb2, AltLetter.toSL2Z] using actSL2Z_W_sq_neg_to_pos hneg0
  have hbp_pos : PosCone (actSL2Z b.toSL2Z p) := by
    dsimp only [p]
    rcases hb with hb1 | hb2
    · rw [hb1, AltLetter.toSL2Z, ← actSL2Z_mul, ← sq]
      exact actSL2Z_W_sq_neg_to_pos hneg0
    · rw [hb2, AltLetter.toSL2Z, ← actSL2Z_mul]
      have hW4 : W ^ 2 * W ^ 2 = (-1 : SL2Z) * W := by
        have h : W ^ 2 * W ^ 2 = W ^ 3 * W := by rw [← pow_add, ← pow_succ]
        rw [h, W_cube]
      rw [hW4, actSL2Z_mul]
      exact actSL2Z_neg_one_pos (actSL2Z_W_neg_to_pos hneg0)
  have hact_neg : NegCone (actSL2Z (evalSL2Z l) p) := by
    rw [heval, actSL2Z_mul]
    exact act_evalSL2Z_s_to_s t ht_alt ht_head ht_last _ hbp_pos
  constructor
  · intro h1
    rw [h1, actSL2Z_one] at hact_neg
    unfold PosCone at hp_pos
    unfold NegCone at hact_neg
    linarith
  · intro hm1
    rw [hm1] at hact_neg
    have hpos := actSL2Z_neg_one_pos hp_pos
    unfold PosCone at hpos
    unfold NegCone at hact_neg
    linarith

/-- Integer-cone Ping-Pong lemma: no nonempty alternating word in `S` and `{W, W²}` evaluates
to `1` or `-1` in `SL₂(ℤ)`. -/
theorem pingPong_nonempty_word_ne_pmOne {l : List AltLetter} (hl : IsAlt l) (hne : l ≠ []) :
    evalSL2Z l ≠ 1 ∧ evalSL2Z l ≠ -1 := by
  have hhead_ex : ∃ a, l.head? = some a := by
    cases l with
    | nil => exact absurd rfl hne
    | cons a _ => exact ⟨a, rfl⟩
  have hlast_ex : ∃ b, l.getLast? = some b := ⟨l.getLast hne, List.getLast?_eq_some_getLast hne⟩
  rcases hhead_ex with ⟨a, hhead⟩
  rcases hlast_ex with ⟨b, hlast⟩
  cases a with
  | s =>
    cases b with
    | s =>
      have hpos : PosCone (1, 1) := by unfold PosCone; norm_num
      have hneg := act_evalSL2Z_s_to_s l hl hhead hlast (1, 1) hpos
      constructor
      · intro h1
        rw [h1, actSL2Z_one] at hneg
        unfold PosCone at hpos; unfold NegCone at hneg; linarith
      · intro hm1
        rw [hm1] at hneg
        have hpos' := actSL2Z_neg_one_pos hpos
        unfold PosCone at hpos'; unfold NegCone at hneg; linarith
    | w1 => exact pingPong_s_to_w hl hhead (Or.inl hlast)
    | w2 => exact pingPong_s_to_w hl hhead (Or.inr hlast)
  | w1 =>
    cases b with
    | s =>
      cases l with
      | nil => exact absurd rfl hne
      | cons c t =>
        have hc : c = .w1 := by simpa using hhead
        subst hc
        have ht_ne : t ≠ [] := by intro ht; subst ht; simp at hlast
        have ht_head : t.head? = some .s := by
          cases t with
          | nil => exact absurd rfl ht_ne
          | cons d r =>
            cases d with
            | s => rfl
            | w1 => exact False.elim hl.1
            | w2 => exact False.elim hl.1
        have ht_last : t.getLast? = some .s := by
          rw [List.getLast?_cons_of_ne_nil ht_ne] at hlast; exact hlast
        have hrot_alt : IsAlt (t ++ [.w1]) :=
          isAlt_append_of_last_s (isAlt_tail hl) ht_ne ht_last (Or.inl rfl)
        have hrot := pingPong_s_to_w hrot_alt
          (by rw [List.head?_append_of_ne_nil _ ht_ne]; exact ht_head) (by simp)
        have hconj : evalSL2Z (t ++ [.w1]) = W⁻¹ * evalSL2Z (.w1 :: t) * W := by
          rw [evalSL2Z_append]
          simp [evalSL2Z, AltLetter.toSL2Z]
        constructor
        · intro h1
          apply hrot.1
          rw [hconj, h1, mul_one, inv_mul_cancel]
        · intro hm1
          apply hrot.2
          rw [hconj, hm1, mul_neg, mul_one, neg_mul, inv_mul_cancel]
    | w1 =>
      have hneg : NegCone (-1, 1) := by unfold NegCone; norm_num
      have hpos := act_evalSL2Z_w_to_w l hl (Or.inl hhead) (Or.inl hlast) (-1, 1) hneg
      constructor
      · intro h1
        rw [h1, actSL2Z_one] at hpos
        unfold PosCone at hpos; unfold NegCone at hneg; linarith
      · intro hm1
        rw [hm1] at hpos
        have hneg' := actSL2Z_neg_one_neg hneg
        unfold PosCone at hpos; unfold NegCone at hneg'; linarith
    | w2 =>
      have hneg : NegCone (-1, 1) := by unfold NegCone; norm_num
      have hpos := act_evalSL2Z_w_to_w l hl (Or.inl hhead) (Or.inr hlast) (-1, 1) hneg
      constructor
      · intro h1
        rw [h1, actSL2Z_one] at hpos
        unfold PosCone at hpos; unfold NegCone at hneg; linarith
      · intro hm1
        rw [hm1] at hpos
        have hneg' := actSL2Z_neg_one_neg hneg
        unfold PosCone at hpos; unfold NegCone at hneg'; linarith
  | w2 =>
    cases b with
    | s =>
      cases l with
      | nil => exact absurd rfl hne
      | cons c t =>
        have hc : c = .w2 := by simpa using hhead
        subst hc
        have ht_ne : t ≠ [] := by intro ht; subst ht; simp at hlast
        have ht_head : t.head? = some .s := by
          cases t with
          | nil => exact absurd rfl ht_ne
          | cons d r =>
            cases d with
            | s => rfl
            | w1 => exact False.elim hl.1
            | w2 => exact False.elim hl.1
        have ht_last : t.getLast? = some .s := by
          rw [List.getLast?_cons_of_ne_nil ht_ne] at hlast; exact hlast
        have hrot_alt : IsAlt (t ++ [.w2]) :=
          isAlt_append_of_last_s (isAlt_tail hl) ht_ne ht_last (Or.inr rfl)
        have hrot := pingPong_s_to_w hrot_alt
          (by rw [List.head?_append_of_ne_nil _ ht_ne]; exact ht_head) (by simp)
        have hconj : evalSL2Z (t ++ [.w2]) = (W ^ 2)⁻¹ * evalSL2Z (.w2 :: t) * W ^ 2 := by
          rw [evalSL2Z_append]
          simp [evalSL2Z, AltLetter.toSL2Z]
        constructor
        · intro h1
          apply hrot.1
          rw [hconj, h1, mul_one, inv_mul_cancel]
        · intro hm1
          apply hrot.2
          rw [hconj, hm1, mul_neg, mul_one, neg_mul, inv_mul_cancel]
    | w1 =>
      have hneg : NegCone (-1, 1) := by unfold NegCone; norm_num
      have hpos := act_evalSL2Z_w_to_w l hl (Or.inr hhead) (Or.inl hlast) (-1, 1) hneg
      constructor
      · intro h1
        rw [h1, actSL2Z_one] at hpos
        unfold PosCone at hpos; unfold NegCone at hneg; linarith
      · intro hm1
        rw [hm1] at hpos
        have hneg' := actSL2Z_neg_one_neg hneg
        unfold PosCone at hpos; unfold NegCone at hneg'; linarith
    | w2 =>
      have hneg : NegCone (-1, 1) := by unfold NegCone; norm_num
      have hpos := act_evalSL2Z_w_to_w l hl (Or.inr hhead) (Or.inr hlast) (-1, 1) hneg
      constructor
      · intro h1
        rw [h1, actSL2Z_one] at hpos
        unfold PosCone at hpos; unfold NegCone at hneg; linarith
      · intro hm1
        rw [hm1] at hpos
        have hneg' := actSL2Z_neg_one_neg hneg
        unfold PosCone at hpos; unfold NegCone at hneg'; linarith

lemma freeProdToPSL2Z_injective : Function.Injective freeProdToPSL2Z := by
  rw [injective_iff_map_eq_one]
  intro x hx
  rcases exists_alt_word x with ⟨l, hl, rfl⟩
  cases l with
  | nil => rfl
  | cons a t =>
    rw [freeProdToPSL2Z_evalCoprod, proj_eq_one_iff] at hx
    have hne := pingPong_nonempty_word_ne_pmOne hl (List.cons_ne_nil a t)
    rcases hx with h1 | hm1
    · exact absurd h1 hne.1
    · exact absurd hm1 hne.2

/-- The classical free-product decomposition `PSL₂(ℤ) ≃* (ℤ/2) ∗ (ℤ/3)`. -/
def psl2ZEquivFreeProduct : PSL2Z ≃* Monoid.Coprod C2 C3 :=
  (MulEquiv.ofBijective freeProdToPSL2Z
    ⟨freeProdToPSL2Z_injective, freeProdToPSL2Z_surjective⟩).symm

@[simp]
lemma psl2ZEquivFreeProduct_symm_inl :
    psl2ZEquivFreeProduct.symm (Monoid.Coprod.inl genC2) = sBar :=
  freeProdToPSL2Z_inl_gen

@[simp]
lemma psl2ZEquivFreeProduct_symm_inr :
    psl2ZEquivFreeProduct.symm (Monoid.Coprod.inr genC3) = wBar :=
  freeProdToPSL2Z_inr_gen

@[simp]
lemma psl2ZEquivFreeProduct_sBar :
    psl2ZEquivFreeProduct sBar = Monoid.Coprod.inl genC2 := by
  apply psl2ZEquivFreeProduct.symm.injective
  rw [MulEquiv.symm_apply_apply, psl2ZEquivFreeProduct_symm_inl]

@[simp]
lemma psl2ZEquivFreeProduct_wBar :
    psl2ZEquivFreeProduct wBar = Monoid.Coprod.inr genC3 := by
  apply psl2ZEquivFreeProduct.symm.injective
  rw [MulEquiv.symm_apply_apply, psl2ZEquivFreeProduct_symm_inr]

/-! ### 3. Universal property of `SL₂(ℤ)` (`sl2ZLiftSW`, `sl2ZLift`, `sl2ZLiftOfBraid`) -/

/-- Presentation relations for `⟨s, w | s² = w³, s⁴ = 1⟩` over `Bool` (`false ↦ s`, `true ↦ w`). -/
def sl2ZPresRels : Set (FreeGroup Bool) :=
  {FreeGroup.of false ^ 2 * (FreeGroup.of true ^ 3)⁻¹, FreeGroup.of false ^ 4}

/-- Abstract presented group `⟨s, w | s² = w³, s⁴ = 1⟩`. -/
abbrev SL2ZPres : Type := PresentedGroup sl2ZPresRels

/-- Generator `s` of `SL2ZPres`. -/
def presS : SL2ZPres := PresentedGroup.of false

/-- Generator `w` of `SL2ZPres`. -/
def presW : SL2ZPres := PresentedGroup.of true

lemma presS_sq_eq_presW_cube : presS ^ 2 = presW ^ 3 := by
  apply PresentedGroup.mk_eq_mk_of_mul_inv_mem
  left; rfl

lemma presS_pow_four : presS ^ 4 = 1 := by
  have h : PresentedGroup.mk sl2ZPresRels (FreeGroup.of false ^ 4) = 1 :=
    PresentedGroup.one_of_mem (Or.inr rfl)
  simpa [presS, PresentedGroup.of] using h

lemma presS_sq_mem_center : presS ^ 2 ∈ Subgroup.center SL2ZPres := by
  rw [Subgroup.mem_center_iff]
  intro g
  have hmem : g ∈ Subgroup.centralizer ({presS ^ 2} : Set SL2ZPres) := by
    have htop : Subgroup.closure (Set.range (PresentedGroup.of : Bool → SL2ZPres)) = ⊤ :=
      PresentedGroup.closure_range_of sl2ZPresRels
    have hle : Subgroup.closure (Set.range (PresentedGroup.of : Bool → SL2ZPres)) ≤
        Subgroup.centralizer ({presS ^ 2} : Set SL2ZPres) := by
      rw [Subgroup.closure_le]
      rintro _ ⟨b, rfl⟩
      simp only [SetLike.mem_coe, Subgroup.mem_centralizer_iff, Set.mem_singleton_iff]
      rintro _ rfl
      cases b with
      | false =>
        change presS ^ 2 * presS = presS * presS ^ 2
        group
      | true =>
        change presS ^ 2 * presW = presW * presS ^ 2
        rw [presS_sq_eq_presW_cube]
        group
    rw [htop] at hle
    exact hle trivial
  exact (Subgroup.mem_centralizer_iff.mp hmem (presS ^ 2) rfl).symm

/-- Canonical homomorphism `⟨s, w | s² = w³, s⁴ = 1⟩ →* SL₂(ℤ)`. -/
def sl2ZPresToSL2Z : SL2ZPres →* SL2Z :=
  PresentedGroup.toGroup (f := fun b => if b then W else S) <| by
    intro r hr
    rcases hr with rfl | rfl
    · simp [S_sq_eq_W_cube]
    · simp [S_pow_four]

lemma sl2ZPresToSL2Z_presS : sl2ZPresToSL2Z presS = S := by
  simp [sl2ZPresToSL2Z, presS]

lemma sl2ZPresToSL2Z_presW : sl2ZPresToSL2Z presW = W := by
  simp [sl2ZPresToSL2Z, presW]

lemma sl2ZPresToSL2Z_surjective : Function.Surjective sl2ZPresToSL2Z := by
  rw [← MonoidHom.range_eq_top, eq_top_iff, ← SL2Z_generated_by_S_W, Subgroup.closure_le]
  intro x hx
  rcases hx with rfl | rfl
  · exact ⟨presS, sl2ZPresToSL2Z_presS⟩
  · exact ⟨presW, sl2ZPresToSL2Z_presW⟩

lemma sl2ZPresToSL2Z_injective : Function.Injective sl2ZPresToSL2Z := by
  set Z : Subgroup SL2ZPres := Subgroup.zpowers (presS ^ 2)
  have hZ_center : Z ≤ Subgroup.center SL2ZPres := by
    rw [Subgroup.zpowers_le]
    exact presS_sq_mem_center
  have : Z.Normal := Subgroup.normal_of_le_center hZ_center
  set q : SL2ZPres →* SL2ZPres ⧸ Z := QuotientGroup.mk' Z
  have hqS2 : q presS ^ 2 = 1 := by
    rw [← map_pow, ← MonoidHom.mem_ker, QuotientGroup.ker_mk']
    exact Subgroup.mem_zpowers (presS ^ 2)
  have hqW3 : q presW ^ 3 = 1 := by
    rw [← map_pow, ← presS_sq_eq_presW_cube, map_pow, hqS2]
  set α : Monoid.Coprod C2 C3 →* SL2ZPres ⧸ Z :=
    Monoid.Coprod.lift (zmodHom (q presS) hqS2) (zmodHom (q presW) hqW3)
  set β : PSL2Z →* SL2ZPres ⧸ Z := α.comp psl2ZEquivFreeProduct.toMonoidHom
  have hcomp : β.comp (proj.comp sl2ZPresToSL2Z) = q := by
    have hgen := PresentedGroup.closure_range_of sl2ZPresRels
    apply MonoidHom.eq_of_eqOn_dense hgen
    rintro _ ⟨b, rfl⟩
    cases b with
    | false =>
      change β (proj (sl2ZPresToSL2Z presS)) = q presS
      rw [sl2ZPresToSL2Z_presS]
      change α (psl2ZEquivFreeProduct sBar) = q presS
      simp [α, genC2]
    | true =>
      change β (proj (sl2ZPresToSL2Z presW)) = q presW
      rw [sl2ZPresToSL2Z_presW]
      change α (psl2ZEquivFreeProduct wBar) = q presW
      simp [α, genC3]
  rw [injective_iff_map_eq_one]
  intro x hx
  have hqx : q x = 1 := by
    rw [← hcomp]
    simp [hx]
  have hxZ : x ∈ Z := by
    rwa [← QuotientGroup.ker_mk' Z, MonoidHom.mem_ker]
  rcases hxZ with ⟨k, rfl⟩
  dsimp only at hx ⊢
  have hz2 : (presS ^ 2) ^ 2 = 1 := by
    rw [← pow_mul]; exact presS_pow_four
  rcases Int.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have h2 : m + m = 2 * m := by ring
    rw [h2, zpow_mul, zpow_two, ← sq, hz2, one_zpow]
  · have hodd : (presS ^ 2) ^ (2 * m + 1) = presS ^ 2 := by
      rw [zpow_add, zpow_mul, zpow_two, ← sq, hz2, one_zpow, zpow_one, one_mul]
    rw [hodd] at hx
    rw [map_pow, sl2ZPresToSL2Z_presS, S_sq] at hx
    exact absurd hx.symm one_ne_neg_one_SL2Z

/-- Presentation isomorphism `⟨s, w | s² = w³, s⁴ = 1⟩ ≃* SL₂(ℤ)`. -/
def sl2ZPresEquivSL2Z : SL2ZPres ≃* SL2Z :=
  MulEquiv.ofBijective sl2ZPresToSL2Z ⟨sl2ZPresToSL2Z_injective, sl2ZPresToSL2Z_surjective⟩

lemma sl2Z_hom_ext_SW {G : Type*} [Group G] {φ ψ : SL2Z →* G}
    (hS : φ S = ψ S) (hW : φ W = ψ W) : φ = ψ := by
  apply MonoidHom.eq_of_eqOn_dense SL2Z_generated_by_S_W
  intro x hx
  rcases hx with rfl | rfl
  · exact hS
  · exact hW

lemma sl2Z_hom_ext_SU {G : Type*} [Group G] {φ ψ : SL2Z →* G}
    (hS : φ S = ψ S) (hU : φ U = ψ U) : φ = ψ := by
  apply MonoidHom.eq_of_eqOn_dense SL2Z_generated_by_S_U
  intro x hx
  rcases hx with rfl | rfl
  · exact hS
  · exact hU

lemma sl2Z_hom_ext_AB {G : Type*} [Group G] {φ ψ : SL2Z →* G}
    (hA : φ A = ψ A) (hB : φ B = ψ B) : φ = ψ := by
  apply MonoidHom.eq_of_eqOn_dense SL2Z_generated_by_A_B
  intro x hx
  rcases hx with rfl | rfl
  · exact hA
  · exact hB

/-- Universal property of `SL₂(ℤ)` on generators `S` and `W = T * S`:
given `s, w : G` with `s ^ 2 = w ^ 3` and `s ^ 4 = 1`, there is a unique homomorphism
`φ : SL2Z →* G` with `φ S = s` and `φ W = w`. -/
def sl2ZLiftSW {G : Type*} [Group G] (s w : G) (h23 : s ^ 2 = w ^ 3) (h4 : s ^ 4 = 1) :
    SL2Z →* G :=
  (PresentedGroup.toGroup (rels := sl2ZPresRels) (f := fun b => if b then w else s) <| by
    intro r hr
    rcases hr with rfl | rfl
    · simp [h23]
    · simp [h4]).comp sl2ZPresEquivSL2Z.symm.toMonoidHom

@[simp]
lemma sl2ZLiftSW_S {G : Type*} [Group G] (s w : G) (h23 : s ^ 2 = w ^ 3) (h4 : s ^ 4 = 1) :
    sl2ZLiftSW s w h23 h4 S = s := by
  have h : sl2ZPresEquivSL2Z.symm S = presS := by
    apply sl2ZPresEquivSL2Z.injective
    rw [MulEquiv.apply_symm_apply]
    exact sl2ZPresToSL2Z_presS.symm
  simp [sl2ZLiftSW, h, presS]

@[simp]
lemma sl2ZLiftSW_W {G : Type*} [Group G] (s w : G) (h23 : s ^ 2 = w ^ 3) (h4 : s ^ 4 = 1) :
    sl2ZLiftSW s w h23 h4 W = w := by
  have h : sl2ZPresEquivSL2Z.symm W = presW := by
    apply sl2ZPresEquivSL2Z.injective
    rw [MulEquiv.apply_symm_apply]
    exact sl2ZPresToSL2Z_presW.symm
  simp [sl2ZLiftSW, h, presW]

lemma sl2ZLiftSW_unique {G : Type*} [Group G] (s w : G) (h23 : s ^ 2 = w ^ 3) (h4 : s ^ 4 = 1)
    {φ : SL2Z →* G} (hS : φ S = s) (hW : φ W = w) : φ = sl2ZLiftSW s w h23 h4 :=
  sl2Z_hom_ext_SW (by simp [hS]) (by simp [hW])

/-- Universal property of `SL₂(ℤ)` on generators `S` and `U = S * T`:
given `s, u : G` with `s ^ 2 = u ^ 3` and `s ^ 4 = 1`, there is a unique homomorphism
`φ : SL2Z →* G` with `φ S = s` and `φ U = u`. -/
def sl2ZLift {G : Type*} [Group G] (s u : G) (h23 : s ^ 2 = u ^ 3) (h4 : s ^ 4 = 1) :
    SL2Z →* G :=
  sl2ZLiftSW s (s⁻¹ * u * s) (by
    calc
      s ^ 2 = s⁻¹ * s ^ 2 * s := by group
      _ = s⁻¹ * u ^ 3 * s := by rw [h23]
      _ = (s⁻¹ * u * s) ^ 3 := by simp only [pow_succ, pow_zero, one_mul]; group) h4

@[simp]
lemma sl2ZLift_S {G : Type*} [Group G] (s u : G) (h23 : s ^ 2 = u ^ 3) (h4 : s ^ 4 = 1) :
    sl2ZLift s u h23 h4 S = s :=
  sl2ZLiftSW_S _ _ _ _

@[simp]
lemma sl2ZLift_U {G : Type*} [Group G] (s u : G) (h23 : s ^ 2 = u ^ 3) (h4 : s ^ 4 = 1) :
    sl2ZLift s u h23 h4 U = u := by
  rw [U_eq_S_mul_W_mul_S_inv, map_mul, map_mul, map_inv, sl2ZLift, sl2ZLiftSW_S, sl2ZLiftSW_W]
  group

lemma sl2ZLift_unique {G : Type*} [Group G] (s u : G) (h23 : s ^ 2 = u ^ 3) (h4 : s ^ 4 = 1)
    {φ : SL2Z →* G} (hS : φ S = s) (hU : φ U = u) : φ = sl2ZLift s u h23 h4 :=
  sl2Z_hom_ext_SU (by simp [hS]) (by simp [hU])

/-- Universal property of `SL₂(ℤ)` on braid generators `A = [[1, 1], [0, 1]]` and
`B = [[1, 0], [-1, 1]]`: given `a, b : G` satisfying `a * b * a = b * a * b` and
`(a * b * a) ^ 4 = 1`, there is a unique homomorphism `φ : SL2Z →* G` with `φ A = a` and
`φ B = b`. -/
def sl2ZLiftOfBraid {G : Type*} [Group G] (a b : G)
    (hbraid : a * b * a = b * a * b) (h4 : (a * b * a) ^ 4 = 1) : SL2Z →* G :=
  sl2ZLiftSW (a * b * a)⁻¹ (a * b)⁻¹ (by
    rw [inv_pow, inv_pow]
    congr 1
    calc
      (a * b * a) ^ 2 = (a * b * a) * (a * b * a) := sq _
      _ = (a * b * a) * (b * a * b) := by rw [hbraid]
      _ = (a * b) ^ 3 := by rw [pow_succ, sq]; group)
    (by rw [inv_pow, h4, inv_one])

@[simp]
lemma sl2ZLiftOfBraid_A {G : Type*} [Group G] (a b : G)
    (hbraid : a * b * a = b * a * b) (h4 : (a * b * a) ^ 4 = 1) :
    sl2ZLiftOfBraid a b hbraid h4 A = a := by
  rw [A_eq_W_mul_S_inv, map_mul, map_inv, sl2ZLiftOfBraid, sl2ZLiftSW_W, sl2ZLiftSW_S]
  group

@[simp]
lemma sl2ZLiftOfBraid_B {G : Type*} [Group G] (a b : G)
    (hbraid : a * b * a = b * a * b) (h4 : (a * b * a) ^ 4 = 1) :
    sl2ZLiftOfBraid a b hbraid h4 B = b := by
  rw [B_eq_S_inv_mul_W, map_mul, map_inv, sl2ZLiftOfBraid, sl2ZLiftSW_S, sl2ZLiftSW_W, inv_inv,
    hbraid]
  group

lemma sl2ZLiftOfBraid_unique {G : Type*} [Group G] (a b : G)
    (hbraid : a * b * a = b * a * b) (h4 : (a * b * a) ^ 4 = 1)
    {φ : SL2Z →* G} (hA : φ A = a) (hB : φ B = b) : φ = sl2ZLiftOfBraid a b hbraid h4 :=
  sl2Z_hom_ext_AB (by simp [hA]) (by simp [hB])

/-! ### 4. Abelianizations `SL₂(ℤ)ᵃᵇ ≃* ℤ/12` and `PSL₂(ℤ)ᵃᵇ ≃* ℤ/6` -/

/-- Canonical character `SL₂(ℤ) →* Multiplicative (ZMod 12)` sending
`T ↦ 1`, `S ↦ -3 = 9`, `U, W ↦ -2 = 10`, `-1 ↦ 6`. -/
def sl2ZToZMod12 : SL2Z →* Multiplicative (ZMod 12) :=
  sl2ZLiftSW (Multiplicative.ofAdd (9 : ZMod 12)) (Multiplicative.ofAdd (10 : ZMod 12))
    (by decide) (by decide)

@[simp]
lemma sl2ZToZMod12_S : sl2ZToZMod12 S = Multiplicative.ofAdd (9 : ZMod 12) :=
  sl2ZLiftSW_S _ _ _ _

@[simp]
lemma sl2ZToZMod12_W : sl2ZToZMod12 W = Multiplicative.ofAdd (10 : ZMod 12) :=
  sl2ZLiftSW_W _ _ _ _

@[simp]
lemma sl2ZToZMod12_T : sl2ZToZMod12 T = Multiplicative.ofAdd (1 : ZMod 12) := by
  rw [T_eq_W_mul_S_inv, map_mul, map_inv, sl2ZToZMod12_W, sl2ZToZMod12_S]
  decide

@[simp]
lemma sl2ZToZMod12_U : sl2ZToZMod12 U = Multiplicative.ofAdd (10 : ZMod 12) := by
  rw [U, map_mul, sl2ZToZMod12_S, sl2ZToZMod12_T]
  decide

@[simp]
lemma sl2ZToZMod12_neg_one : sl2ZToZMod12 (-1) = Multiplicative.ofAdd (6 : ZMod 12) := by
  rw [← S_sq, map_pow, sl2ZToZMod12_S]
  decide

@[simp]
lemma sl2ZToZMod12_A : sl2ZToZMod12 A = Multiplicative.ofAdd (1 : ZMod 12) :=
  sl2ZToZMod12_T

@[simp]
lemma sl2ZToZMod12_B : sl2ZToZMod12 B = Multiplicative.ofAdd (1 : ZMod 12) := by
  rw [B_eq_S_inv_mul_W, map_mul, map_inv, sl2ZToZMod12_S, sl2ZToZMod12_W]
  decide

lemma ab_T_pow_twelve : (Group.Abelianization.of T) ^ 12 = 1 := by
  set t := Group.Abelianization.of T
  set s := Group.Abelianization.of S
  set w := Group.Abelianization.of W
  have hw : w = t * s := by simp [w, t, s, W]
  have h23 : s ^ 2 = w ^ 3 := by
    rw [← map_pow, ← map_pow, S_sq_eq_W_cube]
  have h4 : s ^ 4 = 1 := by
    rw [← map_pow, S_pow_four, map_one]
  have hts : t ^ 3 * s = 1 := by
    rw [hw, mul_pow] at h23
    have h1 := congr_arg (· * (s ^ 2)⁻¹) h23
    simpa [pow_succ, mul_assoc] using h1.symm
  have h12 : (t ^ 3 * s) ^ 4 = 1 := by rw [hts, one_pow]
  rw [mul_pow, ← pow_mul, h4, mul_one] at h12
  exact h12

/-- The abelianization of `SL₂(ℤ)` is isomorphic to `ℤ/12` (sending `[T] ↦ 1`). -/
def abelianizationSL2ZEquiv : Group.Abelianization SL2Z ≃* Multiplicative (ZMod 12) :=
  MonoidHom.toMulEquiv
    (Group.Abelianization.lift sl2ZToZMod12)
    (zmodHom (Group.Abelianization.of T) ab_T_pow_twelve)
    (by
      apply Group.Abelianization.hom_ext
      apply sl2Z_hom_ext_SW
      · change zmodHom (Group.Abelianization.of T) ab_T_pow_twelve (sl2ZToZMod12 S) =
          Group.Abelianization.of S
        rw [sl2ZToZMod12_S]
        have hval : zmodHom (Group.Abelianization.of T) ab_T_pow_twelve
            (Multiplicative.ofAdd (9 : ZMod 12)) = (Group.Abelianization.of T) ^ 9 := by
          simpa using zmodHom_ofAdd_natCast (Group.Abelianization.of T) ab_T_pow_twelve 9
        rw [hval]
        set t := Group.Abelianization.of T
        set s := Group.Abelianization.of S
        have h23 : s ^ 2 = (t * s) ^ 3 := by
          rw [← map_mul, ← map_pow, ← map_pow, ← W, S_sq_eq_W_cube]
        rw [mul_pow] at h23
        have hts : t ^ 3 * s = 1 := by
          have h1 := congr_arg (· * (s ^ 2)⁻¹) h23
          simpa [pow_succ, mul_assoc] using h1.symm
        calc
          t ^ 9 = t ^ 9 * (t ^ 3 * s) := by rw [hts, mul_one]
          _ = t ^ 12 * s := by rw [← mul_assoc, ← pow_add]
          _ = s := by rw [ab_T_pow_twelve, one_mul]
      · change zmodHom (Group.Abelianization.of T) ab_T_pow_twelve (sl2ZToZMod12 W) =
          Group.Abelianization.of W
        rw [sl2ZToZMod12_W]
        have hval : zmodHom (Group.Abelianization.of T) ab_T_pow_twelve
            (Multiplicative.ofAdd (10 : ZMod 12)) = (Group.Abelianization.of T) ^ 10 := by
          simpa using zmodHom_ofAdd_natCast (Group.Abelianization.of T) ab_T_pow_twelve 10
        rw [hval]
        set t := Group.Abelianization.of T
        set s := Group.Abelianization.of S
        have h23 : s ^ 2 = (t * s) ^ 3 := by
          rw [← map_mul, ← map_pow, ← map_pow, ← W, S_sq_eq_W_cube]
        rw [mul_pow] at h23
        have hts : t ^ 3 * s = 1 := by
          have h1 := congr_arg (· * (s ^ 2)⁻¹) h23
          simpa [pow_succ, mul_assoc] using h1.symm
        calc
          t ^ 10 = t ^ 9 * t := by rw [pow_succ]
          _ = t ^ 9 * (t ^ 3 * s) * t := by rw [hts, mul_one]
          _ = t ^ 12 * (t * s) := by
            rw [← mul_assoc (t ^ 9), ← pow_add, mul_assoc (t ^ 12), mul_comm s t]
          _ = t * s := by rw [ab_T_pow_twelve, one_mul]
          _ = Group.Abelianization.of W := by simp [t, s, W])
    (by
      apply zmodHom_ext
      simp)

@[simp]
lemma abelianizationSL2ZEquiv_of_T :
    abelianizationSL2ZEquiv (Group.Abelianization.of T) = Multiplicative.ofAdd (1 : ZMod 12) :=
  sl2ZToZMod12_T

@[simp]
lemma abelianizationSL2ZEquiv_of_S :
    abelianizationSL2ZEquiv (Group.Abelianization.of S) = Multiplicative.ofAdd (9 : ZMod 12) :=
  sl2ZToZMod12_S

@[simp]
lemma abelianizationSL2ZEquiv_of_W :
    abelianizationSL2ZEquiv (Group.Abelianization.of W) = Multiplicative.ofAdd (10 : ZMod 12) :=
  sl2ZToZMod12_W

@[simp]
lemma abelianizationSL2ZEquiv_of_neg_one :
    abelianizationSL2ZEquiv (Group.Abelianization.of (-1 : SL2Z)) =
      Multiplicative.ofAdd (6 : ZMod 12) :=
  sl2ZToZMod12_neg_one

/-- Canonical character `PSL₂(ℤ) →* Multiplicative (ZMod 6)` sending
`proj T ↦ 1`, `sBar ↦ 3`, `wBar ↦ 4 = -2`. -/
def psl2ZToZMod6 : PSL2Z →* Multiplicative (ZMod 6) :=
  (Monoid.Coprod.lift
    (zmodHom (Multiplicative.ofAdd (3 : ZMod 6)) (by decide))
    (zmodHom (Multiplicative.ofAdd (4 : ZMod 6)) (by decide))).comp
    psl2ZEquivFreeProduct.toMonoidHom

@[simp]
lemma psl2ZToZMod6_sBar : psl2ZToZMod6 sBar = Multiplicative.ofAdd (3 : ZMod 6) := by
  simp [psl2ZToZMod6, genC2]

@[simp]
lemma psl2ZToZMod6_wBar : psl2ZToZMod6 wBar = Multiplicative.ofAdd (4 : ZMod 6) := by
  simp [psl2ZToZMod6, genC3]

@[simp]
lemma psl2ZToZMod6_proj_T : psl2ZToZMod6 (proj T) = Multiplicative.ofAdd (1 : ZMod 6) := by
  rw [T_eq_W_mul_S_inv, map_mul, map_inv, map_mul, map_inv]
  change psl2ZToZMod6 wBar * (psl2ZToZMod6 sBar)⁻¹ = _
  rw [psl2ZToZMod6_wBar, psl2ZToZMod6_sBar]
  decide

lemma ab_tBar_pow_six : (Group.Abelianization.of (proj T)) ^ 6 = 1 := by
  have ht : Group.Abelianization.of (proj T) =
      Group.Abelianization.of wBar * (Group.Abelianization.of sBar)⁻¹ := by
    rw [T_eq_W_mul_S_inv, map_mul, map_inv, map_mul, map_inv]; rfl
  rw [ht, mul_pow, inv_pow, ← map_pow, ← map_pow]
  have hw6 : wBar ^ 6 = 1 := by
    have h : wBar ^ 6 = (wBar ^ 3) ^ 2 := by rw [← pow_mul]
    rw [h, wBar_cube, one_pow]
  have hs6 : sBar ^ 6 = 1 := by
    have h : sBar ^ 6 = (sBar ^ 2) ^ 3 := by rw [← pow_mul]
    rw [h, sBar_sq, one_pow]
  rw [hw6, hs6, map_one, inv_one, one_mul]

/-- The abelianization of `PSL₂(ℤ)` is isomorphic to `ℤ/6` (sending `[proj T] ↦ 1`). -/
def abelianizationPSL2ZEquiv : Group.Abelianization PSL2Z ≃* Multiplicative (ZMod 6) :=
  MonoidHom.toMulEquiv
    (Group.Abelianization.lift psl2ZToZMod6)
    (zmodHom (Group.Abelianization.of (proj T)) ab_tBar_pow_six)
    (by
      apply Group.Abelianization.hom_ext
      apply MonoidHom.ext
      intro y
      rcases proj_surjective y with ⟨g, rfl⟩
      have hcomp :
          ((zmodHom (Group.Abelianization.of (proj T)) ab_tBar_pow_six).comp
            (Group.Abelianization.lift psl2ZToZMod6)).comp
            (Group.Abelianization.of.comp proj) =
          Group.Abelianization.of.comp proj := by
        apply sl2Z_hom_ext_SW
        · change zmodHom (Group.Abelianization.of (proj T)) ab_tBar_pow_six
            (psl2ZToZMod6 sBar) = Group.Abelianization.of sBar
          rw [psl2ZToZMod6_sBar]
          have hval : zmodHom (Group.Abelianization.of (proj T)) ab_tBar_pow_six
              (Multiplicative.ofAdd (3 : ZMod 6)) = (Group.Abelianization.of (proj T)) ^ 3 := by
            simpa using zmodHom_ofAdd_natCast (Group.Abelianization.of (proj T)) ab_tBar_pow_six 3
          rw [hval]
          have ht : Group.Abelianization.of (proj T) =
              Group.Abelianization.of wBar * (Group.Abelianization.of sBar)⁻¹ := by
            rw [T_eq_W_mul_S_inv, map_mul, map_inv, map_mul, map_inv]; rfl
          rw [ht, mul_pow, inv_pow, ← map_pow, ← map_pow, wBar_cube, map_one, one_mul]
          have hs3 : sBar ^ 3 = sBar := by rw [pow_succ, sBar_sq, one_mul]
          have hsinv : sBar⁻¹ = sBar := inv_eq_of_mul_eq_one_right (by simpa [sq] using sBar_sq)
          rw [hs3, ← map_inv, hsinv]
        · change zmodHom (Group.Abelianization.of (proj T)) ab_tBar_pow_six
            (psl2ZToZMod6 wBar) = Group.Abelianization.of wBar
          rw [psl2ZToZMod6_wBar]
          have hval : zmodHom (Group.Abelianization.of (proj T)) ab_tBar_pow_six
              (Multiplicative.ofAdd (4 : ZMod 6)) = (Group.Abelianization.of (proj T)) ^ 4 := by
            simpa using zmodHom_ofAdd_natCast (Group.Abelianization.of (proj T)) ab_tBar_pow_six 4
          rw [hval]
          have ht : Group.Abelianization.of (proj T) =
              Group.Abelianization.of wBar * (Group.Abelianization.of sBar)⁻¹ := by
            rw [T_eq_W_mul_S_inv, map_mul, map_inv, map_mul, map_inv]; rfl
          rw [ht, mul_pow, inv_pow, ← map_pow, ← map_pow]
          have hw4 : wBar ^ 4 = wBar := by rw [pow_succ, wBar_cube, one_mul]
          have hs4 : sBar ^ 4 = 1 := by
            have h : sBar ^ 4 = (sBar ^ 2) ^ 2 := by rw [← pow_mul]
            rw [h, sBar_sq, one_pow]
          rw [hw4, hs4, map_one, inv_one, mul_one]
      exact DFunLike.congr_fun hcomp g)
    (by
      apply zmodHom_ext
      simp)

@[simp]
lemma abelianizationPSL2ZEquiv_of_T :
    abelianizationPSL2ZEquiv (Group.Abelianization.of (proj T)) =
      Multiplicative.ofAdd (1 : ZMod 6) :=
  psl2ZToZMod6_proj_T

@[simp]
lemma abelianizationPSL2ZEquiv_of_sBar :
    abelianizationPSL2ZEquiv (Group.Abelianization.of sBar) =
      Multiplicative.ofAdd (3 : ZMod 6) :=
  psl2ZToZMod6_sBar

@[simp]
lemma abelianizationPSL2ZEquiv_of_wBar :
    abelianizationPSL2ZEquiv (Group.Abelianization.of wBar) =
      Multiplicative.ofAdd (4 : ZMod 6) :=
  psl2ZToZMod6_wBar

/-! ### 5. Artin 3-strand braid group `B₃` and exact epimorphism `B₃ → SL₂(ℤ)` -/

/-- The single Artin braid relator `σ₁ σ₂ σ₁ (σ₂ σ₁ σ₂)⁻¹` in `FreeGroup (Fin 2)`. -/
def artinB3Rel : FreeGroup (Fin 2) :=
  FreeGroup.of 0 * FreeGroup.of 1 * FreeGroup.of 0 *
    (FreeGroup.of 1 * FreeGroup.of 0 * FreeGroup.of 1)⁻¹

/-- The 3-strand Artin braid group `B₃ = ⟨σ₁, σ₂ | σ₁ σ₂ σ₁ = σ₂ σ₁ σ₂⟩`. -/
abbrev ArtinB3 : Type := PresentedGroup ({artinB3Rel} : Set (FreeGroup (Fin 2)))

/-- First Artin braid generator `σ₁ ∈ B₃`. -/
def sigma1 : ArtinB3 := PresentedGroup.of (0 : Fin 2)

/-- Second Artin braid generator `σ₂ ∈ B₃`. -/
def sigma2 : ArtinB3 := PresentedGroup.of (1 : Fin 2)

/-- The Artin braid relation `σ₁ σ₂ σ₁ = σ₂ σ₁ σ₂` in `B₃`. -/
theorem braid_rel : sigma1 * sigma2 * sigma1 = sigma2 * sigma1 * sigma2 := by
  apply PresentedGroup.mk_eq_mk_of_mul_inv_mem
  rfl

/-- The Garside half-twist `Δ = σ₁ σ₂ σ₁ ∈ B₃`. -/
def garsideDelta : ArtinB3 := sigma1 * sigma2 * sigma1

lemma garsideDelta_eq_alt : garsideDelta = sigma2 * sigma1 * sigma2 :=
  braid_rel

/-- `Δ² = (σ₁ σ₂)³` in `B₃`. -/
theorem garsideDelta_sq_eq_cube : garsideDelta ^ 2 = (sigma1 * sigma2) ^ 3 := by
  calc
    garsideDelta ^ 2 = (sigma1 * sigma2 * sigma1) * (sigma1 * sigma2 * sigma1) := sq _
    _ = (sigma1 * sigma2 * sigma1) * (sigma2 * sigma1 * sigma2) := by rw [braid_rel]
    _ = (sigma1 * sigma2) ^ 3 := by rw [pow_succ, sq]; group

lemma garsideDelta_mul_sigma1 : garsideDelta * sigma1 = sigma2 * garsideDelta := by
  calc
    garsideDelta * sigma1 = (sigma2 * sigma1 * sigma2) * sigma1 := by rw [garsideDelta_eq_alt]
    _ = sigma2 * (sigma1 * sigma2 * sigma1) := by group
    _ = sigma2 * garsideDelta := rfl

lemma garsideDelta_mul_sigma2 : garsideDelta * sigma2 = sigma1 * garsideDelta := by
  calc
    garsideDelta * sigma2 = (sigma1 * sigma2 * sigma1) * sigma2 := rfl
    _ = sigma1 * (sigma2 * sigma1 * sigma2) := by group
    _ = sigma1 * garsideDelta := by rw [garsideDelta_eq_alt]

lemma garsideDelta_sq_mul_sigma1 : garsideDelta ^ 2 * sigma1 = sigma1 * garsideDelta ^ 2 := by
  rw [sq, mul_assoc, garsideDelta_mul_sigma1, ← mul_assoc, garsideDelta_mul_sigma2, mul_assoc]

lemma garsideDelta_sq_mul_sigma2 : garsideDelta ^ 2 * sigma2 = sigma2 * garsideDelta ^ 2 := by
  rw [sq, mul_assoc, garsideDelta_mul_sigma2, ← mul_assoc, garsideDelta_mul_sigma1, mul_assoc]

/-- The full twist `Δ² = (σ₁ σ₂)³` lies in the center of `B₃`. -/
theorem garsideDelta_sq_mem_center : garsideDelta ^ 2 ∈ Subgroup.center ArtinB3 := by
  rw [Subgroup.mem_center_iff]
  intro g
  have hmem : g ∈ Subgroup.centralizer ({garsideDelta ^ 2} : Set ArtinB3) := by
    have htop := PresentedGroup.closure_range_of ({artinB3Rel} : Set (FreeGroup (Fin 2)))
    have hle : Subgroup.closure
        (Set.range (PresentedGroup.of : Fin 2 → ArtinB3)) ≤
        Subgroup.centralizer ({garsideDelta ^ 2} : Set ArtinB3) := by
      rw [Subgroup.closure_le]
      rintro _ ⟨i, rfl⟩
      simp only [SetLike.mem_coe, Subgroup.mem_centralizer_iff, Set.mem_singleton_iff]
      rintro _ rfl
      fin_cases i
      · exact garsideDelta_sq_mul_sigma1
      · exact garsideDelta_sq_mul_sigma2
    rw [htop] at hle
    exact hle trivial
  exact (Subgroup.mem_centralizer_iff.mp hmem (garsideDelta ^ 2) rfl).symm

/-- `Δ⁴` lies in the center of `B₃`. -/
theorem garsideDelta_pow_four_mem_center : garsideDelta ^ 4 ∈ Subgroup.center ArtinB3 := by
  have h : garsideDelta ^ 4 = (garsideDelta ^ 2) ^ 2 := by rw [← pow_mul]
  rw [h]
  exact Subgroup.pow_mem _ garsideDelta_sq_mem_center 2

instance normal_zpowers_garsideDelta_sq : (Subgroup.zpowers (garsideDelta ^ 2)).Normal :=
  Subgroup.normal_of_le_center (Subgroup.zpowers_le.mpr garsideDelta_sq_mem_center)

instance normal_zpowers_garsideDelta_pow_four : (Subgroup.zpowers (garsideDelta ^ 4)).Normal :=
  Subgroup.normal_of_le_center (Subgroup.zpowers_le.mpr garsideDelta_pow_four_mem_center)

lemma artinB3_hom_ext {G : Type*} [Group G] {φ ψ : ArtinB3 →* G}
    (h1 : φ sigma1 = ψ sigma1) (h2 : φ sigma2 = ψ sigma2) : φ = ψ := by
  apply MonoidHom.eq_of_eqOn_dense
    (PresentedGroup.closure_range_of ({artinB3Rel} : Set (FreeGroup (Fin 2))))
  rintro _ ⟨i, rfl⟩
  fin_cases i
  · exact h1
  · exact h2

/-- Canonical homomorphism `B₃ →* SL₂(ℤ)` sending `σ₁ ↦ A = [[1, 1], [0, 1]]` and
`σ₂ ↦ B = [[1, 0], [-1, 1]]`. -/
def artinB3ToSL2Z : ArtinB3 →* SL2Z :=
  PresentedGroup.toGroup (f := fun i : Fin 2 => if i = 0 then A else B) <| by
    intro r hr
    rcases hr with rfl
    simp [artinB3Rel, braid_rel_SL2Z]

@[simp]
lemma artinB3ToSL2Z_sigma1 : artinB3ToSL2Z sigma1 = A := by
  simp [artinB3ToSL2Z, sigma1]

@[simp]
lemma artinB3ToSL2Z_sigma2 : artinB3ToSL2Z sigma2 = B := by
  simp [artinB3ToSL2Z, sigma2]

@[simp]
lemma artinB3ToSL2Z_garsideDelta : artinB3ToSL2Z garsideDelta = S⁻¹ := by
  simp [garsideDelta, A_mul_B_mul_A_eq_S_inv]

@[simp]
lemma artinB3ToSL2Z_garsideDelta_sq : artinB3ToSL2Z (garsideDelta ^ 2) = -1 := by
  rw [map_pow, artinB3ToSL2Z_garsideDelta, inv_pow, S_sq, inv_neg, inv_one]

@[simp]
lemma artinB3ToSL2Z_garsideDelta_pow_four : artinB3ToSL2Z (garsideDelta ^ 4) = 1 := by
  have h : garsideDelta ^ 4 = (garsideDelta ^ 2) ^ 2 := by rw [← pow_mul]
  rw [h, map_pow, artinB3ToSL2Z_garsideDelta_sq, neg_one_sq_SL2Z]

lemma artinB3ToSL2Z_surjective : Function.Surjective artinB3ToSL2Z := by
  rw [← MonoidHom.range_eq_top, eq_top_iff, ← SL2Z_generated_by_A_B, Subgroup.closure_le]
  intro x hx
  rcases hx with rfl | rfl
  · exact ⟨sigma1, artinB3ToSL2Z_sigma1⟩
  · exact ⟨sigma2, artinB3ToSL2Z_sigma2⟩

/-- Inverse homomorphism `SL₂(ℤ) →* B₃ / ⟨Δ⁴⟩` constructed via `sl2ZLiftOfBraid`. -/
def sl2ZToArtinB3Quot4 : SL2Z →* ArtinB3 ⧸ Subgroup.zpowers (garsideDelta ^ 4) :=
  sl2ZLiftOfBraid
    (QuotientGroup.mk' (Subgroup.zpowers (garsideDelta ^ 4)) sigma1)
    (QuotientGroup.mk' (Subgroup.zpowers (garsideDelta ^ 4)) sigma2)
    (by simp only [← map_mul, braid_rel])
    (by
      rw [← map_mul, ← map_mul, ← map_pow]
      change QuotientGroup.mk' (Subgroup.zpowers (garsideDelta ^ 4)) (garsideDelta ^ 4) = 1
      rw [← MonoidHom.mem_ker, QuotientGroup.ker_mk']
      exact Subgroup.mem_zpowers _)

/-- The canonical epimorphism `B₃ →* SL₂(ℤ)` is surjective with exact kernel `⟨Δ⁴⟩`. -/
theorem artinB3ToSL2Z_surjective_ker :
    Function.Surjective artinB3ToSL2Z ∧
      artinB3ToSL2Z.ker = Subgroup.zpowers (garsideDelta ^ 4) := by
  refine ⟨artinB3ToSL2Z_surjective, le_antisymm ?_ ?_⟩
  · have hcomp :
        sl2ZToArtinB3Quot4.comp artinB3ToSL2Z =
          QuotientGroup.mk' (Subgroup.zpowers (garsideDelta ^ 4)) := by
      apply artinB3_hom_ext
      · simp [sl2ZToArtinB3Quot4]
      · simp [sl2ZToArtinB3Quot4]
    intro x hx
    rw [MonoidHom.mem_ker] at hx
    have hq : QuotientGroup.mk' (Subgroup.zpowers (garsideDelta ^ 4)) x = 1 := by
      rw [← hcomp]
      simp [hx]
    rwa [← QuotientGroup.ker_mk' (Subgroup.zpowers (garsideDelta ^ 4)), MonoidHom.mem_ker]
  · rw [Subgroup.zpowers_le, MonoidHom.mem_ker]
    exact artinB3ToSL2Z_garsideDelta_pow_four

/-- Exact quotient isomorphism `B₃ / ⟨Δ⁴⟩ ≃* SL₂(ℤ)`. -/
def artinB3QuotEquivSL2Z : ArtinB3 ⧸ Subgroup.zpowers (garsideDelta ^ 4) ≃* SL2Z :=
  MonoidHom.toMulEquiv
    (QuotientGroup.lift (Subgroup.zpowers (garsideDelta ^ 4)) artinB3ToSL2Z <| by
      intro x hx
      rw [artinB3ToSL2Z_surjective_ker.2]
      exact hx)
    sl2ZToArtinB3Quot4
    (by
      apply QuotientGroup.monoidHom_ext
      apply artinB3_hom_ext
      · simp [sl2ZToArtinB3Quot4]
      · simp [sl2ZToArtinB3Quot4])
    (by
      apply sl2Z_hom_ext_AB
      · simp [sl2ZToArtinB3Quot4]
      · simp [sl2ZToArtinB3Quot4])

/-- Canonical epimorphism `B₃ →* PSL₂(ℤ)`. -/
def artinB3ToPSL2Z : ArtinB3 →* PSL2Z :=
  proj.comp artinB3ToSL2Z

lemma artinB3ToPSL2Z_surjective : Function.Surjective artinB3ToPSL2Z :=
  proj_surjective.comp artinB3ToSL2Z_surjective

/-- Inverse homomorphism `PSL₂(ℤ) →* B₃ / ⟨Δ²⟩` via `PSL₂(ℤ) ≃* (ℤ/2) ∗ (ℤ/3)`. -/
def psl2ZToArtinB3Quot2 : PSL2Z →* ArtinB3 ⧸ Subgroup.zpowers (garsideDelta ^ 2) :=
  let q := QuotientGroup.mk' (Subgroup.zpowers (garsideDelta ^ 2))
  (Monoid.Coprod.lift
    (zmodHom (q garsideDelta)⁻¹ (by
      rw [inv_pow, ← map_pow, inv_eq_one, ← MonoidHom.mem_ker, QuotientGroup.ker_mk']
      exact Subgroup.mem_zpowers _))
    (zmodHom (q (sigma1 * sigma2))⁻¹ (by
      rw [inv_pow, ← map_pow, ← garsideDelta_sq_eq_cube, inv_eq_one, ← MonoidHom.mem_ker,
        QuotientGroup.ker_mk']
      exact Subgroup.mem_zpowers _))).comp psl2ZEquivFreeProduct.toMonoidHom

@[simp]
lemma psl2ZToArtinB3Quot2_sBar :
    psl2ZToArtinB3Quot2 sBar =
      (QuotientGroup.mk' (Subgroup.zpowers (garsideDelta ^ 2)) garsideDelta)⁻¹ := by
  simp [psl2ZToArtinB3Quot2, genC2]

@[simp]
lemma psl2ZToArtinB3Quot2_wBar :
    psl2ZToArtinB3Quot2 wBar =
      (QuotientGroup.mk' (Subgroup.zpowers (garsideDelta ^ 2)) (sigma1 * sigma2))⁻¹ := by
  simp [psl2ZToArtinB3Quot2, genC3]

private lemma psl2ZToArtinB3Quot2_comp :
    psl2ZToArtinB3Quot2.comp artinB3ToPSL2Z =
      QuotientGroup.mk' (Subgroup.zpowers (garsideDelta ^ 2)) := by
  apply artinB3_hom_ext
  · simp only [MonoidHom.comp_apply, artinB3ToPSL2Z, artinB3ToSL2Z_sigma1]
    rw [A_eq_W_mul_S_inv, map_mul, map_inv, map_mul, map_inv]
    change psl2ZToArtinB3Quot2 wBar * (psl2ZToArtinB3Quot2 sBar)⁻¹ = _
    rw [psl2ZToArtinB3Quot2_wBar, psl2ZToArtinB3Quot2_sBar, inv_inv, ← map_inv, ← map_mul]
    congr 1
    dsimp [garsideDelta]
    group
  · simp only [MonoidHom.comp_apply, artinB3ToPSL2Z, artinB3ToSL2Z_sigma2]
    rw [B_eq_S_inv_mul_W, map_mul, map_inv, map_mul, map_inv]
    change (psl2ZToArtinB3Quot2 sBar)⁻¹ * psl2ZToArtinB3Quot2 wBar = _
    rw [psl2ZToArtinB3Quot2_sBar, psl2ZToArtinB3Quot2_wBar, inv_inv, ← map_inv, ← map_mul]
    congr 1
    have h : garsideDelta * (sigma1 * sigma2)⁻¹ = sigma2 := by
      rw [garsideDelta_eq_alt]
      group
    exact h

/-- The canonical epimorphism `B₃ →* PSL₂(ℤ)` is surjective with exact kernel `⟨Δ²⟩`. -/
theorem ker_artinB3ToPSL2Z : artinB3ToPSL2Z.ker = Subgroup.zpowers (garsideDelta ^ 2) := by
  apply le_antisymm
  · intro x hx
    rw [MonoidHom.mem_ker] at hx
    have hq : QuotientGroup.mk' (Subgroup.zpowers (garsideDelta ^ 2)) x = 1 := by
      rw [← psl2ZToArtinB3Quot2_comp]
      simp [hx]
    rwa [← QuotientGroup.ker_mk' (Subgroup.zpowers (garsideDelta ^ 2)), MonoidHom.mem_ker]
  · rw [Subgroup.zpowers_le, MonoidHom.mem_ker]
    simp [artinB3ToPSL2Z, proj_neg_one]

/-- Exact quotient isomorphism `B₃ / ⟨Δ²⟩ ≃* PSL₂(ℤ)`. -/
def artinB3QuotCenterEquivPSL2Z : ArtinB3 ⧸ Subgroup.zpowers (garsideDelta ^ 2) ≃* PSL2Z :=
  MonoidHom.toMulEquiv
    (QuotientGroup.lift (Subgroup.zpowers (garsideDelta ^ 2)) artinB3ToPSL2Z <| by
      intro x hx
      rw [ker_artinB3ToPSL2Z]
      exact hx)
    psl2ZToArtinB3Quot2
    (by
      apply QuotientGroup.monoidHom_ext
      exact psl2ZToArtinB3Quot2_comp)
    (by
      apply MonoidHom.ext
      intro y
      rcases artinB3ToPSL2Z_surjective y with ⟨x, rfl⟩
      have hx := DFunLike.congr_fun psl2ZToArtinB3Quot2_comp x
      simp only [MonoidHom.comp_apply, MonoidHom.id_apply] at hx ⊢
      rw [hx]
      rfl)

end ExoticS4.ModularGroupPresentation
