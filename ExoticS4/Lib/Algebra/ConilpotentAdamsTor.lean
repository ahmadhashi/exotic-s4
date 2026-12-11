/-
Adams operations `Ψ_s`, convolution log/exp on conilpotent bialgebras (Paper F Lemma 6.5),
and the Laurent-Tor determinant formula `|det A|` (Paper F Theorem 6.1).
-/
module

public import ExoticS4.Lib.Algebra.ConilpotentCoalgebra
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient
public import Mathlib.RingTheory.Bialgebra.Convolution
public import Mathlib.RingTheory.Binomial
public import Mathlib.RingTheory.PowerSeries.Binomial
public import Mathlib.RingTheory.PowerSeries.Log
public import Mathlib.RingTheory.PowerSeries.Substitution

/-!
# Adams operations on conilpotent bialgebras and the Laurent-Tor determinant formula

This pure-Mathlib module formalizes both algebraic pillars of Paper F §6 (Lemma 6.5 and
Theorem 6.1; `blueprint/notes-F-companion.md` §F.11–F.12):

1. **Convolution powers, power-series functional calculus, and Adams operations `Ψ_s`
   (Paper F Lemma 6.5)**:
   * For any connected-filtered bialgebra `(H, F)` and any linear endomorphism `f : H →ₗ[k] H`
     with `f 1 = 0`, the convolution powers `f^{* j}` vanish on `F.fil (j - 1)` for all `j ≥ 1`.
   * Pointwise evaluation `convEval F P f hf` defines a `k`-algebra homomorphism
     `convEvalAlgHom F f hf : PowerSeries k →ₐ[k] WithConv (H →ₗ[k] H)` respecting formal
     substitution (`convEval_subst`).
   * Over any `ℚ`-algebra `k`, the generalized Adams operations `adamsOp F s` (`s : ℚ`) satisfy
     `Ψ_0 = η ∘ ε`, `Ψ_1 = id`, `Ψ_n = id^{* n}`, `Ψ_{-1}` is the convolution inverse of `id`
     (Takeuchi's antipode), `Ψ_{s + t} = Ψ_s ⋆ Ψ_t`, and `Ψ_s = convExp (s • convLog)`.
   * When `H` is commutative, `Ψ_s` is an algebra endomorphism satisfying `Ψ_s ∘ Ψ_t = Ψ_{s * t}`,
     so every `Ψ_d` (`d ≠ 0`) is bijective with explicit inverse `Ψ_{d⁻¹}` (Paper F Lemma 6.5).
   * When `H` is commutative and cocommutative, `Ψ_s` is a bialgebra endomorphism (`Ψ_d` is a
     `BialgEquiv` for `d ≠ 0`), and `convLog` lands in `primitives k H`.

2. **Laurent-Tor determinant formula `|det A|` (Paper F Theorem 6.1)**:
   * For `L_r := AddMonoidAlgebra k (Fin r → ℤ)` and `A : Matrix (Fin r) (Fin r) ℤ` with
     `A.det ≠ 0`, the quotient `(Fin r → ℤ) ⧸ range A.mulVecLin` is finite of cardinality
     `A.det.natAbs`.
   * Under `laurentPullback k A`, `L_r` is a free (hence flat) `L_r`-module of rank `A.det.natAbs`,
     so all higher Tor / resolution homology vanishes, while the augmented fiber
     `L_r ⊗_{[A]^*} k ≃ L_r ⧸ Ideal.map [A]^* I_aug ≃ k[ℤ^r / A ℤ^r]` has rank `A.det.natAbs`.
   * Product stability: on `L_r ⊗[k] H`, combining `laurentPullback k A` with any algebra
     automorphism `Φ : H ≃ₐ[k] H` (in particular `Ψ_d` for `d ≠ 0` on a commutative conilpotent
     bialgebra `H`) yields a free, flat self-module of rank `A.det.natAbs` whose augmented fiber
     also has rank `A.det.natAbs`.
-/

@[expose] public noncomputable section

namespace ExoticS4.ConilpotentAdamsTor

open TensorProduct Coalgebra Bialgebra WithConv
open ExoticS4.ConilpotentCoalgebra
open scoped Polynomial PowerSeries

/-! ### Section 1: Polynomial identity principle over `ℚ`-modules -/

section RatPolyIdentity

/-- The `j`-th binomial polynomial `X (X - 1) ⋯ (X - j + 1) / j!` in `ℚ[X]`. -/
def binomPoly (j : ℕ) : ℚ[X] :=
  (j.factorial : ℚ)⁻¹ • descPochhammer ℚ j

theorem binomPoly_eval (j : ℕ) (s : ℚ) :
    (binomPoly j).eval s = Ring.choose s j := by
  rw [binomPoly, Polynomial.eval_smul, smul_eq_mul, Ring.choose_eq_smul, smul_eq_mul]
  congr 1
  induction j with
  | zero => simp
  | succ j ih =>
    rw [descPochhammer_succ_right, descPochhammer_succ_right, Polynomial.eval_mul,
      Polynomial.smeval_mul, ih, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast,
      Polynomial.smeval_sub, Polynomial.smeval_X, Polynomial.smeval_natCast, pow_one, pow_zero,
      nsmul_eq_mul, mul_one]

theorem binomPoly_natDegree (j : ℕ) : (binomPoly j).natDegree = j := by
  have hne : (j.factorial : ℚ)⁻¹ ≠ 0 :=
    inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j))
  rw [binomPoly, Polynomial.smul_eq_C_mul, Polynomial.natDegree_C_mul hne,
    descPochhammer_natDegree]

theorem binomPoly_leadingCoeff (j : ℕ) :
    (binomPoly j).leadingCoeff = (j.factorial : ℚ)⁻¹ := by
  rw [binomPoly, Polynomial.smul_eq_C_mul, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
    (monic_descPochhammer ℚ j).leadingCoeff, mul_one]

/-- Every polynomial `p : ℚ[X]` of degree `< d` is a `ℚ`-linear combination of
`binomPoly 0, ..., binomPoly (d - 1)`. -/
theorem exists_binomPoly_decomp :
    ∀ d : ℕ, ∀ p : ℚ[X], p = 0 ∨ p.natDegree < d →
      ∃ a : ℕ → ℚ, p = ∑ j ∈ Finset.range d, a j • binomPoly j
  | 0, p, hp => by
    rcases hp with rfl | hlt
    · exact ⟨fun _ => 0, by simp⟩
    · exact absurd hlt (Nat.not_lt_zero _)
  | d + 1, p, hp => by
    by_cases hlt : p = 0 ∨ p.natDegree < d
    · obtain ⟨a, ha⟩ := exists_binomPoly_decomp d p hlt
      refine ⟨fun j => if j < d then a j else 0, ?_⟩
      rw [Finset.sum_range_succ, ha]
      simp only [lt_irrefl, ↓reduceIte, zero_smul, add_zero]
      refine Finset.sum_congr rfl fun j hj => ?_
      simp [Finset.mem_range.mp hj]
    · push Not at hlt
      have hdeg : p.natDegree = d := by
        rcases hp with h0 | hle
        · exact absurd h0 hlt.1
        · omega
      let c : ℚ := p.leadingCoeff * (d.factorial : ℚ)
      have hc : c ≠ 0 := by
        intro hc
        have hf : (d.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d)
        exact hlt.1 (Polynomial.leadingCoeff_eq_zero.mp ((mul_eq_zero.mp hc).resolve_right hf))
      let q : ℚ[X] := p - c • binomPoly d
      have hq : q = 0 ∨ q.natDegree < d := by
        by_cases hq0 : q = 0
        · exact Or.inl hq0
        · refine Or.inr ?_
          have hlead : (c • binomPoly d).leadingCoeff = p.leadingCoeff := by
            rw [Polynomial.smul_eq_C_mul, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
              binomPoly_leadingCoeff]
            dsimp [c]
            rw [mul_assoc, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d)),
              mul_one]
          have hdeg_c : (c • binomPoly d).natDegree = d := by
            rw [Polynomial.smul_eq_C_mul, Polynomial.natDegree_C_mul hc, binomPoly_natDegree]
          have hne_c : c • binomPoly d ≠ 0 := by
            intro h0
            rw [h0, Polynomial.leadingCoeff_zero] at hlead
            exact hlt.1 (Polynomial.leadingCoeff_eq_zero.mp hlead.symm)
          have hdeg_eq : p.degree = (c • binomPoly d).degree := by
            rw [Polynomial.degree_eq_natDegree hlt.1, Polynomial.degree_eq_natDegree hne_c,
              hdeg, hdeg_c]
          have hlt_deg : q.degree < p.degree :=
            Polynomial.degree_sub_lt_left hdeg_eq hlt.1 hlead.symm
          rw [Polynomial.degree_eq_natDegree hq0, Polynomial.degree_eq_natDegree hlt.1, hdeg,
            Nat.cast_lt] at hlt_deg
          exact hlt_deg
      obtain ⟨a, ha⟩ := exists_binomPoly_decomp d q hq
      refine ⟨fun j => if j < d then a j else c, ?_⟩
      rw [Finset.sum_range_succ]
      simp only [lt_irrefl, ↓reduceIte]
      have hsum : ∑ j ∈ Finset.range d, (if j < d then a j else c) • binomPoly j = q := by
        rw [ha]
        refine Finset.sum_congr rfl fun j hj => ?_
        simp [Finset.mem_range.mp hj]
      rw [hsum]
      dsimp [q]
      abel

/-- Binomial-basis vanishing over any `ℚ`-module: if `∑_{j < d} choose(n, j) • v_j = 0` for all
`n : ℕ`, then `v_j = 0` for all `j < d`. -/
theorem binom_sum_eq_zero_of_nat {M : Type*} [AddCommGroup M] [Module ℚ M]
    (d : ℕ) (v : ℕ → M)
    (h : ∀ n : ℕ, ∑ j ∈ Finset.range d, Ring.choose (n : ℚ) j • v j = 0) :
    ∀ j < d, v j = 0 := by
  intro j hj
  induction j using Nat.strong_induction_on with
  | ind m ih =>
    have hm := h m
    have hsplit :
        ∑ i ∈ Finset.range d, Ring.choose (m : ℚ) i • v i = v m := by
      rw [Finset.sum_eq_single m]
      · rw [Ring.choose_natCast, Nat.choose_self, Nat.cast_one, one_smul]
      · intro i hi hne
        have hi' : i < d := Finset.mem_range.mp hi
        by_cases hilt : i < m
        · rw [ih i hilt hi', smul_zero]
        · have hgt : m < i := by omega
          rw [Ring.choose_natCast, Nat.choose_eq_zero_of_lt hgt, Nat.cast_zero, zero_smul]
      · intro hm_not
        exact absurd (Finset.mem_range.mpr hj) hm_not
    rwa [hsplit] at hm

/-- Polynomial identity principle over any `ℚ`-module: a finite polynomial-weighted sum
`s ↦ ∑ i ∈ S, (p i).eval s • v i` vanishing at all `n : ℕ` vanishes identically on `ℚ`. -/
theorem ratPolyFun_eq_zero_of_nat {M : Type*} [AddCommGroup M] [Module ℚ M]
    {ι : Type*} (S : Finset ι) (p : ι → ℚ[X]) (v : ι → M)
    (h : ∀ n : ℕ, ∑ i ∈ S, (p i).eval (n : ℚ) • v i = 0) :
    ∀ s : ℚ, ∑ i ∈ S, (p i).eval s • v i = 0 := by
  classical
  let d : ℕ := S.sup (fun i => (p i).natDegree + 1)
  have hdeg : ∀ i ∈ S, p i = 0 ∨ (p i).natDegree < d := by
    intro i hi
    right
    have hle : (p i).natDegree + 1 ≤ d := Finset.le_sup (f := fun i => (p i).natDegree + 1) hi
    omega
  let a : ι → ℕ → ℚ := fun i =>
    if hi : i ∈ S then (exists_binomPoly_decomp d (p i) (hdeg i hi)).choose else fun _ => 0
  have hpa : ∀ i ∈ S, p i = ∑ j ∈ Finset.range d, a i j • binomPoly j := by
    intro i hi
    simp only [a, hi, ↓reduceDIte]
    exact (exists_binomPoly_decomp d (p i) (hdeg i hi)).choose_spec
  let w : ℕ → M := fun j => ∑ i ∈ S, a i j • v i
  have hrew : ∀ s : ℚ,
      ∑ i ∈ S, (p i).eval s • v i = ∑ j ∈ Finset.range d, Ring.choose s j • w j := by
    intro s
    calc
      ∑ i ∈ S, (p i).eval s • v i
          = ∑ i ∈ S, (∑ j ∈ Finset.range d, a i j * Ring.choose s j) • v i := by
            refine Finset.sum_congr rfl fun i hi => ?_
            rw [hpa i hi]
            change Polynomial.evalRingHom s _ • v i = _
            rw [map_sum]
            congr 1
            refine Finset.sum_congr rfl fun j _ => ?_
            change (a i j • binomPoly j).eval s = _
            rw [Polynomial.eval_smul, smul_eq_mul, binomPoly_eval]
      _ = ∑ i ∈ S, ∑ j ∈ Finset.range d, (a i j * Ring.choose s j) • v i := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_smul ..
      _ = ∑ j ∈ Finset.range d, ∑ i ∈ S, Ring.choose s j • (a i j • v i) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
            rw [mul_comm, mul_smul]
      _ = ∑ j ∈ Finset.range d, Ring.choose s j • w j := by
            refine Finset.sum_congr rfl fun j _ => (Finset.smul_sum).symm
  have hw : ∀ j < d, w j = 0 :=
    binom_sum_eq_zero_of_nat d w (fun n => by rw [← hrew (n : ℚ)]; exact h n)
  intro s
  rw [hrew s]
  exact Finset.sum_eq_zero fun j hj => by rw [hw j (Finset.mem_range.mp hj), smul_zero]

/-- Coefficient uniqueness for polynomial functions `ℚ → M` valued in any `ℚ`-module `M`. -/
theorem poly_sum_coeff_eq_zero {M : Type*} [AddCommGroup M] [Module ℚ M]
    (d : ℕ) (v : ℕ → M)
    (h : ∀ s : ℚ, ∑ j ∈ Finset.range d, s ^ j • v j = 0) :
    ∀ j < d, v j = 0 := by
  induction d generalizing v with
  | zero =>
    intro j hj
    exact absurd hj (Nat.not_lt_zero _)
  | succ d ih =>
    have hv0 : v 0 = 0 := by
      have h0 := h 0
      rw [Finset.sum_range_succ'] at h0
      simp only [pow_zero, one_smul, zero_pow (Nat.succ_ne_zero _), zero_smul,
        Finset.sum_const_zero, zero_add] at h0
      exact h0
    have hshift : ∀ s : ℚ, ∑ j ∈ Finset.range d, s ^ j • v (j + 1) = 0 := by
      intro s
      by_cases hs : s = 0
      · subst hs
        have hpos : ∀ n : ℕ, ∑ j ∈ Finset.range d, ((n + 1 : ℕ) : ℚ) ^ j • v (j + 1) = 0 := by
          intro n
          have hn := h ((n + 1 : ℕ) : ℚ)
          rw [Finset.sum_range_succ', hv0, smul_zero, add_zero] at hn
          have hne : ((n + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
          have hmul : ((n + 1 : ℕ) : ℚ) •
              (∑ j ∈ Finset.range d, ((n + 1 : ℕ) : ℚ) ^ j • v (j + 1)) = 0 := by
            rw [Finset.smul_sum]
            convert hn using 2 with j _
            rw [← mul_smul, ← pow_succ']
          have := congr_arg (((n + 1 : ℕ) : ℚ)⁻¹ • ·) hmul
          rwa [inv_smul_smul₀ hne, smul_zero] at this
        have hnat : ∀ n : ℕ, ∑ j ∈ Finset.range d,
            ((Polynomial.X + 1 : ℚ[X]) ^ j).eval (n : ℚ) • v (j + 1) = 0 := by
          intro n
          convert hpos n using 2 with j _
          simp [Nat.cast_add]
        have hall := ratPolyFun_eq_zero_of_nat (Finset.range d)
          (fun j => (Polynomial.X + 1 : ℚ[X]) ^ j) (fun j => v (j + 1)) hnat (-1)
        simpa using hall
      · have hsn := h s
        rw [Finset.sum_range_succ', hv0, smul_zero, add_zero] at hsn
        have hmul : s • (∑ j ∈ Finset.range d, s ^ j • v (j + 1)) = 0 := by
          rw [Finset.smul_sum]
          convert hsn using 2 with j _
          rw [← mul_smul, ← pow_succ']
        have := congr_arg (s⁻¹ • ·) hmul
        rwa [inv_smul_smul₀ hs, smul_zero] at this
    intro j hj
    cases j with
    | zero => exact hv0
    | succ j => exact ih (fun i => v (i + 1)) hshift j (Nat.lt_of_succ_lt_succ hj)

/-- If two polynomial sums `ℚ → M` agree everywhere, all their coefficients coincide. -/
theorem poly_sum_coeff_eq {M : Type*} [AddCommGroup M] [Module ℚ M]
    (d : ℕ) (v w : ℕ → M)
    (h : ∀ s : ℚ, ∑ j ∈ Finset.range d, s ^ j • v j = ∑ j ∈ Finset.range d, s ^ j • w j) :
    ∀ j < d, v j = w j := by
  intro j hj
  have hsub : ∀ s : ℚ, ∑ i ∈ Finset.range d, s ^ i • (v i - w i) = 0 := by
    intro s
    simp_rw [smul_sub, Finset.sum_sub_distrib, h s, sub_self]
  exact sub_eq_zero.mp (poly_sum_coeff_eq_zero d (fun i => v i - w i) hsub j hj)

/-- Reindexing a double sum over `range N × range N` by total degree `i + j < 2 * N`. -/
private theorem sum_range_mul_eq_sum_antidiagonal {M : Type*} [AddCommMonoid M]
    (N : ℕ) (g : ℕ → ℕ → M) :
    ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, g i j =
      ∑ m ∈ Finset.range (2 * N), ∑ p ∈ Finset.antidiagonal m,
        if p.1 < N ∧ p.2 < N then g p.1 p.2 else 0 := by
  rw [← Finset.sum_product']
  symm
  rw [Finset.sum_sigma', Finset.sum_ite, Finset.sum_const_zero, add_zero]
  refine Finset.sum_nbij (fun q => q.2) ?_ ?_ ?_ ?_
  · intro q hq
    rw [Finset.mem_filter] at hq
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
    exact hq.2
  · rintro ⟨m₁, p₁⟩ hq₁ ⟨m₂, p₂⟩ hq₂ heq
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_sigma] at hq₁ hq₂
    dsimp at heq
    subst heq
    have hm1 : p₁.1 + p₁.2 = m₁ := Finset.mem_antidiagonal.mp hq₁.1.2
    have hm2 : p₁.1 + p₁.2 = m₂ := Finset.mem_antidiagonal.mp hq₂.1.2
    have hm : m₁ = m₂ := hm1.symm.trans hm2
    subst hm
    rfl
  · intro p hp
    rw [Finset.mem_coe, Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp
    refine ⟨⟨p.1 + p.2, p⟩, ?_, rfl⟩
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_sigma, Finset.mem_range,
      Finset.mem_antidiagonal]
    dsimp
    exact ⟨⟨by omega, rfl⟩, hp⟩
  · intro _ _
    rfl

end RatPolyIdentity

/-! ### Section 2: Convolution powers and local nilpotency on connected-filtered bialgebras -/

section ConvolutionPowers

variable (k H : Type*) [CommRing k] [Ring H] [Bialgebra k H]

/-- The `j`-th convolution power `J^{* j}` of the augmentation projection `augProjEnd k H`. -/
def augProjPow (j : ℕ) : H →ₗ[k] H :=
  (toConv (augProjEnd k H) ^ j).ofConv

variable {k H}

@[simp]
theorem augProjPow_zero :
    augProjPow k H 0 = Algebra.linearMap k H ∘ₗ Coalgebra.counit :=
  rfl

@[simp]
theorem augProjPow_one :
    augProjPow k H 1 = augProjEnd k H := by
  simp [augProjPow]

theorem augProjPow_zero_apply (x : H) :
    augProjPow k H 0 x = algebraMap k H (Coalgebra.counit (R := k) x) :=
  rfl

theorem toConv_id_eq_one_add_augProjEnd :
    toConv (LinearMap.id : H →ₗ[k] H) = 1 + toConv (augProjEnd k H) := by
  apply WithConv.ext
  ext x
  simp [Algebra.algebraMap_eq_smul_one]

/-- Any `f : H →ₗ[k] H` with `f 1 = 0` satisfies `f ∘ augProjEnd = f`. -/
theorem comp_augProjEnd_eq_self {f : H →ₗ[k] H} (hf : f 1 = 0) :
    f.comp (augProjEnd k H) = f := by
  ext x
  simp [augProjEnd_apply, map_sub, map_smul, hf]

/-- Key identity: if `f 1 = 0` and `g 1 = 0`, their convolution product factors through
`reducedComul k H`. -/
theorem convMul_eq_mul'_comp_map_comp_reducedComul {f g : H →ₗ[k] H}
    (hf : f 1 = 0) (hg : g 1 = 0) :
    (toConv f * toConv g).ofConv =
      LinearMap.mul' k H ∘ₗ TensorProduct.map f g ∘ₗ reducedComul k H := by
  rw [reducedComul_eq_map_augProjEnd_comp_comul]
  have hmap : TensorProduct.map f g ∘ₗ
      (TensorProduct.map (augProjEnd k H) (augProjEnd k H) ∘ₗ Coalgebra.comul) =
      TensorProduct.map f g ∘ₗ Coalgebra.comul := by
    rw [← LinearMap.comp_assoc, ← TensorProduct.map_comp, comp_augProjEnd_eq_self hf,
      comp_augProjEnd_eq_self hg]
  rw [hmap]
  rfl

theorem convMul_apply_one_eq_zero {f g : H →ₗ[k] H} (hf : f 1 = 0) (hg : g 1 = 0) :
    (toConv f * toConv g).ofConv 1 = 0 := by
  rw [convMul_eq_mul'_comp_map_comp_reducedComul hf hg]
  simp

theorem convPow_apply_one_eq_zero {f : H →ₗ[k] H} (hf : f 1 = 0) :
    ∀ {j : ℕ}, 1 ≤ j → (toConv f ^ j).ofConv 1 = 0
  | 0, hj => absurd hj (by omega)
  | 1, _ => by simpa using hf
  | j + 2, _ => by
    rw [pow_succ]
    exact convMul_apply_one_eq_zero (convPow_apply_one_eq_zero hf (Nat.succ_pos j)) hf

theorem convPow_succ_eq_mul'_comp_reducedComul {f : H →ₗ[k] H} (hf : f 1 = 0) (j : ℕ) (hj : 1 ≤ j) :
    (toConv f ^ (j + 1)).ofConv =
      LinearMap.mul' k H ∘ₗ TensorProduct.map (toConv f ^ j).ofConv f ∘ₗ reducedComul k H := by
  rw [pow_succ]
  exact convMul_eq_mul'_comp_map_comp_reducedComul (convPow_apply_one_eq_zero hf hj) hf

/-- If `f 1 = 0`, then for any connected filtration `F`, the `(n + 1)`-th convolution power of `f`
vanishes on `F.fil n`. -/
theorem convPow_succ_eq_zero_of_mem_fil (F : ConnectedFiltration k H)
    {f : H →ₗ[k] H} (hf : f 1 = 0) :
    ∀ (n : ℕ) {x : H}, x ∈ F.fil n → (toConv f ^ (n + 1)).ofConv x = 0
  | 0, x, hx => by
    rw [F.fil_zero] at hx
    rcases hx with ⟨r, rfl⟩
    simp [Algebra.algebraMap_eq_smul_one, hf]
  | n + 1, x, hx => by
    rw [convPow_succ_eq_mul'_comp_reducedComul hf (n + 1) (Nat.succ_pos n), LinearMap.comp_apply,
      LinearMap.comp_apply]
    have hΔ : reducedComul k H x ∈
        submoduleTensor (F.fil n ⊓ kerCounit k H) (F.fil n ⊓ kerCounit k H) :=
      F.reducedComul_mem n x hx
    rcases hΔ with ⟨t, ht⟩
    rw [← ht]
    suffices hzero :
        ∀ u : ↥(F.fil n ⊓ kerCounit k H) ⊗[k] ↥(F.fil n ⊓ kerCounit k H),
          TensorProduct.map (toConv f ^ (n + 1)).ofConv f
            (TensorProduct.map (F.fil n ⊓ kerCounit k H).subtype
              (F.fil n ⊓ kerCounit k H).subtype u) = 0 by
      rw [hzero t, map_zero]
    intro u
    induction u with
    | tmul a b =>
      simp only [TensorProduct.map_tmul, Submodule.coe_subtype]
      rw [convPow_succ_eq_zero_of_mem_fil F hf n a.property.1, zero_tmul]
    | add u₁ u₂ hu₁ hu₂ =>
      rw [map_add, map_add, hu₁, hu₂, add_zero]

/-- If `f 1 = 0` and `x ∈ F.fil n`, then `(toConv f ^ j).ofConv x = 0` for all `j > n`. -/
theorem convPow_eq_zero_of_mem_fil (F : ConnectedFiltration k H)
    {f : H →ₗ[k] H} (hf : f 1 = 0) {n j : ℕ} (hnj : n < j) {x : H} (hx : x ∈ F.fil n) :
    (toConv f ^ j).ofConv x = 0 := by
  have hj : j = (j - 1) + 1 := by omega
  rw [hj]
  exact convPow_succ_eq_zero_of_mem_fil F hf (j - 1) (F.mono (by omega) hx)

/-- For `j ≥ 1`, the `j`-th convolution power `augProjPow k H j` vanishes on `F.fil (j - 1)`. -/
theorem augProjPow_eq_zero_of_lt_fil (F : ConnectedFiltration k H)
    {j : ℕ} (hj : 1 ≤ j) {x : H} (hx : x ∈ F.fil (j - 1)) :
    augProjPow k H j x = 0 :=
  convPow_eq_zero_of_mem_fil F augProjEnd_one (by omega) hx

/-- For any connected filtration `F`, `comul` maps `F.fil n` into `F.fil n ⊗ F.fil n`. -/
theorem comul_mem_fil_tensor_fil (F : ConnectedFiltration k H) (n : ℕ) {x : H}
    (hx : x ∈ F.fil n) :
    Coalgebra.comul (R := k) x ∈ submoduleTensor (F.fil n) (F.fil n) := by
  have h1 : (1 : H) ∈ F.fil n := by
    apply F.mono (Nat.zero_le n)
    rw [F.fil_zero]
    exact ⟨1, by simp⟩
  have hdecomp : Coalgebra.comul (R := k) x =
      reducedComul k H x + x ⊗ₜ[k] 1 + 1 ⊗ₜ[k] x -
        Coalgebra.counit (R := k) x • (1 ⊗ₜ[k] 1) := by
    rw [reducedComul_apply]
    abel
  rw [hdecomp]
  have hred : reducedComul k H x ∈ submoduleTensor (F.fil n) (F.fil n) := by
    cases n with
    | zero =>
      rw [F.fil_zero] at hx
      rcases hx with ⟨r, rfl⟩
      simp
    | succ m =>
      have hle : submoduleTensor (F.fil m ⊓ kerCounit k H) (F.fil m ⊓ kerCounit k H) ≤
          submoduleTensor (F.fil (m + 1)) (F.fil (m + 1)) :=
        submoduleTensor_mono (inf_le_left.trans (F.mono (Nat.le_succ m)))
          (inf_le_left.trans (F.mono (Nat.le_succ m)))
      exact hle (F.reducedComul_mem m x hx)
  exact Submodule.sub_mem _
    (Submodule.add_mem _
      (Submodule.add_mem _ hred (tmul_mem_submoduleTensor hx h1))
      (tmul_mem_submoduleTensor h1 hx))
    (Submodule.smul_mem _ _ (tmul_mem_submoduleTensor h1 h1))

/-- If two linear maps agree on `F.fil n`, their convolution products with corresponding maps
agree on `F.fil n`. -/
theorem convMul_congr_of_mem_fil (F : ConnectedFiltration k H) (n : ℕ)
    {f₁ f₂ g₁ g₂ : WithConv (H →ₗ[k] H)}
    (hf : ∀ a ∈ F.fil n, f₁ a = f₂ a) (hg : ∀ b ∈ F.fil n, g₁ b = g₂ b)
    {x : H} (hx : x ∈ F.fil n) :
    (f₁ * g₁) x = (f₂ * g₂) x := by
  simp only [LinearMap.convMul_apply]
  rcases comul_mem_fil_tensor_fil F n hx with ⟨t, ht⟩
  rw [← ht]
  congr 1
  clear ht
  induction t with
  | tmul a b =>
    simp only [TensorProduct.map_tmul, Submodule.coe_subtype]
    exact congr_arg₂ (· ⊗ₜ[k] ·) (hf a.val a.property) (hg b.val b.property)
  | add u₁ u₂ hu₁ hu₂ =>
    simp only [map_add, hu₁, hu₂]

/-- If `counit ∘ f = 0`, then `counit ∘ (toConv f ^ j) = 0` for all `j ≥ 1`. -/
theorem counit_comp_convPow_eq_zero {f : H →ₗ[k] H}
    (hf : (Coalgebra.counit (R := k) (A := H)).comp f = 0) :
    ∀ {j : ℕ}, 1 ≤ j → (Coalgebra.counit (R := k) (A := H)).comp (toConv f ^ j).ofConv = 0
  | 0, hj => absurd hj (by omega)
  | 1, _ => by simpa using hf
  | j + 2, _ => by
    have hpost :
        ((Bialgebra.counitAlgHom k H).convPostcomp (toConv f ^ (j + 2))).ofConv =
        ((Coalgebra.counit (R := k) (A := H)).comp (toConv f ^ (j + 2)).ofConv) := rfl
    rw [← hpost, map_pow]
    have h1 : (Bialgebra.counitAlgHom k H).convPostcomp (toConv f) = 0 := by
      apply WithConv.ext
      exact hf
    rw [h1, zero_pow (Nat.succ_ne_zero _)]
    rfl

@[simp]
theorem counit_comp_augProjPow_eq_zero {j : ℕ} (hj : 1 ≤ j) :
    (Coalgebra.counit (R := k) (A := H)).comp (augProjPow k H j) = 0 :=
  counit_comp_convPow_eq_zero counit_comp_augProjEnd hj

end ConvolutionPowers

/-! ### Section 3: Power-series functional calculus on `WithConv (H →ₗ[k] H)` -/

section PowerSeriesCalculus

variable {k H : Type*} [CommRing k] [Ring H] [Bialgebra k H]

/-- Finite truncation of the convolution power series `∑_{j < N} coeff j P • f^{* j}`. -/
def convEvalTrunc (P : PowerSeries k) (f : H →ₗ[k] H) (N : ℕ) : WithConv (H →ₗ[k] H) :=
  ∑ j ∈ Finset.range N, PowerSeries.coeff j P • (toConv f ^ j)

theorem convEvalTrunc_apply (P : PowerSeries k) (f : H →ₗ[k] H) (N : ℕ) (x : H) :
    (convEvalTrunc P f N).ofConv x =
      ∑ j ∈ Finset.range N, PowerSeries.coeff j P • (toConv f ^ j).ofConv x := by
  simp only [convEvalTrunc, WithConv.ofConv_sum, WithConv.ofConv_smul, LinearMap.sum_apply,
    LinearMap.smul_apply]

/-- Truncations stabilize once `N > n` for `x ∈ F.fil n`. -/
theorem convEvalTrunc_eq_of_lt (F : ConnectedFiltration k H) (P : PowerSeries k)
    {f : H →ₗ[k] H} (hf : f 1 = 0) {n N₁ N₂ : ℕ} (h1 : n < N₁) (h2 : n < N₂)
    {x : H} (hx : x ∈ F.fil n) :
    (convEvalTrunc P f N₁).ofConv x = (convEvalTrunc P f N₂).ofConv x := by
  suffices hle : ∀ N, n < N →
      (convEvalTrunc P f N).ofConv x = (convEvalTrunc P f (n + 1)).ofConv x by
    rw [hle N₁ h1, hle N₂ h2]
  intro N hN
  rw [convEvalTrunc_apply, convEvalTrunc_apply]
  symm
  refine Finset.sum_subset (Finset.range_mono (by omega)) fun j hj hnot => ?_
  have hgt : n < j := by
    rw [Finset.mem_range] at hnot
    omega
  rw [convPow_eq_zero_of_mem_fil F hf hgt hx, smul_zero]

/-- Pointwise evaluation `∑_{j ≥ 0} coeff j P • f^{* j}` of a formal power series `P : k⟦X⟧`
at any convolution-nilpotent map `f : H →ₗ[k] H` (`f 1 = 0`) on a connected-filtered bialgebra. -/
def convEval (F : ConnectedFiltration k H) (P : PowerSeries k)
    (f : H →ₗ[k] H) (hf : f 1 = 0) : H →ₗ[k] H where
  toFun x := (convEvalTrunc P f ((F.exists_mem x).choose + 1)).ofConv x
  map_add' x y := by
    set nx := (F.exists_mem x).choose
    set ny := (F.exists_mem y).choose
    set nxy := (F.exists_mem (x + y)).choose
    set N := max (max nx ny) nxy + 1
    have hnx : x ∈ F.fil nx := (F.exists_mem x).choose_spec
    have hny : y ∈ F.fil ny := (F.exists_mem y).choose_spec
    have hnxy : x + y ∈ F.fil nxy := (F.exists_mem (x + y)).choose_spec
    rw [convEvalTrunc_eq_of_lt F P hf (N₂ := N) (Nat.lt_succ_self nxy) (by omega) hnxy,
      convEvalTrunc_eq_of_lt F P hf (N₂ := N) (Nat.lt_succ_self nx) (by omega) hnx,
      convEvalTrunc_eq_of_lt F P hf (N₂ := N) (Nat.lt_succ_self ny) (by omega) hny,
      map_add]
  map_smul' r x := by
    set nx := (F.exists_mem x).choose
    set nrx := (F.exists_mem (r • x)).choose
    set N := max nx nrx + 1
    have hnx : x ∈ F.fil nx := (F.exists_mem x).choose_spec
    have hnrx : r • x ∈ F.fil nrx := (F.exists_mem (r • x)).choose_spec
    rw [RingHom.id_apply,
      convEvalTrunc_eq_of_lt F P hf (N₂ := N) (Nat.lt_succ_self nrx) (by omega) hnrx,
      convEvalTrunc_eq_of_lt F P hf (N₂ := N) (Nat.lt_succ_self nx) (by omega) hnx,
      map_smul]

/-- Explicit finite-sum formula for `convEval` on `F.fil n` for any cutoff `N > n`. -/
theorem convEval_apply_of_mem_fil (F : ConnectedFiltration k H) (P : PowerSeries k)
    {f : H →ₗ[k] H} (hf : f 1 = 0) {n N : ℕ} (hN : n < N) {x : H} (hx : x ∈ F.fil n) :
    convEval F P f hf x =
      ∑ j ∈ Finset.range N, PowerSeries.coeff j P • (toConv f ^ j).ofConv x := by
  change (convEvalTrunc P f ((F.exists_mem x).choose + 1)).ofConv x = _
  set m := (F.exists_mem x).choose
  set M := max (max m n) N + 1
  have hm : x ∈ F.fil m := (F.exists_mem x).choose_spec
  rw [convEvalTrunc_eq_of_lt F P hf (N₂ := M) (Nat.lt_succ_self m) (by omega) hm,
    convEvalTrunc_eq_of_lt F P hf (N₁ := M) (N₂ := N) (by omega) hN hx, convEvalTrunc_apply]

theorem convEval_eq_convEvalTrunc_of_mem_fil (F : ConnectedFiltration k H) (P : PowerSeries k)
    {f : H →ₗ[k] H} (hf : f 1 = 0) {n N : ℕ} (hN : n < N) {x : H} (hx : x ∈ F.fil n) :
    convEval F P f hf x = (convEvalTrunc P f N).ofConv x := by
  rw [convEval_apply_of_mem_fil F P hf hN hx, convEvalTrunc_apply]

/-- `convEval` is independent of the choice of connected filtration. -/
theorem convEval_eq_of_connectedFiltration (F₁ F₂ : ConnectedFiltration k H) (P : PowerSeries k)
    {f : H →ₗ[k] H} (hf : f 1 = 0) :
    convEval F₁ P f hf = convEval F₂ P f hf := by
  ext x
  obtain ⟨n₁, hx₁⟩ := F₁.exists_mem x
  obtain ⟨n₂, hx₂⟩ := F₂.exists_mem x
  set N := max n₁ n₂ + 1
  rw [convEval_apply_of_mem_fil F₁ P hf (N := N) (by omega) hx₁,
    convEval_apply_of_mem_fil F₂ P hf (N := N) (by omega) hx₂]

@[simp]
theorem convEval_apply_one (F : ConnectedFiltration k H) (P : PowerSeries k)
    {f : H →ₗ[k] H} (hf : f 1 = 0) :
    convEval F P f hf 1 = algebraMap k H (PowerSeries.constantCoeff P) := by
  have h1 : (1 : H) ∈ F.fil 0 := by
    rw [F.fil_zero]
    exact ⟨1, by simp⟩
  rw [convEval_apply_of_mem_fil F P hf Nat.zero_lt_one h1]
  simp [Algebra.algebraMap_eq_smul_one]

theorem convEval_apply_one_eq_zero (F : ConnectedFiltration k H) {P : PowerSeries k}
    (hP : PowerSeries.constantCoeff P = 0) {f : H →ₗ[k] H} (hf : f 1 = 0) :
    convEval F P f hf 1 = 0 := by
  rw [convEval_apply_one, hP, map_zero]

@[simp]
theorem convEval_one (F : ConnectedFiltration k H) {f : H →ₗ[k] H} (hf : f 1 = 0) :
    toConv (convEval F 1 f hf) = 1 := by
  apply WithConv.ext
  ext x
  obtain ⟨n, hx⟩ := F.exists_mem x
  rw [convEval_apply_of_mem_fil F 1 hf (Nat.lt_succ_self n) hx]
  rw [Finset.sum_eq_single 0]
  · simp
  · intro j _ hj
    simp [PowerSeries.coeff_one, hj]
  · intro h0
    exact absurd (Finset.mem_range.mpr (Nat.succ_pos n)) h0

@[simp]
theorem convEval_X (F : ConnectedFiltration k H) {f : H →ₗ[k] H} (hf : f 1 = 0) :
    convEval F PowerSeries.X f hf = f := by
  ext x
  obtain ⟨n, hx⟩ := F.exists_mem x
  rw [convEval_apply_of_mem_fil F PowerSeries.X hf (by omega : n < n + 2) hx]
  rw [Finset.sum_eq_single 1]
  · simp
  · intro j _ hj
    simp [PowerSeries.coeff_X, hj]
  · intro h1
    exact absurd (Finset.mem_range.mpr (by omega)) h1

theorem convEval_mul (F : ConnectedFiltration k H) (P Q : PowerSeries k)
    {f : H →ₗ[k] H} (hf : f 1 = 0) :
    toConv (convEval F (P * Q) f hf) =
      toConv (convEval F P f hf) * toConv (convEval F Q f hf) := by
  apply WithConv.ext
  ext x
  obtain ⟨n, hx⟩ := F.exists_mem x
  have hconv :
      (toConv (convEval F P f hf) * toConv (convEval F Q f hf)) x =
      (convEvalTrunc P f (n + 1) * convEvalTrunc Q f (n + 1)) x :=
    convMul_congr_of_mem_fil F n
      (fun a ha => convEval_eq_convEvalTrunc_of_mem_fil F P hf (Nat.lt_succ_self n) ha)
      (fun b hb => convEval_eq_convEvalTrunc_of_mem_fil F Q hf (Nat.lt_succ_self n) hb)
      hx
  change convEval F (P * Q) f hf x =
    (toConv (convEval F P f hf) * toConv (convEval F Q f hf)) x
  rw [hconv, convEval_apply_of_mem_fil F (P * Q) hf (Nat.lt_succ_self n) hx]
  have hprod :
      (convEvalTrunc P f (n + 1) * convEvalTrunc Q f (n + 1)) x =
      ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1),
        (PowerSeries.coeff i P * PowerSeries.coeff j Q) • (toConv f ^ (i + j)).ofConv x := by
    simp only [convEvalTrunc, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm,
      ← pow_add, WithConv.ofConv_sum, WithConv.ofConv_smul, LinearMap.sum_apply,
      LinearMap.smul_apply]
    simp_rw [Finset.smul_sum, smul_smul, mul_comm (PowerSeries.coeff _ Q)]
    exact Finset.sum_comm
  rw [hprod]
  have hlhs :
      ∑ m ∈ Finset.range (n + 1), PowerSeries.coeff m (P * Q) • (toConv f ^ m).ofConv x =
      ∑ m ∈ Finset.range (n + 1), ∑ p ∈ Finset.antidiagonal m,
        (PowerSeries.coeff p.1 P * PowerSeries.coeff p.2 Q) •
          (toConv f ^ (p.1 + p.2)).ofConv x := by
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [PowerSeries.coeff_mul, Finset.sum_smul]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [Finset.mem_antidiagonal.mp hp]
  rw [hlhs, ← Finset.sum_product']
  let S := Finset.range (n + 1) ×ˢ Finset.range (n + 1)
  have hfiber :
      ∑ m ∈ Finset.range (n + 1), ∑ p ∈ Finset.antidiagonal m,
        (PowerSeries.coeff p.1 P * PowerSeries.coeff p.2 Q) •
          (toConv f ^ (p.1 + p.2)).ofConv x =
      ∑ p ∈ S.filter (fun p => p.1 + p.2 < n + 1),
        (PowerSeries.coeff p.1 P * PowerSeries.coeff p.2 Q) •
          (toConv f ^ (p.1 + p.2)).ofConv x := by
    rw [Finset.sum_sigma']
    symm
    refine Finset.sum_nbij (fun p => ⟨p.1 + p.2, p⟩) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, S] at hp
      simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_antidiagonal]
      exact ⟨hp.2, trivial⟩
    · intro p₁ _ p₂ _ heq
      exact congr_arg Sigma.snd heq
    · rintro ⟨m, p⟩ hmp
      rw [Finset.mem_coe, Finset.mem_sigma, Finset.mem_range, Finset.mem_antidiagonal] at hmp
      dsimp at hmp
      refine ⟨p, ?_, ?_⟩
      · rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
          Finset.mem_range]
        exact ⟨⟨by omega, by omega⟩, by omega⟩
      · cases hmp.2
        rfl
    · intro _ _
      rfl
  rw [hfiber]
  refine Finset.sum_subset (Finset.filter_subset _ _) fun p hp hnot => ?_
  simp only [Finset.mem_filter, not_and, not_lt] at hnot
  have hgt : n < p.1 + p.2 := by have := hnot hp; omega
  rw [convPow_eq_zero_of_mem_fil F hf hgt hx, smul_zero]

/-- Evaluating formal power series at a convolution-nilpotent endomorphism `f` (`f 1 = 0`) is a
`k`-algebra homomorphism `k⟦X⟧ →ₐ[k] WithConv (H →ₗ[k] H)`. -/
def convEvalAlgHom (F : ConnectedFiltration k H) (f : H →ₗ[k] H) (hf : f 1 = 0) :
    PowerSeries k →ₐ[k] WithConv (H →ₗ[k] H) where
  toFun P := toConv (convEval F P f hf)
  map_one' := convEval_one F hf
  map_mul' P Q := convEval_mul F P Q hf
  map_zero' := by
    apply WithConv.ext
    ext x
    obtain ⟨n, hx⟩ := F.exists_mem x
    rw [convEval_apply_of_mem_fil F 0 hf (Nat.lt_succ_self n) hx]
    simp
  map_add' P Q := by
    apply WithConv.ext
    ext x
    obtain ⟨n, hx⟩ := F.exists_mem x
    change convEval F (P + Q) f hf x = convEval F P f hf x + convEval F Q f hf x
    rw [convEval_apply_of_mem_fil F (P + Q) hf (Nat.lt_succ_self n) hx,
      convEval_apply_of_mem_fil F P hf (Nat.lt_succ_self n) hx,
      convEval_apply_of_mem_fil F Q hf (Nat.lt_succ_self n) hx,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_add, add_smul]
  commutes' r := by
    apply WithConv.ext
    ext x
    obtain ⟨n, hx⟩ := F.exists_mem x
    change convEval F (PowerSeries.C r) f hf x =
      r • algebraMap k H (Coalgebra.counit (R := k) x)
    rw [convEval_apply_of_mem_fil F (PowerSeries.C r) hf (Nat.lt_succ_self n) hx]
    rw [Finset.sum_eq_single 0]
    · simp
    · intro j _ hj
      simp [PowerSeries.coeff_C, hj]
    · intro h0
      exact absurd (Finset.mem_range.mpr (Nat.succ_pos n)) h0

@[simp]
theorem convEvalAlgHom_apply (F : ConnectedFiltration k H) (f : H →ₗ[k] H) (hf : f 1 = 0)
    (P : PowerSeries k) :
    (convEvalAlgHom F f hf P).ofConv = convEval F P f hf :=
  rfl

theorem convEval_pow (F : ConnectedFiltration k H) (P : PowerSeries k) (m : ℕ)
    {f : H →ₗ[k] H} (hf : f 1 = 0) :
    toConv (convEval F (P ^ m) f hf) = toConv (convEval F P f hf) ^ m :=
  map_pow (convEvalAlgHom F f hf) P m

/-- If `constantCoeff Q = 0`, then `coeff m (Q ^ d) = 0` for all `d > m`. -/
private theorem powerSeries_coeff_pow_eq_zero_of_lt {Q : PowerSeries k}
    (hQ : PowerSeries.constantCoeff Q = 0) :
    ∀ {m d : ℕ}, m < d → PowerSeries.coeff m (Q ^ d) = 0
  | m, 0, h => absurd h (Nat.not_lt_zero _)
  | m, d + 1, h => by
    rw [pow_succ, PowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun p hp => ?_
    have hsum : p.1 + p.2 = m := Finset.mem_antidiagonal.mp hp
    by_cases hp2 : p.2 = 0
    · rw [hp2, PowerSeries.coeff_zero_eq_constantCoeff_apply, hQ, mul_zero]
    · have hlt : p.1 < d := by omega
      rw [powerSeries_coeff_pow_eq_zero_of_lt hQ hlt, zero_mul]

/-- Formal substitution compatibility: for `constantCoeff Q = 0`, evaluating `P.subst Q` at `f`
equals evaluating `P` at `convEval F Q f hf`. -/
theorem convEval_subst (F : ConnectedFiltration k H) (P Q : PowerSeries k)
    (hQ : PowerSeries.constantCoeff Q = 0) {f : H →ₗ[k] H} (hf : f 1 = 0) :
    convEval F (P.subst Q) f hf =
      convEval F P (convEval F Q f hf) (convEval_apply_one_eq_zero F hQ hf) := by
  ext x
  obtain ⟨n, hx⟩ := F.exists_mem x
  have hg : convEval F Q f hf 1 = 0 := convEval_apply_one_eq_zero F hQ hf
  have hsubst : PowerSeries.HasSubst Q := PowerSeries.HasSubst.of_constantCoeff_zero' hQ
  rw [convEval_apply_of_mem_fil F (P.subst Q) hf (Nat.lt_succ_self n) hx,
    convEval_apply_of_mem_fil F P hg (Nat.lt_succ_self n) hx]
  have hterm : ∀ d ∈ Finset.range (n + 1),
      (toConv (convEval F Q f hf) ^ d).ofConv x =
      ∑ m ∈ Finset.range (n + 1), PowerSeries.coeff m (Q ^ d) • (toConv f ^ m).ofConv x := by
    intro d _
    rw [← convEval_pow F Q d hf, WithConv.ofConv_toConv]
    exact convEval_apply_of_mem_fil F (Q ^ d) hf (Nat.lt_succ_self n) hx
  calc
    ∑ m ∈ Finset.range (n + 1), PowerSeries.coeff m (P.subst Q) • (toConv f ^ m).ofConv x
        = ∑ m ∈ Finset.range (n + 1),
            (∑ d ∈ Finset.range (n + 1), PowerSeries.coeff d P * PowerSeries.coeff m (Q ^ d)) •
              (toConv f ^ m).ofConv x := by
          refine Finset.sum_congr rfl fun m hm => ?_
          congr 1
          rw [PowerSeries.coeff_subst' hsubst]
          rw [finsum_eq_sum_of_support_subset _ (s := Finset.range (n + 1))]
          · refine Finset.sum_congr rfl fun d _ => smul_eq_mul ..
          · intro d hd
            simp only [Function.mem_support, smul_eq_mul, ne_eq] at hd
            rw [Finset.mem_coe, Finset.mem_range]
            by_contra hge
            push Not at hge
            have hm' : m < n + 1 := Finset.mem_range.mp hm
            exact hd (by rw [powerSeries_coeff_pow_eq_zero_of_lt hQ (by omega), mul_zero])
    _ = ∑ m ∈ Finset.range (n + 1), ∑ d ∈ Finset.range (n + 1),
          (PowerSeries.coeff d P * PowerSeries.coeff m (Q ^ d)) • (toConv f ^ m).ofConv x := by
          refine Finset.sum_congr rfl fun m _ => Finset.sum_smul ..
    _ = ∑ d ∈ Finset.range (n + 1), ∑ m ∈ Finset.range (n + 1),
          PowerSeries.coeff d P • (PowerSeries.coeff m (Q ^ d) • (toConv f ^ m).ofConv x) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun m _ => mul_smul ..
    _ = ∑ d ∈ Finset.range (n + 1),
          PowerSeries.coeff d P • (toConv (convEval F Q f hf) ^ d).ofConv x := by
          refine Finset.sum_congr rfl fun d hd => ?_
          rw [← Finset.smul_sum, ← hterm d hd]

end PowerSeriesCalculus

/-! ### Section 4: Convolution log/exp and Adams operations `Ψ_s` (Paper F Lemma 6.5) -/

section AdamsOperations

/-- Power series identity over any `ℚ`-algebra: `(1 + X)^s = exp(s • log(1 + X))`. -/
theorem binomialSeries_eq_exp_subst_smul_log (k : Type*) [CommRing k] [Algebra ℚ k] (s : ℚ) :
    PowerSeries.binomialSeries k s =
      (PowerSeries.exp k).subst (algebraMap ℚ k s • PowerSeries.log k) := by
  have hconst_log : PowerSeries.constantCoeff (algebraMap ℚ k s • PowerSeries.log k) = 0 := by
    simp
  have hlog : PowerSeries.HasSubst (algebraMap ℚ k s • PowerSeries.log k) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' hconst_log
  have hderiv_smul :
      PowerSeries.derivative (algebraMap ℚ k s • PowerSeries.log k) =
        algebraMap ℚ k s • PowerSeries.derivative (PowerSeries.log k) :=
    PowerSeries.derivative.toLinearMap.map_smul (algebraMap ℚ k s) (PowerSeries.log k)
  have hderiv_rhs :
      PowerSeries.derivative ((PowerSeries.exp k).subst (algebraMap ℚ k s • PowerSeries.log k)) *
        (1 + PowerSeries.X) =
      algebraMap ℚ k s • ((PowerSeries.exp k).subst (algebraMap ℚ k s • PowerSeries.log k)) := by
    rw [PowerSeries.derivative_subst hlog, PowerSeries.derivative_exp, hderiv_smul,
      mul_smul_comm, smul_mul_assoc, mul_assoc, PowerSeries.derivative_log_mul_one_add_X, mul_one]
  have hconst_rhs :
      PowerSeries.constantCoeff
        ((PowerSeries.exp k).subst (algebraMap ℚ k s • PowerSeries.log k)) = 1 := by
    rw [PowerSeries.constantCoeff_eq,
      PowerSeries.constantCoeff_subst_of_constantCoeff_zero (by
        rw [← PowerSeries.constantCoeff_eq]; exact hconst_log),
      PowerSeries.constantCoeff_exp, map_one]
  ext n
  induction n with
  | zero =>
    rw [PowerSeries.binomialSeries_coeff, Ring.choose_zero_right, one_smul,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, hconst_rhs]
  | succ n ih =>
    have hcoeff := congr_arg (PowerSeries.coeff n) hderiv_rhs
    have hmul : ∀ P : PowerSeries k,
        PowerSeries.coeff n (P * (1 + PowerSeries.X)) =
          PowerSeries.coeff n P + (if n = 0 then 0 else PowerSeries.coeff (n - 1) P) := by
      intro P
      rw [mul_add, mul_one, map_add]
      cases n with
      | zero => simp [PowerSeries.coeff_zero_mul_X]
      | succ m => simp [PowerSeries.coeff_succ_mul_X]
    rw [hmul, PowerSeries.coeff_derivative, PowerSeries.coeff_smul, smul_eq_mul] at hcoeff
    have hprev :
        (if n = 0 then 0 else PowerSeries.coeff (n - 1) (PowerSeries.derivative
          ((PowerSeries.exp k).subst (algebraMap ℚ k s • PowerSeries.log k)))) =
        (n : k) * PowerSeries.coeff n
          ((PowerSeries.exp k).subst (algebraMap ℚ k s • PowerSeries.log k)) := by
      cases n with
      | zero => simp
      | succ m =>
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
          Nat.add_sub_cancel, PowerSeries.coeff_derivative, Nat.cast_add, Nat.cast_one]
        ring
    rw [hprev] at hcoeff
    have hstep :
        ((n + 1 : ℕ) : k) * PowerSeries.coeff (n + 1)
          ((PowerSeries.exp k).subst (algebraMap ℚ k s • PowerSeries.log k)) =
        (algebraMap ℚ k s - (n : k)) * PowerSeries.coeff n
          ((PowerSeries.exp k).subst (algebraMap ℚ k s • PowerSeries.log k)) := by
      rw [Nat.cast_add, Nat.cast_one]
      linear_combination hcoeff
    have hbinom_step :
        ((n + 1 : ℕ) : k) * PowerSeries.coeff (n + 1) (PowerSeries.binomialSeries k s) =
        (algebraMap ℚ k s - (n : k)) * PowerSeries.coeff n (PowerSeries.binomialSeries k s) := by
      simp only [PowerSeries.binomialSeries_coeff, Algebra.smul_def, mul_one]
      have hq : ((n + 1 : ℕ) : ℚ) * Ring.choose s (n + 1) = (s - (n : ℚ)) * Ring.choose s n := by
        rw [Ring.choose_eq_smul, Ring.choose_eq_smul, smul_eq_mul, smul_eq_mul]
        have hpoch :
            (descPochhammer ℤ (n + 1)).smeval s =
              (descPochhammer ℤ n).smeval s * (s - (n : ℚ)) := by
          rw [descPochhammer_succ_right, Polynomial.smeval_mul, Polynomial.smeval_sub,
            Polynomial.smeval_X, Polynomial.smeval_natCast, pow_one, pow_zero, nsmul_eq_mul,
            mul_one]
        rw [hpoch, Nat.factorial_succ, Nat.cast_mul, mul_inv]
        have hne : ((n + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
        field_simp [hne]
      have hmap := congr_arg (algebraMap ℚ k) hq
      simpa only [map_mul, map_sub, map_natCast] using hmap
    rw [ih] at hbinom_step
    have heq :
        ((n + 1 : ℕ) : k) * PowerSeries.coeff (n + 1) (PowerSeries.binomialSeries k s) =
        ((n + 1 : ℕ) : k) * PowerSeries.coeff (n + 1)
          ((PowerSeries.exp k).subst (algebraMap ℚ k s • PowerSeries.log k)) :=
      hbinom_step.trans hstep.symm
    have hinv : algebraMap ℚ k ((n + 1 : ℕ) : ℚ)⁻¹ * ((n + 1 : ℕ) : k) = 1 := by
      have : ((n + 1 : ℕ) : k) = algebraMap ℚ k ((n + 1 : ℕ) : ℚ) := by simp
      rw [this, ← map_mul, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)), map_one]
    have := congr_arg (algebraMap ℚ k ((n + 1 : ℕ) : ℚ)⁻¹ * ·) heq
    simpa only [← mul_assoc, hinv, one_mul] using this

variable {k H : Type*} [CommRing k] [Algebra ℚ k] [Ring H] [Bialgebra k H]

/-- The generalized Adams operation `Ψ_s` for any rational `s : ℚ` on a connected-filtered
bialgebra `(H, F)`: `Ψ_s(x) = ∑_j choose(s, j) • J^{* j}(x)`. -/
def adamsOp (F : ConnectedFiltration k H) (s : ℚ) : H →ₗ[k] H :=
  convEval F (PowerSeries.binomialSeries k s) (augProjEnd k H) augProjEnd_one

/-- The convolution logarithm `convLog F = ∑_{j ≥ 1} ((-1)^(j - 1) / j) • J^{* j}`. -/
def convLog (F : ConnectedFiltration k H) : H →ₗ[k] H :=
  convEval F (PowerSeries.log k) (augProjEnd k H) augProjEnd_one

/-- The convolution exponential `convExp F f hf = ∑_{j ≥ 0} (1 / j!) • f^{* j}` for `f 1 = 0`. -/
def convExp (F : ConnectedFiltration k H) (f : H →ₗ[k] H) (hf : f 1 = 0) : H →ₗ[k] H :=
  convEval F (PowerSeries.exp k) f hf

/-- Explicit finite-sum formula for `adamsOp F s` on `F.fil n` for any cutoff `N > n`. -/
theorem adamsOp_apply_of_mem_fil (F : ConnectedFiltration k H) (s : ℚ) {n N : ℕ} (hN : n < N)
    {x : H} (hx : x ∈ F.fil n) :
    adamsOp F s x =
      ∑ j ∈ Finset.range N, (algebraMap ℚ k (Ring.choose s j)) • augProjPow k H j x := by
  rw [adamsOp, convEval_apply_of_mem_fil F _ augProjEnd_one hN hx]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [PowerSeries.binomialSeries_coeff, Algebra.smul_def, mul_one, augProjPow]

theorem convLog_apply_of_mem_fil (F : ConnectedFiltration k H) {n N : ℕ} (hN : n < N)
    {x : H} (hx : x ∈ F.fil n) :
    convLog F x =
      ∑ j ∈ Finset.range N,
        (if j = 0 then (0 : k) else algebraMap ℚ k ((-1 : ℚ) ^ (j + 1) / j)) •
          augProjPow k H j x := by
  rw [convLog, convEval_apply_of_mem_fil F _ augProjEnd_one hN hx]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [PowerSeries.coeff_log, augProjPow]

theorem convExp_apply_of_mem_fil (F : ConnectedFiltration k H) {f : H →ₗ[k] H} (hf : f 1 = 0)
    {n N : ℕ} (hN : n < N) {x : H} (hx : x ∈ F.fil n) :
    convExp F f hf x =
      ∑ j ∈ Finset.range N,
        (algebraMap ℚ k ((j.factorial : ℚ)⁻¹)) • (toConv f ^ j).ofConv x := by
  rw [convExp, convEval_apply_of_mem_fil F _ hf hN hx]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [PowerSeries.coeff_exp]
  congr 1
  simp

theorem adamsOp_eq_of_connectedFiltration (F₁ F₂ : ConnectedFiltration k H) (s : ℚ) :
    adamsOp F₁ s = adamsOp F₂ s :=
  convEval_eq_of_connectedFiltration F₁ F₂ _ augProjEnd_one

theorem convLog_eq_of_connectedFiltration (F₁ F₂ : ConnectedFiltration k H) :
    convLog F₁ = convLog F₂ :=
  convEval_eq_of_connectedFiltration F₁ F₂ _ augProjEnd_one

@[simp]
theorem convLog_one (F : ConnectedFiltration k H) : convLog F 1 = 0 :=
  convEval_apply_one_eq_zero F PowerSeries.constantCoeff_log augProjEnd_one

@[simp]
theorem adamsOp_zero (F : ConnectedFiltration k H) :
    toConv (adamsOp F 0) = 1 := by
  rw [adamsOp, PowerSeries.binomialSeries_zero, convEval_one]

theorem adamsOp_zero_apply (F : ConnectedFiltration k H) (x : H) :
    adamsOp F 0 x = algebraMap k H (Coalgebra.counit (R := k) x) := by
  have h := congr_arg WithConv.ofConv (adamsOp_zero F)
  exact LinearMap.congr_fun h x

@[simp]
theorem adamsOp_one (F : ConnectedFiltration k H) :
    adamsOp F 1 = LinearMap.id := by
  apply WithConv.toConv_injective
  rw [adamsOp]
  have h1 : PowerSeries.binomialSeries k (1 : ℚ) = 1 + PowerSeries.X := by
    simpa using PowerSeries.binomialSeries_nat (R := ℚ) (A := k) 1
  rw [h1]
  change convEvalAlgHom F (augProjEnd k H) augProjEnd_one (1 + PowerSeries.X) = _
  rw [map_add, map_one]
  have hX : convEvalAlgHom F (augProjEnd k H) augProjEnd_one PowerSeries.X =
      toConv (augProjEnd k H) :=
    WithConv.ext (convEval_X F augProjEnd_one)
  rw [hX, toConv_id_eq_one_add_augProjEnd]

/-- For every `n : ℕ`, `adamsOp F n` is the `n`-th convolution power `id^{* n}`. -/
theorem adamsOp_nat (F : ConnectedFiltration k H) (n : ℕ) :
    toConv (adamsOp F (n : ℚ)) = toConv (LinearMap.id : H →ₗ[k] H) ^ n := by
  rw [adamsOp, PowerSeries.binomialSeries_nat]
  change convEvalAlgHom F (augProjEnd k H) augProjEnd_one ((1 + PowerSeries.X) ^ n) = _
  rw [map_pow, map_add, map_one]
  have hX : convEvalAlgHom F (augProjEnd k H) augProjEnd_one PowerSeries.X =
      toConv (augProjEnd k H) :=
    WithConv.ext (convEval_X F augProjEnd_one)
  rw [hX, ← toConv_id_eq_one_add_augProjEnd]

/-- Additive convolution law: `Ψ_{s + t} = Ψ_s ⋆ Ψ_t` for all `s, t : ℚ`. -/
theorem adamsOp_add_eq_convMul (F : ConnectedFiltration k H) (s t : ℚ) :
    toConv (adamsOp F (s + t)) = toConv (adamsOp F s) * toConv (adamsOp F t) := by
  rw [adamsOp, PowerSeries.binomialSeries_add, convEval_mul]
  rfl

/-- Takeuchi's antipode: `Ψ_{-1}` is the two-sided convolution inverse of `id_H`. -/
theorem adamsOp_neg_one_eq_antipode (F : ConnectedFiltration k H) :
    toConv (adamsOp F (-1)) * toConv (LinearMap.id : H →ₗ[k] H) = 1 ∧
      toConv (LinearMap.id : H →ₗ[k] H) * toConv (adamsOp F (-1)) = 1 := by
  constructor
  · rw [← adamsOp_one F, ← adamsOp_add_eq_convMul, neg_add_cancel, adamsOp_zero]
  · rw [← adamsOp_one F, ← adamsOp_add_eq_convMul, add_neg_cancel, adamsOp_zero]

/-- Exponential-logarithm formula: `Ψ_s = convExp (s • convLog)`. -/
theorem adamsOp_eq_convExp_smul_convLog (F : ConnectedFiltration k H) (s : ℚ) :
    adamsOp F s =
      convExp F (algebraMap ℚ k s • convLog F)
        (by rw [LinearMap.smul_apply, convLog_one, smul_zero]) := by
  rw [adamsOp, binomialSeries_eq_exp_subst_smul_log k s,
    convEval_subst F (PowerSeries.exp k) (algebraMap ℚ k s • PowerSeries.log k)
      (by simp) augProjEnd_one]
  have hsmul :
      convEval F (algebraMap ℚ k s • PowerSeries.log k) (augProjEnd k H) augProjEnd_one =
      algebraMap ℚ k s • convLog F := by
    have h := map_smul (convEvalAlgHom F (augProjEnd k H) augProjEnd_one)
      (algebraMap ℚ k s) (PowerSeries.log k)
    exact congr_arg WithConv.ofConv h
  simp only [convExp, hsmul]

theorem convExp_convLog (F : ConnectedFiltration k H) :
    convExp F (convLog F) (convLog_one F) = LinearMap.id := by
  have h := adamsOp_eq_convExp_smul_convLog F 1
  simpa [adamsOp_one] using h.symm

theorem convLog_convExp (F : ConnectedFiltration k H) {f : H →ₗ[k] H} (hf : f 1 = 0) :
    convEval F (PowerSeries.log k)
      (convExp F f hf - (1 : WithConv (H →ₗ[k] H)).ofConv)
      (by simp [convExp, convEval_apply_one]) = f := by
  have hsub :
      convExp F f hf - (1 : WithConv (H →ₗ[k] H)).ofConv =
      convEval F (PowerSeries.exp k - 1) f hf := by
    apply WithConv.toConv_injective
    change convEvalAlgHom F f hf (PowerSeries.exp k) - 1 =
      convEvalAlgHom F f hf (PowerSeries.exp k - 1)
    rw [map_sub, map_one]
  have h0 : PowerSeries.constantCoeff (PowerSeries.exp k - 1) = 0 := by
    simp [PowerSeries.constantCoeff_exp]
  have heval :
      convEval F (PowerSeries.log k) (convEval F (PowerSeries.exp k - 1) f hf)
        (convEval_apply_one_eq_zero F h0 hf) = f := by
    rw [← convEval_subst F (PowerSeries.log k) (PowerSeries.exp k - 1) h0 hf,
      PowerSeries.subst_log_exp_sub_one k, convEval_X F hf]
  simpa only [hsub] using heval

@[simp]
theorem counit_comp_adamsOp (F : ConnectedFiltration k H) (s : ℚ) :
    (Coalgebra.counit (R := k) (A := H)).comp (adamsOp F s) =
      Coalgebra.counit (R := k) (A := H) := by
  ext x
  obtain ⟨n, hx⟩ := F.exists_mem x
  rw [LinearMap.comp_apply, adamsOp_apply_of_mem_fil F s (Nat.lt_succ_self n) hx, map_sum]
  rw [Finset.sum_eq_single 0]
  · simp
  · intro j _ hj
    have hpos : 1 ≤ j := Nat.one_le_iff_ne_zero.mpr hj
    rw [map_smul, ← LinearMap.comp_apply, counit_comp_augProjPow_eq_zero hpos,
      LinearMap.zero_apply, smul_zero]
  · intro h0
    exact absurd (Finset.mem_range.mpr (Nat.succ_pos n)) h0

@[simp]
theorem counit_comp_convLog (F : ConnectedFiltration k H) :
    (Coalgebra.counit (R := k) (A := H)).comp (convLog F) = 0 := by
  ext x
  obtain ⟨n, hx⟩ := F.exists_mem x
  rw [LinearMap.comp_apply, convLog_apply_of_mem_fil F (Nat.lt_succ_self n) hx, map_sum,
    LinearMap.zero_apply]
  refine Finset.sum_eq_zero fun j _ => ?_
  by_cases hj : j = 0
  · simp [hj]
  · have hpos : 1 ≤ j := Nat.one_le_iff_ne_zero.mpr hj
    rw [map_smul, ← LinearMap.comp_apply, counit_comp_augProjPow_eq_zero hpos,
      LinearMap.zero_apply, smul_zero]

@[simp]
theorem adamsOp_map_one (F : ConnectedFiltration k H) (s : ℚ) :
    adamsOp F s 1 = 1 := by
  rw [adamsOp, convEval_apply_one, PowerSeries.binomialSeries_constantCoeff, map_one]

end AdamsOperations

section CommutativeAdams

variable {k H : Type*} [CommRing k] [Algebra ℚ k] [CommRing H] [Bialgebra k H]

/-- Over a commutative conilpotent bialgebra, every `adamsOp F s` is multiplicative. -/
theorem adamsOp_map_mul (F : ConnectedFiltration k H) (s : ℚ) (x y : H) :
    adamsOp F s (x * y) = adamsOp F s x * adamsOp F s y := by
  let : Module ℚ H := Module.compHom H (algebraMap ℚ k)
  obtain ⟨nx, hx⟩ := F.exists_mem x
  obtain ⟨ny, hy⟩ := F.exists_mem y
  obtain ⟨nxy, hxy⟩ := F.exists_mem (x * y)
  set N := max (max nx ny) nxy + 1
  have hsub : ∀ t : ℚ,
      adamsOp F t (x * y) - adamsOp F t x * adamsOp F t y =
      ∑ a ∈ (Finset.range N).disjSum (Finset.range N ×ˢ Finset.range N),
        (Sum.elim (fun j => binomPoly j) (fun ij => binomPoly ij.1 * binomPoly ij.2) a).eval t •
        Sum.elim (fun j => augProjPow k H j (x * y))
          (fun ij => -(augProjPow k H ij.1 x * augProjPow k H ij.2 y)) a := by
    intro t
    rw [Finset.sum_disjSum, Finset.sum_product]
    have hL : adamsOp F t (x * y) =
        ∑ j ∈ Finset.range N, (binomPoly j).eval t • augProjPow k H j (x * y) := by
      rw [adamsOp_apply_of_mem_fil F t (N := N) (by omega) hxy]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [binomPoly_eval]
      rfl
    have hR : adamsOp F t x * adamsOp F t y =
        ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N,
          ((binomPoly i).eval t * (binomPoly j).eval t) •
            (augProjPow k H i x * augProjPow k H j y) := by
      rw [adamsOp_apply_of_mem_fil F t (N := N) (by omega) hx,
        adamsOp_apply_of_mem_fil F t (N := N) (by omega) hy,
        Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [binomPoly_eval, binomPoly_eval, smul_mul_smul_comm, ← map_mul]
      rfl
    rw [hL, hR, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [Polynomial.eval_mul, smul_neg]
  have hnat : ∀ n : ℕ,
      adamsOp F (n : ℚ) (x * y) - adamsOp F (n : ℚ) x * adamsOp F (n : ℚ) y = 0 := by
    intro n
    have hφ : adamsOp F (n : ℚ) = ((toConv (AlgHom.id k H) ^ n).ofConv).toLinearMap := by
      apply WithConv.toConv_injective
      rw [adamsOp_nat, AlgHom.toLinearMap_convPow]
      rfl
    rw [hφ]
    change ((toConv (AlgHom.id k H) ^ n).ofConv) (x * y) -
      ((toConv (AlgHom.id k H) ^ n).ofConv) x * ((toConv (AlgHom.id k H) ^ n).ofConv) y = 0
    rw [map_mul, sub_self]
  have h0 := ratPolyFun_eq_zero_of_nat
    ((Finset.range N).disjSum (Finset.range N ×ˢ Finset.range N))
    (Sum.elim (fun j => binomPoly j) (fun ij => binomPoly ij.1 * binomPoly ij.2))
    (Sum.elim (fun j => augProjPow k H j (x * y))
      (fun ij => -(augProjPow k H ij.1 x * augProjPow k H ij.2 y)))
    (fun n => by rw [← hsub (n : ℚ)]; exact hnat n) s
  rw [← hsub s] at h0
  exact sub_eq_zero.mp h0

/-- The Adams operation `Ψ_s` bundled as a `k`-algebra endomorphism (for commutative `H`). -/
def adamsAlgHom (F : ConnectedFiltration k H) (s : ℚ) : H →ₐ[k] H where
  toFun := adamsOp F s
  map_one' := adamsOp_map_one F s
  map_mul' := adamsOp_map_mul F s
  map_zero' := map_zero (adamsOp F s)
  map_add' := map_add (adamsOp F s)
  commutes' r := by
    simp only [Algebra.algebraMap_eq_smul_one, map_smul, adamsOp_map_one]

@[simp]
theorem adamsAlgHom_toLinearMap (F : ConnectedFiltration k H) (s : ℚ) :
    (adamsAlgHom F s).toLinearMap = adamsOp F s :=
  rfl

@[simp]
theorem adamsAlgHom_apply (F : ConnectedFiltration k H) (s : ℚ) (x : H) :
    adamsAlgHom F s x = adamsOp F s x :=
  rfl

/-- Multiplicative composition law: `Ψ_s ∘ Ψ_t = Ψ_{s * t}` for all `s, t : ℚ`
(commutative conilpotent bialgebra). -/
theorem adamsOp_comp_adamsOp (F : ConnectedFiltration k H) (s t : ℚ) :
    (adamsOp F s).comp (adamsOp F t) = adamsOp F (s * t) := by
  let : Module ℚ H := Module.compHom H (algebraMap ℚ k)
  have hpow_adams : ∀ n : ℕ, toConv (adamsOp F s) ^ n = toConv (adamsOp F (s * (n : ℚ))) := by
    intro n
    induction n with
    | zero =>
      simp [adamsOp_zero]
    | succ m ih =>
      rw [pow_succ, ih, Nat.cast_succ, mul_add, mul_one, adamsOp_add_eq_convMul]
  have hnat : ∀ n : ℕ, (adamsOp F s).comp (adamsOp F (n : ℚ)) = adamsOp F (s * (n : ℚ)) := by
    intro n
    apply WithConv.toConv_injective
    have hpost :
        toConv ((adamsOp F s).comp (adamsOp F (n : ℚ))) =
        (adamsAlgHom F s).convPostcomp (toConv (adamsOp F (n : ℚ))) := rfl
    rw [hpost, adamsOp_nat, map_pow]
    have hid : (adamsAlgHom F s).convPostcomp (toConv (LinearMap.id : H →ₗ[k] H)) =
        toConv (adamsOp F s) := by
      apply WithConv.ext
      ext x
      rfl
    rw [hid, hpow_adams]
  ext x
  obtain ⟨n, hx⟩ := F.exists_mem x
  set N := n + 1
  have hpoly : ∀ u : ℚ,
      adamsOp F s (adamsOp F u x) - adamsOp F (s * u) x =
      ∑ a ∈ (Finset.range N).disjSum (Finset.range N),
        (Sum.elim (fun j => binomPoly j)
          (fun j => (binomPoly j).comp (Polynomial.C s * Polynomial.X)) a).eval u •
        Sum.elim (fun j => adamsOp F s (augProjPow k H j x))
          (fun j => -(augProjPow k H j x)) a := by
    intro u
    rw [Finset.sum_disjSum]
    have hL : adamsOp F s (adamsOp F u x) =
        ∑ j ∈ Finset.range N, (binomPoly j).eval u • adamsOp F s (augProjPow k H j x) := by
      rw [adamsOp_apply_of_mem_fil F u (Nat.lt_succ_self n) hx, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_smul, binomPoly_eval]
      rfl
    have hR : adamsOp F (s * u) x =
        ∑ j ∈ Finset.range N,
          ((binomPoly j).comp (Polynomial.C s * Polynomial.X)).eval u • augProjPow k H j x := by
      rw [adamsOp_apply_of_mem_fil F (s * u) (Nat.lt_succ_self n) hx]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
        binomPoly_eval]
      rfl
    rw [hL, hR, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [smul_neg]
  have h0 := ratPolyFun_eq_zero_of_nat
    ((Finset.range N).disjSum (Finset.range N))
    (Sum.elim (fun j => binomPoly j)
      (fun j => (binomPoly j).comp (Polynomial.C s * Polynomial.X)))
    (Sum.elim (fun j => adamsOp F s (augProjPow k H j x))
      (fun j => -(augProjPow k H j x)))
    (fun m => by
      rw [← hpoly (m : ℚ)]
      have hm := LinearMap.congr_fun (hnat m) x
      exact sub_eq_zero.mpr hm) t
  rw [← hpoly t] at h0
  exact sub_eq_zero.mp h0

theorem adamsOp_comp_adamsOp_apply (F : ConnectedFiltration k H) (s t : ℚ) (x : H) :
    adamsOp F s (adamsOp F t x) = adamsOp F (s * t) x :=
  LinearMap.congr_fun (adamsOp_comp_adamsOp F s t) x

/-- **Paper F Lemma 6.5**: For any nonzero rational `d : ℚ`, the Adams operation `Ψ_d` is
bijective with explicit two-sided inverse `Ψ_{d⁻¹}`. -/
theorem adamsOp_bijective_of_ne_zero (F : ConnectedFiltration k H) {d : ℚ} (hd : d ≠ 0) :
    Function.Bijective (adamsOp F d) := by
  refine ⟨Function.LeftInverse.injective (g := adamsOp F d⁻¹) fun x => ?_,
    Function.RightInverse.surjective (g := adamsOp F d⁻¹) fun x => ?_⟩
  · rw [adamsOp_comp_adamsOp_apply, inv_mul_cancel₀ hd, adamsOp_one, LinearMap.id_apply]
  · rw [adamsOp_comp_adamsOp_apply, mul_inv_cancel₀ hd, adamsOp_one, LinearMap.id_apply]

/-- For `d ≠ 0`, `Ψ_d` is a `k`-algebra automorphism of `H` with inverse `Ψ_{d⁻¹}`. -/
def adamsAlgEquiv (F : ConnectedFiltration k H) (d : ℚ) (hd : d ≠ 0) : H ≃ₐ[k] H :=
  AlgEquiv.ofAlgHom (adamsAlgHom F d) (adamsAlgHom F d⁻¹)
    (AlgHom.toLinearMap_injective (by
      change (adamsOp F d).comp (adamsOp F d⁻¹) = LinearMap.id
      rw [adamsOp_comp_adamsOp, mul_inv_cancel₀ hd, adamsOp_one]))
    (AlgHom.toLinearMap_injective (by
      change (adamsOp F d⁻¹).comp (adamsOp F d) = LinearMap.id
      rw [adamsOp_comp_adamsOp, inv_mul_cancel₀ hd, adamsOp_one]))

@[simp]
theorem adamsAlgEquiv_apply (F : ConnectedFiltration k H) (d : ℚ) (hd : d ≠ 0) (x : H) :
    adamsAlgEquiv F d hd x = adamsOp F d x :=
  rfl

@[simp]
theorem adamsAlgEquiv_symm_apply (F : ConnectedFiltration k H) (d : ℚ) (hd : d ≠ 0) (x : H) :
    (adamsAlgEquiv F d hd).symm x = adamsOp F d⁻¹ x :=
  rfl

/-- `convLog` is a derivation at the counit:
`convLog (x * y) = ε(x) • convLog y + ε(y) • convLog x`. -/
theorem convLog_mul (F : ConnectedFiltration k H) (x y : H) :
    convLog F (x * y) =
      Coalgebra.counit (R := k) x • convLog F y + Coalgebra.counit (R := k) y • convLog F x := by
  let : Module ℚ H := Module.compHom H (algebraMap ℚ k)
  obtain ⟨nx, hx⟩ := F.exists_mem x
  obtain ⟨ny, hy⟩ := F.exists_mem y
  obtain ⟨nxy, hxy⟩ := F.exists_mem (x * y)
  set N := max (max nx ny) nxy + 2
  let c : H → ℕ → H := fun z j =>
    algebraMap ℚ k ((j.factorial : ℚ)⁻¹) • (toConv (convLog F) ^ j).ofConv z
  have hexp : ∀ z : H, ∀ hz : z ∈ F.fil (N - 2), ∀ s : ℚ,
      adamsOp F s z = ∑ j ∈ Finset.range N, s ^ j • c z j := by
    intro z hz s
    rw [adamsOp_eq_convExp_smul_convLog,
      convExp_apply_of_mem_fil F (by rw [LinearMap.smul_apply, convLog_one, smul_zero])
        (by omega : N - 2 < N) hz]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hpow :
        (toConv (algebraMap ℚ k s • convLog F) ^ j).ofConv z =
        (algebraMap ℚ k s ^ j) • (toConv (convLog F) ^ j).ofConv z := by
      have hsc : (toConv (algebraMap ℚ k s • convLog F) : WithConv (H →ₗ[k] H)) =
          algebraMap ℚ k s • toConv (convLog F) := rfl
      rw [hsc, smul_pow]
      rfl
    rw [hpow, smul_comm, ← map_pow]
    rfl
  have hLHS : ∀ s : ℚ, adamsOp F s (x * y) = ∑ m ∈ Finset.range (2 * N), s ^ m •
      (if m < N then c (x * y) m else 0) := by
    intro s
    rw [hexp (x * y) (F.mono (by omega) hxy) s]
    symm
    have hite : ∀ m, s ^ m • (if m < N then c (x * y) m else 0) =
        if m < N then s ^ m • c (x * y) m else 0 := fun m => by split_ifs <;> simp
    simp_rw [hite, Finset.sum_ite, Finset.sum_const_zero, add_zero]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext m
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  have hRHS : ∀ s : ℚ, adamsOp F s x * adamsOp F s y = ∑ m ∈ Finset.range (2 * N), s ^ m •
      (∑ p ∈ Finset.antidiagonal m, if p.1 < N ∧ p.2 < N then c x p.1 * c y p.2 else 0) := by
    intro s
    rw [hexp x (F.mono (by omega) hx) s, hexp y (F.mono (by omega) hy) s, Finset.sum_mul]
    simp_rw [Finset.mul_sum, smul_mul_smul_comm, ← pow_add]
    rw [sum_range_mul_eq_sum_antidiagonal N (fun i j => s ^ (i + j) • (c x i * c y j))]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun p hp => ?_
    split_ifs <;> simp [Finset.mem_antidiagonal.mp hp]
  have h1 := poly_sum_coeff_eq (2 * N)
    (fun m => if m < N then c (x * y) m else 0)
    (fun m => ∑ p ∈ Finset.antidiagonal m, if p.1 < N ∧ p.2 < N then c x p.1 * c y p.2 else 0)
    (fun s => by rw [← hLHS s, ← hRHS s, adamsOp_map_mul]) 1 (by omega)
  have hN1 : 1 < N := by omega
  have hN0 : 0 < N := by omega
  have hanti1 : Finset.antidiagonal 1 = {(0, 1), (1, 0)} := by decide
  rw [hanti1, Finset.sum_pair (by decide)] at h1
  simp only [hN0, hN1, and_self, ↓reduceIte, c, Nat.factorial_zero, Nat.factorial_one,
    Nat.cast_one, inv_one, map_one, one_smul, pow_zero, pow_one, WithConv.ofConv_toConv] at h1
  simpa only [LinearMap.convOne_apply, Algebra.algebraMap_eq_smul_one, smul_mul_assoc,
    one_mul, mul_smul_comm, mul_one] using h1

end CommutativeAdams

section CommCocommAdams

variable {k H : Type*} [CommRing k] [Algebra ℚ k] [CommRing H] [Bialgebra k H]
  [Coalgebra.IsCocomm k H]

/-- Over a commutative cocommutative conilpotent bialgebra, every `adamsOp F s` is a
coalgebra homomorphism. -/
theorem adamsOp_map_comul (F : ConnectedFiltration k H) (s : ℚ) (x : H) :
    TensorProduct.map (adamsOp F s) (adamsOp F s) (Coalgebra.comul (R := k) x) =
      Coalgebra.comul (R := k) (adamsOp F s x) := by
  let : Module ℚ (H ⊗[k] H) := Module.compHom (H ⊗[k] H) (algebraMap ℚ k)
  obtain ⟨n, hx⟩ := F.exists_mem x
  set N := n + 1
  rcases comul_mem_fil_tensor_fil F n hx with ⟨t, ht⟩
  have hpoly : ∀ u : ℚ,
      TensorProduct.map (adamsOp F u) (adamsOp F u) (Coalgebra.comul (R := k) x) -
        Coalgebra.comul (R := k) (adamsOp F u x) =
      ∑ a ∈ (Finset.range N ×ˢ Finset.range N).disjSum (Finset.range N),
        (Sum.elim (fun ij => binomPoly ij.1 * binomPoly ij.2) (fun j => binomPoly j) a).eval u •
        Sum.elim
          (fun ij => TensorProduct.map (augProjPow k H ij.1) (augProjPow k H ij.2)
            (Coalgebra.comul (R := k) x))
          (fun j => -(Coalgebra.comul (R := k) (augProjPow k H j x))) a := by
    intro u
    rw [Finset.sum_disjSum, Finset.sum_product]
    have hL :
        TensorProduct.map (adamsOp F u) (adamsOp F u) (Coalgebra.comul (R := k) x) =
        ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N,
          ((binomPoly i).eval u * (binomPoly j).eval u) •
            TensorProduct.map (augProjPow k H i) (augProjPow k H j)
              (Coalgebra.comul (R := k) x) := by
      rw [← ht]
      suffices hall : ∀ v : ↥(F.fil n) ⊗[k] ↥(F.fil n),
          TensorProduct.map (adamsOp F u) (adamsOp F u)
            (TensorProduct.map (F.fil n).subtype (F.fil n).subtype v) =
          ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N,
            ((binomPoly i).eval u * (binomPoly j).eval u) •
              TensorProduct.map (augProjPow k H i) (augProjPow k H j)
                (TensorProduct.map (F.fil n).subtype (F.fil n).subtype v) from hall t
      intro v
      induction v with
      | tmul a b =>
        simp only [TensorProduct.map_tmul, Submodule.coe_subtype]
        rw [adamsOp_apply_of_mem_fil F u (Nat.lt_succ_self n) a.property,
          adamsOp_apply_of_mem_fil F u (Nat.lt_succ_self n) b.property,
          TensorProduct.sum_tmul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [TensorProduct.tmul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [TensorProduct.tmul_smul, ← TensorProduct.smul_tmul', smul_smul, mul_comm,
          binomPoly_eval, binomPoly_eval]
        change (algebraMap ℚ k (Ring.choose u i) * algebraMap ℚ k (Ring.choose u j)) • _ = _
        rw [← map_mul]
        rfl
      | add u₁ u₂ hu₁ hu₂ =>
        simp only [map_add, hu₁, hu₂, smul_add, Finset.sum_add_distrib]
    have hR : Coalgebra.comul (R := k) (adamsOp F u x) =
        ∑ j ∈ Finset.range N, (binomPoly j).eval u •
          Coalgebra.comul (R := k) (augProjPow k H j x) := by
      rw [adamsOp_apply_of_mem_fil F u (Nat.lt_succ_self n) hx, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_smul, binomPoly_eval]
      rfl
    rw [hL, hR, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      change ((binomPoly i).eval u * (binomPoly j).eval u) • _ =
        (binomPoly i * binomPoly j).eval u • _
      rw [Polynomial.eval_mul]
      rfl
    · refine Finset.sum_congr rfl fun j _ => ?_
      change -((binomPoly j).eval u • _) = (binomPoly j).eval u • -(_)
      rw [smul_neg]
  have hnat : ∀ m : ℕ,
      TensorProduct.map (adamsOp F (m : ℚ)) (adamsOp F (m : ℚ)) (Coalgebra.comul (R := k) x) -
        Coalgebra.comul (R := k) (adamsOp F (m : ℚ) x) = 0 := by
    intro m
    let φ : H →ₐc[k] H := (toConv (BialgHom.id k H) ^ m).ofConv
    have hφ : adamsOp F (m : ℚ) = (φ : H →ₗ[k] H) := by
      apply WithConv.toConv_injective
      rw [adamsOp_nat]
      exact (BialgHom.toLinearMap_convPow (toConv (BialgHom.id k H)) m).symm
    rw [hφ, CoalgHomClass.map_comp_comul_apply φ x]
    exact sub_self (Coalgebra.comul (R := k) (φ x))
  have h0 := ratPolyFun_eq_zero_of_nat
    ((Finset.range N ×ˢ Finset.range N).disjSum (Finset.range N))
    (Sum.elim (fun ij => binomPoly ij.1 * binomPoly ij.2) (fun j => binomPoly j))
    (Sum.elim
      (fun ij => TensorProduct.map (augProjPow k H ij.1) (augProjPow k H ij.2)
        (Coalgebra.comul (R := k) x))
      (fun j => -(Coalgebra.comul (R := k) (augProjPow k H j x))))
    (fun m => by rw [← hpoly (m : ℚ)]; exact hnat m) s
  rw [← hpoly s] at h0
  exact sub_eq_zero.mp h0

/-- The Adams operation `Ψ_s` bundled as a `k`-bialgebra endomorphism (for commutative
cocommutative conilpotent `H`). -/
def adamsBialgHom (F : ConnectedFiltration k H) (s : ℚ) : H →ₐc[k] H where
  toLinearMap := adamsOp F s
  counit_comp := counit_comp_adamsOp F s
  map_comp_comul := by
    ext x
    exact adamsOp_map_comul F s x
  map_one' := adamsOp_map_one F s
  map_mul' := adamsOp_map_mul F s

@[simp]
theorem adamsBialgHom_apply (F : ConnectedFiltration k H) (s : ℚ) (x : H) :
    adamsBialgHom F s x = adamsOp F s x :=
  rfl

/-- **Paper F Lemma 6.5 (bialgebra form)**: for `d ≠ 0`, `Ψ_d` is a bialgebra automorphism
`H ≃ₐc[k] H` with inverse `Ψ_{d⁻¹}`. -/
def adamsBialgEquiv (F : ConnectedFiltration k H) (d : ℚ) (hd : d ≠ 0) : H ≃ₐc[k] H :=
  BialgEquiv.ofBijective (adamsBialgHom F d) (adamsOp_bijective_of_ne_zero F hd)

@[simp]
theorem adamsBialgEquiv_apply (F : ConnectedFiltration k H) (d : ℚ) (hd : d ≠ 0) (x : H) :
    adamsBialgEquiv F d hd x = adamsOp F d x :=
  rfl

/-- Over a commutative cocommutative conilpotent bialgebra, the convolution logarithm `convLog`
lands in `primitives k H`. -/
theorem convLog_mem_primitives (F : ConnectedFiltration k H) (x : H) :
    convLog F x ∈ primitives k H := by
  let : Module ℚ (H ⊗[k] H) := Module.compHom (H ⊗[k] H) (algebraMap ℚ k)
  rw [mem_primitives_iff]
  obtain ⟨n, hx⟩ := F.exists_mem x
  set N := n + 2
  rcases comul_mem_fil_tensor_fil F n hx with ⟨t, ht⟩
  let c : H → ℕ → H := fun z j =>
    algebraMap ℚ k ((j.factorial : ℚ)⁻¹) • (toConv (convLog F) ^ j).ofConv z
  have hexp : ∀ z : H, ∀ hz : z ∈ F.fil n, ∀ s : ℚ,
      adamsOp F s z = ∑ j ∈ Finset.range N, algebraMap ℚ k (s ^ j) • c z j := by
    intro z hz s
    rw [adamsOp_eq_convExp_smul_convLog,
      convExp_apply_of_mem_fil F (by rw [LinearMap.smul_apply, convLog_one, smul_zero])
        (by omega : n < N) hz]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hpow :
        (toConv (algebraMap ℚ k s • convLog F) ^ j).ofConv z =
        (algebraMap ℚ k s ^ j) • (toConv (convLog F) ^ j).ofConv z := by
      have hsc : (toConv (algebraMap ℚ k s • convLog F) : WithConv (H →ₗ[k] H)) =
          algebraMap ℚ k s • toConv (convLog F) := rfl
      rw [hsc, smul_pow]
      rfl
    rw [hpow, smul_comm, map_pow]
  let Lcoeff : ℕ → H ⊗[k] H := fun m =>
    if m < N then Coalgebra.comul (R := k) (c x m) else 0
  let Rcoeff : ℕ → H ⊗[k] H := fun m =>
    ∑ p ∈ Finset.antidiagonal m,
      if p.1 < N ∧ p.2 < N then
        TensorProduct.map
          (algebraMap ℚ k ((p.1.factorial : ℚ)⁻¹) • (toConv (convLog F) ^ p.1).ofConv)
          (algebraMap ℚ k ((p.2.factorial : ℚ)⁻¹) • (toConv (convLog F) ^ p.2).ofConv)
          (Coalgebra.comul (R := k) x)
      else 0
  have hLHS : ∀ s : ℚ,
      Coalgebra.comul (R := k) (adamsOp F s x) = ∑ m ∈ Finset.range (2 * N), s ^ m • Lcoeff m := by
    intro s
    rw [hexp x hx s, map_sum]
    symm
    have hite : ∀ m, s ^ m • Lcoeff m =
        if m < N then s ^ m • Coalgebra.comul (R := k) (c x m) else 0 := by
      intro m
      dsimp [Lcoeff]
      split_ifs <;> simp
    simp_rw [hite, Finset.sum_ite, Finset.sum_const_zero, add_zero]
    have hfilt : (Finset.range (2 * N)).filter (· < N) = Finset.range N := by
      ext m
      simp only [Finset.mem_filter, Finset.mem_range]
      omega
    rw [hfilt]
    refine Finset.sum_congr rfl fun j _ => ?_
    change algebraMap ℚ k (s ^ j) • Coalgebra.comul (R := k) (c x j) =
      Coalgebra.comul (R := k) (algebraMap ℚ k (s ^ j) • c x j)
    exact (map_smul (Coalgebra.comul (R := k) (A := H)) (algebraMap ℚ k (s ^ j)) (c x j)).symm
  have hRHS : ∀ s : ℚ,
      TensorProduct.map (adamsOp F s) (adamsOp F s) (Coalgebra.comul (R := k) x) =
      ∑ m ∈ Finset.range (2 * N), s ^ m • Rcoeff m := by
    intro s
    have hdouble :
        TensorProduct.map (adamsOp F s) (adamsOp F s) (Coalgebra.comul (R := k) x) =
        ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N,
          s ^ (i + j) •
            TensorProduct.map
              (algebraMap ℚ k ((i.factorial : ℚ)⁻¹) • (toConv (convLog F) ^ i).ofConv)
              (algebraMap ℚ k ((j.factorial : ℚ)⁻¹) • (toConv (convLog F) ^ j).ofConv)
              (Coalgebra.comul (R := k) x) := by
      rw [← ht]
      suffices hall : ∀ v : ↥(F.fil n) ⊗[k] ↥(F.fil n),
          TensorProduct.map (adamsOp F s) (adamsOp F s)
            (TensorProduct.map (F.fil n).subtype (F.fil n).subtype v) =
          ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N,
            s ^ (i + j) •
              TensorProduct.map
                (algebraMap ℚ k ((i.factorial : ℚ)⁻¹) • (toConv (convLog F) ^ i).ofConv)
                (algebraMap ℚ k ((j.factorial : ℚ)⁻¹) • (toConv (convLog F) ^ j).ofConv)
                (TensorProduct.map (F.fil n).subtype (F.fil n).subtype v) from hall t
      intro v
      induction v with
      | tmul a b =>
        simp only [TensorProduct.map_tmul, Submodule.coe_subtype]
        rw [hexp a.val a.property s, hexp b.val b.property s, TensorProduct.sum_tmul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [TensorProduct.tmul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        change (algebraMap ℚ k (s ^ i) • c a.val i) ⊗ₜ[k] (algebraMap ℚ k (s ^ j) • c b.val j) =
          algebraMap ℚ k (s ^ (i + j)) • (c a.val i ⊗ₜ[k] c b.val j)
        rw [TensorProduct.tmul_smul, ← TensorProduct.smul_tmul', smul_smul, mul_comm, ← map_mul,
          ← pow_add]
      | add u₁ u₂ hu₁ hu₂ =>
        simp only [map_add, hu₁, hu₂, smul_add, Finset.sum_add_distrib]
    rw [hdouble, sum_range_mul_eq_sum_antidiagonal N]
    refine Finset.sum_congr rfl fun m _ => ?_
    dsimp [Rcoeff]
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun p hp => ?_
    split_ifs <;> simp [Finset.mem_antidiagonal.mp hp]
  have h1 := poly_sum_coeff_eq (2 * N) Lcoeff Rcoeff
    (fun s => by rw [← hLHS s, ← hRHS s, adamsOp_map_comul]) 1 (by omega)
  have hN1 : 1 < N := by omega
  have hN0 : 0 < N := by omega
  have hanti1 : Finset.antidiagonal 1 = {(0, 1), (1, 0)} := by decide
  dsimp [Lcoeff, Rcoeff] at h1
  rw [hanti1, Finset.sum_pair (by decide)] at h1
  simp only [hN0, hN1, and_self, ↓reduceIte, c, Nat.factorial_zero, Nat.factorial_one,
    Nat.cast_one, inv_one, map_one, one_smul, pow_zero, pow_one, WithConv.ofConv_toConv] at h1
  have hterm1 :
      TensorProduct.map (1 : WithConv (H →ₗ[k] H)).ofConv (convLog F)
        (Coalgebra.comul (R := k) x) = 1 ⊗ₜ[k] convLog F x := by
    have hcomp :
        TensorProduct.map (Algebra.linearMap k H ∘ₗ Coalgebra.counit) (convLog F) =
        (TensorProduct.map (Algebra.linearMap k H) (convLog F)).comp
          ((Coalgebra.counit (R := k) (A := H)).rTensor H) := by
      rw [LinearMap.rTensor_def, ← TensorProduct.map_comp, LinearMap.comp_id]
    change TensorProduct.map (Algebra.linearMap k H ∘ₗ Coalgebra.counit) (convLog F)
      (Coalgebra.comul (R := k) x) = _
    rw [hcomp, LinearMap.comp_apply, Coalgebra.rTensor_counit_comul]
    simp
  have hterm2 :
      TensorProduct.map (convLog F) (1 : WithConv (H →ₗ[k] H)).ofConv
        (Coalgebra.comul (R := k) x) = convLog F x ⊗ₜ[k] 1 := by
    have hcomp :
        TensorProduct.map (convLog F) (Algebra.linearMap k H ∘ₗ Coalgebra.counit) =
        (TensorProduct.map (convLog F) (Algebra.linearMap k H)).comp
          ((Coalgebra.counit (R := k) (A := H)).lTensor H) := by
      rw [LinearMap.lTensor_def, ← TensorProduct.map_comp, LinearMap.comp_id]
    change TensorProduct.map (convLog F) (Algebra.linearMap k H ∘ₗ Coalgebra.counit)
      (Coalgebra.comul (R := k) x) = _
    rw [hcomp, LinearMap.comp_apply, Coalgebra.lTensor_counit_comul]
    simp
  rw [hterm1, hterm2, add_comm] at h1
  exact h1

end CommCocommAdams

section IsConilpotentAdams

variable {k H : Type*} [CommRing k] [Algebra ℚ k]

/-- Generalized Adams operation `Ψ_s` on a conilpotent `k`-bialgebra `H`. -/
def adamsOpOfConilpotent [Ring H] [Bialgebra k H] (hH : IsConilpotent k H) (s : ℚ) :
    H →ₗ[k] H :=
  adamsOp hH.connectedFiltration s

/-- Convolution logarithm on a conilpotent `k`-bialgebra `H`. -/
def convLogOfConilpotent [Ring H] [Bialgebra k H] (hH : IsConilpotent k H) :
    H →ₗ[k] H :=
  convLog hH.connectedFiltration

theorem adamsOpOfConilpotent_bijective_of_ne_zero [CommRing H] [Bialgebra k H]
    (hH : IsConilpotent k H) {d : ℚ} (hd : d ≠ 0) :
    Function.Bijective (adamsOpOfConilpotent hH d) :=
  adamsOp_bijective_of_ne_zero hH.connectedFiltration hd

/-- For `d ≠ 0`, `Ψ_d` is a `k`-algebra automorphism of any commutative conilpotent bialgebra. -/
def adamsAlgEquivOfConilpotent [CommRing H] [Bialgebra k H]
    (hH : IsConilpotent k H) (d : ℚ) (hd : d ≠ 0) : H ≃ₐ[k] H :=
  adamsAlgEquiv hH.connectedFiltration d hd

/-- For `d ≠ 0`, `Ψ_d` is a `k`-bialgebra automorphism of any commutative cocommutative
conilpotent bialgebra. -/
def adamsBialgEquivOfConilpotent [CommRing H] [Bialgebra k H] [Coalgebra.IsCocomm k H]
    (hH : IsConilpotent k H) (d : ℚ) (hd : d ≠ 0) : H ≃ₐc[k] H :=
  adamsBialgEquiv hH.connectedFiltration d hd

theorem convLogOfConilpotent_mem_primitives [CommRing H] [Bialgebra k H] [Coalgebra.IsCocomm k H]
    (hH : IsConilpotent k H) (x : H) :
    convLogOfConilpotent hH x ∈ primitives k H :=
  convLog_mem_primitives hH.connectedFiltration x

end IsConilpotentAdams

/-! ### Section 5: Laurent algebra pullback, lattice index `|det A|`, and freeness -/

section LaurentPullback

/-- The Laurent polynomial algebra `L_r = k[t_1^{±1}, ..., t_r^{±1}]` realized as the additive
monoid algebra `AddMonoidAlgebra k (Fin r → ℤ)`. -/
abbrev LaurentAlgebra (k : Type*) (r : ℕ) [CommRing k] : Type _ :=
  AddMonoidAlgebra k (Fin r → ℤ)

/-- The `k`-algebra pullback endomorphism `[A]^* : L_r →ₐ[k] L_r` induced by an integer matrix
`A : Matrix (Fin r) (Fin r) ℤ`, sending `single v 1 ↦ single (A.mulVec v) 1`. -/
def laurentPullback (k : Type*) [CommRing k] {r : ℕ} (A : Matrix (Fin r) (Fin r) ℤ) :
    LaurentAlgebra k r →ₐ[k] LaurentAlgebra k r :=
  AddMonoidAlgebra.mapDomainAlgHom k k A.mulVecLin.toAddMonoidHom

@[simp]
theorem laurentPullback_single (k : Type*) [CommRing k] {r : ℕ} (A : Matrix (Fin r) (Fin r) ℤ)
    (v : Fin r → ℤ) (c : k) :
    laurentPullback k A (AddMonoidAlgebra.single v c) =
      AddMonoidAlgebra.single (A.mulVec v) c := by
  simp [laurentPullback]

/-- If `A : Matrix (Fin r) (Fin r) ℤ` has `A.det ≠ 0`, then `A.mulVecLin` is injective. -/
theorem mulVecLin_injective_of_det_ne_zero {r : ℕ} {A : Matrix (Fin r) (Fin r) ℤ}
    (hA : A.det ≠ 0) : Function.Injective A.mulVecLin := by
  rw [← LinearMap.ker_eq_bot, eq_bot_iff]
  intro v hv
  rw [LinearMap.mem_ker] at hv
  have hmul : A.det • v = 0 := by
    calc
      A.det • v = (A.adjugate * A).mulVec v := by
        rw [Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
      _ = A.adjugate.mulVec (A.mulVec v) := by
        rw [Matrix.mulVec_mulVec]
      _ = 0 := by
        have hv' : A.mulVec v = 0 := hv
        rw [hv', Matrix.mulVec_zero]
  ext i
  have hi : A.det * v i = 0 := congr_fun hmul i
  exact (mul_eq_zero.mp hi).resolve_left hA

/-- **Lattice index formula**: for any integer matrix `A : Matrix (Fin r) (Fin r) ℤ` with
`A.det ≠ 0`, the quotient `(Fin r → ℤ) ⧸ range A.mulVecLin` has cardinality `A.det.natAbs`. -/
theorem card_quotient_lattice_eq_natAbs_det {r : ℕ} {A : Matrix (Fin r) (Fin r) ℤ}
    (hA : A.det ≠ 0) :
    Nat.card ((Fin r → ℤ) ⧸ LinearMap.range A.mulVecLin) = A.det.natAbs := by
  let e : (Fin r → ℤ) ≃ₗ[ℤ] LinearMap.range A.mulVecLin :=
    LinearEquiv.ofInjective A.mulVecLin (mulVecLin_injective_of_det_ne_zero hA)
  have hcard := Submodule.natAbs_det_equiv (LinearMap.range A.mulVecLin) e
  have hcomp :
      (LinearMap.range A.mulVecLin).subtype ∘ₗ AddMonoidHom.toIntLinearMap (e : _ →+ _) =
        A.mulVecLin := by
    ext v i
    rfl
  rw [hcomp, Matrix.det_mulVecLin] at hcard
  exact hcard.symm

/-- For any integer matrix `A : Matrix (Fin r) (Fin r) ℤ` with `A.det ≠ 0`, the quotient
`(Fin r → ℤ) ⧸ range A.mulVecLin` is finite. -/
theorem finite_quotient_lattice_of_det_ne_zero {r : ℕ} {A : Matrix (Fin r) (Fin r) ℤ}
    (hA : A.det ≠ 0) :
    Finite ((Fin r → ℤ) ⧸ LinearMap.range A.mulVecLin) := by
  apply Nat.finite_of_card_ne_zero
  rw [card_quotient_lattice_eq_natAbs_det hA]
  exact Int.natAbs_ne_zero.mpr hA

/-- Canonical coset-decomposition equivalence
`(Fin r → ℤ) ≃ ((Fin r → ℤ) ⧸ range A.mulVecLin) × (Fin r → ℤ)` induced by `Quotient.out`
when `A.det ≠ 0`. -/
def latticeCosetEquiv {r : ℕ} {A : Matrix (Fin r) (Fin r) ℤ} (hA : A.det ≠ 0) :
    (Fin r → ℤ) ≃ ((Fin r → ℤ) ⧸ LinearMap.range A.mulVecLin) × (Fin r → ℤ) :=
  let Q := (Fin r → ℤ) ⧸ LinearMap.range A.mulVecLin
  let mk : (Fin r → ℤ) →+ Q := (LinearMap.range A.mulVecLin).mkQ.toAddMonoidHom
  let hdiff : ∀ v : Fin r → ℤ, v - Quotient.out (mk v) ∈ LinearMap.range A.mulVecLin := by
    intro v
    rw [← Submodule.Quotient.mk_eq_zero]
    change mk (v - Quotient.out (mk v)) = 0
    rw [map_sub]
    have hout : mk (Quotient.out (mk v)) = mk v := Quotient.out_eq (mk v)
    rw [hout, sub_self]
  let coeff : (Fin r → ℤ) → (Fin r → ℤ) := fun v => (hdiff v).choose
  have hcoeff : ∀ v, A.mulVec (coeff v) = v - Quotient.out (mk v) :=
    fun v => (hdiff v).choose_spec
  { toFun := fun v => (mk v, coeff v)
    invFun := fun qu => Quotient.out qu.1 + A.mulVec qu.2
    left_inv := fun v => by
      dsimp
      rw [hcoeff v, add_sub_cancel]
    right_inv := fun ⟨q, u⟩ => by
      dsimp
      have hmk : mk (Quotient.out q + A.mulVec u) = q := by
        rw [map_add]
        have hu : mk (A.mulVec u) = 0 :=
          (Submodule.Quotient.mk_eq_zero _).mpr ⟨u, rfl⟩
        rw [hu, add_zero]
        exact Quotient.out_eq q
      ext1
      · exact hmk
      · apply mulVecLin_injective_of_det_ne_zero hA
        change A.mulVec (coeff (Quotient.out q + A.mulVec u)) = A.mulVec u
        rw [hcoeff, hmk, add_sub_cancel_left] }

/-- `LaurentAlgebra k r` viewed as a `LaurentAlgebra k r`-algebra via `laurentPullback k A`.
Using a distinct type avoids any instance diamond with `Algebra.id (LaurentAlgebra k r)`. -/
def LaurentPullbackAlgebra (k : Type*) [CommRing k] {r : ℕ}
    (_A : Matrix (Fin r) (Fin r) ℤ) : Type _ :=
  LaurentAlgebra k r

namespace LaurentPullbackAlgebra

variable {k : Type*} [CommRing k] {r : ℕ} {A : Matrix (Fin r) (Fin r) ℤ}

instance instCommRing : CommRing (LaurentPullbackAlgebra k A) :=
  inferInstanceAs (CommRing (LaurentAlgebra k r))

/-- Ring equivalence between `LaurentPullbackAlgebra k A` and `LaurentAlgebra k r`. -/
def toLaurent : LaurentPullbackAlgebra k A ≃+* LaurentAlgebra k r :=
  RingEquiv.refl _

instance instAlgebraBase : Algebra k (LaurentPullbackAlgebra k A) :=
  inferInstanceAs (Algebra k (LaurentAlgebra k r))

/-- `k`-linear equivalence between `LaurentPullbackAlgebra k A` and `LaurentAlgebra k r`. -/
def toLaurentLinear : LaurentPullbackAlgebra k A ≃ₗ[k] LaurentAlgebra k r :=
  LinearEquiv.refl k _

instance instAlgebraPullback : Algebra (LaurentAlgebra k r) (LaurentPullbackAlgebra k A) :=
  (laurentPullback k A).toRingHom.toAlgebra

instance instIsScalarTower :
    IsScalarTower k (LaurentAlgebra k r) (LaurentPullbackAlgebra k A) :=
  IsScalarTower.of_algebraMap_eq' (laurentPullback k A).comp_algebraMap.symm

theorem smul_def (p : LaurentAlgebra k r) (x : LaurentPullbackAlgebra k A) :
    p • x = toLaurent.symm (laurentPullback k A p * toLaurent x) :=
  rfl

end LaurentPullbackAlgebra

/-- Explicit linear equivalence
`LaurentPullbackAlgebra k A ≃ₗ[L_r] (((Fin r → ℤ) ⧸ range A.mulVecLin) →₀ L_r)`
exhibiting `L_r` as a free `L_r`-module via `laurentPullback k A`. -/
def laurentPullbackLinearEquiv (k : Type*) [CommRing k] {r : ℕ}
    {A : Matrix (Fin r) (Fin r) ℤ} (hA : A.det ≠ 0) :
    LaurentPullbackAlgebra k A ≃ₗ[LaurentAlgebra k r]
      (((Fin r → ℤ) ⧸ LinearMap.range A.mulVecLin) →₀ LaurentAlgebra k r) := by
  let Q := (Fin r → ℤ) ⧸ LinearMap.range A.mulVecLin
  let L := LaurentAlgebra k r
  let rep : Q → (Fin r → ℤ) := Quotient.out
  let invLin : (Q →₀ L) →ₗ[L] LaurentPullbackAlgebra k A :=
    Finsupp.linearCombination L fun q : Q =>
      LaurentPullbackAlgebra.toLaurent.symm (AddMonoidAlgebra.single (rep q) (1 : k))
  -- Construct the set-theoretic inverse `toFun` on `k`-basis `single v c` via `latticeCosetEquiv`.
  let e := latticeCosetEquiv hA
  let toFunBase : L →ₗ[k] (Q →₀ L) :=
    (Finsupp.lsum k fun v : Fin r → ℤ =>
      (Finsupp.lsingle (e v).1).comp (AddMonoidAlgebra.lsingle (e v).2)).comp
        (AddMonoidAlgebra.coeffLinearEquiv k).toLinearMap
  let toFunLin : LaurentPullbackAlgebra k A →ₗ[k] (Q →₀ L) :=
    toFunBase.comp LaurentPullbackAlgebra.toLaurentLinear.toLinearMap
  have htoFunBase_single : ∀ (v : Fin r → ℤ) (c : k),
      toFunBase (AddMonoidAlgebra.single v c) =
        Finsupp.single (e v).1 (AddMonoidAlgebra.single (e v).2 c) := by
    intro v c
    have hc : AddMonoidAlgebra.coeffLinearEquiv k (AddMonoidAlgebra.single v c) =
        Finsupp.single v c := by
      ext w
      change (AddMonoidAlgebra.single v c).coeff w = Finsupp.single v c w
      simp [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    change (Finsupp.lsum k fun v : Fin r → ℤ =>
        (Finsupp.lsingle (e v).1).comp (AddMonoidAlgebra.lsingle (e v).2))
      (AddMonoidAlgebra.coeffLinearEquiv k (AddMonoidAlgebra.single v c)) = _
    rw [hc, Finsupp.lsum_single]
    rfl
  have hright : Function.RightInverse toFunLin invLin := by
    intro x
    let y : L := LaurentPullbackAlgebra.toLaurentLinear x
    have hx : x = LaurentPullbackAlgebra.toLaurentLinear.symm y := rfl
    rw [hx]
    change invLin (toFunBase y) = LaurentPullbackAlgebra.toLaurentLinear.symm y
    induction y using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add y₁ y₂ h₁ h₂ => rw [map_add, map_add, map_add, h₁, h₂]
    | single v c =>
      rw [htoFunBase_single]
      dsimp [invLin]
      rw [Finsupp.linearCombination_single, LaurentPullbackAlgebra.smul_def,
        laurentPullback_single]
      apply LaurentPullbackAlgebra.toLaurent.injective
      change AddMonoidAlgebra.single (A.mulVec (e v).2) c *
          AddMonoidAlgebra.single (rep (e v).1) (1 : k) = AddMonoidAlgebra.single v c
      rw [AddMonoidAlgebra.single_mul_single, mul_one, add_comm]
      have hback : rep (e v).1 + A.mulVec (e v).2 = v := e.left_inv v
      rw [hback]
  have hleft : Function.LeftInverse toFunLin invLin := by
    intro g
    induction g using Finsupp.induction_linear with
    | zero => simp
    | add g₁ g₂ h₁ h₂ => rw [map_add, map_add, h₁, h₂]
    | single q p =>
      induction p using AddMonoidAlgebra.induction_linear with
      | zero => simp
      | add p₁ p₂ h₁ h₂ =>
        rw [Finsupp.single_add, map_add, map_add, h₁, h₂]
      | single u c =>
        have hinv : invLin (Finsupp.single q (AddMonoidAlgebra.single u c)) =
            LaurentPullbackAlgebra.toLaurentLinear.symm
              (AddMonoidAlgebra.single (rep q + A.mulVec u) c) := by
          dsimp [invLin]
          rw [Finsupp.linearCombination_single, LaurentPullbackAlgebra.smul_def,
            laurentPullback_single]
          apply LaurentPullbackAlgebra.toLaurent.injective
          change AddMonoidAlgebra.single (A.mulVec u) c *
              AddMonoidAlgebra.single (rep q) (1 : k) =
            AddMonoidAlgebra.single (rep q + A.mulVec u) c
          rw [AddMonoidAlgebra.single_mul_single, mul_one, add_comm]
        rw [hinv]
        change toFunBase (AddMonoidAlgebra.single (rep q + A.mulVec u) c) = _
        rw [htoFunBase_single]
        have hequ : e (rep q + A.mulVec u) = (q, u) := e.right_inv (q, u)
        rw [hequ]
  exact (LinearEquiv.ofBijective invLin ⟨hleft.injective, hright.surjective⟩).symm

/-- Explicit `LaurentAlgebra k r`-basis `{single (Quotient.out q) 1}` of
`LaurentPullbackAlgebra k A` indexed by `(Fin r → ℤ) ⧸ range A.mulVecLin`. -/
def laurentPullbackBasis (k : Type*) [CommRing k] {r : ℕ}
    {A : Matrix (Fin r) (Fin r) ℤ} (hA : A.det ≠ 0) :
    Module.Basis ((Fin r → ℤ) ⧸ LinearMap.range A.mulVecLin) (LaurentAlgebra k r)
      (LaurentPullbackAlgebra k A) :=
  Module.Basis.ofRepr (laurentPullbackLinearEquiv k hA)

theorem laurentPullbackBasis_apply (k : Type*) [CommRing k] {r : ℕ}
    {A : Matrix (Fin r) (Fin r) ℤ} (hA : A.det ≠ 0)
    (q : (Fin r → ℤ) ⧸ LinearMap.range A.mulVecLin) :
    laurentPullbackBasis k hA q =
      LaurentPullbackAlgebra.toLaurent.symm (AddMonoidAlgebra.single (Quotient.out q) (1 : k)) := by
  change (Finsupp.linearCombination (LaurentAlgebra k r) fun q' =>
      LaurentPullbackAlgebra.toLaurent.symm (AddMonoidAlgebra.single (Quotient.out q') (1 : k)))
    (Finsupp.single q 1) = _
  rw [Finsupp.linearCombination_single, one_smul]

/-- `L_r` is a free `L_r`-module via `laurentPullback k A` whenever `A.det ≠ 0`. -/
theorem laurentPullback_free (k : Type*) [CommRing k] {r : ℕ}
    {A : Matrix (Fin r) (Fin r) ℤ} (hA : A.det ≠ 0) :
    Module.Free (LaurentAlgebra k r) (LaurentPullbackAlgebra k A) :=
  Module.Free.of_basis (laurentPullbackBasis k hA)

/-- `L_r` is a flat `L_r`-module via `laurentPullback k A` whenever `A.det ≠ 0`. -/
theorem laurentPullback_flat (k : Type*) [CommRing k] {r : ℕ}
    {A : Matrix (Fin r) (Fin r) ℤ} (hA : A.det ≠ 0) :
    Module.Flat (LaurentAlgebra k r) (LaurentPullbackAlgebra k A) := by
  have := laurentPullback_free k hA
  infer_instance

/-- Rank of `L_r` as a free `L_r`-module via `laurentPullback k A` equals `A.det.natAbs`. -/
theorem laurentPullback_finrank (k : Type*) [CommRing k] [Nontrivial k] {r : ℕ}
    {A : Matrix (Fin r) (Fin r) ℤ} (hA : A.det ≠ 0) :
    Module.finrank (LaurentAlgebra k r) (LaurentPullbackAlgebra k A) = A.det.natAbs := by
  have : Finite ((Fin r → ℤ) ⧸ LinearMap.range A.mulVecLin) :=
    finite_quotient_lattice_of_det_ne_zero hA
  let : Fintype ((Fin r → ℤ) ⧸ LinearMap.range A.mulVecLin) := Fintype.ofFinite _
  rw [Module.finrank_eq_card_basis (laurentPullbackBasis k hA), ← Nat.card_eq_fintype_card,
    card_quotient_lattice_eq_natAbs_det hA]

end LaurentPullback

/-! ### Section 6: Tor vanishing and zero-th Tor `|det A|` (Paper F Theorem 6.1) -/

section LaurentTor

variable (k : Type*) [CommRing k] {r : ℕ}

/-- Flatness exactness: tensoring any exact sequence of `L_r`-modules with
`LaurentPullbackAlgebra k A` preserves exactness. -/
theorem laurentTor_exact {A : Matrix (Fin r) (Fin r) ℤ} (hA : A.det ≠ 0)
    {M₁ M₂ M₃ : Type*} [AddCommGroup M₁] [Module (LaurentAlgebra k r) M₁]
    [AddCommGroup M₂] [Module (LaurentAlgebra k r) M₂]
    [AddCommGroup M₃] [Module (LaurentAlgebra k r) M₃]
    {f : M₁ →ₗ[LaurentAlgebra k r] M₂} {g : M₂ →ₗ[LaurentAlgebra k r] M₃}
    (hex : Function.Exact f g) :
    Function.Exact
      (f.lTensor (LaurentPullbackAlgebra k A))
      (g.lTensor (LaurentPullbackAlgebra k A)) := by
  have := laurentPullback_flat k hA
  exact Module.Flat.lTensor_exact (LaurentPullbackAlgebra k A) hex

/-- **Higher Tor vanishing (`Tor_p(L_r, M) = 0` for `p > 0`)**: for any exact sequence
`P_{p+1} →[d_{p+1}] P_p →[d_p] P_{p-1}` in a projective/free resolution of any `L_r`-module,
the `p`-th homology after tensoring with `LaurentPullbackAlgebra k A` is trivial
(`Subsingleton`). -/
theorem laurentTor_eq_zero_of_pos {A : Matrix (Fin r) (Fin r) ℤ} (hA : A.det ≠ 0)
    {P₁ P₂ P₃ : Type*} [AddCommGroup P₁] [Module (LaurentAlgebra k r) P₁]
    [AddCommGroup P₂] [Module (LaurentAlgebra k r) P₂]
    [AddCommGroup P₃] [Module (LaurentAlgebra k r) P₃]
    {d₂ : P₁ →ₗ[LaurentAlgebra k r] P₂} {d₁ : P₂ →ₗ[LaurentAlgebra k r] P₃}
    (hex : Function.Exact d₂ d₁) :
    LinearMap.range (d₂.lTensor (LaurentPullbackAlgebra k A)) =
      LinearMap.ker (d₁.lTensor (LaurentPullbackAlgebra k A)) ∧
    Subsingleton
      (LinearMap.ker (d₁.lTensor (LaurentPullbackAlgebra k A)) ⧸
        (LinearMap.range (d₂.lTensor (LaurentPullbackAlgebra k A))).comap
          (LinearMap.ker (d₁.lTensor (LaurentPullbackAlgebra k A))).subtype) := by
  have hEq :
      LinearMap.range (d₂.lTensor (LaurentPullbackAlgebra k A)) =
        LinearMap.ker (d₁.lTensor (LaurentPullbackAlgebra k A)) :=
    (LinearMap.exact_iff.mp (laurentTor_exact k hA hex)).symm
  refine ⟨hEq, ?_⟩
  rw [hEq, Submodule.comap_subtype_self]
  infer_instance

/-- The augmentation homomorphism `laurentAugment : L_r →ₐ[k] k`, evaluating all `t_i = 1`
(sending `single v c ↦ c`). -/
def laurentAugment (r : ℕ) : LaurentAlgebra k r →ₐ[k] k :=
  AddMonoidAlgebra.lift k k (Fin r → ℤ) 1

@[simp]
theorem laurentAugment_single (v : Fin r → ℤ) (c : k) :
    laurentAugment k r (AddMonoidAlgebra.single v c) = c := by
  simp [laurentAugment]

/-- The augmentation ideal `I_aug = ⟨t_1 - 1, ..., t_r - 1⟩` of `L_r`. -/
def laurentAugIdeal (r : ℕ) : Ideal (LaurentAlgebra k r) :=
  Ideal.span (Set.range fun i : Fin r => AddMonoidAlgebra.single (Pi.single i (1 : ℤ)) (1 : k) - 1)

/-- The augmentation ideal `⟨t_1 - 1, ..., t_r - 1⟩` coincides with `ker(laurentAugment)`. -/
theorem laurentAugIdeal_eq_ker_laurentAugment (r : ℕ) :
    laurentAugIdeal k r = RingHom.ker (laurentAugment k r).toRingHom := by
  apply le_antisymm
  · rw [laurentAugIdeal, Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    simp [RingHom.mem_ker]
  · intro f hf
    have hmon : ∀ v : Fin r → ℤ,
        AddMonoidAlgebra.single v (1 : k) - 1 ∈ laurentAugIdeal k r := by
      have hgen : ∀ i : Fin r,
          AddMonoidAlgebra.single (Pi.single i (1 : ℤ)) (1 : k) - 1 ∈ laurentAugIdeal k r :=
        fun i => Ideal.subset_span ⟨i, rfl⟩
      have hneg : ∀ u : Fin r → ℤ,
          AddMonoidAlgebra.single u (1 : k) - 1 ∈ laurentAugIdeal k r →
          AddMonoidAlgebra.single (-u) (1 : k) - 1 ∈ laurentAugIdeal k r := by
        intro u hu
        have hmul :
            AddMonoidAlgebra.single (-u) (1 : k) - 1 =
              -(AddMonoidAlgebra.single (-u) (1 : k)) *
                (AddMonoidAlgebra.single u (1 : k) - 1) := by
          rw [mul_sub, neg_mul, neg_mul, AddMonoidAlgebra.single_mul_single, neg_add_cancel,
            mul_one, mul_one, ← AddMonoidAlgebra.one_def]
          abel
        rw [hmul]
        exact Ideal.mul_mem_left _ _ hu
      have hadd : ∀ u w : Fin r → ℤ,
          AddMonoidAlgebra.single u (1 : k) - 1 ∈ laurentAugIdeal k r →
          AddMonoidAlgebra.single w (1 : k) - 1 ∈ laurentAugIdeal k r →
          AddMonoidAlgebra.single (u + w) (1 : k) - 1 ∈ laurentAugIdeal k r := by
        intro u w hu hw
        have hdecomp :
            AddMonoidAlgebra.single (u + w) (1 : k) - 1 =
              (AddMonoidAlgebra.single u (1 : k) - 1) * AddMonoidAlgebra.single w (1 : k) +
                (AddMonoidAlgebra.single w (1 : k) - 1) := by
          rw [sub_mul, AddMonoidAlgebra.single_mul_single, mul_one, one_mul]
          abel
        rw [hdecomp]
        exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ hu) hw
      have hzsmul : ∀ (n : ℤ) (i : Fin r),
          AddMonoidAlgebra.single (n • Pi.single i (1 : ℤ)) (1 : k) - 1 ∈ laurentAugIdeal k r := by
        intro n i
        induction n using Int.induction_on with
        | zero =>
          simp [AddMonoidAlgebra.one_def]
        | succ m ih =>
          rw [add_zsmul, one_zsmul]
          exact hadd _ _ ih (hgen i)
        | pred m ih =>
          have hsub :
              (-(m : ℤ) - 1) • (Pi.single i (1 : ℤ) : Fin r → ℤ) =
                (-(m : ℤ) • (Pi.single i (1 : ℤ) : Fin r → ℤ)) +
                  -(Pi.single i (1 : ℤ) : Fin r → ℤ) := by
            rw [sub_zsmul, one_zsmul]
          rw [hsub]
          exact hadd _ _ ih (hneg _ (hgen i))
      intro v
      have hv : v = ∑ i : Fin r, (v i) • Pi.single i (1 : ℤ) := by
        ext j
        simp [Finset.sum_apply, Pi.single_apply]
      rw [hv]
      have hsum : ∀ s : Finset (Fin r),
          AddMonoidAlgebra.single (∑ i ∈ s, (v i) • Pi.single i (1 : ℤ)) (1 : k) - 1 ∈
            laurentAugIdeal k r := by
        intro s
        classical
        induction s using Finset.induction_on with
        | empty => simp [AddMonoidAlgebra.one_def]
        | @insert a s' ha ih =>
          rw [Finset.sum_insert ha]
          exact hadd _ _ (hzsmul (v a) a) ih
      exact hsum Finset.univ
    -- Write `f = f - algebraMap k L_r (laurentAugment f)` and expand in `single v c`.
    have hf0 : laurentAugment k r f = 0 := hf
    have hdiff : ∀ x : LaurentAlgebra k r,
        x - algebraMap k (LaurentAlgebra k r) (laurentAugment k r x) ∈ laurentAugIdeal k r := by
      intro x
      induction x using AddMonoidAlgebra.induction_linear with
      | zero => simp
      | add x y hx hy =>
        have h : x + y - algebraMap k (LaurentAlgebra k r) (laurentAugment k r (x + y)) =
            (x - algebraMap k (LaurentAlgebra k r) (laurentAugment k r x)) +
              (y - algebraMap k (LaurentAlgebra k r) (laurentAugment k r y)) := by
          rw [map_add, map_add]
          abel
        rw [h]
        exact Ideal.add_mem _ hx hy
      | single v c =>
        rw [laurentAugment_single]
        have h : AddMonoidAlgebra.single v c - algebraMap k (LaurentAlgebra k r) c =
            algebraMap k (LaurentAlgebra k r) c * (AddMonoidAlgebra.single v (1 : k) - 1) := by
          rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, smul_sub,
            AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one]
        rw [h]
        exact Ideal.mul_mem_left _ _ (hmon v)
    simpa [hf0] using hdiff f

/-- The base ring `k` viewed as an `L_r`-algebra via `laurentAugment k r` (evaluating `t_i = 1`). -/
def LaurentAugmentBase (k : Type*) (_r : ℕ) : Type _ :=
  k

namespace LaurentAugmentBase

variable {k : Type*} [CommRing k] {r : ℕ}

instance instCommRing : CommRing (LaurentAugmentBase k r) :=
  inferInstanceAs (CommRing k)

instance instAlgebraBase : Algebra k (LaurentAugmentBase k r) :=
  Algebra.id k

instance instAlgebraLaurent : Algebra (LaurentAlgebra k r) (LaurentAugmentBase k r) :=
  (laurentAugment k r).toRingHom.toAlgebra

instance instIsScalarTower : IsScalarTower k (LaurentAlgebra k r) (LaurentAugmentBase k r) :=
  IsScalarTower.of_algebraMap_eq' (laurentAugment k r).comp_algebraMap.symm

/-- Linear equivalence between `LaurentAugmentBase k r` and `k`. -/
def toBase : LaurentAugmentBase k r ≃ₗ[k] k :=
  LinearEquiv.refl k k

end LaurentAugmentBase

/-- **Zero-th Tor equivalence**:
`L_r ⊗_{[A]^*} k ≃ₗ[k] (((Fin r → ℤ) ⧸ range A.mulVecLin) →₀ k)`. -/
def laurentTorZeroEquiv {A : Matrix (Fin r) (Fin r) ℤ} (hA : A.det ≠ 0) :
    (LaurentPullbackAlgebra k A ⊗[LaurentAlgebra k r] LaurentAugmentBase k r) ≃ₗ[k]
      (((Fin r → ℤ) ⧸ LinearMap.range A.mulVecLin) →₀ k) := by
  classical
  let Q := (Fin r → ℤ) ⧸ LinearMap.range A.mulVecLin
  let L := LaurentAlgebra k r
  let e1 : (LaurentPullbackAlgebra k A ⊗[L] LaurentAugmentBase k r) ≃ₗ[k]
      ((Q →₀ L) ⊗[L] LaurentAugmentBase k r) :=
    (LinearEquiv.rTensor (LaurentAugmentBase k r)
      (laurentPullbackLinearEquiv k hA)).restrictScalars k
  let e2 : ((Q →₀ L) ⊗[L] LaurentAugmentBase k r) ≃ₗ[k]
      (Q →₀ (L ⊗[L] LaurentAugmentBase k r)) :=
    (TensorProduct.finsuppLeft L L L (LaurentAugmentBase k r) Q).restrictScalars k
  let e3 : (Q →₀ (L ⊗[L] LaurentAugmentBase k r)) ≃ₗ[k] (Q →₀ k) :=
    Finsupp.mapRange.linearEquiv
      (((TensorProduct.lid L (LaurentAugmentBase k r)).restrictScalars k).trans
        LaurentAugmentBase.toBase)
  exact e1.trans (e2.trans e3)

/-- **Paper F Theorem 6.1 (Laurent Tor_0 rank formula)**: for any `[CommRing k]` with
`[StrongRankCondition k]` (in particular any field `k`) and `A : Matrix (Fin r) (Fin r) ℤ` with
`A.det ≠ 0`, `Module.finrank k (L_r ⊗_{[A]^*} k) = A.det.natAbs`. -/
theorem laurentTor_zero_finrank_eq_natAbs_det [StrongRankCondition k]
    {A : Matrix (Fin r) (Fin r) ℤ} (hA : A.det ≠ 0) :
    Module.finrank k (LaurentPullbackAlgebra k A ⊗[LaurentAlgebra k r] LaurentAugmentBase k r) =
      A.det.natAbs := by
  have : Finite ((Fin r → ℤ) ⧸ LinearMap.range A.mulVecLin) :=
    finite_quotient_lattice_of_det_ne_zero hA
  let : Fintype ((Fin r → ℤ) ⧸ LinearMap.range A.mulVecLin) := Fintype.ofFinite _
  rw [(laurentTorZeroEquiv k hA).finrank_eq, Module.finrank_finsupp_self,
    ← Nat.card_eq_fintype_card, card_quotient_lattice_eq_natAbs_det hA]

/-- Explicit quotient-ring presentation of `Tor_0`:
`L_r ⧸ Ideal.map (laurentPullback k A) (laurentAugIdeal k r) ≃ₐ[k] AddMonoidAlgebra k Q`
where `Q = (Fin r → ℤ) ⧸ range A.mulVecLin`. -/
def laurentPullbackQuotientEquiv {A : Matrix (Fin r) (Fin r) ℤ} (hA : A.det ≠ 0) :
    (LaurentAlgebra k r ⧸
        Ideal.map (laurentPullback k A).toRingHom (laurentAugIdeal k r)) ≃ₐ[k]
      AddMonoidAlgebra k ((Fin r → ℤ) ⧸ LinearMap.range A.mulVecLin) := by
  let Q := (Fin r → ℤ) ⧸ LinearMap.range A.mulVecLin
  let mk : (Fin r → ℤ) →+ Q := (LinearMap.range A.mulVecLin).mkQ.toAddMonoidHom
  let π : LaurentAlgebra k r →ₐ[k] AddMonoidAlgebra k Q :=
    AddMonoidAlgebra.mapDomainAlgHom k k mk
  have hout : ∀ q : Q, mk (Quotient.out q) = q := Quotient.out_eq
  have hsurj : Function.Surjective π := by
    intro y
    induction y using AddMonoidAlgebra.induction_linear with
    | zero => exact ⟨0, map_zero π⟩
    | add y₁ y₂ h₁ h₂ =>
      rcases h₁ with ⟨x₁, rfl⟩
      rcases h₂ with ⟨x₂, rfl⟩
      exact ⟨x₁ + x₂, map_add π x₁ x₂⟩
    | single q c =>
      refine ⟨AddMonoidAlgebra.single (Quotient.out q) c, ?_⟩
      simp [π, hout]
  have hker : RingHom.ker π.toRingHom =
      Ideal.map (laurentPullback k A).toRingHom (laurentAugIdeal k r) := by
    apply le_antisymm
    · intro x hx
      let g : Q →₀ LaurentAlgebra k r :=
        laurentPullbackLinearEquiv k hA (LaurentPullbackAlgebra.toLaurent.symm x)
      have hx_eq : x = g.sum fun q p =>
          laurentPullback k A p * AddMonoidAlgebra.single (Quotient.out q) (1 : k) := by
        have hback := congr_arg LaurentPullbackAlgebra.toLaurent
          ((laurentPullbackLinearEquiv k hA).symm_apply_apply
            (LaurentPullbackAlgebra.toLaurent.symm x))
        change LaurentPullbackAlgebra.toLaurent
            ((Finsupp.linearCombination (LaurentAlgebra k r) fun q' : Q =>
                LaurentPullbackAlgebra.toLaurent.symm
                  (AddMonoidAlgebra.single (Quotient.out q') (1 : k))) g) = x at hback
        rw [← hback, Finsupp.linearCombination_apply, Finsupp.sum, map_sum]
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [LaurentPullbackAlgebra.smul_def]
        rfl
      have hπx : π x = g.sum fun q p =>
          AddMonoidAlgebra.single q (laurentAugment k r p) := by
        rw [hx_eq, Finsupp.sum, map_sum]
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [map_mul]
        have h1 : π (laurentPullback k A (g q)) =
            algebraMap k (AddMonoidAlgebra k Q) (laurentAugment k r (g q)) := by
          induction g q using AddMonoidAlgebra.induction_linear with
          | zero => simp
          | add p₁ p₂ h₁ h₂ => simp [map_add, h₁, h₂]
          | single u c =>
            have h0 : mk (A.mulVec u) = 0 :=
              (Submodule.Quotient.mk_eq_zero _).mpr ⟨u, rfl⟩
            simp [π, h0, Algebra.algebraMap_eq_smul_one, AddMonoidAlgebra.one_def,
              AddMonoidAlgebra.smul_single]
        have h2 : π (AddMonoidAlgebra.single (Quotient.out q) (1 : k)) =
            AddMonoidAlgebra.single q (1 : k) := by
          simp [π, hout]
        rw [h1, h2, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
          AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one]
      have hπ0 : π x = 0 := hx
      rw [hπ0] at hπx
      have hcoeff : ∀ q : Q, laurentAugment k r (g q) = 0 := by
        intro q
        classical
        let ev : AddMonoidAlgebra k Q →ₗ[k] k :=
          (Finsupp.lapply q).comp (AddMonoidAlgebra.coeffLinearEquiv k).toLinearMap
        have hq := congr_arg ev hπx.symm
        rw [Finsupp.sum, map_sum, map_zero] at hq
        rw [Finset.sum_eq_single q] at hq
        · simpa [ev, AddMonoidAlgebra.coeff_single] using hq
        · intro q' _ hne
          change (AddMonoidAlgebra.single q' (laurentAugment k r (g q'))).coeff q = 0
          simp [AddMonoidAlgebra.coeff_single, hne]
        · intro hnot
          have hgq : g q = 0 := Finsupp.notMem_support_iff.mp hnot
          simp [hgq]
      rw [hx_eq, Finsupp.sum]
      refine Submodule.sum_mem _ fun q _ => Ideal.mul_mem_right _ _ ?_
      apply Ideal.mem_map_of_mem
      rw [laurentAugIdeal_eq_ker_laurentAugment]
      exact hcoeff q
    · rw [Ideal.map_le_iff_le_comap, laurentAugIdeal, Ideal.span_le]
      rintro _ ⟨i, rfl⟩
      simp only [SetLike.mem_coe, Ideal.mem_comap, RingHom.mem_ker, AlgHom.toRingHom_eq_coe,
        RingHom.coe_coe, map_sub, map_one, laurentPullback_single]
      have h0 : mk (A.col i) = 0 :=
        (Submodule.Quotient.mk_eq_zero _).mpr ⟨Pi.single i 1, Matrix.mulVec_single_one A i⟩
      simp [π, h0, AddMonoidAlgebra.one_def]
  exact (Ideal.quotientEquivAlgOfEq k hker.symm).trans
    (Ideal.quotientKerAlgEquivOfSurjective hsurj)

/-- Dimension of the explicit quotient `L_r ⧸ Ideal.span {laurentPullback A (t_i - 1) | i}`
equals `A.det.natAbs`. -/
theorem laurentPullback_quotient_finrank_eq_natAbs_det [StrongRankCondition k]
    {A : Matrix (Fin r) (Fin r) ℤ} (hA : A.det ≠ 0) :
    Module.finrank k
      (LaurentAlgebra k r ⧸
        Ideal.span (Set.range fun i : Fin r =>
          laurentPullback k A (AddMonoidAlgebra.single (Pi.single i (1 : ℤ)) (1 : k) - 1))) =
      A.det.natAbs := by
  have hI :
      Ideal.span (Set.range fun i : Fin r =>
          laurentPullback k A (AddMonoidAlgebra.single (Pi.single i (1 : ℤ)) (1 : k) - 1)) =
        Ideal.map (laurentPullback k A).toRingHom (laurentAugIdeal k r) := by
    rw [laurentAugIdeal, Ideal.map_span, ← Set.range_comp]
    rfl
  rw [hI]
  have : Finite ((Fin r → ℤ) ⧸ LinearMap.range A.mulVecLin) :=
    finite_quotient_lattice_of_det_ne_zero hA
  let : Fintype ((Fin r → ℤ) ⧸ LinearMap.range A.mulVecLin) := Fintype.ofFinite _
  rw [(laurentPullbackQuotientEquiv k hA).toLinearEquiv.finrank_eq,
    (AddMonoidAlgebra.coeffLinearEquiv k).finrank_eq,
    Module.finrank_finsupp_self, ← Nat.card_eq_fintype_card,
    card_quotient_lattice_eq_natAbs_det hA]

end LaurentTor

/-! ### Section 7: Combined Paper F Theorem 6.1 — Product stability with invertible Adams maps -/

section ProductStability

variable (k : Type*) [CommRing k] {r : ℕ} {H : Type*} [CommRing H] [Algebra k H]

/-- The product endomorphism `laurentPullback k A ⊗ Φ` on `L_r ⊗[k] H`. -/
def productEndo (A : Matrix (Fin r) (Fin r) ℤ) (Φ : H →ₐ[k] H) :
    (LaurentAlgebra k r ⊗[k] H) →ₐ[k] (LaurentAlgebra k r ⊗[k] H) :=
  Algebra.TensorProduct.map (laurentPullback k A) Φ

/-- `L_r ⊗[k] H` viewed as an algebra over itself via `productEndo k A Φ`. -/
def ProductPullbackAlgebra (k : Type*) [CommRing k] {r : ℕ} {H : Type*} [CommRing H] [Algebra k H]
    (_A : Matrix (Fin r) (Fin r) ℤ) (_Φ : H →ₐ[k] H) : Type _ :=
  LaurentAlgebra k r ⊗[k] H

namespace ProductPullbackAlgebra

variable {k : Type*} [CommRing k] {r : ℕ} {H : Type*} [CommRing H] [Algebra k H]
  {A : Matrix (Fin r) (Fin r) ℤ} {Φ : H →ₐ[k] H}

instance instCommRing : CommRing (ProductPullbackAlgebra k A Φ) :=
  inferInstanceAs (CommRing (LaurentAlgebra k r ⊗[k] H))

/-- Ring equivalence between `ProductPullbackAlgebra k A Φ` and `L_r ⊗[k] H`. -/
def toTensor : ProductPullbackAlgebra k A Φ ≃+* (LaurentAlgebra k r ⊗[k] H) :=
  RingEquiv.refl _

instance instAlgebraBase : Algebra k (ProductPullbackAlgebra k A Φ) :=
  inferInstanceAs (Algebra k (LaurentAlgebra k r ⊗[k] H))

/-- `k`-linear equivalence between `ProductPullbackAlgebra k A Φ` and `L_r ⊗[k] H`. -/
def toTensorLinear : ProductPullbackAlgebra k A Φ ≃ₗ[k] (LaurentAlgebra k r ⊗[k] H) :=
  LinearEquiv.refl k _

instance instAlgebraProduct :
    Algebra (LaurentAlgebra k r ⊗[k] H) (ProductPullbackAlgebra k A Φ) :=
  (productEndo k A Φ).toRingHom.toAlgebra

instance instIsScalarTower :
    IsScalarTower k (LaurentAlgebra k r ⊗[k] H) (ProductPullbackAlgebra k A Φ) :=
  IsScalarTower.of_algebraMap_eq' (productEndo k A Φ).comp_algebraMap.symm

theorem smul_def (e : LaurentAlgebra k r ⊗[k] H) (x : ProductPullbackAlgebra k A Φ) :
    e • x = toTensor.symm (productEndo k A Φ e * toTensor x) :=
  rfl

end ProductPullbackAlgebra

/-- Explicit `(L_r ⊗[k] H)`-linear equivalence showing `ProductPullbackAlgebra k A Φ.toAlgHom` is
free of rank `|det A|` whenever `A.det ≠ 0` and `Φ : H ≃ₐ[k] H` is bijective. -/
def productPullbackLinearEquiv {A : Matrix (Fin r) (Fin r) ℤ} (hA : A.det ≠ 0) (Φ : H ≃ₐ[k] H) :
    ProductPullbackAlgebra k A Φ.toAlgHom ≃ₗ[LaurentAlgebra k r ⊗[k] H]
      (((Fin r → ℤ) ⧸ LinearMap.range A.mulVecLin) →₀ (LaurentAlgebra k r ⊗[k] H)) := by
  classical
  let Q := (Fin r → ℤ) ⧸ LinearMap.range A.mulVecLin
  let L := LaurentAlgebra k r
  let E := L ⊗[k] H
  let invLin : (Q →₀ E) →ₗ[E] ProductPullbackAlgebra k A Φ.toAlgHom :=
    Finsupp.linearCombination E fun q : Q =>
      ProductPullbackAlgebra.toTensor.symm
        (AddMonoidAlgebra.single (Quotient.out q) (1 : k) ⊗ₜ[k] (1 : H))
  let eFinsupp : (Q →₀ E) ≃ₗ[k] ((Q →₀ L) ⊗[k] H) :=
    (TensorProduct.finsuppLeft k k L H Q).symm
  let eL : (Q →₀ L) ≃ₗ[k] L :=
    ((laurentPullbackLinearEquiv k hA).symm.restrictScalars k).trans
      LaurentPullbackAlgebra.toLaurentLinear
  let eProd : (Q →₀ E) ≃ₗ[k] ProductPullbackAlgebra k A Φ.toAlgHom :=
    (eFinsupp.trans (TensorProduct.congr eL Φ.toLinearEquiv)).trans
      ProductPullbackAlgebra.toTensorLinear.symm
  have hagree : ∀ g : Q →₀ E, invLin g = eProd g := by
    intro g
    induction g using Finsupp.induction_linear with
    | zero => simp
    | add g₁ g₂ h₁ h₂ => rw [map_add, map_add, h₁, h₂]
    | single q e =>
      induction e using TensorProduct.inductionOn with
      | tmul p h =>
        apply ProductPullbackAlgebra.toTensor.injective
        have hlhs : ProductPullbackAlgebra.toTensor (invLin (Finsupp.single q (p ⊗ₜ[k] h))) =
            (laurentPullback k A p * AddMonoidAlgebra.single (Quotient.out q) (1 : k)) ⊗ₜ[k]
              Φ h := by
          dsimp [invLin]
          rw [Finsupp.linearCombination_single, ProductPullbackAlgebra.smul_def]
          change (laurentPullback k A p ⊗ₜ[k] Φ h) *
              (AddMonoidAlgebra.single (Quotient.out q) (1 : k) ⊗ₜ[k] (1 : H)) = _
          rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one]
        have hrhs : ProductPullbackAlgebra.toTensor (eProd (Finsupp.single q (p ⊗ₜ[k] h))) =
            (laurentPullback k A p * AddMonoidAlgebra.single (Quotient.out q) (1 : k)) ⊗ₜ[k]
              Φ h := by
          change (TensorProduct.congr eL Φ.toLinearEquiv)
            ((TensorProduct.finsuppLeft k k L H Q).symm (Finsupp.single q (p ⊗ₜ[k] h))) = _
          rw [TensorProduct.finsuppLeft_symm_apply_single, TensorProduct.congr_tmul]
          congr 1
          change LaurentPullbackAlgebra.toLaurent
            ((Finsupp.linearCombination L fun q' : Q =>
                LaurentPullbackAlgebra.toLaurent.symm
                  (AddMonoidAlgebra.single (Quotient.out q') (1 : k)))
              (Finsupp.single q p)) = _
          rw [Finsupp.linearCombination_single, LaurentPullbackAlgebra.smul_def]
          rfl
        exact hlhs.trans hrhs.symm
      | add e₁ e₂ h₁ h₂ =>
        rw [Finsupp.single_add, map_add, map_add, h₁, h₂]
  have hbij : Function.Bijective invLin := by
    have hfun : (invLin : (Q →₀ E) → ProductPullbackAlgebra k A Φ.toAlgHom) = eProd :=
      funext hagree
    rw [hfun]
    exact eProd.bijective
  exact (LinearEquiv.ofBijective invLin hbij).symm

/-- Explicit basis `{single (Quotient.out q) 1 ⊗ 1}` of `L_r ⊗[k] H` over itself via
`laurentPullback k A ⊗ Φ`. -/
def productPullbackBasis {A : Matrix (Fin r) (Fin r) ℤ} (hA : A.det ≠ 0) (Φ : H ≃ₐ[k] H) :
    Module.Basis ((Fin r → ℤ) ⧸ LinearMap.range A.mulVecLin) (LaurentAlgebra k r ⊗[k] H)
      (ProductPullbackAlgebra k A Φ.toAlgHom) :=
  Module.Basis.ofRepr (productPullbackLinearEquiv k hA Φ)

theorem productPullback_free {A : Matrix (Fin r) (Fin r) ℤ} (hA : A.det ≠ 0) (Φ : H ≃ₐ[k] H) :
    Module.Free (LaurentAlgebra k r ⊗[k] H) (ProductPullbackAlgebra k A Φ.toAlgHom) :=
  Module.Free.of_basis (productPullbackBasis k hA Φ)

theorem productPullback_flat {A : Matrix (Fin r) (Fin r) ℤ} (hA : A.det ≠ 0) (Φ : H ≃ₐ[k] H) :
    Module.Flat (LaurentAlgebra k r ⊗[k] H) (ProductPullbackAlgebra k A Φ.toAlgHom) := by
  have := productPullback_free k hA Φ
  infer_instance

theorem productPullback_finrank [Nontrivial (LaurentAlgebra k r ⊗[k] H)]
    {A : Matrix (Fin r) (Fin r) ℤ} (hA : A.det ≠ 0) (Φ : H ≃ₐ[k] H) :
    Module.finrank (LaurentAlgebra k r ⊗[k] H) (ProductPullbackAlgebra k A Φ.toAlgHom) =
      A.det.natAbs := by
  have : Finite ((Fin r → ℤ) ⧸ LinearMap.range A.mulVecLin) :=
    finite_quotient_lattice_of_det_ne_zero hA
  let : Fintype ((Fin r → ℤ) ⧸ LinearMap.range A.mulVecLin) := Fintype.ofFinite _
  rw [Module.finrank_eq_card_basis (productPullbackBasis k hA Φ), ← Nat.card_eq_fintype_card,
    card_quotient_lattice_eq_natAbs_det hA]

/-- Higher Tor vanishing for the product pullback `laurentPullback k A ⊗ Φ`: exactness is
preserved by tensoring with `ProductPullbackAlgebra k A Φ.toAlgHom`. -/
theorem productPullback_tor_exact {A : Matrix (Fin r) (Fin r) ℤ} (hA : A.det ≠ 0) (Φ : H ≃ₐ[k] H)
    {M₁ M₂ M₃ : Type*} [AddCommGroup M₁] [Module (LaurentAlgebra k r ⊗[k] H) M₁]
    [AddCommGroup M₂] [Module (LaurentAlgebra k r ⊗[k] H) M₂]
    [AddCommGroup M₃] [Module (LaurentAlgebra k r ⊗[k] H) M₃]
    {f : M₁ →ₗ[LaurentAlgebra k r ⊗[k] H] M₂} {g : M₂ →ₗ[LaurentAlgebra k r ⊗[k] H] M₃}
    (hex : Function.Exact f g) :
    Function.Exact
      (f.lTensor (ProductPullbackAlgebra k A Φ.toAlgHom))
      (g.lTensor (ProductPullbackAlgebra k A Φ.toAlgHom)) := by
  have := productPullback_flat k hA Φ
  exact Module.Flat.lTensor_exact (ProductPullbackAlgebra k A Φ.toAlgHom) hex

/-- The base ring `k` viewed as an `(L_r ⊗[k] H)`-algebra via `laurentAugment k r ⊗ ε_H`. -/
def ProductAugmentBase (k : Type*) [CommRing k] (_r : ℕ) {H : Type*} [CommRing H] [Algebra k H]
    (_εH : H →ₐ[k] k) : Type _ :=
  k

namespace ProductAugmentBase

variable {k : Type*} [CommRing k] {r : ℕ} {H : Type*} [CommRing H] [Algebra k H]
  {εH : H →ₐ[k] k}

instance instCommRing : CommRing (ProductAugmentBase k r εH) :=
  inferInstanceAs (CommRing k)

instance instAlgebraBase : Algebra k (ProductAugmentBase k r εH) :=
  Algebra.id k

/-- Product augmentation `L_r ⊗[k] H →ₐ[k] k` given by `laurentAugment k r ⊗ εH`. -/
def augHom (k : Type*) [CommRing k] (r : ℕ) {H : Type*} [CommRing H] [Algebra k H]
    (εH : H →ₐ[k] k) : (LaurentAlgebra k r ⊗[k] H) →ₐ[k] k :=
  Algebra.TensorProduct.lift (laurentAugment k r) εH (fun _ _ => Commute.all _ _)

instance instAlgebraProduct : Algebra (LaurentAlgebra k r ⊗[k] H) (ProductAugmentBase k r εH) :=
  (augHom k r εH).toRingHom.toAlgebra

instance instIsScalarTower :
    IsScalarTower k (LaurentAlgebra k r ⊗[k] H) (ProductAugmentBase k r εH) :=
  IsScalarTower.of_algebraMap_eq' (augHom k r εH).comp_algebraMap.symm

/-- Linear equivalence between `ProductAugmentBase k r εH` and `k`. -/
def toBase : ProductAugmentBase k r εH ≃ₗ[k] k :=
  LinearEquiv.refl k k

end ProductAugmentBase

/-- Fiber equivalence `(L_r ⊗[k] H) ⊗_{laurentPullback A ⊗ Φ} k ≃ₗ[k] (Q →₀ k)`. -/
def productPullbackFiberEquiv {A : Matrix (Fin r) (Fin r) ℤ} (hA : A.det ≠ 0) (Φ : H ≃ₐ[k] H)
    (εH : H →ₐ[k] k) :
    (ProductPullbackAlgebra k A Φ.toAlgHom ⊗[LaurentAlgebra k r ⊗[k] H]
        ProductAugmentBase k r εH) ≃ₗ[k]
      (((Fin r → ℤ) ⧸ LinearMap.range A.mulVecLin) →₀ k) := by
  classical
  let E := LaurentAlgebra k r ⊗[k] H
  let Q := (Fin r → ℤ) ⧸ LinearMap.range A.mulVecLin
  let e1 : (ProductPullbackAlgebra k A Φ.toAlgHom ⊗[E] ProductAugmentBase k r εH) ≃ₗ[k]
      ((Q →₀ E) ⊗[E] ProductAugmentBase k r εH) :=
    (LinearEquiv.rTensor (ProductAugmentBase k r εH)
      (productPullbackLinearEquiv k hA Φ)).restrictScalars k
  let e2 : ((Q →₀ E) ⊗[E] ProductAugmentBase k r εH) ≃ₗ[k]
      (Q →₀ (E ⊗[E] ProductAugmentBase k r εH)) :=
    (TensorProduct.finsuppLeft E E E (ProductAugmentBase k r εH) Q).restrictScalars k
  let e3 : (Q →₀ (E ⊗[E] ProductAugmentBase k r εH)) ≃ₗ[k] (Q →₀ k) :=
    Finsupp.mapRange.linearEquiv
      (((TensorProduct.lid E (ProductAugmentBase k r εH)).restrictScalars k).trans
        ProductAugmentBase.toBase)
  exact e1.trans (e2.trans e3)

/-- **Combined Paper F Theorem 6.1 fiber rank**: for any `A` with `A.det ≠ 0` and any algebra
automorphism `Φ : H ≃ₐ[k] H`, the augmented fiber
`(L_r ⊗[k] H) ⊗_{laurentPullback A ⊗ Φ} k` has `k`-rank `A.det.natAbs`. -/
theorem productPullback_fiber_finrank_eq_natAbs_det [StrongRankCondition k]
    {A : Matrix (Fin r) (Fin r) ℤ} (hA : A.det ≠ 0) (Φ : H ≃ₐ[k] H) (εH : H →ₐ[k] k) :
    Module.finrank k
      (ProductPullbackAlgebra k A Φ.toAlgHom ⊗[LaurentAlgebra k r ⊗[k] H]
        ProductAugmentBase k r εH) = A.det.natAbs := by
  have : Finite ((Fin r → ℤ) ⧸ LinearMap.range A.mulVecLin) :=
    finite_quotient_lattice_of_det_ne_zero hA
  let : Fintype ((Fin r → ℤ) ⧸ LinearMap.range A.mulVecLin) := Fintype.ofFinite _
  rw [(productPullbackFiberEquiv k hA Φ εH).finrank_eq, Module.finrank_finsupp_self,
    ← Nat.card_eq_fintype_card, card_quotient_lattice_eq_natAbs_det hA]

end ProductStability

section CombinedPaperF

/-- **Paper F Theorem 6.1 + Lemma 6.5 Combined Theorem**: for a commutative conilpotent
`k`-bialgebra `H` over a `ℚ`-algebra `k`, an integer matrix `A` with `A.det ≠ 0`, and any nonzero
rational `d : ℚ`, the product endomorphism `laurentPullback k A ⊗ Ψ_d` on `L_r ⊗[k] H` makes
`L_r ⊗[k] H` a free, flat module over itself of rank `A.det.natAbs` (with vanishing higher Tor),
and its augmented fiber over `k` has rank `A.det.natAbs`. -/
theorem conilpotentLaurent_adams_theorem (k : Type*) [CommRing k] [Algebra ℚ k]
    [StrongRankCondition k] {r : ℕ} {H : Type*} [CommRing H] [Bialgebra k H]
    (F : ConnectedFiltration k H)
    {A : Matrix (Fin r) (Fin r) ℤ} (hA : A.det ≠ 0) {d : ℚ} (hd : d ≠ 0) :
    Module.Free (LaurentAlgebra k r ⊗[k] H)
      (ProductPullbackAlgebra k A (adamsAlgHom F d)) ∧
    Module.Flat (LaurentAlgebra k r ⊗[k] H)
      (ProductPullbackAlgebra k A (adamsAlgHom F d)) ∧
    Module.finrank k
      (ProductPullbackAlgebra k A (adamsAlgHom F d) ⊗[LaurentAlgebra k r ⊗[k] H]
        ProductAugmentBase k r (Bialgebra.counitAlgHom k H)) = A.det.natAbs :=
  ⟨productPullback_free k hA (adamsAlgEquiv F d hd),
   productPullback_flat k hA (adamsAlgEquiv F d hd),
   productPullback_fiber_finrank_eq_natAbs_det k hA (adamsAlgEquiv F d hd)
     (Bialgebra.counitAlgHom k H)⟩

end CombinedPaperF

end ExoticS4.ConilpotentAdamsTor
