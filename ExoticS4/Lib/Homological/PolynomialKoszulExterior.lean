/-
Koszul resolution of polynomial rings `k[x₁, ..., x_n]`, exact computation of `Tor` and `Ext`
as the exterior algebra `Λ^*(k^n)`, and the antisymmetrization map into the cobar complex of
`𝔾_a^n`.
-/
module

public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Sort
public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.GroupTheory.Perm.Sign
public import Mathlib.LinearAlgebra.ExteriorAlgebra.Basic
public import Mathlib.LinearAlgebra.StdBasis
public import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Koszul Resolution of Polynomial Algebras, `Tor`/`Ext` Exterior Algebra, and Cobar Map

Pure-Mathlib homological algebra library supporting Paper X Theorem 8.5(1) and
`blueprint/notes-C-sec8-10.md` §B.6: the integral Koszul resolution of `R = k[x₁, ..., x_n]`
over any commutative ring `k`, the computation of `Tor_p^R(k, k)` and `Ext^p_R(k, k)` as the
exterior algebra `Λ^*(k^n)` (with an explicit `k`-algebra isomorphism to Mathlib's
`ExteriorAlgebra k (Fin n → k)`), and the antisymmetrization map into the algebraic cobar
complex of the additive group scheme `𝔾_a^n`.

## Main contents

1. **Koszul complex `K_•(R)` (`KoszulTerm`, `koszulDiff`, `koszulAug`)**:
   * `FinSubset n p := {s : Finset (Fin n) // s.card = p}` indexes the `n.choose p` basis elements
     of `Λ^p(k^n)`.
   * `KoszulTerm k n p := FinSubset n p → MvPolynomial (Fin n) k` is the free `R`-module of rank
     `n.choose p`, with `koszulDiff : KoszulTerm k n (p + 1) →ₗ[R] KoszulTerm k n p` and
     augmentation `koszulAug : KoszulTerm k n 0 →ₗ[R] AugModule k n` (`koszulDiff_sq`,
     `koszulAug_comp_koszulDiff`).
2. **Integral contracting homotopy & exactness (`koszulHomotopy`, `koszul_exact_resolution`)**:
   * Using the maximum active variable `m = max(α.support ∪ s)` on each monomial `x^α e_s`, we
     construct an integral `k`-linear contracting homotopy `koszulHomotopy` over any
     `[CommRing k]` (no `CharZero` or division by `n` required).
   * Proves `koszul_homotopy_eq_zero`, `koszul_homotopy_eq_pos`, `koszulAug_surjective`, and
     exactness at every degree `p ≥ 0` (`koszul_exact_zero`, `koszul_exact_pos`).
3. **`Tor`, `Ext`, graded exterior algebra, and `ExteriorAlgebra` isomorphism**:
   * `KoszulTor k n p` and `KoszulExt k n p` defined as the homology of `K_•(R) ⊗_R k` and
     cohomology of `Hom_R(K_•(R), k)`, with `koszulTorDiff_eq_zero`, `koszulExtDiff_eq_zero`,
     `koszulTorEquiv`, and `koszulExtEquiv`.
   * Explicit graded-commutative wedge product `wedgeProd` on `ExtTerm k n p` and `k`-algebra
     isomorphisms `extDirectSumAlgEquiv : ExtDirectSum k n ≃ₐ[k] ExteriorAlgebra k (Fin n → k)`
     and `koszulExtAlgEquiv : KoszulExtAlg k n ≃ₐ[k] ExteriorAlgebra k (Fin n → k)`.
   * Koszul Euler characteristic (`koszul_euler_char`) and Poincaré polynomial
     (`koszul_poincare_poly`).
4. **Cobar complex of `𝔾_a^n` and antisymmetrization (`cobarAntisymMap`)**:
   * Algebraic cobar complex `CobarTerm k n p := MvPolynomial (Fin p × Fin n) k` with face maps
     `cobarFace`, differential `dCobar` (`dCobar_sq`), cup product `cobarCup` (`cobarCup_leibniz`),
     and shuffle product `cobarShuffle`.
   * Antisymmetrization map `cobarAntisymMap : ExtTerm k n p →ₗ[k] CobarTerm k n p` satisfying
     `dCobar_comp_cobarAntisymMap`, `cobarAntisymMap_injective` (via an explicit integral left
     inverse `cobarAntisymLeftInv`), `cobarAntisymMap_wedgeProd` (exact shuffle compatibility),
     and injectivity into cohomology `cobarAntisymCohom_injective` whenever `p!` is regular in `k`.
-/

@[expose] public noncomputable section

namespace ExoticS4.PolynomialKoszulExterior

open scoped TensorProduct DirectSum

section Combinatorics

variable {n : ℕ}

/-- A `p`-element subset of `Fin n`, indexing the standard basis of `Λ^p(k^n)`. -/
abbrev FinSubset (n p : ℕ) := {s : Finset (Fin n) // s.card = p}

/-- The unique `0`-element subset of `Fin n`. -/
def emptySub (n : ℕ) : FinSubset n 0 := ⟨∅, Finset.card_empty⟩

theorem FinSubset.eq_emptySub (s : FinSubset n 0) : s = emptySub n :=
  Subtype.ext (Finset.card_eq_zero.mp s.property)

/-- Insert an element not already present into a `p`-subset to obtain a `(p + 1)`-subset. -/
def insertSub {p : ℕ} (s : FinSubset n p) {i : Fin n} (hi : i ∉ s.val) : FinSubset n (p + 1) :=
  ⟨insert i s.val, by rw [Finset.card_insert_of_notMem hi, s.property]⟩

/-- Erase an element from a `(p + 1)`-subset to obtain a `p`-subset. -/
def eraseSub {p : ℕ} (s : FinSubset n (p + 1)) {i : Fin n} (hi : i ∈ s.val) : FinSubset n p :=
  ⟨s.val.erase i, by have h := Finset.card_erase_of_mem hi; rw [s.property] at h; omega⟩

/-- The cardinality of `FinSubset n p` is `n.choose p`. -/
theorem card_finSubset (n p : ℕ) : Fintype.card (FinSubset n p) = n.choose p := by
  classical
  have h : Fintype.card (FinSubset n p) =
      ((Finset.univ : Finset (Fin n)).powersetCard p).card := by
    rw [← Fintype.card_coe]
    refine Fintype.card_congr
      { toFun := fun s => ⟨s.val, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, s.property⟩⟩
        invFun := fun s => ⟨s.val, (Finset.mem_powersetCard.mp s.property).2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  rw [h, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- `FinSubset n p` is empty when `p > n`. -/
theorem isEmpty_finSubset_of_gt {p : ℕ} (hp : n < p) : IsEmpty (FinSubset n p) :=
  ⟨fun s => by
    have h1 : s.val.card ≤ n := by
      simpa [Fintype.card_fin] using Finset.card_le_univ s.val
    have h2 : s.val.card = p := s.property
    omega⟩

/-- The number of elements of `s` strictly less than `i`, giving the Koszul sign exponent. -/
def posIn (i : Fin n) (s : Finset (Fin n)) : ℕ :=
  (s.filter (· < i)).card

@[simp]
theorem posIn_empty (i : Fin n) : posIn i ∅ = 0 := by
  simp [posIn]

theorem posIn_insert_self (i : Fin n) (s : Finset (Fin n)) :
    posIn i (insert i s) = posIn i s := by
  simp [posIn, Finset.filter_insert]

theorem posIn_erase_self (i : Fin n) (s : Finset (Fin n)) :
    posIn i (s.erase i) = posIn i s := by
  unfold posIn
  congr 1
  ext x
  simp only [Finset.mem_filter, Finset.mem_erase]
  exact ⟨fun ⟨⟨_, hx⟩, hlt⟩ => ⟨hx, hlt⟩, fun ⟨hx, hlt⟩ => ⟨⟨ne_of_lt hlt, hx⟩, hlt⟩⟩

theorem posIn_insert_of_lt {i j : Fin n} {s : Finset (Fin n)} (h : j < i) (hj : j ∉ s) :
    posIn i (insert j s) = posIn i s + 1 := by
  unfold posIn
  rw [Finset.filter_insert]
  simp only [h, ↓reduceIte]
  rw [Finset.card_insert_of_notMem]
  simp [hj]

theorem posIn_insert_of_le {i j : Fin n} {s : Finset (Fin n)} (h : i ≤ j) :
    posIn i (insert j s) = posIn i s := by
  unfold posIn
  rw [Finset.filter_insert]
  simp [not_lt.mpr h]

theorem posIn_eq_card_of_forall_lt {i : Fin n} {s : Finset (Fin n)} (h : ∀ j ∈ s, j < i) :
    posIn i s = s.card := by
  unfold posIn
  rw [Finset.filter_eq_self.mpr h]

theorem posIn_eq_card_erase_of_forall_le {i : Fin n} {s : Finset (Fin n)}
    (hi : i ∈ s) (h : ∀ j ∈ s, j ≤ i) :
    posIn i s = s.card - 1 := by
  rw [← posIn_erase_self i s, posIn_eq_card_of_forall_lt]
  · exact Finset.card_erase_of_mem hi
  · intro j hj
    rw [Finset.mem_erase] at hj
    exact lt_of_le_of_ne (h j hj.2) hj.1

/-- Sign commutation for double insertion into a finset. -/
theorem neg_one_pow_posIn_swap {i j : Fin n} {s : Finset (Fin n)}
    (hi : i ∉ s) (hj : j ∉ s) (hne : i ≠ j) :
    (-1 : ℤ) ^ (posIn i s + posIn j (insert i s)) +
      (-1 : ℤ) ^ (posIn j s + posIn i (insert j s)) = 0 := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · rw [posIn_insert_of_lt hlt hi, posIn_insert_of_le (le_of_lt hlt)]
    rw [show posIn i s + (posIn j s + 1) = (posIn j s + posIn i s) + 1 by omega]
    rw [pow_succ, mul_neg_one, neg_add_cancel]
  · rw [posIn_insert_of_lt hgt hj, posIn_insert_of_le (le_of_lt hgt)]
    rw [show posIn j s + (posIn i s + 1) = (posIn i s + posIn j s) + 1 by omega]
    rw [pow_succ, mul_neg_one, add_neg_cancel]

/-- Integral cancellation of an antisymmetric double sum over `Fin n × Fin n` (works in any
characteristic, including characteristic 2). -/
theorem sum_antisym_eq_zero {M : Type*} [AddCommGroup M] (f : Fin n → Fin n → M)
    (hdiag : ∀ i, f i i = 0) (hanti : ∀ i j, i < j → f i j + f j i = 0) :
    ∑ i : Fin n, ∑ j : Fin n, f i j = 0 := by
  have hprod : ∑ i : Fin n, ∑ j : Fin n, f i j =
      ∑ p : Fin n × Fin n, f p.fst p.snd := by
    rw [Fintype.sum_prod_type]
  rw [hprod]
  let A : Finset (Fin n × Fin n) := Finset.univ.filter (fun p => p.fst < p.snd)
  let B : Finset (Fin n × Fin n) := Finset.univ.filter (fun p => p.snd < p.fst)
  let C : Finset (Fin n × Fin n) := Finset.univ.filter (fun p => p.fst = p.snd)
  have hAB : Disjoint A B := by
    rw [Finset.disjoint_filter]
    intro p _ h1 h2
    exact absurd (lt_trans h1 h2) (lt_irrefl _)
  have hABC : Disjoint (A ∪ B) C := by
    rw [Finset.disjoint_left]
    intro p hp hpC
    simp only [A, B, C, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hp hpC
    rcases hp with h | h <;> omega
  have huniv : (Finset.univ : Finset (Fin n × Fin n)) = (A ∪ B) ∪ C := by
    ext p
    simp only [A, B, C, Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
    rcases lt_trichotomy p.fst p.snd with h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inr h
    · exact Or.inl (Or.inr h)
  have hB_img : B = A.image Prod.swap := by
    ext ⟨a, b⟩
    simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Prod.exists]
    exact ⟨fun h => ⟨b, a, h, rfl⟩, fun ⟨x, y, h, hxy⟩ => by cases hxy; exact h⟩
  have hsumC : ∑ p ∈ C, f p.fst p.snd = 0 := by
    refine Finset.sum_eq_zero fun p hp => ?_
    simp only [C, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    rw [hp, hdiag]
  have hsumB : ∑ p ∈ B, f p.fst p.snd = ∑ p ∈ A, f p.snd p.fst := by
    rw [hB_img, Finset.sum_image (fun _ _ _ _ h => Prod.swap_injective h)]
    rfl
  rw [huniv, Finset.sum_union hABC, Finset.sum_union hAB, hsumC, add_zero, hsumB,
    ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun p hp => ?_
  simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hp
  exact hanti p.fst p.snd hp

private theorem finset_max'_eq_of_eq {α : Type*} [LinearOrder α] {s t : Finset α}
    (h : s = t) (hs : s.Nonempty) (ht : t.Nonempty) :
    s.max' hs = t.max' ht := by
  subst h
  rfl

end Combinatorics

/-! ### Section 1: The Koszul Complex `K_•(R)` -/

section KoszulComplex

variable {k : Type*} [CommRing k] {n : ℕ}

/-- `k` viewed as a module over `R = MvPolynomial (Fin n) k` via the augmentation `eval 0`,
avoiding any typeclass diamond with `Module k k`. -/
def AugModule (k : Type*) (_n : ℕ) := k

namespace AugModule

instance : AddCommGroup (AugModule k n) := inferInstanceAs (AddCommGroup k)

instance : Module k (AugModule k n) := inferInstanceAs (Module k k)

/-- Convert an element of `k` to `AugModule k n`. -/
def of (a : k) : AugModule k n := a

/-- Convert an element of `AugModule k n` back to `k`. -/
def val (a : AugModule k n) : k := a

omit [CommRing k] in
@[simp] theorem val_of (a : k) : (of (n := n) a).val = a := rfl
omit [CommRing k] in
@[simp] theorem of_val (a : AugModule k n) : of a.val = a := rfl
@[simp] theorem val_zero : (0 : AugModule k n).val = 0 := rfl
@[simp] theorem val_add (a b : AugModule k n) : (a + b).val = a.val + b.val := rfl
@[simp] theorem val_neg (a : AugModule k n) : (-a).val = -a.val := rfl
@[simp] theorem val_smul (c : k) (a : AugModule k n) : (c • a).val = c * a.val := rfl

omit [CommRing k] in
@[ext]
theorem ext {a b : AugModule k n} (h : a.val = b.val) : a = b := h

instance : Module (MvPolynomial (Fin n) k) (AugModule k n) where
  smul r a := of (MvPolynomial.eval (0 : Fin n → k) r * a.val)
  one_smul a := by
    apply ext
    change MvPolynomial.eval 0 (1 : MvPolynomial (Fin n) k) * a.val = a.val
    simp
  mul_smul r s a := by
    apply ext
    change MvPolynomial.eval 0 (r * s) * a.val =
      MvPolynomial.eval 0 r * (MvPolynomial.eval 0 s * a.val)
    simp [mul_assoc]
  smul_zero r := by
    apply ext
    change MvPolynomial.eval 0 r * 0 = 0
    simp
  smul_add r a b := by
    apply ext
    change MvPolynomial.eval 0 r * (a.val + b.val) =
      MvPolynomial.eval 0 r * a.val + MvPolynomial.eval 0 r * b.val
    ring
  add_smul r s a := by
    apply ext
    change MvPolynomial.eval 0 (r + s) * a.val =
      MvPolynomial.eval 0 r * a.val + MvPolynomial.eval 0 s * a.val
    simp [add_mul]
  zero_smul a := by
    apply ext
    change MvPolynomial.eval 0 (0 : MvPolynomial (Fin n) k) * a.val = 0
    simp

@[simp]
theorem val_poly_smul (r : MvPolynomial (Fin n) k) (a : AugModule k n) :
    (r • a).val = MvPolynomial.eval (0 : Fin n → k) r * a.val := rfl

@[simp]
theorem X_smul (i : Fin n) (a : AugModule k n) :
    (MvPolynomial.X i : MvPolynomial (Fin n) k) • a = 0 := by
  apply ext
  simp

instance : IsScalarTower k (MvPolynomial (Fin n) k) (AugModule k n) where
  smul_assoc c r a := by
    apply ext
    simp [mul_assoc]

instance : SMulCommClass k (MvPolynomial (Fin n) k) (AugModule k n) where
  smul_comm c r a := by
    apply ext
    simp only [val_smul, val_poly_smul]
    ring

instance : SMulCommClass (MvPolynomial (Fin n) k) k (AugModule k n) :=
  SMulCommClass.symm k (MvPolynomial (Fin n) k) (AugModule k n)

/-- The canonical `k`-linear equivalence `AugModule k n ≃ₗ[k] k`. -/
def toBaseEquiv (k : Type*) [CommRing k] (n : ℕ) : AugModule k n ≃ₗ[k] k where
  toFun := val
  invFun := of
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

end AugModule

/-- The degree-`p` term of the Koszul complex `K_p(k[x₁, ..., x_n])`, a free
`MvPolynomial (Fin n) k`-module with basis `FinSubset n p`. -/
abbrev KoszulTerm (k : Type*) [CommRing k] (n p : ℕ) :=
  FinSubset n p → MvPolynomial (Fin n) k

/-- The degree-`p` term of the exterior algebra `Λ^p(k^n)` with basis `FinSubset n p`. -/
abbrev ExtTerm (k : Type*) (n p : ℕ) :=
  FinSubset n p → k

/-- A single coordinate basis element `f · e_s` in `KoszulTerm k n p`. -/
def koszulSingle {p : ℕ} (s : FinSubset n p) (f : MvPolynomial (Fin n) k) :
    KoszulTerm k n p :=
  Pi.single s f

/-- A single coordinate basis element `a · e_s` in `ExtTerm k n p`. -/
def extSingle {p : ℕ} (s : FinSubset n p) (a : k) : ExtTerm k n p :=
  Pi.single s a

@[simp]
theorem koszulSingle_eq_same {p : ℕ} (s : FinSubset n p) (f : MvPolynomial (Fin n) k) :
    koszulSingle s f s = f :=
  Pi.single_eq_same (M := fun _ => MvPolynomial (Fin n) k) s f

theorem koszulSingle_eq_of_ne {p : ℕ} {s t : FinSubset n p} (h : t ≠ s)
    (f : MvPolynomial (Fin n) k) :
    koszulSingle s f t = 0 :=
  Pi.single_eq_of_ne (M := fun _ => MvPolynomial (Fin n) k) h f

@[simp]
theorem extSingle_eq_same {p : ℕ} (s : FinSubset n p) (a : k) :
    extSingle s a s = a :=
  Pi.single_eq_same (M := fun _ => k) s a

theorem extSingle_eq_of_ne {p : ℕ} {s t : FinSubset n p} (h : t ≠ s) (a : k) :
    extSingle s a t = 0 :=
  Pi.single_eq_of_ne (M := fun _ => k) h a

/-- The standard `R`-basis of `KoszulTerm k n p` indexed by `FinSubset n p`. -/
def koszulBasis (k : Type*) [CommRing k] (n p : ℕ) :
    Module.Basis (FinSubset n p) (MvPolynomial (Fin n) k) (KoszulTerm k n p) :=
  Pi.basisFun (MvPolynomial (Fin n) k) (FinSubset n p)

/-- The standard `k`-basis of `ExtTerm k n p` indexed by `FinSubset n p`. -/
def extTermBasis (k : Type*) [CommRing k] (n p : ℕ) :
    Module.Basis (FinSubset n p) k (ExtTerm k n p) :=
  Pi.basisFun k (FinSubset n p)

/-- `KoszulTerm k n p` vanishes (`Subsingleton`) for `p > n`. -/
theorem koszulTerm_subsingleton_of_gt {p : ℕ} (hp : n < p) :
    Subsingleton (KoszulTerm k n p) := by
  have := isEmpty_finSubset_of_gt hp
  infer_instance

/-- The Koszul differential `∂_p : K_{p+1}(R) →ₗ[R] K_p(R)`, given on coordinates by
`(∂ c) s = ∑_{i ∉ s} (-1)^{pos(i, s)} x_i c(s ∪ {i})`. -/
def koszulDiff (k : Type*) [CommRing k] (n p : ℕ) :
    KoszulTerm k n (p + 1) →ₗ[MvPolynomial (Fin n) k] KoszulTerm k n p where
  toFun c s := ∑ i : Fin n, if hi : i ∉ s.val then
    ((-1 : ℤ) ^ posIn i s.val) • (MvPolynomial.X i * c (insertSub s hi))
  else 0
  map_add' c₁ c₂ := by
    funext s
    simp only [Pi.add_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : i ∉ s.val
    · simp only [hi, not_false_eq_true, ↓reduceDIte, mul_add, smul_add]
    · simp only [hi, ↓reduceDIte, add_zero]
  map_smul' r c := by
    funext s
    dsimp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : i ∉ s.val
    · simp only [hi, not_false_eq_true, ↓reduceDIte]
      rw [mul_smul_comm]
      congr 1
      ring
    · simp only [hi, ↓reduceDIte, mul_zero]

/-- Coordinate formula for `koszulDiff` on a single basis element `koszulSingle t f`. -/
theorem koszulDiff_single {p : ℕ} (t : FinSubset n (p + 1)) (f : MvPolynomial (Fin n) k) :
    koszulDiff k n p (koszulSingle t f) =
      ∑ i : Fin n, if hi : i ∈ t.val then
        ((-1 : ℤ) ^ posIn i t.val) •
          koszulSingle (eraseSub t hi) (MvPolynomial.X i * f)
      else 0 := by
  funext s
  simp only [koszulDiff, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : i ∉ s.val
  · simp only [hi, not_false_eq_true, ↓reduceDIte]
    by_cases hts : insertSub s hi = t
    · have hit : i ∈ t.val := by rw [← hts]; exact Finset.mem_insert_self i s.val
      have hes : eraseSub t hit = s := by
        apply Subtype.ext
        change t.val.erase i = s.val
        rw [← hts]
        exact Finset.erase_insert hi
      have hpos : posIn i t.val = posIn i s.val := by
        rw [← hts]; exact posIn_insert_self i s.val
      simp only [hit, ↓reduceDIte, hts, koszulSingle_eq_same, Pi.smul_apply, hes, hpos]
    · rw [koszulSingle_eq_of_ne hts, mul_zero, smul_zero]
      by_cases hit : i ∈ t.val
      · simp only [hit, ↓reduceDIte, Pi.smul_apply]
        have hne : s ≠ eraseSub t hit := by
          intro h
          apply hts
          apply Subtype.ext
          change insert i s.val = t.val
          rw [h]
          exact Finset.insert_erase hit
        rw [koszulSingle_eq_of_ne hne, smul_zero]
      · simp only [hit, ↓reduceDIte, Pi.zero_apply]
  · simp only [hi, ↓reduceDIte]
    push Not at hi
    by_cases hit : i ∈ t.val
    · simp only [hit, ↓reduceDIte, Pi.smul_apply]
      have hne : s ≠ eraseSub t hit := by
        intro h
        have : i ∈ (eraseSub t hit).val := h ▸ hi
        exact Finset.notMem_erase i t.val this
      rw [koszulSingle_eq_of_ne hne, smul_zero]
    · simp only [hit, ↓reduceDIte, Pi.zero_apply]

/-- The Koszul differential squares to zero: `∂_p ∘ ∂_{p+1} = 0`. -/
theorem koszulDiff_sq (k : Type*) [CommRing k] (n p : ℕ) :
    (koszulDiff k n p).comp (koszulDiff k n (p + 1)) = 0 := by
  refine LinearMap.ext fun c => funext fun s => ?_
  simp only [LinearMap.comp_apply, LinearMap.zero_apply, Pi.zero_apply]
  change ∑ i : Fin n, (if hi : i ∉ s.val then
    ((-1 : ℤ) ^ posIn i s.val) • (MvPolynomial.X i *
      ∑ j : Fin n, if hj : j ∉ (insertSub s hi).val then
        ((-1 : ℤ) ^ posIn j (insertSub s hi).val) •
          (MvPolynomial.X j * c (insertSub (insertSub s hi) hj))
      else 0)
    else 0) = 0
  have hrew : ∀ i : Fin n,
      (if hi : i ∉ s.val then
        ((-1 : ℤ) ^ posIn i s.val) • (MvPolynomial.X i *
          ∑ j : Fin n, if hj : j ∉ (insertSub s hi).val then
            ((-1 : ℤ) ^ posIn j (insertSub s hi).val) •
              (MvPolynomial.X j * c (insertSub (insertSub s hi) hj))
          else 0)
      else 0) =
      ∑ j : Fin n, if hi : i ∉ s.val then
        if hj : j ∉ (insertSub s hi).val then
          ((-1 : ℤ) ^ (posIn i s.val + posIn j (insertSub s hi).val)) •
            (MvPolynomial.X i * MvPolynomial.X j * c (insertSub (insertSub s hi) hj))
        else 0
      else 0 := by
    intro i
    by_cases hi : i ∉ s.val
    · simp only [hi, not_false_eq_true, ↓reduceDIte, Finset.mul_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hj : j ∉ (insertSub s hi).val
      · simp only [hj, not_false_eq_true, ↓reduceDIte, mul_smul_comm, smul_smul, ← pow_add,
          mul_assoc]
      · simp only [hj, ↓reduceDIte, mul_zero, smul_zero]
    · simp only [hi, ↓reduceDIte, Finset.sum_const_zero]
  simp_rw [hrew]
  refine sum_antisym_eq_zero _ (fun i => ?_) (fun i j hij => ?_)
  · by_cases hi : i ∉ s.val
    · have hi' : i ∈ (insertSub s hi).val := Finset.mem_insert_self i s.val
      simp [hi, hi']
    · simp [hi]
  · by_cases hi : i ∉ s.val
    · by_cases hj : j ∉ s.val
      · have hj' : j ∉ (insertSub s hi).val := by
          simp [insertSub, hj, ne_of_gt hij]
        have hi' : i ∉ (insertSub s hj).val := by
          simp [insertSub, hi, ne_of_lt hij]
        simp only [hi, hj, hj', hi', not_false_eq_true, ↓reduceDIte]
        have hsub : insertSub (insertSub s hi) hj' = insertSub (insertSub s hj) hi' := by
          apply Subtype.ext
          exact Finset.insert_comm j i s.val
        have hmul : MvPolynomial.X i * MvPolynomial.X j * c (insertSub (insertSub s hi) hj') =
            MvPolynomial.X j * MvPolynomial.X i * c (insertSub (insertSub s hj) hi') := by
          rw [hsub, mul_comm (MvPolynomial.X i) (MvPolynomial.X j)]
        rw [hmul, ← add_smul]
        have hsign := neg_one_pow_posIn_swap hi hj (ne_of_lt hij)
        change ((-1 : ℤ) ^ (posIn i s.val + posIn j (insert i s.val)) +
          (-1 : ℤ) ^ (posIn j s.val + posIn i (insert j s.val))) • _ = 0
        rw [hsign, zero_smul]
      · have hj' : j ∈ (insertSub s hi).val := Finset.mem_insert_of_mem (not_not.mp hj)
        simp [hi, hj, hj']
    · by_cases hj : j ∉ s.val
      · have hi' : i ∈ (insertSub s hj).val := Finset.mem_insert_of_mem (not_not.mp hi)
        simp [hi, hj, hi']
      · simp [hi, hj]

/-- The `R`-linear augmentation `ε : K_0(R) →ₗ[R] AugModule k n`, evaluating at `0`. -/
def koszulAug (k : Type*) [CommRing k] (n : ℕ) :
    KoszulTerm k n 0 →ₗ[MvPolynomial (Fin n) k] AugModule k n where
  toFun c := AugModule.of (MvPolynomial.eval (0 : Fin n → k) (c (emptySub n)))
  map_add' c₁ c₂ := by
    apply AugModule.ext
    simp
  map_smul' r c := by
    apply AugModule.ext
    simp

/-- The `k`-linear inclusion `AugModule k n →ₗ[k] K_0(R)` sending `a` to the constant
polynomial `C a`. -/
def koszulIncl (k : Type*) [CommRing k] (n : ℕ) :
    AugModule k n →ₗ[k] KoszulTerm k n 0 where
  toFun a := koszulSingle (emptySub n) (MvPolynomial.C a.val)
  map_add' a b := by
    funext s
    rw [FinSubset.eq_emptySub s]
    simp
  map_smul' r a := by
    funext s
    rw [FinSubset.eq_emptySub s]
    simp only [AugModule.val_smul, map_mul, koszulSingle_eq_same, Pi.smul_apply, RingHom.id_apply,
      MvPolynomial.smul_eq_C_mul]

/-- `koszulIncl` is a `k`-linear section of `koszulAug`. -/
theorem koszulAug_comp_koszulIncl (k : Type*) [CommRing k] (n : ℕ) :
    ((koszulAug k n).restrictScalars k).comp (koszulIncl k n) = LinearMap.id := by
  refine LinearMap.ext fun a => ?_
  apply AugModule.ext
  change MvPolynomial.eval (0 : Fin n → k)
    (koszulSingle (emptySub n) (MvPolynomial.C a.val) (emptySub n)) = a.val
  rw [koszulSingle_eq_same, MvPolynomial.eval_C]

/-- The augmentation `koszulAug` is surjective. -/
theorem koszulAug_surjective (k : Type*) [CommRing k] (n : ℕ) :
    Function.Surjective (koszulAug k n) := fun a =>
  ⟨koszulIncl k n a, by
    simpa using LinearMap.congr_fun (koszulAug_comp_koszulIncl k n) a⟩

/-- The augmentation annihilates `∂_0`: `ε ∘ ∂_0 = 0`. -/
theorem koszulAug_comp_koszulDiff (k : Type*) [CommRing k] (n : ℕ) :
    (koszulAug k n).comp (koszulDiff k n 0) = 0 := by
  refine LinearMap.ext fun c => ?_
  apply AugModule.ext
  change MvPolynomial.eval (0 : Fin n → k)
    (∑ i : Fin n, if hi : i ∉ (emptySub n).val then
      ((-1 : ℤ) ^ posIn i (emptySub n).val) •
        (MvPolynomial.X i * c (insertSub (emptySub n) hi))
    else 0) = 0
  rw [map_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  have hi : i ∉ (emptySub n).val := by simp [emptySub]
  simp only [hi, not_false_eq_true, ↓reduceDIte, zsmul_eq_mul, map_mul, MvPolynomial.eval_X,
    Pi.zero_apply, zero_mul, mul_zero]

end KoszulComplex

/-! ### Section 2: Explicit Integral Contracting Homotopy & Exactness -/

section KoszulHomotopy

variable {k : Type*} [CommRing k] {n : ℕ}

/-- Lift a function on monomial exponents `Fin n →₀ ℕ` to a `k`-linear map out of
`MvPolynomial (Fin n) k`. -/
def mvPolyLift {W : Type*} [AddCommGroup W] [Module k W] (g : (Fin n →₀ ℕ) → W) :
    MvPolynomial (Fin n) k →ₗ[k] W where
  toFun f := ∑ α ∈ f.support, f.coeff α • g α
  map_add' f₁ f₂ := by
    have h1 : ∑ α ∈ (f₁ + f₂).support, (f₁ + f₂).coeff α • g α =
        ∑ α ∈ f₁.support ∪ f₂.support, (f₁ + f₂).coeff α • g α := by
      refine Finset.sum_subset Finsupp.support_add fun α _ hα => ?_
      rw [MvPolynomial.notMem_support_iff.mp hα, zero_smul]
    have h2 : ∑ α ∈ f₁.support, f₁.coeff α • g α =
        ∑ α ∈ f₁.support ∪ f₂.support, f₁.coeff α • g α := by
      refine Finset.sum_subset Finset.subset_union_left fun α _ hα => ?_
      rw [MvPolynomial.notMem_support_iff.mp hα, zero_smul]
    have h3 : ∑ α ∈ f₂.support, f₂.coeff α • g α =
        ∑ α ∈ f₁.support ∪ f₂.support, f₂.coeff α • g α := by
      refine Finset.sum_subset Finset.subset_union_right fun α _ hα => ?_
      rw [MvPolynomial.notMem_support_iff.mp hα, zero_smul]
    rw [h1, h2, h3, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, add_smul]
  map_smul' r f := by
    simp only [RingHom.id_apply, Finset.smul_sum]
    have h1 : ∑ α ∈ (r • f).support, (r • f).coeff α • g α =
        ∑ α ∈ f.support, (r • f).coeff α • g α := by
      refine Finset.sum_subset Finsupp.support_smul fun α _ hα => ?_
      rw [MvPolynomial.notMem_support_iff.mp hα, zero_smul]
    rw [h1]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul, mul_smul]

@[simp]
theorem mvPolyLift_monomial {W : Type*} [AddCommGroup W] [Module k W]
    (g : (Fin n →₀ ℕ) → W) (α : Fin n →₀ ℕ) (a : k) :
    mvPolyLift g (MvPolynomial.monomial α a) = a • g α := by
  classical
  change ∑ β ∈ (MvPolynomial.monomial α a).support,
    (MvPolynomial.monomial α a).coeff β • g β = a • g α
  by_cases ha : a = 0
  · subst ha; simp
  · rw [MvPolynomial.support_monomial]
    simp [ha]

/-- Two `k`-linear maps out of `KoszulTerm k n p` are equal if they agree on all monomial basis
elements `koszulSingle s (MvPolynomial.monomial α 1)`. -/
theorem koszulTerm_linearMap_ext {p : ℕ} {W : Type*} [AddCommGroup W] [Module k W]
    {F G : KoszulTerm k n p →ₗ[k] W}
    (h : ∀ (s : FinSubset n p) (α : Fin n →₀ ℕ),
      F (koszulSingle s (MvPolynomial.monomial α (1 : k))) =
        G (koszulSingle s (MvPolynomial.monomial α (1 : k)))) :
    F = G := by
  refine LinearMap.ext fun c => ?_
  have hc : c = ∑ s : FinSubset n p, koszulSingle s (c s) := by
    funext t
    simp [koszulSingle, Finset.sum_apply, Pi.single_apply]
  rw [hc, map_sum, map_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  have hsingle : ∀ (f : MvPolynomial (Fin n) k),
      koszulSingle s f =
        ∑ α ∈ f.support, f.coeff α • koszulSingle s (MvPolynomial.monomial α (1 : k)) := by
    intro f
    funext t
    by_cases ht : t = s
    · subst ht
      simp only [koszulSingle_eq_same, Finset.sum_apply, Pi.smul_apply]
      conv_lhs => rw [MvPolynomial.as_sum f]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
    · simp [koszulSingle_eq_of_ne ht, Finset.sum_apply]
  rw [hsingle (c s), map_sum, map_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [map_smul, map_smul, h s α]

/-- Action of the integral Koszul contracting homotopy on a monomial basis element `x^α e_s`.
If `m = max(α.support ∪ s)` lies outside `s`, it equals `(-1)^p x^{α - e_m} e_{insert m s}`;
otherwise it vanishes. -/
def homotopyMonomial (k : Type*) [CommRing k] {n : ℕ} (p : ℕ)
    (s : FinSubset n p) (α : Fin n →₀ ℕ) : KoszulTerm k n (p + 1) :=
  if h : (α.support ∪ s.val).Nonempty then
    let m := (α.support ∪ s.val).max' h
    if hm : m ∈ s.val then 0
    else ((-1 : ℤ) ^ p) •
      koszulSingle (insertSub s hm) (MvPolynomial.monomial (α - Finsupp.single m 1) (1 : k))
  else 0

/-- The explicit integral `k`-linear Koszul contracting homotopy
`h_p : K_p(R) →ₗ[k] K_{p+1}(R)`, valid over any commutative ring `k`. -/
def koszulHomotopy (k : Type*) [CommRing k] (n p : ℕ) :
    KoszulTerm k n p →ₗ[k] KoszulTerm k n (p + 1) where
  toFun c := ∑ s : FinSubset n p, mvPolyLift (homotopyMonomial k p s) (c s)
  map_add' c₁ c₂ := by
    simp only [Pi.add_apply, map_add, Finset.sum_add_distrib]
  map_smul' r c := by
    simp only [Pi.smul_apply, map_smul, RingHom.id_apply, Finset.smul_sum]

@[simp]
theorem koszulHomotopy_single_monomial {p : ℕ} (s : FinSubset n p) (α : Fin n →₀ ℕ) (a : k) :
    koszulHomotopy k n p (koszulSingle s (MvPolynomial.monomial α a)) =
      a • homotopyMonomial k p s α := by
  unfold koszulHomotopy
  simp only [LinearMap.coe_mk, AddHom.coe_mk]
  rw [Finset.sum_eq_single s]
  · simp
  · intro t _ hts
    rw [koszulSingle_eq_of_ne hts, map_zero]
  · intro hs
    exact absurd (Finset.mem_univ s) hs

private theorem support_add_single_union_erase (α : Fin n →₀ ℕ) (s : Finset (Fin n))
    {j : Fin n} (hj : j ∈ s) :
    (α + Finsupp.single j 1).support ∪ (s.erase j) = α.support ∪ s := by
  ext x
  simp only [Finset.mem_union, Finsupp.mem_support_iff, Finsupp.add_apply,
    Finsupp.single_apply, Finset.mem_erase]
  by_cases hxj : j = x
  · subst hxj
    simp [hj]
  · simp [hxj, Ne.symm hxj]

private theorem add_single_sub_single_comm (α : Fin n →₀ ℕ) {j m : Fin n}
    (hjm : j ≠ m) (hm : m ∈ α.support) :
    α + Finsupp.single j 1 - Finsupp.single m 1 =
      (α - Finsupp.single m 1) + Finsupp.single j 1 := by
  ext x
  simp only [Finsupp.tsub_apply, Finsupp.add_apply, Finsupp.single_apply]
  have hm_pos : 1 ≤ α m := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hm)
  by_cases hxj : j = x
  · subst hxj
    simp [Ne.symm hjm]
  · by_cases hxm : m = x
    · subst hxm
      simp [hxj]
    · simp [hxj, hxm]

private theorem sub_single_add_single (α : Fin n →₀ ℕ) {m : Fin n} (hm : m ∈ α.support) :
    (α - Finsupp.single m 1) + Finsupp.single m 1 = α := by
  ext x
  simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
  have hm_pos : 1 ≤ α m := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hm)
  by_cases hxm : m = x
  · subst hxm
    simp [Nat.sub_add_cancel hm_pos]
  · simp [hxm]

private theorem add_single_sub_single_self (α : Fin n →₀ ℕ) (m : Fin n) :
    (α + Finsupp.single m 1) - Finsupp.single m 1 = α := by
  ext x
  simp only [Finsupp.tsub_apply, Finsupp.add_apply, Finsupp.single_apply]
  by_cases hxm : m = x
  · subst hxm; simp
  · simp [hxm]

private theorem X_mul_monomial_one (i : Fin n) (α : Fin n →₀ ℕ) :
    (MvPolynomial.X i : MvPolynomial (Fin n) k) * MvPolynomial.monomial α 1 =
      MvPolynomial.monomial (α + Finsupp.single i 1) 1 := by
  rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul, add_comm]

/-- Degree-`0` contracting homotopy identity: `∂_0 ∘ h_0 + ι ∘ ε = id`. -/
theorem koszul_homotopy_eq_zero (k : Type*) [CommRing k] (n : ℕ) :
    ((koszulDiff k n 0).restrictScalars k).comp (koszulHomotopy k n 0) +
      (koszulIncl k n).comp ((koszulAug k n).restrictScalars k) = LinearMap.id := by
  refine koszulTerm_linearMap_ext fun s α => ?_
  have hs : s = emptySub n := FinSubset.eq_emptySub s
  subst hs
  simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.restrictScalars_apply,
    LinearMap.id_apply, koszulHomotopy_single_monomial, one_smul]
  by_cases hα : α = 0
  · subst hα
    have hhom : homotopyMonomial k 0 (emptySub n) 0 = 0 := by
      simp [homotopyMonomial, emptySub]
    rw [hhom, map_zero, zero_add]
    simp [koszulAug, koszulIncl]
  · have hsup : α.support.Nonempty := Finsupp.support_nonempty_iff.mpr hα
    have hun : (α.support ∪ (emptySub n).val).Nonempty := by simpa [emptySub] using hsup
    set m := (α.support ∪ (emptySub n).val).max' hun with hm_def
    have hm_not : m ∉ (emptySub n).val := by simp [emptySub]
    have hm_sup : m ∈ α.support := by
      have hmem := Finset.max'_mem (α.support ∪ (emptySub n).val) hun
      rw [← hm_def] at hmem
      simpa [emptySub] using hmem
    have hhom : homotopyMonomial k 0 (emptySub n) α =
        koszulSingle (insertSub (emptySub n) hm_not)
          (MvPolynomial.monomial (α - Finsupp.single m 1) (1 : k)) := by
      unfold homotopyMonomial
      simp only [hun, ↓reduceDIte, ← hm_def, hm_not, pow_zero, one_smul]
    have haug :
        koszulAug k n (koszulSingle (emptySub n) (MvPolynomial.monomial α (1 : k))) = 0 := by
      apply AugModule.ext
      simp only [koszulAug, LinearMap.coe_mk, AddHom.coe_mk, koszulSingle_eq_same,
        AugModule.val_of, AugModule.val_zero]
      rw [MvPolynomial.eval_monomial]
      obtain ⟨j, hj⟩ := hsup
      have hj0 : α j ≠ 0 := Finsupp.mem_support_iff.mp hj
      have hprod : (α.prod fun i e => (0 : Fin n → k) i ^ e) = 0 := by
        rw [Finsupp.prod]
        exact Finset.prod_eq_zero hj (by simp [zero_pow hj0])
      rw [hprod, mul_zero]
    rw [hhom, haug, map_zero, add_zero, koszulDiff_single]
    rw [Finset.sum_eq_single m]
    · have hm_in : m ∈ (insertSub (emptySub n) hm_not).val := Finset.mem_insert_self m _
      simp only [hm_in, ↓reduceDIte]
      have hpos : posIn m (insertSub (emptySub n) hm_not).val = 0 := by
        simp [insertSub, emptySub, posIn]
      have herase : eraseSub (insertSub (emptySub n) hm_not) hm_in = emptySub n := by
        apply Subtype.ext
        simp [eraseSub, insertSub, emptySub]
      rw [hpos, pow_zero, one_smul, herase, X_mul_monomial_one, sub_single_add_single α hm_sup]
    · intro j _ hjm
      have hj_not : j ∉ (insertSub (emptySub n) hm_not).val := by
        simp [insertSub, emptySub, hjm]
      simp only [hj_not, ↓reduceDIte]
    · intro hm_univ
      exact absurd (Finset.mem_univ m) hm_univ

/-- Positive-degree contracting homotopy identity: `∂_{p+1} ∘ h_{p+1} + h_p ∘ ∂_p = id`. -/
theorem koszul_homotopy_eq_pos (k : Type*) [CommRing k] (n p : ℕ) :
    ((koszulDiff k n (p + 1)).restrictScalars k).comp (koszulHomotopy k n (p + 1)) +
      (koszulHomotopy k n p).comp ((koszulDiff k n p).restrictScalars k) = LinearMap.id := by
  refine koszulTerm_linearMap_ext fun s α => ?_
  simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.restrictScalars_apply,
    LinearMap.id_apply, koszulHomotopy_single_monomial, one_smul]
  have hs_ne : s.val.Nonempty := Finset.card_pos.mp (by rw [s.property]; omega)
  have hun : (α.support ∪ s.val).Nonempty := hs_ne.mono Finset.subset_union_right
  set m := (α.support ∪ s.val).max' hun with hm_def
  have hm_mem : m ∈ α.support ∪ s.val := Finset.max'_mem _ hun
  have hm_ge : ∀ x ∈ α.support ∪ s.val, x ≤ m := fun x hx => Finset.le_max' _ x hx
  have hdiff_s : koszulDiff k n p (koszulSingle s (MvPolynomial.monomial α (1 : k))) =
      ∑ j : Fin n, if hj : j ∈ s.val then
        ((-1 : ℤ) ^ posIn j s.val) •
          koszulSingle (eraseSub s hj) (MvPolynomial.monomial (α + Finsupp.single j 1) (1 : k))
      else 0 := by
    rw [koszulDiff_single]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : j ∈ s.val
    · simp only [hj, ↓reduceDIte, X_mul_monomial_one]
    · simp only [hj, ↓reduceDIte]
  rw [hdiff_s, map_sum]
  by_cases hm_s : m ∈ s.val
  · have hhom_zero : homotopyMonomial k (p + 1) s α = 0 := by
      unfold homotopyMonomial
      simp only [hun, ↓reduceDIte, ← hm_def, hm_s]
    rw [hhom_zero, map_zero, zero_add]
    rw [Finset.sum_eq_single m]
    · simp only [hm_s, ↓reduceDIte, map_zsmul, koszulHomotopy_single_monomial, one_smul]
      have hun_m : ((α + Finsupp.single m 1).support ∪ (eraseSub s hm_s).val) =
          α.support ∪ s.val :=
        support_add_single_union_erase α s.val hm_s
      have hun' : ((α + Finsupp.single m 1).support ∪ (eraseSub s hm_s).val).Nonempty := by
        rw [hun_m]; exact hun
      have hmax' : ((α + Finsupp.single m 1).support ∪ (eraseSub s hm_s).val).max' hun' = m :=
        (finset_max'_eq_of_eq hun_m hun' hun).trans hm_def.symm
      have hm_not : m ∉ (eraseSub s hm_s).val := Finset.notMem_erase m s.val
      have hhom_m : homotopyMonomial k p (eraseSub s hm_s) (α + Finsupp.single m 1) =
          ((-1 : ℤ) ^ p) • koszulSingle s (MvPolynomial.monomial α (1 : k)) := by
        unfold homotopyMonomial
        simp only [hun', ↓reduceDIte, hmax', hm_not, add_single_sub_single_self]
        congr 2
        apply Subtype.ext
        exact Finset.insert_erase hm_s
      rw [hhom_m, smul_smul]
      have hpos_m : posIn m s.val = p := by
        have := posIn_eq_card_erase_of_forall_le hm_s
          (fun j hj => hm_ge j (Finset.mem_union_right _ hj))
        rw [s.property] at this
        omega
      rw [hpos_m, ← pow_add, ← two_mul, pow_mul, show (-1 : ℤ) ^ 2 = 1 by decide, one_pow,
        one_smul]
    · intro j _ hjm
      by_cases hj : j ∈ s.val
      · simp only [hj, ↓reduceDIte, map_zsmul, koszulHomotopy_single_monomial, one_smul]
        have hun_j : ((α + Finsupp.single j 1).support ∪ (eraseSub s hj).val) =
            α.support ∪ s.val :=
          support_add_single_union_erase α s.val hj
        have hun' : ((α + Finsupp.single j 1).support ∪ (eraseSub s hj).val).Nonempty := by
          rw [hun_j]; exact hun
        have hmax' : ((α + Finsupp.single j 1).support ∪ (eraseSub s hj).val).max' hun' = m :=
          (finset_max'_eq_of_eq hun_j hun' hun).trans hm_def.symm
        have hm_in_erase : m ∈ (eraseSub s hj).val := Finset.mem_erase.mpr ⟨Ne.symm hjm, hm_s⟩
        have hhom_j : homotopyMonomial k p (eraseSub s hj) (α + Finsupp.single j 1) = 0 := by
          unfold homotopyMonomial
          simp only [hun', ↓reduceDIte, hmax', hm_in_erase]
        rw [hhom_j, smul_zero]
      · simp only [hj, ↓reduceDIte, map_zero]
    · intro hm_univ
      exact absurd (Finset.mem_univ m) hm_univ
  · have hm_sup : m ∈ α.support := by
      rcases Finset.mem_union.mp hm_mem with h | h
      · exact h
      · exact absurd h hm_s
    have hlt_m : ∀ j ∈ s.val, j < m := fun j hj =>
      lt_of_le_of_ne (hm_ge j (Finset.mem_union_right _ hj)) (fun h => hm_s (h ▸ hj))
    have hhom_s : homotopyMonomial k (p + 1) s α =
        ((-1 : ℤ) ^ (p + 1)) • koszulSingle (insertSub s hm_s)
          (MvPolynomial.monomial (α - Finsupp.single m 1) (1 : k)) := by
      unfold homotopyMonomial
      simp only [hun, ↓reduceDIte, ← hm_def, hm_s]
    rw [hhom_s, map_zsmul, koszulDiff_single, Finset.smul_sum, ← Finset.sum_add_distrib]
    rw [Finset.sum_eq_single m]
    · have hm_in : m ∈ (insertSub s hm_s).val := Finset.mem_insert_self m s.val
      simp only [hm_in, hm_s, ↓reduceDIte, map_zero, add_zero, smul_smul]
      have hpos_m : posIn m (insertSub s hm_s).val = p + 1 := by
        rw [insertSub, posIn_insert_self, posIn_eq_card_of_forall_lt hlt_m, s.property]
      have herase : eraseSub (insertSub s hm_s) hm_in = s := by
        apply Subtype.ext
        exact Finset.erase_insert hm_s
      rw [hpos_m, ← pow_add, ← two_mul, pow_mul, show (-1 : ℤ) ^ 2 = 1 by decide, one_pow,
        one_smul, herase, X_mul_monomial_one, sub_single_add_single α hm_sup]
    · intro j _ hjm
      by_cases hj : j ∈ s.val
      · have hj_in : j ∈ (insertSub s hm_s).val := Finset.mem_insert_of_mem hj
        simp only [hj_in, hj, ↓reduceDIte, map_zsmul, koszulHomotopy_single_monomial, one_smul]
        have hun_j : ((α + Finsupp.single j 1).support ∪ (eraseSub s hj).val) =
            α.support ∪ s.val :=
          support_add_single_union_erase α s.val hj
        have hun' : ((α + Finsupp.single j 1).support ∪ (eraseSub s hj).val).Nonempty := by
          rw [hun_j]; exact hun
        have hmax' : ((α + Finsupp.single j 1).support ∪ (eraseSub s hj).val).max' hun' = m :=
          (finset_max'_eq_of_eq hun_j hun' hun).trans hm_def.symm
        have hm_not_erase : m ∉ (eraseSub s hj).val := fun h => hm_s (Finset.mem_of_mem_erase h)
        have hhom_j : homotopyMonomial k p (eraseSub s hj) (α + Finsupp.single j 1) =
            ((-1 : ℤ) ^ p) • koszulSingle (insertSub (eraseSub s hj) hm_not_erase)
              (MvPolynomial.monomial ((α - Finsupp.single m 1) + Finsupp.single j 1) (1 : k)) := by
          unfold homotopyMonomial
          simp only [hun', ↓reduceDIte, hmax', hm_not_erase]
          rw [add_single_sub_single_comm α hjm hm_sup]
        rw [hhom_j, X_mul_monomial_one, smul_smul, smul_smul]
        have hsub : eraseSub (insertSub s hm_s) hj_in =
            insertSub (eraseSub s hj) hm_not_erase := by
          apply Subtype.ext
          change (insert m s.val).erase j = insert m (s.val.erase j)
          rw [Finset.erase_insert_of_ne (Ne.symm hjm)]
        have hpos_j : posIn j (insertSub s hm_s).val = posIn j s.val :=
          posIn_insert_of_le (le_of_lt (hlt_m j hj))
        rw [hsub, hpos_j, ← add_smul]
        have hsign : (-1 : ℤ) ^ (p + 1) * (-1 : ℤ) ^ posIn j s.val +
            (-1 : ℤ) ^ posIn j s.val * (-1 : ℤ) ^ p = 0 := by
          rw [pow_succ, mul_neg_one]
          ring
        rw [hsign, zero_smul]
      · have hj_not : j ∉ (insertSub s hm_s).val := by
          simp [insertSub, hjm, hj]
        simp only [hj_not, hj, ↓reduceDIte, smul_zero, map_zero, add_zero]
    · intro hm_univ
      exact absurd (Finset.mem_univ m) hm_univ

/-- Exactness of the Koszul complex at degree `0`: `ker(ε) = im(∂_0)`. -/
theorem koszul_exact_zero (k : Type*) [CommRing k] (n : ℕ) :
    LinearMap.ker (koszulAug k n) = LinearMap.range (koszulDiff k n 0) := by
  apply le_antisymm
  · intro c hc
    have h := LinearMap.congr_fun (koszul_homotopy_eq_zero k n) c
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.restrictScalars_apply,
      LinearMap.id_apply, LinearMap.mem_ker.mp hc, map_zero, add_zero] at h
    exact ⟨koszulHomotopy k n 0 c, h⟩
  · rintro _ ⟨c, rfl⟩
    rw [LinearMap.mem_ker]
    exact LinearMap.congr_fun (koszulAug_comp_koszulDiff k n) c

/-- Exactness of the Koszul complex at every positive degree `p + 1`: `ker(∂_p) = im(∂_{p+1})`. -/
theorem koszul_exact_pos (k : Type*) [CommRing k] (n p : ℕ) :
    LinearMap.ker (koszulDiff k n p) = LinearMap.range (koszulDiff k n (p + 1)) := by
  apply le_antisymm
  · intro c hc
    have h := LinearMap.congr_fun (koszul_homotopy_eq_pos k n p) c
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.restrictScalars_apply,
      LinearMap.id_apply, LinearMap.mem_ker.mp hc, map_zero, add_zero] at h
    exact ⟨koszulHomotopy k n (p + 1) c, h⟩
  · rintro _ ⟨c, rfl⟩
    rw [LinearMap.mem_ker]
    exact LinearMap.congr_fun (koszulDiff_sq k n p) c

/-- Bundled exactness statement: `K_•(R) → k → 0` is an exact free resolution of `k` over
`R = MvPolynomial (Fin n) k` over any commutative ring `k`. -/
theorem koszul_exact_resolution (k : Type*) [CommRing k] (n : ℕ) :
    Function.Surjective (koszulAug k n) ∧
    LinearMap.ker (koszulAug k n) = LinearMap.range (koszulDiff k n 0) ∧
    ∀ p : ℕ, LinearMap.ker (koszulDiff k n p) = LinearMap.range (koszulDiff k n (p + 1)) :=
  ⟨koszulAug_surjective k n, koszul_exact_zero k n, koszul_exact_pos k n⟩

end KoszulHomotopy

/-! ### Section 3: `Tor`, `Ext`, Graded Wedge Algebra, and `ExteriorAlgebra` Isomorphism -/

section KoszulTorExt

variable {k : Type*} [CommRing k] {n : ℕ}

/-- The degree-`p` term of `K_•(R) ⊗_R k`. -/
abbrev KoszulTensorTerm (k : Type*) [CommRing k] (n p : ℕ) :=
  KoszulTerm k n p ⊗[MvPolynomial (Fin n) k] AugModule k n

/-- The induced differential on `K_•(R) ⊗_R k`. -/
def koszulTorDiff (k : Type*) [CommRing k] (n p : ℕ) :
    KoszulTensorTerm k n (p + 1) →ₗ[k] KoszulTensorTerm k n p :=
  (TensorProduct.map (koszulDiff k n p)
    (LinearMap.id : AugModule k n →ₗ[_] AugModule k n)).restrictScalars k

private theorem koszulDiff_eq_sum_X_smul {p : ℕ} (c : KoszulTerm k n (p + 1)) :
    koszulDiff k n p c =
      ∑ s : FinSubset n p, ∑ i : Fin n, if hi : i ∉ s.val then
        ((-1 : ℤ) ^ posIn i s.val) •
          ((MvPolynomial.X i : MvPolynomial (Fin n) k) •
            koszulSingle s (c (insertSub s hi)))
      else 0 := by
  funext t
  simp only [Finset.sum_apply]
  rw [Finset.sum_eq_single t]
  · simp only [koszulDiff, LinearMap.coe_mk, AddHom.coe_mk]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : i ∉ t.val
    · simp only [hi, not_false_eq_true, ↓reduceDIte, Pi.smul_apply, koszulSingle_eq_same,
        smul_eq_mul]
    · simp only [hi, ↓reduceDIte, Pi.zero_apply]
  · intro s _ hst
    refine Finset.sum_eq_zero fun i _ => ?_
    by_cases hi : i ∉ s.val
    · simp only [hi, not_false_eq_true, ↓reduceDIte, Pi.smul_apply,
        koszulSingle_eq_of_ne (Ne.symm hst), smul_zero]
    · simp only [hi, ↓reduceDIte, Pi.zero_apply]
  · intro ht
    exact absurd (Finset.mem_univ t) ht

/-- Every differential in `K_•(R) ⊗_R k` is identically zero (since each `X_i` acts by `0`
on `AugModule k n`). -/
theorem koszulTorDiff_eq_zero (k : Type*) [CommRing k] (n p : ℕ) :
    koszulTorDiff k n p = 0 := by
  refine LinearMap.ext fun z => ?_
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => simp [map_add, hx, hy]
  | tmul c a =>
    change (koszulDiff k n p c) ⊗ₜ[MvPolynomial (Fin n) k] a = 0
    rw [koszulDiff_eq_sum_X_smul c, TensorProduct.sum_tmul]
    refine Finset.sum_eq_zero fun s _ => ?_
    rw [TensorProduct.sum_tmul]
    refine Finset.sum_eq_zero fun i _ => ?_
    by_cases hi : i ∉ s.val
    · simp only [hi, not_false_eq_true, ↓reduceDIte,
        TensorProduct.smul_tmul, AugModule.X_smul, TensorProduct.tmul_zero]
    · simp only [hi, ↓reduceDIte, TensorProduct.zero_tmul]

/-- Cycles of `K_•(R) ⊗_R k` in degree `p`. -/
def torCycles (k : Type*) [CommRing k] (n : ℕ) : (p : ℕ) → Submodule k (KoszulTensorTerm k n p)
  | 0 => ⊤
  | p + 1 => LinearMap.ker (koszulTorDiff k n p)

/-- Boundaries of `K_•(R) ⊗_R k` inside degree-`p` cycles. -/
def torBoundaries (k : Type*) [CommRing k] (n p : ℕ) : Submodule k (torCycles k n p) :=
  (LinearMap.range (koszulTorDiff k n p)).comap (torCycles k n p).subtype

/-- Homology `Tor_p^R(k, k)` computed from the Koszul resolution `K_•(R) ⊗_R k`. -/
def KoszulTor (k : Type*) [CommRing k] (n p : ℕ) :=
  torCycles k n p ⧸ torBoundaries k n p

instance : AddCommGroup (KoszulTor k n p) :=
  inferInstanceAs (AddCommGroup (torCycles k n p ⧸ torBoundaries k n p))

instance : Module k (KoszulTor k n p) :=
  inferInstanceAs (Module k (torCycles k n p ⧸ torBoundaries k n p))

theorem torCycles_eq_top (k : Type*) [CommRing k] (n p : ℕ) :
    torCycles k n p = ⊤ := by
  cases p with
  | zero => rfl
  | succ p => simp [torCycles, koszulTorDiff_eq_zero]

theorem torBoundaries_eq_bot (k : Type*) [CommRing k] (n p : ℕ) :
    torBoundaries k n p = ⊥ := by
  simp [torBoundaries, koszulTorDiff_eq_zero]

/-- Explicit `k`-linear equivalence `K_p(R) ⊗_R k ≃ₗ[k] ExtTerm k n p`. -/
def koszulTensorEquiv (k : Type*) [CommRing k] (n p : ℕ) :
    KoszulTensorTerm k n p ≃ₗ[k] ExtTerm k n p := by
  let fwdBilin : KoszulTerm k n p →ₗ[MvPolynomial (Fin n) k]
      AugModule k n →ₗ[MvPolynomial (Fin n) k] (FinSubset n p → AugModule k n) :=
    { toFun := fun c =>
        { toFun := fun a s => c s • a
          map_add' := fun a b => by funext s; exact smul_add (c s) a b
          map_smul' := fun r a => by
            funext s
            simp only [Pi.smul_apply, RingHom.id_apply, smul_smul, mul_comm (c s) r] }
      map_add' := fun c₁ c₂ => by
        refine LinearMap.ext fun a => funext fun s => ?_
        exact add_smul (c₁ s) (c₂ s) a
      map_smul' := fun r c => by
        refine LinearMap.ext fun a => funext fun s => ?_
        simp only [LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, smul_eq_mul,
          LinearMap.smul_apply, RingHom.id_apply, mul_smul] }
  let toAug : (FinSubset n p → AugModule k n) ≃ₗ[k] ExtTerm k n p :=
    LinearEquiv.piCongrRight (fun _ => AugModule.toBaseEquiv k n)
  let fwd : KoszulTensorTerm k n p →ₗ[k] ExtTerm k n p :=
    toAug.toLinearMap.comp ((TensorProduct.lift fwdBilin).restrictScalars k)
  let mkConst : ExtTerm k n p → KoszulTerm k n p := fun v s => MvPolynomial.C (v s)
  let bwd : ExtTerm k n p →ₗ[k] KoszulTensorTerm k n p :=
    { toFun := fun v => mkConst v ⊗ₜ[MvPolynomial (Fin n) k] AugModule.of 1
      map_add' := fun v₁ v₂ => by
        have h : mkConst (v₁ + v₂) = mkConst v₁ + mkConst v₂ := by
          funext s; simp [mkConst]
        rw [h, TensorProduct.add_tmul]
      map_smul' := fun r v => by
        have h : mkConst (r • v) = r • mkConst v := by
          funext s
          simp only [mkConst, Pi.smul_apply, smul_eq_mul, map_mul, MvPolynomial.smul_eq_C_mul]
        rw [h, RingHom.id_apply, TensorProduct.smul_tmul'] }
  refine LinearEquiv.ofLinearMap fwd bwd ?_ ?_
  · refine LinearMap.ext fun v => funext fun s => ?_
    change MvPolynomial.eval (0 : Fin n → k) (MvPolynomial.C (v s)) * (1 : k) = v s
    simp
  · refine LinearMap.ext fun z => ?_
    induction z using TensorProduct.inductionOn with
    | add x y hx hy => simp [map_add, hx, hy]
    | tmul c a =>
      have hc : c = ∑ s : FinSubset n p, (c s) • koszulSingle s (1 : MvPolynomial (Fin n) k) := by
        funext t
        simp [koszulSingle, Finset.sum_apply, Pi.single_apply]
      have hLHS : bwd (fwd (c ⊗ₜ[MvPolynomial (Fin n) k] a)) =
          mkConst (fun s => MvPolynomial.eval (0 : Fin n → k) (c s) * a.val)
            ⊗ₜ[MvPolynomial (Fin n) k] AugModule.of 1 := rfl
      change bwd (fwd (c ⊗ₜ[MvPolynomial (Fin n) k] a)) = c ⊗ₜ[MvPolynomial (Fin n) k] a
      rw [hLHS]
      have hC : mkConst (fun s => MvPolynomial.eval (0 : Fin n → k) (c s) * a.val) =
          ∑ s : FinSubset n p,
            (MvPolynomial.C (σ := Fin n) (MvPolynomial.eval (0 : Fin n → k) (c s) * a.val)) •
              koszulSingle s (1 : MvPolynomial (Fin n) k) := by
        funext t
        simp [mkConst, koszulSingle, Finset.sum_apply, Pi.single_apply]
      rw [hC, TensorProduct.sum_tmul]
      conv_rhs => rw [hc, TensorProduct.sum_tmul]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [TensorProduct.smul_tmul, TensorProduct.smul_tmul]
      congr 1
      apply AugModule.ext
      simp

/-- Computation of `Tor_p^R(k, k)`: `KoszulTor k n p ≃ₗ[k] ExtTerm k n p`. -/
def koszulTorEquiv (k : Type*) [CommRing k] (n p : ℕ) :
    KoszulTor k n p ≃ₗ[k] ExtTerm k n p :=
  (Submodule.quotEquivOfEqBot _ (torBoundaries_eq_bot k n p)).trans
    ((LinearEquiv.ofEq _ _ (torCycles_eq_top k n p)).trans
      (Submodule.topEquiv.trans (koszulTensorEquiv k n p)))

/-- `KoszulTor k n p` vanishes (`Subsingleton`) for `p > n`. -/
theorem koszulTor_subsingleton_of_gt {p : ℕ} (hp : n < p) :
    Subsingleton (KoszulTor k n p) := by
  have := isEmpty_finSubset_of_gt hp
  exact (koszulTorEquiv k n p).toEquiv.subsingleton

/-- The degree-`p` term of `Hom_R(K_•(R), k)`. -/
abbrev KoszulHomTerm (k : Type*) [CommRing k] (n p : ℕ) :=
  KoszulTerm k n p →ₗ[MvPolynomial (Fin n) k] AugModule k n

/-- The induced codifferential on `Hom_R(K_•(R), k)`. -/
def koszulExtDiff (k : Type*) [CommRing k] (n p : ℕ) :
    KoszulHomTerm k n p →ₗ[k] KoszulHomTerm k n (p + 1) where
  toFun φ := φ.comp (koszulDiff k n p)
  map_add' φ₁ φ₂ := by
    refine LinearMap.ext fun c => ?_; simp
  map_smul' r φ := by
    refine LinearMap.ext fun c => ?_; simp

/-- Every codifferential in `Hom_R(K_•(R), k)` is identically zero. -/
theorem koszulExtDiff_eq_zero (k : Type*) [CommRing k] (n p : ℕ) :
    koszulExtDiff k n p = 0 := by
  refine LinearMap.ext fun φ => LinearMap.ext fun c => ?_
  change φ (koszulDiff k n p c) = 0
  rw [koszulDiff_eq_sum_X_smul c, map_sum]
  refine Finset.sum_eq_zero fun s _ => ?_
  rw [map_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  by_cases hi : i ∉ s.val
  · simp only [hi, not_false_eq_true, ↓reduceDIte, map_zsmul, LinearMap.map_smul,
      AugModule.X_smul, smul_zero]
  · simp only [hi, ↓reduceDIte, map_zero]

/-- Cocycles of `Hom_R(K_•(R), k)` in degree `p`. -/
def extCocycles (k : Type*) [CommRing k] (n p : ℕ) : Submodule k (KoszulHomTerm k n p) :=
  LinearMap.ker (koszulExtDiff k n p)

/-- Coboundaries of `Hom_R(K_•(R), k)` inside degree-`p` cocycles. -/
def extCoboundaries (k : Type*) [CommRing k] (n : ℕ) :
    (p : ℕ) → Submodule k (extCocycles k n p)
  | 0 => ⊥
  | p + 1 => (LinearMap.range (koszulExtDiff k n p)).comap (extCocycles k n (p + 1)).subtype

/-- Cohomology `Ext^p_R(k, k)` computed from `Hom_R(K_•(R), k)`. -/
def KoszulExt (k : Type*) [CommRing k] (n p : ℕ) :=
  extCocycles k n p ⧸ extCoboundaries k n p

instance : AddCommGroup (KoszulExt k n p) :=
  inferInstanceAs (AddCommGroup (extCocycles k n p ⧸ extCoboundaries k n p))

instance : Module k (KoszulExt k n p) :=
  inferInstanceAs (Module k (extCocycles k n p ⧸ extCoboundaries k n p))

theorem extCocycles_eq_top (k : Type*) [CommRing k] (n p : ℕ) :
    extCocycles k n p = ⊤ := by
  simp [extCocycles, koszulExtDiff_eq_zero]

theorem extCoboundaries_eq_bot (k : Type*) [CommRing k] (n p : ℕ) :
    extCoboundaries k n p = ⊥ := by
  cases p with
  | zero => rfl
  | succ p => simp [extCoboundaries, koszulExtDiff_eq_zero]

/-- Explicit `k`-linear equivalence `Hom_R(K_p(R), k) ≃ₗ[k] ExtTerm k n p`. -/
def koszulHomEquiv (k : Type*) [CommRing k] (n p : ℕ) :
    KoszulHomTerm k n p ≃ₗ[k] ExtTerm k n p where
  toFun φ s := (φ (koszulSingle s 1)).val
  invFun v :=
    { toFun := fun c =>
        AugModule.of (∑ s : FinSubset n p, MvPolynomial.eval (0 : Fin n → k) (c s) * v s)
      map_add' := fun c₁ c₂ => by
        apply AugModule.ext
        simp only [Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib, AugModule.val_of,
          AugModule.val_add]
      map_smul' := fun r c => by
        apply AugModule.ext
        simp only [Pi.smul_apply, smul_eq_mul, map_mul, RingHom.id_apply, AugModule.val_of,
          AugModule.val_poly_smul, Finset.mul_sum, mul_assoc] }
  left_inv φ := by
    refine LinearMap.ext fun c => ?_
    have hc : c = ∑ s : FinSubset n p, (c s) • koszulSingle s (1 : MvPolynomial (Fin n) k) := by
      funext t; simp [koszulSingle, Finset.sum_apply, Pi.single_apply]
    conv_rhs => rw [hc, map_sum]
    apply AugModule.ext
    simp only [LinearMap.coe_mk, AddHom.coe_mk, AugModule.val_of]
    have hval : ∀ (f : FinSubset n p → AugModule k n),
        (∑ s : FinSubset n p, f s).val = ∑ s : FinSubset n p, (f s).val := fun f =>
      map_sum (AugModule.toBaseEquiv k n) f Finset.univ
    rw [hval]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [LinearMap.map_smul, AugModule.val_poly_smul]
  right_inv v := by
    funext s
    simp only [LinearMap.coe_mk, AddHom.coe_mk, AugModule.val_of]
    rw [Finset.sum_eq_single s]
    · simp
    · intro t _ hts
      rw [koszulSingle_eq_of_ne hts, map_zero, zero_mul]
    · intro hs
      exact absurd (Finset.mem_univ s) hs
  map_add' φ₁ φ₂ := by funext s; rfl
  map_smul' r φ := by funext s; rfl

/-- Computation of `Ext^p_R(k, k)`: `KoszulExt k n p ≃ₗ[k] ExtTerm k n p`. -/
def koszulExtEquiv (k : Type*) [CommRing k] (n p : ℕ) :
    KoszulExt k n p ≃ₗ[k] ExtTerm k n p :=
  (Submodule.quotEquivOfEqBot _ (extCoboundaries_eq_bot k n p)).trans
    ((LinearEquiv.ofEq _ _ (extCocycles_eq_top k n p)).trans
      (Submodule.topEquiv.trans (koszulHomEquiv k n p)))

/-- `KoszulExt k n p` vanishes (`Subsingleton`) for `p > n`. -/
theorem koszulExt_subsingleton_of_gt {p : ℕ} (hp : n < p) :
    Subsingleton (KoszulExt k n p) := by
  have := isEmpty_finSubset_of_gt hp
  exact (koszulExtEquiv k n p).toEquiv.subsingleton

end KoszulTorExt

/-! ### Section 3b: Graded Wedge Product and `k`-Algebra Isomorphism to `ExteriorAlgebra` -/

section ExteriorAlgebraIso

variable {k : Type*} [CommRing k] {n : ℕ}

/-- The number of inversions between two finsets `s` and `t`, i.e., pairs `(i, j) ∈ s × t`
with `j < i`. -/
def invCount (s t : Finset (Fin n)) : ℕ :=
  ((s ×ˢ t).filter fun p => p.snd < p.fst).card

@[simp]
theorem invCount_empty_left (t : Finset (Fin n)) : invCount ∅ t = 0 := by
  simp [invCount]

@[simp]
theorem invCount_empty_right (s : Finset (Fin n)) : invCount s ∅ = 0 := by
  simp [invCount]

theorem invCount_singleton_left (i : Fin n) (t : Finset (Fin n)) :
    invCount {i} t = posIn i t := by
  unfold invCount posIn
  refine Finset.card_bij (fun p _ => p.snd) ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_singleton] at hp ⊢
    exact ⟨hp.1.2, hp.1.1 ▸ hp.2⟩
  · intro p₁ hp₁ p₂ hp₂ h
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_singleton] at hp₁ hp₂
    exact Prod.ext (hp₁.1.1.trans hp₂.1.1.symm) h
  · intro j hj
    simp only [Finset.mem_filter] at hj
    exact ⟨(i, j), by simp [hj.1, hj.2], rfl⟩

theorem invCount_add_swap {s t : Finset (Fin n)} (h : Disjoint s t) :
    invCount s t + invCount t s = s.card * t.card := by
  unfold invCount
  have hswap : ((t ×ˢ s).filter fun p => p.snd < p.fst).card =
      ((s ×ˢ t).filter fun p => p.fst < p.snd).card := by
    refine Finset.card_bij (fun p _ => Prod.swap p) ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_product, Prod.fst_swap, Prod.snd_swap] at hp ⊢
      exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩
    · intro _ _ _ _ heq
      exact Prod.swap_injective heq
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_product] at hp
      exact ⟨Prod.swap p, by simp [hp.1.1, hp.1.2, hp.2], Prod.swap_swap p⟩
  rw [hswap, ← Finset.card_union_of_disjoint]
  · have hun : ((s ×ˢ t).filter fun p => p.snd < p.fst) ∪
        ((s ×ˢ t).filter fun p => p.fst < p.snd) = s ×ˢ t := by
      ext p
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_product]
      constructor
      · rintro (⟨h1, _⟩ | ⟨h1, _⟩) <;> exact h1
      · intro ⟨hp1, hp2⟩
        have hne : p.fst ≠ p.snd := fun heq =>
          Finset.disjoint_left.mp h hp1 (heq ▸ hp2)
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact Or.inr ⟨⟨hp1, hp2⟩, hlt⟩
        · exact Or.inl ⟨⟨hp1, hp2⟩, hgt⟩
    rw [hun, Finset.card_product]
  · rw [Finset.disjoint_filter]
    intro p _ h1 h2
    exact absurd (lt_trans h1 h2) (lt_irrefl _)

theorem invCount_union_left {s₁ s₂ t : Finset (Fin n)} (h : Disjoint s₁ s₂) :
    invCount (s₁ ∪ s₂) t = invCount s₁ t + invCount s₂ t := by
  unfold invCount
  rw [Finset.union_product, Finset.filter_union, Finset.card_union_of_disjoint]
  rw [Finset.disjoint_left]
  intro p hp1 hp2
  simp only [Finset.mem_filter, Finset.mem_product] at hp1 hp2
  exact Finset.disjoint_left.mp h hp1.1.1 hp2.1.1

theorem invCount_union_right {s t₁ t₂ : Finset (Fin n)} (h : Disjoint t₁ t₂) :
    invCount s (t₁ ∪ t₂) = invCount s t₁ + invCount s t₂ := by
  unfold invCount
  rw [Finset.product_union, Finset.filter_union, Finset.card_union_of_disjoint]
  rw [Finset.disjoint_left]
  intro p hp1 hp2
  simp only [Finset.mem_filter, Finset.mem_product] at hp1 hp2
  exact Finset.disjoint_left.mp h hp1.1.2 hp2.1.2

theorem invCount_assoc {s t u : Finset (Fin n)} (hst : Disjoint s t) (htu : Disjoint t u) :
    invCount s t + invCount (s ∪ t) u = invCount s (t ∪ u) + invCount t u := by
  rw [invCount_union_left hst, invCount_union_right htu]
  omega

/-- The graded wedge product `∧ : ExtTerm k n p →ₗ[k] ExtTerm k n q →ₗ[k] ExtTerm k n (p + q)`. -/
def wedgeProd (k : Type*) [CommRing k] (n p q : ℕ) :
    ExtTerm k n p →ₗ[k] ExtTerm k n q →ₗ[k] ExtTerm k n (p + q) where
  toFun a :=
    { toFun := fun b u =>
        ∑ s : FinSubset n p, ∑ t : FinSubset n q,
          if Disjoint s.val t.val ∧ s.val ∪ t.val = u.val then
            ((-1 : ℤ) ^ invCount s.val t.val) • (a s * b t)
          else 0
      map_add' := fun b₁ b₂ => by
        funext u
        simp only [Pi.add_apply, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => ?_
        by_cases h : Disjoint s.val t.val ∧ s.val ∪ t.val = u.val
        · simp [h, mul_add, smul_add]
        · simp [h]
      map_smul' := fun r b => by
        funext u
        dsimp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun t _ => ?_
        by_cases h : Disjoint s.val t.val ∧ s.val ∪ t.val = u.val
        · simp only [h, and_self, ↓reduceIte]
          rw [mul_smul_comm]
          congr 1
          ring
        · simp [h] }
  map_add' a₁ a₂ := by
    refine LinearMap.ext fun b => funext fun u => ?_
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, Pi.add_apply,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => ?_
    by_cases h : Disjoint s.val t.val ∧ s.val ∪ t.val = u.val
    · simp [h, add_mul, smul_add]
    · simp [h]
  map_smul' r a := by
    refine LinearMap.ext fun b => funext fun u => ?_
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, Pi.smul_apply,
      smul_eq_mul, RingHom.id_apply]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    by_cases h : Disjoint s.val t.val ∧ s.val ∪ t.val = u.val
    · simp only [h, and_self, ↓reduceIte]
      rw [mul_smul_comm]
      congr 1
      ring
    · simp [h]

/-- Wedge product on standard basis elements `e_s ∧ e_t`. -/
theorem wedgeProd_single_single {p q : ℕ} (s : FinSubset n p) (t : FinSubset n q) (a b : k) :
    wedgeProd k n p q (extSingle s a) (extSingle t b) =
      if h : Disjoint s.val t.val then
        ((-1 : ℤ) ^ invCount s.val t.val) •
          extSingle ⟨s.val ∪ t.val, by rw [Finset.card_union_of_disjoint h, s.property, t.property]⟩
            (a * b)
      else 0 := by
  funext u
  change (∑ s' : FinSubset n p, ∑ t' : FinSubset n q,
    if Disjoint s'.val t'.val ∧ s'.val ∪ t'.val = u.val then
      ((-1 : ℤ) ^ invCount s'.val t'.val) • (extSingle s a s' * extSingle t b t')
    else 0) = _
  rw [Finset.sum_eq_single s]
  · rw [Finset.sum_eq_single t]
    · simp only [extSingle_eq_same]
      by_cases h : Disjoint s.val t.val
      · simp only [h, ↓reduceDIte, true_and, Pi.smul_apply]
        by_cases hu : s.val ∪ t.val = u.val
        · have hueq : u = ⟨s.val ∪ t.val,
              by rw [Finset.card_union_of_disjoint h, s.property, t.property]⟩ :=
            Subtype.ext hu.symm
          simp only [hu, ↓reduceIte]
          congr 1
          exact (extSingle_eq_same u (a * b)).symm
        · have hne : u ≠ ⟨s.val ∪ t.val,
              by rw [Finset.card_union_of_disjoint h, s.property, t.property]⟩ :=
            fun heq => hu (congrArg Subtype.val heq).symm
          simp only [hu, ↓reduceIte, extSingle_eq_of_ne hne, smul_zero]
      · simp only [h, ↓reduceDIte, false_and, ↓reduceIte, Pi.zero_apply]
    · intro t' _ ht'
      rw [extSingle_eq_of_ne ht', mul_zero, smul_zero, ite_self]
    · intro ht
      exact absurd (Finset.mem_univ t) ht
  · intro s' _ hs'
    refine Finset.sum_eq_zero fun t' _ => ?_
    rw [extSingle_eq_of_ne hs', zero_mul, smul_zero, ite_self]
  · intro hs
    exact absurd (Finset.mem_univ s) hs

/-- Alternating property in degree 1: `a ∧ a = 0` for all `a : ExtTerm k n 1` (valid in any
characteristic, including characteristic 2). -/
theorem wedgeProd_self_deg1 (a : ExtTerm k n 1) :
    wedgeProd k n 1 1 a a = 0 := by
  funext u
  change (∑ s : FinSubset n 1, ∑ t : FinSubset n 1,
    if Disjoint s.val t.val ∧ s.val ∪ t.val = u.val then
      ((-1 : ℤ) ^ invCount s.val t.val) • (a s * a t)
    else 0) = 0
  let e : Fin n ≃ FinSubset n 1 :=
    { toFun := fun i => ⟨{i}, Finset.card_singleton i⟩
      invFun := fun s => (Finset.card_eq_one.mp s.property).choose
      left_inv := fun i => by
        have h := (Finset.card_eq_one.mp (Finset.card_singleton i)).choose_spec
        exact (Finset.singleton_injective h).symm
      right_inv := fun s => by
        apply Subtype.ext
        exact (Finset.card_eq_one.mp s.property).choose_spec.symm }
  rw [← Equiv.sum_comp e]
  simp_rw [← Equiv.sum_comp e]
  refine sum_antisym_eq_zero _ (fun i => ?_) (fun i j hij => ?_)
  · simp [e]
  · have hdisj : Disjoint ({i} : Finset (Fin n)) {j} := Finset.disjoint_singleton.mpr (ne_of_lt hij)
    have hdisj' : Disjoint ({j} : Finset (Fin n)) {i} := hdisj.symm
    have hun_comm : ({i} : Finset (Fin n)) ∪ {j} = {j} ∪ {i} := Finset.union_comm _ _
    simp only [e, Equiv.coe_fn_mk, hdisj, hdisj', true_and, hun_comm]
    by_cases hu : ({j} : Finset (Fin n)) ∪ {i} = u.val
    · simp only [hu, ↓reduceIte]
      have h1 : invCount ({i} : Finset (Fin n)) {j} = 0 := by
        rw [invCount_singleton_left, posIn, Finset.filter_singleton]
        simp [not_lt.mpr (le_of_lt hij)]
      have h2 : invCount ({j} : Finset (Fin n)) {i} = 1 := by
        rw [invCount_singleton_left, posIn, Finset.filter_singleton]
        simp [hij]
      rw [h1, h2, pow_zero, pow_one, one_smul, neg_one_smul, mul_comm (a ⟨{j}, _⟩) (a ⟨{i}, _⟩),
        add_neg_cancel]
    · simp only [hu, ↓reduceIte, add_zero]

/-- The graded exterior algebra `⨁_p ExtTerm k n p` packaged as a `k`-algebra. -/
structure ExtDirectSum (k : Type*) [CommRing k] (n : ℕ) where
  /-- Underlying direct sum element. -/
  toDS : ⨁ p : ℕ, ExtTerm k n p

namespace ExtDirectSum

@[ext]
theorem ext {x y : ExtDirectSum k n} (h : x.toDS = y.toDS) : x = y := by
  cases x; cases y; cases h; rfl

instance : AddCommGroup (ExtDirectSum k n) where
  add x y := ⟨x.toDS + y.toDS⟩
  zero := ⟨0⟩
  neg x := ⟨-x.toDS⟩
  add_assoc _ _ _ := ext (add_assoc _ _ _)
  zero_add _ := ext (zero_add _)
  add_zero _ := ext (add_zero _)
  neg_add_cancel _ := ext (neg_add_cancel _)
  add_comm _ _ := ext (add_comm _ _)
  nsmul m x := ⟨m • x.toDS⟩
  nsmul_zero _ := ext (zero_smul _ _)
  nsmul_succ _ _ := ext (succ_nsmul _ _)
  zsmul m x := ⟨m • x.toDS⟩
  zsmul_zero' _ := ext (zero_smul _ _)
  zsmul_succ' m x := ext (by
    change ((m.succ : ℤ) • x.toDS) = (m : ℤ) • x.toDS + x.toDS
    rw [Nat.cast_succ, add_smul, one_smul])
  zsmul_neg' m x := ext (by
    change (Int.negSucc m • x.toDS) = -((m.succ : ℤ) • x.toDS)
    rw [negSucc_zsmul, natCast_zsmul])

instance : Module k (ExtDirectSum k n) where
  smul r x := ⟨r • x.toDS⟩
  one_smul _ := ext (one_smul _ _)
  mul_smul _ _ _ := ext (mul_smul _ _ _)
  smul_zero _ := ext (smul_zero _)
  smul_add _ _ _ := ext (smul_add _ _ _)
  add_smul _ _ _ := ext (add_smul _ _ _)
  zero_smul _ := ext (zero_smul _ _)

/-- Linear equivalence between `ExtDirectSum k n` and `⨁ p : ℕ, ExtTerm k n p`. -/
def dsEquiv (k : Type*) [CommRing k] (n : ℕ) :
    ExtDirectSum k n ≃ₗ[k] (⨁ p : ℕ, ExtTerm k n p) where
  toFun := toDS
  invFun := mk
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Canonical inclusion of degree-`p` forms into `ExtDirectSum k n`. -/
def of (p : ℕ) : ExtTerm k n p →ₗ[k] ExtDirectSum k n :=
  (dsEquiv k n).symm.toLinearMap.comp (DirectSum.lof k ℕ (fun p => ExtTerm k n p) p)

/-- Universal property of `ExtDirectSum k n` as a direct sum of `ExtTerm k n p`. -/
def lift {W : Type*} [AddCommGroup W] [Module k W]
    (φ : ∀ p : ℕ, ExtTerm k n p →ₗ[k] W) : ExtDirectSum k n →ₗ[k] W :=
  (DirectSum.toModule k ℕ W φ).comp (dsEquiv k n).toLinearMap

@[simp]
theorem lift_of {W : Type*} [AddCommGroup W] [Module k W]
    (φ : ∀ p : ℕ, ExtTerm k n p →ₗ[k] W) (p : ℕ) (v : ExtTerm k n p) :
    lift φ (of p v) = φ p v := by
  simp [lift, of, dsEquiv]

/-- Extensionality for `k`-linear maps out of `ExtDirectSum k n` on homogeneous components. -/
theorem linearMap_ext_of {W : Type*} [AddCommGroup W] [Module k W]
    {F G : ExtDirectSum k n →ₗ[k] W}
    (h : ∀ p (v : ExtTerm k n p), F (of p v) = G (of p v)) : F = G := by
  have hds : F.comp (dsEquiv k n).symm.toLinearMap = G.comp (dsEquiv k n).symm.toLinearMap :=
    DirectSum.linearMap_ext k fun p => LinearMap.ext fun v => h p v
  refine LinearMap.ext fun x => ?_
  have hx := LinearMap.congr_fun hds x.toDS
  simpa [dsEquiv] using hx

/-- The basis element `e_s ∈ ExtDirectSum k n` for any subset `s : Finset (Fin n)`. -/
def basisElem (k : Type*) [CommRing k] {n : ℕ} (s : Finset (Fin n)) : ExtDirectSum k n :=
  of s.card (extSingle ⟨s, rfl⟩ (1 : k))

theorem of_extSingle_eq_basisElem {p : ℕ} (s : FinSubset n p) (a : k) :
    of p (extSingle s a) = a • basisElem k s.val := by
  rcases s with ⟨s, rfl⟩
  rw [basisElem, ← map_smul]
  congr 1
  funext t
  by_cases ht : t = ⟨s, rfl⟩
  · subst ht; simp
  · simp [extSingle_eq_of_ne ht]

/-- Extensionality for `k`-linear maps out of `ExtDirectSum k n` on `basisElem k s`. -/
theorem linearMap_ext {W : Type*} [AddCommGroup W] [Module k W]
    {F G : ExtDirectSum k n →ₗ[k] W}
    (h : ∀ s : Finset (Fin n), F (basisElem k s) = G (basisElem k s)) :
    F = G := by
  refine linearMap_ext_of fun p v => ?_
  have hv : v = ∑ s : FinSubset n p, v s • extSingle s (1 : k) := by
    funext t
    simp [extSingle, Finset.sum_apply, Pi.single_apply]
  rw [hv, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [map_smul, map_smul, map_smul, of_extSingle_eq_basisElem, one_smul, h s.val]

/-- Bilinear multiplication on `ExtDirectSum k n` induced by `wedgeProd`. -/
def mulBilin (k : Type*) [CommRing k] (n : ℕ) :
    ExtDirectSum k n →ₗ[k] ExtDirectSum k n →ₗ[k] ExtDirectSum k n :=
  lift fun p =>
    { toFun := fun a => lift fun q => (of (p + q)).comp (wedgeProd k n p q a)
      map_add' := fun a₁ a₂ => by
        refine linearMap_ext_of fun q b => ?_
        simp
      map_smul' := fun r a => by
        refine linearMap_ext_of fun q b => ?_
        simp }

theorem mulBilin_of (p q : ℕ) (a : ExtTerm k n p) (b : ExtTerm k n q) :
    mulBilin k n (of p a) (of q b) = of (p + q) (wedgeProd k n p q a b) := by
  simp [mulBilin]

theorem mulBilin_basisElem (s t : Finset (Fin n)) :
    mulBilin k n (basisElem k s) (basisElem k t) =
      if Disjoint s t then
        ((-1 : ℤ) ^ invCount s t) • basisElem k (s ∪ t)
      else 0 := by
  rw [basisElem, basisElem, mulBilin_of, wedgeProd_single_single]
  by_cases h : Disjoint s t
  · simp only [h, ↓reduceDIte, ↓reduceIte, map_zsmul, mul_one]
    rw [of_extSingle_eq_basisElem, one_smul]
  · simp only [h, ↓reduceDIte, ↓reduceIte, map_zero]

theorem mulBilin_assoc (x y z : ExtDirectSum k n) :
    mulBilin k n (mulBilin k n x y) z = mulBilin k n x (mulBilin k n y z) := by
  have step : ∀ s t u : Finset (Fin n),
      mulBilin k n (mulBilin k n (basisElem k s) (basisElem k t)) (basisElem k u) =
        mulBilin k n (basisElem k s) (mulBilin k n (basisElem k t) (basisElem k u)) := by
    intro s t u
    rw [mulBilin_basisElem s t, mulBilin_basisElem t u]
    by_cases hst : Disjoint s t
    · simp only [hst, ↓reduceIte, map_zsmul, LinearMap.smul_apply, mulBilin_basisElem (s ∪ t) u]
      by_cases htu : Disjoint t u
      · simp only [htu, ↓reduceIte, map_zsmul, mulBilin_basisElem s (t ∪ u)]
        by_cases hsu : Disjoint s u
        · have h1 : Disjoint (s ∪ t) u := Finset.disjoint_union_left.mpr ⟨hsu, htu⟩
          have h2 : Disjoint s (t ∪ u) := Finset.disjoint_union_right.mpr ⟨hst, hsu⟩
          simp only [h1, h2, ↓reduceIte, smul_smul, ← pow_add, Finset.union_assoc]
          rw [invCount_assoc hst htu, add_comm (invCount t u)]
        · have h1 : ¬ Disjoint (s ∪ t) u := fun h => hsu (Finset.disjoint_union_left.mp h).1
          have h2 : ¬ Disjoint s (t ∪ u) := fun h => hsu (Finset.disjoint_union_right.mp h).2
          simp only [h1, h2, ↓reduceIte, smul_zero]
      · have h1 : ¬ Disjoint (s ∪ t) u := fun h => htu (Finset.disjoint_union_left.mp h).2
        simp only [htu, h1, ↓reduceIte, smul_zero, map_zero]
    · simp only [hst, ↓reduceIte, map_zero, LinearMap.zero_apply]
      by_cases htu : Disjoint t u
      · have h2 : ¬ Disjoint s (t ∪ u) := fun h => hst (Finset.disjoint_union_right.mp h).1
        simp only [htu, ↓reduceIte, map_zsmul, mulBilin_basisElem s (t ∪ u), h2, smul_zero]
      · simp only [htu, ↓reduceIte, map_zero]
  have h1 : ∀ s t : Finset (Fin n),
      (mulBilin k n (mulBilin k n (basisElem k s) (basisElem k t))) =
        (mulBilin k n (basisElem k s)).comp (mulBilin k n (basisElem k t)) := fun s t =>
    linearMap_ext fun u => step s t u
  let L : ExtDirectSum k n →ₗ[k] ExtDirectSum k n :=
    ((mulBilin k n).flip z).comp ((mulBilin k n).flip y)
  let R : ExtDirectSum k n →ₗ[k] ExtDirectSum k n :=
    (mulBilin k n).flip (mulBilin k n y z)
  suffices hLR : L = R from LinearMap.congr_fun hLR x
  refine linearMap_ext fun s => ?_
  change mulBilin k n (mulBilin k n (basisElem k s) y) z =
    mulBilin k n (basisElem k s) (mulBilin k n y z)
  let Ly : ExtDirectSum k n →ₗ[k] ExtDirectSum k n :=
    ((mulBilin k n).flip z).comp (mulBilin k n (basisElem k s))
  let Ry : ExtDirectSum k n →ₗ[k] ExtDirectSum k n :=
    (mulBilin k n (basisElem k s)).comp ((mulBilin k n).flip z)
  suffices hLRy : Ly = Ry from LinearMap.congr_fun hLRy y
  refine linearMap_ext fun t => ?_
  exact LinearMap.congr_fun (h1 s t) z

theorem mulBilin_one_left (x : ExtDirectSum k n) :
    mulBilin k n (basisElem k ∅) x = x := by
  suffices h : mulBilin k n (basisElem k ∅) = LinearMap.id from LinearMap.congr_fun h x
  refine linearMap_ext fun s => ?_
  simp [mulBilin_basisElem]

theorem mulBilin_one_right (x : ExtDirectSum k n) :
    mulBilin k n x (basisElem k ∅) = x := by
  suffices h : (mulBilin k n).flip (basisElem k ∅) = LinearMap.id from LinearMap.congr_fun h x
  refine linearMap_ext fun s => ?_
  simp [mulBilin_basisElem]

instance : Ring (ExtDirectSum k n) :=
  { (inferInstance : AddCommGroup (ExtDirectSum k n)) with
    mul := fun x y => mulBilin k n x y
    one := basisElem k ∅
    left_distrib := fun x y z => map_add (mulBilin k n x) y z
    right_distrib := fun x y z => by
      change mulBilin k n (x + y) z = mulBilin k n x z + mulBilin k n y z
      rw [map_add, LinearMap.add_apply]
    zero_mul := fun x => by
      change mulBilin k n 0 x = 0
      rw [map_zero, LinearMap.zero_apply]
    mul_zero := fun x => map_zero (mulBilin k n x)
    mul_assoc := mulBilin_assoc
    one_mul := mulBilin_one_left
    mul_one := mulBilin_one_right }

@[simp]
theorem mul_def (x y : ExtDirectSum k n) : x * y = mulBilin k n x y := rfl

@[simp]
theorem one_def : (1 : ExtDirectSum k n) = basisElem k ∅ := rfl

instance : Algebra k (ExtDirectSum k n) :=
  Algebra.ofModule
    (fun r x y => by
      change mulBilin k n (r • x) y = r • mulBilin k n x y
      rw [map_smul, LinearMap.smul_apply])
    (fun r x y => by
      change mulBilin k n x (r • y) = r • mulBilin k n x y
      rw [map_smul])

theorem basisElem_mul (s t : Finset (Fin n)) :
    basisElem k s * basisElem k t =
      if Disjoint s t then ((-1 : ℤ) ^ invCount s t) • basisElem k (s ∪ t) else 0 :=
  mulBilin_basisElem s t

/-- Graded commutativity of the exterior algebra on basis elements:
`e_s * e_t = (-1)^{|s|·|t|} e_t * e_s`. -/
theorem basisElem_mul_comm (s t : Finset (Fin n)) :
    basisElem k s * basisElem k t =
      ((-1 : ℤ) ^ (s.card * t.card)) • (basisElem k t * basisElem k s) := by
  rw [basisElem_mul s t, basisElem_mul t s]
  by_cases h : Disjoint s t
  · have h' : Disjoint t s := h.symm
    simp only [h, h', ↓reduceIte, smul_smul, ← pow_add, Finset.union_comm t s]
    have hinv := invCount_add_swap h
    have hpow : (-1 : ℤ) ^ (s.card * t.card + invCount t s) = (-1 : ℤ) ^ invCount s t := by
      have : s.card * t.card + invCount t s = invCount s t + 2 * invCount t s := by omega
      rw [this, pow_add, pow_mul, show (-1 : ℤ) ^ 2 = 1 by decide, one_pow, mul_one]
    rw [hpow]
  · have h' : ¬ Disjoint t s := fun ht => h ht.symm
    simp only [h, h', ↓reduceIte, smul_zero]

/-- Graded commutativity on homogeneous elements of degrees `p` and `q`:
`of p a * of q b = (-1)^{pq} • (of q b * of p a)`. -/
theorem of_mul_comm (p q : ℕ) (a : ExtTerm k n p) (b : ExtTerm k n q) :
    of p a * of q b = ((-1 : ℤ) ^ (p * q)) • (of q b * of p a) := by
  have ha : a = ∑ s : FinSubset n p, a s • extSingle s (1 : k) := by
    funext u; simp [extSingle, Finset.sum_apply, Pi.single_apply]
  have hb : b = ∑ t : FinSubset n q, b t • extSingle t (1 : k) := by
    funext u; simp [extSingle, Finset.sum_apply, Pi.single_apply]
  rw [ha, hb, map_sum, map_sum, Finset.sum_mul, Finset.sum_mul]
  simp_rw [Finset.mul_sum, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun s _ => ?_
  simp only [map_smul, of_extSingle_eq_basisElem, one_smul, smul_mul_assoc, mul_smul_comm]
  rw [basisElem_mul_comm s.val t.val, s.property, t.property,
    smul_comm (a s) ((-1 : ℤ) ^ (p * q)), smul_comm (b t) ((-1 : ℤ) ^ (p * q)),
    smul_comm (a s) (b t)]

/-- Product of `ExteriorAlgebra.ι k (Pi.single i 1)` over a list of indices. -/
def ιListProd (k : Type*) [CommRing k] {n : ℕ} (l : List (Fin n)) :
    ExteriorAlgebra k (Fin n → k) :=
  (l.map fun i => ExteriorAlgebra.ι k (Pi.single i (1 : k))).prod

/-- Product of `ExteriorAlgebra.ι k (Pi.single i 1)` over a finset `s` in increasing order. -/
def ιFinsetProd (k : Type*) [CommRing k] {n : ℕ} (s : Finset (Fin n)) :
    ExteriorAlgebra k (Fin n → k) :=
  ιListProd k (s.sort (· ≤ ·))

theorem ι_single_mul_ιFinsetProd (i : Fin n) (s : Finset (Fin n)) :
    ExteriorAlgebra.ι k (Pi.single i (1 : k)) * ιFinsetProd k s =
      if i ∈ s then 0
      else ((-1 : ℤ) ^ posIn i s) • ιFinsetProd k (insert i s) := by
  induction hs : s.card generalizing s with
  | zero =>
    have hse : s = ∅ := Finset.card_eq_zero.mp hs
    subst hse
    simp [ιFinsetProd, ιListProd]
  | succ m ih =>
    have hne : s.Nonempty := Finset.card_pos.mp (by omega)
    let j := s.min' hne
    have hj_mem : j ∈ s := Finset.min'_mem s hne
    set s' := s.erase j
    have hj_not : j ∉ s' := Finset.notMem_erase j s
    have hs'_card : s'.card = m := by
      have h1 : s'.card = s.card - 1 := Finset.card_erase_of_mem hj_mem
      omega
    have hj_lt : ∀ x ∈ s', j < x := fun x hx => by
      rw [Finset.mem_erase] at hx
      exact lt_of_le_of_ne (Finset.min'_le s x hx.2) (Ne.symm hx.1)
    have hsort_s : s.sort (· ≤ ·) = j :: s'.sort (· ≤ ·) := by
      have h := Finset.sort_insert (r := (· ≤ ·)) (s := s') (a := j)
        (fun x hx => le_of_lt (hj_lt x hx)) hj_not
      rwa [Finset.insert_erase hj_mem] at h
    have hprod_s : ιFinsetProd k s =
        ExteriorAlgebra.ι k (Pi.single j (1 : k)) * ιFinsetProd k s' := by
      simp [ιFinsetProd, hsort_s, ιListProd]
    rcases lt_trichotomy i j with hij | rfl | hji
    · have hi_not_s : i ∉ s := fun hi => not_lt.mpr (Finset.min'_le s i hi) hij
      have hpos : posIn i s = 0 := by
        rw [posIn, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro x hx
        exact not_lt.mpr (le_trans (le_of_lt hij) (Finset.min'_le s x hx))
      have hsort_ins : (insert i s).sort (· ≤ ·) = i :: s.sort (· ≤ ·) :=
        Finset.sort_insert (r := (· ≤ ·)) (s := s) (a := i)
          (fun x hx => le_trans (le_of_lt hij) (Finset.min'_le s x hx)) hi_not_s
      simp only [hi_not_s, ↓reduceIte, hpos, pow_zero, one_smul, ιFinsetProd, hsort_ins, ιListProd,
        List.map_cons, List.prod_cons]
    · simp only [hj_mem, ↓reduceIte, hprod_s, ← mul_assoc, ExteriorAlgebra.ι_sq_zero, zero_mul]
    · let ei : Fin n → k := Pi.single i (1 : k)
      let ej : Fin n → k := Pi.single j (1 : k)
      have hswap : ExteriorAlgebra.ι k ei * ExteriorAlgebra.ι k ej =
          -(ExteriorAlgebra.ι k ej * ExteriorAlgebra.ι k ei) :=
        eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap ei ej)
      change ExteriorAlgebra.ι k ei * ιFinsetProd k s = _
      rw [hprod_s]
      change ExteriorAlgebra.ι k ei * (ExteriorAlgebra.ι k ej * ιFinsetProd k s') = _
      rw [← mul_assoc, hswap, neg_mul, mul_assoc]
      change -(ExteriorAlgebra.ι k ej * (ExteriorAlgebra.ι k (Pi.single i (1 : k)) *
        ιFinsetProd k s')) = _
      rw [ih s' hs'_card]
      by_cases hi_s' : i ∈ s'
      · have hi_s : i ∈ s := Finset.mem_of_mem_erase hi_s'
        simp only [hi_s', hi_s, ↓reduceIte, mul_zero, neg_zero]
      · have hi_s : i ∉ s := fun hi => hi_s' (Finset.mem_erase.mpr ⟨ne_of_gt hji, hi⟩)
        simp only [hi_s', hi_s, ↓reduceIte]
        rw [mul_smul_comm ((-1 : ℤ) ^ posIn i s'), ← neg_smul, ← neg_one_mul, ← pow_succ']
        have hpos : posIn i s = posIn i s' + 1 := by
          have hs_ins : s = insert j s' := (Finset.insert_erase hj_mem).symm
          rw [hs_ins, posIn_insert_of_lt hji hj_not]
        rw [hpos]
        congr 1
        have hsort_ins : (insert i s).sort (· ≤ ·) = j :: (insert i s').sort (· ≤ ·) := by
          have hj_not_ins : j ∉ insert i s' := by
            simp [ne_of_lt hji, hj_not]
          have h := Finset.sort_insert (r := (· ≤ ·)) (s := insert i s') (a := j)
            (fun x hx => by
              rcases Finset.mem_insert.mp hx with rfl | hx'
              · exact le_of_lt hji
              · exact le_of_lt (hj_lt x hx'))
            hj_not_ins
          have heq : insert j (insert i s') = insert i s := by
            rw [Finset.insert_comm, Finset.insert_erase hj_mem]
          rwa [heq] at h
        simp [ιFinsetProd, hsort_ins, ιListProd, ej]

/-- The forward `k`-linear map `ExtDirectSum k n →ₗ[k] ExteriorAlgebra k (Fin n → k)` sending
`e_s` to the ordered product `ι(e_{i_1}) * ... * ι(e_{i_p})`. -/
def toExteriorLinear (k : Type*) [CommRing k] (n : ℕ) :
    ExtDirectSum k n →ₗ[k] ExteriorAlgebra k (Fin n → k) :=
  lift fun p =>
    { toFun := fun v => ∑ s : FinSubset n p, v s • ιFinsetProd k s.val
      map_add' := fun v₁ v₂ => by
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun r v => by
        simp only [Pi.smul_apply, smul_eq_mul, mul_smul, RingHom.id_apply, Finset.smul_sum] }

@[simp]
theorem toExteriorLinear_basisElem (s : Finset (Fin n)) :
    toExteriorLinear k n (basisElem k s) = ιFinsetProd k s := by
  unfold toExteriorLinear basisElem
  rw [lift_of]
  simp only [LinearMap.coe_mk, AddHom.coe_mk]
  rw [Finset.sum_eq_single ⟨s, rfl⟩]
  · simp
  · intro t _ hts
    rw [extSingle_eq_of_ne hts, zero_smul]
  · intro hs
    exact absurd (Finset.mem_univ _) hs

theorem toExteriorLinear_mul_singleton (i : Fin n) (t : Finset (Fin n)) :
    toExteriorLinear k n (basisElem k {i} * basisElem k t) =
      ExteriorAlgebra.ι k (Pi.single i (1 : k)) * ιFinsetProd k t := by
  rw [basisElem_mul, ι_single_mul_ιFinsetProd, invCount_singleton_left]
  by_cases hi : i ∈ t
  · have hnd : ¬ Disjoint ({i} : Finset (Fin n)) t := by simp [hi]
    simp only [hi, hnd, ↓reduceIte, map_zero]
  · have hd : Disjoint ({i} : Finset (Fin n)) t := Finset.disjoint_singleton_left.mpr hi
    simp only [hi, hd, ↓reduceIte, map_zsmul, toExteriorLinear_basisElem, Finset.singleton_union]

theorem toExteriorLinear_mul_basisElem (s t : Finset (Fin n)) :
    toExteriorLinear k n (basisElem k s * basisElem k t) =
      toExteriorLinear k n (basisElem k s) * toExteriorLinear k n (basisElem k t) := by
  induction hs : s.card generalizing s with
  | zero =>
    have hse : s = ∅ := Finset.card_eq_zero.mp hs
    subst hse
    rw [toExteriorLinear_basisElem ∅, toExteriorLinear_basisElem t]
    rw [← one_def, one_mul, toExteriorLinear_basisElem t]
    simp [ιFinsetProd, ιListProd]
  | succ m ih =>
    have hne : s.Nonempty := Finset.card_pos.mp (by omega)
    let i := s.min' hne
    have hi_mem : i ∈ s := Finset.min'_mem s hne
    set s' := s.erase i
    have hi_not : i ∉ s' := Finset.notMem_erase i s
    have hs'_card : s'.card = m := by
      have h1 : s'.card = s.card - 1 := Finset.card_erase_of_mem hi_mem
      omega
    have hlt_s' : ∀ j ∈ s', i < j := fun j hj => by
      rw [Finset.mem_erase] at hj
      exact lt_of_le_of_ne (Finset.min'_le s j hj.2) (Ne.symm hj.1)
    have hpos_i : posIn i s' = 0 := by
      rw [posIn, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro j hj
      exact not_lt.mpr (le_of_lt (hlt_s' j hj))
    have hdisj_i : Disjoint ({i} : Finset (Fin n)) s' := Finset.disjoint_singleton_left.mpr hi_not
    have hs_eq : basisElem k s = basisElem k {i} * basisElem k s' := by
      rw [basisElem_mul]
      simp only [hdisj_i, ↓reduceIte, invCount_singleton_left, hpos_i, pow_zero, one_smul,
        Finset.singleton_union]
      rw [Finset.insert_erase hi_mem]
    have h_step : ∀ u : Finset (Fin n),
        toExteriorLinear k n (basisElem k {i} * basisElem k u) =
          ExteriorAlgebra.ι k (Pi.single i (1 : k)) * toExteriorLinear k n (basisElem k u) := by
      intro u
      rw [toExteriorLinear_basisElem]
      exact toExteriorLinear_mul_singleton i u
    have h_left : ∀ x : ExtDirectSum k n,
        toExteriorLinear k n (basisElem k {i} * x) =
          ExteriorAlgebra.ι k (Pi.single i (1 : k)) * toExteriorLinear k n x := by
      intro x
      let L : ExtDirectSum k n →ₗ[k] ExteriorAlgebra k (Fin n → k) :=
        (toExteriorLinear k n).comp (mulBilin k n (basisElem k {i}))
      let R : ExtDirectSum k n →ₗ[k] ExteriorAlgebra k (Fin n → k) :=
        (LinearMap.mulLeft k (ExteriorAlgebra.ι k (Pi.single i (1 : k)))).comp
          (toExteriorLinear k n)
      suffices hLR : L = R from LinearMap.congr_fun hLR x
      exact linearMap_ext h_step
    rw [hs_eq, mul_assoc, h_left (basisElem k s' * basisElem k t), ih s' hs'_card, ← mul_assoc,
      ← h_left (basisElem k s')]

/-- The forward `k`-algebra homomorphism `ExtDirectSum k n →ₐ[k] ExteriorAlgebra k (Fin n → k)`. -/
def toExteriorAlgHom (k : Type*) [CommRing k] (n : ℕ) :
    ExtDirectSum k n →ₐ[k] ExteriorAlgebra k (Fin n → k) :=
  AlgHom.ofLinearMap (toExteriorLinear k n)
    (by
      rw [one_def, toExteriorLinear_basisElem]
      simp [ιFinsetProd, ιListProd])
    (fun x y => by
      let L : ExtDirectSum k n →ₗ[k] ExteriorAlgebra k (Fin n → k) :=
        (toExteriorLinear k n).comp ((mulBilin k n).flip y)
      let R : ExtDirectSum k n →ₗ[k] ExteriorAlgebra k (Fin n → k) :=
        (LinearMap.mulRight k (toExteriorLinear k n y)).comp (toExteriorLinear k n)
      suffices hLR : L = R from LinearMap.congr_fun hLR x
      refine linearMap_ext fun s => ?_
      let Ly : ExtDirectSum k n →ₗ[k] ExteriorAlgebra k (Fin n → k) :=
        (toExteriorLinear k n).comp (mulBilin k n (basisElem k s))
      let Ry : ExtDirectSum k n →ₗ[k] ExteriorAlgebra k (Fin n → k) :=
        (LinearMap.mulLeft k (toExteriorLinear k n (basisElem k s))).comp (toExteriorLinear k n)
      suffices hLRy : Ly = Ry from LinearMap.congr_fun hLRy y
      exact linearMap_ext fun t => toExteriorLinear_mul_basisElem s t)

/-- The generator map `(Fin n → k) →ₗ[k] ExtDirectSum k n`, sending `v ↦ ∑ i, v i • e_{i}`. -/
def fromVecLinear (k : Type*) [CommRing k] (n : ℕ) :
    (Fin n → k) →ₗ[k] ExtDirectSum k n where
  toFun v := ∑ i : Fin n, v i • basisElem k {i}
  map_add' v₁ v₂ := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' r v := by simp [mul_smul, Finset.smul_sum]

/-- The square of any degree-1 element vanishes in `ExtDirectSum k n` (valid in any
characteristic, including characteristic 2). -/
theorem fromVecLinear_sq_zero (v : Fin n → k) :
    fromVecLinear k n v * fromVecLinear k n v = 0 := by
  change (∑ i : Fin n, v i • basisElem k {i}) * (∑ j : Fin n, v j • basisElem k {j}) = 0
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum, smul_mul_assoc, mul_smul_comm]
  refine sum_antisym_eq_zero
    (fun i j : Fin n => v i • v j • (basisElem k {i} * basisElem k {j}))
    (fun i => ?_) (fun i j _ => ?_)
  · rw [basisElem_mul]
    simp
  · rw [basisElem_mul_comm ({i} : Finset (Fin n)) {j}, Finset.card_singleton,
      Finset.card_singleton, mul_one, pow_one, neg_one_smul, smul_neg, smul_neg,
      smul_comm (v i) (v j), neg_add_cancel]

/-- The backward `k`-algebra homomorphism `ExteriorAlgebra k (Fin n → k) →ₐ[k] ExtDirectSum k n`
from the universal property of `ExteriorAlgebra`. -/
def fromExteriorAlgHom (k : Type*) [CommRing k] (n : ℕ) :
    ExteriorAlgebra k (Fin n → k) →ₐ[k] ExtDirectSum k n :=
  ExteriorAlgebra.lift k ⟨fromVecLinear k n, fromVecLinear_sq_zero⟩

theorem fromExteriorAlgHom_ι_single (i : Fin n) :
    fromExteriorAlgHom k n (ExteriorAlgebra.ι k (Pi.single i (1 : k))) = basisElem k {i} := by
  simp only [fromExteriorAlgHom, ExteriorAlgebra.lift_ι_apply, fromVecLinear, LinearMap.coe_mk,
    AddHom.coe_mk]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    rw [Pi.single_eq_of_ne hji, zero_smul]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

/-- The explicit `k`-algebra isomorphism `ExtDirectSum k n ≃ₐ[k] ExteriorAlgebra k (Fin n → k)`. -/
def extDirectSumAlgEquiv (k : Type*) [CommRing k] (n : ℕ) :
    ExtDirectSum k n ≃ₐ[k] ExteriorAlgebra k (Fin n → k) :=
  AlgEquiv.ofAlgHom (toExteriorAlgHom k n) (fromExteriorAlgHom k n)
    (by
      refine ExteriorAlgebra.hom_ext (LinearMap.ext fun v => ?_)
      simp only [AlgHom.comp_apply, AlgHom.id_apply, LinearMap.comp_apply,
        AlgHom.toLinearMap_apply, fromExteriorAlgHom, ExteriorAlgebra.lift_ι_apply,
        fromVecLinear, LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_smul]
      have hsingle : ∀ i : Fin n,
          toExteriorAlgHom k n (basisElem k {i}) = ExteriorAlgebra.ι k (Pi.single i (1 : k)) := by
        intro i
        change toExteriorLinear k n (basisElem k {i}) = _
        rw [toExteriorLinear_basisElem]
        simp [ιFinsetProd, ιListProd]
      simp_rw [hsingle, ← map_smul, ← map_sum]
      congr 1
      funext j
      simp [Finset.sum_apply, Pi.single_apply])
    (by
      refine AlgHom.toLinearMap_injective (linearMap_ext fun s => ?_)
      simp only [AlgHom.toLinearMap_apply, AlgHom.comp_apply, AlgHom.id_apply]
      have hto : toExteriorAlgHom k n (basisElem k s) = ιFinsetProd k s :=
        toExteriorLinear_basisElem s
      rw [hto]
      clear hto
      induction hs : s.card generalizing s with
      | zero =>
        have hse : s = ∅ := Finset.card_eq_zero.mp hs
        subst hse
        simp [ιFinsetProd, ιListProd]
      | succ m ih =>
        have hne : s.Nonempty := Finset.card_pos.mp (by omega)
        let i := s.min' hne
        have hi_mem : i ∈ s := Finset.min'_mem s hne
        set s' := s.erase i
        have hi_not : i ∉ s' := Finset.notMem_erase i s
        have hs'_card : s'.card = m := by
          have h1 : s'.card = s.card - 1 := Finset.card_erase_of_mem hi_mem
          omega
        have hi_lt : ∀ j ∈ s', i < j := fun j hj => by
          rw [Finset.mem_erase] at hj
          exact lt_of_le_of_ne (Finset.min'_le s j hj.2) (Ne.symm hj.1)
        have hsort_s : s.sort (· ≤ ·) = i :: s'.sort (· ≤ ·) := by
          have h := Finset.sort_insert (r := (· ≤ ·)) (s := s') (a := i)
            (fun j hj => le_of_lt (hi_lt j hj)) hi_not
          rwa [Finset.insert_erase hi_mem] at h
        have hprod_s : ιFinsetProd k s =
            ExteriorAlgebra.ι k (Pi.single i (1 : k)) * ιFinsetProd k s' := by
          simp [ιFinsetProd, hsort_s, ιListProd]
        rw [hprod_s, map_mul, fromExteriorAlgHom_ι_single, ih s' hs'_card, basisElem_mul]
        have hdisj : Disjoint ({i} : Finset (Fin n)) s' := Finset.disjoint_singleton_left.mpr hi_not
        have hpos : posIn i s' = 0 := by
          rw [posIn, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro j hj
          exact not_lt.mpr (le_of_lt (hi_lt j hj))
        simp only [hdisj, ↓reduceIte, invCount_singleton_left, hpos, pow_zero, one_smul,
          Finset.singleton_union]
        rw [Finset.insert_erase hi_mem])

end ExtDirectSum

/-- The total graded `Ext` algebra `⨁_p KoszulExt k n p`, carrying the Yoneda/cup-product
exterior algebra structure transferred along `koszulExtEquiv`. -/
structure KoszulExtAlg (k : Type*) [CommRing k] (n : ℕ) where
  /-- Underlying direct sum element. -/
  toDS : ⨁ p : ℕ, KoszulExt k n p

namespace KoszulExtAlg

@[ext]
theorem ext {x y : KoszulExtAlg k n} (h : x.toDS = y.toDS) : x = y := by
  cases x; cases y; cases h; rfl

instance : AddCommGroup (KoszulExtAlg k n) where
  add x y := ⟨x.toDS + y.toDS⟩
  zero := ⟨0⟩
  neg x := ⟨-x.toDS⟩
  add_assoc _ _ _ := ext (add_assoc _ _ _)
  zero_add _ := ext (zero_add _)
  add_zero _ := ext (add_zero _)
  neg_add_cancel _ := ext (neg_add_cancel _)
  add_comm _ _ := ext (add_comm _ _)
  nsmul m x := ⟨m • x.toDS⟩
  nsmul_zero _ := ext (zero_smul _ _)
  nsmul_succ _ _ := ext (succ_nsmul _ _)
  zsmul m x := ⟨m • x.toDS⟩
  zsmul_zero' _ := ext (zero_smul _ _)
  zsmul_succ' m x := ext (by
    change ((m.succ : ℤ) • x.toDS) = (m : ℤ) • x.toDS + x.toDS
    rw [Nat.cast_succ, add_smul, one_smul])
  zsmul_neg' m x := ext (by
    change (Int.negSucc m • x.toDS) = -((m.succ : ℤ) • x.toDS)
    rw [negSucc_zsmul, natCast_zsmul])

instance : Module k (KoszulExtAlg k n) where
  smul r x := ⟨r • x.toDS⟩
  one_smul _ := ext (one_smul _ _)
  mul_smul _ _ _ := ext (mul_smul _ _ _)
  smul_zero _ := ext (smul_zero _)
  smul_add _ _ _ := ext (smul_add _ _ _)
  add_smul _ _ _ := ext (add_smul _ _ _)
  zero_smul _ := ext (zero_smul _ _)

/-- Linear equivalence between `KoszulExtAlg k n` and `⨁ p : ℕ, KoszulExt k n p`. -/
def dsEquiv (k : Type*) [CommRing k] (n : ℕ) :
    KoszulExtAlg k n ≃ₗ[k] (⨁ p : ℕ, KoszulExt k n p) where
  toFun := toDS
  invFun := mk
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The degreewise `k`-linear equivalence `KoszulExtAlg k n ≃ₗ[k] ExtDirectSum k n`. -/
def toExtDirectSum (k : Type*) [CommRing k] (n : ℕ) :
    KoszulExtAlg k n ≃ₗ[k] ExtDirectSum k n :=
  let f : (⨁ p : ℕ, KoszulExt k n p) →ₗ[k] (⨁ p : ℕ, ExtTerm k n p) :=
    DirectSum.toModule k ℕ (⨁ p : ℕ, ExtTerm k n p) fun p =>
      (DirectSum.lof k ℕ (fun q => ExtTerm k n q) p).comp (koszulExtEquiv k n p).toLinearMap
  let g : (⨁ p : ℕ, ExtTerm k n p) →ₗ[k] (⨁ p : ℕ, KoszulExt k n p) :=
    DirectSum.toModule k ℕ (⨁ p : ℕ, KoszulExt k n p) fun p =>
      (DirectSum.lof k ℕ (fun q => KoszulExt k n q) p).comp
        (koszulExtEquiv k n p).symm.toLinearMap
  { toFun := fun x => ⟨f x.toDS⟩
    invFun := fun y => ⟨g y.toDS⟩
    map_add' := fun x y => ExtDirectSum.ext (map_add f x.toDS y.toDS)
    map_smul' := fun r x => ExtDirectSum.ext (map_smul f r x.toDS)
    left_inv := fun x => by
      apply KoszulExtAlg.ext
      have hgf : g.comp f = LinearMap.id :=
        DirectSum.linearMap_ext k fun p => LinearMap.ext fun v => by simp [f, g]
      exact LinearMap.congr_fun hgf x.toDS
    right_inv := fun y => by
      apply ExtDirectSum.ext
      have hfg : f.comp g = LinearMap.id :=
        DirectSum.linearMap_ext k fun p => LinearMap.ext fun v => by simp [f, g]
      exact LinearMap.congr_fun hfg y.toDS }

instance : Ring (KoszulExtAlg k n) :=
  { (inferInstance : AddCommGroup (KoszulExtAlg k n)) with
    mul := fun x y => (toExtDirectSum k n).symm (toExtDirectSum k n x * toExtDirectSum k n y)
    one := (toExtDirectSum k n).symm 1
    left_distrib := fun x y z => by
      change (toExtDirectSum k n).symm (toExtDirectSum k n x * toExtDirectSum k n (y + z)) =
        (toExtDirectSum k n).symm (toExtDirectSum k n x * toExtDirectSum k n y) +
        (toExtDirectSum k n).symm (toExtDirectSum k n x * toExtDirectSum k n z)
      rw [map_add, mul_add, map_add]
    right_distrib := fun x y z => by
      change (toExtDirectSum k n).symm (toExtDirectSum k n (x + y) * toExtDirectSum k n z) =
        (toExtDirectSum k n).symm (toExtDirectSum k n x * toExtDirectSum k n z) +
        (toExtDirectSum k n).symm (toExtDirectSum k n y * toExtDirectSum k n z)
      rw [map_add, add_mul, map_add]
    zero_mul := fun x => by
      change (toExtDirectSum k n).symm (toExtDirectSum k n 0 * toExtDirectSum k n x) = 0
      rw [map_zero, zero_mul, map_zero]
    mul_zero := fun x => by
      change (toExtDirectSum k n).symm (toExtDirectSum k n x * toExtDirectSum k n 0) = 0
      rw [map_zero, mul_zero, map_zero]
    mul_assoc := fun x y z => by
      change (toExtDirectSum k n).symm
          (toExtDirectSum k n ((toExtDirectSum k n).symm
            (toExtDirectSum k n x * toExtDirectSum k n y)) * toExtDirectSum k n z) =
        (toExtDirectSum k n).symm
          (toExtDirectSum k n x * toExtDirectSum k n ((toExtDirectSum k n).symm
            (toExtDirectSum k n y * toExtDirectSum k n z)))
      rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply, mul_assoc]
    one_mul := fun x => by
      change (toExtDirectSum k n).symm
        (toExtDirectSum k n ((toExtDirectSum k n).symm 1) * toExtDirectSum k n x) = x
      rw [LinearEquiv.apply_symm_apply, one_mul, LinearEquiv.symm_apply_apply]
    mul_one := fun x => by
      change (toExtDirectSum k n).symm
        (toExtDirectSum k n x * toExtDirectSum k n ((toExtDirectSum k n).symm 1)) = x
      rw [LinearEquiv.apply_symm_apply, mul_one, LinearEquiv.symm_apply_apply] }

instance : Algebra k (KoszulExtAlg k n) :=
  Algebra.ofModule
    (fun r x y => by
      change (toExtDirectSum k n).symm (toExtDirectSum k n (r • x) * toExtDirectSum k n y) =
        r • (toExtDirectSum k n).symm (toExtDirectSum k n x * toExtDirectSum k n y)
      rw [map_smul, smul_mul_assoc, map_smul])
    (fun r x y => by
      change (toExtDirectSum k n).symm (toExtDirectSum k n x * toExtDirectSum k n (r • y)) =
        r • (toExtDirectSum k n).symm (toExtDirectSum k n x * toExtDirectSum k n y)
      rw [map_smul, mul_smul_comm, map_smul])

/-- The `k`-algebra equivalence `KoszulExtAlg k n ≃ₐ[k] ExtDirectSum k n`. -/
def toExtDirectSumAlgEquiv (k : Type*) [CommRing k] (n : ℕ) :
    KoszulExtAlg k n ≃ₐ[k] ExtDirectSum k n :=
  AlgEquiv.ofLinearEquiv (toExtDirectSum k n) fun x y => by
    change toExtDirectSum k n ((toExtDirectSum k n).symm
      (toExtDirectSum k n x * toExtDirectSum k n y)) =
      toExtDirectSum k n x * toExtDirectSum k n y
    exact LinearEquiv.apply_symm_apply _ _

/-- The universal `k`-algebra isomorphism
`Ext^*_{k[x₁, ..., x_n]}(k, k) ≃ₐ[k] ExteriorAlgebra k (Fin n → k)`. -/
def koszulExtAlgEquiv (k : Type*) [CommRing k] (n : ℕ) :
    KoszulExtAlg k n ≃ₐ[k] ExteriorAlgebra k (Fin n → k) :=
  (toExtDirectSumAlgEquiv k n).trans (ExtDirectSum.extDirectSumAlgEquiv k n)

end KoszulExtAlg

/-- The Koszul Euler characteristic vanishes for `n ≥ 1`:
`∑_{p=0}^n (-1)^p C(n, p) = 0`. -/
theorem koszul_euler_char {n : ℕ} (hn : 1 ≤ n) :
    ∑ p ∈ Finset.range (n + 1), ((-1 : ℤ) ^ p) * (n.choose p : ℤ) = 0 := by
  have h := add_pow (-1 : ℤ) (1 : ℤ) n
  have h0 : ((-1 : ℤ) + 1) ^ n = 0 := by
    rw [neg_add_cancel, zero_pow (by omega)]
  rw [h0] at h
  simpa [one_pow, mul_one] using h.symm

/-- The Koszul Poincaré polynomial equals `(1 + X)^n`:
`∑_{p=0}^n C(n, p) X^p = (1 + X)^n`. -/
theorem koszul_poincare_poly (k : Type*) [CommRing k] (n : ℕ) :
    ∑ p ∈ Finset.range (n + 1), Polynomial.monomial p (n.choose p : k) =
      (1 + Polynomial.X : Polynomial k) ^ n := by
  rw [add_comm (1 : Polynomial k) Polynomial.X, add_pow]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [one_pow, mul_one, ← Polynomial.C_eq_natCast, mul_comm, Polynomial.C_mul_X_pow_eq_monomial]

end ExteriorAlgebraIso

/-! ### Section 4: Cobar Complex of `𝔾_a^n` and Antisymmetrization Map -/

section CobarAntisym

variable {k : Type*} [CommRing k] {n : ℕ}

/-- Degree-`p` cochains of the algebraic cobar complex of `𝔾_a^n`:
`C^p(𝔾_a^n, k) = O((𝔾_a^n)^p) = MvPolynomial (Fin p × Fin n) k`.
The variable `X (r, i)` represents `1 ⊗ ... ⊗ x_i ⊗ ... ⊗ 1` in the `r`-th tensor factor. -/
abbrev CobarTerm (k : Type*) [CommRing k] (n p : ℕ) :=
  MvPolynomial (Fin p × Fin n) k

/-- Generator image for the `m`-th cosimplicial face map `δ_m : C^p(𝔾_a^n) →ₐ[k] C^{p+1}(𝔾_a^n)`.
* `m = 0` inserts `1` on the left (`r ↦ r + 1`),
* `1 ≤ m ≤ p` applies the additive comultiplication `Δ(x_i) = x_i ⊗ 1 + 1 ⊗ x_i` at slot `m - 1`,
* `m = p + 1` inserts `1` on the right (`r ↦ r`). -/
def cobarFaceGen (k : Type*) [CommRing k] {n : ℕ} (p : ℕ) (m : Fin (p + 2)) :
    Fin p × Fin n → CobarTerm k n (p + 1) :=
  fun x =>
    if m.val ≤ x.fst.val then MvPolynomial.X (x.fst.succ, x.snd)
    else if m.val = x.fst.val + 1 then
      MvPolynomial.X (x.fst.castSucc, x.snd) + MvPolynomial.X (x.fst.succ, x.snd)
    else MvPolynomial.X (x.fst.castSucc, x.snd)

/-- The `m`-th cosimplicial face map `δ_m : C^p(𝔾_a^n, k) →ₐ[k] C^{p+1}(𝔾_a^n, k)`. -/
def cobarFace (k : Type*) [CommRing k] (n p : ℕ) (m : Fin (p + 2)) :
    CobarTerm k n p →ₐ[k] CobarTerm k n (p + 1) :=
  MvPolynomial.aeval (cobarFaceGen k p m)

@[simp]
theorem cobarFace_X (p : ℕ) (m : Fin (p + 2)) (r : Fin p) (i : Fin n) :
    cobarFace k n p m (MvPolynomial.X (r, i)) = cobarFaceGen k p m (r, i) :=
  MvPolynomial.aeval_X _ _

/-- Cosimplicial identity for the cobar face maps of `𝔾_a^n`:
for `a ≤ b`, `δ_{b+1} ∘ δ_a = δ_a ∘ δ_b`. -/
theorem cobarFace_comp (k : Type*) [CommRing k] (n p : ℕ) {a b : Fin (p + 2)} (hab : a ≤ b) :
    (cobarFace k n (p + 1) b.succ).comp (cobarFace k n p a) =
      (cobarFace k n (p + 1) a.castSucc).comp (cobarFace k n p b) := by
  refine MvPolynomial.algHom_ext fun ⟨r, i⟩ => ?_
  have hab' : a.val ≤ b.val := hab
  simp only [AlgHom.comp_apply, cobarFace_X, cobarFaceGen]
  by_cases ha1 : a.val ≤ r.val
  · have ha_lt : a.castSucc.val ≤ r.succ.val := by simp; omega
    by_cases hb1 : b.val ≤ r.val
    · have hb_le : b.succ.val ≤ r.succ.val := by simp; omega
      simp only [ha1, hb1, ↓reduceIte, cobarFace_X, cobarFaceGen, hb_le, ha_lt]
    · by_cases hb2 : b.val = r.val + 1
      · have hb_not : ¬ (b.succ.val ≤ r.succ.val) := by simp; omega
        have hb_eq : b.succ.val = r.succ.val + 1 := by simp; omega
        have ha_cast : a.castSucc.val ≤ r.castSucc.val := by simp; omega
        simp only [ha1, hb1, ↓reduceIte]
        simp only [hb2, ↓reduceIte, map_add, cobarFace_X, cobarFaceGen]
        simp only [hb_not, ha_cast, ha_lt, ↓reduceIte]
        simp only [hb_eq, ↓reduceIte]
        have heq1 : r.castSucc.succ = r.succ.castSucc := by ext; simp
        rw [heq1]
      · have hb_not : ¬ (b.succ.val ≤ r.succ.val) := by simp; omega
        have hb_neq : ¬ (b.succ.val = r.succ.val + 1) := by simp; omega
        have ha_cast : a.castSucc.val ≤ r.castSucc.val := by simp; omega
        simp only [ha1, hb1, hb2, ↓reduceIte, cobarFace_X, cobarFaceGen, hb_not, hb_neq, ha_cast]
        have heq1 : r.castSucc.succ = r.succ.castSucc := by ext; simp
        rw [heq1]
  · by_cases ha2 : a.val = r.val + 1
    · have hb_not1 : ¬ (b.val ≤ r.val) := by omega
      by_cases hb2 : b.val = r.val + 1
      · have h1 : ¬ (b.succ.val ≤ r.castSucc.val) := by simp; omega
        have h2 : ¬ (b.succ.val = r.castSucc.val + 1) := by simp; omega
        have h3 : ¬ (b.succ.val ≤ r.succ.val) := by simp; omega
        have h4 : b.succ.val = r.succ.val + 1 := by simp; omega
        have h5 : ¬ (a.castSucc.val ≤ r.castSucc.val) := by simp; omega
        have h6 : a.castSucc.val = r.castSucc.val + 1 := by simp; omega
        have h7 : a.castSucc.val ≤ r.succ.val := by simp; omega
        simp only [ha1, hb_not1, ↓reduceIte]
        simp only [ha2, hb2, ↓reduceIte, map_add, cobarFace_X, cobarFaceGen]
        simp only [h1, h2, h3, h5, h7, ↓reduceIte]
        simp only [h4, h6, ↓reduceIte]
        have heq1 : r.castSucc.succ = r.succ.castSucc := by ext; simp
        rw [heq1]
        ring
      · have h1 : ¬ (b.succ.val ≤ r.castSucc.val) := by simp; omega
        have h2 : ¬ (b.succ.val = r.castSucc.val + 1) := by simp; omega
        have h3 : ¬ (b.succ.val ≤ r.succ.val) := by simp; omega
        have h4 : ¬ (b.succ.val = r.succ.val + 1) := by simp; omega
        have h5 : ¬ (a.castSucc.val ≤ r.castSucc.val) := by simp; omega
        have h6 : a.castSucc.val = r.castSucc.val + 1 := by simp; omega
        simp only [ha1, hb_not1, ↓reduceIte]
        simp only [ha2, hb2, ↓reduceIte, map_add, cobarFace_X, cobarFaceGen]
        simp only [h1, h3, h5, ↓reduceIte]
        simp only [h2, h4, h6, ↓reduceIte]
        have heq1 : r.castSucc.succ = r.succ.castSucc := by ext; simp
        rw [heq1]
    · have hb_not1 : ¬ (b.val ≤ r.val) := by omega
      have hb_not2 : ¬ (b.val = r.val + 1) := by omega
      have h1 : ¬ (b.succ.val ≤ r.castSucc.val) := by simp; omega
      have h2 : ¬ (b.succ.val = r.castSucc.val + 1) := by simp; omega
      have h3 : ¬ (a.castSucc.val ≤ r.castSucc.val) := by simp; omega
      have h4 : ¬ (a.castSucc.val = r.castSucc.val + 1) := by simp; omega
      simp only [ha1, ha2, hb_not1, hb_not2, ↓reduceIte, cobarFace_X]
      simp only [cobarFaceGen, h1, h2, h3, h4, ↓reduceIte]

/-- The algebraic cobar differential `d^p : C^p(𝔾_a^n, k) →ₗ[k] C^{p+1}(𝔾_a^n, k)`. -/
def dCobar (k : Type*) [CommRing k] (n p : ℕ) :
    CobarTerm k n p →ₗ[k] CobarTerm k n (p + 1) :=
  ∑ m : Fin (p + 2), ((-1 : ℤ) ^ m.val) • (cobarFace k n p m).toLinearMap

theorem dCobar_apply (p : ℕ) (f : CobarTerm k n p) :
    dCobar k n p f = ∑ m : Fin (p + 2), ((-1 : ℤ) ^ m.val) • cobarFace k n p m f := by
  simp [dCobar]

/-- The cobar differential squares to zero: `d^{p+1} ∘ d^p = 0` over any commutative ring `k`. -/
theorem dCobar_sq (k : Type*) [CommRing k] (n p : ℕ) :
    (dCobar k n (p + 1)).comp (dCobar k n p) = 0 := by
  refine LinearMap.ext fun f => ?_
  simp only [LinearMap.comp_apply, LinearMap.zero_apply, dCobar_apply, map_sum, map_zsmul,
    Finset.smul_sum, smul_smul, ← pow_add]
  rw [Finset.sum_comm]
  have hprod : ∑ m : Fin (p + 3), ∑ a : Fin (p + 2),
      ((-1 : ℤ) ^ (a.val + m.val)) •
        cobarFace k n (p + 1) m (cobarFace k n p a f) =
      ∑ q : Fin (p + 3) × Fin (p + 2),
        ((-1 : ℤ) ^ (q.fst.val + q.snd.val)) •
          cobarFace k n (p + 1) q.fst (cobarFace k n p q.snd f) := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun a _ => ?_
    rw [add_comm a.val m.val]
  rw [hprod]
  let U : Finset (Fin (p + 3) × Fin (p + 2)) :=
    Finset.univ.filter fun q => q.snd.val < q.fst.val
  let L : Finset (Fin (p + 3) × Fin (p + 2)) :=
    Finset.univ.filter fun q => q.fst.val ≤ q.snd.val
  let P : Finset (Fin (p + 2) × Fin (p + 2)) :=
    Finset.univ.filter fun q => q.fst ≤ q.snd
  have hdisj : Disjoint U L := by
    rw [Finset.disjoint_filter]
    intro q _ h1 h2; omega
  have huniv : (Finset.univ : Finset (Fin (p + 3) × Fin (p + 2))) = U ∪ L := by
    ext q
    simp only [U, L, Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
    omega
  have hU : ∑ q ∈ U, ((-1 : ℤ) ^ (q.fst.val + q.snd.val)) •
      cobarFace k n (p + 1) q.fst (cobarFace k n p q.snd f) =
      ∑ q ∈ P, ((-1 : ℤ) ^ (q.snd.succ.val + q.fst.val)) •
        cobarFace k n (p + 1) q.snd.succ (cobarFace k n p q.fst f) := by
    symm
    refine Finset.sum_bij (fun q _ => (q.snd.succ, q.fst)) ?_ ?_ ?_ ?_
    · intro q hq
      simp only [P, U, Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_succ] at hq ⊢
      exact Nat.lt_succ_of_le hq
    · intro q₁ _ q₂ _ h
      have h1 : q₁.snd = q₂.snd := Fin.succ_injective _ (congrArg Prod.fst h)
      have h2 : q₁.fst = q₂.fst := congrArg Prod.snd h
      exact Prod.ext h2 h1
    · intro q hq
      simp only [U, Finset.mem_filter, Finset.mem_univ, true_and] at hq
      have hpos : q.fst ≠ 0 := by
        intro h0; rw [h0] at hq; simp at hq
      refine ⟨(q.snd, q.fst.pred hpos), ?_, ?_⟩
      · simp only [P, Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_iff_val_le_val,
          Fin.val_pred]
        omega
      · exact Prod.ext (Fin.succ_pred q.fst hpos) rfl
    · intro _ _; rfl
  have hL : ∑ q ∈ L, ((-1 : ℤ) ^ (q.fst.val + q.snd.val)) •
      cobarFace k n (p + 1) q.fst (cobarFace k n p q.snd f) =
      ∑ q ∈ P, ((-1 : ℤ) ^ (q.fst.castSucc.val + q.snd.val)) •
        cobarFace k n (p + 1) q.fst.castSucc (cobarFace k n p q.snd f) := by
    symm
    refine Finset.sum_bij (fun q _ => (q.fst.castSucc, q.snd)) ?_ ?_ ?_ ?_
    · intro q hq
      simp only [P, L, Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_castSucc] at hq ⊢
      exact hq
    · intro q₁ _ q₂ _ h
      have h1 : q₁.fst = q₂.fst :=
        Fin.castSucc_injective _ (congrArg (fun q : Fin (p + 3) × Fin (p + 2) => q.fst) h)
      have h2 : q₁.snd = q₂.snd := congrArg (fun q : Fin (p + 3) × Fin (p + 2) => q.snd) h
      exact Prod.ext h1 h2
    · intro q hq
      simp only [L, Finset.mem_filter, Finset.mem_univ, true_and] at hq
      have hlt : q.fst.val < p + 2 := lt_of_le_of_lt hq q.snd.isLt
      refine ⟨(⟨q.fst.val, hlt⟩, q.snd), ?_, ?_⟩
      · simp only [P, Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_iff_val_le_val]
        exact hq
      · exact Prod.ext (Fin.ext rfl) rfl
    · intro _ _; rfl
  rw [huniv, Finset.sum_union hdisj, hU, hL, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun q hq => ?_
  simp only [P, Finset.mem_filter, Finset.mem_univ, true_and] at hq
  have hcomp := AlgHom.congr_fun (cobarFace_comp k n p hq) f
  simp only [AlgHom.comp_apply] at hcomp
  rw [hcomp, ← add_smul, Fin.val_succ, Fin.val_castSucc]
  have hsign : (-1 : ℤ) ^ (q.snd.val + 1 + q.fst.val) +
      (-1 : ℤ) ^ (q.fst.val + q.snd.val) = 0 := by
    rw [show q.snd.val + 1 + q.fst.val = (q.fst.val + q.snd.val) + 1 by omega, pow_succ,
      mul_neg_one, neg_add_cancel]
  rw [hsign, zero_smul]

/-- Reindexing `CobarTerm k n a →ₐ[k] CobarTerm k n b` along an equality `a = b`. -/
def cobarCast {a b : ℕ} (h : a = b) : CobarTerm k n a →ₐ[k] CobarTerm k n b :=
  MvPolynomial.rename fun x => (Fin.cast h x.fst, x.snd)

/-- The cup product `⌣ : C^p(𝔾_a^n, k) →ₗ[k] C^q(𝔾_a^n, k) →ₗ[k] C^{p+q}(𝔾_a^n, k)`,
given by tensor concatenation of cochains. -/
def cobarCup (k : Type*) [CommRing k] (n p q : ℕ) :
    CobarTerm k n p →ₗ[k] CobarTerm k n q →ₗ[k] CobarTerm k n (p + q) where
  toFun f :=
    { toFun := fun g =>
        MvPolynomial.rename (fun x : Fin p × Fin n => (Fin.castAdd q x.fst, x.snd)) f *
          MvPolynomial.rename (fun x : Fin q × Fin n => (Fin.natAdd p x.fst, x.snd)) g
      map_add' := fun g₁ g₂ => by simp [map_add, mul_add]
      map_smul' := fun r g => by simp [map_smul] }
  map_add' f₁ f₂ := by
    refine LinearMap.ext fun g => ?_
    simp [map_add, add_mul]
  map_smul' r f := by
    refine LinearMap.ext fun g => ?_
    simp [map_smul]

private theorem cobarFace_cobarCup_left {p q : ℕ} (a : Fin (p + 1))
    (f : CobarTerm k n p) (g : CobarTerm k n q) :
    cobarFace k n (p + q) ⟨a.val, by omega⟩ (cobarCup k n p q f g) =
      cobarCast (Nat.add_right_comm p 1 q)
        (cobarCup k n (p + 1) q (cobarFace k n p a.castSucc f) g) := by
  simp only [cobarCup, cobarCast, LinearMap.coe_mk, AddHom.coe_mk, map_mul]
  congr 1
  · have h : (cobarFace k n (p + q) ⟨a.val, by omega⟩).comp
        (MvPolynomial.rename (fun x : Fin p × Fin n => (Fin.castAdd q x.fst, x.snd))) =
        ((MvPolynomial.rename (fun x : Fin (p + 1 + q) × Fin n =>
          (Fin.cast (Nat.add_right_comm p 1 q) x.fst, x.snd))).comp
          (MvPolynomial.rename (fun x : Fin (p + 1) × Fin n =>
            (Fin.castAdd q x.fst, x.snd)))).comp (cobarFace k n p a.castSucc) := by
      refine MvPolynomial.algHom_ext fun ⟨r, i⟩ => ?_
      simp only [AlgHom.comp_apply, MvPolynomial.rename_X, cobarFace_X, cobarFaceGen,
        Fin.val_castAdd, Fin.val_castSucc]
      by_cases h1 : a.val ≤ r.val
      · simp only [h1, ↓reduceIte, MvPolynomial.rename_X]
        congr 1
      · by_cases h2 : a.val = r.val + 1
        · simp only [h1, ↓reduceIte]
          simp only [h2, ↓reduceIte, map_add, MvPolynomial.rename_X]
          congr 1
        · simp only [h1, h2, ↓reduceIte, MvPolynomial.rename_X]
          congr 1
    exact AlgHom.congr_fun h f
  · have h : (cobarFace k n (p + q) ⟨a.val, by omega⟩).comp
        (MvPolynomial.rename (fun x : Fin q × Fin n => (Fin.natAdd p x.fst, x.snd))) =
        (MvPolynomial.rename (fun x : Fin (p + 1 + q) × Fin n =>
          (Fin.cast (Nat.add_right_comm p 1 q) x.fst, x.snd))).comp
          (MvPolynomial.rename (fun x : Fin q × Fin n => (Fin.natAdd (p + 1) x.fst, x.snd))) := by
      refine MvPolynomial.algHom_ext fun ⟨r, i⟩ => ?_
      have hle : a.val ≤ (Fin.natAdd p r).val := by simp; omega
      simp only [AlgHom.comp_apply, MvPolynomial.rename_X, cobarFace_X, cobarFaceGen, hle,
        ↓reduceIte]
      congr 1; exact Prod.ext (Fin.ext (by simp; omega)) rfl
    exact AlgHom.congr_fun h g

private theorem cobarFace_cobarCup_right {p q : ℕ} (b : Fin (q + 1))
    (f : CobarTerm k n p) (g : CobarTerm k n q) :
    cobarFace k n (p + q) ⟨p + 1 + b.val, by omega⟩ (cobarCup k n p q f g) =
      cobarCup k n p (q + 1) f (cobarFace k n q b.succ g) := by
  simp only [cobarCup, LinearMap.coe_mk, AddHom.coe_mk, map_mul]
  congr 1
  · have h : (cobarFace k n (p + q) ⟨p + 1 + b.val, by omega⟩).comp
        (MvPolynomial.rename (fun x : Fin p × Fin n => (Fin.castAdd q x.fst, x.snd))) =
        MvPolynomial.rename (fun x : Fin p × Fin n => (Fin.castAdd (q + 1) x.fst, x.snd)) := by
      refine MvPolynomial.algHom_ext fun ⟨r, i⟩ => ?_
      have h1 : ¬ (p + 1 + b.val ≤ (Fin.castAdd q r).val) := by simp; omega
      have h2 : ¬ (p + 1 + b.val = (Fin.castAdd q r).val + 1) := by simp; omega
      simp only [AlgHom.comp_apply, MvPolynomial.rename_X, cobarFace_X, cobarFaceGen, h1, h2,
        ↓reduceIte]
      congr 1
    exact AlgHom.congr_fun h f
  · have h : (cobarFace k n (p + q) ⟨p + 1 + b.val, by omega⟩).comp
        (MvPolynomial.rename (fun x : Fin q × Fin n => (Fin.natAdd p x.fst, x.snd))) =
        (MvPolynomial.rename (fun x : Fin (q + 1) × Fin n =>
          (Fin.natAdd p x.fst, x.snd))).comp (cobarFace k n q b.succ) := by
      refine MvPolynomial.algHom_ext fun ⟨r, i⟩ => ?_
      simp only [AlgHom.comp_apply, MvPolynomial.rename_X, cobarFace_X, cobarFaceGen,
        Fin.val_natAdd, Fin.val_succ]
      by_cases h1 : b.val + 1 ≤ r.val
      · have h1' : p + 1 + b.val ≤ p + r.val := by omega
        simp only [h1, h1', ↓reduceIte, MvPolynomial.rename_X]
        congr 1
      · have h1' : ¬ (p + 1 + b.val ≤ p + r.val) := by omega
        by_cases h2 : b.val + 1 = r.val + 1
        · have h2' : p + 1 + b.val = p + r.val + 1 := by omega
          simp only [h1, h1', ↓reduceIte]
          simp only [h2, h2', ↓reduceIte, map_add, MvPolynomial.rename_X]
          congr 1
        · have h2' : ¬ (p + 1 + b.val = p + r.val + 1) := by omega
          simp only [h1, h1', h2, h2', ↓reduceIte, MvPolynomial.rename_X]
          congr 1
    exact AlgHom.congr_fun h g

private theorem cobarCup_face_last_eq_zero {p q : ℕ}
    (f : CobarTerm k n p) (g : CobarTerm k n q) :
    cobarCast (Nat.add_right_comm p 1 q)
        (cobarCup k n (p + 1) q (cobarFace k n p (Fin.last (p + 1)) f) g) =
      cobarCup k n p (q + 1) f (cobarFace k n q 0 g) := by
  simp only [cobarCup, cobarCast, LinearMap.coe_mk, AddHom.coe_mk, map_mul]
  congr 1
  · have h : ((MvPolynomial.rename (fun x : Fin (p + 1 + q) × Fin n =>
        (Fin.cast (Nat.add_right_comm p 1 q) x.fst, x.snd))).comp
        (MvPolynomial.rename (fun x : Fin (p + 1) × Fin n =>
          (Fin.castAdd q x.fst, x.snd)))).comp (cobarFace k n p (Fin.last (p + 1))) =
        MvPolynomial.rename (fun x : Fin p × Fin n => (Fin.castAdd (q + 1) x.fst, x.snd)) := by
      refine MvPolynomial.algHom_ext fun ⟨r, i⟩ => ?_
      have h1 : ¬ ((Fin.last (p + 1)).val ≤ r.val) := by simp
      have h2 : ¬ ((Fin.last (p + 1)).val = r.val + 1) := by simp; omega
      simp only [AlgHom.comp_apply, cobarFace_X, cobarFaceGen, h1, h2, ↓reduceIte,
        MvPolynomial.rename_X]
      congr 1
    exact AlgHom.congr_fun h f
  · have h : (MvPolynomial.rename (fun x : Fin (p + 1 + q) × Fin n =>
        (Fin.cast (Nat.add_right_comm p 1 q) x.fst, x.snd))).comp
        (MvPolynomial.rename (fun x : Fin q × Fin n => (Fin.natAdd (p + 1) x.fst, x.snd))) =
        (MvPolynomial.rename (fun x : Fin (q + 1) × Fin n =>
          (Fin.natAdd p x.fst, x.snd))).comp (cobarFace k n q 0) := by
      refine MvPolynomial.algHom_ext fun ⟨r, i⟩ => ?_
      have h1 : (0 : Fin (q + 2)).val ≤ r.val := Nat.zero_le _
      simp only [AlgHom.comp_apply, cobarFace_X, cobarFaceGen, h1, ↓reduceIte,
        MvPolynomial.rename_X]
      congr 1; exact Prod.ext (Fin.ext (by simp; omega)) rfl
    exact AlgHom.congr_fun h g

/-- Graded Leibniz rule for the cobar differential and cup product:
`d^{p+q}(f ⌣ g) = (d^p f) ⌣ g + (-1)^p (f ⌣ d^q g)`. -/
theorem cobarCup_leibniz (k : Type*) [CommRing k] (n p q : ℕ)
    (f : CobarTerm k n p) (g : CobarTerm k n q) :
    dCobar k n (p + q) (cobarCup k n p q f g) =
      cobarCast (Nat.add_right_comm p 1 q) (cobarCup k n (p + 1) q (dCobar k n p f) g) +
        ((-1 : ℤ) ^ p) • cobarCup k n p (q + 1) f (dCobar k n q g) := by
  rw [dCobar_apply, dCobar_apply, dCobar_apply]
  simp only [map_sum, LinearMap.sum_apply, map_zsmul, LinearMap.smul_apply, Finset.smul_sum,
    smul_smul, ← pow_add]
  let L : Finset (Fin (p + q + 2)) := Finset.univ.filter fun m => m.val ≤ p
  let R : Finset (Fin (p + q + 2)) := Finset.univ.filter fun m => p < m.val
  have hdisj : Disjoint L R := by
    rw [Finset.disjoint_filter]; intro m _ h1 h2; omega
  have huniv : (Finset.univ : Finset (Fin (p + q + 2))) = L ∪ R := by
    ext m
    simp only [L, R, Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
    omega
  rw [huniv, Finset.sum_union hdisj]
  have hL : ∑ m ∈ L, ((-1 : ℤ) ^ m.val) • cobarFace k n (p + q) m (cobarCup k n p q f g) =
      ∑ a : Fin (p + 1), ((-1 : ℤ) ^ a.val) •
        cobarCast (Nat.add_right_comm p 1 q)
          (cobarCup k n (p + 1) q (cobarFace k n p a.castSucc f) g) := by
    symm
    refine Finset.sum_bij (fun a _ => ⟨a.val, by omega⟩) ?_ ?_ ?_ ?_
    · intro a _; simp only [L, Finset.mem_filter, Finset.mem_univ, true_and]; omega
    · intro a₁ _ a₂ _ h; exact Fin.ext (congrArg (fun x : Fin (p + q + 2) => x.val) h)
    · intro m hm
      simp only [L, Finset.mem_filter, Finset.mem_univ, true_and] at hm
      exact ⟨⟨m.val, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩
    · intro a _; rw [cobarFace_cobarCup_left a f g]
  have hR : ∑ m ∈ R, ((-1 : ℤ) ^ m.val) • cobarFace k n (p + q) m (cobarCup k n p q f g) =
      ∑ b : Fin (q + 1), ((-1 : ℤ) ^ (p + (b.val + 1))) •
        cobarCup k n p (q + 1) f (cobarFace k n q b.succ g) := by
    symm
    refine Finset.sum_bij (fun b _ => ⟨p + 1 + b.val, by omega⟩) ?_ ?_ ?_ ?_
    · intro b _; simp only [R, Finset.mem_filter, Finset.mem_univ, true_and]; omega
    · intro b₁ _ b₂ _ h
      exact Fin.ext (by
        have := congrArg (fun x : Fin (p + q + 2) => x.val) h
        dsimp at this; omega)
    · intro m hm
      simp only [R, Finset.mem_filter, Finset.mem_univ, true_and] at hm
      refine ⟨⟨m.val - (p + 1), by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩
    · intro b _
      rw [cobarFace_cobarCup_right b f g]
      congr 2; dsimp; omega
  rw [hL, hR]
  conv_rhs =>
    arg 1
    rw [Fin.sum_univ_castSucc]
  conv_rhs =>
    arg 2
    rw [Fin.sum_univ_succ]
  simp only [Fin.val_castSucc, Fin.val_last, Fin.val_zero, Fin.val_succ, add_zero]
  rw [cobarCup_face_last_eq_zero f g]
  have hcancel : ((-1 : ℤ) ^ (p + 1)) • cobarCup k n p (q + 1) f (cobarFace k n q 0 g) +
      ((-1 : ℤ) ^ p) • cobarCup k n p (q + 1) f (cobarFace k n q 0 g) = 0 := by
    rw [← add_smul, pow_succ, mul_neg_one, neg_add_cancel, zero_smul]
  calc
    (∑ a : Fin (p + 1), (-1 : ℤ) ^ a.val •
        cobarCast (Nat.add_right_comm p 1 q)
          (cobarCup k n (p + 1) q (cobarFace k n p a.castSucc f) g)) +
      ∑ b : Fin (q + 1), (-1 : ℤ) ^ (p + (b.val + 1)) •
        cobarCup k n p (q + 1) f (cobarFace k n q b.succ g)
      = (∑ a : Fin (p + 1), (-1 : ℤ) ^ a.val •
          cobarCast (Nat.add_right_comm p 1 q)
            (cobarCup k n (p + 1) q (cobarFace k n p a.castSucc f) g)) +
        (0 + ∑ b : Fin (q + 1), (-1 : ℤ) ^ (p + (b.val + 1)) •
          cobarCup k n p (q + 1) f (cobarFace k n q b.succ g)) := by rw [zero_add]
    _ = _ := by
      rw [← hcancel]
      abel

/-- Action of a permutation `σ : Equiv.Perm (Fin p)` on `CobarTerm k n p` by permuting the
`p` tensor slots. -/
def cobarPermAct (k : Type*) [CommRing k] {n p : ℕ} (σ : Equiv.Perm (Fin p)) :
    CobarTerm k n p →ₐ[k] CobarTerm k n p :=
  MvPolynomial.rename fun x => (σ x.fst, x.snd)

theorem cobarPermAct_one {p : ℕ} (F : CobarTerm k n p) :
    cobarPermAct k (1 : Equiv.Perm (Fin p)) F = F := by
  change MvPolynomial.rename (fun x : Fin p × Fin n => (x.fst, x.snd)) F = F
  have hid : (fun x : Fin p × Fin n => (x.fst, x.snd)) = id := funext fun ⟨_, _⟩ => rfl
  rw [hid, MvPolynomial.rename_id]
  rfl

theorem cobarPermAct_mul {p : ℕ} (σ τ : Equiv.Perm (Fin p)) (F : CobarTerm k n p) :
    cobarPermAct k (σ * τ) F = cobarPermAct k σ (cobarPermAct k τ F) := by
  unfold cobarPermAct
  rw [← AlgHom.comp_apply, MvPolynomial.rename_comp_rename]
  rfl

/-- A `(p, q)`-shuffle is a permutation `τ : Equiv.Perm (Fin (p + q))` that is strictly increasing
on the first `p` slots and on the last `q` slots. -/
def IsShuffle (p q : ℕ) (τ : Equiv.Perm (Fin (p + q))) : Prop :=
  (∀ i j : Fin p, i < j → τ (Fin.castAdd q i) < τ (Fin.castAdd q j)) ∧
  (∀ i j : Fin q, i < j → τ (Fin.natAdd p i) < τ (Fin.natAdd p j))

/-- The signed shuffle product `C^p(𝔾_a^n, k) →ₗ[k] C^q(𝔾_a^n, k) →ₗ[k] C^{p+q}(𝔾_a^n, k)`. -/
def cobarShuffle (k : Type*) [CommRing k] (n p q : ℕ) :
    CobarTerm k n p →ₗ[k] CobarTerm k n q →ₗ[k] CobarTerm k n (p + q) :=
  letI : DecidablePred (IsShuffle p q) := Classical.decPred _
  { toFun := fun f =>
      { toFun := fun g =>
          ∑ τ ∈ Finset.univ.filter (IsShuffle p q),
            (Equiv.Perm.sign τ : ℤ) • cobarPermAct k τ (cobarCup k n p q f g)
        map_add' := fun g₁ g₂ => by
          simp only [map_add, smul_add, Finset.sum_add_distrib]
        map_smul' := fun r g => by
          simp only [map_smul, RingHom.id_apply, Finset.smul_sum, smul_comm r] }
    map_add' := fun f₁ f₂ => by
      refine LinearMap.ext fun g => ?_
      simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, map_add, smul_add,
        Finset.sum_add_distrib]
    map_smul' := fun r f => by
      refine LinearMap.ext fun g => ?_
      simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, map_smul,
        RingHom.id_apply, Finset.smul_sum, smul_comm r] }

/-- A multilinear tensor of primitive generators `x_{f 0} ⊗ ... ⊗ x_{f (p-1)}`
in `C^p(𝔾_a^n, k)`. -/
def cobarPermMonomial (k : Type*) [CommRing k] {n p : ℕ} (f : Fin p → Fin n) :
    CobarTerm k n p :=
  ∏ r : Fin p, MvPolynomial.X (r, f r)

/-- Monomial exponent of `cobarPermMonomial k f`. -/
def cobarPermExp {p : ℕ} (f : Fin p → Fin n) : (Fin p × Fin n) →₀ ℕ :=
  ∑ r : Fin p, Finsupp.single (r, f r) 1

theorem cobarPermMonomial_eq_monomial {p : ℕ} (f : Fin p → Fin n) :
    cobarPermMonomial k f = MvPolynomial.monomial (cobarPermExp f) (1 : k) := by
  unfold cobarPermMonomial cobarPermExp
  have h : ∀ (s : Finset (Fin p)),
      ∏ r ∈ s, (MvPolynomial.X (r, f r) : CobarTerm k n p) =
        MvPolynomial.monomial (∑ r ∈ s, Finsupp.single (r, f r) 1) (1 : k) := by
    intro s
    classical
    induction s using Finset.induction with
    | empty => simp [MvPolynomial.monomial_zero']
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, MvPolynomial.X,
        MvPolynomial.monomial_mul_monomial, one_mul]
  exact h Finset.univ

theorem cobarPermAct_cobarPermMonomial {p : ℕ} (σ : Equiv.Perm (Fin p)) (f : Fin p → Fin n) :
    cobarPermAct k σ (cobarPermMonomial k f) = cobarPermMonomial k (f ∘ σ.symm) := by
  unfold cobarPermAct cobarPermMonomial
  rw [map_prod]
  simp only [MvPolynomial.rename_X]
  refine Fintype.prod_equiv σ _ _ fun r => ?_
  simp

private def skipMonomial (k : Type*) [CommRing k] {n p : ℕ}
    (f : Fin p → Fin n) (j : Fin (p + 1)) : CobarTerm k n (p + 1) :=
  ∏ r : Fin p, MvPolynomial.X (j.succAbove r, f r)

/-- Every tensor product of primitive coordinate functions `x_{f 0} ⊗ ... ⊗ x_{f (p-1)}`
is a cobar cocycle: `d^p(x_{f 0} ⊗ ... ⊗ x_{f (p-1)}) = 0`. -/
theorem dCobar_cobarPermMonomial {p : ℕ} (f : Fin p → Fin n) :
    dCobar k n p (cobarPermMonomial k f) = 0 := by
  rw [dCobar_apply]
  have hface0 : cobarFace k n p 0 (cobarPermMonomial k f) = skipMonomial k f 0 := by
    unfold cobarPermMonomial skipMonomial
    rw [map_prod]
    refine Finset.prod_congr rfl fun r _ => ?_
    simp [cobarFaceGen]
  have hfacelast : cobarFace k n p (Fin.last (p + 1)) (cobarPermMonomial k f) =
      skipMonomial k f (Fin.last p) := by
    unfold cobarPermMonomial skipMonomial
    rw [map_prod]
    refine Finset.prod_congr rfl fun r _ => ?_
    have h1 : ¬ (p < r.val) := by omega
    have h2 : ¬ (p = r.val) := by omega
    simp [cobarFaceGen, h1, h2]
  have hfacemid : ∀ j : Fin p,
      cobarFace k n p j.succ.castSucc (cobarPermMonomial k f) =
        skipMonomial k f j.castSucc + skipMonomial k f j.succ := by
    intro j
    unfold cobarPermMonomial
    rw [map_prod, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
    have hgen_j : cobarFace k n p j.succ.castSucc (MvPolynomial.X (j, f j)) =
        MvPolynomial.X (j.castSucc, f j) + MvPolynomial.X (j.succ, f j) := by
      simp [cobarFaceGen]
    rw [hgen_j, add_mul, add_comm (MvPolynomial.X (j.castSucc, f j) * _)]
    congr 1
    · unfold skipMonomial
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
      congr 1
      · have hja : j.castSucc.succAbove j = j.succ :=
          Fin.succAbove_of_le_castSucc j.castSucc j le_rfl
        rw [hja]
      · refine Finset.prod_congr rfl fun r hr => ?_
        have hrj : r ≠ j := (Finset.mem_erase.mp hr).1
        rcases lt_or_gt_of_ne hrj with hlt | hgt
        · have h1 : ¬ (j < r) := not_lt.mpr (le_of_lt hlt)
          have h2 : j.val ≠ r.val := fun h => hrj (Fin.ext h.symm)
          have hja : j.castSucc.succAbove r = r.castSucc :=
            Fin.succAbove_of_castSucc_lt j.castSucc r (Fin.castSucc_lt_castSucc_iff.mpr hlt)
          simp [cobarFaceGen, h1, h2, hja]
        · have hja : j.castSucc.succAbove r = r.succ :=
            Fin.succAbove_of_le_castSucc j.castSucc r
              (Fin.castSucc_le_castSucc_iff.mpr (le_of_lt hgt))
          simp [cobarFaceGen, hgt, hja]
    · unfold skipMonomial
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
      congr 1
      · have hja : j.succ.succAbove j = j.castSucc :=
          Fin.succAbove_of_castSucc_lt j.succ j Fin.castSucc_lt_succ
        rw [hja]
      · refine Finset.prod_congr rfl fun r hr => ?_
        have hrj : r ≠ j := (Finset.mem_erase.mp hr).1
        rcases lt_or_gt_of_ne hrj with hlt | hgt
        · have h1 : ¬ (j < r) := not_lt.mpr (le_of_lt hlt)
          have h2 : j.val ≠ r.val := fun h => hrj (Fin.ext h.symm)
          have hja : j.succ.succAbove r = r.castSucc :=
            Fin.succAbove_of_castSucc_lt j.succ r (lt_trans (Fin.castSucc_lt_castSucc_iff.mpr hlt)
              Fin.castSucc_lt_succ)
          simp [cobarFaceGen, h1, h2, hja]
        · have hja : j.succ.succAbove r = r.succ :=
            Fin.succAbove_of_le_castSucc j.succ r (by simp [Fin.le_iff_val_le_val]; omega)
          simp [cobarFaceGen, hgt, hja]
  -- Telescope the alternating sum over `Fin (p + 2)`.
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_succ]
  simp only [Fin.val_castSucc, Fin.val_last, Fin.val_zero, Fin.val_succ, pow_zero, one_smul,
    Fin.castSucc_zero]
  rw [hface0, hfacelast]
  simp_rw [hfacemid, smul_add, Finset.sum_add_distrib]
  have hleft : skipMonomial k f 0 +
      ∑ j : Fin p, ((-1 : ℤ) ^ (j.val + 1)) • skipMonomial k f j.succ =
      ∑ i : Fin (p + 1), ((-1 : ℤ) ^ i.val) • skipMonomial k f i := by
    rw [Fin.sum_univ_succ]
    simp
  have hright : (∑ j : Fin p, ((-1 : ℤ) ^ (j.val + 1)) • skipMonomial k f j.castSucc) +
      ((-1 : ℤ) ^ (p + 1)) • skipMonomial k f (Fin.last p) =
      ∑ i : Fin (p + 1), ((-1 : ℤ) ^ (i.val + 1)) • skipMonomial k f i := by
    rw [Fin.sum_univ_castSucc]
    simp
  have htel : (∑ i : Fin (p + 1), ((-1 : ℤ) ^ i.val) • skipMonomial k f i) +
      (∑ i : Fin (p + 1), ((-1 : ℤ) ^ (i.val + 1)) • skipMonomial k f i) = 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [← add_smul, pow_succ, mul_neg_one, add_neg_cancel, zero_smul]
  calc
    skipMonomial k f 0 +
      ((∑ j : Fin p, (-1 : ℤ) ^ (j.val + 1) • skipMonomial k f j.castSucc) +
        ∑ j : Fin p, (-1 : ℤ) ^ (j.val + 1) • skipMonomial k f j.succ) +
      (-1 : ℤ) ^ (p + 1) • skipMonomial k f (Fin.last p)
      = (skipMonomial k f 0 +
          ∑ j : Fin p, (-1 : ℤ) ^ (j.val + 1) • skipMonomial k f j.succ) +
        ((∑ j : Fin p, (-1 : ℤ) ^ (j.val + 1) • skipMonomial k f j.castSucc) +
          (-1 : ℤ) ^ (p + 1) • skipMonomial k f (Fin.last p)) := by abel
    _ = 0 := by rw [hleft, hright, htel]

/-- The antisymmetrized cobar basis element associated to a `p`-subset `s : FinSubset n p`:
`∑_{σ ∈ S_p} sign(σ) • (x_{i_{σ(0)}} ⊗ ... ⊗ x_{i_{σ(p-1)}})`. -/
def cobarAntisymBasis (k : Type*) [CommRing k] {n p : ℕ} (s : FinSubset n p) :
    CobarTerm k n p :=
  ∑ σ : Equiv.Perm (Fin p),
    (Equiv.Perm.sign σ : ℤ) •
      cobarPermMonomial k (fun r => s.val.orderEmbOfFin s.property (σ r))

/-- The antisymmetrization map `ExtTerm k n p →ₗ[k] CobarTerm k n p` sending
`e_{i_0} ∧ ... ∧ e_{i_{p-1}} ↦ ∑_{σ ∈ S_p} sign(σ) • (x_{i_{σ(0)}} ⊗ ... ⊗ x_{i_{σ(p-1)}})`. -/
def cobarAntisymMap (k : Type*) [CommRing k] (n p : ℕ) :
    ExtTerm k n p →ₗ[k] CobarTerm k n p where
  toFun v := ∑ s : FinSubset n p, v s • cobarAntisymBasis k s
  map_add' v₁ v₂ := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' r v := by simp [mul_smul, Finset.smul_sum]

@[simp]
theorem cobarAntisymMap_single {p : ℕ} (s : FinSubset n p) (a : k) :
    cobarAntisymMap k n p (extSingle s a) = a • cobarAntisymBasis k s := by
  unfold cobarAntisymMap
  simp only [LinearMap.coe_mk, AddHom.coe_mk]
  rw [Finset.sum_eq_single s]
  · simp
  · intro t _ hts
    rw [extSingle_eq_of_ne hts, zero_smul]
  · intro hs
    exact absurd (Finset.mem_univ s) hs

/-- Every antisymmetrized tensor is a cobar cocycle: `d^p ∘ cobarAntisymMap = 0`. -/
theorem dCobar_comp_cobarAntisymMap (k : Type*) [CommRing k] (n p : ℕ) :
    (dCobar k n p).comp (cobarAntisymMap k n p) = 0 := by
  refine LinearMap.ext fun v => ?_
  simp only [LinearMap.comp_apply, LinearMap.zero_apply, cobarAntisymMap, LinearMap.coe_mk,
    AddHom.coe_mk, map_sum, map_smul, cobarAntisymBasis, map_zsmul, dCobar_cobarPermMonomial,
    smul_zero, Finset.sum_const_zero]

/-- Explicit integral `k`-linear left inverse of `cobarAntisymMap`, extracting the coefficient
of the strictly increasing monomial `x_{i_0} ⊗ ... ⊗ x_{i_{p-1}}` for each `s : FinSubset n p`. -/
def cobarAntisymLeftInv (k : Type*) [CommRing k] (n p : ℕ) :
    CobarTerm k n p →ₗ[k] ExtTerm k n p where
  toFun F s := F.coeff (cobarPermExp (fun r => s.val.orderEmbOfFin s.property r))
  map_add' F₁ F₂ := by
    funext s; simp [AddMonoidAlgebra.coeff_add]
  map_smul' r F := by
    funext s; simp [AddMonoidAlgebra.coeff_smul]

private theorem cobarPermExp_inj {p : ℕ} {f g : Fin p → Fin n}
    (h : cobarPermExp f = cobarPermExp g) : f = g := by
  funext r
  have hr : cobarPermExp f (r, f r) = cobarPermExp g (r, f r) := congrArg (fun e => e (r, f r)) h
  have hval : ∀ (h' : Fin p → Fin n) (x : Fin p × Fin n),
      cobarPermExp h' x = if h' x.fst = x.snd then 1 else 0 := by
    intro h' ⟨r', i'⟩
    unfold cobarPermExp
    change (Finsupp.applyAddHom (r', i')) (∑ r : Fin p, Finsupp.single (r, h' r) 1) = _
    rw [map_sum, Finset.sum_eq_single r']
    · simp [Finsupp.single_apply, Prod.ext_iff, eq_comm]
    · intro r'' _ hne
      simp [Prod.ext_iff, hne.symm]
    · intro hr'
      exact absurd (Finset.mem_univ r') hr'
  rw [hval f (r, f r), hval g (r, f r)] at hr
  simp only [↓reduceIte] at hr
  by_contra hne
  have hne' : g r ≠ f r := Ne.symm hne
  simp [hne'] at hr

/-- `cobarAntisymLeftInv` is a strict left inverse to `cobarAntisymMap` over any commutative
ring `k`. -/
theorem cobarAntisymLeftInv_comp (k : Type*) [CommRing k] (n p : ℕ) :
    (cobarAntisymLeftInv k n p).comp (cobarAntisymMap k n p) = LinearMap.id := by
  refine LinearMap.ext fun v => funext fun s => ?_
  simp only [LinearMap.comp_apply, LinearMap.id_apply, cobarAntisymLeftInv, cobarAntisymMap,
    LinearMap.coe_mk, AddHom.coe_mk, cobarAntisymBasis]
  have hcoeff : ∀ (F : CobarTerm k n p),
      F.coeff (cobarPermExp fun r => s.val.orderEmbOfFin s.property r) =
        MvPolynomial.lcoeff k (cobarPermExp fun r => s.val.orderEmbOfFin s.property r) F :=
    fun _ => rfl
  rw [hcoeff, map_sum]
  rw [Finset.sum_eq_single s]
  · rw [map_smul, map_sum, Finset.sum_eq_single (1 : Equiv.Perm (Fin p))]
    · rw [map_zsmul, Equiv.Perm.sign_one, Units.val_one, one_smul]
      change v s • (cobarPermMonomial k (fun r => s.val.orderEmbOfFin s.property r)).coeff
        (cobarPermExp fun r => s.val.orderEmbOfFin s.property r) = v s
      rw [cobarPermMonomial_eq_monomial, MvPolynomial.coeff_monomial]
      simp
    · intro σ _ hσ
      rw [map_zsmul]
      change (Equiv.Perm.sign σ : ℤ) •
        (cobarPermMonomial k (fun r => s.val.orderEmbOfFin s.property (σ r))).coeff
          (cobarPermExp fun r => s.val.orderEmbOfFin s.property r) = 0
      rw [cobarPermMonomial_eq_monomial, MvPolynomial.coeff_monomial]
      have hne : cobarPermExp (fun r => s.val.orderEmbOfFin s.property (σ r)) ≠
          cobarPermExp (fun r => s.val.orderEmbOfFin s.property r) := by
        intro heq
        apply hσ
        have hf := cobarPermExp_inj heq
        exact Equiv.Perm.ext fun r =>
          (s.val.orderEmbOfFin s.property).injective (congrFun hf r)
      simp [hne]
    · intro h1
      exact absurd (Finset.mem_univ _) h1
  · intro t _ hts
    rw [map_smul, map_sum]
    have hzero : ∑ σ : Equiv.Perm (Fin p),
        MvPolynomial.lcoeff k (cobarPermExp fun r => s.val.orderEmbOfFin s.property r)
          ((Equiv.Perm.sign σ : ℤ) •
            cobarPermMonomial k (fun r => t.val.orderEmbOfFin t.property (σ r))) = 0 := by
      refine Finset.sum_eq_zero fun σ _ => ?_
      rw [map_zsmul]
      change (Equiv.Perm.sign σ : ℤ) •
        (cobarPermMonomial k (fun r => t.val.orderEmbOfFin t.property (σ r))).coeff
          (cobarPermExp fun r => s.val.orderEmbOfFin s.property r) = 0
      rw [cobarPermMonomial_eq_monomial, MvPolynomial.coeff_monomial]
      have hne : cobarPermExp (fun r => t.val.orderEmbOfFin t.property (σ r)) ≠
          cobarPermExp (fun r => s.val.orderEmbOfFin s.property r) := by
        intro heq
        apply hts
        have hf := cobarPermExp_inj heq
        apply Subtype.ext
        ext x
        rw [← Finset.mem_coe, ← Finset.mem_coe, ← Finset.range_orderEmbOfFin t.val t.property,
          ← Finset.range_orderEmbOfFin s.val s.property]
        simp only [Set.mem_range]
        constructor
        · rintro ⟨r, rfl⟩
          exact ⟨σ.symm r, by have := congrFun hf (σ.symm r); simpa using this.symm⟩
        · rintro ⟨r, rfl⟩
          exact ⟨σ r, congrFun hf r⟩
      simp [hne]
    rw [hzero, smul_zero]
  · intro hs
    exact absurd (Finset.mem_univ s) hs

/-- The antisymmetrization map `ExtTerm k n p →ₗ[k] CobarTerm k n p` is injective over any
commutative ring `k`. -/
theorem cobarAntisymMap_injective (k : Type*) [CommRing k] (n p : ℕ) :
    Function.Injective (cobarAntisymMap k n p) :=
  Function.LeftInverse.injective (g := cobarAntisymLeftInv k n p) fun v => by
    simpa using LinearMap.congr_fun (cobarAntisymLeftInv_comp k n p) v

/-- Integral cancellation of a sign-weighted sum over `Equiv.Perm α` invariant under a
transposition `Equiv.swap u v` (`u ≠ v`), valid in any characteristic. -/
private theorem sum_perm_sign_eq_zero_of_swap_inv {α M : Type*} [Fintype α] [DecidableEq α]
    [AddCommGroup M] {u v : α} (huv : u ≠ v) (F : Equiv.Perm α → M)
    (hinv : ∀ σ : Equiv.Perm α, F (Equiv.swap u v * σ) = F σ) :
    ∑ σ : Equiv.Perm α, (Equiv.Perm.sign σ : ℤ) • F σ = 0 := by
  let A : Finset (Equiv.Perm α) := Finset.univ.filter fun σ => Equiv.Perm.sign σ = 1
  let B : Finset (Equiv.Perm α) := Finset.univ.filter fun σ => Equiv.Perm.sign σ = -1
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_filter]
    intro σ _ h1 h2
    rw [h1] at h2
    exact absurd h2 (by decide)
  have huniv : (Finset.univ : Finset (Equiv.Perm α)) = A ∪ B := by
    ext σ
    simp only [A, B, Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
    exact Int.units_eq_one_or (Equiv.Perm.sign σ)
  have hsumA : ∑ σ ∈ A, (Equiv.Perm.sign σ : ℤ) • F σ = ∑ σ ∈ A, F σ := by
    refine Finset.sum_congr rfl fun σ hσ => ?_
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hσ
    rw [hσ, Units.val_one, one_smul]
  have hsumB : ∑ σ ∈ B, (Equiv.Perm.sign σ : ℤ) • F σ = -(∑ σ ∈ A, F σ) := by
    rw [← Finset.sum_neg_distrib]
    symm
    refine Finset.sum_bij (fun σ _ => Equiv.swap u v * σ) ?_ ?_ ?_ ?_
    · intro σ hσ
      simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
      rw [map_mul, Equiv.Perm.sign_swap huv, hσ, mul_one]
    · intro σ₁ _ σ₂ _ h
      exact mul_left_cancel h
    · intro σ hσ
      simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at hσ
      refine ⟨Equiv.swap u v * σ, ?_, by rw [← mul_assoc, Equiv.swap_mul_self, one_mul]⟩
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [map_mul, Equiv.Perm.sign_swap huv, hσ, neg_mul_neg, one_mul]
    · intro σ hσ
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hσ
      rw [map_mul, Equiv.Perm.sign_swap huv, hσ, mul_one, Units.val_neg, Units.val_one,
        neg_one_smul, hinv σ]
  rw [huniv, Finset.sum_union hdisj, hsumA, hsumB, add_neg_cancel]

/-- Concatenate two functions on `Fin p` and `Fin q` into a function on `Fin (p + q)`. -/
private def finConcat {α : Type*} {p q : ℕ} (f : Fin p → α) (g : Fin q → α) : Fin (p + q) → α :=
  Fin.addCases f g

/-- Block-diagonal product of permutations in `Perm (Fin p) × Perm (Fin q) → Perm (Fin (p + q))`. -/
private def sumPerm {p q : ℕ} (σ₁ : Equiv.Perm (Fin p)) (σ₂ : Equiv.Perm (Fin q)) :
    Equiv.Perm (Fin (p + q)) :=
  finSumFinEquiv.symm.trans ((Equiv.sumCongr σ₁ σ₂).trans finSumFinEquiv)

private theorem sumPerm_castAdd {p q : ℕ} (σ₁ : Equiv.Perm (Fin p)) (σ₂ : Equiv.Perm (Fin q))
    (i : Fin p) :
    sumPerm σ₁ σ₂ (Fin.castAdd q i) = Fin.castAdd q (σ₁ i) := by
  simp [sumPerm, finSumFinEquiv_symm_apply_castAdd]

private theorem sumPerm_natAdd {p q : ℕ} (σ₁ : Equiv.Perm (Fin p)) (σ₂ : Equiv.Perm (Fin q))
    (j : Fin q) :
    sumPerm σ₁ σ₂ (Fin.natAdd p j) = Fin.natAdd p (σ₂ j) := by
  simp [sumPerm, finSumFinEquiv_symm_apply_natAdd]

private theorem sign_sumPerm {p q : ℕ} (σ₁ : Equiv.Perm (Fin p)) (σ₂ : Equiv.Perm (Fin q)) :
    Equiv.Perm.sign (sumPerm σ₁ σ₂) = Equiv.Perm.sign σ₁ * Equiv.Perm.sign σ₂ := by
  unfold sumPerm
  change Equiv.Perm.sign (Equiv.permCongr finSumFinEquiv (Equiv.Perm.sumCongr σ₁ σ₂)) = _
  rw [Equiv.Perm.sign_permCongr, Equiv.Perm.sign_sumCongr]

private theorem cobarCup_cobarPermMonomial {p q : ℕ} (f : Fin p → Fin n) (g : Fin q → Fin n) :
    cobarCup k n p q (cobarPermMonomial k f) (cobarPermMonomial k g) =
      cobarPermMonomial k (finConcat f g) := by
  simp only [cobarCup, LinearMap.coe_mk, AddHom.coe_mk, cobarPermMonomial, map_prod,
    MvPolynomial.rename_X]
  rw [Fin.prod_univ_add]
  congr 1
  · refine Finset.prod_congr rfl fun i _ => ?_
    simp [finConcat]
  · refine Finset.prod_congr rfl fun j _ => ?_
    simp [finConcat]

/-- Two strictly monotone maps `Fin m → Fin N` with the same image are equal. -/
private theorem strictMono_eq_of_same_image {m N : ℕ} (f g : Fin m → Fin N)
    (hf : StrictMono f) (hg : StrictMono g)
    (hfg : ∀ a, ∃ b, f a = g b) (hgf : ∀ a, ∃ b, g a = f b) : f = g := by
  have hs : (Finset.univ.image f) = (Finset.univ.image g) := by
    ext y; simp only [Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨fun ⟨a, ha⟩ => by obtain ⟨b, hb⟩ := hfg a; exact ⟨b, hb.symm.trans ha⟩,
      fun ⟨a, ha⟩ => by obtain ⟨b, hb⟩ := hgf a; exact ⟨b, hb.symm.trans ha⟩⟩
  have hcard : (Finset.univ.image f).card = m := by
    rw [Finset.card_image_of_injective _ hf.injective, Finset.card_fin]
  have hef : f = (Finset.univ.image f).orderEmbOfFin hcard :=
    Finset.orderEmbOfFin_unique hcard
      (fun a => Finset.mem_image_of_mem f (Finset.mem_univ a)) hf
  have heg : g = (Finset.univ.image f).orderEmbOfFin hcard :=
    Finset.orderEmbOfFin_unique hcard
      (fun a => by rw [hs]; exact Finset.mem_image_of_mem g (Finset.mem_univ a)) hg
  exact hef.trans heg.symm

/-- Unique factorization of every permutation in `Perm (Fin (p + q))` as
`sumPerm σ₁ σ₂ * τ⁻¹` with `τ` a `(p, q)`-shuffle. -/
private theorem sum_shuffle_prod_perm {M : Type*} [AddCommGroup M] (p q : ℕ)
    (F : Equiv.Perm (Fin (p + q)) → M) :
    letI : DecidablePred (IsShuffle p q) := Classical.decPred _
    ∑ τ ∈ Finset.univ.filter (IsShuffle p q),
      ∑ σ₁ : Equiv.Perm (Fin p), ∑ σ₂ : Equiv.Perm (Fin q),
        F (sumPerm σ₁ σ₂ * τ⁻¹) =
      ∑ π : Equiv.Perm (Fin (p + q)), F π := by
  classical
  -- Bijection between `{(τ, σ₁, σ₂) | IsShuffle p q τ}` and `Perm (Fin (p + q))`
  let S := (Finset.univ.filter (IsShuffle p q)) ×ˢ
    ((Finset.univ : Finset (Equiv.Perm (Fin p))) ×ˢ
      (Finset.univ : Finset (Equiv.Perm (Fin q))))
  have hLHS : ∑ τ ∈ Finset.univ.filter (IsShuffle p q),
      ∑ σ₁ : Equiv.Perm (Fin p), ∑ σ₂ : Equiv.Perm (Fin q),
        F (sumPerm σ₁ σ₂ * τ⁻¹) =
      ∑ x ∈ S, F (sumPerm x.snd.fst x.snd.snd * x.fst⁻¹) := by
    simp only [S, Finset.sum_product]
  rw [hLHS]
  refine Finset.sum_bij (fun x _ => sumPerm x.snd.fst x.snd.snd * x.fst⁻¹) ?_ ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro ⟨τ₁, σ₁, ρ₁⟩ hx₁ ⟨τ₂, σ₂, ρ₂⟩ hx₂ heq
    simp only [S, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and, and_true]
      at hx₁ hx₂
    -- First show `τ₁` and `τ₂` have the same image on `castAdd q` and `natAdd p`
    have hinv : τ₁ * (sumPerm σ₁ ρ₁)⁻¹ = τ₂ * (sumPerm σ₂ ρ₂)⁻¹ := by
      have := congrArg Inv.inv heq
      simpa [mul_inv_rev] using this
    have himg_l : ∀ i : Fin p, ∃ i' : Fin p, τ₁ (Fin.castAdd q i) = τ₂ (Fin.castAdd q i') := by
      intro i
      have h1 := Equiv.Perm.congr_fun hinv (Fin.castAdd q (σ₁ i))
      simp only [Equiv.Perm.mul_apply] at h1
      have hs1 : (sumPerm σ₁ ρ₁)⁻¹ (Fin.castAdd q (σ₁ i)) = Fin.castAdd q i := by
        rw [Equiv.Perm.inv_eq_iff_eq, sumPerm_castAdd]
      have hs2 : (sumPerm σ₂ ρ₂)⁻¹ (Fin.castAdd q (σ₁ i)) = Fin.castAdd q (σ₂⁻¹ (σ₁ i)) := by
        rw [Equiv.Perm.inv_eq_iff_eq, sumPerm_castAdd]; simp
      rw [hs1, hs2] at h1
      exact ⟨σ₂⁻¹ (σ₁ i), h1⟩
    have himg_r : ∀ j : Fin q, ∃ j' : Fin q, τ₁ (Fin.natAdd p j) = τ₂ (Fin.natAdd p j') := by
      intro j
      have h1 := Equiv.Perm.congr_fun hinv (Fin.natAdd p (ρ₁ j))
      simp only [Equiv.Perm.mul_apply] at h1
      have hs1 : (sumPerm σ₁ ρ₁)⁻¹ (Fin.natAdd p (ρ₁ j)) = Fin.natAdd p j := by
        rw [Equiv.Perm.inv_eq_iff_eq, sumPerm_natAdd]
      have hs2 : (sumPerm σ₂ ρ₂)⁻¹ (Fin.natAdd p (ρ₁ j)) = Fin.natAdd p (ρ₂⁻¹ (ρ₁ j)) := by
        rw [Equiv.Perm.inv_eq_iff_eq, sumPerm_natAdd]; simp
      rw [hs1, hs2] at h1
      exact ⟨ρ₂⁻¹ (ρ₁ j), h1⟩
    have himg_l' : ∀ i : Fin p, ∃ i' : Fin p, τ₂ (Fin.castAdd q i) = τ₁ (Fin.castAdd q i') := by
      intro i
      have h1 := Equiv.Perm.congr_fun hinv.symm (Fin.castAdd q (σ₂ i))
      simp only [Equiv.Perm.mul_apply] at h1
      have hs2 : (sumPerm σ₂ ρ₂)⁻¹ (Fin.castAdd q (σ₂ i)) = Fin.castAdd q i := by
        rw [Equiv.Perm.inv_eq_iff_eq, sumPerm_castAdd]
      have hs1 : (sumPerm σ₁ ρ₁)⁻¹ (Fin.castAdd q (σ₂ i)) = Fin.castAdd q (σ₁⁻¹ (σ₂ i)) := by
        rw [Equiv.Perm.inv_eq_iff_eq, sumPerm_castAdd]; simp
      rw [hs1, hs2] at h1
      exact ⟨σ₁⁻¹ (σ₂ i), h1⟩
    have himg_r' : ∀ j : Fin q, ∃ j' : Fin q, τ₂ (Fin.natAdd p j) = τ₁ (Fin.natAdd p j') := by
      intro j
      have h1 := Equiv.Perm.congr_fun hinv.symm (Fin.natAdd p (ρ₂ j))
      simp only [Equiv.Perm.mul_apply] at h1
      have hs2 : (sumPerm σ₂ ρ₂)⁻¹ (Fin.natAdd p (ρ₂ j)) = Fin.natAdd p j := by
        rw [Equiv.Perm.inv_eq_iff_eq, sumPerm_natAdd]
      have hs1 : (sumPerm σ₁ ρ₁)⁻¹ (Fin.natAdd p (ρ₂ j)) = Fin.natAdd p (ρ₁⁻¹ (ρ₂ j)) := by
        rw [Equiv.Perm.inv_eq_iff_eq, sumPerm_natAdd]; simp
      rw [hs1, hs2] at h1
      exact ⟨ρ₁⁻¹ (ρ₂ j), h1⟩
    have hτ_l := strictMono_eq_of_same_image
      (fun i => τ₁ (Fin.castAdd q i)) (fun i => τ₂ (Fin.castAdd q i))
      hx₁.1 hx₂.1 himg_l himg_l'
    have hτ_r := strictMono_eq_of_same_image
      (fun j => τ₁ (Fin.natAdd p j)) (fun j => τ₂ (Fin.natAdd p j))
      hx₁.2 hx₂.2 himg_r himg_r'
    have hτ : τ₁ = τ₂ := Equiv.Perm.ext fun x =>
      Fin.addCases (fun i => congrFun hτ_l i) (fun j => congrFun hτ_r j) x
    subst hτ
    have hsp : sumPerm σ₁ ρ₁ = sumPerm σ₂ ρ₂ := mul_right_cancel heq
    have hσ : σ₁ = σ₂ := Equiv.Perm.ext fun i => by
      have h1 := Equiv.Perm.congr_fun hsp (Fin.castAdd q i)
      rw [sumPerm_castAdd, sumPerm_castAdd] at h1
      exact Fin.castAdd_injective _ _ h1
    have hρ : ρ₁ = ρ₂ := Equiv.Perm.ext fun j => by
      have h1 := Equiv.Perm.congr_fun hsp (Fin.natAdd p j)
      rw [sumPerm_natAdd, sumPerm_natAdd] at h1
      exact Fin.natAdd_injective _ _ h1
    exact Prod.ext rfl (Prod.ext hσ hρ)
  · intro π _
    let A : Finset (Fin (p + q)) := Finset.univ.image fun i : Fin p => π⁻¹ (Fin.castAdd q i)
    let B : Finset (Fin (p + q)) := Finset.univ.image fun j : Fin q => π⁻¹ (Fin.natAdd p j)
    have hA_card : A.card = p := by
      dsimp only [A]
      rw [Finset.card_image_of_injective _
        (fun i₁ i₂ h => Fin.castAdd_injective p q (π⁻¹.injective h)), Finset.card_fin]
    have hB_card : B.card = q := by
      dsimp only [B]
      rw [Finset.card_image_of_injective _
        (fun j₁ j₂ h => Fin.natAdd_injective q p (π⁻¹.injective h)), Finset.card_fin]
    have hAB_disj : Disjoint A B := by
      rw [Finset.disjoint_left]
      intro x hxA hxB
      simp only [A, B, Finset.mem_image, Finset.mem_univ, true_and] at hxA hxB
      rcases hxA with ⟨i, rfl⟩
      rcases hxB with ⟨j, hj⟩
      have := π⁻¹.injective hj
      have hval := congrArg Fin.val this
      simp at hval
      omega
    let eA : Fin p ↪o Fin (p + q) := A.orderEmbOfFin hA_card
    let eB : Fin q ↪o Fin (p + q) := B.orderEmbOfFin hB_card
    let τFun : Fin (p + q) → Fin (p + q) := Fin.addCases eA eB
    have hτInj : Function.Injective τFun := by
      intro x y hxy
      refine Fin.addCases (motive := fun x => τFun x = τFun y → x = y)
        (fun i => Fin.addCases (motive := fun y => τFun (Fin.castAdd q i) = τFun y → _)
          (fun i' h => by
            simp only [τFun, Fin.addCases_left] at h
            exact congrArg (Fin.castAdd q) (eA.injective h))
          (fun j' h => by
            simp only [τFun, Fin.addCases_left, Fin.addCases_right] at h
            have h1 : eA i ∈ A := Finset.orderEmbOfFin_mem A hA_card i
            have h2 : eB j' ∈ B := Finset.orderEmbOfFin_mem B hB_card j'
            exact absurd (h ▸ h1) (Finset.disjoint_right.mp hAB_disj h2)) y)
        (fun j => Fin.addCases (motive := fun y => τFun (Fin.natAdd p j) = τFun y → _)
          (fun i' h => by
            simp only [τFun, Fin.addCases_left, Fin.addCases_right] at h
            have h1 : eA i' ∈ A := Finset.orderEmbOfFin_mem A hA_card i'
            have h2 : eB j ∈ B := Finset.orderEmbOfFin_mem B hB_card j
            exact absurd (h.symm ▸ h1) (Finset.disjoint_right.mp hAB_disj h2))
          (fun j' h => by
            simp only [τFun, Fin.addCases_right] at h
            exact congrArg (Fin.natAdd p) (eB.injective h)) y) x hxy
    let τ : Equiv.Perm (Fin (p + q)) :=
      Equiv.ofBijective τFun (Finite.injective_iff_bijective.mp hτInj)
    have hτ_left : ∀ i : Fin p, τ (Fin.castAdd q i) = eA i := fun i => by
      simp [τ, τFun]
    have hτ_right : ∀ j : Fin q, τ (Fin.natAdd p j) = eB j := fun j => by
      simp [τ, τFun]
    have hτ_shuf : IsShuffle p q τ := by
      constructor
      · intro i j hij
        rw [hτ_left, hτ_left]
        exact eA.lt_iff_lt.mpr hij
      · intro i j hij
        rw [hτ_right, hτ_right]
        exact eB.lt_iff_lt.mpr hij
    have hπτ_l : ∀ i : Fin p, (π (τ (Fin.castAdd q i))).val < p := by
      intro i
      have hmem : τ (Fin.castAdd q i) ∈ A := by
        rw [hτ_left]; exact Finset.orderEmbOfFin_mem A hA_card i
      simp only [A, Finset.mem_image, Finset.mem_univ, true_and] at hmem
      rcases hmem with ⟨i', hi'⟩
      rw [← hi']
      simp
    have hπτ_r : ∀ j : Fin q, p ≤ (π (τ (Fin.natAdd p j))).val := by
      intro j
      have hmem : τ (Fin.natAdd p j) ∈ B := by
        rw [hτ_right]; exact Finset.orderEmbOfFin_mem B hB_card j
      simp only [B, Finset.mem_image, Finset.mem_univ, true_and] at hmem
      rcases hmem with ⟨j', hj'⟩
      rw [← hj']
      simp
    let σ₁Fun : Fin p → Fin p := fun i => ⟨(π (τ (Fin.castAdd q i))).val, hπτ_l i⟩
    let σ₂Fun : Fin q → Fin q := fun j => ⟨(π (τ (Fin.natAdd p j))).val - p, by
      have := (π (τ (Fin.natAdd p j))).isLt; have := hπτ_r j; omega⟩
    have hσ₁Inj : Function.Injective σ₁Fun := by
      intro i₁ i₂ h
      have hv : (σ₁Fun i₁).val = (σ₁Fun i₂).val := congrArg Fin.val h
      dsimp [σ₁Fun] at hv
      exact Fin.castAdd_injective _ _ (τ.injective (π.injective (Fin.ext hv)))
    have hσ₂Inj : Function.Injective σ₂Fun := by
      intro j₁ j₂ h
      have hv := congrArg Fin.val h
      dsimp [σ₂Fun] at hv
      have h1 := hπτ_r j₁; have h2 := hπτ_r j₂
      have heq : (π (τ (Fin.natAdd p j₁))).val = (π (τ (Fin.natAdd p j₂))).val := by omega
      exact Fin.natAdd_injective _ _ (τ.injective (π.injective (Fin.ext heq)))
    let σ₁ : Equiv.Perm (Fin p) :=
      Equiv.ofBijective σ₁Fun (Finite.injective_iff_bijective.mp hσ₁Inj)
    let σ₂ : Equiv.Perm (Fin q) :=
      Equiv.ofBijective σ₂Fun (Finite.injective_iff_bijective.mp hσ₂Inj)
    refine ⟨(τ, σ₁, σ₂), ?_, ?_⟩
    · simp [S, hτ_shuf]
    · apply Equiv.Perm.ext
      intro x
      have hx : ∀ y : Fin (p + q), sumPerm σ₁ σ₂ y = π (τ y) := by
        intro y
        refine Fin.addCases (fun i => ?_) (fun j => ?_) y
        · rw [sumPerm_castAdd]
          exact Fin.ext rfl
        · rw [sumPerm_natAdd]
          apply Fin.ext
          have := hπτ_r j
          simp [σ₂, σ₂Fun]
          omega
      have := hx (τ⁻¹ x)
      simpa using this
  · intro _ _; rfl

/-- Explicit formula for `v.orderEmbOfFin` when `v = insert i u` with `i ∉ u`, placing `i` at
index `k0 = posIn i u`. -/
private theorem orderEmbOfFin_insert_eq {N M : ℕ} {u v : Finset (Fin n)} {i : Fin n}
    (hi : i ∉ u) (hv : v = insert i u) (hu : u.card = N) (hM : M = N + 1)
    (hcard : v.card = M) (k0 : Fin M) (hk0 : k0.val = posIn i u) :
    (fun z : Fin M =>
      if hz : z.val < k0.val then
        u.orderEmbOfFin hu ⟨z.val, lt_of_lt_of_le hz (Nat.le_of_lt_succ (hM ▸ k0.isLt))⟩
      else if hz' : z.val = k0.val then i
      else u.orderEmbOfFin hu ⟨z.val - 1, by have := z.isLt; omega⟩) =
      (v.orderEmbOfFin hcard : Fin M → Fin n) := by
  let eU := u.orderEmbOfFin hu
  have heIns_lt_i : ∀ (y : Fin N), y.val < k0.val ↔ eU y < i := by
    intro y
    have hcard_lt : (u.filter (· < i)).card = k0.val := hk0.symm
    have himg : (Finset.univ.filter (fun z : Fin N => eU z < i)).card = k0.val := by
      rw [← hcard_lt]
      refine Finset.card_bij (fun z _ => eU z) ?_ ?_ ?_
      · intro z hz
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
        exact ⟨Finset.orderEmbOfFin_mem _ hu z, hz⟩
      · intro z₁ _ z₂ _ h; exact eU.injective h
      · intro x hx
        simp only [Finset.mem_filter] at hx
        have hx_ran : x ∈ Set.range eU := by
          rw [Finset.range_orderEmbOfFin]; exact hx.1
        rcases hx_ran with ⟨z, rfl⟩
        exact ⟨z, by simp [hx.2], rfl⟩
    constructor
    · intro hlt
      by_contra hge
      push Not at hge
      have hsub : Finset.univ.filter (fun z : Fin N => eU z < i) ⊆
          Finset.univ.filter (fun z : Fin N => z.val < y.val) := by
        intro z hz
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
        exact eU.lt_iff_lt.mp (lt_of_lt_of_le hz hge)
      have hle := Finset.card_le_card hsub
      have hcard_y : (Finset.univ.filter (fun z : Fin N => z.val < y.val)).card = y.val := by
        have : (Finset.univ.filter (fun z : Fin N => z.val < y.val)) =
            (Finset.range y.val).attach.map
              ⟨fun a => ⟨a.val, lt_trans (Finset.mem_range.mp a.property) y.isLt⟩,
                fun a b h => Subtype.ext (congrArg Fin.val h)⟩ := by
          ext z
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
            Finset.mem_attach, Subtype.exists, Finset.mem_range]
          exact ⟨fun h => ⟨z.val, h, Fin.ext rfl⟩, fun ⟨a, ha, heq⟩ => by cases heq; exact ha⟩
        rw [this, Finset.card_map, Finset.card_attach, Finset.card_range]
      rw [himg, hcard_y] at hle
      omega
    · intro hlt
      by_contra hge
      push Not at hge
      have hsub : Finset.univ.filter (fun z : Fin N => z.val ≤ y.val) ⊆
          Finset.univ.filter (fun z : Fin N => eU z < i) := by
        intro z hz
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
        exact lt_of_le_of_lt (eU.le_iff_le.mpr hz) hlt
      have hle := Finset.card_le_card hsub
      have hcard_y : (Finset.univ.filter (fun z : Fin N => z.val ≤ y.val)).card =
          y.val + 1 := by
        have : (Finset.univ.filter (fun z : Fin N => z.val ≤ y.val)) =
            (Finset.range (y.val + 1)).attach.map
              ⟨fun a => ⟨a.val, by have := Finset.mem_range.mp a.property; omega⟩,
                fun a b h => Subtype.ext (congrArg Fin.val h)⟩ := by
          ext z
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
            Finset.mem_attach, Subtype.exists, Finset.mem_range]
          exact ⟨fun h => ⟨z.val, by omega, Fin.ext rfl⟩,
            fun ⟨a, ha, heq⟩ => by
              have hval : a = z.val := congrArg Fin.val heq
              omega⟩
        rw [this, Finset.card_map, Finset.card_attach, Finset.card_range]
      rw [himg, hcard_y] at hle
      omega
  have hmono : StrictMono (fun z : Fin M =>
      if hz : z.val < k0.val then eU ⟨z.val, by omega⟩
      else if hz' : z.val = k0.val then i
      else eU ⟨z.val - 1, by omega⟩) := by
    intro a b hab
    have hab' : a.val < b.val := hab
    dsimp only
    by_cases ha1 : a.val < k0.val
    · simp only [ha1, ↓reduceDIte]
      by_cases hb1 : b.val < k0.val
      · simp only [hb1, ↓reduceDIte]
        exact eU.strictMono hab'
      · by_cases hb2 : b.val = k0.val
        · simp only [hb2, ↓reduceDIte, lt_irrefl]
          exact (heIns_lt_i ⟨a.val, by omega⟩).mp ha1
        · simp only [hb1, hb2, ↓reduceDIte]
          exact eU.strictMono (by change a.val < b.val - 1; omega)
    · by_cases ha2 : a.val = k0.val
      · have hb1 : ¬ (b.val < k0.val) := by omega
        have hb2 : ¬ (b.val = k0.val) := by omega
        simp only [ha2, hb1, hb2, ↓reduceDIte, lt_irrefl]
        have hge : ¬ (b.val - 1 < k0.val) := by omega
        have hnot_lt := mt (heIns_lt_i ⟨b.val - 1, by omega⟩).mpr hge
        push Not at hnot_lt
        exact lt_of_le_of_ne hnot_lt
          (fun h => hi (h ▸ Finset.orderEmbOfFin_mem _ hu _))
      · have hb1 : ¬ (b.val < k0.val) := by omega
        have hb2 : ¬ (b.val = k0.val) := by omega
        simp only [ha1, ha2, hb1, hb2, ↓reduceDIte]
        exact eU.strictMono (by change a.val - 1 < b.val - 1; omega)
  refine Finset.orderEmbOfFin_unique hcard (fun z => ?_) hmono
  have hsub : u ⊆ v := by rw [hv]; exact Finset.subset_insert i u
  split_ifs
  · exact hsub (Finset.orderEmbOfFin_mem _ hu _)
  · rw [hv]; exact Finset.mem_insert_self _ _
  · exact hsub (Finset.orderEmbOfFin_mem _ hu _)

/-- Auxiliary merge permutation sorting `finConcat (s.orderEmbOfFin) (t.orderEmbOfFin)` into
`(s ∪ t).orderEmbOfFin`, whose sign equals `(-1)^(invCount s t)`. -/
private theorem exists_mergePerm_sign {p q : ℕ} (s : FinSubset n p) (t : FinSubset n q)
    (hdisj : Disjoint s.val t.val) :
    ∃ ρ : Equiv.Perm (Fin (p + q)),
      (∀ x : Fin (p + q),
        finConcat (s.val.orderEmbOfFin s.property) (t.val.orderEmbOfFin t.property) x =
          (s.val ∪ t.val).orderEmbOfFin
            (by rw [Finset.card_union_of_disjoint hdisj, s.property, t.property]) (ρ x)) ∧
      (Equiv.Perm.sign ρ : ℤ) = (-1 : ℤ) ^ invCount s.val t.val := by
  induction p with
  | zero =>
    have hs : s.val = ∅ := Finset.card_eq_zero.mp s.property
    refine ⟨1, fun x => ?_, ?_⟩
    · refine Fin.addCases (fun i => i.elim0) (fun j => ?_) x
      simp only [finConcat, Fin.addCases_right, Equiv.Perm.coe_one, id_eq]
      have hun : s.val ∪ t.val = t.val := by rw [hs, Finset.empty_union]
      have hcard : (s.val ∪ t.val).card = 0 + q := by
        rw [Finset.card_union_of_disjoint hdisj, s.property, t.property]
      let e2 : Fin (0 + q) ↪o Fin n :=
        (Fin.castOrderIso (zero_add q)).toOrderEmbedding.trans (t.val.orderEmbOfFin t.property)
      have heq : (e2 : Fin (0 + q) → Fin n) = (s.val ∪ t.val).orderEmbOfFin hcard :=
        Finset.orderEmbOfFin_unique hcard
          (fun a => by rw [hun]; exact Finset.orderEmbOfFin_mem t.val t.property _) e2.strictMono
      have hval := congrFun heq (Fin.natAdd 0 j)
      simpa [e2, Fin.castOrderIso] using hval
    · simp [hs]
  | succ m ih =>
    have hs_ne : s.val.Nonempty := Finset.card_pos.mp (by rw [s.property]; omega)
    let i := s.val.min' hs_ne
    have hi_mem : i ∈ s.val := Finset.min'_mem s.val hs_ne
    let s' : FinSubset n m := eraseSub s hi_mem
    have hi_not_s' : i ∉ s'.val := Finset.notMem_erase i s.val
    have hdisj' : Disjoint s'.val t.val :=
      Finset.disjoint_of_subset_left (Finset.erase_subset i s.val) hdisj
    have hi_not_t : i ∉ t.val := Finset.disjoint_left.mp hdisj hi_mem
    have hi_lt_s' : ∀ x ∈ s'.val, i < x := fun x hx => by
      change x ∈ s.val.erase i at hx
      rw [Finset.mem_erase] at hx
      exact lt_of_le_of_ne (Finset.min'_le s.val x hx.2) (Ne.symm hx.1)
    obtain ⟨ρ', hρ'_eq, hρ'_sign⟩ := ih s' hdisj'
    have hk0_lt : posIn i t.val < m + 1 + q := by
      have : posIn i t.val ≤ t.val.card := Finset.card_filter_le _ _
      rw [t.property] at this; omega
    let k0 : Fin (m + 1 + q) := ⟨posIn i t.val, hk0_lt⟩
    let eShift : Fin (1 + (m + q)) ≃ Fin (m + 1 + q) := finCongr (by omega)
    let succPerm : Equiv.Perm (Fin (1 + (m + q))) := sumPerm (1 : Equiv.Perm (Fin 1)) ρ'
    let ρ : Equiv.Perm (Fin (m + 1 + q)) :=
      (Fin.cycleRange k0)⁻¹ * (Equiv.permCongr eShift succPerm)
    have hsign_succ : Equiv.Perm.sign succPerm = Equiv.Perm.sign ρ' := by
      rw [sign_sumPerm, Equiv.Perm.sign_one, one_mul]
    have hsign_ρ : (Equiv.Perm.sign ρ : ℤ) = (-1 : ℤ) ^ invCount s.val t.val := by
      rw [map_mul, map_inv, Fin.sign_cycleRange, Equiv.Perm.sign_permCongr, hsign_succ]
      have hinv_s : invCount s.val t.val = posIn i t.val + invCount s'.val t.val := by
        have hs_eq : s.val = ({i} : Finset (Fin n)) ∪ s'.val := by
          rw [Finset.singleton_union]
          exact (Finset.insert_erase hi_mem).symm
        have hd_is : Disjoint ({i} : Finset (Fin n)) s'.val :=
          Finset.disjoint_singleton_left.mpr hi_not_s'
        rw [hs_eq, invCount_union_left hd_is, invCount_singleton_left]
      rw [hinv_s, pow_add]
      simp only [Units.val_mul, Int.units_inv_eq_self, Units.val_pow_eq_pow_val,
        Units.val_neg, Units.val_one, hρ'_sign, k0]
    refine ⟨ρ, ?_, hsign_ρ⟩
    have hcard_st : (s.val ∪ t.val).card = m + 1 + q := by
      rw [Finset.card_union_of_disjoint hdisj, s.property, t.property]
    have hcard_s't : (s'.val ∪ t.val).card = m + q := by
      rw [Finset.card_union_of_disjoint hdisj', s'.property, t.property]
    let eST := (s.val ∪ t.val).orderEmbOfFin hcard_st
    let eS'T := (s'.val ∪ t.val).orderEmbOfFin hcard_s't
    have hi_not_s't : i ∉ s'.val ∪ t.val := by
      simp [hi_not_s', hi_not_t]
    have hst_eq : s.val ∪ t.val = insert i (s'.val ∪ t.val) := by
      rw [← Finset.insert_union]
      change s.val ∪ t.val = insert i (s.val.erase i) ∪ t.val
      rw [Finset.insert_erase hi_mem]
    have hpos_st : posIn i (s'.val ∪ t.val) = posIn i t.val := by
      unfold posIn
      congr 1
      ext x
      simp only [Finset.mem_filter, Finset.mem_union]
      constructor
      · rintro ⟨hx | hx, hlt⟩
        · exact absurd (lt_trans (hi_lt_s' x hx) hlt) (lt_irrefl _)
        · exact ⟨hx, hlt⟩
      · rintro ⟨hx, hlt⟩
        exact ⟨Or.inr hx, hlt⟩
    let eInsFun : Fin (m + 1 + q) → Fin n := fun z =>
      if hz : z.val < k0.val then eS'T ⟨z.val, by omega⟩
      else if hz' : z.val = k0.val then i
      else eS'T ⟨z.val - 1, by omega⟩
    have heST_eq : eInsFun = (eST : Fin (m + 1 + q) → Fin n) :=
      orderEmbOfFin_insert_eq hi_not_s't hst_eq hcard_s't (by omega) hcard_st k0 hpos_st.symm
    have hs_emb0 : s.val.orderEmbOfFin s.property 0 = i :=
      Finset.orderEmbOfFin_zero s.property (by omega)
    have hs_emb_succ : ∀ r : Fin m,
        s.val.orderEmbOfFin s.property r.succ = s'.val.orderEmbOfFin s'.property r := by
      intro r
      let fS : Fin (m + 1) → Fin n := Fin.cons i (s'.val.orderEmbOfFin s'.property)
      have hfS_mono : StrictMono fS := by
        intro a b hab
        refine Fin.cases (motive := fun a => a < b → fS a < fS b)
          (fun hb => by
            refine Fin.cases (fun h => absurd h (lt_irrefl _)) (fun b' _ => ?_) b hb
            simp only [fS, Fin.cons_zero, Fin.cons_succ]
            exact hi_lt_s' _ (Finset.orderEmbOfFin_mem s'.val s'.property b'))
          (fun a' hab => by
            refine Fin.cases (fun h => absurd h (Fin.not_lt_zero _)) (fun b' h => ?_) b hab
            simp only [fS, Fin.cons_succ]
            exact (s'.val.orderEmbOfFin s'.property).strictMono (Fin.succ_lt_succ_iff.mp h)) a hab
      have hfS_eq : fS = (s.val.orderEmbOfFin s.property : Fin (m + 1) → Fin n) := by
        refine Finset.orderEmbOfFin_unique s.property (fun a => ?_) hfS_mono
        refine Fin.cases ?_ (fun a' => ?_) a
        · simp [fS, hi_mem]
        · simp only [fS, Fin.cons_succ]
          exact Finset.mem_of_mem_erase (Finset.orderEmbOfFin_mem s'.val s'.property a')
      have := congrFun hfS_eq r.succ
      simpa [fS] using this.symm
    intro x
    have hρ_apply : ∀ y : Fin (m + 1 + q),
        ρ y = (Fin.cycleRange k0)⁻¹ (eShift (succPerm (eShift.symm y))) := fun _ => rfl
    change finConcat _ _ x = eST (ρ x)
    rw [← heST_eq]
    have hcyc0 : (Fin.cycleRange k0)⁻¹ 0 = k0 := by
      rw [Equiv.Perm.inv_eq_iff_eq, Fin.cycleRange_self]
    have hcyc_natAdd : ∀ z : Fin (m + q),
        ((Fin.cycleRange k0)⁻¹ (eShift (Fin.natAdd 1 z))).val =
          if z.val < k0.val then z.val else z.val + 1 := by
      intro z
      have hval_e : (eShift (Fin.natAdd 1 z)).val = z.val + 1 := by
        simp [eShift]; omega
      by_cases hzk : z.val < k0.val
      · have hlt : (⟨z.val, by omega⟩ : Fin (m + 1 + q)) < k0 := hzk
        have h1 : Fin.cycleRange k0 ⟨z.val, by omega⟩ = eShift (Fin.natAdd 1 z) := by
          rw [Fin.cycleRange_of_lt hlt]
          apply Fin.ext
          rw [hval_e, Fin.val_add]
          have : NeZero (m + 1 + q) := ⟨by omega⟩
          rw [Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < m + 1 + q),
            Nat.mod_eq_of_lt (by omega : z.val + 1 < m + 1 + q)]
        have h2 : (Fin.cycleRange k0)⁻¹ (eShift (Fin.natAdd 1 z)) = ⟨z.val, by omega⟩ := by
          rw [Equiv.Perm.inv_eq_iff_eq]; exact h1.symm
        rw [h2]
        simp [hzk]
      · have hgt : k0 < eShift (Fin.natAdd 1 z) := by
          change k0.val < (eShift (Fin.natAdd 1 z)).val
          rw [hval_e]; omega
        have h1 : Fin.cycleRange k0 (eShift (Fin.natAdd 1 z)) = eShift (Fin.natAdd 1 z) :=
          Fin.cycleRange_of_gt hgt
        have h2 : (Fin.cycleRange k0)⁻¹ (eShift (Fin.natAdd 1 z)) = eShift (Fin.natAdd 1 z) := by
          rw [Equiv.Perm.inv_eq_iff_eq]; exact h1.symm
        rw [h2, hval_e]
        simp [hzk]
    have hstep : ∀ y : Fin (m + q),
        eInsFun ((Fin.cycleRange k0)⁻¹ (eShift (Fin.natAdd 1 y))) = eS'T y := by
      intro y
      have hval := hcyc_natAdd y
      by_cases hyk : y.val < k0.val
      · have hval' : ((Fin.cycleRange k0)⁻¹ (eShift (Fin.natAdd 1 y))).val = y.val := by
          simpa [hyk] using hval
        have hlt' : ((Fin.cycleRange k0)⁻¹ (eShift (Fin.natAdd 1 y))).val < k0.val := by omega
        unfold eInsFun
        simp only [hlt', ↓reduceDIte]
        congr 1
        exact Fin.ext hval'
      · have hval' : ((Fin.cycleRange k0)⁻¹ (eShift (Fin.natAdd 1 y))).val = y.val + 1 := by
          simpa [hyk] using hval
        have h1 : ¬ (((Fin.cycleRange k0)⁻¹ (eShift (Fin.natAdd 1 y))).val < k0.val) := by omega
        have h2 : ¬ (((Fin.cycleRange k0)⁻¹ (eShift (Fin.natAdd 1 y))).val = k0.val) := by omega
        unfold eInsFun
        simp only [h1, h2, ↓reduceDIte]
        congr 1
        refine Fin.ext ?_
        change ((Fin.cycleRange k0)⁻¹ (eShift (Fin.natAdd 1 y))).val - 1 = y.val
        omega
    refine Fin.addCases (fun a => ?_) (fun b => ?_) x
    · refine Fin.cases ?_ (fun a' => ?_) a
      · have he0 : eShift.symm (Fin.castAdd q (0 : Fin (m + 1))) = Fin.castAdd (m + q) 0 := by
          apply Fin.ext; simp [eShift]
        have hs0 : succPerm (Fin.castAdd (m + q) 0) = Fin.castAdd (m + q) 0 := by
          simp [succPerm, sumPerm_castAdd]
        have he0' : eShift (Fin.castAdd (m + q) 0) = 0 := by apply Fin.ext; simp [eShift]
        simp only [finConcat, Fin.addCases_left, hs_emb0, hρ_apply, he0, hs0, he0', hcyc0,
          eInsFun, lt_irrefl, ↓reduceDIte]
      · have he1 : eShift.symm (Fin.castAdd q a'.succ) = Fin.natAdd 1 (Fin.castAdd q a') := by
          apply Fin.ext; simp [eShift]; omega
        have hs1 : succPerm (Fin.natAdd 1 (Fin.castAdd q a')) =
            Fin.natAdd 1 (ρ' (Fin.castAdd q a')) := by
          simp [succPerm, sumPerm_natAdd]
        rw [hρ_apply, he1, hs1, hstep (ρ' (Fin.castAdd q a'))]
        have hih := hρ'_eq (Fin.castAdd q a')
        simp only [finConcat, Fin.addCases_left] at hih ⊢
        rw [hs_emb_succ a', hih]
    · have he1 : eShift.symm (Fin.natAdd (m + 1) b) = Fin.natAdd 1 (Fin.natAdd m b) := by
        apply Fin.ext; simp [eShift]; omega
      have hs1 : succPerm (Fin.natAdd 1 (Fin.natAdd m b)) =
          Fin.natAdd 1 (ρ' (Fin.natAdd m b)) := by
        simp [succPerm, sumPerm_natAdd]
      rw [hρ_apply, he1, hs1, hstep (ρ' (Fin.natAdd m b))]
      have hih := hρ'_eq (Fin.natAdd m b)
      simp only [finConcat, Fin.addCases_right] at hih ⊢
      exact hih

/-- **Shuffle-product compatibility (Paper X Thm 8.5(1))**: the antisymmetrization map intertwines
the exterior wedge product with the signed cobar shuffle product integrally over any commutative
ring `k`. -/
theorem cobarAntisymMap_wedgeProd (k : Type*) [CommRing k] (n p q : ℕ)
    (a : ExtTerm k n p) (b : ExtTerm k n q) :
    cobarAntisymMap k n (p + q) (wedgeProd k n p q a b) =
      cobarShuffle k n p q (cobarAntisymMap k n p a) (cobarAntisymMap k n q b) := by
  have hbasis : ∀ (s : FinSubset n p) (t : FinSubset n q),
      cobarAntisymMap k n (p + q) (wedgeProd k n p q (extSingle s 1) (extSingle t 1)) =
        cobarShuffle k n p q (cobarAntisymBasis k s) (cobarAntisymBasis k t) := by
    intro s t
    let _ : DecidablePred (IsShuffle p q) := Classical.decPred _
    have hRHS : cobarShuffle k n p q (cobarAntisymBasis k s) (cobarAntisymBasis k t) =
        ∑ π : Equiv.Perm (Fin (p + q)),
          (Equiv.Perm.sign π : ℤ) •
            cobarPermMonomial k (fun r =>
              finConcat (s.val.orderEmbOfFin s.property)
                (t.val.orderEmbOfFin t.property) (π r)) := by
      change ∑ τ ∈ Finset.univ.filter (IsShuffle p q),
        (Equiv.Perm.sign τ : ℤ) • cobarPermAct k τ
          (cobarCup k n p q (cobarAntisymBasis k s) (cobarAntisymBasis k t)) = _
      simp only [cobarAntisymBasis, map_sum, LinearMap.sum_apply, map_zsmul, LinearMap.smul_apply,
        Finset.smul_sum, smul_smul]
      rw [← sum_shuffle_prod_perm p q (fun π => (Equiv.Perm.sign π : ℤ) •
        cobarPermMonomial k (fun r =>
          finConcat (s.val.orderEmbOfFin s.property) (t.val.orderEmbOfFin t.property) (π r)))]
      refine Finset.sum_congr rfl fun τ _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun σ₁ _ => Finset.sum_congr rfl fun σ₂ _ => ?_
      rw [cobarCup_cobarPermMonomial, cobarPermAct_cobarPermMonomial]
      have hsign : (Equiv.Perm.sign τ : ℤ) * ((Equiv.Perm.sign σ₂ : ℤ) * (Equiv.Perm.sign σ₁ : ℤ)) =
          (Equiv.Perm.sign (sumPerm σ₁ σ₂ * τ⁻¹) : ℤ) := by
        rw [map_mul, map_inv, sign_sumPerm]
        simp only [Units.val_mul, Int.units_inv_eq_self]
        ring
      rw [hsign]
      congr 1
      unfold cobarPermMonomial
      refine Finset.prod_congr rfl fun r _ => ?_
      congr 1
      refine Prod.ext rfl ?_
      change finConcat (fun i => s.val.orderEmbOfFin s.property (σ₁ i))
        (fun j => t.val.orderEmbOfFin t.property (σ₂ j)) (τ⁻¹ r) =
        finConcat (s.val.orderEmbOfFin s.property) (t.val.orderEmbOfFin t.property)
          (sumPerm σ₁ σ₂ (τ⁻¹ r))
      refine Fin.addCases (fun i => ?_) (fun j => ?_) (τ⁻¹ r)
      · rw [sumPerm_castAdd]; simp [finConcat]
      · rw [sumPerm_natAdd]; simp [finConcat]
    rw [hRHS, wedgeProd_single_single]
    by_cases hdisj : Disjoint s.val t.val
    · simp only [hdisj, ↓reduceDIte, mul_one, map_zsmul, cobarAntisymMap_single, one_smul]
      obtain ⟨ρ, hρ_eq, hρ_sign⟩ := exists_mergePerm_sign s t hdisj
      unfold cobarAntisymBasis
      rw [Finset.smul_sum]
      symm
      refine Fintype.sum_equiv (Equiv.mulLeft ρ) _ _ fun π => ?_
      simp only [Equiv.coe_mulLeft, smul_smul, map_mul, Units.val_mul, hρ_sign]
      rw [mul_comm ((-1 : ℤ) ^ invCount s.val t.val), mul_assoc]
      have hsq : (-1 : ℤ) ^ invCount s.val t.val * (-1 : ℤ) ^ invCount s.val t.val = 1 := by
        rw [← pow_add, ← two_mul, pow_mul, show (-1 : ℤ) ^ 2 = 1 by decide, one_pow]
      rw [mul_comm (Equiv.Perm.sign π : ℤ), ← mul_assoc, hsq, one_mul]
      congr 1
      unfold cobarPermMonomial
      refine Finset.prod_congr rfl fun r _ => ?_
      congr 1
      exact Prod.ext rfl (hρ_eq (π r))
    · simp only [hdisj, ↓reduceDIte, map_zero]
      rw [Finset.not_disjoint_iff] at hdisj
      rcases hdisj with ⟨x, hxs, hxt⟩
      have hx1 : x ∈ Set.range (s.val.orderEmbOfFin s.property) := by
        rw [Finset.range_orderEmbOfFin]; exact hxs
      have hx2 : x ∈ Set.range (t.val.orderEmbOfFin t.property) := by
        rw [Finset.range_orderEmbOfFin]; exact hxt
      rcases hx1 with ⟨i₀, hi₀⟩
      rcases hx2 with ⟨j₀, hj₀⟩
      let u : Fin (p + q) := Fin.castAdd q i₀
      let v : Fin (p + q) := Fin.natAdd p j₀
      have huv : u ≠ v := by
        intro h; have := congrArg Fin.val h; simp [u, v] at this; omega
      symm
      refine sum_perm_sign_eq_zero_of_swap_inv huv _ fun π => ?_
      unfold cobarPermMonomial
      refine Finset.prod_congr rfl fun r _ => ?_
      congr 1
      refine Prod.ext rfl ?_
      change finConcat (s.val.orderEmbOfFin s.property) (t.val.orderEmbOfFin t.property)
        (Equiv.swap u v (π r)) =
        finConcat (s.val.orderEmbOfFin s.property) (t.val.orderEmbOfFin t.property) (π r)
      by_cases h1 : π r = u
      · rw [h1, Equiv.swap_apply_left]; simp [u, v, finConcat, hi₀, hj₀]
      · by_cases h2 : π r = v
        · rw [h2, Equiv.swap_apply_right]; simp [u, v, finConcat, hi₀, hj₀]
        · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
  have ha : a = ∑ s : FinSubset n p, a s • extSingle s (1 : k) := by
    funext u; simp [extSingle, Finset.sum_apply, Pi.single_apply]
  have hb : b = ∑ t : FinSubset n q, b t • extSingle t (1 : k) := by
    funext u; simp [extSingle, Finset.sum_apply, Pi.single_apply]
  rw [ha, hb]
  simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, cobarAntisymMap_single,
    one_smul]
  refine Finset.sum_congr rfl fun t _ => ?_
  congr 1
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [hbasis s t]

/-- Explicit coboundary witness in degree 2 relating the antisymmetrized wedge product and the
cobar cup product: `cobarAntisymMap 2 (a ∧ b) - 2 • (cobarAntisymMap 1 a ⌣ cobarAntisymMap 1 b)`
lies in `range (dCobar 1)`. -/
theorem cobarAntisymMap_cobarCup_deg1_coboundary (k : Type*) [CommRing k] (n : ℕ)
    (a b : ExtTerm k n 1) :
    cobarAntisymMap k n 2 (wedgeProd k n 1 1 a b) -
      (2 : ℤ) • cobarCup k n 1 1 (cobarAntisymMap k n 1 a) (cobarAntisymMap k n 1 b) ∈
      LinearMap.range (dCobar k n 1) := by
  let w : CobarTerm k n 1 :=
    ∑ i : Fin n, ∑ j : Fin n,
      (a ⟨{i}, Finset.card_singleton i⟩ * b ⟨{j}, Finset.card_singleton j⟩) •
        (MvPolynomial.X ((0 : Fin 1), i) * MvPolynomial.X ((0 : Fin 1), j))
  refine ⟨w, ?_⟩
  have hd_pair : ∀ i j : Fin n,
      dCobar k n 1 (MvPolynomial.X ((0 : Fin 1), i) * MvPolynomial.X ((0 : Fin 1), j)) =
        -(MvPolynomial.X ((0 : Fin 2), i) * MvPolynomial.X ((1 : Fin 2), j) +
          MvPolynomial.X ((0 : Fin 2), j) * MvPolynomial.X ((1 : Fin 2), i)) := by
    intro i j
    rw [dCobar_apply, Fin.sum_univ_three]
    have h0 : cobarFace k n 1 (0 : Fin 3) (MvPolynomial.X ((0 : Fin 1), i) *
        MvPolynomial.X ((0 : Fin 1), j)) =
        MvPolynomial.X ((1 : Fin 2), i) * MvPolynomial.X ((1 : Fin 2), j) := by
      simp [cobarFaceGen]
    have h1 : cobarFace k n 1 (1 : Fin 3) (MvPolynomial.X ((0 : Fin 1), i) *
        MvPolynomial.X ((0 : Fin 1), j)) =
        (MvPolynomial.X ((0 : Fin 2), i) + MvPolynomial.X ((1 : Fin 2), i)) *
          (MvPolynomial.X ((0 : Fin 2), j) + MvPolynomial.X ((1 : Fin 2), j)) := by
      simp [cobarFaceGen]
    have h2 : cobarFace k n 1 (2 : Fin 3) (MvPolynomial.X ((0 : Fin 1), i) *
        MvPolynomial.X ((0 : Fin 1), j)) =
        MvPolynomial.X ((0 : Fin 2), i) * MvPolynomial.X ((0 : Fin 2), j) := by
      simp [cobarFaceGen]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one, one_smul, neg_one_smul,
      show (-1 : ℤ) ^ 2 = 1 by decide, h0, h1, h2]
    ring
  -- Express `cobarAntisymMap 1 v` explicitly as `∑ i, v {i} • X (0, i)`.
  have hdeg1 : ∀ v : ExtTerm k n 1,
      cobarAntisymMap k n 1 v =
        ∑ i : Fin n, v ⟨{i}, Finset.card_singleton i⟩ • MvPolynomial.X ((0 : Fin 1), i) := by
    intro v
    let e : Fin n ≃ FinSubset n 1 :=
      { toFun := fun i => ⟨{i}, Finset.card_singleton i⟩
        invFun := fun s => (Finset.card_eq_one.mp s.property).choose
        left_inv := fun i =>
          (Finset.singleton_injective
            (Finset.card_eq_one.mp (Finset.card_singleton i)).choose_spec).symm
        right_inv := fun s =>
          Subtype.ext (Finset.card_eq_one.mp s.property).choose_spec.symm }
    unfold cobarAntisymMap
    simp only [LinearMap.coe_mk, AddHom.coe_mk]
    rw [← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    unfold cobarAntisymBasis cobarPermMonomial
    rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin 1))]
    · simp only [Equiv.Perm.sign_one, Units.val_one, one_smul, Equiv.Perm.coe_one, id_eq,
        Fin.prod_univ_one]
      have h0 : ({i} : Finset (Fin n)).orderEmbOfFin (Finset.card_singleton i) 0 = i := by
        have hmem := Finset.orderEmbOfFin_mem ({i} : Finset (Fin n)) (Finset.card_singleton i) 0
        exact Finset.mem_singleton.mp hmem
      simp [e, h0]
    · intro σ _ hσ; exact absurd (Subsingleton.elim σ 1) hσ
    · intro h; exact absurd (Finset.mem_univ _) h
  change dCobar k n 1 w =
    cobarAntisymMap k n (1 + 1) (wedgeProd k n 1 1 a b) -
      (2 : ℤ) • cobarCup k n 1 1 (cobarAntisymMap k n 1 a) (cobarAntisymMap k n 1 b)
  rw [cobarAntisymMap_wedgeProd, hdeg1 a, hdeg1 b]
  simp only [w, map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, hd_pair,
    Finset.smul_sum, smul_neg, ← Finset.sum_sub_distrib]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have hsh : cobarShuffle k n 1 1 (MvPolynomial.X ((0 : Fin 1), i))
      (MvPolynomial.X ((0 : Fin 1), j)) =
      MvPolynomial.X ((0 : Fin 2), i) * MvPolynomial.X ((1 : Fin 2), j) -
        MvPolynomial.X ((0 : Fin 2), j) * MvPolynomial.X ((1 : Fin 2), i) := by
    let _ : DecidablePred (IsShuffle 1 1) := Classical.decPred _
    change ∑ τ ∈ Finset.univ.filter (IsShuffle 1 1),
      (Equiv.Perm.sign τ : ℤ) • cobarPermAct k τ
        (cobarCup k n 1 1 (MvPolynomial.X ((0 : Fin 1), i))
          (MvPolynomial.X ((0 : Fin 1), j))) = _
    have hfilt : Finset.univ.filter (IsShuffle 1 1) = Finset.univ := by
      ext τ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true, IsShuffle]
      exact ⟨fun a b h => absurd h (by omega), fun a b h => absurd h (by omega)⟩
    rw [hfilt]
    have huniv2 : (Finset.univ : Finset (Equiv.Perm (Fin 2))) =
        {1, Equiv.swap (0 : Fin 2) 1} := by
      ext τ
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      by_cases h0 : τ 0 = 0
      · left; refine Equiv.Perm.ext fun x => ?_; fin_cases x
        · exact h0
        · have hne : τ 1 ≠ 0 := fun h => by
            have := τ.injective (h.trans h0.symm); exact absurd this (by decide)
          have hlt := (τ 1).isLt
          have h1 : τ 1 = 1 := Fin.ext (by omega)
          exact h1
      · right; refine Equiv.Perm.ext fun x => ?_
        have h01 : τ 0 = 1 := Fin.ext (by have := (τ 0).isLt; omega)
        fin_cases x
        · simp [h01]
        · have h10 : τ 1 = 0 := by
            have hne : τ 1 ≠ 1 := fun h => by
              have := τ.injective (h.trans h01.symm); exact absurd this (by decide)
            exact Fin.ext (by have := (τ 1).isLt; omega)
          simp [h10]
    have hne : (1 : Equiv.Perm (Fin 2)) ≠ Equiv.swap (0 : Fin 2) 1 := by
      intro h; have := Equiv.Perm.congr_fun h 0; simp at this
    rw [huniv2, Finset.sum_pair hne, Equiv.Perm.sign_one, Equiv.Perm.sign_swap (by decide)]
    simp only [Units.val_one, one_smul, Units.val_neg, neg_one_smul, cobarPermAct, cobarCup,
      LinearMap.coe_mk, AddHom.coe_mk, map_mul, MvPolynomial.rename_X, Equiv.Perm.coe_one, id_eq,
      Fin.reduceNatAdd]
    have h00 : Fin.castAdd 1 (0 : Fin 1) = (0 : Fin 2) := rfl
    rw [h00, Equiv.swap_apply_left, Equiv.swap_apply_right]
    ring
  have hcup : cobarCup k n 1 1 (MvPolynomial.X ((0 : Fin 1), i))
      (MvPolynomial.X ((0 : Fin 1), j)) =
      MvPolynomial.X ((0 : Fin 2), i) * MvPolynomial.X ((1 : Fin 2), j) := by
    simp [cobarCup]
  rw [hsh, hcup]
  rw [← mul_smul (b _), ← mul_smul (b _), mul_comm (b _) (a _), two_smul, ← smul_add,
    ← smul_sub, ← smul_neg]
  congr 1
  ring

/-- The antisymmetrization projector `Alt_p(F) = ∑_{σ ∈ S_p} sign(σ) • (σ · F)`
on `C^p(𝔾_a^n, k)`. -/
def cobarAlt (k : Type*) [CommRing k] (n p : ℕ) :
    CobarTerm k n p →ₗ[k] CobarTerm k n p :=
  ∑ σ : Equiv.Perm (Fin p), (Equiv.Perm.sign σ : ℤ) • (cobarPermAct k σ).toLinearMap

theorem cobarAlt_apply (p : ℕ) (F : CobarTerm k n p) :
    cobarAlt k n p F =
      ∑ σ : Equiv.Perm (Fin p), (Equiv.Perm.sign σ : ℤ) • cobarPermAct k σ F := by
  simp [cobarAlt]

/-- `cobarAlt` annihilates all cobar coboundaries integrally over any commutative ring `k`:
`Alt_{p+1} ∘ d^p = 0`. -/
theorem cobarAlt_comp_dCobar (k : Type*) [CommRing k] (n p : ℕ) :
    (cobarAlt k n (p + 1)).comp (dCobar k n p) = 0 := by
  refine LinearMap.ext fun F => ?_
  simp only [LinearMap.comp_apply, LinearMap.zero_apply, dCobar_apply, map_sum, map_zsmul]
  -- Middle faces `1 ≤ m ≤ p` are symmetric under swapping slots `j` and `j + 1`, so `Alt` kills
  -- them.
  have hmid : ∀ j : Fin p,
      cobarAlt k n (p + 1) (cobarFace k n p j.succ.castSucc F) = 0 := by
    intro j
    rw [cobarAlt_apply]
    have hswap_fix : cobarPermAct k (Equiv.swap j.castSucc j.succ)
        (cobarFace k n p j.succ.castSucc F) = cobarFace k n p j.succ.castSucc F := by
      have hcomp : (cobarPermAct k (Equiv.swap j.castSucc j.succ)).comp
          (cobarFace k n p j.succ.castSucc) = cobarFace k n p j.succ.castSucc := by
        refine MvPolynomial.algHom_ext fun ⟨r, i⟩ => ?_
        simp only [AlgHom.comp_apply, cobarFace_X, cobarFaceGen, cobarPermAct]
        by_cases h1 : j < r
        · have h1' : j.succ.castSucc.val ≤ r.val := by
            simp only [Fin.val_castSucc, Fin.val_succ]
            exact h1
          have hne1 : r.succ ≠ j.castSucc := by
            intro h; have := congrArg Fin.val h; simp at this; omega
          have hne2 : r.succ ≠ j.succ := by
            intro h; have := congrArg Fin.val h; simp at this; omega
          simp only [h1', ↓reduceIte, MvPolynomial.rename_X,
            Equiv.swap_apply_of_ne_of_ne hne1 hne2]
        · have h1' : ¬ (j.succ.castSucc.val ≤ r.val) := by
            simp only [Fin.val_castSucc, Fin.val_succ]
            have : r.val ≤ j.val := not_lt.mp h1
            omega
          by_cases h2 : j = r
          · subst h2
            have h2' : j.succ.castSucc.val = j.val + 1 := by simp
            have hnr : ¬ (j.val + 1 ≤ j.val) := by omega
            simp only [↓reduceIte, h2', hnr, map_add, MvPolynomial.rename_X,
              Equiv.swap_apply_left, Equiv.swap_apply_right, add_comm]
          · have h2' : ¬ (j.succ.castSucc.val = r.val + 1) := by
              intro h; apply h2; exact Fin.ext (by simp at h; omega)
            have hne1 : r.castSucc ≠ j.castSucc := by
              intro h; apply h2; exact (Fin.castSucc_injective _ h).symm
            have hne2 : r.castSucc ≠ j.succ := by
              intro h; have := congrArg Fin.val h; simp at this; omega
            simp only [h1', h2', ↓reduceIte, MvPolynomial.rename_X,
              Equiv.swap_apply_of_ne_of_ne hne1 hne2]
      exact AlgHom.congr_fun hcomp F
    have hne : j.castSucc ≠ j.succ := by
      intro h; have := congrArg Fin.val h; simp at this
    have hreidx : ∑ σ : Equiv.Perm (Fin (p + 1)),
        (Equiv.Perm.sign σ : ℤ) • cobarPermAct k σ (cobarFace k n p j.succ.castSucc F) =
        ∑ σ : Equiv.Perm (Fin (p + 1)),
          (Equiv.Perm.sign σ : ℤ) • cobarPermAct k σ⁻¹ (cobarFace k n p j.succ.castSucc F) := by
      refine Fintype.sum_equiv (Equiv.inv (Equiv.Perm (Fin (p + 1)))) _ _ fun σ => ?_
      simp
    rw [hreidx]
    refine sum_perm_sign_eq_zero_of_swap_inv hne _ fun σ => ?_
    rw [mul_inv_rev, Equiv.swap_inv, cobarPermAct_mul, hswap_fix]
  -- Boundary faces `m = 0` and `m = Fin.last (p + 1)` are related by `finRotate (p + 1)`.
  have hrot : cobarPermAct k (finRotate (p + 1)) (cobarFace k n p (Fin.last (p + 1)) F) =
      cobarFace k n p 0 F := by
    have hcomp : (cobarPermAct k (finRotate (p + 1))).comp (cobarFace k n p (Fin.last (p + 1))) =
        cobarFace k n p 0 := by
      refine MvPolynomial.algHom_ext fun ⟨r, i⟩ => ?_
      have h1 : ¬ ((Fin.last (p + 1)).val ≤ r.val) := by simp
      have h2 : ¬ ((Fin.last (p + 1)).val = r.val + 1) := by simp; omega
      have h0 : (0 : Fin (p + 2)).val ≤ r.val := Nat.zero_le _
      simp only [AlgHom.comp_apply, cobarFace_X, cobarFaceGen, h1, h2, h0, ↓reduceIte,
        cobarPermAct, MvPolynomial.rename_X]
      congr 1
      refine Prod.ext ?_ rfl
      rw [← Fin.cycleRange_last, Fin.cycleRange_of_lt (Fin.castSucc_lt_last r)]
      apply Fin.ext
      simp
    exact AlgHom.congr_fun hcomp F
  have halt_rot : cobarAlt k n (p + 1) (cobarFace k n p 0 F) =
      ((-1 : ℤ) ^ p) • cobarAlt k n (p + 1) (cobarFace k n p (Fin.last (p + 1)) F) := by
    rw [← hrot, cobarAlt_apply, cobarAlt_apply, Finset.smul_sum]
    refine Fintype.sum_equiv (Equiv.mulRight (finRotate (p + 1))) _ _ fun σ => ?_
    simp only [Equiv.coe_mulRight, cobarPermAct_mul, smul_smul, map_mul, sign_finRotate,
      Nat.add_sub_cancel, Units.val_mul, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one]
    have hcoeff : (-1 : ℤ) ^ p * ((Equiv.Perm.sign σ : ℤ) * (-1 : ℤ) ^ p) =
        (Equiv.Perm.sign σ : ℤ) := by
      rw [mul_comm ((-1 : ℤ) ^ p), mul_assoc, ← pow_add, ← two_mul, pow_mul,
        show (-1 : ℤ) ^ 2 = 1 by decide, one_pow, mul_one]
    rw [hcoeff]
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_succ]
  simp only [Fin.val_castSucc, Fin.val_last, Fin.val_zero, Fin.val_succ, pow_zero, one_smul,
    Fin.castSucc_zero]
  simp_rw [hmid, smul_zero, Finset.sum_const_zero, add_zero, halt_rot, ← add_smul]
  rw [pow_succ, mul_neg_one, add_neg_cancel, zero_smul]

/-- `cobarAlt` acts on the image of `cobarAntisymMap` as scalar multiplication by `p!`. -/
theorem cobarAlt_cobarAntisymMap (k : Type*) [CommRing k] (n p : ℕ) (v : ExtTerm k n p) :
    cobarAlt k n p (cobarAntisymMap k n p v) = (p.factorial : ℕ) • cobarAntisymMap k n p v := by
  have hbasis : ∀ s : FinSubset n p,
      cobarAlt k n p (cobarAntisymBasis k s) = (p.factorial : ℕ) • cobarAntisymBasis k s := by
    intro s
    rw [cobarAlt_apply]
    have hact : ∀ σ : Equiv.Perm (Fin p),
        cobarPermAct k σ (cobarAntisymBasis k s) =
          (Equiv.Perm.sign σ : ℤ) • cobarAntisymBasis k s := by
      intro σ
      unfold cobarAntisymBasis
      rw [map_sum, Finset.smul_sum]
      refine Fintype.sum_equiv (Equiv.mulRight σ⁻¹) _ _ fun τ => ?_
      simp only [Equiv.coe_mulRight, map_zsmul, cobarPermAct_cobarPermMonomial, smul_smul,
        map_mul, map_inv, Units.val_mul, Int.units_inv_eq_self]
      have hsq : (Equiv.Perm.sign σ : ℤ) * (Equiv.Perm.sign σ : ℤ) = 1 := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
      have hcoeff : (Equiv.Perm.sign σ : ℤ) *
          ((Equiv.Perm.sign τ : ℤ) * (Equiv.Perm.sign σ : ℤ)) = (Equiv.Perm.sign τ : ℤ) := by
        rw [mul_comm (Equiv.Perm.sign σ : ℤ), mul_assoc, hsq, mul_one]
      rw [hcoeff]
      rfl
    simp_rw [hact, smul_smul]
    have hsq : ∀ σ : Equiv.Perm (Fin p), (Equiv.Perm.sign σ : ℤ) * (Equiv.Perm.sign σ : ℤ) = 1 :=
      fun σ => by
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
    simp_rw [hsq, one_smul, Finset.sum_const, Finset.card_univ, Fintype.card_perm,
      Fintype.card_fin]
  unfold cobarAntisymMap
  simp only [LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_smul, hbasis, Finset.smul_sum,
    smul_comm (p.factorial : ℕ)]

/-- Cobar cocycles `Z^p(𝔾_a^n, k) = ker(d^p)`. -/
def cobarCocycles (k : Type*) [CommRing k] (n p : ℕ) : Submodule k (CobarTerm k n p) :=
  LinearMap.ker (dCobar k n p)

/-- Cobar coboundaries `B^p(𝔾_a^n, k) ⊆ Z^p(𝔾_a^n, k)`. -/
def cobarCoboundaries (k : Type*) [CommRing k] (n : ℕ) :
    (p : ℕ) → Submodule k (cobarCocycles k n p)
  | 0 => ⊥
  | p + 1 => (LinearMap.range (dCobar k n p)).comap (cobarCocycles k n (p + 1)).subtype

/-- Rational/algebraic cobar cohomology `H^p(𝔾_a^n, k) = Z^p / B^p`. -/
def CobarCohom (k : Type*) [CommRing k] (n p : ℕ) :=
  cobarCocycles k n p ⧸ cobarCoboundaries k n p

instance : AddCommGroup (CobarCohom k n p) :=
  inferInstanceAs (AddCommGroup (cobarCocycles k n p ⧸ cobarCoboundaries k n p))

instance : Module k (CobarCohom k n p) :=
  inferInstanceAs (Module k (cobarCocycles k n p ⧸ cobarCoboundaries k n p))

/-- The induced cohomology map `Λ^p(k^n) →ₗ[k] H^p(𝔾_a^n, k)` from antisymmetrization. -/
def cobarAntisymCohom (k : Type*) [CommRing k] (n p : ℕ) :
    ExtTerm k n p →ₗ[k] CobarCohom k n p :=
  (cobarCoboundaries k n p).mkQ.comp
    ((cobarAntisymMap k n p).codRestrict (cobarCocycles k n p) fun v => by
      rw [cobarCocycles, LinearMap.mem_ker]
      exact LinearMap.congr_fun (dCobar_comp_cobarAntisymMap k n p) v)

/-- **Injectivity of antisymmetrization in cobar cohomology** (Paper X Thm 8.5(1)):
whenever `p!` is regular (not a zero-divisor) in `k` (in particular over any `ℚ`-algebra or
characteristic-zero domain), `cobarAntisymCohom : Λ^p(k^n) →ₗ[k] H^p(𝔾_a^n, k)` is injective. -/
theorem cobarAntisymCohom_injective (k : Type*) [CommRing k] (n p : ℕ)
    (hreg : IsRegular (p.factorial : k)) :
    Function.Injective (cobarAntisymCohom k n p) := by
  rw [injective_iff_map_eq_zero]
  intro v hv
  cases p with
  | zero =>
    have hmem : (⟨cobarAntisymMap k n 0 v, by
        rw [cobarCocycles, LinearMap.mem_ker]
        exact LinearMap.congr_fun (dCobar_comp_cobarAntisymMap k n 0) v⟩ :
        cobarCocycles k n 0) ∈ cobarCoboundaries k n 0 :=
      (Submodule.Quotient.mk_eq_zero (cobarCoboundaries k n 0)).mp hv
    rw [cobarCoboundaries, Submodule.mem_bot, Subtype.ext_iff] at hmem
    exact cobarAntisymMap_injective k n 0 (by simpa using hmem)
  | succ p =>
    have hmem : (⟨cobarAntisymMap k n (p + 1) v, by
        rw [cobarCocycles, LinearMap.mem_ker]
        exact LinearMap.congr_fun (dCobar_comp_cobarAntisymMap k n (p + 1)) v⟩ :
        cobarCocycles k n (p + 1)) ∈ cobarCoboundaries k n (p + 1) :=
      (Submodule.Quotient.mk_eq_zero (cobarCoboundaries k n (p + 1))).mp hv
    rw [cobarCoboundaries, Submodule.mem_comap, Submodule.coe_subtype, LinearMap.mem_range] at hmem
    rcases hmem with ⟨F, hF⟩
    change dCobar k n p F = cobarAntisymMap k n (p + 1) v at hF
    have halt : cobarAlt k n (p + 1) (cobarAntisymMap k n (p + 1) v) = 0 := by
      rw [← hF]
      exact LinearMap.congr_fun (cobarAlt_comp_dCobar k n p) F
    rw [cobarAlt_cobarAntisymMap] at halt
    have hleft := congrArg (cobarAntisymLeftInv k n (p + 1)) halt
    have hinv : cobarAntisymLeftInv k n (p + 1) (cobarAntisymMap k n (p + 1) v) = v :=
      LinearMap.congr_fun (cobarAntisymLeftInv_comp k n (p + 1)) v
    rw [map_nsmul, map_zero, hinv] at hleft
    funext s
    have hs : ((p + 1).factorial : k) * v s = 0 := by
      have := congrFun hleft s
      simpa [nsmul_eq_mul] using this
    exact hreg.left (by simpa using hs)

end CobarAntisym

end ExoticS4.PolynomialKoszulExterior
