/-
Unified core assembly for the gl₂ Bar-Natan flat-tangle and foam quantum category, bridging all
15 foundational `ExoticS4.Lib.Gl2.Tangle.*` leaves: web state spaces, supported matrix algebra,
planar canopolis operations, local sphere/parameter/neck-cutting/delooping/circle-elimination and
Gaussian-elimination calculus, subdivision and relabeling cylinders, the degree-aware `T = 0`
homogeneous fibre, quantum-shifted all-degree Hom complexes, small finite-web matrix dg
enhancements, faithful degree erasure, reduced quantum fibre composition, and finite foam
cone-trace additivity (Paper F, Section 2.2, l.1181–1283 and Section 5, l.2587–2601).
-/
module

public import ExoticS4.Lib.Gl2.Tangle.Web
public import ExoticS4.Lib.Gl2.Tangle.Foam
public import ExoticS4.Lib.Gl2.Tangle.Relations
public import ExoticS4.Lib.Gl2.Tangle.Parameter
public import ExoticS4.Lib.Gl2.Tangle.Fibre
public import ExoticS4.Lib.Gl2.Tangle.Shift
public import ExoticS4.Lib.Gl2.Tangle.Small
public import ExoticS4.Lib.Gl2.Tangle.ForgetDegree
public import ExoticS4.Lib.Gl2.Tangle.Quantum
public import ExoticS4.Lib.Gl2.Tangle.QuantumFibre
public import ExoticS4.Lib.Gl2.Tangle.FoamConeTrace
public import ExoticS4.Lib.Gl2.Tangle.Planar
public import ExoticS4.Lib.Gl2.Tangle.Local
public import ExoticS4.Lib.Gl2.Tangle.CircleFactor
public import ExoticS4.Lib.Gl2.Tangle.Subdivision

/-!
# Foam Quantum Category Core Assembly

This pure-`Lib` module unifies all 15 foundational leaves of the `gl₂` flat-tangle and foam
category into five thematic packages and a master cross-leaf assembly:

1. **`WebPlanarSubdivisionPackage`** (`Web`, `Foam`, `Planar`, `Subdivision`, `Small`):
   Establishes the full algebraic calculus of cut-permutation webs, admissible colourings,
   boundary-supported matrices, `IsFoam` lattice closure, dot commutativity and sliding across
   subdivision/relabeling cylinders, planar canopolis operations (`reindex`, `reglue`, `tensor`),
   and canonical isomorphism of every foam object with its small `FinWeb` representative.
2. **`LocalFoamCalculusPackage`** (`Relations`, `Parameter`, `Local`, `CircleFactor`,
   `Subdivision`):
   Proves the complete arbitrary-power dot and sphere evaluation family (`dot^(2m) = T^m`,
   `sphere(2m) = 0`, `sphere(2m+1) = T^m`), the exact companion action of a circle dot in the
   delooping basis, iterated circle elimination across additive functors and planar gluings,
   and full functorial transport of two-term retractions, `GaussianData`, and `SplitPivot`
   Gaussian elimination.
3. **`FibreShiftAndErasurePackage`** (`Parameter`, `Fibre`, `Shift`, `ForgetDegree`, `Planar`,
   `Subdivision`, `Small`):
   Proves ideal closure of the degree-aware `T`-relation module `teeFoamSub` under composition and
   all planar operations, descends `reindex` and `reglue` to `FoamCat₀`, proves `X² = 0` dot
   nilpotence and three-dotted sphere vanishing at `T = 0`, constructs the `ℤ`-action of quantum
   shifts on `FoamCat` and `FoamCat₀`, and establishes faithful matrix erasure via `forgetDegree`.
4. **`QuantumDGAndFibreEnhancementPackage`** (`Shift`, `Small`, `ForgetDegree`, `Quantum`,
   `QuantumFibre`):
   Proves associativity, unit, and exact kernel laws for quantum-homogeneous composition before
   and after `T = 0` specialization, identifies the quantum-zero summand with `Cx.homComplex₀`,
   constructs the surjective reduction dg functor `reduceFinDGCat` on small models, and builds
   planar (`reindex`, `reglue`) and shift dg functors on `FoamCat.dgCatOn` and `Reduced.dgCatOn`.
5. **`FoamConeTraceIntegrationPackage`** (`FoamConeTrace`, `Quantum`, `QuantumFibre`, `Planar`,
   `Local`, `CircleFactor`, `Subdivision`, `Small`):
   Establishes cyclic `Trace.identityClass` invariance under chain isomorphisms (subdivision,
   relabeling, `FinWeb` representation), homological shifts (with sign `(-1)^n`), and quantum
   shifts, proves delooping trace additivity (`identityClass(circleObject) = 2 • identityClass`),
   two-term retraction trace reduction, and planar/reduced cone additivity across all 15 leaves.
6. **`FoamQuantumCategoryCoreAssemblyPackage`** (Master Assembly & Flagship Cross-Leaf Theorems):
   Bundles all five packages together with end-to-end cross-leaf coherence theorems uniting the
   entire 15-leaf foundational foam quantum category stack.

References: Paper F, Section 2.2 (l.1181–1283) and Section 5 (l.2587–2601).
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ExoticS4.Lib.Gl2.Tangle.FoamQuantumCategoryCoreAssembly

open Equiv CategoryTheory TensorProduct DirectSum
open ExoticS4.Gl2
open ExoticS4.Gl2.Tangle
open ExoticS4.Gl2.Tangle.Web
open ExoticS4.DGCat
open ExoticS4.Strict

/-! ## Section 1: Web State Spaces, Supported Matrix Algebra, and Planar Canopolis Operations -/

section WebOperations

set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false

variable {C C' C'' E E' E'' : Type}

/-- Surgery is symmetric in its two arc endpoints. -/
theorem web_surgery_comm [DecidableEq E] (W : Web C E) (a b : E) :
    W.surgery a b = W.surgery b a := by
  ext p
  · simp [Web.surgery, Equiv.swap_comm]
  · rfl

/-- Surgery at a repeated arc leaves the web unchanged. -/
theorem web_surgery_self [DecidableEq E] (W : Web C E) (a : E) :
    W.surgery a a = W := by
  ext p
  · simp [Web.surgery]
  · rfl

/-- Relabeling by the identity equivalence leaves a web unchanged. -/
theorem web_relabel_id (W : Web C E) : W.relabel (Equiv.refl E) = W := by
  ext p <;> rfl

/-- Relabeling is functorial under composition of equivalences. -/
theorem web_relabel_comp (W : Web C E) (e₁ : E ≃ E') (e₂ : E' ≃ E'') :
    (W.relabel e₁).relabel e₂ = W.relabel (e₁.trans e₂) := by
  ext p <;> simp [Web.relabel]

/-- Reindexing along the identity embedding leaves a web unchanged. -/
theorem web_reindex_id (W : Web C E) : W.reindex (Function.Embedding.refl C) = W := by
  ext p <;> rfl

/-- Reindexing is contravariantly functorial in the boundary embedding. -/
theorem web_reindex_comp (W : Web C E) (f : C' ↪ C) (g : C'' ↪ C') :
    (W.reindex f).reindex g = W.reindex (g.trans f) := by
  ext p <;> rfl

/-- Regluing by the identity permutation leaves a web unchanged. -/
theorem web_reglue_one (W : Web C E) : W.reglue 1 = W := by
  ext p
  · by_cases hp : p ∈ Set.range W.out
    · obtain ⟨c, rfl⟩ := hp
      simpa only [Perm.one_apply] using Web.reglue_next_out W 1 c
    · exact Web.reglue_next_of_notMem W 1 hp
  · rfl

/-- Regluing is multiplicative in the boundary permutation. -/
theorem web_reglue_mul (W : Web C E) (θ₁ θ₂ : Perm C) :
    (W.reglue θ₁).reglue θ₂ = W.reglue (θ₁ * θ₂) := by
  ext p
  · by_cases hp : p ∈ Set.range W.out
    · obtain ⟨c, rfl⟩ := hp
      calc
        ((W.reglue θ₁).reglue θ₂).next (W.out c)
            = (W.reglue θ₁).next (W.out (θ₂ c)) := Web.reglue_next_out (W.reglue θ₁) θ₂ c
        _ = W.next (W.out (θ₁ (θ₂ c))) := Web.reglue_next_out W θ₁ (θ₂ c)
        _ = (W.reglue (θ₁ * θ₂)).next (W.out c) := (Web.reglue_next_out W (θ₁ * θ₂) c).symm
    · rw [Web.reglue_next_of_notMem (W.reglue θ₁) θ₂ hp,
        Web.reglue_next_of_notMem W θ₁ hp, Web.reglue_next_of_notMem W (θ₁ * θ₂) hp]
  · rfl

/-- Regluing by a permutation and its inverse restores the original web. -/
theorem web_reglue_inv_right (W : Web C E) (θ : Perm C) :
    (W.reglue θ).reglue θ⁻¹ = W := by
  rw [web_reglue_mul, mul_inv_cancel, web_reglue_one]

/-- Regluing by an inverse permutation and then the permutation restores the original web. -/
theorem web_reglue_inv_left (W : Web C E) (θ : Perm C) :
    (W.reglue θ⁻¹).reglue θ = W := by
  rw [web_reglue_mul, inv_mul_cancel, web_reglue_one]

/-- Adjoining a bare circle commutes with boundary reindexing. -/
theorem web_addCircle_reindex (W : Web C E) (f : C' ↪ C) :
    W.addCircle.reindex f = (W.reindex f).addCircle := by
  ext p <;> rfl

/-- Adjoining a bare circle commutes with boundary regluing. -/
theorem web_addCircle_reglue (W : Web C E) (θ : Perm C) :
    W.addCircle.reglue θ = (W.reglue θ).addCircle := by
  apply Web.ext
  · apply Perm.ext
    intro p
    cases p with
    | none =>
      have hn : (none : Option E) ∉ Set.range W.addCircle.out := by
        rintro ⟨c, hc⟩; exact Option.some_ne_none _ hc
      rw [Web.reglue_next_of_notMem W.addCircle θ hn]
      rfl
    | some p =>
      by_cases hp : p ∈ Set.range W.out
      · obtain ⟨c, rfl⟩ := hp
        calc
          (W.addCircle.reglue θ).next (some (W.out c))
              = W.addCircle.next (W.addCircle.out (θ c)) := Web.reglue_next_out W.addCircle θ c
          _ = some (W.next (W.out (θ c))) := rfl
          _ = some ((W.reglue θ).next (W.out c)) := congrArg some (Web.reglue_next_out W θ c).symm
          _ = (W.reglue θ).addCircle.next (some (W.out c)) := rfl
      · have hs : some p ∉ Set.range W.addCircle.out := by
          rintro ⟨c, hc⟩; exact hp ⟨c, Option.some_injective _ hc⟩
        rw [Web.reglue_next_of_notMem W.addCircle θ hs, Web.addCircle_next_some,
          Web.addCircle_next_some, Web.reglue_next_of_notMem W θ hp]
  · rfl

/-- Surgery on old arcs commutes with adjoining a bare circle. -/
theorem web_addCircle_surgery_some [DecidableEq E] (W : Web C E) (a b : E) :
    W.addCircle.surgery (some a) (some b) = (W.surgery a b).addCircle := by
  apply Web.ext
  · apply Perm.ext
    intro p
    cases p with
    | none =>
      simp [Web.surgery, Web.addCircle, Equiv.swap_apply_def]
    | some p =>
      simp only [Web.surgery_next, Web.addCircle_next_some, Equiv.swap_apply_def]
      split_ifs <;> simp_all
  · rfl

/-- Subdividing an arc commutes with boundary reindexing. -/
theorem web_subdivide_reindex [DecidableEq E] (W : Web C E) (a : E) (f : C' ↪ C) :
    (W.subdivide a).reindex f = (W.reindex f).subdivide a := by
  ext p <;> rfl

/-- Subdividing an arc commutes with boundary regluing. -/
theorem web_subdivide_reglue [DecidableEq E] (W : Web C E) (a : E) (θ : Perm C) :
    (W.subdivide a).reglue θ = (W.reglue θ).subdivide a := by
  apply Web.ext
  · apply Perm.ext
    intro p
    cases p with
    | none =>
      have hn : (none : Option E) ∉ Set.range (W.subdivide a).out := by
        rintro ⟨c, hc⟩; exact Option.some_ne_none _ hc
      rw [Web.reglue_next_of_notMem (W.subdivide a) θ hn]
      rfl
    | some p =>
      by_cases hp : p ∈ Set.range W.out
      · obtain ⟨c, rfl⟩ := hp
        calc
          ((W.subdivide a).reglue θ).next (some (W.out c))
              = (W.subdivide a).next ((W.subdivide a).out (θ c)) :=
                Web.reglue_next_out (W.subdivide a) θ c
          _ = swap (some a) none (some (W.next (W.out (θ c)))) := rfl
          _ = swap (some a) none (some ((W.reglue θ).next (W.out c))) := by
                rw [Web.reglue_next_out W θ c]
          _ = ((W.reglue θ).subdivide a).next (some (W.out c)) := rfl
      · have hs : some p ∉ Set.range (W.subdivide a).out := by
          rintro ⟨c, hc⟩; exact hp ⟨c, Option.some_injective _ hc⟩
        rw [Web.reglue_next_of_notMem (W.subdivide a) θ hs]
        simp only [Web.subdivide, Web.surgery_next, Web.addCircle_next_some,
          Web.reglue_next_of_notMem W θ hp]
  · rfl

end WebOperations

section MatrixAlgebra

set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false

variable {C E E' E'' E₁ E₂ E₁' E₂' : Type}
  {R : Type} [CommRing R] {P : Pigments R}

/-- The state projection of a web is idempotent. -/
theorem web_proj_idem [Fintype E] [DecidableEq E] (W : Web C E) :
    (W.proj : Matrix _ _ R) ⬝ W.proj = W.proj :=
  (supported_proj W).proj_mul

/-- The state projection is a symmetric matrix. -/
theorem web_proj_transpose [Fintype E] (W : Web C E) :
    (W.proj : Matrix _ _ R).transpose = W.proj :=
  Matrix.diagonal_transpose _

/-- Dot matrices are symmetric. -/
theorem web_dotMat_transpose [Invertible (2 : R)] [Fintype E]
    (W : Web C E) (p : E) : (W.dotMat P p).transpose = W.dotMat P p :=
  Matrix.diagonal_transpose _

/-- Saddle matrices are symmetric. -/
theorem web_saddleMat_transpose [Fintype E] (W : Web C E) (a b : E) :
    (W.saddleMat P a b).transpose = W.saddleMat P a b :=
  Matrix.diagonal_transpose _

/-- Reversing a death gives the birth of the same circle. -/
theorem web_deathMat_transpose (W : Web C E) :
    (W.deathMat P).transpose = W.birthMat P := rfl

/-- The saddle matrix is symmetric in its two arc endpoints. -/
theorem web_saddleMat_comm [Fintype E] (W : Web C E) (a b : E) :
    W.saddleMat P a b = W.saddleMat P b a := by
  apply congrArg Matrix.diagonal
  funext σ
  by_cases h : σ a = σ b
  · simp only [h, and_true]
  · have h' : σ b ≠ σ a := Ne.symm h
    simp only [chi_neg (fun hx : W.Adm σ ∧ σ a = σ b => h hx.2),
      chi_neg (fun hx : W.Adm σ ∧ σ b = σ a => h' hx.2), zero_mul]

/-- Negation preserves boundary support of matrices. -/
theorem supported_neg {W : Web C E} {W' : Web C E'} {M : Matrix (E → Bool) (E' → Bool) R}
    (hM : Supported W W' M) : Supported W W' (-M) := by
  intro σ τ h
  exact hM σ τ (fun hz => h (by rw [Matrix.neg_apply, hz, neg_zero]))

/-- Subtraction preserves boundary support of matrices. -/
theorem supported_sub {W : Web C E} {W' : Web C E'} {M N : Matrix (E → Bool) (E' → Bool) R}
    (hM : Supported W W' M) (hN : Supported W W' N) : Supported W W' (M - N) := by
  intro σ τ h
  by_cases h' : M σ τ = 0
  · exact supported_neg hN σ τ (by
      rw [Matrix.neg_apply]
      rwa [Matrix.sub_apply, h', zero_sub] at h)
  · exact hM σ τ h'

/-- Finite sums preserve boundary support of matrices. -/
theorem supported_sum {ι : Type*} {W : Web C E} {W' : Web C E'}
    (s : Finset ι) (M : ι → Matrix (E → Bool) (E' → Bool) R)
    (hM : ∀ i ∈ s, Supported W W' (M i)) : Supported W W' (∑ i ∈ s, M i) := by
  intro σ τ h
  rw [Matrix.sum_apply] at h
  obtain ⟨i, hi, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  exact hM i hi σ τ hne

/-- Tensor product with zero on the left vanishes. -/
theorem tmul_zero_left (N : Matrix (E₂ → Bool) (E₂' → Bool) R) :
    Web.tmul (0 : Matrix (E₁ → Bool) (E₁' → Bool) R) N = 0 := by
  ext σ τ; simp [Web.tmul_apply]

/-- Tensor product with zero on the right vanishes. -/
theorem tmul_zero_right (M : Matrix (E₁ → Bool) (E₁' → Bool) R) :
    Web.tmul M (0 : Matrix (E₂ → Bool) (E₂' → Bool) R) = 0 := by
  ext σ τ; simp [Web.tmul_apply]

/-- Scalar multiplication pulls out of the left tensor factor. -/
theorem tmul_smul_left {k : Type} [CommRing k] [Algebra k R] (a : k)
    (M : Matrix (E₁ → Bool) (E₁' → Bool) R) (N : Matrix (E₂ → Bool) (E₂' → Bool) R) :
    Web.tmul (a • M) N = a • Web.tmul M N := by
  ext σ τ; simp only [Web.tmul_apply, Matrix.smul_apply, smul_mul_assoc]

/-- Scalar multiplication pulls out of the right tensor factor. -/
theorem tmul_smul_right {k : Type} [CommRing k] [Algebra k R] (a : k)
    (M : Matrix (E₁ → Bool) (E₁' → Bool) R) (N : Matrix (E₂ → Bool) (E₂' → Bool) R) :
    Web.tmul M (a • N) = a • Web.tmul M N := by
  ext σ τ; simp only [Web.tmul_apply, Matrix.smul_apply, mul_smul_comm]

/-- Negation pulls out of the left tensor factor. -/
theorem tmul_neg_left (M : Matrix (E₁ → Bool) (E₁' → Bool) R)
    (N : Matrix (E₂ → Bool) (E₂' → Bool) R) :
    Web.tmul (-M) N = -Web.tmul M N := by
  ext σ τ; simp [Web.tmul_apply]

/-- Negation pulls out of the right tensor factor. -/
theorem tmul_neg_right (M : Matrix (E₁ → Bool) (E₁' → Bool) R)
    (N : Matrix (E₂ → Bool) (E₂' → Bool) R) :
    Web.tmul M (-N) = -Web.tmul M N := by
  ext σ τ; simp [Web.tmul_apply]

/-- Subtraction distributes across the left tensor factor. -/
theorem sub_tmul (M M' : Matrix (E₁ → Bool) (E₁' → Bool) R)
    (N : Matrix (E₂ → Bool) (E₂' → Bool) R) :
    Web.tmul (M - M') N = Web.tmul M N - Web.tmul M' N := by
  ext σ τ; simp [Web.tmul_apply, sub_mul]

/-- Subtraction distributes across the right tensor factor. -/
theorem tmul_sub (M : Matrix (E₁ → Bool) (E₁' → Bool) R)
    (N N' : Matrix (E₂ → Bool) (E₂' → Bool) R) :
    Web.tmul M (N - N') = Web.tmul M N - Web.tmul M N' := by
  ext σ τ; simp [Web.tmul_apply, mul_sub]

/-- Transposing a disjoint union transposes both factors. -/
theorem tmul_transpose (M : Matrix (E₁ → Bool) (E₁' → Bool) R)
    (N : Matrix (E₂ → Bool) (E₂' → Bool) R) :
    (Web.tmul M N).transpose = Web.tmul M.transpose N.transpose := by
  ext σ τ; rfl

/-- Dots on any two arcs of a web commute. -/
theorem dotMat_comm [Invertible (2 : R)] [Fintype E] [DecidableEq E]
    (W : Web C E) (p q : E) :
    W.dotMat P p ⬝ W.dotMat P q = W.dotMat P q ⬝ W.dotMat P p := by
  ext σ τ
  simp only [Web.dotMat, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply]
  by_cases h : σ = τ
  · subst h; simp only [ite_true]; ring
  · simp [h]

/-- Left multiplication by the state projection preserves a dot matrix. -/
theorem proj_mul_dotMat [Invertible (2 : R)] [Fintype E] [DecidableEq E]
    (W : Web C E) (p : E) : W.proj ⬝ W.dotMat P p = W.dotMat P p :=
  (supported_dotMat P W p).proj_mul

/-- Right multiplication by the state projection preserves a dot matrix. -/
theorem dotMat_mul_proj [Invertible (2 : R)] [Fintype E] [DecidableEq E]
    (W : Web C E) (p : E) : W.dotMat P p ⬝ W.proj = W.dotMat P p :=
  (supported_dotMat P W p).mul_proj

/-- Relabeling by the identity equivalence gives the state projection. -/
theorem relabelMat_refl [Fintype E] [DecidableEq E] (W : Web C E) :
    (W.relabelMat (Equiv.refl E) : Matrix _ _ R) = W.proj := by
  ext σ τ
  by_cases h : σ = τ
  · subst h
    simp [Web.relabelMat, proj_apply_self]
  · simp [Web.relabelMat, proj_apply_ne W h, chi_neg, Ne.symm h]

/-- Relabeling matrices compose compatibly with equivalence composition. -/
theorem relabelMat_comp [Fintype E'] [DecidableEq E']
    (W : Web C E) (e₁ : E ≃ E') (e₂ : E' ≃ E'') :
    (W.relabelMat e₁ : Matrix _ _ R) ⬝ (W.relabel e₁).relabelMat e₂ =
      W.relabelMat (e₁.trans e₂) := by
  ext σ υ
  rw [mul_relabelMat_apply]
  change (chi (W.Adm σ ∧ (υ ∘ e₂) ∘ e₁ = σ) : R) * chi ((W.relabel e₁).Adm (υ ∘ e₂)) =
    chi (W.Adm σ ∧ υ ∘ e₁.trans e₂ = σ)
  rw [chi_mul_chi, relabel_adm]
  apply chi_congr
  constructor
  · rintro ⟨⟨hA, heq⟩, _⟩
    exact ⟨hA, heq⟩
  · rintro ⟨hA, heq⟩
    have hcomp : (υ ∘ e₂) ∘ e₁ = σ := heq
    exact ⟨⟨hA, hcomp⟩, by rwa [hcomp]⟩

/-- Dots slide across relabeling matrices. -/
theorem relabelMat_mul_dotMat [Invertible (2 : R)] [Fintype E] [DecidableEq E]
    [Fintype E'] [DecidableEq E'] (W : Web C E) (e : E ≃ E') (p : E) :
    W.relabelMat e ⬝ (W.relabel e).dotMat P (e p) = W.dotMat P p ⬝ W.relabelMat e := by
  ext σ τ
  rw [Web.dotMat, Web.dotMat, Matrix.mul_diagonal, Matrix.diagonal_mul]
  change (chi (W.Adm σ ∧ τ ∘ e = σ) : R) * (chi ((W.relabel e).Adm τ) * P.dot (e p) τ) =
    (chi (W.Adm σ) * P.dot p σ) * chi (W.Adm σ ∧ τ ∘ e = σ)
  by_cases h : W.Adm σ ∧ τ ∘ e = σ
  · have hA : (W.relabel e).Adm τ := (relabel_adm e).mpr (h.2.symm ▸ h.1)
    have hdot : P.dot (e p) τ = P.dot p σ := by
      simp only [Pigments.dot, ← congrFun h.2 p, Function.comp_apply]
    rw [chi_pos h, chi_pos hA, chi_pos h.1, hdot]
    ring
  · rw [chi_neg h, zero_mul, mul_zero]

/-- A dot on an existing arc slides freely across a subdivision cylinder. -/
theorem insertMat_mul_dotMat_some [Invertible (2 : R)] [Fintype E] [DecidableEq E]
    (W : Web C E) (a p : E) :
    W.insertMat a ⬝ (W.subdivide a).dotMat P (some p) = W.dotMat P p ⬝ W.insertMat a := by
  ext σ τ
  rw [Web.dotMat, Web.dotMat, Matrix.mul_diagonal, Matrix.diagonal_mul]
  change (chi (W.Adm σ ∧ τ = extend (σ a) σ) : R) *
      (chi ((W.subdivide a).Adm τ) * P.dot (some p) τ) =
    (chi (W.Adm σ) * P.dot p σ) * chi (W.Adm σ ∧ τ = extend (σ a) σ)
  by_cases h : W.Adm σ ∧ τ = extend (σ a) σ
  · obtain ⟨hA, rfl⟩ := h
    have hsub : (W.subdivide a).Adm (extend (σ a) σ) := (subdivide_adm W a _).mpr ⟨hA, rfl⟩
    have hdot : P.dot (some p) (extend (σ a) σ) = P.dot p σ := by
      simp [Pigments.dot, Web.extend]
    rw [chi_pos ⟨hA, rfl⟩, chi_pos hsub, chi_pos hA, hdot]
    ring
  · rw [chi_neg h, zero_mul, mul_zero]

/-- A dot on the newly inserted subdivision arc slides to a dot on the adjacent arc `a`. -/
theorem insertMat_mul_dotMat_none [Invertible (2 : R)] [Fintype E] [DecidableEq E]
    (W : Web C E) (a : E) :
    W.insertMat a ⬝ (W.subdivide a).dotMat P none = W.dotMat P a ⬝ W.insertMat a := by
  ext σ τ
  rw [Web.dotMat, Web.dotMat, Matrix.mul_diagonal, Matrix.diagonal_mul]
  change (chi (W.Adm σ ∧ τ = extend (σ a) σ) : R) *
      (chi ((W.subdivide a).Adm τ) * P.dot none τ) =
    (chi (W.Adm σ) * P.dot a σ) * chi (W.Adm σ ∧ τ = extend (σ a) σ)
  by_cases h : W.Adm σ ∧ τ = extend (σ a) σ
  · obtain ⟨hA, rfl⟩ := h
    have hsub : (W.subdivide a).Adm (extend (σ a) σ) := (subdivide_adm W a _).mpr ⟨hA, rfl⟩
    have hdot : P.dot none (extend (σ a) σ) = P.dot a σ := by
      simp [Pigments.dot, Web.extend_none]
    rw [chi_pos ⟨hA, rfl⟩, chi_pos hsub, chi_pos hA, hdot]
    ring
  · rw [chi_neg h, zero_mul, mul_zero]

/-- Negation preserves the foam lattice. -/
theorem isFoam_neg [Invertible (2 : R)] {k : Type} [CommRing k] [Algebra k R]
    [Fintype E] [DecidableEq E] [Fintype E'] [DecidableEq E']
    {W : Web C E} {W' : Web C E'} {d : ℤ}
    {M : Matrix (E → Bool) (E' → Bool) R} (h : IsFoam P k W W' d M) :
    IsFoam P k W W' d (-M) :=
  (foamSub P k W W' d).neg_mem h

/-- Subtraction preserves the foam lattice. -/
theorem isFoam_sub [Invertible (2 : R)] {k : Type} [CommRing k] [Algebra k R]
    [Fintype E] [DecidableEq E] [Fintype E'] [DecidableEq E']
    {W : Web C E} {W' : Web C E'} {d : ℤ}
    {M N : Matrix (E → Bool) (E' → Bool) R} (hM : IsFoam P k W W' d M)
    (hN : IsFoam P k W W' d N) : IsFoam P k W W' d (M - N) :=
  (foamSub P k W W' d).sub_mem hM hN

/-- Finite sums preserve the foam lattice. -/
theorem isFoam_sum [Invertible (2 : R)] {k : Type} [CommRing k] [Algebra k R]
    [Fintype E] [DecidableEq E] [Fintype E'] [DecidableEq E']
    {ι : Type*} {W : Web C E} {W' : Web C E'} {d : ℤ}
    (s : Finset ι) (M : ι → Matrix (E → Bool) (E' → Bool) R)
    (hM : ∀ i ∈ s, IsFoam P k W W' d (M i)) : IsFoam P k W W' d (∑ i ∈ s, M i) :=
  (foamSub P k W W' d).sum_mem hM

/-- The `n`-th power of a dot matrix on an arc `p`, starting from the web projection. -/
def dotMatPow [Invertible (2 : R)] [Fintype E] [DecidableEq E]
    (P : Pigments R) (W : Web C E) (p : E) : ℕ → Matrix (E → Bool) (E → Bool) R
  | 0 => W.proj
  | n + 1 => dotMatPow P W p n ⬝ W.dotMat P p

@[simp] theorem dotMatPow_zero [Invertible (2 : R)] [Fintype E] [DecidableEq E]
    (W : Web C E) (p : E) : dotMatPow P W p 0 = W.proj := rfl

@[simp] theorem dotMatPow_one [Invertible (2 : R)] [Fintype E] [DecidableEq E]
    (W : Web C E) (p : E) : dotMatPow P W p 1 = W.dotMat P p :=
  proj_mul_dotMat W p

theorem dotMatPow_succ [Invertible (2 : R)] [Fintype E] [DecidableEq E]
    (W : Web C E) (p : E) (n : ℕ) :
    dotMatPow P W p (n + 1) = dotMatPow P W p n ⬝ W.dotMat P p := rfl

/-- Any `n`-fold dot power lies in the degree `2n` foam lattice. -/
theorem isFoam_dotMatPow [Invertible (2 : R)] {k : Type} [CommRing k] [Algebra k R]
    [Fintype E] [DecidableEq E] (W : Web C E) (p : E) (n : ℕ) :
    IsFoam P k W W (2 * (n : ℤ)) (dotMatPow P W p n) := by
  induction n with
  | zero =>
    exact (IsFoam.id (P := P) (k := k) W).of_eq (by simp)
  | succ n ih =>
    exact (ih.comp (IsFoam.dot W p)).of_eq (by push_cast; ring)

end MatrixAlgebra

section FoamCatGeneratorsAndPlanar

variable {C C' C'' C₁ C₂ : Type}
  {R : Type} [CommRing R] [Invertible (2 : R)]
  {k : Type} [CommRing k] [Algebra k R] {P : Pigments R}

/-- A single dot on arc `p` as a morphism `X ⟶ X.shiftBy 2` in `FoamCat`. -/
def dotHom (X : FoamCat P k C) (p : X.E) : X ⟶ X.shiftBy 2 :=
  FoamCat.homMk (X.web.dotMat P p)
    ((IsFoam.dot X.web p).of_eq (by change (2 : ℤ) = X.shift + 2 - X.shift; omega))

@[simp] theorem dotHom_val (X : FoamCat P k C) (p : X.E) :
    (dotHom X p).val = X.web.dotMat P p := rfl

/-- The degree-four parameter `T` as a morphism `X ⟶ X.shiftBy 4` in `FoamCat`. -/
def teeHom (X : FoamCat P k C) : X ⟶ X.shiftBy 4 :=
  FoamCat.homMk (P.teeVal • X.web.proj)
    ((IsFoam.parameter P X.web).of_eq (by change (4 : ℤ) = X.shift + 4 - X.shift; omega))

@[simp] theorem teeHom_val (X : FoamCat P k C) :
    (teeHom X).val = P.teeVal • X.web.proj := rfl

/-- Explicit matrix-identity isomorphism `(X.shiftBy m).shiftBy n ≅ X.shiftBy (m + n)`. -/
def shiftByAddIso (X : FoamCat P k C) (m n : ℤ) :
    (X.shiftBy m).shiftBy n ≅ X.shiftBy (m + n) where
  hom := FoamCat.homMk X.web.proj
    ((IsFoam.id X.web).of_eq (by change (0 : ℤ) = X.shift + (m + n) - (X.shift + m + n); omega))
  inv := FoamCat.homMk X.web.proj
    ((IsFoam.id X.web).of_eq (by change (0 : ℤ) = X.shift + m + n - (X.shift + (m + n)); omega))
  hom_inv_id := FoamCat.hom_ext (web_proj_idem X.web)
  inv_hom_id := FoamCat.hom_ext (web_proj_idem X.web)

omit [Invertible (2 : R)] [CommRing k] [Algebra k R] in
/-- `FoamCat.shiftBy` and `FoamCat.shiftObj` are definitionally equal. -/
theorem shiftBy_eq_shiftObj (X : FoamCat P k C) (n : ℤ) :
    X.shiftBy n = FoamCat.shiftObj X n := rfl

/-- Two dots on the same arc equal the degree-four parameter morphism `teeHom`. -/
theorem dotHom_comp_dotHom (X : FoamCat P k C) (p : X.E) :
    dotHom X p ≫ dotHom (X.shiftBy 2) p ≫ (shiftByAddIso X 2 2).hom = teeHom X := by
  apply FoamCat.hom_ext
  change X.web.dotMat P p ⬝ (X.web.dotMat P p ⬝ X.web.proj) = P.teeVal • X.web.proj
  rw [dotMat_mul_proj, Web.dotMat_mul_dotMat]

/-- The matrix value of two consecutive dots on the same arc is `P.teeVal • X.web.proj`. -/
theorem dotHom_comp_dotHom_val (X : FoamCat P k C) (p : X.E) :
    (dotHom X p ≫ dotHom (X.shiftBy 2) p).val = P.teeVal • X.web.proj :=
  Web.dotMat_mul_dotMat P X.web p

/-- Dots on two arcs of `X` commute in `FoamCat`. -/
theorem dotHom_comm (X : FoamCat P k C) (p q : X.E) :
    dotHom X p ≫ dotHom (X.shiftBy 2) q = dotHom X q ≫ dotHom (X.shiftBy 2) p :=
  FoamCat.hom_ext (dotMat_comm X.web p q)

/-- The subdivision isomorphism slides dots on old arcs cleanly. -/
theorem subdivisionIso_dot_some (X : FoamCat P k C) (a p : X.E) :
    (X.subdivisionIso a).hom ≫ dotHom (X.subdivide a) (some p) =
      dotHom X p ≫ ((X.shiftBy 2).subdivisionIso a).hom :=
  FoamCat.hom_ext (insertMat_mul_dotMat_some X.web a p)

/-- The subdivision isomorphism identifies a dot on the new arc with a dot on `a`. -/
theorem subdivisionIso_dot_none (X : FoamCat P k C) (a : X.E) :
    (X.subdivisionIso a).hom ≫ dotHom (X.subdivide a) none =
      dotHom X a ≫ ((X.shiftBy 2).subdivisionIso a).hom :=
  FoamCat.hom_ext (insertMat_mul_dotMat_none X.web a)

/-- The relabeling isomorphism slides dots along the arc equivalence. -/
theorem relabelIso_dot {E' : Type} [Fintype E'] [DecidableEq E'] (X : FoamCat P k C)
    (e : X.E ≃ E') (p : X.E) :
    (X.relabelIso e).hom ≫ dotHom (X.relabel e) (e p) =
      dotHom X p ≫ ((X.shiftBy 2).relabelIso e).hom :=
  FoamCat.hom_ext (relabelMat_mul_dotMat X.web e p)

/-- Boundary reindexing is `k`-linear on foam morphisms. -/
theorem reindex_map_smul (f : C' ↪ C) {X Y : FoamCat P k C} (a : k) (φ : X ⟶ Y) :
    (FoamCat.reindex f).map (a • φ) = a • (FoamCat.reindex f).map φ :=
  FoamCat.hom_ext (Matrix.mul_smul _ a φ.val)

/-- Boundary regluing is `k`-linear on foam morphisms. -/
theorem reglue_map_smul (θ : Perm C) {X Y : FoamCat P k C} (a : k) (φ : X ⟶ Y) :
    (FoamCat.reglue θ).map (a • φ) = a • (FoamCat.reglue θ).map φ := rfl

/-- Disjoint union of foam morphisms is `k`-linear in the left argument. -/
theorem tensorHom_smul_left {X X' : FoamCat P k C₁} {Y Y' : FoamCat P k C₂}
    (a : k) (φ : X ⟶ X') (ψ : Y ⟶ Y') :
    FoamCat.tensorHom (a • φ) ψ = a • FoamCat.tensorHom φ ψ :=
  FoamCat.hom_ext (tmul_smul_left a φ.val ψ.val)

/-- Disjoint union of foam morphisms is `k`-linear in the right argument. -/
theorem tensorHom_smul_right {X X' : FoamCat P k C₁} {Y Y' : FoamCat P k C₂}
    (a : k) (φ : X ⟶ X') (ψ : Y ⟶ Y') :
    FoamCat.tensorHom φ (a • ψ) = a • FoamCat.tensorHom φ ψ :=
  FoamCat.hom_ext (tmul_smul_right a φ.val ψ.val)

/-- Disjoint union with a zero morphism on the left vanishes. -/
theorem tensorHom_zero_left {X X' : FoamCat P k C₁} {Y Y' : FoamCat P k C₂}
    (ψ : Y ⟶ Y') : FoamCat.tensorHom (0 : X ⟶ X') ψ = 0 :=
  FoamCat.hom_ext (tmul_zero_left ψ.val)

/-- Disjoint union with a zero morphism on the right vanishes. -/
theorem tensorHom_zero_right {X X' : FoamCat P k C₁} {Y Y' : FoamCat P k C₂}
    (φ : X ⟶ X') : FoamCat.tensorHom φ (0 : Y ⟶ Y') = 0 :=
  FoamCat.hom_ext (tmul_zero_right φ.val)

/-- Disjoint union respects composition via the interchange law. -/
theorem tensorHom_comp {X X' X'' : FoamCat P k C₁} {Y Y' Y'' : FoamCat P k C₂}
    (φ : X ⟶ X') (φ' : X' ⟶ X'') (ψ : Y ⟶ Y') (ψ' : Y' ⟶ Y'') :
    FoamCat.tensorHom (φ ≫ φ') (ψ ≫ ψ') =
      FoamCat.tensorHom φ ψ ≫ FoamCat.tensorHom φ' ψ' :=
  FoamCat.hom_ext (Web.tmul_mul_tmul φ.val ψ.val φ'.val ψ'.val).symm

/-- Regluing by `1` is equal on objects to the identity. -/
theorem reglue_one_obj (X : FoamCat P k C) :
    (FoamCat.reglue (1 : Perm C)).obj X = X := by
  cases X
  dsimp [FoamCat.reglue]
  rw [web_reglue_one]

/-- Regluing is multiplicative on objects. -/
theorem reglue_mul_obj (θ₁ θ₂ : Perm C) (X : FoamCat P k C) :
    (FoamCat.reglue θ₂).obj ((FoamCat.reglue θ₁).obj X) =
      (FoamCat.reglue (θ₁ * θ₂)).obj X := by
  cases X
  dsimp [FoamCat.reglue]
  rw [web_reglue_mul]

/-- Regluing by `θ` followed by `θ⁻¹` restores every object. -/
theorem reglue_inv_obj (θ : Perm C) (X : FoamCat P k C) :
    (FoamCat.reglue θ⁻¹).obj ((FoamCat.reglue θ).obj X) = X := by
  rw [reglue_mul_obj, mul_inv_cancel, reglue_one_obj]

/-- Matrix-identity isomorphism `(FoamCat.reglue θ⁻¹).obj ((FoamCat.reglue θ).obj X) ≅ X`. -/
def reglueInvObjIso (θ : Perm C) (X : FoamCat P k C) :
    (FoamCat.reglue θ⁻¹).obj ((FoamCat.reglue θ).obj X) ≅ X where
  hom := FoamCat.homMk X.web.proj (by
    change IsFoam P k ((X.web.reglue θ).reglue θ⁻¹) X.web (X.shift - X.shift) X.web.proj
    rw [web_reglue_inv_right, sub_self]
    exact IsFoam.id X.web)
  inv := FoamCat.homMk X.web.proj (by
    change IsFoam P k X.web ((X.web.reglue θ).reglue θ⁻¹) (X.shift - X.shift) X.web.proj
    rw [web_reglue_inv_right, sub_self]
    exact IsFoam.id X.web)
  hom_inv_id := FoamCat.hom_ext (by
    change X.web.proj ⬝ X.web.proj = ((X.web.reglue θ).reglue θ⁻¹).proj
    rw [web_reglue_inv_right, web_proj_idem])
  inv_hom_id := FoamCat.hom_ext (web_proj_idem X.web)

/-- Natural isomorphism `FoamCat.reglue θ ⋙ FoamCat.reglue θ⁻¹ ≅ 𝟭`. -/
def reglueCompInvIso (θ : Perm C) :
    FoamCat.reglue (P := P) (k := k) θ ⋙ FoamCat.reglue θ⁻¹ ≅ 𝟭 (FoamCat P k C) :=
  NatIso.ofComponents (reglueInvObjIso θ) fun {X Y} φ => by
    apply FoamCat.hom_ext
    change φ.val ⬝ Y.web.proj = X.web.proj ⬝ φ.val
    rw [φ.property.supported.mul_proj, φ.property.supported.proj_mul]

/-- Natural isomorphism `FoamCat.reglue θ⁻¹ ⋙ FoamCat.reglue θ ≅ 𝟭`. -/
def reglueInvCompIso (θ : Perm C) :
    FoamCat.reglue (P := P) (k := k) θ⁻¹ ⋙ FoamCat.reglue θ ≅ 𝟭 (FoamCat P k C) :=
  NatIso.ofComponents
    (fun X =>
      { hom := FoamCat.homMk X.web.proj (by
          change IsFoam P k ((X.web.reglue θ⁻¹).reglue θ) X.web (X.shift - X.shift) X.web.proj
          rw [web_reglue_inv_left, sub_self]
          exact IsFoam.id X.web)
        inv := FoamCat.homMk X.web.proj (by
          change IsFoam P k X.web ((X.web.reglue θ⁻¹).reglue θ) (X.shift - X.shift) X.web.proj
          rw [web_reglue_inv_left, sub_self]
          exact IsFoam.id X.web)
        hom_inv_id := FoamCat.hom_ext (by
          change X.web.proj ⬝ X.web.proj = ((X.web.reglue θ⁻¹).reglue θ).proj
          rw [web_reglue_inv_left, web_proj_idem])
        inv_hom_id := FoamCat.hom_ext (web_proj_idem X.web) })
    fun {X Y} φ => by
      apply FoamCat.hom_ext
      change φ.val ⬝ Y.web.proj = X.web.proj ⬝ φ.val
      rw [φ.property.supported.mul_proj, φ.property.supported.proj_mul]

/-- Boundary regluing `FoamCat.reglue θ` is a categorical equivalence of `FoamCat P k C`. -/
def reglueEquivalence (θ : Perm C) : FoamCat P k C ≌ FoamCat P k C where
  functor := FoamCat.reglue θ
  inverse := FoamCat.reglue θ⁻¹
  unitIso := (reglueCompInvIso θ).symm
  counitIso := reglueInvCompIso θ
  functor_unitIso_comp X := by
    apply FoamCat.hom_ext
    change X.web.proj ⬝ (X.web.reglue θ).proj = (X.web.reglue θ).proj
    rw [Web.reglue_proj, web_proj_idem]

/-- Reindexing along the identity embedding is equal on objects to the identity. -/
theorem reindex_id_obj (X : FoamCat P k C) :
    (FoamCat.reindex (Function.Embedding.refl C)).obj X = X := by
  cases X
  rfl

/-- Reindexing composes strictly on objects. -/
theorem reindex_comp_obj (f : C' ↪ C) (g : C'' ↪ C') (X : FoamCat P k C) :
    (FoamCat.reindex g).obj ((FoamCat.reindex f).obj X) =
      (FoamCat.reindex (g.trans f)).obj X := by
  cases X
  rfl

/-- Every foam object is canonically isomorphic to its small `FinWeb` representative via
`relabelIso` (bridging `Subdivision` and `Small`). -/
def finWebIso (X : FoamCat P k C) : X ≅ (FinWeb.ofFoam X).toFoam P k :=
  X.relabelIso (Fintype.equivFin X.E)

/-- The forward morphism of `finWebIso` is the relabeling matrix for `Fintype.equivFin X.E`. -/
theorem finWebIso_hom_val (X : FoamCat P k C) :
    (finWebIso X).hom.val = X.web.relabelMat (Fintype.equivFin X.E) := rfl

/-- The inverse morphism of `finWebIso` is the transpose relabeling matrix. -/
theorem finWebIso_inv_val (X : FoamCat P k C) :
    (finWebIso X).inv.val = (X.web.relabelMat (Fintype.equivFin X.E)).transpose := rfl

omit [Invertible (2 : R)] [CommRing k] [Algebra k R] in
/-- Every `FinWeb` object has arc type `Fin W.size` with cardinality `W.size`. -/
theorem finWeb_toFoam_card (W : FinWeb C) :
    Fintype.card (W.toFoam P k).E = W.size := Fintype.card_fin W.size

omit [Invertible (2 : R)] [CommRing k] [Algebra k R] in
/-- The small finite-web code of any foam object preserves arc cardinality and shift. -/
theorem finWeb_ofFoam_spec (X : FoamCat P k C) :
    (FinWeb.ofFoam X).size = Fintype.card X.E ∧
      (FinWeb.ofFoam X).shift = X.shift :=
  ⟨rfl, rfl⟩

/-- Subdivision commutes with reindexing on foam objects. -/
theorem reindex_subdivide_obj (f : C' ↪ C) (X : FoamCat P k C) (a : X.E) :
    (FoamCat.reindex f).obj (X.subdivide a) = ((FoamCat.reindex f).obj X).subdivide a := by
  cases X; rfl

/-- Subdivision commutes with regluing on foam objects. -/
theorem reglue_subdivide_obj (θ : Perm C) (X : FoamCat P k C) (a : X.E) :
    (FoamCat.reglue θ).obj (X.subdivide a) = ((FoamCat.reglue θ).obj X).subdivide a := by
  cases X
  dsimp [FoamCat.reglue, FoamCat.subdivide]
  rw [web_subdivide_reglue]

omit [Invertible (2 : R)] [CommRing k] [Algebra k R] in
/-- Subdivision commutes with quantum shift on foam objects. -/
theorem shift_subdivide_obj (n : ℤ) (X : FoamCat P k C) (a : X.E) :
    FoamCat.shiftObj (X.subdivide a) n = (FoamCat.shiftObj X n).subdivide a := rfl

/-- Subdivision isomorphism is preserved by `FoamCat.reindex` on underlying matrices. -/
theorem reindex_subdivisionIso_hom_val (f : C' ↪ C) (X : FoamCat P k C) (a : X.E) :
    ((FoamCat.reindex f).map (X.subdivisionIso a).hom).val =
      (((FoamCat.reindex f).obj X).subdivisionIso a).hom.val := by
  change (X.web.reindex f).proj ⬝ X.web.insertMat a = (X.web.reindex f).insertMat a
  ext σ τ
  rw [Web.proj, Matrix.diagonal_mul, Web.insertMat, Web.insertMat, chi_mul_chi]
  apply chi_congr
  constructor
  · rintro ⟨h1, _, h3⟩; exact ⟨h1, h3⟩
  · rintro ⟨h1, h3⟩; exact ⟨h1, ((Web.reindex_adm f).1 h1).1, h3⟩

/-- Subdivision isomorphism is preserved by `FoamCat.reglue` on underlying matrices. -/
theorem reglue_subdivisionIso_hom_val (θ : Perm C) (X : FoamCat P k C) (a : X.E) :
    ((FoamCat.reglue θ).map (X.subdivisionIso a).hom).val =
      (((FoamCat.reglue θ).obj X).subdivisionIso a).hom.val := by
  change X.web.insertMat a = (X.web.reglue θ).insertMat a
  ext σ τ
  exact chi_congr (by rw [Web.reglue_adm])

/-- Package 1: Web state spaces, supported matrix algebra, planar canopolis operations,
subdivision/relabeling cylinders, and canonical small `FinWeb` representatives
(bridging `Web`, `Foam`, `Planar`, `Subdivision`, `Small`). -/
structure WebPlanarSubdivisionPackage
    (R : Type) [CommRing R] [Invertible (2 : R)]
    (k : Type) [CommRing k] [Algebra k R]
    (P : Pigments R) (C : Type) : Type 1 where
  /-- Canonical isomorphism of every foam object with its small `FinWeb` representative. -/
  finWebRepr : ∀ (X : FoamCat P k C), X ≅ (FinWeb.ofFoam X).toFoam P k
  /-- Boundary regluing equivalence for every permutation `θ : Perm C`. -/
  reglueEquiv : Perm C → (FoamCat P k C ≌ FoamCat P k C)
  /-- Dot-squared equals the degree-four parameter `T` on every web object. -/
  dot_sq_eq_tee : ∀ (X : FoamCat P k C) (p : X.E),
    dotHom X p ≫ dotHom (X.shiftBy 2) p ≫ (shiftByAddIso X 2 2).hom = teeHom X
  /-- Dots on any two arcs of a web commute. -/
  dot_comm : ∀ (X : FoamCat P k C) (p q : X.E),
    dotHom X p ≫ dotHom (X.shiftBy 2) q = dotHom X q ≫ dotHom (X.shiftBy 2) p
  /-- Subdivision cylinders exist and slide dots from both old and new arcs. -/
  subdivision_dot_slide : ∀ (X : FoamCat P k C) (a p : X.E),
    (X.subdivisionIso a).hom ≫ dotHom (X.subdivide a) (some p) =
      dotHom X p ≫ ((X.shiftBy 2).subdivisionIso a).hom ∧
    (X.subdivisionIso a).hom ≫ dotHom (X.subdivide a) none =
      dotHom X a ≫ ((X.shiftBy 2).subdivisionIso a).hom
  /-- Disjoint union satisfies the interchange law. -/
  tensor_interchange : ∀ {C₁ C₂ : Type} {X X' X'' : FoamCat P k C₁}
    {Y Y' Y'' : FoamCat P k C₂} (φ : X ⟶ X') (φ' : X' ⟶ X'')
    (ψ : Y ⟶ Y') (ψ' : Y' ⟶ Y''),
    FoamCat.tensorHom (φ ≫ φ') (ψ ≫ ψ') =
      FoamCat.tensorHom φ ψ ≫ FoamCat.tensorHom φ' ψ'

/-- Constructive builder for `WebPlanarSubdivisionPackage`. -/
def WebPlanarSubdivisionPackage.build
    (R : Type) [CommRing R] [Invertible (2 : R)]
    (k : Type) [CommRing k] [Algebra k R]
    (P : Pigments R) (C : Type) : WebPlanarSubdivisionPackage R k P C where
  finWebRepr := finWebIso
  reglueEquiv := reglueEquivalence
  dot_sq_eq_tee := dotHom_comp_dotHom
  dot_comm := dotHom_comm
  subdivision_dot_slide X a p := ⟨subdivisionIso_dot_some X a p, subdivisionIso_dot_none X a⟩
  tensor_interchange := tensorHom_comp

end FoamCatGeneratorsAndPlanar

/-! ## Section 2: Local Foam Calculus — Sphere Relations, Neck Cutting, Delooping,
Circle Elimination, and Functorial Gaussian Elimination -/

section ArbitraryPowerDotsAndSpheres

variable {C E : Type} {R : Type} [CommRing R] [Invertible (2 : R)]
  {P : Pigments R} [Fintype E] [DecidableEq E]

/-- An even power of a dot matrix on arc `p` equals `T^m` times the state projection. -/
theorem dotMatPow_even (W : Web C E) (p : E) (m : ℕ) :
    dotMatPow P W p (2 * m) = (P.teeVal ^ m) • W.proj := by
  induction m with
  | zero =>
    simp [dotMatPow_zero]
  | succ m ih =>
    have h2 : 2 * (m + 1) = 2 * m + 1 + 1 := by omega
    rw [h2, dotMatPow_succ, dotMatPow_succ, ih, Matrix.smul_mul, Matrix.smul_mul,
      Matrix.mul_assoc, Web.dotMat_mul_dotMat, Matrix.mul_smul, web_proj_idem, smul_smul,
      pow_succ]

/-- An odd power of a dot matrix on arc `p` equals `T^m` times a single dot matrix. -/
theorem dotMatPow_odd (W : Web C E) (p : E) (m : ℕ) :
    dotMatPow P W p (2 * m + 1) = (P.teeVal ^ m) • W.dotMat P p := by
  rw [dotMatPow_succ, dotMatPow_even, Matrix.smul_mul, proj_mul_dotMat]

/-- A sphere with any even number `2m` of dots evaluates to zero. -/
theorem sphere_eval_even (W : Web C E) (m : ℕ) :
    (W.birthMat P ⬝ dotMatPow P W.addCircle none (2 * m)) ⬝ W.deathMat P = 0 := by
  rw [dotMatPow_even, Matrix.mul_smul, (supported_birthMat P W).mul_proj, Matrix.smul_mul,
    Web.birthMat_mul_deathMat, smul_zero]

/-- A sphere with any odd number `2m + 1` of dots evaluates to `T^m` times the identity. -/
theorem sphere_eval_odd (W : Web C E) (m : ℕ) :
    (W.birthMat P ⬝ dotMatPow P W.addCircle none (2 * m + 1)) ⬝ W.deathMat P =
      (P.teeVal ^ m) • W.proj := by
  rw [dotMatPow_odd, Matrix.mul_smul, Matrix.smul_mul, Web.birthMat_mul_dotMat_mul_deathMat]

/-- Arbitrary power of the parameter `T^m • W.proj` lies in the degree `4m` foam lattice. -/
theorem isFoam_teePow {k : Type} [CommRing k] [Algebra k R] (W : Web C E) (m : ℕ) :
    IsFoam P k W W (4 * (m : ℤ)) ((P.teeVal ^ m) • W.proj) := by
  induction m with
  | zero =>
    simpa only [pow_zero, one_smul, Nat.cast_zero, mul_zero] using
      IsFoam.id (P := P) (k := k) W
  | succ m ih =>
    have h := ih.tee_mul P
    rw [smul_smul, ← pow_succ'] at h
    exact h.of_eq (by push_cast; ring)

/-- A dotted birth followed by another circle dot equals `T` times the undotted birth. -/
theorem birthMat_mul_dotMat_eq (W : Web C E) :
    (W.birthMat P ⬝ W.addCircle.dotMat P none) ⬝ W.addCircle.dotMat P none =
      P.teeVal • W.birthMat P := by
  rw [Matrix.mul_assoc, Web.dotMat_mul_dotMat, Matrix.mul_smul, (supported_birthMat P W).mul_proj]

/-- Two dots on the bare circle before death equal `T` times the undotted death. -/
theorem dotMat_mul_dotMat_mul_deathMat (W : Web C E) :
    W.addCircle.dotMat P none ⬝ (W.addCircle.dotMat P none ⬝ W.deathMat P) =
      P.teeVal • W.deathMat P := by
  rw [← Matrix.mul_assoc, Web.dotMat_mul_dotMat, Matrix.smul_mul,
    (supported_deathMat P W).proj_mul]

/-- Left-multiplying neck cutting by a dot on the circle yields `T` on the doubly-dotted term. -/
theorem neck_cutting_dot_left (W : Web C E) :
    W.addCircle.dotMat P none ⬝ (W.deathMat P ⬝ W.birthMat P) ⬝ W.addCircle.dotMat P none +
      P.teeVal • (W.deathMat P ⬝ W.birthMat P) = W.addCircle.dotMat P none := by
  have h := congrArg (fun M => W.addCircle.dotMat P none ⬝ M) (Web.neck_cutting P W)
  rw [Matrix.mul_add, dotMat_mul_proj] at h
  have h2 : W.addCircle.dotMat P none ⬝
      (W.addCircle.dotMat P none ⬝ (W.deathMat P ⬝ W.birthMat P)) =
      P.teeVal • (W.deathMat P ⬝ W.birthMat P) := by
    rw [← Matrix.mul_assoc, Web.dotMat_mul_dotMat, Matrix.smul_mul, ← Matrix.mul_assoc,
      (supported_deathMat P W).proj_mul]
  rw [h2] at h
  simpa only [Matrix.mul_assoc] using h

/-- Right-multiplying neck cutting by a dot on the circle yields the symmetric relation. -/
theorem neck_cutting_dot_right (W : Web C E) :
    P.teeVal • (W.deathMat P ⬝ W.birthMat P) +
      W.addCircle.dotMat P none ⬝ (W.deathMat P ⬝ W.birthMat P) ⬝ W.addCircle.dotMat P none =
      W.addCircle.dotMat P none := by
  rw [add_comm]
  exact neck_cutting_dot_left W

end ArbitraryPowerDotsAndSpheres

section DeloopingAndCircleElimination

variable {C C' : Type} {R : Type} [CommRing R] [Invertible (2 : R)]
  {k : Type} [CommRing k] [Algebra k R] {P : Pigments R}

/-- The dot on the bare circle arc `none` as a degree-2 morphism. -/
def circleDotHom (X : FoamCat P k C) : X.circleObject ⟶ X.circleObject.shiftBy 2 :=
  dotHom X.circleObject none

/-- Undotted cup followed by a circle dot has the dotted-cup matrix. -/
theorem circleCup_comp_circleDot_val (X : FoamCat P k C) :
    (X.circleCup ≫ circleDotHom X).val = X.circleDotCup.val := rfl

/-- Dotted cup followed by a circle dot equals `T` times the undotted cup. -/
theorem circleDotCup_comp_circleDot (X : FoamCat P k C) :
    X.circleDotCup ≫ circleDotHom X =
      FoamCat.homMk (P.teeVal • X.web.birthMat P)
        ((IsFoam.birth X.web).tee_mul P |>.of_eq (by
          change (-1 + 4 : ℤ) = X.shift + 2 - (X.shift + -1); omega)) := by
  apply FoamCat.hom_ext
  exact birthMat_mul_dotMat_eq X.web

/-- The first delooping idempotent `circleDotCap ≫ circleCup`. -/
def circleIdem0 (X : FoamCat P k C) : X.circleObject ⟶ X.circleObject :=
  X.circleDotCap ≫ X.circleCup

/-- The second delooping idempotent `circleCap ≫ circleDotCup`. -/
def circleIdem1 (X : FoamCat P k C) : X.circleObject ⟶ X.circleObject :=
  X.circleCap ≫ X.circleDotCup

theorem circleIdem0_idem (X : FoamCat P k C) :
    circleIdem0 X ≫ circleIdem0 X = circleIdem0 X := by
  simp only [circleIdem0, Category.assoc, ← Category.assoc X.circleCup X.circleDotCap,
    FoamCat.circleCup_dotCap, Category.id_comp]

theorem circleIdem1_idem (X : FoamCat P k C) :
    circleIdem1 X ≫ circleIdem1 X = circleIdem1 X := by
  simp only [circleIdem1, Category.assoc, ← Category.assoc X.circleDotCup X.circleCap,
    FoamCat.circleDotCup_cap, Category.id_comp]

theorem circleIdem0_comp_circleIdem1 (X : FoamCat P k C) :
    circleIdem0 X ≫ circleIdem1 X = 0 := by
  simp only [circleIdem0, circleIdem1, Category.assoc, ← Category.assoc X.circleCup X.circleCap,
    FoamCat.circleCup_cap, Limits.zero_comp, Limits.comp_zero]

theorem circleIdem1_comp_circleIdem0 (X : FoamCat P k C) :
    circleIdem1 X ≫ circleIdem0 X = 0 := by
  simp only [circleIdem0, circleIdem1, Category.assoc,
    ← Category.assoc X.circleDotCup X.circleDotCap,
    FoamCat.circleDotCup_dotCap, Limits.zero_comp, Limits.comp_zero]

theorem circleIdem0_add_circleIdem1 (X : FoamCat P k C) :
    circleIdem0 X + circleIdem1 X = 𝟙 X.circleObject :=
  FoamCat.circle_resolution X

/-- Iterated circle elimination: composition through two nested bare circles splits into four
composites through `W.shiftBy 2`, `W.shiftBy 0` (twice), and `W.shiftBy (-2)`. -/
theorem comp_through_double_circle {D : Type*} [Category D] [Preadditive D]
    (F : FoamCat P k C ⥤ D) [F.Additive] {X Y : D} (W : FoamCat P k C)
    (f : X ⟶ F.obj W.circleObject.circleObject)
    (g : F.obj W.circleObject.circleObject ⟶ Y) :
    f ≫ g =
      (f ≫ F.map W.circleObject.circleDotCap ≫ F.map (W.shiftBy 1).circleDotCap) ≫
        (F.map (W.shiftBy 1).circleCup ≫ F.map W.circleObject.circleCup ≫ g) +
      (f ≫ F.map W.circleObject.circleDotCap ≫ F.map (W.shiftBy 1).circleCap) ≫
        (F.map (W.shiftBy 1).circleDotCup ≫ F.map W.circleObject.circleCup ≫ g) +
      (f ≫ F.map W.circleObject.circleCap ≫ F.map (W.shiftBy (-1)).circleDotCap) ≫
        (F.map (W.shiftBy (-1)).circleCup ≫ F.map W.circleObject.circleDotCup ≫ g) +
      (f ≫ F.map W.circleObject.circleCap ≫ F.map (W.shiftBy (-1)).circleCap) ≫
        (F.map (W.shiftBy (-1)).circleDotCup ≫ F.map W.circleObject.circleDotCup ≫ g) := by
  rw [FoamCat.comp_through_circle_map F W.circleObject f g]
  rw [FoamCat.comp_through_circle_map F (W.shiftBy 1)
      (f ≫ F.map W.circleObject.circleDotCap) (F.map W.circleObject.circleCup ≫ g),
    FoamCat.comp_through_circle_map F (W.shiftBy (-1))
      (f ≫ F.map W.circleObject.circleCap) (F.map W.circleObject.circleDotCup ≫ g)]
  simp only [Category.assoc, add_assoc]

/-- Circle elimination specialized to the `T = 0` homogeneous fibre `FoamCat₀`. -/
theorem comp_through_circle_fibre {X Y : FoamCat₀ P k C} (W : FoamCat P k C)
    (f : X ⟶ (FoamCat₀.reduce P k C).obj W.circleObject)
    (g : (FoamCat₀.reduce P k C).obj W.circleObject ⟶ Y) :
    f ≫ g =
      (f ≫ (FoamCat₀.reduce P k C).map W.circleDotCap) ≫
        ((FoamCat₀.reduce P k C).map W.circleCup ≫ g) +
      (f ≫ (FoamCat₀.reduce P k C).map W.circleCap) ≫
        ((FoamCat₀.reduce P k C).map W.circleDotCup ≫ g) :=
  FoamCat.comp_through_circle_map (FoamCat₀.reduce P k C) W f g

/-- Delooping Hom-space linear equivalence out of a circle object in the `T = 0` fibre. -/
def circleSourceHomEquivFibre (W : FoamCat P k C) (Y : FoamCat₀ P k C) :
    ((FoamCat₀.reduce P k C).obj W.circleObject ⟶ Y) ≃ₗ[k]
      (((FoamCat₀.reduce P k C).obj (W.shiftBy 1) ⟶ Y) ×
        ((FoamCat₀.reduce P k C).obj (W.shiftBy (-1)) ⟶ Y)) :=
  FoamCat.circleSourceHomEquiv (FoamCat₀.reduce P k C) W Y

/-- Delooping Hom-space linear equivalence into a circle object in the `T = 0` fibre. -/
def circleTargetHomEquivFibre (W : FoamCat P k C) (X : FoamCat₀ P k C) :
    (X ⟶ (FoamCat₀.reduce P k C).obj W.circleObject) ≃ₗ[k]
      ((X ⟶ (FoamCat₀.reduce P k C).obj (W.shiftBy 1)) ×
        (X ⟶ (FoamCat₀.reduce P k C).obj (W.shiftBy (-1)))) :=
  FoamCat.circleTargetHomEquiv (FoamCat₀.reduce P k C) W X

/-- Composition through a circle equals the inner product of the target and source
delooping coordinates in any `k`-linear additive realization. -/
theorem comp_through_circle_eq_equiv_pair {D : Type*} [Category D] [Preadditive D] [Linear k D]
    (F : FoamCat P k C ⥤ D) [F.Additive] {X Y : D} (W : FoamCat P k C)
    (f : X ⟶ F.obj W.circleObject) (g : F.obj W.circleObject ⟶ Y) :
    f ≫ g =
      (FoamCat.circleTargetHomEquiv F W X f).1 ≫ (FoamCat.circleSourceHomEquiv F W Y g).1 +
      (FoamCat.circleTargetHomEquiv F W X f).2 ≫ (FoamCat.circleSourceHomEquiv F W Y g).2 :=
  FoamCat.comp_through_circle_map F W f g

/-- Circle elimination commutes with boundary reindexing. -/
theorem comp_through_circle_reindex (emb : C' ↪ C) {X Y : FoamCat P k C'} (W : FoamCat P k C)
    (f : X ⟶ (FoamCat.reindex emb).obj W.circleObject)
    (g : (FoamCat.reindex emb).obj W.circleObject ⟶ Y) :
    f ≫ g =
      (f ≫ (FoamCat.reindex emb).map W.circleDotCap) ≫
        ((FoamCat.reindex emb).map W.circleCup ≫ g) +
      (f ≫ (FoamCat.reindex emb).map W.circleCap) ≫
        ((FoamCat.reindex emb).map W.circleDotCup ≫ g) :=
  FoamCat.comp_through_circle_map (FoamCat.reindex emb) W f g

/-- Circle elimination commutes with boundary regluing. -/
theorem comp_through_circle_reglue (θ : Perm C) {X Y : FoamCat P k C} (W : FoamCat P k C)
    (f : X ⟶ (FoamCat.reglue θ).obj W.circleObject)
    (g : (FoamCat.reglue θ).obj W.circleObject ⟶ Y) :
    f ≫ g =
      (f ≫ (FoamCat.reglue θ).map W.circleDotCap) ≫
        ((FoamCat.reglue θ).map W.circleCup ≫ g) +
      (f ≫ (FoamCat.reglue θ).map W.circleCap) ≫
        ((FoamCat.reglue θ).map W.circleDotCup ≫ g) :=
  FoamCat.comp_through_circle_map (FoamCat.reglue θ) W f g

/-- Circle elimination survives matrix degree erasure `forgetDegree`. -/
theorem comp_through_circle_forget {X Y : SupportedCat P k C} (W : FoamCat P k C)
    (f : X ⟶ FoamCat.forgetDegree.obj W.circleObject)
    (g : FoamCat.forgetDegree.obj W.circleObject ⟶ Y) :
    f ≫ g =
      (f ≫ FoamCat.forgetDegree.map W.circleDotCap) ≫
        (FoamCat.forgetDegree.map W.circleCup ≫ g) +
      (f ≫ FoamCat.forgetDegree.map W.circleCap) ≫
        (FoamCat.forgetDegree.map W.circleDotCup ≫ g) :=
  FoamCat.comp_through_circle_map FoamCat.forgetDegree W f g

/-- Delooping isomorphism transports along any additive functor `F : FoamCat P k C ⥤ D`
to `Mat_ D`. -/
def deloopingMap {D : Type*} [Category D] [Preadditive D]
    (F : FoamCat P k C ⥤ D) [F.Additive] (X : FoamCat P k C) :
    (F.mapMat_).obj ((Mat_.embedding (FoamCat P k C)).obj X.circleObject) ≅
      (F.mapMat_).obj X.circlePair :=
  F.mapMat_.mapIso X.delooping

end DeloopingAndCircleElimination

section FunctorialGaussianElimination

variable {A B : Type*} [Category A] [Preadditive A] [Category B] [Preadditive B]

private theorem mapMat_add (F : A ⥤ B) [F.Additive] {M N : Mat_ A} (f g : M ⟶ N) :
    F.mapMat_.map (f + g) = F.mapMat_.map f + F.mapMat_.map g := by
  refine Mat_.hom_ext _ _ fun i j => ?_
  exact F.map_add

private theorem mapMat_sub (F : A ⥤ B) [F.Additive] {M N : Mat_ A} (f g : M ⟶ N) :
    F.mapMat_.map (f - g) = F.mapMat_.map f - F.mapMat_.map g := by
  refine Mat_.hom_ext _ _ fun i j => ?_
  exact F.map_sub

private theorem mapMat_zero (F : A ⥤ B) [F.Additive] {M N : Mat_ A} :
    F.mapMat_.map (0 : M ⟶ N) = 0 := by
  refine Mat_.hom_ext _ _ fun i j => ?_
  exact F.map_zero _ _

/-- The four splitting axioms of `Cx.twoTermRetraction` automatically force the missing
orthogonality `i ≫ g = 0`. -/
theorem twoTermRetraction_orth {X Y Z : A} {f : X ⟶ Y} {g : Y ⟶ X} {p : Y ⟶ Z} {i : Z ⟶ Y}
    (hfg : f ≫ g = 𝟙 X) (hpi : p ≫ i + g ≫ f = 𝟙 Y) (hip : i ≫ p = 𝟙 Z) :
    i ≫ g = 0 := by
  have h1 : i ≫ (p ≫ i + g ≫ f) = i ≫ 𝟙 Y := congrArg (fun u => i ≫ u) hpi
  rw [Preadditive.comp_add, ← Category.assoc, hip, Category.id_comp, Category.comp_id] at h1
  have h2 : i ≫ g ≫ f = 0 := by
    have := congrArg (fun u => u - i) h1
    simpa only [add_sub_cancel_left, sub_self] using this
  calc
    i ≫ g = i ≫ g ≫ 𝟙 X := by simp
    _ = i ≫ g ≫ (f ≫ g) := by rw [hfg]
    _ = (i ≫ g ≫ f) ≫ g := by simp only [Category.assoc]
    _ = 0 := by rw [h2, Limits.zero_comp]

/-- An additive functor transports `Cx.GaussianData` preserving the Schur-complement complex. -/
def gaussianDataMap (F : A ⥤ B) [F.Additive] {K : Cx A} (D : Cx.GaussianData K) :
    Cx.GaussianData ((Cx.map F).obj K) where
  M := F.mapMat_.obj D.M
  deg := D.deg
  j := F.mapMat_.map D.j
  q := F.mapMat_.map D.q
  t := F.mapMat_.map D.t
  h := F.mapMat_.map D.h
  j_deg := Cx.isHomog_map F D.j_deg
  q_deg := Cx.isHomog_map F D.q_deg
  t_deg := Cx.isHomog_map F D.t_deg
  h_deg := Cx.isHomog_map F D.h_deg
  j_q := by rw [← F.mapMat_.map_comp, D.j_q, F.mapMat_.map_id]
  resolution := by
    simp only [← F.mapMat_.map_comp, ← mapMat_add F, D.resolution, F.mapMat_.map_id]
    rfl
  j_h := by rw [← F.mapMat_.map_comp, D.j_h, mapMat_zero F]
  h_q := by rw [← F.mapMat_.map_comp, D.h_q, mapMat_zero F]
  h_h := by rw [← F.mapMat_.map_comp, D.h_h, mapMat_zero F]
  h_d_h := by
    change F.mapMat_.map D.h ≫ F.mapMat_.map K.d ≫ F.mapMat_.map D.h = F.mapMat_.map D.h
    rw [← F.mapMat_.map_comp, ← F.mapMat_.map_comp, D.h_d_h]
  h_d_t := by
    change F.mapMat_.map D.h ≫ F.mapMat_.map K.d ≫ F.mapMat_.map D.t = 0
    rw [← F.mapMat_.map_comp, ← F.mapMat_.map_comp, D.h_d_t, mapMat_zero F]
  t_d_h := by
    change F.mapMat_.map D.t ≫ F.mapMat_.map K.d ≫ F.mapMat_.map D.h = 0
    rw [← F.mapMat_.map_comp, ← F.mapMat_.map_comp, D.t_d_h, mapMat_zero F]

/-- The mapped Gaussian complex agrees strictly with mapping the Gaussian complex. -/
theorem gaussianDataMap_complex (F : A ⥤ B) [F.Additive] {K : Cx A} (D : Cx.GaussianData K) :
    (gaussianDataMap F D).complex = (Cx.map F).obj D.complex := by
  have hi : (gaussianDataMap F D).inclusion = F.mapMat_.map D.inclusion := by
    simp only [Cx.GaussianData.inclusion, gaussianDataMap]
    change F.mapMat_.map D.j - F.mapMat_.map D.j ≫ F.mapMat_.map K.d ≫ F.mapMat_.map D.h =
      F.mapMat_.map (D.j - D.j ≫ K.d ≫ D.h)
    rw [mapMat_sub F, F.mapMat_.map_comp, F.mapMat_.map_comp]
  have hp : (gaussianDataMap F D).projection = F.mapMat_.map D.projection := by
    simp only [Cx.GaussianData.projection, gaussianDataMap]
    change F.mapMat_.map D.q - F.mapMat_.map D.h ≫ F.mapMat_.map K.d ≫ F.mapMat_.map D.q =
      F.mapMat_.map (D.q - D.h ≫ K.d ≫ D.q)
    rw [mapMat_sub F, F.mapMat_.map_comp, F.mapMat_.map_comp]
  have hd : (gaussianDataMap F D).complex.d = ((Cx.map F).obj D.complex).d := by
    change (gaussianDataMap F D).inclusion ≫ F.mapMat_.map K.d ≫
        (gaussianDataMap F D).projection = F.mapMat_.map (D.inclusion ≫ K.d ≫ D.projection)
    rw [hi, hp, F.mapMat_.map_comp, F.mapMat_.map_comp]
  dsimp only [Cx.GaussianData.complex, Cx.retractComplex, Cx.map, gaussianDataMap] at hd ⊢
  congr 1

/-- An additive functor transports `Cx.SplitPivot` preserving the pivot isomorphism and
Schur-complement complex. -/
def splitPivotMap (F : A ⥤ B) [F.Additive] {K : Cx A} (D : Cx.SplitPivot K) :
    Cx.SplitPivot ((Cx.map F).obj K) where
  S := F.mapMat_.obj D.S
  T := F.mapMat_.obj D.T
  M := F.mapMat_.obj D.M
  n := D.n
  deg := D.deg
  ιS := F.mapMat_.map D.ιS
  πS := F.mapMat_.map D.πS
  ιT := F.mapMat_.map D.ιT
  πT := F.mapMat_.map D.πT
  j := F.mapMat_.map D.j
  q := F.mapMat_.map D.q
  pivot := F.mapMat_.mapIso D.pivot
  ιS_deg := Cx.isHomog_map F D.ιS_deg
  πS_deg := Cx.isHomog_map F D.πS_deg
  ιT_deg := Cx.isHomog_map F D.ιT_deg
  πT_deg := Cx.isHomog_map F D.πT_deg
  j_deg := Cx.isHomog_map F D.j_deg
  q_deg := Cx.isHomog_map F D.q_deg
  source_inverse := by rw [← F.mapMat_.map_comp, D.source_inverse, F.mapMat_.map_id]
  target_inverse := by rw [← F.mapMat_.map_comp, D.target_inverse, F.mapMat_.map_id]
  survivor_inverse := by rw [← F.mapMat_.map_comp, D.survivor_inverse, F.mapMat_.map_id]
  resolution := by
    simp only [← F.mapMat_.map_comp, ← mapMat_add F, D.resolution, F.mapMat_.map_id]
    rfl
  survivor_target := by rw [← F.mapMat_.map_comp, D.survivor_target, mapMat_zero F]
  source_survivor := by rw [← F.mapMat_.map_comp, D.source_survivor, mapMat_zero F]
  source_target := by rw [← F.mapMat_.map_comp, D.source_target, mapMat_zero F]
  pivot_eq := by
    change F.mapMat_.map D.ιS ≫ F.mapMat_.map K.d ≫ F.mapMat_.map D.πT =
      F.mapMat_.map D.pivot.hom
    rw [← F.mapMat_.map_comp, ← F.mapMat_.map_comp, D.pivot_eq]

/-- Mapping a `SplitPivot` along an additive functor produces the mapped reduced complex. -/
theorem splitPivotMap_complex (F : A ⥤ B) [F.Additive] {K : Cx A} (D : Cx.SplitPivot K) :
    (splitPivotMap F D).complex = (Cx.map F).obj D.complex := by
  have hgd : (splitPivotMap F D).toGaussianData = gaussianDataMap F D.toGaussianData := by
    simp only [Cx.SplitPivot.toGaussianData, gaussianDataMap, splitPivotMap]
    congr 1
    · simp only [Cx.SplitPivot.pivotEnd, Functor.mapIso_hom, F.mapMat_.map_comp]
    · simp only [Cx.SplitPivot.inverseEnd, Functor.mapIso_inv, F.mapMat_.map_comp]
  change (splitPivotMap F D).toGaussianData.complex = (Cx.map F).obj D.toGaussianData.complex
  rw [hgd]
  exact gaussianDataMap_complex F D.toGaussianData

end FunctorialGaussianElimination

section LocalPackage

variable {C : Type} {R : Type} [CommRing R] [Invertible (2 : R)]
  {k : Type} [CommRing k] [Algebra k R] {P : Pigments R}

/-- Concrete foam application: cancelling the undotted cup summand from the two-term complex
`X.shiftBy 1 ⟶ X.circleObject` retracts onto `single (X.shiftBy (-1)) 0`. -/
def circleCupTwoTermRetraction (X : FoamCat P k C) :
    Cx.HEquiv (Cx.twoTerm X.circleCup (-1)) (Cx.single (X.shiftBy (-1)) 0) :=
  Cx.twoTermRetraction X.circleCup X.circleDotCap X.circleCap X.circleDotCup
    X.circleCup_cap X.circleCup_dotCap
    (by rw [add_comm]; exact X.circle_resolution) X.circleDotCup_cap

/-- Concrete foam application: cancelling the dotted cup summand from the two-term complex
`X.shiftBy (-1) ⟶ X.circleObject` retracts onto `single (X.shiftBy 1) 0`. -/
def circleDotCupTwoTermRetraction (X : FoamCat P k C) :
    Cx.HEquiv (Cx.twoTerm X.circleDotCup (-1)) (Cx.single (X.shiftBy 1) 0) :=
  Cx.twoTermRetraction X.circleDotCup X.circleCap X.circleDotCap X.circleCup
    X.circleDotCup_dotCap X.circleDotCup_cap
    X.circle_resolution X.circleCup_dotCap

/-- Package 2: Local foam calculus uniting arbitrary-power dot/sphere evaluations, parameter `T`,
neck cutting, delooping idempotents, circle elimination across functors and the `T = 0` fibre,
and functorial Gaussian elimination (bridging `Relations`, `Parameter`, `Local`, `CircleFactor`,
`Fibre`, `Planar`). -/
structure LocalFoamCalculusPackage
    (R : Type) [CommRing R] [Invertible (2 : R)]
    (k : Type) [CommRing k] [Algebra k R]
    (P : Pigments R) (C : Type) : Type 1 where
  /-- Explicit delooping isomorphism in `Mat_ (FoamCat P k C)`. -/
  deloopingIso : ∀ (X : FoamCat P k C),
    (Mat_.embedding (FoamCat P k C)).obj X.circleObject ≅ X.circlePair
  /-- Explicit delooping linear equivalence out of a bare circle in the `T = 0` fibre. -/
  fibreSourceEquiv : ∀ (W : FoamCat P k C) (Y : FoamCat₀ P k C),
    ((FoamCat₀.reduce P k C).obj W.circleObject ⟶ Y) ≃ₗ[k]
      (((FoamCat₀.reduce P k C).obj (W.shiftBy 1) ⟶ Y) ×
        ((FoamCat₀.reduce P k C).obj (W.shiftBy (-1)) ⟶ Y))
  /-- Explicit delooping linear equivalence into a bare circle in the `T = 0` fibre. -/
  fibreTargetEquiv : ∀ (W : FoamCat P k C) (X : FoamCat₀ P k C),
    (X ⟶ (FoamCat₀.reduce P k C).obj W.circleObject) ≃ₗ[k]
      ((X ⟶ (FoamCat₀.reduce P k C).obj (W.shiftBy 1)) ×
        (X ⟶ (FoamCat₀.reduce P k C).obj (W.shiftBy (-1))))
  /-- Two-term retraction cancelling the undotted cup summand. -/
  cupRetraction : ∀ (X : FoamCat P k C),
    Cx.HEquiv (Cx.twoTerm X.circleCup (-1)) (Cx.single (X.shiftBy (-1)) 0)
  /-- Two-term retraction cancelling the dotted cup summand. -/
  dotCupRetraction : ∀ (X : FoamCat P k C),
    Cx.HEquiv (Cx.twoTerm X.circleDotCup (-1)) (Cx.single (X.shiftBy 1) 0)
  /-- Sphere evaluation for all even and odd dot powers. -/
  sphere_eval : ∀ {E : Type} [Fintype E] [DecidableEq E] (W : Web C E) (m : ℕ),
    (W.birthMat P ⬝ dotMatPow P W.addCircle none (2 * m)) ⬝ W.deathMat P = 0 ∧
    (W.birthMat P ⬝ dotMatPow P W.addCircle none (2 * m + 1)) ⬝ W.deathMat P =
      (P.teeVal ^ m) • W.proj
  /-- Arbitrary parameter powers lie in the foam lattice of degree `4m`. -/
  parameter_pow : ∀ {E : Type} [Fintype E] [DecidableEq E] (W : Web C E) (m : ℕ),
    IsFoam P k W W (4 * (m : ℤ)) ((P.teeVal ^ m) • W.proj)
  /-- Orthogonal delooping idempotents resolve the circle identity. -/
  delooping_idempotents : ∀ (X : FoamCat P k C),
    circleIdem0 X + circleIdem1 X = 𝟙 X.circleObject ∧
    circleIdem0 X ≫ circleIdem0 X = circleIdem0 X ∧
    circleIdem1 X ≫ circleIdem1 X = circleIdem1 X ∧
    circleIdem0 X ≫ circleIdem1 X = 0 ∧
    circleIdem1 X ≫ circleIdem0 X = 0
  /-- Circle elimination in the `T = 0` fibre `FoamCat₀`. -/
  circle_elimination_fibre : ∀ {X Y : FoamCat₀ P k C} (W : FoamCat P k C)
    (f : X ⟶ (FoamCat₀.reduce P k C).obj W.circleObject)
    (g : (FoamCat₀.reduce P k C).obj W.circleObject ⟶ Y),
    f ≫ g =
      (f ≫ (FoamCat₀.reduce P k C).map W.circleDotCap) ≫
        ((FoamCat₀.reduce P k C).map W.circleCup ≫ g) +
      (f ≫ (FoamCat₀.reduce P k C).map W.circleCap) ≫
        ((FoamCat₀.reduce P k C).map W.circleDotCup ≫ g)
  /-- Functorial Gaussian elimination preserves reduced complexes under `FoamCat₀.reduce`. -/
  gaussian_reduce_compat : ∀ (K : Cx (FoamCat P k C)) (D : Cx.SplitPivot K),
    (splitPivotMap (FoamCat₀.reduce P k C) D).complex =
      FoamCat₀.reduceCx.obj D.complex

/-- Constructive builder for `LocalFoamCalculusPackage`. -/
def LocalFoamCalculusPackage.build
    (R : Type) [CommRing R] [Invertible (2 : R)]
    (k : Type) [CommRing k] [Algebra k R]
    (P : Pigments R) (C : Type) : LocalFoamCalculusPackage R k P C where
  deloopingIso := FoamCat.delooping
  fibreSourceEquiv := circleSourceHomEquivFibre
  fibreTargetEquiv := circleTargetHomEquivFibre
  cupRetraction := circleCupTwoTermRetraction
  dotCupRetraction := circleDotCupTwoTermRetraction
  sphere_eval W m := ⟨sphere_eval_even W m, sphere_eval_odd W m⟩
  parameter_pow W m := isFoam_teePow W m
  delooping_idempotents X :=
    ⟨circleIdem0_add_circleIdem1 X, circleIdem0_idem X, circleIdem1_idem X,
      circleIdem0_comp_circleIdem1 X, circleIdem1_comp_circleIdem0 X⟩
  circle_elimination_fibre W f g := comp_through_circle_fibre W f g
  gaussian_reduce_compat _ D := splitPivotMap_complex (FoamCat₀.reduce P k C) D

end LocalPackage

/-! ## Section 3: Degree-Aware `T = 0` Homogeneous Fibre, Quantum Shift `ℤ`-Action,
and Faithful Matrix Erasure -/

section FibreShiftAndErasure

variable {C C' C₁ C₂ E E' E'' E₁ E₂ E₁' E₂' : Type}
  {R : Type} [CommRing R] [Invertible (2 : R)]
  {k : Type} [CommRing k] [Algebra k R] {P : Pigments R}

section TeeIdealAndPlanarDescent

/-- Left composition of a foam with an element of `teeFoamSub` lies in `teeFoamSub`. -/
theorem teeFoamSub_comp_left [Fintype E] [DecidableEq E] [Fintype E'] [DecidableEq E']
    [Fintype E''] [DecidableEq E'']
    {W : Web C E} {W' : Web C E'} {W'' : Web C E''} {d d' : ℤ}
    {M : Matrix (E → Bool) (E' → Bool) R} {N : Matrix (E' → Bool) (E'' → Bool) R}
    (hM : IsFoam P k W W' d M) (hN : N ∈ teeFoamSub P k W' W'' d') :
    M ⬝ N ∈ teeFoamSub P k W W'' (d + d') := by
  obtain ⟨N₀, hN₀, rfl⟩ := mem_teeFoamSub.1 hN
  refine mem_teeFoamSub.2 ⟨M ⬝ N₀, (hM.comp hN₀).of_eq (by ring), ?_⟩
  rw [Matrix.mul_smul]

/-- Right composition of an element of `teeFoamSub` with a foam lies in `teeFoamSub`. -/
theorem teeFoamSub_comp_right [Fintype E] [DecidableEq E] [Fintype E'] [DecidableEq E']
    [Fintype E''] [DecidableEq E'']
    {W : Web C E} {W' : Web C E'} {W'' : Web C E''} {d d' : ℤ}
    {M : Matrix (E → Bool) (E' → Bool) R} {N : Matrix (E' → Bool) (E'' → Bool) R}
    (hM : M ∈ teeFoamSub P k W W' d) (hN : IsFoam P k W' W'' d' N) :
    M ⬝ N ∈ teeFoamSub P k W W'' (d + d') := by
  obtain ⟨M₀, hM₀, rfl⟩ := mem_teeFoamSub.1 hM
  refine mem_teeFoamSub.2 ⟨M₀ ⬝ N, (hM₀.comp hN).of_eq (by ring), ?_⟩
  rw [Matrix.smul_mul]

/-- Boundary reindexing preserves the degree-aware `T`-relation submodule. -/
theorem teeFoamSub_reindex [Fintype E] [DecidableEq E] [Fintype E'] [DecidableEq E']
    {W : Web C E} {W' : Web C E'} {d : ℤ} {M : Matrix (E → Bool) (E' → Bool) R}
    (f : C' ↪ C) (hM : M ∈ teeFoamSub P k W W' d) :
    (W.reindex f).proj ⬝ M ∈ teeFoamSub P k (W.reindex f) (W'.reindex f) d := by
  obtain ⟨N, hN, rfl⟩ := mem_teeFoamSub.1 hM
  refine mem_teeFoamSub.2 ⟨(W.reindex f).proj ⬝ N, hN.reindex f, ?_⟩
  rw [Matrix.mul_smul]

/-- Boundary regluing preserves the degree-aware `T`-relation submodule. -/
theorem teeFoamSub_reglue [Fintype E] [DecidableEq E] [Fintype E'] [DecidableEq E']
    {W : Web C E} {W' : Web C E'} {d : ℤ} {M : Matrix (E → Bool) (E' → Bool) R}
    (θ : Perm C) (hM : M ∈ teeFoamSub P k W W' d) :
    M ∈ teeFoamSub P k (W.reglue θ) (W'.reglue θ) d := by
  obtain ⟨N, hN, rfl⟩ := mem_teeFoamSub.1 hM
  exact mem_teeFoamSub.2 ⟨N, hN.reglue θ, rfl⟩

/-- Disjoint union preserves `teeFoamSub` in the left factor. -/
theorem teeFoamSub_tmul_left [Fintype E₁] [DecidableEq E₁] [Fintype E₂] [DecidableEq E₂]
    [Fintype E₁'] [DecidableEq E₁'] [Fintype E₂'] [DecidableEq E₂']
    {W₁ : Web C₁ E₁} {W₁' : Web C₁ E₁'} {W₂ : Web C₂ E₂} {W₂' : Web C₂ E₂'} {d d' : ℤ}
    {M : Matrix (E₁ → Bool) (E₁' → Bool) R} {N : Matrix (E₂ → Bool) (E₂' → Bool) R}
    (hM : M ∈ teeFoamSub P k W₁ W₁' d) (hN : IsFoam P k W₂ W₂' d' N) :
    Web.tmul M N ∈ teeFoamSub P k (W₁.tensor W₂) (W₁'.tensor W₂') (d + d') := by
  obtain ⟨M₀, hM₀, rfl⟩ := mem_teeFoamSub.1 hM
  refine mem_teeFoamSub.2 ⟨Web.tmul M₀ N, (hM₀.tmul hN).of_eq (by ring), ?_⟩
  ext σ τ
  simp only [Web.tmul_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- Disjoint union preserves `teeFoamSub` in the right factor. -/
theorem teeFoamSub_tmul_right [Fintype E₁] [DecidableEq E₁] [Fintype E₂] [DecidableEq E₂]
    [Fintype E₁'] [DecidableEq E₁'] [Fintype E₂'] [DecidableEq E₂']
    {W₁ : Web C₁ E₁} {W₁' : Web C₁ E₁'} {W₂ : Web C₂ E₂} {W₂' : Web C₂ E₂'} {d d' : ℤ}
    {M : Matrix (E₁ → Bool) (E₁' → Bool) R} {N : Matrix (E₂ → Bool) (E₂' → Bool) R}
    (hM : IsFoam P k W₁ W₁' d M) (hN : N ∈ teeFoamSub P k W₂ W₂' d') :
    Web.tmul M N ∈ teeFoamSub P k (W₁.tensor W₂) (W₁'.tensor W₂') (d + d') := by
  obtain ⟨N₀, hN₀, rfl⟩ := mem_teeFoamSub.1 hN
  refine mem_teeFoamSub.2 ⟨Web.tmul M N₀, (hM.tmul hN₀).of_eq (by ring), ?_⟩
  ext σ τ
  simp only [Web.tmul_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- Boundary reindexing respects the degree-aware `T` congruence. -/
theorem teeRel_reindex (f : C' ↪ C) {X Y : FoamCat P k C} {φ ψ : X ⟶ Y}
    (h : FoamCat.teeRel φ ψ) :
    FoamCat.teeRel ((FoamCat.reindex f).map φ) ((FoamCat.reindex f).map ψ) := by
  change (X.web.reindex f).proj ⬝ φ.val - (X.web.reindex f).proj ⬝ ψ.val ∈
    teeFoamSub P k (X.web.reindex f) (Y.web.reindex f) (Y.shift - X.shift)
  rw [← Matrix.mul_sub]
  exact teeFoamSub_reindex f h

/-- Boundary regluing respects the degree-aware `T` congruence. -/
theorem teeRel_reglue (θ : Perm C) {X Y : FoamCat P k C} {φ ψ : X ⟶ Y}
    (h : FoamCat.teeRel φ ψ) :
    FoamCat.teeRel ((FoamCat.reglue θ).map φ) ((FoamCat.reglue θ).map ψ) :=
  teeFoamSub_reglue θ h

/-- Boundary reindexing descends to the `T = 0` homogeneous fibre `FoamCat₀`. -/
def fibreReindex (f : C' ↪ C) : FoamCat₀ P k C ⥤ FoamCat₀ P k C' :=
  CategoryTheory.Quotient.lift FoamCat.teeRel
    (FoamCat.reindex f ⋙ FoamCat₀.reduce P k C')
    fun _ _ _ _ h => CategoryTheory.Quotient.sound _ (teeRel_reindex f h)

/-- `fibreReindex` is additive on morphisms. -/
theorem fibreReindex_map_add (f : C' ↪ C) {X Y : FoamCat₀ P k C} (φ ψ : X ⟶ Y) :
    (fibreReindex f).map (φ + ψ) = (fibreReindex f).map φ + (fibreReindex f).map ψ := by
  obtain ⟨φ, rfl⟩ := FoamCat₀.map_surjective (X := X.as) (Y := Y.as) φ
  obtain ⟨ψ, rfl⟩ := FoamCat₀.map_surjective (X := X.as) (Y := Y.as) ψ
  change (FoamCat₀.reduce P k C').map ((FoamCat.reindex f).map (φ + ψ)) =
    (FoamCat₀.reduce P k C').map ((FoamCat.reindex f).map φ) +
      (FoamCat₀.reduce P k C').map ((FoamCat.reindex f).map ψ)
  rw [(FoamCat.reindex f).map_add, (FoamCat₀.reduce P k C').map_add]

/-- `fibreReindex` is `k`-linear on morphisms. -/
theorem fibreReindex_map_smul (f : C' ↪ C) {X Y : FoamCat₀ P k C} (r : k) (φ : X ⟶ Y) :
    (fibreReindex f).map (r • φ) = r • (fibreReindex f).map φ := by
  obtain ⟨φ, rfl⟩ := FoamCat₀.map_surjective (X := X.as) (Y := Y.as) φ
  change (FoamCat₀.reduce P k C').map ((FoamCat.reindex f).map (r • φ)) =
    r • (FoamCat₀.reduce P k C').map ((FoamCat.reindex f).map φ)
  rw [reindex_map_smul, (FoamCat₀.reduce P k C').map_smul]

/-- Boundary reindexing commutes strictly with reduction modulo `T`. -/
theorem fibreReindex_comm_reduce (f : C' ↪ C) :
    FoamCat₀.reduce P k C ⋙ fibreReindex f =
      FoamCat.reindex f ⋙ FoamCat₀.reduce P k C' := rfl

/-- Boundary regluing descends to the `T = 0` homogeneous fibre `FoamCat₀`. -/
def fibreReglue (θ : Perm C) : FoamCat₀ P k C ⥤ FoamCat₀ P k C :=
  CategoryTheory.Quotient.lift FoamCat.teeRel
    (FoamCat.reglue θ ⋙ FoamCat₀.reduce P k C)
    fun _ _ _ _ h => CategoryTheory.Quotient.sound _ (teeRel_reglue θ h)

/-- `fibreReglue` is additive on morphisms. -/
theorem fibreReglue_map_add (θ : Perm C) {X Y : FoamCat₀ P k C} (φ ψ : X ⟶ Y) :
    (fibreReglue θ).map (φ + ψ) = (fibreReglue θ).map φ + (fibreReglue θ).map ψ := by
  obtain ⟨φ, rfl⟩ := FoamCat₀.map_surjective (X := X.as) (Y := Y.as) φ
  obtain ⟨ψ, rfl⟩ := FoamCat₀.map_surjective (X := X.as) (Y := Y.as) ψ
  rfl

/-- `fibreReglue` is `k`-linear on morphisms. -/
theorem fibreReglue_map_smul (θ : Perm C) {X Y : FoamCat₀ P k C} (r : k) (φ : X ⟶ Y) :
    (fibreReglue θ).map (r • φ) = r • (fibreReglue θ).map φ := by
  obtain ⟨φ, rfl⟩ := FoamCat₀.map_surjective (X := X.as) (Y := Y.as) φ
  rfl

/-- Boundary regluing commutes strictly with reduction modulo `T`. -/
theorem fibreReglue_comm_reduce (θ : Perm C) :
    FoamCat₀.reduce P k C ⋙ fibreReglue θ =
      FoamCat.reglue θ ⋙ FoamCat₀.reduce P k C := rfl

/-- The degree-four parameter morphism `teeHom` vanishes in the `T = 0` fibre `FoamCat₀`. -/
theorem reduce_teeHom_eq_zero (X : FoamCat P k C) :
    (FoamCat₀.reduce P k C).map (teeHom X) = 0 := by
  rw [FoamCat₀.map_eq_zero_iff]
  refine ⟨X.web.proj, (IsFoam.id X.web).of_eq (by
    change (0 : ℤ) = X.shift + 4 - X.shift - 4; omega), rfl⟩

/-- Dot nilpotence `X² = 0` in the `T = 0` homogeneous fibre `FoamCat₀`. -/
theorem reduce_dot_comp_dot_eq_zero (X : FoamCat P k C) (p : X.E) :
    (FoamCat₀.reduce P k C).map (dotHom X p) ≫
      (FoamCat₀.reduce P k C).map (dotHom (X.shiftBy 2) p) = 0 := by
  rw [← (FoamCat₀.reduce P k C).map_comp, FoamCat₀.map_eq_zero_iff]
  refine ⟨X.web.proj, (IsFoam.id X.web).of_eq (by
    change (0 : ℤ) = X.shift + 2 + 2 - X.shift - 4; omega), ?_⟩
  exact (dotHom_comp_dotHom_val X p).symm

/-- Every `T`-multiple of a foam morphism vanishes in the `T = 0` fibre `FoamCat₀`. -/
theorem reduce_tee_mul_eq_zero {X Y : FoamCat P k C} (f : X ⟶ Y) :
    (FoamCat₀.reduce P k C).map
      (FoamCat.homMk (P.teeVal • f.val)
        ((f.property.tee_mul P).of_eq (by
          simp only [FoamCat.shiftBy]; omega)) : X ⟶ Y.shiftBy 4) = 0 := by
  rw [FoamCat₀.map_eq_zero_iff]
  refine ⟨f.val, f.property.of_eq (by
    change Y.shift - X.shift = Y.shift + 4 - X.shift - 4; omega), rfl⟩

/-- Subdivision isomorphisms descend to `FoamCat₀`. -/
def reduceSubdivisionIso (X : FoamCat P k C) (a : X.E) :
    (FoamCat₀.reduce P k C).obj X ≅ (FoamCat₀.reduce P k C).obj (X.subdivide a) :=
  (FoamCat₀.reduce P k C).mapIso (X.subdivisionIso a)

/-- Relabeling isomorphisms descend to `FoamCat₀`. -/
def reduceRelabelIso {E' : Type} [Fintype E'] [DecidableEq E']
    (X : FoamCat P k C) (e : X.E ≃ E') :
    (FoamCat₀.reduce P k C).obj X ≅ (FoamCat₀.reduce P k C).obj (X.relabel e) :=
  (FoamCat₀.reduce P k C).mapIso (X.relabelIso e)

/-- Every object of the `T = 0` fibre `FoamCat₀` is canonically isomorphic to a small `FinWeb`
object in the image of `FoamCat₀.finInclusion` (essential surjectivity). -/
def fibreFinWebIso (Y : FoamCat₀ P k C) :
    Y ≅ FoamCat₀.finInclusion.obj (FinWeb.ofFoam Y.as) :=
  (FoamCat₀.reduce P k C).mapIso (finWebIso Y.as)

end TeeIdealAndPlanarDescent

section ShiftActionAndFaithfulErasure

/-- Shifting by `0` gives an explicit isomorphism `shiftObj X 0 ≅ X`. -/
def shiftObjZeroIso (X : FoamCat P k C) : FoamCat.shiftObj X 0 ≅ X where
  hom := FoamCat.homMk X.web.proj
    ((IsFoam.id X.web).of_eq (by change (0 : ℤ) = X.shift - (X.shift + 0); omega))
  inv := FoamCat.homMk X.web.proj
    ((IsFoam.id X.web).of_eq (by change (0 : ℤ) = X.shift + 0 - X.shift; omega))
  hom_inv_id := FoamCat.hom_ext (web_proj_idem X.web)
  inv_hom_id := FoamCat.hom_ext (web_proj_idem X.web)

/-- Shifting by `m` then `n` gives an explicit isomorphism to shifting by `m + n`. -/
def shiftObjAddIso (X : FoamCat P k C) (m n : ℤ) :
    FoamCat.shiftObj (FoamCat.shiftObj X m) n ≅ FoamCat.shiftObj X (m + n) :=
  shiftByAddIso X m n

/-- Natural isomorphism `FoamCat.shiftFunctor 0 ≅ 𝟭`. -/
def shiftFunctorZeroIso :
    FoamCat.shiftFunctor P k C 0 ≅ 𝟭 (FoamCat P k C) :=
  NatIso.ofComponents shiftObjZeroIso fun {X Y} φ => by
    apply FoamCat.hom_ext
    change φ.val ⬝ Y.web.proj = X.web.proj ⬝ φ.val
    rw [φ.property.supported.mul_proj, φ.property.supported.proj_mul]

/-- Natural isomorphism `shiftFunctor m ⋙ shiftFunctor n ≅ shiftFunctor (m + n)`. -/
def shiftFunctorAddIso (m n : ℤ) :
    FoamCat.shiftFunctor P k C m ⋙ FoamCat.shiftFunctor P k C n ≅
      FoamCat.shiftFunctor P k C (m + n) :=
  NatIso.ofComponents (fun X => shiftObjAddIso X m n) fun {X Y} φ => by
    apply FoamCat.hom_ext
    change φ.val ⬝ Y.web.proj = X.web.proj ⬝ φ.val
    rw [φ.property.supported.mul_proj, φ.property.supported.proj_mul]

/-- Quantum shift by `n` is an auto-equivalence of `FoamCat P k C` with inverse shift `-n`. -/
def shiftFunctorEquivalence (n : ℤ) : FoamCat P k C ≌ FoamCat P k C where
  functor := FoamCat.shiftFunctor P k C n
  inverse := FoamCat.shiftFunctor P k C (-n)
  unitIso :=
    (NatIso.ofComponents (fun X =>
      { hom := FoamCat.homMk X.web.proj
          ((IsFoam.id X.web).of_eq (by change (0 : ℤ) = X.shift + n + (-n) - X.shift; omega))
        inv := FoamCat.homMk X.web.proj
          ((IsFoam.id X.web).of_eq (by change (0 : ℤ) = X.shift - (X.shift + n + (-n)); omega))
        hom_inv_id := FoamCat.hom_ext (web_proj_idem X.web)
        inv_hom_id := FoamCat.hom_ext (web_proj_idem X.web) })
      fun {X Y} φ => by
        apply FoamCat.hom_ext
        change φ.val ⬝ Y.web.proj = X.web.proj ⬝ φ.val
        rw [φ.property.supported.mul_proj, φ.property.supported.proj_mul])
  counitIso :=
    (NatIso.ofComponents (fun X =>
      { hom := FoamCat.homMk X.web.proj
          ((IsFoam.id X.web).of_eq (by change (0 : ℤ) = X.shift - (X.shift + (-n) + n); omega))
        inv := FoamCat.homMk X.web.proj
          ((IsFoam.id X.web).of_eq (by change (0 : ℤ) = X.shift + (-n) + n - X.shift; omega))
        hom_inv_id := FoamCat.hom_ext (web_proj_idem X.web)
        inv_hom_id := FoamCat.hom_ext (web_proj_idem X.web) })
      fun {X Y} φ => by
        apply FoamCat.hom_ext
        change φ.val ⬝ Y.web.proj = X.web.proj ⬝ φ.val
        rw [φ.property.supported.mul_proj, φ.property.supported.proj_mul])
  functor_unitIso_comp X := FoamCat.hom_ext (web_proj_idem X.web)

/-- Quantum shift by `n` commutes strictly with reduction modulo `T`. -/
theorem shiftFunctor_comm_reduce (n : ℤ) :
    FoamCat₀.reduce P k C ⋙ FoamCat₀.shiftFunctor P k C n =
      FoamCat.shiftFunctor P k C n ⋙ FoamCat₀.reduce P k C := rfl

/-- Quantum shift on finite complexes commutes strictly with `FoamCat₀.reduceCx`. -/
theorem shiftCx_comm_reduceCx_obj (n : ℤ) (K : Cx (FoamCat P k C)) :
    (FoamCat₀.shiftCx n).obj (FoamCat₀.reduceCx.obj K) =
      FoamCat₀.reduceCx.obj ((FoamCat.shiftCx n).obj K) := rfl

/-- Quantum shift by `n` is an auto-equivalence of the `T = 0` fibre `FoamCat₀ P k C`. -/
def fibreShiftFunctorEquivalence (n : ℤ) : FoamCat₀ P k C ≌ FoamCat₀ P k C where
  functor := FoamCat₀.shiftFunctor P k C n
  inverse := FoamCat₀.shiftFunctor P k C (-n)
  unitIso :=
    NatIso.ofComponents (fun X =>
      (FoamCat₀.reduce P k C).mapIso ((shiftFunctorEquivalence n).unitIso.app X.as))
      fun {X Y} φ => by
        obtain ⟨φ, rfl⟩ := FoamCat₀.map_surjective (X := X.as) (Y := Y.as) φ
        change (FoamCat₀.reduce P k C).map φ ≫
            (FoamCat₀.reduce P k C).map ((shiftFunctorEquivalence n).unitIso.hom.app Y.as) =
          (FoamCat₀.reduce P k C).map ((shiftFunctorEquivalence n).unitIso.hom.app X.as) ≫
            (FoamCat₀.reduce P k C).map
              ((FoamCat.shiftFunctor P k C (-n)).map ((FoamCat.shiftFunctor P k C n).map φ))
        rw [← (FoamCat₀.reduce P k C).map_comp, ← (FoamCat₀.reduce P k C).map_comp]
        exact congrArg (FoamCat₀.reduce P k C).map
          ((shiftFunctorEquivalence n).unitIso.hom.naturality φ)
  counitIso :=
    NatIso.ofComponents (fun X =>
      (FoamCat₀.reduce P k C).mapIso ((shiftFunctorEquivalence n).counitIso.app X.as))
      fun {X Y} φ => by
        obtain ⟨φ, rfl⟩ := FoamCat₀.map_surjective (X := X.as) (Y := Y.as) φ
        change (FoamCat₀.reduce P k C).map
              ((FoamCat.shiftFunctor P k C n).map ((FoamCat.shiftFunctor P k C (-n)).map φ)) ≫
            (FoamCat₀.reduce P k C).map ((shiftFunctorEquivalence n).counitIso.hom.app Y.as) =
          (FoamCat₀.reduce P k C).map ((shiftFunctorEquivalence n).counitIso.hom.app X.as) ≫
            (FoamCat₀.reduce P k C).map φ
        rw [← (FoamCat₀.reduce P k C).map_comp, ← (FoamCat₀.reduce P k C).map_comp]
        exact congrArg (FoamCat₀.reduce P k C).map
          ((shiftFunctorEquivalence n).counitIso.hom.naturality φ)
  functor_unitIso_comp X := by
    change (FoamCat₀.reduce P k C).map
        ((FoamCat.shiftFunctor P k C n).map ((shiftFunctorEquivalence n).unitIso.hom.app X.as)) ≫
      (FoamCat₀.reduce P k C).map
        ((shiftFunctorEquivalence n).counitIso.hom.app ((FoamCat.shiftFunctor P k C n).obj X.as)) =
      (FoamCat₀.reduce P k C).map (𝟙 ((FoamCat.shiftFunctor P k C n).obj X.as))
    rw [← (FoamCat₀.reduce P k C).map_comp]
    exact congrArg (FoamCat₀.reduce P k C).map
      ((shiftFunctorEquivalence n).functor_unitIso_comp X.as)

/-- Quantum shift preserves chain homotopy equivalences of finite foam complexes. -/
def shiftCxHEquiv (n : ℤ) {K L : Cx (FoamCat P k C)} (e : Cx.HEquiv K L) :
    Cx.HEquiv ((FoamCat.shiftCx n).obj K) ((FoamCat.shiftCx n).obj L) :=
  e.map (FoamCat.shiftFunctor P k C n)

/-- Quantum shift commutes strictly with boundary reindexing on objects. -/
theorem shiftFunctor_comm_reindex_obj (n : ℤ) (f : C' ↪ C) (X : FoamCat P k C) :
    (FoamCat.reindex f).obj ((FoamCat.shiftFunctor P k C n).obj X) =
      (FoamCat.shiftFunctor P k C' n).obj ((FoamCat.reindex f).obj X) := rfl

/-- Quantum shift commutes strictly with boundary regluing on objects. -/
theorem shiftFunctor_comm_reglue_obj (n : ℤ) (θ : Perm C) (X : FoamCat P k C) :
    (FoamCat.reglue θ).obj ((FoamCat.shiftFunctor P k C n).obj X) =
      (FoamCat.shiftFunctor P k C n).obj ((FoamCat.reglue θ).obj X) := rfl

/-- `FoamCat.forgetDegree` is faithful on every morphism space. -/
theorem forgetDegree_faithful {X Y : FoamCat P k C} {f g : X ⟶ Y}
    (h : FoamCat.forgetDegree.map f = FoamCat.forgetDegree.map g) : f = g :=
  FoamCat.hom_ext
    (congrArg (fun m : FoamCat.forgetDegree.obj X ⟶ FoamCat.forgetDegree.obj Y => m.val) h)

/-- Erasing degrees collapses all quantum shifts to the same `SupportedCat` object. -/
theorem forgetDegree_shiftObj (X : FoamCat P k C) (n : ℤ) :
    FoamCat.forgetDegree.obj (FoamCat.shiftObj X n) = FoamCat.forgetDegree.obj X := rfl

/-- Erasing degrees fixes `shiftMap` strictly. -/
theorem forgetDegree_shiftMap {X Y : FoamCat P k C} (n : ℤ) (f : X ⟶ Y) :
    FoamCat.forgetDegree.map (FoamCat.shiftMap n f) = FoamCat.forgetDegree.map f := rfl

/-- Erasing degrees collapses quantum-shifted finite complexes to the same underlying complex. -/
theorem forgetCx_shiftCx (K : Cx (FoamCat P k C)) (n : ℤ) :
    FoamCat.forgetCx ((FoamCat.shiftCx n).obj K) = FoamCat.forgetCx K := rfl

/-- Matrix erasure detects zero morphisms in every quantum degree. -/
theorem matrixForget_eq_zero_iff (K L : Cx (FoamCat P k C)) (q : ℤ)
    (f : (FoamCat.homComplexQ K L q).V) :
    FoamCat.matrixForget K L q f = 0 ↔ f = 0 :=
  ⟨fun h => FoamCat.matrixForget_injective K L q (h.trans (map_zero _).symm),
    fun h => h.symm ▸ map_zero _⟩

/-- Matrix erasure detects cocycles in every quantum summand `homComplexQ`. -/
theorem matrixForget_closed_iff (K L : Cx (FoamCat P k C)) (q : ℤ)
    (f : (FoamCat.homComplexQ K L q).V) :
    (FoamCat.homComplexQ K L q).d f = 0 ↔
      Cx.homDifferential (k := k) (FoamCat.forgetCx K) (FoamCat.forgetCx L)
        (FoamCat.matrixForget K L q f) = 0 := by
  rw [← FoamCat.matrixForget_d, matrixForget_eq_zero_iff]

/-- Under degree erasure, `dotHom ≫ dotHom = teeHom` holds literally without shift casting. -/
theorem forgetDegree_dotHom_sq (X : FoamCat P k C) (p : X.E) :
    FoamCat.forgetDegree.map (dotHom X p) ≫
      FoamCat.forgetDegree.map (dotHom (X.shiftBy 2) p) =
      FoamCat.forgetDegree.map (teeHom X) :=
  Subtype.ext (Web.dotMat_mul_dotMat P X.web p)

/-- Package 3: The degree-aware `T = 0` homogeneous fibre, planar descent, dot nilpotence,
quantum shift `ℤ`-action on `FoamCat` and `FoamCat₀`, and faithful matrix erasure
(bridging `Parameter`, `Fibre`, `Shift`, `ForgetDegree`, `Planar`, `Subdivision`, `Small`). -/
structure FibreShiftAndErasurePackage
    (R : Type) [CommRing R] [Invertible (2 : R)]
    (k : Type) [CommRing k] [Algebra k R]
    (P : Pigments R) (C : Type) : Type 1 where
  /-- Quantum shift auto-equivalence on `FoamCat P k C` for every `n : ℤ`. -/
  shiftEquiv : ℤ → (FoamCat P k C ≌ FoamCat P k C)
  /-- Quantum shift auto-equivalence on the `T = 0` fibre `FoamCat₀ P k C`. -/
  fibreShiftEquiv : ℤ → (FoamCat₀ P k C ≌ FoamCat₀ P k C)
  /-- Essential surjectivity of the small `FinWeb` model into `FoamCat₀ P k C`. -/
  fibreFinWebRepr : ∀ (Y : FoamCat₀ P k C),
    Y ≅ FoamCat₀.finInclusion.obj (FinWeb.ofFoam Y.as)
  /-- Exact kernel characterization of `FoamCat₀.reduce`. -/
  reduce_ker : ∀ {X Y : FoamCat P k C} (f : X ⟶ Y),
    (FoamCat₀.reduce P k C).map f = 0 ↔
      ∃ N, IsFoam P k X.web Y.web (Y.shift - X.shift - 4) N ∧ P.teeVal • N = f.val
  /-- Dot nilpotence `X² = 0` and parameter vanishing `T = 0` in `FoamCat₀`. -/
  fibre_nilpotence : ∀ (X : FoamCat P k C) (p : X.E),
    (FoamCat₀.reduce P k C).map (teeHom X) = 0 ∧
    (FoamCat₀.reduce P k C).map (dotHom X p) ≫
      (FoamCat₀.reduce P k C).map (dotHom (X.shiftBy 2) p) = 0
  /-- Strict commutation of `shiftFunctor` and `fibreReglue` with `FoamCat₀.reduce`. -/
  reduce_comm_shift_reglue : ∀ (n : ℤ) (θ : Perm C),
    FoamCat₀.reduce P k C ⋙ FoamCat₀.shiftFunctor P k C n =
      FoamCat.shiftFunctor P k C n ⋙ FoamCat₀.reduce P k C ∧
    FoamCat₀.reduce P k C ⋙ fibreReglue θ =
      FoamCat.reglue θ ⋙ FoamCat₀.reduce P k C
  /-- Faithful matrix erasure detects equality and cocycles in every quantum degree. -/
  erasure_faithful : ∀ (K L : Cx (FoamCat P k C)) (q : ℤ),
    Function.Injective (FoamCat.matrixForget K L q) ∧
    (∀ f : (FoamCat.homComplexQ K L q).V,
      (FoamCat.homComplexQ K L q).d f = 0 ↔
        Cx.homDifferential (k := k) (FoamCat.forgetCx K) (FoamCat.forgetCx L)
          (FoamCat.matrixForget K L q f) = 0)

/-- Constructive builder for `FibreShiftAndErasurePackage`. -/
def FibreShiftAndErasurePackage.build
    (R : Type) [CommRing R] [Invertible (2 : R)]
    (k : Type) [CommRing k] [Algebra k R]
    (P : Pigments R) (C : Type) : FibreShiftAndErasurePackage R k P C where
  shiftEquiv := shiftFunctorEquivalence
  fibreShiftEquiv := fibreShiftFunctorEquivalence
  fibreFinWebRepr := fibreFinWebIso
  reduce_ker := FoamCat₀.map_eq_zero_iff
  fibre_nilpotence X p := ⟨reduce_teeHom_eq_zero X, reduce_dot_comp_dot_eq_zero X p⟩
  reduce_comm_shift_reglue n θ := ⟨shiftFunctor_comm_reduce n, fibreReglue_comm_reduce θ⟩
  erasure_faithful K L q :=
    ⟨FoamCat.matrixForget_injective K L q, matrixForget_closed_iff K L q⟩

end ShiftActionAndFaithfulErasure

end FibreShiftAndErasure

/-! ## Section 4: Quantum-Graded All-Degree DG Enrichment, Small Matrix Models,
Planar DG Functors, and Reduced Quantum Fibre -/

section QuantumDGAndFibreEnhancement

variable {C C' I : Type}
  {R : Type} [CommRing R] [Invertible (2 : R)]
  {k : Type} [CommRing k] [Algebra k R] {P : Pigments R}

section QuantumHomAlgebra

/-- Left identity law for quantum-homogeneous composition `FoamCat.compQ` on matrices. -/
theorem compQ_id_left_val {X Y : FoamCat P k C} (q : ℤ) (f : X ⟶ FoamCat.shiftObj Y q) :
    (FoamCat.compQ 0 q (FoamCat.homMk X.web.proj
      ((IsFoam.id X.web).of_eq (by change (0 : ℤ) = X.shift + 0 - X.shift; omega))) f).val =
      f.val :=
  f.property.supported.proj_mul

/-- Right identity law for quantum-homogeneous composition `FoamCat.compQ` on matrices. -/
theorem compQ_id_right_val {X Y : FoamCat P k C} (q : ℤ) (f : X ⟶ FoamCat.shiftObj Y q) :
    (FoamCat.compQ q 0 f (FoamCat.homMk Y.web.proj
      ((IsFoam.id Y.web).of_eq (by change (0 : ℤ) = Y.shift + 0 - Y.shift; omega)))).val =
      f.val :=
  f.property.supported.mul_proj

/-- Matrix associativity for quantum-homogeneous composition `FoamCat.compQ`. -/
theorem compQ_assoc_val {X Y Z W : FoamCat P k C} (q r s : ℤ)
    (f : X ⟶ FoamCat.shiftObj Y q) (g : Y ⟶ FoamCat.shiftObj Z r)
    (h : Z ⟶ FoamCat.shiftObj W s) :
    (FoamCat.compQ (q + r) s (FoamCat.compQ q r f g) h).val =
      (FoamCat.compQ q (r + s) f (FoamCat.compQ r s g h)).val :=
  Matrix.mul_assoc f.val g.val h.val

/-- Zero annihilates `FoamCat.matrixCompQ` on the left. -/
theorem matrixCompQ_zero_left (K L N : Cx (FoamCat P k C)) (q r : ℤ)
    (g : (FoamCat.homComplexQ L N r).V) :
    FoamCat.matrixCompQ K L N q r 0 g = 0 := by
  simp only [map_zero, LinearMap.zero_apply]

/-- Zero annihilates `FoamCat.matrixCompQ` on the right. -/
theorem matrixCompQ_zero_right (K L N : Cx (FoamCat P k C)) (q r : ℤ)
    (f : (FoamCat.homComplexQ K L q).V) :
    FoamCat.matrixCompQ K L N q r f 0 = 0 := by
  simp only [map_zero]

/-- `homIdQ` acts as a left unit for `matrixCompQ` at quantum degree `0 + q`. -/
theorem matrixCompQ_id_left_forget (K L : Cx (FoamCat P k C)) (q : ℤ)
    (f : (FoamCat.homComplexQ K L q).V) :
    FoamCat.matrixForget K L (0 + q) (FoamCat.matrixCompQ K K L 0 q (FoamCat.homIdQ K) f) =
      FoamCat.matrixForget K L q f := by
  rw [FoamCat.matrixForget_compQ, FoamCat.matrixForget_id, Category.id_comp]

/-- `homIdQ` acts as a right unit for `matrixCompQ` at quantum degree `q + 0`. -/
theorem matrixCompQ_id_right_forget (K L : Cx (FoamCat P k C)) (q : ℤ)
    (f : (FoamCat.homComplexQ K L q).V) :
    FoamCat.matrixForget K L (q + 0) (FoamCat.matrixCompQ K L L q 0 f (FoamCat.homIdQ L)) =
      FoamCat.matrixForget K L q f := by
  rw [FoamCat.matrixForget_compQ, FoamCat.matrixForget_id, Category.comp_id]

/-- Associativity of `matrixCompQ` detected by faithful degree erasure. -/
theorem matrixCompQ_assoc_forget (K L N O : Cx (FoamCat P k C)) (q r s : ℤ)
    (f : (FoamCat.homComplexQ K L q).V) (g : (FoamCat.homComplexQ L N r).V)
    (h : (FoamCat.homComplexQ N O s).V) :
    FoamCat.matrixForget K O ((q + r) + s)
        (FoamCat.matrixCompQ K N O (q + r) s (FoamCat.matrixCompQ K L N q r f g) h) =
      FoamCat.matrixForget K O (q + (r + s))
        (FoamCat.matrixCompQ K L O q (r + s) f (FoamCat.matrixCompQ L N O r s g h)) := by
  simp only [FoamCat.matrixForget_compQ, Category.assoc]

/-- Inclusion of each quantum summand `FoamCat.homIncl` is injective. -/
theorem homIncl_injective (K L : Cx (FoamCat P k C)) (q : ℤ) :
    Function.Injective (FoamCat.homIncl K L q) :=
  @DirectSum.of_injective ℤ (fun r => (FoamCat.homComplexQ K L r).V) _ (Classical.decEq ℤ) q

/-- Recover an unshifted matrix from the quantum-zero summand `homComplexQ K L 0`. -/
def matrixFromZero (K L : Cx (FoamCat P k C)) :
    (FoamCat.homComplexQ K L 0).V →ₗ[k] (K.X ⟶ L.X) where
  toFun f i j := ⟨(f i j).val, (f i j).property.of_eq
    (congrArg (· - (K.X.X i).shift) (add_zero (L.X.X j).shift))⟩
  map_add' _ _ := funext fun _ => funext fun _ => Subtype.ext rfl
  map_smul' _ _ := funext fun _ => funext fun _ => Subtype.ext rfl

/-- Linear map packaging `FoamCat.matrixAtZero`. -/
def matrixToZero (K L : Cx (FoamCat P k C)) :
    (K.X ⟶ L.X) →ₗ[k] (FoamCat.homComplexQ K L 0).V where
  toFun := FoamCat.matrixAtZero K L
  map_add' _ _ := funext fun _ => funext fun _ => Subtype.ext rfl
  map_smul' _ _ := funext fun _ => funext fun _ => Subtype.ext rfl

theorem matrixFromZero_toZero (K L : Cx (FoamCat P k C)) (f : K.X ⟶ L.X) :
    matrixFromZero K L (matrixToZero K L f) = f :=
  funext fun _ => funext fun _ => Subtype.ext rfl

theorem matrixToZero_fromZero (K L : Cx (FoamCat P k C)) (f : (FoamCat.homComplexQ K L 0).V) :
    matrixToZero K L (matrixFromZero K L f) = f :=
  funext fun _ => funext fun _ => Subtype.ext rfl

/-- Canonical chain map identifying `Cx.homComplex₀ K L` with the quantum-zero summand
`FoamCat.homComplexQ K L 0`. -/
def homComplexZeroToQ (K L : Cx (FoamCat P k C)) :
    GComplex.Hom (Cx.homComplex₀ (k := k) K L) (FoamCat.homComplexQ K L 0) where
  f := matrixToZero K L
  comm := LinearMap.ext fun f => FoamCat.matrixForget_injective K L 0 <| by
    change FoamCat.matrixForget K L 0
        (FoamCat.matrixAtZero K L (Cx.homDifferential (k := k) K L f)) =
      FoamCat.matrixForget K L 0 ((FoamCat.homComplexQ K L 0).d (FoamCat.matrixAtZero K L f))
    rw [FoamCat.matrixForget_atZero, FoamCat.matrixForget_d, FoamCat.matrixForget_atZero,
      Cx.matrixMap_differential]
    rfl
  deg_le h q := by
    intro x hx
    change x ∈ Cx.homBideg (k := k) K L h q at hx
    rw [FoamCat.homComplexQ_deg]
    by_cases hq : q = 0
    · subst hq
      rw [ite_eq_left rfl]
      rw [Cx.homBideg, ite_eq_left rfl] at hx
      intro i j hij
      exact hx i j fun hz => hij (Subtype.ext (congrArg (fun m : K.X.X i ⟶ L.X.X j => m.val) hz))
    · rw [Cx.homBideg, ite_eq_right hq, Submodule.mem_bot] at hx
      subst hx
      simp only [zero_mem]

/-- Inverse chain map identifying `FoamCat.homComplexQ K L 0` with `Cx.homComplex₀ K L`. -/
def homComplexQToZero (K L : Cx (FoamCat P k C)) :
    GComplex.Hom (FoamCat.homComplexQ K L 0) (Cx.homComplex₀ (k := k) K L) where
  f := matrixFromZero K L
  comm := LinearMap.ext fun f => by
    have hc : matrixToZero K L ((Cx.homComplex₀ (k := k) K L).d (matrixFromZero K L f)) =
        (FoamCat.homComplexQ K L 0).d (matrixToZero K L (matrixFromZero K L f)) :=
      (homComplexZeroToQ K L).comm_apply (matrixFromZero K L f)
    rw [matrixToZero_fromZero] at hc
    change matrixFromZero K L ((FoamCat.homComplexQ K L 0).d f) =
      (Cx.homComplex₀ (k := k) K L).d (matrixFromZero K L f)
    simpa only [matrixFromZero_toZero] using congrArg (matrixFromZero K L) hc.symm
  deg_le h q := by
    intro x hx
    rw [FoamCat.homComplexQ_deg] at hx
    by_cases hq : q = 0
    · subst hq
      rw [ite_eq_left rfl] at hx
      change matrixFromZero K L x ∈ Cx.homBideg (k := k) K L h 0
      rw [Cx.homBideg, ite_eq_left rfl]
      intro i j hij
      exact hx i j fun hz => hij (Subtype.ext
        (congrArg (fun m : K.X.X i ⟶ FoamCat.shiftObj (L.X.X j) 0 => m.val) hz))
    · rw [ite_eq_right hq, Submodule.mem_bot] at hx
      subst hx
      simp only [zero_mem]

theorem homComplexQToZero_comp_to (K L : Cx (FoamCat P k C)) (f : (Cx.homComplex₀ (k := k) K L).V) :
    (homComplexQToZero K L).f ((homComplexZeroToQ K L).f f) = f :=
  matrixFromZero_toZero K L f

theorem homComplexZeroToQ_comp_from (K L : Cx (FoamCat P k C)) (f : (FoamCat.homComplexQ K L 0).V) :
    (homComplexZeroToQ K L).f ((homComplexQToZero K L).f f) = f :=
  matrixToZero_fromZero K L f

/-- `FoamCat.matrixIncl` sends the identity matrix to `FoamCat.homId`. -/
theorem matrixIncl_id (K : Cx (FoamCat P k C)) :
    FoamCat.matrixIncl K K (𝟙 K.X) = FoamCat.homId K := rfl

/-- `FoamCat.matrixIncl` is injective. -/
theorem matrixIncl_injective (K L : Cx (FoamCat P k C)) :
    Function.Injective (FoamCat.matrixIncl (P := P) (k := k) K L) := by
  intro f g h
  have h0 : matrixToZero K L f = matrixToZero K L g := homIncl_injective K L 0 h
  simpa only [matrixFromZero_toZero] using congrArg (matrixFromZero K L) h0

/-- Every chain map includes as a closed degree-`(0,0)` element in the full bigraded Hom complex. -/
theorem matrixIncl_closed_of_hom {K L : Cx (FoamCat P k C)} (φ : K ⟶ L) :
    (FoamCat.homComplex K L).d (FoamCat.matrixIncl K L φ.f) = 0 := by
  rw [FoamCat.matrixIncl_d]
  change FoamCat.matrixIncl K L ((Cx.homComplex₀ (k := k) K L).d φ.f) = 0
  rw [Cx.Hom.closed φ, map_zero]

/-- `FoamCat.matrixIncl` intertwines matrix parity with the full Hom complex parity. -/
theorem matrixIncl_sign (K L : Cx (FoamCat P k C)) (f : K.X ⟶ L.X) :
    (FoamCat.homComplex K L).sgn (FoamCat.matrixIncl K L f) =
      FoamCat.matrixIncl K L (Cx.matrixSign (k := k) K L f) := by
  change (FoamCat.homComplex K L).sgn (FoamCat.homIncl K L 0 (FoamCat.matrixAtZero K L f)) =
    FoamCat.homIncl K L 0 (FoamCat.matrixAtZero K L (Cx.matrixSign (k := k) K L f))
  rw [FoamCat.hom_sign_incl]
  apply congrArg (FoamCat.homIncl K L 0)
  apply FoamCat.matrixForget_injective K L 0
  rw [FoamCat.matrixForget_sign, FoamCat.matrixForget_atZero, FoamCat.matrixForget_atZero,
    Cx.matrixMap_sign]
  rfl

/-- Explicit formula for `DGCat.compL` on included quantum summands of `FoamCat.dgCatOn`. -/
theorem dgCatOn_compL_incl (W : I → Cx (FoamCat P k C)) (a b c : I) (q r : ℤ)
    (f : (FoamCat.homComplexQ (W a) (W b) q).V) (g : (FoamCat.homComplexQ (W b) (W c) r).V) :
    (FoamCat.dgCatOn W).compL a b c (FoamCat.homIncl (W b) (W c) r g)
        (FoamCat.homIncl (W a) (W b) q f) =
      FoamCat.homIncl (W a) (W c) (q + r) (FoamCat.matrixCompQ (W a) (W b) (W c) q r f g) :=
  (TensorProduct.lift.tmul _ _).trans (FoamCat.homCompL_incl (W a) (W b) (W c) q r f g)

end QuantumHomAlgebra

section ReducedQuantumFibre

/-- Exact entrywise kernel characterization for `FoamCat.Reduced.reduceQ`. -/
theorem reduceQ_eq_zero_iff (K L : Cx (FoamCat P k C)) (q : ℤ)
    (f : (FoamCat.homComplexQ K L q).V) :
    (FoamCat.Reduced.reduceQ K L q).f f = 0 ↔
      ∀ i j, ∃ N, IsFoam P k (K.X.X i).web (L.X.X j).web
        ((L.X.X j).shift + q - (K.X.X i).shift - 4) N ∧ P.teeVal • N = (f i j).val := by
  constructor
  · intro h i j
    have hij : (FoamCat₀.reduce P k C).map (f i j) = 0 := congrFun (congrFun h i) j
    exact (FoamCat₀.map_eq_zero_iff (f i j)).1 hij
  · intro h
    funext i j
    exact (FoamCat₀.map_eq_zero_iff (f i j)).2 (h i j)

/-- `FoamCat.reduceFamily` is surjective on every Hom complex. -/
theorem reduceFamily_surjective (W : I → Cx (FoamCat P k C)) (i j : I) :
    Function.Surjective ((FoamCat.reduceFamily W).map i j).f :=
  FoamCat.Reduced.reduceHom_surjective (W i) (W j)

/-- The canonical degree-aware reduction dg functor between the canonical small dg categories
`FoamCat.finDGCat` and `FoamCat.Reduced.finDGCat`. -/
def reduceFinDGCat (P : Pigments R) (k : Type) [CommRing k] [Algebra k R] (C : Type) :
    DGFunctor (FoamCat.finDGCat P k C) (FoamCat.Reduced.finDGCat P k C) :=
  FoamCat.reduceFamily fun K : Cx.FinModel (FoamCat.finCategory P k C) =>
    (Cx.map (inducedFunctor _)).obj K.toCx

/-- `reduceFinDGCat` is surjective on every Hom complex of the small dg enhancement. -/
theorem reduceFinDGCat_surjective (K L : (FoamCat.finDGCat P k C).Obj) :
    Function.Surjective ((reduceFinDGCat P k C).map K L).f :=
  FoamCat.Reduced.reduceHom_surjective _ _

/-- Include a degree-zero matrix into the reduced full bigraded Hom complex via `reduceHom`. -/
def reducedMatrixIncl (K L : Cx (FoamCat P k C)) :
    (K.X ⟶ L.X) →ₗ[k] (FoamCat.Reduced.homComplex K L).V :=
  (FoamCat.Reduced.reduceHom K L).f ∘ₗ FoamCat.matrixIncl K L

theorem reducedMatrixIncl_id (K : Cx (FoamCat P k C)) :
    reducedMatrixIncl K K (𝟙 K.X) = FoamCat.Reduced.homId K := rfl

theorem reducedMatrixIncl_homog (K L : Cx (FoamCat P k C)) (h : ℤ) (f : K.X ⟶ L.X)
    (hf : IsHomog K.deg L.deg h f) :
    reducedMatrixIncl K L f ∈ (FoamCat.Reduced.homComplex K L).deg h 0 :=
  (FoamCat.Reduced.reduceHom K L).deg_le h 0 (FoamCat.matrixIncl_homog K L h f hf)

theorem reducedMatrixIncl_d (K L : Cx (FoamCat P k C)) (f : K.X ⟶ L.X) :
    (FoamCat.Reduced.homComplex K L).d (reducedMatrixIncl K L f) =
      reducedMatrixIncl K L (Cx.homDifferential (k := k) K L f) := by
  change (FoamCat.Reduced.homComplex K L).d
      ((FoamCat.Reduced.reduceHom K L).f (FoamCat.matrixIncl K L f)) = _
  rw [← (FoamCat.Reduced.reduceHom K L).comm_apply, FoamCat.matrixIncl_d]
  rfl

theorem reducedMatrixIncl_comp (K L N : Cx (FoamCat P k C)) (f : K.X ⟶ L.X) (g : L.X ⟶ N.X) :
    FoamCat.Reduced.homCompL K L N (reducedMatrixIncl L N g) (reducedMatrixIncl K L f) =
      reducedMatrixIncl K N (f ≫ g) := by
  change FoamCat.Reduced.homCompL K L N
      ((FoamCat.Reduced.reduceHom L N).f (FoamCat.matrixIncl L N g))
      ((FoamCat.Reduced.reduceHom K L).f (FoamCat.matrixIncl K L f)) = _
  rw [← FoamCat.Reduced.homCompL_reduce, FoamCat.matrixIncl_comp]
  rfl

/-- Functorial reduction between the small `FinWeb` categories `FoamCat.finCategory` and
`FoamCat₀.finCategory`. -/
def finCategoryReduce : FoamCat.finCategory P k C ⥤ FoamCat₀.finCategory P k C where
  obj W := W
  map f := InducedCategory.homMk ((FoamCat₀.reduce P k C).map f.hom)
  map_id W := InducedCategory.hom_ext ((FoamCat₀.reduce P k C).map_id (W.toFoam P k))
  map_comp f g := InducedCategory.hom_ext ((FoamCat₀.reduce P k C).map_comp f.hom g.hom)

/-- `finCategoryReduce` is additive on morphisms. -/
theorem finCategoryReduce_map_add {W W' : FoamCat.finCategory P k C} (f g : W ⟶ W') :
    finCategoryReduce.map (f + g) = finCategoryReduce.map f + finCategoryReduce.map g :=
  InducedCategory.hom_ext ((FoamCat₀.reduce P k C).map_add)

/-- Realization of small reduced complexes commutes strictly with `FoamCat₀.reduceCx`. -/
theorem realizeFinCx_comm_reduce (K : Cx (FoamCat.finCategory P k C)) :
    letI : (finCategoryReduce (P := P) (k := k) (C := C)).Additive :=
      ⟨fun {_ _ _ _} => finCategoryReduce_map_add _ _⟩
    FoamCat₀.realizeFinCx.obj ((Cx.map finCategoryReduce).obj K) =
      FoamCat₀.reduceCx.obj ((Cx.map (inducedFunctor _)).obj K) := rfl

end ReducedQuantumFibre

section PlanarDGFunctors

/-- Boundary reindexing lifted to finite foam complexes. -/
def reindexCx (f : C' ↪ C) : Cx (FoamCat P k C) ⥤ Cx (FoamCat P k C') :=
  Cx.map (FoamCat.reindex f)

/-- Boundary regluing lifted to finite foam complexes. -/
def reglueCx (θ : Perm C) : Cx (FoamCat P k C) ⥤ Cx (FoamCat P k C) :=
  Cx.map (FoamCat.reglue θ)

/-- Boundary reindexing preserves quantum-homogeneous composition `FoamCat.compQ`. -/
theorem reindex_compQ (f : C' ↪ C) {X Y Z : FoamCat P k C} (q r : ℤ)
    (u : X ⟶ FoamCat.shiftObj Y q) (v : Y ⟶ FoamCat.shiftObj Z r) :
    ((FoamCat.reindex f).map (FoamCat.compQ q r u v)).val =
      (FoamCat.compQ q r
        (show (FoamCat.reindex f).obj X ⟶ FoamCat.shiftObj ((FoamCat.reindex f).obj Y) q from
          (FoamCat.reindex f).map u)
        (show (FoamCat.reindex f).obj Y ⟶ FoamCat.shiftObj ((FoamCat.reindex f).obj Z) r from
          (FoamCat.reindex f).map v)).val := by
  change (X.web.reindex f).proj ⬝ (u.val ⬝ v.val) =
    ((X.web.reindex f).proj ⬝ u.val) ⬝ ((Y.web.reindex f).proj ⬝ v.val)
  have h : ((X.web.reindex f).proj ⬝ u.val) ⬝ (Y.web.reindex f).proj =
      (X.web.reindex f).proj ⬝ u.val := (u.property.supported.reindex f).mul_proj
  rw [← Matrix.mul_assoc ((X.web.reindex f).proj ⬝ u.val), h]
  exact (Matrix.mul_assoc _ _ _).symm

/-- Boundary regluing preserves quantum-homogeneous composition `FoamCat.compQ`. -/
theorem reglue_compQ (θ : Perm C) {X Y Z : FoamCat P k C} (q r : ℤ)
    (u : X ⟶ FoamCat.shiftObj Y q) (v : Y ⟶ FoamCat.shiftObj Z r) :
    ((FoamCat.reglue θ).map (FoamCat.compQ q r u v)).val =
      (FoamCat.compQ q r
        (show (FoamCat.reglue θ).obj X ⟶ FoamCat.shiftObj ((FoamCat.reglue θ).obj Y) q from
          (FoamCat.reglue θ).map u)
        (show (FoamCat.reglue θ).obj Y ⟶ FoamCat.shiftObj ((FoamCat.reglue θ).obj Z) r from
          (FoamCat.reglue θ).map v)).val := rfl

/-- Boundary reindexing induces a chain map on each quantum-`q` Hom summand. -/
def reindexHomComplexQ (f : C' ↪ C) (K L : Cx (FoamCat P k C)) (q : ℤ) :
    GComplex.Hom (FoamCat.homComplexQ K L q)
      (FoamCat.homComplexQ ((reindexCx f).obj K) ((reindexCx f).obj L) q) := by
  haveI : (FoamCat.reindex (P := P) (k := k) f).Linear k := ⟨fun _ _ => reindex_map_smul f _ _⟩
  exact
    { f := (Cx.homComplexMap₀ (FoamCat.reindex f) K ((FoamCat.shiftCx q).obj L)).f
      comm := (Cx.homComplexMap₀ (FoamCat.reindex f) K ((FoamCat.shiftCx q).obj L)).comm
      deg_le := fun h r =>
        (Cx.homComplexMap₀ (FoamCat.reindex f) K ((FoamCat.shiftCx q).obj L)).deg_le h (r - q) }

/-- Boundary reindexing induces a bigraded chain map on full foam Hom complexes. -/
def reindexHomComplex (f : C' ↪ C) (K L : Cx (FoamCat P k C)) :
    GComplex.Hom (FoamCat.homComplex K L)
      (FoamCat.homComplex ((reindexCx f).obj K) ((reindexCx f).obj L)) :=
  GComplex.Hom.sumFamily (reindexHomComplexQ f K L)

theorem reindexHomComplex_incl (f : C' ↪ C) (K L : Cx (FoamCat P k C)) (q : ℤ)
    (u : (FoamCat.homComplexQ K L q).V) :
    (reindexHomComplex f K L).f (FoamCat.homIncl K L q u) =
      FoamCat.homIncl ((reindexCx f).obj K) ((reindexCx f).obj L) q
        ((reindexHomComplexQ f K L q).f u) :=
  GComplex.Hom.sumFamily_incl (reindexHomComplexQ f K L) q u

theorem reindexHomComplexQ_comp (f : C' ↪ C) (K L N : Cx (FoamCat P k C)) (q r : ℤ)
    (u : (FoamCat.homComplexQ K L q).V) (v : (FoamCat.homComplexQ L N r).V) :
    (reindexHomComplexQ f K N (q + r)).f (FoamCat.matrixCompQ K L N q r u v) =
      FoamCat.matrixCompQ ((reindexCx f).obj K) ((reindexCx f).obj L) ((reindexCx f).obj N) q r
        ((reindexHomComplexQ f K L q).f u) ((reindexHomComplexQ f L N r).f v) := by
  funext i j
  apply FoamCat.hom_ext
  change ((K.X.X i).web.reindex f).proj ⬝ (FoamCat.matrixCompQ K L N q r u v i j).val =
    (FoamCat.matrixCompQ ((reindexCx f).obj K) ((reindexCx f).obj L)
      ((reindexCx f).obj N) q r
      ((reindexHomComplexQ f K L q).f u) ((reindexHomComplexQ f L N r).f v) i j).val
  rw [FoamCat.matrixCompQ_apply_val, FoamCat.matrixCompQ_apply_val, Matrix.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  exact reindex_compQ f q r (u i t) (v t j)

theorem reindexHomComplex_comp (f : C' ↪ C) (K L N : Cx (FoamCat P k C))
    (v : (FoamCat.homComplex L N).V) (u : (FoamCat.homComplex K L).V) :
    (reindexHomComplex f K N).f (FoamCat.homCompL K L N v u) =
      FoamCat.homCompL ((reindexCx f).obj K) ((reindexCx f).obj L) ((reindexCx f).obj N)
        ((reindexHomComplex f L N).f v) ((reindexHomComplex f K L).f u) := by
  have H : (FoamCat.homCompL K L N).compr₂ (reindexHomComplex f K N).f =
      (FoamCat.homCompL ((reindexCx f).obj K) ((reindexCx f).obj L) ((reindexCx f).obj N)).compl₁₂
        (reindexHomComplex f L N).f (reindexHomComplex f K L).f :=
    QuantumSum.bilinear_ext _ _ fun r q v u =>
      show (reindexHomComplex f K N).f
          (FoamCat.homCompL K L N (FoamCat.homIncl L N r v) (FoamCat.homIncl K L q u)) =
        FoamCat.homCompL ((reindexCx f).obj K) ((reindexCx f).obj L) ((reindexCx f).obj N)
          ((reindexHomComplex f L N).f (FoamCat.homIncl L N r v))
          ((reindexHomComplex f K L).f (FoamCat.homIncl K L q u)) from by
        simp only [FoamCat.homCompL_incl, reindexHomComplex_incl, reindexHomComplexQ_comp]
  exact LinearMap.congr_fun (LinearMap.congr_fun H v) u

theorem reindexHomComplex_id (f : C' ↪ C) (K : Cx (FoamCat P k C)) :
    (reindexHomComplex f K K).f (FoamCat.homId K) = FoamCat.homId ((reindexCx f).obj K) := by
  change (reindexHomComplex f K K).f (FoamCat.homIncl K K 0 (FoamCat.homIdQ K)) =
    FoamCat.homIncl ((reindexCx f).obj K) ((reindexCx f).obj K) 0
      (FoamCat.homIdQ ((reindexCx f).obj K))
  rw [reindexHomComplex_incl]
  apply congrArg (FoamCat.homIncl ((reindexCx f).obj K) ((reindexCx f).obj K) 0)
  funext i j
  by_cases h : i = j
  · subst h
    apply FoamCat.hom_ext
    change (((K.X.X i).web.reindex f).proj : Matrix _ _ R) ⬝ ((𝟙 K.X) i i).val =
      ((𝟙 ((reindexCx f).obj K).X) i i).val
    rw [Mat_.id_apply_self, Mat_.id_apply_self]
    exact Web.reindex_proj_mul_proj (K.X.X i).web f
  · apply FoamCat.hom_ext
    change (((K.X.X i).web.reindex f).proj : Matrix _ _ R) ⬝ ((𝟙 K.X) i j).val =
      ((𝟙 ((reindexCx f).obj K).X) i j).val
    rw [Mat_.id_apply_of_ne K.X i j h, Mat_.id_apply_of_ne ((reindexCx f).obj K).X i j h]
    exact Matrix.mul_zero _

/-- Planar boundary reindexing as an exact `DGFunctor` on any small family of finite foam
complexes (bridging `Planar`, `Shift`, and `Quantum`). -/
def reindexDGFunctor (f : C' ↪ C) (W : I → Cx (FoamCat P k C)) :
    DGFunctor (FoamCat.dgCatOn W)
      (FoamCat.dgCatOn fun i => (reindexCx f).obj (W i)) where
  obj i := i
  map i j := reindexHomComplex f (W i) (W j)
  map_id i := reindexHomComplex_id f (W i)
  map_comp i j l u v := by
    change (reindexHomComplex f (W i) (W l)).f
      (TensorProduct.lift (FoamCat.homCompL (W i) (W j) (W l)) (v ⊗ₜ u)) =
      TensorProduct.lift (FoamCat.homCompL _ _ _)
        ((reindexHomComplex f (W j) (W l)).f v ⊗ₜ (reindexHomComplex f (W i) (W j)).f u)
    rw [TensorProduct.lift.tmul, TensorProduct.lift.tmul]
    exact reindexHomComplex_comp f (W i) (W j) (W l) v u

/-- Boundary regluing induces a chain map on each quantum-`q` Hom summand. -/
def reglueHomComplexQ (θ : Perm C) (K L : Cx (FoamCat P k C)) (q : ℤ) :
    GComplex.Hom (FoamCat.homComplexQ K L q)
      (FoamCat.homComplexQ ((reglueCx θ).obj K) ((reglueCx θ).obj L) q) := by
  haveI : (FoamCat.reglue (P := P) (k := k) θ).Linear k := ⟨fun _ _ => rfl⟩
  exact
    { f := (Cx.homComplexMap₀ (FoamCat.reglue θ) K ((FoamCat.shiftCx q).obj L)).f
      comm := (Cx.homComplexMap₀ (FoamCat.reglue θ) K ((FoamCat.shiftCx q).obj L)).comm
      deg_le := fun h r =>
        (Cx.homComplexMap₀ (FoamCat.reglue θ) K ((FoamCat.shiftCx q).obj L)).deg_le h (r - q) }

/-- Boundary regluing induces a bigraded chain map on full foam Hom complexes. -/
def reglueHomComplex (θ : Perm C) (K L : Cx (FoamCat P k C)) :
    GComplex.Hom (FoamCat.homComplex K L)
      (FoamCat.homComplex ((reglueCx θ).obj K) ((reglueCx θ).obj L)) :=
  GComplex.Hom.sumFamily (reglueHomComplexQ θ K L)

theorem reglueHomComplex_incl (θ : Perm C) (K L : Cx (FoamCat P k C)) (q : ℤ)
    (u : (FoamCat.homComplexQ K L q).V) :
    (reglueHomComplex θ K L).f (FoamCat.homIncl K L q u) =
      FoamCat.homIncl ((reglueCx θ).obj K) ((reglueCx θ).obj L) q
        ((reglueHomComplexQ θ K L q).f u) :=
  GComplex.Hom.sumFamily_incl (reglueHomComplexQ θ K L) q u

theorem reglueHomComplexQ_comp (θ : Perm C) (K L N : Cx (FoamCat P k C)) (q r : ℤ)
    (u : (FoamCat.homComplexQ K L q).V) (v : (FoamCat.homComplexQ L N r).V) :
    (reglueHomComplexQ θ K N (q + r)).f (FoamCat.matrixCompQ K L N q r u v) =
      FoamCat.matrixCompQ ((reglueCx θ).obj K) ((reglueCx θ).obj L) ((reglueCx θ).obj N) q r
        ((reglueHomComplexQ θ K L q).f u) ((reglueHomComplexQ θ L N r).f v) := by
  funext i j
  apply FoamCat.hom_ext
  change (FoamCat.matrixCompQ K L N q r u v i j).val =
    (FoamCat.matrixCompQ ((reglueCx θ).obj K) ((reglueCx θ).obj L)
      ((reglueCx θ).obj N) q r
      ((reglueHomComplexQ θ K L q).f u) ((reglueHomComplexQ θ L N r).f v) i j).val
  rw [FoamCat.matrixCompQ_apply_val, FoamCat.matrixCompQ_apply_val]
  rfl

theorem reglueHomComplex_comp (θ : Perm C) (K L N : Cx (FoamCat P k C))
    (v : (FoamCat.homComplex L N).V) (u : (FoamCat.homComplex K L).V) :
    (reglueHomComplex θ K N).f (FoamCat.homCompL K L N v u) =
      FoamCat.homCompL ((reglueCx θ).obj K) ((reglueCx θ).obj L) ((reglueCx θ).obj N)
        ((reglueHomComplex θ L N).f v) ((reglueHomComplex θ K L).f u) := by
  have H : (FoamCat.homCompL K L N).compr₂ (reglueHomComplex θ K N).f =
      (FoamCat.homCompL ((reglueCx θ).obj K) ((reglueCx θ).obj L) ((reglueCx θ).obj N)).compl₁₂
        (reglueHomComplex θ L N).f (reglueHomComplex θ K L).f :=
    QuantumSum.bilinear_ext _ _ fun r q v u =>
      show (reglueHomComplex θ K N).f
          (FoamCat.homCompL K L N (FoamCat.homIncl L N r v) (FoamCat.homIncl K L q u)) =
        FoamCat.homCompL ((reglueCx θ).obj K) ((reglueCx θ).obj L) ((reglueCx θ).obj N)
          ((reglueHomComplex θ L N).f (FoamCat.homIncl L N r v))
          ((reglueHomComplex θ K L).f (FoamCat.homIncl K L q u)) from by
        simp only [FoamCat.homCompL_incl, reglueHomComplex_incl, reglueHomComplexQ_comp]
  exact LinearMap.congr_fun (LinearMap.congr_fun H v) u

theorem reglueHomComplex_id (θ : Perm C) (K : Cx (FoamCat P k C)) :
    (reglueHomComplex θ K K).f (FoamCat.homId K) = FoamCat.homId ((reglueCx θ).obj K) := by
  change (reglueHomComplex θ K K).f (FoamCat.homIncl K K 0 (FoamCat.homIdQ K)) =
    FoamCat.homIncl ((reglueCx θ).obj K) ((reglueCx θ).obj K) 0
      (FoamCat.homIdQ ((reglueCx θ).obj K))
  rw [reglueHomComplex_incl]
  apply congrArg (FoamCat.homIncl ((reglueCx θ).obj K) ((reglueCx θ).obj K) 0)
  funext i j
  by_cases h : i = j
  · subst h
    apply FoamCat.hom_ext
    change ((𝟙 K.X) i i).val = ((𝟙 ((reglueCx θ).obj K).X) i i).val
    rw [Mat_.id_apply_self, Mat_.id_apply_self]
    exact (Web.reglue_proj (K.X.X i).web θ).symm
  · apply FoamCat.hom_ext
    change ((𝟙 K.X) i j).val = ((𝟙 ((reglueCx θ).obj K).X) i j).val
    rw [Mat_.id_apply_of_ne K.X i j h, Mat_.id_apply_of_ne ((reglueCx θ).obj K).X i j h]
    rfl

/-- Planar boundary regluing as an exact `DGFunctor` on any small family of finite foam
complexes (bridging `Planar`, `Shift`, and `Quantum`). -/
def reglueDGFunctor (θ : Perm C) (W : I → Cx (FoamCat P k C)) :
    DGFunctor (FoamCat.dgCatOn W)
      (FoamCat.dgCatOn fun i => (reglueCx θ).obj (W i)) where
  obj i := i
  map i j := reglueHomComplex θ (W i) (W j)
  map_id i := reglueHomComplex_id θ (W i)
  map_comp i j l u v := by
    change (reglueHomComplex θ (W i) (W l)).f
      (TensorProduct.lift (FoamCat.homCompL (W i) (W j) (W l)) (v ⊗ₜ u)) =
      TensorProduct.lift (FoamCat.homCompL _ _ _)
        ((reglueHomComplex θ (W j) (W l)).f v ⊗ₜ (reglueHomComplex θ (W i) (W j)).f u)
    rw [TensorProduct.lift.tmul, TensorProduct.lift.tmul]
    exact reglueHomComplex_comp θ (W i) (W j) (W l) v u

/-- Boundary reindexing induces a chain map on each reduced quantum-`q` Hom summand. -/
def reducedReindexHomComplexQ (f : C' ↪ C) (K L : Cx (FoamCat P k C)) (q : ℤ) :
    GComplex.Hom (FoamCat.Reduced.homComplexQ K L q)
      (FoamCat.Reduced.homComplexQ ((reindexCx f).obj K) ((reindexCx f).obj L) q) := by
  haveI : (fibreReindex (P := P) (k := k) f).Additive :=
    ⟨fun {_ _ _ _} => fibreReindex_map_add f _ _⟩
  haveI : (fibreReindex (P := P) (k := k) f).Linear k :=
    ⟨fun {_ _} _ _ => fibreReindex_map_smul f _ _⟩
  exact
    { f := (Cx.homComplexMap₀ (fibreReindex f) (FoamCat₀.reduceCx.obj K)
        ((FoamCat₀.shiftCx q).obj (FoamCat₀.reduceCx.obj L))).f
      comm := (Cx.homComplexMap₀ (fibreReindex f) (FoamCat₀.reduceCx.obj K)
        ((FoamCat₀.shiftCx q).obj (FoamCat₀.reduceCx.obj L))).comm
      deg_le := fun h r => (Cx.homComplexMap₀ (fibreReindex f) (FoamCat₀.reduceCx.obj K)
        ((FoamCat₀.shiftCx q).obj (FoamCat₀.reduceCx.obj L))).deg_le h (r - q) }

/-- Boundary reindexing induces a bigraded chain map on full reduced foam Hom complexes. -/
def reducedReindexHomComplex (f : C' ↪ C) (K L : Cx (FoamCat P k C)) :
    GComplex.Hom (FoamCat.Reduced.homComplex K L)
      (FoamCat.Reduced.homComplex ((reindexCx f).obj K) ((reindexCx f).obj L)) :=
  GComplex.Hom.sumFamily (reducedReindexHomComplexQ f K L)

theorem reducedReindexHomComplex_reduce (f : C' ↪ C) (K L : Cx (FoamCat P k C))
    (u : (FoamCat.homComplex K L).V) :
    (reducedReindexHomComplex f K L).f ((FoamCat.Reduced.reduceHom K L).f u) =
      (FoamCat.Reduced.reduceHom ((reindexCx f).obj K) ((reindexCx f).obj L)).f
        ((reindexHomComplex f K L).f u) := by
  have H : (reducedReindexHomComplex f K L).f.comp (FoamCat.Reduced.reduceHom K L).f =
      (FoamCat.Reduced.reduceHom ((reindexCx f).obj K) ((reindexCx f).obj L)).f.comp
        (reindexHomComplex f K L).f := by
    apply GComplex.sum_ext
    intro q u
    change (reducedReindexHomComplex f K L).f
        ((FoamCat.Reduced.reduceHom K L).f (FoamCat.homIncl K L q u)) =
      (FoamCat.Reduced.reduceHom ((reindexCx f).obj K) ((reindexCx f).obj L)).f
        ((reindexHomComplex f K L).f (FoamCat.homIncl K L q u))
    rw [FoamCat.Reduced.reduceHom_incl, reindexHomComplex_incl, FoamCat.Reduced.reduceHom_incl]
    exact GComplex.Hom.sumFamily_incl (reducedReindexHomComplexQ f K L) q _
  exact LinearMap.congr_fun H u

/-- Planar boundary reindexing descends to an exact `DGFunctor` on the reduced quantum fibre
`FoamCat.Reduced.dgCatOn` (bridging `Planar`, `Fibre`, `Shift`, `Quantum`, and `QuantumFibre`). -/
def reducedReindexDGFunctor (f : C' ↪ C) (W : I → Cx (FoamCat P k C)) :
    DGFunctor (FoamCat.Reduced.dgCatOn W)
      (FoamCat.Reduced.dgCatOn fun i => (reindexCx f).obj (W i)) where
  obj i := i
  map i j := reducedReindexHomComplex f (W i) (W j)
  map_id i := by
    change (reducedReindexHomComplex f (W i) (W i)).f
      ((FoamCat.Reduced.reduceHom (W i) (W i)).f (FoamCat.homId (W i))) = _
    rw [reducedReindexHomComplex_reduce, reindexHomComplex_id]
    rfl
  map_comp i j l u v := by
    obtain ⟨u, rfl⟩ := FoamCat.Reduced.reduceHom_surjective (W i) (W j) u
    obtain ⟨v, rfl⟩ := FoamCat.Reduced.reduceHom_surjective (W j) (W l) v
    change (reducedReindexHomComplex f (W i) (W l)).f
      (FoamCat.Reduced.homCompL (W i) (W j) (W l)
        ((FoamCat.Reduced.reduceHom (W j) (W l)).f v)
        ((FoamCat.Reduced.reduceHom (W i) (W j)).f u)) =
      FoamCat.Reduced.homCompL _ _ _
        ((reducedReindexHomComplex f (W j) (W l)).f ((FoamCat.Reduced.reduceHom (W j) (W l)).f v))
        ((reducedReindexHomComplex f (W i) (W j)).f ((FoamCat.Reduced.reduceHom (W i) (W j)).f u))
    rw [← FoamCat.Reduced.homCompL_reduce, reducedReindexHomComplex_reduce,
      reducedReindexHomComplex_reduce, reducedReindexHomComplex_reduce,
      ← FoamCat.Reduced.homCompL_reduce, reindexHomComplex_comp]

/-- Boundary regluing induces a chain map on each reduced quantum-`q` Hom summand. -/
def reducedReglueHomComplexQ (θ : Perm C) (K L : Cx (FoamCat P k C)) (q : ℤ) :
    GComplex.Hom (FoamCat.Reduced.homComplexQ K L q)
      (FoamCat.Reduced.homComplexQ ((reglueCx θ).obj K) ((reglueCx θ).obj L) q) := by
  haveI : (fibreReglue (P := P) (k := k) θ).Additive :=
    ⟨fun {_ _ _ _} => fibreReglue_map_add θ _ _⟩
  haveI : (fibreReglue (P := P) (k := k) θ).Linear k :=
    ⟨fun {_ _} _ _ => fibreReglue_map_smul θ _ _⟩
  exact
    { f := (Cx.homComplexMap₀ (fibreReglue θ) (FoamCat₀.reduceCx.obj K)
        ((FoamCat₀.shiftCx q).obj (FoamCat₀.reduceCx.obj L))).f
      comm := (Cx.homComplexMap₀ (fibreReglue θ) (FoamCat₀.reduceCx.obj K)
        ((FoamCat₀.shiftCx q).obj (FoamCat₀.reduceCx.obj L))).comm
      deg_le := fun h r => (Cx.homComplexMap₀ (fibreReglue θ) (FoamCat₀.reduceCx.obj K)
        ((FoamCat₀.shiftCx q).obj (FoamCat₀.reduceCx.obj L))).deg_le h (r - q) }

/-- Boundary regluing induces a bigraded chain map on full reduced foam Hom complexes. -/
def reducedReglueHomComplex (θ : Perm C) (K L : Cx (FoamCat P k C)) :
    GComplex.Hom (FoamCat.Reduced.homComplex K L)
      (FoamCat.Reduced.homComplex ((reglueCx θ).obj K) ((reglueCx θ).obj L)) :=
  GComplex.Hom.sumFamily (reducedReglueHomComplexQ θ K L)

theorem reducedReglueHomComplex_reduce (θ : Perm C) (K L : Cx (FoamCat P k C))
    (u : (FoamCat.homComplex K L).V) :
    (reducedReglueHomComplex θ K L).f ((FoamCat.Reduced.reduceHom K L).f u) =
      (FoamCat.Reduced.reduceHom ((reglueCx θ).obj K) ((reglueCx θ).obj L)).f
        ((reglueHomComplex θ K L).f u) := by
  have H : (reducedReglueHomComplex θ K L).f.comp (FoamCat.Reduced.reduceHom K L).f =
      (FoamCat.Reduced.reduceHom ((reglueCx θ).obj K) ((reglueCx θ).obj L)).f.comp
        (reglueHomComplex θ K L).f := by
    apply GComplex.sum_ext
    intro q u
    change (reducedReglueHomComplex θ K L).f
        ((FoamCat.Reduced.reduceHom K L).f (FoamCat.homIncl K L q u)) =
      (FoamCat.Reduced.reduceHom ((reglueCx θ).obj K) ((reglueCx θ).obj L)).f
        ((reglueHomComplex θ K L).f (FoamCat.homIncl K L q u))
    rw [FoamCat.Reduced.reduceHom_incl, reglueHomComplex_incl, FoamCat.Reduced.reduceHom_incl]
    exact GComplex.Hom.sumFamily_incl (reducedReglueHomComplexQ θ K L) q _
  exact LinearMap.congr_fun H u

/-- Planar boundary regluing descends to an exact `DGFunctor` on the reduced quantum fibre
`FoamCat.Reduced.dgCatOn`. -/
def reducedReglueDGFunctor (θ : Perm C) (W : I → Cx (FoamCat P k C)) :
    DGFunctor (FoamCat.Reduced.dgCatOn W)
      (FoamCat.Reduced.dgCatOn fun i => (reglueCx θ).obj (W i)) where
  obj i := i
  map i j := reducedReglueHomComplex θ (W i) (W j)
  map_id i := by
    change (reducedReglueHomComplex θ (W i) (W i)).f
      ((FoamCat.Reduced.reduceHom (W i) (W i)).f (FoamCat.homId (W i))) = _
    rw [reducedReglueHomComplex_reduce, reglueHomComplex_id]
    rfl
  map_comp i j l u v := by
    obtain ⟨u, rfl⟩ := FoamCat.Reduced.reduceHom_surjective (W i) (W j) u
    obtain ⟨v, rfl⟩ := FoamCat.Reduced.reduceHom_surjective (W j) (W l) v
    change (reducedReglueHomComplex θ (W i) (W l)).f
      (FoamCat.Reduced.homCompL (W i) (W j) (W l)
        ((FoamCat.Reduced.reduceHom (W j) (W l)).f v)
        ((FoamCat.Reduced.reduceHom (W i) (W j)).f u)) =
      FoamCat.Reduced.homCompL _ _ _
        ((reducedReglueHomComplex θ (W j) (W l)).f ((FoamCat.Reduced.reduceHom (W j) (W l)).f v))
        ((reducedReglueHomComplex θ (W i) (W j)).f ((FoamCat.Reduced.reduceHom (W i) (W j)).f u))
    rw [← FoamCat.Reduced.homCompL_reduce, reducedReglueHomComplex_reduce,
      reducedReglueHomComplex_reduce, reducedReglueHomComplex_reduce,
      ← FoamCat.Reduced.homCompL_reduce, reglueHomComplex_comp]

end PlanarDGFunctors

section QuantumDGPackage

/-- Package 4: Quantum-graded all-degree dg enrichment, small `FinWeb` matrix dg models,
reduced quantum fibre dg enhancement, and planar dg functors
(bridging `Shift`, `Small`, `ForgetDegree`, `Quantum`, `QuantumFibre`, `Planar`, `Fibre`). -/
structure QuantumDGAndFibreEnhancementPackage
    (R : Type) [CommRing R] [Invertible (2 : R)]
    (k : Type) [CommRing k] [Algebra k R]
    (P : Pigments R) (C : Type) : Type 1 where
  /-- The canonical small all-quantum dg category of finite foam complexes. -/
  genericFinDG : DGCat k
  /-- The canonical small all-quantum reduced (`T = 0`) dg category. -/
  reducedFinDG : DGCat k
  /-- The quantum-preserving small reduced dg category `FoamCat₀.finDGCat₀`. -/
  reducedFinDG₀ : DGCat k
  /-- The canonical surjective reduction dg functor `genericFinDG → reducedFinDG`. -/
  reduceFinFunctor : DGFunctor genericFinDG reducedFinDG
  /-- Surjectivity of `reduceFinFunctor` on every Hom complex. -/
  reduceFin_surjective : ∀ (K L : genericFinDG.Obj),
    Function.Surjective ((reduceFinFunctor.map K L).f)
  /-- Exact identification of the quantum-zero summand `homComplexQ K L 0` with `Cx.homComplex₀`. -/
  zero_summand_iso : ∀ (K L : Cx (FoamCat P k C)),
    (∀ f, (homComplexQToZero K L).f ((homComplexZeroToQ K L).f f) = f) ∧
    (∀ g, (homComplexZeroToQ K L).f ((homComplexQToZero K L).f g) = g)
  /-- Exact entrywise kernel of `reduceQ` is the degree-aware `T` ideal. -/
  reduceQ_ker : ∀ (K L : Cx (FoamCat P k C)) (q : ℤ) (f : (FoamCat.homComplexQ K L q).V),
    (FoamCat.Reduced.reduceQ K L q).f f = 0 ↔
      ∀ i j, ∃ N, IsFoam P k (K.X.X i).web (L.X.X j).web
        ((L.X.X j).shift + q - (K.X.X i).shift - 4) N ∧ P.teeVal • N = (f i j).val
  /-- Planar regluing dg functors exist on both generic and reduced families and commute with
  reduction modulo `T`. -/
  reglue_dg_comm_reduce : ∀ (θ : Perm C) (K L : Cx (FoamCat P k C))
    (u : (FoamCat.homComplex K L).V),
    (reducedReglueHomComplex θ K L).f ((FoamCat.Reduced.reduceHom K L).f u) =
      (FoamCat.Reduced.reduceHom ((reglueCx θ).obj K) ((reglueCx θ).obj L)).f
        ((reglueHomComplex θ K L).f u)

/-- Constructive builder for `QuantumDGAndFibreEnhancementPackage`. -/
def QuantumDGAndFibreEnhancementPackage.build
    (R : Type) [CommRing R] [Invertible (2 : R)]
    (k : Type) [CommRing k] [Algebra k R]
    (P : Pigments R) (C : Type) : QuantumDGAndFibreEnhancementPackage R k P C where
  genericFinDG := FoamCat.finDGCat P k C
  reducedFinDG := FoamCat.Reduced.finDGCat P k C
  reducedFinDG₀ := FoamCat₀.finDGCat₀ P k C
  reduceFinFunctor := reduceFinDGCat P k C
  reduceFin_surjective := reduceFinDGCat_surjective
  zero_summand_iso K L := ⟨homComplexQToZero_comp_to K L, homComplexZeroToQ_comp_from K L⟩
  reduceQ_ker := reduceQ_eq_zero_iff
  reglue_dg_comm_reduce := reducedReglueHomComplex_reduce

end QuantumDGPackage

end QuantumDGAndFibreEnhancement

/-! ## Section 5: Finite Foam Cone-Trace Additivity, Cyclic Trace Invariance,
Delooping Trace Doubling, Two-Term Retraction Trace, and Planar/Reduced Cone Transport -/

section FoamConeTraceIntegration

variable {C C' I : Type}
  {R : Type} [CommRing R] [Invertible (2 : R)]
  {k : Type} [CommRing k] [Algebra k R] {P : Pigments R}

section ConeBlocksAndTraceInvariance

private theorem dgCatOn_compL_matrixIncl (W : I → Cx (FoamCat P k C)) (a b c : I)
    (u : (W a).X ⟶ (W b).X) (v : (W b).X ⟶ (W c).X) :
    (FoamCat.dgCatOn W).compL a b c (FoamCat.matrixIncl (W b) (W c) v)
      (FoamCat.matrixIncl (W a) (W b) u) =
      FoamCat.matrixIncl (W a) (W c) (u ≫ v) :=
  (TensorProduct.lift.tmul _ _).trans (FoamCat.matrixIncl_comp (W a) (W b) (W c) u v)

/-- Orthogonality `coneInclSource ≫ coneProjTarget = 0` derived purely from the
block equations of `Cx.cone`. -/
theorem coneInclSource_projTarget {A : Type*} [Category.{0} A] [Preadditive A]
    {X Y : Cx A} (f : X ⟶ Y) :
    Cx.coneInclSource f ≫ Cx.coneProjTarget f = 0 := by
  have h := congrArg (fun u => Cx.coneInclSource f ≫ u ≫ Cx.coneProjTarget f) (Cx.cone_split f)
  simp only [Preadditive.comp_add, Preadditive.add_comp, Category.assoc,
    ← Category.assoc (Cx.coneInclSource f) (Cx.coneProjSource f), Cx.coneInclSource_projSource,
    Category.id_comp] at h
  have h2 : Cx.coneInclSource f ≫ Cx.coneProjTarget f ≫ Cx.coneInclTarget f ≫
      Cx.coneProjTarget f = Cx.coneInclSource f ≫ Cx.coneProjTarget f := by
    rw [Cx.coneInclTarget_projTarget, Category.comp_id]
  rw [h2] at h
  simpa only [add_sub_cancel_left, sub_self] using
    congrArg (fun u => u - Cx.coneInclSource f ≫ Cx.coneProjTarget f) h

/-- Completing the 4-block orthogonality table of `FoamCat.coneBlocks`:
`projY ∘ inclX = 0`. -/
theorem coneBlocks_projY_inclX (F : I → Cx (FoamCat P k C)) {a b : I} (f : F a ⟶ F b) :
    (FoamCat.dgCatOn (FoamCat.coneFamily F f)).compL
      (.inr .shiftedSource) (.inr .cone) (.inl b)
      (FoamCat.coneBlocks F f).projY (FoamCat.coneBlocks F f).inclX = 0 := by
  change (FoamCat.dgCatOn (FoamCat.coneFamily F f)).compL
    (.inr .shiftedSource) (.inr .cone) (.inl b)
    (FoamCat.matrixIncl _ _ (Cx.coneProjTarget f))
    (FoamCat.matrixIncl _ _ (Cx.coneInclSource f)) = 0
  rw [FoamCat.coneFamily_comp F f (.inr .shiftedSource) (.inr .cone) (.inl b),
    coneInclSource_projTarget f, map_zero]

/-- `FoamCat.mapConeBlocks` preserves the identity dg functor. -/
theorem mapConeBlocks_id {D : DGCat k} {S T K : D.Obj} (M : Trace.ConeBlocks S T K) :
    FoamCat.mapConeBlocks (DGFunctor.id D) M = M := rfl

/-- `FoamCat.mapConeBlocks` is functorial under composition of dg functors. -/
theorem mapConeBlocks_comp {D E F : DGCat k} (G : DGFunctor D E) (H : DGFunctor E F)
    {S T K : D.Obj} (M : Trace.ConeBlocks S T K) :
    FoamCat.mapConeBlocks (DGFunctor.comp G H) M =
      FoamCat.mapConeBlocks H (FoamCat.mapConeBlocks G M) := rfl

/-- Any chain isomorphism `e : W a ≅ W b` in a foam family induces equal normalized cyclic
identity classes after any dg functor `G`. -/
theorem identityClass_of_cxIso_map {E : DGCat k} (W : I → Cx (FoamCat P k C))
    (G : DGFunctor (FoamCat.dgCatOn W) E) {a b : I} (e : W a ≅ W b) :
    Trace.identityClass (G.obj b) = Trace.identityClass (G.obj a) := by
  let D := FoamCat.dgCatOn W
  let u : (D.Hom a b).V := FoamCat.matrixIncl (W a) (W b) e.hom.f
  let v : (D.Hom b a).V := FoamCat.matrixIncl (W b) (W a) e.inv.f
  have hu_deg : u ∈ (D.Hom a b).deg 0 0 := FoamCat.matrixIncl_homog _ _ 0 e.hom.f e.hom.deg
  have hv_deg : v ∈ (D.Hom b a).deg 0 0 := FoamCat.matrixIncl_homog _ _ 0 e.inv.f e.inv.deg
  have hu_d : (D.Hom a b).d u = 0 := matrixIncl_closed_of_hom e.hom
  have hv_d : (D.Hom b a).d v = 0 := matrixIncl_closed_of_hom e.inv
  have huv : D.compL b a b u v = D.id b := by
    change TensorProduct.lift (FoamCat.homCompL (W b) (W a) (W b)) (u ⊗ₜ v) =
      FoamCat.homId (W b)
    rw [TensorProduct.lift.tmul, FoamCat.matrixIncl_comp, ← Cx.comp_f, e.inv_hom_id]
    rfl
  have hvu : D.compL a b a v u = D.id a := by
    change TensorProduct.lift (FoamCat.homCompL (W a) (W b) (W a)) (v ⊗ₜ u) =
      FoamCat.homId (W a)
    rw [TensorProduct.lift.tmul, FoamCat.matrixIncl_comp, ← Cx.comp_f, e.hom_inv_id]
    rfl
  have h := Trace.identityClass_shift
    (C := E) (a := G.obj a) (b := G.obj b) (h := 0) (q := 0)
    (f := (G.map a b).f u) (g := (G.map b a).f v)
    ((G.map a b).map_mem_deg hu_deg)
    ((G.map b a).map_mem_deg hv_deg)
    ((G.map a b).map_closed hu_d)
    ((G.map b a).map_closed hv_d)
    ((FoamCat.functor_compL G b a b v u).symm.trans
      ((congrArg (G.map b b).f huv).trans (G.map_id b)))
    ((FoamCat.functor_compL G a b a u v).symm.trans
      ((congrArg (G.map a a).f hvu).trans (G.map_id a)))
  simpa only [Int.negOnePow_zero, Units.val_one, one_zsmul] using h

/-- Chain-isomorphic foam complexes have equal cyclic identity classes in `FoamCat.dgCatOn`. -/
theorem identityClass_of_cxIso (W : I → Cx (FoamCat P k C)) {a b : I} (e : W a ≅ W b) :
    Trace.identityClass (C := FoamCat.dgCatOn W) b = Trace.identityClass a :=
  identityClass_of_cxIso_map W (DGFunctor.id (FoamCat.dgCatOn W)) e

/-- Chain-isomorphic finite foam complexes have equal cyclic identity classes in the reduced
quantum fibre `FoamCat.Reduced.dgCatOn`. -/
theorem reducedIdentityClass_of_cxIso (W : I → Cx (FoamCat P k C)) {a b : I} (e : W a ≅ W b) :
    Trace.identityClass (C := FoamCat.Reduced.dgCatOn W) b = Trace.identityClass a :=
  identityClass_of_cxIso_map W (FoamCat.reduceFamily W) e

/-- Shifting a complex homologically by `n` (up to any chain isomorphism `e : W b ≅ (W a).hShift n`)
multiplies its cyclic identity class by `(-1)^n` after any dg functor `G`. -/
theorem identityClass_of_hShift_iso_map {E : DGCat k} (W : I → Cx (FoamCat P k C))
    (G : DGFunctor (FoamCat.dgCatOn W) E) {a b : I} (n : ℤ) (e : W b ≅ (W a).hShift n) :
    Trace.identityClass (G.obj b) = (Int.negOnePow n : ℤ) • Trace.identityClass (G.obj a) := by
  let D := FoamCat.dgCatOn W
  let uM : (W a).X ⟶ (W b).X := (𝟙 (W a).X : (W a).X ⟶ ((W a).hShift n).X) ≫ e.inv.f
  let vM : (W b).X ⟶ (W a).X := e.hom.f ≫ (𝟙 (W a).X : ((W a).hShift n).X ⟶ (W a).X)
  have huM_deg : IsHomog (W a).deg (W b).deg (-n) uM :=
    ((Cx.hShift_to_deg (W a) n).comp e.inv.deg).of_eq (by omega)
  have hvM_deg : IsHomog (W b).deg (W a).deg n vM :=
    (e.hom.deg.comp (Cx.hShift_from_deg (W a) n)).of_eq (by omega)
  have huM_d : Cx.homDifferential (k := k) (W a) (W b) uM = 0 := by
    rw [Cx.homDifferential_comp (W a) ((W a).hShift n) (W b) (𝟙 (W a).X) e.inv.f,
      Cx.hShift_to_d (k := k) (W a) n, Limits.zero_comp, add_zero]
    have hcl : Cx.homDifferential (k := k) ((W a).hShift n) (W b) e.inv.f = 0 :=
      Cx.Hom.closed e.inv
    rw [hcl, Limits.comp_zero]
  have hvM_d : Cx.homDifferential (k := k) (W b) (W a) vM = 0 := by
    rw [Cx.homDifferential_comp (W b) ((W a).hShift n) (W a) e.hom.f (𝟙 (W a).X),
      Cx.hShift_from_d (k := k) (W a) n, Limits.comp_zero, zero_add]
    have hcl : Cx.homDifferential (k := k) (W b) ((W a).hShift n) e.hom.f = 0 :=
      Cx.Hom.closed e.hom
    rw [hcl, Limits.zero_comp]
  have hab : vM ≫ uM = 𝟙 (W b).X := by
    simp only [uM, vM, Category.assoc, Category.id_comp, ← Cx.comp_f, e.hom_inv_id, Cx.id_f]
  have hba : uM ≫ vM = 𝟙 (W a).X := by
    simp only [uM, vM, Category.id_comp, ← Cx.comp_f, e.inv_hom_id, Cx.id_f, Category.comp_id]
  let u : (D.Hom a b).V := FoamCat.matrixIncl (W a) (W b) uM
  let v : (D.Hom b a).V := FoamCat.matrixIncl (W b) (W a) vM
  have hu_deg : u ∈ (D.Hom a b).deg (-n) 0 :=
    FoamCat.matrixIncl_homog (W a) (W b) (-n) uM huM_deg
  have hv_deg : v ∈ (D.Hom b a).deg (-(-n)) (-0) := by
    rw [neg_neg, neg_zero]
    exact FoamCat.matrixIncl_homog (W b) (W a) n vM hvM_deg
  have hu_d : (D.Hom a b).d u = 0 := by
    change (FoamCat.homComplex (W a) (W b)).d (FoamCat.matrixIncl (W a) (W b) uM) = 0
    rw [FoamCat.matrixIncl_d, huM_d, map_zero]
  have hv_d : (D.Hom b a).d v = 0 := by
    change (FoamCat.homComplex (W b) (W a)).d (FoamCat.matrixIncl (W b) (W a) vM) = 0
    rw [FoamCat.matrixIncl_d, hvM_d, map_zero]
  have huv : D.compL b a b u v = D.id b := by
    rw [dgCatOn_compL_matrixIncl W b a b vM uM, hab]; rfl
  have hvu : D.compL a b a v u = D.id a := by
    rw [dgCatOn_compL_matrixIncl W a b a uM vM, hba]; rfl
  have h := Trace.identityClass_shift
    (C := E) (a := G.obj a) (b := G.obj b) (h := -n) (q := 0)
    (f := (G.map a b).f u) (g := (G.map b a).f v)
    ((G.map a b).map_mem_deg hu_deg)
    ((G.map b a).map_mem_deg hv_deg)
    ((G.map a b).map_closed hu_d)
    ((G.map b a).map_closed hv_d)
    ((FoamCat.functor_compL G b a b v u).symm.trans
      ((congrArg (G.map b b).f huv).trans (G.map_id b)))
    ((FoamCat.functor_compL G a b a u v).symm.trans
      ((congrArg (G.map a a).f hvu).trans (G.map_id a)))
  simpa only [Int.negOnePow_neg] using h

/-- Shifting a complex homologically by `n` multiplies its cyclic identity class by `(-1)^n`
after any dg functor `G`. -/
theorem identityClass_of_hShift_map {E : DGCat k} (W : I → Cx (FoamCat P k C))
    (G : DGFunctor (FoamCat.dgCatOn W) E) {a b : I} (n : ℤ) (hb : W b = (W a).hShift n) :
    Trace.identityClass (G.obj b) = (Int.negOnePow n : ℤ) • Trace.identityClass (G.obj a) :=
  identityClass_of_hShift_iso_map W G n (eqToIso hb)

/-- Homological shift multiplies `Trace.identityClass` by `(-1)^n` in `FoamCat.dgCatOn`. -/
theorem identityClass_of_hShift (W : I → Cx (FoamCat P k C)) {a b : I} (n : ℤ)
    (hb : W b = (W a).hShift n) :
    Trace.identityClass (C := FoamCat.dgCatOn W) b =
      (Int.negOnePow n : ℤ) • Trace.identityClass a :=
  identityClass_of_hShift_map W (DGFunctor.id (FoamCat.dgCatOn W)) n hb

/-- Homological shift multiplies `Trace.identityClass` by `(-1)^n` in `FoamCat.Reduced.dgCatOn`. -/
theorem reducedIdentityClass_of_hShift (W : I → Cx (FoamCat P k C)) {a b : I} (n : ℤ)
    (hb : W b = (W a).hShift n) :
    Trace.identityClass (C := FoamCat.Reduced.dgCatOn W) b =
      (Int.negOnePow n : ℤ) • Trace.identityClass a :=
  identityClass_of_hShift_map W (FoamCat.reduceFamily W) n hb

/-- Quantum shift leaves the normalized cyclic identity class invariant after any dg functor `G`
(for any chain isomorphism `e : W b ≅ (FoamCat.shiftCx q).obj (W a)`), via mutually inverse
closed maps of bidegrees `(0, -q)` and `(0, q)`. -/
theorem identityClass_of_qShift_iso_map {E : DGCat k} (W : I → Cx (FoamCat P k C))
    (G : DGFunctor (FoamCat.dgCatOn W) E) {a b : I} (q : ℤ)
    (e : W b ≅ (FoamCat.shiftCx q).obj (W a)) :
    Trace.identityClass (G.obj b) = Trace.identityClass (G.obj a) := by
  let D := FoamCat.dgCatOn W
  let K := W a
  let L := (FoamCat.shiftCx q).obj K
  let uShift : (FoamCat.homComplexQ K L (-q)).V := fun i j =>
    ⟨((𝟙 K.X) i j).val, ((𝟙 K.X) i j).property.of_eq (by
      change (K.X.X j).shift - (K.X.X i).shift =
        ((K.X.X j).shift + q) + (-q) - (K.X.X i).shift
      omega)⟩
  let vShift : (FoamCat.homComplexQ L K q).V := fun i j =>
    ⟨((𝟙 K.X) i j).val, ((𝟙 K.X) i j).property.of_eq (by
      change (K.X.X j).shift - (K.X.X i).shift =
        (K.X.X j).shift + q - ((K.X.X i).shift + q)
      omega)⟩
  have huS_forget : FoamCat.matrixForget K L (-q) uShift = 𝟙 (FoamCat.forgetCx K).X := by
    funext i j
    by_cases h : i = j
    · subst h
      apply Subtype.ext
      change ((𝟙 K.X) i i).val = ((𝟙 (FoamCat.forgetCx K).X) i i).val
      rw [Mat_.id_apply_self, Mat_.id_apply_self]
      rfl
    · apply Subtype.ext
      change ((𝟙 K.X) i j).val = ((𝟙 (FoamCat.forgetCx K).X) i j).val
      rw [Mat_.id_apply_of_ne K.X i j h, Mat_.id_apply_of_ne (FoamCat.forgetCx K).X i j h]
      rfl
  have hvS_forget : FoamCat.matrixForget L K q vShift = 𝟙 (FoamCat.forgetCx K).X := by
    funext i j
    by_cases h : i = j
    · subst h
      apply Subtype.ext
      change ((𝟙 K.X) i i).val = ((𝟙 (FoamCat.forgetCx K).X) i i).val
      rw [Mat_.id_apply_self, Mat_.id_apply_self]
      rfl
    · apply Subtype.ext
      change ((𝟙 K.X) i j).val = ((𝟙 (FoamCat.forgetCx K).X) i j).val
      rw [Mat_.id_apply_of_ne K.X i j h, Mat_.id_apply_of_ne (FoamCat.forgetCx K).X i j h]
      rfl
  let u : (D.Hom a b).V :=
    FoamCat.homCompL K L (W b) (FoamCat.matrixIncl L (W b) e.inv.f)
      (FoamCat.homIncl K L (-q) uShift)
  let v : (D.Hom b a).V :=
    FoamCat.homCompL (W b) L K (FoamCat.homIncl L K q vShift)
      (FoamCat.matrixIncl (W b) L e.hom.f)
  have huS_deg : FoamCat.homIncl K L (-q) uShift ∈ (FoamCat.homComplex K L).deg 0 (-q) :=
    FoamCat.homIncl_homog K L (-q) 0 uShift
      ((FoamCat.matrixForget_homog K L (-q) 0 uShift).1 (huS_forget.symm ▸ IsHomog.id))
  have hvS_deg : FoamCat.homIncl L K q vShift ∈ (FoamCat.homComplex L K).deg 0 q :=
    FoamCat.homIncl_homog L K q 0 vShift
      ((FoamCat.matrixForget_homog L K q 0 vShift).1 (hvS_forget.symm ▸ IsHomog.id))
  have huS_d : (FoamCat.homComplex K L).d (FoamCat.homIncl K L (-q) uShift) = 0 := by
    rw [FoamCat.hom_d_incl, (matrixForget_closed_iff K L (-q) uShift).2
      (huS_forget.symm ▸ Cx.Hom.closed (𝟙 (FoamCat.forgetCx K))), map_zero]
  have hvS_d : (FoamCat.homComplex L K).d (FoamCat.homIncl L K q vShift) = 0 := by
    rw [FoamCat.hom_d_incl, (matrixForget_closed_iff L K q vShift).2
      (hvS_forget.symm ▸ Cx.Hom.closed (𝟙 (FoamCat.forgetCx K))), map_zero]
  have hu_deg : u ∈ (D.Hom a b).deg 0 (-q) :=
    FoamCat.homCompL_mem K L (W b) 0 (-q) 0 0 _ _
      (FoamCat.matrixIncl_homog L (W b) 0 e.inv.f e.inv.deg)
      (by simpa only [sub_zero] using huS_deg)
  have hv_deg : v ∈ (D.Hom b a).deg (-0) (-(-q)) := by
    rw [neg_zero, neg_neg]
    exact FoamCat.homCompL_mem (W b) L K 0 q 0 q _ _
      hvS_deg (by simpa only [sub_self] using FoamCat.matrixIncl_homog (W b) L 0 e.hom.f e.hom.deg)
  have hu_d : (D.Hom a b).d u = 0 := by
    change (FoamCat.homComplex K (W b)).d _ = 0
    rw [FoamCat.homCompL_d, matrixIncl_closed_of_hom e.inv, huS_d]
    simp only [map_zero, LinearMap.zero_apply, add_zero]
  have hv_d : (D.Hom b a).d v = 0 := by
    change (FoamCat.homComplex (W b) K).d _ = 0
    rw [FoamCat.homCompL_d, hvS_d, matrixIncl_closed_of_hom e.hom]
    simp only [map_zero, LinearMap.zero_apply, add_zero]
  have hS_vu : FoamCat.homCompL K L K (FoamCat.homIncl L K q vShift)
      (FoamCat.homIncl K L (-q) uShift) = FoamCat.homId K := by
    rw [FoamCat.homCompL_incl]
    apply FoamCat.homIncl_congr K K (neg_add_cancel q)
    rw [FoamCat.matrixForget_compQ, huS_forget, hvS_forget, FoamCat.matrixForget_id]
    exact Category.id_comp _
  have hS_uv : FoamCat.homCompL L K L (FoamCat.homIncl K L (-q) uShift)
      (FoamCat.homIncl L K q vShift) = FoamCat.homId L := by
    rw [FoamCat.homCompL_incl]
    apply FoamCat.homIncl_congr L L (add_neg_cancel q)
    rw [FoamCat.matrixForget_compQ, hvS_forget, huS_forget, FoamCat.matrixForget_id]
    exact Category.id_comp _
  have huv : D.compL b a b u v = D.id b := by
    change TensorProduct.lift (FoamCat.homCompL (W b) K (W b)) (u ⊗ₜ v) = FoamCat.homId (W b)
    rw [TensorProduct.lift.tmul]
    change FoamCat.homCompL (W b) K (W b) u v = FoamCat.homId (W b)
    dsimp only [u, v]
    rw [FoamCat.homCompL_assoc, ← FoamCat.homCompL_assoc (W b) L K L,
      hS_uv, FoamCat.homId_comp, FoamCat.matrixIncl_comp, ← Cx.comp_f, e.hom_inv_id]
    rfl
  have hvu : D.compL a b a v u = D.id a := by
    change TensorProduct.lift (FoamCat.homCompL K (W b) K) (v ⊗ₜ u) = FoamCat.homId K
    rw [TensorProduct.lift.tmul]
    change FoamCat.homCompL K (W b) K v u = FoamCat.homId K
    dsimp only [u, v]
    rw [FoamCat.homCompL_assoc, ← FoamCat.homCompL_assoc K L (W b) L,
      FoamCat.matrixIncl_comp, ← Cx.comp_f, e.inv_hom_id, Cx.id_f, matrixIncl_id,
      FoamCat.homId_comp, hS_vu]
  have h := Trace.identityClass_shift
    (C := E) (a := G.obj a) (b := G.obj b) (h := 0) (q := -q)
    (f := (G.map a b).f u) (g := (G.map b a).f v)
    ((G.map a b).map_mem_deg hu_deg)
    ((G.map b a).map_mem_deg hv_deg)
    ((G.map a b).map_closed hu_d)
    ((G.map b a).map_closed hv_d)
    ((FoamCat.functor_compL G b a b v u).symm.trans
      ((congrArg (G.map b b).f huv).trans (G.map_id b)))
    ((FoamCat.functor_compL G a b a u v).symm.trans
      ((congrArg (G.map a a).f hvu).trans (G.map_id a)))
  simpa only [Int.negOnePow_zero, Units.val_one, one_zsmul] using h

/-- Quantum shift leaves the normalized cyclic identity class invariant after any dg functor `G`. -/
theorem identityClass_of_qShift_map {E : DGCat k} (W : I → Cx (FoamCat P k C))
    (G : DGFunctor (FoamCat.dgCatOn W) E) {a b : I} (q : ℤ)
    (hb : W b = (FoamCat.shiftCx q).obj (W a)) :
    Trace.identityClass (G.obj b) = Trace.identityClass (G.obj a) :=
  identityClass_of_qShift_iso_map W G q (eqToIso hb)

/-- Quantum shift preserves `Trace.identityClass` in `FoamCat.dgCatOn`. -/
theorem identityClass_of_qShift (W : I → Cx (FoamCat P k C)) {a b : I} (q : ℤ)
    (hb : W b = (FoamCat.shiftCx q).obj (W a)) :
    Trace.identityClass (C := FoamCat.dgCatOn W) b = Trace.identityClass a :=
  identityClass_of_qShift_map W (DGFunctor.id (FoamCat.dgCatOn W)) q hb

/-- Quantum shift preserves `Trace.identityClass` in `FoamCat.Reduced.dgCatOn`. -/
theorem reducedIdentityClass_of_qShift (W : I → Cx (FoamCat P k C)) {a b : I} (q : ℤ)
    (hb : W b = (FoamCat.shiftCx q).obj (W a)) :
    Trace.identityClass (C := FoamCat.Reduced.dgCatOn W) b = Trace.identityClass a :=
  identityClass_of_qShift_map W (FoamCat.reduceFamily W) q hb

end ConeBlocksAndTraceInvariance

section GeometricTraceIdentities

/-- Lift any morphism in a preadditive category to a chain map between single-term complexes. -/
def singleMap {A : Type*} [Category A] [Preadditive A] {X Y : A} (φ : X ⟶ Y) (n : ℤ) :
    Cx.single X n ⟶ Cx.single Y n where
  f _ _ := φ
  deg _ _ _ := by change n = n + 0; omega
  comm := by
    change (0 : (Cx.single X n).X ⟶ (Cx.single X n).X) ≫ _ =
      _ ≫ (0 : (Cx.single Y n).X ⟶ (Cx.single Y n).X)
    simp only [Limits.zero_comp, Limits.comp_zero]

/-- Lift any isomorphism to a chain isomorphism between single-term complexes. -/
def singleIso {A : Type*} [Category A] [Preadditive A] {X Y : A} (e : X ≅ Y) (n : ℤ) :
    Cx.single X n ≅ Cx.single Y n where
  hom := singleMap e.hom n
  inv := singleMap e.inv n
  hom_inv_id := Cx.hom_ext <| Mat_.hom_ext _ _ fun () () => by
    simp only [Cx.comp_f, Cx.id_f, Mat_.comp_apply, Mat_.id_apply_self]
    change (∑ _ : Unit, e.hom ≫ e.inv) = 𝟙 X
    simp only [Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton, e.hom_inv_id]
  inv_hom_id := Cx.hom_ext <| Mat_.hom_ext _ _ fun () () => by
    simp only [Cx.comp_f, Cx.id_f, Mat_.comp_apply, Mat_.id_apply_self]
    change (∑ _ : Unit, e.inv ≫ e.hom) = 𝟙 Y
    simp only [Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton, e.inv_hom_id]

/-- Subdivision cylinders leave `Trace.identityClass` invariant in both generic and reduced
quantum foam dg categories. -/
theorem identityClass_subdivision (X : FoamCat P k C) (a : X.E) :
    let W : Bool → Cx (FoamCat P k C) := fun b =>
      bif b then Cx.single (X.subdivide a) 0 else Cx.single X 0
    Trace.identityClass (C := FoamCat.dgCatOn W) true = Trace.identityClass false ∧
    Trace.identityClass (C := FoamCat.Reduced.dgCatOn W) true = Trace.identityClass false := by
  intro W
  have e : W false ≅ W true := singleIso (X.subdivisionIso a) 0
  exact ⟨identityClass_of_cxIso W e, reducedIdentityClass_of_cxIso W e⟩

/-- Arc relabelings leave `Trace.identityClass` invariant in both generic and reduced
quantum foam dg categories. -/
theorem identityClass_relabel {E' : Type} [Fintype E'] [DecidableEq E']
    (X : FoamCat P k C) (e : X.E ≃ E') :
    let W : Bool → Cx (FoamCat P k C) := fun b =>
      bif b then Cx.single (X.relabel e) 0 else Cx.single X 0
    Trace.identityClass (C := FoamCat.dgCatOn W) true = Trace.identityClass false ∧
    Trace.identityClass (C := FoamCat.Reduced.dgCatOn W) true = Trace.identityClass false := by
  intro W
  have iso : W false ≅ W true := singleIso (X.relabelIso e) 0
  exact ⟨identityClass_of_cxIso W iso, reducedIdentityClass_of_cxIso W iso⟩

/-- Replacing any foam object by its small `FinWeb` representative leaves `Trace.identityClass`
invariant in both generic and reduced quantum foam dg categories. -/
theorem identityClass_finWeb (X : FoamCat P k C) :
    let W : Bool → Cx (FoamCat P k C) := fun b =>
      bif b then Cx.single ((FinWeb.ofFoam X).toFoam P k) 0 else Cx.single X 0
    Trace.identityClass (C := FoamCat.dgCatOn W) true = Trace.identityClass false ∧
    Trace.identityClass (C := FoamCat.Reduced.dgCatOn W) true = Trace.identityClass false := by
  intro W
  have iso : W false ≅ W true := singleIso (finWebIso X) 0
  exact ⟨identityClass_of_cxIso W iso, reducedIdentityClass_of_cxIso W iso⟩

/-- Four-object index for delooping trace additivity and doubling. -/
inductive DeloopFamilyIdx
  | base
  | shiftPlus
  | shiftMinus
  | circle

/-- Four-object foam family containing `X`, `X.shiftBy 1`, `X.shiftBy (-1)`, and
`X.circleObject` in degree `0`. -/
def deloopFamily (X : FoamCat P k C) : DeloopFamilyIdx → Cx (FoamCat P k C)
  | .base => Cx.single X 0
  | .shiftPlus => Cx.single (X.shiftBy 1) 0
  | .shiftMinus => Cx.single (X.shiftBy (-1)) 0
  | .circle => Cx.single X.circleObject 0

/-- Direct-sum `Trace.ConeBlocks` realizing `X.circleObject ≅ X.shiftBy 1 ⊕ X.shiftBy (-1)`
inside `FoamCat.dgCatOn (deloopFamily X)` with zero twisting arrow. -/
def deloopConeBlocks (X : FoamCat P k C) :
    Trace.ConeBlocks (C := FoamCat.dgCatOn (deloopFamily X))
      .shiftPlus .shiftMinus .circle where
  inclX := FoamCat.matrixIncl _ _ (singleMap X.circleCup 0).f
  inclY := FoamCat.matrixIncl _ _ (singleMap X.circleDotCup 0).f
  projX := FoamCat.matrixIncl _ _ (singleMap X.circleDotCap 0).f
  projY := FoamCat.matrixIncl _ _ (singleMap X.circleCap 0).f
  arrow := 0
  inclX_deg := FoamCat.matrixIncl_homog _ _ 0 _ (singleMap X.circleCup 0).deg
  inclY_deg := FoamCat.matrixIncl_homog _ _ 0 _ (singleMap X.circleDotCup 0).deg
  projX_deg := FoamCat.matrixIncl_homog _ _ 0 _ (singleMap X.circleDotCap 0).deg
  projY_deg := FoamCat.matrixIncl_homog _ _ 0 _ (singleMap X.circleCap 0).deg
  arrow_deg := zero_mem _
  d_inclX := by
    have h0 : ((FoamCat.dgCatOn (deloopFamily X)).Hom .shiftPlus .circle).d
        (FoamCat.matrixIncl _ _ (singleMap X.circleCup 0).f) = 0 :=
      matrixIncl_closed_of_hom (singleMap X.circleCup 0)
    rw [h0]
    simp only [map_zero]
  d_inclY := matrixIncl_closed_of_hom (singleMap X.circleDotCup 0)
  d_projX := matrixIncl_closed_of_hom (singleMap X.circleDotCap 0)
  d_projY := by
    have h0 : ((FoamCat.dgCatOn (deloopFamily X)).Hom .circle .shiftMinus).d
        (FoamCat.matrixIncl _ _ (singleMap X.circleCap 0).f) = 0 :=
      matrixIncl_closed_of_hom (singleMap X.circleCap 0)
    rw [h0]
    simp only [map_zero, LinearMap.zero_apply, neg_zero]
  d_arrow := map_zero _
  projX_inclX := by
    rw [dgCatOn_compL_matrixIncl (deloopFamily X) .shiftPlus .circle .shiftPlus]
    apply congrArg (FoamCat.matrixIncl _ _)
    refine Mat_.hom_ext _ _ fun () () => ?_
    simp only [Mat_.comp_apply, Mat_.id_apply_self]
    change (∑ _ : Unit, X.circleCup ≫ X.circleDotCap) = 𝟙 (X.shiftBy 1)
    simp only [Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton,
      FoamCat.circleCup_dotCap]
  projY_inclY := by
    rw [dgCatOn_compL_matrixIncl (deloopFamily X) .shiftMinus .circle .shiftMinus]
    apply congrArg (FoamCat.matrixIncl _ _)
    refine Mat_.hom_ext _ _ fun () () => ?_
    simp only [Mat_.comp_apply, Mat_.id_apply_self]
    change (∑ _ : Unit, X.circleDotCup ≫ X.circleCap) = 𝟙 (X.shiftBy (-1))
    simp only [Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton,
      FoamCat.circleDotCup_cap]
  projX_inclY := by
    rw [dgCatOn_compL_matrixIncl (deloopFamily X) .shiftMinus .circle .shiftPlus]
    have h0 : (singleMap X.circleDotCup 0).f ≫ (singleMap X.circleDotCap 0).f = 0 := by
      refine Mat_.hom_ext _ _ fun () () => ?_
      simp only [Mat_.comp_apply]
      change (∑ _ : Unit, X.circleDotCup ≫ X.circleDotCap) = 0
      simp only [Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton,
        FoamCat.circleDotCup_dotCap]
    rw [h0, map_zero]
  split := by
    rw [dgCatOn_compL_matrixIncl (deloopFamily X) .circle .shiftPlus .circle,
      dgCatOn_compL_matrixIncl (deloopFamily X) .circle .shiftMinus .circle,
      ← (FoamCat.matrixIncl (deloopFamily X .circle) (deloopFamily X .circle)).map_add]
    apply congrArg (FoamCat.matrixIncl _ _)
    refine Mat_.hom_ext _ _ fun () () => ?_
    simp only [Mat_.add_apply, Mat_.comp_apply, Mat_.id_apply_self]
    change (∑ _ : Unit, X.circleDotCap ≫ X.circleCup) +
      (∑ _ : Unit, X.circleCap ≫ X.circleDotCup) = 𝟙 X.circleObject
    simp only [Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton,
      FoamCat.circle_resolution]

/-- Delooping trace splitting: after any dg functor `G`, the cyclic identity class of
`X.circleObject` equals the sum of the identity classes of `X.shiftBy 1` and `X.shiftBy (-1)`. -/
theorem identityClass_deloop_split_map {E : DGCat k} (X : FoamCat P k C)
    (G : DGFunctor (FoamCat.dgCatOn (deloopFamily X)) E) :
    Trace.identityClass (G.obj .circle) =
      Trace.identityClass (G.obj .shiftPlus) + Trace.identityClass (G.obj .shiftMinus) :=
  (FoamCat.mapConeBlocks G (deloopConeBlocks X)).identityClass_eq

/-- Delooping trace doubling: combining `deloopConeBlocks` with quantum shift trace invariance,
adjoining a bare circle doubles the cyclic identity class after any dg functor `G`. -/
theorem identityClass_deloop_double_map {E : DGCat k} (X : FoamCat P k C)
    (G : DGFunctor (FoamCat.dgCatOn (deloopFamily X)) E) :
    Trace.identityClass (G.obj .circle) =
      Trace.identityClass (G.obj .base) + Trace.identityClass (G.obj .base) := by
  have hp : deloopFamily X .shiftPlus = (FoamCat.shiftCx 1).obj (deloopFamily X .base) := by
    dsimp [deloopFamily, FoamCat.shiftCx, Cx.map, Cx.single, FoamCat.shiftFunctor]
    congr 1
  have hm : deloopFamily X .shiftMinus = (FoamCat.shiftCx (-1)).obj (deloopFamily X .base) := by
    dsimp [deloopFamily, FoamCat.shiftCx, Cx.map, Cx.single, FoamCat.shiftFunctor]
    congr 1
  rw [identityClass_deloop_split_map X G,
    identityClass_of_qShift_map (deloopFamily X) G 1 hp,
    identityClass_of_qShift_map (deloopFamily X) G (-1) hm]

/-- Delooping trace doubling in both `FoamCat.dgCatOn` and the reduced fibre
`FoamCat.Reduced.dgCatOn`. -/
theorem identityClass_deloop_double (X : FoamCat P k C) :
    Trace.identityClass (C := FoamCat.dgCatOn (deloopFamily X)) .circle =
      Trace.identityClass (C := FoamCat.dgCatOn (deloopFamily X)) .base +
        Trace.identityClass (C := FoamCat.dgCatOn (deloopFamily X)) .base ∧
    Trace.identityClass (C := FoamCat.Reduced.dgCatOn (deloopFamily X)) .circle =
      Trace.identityClass (C := FoamCat.Reduced.dgCatOn (deloopFamily X)) .base +
        Trace.identityClass (C := FoamCat.Reduced.dgCatOn (deloopFamily X)) .base :=
  ⟨identityClass_deloop_double_map X (DGFunctor.id _),
    identityClass_deloop_double_map X (FoamCat.reduceFamily _)⟩

/-- Explicit chain isomorphism `Cx.twoTerm f (-1) ≅ Cx.cone (singleMap f 0)` constructed
purely from the block maps of `Cx.cone`. -/
def twoTermIsoCone {A : Type*} [Category.{0} A] [Preadditive A] [Linear k A]
    {X Y : A} (f : X ⟶ Y) :
    Cx.twoTerm f (-1) ≅ Cx.cone (singleMap f 0) := by
  let qF : (Cx.twoTerm f (-1)).X ⟶ ((Cx.single X 0).hShift 1).X :=
    fun b _ => match b with | false => 𝟙 X | true => 0
  let qT : (Cx.twoTerm f (-1)).X ⟶ (Cx.single Y 0).X :=
    fun b _ => match b with | false => 0 | true => 𝟙 Y
  let jF : ((Cx.single X 0).hShift 1).X ⟶ (Cx.twoTerm f (-1)).X :=
    fun _ b => match b with | false => 𝟙 X | true => 0
  let jT : (Cx.single Y 0).X ⟶ (Cx.twoTerm f (-1)).X :=
    fun _ b => match b with | false => 0 | true => 𝟙 Y
  have hqF_deg : IsHomog (Cx.twoTerm f (-1)).deg ((Cx.single X 0).hShift 1).deg 0 qF := by
    rintro (_ | _) _ h
    · rfl
    · exact (h rfl).elim
  have hqT_deg : IsHomog (Cx.twoTerm f (-1)).deg (Cx.single Y 0).deg 0 qT := by
    rintro (_ | _) _ h
    · exact (h rfl).elim
    · rfl
  have hjF_deg : IsHomog ((Cx.single X 0).hShift 1).deg (Cx.twoTerm f (-1)).deg 0 jF := by
    rintro _ (_ | _) h
    · rfl
    · exact (h rfl).elim
  have hjT_deg : IsHomog (Cx.single Y 0).deg (Cx.twoTerm f (-1)).deg 0 jT := by
    rintro _ (_ | _) h
    · exact (h rfl).elim
    · rfl
  have hqFjF : qF ≫ jF + qT ≫ jT = 𝟙 (Cx.twoTerm f (-1)).X := by
    refine Mat_.hom_ext _ _ fun (a b : Bool) => ?_
    cases a <;> cases b
    · rw [Mat_.add_apply, Mat_.comp_apply, Mat_.comp_apply, Mat_.id_apply_self]
      change (∑ _ : Unit, 𝟙 X ≫ 𝟙 X) + (∑ _ : Unit, (0 : X ⟶ Y) ≫ (0 : Y ⟶ X)) = 𝟙 X
      simp only [Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton,
        Category.id_comp, Limits.zero_comp, add_zero]
    · rw [Mat_.add_apply, Mat_.comp_apply, Mat_.comp_apply,
        Mat_.id_apply_of_ne _ _ _ Bool.false_ne_true]
      change (∑ _ : Unit, 𝟙 X ≫ (0 : X ⟶ Y)) + (∑ _ : Unit, (0 : X ⟶ Y) ≫ 𝟙 Y) = 0
      simp only [Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton,
        Limits.comp_zero, Limits.zero_comp, add_zero]
    · rw [Mat_.add_apply, Mat_.comp_apply, Mat_.comp_apply,
        Mat_.id_apply_of_ne _ _ _ Bool.false_ne_true.symm]
      change (∑ _ : Unit, (0 : Y ⟶ X) ≫ 𝟙 X) + (∑ _ : Unit, 𝟙 Y ≫ (0 : Y ⟶ X)) = 0
      simp only [Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton,
        Limits.comp_zero, Limits.zero_comp, add_zero]
    · rw [Mat_.add_apply, Mat_.comp_apply, Mat_.comp_apply, Mat_.id_apply_self]
      change (∑ _ : Unit, (0 : Y ⟶ X) ≫ (0 : X ⟶ Y)) + (∑ _ : Unit, 𝟙 Y ≫ 𝟙 Y) = 𝟙 Y
      simp only [Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton,
        Category.id_comp, Limits.zero_comp, zero_add]
  have hjFqF : jF ≫ qF = 𝟙 ((Cx.single X 0).hShift 1).X := by
    refine Mat_.hom_ext _ _ fun () () => ?_
    rw [Mat_.comp_apply, Mat_.id_apply_self]
    change (∑ b : Bool, jF () b ≫ qF b ()) = 𝟙 X
    rw [Fintype.sum_bool]
    change (0 : X ⟶ Y) ≫ (0 : Y ⟶ X) + 𝟙 X ≫ 𝟙 X = 𝟙 X
    simp only [Limits.zero_comp, Category.id_comp, zero_add]
  have hjTqT : jT ≫ qT = 𝟙 (Cx.single Y 0).X := by
    refine Mat_.hom_ext _ _ fun () () => ?_
    rw [Mat_.comp_apply, Mat_.id_apply_self]
    change (∑ b : Bool, jT () b ≫ qT b ()) = 𝟙 Y
    rw [Fintype.sum_bool]
    change 𝟙 Y ≫ 𝟙 Y + (0 : Y ⟶ X) ≫ (0 : X ⟶ Y) = 𝟙 Y
    simp only [Limits.zero_comp, Category.id_comp, add_zero]
  have hjFqT : jF ≫ qT = 0 := by
    refine Mat_.hom_ext _ _ fun () () => ?_
    rw [Mat_.comp_apply]
    change (∑ b : Bool, jF () b ≫ qT b ()) = 0
    rw [Fintype.sum_bool]
    change (0 : X ⟶ Y) ≫ 𝟙 Y + 𝟙 X ≫ (0 : X ⟶ Y) = 0
    simp only [Limits.zero_comp, Limits.comp_zero, add_zero]
  have hjTqF : jT ≫ qF = 0 := by
    refine Mat_.hom_ext _ _ fun () () => ?_
    rw [Mat_.comp_apply]
    change (∑ b : Bool, jT () b ≫ qF b ()) = 0
    rw [Fintype.sum_bool]
    change 𝟙 Y ≫ (0 : Y ⟶ X) + (0 : Y ⟶ X) ≫ 𝟙 X = 0
    simp only [Limits.zero_comp, Limits.comp_zero, add_zero]
  have hdqF : (Cx.twoTerm f (-1)).d ≫ qF = 0 := by
    refine Mat_.hom_ext _ _ fun (b : Bool) () => ?_
    rw [Mat_.comp_apply]
    change (∑ l : Bool, Cx.twoTermD f b l ≫ qF l ()) = 0
    rw [Fintype.sum_bool]
    cases b
    · change f ≫ (0 : Y ⟶ X) + (0 : X ⟶ X) ≫ 𝟙 X = 0
      simp only [Limits.comp_zero, Limits.zero_comp, add_zero]
    · change (0 : Y ⟶ Y) ≫ (0 : Y ⟶ X) + (0 : Y ⟶ X) ≫ 𝟙 X = 0
      simp only [Limits.comp_zero, Limits.zero_comp, add_zero]
  have hdqT : (Cx.twoTerm f (-1)).d ≫ qT = qF ≫ (singleMap f 0).f := by
    refine Mat_.hom_ext _ _ fun (b : Bool) () => ?_
    rw [Mat_.comp_apply, Mat_.comp_apply]
    change (∑ l : Bool, Cx.twoTermD f b l ≫ qT l ()) =
      (∑ u : Unit, qF b u ≫ (singleMap f 0).f u ())
    rw [Fintype.sum_bool, Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton]
    cases b
    · change f ≫ 𝟙 Y + (0 : X ⟶ X) ≫ (0 : X ⟶ Y) = 𝟙 X ≫ f
      simp only [Category.comp_id, Category.id_comp, Limits.zero_comp, add_zero]
    · change (0 : Y ⟶ Y) ≫ 𝟙 Y + (0 : Y ⟶ X) ≫ (0 : X ⟶ Y) = (0 : Y ⟶ X) ≫ f
      simp only [Limits.zero_comp, add_zero]
  have hiS_d : Cx.coneInclSource (singleMap f 0) ≫ (Cx.cone (singleMap f 0)).d =
      (singleMap f 0).f ≫ Cx.coneInclTarget (singleMap f 0) := by
    have h := Cx.coneInclSource_d (k := k) (singleMap f 0)
    rw [Cx.homDifferential_apply, Cx.matrixSign_of_homog (Cx.coneInclSource_deg _)] at h
    have hd0 : ((Cx.single X 0).hShift 1).d = 0 := by
      change (Int.negOnePow 1 : ℤ) • (0 : (Cx.single X 0).X ⟶ (Cx.single X 0).X) = 0
      exact smul_zero _
    rw [hd0, Limits.zero_comp, sub_zero] at h
    exact h
  have hiT_d : Cx.coneInclTarget (singleMap f 0) ≫ (Cx.cone (singleMap f 0)).d = 0 := by
    have h := Cx.coneInclTarget_d (k := k) (singleMap f 0)
    rw [Cx.homDifferential_apply, Cx.matrixSign_of_homog (Cx.coneInclTarget_deg _)] at h
    have hd0 : (Cx.single Y 0).d = 0 := rfl
    simpa only [hd0, Limits.zero_comp, sub_zero] using h
  let homM := qF ≫ Cx.coneInclSource (singleMap f 0) + qT ≫ Cx.coneInclTarget (singleMap f 0)
  let invM := Cx.coneProjSource (singleMap f 0) ≫ jF + Cx.coneProjTarget (singleMap f 0) ≫ jT
  have hhom_inv : homM ≫ invM = 𝟙 (Cx.twoTerm f (-1)).X := by
    simp only [homM, invM, Preadditive.add_comp, Preadditive.comp_add, Category.assoc,
      ← Category.assoc (Cx.coneInclSource _) (Cx.coneProjSource _), Cx.coneInclSource_projSource,
      ← Category.assoc (Cx.coneInclSource _) (Cx.coneProjTarget _), coneInclSource_projTarget,
      ← Category.assoc (Cx.coneInclTarget _) (Cx.coneProjSource _), Cx.coneInclTarget_projSource,
      ← Category.assoc (Cx.coneInclTarget _) (Cx.coneProjTarget _), Cx.coneInclTarget_projTarget,
      Category.id_comp, Limits.zero_comp, Limits.comp_zero, add_zero, zero_add, hqFjF]
  have hinv_hom : invM ≫ homM = 𝟙 (Cx.cone (singleMap f 0)).X := by
    simp only [homM, invM, Preadditive.add_comp, Preadditive.comp_add, Category.assoc,
      ← Category.assoc jF qF, hjFqF, ← Category.assoc jF qT, hjFqT,
      ← Category.assoc jT qF, hjTqF, ← Category.assoc jT qT, hjTqT,
      Category.id_comp, Limits.zero_comp, Limits.comp_zero, add_zero, zero_add, Cx.cone_split]
  have hhom_comm : (Cx.twoTerm f (-1)).d ≫ homM = homM ≫ (Cx.cone (singleMap f 0)).d := by
    simp only [homM, Preadditive.comp_add, Preadditive.add_comp, Category.assoc, hiS_d, hiT_d,
      Limits.comp_zero, add_zero, ← Category.assoc _ qF, hdqF, Limits.zero_comp, zero_add,
      ← Category.assoc _ qT, hdqT]
  have hinv_comm : (Cx.cone (singleMap f 0)).d ≫ invM = invM ≫ (Cx.twoTerm f (-1)).d := by
    have h1 := congrArg (fun u => invM ≫ u ≫ invM) hhom_comm
    simpa only [Category.assoc, hhom_inv, Category.comp_id,
      ← Category.assoc invM homM, hinv_hom, Category.id_comp] using h1.symm
  exact
    { hom :=
        { f := homM
          deg := ((hqF_deg.comp (Cx.coneInclSource_deg _)).of_eq (by omega)).add
            ((hqT_deg.comp (Cx.coneInclTarget_deg _)).of_eq (by omega))
          comm := hhom_comm }
      inv :=
        { f := invM
          deg := (((Cx.coneProjSource_deg _).comp hjF_deg).of_eq (by omega)).add
            (((Cx.coneProjTarget_deg _).comp hjT_deg).of_eq (by omega))
          comm := hinv_comm }
      hom_inv_id := Cx.hom_ext hhom_inv
      inv_hom_id := Cx.hom_ext hinv_hom }

/-- Six-object index for two-term retraction trace reduction. -/
inductive TwoTermRetractIdx
  | src
  | tgt
  | surv
  | shiftedSrc
  | coneObj
  | twoTermObj

/-- Six-object foam family hosting a split monomorphism `(f, g, p, i)` together with its
mapping cone and two-term complex. -/
def twoTermRetractFamily {X Y Z : FoamCat P k C} (f : X ⟶ Y) :
    TwoTermRetractIdx → Cx (FoamCat P k C)
  | .src => Cx.single X 0
  | .tgt => Cx.single Y 0
  | .surv => Cx.single Z 0
  | .shiftedSrc => (Cx.single X 0).hShift 1
  | .coneObj => Cx.cone (singleMap f 0)
  | .twoTermObj => Cx.twoTerm f (-1)

/-- Direct-sum `Trace.ConeBlocks` splitting `single Y 0 = single X 0 ⊕ single Z 0` from the
four axioms of `Cx.twoTermRetraction` (using `twoTermRetraction_orth`). -/
def splitTargetConeBlocks {X Y Z : FoamCat P k C} (f : X ⟶ Y) (g : Y ⟶ X)
    (p : Y ⟶ Z) (i : Z ⟶ Y)
    (hfg : f ≫ g = 𝟙 X) (hpi : p ≫ i + g ≫ f = 𝟙 Y) (hip : i ≫ p = 𝟙 Z) :
    Trace.ConeBlocks (C := FoamCat.dgCatOn (twoTermRetractFamily (Z := Z) f))
      .src .surv .tgt where
  inclX := FoamCat.matrixIncl _ _ (singleMap f 0).f
  inclY := FoamCat.matrixIncl _ _ (singleMap i 0).f
  projX := FoamCat.matrixIncl _ _ (singleMap g 0).f
  projY := FoamCat.matrixIncl _ _ (singleMap p 0).f
  arrow := 0
  inclX_deg := FoamCat.matrixIncl_homog _ _ 0 _ (singleMap f 0).deg
  inclY_deg := FoamCat.matrixIncl_homog _ _ 0 _ (singleMap i 0).deg
  projX_deg := FoamCat.matrixIncl_homog _ _ 0 _ (singleMap g 0).deg
  projY_deg := FoamCat.matrixIncl_homog _ _ 0 _ (singleMap p 0).deg
  arrow_deg := zero_mem _
  d_inclX := by
    have h0 : ((FoamCat.dgCatOn (twoTermRetractFamily (Z := Z) f)).Hom .src .tgt).d
        (FoamCat.matrixIncl _ _ (singleMap f 0).f) = 0 :=
      matrixIncl_closed_of_hom (singleMap f 0)
    rw [h0]
    simp only [map_zero]
  d_inclY := matrixIncl_closed_of_hom (singleMap i 0)
  d_projX := matrixIncl_closed_of_hom (singleMap g 0)
  d_projY := by
    have h0 : ((FoamCat.dgCatOn (twoTermRetractFamily (Z := Z) f)).Hom .tgt .surv).d
        (FoamCat.matrixIncl _ _ (singleMap p 0).f) = 0 :=
      matrixIncl_closed_of_hom (singleMap p 0)
    rw [h0]
    simp only [map_zero, LinearMap.zero_apply, neg_zero]
  d_arrow := map_zero _
  projX_inclX := by
    rw [dgCatOn_compL_matrixIncl (twoTermRetractFamily (Z := Z) f) .src .tgt .src]
    apply congrArg (FoamCat.matrixIncl _ _)
    refine Mat_.hom_ext _ _ fun () () => ?_
    simp only [Mat_.comp_apply, Mat_.id_apply_self]
    change (∑ _ : Unit, f ≫ g) = 𝟙 X
    simp only [Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton, hfg]
  projY_inclY := by
    rw [dgCatOn_compL_matrixIncl (twoTermRetractFamily (Z := Z) f) .surv .tgt .surv]
    apply congrArg (FoamCat.matrixIncl _ _)
    refine Mat_.hom_ext _ _ fun () () => ?_
    simp only [Mat_.comp_apply, Mat_.id_apply_self]
    change (∑ _ : Unit, i ≫ p) = 𝟙 Z
    simp only [Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton, hip]
  projX_inclY := by
    rw [dgCatOn_compL_matrixIncl (twoTermRetractFamily (Z := Z) f) .surv .tgt .src]
    have h0 : (singleMap i 0).f ≫ (singleMap g 0).f = 0 := by
      refine Mat_.hom_ext _ _ fun () () => ?_
      simp only [Mat_.comp_apply]
      change (∑ _ : Unit, i ≫ g) = 0
      simp only [Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton,
        twoTermRetraction_orth hfg hpi hip]
    rw [h0, map_zero]
  split := by
    rw [dgCatOn_compL_matrixIncl (twoTermRetractFamily (Z := Z) f) .tgt .src .tgt,
      dgCatOn_compL_matrixIncl (twoTermRetractFamily (Z := Z) f) .tgt .surv .tgt,
      ← (FoamCat.matrixIncl (twoTermRetractFamily (Z := Z) f .tgt)
        (twoTermRetractFamily (Z := Z) f .tgt)).map_add]
    apply congrArg (FoamCat.matrixIncl _ _)
    refine Mat_.hom_ext _ _ fun () () => ?_
    simp only [Mat_.add_apply, Mat_.comp_apply, Mat_.id_apply_self]
    change (∑ _ : Unit, g ≫ f) + (∑ _ : Unit, p ≫ i) = 𝟙 Y
    simp only [Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton]
    rw [add_comm]
    exact hpi

/-- Two-term retraction trace reduction: cancelling a split summand in `Cx.twoTerm f (-1)`
preserves `Trace.identityClass` after any dg functor `G` (connecting `Local.twoTermRetraction`
directly to `FoamConeTrace`). -/
theorem identityClass_twoTermRetraction_map {E : DGCat k} {X Y Z : FoamCat P k C}
    (f : X ⟶ Y) (g : Y ⟶ X) (p : Y ⟶ Z) (i : Z ⟶ Y)
    (hfg : f ≫ g = 𝟙 X) (hpi : p ≫ i + g ≫ f = 𝟙 Y) (hip : i ≫ p = 𝟙 Z)
    (G : DGFunctor (FoamCat.dgCatOn (twoTermRetractFamily (Z := Z) f)) E) :
    Trace.identityClass (G.obj .twoTermObj) = Trace.identityClass (G.obj .surv) := by
  let W := twoTermRetractFamily (Z := Z) f
  have h1 : Trace.identityClass (G.obj .twoTermObj) = Trace.identityClass (G.obj .coneObj) :=
    (identityClass_of_cxIso_map W G (a := .twoTermObj) (b := .coneObj)
      (twoTermIsoCone (k := k) f)).symm
  have h2 : Trace.identityClass (G.obj .tgt) =
      Trace.identityClass (G.obj .src) + Trace.identityClass (G.obj .surv) :=
    (FoamCat.mapConeBlocks G (splitTargetConeBlocks f g p i hfg hpi hip)).identityClass_eq
  let baseF : Bool → Cx (FoamCat P k C) := fun b =>
    bif b then Cx.single Y 0 else Cx.single X 0
  let emb : DGFunctor
      (FoamCat.dgCatOn (FoamCat.coneFamily baseF (a := false) (b := true) (singleMap f 0)))
      (FoamCat.dgCatOn W) :=
    { obj := fun
        | .inl false => .src
        | .inl true => .tgt
        | .inr .shiftedSource => .shiftedSrc
        | .inr .cone => .coneObj
      map := fun i j => by
        cases i with
        | inl b => cases b <;> cases j with
          | inl b' => cases b' <;> exact GComplex.Hom.id _
          | inr c' => cases c' <;> exact GComplex.Hom.id _
        | inr c => cases c <;> cases j with
          | inl b' => cases b' <;> exact GComplex.Hom.id _
          | inr c' => cases c' <;> exact GComplex.Hom.id _
      map_id := fun i => by cases i with | inl b => cases b <;> rfl | inr c => cases c <;> rfl
      map_comp := fun i j l u v => by
        cases i with
        | inl b => cases b <;> cases j with
          | inl b' => cases b' <;> cases l with
            | inl b'' => cases b'' <;> rfl
            | inr c'' => cases c'' <;> rfl
          | inr c' => cases c' <;> cases l with
            | inl b'' => cases b'' <;> rfl
            | inr c'' => cases c'' <;> rfl
        | inr c => cases c <;> cases j with
          | inl b' => cases b' <;> cases l with
            | inl b'' => cases b'' <;> rfl
            | inr c'' => cases c'' <;> rfl
          | inr c' => cases c' <;> cases l with
            | inl b'' => cases b'' <;> rfl
            | inr c'' => cases c'' <;> rfl }
  have h3 : Trace.identityClass (G.obj .coneObj) =
      Trace.identityClass (G.obj .tgt) - Trace.identityClass (G.obj .src) :=
    FoamCat.identityClass_map_cone baseF (a := false) (b := true) (singleMap f 0)
      (DGFunctor.comp emb G)
  rw [h1, h3, h2, add_sub_cancel_left]

end GeometricTraceIdentities

section PlanarAndReducedConeTransport

/-- Planar boundary reindexing preserves exact cone-trace additivity in `FoamCat.dgCatOn`. -/
theorem identityClass_reindex_cone (emb : C' ↪ C) (F : I → Cx (FoamCat P k C))
    {a b : I} (f : F a ⟶ F b) :
    Trace.identityClass
      (C := FoamCat.dgCatOn fun i => (reindexCx emb).obj (FoamCat.coneFamily F f i))
      (Sum.inr FoamCat.ConeExtension.cone) =
      Trace.identityClass (Sum.inl b) - Trace.identityClass (Sum.inl a) :=
  FoamCat.identityClass_map_cone F f (reindexDGFunctor emb (FoamCat.coneFamily F f))

/-- Planar boundary reindexing preserves exact cone-trace additivity in the reduced quantum
fibre `FoamCat.Reduced.dgCatOn`. -/
theorem reducedIdentityClass_reindex_cone (emb : C' ↪ C) (F : I → Cx (FoamCat P k C))
    {a b : I} (f : F a ⟶ F b) :
    Trace.identityClass
      (C := FoamCat.Reduced.dgCatOn fun i => (reindexCx emb).obj (FoamCat.coneFamily F f i))
      (Sum.inr FoamCat.ConeExtension.cone) =
      Trace.identityClass (Sum.inl b) - Trace.identityClass (Sum.inl a) :=
  FoamCat.identityClass_map_cone F f
    (DGFunctor.comp (reindexDGFunctor emb (FoamCat.coneFamily F f))
      (FoamCat.reduceFamily fun i => (reindexCx emb).obj (FoamCat.coneFamily F f i)))

/-- Planar boundary regluing preserves exact cone-trace additivity in `FoamCat.dgCatOn`. -/
theorem identityClass_reglue_cone (θ : Perm C) (F : I → Cx (FoamCat P k C))
    {a b : I} (f : F a ⟶ F b) :
    Trace.identityClass
      (C := FoamCat.dgCatOn fun i => (reglueCx θ).obj (FoamCat.coneFamily F f i))
      (Sum.inr FoamCat.ConeExtension.cone) =
      Trace.identityClass (Sum.inl b) - Trace.identityClass (Sum.inl a) :=
  FoamCat.identityClass_map_cone F f (reglueDGFunctor θ (FoamCat.coneFamily F f))

/-- Planar boundary regluing preserves exact cone-trace additivity in the reduced quantum
fibre `FoamCat.Reduced.dgCatOn`. -/
theorem reducedIdentityClass_reglue_cone (θ : Perm C) (F : I → Cx (FoamCat P k C))
    {a b : I} (f : F a ⟶ F b) :
    Trace.identityClass
      (C := FoamCat.Reduced.dgCatOn fun i => (reglueCx θ).obj (FoamCat.coneFamily F f i))
      (Sum.inr FoamCat.ConeExtension.cone) =
      Trace.identityClass (Sum.inl b) - Trace.identityClass (Sum.inl a) :=
  FoamCat.identityClass_map_cone F f
    (DGFunctor.comp (reglueDGFunctor θ (FoamCat.coneFamily F f))
      (FoamCat.reduceFamily fun i => (reglueCx θ).obj (FoamCat.coneFamily F f i)))

/-- Any exterior insertion chain map carries the reduced (`T = 0`) foam cone identity to
the coefficient complex `Z` (Paper F l.2587–2601). -/
theorem mapH_reducedIdentityClass_cone (F : I → Cx (FoamCat P k C))
    {a b : I} (f : F a ⟶ F b) {Z : GComplex k}
    (insert : GComplex.Hom
      (Trace.complex (Bimodule.diagonal (FoamCat.Reduced.dgCatOn (FoamCat.coneFamily F f)))) Z) :
    insert.mapH (Trace.identityClass
        (C := FoamCat.Reduced.dgCatOn (FoamCat.coneFamily F f))
        (Sum.inr FoamCat.ConeExtension.cone)) =
      insert.mapH (Trace.identityClass (Sum.inl b)) -
        insert.mapH (Trace.identityClass (Sum.inl a)) := by
  rw [FoamCat.reducedIdentityClass_cone F f, map_sub]

/-- Package 5: Finite foam cone-trace additivity, cyclic trace invariance under chain
isomorphisms, homological/quantum shifts, subdivision, relabeling, and `FinWeb` representation,
delooping trace doubling, two-term retraction trace reduction, and planar/reduced cone transport
(bridging `FoamConeTrace`, `Quantum`, `QuantumFibre`, `Planar`, `Local`, `CircleFactor`,
`Subdivision`, `Small`, `Shift`). -/
structure FoamConeTraceIntegrationPackage
    (R : Type) [CommRing R] [Invertible (2 : R)]
    (k : Type) [CommRing k] [Algebra k R]
    (P : Pigments R) (C : Type) : Type 1 where
  /-- Explicit delooping `Trace.ConeBlocks` splitting `X.circleObject`. -/
  deloopBlocks : ∀ (X : FoamCat P k C),
    Trace.ConeBlocks (C := FoamCat.dgCatOn (deloopFamily X)) .shiftPlus .shiftMinus .circle
  /-- Explicit chain isomorphism `Cx.twoTerm f (-1) ≅ Cx.cone (singleMap f 0)`. -/
  twoTermConeIso : ∀ {X Y : FoamCat P k C} (f : X ⟶ Y),
    Cx.twoTerm f (-1) ≅ Cx.cone (singleMap f 0)
  /-- Generic and reduced cone-trace additivity for any family and chain map. -/
  cone_additivity : ∀ {J : Type} (F : J → Cx (FoamCat P k C)) {a b : J} (f : F a ⟶ F b),
    Trace.identityClass (C := FoamCat.dgCatOn (FoamCat.coneFamily F f))
        (Sum.inr FoamCat.ConeExtension.cone) =
      Trace.identityClass (C := FoamCat.dgCatOn (FoamCat.coneFamily F f)) (Sum.inl b) -
        Trace.identityClass (C := FoamCat.dgCatOn (FoamCat.coneFamily F f)) (Sum.inl a) ∧
    Trace.identityClass (C := FoamCat.Reduced.dgCatOn (FoamCat.coneFamily F f))
        (Sum.inr FoamCat.ConeExtension.cone) =
      Trace.identityClass (C := FoamCat.Reduced.dgCatOn (FoamCat.coneFamily F f)) (Sum.inl b) -
        Trace.identityClass (C := FoamCat.Reduced.dgCatOn (FoamCat.coneFamily F f)) (Sum.inl a)
  /-- Planar regluing preserves generic and reduced cone-trace additivity. -/
  reglue_cone_additivity : ∀ (θ : Perm C) {J : Type} (F : J → Cx (FoamCat P k C))
    {a b : J} (f : F a ⟶ F b),
    (let Gf := fun i => (reglueCx θ).obj (FoamCat.coneFamily F f i)
     Trace.identityClass (C := FoamCat.dgCatOn Gf) (Sum.inr FoamCat.ConeExtension.cone) =
       Trace.identityClass (C := FoamCat.dgCatOn Gf) (Sum.inl b) -
         Trace.identityClass (C := FoamCat.dgCatOn Gf) (Sum.inl a) ∧
     Trace.identityClass (C := FoamCat.Reduced.dgCatOn Gf) (Sum.inr FoamCat.ConeExtension.cone) =
       Trace.identityClass (C := FoamCat.Reduced.dgCatOn Gf) (Sum.inl b) -
         Trace.identityClass (C := FoamCat.Reduced.dgCatOn Gf) (Sum.inl a))
  /-- Delooping doubles the cyclic identity class in both generic and reduced foam dg categories. -/
  deloop_trace_double : ∀ (X : FoamCat P k C),
    Trace.identityClass (C := FoamCat.dgCatOn (deloopFamily X)) .circle =
      Trace.identityClass (C := FoamCat.dgCatOn (deloopFamily X)) .base +
        Trace.identityClass (C := FoamCat.dgCatOn (deloopFamily X)) .base ∧
    Trace.identityClass (C := FoamCat.Reduced.dgCatOn (deloopFamily X)) .circle =
      Trace.identityClass (C := FoamCat.Reduced.dgCatOn (deloopFamily X)) .base +
        Trace.identityClass (C := FoamCat.Reduced.dgCatOn (deloopFamily X)) .base
  /-- Subdivision and small `FinWeb` replacement preserve cyclic identity classes. -/
  subdivision_and_finWeb_trace : ∀ (X : FoamCat P k C) (a : X.E),
    (let W : Bool → Cx (FoamCat P k C) := fun b =>
      bif b then Cx.single (X.subdivide a) 0 else Cx.single X 0
     Trace.identityClass (C := FoamCat.dgCatOn W) true = Trace.identityClass false ∧
     Trace.identityClass (C := FoamCat.Reduced.dgCatOn W) true = Trace.identityClass false) ∧
    (let W' : Bool → Cx (FoamCat P k C) := fun b =>
      bif b then Cx.single ((FinWeb.ofFoam X).toFoam P k) 0 else Cx.single X 0
     Trace.identityClass (C := FoamCat.dgCatOn W') true = Trace.identityClass false ∧
     Trace.identityClass (C := FoamCat.Reduced.dgCatOn W') true = Trace.identityClass false)
  /-- Two-term retraction trace reduction for split monomorphisms. -/
  twoTerm_trace_reduction : ∀ {X Y Z : FoamCat P k C}
    (f : X ⟶ Y) (g : Y ⟶ X) (p : Y ⟶ Z) (i : Z ⟶ Y),
    f ≫ g = 𝟙 X → p ≫ i + g ≫ f = 𝟙 Y → i ≫ p = 𝟙 Z →
    Trace.identityClass (C := FoamCat.dgCatOn (twoTermRetractFamily (Z := Z) f))
        TwoTermRetractIdx.twoTermObj =
      Trace.identityClass (C := FoamCat.dgCatOn (twoTermRetractFamily (Z := Z) f))
        TwoTermRetractIdx.surv ∧
    Trace.identityClass (C := FoamCat.Reduced.dgCatOn (twoTermRetractFamily (Z := Z) f))
        TwoTermRetractIdx.twoTermObj =
      Trace.identityClass (C := FoamCat.Reduced.dgCatOn (twoTermRetractFamily (Z := Z) f))
        TwoTermRetractIdx.surv

/-- Constructive builder for `FoamConeTraceIntegrationPackage`. -/
def FoamConeTraceIntegrationPackage.build
    (R : Type) [CommRing R] [Invertible (2 : R)]
    (k : Type) [CommRing k] [Algebra k R]
    (P : Pigments R) (C : Type) : FoamConeTraceIntegrationPackage R k P C where
  deloopBlocks := deloopConeBlocks
  twoTermConeIso f := twoTermIsoCone (k := k) f
  cone_additivity := fun {_} F {_ _} f =>
    ⟨FoamCat.identityClass_cone F f, FoamCat.reducedIdentityClass_cone F f⟩
  reglue_cone_additivity := fun θ {_} F {_ _} f =>
    ⟨identityClass_reglue_cone θ F f, reducedIdentityClass_reglue_cone θ F f⟩
  deloop_trace_double := identityClass_deloop_double
  subdivision_and_finWeb_trace X a :=
    ⟨identityClass_subdivision X a, identityClass_finWeb X⟩
  twoTerm_trace_reduction f g p i hfg hpi hip :=
    ⟨identityClass_twoTermRetraction_map f g p i hfg hpi hip (DGFunctor.id _),
      identityClass_twoTermRetraction_map f g p i hfg hpi hip (FoamCat.reduceFamily _)⟩

end PlanarAndReducedConeTransport

end FoamConeTraceIntegration

/-! ## Section 6: Master Bundled Assembly and Flagship Cross-Leaf Theorems -/

section MasterAssembly

variable {R : Type} [CommRing R] [Invertible (2 : R)]
  {k : Type} [CommRing k] [Algebra k R] {P : Pigments R} {C : Type}

/-- Top-level master package unifying all 15 foundational `ExoticS4.Lib.Gl2.Tangle.*` leaves
(`Web`, `Foam`, `Relations`, `Parameter`, `Fibre`, `Shift`, `Small`, `ForgetDegree`, `Quantum`,
`QuantumFibre`, `FoamConeTrace`, `Planar`, `Local`, `CircleFactor`, and `Subdivision`) across
all five thematic packages and cross-package coherence laws. -/
structure FoamQuantumCategoryCoreAssemblyPackage
    (R : Type) [CommRing R] [Invertible (2 : R)]
    (k : Type) [CommRing k] [Algebra k R]
    (P : Pigments R) (C : Type) : Type 1 where
  /-- Package 1: Web state spaces, supported matrices, planar canopolis, subdivision, `FinWeb`. -/
  webPlanarSubdiv : WebPlanarSubdivisionPackage R k P C
  /-- Package 2: Local sphere/parameter/neck-cutting/delooping/circle/Gaussian calculus. -/
  localCalculus : LocalFoamCalculusPackage R k P C
  /-- Package 3: `T = 0` homogeneous fibre, quantum shift `ℤ`-action, faithful erasure. -/
  fibreShiftErasure : FibreShiftAndErasurePackage R k P C
  /-- Package 4: All-degree quantum dg enhancement, small models, reduced fibre, planar dg maps. -/
  quantumDG : QuantumDGAndFibreEnhancementPackage R k P C
  /-- Package 5: Finite foam cone-trace additivity, delooping doubling, geometric invariance. -/
  coneTrace : FoamConeTraceIntegrationPackage R k P C

/-- Constructive master builder assembling all five packages across all 15 foundational
foam quantum category leaves with zero external axioms. -/
def foamQuantumCategoryCoreAssemblyMaster
    (R : Type) [CommRing R] [Invertible (2 : R)]
    (k : Type) [CommRing k] [Algebra k R]
    (P : Pigments R) (C : Type) : FoamQuantumCategoryCoreAssemblyPackage R k P C where
  webPlanarSubdiv := WebPlanarSubdivisionPackage.build R k P C
  localCalculus := LocalFoamCalculusPackage.build R k P C
  fibreShiftErasure := FibreShiftAndErasurePackage.build R k P C
  quantumDG := QuantumDGAndFibreEnhancementPackage.build R k P C
  coneTrace := FoamConeTraceIntegrationPackage.build R k P C

/-- Existence theorem for the unified 15-leaf foam quantum category core assembly package. -/
theorem foamQuantumCategoryCoreAssembly_master
    (R : Type) [CommRing R] [Invertible (2 : R)]
    (k : Type) [CommRing k] [Algebra k R]
    (P : Pigments R) (C : Type) :
    Nonempty (FoamQuantumCategoryCoreAssemblyPackage R k P C) :=
  ⟨foamQuantumCategoryCoreAssemblyMaster R k P C⟩

/-- Flagship Cross-Leaf Theorem 1 (Delooping, Fibre Nilpotence, Circle Elimination, and Cyclic
Trace Doubling): Unites `Web`, `Foam`, `Relations`, `Parameter`, `Local`, `CircleFactor`,
`Fibre`, `Shift`, `Quantum`, `QuantumFibre`, and `FoamConeTrace` for any foam object `X`. -/
theorem flagship_delooping_trace_and_fibre_coherence
    (X : FoamCat P k C) (p : X.E) (m : ℕ) :
    -- (1) All-power sphere relations (`Relations`, `Parameter`, `Local`):
    ((X.web.birthMat P ⬝ dotMatPow P X.web.addCircle none (2 * m)) ⬝ X.web.deathMat P = 0 ∧
     (X.web.birthMat P ⬝ dotMatPow P X.web.addCircle none (2 * m + 1)) ⬝ X.web.deathMat P =
       (P.teeVal ^ m) • X.web.proj) ∧
    -- (2) `T = 0` fibre nilpotence (`Parameter`, `Fibre`):
    ((FoamCat₀.reduce P k C).map (teeHom X) = 0 ∧
     (FoamCat₀.reduce P k C).map (dotHom X p) ≫
       (FoamCat₀.reduce P k C).map (dotHom (X.shiftBy 2) p) = 0) ∧
    -- (3) Delooping two-term retraction specialized to `T = 0` (`Local`, `CircleFactor`, `Fibre`):
    Nonempty (Cx.HEquiv (FoamCat₀.reduceCx.obj (Cx.twoTerm X.circleCup (-1)))
      (FoamCat₀.reduceCx.obj (Cx.single (X.shiftBy (-1)) 0))) ∧
    -- (4) Generic and reduced cyclic trace doubling for bare-circle delooping
    -- (`Local`, `Shift`, `Quantum`, `QuantumFibre`, `FoamConeTrace`):
    (Trace.identityClass (C := FoamCat.dgCatOn (deloopFamily X)) .circle =
       Trace.identityClass (C := FoamCat.dgCatOn (deloopFamily X)) .base +
         Trace.identityClass (C := FoamCat.dgCatOn (deloopFamily X)) .base ∧
     Trace.identityClass (C := FoamCat.Reduced.dgCatOn (deloopFamily X)) .circle =
       Trace.identityClass (C := FoamCat.Reduced.dgCatOn (deloopFamily X)) .base +
         Trace.identityClass (C := FoamCat.Reduced.dgCatOn (deloopFamily X)) .base) ∧
    -- (5) Two-term circle-cup retraction trace reduction (`Local`, `FoamConeTrace`):
    Trace.identityClass
      (C := FoamCat.Reduced.dgCatOn (twoTermRetractFamily (Z := X.shiftBy (-1)) X.circleCup))
      TwoTermRetractIdx.twoTermObj =
      Trace.identityClass
        (C := FoamCat.Reduced.dgCatOn (twoTermRetractFamily (Z := X.shiftBy (-1)) X.circleCup))
        TwoTermRetractIdx.surv :=
  ⟨⟨sphere_eval_even X.web m, sphere_eval_odd X.web m⟩,
   ⟨reduce_teeHom_eq_zero X, reduce_dot_comp_dot_eq_zero X p⟩,
   ⟨FoamCat₀.reduceHEquiv (circleCupTwoTermRetraction X)⟩,
   identityClass_deloop_double X,
   identityClass_twoTermRetraction_map X.circleCup X.circleDotCap X.circleCap X.circleDotCup
     X.circleCup_dotCap (by rw [add_comm]; exact X.circle_resolution) X.circleDotCup_cap
     (FoamCat.reduceFamily _)⟩

/-- Flagship Cross-Leaf Theorem 2 (Planar Canopolis, Subdivision/Small-Model Trace Invariance,
Faithful Erasure, Surjective Small-Model Reduction, and Planar Cone-Trace Additivity):
Unites `Web`, `Foam`, `Subdivision`, `Small`, `Planar`, `ForgetDegree`, `Shift`, `Fibre`,
`Quantum`, `QuantumFibre`, and `FoamConeTrace`. -/
theorem flagship_planar_subdivision_small_dg_cone_coherence
    {C' I : Type} (emb : C' ↪ C) (θ : Perm C) (X : FoamCat P k C) (a : X.E)
    (F : I → Cx (FoamCat P k C)) {u v : I} (f : F u ⟶ F v) :
    -- (1) Subdivision and `FinWeb` canonical representatives preserve cyclic identity classes
    -- in both generic and reduced dg categories (`Subdivision`, `Small`, `FoamConeTrace`):
    ((let W : Bool → Cx (FoamCat P k C) := fun b =>
        bif b then Cx.single (X.subdivide a) 0 else Cx.single X 0
      Trace.identityClass (C := FoamCat.dgCatOn W) true = Trace.identityClass false ∧
      Trace.identityClass (C := FoamCat.Reduced.dgCatOn W) true = Trace.identityClass false) ∧
     (let W' : Bool → Cx (FoamCat P k C) := fun b =>
        bif b then Cx.single ((FinWeb.ofFoam X).toFoam P k) 0 else Cx.single X 0
      Trace.identityClass (C := FoamCat.dgCatOn W') true = Trace.identityClass false ∧
      Trace.identityClass (C := FoamCat.Reduced.dgCatOn W') true = Trace.identityClass false)) ∧
    -- (2) Faithful matrix erasure detects cocycles in every quantum degree
    -- (`ForgetDegree`, `Shift`):
    (∀ (q : ℤ) (g : (FoamCat.homComplexQ (F u) (F v) q).V),
      (FoamCat.homComplexQ (F u) (F v) q).d g = 0 ↔
        Cx.homDifferential (k := k) (FoamCat.forgetCx (F u)) (FoamCat.forgetCx (F v))
          (FoamCat.matrixForget (F u) (F v) q g) = 0) ∧
    -- (3) Canonical small-model reduction dg functor is surjective on all Hom complexes
    -- (`Small`, `Quantum`, `QuantumFibre`):
    (∀ (K L : (FoamCat.finDGCat P k C).Obj),
      Function.Surjective ((reduceFinDGCat P k C).map K L).f) ∧
    -- (4) Planar reindexing and regluing preserve exact generic and reduced cone-trace additivity
    -- (`Planar`, `Fibre`, `Quantum`, `QuantumFibre`, `FoamConeTrace`):
    ((let Gi := fun i => (reindexCx emb).obj (FoamCat.coneFamily F f i)
      Trace.identityClass (C := FoamCat.dgCatOn Gi) (Sum.inr FoamCat.ConeExtension.cone) =
        Trace.identityClass (C := FoamCat.dgCatOn Gi) (Sum.inl v) -
          Trace.identityClass (C := FoamCat.dgCatOn Gi) (Sum.inl u) ∧
      Trace.identityClass (C := FoamCat.Reduced.dgCatOn Gi) (Sum.inr FoamCat.ConeExtension.cone) =
        Trace.identityClass (C := FoamCat.Reduced.dgCatOn Gi) (Sum.inl v) -
          Trace.identityClass (C := FoamCat.Reduced.dgCatOn Gi) (Sum.inl u)) ∧
     (let Gr := fun i => (reglueCx θ).obj (FoamCat.coneFamily F f i)
      Trace.identityClass (C := FoamCat.dgCatOn Gr) (Sum.inr FoamCat.ConeExtension.cone) =
        Trace.identityClass (C := FoamCat.dgCatOn Gr) (Sum.inl v) -
          Trace.identityClass (C := FoamCat.dgCatOn Gr) (Sum.inl u) ∧
      Trace.identityClass (C := FoamCat.Reduced.dgCatOn Gr) (Sum.inr FoamCat.ConeExtension.cone) =
        Trace.identityClass (C := FoamCat.Reduced.dgCatOn Gr) (Sum.inl v) -
          Trace.identityClass (C := FoamCat.Reduced.dgCatOn Gr) (Sum.inl u))) :=
  ⟨⟨identityClass_subdivision X a, identityClass_finWeb X⟩,
   fun q g => matrixForget_closed_iff (F u) (F v) q g,
   reduceFinDGCat_surjective,
   ⟨⟨identityClass_reindex_cone emb F f, reducedIdentityClass_reindex_cone emb F f⟩,
    ⟨identityClass_reglue_cone θ F f, reducedIdentityClass_reglue_cone θ F f⟩⟩⟩

end MasterAssembly

end ExoticS4.Lib.Gl2.Tangle.FoamQuantumCategoryCoreAssembly
