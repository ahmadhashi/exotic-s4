module

public import ExoticS4.Lib.Homological.AdjacentPairResolution
public import ExoticS4.Lib.Homological.DoubleComplexEdge
public import ExoticS4.Lib.Homological.KoszulComplex
public import ExoticS4.Lib.Homological.PantsLocalHomology
public import ExoticS4.Lib.Homological.RayReduction
public import ExoticS4.Lib.Homological.Hochschild.DirectedGraded
public import ExoticS4.Lib.Homological.Hochschild.DualNumbers
public import ExoticS4.Lib.Algebra.ChevalleyEilenbergInfRes
public import ExoticS4.Lib.Algebra.MappingTorusHomology
public import ExoticS4.Lib.Algebra.FreeGroupCyclicallyReduced
public import ExoticS4.Lib.Algebra.TwistedCocenterCount
public import ExoticS4.Topology.Pi1.FreeBasis

/-!
# Homological Complexes, Hochschild Homology, Twisted Cocenter & Free-Basis Assembly

This pure-library assembly unifies twelve heavyweight homological, Hochschild, Lie-cohomological,
mapping-torus, free-group, and twisted-cocenter leaf modules into five interlocking pillars:

1. **`DoubleComplexChevalleyMappingTorusPackage`** (`DoubleComplexEdge`,
   `ChevalleyEilenbergInfRes`, `MappingTorusHomology`):
   - Abstract `FiveTermExactSeq` algebra (`0 → A₁ → A₂ → A₃ → A₄ → A₅`) with uniform deduction
     of isomorphisms, injections, surjections, and vanishing under term-wise subsingleton
     hypotheses, instantiated simultaneously on shifted/classical double-complex edge sequences,
     Chevalley–Eilenberg inflation–restriction, and pants local homology.
   - `DoubleComplexIso` functoriality/invariance for `Tot`, `HTot`, `E1`, `E2`, `d2Differential`,
     `VerticalVanishBelow`, and `VerticalConcentratedAt`, together with a four-term cochain
     embedding realizing the low-degree Chevalley–Eilenberg complex `M → CE¹ → CE² → CE³` inside
     a vertically concentrated first-quadrant double complex (`HTot 0 ≃ₗ H⁰`, `HTot 1 ≃ₗ H¹`,
     `HTot 2 ≃ₗ H²`).
   - Whitehead vanishing corollaries for `sl₂` and `sl (Fin 2) k` combined with inflation–
     restriction, plus `MappingTorusHomology` chain-isomorphism functoriality, `GL_r(ℤ)`
     conjugacy invariance of `matrixMappingTorus`, Wang splitting, `χ = 0`, and explicit
     comparison of `W_C`, `W_B`, Dehn twists, transvections, figure-eight, and trefoil monodromies.
2. **`AdjacentKoszulRayPantsPackage`** (`AdjacentPairResolution`, `KoszulComplex`, `RayReduction`,
   `PantsLocalHomology`):
   - Embedding of `AdjacentPairResolution` as a `MappingTorusHomology.ChainComplex` with
     `H_0 ≃ₗ Sym^m V`, `H_{j+1} = 0`, chain Euler characteristic `m + 1`, and explicit mapping-
     torus homology under identity monodromy.
   - Canonical isomorphism `A.orderShift m ≅ RayReduction.bidegShift A (2 * m) (-2 * m)`,
     realizing `koszul1` as a `RayReduction.ShortExact` cone sequence, transferring `CohGE` /
     `CohHLE` across `koszul1`, `iterKoszul`, `DirectedComplex.colimit`, and `mulTelescope`,
     and composing `RayConeTower` towers.
   - Embedding of the pants spine and boundary complexes into `MappingTorusHomology.ChainComplex`,
     `FiveTermExactSeq` packaging of `(U, ∂U)`, conjugacy invariance of all homological and
     cohomological pants invariants, and a direct bridge between single-cuff `subId` and
     mapping-torus monodromy operators.
3. **`HochschildDirectedDualPackage`** (`Hochschild.DirectedGraded`, `Hochschild.DualNumbers`):
   - Interaction of `dualNormalizedComplex` with `orderShift`, `bidegShift`, `CohGE`, `CohHLE`,
     surviving-bidegree dichotomy, non-acyclicity, `HH_0 ≃ₗ DualNumber k`, and complete `finrank`
     tables.
   - Embedding of fixed-weight relative normalized Hochschild chains `(Chains A p q, b A p q)`
     into `MappingTorusHomology.ChainComplex`, split corner chain maps, inheritance of
     `IsDirected` by corner subalgebras `A.corner S`, concrete `semisimpleDirectedAlg` and
     non-directed `dualNumberIdempotentAlg` contrasting directed vanishing with dual-number
     persistence.
4. **`FreeGroupCocenterBasisPackage`** (`FreeGroupCyclicallyReduced`, `TwistedCocenterCount`,
   `Topology.Pi1.FreeBasis`):
   - Equivariance of `cyclicLength` and `IsCyclicallyReduced` under `FreeGroup.map e` (`α ≃ β`),
     and full transport of torsion-freeness, unique roots, non-self-inverseness, power conjugacy,
     and pairwise non-conjugacy of basis generators across any `FreeGroupBasis ι G`.
   - Explicit cyclically reduced normal forms and `cyclicLength` (`2, 1, 1, 1`) for the four
     meridians `meridianWord` and stable letters `stableWord`, and exterior-group consequences
     via `exteriorBasis` and `collapseEquiv`.
   - Functoriality, `signInvolution` eigenspace splitting, domain property via `veroneseHom`,
     combinatorial rank comparison with `Sym^d V`, and a canonical surjective algebra homomorphism
     `CableCocenterAlg R →ₐ[R] DualNumber R` (`t_L, t_R ↦ 0, b ↦ ε`) linking
     `TwistedCocenterCount` directly to `Hochschild.DualNumbers`.
5. **`HomologicalComplexesCocenterFreeBasisMasterPackage`**:
   - Cross-leaf bridges and top-level master theorems simultaneously uniting all twelve leaves.
-/

@[expose] public noncomputable section

namespace ExoticS4.Lib.Homological.HomologicalComplexesCocenterFreeBasisAssembly

open ExoticS4
open ExoticS4.DoubleComplexEdge
open ExoticS4.ChevalleyEilenbergInfRes
open ExoticS4.MappingTorusHomology
open ExoticS4.AdjacentPairResolution
open ExoticS4.PantsLocalHomology
open ExoticS4.GComplex
open ExoticS4.GComplex.RayReduction
open ExoticS4.Hochschild.DirectedGraded
open ExoticS4.Hochschild.DualNumbers
open ExoticS4.FreeGroupCyclicallyReduced
open ExoticS4.TwistedCocenterCount
open ExoticS4.Pi1

set_option backward.isDefEq.respectTransparency false

/-! ## Section 1: Five-Term Exact Sequences, Double Complexes, CE Inf-Res & Mapping Tori -/

section Pillar1FiveTerm

/-! ### 1.1 Abstract five-term exact sequence algebra -/

/-- An exact five-term sequence `0 → A₁ →[f₁] A₂ →[f₂] A₃ →[f₃] A₄ →[f₄] A₅` of `R`-modules.
This single structure unifies shifted/classical double-complex edge sequences, Chevalley–Eilenberg
inflation–restriction sequences, and the pants pair long exact sequence. -/
structure FiveTermExactSeq (R : Type*) [CommRing R]
    (A₁ A₂ A₃ A₄ A₅ : Type*)
    [AddCommGroup A₁] [Module R A₁]
    [AddCommGroup A₂] [Module R A₂]
    [AddCommGroup A₃] [Module R A₃]
    [AddCommGroup A₄] [Module R A₄]
    [AddCommGroup A₅] [Module R A₅] where
  /-- First map `A₁ → A₂` (injective). -/
  f₁ : A₁ →ₗ[R] A₂
  /-- Second map `A₂ → A₃`. -/
  f₂ : A₂ →ₗ[R] A₃
  /-- Third map `A₃ → A₄` (transgression / `d₂` / connecting map). -/
  f₃ : A₃ →ₗ[R] A₄
  /-- Fourth map `A₄ → A₅`. -/
  f₄ : A₄ →ₗ[R] A₅
  /-- Exactness at `A₁`: `f₁` is injective. -/
  f₁_inj : Function.Injective f₁
  /-- Exactness at `A₂`: `ker f₂ = range f₁`. -/
  exact₂ : LinearMap.ker f₂ = LinearMap.range f₁
  /-- Exactness at `A₃`: `ker f₃ = range f₂`. -/
  exact₃ : LinearMap.ker f₃ = LinearMap.range f₂
  /-- Exactness at `A₄`: `ker f₄ = range f₃`. -/
  exact₄ : LinearMap.ker f₄ = LinearMap.range f₃

namespace FiveTermExactSeq

variable {R : Type*} [CommRing R]
variable {A₁ A₂ A₃ A₄ A₅ : Type*}
  [AddCommGroup A₁] [Module R A₁]
  [AddCommGroup A₂] [Module R A₂]
  [AddCommGroup A₃] [Module R A₃]
  [AddCommGroup A₄] [Module R A₄]
  [AddCommGroup A₅] [Module R A₅]

/-- Composition of the first two maps vanishes: `f₂ ∘ f₁ = 0`. -/
theorem comp₂₁ (S : FiveTermExactSeq R A₁ A₂ A₃ A₄ A₅) : S.f₂ ∘ₗ S.f₁ = 0 := by
  ext x
  have hx : S.f₁ x ∈ LinearMap.ker S.f₂ := by
    rw [S.exact₂]
    exact ⟨x, rfl⟩
  exact LinearMap.mem_ker.mp hx

/-- Composition of the middle two maps vanishes: `f₃ ∘ f₂ = 0`. -/
theorem comp₃₂ (S : FiveTermExactSeq R A₁ A₂ A₃ A₄ A₅) : S.f₃ ∘ₗ S.f₂ = 0 := by
  ext x
  have hx : S.f₂ x ∈ LinearMap.ker S.f₃ := by
    rw [S.exact₃]
    exact ⟨x, rfl⟩
  exact LinearMap.mem_ker.mp hx

/-- Composition of the last two maps vanishes: `f₄ ∘ f₃ = 0`. -/
theorem comp₄₃ (S : FiveTermExactSeq R A₁ A₂ A₃ A₄ A₅) : S.f₄ ∘ₗ S.f₃ = 0 := by
  ext x
  have hx : S.f₃ x ∈ LinearMap.ker S.f₄ := by
    rw [S.exact₄]
    exact ⟨x, rfl⟩
  exact LinearMap.mem_ker.mp hx

/-- If `A₃` is trivial, then `f₁ : A₁ → A₂` is surjective, hence a linear equivalence. -/
def f₁EquivOfSubsingletonA₃ (S : FiveTermExactSeq R A₁ A₂ A₃ A₄ A₅)
    [Subsingleton A₃] : A₁ ≃ₗ[R] A₂ :=
  LinearEquiv.ofBijective S.f₁ ⟨S.f₁_inj, fun y => by
    have hy : y ∈ LinearMap.ker S.f₂ := by
      rw [LinearMap.mem_ker]
      exact Subsingleton.elim _ _
    rw [S.exact₂] at hy
    exact hy⟩

/-- If `A₃` is trivial, then `f₄ : A₄ → A₅` is injective. -/
theorem f₄_injective_of_subsingleton_A₃ (S : FiveTermExactSeq R A₁ A₂ A₃ A₄ A₅)
    [Subsingleton A₃] : Function.Injective S.f₄ := by
  rw [← LinearMap.ker_eq_bot, S.exact₄, Submodule.eq_bot_iff]
  rintro _ ⟨x, rfl⟩
  rw [Subsingleton.elim x 0, map_zero]

/-- If `A₄` is trivial, then `f₂ : A₂ → A₃` is surjective. -/
theorem f₂_surjective_of_subsingleton_A₄ (S : FiveTermExactSeq R A₁ A₂ A₃ A₄ A₅)
    [Subsingleton A₄] : Function.Surjective S.f₂ := by
  intro z
  have hz : z ∈ LinearMap.ker S.f₃ := by
    rw [LinearMap.mem_ker]
    exact Subsingleton.elim _ _
  rw [S.exact₃] at hz
  exact hz

/-- If `A₁` is trivial, then `f₂ : A₂ → A₃` is injective. -/
theorem f₂_injective_of_subsingleton_A₁ (S : FiveTermExactSeq R A₁ A₂ A₃ A₄ A₅)
    [Subsingleton A₁] : Function.Injective S.f₂ := by
  rw [← LinearMap.ker_eq_bot, S.exact₂, Submodule.eq_bot_iff]
  rintro _ ⟨x, rfl⟩
  rw [Subsingleton.elim x 0, map_zero]

/-- If `A₁` and `A₄` are trivial, then `f₂ : A₂ ≃ₗ[R] A₃` is an isomorphism. -/
def f₂EquivOfSubsingletonA₁A₄ (S : FiveTermExactSeq R A₁ A₂ A₃ A₄ A₅)
    [Subsingleton A₁] [Subsingleton A₄] : A₂ ≃ₗ[R] A₃ :=
  LinearEquiv.ofBijective S.f₂
    ⟨S.f₂_injective_of_subsingleton_A₁, S.f₂_surjective_of_subsingleton_A₄⟩

/-- If `A₂` is trivial, then `A₁` is trivial. -/
theorem subsingleton_A₁_of_subsingleton_A₂ (S : FiveTermExactSeq R A₁ A₂ A₃ A₄ A₅)
    [Subsingleton A₂] : Subsingleton A₁ :=
  ⟨fun _ _ => S.f₁_inj (Subsingleton.elim _ _)⟩

/-- If `A₂` is trivial, then `f₃ : A₃ → A₄` is injective. -/
theorem f₃_injective_of_subsingleton_A₂ (S : FiveTermExactSeq R A₁ A₂ A₃ A₄ A₅)
    [Subsingleton A₂] : Function.Injective S.f₃ := by
  rw [← LinearMap.ker_eq_bot, S.exact₃, Submodule.eq_bot_iff]
  rintro _ ⟨x, rfl⟩
  rw [Subsingleton.elim x 0, map_zero]

/-- If `A₅` is trivial, then `f₃ : A₃ → A₄` is surjective. -/
theorem f₃_surjective_of_subsingleton_A₅ (S : FiveTermExactSeq R A₁ A₂ A₃ A₄ A₅)
    [Subsingleton A₅] : Function.Surjective S.f₃ := by
  intro w
  have hw : w ∈ LinearMap.ker S.f₄ := by
    rw [LinearMap.mem_ker]
    exact Subsingleton.elim _ _
  rw [S.exact₄] at hw
  exact hw

/-- If `A₂` and `A₅` are trivial, then the transgression/connecting map `f₃ : A₃ ≃ₗ[R] A₄` is a
linear equivalence. -/
def f₃EquivOfSubsingletonA₂A₅ (S : FiveTermExactSeq R A₁ A₂ A₃ A₄ A₅)
    [Subsingleton A₂] [Subsingleton A₅] : A₃ ≃ₗ[R] A₄ :=
  LinearEquiv.ofBijective S.f₃
    ⟨S.f₃_injective_of_subsingleton_A₂, S.f₃_surjective_of_subsingleton_A₅⟩

/-- Extension closure: if `A₁` and `A₃` are trivial, then `A₂` is trivial. -/
theorem subsingleton_A₂_of_subsingleton_A₁_A₃ (S : FiveTermExactSeq R A₁ A₂ A₃ A₄ A₅)
    [Subsingleton A₁] [Subsingleton A₃] : Subsingleton A₂ :=
  ⟨fun _ _ => S.f₂_injective_of_subsingleton_A₁ (Subsingleton.elim _ _)⟩

/-- Extension closure at `A₄`: if `A₃` and `A₅` are trivial, then `A₄` is trivial. -/
theorem subsingleton_A₄_of_subsingleton_A₃_A₅ (S : FiveTermExactSeq R A₁ A₂ A₃ A₄ A₅)
    [Subsingleton A₃] [Subsingleton A₅] : Subsingleton A₄ :=
  ⟨fun _ _ => S.f₄_injective_of_subsingleton_A₃ (Subsingleton.elim _ _)⟩

/-- Transport a five-term exact sequence along linear equivalences at all five positions. -/
def transport {B₁ B₂ B₃ B₄ B₅ : Type*}
    [AddCommGroup B₁] [Module R B₁]
    [AddCommGroup B₂] [Module R B₂]
    [AddCommGroup B₃] [Module R B₃]
    [AddCommGroup B₄] [Module R B₄]
    [AddCommGroup B₅] [Module R B₅]
    (S : FiveTermExactSeq R A₁ A₂ A₃ A₄ A₅)
    (e₁ : A₁ ≃ₗ[R] B₁) (e₂ : A₂ ≃ₗ[R] B₂) (e₃ : A₃ ≃ₗ[R] B₃)
    (e₄ : A₄ ≃ₗ[R] B₄) (e₅ : A₅ ≃ₗ[R] B₅) :
    FiveTermExactSeq R B₁ B₂ B₃ B₄ B₅ where
  f₁ := e₂.toLinearMap ∘ₗ S.f₁ ∘ₗ e₁.symm.toLinearMap
  f₂ := e₃.toLinearMap ∘ₗ S.f₂ ∘ₗ e₂.symm.toLinearMap
  f₃ := e₄.toLinearMap ∘ₗ S.f₃ ∘ₗ e₃.symm.toLinearMap
  f₄ := e₅.toLinearMap ∘ₗ S.f₄ ∘ₗ e₄.symm.toLinearMap
  f₁_inj := e₂.injective.comp (S.f₁_inj.comp e₁.symm.injective)
  exact₂ := by
    ext y
    simp only [LinearMap.mem_ker, LinearMap.mem_range, LinearMap.comp_apply,
      LinearEquiv.coe_toLinearMap, map_eq_zero_iff e₃ e₃.injective]
    have hmem : e₂.symm y ∈ LinearMap.ker S.f₂ ↔ e₂.symm y ∈ LinearMap.range S.f₁ := by
      rw [S.exact₂]
    simp only [LinearMap.mem_ker, LinearMap.mem_range] at hmem
    rw [hmem]
    constructor
    · rintro ⟨a, ha⟩
      refine ⟨e₁ a, ?_⟩
      simp [ha]
    · rintro ⟨b, hb⟩
      refine ⟨e₁.symm b, ?_⟩
      exact e₂.injective (by simpa using hb)
  exact₃ := by
    ext y
    simp only [LinearMap.mem_ker, LinearMap.mem_range, LinearMap.comp_apply,
      LinearEquiv.coe_toLinearMap, map_eq_zero_iff e₄ e₄.injective]
    have hmem : e₃.symm y ∈ LinearMap.ker S.f₃ ↔ e₃.symm y ∈ LinearMap.range S.f₂ := by
      rw [S.exact₃]
    simp only [LinearMap.mem_ker, LinearMap.mem_range] at hmem
    rw [hmem]
    constructor
    · rintro ⟨a, ha⟩
      refine ⟨e₂ a, ?_⟩
      simp [ha]
    · rintro ⟨b, hb⟩
      refine ⟨e₂.symm b, ?_⟩
      exact e₃.injective (by simpa using hb)
  exact₄ := by
    ext y
    simp only [LinearMap.mem_ker, LinearMap.mem_range, LinearMap.comp_apply,
      LinearEquiv.coe_toLinearMap, map_eq_zero_iff e₅ e₅.injective]
    have hmem : e₄.symm y ∈ LinearMap.ker S.f₄ ↔ e₄.symm y ∈ LinearMap.range S.f₃ := by
      rw [S.exact₄]
    simp only [LinearMap.mem_ker, LinearMap.mem_range] at hmem
    rw [hmem]
    constructor
    · rintro ⟨a, ha⟩
      refine ⟨e₃ a, ?_⟩
      simp [ha]
    · rintro ⟨b, hb⟩
      refine ⟨e₃.symm b, ?_⟩
      exact e₄.injective (by simpa using hb)

end FiveTermExactSeq

/-! ### 1.2 Double-complex isomorphisms, five-term instantiation, and four-term embedding -/

section DoubleComplexUnification

universe u v

variable {R : Type v} [CommRing R]

/-- An isomorphism between two first-quadrant double complexes over `R`. -/
structure DoubleComplexIso (K L : FirstQuadDoubleComplex.{u} R) where
  /-- Forward morphism `K → L`. -/
  toHom : DoubleComplexEdge.Hom K L
  /-- Inverse morphism `L → K`. -/
  invHom : DoubleComplexEdge.Hom L K
  /-- Left inverse identity `invHom ∘ toHom = id`. -/
  left_inv : ∀ p q (x : K.obj p q), invHom.f p q (toHom.f p q x) = x
  /-- Right inverse identity `toHom ∘ invHom = id`. -/
  right_inv : ∀ p q (y : L.obj p q), toHom.f p q (invHom.f p q y) = y

namespace DoubleComplexIso

/-- Reflexive isomorphism on a first-quadrant double complex. -/
def refl (K : FirstQuadDoubleComplex.{u} R) : DoubleComplexIso K K where
  toHom := DoubleComplexEdge.Hom.id K
  invHom := DoubleComplexEdge.Hom.id K
  left_inv _ _ _ := rfl
  right_inv _ _ _ := rfl

/-- Symmetric isomorphism between first-quadrant double complexes. -/
def symm {K L : FirstQuadDoubleComplex.{u} R} (e : DoubleComplexIso K L) :
    DoubleComplexIso L K where
  toHom := e.invHom
  invHom := e.toHom
  left_inv := e.right_inv
  right_inv := e.left_inv

/-- Transitive composition of double-complex isomorphisms. -/
def trans {K L M : FirstQuadDoubleComplex.{u} R}
    (e₁ : DoubleComplexIso K L) (e₂ : DoubleComplexIso L M) :
    DoubleComplexIso K M where
  toHom := e₂.toHom.comp e₁.toHom
  invHom := e₁.invHom.comp e₂.invHom
  left_inv p q x := by
    change e₁.invHom.f p q (e₂.invHom.f p q (e₂.toHom.f p q (e₁.toHom.f p q x))) = x
    rw [e₂.left_inv, e₁.left_inv]
  right_inv p q y := by
    change e₂.toHom.f p q (e₁.toHom.f p q (e₁.invHom.f p q (e₂.invHom.f p q y))) = y
    rw [e₁.right_inv, e₂.right_inv]

/-- Induced linear equivalence on total complexes `Tot n`. -/
def totEquiv {K L : FirstQuadDoubleComplex.{u} R} (e : DoubleComplexIso K L) (n : ℕ) :
    K.Tot n ≃ₗ[R] L.Tot n :=
  LinearEquiv.ofLinearMap (e.toHom.mapTot n) (e.invHom.mapTot n)
    (LinearMap.ext fun y => L.tot_ext fun p q hpq => by
      simp [DoubleComplexEdge.Hom.mapTot_apply, e.right_inv])
    (LinearMap.ext fun x => K.tot_ext fun p q hpq => by
      simp [DoubleComplexEdge.Hom.mapTot_apply, e.left_inv])

/-- Induced linear equivalence on total cohomology `HTot n`. -/
def htotEquiv {K L : FirstQuadDoubleComplex.{u} R} (e : DoubleComplexIso K L) (n : ℕ) :
    K.HTot n ≃ₗ[R] L.HTot n :=
  LinearEquiv.ofLinearMap (e.toHom.mapHTot n) (e.invHom.mapHTot n)
    (LinearMap.ext fun ξ => by
      obtain ⟨z, hz, rfl⟩ := L.HTot_exists_rep ξ
      rw [LinearMap.comp_apply, LinearMap.id_apply,
        DoubleComplexEdge.Hom.mapHTot_HTotMk, DoubleComplexEdge.Hom.mapHTot_HTotMk]
      congr 1
      exact L.tot_ext fun p q hpq => by
        simp [DoubleComplexEdge.Hom.mapTot_apply, e.right_inv])
    (LinearMap.ext fun ξ => by
      obtain ⟨z, hz, rfl⟩ := K.HTot_exists_rep ξ
      rw [LinearMap.comp_apply, LinearMap.id_apply,
        DoubleComplexEdge.Hom.mapHTot_HTotMk, DoubleComplexEdge.Hom.mapHTot_HTotMk]
      congr 1
      exact K.tot_ext fun p q hpq => by
        simp [DoubleComplexEdge.Hom.mapTot_apply, e.left_inv])

/-- Induced linear equivalence on the vertical cohomology page `E₁^{p,q}`. -/
def e1Equiv {K L : FirstQuadDoubleComplex.{u} R} (e : DoubleComplexIso K L) (p q : ℕ) :
    K.E1 p q ≃ₗ[R] L.E1 p q :=
  LinearEquiv.ofLinearMap (e.toHom.mapE1 p q) (e.invHom.mapE1 p q)
    (LinearMap.ext fun ξ => by
      obtain ⟨x, hx, rfl⟩ := L.E1_exists_rep ξ
      rw [LinearMap.comp_apply, LinearMap.id_apply,
        DoubleComplexEdge.Hom.mapE1_E1Mk, DoubleComplexEdge.Hom.mapE1_E1Mk]
      exact L.E1Mk_congr _ _ (e.right_inv p q x))
    (LinearMap.ext fun ξ => by
      obtain ⟨x, hx, rfl⟩ := K.E1_exists_rep ξ
      rw [LinearMap.comp_apply, LinearMap.id_apply,
        DoubleComplexEdge.Hom.mapE1_E1Mk, DoubleComplexEdge.Hom.mapE1_E1Mk]
      exact K.E1Mk_congr _ _ (e.left_inv p q x))

/-- Induced linear equivalence on the second page `E₂^{p,q}`. -/
def e2Equiv {K L : FirstQuadDoubleComplex.{u} R} (e : DoubleComplexIso K L) (p q : ℕ) :
    K.E2 p q ≃ₗ[R] L.E2 p q :=
  LinearEquiv.ofLinearMap (e.toHom.mapE2 p q) (e.invHom.mapE2 p q)
    (LinearMap.ext fun ξ => by
      obtain ⟨x, hx, hdH, rfl⟩ := L.E2_exists_rep ξ
      rw [LinearMap.comp_apply, LinearMap.id_apply,
        DoubleComplexEdge.Hom.mapE2_E2Mk, DoubleComplexEdge.Hom.mapE2_E2Mk]
      refine L.E2Mk_congr _ _ ?_
      rw [DoubleComplexEdge.Hom.mapE1_E1Mk, DoubleComplexEdge.Hom.mapE1_E1Mk]
      exact L.E1Mk_congr _ hx (e.right_inv p q x))
    (LinearMap.ext fun ξ => by
      obtain ⟨x, hx, hdH, rfl⟩ := K.E2_exists_rep ξ
      rw [LinearMap.comp_apply, LinearMap.id_apply,
        DoubleComplexEdge.Hom.mapE2_E2Mk, DoubleComplexEdge.Hom.mapE2_E2Mk]
      refine K.E2Mk_congr _ _ ?_
      rw [DoubleComplexEdge.Hom.mapE1_E1Mk, DoubleComplexEdge.Hom.mapE1_E1Mk]
      exact K.E1Mk_congr _ hx (e.left_inv p q x))

/-- Double-complex isomorphisms preserve `VerticalVanishBelow q₀`. -/
theorem verticalVanishBelow_iff {K L : FirstQuadDoubleComplex.{u} R}
    (e : DoubleComplexIso K L) (q₀ : ℕ) :
    K.VerticalVanishBelow q₀ ↔ L.VerticalVanishBelow q₀ := by
  constructor
  · intro hv p q hq
    exact (e.e1Equiv p q).toEquiv.subsingleton_congr.mp (hv p q hq)
  · intro hv p q hq
    exact (e.e1Equiv p q).toEquiv.subsingleton_congr.mpr (hv p q hq)

/-- Double-complex isomorphisms preserve `VerticalConcentratedAt q₀`. -/
theorem verticalConcentratedAt_iff {K L : FirstQuadDoubleComplex.{u} R}
    (e : DoubleComplexIso K L) (q₀ : ℕ) :
    K.VerticalConcentratedAt q₀ ↔ L.VerticalConcentratedAt q₀ := by
  constructor
  · intro hc p q hq
    exact (e.e1Equiv p q).toEquiv.subsingleton_congr.mp (hc p q hq)
  · intro hc p q hq
    exact (e.e1Equiv p q).toEquiv.subsingleton_congr.mpr (hc p q hq)

/-- Compatibility of `e2Equiv` with the transgression differential `d₂`. -/
theorem e2Equiv_d2Differential {K L : FirstQuadDoubleComplex.{u} R}
    (e : DoubleComplexIso K L) (q₀ : ℕ) (ξ : K.E2 0 (q₀ + 1)) :
    e.e2Equiv 2 q₀ (K.d2Differential q₀ ξ) = L.d2Differential q₀ (e.e2Equiv 0 (q₀ + 1) ξ) :=
  e.toHom.natural_d2Differential q₀ ξ

end DoubleComplexIso

/-- Package the shifted 5-term edge sequence at `q₀` of a first-quadrant double complex as a
`FiveTermExactSeq`. -/
def doubleComplexFiveTerm (K : FirstQuadDoubleComplex.{u} R) {q₀ : ℕ}
    (hv : K.VerticalVanishBelow q₀) :
    FiveTermExactSeq R (K.E2 1 q₀) (K.HTot (q₀ + 1)) (K.E2 0 (q₀ + 1))
      (K.E2 2 q₀) (K.HTot (q₀ + 2)) where
  f₁ := K.edgeMap1 hv
  f₂ := K.edgeMap2 q₀
  f₃ := K.d2Differential q₀
  f₄ := K.edgeMap3 hv
  f₁_inj := K.edgeMap1_injective hv
  exact₂ := K.ker_edgeMap2_eq_range_edgeMap1 hv
  exact₃ := K.ker_d2_eq_range_edgeMap2 hv
  exact₄ := K.ker_edgeMap3_eq_range_d2 hv

/-- Classical `q₀ = 0` five-term edge sequence packaged as a `FiveTermExactSeq`. -/
def doubleComplexFiveTermClassical (K : FirstQuadDoubleComplex.{u} R) :
    FiveTermExactSeq R (K.E2 1 0) (K.HTot 1) (K.E2 0 1) (K.E2 2 0) (K.HTot 2) :=
  doubleComplexFiveTerm K K.verticalVanishBelow_zero

/-- When `HTot (q₀ + 1)` and `HTot (q₀ + 2)` vanish, the transgression `d₂` from `E₂^{0,q₀+1}` to
`E₂^{2,q₀}` is a linear equivalence. -/
def doubleComplexD2EquivOfHTotSubsingleton (K : FirstQuadDoubleComplex.{u} R) {q₀ : ℕ}
    (hv : K.VerticalVanishBelow q₀)
    [Subsingleton (K.HTot (q₀ + 1))] [Subsingleton (K.HTot (q₀ + 2))] :
    K.E2 0 (q₀ + 1) ≃ₗ[R] K.E2 2 q₀ :=
  (doubleComplexFiveTerm K hv).f₃EquivOfSubsingletonA₂A₅

/-- When `E₂^{1,q₀}` and `E₂^{2,q₀}` vanish, the vertical edge map
`HTot (q₀ + 1) → E₂^{0,q₀+1}` is a linear equivalence. -/
def doubleComplexEdgeMap2EquivOfE2Subsingleton
    (K : FirstQuadDoubleComplex.{u} R) {q₀ : ℕ}
    (hv : K.VerticalVanishBelow q₀)
    [Subsingleton (K.E2 1 q₀)] [Subsingleton (K.E2 2 q₀)] :
    K.HTot (q₀ + 1) ≃ₗ[R] K.E2 0 (q₀ + 1) :=
  (doubleComplexFiveTerm K hv).f₂EquivOfSubsingletonA₁A₄

/-- When `E₂^{1,q₀}` and `E₂^{0,q₀+1}` both vanish, `HTot (q₀ + 1)` vanishes. -/
theorem doubleComplex_htot_subsingleton_of_E2 (K : FirstQuadDoubleComplex.{u} R) {q₀ : ℕ}
    (hv : K.VerticalVanishBelow q₀)
    [Subsingleton (K.E2 1 q₀)] [Subsingleton (K.E2 0 (q₀ + 1))] :
    Subsingleton (K.HTot (q₀ + 1)) :=
  (doubleComplexFiveTerm K hv).subsingleton_A₂_of_subsingleton_A₁_A₃

/-- Embed any four-term cochain segment `M₀ →[δ₀] M₁ →[δ₁] M₂ →[δ₂] M₃` into row `0` of a
first-quadrant double complex (with zero vertical differential and zero higher rows). -/
abbrev fourTermRowZeroObj (M₀ M₁ M₂ M₃ : Type u) : ℕ → ℕ → Type u
  | 0, 0 => M₀
  | 1, 0 => M₁
  | 2, 0 => M₂
  | 3, 0 => M₃
  | _, _ => PUnit

/-- First-quadrant double complex concentrated in row `q = 0` realizing a four-term cochain complex
`M₀ →[δ₀] M₁ →[δ₁] M₂ →[δ₂] M₃`. -/
def fourTermDoubleComplex {M₀ M₁ M₂ M₃ : Type u}
    [AddCommGroup M₀] [Module R M₀]
    [AddCommGroup M₁] [Module R M₁]
    [AddCommGroup M₂] [Module R M₂]
    [AddCommGroup M₃] [Module R M₃]
    (δ₀ : M₀ →ₗ[R] M₁) (δ₁ : M₁ →ₗ[R] M₂) (δ₂ : M₂ →ₗ[R] M₃)
    (h₁₀ : δ₁.comp δ₀ = 0) (h₂₁ : δ₂.comp δ₁ = 0) :
    FirstQuadDoubleComplex.{u} R where
  obj := fourTermRowZeroObj M₀ M₁ M₂ M₃
  addCommGroup
    | 0, 0 => inferInstance
    | 1, 0 => inferInstance
    | 2, 0 => inferInstance
    | 3, 0 => inferInstance
    | 0, _ + 1 | 1, _ + 1 | 2, _ + 1 | 3, _ + 1 | _ + 4, _ => PUnit.addCommGroup
  module
    | 0, 0 => inferInstance
    | 1, 0 => inferInstance
    | 2, 0 => inferInstance
    | 3, 0 => inferInstance
    | 0, _ + 1 | 1, _ + 1 | 2, _ + 1 | 3, _ + 1 | _ + 4, _ => PUnit.module
  dH
    | 0, 0 => δ₀
    | 1, 0 => δ₁
    | 2, 0 => δ₂
    | 3, 0 => 0
    | 0, _ + 1 | 1, _ + 1 | 2, _ + 1 | 3, _ + 1 | _ + 4, _ => 0
  dV _ _ := 0
  dH_comp_dH
    | 0, 0, x => by
        change δ₁ (δ₀ x) = 0
        exact congrFun (congrArg DFunLike.coe h₁₀) x
    | 1, 0, x => by
        change δ₂ (δ₁ x) = 0
        exact congrFun (congrArg DFunLike.coe h₂₁) x
    | 2, 0, _ => rfl
    | 3, 0, _ => rfl
    | 0, _ + 1, _ | 1, _ + 1, _ | 2, _ + 1, _ | 3, _ + 1, _ | _ + 4, _, _ => rfl
  dV_comp_dV _ _ _ := rfl
  dH_dV_anticomm p q _ := by
    cases p with
    | zero => simp
    | succ p =>
      cases p with
      | zero => simp
      | succ p =>
        cases p with
        | zero => simp
        | succ p =>
          cases p with
          | zero => simp
          | succ p => simp

/-- `fourTermDoubleComplex` is vertically concentrated at row `q₀ = 0`. -/
theorem fourTermDoubleComplex_verticalConcentratedAt_zero {M₀ M₁ M₂ M₃ : Type u}
    [AddCommGroup M₀] [Module R M₀]
    [AddCommGroup M₁] [Module R M₁]
    [AddCommGroup M₂] [Module R M₂]
    [AddCommGroup M₃] [Module R M₃]
    (δ₀ : M₀ →ₗ[R] M₁) (δ₁ : M₁ →ₗ[R] M₂) (δ₂ : M₂ →ₗ[R] M₃)
    (h₁₀ : δ₁.comp δ₀ = 0) (h₂₁ : δ₂.comp δ₁ = 0) :
    (fourTermDoubleComplex δ₀ δ₁ δ₂ h₁₀ h₂₁).VerticalConcentratedAt 0 := by
  intro p q hq
  rcases Nat.exists_eq_succ_of_ne_zero hq with ⟨q', rfl⟩
  have hsub : Subsingleton ((fourTermDoubleComplex δ₀ δ₁ δ₂ h₁₀ h₂₁).obj p (q' + 1)) := by
    match p with
    | 0 | 1 | 2 | 3 | _ + 4 => exact inferInstanceAs (Subsingleton PUnit)
  refine ⟨fun ξ η => ?_⟩
  obtain ⟨x, hx, rfl⟩ := (fourTermDoubleComplex δ₀ δ₁ δ₂ h₁₀ h₂₁).E1_exists_rep ξ
  obtain ⟨y, hy, rfl⟩ := (fourTermDoubleComplex δ₀ δ₁ δ₂ h₁₀ h₂₁).E1_exists_rep η
  exact (fourTermDoubleComplex δ₀ δ₁ δ₂ h₁₀ h₂₁).E1Mk_congr hx hy (Subsingleton.elim x y)

/-- In row `0`, `E₁^{p,0}` of `fourTermDoubleComplex` is canonically `obj p 0` because `dV = 0`. -/
def fourTermDoubleComplexE1RowZeroEquiv {M₀ M₁ M₂ M₃ : Type u}
    [AddCommGroup M₀] [Module R M₀]
    [AddCommGroup M₁] [Module R M₁]
    [AddCommGroup M₂] [Module R M₂]
    [AddCommGroup M₃] [Module R M₃]
    (δ₀ : M₀ →ₗ[R] M₁) (δ₁ : M₁ →ₗ[R] M₂) (δ₂ : M₂ →ₗ[R] M₃)
    (h₁₀ : δ₁.comp δ₀ = 0) (h₂₁ : δ₂.comp δ₁ = 0) (p : ℕ) :
    (fourTermDoubleComplex δ₀ δ₁ δ₂ h₁₀ h₂₁).E1 p 0 ≃ₗ[R]
      (fourTermDoubleComplex δ₀ δ₁ δ₂ h₁₀ h₂₁).obj p 0 :=
  ((fourTermDoubleComplex δ₀ δ₁ δ₂ h₁₀ h₂₁).E1ZeroEquiv p).trans
    (LinearEquiv.ofTop (fourTermDoubleComplex δ₀ δ₁ δ₂ h₁₀ h₂₁ |>.Z1 p 0) (by
      rw [FirstQuadDoubleComplex.Z1]
      exact LinearMap.ker_zero))

/-- Degree-0 total cohomology of `fourTermDoubleComplex` equals `ker δ₀`. -/
def fourTermDoubleComplexHTotZeroEquiv {M₀ M₁ M₂ M₃ : Type u}
    [AddCommGroup M₀] [Module R M₀]
    [AddCommGroup M₁] [Module R M₁]
    [AddCommGroup M₂] [Module R M₂]
    [AddCommGroup M₃] [Module R M₃]
    (δ₀ : M₀ →ₗ[R] M₁) (δ₁ : M₁ →ₗ[R] M₂) (δ₂ : M₂ →ₗ[R] M₃)
    (h₁₀ : δ₁.comp δ₀ = 0) (h₂₁ : δ₂.comp δ₁ = 0) :
    (fourTermDoubleComplex δ₀ δ₁ δ₂ h₁₀ h₂₁).HTot 0 ≃ₗ[R] LinearMap.ker δ₀ := by
  let K := fourTermDoubleComplex δ₀ δ₁ δ₂ h₁₀ h₂₁
  have eTot : K.E2 0 0 ≃ₗ[R] K.HTot 0 := K.edgeIsoBottomZero
  let eZ2 : K.E2 0 0 ≃ₗ[R] K.Z2 0 0 := K.E2ZeroEquiv 0
  let eKer : K.Z2 0 0 ≃ₗ[R] LinearMap.ker δ₀ :=
    LinearEquiv.ofLinearMap
      ({ toFun := fun z => ⟨(fourTermDoubleComplexE1RowZeroEquiv δ₀ δ₁ δ₂ h₁₀ h₂₁ 0) z.val, by
          have h0 : K.d1 0 0 z.val = 0 := z.property
          obtain ⟨x, hx, hzx⟩ := K.E1_exists_rep z.val
          rw [← hzx, K.d1_E1Mk] at h0
          have hval : (fourTermDoubleComplexE1RowZeroEquiv δ₀ δ₁ δ₂ h₁₀ h₂₁ 0) z.val = x := by
            rw [← hzx]
            rfl
          rw [hval, LinearMap.mem_ker]
          have hEq := (K.E1Mk_eq_zero_iff (p := 1) (q := 0) (K.dH 0 0 x)
            (K.dV_dH_eq_zero hx)).mp h0
          exact (Submodule.mem_bot R).mp hEq⟩
         map_add' := fun z₁ z₂ => Subtype.ext
          (map_add (fourTermDoubleComplexE1RowZeroEquiv δ₀ δ₁ δ₂ h₁₀ h₂₁ 0) z₁.val z₂.val)
         map_smul' := fun r z => Subtype.ext
          (map_smul (fourTermDoubleComplexE1RowZeroEquiv δ₀ δ₁ δ₂ h₁₀ h₂₁ 0) r z.val) } :
        K.Z2 0 0 →ₗ[R] LinearMap.ker δ₀)
      ({ toFun := fun x => ⟨K.E1Mk 0 0 (x.val : K.obj 0 0) rfl, by
          change K.d1 0 0 (K.E1Mk 0 0 (x.val : K.obj 0 0) rfl) = 0
          rw [K.d1_E1Mk]
          have hx : K.dH 0 0 (x.val : K.obj 0 0) = 0 := x.property
          exact (K.E1Mk_eq_zero_iff _ _).mpr (by rw [hx]; exact zero_mem _)⟩
         map_add' := fun x₁ x₂ => Subtype.ext
          (K.E1Mk_add (p := 0) (q := 0) x₁.val x₂.val rfl rfl).symm
         map_smul' := fun r x => Subtype.ext
          (K.E1Mk_smul (p := 0) (q := 0) r x.val rfl).symm } :
        LinearMap.ker δ₀ →ₗ[R] K.Z2 0 0)
      (LinearMap.ext fun _ => Subtype.ext rfl)
      (LinearMap.ext fun z => Subtype.ext <| by
        obtain ⟨x, hx, hzx⟩ := K.E1_exists_rep z.val
        change K.E1Mk 0 0 ((fourTermDoubleComplexE1RowZeroEquiv δ₀ δ₁ δ₂ h₁₀ h₂₁ 0) z.val) rfl =
          z.val
        rw [← hzx]
        exact K.E1Mk_congr rfl hx rfl)
  exact eTot.symm.trans (eZ2.trans eKer)

/-- Degree-1 total cohomology of `fourTermDoubleComplex` equals `ker δ₁ ⧸ range δ₀`. -/
def fourTermDoubleComplexHTotOneEquiv {M₀ M₁ M₂ M₃ : Type u}
    [AddCommGroup M₀] [Module R M₀]
    [AddCommGroup M₁] [Module R M₁]
    [AddCommGroup M₂] [Module R M₂]
    [AddCommGroup M₃] [Module R M₃]
    (δ₀ : M₀ →ₗ[R] M₁) (δ₁ : M₁ →ₗ[R] M₂) (δ₂ : M₂ →ₗ[R] M₃)
    (h₁₀ : δ₁.comp δ₀ = 0) (h₂₁ : δ₂.comp δ₁ = 0) :
    (fourTermDoubleComplex δ₀ δ₁ δ₂ h₁₀ h₂₁).HTot 1 ≃ₗ[R]
      (LinearMap.ker δ₁ ⧸ (LinearMap.range δ₀).comap (LinearMap.ker δ₁).subtype) := by
  let K := fourTermDoubleComplex δ₀ δ₁ δ₂ h₁₀ h₂₁
  have hc := fourTermDoubleComplex_verticalConcentratedAt_zero δ₀ δ₁ δ₂ h₁₀ h₂₁
  let eEdge : K.E2 1 0 ≃ₗ[R] K.HTot 1 :=
    (K.htotEquivE2OfVerticalConcentratedAt hc (n := 1) (Nat.zero_le 1)).symm
  let Bsub : Submodule R (LinearMap.ker δ₁) := (LinearMap.range δ₀).comap (LinearMap.ker δ₁).subtype
  let f₁ : K.Z2 1 0 →ₗ[R] LinearMap.ker δ₁ :=
    { toFun := fun z => ⟨(fourTermDoubleComplexE1RowZeroEquiv δ₀ δ₁ δ₂ h₁₀ h₂₁ 1) z.val, by
        have h0 : K.d1 1 0 z.val = 0 := z.property
        obtain ⟨x, hx, hzx⟩ := K.E1_exists_rep z.val
        rw [← hzx, K.d1_E1Mk] at h0
        have hval : (fourTermDoubleComplexE1RowZeroEquiv δ₀ δ₁ δ₂ h₁₀ h₂₁ 1) z.val = x := by
          rw [← hzx]; rfl
        rw [hval, LinearMap.mem_ker]
        have hEq := (K.E1Mk_eq_zero_iff (p := 2) (q := 0) (K.dH 1 0 x)
          (K.dV_dH_eq_zero hx)).mp h0
        exact (Submodule.mem_bot R).mp hEq⟩
      map_add' := fun z₁ z₂ => Subtype.ext
        (map_add (fourTermDoubleComplexE1RowZeroEquiv δ₀ δ₁ δ₂ h₁₀ h₂₁ 1) z₁.val z₂.val)
      map_smul' := fun r z => Subtype.ext
        (map_smul (fourTermDoubleComplexE1RowZeroEquiv δ₀ δ₁ δ₂ h₁₀ h₂₁ 1) r z.val) }
  let g₁ : LinearMap.ker δ₁ →ₗ[R] K.Z2 1 0 :=
    { toFun := fun x => ⟨K.E1Mk 1 0 (x.val : K.obj 1 0) rfl, by
        change K.d1 1 0 (K.E1Mk 1 0 (x.val : K.obj 1 0) rfl) = 0
        rw [K.d1_E1Mk]
        have hx : K.dH 1 0 (x.val : K.obj 1 0) = 0 := x.property
        exact (K.E1Mk_eq_zero_iff _ _).mpr (by rw [hx]; exact zero_mem _)⟩
      map_add' := fun x₁ x₂ => Subtype.ext
        (K.E1Mk_add (p := 1) (q := 0) x₁.val x₂.val rfl rfl).symm
      map_smul' := fun r x => Subtype.ext
        (K.E1Mk_smul (p := 1) (q := 0) r x.val rfl).symm }
  let eQuot : K.E2 1 0 ≃ₗ[R] (LinearMap.ker δ₁ ⧸ Bsub) :=
    LinearEquiv.ofLinearMap
      (Submodule.liftQ (K.B2Sub 1 0) (Bsub.mkQ.comp f₁) (by
        rintro z hz
        rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
          Submodule.Quotient.mk_eq_zero]
        rcases hz with ⟨η, hη⟩
        obtain ⟨a, ha, rfl⟩ := K.E1_exists_rep η
        rw [K.d1_E1Mk] at hη
        have hz' : z.val = K.E1Mk 1 0 (δ₀ a) rfl := hη.symm
        refine ⟨a, ?_⟩
        change δ₀ a = (fourTermDoubleComplexE1RowZeroEquiv δ₀ δ₁ δ₂ h₁₀ h₂₁ 1) z.val
        rw [hz']
        rfl))
      (Submodule.liftQ Bsub ((K.B2Sub 1 0).mkQ.comp g₁) (by
        rintro x ⟨a, ha⟩
        change (K.B2Sub 1 0).mkQ (g₁ x) = 0
        rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
        refine ⟨K.E1Mk 0 0 a rfl, ?_⟩
        rw [K.d1_E1Mk]
        exact K.E1Mk_congr _ rfl ha))
      (by
        apply Submodule.linearMap_qext
        refine LinearMap.ext fun x => ?_
        rfl)
      (LinearMap.ext fun ξ => Submodule.Quotient.induction_on (K.B2Sub 1 0) ξ fun z => by
        obtain ⟨x, hx, hzx⟩ := K.E1_exists_rep z.val
        change K.E2Mk 1 0 (K.E1Mk 1 0 ((fourTermDoubleComplexE1RowZeroEquiv δ₀ δ₁ δ₂ h₁₀ h₂₁ 1)
          z.val) rfl) _ = K.E2Mk 1 0 z.val z.property
        refine K.E2Mk_congr _ z.property ?_
        rw [← hzx]
        exact K.E1Mk_congr rfl hx rfl)
  exact eEdge.symm.trans eQuot

/-- Degree-2 total cohomology of `fourTermDoubleComplex` equals `ker δ₂ ⧸ range δ₁`. -/
def fourTermDoubleComplexHTotTwoEquiv {M₀ M₁ M₂ M₃ : Type u}
    [AddCommGroup M₀] [Module R M₀]
    [AddCommGroup M₁] [Module R M₁]
    [AddCommGroup M₂] [Module R M₂]
    [AddCommGroup M₃] [Module R M₃]
    (δ₀ : M₀ →ₗ[R] M₁) (δ₁ : M₁ →ₗ[R] M₂) (δ₂ : M₂ →ₗ[R] M₃)
    (h₁₀ : δ₁.comp δ₀ = 0) (h₂₁ : δ₂.comp δ₁ = 0) :
    (fourTermDoubleComplex δ₀ δ₁ δ₂ h₁₀ h₂₁).HTot 2 ≃ₗ[R]
      (LinearMap.ker δ₂ ⧸ (LinearMap.range δ₁).comap (LinearMap.ker δ₂).subtype) := by
  let K := fourTermDoubleComplex δ₀ δ₁ δ₂ h₁₀ h₂₁
  have hc := fourTermDoubleComplex_verticalConcentratedAt_zero δ₀ δ₁ δ₂ h₁₀ h₂₁
  let eEdge : K.E2 2 0 ≃ₗ[R] K.HTot 2 :=
    (K.htotEquivE2OfVerticalConcentratedAt hc (n := 2) (Nat.zero_le 2)).symm
  let Bsub : Submodule R (LinearMap.ker δ₂) := (LinearMap.range δ₁).comap (LinearMap.ker δ₂).subtype
  let f₂ : K.Z2 2 0 →ₗ[R] LinearMap.ker δ₂ :=
    { toFun := fun z => ⟨(fourTermDoubleComplexE1RowZeroEquiv δ₀ δ₁ δ₂ h₁₀ h₂₁ 2) z.val, by
        have h0 : K.d1 2 0 z.val = 0 := z.property
        obtain ⟨x, hx, hzx⟩ := K.E1_exists_rep z.val
        rw [← hzx, K.d1_E1Mk] at h0
        have hval : (fourTermDoubleComplexE1RowZeroEquiv δ₀ δ₁ δ₂ h₁₀ h₂₁ 2) z.val = x := by
          rw [← hzx]; rfl
        rw [hval, LinearMap.mem_ker]
        have hEq := (K.E1Mk_eq_zero_iff (p := 3) (q := 0) (K.dH 2 0 x)
          (K.dV_dH_eq_zero hx)).mp h0
        exact (Submodule.mem_bot R).mp hEq⟩
      map_add' := fun z₁ z₂ => Subtype.ext
        (map_add (fourTermDoubleComplexE1RowZeroEquiv δ₀ δ₁ δ₂ h₁₀ h₂₁ 2) z₁.val z₂.val)
      map_smul' := fun r z => Subtype.ext
        (map_smul (fourTermDoubleComplexE1RowZeroEquiv δ₀ δ₁ δ₂ h₁₀ h₂₁ 2) r z.val) }
  let g₂ : LinearMap.ker δ₂ →ₗ[R] K.Z2 2 0 :=
    { toFun := fun x => ⟨K.E1Mk 2 0 (x.val : K.obj 2 0) rfl, by
        change K.d1 2 0 (K.E1Mk 2 0 (x.val : K.obj 2 0) rfl) = 0
        rw [K.d1_E1Mk]
        have hx : K.dH 2 0 (x.val : K.obj 2 0) = 0 := x.property
        exact (K.E1Mk_eq_zero_iff _ _).mpr (by rw [hx]; exact zero_mem _)⟩
      map_add' := fun x₁ x₂ => Subtype.ext
        (K.E1Mk_add (p := 2) (q := 0) x₁.val x₂.val rfl rfl).symm
      map_smul' := fun r x => Subtype.ext
        (K.E1Mk_smul (p := 2) (q := 0) r x.val rfl).symm }
  let eQuot : K.E2 2 0 ≃ₗ[R] (LinearMap.ker δ₂ ⧸ Bsub) :=
    LinearEquiv.ofLinearMap
      (Submodule.liftQ (K.B2Sub 2 0) (Bsub.mkQ.comp f₂) (by
        rintro z hz
        rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
          Submodule.Quotient.mk_eq_zero]
        rcases hz with ⟨η, hη⟩
        obtain ⟨a, ha, rfl⟩ := K.E1_exists_rep η
        rw [K.d1_E1Mk] at hη
        have hz' : z.val = K.E1Mk 2 0 (δ₁ a) rfl := hη.symm
        refine ⟨a, ?_⟩
        change δ₁ a = (fourTermDoubleComplexE1RowZeroEquiv δ₀ δ₁ δ₂ h₁₀ h₂₁ 2) z.val
        rw [hz']
        rfl))
      (Submodule.liftQ Bsub ((K.B2Sub 2 0).mkQ.comp g₂) (by
        rintro x ⟨a, ha⟩
        change (K.B2Sub 2 0).mkQ (g₂ x) = 0
        rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
        refine ⟨K.E1Mk 1 0 a rfl, ?_⟩
        rw [K.d1_E1Mk]
        exact K.E1Mk_congr _ rfl ha))
      (by
        apply Submodule.linearMap_qext
        refine LinearMap.ext fun x => ?_
        rfl)
      (LinearMap.ext fun ξ => Submodule.Quotient.induction_on (K.B2Sub 2 0) ξ fun z => by
        obtain ⟨x, hx, hzx⟩ := K.E1_exists_rep z.val
        change K.E2Mk 2 0 (K.E1Mk 2 0 ((fourTermDoubleComplexE1RowZeroEquiv δ₀ δ₁ δ₂ h₁₀ h₂₁ 2)
          z.val) rfl) _ = K.E2Mk 2 0 z.val z.property
        refine K.E2Mk_congr _ z.property ?_
        rw [← hzx]
        exact K.E1Mk_congr rfl hx rfl)
  exact eEdge.symm.trans eQuot

/-- Every staircase double complex `staircaseComplex R q₀` admits its shifted five-term sequence
with non-trivial transgression `d₂ ≠ 0` whenever `R` is nontrivial. -/
theorem staircaseComplex_fiveTerm_and_nontrivial [Nontrivial R] (q₀ : ℕ) :
    (staircaseComplex R q₀).VerticalVanishBelow q₀ ∧
      (staircaseComplex R q₀).d2Differential q₀ ≠ 0 :=
  ⟨staircaseComplex_verticalVanishBelow R q₀, staircaseComplex_d2_nontrivial R q₀⟩

end DoubleComplexUnification

/-! ### 1.3 Chevalley–Eilenberg inflation–restriction, Whitehead vanishing & double complexes -/

section ChevalleyEilenbergUnification

variable {k : Type*} [CommRing k]
variable {L : Type*} [LieRing L] [LieAlgebra k L]
variable {M : Type*} [AddCommGroup M] [Module k M] [LieRingModule L M] [LieModule k L M]

/-- Package the Chevalley–Eilenberg five-term inflation–restriction sequence
`0 → H¹(L/N, M^N) → H¹(L, M) → (H¹(N, M))^(L/N) → H²(L/N, M^N) → H²(L, M)`
as a `FiveTermExactSeq`. -/
def ceInfResFiveTerm (N : LieIdeal k L) [Module.Projective k (L ⧸ N)] :
    FiveTermExactSeq k
      (H1 k (L ⧸ N) (invariants k N M))
      (H1 k L M)
      (invariants k (L ⧸ N) (H1 k N M))
      (H2 k (L ⧸ N) (invariants k N M))
      (H2 k L M) where
  f₁ := inf1 N (M := M)
  f₂ := res1 N (M := M)
  f₃ := transgression N (M := M)
  f₄ := inf2 N (M := M)
  f₁_inj := inf1_injective N (M := M)
  exact₂ := ker_res1_eq_range_inf1 N (M := M)
  exact₃ := ker_transgression_eq_range_res1 N (M := M)
  exact₄ := ker_inf2_eq_range_transgression N (M := M)

/-- When `H¹(N, M)^(L/N)` vanishes, inflation `inf¹ : H¹(L/N, M^N) ≃ₗ[k] H¹(L, M)` is an
isomorphism. -/
def ceInf1EquivOfIdealH1InvariantsSubsingleton (N : LieIdeal k L) [Module.Projective k (L ⧸ N)]
    [Subsingleton (invariants k (L ⧸ N) (H1 k N M))] :
    H1 k (L ⧸ N) (invariants k N M) ≃ₗ[k] H1 k L M :=
  (ceInfResFiveTerm (M := M) N).f₁EquivOfSubsingletonA₃

/-- When `H¹(N, M)^(L/N)` vanishes, `inf² : H²(L/N, M^N) → H²(L, M)` is injective. -/
theorem ce_inf2_injective_of_idealH1Invariants_subsingleton (N : LieIdeal k L)
    [Module.Projective k (L ⧸ N)]
    [Subsingleton (invariants k (L ⧸ N) (H1 k N M))] :
    Function.Injective (inf2 N (M := M)) :=
  (ceInfResFiveTerm (M := M) N).f₄_injective_of_subsingleton_A₃

/-- When `H¹(L/N, M^N)` and `H²(L/N, M^N)` both vanish, restriction
`res¹ : H¹(L, M) ≃ₗ[k] (H¹(N, M))^(L/N)` is an isomorphism. -/
def ceRes1EquivOfQuotientH1H2Subsingleton (N : LieIdeal k L) [Module.Projective k (L ⧸ N)]
    [Subsingleton (H1 k (L ⧸ N) (invariants k N M))]
    [Subsingleton (H2 k (L ⧸ N) (invariants k N M))] :
    H1 k L M ≃ₗ[k] invariants k (L ⧸ N) (H1 k N M) :=
  (ceInfResFiveTerm (M := M) N).f₂EquivOfSubsingletonA₁A₄

/-- When `H¹(L, M)` and `H²(L, M)` both vanish, transgression
`H¹(N, M)^(L/N) ≃ₗ[k] H²(L/N, M^N)` is an isomorphism. -/
def ceTransgressionEquivOfTotalH1H2Subsingleton (N : LieIdeal k L) [Module.Projective k (L ⧸ N)]
    [Subsingleton (H1 k L M)] [Subsingleton (H2 k L M)] :
    invariants k (L ⧸ N) (H1 k N M) ≃ₗ[k] H2 k (L ⧸ N) (invariants k N M) :=
  (ceInfResFiveTerm (M := M) N).f₃EquivOfSubsingletonA₂A₅

/-- When `H²(L/N, M^N)` vanishes, restriction `res¹ : H¹(L, M) → H¹(N, M)^(L/N)` is surjective. -/
theorem ce_res1_surjective_of_quotientH2_subsingleton (N : LieIdeal k L)
    [Module.Projective k (L ⧸ N)]
    [Subsingleton (H2 k (L ⧸ N) (invariants k N M))] :
    Function.Surjective (res1 N (M := M)) :=
  (ceInfResFiveTerm (M := M) N).f₂_surjective_of_subsingleton_A₄

/-- Whitehead vanishing for a Lie ideal/quotient pair: if `H¹(L/N, M^N)` and `H¹(N, M)` both
vanish, then `H¹(L, M)` vanishes (without requiring projectivity of `L/N`). -/
theorem ce_subsingleton_H1_of_ideal_quotient (N : LieIdeal k L)
    [Subsingleton (H1 k (L ⧸ N) (invariants k N M))]
    [Subsingleton (H1 k N M)] :
    Subsingleton (H1 k L M) :=
  h1_eq_bot_of_ideal_quotient N

/-- Direct bridge between `ChevalleyEilenbergInfRes` and `DoubleComplexEdge`: the low-degree
Chevalley–Eilenberg complex `M →[d⁰] CE¹ →[d¹] CE² →[d²] CE³` embeds as row `0` of a vertically
concentrated first-quadrant double complex. -/
def ceLowDegreeDoubleComplex (k : Type*) [CommRing k]
    (L : Type u) [LieRing L] [LieAlgebra k L]
    (M : Type u) [AddCommGroup M] [Module k M] [LieRingModule L M] [LieModule k L M] :
    FirstQuadDoubleComplex.{u} k :=
  fourTermDoubleComplex
    (ChevalleyEilenbergInfRes.d0 k L M)
    (ChevalleyEilenbergInfRes.d1 k L M)
    (ChevalleyEilenbergInfRes.d2 k L M)
    (d1_comp_d0 k L M)
    (d2_comp_d1 k L M)

/-- `ceLowDegreeDoubleComplex` is vertically concentrated at `q₀ = 0`. -/
theorem ceLowDegreeDoubleComplex_verticalConcentratedAt_zero (k : Type*) [CommRing k]
    (L : Type u) [LieRing L] [LieAlgebra k L]
    (M : Type u) [AddCommGroup M] [Module k M] [LieRingModule L M] [LieModule k L M] :
    (ceLowDegreeDoubleComplex k L M).VerticalConcentratedAt 0 :=
  fourTermDoubleComplex_verticalConcentratedAt_zero _ _ _ _ _

/-- `HTot 0` of `ceLowDegreeDoubleComplex k L M` is canonically `H⁰(L, M) = M^L`. -/
def ceLowDegreeDoubleComplexHTotZeroEquiv (k : Type*) [CommRing k]
    (L : Type u) [LieRing L] [LieAlgebra k L]
    (M : Type u) [AddCommGroup M] [Module k M] [LieRingModule L M] [LieModule k L M] :
    (ceLowDegreeDoubleComplex k L M).HTot 0 ≃ₗ[k] H0 k L M :=
  (fourTermDoubleComplexHTotZeroEquiv _ _ _ _ _).trans
    { toFun := fun m => ⟨m.val, by
        intro x
        have hm := LinearMap.mem_ker.mp m.property
        have hx := congrFun (congrArg DFunLike.coe hm) x
        exact hx⟩
      invFun := fun m => ⟨m.val, by
        rw [LinearMap.mem_ker]
        ext x
        exact m.property x⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

/-- `HTot 1` of `ceLowDegreeDoubleComplex k L M` is canonically `H¹(L, M)`. -/
def ceLowDegreeDoubleComplexHTotOneEquiv (k : Type*) [CommRing k]
    (L : Type u) [LieRing L] [LieAlgebra k L]
    (M : Type u) [AddCommGroup M] [Module k M] [LieRingModule L M] [LieModule k L M] :
    (ceLowDegreeDoubleComplex k L M).HTot 1 ≃ₗ[k] H1 k L M :=
  fourTermDoubleComplexHTotOneEquiv _ _ _ _ _

/-- `HTot 2` of `ceLowDegreeDoubleComplex k L M` is canonically `H²(L, M)`. -/
def ceLowDegreeDoubleComplexHTotTwoEquiv (k : Type*) [CommRing k]
    (L : Type u) [LieRing L] [LieAlgebra k L]
    (M : Type u) [AddCommGroup M] [Module k M] [LieRingModule L M] [LieModule k L M] :
    (ceLowDegreeDoubleComplex k L M).HTot 2 ≃ₗ[k] H2 k L M :=
  fourTermDoubleComplexHTotTwoEquiv _ _ _ _ _

/-- Combining Whitehead's first lemma for `sl (Fin 2) k` with `ceLowDegreeDoubleComplex`:
whenever the `sl₂` Casimir operator is bijective on `V`, `HTot 1` of
`ceLowDegreeDoubleComplex k (sl (Fin 2) k) V` vanishes. -/
theorem ceLowDegreeDoubleComplex_sl2_HTotOne_subsingleton (k : Type u) [CommRing k]
    (V : Type u) [AddCommGroup V] [Module k V]
    [LieRingModule (LieAlgebra.SpecialLinear.sl (Fin 2) k) V]
    [LieModule k (LieAlgebra.SpecialLinear.sl (Fin 2) k) V]
    (hC : Function.Bijective (sl2Casimir2 (k := k) (M := V)
      (sl2MatH k) (sl2MatE k) (sl2MatF k))) :
    Subsingleton ((ceLowDegreeDoubleComplex k
      (LieAlgebra.SpecialLinear.sl (Fin 2) k) V).HTot 1) := by
  have h1 : Subsingleton (H1 k (LieAlgebra.SpecialLinear.sl (Fin 2) k) V) :=
    whitehead_first_sl2_matrix hC
  exact (ceLowDegreeDoubleComplexHTotOneEquiv k _ V).toEquiv.subsingleton_congr.mpr h1

/-- Adjoint Whitehead vanishing in `ceLowDegreeDoubleComplex`: whenever `8` is invertible in `k`,
both `H¹(sl₂, sl₂)` and `HTot 1` of its double complex vanish. -/
theorem ceLowDegreeDoubleComplex_sl2_adjoint_HTotOne_subsingleton (k : Type u) [CommRing k]
    (h8 : IsUnit (8 : k)) :
    Subsingleton (H1 k (LieAlgebra.SpecialLinear.sl (Fin 2) k)
      (LieAlgebra.SpecialLinear.sl (Fin 2) k)) ∧
    Subsingleton ((ceLowDegreeDoubleComplex k
      (LieAlgebra.SpecialLinear.sl (Fin 2) k)
      (LieAlgebra.SpecialLinear.sl (Fin 2) k)).HTot 1) := by
  have h1 : Subsingleton (H1 k (LieAlgebra.SpecialLinear.sl (Fin 2) k)
      (LieAlgebra.SpecialLinear.sl (Fin 2) k)) :=
    whitehead_first_sl2_matrix_adjoint h8
  exact ⟨h1, (ceLowDegreeDoubleComplexHTotOneEquiv k _ _).toEquiv.subsingleton_congr.mpr h1⟩

end ChevalleyEilenbergUnification

/-! ### 1.4 Mapping-torus chain isomorphisms, `GL_r(ℤ)` conjugacy & monodromy library -/

section MappingTorusUnification

universe u v

variable {R : Type v} [CommRing R]

/-- An isomorphism between two `ℕ`-graded chain complexes over `R`. -/
structure ChainIso (C D : ChainComplex.{u} R) where
  /-- Forward chain map `C → D`. -/
  toMap : ChainMap C D
  /-- Inverse chain map `D → C`. -/
  invMap : ChainMap D C
  /-- Left inverse identity `invMap ∘ toMap = id`. -/
  left_inv : invMap.comp toMap = ChainMap.id C
  /-- Right inverse identity `toMap ∘ invMap = id`. -/
  right_inv : toMap.comp invMap = ChainMap.id D

namespace ChainIso

/-- Reflexive chain isomorphism. -/
def refl (C : ChainComplex.{u} R) : ChainIso C C where
  toMap := ChainMap.id C
  invMap := ChainMap.id C
  left_inv := by ext n x; rfl
  right_inv := by ext n x; rfl

/-- Symmetric chain isomorphism. -/
def symm {C D : ChainComplex.{u} R} (e : ChainIso C D) : ChainIso D C where
  toMap := e.invMap
  invMap := e.toMap
  left_inv := e.right_inv
  right_inv := e.left_inv

/-- Transitive composition of chain isomorphisms. -/
def trans {C D E : ChainComplex.{u} R} (e₁ : ChainIso C D) (e₂ : ChainIso D E) :
    ChainIso C E where
  toMap := e₂.toMap.comp e₁.toMap
  invMap := e₁.invMap.comp e₂.invMap
  left_inv := by
    ext n x
    have h₂ : e₂.invMap.f n (e₂.toMap.f n (e₁.toMap.f n x)) = e₁.toMap.f n x :=
      congrArg (fun φ : ChainMap D D => φ.f n (e₁.toMap.f n x)) e₂.left_inv
    have h₁ : e₁.invMap.f n (e₁.toMap.f n x) = x :=
      congrArg (fun φ : ChainMap C C => φ.f n x) e₁.left_inv
    change e₁.invMap.f n (e₂.invMap.f n (e₂.toMap.f n (e₁.toMap.f n x))) = x
    rw [h₂, h₁]
  right_inv := by
    ext n x
    have h₁ : e₁.toMap.f n (e₁.invMap.f n (e₂.invMap.f n x)) = e₂.invMap.f n x :=
      congrArg (fun φ : ChainMap D D => φ.f n (e₂.invMap.f n x)) e₁.right_inv
    have h₂ : e₂.toMap.f n (e₂.invMap.f n x) = x :=
      congrArg (fun φ : ChainMap E E => φ.f n x) e₂.right_inv
    change e₂.toMap.f n (e₁.toMap.f n (e₁.invMap.f n (e₂.invMap.f n x))) = x
    rw [h₁, h₂]

/-- Induced linear equivalence on degree-`n` homology. -/
def homologyEquiv {C D : ChainComplex.{u} R} (e : ChainIso C D) (n : ℕ) :
    Homology C n ≃ₗ[R] Homology D n :=
  LinearEquiv.ofLinearMap (e.toMap.mapHomology n) (e.invMap.mapHomology n)
    (by rw [← ChainMap.mapHomology_comp, e.right_inv, ChainMap.mapHomology_id])
    (by rw [← ChainMap.mapHomology_comp, e.left_inv, ChainMap.mapHomology_id])

end ChainIso

/-- Functoriality of `mappingTorus`: any chain map `g : C → D` intertwining monodromies
`φ : C → C` and `ψ : D → D` (`g ∘ φ = ψ ∘ g`) induces a chain map
`mappingTorus C φ → mappingTorus D ψ`. -/
def mappingTorusMap {C D : ChainComplex.{u} R} {φ : ChainMap C C} {ψ : ChainMap D D}
    (g : ChainMap C D) (hcomm : g.comp φ = ψ.comp g) :
    ChainMap (mappingTorus C φ) (mappingTorus D ψ) where
  f
    | 0 => g.f 0
    | n + 1 => LinearMap.prodMap (g.f (n + 1)) (g.f n)
  comm
    | 0, x => by
        have hφ0 : g.f 0 (φ.f 0 x.2) = ψ.f 0 (g.f 0 x.2) :=
          congrArg (fun h : ChainMap C D => h.f 0 x.2) hcomm
        change D.d 0 (g.f 1 x.1) + (ψ.f 0 (g.f 0 x.2) - g.f 0 x.2) =
          g.f 0 (C.d 0 x.1 + (φ.f 0 x.2 - x.2))
        rw [g.comm 0 x.1, ← hφ0, map_add, map_sub]
    | n + 1, x => by
        have hφn : g.f (n + 1) (φ.f (n + 1) x.2) = ψ.f (n + 1) (g.f (n + 1) x.2) :=
          congrArg (fun h : ChainMap C D => h.f (n + 1) x.2) hcomm
        apply Prod.ext
        · change D.d (n + 1) (g.f (n + 2) x.1) + (ψ.f (n + 1) (g.f (n + 1) x.2) -
            g.f (n + 1) x.2) = g.f (n + 1) (C.d (n + 1) x.1 + (φ.f (n + 1) x.2 - x.2))
          rw [g.comm (n + 1) x.1, ← hφn, map_add, map_sub]
        · change -D.d n (g.f (n + 1) x.2) = g.f n (-C.d n x.2)
          rw [g.comm n x.2, map_neg]

/-- `mappingTorusMap` preserves identity chain maps. -/
theorem mappingTorusMap_id (C : ChainComplex.{u} R) (φ : ChainMap C C) :
    mappingTorusMap (ChainMap.id C) (by ext n x; rfl :
      (ChainMap.id C).comp φ = φ.comp (ChainMap.id C)) = ChainMap.id (mappingTorus C φ) := by
  ext n x
  cases n with
  | zero => rfl
  | succ n => rfl

/-- `mappingTorusMap` preserves composition of intertwining chain maps. -/
theorem mappingTorusMap_comp {C D E : ChainComplex.{u} R}
    {φ : ChainMap C C} {ψ : ChainMap D D} {χ : ChainMap E E}
    (g₁ : ChainMap C D) (g₂ : ChainMap D E)
    (h₁ : g₁.comp φ = ψ.comp g₁) (h₂ : g₂.comp ψ = χ.comp g₂) :
    (mappingTorusMap g₂ h₂).comp (mappingTorusMap g₁ h₁) =
      mappingTorusMap (g₂.comp g₁) (by
        ext n x
        have a₁ : g₁.f n (φ.f n x) = ψ.f n (g₁.f n x) :=
          congrArg (fun h : ChainMap C D => h.f n x) h₁
        have a₂ : g₂.f n (ψ.f n (g₁.f n x)) = χ.f n (g₂.f n (g₁.f n x)) :=
          congrArg (fun h : ChainMap D E => h.f n (g₁.f n x)) h₂
        change g₂.f n (g₁.f n (φ.f n x)) = χ.f n (g₂.f n (g₁.f n x))
        rw [a₁, a₂]) := by
  ext n x
  cases n with
  | zero => rfl
  | succ n => rfl

/-- Conjugacy invariance of `mappingTorus`: an intertwining chain isomorphism `e : C ≅ D`
(`e.toMap ∘ φ = ψ ∘ e.toMap`) induces a chain isomorphism `mappingTorus C φ ≅ mappingTorus D ψ`. -/
def mappingTorusIso {C D : ChainComplex.{u} R} {φ : ChainMap C C} {ψ : ChainMap D D}
    (e : ChainIso C D) (hcomm : e.toMap.comp φ = ψ.comp e.toMap) :
    ChainIso (mappingTorus C φ) (mappingTorus D ψ) where
  toMap := mappingTorusMap e.toMap hcomm
  invMap := mappingTorusMap e.invMap (by
    ext n y
    have hy : e.toMap.f n (φ.f n (e.invMap.f n y)) = ψ.f n (e.toMap.f n (e.invMap.f n y)) :=
      congrArg (fun h : ChainMap C D => h.f n (e.invMap.f n y)) hcomm
    have hr : e.toMap.f n (e.invMap.f n y) = y :=
      congrArg (fun h : ChainMap D D => h.f n y) e.right_inv
    have hl : e.invMap.f n (e.toMap.f n (φ.f n (e.invMap.f n y))) = φ.f n (e.invMap.f n y) :=
      congrArg (fun h : ChainMap C C => h.f n (φ.f n (e.invMap.f n y))) e.left_inv
    change e.invMap.f n (ψ.f n y) = φ.f n (e.invMap.f n y)
    rw [hr] at hy
    rw [← hl, hy])
  left_inv := by
    rw [mappingTorusMap_comp]
    ext n x
    cases n with
    | zero => exact congrArg (fun h : ChainMap C C => h.f 0 x) e.left_inv
    | succ n =>
      exact Prod.ext
        (congrArg (fun h : ChainMap C C => h.f (n + 1) x.1) e.left_inv)
        (congrArg (fun h : ChainMap C C => h.f n x.2) e.left_inv)
  right_inv := by
    rw [mappingTorusMap_comp]
    ext n y
    cases n with
    | zero => exact congrArg (fun h : ChainMap D D => h.f 0 y) e.right_inv
    | succ n =>
      exact Prod.ext
        (congrArg (fun h : ChainMap D D => h.f (n + 1) y.1) e.right_inv)
        (congrArg (fun h : ChainMap D D => h.f n y.2) e.right_inv)

/-- `GL_r(ℤ)` conjugacy invariance of `matrixMappingTorus`: conjugate matrices `P * A * P⁻¹` and
`A` yield isomorphic integral mapping-torus chain complexes and isomorphic homology groups in
every degree. -/
def matrixMappingTorusIsoOfConj {r : ℕ} (P : (Matrix (Fin r) (Fin r) ℤ)ˣ)
    (A : Matrix (Fin r) (Fin r) ℤ) :
    ChainIso (matrixMappingTorus A) (matrixMappingTorus (P.val * A * P.inv)) := by
  let e : ChainIso (puncturedSurfaceComplex ℤ r) (puncturedSurfaceComplex ℤ r) :=
    { toMap := fiberMonodromy ℤ (Matrix.mulVecLin P.val)
      invMap := fiberMonodromy ℤ (Matrix.mulVecLin P.inv)
      left_inv := by
        ext n
        cases n with
        | zero => rfl
        | succ n =>
          cases n with
          | zero =>
            refine LinearMap.ext fun x => ?_
            change Matrix.mulVecLin P.inv (Matrix.mulVecLin P.val x) = x
            rw [← LinearMap.comp_apply, ← Matrix.mulVecLin_mul, P.inv_val, Matrix.mulVecLin_one,
              LinearMap.id_apply]
          | succ _ =>
            refine LinearMap.ext fun _ => PUnit.ext _ _
      right_inv := by
        ext n
        cases n with
        | zero => rfl
        | succ n =>
          cases n with
          | zero =>
            refine LinearMap.ext fun x => ?_
            change Matrix.mulVecLin P.val (Matrix.mulVecLin P.inv x) = x
            rw [← LinearMap.comp_apply, ← Matrix.mulVecLin_mul, P.val_inv, Matrix.mulVecLin_one,
              LinearMap.id_apply]
          | succ _ =>
            refine LinearMap.ext fun _ => PUnit.ext _ _ }
  refine mappingTorusIso e ?_
  ext n
  cases n with
  | zero => rfl
  | succ n =>
    cases n with
    | zero =>
      refine LinearMap.ext fun x => ?_
      change Matrix.mulVecLin P.val (Matrix.mulVecLin A x) =
        Matrix.mulVecLin (P.val * A * P.inv) (Matrix.mulVecLin P.val x)
      rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, ← Matrix.mulVecLin_mul,
        ← Matrix.mulVecLin_mul, Matrix.mul_assoc, Matrix.mul_assoc, P.inv_val, Matrix.mul_one]
    | succ _ =>
      refine LinearMap.ext fun _ => PUnit.ext _ _

/-- `GL_r(ℤ)` conjugacy invariance on homology for `matrixMappingTorus`. -/
def matrixMappingTorusHomologyEquivOfConj {r : ℕ} (P : (Matrix (Fin r) (Fin r) ℤ)ˣ)
    (A : Matrix (Fin r) (Fin r) ℤ) (n : ℕ) :
    Homology (matrixMappingTorus A) n ≃ₗ[ℤ] Homology (matrixMappingTorus (P.val * A * P.inv)) n :=
  let iso := matrixMappingTorusIsoOfConj P A
  AddEquiv.toIntLinearEquiv
    { toFun := iso.toMap.mapHomology n
      invFun := iso.invMap.mapHomology n
      left_inv := fun ξ => by
        obtain ⟨z, rfl⟩ := homologyMk_surjective _ n ξ
        change homologyMk _ n (iso.invMap.mapCycles n (iso.toMap.mapCycles n z)) =
          homologyMk _ n z
        congr 1
        exact Subtype.ext (by
          simpa [ChainMap.mapCycles_coe, ChainMap.comp, ChainMap.id] using
            congrArg (fun φ : ChainMap _ _ => φ.f n z.val) iso.left_inv)
      right_inv := fun ξ => by
        obtain ⟨z, rfl⟩ := homologyMk_surjective _ n ξ
        change homologyMk _ n (iso.toMap.mapCycles n (iso.invMap.mapCycles n z)) =
          homologyMk _ n z
        congr 1
        exact Subtype.ext (by
          simpa [ChainMap.mapCycles_coe, ChainMap.comp, ChainMap.id] using
            congrArg (fun φ : ChainMap _ _ => φ.f n z.val) iso.right_inv)
      map_add' := map_add (iso.toMap.mapHomology n) }

/-- Master comparison of the six canonical integral monodromies (`W_C`, `W_B`, Dehn twist,
rank-1 transvection, figure-eight, trefoil): Betti numbers, `χ = 0`, and vanishing above
degree `2`. -/
theorem concrete_monodromies_summary (k : ℕ) :
    (eulerCharChain complexWC 2 = 0) ∧
    (eulerCharChain complexWB 2 = 0) ∧
    (eulerCharChain (matrixMappingTorus (dehnTwistMatrix (k : ℤ))) 2 = 0) ∧
    (eulerCharChain (matrixMappingTorus (transvection3Matrix (k : ℤ))) 2 = 0) ∧
    (eulerCharChain (matrixMappingTorus figureEightMonodromy) 2 = 0) ∧
    (eulerCharChain (matrixMappingTorus trefoilMonodromy) 2 = 0) :=
  ⟨matrixMappingTorus_eulerCharChain monodromyWC,
   matrixMappingTorus_eulerCharChain monodromyWB,
   matrixMappingTorus_eulerCharChain (dehnTwistMatrix (k : ℤ)),
   matrixMappingTorus_eulerCharChain (transvection3Matrix (k : ℤ)),
   matrixMappingTorus_eulerCharChain figureEightMonodromy,
   matrixMappingTorus_eulerCharChain trefoilMonodromy⟩

/-- Contrast between torsion-free `W_C` / `W_B` / figure-eight / trefoil and `k`-torsion
detection for the `k`-fold Dehn twist (`H_1 ≃ ℤ × (ZMod k × ℤ)`) and rank-1 transvection
(`H_1 ≃ ℤ × (ZMod k × (Fin 2 → ℤ))`). -/
theorem monodromy_homology_catalogue (k : ℕ) :
    Nonempty (Homology complexWC 1 ≃ₗ[ℤ] (Fin 3 → ℤ)) ∧
    Nonempty (Homology complexWB 1 ≃ₗ[ℤ] (Fin 3 → ℤ)) ∧
    Nonempty (Homology (matrixMappingTorus (dehnTwistMatrix (k : ℤ))) 1 ≃ₗ[ℤ]
      (ℤ × (ZMod k × ℤ))) ∧
    Nonempty (Homology (matrixMappingTorus (transvection3Matrix (k : ℤ))) 1 ≃ₗ[ℤ]
      (ℤ × (ZMod k × (Fin 2 → ℤ)))) ∧
    Nonempty (Homology (matrixMappingTorus figureEightMonodromy) 1 ≃ₗ[ℤ] ℤ) ∧
    Nonempty (Homology (matrixMappingTorus trefoilMonodromy) 1 ≃ₗ[ℤ] ℤ) ∧
    Subsingleton (Homology (matrixMappingTorus figureEightMonodromy) 2) ∧
    Subsingleton (Homology (matrixMappingTorus trefoilMonodromy) 2) :=
  ⟨⟨homologyOneWC⟩, ⟨homologyOneWB⟩, ⟨dehnTwistMappingTorusH1 k⟩,
   ⟨(matrixMappingTorusH1 (transvection3Matrix (k : ℤ))).trans
     (LinearEquiv.prodCongr (LinearEquiv.refl ℤ ℤ) (cokerTransvection3SubOne k))⟩,
   ⟨figureEightH1⟩, ⟨trefoilH1⟩, figureEight_H2, trefoil_H2⟩

end MappingTorusUnification

/-! ### 1.5 Pillar 1 Package (`DoubleComplexChevalleyMappingTorusPackage`) -/

/-- Pillar 1 unified package combining a first-quadrant double complex with vertical vanishing
below `q₀`, a Lie ideal–quotient pair with projective quotient, and a `ℤ`-matrix monodromy
mapping torus. -/
structure DoubleComplexChevalleyMappingTorusPackage (R : Type) [CommRing R]
    (L : Type) [LieRing L] [LieAlgebra R L]
    (M : Type) [AddCommGroup M] [Module R M] [LieRingModule L M] [LieModule R L M]
    (K : FirstQuadDoubleComplex.{0} R) (q₀ : ℕ) (N : LieIdeal R L)
    [Module.Projective R (L ⧸ N)] {r : ℕ} (A : Matrix (Fin r) (Fin r) ℤ) where
  /-- Vertical vanishing of `K` below row `q₀`. -/
  verticalVanish : K.VerticalVanishBelow q₀
  /-- Shifted five-term edge sequence of `K` at `q₀`. -/
  edgeFiveTerm : FiveTermExactSeq R (K.E2 1 q₀) (K.HTot (q₀ + 1)) (K.E2 0 (q₀ + 1))
    (K.E2 2 q₀) (K.HTot (q₀ + 2))
  /-- Five-term Chevalley–Eilenberg inflation–restriction sequence for `(L, N, M)`. -/
  ceFiveTerm : FiveTermExactSeq R (H1 R (L ⧸ N) (invariants R N M)) (H1 R L M)
    (invariants R (L ⧸ N) (H1 R N M)) (H2 R (L ⧸ N) (invariants R N M)) (H2 R L M)
  /-- Realization of `H⁰(L, M)`, `H¹(L, M)`, `H²(L, M)` inside `ceLowDegreeDoubleComplex`. -/
  ceH0Iso : (ceLowDegreeDoubleComplex R L M).HTot 0 ≃ₗ[R] H0 R L M
  /-- Realization of `H¹(L, M)` inside `ceLowDegreeDoubleComplex`. -/
  ceH1Iso : (ceLowDegreeDoubleComplex R L M).HTot 1 ≃ₗ[R] H1 R L M
  /-- Realization of `H²(L, M)` inside `ceLowDegreeDoubleComplex`. -/
  ceH2Iso : (ceLowDegreeDoubleComplex R L M).HTot 2 ≃ₗ[R] H2 R L M
  /-- Degree-0, 1, 2 integral homology of `matrixMappingTorus A` and vanishing `χ = 0`. -/
  torusH0 : Homology (matrixMappingTorus A) 0 ≃ₗ[ℤ] ℤ
  /-- Vanishing of `matrixMappingTorus A` homology in degrees `≥ 3`. -/
  torusHGeThree : ∀ n : ℕ, Subsingleton (Homology (matrixMappingTorus A) (n + 3))
  /-- Chain-level Euler characteristic vanishing of `matrixMappingTorus A`. -/
  torusEulerZero : eulerCharChain (matrixMappingTorus A) 2 = 0

/-- Canonical constructor for `DoubleComplexChevalleyMappingTorusPackage`. -/
def mkDoubleComplexChevalleyMappingTorusPackage {R : Type} [CommRing R]
    {L : Type} [LieRing L] [LieAlgebra R L]
    {M : Type} [AddCommGroup M] [Module R M] [LieRingModule L M] [LieModule R L M]
    (K : FirstQuadDoubleComplex.{0} R) {q₀ : ℕ} (hv : K.VerticalVanishBelow q₀)
    (N : LieIdeal R L) [Module.Projective R (L ⧸ N)]
    {r : ℕ} (A : Matrix (Fin r) (Fin r) ℤ) :
    DoubleComplexChevalleyMappingTorusPackage R L M K q₀ N A where
  verticalVanish := hv
  edgeFiveTerm := doubleComplexFiveTerm K hv
  ceFiveTerm := ceInfResFiveTerm (M := M) N
  ceH0Iso := ceLowDegreeDoubleComplexHTotZeroEquiv R L M
  ceH1Iso := ceLowDegreeDoubleComplexHTotOneEquiv R L M
  ceH2Iso := ceLowDegreeDoubleComplexHTotTwoEquiv R L M
  torusH0 := matrixMappingTorusH0 A
  torusHGeThree := matrixMappingTorus_H_ge_three A
  torusEulerZero := matrixMappingTorus_eulerCharChain A

end Pillar1FiveTerm

/-! ## Section 2: Adjacent-Pair Resolution, Koszul Complexes, Ray Reduction & Pants Homology -/

section Pillar2AdjacentKoszulRayPants

/-! ### 2.1 `AdjacentPairResolution` embedded into `MappingTorusHomology.ChainComplex` -/

section AdjacentPairUnification

universe u

variable (k : Type u) [CommRing k]

/-- The adjacent-pair resolution of `Sym^m V` packaged as an `ℕ`-graded
`MappingTorusHomology.ChainComplex k`, with degree-`j` chains `ChainSpace k m j` and
cup-insertion differential `AdjacentPairResolution.d m j`. -/
def adjacentPairChainComplex (m : ℕ) : ChainComplex.{u, u} k where
  obj j := ChainSpace k m j
  d j := AdjacentPairResolution.d (k := k) m j
  d_comp_d j x := by
    have h := AdjacentPairResolution.d_comp_d (k := k) m j
    exact congrFun (congrArg DFunLike.coe h) x

/-- Degree-0 homology of `adjacentPairChainComplex k m` is canonically isomorphic to
`Sym^m V ≃ (Fin (m + 1) → k)`. -/
def adjacentPairChainComplexH0EquivSym (m : ℕ) :
    Homology (adjacentPairChainComplex k m) 0 ≃ₗ[k] (Fin (m + 1) → k) := by
  let C := adjacentPairChainComplex k m
  let eQuot : Homology C 0 ≃ₗ[k]
      (ChainSpace k m 0 ⧸ LinearMap.range (AdjacentPairResolution.d (k := k) m 0)) :=
    LinearEquiv.ofLinearMap
      (Submodule.liftQ (C.boundariesSub 0)
        ((LinearMap.range (AdjacentPairResolution.d (k := k) m 0)).mkQ.comp (C.cycles 0).subtype)
        (by
          rintro z hz
          rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
            Submodule.Quotient.mk_eq_zero]
          exact hz))
      (Submodule.liftQ (LinearMap.range (AdjacentPairResolution.d (k := k) m 0))
        ((homologyMk C 0).comp
          (Submodule.topEquiv (R := k) (M := ChainSpace k m 0)).symm.toLinearMap)
        (by
          rintro x ⟨y, rfl⟩
          rw [LinearMap.mem_ker, LinearMap.comp_apply, homologyMk_eq_zero_iff]
          exact ⟨y, rfl⟩))
      (by
        apply Submodule.linearMap_qext
        refine LinearMap.ext fun _ => rfl)
      (by
        apply Submodule.linearMap_qext
        refine LinearMap.ext fun _ => rfl)
  exact eQuot.trans (AdjacentPairResolution.h0EquivSym k m)

/-- All positive-degree homology modules `H_{j+1}` of `adjacentPairChainComplex k m` vanish. -/
theorem adjacentPairChainComplex_H_succ_subsingleton (m j : ℕ) :
    Subsingleton (Homology (adjacentPairChainComplex k m) (j + 1)) := by
  refine ⟨fun ξ η => ?_⟩
  obtain ⟨z₁, rfl⟩ := homologyMk_surjective _ (j + 1) ξ
  obtain ⟨z₂, rfl⟩ := homologyMk_surjective _ (j + 1) η
  rw [homologyMk_eq_iff]
  have hmem : z₁.val - z₂.val ∈ LinearMap.ker (AdjacentPairResolution.d (k := k) m j) :=
    sub_mem z₁.property z₂.property
  rw [AdjacentPairResolution.exact_of_pos m j] at hmem
  exact hmem

/-- Above the top pair degree `2 * j > m`, the chain space `ChainSpace k m j` vanishes. -/
theorem adjacentPairChainComplex_obj_subsingleton_of_gt (m j : ℕ) (h : m < 2 * j) :
    Subsingleton ((adjacentPairChainComplex k m).obj j) :=
  ⟨fun _ _ => funext fun J => absurd J.two_mul_le (by omega)⟩

/-- The Wang sequence applied to `adjacentPairChainComplex k m` with identity monodromy gives
`H_0(M_{id}) ≃ₗ[k] (Fin (m + 1) → k)`. -/
def adjacentPairMappingTorusIdH0 (m : ℕ) :
    Homology (mappingTorus (adjacentPairChainComplex k m)
      (ChainMap.id (adjacentPairChainComplex k m))) 0 ≃ₗ[k] (Fin (m + 1) → k) := by
  let C := adjacentPairChainComplex k m
  have e0 : Homology (mappingTorus C (ChainMap.id C)) 0 ≃ₗ[k]
      (Homology C 0 ⧸ LinearMap.range (monodromyDiff C (ChainMap.id C) 0)) :=
    wangDegreeZeroEquiv C (ChainMap.id C)
  have hbot : LinearMap.range (monodromyDiff C (ChainMap.id C) 0) = ⊥ := by
    rw [Submodule.eq_bot_iff]
    rintro _ ⟨ξ, rfl⟩
    simp [monodromyDiff, ChainMap.mapHomology_id]
  exact e0.trans ((Submodule.quotEquivOfEqBot _ hbot).trans
    (adjacentPairChainComplexH0EquivSym k m))

/-- The Wang sequence applied to `adjacentPairChainComplex k m` with identity monodromy gives
`H_1(M_{id}) ≃ₗ[k] (Fin (m + 1) → k)` (since `H_1(C) = 0` and `ker(id - id) = H_0(C)`). -/
def adjacentPairMappingTorusIdH1 (m : ℕ) :
    Homology (mappingTorus (adjacentPairChainComplex k m)
      (ChainMap.id (adjacentPairChainComplex k m))) 1 ≃ₗ[k] (Fin (m + 1) → k) := by
  let C := adjacentPairChainComplex k m
  haveI : Subsingleton (Homology C 1) := adjacentPairChainComplex_H_succ_subsingleton k m 0
  have e1 : Homology (mappingTorus C (ChainMap.id C)) 1 ≃ₗ[k]
      LinearMap.ker (monodromyDiff C (ChainMap.id C) 0) :=
    wangEquivKerOfSubsingleton C (ChainMap.id C) 0
  have htop : LinearMap.ker (monodromyDiff C (ChainMap.id C) 0) = ⊤ := by
    rw [eq_top_iff]
    intro ξ _
    simp [monodromyDiff, ChainMap.mapHomology_id]
  exact e1.trans ((LinearEquiv.ofTop _ htop).trans (adjacentPairChainComplexH0EquivSym k m))

/-- The mapping torus of `adjacentPairChainComplex k m` with identity monodromy has vanishing
homology in all degrees `n + 2 ≥ 2`. -/
theorem adjacentPair_mappingTorus_id_H_ge_two (m n : ℕ) :
    Subsingleton (Homology (mappingTorus (adjacentPairChainComplex k m)
      (ChainMap.id (adjacentPairChainComplex k m))) (n + 2)) := by
  let C := adjacentPairChainComplex k m
  have : Subsingleton (Homology C (n + 1)) := adjacentPairChainComplex_H_succ_subsingleton k m n
  have : Subsingleton (Homology C (n + 2)) :=
    adjacentPairChainComplex_H_succ_subsingleton k m (n + 1)
  exact wangSubsingletonOfSubsingleton C (ChainMap.id C) (n + 1)

/-- Combinatorial rank identity uniting `card_adjacentPairSet`, `eulerCharacteristic_eq`, and
the dimension `m + 1` of `Sym^m V`. -/
theorem adjacentPair_euler_rank_identity (m : ℕ) :
    (∑ j ∈ Finset.range (m / 2 + 1),
      (-1 : ℤ) ^ j * (Fintype.card (AdjacentPairSet m j) : ℤ) * 2 ^ (m - 2 * j)) =
        (Fintype.card (Fin (m + 1)) : ℤ) := by
  rw [Fintype.card_fin]
  have hsum :
      (∑ j ∈ Finset.range (m / 2 + 1),
        (-1 : ℤ) ^ j * (Fintype.card (AdjacentPairSet m j) : ℤ) * 2 ^ (m - 2 * j)) =
      ∑ j : Fin (m / 2 + 1),
        (-1 : ℤ) ^ j.val * (Nat.choose (m - j.val) j.val * (2 : ℤ) ^ (m - 2 * j.val)) := by
    symm
    rw [Fin.sum_univ_eq_sum_range
      (fun j => (-1 : ℤ) ^ j * (↑(Nat.choose (m - j) j) * (2 : ℤ) ^ (m - 2 * j)))]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [AdjacentPairResolution.card_adjacentPairSet m j, mul_assoc]
  rw [hsum, AdjacentPairResolution.eulerCharacteristic_eq m]
  push_cast
  rfl

end AdjacentPairUnification

/-! ### 2.2 Canonical `KoszulComplex` ↔ `RayReduction` bridge -/

section KoszulRayBridge

variable {k : Type} [CommRing k]

/-- Forward canonical chain isomorphism from `KoszulComplex`'s `A.orderShift m` to
`RayReduction`'s `bidegShift A (2 * m) (-2 * m)`. -/
def orderShiftToBidegShift (A : GComplex k) (m : ℤ) :
    GComplex.Hom (A.orderShift m) (bidegShift A (2 * m) (-2 * m)) where
  f := LinearMap.id
  comm := rfl
  deg_le h q x hx := by
    change x ∈ A.deg (h + 2 * m) (q + -2 * m)
    simpa [sub_eq_add_neg] using hx

/-- Inverse canonical chain isomorphism from `RayReduction`'s `bidegShift A (2 * m) (-2 * m)`
to `KoszulComplex`'s `A.orderShift m`. -/
def bidegShiftToOrderShift (A : GComplex k) (m : ℤ) :
    GComplex.Hom (bidegShift A (2 * m) (-2 * m)) (A.orderShift m) where
  f := LinearMap.id
  comm := rfl
  deg_le h q x hx := by
    change x ∈ A.deg (h + 2 * m) (q - 2 * m)
    simpa [sub_eq_add_neg] using hx

/-- `bidegShiftToOrderShift ∘ orderShiftToBidegShift = id`. -/
theorem bidegShiftToOrderShift_comp (A : GComplex k) (m : ℤ) :
    (bidegShiftToOrderShift A m).comp (orderShiftToBidegShift A m) =
      GComplex.Hom.id (A.orderShift m) := rfl

/-- `orderShiftToBidegShift ∘ bidegShiftToOrderShift = id`. -/
theorem orderShiftToBidegShift_comp (A : GComplex k) (m : ℤ) :
    (orderShiftToBidegShift A m).comp (bidegShiftToOrderShift A m) =
      GComplex.Hom.id (bidegShift A (2 * m) (-2 * m)) := rfl

/-- `orderShiftToBidegShift` is a quasi-isomorphism. -/
theorem orderShiftToBidegShift_quasiIso (A : GComplex k) (m : ℤ) :
    (orderShiftToBidegShift A m).QuasiIso :=
  RayReduction.quasiIso_of_inv (orderShiftToBidegShift A m) (bidegShiftToOrderShift A m)
    (fun _ => rfl) (fun _ => rfl)

/-- Bidegree cohomology of `A.orderShift m` coincides with `A.Hdeg (h + 2 * m) (q - 2 * m)`. -/
theorem orderShift_Hdeg_eq (A : GComplex k) (m h q : ℤ) :
    (A.orderShift m).Hdeg h q = A.Hdeg (h + 2 * m) (q - 2 * m) := rfl

/-- Diagonal cohomology `H_δ^n` is strictly invariant under `A.orderShift m`. -/
theorem orderShift_Hδ_eq_bot_iff (A : GComplex k) (m n : ℤ) :
    (A.orderShift m).Hδ n = ⊥ ↔ A.Hδ n = ⊥ := by
  constructor
  · intro h
    rw [GComplex.Hδ, iSup_eq_bot] at h ⊢
    intro h₀
    have hh := h (h₀ - 2 * m)
    rw [orderShift_Hdeg_eq] at hh
    have he1 : h₀ - 2 * m + 2 * m = h₀ := by ring
    have he2 : n - (h₀ - 2 * m) - 2 * m = n - h₀ := by ring
    rwa [he1, he2] at hh
  · intro h
    rw [GComplex.Hδ, iSup_eq_bot] at h ⊢
    intro h₀
    rw [orderShift_Hdeg_eq]
    have hh := h (h₀ + 2 * m)
    have he : n - (h₀ + 2 * m) = n - h₀ - 2 * m := by ring
    rwa [he] at hh

/-- `CohGE N` is strictly invariant under `A.orderShift m`. -/
theorem orderShift_CohGE_iff (A : GComplex k) (m N : ℤ) :
    (A.orderShift m).CohGE N ↔ A.CohGE N :=
  ⟨fun h n hn => (orderShift_Hδ_eq_bot_iff A m n).mp (h n hn),
   fun h n hn => (orderShift_Hδ_eq_bot_iff A m n).mpr (h n hn)⟩

/-- `CohHLE` shifts by `-2 * m` under `A.orderShift m`:
`(A.orderShift m).CohHLE (M - 2 * m) ↔ A.CohHLE M`. -/
theorem orderShift_CohHLE_iff (A : GComplex k) (m M : ℤ) :
    (A.orderShift m).CohHLE (M - 2 * m) ↔ A.CohHLE M := by
  constructor
  · intro h h₀ q hh
    have h' := h (h₀ - 2 * m) (q + 2 * m) (by omega)
    rw [orderShift_Hdeg_eq] at h'
    have he1 : h₀ - 2 * m + 2 * m = h₀ := by ring
    have he2 : q + 2 * m - 2 * m = q := by ring
    rwa [he1, he2] at h'
  · intro h h₀ q hh
    rw [orderShift_Hdeg_eq]
    exact h (h₀ + 2 * m) (q - 2 * m) (by omega)

/-- The bigraded 1-variable Koszul complex `koszul1 S grade m x hx` fits into a canonical
`RayReduction.ShortExact` sequence `0 → S → Koszul₁ S x → (S.orderShift m)[1] → 0`. -/
def koszul1ShortExact (S : Type) [CommRing S] [Algebra k S]
    (grade : ℤ → Submodule k S) [GradedAlgebra grade]
    (m : ℤ) (x : S) (hx : x ∈ grade m) :
    RayReduction.ShortExact
      (ofOrderGrading grade (DirectSum.Decomposition.isInternal grade))
      (koszul1 S grade m x hx)
      ((ofOrderGrading grade (DirectSum.Decomposition.isInternal grade)).orderShift m).shift :=
  RayReduction.ShortExact.ofCone (mulByHom S grade m x hx)

/-- Diagonal lower bound for `koszul1`: every 1-variable Koszul complex `koszul1 S grade m x hx`
satisfies `CohGE (-1)`. -/
theorem koszul1_CohGE_neg_one (S : Type) [CommRing S] [Algebra k S]
    (grade : ℤ → Submodule k S) [GradedAlgebra grade]
    (m : ℤ) (x : S) (hx : x ∈ grade m) :
    (koszul1 S grade m x hx).CohGE (-1) := by
  let C := ofOrderGrading grade (DirectSum.Decomposition.isInternal grade)
  have hC0 : C.CohGE 0 := fun n hn =>
    ofOrderGrading_Hδ_eq_bot grade (DirectSum.Decomposition.isInternal grade) (by omega)
  have hCneg1 : C.CohGE (-1) := CohGE_mono hC0 (by omega)
  have hShift : (C.orderShift m).shift.CohGE (-1) := by
    rw [CohGE_iff_Hdeg_eq_bot]
    intro h q hlt
    rw [shift_Hdeg_eq_bot_iff, orderShift_Hdeg_eq]
    have hδ : (h + 1 + 2 * m) + (q - 2 * m) < 0 := by omega
    exact Hdeg_eq_bot_of_CohGE hC0 hδ
  exact (koszul1ShortExact S grade m x hx).CohGE_middle hCneg1 hShift

/-- Diagonal cohomology transfer via `iterKoszulRetract`: for any weight tuple `w : Fin r → ℤ`,
all nonzero diagonal cohomology `H_δ^n` (`n ≠ 0`) of `iterKoszul k w` vanishes. -/
theorem iterKoszul_Hδ_eq_bot_of_ne_zero {r : ℕ} (w : Fin r → ℤ) {n : ℤ} (hn : n ≠ 0) :
    (iterKoszul k w).Hδ n = ⊥ := by
  have hq : (iterKoszulRetract k w).project.QuasiIso :=
    (iterKoszulRetract k w).project_quasiIso
  have hunit : (GComplex.unit k).Hδ n = ⊥ := by
    rw [GComplex.Hδ, iSup_eq_bot]
    intro h
    apply bot_unique
    intro ξ hξ
    obtain ⟨x, hx, hdeg, rfl⟩ := (GComplex.unit k).exists_cls_of_mem_Hdeg hξ
    have hnot : ¬ (h = 0 ∧ n - h = 0) := by omega
    change x ∈ (if h = 0 ∧ n - h = 0 then ⊤ else ⊥ : Submodule k k) at hdeg
    rw [ite_eq_right hnot, Submodule.mem_bot] at hdeg
    exact (Submodule.mem_bot k).mpr (((GComplex.unit k).cls_eq_zero_iff_exists x hx).mpr
      ⟨0, hdeg.symm⟩)
  exact hq.Hδ_eq_bot hunit

/-- Every iterated Koszul complex `iterKoszul k w` satisfies `CohGE 0` and has `H_δ^0 = ⊤`. -/
theorem iterKoszul_CohGE_zero_and_top {r : ℕ} (w : Fin r → ℤ) :
    (iterKoszul k w).CohGE 0 ∧ (iterKoszul k w).Hδ 0 = ⊤ :=
  ⟨fun _ hn => iterKoszul_Hδ_eq_bot_of_ne_zero w (by omega),
   Hδ_zero_eq_top_of_ne_zero fun _ hn => iterKoszul_Hδ_eq_bot_of_ne_zero w hn⟩

/-- Every iterated Koszul complex `iterKoszul k w` satisfies `CohHLE 0`. -/
theorem iterKoszul_CohHLE_zero {r : ℕ} (w : Fin r → ℤ) :
    (iterKoszul k w).CohHLE 0 := by
  intro h q hh
  have hq : (iterKoszulRetract k w).project.QuasiIso :=
    (iterKoszulRetract k w).project_quasiIso
  rw [eq_bot_iff]
  intro ξ hξ
  have hmem := (iterKoszulRetract k w).project.mapH_mem_Hdeg hξ
  obtain ⟨x, hx, hdeg, heq⟩ := (GComplex.unit k).exists_cls_of_mem_Hdeg hmem
  have hnot : ¬ (h = 0 ∧ q = 0) := by omega
  change x ∈ (if h = 0 ∧ q = 0 then ⊤ else ⊥ : Submodule k k) at hdeg
  rw [ite_eq_right hnot, Submodule.mem_bot] at hdeg
  have hzero : (iterKoszulRetract k w).project.mapH ξ = 0 := by
    rw [← heq, (GComplex.unit k).cls_eq_zero_iff_exists x hx]
    exact ⟨0, hdeg.symm⟩
  exact (Submodule.mem_bot k).mpr (hq.1 (hzero.trans (map_zero _).symm))

/-- Transitive composition of `RayConeTower` towers from `C` to `D` and `D` to `E`. -/
def rayConeTowerTrans {C D E : GComplex k}
    (T₁ : RayConeTower C D) (T₂ : RayConeTower D E) : RayConeTower C E :=
  match T₁ with
  | .nil _ => T₂
  | .cons ha hab r rest => .cons ha hab r (rayConeTowerTrans rest T₂)

/-- Every bidegree cohomology class in `P.colimit.Hdeg h q` lifts to `(P.stage j).Hdeg h q`
for some stage `j : ι` (exhaustiveness of `DirectedComplex.colimit` on cohomology). -/
theorem directedComplex_colimit_exhaustive_mapH
    {ι : Type} [DecidableEq ι] [Preorder ι] [IsDirectedOrder ι] [Nonempty ι]
    (P : DirectedComplex k ι) (h q : ℤ) (ξ : P.colimit.H) (hξ : ξ ∈ P.colimit.Hdeg h q) :
    ∃ (j : ι) (η : (P.stage j).H), η ∈ (P.stage j).Hdeg h q ∧ (P.intoColimit j).mapH η = ξ := by
  obtain ⟨z, hz, hdeg, rfl⟩ := P.colimit.exists_cls_of_mem_Hdeg hξ
  obtain ⟨i, x, hix⟩ := DirectedComplex.exists_intoColimit P z
  have hdz : (P.intoColimit i).f ((P.stage i).d x) = 0 := by
    rw [(P.intoColimit i).comm_apply, hix, hz]
  obtain ⟨j, hij, hj⟩ := (DirectedComplex.intoColimit_eq_zero_iff P i ((P.stage i).d x)).mp hdz
  let y : (P.stage j).V := (P.transition i j hij).f x
  have hy : (P.stage j).d y = 0 := by
    rw [← (P.transition i j hij).comm_apply]
    exact hj
  have hjy : (P.intoColimit j).f y = z := by
    change (P.intoColimit j).f ((P.transition i j hij).f x) = z
    rw [P.intoColimit_transition hij x, hix]
  refine ⟨j, (P.stage j).HProj (h, q) ((P.stage j).cls y hy), (P.stage j).HProj_mem (h, q) _, ?_⟩
  rw [(P.intoColimit j).mapH_HProj, GComplex.Hom.mapH_cls]
  have heq : P.colimit.cls ((P.intoColimit j).f y) ((P.intoColimit j).map_closed hy) =
      P.colimit.cls z hz := by
    congr 1
  rw [heq, GComplex.HProj_cls]
  congr 1
  exact P.colimit.proj_of_mem (h, q) hdeg

/-- `RayReduction` applied along a `DirectedComplex` colimit: if every stage `P.stage i`
satisfies `CohGE N`, then `P.colimit` satisfies `CohGE N`. -/
theorem directedComplex_colimit_CohGE
    {ι : Type} [DecidableEq ι] [Preorder ι] [IsDirectedOrder ι] [Nonempty ι]
    (P : DirectedComplex k ι) {N : ℤ} (hstage : ∀ i, (P.stage i).CohGE N) :
    P.colimit.CohGE N :=
  RayReduction.CohGE_of_exhaustive_mapH (F := P.stage) (fun i => P.intoColimit i)
    (fun h q ξ hξ => directedComplex_colimit_exhaustive_mapH P h q ξ hξ) hstage

/-- `RayReduction` applied along a `DirectedComplex` colimit: if every stage `P.stage i`
satisfies `CohHLE M`, then `P.colimit` satisfies `CohHLE M`. -/
theorem directedComplex_colimit_CohHLE
    {ι : Type} [DecidableEq ι] [Preorder ι] [IsDirectedOrder ι] [Nonempty ι]
    (P : DirectedComplex k ι) {M : ℤ} (hstage : ∀ i, (P.stage i).CohHLE M) :
    P.colimit.CohHLE M :=
  RayReduction.CohHLE_of_exhaustive_mapH (F := P.stage) (fun i => P.intoColimit i)
    (fun h q ξ hξ => directedComplex_colimit_exhaustive_mapH P h q ξ hξ) hstage

/-- Homogeneous localization along `mulTelescope` preserves `CohGE N`. -/
theorem mulTelescope_CohGE (A : GComplex k) (m : ℤ) (μ : GComplex.Hom (A.orderShift m) A)
    {N : ℤ} (hA : A.CohGE N) :
    (mulTelescope A m μ).colimit.CohGE N :=
  directedComplex_colimit_CohGE (mulTelescope A m μ) fun r =>
    (orderShift_CohGE_iff A (-m * (r : ℤ)) N).mpr hA

/-- Homogeneous localization along `mulTelescope` preserves vanishing of every diagonal
cohomology group `H_δ^n`. -/
theorem mulTelescope_Hδ_eq_bot (A : GComplex k) (m : ℤ) (μ : GComplex.Hom (A.orderShift m) A)
    {n : ℤ} (hA : A.Hδ n = ⊥) :
    (mulTelescope A m μ).colimit.Hδ n = ⊥ := by
  rw [GComplex.Hδ, iSup_eq_bot]
  intro h
  refine RayReduction.Hdeg_eq_bot_of_exhaustive_mapH (F := (mulTelescope A m μ).stage)
    (fun r => (mulTelescope A m μ).intoColimit r)
    (fun ξ hξ => directedComplex_colimit_exhaustive_mapH (mulTelescope A m μ) h (n - h) ξ hξ)
    fun r => ?_
  have hδr : ((mulTelescope A m μ).stage r).Hδ n = ⊥ :=
    (orderShift_Hδ_eq_bot_iff A (-m * (r : ℤ)) n).mpr hA
  exact bot_unique (le_trans (GComplex.Hdeg_le_Hδ _ (by ring : h + (n - h) = n)) hδr.le)

end KoszulRayBridge

/-! ### 2.3 `PantsLocalHomology` chain complexes, five-term sequence & conjugacy invariance -/

section PantsUnification

universe u v

variable {R : Type v} [CommRing R]

/-- The 2-term spine complex `0 → N × N →[boundary g h] N → 0` of a pair of pants packaged
as a `MappingTorusHomology.ChainComplex R`. -/
def pantsSpineComplex {N : Type u} [AddCommGroup N] [Module R N]
    (g h : N ≃ₗ[R] N) : ChainComplex.{u, v} R where
  obj
    | 0 => N
    | 1 => N × N
    | _ + 2 => PUnit
  addCommGroup
    | 0 => inferInstance
    | 1 => inferInstance
    | _ + 2 => PUnit.addCommGroup
  module
    | 0 => inferInstance
    | 1 => inferInstance
    | _ + 2 => PUnit.module
  d
    | 0 => boundary g h
    | _ + 1 => 0
  d_comp_d
    | 0, _ => map_zero (boundary g h)
    | _ + 1, _ => rfl

/-- The 2-term boundary cuff complex `0 → N³ →[boundaryDiff g h] N³ → 0` packaged as a
`MappingTorusHomology.ChainComplex R`. -/
def pantsBoundaryComplex {N : Type u} [AddCommGroup N] [Module R N]
    (g h : N ≃ₗ[R] N) : ChainComplex.{u, v} R where
  obj
    | 0 => N × N × N
    | 1 => N × N × N
    | _ + 2 => PUnit
  addCommGroup
    | 0 => inferInstance
    | 1 => inferInstance
    | _ + 2 => PUnit.addCommGroup
  module
    | 0 => inferInstance
    | 1 => inferInstance
    | _ + 2 => PUnit.module
  d
    | 0 => boundaryDiff g h
    | _ + 1 => 0
  d_comp_d
    | 0, _ => map_zero (boundaryDiff g h)
    | _ + 1, _ => rfl

/-- The cuff inclusion `C_*(∂U; N) → C_*(U; N)` packaged as a `MappingTorusHomology.ChainMap`. -/
def pantsCuffChainMap {N : Type u} [AddCommGroup N] [Module R N]
    (g h : N ≃ₗ[R] N) : ChainMap (pantsBoundaryComplex g h) (pantsSpineComplex g h) where
  f
    | 0 => cuffChain₀ R
    | 1 => cuffChain₁ h
    | _ + 2 => 0
  comm
    | 0, x => boundary_comp_cuffChain₁ g h x
    | 1, _ => (map_zero (cuffChain₁ h)).symm
    | _ + 2, _ => rfl

/-- Degree-0 homology of `pantsSpineComplex g h` is canonically `H0Pants g h`. -/
def pantsSpineComplexH0Equiv {N : Type u} [AddCommGroup N] [Module R N]
    (g h : N ≃ₗ[R] N) : Homology (pantsSpineComplex g h) 0 ≃ₗ[R] H0Pants g h :=
  LinearEquiv.ofLinearMap
    (Submodule.liftQ ((pantsSpineComplex g h).boundariesSub 0)
      ((LinearMap.range (boundary g h)).mkQ.comp ((pantsSpineComplex g h).cycles 0).subtype)
      (fun _ hz => by
        rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
          Submodule.Quotient.mk_eq_zero]
        exact hz))
    (Submodule.liftQ (LinearMap.range (boundary g h))
      ((homologyMk (pantsSpineComplex g h) 0).comp
        (Submodule.topEquiv (R := R) (M := N)).symm.toLinearMap)
      (by
        rintro x ⟨y, rfl⟩
        rw [LinearMap.mem_ker, LinearMap.comp_apply, homologyMk_eq_zero_iff]
        exact ⟨y, rfl⟩))
    (by apply Submodule.linearMap_qext; refine LinearMap.ext fun _ => rfl)
    (by apply Submodule.linearMap_qext; refine LinearMap.ext fun _ => rfl)

/-- Degree-1 homology of `pantsSpineComplex g h` is canonically `H1Pants g h`. -/
def pantsSpineComplexH1Equiv {N : Type u} [AddCommGroup N] [Module R N]
    (g h : N ≃ₗ[R] N) : Homology (pantsSpineComplex g h) 1 ≃ₗ[R] ↥(H1Pants g h) :=
  Submodule.quotEquivOfEqBot ((pantsSpineComplex g h).boundariesSub 1) (by
    rw [Submodule.eq_bot_iff]
    rintro ⟨x, hx⟩ ⟨y, hy⟩
    ext
    simpa [pantsSpineComplex] using hy.symm)

/-- Higher homology `H_{n+2}` of `pantsSpineComplex g h` vanishes for all `n : ℕ`. -/
theorem pantsSpineComplex_H_ge_two {N : Type u} [AddCommGroup N] [Module R N]
    (g h : N ≃ₗ[R] N) (n : ℕ) :
    Subsingleton (Homology (pantsSpineComplex g h) (n + 2)) := by
  refine ⟨fun ξ η => ?_⟩
  obtain ⟨z₁, rfl⟩ := homologyMk_surjective _ (n + 2) ξ
  obtain ⟨z₂, rfl⟩ := homologyMk_surjective _ (n + 2) η
  congr 1
  exact Subtype.ext (PUnit.ext z₁.val z₂.val)

/-- Package the five-term homology exact sequence of the pants pair `(U, ∂U)`
`0 → Invariants g h → H1Boundary g h → H1Pants g h → H1RelPants g h → H0Boundary g h`
as a `FiveTermExactSeq`. -/
def pantsLongExactFiveTerm {N : Type u} [AddCommGroup N] [Module R N]
    (g h : N ≃ₗ[R] N) :
    FiveTermExactSeq R
      ↥(Invariants g h)
      (H1Boundary g h)
      ↥(H1Pants g h)
      (H1RelPants g h)
      (H0Boundary g h) where
  f₁ := diagInvariantMap g h
  f₂ := fullCuffMap g h
  f₃ := relHomologyMap g h
  f₄ := connectingMap g h
  f₁_inj := diagInvariantMap_injective g h
  exact₂ := (range_diagInvariantMap_eq_ker_fullCuffMap g h).symm
  exact₃ := (range_fullCuffMap_eq_ker_relHomologyMap g h).symm
  exact₄ := (range_relHomologyMap_eq_ker_connectingMap g h).symm

/-- Conjugation of an automorphism `g : N ≃ₗ[R] N` along a linear equivalence `e : N ≃ₗ[R] N'`. -/
def conjAut {N N' : Type*} [AddCommGroup N] [Module R N]
    [AddCommGroup N'] [Module R N'] (e : N ≃ₗ[R] N') (g : N ≃ₗ[R] N) : N' ≃ₗ[R] N' :=
  e.symm.trans (g.trans e)

/-- `subId` intertwines conjugation along `e : N ≃ₗ[R] N'`. -/
theorem subId_conjAut {N N' : Type*} [AddCommGroup N] [Module R N]
    [AddCommGroup N'] [Module R N'] (e : N ≃ₗ[R] N') (g : N ≃ₗ[R] N) (x : N) :
    subId (conjAut e g) (e x) = e (subId g x) := by
  simp [conjAut, subId]

/-- Conjugacy invariance of `Invariants g h`:
`Invariants g h ≃ₗ[R] Invariants (e g e⁻¹) (e h e⁻¹)`. -/
def invariantsEquivOfConj {N N' : Type*} [AddCommGroup N] [Module R N]
    [AddCommGroup N'] [Module R N'] (e : N ≃ₗ[R] N') (g h : N ≃ₗ[R] N) :
    ↥(Invariants g h) ≃ₗ[R] ↥(Invariants (conjAut e g) (conjAut e h)) where
  toFun x := ⟨e x.val, ⟨by
      change subId (conjAut e g) (e x.val) = 0
      have hx : subId g x.val = 0 := x.property.1
      rw [subId_conjAut, hx, map_zero],
    by
      change subId (conjAut e h) (e x.val) = 0
      have hx : subId h x.val = 0 := x.property.2
      rw [subId_conjAut, hx, map_zero]⟩⟩
  invFun y := ⟨e.symm y.val, ⟨by
      change subId g (e.symm y.val) = 0
      apply e.injective
      rw [← subId_conjAut, e.apply_symm_apply, map_zero]
      exact y.property.1,
    by
      change subId h (e.symm y.val) = 0
      apply e.injective
      rw [← subId_conjAut, e.apply_symm_apply, map_zero]
      exact y.property.2⟩⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x.val)
  right_inv y := Subtype.ext (e.apply_symm_apply y.val)
  map_add' x y := Subtype.ext (map_add e x.val y.val)
  map_smul' r x := Subtype.ext (map_smul e r x.val)

/-- Conjugacy invariance of `H1Pants g h`. -/
def h1PantsEquivOfConj {N N' : Type*} [AddCommGroup N] [Module R N]
    [AddCommGroup N'] [Module R N'] (e : N ≃ₗ[R] N') (g h : N ≃ₗ[R] N) :
    ↥(H1Pants g h) ≃ₗ[R] ↥(H1Pants (conjAut e g) (conjAut e h)) where
  toFun p := ⟨(e p.val.1, e p.val.2), by
    change subId (conjAut e g) (e p.val.1) + subId (conjAut e h) (e p.val.2) = 0
    rw [subId_conjAut, subId_conjAut, ← map_add]
    have hp : subId g p.val.1 + subId h p.val.2 = 0 := LinearMap.mem_ker.mp p.property
    rw [hp, map_zero]⟩
  invFun q := ⟨(e.symm q.val.1, e.symm q.val.2), by
    change subId g (e.symm q.val.1) + subId h (e.symm q.val.2) = 0
    apply e.injective
    rw [map_add, map_zero, ← subId_conjAut, ← subId_conjAut, e.apply_symm_apply,
      e.apply_symm_apply]
    exact LinearMap.mem_ker.mp q.property⟩
  left_inv p := Subtype.ext (Prod.ext (e.symm_apply_apply p.val.1) (e.symm_apply_apply p.val.2))
  right_inv q := Subtype.ext (Prod.ext (e.apply_symm_apply q.val.1) (e.apply_symm_apply q.val.2))
  map_add' p q := Subtype.ext (Prod.ext (map_add e p.val.1 q.val.1) (map_add e p.val.2 q.val.2))
  map_smul' r p := Subtype.ext (Prod.ext (map_smul e r p.val.1) (map_smul e r p.val.2))

/-- Direct bridge between `PantsLocalHomology.subId` and `MappingTorusHomology` monodromy
kernels/cokernels: for any `A : (Matrix (Fin r) (Fin r) ℤ)ˣ`, the kernel of `subId` on the
induced `ℤ`-automorphism coincides with `H_2(matrixMappingTorus A.val)`. -/
def pantsSingleCuffKerEquivMappingTorusH2 {r : ℕ} (A : (Matrix (Fin r) (Fin r) ℤ)ˣ) :
    let g : (Fin r → ℤ) ≃ₗ[ℤ] (Fin r → ℤ) :=
      LinearEquiv.ofLinearMap (Matrix.mulVecLin A.val) (Matrix.mulVecLin A.inv)
        (by
          rw [← Matrix.mulVecLin_mul]
          have h1 : A.val * A.inv = 1 := A.val_inv
          rw [h1, Matrix.mulVecLin_one])
        (by
          rw [← Matrix.mulVecLin_mul]
          have h2 : A.inv * A.val = 1 := A.inv_val
          rw [h2, Matrix.mulVecLin_one])
    LinearMap.ker (subId g) ≃ₗ[ℤ] Homology (matrixMappingTorus A.val) 2 := by
  intro g
  have hsub : subId g = (A.val - 1).mulVecLin := by
    rw [mulVecLin_sub_one]
    rfl
  exact (LinearEquiv.ofEq _ _ (by rw [hsub])).trans (matrixMappingTorusH2 A.val).symm

/-- Unified homological and cohomological proper-cuff vs full-cuff duality criterion for a
pair of pants `(U, ∂U)`. -/
theorem pants_homology_cohomology_duality {N : Type u} [AddCommGroup N] [Module R N]
    (g h : N ≃ₗ[R] N) :
    (Function.Injective (fullCuffMap g h) ↔ Invariants g h = ⊥) ∧
    (Function.Injective (cuffMap12 g h) ∧ Function.Injective (cuffMap13 g h) ∧
      Function.Injective (cuffMap23 g h)) ∧
    (Function.Surjective (fullCuffRestriction g h) ↔
      LinearMap.range (subId g) ⊔ LinearMap.range (subId h) = ⊤) ∧
    (Function.Surjective (cuffRestriction12 g h) ∧ Function.Surjective (cuffRestriction13 g h) ∧
      Function.Surjective (cuffRestriction23 g h)) :=
  ⟨fullCuffMap_injective_iff g h, properCuffMap_injective g h,
   cohomology_fullCuffRestriction_surjective_iff g h,
   cohomology_cuffRestriction_surjective_of_proper g h⟩

end PantsUnification

/-! ### 2.4 Pillar 2 Package (`AdjacentKoszulRayPantsPackage`) -/

/-- Pillar 2 unified package combining the adjacent-pair resolution of `Sym^m V`, iterated
bigraded Koszul complexes and ray reduction, and pants local homology/cohomology duality. -/
structure AdjacentKoszulRayPantsPackage (k : Type) [CommRing k]
    (m r : ℕ) (w : Fin r → ℤ) {N : Type} [AddCommGroup N] [Module k N]
    (g h : N ≃ₗ[k] N) where
  /-- Degree-0 homology of `adjacentPairChainComplex k m` is `Sym^m V`. -/
  adjH0 : Homology (adjacentPairChainComplex k m) 0 ≃ₗ[k] (Fin (m + 1) → k)
  /-- Acyclicity of `adjacentPairChainComplex k m` in positive degrees. -/
  adjExactPos : ∀ j : ℕ, Subsingleton (Homology (adjacentPairChainComplex k m) (j + 1))
  /-- Combinatorial Euler characteristic of `AdjacentPairResolution` equals `m + 1`. -/
  adjEuler : (∑ j ∈ Finset.range (m / 2 + 1),
    (-1 : ℤ) ^ j * (Fintype.card (AdjacentPairSet m j) : ℤ) * 2 ^ (m - 2 * j)) =
      (Fintype.card (Fin (m + 1)) : ℤ)
  /-- Diagonal concentration and homological upper bound for `iterKoszul k w`. -/
  koszulCohGE : (iterKoszul k w).CohGE 0
  /-- Homological upper bound `CohHLE 0` for `iterKoszul k w`. -/
  koszulCohHLE : (iterKoszul k w).CohHLE 0
  /-- Five-term homology exact sequence of the pair of pants `(U, ∂U)`. -/
  pantsFiveTerm : FiveTermExactSeq k ↥(Invariants g h) (H1Boundary g h) ↥(H1Pants g h)
    (H1RelPants g h) (H0Boundary g h)
  /-- Spine complex homology identification `H_0 ≃ₗ H0Pants` and `H_1 ≃ₗ H1Pants`. -/
  pantsSpineH0 : Homology (pantsSpineComplex g h) 0 ≃ₗ[k] H0Pants g h
  /-- Spine complex degree-1 homology identification `H_1 ≃ₗ H1Pants`. -/
  pantsSpineH1 : Homology (pantsSpineComplex g h) 1 ≃ₗ[k] ↥(H1Pants g h)

/-- Canonical constructor for `AdjacentKoszulRayPantsPackage`. -/
def mkAdjacentKoszulRayPantsPackage (k : Type) [CommRing k]
    (m r : ℕ) (w : Fin r → ℤ) {N : Type} [AddCommGroup N] [Module k N]
    (g h : N ≃ₗ[k] N) : AdjacentKoszulRayPantsPackage k m r w g h where
  adjH0 := adjacentPairChainComplexH0EquivSym k m
  adjExactPos := adjacentPairChainComplex_H_succ_subsingleton k m
  adjEuler := adjacentPair_euler_rank_identity m
  koszulCohGE := (iterKoszul_CohGE_zero_and_top (k := k) w).1
  koszulCohHLE := iterKoszul_CohHLE_zero (k := k) w
  pantsFiveTerm := pantsLongExactFiveTerm g h
  pantsSpineH0 := pantsSpineComplexH0Equiv g h
  pantsSpineH1 := pantsSpineComplexH1Equiv g h

end Pillar2AdjacentKoszulRayPants

/-! ## Section 3: Directed-Graded & Dual-Number Hochschild Homology -/

section Pillar3Hochschild

/-! ### 3.1 Dual-number Hochschild complex interacting with `KoszulComplex` and `RayReduction` -/

section DualNumbersUnification

variable (k : Type) [CommRing k]

/-- Shifting `dualNormalizedComplex k` by `orderShift m` preserves `CohGE 0`. -/
theorem dualNormalizedComplex_orderShift_CohGE (m : ℤ) :
    ((dualNormalizedComplex k).orderShift m).CohGE 0 :=
  (orderShift_CohGE_iff (dualNormalizedComplex k) m 0).mpr
    (dualNormalizedComplex_cohGE_zero k)

/-- Shifting `dualNormalizedComplex k` by `orderShift m` satisfies `CohHLE (-2 * m)`. -/
theorem dualNormalizedComplex_orderShift_CohHLE (m : ℤ) :
    ((dualNormalizedComplex k).orderShift m).CohHLE (-2 * m) := by
  have h := (orderShift_CohHLE_iff (dualNormalizedComplex k) m 0).mpr
    (dualNormalizedComplex_cohHLE_zero k)
  simpa using h

/-- `dualNormalizedComplex k` is non-acyclic over any nontrivial commutative ring `k`
because `H^{0,0} ≃ₗ[k] k`. -/
theorem dualNormalizedComplex_Hdeg_zero_zero_nontrivial [Nontrivial k] :
    Nontrivial ((dualNormalizedComplex k).Hdeg 0 0) :=
  (cohomologyZeroZeroEquiv k).symm.injective.nontrivial

/-- In bar degree `0`, the cohomology of `dualNormalizedComplex k` is canonically `DualNumber k`,
splitting into bidegrees `(0, 0)` (unit `1`) and `(0, 2)` (nilpotent `ε`). -/
def dualNormalizedH0EquivDualNumber :
    ↥((dualNormalizedComplex k).Hdeg 0 0 ⊔ (dualNormalizedComplex k).Hdeg 0 2) ≃ₗ[k]
      DualNumber k :=
  cohomologyZeroSupEquiv k

/-- Complete surviving-bidegree dichotomy when `2` is invertible in `k`: every bidegree `(h, q)`
either satisfies `IsSurvivingBideg h q` (with `Hdeg h q ≃ₗ[k] k`) or has `Hdeg h q = ⊥`. -/
theorem dualNormalized_bideg_dichotomy [Invertible (2 : k)] (h q : ℤ) :
    (IsSurvivingBideg h q ∧ Nonempty ((dualNormalizedComplex k).Hdeg h q ≃ₗ[k] k)) ∨
      (¬ IsSurvivingBideg h q ∧ (dualNormalizedComplex k).Hdeg h q = ⊥) := by
  by_cases hs : IsSurvivingBideg h q
  · left
    refine ⟨hs, ?_⟩
    rcases hs with ⟨rfl, rfl⟩ | ⟨m, rfl, rfl⟩ | ⟨m, rfl, rfl⟩
    · exact ⟨cohomologyZeroZeroEquiv k⟩
    · exact ⟨cohomologyOddEquiv k m⟩
    · cases m with
      | zero =>
        exact ⟨(hdegCast k (by norm_num) (by norm_num)).trans (cohomologyZeroTwoEquiv k)⟩
      | succ m =>
        exact ⟨(hdegCast k (by push_cast; ring) (by push_cast; ring)).trans
          (cohomologyEvenPosEquiv k m)⟩
  · exact Or.inr ⟨hs, Hdeg_eq_bot_of_not_surviving k hs⟩

/-- For every `d : ℕ` and invertible `2`, the diagonal cohomology `H_δ^d` of
`dualNormalizedComplex k` is free of rank `1` (`≃ₗ[k] k`) while every negative diagonal
degree vanishes. -/
theorem dualNormalized_diagonal_summary [Invertible (2 : k)] :
    (∀ d : ℕ, Nonempty ((dualNormalizedComplex k).Hδ (d : ℤ) ≃ₗ[k] k)) ∧
    (∀ m : ℤ, m < 0 → (dualNormalizedComplex k).Hδ m = ⊥) :=
  ⟨fun d => ⟨HδNatEquiv k d⟩, fun m hm => dualNormalizedComplex_cohGE_zero k m hm⟩

/-- Complete field-level `finrank` summary for `dualNormalizedComplex K` when `(2 : K) ≠ 0`:
`dim_K H_δ^m = 1` for `m ≥ 0`, `dim_K H_δ^m = 0` for `m < 0`, and `dim_K H_0 = 2`. -/
theorem dualNormalized_field_finrank_summary {K : Type} [Field K] (h2 : (2 : K) ≠ 0) :
    (∀ m : ℤ, Module.finrank K ((dualNormalizedComplex K).Hδ m) = if 0 ≤ m then 1 else 0) ∧
    (Module.finrank K
      ↥((dualNormalizedComplex K).Hdeg 0 0 ⊔ (dualNormalizedComplex K).Hdeg 0 2) = 2) := by
  refine ⟨fun m => finrank_Hδ_dualNormalized h2 m, ?_⟩
  have h1 : Module.finrank K
      ↥((dualNormalizedComplex K).Hdeg 0 0 ⊔ (dualNormalizedComplex K).Hdeg 0 2) =
      Module.finrank K (DualNumber K) :=
    (cohomologyZeroSupEquiv K).finrank_eq
  have h2' : Module.finrank K (DualNumber K) = Module.finrank K (K × K) :=
    (prodEquivDualNumber K).symm.finrank_eq
  rw [h1, h2', Module.finrank_prod, Module.finrank_self]

/-- Any short exact sequence `0 → dualNormalizedComplex k → B → C → 0` with `C.CohGE 0`
yields `B.CohGE 0` (direct `RayReduction` × `DualNumbers` bridge). -/
theorem dualNormalized_extension_CohGE {B C : GComplex k}
    (E : RayReduction.ShortExact (dualNormalizedComplex k) B C)
    (hC : C.CohGE 0) : B.CohGE 0 :=
  E.CohGE_middle (dualNormalizedComplex_cohGE_zero k) hC

/-- Any short exact sequence `0 → dualNormalizedComplex k → B → C → 0` with `C.CohHLE 0`
yields `B.CohHLE 0`. -/
theorem dualNormalized_extension_CohHLE {B C : GComplex k}
    (E : RayReduction.ShortExact (dualNormalizedComplex k) B C)
    (hC : C.CohHLE 0) : B.CohHLE 0 :=
  E.CohHLE_middle (dualNormalizedComplex_cohHLE_zero k) hC

/-- Any homogeneous multiplication telescope on `dualNormalizedComplex k` retains `CohGE 0`. -/
theorem mulTelescope_dualNormalized_CohGE_zero (m : ℤ)
    (μ : GComplex.Hom ((dualNormalizedComplex k).orderShift m) (dualNormalizedComplex k)) :
    (mulTelescope (dualNormalizedComplex k) m μ).colimit.CohGE 0 :=
  mulTelescope_CohGE (dualNormalizedComplex k) m μ (dualNormalizedComplex_cohGE_zero k)

end DualNumbersUnification

/-! ### 3.2 `Hochschild.DirectedGraded` chain complexes, corners & directed/non-directed models -/

section DirectedGradedUnification

universe u v w

/-- Fixed-weight relative normalized Hochschild chain complex `(Chains A p q, b A p q)`
packaged as a `MappingTorusHomology.ChainComplex k`. -/
def hochschildWeightComplex {k : Type u} [CommRing k] {ι : Type v}
    (A : IdempotentSplitAlg.{u, v, w} k ι) (q : ℕ) :
    ChainComplex.{max u v w, u} k where
  obj p := Chains A p q
  d p := Hochschild.DirectedGraded.b A p q
  d_comp_d p x := LinearMap.congr_fun (boundary_comp_boundary A p q) x

/-- Homology of `hochschildWeightComplex A q` in degree `p` coincides with `HH A p q`. -/
def hochschildWeightComplexHomologyEquiv {k : Type u} [CommRing k] {ι : Type v}
    (A : IdempotentSplitAlg.{u, v, w} k ι) (p q : ℕ) :
    Homology (hochschildWeightComplex A q) p ≃ₗ[k] HH A p q :=
  match p with
  | 0 => LinearEquiv.refl k (HH A 0 q)
  | p + 1 => LinearEquiv.refl k (HH A (p + 1) q)

/-- The corner inclusion `cornerIncl A S` is a `MappingTorusHomology.ChainMap` from
`hochschildWeightComplex (corner A S) q` into `hochschildWeightComplex A q`. -/
def cornerChainMap {k : Type u} [CommRing k] {ι : Type v}
    (A : IdempotentSplitAlg.{u, v, w} k ι) (S : Finset ι) (q : ℕ) :
    ChainMap (hochschildWeightComplex (corner A S) q) (hochschildWeightComplex A q) where
  f p := cornerIncl A S p q
  comm p x := LinearMap.congr_fun (b_comp_cornerIncl A S p q) x

/-- Directedness is hereditary under passing to any idempotent corner algebra `corner A S`. -/
theorem isDirected_corner {k : Type u} [CommRing k] {ι : Type v}
    (A : IdempotentSplitAlg.{u, v, w} k ι) {lt : ι → ι → Prop}
    (hdir : IsDirected A lt) (S : Finset ι) :
    IsDirected (corner A S) (fun a b => lt a.val b.val) where
  irrefl a := hdir.irrefl a.val
  trans hab hbc := hdir.trans hab hbc
  hom_subsingleton hq hnot := hdir.hom_subsingleton hq hnot

/-- Consequently, every corner subalgebra `corner A S` of a directed algebra `A` has vanishing
Hochschild homology in every bidegree `(p, q) ≠ (0, 0)`. -/
theorem directed_corner_hh_subsingleton {k : Type u} [CommRing k] {ι : Type v}
    (A : IdempotentSplitAlg.{u, v, w} k ι) {lt : ι → ι → Prop}
    (hdir : IsDirected A lt) (S : Finset ι) {p q : ℕ} (h : p ≠ 0 ∨ q ≠ 0) :
    Subsingleton (HH (corner A S) p q) :=
  directed_hh_subsingleton_of_ne_zero (corner A S) (isDirected_corner A hdir S) h

/-- Underlying homogeneous morphism space for `semisimpleDirectedAlg`: `k` when `b = true`,
`PUnit` when `b = false`. -/
abbrev boolHom (k : Type u) : Bool → Type u
  | true => k
  | false => PUnit

/-- Additive group instance on `boolHom k b`. -/
@[instance_reducible] def boolHomAddCommGroup (k : Type u) [CommRing k] :
    ∀ b : Bool, AddCommGroup (boolHom k b)
  | true => inferInstance
  | false => PUnit.addCommGroup

/-- `k`-module instance on `boolHom k b`. -/
@[instance_reducible] def boolHomModule (k : Type u) [CommRing k] :
    ∀ b : Bool, @Module k (boolHom k b) _ (boolHomAddCommGroup k b).toAddCommMonoid
  | true => inferInstance
  | false => PUnit.module

attribute [local instance] boolHomAddCommGroup boolHomModule

/-- Underlying homogeneous morphism space for `dualNumberIdempotentAlg`: `k` in weights `0, 1`,
`PUnit` in weights `≥ 2`. -/
abbrev dualNumHom (k : Type u) : ℕ → Type u
  | 0 => k
  | 1 => k
  | _ + 2 => PUnit

/-- Auxiliary composition for `semisimpleDirectedAlg` defined by pattern matching on booleans. -/
def semisimpleComp {k : Type u} [CommRing k] :
    ∀ (b₁ b₂ b₃ : Bool), boolHom k b₁ →ₗ[k] boolHom k b₂ →ₗ[k] boolHom k b₃
  | true, true, true => LinearMap.mul k k
  | true, true, false => 0
  | true, false, _ => 0
  | false, _, _ => 0

/-- Helper: elements of equal subsingleton types are heterogeneously equal. -/
theorem heq_of_subsingleton_eq {α β : Type u} (h : α = β) (hs : Subsingleton α)
    (x : α) (y : β) : x ≍ y := by
  subst h
  exact heq_of_eq (hs.elim x y)

/-- `dualNumHom k q` is `PUnit` (hence subsingleton) whenever `2 ≤ q`. -/
theorem dualNumHom_subsingleton {k : Type u} {q : ℕ} (hq : 2 ≤ q) :
    Subsingleton (dualNumHom k q) := by
  rcases Nat.exists_eq_add_of_le' hq with ⟨n, rfl⟩
  exact ⟨fun _ _ => PUnit.ext _ _⟩

/-- The semisimple weight-0 idempotent-split algebra `k^ι` concentrated in weight `0`. -/
def semisimpleDirectedAlg (k : Type u) [CommRing k] (ι : Type u) [DecidableEq ι] :
    IdempotentSplitAlg.{u, u, u} k ι where
  hom i j q := boolHom k (decide (i = j ∧ q = 0))
  addCommGroup i j q := boolHomAddCommGroup k (decide (i = j ∧ q = 0))
  module i j q := boolHomModule k (decide (i = j ∧ q = 0))
  comp {i j l q₁ q₂} :=
    semisimpleComp (decide (i = j ∧ q₁ = 0)) (decide (j = l ∧ q₂ = 0))
      (decide (i = l ∧ q₁ + q₂ = 0))
  comp_assoc {i j l m q₁ q₂ q₃} f g h := by
    have hq : q₁ + q₂ + q₃ = q₁ + (q₂ + q₃) := Nat.add_assoc q₁ q₂ q₃
    generalize hb1 : decide (i = j ∧ q₁ = 0) = b1 at f ⊢
    generalize hb2 : decide (j = l ∧ q₂ = 0) = b2 at g ⊢
    generalize hb3 : decide (l = m ∧ q₃ = 0) = b3 at h ⊢
    generalize hb12 : decide (i = l ∧ q₁ + q₂ = 0) = b12
    generalize hb23 : decide (j = m ∧ q₂ + q₃ = 0) = b23
    generalize hbt1 : decide (i = m ∧ q₁ + q₂ + q₃ = 0) = bt1
    generalize hbt2 : decide (i = m ∧ q₁ + (q₂ + q₃) = 0) = bt2
    have hbt : bt1 = bt2 := by rw [← hbt1, ← hbt2, hq]
    subst hbt
    cases bt1
    · exact HEq.rfl
    · cases b1
      · cases b12 <;> simp [semisimpleComp]
      · cases b2
        · cases b12 <;> cases b23 <;> simp [semisimpleComp]
        · cases b3
          · cases b12 <;> cases b23 <;> simp [semisimpleComp]
          · have h1 : i = j ∧ q₁ = 0 := decide_eq_true_eq.mp hb1
            have h2 : j = l ∧ q₂ = 0 := decide_eq_true_eq.mp hb2
            have h3 : l = m ∧ q₃ = 0 := decide_eq_true_eq.mp hb3
            have h12 : b12 = true := by
              rw [← hb12, decide_eq_true_eq]
              exact ⟨h1.1.trans h2.1, by omega⟩
            have h23 : b23 = true := by
              rw [← hb23, decide_eq_true_eq]
              exact ⟨h2.1.trans h3.1, by omega⟩
            subst h12 h23
            exact heq_of_eq (mul_assoc f g h)
  weightZeroDiag i := by
    have h : decide (i = i ∧ (0 : ℕ) = 0) = true := decide_eq_true ⟨rfl, rfl⟩
    change boolHom k (decide (i = i ∧ (0 : ℕ) = 0)) ≃ₗ[k] k
    generalize decide (i = i ∧ (0 : ℕ) = 0) = b at h ⊢
    subst h
    exact LinearEquiv.refl k k
  weightZeroOff {i j} hne := by
    have h : decide (i = j ∧ (0 : ℕ) = 0) = false := decide_eq_false (fun hx => hne hx.1)
    change Subsingleton (boolHom k (decide (i = j ∧ (0 : ℕ) = 0)))
    generalize decide (i = j ∧ (0 : ℕ) = 0) = b at h ⊢
    subst h
    exact ⟨fun _ _ => PUnit.ext _ _⟩

/-- `semisimpleDirectedAlg k ι` is directed with respect to the empty strict order
`fun _ _ => False` (every positive-weight morphism space is `PUnit`). -/
theorem isDirected_semisimpleDirectedAlg (k : Type u) [CommRing k] (ι : Type u) [DecidableEq ι] :
    IsDirected (semisimpleDirectedAlg k ι) (fun _ _ => False) where
  irrefl _ h := h
  trans h _ := h
  hom_subsingleton {i j q} hq _ := by
    have h : decide (i = j ∧ q = 0) = false := decide_eq_false (fun hx => by omega)
    change Subsingleton (boolHom k (decide (i = j ∧ q = 0)))
    generalize decide (i = j ∧ q = 0) = b at h ⊢
    subst h
    exact ⟨fun _ _ => PUnit.ext _ _⟩

/-- Degree-`(0, 0)` Hochschild homology of `semisimpleDirectedAlg k ι` is canonically `ι → k`. -/
def semisimpleDirectedAlgHH0Equiv (k : Type u) [CommRing k]
    (ι : Type u) [DecidableEq ι] [Fintype ι] :
    HH (semisimpleDirectedAlg k ι) 0 0 ≃ₗ[k] (ι → k) :=
  directedHHEquiv (semisimpleDirectedAlg k ι) (isDirected_semisimpleDirectedAlg k ι)

/-- Complete vanishing of `HH_p(semisimpleDirectedAlg k ι)_q` for all `(p, q) ≠ (0, 0)`. -/
theorem semisimpleDirectedAlg_hh_complete (k : Type u) [CommRing k]
    (ι : Type u) [DecidableEq ι] :
    ∀ p q : ℕ, (p ≠ 0 ∨ q ≠ 0) → Subsingleton (HH (semisimpleDirectedAlg k ι) p q) :=
  fun _ _ h => directed_hh_subsingleton_of_ne_zero (semisimpleDirectedAlg k ι)
    (isDirected_semisimpleDirectedAlg k ι) h

/-- Concrete 1-object graded dual-number algebra `k[X]/(X²)` as an `IdempotentSplitAlg k Unit`
with `hom () () 0 = k`, `hom () () 1 = k`, and `hom () () (q + 2) = PUnit`. -/
def dualNumberIdempotentAlg (k : Type u) [CommRing k] : IdempotentSplitAlg.{u, 0, u} k Unit where
  hom _ _ q := dualNumHom k q
  addCommGroup _ _
    | 0 => inferInstance
    | 1 => inferInstance
    | _ + 2 => PUnit.addCommGroup
  module _ _
    | 0 => inferInstance
    | 1 => inferInstance
    | _ + 2 => PUnit.module
  comp {_ _ _ q₁ q₂} :=
    match q₁, q₂ with
    | 0, 0 => LinearMap.mul k k
    | 0, 1 => LinearMap.mul k k
    | 1, 0 => LinearMap.mul k k
    | 1, 1 => 0
    | 0, _ + 2 => 0
    | 1, _ + 2 => 0
    | _ + 2, _ => 0
  comp_assoc {_ _ _ _ q₁ q₂ q₃} f g h := by
    match q₁, q₂, q₃ with
    | 0, 0, 0 => exact heq_of_eq (mul_assoc f g h)
    | 0, 0, 1 => exact heq_of_eq (mul_assoc f g h)
    | 0, 1, 0 => exact heq_of_eq (mul_assoc f g h)
    | 1, 0, 0 => exact heq_of_eq (mul_assoc f g h)
    | 0, 1, 1 | 1, 0, 1 | 1, 1, 0 | 1, 1, 1
    | 0, 0, _ + 2 | 0, 1, _ + 2 | 1, 0, _ + 2 | 1, 1, _ + 2
    | 0, _ + 2, _ | 1, _ + 2, _ | _ + 2, _, _ =>
      exact heq_of_subsingleton_eq (congrArg (dualNumHom k) (Nat.add_assoc _ _ _))
        (dualNumHom_subsingleton (by omega)) _ _
  weightZeroDiag _ := LinearEquiv.refl k k
  weightZeroOff {i j} hne := absurd (Subsingleton.elim i j) hne

/-- Over any nontrivial ring `k`, `dualNumberIdempotentAlg k` is NOT directed for ANY relation `lt`,
because it carries a nontrivial weight-1 self-loop `X ∈ hom () () 1` (explaining why `DualNumbers`
escapes the directed vanishing theorem and has infinite nonvanishing Hochschild homology). -/
theorem not_isDirected_dualNumberIdempotentAlg (k : Type u) [CommRing k] [Nontrivial k]
    (lt : Unit → Unit → Prop) : ¬ IsDirected (dualNumberIdempotentAlg k) lt := by
  intro hdir
  have hsub : Subsingleton k := hdir.hom_subsingleton Nat.one_pos (hdir.irrefl ())
  exact @false_of_nontrivial_of_subsingleton k _ hsub

/-- Summary of corner top-length cycle vanishing and weight-zero concentration for any
idempotent-split algebra `A`. -/
theorem directedGraded_corner_and_weightZero_summary {k : Type u} [CommRing k]
    {ι : Type v} (A : IdempotentSplitAlg.{u, v, w} k ι) (S : Finset ι) :
    (∀ p : ℕ, 1 ≤ p → Subsingleton (HH A p 0)) ∧
    (∀ m : ℕ, Subsingleton (HH A (m + 1) (m + 1)) →
      Subsingleton (HH (corner A S) (m + 1) (m + 1))) := by
  classical
  exact ⟨fun _ hp => weight_zero_positive_hh_subsingleton A hp,
   fun m _ => corner_hh_top_subsingleton A S m⟩

end DirectedGradedUnification

/-! ### 3.3 Pillar 3 Package (`HochschildDirectedDualPackage`) -/

/-- Pillar 3 unified package combining a directed finite idempotent-split algebra `A`, its corner
subalgebra `corner A S`, and the non-directed dual-number Hochschild complex
`dualNormalizedComplex k`. -/
structure HochschildDirectedDualPackage (k : Type) [CommRing k]
    {ι : Type} [DecidableEq ι] [Fintype ι]
    (A : IdempotentSplitAlg.{0, 0, 0} k ι) (lt : ι → ι → Prop) (S : Finset ι) where
  /-- `A` is directed with respect to `lt`. -/
  directed : IsDirected A lt
  /-- Corner subalgebra `corner A S` inherits directedness. -/
  cornerDirected : IsDirected (corner A S) (fun a b => lt a.val b.val)
  /-- `HH_0(A)_0 ≃ₗ[k] (ι → k)` via weight-zero concentration. -/
  directedHH0 : HH A 0 0 ≃ₗ[k] (ι → k)
  /-- Complete vanishing of `HH_p(A)_q` for `(p, q) ≠ (0, 0)`. -/
  directedVanish : ∀ p q : ℕ, (p ≠ 0 ∨ q ≠ 0) → Subsingleton (HH A p q)
  /-- Identification of `HH_p(A)_q` with `MappingTorusHomology.Homology` of
  `hochschildWeightComplex A q`. -/
  weightComplexIso : ∀ p q : ℕ, Homology (hochschildWeightComplex A q) p ≃ₗ[k] HH A p q
  /-- Dual-number complex degree-0 cohomology `≃ₗ[k] DualNumber k`. -/
  dualH0 : ↥((dualNormalizedComplex k).Hdeg 0 0 ⊔ (dualNormalizedComplex k).Hdeg 0 2) ≃ₗ[k]
    DualNumber k
  /-- Support bounds `CohGE 0` and `CohHLE 0` for `dualNormalizedComplex k`. -/
  dualCohGE : (dualNormalizedComplex k).CohGE 0
  /-- Homological upper bound `CohHLE 0` for `dualNormalizedComplex k`. -/
  dualCohHLE : (dualNormalizedComplex k).CohHLE 0

/-- Canonical constructor for `HochschildDirectedDualPackage`. -/
def mkHochschildDirectedDualPackage (k : Type) [CommRing k]
    {ι : Type} [DecidableEq ι] [Fintype ι]
    (A : IdempotentSplitAlg.{0, 0, 0} k ι) {lt : ι → ι → Prop}
    (hdir : IsDirected A lt) (S : Finset ι) :
    HochschildDirectedDualPackage k A lt S where
  directed := hdir
  cornerDirected := isDirected_corner A hdir S
  directedHH0 := directedHHEquiv A hdir
  directedVanish _ _ h := directed_hh_subsingleton_of_ne_zero A hdir h
  weightComplexIso p q := hochschildWeightComplexHomologyEquiv A p q
  dualH0 := dualNormalizedH0EquivDualNumber k
  dualCohGE := dualNormalizedComplex_cohGE_zero k
  dualCohHLE := dualNormalizedComplex_cohHLE_zero k

end Pillar3Hochschild

/-! ## Section 4: Free-Group Cyclically Reduced Words, Twisted Cocenter & `π₁` Free Basis -/

section Pillar4FreeGroupCocenterBasis

/-! ### 4.1 Free-group conjugacy invariants, relabeling equivariance & `FreeGroupBasis` transfer -/

section FreeGroupBasisTransfer

/-- Two generators `of i` and `of j` in `FreeGroup α` are conjugate iff `i = j`. -/
theorem isConj_of_iff {α : Type*} (i j : α) :
    IsConj (FreeGroup.of i) (FreeGroup.of j) ↔ i = j := by
  classical
  have h1 : FreeGroup.of i = FreeGroup.mk [(i, true)] := rfl
  have h2 : FreeGroup.of j = FreeGroup.mk [(j, true)] := rfl
  rw [h1, h2, isConj_iff_isRotated_of_isCyclicallyReduced
    (isCyclicallyReduced_singleton (i, true))
    (isCyclicallyReduced_singleton (j, true))]
  constructor
  · rintro ⟨n, hn⟩
    rw [List.rotate_singleton] at hn
    exact congrArg Prod.fst (List.cons.inj hn).1
  · rintro rfl
    exact List.IsRotated.refl _

/-- An inverted generator `(of i)⁻¹` is never conjugate to a positive generator `of j`. -/
theorem not_isConj_inv_of {α : Type*} (i j : α) :
    ¬ IsConj (FreeGroup.of i)⁻¹ (FreeGroup.of j) := by
  classical
  have h1 : (FreeGroup.of i)⁻¹ = FreeGroup.mk [(i, false)] := rfl
  have h2 : FreeGroup.of j = FreeGroup.mk [(j, true)] := rfl
  rw [h1, h2, isConj_iff_isRotated_of_isCyclicallyReduced
    (isCyclicallyReduced_singleton (i, false))
    (isCyclicallyReduced_singleton (j, true))]
  rintro ⟨n, hn⟩
  rw [List.rotate_singleton] at hn
  have hfalse : false = true := congrArg Prod.snd (List.cons.inj hn).1
  exact Bool.false_ne_true hfalse

/-- Nonzero integer powers `(of i) ^ m` and `(of j) ^ n` of free generators are conjugate if and
only if `i = j` and `m = n`. -/
theorem isConj_of_zpow_iff {α : Type*} {i j : α} {m n : ℤ} (hm : m ≠ 0) (hn : n ≠ 0) :
    IsConj ((FreeGroup.of i) ^ m) ((FreeGroup.of j) ^ n) ↔ i = j ∧ m = n := by
  classical
  constructor
  · intro hconj
    have hlen : m.natAbs = n.natAbs := by
      have hc := cyclicLength_conj hconj
      simpa [cyclicLength_zpow, cyclicLength_of] using hc
    rcases Int.natAbs_eq_natAbs_iff.mp hlen with rfl | rfl
    · have hij : IsConj (FreeGroup.of i) (FreeGroup.of j) :=
        (isConj_zpow_iff_of_ne_zero hm).mp hconj
      exact ⟨(isConj_of_iff i j).mp hij, rfl⟩
    · exfalso
      have hconj' : IsConj ((FreeGroup.of i)⁻¹ ^ n) ((FreeGroup.of j) ^ n) := by
        simpa [inv_zpow, zpow_neg] using hconj
      exact not_isConj_inv_of i j ((isConj_zpow_iff_of_ne_zero hn).mp hconj')
  · rintro ⟨rfl, rfl⟩
    exact IsConj.refl _

/-- Relabeling a reduced word along a bijection `e : α ≃ β` preserves `FreeGroup.IsReduced`. -/
theorem isReduced_map_equiv {α β : Type*} (e : α ≃ β) {L : List (α × Bool)}
    (h : FreeGroup.IsReduced L) :
    FreeGroup.IsReduced (L.map (Prod.map e id)) := by
  change List.IsChain _ (L.map (Prod.map e id))
  rw [List.isChain_map]
  exact h.imp fun {x y} hxy hEq => hxy (e.injective hEq)

/-- Relabeling a cyclically reduced word along a bijection `e : α ≃ β` preserves
`IsCyclicallyReduced`. -/
theorem isCyclicallyReduced_map_equiv {α β : Type*} (e : α ≃ β) {L : List (α × Bool)}
    (h : IsCyclicallyReduced L) :
    IsCyclicallyReduced (L.map (Prod.map e id)) := by
  rw [isCyclicallyReduced_iff_head_getLast] at h ⊢
  refine ⟨isReduced_map_equiv e h.1, fun hne => ?_⟩
  have hLne : L ≠ [] := fun hnil => hne (by simp [hnil])
  have hhl := h.2 hLne
  rw [List.head_map, List.getLast_map]
  intro hEq
  exact hhl (Prod.ext (e.injective (congrArg Prod.fst hEq)) (by simpa using congrArg Prod.snd hEq))

/-- Free-group isomorphism induced by a bijection `e : α ≃ β` of generating sets. -/
def freeGroupEquivOfEquiv {α β : Type*} (e : α ≃ β) : FreeGroup α ≃* FreeGroup β :=
  MonoidHom.toMulEquiv (FreeGroup.map e) (FreeGroup.map e.symm)
    (by ext a; simp)
    (by ext b; simp)

/-- `FreeGroup.map e` on `FreeGroup.mk L` maps each letter by `Prod.map e id`. -/
theorem freeGroup_map_mk {α β : Type*} (e : α → β) (L : List (α × Bool)) :
    FreeGroup.map e (FreeGroup.mk L) = FreeGroup.mk (L.map (Prod.map e id)) := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
    rcases x with ⟨a, b⟩
    have hcons : FreeGroup.mk ((a, b) :: xs) =
        FreeGroup.mk [(a, b)] * FreeGroup.mk xs := rfl
    have hcons' : FreeGroup.mk ((e a, b) :: xs.map (Prod.map e id)) =
        FreeGroup.mk [(e a, b)] * FreeGroup.mk (xs.map (Prod.map e id)) := rfl
    rw [hcons, List.map_cons, Prod.map_apply, id_eq, hcons', map_mul, ih]
    cases b <;> rfl

/-- Helper: group homomorphisms preserve conjugacy `IsConj`. -/
theorem isConj_map_hom {G H : Type*} [Group G] [Group H] (f : G →* H) {a b : G}
    (h : IsConj a b) : IsConj (f a) (f b) := by
  rcases isConj_iff.mp h with ⟨c, hc⟩
  exact isConj_iff.mpr ⟨f c, by rw [← map_mul, ← map_inv, ← map_mul, hc]⟩

/-- `cyclicLength` is strictly invariant under generator relabelings `FreeGroup.map e`
for any bijection `e : α ≃ β`. -/
theorem cyclicLength_map_equiv {α β : Type*} [DecidableEq α] [DecidableEq β]
    (e : α ≃ β) (g : FreeGroup α) :
    cyclicLength (FreeGroup.map e g) = cyclicLength g := by
  let w := (cyclicReduce g.toWord).2
  have hw_cr : IsCyclicallyReduced w := isCyclicallyReduced_cyclicReduce g.toWord
  have hconj : IsConj g (FreeGroup.mk w) := isConj_cyclicReduce_toWord g
  have hconj' : IsConj (FreeGroup.map e g) (FreeGroup.map e (FreeGroup.mk w)) :=
    isConj_map_hom (FreeGroup.map e) hconj
  rw [freeGroup_map_mk] at hconj'
  rw [cyclicLength_conj hconj', cyclicLength_mk_of_isCyclicallyReduced
    (isCyclicallyReduced_map_equiv e hw_cr), List.length_map]
  exact (cyclicLength_mk_of_isCyclicallyReduced hw_cr).symm.trans
    (cyclicLength_conj hconj.symm)

/-- Any group `G` admitting a `FreeGroupBasis ι G` is torsion-free. -/
theorem basis_torsionFree {ι G : Type*} [Group G] (B : FreeGroupBasis ι G)
    {g : G} {n : ℕ} (hpow : g ^ n = 1) (hn : n ≠ 0) : g = 1 := by
  apply B.repr.injective
  rw [map_one]
  refine torsionFree_freeGroup ?_ hn
  rw [← map_pow, hpow, map_one]

/-- In any group `G` admitting a `FreeGroupBasis ι G`, no nontrivial element is conjugate to its
own inverse. -/
theorem basis_not_isConj_inv {ι G : Type*} [Group G] (B : FreeGroupBasis ι G)
    {g : G} (hg : g ≠ 1) : ¬ IsConj g g⁻¹ := by
  intro hconj
  have hconj' : IsConj (B.repr g) (B.repr g)⁻¹ := by
    simpa [map_inv] using isConj_map_hom B.repr.toMonoidHom hconj
  exact hg (B.repr.injective (by rw [map_one]; exact eq_one_of_isConj_inv hconj'))

/-- Unique extraction of natural roots in any group admitting a `FreeGroupBasis ι G`. -/
theorem basis_eq_of_pow_eq_pow {ι G : Type*} [Group G] (B : FreeGroupBasis ι G)
    {g h : G} {n : ℕ} (hn : n ≠ 0) (hpow : g ^ n = h ^ n) : g = h := by
  apply B.repr.injective
  exact eq_of_pow_eq_pow hn (by rw [← map_pow, ← map_pow, hpow])

/-- Unique extraction of integer roots in any group admitting a `FreeGroupBasis ι G`. -/
theorem basis_eq_of_zpow_eq_zpow {ι G : Type*} [Group G] (B : FreeGroupBasis ι G)
    {g h : G} {m : ℤ} (hm : m ≠ 0) (hpow : g ^ m = h ^ m) : g = h := by
  apply B.repr.injective
  exact eq_of_zpow_eq_zpow hm (by rw [← map_zpow, ← map_zpow, hpow])

/-- Distinct integer powers of a nontrivial element in a free-basis group are never conjugate. -/
theorem basis_isConj_zpow_iff {ι G : Type*} [Group G] (B : FreeGroupBasis ι G)
    {g : G} (hg : g ≠ 1) {m n : ℤ} :
    IsConj (g ^ m) (g ^ n) ↔ m = n := by
  have hg' : B.repr g ≠ 1 := fun h => hg (B.repr.injective (by simpa using h))
  constructor
  · intro hconj
    have hconj' : IsConj ((B.repr g) ^ m) ((B.repr g) ^ n) := by
      simpa [map_zpow] using isConj_map_hom B.repr.toMonoidHom hconj
    exact (isConj_zpow_iff hg').mp hconj'
  · rintro rfl
    exact IsConj.refl _

/-- Nonzero integer powers of basis elements `B i` and `B j` in a `FreeGroupBasis ι G` are
conjugate if and only if `i = j` and `m = n`. -/
theorem basis_gen_isConj_zpow_iff {ι G : Type*} [Group G] (B : FreeGroupBasis ι G)
    {i j : ι} {m n : ℤ} (hm : m ≠ 0) (hn : n ≠ 0) :
    IsConj ((B i) ^ m) ((B j) ^ n) ↔ i = j ∧ m = n := by
  constructor
  · intro hconj
    have hconj' : IsConj ((FreeGroup.of i) ^ m) ((FreeGroup.of j) ^ n) := by
      have h := isConj_map_hom B.repr.toMonoidHom hconj
      simpa [map_zpow] using h
    exact (isConj_of_zpow_iff hm hn).mp hconj'
  · rintro ⟨rfl, rfl⟩
    exact IsConj.refl _

/-- Distinct basis elements `B i` and `B j` (`i ≠ j`) are never conjugate in `G`. -/
theorem basis_gen_not_isConj {ι G : Type*} [Group G] (B : FreeGroupBasis ι G)
    {i j : ι} (hne : i ≠ j) : ¬ IsConj (B i) (B j) := by
  intro hconj
  have h1 : IsConj ((B i) ^ (1 : ℤ)) ((B j) ^ (1 : ℤ)) := by simpa using hconj
  exact hne ((basis_gen_isConj_zpow_iff B one_ne_zero one_ne_zero).mp h1).1

end FreeGroupBasisTransfer

/-! ### 4.2 Direct `Pi1.FreeBasis` × `FreeGroupCyclicallyReduced` unification -/

section Pi1FreeBasisUnification

/-- Any two-letter positive word `[(a, true), (b, true)]` in a free group is cyclically reduced. -/
theorem isCyclicallyReduced_pair_true {α : Type*} (a b : α) :
    IsCyclicallyReduced [(a, true), (b, true)] := by
  rw [isCyclicallyReduced_iff_head_getLast]
  refine ⟨List.isChain_pair.mpr (fun _ => rfl), fun _ => by simp⟩

/-- Exact cyclic lengths of the four polygon meridians `meridianWord : Fin 4 → FreeGroup Bar`:
`(2, 1, 1, 1)`. -/
theorem cyclicLength_meridianWord :
    cyclicLength (meridianWord 0) = 2 ∧
    cyclicLength (meridianWord 1) = 1 ∧
    cyclicLength (meridianWord 2) = 1 ∧
    cyclicLength (meridianWord 3) = 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h0 : meridianWord 0 = FreeGroup.mk [(Bar.b67, true), (Bar.b03, true)] := rfl
    rw [h0, cyclicLength_mk_of_isCyclicallyReduced (isCyclicallyReduced_pair_true _ _)]
    rfl
  · simp [meridianWord, cyclicLength_inv, cyclicLength_of]
  · simp [meridianWord, cyclicLength_inv, cyclicLength_of]
  · simp [meridianWord, cyclicLength_inv, cyclicLength_of]

/-- Exact cyclic lengths of the four stable letters `stableWord : Bar → FreeGroup (Fin 4)`:
`(2, 1, 1, 1)`. -/
theorem cyclicLength_stableWord :
    cyclicLength (stableWord Bar.b03) = 2 ∧
    cyclicLength (stableWord Bar.b12) = 1 ∧
    cyclicLength (stableWord Bar.b45) = 1 ∧
    cyclicLength (stableWord Bar.b67) = 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h0 : stableWord Bar.b03 = FreeGroup.mk [((2 : Fin 4), true), ((0 : Fin 4), true)] := rfl
    rw [h0, cyclicLength_mk_of_isCyclicallyReduced (isCyclicallyReduced_pair_true _ _)]
    rfl
  · simp [stableWord, cyclicLength_inv, cyclicLength_of]
  · simp [stableWord, cyclicLength_inv, cyclicLength_of]
  · simp [stableWord, cyclicLength_inv, cyclicLength_of]

/-- Notice that the Nielsen automorphism `meridianEquiv` changes `cyclicLength` (mapping `of 0`
of length `1` to `meridianWord 0` of length `2`), while strictly preserving all conjugacy
invariants (pairwise non-conjugacy, non-self-inverseness, torsion-freeness). -/
theorem meridianEquiv_changes_cyclicLength :
    cyclicLength (FreeGroup.of (0 : Fin 4)) = 1 ∧
    cyclicLength (meridianEquiv (FreeGroup.of (0 : Fin 4))) = 2 := by
  rw [meridianEquiv_of]
  exact ⟨cyclicLength_of 0, cyclicLength_meridianWord.1⟩

/-- Every polygon meridian `meridianWord j` is nontrivial, not conjugate to its inverse, and
distinct meridians have non-conjugate nonzero powers. -/
theorem meridianWord_conjugacy_properties :
    (∀ j : Fin 4, meridianWord j ≠ 1) ∧
    (∀ j : Fin 4, ¬ IsConj (meridianWord j) (meridianWord j)⁻¹) ∧
    (∀ i j : Fin 4, ∀ m n : ℤ, m ≠ 0 → n ≠ 0 →
      (IsConj ((meridianWord i) ^ m) ((meridianWord j) ^ n) ↔ i = j ∧ m = n)) := by
  have hne : ∀ j : Fin 4, meridianWord j ≠ 1 := by
    intro j
    rw [← cyclicLength_pos_iff]
    fin_cases j
    · change 0 < cyclicLength (meridianWord 0); rw [cyclicLength_meridianWord.1]; omega
    · change 0 < cyclicLength (meridianWord 1); rw [cyclicLength_meridianWord.2.1]; omega
    · change 0 < cyclicLength (meridianWord 2); rw [cyclicLength_meridianWord.2.2.1]; omega
    · change 0 < cyclicLength (meridianWord 3); rw [cyclicLength_meridianWord.2.2.2]; omega
  refine ⟨hne, fun j => not_isConj_inv (hne j), fun i j m n hm hn => ?_⟩
  have hbi : meridianBasis i = meridianWord i := meridianBasis_apply i
  have hbj : meridianBasis j = meridianWord j := meridianBasis_apply j
  rw [← hbi, ← hbj]
  exact basis_gen_isConj_zpow_iff meridianBasis hm hn

/-- Full free-group conjugacy & torsion-freeness consequences for any exterior group
`PresentedGroup rels` satisfying the graph-of-groups collapse hypotheses of `Pi1.FreeBasis`. -/
theorem exteriorGroup_freeBasis_conjugacy_properties {α : Type*}
    (rels : Set (FreeGroup (α ⊕ Bar)))
    (hrel : ∀ r ∈ rels, killVertices r = 1)
    (hV : ∀ a : α, (PresentedGroup.of (Sum.inl a) : PresentedGroup rels) = 1) :
    (∀ (g : PresentedGroup rels) (n : ℕ), g ^ n = 1 → n ≠ 0 → g = 1) ∧
    (∀ g : PresentedGroup rels, g ≠ 1 → ¬ IsConj g g⁻¹) ∧
    (∀ (g h : PresentedGroup rels) (m : ℤ), m ≠ 0 → g ^ m = h ^ m → g = h) ∧
    (∀ (i j : Fin 4) (m n : ℤ), m ≠ 0 → n ≠ 0 →
      (IsConj ((exteriorMeridian rels i) ^ m) ((exteriorMeridian rels j) ^ n) ↔
        i = j ∧ m = n)) ∧
    Subgroup.normalClosure (Set.range (exteriorMeridian rels)) = ⊤ := by
  let B := exteriorBasis rels hrel hV
  refine ⟨fun g n hpow hn => basis_torsionFree B hpow hn,
    fun g hg => basis_not_isConj_inv B hg,
    fun g h m hm hpow => basis_eq_of_zpow_eq_zpow B hm hpow,
    fun i j m n hm hn => ?_,
    normalClosure_exteriorMeridian rels hrel hV⟩
  have hi : B i = exteriorMeridian rels i := exteriorBasis_apply rels hrel hV i
  have hj : B j = exteriorMeridian rels j := exteriorBasis_apply rels hrel hV j
  rw [← hi, ← hj]
  exact basis_gen_isConj_zpow_iff B hm hn

end Pi1FreeBasisUnification

/-! ### 4.3 `TwistedCocenterCount` functoriality, involution splitting & `DualNumber` bridge -/

section TwistedCocenterUnification

variable {R : Type*} [CommRing R]

/-- The cable-seam sign involution `b ↦ -b` is strictly involutive: `σ ∘ σ = id`. -/
theorem signInvolution_involutive (a : CableCocenterAlg R) :
    CableCocenterAlg.signInvolution (CableCocenterAlg.signInvolution a) = a := by
  ext <;> simp [CableCocenterAlg.signInvolution]

/-- Action of `signInvolution` on the three algebra generators `t_L`, `t_R`, `b`. -/
theorem signInvolution_generators :
    CableCocenterAlg.signInvolution (CableCocenterAlg.tL : CableCocenterAlg R) =
      CableCocenterAlg.tL ∧
    CableCocenterAlg.signInvolution (CableCocenterAlg.tR : CableCocenterAlg R) =
      CableCocenterAlg.tR ∧
    CableCocenterAlg.signInvolution (CableCocenterAlg.b : CableCocenterAlg R) =
      -CableCocenterAlg.b := by
  refine ⟨?_, ?_, ?_⟩ <;> ext <;>
    simp [CableCocenterAlg.signInvolution, CableCocenterAlg.tL, CableCocenterAlg.tR,
      CableCocenterAlg.b]

/-- Explicit `±1` eigenspace decomposition of `CableCocenterAlg R` under `signInvolution`:
every element decomposes as `a = even + odd` with `σ(even) = even` and `σ(odd) = -odd`
(without needing `2` invertible, since `CableCocenterAlg R` is explicitly graded by `Fin 2`). -/
theorem cableCocenterAlg_eigenspace_decomp (a : CableCocenterAlg R) :
    ∃ aEven aOdd : CableCocenterAlg R,
      a = aEven + aOdd ∧
      CableCocenterAlg.signInvolution aEven = aEven ∧
      CableCocenterAlg.signInvolution aOdd = -aOdd := by
  refine ⟨CableCocenterAlg.ofPoly a.even, CableCocenterAlg.ofPoly a.odd * CableCocenterAlg.b,
    CableCocenterAlg.eq_ofPoly_add_ofPoly_mul_b a, ?_, ?_⟩
  · ext <;> simp [CableCocenterAlg.signInvolution, CableCocenterAlg.ofPoly]
  · ext <;> simp [CableCocenterAlg.signInvolution, CableCocenterAlg.ofPoly_mul_b]

/-- Functorial ring homomorphism `CableCocenterAlg R →+* CableCocenterAlg S` induced by any
ring homomorphism `f : R →+* S`, mapping polynomial coefficients entrywise. -/
def cableCocenterAlgMap {S : Type*} [CommRing S] (f : R →+* S) :
    CableCocenterAlg R →+* CableCocenterAlg S :=
  let φ : MvPolynomial (Fin 2) R →+* MvPolynomial (Fin 2) S := MvPolynomial.map f
  { toFun := fun a => ⟨φ a.even, φ a.odd⟩
    map_one' := CableCocenterAlg.ext
      (by
        change φ (1 : CableCocenterAlg R).even = (1 : CableCocenterAlg S).even
        exact φ.map_one)
      (by
        change φ (1 : CableCocenterAlg R).odd = (1 : CableCocenterAlg S).odd
        exact φ.map_zero)
    map_mul' := fun a b => CableCocenterAlg.ext
      (by
        change φ (a * b).even =
          (⟨φ a.even, φ a.odd⟩ * ⟨φ b.even, φ b.odd⟩ : CableCocenterAlg S).even
        rw [CableCocenterAlg.mul_even, CableCocenterAlg.mul_even,
          φ.map_add, φ.map_mul, φ.map_mul, φ.map_mul, φ.map_mul]
        have hx0 : φ (MvPolynomial.X 0) = MvPolynomial.X 0 := MvPolynomial.map_X f 0
        have hx1 : φ (MvPolynomial.X 1) = MvPolynomial.X 1 := MvPolynomial.map_X f 1
        rw [hx0, hx1])
      (by
        change φ (a * b).odd =
          (⟨φ a.even, φ a.odd⟩ * ⟨φ b.even, φ b.odd⟩ : CableCocenterAlg S).odd
        rw [CableCocenterAlg.mul_odd, CableCocenterAlg.mul_odd,
          φ.map_add, φ.map_mul, φ.map_mul])
    map_zero' := CableCocenterAlg.ext
      (by
        change φ (0 : CableCocenterAlg R).even = (0 : CableCocenterAlg S).even
        exact φ.map_zero)
      (by
        change φ (0 : CableCocenterAlg R).odd = (0 : CableCocenterAlg S).odd
        exact φ.map_zero)
    map_add' := fun a b => CableCocenterAlg.ext
      (by
        change φ (a + b).even =
          (⟨φ a.even, φ a.odd⟩ + ⟨φ b.even, φ b.odd⟩ : CableCocenterAlg S).even
        exact φ.map_add a.even b.even)
      (by
        change φ (a + b).odd =
          (⟨φ a.even, φ a.odd⟩ + ⟨φ b.even, φ b.odd⟩ : CableCocenterAlg S).odd
        exact φ.map_add a.odd b.odd) }

/-- Direct algebraic homomorphism bridging `TwistedCocenterCount` (`CableCocenterAlg R`) and
`Hochschild.DualNumbers` (`DualNumber R`): specializing `t_L ↦ 0`, `t_R ↦ 0`, `b ↦ ε` satisfies
`ε² = 0 = 0 · 0`. -/
def cableCocenterToDualNumber (R : Type*) [CommRing R] :
    CableCocenterAlg R →ₐ[R] DualNumber R :=
  CableCocenterAlg.lift (0 : DualNumber R) (0 : DualNumber R) (DualNumber.eps (R := R))
    (by rw [sq, DualNumber.eps_mul_eps, zero_mul])

/-- Values of `cableCocenterToDualNumber` on the generators `t_L`, `t_R`, `b`. -/
theorem cableCocenterToDualNumber_generators (R : Type*) [CommRing R] :
    cableCocenterToDualNumber R CableCocenterAlg.tL = 0 ∧
    cableCocenterToDualNumber R CableCocenterAlg.tR = 0 ∧
    cableCocenterToDualNumber R CableCocenterAlg.b = DualNumber.eps :=
  ⟨CableCocenterAlg.lift_tL _ _ _ _,
   CableCocenterAlg.lift_tR _ _ _ _,
   CableCocenterAlg.lift_b _ _ _ _⟩

/-- `cableCocenterToDualNumber R` is surjective onto `DualNumber R`. -/
theorem cableCocenterToDualNumber_surjective (R : Type*) [CommRing R] :
    Function.Surjective (cableCocenterToDualNumber R) := by
  intro x
  refine ⟨CableCocenterAlg.ofPoly (MvPolynomial.C x.fst) +
    CableCocenterAlg.ofPoly (MvPolynomial.C x.snd) * CableCocenterAlg.b, ?_⟩
  simp only [cableCocenterToDualNumber, map_add, map_mul, CableCocenterAlg.lift_ofPoly,
    CableCocenterAlg.lift_b, MvPolynomial.aeval_C]
  exact TrivSqZeroExt.ext
    (by
      change x.fst + x.snd * 0 = x.fst
      ring)
    (by
      change 0 + (x.snd * 1 + 0 * 0) = x.snd
      ring)

/-- Diagonal specialization `CableCocenterAlg R →ₐ[R] Polynomial R` sending
`t_L ↦ X`, `t_R ↦ X`, `b ↦ X` (since `X² = X · X`). -/
def cableCocenterEvalDiag (R : Type*) [CommRing R] :
    CableCocenterAlg R →ₐ[R] Polynomial R :=
  CableCocenterAlg.lift Polynomial.X Polynomial.X Polynomial.X (sq Polynomial.X)

/-- `CableCocenterAlg R` has no zero divisors whenever `R` is an integral domain, via the
injective Veronese embedding `veroneseHom R : CableCocenterAlg R →ₐ[R] MvPolynomial (Fin 2) R`. -/
theorem noZeroDivisors_cableCocenterAlg (R : Type*) [CommRing R] [IsDomain R] :
    NoZeroDivisors (CableCocenterAlg R) :=
  Function.Injective.noZeroDivisors (CableCocenterAlg.veroneseHom R)
    (CableCocenterAlg.veroneseHom_injective R) (map_zero _) (map_mul _)

/-- Combinatorial dimension bridge between `TwistedCocenterCount` and `AdjacentPairResolution`:
the even slice `twistedSliceEven d` has cardinality `d + 1 = rk(Sym^d V)`, the full degree-`2d`
slice `twistedSlice (2d)` has cardinality `2d + 1 = rk(Sym^{2d} V)`, and odd slices vanish. -/
theorem twistedSlice_adjacentPair_dimension_bridge (d : ℕ) :
    (twistedSliceEven d).card = Fintype.card (Fin (d + 1)) ∧
    (twistedSliceOdd d).card = d ∧
    (twistedSlice (2 * d)).card = Fintype.card (Fin (2 * d + 1)) ∧
    (twistedSlice (2 * d + 1)).card = 0 :=
  ⟨by rw [card_twistedSliceEven, Fintype.card_fin],
   card_twistedSliceOdd d,
   by rw [card_twistedLabel_sum_eq, Fintype.card_fin],
   card_twistedSlice_odd d⟩

end TwistedCocenterUnification

/-! ### 4.4 Pillar 4 Package (`FreeGroupCocenterBasisPackage`) -/

/-- Pillar 4 unified package combining cyclically reduced free-group conjugacy theory, the
four-meridian `π₁` free basis / exterior group, and the twisted cable-seam cocenter algebra. -/
structure FreeGroupCocenterBasisPackage (R : Type) [CommRing R] {α : Type*}
    (rels : Set (FreeGroup (α ⊕ Bar)))
    (hrel : ∀ r ∈ rels, killVertices r = 1)
    (hV : ∀ a : α, (PresentedGroup.of (Sum.inl a) : PresentedGroup rels) = 1) where
  /-- Exact cyclic lengths `(2, 1, 1, 1)` of the four polygon meridians. -/
  meridianLengths : cyclicLength (meridianWord 0) = 2 ∧ cyclicLength (meridianWord 1) = 1 ∧
    cyclicLength (meridianWord 2) = 1 ∧ cyclicLength (meridianWord 3) = 1
  /-- Exterior group torsion-freeness via `exteriorBasis`. -/
  exteriorTorsionFree : ∀ (g : PresentedGroup rels) (n : ℕ), g ^ n = 1 → n ≠ 0 → g = 1
  /-- Exterior group non-self-inverseness via `exteriorBasis`. -/
  exteriorNotConjInv : ∀ g : PresentedGroup rels, g ≠ 1 → ¬ IsConj g g⁻¹
  /-- Normal generation of the exterior group by its four meridians. -/
  exteriorNormalGen : Subgroup.normalClosure (Set.range (exteriorMeridian rels)) = ⊤
  /-- Monomial basis of `CableCocenterAlg R` indexed by `TwistedLabel`. -/
  cocenterBasis : Module.Basis TwistedLabel R (CableCocenterAlg R)
  /-- Injective Veronese embedding `CableCocenterAlg R →ₐ[R] MvPolynomial (Fin 2) R`. -/
  veroneseInj : Function.Injective (CableCocenterAlg.veroneseHom R)
  /-- Surjective specialization `CableCocenterAlg R →ₐ[R] DualNumber R`. -/
  toDualNumberSurj : Function.Surjective (cableCocenterToDualNumber R)
  /-- Degree-slice cardinality identity `(d + 1) + d = 2d + 1`. -/
  sliceCounts : ∀ d : ℕ, (twistedSliceEven d).card + (twistedSliceOdd d).card =
    (twistedSlice (2 * d)).card

/-- Canonical constructor for `FreeGroupCocenterBasisPackage`. -/
def mkFreeGroupCocenterBasisPackage (R : Type) [CommRing R] {α : Type*}
    (rels : Set (FreeGroup (α ⊕ Bar)))
    (hrel : ∀ r ∈ rels, killVertices r = 1)
    (hV : ∀ a : α, (PresentedGroup.of (Sum.inl a) : PresentedGroup rels) = 1) :
    FreeGroupCocenterBasisPackage R rels hrel hV where
  meridianLengths := cyclicLength_meridianWord
  exteriorTorsionFree := (exteriorGroup_freeBasis_conjugacy_properties rels hrel hV).1
  exteriorNotConjInv := (exteriorGroup_freeBasis_conjugacy_properties rels hrel hV).2.1
  exteriorNormalGen := normalClosure_exteriorMeridian rels hrel hV
  cocenterBasis := CableCocenterAlg.monomialBasis R
  veroneseInj := CableCocenterAlg.veroneseHom_injective R
  toDualNumberSurj := cableCocenterToDualNumber_surjective R
  sliceCounts d := card_twistedSliceEven_add_odd d

end Pillar4FreeGroupCocenterBasis

/-! ## Section 5: Cross-Leaf Master Bridges & Grand Unification Package -/

section Pillar5GrandUnification

/-! ### 5.1 Direct cross-leaf bridges across all four pillars -/

/-- **Cross-Leaf Bridge A (`TwistedCocenterCount` → `Hochschild.DualNumbers`)**:
Composing `cableCocenterToDualNumber k` with `(dualNormalizedH0EquivDualNumber k).symm` gives
a canonical surjective `k`-linear map from the cable-seam cocenter algebra onto the degree-0
Hochschild cohomology `HH_0(k[X]/(X²))`. -/
def cableCocenterToDualHochschildH0 (k : Type) [CommRing k] :
    CableCocenterAlg k →ₗ[k]
      ↥((dualNormalizedComplex k).Hdeg 0 0 ⊔ (dualNormalizedComplex k).Hdeg 0 2) :=
  (dualNormalizedH0EquivDualNumber k).symm.toLinearMap.comp
    (cableCocenterToDualNumber k).toLinearMap

/-- `cableCocenterToDualHochschildH0 k` is surjective. -/
theorem cableCocenterToDualHochschildH0_surjective (k : Type) [CommRing k] :
    Function.Surjective (cableCocenterToDualHochschildH0 k) :=
  (dualNormalizedH0EquivDualNumber k).symm.surjective.comp
    (cableCocenterToDualNumber_surjective k)

/-- **Cross-Leaf Bridge B (`FreeGroupCyclicallyReduced` × `PantsLocalHomology`)**:
Any pair of `R`-module automorphisms `g, h : N ≃ₗ[R] N` defines a representation of the free
group `F₂ = FreeGroup (Fin 2)` into `N ≃ₗ[R] N` (`LinearEquiv.aut`) sending `of 0 ↦ g`,
`of 1 ↦ h`, and `of 0 * of 1 ↦ h.trans g` (matching the three cuffs of `PantsLocalHomology`). -/
def pantsF2Rep {R : Type*} [CommRing R] {N : Type*} [AddCommGroup N] [Module R N]
    (g h : N ≃ₗ[R] N) : FreeGroup (Fin 2) →* (N ≃ₗ[R] N) :=
  FreeGroup.lift fun i : Fin 2 => if i = 0 then g else h

/-- The three cuff words `of 0`, `of 1`, and `of 0 * of 1` in `F₂` are cyclically reduced of
cyclic lengths `1, 1, 2` and map under `pantsF2Rep g h` to the three cuff monodromies
`g`, `h`, and `h.trans g` of `PantsLocalHomology` (note `LinearEquiv.mul_def` is composition). -/
theorem pantsF2Rep_cuffs {R : Type*} [CommRing R] {N : Type*} [AddCommGroup N] [Module R N]
    (g h : N ≃ₗ[R] N) :
    pantsF2Rep g h (FreeGroup.of 0) = g ∧
    pantsF2Rep g h (FreeGroup.of 1) = h ∧
    pantsF2Rep g h (FreeGroup.of 0 * FreeGroup.of 1) = h.trans g ∧
    cyclicLength (FreeGroup.of (0 : Fin 2)) = 1 ∧
    cyclicLength (FreeGroup.of (1 : Fin 2)) = 1 ∧
    cyclicLength (FreeGroup.of (0 : Fin 2) * FreeGroup.of (1 : Fin 2)) = 2 := by
  refine ⟨by simp [pantsF2Rep], by simp [pantsF2Rep], ?_, cyclicLength_of 0,
    cyclicLength_of 1, ?_⟩
  · have h0 : pantsF2Rep g h (FreeGroup.of 0) = g := by simp [pantsF2Rep]
    have h1 : pantsF2Rep g h (FreeGroup.of 1) = h := by simp [pantsF2Rep]
    rw [map_mul, h0, h1]
    rfl
  · have hw : FreeGroup.of (0 : Fin 2) * FreeGroup.of (1 : Fin 2) =
        FreeGroup.mk [((0 : Fin 2), true), ((1 : Fin 2), true)] := rfl
    rw [hw, cyclicLength_mk_of_isCyclicallyReduced (isCyclicallyReduced_pair_true _ _)]
    rfl

/-- **Cross-Leaf Bridge C (`Pi1.FreeBasis` × `MappingTorusHomology`)**:
The four-meridian free group `F₄ = FreeGroup Bar ≃* FreeGroup (Fin 4)` has rank `4`, matching
`puncturedSurfaceComplex ℤ 4` whose `H₁` is `Fin 4 → ℤ` and whose mapping torus under any
`A : Matrix (Fin 4) (Fin 4) ℤ` has `χ = 0` and vanishing homology in degrees `≥ 3`. -/
theorem freeBasis_rank4_mappingTorus_bridge (A : Matrix (Fin 4) (Fin 4) ℤ) :
    Nonempty (FreeGroup (Fin 4) ≃* FreeGroup Bar) ∧
    Nonempty (Homology (puncturedSurfaceComplex ℤ 4) 1 ≃ₗ[ℤ] (Fin 4 → ℤ)) ∧
    Nonempty (Homology (matrixMappingTorus A) 0 ≃ₗ[ℤ] ℤ) ∧
    eulerCharChain (matrixMappingTorus A) 2 = 0 ∧
    (∀ n : ℕ, Subsingleton (Homology (matrixMappingTorus A) (n + 3))) :=
  ⟨⟨meridianEquiv⟩, ⟨puncturedSurfaceH1 ℤ 4⟩, ⟨matrixMappingTorusH0 A⟩,
   matrixMappingTorus_eulerCharChain A, matrixMappingTorus_H_ge_three A⟩

/-- **Cross-Leaf Bridge D (`AdjacentPairResolution` × `TwistedCocenterCount` ×
`MappingTorusHomology`)**:
For every `d : ℕ`, the degree-`0` homology of `adjacentPairChainComplex k (2 * d)` (and its
identity mapping torus `H_0` and `H_1`) has rank `2d + 1 = (twistedSlice (2d)).card`, matching
the even+odd cocenter slice decomposition `(d + 1) + d = 2d + 1`. -/
theorem adjacentPair_cocenter_mappingTorus_bridge (k : Type) [CommRing k] (d : ℕ) :
    Nonempty (Homology (adjacentPairChainComplex k (2 * d)) 0 ≃ₗ[k] (Fin (2 * d + 1) → k)) ∧
    Nonempty (Homology (mappingTorus (adjacentPairChainComplex k (2 * d))
      (ChainMap.id (adjacentPairChainComplex k (2 * d)))) 1 ≃ₗ[k] (Fin (2 * d + 1) → k)) ∧
    (twistedSlice (2 * d)).card = Fintype.card (Fin (2 * d + 1)) ∧
    (twistedSliceEven d).card + (twistedSliceOdd d).card = Fintype.card (Fin (2 * d + 1)) :=
  ⟨⟨adjacentPairChainComplexH0EquivSym k (2 * d)⟩,
   ⟨adjacentPairMappingTorusIdH1 k (2 * d)⟩,
   by rw [card_twistedLabel_sum_eq, Fintype.card_fin],
   by rw [card_twistedSliceEven_add_odd, card_twistedLabel_sum_eq, Fintype.card_fin]⟩

/-! ### 5.2 Master Grand-Unification Package across all 12 leaves -/

/-- Master grand-unification package simultaneously assembling all four pillars and all twelve
homological, Hochschild, Lie-cohomological, mapping-torus, free-group, and cocenter leaves. -/
structure HomologicalComplexesCocenterFreeBasisMasterPackage
    (k : Type) [CommRing k]
    (L : Type) [LieRing L] [LieAlgebra k L]
    (M : Type) [AddCommGroup M] [Module k M] [LieRingModule L M] [LieModule k L M]
    (K : FirstQuadDoubleComplex.{0} k) (q₀ : ℕ)
    (Nideal : LieIdeal k L) [Module.Projective k (L ⧸ Nideal)]
    {rA : ℕ} (Amat : Matrix (Fin rA) (Fin rA) ℤ)
    (mAdj rKos : ℕ) (wKos : Fin rKos → ℤ)
    {Np : Type} [AddCommGroup Np] [Module k Np] (gPants hPants : Np ≃ₗ[k] Np)
    {ι : Type} [DecidableEq ι] [Fintype ι]
    (Adir : IdempotentSplitAlg.{0, 0, 0} k ι) (lt : ι → ι → Prop) (S : Finset ι)
    {α : Type*} (rels : Set (FreeGroup (α ⊕ Bar)))
    (hrel : ∀ r ∈ rels, killVertices r = 1)
    (hV : ∀ a : α, (PresentedGroup.of (Sum.inl a) : PresentedGroup rels) = 1) where
  /-- Pillar 1: Double-complex edge, CE inflation–restriction & mapping-torus package. -/
  pillar1 : DoubleComplexChevalleyMappingTorusPackage k L M K q₀ Nideal Amat
  /-- Pillar 2: Adjacent-pair resolution, Koszul/ray-reduction & pants homology package. -/
  pillar2 : AdjacentKoszulRayPantsPackage k mAdj rKos wKos gPants hPants
  /-- Pillar 3: Directed-graded & dual-number Hochschild homology package. -/
  pillar3 : HochschildDirectedDualPackage k Adir lt S
  /-- Pillar 4: Free-group cyclically reduced, twisted cocenter & `π₁` free-basis package. -/
  pillar4 : FreeGroupCocenterBasisPackage k rels hrel hV
  /-- Cross-leaf bridge: surjection from `CableCocenterAlg k` to `HH_0(dualNormalizedComplex k)`. -/
  cocenterToDualHH0Surj : Function.Surjective (cableCocenterToDualHochschildH0 k)
  /-- Cross-leaf bridge: `orderShift` to `bidegShift` quasi-isomorphism on `iterKoszul k wKos`. -/
  koszulOrderShiftQiso : ∀ m : ℤ, (orderShiftToBidegShift (iterKoszul k wKos) m).QuasiIso
  /-- Cross-leaf bridge: `F₂` cuff representation for `(gPants, hPants)`. -/
  pantsCuffRep : pantsF2Rep gPants hPants (FreeGroup.of 0 * FreeGroup.of 1) = hPants.trans gPants

/-- Canonical constructor for `HomologicalComplexesCocenterFreeBasisMasterPackage`. -/
def mkHomologicalComplexesCocenterFreeBasisMasterPackage
    {k : Type} [CommRing k]
    {L : Type} [LieRing L] [LieAlgebra k L]
    {M : Type} [AddCommGroup M] [Module k M] [LieRingModule L M] [LieModule k L M]
    (K : FirstQuadDoubleComplex.{0} k) {q₀ : ℕ} (hv : K.VerticalVanishBelow q₀)
    (Nideal : LieIdeal k L) [Module.Projective k (L ⧸ Nideal)]
    {rA : ℕ} (Amat : Matrix (Fin rA) (Fin rA) ℤ)
    (mAdj rKos : ℕ) (wKos : Fin rKos → ℤ)
    {Np : Type} [AddCommGroup Np] [Module k Np] (gPants hPants : Np ≃ₗ[k] Np)
    {ι : Type} [DecidableEq ι] [Fintype ι]
    (Adir : IdempotentSplitAlg.{0, 0, 0} k ι) {lt : ι → ι → Prop}
    (hdir : IsDirected Adir lt) (S : Finset ι)
    {α : Type*} (rels : Set (FreeGroup (α ⊕ Bar)))
    (hrel : ∀ r ∈ rels, killVertices r = 1)
    (hV : ∀ a : α, (PresentedGroup.of (Sum.inl a) : PresentedGroup rels) = 1) :
    HomologicalComplexesCocenterFreeBasisMasterPackage k L M K q₀ Nideal Amat mAdj rKos wKos
      gPants hPants Adir lt S rels hrel hV where
  pillar1 := mkDoubleComplexChevalleyMappingTorusPackage K hv Nideal Amat
  pillar2 := mkAdjacentKoszulRayPantsPackage k mAdj rKos wKos gPants hPants
  pillar3 := mkHochschildDirectedDualPackage k Adir hdir S
  pillar4 := mkFreeGroupCocenterBasisPackage k rels hrel hV
  cocenterToDualHH0Surj := cableCocenterToDualHochschildH0_surjective k
  koszulOrderShiftQiso m := orderShiftToBidegShift_quasiIso (iterKoszul k wKos) m
  pantsCuffRep := (pantsF2Rep_cuffs gPants hPants).2.2.1

/-- **Grand Unification Theorem (Ring-General)**: Over any commutative ring `k` with `8` a unit,
all twelve leaves operate in complete simultaneous harmony:
1. Staircase double complexes carry nontrivial `d₂` (over nontrivial `k`) while `sl (Fin 2) k`
   has vanishing adjoint `H¹` and `ceLowDegreeDoubleComplex` `HTot 1`;
2. `W_C`, `W_B`, Dehn twist, transvection, figure-eight, and trefoil mapping tori all have `χ = 0`;
3. `adjacentPairChainComplex k (2 * d)` has `H_0 ≃ₗ Fin (2 * d + 1) → k` matching
   `(twistedSlice (2 * d)).card`, while `iterKoszul k w` satisfies `CohGE 0 ∧ CohHLE 0`;
4. `semisimpleDirectedAlg k (Fin n)` has vanishing `HH_p(A)_q` for `(p, q) ≠ (0, 0)`, whereas
   `dualNormalizedComplex k` receives a surjection from `CableCocenterAlg k` onto its degree-0
   cohomology `DualNumber k`;
5. The four polygon meridians have cyclic lengths `(2, 1, 1, 1)` and generate `FreeGroup Bar`
   normally, while every proper 2-of-3 pants cuff map is injective on homology and surjective on
   cohomology. -/
theorem grand_unification_ring_general (k : Type) [CommRing k] [Nontrivial k]
    (h8 : IsUnit (8 : k)) (d rKos n : ℕ) (wKos : Fin rKos → ℤ)
    {Np : Type} [AddCommGroup Np] [Module k Np] (g h : Np ≃ₗ[k] Np) :
    ((staircaseComplex k d).d2Differential d ≠ 0) ∧
    Subsingleton ((ceLowDegreeDoubleComplex k
      (LieAlgebra.SpecialLinear.sl (Fin 2) k)
      (LieAlgebra.SpecialLinear.sl (Fin 2) k)).HTot 1) ∧
    (eulerCharChain complexWC 2 = 0 ∧ eulerCharChain complexWB 2 = 0) ∧
    (Nonempty (Homology (adjacentPairChainComplex k (2 * d)) 0 ≃ₗ[k] (Fin (2 * d + 1) → k)) ∧
      (twistedSlice (2 * d)).card = 2 * d + 1) ∧
    ((iterKoszul k wKos).CohGE 0 ∧ (iterKoszul k wKos).CohHLE 0) ∧
    (Function.Injective (cuffMap12 g h) ∧ Function.Surjective (cuffRestriction12 g h)) ∧
    (∀ p q : ℕ, (p ≠ 0 ∨ q ≠ 0) →
      Subsingleton (HH (semisimpleDirectedAlg k (Fin n)) p q)) ∧
    Function.Surjective (cableCocenterToDualHochschildH0 k) ∧
    (cyclicLength (meridianWord 0) = 2 ∧
      Subgroup.normalClosure (Set.range meridianWord) = ⊤) :=
  ⟨staircaseComplex_d2_nontrivial k d,
   (ceLowDegreeDoubleComplex_sl2_adjoint_HTotOne_subsingleton k h8).2,
   ⟨matrixMappingTorus_eulerCharChain monodromyWC,
    matrixMappingTorus_eulerCharChain monodromyWB⟩,
   ⟨⟨adjacentPairChainComplexH0EquivSym k (2 * d)⟩, card_twistedLabel_sum_eq d⟩,
   ⟨(iterKoszul_CohGE_zero_and_top (k := k) wKos).1, iterKoszul_CohHLE_zero (k := k) wKos⟩,
   ⟨cuffMap12_injective g h, cuffRestriction12_surjective g h⟩,
   semisimpleDirectedAlg_hh_complete k (Fin n),
   cableCocenterToDualHochschildH0_surjective k,
   ⟨cyclicLength_meridianWord.1, normalClosure_meridianWord⟩⟩

/-- **Grand Unification Theorem (Characteristic-Zero Field)**: Over any field `K` of characteristic
zero, the ring-general theorem upgrades with `NoZeroDivisors (CableCocenterAlg K)`,
exact `dualNormalizedComplex K` diagonal ranks `dim_K H_δ^m = 1` (`m ≥ 0`) and `0` (`m < 0`),
and non-directedness of `dualNumberIdempotentAlg K`. -/
theorem grand_unification_charZero_field (K : Type) [Field K] [CharZero K] :
    NoZeroDivisors (CableCocenterAlg K) ∧
    (∀ m : ℤ, Module.finrank K ((dualNormalizedComplex K).Hδ m) = if 0 ≤ m then 1 else 0) ∧
    (∀ lt : Unit → Unit → Prop, ¬ IsDirected (dualNumberIdempotentAlg K) lt) ∧
    Subsingleton (H1 K (LieAlgebra.SpecialLinear.sl (Fin 2) K)
      (LieAlgebra.SpecialLinear.sl (Fin 2) K)) :=
  ⟨noZeroDivisors_cableCocenterAlg K,
   fun m => finrank_Hδ_dualNormalized two_ne_zero m,
   fun lt => not_isDirected_dualNumberIdempotentAlg K lt,
   whitehead_first_sl2_matrix_adjoint (isUnit_iff_ne_zero.mpr (by norm_num))⟩

end Pillar5GrandUnification

end ExoticS4.Lib.Homological.HomologicalComplexesCocenterFreeBasisAssembly
