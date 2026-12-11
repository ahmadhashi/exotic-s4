module

public import ExoticS4.Lib.Homological.DGCat
public import ExoticS4.Lib.Homological.DirectedComplex
import all ExoticS4.Lib.Homological.DirectedComplex
public import ExoticS4.Lib.Homological.EndTelescopeFractions
public import ExoticS4.Lib.Homological.EndTelescopeMaps
public import ExoticS4.Lib.Homological.DGCat.BarChainSection
public import ExoticS4.Lib.Homological.DGCat.BarHigherChain
public import ExoticS4.Lib.Homological.DGCat.BarModuleAssoc
public import ExoticS4.Lib.Homological.DGCat.BarStringSupport
public import ExoticS4.Lib.Homological.DGCat.CofiberMap
public import ExoticS4.Lib.Homological.DGCat.DualNumberDiagonal
public import ExoticS4.Lib.Homological.DGCat.FullBar
public import ExoticS4.Lib.Homological.DGCat.GroundBarBalancing
public import ExoticS4.Lib.Homological.DGCat.OrderGraded
public import ExoticS4.Lib.Homological.DGCat.RegularModule
public import ExoticS4.Lib.Homological.DGCat.ScalarFunctor

/-!
# DG-category bar sections, telescopes, dual-number balancing, and regular-scalar tests

This pure-library assembly unifies fifteen `ExoticS4.Lib.Homological` /
`ExoticS4.Lib.Homological.DGCat` leaves covering the two-sided bar construction and algebra dg
categories, filtered chain colimits, endomorphism-telescope fraction modules and local
quasi-isomorphisms, graded-to-chain section correction, higher bar endpoint equations, module
reassociation, full-subcategory bar restrictions, cofiber comparisons, the dual-number diagonal
resolution, ground-bar Tor balancing, support under restriction of scalars and direct sums,
order-graded dg algebras, regular-module cofiber estimates, and scalar dg functors:

1. **Section 1 — Directed Chain Colimits, Width-Stage Full Bars & Endomorphism Telescopes**
   (`DirectedComplex`, `EndTelescopeFractions`, `EndTelescopeMaps`, `FullBar`, `DGCat`,
   `CofiberMap`): bigraded and diagonal finite-stage cohomology lifting and `CohGE`/acyclicity
   descent for `DirectedComplex`, the full-width directed system `fullBarWidthDirected` whose
   colimit maps bijectively onto `barTensor`, fraction-module equivalences via
   `IsLocalizedModule.iso`, arbitrary-stage telescope quasi-isomorphism criteria, nilpotence
   acyclicity, two-out-of-three for `telescopeMap`, and cone-map telescope stability
   (`DirectedTelescopeWidthPackage`).
2. **Section 2 — Bar Chain Sections, Higher Bar Chains, Module Reassociation & Cofiber Comparisons**
   (`DGCat`, `BarChainSection`, `BarHigherChain`, `BarModuleAssoc`, `CofiberMap`, `FullBar`):
   length-zero bar pairing calculus, automatic quasi-isomorphism and subcomplex/length-zero
   preservation for corrected chain sections `Hom.exists_chain_section_preserving`, functoriality
   and substitution compatibility for `BarHigher.leftCoherentMap`, scalar-unit and module-endpoint
   reassociation equivalences `barModuleAssoc` with relative-bound transfer, and functorial
   five-lemma cone maps (`BarSectionHigherAssocCofiberPackage`).
3. **Section 3 — Dual-Number Diagonal Resolution, Ground-Bar Balancing & Support Primality**
   (`DualNumberDiagonal`, `GroundBarBalancing`, `BarStringSupport`, `DGCat`): exact identification
   `range groundD₂ = ker sndHom`, the explicit `k`-linear equivalence between ground-bar `H₁` and
   `DiagonalTor₁ k`, residue compatibility across `incidentCoordinates`, the contrast between the
   surviving `1[ε]1` Tor class and its vanishing balanced tensor, prime support over
   `DualNumber (DualNumber k)` at `diagonalResiduePrime`, and support descent across restriction of
   scalars and direct sums (`DualNumberBalancingSupportPackage`).
4. **Section 4 — Order-Graded DG Algebras, Regular-Module Cofiber Tests & Scalar DG Functors**
   (`OrderGraded`, `RegularModule`, `ScalarFunctor`, `DGCat`, `FullBar`, `CofiberMap`): exact
   cohomology identification `A ≃ₗ[k] (ofOrderGrading grade internal).H`, automatic `CohGE 0` of
   regular modules over order-graded and scalar dg categories, cofiber-bound injectivity and
   non-primitivity criteria transferred across `coneMap`, unit-action cohomology injectivity,
   concrete `IsScalar` instances for `ofAlgebra k` and `fullSubcategory`, and full
   quasi-fully-faithful characterizations of scalar and order-graded dg functors
   (`OrderGradedRegularScalarPackage`).
5. **Section 5 — Master DGCat Bar-Section, Telescope, Balancing & Regular-Scalar Assembly**:
   top-level bundled structure `DGCatBarSectionTelescopeMasterPackage` and flagship cross-leaf
   master theorems uniting all fifteen leaves into one cohesive pure-library interface.
-/

public noncomputable section

namespace ExoticS4.Lib.Homological.DGCat.DGCatBarSectionTelescopeAssembly

open TensorProduct DirectSum Polynomial Module Module.DirectLimit
open ExoticS4
open ExoticS4.GComplex
open ExoticS4.DGCat
open ExoticS4.Strict
open ExoticS4.GroundBarBalancing
open scoped DualNumber

set_option maxSynthPendingDepth 16
set_option backward.isDefEq.respectTransparency.types false

/-! ## Foundations: Quasi-isomorphisms, bigraded cohomology, and bar maps -/

section Foundations

variable {k : Type} [CommRing k] {A B D : GComplex k}

/-- Identity chain maps are quasi-isomorphisms. -/
theorem quasiIso_id (A : GComplex k) : (GComplex.Hom.id A).QuasiIso :=
  (GComplex.Hom.id A).quasiIso_of_bijective Function.bijective_id

/-- Quasi-isomorphisms are closed under composition. -/
theorem quasiIso_comp {f : GComplex.Hom A B} {g : GComplex.Hom B D}
    (hf : f.QuasiIso) (hg : g.QuasiIso) : (g.comp f).QuasiIso := by
  have hmap : (g.comp f).mapH = g.mapH.comp f.mapH :=
    LinearMap.ext fun ξ => GComplex.Hom.mapH_comp g f ξ
  rw [GComplex.Hom.QuasiIso, hmap]
  exact hg.comp hf

/-- Two-out-of-three on the left: if `g ∘ f` and `f` are quasi-isomorphisms, so is `g`. -/
theorem quasiIso_of_comp_left {f : GComplex.Hom A B} {g : GComplex.Hom B D}
    (hcomp : (g.comp f).QuasiIso) (hf : f.QuasiIso) : g.QuasiIso := by
  have hmap : (g.comp f).mapH = g.mapH.comp f.mapH :=
    LinearMap.ext fun ξ => GComplex.Hom.mapH_comp g f ξ
  rw [GComplex.Hom.QuasiIso, hmap] at hcomp
  exact (Function.Bijective.of_comp_iff g.mapH hf).mp hcomp

/-- Two-out-of-three on the right: if `g ∘ f` and `g` are quasi-isomorphisms, so is `f`. -/
theorem quasiIso_of_comp_right {f : GComplex.Hom A B} {g : GComplex.Hom B D}
    (hcomp : (g.comp f).QuasiIso) (hg : g.QuasiIso) : f.QuasiIso := by
  have hmap : (g.comp f).mapH = g.mapH.comp f.mapH :=
    LinearMap.ext fun ξ => GComplex.Hom.mapH_comp g f ξ
  rw [GComplex.Hom.QuasiIso, hmap] at hcomp
  exact (Function.Bijective.of_comp_iff' hg f.mapH).mp hcomp

/-- Pointwise equal chain maps have equivalent `QuasiIso` properties. -/
theorem quasiIso_congr {f g : GComplex.Hom A B} (h : ∀ x, f.f x = g.f x) :
    f.QuasiIso ↔ g.QuasiIso := by
  have hmap : f.mapH = g.mapH := LinearMap.ext fun ξ => GComplex.Hom.mapH_congr h ξ
  simp only [GComplex.Hom.QuasiIso, hmap]

/-- If `g ∘ f = id` on chains, then `g.mapH (f.mapH ξ) = ξ`. -/
theorem mapH_left_inv_of_chain {f : GComplex.Hom A B} {g : GComplex.Hom B A}
    (h : ∀ x, g.f (f.f x) = x) (ξ : A.H) : g.mapH (f.mapH ξ) = ξ :=
  (GComplex.Hom.mapH_comp g f ξ).symm.trans
    ((GComplex.Hom.mapH_congr (φ := g.comp f) (ψ := GComplex.Hom.id A) h ξ).trans
      (GComplex.Hom.mapH_id A ξ))

/-- If `g₁ ∘ f₁ = g₂ ∘ f₂` on chains, then `g₁.mapH (f₁.mapH ξ) = g₂.mapH (f₂.mapH ξ)`. -/
theorem mapH_square_of_chain {E : GComplex k}
    {f₁ : GComplex.Hom A B} {g₁ : GComplex.Hom B E}
    {f₂ : GComplex.Hom A D} {g₂ : GComplex.Hom D E}
    (h : ∀ x, g₁.f (f₁.f x) = g₂.f (f₂.f x)) (ξ : A.H) :
    g₁.mapH (f₁.mapH ξ) = g₂.mapH (f₂.mapH ξ) :=
  (GComplex.Hom.mapH_comp g₁ f₁ ξ).symm.trans
    ((GComplex.Hom.mapH_congr (φ := g₁.comp f₁) (ψ := g₂.comp f₂) h ξ).trans
      (GComplex.Hom.mapH_comp g₂ f₂ ξ))

/-- Total cohomology equivalence induced by a quasi-isomorphism. -/
@[expose] def mapHEquivOfQuasiIso {f : GComplex.Hom A B} (hf : f.QuasiIso) : A.H ≃ₗ[k] B.H :=
  LinearEquiv.ofBijective f.mapH hf

theorem mapHEquivOfQuasiIso_apply {f : GComplex.Hom A B} (hf : f.QuasiIso) (ξ : A.H) :
    mapHEquivOfQuasiIso hf ξ = f.mapH ξ := rfl

/-- Homogeneous projection fixes cohomology classes already lying in that bidegree. -/
theorem hproj_of_mem_hdeg (A : GComplex k) {h q : ℤ} {ξ : A.H} (hξ : ξ ∈ A.Hdeg h q) :
    A.HProj (h, q) ξ = ξ := by
  obtain ⟨x, _, hdeg, rfl⟩ := A.exists_cls_of_mem_Hdeg hξ
  rw [GComplex.HProj_cls]
  exact A.cls_congr _ _ (A.proj_of_mem (h, q) hdeg)

/-- A quasi-isomorphism restricts to a linear equivalence in every bidegree `(h, q)`. -/
def hdegEquivOfQuasiIso {f : GComplex.Hom A B} (hf : f.QuasiIso) (h q : ℤ) :
    A.Hdeg h q ≃ₗ[k] B.Hdeg h q :=
  LinearEquiv.ofBijective
    (f.mapH.restrict fun _ hξ => f.mapH_mem_Hdeg hξ)
    ⟨fun ⟨_, _⟩ ⟨_, _⟩ hξ => Subtype.ext (hf.1 (congrArg Subtype.val hξ)),
     fun ⟨η, hη⟩ => by
       obtain ⟨ξ, hξ⟩ := hf.2 η
       refine ⟨⟨A.HProj (h, q) ξ, A.HProj_mem (h, q) ξ⟩, Subtype.ext ?_⟩
       change f.mapH (A.HProj (h, q) ξ) = η
       rw [f.mapH_HProj, hξ, hproj_of_mem_hdeg B hη]⟩

/-- A quasi-isomorphism restricts to a linear equivalence in every diagonal degree `m`. -/
def hδEquivOfQuasiIso {f : GComplex.Hom A B} (hf : f.QuasiIso) (m : ℤ) :
    A.Hδ m ≃ₗ[k] B.Hδ m :=
  LinearEquiv.ofBijective
    (f.mapH.restrict fun _ hξ => f.mapH_mem_Hδ hξ)
    ⟨fun ⟨_, _⟩ ⟨_, _⟩ hξ => Subtype.ext (hf.1 (congrArg Subtype.val hξ)),
     fun ⟨η, hη⟩ => by
       obtain ⟨ξ, rfl⟩ := hf.2 η
       obtain ⟨s, hs⟩ := A.exists_sum_HProj ξ
       refine ⟨⟨∑ p ∈ s with p.1 + p.2 = m, A.HProj p ξ, ?_⟩, Subtype.ext ?_⟩
       · refine sum_mem fun p hp => ?_
         exact GComplex.Hdeg_le_Hδ A (Finset.mem_filter.mp hp).2 (A.HProj_mem p ξ)
       · change f.mapH (∑ p ∈ s with p.1 + p.2 = m, A.HProj p ξ) = f.mapH ξ
         rw [map_sum]
         have hsum : f.mapH ξ = ∑ p ∈ s, f.mapH (A.HProj p ξ) := by
           conv_lhs => rw [hs]
           rw [map_sum]
         rw [hsum]
         refine Finset.sum_subset (Finset.filter_subset _ s) fun p hp hnot => ?_
         have hne : p.1 + p.2 ≠ m := fun h => hnot (Finset.mem_filter.mpr ⟨hp, h⟩)
         rw [f.mapH_HProj, B.HProj_of_mem_Hδ hne hη]⟩

/-- Quasi-isomorphic complexes have identical diagonal lower bounds `CohGE n`. -/
theorem cohGE_iff_of_quasiIso {f : GComplex.Hom A B} (hf : f.QuasiIso) (n : ℤ) :
    A.CohGE n ↔ B.CohGE n :=
  ⟨GComplex.CohGE.of_surjective f hf.2, GComplex.CohGE.of_injective f hf.1⟩

/-- Quasi-isomorphic complexes have equivalent acyclicity. -/
theorem acyclic_iff_of_quasiIso {f : GComplex.Hom A B} (hf : f.QuasiIso) :
    A.Acyclic ↔ B.Acyclic :=
  ⟨fun hA η => by
    obtain ⟨ξ, rfl⟩ := hf.2 η
    rw [hA ξ, map_zero],
   fun hB ξ => hf.1 ((hB (f.mapH ξ)).trans (map_zero f.mapH).symm)⟩

/-- A complex is acyclic iff its cohomology module is subsingleton. -/
theorem acyclic_iff_subsingleton_H (A : GComplex k) :
    A.Acyclic ↔ Subsingleton A.H :=
  ⟨fun h => ⟨fun a b => (h a).trans (h b).symm⟩, fun _ a => Subsingleton.elim a 0⟩

/-- An acyclic complex satisfies `CohGE n` for every `n : ℤ`. -/
theorem cohGE_of_acyclic {A : GComplex k} (hA : A.Acyclic) (n : ℤ) : A.CohGE n := by
  intro m _
  rw [Submodule.eq_bot_iff]
  exact fun ξ _ => hA ξ

/-- Over a field, an objectwise quasi-isomorphism of left modules induces a quasi-isomorphism
on `barTensor`. -/
theorem barMap_quasiIso_of_obj {K : Type} [Field K] {C : DGCat K}
    (M : C.RightModule) {L L' : C.LeftModule} (φ : L.Hom L')
    (hφ : ∀ c, (φ.app c).QuasiIso) : (barMap M φ).QuasiIso :=
  barMap_quasiIso M φ hφ

/-- Over a field, an objectwise quasi-isomorphism of right modules induces a quasi-isomorphism
on `barTensor`. -/
theorem barMapRight_quasiIso_of_obj {K : Type} [Field K] {C : DGCat K}
    {M M' : C.RightModule} (φ : M.Hom M') (L : C.LeftModule)
    (hφ : ∀ c, (φ.app c).QuasiIso) : (barMapRight φ L).QuasiIso :=
  barMapRight_quasiIso φ L hφ

end Foundations

/-! ## Section 1: Directed Chain Colimits, Width-Stage Full Bars & Endomorphism Telescopes -/

section DirectedTelescopeWidth

variable {k : Type} [CommRing k]

/-! ### Part 1A: Filtered chain colimit cohomology calculus (`DirectedComplex`) -/

section DirectedColimitCalculus

variable {ι : Type} [Preorder ι] [DecidableEq ι] [Nonempty ι] [IsDirectedOrder ι]
variable (P : DirectedComplex k ι)

/-- The canonical linear equivalence between the direct limit of stage cohomologies and the
cohomology of the filtered chain colimit. -/
def directedColimitCohomologyEquiv :
    Module.DirectLimit (fun i => (P.stage i).H) (fun i j h => (P.transition i j h).mapH) ≃ₗ[k]
      P.colimit.H :=
  LinearEquiv.ofBijective P.cohomologyMap P.cohomologyMap_bijective

@[simp]
theorem directedColimitCohomologyEquiv_of (i : ι) (ξ : (P.stage i).H) :
    directedColimitCohomologyEquiv P
        (Module.DirectLimit.of k ι _ (fun i j h => (P.transition i j h).mapH) i ξ) =
      (P.intoColimit i).mapH ξ :=
  P.cohomologyMap_of i ξ

/-- Two classes inserted from the same finite stage become equal in the colimit iff they agree
after a later transition. -/
theorem directedColimit_intoColimit_eq_iff (i : ι) (ξ η : (P.stage i).H) :
    (P.intoColimit i).mapH ξ = (P.intoColimit i).mapH η ↔
      ∃ (j : ι) (h : i ≤ j), (P.transition i j h).mapH ξ = (P.transition i j h).mapH η := by
  rw [← sub_eq_zero, ← map_sub, P.intoColimit_mapH_eq_zero_iff]
  refine exists_congr fun j => exists_congr fun h => ?_
  rw [map_sub, sub_eq_zero]

/-- Every homogeneous class of bidegree `(h, q)` in a filtered chain colimit is inserted from a
class of the same bidegree `(h, q)` at some finite stage. -/
theorem directedColimit_hdeg_exists_stage {h q : ℤ} {η : P.colimit.H}
    (hη : η ∈ P.colimit.Hdeg h q) :
    ∃ (i : ι) (ξ : (P.stage i).H), ξ ∈ (P.stage i).Hdeg h q ∧ (P.intoColimit i).mapH ξ = η := by
  obtain ⟨i, ξ, rfl⟩ := P.exists_intoColimit_mapH η
  refine ⟨i, (P.stage i).HProj (h, q) ξ, (P.stage i).HProj_mem (h, q) ξ, ?_⟩
  rw [(P.intoColimit i).mapH_HProj, hproj_of_mem_hdeg P.colimit hη]

/-- Every class of diagonal degree `m` in a filtered chain colimit is inserted from a class of
diagonal degree `m` at some finite stage. -/
theorem directedColimit_hδ_exists_stage {m : ℤ} {η : P.colimit.H}
    (hη : η ∈ P.colimit.Hδ m) :
    ∃ (i : ι) (ξ : (P.stage i).H), ξ ∈ (P.stage i).Hδ m ∧ (P.intoColimit i).mapH ξ = η := by
  obtain ⟨i, ξ, rfl⟩ := P.exists_intoColimit_mapH η
  obtain ⟨s, hs⟩ := (P.stage i).exists_sum_HProj ξ
  refine ⟨i, ∑ p ∈ s with p.1 + p.2 = m, (P.stage i).HProj p ξ, ?_, ?_⟩
  · refine sum_mem fun p hp => ?_
    have hpm : p.1 + p.2 = m := (Finset.mem_filter.mp hp).2
    exact GComplex.Hdeg_le_Hδ (P.stage i) hpm ((P.stage i).HProj_mem p ξ)
  · rw [map_sum]
    have hsum : (P.intoColimit i).mapH ξ =
        ∑ p ∈ s, (P.intoColimit i).mapH ((P.stage i).HProj p ξ) := by
      conv_lhs => rw [hs]
      rw [map_sum]
    rw [hsum]
    refine Finset.sum_subset (Finset.filter_subset _ s) fun p hp hnot => ?_
    have hne : p.1 + p.2 ≠ m := fun h => hnot (Finset.mem_filter.mpr ⟨hp, h⟩)
    rw [(P.intoColimit i).mapH_HProj, P.colimit.HProj_of_mem_Hδ hne hη]

/-- If every stage of a directed complex satisfies `CohGE n`, then the colimit satisfies
`CohGE n`. -/
theorem directedColimit_cohGE_of_stages {n : ℤ} (hstages : ∀ i, (P.stage i).CohGE n) :
    P.colimit.CohGE n := by
  intro m hm
  rw [Submodule.eq_bot_iff]
  intro η hη
  obtain ⟨i, ξ, hξ, rfl⟩ := directedColimit_hδ_exists_stage P hη
  have hξ0 : ξ = 0 := (Submodule.eq_bot_iff _).mp (hstages i m hm) ξ hξ
  rw [hξ0, map_zero]

/-- If every stage of a directed complex is acyclic, then the colimit is acyclic. -/
theorem directedColimit_acyclic_of_stages (hstages : ∀ i, (P.stage i).Acyclic) :
    P.colimit.Acyclic := by
  intro η
  obtain ⟨i, ξ, rfl⟩ := P.exists_intoColimit_mapH η
  rw [hstages i ξ, map_zero]

/-- If every transition out of stage `i₀` (and beyond) is a quasi-isomorphism, then insertion
from stage `i₀` into the colimit is a quasi-isomorphism. -/
theorem directedColimit_intoColimit_quasiIso_of_ge (i₀ : ι)
    (hge : ∀ i j (h : i ≤ j), i₀ ≤ i → (P.transition i j h).QuasiIso) :
    (P.intoColimit i₀).QuasiIso := by
  refine ⟨(injective_iff_map_eq_zero _).mpr fun ξ hξ => ?_, fun η => ?_⟩
  · obtain ⟨j, hij, hj⟩ := (P.intoColimit_mapH_eq_zero_iff i₀ ξ).mp hξ
    exact (hge i₀ j hij le_rfl).1 (hj.trans (map_zero _).symm)
  · obtain ⟨j, ζ, rfl⟩ := P.exists_intoColimit_mapH η
    obtain ⟨r, hir, hjr⟩ := exists_ge_ge i₀ j
    obtain ⟨ξ, hξ⟩ := (hge i₀ r hir le_rfl).2 ((P.transition j r hjr).mapH ζ)
    refine ⟨ξ, ?_⟩
    have h1 := mapH_square_of_chain (f₁ := P.transition i₀ r hir) (g₁ := P.intoColimit r)
      (f₂ := GComplex.Hom.id _) (g₂ := P.intoColimit i₀)
      (fun a => P.intoColimit_transition hir a) ξ
    have h2 := mapH_square_of_chain (f₁ := P.transition j r hjr) (g₁ := P.intoColimit r)
      (f₂ := GComplex.Hom.id _) (g₂ := P.intoColimit j)
      (fun a => P.intoColimit_transition hjr a) ζ
    rw [GComplex.Hom.mapH_id] at h1 h2
    rw [← h1, hξ, h2]

end DirectedColimitCalculus

/-! ### Part 1B: Width-stage full bars as a directed chain colimit
(`FullBar` × `DirectedComplex`) -/

section FullBarDirected

variable {C : DGCat k} (M : C.RightModule) (L : C.LeftModule)

/-- The identity inclusion of a full subcategory induces the identity on `fullBar`. -/
theorem fullBarMap_id (P : C.Obj → Prop) (x : (fullBar P M L).V) :
    (fullBarMap M L (fun (_ : C.Obj) (hp : P _) => hp)).f x = x :=
  fullBarInclusion_injective P M L (fullBarInclusion_map M L (fun _ hp => hp) x)

/-- Nested full-subcategory bar maps compose strictly on chains. -/
theorem fullBarMap_comp {P Q R : C.Obj → Prop}
    (hPQ : ∀ c, P c → Q c) (hQR : ∀ c, Q c → R c) (x : (fullBar P M L).V) :
    (fullBarMap M L hQR).f ((fullBarMap M L hPQ).f x) =
      (fullBarMap M L (fun c hp => hQR c (hPQ c hp))).f x := by
  apply fullBarInclusion_injective R M L
  rw [fullBarInclusion_map M L hQR, fullBarInclusion_map M L hPQ,
    fullBarInclusion_map M L (fun c hp => hQR c (hPQ c hp))]

/-- Full-subcategory bar maps preserve length-zero pairings on retained objects. -/
theorem fullBarMap_pair {P Q : C.Obj → Prop} (h : ∀ c, P c → Q c)
    (a : (C.fullSubcategory P).Obj) (m : (M.obj a.val).V) (x : (L.obj a.val).V) :
    (fullBarMap M L h).f
        ((barPair ((C.fullInclusion P).restrictRight M)
          ((C.fullInclusion P).restrictLeft L) a).f (m ⊗ₜ[k] x)) =
      (barPair ((C.fullInclusion Q).restrictRight M)
        ((C.fullInclusion Q).restrictLeft L)
        ⟨a.val, h a.val a.property⟩).f (m ⊗ₜ[k] x) := by
  apply fullBarInclusion_injective Q M L
  rw [fullBarInclusion_map M L h, fullBarInclusion_pair P M L a m x,
    fullBarInclusion_pair Q M L ⟨a.val, h a.val a.property⟩ m x]

/-- Equivalent full-subcategory predicates induce a bigraded cohomology equivalence. -/
def fullBarMapHdegEquivOfIff {P Q : C.Obj → Prop} (h : ∀ c, P c ↔ Q c) (p q : ℤ) :
    (fullBar P M L).Hdeg p q ≃ₗ[k] (fullBar Q M L).Hdeg p q :=
  hdegEquivOfQuasiIso (fullBarMap_quasiIso_of_iff P M L h) p q

/-- Equivalent full-subcategory predicates have identical `CohGE` bounds. -/
theorem fullBar_cohGE_iff_of_iff {P Q : C.Obj → Prop} (h : ∀ c, P c ↔ Q c) (n : ℤ) :
    (fullBar P M L).CohGE n ↔ (fullBar Q M L).CohGE n :=
  cohGE_iff_of_quasiIso (fullBarMap_quasiIso_of_iff P M L h) n

variable (w : C.Obj → ℕ)

/-- The increasing sequence of full width stages `fullBar (fun c => w c ≤ n) M L` packaged as a
`DirectedComplex k ℕ`. -/
@[expose] def fullBarWidthDirected : DirectedComplex k ℕ where
  stage n := fullBar (fun c => w c ≤ n) M L
  transition _ _ hij := fullBarMap M L (fun _ hc => hc.trans hij)
  directedSystem :=
    { map_self := fun {i} x => fullBarMap_id M L (fun c => w c ≤ i) x
      map_map := fun {_ _ _} hij hjr x =>
        fullBarMap_comp M L (fun _ hc => hc.trans hij) (fun _ hc => hc.trans hjr) x }

/-- Underlying linear map from the colimit of full width stages to `barTensor M L`. -/
private def fullBarWidthColimitLin :
    (fullBarWidthDirected M L w).colimit.V →ₗ[k] (barTensor M L).V :=
  Module.DirectLimit.lift k ℕ
    (fun i => ((fullBarWidthDirected M L w).stage i).V)
    (fun i j h => ((fullBarWidthDirected M L w).transition i j h).f)
    (fun n => (fullBarInclusion (fun c => w c ≤ n) M L).f)
    (fun _ _ hij x => fullBarInclusion_map M L (fun _ hc => hc.trans hij) x)

private theorem fullBarWidthColimitLin_incl (n : ℕ)
    (x : (fullBar (fun c => w c ≤ n) M L).V) :
    fullBarWidthColimitLin M L w (((fullBarWidthDirected M L w).intoColimit n).f x) =
      (fullBarInclusion (fun c => w c ≤ n) M L).f x :=
  Module.DirectLimit.lift_of
    (G := fun i => ((fullBarWidthDirected M L w).stage i).V)
    (f := fun i j h => ((fullBarWidthDirected M L w).transition i j h).f) _ _ x

private theorem exists_fullBarWidth_incl (z : (fullBarWidthDirected M L w).colimit.V) :
    ∃ (n : ℕ) (x : (fullBar (fun c => w c ≤ n) M L).V),
      ((fullBarWidthDirected M L w).intoColimit n).f x = z := by
  have : DirectedSystem (fun i => ((fullBarWidthDirected M L w).stage i).V)
      (fun {i j} h => ((fullBarWidthDirected M L w).transition i j h).f) :=
    (fullBarWidthDirected M L w).directedSystem
  obtain ⟨n, x, rfl⟩ := Module.DirectLimit.exists_of
    (show Module.DirectLimit (fun i => ((fullBarWidthDirected M L w).stage i).V)
      (fun i j h => ((fullBarWidthDirected M L w).transition i j h).f) from z)
  exact ⟨n, x, rfl⟩

/-- The canonical chain map from the filtered colimit of full width stages to the total
two-sided bar construction `barTensor M L`. -/
def fullBarWidthColimitMap :
    GComplex.Hom (fullBarWidthDirected M L w).colimit (barTensor M L) where
  f := fullBarWidthColimitLin M L w
  comm := LinearMap.ext fun z => by
    obtain ⟨n, x, rfl⟩ := exists_fullBarWidth_incl M L w z
    simp only [LinearMap.comp_apply]
    rw [← ((fullBarWidthDirected M L w).intoColimit n).comm_apply,
      fullBarWidthColimitLin_incl, fullBarWidthColimitLin_incl]
    exact (fullBarInclusion (fun c => w c ≤ n) M L).comm_apply x
  deg_le h q := (fullBarWidthDirected M L w).degree_le (h, q) _ fun n x hx => by
    change fullBarWidthColimitLin M L w
        (((fullBarWidthDirected M L w).intoColimit n).f x) ∈ (barTensor M L).deg h q
    rw [fullBarWidthColimitLin_incl]
    exact (fullBarInclusion (fun c => w c ≤ n) M L).deg_le h q hx

/-- Applying `fullBarWidthColimitMap` to a stage-`n` insertion recovers `fullBarInclusion`. -/
theorem fullBarWidthColimitMap_intoColimit (n : ℕ)
    (x : (fullBar (fun c => w c ≤ n) M L).V) :
    (fullBarWidthColimitMap M L w).f (((fullBarWidthDirected M L w).intoColimit n).f x) =
      (fullBarInclusion (fun c => w c ≤ n) M L).f x :=
  fullBarWidthColimitLin_incl M L w n x

/-- The filtered colimit of full width stages maps bijectively on chains onto `barTensor M L`. -/
theorem fullBarWidthColimitMap_bijective :
    Function.Bijective (fullBarWidthColimitMap M L w).f := by
  constructor
  · refine (injective_iff_map_eq_zero _).mpr fun z hz => ?_
    obtain ⟨n, x, rfl⟩ := exists_fullBarWidth_incl M L w z
    rw [fullBarWidthColimitMap_intoColimit] at hz
    have hx0 : x = 0 := fullBarInclusion_width_injective M L w n (hz.trans (map_zero _).symm)
    rw [hx0]
    exact map_zero ((fullBarWidthDirected M L w).intoColimit n).f
  · intro y
    obtain ⟨n, hn⟩ := fullBarInclusion_eventually_range M L w y
    obtain ⟨x, hx⟩ := hn n le_rfl
    exact ⟨((fullBarWidthDirected M L w).intoColimit n).f x,
      (fullBarWidthColimitMap_intoColimit M L w n x).trans hx⟩

/-- The filtered colimit of full width stages is quasi-isomorphic to `barTensor M L`. -/
theorem fullBarWidthColimitMap_quasiIso :
    (fullBarWidthColimitMap M L w).QuasiIso :=
  (fullBarWidthColimitMap M L w).quasiIso_of_bijective
    (fullBarWidthColimitMap_bijective M L w)

/-- Linear equivalence identifying the colimit of full-width stage cohomologies with
`(barTensor M L).H`. -/
def fullBarWidthColimitCohomologyEquiv :
    Module.DirectLimit (fun n => (fullBar (fun c => w c ≤ n) M L).H)
        (fun _ _ hij => (fullBarMap M L (fun _ hc => hc.trans hij)).mapH) ≃ₗ[k]
      (barTensor M L).H :=
  (directedColimitCohomologyEquiv (fullBarWidthDirected M L w)).trans
    (mapHEquivOfQuasiIso (fullBarWidthColimitMap_quasiIso M L w))

/-- Every cohomology class of `barTensor M L` originates from some finite width stage. -/
theorem barTensor_exists_width_stage (η : (barTensor M L).H) :
    ∃ (n : ℕ) (ξ : (fullBar (fun c => w c ≤ n) M L).H),
      (fullBarInclusion (fun c => w c ≤ n) M L).mapH ξ = η := by
  obtain ⟨ζ, rfl⟩ := (fullBarWidthColimitMap_quasiIso M L w).2 η
  obtain ⟨n, ξ, rfl⟩ := (fullBarWidthDirected M L w).exists_intoColimit_mapH ζ
  refine ⟨n, ξ, ?_⟩
  have hsq := mapH_square_of_chain
    (f₁ := (fullBarWidthDirected M L w).intoColimit n)
    (g₁ := fullBarWidthColimitMap M L w)
    (f₂ := GComplex.Hom.id _)
    (g₂ := fullBarInclusion (fun c => w c ≤ n) M L)
    (fullBarWidthColimitMap_intoColimit M L w n) ξ
  rw [GComplex.Hom.mapH_id] at hsq
  exact hsq.symm

/-- A cohomology class of a finite width stage vanishes in `barTensor M L` iff it vanishes in
some larger finite width stage. -/
theorem barTensor_width_mapH_eq_zero_iff (n : ℕ)
    (ξ : (fullBar (fun c => w c ≤ n) M L).H) :
    (fullBarInclusion (fun c => w c ≤ n) M L).mapH ξ = 0 ↔
      ∃ (m : ℕ) (h : n ≤ m), (fullBarMap M L (fun _ hc => hc.trans h)).mapH ξ = 0 := by
  have hsq : (fullBarInclusion (fun c => w c ≤ n) M L).mapH ξ =
      (fullBarWidthColimitMap M L w).mapH
        (((fullBarWidthDirected M L w).intoColimit n).mapH ξ) := by
    have h := mapH_square_of_chain
      (f₁ := (fullBarWidthDirected M L w).intoColimit n)
      (g₁ := fullBarWidthColimitMap M L w)
      (f₂ := GComplex.Hom.id _)
      (g₂ := fullBarInclusion (fun c => w c ≤ n) M L)
      (fullBarWidthColimitMap_intoColimit M L w n) ξ
    rw [GComplex.Hom.mapH_id] at h
    exact h.symm
  rw [hsq]
  constructor
  · intro h0
    have h1 : ((fullBarWidthDirected M L w).intoColimit n).mapH ξ = 0 :=
      (fullBarWidthColimitMap_quasiIso M L w).1 (h0.trans (map_zero _).symm)
    exact ((fullBarWidthDirected M L w).intoColimit_mapH_eq_zero_iff n ξ).mp h1
  · intro h1
    have h2 : ((fullBarWidthDirected M L w).intoColimit n).mapH ξ = 0 :=
      ((fullBarWidthDirected M L w).intoColimit_mapH_eq_zero_iff n ξ).mpr h1
    rw [h2, map_zero]

/-- If every full width stage satisfies `CohGE d`, then `barTensor M L` satisfies `CohGE d`. -/
theorem barTensor_cohGE_of_fullBarWidth {d : ℤ}
    (hstages : ∀ n : ℕ, (fullBar (fun c => w c ≤ n) M L).CohGE d) :
    (barTensor M L).CohGE d :=
  (cohGE_iff_of_quasiIso (fullBarWidthColimitMap_quasiIso M L w) d).mp
    (directedColimit_cohGE_of_stages (fullBarWidthDirected M L w) hstages)

/-- If every full width stage is acyclic, then `barTensor M L` is acyclic. -/
theorem barTensor_acyclic_of_fullBarWidth
    (hstages : ∀ n : ℕ, (fullBar (fun c => w c ≤ n) M L).Acyclic) :
    (barTensor M L).Acyclic :=
  (acyclic_iff_of_quasiIso (fullBarWidthColimitMap_quasiIso M L w)).mp
    (directedColimit_acyclic_of_stages (fullBarWidthDirected M L w) hstages)

/-- Each full width subcomplex has the exact same `CohGE` bounds as the corresponding
restricted bar `fullBar`. -/
theorem fullBarWidthSubcomplex_cohGE_iff (n : ℕ) (d : ℤ) :
    (fullBarWidthSubcomplex M L w n).complex.CohGE d ↔
      (fullBar (fun c => w c ≤ n) M L).CohGE d :=
  (cohGE_iff_of_quasiIso (fullBarToWidthSubcomplex_quasiIso M L w n) d).symm

/-- Each full width subcomplex has the same acyclicity as the corresponding restricted bar. -/
theorem fullBarWidthSubcomplex_acyclic_iff (n : ℕ) :
    (fullBarWidthSubcomplex M L w n).complex.Acyclic ↔
      (fullBar (fun c => w c ≤ n) M L).Acyclic :=
  (acyclic_iff_of_quasiIso (fullBarToWidthSubcomplex_quasiIso M L w n)).symm

end FullBarDirected

/-! ### Part 1C: Endomorphism telescope fractions, functoriality & cone maps
(`EndTelescopeFractions` × `EndTelescopeMaps` × `CofiberMap`) -/

section EndTelescopeCalculus

variable {A B D : GComplex k}

/-- The inverted endomorphism `telescopeEnd f` is a quasi-isomorphism. -/
theorem telescopeEnd_quasiIso (f : GComplex.Hom A A) : (telescopeEnd f).QuasiIso :=
  telescopeEnd_mapH_bijective f

/-- The automorphism of telescope cohomology induced by `telescopeEnd f`. -/
def telescopeEndEquiv (f : GComplex.Hom A A) :
    (endTelescope f).colimit.H ≃ₗ[k] (endTelescope f).colimit.H :=
  mapHEquivOfQuasiIso (telescopeEnd_quasiIso f)

/-- Every power of `(telescopeEnd f).mapH` is bijective on telescope cohomology. -/
theorem telescopeEnd_pow_mapH_bijective (f : GComplex.Hom A A) (n : ℕ) :
    Function.Bijective ((telescopeEnd f).mapH ^ n) := by
  have hb := (telescopeEnd_mapH_bijective f).iterate n
  rwa [← FunLike.coe_pow_eq_iterate] at hb

/-- Two stage-`i` classes have the same image in the telescope iff some power of `f` identifies
them. -/
theorem telescopeIncl_mapH_eq_iff (f : GComplex.Hom A A) (i : ℕ) (ξ η : A.H) :
    (telescopeIncl f i).mapH ξ = (telescopeIncl f i).mapH η ↔
      ∃ n : ℕ, (f.mapH ^ n) ξ = (f.mapH ^ n) η := by
  rw [← sub_eq_zero, ← map_sub, telescopeIncl_mapH_eq_zero_iff]
  refine exists_congr fun n => ?_
  rw [map_sub, sub_eq_zero]

/-- Insertion at stage `i` is injective on cohomology iff `f.mapH` has no cohomology torsion. -/
theorem telescopeIncl_mapH_injective_iff (f : GComplex.Hom A A) (i : ℕ) :
    Function.Injective (telescopeIncl f i).mapH ↔
      ∀ ξ : A.H, (∃ n : ℕ, (f.mapH ^ n) ξ = 0) → ξ = 0 := by
  rw [injective_iff_map_eq_zero]
  refine forall_congr' fun ξ => ?_
  rw [telescopeIncl_mapH_eq_zero_iff]

/-- Insertion at ANY stage `i : ℕ` is a quasi-isomorphism iff `f.mapH` is already bijective. -/
theorem telescopeIncl_quasiIso_iff (f : GComplex.Hom A A) (i : ℕ) :
    (telescopeIncl f i).QuasiIso ↔ Function.Bijective f.mapH := by
  have hcomp : ((telescopeEnd f).mapH ^ i) ∘ (telescopeIncl f i).mapH =
      (telescopeIncl f 0).mapH :=
    funext fun ξ => telescopeEnd_mapH_pow_incl f i ξ
  have h0 : (telescopeIncl f i).QuasiIso ↔ (telescopeIncl f 0).QuasiIso := by
    rw [GComplex.Hom.QuasiIso, GComplex.Hom.QuasiIso, ← hcomp]
    exact (Function.Bijective.of_comp_iff' (telescopeEnd_pow_mapH_bijective f i)
      (telescopeIncl f i).mapH).symm
  exact h0.trans (telescopeIncl_zero_quasiIso_iff f)

/-- If `A` satisfies `CohGE d`, then its endomorphism telescope satisfies `CohGE d`. -/
theorem telescope_cohGE_of_cohGE (f : GComplex.Hom A A) {d : ℤ} (hA : A.CohGE d) :
    (endTelescope f).colimit.CohGE d :=
  directedColimit_cohGE_of_stages (endTelescope f) (fun _ => hA)

/-- Every homogeneous class of bidegree `(h, q)` in the telescope lifts to a homogeneous class of
the same bidegree at some finite stage. -/
theorem telescope_hdeg_exists_stage (f : GComplex.Hom A A) {h q : ℤ}
    {η : (endTelescope f).colimit.H} (hη : η ∈ (endTelescope f).colimit.Hdeg h q) :
    ∃ (i : ℕ) (ξ : A.H), ξ ∈ A.Hdeg h q ∧ (telescopeIncl f i).mapH ξ = η :=
  directedColimit_hdeg_exists_stage (endTelescope f) hη

/-- An endomorphism telescope is acyclic iff `f.mapH` is locally nilpotent on `A.H`. -/
theorem telescope_acyclic_iff_locallyNilpotent (f : GComplex.Hom A A) :
    (endTelescope f).colimit.Acyclic ↔ ∀ ξ : A.H, ∃ n : ℕ, (f.mapH ^ n) ξ = 0 := by
  rw [acyclic_iff_subsingleton_H]
  constructor
  · intro hsub ξ
    have h0 : (telescopeIncl f 0).mapH ξ = 0 := Subsingleton.elim _ 0
    exact (telescopeIncl_mapH_eq_zero_iff f 0 ξ).mp h0
  · intro hnil
    refine ⟨fun η₁ η₂ => ?_⟩
    suffices ∀ η : (endTelescope f).colimit.H, η = 0 from
      (this η₁).trans (this η₂).symm
    intro η
    obtain ⟨i, ξ, rfl⟩ := exists_telescopeIncl_mapH f η
    exact (telescopeIncl_mapH_eq_zero_iff f i ξ).mpr (hnil ξ)

/-- If some power `f.iter n` is null-homotopic, the endomorphism telescope is acyclic. -/
theorem telescope_acyclic_of_nullHomotopy_pow (f : GComplex.Hom A A) {n : ℕ}
    (hnull : (f.iter n).NullHomotopy) : (endTelescope f).colimit.Acyclic := by
  rw [telescope_acyclic_iff_locallyNilpotent]
  intro ξ
  refine ⟨n, ?_⟩
  rw [← GComplex.Hom.iter_mapH, hnull.mapH_eq_zero, LinearMap.zero_apply]

/-- Explicit `k[X]`-linear equivalence between the localized module
`LocalizedModule (Submonoid.powers X) (AEval' f.mapH)` and `AEval' (telescopeEnd f).mapH`. -/
def telescopeFractionEquiv (f : GComplex.Hom A A) :
    LocalizedModule (Submonoid.powers (X : k[X])) (AEval' f.mapH) ≃ₗ[k[X]]
      AEval' (telescopeEnd f).mapH := by
  have := isLocalizedModule_telescope f
  exact IsLocalizedModule.iso (Submonoid.powers (X : k[X])) (telescopeFractionMap f)

/-- Under `telescopeFractionEquiv`, `mk (AEval'.of f.mapH ξ) 1` maps to stage-zero insertion. -/
theorem telescopeFractionEquiv_mk_one (f : GComplex.Hom A A) (ξ : A.H) :
    telescopeFractionEquiv f
        (LocalizedModule.mk (AEval'.of f.mapH ξ) 1) =
      AEval'.of (telescopeEnd f).mapH ((telescopeIncl f 0).mapH ξ) := by
  have := isLocalizedModule_telescope f
  have hsymm : (telescopeFractionEquiv f).symm
      (AEval'.of (telescopeEnd f).mapH ((telescopeIncl f 0).mapH ξ)) =
      LocalizedModule.mk (AEval'.of f.mapH ξ) 1 := by
    rw [← telescopeFractionMap_of]
    exact IsLocalizedModule.iso_symm_apply' (Submonoid.powers (X : k[X]))
      (telescopeFractionMap f) _ (AEval'.of f.mapH ξ) 1 (one_smul _ _)
  rw [← hsymm, LinearEquiv.apply_symm_apply]

/-- Pointwise equal intertwining maps induce pointwise equal telescope maps. -/
theorem telescopeMap_congr {f : GComplex.Hom A A} {g : GComplex.Hom B B}
    {φ ψ : GComplex.Hom A B}
    (hφ : ∀ x, φ.f (f.f x) = g.f (φ.f x))
    (hψ : ∀ x, ψ.f (f.f x) = g.f (ψ.f x))
    (heq : ∀ x, φ.f x = ψ.f x) (z : (endTelescope f).colimit.V) :
    (telescopeMap φ hφ).f z = (telescopeMap ψ hψ).f z := by
  obtain ⟨i, x, rfl⟩ := Module.DirectLimit.exists_of
    (show Module.DirectLimit (fun i => ((endTelescope f).stage i).V)
      (fun i j h => ((endTelescope f).transition i j h).f) from z)
  change (telescopeMap φ hφ).f ((telescopeIncl f i).f x) =
    (telescopeMap ψ hψ).f ((telescopeIncl f i).f x)
  rw [telescopeMap_incl, telescopeMap_incl, heq]

/-- Telescope map of the identity is a quasi-isomorphism. -/
theorem telescopeMap_id_quasiIso (f : GComplex.Hom A A) :
    (telescopeMap (GComplex.Hom.id A) (f := f) (g := f) (fun _ => rfl)).QuasiIso :=
  (quasiIso_congr (telescopeMap_id (f := f))).mpr (quasiIso_id _)

/-- Composition of telescope quasi-isomorphisms is a quasi-isomorphism. -/
theorem telescopeMap_comp_quasiIso {f : GComplex.Hom A A} {g : GComplex.Hom B B}
    {e : GComplex.Hom D D} {φ : GComplex.Hom A B} {ψ : GComplex.Hom B D}
    (hφ : ∀ x, φ.f (f.f x) = g.f (φ.f x))
    (hψ : ∀ y, ψ.f (g.f y) = e.f (ψ.f y))
    (hqφ : (telescopeMap φ hφ).QuasiIso) (hqψ : (telescopeMap ψ hψ).QuasiIso) :
    (telescopeMap (ψ.comp φ)
      (fun x => (congrArg ψ.f (hφ x)).trans (hψ (φ.f x)))).QuasiIso :=
  (quasiIso_congr (telescopeMap_comp ψ φ hψ hφ)).mpr (quasiIso_comp hqφ hqψ)

/-- Two-out-of-three on the left for telescope maps. -/
theorem telescopeMap_quasiIso_of_comp_left {f : GComplex.Hom A A} {g : GComplex.Hom B B}
    {e : GComplex.Hom D D} {φ : GComplex.Hom A B} {ψ : GComplex.Hom B D}
    (hφ : ∀ x, φ.f (f.f x) = g.f (φ.f x))
    (hψ : ∀ y, ψ.f (g.f y) = e.f (ψ.f y))
    (hcomp : (telescopeMap (ψ.comp φ)
      (fun x => (congrArg ψ.f (hφ x)).trans (hψ (φ.f x)))).QuasiIso)
    (hqφ : (telescopeMap φ hφ).QuasiIso) :
    (telescopeMap ψ hψ).QuasiIso :=
  quasiIso_of_comp_left ((quasiIso_congr (telescopeMap_comp ψ φ hψ hφ)).mp hcomp) hqφ

/-- Two-out-of-three on the right for telescope maps. -/
theorem telescopeMap_quasiIso_of_comp_right {f : GComplex.Hom A A} {g : GComplex.Hom B B}
    {e : GComplex.Hom D D} {φ : GComplex.Hom A B} {ψ : GComplex.Hom B D}
    (hφ : ∀ x, φ.f (f.f x) = g.f (φ.f x))
    (hψ : ∀ y, ψ.f (g.f y) = e.f (ψ.f y))
    (hcomp : (telescopeMap (ψ.comp φ)
      (fun x => (congrArg ψ.f (hφ x)).trans (hψ (φ.f x)))).QuasiIso)
    (hqψ : (telescopeMap ψ hψ).QuasiIso) :
    (telescopeMap φ hφ).QuasiIso :=
  quasiIso_of_comp_right ((quasiIso_congr (telescopeMap_comp ψ φ hψ hφ)).mp hcomp) hqψ

/-- Telescope maps commute with all powers of `telescopeEnd` on cohomology. -/
theorem telescopeMap_mapH_pow_telescopeEnd {f : GComplex.Hom A A} {g : GComplex.Hom B B}
    (φ : GComplex.Hom A B) (h : ∀ x, φ.f (f.f x) = g.f (φ.f x))
    (n : ℕ) (η : (endTelescope f).colimit.H) :
    (telescopeMap φ h).mapH (((telescopeEnd f).mapH ^ n) η) =
      ((telescopeEnd g).mapH ^ n) ((telescopeMap φ h).mapH η) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp,
      telescopeMap_mapH_telescopeEnd, ih]

/-- The induced endomorphism `(a, b) ↦ (f a, g b)` on `GComplex.cone φ` whenever `φ` intertwines
`f` and `g`. -/
def coneEnd {φ : GComplex.Hom A B} (f : GComplex.Hom A A) (g : GComplex.Hom B B)
    (h : ∀ a, φ.f (f.f a) = g.f (φ.f a)) :
    GComplex.Hom (GComplex.cone φ) (GComplex.cone φ) where
  f := LinearMap.prodMap f.f g.f
  comm := LinearMap.ext fun ⟨a, b⟩ => by
    change LinearMap.prodMap f.f g.f ((GComplex.cone φ).d ((a, b) : A.V × B.V)) =
      (GComplex.cone φ).d ((f.f a, g.f b) : A.V × B.V)
    rw [GComplex.cone_d_apply, GComplex.cone_d_apply, LinearMap.prodMap_apply, map_neg, map_add,
      f.comm_apply, g.comm_apply, h]
  deg_le _ _ _ hx := ⟨f.deg_le _ _ hx.1, g.deg_le _ _ hx.2⟩

/-- `coneMap` intertwines `coneEnd` whenever `v` intertwines `g` and `g'`. -/
theorem coneMap_intertwine_coneEnd {B' : GComplex k}
    (φ : GComplex.Hom A B) (ψ : GComplex.Hom A B') (v : GComplex.Hom B B')
    (hvφ : ∀ a, v.f (φ.f a) = ψ.f a)
    (f : GComplex.Hom A A) (g : GComplex.Hom B B) (g' : GComplex.Hom B' B')
    (hφ : ∀ a, φ.f (f.f a) = g.f (φ.f a))
    (hψ : ∀ a, ψ.f (f.f a) = g'.f (ψ.f a))
    (hv : ∀ b, v.f (g.f b) = g'.f (v.f b))
    (x : (GComplex.cone φ).V) :
    (GComplex.coneMap φ ψ v hvφ).f ((coneEnd f g hφ).f x) =
      (coneEnd f g' hψ).f ((GComplex.coneMap φ ψ v hvφ).f x) := by
  obtain ⟨a, b⟩ := x
  change ((f.f a, v.f (g.f b)) : A.V × B'.V) = ((f.f a, g'.f (v.f b)) : A.V × B'.V)
  rw [hv b]

/-- Combining `CofiberMap.coneMap_quasiIso` with `EndTelescopeMaps`: a quasi-isomorphism `v`
intertwining end actions induces a quasi-isomorphism on the telescopes of the cones. -/
theorem telescopeMap_coneMap_quasiIso {B' : GComplex k}
    (φ : GComplex.Hom A B) (ψ : GComplex.Hom A B') (v : GComplex.Hom B B')
    (hvφ : ∀ a, v.f (φ.f a) = ψ.f a)
    (f : GComplex.Hom A A) (g : GComplex.Hom B B) (g' : GComplex.Hom B' B')
    (hφ : ∀ a, φ.f (f.f a) = g.f (φ.f a))
    (hψ : ∀ a, ψ.f (f.f a) = g'.f (ψ.f a))
    (hv : ∀ b, v.f (g.f b) = g'.f (v.f b))
    (hqv : v.QuasiIso) :
    (telescopeMap (GComplex.coneMap φ ψ v hvφ)
      (coneMap_intertwine_coneEnd φ ψ v hvφ f g g' hφ hψ hv)).QuasiIso :=
  telescopeMap_quasiIso_of_quasiIso _ _ (GComplex.coneMap_quasiIso φ ψ v hvφ hqv)

end EndTelescopeCalculus

/-! ### Part 1D: Bundled Directed-Colimit, Full-Width & Endomorphism-Telescope Package -/

/-- Bundled interface uniting `DirectedComplex`, `FullBar`, `EndTelescopeFractions`,
`EndTelescopeMaps`, `DGCat`, and `CofiberMap`. -/
structure DirectedTelescopeWidthPackage {C : DGCat k} (M : C.RightModule) (L : C.LeftModule)
    (w : C.Obj → ℕ) {A B : GComplex k} (f : GComplex.Hom A A) (g : GComplex.Hom B B)
    (φ : GComplex.Hom A B) (hφ : ∀ x, φ.f (f.f x) = g.f (φ.f x)) where
  /-- Linear equivalence identifying the colimit of full-width cohomologies with
  `(barTensor M L).H`. -/
  widthColimitEquiv :
    Module.DirectLimit (fun n => (fullBar (fun c => w c ≤ n) M L).H)
        (fun _ _ hij => (fullBarMap M L (fun _ hc => hc.trans hij)).mapH) ≃ₗ[k]
      (barTensor M L).H
  /-- Linear automorphism of telescope cohomology induced by `telescopeEnd f`. -/
  endAut : (endTelescope f).colimit.H ≃ₗ[k] (endTelescope f).colimit.H
  /-- Fraction-module equivalence for the endomorphism telescope. -/
  fractionEquiv :
    LocalizedModule (Submonoid.powers (X : k[X])) (AEval' f.mapH) ≃ₗ[k[X]]
      AEval' (telescopeEnd f).mapH
  /-- The colimit of full-width bar stages maps bijectively onto `barTensor M L`. -/
  widthColimitBijective : Function.Bijective (fullBarWidthColimitMap M L w).f
  /-- The colimit of full-width bar stages is quasi-isomorphic to `barTensor M L`. -/
  widthColimitQuasiIso : (fullBarWidthColimitMap M L w).QuasiIso
  /-- Every cohomology class of `barTensor M L` originates from a finite width stage. -/
  widthExistsStage : ∀ η : (barTensor M L).H,
    ∃ (n : ℕ) (ξ : (fullBar (fun c => w c ≤ n) M L).H),
      (fullBarInclusion (fun c => w c ≤ n) M L).mapH ξ = η
  /-- The inverted end action `telescopeEnd f` is a quasi-isomorphism. -/
  telescopeEndQuasiIso : (telescopeEnd f).QuasiIso
  /-- The cohomology of `endTelescope f` is the localization of `H(A)` at powers of `f`. -/
  isLocalized : IsLocalizedModule (Submonoid.powers (X : k[X])) (telescopeFractionMap f)
  /-- Every telescope class is a fraction `ξ / fⁿ`. -/
  existsFraction : ∀ η : (endTelescope f).colimit.H,
    ∃ (n : ℕ) (ξ : A.H), ((telescopeEnd f).mapH ^ n) η = (telescopeIncl f 0).mapH ξ
  /-- Local quasi-isomorphism criterion for `telescopeMap φ hφ`. -/
  telescopeMapQuasiIsoIff :
    (telescopeMap φ hφ).QuasiIso ↔
      (∀ ξ : A.H, φ.mapH ξ = 0 → ∃ n : ℕ, (f.mapH ^ n) ξ = 0) ∧
        ∀ η : B.H, ∃ (n : ℕ) (ξ : A.H), (g.mapH ^ n) η = φ.mapH ξ
  /-- Stage-`i` insertion is a quasi-isomorphism iff `f.mapH` is bijective. -/
  stageInclQuasiIsoIff : ∀ i : ℕ, (telescopeIncl f i).QuasiIso ↔ Function.Bijective f.mapH
  /-- Acyclicity of `endTelescope f` is equivalent to local nilpotence of `f.mapH`. -/
  acyclicIffLocallyNilpotent :
    (endTelescope f).colimit.Acyclic ↔ ∀ ξ : A.H, ∃ n : ℕ, (f.mapH ^ n) ξ = 0

/-- Canonical constructor for `DirectedTelescopeWidthPackage`. -/
def buildDirectedTelescopeWidthPackage {C : DGCat k} (M : C.RightModule) (L : C.LeftModule)
    (w : C.Obj → ℕ) {A B : GComplex k} (f : GComplex.Hom A A) (g : GComplex.Hom B B)
    (φ : GComplex.Hom A B) (hφ : ∀ x, φ.f (f.f x) = g.f (φ.f x)) :
    DirectedTelescopeWidthPackage M L w f g φ hφ where
  widthColimitEquiv := fullBarWidthColimitCohomologyEquiv M L w
  endAut := telescopeEndEquiv f
  fractionEquiv := telescopeFractionEquiv f
  widthColimitBijective := fullBarWidthColimitMap_bijective M L w
  widthColimitQuasiIso := fullBarWidthColimitMap_quasiIso M L w
  widthExistsStage := barTensor_exists_width_stage M L w
  telescopeEndQuasiIso := telescopeEnd_quasiIso f
  isLocalized := isLocalizedModule_telescope f
  existsFraction := telescope_exists_fraction f
  telescopeMapQuasiIsoIff := telescopeMap_quasiIso_iff φ hφ
  stageInclQuasiIsoIff := telescopeIncl_quasiIso_iff f
  acyclicIffLocallyNilpotent := telescope_acyclic_iff_locallyNilpotent f

end DirectedTelescopeWidth

/-! ## Section 2: Bar Chain Sections, Higher Bar Chains, Module Reassociation & Cofibers -/

section BarSectionHigherAssocCofiber

/-! ### Part 2A: Length-zero bar pairings and algebra dg categories (`DGCat`) -/

section LengthZeroBarAlgebra

variable {k : Type} [CommRing k] {C : DGCat k}

/-- Length-zero bar inclusion is injective on chains. -/
theorem barLayerIncl_zero_injective (M : C.RightModule) (L : C.LeftModule) :
    Function.Injective (barLayerIncl M L 0) :=
  DirectSum.of_injective 0

/-- A length-zero chain is closed in `barTensor M L` iff it is internally closed in
`barLayer M L 0`. -/
theorem barLayerIncl_zero_closed_iff (M : C.RightModule) (L : C.LeftModule)
    (x : (barLayer M L 0).V) :
    (barTensor M L).d (barLayerIncl M L 0 x) = 0 ↔ (barLayer M L 0).d x = 0 := by
  rw [barTensor_d_layerIncl_zero]
  exact ⟨fun h => barLayerIncl_zero_injective M L (h.trans (map_zero _).symm),
    fun h => by rw [h, map_zero]⟩

/-- The length-zero pairing of two cocycles is a cocycle in `barTensor M L`. -/
theorem barPair_tmul_closed (M : C.RightModule) (L : C.LeftModule) (c : C.Obj)
    {m : (M.obj c).V} {x : (L.obj c).V} (hm : (M.obj c).d m = 0) (hx : (L.obj c).d x = 0) :
    (barTensor M L).d ((barPair M L c).f (m ⊗ₜ[k] x)) = 0 := by
  rw [← (barPair M L c).comm_apply, GComplex.tensor_d_tmul, hm, hx,
    TensorProduct.zero_tmul, TensorProduct.tmul_zero, add_zero]
  exact map_zero (barPair M L c).f

/-- Evaluating `barPairWith` recovers `barPair` on the pure tensor `m ⊗ x`. -/
theorem barPairWith_apply (M : C.RightModule) (L : C.LeftModule) (c : C.Obj)
    (x : (L.obj c).V) (hx : (L.obj c).d x = 0) (hdeg : x ∈ (L.obj c).deg 0 0)
    (m : (M.obj c).V) :
    (barPairWith M L c x hx hdeg).f m = (barPair M L c).f (m ⊗ₜ[k] x) :=
  rfl

/-- `barClass` is additive in the right-module cocycle. -/
theorem barClass_add_left (M : C.RightModule) (L : C.LeftModule) (c : C.Obj)
    (m₁ m₂ : (M.obj c).V) (x : (L.obj c).V)
    (hm₁ : (M.obj c).d m₁ = 0) (hm₂ : (M.obj c).d m₂ = 0)
    (hx : (L.obj c).d x = 0) (hdeg : x ∈ (L.obj c).deg 0 0) :
    barClass M L c (m₁ + m₂) x (by rw [map_add, hm₁, hm₂, add_zero]) hx hdeg =
      barClass M L c m₁ x hm₁ hx hdeg + barClass M L c m₂ x hm₂ hx hdeg := by
  simp only [barClass]
  rw [← map_add]
  congr 1

/-- `barClass` is `k`-linear in the right-module cocycle. -/
theorem barClass_smul_left (M : C.RightModule) (L : C.LeftModule) (c : C.Obj)
    (r : k) (m : (M.obj c).V) (x : (L.obj c).V)
    (hm : (M.obj c).d m = 0) (hx : (L.obj c).d x = 0) (hdeg : x ∈ (L.obj c).deg 0 0) :
    barClass M L c (r • m) x (by rw [map_smul, hm, smul_zero]) hx hdeg =
      r • barClass M L c m x hm hx hdeg := by
  simp only [barClass]
  rw [← map_smul]
  congr 1

/-- Pairing a coboundary on the right with a closed element yields zero `barClass`. -/
theorem barClass_eq_zero_of_left_primitive (M : C.RightModule) (L : C.LeftModule) (c : C.Obj)
    (m : (M.obj c).V) (x : (L.obj c).V) (hm : (M.obj c).d m = 0)
    (hx : (L.obj c).d x = 0) (hdeg : x ∈ (L.obj c).deg 0 0)
    (hprim : ∃ w, (M.obj c).d w = m) :
    barClass M L c m x hm hx hdeg = 0 := by
  rw [barClass, ((M.obj c).cls_eq_zero_iff_exists m hm).mpr hprim, map_zero]

/-- Pairing any cocycle with a coboundary on the left yields zero `barClass`
(via `RegularModule.barPairWith_mapH_eq_zero_of_primitive`). -/
theorem barClass_eq_zero_of_right_primitive (M : C.RightModule) (L : C.LeftModule) (c : C.Obj)
    (m : (M.obj c).V) (x : (L.obj c).V) (hm : (M.obj c).d m = 0)
    (hx : (L.obj c).d x = 0) (hdeg : x ∈ (L.obj c).deg 0 0)
    (hprim : ∃ w, (L.obj c).d w = x) :
    barClass M L c m x hm hx hdeg = 0 :=
  barPairWith_mapH_eq_zero_of_primitive M L c x hx hdeg hprim ((M.obj c).cls m hm)

/-- Naturality of `barPairWith` with respect to left module maps `barMap`. -/
theorem barMap_barPairWith (M : C.RightModule) {L L' : C.LeftModule} (φ : L.Hom L') (c : C.Obj)
    (x : (L.obj c).V) (hx : (L.obj c).d x = 0) (hdeg : x ∈ (L.obj c).deg 0 0)
    (m : (M.obj c).V) :
    (barMap M φ).f ((barPairWith M L c x hx hdeg).f m) =
      (barPairWith M L' c ((φ.app c).f x) ((φ.app c).map_closed hx)
        ((φ.app c).deg_le 0 0 hdeg)).f m :=
  barMap_pair M φ c m x

/-- Naturality of `barClass` under left module maps `barMap`. -/
theorem barMap_barClass (M : C.RightModule) {L L' : C.LeftModule} (φ : L.Hom L') (c : C.Obj)
    (m : (M.obj c).V) (x : (L.obj c).V) (hm : (M.obj c).d m = 0)
    (hx : (L.obj c).d x = 0) (hdeg : x ∈ (L.obj c).deg 0 0) :
    (barMap M φ).mapH (barClass M L c m x hm hx hdeg) =
      barClass M L' c m ((φ.app c).f x) hm ((φ.app c).map_closed hx)
        ((φ.app c).deg_le 0 0 hdeg) := by
  simp only [barClass]
  rw [← GComplex.Hom.mapH_comp]
  exact GComplex.Hom.mapH_congr (barMap_barPairWith M φ c x hx hdeg) ((M.obj c).cls m hm)

/-- Naturality of `barPairWith` with respect to right module maps `barMapRight`. -/
theorem barMapRight_barPairWith {M M' : C.RightModule} (φ : M.Hom M') (L : C.LeftModule)
    (c : C.Obj) (x : (L.obj c).V) (hx : (L.obj c).d x = 0) (hdeg : x ∈ (L.obj c).deg 0 0)
    (m : (M.obj c).V) :
    (barMapRight φ L).f ((barPairWith M L c x hx hdeg).f m) =
      (barPairWith M' L c x hx hdeg).f ((φ.app c).f m) :=
  barMapRight_pair φ L c m x

/-- Naturality of `barClass` under right module maps `barMapRight`. -/
theorem barMapRight_barClass {M M' : C.RightModule} (φ : M.Hom M') (L : C.LeftModule)
    (c : C.Obj) (m : (M.obj c).V) (x : (L.obj c).V) (hm : (M.obj c).d m = 0)
    (hx : (L.obj c).d x = 0) (hdeg : x ∈ (L.obj c).deg 0 0) :
    (barMapRight φ L).mapH (barClass M L c m x hm hx hdeg) =
      barClass M' L c ((φ.app c).f m) x ((φ.app c).map_closed hm) hx hdeg := by
  simp only [barClass]
  rw [← GComplex.Hom.mapH_comp, ← GComplex.Hom.mapH_cls (φ.app c) m hm]
  have hcomp : ((barMapRight φ L).comp (barPairWith M L c x hx hdeg)).mapH ((M.obj c).cls m hm) =
      ((barPairWith M' L c x hx hdeg).comp (φ.app c)).mapH ((M.obj c).cls m hm) :=
    GComplex.Hom.mapH_congr (barMapRight_barPairWith φ L c x hx hdeg) ((M.obj c).cls m hm)
  exact hcomp.trans (GComplex.Hom.mapH_comp _ _ _)

/-- The Hom complex of `DGCat.ofAlgebra A` has zero differential. -/
theorem ofAlgebra_hom_d_zero (A : Type) [Ring A] [Algebra k A] :
    ((DGCat.ofAlgebra (k := k) A).Hom () ()).d = 0 :=
  rfl

/-- The Hom complex of `DGCat.ofAlgebra A` satisfies `CohGE 0`. -/
theorem ofAlgebra_hom_cohGE_zero (A : Type) [Ring A] [Algebra k A] :
    ((DGCat.ofAlgebra (k := k) A).Hom () ()).CohGE 0 := by
  intro m hm
  apply bot_unique
  refine iSup_le fun h => fun ξ hξ => ?_
  obtain ⟨a, ha, hdeg, rfl⟩ := GComplex.exists_cls_of_mem_Hdeg _ hξ
  have hne : ¬ (h = 0 ∧ m - h = 0) := by omega
  have ha0 : a = 0 := GComplex.eq_zero_of_mem_ofModule_deg A hne hdeg
  exact (Submodule.mem_bot k).mpr ((GComplex.cls_eq_zero_iff_exists _ _ ha).mpr ⟨0, ha0.symm⟩)

/-- The regular right module of `DGCat.ofAlgebra A` always satisfies `CohGE 0`. -/
theorem ofAlgebra_coyoneda_cohGE_zero (A : Type) [Ring A] [Algebra k A] :
    ((DGCat.ofAlgebra (k := k) A).coyoneda ()).CohGE 0 :=
  fun _ => ofAlgebra_hom_cohGE_zero (k := k) A

/-- For a nontrivial `k`-algebra `A`, the cohomology class of the identity in `ofAlgebra A` is
nonzero. -/
theorem ofAlgebra_id_cls_ne_zero (A : Type) [Ring A] [Algebra k A] [Nontrivial A] :
    ((DGCat.ofAlgebra (k := k) A).Hom () ()).cls
        ((DGCat.ofAlgebra (k := k) A).id ()) ((DGCat.ofAlgebra (k := k) A).id_closed ()) ≠ 0 := by
  intro h
  obtain ⟨y, hy⟩ := (GComplex.cls_eq_zero_iff_exists _ _ _).mp h
  change (0 : A) = (1 : A) at hy
  exact one_ne_zero hy.symm

end LengthZeroBarAlgebra

/-! ### Part 2B: Graded-to-chain section correction (`BarChainSection`) -/

section BarChainSectionResults

variable {K : Type} [Field K] {A B : GComplex K}

/-- Any chain section produced by `Hom.exists_chain_section_preserving` is automatically a
quasi-isomorphism, inverse to `f` on cohomology. -/
theorem exists_chain_section_quasiIso (f : GComplex.Hom A B) (hf : f.QuasiIso)
    (t : B.V →ₗ[K] A.V) (ht : ∀ x, f.f (t x) = x)
    (htdeg : ∀ h q : ℤ, ∀ x ∈ B.deg h q, t x ∈ A.deg h q) :
    ∃ s : GComplex.Hom B A, s.QuasiIso ∧
      (∀ x, f.f (s.f x) = x) ∧
      (∀ ξ : B.H, f.mapH (s.mapH ξ) = ξ) ∧
      (∀ η : A.H, s.mapH (f.mapH η) = η) ∧
      (∀ x, A.d (t x) = t (B.d x) → s.f x = t x) := by
  obtain ⟨s, hfs, hpres⟩ := f.exists_chain_section_preserving hf t ht htdeg
  have hcomp : (f.comp s).QuasiIso :=
    (quasiIso_congr (f := f.comp s) (g := GComplex.Hom.id B) hfs).mpr (quasiIso_id B)
  have hs : s.QuasiIso := quasiIso_of_comp_right hcomp hf
  have hright : ∀ ξ : B.H, f.mapH (s.mapH ξ) = ξ := mapH_left_inv_of_chain hfs
  have hleft : ∀ η : A.H, s.mapH (f.mapH η) = η := fun η =>
    hf.1 ((hright (f.mapH η)).trans rfl)
  exact ⟨s, hs, hfs, hright, hleft, hpres⟩

/-- A graded section that is already a chain map on a graded subcomplex `S` corrects to a chain
section agreeing with `t` everywhere on `S`. -/
theorem exists_chain_section_preserving_subcomplex (f : GComplex.Hom A B) (hf : f.QuasiIso)
    (t : B.V →ₗ[K] A.V) (ht : ∀ x, f.f (t x) = x)
    (htdeg : ∀ h q : ℤ, ∀ x ∈ B.deg h q, t x ∈ A.deg h q)
    (S : B.Subcomplex) (hS : ∀ x ∈ S.carrier, A.d (t x) = t (B.d x)) :
    ∃ s : GComplex.Hom B A, s.QuasiIso ∧
      (∀ x, f.f (s.f x) = x) ∧ (∀ x ∈ S.carrier, s.f x = t x) := by
  obtain ⟨s, hs, hfs, _, _, hpres⟩ := exists_chain_section_quasiIso f hf t ht htdeg
  exact ⟨s, hs, hfs, fun x hx => hpres x (hS x hx)⟩

/-- Correcting a graded section of a quasi-isomorphism onto `barTensor M L` preserves all
length-zero pairings `barPair M L c` whenever `t` commutes with `d` on length zero. -/
theorem exists_chain_section_barPair_preserving {C : DGCat K}
    (M : C.RightModule) (L : C.LeftModule)
    (f : GComplex.Hom A (barTensor M L)) (hf : f.QuasiIso)
    (t : (barTensor M L).V →ₗ[K] A.V) (ht : ∀ x, f.f (t x) = x)
    (htdeg : ∀ h q : ℤ, ∀ x ∈ (barTensor M L).deg h q, t x ∈ A.deg h q)
    (hzero : ∀ c (m : (M.obj c).V) (x : (L.obj c).V),
      A.d (t ((barPair M L c).f (m ⊗ₜ[K] x))) =
        t ((barTensor M L).d ((barPair M L c).f (m ⊗ₜ[K] x)))) :
    ∃ s : GComplex.Hom (barTensor M L) A, s.QuasiIso ∧
      (∀ x, f.f (s.f x) = x) ∧
      (∀ c (m : (M.obj c).V) (x : (L.obj c).V),
        s.f ((barPair M L c).f (m ⊗ₜ[K] x)) = t ((barPair M L c).f (m ⊗ₜ[K] x))) := by
  obtain ⟨s, hs, hfs, _, _, hpres⟩ := exists_chain_section_quasiIso f hf t ht htdeg
  exact ⟨s, hs, hfs, fun c m x => hpres _ (hzero c m x)⟩

/-- Correcting a graded section of a quasi-isomorphism onto `barTensor M L` preserves the entire
full-subcategory bar `fullBar P M L` whenever `t` is already a chain map on its image. -/
theorem exists_chain_section_fullBar_preserving {C : DGCat K}
    (P : C.Obj → Prop) (M : C.RightModule) (L : C.LeftModule)
    (f : GComplex.Hom A (barTensor M L)) (hf : f.QuasiIso)
    (t : (barTensor M L).V →ₗ[K] A.V) (ht : ∀ x, f.f (t x) = x)
    (htdeg : ∀ h q : ℤ, ∀ x ∈ (barTensor M L).deg h q, t x ∈ A.deg h q)
    (hfull : ∀ y : (fullBar P M L).V,
      A.d (t ((fullBarInclusion P M L).f y)) =
        t ((barTensor M L).d ((fullBarInclusion P M L).f y))) :
    ∃ s : GComplex.Hom (barTensor M L) A, s.QuasiIso ∧
      (∀ x, f.f (s.f x) = x) ∧
      (∀ y : (fullBar P M L).V,
        s.f ((fullBarInclusion P M L).f y) = t ((fullBarInclusion P M L).f y)) := by
  obtain ⟨s, hs, hfs, _, _, hpres⟩ := exists_chain_section_quasiIso f hf t ht htdeg
  exact ⟨s, hs, hfs, fun y => hpres _ (hfull y)⟩

/-- If a chain section `s` of a quasi-isomorphism `f` intertwines end actions `eA` and `eB`,
then `telescopeMap s` is a quasi-isomorphism of endomorphism telescopes. -/
theorem telescopeMap_of_chain_section_quasiIso {eA : GComplex.Hom A A} {eB : GComplex.Hom B B}
    (f : GComplex.Hom A B) (hf : f.QuasiIso) (s : GComplex.Hom B A)
    (hfs : ∀ x, f.f (s.f x) = x)
    (hse : ∀ x, s.f (eB.f x) = eA.f (s.f x)) :
    (telescopeMap s hse).QuasiIso := by
  have hcomp : (f.comp s).QuasiIso :=
    (quasiIso_congr (f := f.comp s) (g := GComplex.Hom.id B) hfs).mpr (quasiIso_id B)
  exact telescopeMap_quasiIso_of_quasiIso s hse (quasiIso_of_comp_right hcomp hf)

end BarChainSectionResults

/-! ### Part 2C: Higher bar endpoint equations & coherent maps (`BarHigherChain`) -/

section BarHigherChainResults

variable {k : Type} [CommRing k] {C : DGCat k}

/-- Pointwise evaluation of `(leftCoherentMap F ... c).chainMap` recovers `BarHigher.realize`. -/
theorem leftCoherentMap_chainMap_apply {L L' : C.LeftModule} (F : BarHigher.Operations L L')
    (hF : BarHigher.DegreeZero F)
    (h₀ : ∀ c, (L'.obj c).d ∘ₗ F 0 c = F 0 c ∘ₗ (L.obj c).d)
    (hstep : ∀ n c, (L'.obj c).d ∘ₗ F (n + 1) c -
      F (n + 1) c ∘ₗ (barT L (n + 1) c).d = BarHigher.endpointResidual F n c)
    (c : C.Obj) (x : CoherentBar.Chains (fun m => barT L m c)) :
    (BarHigher.leftCoherentMap F hF h₀ hstep c).chainMap.f x = BarHigher.realize F c x :=
  LinearMap.congr_fun (BarHigher.leftCoherentMap_f F hF h₀ hstep c) x

/-- Projecting `(leftCoherentMap F ... c).chainMap` from length `n` to length `m` recovers
`BarHigher.entry F n m c`. -/
theorem leftCoherentMap_component {L L' : C.LeftModule} (F : BarHigher.Operations L L')
    (hF : BarHigher.DegreeZero F)
    (h₀ : ∀ c, (L'.obj c).d ∘ₗ F 0 c = F 0 c ∘ₗ (L.obj c).d)
    (hstep : ∀ n c, (L'.obj c).d ∘ₗ F (n + 1) c -
      F (n + 1) c ∘ₗ (barT L (n + 1) c).d = BarHigher.endpointResidual F n c)
    (n m : ℕ) (c : C.Obj) (x : (barT L n c).V) :
    CoherentBar.proj (fun r => barT L' r c) m
        ((BarHigher.leftCoherentMap F hF h₀ hstep c).chainMap.f
          (CoherentBar.incl (fun r => barT L r c) n x)) =
      BarHigher.entry F n m c x := by
  rw [leftCoherentMap_chainMap_apply, BarHigher.realize_component]

/-- `leftCoherentMap` preserves the simplicial length filtration. -/
theorem leftCoherentMap_preserves_length {L L' : C.LeftModule} (F : BarHigher.Operations L L')
    (hF : BarHigher.DegreeZero F)
    (h₀ : ∀ c, (L'.obj c).d ∘ₗ F 0 c = F 0 c ∘ₗ (L.obj c).d)
    (hstep : ∀ n c, (L'.obj c).d ∘ₗ F (n + 1) c -
      F (n + 1) c ∘ₗ (barT L (n + 1) c).d = BarHigher.endpointResidual F n c)
    (c : C.Obj) (n : ℕ) {x : CoherentBar.Chains (fun m => barT L m c)}
    (hx : x ∈ CoherentBar.length (fun m => barT L m c) n) :
    (BarHigher.leftCoherentMap F hF h₀ hstep c).chainMap.f x ∈
      CoherentBar.length (fun m => barT L' m c) n :=
  (BarHigher.leftCoherentMap F hF h₀ hstep c).preserves_length n hx

/-- The unit operation `BarHigher.unit L` satisfies the arity-zero chain equation. -/
theorem unit_h₀ (L : C.LeftModule) (c : C.Obj) :
    (L.obj c).d ∘ₗ BarHigher.unit L 0 c = BarHigher.unit L 0 c ∘ₗ (L.obj c).d :=
  rfl

/-- The unit operation `BarHigher.unit L` satisfies every positive-arity endpoint equation. -/
theorem unit_hstep (L : C.LeftModule) (n : ℕ) (c : C.Obj) :
    (L.obj c).d ∘ₗ BarHigher.unit L (n + 1) c -
        BarHigher.unit L (n + 1) c ∘ₗ (barT L (n + 1) c).d =
      BarHigher.endpointResidual (BarHigher.unit L) n c := by
  change (L.obj c).d ∘ₗ (0 : (barT L (n + 1) c).V →ₗ[k] (L.obj c).V) -
      (0 : (barT L (n + 1) c).V →ₗ[k] (L.obj c).V) ∘ₗ (barT L (n + 1) c).d =
    BarHigher.unit L n c ∘ₗ barFace L n c -
      barFaceZero L c ∘ₗ BarHigher.entry (BarHigher.unit L) (n + 1) 1 c
  rw [LinearMap.comp_zero, LinearMap.zero_comp, sub_self]
  cases n with
  | zero =>
    rw [BarHigher.entry_unit_self 1 c]
    change (0 : (barT L 1 c).V →ₗ[k] (L.obj c).V) =
      LinearMap.id ∘ₗ barFaceZero L c - barFaceZero L c ∘ₗ LinearMap.id
    rw [LinearMap.id_comp, LinearMap.comp_id]
    exact (sub_self (barFaceZero L c)).symm
  | succ m =>
    rw [BarHigher.entry_unit_below (m + 2) 1 (by omega) c]
    change (0 : (barT L (m + 2) c).V →ₗ[k] (L.obj c).V) =
      0 ∘ₗ barFace L (m + 1) c - barFaceZero L c ∘ₗ 0
    simp

/-- `leftCoherentMap` of `BarHigher.unit L` is the identity on chains. -/
theorem leftCoherentMap_unit_apply (L : C.LeftModule) (c : C.Obj)
    (x : CoherentBar.Chains (fun m => barT L m c)) :
    (BarHigher.leftCoherentMap (BarHigher.unit L) (BarHigher.unit_degree L)
        (unit_h₀ L) (unit_hstep L) c).chainMap.f x = x := by
  rw [leftCoherentMap_chainMap_apply]
  exact LinearMap.congr_fun (BarHigher.realize_unit L c) x

/-- `leftCoherentMap` of `BarHigher.unit L` is a quasi-isomorphism. -/
theorem leftCoherentMap_unit_quasiIso (L : C.LeftModule) (c : C.Obj) :
    (BarHigher.leftCoherentMap (BarHigher.unit L) (BarHigher.unit_degree L)
      (unit_h₀ L) (unit_hstep L) c).chainMap.QuasiIso :=
  (quasiIso_congr (leftCoherentMap_unit_apply L c)).mpr (quasiIso_id _)

/-- Substitution of endpoint operations corresponds strictly to composition of
`leftCoherentMap` chain maps. -/
theorem leftCoherentMap_subst_apply {L L' L'' : C.LeftModule}
    (F : BarHigher.Operations L L') (G : BarHigher.Operations L' L'')
    (hF : BarHigher.DegreeZero F) (hG : BarHigher.DegreeZero G)
    (hF₀ : ∀ c, (L'.obj c).d ∘ₗ F 0 c = F 0 c ∘ₗ (L.obj c).d)
    (hFstep : ∀ n c, (L'.obj c).d ∘ₗ F (n + 1) c -
      F (n + 1) c ∘ₗ (barT L (n + 1) c).d = BarHigher.endpointResidual F n c)
    (hG₀ : ∀ c, (L''.obj c).d ∘ₗ G 0 c = G 0 c ∘ₗ (L'.obj c).d)
    (hGstep : ∀ n c, (L''.obj c).d ∘ₗ G (n + 1) c -
      G (n + 1) c ∘ₗ (barT L' (n + 1) c).d = BarHigher.endpointResidual G n c)
    (hGF₀ : ∀ c, (L''.obj c).d ∘ₗ BarHigher.subst G F 0 c =
      BarHigher.subst G F 0 c ∘ₗ (L.obj c).d)
    (hGFstep : ∀ n c, (L''.obj c).d ∘ₗ BarHigher.subst G F (n + 1) c -
      BarHigher.subst G F (n + 1) c ∘ₗ (barT L (n + 1) c).d =
        BarHigher.endpointResidual (BarHigher.subst G F) n c)
    (c : C.Obj) (x : CoherentBar.Chains (fun m => barT L m c)) :
    (BarHigher.leftCoherentMap (BarHigher.subst G F) (BarHigher.degree_subst G F hG hF)
        hGF₀ hGFstep c).chainMap.f x =
      (BarHigher.leftCoherentMap G hG hG₀ hGstep c).chainMap.f
        ((BarHigher.leftCoherentMap F hF hF₀ hFstep c).chainMap.f x) := by
  rw [leftCoherentMap_chainMap_apply, leftCoherentMap_chainMap_apply,
    leftCoherentMap_chainMap_apply]
  exact LinearMap.congr_fun (BarHigher.realize_subst G F c) x

/-- If `G` is a two-sided substitution inverse to `F`, then `(leftCoherentMap F ... c).chainMap`
is a chain isomorphism and hence a quasi-isomorphism. -/
theorem leftCoherentMap_quasiIso_of_subst_inverse {L L' : C.LeftModule}
    (F : BarHigher.Operations L L') (G : BarHigher.Operations L' L)
    (hF : BarHigher.DegreeZero F) (hG : BarHigher.DegreeZero G)
    (hF₀ : ∀ c, (L'.obj c).d ∘ₗ F 0 c = F 0 c ∘ₗ (L.obj c).d)
    (hFstep : ∀ n c, (L'.obj c).d ∘ₗ F (n + 1) c -
      F (n + 1) c ∘ₗ (barT L (n + 1) c).d = BarHigher.endpointResidual F n c)
    (hG₀ : ∀ c, (L.obj c).d ∘ₗ G 0 c = G 0 c ∘ₗ (L'.obj c).d)
    (hGstep : ∀ n c, (L.obj c).d ∘ₗ G (n + 1) c -
      G (n + 1) c ∘ₗ (barT L' (n + 1) c).d = BarHigher.endpointResidual G n c)
    (hGF : BarHigher.subst G F = BarHigher.unit L)
    (hFG : BarHigher.subst F G = BarHigher.unit L') (c : C.Obj) :
    (BarHigher.leftCoherentMap F hF hF₀ hFstep c).chainMap.QuasiIso := by
  have hlinL : BarHigher.realize G c ∘ₗ BarHigher.realize F c = LinearMap.id := by
    rw [← BarHigher.realize_subst, hGF, BarHigher.realize_unit]
  have hlinR : BarHigher.realize F c ∘ₗ BarHigher.realize G c = LinearMap.id := by
    rw [← BarHigher.realize_subst, hFG, BarHigher.realize_unit]
  refine (BarHigher.leftCoherentMap F hF hF₀ hFstep c).chainMap.quasiIso_of_bijective ⟨?_, ?_⟩
  · intro x y hxy
    have hx : (BarHigher.leftCoherentMap G hG hG₀ hGstep c).chainMap.f
        ((BarHigher.leftCoherentMap F hF hF₀ hFstep c).chainMap.f x) = x := by
      rw [leftCoherentMap_chainMap_apply, leftCoherentMap_chainMap_apply]
      exact LinearMap.congr_fun hlinL x
    have hy : (BarHigher.leftCoherentMap G hG hG₀ hGstep c).chainMap.f
        ((BarHigher.leftCoherentMap F hF hF₀ hFstep c).chainMap.f y) = y := by
      rw [leftCoherentMap_chainMap_apply, leftCoherentMap_chainMap_apply]
      exact LinearMap.congr_fun hlinL y
    rw [← hx, hxy, hy]
  · intro y
    refine ⟨(BarHigher.leftCoherentMap G hG hG₀ hGstep c).chainMap.f y, ?_⟩
    rw [leftCoherentMap_chainMap_apply, leftCoherentMap_chainMap_apply]
    exact LinearMap.congr_fun hlinR y

/-- Bridging `BarHigherChain` and `BarChainSection`: over a field, any graded section of a
quasi-isomorphic `leftCoherentMap` corrects to a quasi-isomorphic chain section retaining its
values wherever it commutes with the coherent differential. -/
theorem leftCoherentMap_exists_chain_section {K : Type} [Field K] {D : DGCat K}
    {L L' : D.LeftModule} (F : BarHigher.Operations L L')
    (hF : BarHigher.DegreeZero F)
    (h₀ : ∀ c, (L'.obj c).d ∘ₗ F 0 c = F 0 c ∘ₗ (L.obj c).d)
    (hstep : ∀ n c, (L'.obj c).d ∘ₗ F (n + 1) c -
      F (n + 1) c ∘ₗ (barT L (n + 1) c).d = BarHigher.endpointResidual F n c)
    (c : D.Obj)
    (hq : (BarHigher.leftCoherentMap F hF h₀ hstep c).chainMap.QuasiIso)
    (t : (BarHigher.leftData L' c).complex.V →ₗ[K] (BarHigher.leftData L c).complex.V)
    (ht : ∀ x, (BarHigher.leftCoherentMap F hF h₀ hstep c).chainMap.f (t x) = x)
    (htdeg : ∀ h q : ℤ, ∀ x ∈ (BarHigher.leftData L' c).complex.deg h q,
      t x ∈ (BarHigher.leftData L c).complex.deg h q) :
    ∃ s : GComplex.Hom (BarHigher.leftData L' c).complex (BarHigher.leftData L c).complex,
      s.QuasiIso ∧
      (∀ x, (BarHigher.leftCoherentMap F hF h₀ hstep c).chainMap.f (s.f x) = x) ∧
      (∀ x, (BarHigher.leftData L c).complex.d (t x) =
        t ((BarHigher.leftData L' c).complex.d x) → s.f x = t x) := by
  obtain ⟨s, hs, hfs, _, _, hpres⟩ :=
    exists_chain_section_quasiIso (BarHigher.leftCoherentMap F hF h₀ hstep c).chainMap hq t ht htdeg
  exact ⟨s, hs, hfs, hpres⟩

end BarHigherChainResults

/-! ### Part 2D: Module-endpoint bar reassociation & cofiber comparisons
(`BarModuleAssoc` × `CofiberMap`) -/

section BarModuleAssocCofiber

variable {k : Type} [CommRing k]

/-- `scalarLeft A` is bijective on chains. -/
theorem scalarLeft_bijective (A : GComplex k) : Function.Bijective (GComplex.scalarLeft A).f :=
  (TensorProduct.lid k A.V).bijective

/-- `scalarRight A` is bijective on chains. -/
theorem scalarRight_bijective (A : GComplex k) : Function.Bijective (GComplex.scalarRight A).f :=
  (TensorProduct.rid k A.V).bijective

/-- `scalarLeft A` is a quasi-isomorphism. -/
theorem scalarLeft_quasiIso (A : GComplex k) : (GComplex.scalarLeft A).QuasiIso :=
  (GComplex.scalarLeft A).quasiIso_of_bijective (scalarLeft_bijective A)

/-- `scalarRight A` is a quasi-isomorphism. -/
theorem scalarRight_quasiIso (A : GComplex k) : (GComplex.scalarRight A).QuasiIso :=
  (GComplex.scalarRight A).quasiIso_of_bijective (scalarRight_bijective A)

/-- `scalarLeft` preserves diagonal lower bounds `CohGE n`. -/
theorem scalarLeft_cohGE_iff (A : GComplex k) (n : ℤ) :
    ((GComplex.ofModule k).tensor A).CohGE n ↔ A.CohGE n :=
  cohGE_iff_of_quasiIso (scalarLeft_quasiIso A) n

/-- `scalarRight` preserves diagonal lower bounds `CohGE n`. -/
theorem scalarRight_cohGE_iff (A : GComplex k) (n : ℤ) :
    (A.tensor (GComplex.ofModule k)).CohGE n ↔ A.CohGE n :=
  cohGE_iff_of_quasiIso (scalarRight_quasiIso A) n

variable {C D : DGCat k}

/-- Total cohomology equivalence for module-endpoint bar reassociation. -/
def barModuleAssocEquiv (M : D.RightModule) (P : Bimodule C D) (X : C.LeftModule) :
    (barTensor M (P.tensorLeft X)).H ≃ₗ[k] (barTensor (P.tensorRight M) X).H :=
  mapHEquivOfQuasiIso (barModuleAssoc_quasiIso M P X)

/-- Bigraded cohomology equivalence for module-endpoint bar reassociation. -/
def barModuleAssocHdegEquiv (M : D.RightModule) (P : Bimodule C D) (X : C.LeftModule)
    (h q : ℤ) :
    (barTensor M (P.tensorLeft X)).Hdeg h q ≃ₗ[k]
      (barTensor (P.tensorRight M) X).Hdeg h q :=
  hdegEquivOfQuasiIso (barModuleAssoc_quasiIso M P X) h q

/-- Diagonal-degree cohomology equivalence for module-endpoint bar reassociation. -/
def barModuleAssocHδEquiv (M : D.RightModule) (P : Bimodule C D) (X : C.LeftModule) (m : ℤ) :
    (barTensor M (P.tensorLeft X)).Hδ m ≃ₗ[k] (barTensor (P.tensorRight M) X).Hδ m :=
  hδEquivOfQuasiIso (barModuleAssoc_quasiIso M P X) m

/-- Module-endpoint bar reassociation preserves diagonal lower bounds `CohGE n`. -/
theorem barModuleAssoc_cohGE_iff (M : D.RightModule) (P : Bimodule C D) (X : C.LeftModule)
    (n : ℤ) :
    (barTensor M (P.tensorLeft X)).CohGE n ↔ (barTensor (P.tensorRight M) X).CohGE n :=
  cohGE_iff_of_quasiIso (barModuleAssoc_quasiIso M P X) n

/-- Module-endpoint bar reassociation preserves acyclicity. -/
theorem barModuleAssoc_acyclic_iff (M : D.RightModule) (P : Bimodule C D) (X : C.LeftModule) :
    (barTensor M (P.tensorLeft X)).Acyclic ↔ (barTensor (P.tensorRight M) X).Acyclic :=
  acyclic_iff_of_quasiIso (barModuleAssoc_quasiIso M P X)

/-- If right-tensoring with `P` preserves `CohGE 0` on right modules, then left-tensoring with
`P` preserves relative bounds on left modules. -/
theorem tensorLeft_hasRelativeBound_of_tensorRight_cohGE (P : Bimodule C D)
    (hP : ∀ M : D.RightModule, M.CohGE 0 → (P.tensorRight M).CohGE 0)
    {X : C.LeftModule} {d : ℤ} (hX : X.HasRelativeBound d) :
    (P.tensorLeft X).HasRelativeBound d := fun M hM =>
  (barModuleAssoc_cohGE_iff M P X d).mpr (hX (P.tensorRight M) (hP M hM))

/-- If left-tensoring with `P` preserves `CohGE 0` on left modules, then right-tensoring with
`P` preserves relative bounds on right modules. -/
theorem tensorRight_hasRelativeBound_of_tensorLeft_cohGE (P : Bimodule C D)
    (hP : ∀ X : C.LeftModule, X.CohGE 0 → (P.tensorLeft X).CohGE 0)
    {M : D.RightModule} {d : ℤ} (hM : M.HasRelativeBound d) :
    (P.tensorRight M).HasRelativeBound d := fun X hX =>
  (barModuleAssoc_cohGE_iff M P X d).mp (hM (P.tensorLeft X) (hP X hX))

/-- Identity target map induces the identity on `GComplex.cone`. -/
theorem coneMap_id {A B : GComplex k} (φ : GComplex.Hom A B) (x : (GComplex.cone φ).V) :
    (GComplex.coneMap φ φ (GComplex.Hom.id B) (fun _ => rfl)).f x = x := by
  obtain ⟨a, b⟩ := x
  rfl

/-- Composition of `GComplex.coneMap`. -/
theorem coneMap_comp {A B B' B'' : GComplex k}
    (φ : GComplex.Hom A B) (ψ : GComplex.Hom A B') (χ : GComplex.Hom A B'')
    (v : GComplex.Hom B B') (w : GComplex.Hom B' B'')
    (hv : ∀ a, v.f (φ.f a) = ψ.f a) (hw : ∀ a, w.f (ψ.f a) = χ.f a)
    (x : (GComplex.cone φ).V) :
    (GComplex.coneMap ψ χ w hw).f ((GComplex.coneMap φ ψ v hv).f x) =
      (GComplex.coneMap φ χ (w.comp v) (fun a => (congrArg w.f (hv a)).trans (hw a))).f x := by
  obtain ⟨a, b⟩ := x
  rfl

/-- Bigraded cohomology equivalence induced by `GComplex.coneMap` for a quasi-isomorphism `v`. -/
def coneMapHdegEquiv {A B B' : GComplex k} (φ : GComplex.Hom A B) (ψ : GComplex.Hom A B')
    (v : GComplex.Hom B B') (h : ∀ a, v.f (φ.f a) = ψ.f a) (hv : v.QuasiIso) (p q : ℤ) :
    (GComplex.cone φ).Hdeg p q ≃ₗ[k] (GComplex.cone ψ).Hdeg p q :=
  hdegEquivOfQuasiIso (GComplex.coneMap_quasiIso φ ψ v h hv) p q

/-- `GComplex.coneMap` preserves `CohGE n` when `v` is a quasi-isomorphism. -/
theorem coneMap_cohGE_iff {A B B' : GComplex k} (φ : GComplex.Hom A B) (ψ : GComplex.Hom A B')
    (v : GComplex.Hom B B') (h : ∀ a, v.f (φ.f a) = ψ.f a) (hv : v.QuasiIso) (n : ℤ) :
    (GComplex.cone φ).CohGE n ↔ (GComplex.cone ψ).CohGE n :=
  cohGE_iff_of_quasiIso (GComplex.coneMap_quasiIso φ ψ v h hv) n

/-- `GComplex.coneMap` preserves acyclicity when `v` is a quasi-isomorphism. -/
theorem coneMap_acyclic_iff {A B B' : GComplex k} (φ : GComplex.Hom A B) (ψ : GComplex.Hom A B')
    (v : GComplex.Hom B B') (h : ∀ a, v.f (φ.f a) = ψ.f a) (hv : v.QuasiIso) :
    (GComplex.cone φ).Acyclic ↔ (GComplex.cone ψ).Acyclic :=
  acyclic_iff_of_quasiIso (GComplex.coneMap_quasiIso φ ψ v h hv)

/-- Symmetry of `Hom.quasiIso_of_inverse`: if `φ` and `ψ` are mutually inverse up to
coboundaries on cocycles, then both `φ` and `ψ` are quasi-isomorphisms. -/
theorem quasiIso_both_of_inverse {A B : GComplex k} (φ : GComplex.Hom A B) (ψ : GComplex.Hom B A)
    (h₁ : ∀ x, A.d x = 0 → ∃ y, ψ.f (φ.f x) = x + A.d y)
    (h₂ : ∀ x, B.d x = 0 → ∃ y, φ.f (ψ.f x) = x + B.d y) :
    φ.QuasiIso ∧ ψ.QuasiIso :=
  ⟨GComplex.Hom.quasiIso_of_inverse φ ψ h₁ h₂, GComplex.Hom.quasiIso_of_inverse ψ φ h₂ h₁⟩

/-- Objectwise quasi-isomorphism of target left modules induces an objectwise quasi-isomorphism
of `LeftModule.coneMap`. -/
theorem leftModule_coneMap_quasiIso {L L' L'' : C.LeftModule}
    (φ : L.Hom L') (ψ : L.Hom L'') (v : L'.Hom L'')
    (h : ∀ c x, (v.app c).f ((φ.app c).f x) = (ψ.app c).f x)
    (hv : ∀ c, (v.app c).QuasiIso) (c : C.Obj) :
    ((LeftModule.coneMap φ ψ v h).app c).QuasiIso :=
  GComplex.coneMap_quasiIso (φ.app c) (ψ.app c) (v.app c) (h c) (hv c)

/-- Objectwise quasi-isomorphism of target right modules induces an objectwise quasi-isomorphism
of `RightModule.coneMap`. -/
theorem rightModule_coneMap_quasiIso {M M' M'' : C.RightModule}
    (φ : M.Hom M') (ψ : M.Hom M'') (v : M'.Hom M'')
    (h : ∀ c x, (v.app c).f ((φ.app c).f x) = (ψ.app c).f x)
    (hv : ∀ c, (v.app c).QuasiIso) (c : C.Obj) :
    ((RightModule.coneMap φ ψ v h).app c).QuasiIso :=
  GComplex.coneMap_quasiIso (φ.app c) (ψ.app c) (v.app c) (h c) (hv c)

/-- Over a field, `LeftModule.coneMap` preserves `HasRelativeBound d` whenever `v` is an
objectwise quasi-isomorphism. -/
theorem leftModule_coneMap_hasRelativeBound_iff {K : Type} [Field K] {E : DGCat K}
    {L L' L'' : E.LeftModule} (φ : L.Hom L') (ψ : L.Hom L'') (v : L'.Hom L'')
    (h : ∀ c x, (v.app c).f ((φ.app c).f x) = (ψ.app c).f x)
    (hv : ∀ c, (v.app c).QuasiIso) (d : ℤ) :
    (LeftModule.cone φ).HasRelativeBound d ↔ (LeftModule.cone ψ).HasRelativeBound d :=
  LeftModule.HasRelativeBound.of_quasiIso (LeftModule.coneMap φ ψ v h)
    (leftModule_coneMap_quasiIso φ ψ v h hv) d

/-- Over a field, `RightModule.coneMap` preserves `HasRelativeBound d` whenever `v` is an
objectwise quasi-isomorphism. -/
theorem rightModule_coneMap_hasRelativeBound_iff {K : Type} [Field K] {E : DGCat K}
    {M M' M'' : E.RightModule} (φ : M.Hom M') (ψ : M.Hom M'') (v : M'.Hom M'')
    (h : ∀ c x, (v.app c).f ((φ.app c).f x) = (ψ.app c).f x)
    (hv : ∀ c, (v.app c).QuasiIso) (d : ℤ) :
    (RightModule.cone φ).HasRelativeBound d ↔ (RightModule.cone ψ).HasRelativeBound d :=
  RightModule.HasRelativeBound.of_quasiIso (RightModule.coneMap φ ψ v h)
    (rightModule_coneMap_quasiIso φ ψ v h hv) d

/-- Combining `CofiberMap` and `BarModuleAssoc`: a cone map with target comparison
`barModuleAssoc` is always a quasi-isomorphism. -/
theorem coneMap_barModuleAssoc_quasiIso {A : GComplex k} (M : D.RightModule)
    (P : Bimodule C D) (X : C.LeftModule)
    (φ : GComplex.Hom A (barTensor M (P.tensorLeft X))) :
    (GComplex.coneMap φ ((barModuleAssoc M P X).comp φ) (barModuleAssoc M P X)
      (fun _ => rfl)).QuasiIso :=
  GComplex.coneMap_quasiIso φ ((barModuleAssoc M P X).comp φ) (barModuleAssoc M P X)
    (fun _ => rfl) (barModuleAssoc_quasiIso M P X)

/-- Combining `CofiberMap` and `FullBar`: a cone map whose target comparison is
`fullBarWidthColimitMap` is always a quasi-isomorphism. -/
theorem coneMap_fullBarWidthColimit_quasiIso {A : GComplex k} (M : C.RightModule)
    (L : C.LeftModule) (w : C.Obj → ℕ)
    (φ : GComplex.Hom A (fullBarWidthDirected M L w).colimit) :
    (GComplex.coneMap φ ((fullBarWidthColimitMap M L w).comp φ)
      (fullBarWidthColimitMap M L w) (fun _ => rfl)).QuasiIso :=
  GComplex.coneMap_quasiIso φ ((fullBarWidthColimitMap M L w).comp φ)
    (fullBarWidthColimitMap M L w) (fun _ => rfl) (fullBarWidthColimitMap_quasiIso M L w)

end BarModuleAssocCofiber

/-! ### Part 2E: Bundled Bar-Section, Higher-Chain, Reassociation & Cofiber Package -/

/-- Bundled interface uniting `DGCat`, `BarChainSection`, `BarHigherChain`, `BarModuleAssoc`,
and `CofiberMap`. -/
structure BarSectionHigherAssocCofiberPackage {K : Type} [Field K] {C D : DGCat K}
    (M : D.RightModule) (P : Bimodule C D) (X : C.LeftModule)
    {A B : GComplex K} (f : GComplex.Hom A B) (t : B.V →ₗ[K] A.V)
    {L L' : C.LeftModule} (F : BarHigher.Operations L L')
    (hF : BarHigher.DegreeZero F)
    (h₀ : ∀ c, (L'.obj c).d ∘ₗ F 0 c = F 0 c ∘ₗ (L.obj c).d)
    (hstep : ∀ n c, (L'.obj c).d ∘ₗ F (n + 1) c -
      F (n + 1) c ∘ₗ (barT L (n + 1) c).d = BarHigher.endpointResidual F n c)
    {L₁ L₂ L₃ : C.LeftModule} (φ : L₁.Hom L₂) (ψ : L₁.Hom L₃) (v : L₂.Hom L₃)
    (hvφ : ∀ c x, (v.app c).f ((φ.app c).f x) = (ψ.app c).f x) where
  /-- Cohomology equivalence for module-endpoint bar reassociation. -/
  assocEquiv : (barTensor M (P.tensorLeft X)).H ≃ₗ[K] (barTensor (P.tensorRight M) X).H
  /-- Corrected chain section of `f` when `f` is a quasi-isomorphism with graded section `t`. -/
  correctedSection : f.QuasiIso → (∀ x, f.f (t x) = x) →
    (∀ h q : ℤ, ∀ x ∈ B.deg h q, t x ∈ A.deg h q) →
    ∃ s : GComplex.Hom B A, s.QuasiIso ∧
      (∀ x, f.f (s.f x) = x) ∧ (∀ x, A.d (t x) = t (B.d x) → s.f x = t x)
  /-- Realization formula for `BarHigher.leftCoherentMap`. -/
  higherRealize : ∀ c x,
    (BarHigher.leftCoherentMap F hF h₀ hstep c).chainMap.f x = BarHigher.realize F c x
  /-- All retained-length commutator equations follow from the endpoint equations. -/
  higherEntryChain : ∀ n m c,
    (barT L' m c).d ∘ₗ BarHigher.entry F n m c -
      BarHigher.entry F n m c ∘ₗ (barT L n c).d = BarHigher.faceResidual F n m c
  /-- Module-endpoint reassociation preserves `CohGE n`. -/
  assocCohGEIff : ∀ n : ℤ,
    (barTensor M (P.tensorLeft X)).CohGE n ↔ (barTensor (P.tensorRight M) X).CohGE n
  /-- Cofiber map preserves relative bounds when `v` is an objectwise quasi-isomorphism. -/
  cofiberBoundIff : (∀ c, (v.app c).QuasiIso) → ∀ d : ℤ,
    (LeftModule.cone φ).HasRelativeBound d ↔ (LeftModule.cone ψ).HasRelativeBound d

/-- Canonical constructor for `BarSectionHigherAssocCofiberPackage`. -/
def buildBarSectionHigherAssocCofiberPackage {K : Type} [Field K] {C D : DGCat K}
    (M : D.RightModule) (P : Bimodule C D) (X : C.LeftModule)
    {A B : GComplex K} (f : GComplex.Hom A B) (t : B.V →ₗ[K] A.V)
    {L L' : C.LeftModule} (F : BarHigher.Operations L L')
    (hF : BarHigher.DegreeZero F)
    (h₀ : ∀ c, (L'.obj c).d ∘ₗ F 0 c = F 0 c ∘ₗ (L.obj c).d)
    (hstep : ∀ n c, (L'.obj c).d ∘ₗ F (n + 1) c -
      F (n + 1) c ∘ₗ (barT L (n + 1) c).d = BarHigher.endpointResidual F n c)
    {L₁ L₂ L₃ : C.LeftModule} (φ : L₁.Hom L₂) (ψ : L₁.Hom L₃) (v : L₂.Hom L₃)
    (hvφ : ∀ c x, (v.app c).f ((φ.app c).f x) = (ψ.app c).f x) :
    BarSectionHigherAssocCofiberPackage M P X f t F hF h₀ hstep φ ψ v hvφ where
  assocEquiv := barModuleAssocEquiv M P X
  correctedSection hf ht htdeg := by
    obtain ⟨s, hs, hfs, _, _, hpres⟩ := exists_chain_section_quasiIso f hf t ht htdeg
    exact ⟨s, hs, hfs, hpres⟩
  higherRealize := leftCoherentMap_chainMap_apply F hF h₀ hstep
  higherEntryChain := BarHigher.entry_chain F h₀ hstep
  assocCohGEIff := barModuleAssoc_cohGE_iff M P X
  cofiberBoundIff hv := leftModule_coneMap_hasRelativeBound_iff φ ψ v hvφ hv

end BarSectionHigherAssocCofiber

/-! ## Section 3: Dual-Number Diagonal Resolution, Ground-Bar Balancing & Support Primality -/

section DualNumberBalancingSupport

/-! ### Part 3A: Ground-bar Tor balancing (`GroundBarBalancing`) -/

section GroundBarBalancingResults

variable {k : Type} [Field k]

/-- Length-two ground-bar differential on `1 ⊗ b` yields the scalar part `inl b.fst`. -/
theorem groundD₂_one_tmul (b : DualNumber k) :
    groundD₂ ((1 : DualNumber k) ⊗ₜ[k] b) = TrivSqZeroExt.inl b.fst := by
  rw [groundD₂_tmul]
  simp [TrivSqZeroExt.algebraMap_eq_inl, ← Algebra.algebraMap_eq_smul_one]

/-- Length-two ground-bar differential on `a ⊗ 1` yields the scalar part `inl a.fst`. -/
theorem groundD₂_tmul_one (a : DualNumber k) :
    groundD₂ (a ⊗ₜ[k] (1 : DualNumber k)) = TrivSqZeroExt.inl a.fst := by
  rw [groundD₂_tmul]
  simp [TrivSqZeroExt.algebraMap_eq_inl, ← Algebra.algebraMap_eq_smul_one]

/-- Length-two ground-bar differential kills `ε ⊗ ε`. -/
theorem groundD₂_eps_tmul_eps :
    groundD₂ ((ε : DualNumber k) ⊗ₜ[k] (ε : DualNumber k)) = 0 := by
  rw [groundD₂_tmul]
  simp [DualNumber.eps_mul_eps]

/-- Length-two ground-bar differential on scalar tensors multiplies the scalars. -/
theorem groundD₂_inl_tmul_inl (r s : k) :
    groundD₂ ((TrivSqZeroExt.inl r : DualNumber k) ⊗ₜ[k] TrivSqZeroExt.inl s) =
      TrivSqZeroExt.inl (r * s) := by
  rw [groundD₂_tmul]
  apply TrivSqZeroExt.ext <;> simp [smul_eq_mul, mul_comm]

/-- Exact characterization of the image of `groundD₂`: a dual number is a length-two ground-bar
boundary iff its infinitesimal coordinate vanishes. -/
theorem mem_range_groundD₂_iff (x : DualNumber k) :
    x ∈ LinearMap.range (groundD₂ (k := k)) ↔ x.snd = 0 := by
  constructor
  · rintro ⟨y, rfl⟩
    exact LinearMap.congr_fun (snd_comp_groundD₂ (k := k)) y
  · intro hx
    refine ⟨(1 : DualNumber k) ⊗ₜ[k] x, ?_⟩
    rw [groundD₂_one_tmul]
    exact TrivSqZeroExt.ext rfl hx.symm

/-- The image of `groundD₂` equals the kernel of the infinitesimal coordinate functional
`sndHom`. -/
theorem range_groundD₂_eq_ker_snd :
    LinearMap.range (groundD₂ (k := k)) = LinearMap.ker (TrivSqZeroExt.sndHom k k) :=
  Submodule.ext (mem_range_groundD₂_iff (k := k))

/-- Evaluating `groundH₁Equiv` on a quotient class extracts the infinitesimal coordinate. -/
theorem groundH₁Equiv_mkQ (x : DualNumber k) :
    groundH₁Equiv ((LinearMap.range (groundD₂ (k := k))).mkQ x) = x.snd :=
  rfl

/-- Inverse of `groundH₁Equiv` sends `c : k` to the class of `inr c`. -/
theorem groundH₁Equiv_symm_apply (c : k) :
    (groundH₁Equiv (k := k)).symm c =
      (LinearMap.range (groundD₂ (k := k))).mkQ (TrivSqZeroExt.inr c) :=
  rfl

/-- A dual number represents zero in degree-one ground-bar homology iff its infinitesimal part
vanishes. -/
theorem ground_mkQ_eq_zero_iff (x : DualNumber k) :
    (LinearMap.range (groundD₂ (k := k))).mkQ x = 0 ↔ x.snd = 0 := by
  change Submodule.Quotient.mk x = 0 ↔ x.snd = 0
  rw [Submodule.Quotient.mk_eq_zero, mem_range_groundD₂_iff]

/-- A dual number represents a nonzero degree-one ground-bar homology class iff its infinitesimal
part is nonzero. -/
theorem ground_mkQ_ne_zero_iff (x : DualNumber k) :
    (LinearMap.range (groundD₂ (k := k))).mkQ x ≠ 0 ↔ x.snd ≠ 0 :=
  not_congr (ground_mkQ_eq_zero_iff x)

/-- Degree-one ground-bar homology of the dual-number residue caps is nontrivial. -/
theorem groundH₁_nontrivial :
    Nontrivial (DualNumber k ⧸ LinearMap.range (groundD₂ (k := k))) :=
  ⟨⟨(LinearMap.range (groundD₂ (k := k))).mkQ ε, 0, ground_eps_ne_zero⟩⟩

/-- Applying `residue` to `groundD₂ (a ⊗ b)` yields the product of the residues `a.fst * b.fst`. -/
theorem residue_groundD₂_tmul (a b : DualNumber k) :
    residue (groundD₂ (a ⊗ₜ[k] b)) = a.fst * b.fst := by
  have h := LinearMap.congr_fun (residue_comp_groundD₂ (k := k)) (a ⊗ₜ[k] b)
  simpa [residue] using h

section BalancedCoeff

attribute [local instance] TrivSqZeroExt.algebraBase

/-- Any scalar multiple of `ε` vanishes in the balanced coefficient tensor over `DualNumber k`. -/
theorem balanced_tmul_smul_eps_eq_zero (r c s : k) :
    (r : k) ⊗ₜ[DualNumber k] ((c • (ε : DualNumber k)) ⊗ₜ[DualNumber k] (s : k)) = 0 := by
  have h1 : (c • (ε : DualNumber k)) ⊗ₜ[DualNumber k] (s : k) = 0 := by
    apply (TensorProduct.lid (DualNumber k) k).injective
    rw [TensorProduct.lid_tmul, map_zero]
    change (c • (ε : DualNumber k)).fst * s = 0
    simp
  rw [h1, TensorProduct.tmul_zero]

/-- **Ground-bar vs. balanced-coefficient contrast:** the cycle `1[ε]1` gives the unit class in
degree-one ground-bar homology while its balanced coefficient tensor vanishes identically. -/
theorem ground_vs_balanced_eps_contrast :
    ((LinearMap.range (groundD₂ (k := k))).mkQ ε ≠ 0) ∧
    (groundH₁Equiv ((LinearMap.range (groundD₂ (k := k))).mkQ ε) = 1) ∧
    ((1 : k) ⊗ₜ[DualNumber k] ((ε : DualNumber k) ⊗ₜ[DualNumber k] (1 : k)) = 0) :=
  ⟨ground_eps_ne_zero, groundH₁Equiv_eps, balanced_eps_eq_zero⟩

end BalancedCoeff

end GroundBarBalancingResults

/-! ### Part 3B: Dual-number diagonal resolution & bridge to ground-bar homology
(`DualNumberDiagonal` × `GroundBarBalancing`) -/

section DualNumberDiagonalResults

variable {k : Type} [Field k]

/-- Evaluation formula for `diagonalMultiplication`. -/
theorem diagonalMultiplication_apply (x : DualNumber (DualNumber k)) :
    diagonalMultiplication x = x.fst + x.snd * (ε : DualNumber k) :=
  rfl

/-- `diagonalMultiplication` fixes the left incident factor `inl a`. -/
theorem diagonalMultiplication_inl (a : DualNumber k) :
    diagonalMultiplication (TrivSqZeroExt.inl a) = a := by
  simp [diagonalMultiplication_apply]

/-- `diagonalMultiplication` sends the right generator `ε` to `ε`. -/
theorem diagonalMultiplication_eps :
    diagonalMultiplication (ε : DualNumber (DualNumber k)) = (ε : DualNumber k) := by
  simp [diagonalMultiplication_apply]

/-- `diagonalMultiplication` is surjective onto `DualNumber k`. -/
theorem diagonalMultiplication_surjective :
    Function.Surjective (diagonalMultiplication (k := k)) :=
  fun a => ⟨TrivSqZeroExt.inl a, diagonalMultiplication_inl a⟩

/-- Evaluation formula for `diagonalResidue`. -/
theorem diagonalResidue_apply' (x : DualNumber (DualNumber k)) :
    diagonalResidue x = x.fst.fst := by
  change (diagonalMultiplication x).fst = x.fst.fst
  simp [diagonalMultiplication_apply]

/-- `diagonalResidue` on `inl a` extracts the residue `a.fst`. -/
theorem diagonalResidue_inl (a : DualNumber k) :
    diagonalResidue (TrivSqZeroExt.inl a) = a.fst := by
  simp [diagonalResidue_apply']

/-- `diagonalResidue` annihilates the right infinitesimal generator `ε`. -/
theorem diagonalResidue_eps :
    diagonalResidue (ε : DualNumber (DualNumber k)) = 0 := by
  simp [diagonalResidue_apply']

/-- In incident coordinates, `diagonalResidue (a ⊗ b)` equals the product of the two residues. -/
theorem diagonalResidue_incidentCoordinates (a b : DualNumber k) :
    diagonalResidue (incidentCoordinates k (a ⊗ₜ[k] b)) = a.fst * b.fst := by
  change (diagonalMultiplication (incidentCoordinates k (a ⊗ₜ[k] b))).fst = a.fst * b.fst
  rw [diagonal_incidentCoordinates]
  rfl

/-- **Direct bridge (`DualNumberDiagonal` ↔ `GroundBarBalancing`):** in incident coordinates,
`diagonalResidue` agrees identically with `residue ∘ₗ groundD₂`. -/
theorem diagonalResidue_incidentCoordinates_eq_residue_groundD₂ (a b : DualNumber k) :
    diagonalResidue (incidentCoordinates k (a ⊗ₜ[k] b)) = residue (groundD₂ (a ⊗ₜ[k] b)) :=
  (diagonalResidue_incidentCoordinates a b).trans (residue_groundD₂_tmul a b).symm

/-- The `DualNumber (DualNumber k)`-linear equivalence underlying `derivedDiagonalH₁ k`. -/
def derivedDiagonalH₁LinearEquiv (k : Type) [Field k] :
    DiagonalTor₁ k ≃ₗ[DualNumber (DualNumber k)] diagonalCaps k where
  toLinearMap := (derivedDiagonalH₁ k).hom.hom
  invFun := (derivedDiagonalH₁ k).inv.hom
  left_inv x := by
    have h := congrArg (fun f => f.hom x) (derivedDiagonalH₁ k).hom_inv_id
    exact h
  right_inv y := by
    have h := congrArg (fun f => f.hom y) (derivedDiagonalH₁ k).inv_hom_id
    exact h

/-- Underlying additive equivalence between `DiagonalTor₁ k` and the base field `k`. -/
def diagonalTor₁AddEquivBase (k : Type) [Field k] :
    DiagonalTor₁ k ≃+ k :=
  (derivedDiagonalH₁LinearEquiv k).toAddEquiv

/-- `DiagonalTor₁ k` is nontrivial (1-dimensional over `k`). -/
theorem diagonalTor₁_nontrivial : Nontrivial (DiagonalTor₁ k) :=
  (diagonalTor₁AddEquivBase k).symm.injective.nontrivial

/-- **Direct bridge (`GroundBarBalancing` ↔ `DualNumberDiagonal`):** additive equivalence
identifying the degree-one ground-bar homology `DualNumber k ⧸ range groundD₂` with
`DiagonalTor₁ k`, preserving `k`-scalar action via `algebraMap k (DualNumber (DualNumber k))`. -/
def groundH₁AddEquivDiagonalTor₁ (k : Type) [Field k] :
    (DualNumber k ⧸ LinearMap.range (groundD₂ (k := k))) ≃+ DiagonalTor₁ k :=
  (groundH₁Equiv (k := k)).toAddEquiv.trans (diagonalTor₁AddEquivBase k).symm

/-- `groundH₁AddEquivDiagonalTor₁` intertwines scalar multiplication by `k` with the algebra map
`k → DualNumber (DualNumber k)`. -/
theorem groundH₁AddEquivDiagonalTor₁_smul (r : k)
    (x : DualNumber k ⧸ LinearMap.range (groundD₂ (k := k))) :
    groundH₁AddEquivDiagonalTor₁ k (r • x) =
      (algebraMap k (DualNumber (DualNumber k)) r) • groundH₁AddEquivDiagonalTor₁ k x := by
  have h1 : groundH₁Equiv (k := k) (r • x) = r * groundH₁Equiv (k := k) x :=
    map_smul (groundH₁Equiv (k := k)) r x
  have hcap : ∀ y : diagonalCaps k,
      (algebraMap k (DualNumber (DualNumber k)) r) • y =
        (show diagonalCaps k from r * (show k from y)) := by
    intro y
    let yk : k := y
    change diagonalResidue (algebraMap k (DualNumber (DualNumber k)) r) * yk = r * yk
    rw [AlgHom.commutes]
    rfl
  let y : diagonalCaps k := groundH₁Equiv (k := k) x
  have hy : (show diagonalCaps k from groundH₁Equiv (k := k) (r • x)) =
      (algebraMap k (DualNumber (DualNumber k)) r) • y := by
    rw [hcap y]
    exact h1
  change (derivedDiagonalH₁LinearEquiv k).symm
      (show diagonalCaps k from groundH₁Equiv (k := k) (r • x)) =
    (algebraMap k (DualNumber (DualNumber k)) r) • (derivedDiagonalH₁LinearEquiv k).symm y
  rw [hy, map_smul]

/-- Under `groundH₁AddEquivDiagonalTor₁`, the class of `1[ε]1` maps to a nonzero generator of
`DiagonalTor₁ k`. -/
theorem groundH₁AddEquivDiagonalTor₁_eps_ne_zero :
    groundH₁AddEquivDiagonalTor₁ k ((LinearMap.range (groundD₂ (k := k))).mkQ ε) ≠ 0 := by
  intro h
  have h0 := (groundH₁AddEquivDiagonalTor₁ k).injective (h.trans (map_zero _).symm)
  exact ground_eps_ne_zero h0

end DualNumberDiagonalResults

/-! ### Part 3C: Support under restriction of scalars & direct sums
(`BarStringSupport` × `DualNumberDiagonal` × `GroundBarBalancing` × `DGCat`) -/

section BarStringSupportResults

/-- The support of a direct sum is the union of the supports of its summands. -/
theorem support_directSum_eq_iUnion {R I : Type*} [CommRing R] (M : I → Type*)
    [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)] :
    Module.support R (⨁ i, M i) = ⋃ i, Module.support R (M i) := by
  ext p
  simp [mem_support_directSum_iff]

/-- A prime lies outside the support of a direct sum iff it lies outside every summand's
support. -/
theorem notMem_support_directSum_iff {R I : Type*} [CommRing R] (M : I → Type*)
    [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)] (p : PrimeSpectrum R) :
    p ∉ Module.support R (⨁ i, M i) ↔ ∀ i, p ∉ Module.support R (M i) := by
  rw [mem_support_directSum_iff]
  push Not
  rfl

/-- Linearly equivalent modules have identical `Module.support`. -/
theorem support_eq_of_linearEquiv {R M N : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] (e : M ≃ₗ[R] N) :
    Module.support R M = Module.support R N :=
  Set.Subset.antisymm
    (Module.support_subset_of_injective e.toLinearMap e.injective)
    (Module.support_subset_of_injective e.symm.toLinearMap e.symm.injective)

/-- Specialization monotonicity of support across a direct sum of scalar-tower modules. -/
theorem mem_support_directSum_tower_mono {R I : Type*} [CommRing R] (T M : I → Type*)
    [∀ i, CommRing (T i)] [∀ i, Algebra R (T i)]
    [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)] [∀ i, Module (T i) (M i)]
    [∀ i, IsScalarTower R (T i) (M i)] {p p' : PrimeSpectrum R} (hle : p.asIdeal ≤ p'.asIdeal)
    (hp : p ∈ Module.support R (⨁ i, M i)) :
    p' ∈ Module.support R (⨁ i, M i) := by
  obtain ⟨i, q, hq, hqp⟩ := (mem_support_directSum_iff_exists_support_comap_le T M p).mp hp
  exact (mem_support_directSum_iff_exists_support_comap_le T M p').mpr
    ⟨i, q, hq, hqp.trans hle⟩

section DualNumberSupport

variable {k : Type} [Field k]

/-- The zero prime of a field `k`. -/
def fieldBotPrime (k : Type) [Field k] : PrimeSpectrum k :=
  ⟨⊥, ⟨bot_ne_top, fun {a b} hab => by simpa [Submodule.mem_bot, mul_eq_zero] using hab⟩⟩

/-- Over a field `k`, the zero prime `⊥` belongs to the support of every nontrivial `k`-vector
space. -/
theorem bot_mem_support_of_nontrivial_field (M : Type*) [AddCommGroup M] [Module k M]
    [Nontrivial M] :
    fieldBotPrime k ∈ Module.support k M := by
  obtain ⟨m, hm⟩ := exists_ne (0 : M)
  rw [Module.mem_support_iff_exists_annihilator]
  refine ⟨m, ?_⟩
  intro r hr
  rw [Submodule.mem_annihilator_span_singleton] at hr
  have hr0 : r = 0 := (smul_eq_zero.mp hr).resolve_right hm
  simp [fieldBotPrime, hr0]

/-- The zero prime belongs to the `k`-support of degree-one ground-bar homology. -/
theorem bot_mem_support_groundH₁ :
    fieldBotPrime k ∈
      Module.support k (DualNumber k ⧸ LinearMap.range (groundD₂ (k := k))) := by
  have : Nontrivial (DualNumber k ⧸ LinearMap.range (groundD₂ (k := k))) :=
    groundH₁_nontrivial
  exact bot_mem_support_of_nontrivial_field _

/-- The prime ideal of `DualNumber (DualNumber k)` given by the kernel of `diagonalResidue`. -/
def diagonalResiduePrime (k : Type) [Field k] :
    PrimeSpectrum (DualNumber (DualNumber k)) :=
  ⟨RingHom.ker (diagonalResidue (k := k)).toRingHom, RingHom.ker_isPrime _⟩

/-- The contraction of `diagonalResiduePrime k` to the base field `k` is the zero prime `⊥`. -/
theorem diagonalResiduePrime_comap_eq_bot :
    ((diagonalResiduePrime k).comap
      (algebraMap k (DualNumber (DualNumber k)))).asIdeal = ⊥ := by
  ext r
  simp only [PrimeSpectrum.comap_asIdeal, diagonalResiduePrime, Ideal.mem_comap,
    RingHom.mem_ker, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, AlgHom.commutes,
    Algebra.algebraMap_self, RingHom.id_apply, Submodule.mem_bot]

/-- `diagonalResiduePrime k` belongs to the support of `diagonalCaps k` over
`DualNumber (DualNumber k)`. -/
theorem diagonalResiduePrime_mem_support_diagonalCaps :
    diagonalResiduePrime k ∈ Module.support (DualNumber (DualNumber k)) (diagonalCaps k) := by
  rw [Module.mem_support_iff_exists_annihilator]
  refine ⟨(1 : k), ?_⟩
  intro b hb
  rw [Submodule.mem_annihilator_span_singleton] at hb
  change diagonalResidue b * (1 : k) = 0 at hb
  rw [mul_one] at hb
  exact hb

/-- `diagonalResiduePrime k` belongs to the support of `DiagonalTor₁ k` over
`DualNumber (DualNumber k)`. -/
theorem diagonalResiduePrime_mem_support_diagonalTor₁ :
    diagonalResiduePrime k ∈ Module.support (DualNumber (DualNumber k)) (DiagonalTor₁ k) := by
  rw [support_eq_of_linearEquiv (derivedDiagonalH₁LinearEquiv k)]
  exact diagonalResiduePrime_mem_support_diagonalCaps

/-- Direct application of `BarStringSupport.mem_support_iff_exists_support_comap_le`: the zero
prime of `k` has a supporting prime `diagonalResiduePrime k` in `DiagonalTor₁ k` whose
contraction is `⊥`. -/
theorem diagonalTor₁_support_comap_witness :
    ∃ q ∈ Module.support (DualNumber (DualNumber k)) (DiagonalTor₁ k),
      (q.comap (algebraMap k (DualNumber (DualNumber k)))).asIdeal ≤
        (fieldBotPrime k).asIdeal :=
  ⟨diagonalResiduePrime k, diagonalResiduePrime_mem_support_diagonalTor₁,
    le_of_eq (diagonalResiduePrime_comap_eq_bot (k := k))⟩

/-- Bridging `DGCat.ofAlgebra` with `DualNumber k`: the one-object dg category of dual numbers
has Hom complex supported in diagonal degree `≥ 0` and nonzero identity class. -/
theorem ofAlgebra_dualNumber_cohGE_and_id :
    ((DGCat.ofAlgebra (k := k) (DualNumber k)).Hom () ()).CohGE 0 ∧
    ((DGCat.ofAlgebra (k := k) (DualNumber k)).Hom () ()).cls
      ((DGCat.ofAlgebra (k := k) (DualNumber k)).id ())
      ((DGCat.ofAlgebra (k := k) (DualNumber k)).id_closed ()) ≠ 0 :=
  ⟨ofAlgebra_hom_cohGE_zero (DualNumber k), ofAlgebra_id_cls_ne_zero (DualNumber k)⟩

end DualNumberSupport

end BarStringSupportResults

/-! ### Part 3D: Bundled Dual-Number Diagonal, Ground-Bar Balancing & Support Package -/

section DualNumberPkg

attribute [local instance] TrivSqZeroExt.algebraBase

/-- Bundled interface uniting `DualNumberDiagonal`, `GroundBarBalancing`, `BarStringSupport`,
and `DGCat`. -/
structure DualNumberBalancingSupportPackage (k : Type) [Field k] where
  /-- Identification of degree-one ground-bar homology with the base field `k`. -/
  groundH₁EquivBase : (DualNumber k ⧸ LinearMap.range (groundD₂ (k := k))) ≃ₗ[k] k
  /-- Identification of `DiagonalTor₁ k` with `diagonalCaps k`. -/
  diagonalTor₁EquivCaps : DiagonalTor₁ k ≃ₗ[DualNumber (DualNumber k)] diagonalCaps k
  /-- Direct additive equivalence between ground-bar `H₁` and `DiagonalTor₁ k`. -/
  groundH₁ToDiagonalTor₁ :
    (DualNumber k ⧸ LinearMap.range (groundD₂ (k := k))) ≃+ DiagonalTor₁ k
  /-- Exact kernel characterization `range groundD₂ = ker sndHom`. -/
  rangeEqKerSnd :
    LinearMap.range (groundD₂ (k := k)) = LinearMap.ker (TrivSqZeroExt.sndHom k k)
  /-- Surviving `1[ε]1` ground-bar class vs. vanishing balanced coefficient tensor. -/
  epsContrast :
    ((LinearMap.range (groundD₂ (k := k))).mkQ ε ≠ 0) ∧
    (groundH₁Equiv ((LinearMap.range (groundD₂ (k := k))).mkQ ε) = 1) ∧
    ((1 : k) ⊗ₜ[DualNumber k] ((ε : DualNumber k) ⊗ₜ[DualNumber k] (1 : k)) = 0)
  /-- Residue agreement across `incidentCoordinates` and `groundD₂`. -/
  residueBridge : ∀ a b : DualNumber k,
    diagonalResidue (incidentCoordinates k (a ⊗ₜ[k] b)) = residue (groundD₂ (a ⊗ₜ[k] b))
  /-- All differentials vanish after tensoring `diagonalComplex k` with `diagonalCaps k`. -/
  derivedDiagonalDZero : ∀ i j : ℕ,
    (((CategoryTheory.MonoidalCategory.tensorLeft (diagonalCaps k)).mapHomologicalComplex
      (ComplexShape.down ℕ)).obj (diagonalComplex k)).d i j = 0
  /-- Supporting prime witness in `Module.support (DualNumber (DualNumber k)) (DiagonalTor₁ k)`. -/
  supportWitness :
    ∃ q ∈ Module.support (DualNumber (DualNumber k)) (DiagonalTor₁ k),
      (q.comap (algebraMap k (DualNumber (DualNumber k)))).asIdeal ≤
        (fieldBotPrime k).asIdeal

/-- Canonical constructor for `DualNumberBalancingSupportPackage`. -/
def buildDualNumberBalancingSupportPackage (k : Type) [Field k] :
    DualNumberBalancingSupportPackage k where
  groundH₁EquivBase := groundH₁Equiv
  diagonalTor₁EquivCaps := derivedDiagonalH₁LinearEquiv k
  groundH₁ToDiagonalTor₁ := groundH₁AddEquivDiagonalTor₁ k
  rangeEqKerSnd := range_groundD₂_eq_ker_snd
  epsContrast := ground_vs_balanced_eps_contrast
  residueBridge := diagonalResidue_incidentCoordinates_eq_residue_groundD₂
  derivedDiagonalDZero := derivedDiagonal_d_zero
  supportWitness := diagonalTor₁_support_comap_witness

end DualNumberPkg

end DualNumberBalancingSupport

/-! ## Section 4: Order-Graded DG Algebras, Regular-Module Cofiber Tests & Scalar Functors -/

section OrderGradedRegularScalar

/-! ### Part 4A: Order-graded complexes and dg algebras (`OrderGraded`) -/

section OrderGradedResults

variable {k A : Type} [CommRing k] [Ring A] [Algebra k A]

/-- `orderDeg grade h q` vanishes whenever `h + q ≠ 0`. -/
theorem orderDeg_eq_bot_of_diag_ne_zero (grade : ℤ → Submodule k A) {h q : ℤ} (hne : h + q ≠ 0) :
    GComplex.orderDeg grade h q = ⊥ :=
  ite_eq_right fun hp => hne (by omega)

/-- `orderDeg grade h q` vanishes whenever `q` is odd (not divisible by 2). -/
theorem orderDeg_eq_bot_of_odd_q (grade : ℤ → Submodule k A) {h q : ℤ} (hodd : q ≠ 2 * (q / 2)) :
    GComplex.orderDeg grade h q = ⊥ :=
  ite_eq_right fun hp => hodd hp.2

/-- Every off-diagonal bigraded cohomology group `Hdeg h q` (`h + q ≠ 0`) of an order-graded
complex vanishes. -/
theorem ofOrderGrading_hdeg_eq_bot_of_diag_ne_zero (grade : ℤ → Submodule k A)
    (internal : DirectSum.IsInternal grade) {h q : ℤ} (hne : h + q ≠ 0) :
    (GComplex.ofOrderGrading grade internal).Hdeg h q = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro ξ hξ
  obtain ⟨x, hx, hdeg, rfl⟩ :=
    GComplex.exists_cls_of_mem_Hdeg (GComplex.ofOrderGrading grade internal) hξ
  rw [GComplex.ofOrderGrading_deg_eq_bot grade internal hne, Submodule.mem_bot] at hdeg
  exact ((GComplex.ofOrderGrading grade internal).cls_eq_zero_iff_exists x hx).mpr ⟨0, hdeg.symm⟩

/-- Every nonzero diagonal degree cohomology group `Hδ m` (`m ≠ 0`) of an order-graded complex
vanishes. -/
theorem ofOrderGrading_hδ_eq_bot_of_ne_zero (grade : ℤ → Submodule k A)
    (internal : DirectSum.IsInternal grade) {m : ℤ} (hm : m ≠ 0) :
    (GComplex.ofOrderGrading grade internal).Hδ m = ⊥ := by
  apply bot_unique
  refine iSup_le fun h => ?_
  rw [ofOrderGrading_hdeg_eq_bot_of_diag_ne_zero grade internal (by omega)]

/-- `ofOrderGradingClass` is surjective onto cohomology (since `d = 0`). -/
theorem ofOrderGradingClass_surjective (grade : ℤ → Submodule k A)
    (internal : DirectSum.IsInternal grade) :
    Function.Surjective (GComplex.ofOrderGradingClass grade internal) := by
  intro ξ
  obtain ⟨x, _, rfl⟩ := GComplex.exists_cls ξ
  exact ⟨x, rfl⟩

/-- `ofOrderGradingClass` is a bijection between `A` and `(ofOrderGrading grade internal).H`. -/
theorem ofOrderGradingClass_bijective (grade : ℤ → Submodule k A)
    (internal : DirectSum.IsInternal grade) :
    Function.Bijective (GComplex.ofOrderGradingClass grade internal) :=
  ⟨GComplex.ofOrderGradingClass_injective grade internal,
   ofOrderGradingClass_surjective grade internal⟩

/-- Linear equivalence identifying an order-graded algebra `A` with the cohomology of its
order-graded complex. -/
def ofOrderGradingClassEquiv (grade : ℤ → Submodule k A)
    (internal : DirectSum.IsInternal grade) :
    A ≃ₗ[k] (GComplex.ofOrderGrading grade internal).H :=
  LinearEquiv.ofBijective (GComplex.ofOrderGradingClass grade internal)
    (ofOrderGradingClass_bijective grade internal)

/-- An element of order `n` maps under `ofOrderGradingClass` into `Hdeg (-2 * n) (2 * n)`. -/
theorem ofOrderGradingClass_mem_hdeg (grade : ℤ → Submodule k A)
    (internal : DirectSum.IsInternal grade) {n : ℤ} {x : A} (hx : x ∈ grade n) :
    GComplex.ofOrderGradingClass grade internal x ∈
      (GComplex.ofOrderGrading grade internal).Hdeg (-2 * n) (2 * n) := by
  have hx' : x ∈ (GComplex.ofOrderGrading grade internal).deg (-2 * n) (2 * n) := by
    rw [GComplex.ofOrderGrading_deg]
    exact hx
  exact GComplex.cls_mem_Hdeg (GComplex.ofOrderGrading grade internal) rfl hx'

/-- Every cohomology class of an order-graded complex lies in diagonal degree `0`. -/
theorem ofOrderGrading_hδ_zero_eq_top (grade : ℤ → Submodule k A)
    (internal : DirectSum.IsInternal grade) :
    (GComplex.ofOrderGrading grade internal).Hδ 0 = ⊤ := by
  rw [eq_top_iff]
  intro ξ _
  obtain ⟨x, rfl⟩ := ofOrderGradingClass_surjective grade internal ξ
  exact GComplex.ofOrderGradingClass_mem grade internal x

/-- The regular right module `(ofOrderGradedAlgebra grade).coyoneda ()` automatically satisfies
`CohGE 0`. -/
theorem ofOrderGradedAlgebra_coyoneda_cohGE_zero (grade : ℤ → Submodule k A)
    [GradedAlgebra grade] :
    ((DGCat.ofOrderGradedAlgebra grade).coyoneda ()).CohGE 0 :=
  fun _ => GComplex.ofOrderGrading_cohGE grade (DirectSum.Decomposition.isInternal grade)

/-- For a nontrivial order-graded algebra, the identity cohomology class is nonzero. -/
theorem ofOrderGradedAlgebra_id_cls_ne_zero (grade : ℤ → Submodule k A)
    [GradedAlgebra grade] [Nontrivial A] :
    ((DGCat.ofOrderGradedAlgebra grade).Hom () ()).cls
        ((DGCat.ofOrderGradedAlgebra grade).id ())
        ((DGCat.ofOrderGradedAlgebra grade).id_closed ()) ≠ 0 := by
  intro h
  have h1 : GComplex.ofOrderGradingClass grade (DirectSum.Decomposition.isInternal grade) (1 : A) =
      GComplex.ofOrderGradingClass grade (DirectSum.Decomposition.isInternal grade) (0 : A) :=
    (show GComplex.ofOrderGradingClass grade _ (1 : A) = 0 from h).trans (map_zero _).symm
  exact one_ne_zero (GComplex.ofOrderGradingClass_injective grade _ h1)

/-- Action of `ofOrderGradedAlgHom` on cohomology intertwines `ofOrderGradingClass` with `f`. -/
theorem ofOrderGradedAlgHom_mapH_class {B : Type} [Ring B] [Algebra k B]
    (grade : ℤ → Submodule k A) [GradedAlgebra grade]
    (gradeB : ℤ → Submodule k B) [GradedAlgebra gradeB]
    (f : A →ₐ[k] B) (hf : ∀ n, grade n ≤ (gradeB n).comap f.toLinearMap) (x : A) :
    ((DGCat.ofOrderGradedAlgHom grade gradeB f hf).map () ()).mapH
        (GComplex.ofOrderGradingClass grade (DirectSum.Decomposition.isInternal grade) x) =
      GComplex.ofOrderGradingClass gradeB (DirectSum.Decomposition.isInternal gradeB) (f x) :=
  rfl

/-- A graded algebra homomorphism induces a quasi-fully-faithful dg functor iff it is bijective. -/
theorem ofOrderGradedAlgHom_isQuasiFullyFaithful_iff {B : Type} [Ring B] [Algebra k B]
    (grade : ℤ → Submodule k A) [GradedAlgebra grade]
    (gradeB : ℤ → Submodule k B) [GradedAlgebra gradeB]
    (f : A →ₐ[k] B) (hf : ∀ n, grade n ≤ (gradeB n).comap f.toLinearMap) :
    (DGCat.ofOrderGradedAlgHom grade gradeB f hf).IsQuasiFullyFaithful ↔
      Function.Bijective f := by
  let eA := ofOrderGradingClassEquiv grade (DirectSum.Decomposition.isInternal grade)
  let eB := ofOrderGradingClassEquiv gradeB (DirectSum.Decomposition.isInternal gradeB)
  have hcomm : ∀ x : A,
      ((DGCat.ofOrderGradedAlgHom grade gradeB f hf).map () ()).mapH (eA x) = eB (f x) :=
    ofOrderGradedAlgHom_mapH_class grade gradeB f hf
  have hcomp : (((DGCat.ofOrderGradedAlgHom grade gradeB f hf).map () ()).mapH ∘ eA) =
      (eB ∘ f) := funext hcomm
  constructor
  · intro hq
    have hbij : Function.Bijective (eB ∘ f) := by
      rw [← hcomp]
      exact (hq () ()).comp eA.bijective
    exact (Function.Bijective.of_comp_iff' eB.bijective f).mp hbij
  · intro hbij a b
    obtain rfl : a = () := Subsingleton.elim _ _
    obtain rfl : b = () := Subsingleton.elim _ _
    have hcompBij : Function.Bijective
        (((DGCat.ofOrderGradedAlgHom grade gradeB f hf).map () ()).mapH ∘ eA) := by
      rw [hcomp]
      exact eB.bijective.comp hbij
    exact (Function.Bijective.of_comp_iff _ eA.bijective).mp hcompBij

end OrderGradedResults

/-! ### Part 4B: Regular-module cofiber estimates & unit actions
(`RegularModule` × `OrderGraded` × `CofiberMap` × `DGCat`) -/

section RegularModuleResults

variable {k : Type} [CommRing k] {C : DGCat k}

/-- On cohomology, co-Yoneda evaluation of `barPairWith` recovers `L.ofElementApp`. -/
theorem coyonedaAug_barPairWith_mapH (L : C.LeftModule) (a : C.Obj) (x : (L.obj a).V)
    (hx : (L.obj a).d x = 0) (hdeg : x ∈ (L.obj a).deg 0 0) (ξ : (C.Hom a a).H) :
    (coyonedaAug L a).mapH ((barPairWith (C.coyoneda a) L a x hx hdeg).mapH ξ) =
      (L.ofElementApp a x hx hdeg a).mapH ξ := by
  rw [← GComplex.Hom.mapH_comp]
  exact GComplex.Hom.mapH_congr (coyonedaAug_barPairWith L a x hx hdeg) ξ

/-- If the regular right module at `a` has `CohGE 0` and the identity class in `H(End a)` is
nonzero, then a cofiber bound `0` at `x` implies `x` is not a coboundary. -/
theorem regular_not_primitive_of_cofiber_bound (L : C.LeftModule) (a : C.Obj)
    (x : (L.obj a).V) (hx : (L.obj a).d x = 0) (hdeg : x ∈ (L.obj a).deg 0 0)
    (hcof : (LeftModule.cone (L.ofElement a x hx hdeg)).HasRelativeBound 0)
    (hreg : (C.coyoneda a).CohGE 0)
    (hid : (C.Hom a a).cls (C.id a) (C.id_closed a) ≠ 0) :
    ¬ ∃ w, (L.obj a).d w = x :=
  L.not_primitive_of_cofiber_bound a x hx hdeg hcof (C.coyoneda a) hreg
    ((C.Hom a a).cls (C.id a) (C.id_closed a))
    (GComplex.Hdeg_le_Hδ (C.Hom a a) (add_zero 0)
      (GComplex.cls_mem_Hdeg (C.Hom a a) (C.id_closed a) (C.id_deg a)))
    hid

/-- **Order-graded regular-module cofiber test (`OrderGraded` × `RegularModule`):** over ANY
order-graded dg algebra `A`, the cofiber bound `0` at `x ∈ L ()` automatically implies that every
`a : A` annihilating `[x]` is zero. -/
theorem regular_injective_of_orderGraded_cofiber_bound {A : Type} [Ring A] [Algebra k A]
    (grade : ℤ → Submodule k A) [GradedAlgebra grade]
    (L : (DGCat.ofOrderGradedAlgebra grade).LeftModule)
    (x : (L.obj ()).V) (hx : (L.obj ()).d x = 0) (hdeg : x ∈ (L.obj ()).deg 0 0)
    (hcof : (LeftModule.cone (L.ofElement () x hx hdeg)).HasRelativeBound 0)
    (a : A)
    (h0 : (L.ofElementApp () x hx hdeg ()).mapH
      (GComplex.ofOrderGradingClass grade (DirectSum.Decomposition.isInternal grade) a) = 0) :
    a = 0 := by
  have hcls : GComplex.ofOrderGradingClass grade (DirectSum.Decomposition.isInternal grade) a = 0 :=
    L.regular_injective_of_cofiber_bound () x hx hdeg hcof
      (ofOrderGradedAlgebra_coyoneda_cohGE_zero grade) _
      (GComplex.ofOrderGradingClass_mem grade (DirectSum.Decomposition.isInternal grade) a) h0
  exact GComplex.ofOrderGradingClass_injective grade _ (hcls.trans (map_zero _).symm)

/-- **Order-graded non-primitivity test (`OrderGraded` × `RegularModule`):** over any nontrivial
order-graded dg algebra, a cofiber bound `0` at `x ∈ L ()` guarantees that `x` is not a
coboundary. -/
theorem not_primitive_of_orderGraded_cofiber_bound {A : Type} [Ring A] [Algebra k A]
    [Nontrivial A] (grade : ℤ → Submodule k A) [GradedAlgebra grade]
    (L : (DGCat.ofOrderGradedAlgebra grade).LeftModule)
    (x : (L.obj ()).V) (hx : (L.obj ()).d x = 0) (hdeg : x ∈ (L.obj ()).deg 0 0)
    (hcof : (LeftModule.cone (L.ofElement () x hx hdeg)).HasRelativeBound 0) :
    ¬ ∃ w, (L.obj ()).d w = x :=
  regular_not_primitive_of_cofiber_bound L () x hx hdeg hcof
    (ofOrderGradedAlgebra_coyoneda_cohGE_zero grade)
    (ofOrderGradedAlgebra_id_cls_ne_zero grade)

/-- Contrapositive of `barPairWith_mapH_eq_zero_of_primitive`: a single nonzero `barClass`
witnesses that `x` is not a coboundary. -/
theorem not_primitive_of_barClass_ne_zero (M : C.RightModule) (L : C.LeftModule) (c : C.Obj)
    (m : (M.obj c).V) (x : (L.obj c).V) (hm : (M.obj c).d m = 0)
    (hx : (L.obj c).d x = 0) (hdeg : x ∈ (L.obj c).deg 0 0)
    (hne : barClass M L c m x hm hx hdeg ≠ 0) :
    ¬ ∃ w, (L.obj c).d w = x :=
  fun h => hne (barClass_eq_zero_of_right_primitive M L c m x hm hx hdeg h)

/-- Cohomology-level unit-action non-annihilation: if `σ ∘ τ = id` up to a coboundary and `τ`
annihilates `[x]`, then `[x] = 0`. -/
theorem cls_eq_zero_of_unit_act (L : C.LeftModule) (a : C.Obj)
    (x : (L.obj a).V) (hx : (L.obj a).d x = 0) (τ σ : (C.Hom a a).V)
    (hσ : (C.Hom a a).d σ = 0) (hσdeg : σ ∈ (C.Hom a a).deg 0 0)
    (hinv : ∃ z, (C.Hom a a).d z = C.compL a a a σ τ - C.id a)
    (hkill : ∃ v, (L.obj a).d v = L.actL a a τ x) :
    (L.obj a).cls x hx = 0 :=
  ((L.obj a).cls_eq_zero_iff_exists x hx).mpr
    (L.exists_primitive_of_unit_act a x hx τ σ hσ hσdeg hinv hkill)

/-- **Cofiber-map transfer of regular-module tests (`CofiberMap` × `RegularModule`):** over a
field, an objectwise quasi-isomorphism `v : L → L'` sending `x` to `x'` transfers the cofiber
relative bound `0`, regular-module injectivity, and non-primitivity. -/
theorem regular_cofiber_bound_transfer {K : Type} [Field K] {D : DGCat K}
    {L L' : D.LeftModule} (v : L.Hom L') (hv : ∀ c, (v.app c).QuasiIso)
    (a : D.Obj) (x : (L.obj a).V) (hx : (L.obj a).d x = 0) (hdeg : x ∈ (L.obj a).deg 0 0) :
    (LeftModule.cone (L.ofElement a x hx hdeg)).HasRelativeBound 0 ↔
      (LeftModule.cone (L'.ofElement a ((v.app a).f x) ((v.app a).map_closed hx)
        ((v.app a).deg_le 0 0 hdeg))).HasRelativeBound 0 := by
  have hcomm : ∀ c f, (v.app c).f (((L.ofElement a x hx hdeg).app c).f f) =
      ((L'.ofElement a ((v.app a).f x) ((v.app a).map_closed hx)
        ((v.app a).deg_le 0 0 hdeg)).app c).f f := fun c f => v.app_actL a c f x
  exact leftModule_coneMap_hasRelativeBound_iff
    (L.ofElement a x hx hdeg)
    (L'.ofElement a ((v.app a).f x) ((v.app a).map_closed hx) ((v.app a).deg_le 0 0 hdeg))
    v hcomm hv 0

end RegularModuleResults

/-! ### Part 4C: Scalar dg categories & scalar dg functors
(`ScalarFunctor` × `DGCat` × `FullBar` × `OrderGraded` × `RegularModule`) -/

section ScalarFunctorResults

variable {k : Type} [Field k]

/-- The one-object dg category `DGCat.ofAlgebra k` of a field `k` is a scalar dg category. -/
theorem ofAlgebra_field_isScalar (k : Type) [Field k] :
    (DGCat.ofAlgebra (k := k) k).IsScalar where
  subsingleton := show Subsingleton Unit from inferInstance
  span _ f := by
    let fk : k := f
    exact ⟨fk, by change fk = fk • (1 : k); simp⟩
  id_ne _ := show (1 : k) ≠ 0 from one_ne_zero
  d_zero _ := rfl

/-- Any full subcategory of a scalar dg category is again a scalar dg category. -/
theorem fullSubcategory_isScalar {C : DGCat k} (h : C.IsScalar) (P : C.Obj → Prop) :
    (C.fullSubcategory P).IsScalar where
  subsingleton := ⟨fun ⟨a, _⟩ ⟨b, _⟩ => Subtype.ext (h.subsingleton.elim a b)⟩
  span a f := h.span a.val f
  id_ne a := h.id_ne a.val
  d_zero a := h.d_zero a.val

/-- Every nonzero bidegree `(p, q) ≠ (0, 0)` of a Hom complex in a scalar dg category is `⊥`. -/
theorem isScalar_hom_deg_eq_bot_of_ne_zero {C : DGCat k} (h : C.IsScalar) (a b : C.Obj)
    {p q : ℤ} (hne : (p, q) ≠ ((0 : ℤ), (0 : ℤ))) :
    (C.Hom a b).deg p q = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro f hf
  have hc : h.coord a b f = 0 := h.coord_eq_zero_of_mem_deg hne hf
  rw [h.coord_spec a b f, hc, zero_smul]

/-- Every Hom complex of a scalar dg category satisfies `CohGE 0`. -/
theorem isScalar_hom_cohGE_zero {C : DGCat k} (h : C.IsScalar) (a b : C.Obj) :
    (C.Hom a b).CohGE 0 := by
  intro m hm
  apply bot_unique
  refine iSup_le fun p => fun ξ hξ => ?_
  obtain ⟨f, hf, hdeg, rfl⟩ := GComplex.exists_cls_of_mem_Hdeg (C.Hom a b) hξ
  have hne : (p, m - p) ≠ ((0 : ℤ), (0 : ℤ)) := fun he => by
    have h1 := congrArg Prod.fst he
    have h2 := congrArg Prod.snd he
    omega
  rw [isScalar_hom_deg_eq_bot_of_ne_zero h a b hne, Submodule.mem_bot] at hdeg
  exact (Submodule.mem_bot k).mpr
    (((C.Hom a b).cls_eq_zero_iff_exists f hf).mpr ⟨0, by rw [map_zero]; exact hdeg.symm⟩)

/-- Every regular right module `C.coyoneda a` of a scalar dg category satisfies `CohGE 0`. -/
theorem isScalar_coyoneda_cohGE_zero {C : DGCat k} (h : C.IsScalar) (a : C.Obj) :
    (C.coyoneda a).CohGE 0 :=
  fun b => isScalar_hom_cohGE_zero h b a

/-- The identity cohomology class in a scalar dg category is nonzero. -/
theorem isScalar_id_cls_ne_zero {C : DGCat k} (h : C.IsScalar) (a : C.Obj) :
    (C.Hom a a).cls (C.id a) (C.id_closed a) ≠ 0 := by
  intro heq
  obtain ⟨y, hy⟩ := ((C.Hom a a).cls_eq_zero_iff_exists (C.id a) (C.id_closed a)).mp heq
  rw [h.d_zero a, LinearMap.zero_apply] at hy
  exact h.id_ne a hy.symm

/-- Linear equivalence identifying each Hom module of a scalar dg category with the field `k`. -/
def isScalarCoordEquiv {C : DGCat k} (h : C.IsScalar) (a b : C.Obj) :
    (C.Hom a b).V ≃ₗ[k] k where
  toLinearMap := h.coordₗ a b
  invFun c := c • h.idTo a b
  left_inv f := (h.coord_spec a b f).symm
  right_inv _ := h.coord_unique rfl

/-- Linear equivalence identifying the cohomology `(C.Hom a b).H` of a scalar dg category with
the field `k`. -/
def isScalarHomHEquiv {C : DGCat k} (h : C.IsScalar) (a b : C.Obj) :
    (C.Hom a b).H ≃ₗ[k] k := by
  have hd : ∀ f : (C.Hom a b).V, (C.Hom a b).d f = 0 := fun f => by
    rw [h.d_eq_zero a b, LinearMap.zero_apply]
  let toH : (C.Hom a b).V →ₗ[k] (C.Hom a b).H :=
    (Submodule.mkQ _).comp ((LinearMap.id : (C.Hom a b).V →ₗ[k] _).codRestrict _ hd)
  have hbij : Function.Bijective toH := by
    refine ⟨(injective_iff_map_eq_zero _).mpr fun f hf => ?_, fun ξ => ?_⟩
    · obtain ⟨y, hy⟩ := ((C.Hom a b).cls_eq_zero_iff_exists f (hd f)).mp hf
      rw [h.d_eq_zero a b, LinearMap.zero_apply] at hy
      exact hy.symm
    · obtain ⟨f, _, rfl⟩ := GComplex.exists_cls ξ
      exact ⟨f, rfl⟩
  exact (LinearEquiv.ofBijective toH hbij).symm.trans (isScalarCoordEquiv h a b)

/-- Pointwise evaluation formula for the scalar functor `h.functor D d`. -/
theorem isScalar_functor_map_apply {C D : DGCat k} (h : C.IsScalar) (d : D.Obj)
    (a b : C.Obj) (f : (C.Hom a b).V) :
    ((h.functor D d).map a b).f f = h.coord a b f • D.id d :=
  rfl

/-- Composing a scalar functor with any dg functor `G : D → E` recovers the scalar functor to
`G.obj d` on every morphism. -/
theorem isScalar_functor_comp_map {C D E : DGCat k} (h : C.IsScalar) (d : D.Obj)
    (G : DGFunctor D E) (a b : C.Obj) (f : (C.Hom a b).V) :
    (((h.functor D d).comp G).map a b).f f = ((h.functor E (G.obj d)).map a b).f f := by
  change (G.map d d).f (h.coord a b f • D.id d) = h.coord a b f • E.id (G.obj d)
  rw [map_smul, G.map_id]

/-- Full iff characterization of `IsQuasiFullyFaithful` for a scalar functor out of a nonempty
scalar dg category. -/
theorem isScalar_functor_isQuasiFullyFaithful_iff {C D : DGCat k} (h : C.IsScalar)
    (a₀ : C.Obj) (d : D.Obj) :
    (h.functor D d).IsQuasiFullyFaithful ↔
      (∀ ξ : (D.Hom d d).H, ∃ c : k, ξ = c • (D.Hom d d).cls (D.id d) (D.id_closed d)) ∧
      (D.Hom d d).cls (D.id d) (D.id_closed d) ≠ 0 := by
  constructor
  · intro hq
    have hd : ∀ f : (C.Hom a₀ a₀).V, (C.Hom a₀ a₀).d f = 0 := fun f => by
      rw [h.d_eq_zero a₀ a₀, LinearMap.zero_apply]
    have key : ∀ f : (C.Hom a₀ a₀).V,
        ((h.functor D d).map a₀ a₀).mapH ((C.Hom a₀ a₀).cls f (hd f)) =
          h.coord a₀ a₀ f • (D.Hom d d).cls (D.id d) (D.id_closed d) := fun _ => rfl
    refine ⟨fun ξ => ?_, fun hid => ?_⟩
    · obtain ⟨η, hη⟩ := (hq a₀ a₀).2 ξ
      obtain ⟨f, _, rfl⟩ := GComplex.exists_cls η
      exact ⟨h.coord a₀ a₀ f, hη.symm.trans (key f)⟩
    · have h0 : ((h.functor D d).map a₀ a₀).mapH
          ((C.Hom a₀ a₀).cls (C.id a₀) (C.id_closed a₀)) = 0 :=
        (key (C.id a₀)).trans (by rw [h.coord_id, one_smul]; exact hid)
      exact isScalar_id_cls_ne_zero h a₀ ((hq a₀ a₀).1 (h0.trans (map_zero _).symm))
  · rintro ⟨hspan, hne⟩
    exact h.functor_isQuasiFullyFaithful D d hspan hne

/-- **Scalar regular-module cofiber test (`ScalarFunctor` × `RegularModule`):** over ANY scalar
dg category `C`, a cofiber bound `0` at `x ∈ L a` automatically implies that `x` is not a
coboundary (with zero additional hypotheses on `C`). -/
theorem isScalar_not_primitive_of_cofiber_bound {C : DGCat k} (h : C.IsScalar)
    (L : C.LeftModule) (a : C.Obj) (x : (L.obj a).V) (hx : (L.obj a).d x = 0)
    (hdeg : x ∈ (L.obj a).deg 0 0)
    (hcof : (LeftModule.cone (L.ofElement a x hx hdeg)).HasRelativeBound 0) :
    ¬ ∃ w, (L.obj a).d w = x :=
  regular_not_primitive_of_cofiber_bound L a x hx hdeg hcof
    (isScalar_coyoneda_cohGE_zero h a) (isScalar_id_cls_ne_zero h a)

/-- **Scalar functor into an order-graded dg algebra (`ScalarFunctor` × `OrderGraded`):** the
scalar functor from a nonempty scalar dg category into `ofOrderGradedAlgebra grade` is
quasi-fully-faithful iff `A` is spanned by `1` and nontrivial. -/
theorem isScalar_functor_to_orderGraded_iff {C : DGCat k} (h : C.IsScalar) (a₀ : C.Obj)
    {A : Type} [Ring A] [Algebra k A] (grade : ℤ → Submodule k A) [GradedAlgebra grade] :
    (h.functor (DGCat.ofOrderGradedAlgebra grade) ()).IsQuasiFullyFaithful ↔
      (∀ x : A, ∃ c : k, x = c • (1 : A)) ∧ (1 : A) ≠ 0 := by
  rw [isScalar_functor_isQuasiFullyFaithful_iff (D := DGCat.ofOrderGradedAlgebra grade) h a₀ ()]
  let e := ofOrderGradingClassEquiv grade (DirectSum.Decomposition.isInternal grade)
  have he1 : e (1 : A) = ((DGCat.ofOrderGradedAlgebra grade).Hom () ()).cls
      ((DGCat.ofOrderGradedAlgebra grade).id ())
      ((DGCat.ofOrderGradedAlgebra grade).id_closed ()) := rfl
  constructor
  · rintro ⟨hspan, hne⟩
    refine ⟨fun x => ?_, fun h1 => hne (by rw [← he1, h1, map_zero])⟩
    obtain ⟨c, hc⟩ := hspan (e x)
    refine ⟨c, e.injective ?_⟩
    rw [map_smul, he1, hc]
  · rintro ⟨hspan, hne⟩
    refine ⟨fun ξ => ?_, fun h0 => hne (e.injective (by rw [he1, h0, map_zero]))⟩
    obtain ⟨x, rfl⟩ := e.surjective ξ
    obtain ⟨c, rfl⟩ := hspan x
    exact ⟨c, by rw [map_smul, he1]⟩

end ScalarFunctorResults

/-! ### Part 4D: Bundled Order-Graded, Regular-Module & Scalar-Functor Package -/

/-- Bundled interface uniting `OrderGraded`, `RegularModule`, `ScalarFunctor`, `DGCat`,
`FullBar`, and `CofiberMap`. -/
structure OrderGradedRegularScalarPackage {k A : Type} [Field k] [Ring A] [Algebra k A]
    (grade : ℤ → Submodule k A) [GradedAlgebra grade]
    {C : DGCat k} (hScalar : C.IsScalar) (a₀ : C.Obj) (P : C.Obj → Prop)
    (L : (DGCat.ofOrderGradedAlgebra grade).LeftModule)
    (x : (L.obj ()).V) (hx : (L.obj ()).d x = 0) (hdeg : x ∈ (L.obj ()).deg 0 0) where
  /-- Identification `A ≃ₗ[k] H(orderComplex grade)`. -/
  orderCohomologyEquiv : A ≃ₗ[k] (DGCat.orderComplex grade).H
  /-- Identification `H(C.Hom a₀ a₀) ≃ₗ[k] k`. -/
  scalarHomEquiv : (C.Hom a₀ a₀).H ≃ₗ[k] k
  /-- The regular right module of `ofOrderGradedAlgebra grade` satisfies `CohGE 0`. -/
  orderCoyonedaCohGE : ((DGCat.ofOrderGradedAlgebra grade).coyoneda ()).CohGE 0
  /-- The regular right module of `C` satisfies `CohGE 0`. -/
  scalarCoyonedaCohGE : (C.coyoneda a₀).CohGE 0
  /-- Full subcategory `C.fullSubcategory P` remains scalar. -/
  fullSubScalar : (C.fullSubcategory P).IsScalar
  /-- `DGCat.ofAlgebra k` is scalar. -/
  fieldAlgebraScalar : (DGCat.ofAlgebra (k := k) k).IsScalar
  /-- Order-graded regular-module injectivity from a cofiber bound `0`. -/
  orderRegularInjective :
    (LeftModule.cone (L.ofElement () x hx hdeg)).HasRelativeBound 0 →
      ∀ a : A,
        (L.ofElementApp () x hx hdeg ()).mapH
          (GComplex.ofOrderGradingClass grade (DirectSum.Decomposition.isInternal grade) a) = 0 →
        a = 0
  /-- Quasi-fully-faithful criterion for the scalar functor into `ofOrderGradedAlgebra grade`. -/
  scalarToOrderQFFIff :
    (hScalar.functor (DGCat.ofOrderGradedAlgebra grade) ()).IsQuasiFullyFaithful ↔
      (∀ y : A, ∃ c : k, y = c • (1 : A)) ∧ (1 : A) ≠ 0

/-- Canonical constructor for `OrderGradedRegularScalarPackage`. -/
def buildOrderGradedRegularScalarPackage {k A : Type} [Field k] [Ring A] [Algebra k A]
    (grade : ℤ → Submodule k A) [GradedAlgebra grade]
    {C : DGCat k} (hScalar : C.IsScalar) (a₀ : C.Obj) (P : C.Obj → Prop)
    (L : (DGCat.ofOrderGradedAlgebra grade).LeftModule)
    (x : (L.obj ()).V) (hx : (L.obj ()).d x = 0) (hdeg : x ∈ (L.obj ()).deg 0 0) :
    OrderGradedRegularScalarPackage grade hScalar a₀ P L x hx hdeg where
  orderCohomologyEquiv := ofOrderGradingClassEquiv grade (DirectSum.Decomposition.isInternal grade)
  scalarHomEquiv := isScalarHomHEquiv hScalar a₀ a₀
  orderCoyonedaCohGE := ofOrderGradedAlgebra_coyoneda_cohGE_zero grade
  scalarCoyonedaCohGE := isScalar_coyoneda_cohGE_zero hScalar a₀
  fullSubScalar := fullSubcategory_isScalar hScalar P
  fieldAlgebraScalar := ofAlgebra_field_isScalar k
  orderRegularInjective hcof a h0 :=
    regular_injective_of_orderGraded_cofiber_bound grade L x hx hdeg hcof a h0
  scalarToOrderQFFIff := isScalar_functor_to_orderGraded_iff hScalar a₀ grade

end OrderGradedRegularScalar

/-! ## Section 5: Master DGCat Bar-Section, Telescope, Balancing & Regular-Scalar Assembly -/

section MasterAssembly

attribute [local instance] TrivSqZeroExt.algebraBase

/-- Top-level bundled master package uniting all fifteen pure-library leaves across
`DirectedTelescopeWidthPackage`, `BarSectionHigherAssocCofiberPackage`,
`DualNumberBalancingSupportPackage`, and `OrderGradedRegularScalarPackage`. -/
structure DGCatBarSectionTelescopeMasterPackage {K AAlg : Type} [Field K] [Ring AAlg]
    [Algebra K AAlg] (grade : ℤ → Submodule K AAlg) [GradedAlgebra grade]
    {C D CScal : DGCat K} (M : C.RightModule) (L : C.LeftModule) (w : C.Obj → ℕ)
    {AT BT : GComplex K} (fT : GComplex.Hom AT AT) (gT : GComplex.Hom BT BT)
    (φT : GComplex.Hom AT BT) (hφT : ∀ x, φT.f (fT.f x) = gT.f (φT.f x))
    (MD : D.RightModule) (P : Bimodule C D) (X : C.LeftModule)
    {ASec BSec : GComplex K} (fSec : GComplex.Hom ASec BSec) (tSec : BSec.V →ₗ[K] ASec.V)
    {LH LH' : C.LeftModule} (F : BarHigher.Operations LH LH') (hF : BarHigher.DegreeZero F)
    (h₀ : ∀ c, (LH'.obj c).d ∘ₗ F 0 c = F 0 c ∘ₗ (LH.obj c).d)
    (hstep : ∀ n c, (LH'.obj c).d ∘ₗ F (n + 1) c -
      F (n + 1) c ∘ₗ (barT LH (n + 1) c).d = BarHigher.endpointResidual F n c)
    {L₁ L₂ L₃ : C.LeftModule} (φC : L₁.Hom L₂) (ψC : L₁.Hom L₃) (vC : L₂.Hom L₃)
    (hvφC : ∀ c x, (vC.app c).f ((φC.app c).f x) = (ψC.app c).f x)
    (hScalar : CScal.IsScalar) (a₀ : CScal.Obj) (PSub : CScal.Obj → Prop)
    (LOrd : (DGCat.ofOrderGradedAlgebra grade).LeftModule)
    (xOrd : (LOrd.obj ()).V) (hxOrd : (LOrd.obj ()).d xOrd = 0)
    (hdegOrd : xOrd ∈ (LOrd.obj ()).deg 0 0) where
  /-- Section 1 package: filtered chain colimits, full width stages, and endomorphism telescopes. -/
  directedTelescopePkg : DirectedTelescopeWidthPackage M L w fT gT φT hφT
  /-- Section 2 package: chain sections, higher bar chains, module reassociation, and cofibers. -/
  barSectionAssocPkg :
    BarSectionHigherAssocCofiberPackage MD P X fSec tSec F hF h₀ hstep φC ψC vC hvφC
  /-- Section 3 package: dual-number diagonal resolution, ground-bar balancing, and support. -/
  dualNumberPkg : DualNumberBalancingSupportPackage K
  /-- Section 4 package: order-graded algebras, regular-module cofiber tests, and scalar
  functors. -/
  orderRegularScalarPkg :
    OrderGradedRegularScalarPackage grade hScalar a₀ PSub LOrd xOrd hxOrd hdegOrd

/-- Canonical constructor for `DGCatBarSectionTelescopeMasterPackage`. -/
def buildDGCatBarSectionTelescopeMasterPackage {K AAlg : Type} [Field K] [Ring AAlg]
    [Algebra K AAlg] (grade : ℤ → Submodule K AAlg) [GradedAlgebra grade]
    {C D CScal : DGCat K} (M : C.RightModule) (L : C.LeftModule) (w : C.Obj → ℕ)
    {AT BT : GComplex K} (fT : GComplex.Hom AT AT) (gT : GComplex.Hom BT BT)
    (φT : GComplex.Hom AT BT) (hφT : ∀ x, φT.f (fT.f x) = gT.f (φT.f x))
    (MD : D.RightModule) (P : Bimodule C D) (X : C.LeftModule)
    {ASec BSec : GComplex K} (fSec : GComplex.Hom ASec BSec) (tSec : BSec.V →ₗ[K] ASec.V)
    {LH LH' : C.LeftModule} (F : BarHigher.Operations LH LH') (hF : BarHigher.DegreeZero F)
    (h₀ : ∀ c, (LH'.obj c).d ∘ₗ F 0 c = F 0 c ∘ₗ (LH.obj c).d)
    (hstep : ∀ n c, (LH'.obj c).d ∘ₗ F (n + 1) c -
      F (n + 1) c ∘ₗ (barT LH (n + 1) c).d = BarHigher.endpointResidual F n c)
    {L₁ L₂ L₃ : C.LeftModule} (φC : L₁.Hom L₂) (ψC : L₁.Hom L₃) (vC : L₂.Hom L₃)
    (hvφC : ∀ c x, (vC.app c).f ((φC.app c).f x) = (ψC.app c).f x)
    (hScalar : CScal.IsScalar) (a₀ : CScal.Obj) (PSub : CScal.Obj → Prop)
    (LOrd : (DGCat.ofOrderGradedAlgebra grade).LeftModule)
    (xOrd : (LOrd.obj ()).V) (hxOrd : (LOrd.obj ()).d xOrd = 0)
    (hdegOrd : xOrd ∈ (LOrd.obj ()).deg 0 0) :
    DGCatBarSectionTelescopeMasterPackage grade M L w fT gT φT hφT MD P X fSec tSec F hF h₀
      hstep φC ψC vC hvφC hScalar a₀ PSub LOrd xOrd hxOrd hdegOrd where
  directedTelescopePkg := buildDirectedTelescopeWidthPackage M L w fT gT φT hφT
  barSectionAssocPkg :=
    buildBarSectionHigherAssocCofiberPackage MD P X fSec tSec F hF h₀ hstep φC ψC vC hvφC
  dualNumberPkg := buildDualNumberBalancingSupportPackage K
  orderRegularScalarPkg :=
    buildOrderGradedRegularScalarPackage grade hScalar a₀ PSub LOrd xOrd hxOrd hdegOrd

/-- **Master Theorem 1 (Directed Chain Colimits, Full-Width Bar Exhaustion & Endomorphism
Telescopes).**
Unites `DirectedComplex`, `FullBar`, `EndTelescopeFractions`, `EndTelescopeMaps`, `DGCat`, and
`CofiberMap`: delivers simultaneously the chain bijection and quasi-isomorphism between the
filtered colimit of full-width bar stages and `barTensor M L`, finite-stage lifting and vanishing,
`CohGE` descent from width stages, fraction-module localization `IsLocalizedModule`, arbitrary-
stage telescope quasi-isomorphism criteria, nilpotence acyclicity, and local quasi-isomorphism
criteria for `telescopeMap`. -/
theorem master_directed_width_telescope_fractions {k : Type} [CommRing k] {C : DGCat k}
    (M : C.RightModule) (L : C.LeftModule) (w : C.Obj → ℕ)
    {A B : GComplex k} (f : GComplex.Hom A A) (g : GComplex.Hom B B)
    (φ : GComplex.Hom A B) (hφ : ∀ x, φ.f (f.f x) = g.f (φ.f x)) (d : ℤ) (i : ℕ) :
    Function.Bijective (fullBarWidthColimitMap M L w).f ∧
    (fullBarWidthColimitMap M L w).QuasiIso ∧
    ((∀ n : ℕ, (fullBar (fun c => w c ≤ n) M L).CohGE d) → (barTensor M L).CohGE d) ∧
    (∀ n : ℕ, (fullBarWidthSubcomplex M L w n).complex.CohGE d ↔
      (fullBar (fun c => w c ≤ n) M L).CohGE d) ∧
    (telescopeEnd f).QuasiIso ∧
    IsLocalizedModule (Submonoid.powers (X : k[X])) (telescopeFractionMap f) ∧
    ((telescopeIncl f i).QuasiIso ↔ Function.Bijective f.mapH) ∧
    ((endTelescope f).colimit.Acyclic ↔ ∀ ξ : A.H, ∃ n : ℕ, (f.mapH ^ n) ξ = 0) ∧
    ((telescopeMap φ hφ).QuasiIso ↔
      (∀ ξ : A.H, φ.mapH ξ = 0 → ∃ n : ℕ, (f.mapH ^ n) ξ = 0) ∧
        ∀ η : B.H, ∃ (n : ℕ) (ξ : A.H), (g.mapH ^ n) η = φ.mapH ξ) :=
  ⟨fullBarWidthColimitMap_bijective M L w,
   fullBarWidthColimitMap_quasiIso M L w,
   barTensor_cohGE_of_fullBarWidth M L w,
   fun n => fullBarWidthSubcomplex_cohGE_iff M L w n d,
   telescopeEnd_quasiIso f,
   isLocalizedModule_telescope f,
   telescopeIncl_quasiIso_iff f i,
   telescope_acyclic_iff_locallyNilpotent f,
   telescopeMap_quasiIso_iff φ hφ⟩

/-- **Master Theorem 2 (Bar Chain Sections, Higher Bar Chains, Module Reassociation & Cofiber
Comparisons).**
Unites `DGCat`, `BarChainSection`, `BarHigherChain`, `BarModuleAssoc`, `CofiberMap`, and
`FullBar`: delivers simultaneously graded-to-chain section correction preserving length-zero bar
pairings and yielding a quasi-isomorphism, endpoint-to-all-length higher bar equations and unit
realization, module-endpoint reassociation `CohGE` and acyclicity equivalences, and cofiber
five-lemma relative-bound invariance on both left and right modules. -/
theorem master_bar_section_higher_assoc_cofiber {K : Type} [Field K] {C D : DGCat K}
    (M : D.RightModule) (P : Bimodule C D) (X : C.LeftModule)
    {A : GComplex K} (M₀ : C.RightModule) (L₀ : C.LeftModule)
    (f : GComplex.Hom A (barTensor M₀ L₀)) (hf : f.QuasiIso)
    (t : (barTensor M₀ L₀).V →ₗ[K] A.V) (ht : ∀ x, f.f (t x) = x)
    (htdeg : ∀ h q : ℤ, ∀ x ∈ (barTensor M₀ L₀).deg h q, t x ∈ A.deg h q)
    (hzero : ∀ c (m : (M₀.obj c).V) (x : (L₀.obj c).V),
      A.d (t ((barPair M₀ L₀ c).f (m ⊗ₜ[K] x))) =
        t ((barTensor M₀ L₀).d ((barPair M₀ L₀ c).f (m ⊗ₜ[K] x))))
    {LH LH' : C.LeftModule} (F : BarHigher.Operations LH LH') (hF : BarHigher.DegreeZero F)
    (h₀ : ∀ c, (LH'.obj c).d ∘ₗ F 0 c = F 0 c ∘ₗ (LH.obj c).d)
    (hstep : ∀ n c, (LH'.obj c).d ∘ₗ F (n + 1) c -
      F (n + 1) c ∘ₗ (barT LH (n + 1) c).d = BarHigher.endpointResidual F n c)
    {L₁ L₂ L₃ : C.LeftModule} (φ : L₁.Hom L₂) (ψ : L₁.Hom L₃) (v : L₂.Hom L₃)
    (hvφ : ∀ c x, (v.app c).f ((φ.app c).f x) = (ψ.app c).f x)
    {M₁ M₂ M₃ : C.RightModule} (φR : M₁.Hom M₂) (ψR : M₁.Hom M₃) (vR : M₂.Hom M₃)
    (hvφR : ∀ c x, (vR.app c).f ((φR.app c).f x) = (ψR.app c).f x)
    (n : ℤ) :
    (∃ s : GComplex.Hom (barTensor M₀ L₀) A, s.QuasiIso ∧
      (∀ x, f.f (s.f x) = x) ∧
      (∀ c (m : (M₀.obj c).V) (x : (L₀.obj c).V),
        s.f ((barPair M₀ L₀ c).f (m ⊗ₜ[K] x)) = t ((barPair M₀ L₀ c).f (m ⊗ₜ[K] x)))) ∧
    (∀ n m c, (barT LH' m c).d ∘ₗ BarHigher.entry F n m c -
      BarHigher.entry F n m c ∘ₗ (barT LH n c).d = BarHigher.faceResidual F n m c) ∧
    (∀ c x, (BarHigher.leftCoherentMap F hF h₀ hstep c).chainMap.f x = BarHigher.realize F c x) ∧
    (∀ c, (BarHigher.leftCoherentMap (BarHigher.unit LH) (BarHigher.unit_degree LH)
      (unit_h₀ LH) (unit_hstep LH) c).chainMap.QuasiIso) ∧
    ((barTensor M (P.tensorLeft X)).CohGE n ↔ (barTensor (P.tensorRight M) X).CohGE n) ∧
    ((barTensor M (P.tensorLeft X)).Acyclic ↔ (barTensor (P.tensorRight M) X).Acyclic) ∧
    ((∀ c, (v.app c).QuasiIso) →
      ((LeftModule.cone φ).HasRelativeBound n ↔ (LeftModule.cone ψ).HasRelativeBound n)) ∧
    ((∀ c, (vR.app c).QuasiIso) →
      ((RightModule.cone φR).HasRelativeBound n ↔ (RightModule.cone ψR).HasRelativeBound n)) :=
  ⟨exists_chain_section_barPair_preserving M₀ L₀ f hf t ht htdeg hzero,
   BarHigher.entry_chain F h₀ hstep,
   leftCoherentMap_chainMap_apply F hF h₀ hstep,
   leftCoherentMap_unit_quasiIso LH,
   barModuleAssoc_cohGE_iff M P X n,
   barModuleAssoc_acyclic_iff M P X,
   fun hv => leftModule_coneMap_hasRelativeBound_iff φ ψ v hvφ hv n,
   fun hvR => rightModule_coneMap_hasRelativeBound_iff φR ψR vR hvφR hvR n⟩

/-- **Master Theorem 3 (Dual-Number Diagonal Resolution, Ground-Bar Balancing & Prime Support).**
Unites `DualNumberDiagonal`, `GroundBarBalancing`, `BarStringSupport`, and `DGCat`: delivers
simultaneously the kernel characterization `range groundD₂ = ker sndHom`, the surviving `1[ε]1`
Tor class vs. its vanishing balanced tensor, the residue identity across `incidentCoordinates`,
the vanishing of all differentials in `diagonalCaps ⊗ diagonalComplex`, the prime support witness
`diagonalResiduePrime k ∈ Module.support (DualNumber (DualNumber k)) (DiagonalTor₁ k)`, and
support descent across restriction of scalars and direct sums. -/
theorem master_dual_number_diagonal_balancing_support (k : Type) [Field k]
    {R I : Type*} [CommRing R] (T M : I → Type*)
    [∀ i, CommRing (T i)] [∀ i, Algebra R (T i)]
    [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)] [∀ i, Module (T i) (M i)]
    [∀ i, IsScalarTower R (T i) (M i)] (p : PrimeSpectrum R) :
    (LinearMap.range (groundD₂ (k := k)) = LinearMap.ker (TrivSqZeroExt.sndHom k k)) ∧
    ((LinearMap.range (groundD₂ (k := k))).mkQ ε ≠ 0) ∧
    (groundH₁Equiv ((LinearMap.range (groundD₂ (k := k))).mkQ ε) = 1) ∧
    ((1 : k) ⊗ₜ[DualNumber k] ((ε : DualNumber k) ⊗ₜ[DualNumber k] (1 : k)) = 0) ∧
    (∀ a b : DualNumber k,
      diagonalResidue (incidentCoordinates k (a ⊗ₜ[k] b)) = residue (groundD₂ (a ⊗ₜ[k] b))) ∧
    (∀ i j : ℕ,
      (((CategoryTheory.MonoidalCategory.tensorLeft (diagonalCaps k)).mapHomologicalComplex
        (ComplexShape.down ℕ)).obj (diagonalComplex k)).d i j = 0) ∧
    (diagonalResiduePrime k ∈ Module.support (DualNumber (DualNumber k)) (DiagonalTor₁ k)) ∧
    (fieldBotPrime k ∈
      Module.support k (DualNumber k ⧸ LinearMap.range (groundD₂ (k := k)))) ∧
    (p ∈ Module.support R (⨁ i, M i) ↔
      ∃ i, ∃ q ∈ Module.support (T i) (M i),
        (q.comap (algebraMap R (T i))).asIdeal ≤ p.asIdeal) ∧
    ((DGCat.ofAlgebra (k := k) (DualNumber k)).Hom () ()).CohGE 0 :=
  ⟨range_groundD₂_eq_ker_snd,
   ground_eps_ne_zero,
   groundH₁Equiv_eps,
   balanced_eps_eq_zero,
   diagonalResidue_incidentCoordinates_eq_residue_groundD₂,
   derivedDiagonal_d_zero,
   diagonalResiduePrime_mem_support_diagonalTor₁,
   bot_mem_support_groundH₁,
   mem_support_directSum_iff_exists_support_comap_le T M p,
   ofAlgebra_hom_cohGE_zero (DualNumber k)⟩

/-- **Master Theorem 4 (Order-Graded DG Algebras, Regular-Module Cofiber Tests & Scalar DG
Functors).**
Unites `OrderGraded`, `RegularModule`, `ScalarFunctor`, `DGCat`, `FullBar`, and `CofiberMap`:
delivers simultaneously the cohomology bijection `ofOrderGradingClass`, automatic `CohGE 0` of
regular modules over order-graded and scalar dg categories, cofiber-bound injectivity and
non-primitivity over nontrivial order-graded and scalar dg categories, cofiber-bound transfer
under objectwise quasi-isomorphisms, `IsScalar` closure for `ofAlgebra k` and `fullSubcategory`,
and the full quasi-fully-faithful criteria for order-graded homomorphisms and scalar functors. -/
theorem master_order_graded_regular_scalar_assembly {k A B : Type} [Field k] [Ring A] [Algebra k A]
    [Nontrivial A] [Ring B] [Algebra k B]
    (grade : ℤ → Submodule k A) [GradedAlgebra grade]
    (gradeB : ℤ → Submodule k B) [GradedAlgebra gradeB]
    (fAlg : A →ₐ[k] B) (hfAlg : ∀ n, grade n ≤ (gradeB n).comap fAlg.toLinearMap)
    {C : DGCat k} (hScalar : C.IsScalar) (a₀ : C.Obj) (P : C.Obj → Prop)
    (LOrd LOrd' : (DGCat.ofOrderGradedAlgebra grade).LeftModule)
    (vOrd : LOrd.Hom LOrd')
    (xOrd : (LOrd.obj ()).V) (hxOrd : (LOrd.obj ()).d xOrd = 0)
    (hdegOrd : xOrd ∈ (LOrd.obj ()).deg 0 0)
    (LScal : C.LeftModule) (xScal : (LScal.obj a₀).V) (hxScal : (LScal.obj a₀).d xScal = 0)
    (hdegScal : xScal ∈ (LScal.obj a₀).deg 0 0) :
    Function.Bijective
      (GComplex.ofOrderGradingClass grade (DirectSum.Decomposition.isInternal grade)) ∧
    ((DGCat.ofOrderGradedAlgebra grade).coyoneda ()).CohGE 0 ∧
    ((DGCat.ofOrderGradedAlgHom grade gradeB fAlg hfAlg).IsQuasiFullyFaithful ↔
      Function.Bijective fAlg) ∧
    ((LeftModule.cone (LOrd.ofElement () xOrd hxOrd hdegOrd)).HasRelativeBound 0 →
      (∀ a : A,
        (LOrd.ofElementApp () xOrd hxOrd hdegOrd ()).mapH
          (GComplex.ofOrderGradingClass grade (DirectSum.Decomposition.isInternal grade) a) = 0 →
        a = 0) ∧
      ¬ ∃ w, (LOrd.obj ()).d w = xOrd) ∧
    ((∀ c, (vOrd.app c).QuasiIso) →
      ((LeftModule.cone (LOrd.ofElement () xOrd hxOrd hdegOrd)).HasRelativeBound 0 ↔
        (LeftModule.cone (LOrd'.ofElement () ((vOrd.app ()).f xOrd)
          ((vOrd.app ()).map_closed hxOrd)
          ((vOrd.app ()).deg_le 0 0 hdegOrd))).HasRelativeBound 0)) ∧
    (DGCat.ofAlgebra (k := k) k).IsScalar ∧
    (C.fullSubcategory P).IsScalar ∧
    ((LeftModule.cone (LScal.ofElement a₀ xScal hxScal hdegScal)).HasRelativeBound 0 →
      ¬ ∃ w, (LScal.obj a₀).d w = xScal) ∧
    ((hScalar.functor (DGCat.ofOrderGradedAlgebra grade) ()).IsQuasiFullyFaithful ↔
      (∀ y : A, ∃ c : k, y = c • (1 : A)) ∧ (1 : A) ≠ 0) :=
  ⟨ofOrderGradingClass_bijective grade (DirectSum.Decomposition.isInternal grade),
   ofOrderGradedAlgebra_coyoneda_cohGE_zero grade,
   ofOrderGradedAlgHom_isQuasiFullyFaithful_iff grade gradeB fAlg hfAlg,
   fun hcof => ⟨regular_injective_of_orderGraded_cofiber_bound grade LOrd xOrd hxOrd hdegOrd hcof,
     not_primitive_of_orderGraded_cofiber_bound grade LOrd xOrd hxOrd hdegOrd hcof⟩,
   fun hv => regular_cofiber_bound_transfer vOrd hv () xOrd hxOrd hdegOrd,
   ofAlgebra_field_isScalar k,
   fullSubcategory_isScalar hScalar P,
   isScalar_not_primitive_of_cofiber_bound hScalar LScal a₀ xScal hxScal hdegScal,
   isScalar_functor_to_orderGraded_iff hScalar a₀ grade⟩

/-- **Master Theorem 5 (Unified Fifteen-Leaf DGCat Bar-Section & Telescope Assembly).**
Extracts simultaneously the flagship invariants from all four component packages inside a
`DGCatBarSectionTelescopeMasterPackage`, unifying all fifteen pure-library leaves in one
theorem. -/
theorem master_dgcat_bar_section_telescope_unification {K AAlg : Type} [Field K] [Ring AAlg]
    [Algebra K AAlg] {grade : ℤ → Submodule K AAlg} [GradedAlgebra grade]
    {C D CScal : DGCat K} {M : C.RightModule} {L : C.LeftModule} {w : C.Obj → ℕ}
    {AT BT : GComplex K} {fT : GComplex.Hom AT AT} {gT : GComplex.Hom BT BT}
    {φT : GComplex.Hom AT BT} {hφT : ∀ x, φT.f (fT.f x) = gT.f (φT.f x)}
    {MD : D.RightModule} {P : Bimodule C D} {X : C.LeftModule}
    {ASec BSec : GComplex K} {fSec : GComplex.Hom ASec BSec} {tSec : BSec.V →ₗ[K] ASec.V}
    {LH LH' : C.LeftModule} {F : BarHigher.Operations LH LH'} {hF : BarHigher.DegreeZero F}
    {h₀ : ∀ c, (LH'.obj c).d ∘ₗ F 0 c = F 0 c ∘ₗ (LH.obj c).d}
    {hstep : ∀ n c, (LH'.obj c).d ∘ₗ F (n + 1) c -
      F (n + 1) c ∘ₗ (barT LH (n + 1) c).d = BarHigher.endpointResidual F n c}
    {L₁ L₂ L₃ : C.LeftModule} {φC : L₁.Hom L₂} {ψC : L₁.Hom L₃} {vC : L₂.Hom L₃}
    {hvφC : ∀ c x, (vC.app c).f ((φC.app c).f x) = (ψC.app c).f x}
    {hScalar : CScal.IsScalar} {a₀ : CScal.Obj} {PSub : CScal.Obj → Prop}
    {LOrd : (DGCat.ofOrderGradedAlgebra grade).LeftModule}
    {xOrd : (LOrd.obj ()).V} {hxOrd : (LOrd.obj ()).d xOrd = 0}
    {hdegOrd : xOrd ∈ (LOrd.obj ()).deg 0 0}
    (MP : DGCatBarSectionTelescopeMasterPackage grade M L w fT gT φT hφT MD P X fSec tSec F hF
      h₀ hstep φC ψC vC hvφC hScalar a₀ PSub LOrd xOrd hxOrd hdegOrd)
    (d : ℤ) :
    (fullBarWidthColimitMap M L w).QuasiIso ∧
    IsLocalizedModule (Submonoid.powers (Polynomial.X : K[X])) (telescopeFractionMap fT) ∧
    ((barTensor MD (P.tensorLeft X)).CohGE d ↔ (barTensor (P.tensorRight MD) X).CohGE d) ∧
    (∀ c x, (BarHigher.leftCoherentMap F hF h₀ hstep c).chainMap.f x = BarHigher.realize F c x) ∧
    ((LinearMap.range (groundD₂ (k := K))).mkQ ε ≠ 0 ∧
      (1 : K) ⊗ₜ[DualNumber K] ((ε : DualNumber K) ⊗ₜ[DualNumber K] (1 : K)) = 0) ∧
    (∃ q ∈ Module.support (DualNumber (DualNumber K)) (DiagonalTor₁ K),
      (q.comap (algebraMap K (DualNumber (DualNumber K)))).asIdeal ≤ (fieldBotPrime K).asIdeal) ∧
    ((DGCat.ofOrderGradedAlgebra grade).coyoneda ()).CohGE 0 ∧
    (CScal.fullSubcategory PSub).IsScalar :=
  ⟨MP.directedTelescopePkg.widthColimitQuasiIso,
   MP.directedTelescopePkg.isLocalized,
   MP.barSectionAssocPkg.assocCohGEIff d,
   MP.barSectionAssocPkg.higherRealize,
   ⟨MP.dualNumberPkg.epsContrast.1, MP.dualNumberPkg.epsContrast.2.2⟩,
   MP.dualNumberPkg.supportWitness,
   MP.orderRegularScalarPkg.orderCoyonedaCohGE,
   MP.orderRegularScalarPkg.fullSubScalar⟩

end MasterAssembly

end ExoticS4.Lib.Homological.DGCat.DGCatBarSectionTelescopeAssembly
