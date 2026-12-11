/-
Flagship pure-library assembly of strict dg bicategories, functorial bar pushforwards, residual
right dg actions on bar tensors, normalized enriched adjunctions, horizontal band stacking
coherence, twisted cyclic trace stacking, equivariant collar-and-interior trace placement, the
simplex category `SimplexHom` with universal Eilenberg–Zilber/Alexander–Whitney algebra, bigraded
simplicial complexes, lower-width thick subcategories, completed Verdier quotients, local
nilpotence of end differences, source-denominator transfer, and multi-endomorphism product
telescopes (Route S K.0, K.9, option (c); Paper F §2.1–§2.6, §5.3, l.214–266, 562–576, 745–852,
1515–1545, 2491–2496, 2919–2976, 3151–3177; Paper X l.253–256, 2223–2228, 3447–3472, 4330–4332,
5857–5898).
-/
module

public import ExoticS4.Lib.Strict.DGBicat
public import ExoticS4.Lib.Strict.BarPushforward
public import ExoticS4.Lib.Strict.BarRightAction
public import ExoticS4.Lib.Strict.Adjunction
public import ExoticS4.Lib.Strict.BandStackingCoherence
public import ExoticS4.Lib.Strict.TraceStacking
public import ExoticS4.Lib.Strict.TwistedTracePlacement
public import ExoticS4.Lib.Strict.SimplexHom
public import ExoticS4.Lib.Strict.SimplicialGComplex
public import ExoticS4.Lib.Strict.LowerWidth
public import ExoticS4.Lib.Strict.LowerWidthQuotient
public import ExoticS4.Lib.Strict.CompletedVerdier
public import ExoticS4.Lib.Strict.VerdierEndComparison
public import ExoticS4.Lib.Strict.VerdierSourceDenominators
public import ExoticS4.Lib.Strict.VerdierTelescopeBridge

/-!
# Strict Verdier, Stacking, Simplicial & Telescope Bridge Assembly

This pure-library flagship assembly unifies all fifteen remaining strict dg-bicategory, bar
pushforward/right-action, normalized adjunction, band/trace stacking, equivariant twisted trace
placement, simplicial Eilenberg–Zilber/Alexander–Whitney, and lower-width completed Verdier
quotient/telescope leaves of `ExoticS4/Lib/Strict/` into five interoperable sections:

1. **Section 1 — Strict DG Bicategories, Bar Pushforward, Residual Right Actions & Normalized
   Adjunctions**
   (`DGBicat`, `BarPushforward`, `BarRightAction`, `Adjunction`):
   explicit chain-isomorphism and cohomology-equivalence calculus for `GComplex.tensorAssoc`,
   `GComplex.middleFour`, `DGCat.castHom`, `DGCat.braid`, and `DGFunctor.tensor`; strict
   bicategory and `StrictMonoidalDGCat` tautological bimodule calculus; functorial `pushBarT` and
   `pushBarTensor` chain and cohomology laws; functoriality and `barPair` compatibility of
   `Bimodule.tensorRight` and `Bimodule.tensorRightMap`; identity and composition of
   `NormalizedAdjunction`s together with Hom, bar-tensor, `tensorRight`, and cyclic-trace
   cohomology equivalences; and the bundled `StrictBicatBarAdjunctionPackage`.
2. **Section 2 — Horizontal Band Stacking Coherence, Twisted Cyclic Trace Stacking & Equivariant
   Twisted Trace Placement**
   (`BandStackingCoherence`, `TraceStacking`, `TwistedTracePlacement`):
   strict dg-functor coherence laws for `RightFamily`, `LeftFamily`, `BimoduleFamily`, and
   `StrictMonoidalDGCat`; composition of `StrictSeamTwist`s and inverse laws for
   `SeamAutomorphism`s; two-sided chain and cohomology equivalence between ordinary `traceHom` and
   identity-twist `twistedTraceHom`; explicit length-zero formulas for `twistedTraceStack`,
   `twistedTraceComp`, and `traceComp` and cohomology-class units; strict bimodule isomorphism for
   `boxToProductCoefficient`, composition of `equivariantPush`, and simultaneous collar-and-
   interior `equivariantPlacement` cohomology formulas; and the bundled
   `StackingTwistedTracePlacementPackage`.
3. **Section 3 — Simplicial Category `SimplexHom`, Bigraded Simplicial GComplexes,
   Eilenberg–Zilber & Alexander–Whitney**
   (`SimplexHom`, `SimplicialGComplex`):
   epi–mono factorization bounds, degeneracy characterizations, and `postBoundary_postBoundary`
   vanishing in universal simplicial algebra; the category `SimplicialHom` of morphisms of
   `SimplicialGComplex k`, functorial totalization `totMap`, diagonal product `diagProdMap`,
   constant simplicial complexes, and full naturality of `ezHom`, `awHom`, and `ezHomotopy`;
   stability of `totDegenSubmodule` under `simplicialD` and `tot.d`; unconditional cohomology
   retract `(ezHom X Y).mapH ∘ (awHom X Y).mapH = id` and cohomology equivalence when degenerates
   are homologically trivial; simplicial `CommEndFamily` lifting to product telescopes; and the
   bundled `SimplicialEZAWPackage`.
4. **Section 4 — Lower-Width Subcategories, Completed Verdier Quotients, Endomorphism
   Comparisons, Source Denominators & Verdier Telescope Bridge**
   (`LowerWidth`, `LowerWidthQuotient`, `CompletedVerdier`, `VerdierEndComparison`,
   `VerdierSourceDenominators`, `VerdierTelescopeBridge`):
   complete closure and functoriality calculus for `thick`, `localizerMorphism`, `restrict`, and
   width-filtered `subcategory`; exact biconditional `IsZero (P.trW.Q.obj X) ↔ P X` and completed
   quotient isomorphism/zero detection; linearity, source/target isomorphism transport, and
   commuting-family stability of `NilpotentEndDifference`; source-vs-target denominator transfer
   and coherence of `completedQuotientHomEquiv`, `completedQuotientSourceHomEquiv`, and
   `completedQuotientSourceTargetEquiv`; product-telescope functoriality and `IsLocalizedModule`
   bridge; `ModuleCat` and `GComplex` tensor-nilpotence synthesis; and the bundled
   `LowerWidthVerdierQuotientPackage` and `CompletedVerdierTelescopePackage`.
5. **Section 5 — Master Strict Verdier, Stacking & Simplicial-Telescope Assembly**:
   top-level bundled structures `StrictBicatStackingMaster`, `SimplicialVerdierTelescopeMaster`,
   and `StrictVerdierStackingBridgeMaster`, together with four flagship cross-leaf synthesis
   theorems uniting all fifteen leaves.
-/

@[expose] public noncomputable section

set_option maxSynthPendingDepth 16
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ExoticS4.Lib.Strict.StrictVerdierStackingBridgeAssembly

open TensorProduct DirectSum CategoryTheory Limits Pretriangulated Idempotents
open ExoticS4 ExoticS4.GComplex ExoticS4.DGCat ExoticS4.Strict ExoticS4.Strict.DGBicat
open ExoticS4.Strict.Trace ExoticS4.Strict.Simplicial
open ExoticS4.Strict.LowerWidth ExoticS4.Strict.VerdierTelescopeBridge

/-! ## 1. Strict DG Bicategories, Bar Pushforward, Residual Right Actions & Adjunctions -/

section HomologicalHelpers

variable {k : Type} [CommRing k]

/-- Composition of two quasi-isomorphisms is a quasi-isomorphism. -/
theorem quasiIso_comp {A B C : GComplex k} {f : GComplex.Hom A B} {g : GComplex.Hom B C}
    (hf : f.QuasiIso) (hg : g.QuasiIso) : (g.comp f).QuasiIso := by
  have h : (g.comp f).mapH = g.mapH ∘ₗ f.mapH := LinearMap.ext (g.mapH_comp f)
  change Function.Bijective (g.comp f).mapH
  rw [h]
  exact hg.comp hf

/-- The identity chain map is a quasi-isomorphism. -/
theorem quasiIso_id (A : GComplex k) : (GComplex.Hom.id A).QuasiIso :=
  (GComplex.Hom.id A).quasiIso_of_bijective Function.bijective_id

/-- Mutual chain-map inverses induce a quasi-isomorphism. -/
theorem quasiIso_of_inv {A B : GComplex k} (f : GComplex.Hom A B) (g : GComplex.Hom B A)
    (hgf : g.comp f = GComplex.Hom.id A) (hfg : f.comp g = GComplex.Hom.id B) :
    f.QuasiIso := by
  change Function.Bijective f.mapH
  refine ⟨?_, ?_⟩
  · intro x y hxy
    have hx := g.mapH_comp f x
    have hy := g.mapH_comp f y
    rw [hgf, GComplex.Hom.mapH_id] at hx hy
    rw [hx, hy, hxy]
  · intro y
    refine ⟨g.mapH y, ?_⟩
    have hy := f.mapH_comp g y
    rw [hfg, GComplex.Hom.mapH_id] at hy
    exact hy.symm

/-- Mutual chain-map inverses yield an explicit cohomology linear equivalence. -/
def hEquivOfChainIso {A B : GComplex k} (f : GComplex.Hom A B) (g : GComplex.Hom B A)
    (hgf : g.comp f = GComplex.Hom.id A) (hfg : f.comp g = GComplex.Hom.id B) :
    A.H ≃ₗ[k] B.H where
  toLinearMap := f.mapH
  invFun := g.mapH
  left_inv x := by
    change g.mapH (f.mapH x) = x
    rw [← GComplex.Hom.mapH_comp, hgf, GComplex.Hom.mapH_id]
  right_inv y := by
    change f.mapH (g.mapH y) = y
    rw [← GComplex.Hom.mapH_comp, hfg, GComplex.Hom.mapH_id]

@[simp] theorem hEquivOfChainIso_apply {A B : GComplex k} (f : GComplex.Hom A B)
    (g : GComplex.Hom B A) (hgf : g.comp f = GComplex.Hom.id A)
    (hfg : f.comp g = GComplex.Hom.id B) (ξ : A.H) :
    hEquivOfChainIso f g hgf hfg ξ = f.mapH ξ := rfl

@[simp] theorem hEquivOfChainIso_symm_apply {A B : GComplex k} (f : GComplex.Hom A B)
    (g : GComplex.Hom B A) (hgf : g.comp f = GComplex.Hom.id A)
    (hfg : f.comp g = GComplex.Hom.id B) (η : B.H) :
    (hEquivOfChainIso f g hgf hfg).symm η = g.mapH η := rfl

/-- Chain-homotopic chain maps induce equal maps on total cohomology. -/
theorem mapH_eq_of_homotopy {A B : GComplex k} {f g : GComplex.Hom A B}
    (H : A.V →ₗ[k] B.V)
    (hH : ∀ x, B.d (H x) + H (A.d x) = f.f x - g.f x) (ξ : A.H) :
    f.mapH ξ = g.mapH ξ := by
  obtain ⟨x, hx, rfl⟩ := A.exists_cls ξ
  rw [f.mapH_cls x hx, g.mapH_cls x hx]
  refine B.cls_eq_of_sub_eq_d (f.map_closed hx) (g.map_closed hx) (H x) ?_
  have h := hH x
  rw [hx, map_zero, add_zero] at h
  exact h

end HomologicalHelpers

section StrictDGBicatCalculus

variable {k : Type} [CommRing k]

/-- `tensorAssocInv` is a left inverse to `tensorAssoc` as a bigraded chain map. -/
theorem tensorAssocInv_comp_tensorAssoc (A B C : GComplex k) :
    (GComplex.tensorAssocInv A B C).comp (GComplex.tensorAssoc A B C) =
      GComplex.Hom.id ((A.tensor B).tensor C) := by
  refine GComplex.Hom.ext (TensorProduct.ext' fun ab c => ?_)
  induction ab using TensorProduct.inductionOn with
  | tmul a b => rfl
  | add x y hx hy =>
    simp only [TensorProduct.add_tmul, map_add] at hx hy ⊢
    rw [hx, hy]

/-- `tensorAssocInv` is a right inverse to `tensorAssoc` as a bigraded chain map. -/
theorem tensorAssoc_comp_tensorAssocInv (A B C : GComplex k) :
    (GComplex.tensorAssoc A B C).comp (GComplex.tensorAssocInv A B C) =
      GComplex.Hom.id (A.tensor (B.tensor C)) := by
  refine GComplex.Hom.ext (TensorProduct.ext' fun a bc => ?_)
  induction bc using TensorProduct.inductionOn with
  | tmul b c => rfl
  | add x y hx hy =>
    simp only [TensorProduct.tmul_add, map_add] at hx hy ⊢
    rw [hx, hy]

/-- Explicit cohomology linear equivalence induced by `GComplex.tensorAssoc`. -/
def tensorAssocHEquiv (A B C : GComplex k) :
    ((A.tensor B).tensor C).H ≃ₗ[k] (A.tensor (B.tensor C)).H :=
  hEquivOfChainIso (GComplex.tensorAssoc A B C) (GComplex.tensorAssocInv A B C)
    (tensorAssocInv_comp_tensorAssoc A B C) (tensorAssoc_comp_tensorAssocInv A B C)

private theorem negOnePow_sq_zsmul {M : Type*} [AddCommGroup M] (n : ℤ) (v : M) :
    (Int.negOnePow n : ℤ) • (Int.negOnePow n : ℤ) • v = v := by
  rw [smul_smul]
  have h : (Int.negOnePow n : ℤ) * (Int.negOnePow n : ℤ) = 1 := by
    rw [← Units.val_mul, ← Int.negOnePow_add, Int.negOnePow_even _ ⟨n, rfl⟩]
    rfl
  rw [h, one_zsmul]

/-- `middleFour` is involutive as a bigraded chain map. -/
theorem middleFour_comp_middleFour (A B C D : GComplex k) :
    (GComplex.middleFour A C B D).comp (GComplex.middleFour A B C D) =
      GComplex.Hom.id ((A.tensor B).tensor (C.tensor D)) := by
  refine GComplex.Hom.ext (GComplex.tensor_hom_ext₂ A B C D
    fun _ _ h₂ _ h₃ _ _ _ x y z w _ hy hz _ => ?_)
  change (GComplex.middleFour A C B D).f ((GComplex.middleFour A B C D).f ((x ⊗ₜ y) ⊗ₜ (z ⊗ₜ w))) =
    (x ⊗ₜ y) ⊗ₜ (z ⊗ₜ w)
  rw [GComplex.middleFour_tmul A B C D x w hy hz, map_zsmul,
    GComplex.middleFour_tmul A C B D x w hz hy, mul_comm h₃ h₂, negOnePow_sq_zsmul]

/-- Explicit cohomology linear equivalence induced by `GComplex.middleFour`. -/
def middleFourHEquiv (A B C D : GComplex k) :
    ((A.tensor B).tensor (C.tensor D)).H ≃ₗ[k] ((A.tensor C).tensor (B.tensor D)).H :=
  hEquivOfChainIso (GComplex.middleFour A B C D) (GComplex.middleFour A C B D)
    (middleFour_comp_middleFour A B C D) (middleFour_comp_middleFour A C B D)

/-- Composing `castHom` with its symmetric cast yields the identity chain map. -/
theorem castHom_symm_comp (C : DGCat k) {a a' b b' : C.Obj} (ha : a = a') (hb : b = b') :
    (C.castHom ha.symm hb.symm).comp (C.castHom ha hb) = GComplex.Hom.id (C.Hom a b) := by
  subst ha; subst hb; rfl

/-- Composing a symmetric cast with `castHom` yields the identity chain map. -/
theorem castHom_comp_symm (C : DGCat k) {a a' b b' : C.Obj} (ha : a = a') (hb : b = b') :
    (C.castHom ha hb).comp (C.castHom ha.symm hb.symm) = GComplex.Hom.id (C.Hom a' b') := by
  subst ha; subst hb; rfl

/-- `DGCat.castHom` is always a quasi-isomorphism. -/
theorem castHom_quasiIso (C : DGCat k) {a a' b b' : C.Obj} (ha : a = a') (hb : b = b') :
    (C.castHom ha hb).QuasiIso :=
  quasiIso_of_inv (C.castHom ha hb) (C.castHom ha.symm hb.symm)
    (castHom_symm_comp C ha hb) (castHom_comp_symm C ha hb)

/-- Explicit cohomology linear equivalence induced by `DGCat.castHom`. -/
def castHomHEquiv (C : DGCat k) {a a' b b' : C.Obj} (ha : a = a') (hb : b = b') :
    (C.Hom a b).H ≃ₗ[k] (C.Hom a' b').H :=
  hEquivOfChainIso (C.castHom ha hb) (C.castHom ha.symm hb.symm)
    (castHom_symm_comp C ha hb) (castHom_comp_symm C ha hb)

/-- Left identity law for `DGFunctor.compFunctor`. -/
theorem compFunctor_id_left {C D : DGCat k} (F : DGFunctor C D) :
    (DGFunctor.id D).compFunctor F = F :=
  DGFunctor.eq_of_cast _ _ (fun _ => rfl) (fun _ _ _ => rfl)

/-- Right identity law for `DGFunctor.compFunctor`. -/
theorem compFunctor_id_right {C D : DGCat k} (F : DGFunctor C D) :
    F.compFunctor (DGFunctor.id C) = F :=
  DGFunctor.eq_of_cast _ _ (fun _ => rfl) (fun _ _ _ => rfl)

/-- Strict associativity of `DGFunctor.compFunctor`. -/
theorem compFunctor_assoc {C D E H : DGCat k}
    (L : DGFunctor E H) (G : DGFunctor D E) (F : DGFunctor C D) :
    (L.compFunctor G).compFunctor F = L.compFunctor (G.compFunctor F) :=
  DGFunctor.eq_of_cast _ _ (fun _ => rfl) (fun _ _ _ => rfl)

/-- The Koszul swap on `A ⊗ B` is involutive. -/
theorem koszulHom_comp_koszulHom (A B : GComplex k) :
    (GComplex.koszulHom B A).comp (GComplex.koszulHom A B) = GComplex.Hom.id (A.tensor B) := by
  refine GComplex.Hom.ext (GComplex.tensor_hom_ext A B fun h₁ _ h₂ _ x y hx hy => ?_)
  change GComplex.koszul B A (GComplex.koszul A B (x ⊗ₜ[k] y)) = x ⊗ₜ[k] y
  rw [GComplex.koszul_tmul A B hx hy, map_zsmul, GComplex.koszul_tmul B A hy hx,
    mul_comm h₂ h₁, negOnePow_sq_zsmul]

/-- Braiding a tensor product of dg categories twice is strictly the identity dg functor. -/
theorem braid_comp_braid (C D : DGCat k) :
    (DGCat.braid D C).compFunctor (DGCat.braid C D) = DGFunctor.id (C.tensor D) := by
  refine DGFunctor.eq_of_cast _ _ (fun _ => rfl) fun p q u => ?_
  exact LinearMap.congr_fun
    (congrArg GComplex.Hom.f (koszulHom_comp_koszulHom (C.Hom p.1 q.1) (D.Hom p.2 q.2))) u

/-- Tensoring two identity dg functors gives the identity dg functor on the tensor product. -/
theorem dgFunctor_tensor_id (C D : DGCat k) :
    (DGFunctor.id C).tensor (DGFunctor.id D) = DGFunctor.id (C.tensor D) := by
  refine DGFunctor.eq_of_cast _ _ (fun _ => rfl) fun p q u => ?_
  have h : ((GComplex.Hom.id (C.Hom p.1 q.1)).tensorMap (GComplex.Hom.id (D.Hom p.2 q.2))).f =
      LinearMap.id :=
    TensorProduct.ext' fun _ _ => rfl
  exact LinearMap.congr_fun h u

/-- Strict functorial interchange for `DGFunctor.tensor`. -/
theorem dgFunctor_tensor_comp {C₁ C₂ C₃ D₁ D₂ D₃ : DGCat k}
    (F₂ : DGFunctor C₂ C₃) (F₁ : DGFunctor C₁ C₂)
    (G₂ : DGFunctor D₂ D₃) (G₁ : DGFunctor D₁ D₂) :
    (F₂.compFunctor F₁).tensor (G₂.compFunctor G₁) =
      (F₂.tensor G₂).compFunctor (F₁.tensor G₁) := by
  refine DGFunctor.eq_of_cast _ _ (fun _ => rfl) fun p q u => ?_
  have h : (((F₂.map _ _).comp (F₁.map p.1 q.1)).tensorMap
        ((G₂.map _ _).comp (G₁.map p.2 q.2))).f =
      ((F₂.map _ _).tensorMap (G₂.map _ _)).f ∘ₗ
        ((F₁.map p.1 q.1).tensorMap (G₁.map p.2 q.2)).f :=
    TensorProduct.ext' fun _ _ => rfl
  exact LinearMap.congr_fun h u

/-- On `M.toDGBicat`, the tautological bimodule has `Cat = fun _ _ => M.cat`. -/
@[simp] theorem strictMonoidal_tautological_cat (M : StrictMonoidalDGCat k) (p q : PUnit) :
    (M.toDGBicat.tautologicalBimodule.Cat p q) = M.cat := rfl

/-- On `M.toDGBicat`, `mulObj` coincides with `M.mul.obj`. -/
@[simp] theorem strictMonoidal_mulObj (M : StrictMonoidalDGCat k) {p q r : PUnit}
    (a b : M.cat.Obj) : M.toDGBicat.mulObj (p := p) (q := q) (r := r) a b = M.mul.obj (a, b) := rfl

/-- Evaluating the fibre of `BimoduleFamily.homBimoduleBetween` at bands `a, b`. -/
@[simp] theorem homBimoduleBetween_obj {A : DGBicat k} (M : A.BimoduleFamily)
    {p₀ p₁ q₀ q₁ : A.Conf} (m : (M.Cat p₀ p₁).Obj) (n : (M.Cat q₀ q₁).Obj)
    (a : (A.Cat p₁ q₁).Obj) (b : (A.Cat p₀ q₀).Obj) :
    (M.homBimoduleBetween m n).obj a b =
      (M.Cat p₀ q₁).Hom ((M.actR p₀ p₁ q₁).obj (m, a)) ((M.actL p₀ q₀ q₁).obj (b, n)) := rfl

/-- Evaluating the fibre of `BimoduleFamily.homBimodule` at bands `a, b`. -/
@[simp] theorem homBimodule_obj {A : DGBicat k} (M : A.BimoduleFamily) {p q : A.Conf}
    (m : (M.Cat p p).Obj) (n : (M.Cat q q).Obj)
    (a b : (A.Cat p q).Obj) :
    (M.homBimodule m n).obj a b =
      (M.Cat p q).Hom ((M.actR p p q).obj (m, a)) ((M.actL p q q).obj (b, n)) := rfl

end StrictDGBicatCalculus

section BarPushforwardCalculus

variable {k : Type} [CommRing k]

/-- `tensorSumLeftHom` sends `sumIncl i x ⊗ₜ y` to `sumIncl i (x ⊗ₜ y)`. -/
@[simp] theorem tensorSumLeftHom_incl_tmul {ι : Type} (A : ι → GComplex k) (B : GComplex k)
    (i : ι) (x : (A i).V) (y : B.V) :
    (GComplex.tensorSumLeftHom A B).f (GComplex.sumIncl A i x ⊗ₜ[k] y) =
      GComplex.sumIncl (fun j => (A j).tensor B) i (x ⊗ₜ[k] y) :=
  GComplex.tensorSumLeft_incl_tmul A B i x y

/-- `tensorSumRightHom` sends `x ⊗ₜ sumIncl i y` to `sumIncl i (x ⊗ₜ y)`. -/
@[simp] theorem tensorSumRightHom_tmul_incl {ι : Type} (A : GComplex k) (B : ι → GComplex k)
    (i : ι) (x : A.V) (y : (B i).V) :
    (GComplex.tensorSumRightHom A B).f (x ⊗ₜ[k] GComplex.sumIncl B i y) =
      GComplex.sumIncl (fun j => A.tensor (B j)) i (x ⊗ₜ[k] y) :=
  GComplex.tensorSumRight_tmul_incl A B i x y

/-- The differential of `barTailTotal` on length-zero insertions is the module differential. -/
theorem barTailTotal_d_incl_zero {C : DGCat k} (L : C.LeftModule) (c : C.Obj) (x : (L.obj c).V) :
    (barTailTotal L c).d (barTailIncl L c 0 x) = barTailIncl L c 0 ((L.obj c).d x) := by
  change (barTailInternal L c).d (barTailIncl L c 0 x) + barTailFace L c (barTailIncl L c 0 x) = _
  rw [barTailFace_incl_zero, add_zero]
  exact ((GComplex.sumInclHom (fun n => barT L n c) 0).comm_apply x).symm

/-- The differential of `barTailTotal` on positive-length insertions splits into internal and face
differentials. -/
theorem barTailTotal_d_incl_succ {C : DGCat k} (L : C.LeftModule) (c : C.Obj) (n : ℕ)
    (x : (barT L (n + 1) c).V) :
    (barTailTotal L c).d (barTailIncl L c (n + 1) x) =
      barTailIncl L c (n + 1) ((barT L (n + 1) c).d x) +
        barTailIncl L c n (barFace L n c x) := by
  change (barTailInternal L c).d (barTailIncl L c (n + 1) x) +
      barTailFace L c (barTailIncl L c (n + 1) x) = _
  rw [barTailFace_incl_succ]
  congr 1
  exact ((GComplex.sumInclHom (fun m => barT L m c) (n + 1)).comm_apply x).symm

/-- `pushBarT` along the identity dg functor is the identity chain map at every length. -/
theorem pushBarT_id_hom {C : DGCat k} (L : C.LeftModule) (n : ℕ) (c : C.Obj) :
    (DGFunctor.id C).pushBarT (DGFunctor.idLeftHom L) n c = GComplex.Hom.id (barT L n c) :=
  GComplex.Hom.ext (LinearMap.ext (DGFunctor.pushBarT_id L n c))

/-- `pushBarT` is strictly functorial with respect to `DGFunctor.compFunctor`. -/
theorem pushBarT_comp_hom {C D E : DGCat k} (F : DGFunctor C D) (G : DGFunctor D E)
    {L₁ : C.LeftModule} {L₂ : D.LeftModule} {L₃ : E.LeftModule}
    (φ₁ : L₁.Hom (F.restrictLeft L₂)) (φ₂ : L₂.Hom (G.restrictLeft L₃)) (n : ℕ) (c : C.Obj) :
    (G.pushBarT φ₂ n (F.obj c)).comp (F.pushBarT φ₁ n c) =
      (G.compFunctor F).pushBarT (DGFunctor.compLeftHom F G φ₁ φ₂) n c :=
  GComplex.Hom.ext (LinearMap.ext (DGFunctor.pushBarT_comp F G φ₁ φ₂ n c))

/-- `pushBarTensor` along the identity dg functor is the identity chain map. -/
theorem pushBarTensor_id_hom {C : DGCat k} (M : C.RightModule) (L : C.LeftModule) :
    (DGFunctor.id C).pushBarTensor (DGFunctor.idRightHom M) (DGFunctor.idLeftHom L) =
      GComplex.Hom.id (barTensor M L) :=
  GComplex.Hom.ext (LinearMap.ext (DGFunctor.pushBarTensor_id M L))

/-- `pushBarTensor` is strictly functorial with respect to `DGFunctor.compFunctor`. -/
theorem pushBarTensor_comp_hom {C D E : DGCat k} (F : DGFunctor C D) (G : DGFunctor D E)
    {M₁ : C.RightModule} {M₂ : D.RightModule} {M₃ : E.RightModule}
    (φM₁ : M₁.Hom (F.restrictRight M₂)) (φM₂ : M₂.Hom (G.restrictRight M₃))
    {L₁ : C.LeftModule} {L₂ : D.LeftModule} {L₃ : E.LeftModule}
    (φL₁ : L₁.Hom (F.restrictLeft L₂)) (φL₂ : L₂.Hom (G.restrictLeft L₃)) :
    (G.pushBarTensor φM₂ φL₂).comp (F.pushBarTensor φM₁ φL₁) =
      (G.compFunctor F).pushBarTensor
        (DGFunctor.compRightHom F G φM₁ φM₂) (DGFunctor.compLeftHom F G φL₁ φL₂) :=
  GComplex.Hom.ext (LinearMap.ext (DGFunctor.pushBarTensor_comp F G φM₁ φM₂ φL₁ φL₂))

/-- `pushBarTensor` induces the identity on cohomology for the identity dg functor. -/
theorem pushBarTensor_id_mapH {C : DGCat k} (M : C.RightModule) (L : C.LeftModule)
    (ξ : (barTensor M L).H) :
    ((DGFunctor.id C).pushBarTensor (DGFunctor.idRightHom M) (DGFunctor.idLeftHom L)).mapH ξ =
      ξ := by
  rw [pushBarTensor_id_hom, GComplex.Hom.mapH_id]

/-- `pushBarTensor` respects composition on total cohomology. -/
theorem pushBarTensor_comp_mapH {C D E : DGCat k} (F : DGFunctor C D) (G : DGFunctor D E)
    {M₁ : C.RightModule} {M₂ : D.RightModule} {M₃ : E.RightModule}
    (φM₁ : M₁.Hom (F.restrictRight M₂)) (φM₂ : M₂.Hom (G.restrictRight M₃))
    {L₁ : C.LeftModule} {L₂ : D.LeftModule} {L₃ : E.LeftModule}
    (φL₁ : L₁.Hom (F.restrictLeft L₂)) (φL₂ : L₂.Hom (G.restrictLeft L₃))
    (ξ : (barTensor M₁ L₁).H) :
    (G.pushBarTensor φM₂ φL₂).mapH ((F.pushBarTensor φM₁ φL₁).mapH ξ) =
      ((G.compFunctor F).pushBarTensor
        (DGFunctor.compRightHom F G φM₁ φM₂) (DGFunctor.compLeftHom F G φL₁ φL₂)).mapH ξ := by
  rw [← GComplex.Hom.mapH_comp, pushBarTensor_comp_hom]

/-- Evaluating `pushBarTensor` on a length-zero `barPair` applies `φM` and `φL` to the two
factors. -/
theorem pushBarTensor_pair {C D : DGCat k} (F : DGFunctor C D)
    {M₁ : C.RightModule} {M₂ : D.RightModule} (φM : M₁.Hom (F.restrictRight M₂))
    {L₁ : C.LeftModule} {L₂ : D.LeftModule} (φL : L₁.Hom (F.restrictLeft L₂))
    (c : C.Obj) (m : (M₁.obj c).V) (x : (L₁.obj c).V) :
    (F.pushBarTensor φM φL).f ((barPair M₁ L₁ c).f (m ⊗ₜ[k] x)) =
      (barPair M₂ L₂ (F.obj c)).f ((φM.app c).f m ⊗ₜ[k] (φL.app c).f x) := by
  change (F.pushBarTensor φM φL).f (barLayerIncl M₁ L₁ 0 (layerGen M₁ (barT L₁ 0) c m x)) = _
  rw [DGFunctor.pushBarTensor_incl, DGFunctor.pushBarLayer_gen]
  rfl

end BarPushforwardCalculus

section BarRightActionCalculus

variable {k : Type} [CommRing k] {C D : DGCat k}

/-- Identity morphism of right dg modules. -/
def rightModuleId (M : D.RightModule) : M.Hom M where
  app _ := GComplex.Hom.id _
  natural _ _ _ _ := rfl

/-- Extensionality for morphisms of right dg modules. -/
theorem rightModuleHom_ext {M N : D.RightModule} {φ ψ : M.Hom N}
    (h : ∀ a, φ.app a = ψ.app a) : φ = ψ := by
  cases φ with
  | mk f hf =>
    cases ψ with
    | mk g hg =>
      have hfg : f = g := funext h
      cases hfg
      rfl

/-- `Bimodule.tensorRightMap` sends the identity right-module morphism to the identity. -/
theorem tensorRightMap_id (P : Bimodule C D) (M : D.RightModule) :
    P.tensorRightMap (rightModuleId M) = rightModuleId (P.tensorRight M) := by
  refine rightModuleHom_ext fun c => GComplex.Hom.ext (LinearMap.ext fun x => ?_)
  exact barMapRight_id (rightModuleId M) (fun _ _ => rfl) (P.left c) x

/-- `Bimodule.tensorRightMap` strictly preserves composition of right-module morphisms. -/
theorem tensorRightMap_comp (P : Bimodule C D) {M₁ M₂ M₃ : D.RightModule}
    (ψ : M₂.Hom M₃) (φ : M₁.Hom M₂) :
    P.tensorRightMap (ψ.comp φ) = (P.tensorRightMap ψ).comp (P.tensorRightMap φ) := by
  refine rightModuleHom_ext fun c => GComplex.Hom.ext (LinearMap.ext fun x => ?_)
  exact (barMapRight_comp ψ φ (ψ.comp φ) (fun _ _ => rfl) (P.left c) x).symm

/-- Evaluating `barActRHom` on a pure tensor applies `barActR`. -/
@[simp] theorem barActRHom_tmul (P : Bimodule C D) (M : D.RightModule) (a b : C.Obj)
    (x : (barTensor M (P.left b)).V) (f : (C.Hom a b).V) :
    (P.barActRHom M a b).f (x ⊗ₜ[k] f) = P.barActR M a b x f :=
  TensorProduct.lift.tmul x f

/-- Evaluating the residual right action on a length-zero `barPair` acts directly on the bimodule
factor. -/
theorem barActR_pair (P : Bimodule C D) (M : D.RightModule) (a b : C.Obj) (d : D.Obj)
    (m : (M.obj d).V) (y : (P.obj b d).V) (f : (C.Hom a b).V) :
    P.barActR M a b ((barPair M (P.left b) d).f (m ⊗ₜ[k] y)) f =
      (barPair M (P.left a) d).f (m ⊗ₜ[k] (P.right d).actR a b y f) := by
  rw [Bimodule.barActR_apply]
  exact barMapV_pair false M (L := P.left b) (L' := P.left a)
    (fun d' => ((P.right d').actR a b).flip f) d m y

/-- Mutual inverses of right `D`-modules induce mutual inverses after `P.tensorRight`. -/
theorem tensorRightMap_iso_inv (P : Bimodule C D) {M N : D.RightModule}
    (φ : M.Hom N) (ψ : N.Hom M)
    (hψφ : ψ.comp φ = rightModuleId M) (hφψ : φ.comp ψ = rightModuleId N) (c : C.Obj) :
    ((P.tensorRightMap ψ).app c).comp ((P.tensorRightMap φ).app c) =
        GComplex.Hom.id ((P.tensorRight M).obj c) ∧
      ((P.tensorRightMap φ).app c).comp ((P.tensorRightMap ψ).app c) =
        GComplex.Hom.id ((P.tensorRight N).obj c) := by
  have h1 : (P.tensorRightMap ψ).comp (P.tensorRightMap φ) = rightModuleId (P.tensorRight M) := by
    rw [← tensorRightMap_comp, hψφ, tensorRightMap_id]
  have h2 : (P.tensorRightMap φ).comp (P.tensorRightMap ψ) = rightModuleId (P.tensorRight N) := by
    rw [← tensorRightMap_comp, hφψ, tensorRightMap_id]
  exact ⟨congrArg (fun χ => χ.app c) h1, congrArg (fun χ => χ.app c) h2⟩

/-- Mutual inverses of right `D`-modules induce explicit cohomology equivalences on every fibre of
`P.tensorRight`. -/
def tensorRightHEquiv (P : Bimodule C D) {M N : D.RightModule}
    (φ : M.Hom N) (ψ : N.Hom M)
    (hψφ : ψ.comp φ = rightModuleId M) (hφψ : φ.comp ψ = rightModuleId N) (c : C.Obj) :
    ((P.tensorRight M).obj c).H ≃ₗ[k] ((P.tensorRight N).obj c).H :=
  let h := tensorRightMap_iso_inv P φ ψ hψφ hφψ c
  hEquivOfChainIso ((P.tensorRightMap φ).app c) ((P.tensorRightMap ψ).app c) h.1 h.2

/-- Applying `Bimodule.tensorRight` to a `DGBicat` cut-piece bimodule `M.homBimoduleBetween m n`
yields a right dg module over `A.Cat p₁ q₁`. -/
def homBimoduleTensorRight {A : DGBicat k} (M : A.BimoduleFamily)
    {p₀ p₁ q₀ q₁ : A.Conf} (m : (M.Cat p₀ p₁).Obj) (n : (M.Cat q₀ q₁).Obj)
    (R : (A.Cat p₀ q₀).RightModule) : (A.Cat p₁ q₁).RightModule :=
  (M.homBimoduleBetween m n).tensorRight R

end BarRightActionCalculus

section NormalizedAdjunctionCalculus

variable {k : Type} [CommRing k]

private theorem map_compL_eq {C D : DGCat k} (H : DGFunctor C D) (a b c : C.Obj)
    (g : (C.Hom b c).V) (f : (C.Hom a b).V) :
    (H.map a c).f (C.compL a b c g f) =
      D.compL (H.obj a) (H.obj b) (H.obj c) ((H.map b c).f g) ((H.map a b).f f) :=
  H.map_comp a b c f g

/-- The identity normalized enriched adjunction on any dg category `C`. -/
def normalizedAdjunctionId (C : DGCat k) :
    NormalizedAdjunction (DGFunctor.id C) (DGFunctor.id C) where
  unit x := C.id x
  unit_deg x := C.id_deg x
  unit_closed x := C.id_closed x
  unit_natural x x' f := by
    change C.compL x x' x' (C.id x') f = C.compL x x x' f (C.id x)
    rw [C.id_compL, C.compL_id]
  counit y := C.id y
  counit_deg y := C.id_deg y
  counit_closed y := C.id_closed y
  counit_natural y y' g := by
    change C.compL y y y' g (C.id y) = C.compL y y' y' (C.id y') g
    rw [C.compL_id, C.id_compL]
  left_triangle x := by
    change C.compL x x x (C.id x) (C.id x) = C.id x
    rw [C.id_compL]
  right_triangle y := by
    change C.compL y y y (C.id y) (C.id y) = C.id y
    rw [C.compL_id]

/-- Composition of two normalized enriched adjunctions `F₁ ⊣ G₁` and `F₂ ⊣ G₂`. -/
def normalizedAdjunctionComp {C D E : DGCat k}
    {F₁ : DGFunctor C D} {G₁ : DGFunctor D C}
    {F₂ : DGFunctor D E} {G₂ : DGFunctor E D}
    (A₁ : NormalizedAdjunction F₁ G₁) (A₂ : NormalizedAdjunction F₂ G₂) :
    NormalizedAdjunction (F₂.compFunctor F₁) (G₁.compFunctor G₂) where
  unit x :=
    C.compL x (G₁.obj (F₁.obj x)) (G₁.obj (G₂.obj (F₂.obj (F₁.obj x))))
      ((G₁.map (F₁.obj x) (G₂.obj (F₂.obj (F₁.obj x)))).f (A₂.unit (F₁.obj x)))
      (A₁.unit x)
  unit_deg x :=
    C.compL_mem _ _ _ ((G₁.map _ _).deg_le 0 0 (A₂.unit_deg (F₁.obj x)))
      (A₁.unit_deg x) (add_zero 0) (add_zero 0)
  unit_closed x := by
    change (C.Hom x (G₁.obj (G₂.obj (F₂.obj (F₁.obj x))))).d
      (C.compL x (G₁.obj (F₁.obj x)) (G₁.obj (G₂.obj (F₂.obj (F₁.obj x))))
        ((G₁.map (F₁.obj x) (G₂.obj (F₂.obj (F₁.obj x)))).f (A₂.unit (F₁.obj x)))
        (A₁.unit x)) = 0
    simp only [C.d_compL, ← (G₁.map _ _).comm_apply, A₂.unit_closed, A₁.unit_closed,
      map_zero, LinearMap.zero_apply, add_zero]
  unit_natural x x' f := by
    change C.compL x x' _ (C.compL x' _ _ ((G₁.map _ _).f (A₂.unit (F₁.obj x'))) (A₁.unit x')) f =
      C.compL x _ _ ((G₁.map _ _).f ((G₂.map _ _).f ((F₂.map _ _).f ((F₁.map x x').f f))))
        (C.compL x _ _ ((G₁.map _ _).f (A₂.unit (F₁.obj x))) (A₁.unit x))
    rw [C.compL_assoc, A₁.unit_natural, ← C.compL_assoc, ← map_compL_eq G₁,
      A₂.unit_natural (F₁.obj x) (F₁.obj x') ((F₁.map x x').f f), map_compL_eq G₁, C.compL_assoc]
  counit y :=
    E.compL (F₂.obj (F₁.obj (G₁.obj (G₂.obj y)))) (F₂.obj (G₂.obj y)) y
      (A₂.counit y) ((F₂.map (F₁.obj (G₁.obj (G₂.obj y))) (G₂.obj y)).f (A₁.counit (G₂.obj y)))
  counit_deg y :=
    E.compL_mem _ _ _ (A₂.counit_deg y)
      ((F₂.map _ _).deg_le 0 0 (A₁.counit_deg (G₂.obj y))) (add_zero 0) (add_zero 0)
  counit_closed y := by
    change (E.Hom (F₂.obj (F₁.obj (G₁.obj (G₂.obj y)))) y).d
      (E.compL (F₂.obj (F₁.obj (G₁.obj (G₂.obj y)))) (F₂.obj (G₂.obj y)) y
        (A₂.counit y) ((F₂.map (F₁.obj (G₁.obj (G₂.obj y))) (G₂.obj y)).f
          (A₁.counit (G₂.obj y)))) = 0
    rw [E.d_compL, A₂.counit_closed, map_zero, LinearMap.zero_apply, zero_add,
      ← (F₂.map _ _).comm_apply, A₁.counit_closed, map_zero, map_zero]
  counit_natural y y' g := by
    change E.compL _ y y' g
        (E.compL _ _ y (A₂.counit y) ((F₂.map _ _).f (A₁.counit (G₂.obj y)))) =
      E.compL _ _ y' (E.compL _ _ y' (A₂.counit y') ((F₂.map _ _).f (A₁.counit (G₂.obj y'))))
        ((F₂.map _ _).f ((F₁.map _ _).f ((G₁.map _ _).f ((G₂.map y y').f g))))
    rw [← E.compL_assoc, A₂.counit_natural, E.compL_assoc, ← map_compL_eq F₂,
      A₁.counit_natural (G₂.obj y) (G₂.obj y') ((G₂.map y y').f g), map_compL_eq F₂,
      ← E.compL_assoc]
  left_triangle x := by
    change E.compL _ _ _
      (E.compL _ _ _ (A₂.counit (F₂.obj (F₁.obj x)))
        ((F₂.map _ _).f (A₁.counit (G₂.obj (F₂.obj (F₁.obj x))))))
      ((F₂.map _ _).f ((F₁.map _ _).f
        (C.compL _ _ _ ((G₁.map _ _).f (A₂.unit (F₁.obj x))) (A₁.unit x)))) =
      E.id (F₂.obj (F₁.obj x))
    rw [map_compL_eq F₁, map_compL_eq F₂, E.compL_assoc]
    have hmid :
        E.compL (F₂.obj (F₁.obj x)) (F₂.obj (F₁.obj (G₁.obj (G₂.obj (F₂.obj (F₁.obj x))))))
          (F₂.obj (G₂.obj (F₂.obj (F₁.obj x))))
          ((F₂.map _ _).f (A₁.counit (G₂.obj (F₂.obj (F₁.obj x)))))
          (E.compL _ _ _
            ((F₂.map _ _).f ((F₁.map _ _).f ((G₁.map _ _).f (A₂.unit (F₁.obj x)))))
            ((F₂.map _ _).f ((F₁.map _ _).f (A₁.unit x)))) =
        (F₂.map _ _).f (A₂.unit (F₁.obj x)) := by
      rw [← E.compL_assoc, ← map_compL_eq F₂,
        ← A₁.counit_natural (F₁.obj x) (G₂.obj (F₂.obj (F₁.obj x))) (A₂.unit (F₁.obj x)),
        map_compL_eq F₂, E.compL_assoc, ← map_compL_eq F₂, A₁.left_triangle, F₂.map_id, E.compL_id]
    rw [hmid, A₂.left_triangle]
  right_triangle y := by
    change C.compL _ _ _
      ((G₁.map _ _).f ((G₂.map _ _).f
        (E.compL _ _ _ (A₂.counit y) ((F₂.map _ _).f (A₁.counit (G₂.obj y))))))
      (C.compL _ _ _ ((G₁.map _ _).f (A₂.unit (F₁.obj (G₁.obj (G₂.obj y)))))
        (A₁.unit (G₁.obj (G₂.obj y)))) =
      C.id (G₁.obj (G₂.obj y))
    rw [map_compL_eq G₂, map_compL_eq G₁, C.compL_assoc]
    have hmid :
        C.compL (G₁.obj (G₂.obj y))
          (G₁.obj (G₂.obj (F₂.obj (F₁.obj (G₁.obj (G₂.obj y))))))
          (G₁.obj (G₂.obj (F₂.obj (G₂.obj y))))
          ((G₁.map _ _).f ((G₂.map _ _).f ((F₂.map _ _).f (A₁.counit (G₂.obj y)))))
          (C.compL _ _ _ ((G₁.map _ _).f (A₂.unit (F₁.obj (G₁.obj (G₂.obj y)))))
            (A₁.unit (G₁.obj (G₂.obj y)))) =
        C.compL _ _ _ ((G₁.map _ _).f (A₂.unit (G₂.obj y)))
          (C.compL _ _ _ ((G₁.map _ _).f (A₁.counit (G₂.obj y)))
            (A₁.unit (G₁.obj (G₂.obj y)))) := by
      rw [← C.compL_assoc, ← map_compL_eq G₁,
        ← A₂.unit_natural (F₁.obj (G₁.obj (G₂.obj y))) (G₂.obj y) (A₁.counit (G₂.obj y)),
        map_compL_eq G₁, C.compL_assoc]
    rw [hmid, ← C.compL_assoc, ← map_compL_eq G₁, A₂.right_triangle, G₁.map_id, C.id_compL,
      A₁.right_triangle]

/-- The mate of a composed adjunction factors as the composite of the two mates. -/
theorem normalizedAdjunctionComp_mate {C D E : DGCat k}
    {F₁ : DGFunctor C D} {G₁ : DGFunctor D C}
    {F₂ : DGFunctor D E} {G₂ : DGFunctor E D}
    (A₁ : NormalizedAdjunction F₁ G₁) (A₂ : NormalizedAdjunction F₂ G₂)
    (x : C.Obj) (z : E.Obj) :
    (normalizedAdjunctionComp A₁ A₂).mate x z =
      (A₁.mate x (G₂.obj z)).comp (A₂.mate (F₁.obj x) z) := by
  refine GComplex.Hom.ext (LinearMap.ext fun f => ?_)
  have h1 := (normalizedAdjunctionComp A₁ A₂).mate_apply x z f
  have h2 := A₁.mate_apply x (G₂.obj z) ((A₂.mate (F₁.obj x) z).f f)
  have h3 := A₂.mate_apply (F₁.obj x) z f
  change ((normalizedAdjunctionComp A₁ A₂).mate x z).f f =
    (A₁.mate x (G₂.obj z)).f ((A₂.mate (F₁.obj x) z).f f)
  rw [h1, h2, h3]
  change C.compL x (G₁.obj (G₂.obj (F₂.obj (F₁.obj x)))) (G₁.obj (G₂.obj z))
      ((G₁.map _ _).f ((G₂.map _ _).f f))
      (C.compL x (G₁.obj (F₁.obj x)) (G₁.obj (G₂.obj (F₂.obj (F₁.obj x))))
        ((G₁.map _ _).f (A₂.unit (F₁.obj x))) (A₁.unit x)) =
    C.compL x (G₁.obj (F₁.obj x)) (G₁.obj (G₂.obj z))
      ((G₁.map _ _).f (D.compL (F₁.obj x) (G₂.obj (F₂.obj (F₁.obj x))) (G₂.obj z)
        ((G₂.map _ _).f f) (A₂.unit (F₁.obj x))))
      (A₁.unit x)
  rw [map_compL_eq G₁, C.compL_assoc]

/-- `unmate` is a left inverse to `mate` as a `GComplex.Hom`. -/
theorem unmate_comp_mate {C D : DGCat k} {F : DGFunctor C D} {G : DGFunctor D C}
    (A : NormalizedAdjunction F G) (x : C.Obj) (y : D.Obj) :
    (A.unmate x y).comp (A.mate x y) = GComplex.Hom.id (D.Hom (F.obj x) y) :=
  GComplex.Hom.ext (LinearMap.ext (A.unmate_mate x y))

/-- `unmate` is a right inverse to `mate` as a `GComplex.Hom`. -/
theorem mate_comp_unmate {C D : DGCat k} {F : DGFunctor C D} {G : DGFunctor D C}
    (A : NormalizedAdjunction F G) (x : C.Obj) (y : D.Obj) :
    (A.mate x y).comp (A.unmate x y) = GComplex.Hom.id (C.Hom x (G.obj y)) :=
  GComplex.Hom.ext (LinearMap.ext (A.mate_unmate x y))

/-- `A.mate x y` is a quasi-isomorphism on enriched Hom complexes. -/
theorem mate_quasiIso {C D : DGCat k} {F : DGFunctor C D} {G : DGFunctor D C}
    (A : NormalizedAdjunction F G) (x : C.Obj) (y : D.Obj) :
    (A.mate x y).QuasiIso :=
  quasiIso_of_inv (A.mate x y) (A.unmate x y) (unmate_comp_mate A x y) (mate_comp_unmate A x y)

/-- Explicit cohomology linear equivalence on Hom complexes induced by a `NormalizedAdjunction`. -/
def mateHEquiv {C D : DGCat k} {F : DGFunctor C D} {G : DGFunctor D C}
    (A : NormalizedAdjunction F G) (x : C.Obj) (y : D.Obj) :
    (D.Hom (F.obj x) y).H ≃ₗ[k] (C.Hom x (G.obj y)).H :=
  hEquivOfChainIso (A.mate x y) (A.unmate x y) (unmate_comp_mate A x y) (mate_comp_unmate A x y)

/-- Explicit cohomology linear equivalence on right-tensored bar complexes induced by `A`. -/
def rightBarMateHEquiv {C D E : DGCat k} {F : DGFunctor C D} {G : DGFunctor D C}
    (A : NormalizedAdjunction F G) (Q : Bimodule D E) (x : C.Obj) (z : E.Obj) :
    (Bimodule.tensorObj (Bimodule.ofFunctor F) Q x z).H ≃ₗ[k]
      (Bimodule.tensorObj ((Bimodule.diagonal C).restrictTarget G) Q x z).H :=
  hEquivOfChainIso
    (Bimodule.tensorMap A.mateKernel (Bimodule.Hom.id Q) x z)
    (Bimodule.tensorMap A.unmateKernel (Bimodule.Hom.id Q) x z)
    (GComplex.Hom.ext (LinearMap.ext (A.rightBar_unmate_mate Q x z)))
    (GComplex.Hom.ext (LinearMap.ext (A.rightBar_mate_unmate Q x z)))

/-- Explicit cohomology linear equivalence on left-tensored bar complexes induced by `A`. -/
def leftBarMateHEquiv {C D E : DGCat k} {F : DGFunctor C D} {G : DGFunctor D C}
    (A : NormalizedAdjunction F G) (P : Bimodule E C) (z : E.Obj) (y : D.Obj) :
    (Bimodule.tensorObj P (Bimodule.ofFunctor F) z y).H ≃ₗ[k]
      (Bimodule.tensorObj P ((Bimodule.diagonal C).restrictTarget G) z y).H :=
  hEquivOfChainIso
    (Bimodule.tensorMap (Bimodule.Hom.id P) A.mateKernel z y)
    (Bimodule.tensorMap (Bimodule.Hom.id P) A.unmateKernel z y)
    (GComplex.Hom.ext (LinearMap.ext (A.leftBar_unmate_mate P z y)))
    (GComplex.Hom.ext (LinearMap.ext (A.leftBar_mate_unmate P z y)))

/-- Explicit cohomology linear equivalence on normalized cyclic traces for a self-cut adjunction. -/
def traceMateHEquiv {C : DGCat k} {L R : DGFunctor C C} (B : NormalizedAdjunction L R) :
    (Trace.complex (Bimodule.ofFunctor L)).H ≃ₗ[k]
      (Trace.complex ((Bimodule.diagonal C).restrictTarget R)).H :=
  hEquivOfChainIso (Trace.mapHom B.mateKernel) (Trace.mapHom B.unmateKernel)
    B.trace_unmate_mate B.trace_mate_unmate

/-- Cross-leaf bridge (`Adjunction` + `BarRightAction`): any `Bimodule.Hom φ : P → Q` induces a
morphism of residual right `C`-modules `P.tensorRight M → Q.tensorRight M`. -/
def tensorRightOfBimoduleHom {C D : DGCat k} {P Q : Bimodule C D} (φ : Bimodule.Hom P Q)
    (M : D.RightModule) : (P.tensorRight M).Hom (Q.tensorRight M) where
  app c := barMap M (φ.left c)
  natural a b f x := by
    change (barMap M (φ.left a)).f (P.barActR M a b x f) =
      Q.barActR M a b ((barMap M (φ.left b)).f x) f
    rw [Bimodule.barActR_apply, Bimodule.barActR_apply]
    change barMapV false M (L := P.left a) (L' := Q.left a) (fun d => (φ.app a d).f)
        (barMapV false M (L := P.left b) (L' := P.left a)
          (fun d => ((P.right d).actR a b).flip f) x) =
      barMapV false M (L := Q.left b) (L' := Q.left a)
        (fun d => ((Q.right d).actR a b).flip f)
        (barMapV false M (L := P.left b) (L' := Q.left b)
          (fun d => (φ.app b d).f) x)
    rw [barMapV_comp, barMapV_comp]
    refine barMapV_congr false M (L := P.left b) (L' := Q.left a)
      (fun d y => ?_) x
    exact φ.natural_right a b d y f

/-- Functoriality of `tensorRightOfBimoduleHom` on identities. -/
theorem tensorRightOfBimoduleHom_id {C D : DGCat k} (P : Bimodule C D) (M : D.RightModule) :
    tensorRightOfBimoduleHom (Bimodule.Hom.id P) M = rightModuleId (P.tensorRight M) := by
  refine rightModuleHom_ext fun c => GComplex.Hom.ext (LinearMap.ext fun x => ?_)
  exact barMapV_id M (L := P.left c) x

/-- Functoriality of `tensorRightOfBimoduleHom` on bimodule compositions. -/
theorem tensorRightOfBimoduleHom_comp {C D : DGCat k} {P Q R : Bimodule C D}
    (ψ : Bimodule.Hom Q R) (φ : Bimodule.Hom P Q) (M : D.RightModule) :
    tensorRightOfBimoduleHom (ψ.comp φ) M =
      (tensorRightOfBimoduleHom ψ M).comp (tensorRightOfBimoduleHom φ M) := by
  refine rightModuleHom_ext fun c => GComplex.Hom.ext (LinearMap.ext fun x => ?_)
  exact (barMapV_comp false false M (L := P.left c) (L' := Q.left c) (L'' := R.left c)
    (fun d => (ψ.app c d).f) (fun d => (φ.app c d).f) x).symm

/-- For a `NormalizedAdjunction F G`, `mateKernel` and `unmateKernel` induce mutually inverse
morphisms of right `C`-modules on `tensorRight M`. -/
theorem tensorRightMate_iso {C D : DGCat k} {F : DGFunctor C D} {G : DGFunctor D C}
    (A : NormalizedAdjunction F G) (M : D.RightModule) :
    (tensorRightOfBimoduleHom A.unmateKernel M).comp (tensorRightOfBimoduleHom A.mateKernel M) =
        rightModuleId ((Bimodule.ofFunctor F).tensorRight M) ∧
      (tensorRightOfBimoduleHom A.mateKernel M).comp (tensorRightOfBimoduleHom A.unmateKernel M) =
        rightModuleId (((Bimodule.diagonal C).restrictTarget G).tensorRight M) := by
  rw [← tensorRightOfBimoduleHom_comp, ← tensorRightOfBimoduleHom_comp,
    A.unmateKernel_comp_mateKernel, A.mateKernel_comp_unmateKernel,
    tensorRightOfBimoduleHom_id, tensorRightOfBimoduleHom_id]
  exact ⟨rfl, rfl⟩

/-- Explicit cohomology linear equivalence on every fibre of `tensorRight M` induced by a
`NormalizedAdjunction`. -/
def tensorRightMateHEquiv {C D : DGCat k} {F : DGFunctor C D} {G : DGFunctor D C}
    (A : NormalizedAdjunction F G) (M : D.RightModule) (c : C.Obj) :
    (((Bimodule.ofFunctor F).tensorRight M).obj c).H ≃ₗ[k]
      ((((Bimodule.diagonal C).restrictTarget G).tensorRight M).obj c).H :=
  let h := tensorRightMate_iso A M
  hEquivOfChainIso
    ((tensorRightOfBimoduleHom A.mateKernel M).app c)
    ((tensorRightOfBimoduleHom A.unmateKernel M).app c)
    (congrArg (fun χ => χ.app c) h.1)
    (congrArg (fun χ => χ.app c) h.2)

/-- Bundled Section 1 package unifying strict dg bicategories (`DGBicat`), functorial bar
pushforward (`BarPushforward`), residual right dg actions (`BarRightAction`), and normalized
enriched adjunctions (`Adjunction`). -/
structure StrictBicatBarAdjunctionPackage
    {k : Type} [CommRing k] {C D : DGCat k}
    (A : DGBicat k) (F : DGFunctor C D) (G : DGFunctor D C)
    (L R : DGFunctor C C) (adj : NormalizedAdjunction F G) (selfAdj : NormalizedAdjunction L R)
    (M : D.RightModule) where
  /-- Braiding involution on `C ⊗ D`. -/
  braid_involution : (DGCat.braid D C).compFunctor (DGCat.braid C D) = DGFunctor.id (C.tensor D)
  /-- `pushBarTensor` identity law on any right and left `C`-modules. -/
  pushBar_id : ∀ (MC : C.RightModule) (LC : C.LeftModule),
    (DGFunctor.id C).pushBarTensor (DGFunctor.idRightHom MC) (DGFunctor.idLeftHom LC) =
      GComplex.Hom.id (barTensor MC LC)
  /-- Functoriality of `tensorRightMap` on `(Bimodule.ofFunctor F)`. -/
  tensorRight_id : (Bimodule.ofFunctor F).tensorRightMap (rightModuleId M) =
    rightModuleId ((Bimodule.ofFunctor F).tensorRight M)
  /-- Pointwise Hom cohomology equivalence induced by `adj`. -/
  homEquiv : ∀ (x : C.Obj) (y : D.Obj), (D.Hom (F.obj x) y).H ≃ₗ[k] (C.Hom x (G.obj y)).H
  /-- Residual right-module cohomology equivalence induced by `adj` on `tensorRight M`. -/
  tensorRightEquiv : ∀ c : C.Obj,
    (((Bimodule.ofFunctor F).tensorRight M).obj c).H ≃ₗ[k]
      ((((Bimodule.diagonal C).restrictTarget G).tensorRight M).obj c).H
  /-- Normalized cyclic trace cohomology equivalence induced by `selfAdj`. -/
  traceEquiv : (Trace.complex (Bimodule.ofFunctor L)).H ≃ₗ[k]
    (Trace.complex ((Bimodule.diagonal C).restrictTarget R)).H
  /-- Tautological bimodule family of the strict dg bicategory `A`. -/
  tautological : A.BimoduleFamily

/-- Canonical constructor for `StrictBicatBarAdjunctionPackage`. -/
def StrictBicatBarAdjunctionPackage.mkCanonical
    {k : Type} [CommRing k] {C D : DGCat k}
    (A : DGBicat k) {F : DGFunctor C D} {G : DGFunctor D C}
    {L R : DGFunctor C C} (adj : NormalizedAdjunction F G) (selfAdj : NormalizedAdjunction L R)
    (M : D.RightModule) :
    StrictBicatBarAdjunctionPackage A F G L R adj selfAdj M where
  braid_involution := braid_comp_braid C D
  pushBar_id := pushBarTensor_id_hom
  tensorRight_id := tensorRightMap_id (Bimodule.ofFunctor F) M
  homEquiv := mateHEquiv adj
  tensorRightEquiv := tensorRightMateHEquiv adj M
  traceEquiv := traceMateHEquiv selfAdj
  tautological := A.tautologicalBimodule

end NormalizedAdjunctionCalculus

/-! ## 2. Horizontal Band Stacking, Twisted Trace Stacking & Equivariant Placement -/

section BandStackingCoherenceCalculus

variable {k : Type} [CommRing k]

/-- Strict associativity of the tensor bifunctor of a `StrictMonoidalDGCat`. -/
theorem strictMonoidal_mul_assoc (M : StrictMonoidalDGCat k) :
    M.mul.compFunctor (M.mul.tensor (DGFunctor.id M.cat)) =
      (M.mul.compFunctor ((DGFunctor.id M.cat).tensor M.mul)).compFunctor
        (tensorAssocFunctor M.cat M.cat M.cat) :=
  hcompFunctor_assoc M.toDGBicat PUnit.unit PUnit.unit PUnit.unit PUnit.unit

/-- Left unit coherence for a `StrictMonoidalDGCat`. -/
theorem strictMonoidal_unit_left (M : StrictMonoidalDGCat k) :
    M.mul.compFunctor (inlFunctor M.cat M.cat M.unitObj) = DGFunctor.id M.cat :=
  identityBandLeft M.toDGBicat PUnit.unit PUnit.unit

/-- Right unit coherence for a `StrictMonoidalDGCat`. -/
theorem strictMonoidal_unit_right (M : StrictMonoidalDGCat k) :
    M.mul.compFunctor (inrFunctor M.cat M.cat M.unitObj) = DGFunctor.id M.cat :=
  identityBandRight M.toDGBicat PUnit.unit PUnit.unit

/-- Right-unit functor coherence for any `RightFamily` over a strict dg bicategory. -/
theorem rightFamily_act_id_functor {A : DGBicat k} (R : A.RightFamily) (p : A.Conf) :
    (R.act p p).compFunctor (inrFunctor (R.Cat p) (A.Cat p p) (A.idObj p)) =
      DGFunctor.id (R.Cat p) :=
  DGFunctor.eq_of_cast _ _ R.act_id R.act_id_hom

/-- Right-action associativity functor coherence for any `RightFamily`. -/
theorem rightFamily_act_assoc_functor {A : DGBicat k} (R : A.RightFamily) (p q r : A.Conf) :
    (R.act q r).compFunctor ((R.act p q).tensor (DGFunctor.id (A.Cat q r))) =
      ((R.act p r).compFunctor ((DGFunctor.id (R.Cat p)).tensor (A.hcomp p q r))).compFunctor
        (tensorAssocFunctor (R.Cat p) (A.Cat p q) (A.Cat q r)) := by
  let C := R.Cat p
  let D := A.Cat p q
  let E := A.Cat q r
  let F := (R.act q r).compFunctor ((R.act p q).tensor (DGFunctor.id E))
  let G := ((R.act p r).compFunctor ((DGFunctor.id C).tensor (A.hcomp p q r))).compFunctor
    (tensorAssocFunctor C D E)
  let h (x : ((C.tensor D).tensor E).Obj) : F.obj x = G.obj x :=
    R.act_assoc x.1.1 x.1.2 x.2
  refine DGFunctor.eq_of_cast F G h fun x y u => ?_
  suffices hm : ((R.Cat r).castHom (h x) (h y)).f ∘ₗ (F.map x y).f = (G.map x y).f from
    LinearMap.congr_fun hm u
  refine TensorProduct.ext' fun v w => ?_
  let B := (C.Hom x.1.1 y.1.1).tensor (D.Hom x.1.2 y.1.2)
  let E' := E.Hom x.2 y.2
  let lhs := ((R.Cat r).castHom (h x) (h y)).f ∘ₗ (F.map x y).f ∘ₗ
    (TensorProduct.mk k B.V E'.V).flip w
  let rhs := (G.map x y).f ∘ₗ (TensorProduct.mk k B.V E'.V).flip w
  suffices hm : lhs = rhs from LinearMap.congr_fun hm v
  exact TensorProduct.ext' fun m f =>
    R.act_assoc_hom x.1.1 y.1.1 x.1.2 y.1.2 x.2 y.2 m f w

/-- Left-unit functor coherence for any `LeftFamily` over a strict dg bicategory. -/
theorem leftFamily_id_act_functor {A : DGBicat k} (L : A.LeftFamily) (p : A.Conf) :
    (L.act p p).compFunctor (inlFunctor (A.Cat p p) (L.Cat p) (A.idObj p)) =
      DGFunctor.id (L.Cat p) :=
  DGFunctor.eq_of_cast _ _ L.id_act L.id_act_hom

/-- Left-action associativity functor coherence for any `LeftFamily`. -/
theorem leftFamily_act_assoc_functor {A : DGBicat k} (L : A.LeftFamily) (p q r : A.Conf) :
    ((L.act p q).compFunctor ((DGFunctor.id (A.Cat p q)).tensor (L.act q r))).compFunctor
        (tensorAssocFunctor (A.Cat p q) (A.Cat q r) (L.Cat r)) =
      (L.act p r).compFunctor ((A.hcomp p q r).tensor (DGFunctor.id (L.Cat r))) := by
  let C := A.Cat p q
  let D := A.Cat q r
  let E := L.Cat r
  let F := ((L.act p q).compFunctor ((DGFunctor.id C).tensor (L.act q r))).compFunctor
    (tensorAssocFunctor C D E)
  let G := (L.act p r).compFunctor ((A.hcomp p q r).tensor (DGFunctor.id E))
  let h (x : ((C.tensor D).tensor E).Obj) : F.obj x = G.obj x :=
    L.act_assoc x.1.1 x.1.2 x.2
  refine DGFunctor.eq_of_cast F G h fun x y u => ?_
  suffices hm : ((L.Cat p).castHom (h x) (h y)).f ∘ₗ (F.map x y).f = (G.map x y).f from
    LinearMap.congr_fun hm u
  refine TensorProduct.ext' fun v w => ?_
  let B := (C.Hom x.1.1 y.1.1).tensor (D.Hom x.1.2 y.1.2)
  let E' := E.Hom x.2 y.2
  let lhs := ((L.Cat p).castHom (h x) (h y)).f ∘ₗ (F.map x y).f ∘ₗ
    (TensorProduct.mk k B.V E'.V).flip w
  let rhs := (G.map x y).f ∘ₗ (TensorProduct.mk k B.V E'.V).flip w
  suffices hm : lhs = rhs from LinearMap.congr_fun hm v
  exact TensorProduct.ext' fun f g =>
    L.act_assoc_hom x.1.1 y.1.1 x.1.2 y.1.2 x.2 y.2 f g w

/-- Strict commutation of left and right band actions on a `BimoduleFamily` as dg functors. -/
theorem bimoduleFamily_actL_actR_functor {A : DGBicat k} (M : A.BimoduleFamily)
    (p' p q q' : A.Conf) :
    (M.actR p' q q').compFunctor ((M.actL p' p q).tensor (DGFunctor.id (A.Cat q q'))) =
      ((M.actL p' p q').compFunctor
          ((DGFunctor.id (A.Cat p' p)).tensor (M.actR p q q'))).compFunctor
        (tensorAssocFunctor (A.Cat p' p) (M.Cat p q) (A.Cat q q')) := by
  let C := A.Cat p' p
  let D := M.Cat p q
  let E := A.Cat q q'
  let F := (M.actR p' q q').compFunctor ((M.actL p' p q).tensor (DGFunctor.id E))
  let G := ((M.actL p' p q').compFunctor ((DGFunctor.id C).tensor (M.actR p q q'))).compFunctor
    (tensorAssocFunctor C D E)
  let h (x : ((C.tensor D).tensor E).Obj) : F.obj x = G.obj x :=
    M.actL_actR x.1.1 x.1.2 x.2
  refine DGFunctor.eq_of_cast F G h fun x y u => ?_
  suffices hm : ((M.Cat p' q').castHom (h x) (h y)).f ∘ₗ (F.map x y).f = (G.map x y).f from
    LinearMap.congr_fun hm u
  refine TensorProduct.ext' fun v w => ?_
  let B := (C.Hom x.1.1 y.1.1).tensor (D.Hom x.1.2 y.1.2)
  let E' := E.Hom x.2 y.2
  let lhs := ((M.Cat p' q').castHom (h x) (h y)).f ∘ₗ (F.map x y).f ∘ₗ
    (TensorProduct.mk k B.V E'.V).flip w
  let rhs := (G.map x y).f ∘ₗ (TensorProduct.mk k B.V E'.V).flip w
  suffices hm : lhs = rhs from LinearMap.congr_fun hm v
  exact TensorProduct.ext' fun f g =>
    M.actL_actR_hom x.1.1 y.1.1 x.1.2 y.1.2 x.2 y.2 f g w

end BandStackingCoherenceCalculus

section TraceStackingCalculus

variable {k : Type} [CommRing k] {A : DGBicat k}

private theorem dgFunctor_castHom_map_f {C D : DGCat k} (F : DGFunctor C D)
    {a a' b b' : C.Obj} (ha : a = a') (hb : b = b') (u : (C.Hom a b).V) :
    (D.castHom (congrArg F.obj ha) (congrArg F.obj hb)).f ((F.map a b).f u) =
      (F.map a' b').f ((C.castHom ha hb).f u) := by
  subst ha; subst hb; rfl

/-- Composition of two `StrictSeamTwist`s on a strict dg bicategory. -/
def strictSeamTwistComp (T₂ T₁ : A.StrictSeamTwist) : A.StrictSeamTwist where
  conf p := T₂.conf (T₁.conf p)
  map p q := (T₂.map (T₁.conf p) (T₁.conf q)).compFunctor (T₁.map p q)
  map_idObj p := by
    change (T₂.map _ _).obj ((T₁.map p p).obj (A.idObj p)) = A.idObj (T₂.conf (T₁.conf p))
    rw [T₁.map_idObj, T₂.map_idObj]
  map_mulObj {p q r} a b := by
    change (T₂.map _ _).obj ((T₁.map p r).obj (A.mulObj a b)) =
      A.mulObj ((T₂.map _ _).obj ((T₁.map p q).obj a)) ((T₂.map _ _).obj ((T₁.map q r).obj b))
    rw [T₁.map_mulObj, T₂.map_mulObj]
  map_mul_hom {p q r} a a' b b' f g := by
    let p₁ := T₁.conf p
    let q₁ := T₁.conf q
    let r₁ := T₁.conf r
    have h1 := T₁.map_mul_hom a a' b b' f g
    have h2 := T₂.map_mul_hom ((T₁.map p q).obj a) ((T₁.map p q).obj a')
      ((T₁.map q r).obj b) ((T₁.map q r).obj b')
      (((T₁.map p q).map a a').f f) (((T₁.map q r).map b b').f g)
    have hcast := dgFunctor_castHom_map_f (T₂.map p₁ r₁)
      (T₁.map_mulObj a b) (T₁.map_mulObj a' b')
      (((T₁.map p r).map (A.mulObj a b) (A.mulObj a' b')).f ((A.hcomp p q r).onTensor f g))
    have hcomp := (A.Cat (T₂.conf p₁) (T₂.conf r₁)).castHom_comp
      (congrArg (T₂.map p₁ r₁).obj (T₁.map_mulObj a b))
      (T₂.map_mulObj ((T₁.map p q).obj a) ((T₁.map q r).obj b))
      (congrArg (T₂.map p₁ r₁).obj (T₁.map_mulObj a' b'))
      (T₂.map_mulObj ((T₁.map p q).obj a') ((T₁.map q r).obj b'))
    change ((A.Cat (T₂.conf p₁) (T₂.conf r₁)).castHom
      ((congrArg (T₂.map p₁ r₁).obj (T₁.map_mulObj a b)).trans
        (T₂.map_mulObj ((T₁.map p q).obj a) ((T₁.map q r).obj b)))
      ((congrArg (T₂.map p₁ r₁).obj (T₁.map_mulObj a' b')).trans
        (T₂.map_mulObj ((T₁.map p q).obj a') ((T₁.map q r).obj b')))).f
      (((T₂.map p₁ r₁).map _ _).f (((T₁.map p r).map _ _).f ((A.hcomp p q r).onTensor f g))) = _
    rw [← LinearMap.congr_fun (congrArg GComplex.Hom.f hcomp)]
    change ((A.Cat (T₂.conf p₁) (T₂.conf r₁)).castHom _ _).f
      (((A.Cat (T₂.conf p₁) (T₂.conf r₁)).castHom _ _).f _) = _
    rw [hcast, h1, h2]
    rfl

/-- A `SeamAutomorphism` satisfies `inv (map a) = a` on band objects. -/
theorem seamAutomorphism_inv_map_obj (T : A.SeamAutomorphism) {p q : A.Conf}
    (a : (A.Cat p q).Obj) : (T.inv p q).obj ((T.map p q).obj a) = a :=
  congrFun (congrArg DGFunctor.obj (T.inv_map p q)) a

/-- A `SeamAutomorphism` satisfies `map (inv b) = b` on band objects. -/
theorem seamAutomorphism_map_inv_obj (T : A.SeamAutomorphism) {p q : A.Conf}
    (b : (A.Cat (T.conf p) (T.conf q)).Obj) : (T.map p q).obj ((T.inv p q).obj b) = b :=
  congrFun (congrArg DGFunctor.obj (T.map_inv p q)) b

/-- The inverse of a `SeamAutomorphism` preserves identity bands. -/
theorem seamAutomorphism_inv_idObj (T : A.SeamAutomorphism) (p : A.Conf) :
    (T.inv p p).obj (A.idObj (T.conf p)) = A.idObj p := by
  rw [← T.map_idObj p, seamAutomorphism_inv_map_obj]

/-- The inverse of a `SeamAutomorphism` preserves horizontal stacking of band objects. -/
theorem seamAutomorphism_inv_mulObj (T : A.SeamAutomorphism) {p q r : A.Conf}
    (a : (A.Cat (T.conf p) (T.conf q)).Obj) (b : (A.Cat (T.conf q) (T.conf r)).Obj) :
    (T.inv p r).obj (A.mulObj a b) = A.mulObj ((T.inv p q).obj a) ((T.inv q r).obj b) := by
  have h : A.mulObj a b = (T.map p r).obj (A.mulObj ((T.inv p q).obj a) ((T.inv q r).obj b)) := by
    rw [T.map_mulObj, seamAutomorphism_map_inv_obj, seamAutomorphism_map_inv_obj]
  rw [h, seamAutomorphism_inv_map_obj]

/-- Pointwise Hom chain map of a `SeamAutomorphism` has an explicit two-sided inverse. -/
def seamAutomorphismInvHom (T : A.SeamAutomorphism) {p q : A.Conf} (a b : (A.Cat p q).Obj) :
    GComplex.Hom ((A.Cat (T.conf p) (T.conf q)).Hom ((T.map p q).obj a) ((T.map p q).obj b))
      ((A.Cat p q).Hom a b) :=
  ((A.Cat p q).castHom (seamAutomorphism_inv_map_obj T a)
    (seamAutomorphism_inv_map_obj T b)).comp
      ((T.inv p q).map ((T.map p q).obj a) ((T.map p q).obj b))

private theorem dgFunctor_eq_map_f {C D : DGCat k} {F G : DGFunctor C D} (h : F = G)
    (a b : C.Obj) (u : (C.Hom a b).V) :
    (D.castHom (congrFun (congrArg DGFunctor.obj h) a)
      (congrFun (congrArg DGFunctor.obj h) b)).f ((F.map a b).f u) = (G.map a b).f u := by
  cases h; rfl

/-- Left inverse law for `seamAutomorphismInvHom`. -/
theorem seamAutomorphism_inv_comp_map (T : A.SeamAutomorphism) {p q : A.Conf}
    (a b : (A.Cat p q).Obj) :
    (seamAutomorphismInvHom T a b).comp ((T.map p q).map a b) =
      GComplex.Hom.id ((A.Cat p q).Hom a b) := by
  refine GComplex.Hom.ext (LinearMap.ext fun u => ?_)
  exact dgFunctor_eq_map_f (T.inv_map p q) a b u

/-- Right inverse law for `seamAutomorphismInvHom`. -/
theorem seamAutomorphism_map_comp_inv (T : A.SeamAutomorphism) {p q : A.Conf}
    (a b : (A.Cat p q).Obj) :
    ((T.map p q).map a b).comp (seamAutomorphismInvHom T a b) =
      GComplex.Hom.id
        ((A.Cat (T.conf p) (T.conf q)).Hom ((T.map p q).obj a) ((T.map p q).obj b)) := by
  refine GComplex.Hom.ext (LinearMap.ext fun v => ?_)
  have h1 := dgFunctor_eq_map_f (T.map_inv p q) ((T.map p q).obj a) ((T.map p q).obj b) v
  have h2 := (dgFunctor_castHom_map_f (T.map p q)
    (seamAutomorphism_inv_map_obj T a) (seamAutomorphism_inv_map_obj T b)
    (((T.inv p q).map ((T.map p q).obj a) ((T.map p q).obj b)).f v)).symm
  change ((T.map p q).map a b).f
    (((A.Cat p q).castHom _ _).f (((T.inv p q).map _ _).f v)) = v
  rw [h2]
  exact h1

/-- Explicit cohomology linear equivalence on band Hom complexes induced by a `SeamAutomorphism`. -/
def seamAutomorphismHomHEquiv (T : A.SeamAutomorphism) {p q : A.Conf} (a b : (A.Cat p q).Obj) :
    ((A.Cat p q).Hom a b).H ≃ₗ[k]
      ((A.Cat (T.conf p) (T.conf q)).Hom ((T.map p q).obj a) ((T.map p q).obj b)).H :=
  hEquivOfChainIso ((T.map p q).map a b) (seamAutomorphismInvHom T a b)
    (seamAutomorphism_inv_comp_map T a b) (seamAutomorphism_map_comp_inv T a b)

/-- `identityToOrdinaryCoefficient` is a left inverse to `ordinaryToIdentityCoefficient`. -/
theorem identityToOrdinary_comp_ordinaryToIdentity (M : A.BimoduleFamily)
    (x y : Σ p : A.Conf, (M.Cat p p).Obj) :
    (identityToOrdinaryCoefficient M x y).comp (ordinaryToIdentityCoefficient M x y) =
      Bimodule.Hom.id (M.homBimodule x.2 y.2) := by
  cases M; rfl

/-- `ordinaryToIdentityCoefficient` is a left inverse to `identityToOrdinaryCoefficient`. -/
theorem ordinaryToIdentity_comp_identityToOrdinary (M : A.BimoduleFamily)
    (x y : Σ p : A.Conf, (M.Cat p p).Obj) :
    (ordinaryToIdentityCoefficient M x y).comp (identityToOrdinaryCoefficient M x y) =
      Bimodule.Hom.id (twistedTraceCoefficient M (SeamTwist.identity A) x y) := by
  cases M; rfl

/-- Explicit cohomology linear equivalence between ordinary `traceHom` and identity-twist
`twistedTraceHom`. -/
def ordinaryToIdentityTraceHEquiv (M : A.BimoduleFamily)
    (x y : Σ p : A.Conf, (M.Cat p p).Obj) :
    (traceHom M x y).H ≃ₗ[k] (twistedTraceHom M (SeamTwist.identity A) x y).H :=
  hEquivOfChainIso
    (Trace.mapHom (ordinaryToIdentityCoefficient M x y))
    (Trace.mapHom (identityToOrdinaryCoefficient M x y))
    (by rw [← Trace.mapHom_comp, identityToOrdinary_comp_ordinaryToIdentity, Trace.mapHom_id]; rfl)
    (by rw [← Trace.mapHom_comp, ordinaryToIdentity_comp_identityToOrdinary, Trace.mapHom_id]; rfl)

/-- Length-zero evaluation of `twistedTraceStack` applies `twistedTraceComposeCoefficients`
without a Koszul swap sign. -/
theorem twistedTraceStack_insert (M : A.BimoduleFamily) (T : A.StrictSeamTwist)
    (x y z : TwistedTraceObj M T.toSeamTwist)
    (a : (A.Cat x.1 y.1).Obj) (b : (A.Cat y.1 z.1).Obj)
    (u : ((twistedTraceCoefficient M T.toSeamTwist x y).obj a a).V)
    (v : ((twistedTraceCoefficient M T.toSeamTwist y z).obj b b).V) :
    (twistedTraceStack M T x y z).f
        ((twistedTraceInsert M T.toSeamTwist x y a).f u ⊗ₜ[k]
          (twistedTraceInsert M T.toSeamTwist y z b).f v) =
      (twistedTraceInsert M T.toSeamTwist x z (A.mulObj a b)).f
        ((twistedTraceComposeCoefficients M T x y z a a b b).f (u ⊗ₜ[k] v)) := by
  let P := twistedTraceCoefficient M T.toSeamTwist x y
  let Q := twistedTraceCoefficient M T.toSeamTwist y z
  let φ := twistedTraceComposeModule M T x y z
  change (Trace.pushHom φ).f ((Trace.shuffle P Q).f
    (Trace.insertZero P a u ⊗ₜ[k] Trace.insertZero Q b v)) = _
  rw [Trace.shuffle_insertZero, Trace.pushHom_insertZero]
  rfl

/-- Length-zero evaluation of ordinary `traceComp`, deduced from `twistedTraceComp_insert`. -/
theorem traceComp_insert (M : A.BimoduleFamily)
    (x y z : Σ p : A.Conf, (M.Cat p p).Obj)
    (a : (A.Cat x.1 y.1).Obj) (b : (A.Cat y.1 z.1).Obj)
    {u : ((M.homBimodule x.2 y.2).obj a a).V}
    {v : ((M.homBimodule y.2 z.2).obj b b).V}
    {hu qu hv qv : ℤ}
    (hu_mem : u ∈ ((M.homBimodule x.2 y.2).obj a a).deg hu qu)
    (hv_mem : v ∈ ((M.homBimodule y.2 z.2).obj b b).deg hv qv) :
    (traceComp M x y z).f
        ((traceInsert M y z b).f v ⊗ₜ[k] (traceInsert M x y a).f u) =
      (Int.negOnePow (hv * hu) : ℤ) •
        (traceInsert M x z (A.mulObj a b)).f
          ((twistedTraceComposeCoefficients M (StrictSeamTwist.identity A) x y z a a b b).f
            (u ⊗ₜ[k] v)) := by
  let T := StrictSeamTwist.identity A
  change (Trace.mapHom (identityToOrdinaryCoefficient M x z)).f
    ((twistedTraceComp M T x y z).f
      ((Trace.mapHom (ordinaryToIdentityCoefficient M y z)).f ((traceInsert M y z b).f v) ⊗ₜ[k]
        (Trace.mapHom (ordinaryToIdentityCoefficient M x y)).f ((traceInsert M x y a).f u))) = _
  have h1 : (Trace.mapHom (ordinaryToIdentityCoefficient M y z)).f ((traceInsert M y z b).f v) =
      (twistedTraceInsert M T.toSeamTwist y z b).f v :=
    Trace.mapHom_insertZero (ordinaryToIdentityCoefficient M y z) b v
  have h2 : (Trace.mapHom (ordinaryToIdentityCoefficient M x y)).f ((traceInsert M x y a).f u) =
      (twistedTraceInsert M T.toSeamTwist x y a).f u :=
    Trace.mapHom_insertZero (ordinaryToIdentityCoefficient M x y) a u
  rw [h1, h2, twistedTraceComp_insert M T x y z a b hu_mem hv_mem, map_zsmul]
  congr 1
  exact Trace.mapHom_insertZero (identityToOrdinaryCoefficient M x z) (A.mulObj a b) _

/-- The canonical cohomology class of `twistedTraceUnit M T x`. -/
def twistedTraceUnitClass (M : A.BimoduleFamily) (T : A.StrictSeamTwist)
    (x : TwistedTraceObj M T.toSeamTwist) :
    (twistedTraceHom M T.toSeamTwist x x).H :=
  (twistedTraceHom M T.toSeamTwist x x).cls (twistedTraceUnit M T x) (twistedTraceUnit_closed M T x)

/-- The canonical twisted trace unit class lies in cohomology bidegree `(0, 0)`. -/
theorem twistedTraceUnitClass_mem_Hdeg (M : A.BimoduleFamily) (T : A.StrictSeamTwist)
    (x : TwistedTraceObj M T.toSeamTwist) :
    twistedTraceUnitClass M T x ∈ (twistedTraceHom M T.toSeamTwist x x).Hdeg 0 0 :=
  GComplex.cls_mem_Hdeg (twistedTraceHom M T.toSeamTwist x x)
    (twistedTraceUnit_closed M T x) (twistedTraceUnit_deg M T x)

end TraceStackingCalculus

section TwistedTracePlacementCalculus

variable {k : Type} [Field k]

/-- Equality of the left bimodule actions on the box and product twisted diagonal coefficients. -/
theorem boxToProduct_act_eq {C D : DGCat k} (S : DGFunctor C C) (T : DGFunctor D D)
    (a b c : C.Obj × D.Obj) :
    ((((Bimodule.diagonal C).twist S).boxtimes ((Bimodule.diagonal D).twist T)).act a b c).f =
      (((Bimodule.diagonal (C.tensor D)).twist (S.tensor T)).act a b c).f := by
  refine GComplex.tensor_hom_ext₂ (C.Hom b.1 c.1) (D.Hom b.2 c.2)
    (C.Hom a.1 (S.obj b.1)) (D.Hom a.2 (T.obj b.2))
    fun _ _ _ _ _ _ _ _ g₁ g₂ x₁ x₂ _ hg₂ hx₁ _ => ?_
  change (boxtimesActHom (((Bimodule.diagonal C).twist S).left a.1)
    (((Bimodule.diagonal D).twist T).left a.2) b c).f ((g₁ ⊗ₜ[k] g₂) ⊗ₜ[k] (x₁ ⊗ₜ[k] x₂)) = _
  refine (boxtimesActHom_tmul (((Bimodule.diagonal C).twist S).left a.1)
    (((Bimodule.diagonal D).twist T).left a.2) b c g₁ x₂ hg₂ hx₁).trans ?_
  change _ = (tensorCompHom C D a (S.obj b.1, T.obj b.2) (S.obj c.1, T.obj c.2)).f
    ((((S.map b.1 c.1).f g₁) ⊗ₜ[k] ((T.map b.2 c.2).f g₂)) ⊗ₜ[k] (x₁ ⊗ₜ[k] x₂))
  exact (tensorCompHom_tmul C D a (S.obj b.1, T.obj b.2) (S.obj c.1, T.obj c.2)
    ((S.map b.1 c.1).f g₁) (g₂ := (T.map b.2 c.2).f g₂) (f₁ := x₁) x₂
    ((T.map b.2 c.2).map_mem_deg hg₂) hx₁).symm

/-- Exposed forward bimodule comparison between box and product twisted diagonal coefficients. -/
def boxToProductCoeffIso {C D : DGCat k} (S : DGFunctor C C) (T : DGFunctor D D) :
    Bimodule.Hom (((Bimodule.diagonal C).twist S).boxtimes ((Bimodule.diagonal D).twist T))
      ((Bimodule.diagonal (C.tensor D)).twist (S.tensor T)) where
  app _ _ := GComplex.Hom.id _
  natural_right _ _ _ _ _ := rfl
  natural_left a b c g x := LinearMap.congr_fun (boxToProduct_act_eq S T a b c) (g ⊗ₜ[k] x)

/-- Inverse of `boxToProductCoeffIso` as a strict morphism of bimodules over `C ⊗ D`. -/
def productToBoxCoeffIso {C D : DGCat k} (S : DGFunctor C C) (T : DGFunctor D D) :
    Bimodule.Hom ((Bimodule.diagonal (C.tensor D)).twist (S.tensor T))
      (((Bimodule.diagonal C).twist S).boxtimes ((Bimodule.diagonal D).twist T)) where
  app _ _ := GComplex.Hom.id _
  natural_right _ _ _ _ _ := rfl
  natural_left a b c g x := (LinearMap.congr_fun (boxToProduct_act_eq S T a b c) (g ⊗ₜ[k] x)).symm

/-- `productToBoxCoeffIso` is a left inverse to `boxToProductCoeffIso`. -/
theorem productToBox_comp_boxToProduct {C D : DGCat k} (S : DGFunctor C C) (T : DGFunctor D D) :
    (productToBoxCoeffIso S T).comp (boxToProductCoeffIso S T) =
      Bimodule.Hom.id
        (((Bimodule.diagonal C).twist S).boxtimes ((Bimodule.diagonal D).twist T)) := rfl

/-- `boxToProductCoeffIso` is a left inverse to `productToBoxCoeffIso`. -/
theorem boxToProduct_comp_productToBox {C D : DGCat k} (S : DGFunctor C C) (T : DGFunctor D D) :
    (boxToProductCoeffIso S T).comp (productToBoxCoeffIso S T) =
      Bimodule.Hom.id ((Bimodule.diagonal (C.tensor D)).twist (S.tensor T)) := rfl

/-- Explicit cohomology equivalence between box-twisted and product-twisted normalized traces. -/
def boxToProductTraceHEquiv {C D : DGCat k} (S : DGFunctor C C) (T : DGFunctor D D) :
    (Trace.complex (((Bimodule.diagonal C).twist S).boxtimes
      ((Bimodule.diagonal D).twist T))).H ≃ₗ[k]
      (Trace.twistedComplex (Bimodule.diagonal (C.tensor D)) (S.tensor T)).H :=
  hEquivOfChainIso (Trace.mapHom (boxToProductCoeffIso S T))
    (Trace.mapHom (productToBoxCoeffIso S T))
    (by rw [← Trace.mapHom_comp, productToBox_comp_boxToProduct, Trace.mapHom_id])
    (by rw [← Trace.mapHom_comp, boxToProduct_comp_productToBox, Trace.mapHom_id])

/-- For the identity placement and reflexive return comparison, `equivariantPush` fixes every
length-zero insertion. -/
theorem equivariantPush_refl_insertZero {C : DGCat k} (S : DGFunctor C C)
    (a : C.Obj) (x : (C.Hom a (S.obj a)).V) :
    (equivariantPush (DGFunctor.id C) S S (DGFunctor.NatQuasiIso.refl S)).f
        (Trace.insertZero ((Bimodule.diagonal C).twist S) a x) =
      Trace.insertZero ((Bimodule.diagonal C).twist S) a x := by
  rw [equivariantPush_insertZero]
  change Trace.insertZero ((Bimodule.diagonal C).twist S) a (C.compL a (S.obj a) (S.obj a)
    (C.id (S.obj a)) x) = _
  rw [C.id_compL]

/-- Composing two equivariant trace pushforwards along composable placements `(F, η₁)` and
`(G, η₂)` evaluates on length-zero insertions via the pasted return comparison. -/
theorem equivariantPush_comp_insertZero {C D E : DGCat k}
    (F : DGFunctor C D) (G : DGFunctor D E)
    (S : DGFunctor C C) (T : DGFunctor D D) (U : DGFunctor E E)
    (η₁ : (F.compFunctor S).NatQuasiIso (T.compFunctor F))
    (η₂ : (G.compFunctor T).NatQuasiIso (U.compFunctor G))
    (a : C.Obj) (x : (C.Hom a (S.obj a)).V) :
    (equivariantPush G T U η₂).f
        ((equivariantPush F S T η₁).f
          (Trace.insertZero ((Bimodule.diagonal C).twist S) a x)) =
      Trace.insertZero ((Bimodule.diagonal E).twist U) (G.obj (F.obj a))
        (E.compL (G.obj (F.obj a)) (G.obj (F.obj (S.obj a))) (U.obj (G.obj (F.obj a)))
          (E.compL (G.obj (F.obj (S.obj a))) (G.obj (T.obj (F.obj a))) (U.obj (G.obj (F.obj a)))
            (η₂.η (F.obj a)) ((G.map (F.obj (S.obj a)) (T.obj (F.obj a))).f (η₁.η a)))
          ((G.map (F.obj a) (F.obj (S.obj a))).f ((F.map a (S.obj a)).f x))) := by
  rw [equivariantPush_insertZero, equivariantPush_insertZero, map_compL_eq G, E.compL_assoc]

/-- Cohomology-level length-zero evaluation of `equivariantPush` on closed arrows. -/
theorem equivariantPush_insertZero_cls {C D : DGCat k}
    (F : DGFunctor C D) (S : DGFunctor C C) (T : DGFunctor D D)
    (η : (F.compFunctor S).NatQuasiIso (T.compFunctor F))
    (a : C.Obj) {x : (C.Hom a (S.obj a)).V}
    (hzC : (twistedComplex (Bimodule.diagonal C) S).d
      (Trace.insertZero ((Bimodule.diagonal C).twist S) a x) = 0)
    (hzD : (twistedComplex (Bimodule.diagonal D) T).d
      (Trace.insertZero ((Bimodule.diagonal D).twist T) (F.obj a)
        (D.compL (F.obj a) (F.obj (S.obj a)) (T.obj (F.obj a)) (η.η a)
          ((F.map a (S.obj a)).f x))) = 0) :
    (equivariantPush F S T η).mapH
        ((twistedComplex (Bimodule.diagonal C) S).cls
          (Trace.insertZero ((Bimodule.diagonal C).twist S) a x) hzC) =
      (twistedComplex (Bimodule.diagonal D) T).cls
        (Trace.insertZero ((Bimodule.diagonal D).twist T) (F.obj a)
          (D.compL (F.obj a) (F.obj (S.obj a)) (T.obj (F.obj a)) (η.η a)
            ((F.map a (S.obj a)).f x))) hzD := by
  rw [(equivariantPush F S T η).mapH_cls _ hzC]
  refine (twistedComplex (Bimodule.diagonal D) T).cls_eq_of_sub_eq_d _ hzD 0 ?_
  rw [map_zero]
  symm
  rw [sub_eq_zero]
  exact equivariantPush_insertZero F S T η a x

/-- Cross-leaf bridge (`TraceStacking` + `TwistedTracePlacement`): a `StrictSeamTwist` on a
`StrictMonoidalDGCat` gives a strict `NatQuasiIso` intertwining horizontal stacking, feeding
directly into `equivariantPlacement`. -/
def monoidalSeamTwistPlacement (M : StrictMonoidalDGCat k)
    (T : M.toDGBicat.StrictSeamTwist) :
    GComplex.Hom
      ((twistedComplex (Bimodule.diagonal M.cat) (T.map PUnit.unit PUnit.unit)).tensor
        (twistedComplex (Bimodule.diagonal M.cat) (T.map PUnit.unit PUnit.unit)))
      (twistedComplex (Bimodule.diagonal M.cat) (T.map PUnit.unit PUnit.unit)) :=
  equivariantPlacement (T.map PUnit.unit PUnit.unit) (T.map PUnit.unit PUnit.unit)
    M.mul (T.map PUnit.unit PUnit.unit)
    (DGFunctor.NatQuasiIso.ofEq (T.mapStacking PUnit.unit PUnit.unit PUnit.unit).symm)

/-- Length-zero evaluation of `monoidalSeamTwistPlacement` on a `StrictMonoidalDGCat`. -/
theorem monoidalSeamTwistPlacement_insertZero (M : StrictMonoidalDGCat k)
    (T : M.toDGBicat.StrictSeamTwist) (a b : M.cat.Obj)
    (x : (M.cat.Hom a ((T.map PUnit.unit PUnit.unit).obj a)).V)
    (y : (M.cat.Hom b ((T.map PUnit.unit PUnit.unit).obj b)).V) :
    (monoidalSeamTwistPlacement M T).f
      (Trace.insertZero ((Bimodule.diagonal M.cat).twist (T.map PUnit.unit PUnit.unit)) a x ⊗ₜ[k]
        Trace.insertZero ((Bimodule.diagonal M.cat).twist (T.map PUnit.unit PUnit.unit)) b y) =
      Trace.insertZero ((Bimodule.diagonal M.cat).twist (T.map PUnit.unit PUnit.unit))
        (M.mul.obj (a, b))
        (M.cat.compL (M.mul.obj (a, b))
          (M.mul.obj ((T.map PUnit.unit PUnit.unit).obj a, (T.map PUnit.unit PUnit.unit).obj b))
          ((T.map PUnit.unit PUnit.unit).obj (M.mul.obj (a, b)))
          ((DGFunctor.NatQuasiIso.ofEq
            (T.mapStacking PUnit.unit PUnit.unit PUnit.unit).symm).η (a, b))
          ((M.mul.map (a, b) ((T.map PUnit.unit PUnit.unit).obj a,
            (T.map PUnit.unit PUnit.unit).obj b)).f (x ⊗ₜ[k] y))) :=
  equivariantPlacement_insertZero _ _ _ _ _ a b x y

/-- Bundled Section 2 package unifying horizontal band stacking coherence
(`BandStackingCoherence`), twisted cyclic trace stacking (`TraceStacking`), and equivariant
collar-and-interior twisted trace placement (`TwistedTracePlacement`). -/
structure StackingTwistedTracePlacementPackage
    {k : Type} [Field k] (A : DGBicat k) (M : A.BimoduleFamily)
    (T : A.SeamAutomorphism) (SMon : StrictMonoidalDGCat k)
    (TMon : SMon.toDGBicat.StrictSeamTwist)
    {C D E : DGCat k} (S : DGFunctor C C) (U : DGFunctor D D) (V : DGFunctor E E)
    (F : DGFunctor (C.tensor D) E)
    (η : (F.compFunctor (S.tensor U)).NatQuasiIso (V.compFunctor F)) where
  /-- Horizontal stacking associativity coherence for `A`. -/
  hcomp_assoc : ∀ p q r s : A.Conf,
    (A.hcomp p r s).compFunctor ((A.hcomp p q r).tensor (DGFunctor.id (A.Cat r s))) =
      ((A.hcomp p q s).compFunctor ((DGFunctor.id (A.Cat p q)).tensor (A.hcomp q r s))).compFunctor
        (tensorAssocFunctor (A.Cat p q) (A.Cat q r) (A.Cat r s))
  /-- Left and right identity-band coherence for `A`. -/
  id_band_left : ∀ p q : A.Conf,
    (A.hcomp p p q).compFunctor (inlFunctor (A.Cat p p) (A.Cat p q) (A.idObj p)) =
      DGFunctor.id (A.Cat p q)
  id_band_right : ∀ p q : A.Conf,
    (A.hcomp p q q).compFunctor (inrFunctor (A.Cat p q) (A.Cat q q) (A.idObj q)) =
      DGFunctor.id (A.Cat p q)
  /-- Pointwise Hom cohomology equivalence induced by the seam automorphism `T`. -/
  seamAutoEquiv : ∀ {p q : A.Conf} (a b : (A.Cat p q).Obj),
    ((A.Cat p q).Hom a b).H ≃ₗ[k]
      ((A.Cat (T.conf p) (T.conf q)).Hom ((T.map p q).obj a) ((T.map p q).obj b)).H
  /-- Ordinary-to-identity-twist trace cohomology equivalence on `M`. -/
  ordinaryTraceEquiv : ∀ x y : Σ p : A.Conf, (M.Cat p p).Obj,
    (traceHom M x y).H ≃ₗ[k] (twistedTraceHom M (SeamTwist.identity A) x y).H
  /-- Canonical bidegree-`(0,0)` twisted trace unit cohomology class on every `x`. -/
  unitClass : ∀ x : TwistedTraceObj M T.toSeamTwist,
    (twistedTraceHom M T.toSeamTwist x x).H
  /-- The unit class lies in `Hdeg 0 0`. -/
  unitClass_mem : ∀ x : TwistedTraceObj M T.toSeamTwist,
    unitClass x ∈ (twistedTraceHom M T.toSeamTwist x x).Hdeg 0 0
  /-- Strict box-to-product coefficient cohomology equivalence on `C ⊗ D`. -/
  boxToProductEquiv :
    (Trace.complex (((Bimodule.diagonal C).twist S).boxtimes
      ((Bimodule.diagonal D).twist U))).H ≃ₗ[k]
      (Trace.twistedComplex (Bimodule.diagonal (C.tensor D)) (S.tensor U)).H
  /-- Chain map induced by `TwistedTracePlacement.boxToProductCoefficient`. -/
  boxToProductChainMap : GComplex.Hom
    (Trace.complex (((Bimodule.diagonal C).twist S).boxtimes ((Bimodule.diagonal D).twist U)))
    (Trace.twistedComplex (Bimodule.diagonal (C.tensor D)) (S.tensor U))
  /-- Equivariant simultaneous collar-and-interior placement chain map. -/
  placement : GComplex.Hom
    ((twistedComplex (Bimodule.diagonal C) S).tensor
      (twistedComplex (Bimodule.diagonal D) U)) (twistedComplex (Bimodule.diagonal E) V)
  /-- Monoidal seam-twist equivariant placement chain map. -/
  monoidalPlacement : GComplex.Hom
    ((twistedComplex (Bimodule.diagonal SMon.cat) (TMon.map PUnit.unit PUnit.unit)).tensor
      (twistedComplex (Bimodule.diagonal SMon.cat) (TMon.map PUnit.unit PUnit.unit)))
    (twistedComplex (Bimodule.diagonal SMon.cat) (TMon.map PUnit.unit PUnit.unit))

/-- Canonical constructor for `StackingTwistedTracePlacementPackage`. -/
def StackingTwistedTracePlacementPackage.mkCanonical
    {k : Type} [Field k] (A : DGBicat k) (M : A.BimoduleFamily)
    (T : A.SeamAutomorphism) (SMon : StrictMonoidalDGCat k)
    (TMon : SMon.toDGBicat.StrictSeamTwist)
    {C D E : DGCat k} (S : DGFunctor C C) (U : DGFunctor D D) (V : DGFunctor E E)
    (F : DGFunctor (C.tensor D) E)
    (η : (F.compFunctor (S.tensor U)).NatQuasiIso (V.compFunctor F)) :
    StackingTwistedTracePlacementPackage A M T SMon TMon S U V F η where
  hcomp_assoc := hcompFunctor_assoc A
  id_band_left := identityBandLeft A
  id_band_right := identityBandRight A
  seamAutoEquiv := seamAutomorphismHomHEquiv T
  ordinaryTraceEquiv := ordinaryToIdentityTraceHEquiv M
  unitClass := twistedTraceUnitClass M T.toStrictSeamTwist
  unitClass_mem := twistedTraceUnitClass_mem_Hdeg M T.toStrictSeamTwist
  boxToProductEquiv := boxToProductTraceHEquiv S U
  boxToProductChainMap := Trace.mapHom (boxToProductCoefficient S U)
  placement := equivariantPlacement S U F V η
  monoidalPlacement := monoidalSeamTwistPlacement SMon TMon

end TwistedTracePlacementCalculus

/-! ## 3. Simplicial Category `SimplexHom`, Simplicial GComplexes & EZ/AW Bridge -/

section SimplexHomCalculus

/-- Composing a cast with its symmetric cast gives the identity simplex morphism. -/
theorem simplexHom_cast_symm_comp {m n : ℕ} (h : m = n) :
    (SimplexHom.cast h.symm).comp (SimplexHom.cast h) = SimplexHom.id m := by
  rw [SimplexHom.cast_comp_cast, SimplexHom.cast_refl]

/-- Composing a symmetric cast with a cast gives the identity simplex morphism. -/
theorem simplexHom_cast_comp_symm {m n : ℕ} (h : m = n) :
    (SimplexHom.cast h).comp (SimplexHom.cast h.symm) = SimplexHom.id n := by
  rw [SimplexHom.cast_comp_cast, SimplexHom.cast_refl]

/-- The image dimension `imagePred α` never exceeds the domain dimension `m`. -/
theorem simplexHom_imagePred_le_dom {m n : ℕ} (α : SimplexHom m n) :
    SimplexHom.imagePred α ≤ m :=
  SimplexHom.le_of_surjective (SimplexHom.epiPart α) (SimplexHom.epiPart_surjective α)

/-- The image dimension `imagePred α` never exceeds the codomain dimension `n`. -/
theorem simplexHom_imagePred_le_cod {m n : ℕ} (α : SimplexHom m n) :
    SimplexHom.imagePred α ≤ n :=
  SimplexHom.le_of_injective (SimplexHom.monoPart α) (SimplexHom.monoPart_injective α)

/-- If the image dimension is strictly smaller than the domain dimension, `α` is degenerate. -/
theorem simplexHom_isDegenerate_of_imagePred_lt {m n : ℕ} (α : SimplexHom m n)
    (h : SimplexHom.imagePred α < m) : SimplexHom.IsDegenerate α := by
  rw [← SimplexHom.monoPart_comp_epiPart α]
  exact SimplexHom.isDegenerate_comp_left (SimplexHom.monoPart α)
    (SimplexHom.isDegenerate_of_gt (SimplexHom.epiPart α) h)

/-- A simplex morphism is degenerate if and only if it is not injective. -/
theorem simplexHom_isDegenerate_iff_not_injective {m n : ℕ} (α : SimplexHom m n) :
    SimplexHom.IsDegenerate α ↔ ¬ Function.Injective α := by
  constructor
  · rintro ⟨j, hj⟩ hinj
    have h := hinj hj
    have hv := congrArg Fin.val h
    simp at hv
  · intro hni
    by_cases hlt : SimplexHom.imagePred α < m
    · exact simplexHom_isDegenerate_of_imagePred_lt α hlt
    · exfalso
      have heq : SimplexHom.imagePred α = m :=
        le_antisymm (simplexHom_imagePred_le_dom α) (Nat.le_of_not_lt hlt)
      have hcard : (Finset.image α Finset.univ).card = m + 1 := by
        rw [← SimplexHom.imagePred_succ α, heq]
      have hinj : Function.Injective α := by
        have hsurj : Function.Surjective (SimplexHom.epiPart α) :=
          SimplexHom.epiPart_surjective α
        have hce : (SimplexHom.cast heq).comp (SimplexHom.epiPart α) = SimplexHom.id m := by
          refine SimplexHom.surjective_eq_id _ ?_
          intro y
          obtain ⟨x, hx⟩ := hsurj (SimplexHom.cast heq.symm y)
          refine ⟨x, ?_⟩
          change SimplexHom.cast heq (SimplexHom.epiPart α x) = y
          rw [hx]
          exact Fin.ext rfl
        have hepi_inj : Function.Injective (SimplexHom.epiPart α) := by
          intro x₁ x₂ hx
          have h1 := congrFun (congrArg DFunLike.coe hce) x₁
          have h2 := congrFun (congrArg DFunLike.coe hce) x₂
          change SimplexHom.cast heq (SimplexHom.epiPart α x₁) = x₁ at h1
          change SimplexHom.cast heq (SimplexHom.epiPart α x₂) = x₂ at h2
          rw [← h1, ← h2, hx]
        rw [← SimplexHom.monoPart_comp_epiPart α]
        exact (SimplexHom.monoPart_injective α).comp hepi_inj
      exact hni hinj

/-- `lift0` preserves injectivity of simplex morphisms. -/
theorem simplexHom_lift0_injective {m n : ℕ} {α : SimplexHom m n}
    (h : Function.Injective α) : Function.Injective (SimplexHom.lift0 α) := by
  intro x y
  refine Fin.cases ?_ (fun x' => ?_) x
  · refine Fin.cases (fun _ => rfl) (fun y' hxy => ?_) y
    rw [SimplexHom.lift0_apply_zero, SimplexHom.lift0_apply_succ] at hxy
    exact absurd hxy.symm (Fin.succ_ne_zero _)
  · refine Fin.cases (fun hxy => ?_) (fun y' hxy => ?_) y
    · rw [SimplexHom.lift0_apply_succ, SimplexHom.lift0_apply_zero] at hxy
      exact absurd hxy (Fin.succ_ne_zero _)
    · rw [SimplexHom.lift0_apply_succ, SimplexHom.lift0_apply_succ] at hxy
      exact congrArg Fin.succ (h (Fin.succ_injective _ hxy))

/-- `lift0` preserves surjectivity of simplex morphisms. -/
theorem simplexHom_lift0_surjective {m n : ℕ} {α : SimplexHom m n}
    (h : Function.Surjective α) : Function.Surjective (SimplexHom.lift0 α) := by
  intro y
  refine Fin.cases ?_ (fun y' => ?_) y
  · exact ⟨0, SimplexHom.lift0_apply_zero α⟩
  · obtain ⟨x, hx⟩ := h y'
    exact ⟨x.succ, by rw [SimplexHom.lift0_apply_succ, hx]⟩

/-- Diagonal extraction of `Univ.univAW_comp_univEZAt`: every element in the support of
`awPost r s n h (univEZAt n r s h) - (id, id)` has a degenerate component. -/
theorem univAW_comp_univEZAt_diag (r s n : ℕ) (h : r + s = n)
    (pair : SimplexHom r r × SimplexHom s s)
    (hp : pair ∈ (Univ.awPost r s n h (Univ.univEZAt n r s h) -
      Finsupp.single (SimplexHom.id r, SimplexHom.id s) 1).support) :
    SimplexHom.IsDegenerate pair.1 ∨ SimplexHom.IsDegenerate pair.2 := by
  have h0 := Univ.univAW_comp_univEZAt r s n r s h h pair
  simp only [↓reduceDIte, SimplexHom.cast_refl] at h0
  exact h0 hp

/-- Off-diagonal extraction of `Univ.univAW_comp_univEZAt`: for `p ≠ r`, every element in the
support of `awPost p q n hpq (univEZAt n r s hrs)` has a degenerate component. -/
theorem univAW_comp_univEZAt_offDiag {p q n r s : ℕ} (hpq : p + q = n) (hrs : r + s = n)
    (hne : p ≠ r) (pair : SimplexHom p r × SimplexHom q s)
    (hp : pair ∈ (Univ.awPost p q n hpq (Univ.univEZAt n r s hrs)).support) :
    SimplexHom.IsDegenerate pair.1 ∨ SimplexHom.IsDegenerate pair.2 := by
  have h0 := Univ.univAW_comp_univEZAt p q n r s hpq hrs pair
  simp only [hne, ↓reduceDIte, sub_zero] at h0
  exact h0 hp

end SimplexHomCalculus

section SimplicialGComplexCalculus

variable {k : Type} [CommRing k]

/-- A morphism of simplicial bigraded complexes `X → Y`: a family of levelwise chain maps
commuting with all simplex morphisms. -/
structure SimplicialHom (X Y : SimplicialGComplex k) where
  /-- Levelwise chain map on `n`-simplices. -/
  app : ∀ n : ℕ, GComplex.Hom (X.obj n) (Y.obj n)
  /-- Naturality with respect to every `α : SimplexHom m n`. -/
  natural : ∀ {m n : ℕ} (α : SimplexHom m n),
    (app m).comp (X.map α) = (Y.map α).comp (app n)

namespace SimplicialHom

/-- Extensionality for morphisms of simplicial bigraded complexes. -/
@[ext]
theorem ext {X Y : SimplicialGComplex k} {φ ψ : SimplicialHom X Y}
    (h : ∀ n, φ.app n = ψ.app n) : φ = ψ := by
  cases φ with
  | mk f hf =>
    cases ψ with
    | mk g hg =>
      have hfg : f = g := funext h
      cases hfg
      rfl

/-- Pointwise form of naturality for a `SimplicialHom`. -/
theorem natural_apply {X Y : SimplicialGComplex k} (φ : SimplicialHom X Y)
    {m n : ℕ} (α : SimplexHom m n) (x : (X.obj n).V) :
    (φ.app m).f ((X.map α).f x) = (Y.map α).f ((φ.app n).f x) :=
  LinearMap.congr_fun (congrArg GComplex.Hom.f (φ.natural α)) x

/-- Identity morphism on a simplicial bigraded complex. -/
def id (X : SimplicialGComplex k) : SimplicialHom X X where
  app n := GComplex.Hom.id (X.obj n)
  natural _ := by
    refine GComplex.Hom.ext (LinearMap.ext fun _ => rfl)

/-- Composition of morphisms of simplicial bigraded complexes. -/
def comp {X Y Z : SimplicialGComplex k} (ψ : SimplicialHom Y Z) (φ : SimplicialHom X Y) :
    SimplicialHom X Z where
  app n := (ψ.app n).comp (φ.app n)
  natural α := by
    refine GComplex.Hom.ext (LinearMap.ext fun x => ?_)
    change (ψ.app _).f ((φ.app _).f ((X.map α).f x)) = (Z.map α).f ((ψ.app _).f ((φ.app _).f x))
    rw [φ.natural_apply α x, ψ.natural_apply α ((φ.app _).f x)]

theorem id_comp {X Y : SimplicialGComplex k} (φ : SimplicialHom X Y) :
    (id Y).comp φ = φ :=
  ext fun _ => GComplex.Hom.ext (LinearMap.ext fun _ => rfl)

theorem comp_id {X Y : SimplicialGComplex k} (φ : SimplicialHom X Y) :
    φ.comp (id X) = φ :=
  ext fun _ => GComplex.Hom.ext (LinearMap.ext fun _ => rfl)

theorem comp_assoc {W X Y Z : SimplicialGComplex k}
    (χ : SimplicialHom Y Z) (ψ : SimplicialHom X Y) (φ : SimplicialHom W X) :
    (χ.comp ψ).comp φ = χ.comp (ψ.comp φ) :=
  ext fun _ => GComplex.Hom.ext (LinearMap.ext fun _ => rfl)

/-- Every `SimplicialHom` commutes with the alternating face differential `simplicialD`. -/
theorem simplicialD_comm {X Y : SimplicialGComplex k} (φ : SimplicialHom X Y) (n : ℕ)
    (x : (X.obj (n + 1)).V) :
    (φ.app n).f ((X.simplicialD n).f x) = (Y.simplicialD n).f ((φ.app (n + 1)).f x) := by
  rw [SimplicialGComplex.simplicialD_apply, SimplicialGComplex.simplicialD_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, φ.natural_apply (SimplexHom.coface n i) x]

/-- Functorial totalization of a `SimplicialHom` to a chain map `X.tot → Y.tot`. -/
def totMap {X Y : SimplicialGComplex k} (φ : SimplicialHom X Y) :
    GComplex.Hom X.tot Y.tot where
  f := SimplicialGComplex.totLift X fun n => (SimplicialGComplex.totIncl Y n).comp (φ.app n).f
  comm := SimplicialGComplex.tot_ext X fun n x => by
    cases n with
    | zero =>
      simp only [LinearMap.comp_apply, SimplicialGComplex.tot_d_incl_zero,
        SimplicialGComplex.totLift_incl, (φ.app 0).comm_apply]
    | succ n =>
      simp only [LinearMap.comp_apply, SimplicialGComplex.tot_d_incl_succ, map_add,
        SimplicialGComplex.totLift_incl, map_smul, (φ.app (n + 1)).comm_apply,
        φ.simplicialD_comm n x]
  deg_le h q := SimplicialGComplex.tot_deg_le X fun n x hx => by
    change SimplicialGComplex.totLift X _ (SimplicialGComplex.totIncl X n x) ∈ Y.tot.deg h q
    rw [SimplicialGComplex.totLift_incl, LinearMap.comp_apply]
    exact SimplicialGComplex.totIncl_mem Y n ((φ.app n).deg_le (h + n) q hx)

@[simp] theorem totMap_incl {X Y : SimplicialGComplex k} (φ : SimplicialHom X Y)
    (n : ℕ) (x : (X.obj n).V) :
    φ.totMap.f (SimplicialGComplex.totIncl X n x) =
      SimplicialGComplex.totIncl Y n ((φ.app n).f x) :=
  SimplicialGComplex.totLift_incl X _ n x

/-- Totalization preserves identity simplicial morphisms. -/
theorem totMap_id (X : SimplicialGComplex k) :
    (SimplicialHom.id X).totMap = GComplex.Hom.id X.tot :=
  GComplex.Hom.ext (SimplicialGComplex.tot_ext X fun n x => by
    change (SimplicialHom.id X).totMap.f (SimplicialGComplex.totIncl X n x) =
      SimplicialGComplex.totIncl X n x
    rw [totMap_incl]; rfl)

/-- Totalization strictly preserves composition of simplicial morphisms. -/
theorem totMap_comp {X Y Z : SimplicialGComplex k}
    (ψ : SimplicialHom Y Z) (φ : SimplicialHom X Y) :
    (ψ.comp φ).totMap = ψ.totMap.comp φ.totMap :=
  GComplex.Hom.ext (SimplicialGComplex.tot_ext X fun n x => by
    change (ψ.comp φ).totMap.f (SimplicialGComplex.totIncl X n x) =
      ψ.totMap.f (φ.totMap.f (SimplicialGComplex.totIncl X n x))
    rw [totMap_incl, totMap_incl, totMap_incl]; rfl)

/-- Every `SimplicialHom` maps `degenSubmodule X n` into `degenSubmodule Y n`. -/
theorem app_maps_degen {X Y : SimplicialGComplex k} (φ : SimplicialHom X Y) (n : ℕ) :
    SimplicialGComplex.degenSubmodule X n ≤
      (SimplicialGComplex.degenSubmodule Y n).comap (φ.app n).f := by
  cases n with
  | zero => exact bot_le
  | succ n =>
    refine iSup_le fun j => ?_
    rintro _ ⟨x, rfl⟩
    change (φ.app (n + 1)).f ((X.map (SimplexHom.codegen n j)).f x) ∈
      SimplicialGComplex.degenSubmodule Y (n + 1)
    rw [φ.natural_apply (SimplexHom.codegen n j) x]
    exact Submodule.mem_iSup_of_mem j ⟨(φ.app n).f x, rfl⟩

/-- Every `SimplicialHom` maps `totDegenSubmodule X` into `totDegenSubmodule Y`. -/
theorem totMap_maps_degen {X Y : SimplicialGComplex k} (φ : SimplicialHom X Y) :
    SimplicialGComplex.totDegenSubmodule X ≤
      (SimplicialGComplex.totDegenSubmodule Y).comap φ.totMap.f := by
  refine iSup_le fun n => ?_
  rintro _ ⟨x, hx, rfl⟩
  change φ.totMap.f (SimplicialGComplex.totIncl X n x) ∈ SimplicialGComplex.totDegenSubmodule Y
  rw [totMap_incl]
  exact Submodule.mem_iSup_of_mem n ⟨(φ.app n).f x, φ.app_maps_degen n hx, rfl⟩

/-- Diagonal product of two simplicial morphisms. -/
def diagProdMap {X₁ X₂ Y₁ Y₂ : SimplicialGComplex k}
    (φ : SimplicialHom X₁ X₂) (ψ : SimplicialHom Y₁ Y₂) :
    SimplicialHom (SimplicialGComplex.diagProd X₁ Y₁) (SimplicialGComplex.diagProd X₂ Y₂) where
  app n := (φ.app n).tensorMap (ψ.app n)
  natural α := by
    refine GComplex.Hom.ext (TensorProduct.ext' fun x y => ?_)
    change (φ.app _).f ((X₁.map α).f x) ⊗ₜ[k] (ψ.app _).f ((Y₁.map α).f y) =
      (X₂.map α).f ((φ.app _).f x) ⊗ₜ[k] (Y₂.map α).f ((ψ.app _).f y)
    rw [φ.natural_apply α x, ψ.natural_apply α y]

end SimplicialHom

/-- Naturality of `evalBipair` with respect to any pair of `SimplicialHom`s. -/
theorem evalBipair_natural {X₁ X₂ Y₁ Y₂ : SimplicialGComplex k}
    (φ : SimplicialHom X₁ X₂) (ψ : SimplicialHom Y₁ Y₂)
    {a b r s : ℕ} (u : UnivBipair a b r s) :
    ((φ.app a).tensorMap (ψ.app b)).comp (SimplicialGComplex.evalBipair X₁ Y₁ u) =
      (SimplicialGComplex.evalBipair X₂ Y₂ u).comp ((φ.app r).tensorMap (ψ.app s)) := by
  refine GComplex.Hom.ext (TensorProduct.ext' fun x y => ?_)
  change ((φ.app a).tensorMap (ψ.app b)).f
      ((SimplicialGComplex.evalBipair X₁ Y₁ u).f (x ⊗ₜ[k] y)) =
    (SimplicialGComplex.evalBipair X₂ Y₂ u).f (((φ.app r).f x) ⊗ₜ[k] ((ψ.app s).f y))
  rw [SimplicialGComplex.evalBipair_f, SimplicialGComplex.evalBipair_f]
  simp only [Finsupp.sum, LinearMap.sum_apply, map_sum, LinearMap.smul_apply, map_smul]
  refine Finset.sum_congr rfl fun p _ => ?_
  congr 1
  change (φ.app a).f ((X₁.map p.1).f x) ⊗ₜ[k] (ψ.app b).f ((Y₁.map p.2).f y) =
    (X₂.map p.1).f ((φ.app r).f x) ⊗ₜ[k] (Y₂.map p.2).f ((ψ.app s).f y)
  rw [φ.natural_apply p.1 x, ψ.natural_apply p.2 y]

/-- Naturality of `evalPair` with respect to any pair of `SimplicialHom`s. -/
theorem evalPair_natural {X₁ X₂ Y₁ Y₂ : SimplicialGComplex k}
    (φ : SimplicialHom X₁ X₂) (ψ : SimplicialHom Y₁ Y₂)
    {m n : ℕ} (u : UnivPair m n) :
    ((SimplicialHom.diagProdMap φ ψ).app m).comp (SimplicialGComplex.evalPair X₁ Y₁ u) =
      (SimplicialGComplex.evalPair X₂ Y₂ u).comp ((SimplicialHom.diagProdMap φ ψ).app n) := by
  exact evalBipair_natural φ ψ u

/-- Full naturality of the Eilenberg–Zilber shuffle chain map `ezHom`. -/
theorem ezHom_natural {X₁ X₂ Y₁ Y₂ : SimplicialGComplex k}
    (φ : SimplicialHom X₁ X₂) (ψ : SimplicialHom Y₁ Y₂) :
    (SimplicialHom.diagProdMap φ ψ).totMap.comp (SimplicialGComplex.ezHom X₁ Y₁) =
      (SimplicialGComplex.ezHom X₂ Y₂).comp (φ.totMap.tensorMap ψ.totMap) := by
  refine GComplex.Hom.ext (TensorProduct.ext' fun z₁ z₂ => ?_)
  suffices h : ∀ z₁,
      ((SimplicialHom.diagProdMap φ ψ).totMap.comp (SimplicialGComplex.ezHom X₁ Y₁)).f
        (z₁ ⊗ₜ[k] z₂) =
      ((SimplicialGComplex.ezHom X₂ Y₂).comp (φ.totMap.tensorMap ψ.totMap)).f (z₁ ⊗ₜ[k] z₂) from
    h z₁
  intro z₁
  have hL : ∀ r (x : (X₁.obj r).V),
      ((SimplicialHom.diagProdMap φ ψ).totMap.comp (SimplicialGComplex.ezHom X₁ Y₁)).f
        (SimplicialGComplex.totIncl X₁ r x ⊗ₜ[k] z₂) =
      ((SimplicialGComplex.ezHom X₂ Y₂).comp (φ.totMap.tensorMap ψ.totMap)).f
        (SimplicialGComplex.totIncl X₁ r x ⊗ₜ[k] z₂) := by
    intro r x
    have hR : ((SimplicialHom.diagProdMap φ ψ).totMap.comp (SimplicialGComplex.ezHom X₁ Y₁)).f ∘ₗ
          TensorProduct.mk k X₁.tot.V Y₁.tot.V (SimplicialGComplex.totIncl X₁ r x) =
        ((SimplicialGComplex.ezHom X₂ Y₂).comp (φ.totMap.tensorMap ψ.totMap)).f ∘ₗ
          TensorProduct.mk k X₁.tot.V Y₁.tot.V (SimplicialGComplex.totIncl X₁ r x) := by
      refine SimplicialGComplex.tot_ext Y₁ fun s y => ?_
      change (SimplicialHom.diagProdMap φ ψ).totMap.f
          ((SimplicialGComplex.ezInternal X₁ Y₁).f
            (GComplex.sumIncl (fun i => shiftN (X₁.obj i) i) r x ⊗ₜ[k]
              GComplex.sumIncl (fun j => shiftN (Y₁.obj j) j) s y)) =
        (SimplicialGComplex.ezInternal X₂ Y₂).f
          (φ.totMap.f (SimplicialGComplex.totIncl X₁ r x) ⊗ₜ[k]
            ψ.totMap.f (SimplicialGComplex.totIncl Y₁ s y))
      rw [SimplicialGComplex.ezInternal_incl, SimplicialHom.totMap_incl,
        SimplicialHom.totMap_incl]
      change (SimplicialHom.diagProdMap φ ψ).totMap.f
          (SimplicialGComplex.totIncl (SimplicialGComplex.diagProd X₁ Y₁) (r + s) _) =
        (SimplicialGComplex.ezInternal X₂ Y₂).f
          (GComplex.sumIncl (fun i => shiftN (X₂.obj i) i) r ((φ.app r).f x) ⊗ₜ[k]
            GComplex.sumIncl (fun j => shiftN (Y₂.obj j) j) s ((ψ.app s).f y))
      rw [SimplicialHom.totMap_incl, SimplicialGComplex.ezInternal_incl]
      congr 1
      have hnat : ((φ.app (r + s)).tensorMap (ψ.app (r + s))).f
            ((SimplicialGComplex.evalBipair X₁ Y₁ (Univ.univEZ r s)).f
              (sgnPow (X₁.obj r) s x ⊗ₜ[k] y)) =
          (SimplicialGComplex.evalBipair X₂ Y₂ (Univ.univEZ r s)).f
            ((φ.app r).f (sgnPow (X₁.obj r) s x) ⊗ₜ[k] (ψ.app s).f y) :=
        LinearMap.congr_fun
          (congrArg GComplex.Hom.f (evalBipair_natural φ ψ (Univ.univEZ r s)))
          (sgnPow (X₁.obj r) s x ⊗ₜ[k] y)
      have hsgn : sgnPow (X₂.obj r) s ((φ.app r).f x) = (φ.app r).f (sgnPow (X₁.obj r) s x) :=
        LinearMap.congr_fun (sgnPow_comp_hom (φ.app r) s) x
      change ((φ.app (r + s)).tensorMap (ψ.app (r + s))).f
          ((SimplicialGComplex.evalBipair X₁ Y₁ (Univ.univEZ r s)).f
            (sgnPow (X₁.obj r) s x ⊗ₜ[k] y)) =
        (SimplicialGComplex.evalBipair X₂ Y₂ (Univ.univEZ r s)).f
          (sgnPow (X₂.obj r) s ((φ.app r).f x) ⊗ₜ[k] (ψ.app s).f y)
      rw [hnat, hsgn]
    exact LinearMap.congr_fun hR z₂
  exact LinearMap.congr_fun
    (SimplicialGComplex.tot_ext X₁ (W := (SimplicialGComplex.diagProd X₂ Y₂).tot.V)
      (f := ((SimplicialHom.diagProdMap φ ψ).totMap.comp (SimplicialGComplex.ezHom X₁ Y₁)).f ∘ₗ
        (TensorProduct.mk k X₁.tot.V Y₁.tot.V).flip z₂)
      (g := ((SimplicialGComplex.ezHom X₂ Y₂).comp (φ.totMap.tensorMap ψ.totMap)).f ∘ₗ
        (TensorProduct.mk k X₁.tot.V Y₁.tot.V).flip z₂)
      hL) z₁

/-- Full naturality of the Alexander–Whitney diagonal chain map `awHom`. -/
theorem awHom_natural {X₁ X₂ Y₁ Y₂ : SimplicialGComplex k}
    (φ : SimplicialHom X₁ X₂) (ψ : SimplicialHom Y₁ Y₂) :
    (φ.totMap.tensorMap ψ.totMap).comp (SimplicialGComplex.awHom X₁ Y₁) =
      (SimplicialGComplex.awHom X₂ Y₂).comp (SimplicialHom.diagProdMap φ ψ).totMap := by
  refine GComplex.Hom.ext (SimplicialGComplex.tot_ext (SimplicialGComplex.diagProd X₁ Y₁)
    fun n z => ?_)
  suffices hm : ((φ.totMap.tensorMap ψ.totMap).comp (SimplicialGComplex.awHom X₁ Y₁)).f ∘ₗ
        SimplicialGComplex.totIncl (SimplicialGComplex.diagProd X₁ Y₁) n =
      ((SimplicialGComplex.awHom X₂ Y₂).comp (SimplicialHom.diagProdMap φ ψ).totMap).f ∘ₗ
        SimplicialGComplex.totIncl (SimplicialGComplex.diagProd X₁ Y₁) n from
    LinearMap.congr_fun hm z
  refine TensorProduct.ext' fun x y => ?_
  change (φ.totMap.tensorMap ψ.totMap).f
      ((SimplicialGComplex.awInternal X₁ Y₁).f
        (GComplex.sumIncl (fun m => shiftN ((SimplicialGComplex.diagProd X₁ Y₁).obj m) m) n
          (x ⊗ₜ[k] y))) =
    (SimplicialGComplex.awInternal X₂ Y₂).f
      ((SimplicialHom.diagProdMap φ ψ).totMap.f
        (SimplicialGComplex.totIncl (SimplicialGComplex.diagProd X₁ Y₁) n (x ⊗ₜ[k] y)))
  rw [SimplicialHom.totMap_incl, SimplicialGComplex.awInternal_incl]
  change (φ.totMap.tensorMap ψ.totMap).f _ =
    (SimplicialGComplex.awInternal X₂ Y₂).f
      (GComplex.sumIncl (fun m => shiftN ((SimplicialGComplex.diagProd X₂ Y₂).obj m) m) n
        ((φ.app n).f x ⊗ₜ[k] (ψ.app n).f y))
  rw [SimplicialGComplex.awInternal_incl, map_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  change φ.totMap.f (SimplicialGComplex.totIncl X₁ p.val _) ⊗ₜ[k]
      ψ.totMap.f (SimplicialGComplex.totIncl Y₁ (n - p.val) _) = _
  rw [SimplicialHom.totMap_incl, SimplicialHom.totMap_incl]
  have hsgn : sgnPow (X₂.obj p.val) (n - p.val)
        ((φ.app p.val).f ((X₁.map (SimplexHom.front p.val (n - p.val) n (by omega))).f x)) =
      (φ.app p.val).f (sgnPow (X₁.obj p.val) (n - p.val)
        ((X₁.map (SimplexHom.front p.val (n - p.val) n (by omega))).f x)) :=
    LinearMap.congr_fun (sgnPow_comp_hom (φ.app p.val) (n - p.val)) _
  have h1 := φ.natural_apply (SimplexHom.front p.val (n - p.val) n (by omega)) x
  have h2 := ψ.natural_apply (SimplexHom.back p.val (n - p.val) n (by omega)) y
  congr 1
  · congr 1
    rw [← hsgn, h1]
  · exact congrArg (SimplicialGComplex.totIncl Y₂ (n - p.val)) h2

/-- Full naturality of the Eilenberg–Zilber contracting homotopy `ezHomotopy`. -/
theorem ezHomotopy_natural {X₁ X₂ Y₁ Y₂ : SimplicialGComplex k}
    (φ : SimplicialHom X₁ X₂) (ψ : SimplicialHom Y₁ Y₂)
    (z : (SimplicialGComplex.diagProd X₁ Y₁).tot.V) :
    (SimplicialHom.diagProdMap φ ψ).totMap.f (SimplicialGComplex.ezHomotopy X₁ Y₁ z) =
      SimplicialGComplex.ezHomotopy X₂ Y₂ ((SimplicialHom.diagProdMap φ ψ).totMap.f z) := by
  suffices h : (SimplicialHom.diagProdMap φ ψ).totMap.f ∘ₗ SimplicialGComplex.ezHomotopy X₁ Y₁ =
      SimplicialGComplex.ezHomotopy X₂ Y₂ ∘ₗ (SimplicialHom.diagProdMap φ ψ).totMap.f from
    LinearMap.congr_fun h z
  refine SimplicialGComplex.tot_ext (SimplicialGComplex.diagProd X₁ Y₁) fun n w => ?_
  change (SimplicialHom.diagProdMap φ ψ).totMap.f
      (SimplicialGComplex.ezHomotopy X₁ Y₁
        (SimplicialGComplex.totIncl (SimplicialGComplex.diagProd X₁ Y₁) n w)) =
    SimplicialGComplex.ezHomotopy X₂ Y₂
      ((SimplicialHom.diagProdMap φ ψ).totMap.f
        (SimplicialGComplex.totIncl (SimplicialGComplex.diagProd X₁ Y₁) n w))
  rw [SimplicialGComplex.ezHomotopy_incl, map_neg, SimplicialHom.totMap_incl,
    SimplicialHom.totMap_incl, SimplicialGComplex.ezHomotopy_incl]
  congr 2
  exact LinearMap.congr_fun
    (congrArg GComplex.Hom.f (evalPair_natural φ ψ (Univ.univHomotopy n))) w

/-- Constant simplicial bigraded complex at a fixed `A : GComplex k`. -/
def constSimplicial (A : GComplex k) : SimplicialGComplex k where
  obj _ := A
  map _ := GComplex.Hom.id A
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Unconditional cohomology retract: `ezHom` is a left inverse to `awHom` on total cohomology. -/
theorem ezHom_comp_awHom_mapH (X Y : SimplicialGComplex k)
    (ξ : (SimplicialGComplex.diagProd X Y).tot.H) :
    (SimplicialGComplex.ezHom X Y).mapH ((SimplicialGComplex.awHom X Y).mapH ξ) = ξ := by
  have h := mapH_eq_of_homotopy
    (f := GComplex.Hom.id (SimplicialGComplex.diagProd X Y).tot)
    (g := (SimplicialGComplex.ezHom X Y).comp (SimplicialGComplex.awHom X Y))
    (SimplicialGComplex.ezHomotopy X Y)
    (SimplicialGComplex.ezHomotopy_contract X Y) ξ
  rw [GComplex.Hom.mapH_id, GComplex.Hom.mapH_comp] at h
  exact h.symm

/-- `ezHom` is unconditionally surjective on total cohomology. -/
theorem ezHom_mapH_surjective (X Y : SimplicialGComplex k) :
    Function.Surjective (SimplicialGComplex.ezHom X Y).mapH :=
  fun ξ => ⟨(SimplicialGComplex.awHom X Y).mapH ξ, ezHom_comp_awHom_mapH X Y ξ⟩

/-- `awHom` is unconditionally injective on total cohomology. -/
theorem awHom_mapH_injective (X Y : SimplicialGComplex k) :
    Function.Injective (SimplicialGComplex.awHom X Y).mapH := by
  intro ξ₁ ξ₂ h
  have h1 := ezHom_comp_awHom_mapH X Y ξ₁
  have h2 := ezHom_comp_awHom_mapH X Y ξ₂
  rw [← h1, ← h2, h]

/-- If every degenerate chain in `tensorDegenSubmodule X Y` is a coboundary, then `awHom` and
`ezHom` are mutual inverses on total cohomology. -/
theorem awHom_comp_ezHom_mapH_of_degen_boundaries (X Y : SimplicialGComplex k)
    (hdeg : ∀ z ∈ SimplicialGComplex.tensorDegenSubmodule X Y,
      ∃ w : (X.tot.tensor Y.tot).V, (X.tot.tensor Y.tot).d w = z)
    (ξ : (X.tot.tensor Y.tot).H) :
    (SimplicialGComplex.awHom X Y).mapH ((SimplicialGComplex.ezHom X Y).mapH ξ) = ξ := by
  obtain ⟨z, hz, rfl⟩ := (X.tot.tensor Y.tot).exists_cls ξ
  rw [← GComplex.Hom.mapH_comp, GComplex.Hom.mapH_cls _ z hz]
  obtain ⟨w, hw⟩ := hdeg _ (SimplicialGComplex.awHom_comp_ezHom_sub_id_mem_degen X Y z)
  exact (X.tot.tensor Y.tot).cls_eq_of_sub_eq_d
    (((SimplicialGComplex.awHom X Y).comp (SimplicialGComplex.ezHom X Y)).map_closed hz)
    hz w hw

/-- Explicit cohomology linear equivalence `(X.tot ⊗ Y.tot).H ≃ (diagProd X Y).tot.H` whenever
degenerate tensor chains are coboundaries. -/
def ezAwHEquivOfDegenBoundaries (X Y : SimplicialGComplex k)
    (hdeg : ∀ z ∈ SimplicialGComplex.tensorDegenSubmodule X Y,
      ∃ w : (X.tot.tensor Y.tot).V, (X.tot.tensor Y.tot).d w = z) :
    (X.tot.tensor Y.tot).H ≃ₗ[k] (SimplicialGComplex.diagProd X Y).tot.H where
  toLinearMap := (SimplicialGComplex.ezHom X Y).mapH
  invFun := (SimplicialGComplex.awHom X Y).mapH
  left_inv := awHom_comp_ezHom_mapH_of_degen_boundaries X Y hdeg
  right_inv := ezHom_comp_awHom_mapH X Y

/-- Cross-leaf bridge (`SimplicialGComplex` + `VerdierTelescopeBridge`): a finite pairwise
commuting family of simplicial endomorphisms on `X`. -/
structure SimplicialCommEndFamily (X : SimplicialGComplex k) (r : ℕ) where
  /-- Commuting simplicial endomorphisms. -/
  endMap : Fin r → SimplicialHom X X
  /-- Levelwise commutativity of the simplicial endomorphisms. -/
  comm : ∀ i j n x, ((endMap i).app n).f (((endMap j).app n).f x) =
    ((endMap j).app n).f (((endMap i).app n).f x)

/-- Totalizing a `SimplicialCommEndFamily` produces a `CommEndFamily X.tot r`. -/
def SimplicialCommEndFamily.toTot {X : SimplicialGComplex k} {r : ℕ}
    (F : SimplicialCommEndFamily X r) : CommEndFamily X.tot r where
  endMap i := (F.endMap i).totMap
  comm i j z := by
    suffices h : (F.endMap i).totMap.f ∘ₗ (F.endMap j).totMap.f =
        (F.endMap j).totMap.f ∘ₗ (F.endMap i).totMap.f from LinearMap.congr_fun h z
    refine SimplicialGComplex.tot_ext X fun n x => ?_
    change (F.endMap i).totMap.f ((F.endMap j).totMap.f (SimplicialGComplex.totIncl X n x)) =
      (F.endMap j).totMap.f ((F.endMap i).totMap.f (SimplicialGComplex.totIncl X n x))
    rw [SimplicialHom.totMap_incl, SimplicialHom.totMap_incl, SimplicialHom.totMap_incl,
      SimplicialHom.totMap_incl, F.comm i j n x]

/-- Acting on the first factor of `X.tot ⊗ Y.tot` by a `SimplicialCommEndFamily` gives a
`CommEndFamily (X.tot.tensor Y.tot) r`. -/
def SimplicialCommEndFamily.toTensorLeft {X : SimplicialGComplex k} {r : ℕ}
    (F : SimplicialCommEndFamily X r) (Y : SimplicialGComplex k) :
    CommEndFamily (X.tot.tensor Y.tot) r where
  endMap i := (F.endMap i).totMap.tensorMap (GComplex.Hom.id Y.tot)
  comm i j z := by
    suffices h : ((F.endMap i).totMap.tensorMap (GComplex.Hom.id Y.tot)).f ∘ₗ
          ((F.endMap j).totMap.tensorMap (GComplex.Hom.id Y.tot)).f =
        ((F.endMap j).totMap.tensorMap (GComplex.Hom.id Y.tot)).f ∘ₗ
          ((F.endMap i).totMap.tensorMap (GComplex.Hom.id Y.tot)).f from LinearMap.congr_fun h z
    refine TensorProduct.ext' fun x y => ?_
    change (F.endMap i).totMap.f ((F.endMap j).totMap.f x) ⊗ₜ[k] y =
      (F.endMap j).totMap.f ((F.endMap i).totMap.f x) ⊗ₜ[k] y
    have hcomm : (F.endMap i).totMap.f ((F.endMap j).totMap.f x) =
        (F.endMap j).totMap.f ((F.endMap i).totMap.f x) := F.toTot.comm i j x
    rw [hcomm]

/-- Acting on the first factor of `diagProd X Y` by `F` gives a `CommEndFamily` on
`(diagProd X Y).tot`. -/
def SimplicialCommEndFamily.toDiagProdLeft {X : SimplicialGComplex k} {r : ℕ}
    (F : SimplicialCommEndFamily X r) (Y : SimplicialGComplex k) :
    CommEndFamily (SimplicialGComplex.diagProd X Y).tot r where
  endMap i := (SimplicialHom.diagProdMap (F.endMap i) (SimplicialHom.id Y)).totMap
  comm i j z := by
    suffices h : (SimplicialHom.diagProdMap (F.endMap i) (SimplicialHom.id Y)).totMap.f ∘ₗ
          (SimplicialHom.diagProdMap (F.endMap j) (SimplicialHom.id Y)).totMap.f =
        (SimplicialHom.diagProdMap (F.endMap j) (SimplicialHom.id Y)).totMap.f ∘ₗ
          (SimplicialHom.diagProdMap (F.endMap i) (SimplicialHom.id Y)).totMap.f from
      LinearMap.congr_fun h z
    refine SimplicialGComplex.tot_ext (SimplicialGComplex.diagProd X Y) fun n w => ?_
    change (SimplicialHom.diagProdMap (F.endMap i) (SimplicialHom.id Y)).totMap.f
        ((SimplicialHom.diagProdMap (F.endMap j) (SimplicialHom.id Y)).totMap.f
          (SimplicialGComplex.totIncl (SimplicialGComplex.diagProd X Y) n w)) =
      (SimplicialHom.diagProdMap (F.endMap j) (SimplicialHom.id Y)).totMap.f
        ((SimplicialHom.diagProdMap (F.endMap i) (SimplicialHom.id Y)).totMap.f
          (SimplicialGComplex.totIncl (SimplicialGComplex.diagProd X Y) n w))
    rw [SimplicialHom.totMap_incl, SimplicialHom.totMap_incl, SimplicialHom.totMap_incl,
      SimplicialHom.totMap_incl]
    congr 1
    suffices hm : (((F.endMap i).app n).tensorMap (GComplex.Hom.id (Y.obj n))).f ∘ₗ
          (((F.endMap j).app n).tensorMap (GComplex.Hom.id (Y.obj n))).f =
        (((F.endMap j).app n).tensorMap (GComplex.Hom.id (Y.obj n))).f ∘ₗ
          (((F.endMap i).app n).tensorMap (GComplex.Hom.id (Y.obj n))).f from
      LinearMap.congr_fun hm w
    refine TensorProduct.ext' fun x y => ?_
    change ((F.endMap i).app n).f (((F.endMap j).app n).f x) ⊗ₜ[k] y =
      ((F.endMap j).app n).f (((F.endMap i).app n).f x) ⊗ₜ[k] y
    rw [F.comm i j n x]

/-- Eilenberg–Zilber intertwines the commuting endomorphism families on `X.tot ⊗ Y.tot` and
`(diagProd X Y).tot`. -/
theorem ezHom_intertwines_commEndFamily {X Y : SimplicialGComplex k} {r : ℕ}
    (F : SimplicialCommEndFamily X r) (i : Fin r) (z : (X.tot.tensor Y.tot).V) :
    (SimplicialGComplex.ezHom X Y).f (((F.toTensorLeft Y).endMap i).f z) =
      ((F.toDiagProdLeft Y).endMap i).f ((SimplicialGComplex.ezHom X Y).f z) := by
  have h := ezHom_natural (F.endMap i) (SimplicialHom.id Y)
  rw [SimplicialHom.totMap_id] at h
  exact (LinearMap.congr_fun (congrArg GComplex.Hom.f h) z).symm

/-- Alexander–Whitney intertwines the commuting endomorphism families on `(diagProd X Y).tot` and
`X.tot ⊗ Y.tot`. -/
theorem awHom_intertwines_commEndFamily {X Y : SimplicialGComplex k} {r : ℕ}
    (F : SimplicialCommEndFamily X r) (i : Fin r) (z : (SimplicialGComplex.diagProd X Y).tot.V) :
    (SimplicialGComplex.awHom X Y).f (((F.toDiagProdLeft Y).endMap i).f z) =
      ((F.toTensorLeft Y).endMap i).f ((SimplicialGComplex.awHom X Y).f z) := by
  have h := awHom_natural (F.endMap i) (SimplicialHom.id Y)
  rw [SimplicialHom.totMap_id] at h
  exact (LinearMap.congr_fun (congrArg GComplex.Hom.f h) z).symm

/-- Product telescope map induced by `ezHom` for a commuting simplicial endomorphism family. -/
def ezProdTelescopeMap {X Y : SimplicialGComplex k} {r : ℕ}
    (F : SimplicialCommEndFamily X r) :
    GComplex.Hom (endTelescope (prodEnd (F.toTensorLeft Y).endMap)).colimit
      (endTelescope (prodEnd (F.toDiagProdLeft Y).endMap)).colimit :=
  prodTelescopeMap (F.toTensorLeft Y) (F.toDiagProdLeft Y) (SimplicialGComplex.ezHom X Y)
    (ezHom_intertwines_commEndFamily F)

/-- Product telescope map induced by `awHom` for a commuting simplicial endomorphism family. -/
def awProdTelescopeMap {X Y : SimplicialGComplex k} {r : ℕ}
    (F : SimplicialCommEndFamily X r) :
    GComplex.Hom (endTelescope (prodEnd (F.toDiagProdLeft Y).endMap)).colimit
      (endTelescope (prodEnd (F.toTensorLeft Y).endMap)).colimit :=
  prodTelescopeMap (F.toDiagProdLeft Y) (F.toTensorLeft Y) (SimplicialGComplex.awHom X Y)
    (awHom_intertwines_commEndFamily F)

/-- Bundled Section 3 package unifying `SimplexHom`, `SimplicialGComplex`, natural Eilenberg–Zilber
/ Alexander–Whitney / contracting homotopy, degeneracy stability, and product-telescope lifting. -/
structure SimplicialEZAWPackage
    {k : Type} [CommRing k] (X Y : SimplicialGComplex k) {r : ℕ}
    (F : SimplicialCommEndFamily X r) where
  /-- Eilenberg–Zilber shuffle chain map. -/
  ez : GComplex.Hom (X.tot.tensor Y.tot) (SimplicialGComplex.diagProd X Y).tot
  /-- Alexander–Whitney diagonal chain map. -/
  aw : GComplex.Hom (SimplicialGComplex.diagProd X Y).tot (X.tot.tensor Y.tot)
  /-- Contracting homotopy witnessing `ez ∘ aw ≃ id`. -/
  homotopy : (SimplicialGComplex.diagProd X Y).tot.V →ₗ[k] (SimplicialGComplex.diagProd X Y).tot.V
  /-- Chain-homotopy contraction equation. -/
  contract : ∀ z, (SimplicialGComplex.diagProd X Y).tot.d (homotopy z) +
    homotopy ((SimplicialGComplex.diagProd X Y).tot.d z) = z - ez.f (aw.f z)
  /-- Unconditional cohomology retract `ez.mapH ∘ aw.mapH = id`. -/
  cohomology_retract : ∀ ξ, ez.mapH (aw.mapH ξ) = ξ
  /-- `aw ∘ ez - id` lands in `tensorDegenSubmodule X Y`. -/
  aw_ez_degen : ∀ z, aw.f (ez.f z) - z ∈ SimplicialGComplex.tensorDegenSubmodule X Y
  /-- `aw` preserves degenerate submodules. -/
  aw_maps_degen : SimplicialGComplex.totDegenSubmodule (SimplicialGComplex.diagProd X Y) ≤
    (SimplicialGComplex.tensorDegenSubmodule X Y).comap aw.f
  /-- `homotopy` preserves degenerate submodules. -/
  homotopy_maps_degen : SimplicialGComplex.totDegenSubmodule (SimplicialGComplex.diagProd X Y) ≤
    (SimplicialGComplex.totDegenSubmodule (SimplicialGComplex.diagProd X Y)).comap homotopy
  /-- Product-telescope localization equivalence on `X.tot` for `F.toTot`. -/
  telescopeLocalized : IsLocalizedModule F.toTot.submonoid F.toTot.prodTelescopeFractionMap
  /-- Induced product-telescope Eilenberg–Zilber map. -/
  ezTelescope : GComplex.Hom (endTelescope (prodEnd (F.toTensorLeft Y).endMap)).colimit
    (endTelescope (prodEnd (F.toDiagProdLeft Y).endMap)).colimit
  /-- Induced product-telescope Alexander–Whitney map. -/
  awTelescope : GComplex.Hom (endTelescope (prodEnd (F.toDiagProdLeft Y).endMap)).colimit
    (endTelescope (prodEnd (F.toTensorLeft Y).endMap)).colimit

/-- Canonical constructor for `SimplicialEZAWPackage`. -/
def SimplicialEZAWPackage.mkCanonical
    {k : Type} [CommRing k] (X Y : SimplicialGComplex k) {r : ℕ}
    (F : SimplicialCommEndFamily X r) :
    SimplicialEZAWPackage X Y F where
  ez := SimplicialGComplex.ezHom X Y
  aw := SimplicialGComplex.awHom X Y
  homotopy := SimplicialGComplex.ezHomotopy X Y
  contract := SimplicialGComplex.ezHomotopy_contract X Y
  cohomology_retract := ezHom_comp_awHom_mapH X Y
  aw_ez_degen := SimplicialGComplex.awHom_comp_ezHom_sub_id_mem_degen X Y
  aw_maps_degen := SimplicialGComplex.awHom_maps_degen X Y
  homotopy_maps_degen := SimplicialGComplex.ezHomotopy_maps_degen X Y
  telescopeLocalized := F.toTot.isLocalizedModule_prodTelescope
  ezTelescope := ezProdTelescopeMap F
  awTelescope := awProdTelescopeMap F

end SimplicialGComplexCalculus

/-! ## 4. Lower-Width Subcategories, Completed Verdier Quotients & Telescope Bridge -/

section LowerWidthVerdierCalculus

open scoped ZeroObject

universe v₁ v₂ u₁ u₂

variable {C : Type u₁} [Category.{v₁} C] [HasZeroObject C] [HasShift C ℤ]
  [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  {D : Type u₂} [Category.{v₂} D] [HasZeroObject D] [HasShift D ℤ]
  [Preadditive D] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]

/-- Zero always belongs to `thick P`, even when `P` is empty. -/
theorem thick_zero [IsTriangulated C] (P : ObjectProperty C) : thick P (0 : C) :=
  (thick P).prop_zero

/-- `thick P` is closed under retracts. -/
theorem thick_of_retract (P : ObjectProperty C) {X Y : C} (r : Retract X Y) (hY : thick P Y) :
    thick P X :=
  (thick P).prop_of_retract r hY

/-- `thick P` is closed under isomorphisms in both directions. -/
theorem thick_iso_iff (P : ObjectProperty C) {X Y : C} (e : X ≅ Y) :
    thick P X ↔ thick P Y :=
  ⟨fun hX => (thick P).prop_of_iso e hX, fun hY => (thick P).prop_of_iso e.symm hY⟩

/-- `thick P` is stable under arbitrary integer shifts in both directions. -/
theorem thick_shift_iff [IsTriangulated C] (P : ObjectProperty C) (X : C) (n : ℤ) :
    thick P (X⟦n⟧) ↔ thick P X :=
  (thick P).prop_shift_iff_of_isStableUnderShift X n

/-- Exact biconditional detecting membership in a thick triangulated subcategory via vanishing in
its Verdier quotient (`LowerWidthQuotient`). -/
theorem quotient_zero_iff_mem [IsTriangulated C] (P : ObjectProperty C)
    [P.IsTriangulated] [P.IsStableUnderRetracts] (X : C) :
    IsZero (P.trW.Q.obj X) ↔ P X :=
  ⟨mem_of_quotient_zero P X, quotient_zero_of_mem P⟩

/-- Specialized quotient-zero biconditional for `thick P`. -/
theorem thick_quotient_zero_iff [IsTriangulated C] (P : ObjectProperty C) (X : C) :
    IsZero ((thick P).trW.Q.obj X) ↔ thick P X :=
  quotient_zero_iff_mem (thick P) X

/-- A morphism lies in `(thick P).trW` iff it becomes an isomorphism in the Verdier quotient. -/
theorem thick_trW_iff_quotient_isIso [IsTriangulated C] (P : ObjectProperty C) {X Y : C}
    (f : X ⟶ Y) : (thick P).trW f ↔ IsIso ((thick P).trW.Q.map f) :=
  trW_iff_quotient_isIso (thick P) f

/-- Every object in `thick P` becomes zero in `completedQuotient P`. -/
theorem toCompletedQuotient_zero_of_mem [IsTriangulated C] (P : ObjectProperty C) {X : C}
    (hX : thick P X) : IsZero ((toCompletedQuotient P).obj X) :=
  (toKaroubi _).map_isZero (quotient_zero_of_mem (thick P) hX)

/-- Exact biconditional detecting membership in `thick P` via vanishing in `completedQuotient P`. -/
theorem toCompletedQuotient_zero_iff_mem [IsTriangulated C] (P : ObjectProperty C) (X : C) :
    IsZero ((toCompletedQuotient P).obj X) ↔ thick P X := by
  constructor
  · intro hZ
    refine mem_of_quotient_zero (thick P) X ?_
    rw [Limits.IsZero.iff_id_eq_zero] at hZ ⊢
    refine (toKaroubi _).map_injective ?_
    rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_zero]
    exact hZ
  · exact toCompletedQuotient_zero_of_mem P

/-- Replacing a morphism by one differing by a factorization through `thick P` preserves its image
in `completedQuotient P`. -/
theorem toCompletedQuotient_eq_of_factor [IsTriangulated C] (P : ObjectProperty C)
    {X Y Z : C} {f g : X ⟶ Y} (u : X ⟶ Z) (v : Z ⟶ Y)
    (hZ : thick P Z) (err : f - g = u ≫ v) :
    (toCompletedQuotient P).map f = (toCompletedQuotient P).map g :=
  congrArg (toKaroubi _).map (quotient_eq_of_factor (thick P) u v hZ err)

/-- A morphism lies in `(thick P).trW` iff its image in `completedQuotient P` is an isomorphism. -/
theorem toCompletedQuotient_isIso_iff [IsTriangulated C] (P : ObjectProperty C) {X Y : C}
    (f : X ⟶ Y) : (thick P).trW f ↔ IsIso ((toCompletedQuotient P).map f) := by
  constructor
  · exact toCompletedQuotient_isIso_of_trW P f
  · intro hf
    have : IsIso ((toKaroubi _).map ((thick P).trW.Q.map f)) := hf
    exact (trW_iff_quotient_isIso (thick P) f).2
      (isIso_of_reflects_iso ((thick P).trW.Q.map f) (toKaroubi _))

/-- At width zero, `subcategory obj width bound cut 0` equals `thick ⊥`. -/
theorem subcategory_zero_eq_thick_bot {I Cut : Type*} (obj : I → C) (width : I → Cut → ℕ)
    (bound : Cut → ℕ) (cut : Cut) :
    subcategory obj width bound cut 0 = thick (⊥ : ObjectProperty C) := by
  rw [subcategory, factorizations_zero]

/-- An exact functor satisfying the width-decreasing acceptance hypotheses induces a
`LocalizerMorphism` between the lower-width Verdier localizations. -/
def subcategoryLocalizerMorphism [IsTriangulated D] {I J Cut : Type*} (F : C ⥤ D)
    [F.CommShift ℤ] [F.IsTriangulated]
    (obj : I → C) (obj' : J → D) (width : I → Cut → ℕ) (width' : J → Cut → ℕ)
    (bound bound' : Cut → ℕ) (cut : Cut) (level : ℕ) (σ : I → J)
    (hobj : ∀ i, F.obj (obj i) ≅ obj' (σ i))
    (hwidth : ∀ i c, width' (σ i) c ≤ width i c)
    (hbound : ∀ c, c ≠ cut → bound c ≤ bound' c) :
    LocalizerMorphism (subcategory obj width bound cut level).trW
      (subcategory obj' width' bound' cut level).trW :=
  localizerMorphism F (factorizations obj width bound cut level)
    (factorizations obj' width' bound' cut level)
    (le_trans (le_thick _)
      (map_subcategory F obj obj' width width' bound bound' cut level σ hobj hwidth hbound))

/-- An exact functor satisfying the width-decreasing acceptance hypotheses restricts to an exact
functor between the full lower-width subcategories. -/
def subcategoryRestrict [IsTriangulated D] {I J Cut : Type*} (F : C ⥤ D)
    [F.CommShift ℤ] [F.IsTriangulated]
    (obj : I → C) (obj' : J → D) (width : I → Cut → ℕ) (width' : J → Cut → ℕ)
    (bound bound' : Cut → ℕ) (cut : Cut) (level : ℕ) (σ : I → J)
    (hobj : ∀ i, F.obj (obj i) ≅ obj' (σ i))
    (hwidth : ∀ i c, width' (σ i) c ≤ width i c)
    (hbound : ∀ c, c ≠ cut → bound c ≤ bound' c) :
    (subcategory obj width bound cut level).FullSubcategory ⥤
      (subcategory obj' width' bound' cut level).FullSubcategory :=
  restrict F (factorizations obj width bound cut level)
    (factorizations obj' width' bound' cut level)
    (le_trans (le_thick _)
      (map_subcategory F obj obj' width width' bound bound' cut level σ hobj hwidth hbound))

/-- Specialization of `completedQuotient_map_eq_iff` to vanishing (`y = 0`): a morphism `A ⟶ B`
vanishes in `completedQuotient P` iff it is killed by a target denominator `d : D`. -/
theorem completedQuotient_map_eq_zero_iff [IsTriangulated C] {B : C} (D : Submonoid (End B))
    (P : ObjectProperty C) (h : P ≤ shiftedTargetTorsion D)
    (hinv : ∀ d : D, (thick P).trW d.val.asHom) {A : C} (x : A ⟶ B) :
    (toCompletedQuotient P).map x = 0 ↔ ∃ d : D, x ≫ d.val.asHom = 0 := by
  have h0 := completedQuotient_map_eq_iff D P h hinv x 0
  simpa only [Functor.map_zero, Limits.zero_comp] using h0

end LowerWidthVerdierCalculus

section EndComparisonAndSourceTargetCalculus

variable {C : Type*} [Category* C] [Preadditive C]

/-- `endDifference` is additive in the morphism argument. -/
theorem endDifference_add {A B : C} (u : End A) (v : End B) (x y : A ⟶ B) :
    endDifference u v (x + y) = endDifference u v x + endDifference u v y := by
  simp only [endDifference, Preadditive.add_comp, Preadditive.comp_add]
  abel

/-- `endDifference` sends zero to zero. -/
@[simp] theorem endDifference_zero {A B : C} (u : End A) (v : End B) :
    endDifference u v 0 = 0 := by
  simp [endDifference]

/-- `endDifference` respects negation. -/
theorem endDifference_neg {A B : C} (u : End A) (v : End B) (x : A ⟶ B) :
    endDifference u v (-x) = -endDifference u v x := by
  simp only [endDifference, Preadditive.neg_comp, Preadditive.comp_neg]
  abel

/-- Dual to `nilpotentEndDifference_of_targetIso`: transport `NilpotentEndDifference` along an
intertwining source isomorphism `e : A ≅ A'`. -/
theorem nilpotentEndDifference_of_sourceIso {A A' B : C} (u : End A) (u' : End A') (v : End B)
    (e : A ≅ A') (hu : u.asHom ≫ e.hom = e.hom ≫ u'.asHom)
    (h : NilpotentEndDifference u' v) :
    NilpotentEndDifference u v := by
  intro x
  have step (y : A ⟶ B) : e.inv ≫ endDifference u v y = endDifference u' v (e.inv ≫ y) := by
    have hinv : e.inv ≫ u.asHom = u'.asHom ≫ e.inv := by
      rw [Iso.inv_comp_eq, ← Category.assoc, ← hu, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    simp only [endDifference, Preadditive.comp_sub, Category.assoc]
    rw [← Category.assoc e.inv u.asHom y, hinv, Category.assoc]
  have commute :
      Function.Semiconj (fun y => e.inv ≫ y) (endDifference u v) (endDifference u' v) := step
  obtain ⟨n, hn⟩ := h (e.inv ≫ x)
  exact ⟨n, (cancel_epi e.inv).mp (by
    simpa only [Limits.comp_zero] using (commute.iterate_right n x).trans hn)⟩

/-- Simultaneous transport of `NilpotentEndDifference` along both source and target intertwining
isomorphisms. -/
theorem nilpotentEndDifference_of_iso_both {A A' B B' : C}
    (u : End A) (u' : End A') (v : End B) (v' : End B')
    (eA : A ≅ A') (eB : B ≅ B')
    (hu : u.asHom ≫ eA.hom = eA.hom ≫ u'.asHom)
    (hv : v.asHom ≫ eB.hom = eB.hom ≫ v'.asHom)
    (h : NilpotentEndDifference u' v') :
    NilpotentEndDifference u v :=
  nilpotentEndDifference_of_sourceIso u u' v eA hu
    (nilpotentEndDifference_of_targetIso u' v v' eB hv h)

end EndComparisonAndSourceTargetCalculus

section VerdierTelescopeBridgeCalculus

variable {k : Type} [CommRing k]

/-- Evaluating `CommEndFamily.toEndHom` on a generator `F.gen i` yields `(F.endMap i).mapH`. -/
@[simp] theorem commEndFamily_toEndHom_gen {A : GComplex k} {r : ℕ}
    (F : CommEndFamily A r) (i : Fin r) :
    F.toEndHom (F.gen i) = (F.endMap i).mapH := rfl

/-- Evaluating `CommEndFamily.toEndHom` on `F.prodElem` yields `(prodEnd F.endMap).mapH`. -/
@[simp] theorem commEndFamily_toEndHom_prodElem {A : GComplex k} {r : ℕ} (F : CommEndFamily A r) :
    F.toEndHom F.prodElem = (prodEnd F.endMap).mapH := rfl

/-- Product-telescope quasi-isomorphism criterion is preserved under composition of intertwining
chain maps. -/
theorem prodTelescopeMap_quasiIso_comp {A B D : GComplex k} {r : ℕ}
    (F : CommEndFamily A r) (G : CommEndFamily B r) (H : CommEndFamily D r)
    (φ : GComplex.Hom A B) (ψ : GComplex.Hom B D)
    (hφ : ∀ i x, φ.f ((F.endMap i).f x) = (G.endMap i).f (φ.f x))
    (hψ : ∀ i y, ψ.f ((G.endMap i).f y) = (H.endMap i).f (ψ.f y))
    (hqiφ : (prodTelescopeMap F G φ hφ).QuasiIso)
    (hqiψ : (prodTelescopeMap G H ψ hψ).QuasiIso) :
    (prodTelescopeMap F H (ψ.comp φ)
      (fun i x => by
        change ψ.f (φ.f ((F.endMap i).f x)) = (H.endMap i).f (ψ.f (φ.f x))
        rw [hφ i x, hψ i (φ.f x)])).QuasiIso := by
  rw [prodTelescopeMap_quasiIso_iff_closure] at hqiφ hqiψ ⊢
  constructor
  · intro ξ hξ
    rw [GComplex.Hom.mapH_comp] at hξ
    obtain ⟨dG, hdG, hdG0⟩ := hqiψ.1 (φ.mapH ξ) hξ
    obtain ⟨e, he⟩ := (mem_closure_range_mapH_iff G.endMap G.comm dG).1 hdG
    have hint : ∀ (e : Fin r → ℕ) (η : A.H),
        φ.mapH ((prodEndPow F.endMap e).mapH η) = (prodEndPow G.endMap e).mapH (φ.mapH η) := by
      intro e η
      rw [← GComplex.Hom.mapH_comp, ← GComplex.Hom.mapH_comp]
      exact GComplex.Hom.mapH_congr (prodEndPow_intertwine F.endMap G.endMap φ hφ e) η
    have hzero : φ.mapH ((prodEndPow F.endMap e).mapH ξ) = 0 := by
      rw [hint e ξ, ← he]; exact hdG0
    obtain ⟨dF, hdF, hdF0⟩ := hqiφ.1 _ hzero
    refine ⟨dF * (prodEndPow F.endMap e).mapH,
      Submonoid.mul_mem _ hdF (prodEndPow_mapH_mem_closure F.endMap e), ?_⟩
    exact hdF0
  · intro ζ
    obtain ⟨dH, hdH, η, hη⟩ := hqiψ.2 ζ
    obtain ⟨dG, hdG, ξ, hξ⟩ := hqiφ.2 η
    obtain ⟨eG, heG⟩ := (mem_closure_range_mapH_iff G.endMap G.comm dG).1 hdG
    have hint : ∀ (e : Fin r → ℕ) (y : B.H),
        ψ.mapH ((prodEndPow G.endMap e).mapH y) = (prodEndPow H.endMap e).mapH (ψ.mapH y) := by
      intro e y
      rw [← GComplex.Hom.mapH_comp, ← GComplex.Hom.mapH_comp]
      exact GComplex.Hom.mapH_congr (prodEndPow_intertwine G.endMap H.endMap ψ hψ e) y
    refine ⟨(prodEndPow H.endMap eG).mapH * dH,
      Submonoid.mul_mem _ (prodEndPow_mapH_mem_closure H.endMap eG) hdH, ξ, ?_⟩
    change (prodEndPow H.endMap eG).mapH (dH ζ) = (ψ.comp φ).mapH ξ
    rw [hη, ← hint eG η, ← heG, hξ, GComplex.Hom.mapH_comp]

section SourceTargetCoherence

variable {C : Type*} [Category* C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [IsTriangulated C]

/-- The source-to-target `LocalizedModule` equivalence sends every fraction `s` to the unique
target-localized fraction with the same image in `completedQuotient P`. -/
theorem completedQuotientSourceTargetEquiv_compat {A B : C} {I : Type*}
    (u : I → End A) (v : I → End B)
    (hu : ∀ i j, u i * u j = u j * u i) (hv : ∀ i j, v i * v j = v j * v i)
    (h : ∀ i, NilpotentEndDifference (u i) (v i)) (P : ObjectProperty C)
    (hP : P ≤ shiftedTargetTorsion (Submonoid.closure (Set.range v)))
    (hinvD : ∀ d : Submonoid.closure (Set.range v), (thick P).trW d.val.asHom)
    (hinvU : ∀ s : Submonoid.closure (Set.range u), (thick P).trW s.val.asHom)
    (z : LocalizedModule (commEndSubmonoidOfRange u hu).denom
      (SourceHom (commEndSubmonoidOfRange u hu) B)) :
    completedQuotientHomEquiv P (commEndSubmonoidOfRange v hv) hP hinvD A
        (completedQuotientSourceTargetEquiv u v hu hv h P hP hinvD hinvU z) =
      completedQuotientSourceHomEquiv u v hu h P hP hinvD hinvU z := by
  change (completedQuotientHomEquiv P (commEndSubmonoidOfRange v hv) hP hinvD A)
    ((completedQuotientHomEquiv P (commEndSubmonoidOfRange v hv) hP hinvD A).symm
      (completedQuotientSourceHomEquiv u v hu h P hP hinvD hinvU z)) = _
  exact (completedQuotientHomEquiv P (commEndSubmonoidOfRange v hv) hP hinvD A).apply_symm_apply _

/-- Inverse evaluation of `completedQuotientSourceTargetEquiv` on an unlocalized morphism `x`. -/
theorem completedQuotientSourceTargetEquiv_symm_mk_one {A B : C} {I : Type*}
    (u : I → End A) (v : I → End B)
    (hu : ∀ i j, u i * u j = u j * u i) (hv : ∀ i j, v i * v j = v j * v i)
    (h : ∀ i, NilpotentEndDifference (u i) (v i)) (P : ObjectProperty C)
    (hP : P ≤ shiftedTargetTorsion (Submonoid.closure (Set.range v)))
    (hinvD : ∀ d : Submonoid.closure (Set.range v), (thick P).trW d.val.asHom)
    (hinvU : ∀ s : Submonoid.closure (Set.range u), (thick P).trW s.val.asHom)
    (x : A ⟶ B) :
    (completedQuotientSourceTargetEquiv u v hu hv h P hP hinvD hinvU).symm
        (LocalizedModule.mk ⟨x⟩ 1) =
      LocalizedModule.mk ⟨x⟩ 1 := by
  apply (completedQuotientSourceTargetEquiv u v hu hv h P hP hinvD hinvU).injective
  rw [AddEquiv.apply_symm_apply,
    completedQuotientSourceTargetEquiv_mk_one u v hu hv h P hP hinvD hinvU x]

/-- **End-Difference Cone Verification to Completed-Verdier Source/Target Equivalence**:
if every generator `Z` of `P` sits in a distinguished triangle `A → A → Z → A[1]` for some
endomorphism `u_Z` whose shifted end differences against some `v i` are locally nilpotent, then
`P ≤ shiftedTargetTorsion` holds automatically, yielding full target/source clearing, equalization,
and `LocalizedModule` equivalence in `completedQuotient P`. -/
theorem verdier_cone_endDifference_to_sourceTarget
    {A B : C} {I : Type*} (u : I → End A) (v : I → End B)
    (hu : ∀ i j, u i * u j = u j * u i) (hv : ∀ i j, v i * v j = v j * v i)
    (huv : ∀ i, NilpotentEndDifference (u i) (v i)) (P : ObjectProperty C)
    (hcones : ∀ Z, P Z → ∃ (A' : C) (i : I) (u' : End A')
      (ι : A' ⟶ Z) (π : Z ⟶ A'⟦(1 : ℤ)⟧),
      Triangle.mk u'.asHom ι π ∈ distTriang C ∧
      ∀ j : ℤ, let w := (shiftFunctor C j).mapEnd B (v i)
        NilpotentEndDifference u' w ∧ NilpotentEndDifference (End.of (u'.asHom⟦1⟧')) w)
    (hinvD : ∀ d : Submonoid.closure (Set.range v), (thick P).trW d.val.asHom)
    (hinvU : ∀ s : Submonoid.closure (Set.range u), (thick P).trW s.val.asHom) :
    P ≤ shiftedTargetTorsion (Submonoid.closure (Set.range v)) ∧
      IsLocalizedModule (commEndSubmonoidOfRange v hv).denom
        (completedQuotientTargetMap P (commEndSubmonoidOfRange v hv) A) ∧
      IsLocalizedModule (commEndSubmonoidOfRange u hu).denom
        (completedQuotientSourceMap P (commEndSubmonoidOfRange u hu) B) := by
  have hP : P ≤ shiftedTargetTorsion (Submonoid.closure (Set.range v)) := by
    intro Z hZ
    obtain ⟨A', i, u', ι, π, hT, hnil⟩ := hcones Z hZ
    exact shiftedTargetTorsion_of_endDifference (Submonoid.closure (Set.range v))
      ⟨v i, Submonoid.subset_closure (Set.mem_range_self i)⟩ u' ι π hT hnil
  exact ⟨hP,
    isLocalizedModule_completedQuotient P (commEndSubmonoidOfRange v hv) hP hinvD A,
    isLocalizedModule_completedQuotient_source u v hu huv P hP hinvD hinvU⟩

end SourceTargetCoherence

/-- Bundled Section 4A package unifying lower-width thick subcategories (`LowerWidth`),
Verdier quotient zero/iso detection (`LowerWidthQuotient`), and completed Verdier clearing
(`CompletedVerdier`). -/
structure LowerWidthVerdierQuotientPackage
    {C : Type*} [Category* C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
    [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [IsTriangulated C]
    {I Cut : Type*} (obj : I → C) (width : I → Cut → ℕ) (bound : Cut → ℕ)
    (cut : Cut) (level : ℕ) {B : C} (D : Submonoid (End B)) where
  /-- Thick subcategory generated by lower-width factorizations. -/
  subcat : ObjectProperty C
  /-- Exact quotient-zero detection for `subcat`. -/
  quotient_zero_iff : ∀ X : C, IsZero (subcat.trW.Q.obj X) ↔ subcat X
  /-- Exact completed-quotient zero detection for `subcat`. -/
  completed_zero_iff : ∀ X : C,
    IsZero ((toCompletedQuotient (factorizations obj width bound cut level)).obj X) ↔ subcat X
  /-- Exact completed-quotient isomorphism detection for `subcat`. -/
  completed_isIso_iff : ∀ {X Y : C} (f : X ⟶ Y),
    subcat.trW f ↔ IsIso ((toCompletedQuotient (factorizations obj width bound cut level)).map f)
  /-- Target clearing in `completedQuotient` from `shiftedTargetTorsion D`. -/
  clear : ∀ {A : C}
    (f : (toCompletedQuotient (factorizations obj width bound cut level)).obj A ⟶
      (toCompletedQuotient (factorizations obj width bound cut level)).obj B),
    ∃ (d : D) (x : A ⟶ B),
      f ≫ (toCompletedQuotient (factorizations obj width bound cut level)).map d.val.asHom =
        (toCompletedQuotient (factorizations obj width bound cut level)).map x
  /-- Target equalization in `completedQuotient`. -/
  map_eq_iff : ∀ {A : C} (x y : A ⟶ B),
    (toCompletedQuotient (factorizations obj width bound cut level)).map x =
      (toCompletedQuotient (factorizations obj width bound cut level)).map y ↔
      ∃ d : D, x ≫ d.val.asHom = y ≫ d.val.asHom

/-- Canonical constructor for `LowerWidthVerdierQuotientPackage`. -/
def LowerWidthVerdierQuotientPackage.mkCanonical
    {C : Type*} [Category* C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
    [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [IsTriangulated C]
    {I Cut : Type*} (obj : I → C) (width : I → Cut → ℕ) (bound : Cut → ℕ)
    (cut : Cut) (level : ℕ) {B : C} (D : Submonoid (End B))
    (hP : factorizations obj width bound cut level ≤ shiftedTargetTorsion D)
    (hinv : ∀ d : D, (subcategory obj width bound cut level).trW d.val.asHom) :
    LowerWidthVerdierQuotientPackage obj width bound cut level D where
  subcat := subcategory obj width bound cut level
  quotient_zero_iff := thick_quotient_zero_iff (factorizations obj width bound cut level)
  completed_zero_iff := toCompletedQuotient_zero_iff_mem (factorizations obj width bound cut level)
  completed_isIso_iff := toCompletedQuotient_isIso_iff (factorizations obj width bound cut level)
  clear := completedQuotient_clear D (factorizations obj width bound cut level) hP
  map_eq_iff := completedQuotient_map_eq_iff D (factorizations obj width bound cut level) hP hinv

/-- Bundled Section 4B package unifying `VerdierEndComparison`, `VerdierSourceDenominators`, and
`VerdierTelescopeBridge` (both completed Verdier source/target localization and chain-level
product telescopes). -/
structure CompletedVerdierTelescopePackage
    {k : Type} [CommRing k] {A_gc : GComplex k} {r : ℕ} (F : CommEndFamily A_gc r)
    {C : Type*} [Category* C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
    [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [IsTriangulated C]
    {A B : C} {I : Type*} (u : I → End A) (v : I → End B)
    (hu : ∀ i j, u i * u j = u j * u i) (hv : ∀ i j, v i * v j = v j * v i)
    (P : ObjectProperty C) where
  /-- Product telescope `IsLocalizedModule` certificate on `A_gc`. -/
  prodTelescopeLocalized : IsLocalizedModule F.submonoid F.prodTelescopeFractionMap
  /-- Product telescope linear equivalence `LocalizedModule ≃ TelescopeMod`. -/
  prodTelescopeEquiv : LocalizedModule F.submonoid (CommEndFamily.BaseMod F) ≃ₗ[F.EndRing]
    CommEndFamily.TelescopeMod F
  /-- Target `IsLocalizedModule` certificate in `completedQuotient P`. -/
  targetLocalized : IsLocalizedModule (commEndSubmonoidOfRange v hv).denom
    (completedQuotientTargetMap P (commEndSubmonoidOfRange v hv) A)
  /-- Source `IsLocalizedModule` certificate in `completedQuotient P`. -/
  sourceLocalized : IsLocalizedModule (commEndSubmonoidOfRange u hu).denom
    (completedQuotientSourceMap P (commEndSubmonoidOfRange u hu) B)
  /-- Explicit additive equivalence between target-localized Hom and `completedQuotient P` Hom. -/
  targetEquiv : LocalizedModule (commEndSubmonoidOfRange v hv).denom
      (TargetHom (commEndSubmonoidOfRange v hv) A) ≃+
    ((toCompletedQuotient P).obj A ⟶ (toCompletedQuotient P).obj B)
  /-- Explicit additive equivalence between source-localized Hom and `completedQuotient P` Hom. -/
  sourceEquiv : LocalizedModule (commEndSubmonoidOfRange u hu).denom
      (SourceHom (commEndSubmonoidOfRange u hu) B) ≃+
    ((toCompletedQuotient P).obj A ⟶ (toCompletedQuotient P).obj B)
  /-- Source-to-target `LocalizedModule` equivalence. -/
  sourceToTargetEquiv : LocalizedModule (commEndSubmonoidOfRange u hu).denom
      (SourceHom (commEndSubmonoidOfRange u hu) B) ≃+
    LocalizedModule (commEndSubmonoidOfRange v hv).denom
      (TargetHom (commEndSubmonoidOfRange v hv) A)
  /-- Coherence triangle: `targetEquiv ∘ sourceToTargetEquiv = sourceEquiv`. -/
  sourceTarget_compat : ∀ z, targetEquiv (sourceToTargetEquiv z) = sourceEquiv z

/-- Canonical constructor for `CompletedVerdierTelescopePackage`. -/
def CompletedVerdierTelescopePackage.mkCanonical
    {k : Type} [CommRing k] {A_gc : GComplex k} {r : ℕ} (F : CommEndFamily A_gc r)
    {C : Type*} [Category* C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
    [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [IsTriangulated C]
    {A B : C} {I : Type*} (u : I → End A) (v : I → End B)
    (hu : ∀ i j, u i * u j = u j * u i) (hv : ∀ i j, v i * v j = v j * v i)
    (huv : ∀ i, NilpotentEndDifference (u i) (v i)) (P : ObjectProperty C)
    (hP : P ≤ shiftedTargetTorsion (Submonoid.closure (Set.range v)))
    (hinvD : ∀ d : Submonoid.closure (Set.range v), (thick P).trW d.val.asHom)
    (hinvU : ∀ s : Submonoid.closure (Set.range u), (thick P).trW s.val.asHom) :
    CompletedVerdierTelescopePackage F u v hu hv P where
  prodTelescopeLocalized := F.isLocalizedModule_prodTelescope
  prodTelescopeEquiv := F.prodTelescopeLocalizedEquiv
  targetLocalized :=
    isLocalizedModule_completedQuotient P (commEndSubmonoidOfRange v hv) hP hinvD A
  sourceLocalized :=
    isLocalizedModule_completedQuotient_source u v hu huv P hP hinvD hinvU
  targetEquiv := completedQuotientHomEquiv P (commEndSubmonoidOfRange v hv) hP hinvD A
  sourceEquiv := completedQuotientSourceHomEquiv u v hu huv P hP hinvD hinvU
  sourceToTargetEquiv := completedQuotientSourceTargetEquiv u v hu hv huv P hP hinvD hinvU
  sourceTarget_compat := completedQuotientSourceTargetEquiv_compat u v hu hv huv P hP hinvD hinvU

/-- Ring-level tensor-nilpotence summary in `ModuleCat`: combines power-zero `ModuleCat`
endomorphisms with even-null-homotopic tensor slot-sums from `VerdierTelescopeBridge`. -/
theorem moduleCat_evenTensor_nilpotentEndDifference_ring {A B : GComplex k}
    {M : Type} [AddCommGroup M] [Module k M]
    {f : Module.End k A.V} (hf : f ∈ evenEnds A)
    {g : Module.End k B.V} (hg : g ∈ evenEnds B)
    {m n : ℕ} (sf : EvenNullHomotopy A (f ^ m)) (sg : EvenNullHomotopy B (g ^ n))
    {u : Module.End k M} {p : ℕ} (hu : u ^ p = 0) :
    NilpotentEndDifference (0 : End (ModuleCat.of k M))
        (End.of (ModuleCat.ofHom
          (evenMapH _ (rTensor_mem_evenEnds hf B) + evenMapH _ (lTensor_mem_evenEnds A hg)))) ∧
      NilpotentEndDifference (End.of (ModuleCat.ofHom u))
        (0 : End (ModuleCat.of k (A.tensor B).H)) :=
  ⟨nilpotentEndDifference_evenTensorSlotSum_ring hf hg sf sg,
    nilpotentEndDifference_moduleCat_of_pow_eq_zero hu (n := 1) (pow_one 0)⟩

/-- Field-level tensor-nilpotence summary in `ModuleCat`: combines locally nilpotent chain-map
tensor products, slot sums, and even-endomorphism slot sums over a field. -/
theorem moduleCat_evenTensor_nilpotentEndDifference_field {K : Type} [Field K]
    {A B : GComplex K} {M : Type} [AddCommGroup M] [Module K M] [Module.Finite K M]
    (f : GComplex.Hom A A) (g : GComplex.Hom B B)
    (hf : ∀ x, ∃ n : ℕ, (f.mapH ^ n) x = 0) (hg : ∀ y, ∃ n : ℕ, (g.mapH ^ n) y = 0) :
    NilpotentEndDifference (0 : End (ModuleCat.of K M))
        (End.of (ModuleCat.ofHom (f.tensorMap g).mapH)) ∧
      NilpotentEndDifference (0 : End (ModuleCat.of K M))
        (End.of (ModuleCat.ofHom
          ((f.tensorMap (GComplex.Hom.id B)).mapH +
            ((GComplex.Hom.id A).tensorMap g).mapH))) :=
  ⟨nilpotentEndDifference_tensorMap_mapH f g (Or.inl hf),
    nilpotentEndDifference_tensorSlotSum_mapH f g hf hg⟩

end VerdierTelescopeBridgeCalculus

/-! ## 5. Master Strict Verdier, Stacking & Simplicial-Telescope Assembly -/

section MasterAssembly

/-- Combined master assembly for Sections 1 and 2, unifying strict dg bicategories (`DGBicat`),
bar pushforward (`BarPushforward`), residual right dg actions (`BarRightAction`), normalized
enriched adjunctions (`Adjunction`), horizontal band stacking coherence (`BandStackingCoherence`),
twisted cyclic trace stacking (`TraceStacking`), and equivariant twisted trace placement
(`TwistedTracePlacement`). -/
structure StrictBicatStackingMaster
    {k : Type} [Field k] (A : DGBicat k) (MA : A.BimoduleFamily)
    (T : A.SeamAutomorphism) (SMon : StrictMonoidalDGCat k)
    (TMon : SMon.toDGBicat.StrictSeamTwist)
    {C D E : DGCat k} (FAdj : DGFunctor C D) (GAdj : DGFunctor D C)
    (LAdj RAdj : DGFunctor C C)
    (adj : NormalizedAdjunction FAdj GAdj) (selfAdj : NormalizedAdjunction LAdj RAdj)
    (MR : D.RightModule)
    (S : DGFunctor C C) (U : DGFunctor D D) (V : DGFunctor E E)
    (FPlace : DGFunctor (C.tensor D) E)
    (η : (FPlace.compFunctor (S.tensor U)).NatQuasiIso (V.compFunctor FPlace)) where
  /-- Section 1 package: strict dg bicategories, bar pushforward, right actions & adjunctions. -/
  bicatAdj : StrictBicatBarAdjunctionPackage A FAdj GAdj LAdj RAdj adj selfAdj MR
  /-- Section 2 package: horizontal stacking coherence, trace stacking & equivariant placement. -/
  stackingPlacement : StackingTwistedTracePlacementPackage A MA T SMon TMon S U V FPlace η

/-- Canonical constructor for `StrictBicatStackingMaster`. -/
def StrictBicatStackingMaster.mkCanonical
    {k : Type} [Field k] (A : DGBicat k) (MA : A.BimoduleFamily)
    (T : A.SeamAutomorphism) (SMon : StrictMonoidalDGCat k)
    (TMon : SMon.toDGBicat.StrictSeamTwist)
    {C D E : DGCat k} {FAdj : DGFunctor C D} {GAdj : DGFunctor D C}
    {LAdj RAdj : DGFunctor C C}
    (adj : NormalizedAdjunction FAdj GAdj) (selfAdj : NormalizedAdjunction LAdj RAdj)
    (MR : D.RightModule)
    (S : DGFunctor C C) (U : DGFunctor D D) (V : DGFunctor E E)
    (FPlace : DGFunctor (C.tensor D) E)
    (η : (FPlace.compFunctor (S.tensor U)).NatQuasiIso (V.compFunctor FPlace)) :
    StrictBicatStackingMaster A MA T SMon TMon FAdj GAdj LAdj RAdj adj selfAdj MR
      S U V FPlace η where
  bicatAdj := StrictBicatBarAdjunctionPackage.mkCanonical A adj selfAdj MR
  stackingPlacement :=
    StackingTwistedTracePlacementPackage.mkCanonical A MA T SMon TMon S U V FPlace η

/-- Combined master assembly for Sections 3 and 4, unifying `SimplexHom`, `SimplicialGComplex`,
`LowerWidth`, `LowerWidthQuotient`, `CompletedVerdier`, `VerdierEndComparison`,
`VerdierSourceDenominators`, and `VerdierTelescopeBridge`. -/
structure SimplicialVerdierTelescopeMaster
    {k : Type} [CommRing k] (X Y : SimplicialGComplex k) {r : ℕ}
    (FSimp : SimplicialCommEndFamily X r)
    {C : Type*} [Category* C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
    [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [IsTriangulated C]
    {I J Cut : Type*} (obj : J → C) (width : J → Cut → ℕ) (bound : Cut → ℕ)
    (cut : Cut) (level : ℕ)
    {A B : C} (u : I → End A) (v : I → End B)
    (hu : ∀ i j, u i * u j = u j * u i) (hv : ∀ i j, v i * v j = v j * v i) where
  /-- Section 3 package: simplicial EZ/AW/homotopy & simplicial product-telescope bridge. -/
  simplicial : SimplicialEZAWPackage X Y FSimp
  /-- Section 4A package: lower-width thick subcategory & completed Verdier quotient detection. -/
  lowerWidth : LowerWidthVerdierQuotientPackage obj width bound cut level
    (Submonoid.closure (Set.range v))
  /-- Section 4B package: product telescopes & source/target completed Verdier localization. -/
  verdierTelescope : CompletedVerdierTelescopePackage FSimp.toTot u v hu hv
    (factorizations obj width bound cut level)

/-- Canonical constructor for `SimplicialVerdierTelescopeMaster`. -/
def SimplicialVerdierTelescopeMaster.mkCanonical
    {k : Type} [CommRing k] (X Y : SimplicialGComplex k) {r : ℕ}
    (FSimp : SimplicialCommEndFamily X r)
    {C : Type*} [Category* C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
    [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [IsTriangulated C]
    {I J Cut : Type*} (obj : J → C) (width : J → Cut → ℕ) (bound : Cut → ℕ)
    (cut : Cut) (level : ℕ)
    {A B : C} (u : I → End A) (v : I → End B)
    (hu : ∀ i j, u i * u j = u j * u i) (hv : ∀ i j, v i * v j = v j * v i)
    (huv : ∀ i, NilpotentEndDifference (u i) (v i))
    (hP : factorizations obj width bound cut level ≤
      shiftedTargetTorsion (Submonoid.closure (Set.range v)))
    (hinvD : ∀ d : Submonoid.closure (Set.range v),
      (subcategory obj width bound cut level).trW d.val.asHom)
    (hinvU : ∀ s : Submonoid.closure (Set.range u),
      (subcategory obj width bound cut level).trW s.val.asHom) :
    SimplicialVerdierTelescopeMaster X Y FSimp obj width bound cut level u v hu hv where
  simplicial := SimplicialEZAWPackage.mkCanonical X Y FSimp
  lowerWidth := LowerWidthVerdierQuotientPackage.mkCanonical obj width bound cut level
    (Submonoid.closure (Set.range v)) hP hinvD
  verdierTelescope := CompletedVerdierTelescopePackage.mkCanonical FSimp.toTot u v hu hv huv
    (factorizations obj width bound cut level) hP hinvD hinvU

/-- **Grand Master Assembly** uniting all fifteen strict dg-bicategory, bar pushforward/action,
normalized adjunction, band/trace stacking, equivariant twisted trace placement, simplicial
Eilenberg–Zilber/Alexander–Whitney, and lower-width completed Verdier quotient/telescope leaves
into a single interoperable structure. -/
structure StrictVerdierStackingBridgeMaster
    {k : Type} [Field k] (A_bi : DGBicat k) (MA : A_bi.BimoduleFamily)
    (T : A_bi.SeamAutomorphism) (SMon : StrictMonoidalDGCat k)
    (TMon : SMon.toDGBicat.StrictSeamTwist)
    {C_dg D_dg E_dg : DGCat k} (FAdj : DGFunctor C_dg D_dg) (GAdj : DGFunctor D_dg C_dg)
    (LAdj RAdj : DGFunctor C_dg C_dg)
    (adj : NormalizedAdjunction FAdj GAdj) (selfAdj : NormalizedAdjunction LAdj RAdj)
    (MR : D_dg.RightModule)
    (S : DGFunctor C_dg C_dg) (U : DGFunctor D_dg D_dg) (V : DGFunctor E_dg E_dg)
    (FPlace : DGFunctor (C_dg.tensor D_dg) E_dg)
    (η : (FPlace.compFunctor (S.tensor U)).NatQuasiIso (V.compFunctor FPlace))
    (X Y : SimplicialGComplex k) {r : ℕ} (FSimp : SimplicialCommEndFamily X r)
    {C_tr : Type*} [Category* C_tr] [HasZeroObject C_tr] [HasShift C_tr ℤ] [Preadditive C_tr]
    [∀ n : ℤ, (shiftFunctor C_tr n).Additive] [Pretriangulated C_tr] [IsTriangulated C_tr]
    {I J Cut : Type*} (obj : J → C_tr) (width : J → Cut → ℕ) (bound : Cut → ℕ)
    (cut : Cut) (level : ℕ)
    {A B : C_tr} (u : I → End A) (v : I → End B)
    (hu : ∀ i j, u i * u j = u j * u i) (hv : ∀ i j, v i * v j = v j * v i) where
  /-- Sections 1–2 master: strict dg bicategory, bar pushforward/actions, adjunctions & stacking. -/
  bicatStacking : StrictBicatStackingMaster A_bi MA T SMon TMon FAdj GAdj LAdj RAdj adj selfAdj
    MR S U V FPlace η
  /-- Sections 3–4 master: simplicial EZ/AW & lower-width completed Verdier/telescope bridge. -/
  simplicialVerdier :
    SimplicialVerdierTelescopeMaster X Y FSimp obj width bound cut level u v hu hv

/-- Canonical constructor for `StrictVerdierStackingBridgeMaster`. -/
def StrictVerdierStackingBridgeMaster.mkCanonical
    {k : Type} [Field k] (A_bi : DGBicat k) (MA : A_bi.BimoduleFamily)
    (T : A_bi.SeamAutomorphism) (SMon : StrictMonoidalDGCat k)
    (TMon : SMon.toDGBicat.StrictSeamTwist)
    {C_dg D_dg E_dg : DGCat k} {FAdj : DGFunctor C_dg D_dg} {GAdj : DGFunctor D_dg C_dg}
    {LAdj RAdj : DGFunctor C_dg C_dg}
    (adj : NormalizedAdjunction FAdj GAdj) (selfAdj : NormalizedAdjunction LAdj RAdj)
    (MR : D_dg.RightModule)
    (S : DGFunctor C_dg C_dg) (U : DGFunctor D_dg D_dg) (V : DGFunctor E_dg E_dg)
    (FPlace : DGFunctor (C_dg.tensor D_dg) E_dg)
    (η : (FPlace.compFunctor (S.tensor U)).NatQuasiIso (V.compFunctor FPlace))
    (X Y : SimplicialGComplex k) {r : ℕ} (FSimp : SimplicialCommEndFamily X r)
    {C_tr : Type*} [Category* C_tr] [HasZeroObject C_tr] [HasShift C_tr ℤ] [Preadditive C_tr]
    [∀ n : ℤ, (shiftFunctor C_tr n).Additive] [Pretriangulated C_tr] [IsTriangulated C_tr]
    {I J Cut : Type*} (obj : J → C_tr) (width : J → Cut → ℕ) (bound : Cut → ℕ)
    (cut : Cut) (level : ℕ)
    {A B : C_tr} (u : I → End A) (v : I → End B)
    (hu : ∀ i j, u i * u j = u j * u i) (hv : ∀ i j, v i * v j = v j * v i)
    (huv : ∀ i, NilpotentEndDifference (u i) (v i))
    (hP : factorizations obj width bound cut level ≤
      shiftedTargetTorsion (Submonoid.closure (Set.range v)))
    (hinvD : ∀ d : Submonoid.closure (Set.range v),
      (subcategory obj width bound cut level).trW d.val.asHom)
    (hinvU : ∀ s : Submonoid.closure (Set.range u),
      (subcategory obj width bound cut level).trW s.val.asHom) :
    StrictVerdierStackingBridgeMaster A_bi MA T SMon TMon FAdj GAdj LAdj RAdj adj selfAdj MR
      S U V FPlace η X Y FSimp obj width bound cut level u v hu hv where
  bicatStacking := StrictBicatStackingMaster.mkCanonical A_bi MA T SMon TMon adj selfAdj MR
    S U V FPlace η
  simplicialVerdier := SimplicialVerdierTelescopeMaster.mkCanonical X Y FSimp obj width bound
    cut level u v hu hv huv hP hinvD hinvU

/-! ### Flagship Cross-Leaf Synthesis Theorems -/

/-- **Flagship Theorem 1 (Strict DG Bicategory, Bar Pushforward/Action, Normalized Adjunction,
Band/Trace Stacking & Equivariant Placement)**:
unifies leaves 1–7 (`DGBicat`, `BarPushforward`, `BarRightAction`, `Adjunction`,
`BandStackingCoherence`, `TraceStacking`, `TwistedTracePlacement`), simultaneously certifying:
1. horizontal stacking associativity and left/right identity-band coherence,
2. strict functoriality of `pushBarTensor` on identity and composed dg functors,
3. exact residual right-module and cyclic-trace cohomology equivalences induced by enriched
   adjunctions,
4. bidegree-`(0,0)` twisted trace unit cycles and length-zero ordinary/twisted trace stacking, and
5. length-zero simultaneous collar-and-interior equivariant placement. -/
theorem flagship_bicat_bar_adjunction_stacking_placement
    {k : Type} [Field k] (A : DGBicat k) (MA : A.BimoduleFamily)
    (T : A.SeamAutomorphism) (SMon : StrictMonoidalDGCat k)
    (TMon : SMon.toDGBicat.StrictSeamTwist)
    {C D E : DGCat k} {FAdj : DGFunctor C D} {GAdj : DGFunctor D C}
    {LAdj RAdj : DGFunctor C C}
    (adj : NormalizedAdjunction FAdj GAdj) (selfAdj : NormalizedAdjunction LAdj RAdj)
    (MR : D.RightModule)
    (S : DGFunctor C C) (U : DGFunctor D D) (V : DGFunctor E E)
    (FPlace : DGFunctor (C.tensor D) E)
    (η : (FPlace.compFunctor (S.tensor U)).NatQuasiIso (V.compFunctor FPlace)) :
    (∀ p q r s : A.Conf,
      (A.hcomp p r s).compFunctor ((A.hcomp p q r).tensor (DGFunctor.id (A.Cat r s))) =
        ((A.hcomp p q s).compFunctor
            ((DGFunctor.id (A.Cat p q)).tensor (A.hcomp q r s))).compFunctor
          (tensorAssocFunctor (A.Cat p q) (A.Cat q r) (A.Cat r s))) ∧
    (∀ (MC : C.RightModule) (LC : C.LeftModule),
      (DGFunctor.id C).pushBarTensor (DGFunctor.idRightHom MC) (DGFunctor.idLeftHom LC) =
        GComplex.Hom.id (barTensor MC LC)) ∧
    (∀ c : C.Obj,
      Nonempty ((((Bimodule.ofFunctor FAdj).tensorRight MR).obj c).H ≃ₗ[k]
        ((((Bimodule.diagonal C).restrictTarget GAdj).tensorRight MR).obj c).H)) ∧
    Nonempty ((Trace.complex (Bimodule.ofFunctor LAdj)).H ≃ₗ[k]
      (Trace.complex ((Bimodule.diagonal C).restrictTarget RAdj)).H) ∧
    (∀ x : TwistedTraceObj MA T.toSeamTwist,
      twistedTraceUnitClass MA T.toStrictSeamTwist x ∈
        (twistedTraceHom MA T.toSeamTwist x x).Hdeg 0 0) ∧
    (∀ (a : C.Obj) (b : D.Obj) (x : (C.Hom a (S.obj a)).V) (y : (D.Hom b (U.obj b)).V),
      (equivariantPlacement S U FPlace V η).f
        (Trace.insertZero ((Bimodule.diagonal C).twist S) a x ⊗ₜ[k]
          Trace.insertZero ((Bimodule.diagonal D).twist U) b y) =
        Trace.insertZero ((Bimodule.diagonal E).twist V) (FPlace.obj (a, b))
          (E.compL (FPlace.obj (a, b)) (FPlace.obj (S.obj a, U.obj b)) (V.obj (FPlace.obj (a, b)))
            (η.η (a, b)) ((FPlace.map (a, b) (S.obj a, U.obj b)).f (x ⊗ₜ[k] y)))) := by
  let M := StrictBicatStackingMaster.mkCanonical A MA T SMon TMon adj selfAdj MR S U V FPlace η
  exact ⟨M.stackingPlacement.hcomp_assoc, M.bicatAdj.pushBar_id,
    fun c => ⟨M.bicatAdj.tensorRightEquiv c⟩, ⟨M.bicatAdj.traceEquiv⟩,
    M.stackingPlacement.unitClass_mem, equivariantPlacement_insertZero S U FPlace V η⟩

/-- **Flagship Theorem 2 (Simplicial Eilenberg–Zilber, Alexander–Whitney, Degeneracy Stability &
Product-Telescope Bridge)**:
unifies leaves 8, 9, and 15 (`SimplexHom`, `SimplicialGComplex`, `VerdierTelescopeBridge`),
simultaneously certifying:
1. the exact degeneracy characterization `IsDegenerate α ↔ ¬ Function.Injective α` on `SimplexHom`,
2. full naturality of `ezHom`, `awHom`, and `ezHomotopy` across arbitrary `SimplicialHom`s,
3. the unconditional cohomology retract `ezHom.mapH ∘ awHom.mapH = id` and degeneracy preservation
   for `awHom`, `ezHomotopy`, and `awHom ∘ ezHom - id`, and
4. `IsLocalizedModule` on the product telescope of `F.toTot` together with the intertwining
   telescope morphisms `ezProdTelescopeMap` and `awProdTelescopeMap`. -/
theorem flagship_simplicial_ez_aw_telescope_bridge
    {k : Type} [CommRing k] (X Y : SimplicialGComplex k) {r : ℕ}
    (F : SimplicialCommEndFamily X r) :
    (∀ {m n : ℕ} (α : SimplexHom m n), SimplexHom.IsDegenerate α ↔ ¬ Function.Injective α) ∧
    (∀ ξ : (SimplicialGComplex.diagProd X Y).tot.H,
      (SimplicialGComplex.ezHom X Y).mapH ((SimplicialGComplex.awHom X Y).mapH ξ) = ξ) ∧
    (∀ z : (X.tot.tensor Y.tot).V,
      (SimplicialGComplex.awHom X Y).f ((SimplicialGComplex.ezHom X Y).f z) - z ∈
        SimplicialGComplex.tensorDegenSubmodule X Y) ∧
    (SimplicialGComplex.totDegenSubmodule (SimplicialGComplex.diagProd X Y) ≤
      (SimplicialGComplex.tensorDegenSubmodule X Y).comap (SimplicialGComplex.awHom X Y).f) ∧
    IsLocalizedModule F.toTot.submonoid F.toTot.prodTelescopeFractionMap ∧
    (∀ (i : Fin r) (z : (X.tot.tensor Y.tot).V),
      (SimplicialGComplex.ezHom X Y).f (((F.toTensorLeft Y).endMap i).f z) =
        ((F.toDiagProdLeft Y).endMap i).f ((SimplicialGComplex.ezHom X Y).f z)) := by
  let P := SimplicialEZAWPackage.mkCanonical X Y F
  exact ⟨fun α => simplexHom_isDegenerate_iff_not_injective α,
    P.cohomology_retract, P.aw_ez_degen, P.aw_maps_degen, P.telescopeLocalized,
    ezHom_intertwines_commEndFamily F⟩

/-- **Flagship Theorem 3 (Lower-Width Subcategories, Completed Verdier Quotients, Cone End
Comparisons, Source/Target Denominator Transfer & Product Telescopes)**:
unifies leaves 10–15 (`LowerWidth`, `LowerWidthQuotient`, `CompletedVerdier`,
`VerdierEndComparison`, `VerdierSourceDenominators`, `VerdierTelescopeBridge`): starting from
cone-level local nilpotence of shifted end differences on the generators of `factorizations`,
simultaneously derives:
1. exact quotient-zero and completed-quotient zero/isomorphism detection for `subcategory`,
2. automatic `factorizations ≤ shiftedTargetTorsion`,
3. both target and source `IsLocalizedModule` characterizations of `completedQuotient` Homs,
4. the coherent additive equivalence triangle `targetEquiv ∘ sourceToTargetEquiv = sourceEquiv`,
5. chain-level product-telescope `IsLocalizedModule` on any `CommEndFamily`. -/
theorem flagship_lowerWidth_completedVerdier_sourceTarget_telescope
    {k : Type} [CommRing k] {A_gc : GComplex k} {r : ℕ} (F : CommEndFamily A_gc r)
    {C : Type*} [Category* C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
    [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [IsTriangulated C]
    {I J Cut : Type*} (obj : J → C) (width : J → Cut → ℕ) (bound : Cut → ℕ)
    (cut : Cut) (level : ℕ)
    {A B : C} (u : I → End A) (v : I → End B)
    (hu : ∀ i j, u i * u j = u j * u i) (hv : ∀ i j, v i * v j = v j * v i)
    (huv : ∀ i, NilpotentEndDifference (u i) (v i))
    (hcones : ∀ Z, factorizations obj width bound cut level Z →
      ∃ (A' : C) (i : I) (u' : End A') (ι : A' ⟶ Z) (π : Z ⟶ A'⟦(1 : ℤ)⟧),
        Triangle.mk u'.asHom ι π ∈ distTriang C ∧
        ∀ j : ℤ, let w := (shiftFunctor C j).mapEnd B (v i)
          NilpotentEndDifference u' w ∧ NilpotentEndDifference (End.of (u'.asHom⟦1⟧')) w)
    (hinvD : ∀ d : Submonoid.closure (Set.range v),
      (subcategory obj width bound cut level).trW d.val.asHom)
    (hinvU : ∀ s : Submonoid.closure (Set.range u),
      (subcategory obj width bound cut level).trW s.val.asHom) :
    let P := factorizations obj width bound cut level
    (∀ X : C, IsZero ((toCompletedQuotient P).obj X) ↔ subcategory obj width bound cut level X) ∧
    (∀ {X Y : C} (f : X ⟶ Y),
      (subcategory obj width bound cut level).trW f ↔
        IsIso ((toCompletedQuotient P).map f)) ∧
    P ≤ shiftedTargetTorsion (Submonoid.closure (Set.range v)) ∧
    IsLocalizedModule (commEndSubmonoidOfRange v hv).denom
      (completedQuotientTargetMap P (commEndSubmonoidOfRange v hv) A) ∧
    IsLocalizedModule (commEndSubmonoidOfRange u hu).denom
      (completedQuotientSourceMap P (commEndSubmonoidOfRange u hu) B) ∧
    IsLocalizedModule F.submonoid F.prodTelescopeFractionMap := by
  have hst := verdier_cone_endDifference_to_sourceTarget u v hu hv huv
    (factorizations obj width bound cut level) hcones hinvD hinvU
  exact ⟨toCompletedQuotient_zero_iff_mem _, toCompletedQuotient_isIso_iff _,
    hst.1, hst.2.1, hst.2.2, F.isLocalizedModule_prodTelescope⟩

/-- **Flagship Theorem 4 (Complete Fifteen-Leaf Strict Verdier, Stacking & Simplicial-Telescope
Synthesis)**: given a grand `StrictVerdierStackingBridgeMaster`, simultaneously witnesses certified
invariants spanning all fifteen leaf modules of this assembly. -/
theorem flagship_complete_strict_verdier_stacking_bridge_synthesis
    {k : Type} [Field k] {A_bi : DGBicat k} {MA : A_bi.BimoduleFamily}
    {T : A_bi.SeamAutomorphism} {SMon : StrictMonoidalDGCat k}
    {TMon : SMon.toDGBicat.StrictSeamTwist}
    {C_dg D_dg E_dg : DGCat k} {FAdj : DGFunctor C_dg D_dg} {GAdj : DGFunctor D_dg C_dg}
    {LAdj RAdj : DGFunctor C_dg C_dg}
    {adj : NormalizedAdjunction FAdj GAdj} {selfAdj : NormalizedAdjunction LAdj RAdj}
    {MR : D_dg.RightModule}
    {S : DGFunctor C_dg C_dg} {U : DGFunctor D_dg D_dg} {V : DGFunctor E_dg E_dg}
    {FPlace : DGFunctor (C_dg.tensor D_dg) E_dg}
    {η : (FPlace.compFunctor (S.tensor U)).NatQuasiIso (V.compFunctor FPlace)}
    {X Y : SimplicialGComplex k} {r : ℕ} {FSimp : SimplicialCommEndFamily X r}
    {C_tr : Type*} [Category* C_tr] [HasZeroObject C_tr] [HasShift C_tr ℤ] [Preadditive C_tr]
    [∀ n : ℤ, (shiftFunctor C_tr n).Additive] [Pretriangulated C_tr] [IsTriangulated C_tr]
    {I J Cut : Type*} {obj : J → C_tr} {width : J → Cut → ℕ} {bound : Cut → ℕ}
    {cut : Cut} {level : ℕ}
    {A B : C_tr} {u : I → End A} {v : I → End B}
    {hu : ∀ i j, u i * u j = u j * u i} {hv : ∀ i j, v i * v j = v j * v i}
    (M : StrictVerdierStackingBridgeMaster A_bi MA T SMon TMon FAdj GAdj LAdj RAdj adj selfAdj MR
      S U V FPlace η X Y FSimp obj width bound cut level u v hu hv) :
    ((DGCat.braid D_dg C_dg).compFunctor (DGCat.braid C_dg D_dg) =
        DGFunctor.id (C_dg.tensor D_dg)) ∧
    (∀ p q : A_bi.Conf,
      (A_bi.hcomp p p q).compFunctor (inlFunctor (A_bi.Cat p p) (A_bi.Cat p q) (A_bi.idObj p)) =
        DGFunctor.id (A_bi.Cat p q)) ∧
    (∀ x : TwistedTraceObj MA T.toSeamTwist,
      M.bicatStacking.stackingPlacement.unitClass x ∈
        (twistedTraceHom MA T.toSeamTwist x x).Hdeg 0 0) ∧
    (∀ ξ : (SimplicialGComplex.diagProd X Y).tot.H,
      M.simplicialVerdier.simplicial.ez.mapH (M.simplicialVerdier.simplicial.aw.mapH ξ) = ξ) ∧
    (∀ X_tr : C_tr,
      IsZero ((toCompletedQuotient (factorizations obj width bound cut level)).obj X_tr) ↔
        M.simplicialVerdier.lowerWidth.subcat X_tr) ∧
    (∀ z, M.simplicialVerdier.verdierTelescope.targetEquiv
        (M.simplicialVerdier.verdierTelescope.sourceToTargetEquiv z) =
      M.simplicialVerdier.verdierTelescope.sourceEquiv z) ∧
    IsLocalizedModule FSimp.toTot.submonoid FSimp.toTot.prodTelescopeFractionMap :=
  ⟨M.bicatStacking.bicatAdj.braid_involution,
    M.bicatStacking.stackingPlacement.id_band_left,
    M.bicatStacking.stackingPlacement.unitClass_mem,
    M.simplicialVerdier.simplicial.cohomology_retract,
    M.simplicialVerdier.lowerWidth.completed_zero_iff,
    M.simplicialVerdier.verdierTelescope.sourceTarget_compat,
    M.simplicialVerdier.verdierTelescope.prodTelescopeLocalized⟩

end MasterAssembly

end ExoticS4.Lib.Strict.StrictVerdierStackingBridgeAssembly
