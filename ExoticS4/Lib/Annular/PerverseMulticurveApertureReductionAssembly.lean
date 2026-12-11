module

public import ExoticS4.Lib.Annular.ConeBankFaces
public import ExoticS4.Lib.Annular.ExteriorConeReduction
public import ExoticS4.Lib.Annular.ExteriorSubstitutionFlag
public import ExoticS4.Lib.Annular.FibrewiseQuotient
public import ExoticS4.Lib.Annular.FiniteFiltration
public import ExoticS4.Lib.Annular.InputBoundary
public import ExoticS4.Lib.Annular.IntermediateStringCuts
public import ExoticS4.Lib.Annular.MovingApertureFamilies
public import ExoticS4.Lib.Annular.OppositeCoreCylinder
public import ExoticS4.Lib.Annular.OrdinaryProjectors
public import ExoticS4.Lib.Annular.PerverseDG
public import ExoticS4.Lib.Annular.PlacedMulticurve
public import ExoticS4.Lib.Annular.PortPotential
public import ExoticS4.Lib.Annular.PowerProjection
public import ExoticS4.Lib.Annular.ResolvedMulticurve

/-!
# Perverse dg Homs, exterior cone reductions, moving apertures & placed multicurves assembly

Pure-library assembly unifying 15 `ExoticS4.Lib.Annular.*` leaf modules across five bridged
sections:

1. **Perverse DG Homs, Power Projections, Ordinary Projectors & Finite Extension Filtrations**
   (`PerverseDG`, `PowerProjection`, `OrdinaryProjectors`, `FiniteFiltration`):
   Develops shift-translation isomorphisms and full `homOfZeroCycle` invertibility/idempotence
   calculus on `InternalTranslate`, bridges `PowerCutSupport` directly to `CohGE 0`, negative
   perverse exactness, and connective single-degree truncation, proves naturality of
   `powerProjection` and pullback-restriction compatibility of `WeightZeroAction.coefficient`,
   establishes the orthogonal `S² ⊕ Λ²` idempotent decomposition of `tensorPowerRep k 2 2` together
   with fixed-winding label orthogonality and scalarity, and proves tower closure, zero-detection,
   mono/epi reflection, and exact `finrank` additivity on `FiniteLabelClosure`.
2. **Exterior Cone Reductions, Cone Bank Faces, Substitution Flags & Fibrewise Quotients**
   (`ExteriorConeReduction`, `ConeBankFaces`, `ExteriorSubstitutionFlag`, `FibrewiseQuotient`):
   Establishes complement/normal projection calculus, composition of bigraded deformation retracts
   via `liftStep`, bilateral cone reduction combining `sourceCone` and `targetCone`, uniform
   square-zero nilpotence of reopened remainders, double-spectator foam matrix differentials and
   closed-middle bar face differences, functoriality, uniqueness, and additivity of
   `ExteriorFlag.realize`, and fibre bijections, chart restriction/transport, and path-lifting for
   `FibrewiseQuotient`.
3. **Moving Aperture Families, Input Boundary, String Cuts, Opposite Core Cylinder & Port
   Potentials** (`MovingApertureFamilies`, `InputBoundary`, `IntermediateStringCuts`,
   `OppositeCoreCylinder`, `PortPotential`):
   Develops full 2-variable functoriality of `MovingCover.chartAction` and cocycle laws for
   `recut`/`chartIso`, path-constancy and boundary-stratum obstruction for supported local input
   sections, refinement and levelwise/total quasi-isomorphism calculus for `IntermediateStringCuts`
   bridged with `ExteriorFlag.realize`, symmetry/scaling/opposite-sign Jacobian and
   rotating-aperture invariance of `OppositeCoreCylinder`, and linearity/conjugation/seam
   cancellation of `portPotential` across planar stacking.
4. **Resolved & Placed Annular Multicurves and Finite Foam Cone Transfer**
   (`ResolvedMulticurve`, `PlacedMulticurve`, bridged with `ConeBankFaces` and `FiniteFiltration`):
   Proves exclusive filled-hull ordering for puncture-enclosing Jordan curves, establishes subset,
   reindexing, singleton stability, and terminal parallel-core extraction for `MulticurveReduction`,
   monotonicity, reindexing, cone closure, and complex generation for `MulticurvePlacement`, and
   constructs the cross-leaf transfer from `Cx.FiniteWebCones` into `FiniteLabelClosure` carrying
   cohomological concentration, faithfulness, and finite-dimensional fibers onto every placed
   resolved annular multicurve.
5. **Master Grand-Unification Assembly**:
   Bundles all four pillar structures into `PerverseMulticurveApertureReductionMasterPackage` and
   proves end-to-end master coherence and cross-leaf pipeline theorems uniting all 15 leaf modules.
-/

@[expose] public noncomputable section

set_option maxSynthPendingDepth 16
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ExoticS4.Lib.Annular.PerverseMulticurveApertureReductionAssembly

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open ExoticS4 ExoticS4.DGCat ExoticS4.Annular
open scoped ZeroObject TensorProduct ComplexConjugate unitInterval Simplicial ContDiff

/-! ## Section 1: Perverse DG Homs, Power Projections, Ordinary Projectors & Finite Filtrations -/

section PerverseProjectionFiltration

section PerverseDGCalculus

variable {k : Type} [CommRing k] {C D E : DGCat k}

/-- Simultaneous internal translation preserves the underlying bidegree components of
`InternalTranslate.homCochain` (X 4325–4329). -/
theorem internalTranslate_component_shift (a b : C.Obj) (s t q n : ℤ) :
    InternalTranslate.component (⟨a, s + q⟩ : InternalTranslate C) ⟨b, t + q⟩ n =
      InternalTranslate.component (⟨a, s⟩ : InternalTranslate C) ⟨b, t⟩ n := by
  simp only [InternalTranslate.component, add_sub_add_right_eq_sub]

/-- Simultaneous internal translation scales the perverse differential in degree `n` by the parity
sign `q.negOnePow` (X 4325–4329). -/
theorem internalTranslate_differential_shift (a b : C.Obj) (s t q n : ℤ)
    (x : InternalTranslate.component (⟨a, s⟩ : InternalTranslate C) ⟨b, t⟩ n) :
    ((InternalTranslate.differential (⟨a, s + q⟩ : InternalTranslate C) ⟨b, t + q⟩ n
        ⟨x.val, by simpa only [internalTranslate_component_shift] using x.property⟩ :
        InternalTranslate.component (⟨a, s + q⟩ : InternalTranslate C) ⟨b, t + q⟩ (n + 1)) :
        (C.Hom a b).V) =
      q.negOnePow • ((InternalTranslate.differential (⟨a, s⟩ : InternalTranslate C) ⟨b, t⟩ n x :
        InternalTranslate.component (⟨a, s⟩ : InternalTranslate C) ⟨b, t⟩ (n + 1)) :
        (C.Hom a b).V) := by
  change (t + q).negOnePow • (C.Hom a b).d x.val =
    q.negOnePow • (t.negOnePow • (C.Hom a b).d x.val)
  rw [smul_smul, ← Int.negOnePow_add, add_comm]

/-- Simultaneous internal translation by `q` induces an explicit cochain isomorphism on perverse
Hom complexes, multiplying degree `n` by `(q * n).negOnePow` (X 4325–4329). -/
def internalTranslateShiftIso (a b : C.Obj) (s t q : ℤ) :
    InternalTranslate.homCochain (⟨a, s + q⟩ : InternalTranslate C) ⟨b, t + q⟩ ≅
      InternalTranslate.homCochain (⟨a, s⟩ : InternalTranslate C) ⟨b, t⟩ := by
  let Xq : InternalTranslate C := ⟨a, s + q⟩
  let Yq : InternalTranslate C := ⟨b, t + q⟩
  let X : InternalTranslate C := ⟨a, s⟩
  let Y : InternalTranslate C := ⟨b, t⟩
  have hcomp (n : ℤ) : InternalTranslate.component Xq Yq n = InternalTranslate.component X Y n :=
    internalTranslate_component_shift a b s t q n
  have hsq (n : ℤ) (v : (C.Hom a b).V) :
      (q * n).negOnePow • ((q * n).negOnePow • v) = v := by
    rw [smul_smul, ← Int.negOnePow_add, Int.negOnePow_even _ ⟨q * n, by ring⟩, one_smul]
  let e (n : ℤ) :
      ModuleCat.of k (InternalTranslate.component Xq Yq n) ≅
        ModuleCat.of k (InternalTranslate.component X Y n) :=
    LinearEquiv.toModuleIso
      { toFun := fun x => (q * n).negOnePow • ⟨x.val, (hcomp n) ▸ x.property⟩
        invFun := fun y => (q * n).negOnePow • ⟨y.val, (hcomp n).symm ▸ y.property⟩
        map_add' := fun x y => by
          apply Subtype.ext
          change (q * n).negOnePow • (x.val + y.val) =
            (q * n).negOnePow • x.val + (q * n).negOnePow • y.val
          exact smul_add _ _ _
        map_smul' := fun r x => by
          apply Subtype.ext
          change (q * n).negOnePow • (r • x.val) = r • ((q * n).negOnePow • x.val)
          exact smul_comm _ _ _
        left_inv := fun x => Subtype.ext (hsq n x.val)
        right_inv := fun y => Subtype.ext (hsq n y.val) }
  refine HomologicalComplex.Hom.isoOfComponents (fun n => e n) (fun n m hnm => ?_)
  have hm : m = n + 1 := by simpa only [ComplexShape.up_Rel] using hnm.symm
  subst hm
  ext x
  apply Subtype.ext
  have hd_l : ((InternalTranslate.homCochain Xq Yq).d n (n + 1)).hom x =
      InternalTranslate.differential Xq Yq n x := by
    simp only [InternalTranslate.homCochain, CochainComplex.of_d, ModuleCat.hom_ofHom]
  have hd_r : ((InternalTranslate.homCochain X Y).d n (n + 1)).hom ((e n).hom.hom x) =
      InternalTranslate.differential X Y n ((e n).hom.hom x) := by
    simp only [InternalTranslate.homCochain, CochainComplex.of_d, ModuleCat.hom_ofHom]
  change (((InternalTranslate.homCochain X Y).d n (n + 1)).hom ((e n).hom.hom x)).val =
    ((e (n + 1)).hom.hom (((InternalTranslate.homCochain Xq Yq).d n (n + 1)).hom x)).val
  rw [hd_l, hd_r]
  change t.negOnePow • (C.Hom a b).d ((q * n).negOnePow • x.val) =
    (q * (n + 1)).negOnePow • ((t + q).negOnePow • (C.Hom a b).d x.val)
  have hd : (C.Hom a b).d ((q * n).negOnePow • x.val) =
      (q * n).negOnePow • (C.Hom a b).d x.val := by
    simp only [Units.smul_def, map_zsmul]
  rw [hd, smul_smul, smul_smul, ← Int.negOnePow_add, ← Int.negOnePow_add]
  exact congrArg (· • (C.Hom a b).d x.val) ((Int.negOnePow_eq_iff _ _).mpr ⟨-q, by ring⟩)

/-- Under diagonal non-negative cohomology, the perverse Hom cochain complex is cohomologically
concentrated in non-negative degrees (X 4325–4327). -/
theorem homCochain_isGE_zero_of_cohGE (X Y : InternalTranslate C)
    (h : (C.Hom X.base Y.base).CohGE 0) :
    (InternalTranslate.homCochain X Y).IsGE 0 :=
  ((InternalTranslate.homCochain X Y).isGE_iff 0).mpr fun _ hn =>
    InternalTranslate.homCochain_exactAt_of_cohGE X Y h hn

/-- Exactness of perverse Hom cochain complexes is invariant under simultaneous internal
translation. -/
theorem homCochain_exactAt_shift_iff (a b : C.Obj) (s t q n : ℤ) :
    (InternalTranslate.homCochain (⟨a, s + q⟩ : InternalTranslate C) ⟨b, t + q⟩).ExactAt n ↔
      (InternalTranslate.homCochain (⟨a, s⟩ : InternalTranslate C) ⟨b, t⟩).ExactAt n :=
  exactAt_iff_of_quasiIsoAt (internalTranslateShiftIso a b s t q).hom n

/-- Under diagonal non-negative cohomology, the connective truncation map `πTruncGE 0` of
`(homCochain X Y).truncLE 0` is a quasi-isomorphism onto a complex strictly supported in degree
zero. -/
theorem connectiveHom_quasiIso_and_support (X Y : InternalTranslate C)
    (h : (C.Hom X.base Y.base).CohGE 0) :
    QuasiIso (((InternalTranslate.homCochain X Y).truncLE 0).πTruncGE 0) ∧
      ∀ n : ℤ, n ≠ 0 →
        IsZero ((((InternalTranslate.homCochain X Y).truncLE 0).truncGE 0).X n) := by
  obtain ⟨hq, hge, hle⟩ := InternalTranslate.connectiveHom_singleDegree X Y h
  refine ⟨hq, fun n hn => ?_⟩
  rcases lt_or_gt_of_ne hn with hlt | hgt
  · exact (((InternalTranslate.homCochain X Y).truncLE 0).truncGE 0).isZero_of_isStrictlyGE 0 n hlt
  · exact (((InternalTranslate.homCochain X Y).truncLE 0).truncGE 0).isZero_of_isStrictlyLE 0 n hgt

/-- Right identity absorption for `homOfZeroCycle` via `C.compL`. -/
theorem homOfZeroCycle_comp_id {a b : C.Obj} (x : (C.Hom a b).V)
    (hx : (C.Hom a b).d x = 0) (hxd : x ∈ (C.Hom a b).deg 0 0) (q : ℤ) :
    InternalTranslate.homOfZeroCycle x hx hxd q ≫
        InternalTranslate.homOfZeroCycle (C.id b) (C.id_closed b) (C.id_deg b) q =
      InternalTranslate.homOfZeroCycle x hx hxd q := by
  rw [InternalTranslate.homOfZeroCycle_id, Category.comp_id]

/-- Left identity absorption for `homOfZeroCycle` via `C.compL`. -/
theorem homOfZeroCycle_id_comp {a b : C.Obj} (x : (C.Hom a b).V)
    (hx : (C.Hom a b).d x = 0) (hxd : x ∈ (C.Hom a b).deg 0 0) (q : ℤ) :
    InternalTranslate.homOfZeroCycle (C.id a) (C.id_closed a) (C.id_deg a) q ≫
        InternalTranslate.homOfZeroCycle x hx hxd q =
      InternalTranslate.homOfZeroCycle x hx hxd q := by
  rw [InternalTranslate.homOfZeroCycle_id, Category.id_comp]

/-- A bidegree-`(0, 0)` cycle whose square is cohomologous to itself induces an idempotent
endomorphism in the translated dg homotopy category at every internal translate `q`. -/
theorem homOfZeroCycle_idempotent {a : C.Obj} {x : (C.Hom a a).V}
    (hx : (C.Hom a a).d x = 0) (hxd : x ∈ (C.Hom a a).deg 0 0)
    (hidem : (C.Hom a a).cls (C.compL a a a x x) (by simp [C.d_compL, hx]) =
      (C.Hom a a).cls x hx) (q : ℤ) :
    InternalTranslate.homOfZeroCycle x hx hxd q ≫
        InternalTranslate.homOfZeroCycle x hx hxd q =
      InternalTranslate.homOfZeroCycle x hx hxd q := by
  rw [InternalTranslate.homOfZeroCycle_comp]
  exact InternalTranslate.homOfZeroCycle_congr _ hx _ hxd hidem q

/-- A bidegree-`(0, 0)` cycle with a two-sided inverse up to coboundary induces an explicit
isomorphism in the translated dg homotopy category at every internal translate `q`. -/
def homOfZeroCycleIsoOfChainInv {a b : C.Obj} {x : (C.Hom a b).V} {y : (C.Hom b a).V}
    (hx : (C.Hom a b).d x = 0) (hy : (C.Hom b a).d y = 0)
    (hxd : x ∈ (C.Hom a b).deg 0 0) (hyd : y ∈ (C.Hom b a).deg 0 0)
    (hxy : (C.Hom a a).cls (C.compL a b a y x) (by simp [C.d_compL, hx, hy]) =
      (C.Hom a a).cls (C.id a) (C.id_closed a))
    (hyx : (C.Hom b b).cls (C.compL b a b x y) (by simp [C.d_compL, hx, hy]) =
      (C.Hom b b).cls (C.id b) (C.id_closed b)) (q : ℤ) :
    TauCeti.DGHomotopyCategory.of k (⟨a, q⟩ : InternalTranslate C) ≅
      TauCeti.DGHomotopyCategory.of k (⟨b, q⟩ : InternalTranslate C) where
  hom := InternalTranslate.homOfZeroCycle x hx hxd q
  inv := InternalTranslate.homOfZeroCycle y hy hyd q
  hom_inv_id := by
    rw [InternalTranslate.homOfZeroCycle_comp,
      InternalTranslate.homOfZeroCycle_congr _ (C.id_closed a) _ (C.id_deg a) hxy q,
      InternalTranslate.homOfZeroCycle_id]
  inv_hom_id := by
    rw [InternalTranslate.homOfZeroCycle_comp,
      InternalTranslate.homOfZeroCycle_congr _ (C.id_closed b) _ (C.id_deg b) hyx q,
      InternalTranslate.homOfZeroCycle_id]

/-- Strict dg functors preserve the invertibility of any bidegree-`(0, 0)` cycle that admits a
two-sided inverse up to coboundary (F 3151–3158). -/
theorem perverseFunctor_map_homOfZeroCycle_isIso_of_chainInv (F : DGFunctor C D)
    {a b : C.Obj} {x : (C.Hom a b).V} {y : (C.Hom b a).V}
    (hx : (C.Hom a b).d x = 0) (hy : (C.Hom b a).d y = 0)
    (hxd : x ∈ (C.Hom a b).deg 0 0) (hyd : y ∈ (C.Hom b a).deg 0 0)
    (hxy : (C.Hom a a).cls (C.compL a b a y x) (by simp [C.d_compL, hx, hy]) =
      (C.Hom a a).cls (C.id a) (C.id_closed a))
    (hyx : (C.Hom b b).cls (C.compL b a b x y) (by simp [C.d_compL, hx, hy]) =
      (C.Hom b b).cls (C.id b) (C.id_closed b)) (q : ℤ) :
    IsIso (F.perverseFunctor.mapDGHomotopyCategory.map
      (InternalTranslate.homOfZeroCycle x hx hxd q)) := by
  have : IsIso (InternalTranslate.homOfZeroCycle x hx hxd q) :=
    (homOfZeroCycleIsoOfChainInv hx hy hxd hyd hxy hyx q).isIso_hom
  exact Functor.map_isIso F.perverseFunctor.mapDGHomotopyCategory _

/-- Composition of strict dg functors agrees on objects of the perverse translated model. -/
theorem perverseFunctor_comp_obj (F : DGFunctor C D) (G : DGFunctor D E)
    (X : InternalTranslate C) :
    (F.comp G).perverseFunctor.obj X = G.perverseFunctor.obj (F.perverseFunctor.obj X) := by
  rw [DGFunctor.perverseFunctor_obj, DGFunctor.perverseFunctor_obj, DGFunctor.perverseFunctor_obj]
  rfl

/-- The enriched Hom complex of the translated dg category coincides with `homCochain` and is
preserved by simultaneous internal translation up to explicit cochain isomorphism. -/
def dgHomComplexShiftIso (a b : C.Obj) (s t q : ℤ) :
    TauCeti.dgHomComplex k (⟨a, s + q⟩ : InternalTranslate C) ⟨b, t + q⟩ ≅
      TauCeti.dgHomComplex k (⟨a, s⟩ : InternalTranslate C) ⟨b, t⟩ :=
  (eqToIso (InternalTranslate.dgHomComplex_eq _ _)) ≪≫
    internalTranslateShiftIso a b s t q ≪≫
    (eqToIso (InternalTranslate.dgHomComplex_eq _ _)).symm

end PerverseDGCalculus

section PowerProjectionAndPerverseBridge

variable {k : Type} [CommRing k] {C D : DGCat k}

/-- On a power cut, all positive homological degree chains vanish (X 3934–3938). -/
theorem powerCutSupport_deg_eq_bot_of_pos (support : PowerCutSupport C)
    (a b : C.Obj) {h q : ℤ} (hh : 0 < h) :
    (C.Hom a b).deg h q = ⊥ :=
  support a b h q (Or.inl hh)

/-- On a power cut, all negative perverse-degree chains vanish (X 3934–3938). -/
theorem powerCutSupport_deg_eq_bot_of_total_neg (support : PowerCutSupport C)
    (a b : C.Obj) {h q : ℤ} (htot : h + q < 0) :
    (C.Hom a b).deg h q = ⊥ :=
  support a b h q (Or.inr htot)

/-- On a power cut, every bidegree-`(0, 0)` arrow is automatically a cycle (X 3934–3938). -/
theorem powerCutSupport_deg_zero_closed (support : PowerCutSupport C)
    {a b : C.Obj} {x : (C.Hom a b).V} (hx : x ∈ (C.Hom a b).deg 0 0) :
    (C.Hom a b).d x = 0 :=
  (support a b 1 0 (Or.inl (by decide))).le ((C.Hom a b).d_deg 0 0 x hx)

/-- On a power cut, bidegree `(-1, 0)` vanishes so no nonzero `(0, 0)` cycle can be a boundary. -/
theorem powerCutSupport_deg_neg_one_zero_eq_bot (support : PowerCutSupport C) (a b : C.Obj) :
    (C.Hom a b).deg (-1) 0 = ⊥ :=
  support a b (-1) 0 (Or.inr (by decide))

/-- On a power cut, distinct bidegree-`(0, 0)` chains represent distinct cohomology classes. -/
theorem powerCutSupport_cls_deg_zero_injective (support : PowerCutSupport C)
    {a b : C.Obj} {x y : (C.Hom a b).V}
    (hx : x ∈ (C.Hom a b).deg 0 0) (hy : y ∈ (C.Hom a b).deg 0 0)
    (hcls : (C.Hom a b).cls x (powerCutSupport_deg_zero_closed support hx) =
      (C.Hom a b).cls y (powerCutSupport_deg_zero_closed support hy)) :
    x = y := by
  obtain ⟨z, hz⟩ := (Submodule.Quotient.eq _).mp hcls
  obtain ⟨l, hl, hdl⟩ :=
    (C.Hom a b).exists_primitive_of_mem_deg (Submodule.sub_mem _ hx hy) z hz
  have hl0 : l = 0 := by
    rw [show (0 : ℤ) - 1 = -1 by decide, powerCutSupport_deg_neg_one_zero_eq_bot support a b,
      Submodule.mem_bot] at hl
    exact hl
  have hsub : x - y = 0 := hdl.symm.trans (by rw [hl0, map_zero])
  exact sub_eq_zero.mp hsub

/-- Cross-leaf bridge (`PowerProjection` → `PerverseDG`): a `PowerCutSupport` bound on `C`
implies diagonal non-negative cohomology `(C.Hom a b).CohGE 0` on every Hom complex of `C`. -/
theorem powerCutSupport_cohGE_zero (support : PowerCutSupport C) (a b : C.Obj) :
    (C.Hom a b).CohGE 0 := by
  intro m hm
  rw [GComplex.Hδ, iSup_eq_bot]
  intro h
  rw [eq_bot_iff]
  intro ξ hξ
  obtain ⟨x, hd, hx, rfl⟩ := (C.Hom a b).exists_cls_of_mem_Hdeg hξ
  have hx0 : x = 0 := by
    have hbot : (C.Hom a b).deg h (m - h) = ⊥ :=
      support a b h (m - h) (Or.inr (by omega))
    rwa [hbot, Submodule.mem_bot] at hx
  subst hx0
  rw [Submodule.mem_bot]
  exact ((C.Hom a b).cls_eq_zero_iff_exists 0 hd).mpr ⟨0, map_zero _⟩

/-- Cross-leaf bridge (`PowerProjection` → `PerverseDG`): under `PowerCutSupport C`, every
perverse Hom cochain complex `homCochain X Y` is exact in all negative perverse degrees. -/
theorem powerCutSupport_homCochain_exactAt_neg (support : PowerCutSupport C)
    (X Y : InternalTranslate C) {n : ℤ} (hn : n < 0) :
    (InternalTranslate.homCochain X Y).ExactAt n :=
  InternalTranslate.homCochain_exactAt_of_cohGE X Y
    (powerCutSupport_cohGE_zero support X.base Y.base) hn

/-- Cross-leaf bridge (`PowerProjection` → `PerverseDG`): under `PowerCutSupport C`, the good
connective truncation of every perverse Hom cochain complex is quasi-isomorphic to a complex
strictly supported in degree zero. -/
theorem powerCutSupport_connectiveHom_singleDegree (support : PowerCutSupport C)
    (X Y : InternalTranslate C) :
    let T := (InternalTranslate.homCochain X Y).truncLE 0
    QuasiIso (T.πTruncGE 0) ∧
      (T.truncGE 0).IsStrictlyGE 0 ∧ (T.truncGE 0).IsStrictlyLE 0 :=
  InternalTranslate.connectiveHom_singleDegree X Y
    (powerCutSupport_cohGE_zero support X.base Y.base)

/-- Applying `powerProjection` fixes every bidegree-`(0, 0)` chain. -/
theorem powerProjection_map_of_mem_deg_zero (support : PowerCutSupport C)
    {a b : C.Obj} {x : (C.Hom a b).V} (hx : x ∈ (C.Hom a b).deg 0 0) :
    ((powerProjection support).map a b).f x = x :=
  (C.Hom a b).proj_of_mem (0, 0) hx

/-- Applying `powerProjection` annihilates every homogeneous chain of bidegree `(h, q) ≠ (0, 0)`. -/
theorem powerProjection_map_of_mem_deg_ne (support : PowerCutSupport C)
    {a b : C.Obj} {h q : ℤ} (hne : (h, q) ≠ ((0, 0) : ℤ × ℤ))
    {x : (C.Hom a b).V} (hx : x ∈ (C.Hom a b).deg h q) :
    ((powerProjection support).map a b).f x = 0 :=
  (C.Hom a b).proj_of_mem_ne hne hx

/-- Naturality of `powerProjection` with respect to every strict dg functor `F : DGFunctor C D`
between power-cut dg categories. -/
theorem powerProjection_natural (supportC : PowerCutSupport C) (supportD : PowerCutSupport D)
    (F : DGFunctor C D) (a b : C.Obj) (x : (C.Hom a b).V) :
    ((F.comp (powerProjection supportD)).map a b).f x =
      (((powerProjection supportC).comp F).map a b).f x := by
  change (D.Hom (F.obj a) (F.obj b)).proj (0, 0) ((F.map a b).f x) =
    (F.map a b).f ((C.Hom a b).proj (0, 0) x)
  exact ((F.map a b).proj_apply (0, 0) x).symm

/-- Cross-leaf bridge (`PowerProjection` ↔ `PerverseDG`): if a bidegree-`(0, 0)` arrow on a power
cut is invertible in the translated dg homotopy category, its image under `(powerProjection
support).perverseFunctor` remains an isomorphism at every common translate `q`. -/
theorem powerProjection_perverseFunctor_map_homOfZeroCycle_isIso (support : PowerCutSupport C)
    {a b : C.Obj} (x : (C.Hom a b).V) (hx : x ∈ (C.Hom a b).deg 0 0) (q : ℤ)
    (hiso : IsIso (InternalTranslate.homOfZeroCycle x
      (powerCutSupport_deg_zero_closed support hx) hx q)) :
    IsIso ((powerProjection support).perverseFunctor.mapDGHomotopyCategory.map
      (InternalTranslate.homOfZeroCycle x (powerCutSupport_deg_zero_closed support hx) hx q)) := by
  apply DGFunctor.perverseFunctor_map_homOfZeroCycle_isIso (powerProjection support) x
    (powerCutSupport_deg_zero_closed support hx) hx q
  have hpx : ((powerProjection support).map a b).f x = x :=
    powerProjection_map_of_mem_deg_zero support hx
  have heq : InternalTranslate.homOfZeroCycle (((powerProjection support).map a b).f x)
      ((((powerProjection support).map a b).comm_apply x).symm.trans
        (by rw [powerCutSupport_deg_zero_closed support hx, map_zero]))
      (((powerProjection support).map a b).deg_le _ _ hx) q =
      InternalTranslate.homOfZeroCycle x (powerCutSupport_deg_zero_closed support hx) hx q :=
    InternalTranslate.homOfZeroCycle_congr _ _ _ _
      ((C.Hom a b).cls_eq_of_sub_eq_d _ _ 0 (by rw [map_zero, hpx, sub_self])) q
  exact heq.symm ▸ hiso

/-- Cross-leaf bridge (`PowerProjection` ↔ `PerverseDG`): `powerProjection` annihilates every
perverse Hom component between objects with distinct internal translates. -/
theorem powerProjection_kills_nonzero_shift (support : PowerCutSupport C)
    {X Y : InternalTranslate C} (hne : X.shift ≠ Y.shift) (n : ℤ)
    (x : InternalTranslate.component X Y n) :
    ((powerProjection support).map X.base Y.base).f x.val = 0 := by
  apply powerProjection_map_of_mem_deg_ne support _ x.property
  intro h
  exact hne (sub_eq_zero.mp (congrArg Prod.snd h))

/-- `WeightZeroAction.onArrow` evaluates directly via `ρ.act` on bidegree-`(0, 0)` arrows. -/
theorem weightZeroAction_onArrow_of_mem_deg_zero (ρ : WeightZeroAction C)
    {a b : C.Obj} {x : (C.Hom a b).V} (hx : x ∈ (C.Hom a b).deg 0 0) :
    ρ.onArrow a b x = ρ.act a b ⟨x, hx⟩ := by
  simp only [WeightZeroAction.onArrow, LinearMap.comp_apply]
  congr 1
  exact Subtype.ext ((C.Hom a b).proj_of_mem (0, 0) hx)

/-- `WeightZeroAction.onArrow` vanishes on homogeneous arrows outside bidegree `(0, 0)`. -/
theorem weightZeroAction_onArrow_of_mem_deg_ne (ρ : WeightZeroAction C)
    {a b : C.Obj} {h q : ℤ} (hne : (h, q) ≠ ((0, 0) : ℤ × ℤ))
    {x : (C.Hom a b).V} (hx : x ∈ (C.Hom a b).deg h q) :
    ρ.onArrow a b x = 0 := by
  simp only [WeightZeroAction.onArrow, LinearMap.comp_apply]
  have hp : ((C.Hom a b).proj (0, 0)).codRestrict _ ((C.Hom a b).proj_mem (0, 0)) x = 0 :=
    Subtype.ext ((C.Hom a b).proj_of_mem_ne hne hx)
  rw [hp, map_zero]

/-- `WeightZeroAction.onArrow` is invariant under pre-application of `powerProjection`. -/
theorem weightZeroAction_onArrow_comp_powerProjection (support : PowerCutSupport C)
    (ρ : WeightZeroAction C) (a b : C.Obj) (x : (C.Hom a b).V) :
    ρ.onArrow a b (((powerProjection support).map a b).f x) = ρ.onArrow a b x := by
  simp only [WeightZeroAction.onArrow, LinearMap.comp_apply]
  congr 1
  exact Subtype.ext (powerProjection_idempotent support a b x)

/-- `WeightZeroAction.onArrow` sends every identity arrow to the identity linear map. -/
theorem weightZeroAction_onArrow_id (ρ : WeightZeroAction C) (a : C.Obj) (v : ρ.space a) :
    ρ.onArrow a a (C.id a) v = v := by
  rw [weightZeroAction_onArrow_of_mem_deg_zero ρ (C.id_deg a)]
  exact ρ.unit a v

/-- `WeightZeroAction.onArrow` is functorial on compositions of arrows under `PowerCutSupport`. -/
theorem weightZeroAction_onArrow_comp (support : PowerCutSupport C)
    (ρ : WeightZeroAction C) {a b c : C.Obj} (f : (C.Hom a b).V) (g : (C.Hom b c).V)
    (v : ρ.space a) :
    ρ.onArrow b c g (ρ.onArrow a b f v) = ρ.onArrow a c (C.compL a b c g f) v := by
  have h := ρ.comp a b c
    ⟨(C.Hom a b).proj (0, 0) f, (C.Hom a b).proj_mem (0, 0) f⟩
    ⟨(C.Hom b c).proj (0, 0) g, (C.Hom b c).proj_mem (0, 0) g⟩ v
  refine h.trans ?_
  have hcomp := (powerProjection support).map_comp a b c f g
  rw [← C.compL_apply, ← C.compL_apply] at hcomp
  exact congrArg (fun z => ρ.act a c z v) (Subtype.ext hcomp.symm)

/-- Pull back a `WeightZeroAction` along any strict dg functor `F : DGFunctor C D`. -/
def weightZeroActionPullback (F : DGFunctor C D) (ρ : WeightZeroAction D) :
    WeightZeroAction C where
  space a := ρ.space (F.obj a)
  act a b :=
    (ρ.act (F.obj a) (F.obj b)).comp ((F.map a b).f.restrict fun _ hx => (F.map a b).deg_le 0 0 hx)
  unit a x := by
    change ρ.act (F.obj a) (F.obj a) ⟨(F.map a a).f (C.id a), _⟩ x = x
    exact (congrArg (fun z => ρ.act (F.obj a) (F.obj a) z x)
      (Subtype.ext (F.map_id a))).trans (ρ.unit (F.obj a) x)
  comp a b c f g x := by
    change ρ.act (F.obj b) (F.obj c) _ (ρ.act (F.obj a) (F.obj b) _ x) =
      ρ.act (F.obj a) (F.obj c) _ x
    refine (ρ.comp (F.obj a) (F.obj b) (F.obj c) _ _ x).trans ?_
    have hcomp := F.map_comp a b c f.val g.val
    rw [← C.compL_apply, ← D.compL_apply] at hcomp
    exact congrArg (fun z => ρ.act (F.obj a) (F.obj c) z x) (Subtype.ext hcomp.symm)

/-- Pulling back a `WeightZeroAction` along `F` agrees strictly with restricting its left dg
coefficient module `ρ.coefficient` along `F`. -/
theorem weightZeroActionPullback_coefficient_act (supportC : PowerCutSupport C)
    (supportD : PowerCutSupport D) (F : DGFunctor C D) (ρ : WeightZeroAction D)
    (a b : C.Obj) (f : (C.Hom a b).V) (x : ρ.space (F.obj a)) :
    (((weightZeroActionPullback F ρ).coefficient supportC).act a b).f (f ⊗ₜ[k] x) =
      ((F.restrictLeft (ρ.coefficient supportD)).act a b).f (f ⊗ₜ[k] x) := by
  change TensorProduct.lift ((weightZeroActionPullback F ρ).onArrow a b) (f ⊗ₜ[k] x) =
    TensorProduct.lift (ρ.onArrow (F.obj a) (F.obj b)) ((F.map a b).f f ⊗ₜ[k] x)
  erw [TensorProduct.lift.tmul, TensorProduct.lift.tmul]
  exact congrArg (fun z => ρ.act (F.obj a) (F.obj b) z x)
    (Subtype.ext ((F.map a b).proj_apply (0, 0) f))

end PowerProjectionAndPerverseBridge

section OrdinaryProjectorCalculus

open TauCeti Matrix Representation MvPolynomial

variable {k : Type} [Field k]

section GeneralSplittings

variable {G U V W : Type} [Monoid G] [AddCommGroup U] [Module k U]
  [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]

/-- The projector of an ordinary splitting fixes every included element. -/
theorem splitting_projector_incl {L : Representation k G V} {P : Representation k G W}
    (s : Ordinary.Splitting L P) (v : V) :
    s.projector (s.incl v) = s.incl v := by
  rw [Ordinary.Splitting.projector_apply]
  exact congrArg s.incl (s.split v)

/-- Projecting after applying `s.projector` recovers `s.proj`. -/
theorem splitting_proj_projector {L : Representation k G V} {P : Representation k G W}
    (s : Ordinary.Splitting L P) (x : W) :
    s.proj (s.projector x) = s.proj x := by
  rw [Ordinary.Splitting.projector_apply]
  exact s.split (s.proj x)

/-- Every value of `s.projector` lies in the range of `s.projector`, and conversely every element
in the range is fixed by `s.projector`. -/
theorem splitting_mem_range_iff_fixed {L : Representation k G V} {P : Representation k G W}
    (s : Ordinary.Splitting L P) (x : W) :
    x ∈ LinearMap.range s.projector.toLinearMap ↔ s.projector x = x := by
  constructor
  · rintro ⟨y, rfl⟩
    exact s.idempotent y
  · intro hx
    exact ⟨x, hx⟩

/-- Composing two ordinary splittings `L ↪ M` and `M ↪ P` yields a splitting `L ↪ P`. -/
def splittingComp {L : Representation k G U} {M : Representation k G V}
    {P : Representation k G W}
    (s₁ : Ordinary.Splitting L M) (s₂ : Ordinary.Splitting M P) :
    Ordinary.Splitting L P where
  incl := s₂.incl.comp s₁.incl
  proj := s₁.proj.comp s₂.proj
  split u := by
    change s₁.proj (s₂.proj (s₂.incl (s₁.incl u))) = u
    rw [s₂.split, s₁.split]

/-- The projector of a composite splitting factors through the outer inclusion and projection. -/
theorem splittingComp_projector {L : Representation k G U} {M : Representation k G V}
    {P : Representation k G W}
    (s₁ : Ordinary.Splitting L M) (s₂ : Ordinary.Splitting M P) (x : W) :
    (splittingComp s₁ s₂).projector x = s₂.incl (s₁.projector (s₂.proj x)) := by
  rw [Ordinary.Splitting.projector_apply, Ordinary.Splitting.projector_apply]
  rfl

/-- Twisting an ordinary splitting preserves idempotence of its projector. -/
theorem splitting_twist_idempotent {L : Representation k G V} {P : Representation k G W}
    (s : Ordinary.Splitting L P) (χ : G →* kˣ) (x : W) :
    (s.twist χ).projector ((s.twist χ).projector x) = (s.twist χ).projector x :=
  (s.twist χ).idempotent x

end GeneralSplittings

section CharacteristicZeroLabels

variable [CharZero k]

/-- The ordinary label projector on `tensorPowerRep k 2 n` is independent of the determinant
twist `t : ℤ` as a linear map on underlying tensors (X 3962–3975). -/
theorem labelSplitting_projector_indep_twist (n : ℕ) (s t : ℤ) (x) :
    (Ordinary.labelSplitting k n s).projector x = (Ordinary.labelSplitting k n t).projector x := by
  rw [Ordinary.label_projector, Ordinary.label_projector]

/-- For `n = 0`, the symmetric-power label projector is the identity operator on the empty tensor
power. -/
theorem labelSplitting_zero_projector (t : ℤ) (x) :
    (Ordinary.labelSplitting k 0 t).projector x = x := by
  rw [Ordinary.label_projector]
  have huniv : (Finset.univ : Finset (Equiv.Perm (Fin 0))) = {1} :=
    Finset.ext fun τ => by
      simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      exact Subsingleton.elim τ 1
  rw [huniv, Finset.sum_singleton, Nat.factorial_zero, Nat.cast_one, inv_one, one_smul]
  change PiTensorProduct.reindex k (fun _ : Fin 0 => Fin 2 → k) (Equiv.refl (Fin 0)) x = x
  simp only [PiTensorProduct.reindex_refl, LinearEquiv.refl_apply]

/-- On `tensorPowerRep k 2 2`, the symmetric label projector `S²` and the determinant exterior
projector `Λ²` sum to the identity operator (X 1770–1806, 3962–3976). -/
theorem sym_add_det_projector_eq_id (x) :
    (Ordinary.labelSplitting k 2 0).projector x + (Ordinary.determinantSplitting k).projector x =
      x := by
  rw [Ordinary.label_projector, Ordinary.determinant_projector]
  have h2 : (2 : ℕ).factorial = 2 := by decide
  rw [h2, Nat.cast_ofNat]
  let swap : Equiv.Perm (Fin 2) := Equiv.swap 0 1
  have huniv : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, swap} :=
    Finset.ext fun τ => by
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      by_cases h0 : τ 0 = 0
      · left
        refine Equiv.ext fun i => ?_
        fin_cases i
        · exact h0
        · have h1 : (τ 1).val ≠ (τ 0).val := fun h =>
            (τ.injective.ne (by decide : (1 : Fin 2) ≠ 0)) (Fin.ext h)
          rw [h0] at h1
          exact Fin.ext (by have := (τ 1).isLt; change (τ 1).val = 1; omega)
      · right
        have h0' : τ 0 = 1 := Fin.ext (by
          have hne0 : (τ 0).val ≠ 0 := fun h => h0 (Fin.ext h)
          have := (τ 0).isLt
          omega)
        refine Equiv.ext fun i => ?_
        fin_cases i
        · exact h0'
        · have h1 : (τ 1).val ≠ (τ 0).val := fun h =>
            (τ.injective.ne (by decide : (1 : Fin 2) ≠ 0)) (Fin.ext h)
          rw [h0'] at h1
          exact Fin.ext (by have := (τ 1).isLt; change (τ 1).val = 0; omega)
  have hne : (1 : Equiv.Perm (Fin 2)) ≠ swap := by decide
  have hsign1 : Equiv.Perm.sign (1 : Equiv.Perm (Fin 2)) = 1 := map_one _
  have hsignSwap : Equiv.Perm.sign swap = -1 := Equiv.Perm.sign_swap (by decide)
  rw [huniv, Finset.sum_pair hne, LinearMap.sum_apply, Finset.sum_pair hne]
  simp only [hsign1, hsignSwap, Units.val_one, Units.val_neg,
    one_zsmul, neg_zsmul, LinearMap.neg_apply, LinearEquiv.coe_toLinearMap]
  have h1 : PiTensorProduct.reindex k (fun _ : Fin 2 => Fin 2 → k) (1 : Equiv.Perm (Fin 2)) x =
      x := by
    change PiTensorProduct.reindex k (fun _ : Fin 2 => Fin 2 → k) (Equiv.refl (Fin 2)) x = x
    simp only [PiTensorProduct.reindex_refl, LinearEquiv.refl_apply]
  rw [h1, ← smul_add]
  have hsum : (x + PiTensorProduct.reindex k (fun _ : Fin 2 => Fin 2 → k) swap x) +
      (x + -(PiTensorProduct.reindex k (fun _ : Fin 2 => Fin 2 → k) swap x)) = (2 : k) • x := by
    rw [two_smul]
    abel
  rw [hsum, smul_smul, inv_mul_cancel₀ (two_ne_zero), one_smul]

/-- On `tensorPowerRep k 2 2`, the symmetric label projector `S²` and the determinant exterior
projector `Λ²` are orthogonal: `P_sym ∘ P_det = 0` (X 1770–1806). -/
theorem sym_comp_det_projector_eq_zero (x) :
    (Ordinary.labelSplitting k 2 0).projector ((Ordinary.determinantSplitting k).projector x) =
      0 := by
  have h := sym_add_det_projector_eq_id (k := k) ((Ordinary.determinantSplitting k).projector x)
  rw [(Ordinary.determinantSplitting k).idempotent] at h
  exact add_eq_right.mp h

/-- On `tensorPowerRep k 2 2`, the determinant exterior projector `Λ²` and the symmetric label
projector `S²` are orthogonal: `P_det ∘ P_sym = 0` (X 1770–1806). -/
theorem det_comp_sym_projector_eq_zero (x) :
    (Ordinary.determinantSplitting k).projector ((Ordinary.labelSplitting k 2 0).projector x) =
      0 := by
  have h := sym_add_det_projector_eq_id (k := k) ((Ordinary.labelSplitting k 2 0).projector x)
  rw [(Ordinary.labelSplitting k 2 0).idempotent] at h
  exact add_eq_left.mp h

/-- At fixed winding, two ordinary labels are isomorphic if and only if they have the same highest
weight and determinant twist (X 3949–3953). -/
theorem label_not_equiv_of_ne_at_fixed_winding {n m : ℕ} {s t : ℤ}
    (winding : (n : ℤ) + 2 * s = (m : ℤ) + 2 * t) (different : (n, s) ≠ (m, t)) :
    IsEmpty ((Ordinary.label k n s).Equiv (Ordinary.label k m t)) := by
  refine ⟨fun e => ?_⟩
  have hz := Ordinary.label_orthogonal k winding different e.toIntertwiningMap
  let x : homogeneousSubmodule (Fin 2) k n := ⟨X 0 ^ n, isHomogeneous_X_pow _ _⟩
  have hx : x ≠ 0 := fun h => pow_ne_zero n (X_ne_zero (0 : Fin 2)) (congrArg Subtype.val h)
  have hex : e x = 0 := congrArg (fun f : (Ordinary.label k n s).IntertwiningMap _ => f x) hz
  exact hx (e.injective (hex.trans (map_zero e).symm))

/-- Every ordinary endomorphism of `Ordinary.label k n t` is either zero or bijective. -/
theorem label_endomorphism_zero_or_bijective (n : ℕ) (t : ℤ)
    (f : (Ordinary.label k n t).IntertwiningMap (Ordinary.label k n t)) :
    f = 0 ∨ Function.Bijective f := by
  have := Ordinary.label_simple k n t
  exact (IsIrreducible.bijective_or_eq_zero f).symm

/-- Cross-leaf bridge (`OrdinaryProjectors` ↔ `PowerProjection`): a `DGCat k` whose bidegree-`(0,
0)` arrows act via `GL₂(k)`-intertwiners on a family of fixed-winding ordinary labels automatically
defines a `WeightZeroAction` whose off-diagonal actions vanish identically and whose diagonal
actions are unique scalars (X 3934–3976). -/
def weightZeroActionOfOrdinaryLabels {C : DGCat k} (deg : C.Obj → ℕ) (twist : C.Obj → ℤ)
    (intertwine : ∀ a b, ↥((C.Hom a b).deg 0 0) →ₗ[k]
      (Ordinary.label k (deg a) (twist a)).IntertwiningMap (Ordinary.label k (deg b) (twist b)))
    (hunit : ∀ a, intertwine a a ⟨C.id a, C.id_deg a⟩ = IntertwiningMap.id _)
    (hcomp : ∀ a b c (f : (C.Hom a b).deg 0 0) (g : (C.Hom b c).deg 0 0),
      intertwine a c ⟨C.compL a b c g f, C.compL_mem a b c g.property f.property rfl rfl⟩ =
        (intertwine b c g).comp (intertwine a b f)) :
    WeightZeroAction C where
  space a := ModuleCat.of k (homogeneousSubmodule (Fin 2) k (deg a))
  act a b :=
    { toFun := fun f => (intertwine a b f).toLinearMap
      map_add' := fun f g => by rw [map_add]; rfl
      map_smul' := fun r f => by rw [map_smul]; rfl }
  unit a x := by
    change (intertwine a a ⟨C.id a, C.id_deg a⟩) x = x
    rw [hunit a]
    rfl
  comp a b c f g x := by
    change (intertwine b c g) ((intertwine a b f) x) =
      (intertwine a c ⟨C.compL a b c g f, C.compL_mem a b c g.property f.property rfl rfl⟩) x
    rw [hcomp a b c f g]
    rfl

/-- At fixed winding, every off-diagonal arrow in `weightZeroActionOfOrdinaryLabels` acts as zero
and every diagonal arrow acts by a unique scalar. -/
theorem weightZeroActionOfOrdinaryLabels_diag_offdiag {C : DGCat k}
    (deg : C.Obj → ℕ) (twist : C.Obj → ℤ) (w : ℤ)
    (hw : ∀ a, (deg a : ℤ) + 2 * twist a = w)
    (intertwine : ∀ a b, ↥((C.Hom a b).deg 0 0) →ₗ[k]
      (Ordinary.label k (deg a) (twist a)).IntertwiningMap (Ordinary.label k (deg b) (twist b)))
    (hunit : ∀ a, intertwine a a ⟨C.id a, C.id_deg a⟩ = IntertwiningMap.id _)
    (hcomp : ∀ a b c (f : (C.Hom a b).deg 0 0) (g : (C.Hom b c).deg 0 0),
      intertwine a c ⟨C.compL a b c g f, C.compL_mem a b c g.property f.property rfl rfl⟩ =
        (intertwine b c g).comp (intertwine a b f)) :
    let ρ := weightZeroActionOfOrdinaryLabels deg twist intertwine hunit hcomp
    (∀ a b (f : (C.Hom a b).V), (deg a, twist a) ≠ (deg b, twist b) → ρ.onArrow a b f = 0) ∧
      (∀ a (f : (C.Hom a a).V), ∃! c : k, ∀ x, ρ.onArrow a a f x = c • x) := by
  dsimp only
  constructor
  · intro a b f hne
    ext x
    change (intertwine a b ⟨(C.Hom a b).proj (0, 0) f, (C.Hom a b).proj_mem (0, 0) f⟩) x = 0
    have hz := Ordinary.label_orthogonal k ((hw a).trans (hw b).symm) hne
      (intertwine a b ⟨(C.Hom a b).proj (0, 0) f, (C.Hom a b).proj_mem (0, 0) f⟩)
    rw [hz]
    rfl
  · intro a f
    exact Ordinary.label_scalar k (deg a) (twist a)
      (intertwine a a ⟨(C.Hom a a).proj (0, 0) f, (C.Hom a a).proj_mem (0, 0) f⟩)

end CharacteristicZeroLabels

end OrdinaryProjectorCalculus

section FiniteFiltrationCalculus

section FiberDegreeZeroBasic

variable {C A : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  [Category* A] [Abelian A] (F : C ⥤ A)

omit [Preadditive C] [HasZeroObject C] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [Pretriangulated C] [Abelian A] in
/-- `FiberInDegreeZero` is invariant under isomorphism. -/
theorem fiberInDegreeZero_of_iso {X Y : C} (e : X ≅ Y)
    (hX : FiberInDegreeZero F X) :
    FiberInDegreeZero F Y :=
  fun n hn => (hX n hn).of_iso ((shiftFunctor C n ⋙ F).mapIso e.symm)

/-- Any zero object has fiber concentrated in degree zero. -/
theorem fiberInDegreeZero_of_isZero [F.IsHomological] {X : C} (hX : IsZero X) :
    FiberInDegreeZero F X :=
  fun n _ => F.map_isZero ((shiftFunctor C n).map_isZero hX)

omit [Preadditive C] [HasZeroObject C] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [Pretriangulated C] in
/-- `FiberInDegreeZero` is closed under retracts. -/
theorem fiberInDegreeZero_of_retract {X Y : C} (r : Retract X Y)
    (hY : FiberInDegreeZero F Y) :
    FiberInDegreeZero F X := by
  intro n hn
  let s := r.map (shiftFunctor C n ⋙ F)
  have hi : s.i = 0 := (hY n hn).eq_of_tgt _ _
  exact (IsZero.iff_id_eq_zero _).2 (s.retract.symm.trans (by rw [hi, zero_comp]))

/-- `FiberInDegreeZero` is closed under extensions in any distinguished triangle. -/
theorem fiberInDegreeZero_of_distTriang [F.IsHomological] {T : Triangle C}
    (ht : T ∈ distTriang C) (h₁ : FiberInDegreeZero F T.obj₁)
    (h₃ : FiberInDegreeZero F T.obj₃) :
    FiberInDegreeZero F T.obj₂ := fun n hn =>
  (F.map_distinguished_exact _ (Triangle.shift_distinguished _ ht n)).isZero_of_both_isZero
    (h₁ n hn) (h₃ n hn)

end FiberDegreeZeroBasic

variable {C A : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  [Category* A] [Abelian A] (F : C ⥤ A) [F.IsHomological]

/-- Any finite tower of objects already in `FiniteLabelClosure P` stays in
`FiniteLabelClosure P` (X 4214–4220). -/
theorem finiteLabelClosure_of_tower_closure [IsTriangulated C] {P : ObjectProperty C}
    {m : ℕ} {X : C} (hX : (FiniteLabelClosure P).extensionProductIter m X) :
    FiniteLabelClosure P X := by
  induction m generalizing X with
  | zero => exact hX
  | succ m ih =>
    rw [ObjectProperty.extensionProductIter_succ] at hX
    obtain ⟨B, S, i, p, e, ht, hB, hS⟩ := hX
    exact finiteLabelClosure_extension ht hB (ih hS)

/-- Equality of morphisms between finite extension towers is detected on fibers (X 4294–4298). -/
theorem detects_tower_map_eq {P : ObjectProperty C}
    (hP : ∀ ⦃X⦄, P X → FiberInDegreeZero F X)
    (hHom : ∀ ⦃X Y : C⦄, P X → P Y → ∀ f : X ⟶ Y, F.map f = 0 → f = 0)
    {X Y : C} {m n : ℕ}
    (hX : P.extensionProductIter m X) (hY : P.extensionProductIter n Y)
    {f g : X ⟶ Y} (hfg : F.map f = F.map g) :
    f = g :=
  sub_eq_zero.mp (detects_tower_map F hP hHom hX hY (f - g) (by simp [hfg]))

/-- Faithfulness of `F` on `FiniteLabelClosure P` detects equality of arbitrary morphisms between
objects of `FiniteLabelClosure P` (X 4294–4298). -/
theorem finiteLabelClosure_eq_of_fiber_eq {P : ObjectProperty C}
    (hP : ∀ ⦃X⦄, P X → FiberInDegreeZero F X)
    (hHom : ∀ ⦃X Y : C⦄, P X → P Y → ∀ f : X ⟶ Y, F.map f = 0 → f = 0)
    {X Y : C} (hX : FiniteLabelClosure P X) (hY : FiniteLabelClosure P Y)
    {f g : X ⟶ Y} (hfg : F.map f = F.map g) :
    f = g := by
  have := faithful_finiteLabelClosure F hP hHom
  let U : (FiniteLabelClosure P).FullSubcategory := ⟨X, hX⟩
  let V : (FiniteLabelClosure P).FullSubcategory := ⟨Y, hY⟩
  let f' : U ⟶ V := ObjectProperty.homMk f
  let g' : U ⟶ V := ObjectProperty.homMk g
  have hmap : ((FiniteLabelClosure P).ι ⋙ F).map f' = ((FiniteLabelClosure P).ι ⋙ F).map g' := hfg
  have heq : f' = g' := ((FiniteLabelClosure P).ι ⋙ F).map_injective hmap
  exact congrArg (fun h : U ⟶ V => h.hom) heq

/-- On `FiniteLabelClosure P`, an object is zero if and only if its degree-zero fiber is zero. -/
theorem finiteLabelClosure_isZero_iff_fiber_isZero {P : ObjectProperty C}
    (hP : ∀ ⦃X⦄, P X → FiberInDegreeZero F X)
    (hHom : ∀ ⦃X Y : C⦄, P X → P Y → ∀ f : X ⟶ Y, F.map f = 0 → f = 0)
    {X : C} (hX : FiniteLabelClosure P X) :
    IsZero X ↔ IsZero (F.obj X) := by
  constructor
  · exact F.map_isZero
  · intro hFX
    rw [IsZero.iff_id_eq_zero]
    exact finiteLabelClosure_eq_of_fiber_eq F hP hHom hX hX (hFX.eq_of_src _ _)

/-- On `FiniteLabelClosure P`, `F` reflects cancellation of left-composed morphisms
(monomorphisms within `FiniteLabelClosure P`). -/
theorem finiteLabelClosure_cancel_mono_of_fiber_mono {P : ObjectProperty C}
    (hP : ∀ ⦃X⦄, P X → FiberInDegreeZero F X)
    (hHom : ∀ ⦃X Y : C⦄, P X → P Y → ∀ f : X ⟶ Y, F.map f = 0 → f = 0)
    {W X Y : C} (hW : FiniteLabelClosure P W) (hX : FiniteLabelClosure P X)
    {f : X ⟶ Y} [Mono (F.map f)] {g₁ g₂ : W ⟶ X} (h : g₁ ≫ f = g₂ ≫ f) :
    g₁ = g₂ := by
  apply finiteLabelClosure_eq_of_fiber_eq F hP hHom hW hX
  apply (cancel_mono (F.map f)).mp
  rw [← F.map_comp, ← F.map_comp, h]

/-- On `FiniteLabelClosure P`, `F` reflects cancellation of right-composed morphisms
(epimorphisms within `FiniteLabelClosure P`). -/
theorem finiteLabelClosure_cancel_epi_of_fiber_epi {P : ObjectProperty C}
    (hP : ∀ ⦃X⦄, P X → FiberInDegreeZero F X)
    (hHom : ∀ ⦃X Y : C⦄, P X → P Y → ∀ f : X ⟶ Y, F.map f = 0 → f = 0)
    {X Y Z : C} (hY : FiniteLabelClosure P Y) (hZ : FiniteLabelClosure P Z)
    {f : X ⟶ Y} [Epi (F.map f)] {g₁ g₂ : Y ⟶ Z} (h : f ≫ g₁ = f ≫ g₂) :
    g₁ = g₂ := by
  apply finiteLabelClosure_eq_of_fiber_eq F hP hHom hY hZ
  apply (cancel_epi (F.map f)).mp
  rw [← F.map_comp, ← F.map_comp, h]

/-- For a finite-dimensional module-valued homological fiber `G`, vector space dimension `finrank`
is additive across every distinguished triangle with endpoints in `FiniteLabelClosure P`. -/
theorem finiteLabelClosure_finrank_add_of_distTriang {k : Type*} [Field k]
    (G : C ⥤ ModuleCat k) [G.IsHomological] {P : ObjectProperty C}
    (hL : ∀ ⦃X⦄, P X → FiberInDegreeZero G X)
    (hfinite : ∀ ⦃X⦄, P X → Module.Finite k (G.obj X))
    {T : Triangle C} (ht : T ∈ distTriang C)
    (h₁ : FiniteLabelClosure P T.obj₁) (h₃ : FiniteLabelClosure P T.obj₃) :
    Module.finrank k (G.obj T.obj₂) =
      Module.finrank k (G.obj T.obj₁) + Module.finrank k (G.obj T.obj₃) := by
  have hse := shortExact_finiteLabelClosure G hL ht h₁ h₃
  have : Module.Finite k (G.obj T.obj₁) := finiteFiber_finiteLabelClosure G hL hfinite h₁
  have : Module.Finite k (G.obj T.obj₃) := finiteFiber_finiteLabelClosure G hL hfinite h₃
  let B₁ := Module.Free.chooseBasis k (G.obj T.obj₁)
  let B₃ := Module.Free.chooseBasis k (G.obj T.obj₃)
  let B₂ := ModuleCat.Basis.ofShortExact hse B₁ B₃
  have hcard₁ := Module.finrank_eq_card_basis B₁
  have hcard₃ := Module.finrank_eq_card_basis B₃
  have hcard₂ : Module.finrank k (G.obj T.obj₂) =
      Fintype.card (Module.Free.ChooseBasisIndex k (G.obj T.obj₁) ⊕
        Module.Free.ChooseBasisIndex k (G.obj T.obj₃)) :=
    Module.finrank_eq_card_basis B₂
  rw [hcard₂, hcard₁, hcard₃, Fintype.card_sum]

/-- Pillar 1 Package unifying `PerverseDG`, `PowerProjection`, `OrdinaryProjectors`, and
`FiniteFiltration` over a characteristic-zero field `k`. -/
structure PerverseProjectionFiltrationPackage
    {k : Type} [Field k] [CharZero k]
    {C : DGCat k} (support : PowerCutSupport C) (ρ : WeightZeroAction C)
    {TCat : Type*} [Category* TCat] [Preadditive TCat] [HasZeroObject TCat] [HasShift TCat ℤ]
    [∀ n : ℤ, (shiftFunctor TCat n).Additive] [Pretriangulated TCat] [IsTriangulated TCat]
    (G : TCat ⥤ ModuleCat k) [G.IsHomological] (P : ObjectProperty TCat) : Prop where
  /-- Every Hom complex of the power cut has diagonal non-negative cohomology. -/
  cohGEZero : ∀ a b, (C.Hom a b).CohGE 0
  /-- Every perverse Hom cochain complex is exact in all negative degrees. -/
  perverseExactNeg : ∀ (X Y : InternalTranslate C) (n : ℤ), n < 0 →
    (InternalTranslate.homCochain X Y).ExactAt n
  /-- Distinct bidegree-`(0, 0)` arrows on a power cut have distinct cohomology classes. -/
  degZeroClsInjective : ∀ {a b : C.Obj} {x y : (C.Hom a b).V}
    (hx : x ∈ (C.Hom a b).deg 0 0) (hy : y ∈ (C.Hom a b).deg 0 0),
    (C.Hom a b).cls x (powerCutSupport_deg_zero_closed support hx) =
      (C.Hom a b).cls y (powerCutSupport_deg_zero_closed support hy) → x = y
  /-- Weight-zero action factors through `powerProjection`. -/
  actionProjected : ∀ a b x,
    ρ.onArrow a b (((powerProjection support).map a b).f x) = ρ.onArrow a b x
  /-- On `tensorPowerRep k 2 2`, the ordinary symmetric and determinant projectors form an
  orthogonal resolution of the identity. -/
  symDetDecomposition :
    ∀ x, (Ordinary.labelSplitting k 2 0).projector x +
        (Ordinary.determinantSplitting k).projector x = x ∧
      (Ordinary.labelSplitting k 2 0).projector ((Ordinary.determinantSplitting k).projector x) =
        0 ∧
      (Ordinary.determinantSplitting k).projector ((Ordinary.labelSplitting k 2 0).projector x) = 0
  /-- Fixed-winding ordinary labels are pairwise orthogonal and have unique scalar endomorphisms. -/
  labelOrthogonalScalar :
    (∀ {n m : ℕ} {s t : ℤ}, (n : ℤ) + 2 * s = (m : ℤ) + 2 * t → (n, s) ≠ (m, t) →
      ∀ f : (Ordinary.label k n s).IntertwiningMap (Ordinary.label k m t), f = 0) ∧
    (∀ (n : ℕ) (t : ℤ) (f : (Ordinary.label k n t).IntertwiningMap (Ordinary.label k n t)),
      ∃! c : k, ∀ x, f x = c • x)
  /-- Finite towers of `FiniteLabelClosure P` objects remain in `FiniteLabelClosure P`. -/
  filtrationTowerClosed : ∀ {m : ℕ} {X : TCat},
    (FiniteLabelClosure P).extensionProductIter m X → FiniteLabelClosure P X
  /-- Fiber concentration and finite-dimensionality propagate across `FiniteLabelClosure P`. -/
  filtrationFiber : ∀ {X : TCat}, FiniteLabelClosure P X →
    FiberInDegreeZero G X ∧ Module.Finite k (G.obj X)
  /-- Faithfulness of `G` on `FiniteLabelClosure P`. -/
  filtrationFaithful : ((FiniteLabelClosure P).ι ⋙ G).Faithful

/-- Construct `PerverseProjectionFiltrationPackage` from a power-cut dg category, a weight-zero
action, and a concentrated faithful finite-dimensional homological fiber on label generators. -/
theorem perverseProjectionFiltrationPackage
    {k : Type} [Field k] [CharZero k]
    {C : DGCat k} (support : PowerCutSupport C) (ρ : WeightZeroAction C)
    {TCat : Type*} [Category* TCat] [Preadditive TCat] [HasZeroObject TCat] [HasShift TCat ℤ]
    [∀ n : ℤ, (shiftFunctor TCat n).Additive] [Pretriangulated TCat] [IsTriangulated TCat]
    (G : TCat ⥤ ModuleCat k) [G.IsHomological] {P : ObjectProperty TCat}
    (hL : ∀ ⦃X⦄, P X → FiberInDegreeZero G X)
    (hHom : ∀ ⦃X Y : TCat⦄, P X → P Y → ∀ f : X ⟶ Y, G.map f = 0 → f = 0)
    (hfinite : ∀ ⦃X⦄, P X → Module.Finite k (G.obj X)) :
    PerverseProjectionFiltrationPackage support ρ G P where
  cohGEZero := powerCutSupport_cohGE_zero support
  perverseExactNeg X Y _ hn := powerCutSupport_homCochain_exactAt_neg support X Y hn
  degZeroClsInjective hx hy hcls := powerCutSupport_cls_deg_zero_injective support hx hy hcls
  actionProjected := weightZeroAction_onArrow_comp_powerProjection support ρ
  symDetDecomposition x :=
    ⟨sym_add_det_projector_eq_id x, sym_comp_det_projector_eq_zero x,
      det_comp_sym_projector_eq_zero x⟩
  labelOrthogonalScalar := ⟨fun w d => Ordinary.label_orthogonal k w d, Ordinary.label_scalar k⟩
  filtrationTowerClosed hX := finiteLabelClosure_of_tower_closure hX
  filtrationFiber hX :=
    ⟨fiberInDegreeZero_closure G hL hX, finiteFiber_finiteLabelClosure G hL hfinite hX⟩
  filtrationFaithful := faithful_finiteLabelClosure G hL hHom

end FiniteFiltrationCalculus

end PerverseProjectionFiltration

/-! ## Section 2: Exterior Cone Reductions, Cone Bank Faces, Substitution Flags & Quotients -/

section ExteriorReductionQuotient

section ExteriorConeReductionCalculus

open GComplex

variable {k : Type} [CommRing k] {A B C A' B' : GComplex k}

/-- The complement projection annihilates every element of the embedded model subcomplex. -/
theorem complement_embed_eq_zero (r : DeformationRetract A A') (y : A'.V) :
    (ExteriorChart.complement r).f (r.embed.f y) = 0 := by
  change r.embed.f y - r.embed.f (r.project.f (r.embed.f y)) = 0
  rw [r.project_include, sub_self]

/-- Projecting after `complement r` always vanishes. -/
theorem project_complement_eq_zero (r : DeformationRetract A A') (x : A.V) :
    r.project.f ((ExteriorChart.complement r).f x) = 0 := by
  change r.project.f (x - r.embed.f (r.project.f x)) = 0
  rw [map_sub, r.project_include, sub_self]

/-- The complement projection `complement r` is idempotent. -/
theorem complement_idempotent (r : DeformationRetract A A') (x : A.V) :
    (ExteriorChart.complement r).f ((ExteriorChart.complement r).f x) =
      (ExteriorChart.complement r).f x := by
  change (ExteriorChart.complement r).f x -
      r.embed.f (r.project.f ((ExteriorChart.complement r).f x)) =
    (ExteriorChart.complement r).f x
  rw [project_complement_eq_zero, map_zero, sub_zero]

/-- Direct-sum decomposition `complement + embed ∘ project = id` on `A`. -/
theorem complement_add_embed_project (r : DeformationRetract A A') (x : A.V) :
    (ExteriorChart.complement r).f x + r.embed.f (r.project.f x) = x := by
  change (x - r.embed.f (r.project.f x)) + r.embed.f (r.project.f x) = x
  exact sub_add_cancel x _

/-- The normalized contracting homotopy `normal r` vanishes on the embedded model subcomplex. -/
theorem normal_embed_eq_zero (r : DeformationRetract A A') (y : A'.V) :
    ExteriorChart.normal r (r.embed.f y) = 0 := by
  simp only [ExteriorChart.normal, LinearMap.comp_apply, complement_embed_eq_zero, map_zero]

/-- Projecting after `normal r` always vanishes. -/
theorem project_normal_eq_zero (r : DeformationRetract A A') (x : A.V) :
    r.project.f (ExteriorChart.normal r x) = 0 := by
  simp only [ExteriorChart.normal, LinearMap.comp_apply, project_complement_eq_zero]

/-- Left invariance of `normal r` under `complement r`. -/
theorem complement_normal_eq (r : DeformationRetract A A') (x : A.V) :
    (ExteriorChart.complement r).f (ExteriorChart.normal r x) = ExteriorChart.normal r x := by
  simp only [ExteriorChart.normal, LinearMap.comp_apply, complement_idempotent]

/-- Right invariance of `normal r` under `complement r`. -/
theorem normal_complement_eq (r : DeformationRetract A A') (x : A.V) :
    ExteriorChart.normal r ((ExteriorChart.complement r).f x) = ExteriorChart.normal r x := by
  simp only [ExteriorChart.normal, LinearMap.comp_apply, complement_idempotent]

/-- The normalized homotopy contracts the complement projection `complement r` (F 567–576). -/
theorem normal_contract_eq (r : DeformationRetract A A') (x : A.V) :
    A.d (ExteriorChart.normal r x) + ExteriorChart.normal r (A.d x) =
      (ExteriorChart.complement r).f x := by
  calc
    A.d (ExteriorChart.normal r x) + ExteriorChart.normal r (A.d x) =
        (ExteriorChart.complement r).f
          (A.d (r.homotopy ((ExteriorChart.complement r).f x)) +
            r.homotopy (A.d ((ExteriorChart.complement r).f x))) := by
      simp only [ExteriorChart.normal, LinearMap.comp_apply, map_add,
        (ExteriorChart.complement r).comm_apply]
    _ = (ExteriorChart.complement r).f x := by
      rw [r.contract, project_complement_eq_zero, map_zero, sub_zero, complement_idempotent]

/-- The normalized homotopy lowers homological degree by one and preserves quantum degree. -/
theorem normal_deg_mem (r : DeformationRetract A A') {h q : ℤ} {x : A.V}
    (hx : x ∈ A.deg h q) :
    ExteriorChart.normal r x ∈ A.deg (h - 1) q :=
  (ExteriorChart.complement r).map_mem_deg
    (r.homotopy_deg ((ExteriorChart.complement r).map_mem_deg hx))

/-- Identity deformation retract on any bigraded chain complex. -/
def deformationRetractRefl (A : GComplex k) : DeformationRetract A A where
  project := GComplex.Hom.id A
  embed := GComplex.Hom.id A
  homotopy := 0
  homotopy_deg _ := zero_mem _
  project_include _ := rfl
  contract x := by
    change A.d 0 + 0 = x - x
    rw [map_zero, add_zero, sub_self]

/-- Composition of bigraded deformation retracts via `ExteriorChart.liftStep` (F 569–576). -/
def deformationRetractComp (r₁ : DeformationRetract A B) (r₂ : DeformationRetract B C) :
    DeformationRetract A C where
  project := r₂.project.comp r₁.project
  embed := r₁.embed.comp r₂.embed
  homotopy := ExteriorChart.liftStep r₁ r₂.homotopy
  homotopy_deg hx := add_mem (r₁.homotopy_deg hx)
    (r₁.embed.map_mem_deg (r₂.homotopy_deg (r₁.project.map_mem_deg hx)))
  project_include z := by
    change r₂.project.f (r₁.project.f (r₁.embed.f (r₂.embed.f z))) = z
    rw [r₁.project_include, r₂.project_include]
  contract x := by
    have hrem := ExteriorChart.liftRemainder r₁ r₂.homotopy x
    have hB : B.cutRemainder r₂.homotopy (r₁.project.f x) =
        r₂.embed.f (r₂.project.f (r₁.project.f x)) := by
      simp only [GComplex.cutRemainder, LinearMap.sub_apply, LinearMap.id_apply,
        LinearMap.add_apply, LinearMap.comp_apply, r₂.contract]
      abel
    have hA : A.cutRemainder (ExteriorChart.liftStep r₁ r₂.homotopy) x =
        r₁.embed.f (r₂.embed.f (r₂.project.f (r₁.project.f x))) :=
      hrem.trans (congrArg r₁.embed.f hB)
    simp only [GComplex.cutRemainder, LinearMap.sub_apply, LinearMap.id_apply,
      LinearMap.add_apply, LinearMap.comp_apply] at hA
    change A.d (ExteriorChart.liftStep r₁ r₂.homotopy x) +
        ExteriorChart.liftStep r₁ r₂.homotopy (A.d x) =
      x - r₁.embed.f (r₂.embed.f (r₂.project.f (r₁.project.f x)))
    rw [← hA]
    abel

/-- Bilateral cone reduction combining `ExteriorChart.sourceCone` and `ExteriorChart.targetCone`
into a single bigraded deformation retract from `cone f` to `cone (rB.project ∘ f ∘ rA.embed)`
(F 561–576). -/
def bilateralCone (f : Hom A B) (rA : DeformationRetract A A') (rB : DeformationRetract B B') :
    DeformationRetract (cone f) (cone (rB.project.comp (f.comp rA.embed))) :=
  deformationRetractComp (ExteriorChart.sourceCone f rA)
    (ExteriorChart.targetCone (f.comp rA.embed) rB)

/-- The projection of the bilateral cone reduction is a bigraded quasi-isomorphism. -/
theorem bilateralCone_project_quasiIso (f : Hom A B) (rA : DeformationRetract A A')
    (rB : DeformationRetract B B') :
    (bilateralCone f rA rB).project.QuasiIso :=
  (bilateralCone f rA rB).project_quasiIso

/-- Two steps of `ExteriorChart.reopenStep` annihilate every chain of `cone f`, not only pure
source or pure target generators (F 567–576). -/
theorem reopen_remainder_sq (f : Hom A B) (g : Hom B A)
    (H : Module.End k A.V) (J : Module.End k B.V)
    (source : ∀ a, A.d (H a) + H (A.d a) = a - g.f (f.f a))
    (target : ∀ b, B.d (J b) + J (B.d b) = b - f.f (g.f b)) (x : (cone f).V) :
    ((cone f).cutRemainder (ExteriorChart.reopenStep f g H J) ^ 2) x = 0 := by
  obtain ⟨a, b⟩ := x
  rw [sq, mul_apply_eq_comp, ExteriorChart.reopen_remainder f g H J source target a b]
  exact (ExteriorChart.reopen_finite f g H J source target).right _

/-- Every power `n ≥ 2` of the reopened cut remainder vanishes identically on `cone f`. -/
theorem reopen_remainder_pow_eq_zero (f : Hom A B) (g : Hom B A)
    (H : Module.End k A.V) (J : Module.End k B.V)
    (source : ∀ a, A.d (H a) + H (A.d a) = a - g.f (f.f a))
    (target : ∀ b, B.d (J b) + J (B.d b) = b - f.f (g.f b))
    {n : ℕ} (hn : 2 ≤ n) (x : (cone f).V) :
    ((cone f).cutRemainder (ExteriorChart.reopenStep f g H J) ^ n) x = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [add_comm, pow_add, mul_apply_eq_comp,
    reopen_remainder_sq f g H J source target x, map_zero]

/-- If a reduction step has zero remainder on the target chart, its lifted step has zero remainder
on the ambient complex. -/
theorem liftRemainder_zero_of_zero (r : DeformationRetract A A') (s : Module.End k A'.V)
    (hs : ∀ y, A'.cutRemainder s y = 0) (x : A.V) :
    A.cutRemainder (ExteriorChart.liftStep r s) x = 0 := by
  rw [ExteriorChart.liftRemainder, hs, map_zero]

/-- Positive-power nilpotence of a cut remainder lifts with the exact same exponent along any
bigraded deformation retract (F 569–576). -/
theorem liftRemainder_pow_zero_of_pow_zero (r : DeformationRetract A A') (s : Module.End k A'.V)
    {n : ℕ} (hs : ∀ y, (A'.cutRemainder s ^ (n + 1)) y = 0) (x : A.V) :
    (A.cutRemainder (ExteriorChart.liftStep r s) ^ (n + 1)) x = 0 := by
  rw [ExteriorChart.liftRemainder_pow, hs, map_zero]

/-- Bilateral reopening transfer: if the reduced comparison `b.project ∘ f ∘ a.embed` admits a
reopening `(g, H, J)`, then the doubly lifted bilateral step on `cone f` has square-zero cut
remainder on every chain of `cone f` (F 561–576). -/
theorem bilateral_reopen_sq_zero (f : Hom A B)
    (a : DeformationRetract A A') (b : DeformationRetract B B')
    (g : Hom B' A') (H : Module.End k A'.V) (J : Module.End k B'.V)
    (source : ∀ u, A'.d (H u) + H (A'.d u) = u - g.f ((b.project.comp (f.comp a.embed)).f u))
    (target : ∀ v, B'.d (J v) + J (B'.d v) = v - (b.project.comp (f.comp a.embed)).f (g.f v))
    (x : (cone f).V) :
    let s := ExteriorChart.reopenStep (b.project.comp (f.comp a.embed)) g H J
    let step := ExteriorChart.liftStep (ExteriorChart.sourceCone f a)
      (ExteriorChart.liftStep (ExteriorChart.targetCone (f.comp a.embed) b) s)
    ((cone f).cutRemainder step ^ 2) x = 0 := by
  dsimp only
  apply liftRemainder_pow_zero_of_pow_zero (n := 1) (ExteriorChart.sourceCone f a)
  intro y
  apply liftRemainder_pow_zero_of_pow_zero (n := 1) (ExteriorChart.targetCone (f.comp a.embed) b)
  intro z
  exact reopen_remainder_sq (b.project.comp (f.comp a.embed)) g H J source target z

/-- Every positive power of the projection-cone remainder vanishes identically (F 561–576). -/
theorem projection_remainder_pow_eq_zero (r : DeformationRetract A A')
    {n : ℕ} (hn : 1 ≤ n) (x : (cone r.project).V) :
    ((cone r.project).cutRemainder (ExteriorChart.projectionStep r) ^ n) x = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [add_comm, pow_add, pow_one, mul_apply_eq_comp,
    ExteriorChart.projection_remainder r x, map_zero]

/-- In `MarkedBanks.Reading.reductionOfReopening`, the cut remainder squares to zero on every
chain of the marked comparison cone (F 567–576). -/
theorem reductionOfReopening_sq_zero {K : Type} [Field K] {X : ClosedSmooth4} {o : X.Orientation}
    {cut : Cut X} {T : ThomModel} {S : cut.Seam} {C : S.ProductCollar}
    {banks : MarkedBanks K T C} {face : FaceTheory K o cut T}
    (r : banks.Reading face)
    (x y : (banks.bands.relTensor banks.negative banks.positive).Obj)
    (g : GComplex.Hom (face.C.Hom (r.functor.obj x) (r.functor.obj y))
      ((banks.bands.relTensor banks.negative banks.positive).Hom x y))
    (H : Module.End K ((banks.bands.relTensor banks.negative banks.positive).Hom x y).V)
    (J : Module.End K (face.C.Hom (r.functor.obj x) (r.functor.obj y)).V)
    (source : ∀ a,
      ((banks.bands.relTensor banks.negative banks.positive).Hom x y).d (H a) +
        H (((banks.bands.relTensor banks.negative banks.positive).Hom x y).d a) =
        a - g.f ((r.functor.map x y).f a))
    (target : ∀ b,
      (face.C.Hom (r.functor.obj x) (r.functor.obj y)).d (J b) +
        J ((face.C.Hom (r.functor.obj x) (r.functor.obj y)).d b) =
        b - (r.functor.map x y).f (g.f b))
    (G : Set (face.C.Hom (r.functor.obj x) (r.functor.obj y)).V)
    (span : Submodule.span K G = ⊤)
    (z : (GComplex.cone (r.functor.map x y)).V) :
    ((GComplex.cone (r.functor.map x y)).cutRemainder
        (MarkedBanks.Reading.reductionOfReopening r x y g H J source target G span).step ^ 2) z =
      0 :=
  reopen_remainder_sq (r.functor.map x y) g H J source target z

end ExteriorConeReductionCalculus

section ConeBankFacesCalculus

open Gl2.Tangle FoamCat

variable {R k A B E : Type} [CommRing R] [Invertible (2 : R)] [CommRing k] [Algebra k R]
  {P : Gl2.Pigments R}

/-- Right-stacking a closed degree-zero foam matrix with an arbitrary spectator yields a closed
matrix (F 203–217, 1283). -/
theorem stack_matrix_d_closed {K L : Cx (FoamCat P k (A ⊕ B))}
    (S : Cx (FoamCat P k (B ⊕ E))) (u : K.X ⟶ L.X) (hu : IsHomog K.deg L.deg 0 u)
    (hcl : Cx.homDifferential (k := k) K L u = 0) :
    let T := PlanarStack.pairing (A := A) (B := B) (D := E) (P := P) (k := k)
    Cx.homDifferential (k := k) (T.tensor K S) (T.tensor L S) (T.matMap u (𝟙 S.X)) = 0 := by
  dsimp only
  rw [PlanarStack.stack_matrix_d S u hu, hcl]
  exact Mat_.hom_ext _ _ fun _ _ =>
    (PlanarStack.pairing (A := A) (B := B) (D := E) (P := P) (k := k)).map_zero_left _

/-- Left-stacking a closed degree-zero foam matrix with an arbitrary spectator yields a closed
matrix (F 203–217, 1283). -/
theorem matrix_stack_d_closed (S : Cx (FoamCat P k (A ⊕ B)))
    {K L : Cx (FoamCat P k (B ⊕ E))} (u : K.X ⟶ L.X) (hu : IsHomog K.deg L.deg 0 u)
    (hcl : Cx.homDifferential (k := k) K L u = 0) :
    let T := PlanarStack.pairing (A := A) (B := B) (D := E) (P := P) (k := k)
    Cx.homDifferential (k := k) (T.tensor S K) (T.tensor S L) (T.matMap (𝟙 S.X) u) = 0 := by
  dsimp only
  rw [PlanarStack.matrix_stack_d S u hu, hcl]
  exact Mat_.hom_ext _ _ fun _ _ =>
    (PlanarStack.pairing (A := A) (B := B) (D := E) (P := P) (k := k)).map_zero_right _

/-- Two-sided spectator stacking of any degree-zero foam matrix contributes the parity matrix on
the left spectator and the identity on the right spectator (F 554–576, 1283). -/
theorem double_spectator_matrix_d {B₀ B₁ : Type}
    (L₀ : Cx (FoamCat P k (A ⊕ B₀))) (S : Cx (FoamCat P k (B₁ ⊕ E)))
    {K L : Cx (FoamCat P k (B₀ ⊕ B₁))} (u : K.X ⟶ L.X) (hu : IsHomog K.deg L.deg 0 u) :
    let P₁ := PlanarStack.pairing (P := P) (k := k) (A := A) (B := B₀) (D := B₁)
    let P₂ := PlanarStack.pairing (P := P) (k := k) (A := A) (B := B₁) (D := E)
    Cx.homDifferential (k := k) (P₂.tensor (P₁.tensor L₀ K) S) (P₂.tensor (P₁.tensor L₀ L) S)
        (P₂.matMap (P₁.matMap (𝟙 L₀.X) u) (𝟙 S.X)) =
      P₂.matMap (P₁.matMap L₀.sgn (Cx.homDifferential (k := k) K L u)) (𝟙 S.X) := by
  dsimp only
  have hd : IsHomog L₀.deg L₀.deg 0 (𝟙 L₀.X) := IsHomog.id
  have hmid : IsHomog
      ((PlanarStack.pairing (P := P) (k := k) (A := A) (B := B₀) (D := B₁)).tensor L₀ K).deg
      ((PlanarStack.pairing (P := P) (k := k) (A := A) (B := B₀) (D := B₁)).tensor L₀ L).deg
      0 ((PlanarStack.pairing (P := P) (k := k) (A := A) (B := B₀) (D := B₁)).matMap (𝟙 L₀.X) u) :=
    ((PlanarStack.pairing (P := P) (k := k) (A := A) (B := B₀) (D := B₁)).isHomog_matMap hd
      hu).of_eq (add_zero 0)
  rw [PlanarStack.stack_matrix_d S _ hmid, PlanarStack.matrix_stack_d L₀ u hu]

/-- Two-sided spectator stacking preserves closedness of any degree-zero foam matrix. -/
theorem double_spectator_matrix_d_closed {B₀ B₁ : Type}
    (L₀ : Cx (FoamCat P k (A ⊕ B₀))) (S : Cx (FoamCat P k (B₁ ⊕ E)))
    {K L : Cx (FoamCat P k (B₀ ⊕ B₁))} (u : K.X ⟶ L.X) (hu : IsHomog K.deg L.deg 0 u)
    (hcl : Cx.homDifferential (k := k) K L u = 0) :
    let P₁ := PlanarStack.pairing (P := P) (k := k) (A := A) (B := B₀) (D := B₁)
    let P₂ := PlanarStack.pairing (P := P) (k := k) (A := A) (B := B₁) (D := E)
    Cx.homDifferential (k := k) (P₂.tensor (P₁.tensor L₀ K) S) (P₂.tensor (P₁.tensor L₀ L) S)
        (P₂.matMap (P₁.matMap (𝟙 L₀.X) u) (𝟙 S.X)) = 0 := by
  dsimp only
  rw [double_spectator_matrix_d L₀ S u hu, hcl]
  have hzero :
      (PlanarStack.pairing (P := P) (k := k) (A := A) (B := B₀) (D := B₁)).matMap L₀.sgn
          (0 : K.X ⟶ L.X) = 0 :=
    Mat_.hom_ext _ _ fun _ _ =>
      (PlanarStack.pairing (P := P) (k := k) (A := A) (B := B₀) (D := B₁)).map_zero_right _
  rw [hzero]
  exact Mat_.hom_ext _ _ fun _ _ =>
    (PlanarStack.pairing (P := P) (k := k) (A := A) (B := B₁) (D := E)).map_zero_left _

/-- Left zero absorption for `PlanarStack.matrixPair`. -/
theorem matrixPair_zero_left {J U : Type} (F : J → Cx (FoamCat P k U))
    {a b c : J} (r : (F b).X ⟶ (F c).X) :
    PlanarStack.matrixPair F (a := a) (b := b) (c := c) 0 r = 0 := by
  simp only [PlanarStack.matrixPair, map_zero, TensorProduct.tmul_zero]

/-- Right zero absorption for `PlanarStack.matrixPair`. -/
theorem matrixPair_zero_right {J U : Type} (F : J → Cx (FoamCat P k U))
    {a b c : J} (l : (F a).X ⟶ (F b).X) :
    PlanarStack.matrixPair F (a := a) (b := b) (c := c) l 0 = 0 := by
  simp only [PlanarStack.matrixPair, map_zero, TensorProduct.zero_tmul]

/-- Left additivity for `PlanarStack.matrixPair`. -/
theorem matrixPair_add_left {J U : Type} (F : J → Cx (FoamCat P k U))
    {a b c : J} (l₁ l₂ : (F a).X ⟶ (F b).X) (r : (F b).X ⟶ (F c).X) :
    PlanarStack.matrixPair F (l₁ + l₂) r =
      PlanarStack.matrixPair F l₁ r + PlanarStack.matrixPair F l₂ r := by
  simp only [PlanarStack.matrixPair, map_add, TensorProduct.tmul_add]

/-- Right additivity for `PlanarStack.matrixPair`. -/
theorem matrixPair_add_right {J U : Type} (F : J → Cx (FoamCat P k U))
    {a b c : J} (l : (F a).X ⟶ (F b).X) (r₁ r₂ : (F b).X ⟶ (F c).X) :
    PlanarStack.matrixPair F l (r₁ + r₂) =
      PlanarStack.matrixPair F l r₁ + PlanarStack.matrixPair F l r₂ := by
  simp only [PlanarStack.matrixPair, map_add, TensorProduct.add_tmul]

/-- When all three foam matrices `l`, `u`, `r` are closed, the bar boundary of `crossingWord`
reduces purely to the difference of the two opposite matrix stacks (F 554–576). -/
theorem matrix_crossing_d_of_closed_middle {J U : Type} (F : J → Cx (FoamCat P k U))
    {a b c d : J} (l : (F a).X ⟶ (F b).X) (u : (F b).X ⟶ (F c).X) (r : (F c).X ⟶ (F d).X)
    (hl : Cx.homDifferential (k := k) _ _ l = 0)
    (hu : Cx.homDifferential (k := k) _ _ u = 0)
    (hr : Cx.homDifferential (k := k) _ _ r = 0) :
    let 𝒟 := dgCatOn F
    (barTensor (𝒟.coyoneda d) (𝒟.yoneda a)).d
        (crossingWord (𝒟.coyoneda d) (𝒟.yoneda a)
          (matrixIncl _ _ r) (matrixIncl _ _ u) (matrixIncl _ _ l)) =
      PlanarStack.matrixPair F (l ≫ u) r - PlanarStack.matrixPair F l (u ≫ r) := by
  dsimp only
  rw [PlanarStack.matrix_crossing_d F l u r hl hr, hu, map_zero]
  have hzero : crossingWord ((dgCatOn F).coyoneda d) ((dgCatOn F).yoneda a)
      (((dgCatOn F).Hom c d).sgn (matrixIncl (F c) (F d) r)) 0 (matrixIncl (F a) (F b) l) = 0 := by
    simp [crossingWord]
  rw [hzero, sub_zero]

/-- Projecting the differential of `Cx.coneInclSource f` onto the target summand recovers the
underlying chain-map matrix `f.f` exactly (F 2587–2601). -/
theorem cone_inclusion_d_comp_projTarget {U : Type} {K L : Cx (FoamCat P k U)} (f : K ⟶ L) :
    Cx.homDifferential (k := k) (K.hShift 1) (Cx.cone f) (Cx.coneInclSource f) ≫
        Cx.coneProjTarget f = f.f := by
  rw [Cx.coneInclSource_d, Category.assoc, Cx.coneInclTarget_projTarget, Category.comp_id]

/-- Whenever the cone attaching map `f.f` vanishes, the two-sidedly stacked cone inclusion is
closed and its bar boundary is purely the difference of the two opposite stacking faces
(F 554–576, 2587–2601). -/
theorem spectator_cone_faces_of_zero {J B₀ B₁ : Type}
    (L : Cx (FoamCat P k (A ⊕ B₀))) (S : Cx (FoamCat P k (B₁ ⊕ E)))
    (K : J → Cx (FoamCat P k (B₀ ⊕ B₁))) {u v : J} (f : K u ⟶ K v) (hf : f.f = 0)
    {a d : J ⊕ ConeExtension}
    (l : (PlanarStack.spectatorFamily L S K f a).X ⟶
      (PlanarStack.spectatorFamily L S K f (Sum.inr ConeExtension.shiftedSource)).X)
    (r : (PlanarStack.spectatorFamily L S K f (Sum.inr ConeExtension.cone)).X ⟶
      (PlanarStack.spectatorFamily L S K f d).X)
    (hl : Cx.homDifferential (k := k) (PlanarStack.spectatorFamily L S K f a)
      (PlanarStack.spectatorFamily L S K f (Sum.inr ConeExtension.shiftedSource)) l = 0)
    (hr : Cx.homDifferential (k := k)
      (PlanarStack.spectatorFamily L S K f (Sum.inr ConeExtension.cone))
      (PlanarStack.spectatorFamily L S K f d) r = 0) :
    let G := PlanarStack.spectatorFamily L S K f
    let D := dgCatOn G
    let P₁ := PlanarStack.pairing (P := P) (k := k) (A := A) (B := B₀) (D := B₁)
    let P₂ := PlanarStack.pairing (P := P) (k := k) (A := A) (B := B₁) (D := E)
    let src : J ⊕ ConeExtension := Sum.inr ConeExtension.shiftedSource
    let cone : J ⊕ ConeExtension := Sum.inr ConeExtension.cone
    let incl : (G src).X ⟶ (G cone).X := P₂.matMap (P₁.matMap (𝟙 L.X) (Cx.coneInclSource f)) (𝟙 S.X)
    Cx.homDifferential (k := k) (G src) (G cone) incl = 0 ∧
      (barTensor (D.coyoneda d) (D.yoneda a)).d
        (crossingWord (D.coyoneda d) (D.yoneda a)
          (matrixIncl (G cone) (G d) r) (matrixIncl (G src) (G cone) incl)
          (matrixIncl _ _ l)) =
        PlanarStack.matrixPair G (a := a) (b := cone) (c := d) (l ≫ incl) r -
          PlanarStack.matrixPair G (a := a) (b := src) (c := d) l (incl ≫ r) := by
  dsimp only
  have hcl : Cx.homDifferential (k := k)
      (PlanarStack.spectatorFamily L S K f (Sum.inr ConeExtension.shiftedSource))
      (PlanarStack.spectatorFamily L S K f (Sum.inr ConeExtension.cone))
      ((PlanarStack.pairing (P := P) (k := k) (A := A) (B := B₁) (D := E)).matMap
        ((PlanarStack.pairing (P := P) (k := k) (A := A) (B := B₀) (D := B₁)).matMap
          (𝟙 L.X) (Cx.coneInclSource f)) (𝟙 S.X)) = 0 := by
    rw [PlanarStack.spectator_inclusion_d L S K f, hf, zero_comp]
    have hmid :
        (PlanarStack.pairing (P := P) (k := k) (A := A) (B := B₀) (D := B₁)).matMap L.sgn
          (0 : ((K u).hShift 1).X ⟶ (Cx.cone f).X) = 0 :=
      Mat_.hom_ext _ _ fun _ _ =>
        (PlanarStack.pairing (P := P) (k := k) (A := A) (B := B₀) (D := B₁)).map_zero_right _
    rw [hmid]
    exact Mat_.hom_ext _ _ fun _ _ =>
      (PlanarStack.pairing (P := P) (k := k) (A := A) (B := B₁) (D := E)).map_zero_left _
  exact ⟨hcl, matrix_crossing_d_of_closed_middle (PlanarStack.spectatorFamily L S K f)
    l _ r hl hcl hr⟩

end ConeBankFacesCalculus

section ExteriorSubstitutionFlagCalculus

open HomologicalComplex

variable {V : Type*} [Category V] [Abelian V]
  {A B F G Z W : ChainComplex V ℕ} (fold : A ⟶ B)

/-- The split-vertex inclusion followed by `ExteriorFlag.realize` recovers `a` (F 354–368). -/
theorem exteriorFlag_realize_inl (a : A ⟶ F) (b : B ⟶ F) (H : Homotopy a (fold ≫ b)) :
    (biprod.inl ≫ homotopyCofiber.inr (ExteriorFlag.boundary fold)) ≫
        ExteriorFlag.realize fold a b H = a :=
  (ExteriorFlag.vertices fold a b H).left

/-- The joint-vertex inclusion followed by `ExteriorFlag.realize` recovers `b` (F 354–368). -/
theorem exteriorFlag_realize_inr (a : A ⟶ F) (b : B ⟶ F) (H : Homotopy a (fold ≫ b)) :
    (biprod.inr ≫ homotopyCofiber.inr (ExteriorFlag.boundary fold)) ≫
        ExteriorFlag.realize fold a b H = b :=
  (ExteriorFlag.vertices fold a b H).right

/-- Uniqueness of `ExteriorFlag.realize`: any chain map out of `ExteriorFlag.flag fold` with the
same vertex evaluations and the same merger-edge operators equals `ExteriorFlag.realize`
(F 354–368, 498–505). -/
theorem exteriorFlag_realize_unique (a : A ⟶ F) (b : B ⟶ F) (H : Homotopy a (fold ≫ b))
    (φ : ExteriorFlag.flag fold ⟶ F)
    (hinl : (biprod.inl ≫ homotopyCofiber.inr (ExteriorFlag.boundary fold)) ≫ φ = a)
    (hinr : (biprod.inr ≫ homotopyCofiber.inr (ExteriorFlag.boundary fold)) ≫ φ = b)
    (hedge : ∀ i : ℕ, homotopyCofiber.inlX (ExteriorFlag.boundary fold) i (i + 1) rfl ≫
      φ.f (i + 1) = H.hom i (i + 1)) :
    φ = ExteriorFlag.realize fold a b H := by
  have hinr_eq : homotopyCofiber.inr (ExteriorFlag.boundary fold) ≫ φ = biprod.desc a b := by
    apply biprod.hom_ext'
    · rw [biprod.inl_desc, ← Category.assoc, hinl]
    · rw [biprod.inr_desc, ← Category.assoc, hinr]
  have hc : ∀ j : ℕ, ∃ i : ℕ, (ComplexShape.down ℕ).Rel i j := fun j => ⟨j + 1, rfl⟩
  rw [homotopyCofiber.eq_desc (φ := ExteriorFlag.boundary fold) φ hc]
  unfold ExteriorFlag.realize
  let p₁ : Σ α : A ⊞ B ⟶ F, Homotopy (ExteriorFlag.boundary fold ≫ α) 0 :=
    ⟨homotopyCofiber.inr (ExteriorFlag.boundary fold) ≫ φ,
      Homotopy.trans (Homotopy.ofEq (by simp))
        (((homotopyCofiber.inrCompHomotopy (ExteriorFlag.boundary fold) hc).compRight φ).trans
          (Homotopy.ofEq (by simp)))⟩
  let p₂ : Σ α : A ⊞ B ⟶ F, Homotopy (ExteriorFlag.boundary fold ≫ α) 0 :=
    ⟨biprod.desc a b,
      (Homotopy.ofEq (by simp only [ExteriorFlag.boundary, biprod.lift_desc,
        Category.id_comp, Preadditive.neg_comp, sub_eq_add_neg])).trans
        (Homotopy.equivSubZero H)⟩
  have hp : p₁ = p₂ := by
    rw [homotopyCofiber.descSigma_ext_iff]
    refine ⟨hinr_eq, fun i j hji => ?_⟩
    have hrel : i + 1 = j := by simpa only [ComplexShape.down_Rel] using hji
    subst hrel
    have hL : p₁.snd.hom i (i + 1) =
        homotopyCofiber.inlX (ExteriorFlag.boundary fold) i (i + 1) rfl ≫ φ.f (i + 1) := by
      simp only [p₁, Homotopy.trans_hom, Homotopy.ofEq_hom, Homotopy.compRight_hom, Pi.zero_apply,
        zero_add, add_zero, homotopyCofiber.inrCompHomotopy_hom _ hc i (i + 1) rfl]
    have hR : p₂.snd.hom i (i + 1) = H.hom i (i + 1) := by
      simp only [p₂, Homotopy.trans_hom, Homotopy.ofEq_hom, Pi.zero_apply, zero_add]
      rfl
    exact hL.trans ((hedge i).trans hR.symm)
  exact congrArg
    (fun p : Σ α : A ⊞ B ⟶ F, Homotopy (ExteriorFlag.boundary fold ≫ α) 0 =>
      homotopyCofiber.desc (ExteriorFlag.boundary fold) p.fst p.snd) hp

/-- Post-composition naturality of `ExteriorFlag.realize`: composing with any chain map `g : F ⟶ G`
composes both vertex evaluations and whiskered edge homotopies (F 354–368). -/
theorem exteriorFlag_realize_comp (a : A ⟶ F) (b : B ⟶ F) (H : Homotopy a (fold ≫ b))
    (g : F ⟶ G) :
    ExteriorFlag.realize fold a b H ≫ g =
      ExteriorFlag.realize fold (a ≫ g) (b ≫ g)
        ((H.compRight g).trans (Homotopy.ofEq (Category.assoc fold b g))) := by
  apply exteriorFlag_realize_unique fold (a ≫ g) (b ≫ g)
  · rw [← Category.assoc, exteriorFlag_realize_inl]
  · rw [← Category.assoc, exteriorFlag_realize_inr]
  · intro i
    rw [HomologicalComplex.comp_f, ← Category.assoc, ExteriorFlag.edge]
    simp only [Homotopy.trans_hom, Homotopy.compRight_hom, Homotopy.ofEq_hom, Pi.zero_apply,
      add_zero]

/-- Explicit homotopy operator of `ExteriorFlag.collision` on every pair of degrees. -/
theorem exteriorFlag_collision_hom (a : A ⟶ F) (b : B ⟶ F) (H : Homotopy a (fold ≫ b))
    (z : Z ⟶ A) (hz : z ≫ fold = 0) (i j : ℕ) :
    (ExteriorFlag.collision fold a b H z hz).hom i j = z.f i ≫ H.hom i j := by
  simp only [ExteriorFlag.collision, Homotopy.trans_hom, Homotopy.compLeft_hom,
    Homotopy.ofEq_hom, Pi.zero_apply, add_zero]

/-- Pre-composing a vanishing collision `z : Z ⟶ A` with `w : W ⟶ Z` whiskered-factors the
resulting nullhomotopy operator. -/
theorem exteriorFlag_collision_comp_left (a : A ⟶ F) (b : B ⟶ F) (H : Homotopy a (fold ≫ b))
    (w : W ⟶ Z) (z : Z ⟶ A) (hz : z ≫ fold = 0) (i j : ℕ) :
    (ExteriorFlag.collision fold a b H (w ≫ z)
        (by rw [Category.assoc, hz, comp_zero])).hom i j =
      w.f i ≫ (ExteriorFlag.collision fold a b H z hz).hom i j := by
  rw [exteriorFlag_collision_hom, exteriorFlag_collision_hom, HomologicalComplex.comp_f,
    Category.assoc]

/-- When the split evaluation agrees strictly with `fold ≫ b`, `ExteriorFlag.realize` with the
reflexive homotopy has identically zero merger-edge operators. -/
theorem exteriorFlag_realize_strict_edge (b : B ⟶ F) (i : ℕ) :
    homotopyCofiber.inlX (ExteriorFlag.boundary fold) i (i + 1) rfl ≫
      (ExteriorFlag.realize fold (fold ≫ b) b (Homotopy.refl (fold ≫ b))).f (i + 1) = 0 := by
  rw [ExteriorFlag.edge]
  rfl

end ExteriorSubstitutionFlagCalculus

section FibrewiseQuotientCalculus

open Set Function TauCeti Topology
open scoped Topology

variable {X B : Type} [TopologicalSpace X] [TopologicalSpace B]
  (p : C(X, B)) (r : X → X → Prop) (hover : ∀ x y, r x y → p x = p y)

/-- The quotient projection is surjective if and only if the underlying projection on
representatives is surjective. -/
theorem fibrewiseQuotient_projection_surjective_iff :
    Function.Surjective (FibrewiseQuotient.projection p r hover) ↔ Function.Surjective p := by
  constructor
  · intro h b
    obtain ⟨q, hq⟩ := h b
    induction q using Quot.ind with
    | _ x => exact ⟨x, hq⟩
  · intro h b
    obtain ⟨x, hx⟩ := h b
    exact ⟨Quot.mk r x, hx⟩

variable {p r hover} {W W' : TopologicalSpace.Opens B} {F F' : Type}
  [TopologicalSpace F] [TopologicalSpace F'] {s : F → F → Prop} {s' : F' → F' → Prop}

/-- Evaluating the reference-fibre coordinate `Chart.coord` on a representative recovers its chart
fibre class. -/
theorem fibrewiseQuotient_coord_mk (c : FibrewiseQuotient.Chart p r W F s) (x : X)
    (hx : p x ∈ W) :
    c.coord hover ⟨Quot.mk r x, hx⟩ = Quot.mk s (c.chart ⟨x, hx⟩).snd := by
  classical
  simp only [FibrewiseQuotient.Chart.coord, hx, ↓reduceDIte, Option.get_some]

/-- Placing any reference fibre class above `b : W` projects back to `b.val`. -/
theorem fibrewiseQuotient_projection_place (c : FibrewiseQuotient.Chart p r W F s) (b : W)
    (q : Quot s) :
    FibrewiseQuotient.projection p r hover (c.place b q) = b.val := by
  induction q using Quot.ind with
  | _ f =>
    change p (c.chart.symm (b, f)).val = b.val
    simpa only [Homeomorph.apply_symm_apply] using (c.base (c.chart.symm (b, f))).symm

/-- Reading the fibre coordinate after placing a class `q` above `b : W` recovers `q`. -/
theorem fibrewiseQuotient_coord_place (c : FibrewiseQuotient.Chart p r W F s) (b : W)
    (q : Quot s) :
    c.coord hover ⟨c.place b q, by
      change FibrewiseQuotient.projection p r hover (c.place b q) ∈ W
      rw [fibrewiseQuotient_projection_place (hover := hover) c b q]
      exact b.property⟩ = q := by
  induction q using Quot.ind with
  | _ f =>
    change c.coord hover ⟨Quot.mk r (c.chart.symm (b, f)).val, _⟩ = Quot.mk s f
    rw [fibrewiseQuotient_coord_mk]
    simp only [Subtype.coe_eta, Homeomorph.apply_symm_apply]

/-- Placing the coordinate of a quotient point above its own base point recovers the point. -/
theorem fibrewiseQuotient_place_coord (c : FibrewiseQuotient.Chart p r W F s)
    (q : FibrewiseQuotient.projection p r hover ⁻¹' (W : Set B)) :
    c.place ⟨FibrewiseQuotient.projection p r hover q.val, q.property⟩ (c.coord hover q) =
      q.val := by
  rcases q with ⟨q, hq⟩
  induction q using Quot.ind with
  | _ x =>
    rw [fibrewiseQuotient_coord_mk (hover := hover) c x hq]
    have hbase : (⟨p x, hq⟩ : W) = (c.chart ⟨x, hq⟩).fst := Subtype.ext (c.base ⟨x, hq⟩).symm
    change Quot.mk r (c.chart.symm (⟨p x, hq⟩, (c.chart ⟨x, hq⟩).snd)).val = Quot.mk r x
    rw [hbase, Prod.mk.eta, Homeomorph.symm_apply_apply]

/-- A product chart identifies the quotient fibre over every point `b : W` bijectively with the
reference fibre quotient `Quot s` (F 319–324, 392–398). -/
def fibrewiseQuotientFibreEquiv (c : FibrewiseQuotient.Chart p r W F s) (b : W) :
    Quot s ≃ {q : Quot r // FibrewiseQuotient.projection p r hover q = b.val} where
  toFun q := ⟨c.place b q, fibrewiseQuotient_projection_place (hover := hover) c b q⟩
  invFun z := c.coord hover ⟨z.val, by
    change FibrewiseQuotient.projection p r hover z.val ∈ W
    rw [z.property]
    exact b.property⟩
  left_inv q := fibrewiseQuotient_coord_place (hover := hover) c b q
  right_inv z := by
    apply Subtype.ext
    have hmem : z.val ∈ FibrewiseQuotient.projection p r hover ⁻¹' (W : Set B) := by
      change FibrewiseQuotient.projection p r hover z.val ∈ W
      rw [z.property]
      exact b.property
    have h := fibrewiseQuotient_place_coord (hover := hover) c ⟨z.val, hmem⟩
    have hb : (⟨FibrewiseQuotient.projection p r hover z.val, hmem⟩ : W) = b :=
      Subtype.ext z.property
    simpa only [hb] using h

/-- The inverse of a local product chart maps points over a smaller open `W' ≤ W` into
`p ⁻¹' W'`. -/
theorem fibrewiseQuotient_chart_symm_mem_sub (c : FibrewiseQuotient.Chart p r W F s) (hW : W' ≤ W)
    (y : W' × F) :
    (c.chart.symm (⟨y.fst.val, hW y.fst.property⟩, y.snd)).val ∈ p ⁻¹' (W' : Set B) := by
  change p (c.chart.symm (⟨y.fst.val, hW y.fst.property⟩, y.snd)).val ∈ W'
  have hb := (c.base (c.chart.symm (⟨y.fst.val, hW y.fst.property⟩, y.snd))).symm
  simp only [Homeomorph.apply_symm_apply] at hb
  rw [hb]
  exact y.fst.property

/-- Underlying restricted product homeomorphism for a chart on a smaller open `W' ≤ W`. -/
def fibrewiseQuotientChartRestrictHomeo (c : FibrewiseQuotient.Chart p r W F s) (hW : W' ≤ W) :
    (p ⁻¹' (W' : Set B)) ≃ₜ W' × F where
  toFun x := (⟨p x.val, x.property⟩, (c.chart ⟨x.val, hW x.property⟩).snd)
  invFun y := ⟨(c.chart.symm (⟨y.fst.val, hW y.fst.property⟩, y.snd)).val,
    fibrewiseQuotient_chart_symm_mem_sub c hW y⟩
  left_inv x := by
    apply Subtype.ext
    have hb : (⟨p x.val, hW x.property⟩ : W) = (c.chart ⟨x.val, hW x.property⟩).fst :=
      Subtype.ext (c.base ⟨x.val, hW x.property⟩).symm
    change (c.chart.symm (⟨p x.val, hW x.property⟩, (c.chart ⟨x.val, hW x.property⟩).snd)).val =
      x.val
    rw [hb, Prod.mk.eta, Homeomorph.symm_apply_apply]
  right_inv := fun ⟨b, f⟩ => by
    apply Prod.ext
    · apply Subtype.ext
      have hb := (c.base (c.chart.symm (⟨b.val, hW b.property⟩, f))).symm
      simpa only [Homeomorph.apply_symm_apply] using hb
    · simp only [Subtype.coe_eta, Homeomorph.apply_symm_apply]
  continuous_toFun :=
    Continuous.prodMk
      ((p.continuous.comp continuous_subtypeVal).subtype_mk fun x : p ⁻¹' (W' : Set B) =>
        x.property)
      (continuous_snd.comp (c.chart.continuous.comp
        (continuous_subtypeVal.subtype_mk fun x : p ⁻¹' (W' : Set B) => hW x.property)))
  continuous_invFun :=
    (continuous_subtypeVal.comp (c.chart.symm.continuous.comp
      (Continuous.prodMk
        ((continuous_subtypeVal.comp continuous_fst).subtype_mk fun y : W' × F =>
          hW y.fst.property)
        continuous_snd))).subtype_mk (fibrewiseQuotient_chart_symm_mem_sub c hW)

/-- Restrict a local product chart `Chart p r W F s` to any smaller open subset `W' ≤ W`. -/
def fibrewiseQuotientChartRestrict (c : FibrewiseQuotient.Chart p r W F s) (hW : W' ≤ W) :
    FibrewiseQuotient.Chart p r W' F s where
  chart := fibrewiseQuotientChartRestrictHomeo c hW
  base _ := rfl
  agrees x y := by
    change r x.val y.val ↔
      (⟨p x.val, x.property⟩ : W') = ⟨p y.val, y.property⟩ ∧
        s (c.chart ⟨x.val, hW x.property⟩).snd (c.chart ⟨y.val, hW y.property⟩).snd
    rw [c.agrees ⟨x.val, hW x.property⟩ ⟨y.val, hW y.property⟩]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨Subtype.ext ?_, h2⟩
      have hx := c.base ⟨x.val, hW x.property⟩
      have hy := c.base ⟨y.val, hW y.property⟩
      exact hx.symm.trans ((congrArg Subtype.val h1).trans hy)
    · rintro ⟨h1, h2⟩
      refine ⟨Subtype.ext ?_, h2⟩
      have hx := c.base ⟨x.val, hW x.property⟩
      have hy := c.base ⟨y.val, hW y.property⟩
      exact hx.trans ((congrArg Subtype.val h1).trans hy.symm)

/-- Transport a local product chart along a homeomorphism `e : F ≃ₜ F'` respecting the fibre
relations. -/
def fibrewiseQuotientChartTransport (c : FibrewiseQuotient.Chart p r W F s) (e : F ≃ₜ F')
    (he : ∀ u v : F, s u v ↔ s' (e u) (e v)) :
    FibrewiseQuotient.Chart p r W F' s' where
  chart := c.chart.trans (Homeomorph.prodCongr (Homeomorph.refl W) e)
  base x := c.base x
  agrees x y := by
    rw [c.agrees x y, he]
    rfl

/-- Path lifting on the geometric quotient: every locally trivial fibrewise quotient admits
continuous lifts of paths in `B` from any starting point in the fibre over `γ 0` (F 392–398). -/
theorem fibrewiseQuotient_path_lifting (p : C(X, B)) (r : X → X → Prop)
    (hover : ∀ x y, r x y → p x = p y)
    (W : B → TopologicalSpace.Opens B) (hb : ∀ b, b ∈ W b)
    (F : B → Type) [∀ b, TopologicalSpace (F b)] (rel : ∀ b, F b → F b → Prop)
    (charts : ∀ b, FibrewiseQuotient.Chart p r (W b) (F b) (rel b))
    (γ : C(unitInterval, B)) (q₀ : Quot r)
    (h₀ : FibrewiseQuotient.projection p r hover q₀ = γ 0) :
    ∃ lift : C(unitInterval, Quot r),
      (∀ t, FibrewiseQuotient.projection p r hover (lift t) = γ t) ∧ lift 0 = q₀ := by
  have hserre := FibrewiseQuotient.serreFibration_projection p r hover W hb F rel charts
  let start : C(Fin 0 → unitInterval, Quot r) := ⟨fun _ => q₀, continuous_const⟩
  let H : C(unitInterval × (Fin 0 → unitInterval), B) :=
    ⟨fun z => γ z.fst, γ.continuous.comp continuous_fst⟩
  obtain ⟨g, hg, hg₀⟩ := TauCeti.TopCat.mem_serreFibrations_iff_cube.mp hserre 0 start H
    (fun _ => h₀.symm)
  let pt : Fin 0 → unitInterval := Fin.elim0
  refine ⟨⟨fun t => g (t, pt), g.continuous.comp (continuous_id.prodMk continuous_const)⟩,
    fun t => ?_, ?_⟩
  · exact congrFun hg (t, pt)
  · exact hg₀ pt

/-- Pillar 2 Package unifying `ExteriorConeReduction`, `ConeBankFaces`,
`ExteriorSubstitutionFlag`, and `FibrewiseQuotient`. -/
structure ExteriorReductionQuotientPackage
    {k R A B₀ B₁ E J : Type} [CommRing R] [Invertible (2 : R)] [CommRing k] [Algebra k R]
    {P : Gl2.Pigments R}
    {C₁ C₂ C₁' C₂' : GComplex k} (f : GComplex.Hom C₁ C₂)
    (rA : GComplex.DeformationRetract C₁ C₁') (rB : GComplex.DeformationRetract C₂ C₂')
    (L : Gl2.Tangle.Cx (Gl2.Tangle.FoamCat P k (A ⊕ B₀)))
    (S : Gl2.Tangle.Cx (Gl2.Tangle.FoamCat P k (B₁ ⊕ E)))
    (K : J → Gl2.Tangle.Cx (Gl2.Tangle.FoamCat P k (B₀ ⊕ B₁))) {u v : J} (φ : K u ⟶ K v)
    {V : Type*} [Category V] [Abelian V]
    {Ch₁ Ch₂ ChF : ChainComplex V ℕ} (fold : Ch₁ ⟶ Ch₂)
    (a : Ch₁ ⟶ ChF) (b : Ch₂ ⟶ ChF) (H : Homotopy a (fold ≫ b))
    {X Base : Type} [TopologicalSpace X] [TopologicalSpace Base]
    (p : C(X, Base)) (rel : X → X → Prop) (hover : ∀ x y, rel x y → p x = p y) : Prop where
  /-- The bilateral cone reduction projection is a bigraded quasi-isomorphism. -/
  bilateralQuasiIso : (bilateralCone f rA rB).project.QuasiIso
  /-- The projection-cone remainder vanishes in one step on every chain. -/
  sourceProjectionZero : ∀ x,
    (GComplex.cone rA.project).cutRemainder (ExteriorChart.projectionStep rA) x = 0
  /-- The cone inclusion differential recovers the attaching map via `coneProjTarget`. -/
  coneInclRecoversMap :
    Gl2.Tangle.Cx.homDifferential (k := k) ((K u).hShift 1) (Gl2.Tangle.Cx.cone φ)
      (Gl2.Tangle.Cx.coneInclSource φ) ≫ Gl2.Tangle.Cx.coneProjTarget φ = φ.f
  /-- The two-sided spectator cone inclusion has the exact off-diagonal parity differential. -/
  spectatorInclusionD :
    let G := PlanarStack.spectatorFamily L S K φ
    let P₁ := PlanarStack.pairing (P := P) (k := k) (A := A) (B := B₀) (D := B₁)
    let P₂ := PlanarStack.pairing (P := P) (k := k) (A := A) (B := B₁) (D := E)
    Gl2.Tangle.Cx.homDifferential (k := k)
        (G (Sum.inr Gl2.Tangle.FoamCat.ConeExtension.shiftedSource))
        (G (Sum.inr Gl2.Tangle.FoamCat.ConeExtension.cone))
        (P₂.matMap (P₁.matMap (𝟙 L.X) (Gl2.Tangle.Cx.coneInclSource φ)) (𝟙 S.X)) =
      P₂.matMap (P₁.matMap L.sgn (φ.f ≫ Gl2.Tangle.Cx.coneInclTarget φ)) (𝟙 S.X)
  /-- `ExteriorFlag.realize` retains both independent vertex evaluations and all merger edges. -/
  flagRealization :
    ((biprod.inl ≫ HomologicalComplex.homotopyCofiber.inr (ExteriorFlag.boundary fold)) ≫
        ExteriorFlag.realize fold a b H = a) ∧
    ((biprod.inr ≫ HomologicalComplex.homotopyCofiber.inr (ExteriorFlag.boundary fold)) ≫
        ExteriorFlag.realize fold a b H = b) ∧
    (∀ i : ℕ, HomologicalComplex.homotopyCofiber.inlX (ExteriorFlag.boundary fold) i (i + 1) rfl ≫
        (ExteriorFlag.realize fold a b H).f (i + 1) = H.hom i (i + 1))
  /-- The fibrewise quotient projection is a Serre fibration. -/
  quotientSerre :
    TauCeti.TopCat.serreFibrations (_root_.TopCat.ofHom (FibrewiseQuotient.projection p rel hover))

/-- Construct `ExteriorReductionQuotientPackage` from bilateral cone retracts, spectator foam
data, a directed exterior substitution flag, and local product charts for the fibrewise
quotient. -/
theorem exteriorReductionQuotientPackage
    {k R A B₀ B₁ E J : Type} [CommRing R] [Invertible (2 : R)] [CommRing k] [Algebra k R]
    {P : Gl2.Pigments R}
    {C₁ C₂ C₁' C₂' : GComplex k} (f : GComplex.Hom C₁ C₂)
    (rA : GComplex.DeformationRetract C₁ C₁') (rB : GComplex.DeformationRetract C₂ C₂')
    (L : Gl2.Tangle.Cx (Gl2.Tangle.FoamCat P k (A ⊕ B₀)))
    (S : Gl2.Tangle.Cx (Gl2.Tangle.FoamCat P k (B₁ ⊕ E)))
    (K : J → Gl2.Tangle.Cx (Gl2.Tangle.FoamCat P k (B₀ ⊕ B₁))) {u v : J} (φ : K u ⟶ K v)
    {V : Type*} [Category V] [Abelian V]
    {Ch₁ Ch₂ ChF : ChainComplex V ℕ} (fold : Ch₁ ⟶ Ch₂)
    (a : Ch₁ ⟶ ChF) (b : Ch₂ ⟶ ChF) (H : Homotopy a (fold ≫ b))
    {X Base : Type} [TopologicalSpace X] [TopologicalSpace Base]
    (p : C(X, Base)) (rel : X → X → Prop) (hover : ∀ x y, rel x y → p x = p y)
    (W : Base → TopologicalSpace.Opens Base) (hb : ∀ b, b ∈ W b)
    (F : Base → Type) [∀ b, TopologicalSpace (F b)] (frel : ∀ b, F b → F b → Prop)
    (charts : ∀ b, FibrewiseQuotient.Chart p rel (W b) (F b) (frel b)) :
    ExteriorReductionQuotientPackage f rA rB L S K φ fold a b H p rel hover where
  bilateralQuasiIso := bilateralCone_project_quasiIso f rA rB
  sourceProjectionZero := ExteriorChart.projection_remainder rA
  coneInclRecoversMap := cone_inclusion_d_comp_projTarget φ
  spectatorInclusionD := PlanarStack.spectator_inclusion_d L S K φ
  flagRealization :=
    ⟨exteriorFlag_realize_inl fold a b H, exteriorFlag_realize_inr fold a b H,
      ExteriorFlag.edge fold a b H⟩
  quotientSerre := FibrewiseQuotient.serreFibration_projection p rel hover W hb F frel charts

end FibrewiseQuotientCalculus

end ExteriorReductionQuotient

/-! ## Section 3: Moving Apertures, Input Boundary, String Cuts, Core Cylinder & Port Potential -/

section ApertureCylinderPotential

section MovingApertureFamiliesCalculus

open MeridionalCut

variable {P Q R W : Type} [TopologicalSpace P] [TopologicalSpace Q]
  [TopologicalSpace R] [TopologicalSpace W]

/-- Recutting a moving cover onto itself is the identity on markings (F 354–368). -/
theorem movingCover_recut_refl [CompactSpace P] [T2Space P] [T2Space W]
    (T : ThomModel) (E : MovingCover P W) (m : E.Marking T) :
    E.recut T E m = m :=
  (E.cut T).apply_symm_apply m

/-- The inverse of a recutting equivalence is recutting in the opposite direction. -/
theorem movingCover_recut_symm [CompactSpace P] [T2Space P] [T2Space W]
    (T : ThomModel) (E E' : MovingCover P W) :
    (E.recut T E').symm = E'.recut T E := by
  ext m
  rfl

/-- Applying a recutting equivalence followed by its opposite recovers the original marking. -/
theorem movingCover_recut_inv_left [CompactSpace P] [T2Space P] [T2Space W]
    (T : ThomModel) (E E' : MovingCover P W) (m : E.Marking T) :
    E'.recut T E (E.recut T E' m) = m :=
  (E.recut_trans T E' E m).trans (movingCover_recut_refl T E m)

/-- Cutting a reparametrized global lifted germ agrees with restricting its cut marking. -/
theorem movingCover_cut_restrict [CompactSpace P] [T2Space P] [T2Space W]
    [CompactSpace Q] [T2Space Q]
    (T : ThomModel) (E : MovingCover P W) (u : C(Q, P)) (G : LiftedGerm T (P × W)) :
    (E.baseChange u).cut T (reparametrize T u G) = E.restrictMarking T u (E.cut T G) := by
  apply Subtype.ext
  funext i
  exact LiftedGerm.ext_reading fun _ => rfl

/-- Sewing a doubly restricted marking along `u : C(Q, P)` and `v : C(R, Q)` agrees with
reparametrizing the sewn global lifted germ along `u.comp v` (F 313–324, 354–368). -/
theorem movingCover_sew_restrict_comp [CompactSpace P] [T2Space P] [T2Space W]
    [CompactSpace Q] [T2Space Q] [CompactSpace R] [T2Space R]
    (T : ThomModel) (E : MovingCover P W) (u : C(Q, P)) (v : C(R, Q)) (m : E.Marking T) :
    (((E.baseChange u).baseChange v).cut T).symm
        ((E.baseChange u).restrictMarking T v (E.restrictMarking T u m)) =
      reparametrize T (u.comp v) ((E.cut T).symm m) := by
  rw [(E.baseChange u).sew_restrict T v, E.sew_restrict T u]
  exact LiftedGerm.ext_reading fun _ => rfl

/-- The simplicial aperture-change isomorphism `chartIso` is reflexive (F 354–368). -/
theorem movingCover_chartIso_refl [CompactSpace P] [T2Space P] [T2Space W]
    (T : ThomModel) (E : MovingCover P W) :
    E.chartIso T E = Iso.refl _ := by
  unfold MovingCover.chartIso
  exact Iso.self_symm_id _

/-- The inverse of `chartIso` from `E` to `E'` is `chartIso` from `E'` to `E`. -/
theorem movingCover_chartIso_symm [CompactSpace P] [T2Space P] [T2Space W]
    (T : ThomModel) (E E' : MovingCover P W) :
    (E.chartIso T E').symm = E'.chartIso T E := by
  unfold MovingCover.chartIso
  simp only [Iso.trans_symm, Iso.symm_symm_eq]

/-- Simplicial cocycle law for `chartIso` across three moving covers (F 354–368). -/
theorem movingCover_chartIso_trans [CompactSpace P] [T2Space P] [T2Space W]
    (T : ThomModel) (E E' E'' : MovingCover P W) :
    E.chartIso T E' ≪≫ E'.chartIso T E'' = E.chartIso T E'' := by
  unfold MovingCover.chartIso
  rw [Iso.trans_assoc, ← Iso.trans_assoc (familySewing T E'.track E'.track_cover).symm,
    Iso.symm_self_id, Iso.refl_trans]

/-- Applying `chartAction` with the same cover and the identity chain map gives the identity
morphism on simplicial chains. -/
theorem movingCover_chartAction_id {k : Type} [CommRing k] {A : GComplex k}
    [CompactSpace P] [T2Space P] [T2Space W]
    (T : ThomModel) (E : MovingCover P W) (q : ℤ) :
    E.chartAction T E (GComplex.Hom.id A) q = 𝟙 _ := by
  unfold MovingCover.chartAction
  rw [movingCover_chartIso_refl, Iso.refl_hom]
  have hmapId : SSet.chainComplexMap (𝟙 (patchFamilies T E.track)) (A.quantumCochains q) = 𝟙 _ :=
    HomologicalComplex.hom_ext _ _ fun n => Limits.Sigma.hom_ext _ _ fun s => by
      change (patchFamilies T E.track).ιChainComplex s ≫
          (SSet.chainComplexMap (𝟙 (patchFamilies T E.track)) (A.quantumCochains q)).f n =
        (patchFamilies T E.track).ιChainComplex s ≫ 𝟙 _
      rw [SSet.ι_chainComplexMap_f, Category.comp_id]
      rfl
  rw [hmapId, Category.id_comp]
  have hid : (GComplex.Hom.id A).quantumCochains q = 𝟙 (A.quantumCochains q) := by
    ext n x
    rfl
  rw [hid, (SSet.chainComplexFunctor _).map_id, NatTrans.id_app]

/-- Two-variable functoriality of `MovingCover.chartAction`: composing recutting actions composes
both the moving covers and the bigraded foam chain maps (F 354–368). -/
theorem movingCover_chartAction_comp {k : Type} [CommRing k] {A B D : GComplex k}
    [CompactSpace P] [T2Space P] [T2Space W]
    (T : ThomModel) (E E' E'' : MovingCover P W)
    (f : GComplex.Hom A B) (g : GComplex.Hom B D) (q : ℤ) :
    E.chartAction T E' f q ≫ E'.chartAction T E'' g q =
      E.chartAction T E'' (g.comp f) q := by
  unfold MovingCover.chartAction
  have hnat : ((SSet.chainComplexFunctor _).map (f.quantumCochains q)).app
        (patchFamilies T E'.track) ≫
      SSet.chainComplexMap (E'.chartIso T E'').hom (B.quantumCochains q) =
      SSet.chainComplexMap (E'.chartIso T E'').hom (A.quantumCochains q) ≫
        ((SSet.chainComplexFunctor _).map (f.quantumCochains q)).app
          (patchFamilies T E''.track) :=
    (((SSet.chainComplexFunctor _).map (f.quantumCochains q)).naturality
      (E'.chartIso T E'').hom).symm
  rw [Category.assoc, reassoc_of% hnat]
  have hcompIso : (E.chartIso T E').hom ≫ (E'.chartIso T E'').hom = (E.chartIso T E'').hom :=
    congrArg Iso.hom (movingCover_chartIso_trans T E E' E'')
  have hmapComp :
      SSet.chainComplexMap (E.chartIso T E').hom (A.quantumCochains q) ≫
          SSet.chainComplexMap (E'.chartIso T E'').hom (A.quantumCochains q) =
        SSet.chainComplexMap (E.chartIso T E'').hom (A.quantumCochains q) :=
    HomologicalComplex.hom_ext _ _ fun n => Limits.Sigma.hom_ext _ _ fun s => by
      change (patchFamilies T E.track).ιChainComplex s ≫
          ((SSet.chainComplexMap (E.chartIso T E').hom (A.quantumCochains q)).f n ≫
            (SSet.chainComplexMap (E'.chartIso T E'').hom (A.quantumCochains q)).f n) =
        (patchFamilies T E.track).ιChainComplex s ≫
          (SSet.chainComplexMap (E.chartIso T E'').hom (A.quantumCochains q)).f n
      rw [← Category.assoc, SSet.ι_chainComplexMap_f, SSet.ι_chainComplexMap_f,
        SSet.ι_chainComplexMap_f, ← hcompIso]
      rfl
  rw [← Category.assoc, hmapComp]
  congr 1
  have hcompQ : f.quantumCochains q ≫ g.quantumCochains q = (g.comp f).quantumCochains q := by
    ext n x
    rfl
  rw [← NatTrans.comp_app, ← (SSet.chainComplexFunctor _).map_comp, hcompQ]

/-- Any strict bigraded chain isomorphism induces an isomorphism of moving-aperture simplicial
chain complexes via `MovingCover.chartAction`. -/
def movingCoverChartActionIso {k : Type} [CommRing k] {A B : GComplex k}
    [CompactSpace P] [T2Space P] [T2Space W]
    (T : ThomModel) (E E' : MovingCover P W) (e : GComplex.ChainIso A B) (q : ℤ) :
    (patchFamilies T E.track).chainComplex (A.quantumCochains q) ≅
      (patchFamilies T E'.track).chainComplex (B.quantumCochains q) where
  hom := E.chartAction T E' e.hom q
  inv := E'.chartAction T E e.inv q
  hom_inv_id := by
    rw [movingCover_chartAction_comp]
    have hcomp : e.inv.comp e.hom = GComplex.Hom.id A := by
      cases e with
      | mk hom inv li ri =>
        cases hom
        cases inv
        simp only [GComplex.Hom.comp, GComplex.Hom.id]
        congr 1
        exact LinearMap.ext fun x => li x
    rw [hcomp, movingCover_chartAction_id]
  inv_hom_id := by
    rw [movingCover_chartAction_comp]
    have hcomp : e.hom.comp e.inv = GComplex.Hom.id B := by
      cases e with
      | mk hom inv li ri =>
        cases hom
        cases inv
        simp only [GComplex.Hom.comp, GComplex.Hom.id]
        congr 1
        exact LinearMap.ext fun x => ri x
    rw [hcomp, movingCover_chartAction_id]

/-- At constant unit rotation angle `1`, `rotatingMovieCover` reduces strictly to the static
`moviePatch` cover. -/
theorem rotatingMovieCover_const_one_plot (r : I) (i : Bool × Option Bool) (p : P)
    (x : I × AperturePatch r i.snd) :
    (rotatingMovieCover r (ContinuousMap.const P 1)).plot i (p, x) = moviePatch r i x := by
  simp only [rotatingMovieCover, ContinuousMap.coe_mk, ContinuousMap.const_apply, one_mul]

end MovingApertureFamiliesCalculus

section InputBoundaryCalculus

open Set Filter Function Manifold Bundle TauCeti
open scoped ContDiff Manifold Topology TauCeti.ManifoldWeakWhitney

variable {V K N : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [TopologicalSpace K] {J : ModelWithCorners ℝ V K}
  [TopologicalSpace N] [ChartedSpace K N] [IsManifold J ∞ N]

/-- Along any continuous path in `LinearInputConfiguration`, supported local linear sections force
the ambient interior-point status of the `i`-th framed centre to agree at both endpoints
(F l.393–398). -/
theorem linearSections_interior_const_along_path {n : ℕ} {U : TopologicalSpace.Opens N}
    {o : _root_.Orientation ℝ (Fin 3 → ℝ) (Fin 3)}
    {a : TauCeti.Manifold.Orientation J N (Fin 3)}
    (h : HasSupportedLinearSections n U o a) (i : Fin n)
    (γ : C(unitInterval, LinearInputConfiguration n U o a)) :
    J.IsInteriorPoint ((γ 0).val i).proj ↔ J.IsInteriorPoint ((γ 1).val i).proj := by
  have hc := (h.locallyConstant_interior i).comp_continuous γ.continuous
  exact iff_of_eq (hc.apply_eq_of_preconnectedSpace 0 1)

/-- Along any continuous path in `PositiveInputConfiguration`, supported local ball sections force
the ambient interior-point status of every point in every labelled ball to agree at both endpoints
(F l.393–398). -/
theorem ballSections_interior_const_along_path {n : ℕ} {U : TopologicalSpace.Opens N}
    {o : TauCeti.Manifold.Orientation (𝓡∂ 3)
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) (Fin 3)}
    {a : TauCeti.Manifold.Orientation J N (Fin 3)}
    (h : HasSupportedBallSections n U o a) (i : Fin n)
    (x : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1)
    (γ : C(unitInterval, PositiveInputConfiguration n U o a)) :
    J.IsInteriorPoint ((γ 0).val i x) ↔ J.IsInteriorPoint ((γ 1).val i x) := by
  have hc := (h.locallyConstant_interior i x).comp_continuous γ.continuous
  exact iff_of_eq (hc.apply_eq_of_preconnectedSpace 0 1)

/-- On any preconnected subset of `LinearInputConfiguration`, supported local linear sections
force all configurations in that subset to have the same ambient interior status at centre `i`. -/
theorem linearSections_interior_const_on_preconnected {n : ℕ} {U : TopologicalSpace.Opens N}
    {o : _root_.Orientation ℝ (Fin 3 → ℝ) (Fin 3)}
    {a : TauCeti.Manifold.Orientation J N (Fin 3)}
    (h : HasSupportedLinearSections n U o a) (i : Fin n)
    {S : Set (LinearInputConfiguration n U o a)} (hS : IsPreconnected S)
    {b₀ b₁ : LinearInputConfiguration n U o a} (hb₀ : b₀ ∈ S) (hb₁ : b₁ ∈ S) :
    J.IsInteriorPoint (b₀.val i).proj ↔ J.IsInteriorPoint (b₁.val i).proj :=
  iff_of_eq ((h.locallyConstant_interior i).apply_eq_of_isPreconnected hS hb₀ hb₁)

/-- On any preconnected subset of `PositiveInputConfiguration`, supported local ball sections
force all configurations in that subset to share the same ambient interior status at `(i, x)`. -/
theorem ballSections_interior_const_on_preconnected {n : ℕ} {U : TopologicalSpace.Opens N}
    {o : TauCeti.Manifold.Orientation (𝓡∂ 3)
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) (Fin 3)}
    {a : TauCeti.Manifold.Orientation J N (Fin 3)}
    (h : HasSupportedBallSections n U o a) (i : Fin n)
    (x : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1)
    {S : Set (PositiveInputConfiguration n U o a)} (hS : IsPreconnected S)
    {b₀ b₁ : PositiveInputConfiguration n U o a} (hb₀ : b₀ ∈ S) (hb₁ : b₁ ∈ S) :
    J.IsInteriorPoint (b₀.val i x) ↔ J.IsInteriorPoint (b₁.val i x) :=
  iff_of_eq ((h.locallyConstant_interior i x).apply_eq_of_isPreconnected hS hb₀ hb₁)

/-- Complement boundary-stratum predicate `¬ J.IsInteriorPoint` is also locally constant under
supported local linear sections. -/
theorem linearSections_not_interior_locallyConstant {n : ℕ} {U : TopologicalSpace.Opens N}
    {o : _root_.Orientation ℝ (Fin 3 → ℝ) (Fin 3)}
    {a : TauCeti.Manifold.Orientation J N (Fin 3)}
    (h : HasSupportedLinearSections n U o a) (i : Fin n) :
    IsLocallyConstant (fun b : LinearInputConfiguration n U o a =>
      ¬ J.IsInteriorPoint (b.val i).proj) :=
  (h.locallyConstant_interior i).comp (fun p => ¬ p)

/-- Path obstruction for supported local linear sections: any continuous path in configuration
space moving a framed centre from the ambient interior to the ambient boundary rules out
`HasSupportedLinearSections` (F l.378–398). -/
theorem not_hasSupportedLinearSections_of_stratum_crossing {n : ℕ} {U : TopologicalSpace.Opens N}
    {o : _root_.Orientation ℝ (Fin 3 → ℝ) (Fin 3)}
    {a : TauCeti.Manifold.Orientation J N (Fin 3)} (i : Fin n)
    (γ : C(unitInterval, LinearInputConfiguration n U o a))
    (h₀ : J.IsInteriorPoint ((γ 0).val i).proj)
    (h₁ : ¬ J.IsInteriorPoint ((γ 1).val i).proj) :
    ¬ HasSupportedLinearSections n U o a := fun h =>
  h₁ ((linearSections_interior_const_along_path h i γ).mp h₀)

/-- Path obstruction for supported local ball sections: any continuous path in configuration space
carrying a ball point from the ambient interior to the ambient boundary rules out
`HasSupportedBallSections` (F l.378–398). -/
theorem not_hasSupportedBallSections_of_stratum_crossing {n : ℕ} {U : TopologicalSpace.Opens N}
    {o : TauCeti.Manifold.Orientation (𝓡∂ 3)
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) (Fin 3)}
    {a : TauCeti.Manifold.Orientation J N (Fin 3)} (i : Fin n)
    (x : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1)
    (γ : C(unitInterval, PositiveInputConfiguration n U o a))
    (h₀ : J.IsInteriorPoint ((γ 0).val i x))
    (h₁ : ¬ J.IsInteriorPoint ((γ 1).val i x)) :
    ¬ HasSupportedBallSections n U o a := fun h =>
  h₁ ((ballSections_interior_const_along_path h i x γ).mp h₀)

/-- Universal-negation reformulation of the half-space boundary obstruction:
`HasSupportedLinearSections` cannot hold for every ambient orientation on the unrestricted
half-space `⊤` (F l.378–398). -/
theorem not_forall_halfSpace_hasSupportedLinearSections
    (o : _root_.Orientation ℝ (Fin 3 → ℝ) (Fin 3)) :
    ¬ ∀ a : TauCeti.Manifold.Orientation (𝓡∂ 3) (EuclideanHalfSpace 3) (Fin 3),
      HasSupportedLinearSections 1 ⊤ o a := by
  intro hall
  obtain ⟨a, ha⟩ := exists_halfSpace_not_hasSupportedLinearSections o
  exact ha (hall a)

end InputBoundaryCalculus

section IntermediateStringCutsCalculus

open Opposite Set TopologicalSpace AlgebraicTopology TauCeti

variable {L M : Type} (X : SimplicialObject TopCat.{0})

/-- Membership in a string-cut chart `IntermediateStringCuts.chart` is characterized edgewise by
all 1-simplices of `n.unop` (F 399–404, 498–505). -/
theorem stringCuts_mem_chart_iff (U : L → Opens (X _⦋1⦌)) (n : SimplexCategoryᵒᵖ)
    (t : IntermediateStringCuts.Cuts (L := L) n) (x : X.obj n) :
    x ∈ IntermediateStringCuts.chart X U n t ↔
      ∀ e : ⦋1⦌ ⟶ n.unop, X.map e.op x ∈ U (t e) := by
  simp only [IntermediateStringCuts.chart, mem_iInter, mem_preimage]
  rfl

/-- Every string-cut chart is contained in the edge preimage of the assigned open `U (t e)`. -/
theorem stringCuts_chart_subset_edge (U : L → Opens (X _⦋1⦌)) (n : SimplexCategoryᵒᵖ)
    (t : IntermediateStringCuts.Cuts (L := L) n) (e : ⦋1⦌ ⟶ n.unop) :
    IntermediateStringCuts.chart X U n t ⊆ X.map e.op ⁻¹' (U (t e) : Set _) :=
  fun _ hx => (stringCuts_mem_chart_iff X U n t _).mp hx e

/-- String-cut charts are monotone in the arrow-level open cover `U`. -/
theorem stringCuts_chart_mono {U V : L → Opens (X _⦋1⦌)} (hUV : ∀ l, U l ≤ V l)
    (n : SimplexCategoryᵒᵖ) (t : IntermediateStringCuts.Cuts (L := L) n) :
    IntermediateStringCuts.chart X U n t ⊆ IntermediateStringCuts.chart X V n t :=
  fun _ hx => (stringCuts_mem_chart_iff X V n t _).mpr fun e =>
    hUV (t e) ((stringCuts_mem_chart_iff X U n t _).mp hx e)

/-- Common refinement of two arrow-level open covers `U` and `V` computes pairwise intersections
of string-cut charts in every string degree `n`. -/
theorem stringCuts_chart_inter (U : L → Opens (X _⦋1⦌)) (V : M → Opens (X _⦋1⦌))
    (n : SimplexCategoryᵒᵖ) (t : IntermediateStringCuts.Cuts (L := L) n)
    (s : IntermediateStringCuts.Cuts (L := M) n) :
    IntermediateStringCuts.chart X U n t ∩ IntermediateStringCuts.chart X V n s =
      IntermediateStringCuts.chart X (fun p : L × M => U p.fst ⊓ V p.snd) n
        (fun e => (t e, s e)) := by
  ext x
  simp only [mem_inter_iff, stringCuts_mem_chart_iff]
  exact ⟨fun ⟨h1, h2⟩ e => ⟨h1 e, h2 e⟩, fun h => ⟨fun e => (h e).left, fun e => (h e).right⟩⟩

/-- If `U` and `V` each cover the arrow space `X _⦋1⦌`, then their product intersection cover
`fun p => U p.fst ⊓ V p.snd` covers every string degree `n`. -/
theorem stringCuts_covers_inter (U : L → Opens (X _⦋1⦌)) (V : M → Opens (X _⦋1⦌))
    (hU : ∀ y : X _⦋1⦌, ∃ l, y ∈ U l) (hV : ∀ y : X _⦋1⦌, ∃ m, y ∈ V m)
    (n : SimplexCategoryᵒᵖ) :
    ⋃ t, IntermediateStringCuts.chart X (fun p : L × M => U p.fst ⊓ V p.snd) n t = univ := by
  apply IntermediateStringCuts.covers X (fun p : L × M => U p.fst ⊓ V p.snd)
  intro y
  obtain ⟨l, hl⟩ := hU y
  obtain ⟨m, hm⟩ := hV y
  exact ⟨(l, m), hl, hm⟩

/-- At every string degree `n`, the small-string subcomplex inclusion is a monomorphism in
`SSet`. -/
theorem stringCuts_inclusion_app_mono (U : L → Opens (X _⦋1⦌)) (n : SimplexCategoryᵒᵖ) :
    Mono ((IntermediateStringCuts.inclusion X U).app n) := by
  change Mono ((X.obj n).smallSingularSubcomplex (IntermediateStringCuts.chart X U n)).ι
  infer_instance

/-- Levelwise quasi-isomorphism for `IntermediateStringCuts.compare`: whenever `U` covers the arrow
space `X _⦋1⦌`, the comparison map at every string degree `n` is a quasi-isomorphism of chain
complexes (F 378–438, 498–522). -/
theorem stringCuts_compare_levelwise_quasiIso {A : Type 1} [Category.{0} A] [Abelian A]
    [HasCoproducts.{0} A] (U : L → Opens (X _⦋1⦌)) (K : SimplicialObject A)
    (cover : ∀ y : X _⦋1⦌, ∃ l, y ∈ U l) (n : ℕ) :
    QuasiIso ((IntermediateStringCuts.compare X U K).app (op ⦋n⦌)) := by
  change QuasiIso (((SSet.chainComplexFunctor A).map (𝟙 (K.obj (op ⦋n⦌)))).app _ ≫
    SSet.chainComplexMap ((X.obj (op ⦋n⦌)).smallSingularSubcomplex
      (IntermediateStringCuts.chart X U _)).ι _)
  rw [(SSet.chainComplexFunctor A).map_id, NatTrans.id_app, Category.id_comp]
  exact quasiIso_chainComplexMap_smallSingularSubcomplex_ι (K.obj (op ⦋n⦌))
    (IntermediateStringCuts.chart X U (op ⦋n⦌))
    (IntermediateStringCuts.isOpen_chart X U _)
    (IntermediateStringCuts.covers X U cover _)

/-- Naturality of `IntermediateStringCuts.compare` in the coefficient simplicial object `K`. -/
theorem stringCuts_compare_natural_coeff {A : Type 1} [Category.{0} A] [Abelian A]
    [HasCoproducts.{0} A] (U : L → Opens (X _⦋1⦌)) {K K' : SimplicialObject A} (φ : K ⟶ K')
    (n : SimplexCategoryᵒᵖ) :
    (Functor.whiskerRight (NatTrans.prod' φ (𝟙 (IntermediateStringCuts.small X U)))
        (Functor.uncurry.obj (SSet.chainComplexFunctor A))).app n ≫
      (IntermediateStringCuts.compare X U K').app n =
    (IntermediateStringCuts.compare X U K).app n ≫
      (Functor.whiskerRight (NatTrans.prod' φ (𝟙 (X ⋙ TopCat.toSSet)))
        (Functor.uncurry.obj (SSet.chainComplexFunctor A))).app n := by
  let F := Functor.uncurry.obj (SSet.chainComplexFunctor A)
  have hnat : NatTrans.prod' φ (𝟙 (IntermediateStringCuts.small X U)) ≫
        NatTrans.prod' (𝟙 K') (IntermediateStringCuts.inclusion X U) =
      NatTrans.prod' (𝟙 K) (IntermediateStringCuts.inclusion X U) ≫
        NatTrans.prod' φ (𝟙 (X ⋙ TopCat.toSSet)) := by
    apply NatTrans.ext
    funext m
    refine Prod.ext ?_ ?_
    · change φ.app m ≫ 𝟙 (K'.obj m) = 𝟙 (K.obj m) ≫ φ.app m
      rw [Category.comp_id, Category.id_comp]
    · change 𝟙 _ ≫ (IntermediateStringCuts.inclusion X U).app m =
        (IntermediateStringCuts.inclusion X U).app m ≫ 𝟙 _
      rw [Category.id_comp, Category.comp_id]
  exact NatTrans.congr_app
    ((Functor.whiskerRight_comp _ _ F).symm.trans
      ((congrArg (fun τ => Functor.whiskerRight τ F) hnat).trans
        (Functor.whiskerRight_comp _ _ F))) n

/-- Cross-leaf bridge (`IntermediateStringCuts` ↔ `ExteriorSubstitutionFlag`): at any string
degree `n`, evaluating the directed substitution flag along the small-to-full string comparison
`compare X U K` retains both vertex evaluations, all merger edges, and produces an explicit
nullhomotopy on every chain killed by `compare` (F 354–368, 498–522). -/
theorem stringCut_exteriorFlag_bridge {A : Type 1} [Category.{0} A] [Abelian A]
    [HasCoproducts.{0} A] (U : L → Opens (X _⦋1⦌)) (K : SimplicialObject A) (n : ℕ)
    (F : ChainComplex A ℕ)
    (a : (IntermediateStringCuts.chains K (IntermediateStringCuts.small X U)).obj (op ⦋n⦌) ⟶ F)
    (b : (IntermediateStringCuts.chains K (X ⋙ TopCat.toSSet)).obj (op ⦋n⦌) ⟶ F)
    (H : Homotopy a ((IntermediateStringCuts.compare X U K).app (op ⦋n⦌) ≫ b)) :
    let fold := (IntermediateStringCuts.compare X U K).app (op ⦋n⦌)
    ((biprod.inl ≫ HomologicalComplex.homotopyCofiber.inr (ExteriorFlag.boundary fold)) ≫
        ExteriorFlag.realize fold a b H = a) ∧
    ((biprod.inr ≫ HomologicalComplex.homotopyCofiber.inr (ExteriorFlag.boundary fold)) ≫
        ExteriorFlag.realize fold a b H = b) ∧
    (∀ i : ℕ, HomologicalComplex.homotopyCofiber.inlX (ExteriorFlag.boundary fold) i (i + 1) rfl ≫
        (ExteriorFlag.realize fold a b H).f (i + 1) = H.hom i (i + 1)) ∧
    (∀ {Z : ChainComplex A ℕ} (z : Z ⟶ _), z ≫ fold = 0 →
      Nonempty (Homotopy (z ≫ a) 0)) := by
  dsimp only
  exact ⟨exteriorFlag_realize_inl _ a b H, exteriorFlag_realize_inr _ a b H,
    ExteriorFlag.edge _ a b H, fun z hz => ⟨ExteriorFlag.collision _ a b H z hz⟩⟩

end IntermediateStringCutsCalculus

section OppositeCoreCylinderCalculus

open MeridionalCut Set TauCeti

/-- `pairEquation` vanishes at the positive core `p`. -/
theorem pairEquation_at_left (p q : ℂ) : pairEquation p q p = 0 :=
  (pairEquation_zero p q p).mpr (Or.inl rfl)

/-- `pairEquation` vanishes at the negative core `q`. -/
theorem pairEquation_at_right (p q : ℂ) : pairEquation p q q = 0 :=
  (pairEquation_zero p q q).mpr (Or.inr rfl)

/-- `pairEquation` is nonzero away from the two cores `p` and `q`. -/
theorem pairEquation_ne_zero {p q z : ℂ} (hp : z ≠ p) (hq : z ≠ q) :
    pairEquation p q z ≠ 0 :=
  fun h => ((pairEquation_zero p q z).mp h).elim hp hq

/-- Swapping the positive and negative cores conjugates the defining equation `pairEquation`. -/
theorem pairEquation_swap (p q z : ℂ) :
    pairEquation q p z = conj (pairEquation p q z) := by
  simp only [pairEquation, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply, mul_comm]

/-- Simultaneous translation invariance of `pairEquation` in `ℂ`. -/
theorem pairEquation_translate (p q z w : ℂ) :
    pairEquation (p + w) (q + w) (z + w) = pairEquation p q z := by
  simp only [pairEquation, add_sub_add_right_eq_sub]

/-- Complex scaling covariance of `pairEquation`: multiplying all coordinates by `c : ℂ` scales
`pairEquation` by `Complex.normSq c`. -/
theorem pairEquation_scale (c p q z : ℂ) :
    pairEquation (c * p) (c * q) (c * z) = (Complex.normSq c : ℂ) * pairEquation p q z := by
  have hsq : c * conj c = (Complex.normSq c : ℂ) := Complex.mul_conj c
  simp only [pairEquation, ← mul_sub, map_mul]
  linear_combination (z - p) * conj (z - q) * hsq

/-- Unitary rotation invariance of `pairEquation` for any unit-modulus complex scalar `c`. -/
theorem pairEquation_unit_rotate {c : ℂ} (hc : Complex.normSq c = 1) (p q z : ℂ) :
    pairEquation (c * p) (c * q) (c * z) = pairEquation p q z := by
  rw [pairEquation_scale, hc, Complex.ofReal_one, one_mul]

/-- For disjoint cores `p ≠ q`, the transverse real Jacobian determinant of `pairEquation` is
strictly positive at `p`, strictly negative at `q`, and the two determinants sum to zero
(X 1744–1756). -/
theorem pairEquation_determinants_opposite_and_sum {p q : ℂ} (hne : p ≠ q) :
    0 < (fderiv ℝ (pairEquation p q) p).toLinearMap.det ∧
    (fderiv ℝ (pairEquation p q) q).toLinearMap.det < 0 ∧
    (fderiv ℝ (pairEquation p q) p).toLinearMap.det +
      (fderiv ℝ (pairEquation p q) q).toLinearMap.det = 0 := by
  obtain ⟨hp, hq⟩ := pairEquation_determinants hne
  have hpos : 0 < Complex.normSq (p - q) := Complex.normSq_pos.mpr (sub_ne_zero.mpr hne)
  have hsymm : Complex.normSq (q - p) = Complex.normSq (p - q) := by
    rw [← Complex.normSq_neg, neg_sub]
  rw [hp, hq, hsymm]
  exact ⟨hpos, neg_lt_zero.mpr hpos, add_neg_cancel _⟩

/-- Swapping the two cores leaves the carrier of `coreCylinder` unchanged. -/
theorem coreCylinder_carrier_swap (p q : Disk) :
    (coreCylinder q p).carrier = (coreCylinder p q).carrier := by
  ext w
  exact or_comm

/-- In either meridional slab chart, the zero locus of `(coreCylinder p q).f` consists precisely
of the two core disks `z = p` and `z = q`. -/
theorem coreCylinder_slab_zero_iff (p q : Disk) (b : Bool) (t s : I) (z : Disk) :
    (coreCylinder p q).f (t, slab b (s, z)) = 0 ↔ z = p ∨ z = q := by
  rw [coreCylinder_slab]
  have hzero : Movie.normalComplex.symm (pairEquation p q z) = 0 ↔ pairEquation p q z = 0 := by
    constructor
    · intro h
      have h' := congrArg Movie.normalComplex h
      simpa only [ContinuousLinearEquiv.apply_symm_apply, map_zero] using h'
    · intro h
      rw [h, map_zero]
  rw [hzero, pairEquation_zero, Subtype.ext_iff, Subtype.ext_iff]

/-- Cross-leaf bridge (`OppositeCoreCylinder` ↔ `MovingApertureFamilies`): both the ordered normal
map and the carrier of `coreCylinder p q` are strictly invariant under the parameter-dependent
longitude rotation of `rotatingMovieCover r angle` on every movie patch
(F 354–368, 427–435, 574–576). -/
theorem coreCylinder_invariant_rotatingMovieCover {P : Type} [TopologicalSpace P]
    (p q : Disk) (r : I) (angle : C(P, Circle))
    (i : Bool × Option Bool) (u : P) (v : I × AperturePatch r i.snd) :
    (coreCylinder p q).f ((rotatingMovieCover r angle).plot i (u, v)) =
        (coreCylinder p q).f (moviePatch r i v) ∧
      ((rotatingMovieCover r angle).plot i (u, v) ∈ (coreCylinder p q).carrier ↔
        moviePatch r i v ∈ (coreCylinder p q).carrier) := by
  refine ⟨rfl, ?_⟩
  rw [← coreCylinder_zero, ← coreCylinder_zero]
  rfl

end OppositeCoreCylinderCalculus

section PortPotentialCalculus

open Gl2.Tangle FoamCat

variable {R k : Type} [CommRing R] [Invertible (2 : R)] [CommRing k] [Algebra k R]
  {P : Gl2.Pigments R} {C C' : Type}

/-- Zero weights produce the zero port potential (F l.1599–1606). -/
theorem portPotential_zero [Fintype C] (X : FoamCat P k C) :
    PlanarStack.portPotential X (0 : C → k) (0 : C → k) = 0 := by
  simp only [PlanarStack.portPotential, Pi.zero_apply, zero_smul, sub_self, Finset.sum_const_zero]

/-- `portPotential` is additive in the pair of outgoing and incoming port weights. -/
theorem portPotential_add [Fintype C] (X : FoamCat P k C)
    (out₁ out₂ in₁ in₂ : C → k) :
    PlanarStack.portPotential X (out₁ + out₂) (in₁ + in₂) =
      PlanarStack.portPotential X out₁ in₁ + PlanarStack.portPotential X out₂ in₂ := by
  simp only [PlanarStack.portPotential, Pi.add_apply, add_smul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  abel

/-- `portPotential` is `k`-homogeneous in the pair of outgoing and incoming port weights. -/
theorem portPotential_smul [Fintype C] (X : FoamCat P k C) (r : k)
    (outW inW : C → k) :
    PlanarStack.portPotential X (r • outW) (r • inW) =
      r • PlanarStack.portPotential X outW inW := by
  simp only [PlanarStack.portPotential, Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum,
    smul_sub]

/-- Negating both weight functions negates `portPotential`. -/
theorem portPotential_neg [Fintype C] (X : FoamCat P k C) (outW inW : C → k) :
    PlanarStack.portPotential X (-outW) (-inW) = -PlanarStack.portPotential X outW inW := by
  simp only [PlanarStack.portPotential, Pi.neg_apply, neg_smul, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  abel

/-- `portPotential` respects subtraction of weight pairs. -/
theorem portPotential_sub [Fintype C] (X : FoamCat P k C) (out₁ out₂ in₁ in₂ : C → k) :
    PlanarStack.portPotential X (out₁ - out₂) (in₁ - in₂) =
      PlanarStack.portPotential X out₁ in₁ - PlanarStack.portPotential X out₂ in₂ := by
  rw [sub_eq_add_neg, sub_eq_add_neg, portPotential_add, portPotential_neg, sub_eq_add_neg]

/-- Conjugating `portPotential` along any foam isomorphism `e : X ≅ Y` preserves `portPotential`
(F l.1628–1632). -/
theorem portPotential_iso_conj [Fintype C] {X Y : FoamCat P k C} (e : X ≅ Y)
    (outW inW : C → k) :
    e.inv ≫ PlanarStack.portPotential X outW inW ≫ shiftMap 2 e.hom =
      PlanarStack.portPotential Y outW inW := by
  rw [← Category.assoc, PlanarStack.portPotential_natural, Category.assoc]
  have hshift : shiftMap 2 e.inv ≫ shiftMap 2 e.hom = 𝟙 (shiftObj Y 2) := by
    apply FoamCat.hom_ext
    exact congrArg (fun m : Y ⟶ Y => m.val) e.inv_hom_id
  rw [hshift, Category.comp_id]

/-- Sewing a cut kills the port potential completely whenever sewn ends have matching weights and
all remaining exterior ports have weight zero (F l.1628–1637). -/
theorem sew_portPotential_eq_zero [Fintype C] [Finite C'] (θ : Equiv.Perm C) (keep : C' ↪ C)
    (X : FoamCat P k C) (outW inW : C → k)
    (hweight : ∀ c, c ∉ Set.range keep → outW c = inW (θ c))
    (hout : ∀ d : C', outW (keep d) = 0) (hin : ∀ d : C', inW (θ (keep d)) = 0) :
    (FoamCat.reglue θ ⋙ FoamCat.reindex keep).map (PlanarStack.portPotential X outW inW) = 0 := by
  let := Fintype.ofFinite C'
  rw [PlanarStack.sew_portPotential θ keep X outW inW hweight]
  have ho : outW ∘ keep = 0 := funext hout
  have hi : inW ∘ θ ∘ keep = 0 := funext hin
  rw [ho, hi, portPotential_zero]

/-- In a planar stack whose exterior ports carry weight zero and whose middle seam weights match,
the glued port potential vanishes in the reduced foam category (X l.4406–4418). -/
theorem reduced_glue_portPotential_eq_zero {A B D : Type} [Fintype A] [Fintype B] [Fintype D]
    (X : FoamCat P k (A ⊕ B)) (Y : FoamCat P k (B ⊕ D))
    (outLeft inLeft : A ⊕ B → k) (outRight inRight : B ⊕ D → k)
    (hLeft : ∀ b, outLeft (.inr b) = inRight (.inl b))
    (hRight : ∀ b, outRight (.inl b) = inLeft (.inr b))
    (hOutA : ∀ a, outLeft (.inl a) = 0) (hOutD : ∀ d, outRight (.inr d) = 0)
    (hInA : ∀ a, inLeft (.inl a) = 0) (hInD : ∀ d, inRight (.inr d) = 0) :
    (FoamCat₀.reduce P k _).map (PlanarStack.glue.map
        (PlanarStack.portPotential (tensorObj X Y)
          (Sum.elim outLeft outRight) (Sum.elim inLeft inRight))) = 0 := by
  rw [PlanarStack.reduced_glue_portPotential X Y outLeft inLeft outRight inRight hLeft hRight]
  have ho : Sum.elim (outLeft ∘ Sum.inl) (outRight ∘ Sum.inr) = 0 :=
    funext fun c => Sum.casesOn c hOutA hOutD
  have hi : Sum.elim (inLeft ∘ Sum.inl) (inRight ∘ Sum.inr) = 0 :=
    funext fun c => Sum.casesOn c hInA hInD
  rw [ho, hi, portPotential_zero, Functor.map_zero]

/-- Cross-leaf bridge (`PortPotential` ↔ `ConeBankFaces`): `PlanarStack.portPotential` commutes
naturally with every planar stacking foam morphism `PlanarStack.map f g`. -/
theorem portPotential_natural_planarStack_map {A B D : Type} [Fintype A] [Fintype D]
    {X X' : FoamCat P k (A ⊕ B)} {Y Y' : FoamCat P k (B ⊕ D)}
    (f : X ⟶ X') (g : Y ⟶ Y') (outW inW : A ⊕ D → k) :
    PlanarStack.map f g ≫ PlanarStack.portPotential (PlanarStack.obj X' Y') outW inW =
      PlanarStack.portPotential (PlanarStack.obj X Y) outW inW ≫
        shiftMap 2 (PlanarStack.map f g) :=
  PlanarStack.portPotential_natural outW inW (PlanarStack.map f g)

/-- Pillar 3 Package unifying `MovingApertureFamilies`, `InputBoundary`,
`IntermediateStringCuts`, `OppositeCoreCylinder`, and `PortPotential`. -/
structure ApertureCylinderPotentialPackage
    {P W : Type} [TopologicalSpace P] [TopologicalSpace W]
    [CompactSpace P] [T2Space P] [T2Space W]
    (T : ThomModel) (E E' : MeridionalCut.MovingCover P W)
    (pCore qCore : MeridionalCut.Disk) (rRad : I) (angle : C(P, Circle))
    {L : Type} (X : SimplicialObject TopCat.{0}) (U : L → TopologicalSpace.Opens (X _⦋1⦌))
    {A : Type 1} [Category.{0} A] [Abelian A] [HasCoproducts.{0} A]
    (K : SimplicialObject A)
    {VMan KMan NMan : Type*} [NormedAddCommGroup VMan] [NormedSpace ℝ VMan]
    [FiniteDimensional ℝ VMan] [TopologicalSpace KMan]
    {JMan : ModelWithCorners ℝ VMan KMan} [TopologicalSpace NMan]
    [ChartedSpace KMan NMan] [IsManifold JMan ∞ NMan]
    {nIn : ℕ} {UIn : TopologicalSpace.Opens NMan}
    {oIn : _root_.Orientation ℝ (Fin 3 → ℝ) (Fin 3)}
    {aIn : TauCeti.Manifold.Orientation JMan NMan (Fin 3)}
    {R k : Type} [CommRing R] [Invertible (2 : R)] [CommRing k] [Algebra k R]
    {Pig : Gl2.Pigments R} {AA BB DD : Type} [Fintype AA] [Fintype BB] [Fintype DD]
    (FX : Gl2.Tangle.FoamCat Pig k (AA ⊕ BB)) (FY : Gl2.Tangle.FoamCat Pig k (BB ⊕ DD))
    (outL inL : AA ⊕ BB → k) (outR inR : BB ⊕ DD → k) : Prop where
  /-- Recutting `E` to `E'` and back is the identity on markings. -/
  recutInv : ∀ m : E.Marking T, E'.recut T E (E.recut T E' m) = m
  /-- Opposite-core cylinder normal map is invariant under `rotatingMovieCover`. -/
  cylinderRotatingInv : ∀ (i : Bool × Option Bool) (u : P)
    (v : I × MeridionalCut.AperturePatch rRad i.snd),
    (MeridionalCut.coreCylinder pCore qCore).f
        ((MeridionalCut.rotatingMovieCover rRad angle).plot i (u, v)) =
      (MeridionalCut.coreCylinder pCore qCore).f (MeridionalCut.moviePatch rRad i v)
  /-- If `pCore ≠ qCore`, the real transverse Jacobians of `pairEquation` have opposite signs and
  sum to zero. -/
  coreDeterminants : (pCore : ℂ) ≠ (qCore : ℂ) →
    0 < (fderiv ℝ (MeridionalCut.pairEquation pCore qCore) pCore).toLinearMap.det ∧
    (fderiv ℝ (MeridionalCut.pairEquation pCore qCore) qCore).toLinearMap.det < 0 ∧
    (fderiv ℝ (MeridionalCut.pairEquation pCore qCore) pCore).toLinearMap.det +
      (fderiv ℝ (MeridionalCut.pairEquation pCore qCore) qCore).toLinearMap.det = 0
  /-- Local interior-stratum constancy holds for every framed input centre. -/
  inputInteriorLocallyConst : ∀ i : Fin nIn,
    IsLocallyConstant (fun b : LinearInputConfiguration nIn UIn oIn aIn =>
      JMan.IsInteriorPoint (b.val i).proj)
  /-- Small-string to full-string comparison is a quasi-isomorphism on both levels and total
  complexes. -/
  stringCutQuasiIso :
    (∀ n : ℕ, QuasiIso ((IntermediateStringCuts.compare X U K).app (Opposite.op ⦋n⦌))) ∧
    QuasiIso (HomologicalComplex₂.total.map
      ((AlgebraicTopology.alternatingFaceMapComplex _).map
        (IntermediateStringCuts.compare X U K)) (ComplexShape.down ℕ))
  /-- Gluing matching seam weights cancels the middle terms of `portPotential` in `FoamCat₀`. -/
  reducedPortGlue :
    (Gl2.Tangle.FoamCat₀.reduce Pig k _).map (PlanarStack.glue.map
        (PlanarStack.portPotential (Gl2.Tangle.FoamCat.tensorObj FX FY)
          (Sum.elim outL outR) (Sum.elim inL inR))) =
      (Gl2.Tangle.FoamCat₀.reduce Pig k _).map
        (PlanarStack.portPotential (PlanarStack.obj FX FY)
          (Sum.elim (outL ∘ Sum.inl) (outR ∘ Sum.inr))
          (Sum.elim (inL ∘ Sum.inl) (inR ∘ Sum.inr)))

/-- Construct `ApertureCylinderPotentialPackage` from moving covers, opposite-core cylinder data,
a covering family of arrow cuts, supported linear input sections, and matching port weights. -/
theorem apertureCylinderPotentialPackage
    {P W : Type} [TopologicalSpace P] [TopologicalSpace W]
    [CompactSpace P] [T2Space P] [T2Space W]
    (T : ThomModel) (E E' : MeridionalCut.MovingCover P W)
    (pCore qCore : MeridionalCut.Disk) (rRad : I) (angle : C(P, Circle))
    {L : Type} (X : SimplicialObject TopCat.{0}) (U : L → TopologicalSpace.Opens (X _⦋1⦌))
    (cover : ∀ y : X _⦋1⦌, ∃ l, y ∈ U l)
    {A : Type 1} [Category.{0} A] [Abelian A] [HasCoproducts.{0} A]
    (K : SimplicialObject A)
    {VMan KMan NMan : Type*} [NormedAddCommGroup VMan] [NormedSpace ℝ VMan]
    [FiniteDimensional ℝ VMan] [TopologicalSpace KMan]
    {JMan : ModelWithCorners ℝ VMan KMan} [TopologicalSpace NMan]
    [ChartedSpace KMan NMan] [IsManifold JMan ∞ NMan]
    {nIn : ℕ} {UIn : TopologicalSpace.Opens NMan}
    {oIn : _root_.Orientation ℝ (Fin 3 → ℝ) (Fin 3)}
    {aIn : TauCeti.Manifold.Orientation JMan NMan (Fin 3)}
    (hLin : HasSupportedLinearSections nIn UIn oIn aIn)
    {R k : Type} [CommRing R] [Invertible (2 : R)] [CommRing k] [Algebra k R]
    {Pig : Gl2.Pigments R} {AA BB DD : Type} [Fintype AA] [Fintype BB] [Fintype DD]
    (FX : Gl2.Tangle.FoamCat Pig k (AA ⊕ BB)) (FY : Gl2.Tangle.FoamCat Pig k (BB ⊕ DD))
    (outL inL : AA ⊕ BB → k) (outR inR : BB ⊕ DD → k)
    (hLeft : ∀ b, outL (.inr b) = inR (.inl b))
    (hRight : ∀ b, outR (.inl b) = inL (.inr b)) :
    ApertureCylinderPotentialPackage T E E' pCore qCore rRad angle X U K
      (JMan := JMan) (nIn := nIn) (UIn := UIn) (oIn := oIn) (aIn := aIn)
      FX FY outL inL outR inR where
  recutInv := movingCover_recut_inv_left T E E'
  cylinderRotatingInv i u v :=
    (coreCylinder_invariant_rotatingMovieCover pCore qCore rRad angle i u v).left
  coreDeterminants hne := pairEquation_determinants_opposite_and_sum hne
  inputInteriorLocallyConst := hLin.locallyConstant_interior
  stringCutQuasiIso :=
    ⟨stringCuts_compare_levelwise_quasiIso X U K cover,
      IntermediateStringCuts.quasiIso_total X U K cover⟩
  reducedPortGlue := PlanarStack.reduced_glue_portPotential FX FY outL inL outR inR hLeft hRight

end PortPotentialCalculus

end ApertureCylinderPotential

/-! ## Section 4: Resolved & Placed Annular Multicurves and Finite Foam Cone Transfer -/

section MulticurveConePlacement

section ResolvedMulticurveCalculus

open Set Metric TauCeti

/-- Mutual exclusion for `nested_of_enclose`: two disjoint nonempty Jordan curves enclosing the
puncture cannot each lie inside the other's strict interior. -/
theorem nested_of_enclose_exclusive {A B : Set ℂ} (hA : IsJordanCurve A)
    (hAB : filledHull A ⊆ filledHull B \ B) (hBA : filledHull B ⊆ filledHull A \ A) :
    False := by
  obtain ⟨z, hz⟩ := hA.nonempty
  exact (hBA (hAB (subset_filledHull hz)).left).right hz

/-- Disjoint Jordan curves enclosing the puncture are strictly ordered by filled-hull inclusion
with exclusive directions (X 1748–1751, F 3944–3948). -/
theorem nested_of_enclose_xor {A B : Set ℂ} (hA : IsJordanCurve A) (hB : IsJordanCurve B)
    (disj : Disjoint A B) (a : (0 : ℂ) ∈ filledHull A) (b : (0 : ℂ) ∈ filledHull B) :
    (filledHull A ⊆ filledHull B \ B ∧ ¬ filledHull B ⊆ filledHull A \ A) ∨
      (filledHull B ⊆ filledHull A \ A ∧ ¬ filledHull A ⊆ filledHull B \ B) := by
  rcases nested_of_enclose hA hB disj a b with hAB | hBA
  · exact Or.inl ⟨hAB, fun hBA => nested_of_enclose_exclusive hA hAB hBA⟩
  · exact Or.inr ⟨hBA, fun hAB => nested_of_enclose_exclusive hA hAB hBA⟩

/-- The empty multicurve unconditionally admits a `MulticurveReduction`. -/
theorem multicurveReduction_empty {ι : Type*} (C : ι → Set ℂ) :
    MulticurveReduction C ∅ :=
  MulticurveReduction.cores ∅ (fun _ h => (Finset.notMem_empty _ h).elim)
    (fun _ h => (Finset.notMem_empty _ h).elim)

/-- Every subset of a valid disjoint resolved multicurve avoiding the puncture admits a
`MulticurveReduction` (F 3944–3946). -/
theorem multicurveReduction_subset {ι : Type*} (C : ι → Set ℂ) {s t : Finset ι} (hts : t ⊆ s)
    (jordan : ∀ i ∈ s, IsJordanCurve (C i))
    (avoids : ∀ i ∈ s, (0 : ℂ) ∉ C i)
    (separate : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (C i) (C j)) :
    MulticurveReduction C t :=
  multicurveReduction C t
    (fun i hi => jordan i (hts hi))
    (fun i hi => avoids i (hts hi))
    (fun i hi j hj => separate i (hts hi) j (hts hj))

/-- Erasing any curve from a valid resolved multicurve preserves `MulticurveReduction`. -/
theorem multicurveReduction_erase {ι : Type*} [DecidableEq ι] (C : ι → Set ℂ) (s : Finset ι)
    (i : ι) (jordan : ∀ j ∈ s, IsJordanCurve (C j))
    (avoids : ∀ j ∈ s, (0 : ℂ) ∉ C j)
    (separate : ∀ j ∈ s, ∀ l ∈ s, j ≠ l → Disjoint (C j) (C l)) :
    MulticurveReduction C (s.erase i) :=
  multicurveReduction_subset C (Finset.erase_subset i s) jordan avoids separate

/-- Any single Jordan curve avoiding `0` admits a `MulticurveReduction`. -/
theorem multicurveReduction_singleton {ι : Type*} (C : ι → Set ℂ) (i : ι)
    (hJ : IsJordanCurve (C i)) (h0 : (0 : ℂ) ∉ C i) :
    MulticurveReduction C {i} :=
  multicurveReduction C {i}
    (fun _ hj => (Finset.mem_singleton.mp hj) ▸ hJ)
    (fun _ hj => (Finset.mem_singleton.mp hj) ▸ h0)
    (fun _ hj _ hl hne =>
      (hne ((Finset.mem_singleton.mp hj).trans (Finset.mem_singleton.mp hl).symm)).elim)

/-- Reindexing a `MulticurveReduction` along any injection `f : ι' ↪ ι` preserves the reduction
certificate (both disk removals and terminal parallel cores). -/
theorem multicurveReduction_reindex {ι ι' : Type*} (f : ι' ↪ ι) (C : ι → Set ℂ)
    {s : Finset ι'} (hs : MulticurveReduction (C ∘ f) s) :
    MulticurveReduction C (s.map f) := by
  induction hs with
  | cores t charts parallel =>
    refine MulticurveReduction.cores (t.map f) (fun j hj => ?_) (fun j₁ hj₁ j₂ hj₂ hne => ?_)
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hj
      exact charts a ha
    · obtain ⟨a₁, ha₁, rfl⟩ := Finset.mem_map.mp hj₁
      obtain ⟨a₂, ha₂, rfl⟩ := Finset.mem_map.mp hj₂
      exact parallel a₁ ha₁ a₂ ha₂ (fun h => hne (congrArg f h))
  | @disk t i fresh e boundary puncture clear _ ih =>
    have hfresh : f i ∉ t.map f := fun hm => by
      obtain ⟨j, hj, hji⟩ := Finset.mem_map.mp hm
      exact fresh (f.injective hji ▸ hj)
    have hcl : ∀ j ∈ t.map f, Disjoint (C j) (e '' closedBall 0 1) := by
      intro j hj
      obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hj
      exact clear a ha
    have hmap : (Finset.cons i t fresh).map f = Finset.cons (f i) (t.map f) hfresh := by
      ext x
      simp only [Finset.mem_map, Finset.mem_cons]
      constructor
      · rintro ⟨y, rfl | hy, rfl⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨y, hy, rfl⟩
      · rintro (rfl | ⟨y, hy, rfl⟩)
        · exact ⟨i, Or.inl rfl, rfl⟩
        · exact ⟨y, Or.inr hy, rfl⟩
    rw [hmap]
    exact MulticurveReduction.disk hfresh e boundary puncture hcl ih

/-- Every `MulticurveReduction` terminates in a terminal core subset `t ⊆ s` where every element
is a puncture-preserving core and every pair cobounds a core collar (F 3944–3948). -/
theorem multicurveReduction_exists_core_subset {ι : Type*} (C : ι → Set ℂ) {s : Finset ι}
    (hs : MulticurveReduction C s) :
    ∃ t : Finset ι, t ⊆ s ∧
      (∀ i ∈ t, ∃ e : ℂ ≃ₜ ℂ, e 0 = 0 ∧ e '' sphere 0 1 = C i) ∧
      (∀ i ∈ t, ∀ j ∈ t, i ≠ j → HasCoreCollar (C i) (C j) ∨ HasCoreCollar (C j) (C i)) := by
  induction hs with
  | cores s charts parallel => exact ⟨s, Finset.Subset.refl s, charts, parallel⟩
  | @disk s i fresh _ _ _ _ _ ih =>
    obtain ⟨t, hts, hc, hpar⟩ := ih
    exact ⟨t, hts.trans (Finset.subset_cons fresh), hc, hpar⟩

end ResolvedMulticurveCalculus

section PlacedMulticurveCalculus

open Gl2.Tangle FoamCat Metric Set

variable {R k B : Type} [CommRing R] [Invertible (2 : R)] [CommRing k] [Algebra k R]
  {P : Gl2.Pigments R}

/-- `MulticurvePlacement` is monotone in the terminal web predicate `S`. -/
theorem multicurvePlacement_mono {ι : Type*} {C : ι → Set ℂ} {W : Finset ι → FoamCat P k B}
    {S S' : FoamCat P k B → Prop} (hSS' : ∀ X, S X → S' X)
    (place : MulticurvePlacement C W S) :
    MulticurvePlacement C W S' where
  disk fresh e hb hp hcl q := place.disk fresh e hb hp hcl q
  cores s hc hpar q := hSS' _ (place.cores s hc hpar q)

/-- Reindexing a `MulticurvePlacement` along an injection `f : ι' ↪ ι` preserves all local disk
and parallel-core placement properties. -/
theorem multicurvePlacement_reindex {ι ι' : Type*} (f : ι' ↪ ι)
    {C : ι → Set ℂ} {W : Finset ι → FoamCat P k B} {S : FoamCat P k B → Prop}
    (place : MulticurvePlacement C W S) :
    MulticurvePlacement (C ∘ f) (fun s => W (s.map f)) S where
  disk {s i} fresh e hb hp hcl q := by
    have hfresh : f i ∉ s.map f := fun hm => by
      obtain ⟨j, hj, hji⟩ := Finset.mem_map.mp hm
      exact fresh (f.injective hji ▸ hj)
    have hcl' : ∀ j ∈ s.map f, Disjoint (C j) (e '' closedBall 0 1) := by
      intro j hj
      obtain ⟨j', hj', rfl⟩ := Finset.mem_map.mp hj
      exact hcl j' hj'
    have hmap : (Finset.cons i s fresh).map f = Finset.cons (f i) (s.map f) hfresh := by
      ext x
      simp only [Finset.mem_map, Finset.mem_cons]
      constructor
      · rintro ⟨y, rfl | hy, rfl⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨y, hy, rfl⟩
      · rintro (rfl | ⟨y, hy, rfl⟩)
        · exact ⟨i, Or.inl rfl, rfl⟩
        · exact ⟨y, Or.inr hy, rfl⟩
    rw [hmap]
    exact place.disk hfresh e hb hp hcl' q
  cores s hc hpar q := by
    apply place.cores (s.map f)
    · intro j hj
      obtain ⟨j', hj', rfl⟩ := Finset.mem_map.mp hj
      exact hc j' hj'
    · intro j₁ hj₁ j₂ hj₂ hne
      obtain ⟨a₁, ha₁, rfl⟩ := Finset.mem_map.mp hj₁
      obtain ⟨a₂, ha₂, rfl⟩ := Finset.mem_map.mp hj₂
      exact hpar a₁ ha₁ a₂ ha₂ (fun h => hne (congrArg f h))

/-- Under any `MulticurvePlacement`, the empty multicurve web generates a finite web cone at every
quantum and homological shift. -/
theorem placedMulticurve_mem_empty {ι : Type*} {C : ι → Set ℂ} {W : Finset ι → FoamCat P k B}
    {S : FoamCat P k B → Prop} (place : MulticurvePlacement C W S) (q n : ℤ) :
    Cx.FiniteWebCones S (Cx.single ((W ∅).shiftBy q) n) :=
  placedMulticurve_mem C W S place ∅
    (fun _ h => (Finset.notMem_empty _ h).elim)
    (fun _ h => (Finset.notMem_empty _ h).elim)
    (fun _ h => (Finset.notMem_empty _ h).elim) q n

/-- Under a `MulticurvePlacement`, every subset `t ⊆ s` of a disjoint resolved annular multicurve
generates a finite web cone at every quantum and homological shift. -/
theorem placedMulticurve_mem_subset {ι : Type*} {C : ι → Set ℂ} {W : Finset ι → FoamCat P k B}
    {S : FoamCat P k B → Prop} (place : MulticurvePlacement C W S)
    {s t : Finset ι} (hts : t ⊆ s)
    (jordan : ∀ i ∈ s, TauCeti.IsJordanCurve (C i))
    (avoids : ∀ i ∈ s, (0 : ℂ) ∉ C i)
    (separate : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (C i) (C j)) (q n : ℤ) :
    Cx.FiniteWebCones S (Cx.single ((W t).shiftBy q) n) :=
  placedMulticurve_mem C W S place t
    (fun i hi => jordan i (hts hi))
    (fun i hi => avoids i (hts hi))
    (fun i hi j hj => separate i (hts hi) j (hts hj)) q n

/-- The cone of any chain map between two placed resolved annular multicurves belongs to
`Cx.FiniteWebCones S` (X 1748–1751, 3931–3933). -/
theorem placedMulticurve_mem_cone {ι : Type*} {C : ι → Set ℂ} {W : Finset ι → FoamCat P k B}
    {S : FoamCat P k B → Prop} (place : MulticurvePlacement C W S)
    {s₁ s₂ : Finset ι}
    (j₁ : ∀ i ∈ s₁, TauCeti.IsJordanCurve (C i))
    (a₁ : ∀ i ∈ s₁, (0 : ℂ) ∉ C i)
    (sep₁ : ∀ i ∈ s₁, ∀ j ∈ s₁, i ≠ j → Disjoint (C i) (C j))
    (j₂ : ∀ i ∈ s₂, TauCeti.IsJordanCurve (C i))
    (a₂ : ∀ i ∈ s₂, (0 : ℂ) ∉ C i)
    (sep₂ : ∀ i ∈ s₂, ∀ j ∈ s₂, i ≠ j → Disjoint (C i) (C j))
    (q₁ n₁ q₂ n₂ : ℤ)
    (f : Cx.single ((W s₁).shiftBy q₁) n₁ ⟶ Cx.single ((W s₂).shiftBy q₂) n₂) :
    Cx.FiniteWebCones S (Cx.cone f) :=
  Cx.FiniteWebCones.cone f
    (placedMulticurve_mem C W S place s₁ j₁ a₁ sep₁ q₁ n₁)
    (placedMulticurve_mem C W S place s₂ j₂ a₂ sep₂ q₂ n₂)

/-- Any finite foam complex `K` whose individual terms are placed resolved annular multicurves
lies in `Cx.FiniteWebCones S` (via `Cx.finiteWebCones_of_terms`). -/
theorem placedMulticurve_mem_complex {ι : Type*} {C : ι → Set ℂ} {W : Finset ι → FoamCat P k B}
    {S : FoamCat P k B → Prop} (place : MulticurvePlacement C W S)
    (K : Cx (FoamCat P k B)) (idx : K.X.ι → Finset ι) (shift : K.X.ι → ℤ)
    (hterm : ∀ a, K.X.X a = (W (idx a)).shiftBy (shift a))
    (jordan : ∀ a, ∀ i ∈ idx a, TauCeti.IsJordanCurve (C i))
    (avoids : ∀ a, ∀ i ∈ idx a, (0 : ℂ) ∉ C i)
    (separate : ∀ a, ∀ i ∈ idx a, ∀ j ∈ idx a, i ≠ j → Disjoint (C i) (C j)) :
    Cx.FiniteWebCones S K := by
  apply Cx.finiteWebCones_of_terms S K
  intro a m
  rw [hterm a]
  exact placedMulticurve_mem C W S place (idx a) (jordan a) (avoids a) (separate a) (shift a) m

/-- Cross-leaf bridge (`PlacedMulticurve` ↔ `ConeBankFaces`): for any chain map `f` between two
placed resolved multicurves, its cone belongs to `Cx.FiniteWebCones S`, its shifted-source
inclusion is closed iff `f.f = 0`, and (over nontrivial `R`) the identity cone of the source
multicurve produces a nonclosed letter in the full quantum-graded foam Hom (F 1196–1201,
2587–2601, 3944–3948). -/
theorem placedMulticurve_cone_bank_certificate [Nontrivial R]
    {ι : Type*} {C : ι → Set ℂ} {W : Finset ι → FoamCat P k B}
    {S : FoamCat P k B → Prop} (place : MulticurvePlacement C W S)
    {s₁ s₂ : Finset ι}
    (j₁ : ∀ i ∈ s₁, TauCeti.IsJordanCurve (C i))
    (a₁ : ∀ i ∈ s₁, (0 : ℂ) ∉ C i)
    (sep₁ : ∀ i ∈ s₁, ∀ j ∈ s₁, i ≠ j → Disjoint (C i) (C j))
    (j₂ : ∀ i ∈ s₂, TauCeti.IsJordanCurve (C i))
    (a₂ : ∀ i ∈ s₂, (0 : ℂ) ∉ C i)
    (sep₂ : ∀ i ∈ s₂, ∀ j ∈ s₂, i ≠ j → Disjoint (C i) (C j))
    (q₁ n₁ q₂ n₂ : ℤ)
    (f : Cx.single ((W s₁).shiftBy q₁) n₁ ⟶ Cx.single ((W s₂).shiftBy q₂) n₂) :
    Cx.FiniteWebCones S (Cx.cone f) ∧
    (Cx.homDifferential (k := k) ((Cx.single ((W s₁).shiftBy q₁) n₁).hShift 1) (Cx.cone f)
        (Cx.coneInclSource f) = 0 ↔ f.f = 0) ∧
    (homComplex ((Cx.single ((W s₁).shiftBy q₁) n₁).hShift 1)
        (Cx.cone (𝟙 (Cx.single ((W s₁).shiftBy q₁) n₁)))).d
      (matrixIncl _ _ (Cx.coneInclSource (𝟙 (Cx.single ((W s₁).shiftBy q₁) n₁)))) ≠ 0 :=
  ⟨placedMulticurve_mem_cone place j₁ a₁ sep₁ j₂ a₂ sep₂ q₁ n₁ q₂ n₂ f,
    PlanarStack.cone_inclusion_closed_iff f,
    PlanarStack.single_cone_letter_nonclosed ((W s₁).shiftBy q₁) n₁⟩

/-- Cross-leaf bridge (`PlacedMulticurve` ↔ `FiniteFiltration`): any functor `Φ` from finite foam
complexes into a triangulated category `TCat` sending empty complexes and `S`-cells into
`FiniteLabelClosure Q`, preserving closure under isomorphism, and sending every foam cone
`Cx.cone f` to the middle term of a distinguished triangle between `Φ.obj K` and `Φ.obj L`
carries the entire inductive class `Cx.FiniteWebCones S` into `FiniteLabelClosure Q`. -/
theorem finiteWebCones_mem_finiteLabelClosure
    {TCat : Type*} [Category* TCat] [Preadditive TCat] [HasZeroObject TCat] [HasShift TCat ℤ]
    [∀ n : ℤ, (shiftFunctor TCat n).Additive] [Pretriangulated TCat] [IsTriangulated TCat]
    {S : FoamCat P k B → Prop} {Q : ObjectProperty TCat}
    (Φ : Cx (FoamCat P k B) ⥤ TCat)
    (hEmpty : ∀ K : Cx (FoamCat P k B), IsEmpty K.X.ι → FiniteLabelClosure Q (Φ.obj K))
    (hCell : ∀ (W : FoamCat P k B) (n : ℤ), S W → FiniteLabelClosure Q (Φ.obj (Cx.single W n)))
    (hIso : ∀ {X Y : TCat}, (X ≅ Y) → FiniteLabelClosure Q X → FiniteLabelClosure Q Y)
    (hCone : ∀ {K L : Cx (FoamCat P k B)} (f : K ⟶ L),
      ∃ T : Triangle TCat, T ∈ distTriang TCat ∧
        Nonempty (T.obj₁ ≅ Φ.obj L) ∧ Nonempty (T.obj₂ ≅ Φ.obj (Cx.cone f)) ∧
        Nonempty (T.obj₃ ≅ Φ.obj K))
    {K : Cx (FoamCat P k B)} (hK : Cx.FiniteWebCones S K) :
    FiniteLabelClosure Q (Φ.obj K) := by
  induction hK with
  | empty K h => exact hEmpty K h
  | cell W n h => exact hCell W n h
  | iso e _ ih => exact hIso (Φ.mapIso e) ih
  | cone f _ _ ihK ihL =>
    obtain ⟨T, ht, ⟨e₁⟩, ⟨e₂⟩, ⟨e₃⟩⟩ := hCone f
    have h₁ : FiniteLabelClosure Q T.obj₁ := hIso e₁.symm ihL
    have h₃ : FiniteLabelClosure Q T.obj₃ := hIso e₃.symm ihK
    exact hIso e₂ (finiteLabelClosure_extension ht h₁ h₃)

/-- End-to-end cross-leaf transfer (`ResolvedMulticurve` → `PlacedMulticurve` →
`FiniteFiltration`): every placed resolved annular multicurve maps into `FiniteLabelClosure Q`,
automatically inherits degree-zero fiber concentration `FiberInDegreeZero G`, and has a
finite-dimensional fiber `Module.Finite kf (G.obj _)` (X 1748–1751, 3931–3933, 4294–4302). -/
theorem placedMulticurve_fiber_concentration_and_finite
    {kf : Type*} [Field kf]
    {TCat : Type*} [Category* TCat] [Preadditive TCat] [HasZeroObject TCat] [HasShift TCat ℤ]
    [∀ n : ℤ, (shiftFunctor TCat n).Additive] [Pretriangulated TCat] [IsTriangulated TCat]
    (G : TCat ⥤ ModuleCat kf) [G.IsHomological] {Q : ObjectProperty TCat}
    (hL : ∀ ⦃X⦄, Q X → FiberInDegreeZero G X)
    (hfinite : ∀ ⦃X⦄, Q X → Module.Finite kf (G.obj X))
    {ι : Type*} {C : ι → Set ℂ} {W : Finset ι → FoamCat P k B} {S : FoamCat P k B → Prop}
    (place : MulticurvePlacement C W S)
    (Φ : Cx (FoamCat P k B) ⥤ TCat)
    (hEmpty : ∀ K : Cx (FoamCat P k B), IsEmpty K.X.ι → FiniteLabelClosure Q (Φ.obj K))
    (hCell : ∀ (X : FoamCat P k B) (n : ℤ), S X → FiniteLabelClosure Q (Φ.obj (Cx.single X n)))
    (hIso : ∀ {X Y : TCat}, (X ≅ Y) → FiniteLabelClosure Q X → FiniteLabelClosure Q Y)
    (hCone : ∀ {K L : Cx (FoamCat P k B)} (f : K ⟶ L),
      ∃ T : Triangle TCat, T ∈ distTriang TCat ∧
        Nonempty (T.obj₁ ≅ Φ.obj L) ∧ Nonempty (T.obj₂ ≅ Φ.obj (Cx.cone f)) ∧
        Nonempty (T.obj₃ ≅ Φ.obj K))
    (s : Finset ι) (jordan : ∀ i ∈ s, TauCeti.IsJordanCurve (C i))
    (avoids : ∀ i ∈ s, (0 : ℂ) ∉ C i)
    (separate : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (C i) (C j)) (q n : ℤ) :
    FiniteLabelClosure Q (Φ.obj (Cx.single ((W s).shiftBy q) n)) ∧
    FiberInDegreeZero G (Φ.obj (Cx.single ((W s).shiftBy q) n)) ∧
    Module.Finite kf (G.obj (Φ.obj (Cx.single ((W s).shiftBy q) n))) := by
  have hcone := placedMulticurve_mem C W S place s jordan avoids separate q n
  have hcl := finiteWebCones_mem_finiteLabelClosure Φ hEmpty hCell hIso hCone hcone
  exact ⟨hcl, fiberInDegreeZero_closure G hL hcl,
    finiteFiber_finiteLabelClosure G hL hfinite hcl⟩

/-- Pillar 4 Package unifying `ResolvedMulticurve` and `PlacedMulticurve` together with
strict nestedness, terminal core-collar extraction, and finite foam cone generation. -/
structure MulticurveConePlacementPackage
    {ι : Type*} (C : ι → Set ℂ) (W : Finset ι → FoamCat P k B)
    (S : FoamCat P k B → Prop) (s : Finset ι) : Prop where
  /-- Disjoint Jordan curves enclosing the puncture are strictly ordered with exclusive
  directions. -/
  encloseExclusive :
    ∀ {A B : Set ℂ}, TauCeti.IsJordanCurve A → TauCeti.IsJordanCurve B → Disjoint A B →
      (0 : ℂ) ∈ TauCeti.filledHull A → (0 : ℂ) ∈ TauCeti.filledHull B →
      (TauCeti.filledHull A ⊆ TauCeti.filledHull B \ B ∧
          ¬ TauCeti.filledHull B ⊆ TauCeti.filledHull A \ A) ∨
        (TauCeti.filledHull B ⊆ TauCeti.filledHull A \ A ∧
          ¬ TauCeti.filledHull A ⊆ TauCeti.filledHull B \ B)
  /-- Every subset `t ⊆ s` admits a topological `MulticurveReduction` and extracts a terminal
  parallel-core sub-multicurve. -/
  subsetReduction : ∀ {t : Finset ι}, t ⊆ s → MulticurveReduction C t
  /-- Every subset `t ⊆ s` generates a finite web cone at every quantum and homological shift. -/
  subsetFiniteCones : ∀ {t : Finset ι}, t ⊆ s → ∀ q n : ℤ,
    Cx.FiniteWebCones S (Cx.single ((W t).shiftBy q) n)
  /-- Every chain map between subsets of `s` has cone in `Cx.FiniteWebCones S`. -/
  coneClosure : ∀ {t₁ t₂ : Finset ι}, t₁ ⊆ s → t₂ ⊆ s → ∀ (q₁ n₁ q₂ n₂ : ℤ)
    (f : Cx.single ((W t₁).shiftBy q₁) n₁ ⟶ Cx.single ((W t₂).shiftBy q₂) n₂),
    Cx.FiniteWebCones S (Cx.cone f)

/-- Construct `MulticurveConePlacementPackage` from a disjoint resolved annular multicurve `s`
and a `MulticurvePlacement`. -/
theorem multicurveConePlacementPackage
    {ι : Type*} (C : ι → Set ℂ) (W : Finset ι → FoamCat P k B)
    (S : FoamCat P k B → Prop) (place : MulticurvePlacement C W S) (s : Finset ι)
    (jordan : ∀ i ∈ s, TauCeti.IsJordanCurve (C i))
    (avoids : ∀ i ∈ s, (0 : ℂ) ∉ C i)
    (separate : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (C i) (C j)) :
    MulticurveConePlacementPackage C W S s where
  encloseExclusive hA hB disj a b := nested_of_enclose_xor hA hB disj a b
  subsetReduction hts := multicurveReduction_subset C hts jordan avoids separate
  subsetFiniteCones hts q n := placedMulticurve_mem_subset place hts jordan avoids separate q n
  coneClosure ht₁ ht₂ q₁ n₁ q₂ n₂ f :=
    Cx.FiniteWebCones.cone f
      (placedMulticurve_mem_subset place ht₁ jordan avoids separate q₁ n₁)
      (placedMulticurve_mem_subset place ht₂ jordan avoids separate q₂ n₂)

end PlacedMulticurveCalculus

end MulticurveConePlacement

/-! ## Section 5: Master Grand-Unification Assembly -/

section MasterAssembly

/-- Master Grand-Unification Package bundling all four pillar packages across all 15
`ExoticS4.Lib.Annular.*` leaf modules (`PerverseDG`, `PowerProjection`, `OrdinaryProjectors`,
`FiniteFiltration`, `ExteriorConeReduction`, `ConeBankFaces`, `ExteriorSubstitutionFlag`,
`FibrewiseQuotient`, `MovingApertureFamilies`, `InputBoundary`, `IntermediateStringCuts`,
`OppositeCoreCylinder`, `PortPotential`, `ResolvedMulticurve`, `PlacedMulticurve`). -/
structure PerverseMulticurveApertureReductionMasterPackage
    {k R : Type} [Field k] [CharZero k] [CommRing R] [Invertible (2 : R)] [Algebra k R]
    {Pig : Gl2.Pigments R}
    {C : DGCat k} (support : PowerCutSupport C) (ρ : WeightZeroAction C)
    {TCat : Type*} [Category* TCat] [Preadditive TCat] [HasZeroObject TCat] [HasShift TCat ℤ]
    [∀ n : ℤ, (shiftFunctor TCat n).Additive] [Pretriangulated TCat] [IsTriangulated TCat]
    (G : TCat ⥤ ModuleCat k) [G.IsHomological] (P : ObjectProperty TCat)
    {C₁ C₂ C₁' C₂' : GComplex k} (f : GComplex.Hom C₁ C₂)
    (rA : GComplex.DeformationRetract C₁ C₁') (rB : GComplex.DeformationRetract C₂ C₂')
    {AA B₀ B₁ EE JJ : Type} [Fintype AA] [Fintype B₀] [Fintype EE]
    (LSp : Gl2.Tangle.Cx (Gl2.Tangle.FoamCat Pig k (AA ⊕ B₀)))
    (SSp : Gl2.Tangle.Cx (Gl2.Tangle.FoamCat Pig k (B₁ ⊕ EE)))
    (KSp : JJ → Gl2.Tangle.Cx (Gl2.Tangle.FoamCat Pig k (B₀ ⊕ B₁))) {uSp vSp : JJ}
    (φSp : KSp uSp ⟶ KSp vSp)
    {VCh : Type*} [Category VCh] [Abelian VCh]
    {Ch₁ Ch₂ ChF : ChainComplex VCh ℕ} (fold : Ch₁ ⟶ Ch₂)
    (aFlag : Ch₁ ⟶ ChF) (bFlag : Ch₂ ⟶ ChF) (HFlag : Homotopy aFlag (fold ≫ bFlag))
    {XQuot BQuot : Type} [TopologicalSpace XQuot] [TopologicalSpace BQuot]
    (pQuot : C(XQuot, BQuot)) (relQuot : XQuot → XQuot → Prop)
    (overQuot : ∀ x y, relQuot x y → pQuot x = pQuot y)
    {PMov WMov : Type} [TopologicalSpace PMov] [TopologicalSpace WMov]
    [CompactSpace PMov] [T2Space PMov] [T2Space WMov]
    (TThom : ThomModel) (EMov EMov' : MeridionalCut.MovingCover PMov WMov)
    (pCore qCore : MeridionalCut.Disk) (rRad : I) (angle : C(PMov, Circle))
    {LStr : Type} (XStr : SimplicialObject TopCat.{0})
    (UStr : LStr → TopologicalSpace.Opens (XStr _⦋1⦌))
    {AStr : Type 1} [Category.{0} AStr] [Abelian AStr] [HasCoproducts.{0} AStr]
    (KStr : SimplicialObject AStr)
    {VMan KMan NMan : Type*} [NormedAddCommGroup VMan] [NormedSpace ℝ VMan]
    [FiniteDimensional ℝ VMan] [TopologicalSpace KMan]
    {JMan : ModelWithCorners ℝ VMan KMan} [TopologicalSpace NMan]
    [ChartedSpace KMan NMan] [IsManifold JMan ∞ NMan]
    {nIn : ℕ} {UIn : TopologicalSpace.Opens NMan}
    {oIn : _root_.Orientation ℝ (Fin 3 → ℝ) (Fin 3)}
    {aIn : TauCeti.Manifold.Orientation JMan NMan (Fin 3)}
    (FX : Gl2.Tangle.FoamCat Pig k (AA ⊕ B₀)) (FY : Gl2.Tangle.FoamCat Pig k (B₀ ⊕ EE))
    (outL inL : AA ⊕ B₀ → k) (outR inR : B₀ ⊕ EE → k)
    {ι BCurve : Type} (CCurve : ι → Set ℂ)
    (WCurve : Finset ι → Gl2.Tangle.FoamCat Pig k BCurve)
    (SCurve : Gl2.Tangle.FoamCat Pig k BCurve → Prop) (sCurve : Finset ι) : Prop where
  /-- Pillar 1: Perverse dg Homs, power cut, ordinary projectors & finite extension filtrations. -/
  perverseFiltration : PerverseProjectionFiltrationPackage support ρ G P
  /-- Pillar 2: Exterior cone reductions, cone bank faces, substitution flags & fibrewise
  quotients. -/
  exteriorQuotient : ExteriorReductionQuotientPackage f rA rB LSp SSp KSp φSp
    fold aFlag bFlag HFlag pQuot relQuot overQuot
  /-- Pillar 3: Moving apertures, input boundary, string cuts, core cylinder & port potentials. -/
  aperturePotential : ApertureCylinderPotentialPackage TThom EMov EMov' pCore qCore rRad angle
    XStr UStr KStr (JMan := JMan) (nIn := nIn) (UIn := UIn) (oIn := oIn) (aIn := aIn)
    FX FY outL inL outR inR
  /-- Pillar 4: Resolved & placed annular multicurves and finite foam cone generation. -/
  multicurvePlacement : MulticurveConePlacementPackage CCurve WCurve SCurve sCurve

/-- Master Assembly Constructor assembling `PerverseMulticurveApertureReductionMasterPackage`
directly from the hypotheses of all 15 `ExoticS4.Lib.Annular.*` leaf modules. -/
theorem perverseMulticurveApertureReductionMasterPackage
    {k R : Type} [Field k] [CharZero k] [CommRing R] [Invertible (2 : R)] [Algebra k R]
    {Pig : Gl2.Pigments R}
    {C : DGCat k} (support : PowerCutSupport C) (ρ : WeightZeroAction C)
    {TCat : Type*} [Category* TCat] [Preadditive TCat] [HasZeroObject TCat] [HasShift TCat ℤ]
    [∀ n : ℤ, (shiftFunctor TCat n).Additive] [Pretriangulated TCat] [IsTriangulated TCat]
    (G : TCat ⥤ ModuleCat k) [G.IsHomological] {P : ObjectProperty TCat}
    (hL : ∀ ⦃X⦄, P X → FiberInDegreeZero G X)
    (hHom : ∀ ⦃X Y : TCat⦄, P X → P Y → ∀ f : X ⟶ Y, G.map f = 0 → f = 0)
    (hfinite : ∀ ⦃X⦄, P X → Module.Finite k (G.obj X))
    {C₁ C₂ C₁' C₂' : GComplex k} (f : GComplex.Hom C₁ C₂)
    (rA : GComplex.DeformationRetract C₁ C₁') (rB : GComplex.DeformationRetract C₂ C₂')
    {AA B₀ B₁ EE JJ : Type} [Fintype AA] [Fintype B₀] [Fintype EE]
    (LSp : Gl2.Tangle.Cx (Gl2.Tangle.FoamCat Pig k (AA ⊕ B₀)))
    (SSp : Gl2.Tangle.Cx (Gl2.Tangle.FoamCat Pig k (B₁ ⊕ EE)))
    (KSp : JJ → Gl2.Tangle.Cx (Gl2.Tangle.FoamCat Pig k (B₀ ⊕ B₁))) {uSp vSp : JJ}
    (φSp : KSp uSp ⟶ KSp vSp)
    {VCh : Type*} [Category VCh] [Abelian VCh]
    {Ch₁ Ch₂ ChF : ChainComplex VCh ℕ} (fold : Ch₁ ⟶ Ch₂)
    (aFlag : Ch₁ ⟶ ChF) (bFlag : Ch₂ ⟶ ChF) (HFlag : Homotopy aFlag (fold ≫ bFlag))
    {XQuot BQuot : Type} [TopologicalSpace XQuot] [TopologicalSpace BQuot]
    (pQuot : C(XQuot, BQuot)) (relQuot : XQuot → XQuot → Prop)
    (overQuot : ∀ x y, relQuot x y → pQuot x = pQuot y)
    (WQuot : BQuot → TopologicalSpace.Opens BQuot) (hbQuot : ∀ b, b ∈ WQuot b)
    (FQuot : BQuot → Type) [∀ b, TopologicalSpace (FQuot b)]
    (frelQuot : ∀ b, FQuot b → FQuot b → Prop)
    (chartsQuot : ∀ b, FibrewiseQuotient.Chart pQuot relQuot (WQuot b) (FQuot b) (frelQuot b))
    {PMov WMov : Type} [TopologicalSpace PMov] [TopologicalSpace WMov]
    [CompactSpace PMov] [T2Space PMov] [T2Space WMov]
    (TThom : ThomModel) (EMov EMov' : MeridionalCut.MovingCover PMov WMov)
    (pCore qCore : MeridionalCut.Disk) (rRad : I) (angle : C(PMov, Circle))
    {LStr : Type} (XStr : SimplicialObject TopCat.{0})
    (UStr : LStr → TopologicalSpace.Opens (XStr _⦋1⦌))
    (coverStr : ∀ y : XStr _⦋1⦌, ∃ l, y ∈ UStr l)
    {AStr : Type 1} [Category.{0} AStr] [Abelian AStr] [HasCoproducts.{0} AStr]
    (KStr : SimplicialObject AStr)
    {VMan KMan NMan : Type*} [NormedAddCommGroup VMan] [NormedSpace ℝ VMan]
    [FiniteDimensional ℝ VMan] [TopologicalSpace KMan]
    {JMan : ModelWithCorners ℝ VMan KMan} [TopologicalSpace NMan]
    [ChartedSpace KMan NMan] [IsManifold JMan ∞ NMan]
    {nIn : ℕ} {UIn : TopologicalSpace.Opens NMan}
    {oIn : _root_.Orientation ℝ (Fin 3 → ℝ) (Fin 3)}
    {aIn : TauCeti.Manifold.Orientation JMan NMan (Fin 3)}
    (hLin : HasSupportedLinearSections nIn UIn oIn aIn)
    (FX : Gl2.Tangle.FoamCat Pig k (AA ⊕ B₀)) (FY : Gl2.Tangle.FoamCat Pig k (B₀ ⊕ EE))
    (outL inL : AA ⊕ B₀ → k) (outR inR : B₀ ⊕ EE → k)
    (hLeft : ∀ b, outL (.inr b) = inR (.inl b))
    (hRight : ∀ b, outR (.inl b) = inL (.inr b))
    {ι BCurve : Type} (CCurve : ι → Set ℂ)
    (WCurve : Finset ι → Gl2.Tangle.FoamCat Pig k BCurve)
    (SCurve : Gl2.Tangle.FoamCat Pig k BCurve → Prop)
    (place : Gl2.Tangle.FoamCat.MulticurvePlacement CCurve WCurve SCurve)
    (sCurve : Finset ι)
    (jordan : ∀ i ∈ sCurve, TauCeti.IsJordanCurve (CCurve i))
    (avoids : ∀ i ∈ sCurve, (0 : ℂ) ∉ CCurve i)
    (separate : ∀ i ∈ sCurve, ∀ j ∈ sCurve, i ≠ j → Disjoint (CCurve i) (CCurve j)) :
    PerverseMulticurveApertureReductionMasterPackage support ρ G P f rA rB LSp SSp KSp φSp
      fold aFlag bFlag HFlag pQuot relQuot overQuot TThom EMov EMov' pCore qCore rRad angle
      XStr UStr KStr (JMan := JMan) (nIn := nIn) (UIn := UIn) (oIn := oIn) (aIn := aIn)
      FX FY outL inL outR inR CCurve WCurve SCurve sCurve where
  perverseFiltration := perverseProjectionFiltrationPackage support ρ G hL hHom hfinite
  exteriorQuotient := exteriorReductionQuotientPackage f rA rB LSp SSp KSp φSp
    fold aFlag bFlag HFlag pQuot relQuot overQuot WQuot hbQuot FQuot frelQuot chartsQuot
  aperturePotential := apertureCylinderPotentialPackage TThom EMov EMov' pCore qCore rRad angle
    XStr UStr coverStr KStr hLin FX FY outL inL outR inR hLeft hRight
  multicurvePlacement := multicurveConePlacementPackage CCurve WCurve SCurve place sCurve
    jordan avoids separate

/-- End-to-End Algebraic Pipeline (`PerverseDG` + `PowerProjection` + `OrdinaryProjectors` +
`FiniteFiltration`): over a characteristic-zero field `k`, a power-cut dg category `C` with an
ordinary fixed-winding label action and a concentrated faithful finite-dimensional homological
fiber `G` simultaneously satisfies:
1. Diagonal non-negative cohomology `CohGE 0` and exactness of every perverse Hom cochain complex
   `homCochain X Y` in all negative degrees,
2. Annihilation of all off-shift perverse Hom components under `powerProjection`,
3. Off-diagonal vanishing and unique diagonal scalarity of `weightZeroActionOfOrdinaryLabels`
   together with the orthogonal `S² ⊕ Λ²` decomposition on `tensorPowerRep k 2 2`, and
4. Faithfulness, degree-zero fiber concentration, finite-dimensionality, and triangle-exact
   `finrank` additivity on `FiniteLabelClosure P`. -/
theorem perverse_powerCut_ordinary_filtration_pipeline
    {k : Type} [Field k] [CharZero k] {C : DGCat k} (support : PowerCutSupport C)
    (deg : C.Obj → ℕ) (twist : C.Obj → ℤ) (w : ℤ)
    (hw : ∀ a, (deg a : ℤ) + 2 * twist a = w)
    (intertwine : ∀ a b, ↥((C.Hom a b).deg 0 0) →ₗ[k]
      (Ordinary.label k (deg a) (twist a)).IntertwiningMap (Ordinary.label k (deg b) (twist b)))
    (hunit : ∀ a, intertwine a a ⟨C.id a, C.id_deg a⟩ = Representation.IntertwiningMap.id _)
    (hcomp : ∀ a b c (f : (C.Hom a b).deg 0 0) (g : (C.Hom b c).deg 0 0),
      intertwine a c ⟨C.compL a b c g f, C.compL_mem a b c g.property f.property rfl rfl⟩ =
        (intertwine b c g).comp (intertwine a b f))
    {TCat : Type*} [Category* TCat] [Preadditive TCat] [HasZeroObject TCat] [HasShift TCat ℤ]
    [∀ n : ℤ, (shiftFunctor TCat n).Additive] [Pretriangulated TCat] [IsTriangulated TCat]
    (G : TCat ⥤ ModuleCat k) [G.IsHomological] {P : ObjectProperty TCat}
    (hL : ∀ ⦃X⦄, P X → FiberInDegreeZero G X)
    (hHom : ∀ ⦃X Y : TCat⦄, P X → P Y → ∀ f : X ⟶ Y, G.map f = 0 → f = 0)
    (hfinite : ∀ ⦃X⦄, P X → Module.Finite k (G.obj X)) :
    let ρ := weightZeroActionOfOrdinaryLabels deg twist intertwine hunit hcomp
    (∀ (X Y : InternalTranslate C) (n : ℤ), n < 0 →
      (InternalTranslate.homCochain X Y).ExactAt n) ∧
    (∀ {X Y : InternalTranslate C}, X.shift ≠ Y.shift → ∀ (n : ℤ)
      (x : InternalTranslate.component X Y n),
      ((powerProjection support).map X.base Y.base).f x.val = 0) ∧
    (∀ a b (f : (C.Hom a b).V), (deg a, twist a) ≠ (deg b, twist b) → ρ.onArrow a b f = 0) ∧
    (∀ a (f : (C.Hom a a).V), ∃! c : k, ∀ x, ρ.onArrow a a f x = c • x) ∧
    (∀ x, (Ordinary.labelSplitting k 2 0).projector x +
      (Ordinary.determinantSplitting k).projector x = x) ∧
    ((FiniteLabelClosure P).ι ⋙ G).Faithful ∧
    (∀ {T : Triangle TCat} (_ : T ∈ distTriang TCat),
      FiniteLabelClosure P T.obj₁ → FiniteLabelClosure P T.obj₃ →
      FiniteLabelClosure P T.obj₂ ∧
      Module.finrank k (G.obj T.obj₂) =
        Module.finrank k (G.obj T.obj₁) + Module.finrank k (G.obj T.obj₃)) := by
  dsimp only
  have hdiag := weightZeroActionOfOrdinaryLabels_diag_offdiag deg twist w hw intertwine hunit hcomp
  refine ⟨fun X Y _ hn => powerCutSupport_homCochain_exactAt_neg support X Y hn,
    fun hne n x => powerProjection_kills_nonzero_shift support hne n x,
    hdiag.left, hdiag.right, fun x => sym_add_det_projector_eq_id x,
    faithful_finiteLabelClosure G hL hHom,
    fun ht h₁ h₃ => ⟨finiteLabelClosure_extension ht h₁ h₃,
      finiteLabelClosure_finrank_add_of_distTriang G hL hfinite ht h₁ h₃⟩⟩

/-- End-to-End Geometric & Homological Pipeline (`ExteriorConeReduction` +
`ExteriorSubstitutionFlag` + `FibrewiseQuotient` + `MovingApertureFamilies` + `InputBoundary` +
`IntermediateStringCuts` + `OppositeCoreCylinder`): unifies bilateral reopened cone nilpotence,
`ExteriorFlag` realization on `IntermediateStringCuts.compare`, total small-string quasi-iso,
`MovingCover.chartAction` 2-variable functoriality, `OppositeCoreCylinder` invariance under
`rotatingMovieCover`, `FibrewiseQuotient` path lifting, and `InputBoundary` path stratum
constancy. -/
theorem exterior_cone_aperture_stringCut_pipeline
    {k : Type} [CommRing k] {A B A' B' : GComplex k} (f : GComplex.Hom A B)
    (rA : GComplex.DeformationRetract A A') (rB : GComplex.DeformationRetract B B')
    (g : GComplex.Hom B' A') (H : Module.End k A'.V) (J : Module.End k B'.V)
    (hsrc : ∀ u, A'.d (H u) + H (A'.d u) = u - g.f ((rB.project.comp (f.comp rA.embed)).f u))
    (htgt : ∀ v, B'.d (J v) + J (B'.d v) = v - (rB.project.comp (f.comp rA.embed)).f (g.f v))
    {PMov WMov : Type} [TopologicalSpace PMov] [TopologicalSpace WMov]
    [CompactSpace PMov] [T2Space PMov] [T2Space WMov]
    (TThom : ThomModel) (E₁ E₂ E₃ : MeridionalCut.MovingCover PMov WMov)
    (pCore qCore : MeridionalCut.Disk) (rRad : I) (angle : C(PMov, Circle))
    {LStr : Type} (XStr : SimplicialObject TopCat.{0})
    (UStr : LStr → TopologicalSpace.Opens (XStr _⦋1⦌))
    (coverStr : ∀ y : XStr _⦋1⦌, ∃ l, y ∈ UStr l)
    {AStr : Type 1} [Category.{0} AStr] [Abelian AStr] [HasCoproducts.{0} AStr]
    (KStr : SimplicialObject AStr) (nStr : ℕ)
    (FCh : ChainComplex AStr ℕ)
    (aCh : (IntermediateStringCuts.chains KStr (IntermediateStringCuts.small XStr UStr)).obj
      (Opposite.op ⦋nStr⦌) ⟶ FCh)
    (bCh : (IntermediateStringCuts.chains KStr (XStr ⋙ TopCat.toSSet)).obj
      (Opposite.op ⦋nStr⦌) ⟶ FCh)
    (HCh : Homotopy aCh ((IntermediateStringCuts.compare XStr UStr KStr).app
      (Opposite.op ⦋nStr⦌) ≫ bCh))
    {XQuot BQuot : Type} [TopologicalSpace XQuot] [TopologicalSpace BQuot]
    (pQuot : C(XQuot, BQuot)) (relQuot : XQuot → XQuot → Prop)
    (overQuot : ∀ x y, relQuot x y → pQuot x = pQuot y)
    (WQuot : BQuot → TopologicalSpace.Opens BQuot) (hbQuot : ∀ b, b ∈ WQuot b)
    (FQuot : BQuot → Type) [∀ b, TopologicalSpace (FQuot b)]
    (frelQuot : ∀ b, FQuot b → FQuot b → Prop)
    (chartsQuot : ∀ b, FibrewiseQuotient.Chart pQuot relQuot (WQuot b) (FQuot b) (frelQuot b))
    {VMan KMan NMan : Type*} [NormedAddCommGroup VMan] [NormedSpace ℝ VMan]
    [FiniteDimensional ℝ VMan] [TopologicalSpace KMan]
    {JMan : ModelWithCorners ℝ VMan KMan} [TopologicalSpace NMan]
    [ChartedSpace KMan NMan] [IsManifold JMan ∞ NMan]
    {nIn : ℕ} {UIn : TopologicalSpace.Opens NMan}
    {oIn : _root_.Orientation ℝ (Fin 3 → ℝ) (Fin 3)}
    {aIn : TauCeti.Manifold.Orientation JMan NMan (Fin 3)}
    (hLin : HasSupportedLinearSections nIn UIn oIn aIn) :
    let s := ExteriorChart.reopenStep (rB.project.comp (f.comp rA.embed)) g H J
    let step := ExteriorChart.liftStep (ExteriorChart.sourceCone f rA)
      (ExteriorChart.liftStep (ExteriorChart.targetCone (f.comp rA.embed) rB) s)
    let fold := (IntermediateStringCuts.compare XStr UStr KStr).app (Opposite.op ⦋nStr⦌)
    (∀ x, ((GComplex.cone f).cutRemainder step ^ 2) x = 0) ∧
    ((biprod.inl ≫ HomologicalComplex.homotopyCofiber.inr (ExteriorFlag.boundary fold)) ≫
        ExteriorFlag.realize fold aCh bCh HCh = aCh) ∧
    QuasiIso (HomologicalComplex₂.total.map
      ((AlgebraicTopology.alternatingFaceMapComplex _).map
        (IntermediateStringCuts.compare XStr UStr KStr)) (ComplexShape.down ℕ)) ∧
    (∀ (q : ℤ) (φ₁ : GComplex.Hom A B) (φ₂ : GComplex.Hom B B'),
      E₁.chartAction TThom E₂ φ₁ q ≫ E₂.chartAction TThom E₃ φ₂ q =
        E₁.chartAction TThom E₃ (φ₂.comp φ₁) q) ∧
    (∀ (i : Bool × Option Bool) (u : PMov) (v : I × MeridionalCut.AperturePatch rRad i.snd),
      (MeridionalCut.coreCylinder pCore qCore).f
          ((MeridionalCut.rotatingMovieCover rRad angle).plot i (u, v)) =
        (MeridionalCut.coreCylinder pCore qCore).f (MeridionalCut.moviePatch rRad i v)) ∧
    (∀ (γ : C(unitInterval, BQuot)) (q₀ : Quot relQuot),
      FibrewiseQuotient.projection pQuot relQuot overQuot q₀ = γ 0 →
      ∃ lift : C(unitInterval, Quot relQuot),
        (∀ t, FibrewiseQuotient.projection pQuot relQuot overQuot (lift t) = γ t) ∧
        lift 0 = q₀) ∧
    (∀ (i : Fin nIn) (γ : C(unitInterval, LinearInputConfiguration nIn UIn oIn aIn)),
      JMan.IsInteriorPoint ((γ 0).val i).proj ↔ JMan.IsInteriorPoint ((γ 1).val i).proj) :=
  ⟨bilateral_reopen_sq_zero f rA rB g H J hsrc htgt,
    exteriorFlag_realize_inl _ aCh bCh HCh,
    IntermediateStringCuts.quasiIso_total XStr UStr KStr coverStr,
    fun q φ₁ φ₂ => movingCover_chartAction_comp TThom E₁ E₂ E₃ φ₁ φ₂ q,
    fun i u v => (coreCylinder_invariant_rotatingMovieCover pCore qCore rRad angle i u v).left,
    fun γ q₀ h₀ => fibrewiseQuotient_path_lifting pQuot relQuot overQuot WQuot hbQuot FQuot
      frelQuot chartsQuot γ q₀ h₀,
    fun i γ => linearSections_interior_const_along_path hLin i γ⟩

/-- End-to-End Annular Diagram Pipeline (`ResolvedMulticurve` + `PlacedMulticurve` +
`ConeBankFaces` + `PortPotential` + `FiniteFiltration`): starting from a disjoint resolved
annular multicurve with a `MulticurvePlacement`, a triangulated realization `Φ` into `TCat`,
a concentrated faithful finite-dimensional fiber `G`, and matching seam weights on a planar stack,
simultaneously establishes:
1. Strict partial ordering of Jordan curves by `HasCoreCollar` and subset `MulticurveReduction`,
2. Finite web cone generation `Cx.FiniteWebCones S` for every placed multicurve and its cones,
   with nonclosed identity-cone bank letter over nontrivial `R`,
3. Transfer into `FiniteLabelClosure Q` carrying `FiberInDegreeZero G` and `Module.Finite kf`,
   with faithful morphism detection on all placed multicurves, and
4. Naturality and reduced seam cancellation of `PlanarStack.portPotential`. -/
theorem resolved_placed_multicurve_bank_potential_filtration_pipeline
    {R k : Type} [CommRing R] [Nontrivial R] [Invertible (2 : R)] [CommRing k] [Algebra k R]
    {Pig : Gl2.Pigments R} {AA BB DD : Type} [Fintype AA] [Fintype BB] [Fintype DD]
    {ι : Type*} (CCurve : ι → Set ℂ)
    (WCurve : Finset ι → Gl2.Tangle.FoamCat Pig k (AA ⊕ DD))
    (SCurve : Gl2.Tangle.FoamCat Pig k (AA ⊕ DD) → Prop)
    (place : Gl2.Tangle.FoamCat.MulticurvePlacement CCurve WCurve SCurve)
    (s : Finset ι)
    (jordan : ∀ i ∈ s, TauCeti.IsJordanCurve (CCurve i))
    (avoids : ∀ i ∈ s, (0 : ℂ) ∉ CCurve i)
    (separate : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (CCurve i) (CCurve j))
    {kf : Type*} [Field kf]
    {TCat : Type*} [Category* TCat] [Preadditive TCat] [HasZeroObject TCat] [HasShift TCat ℤ]
    [∀ n : ℤ, (shiftFunctor TCat n).Additive] [Pretriangulated TCat] [IsTriangulated TCat]
    (G : TCat ⥤ ModuleCat kf) [G.IsHomological] {Q : ObjectProperty TCat}
    (hL : ∀ ⦃X⦄, Q X → FiberInDegreeZero G X)
    (hHom : ∀ ⦃X Y : TCat⦄, Q X → Q Y → ∀ f : X ⟶ Y, G.map f = 0 → f = 0)
    (hfinite : ∀ ⦃X⦄, Q X → Module.Finite kf (G.obj X))
    (Φ : Gl2.Tangle.Cx (Gl2.Tangle.FoamCat Pig k (AA ⊕ DD)) ⥤ TCat)
    (hEmpty : ∀ K, IsEmpty K.X.ι → FiniteLabelClosure Q (Φ.obj K))
    (hCell : ∀ X n, SCurve X → FiniteLabelClosure Q (Φ.obj (Gl2.Tangle.Cx.single X n)))
    (hIso : ∀ {X Y : TCat}, (X ≅ Y) → FiniteLabelClosure Q X → FiniteLabelClosure Q Y)
    (hCone : ∀ {K L : Gl2.Tangle.Cx (Gl2.Tangle.FoamCat Pig k (AA ⊕ DD))} (f : K ⟶ L),
      ∃ T : Triangle TCat, T ∈ distTriang TCat ∧
        Nonempty (T.obj₁ ≅ Φ.obj L) ∧ Nonempty (T.obj₂ ≅ Φ.obj (Gl2.Tangle.Cx.cone f)) ∧
        Nonempty (T.obj₃ ≅ Φ.obj K))
    (FX : Gl2.Tangle.FoamCat Pig k (AA ⊕ BB)) (FY : Gl2.Tangle.FoamCat Pig k (BB ⊕ DD))
    (outL inL : AA ⊕ BB → k) (outR inR : BB ⊕ DD → k)
    (hLeft : ∀ b, outL (.inr b) = inR (.inl b))
    (hRight : ∀ b, outR (.inl b) = inL (.inr b)) (q n : ℤ) :
    MulticurveReduction CCurve s ∧
    Gl2.Tangle.Cx.FiniteWebCones SCurve
      (Gl2.Tangle.Cx.single ((WCurve s).shiftBy q) n) ∧
    (Gl2.Tangle.FoamCat.homComplex
        ((Gl2.Tangle.Cx.single ((WCurve s).shiftBy q) n).hShift 1)
        (Gl2.Tangle.Cx.cone (𝟙 (Gl2.Tangle.Cx.single ((WCurve s).shiftBy q) n)))).d
      (Gl2.Tangle.FoamCat.matrixIncl _ _
        (Gl2.Tangle.Cx.coneInclSource (𝟙 (Gl2.Tangle.Cx.single ((WCurve s).shiftBy q) n)))) ≠ 0 ∧
    (FiniteLabelClosure Q (Φ.obj (Gl2.Tangle.Cx.single ((WCurve s).shiftBy q) n)) ∧
      FiberInDegreeZero G (Φ.obj (Gl2.Tangle.Cx.single ((WCurve s).shiftBy q) n)) ∧
      Module.Finite kf (G.obj (Φ.obj (Gl2.Tangle.Cx.single ((WCurve s).shiftBy q) n)))) ∧
    (∀ {t : Finset ι}, t ⊆ s → ∀ (q' n' : ℤ)
      (f g : Φ.obj (Gl2.Tangle.Cx.single ((WCurve s).shiftBy q) n) ⟶
        Φ.obj (Gl2.Tangle.Cx.single ((WCurve t).shiftBy q') n')),
      G.map f = G.map g → f = g) ∧
    ((Gl2.Tangle.FoamCat₀.reduce Pig k _).map (PlanarStack.glue.map
        (PlanarStack.portPotential (Gl2.Tangle.FoamCat.tensorObj FX FY)
          (Sum.elim outL outR) (Sum.elim inL inR))) =
      (Gl2.Tangle.FoamCat₀.reduce Pig k _).map
        (PlanarStack.portPotential (PlanarStack.obj FX FY)
          (Sum.elim (outL ∘ Sum.inl) (outR ∘ Sum.inr))
          (Sum.elim (inL ∘ Sum.inl) (inR ∘ Sum.inr)))) := by
  have htrans := placedMulticurve_fiber_concentration_and_finite G hL hfinite place Φ
    hEmpty hCell hIso hCone s jordan avoids separate q n
  refine ⟨multicurveReduction CCurve s jordan avoids separate,
    Gl2.Tangle.FoamCat.placedMulticurve_mem CCurve WCurve SCurve place s jordan avoids separate q n,
    PlanarStack.single_cone_letter_nonclosed ((WCurve s).shiftBy q) n,
    htrans, fun hts q' n' f g hfg => ?_,
    PlanarStack.reduced_glue_portPotential FX FY outL inL outR inR hLeft hRight⟩
  have ht := finiteWebCones_mem_finiteLabelClosure Φ hEmpty hCell hIso hCone
    (placedMulticurve_mem_subset place hts jordan avoids separate q' n')
  exact finiteLabelClosure_eq_of_fiber_eq G hL hHom htrans.left ht hfg

/-- Master Coherence Theorem unifying all 15 `ExoticS4.Lib.Annular.*` leaf modules into a single
certificate combining all four pillars of `PerverseMulticurveApertureReductionMasterPackage`. -/
theorem perverseMulticurveApertureReduction_master_coherence
    {k R : Type} [Field k] [CharZero k] [CommRing R] [Invertible (2 : R)] [Algebra k R]
    {Pig : Gl2.Pigments R}
    {C : DGCat k} (support : PowerCutSupport C) (ρ : WeightZeroAction C)
    {TCat : Type*} [Category* TCat] [Preadditive TCat] [HasZeroObject TCat] [HasShift TCat ℤ]
    [∀ n : ℤ, (shiftFunctor TCat n).Additive] [Pretriangulated TCat] [IsTriangulated TCat]
    (G : TCat ⥤ ModuleCat k) [G.IsHomological] {P : ObjectProperty TCat}
    (hL : ∀ ⦃X⦄, P X → FiberInDegreeZero G X)
    (hHom : ∀ ⦃X Y : TCat⦄, P X → P Y → ∀ f : X ⟶ Y, G.map f = 0 → f = 0)
    (hfinite : ∀ ⦃X⦄, P X → Module.Finite k (G.obj X))
    {C₁ C₂ C₁' C₂' : GComplex k} (f : GComplex.Hom C₁ C₂)
    (rA : GComplex.DeformationRetract C₁ C₁') (rB : GComplex.DeformationRetract C₂ C₂')
    {AA B₀ B₁ EE JJ : Type} [Finite AA] [Finite B₀] [Finite EE]
    (LSp : Gl2.Tangle.Cx (Gl2.Tangle.FoamCat Pig k (AA ⊕ B₀)))
    (SSp : Gl2.Tangle.Cx (Gl2.Tangle.FoamCat Pig k (B₁ ⊕ EE)))
    (KSp : JJ → Gl2.Tangle.Cx (Gl2.Tangle.FoamCat Pig k (B₀ ⊕ B₁))) {uSp vSp : JJ}
    (φSp : KSp uSp ⟶ KSp vSp)
    {VCh : Type*} [Category VCh] [Abelian VCh]
    {Ch₁ Ch₂ ChF : ChainComplex VCh ℕ} (fold : Ch₁ ⟶ Ch₂)
    (aFlag : Ch₁ ⟶ ChF) (bFlag : Ch₂ ⟶ ChF) (HFlag : Homotopy aFlag (fold ≫ bFlag))
    {XQuot BQuot : Type} [TopologicalSpace XQuot] [TopologicalSpace BQuot]
    (pQuot : C(XQuot, BQuot)) (relQuot : XQuot → XQuot → Prop)
    (overQuot : ∀ x y, relQuot x y → pQuot x = pQuot y)
    (WQuot : BQuot → TopologicalSpace.Opens BQuot) (hbQuot : ∀ b, b ∈ WQuot b)
    (FQuot : BQuot → Type) [∀ b, TopologicalSpace (FQuot b)]
    (frelQuot : ∀ b, FQuot b → FQuot b → Prop)
    (chartsQuot : ∀ b, FibrewiseQuotient.Chart pQuot relQuot (WQuot b) (FQuot b) (frelQuot b))
    {PMov WMov : Type} [TopologicalSpace PMov] [TopologicalSpace WMov]
    [CompactSpace PMov] [T2Space PMov] [T2Space WMov]
    (TThom : ThomModel) (EMov EMov' : MeridionalCut.MovingCover PMov WMov)
    (pCore qCore : MeridionalCut.Disk) (rRad : I) (angle : C(PMov, Circle))
    {LStr : Type} (XStr : SimplicialObject TopCat.{0})
    (UStr : LStr → TopologicalSpace.Opens (XStr _⦋1⦌))
    (coverStr : ∀ y : XStr _⦋1⦌, ∃ l, y ∈ UStr l)
    {AStr : Type 1} [Category.{0} AStr] [Abelian AStr] [HasCoproducts.{0} AStr]
    (KStr : SimplicialObject AStr)
    {VMan KMan NMan : Type*} [NormedAddCommGroup VMan] [NormedSpace ℝ VMan]
    [FiniteDimensional ℝ VMan] [TopologicalSpace KMan]
    {JMan : ModelWithCorners ℝ VMan KMan} [TopologicalSpace NMan]
    [ChartedSpace KMan NMan] [IsManifold JMan ∞ NMan]
    {nIn : ℕ} {UIn : TopologicalSpace.Opens NMan}
    {oIn : _root_.Orientation ℝ (Fin 3 → ℝ) (Fin 3)}
    {aIn : TauCeti.Manifold.Orientation JMan NMan (Fin 3)}
    (hLin : HasSupportedLinearSections nIn UIn oIn aIn)
    (FX : Gl2.Tangle.FoamCat Pig k (AA ⊕ B₀)) (FY : Gl2.Tangle.FoamCat Pig k (B₀ ⊕ EE))
    (outL inL : AA ⊕ B₀ → k) (outR inR : B₀ ⊕ EE → k)
    (hLeft : ∀ b, outL (.inr b) = inR (.inl b))
    (hRight : ∀ b, outR (.inl b) = inL (.inr b))
    {ι BCurve : Type} (CCurve : ι → Set ℂ)
    (WCurve : Finset ι → Gl2.Tangle.FoamCat Pig k BCurve)
    (SCurve : Gl2.Tangle.FoamCat Pig k BCurve → Prop)
    (place : Gl2.Tangle.FoamCat.MulticurvePlacement CCurve WCurve SCurve)
    (sCurve : Finset ι)
    (jordan : ∀ i ∈ sCurve, TauCeti.IsJordanCurve (CCurve i))
    (avoids : ∀ i ∈ sCurve, (0 : ℂ) ∉ CCurve i)
    (separate : ∀ i ∈ sCurve, ∀ j ∈ sCurve, i ≠ j → Disjoint (CCurve i) (CCurve j)) :
    (∀ (X Y : InternalTranslate C) (n : ℤ), n < 0 →
        (InternalTranslate.homCochain X Y).ExactAt n) ∧
      ((FiniteLabelClosure P).ι ⋙ G).Faithful ∧
      (bilateralCone f rA rB).project.QuasiIso ∧
      TauCeti.TopCat.serreFibrations
        (_root_.TopCat.ofHom (FibrewiseQuotient.projection pQuot relQuot overQuot)) ∧
      QuasiIso (HomologicalComplex₂.total.map
        ((AlgebraicTopology.alternatingFaceMapComplex _).map
          (IntermediateStringCuts.compare XStr UStr KStr)) (ComplexShape.down ℕ)) ∧
      (∀ (i : Fin nIn), IsLocallyConstant (fun b : LinearInputConfiguration nIn UIn oIn aIn =>
        JMan.IsInteriorPoint (b.val i).proj)) ∧
      (∀ q n : ℤ, Gl2.Tangle.Cx.FiniteWebCones SCurve
        (Gl2.Tangle.Cx.single ((WCurve sCurve).shiftBy q) n)) := by
  let := Fintype.ofFinite AA
  let := Fintype.ofFinite B₀
  let := Fintype.ofFinite EE
  have M := perverseMulticurveApertureReductionMasterPackage support ρ G hL hHom hfinite
    f rA rB LSp SSp KSp φSp fold aFlag bFlag HFlag pQuot relQuot overQuot WQuot hbQuot FQuot
    frelQuot chartsQuot TThom EMov EMov' pCore qCore rRad angle XStr UStr coverStr KStr hLin
    FX FY outL inL outR inR hLeft hRight CCurve WCurve SCurve place sCurve jordan avoids separate
  exact ⟨M.perverseFiltration.perverseExactNeg,
    M.perverseFiltration.filtrationFaithful,
    M.exteriorQuotient.bilateralQuasiIso,
    M.exteriorQuotient.quotientSerre,
    M.aperturePotential.stringCutQuasiIso.right,
    M.aperturePotential.inputInteriorLocallyConst,
    M.multicurvePlacement.subsetFiniteCones (Finset.Subset.refl sCurve)⟩

end MasterAssembly

end ExoticS4.Lib.Annular.PerverseMulticurveApertureReductionAssembly
