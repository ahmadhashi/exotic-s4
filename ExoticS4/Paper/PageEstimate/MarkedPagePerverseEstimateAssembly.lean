module

public import ExoticS4.Paper.Page
public import ExoticS4.Paper.PageEstimate.MarkedHom
public import ExoticS4.Paper.PageEstimate.Geometry
public import ExoticS4.Paper.PageEstimate.MarkedCollar
public import ExoticS4.Paper.PageEstimate.MarkedCollarTest
public import ExoticS4.Paper.PageEstimate.HoopCap
public import ExoticS4.Paper.PageEstimate.HoopReading
public import ExoticS4.Paper.PageEstimate.TranslatedBar
public import ExoticS4.Paper.PageEstimate.MarkedTranslation
public import ExoticS4.Paper.PageEstimate.PlacedSheets
public import ExoticS4.Paper.Heart.Statement
public import ExoticS4.Paper.Heart.ThroughState
public import ExoticS4.Paper.Heart.CompositionSeries
public import ExoticS4.Paper.Heart.PerverseSorting
public import ExoticS4.Paper.Heart.QuantumLayer

/-!
# Marked-Page, Reflected-Hoop, Perverse-Heart & Translated-Diagram Assembly

This flagship Paper-layer assembly unifies all 15 remaining modules across
`ExoticS4/Paper/Page.lean`, `ExoticS4/Paper/PageEstimate/`, and the 5-leaf perverse heart chain
in `ExoticS4/Paper/Heart/` (`Page`, `MarkedHom`, `Geometry`, `MarkedCollar`, `MarkedCollarTest`,
`HoopCap`, `HoopReading`, `TranslatedBar`, `MarkedTranslation`, `PlacedSheets`,
`Heart.Statement`, `Heart.ThroughState`, `Heart.CompositionSeries`, `Heart.PerverseSorting`,
`Heart.QuantumLayer`) into five cohesive sections:

1. **Section 1 — Placed Page Geometry, Marked Hom Calculus & Marked Collar Retractions:**
   Develops the geometry of `FourHoledPage`, `PlacedPages.PairPresentation`, and
   `PageTestGeometry.Label` (`Geometry`), establishes the full contravariant functoriality and
   naturality calculus of `vacuumHom`, `vacuumHomMap`, and `vacuumHomComparison` (`MarkedHom`,
   `MarkedCollar`, `MarkedCollarTest`), bridges `PageTestGeometry.Label` directly with
   `MarkedPageCollar.compareParallel_simple_retract` to transfer `CohGE`, `CohHLE`, and
   `HasRelativeBound` from sewn parallel tests to simple page labels, and packages the result into
   `MarkedCollarGeometryPackage`.
2. **Section 2 — Reflected Hoop Cap Action, Internal Node Reading & Tested Saddle Squares:**
   Proves identity and composition laws for `hoopCapMap` and its adjunction mate (`HoopCap`),
   develops cohomology-level excision reading for `hoopNodeMap`, functoriality of
   `MarkedPageCollar.activeBank`, and explicit evaluation of `hoopSaddleMap` (`HoopReading`),
   upgrades `testedVacuumMovie_sew` and `MarkedPageCollar.testSaddle_sew` to cone
   quasi-isomorphisms, `CohGE` equivalences, and simple-retract compatibility across the
   three-annulus collar, and packages the pipeline into `ReflectedHoopReadingPackage`.
3. **Section 3 — Perverse Heart, Exact Stacking, Composition Series, Sorting & Quantum Layers:**
   Strengthens `PlanarBounds`, `SimpleLabels`, `InHeart`, and `ExactStacking` (`Heart.Statement`)
   and their reflected triangle bounds (`Heart.ThroughState`), builds the shift/series/transfer
   equivalence `Series base n (vacuum.transfer place (P.yoneda X)) ↔ Series base n (vacuumHom ...)`
   (`Heart.CompositionSeries`, `MarkedHom`), proves multiplicity and parity laws for
   `SimpleFiltration.sort` (`Heart.PerverseSorting`), and chains `BottomLayer` through
   `layer_injective`, `cone_to_simple_cohGE`, `cone_ofElement`, and `series_cone_vacuumHom` into
   the complete Lemma X:11.4 end-to-end pipeline (`Heart.QuantumLayer`) and
   `PerverseHeartQuantumPackage`.
4. **Section 4 — Page Estimate, Localized Fork Translation, Placed Seam Sheets & Theorem 13.1:**
   Develops the complete orthogonal-idempotent algebra of `PlacedSeamSheets` and `PlacedVolume`,
   verifies the Figure 2 seam-slot incidence degrees, proves `PlacedVolume.Transport` identity and
   composition laws, feeds `PlacedVolume` directly into `UnprojectedDiagram.upper_marked_sheet`
   (`PlacedSheets`, `MarkedTranslation`), establishes cohomological nonvanishing and strictness
   transport across `UnprojectedDiagram` and `localizedForkCollar` (`TranslatedBar`,
   `MarkedTranslation`), generalizes `CellResolution` bounds to arbitrary thresholds, and unifies
   Theorems 11.1, 11.1_f, and 13.1 (`Page`) into `TranslatedDiagramVolumePackage`.
5. **Section 5 — Master Marked-Page Perverse-Estimate Unifying Assembly:**
   Unifies all four thematic packages into `PageEstimateFromPerverseCollar`,
   `MarkedPagePerverseEstimateMasterPackage`, and top-level flagship theorems spanning all 15
   leaf modules end-to-end.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace ExoticS4.PageEstimate.MarkedPagePerverseEstimateAssembly

open DGCat GComplex Strict PageCalculation
open scoped TensorProduct

/-! ## Section 1: Placed Page Geometry, Marked Hom Calculus & Marked Collar Retractions -/

section MarkedCollarGeometry

/-! ### 1.1 Four-Holed Page Carrier, Placed Pair Presentations & Simple Label Retracts -/

section FourHoledGeometry

/-- Every inner hole center lies strictly inside the outer open disk of a `FourHoledPage`. -/
theorem FourHoledPage.hole_mem_outerBall (P : FourHoledPage) (i : Fin 3) :
    P.hole i ∈ Metric.ball P.center P.radius :=
  P.hole_inside i (Metric.mem_closedBall_self (P.holeRadius_pos i).le)

/-- The outer radius of a `FourHoledPage` is strictly positive. -/
theorem FourHoledPage.radius_pos (P : FourHoledPage) : 0 < P.radius := by
  have h := FourHoledPage.hole_mem_outerBall P 0
  rw [Metric.mem_ball] at h
  exact lt_of_le_of_lt dist_nonneg h

/-- The carrier of a `FourHoledPage` is contained in the outer closed disk. -/
theorem FourHoledPage.carrier_subset_closedBall (P : FourHoledPage) :
    P.carrier ⊆ Metric.closedBall P.center P.radius :=
  Set.sdiff_subset

/-- The carrier of a `FourHoledPage` is disjoint from every open inner hole. -/
theorem FourHoledPage.carrier_disjoint_hole (P : FourHoledPage) (i : Fin 3) :
    Disjoint P.carrier (Metric.ball (P.hole i) (P.holeRadius i)) := by
  rw [Set.disjoint_left]
  intro x hx hxi
  exact hx.2 (Set.mem_iUnion.mpr ⟨i, hxi⟩)

/-- The carrier of a `FourHoledPage` is a closed subset of the Euclidean plane `E2`. -/
theorem FourHoledPage.isClosed_carrier (P : FourHoledPage) : IsClosed P.carrier :=
  Metric.isClosed_closedBall.sdiff (isOpen_iUnion fun _ => Metric.isOpen_ball)

/-- The carrier of a `FourHoledPage` is compact in `E2`. -/
theorem FourHoledPage.isCompact_carrier (P : FourHoledPage) : IsCompact P.carrier :=
  (isCompact_closedBall P.center P.radius).of_isClosed_subset
    (FourHoledPage.isClosed_carrier P) (FourHoledPage.carrier_subset_closedBall P)

/-- Distinct inner holes of a `FourHoledPage` have distinct centers. -/
theorem FourHoledPage.hole_injective (P : FourHoledPage) : Function.Injective P.hole := by
  intro i j hij
  by_contra hne
  have hdisj := P.hole_disjoint hne
  have hi : P.hole i ∈ Metric.closedBall (P.hole i) (P.holeRadius i) :=
    Metric.mem_closedBall_self (P.holeRadius_pos i).le
  have hj : P.hole i ∈ Metric.closedBall (P.hole j) (P.holeRadius j) := by
    rw [hij]
    exact Metric.mem_closedBall_self (P.holeRadius_pos j).le
  exact Set.disjoint_left.mp hdisj hi hj

/-- The boundary sphere of every inner hole lies inside the carrier of the `FourHoledPage`. -/
theorem FourHoledPage.holeSphere_subset_carrier (P : FourHoledPage) (i : Fin 3) :
    Metric.sphere (P.hole i) (P.holeRadius i) ⊆ P.carrier := by
  intro x hx
  refine ⟨Metric.ball_subset_closedBall (P.hole_inside i (Metric.sphere_subset_closedBall hx)), ?_⟩
  simp only [Set.mem_iUnion, not_exists]
  intro j hxj
  by_cases hij : i = j
  · subst hij
    rw [Metric.mem_sphere] at hx
    rw [Metric.mem_ball] at hxj
    linarith
  · exact Set.disjoint_left.mp (P.hole_disjoint hij)
      (Metric.sphere_subset_closedBall hx) (Metric.ball_subset_closedBall hxj)

variable {M : Type} [TopologicalSpace M] {T : ThomModel} {P : PlacedPages M T}

/-- Every foot at node `i` belongs to the image of page `i` itself, because the other placed page
is disjoint from the `i`-th node slice (X l.6756–6758, l.7153–7155). -/
theorem PlacedPages.PairPresentation.feet_subset_place_image (p : P.PairPresentation) (i : Fin 2) :
    p.feet i ⊆ P.place i '' p.curve i := by
  intro x ⟨hx_surf, hx_slice⟩
  rw [p.carrier_eq, Set.mem_iUnion] at hx_surf
  obtain ⟨j, hj⟩ := hx_surf
  by_cases hji : j = i
  · subst hji
    exact hj
  · exfalso
    have hdisj := P.node_clear i j (Ne.symm hji)
    have hrange : x ∈ Set.range (P.place j) := by
      rcases hj with ⟨y, -, rfl⟩
      exact ⟨y, rfl⟩
    exact Set.disjoint_left.mp hdisj hx_slice hrange

/-- The node feet at page `i` equal the intersection of the `i`-th placed curve with the `i`-th
node slice. -/
theorem PlacedPages.PairPresentation.feet_eq_curve_inter (p : P.PairPresentation) (i : Fin 2) :
    p.feet i = (P.place i '' p.curve i) ∩ P.collars.slice (P.node i) 0 := by
  refine Set.Subset.antisymm
    (fun x hx => ⟨PlacedPages.PairPresentation.feet_subset_place_image p i hx, hx.2⟩) ?_
  rintro x ⟨hx_curve, hx_slice⟩
  refine ⟨?_, hx_slice⟩
  rw [p.carrier_eq]
  exact Set.mem_iUnion.mpr ⟨i, hx_curve⟩

/-- The node feet at page `0` and page `1` are disjoint. -/
theorem PlacedPages.PairPresentation.feet_disjoint (p : P.PairPresentation) :
    Disjoint (p.feet 0) (p.feet 1) := by
  refine Set.disjoint_left.mpr fun x h0 h1 => ?_
  have hr0 : x ∈ Set.range (P.place 0) := by
    rcases PlacedPages.PairPresentation.feet_subset_place_image p 0 h0 with ⟨y, -, rfl⟩
    exact ⟨y, rfl⟩
  have hr1 : x ∈ Set.range (P.place 1) := by
    rcases PlacedPages.PairPresentation.feet_subset_place_image p 1 h1 with ⟨y, -, rfl⟩
    exact ⟨y, rfl⟩
  exact Set.disjoint_left.mp P.place_disjoint hr0 hr1

/-- A placed pair presentation has width zero at node `i` if and only if its feet set at node `i`
is empty. -/
theorem PlacedPages.PairPresentation.width_eq_zero_iff (p : P.PairPresentation) (i : Fin 2) :
    p.width i = 0 ↔ p.feet i = ∅ := by
  constructor
  · intro h0
    by_contra hne
    have hpos : 0 < p.width i :=
      (p.width_pos_iff i).mpr (Set.ne_empty_iff_nonempty.mp hne)
    omega
  · intro hempty
    by_contra hne
    have hpos : 0 < p.width i := Nat.pos_of_ne_zero hne
    have hnon : (p.feet i).Nonempty := (p.width_pos_iff i).mp hpos
    rw [hempty] at hnon
    exact Set.not_nonempty_empty hnon

/-- Total geometric node width across both pages of a placed pair presentation. -/
def PlacedPages.PairPresentation.totalWidth (p : P.PairPresentation) : ℕ :=
  p.width 0 + p.width 1

/-- Total node width equals the sum of the two components of `nodeInt`. -/
theorem PlacedPages.PairPresentation.totalWidth_eq_nodeInt (p : P.PairPresentation) :
    PlacedPages.PairPresentation.totalWidth p = p.nodeInt.1 + p.nodeInt.2 := rfl

/-- Total node width vanishes if and only if both node feet sets are empty. -/
theorem PlacedPages.PairPresentation.totalWidth_eq_zero_iff (p : P.PairPresentation) :
    PlacedPages.PairPresentation.totalWidth p = 0 ↔ p.feet 0 = ∅ ∧ p.feet 1 = ∅ := by
  simp only [PlacedPages.PairPresentation.totalWidth, Nat.add_eq_zero_iff,
    PlacedPages.PairPresentation.width_eq_zero_iff]

/-- If `p` and `q` are minimal and mutually isotopic at page `i`, they have equal node width
at page `i`. -/
theorem PlacedPages.PairPresentation.width_eq_of_minimal_isotopic {p q : P.PairPresentation}
    (hp : p.Minimal) (hq : q.Minimal) (i : Fin 2)
    (hpq : p.IsotopicAt q i) (hqp : q.IsotopicAt p i) :
    p.width i = q.width i :=
  le_antisymm (hp i q hpq) (hq i p hqp)

/-- If two minimal presentations are mutually isotopic on both pages, their `nodeInt` pairs
coincide. -/
theorem PlacedPages.PairPresentation.nodeInt_eq_of_minimal_isotopic {p q : P.PairPresentation}
    (hp : p.Minimal) (hq : q.Minimal)
    (hpq : ∀ i, p.IsotopicAt q i) (hqp : ∀ i, q.IsotopicAt p i) :
    p.nodeInt = q.nodeInt :=
  Prod.ext (width_eq_of_minimal_isotopic hp hq 0 (hpq 0) (hqp 0))
    (width_eq_of_minimal_isotopic hp hq 1 (hpq 1) (hqp 1))

end FourHoledGeometry

/-! ### 1.2 Functorial Calculus of `vacuumHom`, `vacuumHomMap`, and `vacuumHomComparison` -/

section MarkedHomCalculus

variable {k : Type} [Field k] {R A B C : DGCat k}

private theorem leftModuleHom_ext {L L' : R.LeftModule} {φ ψ : L.Hom L'}
    (h : ∀ a, φ.app a = ψ.app a) : φ = ψ := by
  cases φ
  cases ψ
  congr
  funext a
  exact h a

/-- `vacuumHomMap` sends the identity morphism to the identity of `vacuumHom`. -/
theorem vacuumHomMap_id (v : R.DGFunctor C) (x : C.Obj) :
    vacuumHomMap v (C.id x) (C.id_closed x) (C.id_deg x) =
      LeftModule.Hom.id (vacuumHom v x) := by
  refine leftModuleHom_ext fun a => GComplex.Hom.ext (LinearMap.ext fun f => ?_)
  change C.compL x x (v.obj a) f (C.id x) = f
  exact C.comp_id x (v.obj a) f

/-- `vacuumHomMap` is contravariantly functorial in closed degree-`(0,0)` morphisms of `C`. -/
theorem vacuumHomMap_comp (v : R.DGFunctor C) {x y z : C.Obj}
    (u₁ : (C.Hom y x).V) (hu₁ : (C.Hom y x).d u₁ = 0) (du₁ : u₁ ∈ (C.Hom y x).deg 0 0)
    (u₂ : (C.Hom z y).V) (hu₂ : (C.Hom z y).d u₂ = 0) (du₂ : u₂ ∈ (C.Hom z y).deg 0 0) :
    vacuumHomMap v (C.compL z y x u₁ u₂)
      (by
        rw [C.d_compL, hu₁, hu₂, map_zero, LinearMap.zero_apply, map_zero, add_zero])
      (C.compL_mem z y x du₁ du₂ (zero_add 0) (zero_add 0)) =
      (vacuumHomMap v u₂ hu₂ du₂).comp (vacuumHomMap v u₁ hu₁ du₁) := by
  refine leftModuleHom_ext fun a => GComplex.Hom.ext (LinearMap.ext fun f => ?_)
  change C.compL z x (v.obj a) f (C.compL z y x u₁ u₂) =
    C.compL z y (v.obj a) (C.compL y x (v.obj a) f u₁) u₂
  exact (C.assoc z y x (v.obj a) u₂ u₁ f).symm

/-- Tested `barMap` preserves the identity `vacuumHomMap`. -/
theorem barMap_vacuumHomMap_id (v : R.DGFunctor C) (x : C.Obj) (T : R.RightModule) :
    barMap T (vacuumHomMap v (C.id x) (C.id_closed x) (C.id_deg x)) =
      GComplex.Hom.id (barTensor T (vacuumHom v x)) := by
  rw [vacuumHomMap_id]
  exact GComplex.Hom.ext (LinearMap.ext fun z => barMapV_id T z)

/-- Tested `barMap` respects contravariant composition of `vacuumHomMap`. -/
theorem barMap_vacuumHomMap_comp (v : R.DGFunctor C) {x y z : C.Obj}
    (u₁ : (C.Hom y x).V) (hu₁ : (C.Hom y x).d u₁ = 0) (du₁ : u₁ ∈ (C.Hom y x).deg 0 0)
    (u₂ : (C.Hom z y).V) (hu₂ : (C.Hom z y).d u₂ = 0) (du₂ : u₂ ∈ (C.Hom z y).deg 0 0)
    (T : R.RightModule) :
    barMap T (vacuumHomMap v (C.compL z y x u₁ u₂)
      (by rw [C.d_compL, hu₁, hu₂, map_zero, LinearMap.zero_apply, map_zero, add_zero])
      (C.compL_mem z y x du₁ du₂ (zero_add 0) (zero_add 0))) =
      (barMap T (vacuumHomMap v u₂ hu₂ du₂)).comp (barMap T (vacuumHomMap v u₁ hu₁ du₁)) := by
  rw [vacuumHomMap_comp v u₁ hu₁ du₁ u₂ hu₂ du₂]
  exact GComplex.Hom.ext (LinearMap.ext fun w =>
    (barMapV_comp false false T _ _ w).symm)

/-- Length-zero bar pairs of closed elements are closed. -/
theorem barPair_tmul_closed {M : R.RightModule} {N : R.LeftModule} (a : R.Obj)
    {m : (M.obj a).V} {x : (N.obj a).V} (hm : (M.obj a).d m = 0) (hx : (N.obj a).d x = 0) :
    (barTensor M N).d ((barPair M N a).f (m ⊗ₜ[k] x)) = 0 := by
  rw [← (barPair M N a).comm_apply, GComplex.tensor_d_tmul, hm, hx,
    TensorProduct.zero_tmul, TensorProduct.tmul_zero, add_zero, map_zero]

/-- Cohomology reading of `vacuumHomMap` on a closed length-zero bar pair. -/
theorem vacuumHomMap_barPair_mapH (v : R.DGFunctor C) {source target : C.Obj}
    (u : (C.Hom target source).V) (hu : (C.Hom target source).d u = 0)
    (hdeg : u ∈ (C.Hom target source).deg 0 0) (T : R.RightModule) (a : R.Obj)
    (m : (T.obj a).V) (hm : (T.obj a).d m = 0)
    (x : ((vacuumHom v source).obj a).V) (hx : ((vacuumHom v source).obj a).d x = 0) :
    (barMap T (vacuumHomMap v u hu hdeg)).mapH
      ((barTensor T (vacuumHom v source)).cls
        ((barPair T (vacuumHom v source) a).f (m ⊗ₜ[k] x))
        (barPair_tmul_closed a hm hx)) =
      (barTensor T (vacuumHom v target)).cls
        ((barPair T (vacuumHom v target) a).f (m ⊗ₜ[k] C.compL target source (v.obj a) x u))
        (barPair_tmul_closed a hm (by
          have hx' : (C.Hom source (v.obj a)).d x = 0 := hx
          change (C.Hom target (v.obj a)).d (C.compL target source (v.obj a) x u) = 0
          rw [C.d_compL, hx', hu, map_zero, LinearMap.zero_apply, map_zero, add_zero])) := by
  rw [GComplex.Hom.mapH_cls]
  exact GComplex.cls_congr _ _ _ (vacuumHomMap_barPair v u hu hdeg T a m x)

/-- Naturality of `vacuumHomComparison` with respect to closed degree-`(0, 0)` morphisms
in the source dg category `B` (X l.6813–6839). -/
theorem vacuumHomComparison_natural (v : R.DGFunctor B) (F : B.DGFunctor C)
    {source target : B.Obj}
    (u : (B.Hom target source).V) (hu : (B.Hom target source).d u = 0)
    (du : u ∈ (B.Hom target source).deg 0 0) :
    (vacuumHomComparison v F target).comp (vacuumHomMap v u hu du) =
      (vacuumHomMap (v.comp F) ((F.map target source).f u)
        ((F.map target source).map_closed hu)
        ((F.map target source).map_mem_deg du)).comp
        (vacuumHomComparison v F source) := by
  refine leftModuleHom_ext fun a => GComplex.Hom.ext (LinearMap.ext fun x => ?_)
  exact F.map_comp target source (v.obj a) u x

/-- Naturality of `vacuumHomComparison` after tensoring with any right `R`-module `T`. -/
theorem barMap_vacuumHomComparison_natural (v : R.DGFunctor B) (F : B.DGFunctor C)
    {source target : B.Obj}
    (u : (B.Hom target source).V) (hu : (B.Hom target source).d u = 0)
    (du : u ∈ (B.Hom target source).deg 0 0) (T : R.RightModule) :
    (barMap T (vacuumHomComparison v F target)).comp (barMap T (vacuumHomMap v u hu du)) =
      (barMap T (vacuumHomMap (v.comp F) ((F.map target source).f u)
        ((F.map target source).map_closed hu)
        ((F.map target source).map_mem_deg du))).comp
        (barMap T (vacuumHomComparison v F source)) := by
  refine GComplex.Hom.ext (LinearMap.ext fun z => ?_)
  change barMapV false T (fun a => ((vacuumHomComparison v F target).app a).f)
      (barMapV false T (fun a => ((vacuumHomMap v u hu du).app a).f) z) =
    barMapV false T
      (fun a => ((vacuumHomMap (v.comp F) ((F.map target source).f u)
        ((F.map target source).map_closed hu)
        ((F.map target source).map_mem_deg du)).app a).f)
      (barMapV false T (fun a => ((vacuumHomComparison v F source).app a).f) z)
  exact (barMapV_comp false false T _ _ z).trans <|
    (barMapV_congr false T (fun a x => F.map_comp target source (v.obj a) u x) z).trans
      (barMapV_comp false false T _ _ z).symm

/-- Functoriality of `vacuumHomComparison` under composition of dg functors `F : A → B` and
`G : B → C`. -/
theorem vacuumHomComparison_comp (v : R.DGFunctor A) (F : A.DGFunctor B) (G : B.DGFunctor C)
    (x : A.Obj) :
    (vacuumHomComparison (v.comp F) G (F.obj x)).comp (vacuumHomComparison v F x) =
      vacuumHomComparison v (F.comp G) x :=
  leftModuleHom_ext fun _ => GComplex.Hom.ext (LinearMap.ext fun _ => rfl)

/-- A quasi-fully-faithful functor `F : B → C` transports tested `CohGE n` in both directions
between `vacuumHom v x` and `vacuumHom (v.comp F) (F.obj x)`. -/
theorem vacuumHomComparison_cohGE_iff (v : R.DGFunctor B) (F : B.DGFunctor C)
    (hF : F.IsQuasiFullyFaithful) (x : B.Obj) (T : R.RightModule) (n : ℤ) :
    (barTensor T (vacuumHom v x)).CohGE n ↔
      (barTensor T (vacuumHom (v.comp F) (F.obj x))).CohGE n :=
  let hqi := vacuumHomComparison_test v F hF x T
  ⟨GComplex.CohGE.of_surjective _ hqi.2, GComplex.CohGE.of_injective _ hqi.1⟩

/-- A quasi-fully-faithful functor `F : B → C` transports tested `CohHLE u` in both directions
between `vacuumHom v x` and `vacuumHom (v.comp F) (F.obj x)`. -/
theorem vacuumHomComparison_cohHLE_iff (v : R.DGFunctor B) (F : B.DGFunctor C)
    (hF : F.IsQuasiFullyFaithful) (x : B.Obj) (T : R.RightModule) (u : ℤ) :
    (barTensor T (vacuumHom v x)).CohHLE u ↔
      (barTensor T (vacuumHom (v.comp F) (F.obj x))).CohHLE u := by
  let hqi := vacuumHomComparison_test v F hF x T
  constructor
  · intro hA h q hh
    refine (Submodule.eq_bot_iff _).mpr fun ξ hξ => ?_
    obtain ⟨η, hη, rfl⟩ := hqi.exists_mem_Hdeg hξ
    rw [hA h q hh, Submodule.mem_bot] at hη
    rw [hη, map_zero]
  · intro hB h q hh
    refine (Submodule.eq_bot_iff _).mpr fun η hη => ?_
    have hξ := (barMap T (vacuumHomComparison v F x)).mapH_mem_Hdeg hη
    rw [hB h q hh, Submodule.mem_bot] at hξ
    exact hqi.1 (hξ.trans (map_zero _).symm)

/-- A quasi-fully-faithful functor transports `HasRelativeBound n` in both directions on
`vacuumHom`. -/
theorem vacuumHomComparison_hasRelativeBound_iff (v : R.DGFunctor B) (F : B.DGFunctor C)
    (hF : F.IsQuasiFullyFaithful) (x : B.Obj) (n : ℤ) :
    (vacuumHom v x).HasRelativeBound n ↔ (vacuumHom (v.comp F) (F.obj x)).HasRelativeBound n :=
  ⟨fun h T hT => (vacuumHomComparison_cohGE_iff v F hF x T n).mp (h T hT),
   fun h T hT => (vacuumHomComparison_cohGE_iff v F hF x T n).mpr (h T hT)⟩

/-- `vacuumHomComparisonAlong` is a quasi-isomorphism after every right test whenever `F` is
quasi-fully-faithful. -/
theorem vacuumHomComparisonAlong_test (v : R.DGFunctor B) (F : B.DGFunctor C)
    (hF : F.IsQuasiFullyFaithful) (x : B.Obj) (w : R.DGFunctor C) (y : C.Obj)
    (hv : v.comp F = w) (hy : F.obj x = y) (T : R.RightModule) :
    (barMap T (vacuumHomComparisonAlong v F x w y hv hy)).QuasiIso := by
  cases hv
  cases hy
  exact vacuumHomComparison_test v F hF x T

/-- `vacuumHomComparisonAlong` transports `CohGE n` in both directions after any right test. -/
theorem vacuumHomComparisonAlong_cohGE_iff (v : R.DGFunctor B) (F : B.DGFunctor C)
    (hF : F.IsQuasiFullyFaithful) (x : B.Obj) (w : R.DGFunctor C) (y : C.Obj)
    (hv : v.comp F = w) (hy : F.obj x = y) (T : R.RightModule) (n : ℤ) :
    (barTensor T (vacuumHom v x)).CohGE n ↔ (barTensor T (vacuumHom w y)).CohGE n := by
  cases hv
  cases hy
  exact vacuumHomComparison_cohGE_iff v F hF x T n

/-- `vacuumHomComparisonAlong` transports `CohHLE u` in both directions after any right test. -/
theorem vacuumHomComparisonAlong_cohHLE_iff (v : R.DGFunctor B) (F : B.DGFunctor C)
    (hF : F.IsQuasiFullyFaithful) (x : B.Obj) (w : R.DGFunctor C) (y : C.Obj)
    (hv : v.comp F = w) (hy : F.obj x = y) (T : R.RightModule) (u : ℤ) :
    (barTensor T (vacuumHom v x)).CohHLE u ↔ (barTensor T (vacuumHom w y)).CohHLE u := by
  cases hv
  cases hy
  exact vacuumHomComparison_cohHLE_iff v F hF x T u

/-- A chain retract of `vacuumHom` complexes descends both `CohGE n` and `CohHLE u` to the
retract summand after every right test. -/
theorem vacuumHom_retract_bounds (v : R.DGFunctor C) {parallel simple : C.Obj}
    (incl : (C.Hom simple parallel).V) (proj : (C.Hom parallel simple).V)
    (hi : (C.Hom simple parallel).d incl = 0) (hp : (C.Hom parallel simple).d proj = 0)
    (di : incl ∈ (C.Hom simple parallel).deg 0 0) (dp : proj ∈ (C.Hom parallel simple).deg 0 0)
    (split : C.compL simple parallel simple proj incl = C.id simple) (N : R.RightModule) :
    (∀ n : ℤ, (barTensor N (vacuumHom v parallel)).CohGE n →
      (barTensor N (vacuumHom v simple)).CohGE n) ∧
    (∀ u : ℤ, (barTensor N (vacuumHom v parallel)).CohHLE u →
      (barTensor N (vacuumHom v simple)).CohHLE u) := by
  have hret := vacuumHom_tested_retract v incl proj hi hp di dp split N
  let p := barMap N (vacuumHomMap v incl hi di)
  let i := barMap N (vacuumHomMap v proj hp dp)
  have hleft : ∀ ξ, p.mapH (i.mapH ξ) = ξ := fun ξ =>
    (GComplex.Hom.mapH_comp p i ξ).symm.trans
      ((congrArg (fun f => f.mapH ξ) hret).trans (GComplex.Hom.mapH_id _ ξ))
  refine ⟨fun n hpar => ?_, fun u hpar => ?_⟩
  · refine GComplex.cohGE_iff.mpr fun h q hlt => (Submodule.eq_bot_iff _).mpr fun ξ hξ => ?_
    have hz : i.mapH ξ = 0 := (Submodule.eq_bot_iff _).mp
      (GComplex.cohGE_iff.mp hpar h q hlt) (i.mapH ξ) (i.mapH_mem_Hdeg hξ)
    exact (hleft ξ).symm.trans (hz ▸ map_zero _)
  · intro h q hh
    refine (Submodule.eq_bot_iff _).mpr fun ξ hξ => ?_
    have hz : i.mapH ξ = 0 := (Submodule.eq_bot_iff _).mp (hpar h q hh) (i.mapH ξ)
      (i.mapH_mem_Hdeg hξ)
    exact (hleft ξ).symm.trans (hz ▸ map_zero _)

/-- A simple summand of a `PageTestGeometry.Label` retracts on the chain level from the
placed parallel power test after every right module test (bridging `Geometry.Label` directly
with `MarkedCollar.vacuumHom_tested_retract`). -/
theorem PageTestGeometry.Label.tested_retract {pt : R.Obj} (G : PageTestGeometry R pt)
    (l : G.Label) (N : R.RightModule) :
    (barMap N (vacuumHomMap G.vacuum l.incl l.incl_closed l.incl_deg)).comp
      (barMap N (vacuumHomMap G.vacuum l.proj l.proj_closed l.proj_deg)) =
      GComplex.Hom.id (barTensor N (G.test l)) :=
  vacuumHom_tested_retract G.vacuum l.incl l.proj l.incl_closed l.proj_closed
    l.incl_deg l.proj_deg l.split N

/-- Any tested `CohGE n` bound on the placed parallel power of a `PageTestGeometry.Label`
descends to the simple page test `G.test l`. -/
theorem PageTestGeometry.Label.cohGE_of_parallel {pt : R.Obj} (G : PageTestGeometry R pt)
    (l : G.Label) (N : R.RightModule) (n : ℤ)
    (h : (barTensor N (vacuumHom G.vacuum (G.read l.link l.lift))).CohGE n) :
    (barTensor N (G.test l)).CohGE n :=
  (vacuumHom_retract_bounds G.vacuum l.incl l.proj l.incl_closed l.proj_closed
    l.incl_deg l.proj_deg l.split N).1 n h

/-- Any tested `CohHLE u` bound on the placed parallel power of a `PageTestGeometry.Label`
descends to the simple page test `G.test l`. -/
theorem PageTestGeometry.Label.cohHLE_of_parallel {pt : R.Obj} (G : PageTestGeometry R pt)
    (l : G.Label) (N : R.RightModule) (u : ℤ)
    (h : (barTensor N (vacuumHom G.vacuum (G.read l.link l.lift))).CohHLE u) :
    (barTensor N (G.test l)).CohHLE u :=
  (vacuumHom_retract_bounds G.vacuum l.incl l.proj l.incl_closed l.proj_closed
    l.incl_deg l.proj_deg l.split N).2 u h

/-- Any relative bound on the placed parallel power of a `PageTestGeometry.Label` descends to
the simple page test `G.test l`. -/
theorem PageTestGeometry.Label.hasRelativeBound_of_parallel {pt : R.Obj}
    (G : PageTestGeometry R pt) (l : G.Label) (n : ℤ)
    (h : (vacuumHom G.vacuum (G.read l.link l.lift)).HasRelativeBound n) :
    (G.test l).HasRelativeBound n :=
  fun N hN => PageTestGeometry.Label.cohGE_of_parallel G l N n (h N hN)

end MarkedHomCalculus

/-! ### 1.3 `PageAnnuli`, `MarkedPageCollar`, and Simple Label Bound Transfer -/

section MarkedCollarBridge

variable {k : Type} [Field k] {R C : DGCat k} {Exterior : Type} [TopologicalSpace Exterior]
  {T : ThomModel} {pt : R.Obj} {vacuum : R.DGFunctor C}
  {read : (s : SurfaceData Exterior) → FramedLift T s → C.Obj}

/-- The empty surface with its canonical trivial Thom lift always has empty strips across any
`PageAnnuli` decomposition. -/
theorem PageAnnuli.hasEmptyStrips_empty (A : PageAnnuli Exterior) :
    A.HasEmptyStrips (.empty Exterior) (FramedLift.empty T rfl) := fun _ =>
  ⟨rfl, rfl⟩

/-- No point of the exterior lies in both displaced banks of a `PageAnnuli`. -/
theorem PageAnnuli.not_mem_both_banks (A : PageAnnuli Exterior) {x : Exterior}
    (h0 : x ∈ A.bank 0) (h1 : x ∈ A.bank 1) : False :=
  Set.disjoint_left.mp A.bank_disjoint h0 h1

/-- Distinct joining strips of a `PageAnnuli` have disjoint images. -/
theorem PageAnnuli.strip_disjoint_apply (A : PageAnnuli Exterior) {j j' : Fin 3} (hne : j ≠ j')
    {p q : (Circle × unitInterval) × unitInterval} :
    A.strip j p ≠ A.strip j' q := fun heq =>
  Set.disjoint_left.mp (A.strip_disjoint hne) ⟨p, rfl⟩ ⟨q, heq.symm⟩

/-- `MarkedPageCollar.compareParallel` transports `CohGE n` in both directions between the
localized collar coend `H.parallelTest s lift` and the full exterior `vacuumHom`. -/
theorem MarkedPageCollar.compareParallel_cohGE_iff (H : MarkedPageCollar pt vacuum read)
    (s : SurfaceData Exterior) (lift : FramedLift T s) (empty : H.annuli.HasEmptyStrips s lift)
    (N : R.RightModule) (n : ℤ) :
    (barTensor N (H.parallelTest s lift)).CohGE n ↔
      (barTensor N (vacuumHom vacuum (read s lift))).CohGE n :=
  vacuumHomComparisonAlong_cohGE_iff H.vacuum H.sew H.sew_ff
    (H.localize.obj (H.bankPair s lift)) vacuum (read s lift)
    H.sew_vacuum (H.sew_link s lift empty) N n

/-- `MarkedPageCollar.compareParallel` transports `CohHLE u` in both directions between the
localized collar coend `H.parallelTest s lift` and the full exterior `vacuumHom`. -/
theorem MarkedPageCollar.compareParallel_cohHLE_iff (H : MarkedPageCollar pt vacuum read)
    (s : SurfaceData Exterior) (lift : FramedLift T s) (empty : H.annuli.HasEmptyStrips s lift)
    (N : R.RightModule) (u : ℤ) :
    (barTensor N (H.parallelTest s lift)).CohHLE u ↔
      (barTensor N (vacuumHom vacuum (read s lift))).CohHLE u :=
  vacuumHomComparisonAlong_cohHLE_iff H.vacuum H.sew H.sew_ff
    (H.localize.obj (H.bankPair s lift)) vacuum (read s lift)
    H.sew_vacuum (H.sew_link s lift empty) N u

/-- `MarkedPageCollar.compareParallel` transports `HasRelativeBound n` in both directions. -/
theorem MarkedPageCollar.compareParallel_hasRelativeBound_iff (H : MarkedPageCollar pt vacuum read)
    (s : SurfaceData Exterior) (lift : FramedLift T s) (empty : H.annuli.HasEmptyStrips s lift)
    (n : ℤ) :
    (H.parallelTest s lift).HasRelativeBound n ↔
      (vacuumHom vacuum (read s lift)).HasRelativeBound n :=
  ⟨fun h N hN => (MarkedPageCollar.compareParallel_cohGE_iff H s lift empty N n).mp (h N hN),
   fun h N hN => (MarkedPageCollar.compareParallel_cohGE_iff H s lift empty N n).mpr (h N hN)⟩

/-- The marked collar test also passes upper homological bounds `CohHLE u` to any simple
summand retract over the same localized vacuum action. -/
theorem MarkedPageCollar.simple_cohHLE (H : MarkedPageCollar pt vacuum read)
    (s : SurfaceData Exterior) (lift : FramedLift T s) (empty : H.annuli.HasEmptyStrips s lift)
    {simple : C.Obj}
    (incl : (C.Hom simple (read s lift)).V) (proj : (C.Hom (read s lift) simple).V)
    (hi : (C.Hom simple (read s lift)).d incl = 0) (hp : (C.Hom (read s lift) simple).d proj = 0)
    (di : incl ∈ (C.Hom simple (read s lift)).deg 0 0)
    (dp : proj ∈ (C.Hom (read s lift) simple).deg 0 0)
    (split : C.compL simple (read s lift) simple proj incl = C.id simple)
    (N : R.RightModule) (u : ℤ) (bound : (barTensor N (H.parallelTest s lift)).CohHLE u) :
    (barTensor N (vacuumHom vacuum simple)).CohHLE u :=
  (vacuumHom_retract_bounds vacuum incl proj hi hp di dp split N).2 u
    ((MarkedPageCollar.compareParallel_cohHLE_iff H s lift empty N u).mp bound)

/-- The marked collar test passes `HasRelativeBound n` to any simple summand retract. -/
theorem MarkedPageCollar.simple_hasRelativeBound (H : MarkedPageCollar pt vacuum read)
    (s : SurfaceData Exterior) (lift : FramedLift T s) (empty : H.annuli.HasEmptyStrips s lift)
    {simple : C.Obj}
    (incl : (C.Hom simple (read s lift)).V) (proj : (C.Hom (read s lift) simple).V)
    (hi : (C.Hom simple (read s lift)).d incl = 0) (hp : (C.Hom (read s lift) simple).d proj = 0)
    (di : incl ∈ (C.Hom simple (read s lift)).deg 0 0)
    (dp : proj ∈ (C.Hom (read s lift) simple).deg 0 0)
    (split : C.compL simple (read s lift) simple proj incl = C.id simple)
    (n : ℤ) (bound : (H.parallelTest s lift).HasRelativeBound n) :
    (vacuumHom vacuum simple).HasRelativeBound n :=
  fun N hN => H.simple_cohGE s lift empty incl proj hi hp di dp split N n (bound N hN)

/-- **Cross-Leaf Bridge (`Geometry` + `MarkedCollar` + `MarkedCollarTest` + `HoopCap`)**:
given a `PageTestGeometry R pt` and a `MarkedPageCollar` for `(G.vacuum, G.read)`, any label
`l : G.Label` whose lifted link has empty joining strips inherits a bidegree-preserving
cohomology section, `CohGE n`, `CohHLE u`, and `HasRelativeBound n` directly from the collar
coend `H.parallelTest l.link l.lift`. -/
theorem MarkedPageCollar.label_transfer {G : PageTestGeometry R pt}
    (H : MarkedPageCollar pt G.vacuum G.read) (l : G.Label)
    (empty : H.annuli.HasEmptyStrips l.link l.lift) :
    (∀ N : R.RightModule,
      let sewn := barMap N (H.compareParallel l.link l.lift empty)
      let projection := barMap N (vacuumHomMap G.vacuum l.incl l.incl_closed l.incl_deg)
      ∃ sectionMap : (barTensor N (G.test l)).H →ₗ[k]
          (barTensor N (H.parallelTest l.link l.lift)).H,
        Function.RightInverse sectionMap (projection.comp sewn).mapH ∧
        Function.Injective sectionMap ∧
        ∀ h q ξ, ξ ∈ (barTensor N (G.test l)).Hdeg h q →
          sectionMap ξ ∈ (barTensor N (H.parallelTest l.link l.lift)).Hdeg h q) ∧
    (∀ (N : R.RightModule) (n : ℤ),
      (barTensor N (H.parallelTest l.link l.lift)).CohGE n → (barTensor N (G.test l)).CohGE n) ∧
    (∀ (N : R.RightModule) (u : ℤ),
      (barTensor N (H.parallelTest l.link l.lift)).CohHLE u → (barTensor N (G.test l)).CohHLE u) ∧
    (∀ n : ℤ,
      (H.parallelTest l.link l.lift).HasRelativeBound n → (G.test l).HasRelativeBound n) := by
  refine ⟨fun N => ?_,
    fun N n h => H.simple_cohGE l.link l.lift empty l.incl l.proj l.incl_closed l.proj_closed
      l.incl_deg l.proj_deg l.split N n h,
    fun N u h => MarkedPageCollar.simple_cohHLE H l.link l.lift empty l.incl l.proj l.incl_closed
      l.proj_closed l.incl_deg l.proj_deg l.split N u h,
    fun n h => MarkedPageCollar.simple_hasRelativeBound H l.link l.lift empty l.incl l.proj
      l.incl_closed l.proj_closed l.incl_deg l.proj_deg l.split n h⟩
  obtain ⟨sectionMap, hright, hdeg⟩ := H.compareParallel_simple_retract l.link l.lift empty
    l.incl l.proj l.incl_closed l.proj_closed l.incl_deg l.proj_deg l.split N
  exact ⟨sectionMap, hright, hright.injective, hdeg⟩

/-- **Section 1 Bundled Package (`MarkedCollarGeometryPackage`)**:
unifies `PageTestGeometry`, `MarkedPageCollar`, empty-strip certificates for every simple page
label, and the full collar-to-simple retraction and bound transfer suite. -/
structure MarkedCollarGeometryPackage {R : DGCat k} {pt : R.Obj}
    (G : PageTestGeometry R pt) where
  /-- The three-annulus marked page collar realizing `G.vacuum` and `G.read`. -/
  collar : MarkedPageCollar pt G.vacuum G.read
  /-- Every simple page label has empty joining strips across the three annuli. -/
  label_empty : ∀ l : G.Label, collar.annuli.HasEmptyStrips l.link l.lift

namespace MarkedCollarGeometryPackage

variable {G : PageTestGeometry R pt} (pkg : MarkedCollarGeometryPackage G)

/-- Every label's `test` retracts on cohomology from its collar `parallelTest`. -/
theorem label_section (l : G.Label) (N : R.RightModule) :
    let sewn := barMap N (pkg.collar.compareParallel l.link l.lift (pkg.label_empty l))
    let projection := barMap N (vacuumHomMap G.vacuum l.incl l.incl_closed l.incl_deg)
    ∃ sectionMap : (barTensor N (G.test l)).H →ₗ[k]
        (barTensor N (pkg.collar.parallelTest l.link l.lift)).H,
      Function.RightInverse sectionMap (projection.comp sewn).mapH ∧
      Function.Injective sectionMap ∧
      ∀ h q ξ, ξ ∈ (barTensor N (G.test l)).Hdeg h q →
        sectionMap ξ ∈ (barTensor N (pkg.collar.parallelTest l.link l.lift)).Hdeg h q :=
  (MarkedPageCollar.label_transfer pkg.collar l (pkg.label_empty l)).1 N

/-- Relative bounds on the three-annulus collar tests imply relative bounds on all simple labels. -/
theorem all_labels_hasRelativeBound (n : ℤ)
    (h : ∀ l : G.Label, (pkg.collar.parallelTest l.link l.lift).HasRelativeBound n) :
    ∀ l : G.Label, (G.test l).HasRelativeBound n :=
  fun l => (MarkedPageCollar.label_transfer pkg.collar l (pkg.label_empty l)).2.2.2 n (h l)

/-- Any `CellResolution` by `G.test` inherits relative bound zero once every collar parallel test
has relative bound zero. -/
theorem cellResolution_hasRelativeBound_of_collar {V : R.LeftModule}
    (res : CellResolution G.test V)
    (h : ∀ l : G.Label, (pkg.collar.parallelTest l.link l.lift).HasRelativeBound 0) :
    V.HasRelativeBound 0 :=
  res.hasRelativeBound (pkg.all_labels_hasRelativeBound 0 h)

end MarkedCollarGeometryPackage

end MarkedCollarBridge

end MarkedCollarGeometry

/-! ## Section 2: Reflected Hoop Cap Action, Internal Node Reading & Tested Saddle Squares -/

section ReflectedHoopReading

/-! ### 2.1 Functoriality and Adjunction Mate Calculus of `hoopCapMap` -/

section HoopCapCalculus

variable {k : Type} [Field k] {D P Q : DGCat k}

/-- `hoopCapMap` sends the identity morphism of `Q` to the identity chain map on the cap coend. -/
theorem hoopCapMap_id (i : D.DGFunctor P) (j : D.DGFunctor Q) (x : P.Obj) (y : Q.Obj) :
    hoopCapMap i j x (Q.id y) (Q.id_closed y) (Q.id_deg y) =
      GComplex.Hom.id ((capBank i).tensorObj (.ofFunctor j) x y) := by
  refine GComplex.Hom.ext (LinearMap.ext fun z => ?_)
  exact (capBank i).barActL_id (.ofFunctor j) x y z

/-- `hoopCapMap` is covariantly functorial in closed degree-`(0, 0)` morphisms of `Q`. -/
theorem hoopCapMap_comp (i : D.DGFunctor P) (j : D.DGFunctor Q) (x : P.Obj)
    {y₀ y₁ y₂ : Q.Obj}
    (s₁ : (Q.Hom y₀ y₁).V) (hs₁ : (Q.Hom y₀ y₁).d s₁ = 0) (ds₁ : s₁ ∈ (Q.Hom y₀ y₁).deg 0 0)
    (s₂ : (Q.Hom y₁ y₂).V) (hs₂ : (Q.Hom y₁ y₂).d s₂ = 0) (ds₂ : s₂ ∈ (Q.Hom y₁ y₂).deg 0 0) :
    hoopCapMap i j x (Q.compL y₀ y₁ y₂ s₂ s₁)
      (by rw [Q.d_compL, hs₂, hs₁, map_zero, LinearMap.zero_apply, map_zero, add_zero])
      (Q.compL_mem y₀ y₁ y₂ ds₂ ds₁ (zero_add 0) (zero_add 0)) =
      (hoopCapMap i j x s₂ hs₂ ds₂).comp (hoopCapMap i j x s₁ hs₁ ds₁) := by
  refine GComplex.Hom.ext (LinearMap.ext fun z => ?_)
  exact ((capBank i).barActL_assoc (.ofFunctor j) x y₀ y₁ y₂ s₁ s₂ z).symm

/-- Cohomology reading of `hoopCapMap` on a closed length-zero cap pair. -/
theorem hoopCapMap_mapH_pair (i : D.DGFunctor P) (j : D.DGFunctor Q) (x : P.Obj)
    {y' y : Q.Obj} (s : (Q.Hom y' y).V) (hs : (Q.Hom y' y).d s = 0)
    (ds : s ∈ (Q.Hom y' y).deg 0 0) (z : D.Obj)
    (g : (Q.Hom (j.obj z) y').V) (hg : (Q.Hom (j.obj z) y').d g = 0)
    (f : (P.Hom x (i.obj z)).V) (hf : (P.Hom x (i.obj z)).d f = 0) :
    (hoopCapMap i j x s hs ds).mapH
      (((capBank i).tensorObj (.ofFunctor j) x y').cls
        ((barPair ((Bimodule.ofFunctor j).right y') ((capBank i).left x) z).f (g ⊗ₜ[k] f))
        (barPair_tmul_closed z hg hf)) =
      ((capBank i).tensorObj (.ofFunctor j) x y).cls
        ((barPair ((Bimodule.ofFunctor j).right y) ((capBank i).left x) z).f
          (Q.compL (j.obj z) y' y s g ⊗ₜ[k] f))
        (barPair_tmul_closed z (by
          change (Q.Hom (j.obj z) y).d (Q.compL (j.obj z) y' y s g) = 0
          rw [Q.d_compL, hs, hg, map_zero, LinearMap.zero_apply, map_zero, add_zero]) hf) := by
  rw [GComplex.Hom.mapH_cls]
  exact GComplex.cls_congr _ _ _ (hoopCapMap_pair i j x s hs ds z g f)

/-- Postcomposition with `i(r(s))` on `P.Hom x (i (r y'))` as a chain map of `GComplex`es. -/
def adjPostcompMap (i : D.DGFunctor P) (r : Q.DGFunctor D) (x : P.Obj)
    {y' y : Q.Obj} (s : (Q.Hom y' y).V) (hs : (Q.Hom y' y).d s = 0)
    (ds : s ∈ (Q.Hom y' y).deg 0 0) :
    GComplex.Hom (P.Hom x (i.obj (r.obj y'))) (P.Hom x (i.obj (r.obj y))) where
  f := P.compL x (i.obj (r.obj y')) (i.obj (r.obj y))
    ((i.map (r.obj y') (r.obj y)).f ((r.map y' y).f s))
  comm := LinearMap.ext fun z => by
    have hcl : (P.Hom (i.obj (r.obj y')) (i.obj (r.obj y))).d
        ((i.map (r.obj y') (r.obj y)).f ((r.map y' y).f s)) = 0 :=
      (i.map _ _).map_closed ((r.map _ _).map_closed hs)
    have hdeg : (i.map (r.obj y') (r.obj y)).f ((r.map y' y).f s) ∈
        (P.Hom (i.obj (r.obj y')) (i.obj (r.obj y))).deg 0 0 :=
      (i.map _ _).map_mem_deg ((r.map _ _).map_mem_deg ds)
    have hsgn : (P.Hom (i.obj (r.obj y')) (i.obj (r.obj y))).sgn
        ((i.map (r.obj y') (r.obj y)).f ((r.map y' y).f s)) =
        (i.map (r.obj y') (r.obj y)).f ((r.map y' y).f s) := by
      simpa only [Int.negOnePow_zero, Units.val_one, one_smul] using
        (P.Hom _ _).sgn_deg 0 0 _ hdeg
    dsimp only [LinearMap.comp_apply]
    exact ((P.d_compL x (i.obj (r.obj y')) (i.obj (r.obj y))
      ((i.map (r.obj y') (r.obj y)).f ((r.map y' y).f s)) z).trans (by
        rw [hcl, map_zero, LinearMap.zero_apply, zero_add, hsgn])).symm
  deg_le h q _ hz := P.compL_mem x _ _
    ((i.map _ _).map_mem_deg ((r.map _ _).map_mem_deg ds)) hz (zero_add h) (zero_add q)

/-- The cap-coend comparison intertwines `hoopCapMap` with `adjPostcompMap` as a commutative
square of `GComplex.Hom`s. -/
theorem hoopCapMap_mate_hom (i : D.DGFunctor P) {j : D.DGFunctor Q}
    {r : Q.DGFunctor D} (adj : NormalizedAdjunction j r) (x : P.Obj)
    {y' y : Q.Obj} (s : (Q.Hom y' y).V) (hs : (Q.Hom y' y).d s = 0)
    (ds : s ∈ (Q.Hom y' y).deg 0 0) :
    ((capCoendComparison i adj).app x y).comp (hoopCapMap i j x s hs ds) =
      (adjPostcompMap i r x s hs ds).comp ((capCoendComparison i adj).app x y') :=
  GComplex.Hom.ext (LinearMap.ext fun z => hoopCapMap_mate i adj x s hs ds z)

/-- On cohomology, `capCoendComparison` gives a quasi-isomorphic comparison between the cones of
`hoopCapMap` and `adjPostcompMap` (X l.6822–6831). -/
theorem hoopCapMap_cone_quasiIso (i : D.DGFunctor P) {j : D.DGFunctor Q}
    {r : Q.DGFunctor D} (adj : NormalizedAdjunction j r) (x : P.Obj)
    {y' y : Q.Obj} (s : (Q.Hom y' y).V) (hs : (Q.Hom y' y).d s = 0)
    (ds : s ∈ (Q.Hom y' y).deg 0 0) :
    (GComplex.coneComparison (hoopCapMap i j x s hs ds) (adjPostcompMap i r x s hs ds)
      ((capCoendComparison i adj).app x y') ((capCoendComparison i adj).app x y)
      (hoopCapMap_mate i adj x s hs ds)).QuasiIso :=
  GComplex.coneComparison_quasiIso _ _ _ _ (hoopCapMap_mate i adj x s hs ds)
    (capCoendComparison_quasiIso i adj x y') (capCoendComparison_quasiIso i adj x y)

/-- `hoopCapMap` is a quasi-isomorphism if and only if postcomposition by `i(r(s))` is a
quasi-isomorphism on `P.Hom x (i (r -))`. -/
theorem hoopCapMap_quasiIso_iff (i : D.DGFunctor P) {j : D.DGFunctor Q}
    {r : Q.DGFunctor D} (adj : NormalizedAdjunction j r) (x : P.Obj)
    {y' y : Q.Obj} (s : (Q.Hom y' y).V) (hs : (Q.Hom y' y).d s = 0)
    (ds : s ∈ (Q.Hom y' y).deg 0 0) :
    (hoopCapMap i j x s hs ds).QuasiIso ↔ (adjPostcompMap i r x s hs ds).QuasiIso := by
  have hsq : ((capCoendComparison i adj).app x y).mapH ∘ (hoopCapMap i j x s hs ds).mapH =
      (adjPostcompMap i r x s hs ds).mapH ∘ ((capCoendComparison i adj).app x y').mapH := by
    funext ξ
    calc
      ((capCoendComparison i adj).app x y).mapH ((hoopCapMap i j x s hs ds).mapH ξ)
          = (((capCoendComparison i adj).app x y).comp (hoopCapMap i j x s hs ds)).mapH ξ :=
        (GComplex.Hom.mapH_comp _ _ ξ).symm
      _ = ((adjPostcompMap i r x s hs ds).comp ((capCoendComparison i adj).app x y')).mapH ξ :=
        congrArg (fun φ => φ.mapH ξ) (hoopCapMap_mate_hom i adj x s hs ds)
      _ = (adjPostcompMap i r x s hs ds).mapH (((capCoendComparison i adj).app x y').mapH ξ) :=
        GComplex.Hom.mapH_comp _ _ ξ
  have h1 := capCoendComparison_quasiIso i adj x y'
  have h2 := capCoendComparison_quasiIso i adj x y
  constructor
  · intro hcap
    have hcomp : Function.Bijective
        ((adjPostcompMap i r x s hs ds).mapH ∘ ((capCoendComparison i adj).app x y').mapH) := by
      rw [← hsq]
      exact h2.comp hcap
    exact (Function.Bijective.of_comp_iff _ h1).mp hcomp
  · intro hadj
    have hcomp : Function.Bijective
        (((capCoendComparison i adj).app x y).mapH ∘ (hoopCapMap i j x s hs ds).mapH) := by
      rw [hsq]
      exact hadj.comp h1
    exact (Function.Bijective.of_comp_iff' h2 _).mp hcomp

/-- The cone of `hoopCapMap` has `CohGE n` if and only if the cone of `adjPostcompMap` has
`CohGE n`. -/
theorem hoopCapMap_cone_cohGE_iff (i : D.DGFunctor P) {j : D.DGFunctor Q}
    {r : Q.DGFunctor D} (adj : NormalizedAdjunction j r) (x : P.Obj)
    {y' y : Q.Obj} (s : (Q.Hom y' y).V) (hs : (Q.Hom y' y).d s = 0)
    (ds : s ∈ (Q.Hom y' y).deg 0 0) (n : ℤ) :
    (GComplex.cone (hoopCapMap i j x s hs ds)).CohGE n ↔
      (GComplex.cone (adjPostcompMap i r x s hs ds)).CohGE n :=
  let hqi := hoopCapMap_cone_quasiIso i adj x s hs ds
  ⟨GComplex.CohGE.of_surjective _ hqi.2, GComplex.CohGE.of_injective _ hqi.1⟩

end HoopCapCalculus

/-! ### 2.2 Internal Node Excision Reading, Active Bank Functor & `hoopSaddleMap` -/

section HoopNodeCalculus

variable {k : Type} [Field k] {X : ClosedSmooth4} {cut : Cut X}
  {o : X.Orientation} {T : ThomModel} {S : cut.Seam}
  {C : S.ProductCollar} {B : MarkedBanks k T C} {F : FaceTheory k o cut T}

/-- Cohomology reading of `hoopNodeMap` on a closed pure tensor `(m ⊗ₜ l)` at bar length zero. -/
theorem hoopNodeMap_mapH_pair (r : B.Reading F) {s t : F.Link} {p q : B.bands.Conf}
    {a : S.PieceTangle .neg (B.profile p)} {b : S.PieceTangle .pos (B.profile p)}
    {a' : S.PieceTangle .neg (B.profile q)} {b' : S.PieceTangle .pos (B.profile q)}
    (hs : C.Reading s (B.profile p) a b) (ht : C.Reading t (B.profile q) a' b')
    (band : C.BandTangle (B.profile p) (B.profile q))
    (m : ((B.negative.homModule (B.negObj p a) (B.negObj q a')).obj (B.bandObj p q band)).V)
    (hm : ((B.negative.homModule (B.negObj p a) (B.negObj q a')).obj (B.bandObj p q band)).d m = 0)
    (l : ((B.positive.homModule (B.posObj p b) (B.posObj q b')).obj (B.bandObj p q band)).V)
    (hl : ((B.positive.homModule (B.posObj p b) (B.posObj q b')).obj
      (B.bandObj p q band)).d l = 0) :
    let x : (B.bands.relTensor B.negative B.positive).Obj := ⟨p, B.negObj p a, B.posObj p b⟩
    let y : (B.bands.relTensor B.negative B.positive).Obj := ⟨q, B.negObj q a', B.posObj q b'⟩
    (hoopNodeMap r hs ht band).mapH
      (GComplex.cls _ (m ⊗ₜ[k] l)
        (by
          rw [GComplex.tensor_d_tmul, hm, hl, TensorProduct.zero_tmul, TensorProduct.tmul_zero,
            add_zero])) =
      (F.C.Hom (F.obj s) (F.obj t)).cls
        ((F.C.castHom (r.atEnds s p a b hs) (r.atEnds t q a' b' ht)).f
          (r.place x y 0 (B.bandObj p q band) m l))
        (by
          rw [← hoopNodeMap_pair r hs ht band m l]
          exact (hoopNodeMap r hs ht band).map_closed
            (by
              rw [GComplex.tensor_d_tmul, hm, hl, TensorProduct.zero_tmul,
                TensorProduct.tmul_zero, add_zero])) := by
  rw [GComplex.Hom.mapH_cls]
  exact GComplex.cls_congr _ _ _ (hoopNodeMap_pair r hs ht band m l)

/-- Under marked sewing reductions, `r.excision reduce` agrees on every pure tensor with the
length-zero `r.place` reading of `hoopNodeMap`. -/
theorem hoopNodeMap_excision_pair (r : B.Reading F) (reduce : ∀ x y, r.Reduction x y)
    {s t : F.Link} {p q : B.bands.Conf}
    {a : S.PieceTangle .neg (B.profile p)} {b : S.PieceTangle .pos (B.profile p)}
    {a' : S.PieceTangle .neg (B.profile q)} {b' : S.PieceTangle .pos (B.profile q)}
    (hs : C.Reading s (B.profile p) a b) (ht : C.Reading t (B.profile q) a' b')
    (band : C.BandTangle (B.profile p) (B.profile q))
    (m : ((B.negative.homModule (B.negObj p a) (B.negObj q a')).obj (B.bandObj p q band)).V)
    (l : ((B.positive.homModule (B.posObj p b) (B.posObj q b')).obj (B.bandObj p q band)).V) :
    let x : (B.bands.relTensor B.negative B.positive).Obj := ⟨p, B.negObj p a, B.posObj p b⟩
    let y : (B.bands.relTensor B.negative B.positive).Obj := ⟨q, B.negObj q a', B.posObj q b'⟩
    ((r.excision reduce).insertAtEnds hs ht band).f (m ⊗ₜ[k] l) =
      (F.C.castHom (r.atEnds _ _ _ _ hs) (r.atEnds _ _ _ _ ht)).f
        (r.place x y 0 (B.bandObj p q band) m l) := by
  rw [← hoopNodeMap_eq_excision r reduce hs ht band]
  exact hoopNodeMap_pair r hs ht band m l

variable {R E : DGCat k} {Exterior : Type} [TopologicalSpace Exterior]
  {pt : R.Obj} {vacuum : R.DGFunctor E}
  {read : (s : SurfaceData Exterior) → FramedLift T s → E.Obj}

/-- On objects, `MarkedPageCollar.activeBank x` places `u` alongside the fixed passive bank `x`. -/
theorem MarkedPageCollar.activeBank_obj (H : MarkedPageCollar pt vacuum read)
    (x : (H.left.Cat PUnit.unit).Obj) (u : (H.right.Cat PUnit.unit).Obj) :
    (H.activeBank x).obj u = H.localize.obj ⟨PUnit.unit, u, x⟩ := rfl

/-- `MarkedPageCollar.activeBank x` preserves identity morphisms. -/
theorem MarkedPageCollar.activeBank_map_id (H : MarkedPageCollar pt vacuum read)
    (x : (H.left.Cat PUnit.unit).Obj) (u : (H.right.Cat PUnit.unit).Obj) :
    ((H.activeBank x).map u u).f ((H.right.Cat PUnit.unit).id u) =
      H.Local.id ((H.activeBank x).obj u) :=
  (H.activeBank x).map_id u

/-- `MarkedPageCollar.activeBank x` preserves morphism composition. -/
theorem MarkedPageCollar.activeBank_map_comp (H : MarkedPageCollar pt vacuum read)
    (x : (H.left.Cat PUnit.unit).Obj) {u v w : (H.right.Cat PUnit.unit).Obj}
    (g : ((H.right.Cat PUnit.unit).Hom v w).V) (f : ((H.right.Cat PUnit.unit).Hom u v).V) :
    ((H.activeBank x).map u w).f ((H.right.Cat PUnit.unit).compL u v w g f) =
      H.Local.compL ((H.activeBank x).obj u) ((H.activeBank x).obj v) ((H.activeBank x).obj w)
        (((H.activeBank x).map v w).f g) (((H.activeBank x).map u v).f f) :=
  (H.activeBank x).map_comp u v w f g

/-- Explicit evaluation of `MarkedPageCollar.hoopSaddleMap` on any disk chain `z : U.V`,
factoring through `hoopNodeMap`, `bankPlacement`, and the outer three-annulus `bankSewing`. -/
theorem MarkedPageCollar.hoopSaddleMap_apply (H : MarkedPageCollar pt vacuum read)
    {U : GComplex k} {u v : (H.right.Cat PUnit.unit).Obj}
    (x : (H.left.Cat PUnit.unit).Obj)
    {s t : F.Link} {p q : B.bands.Conf}
    {a : S.PieceTangle .neg (B.profile p)} {b : S.PieceTangle .pos (B.profile p)}
    {a' : S.PieceTangle .neg (B.profile q)} {b' : S.PieceTangle .pos (B.profile q)}
    (r : B.Reading F)
    (hs : C.Reading s (B.profile p) a b) (ht : C.Reading t (B.profile q) a' b')
    (band : C.BandTangle (B.profile p) (B.profile q))
    (diskPlacement : GComplex.Hom U
      (((B.negative.homModule (B.negObj p a) (B.negObj q a')).obj (B.bandObj p q band)).tensor
        ((B.positive.homModule (B.posObj p b) (B.posObj q b')).obj (B.bandObj p q band))))
    (bankPlacement : GComplex.Hom (F.C.Hom (F.obj s) (F.obj t))
      ((H.right.Cat PUnit.unit).Hom u v)) (z : U.V) :
    (H.hoopSaddleMap x r hs ht band diskPlacement bankPlacement).f z =
      (H.localize.map ⟨PUnit.unit, u, x⟩ ⟨PUnit.unit, v, x⟩).f
        (((pageBands H.band).bankSewing H.right H.left PUnit.unit).onTensor
          (bankPlacement.f ((hoopNodeMap r hs ht band).f (diskPlacement.f z)))
          ((H.left.Cat PUnit.unit).id x)) := rfl

/-- A closed degree-`(0, 0)` disk chain maps under `hoopSaddleMap` to a closed degree-`(0, 0)`
morphism in `H.Local`. -/
theorem MarkedPageCollar.hoopSaddleMap_closed_deg (H : MarkedPageCollar pt vacuum read)
    {U : GComplex k} {u v : (H.right.Cat PUnit.unit).Obj}
    (x : (H.left.Cat PUnit.unit).Obj)
    {s t : F.Link} {p q : B.bands.Conf}
    {a : S.PieceTangle .neg (B.profile p)} {b : S.PieceTangle .pos (B.profile p)}
    {a' : S.PieceTangle .neg (B.profile q)} {b' : S.PieceTangle .pos (B.profile q)}
    (r : B.Reading F)
    (hs : C.Reading s (B.profile p) a b) (ht : C.Reading t (B.profile q) a' b')
    (band : C.BandTangle (B.profile p) (B.profile q))
    (diskPlacement : GComplex.Hom U
      (((B.negative.homModule (B.negObj p a) (B.negObj q a')).obj (B.bandObj p q band)).tensor
        ((B.positive.homModule (B.posObj p b) (B.posObj q b')).obj (B.bandObj p q band))))
    (bankPlacement : GComplex.Hom (F.C.Hom (F.obj s) (F.obj t))
      ((H.right.Cat PUnit.unit).Hom u v))
    (z : U.V) (hz : U.d z = 0) (dz : z ∈ U.deg 0 0) :
    (H.Local.Hom ((H.activeBank x).obj u) ((H.activeBank x).obj v)).d
        ((H.hoopSaddleMap x r hs ht band diskPlacement bankPlacement).f z) = 0 ∧
      (H.hoopSaddleMap x r hs ht band diskPlacement bankPlacement).f z ∈
        (H.Local.Hom ((H.activeBank x).obj u) ((H.activeBank x).obj v)).deg 0 0 :=
  ⟨(H.hoopSaddleMap x r hs ht band diskPlacement bankPlacement).map_closed hz,
   (H.hoopSaddleMap x r hs ht band diskPlacement bankPlacement).map_mem_deg dz⟩

end HoopNodeCalculus

/-! ### 2.3 `testedVacuumMovie` Squares, Cone Comparisons & Simple-Summand Compatibility -/

section TestedMovieSquares

variable {k : Type} [Field k] {R A E : DGCat k}

/-- `testedVacuumMovie` evaluates on a length-zero bar pair by post-composing with `place.f s`
in the reflected dg model. -/
theorem testedVacuumMovie_barPair (v : R.DGFunctor A) {source target : A.Obj} {U : GComplex k}
    (place : GComplex.Hom U (A.Hom target source))
    (s : U.V) (closed : U.d s = 0) (degree : s ∈ U.deg 0 0) (N : R.RightModule)
    (a : R.Obj) (m : (N.obj a).V) (x : ((vacuumHom v source).obj a).V) :
    (testedVacuumMovie v place s closed degree N).f
        ((barPair N (vacuumHom v source) a).f (m ⊗ₜ[k] x)) =
      (barPair N (vacuumHom v target) a).f
        (m ⊗ₜ[k] A.compL target source (v.obj a) x (place.f s)) :=
  vacuumHomMap_barPair v (place.f s)
    ((place.comm_apply s).symm.trans (closed ▸ map_zero place.f)) (place.deg_le _ _ degree) N a m x

/-- `testedVacuumMovie` sends the zero chain to the zero chain map. -/
theorem testedVacuumMovie_zero (v : R.DGFunctor A) {source target : A.Obj} {U : GComplex k}
    (place : GComplex.Hom U (A.Hom target source)) (N : R.RightModule) :
    (testedVacuumMovie v place 0 (map_zero U.d) (zero_mem _) N).f = 0 := by
  refine LinearMap.ext fun z => ?_
  unfold testedVacuumMovie
  rw [DGCat.barMap_f, LinearMap.zero_apply]
  have hz : ∀ a (x : ((vacuumHom v source).obj a).V),
      ((vacuumHomMap v (place.f 0)
        ((place.comm_apply 0).symm.trans (by rw [map_zero, map_zero]))
        (place.deg_le _ _ (zero_mem _))).app a).f x = 0 := fun a x => by
    change A.compL target source (v.obj a) x (place.f 0) = 0
    rw [map_zero, map_zero]
  exact (barMapV_congr false N (g' := fun _ => 0) hz z).trans (barMapV_zero false N z)

/-- Cohomology-level commutative square for `testedVacuumMovie_sew`. -/
theorem testedVacuumMovie_sew_mapH (v : R.DGFunctor A) (sew : A.DGFunctor E)
    {source target : A.Obj} {U : GComplex k} (place : GComplex.Hom U (A.Hom target source))
    (s : U.V) (closed : U.d s = 0) (degree : s ∈ U.deg 0 0) (N : R.RightModule)
    (ξ : (barTensor N (vacuumHom v source)).H) :
    (barMap N (vacuumHomComparison v sew target)).mapH
        ((testedVacuumMovie v place s closed degree N).mapH ξ) =
      (testedVacuumMovie (v.comp sew) ((sew.map target source).comp place) s closed degree N).mapH
        ((barMap N (vacuumHomComparison v sew source)).mapH ξ) :=
  (GComplex.Hom.mapH_comp _ _ ξ).symm.trans <|
    (congrArg (fun φ => φ.mapH ξ) (testedVacuumMovie_sew v sew place s closed degree N)).trans
      (GComplex.Hom.mapH_comp _ _ ξ)

/-- When `sew` is quasi-fully-faithful, the local and sewn `testedVacuumMovie`s have
quasi-isomorphic cones after every right test `N`. -/
theorem testedVacuumMovie_sew_cone_quasiIso (v : R.DGFunctor A) (sew : A.DGFunctor E)
    (hsew : sew.IsQuasiFullyFaithful) {source target : A.Obj} {U : GComplex k}
    (place : GComplex.Hom U (A.Hom target source))
    (s : U.V) (closed : U.d s = 0) (degree : s ∈ U.deg 0 0) (N : R.RightModule) :
    (GComplex.coneComparison
      (testedVacuumMovie v place s closed degree N)
      (testedVacuumMovie (v.comp sew) ((sew.map target source).comp place) s closed degree N)
      (barMap N (vacuumHomComparison v sew source))
      (barMap N (vacuumHomComparison v sew target))
      (fun z => congrArg (fun φ => φ.f z)
        (testedVacuumMovie_sew v sew place s closed degree N))).QuasiIso :=
  GComplex.coneComparison_quasiIso _ _ _ _
    (fun z => congrArg (fun φ => φ.f z) (testedVacuumMovie_sew v sew place s closed degree N))
    (vacuumHomComparison_test v sew hsew source N)
    (vacuumHomComparison_test v sew hsew target N)

/-- When `sew` is quasi-fully-faithful, the local and sewn `testedVacuumMovie` cones satisfy
the exact same `CohGE n` bounds. -/
theorem testedVacuumMovie_sew_cone_cohGE_iff (v : R.DGFunctor A) (sew : A.DGFunctor E)
    (hsew : sew.IsQuasiFullyFaithful) {source target : A.Obj} {U : GComplex k}
    (place : GComplex.Hom U (A.Hom target source))
    (s : U.V) (closed : U.d s = 0) (degree : s ∈ U.deg 0 0) (N : R.RightModule) (n : ℤ) :
    (GComplex.cone (testedVacuumMovie v place s closed degree N)).CohGE n ↔
      (GComplex.cone
        (testedVacuumMovie (v.comp sew) ((sew.map target source).comp place)
          s closed degree N)).CohGE n :=
  let hqi := testedVacuumMovie_sew_cone_quasiIso v sew hsew place s closed degree N
  ⟨GComplex.CohGE.of_surjective _ hqi.2, GComplex.CohGE.of_injective _ hqi.1⟩

variable {T : ThomModel} {Exterior : Type} [TopologicalSpace Exterior]
  {pt : R.Obj} {vacuum : R.DGFunctor E}
  {read : (s : SurfaceData Exterior) → FramedLift T s → E.Obj}

/-- Cohomology-level saddle square for `MarkedPageCollar.testSaddle_sew`. -/
theorem MarkedPageCollar.testSaddle_sew_mapH (H : MarkedPageCollar pt vacuum read)
    (s t : SurfaceData Exterior) (ls : FramedLift T s) (lt : FramedLift T t)
    (hs : H.annuli.HasEmptyStrips s ls) (ht : H.annuli.HasEmptyStrips t lt)
    {U : GComplex k}
    (place : GComplex.Hom U (H.Local.Hom
      (H.localize.obj (H.bankPair t lt)) (H.localize.obj (H.bankPair s ls))))
    (a : U.V) (closed : U.d a = 0) (degree : a ∈ U.deg 0 0) (N : R.RightModule)
    (ξ : (barTensor N (H.parallelTest s ls)).H) :
    let marked := (E.castHom (H.sew_link t lt ht) (H.sew_link s ls hs)).comp
      ((H.sew.map (H.localize.obj (H.bankPair t lt)) (H.localize.obj (H.bankPair s ls))).comp place)
    (barMap N (H.compareParallel t lt ht)).mapH
        ((testedVacuumMovie H.vacuum place a closed degree N).mapH ξ) =
      (testedVacuumMovie vacuum marked a closed degree N).mapH
        ((barMap N (H.compareParallel s ls hs)).mapH ξ) :=
  (GComplex.Hom.mapH_comp _ _ ξ).symm.trans <|
    (congrArg (fun φ => φ.mapH ξ) (H.testSaddle_sew s t ls lt hs ht place a closed degree N)).trans
      (GComplex.Hom.mapH_comp _ _ ξ)

/-- The saddle square induces a quasi-isomorphism between the cone of the local collar saddle
and the cone of the sewn exterior saddle (X l.6813–6839). -/
theorem MarkedPageCollar.testSaddle_sew_cone_quasiIso (H : MarkedPageCollar pt vacuum read)
    (s t : SurfaceData Exterior) (ls : FramedLift T s) (lt : FramedLift T t)
    (hs : H.annuli.HasEmptyStrips s ls) (ht : H.annuli.HasEmptyStrips t lt)
    {U : GComplex k}
    (place : GComplex.Hom U (H.Local.Hom
      (H.localize.obj (H.bankPair t lt)) (H.localize.obj (H.bankPair s ls))))
    (a : U.V) (closed : U.d a = 0) (degree : a ∈ U.deg 0 0) (N : R.RightModule) :
    let marked := (E.castHom (H.sew_link t lt ht) (H.sew_link s ls hs)).comp
      ((H.sew.map (H.localize.obj (H.bankPair t lt)) (H.localize.obj (H.bankPair s ls))).comp place)
    (GComplex.coneComparison
      (testedVacuumMovie H.vacuum place a closed degree N)
      (testedVacuumMovie vacuum marked a closed degree N)
      (barMap N (H.compareParallel s ls hs))
      (barMap N (H.compareParallel t lt ht))
      (fun z => congrArg (fun φ => φ.f z)
        (H.testSaddle_sew s t ls lt hs ht place a closed degree N))).QuasiIso :=
  GComplex.coneComparison_quasiIso _ _ _ _
    (fun z => congrArg (fun φ => φ.f z) (H.testSaddle_sew s t ls lt hs ht place a closed degree N))
    (H.compareParallel_test s ls hs N) (H.compareParallel_test t lt ht N)

/-- Across a marked collar, the local tested saddle is a quasi-isomorphism if and only if the
sewn exterior tested saddle is a quasi-isomorphism. -/
theorem MarkedPageCollar.testSaddle_sew_quasiIso_iff (H : MarkedPageCollar pt vacuum read)
    (s t : SurfaceData Exterior) (ls : FramedLift T s) (lt : FramedLift T t)
    (hs : H.annuli.HasEmptyStrips s ls) (ht : H.annuli.HasEmptyStrips t lt)
    {U : GComplex k}
    (place : GComplex.Hom U (H.Local.Hom
      (H.localize.obj (H.bankPair t lt)) (H.localize.obj (H.bankPair s ls))))
    (a : U.V) (closed : U.d a = 0) (degree : a ∈ U.deg 0 0) (N : R.RightModule) :
    let marked := (E.castHom (H.sew_link t lt ht) (H.sew_link s ls hs)).comp
      ((H.sew.map (H.localize.obj (H.bankPair t lt)) (H.localize.obj (H.bankPair s ls))).comp place)
    (testedVacuumMovie H.vacuum place a closed degree N).QuasiIso ↔
      (testedVacuumMovie vacuum marked a closed degree N).QuasiIso := by
  dsimp only
  have h1 := H.compareParallel_test s ls hs N
  have h2 := H.compareParallel_test t lt ht N
  have hsq : (barMap N (H.compareParallel t lt ht)).mapH ∘
      (testedVacuumMovie H.vacuum place a closed degree N).mapH =
      (testedVacuumMovie vacuum ((E.castHom (H.sew_link t lt ht) (H.sew_link s ls hs)).comp
        ((H.sew.map (H.localize.obj (H.bankPair t lt))
          (H.localize.obj (H.bankPair s ls))).comp place)) a closed degree N).mapH ∘
      (barMap N (H.compareParallel s ls hs)).mapH := by
    funext ξ
    exact MarkedPageCollar.testSaddle_sew_mapH H s t ls lt hs ht place a closed degree N ξ
  constructor
  · intro hloc
    have hcomp : Function.Bijective
        ((testedVacuumMovie vacuum ((E.castHom (H.sew_link t lt ht) (H.sew_link s ls hs)).comp
          ((H.sew.map (H.localize.obj (H.bankPair t lt))
            (H.localize.obj (H.bankPair s ls))).comp place)) a closed degree N).mapH ∘
        (barMap N (H.compareParallel s ls hs)).mapH) := by
      rw [← hsq]
      exact h2.comp hloc
    exact (Function.Bijective.of_comp_iff _ h1).mp hcomp
  · intro hsewn
    have hcomp : Function.Bijective
        ((barMap N (H.compareParallel t lt ht)).mapH ∘
        (testedVacuumMovie H.vacuum place a closed degree N).mapH) := by
      rw [hsq]
      exact hsewn.comp h1
    exact (Function.Bijective.of_comp_iff' h2 _).mp hcomp

/-- Across a marked collar, the local tested saddle cone satisfies `CohGE n` if and only if the
sewn exterior tested saddle cone satisfies `CohGE n`. -/
theorem MarkedPageCollar.testSaddle_sew_cone_cohGE_iff (H : MarkedPageCollar pt vacuum read)
    (s t : SurfaceData Exterior) (ls : FramedLift T s) (lt : FramedLift T t)
    (hs : H.annuli.HasEmptyStrips s ls) (ht : H.annuli.HasEmptyStrips t lt)
    {U : GComplex k}
    (place : GComplex.Hom U (H.Local.Hom
      (H.localize.obj (H.bankPair t lt)) (H.localize.obj (H.bankPair s ls))))
    (a : U.V) (closed : U.d a = 0) (degree : a ∈ U.deg 0 0) (N : R.RightModule) (n : ℤ) :
    let marked := (E.castHom (H.sew_link t lt ht) (H.sew_link s ls hs)).comp
      ((H.sew.map (H.localize.obj (H.bankPair t lt)) (H.localize.obj (H.bankPair s ls))).comp place)
    (GComplex.cone (testedVacuumMovie H.vacuum place a closed degree N)).CohGE n ↔
      (GComplex.cone (testedVacuumMovie vacuum marked a closed degree N)).CohGE n :=
  let hqi := MarkedPageCollar.testSaddle_sew_cone_quasiIso H s t ls lt hs ht place a closed degree N
  ⟨GComplex.CohGE.of_surjective _ hqi.2, GComplex.CohGE.of_injective _ hqi.1⟩

/-- If the local collar tested saddle cone is in `CohGE n` and the target collar test is in
`CohGE n`, then the source simple summand retract inherits `CohGE n` via the exact triangle and
`MarkedPageCollar.simple_cohGE`. -/
theorem MarkedPageCollar.simple_cohGE_of_saddle_cone (H : MarkedPageCollar pt vacuum read)
    (s t : SurfaceData Exterior) (ls : FramedLift T s) (lt : FramedLift T t)
    (ht : H.annuli.HasEmptyStrips t lt)
    {U : GComplex k}
    (place : GComplex.Hom U (H.Local.Hom
      (H.localize.obj (H.bankPair t lt)) (H.localize.obj (H.bankPair s ls))))
    (a : U.V) (closed : U.d a = 0) (degree : a ∈ U.deg 0 0)
    {simple : E.Obj}
    (incl : (E.Hom simple (read t lt)).V) (proj : (E.Hom (read t lt) simple).V)
    (hi : (E.Hom simple (read t lt)).d incl = 0) (hp : (E.Hom (read t lt) simple).d proj = 0)
    (di : incl ∈ (E.Hom simple (read t lt)).deg 0 0)
    (dp : proj ∈ (E.Hom (read t lt) simple).deg 0 0)
    (split : E.compL simple (read t lt) simple proj incl = E.id simple)
    (N : R.RightModule) (n : ℤ)
    (hsrc : (barTensor N (H.parallelTest s ls)).CohGE n)
    (hcone : (GComplex.cone (testedVacuumMovie H.vacuum place a closed degree N)).CohGE n) :
    (barTensor N (vacuumHom vacuum simple)).CohGE n :=
  H.simple_cohGE t lt ht incl proj hi hp di dp split N n
    (GComplex.CohGE.of_cone (testedVacuumMovie H.vacuum place a closed degree N) hsrc hcone)

/-- **Section 2 Bundled Package (`ReflectedHoopReadingPackage`)**:
unifies a `MarkedPageCollar`, an adjoint cap comparison `(i, j, r, adj)`, and a local hoop
saddle placement between two lifted links with empty joining strips, capturing `HoopCap`,
`HoopReading`, `MarkedCollar`, and `MarkedCollarTest`. -/
structure ReflectedHoopReadingPackage {D P Q R E : DGCat k}
    {Exterior : Type} [TopologicalSpace Exterior] {T : ThomModel}
    {pt : R.Obj} {vacuum : R.DGFunctor E}
    {read : (s : SurfaceData Exterior) → FramedLift T s → E.Obj}
    (H : MarkedPageCollar pt vacuum read) where
  /-- Left-bank placement functor in the cap coend (11.2). -/
  capLeft : D.DGFunctor P
  /-- Right-bank placement functor in the cap coend (11.2). -/
  capRight : D.DGFunctor Q
  /-- Normalized right adjoint of `capRight`. -/
  capAdjFunctor : Q.DGFunctor D
  /-- The normalized adjunction identifying the cap coend with `P.Hom x (i (r y))`. -/
  capAdj : NormalizedAdjunction capRight capAdjFunctor
  /-- Source lifted link of the reflected hoop saddle. -/
  srcLink : SurfaceData Exterior
  /-- Full exterior Thom lift of `srcLink`. -/
  srcLift : FramedLift T srcLink
  srcEmpty : H.annuli.HasEmptyStrips srcLink srcLift
  /-- Target lifted link of the reflected hoop saddle. -/
  tgtLink : SurfaceData Exterior
  /-- Full exterior Thom lift of `tgtLink`. -/
  tgtLift : FramedLift T tgtLink
  tgtEmpty : H.annuli.HasEmptyStrips tgtLink tgtLift
  /-- Disk complex carrying the closed degree-`(0, 0)` saddle chain. -/
  diskComplex : GComplex k
  /-- Placement of the disk complex into the local collar Hom. -/
  saddlePlace : GComplex.Hom diskComplex (H.Local.Hom
    (H.localize.obj (H.bankPair tgtLink tgtLift))
    (H.localize.obj (H.bankPair srcLink srcLift)))
  /-- The closed degree-`(0, 0)` saddle chain. -/
  saddleChain : diskComplex.V
  saddleClosed : diskComplex.d saddleChain = 0
  saddleDeg : saddleChain ∈ diskComplex.deg 0 0

namespace ReflectedHoopReadingPackage

variable {D P Q R E : DGCat k} {Exterior : Type} [TopologicalSpace Exterior] {T : ThomModel}
  {pt : R.Obj} {vacuum : R.DGFunctor E}
  {read : (s : SurfaceData Exterior) → FramedLift T s → E.Obj}
  {H : MarkedPageCollar pt vacuum read} (pkg : ReflectedHoopReadingPackage (D := D) (P := P)
    (Q := Q) H)

/-- The sewn exterior saddle placement associated to `pkg`. -/
def markedSaddlePlace : GComplex.Hom pkg.diskComplex
    (E.Hom (read pkg.tgtLink pkg.tgtLift) (read pkg.srcLink pkg.srcLift)) :=
  (E.castHom (H.sew_link pkg.tgtLink pkg.tgtLift pkg.tgtEmpty)
    (H.sew_link pkg.srcLink pkg.srcLift pkg.srcEmpty)).comp
    ((H.sew.map (H.localize.obj (H.bankPair pkg.tgtLink pkg.tgtLift))
      (H.localize.obj (H.bankPair pkg.srcLink pkg.srcLift))).comp pkg.saddlePlace)

/-- Master summary theorem for `ReflectedHoopReadingPackage`: unites cap-coend adjunction
equivalence (`HoopCap`), local-vs-sewn tested saddle square, cone quasi-isomorphism, and
`CohGE` equivalence across the marked collar (`HoopReading`, `MarkedCollar`). -/
theorem summary :
    (∀ (x : P.Obj) {y' y : Q.Obj} (s : (Q.Hom y' y).V) (hs : (Q.Hom y' y).d s = 0)
      (ds : s ∈ (Q.Hom y' y).deg 0 0) (n : ℤ),
      ((hoopCapMap pkg.capLeft pkg.capRight x s hs ds).QuasiIso ↔
        (adjPostcompMap pkg.capLeft pkg.capAdjFunctor x s hs ds).QuasiIso) ∧
      ((GComplex.cone (hoopCapMap pkg.capLeft pkg.capRight x s hs ds)).CohGE n ↔
        (GComplex.cone (adjPostcompMap pkg.capLeft pkg.capAdjFunctor x s hs ds)).CohGE n)) ∧
    (∀ (N : R.RightModule) (n : ℤ),
      ((testedVacuumMovie H.vacuum pkg.saddlePlace pkg.saddleChain pkg.saddleClosed
          pkg.saddleDeg N).QuasiIso ↔
        (testedVacuumMovie vacuum pkg.markedSaddlePlace pkg.saddleChain pkg.saddleClosed
          pkg.saddleDeg N).QuasiIso) ∧
      ((GComplex.cone (testedVacuumMovie H.vacuum pkg.saddlePlace pkg.saddleChain
          pkg.saddleClosed pkg.saddleDeg N)).CohGE n ↔
        (GComplex.cone (testedVacuumMovie vacuum pkg.markedSaddlePlace pkg.saddleChain
          pkg.saddleClosed pkg.saddleDeg N)).CohGE n)) :=
  ⟨fun x _ _ s hs ds n =>
    ⟨hoopCapMap_quasiIso_iff pkg.capLeft pkg.capAdj x s hs ds,
     hoopCapMap_cone_cohGE_iff pkg.capLeft pkg.capAdj x s hs ds n⟩,
   fun N n =>
    ⟨MarkedPageCollar.testSaddle_sew_quasiIso_iff H pkg.srcLink pkg.tgtLink pkg.srcLift
      pkg.tgtLift pkg.srcEmpty pkg.tgtEmpty pkg.saddlePlace pkg.saddleChain pkg.saddleClosed
      pkg.saddleDeg N,
     MarkedPageCollar.testSaddle_sew_cone_cohGE_iff H pkg.srcLink pkg.tgtLink pkg.srcLift
      pkg.tgtLift pkg.srcEmpty pkg.tgtEmpty pkg.saddlePlace pkg.saddleChain pkg.saddleClosed
      pkg.saddleDeg N n⟩⟩

end ReflectedHoopReadingPackage

end TestedMovieSquares

end ReflectedHoopReading

/-! ## Section 3: Perverse Heart, Exact Stacking, Composition Series, Sorting & Quantum Layers -/

section PerverseHeartQuantum

/-! ### 3.1 Heart, Simple Labels & Reflected Through-State Bounds (`Statement`, `ThroughState`) -/

section HeartStatementThroughState

variable {k : Type} [Field k] {C : DGCat k}

/-- Between planar generators, all bidegrees with `h > 0`, `q < 0`, `h + q < 0`, or
`h + q = 0 ∧ q ≠ 0` vanish (Proposition X:7.2(1)). -/
theorem PlanarBounds.Hdeg_eq_bot_outside {γ : Type} {gen : γ → C.Obj} (P : C.PlanarBounds gen)
    (a b : γ) {h q : ℤ} (hcond : 0 < h ∨ q < 0 ∨ h + q < 0 ∨ (h + q = 0 ∧ q ≠ 0)) :
    (C.Hom (gen a) (gen b)).Hdeg h q = ⊥ := by
  rcases hcond with hh | hq | hδ | ⟨hδ, hq⟩
  · exact P.upper a b h q hh
  · exact P.eq_bot_of_q_neg a b hq
  · exact (P.lower a b).Hdeg_eq_bot hδ
  · exact P.boundary a b h q hδ hq

/-- On a simple label `L μ`, every `δ = 0` endomorphism class is a *unique* scalar multiple of
the identity class (Proposition X:7.2(2)). -/
theorem SimpleLabels.existsUnique_smul_id {ι : Type} {L : ι → C.Obj} (S : C.SimpleLabels L)
    (μ : ι) {ξ : (C.Hom (L μ) (L μ)).H} (hξ : ξ ∈ (C.Hom (L μ) (L μ)).Hδ 0) :
    ∃! c : k, c • (C.Hom (L μ) (L μ)).cls (C.id (L μ)) (C.id_closed (L μ)) = ξ := by
  obtain ⟨c, hc⟩ := S.exists_smul_id μ hξ
  refine ⟨c, hc, fun c' hc' => ?_⟩
  have hsub : (c' - c) • (C.Hom (L μ) (L μ)).cls (C.id (L μ)) (C.id_closed (L μ)) = 0 := by
    rw [sub_smul, hc', hc, sub_self]
  exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right (S.id_ne_zero μ))

/-- The scalar map `c ↦ c • [id (L μ)]` is injective on `H(Hom(L μ, L μ))`. -/
theorem SimpleLabels.smul_id_injective {ι : Type} {L : ι → C.Obj} (S : C.SimpleLabels L) (μ : ι) :
    Function.Injective
      (fun c : k => c • (C.Hom (L μ) (L μ)).cls (C.id (L μ)) (C.id_closed (L μ))) := by
  intro c₁ c₂ h
  dsimp only at h
  have hsub : (c₁ - c₂) • (C.Hom (L μ) (L μ)).cls (C.id (L μ)) (C.id_closed (L μ)) = 0 := by
    rw [sub_smul, h, sub_self]
  exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right (S.id_ne_zero μ))

/-- Distinct simple labels have zero `unitSpan`. -/
theorem unitSpan_eq_bot_of_ne {ι : Type} (L : ι → C.Obj) {μ ν : ι} (hne : μ ≠ ν) :
    C.unitSpan L μ ν = ⊥ := by
  refine Submodule.span_eq_bot.mpr fun ξ hξ => ?_
  obtain ⟨h, -⟩ := hξ
  exact absurd h hne

/-- For equal simple labels, `unitSpan` equals the span of the identity class, hence equals
`Hδ 0` under `SimpleLabels`. -/
theorem SimpleLabels.unitSpan_self_eq_Hδ_zero {ι : Type} {L : ι → C.Obj} (S : C.SimpleLabels L)
    (μ : ι) : C.unitSpan L μ μ = (C.Hom (L μ) (L μ)).Hδ 0 := by
  rw [S.Hδ_zero μ, unitSpan]
  congr 1
  ext ξ
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, exists_prop, true_and, heq_eq_eq]

/-- Distinct simple labels have vanishing `Hdeg h q` whenever `h + q ≤ 0`. -/
theorem SimpleLabels.Hdeg_eq_bot_of_ne {ι : Type} {L : ι → C.Obj} (S : C.SimpleLabels L)
    {μ ν : ι} (hne : μ ≠ ν) {h q : ℤ} (hδ : h + q ≤ 0) :
    (C.Hom (L μ) (L ν)).Hdeg h q = ⊥ :=
  (S.cohGE_one hne).Hdeg_eq_bot (by omega)

/-- For any object `X` in the heart, a nonzero closed degree-`(0, 0)` map `p : X → L ν` has its
reflected fiber with maps to every simple in `δ ≥ 0` (generalizing `cone_stack_to_simple_cohGE`). -/
theorem SimpleLabels.cone_inHeart_to_simple_cohGE {ι : Type} {L : ι → C.Obj} (S : C.SimpleLabels L)
    {X : C.Obj} (hX : C.InHeart L X) {ν : ι} (p : (C.Hom X (L ν)).V)
    (hp : (C.Hom X (L ν)).d p = 0) (hdeg : p ∈ (C.Hom X (L ν)).deg 0 0)
    (hne : (C.Hom X (L ν)).cls p hp ≠ 0) (μ : ι) :
    ((LeftModule.cone ((C.yoneda X).ofElement (L ν) p hp hdeg)).obj (L μ)).CohGE 0 :=
  S.cone_to_simple_cohGE hX.to_simple p hp hdeg hne μ

/-- For any two objects `X, Y` in the heart, the reflected fiber of a closed degree-`(0, 0)`
map `u : X → Y` has maps to every simple in `δ ≥ -1`. -/
theorem cone_inHeart_inHeart_cohGE {ι : Type} {L : ι → C.Obj} {X Y : C.Obj}
    (hX : C.InHeart L X) (hY : C.InHeart L Y) (u : (C.Hom X Y).V)
    (hu : (C.Hom X Y).d u = 0) (hdeg : u ∈ (C.Hom X Y).deg 0 0) (μ : ι) :
    ((LeftModule.cone ((C.yoneda X).ofElement Y u hu hdeg)).obj (L μ)).CohGE (-1) :=
  cone_ofElement_cohGE L u hu hdeg (fun ν => (hX.to_simple ν).mono (by omega))
    (fun ν => by simpa using hY.to_simple ν) μ

/-- Precomposition with `p : X → Y` sends `c • [id Y]` to `c • [p]`. -/
theorem ofElement_mapH_smul_id {X Y : C.Obj} (p : (C.Hom X Y).V) (hp : (C.Hom X Y).d p = 0)
    (hdeg : p ∈ (C.Hom X Y).deg 0 0) (c : k) :
    (((C.yoneda X).ofElement Y p hp hdeg).app Y).mapH
      (c • (C.Hom Y Y).cls (C.id Y) (C.id_closed Y)) = c • (C.Hom X Y).cls p hp := by
  rw [map_smul, ofElement_mapH_id]

end HeartStatementThroughState

/-! ### 3.2 `IsShift`, `Series`, `SortedFiltration`, and Exact `transfer` (`CompositionSeries`) -/

section CompositionSeriesCalculus

variable {k : Type} [Field k] {C P R : DGCat k}

/-- `LeftModule.IsShift` is reflexive at shift `(0, 0)`. -/
theorem LeftModule.isShift_refl (N : C.LeftModule) : N.IsShift N 0 0 :=
  fun c => ⟨LinearEquiv.refl k (N.obj c).H,
    fun _ _ _ hξ => by rwa [add_zero, add_zero],
    fun _ _ _ hξ => by rwa [sub_zero, sub_zero]⟩

/-- `LeftModule.IsShift` is symmetric with negated shift parameters. -/
theorem LeftModule.isShift_symm {N N' : C.LeftModule} {a b : ℤ} (h : N.IsShift N' a b) :
    N'.IsShift N (-a) (-b) := fun c => by
  obtain ⟨f, hf, hfs⟩ := h c
  refine ⟨f.symm, fun h' q' ξ hξ => ?_, fun h' q' ξ hξ => ?_⟩
  · rw [← sub_eq_add_neg, ← sub_eq_add_neg]
    exact hfs h' q' ξ hξ
  · rw [sub_neg_eq_add, sub_neg_eq_add]
    exact hf h' q' ξ hξ

/-- `LeftModule.IsShift` is transitive with additive shift parameters. -/
theorem LeftModule.isShift_trans {N₁ N₂ N₃ : C.LeftModule} {a₁ b₁ a₂ b₂ : ℤ}
    (h₁ : N₁.IsShift N₂ a₁ b₁) (h₂ : N₂.IsShift N₃ a₂ b₂) :
    N₁.IsShift N₃ (a₁ + a₂) (b₁ + b₂) := fun c => by
  obtain ⟨f₁, hf₁, hf₁s⟩ := h₁ c
  obtain ⟨f₂, hf₂, hf₂s⟩ := h₂ c
  refine ⟨f₁.trans f₂, fun h q ξ hξ => ?_, fun h q ξ hξ => ?_⟩
  · rw [← add_assoc, ← add_assoc]
    exact hf₂ _ _ _ (hf₁ h q ξ hξ)
  · have hmem := hf₁s _ _ _ (hf₂s h q ξ hξ)
    rw [sub_sub, add_comm a₂ a₁, sub_sub, add_comm b₂ b₁] at hmem
    exact hmem

/-- An objectwise quasi-isomorphism exhibits `IsShift N N' 0 0`. -/
theorem LeftModule.isShift_of_quasiIso {N N' : C.LeftModule} (φ : N.Hom N')
    (hφ : ∀ c, (φ.app c).QuasiIso) : N.IsShift N' 0 0 := fun c => by
  let e := LinearEquiv.ofBijective (φ.app c).mapH (hφ c)
  refine ⟨e, fun h q ξ hξ => ?_, fun h q ξ hξ => ?_⟩
  · rw [add_zero, add_zero]
    exact (φ.app c).mapH_mem_Hdeg hξ
  · obtain ⟨η, hη, hη'⟩ := (hφ c).exists_mem_Hdeg hξ
    have heq : e.symm ξ = η := e.injective ((e.apply_symm_apply ξ).trans hη'.symm)
    rw [sub_zero, sub_zero, heq]
    exact hη

/-- `LeftModule.IsShift` translates `CohGE` by `a + b` at every object `c`. -/
theorem LeftModule.IsShift.cohGE_iff {N N' : C.LeftModule} {a b : ℤ} (h : N.IsShift N' a b)
    (c : C.Obj) (n : ℤ) :
    (N.obj c).CohGE n ↔ (N'.obj c).CohGE (n + a + b) := by
  obtain ⟨f, hf, hfs⟩ := h c
  constructor
  · intro hN
    refine GComplex.cohGE_iff.mpr fun h' q' hlt => (Submodule.eq_bot_iff _).mpr fun ξ hξ => ?_
    have hz := hfs h' q' ξ hξ
    rw [hN.Hdeg_eq_bot (by omega), Submodule.mem_bot] at hz
    exact f.symm.map_eq_zero_iff.mp hz
  · intro hN'
    refine GComplex.cohGE_iff.mpr fun h' q' hlt => (Submodule.eq_bot_iff _).mpr fun ξ hξ => ?_
    have hz := hf h' q' ξ hξ
    rw [hN'.Hdeg_eq_bot (by omega), Submodule.mem_bot] at hz
    exact f.map_eq_zero_iff.mp hz

/-- A `Series` whose base modules all satisfy `HasRelativeBound n` at their shift `n` has
`HasRelativeBound n`. -/
theorem Series.hasRelativeBound {base : ℤ → C.LeftModule → Prop}
    (hb : ∀ n M, base n M → M.HasRelativeBound n) {n : ℤ} {M : C.LeftModule}
    (h : Series base n M) : M.HasRelativeBound n :=
  fun T hT => h.cohGE T fun m N hN => hb m N hN T hT

/-- `Series` is monotone in its base predicate. -/
theorem Series.mono_base {b b' : ℤ → C.LeftModule → Prop} (hsub : ∀ n M, b n M → b' n M)
    {n : ℤ} {M : C.LeftModule} (h : Series b n M) : Series b' n M :=
  h.bind fun m N hN => .base (hsub m N hN)

/-- Exactness of `DGFunctor.transfer` on a representable `P.yoneda X`: the augmentation
`vacuum.restrictLeftMap (place.induceRepresentable X)` is an objectwise quasi-isomorphism to
`vacuumHom vacuum (place.obj X)` (bridging `CompositionSeries` directly with `MarkedHom`). -/
theorem transfer_yoneda_quasiIso (vacuum : R.DGFunctor C) (place : P.DGFunctor C) (X : P.Obj) :
    ∀ a : R.Obj,
      ((vacuum.restrictLeftMap (place.induceRepresentable X)).app a).QuasiIso :=
  fun a => Bimodule.leftUnitHom_quasiIso (Bimodule.ofFunctor place) X (vacuum.obj a)

/-- `Series base n (vacuum.transfer place (P.yoneda X))` holds if and only if
`Series base n (vacuumHom vacuum (place.obj X))` holds. -/
theorem Series.transfer_yoneda_iff {base : ℤ → R.LeftModule → Prop}
    (vacuum : R.DGFunctor C) (place : P.DGFunctor C) (X : P.Obj) (n : ℤ) :
    Series base n (vacuum.transfer place (P.yoneda X)) ↔
      Series base n (vacuumHom vacuum (place.obj X)) :=
  ⟨fun h => Series.quasiIso (vacuum.restrictLeftMap (place.induceRepresentable X))
      (transfer_yoneda_quasiIso vacuum place X) h,
   fun h => Series.quasiIso' (vacuum.restrictLeftMap (place.induceRepresentable X))
      (transfer_yoneda_quasiIso vacuum place X) h⟩

/-- A `SortedFiltration` of `P.yoneda X` yields a `Series` directly on the placed module
`vacuumHom vacuum (place.obj X)`. -/
theorem SortedFiltration.series_vacuumHom {base : ℤ → R.LeftModule → Prop}
    (vacuum : R.DGFunctor C) (place : P.DGFunctor C)
    {ι : Type} {L : ι → P.Obj} (S : P.SimpleLabels L)
    {fac : ℤ → P.LeftModule → Prop}
    (hfac : ∀ e N, fac e N → ShiftedSimple L e N)
    (hbase : ∀ e N, fac e N → Series base e (vacuum.transfer place N))
    {e n : ℤ} {X : P.Obj} (F : SortedFiltration fac e (P.yoneda X))
    (hX : ∀ μ, (P.Hom X (L μ)).CohGE n) :
    Series base n (vacuumHom vacuum (place.obj X)) :=
  (Series.transfer_yoneda_iff vacuum place X n).mp
    ((F.of_cohGE S hfac hX).series_transfer vacuum place hbase)

/-- **Cross-Leaf Bridge (`Heart.ThroughState` + `Heart.CompositionSeries` + `MarkedHom`)**:
under `ExactStacking`, a nonzero closed degree-`(0, 0)` map `p : stack g μ₀ → L ν` whose fiber
admits a `SortedFiltration` yields a `Series base 0` on the cone of the placed `vacuumHomMap`. -/
theorem ExactStacking.series_cone_stack_to_simple {base : ℤ → R.LeftModule → Prop}
    (vacuum : R.DGFunctor C) (place : P.DGFunctor C)
    {ι γ : Type} {L : ι → P.Obj} {stack : γ → ι → P.Obj} (E : P.ExactStacking L stack)
    {fac : ℤ → P.LeftModule → Prop}
    (hfac : ∀ e N, fac e N → ShiftedSimple L e N)
    (hbase : ∀ e N, fac e N → Series base e (vacuum.transfer place N))
    (g : γ) (μ₀ ν : ι) (p : (P.Hom (stack g μ₀) (L ν)).V)
    (hp : (P.Hom (stack g μ₀) (L ν)).d p = 0) (hdeg : p ∈ (P.Hom (stack g μ₀) (L ν)).deg 0 0)
    (hne : (P.Hom (stack g μ₀) (L ν)).cls p hp ≠ 0) {e : ℤ}
    (F : SortedFiltration fac e
      (LeftModule.cone ((P.yoneda (stack g μ₀)).ofElement (L ν) p hp hdeg))) :
    Series base 0 (LeftModule.cone (vacuumHomMap vacuum ((place.map (stack g μ₀) (L ν)).f p)
      ((place.map _ _).map_closed hp) ((place.map _ _).map_mem_deg hdeg))) :=
  F.series_cone_vacuumHom vacuum place E.simples hfac hbase p hp hdeg
    (E.cone_stack_to_simple_cohGE g μ₀ p hp hdeg hne)

/-- **Cross-Leaf Bridge (`Heart.ThroughState` + `Heart.CompositionSeries` + `MarkedHom`)**:
under `ExactStacking`, any closed degree-`(0, 0)` map `u : stack g μ₀ → stack g' μ₀'` whose
fiber admits a `SortedFiltration` yields a `Series base (-1)` on the cone of the placed
`vacuumHomMap` (X l.7562–7575). -/
theorem ExactStacking.series_cone_stack_stack {base : ℤ → R.LeftModule → Prop}
    (vacuum : R.DGFunctor C) (place : P.DGFunctor C)
    {ι γ : Type} {L : ι → P.Obj} {stack : γ → ι → P.Obj} (E : P.ExactStacking L stack)
    {fac : ℤ → P.LeftModule → Prop}
    (hfac : ∀ e N, fac e N → ShiftedSimple L e N)
    (hbase : ∀ e N, fac e N → Series base e (vacuum.transfer place N))
    (g g' : γ) (μ₀ μ₀' : ι) (u : (P.Hom (stack g μ₀) (stack g' μ₀')).V)
    (hu : (P.Hom (stack g μ₀) (stack g' μ₀')).d u = 0)
    (hdeg : u ∈ (P.Hom (stack g μ₀) (stack g' μ₀')).deg 0 0) {e : ℤ}
    (F : SortedFiltration fac e
      (LeftModule.cone ((P.yoneda (stack g μ₀)).ofElement (stack g' μ₀') u hu hdeg))) :
    Series base (-1) (LeftModule.cone (vacuumHomMap vacuum
      ((place.map (stack g μ₀) (stack g' μ₀')).f u)
      ((place.map _ _).map_closed hu) ((place.map _ _).map_mem_deg hdeg))) :=
  F.series_cone_vacuumHom vacuum place E.simples hfac hbase u hu hdeg
    (E.cone_stack_stack_cohGE g g' μ₀ μ₀' u hu hdeg)

end CompositionSeriesCalculus

/-! ### 3.3 `SimpleFiltration` Sorting, Cardinality Parity & `cone_ofElement` Pipeline -/

section PerverseSortingCalculus

variable {k : Type} [Field k] {P R C : DGCat k} {ι : Type} {L : ι → P.Obj}

/-- Suspension lowers the perverse degree of a `ShiftLabel` by `1`. -/
theorem ShiftLabel.deg_susp (t : ShiftLabel ι) : t.susp.deg = t.deg - 1 := by
  change t.2.1 - 1 + t.2.2 = t.2.1 + t.2.2 - 1
  ring

/-- Double suspension lowers the perverse degree of a `ShiftLabel` by `2`. -/
theorem ShiftLabel.deg_susp_susp (t : ShiftLabel ι) : t.susp.susp.deg = t.deg - 2 := by
  rw [ShiftLabel.deg_susp, ShiftLabel.deg_susp]
  ring

/-- Double suspension of a `ShiftLabel` never equals the original label. -/
theorem ShiftLabel.susp_susp_ne (t : ShiftLabel ι) : t.susp.susp ≠ t := by
  intro h
  have hd := congrArg ShiftLabel.deg h
  rw [ShiftLabel.deg_susp_susp] at hd
  omega

/-- Every sorted `SimpleFiltration` is in particular an unsorted `SimpleFiltration`. -/
theorem SimpleFiltration.of_sorted {l : Multiset (ShiftLabel ι)} {e : ℤ} {M : P.LeftModule}
    (F : SimpleFiltration L true l e M) : SimpleFiltration L false l e M := by
  induction F with
  | zero h => exact .zero h
  | step t ψ _ _ ih => exact .step t ψ (fun hf => absurd hf Bool.false_ne_true) ih
  | mono he _ ih => exact .mono he ih

/-- A single shifted simple `shiftedSimple L t` admits a sorted `SimpleFiltration` of length `1`. -/
theorem SimpleFiltration.single (t : ShiftLabel ι) :
    SimpleFiltration L true {t} t.deg (shiftedSimple L t) :=
  .step t (LeftModule.Hom.id _) (fun _ => rfl)
    (.zero fun _ => (GComplex.Hom.id _).acyclic_cone
      ((GComplex.Hom.id _).quasiIso_of_bijective Function.bijective_id))

private theorem conePush_d_apply {A M₁ M₂ : P.LeftModule} (ψ : A.Hom M₁) (φ : M₁.Hom M₂)
    (c : P.Obj) (s₁ : (A.obj c).V) (m₁ : (M₁.obj c).V) (s₂ : (A.obj c).V) (m₂ : (M₂.obj c).V) :
    ((LeftModule.cone (LeftModule.conePush ψ φ)).obj c).d
        (((s₁, m₁), (s₂, m₂)) :
          ((A.obj c).V × (M₁.obj c).V) × ((A.obj c).V × (M₂.obj c).V)) =
      ((-(-(A.obj c).d s₁), -((ψ.app c).f s₁ + (M₁.obj c).d m₁)),
        (s₁ + -(A.obj c).d s₂, (φ.app c).f m₁ + ((φ.app c).f ((ψ.app c).f s₂) +
          (M₂.obj c).d m₂))) := by
  have h0 := GComplex.cone_d_apply ((LeftModule.conePush ψ φ).app c) (s₁, m₁) (s₂, m₂)
  have h1 := GComplex.cone_d_apply (ψ.app c) s₁ m₁
  have h2 := GComplex.cone_d_apply ((φ.comp ψ).app c) s₂ m₂
  change (GComplex.cone ((LeftModule.conePush ψ φ).app c)).d ((s₁, m₁), (s₂, m₂)) = _
  rw [h0]
  refine Prod.ext ?_ ?_
  · change -((GComplex.cone (ψ.app c)).d (s₁, m₁)) = _
    rw [h1]
    rfl
  · change (((s₁, (φ.app c).f m₁) : (A.obj c).V × (M₂.obj c).V) +
        (GComplex.cone ((φ.comp ψ).app c)).d (s₂, m₂)) = _
    rw [h2]
    rfl

/-- **Octahedral Comparison for `LeftModule.conePush`**: for `ψ : A → M₁` and `φ : M₁ → M₂`, the
canonical chain map `cone (conePush ψ φ) → cone φ`, `((s₁, m₁), (s₂, m₂)) ↦ (m₁ + ψ s₂, m₂)`,
is an objectwise homotopy equivalence (hence a quasi-isomorphism). -/
def conePushOctahedron {A M₁ M₂ : P.LeftModule} (ψ : A.Hom M₁) (φ : M₁.Hom M₂) :
    (LeftModule.cone (LeftModule.conePush ψ φ)).Hom (LeftModule.cone φ) where
  app c :=
    { f := LinearMap.prod
        (LinearMap.snd k (A.obj c).V (M₁.obj c).V ∘ₗ
          LinearMap.fst k ((A.obj c).V × (M₁.obj c).V) ((A.obj c).V × (M₂.obj c).V) +
          (ψ.app c).f ∘ₗ LinearMap.fst k (A.obj c).V (M₂.obj c).V ∘ₗ
          LinearMap.snd k ((A.obj c).V × (M₁.obj c).V) ((A.obj c).V × (M₂.obj c).V))
        (LinearMap.snd k (A.obj c).V (M₂.obj c).V ∘ₗ
          LinearMap.snd k ((A.obj c).V × (M₁.obj c).V) ((A.obj c).V × (M₂.obj c).V))
      comm := LinearMap.ext fun x => by
        rcases x with ⟨⟨s₁, m₁⟩, ⟨s₂, m₂⟩⟩
        change (((LinearMap.snd k (A.obj c).V (M₁.obj c).V ∘ₗ
              LinearMap.fst k ((A.obj c).V × (M₁.obj c).V) ((A.obj c).V × (M₂.obj c).V) +
              (ψ.app c).f ∘ₗ LinearMap.fst k (A.obj c).V (M₂.obj c).V ∘ₗ
              LinearMap.snd k ((A.obj c).V × (M₁.obj c).V) ((A.obj c).V × (M₂.obj c).V)).prod
            (LinearMap.snd k (A.obj c).V (M₂.obj c).V ∘ₗ
              LinearMap.snd k ((A.obj c).V × (M₁.obj c).V) ((A.obj c).V × (M₂.obj c).V)))
            (((LeftModule.cone (LeftModule.conePush ψ φ)).obj c).d
              (((s₁, m₁), (s₂, m₂)) :
                ((A.obj c).V × (M₁.obj c).V) × ((A.obj c).V × (M₂.obj c).V)))) =
          (GComplex.cone (φ.app c)).d
            ((m₁ + (ψ.app c).f s₂, m₂) : (M₁.obj c).V × (M₂.obj c).V)
        rw [conePush_d_apply ψ φ c s₁ m₁ s₂ m₂, GComplex.cone_d_apply]
        refine Prod.ext ?_ ?_
        · change -((ψ.app c).f s₁ + (M₁.obj c).d m₁) + (ψ.app c).f (s₁ + -(A.obj c).d s₂) =
            -(M₁.obj c).d (m₁ + (ψ.app c).f s₂)
          rw [map_add, map_add, map_neg, (ψ.app c).comm_apply]
          abel
        · change (φ.app c).f m₁ + ((φ.app c).f ((ψ.app c).f s₂) + (M₂.obj c).d m₂) =
            (φ.app c).f (m₁ + (ψ.app c).f s₂) + (M₂.obj c).d m₂
          rw [map_add, add_assoc]
      deg_le := fun h q x hx => by
        rcases x with ⟨⟨s₁, m₁⟩, ⟨s₂, m₂⟩⟩
        obtain ⟨⟨hs₁, hm₁⟩, ⟨hs₂, hm₂⟩⟩ := hx
        exact ⟨add_mem hm₁ ((ψ.app c).deg_le (h + 1) q hs₂), hm₂⟩ }
  natural c d f x := by
    rcases x with ⟨⟨s₁, m₁⟩, ⟨s₂, m₂⟩⟩
    have hL := LeftModule.cone_actL' (LeftModule.conePush ψ φ) c d f (s₁, m₁) (s₂, m₂)
    have h1 := LeftModule.cone_actL' ψ c d ((P.Hom c d).sgn f) s₁ m₁
    have h2 := LeftModule.cone_actL' (φ.comp ψ) c d f s₂ m₂
    have hR := LeftModule.cone_actL' φ c d f (m₁ + (ψ.app c).f s₂) m₂
    have hact :
        ((LeftModule.cone (LeftModule.conePush ψ φ)).act c d).f (f ⊗ₜ[k] ((s₁, m₁), (s₂, m₂))) =
        ((A.actL c d ((P.Hom c d).sgn ((P.Hom c d).sgn f)) s₁,
          M₁.actL c d ((P.Hom c d).sgn f) m₁),
        (A.actL c d ((P.Hom c d).sgn f) s₂, M₂.actL c d f m₂)) := by
      change (LeftModule.cone (LeftModule.conePush ψ φ)).actL c d f ((s₁, m₁), (s₂, m₂)) = _
      rw [hL]
      exact Prod.ext h1 h2
    rw [hact]
    change (M₁.actL c d ((P.Hom c d).sgn f) m₁ +
        (ψ.app d).f (A.actL c d ((P.Hom c d).sgn f) s₂), M₂.actL c d f m₂) =
      (LeftModule.cone φ).actL c d f (m₁ + (ψ.app c).f s₂, m₂)
    rw [hR]
    refine Prod.ext ?_ rfl
    change M₁.actL c d ((P.Hom c d).sgn f) m₁ +
        (ψ.app d).f (A.actL c d ((P.Hom c d).sgn f) s₂) =
      M₁.actL c d ((P.Hom c d).sgn f) (m₁ + (ψ.app c).f s₂)
    rw [map_add]
    exact congrArg (M₁.actL c d ((P.Hom c d).sgn f) m₁ + ·)
      (ψ.natural c d ((P.Hom c d).sgn f) s₂)

/-- The octahedral comparison `conePushOctahedron ψ φ` is an objectwise quasi-isomorphism. -/
theorem conePushOctahedron_quasiIso {A M₁ M₂ : P.LeftModule} (ψ : A.Hom M₁) (φ : M₁.Hom M₂)
    (c : P.Obj) : ((conePushOctahedron ψ φ).app c).QuasiIso := by
  let π := (conePushOctahedron ψ φ).app c
  let ι : GComplex.Hom ((LeftModule.cone φ).obj c)
      ((LeftModule.cone (LeftModule.conePush ψ φ)).obj c) :=
    { f := LinearMap.prod
        (LinearMap.prod 0 (LinearMap.fst k (M₁.obj c).V (M₂.obj c).V))
        (LinearMap.prod 0 (LinearMap.snd k (M₁.obj c).V (M₂.obj c).V))
      comm := LinearMap.ext fun ⟨m₁, m₂⟩ => by
        change (((0 : (A.obj c).V), ((GComplex.cone (φ.app c)).d (m₁, m₂)).1),
            ((0 : (A.obj c).V), ((GComplex.cone (φ.app c)).d (m₁, m₂)).2)) =
          ((LeftModule.cone (LeftModule.conePush ψ φ)).obj c).d
            ((((0 : (A.obj c).V), m₁), ((0 : (A.obj c).V), m₂)) :
              ((A.obj c).V × (M₁.obj c).V) × ((A.obj c).V × (M₂.obj c).V))
        rw [GComplex.cone_d_apply, conePush_d_apply ψ φ c 0 m₁ 0 m₂]
        refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_)
        · dsimp only; simp only [map_zero, neg_zero]
        · dsimp only; rw [map_zero, zero_add]
        · dsimp only; simp only [map_zero, neg_zero, add_zero]
        · dsimp only; rw [map_zero, map_zero, zero_add]
      deg_le := fun h q ⟨m₁, m₂⟩ ⟨hm₁, hm₂⟩ => ⟨⟨zero_mem _, hm₁⟩, ⟨zero_mem _, hm₂⟩⟩ }
  have hπι : ∀ y, π.f (ι.f y) = y := fun ⟨m₁, m₂⟩ => by
    change ((m₁ + (ψ.app c).f 0, m₂) : (M₁.obj c).V × (M₂.obj c).V) = (m₁, m₂)
    rw [map_zero, add_zero]
  constructor
  · refine (injective_iff_map_eq_zero _).mpr fun ξ hξ => ?_
    obtain ⟨⟨⟨s₁, m₁⟩, ⟨s₂, m₂⟩⟩, hcl, rfl⟩ := GComplex.exists_cls ξ
    rw [GComplex.Hom.mapH_cls, GComplex.cls_eq_zero_iff_exists] at hξ
    obtain ⟨⟨m₁', m₂'⟩, hm⟩ := hξ
    have hcl' := hcl
    rw [conePush_d_apply ψ φ c s₁ m₁ s₂ m₂] at hcl'
    have hcl3 : s₁ + -(A.obj c).d s₂ = 0 := congrArg (fun t => t.2.1) hcl'
    have hm' : (GComplex.cone (φ.app c)).d ((m₁', m₂') : (M₁.obj c).V × (M₂.obj c).V) =
        (m₁ + (ψ.app c).f s₂, m₂) := hm
    rw [GComplex.cone_d_apply] at hm'
    have hm1 : -(M₁.obj c).d m₁' = m₁ + (ψ.app c).f s₂ := congrArg Prod.fst hm'
    have hm2 : (φ.app c).f m₁' + (M₂.obj c).d m₂' = m₂ := congrArg Prod.snd hm'
    refine (GComplex.cls_eq_zero_iff_exists _ _ hcl).mpr ⟨((s₂, m₁'), (0, m₂')), ?_⟩
    rw [conePush_d_apply ψ φ c s₂ m₁' 0 m₂']
    refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_)
    · change -(-(A.obj c).d s₂) = s₁
      rw [neg_neg]
      have h : s₁ = (A.obj c).d s₂ := by
        have := eq_neg_of_add_eq_zero_left hcl3
        simpa only [neg_neg] using this
      exact h.symm
    · change -((ψ.app c).f s₂ + (M₁.obj c).d m₁') = m₁
      rw [neg_add, hm1]
      abel
    · change s₂ + -(A.obj c).d 0 = s₂
      rw [map_zero, neg_zero, add_zero]
    · change (φ.app c).f m₁' + ((φ.app c).f ((ψ.app c).f 0) + (M₂.obj c).d m₂') = m₂
      rw [map_zero, map_zero, zero_add, hm2]
  · intro η
    obtain ⟨y, hy, rfl⟩ := GComplex.exists_cls η
    refine ⟨GComplex.cls _ (ι.f y) (ι.map_closed hy), ?_⟩
    rw [GComplex.Hom.mapH_cls]
    exact GComplex.cls_congr _ _ _ (hπι y)

/-- An extension of two modules with unsorted `SimpleFiltration`s has an unsorted
`SimpleFiltration` whose multiset of factors is the sum of the two multisets. -/
theorem SimpleFiltration.ext {l₁ l₂ : Multiset (ShiftLabel ι)} {e₁ e₂ : ℤ}
    {M₁ M₂ : P.LeftModule} (φ : M₁.Hom M₂)
    (F₁ : SimpleFiltration L false l₁ e₁ M₁)
    (F₂ : SimpleFiltration L false l₂ e₂ (LeftModule.cone φ)) :
    SimpleFiltration L false (l₁ + l₂) e₂ M₂ := by
  induction F₁ generalizing M₂ with
  | @zero e₀ M₀ h =>
    have hqi : ∀ c, ((LeftModule.coneIncl φ).app c).QuasiIso := fun c => by
      have hac : (M₀.obj c).Acyclic := h c
      refine ⟨(injective_iff_map_eq_zero _).mpr fun ξ hξ => ?_, fun η => ?_⟩
      · obtain ⟨b, hb, rfl⟩ := GComplex.exists_cls ξ
        rw [GComplex.Hom.mapH_cls, GComplex.cls_eq_zero_iff_exists] at hξ
        obtain ⟨⟨a, b'⟩, hd⟩ := hξ
        change (GComplex.cone (φ.app c)).d ((a, b') : (M₀.obj c).V × (M₂.obj c).V) = (0, b) at hd
        rw [GComplex.cone_d_apply] at hd
        have ha : (M₀.obj c).d a = 0 := neg_eq_zero.mp (congrArg Prod.fst hd)
        have hba : (φ.app c).f a + (M₂.obj c).d b' = b := congrArg Prod.snd hd
        obtain ⟨a', ha'⟩ := hac.cycle_bounds a ha
        refine ((M₂.obj c).cls_eq_zero_iff_exists b hb).mpr ⟨(φ.app c).f a' + b', ?_⟩
        rw [map_add, ← (φ.app c).comm_apply, ha', hba]
      · obtain ⟨⟨a, b⟩, hcl, rfl⟩ := GComplex.exists_cls η
        have hcl' : (GComplex.cone (φ.app c)).d ((a, b) : (M₀.obj c).V × (M₂.obj c).V) = 0 := hcl
        rw [GComplex.cone_d_apply] at hcl'
        have ha : (M₀.obj c).d a = 0 := neg_eq_zero.mp (congrArg Prod.fst hcl')
        have hb : (φ.app c).f a + (M₂.obj c).d b = 0 := congrArg Prod.snd hcl'
        obtain ⟨a', ha'⟩ := hac.cycle_bounds a ha
        have hb' : (M₂.obj c).d (b + (φ.app c).f a') = 0 := by
          rw [map_add, ← (φ.app c).comm_apply, ha', add_comm]
          exact hb
        refine ⟨(M₂.obj c).cls (b + (φ.app c).f a') hb', ?_⟩
        rw [GComplex.Hom.mapH_cls]
        refine GComplex.cls_eq_of_sub_eq_d _ _ hcl ((a', 0) : (M₀.obj c).V × (M₂.obj c).V) ?_
        change (GComplex.cone (φ.app c)).d ((a', 0) : (M₀.obj c).V × (M₂.obj c).V) =
          (((0 : (M₀.obj c).V), b + (φ.app c).f a') : (M₀.obj c).V × (M₂.obj c).V) - (a, b)
        rw [GComplex.cone_d_apply, ha', map_zero, add_zero]
        refine Prod.ext ?_ ?_
        · change -a = 0 - a
          abel
        · change (φ.app c).f a' = (b + (φ.app c).f a') - b
          abel
    simpa only [zero_add] using F₂.of_quasiIso' (LeftModule.coneIncl φ) hqi
  | step t ψ _ _ ih =>
    rw [Multiset.cons_add]
    exact .step t (φ.comp ψ) (fun hf => absurd hf Bool.false_ne_true)
      (ih (LeftModule.conePush ψ φ)
        (F₂.of_quasiIso' (conePushOctahedron ψ φ) (conePushOctahedron_quasiIso ψ φ)))
  | mono _ _ ih => exact ih φ F₂

/-- Cardinality and parity conservation under `SimpleFiltration.sort`: sorting cancels pairs
`(S, S[1])`, so `l.card = l'.card + 2 * c.card` and `l'.card ≤ l.card`. -/
theorem SimpleFiltration.sort_card_eq (S : P.SimpleLabels L) {l : Multiset (ShiftLabel ι)}
    {e : ℤ} {M : P.LeftModule} (F : SimpleFiltration L false l e M) :
    ∃ (l' c : Multiset (ShiftLabel ι)) (e' : ℤ),
      SimpleFiltration L true l' e' M ∧
      l = l' + c + c.map ShiftLabel.susp ∧
      l.card = l'.card + 2 * c.card ∧
      l'.card ≤ l.card := by
  obtain ⟨l', c, e', F', hl⟩ := F.sort S
  have hcard : l.card = l'.card + 2 * c.card := by
    rw [hl, Multiset.card_add, Multiset.card_add, Multiset.card_map]
    omega
  exact ⟨l', c, e', F', hl, hcard, by omega⟩

/-- If an unsorted `SimpleFiltration` of `M` has all factors of degree at least `n`, then `M`
has values on the simples in `CohGE n`. -/
theorem SimpleFiltration.cohGE_of_unsorted (S : P.SimpleLabels L) {l : Multiset (ShiftLabel ι)}
    {e : ℤ} {M : P.LeftModule} (F : SimpleFiltration L false l e M) {n : ℤ}
    (hdeg : ∀ t ∈ l, n ≤ t.deg) (ν : ι) : (M.obj (L ν)).CohGE n := by
  obtain ⟨l', e', F', hsub⟩ := F.exists_sorted S
  have hge : ∀ t ∈ l', n ≤ t.deg := fun t ht => hdeg t (hsub t ht)
  clear F hsub hdeg
  induction F' with
  | zero h => exact (h _).cohGE _
  | step t ψ _ _ ih =>
    have htn : n ≤ t.deg := hge t (Multiset.mem_cons_self t _)
    exact GComplex.CohGE.of_cone (ψ.app (L ν))
      ((SimpleFiltration.shiftedSimple_cohGE S t ν).mono htn)
      (ih fun x hx => hge x (Multiset.mem_cons_of_mem hx))
  | mono _ _ ih => exact ih hge

/-- **Cross-Leaf Bridge (`Heart.ThroughState` + `Heart.PerverseSorting` +
`Heart.CompositionSeries` + `MarkedHom`)**:
from an unsorted `SimpleFiltration` of `P.yoneda (stack g μ₀)` in which `(ν, 0, 0)` occurs once
and every other factor is a shift of a different simple, together with a nonzero closed
degree-`(0, 0)` map `p : stack g μ₀ → L ν`, automatically build a `SortedFiltration` of the
fiber, a `Series base 0` on the cone of the placed `vacuumHomMap`, and its tested `CohGE 0`
bound for any base predicate satisfying `CohGE` at its shift! -/
theorem ExactStacking.cone_stack_to_simple_series {γ : Type} {stack : γ → ι → P.Obj}
    (E : P.ExactStacking L stack) {base : ℤ → R.LeftModule → Prop}
    (vacuum : R.DGFunctor C) (place : P.DGFunctor C)
    {l : Multiset (ShiftLabel ι)} {e : ℤ} (g : γ) (μ₀ ν : ι)
    (p : (P.Hom (stack g μ₀) (L ν)).V) (hp : (P.Hom (stack g μ₀) (L ν)).d p = 0)
    (hdeg : p ∈ (P.Hom (stack g μ₀) (L ν)).deg 0 0)
    (hne : (P.Hom (stack g μ₀) (L ν)).cls p hp ≠ 0)
    (F : SimpleFiltration L false ((ν, 0, 0) ::ₘ l) e (P.yoneda (stack g μ₀)))
    (hl : ∀ x ∈ l, x.1 ≠ ν)
    (hbase : ∀ x ∈ l, Series base x.deg (vacuum.transfer place (shiftedSimple L x))) :
    Series base 0 (LeftModule.cone (vacuumHomMap vacuum
      ((place.map (stack g μ₀) (L ν)).f p)
      ((place.map _ _).map_closed hp) ((place.map _ _).map_mem_deg hdeg))) := by
  have hcoh := E.cone_stack_to_simple_cohGE g μ₀ p hp hdeg hne
  obtain ⟨l', e', F', hsub⟩ := F.cone_ofElement E.simples p hp hdeg hl hcoh
  let fac : ℤ → P.LeftModule → Prop := fun d N => ∃ x ∈ l, x.deg = d ∧ N = shiftedSimple L x
  have hfac : ∀ d N, fac d N → ShiftedSimple L d N := by
    rintro d N ⟨x, -, rfl, rfl⟩
    exact ShiftedSimple.bishift L x.1 x.2.1 x.2.2
  have hbase' : ∀ d N, fac d N → Series base d (vacuum.transfer place N) := by
    rintro d N ⟨x, hx, rfl, rfl⟩
    exact hbase x hx
  have hSF : SortedFiltration fac e'
      (LeftModule.cone ((P.yoneda (stack g μ₀)).ofElement (L ν) p hp hdeg)) :=
    F'.sortedFiltration fun x hx => ⟨x, hsub x hx, rfl, rfl⟩
  exact hSF.series_cone_vacuumHom vacuum place E.simples hfac hbase' p hp hdeg hcoh

end PerverseSortingCalculus

/-! ### 3.4 Quantum-Layer Injection, `BottomLayer`, and Lemma X:11.4 End-to-End (`QuantumLayer`) -/

section QuantumLayerBridge

variable {k : Type} [Field k] {P R C : DGCat k} {ι : Type} {L : ι → P.Obj}

/-- Every factor in a sorted filtration of the bottom quantum layer has perverse degree `≥ 0`
once the ambient stack has maps to the simples in `δ ≥ 0`. -/
theorem SimpleFiltration.layer_sorted_factors_ge_zero (S : P.SimpleLabels L)
    {lB lC : Multiset (ShiftLabel ι)} {eB eC : ℤ} {B W : P.LeftModule}
    (u : B.Hom W) (J : ℤ → Prop)
    (FB : SimpleFiltration L false lB eB B) (hlB : ∀ t ∈ lB, J t.2.2)
    (FC : SimpleFiltration L false lC eC (LeftModule.cone u)) (hlC : ∀ t ∈ lC, ¬ J t.2.2)
    (hW : ∀ ν, (W.obj (L ν)).CohGE 0) :
    ∃ (lB' : Multiset (ShiftLabel ι)) (eB' : ℤ),
      SimpleFiltration L true lB' eB' B ∧
      (∀ t ∈ lB', t ∈ lB ∧ 0 ≤ t.deg) := by
  have hB := SimpleFiltration.layer_cohGE S u J FB hlB FC hlC hW
  obtain ⟨lB', eB', FB', hsub⟩ := FB.exists_sorted S
  exact ⟨lB', eB', FB', fun t ht => ⟨hsub t ht, FB'.forall_deg_ge S hB t ht⟩⟩

/-- The bottom quantum layer `D.layer` of a `BottomLayer L Y X q` inherits `CohGE 0` on every
simple whenever `X` has maps to the simples in `δ ≥ 0`. -/
theorem BottomLayer.layer_cohGE {Y X : P.Obj} {q : ℤ} (D : BottomLayer L Y X q)
    (S : P.SimpleLabels L) (hX : ∀ μ, (P.Hom X (L μ)).CohGE 0) (μ : ι) :
    (D.layer.obj (L μ)).CohGE 0 := by
  obtain ⟨eB, FB⟩ := D.layer_filtration
  obtain ⟨eC, FC⟩ := D.upper_filtration
  exact SimpleFiltration.layer_cohGE S D.incl (fun b => b = q) FB D.layer_shift FC
    (fun t ht => (D.upper_shift t ht).ne') hX μ

/-- When `Y = L ν`, the Lemma X:11.4 map `D.proj : X → L ν` constructed from `BottomLayer` has
a **nonzero** cohomology class (proved directly from `BottomLayer.proj_injective` and
`SimpleLabels.id_ne_zero`). -/
theorem BottomLayer.proj_cls_ne_zero {ν : ι} {X : P.Obj} {q : ℤ}
    (D : BottomLayer L (L ν) X q) (S : P.SimpleLabels L)
    (hX : ∀ μ, (P.Hom X (L μ)).CohGE 0) :
    (P.Hom X (L ν)).cls D.proj D.proj_closed ≠ 0 := by
  intro hzero
  have hid_mem : (P.Hom (L ν) (L ν)).cls (P.id (L ν)) (P.id_closed (L ν)) ∈
      (P.Hom (L ν) (L ν)).Hδ 0 :=
    GComplex.Hdeg_le_Hδ _ (zero_add 0)
      (GComplex.cls_mem_Hdeg _ (P.id_closed (L ν)) (P.id_deg (L ν)))
  have hmap : (((P.yoneda X).ofElement (L ν) D.proj D.proj_closed D.proj_deg).app (L ν)).mapH
      ((P.Hom (L ν) (L ν)).cls (P.id (L ν)) (P.id_closed (L ν))) = 0 := by
    rw [ofElement_mapH_id, hzero]
  exact S.id_ne_zero ν (D.proj_injective S hX ν _ hid_mem hmap)

/-- **Cross-Leaf Bridge (`Heart.QuantumLayer` + `Heart.ThroughState`)**:
for any `BottomLayer L (L ν) X q` with `X` having maps to simples in `δ ≥ 0`, the reflected fiber
of `D.proj : X → L ν` has maps to every simple in `δ ≥ 0` (Lemma X:11.4). -/
theorem BottomLayer.cone_proj_cohGE {ν : ι} {X : P.Obj} {q : ℤ}
    (D : BottomLayer L (L ν) X q) (S : P.SimpleLabels L)
    (hX : ∀ μ, (P.Hom X (L μ)).CohGE 0) (μ : ι) :
    ((LeftModule.cone ((P.yoneda X).ofElement (L ν) D.proj D.proj_closed D.proj_deg)).obj
      (L μ)).CohGE 0 :=
  S.cone_to_simple_cohGE hX D.proj D.proj_closed D.proj_deg (BottomLayer.proj_cls_ne_zero D S hX) μ

/-- **Cross-Leaf Bridge (`Heart.QuantumLayer` + `Heart.ThroughState` + `Heart.PerverseSorting`)**:
combining `BottomLayer.cone_proj_cohGE` with `SimpleFiltration.cone_ofElement` yields a sorted
filtration of the reflected fiber of `D.proj : X → L ν` whose factors lie strictly among the
non-`ν` factors of `X`. -/
theorem BottomLayer.cone_proj_sorted_filtration {ν : ι} {X : P.Obj} {q : ℤ}
    (D : BottomLayer L (L ν) X q) (S : P.SimpleLabels L)
    (hX : ∀ μ, (P.Hom X (L μ)).CohGE 0)
    {l : Multiset (ShiftLabel ι)} {e : ℤ}
    (F : SimpleFiltration L false ((ν, 0, 0) ::ₘ l) e (P.yoneda X))
    (hl : ∀ x ∈ l, x.1 ≠ ν) :
    ∃ (l' : Multiset (ShiftLabel ι)) (e' : ℤ),
      SimpleFiltration L true l' e'
        (LeftModule.cone ((P.yoneda X).ofElement (L ν) D.proj D.proj_closed D.proj_deg)) ∧
      (∀ x ∈ l', x ∈ l ∧ 0 ≤ x.deg) := by
  have hcoh := BottomLayer.cone_proj_cohGE D S hX
  obtain ⟨l', e', F', hsub⟩ := F.cone_ofElement S D.proj D.proj_closed D.proj_deg hl hcoh
  exact ⟨l', e', F', fun x hx => ⟨hsub x hx, F'.forall_deg_ge S hcoh x hx⟩⟩

/-- **Flagship End-to-End Lemma X:11.4 Pipeline** (uniting ALL 5 `Paper.Heart` leaves +
`MarkedHom`):
given `SimpleLabels L`, a `BottomLayer L (L ν) X q`, an unsorted `SimpleFiltration` of
`P.yoneda X` where `(ν, 0, 0)` occurs once and all other factors have label `≠ ν`, and a
placement `place : P → C` with vacuum action `vacuum : R → C`, proves:
1. `D.proj` has nonzero cohomology class and its fiber has `CohGE 0` against all simples;
2. The placed cone `LeftModule.cone (vacuumHomMap vacuum ((place.map X (L ν)).f D.proj) ...)`
   belongs to `Series base 0`;
3. For every right `R`-module `T` satisfying the base bounds, the tested placed cone satisfies
   `CohGE 0`;
4. If the base modules have relative bound `d` at shift `d`, the placed cone has
   `HasRelativeBound 0`. -/
theorem BottomLayer.cone_proj_series_vacuumHom {ν : ι} {X : P.Obj} {q : ℤ}
    (D : BottomLayer L (L ν) X q) (S : P.SimpleLabels L)
    (hX : ∀ μ, (P.Hom X (L μ)).CohGE 0)
    {l : Multiset (ShiftLabel ι)} {e : ℤ}
    (F : SimpleFiltration L false ((ν, 0, 0) ::ₘ l) e (P.yoneda X))
    (hl : ∀ x ∈ l, x.1 ≠ ν)
    {base : ℤ → R.LeftModule → Prop} (vacuum : R.DGFunctor C) (place : P.DGFunctor C)
    (hbase : ∀ x ∈ l, Series base x.deg (vacuum.transfer place (shiftedSimple L x))) :
    let u := (place.map X (L ν)).f D.proj
    let hu := (place.map X (L ν)).map_closed D.proj_closed
    let du := (place.map X (L ν)).map_mem_deg D.proj_deg
    (P.Hom X (L ν)).cls D.proj D.proj_closed ≠ 0 ∧
    (∀ μ, ((LeftModule.cone ((P.yoneda X).ofElement (L ν) D.proj D.proj_closed D.proj_deg)).obj
      (L μ)).CohGE 0) ∧
    Series base 0 (LeftModule.cone (vacuumHomMap vacuum u hu du)) ∧
    (∀ (T : R.RightModule), (∀ d M, base d M → (barTensor T M).CohGE d) →
      (barTensor T (LeftModule.cone (vacuumHomMap vacuum u hu du))).CohGE 0) ∧
    ((∀ d M, base d M → M.HasRelativeBound d) →
      (LeftModule.cone (vacuumHomMap vacuum u hu du)).HasRelativeBound 0) := by
  have hne := BottomLayer.proj_cls_ne_zero D S hX
  have hcoh := BottomLayer.cone_proj_cohGE D S hX
  obtain ⟨l', e', F', hsub⟩ := BottomLayer.cone_proj_sorted_filtration D S hX F hl
  let fac : ℤ → P.LeftModule → Prop := fun d N => ∃ x ∈ l, x.deg = d ∧ N = shiftedSimple L x
  have hfac : ∀ d N, fac d N → ShiftedSimple L d N := by
    rintro d N ⟨x, -, rfl, rfl⟩
    exact ShiftedSimple.bishift L x.1 x.2.1 x.2.2
  have hbase' : ∀ d N, fac d N → Series base d (vacuum.transfer place N) := by
    rintro d N ⟨x, hx, rfl, rfl⟩
    exact hbase x hx
  have hSF : SortedFiltration fac e'
      (LeftModule.cone ((P.yoneda X).ofElement (L ν) D.proj D.proj_closed D.proj_deg)) :=
    F'.sortedFiltration fun x hx => ⟨x, (hsub x hx).1, rfl, rfl⟩
  have hser := hSF.series_cone_vacuumHom vacuum place S hfac hbase'
    D.proj D.proj_closed D.proj_deg hcoh
  exact ⟨hne, hcoh, hser, fun T hT => hser.cohGE T hT, fun hb => Series.hasRelativeBound hb hser⟩

/-- **Section 3 Bundled Package (`PerverseHeartQuantumPackage`)**:
unifies all five `Paper.Heart` leaves (`Statement`, `ThroughState`, `CompositionSeries`,
`PerverseSorting`, `QuantumLayer`) together with `MarkedHom` for an exact-stacking heart on `P`
placed into `C` with vacuum action `vacuum : R → C`. -/
structure PerverseHeartQuantumPackage {P R C : DGCat k} {ι γ : Type}
    (L : ι → P.Obj) (stack : γ → ι → P.Obj)
    (vacuum : R.DGFunctor C) (place : P.DGFunctor C)
    (base : ℤ → R.LeftModule → Prop) where
  /-- Planar generator bounds (Proposition X:7.2(1)). -/
  planarGen : γ → P.Obj
  planarBounds : P.PlanarBounds planarGen
  /-- Exact stacking on the heart with simples `L` (Propositions X:7.2(2) and X:7.3). -/
  exactStacking : P.ExactStacking L stack
  /-- Designated stacked generator index `g` for Lemma X:11.4. -/
  stackGen : γ
  /-- Designated input simple label `μ₀` stacked by `stackGen`. -/
  stackInput : ι
  /-- Target socle simple label `ν` detected in the bottom quantum layer. -/
  targetSimple : ι
  /-- Quantum shift `q` of the through state. -/
  throughShift : ℤ
  /-- Bottom quantum layer detecting the socle `L targetSimple` inside the designated stack. -/
  bottomLayer : BottomLayer L (L targetSimple) (stack stackGen stackInput) throughShift
  /-- Remaining (strictly smaller-width) simple factors of `stack stackGen stackInput`. -/
  otherFactors : Multiset (ShiftLabel ι)
  otherFactors_ne : ∀ x ∈ otherFactors, x.1 ≠ targetSimple
  stackFiltration : ∃ e, SimpleFiltration L false
    ((targetSimple, 0, 0) ::ₘ otherFactors) e (P.yoneda (stack stackGen stackInput))
  /-- Base series bounds for the transferred smaller-width factors. -/
  otherFactors_series : ∀ x ∈ otherFactors,
    Series base x.deg (vacuum.transfer place (shiftedSimple L x))

namespace PerverseHeartQuantumPackage

variable {P R C : DGCat k} {ι γ : Type} {L : ι → P.Obj} {stack : γ → ι → P.Obj}
  {vacuum : R.DGFunctor C} {place : P.DGFunctor C} {base : ℤ → R.LeftModule → Prop}
  (pkg : PerverseHeartQuantumPackage L stack vacuum place base)

/-- The placed Lemma X:11.4 map in `C` induced by `pkg.bottomLayer.proj`. -/
def placedProj :
    (C.Hom (place.obj (stack pkg.stackGen pkg.stackInput))
      (place.obj (L pkg.targetSimple))).V :=
  (place.map _ _).f pkg.bottomLayer.proj

theorem placedProj_closed :
    (C.Hom (place.obj (stack pkg.stackGen pkg.stackInput))
      (place.obj (L pkg.targetSimple))).d pkg.placedProj = 0 :=
  (place.map _ _).map_closed pkg.bottomLayer.proj_closed

theorem placedProj_deg :
    pkg.placedProj ∈
      (C.Hom (place.obj (stack pkg.stackGen pkg.stackInput))
        (place.obj (L pkg.targetSimple))).deg 0 0 :=
  (place.map _ _).map_mem_deg pkg.bottomLayer.proj_deg

/-- Master summary theorem for `PerverseHeartQuantumPackage`: unites `PlanarBounds`,
`SimpleLabels`, `ExactStacking`, `BottomLayer`, `SimpleFiltration.cone_ofElement`, and
`SortedFiltration.series_cone_vacuumHom` into one certificate. -/
theorem summary :
    (∀ a b (h q : ℤ), 0 < h ∨ q < 0 ∨ h + q < 0 ∨ (h + q = 0 ∧ q ≠ 0) →
      (P.Hom (pkg.planarGen a) (pkg.planarGen b)).Hdeg h q = ⊥) ∧
    (∀ μ, P.InHeart L (L μ)) ∧
    (∀ g μ, P.InHeart L (stack g μ)) ∧
    (∀ μ, (pkg.bottomLayer.layer.obj (L μ)).CohGE 0) ∧
    (P.Hom (stack pkg.stackGen pkg.stackInput) (L pkg.targetSimple)).cls
      pkg.bottomLayer.proj pkg.bottomLayer.proj_closed ≠ 0 ∧
    Series base 0
      (LeftModule.cone (vacuumHomMap vacuum pkg.placedProj pkg.placedProj_closed
        pkg.placedProj_deg)) ∧
    ((∀ d M, base d M → M.HasRelativeBound d) →
      (LeftModule.cone (vacuumHomMap vacuum pkg.placedProj pkg.placedProj_closed
        pkg.placedProj_deg)).HasRelativeBound 0) := by
  have hX : ∀ μ, (P.Hom (stack pkg.stackGen pkg.stackInput) (L μ)).CohGE 0 :=
    (pkg.exactStacking.stack_inHeart pkg.stackGen pkg.stackInput).to_simple
  obtain ⟨e, hF⟩ := pkg.stackFiltration
  have hpipe := BottomLayer.cone_proj_series_vacuumHom pkg.bottomLayer pkg.exactStacking.simples hX
    hF pkg.otherFactors_ne vacuum place pkg.otherFactors_series
  exact ⟨fun a b _ _ hc => PlanarBounds.Hdeg_eq_bot_outside pkg.planarBounds a b hc,
    pkg.exactStacking.simples.inHeart,
    pkg.exactStacking.stack_inHeart,
    BottomLayer.layer_cohGE pkg.bottomLayer pkg.exactStacking.simples hX,
    hpipe.1, hpipe.2.2.1, hpipe.2.2.2.2⟩

end PerverseHeartQuantumPackage

end QuantumLayerBridge

end PerverseHeartQuantum

/-! ## Section 4: Page Estimate, Localized Fork Translation, Placed Seam Sheets & Theorem 13.1 -/

section TranslatedDiagramVolume

/-! ### 4.1 `PlacedSeamSheets` & `PlacedVolume` Orthogonal-Idempotent Algebra (`PlacedSheets`) -/

section PlacedSheetsAlgebra

open Finset

variable {R T U : Type*} [CommRing R] [CommRing T] [CommRing U]

/-- The two sign projectors of `PlacedSeamSheets` sum to the identity. -/
theorem PlacedSeamSheets.projector_add_complement (S : PlacedSeamSheets R) (half : R)
    (hhalf : 2 * half = 1) :
    S.projector half true + S.projector half false = 1 := by
  simp only [PlacedSeamSheets.projector, ite_true, Bool.false_eq_true, ite_false]
  linear_combination hhalf

/-- The positive and negative sign projectors of `PlacedSeamSheets` are orthogonal. -/
theorem PlacedSeamSheets.projector_mul_complement (S : PlacedSeamSheets R) (half : R) :
    S.projector half true * S.projector half false = 0 := by
  simp only [PlacedSeamSheets.projector, ite_true, Bool.false_eq_true, ite_false]
  linear_combination -half ^ 2 * S.volume_sq

/-- The negative and positive sign projectors of `PlacedSeamSheets` are orthogonal. -/
theorem PlacedSeamSheets.complement_mul_projector (S : PlacedSeamSheets R) (half : R) :
    S.projector half false * S.projector half true = 0 := by
  rw [mul_comm]
  exact PlacedSeamSheets.projector_mul_complement S half

/-- The normalized seam volume equals the difference of the positive and negative projectors. -/
theorem PlacedSeamSheets.volume_eq_projector_sub (S : PlacedSeamSheets R) (half : R)
    (hhalf : 2 * half = 1) :
    S.volume = S.projector half true - S.projector half false := by
  simp only [PlacedSeamSheets.projector, ite_true, Bool.false_eq_true, ite_false]
  linear_combination -S.volume * hhalf

/-- Multiplying a sign projector by the normalized volume yields its signed eigenspace action. -/
theorem PlacedSeamSheets.projector_mul_volume (S : PlacedSeamSheets R) (half : R) (χ : Bool) :
    S.projector half χ * S.volume =
      if χ then S.projector half true else -S.projector half false := by
  cases χ with
  | true =>
    simp only [PlacedSeamSheets.projector, ite_true]
    linear_combination half * S.volume_sq
  | false =>
    simp only [PlacedSeamSheets.projector, Bool.false_eq_true, ite_false]
    linear_combination -half * S.volume_sq

/-- The normalized seam volume of `PlacedSeamSheets` is a unit (its own inverse). -/
theorem PlacedSeamSheets.volume_isUnit (S : PlacedSeamSheets R) : IsUnit S.volume :=
  ⟨⟨S.volume, S.volume, by rw [← pow_two, S.volume_sq], by rw [← pow_two, S.volume_sq]⟩, rfl⟩

/-- Exact Figure 2 seam-slot incidence degrees: the four pants seams (`0, 1, 2, 3`) each meet
`3` slots, the two inner cable seams (`4, 5`) meet `3` slots, and the two outer cable seams
(`6, 7`) meet `2` slots, for a total of `22 = 2 * 11` incidences (X l.580–589, l.8042–8059). -/
theorem polygonSlotSeams_incidence_degrees :
    (∀ i : Fin 8,
      (univ.filter fun e : Fin 11 =>
        (polygonSlotSeams e).1 = i ∨ (polygonSlotSeams e).2 = i).card =
        if i.val < 6 then 3 else 2) ∧
    (∑ i : Fin 8,
      (univ.filter fun e : Fin 11 =>
        (polygonSlotSeams e).1 = i ∨ (polygonSlotSeams e).2 = i).card) = 2 * 11 := by
  constructor
  · intro i
    fin_cases i <;> decide
  · decide

/-- Every slot in `polygonSlotSeams` connects two distinct seams. -/
theorem polygonSlotSeams_ne (e : Fin 11) :
    (polygonSlotSeams e).1 ≠ (polygonSlotSeams e).2 := by
  fin_cases e <;> decide

/-- `PlacedSeamSheets.map_volume` is functorial under ring-homomorphism composition. -/
theorem PlacedSeamSheets.map_volume_comp (S₁ : PlacedSeamSheets R) (S₂ : PlacedSeamSheets T)
    (S₃ : PlacedSeamSheets U) (f : R →+* T) (g : T →+* U)
    (hs₁ : ∀ i, f (S₁.sheet i) = S₂.sheet i) (ht₁ : ∀ e, f (S₁.trace e) = S₂.trace e)
    (hs₂ : ∀ i, g (S₂.sheet i) = S₃.sheet i) (ht₂ : ∀ e, g (S₂.trace e) = S₃.trace e) :
    (g.comp f) S₁.volume = S₃.volume :=
  S₁.map_volume S₃ (g.comp f)
    (fun i => by simp only [RingHom.comp_apply, hs₁, hs₂])
    (fun e => by simp only [RingHom.comp_apply, ht₁, ht₂])

variable {k : Type} [Field k] {C D E : DGCat k}

attribute [local instance] PlacedVolume.coeffRing

/-- Identity transport of a `PlacedVolume` along the identity dg functor. -/
def PlacedVolume.Transport.id (S : PlacedVolume C) : S.Transport S (DGFunctor.id C) where
  onFactors _ := RingHom.id _
  read_comm _ _ := GComplex.Hom.mapH_id _ _
  maps_sheet _ _ := rfl
  maps_trace _ _ := rfl

/-- Composition of `PlacedVolume.Transport` along composable dg functors. -/
def PlacedVolume.Transport.comp {S : PlacedVolume C} {T : PlacedVolume D} {W : PlacedVolume E}
    {F : DGFunctor C D} {G : DGFunctor D E}
    (h₁ : S.Transport T F) (h₂ : T.Transport W G) : S.Transport W (F.comp G) where
  onFactors a := (h₂.onFactors (F.obj a)).comp (h₁.onFactors a)
  read_comm a x := by
    change ((G.map (F.obj a) (F.obj a)).comp (F.map a a)).mapH (S.read a x) =
      W.read (G.obj (F.obj a)) (h₂.onFactors (F.obj a) (h₁.onFactors a x))
    rw [GComplex.Hom.mapH_comp, h₁.read_comm, h₂.read_comm]
  maps_sheet a i := by
    change h₂.onFactors (F.obj a) (h₁.onFactors a ((S.factors a).sheet i)) = _
    rw [h₁.maps_sheet, h₂.maps_sheet]
    rfl
  maps_trace a e := by
    change h₂.onFactors (F.obj a) (h₁.onFactors a ((S.factors a).trace e)) = _
    rw [h₁.maps_trace, h₂.maps_trace]
    rfl

/-- Compatibility on the local factors identifies the placed normalized volumes on cohomology
across `PlacedVolume.Transport`. -/
theorem PlacedVolume.Transport.map_volume {S : PlacedVolume C} {T : PlacedVolume D}
    {F : DGFunctor C D} (h : S.Transport T F) (a : C.Obj) :
    (F.map a a).mapH (S.read a (S.factors a).volume) =
      T.read (F.obj a) (T.factors (F.obj a)).volume := by
  rw [h.read_comm, (S.factors a).map_volume (T.factors (F.obj a)) (h.onFactors a)
    (h.maps_sheet a) (h.maps_trace a)]

/-- The normalized volume class of a `PlacedVolume` squares to the identity class on cohomology. -/
theorem PlacedVolume.volume_mul_self (S : PlacedVolume C) (a : C.Obj) :
    (C.comp a a a).mapH₂ (S.read a (S.factors a).volume) (S.read a (S.factors a).volume) =
      C.cohomologyCategory.id a := by
  let := cohEndRing C a
  rw [← cohEnd_mul]
  change S.read a (S.factors a).volume * S.read a (S.factors a).volume = 1
  rw [← map_mul, ← pow_two, (S.factors a).volume_sq, map_one]

/-- The positive and negative projectors of `PlacedVolume` sum to the identity class at every
object `a`. -/
theorem PlacedVolume.projector_add_complement (S : PlacedVolume C) (a : C.Obj) :
    S.projector true a + S.projector false a = C.cohomologyCategory.id a := by
  let := cohEndRing C a
  change S.read a ((S.factors a).projector (S.half a) true) +
    S.read a ((S.factors a).projector (S.half a) false) = 1
  rw [← map_add, PlacedSeamSheets.projector_add_complement (S.factors a) (S.half a) (S.half_spec a),
    map_one]

/-- The positive and negative projectors of `PlacedVolume` are orthogonal in the cohomological
endomorphism ring. -/
theorem PlacedVolume.projector_orthogonal (S : PlacedVolume C) (a : C.Obj) :
    (C.comp a a a).mapH₂ (S.projector true a) (S.projector false a) = 0 ∧
    (C.comp a a a).mapH₂ (S.projector false a) (S.projector true a) = 0 := by
  let := cohEndRing C a
  rw [← cohEnd_mul, ← cohEnd_mul]
  constructor
  · change S.read a ((S.factors a).projector (S.half a) true) *
      S.read a ((S.factors a).projector (S.half a) false) = 0
    rw [← map_mul, PlacedSeamSheets.projector_mul_complement, map_zero]
  · change S.read a ((S.factors a).projector (S.half a) false) *
      S.read a ((S.factors a).projector (S.half a) true) = 0
    rw [← map_mul, PlacedSeamSheets.complement_mul_projector, map_zero]

/-- The normalized volume class of `PlacedVolume` equals the difference of its positive and
negative projectors. -/
theorem PlacedVolume.volume_eq_projector_sub (S : PlacedVolume C) (a : C.Obj) :
    S.read a (S.factors a).volume = S.projector true a - S.projector false a := by
  let := cohEndRing C a
  change S.read a (S.factors a).volume =
    S.read a ((S.factors a).projector (S.half a) true) -
      S.read a ((S.factors a).projector (S.half a) false)
  rw [← map_sub, ← PlacedSeamSheets.volume_eq_projector_sub (S.factors a) (S.half a)
    (S.half_spec a)]

end PlacedSheetsAlgebra

/-! ### 4.2 Localized Fork Collars, Unprojected Diagram & Placed-Volume Sheet Bridge -/

section TranslatedForkDiagram

variable {k : Type} [Field k] [CharZero k]
  {G : DerivedGluingTheory k} {p₁ p₂ : ℕ} {K : KnotBarSphere p₁ p₂}
  {pin : MatchedPin k K.bars} {S : VacuumSewing G K pin} {M : PolygonModule S}

/-- The two incident exterior b-slots `(1|4)` and `5` are distinct. -/
theorem incidentSlots_injective : Function.Injective incidentSlots := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp [incidentSlots, slotOneFour] at hij ⊢

/-- Under `omit3f`, both localized fork collar basepoints land at `M.ptf`. -/
theorem localizedForkCollar_omit3f_obj (P : PageEstimate M) (j : Fin 2) :
    P.omit3f.obj ((P.localizedForkCollar j).obj (M.slotVacuum (incidentSlots j))) = M.ptf := by
  calc
    P.omit3f.obj ((P.localizedForkCollar j).obj (M.slotVacuum (incidentSlots j)))
        = P.omit3f.obj (P.loc3.obj ((P.ordinarySlot (incidentSlots j)).obj
            (M.slotVacuum (incidentSlots j)))) :=
      congrArg (fun F : (S.slotAlg (incidentSlots j)).DGFunctor P.R3f =>
        P.omit3f.obj (F.obj (M.slotVacuum (incidentSlots j)))) (P.fork_slot_lower j)
    _ = M.ptf := by rw [P.ordinarySlot_pt, P.loc3_pt, P.lower_pt]

/-- Composing the localized fork collar with `omit3f` agrees with the final vacuum slot map. -/
theorem localizedForkCollar_comp_omit3f (P : PageEstimate M) (j : Fin 2) :
    (P.localizedForkCollar j).comp P.omit3f =
      (S.slotToR (incidentSlots j)).comp M.vacuumToFinal := by
  rw [localizedForkCollar, P.fork_slot_lower j, P.localizedSlot_vacuum (incidentSlots j)]

/-- Cohomological nonvanishing of the placed first jet at either incident fork collar
(direct reformulation of `localizedForkFirstJet_not_boundary`). -/
theorem localizedForkFirstJet_cls_ne_zero (P : PageEstimate M) (j : Fin 2) :
    let e := incidentSlots j
    let b := M.slotVacuum e
    let F := P.localizedForkCollar j
    (P.R3f.Hom (F.obj b) (F.obj b)).cls ((F.map b b).f ((M.slotFirstJet e).cycle b))
      ((F.map b b).map_closed ((M.slotFirstJet e).closed b)) ≠ 0 := by
  dsimp only
  intro hzero
  rw [GComplex.cls_eq_zero_iff_exists] at hzero
  exact P.localizedForkFirstJet_not_boundary j hzero

/-- At the localized fork, the left and right restricted-diagonal collar actions on the unit
coincide with one another. -/
theorem localizedFork_collar_actions_eq (P : PageEstimate M) (j : Fin 2)
    (s : let e := incidentSlots j
      let b := M.slotVacuum e
      ((S.slotAlg e).Hom b b).dualNumbers.V) :
    let b := M.slotVacuum (incidentSlots j)
    let F := (P.localizedForkCollar j).dualNumbers
    let a := F.obj b
    let u := P.R3f.dualNumbers.id a
    (F.restrictedDiagonal.left b).actL b b s u = (F.restrictedDiagonal.right b).actR b b u s := by
  have h := P.localizedFork_collar_actions j s
  exact h.1.trans h.2.symm

/-- Every sector projection of the first unprojected arrow `enter.comp (proj₁ χ)` is strict,
transferred from `P.toF1_equiv χ` via `A.enterSector χ`. -/
theorem UnprojectedDiagram.enter_sector_strict {P : PageEstimate M} (A : UnprojectedDiagram P)
    (χ : Bool) : (A.enter.comp (A.proj₁ χ)).IsStrict :=
  (A.enterSector χ).toCommonDiagonal.strict_iff.mpr
    (DGFunctor.IsStrict.of_isQuasiFullyFaithful (P.toF1_equiv χ))

attribute [local instance] PlacedVolume.coeffRing

/-- **Cross-Leaf Bridge (`PlacedSheets` + `MarkedTranslation`)**:
given placed seam-sheet volumes `S₁` on `A.first` and `S₂` on `A.second` related by a
`PlacedVolume.Transport h : S₁.Transport S₂ A.upper`, BOTH the normalized volume classes and the
signed sector projectors `χ ∈ Bool` satisfy the marked common-list graph-sheet identity on EVERY
corner `(a, d)` of `A.upper`! -/
theorem UnprojectedDiagram.upper_marked_placedVolume_and_projectors {P : PageEstimate M}
    (A : UnprojectedDiagram P) {U V : DGCat k}
    (I : ColorHomMarking A.first U) (J : ColorHomMarking A.second V)
    (S₁ : PlacedVolume A.first) (S₂ : PlacedVolume A.second)
    (h : S₁.Transport S₂ A.upper)
    (a : A.first.Obj) (d : A.second.Obj)
    (x : (V.Hom (J.incl.obj (A.upper.obj a)) (J.incl.obj d)).H) :
    ((V.comp _ _ _).mapH₂ (J.liftClass d (S₂.read d (S₂.factors d).volume)) x =
      (V.comp _ _ _).mapH₂ x
        (I.arrow J A.upper a a (I.liftClass a (S₁.read a (S₁.factors a).volume)))) ∧
    (∀ χ : Bool,
      (V.comp _ _ _).mapH₂ (J.liftClass d (S₂.projector χ d)) x =
        (V.comp _ _ _).mapH₂ x (I.arrow J A.upper a a (I.liftClass a (S₁.projector χ a)))) :=
  ⟨upper_marked_sheet A I J
      (fun a' => S₁.read a' (S₁.factors a').volume)
      (fun b' => S₂.read b' (S₂.factors b').volume)
      S₂.central_volume (fun a' => PlacedVolume.Transport.map_volume h a') a d x,
   fun χ => upper_marked_sheet A I J (S₁.projector χ) (S₂.projector χ)
      (S₂.projector_central χ) (fun a' => PlacedVolume.Transport.map_projector S₁ h χ a') a d x⟩

/-- **Cross-Leaf Bridge (`PlacedSheets` + `MarkedTranslation` + `ColorHomMarking`)**:
combining `upper_marked_reduction` with `PlacedVolume.Transport.map_projector` shows that the
marked reduction of the lifted projector transported along `A.upper` equals `S₂.projector χ`. -/
theorem UnprojectedDiagram.upper_marked_projector_reduction {P : PageEstimate M}
    (A : UnprojectedDiagram P) {U V : DGCat k}
    (I : ColorHomMarking A.first U) (J : ColorHomMarking A.second V)
    (S₁ : PlacedVolume A.first) (S₂ : PlacedVolume A.second)
    (h : S₁.Transport S₂ A.upper) (χ : Bool) (a : A.first.Obj) :
    J.reduction (A.upper.obj a) (A.upper.obj a)
        (I.arrow J A.upper a a (I.liftClass a (S₁.projector χ a))) =
      S₂.projector χ (A.upper.obj a) :=
  (upper_marked_reduction A I J a a (I.liftClass a (S₁.projector χ a))).trans <| by
    rw [I.reduction_liftClass a (S₁.projector χ a), PlacedVolume.Transport.map_projector S₁ h χ a]

end TranslatedForkDiagram

/-! ### 4.3 `CellResolution` Generalization, Volume Action & Theorem 13.1 Suite (`Paper.Page`) -/

section PageEstimateTheorems

variable {k : Type} [Field k]

/-- Generalized **Lemma 11.2** on a single right test module `T` for an arbitrary threshold
`n : ℤ` (since all cell shifts are nonnegative naturals `R.shift p m : ℕ`). -/
theorem CellResolution.cohGE_tensor_general {C : DGCat k} {ι : Type} {test : ι → C.LeftModule}
    {V : C.LeftModule} (R : CellResolution test V) (T : C.RightModule) (n : ℤ)
    (h : ∀ l, (barTensor T (test l)).CohGE n) : (barTensor T V).CohGE n := by
  refine (R.filtration T).cohGE fun p m d hd => ?_
  rw [eq_bot_iff]
  intro ξ hξ
  obtain ⟨r, hr, hdeg⟩ := R.retract p m T
  have h1 := hdeg d ξ hξ
  rw [h (R.label p m) (d - R.shift p m) (by omega), Submodule.mem_bot] at h1
  rw [Submodule.mem_bot]
  exact hr (h1.trans (map_zero r).symm)

/-- Generalized **Lemma 11.2** relative bound for an arbitrary threshold `n : ℤ`. -/
theorem CellResolution.hasRelativeBound_general {C : DGCat k} {ι : Type}
    {test : ι → C.LeftModule} {V : C.LeftModule} (R : CellResolution test V) (n : ℤ)
    (h : ∀ l, (test l).HasRelativeBound n) : V.HasRelativeBound n :=
  fun T hT => CellResolution.cohGE_tensor_general R T n fun l => h l T hT

variable [CharZero k]
  {G : DerivedGluingTheory k} {p₁ p₂ : ℕ} {K : KnotBarSphere p₁ p₂}
  {pin : MatchedPin k K.bars} {S : VacuumSewing G K pin} {M : PolygonModule S}

omit [CharZero k] in
/-- Cohomological consequence of `PageEstimate.volumeBoundary_of_sheetDifference`: cancellation
of the slot denominator yields equality of the volume action with the identity on cohomology. -/
theorem volume_cls_fixes_of_sheetDifference {A : DGCat k} (L : A.LeftModule) (a : A.Obj)
    {u numerator denominator : (A.Hom a a).V} {x : (L.obj a).V}
    (hu : (A.Hom a a).d u = 0) (hud : u ∈ (A.Hom a a).deg 0 0)
    (hx : (L.obj a).d x = 0) (hxd : x ∈ (L.obj a).deg 0 0)
    (normalize : ∃ z, (A.Hom a a).d z = numerator - A.compL a a a denominator u)
    (sheetDifference : ∃ y, (L.obj a).d y =
      L.actL a a numerator x - L.actL a a denominator x)
    (cancel : ∀ v, (L.obj a).d v = 0 →
      (∃ w, (L.obj a).d w = L.actL a a denominator v) → ∃ w, (L.obj a).d w = v) :
    (L.obj a).cls (L.actL a a u x)
      (by rw [L.d_actL, hu, hx, map_zero, map_zero, LinearMap.zero_apply, add_zero]) =
      (L.obj a).cls x hx := by
  obtain ⟨w, -, hw⟩ := PageEstimate.volumeBoundary_of_sheetDifference L a hu hud hx hxd
    normalize sheetDifference cancel
  exact GComplex.cls_eq_of_sub_eq_d _ _ _ w hw

/-- On `M.Kf`, the geometric volume acts as the identity on the cohomology class of `M.kOf`. -/
theorem volume_fixes_kOf_cls (P : PageEstimate M) :
    (M.Kf.obj M.ptf).cls (M.Kf.actL M.ptf M.ptf (M.volume M.ptf) M.kOf)
      (by
        rw [M.Kf.d_actL, M.volume_closed M.ptf, M.kOf_closed, map_zero, map_zero,
          LinearMap.zero_apply, add_zero]) =
      (M.Kf.obj M.ptf).cls M.kOf M.kOf_closed := by
  obtain ⟨v, hv⟩ := P.volume_fixes_kO
  exact GComplex.cls_eq_of_sub_eq_d _ _ _ v hv

/-- Concrete unit-scalar survival in `H_δ^0 W^fin`: `M.scalFin 1 ≠ 0` (Theorem 13.1). -/
theorem scalFin_one_ne_zero (P : PageEstimate M) : M.scalFin 1 ≠ 0 := by
  intro h
  exact one_ne_zero (P.scalFin_injective (h.trans (map_zero M.scalFin).symm))

/-- Every nonzero scalar in `A_f` maps to a nonzero class in `H_δ^0 W^fin` (Theorem 13.1). -/
theorem scalFin_ne_zero_of_ne_zero (P : PageEstimate M) {a : M.Af} (ha : a ≠ 0) :
    M.scalFin a ≠ 0 := fun h0 =>
  ha (P.scalFin_injective (h0.trans (map_zero M.scalFin).symm))

/-- Complete strictness bundle across all arrows of diagram (13.1) for `P : PageEstimate M`. -/
theorem all_diagram_arrows_strict (P : PageEstimate M) :
    P.lower.IsStrict ∧
    (∀ χ, (P.toF1 χ).IsStrict) ∧
    (∀ χ, (P.f12 χ).IsStrict) ∧
    (∀ χ, (P.f2R χ).IsStrict) ∧
    (∀ χ, ((P.lower.comp P.omit3f).comp (M.sectors.proj χ)).IsStrict) :=
  ⟨P.lower_strict,
   fun χ => DGFunctor.IsStrict.of_isQuasiFullyFaithful (P.toF1_equiv χ),
   P.f12_strict, P.f2R_strict, P.sector_strict⟩

/-- **Section 4 Bundled Package (`TranslatedDiagramVolumePackage`)**:
unifies `PageEstimate M` (`Page`), `localizedForkCollar` (`TranslatedBar`),
`UnprojectedDiagram P` (`MarkedTranslation`), and `PlacedVolume` with `Transport`
(`PlacedSheets`). -/
structure TranslatedDiagramVolumePackage (P : PageEstimate M) where
  /-- Unprojected presentation over diagram (13.1). -/
  unproj : UnprojectedDiagram P
  /-- Ambient dg category for the common-list color marking of the first vertex. -/
  firstAmbient : DGCat k
  /-- Common-list color marking of `unproj.first` inside `firstAmbient`. -/
  firstMarking : ColorHomMarking unproj.first firstAmbient
  /-- Ambient dg category for the common-list color marking of the second vertex. -/
  secondAmbient : DGCat k
  /-- Common-list color marking of `unproj.second` inside `secondAmbient`. -/
  secondMarking : ColorHomMarking unproj.second secondAmbient
  /-- Placed seam-sheet volume on the first unprojected vertex `unproj.first`. -/
  firstVolume : PlacedVolume unproj.first
  /-- Placed seam-sheet volume on the second unprojected vertex `unproj.second`. -/
  secondVolume : PlacedVolume unproj.second
  /-- Factor-level transport of the placed seam sheets along `unproj.upper`. -/
  upperTransport : firstVolume.Transport secondVolume unproj.upper

namespace TranslatedDiagramVolumePackage

variable {P : PageEstimate M} (pkg : TranslatedDiagramVolumePackage P)

/-- Master summary theorem for `TranslatedDiagramVolumePackage`: combines Theorems 11.1,
11.1_f, and 13.1 (`Page`), localized fork non-boundary and collar actions (`TranslatedBar`),
unprojected strictness and marked reduction (`MarkedTranslation`), and placed seam-sheet
projector/volume transport (`PlacedSheets`). -/
theorem summary :
    ((P.omit3o.restrictLeft S.Kmod).HasRelativeBound 0 ∧
      (P.omit3f.restrictLeft M.Kf).HasRelativeBound 0) ∧
    (M.Wfin.CohGE 0 ∧ Function.Injective M.scalFin ∧ M.scalFin 1 ≠ 0) ∧
    (∀ j : Fin 2,
      let e := incidentSlots j
      let b := M.slotVacuum e
      let F := P.localizedForkCollar j
      (P.R3f.Hom (F.obj b) (F.obj b)).cls (P.R3f.id (F.obj b)) (P.R3f.id_closed (F.obj b)) ≠ 0 ∧
      (P.R3f.Hom (F.obj b) (F.obj b)).cls ((F.map b b).f ((M.slotFirstJet e).cycle b))
        ((F.map b b).map_closed ((M.slotFirstJet e).closed b)) ≠ 0) ∧
    (∀ χ, (pkg.unproj.enter.comp (pkg.unproj.proj₁ χ)).IsStrict ∧
      ((P.lower.comp P.omit3f).comp (M.sectors.proj χ)).IsStrict) ∧
    (∀ (a : pkg.unproj.first.Obj) (d : pkg.unproj.second.Obj)
      (x : (pkg.secondAmbient.Hom (pkg.secondMarking.incl.obj (pkg.unproj.upper.obj a))
        (pkg.secondMarking.incl.obj d)).H) (χ : Bool),
      (pkg.secondAmbient.comp _ _ _).mapH₂
          (pkg.secondMarking.liftClass d (pkg.secondVolume.projector χ d)) x =
        (pkg.secondAmbient.comp _ _ _).mapH₂ x
          (pkg.firstMarking.arrow pkg.secondMarking pkg.unproj.upper a a
            (pkg.firstMarking.liftClass a (pkg.firstVolume.projector χ a))) ∧
      pkg.secondMarking.reduction (pkg.unproj.upper.obj a) (pkg.unproj.upper.obj a)
          (pkg.firstMarking.arrow pkg.secondMarking pkg.unproj.upper a a
            (pkg.firstMarking.liftClass a (pkg.firstVolume.projector χ a))) =
        pkg.secondVolume.projector χ (pkg.unproj.upper.obj a)) :=
  ⟨⟨P.thm_11_1.1, P.thm_11_1_f.1⟩,
   ⟨P.thm_13_1.1, P.scalFin_injective, scalFin_one_ne_zero P⟩,
   fun j => ⟨P.localizedForkUnit_ne_zero j, localizedForkFirstJet_cls_ne_zero P j⟩,
   fun χ => ⟨UnprojectedDiagram.enter_sector_strict pkg.unproj χ, P.sector_strict χ⟩,
   fun a d x χ =>
    ⟨(UnprojectedDiagram.upper_marked_placedVolume_and_projectors pkg.unproj pkg.firstMarking
        pkg.secondMarking pkg.firstVolume pkg.secondVolume pkg.upperTransport a d x).2 χ,
     UnprojectedDiagram.upper_marked_projector_reduction pkg.unproj pkg.firstMarking
       pkg.secondMarking pkg.firstVolume pkg.secondVolume pkg.upperTransport χ a⟩⟩

end TranslatedDiagramVolumePackage

end PageEstimateTheorems

end TranslatedDiagramVolume

/-! ## Section 5: Master Marked-Page Perverse-Estimate Unifying Assembly (All 15 Leaves) -/

section MasterAssembly

/-! ### 5.1 End-to-End Marked Collar + Perverse Heart → Page Estimate Bridge -/

section PerverseCollarPipeline

variable {k : Type} [Field k]

/-- **Perverse-Heart-to-Marked-Collar Bridge**:
starts from a `PageTestGeometry R pt` equipped with a `MarkedCollarGeometryPackage G`, a
`PerverseHeartQuantumPackage` on a page category `P` placed into `G.C`, and a `CellResolution`
for a cap module `Kmod` — proving that:
1. Every simple page label retracts on cohomology from its three-annulus collar test and inherits
   `CohGE`, `CohHLE`, and `HasRelativeBound`;
2. The Lemma X:11.4 map `D.proj` from the bottom quantum layer of the perverse heart has nonzero
   cohomology class and its placed cone over `G.vacuum` belongs to `Series base 0`;
3. Whenever the three-annulus collar parallel tests satisfy `HasRelativeBound 0` and the base
   series modules satisfy `HasRelativeBound d` at shift `d`, BOTH `Kmod` (via `CellResolution`)
   AND the placed Lemma X:11.4 cone (via `PerverseHeartQuantumPackage`) satisfy
   `HasRelativeBound 0`! -/
theorem perverse_collar_page_estimate_bridge {R P : DGCat k} {pt : R.Obj}
    (G : PageTestGeometry R pt)
    (collarPkg : MarkedCollarGeometryPackage G)
    {ι γ : Type} {L : ι → P.Obj} {stack : γ → ι → P.Obj}
    (place : P.DGFunctor G.C) (base : ℤ → R.LeftModule → Prop)
    (heartPkg : PerverseHeartQuantumPackage L stack G.vacuum place base)
    {Kmod : R.LeftModule} (resK : CellResolution G.test Kmod)
    (hcollar : ∀ l : G.Label, (collarPkg.collar.parallelTest l.link l.lift).HasRelativeBound 0)
    (hbase : ∀ d M, base d M → M.HasRelativeBound d) :
    (∀ l : G.Label, (G.test l).HasRelativeBound 0) ∧
    Kmod.HasRelativeBound 0 ∧
    (P.Hom (stack heartPkg.stackGen heartPkg.stackInput) (L heartPkg.targetSimple)).cls
      heartPkg.bottomLayer.proj heartPkg.bottomLayer.proj_closed ≠ 0 ∧
    Series base 0
      (LeftModule.cone (vacuumHomMap G.vacuum heartPkg.placedProj heartPkg.placedProj_closed
        heartPkg.placedProj_deg)) ∧
    (LeftModule.cone (vacuumHomMap G.vacuum heartPkg.placedProj heartPkg.placedProj_closed
      heartPkg.placedProj_deg)).HasRelativeBound 0 := by
  have hlabels := collarPkg.all_labels_hasRelativeBound 0 hcollar
  have hK := collarPkg.cellResolution_hasRelativeBound_of_collar resK hcollar
  have hheart := heartPkg.summary
  exact ⟨hlabels, hK, hheart.2.2.2.2.1, hheart.2.2.2.2.2.1, hheart.2.2.2.2.2.2 hbase⟩

end PerverseCollarPipeline

/-! ### 5.2 Master 15-Leaf Bundled Package & Flagship Assembly Theorems -/

section MasterCertificate

variable {k : Type} [Field k] [CharZero k]
  {G : DerivedGluingTheory k} {p₁ p₂ : ℕ} {K : KnotBarSphere p₁ p₂}
  {pin : MatchedPin k K.bars} {S : VacuumSewing G K pin} {M : PolygonModule S}

/-- **Master 15-Leaf Package (`MarkedPagePerverseEstimateMasterPackage`)**:
bundles all four thematic packages spanning all 15 leaf modules:
1. `collarPkg` (`Geometry`, `MarkedHom`, `MarkedCollar`, `MarkedCollarTest`);
2. `hoopPkg` (`HoopCap`, `HoopReading`, `MarkedCollar`, `MarkedCollarTest`);
3. `heartPkg` (`Heart.Statement`, `Heart.ThroughState`, `Heart.CompositionSeries`,
   `Heart.PerverseSorting`, `Heart.QuantumLayer`, `MarkedHom`);
4. `diagramPkg` (`Page`, `TranslatedBar`, `MarkedTranslation`, `PlacedSheets`). -/
structure MarkedPagePerverseEstimateMasterPackage (P : PageEstimate M)
    {D Pcap Qcap Pheart : DGCat k} {ι γ : Type}
    (L : ι → Pheart.Obj) (stack : γ → ι → Pheart.Obj)
    (place : Pheart.DGFunctor P.pageGeometry.C)
    (base : ℤ → P.R3o.LeftModule → Prop) where
  /-- Section 1 package: placed four-holed page geometry + three-annulus marked collar. -/
  collarPkg : MarkedCollarGeometryPackage P.pageGeometry
  /-- Section 2 package: adjoint cap coend + reflected hoop saddle squares on `collarPkg.collar`. -/
  hoopPkg : ReflectedHoopReadingPackage (D := D) (P := Pcap) (Q := Qcap) collarPkg.collar
  /-- Section 3 package: perverse heart, exact stacking, sorting & bottom quantum layer. -/
  heartPkg : PerverseHeartQuantumPackage L stack P.pageGeometry.vacuum place base
  /-- Section 4 package: unprojected diagram (13.1), translated fork & placed seam-sheet volumes. -/
  diagramPkg : TranslatedDiagramVolumePackage P

/-- **Flagship Master Theorem 1 (`master_marked_collar_hoop_heart_pipeline`)**:
unifies all 11 collar, hoop, geometry, and perverse-heart leaves (`MarkedHom`, `Geometry`,
`MarkedCollar`, `MarkedCollarTest`, `HoopCap`, `HoopReading`, and all 5 `Paper.Heart` leaves)
directly on `P.pageGeometry` for any `MarkedPagePerverseEstimateMasterPackage`. -/
theorem master_marked_collar_hoop_heart_pipeline {P : PageEstimate M}
    {D Pcap Qcap Pheart : DGCat k} {ι γ : Type}
    {L : ι → Pheart.Obj} {stack : γ → ι → Pheart.Obj}
    {place : Pheart.DGFunctor P.pageGeometry.C}
    {base : ℤ → P.R3o.LeftModule → Prop}
    (pkg : MarkedPagePerverseEstimateMasterPackage P (D := D) (Pcap := Pcap) (Qcap := Qcap)
      L stack place base) :
    (∀ l : P.PageLabel, (P.test l).HasRelativeBound 0) ∧
    (∀ (l : P.PageLabel) (N : P.R3o.RightModule) (n : ℤ),
      (barTensor N (pkg.collarPkg.collar.parallelTest l.link l.lift)).CohGE n →
        (barTensor N (P.test l)).CohGE n) ∧
    (∀ (N : P.R3o.RightModule) (n : ℤ),
      (GComplex.cone (testedVacuumMovie pkg.collarPkg.collar.vacuum pkg.hoopPkg.saddlePlace
          pkg.hoopPkg.saddleChain pkg.hoopPkg.saddleClosed pkg.hoopPkg.saddleDeg N)).CohGE n ↔
        (GComplex.cone (testedVacuumMovie P.pageGeometry.vacuum pkg.hoopPkg.markedSaddlePlace
          pkg.hoopPkg.saddleChain pkg.hoopPkg.saddleClosed pkg.hoopPkg.saddleDeg N)).CohGE n) ∧
    (∀ μ, Pheart.InHeart L (L μ)) ∧
    (∀ g μ, Pheart.InHeart L (stack g μ)) ∧
    (Pheart.Hom (stack pkg.heartPkg.stackGen pkg.heartPkg.stackInput)
        (L pkg.heartPkg.targetSimple)).cls
      pkg.heartPkg.bottomLayer.proj pkg.heartPkg.bottomLayer.proj_closed ≠ 0 ∧
    Series base 0
      (LeftModule.cone (vacuumHomMap P.pageGeometry.vacuum pkg.heartPkg.placedProj
        pkg.heartPkg.placedProj_closed pkg.heartPkg.placedProj_deg)) := by
  have hhoop := pkg.hoopPkg.summary
  have hheart := pkg.heartPkg.summary
  exact ⟨P.test_hasRelativeBound,
    fun l N n h => (MarkedPageCollar.label_transfer pkg.collarPkg.collar l
      (pkg.collarPkg.label_empty l)).2.1 N n h,
    fun N n => (hhoop.2 N n).2,
    hheart.2.1, hheart.2.2.1, hheart.2.2.2.2.1, hheart.2.2.2.2.2.1⟩

/-- **Flagship Master Theorem 2 (`master_page_translated_volume_survival`)**:
unifies `Paper.Page`, `TranslatedBar`, `MarkedTranslation`, and `PlacedSheets` into a single
Theorem 11.1 + Theorem 11.1_f + Translated Fork + Placed Sheet Volume + Theorem 13.1 survival
certificate. -/
theorem master_page_translated_volume_survival {P : PageEstimate M}
    (pkg : TranslatedDiagramVolumePackage P) :
    ((P.omit3o.restrictLeft S.Kmod).HasRelativeBound 0 ∧
      (LeftModule.cone ((P.omit3o.restrictLeft S.Kmod).ofElement P.pt3o P.kO3 P.kO3_closed
        P.kO3_deg)).HasRelativeBound 0) ∧
    ((P.omit3f.restrictLeft M.Kf).HasRelativeBound 0 ∧
      (LeftModule.cone ((P.omit3f.restrictLeft M.Kf).ofElement (P.lower.obj P.ptF)
        (M.Kf.elemAt P.lower_pt M.kOf) (M.Kf.elemAt_closed P.lower_pt M.kOf_closed)
        (M.Kf.elemAt_deg P.lower_pt M.kOf_deg))).HasRelativeBound 0) ∧
    (M.Wfin.CohGE 0 ∧ Function.Injective M.scalFin ∧ M.scalFin 1 ≠ 0) ∧
    ((M.sectors.toLeft false).app M.ptf).mapH ((M.Kf.obj M.ptf).cls M.kOf M.kOf_closed) = 0 ∧
    (∀ j : Fin 2, P.omit3f.obj ((P.localizedForkCollar j).obj (M.slotVacuum (incidentSlots j))) =
      M.ptf) ∧
    (∀ (a : pkg.unproj.first.Obj) (χ : Bool),
      pkg.secondMarking.reduction (pkg.unproj.upper.obj a) (pkg.unproj.upper.obj a)
          (pkg.firstMarking.arrow pkg.secondMarking pkg.unproj.upper a a
            (pkg.firstMarking.liftClass a (pkg.firstVolume.projector χ a))) =
        pkg.secondVolume.projector χ (pkg.unproj.upper.obj a)) ∧
    (∀ a : pkg.unproj.first.Obj,
      pkg.firstVolume.projector true a + pkg.firstVolume.projector false a =
        pkg.unproj.first.cohomologyCategory.id a) :=
  ⟨P.thm_11_1, P.thm_11_1_f,
   ⟨P.thm_13_1.1, P.scalFin_injective, scalFin_one_ne_zero P⟩,
   P.kO_plus,
   localizedForkCollar_omit3f_obj P,
   fun a χ => UnprojectedDiagram.upper_marked_projector_reduction pkg.unproj pkg.firstMarking
     pkg.secondMarking pkg.firstVolume pkg.secondVolume pkg.upperTransport χ a,
   fun a => PlacedVolume.projector_add_complement pkg.firstVolume a⟩

/-- **Grand Flagship 15-Leaf Theorem (`master_marked_page_perverse_estimate_assembly`)**:
simultaneously delivers the complete marked-collar/hoop/perverse-heart pipeline, the Figure 2
seam-slot incidence degrees, Theorems 11.1, 11.1_f, and 13.1, translated fork non-boundaries,
and placed seam-sheet projector transport across all 15 unified leaf modules. -/
theorem master_marked_page_perverse_estimate_assembly {P : PageEstimate M}
    {D Pcap Qcap Pheart : DGCat k} {ι γ : Type}
    {L : ι → Pheart.Obj} {stack : γ → ι → Pheart.Obj}
    {place : Pheart.DGFunctor P.pageGeometry.C}
    {base : ℤ → P.R3o.LeftModule → Prop}
    (pkg : MarkedPagePerverseEstimateMasterPackage P (D := D) (Pcap := Pcap) (Qcap := Qcap)
      L stack place base) :
    (∀ i : Fin 8,
      (Finset.univ.filter fun e : Fin 11 =>
        (polygonSlotSeams e).1 = i ∨ (polygonSlotSeams e).2 = i).card =
        if i.val < 6 then 3 else 2) ∧
    (∀ l : P.PageLabel, (P.test l).HasRelativeBound 0) ∧
    (∀ (N : P.R3o.RightModule) (n : ℤ),
      ((testedVacuumMovie pkg.collarPkg.collar.vacuum pkg.hoopPkg.saddlePlace
          pkg.hoopPkg.saddleChain pkg.hoopPkg.saddleClosed pkg.hoopPkg.saddleDeg N).QuasiIso ↔
        (testedVacuumMovie P.pageGeometry.vacuum pkg.hoopPkg.markedSaddlePlace
          pkg.hoopPkg.saddleChain pkg.hoopPkg.saddleClosed pkg.hoopPkg.saddleDeg N).QuasiIso) ∧
      ((GComplex.cone (testedVacuumMovie pkg.collarPkg.collar.vacuum pkg.hoopPkg.saddlePlace
          pkg.hoopPkg.saddleChain pkg.hoopPkg.saddleClosed pkg.hoopPkg.saddleDeg N)).CohGE n ↔
        (GComplex.cone (testedVacuumMovie P.pageGeometry.vacuum pkg.hoopPkg.markedSaddlePlace
          pkg.hoopPkg.saddleChain pkg.hoopPkg.saddleClosed pkg.hoopPkg.saddleDeg N)).CohGE n)) ∧
    ((Pheart.Hom (stack pkg.heartPkg.stackGen pkg.heartPkg.stackInput)
        (L pkg.heartPkg.targetSimple)).cls
      pkg.heartPkg.bottomLayer.proj pkg.heartPkg.bottomLayer.proj_closed ≠ 0 ∧
      Series base 0
        (LeftModule.cone (vacuumHomMap P.pageGeometry.vacuum pkg.heartPkg.placedProj
          pkg.heartPkg.placedProj_closed pkg.heartPkg.placedProj_deg))) ∧
    ((P.omit3o.restrictLeft S.Kmod).HasRelativeBound 0 ∧
      (P.omit3f.restrictLeft M.Kf).HasRelativeBound 0 ∧
      M.Wfin.CohGE 0 ∧ Function.Injective M.scalFin ∧ M.scalFin 1 ≠ 0) ∧
    (∀ (a : pkg.diagramPkg.unproj.first.Obj) (d : pkg.diagramPkg.unproj.second.Obj)
      (x : (pkg.diagramPkg.secondAmbient.Hom
        (pkg.diagramPkg.secondMarking.incl.obj (pkg.diagramPkg.unproj.upper.obj a))
        (pkg.diagramPkg.secondMarking.incl.obj d)).H) (χ : Bool),
      (pkg.diagramPkg.secondAmbient.comp _ _ _).mapH₂
          (pkg.diagramPkg.secondMarking.liftClass d (pkg.diagramPkg.secondVolume.projector χ d)) x =
        (pkg.diagramPkg.secondAmbient.comp _ _ _).mapH₂ x
          (pkg.diagramPkg.firstMarking.arrow pkg.diagramPkg.secondMarking
            pkg.diagramPkg.unproj.upper a a
            (pkg.diagramPkg.firstMarking.liftClass a
              (pkg.diagramPkg.firstVolume.projector χ a)))) := by
  have h1 := master_marked_collar_hoop_heart_pipeline pkg
  have h2 := pkg.hoopPkg.summary
  have h3 := pkg.diagramPkg.summary
  exact ⟨polygonSlotSeams_incidence_degrees.1,
    h1.1,
    h2.2,
    ⟨h1.2.2.2.2.2.1, h1.2.2.2.2.2.2⟩,
    ⟨h3.1.1, h3.1.2, h3.2.1.1, h3.2.1.2.1, h3.2.1.2.2⟩,
    fun a d x χ => (h3.2.2.2.2 a d x χ).1⟩

end MasterCertificate

end MasterAssembly

end ExoticS4.PageEstimate.MarkedPagePerverseEstimateAssembly
