import ExoticS4.Paper.Manifold.SatelliteSmoothCuffParam
import TauCeti.Geometry.Manifold.TubularNeighborhood.Riemannian.Coordinates
import TauCeti.Geometry.Manifold.VectorBundle.Section.LineTrivialization
import TauCeti.Geometry.Manifold.VectorBundle.Section.Nonvanishing
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Existence
import TauCeti.Topology.VectorBundle.SphereBundle.Orientation
import TauCeti.Topology.Homotopy.HomotopyEquiv.Basic

/-!
# A smooth annular neighborhood of the marked external cuff

The two sides of the physical chord slab distinguish the components of the
punctured normal line bundle. A nowhere-zero smooth section trivializes this
line bundle over the marked circle.
-/

open TauCeti Set Topology TopologicalSpace Manifold Function Bundle Filter
open scoped unitInterval Manifold ContDiff ContinuousMap

noncomputable section

namespace ExoticS4.KnotBar.Satellite.MarkedSatellite.CornerRounding
open BarAtlas DrilledTube SeparatingSlit

private theorem not_connected_punctured {A B N Y : Type} [TopologicalSpace A] [TopologicalSpace N]
    [TopologicalSpace Y] (a : A) (s : B → Y) {U W : Opens N} (hWU : W ≤ U)
    (b : (A × ℝ) ≃ₜ U) (e : Y ≃ₜ W)
    (hcore : range (fun x ↦ (e (s x)).val) = range (fun x ↦ (b (x,0)).val)) :
    ¬ ConnectedSpace ((range s)ᶜ : Set Y) := by
  intro hc
  let k (y : Y) : U := ⟨(e y).val,hWU (e y).property⟩
  have hk : Continuous k := (continuous_subtypeVal.comp e.continuous).subtype_mk _
  let F (z : ↥((range s)ᶜ : Set Y)) : ℝ := (b.symm (k z.val)).2
  have hF : Continuous F := continuous_snd.comp (b.symm.continuous.comp (hk.comp continuous_subtypeVal))
  have hz (y : Y) : (b.symm (k y)).2 = 0 ↔ y ∈ range s := by
    constructor
    · intro hy
      have hy' : (e y).val ∈ range (fun x ↦ (b (x,0)).val) := by
        refine ⟨(b.symm (k y)).1,?_⟩
        have hpair : ((b.symm (k y)).1,0) = b.symm (k y) := Prod.ext rfl hy.symm
        exact congrArg Subtype.val ((congrArg b hpair).trans (b.apply_symm_apply _))
      rw [← hcore] at hy'
      obtain ⟨x,hx⟩ := hy'
      exact ⟨x,e.injective (Subtype.ext hx)⟩
    · rintro ⟨x,rfl⟩
      have hx : (e (s x)).val ∈ range (fun x ↦ (b (x,0)).val) :=
        hcore ▸ mem_range_self x
      obtain ⟨v,hv⟩ := hx
      have hb : b (v,0) = k (s x) := Subtype.ext hv
      rw [←hb,b.symm_apply_apply]
  have hzero : (b (a,0)).val ∈ W := by
    have hh : (b (a,0)).val ∈ range (fun x ↦ (e (s x)).val) := hcore.symm ▸ mem_range_self a
    obtain ⟨x,hx⟩ := hh
    exact hx ▸ (e (s x)).property
  have hnear : ∀ᶠ t : ℝ in 𝓝 0, (b (a,t)).val ∈ W :=
    (continuous_subtypeVal.comp (b.continuous.comp (continuous_const.prodMk continuous_id))).continuousAt
      (W.isOpen.mem_nhds hzero)
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp hnear
  have hit {t : ℝ} (ht : |t| < ε) (hnt : t ≠ 0) : ∃ z, F z = t := by
    have hw : (b (a,t)).val ∈ W := hball (by simpa [Real.dist_eq] using ht)
    let y := e.symm ⟨(b (a,t)).val,hw⟩
    have hy : k y = b (a,t) := Subtype.ext (congrArg (fun w : W ↦ w.val) (e.apply_symm_apply _))
    have hf : (b.symm (k y)).2 = t := by rw [hy,b.symm_apply_apply]
    exact ⟨⟨y,fun h ↦ hnt (hf.symm.trans ((hz y).mpr h))⟩,hf⟩
  have hp : |ε/2| < ε := by rw [abs_of_pos (by positivity)]; linarith
  obtain ⟨x,hx⟩ := hit (t := -(ε/2)) (by simpa using hp) (by linarith)
  obtain ⟨y,hy⟩ := hit hp (by positivity)
  have h' := isPreconnected_univ.intermediate_value (mem_univ x) (mem_univ y) hF.continuousOn
  obtain ⟨z,-,hz'⟩ := h' (show (0:ℝ) ∈ Icc (F x) (F y) by rw [hx,hy]; constructor <;> linarith)
  exact z.property ((hz z.val).mp hz')

private theorem cast_mk {B F : Type} {E : B → Type} (p : TotalSpace F E) {x : B} (h : p.proj = x) :
    TotalSpace.mk' F x (h ▸ p.snd) = p := by subst x; rfl

private theorem smooth_line_collar {N : Type} [TopologicalSpace N] [T2Space N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) N] [IsManifold (𝓡 2) ∞ N]
    [SigmaCompactSpace N] [SecondCountableTopology N]
    (f : SmoothEmbedding (𝓡 1) (𝓡 2) ∞ Circle N)
    (U : Opens N) (b : (Circle × ℝ) ≃ₜ U)
    (hcore : range f = range (fun x ↦ (b (x,0)).val)) {O : Set N}
    (hO : IsOpen O) (hfO : range f ⊆ O) :
    ∃ W : Opens N, (W : Set N) ⊆ O ∧ W ≤ U ∧
      ∃ c : (Circle × ℝ) ≃ₘ⟮(𝓡 1).prod 𝓘(ℝ),𝓡 2⟯ W, ∀ x, (c (x,0)).val = f x := by
  let V := EuclideanSpace ℝ (Fin 2)
  obtain ⟨g⟩ := nonempty_contMDiffRiemannianMetric (IB := 𝓡 2) (n := ⊤) (F := V)
    (E := fun y : N ↦ TangentSpace (𝓡 2) y)
  let : RiemannianBundle (fun y : N ↦ TangentSpace (𝓡 2) y) := ⟨g.toRiemannianMetric⟩
  let : IsContMDiffRiemannianBundle (𝓡 2) ∞ V (fun y : N ↦ TangentSpace (𝓡 2) y) :=
    Bundle.instIsContMDiffRiemannianBundle g
  let hn : (∞ : ℕ∞ω) ≠ 0 := by simp
  have hd : Module.finrank ℝ ℝ = Module.finrank ℝ V - Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)) := by simp [V]
  let ν (x : Circle) := f.isImmersion.NormalSpace x hn
  let := f.normalSpaceFiberBundle hn hd
  let := f.normalSpaceVectorBundle hn hd
  let := f.normalSpaceContMDiffVectorBundle (m := ∞) hn (by simp) hd
  let : RiemannianBundle ν := ⟨f.normalRiemannianMetric hn⟩
  let : ∀ x, NormedAddCommGroup (ν x) := fun x ↦ inferInstance
  let : ∀ x, InnerProductSpace ℝ (ν x) := fun x ↦ inferInstance
  let := f.isContMDiffRiemannianBundle_normalRiemannianMetric (m := ∞) hn (by simp) hd
  let : IsContinuousRiemannianBundle ℝ ν :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓡 1) (n := ∞)
  have hfU : range f ⊆ U := hcore ▸ fun _ ⟨x,hx⟩ ↦ hx ▸ (b (x,0)).property
  obtain ⟨W,hW,Φ,hΦ⟩ := f.exists_diffeomorph_normalBundle_riemannian_subset hd (U.isOpen.inter hO)
    (subset_inter hfU hfO)
  have hWU : W ≤ U := fun _ h ↦ (hW h).1
  have hΦc : range (fun x ↦ (Φ (zeroSection ℝ ν x)).val) = range (fun x ↦ (b (x,0)).val) := by
    exact (congrArg range (funext hΦ)).trans hcore
  have hdis : ¬ ConnectedSpace (zeroSectionCompl ℝ ν) := by
    rw [zeroSectionCompl_eq_compl_range]
    exact not_connected_punctured (1:Circle) (zeroSection ℝ ν) hWU b Φ.toHomeomorph hΦc
  have hnorm : Continuous (fun v : TotalSpace ℝ ν ↦ ‖v.snd‖) := continuous_norm_bundle ℝ ν
  let retract : sphereBundle ℝ ν ≃ₕ zeroSectionCompl ℝ ν := gaugeSphereBundleHomotopyEquiv (isFiberGauge_norm hnorm)
  have hs : ¬ ConnectedSpace (sphereBundle ℝ ν) := fun h ↦ hdis (retract.connectedSpace_iff.mp h)
  have ho := (nonempty_vectorBundleOrientation_iff_not_connectedSpace_sphereBundle hnorm (Module.finrank_self ℝ)).mpr hs
  obtain ⟨sec,hsec,hπ⟩ := (nonempty_vectorBundleOrientation_iff_exists_section_sphereBundle hnorm (Module.finrank_self ℝ)).mp ho
  let u (x : Circle) : ν x := (show (sec x).val.proj = x from hπ x) ▸ (sec x).val.snd
  have hu (x) : TotalSpace.mk' ℝ x (u x) = (sec x).val := cast_mk _ (hπ x)
  have hc : Continuous (fun x ↦ TotalSpace.mk' ℝ x (u x)) := (continuous_subtypeVal.comp hsec).congr (fun x ↦ (hu x).symm)
  have hne (x) : u x ≠ 0 := by
    intro hz
    have hh : (sec x).val ∈ zeroSectionCompl ℝ ν := snd_ne_zero_of_mem_sphereBundle (sec x).property
    rw [zeroSectionCompl_eq_compl_range] at hh
    exact hh ⟨x,by rw [←hu x,hz]; rfl⟩
  obtain ⟨v,hv⟩ := exists_contMDiffSection_forall_ne_zero_of_continuous («I» := 𝓡 1) (n := ⊤) hc hne
  let d := VectorBundle.lineSectionDiffeomorph (𝕜' := ℝ) (Module.finrank_self ℝ) v.contMDiff hv
  let c := ((Trivial.diffeomorphProd (𝓡 1) Circle ℝ ∞).symm.trans d).trans Φ
  refine ⟨W,(fun _ h ↦ (hW h).2),hWU,c,fun x ↦ ?_⟩
  change (Φ (d ((Trivial.diffeomorphProd (𝓡 1) Circle ℝ ∞).symm (x,0)))).val = f x
  rw [Trivial.diffeomorphProd_symm_apply]
  change (Φ (VectorBundle.lineSectionDiffeomorph _ _ _ _)).val = f x
  rw [VectorBundle.lineSectionDiffeomorph_apply]
  simp only [zero_smul]
  exact hΦ x

private abbrev boundaryTransport (p : ℕ) (hp : Odd p) (n : ℤ) :=
  (physicalAmbient p hp n 1).trans (physicalBoundary p hp).symm

/-- The rounded image of the physical chord slab on the intrinsic boundary. -/
def roundedSlitSlab (p : ℕ) (hp : Odd p) (n : ℤ) : Opens ((𝓡∂ 3).boundary (Bar p hp)) :=
  ⟨boundaryTransport p hp n '' (slitSlab p hp n : Set _),
   (boundaryTransport p hp n).isOpenMap _ (slitSlab p hp n).isOpen⟩

private def roundedSlabChart (p : ℕ) (hp : Odd p) (n : ℤ) :
    (Circle × ℝ) ≃ₜ roundedSlitSlab p hp n :=
  (slitSlabHomeomorph p hp n).trans ((boundaryTransport p hp n).image _)

private theorem slab_zero_range (p : ℕ) (hp : Odd p) (n : ℤ) :
    smoothCuffSet p hp n = range (fun z : Circle ↦ (roundedSlabChart p hp n (z,0)).val) := by
  ext x
  let y := (boundaryTransport p hp n).symm x
  have he : boundaryTransport p hp n y = x := (boundaryTransport p hp n).apply_symm_apply x
  have hx : physicalBar p hp x.val = (physicalAmbient p hp n 1 y).val := by
    change ((physicalBoundary p hp x).val) = _
    exact congrArg Subtype.val ((physicalAmbient p hp n 1).apply_symm_apply _).symm
  have hzero (z : Circle) : (roundedSlabChart p hp n (z,0)).val =
      boundaryTransport p hp n (slitCollar p hp n (z,0)) := rfl
  change physicalBar p hp x.val ∈ range (roundedCuff p hp n 1) ↔ _
  rw [hx,mem_roundedCuff_iff]
  constructor
  · rintro ⟨z,hz⟩
    exact ⟨z,(hzero z).trans ((congrArg (boundaryTransport p hp n)
      (Subtype.ext ((slitCollar_zero p hp n z).trans hz))).trans he)⟩
  · rintro ⟨z,hz⟩
    change (roundedSlabChart p hp n (z,0)).val = x at hz
    rw [hzero] at hz
    have hh := (boundaryTransport p hp n).injective (hz.trans he.symm)
    exact ⟨z,(slitCollar_zero p hp n z).symm.trans (congrArg Subtype.val hh)⟩

/-- The compact bar atlas in the successor dimension of the cuff neighborhood. -/
local instance annularCuffCharts (p : ℕ) (hp : Odd p) : ChartedSpace (EuclideanHalfSpace (2+1)) (Bar p hp) :=
  barChartedSpace p hp
local instance annularCuffBarManifold (p : ℕ) (hp : Odd p) : IsManifold (𝓡∂ (2+1)) ∞ (Bar p hp) :=
  barIsManifold p hp
local instance annularCuffBoundaryManifold (p : ℕ) (hp : Odd p) :
    IsManifold (𝓡 2) ∞ ↥((𝓡∂ 3).boundary (Bar p hp)) := isManifold_boundary (n := 2) (k := ∞) (Bar p hp)

/-- Any smooth parametrization of the external cuff extends pointwise to a smooth full cylinder.
Its image can be confined to any prescribed open neighborhood inside the physical rounded slit slab. -/
theorem exists_smooth_externalCollar_of_range (p : ℕ) (hp : Odd p) (n : ℤ)
    (f : C(Circle,(𝓡∂ 3).boundary (Bar p hp))) (hs : IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ f)
    (hr : range f = smoothCuffSet p hp n) {O : Set ((𝓡∂ 3).boundary (Bar p hp))}
    (hO : IsOpen O) (hc : smoothCuffSet p hp n ⊆ O) :
    ∃ W : Opens ((𝓡∂ 3).boundary (Bar p hp)), (W : Set _) ⊆ O ∧ W ≤ roundedSlitSlab p hp n ∧
      ∃ c : (Circle × ℝ) ≃ₘ⟮(𝓡 1).prod 𝓘(ℝ),𝓡 2⟯ W, ∀ z, (c (z,0)).val = f z := by
  let : CompactSpace ((𝓡∂ 3).boundary (Bar p hp)) :=
    isCompact_iff_compactSpace.mp ((𝓡∂ 3).isClosed_boundary (M := Bar p hp) (n := ∞) (by simp)).isCompact
  let : SecondCountableTopology ((𝓡∂ 3).boundary (Bar p hp)) :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 2)) _
  let F : SmoothEmbedding (𝓡 1) (𝓡 2) ∞ Circle ((𝓡∂ 3).boundary (Bar p hp)) := ⟨⟨f,hs.contMDiff⟩,hs⟩
  exact smooth_line_collar F (roundedSlitSlab p hp n) (roundedSlabChart p hp n) (hr.trans (slab_zero_range p hp n)) hO (hr ▸ hc)

/-- The oriented physical external cuff has a smooth open annulus in the original compact bar
boundary. Its central traversal is homotopic to the marked rounded perimeter relative to its basepoint. -/
theorem exists_smooth_externalCollar (p : ℕ) (hp : Odd p) (n : ℤ)
    {O : Set ((𝓡∂ 3).boundary (Bar p hp))} (hO : IsOpen O) (hc : smoothCuffSet p hp n ⊆ O) :
    ∃ (W : Opens ((𝓡∂ 3).boundary (Bar p hp)))
      (c : (Circle × ℝ) ≃ₘ⟮(𝓡 1).prod 𝓘(ℝ),𝓡 2⟯ W),
      (W : Set _) ⊆ O ∧ W ≤ roundedSlitSlab p hp n ∧
      ∃ f : C(Circle,(𝓡∂ 3).boundary (Bar p hp)), (∀ z, (c (z,0)).val = f z) ∧
        range f = smoothCuffSet p hp n ∧ f 1 = (roundedCuffHomeomorph p hp n 1).val ∧
        f.HomotopicRel ((ContinuousMap.subtypeVal _).comp (roundedCuffHomeomorph p hp n).toContinuousMap) {1} := by
  obtain ⟨f,hs,hr,hbase,hclass⟩ := exists_smoothParam_roundedCuff p hp n
  obtain ⟨W,hW,hu,c,hzero⟩ := exists_smooth_externalCollar_of_range p hp n f hs hr hO hc
  exact ⟨W,c,hW,hu,f,hzero,hr,hbase,hclass⟩

end ExoticS4.KnotBar.Satellite.MarkedSatellite.CornerRounding
