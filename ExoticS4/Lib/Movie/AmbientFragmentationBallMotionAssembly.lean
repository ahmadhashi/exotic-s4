/-
Unified pure-library assembly for GM.6a ambient fragmentation, ball-supported
filling motions, collared ball charts, coordinate extensions, local disc factors,
Lipschitz-small displacement interpolations, quantitative C¹ cutoffs, uniform
time-chart subdivisions, smooth residual families, and finite-cover spatial
fragmentation (Paper F l.587–601, 700–701).
-/
module

public import ExoticS4.Lib.Movie.Motion
public import ExoticS4.Lib.Movie.DiscPlacement
public import ExoticS4.Lib.Movie.Fragmentation
public import ExoticS4.Lib.Movie.BallCharts
public import ExoticS4.Lib.Movie.BallChartMotion
public import ExoticS4.Lib.Movie.LocalFactors
public import ExoticS4.Lib.Movie.SmallDisplacement
public import ExoticS4.Lib.Movie.CutoffFactors
public import ExoticS4.Lib.Movie.TimeSubdivision
public import ExoticS4.Lib.Movie.TimeCharts
public import ExoticS4.Lib.Movie.ResidualFamilies
public import ExoticS4.Lib.Movie.ResidualStep
public import ExoticS4.Lib.Movie.FiniteFragmentation
public import ExoticS4.Lib.Movie.FragmentationCover
public import ExoticS4.Lib.Movie.AmbientFragmentation

/-!
# Ambient Fragmentation & Ball Motion Unifying Assembly

This pure-library assembly unifies fifteen `ExoticS4.Lib.Movie.*` leaves into
five cohesive geometric, analytic, and differential-topological packages
realizing the complete GM.6a spatial-fragmentation pipeline (Paper F l.587–601,
700–701): factoring smooth ambient isotopies of fillings into finite ordered
sequences of ball-supported motions with exact transport of links, dependent
labels, collared charts, and framed surface germs.

1. **Section 1 — Ambient Motion Groupoid, Supported-Factor Algebra & Disc
   Placement Transport:**
   Unifies `Motion`, `Fragmentation`, and `DiscPlacement`. Establishes the
   groupoid laws of `RealizesMotion` (`refl`, `symm`, `trans`), endpoint
   extensionality and invertibility of `move`, symmetry and isotopy soundness of
   `BallSupportedChange`, the full algebra of `SupportedMotion` lists (identity,
   inversion, diffeomorphism pushforward, list reversal, intermediate filling
   traces, exterior fixation), and bundled `DiscPlacementData` /
   `DiscPlacementMotionPackage` transport adapters.

2. **Section 2 — Collared Ball Charts, Coordinate Motion Extensions & Relative
   Local Disc Factors:**
   Unifies `BallCharts`, `BallChartMotion`, and `LocalFactors`. Packages global
   oriented source embeddings (`SourceEmbeddingPackage`), canonical ball-chart
   existence on closed four-manifolds, pairwise disjoint source covers for
   filling balls, coordinate motion extension through parametrized ball charts
   (`BallChartExtensionPackage`) directly into `SupportedMotion` and
   `BallSupportedChange`, disjoint multi-region local disc factor assembly, and
   regular ambient zero-level avoidance for smooth height functions.

3. **Section 3 — Lipschitz-Small Displacements, Quantitative C¹ Cutoffs, Time
   Subdivision & Chartwise C¹ Control:**
   Unifies `SmallDisplacement`, `CutoffFactors`, `TimeSubdivision`, and
   `TimeCharts`. Establishes the algebraic and support invariants of
   `smallDisplacementMotion`, derivative-bound displacement factor packages,
   quantitative `C¹` cutoff thresholds (`CutoffThresholdPackage`,
   `CutoffFactorPackage`) with multi-step left-residual recovery, exact cocycle
   and fixed-point laws of `timeIncrement` and `timeComposite`, uniform `C⁰` and
   `C¹` finite monotone time subdivisions (`TimeSubdivisionPackage`,
   `ChartSubdivisionPackage`), and the cross-leaf bridge turning chartwise `C¹`
   time subdivisions directly into step-by-step cutoff `SupportedMotion`
   factors.

4. **Section 4 — Smooth Residual Families, Spatial Induction, Core Covers &
   Subordinate Ambient Fragmentation:**
   Unifies `ResidualFamilies`, `ResidualStep`, `FiniteFragmentation`,
   `FragmentationCover`, and `AmbientFragmentation`. Packages `globalDiscChart`
   and `discCoordinate` calculus, smooth stationary residual families
   (`SmoothResidualFamily`), single-step smooth residual extraction
   (`ResidualStepPackage`), finite-cover spatial induction
   (`FiniteResidualInductionPackage`, `NearStationaryFactorizationPackage`),
   subordinate plateau-core covers (`FragmentationCoverData`), real-parameter
   retiming (`RealQuotientFamilyPackage`), the strengthened open-cover-
   subordinate fragmentation theorem (`exists_supported_factorization_subordinate`),
   and the unconditional GM.6a filling equivalence
   `F.Isotopic G ↔ Relation.EqvGen BallSupportedChange F G`.

5. **Section 5 — Master Ambient Fragmentation & Ball Motion Unifying Assembly:**
   Combines all fifteen leaf modules into top-level bundled suites
   (`FillingMotionAndDiscSuite`, `LocalCutoffAndTimeChartSuite`,
   `SpatialResidualAndCoverSuite`, `MasterAmbientFragmentationBallMotionBundle`)
   and four flagship cross-leaf synthesis theorems culminating in the
   unconditional fifteen-leaf unification theorem on every closed oriented
   smooth four-manifold.
-/

@[expose] public noncomputable section

namespace ExoticS4.Lib.Movie.AmbientFragmentationBallMotionAssembly

open Filter Function Metric Set TauCeti Topology unitInterval
open ExoticS4 ExoticS4.Movie
open scoped ContDiff Manifold NNReal Topology Uniformity

/-! ### Section 1: Ambient Motion Groupoid, Supported-Factor Algebra & Disc Placements -/

section MotionAndFragmentationAlgebra

/-! #### 1.1 Groupoid structure of `RealizesMotion` and `BallSupportedChange` -/

section GeneralManifoldMotion

variable {X : Type} [TopologicalSpace X] [ChartedSpace E4 X] [IsManifold (𝓡 4) ∞ X]
  {H : FramedLink → Type} {o : TauCeti.Manifold.Orientation (𝓡 4) X (Fin 4)}
  {c : SurfaceData X}

/-- `RealizesMotion` coincides definitionally with `Filling.IsotopicAlong`. -/
theorem realizesMotion_iff_isotopicAlong (F G : Filling H X o c)
    (Φ : Diffeotopy (𝓡 4) ∞ X) (e : Fin F.n ≃ Fin G.n) :
    RealizesMotion F G Φ e ↔ F.IsotopicAlong G Φ e :=
  Iff.rfl

/-- The stationary identity diffeotopy realizes the self-isotopy of any filling. -/
theorem realizesMotion_refl (F : Filling H X o c) :
    RealizesMotion F F (Diffeotopy.refl (𝓡 4) ∞ X) (Equiv.refl _) := by
  refine ⟨⟨∅, isCompact_empty, fun t x _ => Diffeotopy.refl_apply (t, x)⟩,
    fun _ => rfl, ?_, ?_, ?_⟩
  · intro i
    exact Eventually.of_forall fun y => by
      simp [Diffeotopy.final_refl]
  · simp [Diffeotopy.final_refl]
  · exact Eventually.of_forall fun x => by
      simp [Diffeotopy.final_refl]

/-- Reversing an ambient motion realizes the inverse filling isotopy with the
same compact support certificate. -/
theorem realizesMotion_symm {F G : Filling H X o c} {Φ : Diffeotopy (𝓡 4) ∞ X}
    {e : Fin F.n ≃ Fin G.n} (h : RealizesMotion F G Φ e) :
    RealizesMotion G F Φ.symm e.symm := by
  obtain ⟨⟨K, hK, hfix⟩, htag, hchart, hcarr, hf⟩ := h
  refine ⟨⟨K, hK, fun t x hx => Φ.symm_apply_eq_self_iff.mpr (hfix t x hx)⟩, ?_, ?_, ?_, ?_⟩
  · intro j
    simpa only [Equiv.apply_symm_apply] using (htag (e.symm j)).symm
  · intro j
    refine (hchart (e.symm j)).mono fun y hy => ?_
    rw [Equiv.apply_symm_apply] at hy
    rw [hy, Diffeotopy.final_symm, Diffeomorph.symm_apply_apply]
  · rw [hcarr, Diffeotopy.final_symm, ← Set.image_comp]
    have hcomp : (⇑Φ.final.symm ∘ ⇑Φ.final : X → X) = id := by
      funext x
      exact Φ.final.symm_apply_apply x
    rw [hcomp, Set.image_id]
  · have hf' := eventually_nhdsSet_image_symm Φ.final.toHomeomorph hf
    have hset : (⇑Φ.final.toHomeomorph '' F.surface.carrier) = G.surface.carrier := hcarr.symm
    rw [hset] at hf'
    refine hf'.mono fun x hx => ?_
    have h1 : Φ.final (Φ.final.symm x) = x := Φ.final.apply_symm_apply x
    rw [Diffeotopy.final_symm]
    simpa only [Diffeomorph.coe_toHomeomorph_symm, h1] using hx.symm

/-- Composing two ambient motions realizes the composite filling isotopy with
compact support contained in the union of the two compact supports. -/
theorem realizesMotion_trans {F G K : Filling H X o c}
    {Φ Ψ : Diffeotopy (𝓡 4) ∞ X} {e₁ : Fin F.n ≃ Fin G.n} {e₂ : Fin G.n ≃ Fin K.n}
    (h₁ : RealizesMotion F G Φ e₁) (h₂ : RealizesMotion G K Ψ e₂) :
    RealizesMotion F K (Φ.trans Ψ) (e₁.trans e₂) := by
  obtain ⟨⟨C₁, hC₁, hfix₁⟩, htag₁, hchart₁, hcarr₁, hf₁⟩ := h₁
  obtain ⟨⟨C₂, hC₂, hfix₂⟩, htag₂, hchart₂, hcarr₂, hf₂⟩ := h₂
  refine ⟨⟨C₁ ∪ C₂, hC₁.union hC₂, fun t x hx => ?_⟩, ?_, ?_, ?_, ?_⟩
  · rw [Diffeotopy.trans_apply, hfix₁ t x (fun h => hx (Or.inl h)),
      hfix₂ t x (fun h => hx (Or.inr h))]
  · intro i
    exact (htag₂ (e₁ i)).trans (htag₁ i)
  · intro i
    refine (hchart₁ i).and (hchart₂ (e₁ i)) |>.mono fun y ⟨hy₁, hy₂⟩ => ?_
    simp only [Equiv.trans_apply, Diffeotopy.final_trans, Diffeomorph.coe_trans, comp_apply]
    exact hy₂.trans (congrArg Ψ.final hy₁)
  · rw [hcarr₂, hcarr₁, ← Set.image_comp]
    simp only [Diffeotopy.final_trans, Diffeomorph.coe_trans]
  · have hf₂' := eventually_nhdsSet_image_symm Φ.final.symm.toHomeomorph (hcarr₁ ▸ hf₂)
    have hpre : (Φ.final.symm.toHomeomorph '' (Φ.final '' F.surface.carrier)) =
        F.surface.carrier := by
      rw [← Set.image_comp]
      have hcomp : (⇑Φ.final.symm.toHomeomorph ∘ ⇑Φ.final : X → X) = id := by
        funext x
        exact Φ.final.symm_apply_apply x
      rw [hcomp, Set.image_id]
    rw [hpre] at hf₂'
    refine (hf₁.and hf₂').mono fun x ⟨hx₁, hx₂⟩ => ?_
    simp only [Diffeotopy.final_trans, Diffeomorph.coe_trans, comp_apply]
    have hsymm : Φ.final.symm.toHomeomorph.symm x = Φ.final x := rfl
    rw [hsymm] at hx₂
    exact hx₂.trans hx₁

/-- Filling isotopy is reflexive. -/
theorem filling_isotopic_refl (F : Filling H X o c) : F.Isotopic F :=
  (realizesMotion_refl F).isotopic

/-- Filling isotopy is symmetric. -/
theorem filling_isotopic_symm {F G : Filling H X o c} (h : F.Isotopic G) : G.Isotopic F :=
  let ⟨_, _, hR⟩ := h
  (realizesMotion_symm hR).isotopic

/-- Filling isotopy is transitive. -/
theorem filling_isotopic_trans {F G K : Filling H X o c}
    (h₁ : F.Isotopic G) (h₂ : G.Isotopic K) : F.Isotopic K :=
  let ⟨_, _, hR₁⟩ := h₁
  let ⟨_, _, hR₂⟩ := h₂
  (realizesMotion_trans hR₁ hR₂).isotopic

/-- Every `BallSupportedChange` forgets to a genuine `Filling.Isotopic` relation. -/
theorem ballSupportedChange_isotopic {F G : Filling H X o c}
    (h : BallSupportedChange F G) : F.Isotopic G :=
  let ⟨_, _, _, _, hR, _⟩ := h
  hR.isotopic

/-- `BallSupportedChange` is symmetric using the exact same oriented ball chart
and the inverse diffeotopy. -/
theorem ballSupportedChange_symm {F G : Filling H X o c}
    (h : BallSupportedChange F G) : BallSupportedChange G F := by
  obtain ⟨β, hβ, Φ, e, hR, hsupp⟩ := h
  exact ⟨β, hβ, Φ.symm, e.symm, realizesMotion_symm hR,
    fun t x hx => Φ.symm_apply_eq_self_iff.mpr (hsupp t x hx)⟩

/-- Given any oriented ball chart, `BallSupportedChange` is reflexive. -/
theorem ballSupportedChange_refl {β : E4 → X} (hβ : IsBallChart o β)
    (F : Filling H X o c) : BallSupportedChange F F :=
  ⟨β, hβ, Diffeotopy.refl (𝓡 4) ∞ X, Equiv.refl _, realizesMotion_refl F,
    fun t x _ => Diffeotopy.refl_apply (t, x)⟩

/-- Any equivalence-relation chain of ball-supported changes yields a genuine
filling isotopy. -/
theorem eqvGen_ballSupportedChange_isotopic {F G : Filling H X o c}
    (h : Relation.EqvGen BallSupportedChange F G) : F.Isotopic G := by
  induction h with
  | rel _ _ hr => exact ballSupportedChange_isotopic hr
  | refl _ => exact filling_isotopic_refl _
  | symm _ _ _ ih => exact filling_isotopic_symm ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact filling_isotopic_trans ih₁ ih₂

/-- Pushing a `RealizesMotion` relation forward along an orientation-preserving
diffeomorphism preserves exact ambient realization. -/
theorem realizesMotion_map_diffeomorph {Y : Type} [TopologicalSpace Y]
    [ChartedSpace E4 Y] [IsManifold (𝓡 4) ∞ Y]
    {o' : TauCeti.Manifold.Orientation (𝓡 4) Y (Fin 4)} {c' : SurfaceData Y}
    {F G : Filling H X o c} {Φ : Diffeotopy (𝓡 4) ∞ X} {e : Fin F.n ≃ Fin G.n}
    (h : RealizesMotion F G Φ e) (φ : X ≃ₘ⟮𝓡 4, 𝓡 4⟯ Y)
    (hφ : ∀ x, TauCeti.Manifold.Orientation.IsOrientationPreservingAt o o' φ x)
    (hc : c'.IsMapOf φ.toEquiv c) :
    RealizesMotion (F.map φ hφ hc) (G.map φ hφ hc) (Φ.transDiffeomorph φ) e :=
  Filling.IsotopicAlong.map hφ hc h

/-- Pushing a `BallSupportedChange` forward along an orientation-preserving
diffeomorphism yields a `BallSupportedChange` in the pushed-forward ball chart. -/
theorem ballSupportedChange_map_diffeomorph {Y : Type} [TopologicalSpace Y]
    [ChartedSpace E4 Y] [IsManifold (𝓡 4) ∞ Y]
    {o' : TauCeti.Manifold.Orientation (𝓡 4) Y (Fin 4)} {c' : SurfaceData Y}
    {F G : Filling H X o c} (h : BallSupportedChange F G)
    (φ : X ≃ₘ⟮𝓡 4, 𝓡 4⟯ Y)
    (hφ : ∀ x, TauCeti.Manifold.Orientation.IsOrientationPreservingAt o o' φ x)
    (hc : c'.IsMapOf φ.toEquiv c) :
    BallSupportedChange (F.map φ hφ hc) (G.map φ hφ hc) := by
  obtain ⟨β, hβ, Φ, e, hR, hsupp⟩ := h
  refine ⟨φ ∘ β, hβ.comp_diffeomorph φ hφ, Φ.transDiffeomorph φ, e,
    realizesMotion_map_diffeomorph hR φ hφ hc, ?_⟩
  intro t y hy
  have hnot : φ.symm y ∉ β '' ball (0 : E4) 1 := by
    rintro ⟨z, hz, hzy⟩
    apply hy
    refine ⟨z, hz, ?_⟩
    simp only [comp_apply, hzy, Diffeomorph.apply_symm_apply]
  simp only [Diffeotopy.transDiffeomorph_apply, hsupp t (φ.symm y) hnot,
    Diffeomorph.apply_symm_apply]

end GeneralManifoldMotion

/-! #### 1.2 Exact transport properties of `move` on closed four-manifolds -/

section ClosedMoveLaws

variable {X : ClosedSmooth4} {H : FramedLink → Type} {o : X.Orientation}
  {c : SurfaceData X}

/-- The link of every input ball is preserved verbatim by `move`. -/
@[simp] theorem move_link (F : Filling H X o c) (Φ : Diffeotopy (𝓡 4) ∞ X)
    (i : Fin F.n) : (move F Φ).link i = F.link i :=
  rfl

/-- The label of every input ball is preserved verbatim by `move`. -/
@[simp] theorem move_label (F : Filling H X o c) (Φ : Diffeotopy (𝓡 4) ∞ X)
    (i : Fin F.n) : (move F Φ).label i = F.label i :=
  rfl

/-- The surface carrier of `move F Φ` is the image of `F.surface.carrier` under
`Φ.final`. -/
theorem move_surface_carrier (F : Filling H X o c) (Φ : Diffeotopy (𝓡 4) ∞ X) :
    (move F Φ).surface.carrier = Φ.final '' F.surface.carrier :=
  rfl

/-- The defining surface map of `move F Φ` is pulled back along `Φ.final.symm`. -/
theorem move_surface_f (F : Filling H X o c) (Φ : Diffeotopy (𝓡 4) ∞ X) (x : X) :
    (move F Φ).surface.f x = F.surface.f (Φ.final.symm x) :=
  rfl

/-- The closed ball image of the `i`-th input ball under `move F Φ` is the
`Φ.final`-image of the original closed ball. -/
theorem move_chart_image_closedBall (F : Filling H X o c) (Φ : Diffeotopy (𝓡 4) ∞ X)
    (i : Fin F.n) :
    (move F Φ).chart i '' closedBall (0 : E4) 1 =
      Φ.final '' (F.chart i '' closedBall (0 : E4) 1) := by
  ext x
  simp [move_chart, Set.mem_image]

/-- The open ball image of the `i`-th input ball under `move F Φ` is the
`Φ.final`-image of the original open ball. -/
theorem move_chart_image_ball (F : Filling H X o c) (Φ : Diffeotopy (𝓡 4) ∞ X)
    (i : Fin F.n) :
    (move F Φ).chart i '' ball (0 : E4) 1 =
      Φ.final '' (F.chart i '' ball (0 : E4) 1) := by
  ext x
  simp [move_chart, Set.mem_image]

/-- Endpoint extensionality for `move`: two diffeotopies with the same time-one
diffeomorphism transport every filling to the exact same filling. -/
theorem move_eq_of_final_eq (F : Filling H X o c) {Φ Ψ : Diffeotopy (𝓡 4) ∞ X}
    (hfinal : Φ.final = Ψ.final) : move F Φ = move F Ψ := by
  cases F
  simp only [move, Filling.map, SurfaceData.map, hfinal]

/-- Transporting by `Φ` followed by `Φ.symm` recovers the original filling. -/
theorem move_move_symm (F : Filling H X o c) (Φ : Diffeotopy (𝓡 4) ∞ X) :
    move (move F Φ) Φ.symm = F := by
  rw [move_move]
  have hfinal : (Φ.trans Φ.symm).final = (Diffeotopy.refl (𝓡 4) ∞ X).final := by
    simp
  exact (move_eq_of_final_eq F hfinal).trans (move_refl F)

/-- Transporting by `Φ.symm` followed by `Φ` recovers the original filling. -/
theorem move_symm_move (F : Filling H X o c) (Φ : Diffeotopy (𝓡 4) ∞ X) :
    move (move F Φ.symm) Φ = F := by
  rw [move_move]
  have hfinal : (Φ.symm.trans Φ).final = (Diffeotopy.refl (𝓡 4) ∞ X).final := by
    simp
  exact (move_eq_of_final_eq F hfinal).trans (move_refl F)

/-- Updating a label commutes with ambient transport `move`. -/
theorem move_updateLabel (F : Filling H X o c) (Φ : Diffeotopy (𝓡 4) ∞ X)
    (i : Fin F.n) (v : H (F.link i)) :
    move (F.updateLabel i v) Φ = (move F Φ).updateLabel i v := by
  simpa only [move] using Filling.map_updateLabel F Φ.final
    (Φ.isOrientationPreservingAt_final (by simp) o)
    (SurfaceData.isMapOf_of_compact c Φ.final.toEquiv c) i v

/-- On a closed four-manifold, `RealizesMotion F G Φ e` is equivalent to a
stationary germ/reindexing realization between `move F Φ` and `G`. -/
theorem realizesMotion_iff_stationary_from_move {F G : Filling H X o c}
    {Φ : Diffeotopy (𝓡 4) ∞ X} {e : Fin F.n ≃ Fin G.n} :
    RealizesMotion F G Φ e ↔
      RealizesMotion (move F Φ) G (Diffeotopy.refl (𝓡 4) ∞ X) e := by
  constructor
  · exact RealizesMotion.from_move
  · intro hstat
    have hcomp := realizesMotion_trans (realizesMotion_move F Φ) hstat
    have hfin : (Φ.trans (Diffeotopy.refl (𝓡 4) ∞ X)).final = Φ.final := by
      simp
    have he : (Equiv.refl (Fin F.n)).trans e = e := Equiv.refl_trans e
    rw [← he]
    exact hcomp.of_final_eq hfin

/-- Functorial post-composition of `RealizesMotion` by `move _ Ψ`. -/
theorem realizesMotion_move_right {F G : Filling H X o c}
    {Φ : Diffeotopy (𝓡 4) ∞ X} {e : Fin F.n ≃ Fin G.n}
    (h : RealizesMotion F G Φ e) (Ψ : Diffeotopy (𝓡 4) ∞ X) :
    RealizesMotion F (move G Ψ) (Φ.trans Ψ) e := by
  have he : e.trans (Equiv.refl (Fin G.n)) = e := Equiv.trans_refl e
  rw [← he]
  exact realizesMotion_trans h (realizesMotion_move G Ψ)

/-- Functorial pre-composition of `RealizesMotion` by `move _ Ψ`. -/
theorem realizesMotion_move_left {F G : Filling H X o c}
    {Φ : Diffeotopy (𝓡 4) ∞ X} {e : Fin F.n ≃ Fin G.n}
    (h : RealizesMotion F G Φ e) (Ψ : Diffeotopy (𝓡 4) ∞ X) :
    RealizesMotion (move F Ψ) G (Ψ.symm.trans Φ) e := by
  have hback : RealizesMotion (move F Ψ) F Ψ.symm (Equiv.refl (Fin F.n)) :=
    realizesMotion_symm (realizesMotion_move F Ψ)
  have he : (Equiv.refl (Fin F.n)).trans e = e := Equiv.refl_trans e
  rw [← he]
  exact realizesMotion_trans hback h

/-- Moving both sides of a `BallSupportedChange` by `Φ.symm` is unnecessary;
specifically, moving any filling by a ball-supported diffeotopy gives both
`BallSupportedChange` and `Filling.Isotopic`. -/
theorem move_ballSupportedChange_and_isotopic (F : Filling H X o c)
    {β : E4 → X} (hβ : IsBallChart o β) (Φ : Diffeotopy (𝓡 4) ∞ X)
    (hΦ : ∀ t, ∀ x ∉ β '' ball (0 : E4) 1, Φ (t, x) = x) :
    BallSupportedChange F (move F Φ) ∧ F.Isotopic (move F Φ) :=
  ⟨ballSupportedChange_move F hβ Φ hΦ, isotopic_move F Φ⟩

end ClosedMoveLaws

/-! #### 1.3 Algebra of `SupportedMotion` lists, reversal, pushforward & filling traces -/

section SupportedMotionAlgebra

variable {X : ClosedSmooth4} {H : FramedLink → Type} {o : X.Orientation}
  {c : SurfaceData X}

/-- The trivial stationary `SupportedMotion` supported inside any specified
oriented ball chart. -/
def supportedMotionRefl {β : E4 → X} (hβ : IsBallChart o β) : SupportedMotion X o where
  chart := β
  isBallChart := hβ
  motion := Diffeotopy.refl (𝓡 4) ∞ X
  supported t x _ := Diffeotopy.refl_apply (t, x)

/-- The inverse of a `SupportedMotion`, retaining the exact same ball chart. -/
def supportedMotionSymm (a : SupportedMotion X o) : SupportedMotion X o where
  chart := a.chart
  isBallChart := a.isBallChart
  motion := a.motion.symm
  supported t x hx := a.motion.symm_apply_eq_self_iff.mpr (a.supported t x hx)

/-- Push a `SupportedMotion` forward along an orientation-preserving
diffeomorphism between closed oriented smooth four-manifolds. -/
def supportedMotionMap {Y : ClosedSmooth4} {o' : Y.Orientation}
    (φ : X ≃ₘ⟮𝓡 4, 𝓡 4⟯ Y)
    (hφ : ∀ x, TauCeti.Manifold.Orientation.IsOrientationPreservingAt o o' φ x)
    (a : SupportedMotion X o) : SupportedMotion Y o' where
  chart := φ ∘ a.chart
  isBallChart := a.isBallChart.comp_diffeomorph φ hφ
  motion := a.motion.transDiffeomorph φ
  supported t y hy := by
    have hnot : φ.symm y ∉ a.chart '' ball (0 : E4) 1 := by
      rintro ⟨z, hz, hzy⟩
      apply hy
      exact ⟨z, hz, by simp only [comp_apply, hzy, Diffeomorph.apply_symm_apply]⟩
    simp only [Diffeotopy.transDiffeomorph_apply, a.supported t (φ.symm y) hnot,
      Diffeomorph.apply_symm_apply]

/-- Reverse and invert a finite list of `SupportedMotion` factors so that its
composite endpoint is the exact inverse of the original list's endpoint. -/
def reverseInvFactors (L : List (SupportedMotion X o)) : List (SupportedMotion X o) :=
  (L.map supportedMotionSymm).reverse

/-- The composite of the empty factor list is the identity diffeotopy. -/
@[simp] theorem composite_nil :
    SupportedMotion.composite ([] : List (SupportedMotion X o)) =
      Diffeotopy.refl (𝓡 4) ∞ X :=
  rfl

/-- The composite of a singleton factor list has the same endpoint as the factor. -/
theorem composite_singleton_final (a : SupportedMotion X o) :
    (SupportedMotion.composite [a]).final = a.motion.final := by
  simp [SupportedMotion.composite]

/-- The final diffeomorphism of a reversed-inverted factor list is the exact
inverse of the original list's final diffeomorphism. -/
theorem composite_reverseInvFactors_final (L : List (SupportedMotion X o)) :
    (SupportedMotion.composite (reverseInvFactors L)).final =
      (SupportedMotion.composite L).final.symm := by
  induction L with
  | nil =>
    simp [reverseInvFactors, SupportedMotion.composite]
  | cons a rest ih =>
    simp only [reverseInvFactors, List.map_cons, List.reverse_cons] at ih ⊢
    rw [SupportedMotion.composite_append_final, ih, composite_singleton_final]
    apply Diffeomorph.ext
    intro x
    simp [supportedMotionSymm, SupportedMotion.composite]

/-- Transporting along the empty list leaves any filling unchanged. -/
@[simp] theorem transport_nil (F : Filling H X o c) :
    SupportedMotion.transport F ([] : List (SupportedMotion X o)) = F :=
  rfl

/-- Transporting along a single factor is `move F a.motion`. -/
@[simp] theorem transport_singleton (F : Filling H X o c) (a : SupportedMotion X o) :
    SupportedMotion.transport F [a] = move F a.motion :=
  rfl

/-- Transporting along concatenated factor lists composes sequentially. -/
theorem transport_append (F : Filling H X o c)
    (L M : List (SupportedMotion X o)) :
    SupportedMotion.transport F (L ++ M) =
      SupportedMotion.transport (SupportedMotion.transport F L) M := by
  induction L generalizing F with
  | nil => rfl
  | cons a rest ih => exact ih (move F a.motion)

/-- Transporting by `L` and then by `reverseInvFactors L` returns to `F`. -/
theorem transport_reverseInvFactors (F : Filling H X o c)
    (L : List (SupportedMotion X o)) :
    SupportedMotion.transport (SupportedMotion.transport F L) (reverseInvFactors L) = F := by
  rw [← transport_append, SupportedMotion.transport_eq_move]
  have hfin : (SupportedMotion.composite (L ++ reverseInvFactors L)).final =
      (Diffeotopy.refl (𝓡 4) ∞ X).final := by
    rw [SupportedMotion.composite_append_final, composite_reverseInvFactors_final]
    apply Diffeomorph.ext
    intro x
    simp
  exact (move_eq_of_final_eq F hfin).trans (move_refl F)

/-- Transporting by any factor list preserves the input-ball count. -/
theorem transport_n (F : Filling H X o c) (L : List (SupportedMotion X o)) :
    (SupportedMotion.transport F L).n = F.n := by
  rw [SupportedMotion.transport_eq_move, move_n]

/-- Transporting by any factor list preserves every input ball's tag. -/
theorem transport_tag (F : Filling H X o c) (L : List (SupportedMotion X o))
    (i : Fin F.n) :
    (SupportedMotion.transport F L).tag (i.cast (transport_n F L).symm) = F.tag i := by
  have hgen : ∀ (G : Filling H X o c) (hG : G = move F (SupportedMotion.composite L))
      (hn : G.n = F.n), G.tag (i.cast hn.symm) = F.tag i := by
    rintro _ rfl _
    exact move_tag F (SupportedMotion.composite L) i
  exact hgen (SupportedMotion.transport F L) (SupportedMotion.transport_eq_move L F)
    (transport_n F L)

/-- Transporting by any factor list yields a filling isotopic to `F`. -/
theorem isotopic_transport (F : Filling H X o c) (L : List (SupportedMotion X o)) :
    F.Isotopic (SupportedMotion.transport F L) := by
  rw [SupportedMotion.transport_eq_move]
  exact isotopic_move F (SupportedMotion.composite L)

/-- Every transported filling realizes the composite diffeotopy with identity
reindexing. -/
theorem realizesMotion_transport (F : Filling H X o c) (L : List (SupportedMotion X o)) :
    RealizesMotion F (SupportedMotion.transport F L) (SupportedMotion.composite L)
      (Fin.castOrderIso (transport_n F L).symm).toEquiv := by
  have hgen : ∀ (G : Filling H X o c) (hG : G = move F (SupportedMotion.composite L))
      (hn : G.n = F.n),
      RealizesMotion F G (SupportedMotion.composite L) (Fin.castOrderIso hn.symm).toEquiv := by
    rintro _ rfl _
    exact realizesMotion_move F (SupportedMotion.composite L)
  exact hgen (SupportedMotion.transport F L) (SupportedMotion.transport_eq_move L F)
    (transport_n F L)

/-- If two diffeotopies have the same endpoint and one is the composite of a
supported factor list, then `move F Φ` is `EqvGen BallSupportedChange`-equivalent
to `F`. -/
theorem eqvGen_move_of_final_eq (F : Filling H X o c) (Φ : Diffeotopy (𝓡 4) ∞ X)
    (L : List (SupportedMotion X o))
    (hfinal : (SupportedMotion.composite L).final = Φ.final) :
    Relation.EqvGen BallSupportedChange F (move F Φ) := by
  have h1 := SupportedMotion.eqvGen_transport L F
  rw [SupportedMotion.transport_eq_move, move_eq_of_final_eq F hfinal] at h1
  exact h1

/-- If every factor in `L` fixes a point `x` at all times, then `composite L`
also fixes `x` at all times. -/
theorem composite_fix_of_all_fix (L : List (SupportedMotion X o)) {x : X}
    (hfix : ∀ a ∈ L, ∀ t, a.motion (t, x) = x) (t : I) :
    SupportedMotion.composite L (t, x) = x := by
  induction L with
  | nil => exact Diffeotopy.refl_apply (t, x)
  | cons a rest ih =>
    simpa only [SupportedMotion.composite, Diffeotopy.trans_apply,
      hfix a List.mem_cons_self t] using
        ih (fun b hb => hfix b (List.mem_cons_of_mem _ hb))

/-- Consequently, if every factor in `L` fixes `x` at all times, then the
endpoint `(composite L).final` fixes `x`. -/
theorem composite_final_fix_of_all_fix (L : List (SupportedMotion X o)) {x : X}
    (hfix : ∀ a ∈ L, ∀ t, a.motion (t, x) = x) :
    (SupportedMotion.composite L).final x = x := by
  rw [Diffeotopy.final_apply]
  exact composite_fix_of_all_fix L hfix 1

/-- If every factor's chart lies inside an ambient region `O`, then the composite
motion fixes every point outside `O` at every time. -/
theorem composite_fix_compl_of_charts_subset (L : List (SupportedMotion X o))
    {O : Set X} (hO : ∀ a ∈ L, range a.chart ⊆ O) (t : I) {x : X} (hx : x ∉ O) :
    SupportedMotion.composite L (t, x) = x :=
  composite_fix_of_all_fix L (fun a ha s => a.fix_of_chart_subset (hO a ha) s x hx) t

/-- The final diffeomorphism of a pushed-forward list of supported motions is
the conjugate of the original list's final diffeomorphism. -/
theorem composite_map_final {Y : ClosedSmooth4} {o' : Y.Orientation}
    (φ : X ≃ₘ⟮𝓡 4, 𝓡 4⟯ Y)
    (hφ : ∀ x, TauCeti.Manifold.Orientation.IsOrientationPreservingAt o o' φ x)
    (L : List (SupportedMotion X o)) :
    (SupportedMotion.composite (L.map (supportedMotionMap φ hφ))).final =
      (φ.symm.trans (SupportedMotion.composite L).final).trans φ := by
  induction L with
  | nil =>
    apply Diffeomorph.ext
    intro y
    simp [SupportedMotion.composite]
  | cons a rest ih =>
    simp only [List.map_cons, SupportedMotion.composite, Diffeotopy.final_trans, ih]
    simp only [supportedMotionMap, Diffeotopy.final_transDiffeomorph]
    apply Diffeomorph.ext
    intro y
    simp

/-- The explicit ordered sequence of intermediate fillings realized by
successive application of a list of `SupportedMotion` factors. -/
def fillingStepList (F : Filling H X o c) :
    List (SupportedMotion X o) → List (Filling H X o c)
  | [] => [F]
  | a :: rest => F :: fillingStepList (move F a.motion) rest

/-- The intermediate filling sequence has length `L.length + 1`. -/
theorem fillingStepList_length (F : Filling H X o c)
    (L : List (SupportedMotion X o)) :
    (fillingStepList F L).length = L.length + 1 := by
  induction L generalizing F with
  | nil => rfl
  | cons a rest ih => simp [fillingStepList, ih]

/-- The intermediate filling sequence is always nonempty. -/
theorem fillingStepList_ne_nil (F : Filling H X o c)
    (L : List (SupportedMotion X o)) :
    fillingStepList F L ≠ [] := by
  cases L <;> simp [fillingStepList]

/-- The first filling of `fillingStepList F L` is `F`. -/
theorem fillingStepList_head (F : Filling H X o c)
    (L : List (SupportedMotion X o)) :
    (fillingStepList F L).head (fillingStepList_ne_nil F L) = F := by
  cases L <;> rfl

/-- The last filling of `fillingStepList F L` is `SupportedMotion.transport F L`. -/
theorem fillingStepList_getLast (F : Filling H X o c)
    (L : List (SupportedMotion X o)) :
    (fillingStepList F L).getLast (fillingStepList_ne_nil F L) =
      SupportedMotion.transport F L := by
  induction L generalizing F with
  | nil => rfl
  | cons a rest ih =>
    simp only [fillingStepList, SupportedMotion.transport]
    rw [List.getLast_cons (fillingStepList_ne_nil (move F a.motion) rest)]
    exact ih (move F a.motion)

/-- Every adjacent pair of fillings in `fillingStepList F L` is related by a
genuine single-step `BallSupportedChange`. -/
theorem fillingStepList_chain (F : Filling H X o c)
    (L : List (SupportedMotion X o)) :
    List.IsChain BallSupportedChange (fillingStepList F L) := by
  induction L generalizing F with
  | nil => exact List.IsChain.singleton F
  | cons a rest ih =>
    simp only [fillingStepList]
    have hhead : (fillingStepList (move F a.motion) rest).head
        (fillingStepList_ne_nil _ _) = move F a.motion :=
      fillingStepList_head (move F a.motion) rest
    cases h : fillingStepList (move F a.motion) rest with
    | nil => exact (fillingStepList_ne_nil _ _ h).elim
    | cons G tl =>
      have hG : G = move F a.motion := by
        simpa [h] using hhead
      subst hG
      refine List.IsChain.cons_cons ?_ ?_
      · exact ballSupportedChange_move F a.isBallChart a.motion a.supported
      · simpa [h] using ih (move F a.motion)

end SupportedMotionAlgebra

/-! #### 1.4 Bundled disc-placement transport adapters (`DiscPlacement` + `Motion`) -/

section DiscPlacementPackages

variable {X : ClosedSmooth4} {H : FramedLink → Type} {o : X.Orientation}
  {c : SurfaceData X}

/-- Bundled oriented source and target disc configurations inside a preconnected
open region `U`, covering all input balls of `F` and avoiding a target set `Z`
(Paper F l.588–598, 700–701). -/
structure DiscPlacementData (F : Filling H X o c) (U Z : Set X) where
  /-- Openness of the ambient support region `U`. -/
  isOpen_U : IsOpen U
  /-- Preconnectedness of the ambient support region `U`. -/
  isPreconnected_U : IsPreconnected U
  /-- Oriented source global embeddings covering the input balls. -/
  source : Fin F.n → SmoothEmbedding (𝓡 4) (𝓡 4) ∞ E4 X
  /-- Oriented target global embeddings avoiding `Z`. -/
  target : Fin F.n → SmoothEmbedding (𝓡 4) (𝓡 4) ∞ E4 X
  /-- Pairwise disjointness of the source discs. -/
  source_disjoint : Pairwise (Disjoint on fun i => range (source i))
  /-- Pairwise disjointness of the target discs. -/
  target_disjoint : Pairwise (Disjoint on fun i => range (target i))
  /-- Source discs lie inside `U`. -/
  source_subset_U : ∀ i, range (source i) ⊆ U
  /-- Target discs lie inside `U`. -/
  target_subset_U : ∀ i, range (target i) ⊆ U
  /-- Source discs preserve orientation at `0`. -/
  source_oriented : ∀ i,
    TauCeti.Manifold.Orientation.IsOrientationPreservingAt stdOrientation o (source i) 0
  /-- Target discs preserve orientation at `0`. -/
  target_oriented : ∀ i,
    TauCeti.Manifold.Orientation.IsOrientationPreservingAt stdOrientation o (target i) 0
  /-- Compact coordinate set covering every input ball inside its source disc. -/
  compactSet : Set E4
  /-- Compactness of `compactSet`. -/
  isCompact_set : IsCompact compactSet
  /-- Every closed input ball of `F` lies inside `source i '' compactSet`. -/
  covers_balls : ∀ i, F.chart i '' closedBall (0 : E4) 1 ⊆ source i '' compactSet
  /-- Every target disc avoids `Z`. -/
  target_avoids : ∀ i, Disjoint (range (target i)) Z

/-- Bundled ambient motion produced by TauCeti's relative ambient disc theorem,
clearing all input balls of `F` from `Z` with compact support inside `U`. -/
structure DiscPlacementMotionPackage (F : Filling H X o c) (U Z : Set X) where
  /-- The realizing ambient diffeotopy. -/
  motion : Diffeotopy (𝓡 4) ∞ X
  /-- Compact support contained in `U`. -/
  support : Set X
  /-- Compactness of `support`. -/
  isCompact_support : IsCompact support
  /-- Inclusion of `support` in `U`. -/
  support_subset_U : support ⊆ U
  /-- Pointwise fixation outside `support` throughout time. -/
  fix_outside : ∀ t, ∀ x ∉ support, motion (t, x) = x
  /-- All transported closed input balls are disjoint from `Z`. -/
  balls_avoid : ∀ i, Disjoint ((move F motion).chart i '' closedBall (0 : E4) 1) Z

/-- Construct a `DiscPlacementMotionPackage` from any `DiscPlacementData` via
`DiscPlacement.exists_motion_balls_avoid_of_disc_placements`. -/
theorem DiscPlacementData.exists_motion_package {F : Filling H X o c} {U Z : Set X}
    (D : DiscPlacementData F U Z) :
    Nonempty (DiscPlacementMotionPackage F U Z) := by
  obtain ⟨Φ, K, hK, hKU, hfix, havoid⟩ :=
    exists_motion_balls_avoid_of_disc_placements F D.isOpen_U D.isPreconnected_U
      D.source D.target D.source_disjoint D.target_disjoint
      D.source_subset_U D.target_subset_U D.source_oriented D.target_oriented
      D.isCompact_set D.covers_balls D.target_avoids
  exact ⟨⟨Φ, K, hK, hKU, hfix, havoid⟩⟩

/-- Any `DiscPlacementMotionPackage` fixes the entire complement of `U` at all
times. -/
theorem DiscPlacementMotionPackage.fix_compl_U {F : Filling H X o c} {U Z : Set X}
    (P : DiscPlacementMotionPackage F U Z) (t : I) {x : X} (hx : x ∉ U) :
    P.motion (t, x) = x :=
  P.fix_outside t x (fun hK => hx (P.support_subset_U hK))

/-- The transported filling of a `DiscPlacementMotionPackage` realizes `P.motion`
with identity reindexing and is isotopic to `F`. -/
theorem DiscPlacementMotionPackage.realizes_and_isotopic {F : Filling H X o c}
    {U Z : Set X} (P : DiscPlacementMotionPackage F U Z) :
    RealizesMotion F (move F P.motion) P.motion (Equiv.refl _) ∧
      F.Isotopic (move F P.motion) :=
  ⟨realizesMotion_move F P.motion, isotopic_move F P.motion⟩

/-- Direct isotopic avoidance corollary combining `DiscPlacementData` with
`exists_isotopic_balls_avoid_of_disc_placements`. -/
theorem DiscPlacementData.exists_isotopic_avoiding {F : Filling H X o c} {U Z : Set X}
    (D : DiscPlacementData F U Z) :
    ∃ G : Filling H X o c, F.Isotopic G ∧
      ∀ i, Disjoint (G.chart i '' closedBall (0 : E4) 1) Z :=
  exists_isotopic_balls_avoid_of_disc_placements F D.isOpen_U D.isPreconnected_U
    D.source D.target D.source_disjoint D.target_disjoint
    D.source_subset_U D.target_subset_U D.source_oriented D.target_oriented
    D.isCompact_set D.covers_balls D.target_avoids

end DiscPlacementPackages

end MotionAndFragmentationAlgebra

/-! ### Section 2: Collared Ball Charts, Coordinate Extensions & Local Disc Factors -/

section BallChartsAndLocalFactors

/-! #### 2.1 Collared ball charts and oriented global source embeddings -/

section SourceEmbeddings

variable {X : Type} [TopologicalSpace X] [ChartedSpace E4 X] [IsManifold (𝓡 4) ∞ X]
  {o : TauCeti.Manifold.Orientation (𝓡 4) X (Fin 4)}

/-- Bundled global oriented source embedding covering a collared ball chart
inside a prescribed open neighborhood `V` (Paper F l.588–598). -/
structure SourceEmbeddingPackage (o : TauCeti.Manifold.Orientation (𝓡 4) X (Fin 4))
    (β : E4 → X) (V : Set X) where
  /-- Global smooth embedding `E4 ↪ X`. -/
  embedding : SmoothEmbedding (𝓡 4) (𝓡 4) ∞ E4 X
  /-- Compact coordinate domain covering the closed unit ball image. -/
  compactSet : Set E4
  /-- Compactness of `compactSet`. -/
  isCompact_set : IsCompact compactSet
  /-- Confinement of the entire global disc inside `V`. -/
  range_subset : range embedding ⊆ V
  /-- Orientation preservation at the origin. -/
  oriented_zero :
    TauCeti.Manifold.Orientation.IsOrientationPreservingAt stdOrientation o embedding 0
  /-- The image of the closed unit ball under `β` is covered by `embedding '' compactSet`. -/
  covers_closedBall : β '' closedBall (0 : E4) 1 ⊆ embedding '' compactSet

/-- Every collared ball chart whose closed ball lies in an open set `V` admits
an oriented `SourceEmbeddingPackage`. -/
theorem SourceEmbeddingPackage.exists {β : E4 → X} (hβ : IsBallChart o β)
    {V : Set X} (hV : IsOpen V) (hβV : β '' closedBall (0 : E4) 1 ⊆ V) :
    Nonempty (SourceEmbeddingPackage o β V) := by
  obtain ⟨f, A, hA, hfV, hfo, hcov⟩ := exists_oriented_source_embedding hβ hV hβV
  exact ⟨⟨f, A, hA, hfV, hfo, hcov⟩⟩

/-- Every global disc in a `SourceEmbeddingPackage` has open range. -/
theorem SourceEmbeddingPackage.isOpen_range {β : E4 → X} {V : Set X}
    (P : SourceEmbeddingPackage o β V) : IsOpen (range P.embedding) :=
  (P.embedding.isLocalDiffeomorph rfl (by simp)).isOpen_range

/-- Every global disc in a `SourceEmbeddingPackage` has preconnected range. -/
theorem SourceEmbeddingPackage.isPreconnected_range {β : E4 → X} {V : Set X}
    (P : SourceEmbeddingPackage o β V) : IsPreconnected (range P.embedding) :=
  _root_.isPreconnected_range P.embedding.contMDiff.continuous

/-- Every collar around the closed unit ball admits a strictly larger open ball
containing the closed unit ball. -/
theorem exists_collar_radius {U : Set E4} (hU : IsOpen U)
    (hsub : closedBall (0 : E4) 1 ⊆ U) :
    ∃ r : ℝ, 1 < r ∧ closedBall (0 : E4) 1 ⊆ ball (0 : E4) r ∧ ball (0 : E4) r ⊆ U := by
  obtain ⟨r, hr, hrU⟩ := exists_larger_ball hU hsub
  exact ⟨r, hr, closedBall_subset_ball hr, hrU⟩

/-- Every smooth embedding `E4 ↪ X` can be reparametrized by a linear isometry
equivalence `R : E4 ≃ₗᵢ[ℝ] E4` to preserve orientation at `0`. -/
theorem exists_orthogonal_orientation_fix
    (f : SmoothEmbedding (𝓡 4) (𝓡 4) ∞ E4 X) :
    ∃ R : E4 ≃ₗᵢ[ℝ] E4,
      TauCeti.Manifold.Orientation.IsOrientationPreservingAt stdOrientation o (f ∘ R) 0 :=
  exists_oriented_reparam (o := o) f

/-- Every point in an open set `V` has an oriented global disc contained in `V`. -/
theorem exists_oriented_disc_in_open {V : Set X} (hV : IsOpen V) {x : X} (hx : x ∈ V) :
    ∃ f : SmoothEmbedding (𝓡 4) (𝓡 4) ∞ E4 X,
      range f ⊆ V ∧
      TauCeti.Manifold.Orientation.IsOrientationPreservingAt stdOrientation o f 0 :=
  exists_oriented_embedding_mem hV hx

end SourceEmbeddings

section ClosedBallCharts

variable {X : ClosedSmooth4} {o : X.Orientation}

/-- An oriented global disc in a `SourceEmbeddingPackage` on a closed
four-manifold preserves orientation at every point of `E4`. -/
theorem SourceEmbeddingPackage.oriented_everywhere {β : E4 → X} {V : Set X}
    (P : SourceEmbeddingPackage o β V) (y : E4) :
    TauCeti.Manifold.Orientation.IsOrientationPreservingAt stdOrientation o P.embedding y :=
  orientationPreserving_global_disc P.embedding P.oriented_zero y

/-- Any compact subset of `range P.embedding` lies in the open unit ball of an
oriented ball chart contained inside `V`. -/
theorem SourceEmbeddingPackage.exists_ballChart_covering {β : E4 → X} {V : Set X}
    (P : SourceEmbeddingPackage o β V) {K : Set X} (hK : IsCompact K)
    (hKf : K ⊆ range P.embedding) :
    ∃ γ : E4 → X, IsBallChart o γ ∧ K ⊆ γ '' ball (0 : E4) 1 ∧ range γ ⊆ V := by
  obtain ⟨γ, hγ, hKγ, hγf⟩ :=
    exists_ballChart_cover_compact P.embedding P.oriented_zero hK hKf
  exact ⟨γ, hγ, hKγ, hγf.trans P.range_subset⟩

/-- Around any point `x` in any open neighborhood `V` on a closed oriented
four-manifold, there exists an oriented ball chart `β` whose open unit ball
contains `x` and whose entire range lies in `V`. -/
theorem exists_ballChart_mem_open {V : Set X} (hV : IsOpen V) {x : X} (hx : x ∈ V) :
    ∃ β : E4 → X, IsBallChart o β ∧ x ∈ β '' ball (0 : E4) 1 ∧ range β ⊆ V := by
  obtain ⟨f, hf0, hfV, hfo⟩ := exists_oriented_disc_centered_mem (o := o) hV hx
  obtain ⟨β, hβ, hxβ, hβf⟩ := exists_ballChart_cover_compact f hfo isCompact_singleton
    (singleton_subset_iff.mpr ⟨0, hf0⟩)
  exact ⟨β, hβ, hxβ (mem_singleton x), hβf.trans hfV⟩

/-- Every closed oriented smooth four-manifold admits at least one oriented
ball chart (since `ClosedSmooth4` is connected, hence nonempty). -/
theorem exists_ballChart_closed (X : ClosedSmooth4) (o : X.Orientation) :
    ∃ β : E4 → X, IsBallChart o β := by
  obtain ⟨x⟩ := (inferInstance : Nonempty X)
  obtain ⟨β, hβ, -, -⟩ := exists_ballChart_mem_open (o := o) isOpen_univ (mem_univ x)
  exact ⟨β, hβ⟩

/-- Every closed oriented four-manifold has reflexive `BallSupportedChange`
unconditionally for all fillings. -/
theorem ballSupportedChange_refl_closed {H : FramedLink → Type} {c : SurfaceData X}
    (F : Filling H X o c) : BallSupportedChange F F :=
  let ⟨_, hβ⟩ := exists_ballChart_closed X o
  ballSupportedChange_refl hβ F

/-- Extracting pairwise disjoint oriented `SourceEmbeddingPackage`s covering all
input balls of a filling `F` inside any open region `O` containing them. -/
theorem exists_disjoint_source_packages {H : FramedLink → Type} {c : SurfaceData X}
    (F : Filling H X o c) {O : Set X} (hO : IsOpen O)
    (hBO : ∀ i, F.chart i '' closedBall (0 : E4) 1 ⊆ O) :
    ∃ (V : Fin F.n → Set X) (P : ∀ i, SourceEmbeddingPackage o (F.chart i) (V i)),
      (∀ i, IsOpen (V i)) ∧ (∀ i, V i ⊆ O) ∧ Pairwise (Disjoint on V) ∧
      Pairwise (Disjoint on fun i => range (P i).embedding) := by
  have hK (i : Fin F.n) : IsCompact (F.chart i '' closedBall (0 : E4) 1) := by
    obtain ⟨U, -, hBU, -, hloc⟩ := F.isBallChart i
    exact (isCompact_closedBall (0 : E4) 1).image_of_continuousOn
      (fun y hy => ((hloc y (hBU hy)).1.contMDiffAt.continuousAt).continuousWithinAt)
  obtain ⟨W, hW, hKW, hWd⟩ := exists_disjoint_open_neighbourhoods
    (fun i => F.chart i '' closedBall (0 : E4) 1) hK F.disjoint
  let V : Fin F.n → Set X := fun i => W i ∩ O
  have hV : ∀ i, IsOpen (V i) := fun i => (hW i).inter hO
  have hsub : ∀ i, F.chart i '' closedBall (0 : E4) 1 ⊆ V i :=
    fun i _ hx => ⟨hKW i hx, hBO i hx⟩
  have hVd : Pairwise (Disjoint on V) :=
    fun i j hij => (hWd hij).mono inter_subset_left inter_subset_left
  let P : ∀ i, SourceEmbeddingPackage o (F.chart i) (V i) := fun i =>
    Classical.choice (SourceEmbeddingPackage.exists (F.isBallChart i) (hV i) (hsub i))
  refine ⟨V, P, hV, fun i => inter_subset_right, hVd, ?_⟩
  exact fun i j hij => (hVd hij).mono (P i).range_subset (P j).range_subset

end ClosedBallCharts

/-! #### 2.2 Coordinate motion extension in parametrized ball charts (`BallChartMotion`) -/

section BallChartExtension

variable {X : ClosedSmooth4} {o : X.Orientation}

/-- Bundled ambient diffeotopy extending a compactly supported coordinate
diffeotopy `Λ` on `E4` through a smooth injective chart `β` on an open set `U`
(Paper F l.589–601). -/
structure BallChartExtensionPackage (β : E4 → X) (U : TopologicalSpace.Opens E4)
    (Λ : Diffeotopy (𝓡 4) ∞ E4) (K : Set E4) where
  /-- The extended ambient diffeotopy on `X`. -/
  motion : Diffeotopy (𝓡 4) ∞ X
  /-- Exact conjugation with `Λ` throughout `U` for all times. -/
  conj_on_U : ∀ t z, z ∈ U → motion (t, β z) = β (Λ (t, z))
  /-- Exact pointwise fixation outside `β '' K` for all times. -/
  fix_outside : ∀ t x, x ∉ β '' K → motion (t, x) = x

/-- Construct a `BallChartExtensionPackage` via `BallChartMotion.exists_motion_in_ballChart`. -/
theorem BallChartExtensionPackage.exists {β : E4 → X} {U : TopologicalSpace.Opens E4}
    (hinj : InjOn β U) (hlocal : ∀ z ∈ U, IsLocalDiffeomorphAt (𝓡 4) (𝓡 4) ∞ β z)
    (Λ : Diffeotopy (𝓡 4) ∞ E4) {K : Set E4} (hK : IsCompact K) (hKU : K ⊆ U)
    (hfix : ∀ t z, z ∉ K → Λ (t, z) = z) :
    Nonempty (BallChartExtensionPackage β U Λ K) := by
  obtain ⟨Φ, hconj, hout⟩ := exists_motion_in_ballChart hinj hlocal Λ hK hKU hfix
  exact ⟨⟨Φ, hconj, hout⟩⟩

/-- On the chart domain `U`, the final diffeomorphism agrees with `β ∘ Λ.final`. -/
theorem BallChartExtensionPackage.final_apply_chart {β : E4 → X}
    {U : TopologicalSpace.Opens E4} {Λ : Diffeotopy (𝓡 4) ∞ E4} {K : Set E4}
    (P : BallChartExtensionPackage β U Λ K) {z : E4} (hz : z ∈ U) :
    P.motion.final (β z) = β (Λ.final z) := by
  rw [Diffeotopy.final_apply, Diffeotopy.final_apply]
  exact P.conj_on_U 1 z hz

/-- When `β` is an oriented `IsBallChart` and `K ⊆ ball 0 1`, a
`BallChartExtensionPackage` upgrades directly to a `SupportedMotion X o` with
chart `β`. -/
def BallChartExtensionPackage.toSupportedMotion {β : E4 → X} (hβ : IsBallChart o β)
    {U : TopologicalSpace.Opens E4} {Λ : Diffeotopy (𝓡 4) ∞ E4} {K : Set E4}
    (hKball : K ⊆ ball (0 : E4) 1) (P : BallChartExtensionPackage β U Λ K) :
    SupportedMotion X o where
  chart := β
  isBallChart := hβ
  motion := P.motion
  supported t x hx := P.fix_outside t x (fun hxK => hx (image_mono hKball hxK))

/-- Any coordinate diffeotopy supported in a compact subset of the open unit ball
extends through an oriented ball chart `β` to a `SupportedMotion` with exact
conjugation on the closed unit ball. -/
theorem exists_supportedMotion_in_ballChart {β : E4 → X} (hβ : IsBallChart o β)
    (Λ : Diffeotopy (𝓡 4) ∞ E4) {K : Set E4} (hK : IsCompact K)
    (hKball : K ⊆ ball (0 : E4) 1) (hfix : ∀ t z, z ∉ K → Λ (t, z) = z) :
    ∃ a : SupportedMotion X o, a.chart = β ∧
      (∀ t z, z ∈ closedBall (0 : E4) 1 → a.motion (t, β z) = β (Λ (t, z))) ∧
      (∀ t x, x ∉ β '' K → a.motion (t, x) = x) := by
  obtain ⟨U, hU, hBU, hinj, hloc⟩ := hβ
  let Uopen : TopologicalSpace.Opens E4 := ⟨U, hU⟩
  have hKU : K ⊆ (Uopen : Set E4) := hKball.trans (ball_subset_closedBall.trans hBU)
  obtain ⟨P⟩ := BallChartExtensionPackage.exists (U := Uopen) hinj
    (fun z hz => (hloc z hz).1) Λ hK hKU hfix
  exact ⟨P.toSupportedMotion ⟨U, hU, hBU, hinj, hloc⟩ hKball, rfl,
    fun t z hz => P.conj_on_U t z (hBU hz), P.fix_outside⟩

/-- Extending a compactly supported coordinate diffeotopy inside a ball chart
induces a single-step `BallSupportedChange` on any filling `F`. -/
theorem exists_ballSupportedChange_of_coord_motion {H : FramedLink → Type}
    {c : SurfaceData X} (F : Filling H X o c) {β : E4 → X} (hβ : IsBallChart o β)
    (Λ : Diffeotopy (𝓡 4) ∞ E4) {K : Set E4} (hK : IsCompact K)
    (hKball : K ⊆ ball (0 : E4) 1) (hfix : ∀ t z, z ∉ K → Λ (t, z) = z) :
    ∃ a : SupportedMotion X o, a.chart = β ∧
      BallSupportedChange F (move F a.motion) ∧
      (∀ t z, z ∈ closedBall (0 : E4) 1 → a.motion (t, β z) = β (Λ (t, z))) := by
  obtain ⟨a, hchart, hconj, _⟩ :=
    exists_supportedMotion_in_ballChart hβ Λ hK hKball hfix
  exact ⟨a, hchart, ballSupportedChange_move F a.isBallChart a.motion a.supported, hconj⟩

/-- Applying coordinate motion extension to the `i`-th input ball of a filling
`F` conjugates `F.chart i` by `Λ` while fixing every other closed input ball
`F.chart j '' closedBall 0 1` (`j ≠ i`) pointwise throughout time. -/
theorem exists_supportedMotion_on_filling_ball {H : FramedLink → Type}
    {c : SurfaceData X} (F : Filling H X o c) (i : Fin F.n)
    (Λ : Diffeotopy (𝓡 4) ∞ E4) {K : Set E4} (hK : IsCompact K)
    (hKball : K ⊆ ball (0 : E4) 1) (hfix : ∀ t z, z ∉ K → Λ (t, z) = z) :
    ∃ a : SupportedMotion X o, a.chart = F.chart i ∧
      BallSupportedChange F (move F a.motion) ∧
      (∀ t z, z ∈ closedBall (0 : E4) 1 → a.motion (t, F.chart i z) = F.chart i (Λ (t, z))) ∧
      (∀ j ≠ i, ∀ t, ∀ y ∈ closedBall (0 : E4) 1, a.motion (t, F.chart j y) = F.chart j y) := by
  obtain ⟨a, hchart, hconj, hout⟩ :=
    exists_supportedMotion_in_ballChart (F.isBallChart i) Λ hK hKball hfix
  refine ⟨a, hchart, ballSupportedChange_move F a.isBallChart a.motion a.supported, hconj, ?_⟩
  intro j hji t y hy
  refine hout t (F.chart j y) ?_
  rintro ⟨z, hz, hzy⟩
  have hdisj := F.disjoint hji
  exact disjoint_left.mp hdisj ⟨y, hy, rfl⟩ ⟨z, ball_subset_closedBall (hKball hz), hzy⟩

end BallChartExtension

/-! #### 2.3 Local disc factors, multi-region assembly & regular-cut avoidance (`LocalFactors`) -/

section LocalDiscFactors

variable {X : ClosedSmooth4} {H : FramedLink → Type} {o : X.Orientation}
  {c : SurfaceData X}

/-- Bundled ball-supported factor realizing a compact part of an oriented
target disc inside an oriented source disc (Paper F l.589, 597–601). -/
structure LocalDiscFactorPackage (o : X.Orientation)
    (f g : SmoothEmbedding (𝓡 4) (𝓡 4) ∞ E4 X) (A : Set E4) where
  /-- The constructed ball-supported ambient factor. -/
  factor : SupportedMotion X o
  /-- The factor's entire chart lies inside the source disc `range f`. -/
  chart_subset_source : range factor.chart ⊆ range f
  /-- Exact agreement of `factor.motion.final ∘ f` with `g` on `A`. -/
  eqOn_target : EqOn (factor.motion.final ∘ f) g A

/-- Construct a `LocalDiscFactorPackage` via
`LocalFactors.exists_supportedMotion_of_disc_placement`. -/
theorem LocalDiscFactorPackage.exists
    (f g : SmoothEmbedding (𝓡 4) (𝓡 4) ∞ E4 X) (hg : range g ⊆ range f)
    (hfo : TauCeti.Manifold.Orientation.IsOrientationPreservingAt stdOrientation o f 0)
    (hgo : TauCeti.Manifold.Orientation.IsOrientationPreservingAt stdOrientation o g 0)
    {A : Set E4} (hA : IsCompact A) :
    Nonempty (LocalDiscFactorPackage o f g A) := by
  obtain ⟨a, hsub, heq⟩ := exists_supportedMotion_of_disc_placement f g hg hfo hgo hA
  exact ⟨⟨a, hsub, heq⟩⟩

/-- Any `LocalDiscFactorPackage` fixes every point outside `range f` at all times. -/
theorem LocalDiscFactorPackage.fix_outside_source
    {f g : SmoothEmbedding (𝓡 4) (𝓡 4) ∞ E4 X} {A : Set E4}
    (P : LocalDiscFactorPackage o f g A) (t : I) {x : X} (hx : x ∉ range f) :
    P.factor.motion (t, x) = x :=
  P.factor.fix_of_chart_subset P.chart_subset_source t x hx

/-- Bundled finite-list assembly of independent local disc factors on pairwise
disjoint ambient regions `W i`. -/
structure DisjointLocalFactorsPackage {ι : Type*} (o : X.Orientation)
    (s : Finset ι) (W : ι → Set X) (f g : ι → E4 → X) (A : Set E4) where
  /-- Ordered finite list of ball-supported factors. -/
  factors : List (SupportedMotion X o)
  /-- Pointwise fixation outside `⋃ i ∈ s, W i` for all times. -/
  fix_outside : ∀ t x, (∀ i ∈ s, x ∉ W i) → SupportedMotion.composite factors (t, x) = x
  /-- Simultaneous matching on `A` for every region `i ∈ s`. -/
  eqOn_all : ∀ i ∈ s, EqOn ((SupportedMotion.composite factors).final ∘ f i) (g i) A

/-- Construct a `DisjointLocalFactorsPackage` from pairwise disjoint regions and
local `SupportedMotion` factors via `LocalFactors.exists_supported_factors_eqOn`. -/
theorem DisjointLocalFactorsPackage.exists {ι : Type*} (s : Finset ι) {W : ι → Set X}
    (hW : (s : Set ι).PairwiseDisjoint W) {f g : ι → E4 → X} {A : Set E4}
    (hf : ∀ i ∈ s, MapsTo (f i) A (W i)) (hg : ∀ i ∈ s, MapsTo (g i) A (W i))
    (hlocal : ∀ i ∈ s, ∃ a : SupportedMotion X o,
      range a.chart ⊆ W i ∧ EqOn (a.motion.final ∘ f i) (g i) A) :
    Nonempty (DisjointLocalFactorsPackage o s W f g A) := by
  obtain ⟨L, hfix, hmatch⟩ := exists_supported_factors_eqOn (o := o) s hW hf hg hlocal
  exact ⟨⟨L, hfix, hmatch⟩⟩

/-- Bundled ball-avoidance factorization for a filling `F`, avoiding a closed
set `Z` with dense complement while staying stationary outside an open region `O`
containing all original closed input balls (Paper F l.587–598, 700–701). -/
structure BallAvoidanceFactorizationPackage (F : Filling H X o c) (Z O : Set X) where
  /-- Finite ordered list of ball-supported ambient factors. -/
  factors : List (SupportedMotion X o)
  /-- Stationary outside `O` at all times. -/
  fix_outside_O : ∀ t x, x ∉ O → SupportedMotion.composite factors (t, x) = x
  /-- Every transported closed input ball avoids `Z`. -/
  balls_avoid : ∀ i,
    Disjoint ((SupportedMotion.transport F factors).chart i '' closedBall (0 : E4) 1) Z

/-- Construct a `BallAvoidanceFactorizationPackage` for any closed `Z` with
dense complement and any open region `O` containing all closed input balls. -/
theorem BallAvoidanceFactorizationPackage.exists (F : Filling H X o c)
    {Z O : Set X} (hZ : IsClosed Z) (hdense : Dense Zᶜ)
    (hO : IsOpen O) (hBO : ∀ i, F.chart i '' closedBall (0 : E4) 1 ⊆ O) :
    Nonempty (BallAvoidanceFactorizationPackage F Z O) := by
  obtain ⟨L, hfix, havoid⟩ := exists_supported_factors_balls_avoiding_in F hZ hdense hO hBO
  refine ⟨⟨L, hfix, ?_⟩⟩
  rw [SupportedMotion.transport_eq_move]
  exact havoid

/-- Every `BallAvoidanceFactorizationPackage` supplies an actual transported
filling that is simultaneously isotopic to `F`, `EqvGen BallSupportedChange`-
equivalent to `F`, and disjoint from `Z` on every closed input ball. -/
theorem BallAvoidanceFactorizationPackage.isotopic_and_eqvGen
    {F : Filling H X o c} {Z O : Set X}
    (P : BallAvoidanceFactorizationPackage F Z O) :
    let G := SupportedMotion.transport F P.factors
    F.Isotopic G ∧ Relation.EqvGen BallSupportedChange F G ∧
      (∀ i, Disjoint (G.chart i '' closedBall (0 : E4) 1) Z) :=
  ⟨isotopic_transport F P.factors, SupportedMotion.eqvGen_transport P.factors F, P.balls_avoid⟩

/-- Every regular zero level of a continuous height function is closed with
dense complement, so all input balls of a filling can be cleared from it by a
finite sequence of ball-supported factors stationary outside `O`
(Paper F l.587–598, 700–701). -/
theorem exists_ballAvoidance_regular_cut_in (F : Filling H X o c)
    (height : X → ℝ) (hcont : Continuous height)
    (hreg : ∀ x, height x = 0 → mfderiv (𝓡 4) 𝓘(ℝ, ℝ) height x ≠ 0)
    {O : Set X} (hO : IsOpen O) (hBO : ∀ i, F.chart i '' closedBall (0 : E4) 1 ⊆ O) :
    Nonempty (BallAvoidanceFactorizationPackage F (height ⁻¹' {0}) O) :=
  BallAvoidanceFactorizationPackage.exists F
    (isClosed_singleton.preimage hcont) (dense_compl_regular_cut height hreg) hO hBO

/-- Global version of regular-cut avoidance on a closed four-manifold: produces
a locally generated isotopic filling whose input balls completely avoid the
regular zero level `height ⁻¹' {0}`. -/
theorem exists_isotopic_locally_generated_avoiding_regular_cut (F : Filling H X o c)
    (height : X → ℝ) (hcont : Continuous height)
    (hreg : ∀ x, height x = 0 → mfderiv (𝓡 4) 𝓘(ℝ, ℝ) height x ≠ 0) :
    ∃ G : Filling H X o c, F.Isotopic G ∧
      Relation.EqvGen BallSupportedChange F G ∧
      ∀ i, Disjoint (G.chart i '' closedBall (0 : E4) 1) (height ⁻¹' {0}) :=
  exists_isotopic_locally_generated_balls_avoiding F
    (isClosed_singleton.preimage hcont) (dense_compl_regular_cut height hreg)

/-- Combining `BallCharts.exists_disc_placements_avoiding_in` with
`DiscPlacementData` yields oriented disc placement data inside any preconnected
open region `O` avoiding any closed set with dense complement. -/
theorem exists_discPlacementData_avoiding_in (F : Filling H X o c)
    {Z O : Set X} (hZ : IsClosed Z) (hdense : Dense Zᶜ)
    (hO : IsOpen O) (hOc : IsPreconnected O)
    (hBO : ∀ i, F.chart i '' closedBall (0 : E4) 1 ⊆ O) :
    Nonempty (DiscPlacementData F O Z) := by
  obtain ⟨f, g, A, hfd, hgd, hfo, hgo, hA, hcov, hgf, havoid, hfO⟩ :=
    exists_disc_placements_avoiding_in F hZ hdense hO hBO
  exact ⟨⟨hO, hOc, f, g, hfd, hgd, hfO, fun i => (hgf i).trans (hfO i),
    hfo, hgo, A, hA, hcov, havoid⟩⟩

/-- Every filling admits `DiscPlacementData` avoiding any regular zero level
globally on the connected closed four-manifold `X`. -/
theorem exists_discPlacementData_avoiding_regular_cut (F : Filling H X o c)
    (height : X → ℝ) (hcont : Continuous height)
    (hreg : ∀ x, height x = 0 → mfderiv (𝓡 4) 𝓘(ℝ, ℝ) height x ≠ 0) :
    Nonempty (DiscPlacementData F univ (height ⁻¹' {0})) :=
  exists_discPlacementData_avoiding_in F (isClosed_singleton.preimage hcont)
    (dense_compl_regular_cut height hreg) isOpen_univ isPreconnected_univ
    (fun _ => subset_univ _)

/-- Every nonempty open set in `X` meets the complement of any regular zero
level, and therefore contains an oriented ball chart disjoint from the cut. -/
theorem exists_ballChart_avoiding_regular_cut (height : X → ℝ) (hcont : Continuous height)
    (hreg : ∀ x, height x = 0 → mfderiv (𝓡 4) 𝓘(ℝ, ℝ) height x ≠ 0)
    {V : Set X} (hV : IsOpen V) (hne : V.Nonempty) :
    ∃ β : E4 → X, IsBallChart o β ∧ range β ⊆ V ∧
      Disjoint (range β) (height ⁻¹' {0}) := by
  obtain ⟨x, hxV, hx0⟩ := exists_nonzero_height_in_open height hreg hV hne
  have hopen : IsOpen (V ∩ (height ⁻¹' {0})ᶜ) :=
    hV.inter (isClosed_singleton.preimage hcont).isOpen_compl
  obtain ⟨β, hβ, -, hβsub⟩ := exists_ballChart_mem_open (o := o) hopen ⟨hxV, hx0⟩
  exact ⟨β, hβ, hβsub.trans inter_subset_left,
    disjoint_left.mpr fun _ h1 h2 => (hβsub h1).2 h2⟩

end LocalDiscFactors

end BallChartsAndLocalFactors

/-! ### Section 3: Small Displacements, Quantitative Cutoffs, Time Subdivision & C¹ Charts -/

section SmallDisplacementCutoffAndTimeCharts

/-! #### 3.1 Lipschitz-small displacement interpolations (`SmallDisplacement`) -/

section SmallDisplacementLaws

/-- Smooth transition interpolation starts at the identity on `E4`. -/
theorem smallDisplacementMotion_apply_zero {u : E4 → E4} {K : ℝ≥0}
    (hu : ContDiff ℝ ∞ u) (hlip : LipschitzWith K u) (hK : K < 1) (x : E4) :
    smallDisplacementMotion hu hlip hK (0, x) = x := by
  simp

/-- Smooth transition interpolation evaluates to `x + u x` at time `1`. -/
theorem smallDisplacementMotion_apply_one {u : E4 → E4} {K : ℝ≥0}
    (hu : ContDiff ℝ ∞ u) (hlip : LipschitzWith K u) (hK : K < 1) (x : E4) :
    smallDisplacementMotion hu hlip hK (1, x) = x + u x := by
  simp [smallDisplacementMotion_apply]

/-- The inverse interpolation also fixes every zero of `u` at every time. -/
theorem smallDisplacementMotion_symm_fix {u : E4 → E4} {K : ℝ≥0}
    (hu : ContDiff ℝ ∞ u) (hlip : LipschitzWith K u) (hK : K < 1)
    {x : E4} (hx : u x = 0) (t : I) :
    (smallDisplacementMotion hu hlip hK).symm (t, x) = x :=
  (smallDisplacementMotion hu hlip hK).symm_apply_eq_self_iff.mpr
    (smallDisplacementMotion_fix hu hlip hK hx t)

/-- At time `1`, every zero of `u` is fixed by the final diffeomorphism. -/
theorem smallDisplacementMotion_final_fix {u : E4 → E4} {K : ℝ≥0}
    (hu : ContDiff ℝ ∞ u) (hlip : LipschitzWith K u) (hK : K < 1)
    {x : E4} (hx : u x = 0) :
    (smallDisplacementMotion hu hlip hK).final x = x := by
  rw [smallDisplacementMotion_final, hx, add_zero]

/-- Outside `tsupport u`, `smallDisplacementMotion` fixes every point for all
times. -/
theorem smallDisplacementMotion_fix_outside_tsupport {u : E4 → E4} {K : ℝ≥0}
    (hu : ContDiff ℝ ∞ u) (hlip : LipschitzWith K u) (hK : K < 1)
    {x : E4} (hx : x ∉ tsupport u) (t : I) :
    smallDisplacementMotion hu hlip hK (t, x) = x :=
  smallDisplacementMotion_fix hu hlip hK (image_eq_zero_of_notMem_tsupport hx) t

/-- Distance moved by `smallDisplacementMotion` at any time `t` is bounded by
`‖u x‖`. -/
theorem norm_smallDisplacementMotion_sub_le {u : E4 → E4} {K : ℝ≥0}
    (hu : ContDiff ℝ ∞ u) (hlip : LipschitzWith K u) (hK : K < 1)
    (t : I) (x : E4) :
    ‖smallDisplacementMotion hu hlip hK (t, x) - x‖ ≤ ‖u x‖ := by
  rw [smallDisplacementMotion_apply, add_sub_cancel_left, norm_smul]
  calc
    ‖Real.smoothTransition (t : ℝ)‖ * ‖u x‖ ≤ 1 * ‖u x‖ :=
      mul_le_mul_of_nonneg_right (norm_smoothTransition_le_one (t : ℝ)) (norm_nonneg _)
    _ = ‖u x‖ := one_mul _

/-- Joint smoothness of both forward and inverse maps of `smallDisplacementMotion`
on `I × E4`. -/
theorem smallDisplacementMotion_joint_smooth {u : E4 → E4} {K : ℝ≥0}
    (hu : ContDiff ℝ ∞ u) (hlip : LipschitzWith K u) (hK : K < 1) :
    ContMDiff ((𝓡∂ 1).prod (𝓡 4)) (𝓡 4) ∞ (fun p : I × E4 =>
      (hlip.idAddSmulHomeomorph hK (Real.smoothTransition (p.1 : ℝ))
        (norm_smoothTransition_le_one p.1)).symm p.2) ∧
    ContDiff ℝ ∞ (fun q : ℝ × E4 =>
      (hlip.idAddSmulHomeomorph hK (Real.smoothTransition q.1)
        (norm_smoothTransition_le_one q.1)).symm q.2) :=
  ⟨contMDiff_smallDisplacement_inverse hu hlip hK,
    contDiff_smallDisplacement_inverse hu hlip hK⟩

/-- Bundled ball-supported ambient factor extending a compactly supported
Lipschitz-small displacement `u` inside an oriented global disc `f`. -/
structure SmallDisplacementFactorPackage {X : ClosedSmooth4} (o : X.Orientation)
    (f : SmoothEmbedding (𝓡 4) (𝓡 4) ∞ E4 X) (u : E4 → E4) where
  /-- The extended ball-supported ambient factor. -/
  factor : SupportedMotion X o
  /-- Confinement of the factor's ball chart inside `range f`. -/
  chart_subset : range factor.chart ⊆ range f
  /-- Exact coordinate interpolation formula on `range f` at all times. -/
  coord_formula : ∀ t y,
    factor.motion (t, f y) = f (y + Real.smoothTransition (t : ℝ) • u y)

/-- Construct a `SmallDisplacementFactorPackage` from a compactly supported
smooth displacement with Lipschitz constant `K < 1`. -/
theorem SmallDisplacementFactorPackage.exists {X : ClosedSmooth4} {o : X.Orientation}
    (f : SmoothEmbedding (𝓡 4) (𝓡 4) ∞ E4 X)
    (hfo : TauCeti.Manifold.Orientation.IsOrientationPreservingAt stdOrientation o f 0)
    {u : E4 → E4} {K : ℝ≥0} (hu : ContDiff ℝ ∞ u) (hcompact : HasCompactSupport u)
    (hlip : LipschitzWith K u) (hK : K < 1) :
    Nonempty (SmallDisplacementFactorPackage o f u) := by
  obtain ⟨a, hsub, hform⟩ :=
    exists_supportedMotion_smallDisplacement f hfo hu hcompact hlip hK
  exact ⟨⟨a, hsub, hform⟩⟩

/-- Construct a `SmallDisplacementFactorPackage` directly from a uniform
operator-norm bound `‖fderiv ℝ u x‖ ≤ K < 1` via
`lipschitzWith_of_smallDisplacement_fderiv`. -/
theorem SmallDisplacementFactorPackage.exists_of_fderiv_bound
    {X : ClosedSmooth4} {o : X.Orientation}
    (f : SmoothEmbedding (𝓡 4) (𝓡 4) ∞ E4 X)
    (hfo : TauCeti.Manifold.Orientation.IsOrientationPreservingAt stdOrientation o f 0)
    {u : E4 → E4} {K : ℝ≥0} (hu : ContDiff ℝ ∞ u) (hcompact : HasCompactSupport u)
    (hbound : ∀ x, ‖fderiv ℝ u x‖ ≤ (K : ℝ)) (hK : K < 1) :
    Nonempty (SmallDisplacementFactorPackage o f u) :=
  SmallDisplacementFactorPackage.exists f hfo hu hcompact
    (lipschitzWith_of_smallDisplacement_fderiv hu hbound) hK

/-- The endpoint of a `SmallDisplacementFactorPackage` acts on `range f` by
`f y ↦ f (y + u y)`. -/
theorem SmallDisplacementFactorPackage.final_apply_disc
    {X : ClosedSmooth4} {o : X.Orientation}
    {f : SmoothEmbedding (𝓡 4) (𝓡 4) ∞ E4 X} {u : E4 → E4}
    (P : SmallDisplacementFactorPackage o f u) (y : E4) :
    P.factor.motion.final (f y) = f (y + u y) := by
  rw [Diffeotopy.final_apply, P.coord_formula 1 y]
  simp

/-- Every zero of `u` gives a globally fixed point of the ambient factor at all
times. -/
theorem SmallDisplacementFactorPackage.fix_of_zero
    {X : ClosedSmooth4} {o : X.Orientation}
    {f : SmoothEmbedding (𝓡 4) (𝓡 4) ∞ E4 X} {u : E4 → E4}
    (P : SmallDisplacementFactorPackage o f u) {y : E4} (hy : u y = 0) (t : I) :
    P.factor.motion (t, f y) = f y := by
  rw [P.coord_formula t y, hy, smul_zero, add_zero]

/-- Every point outside `range f` is fixed at all times by the ambient factor. -/
theorem SmallDisplacementFactorPackage.fix_outside_disc
    {X : ClosedSmooth4} {o : X.Orientation}
    {f : SmoothEmbedding (𝓡 4) (𝓡 4) ∞ E4 X} {u : E4 → E4}
    (P : SmallDisplacementFactorPackage o f u) (t : I) {x : X} (hx : x ∉ range f) :
    P.factor.motion (t, x) = x :=
  P.factor.fix_of_chart_subset P.chart_subset t x hx

end SmallDisplacementLaws

/-! #### 3.2 Quantitative C¹ cutoff thresholds & left-residual calculus (`CutoffFactors`) -/

section CutoffFactorLaws

/-- Bundled quantitative `C¹` threshold `ε > 0` for a smooth compactly
supported cutoff `χ : E4 → ℝ`, guaranteeing that every `ε`-close coordinate map
localizes to a smooth, compactly supported, `(1/2)`-Lipschitz displacement. -/
structure CutoffThresholdPackage (χ : E4 → ℝ) where
  /-- Strictly positive `C¹` smallness threshold. -/
  eps : ℝ
  /-- Positivity of the threshold. -/
  eps_pos : 0 < eps
  /-- Localized smoothness, compact support, and `(1/2)`-Lipschitz control. -/
  localized : ∀ g : E4 → E4,
    (∀ x ∈ tsupport χ, ContDiffAt ℝ ∞ g x) →
    (∀ x ∈ tsupport χ, ‖g x - x‖ ≤ eps) →
    (∀ x ∈ tsupport χ, ‖fderiv ℝ g x - ContinuousLinearMap.id ℝ E4‖ ≤ eps) →
    ContDiff ℝ ∞ (fun x => χ x • (g x - x)) ∧
    HasCompactSupport (fun x => χ x • (g x - x)) ∧
    LipschitzWith (1 / 2) (fun x => χ x • (g x - x))

/-- Every smooth compactly supported scalar cutoff `χ` admits a
`CutoffThresholdPackage`. -/
theorem CutoffThresholdPackage.exists {χ : E4 → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hcompact : HasCompactSupport χ) :
    Nonempty (CutoffThresholdPackage χ) := by
  obtain ⟨ε, hε, hloc⟩ := exists_lipschitz_cutoff_displacement hχ hcompact
  exact ⟨⟨ε, hε, hloc⟩⟩

/-- Bundled ambient cutoff `SupportedMotion` realizing a coordinate map `g` on
the plateau `{y | χ y = 1}` inside an oriented global disc `f`. -/
structure CutoffFactorPackage {X : ClosedSmooth4} (o : X.Orientation)
    (f : SmoothEmbedding (𝓡 4) (𝓡 4) ∞ E4 X) (χ : E4 → ℝ) (g : E4 → E4) where
  /-- The constructed ball-supported ambient factor. -/
  factor : SupportedMotion X o
  /-- The factor's ball chart lies inside `range f`. -/
  chart_subset : range factor.chart ⊆ range f
  /-- Exact smooth coordinate interpolation on `range f` for all times. -/
  coord_formula : ∀ t y,
    factor.motion (t, f y) = f (y + Real.smoothTransition (t : ℝ) • (χ y • (g y - y)))
  /-- Exact endpoint agreement with `f ∘ g` on the plateau `{y | χ y = 1}`. -/
  agree_plateau : ∀ y, χ y = 1 → factor.motion.final (f y) = f (g y)
  /-- Fixed points of `g` remain fixed throughout the interpolation. -/
  preserve_fix : ∀ t y, g y = y → factor.motion (t, f y) = f y

/-- Construct a `CutoffFactorPackage` uniformly for all `C¹`-small coordinate
maps `g` on `tsupport χ` via `CutoffFactors.exists_supportedMotion_cutoff`. -/
theorem exists_cutoffFactorPackage_uniform {X : ClosedSmooth4} {o : X.Orientation}
    (f : SmoothEmbedding (𝓡 4) (𝓡 4) ∞ E4 X)
    (hfo : TauCeti.Manifold.Orientation.IsOrientationPreservingAt stdOrientation o f 0)
    {χ : E4 → ℝ} (hχ : ContDiff ℝ ∞ χ) (hcompact : HasCompactSupport χ) :
    ∃ ε > 0, ∀ g : E4 → E4,
      (∀ x ∈ tsupport χ, ContDiffAt ℝ ∞ g x) →
      (∀ x ∈ tsupport χ, ‖g x - x‖ ≤ ε) →
      (∀ x ∈ tsupport χ, ‖fderiv ℝ g x - ContinuousLinearMap.id ℝ E4‖ ≤ ε) →
      Nonempty (CutoffFactorPackage o f χ g) := by
  obtain ⟨ε, hε, hbuild⟩ := exists_supportedMotion_cutoff f hfo hχ hcompact
  refine ⟨ε, hε, fun g hg hg₀ hg₁ => ?_⟩
  obtain ⟨a, hsub, hform, hplat, hfix⟩ := hbuild g hg hg₀ hg₁
  exact ⟨⟨a, hsub, hform, hplat, hfix⟩⟩

/-- Every `CutoffFactorPackage` fixes points outside `range f` and also fixes
every point `f y` with `y ∉ tsupport χ` at all times. -/
theorem CutoffFactorPackage.fix_outside_support {X : ClosedSmooth4} {o : X.Orientation}
    {f : SmoothEmbedding (𝓡 4) (𝓡 4) ∞ E4 X} {χ : E4 → ℝ} {g : E4 → E4}
    (P : CutoffFactorPackage o f χ g) :
    (∀ t, ∀ x ∉ range f, P.factor.motion (t, x) = x) ∧
    (∀ t, ∀ y ∉ tsupport χ, P.factor.motion (t, f y) = f y) := by
  refine ⟨fun t x hx => P.factor.fix_of_chart_subset P.chart_subset t x hx, ?_⟩
  intro t y hy
  rw [P.coord_formula t y, image_eq_zero_of_notMem_tsupport hy, zero_smul, smul_zero, add_zero]

/-- Stripping a single `SupportedMotion` factor `a` from `Φ` splits filling
transport `move F Φ` into moving by the left residual `Φ.trans a.motion.symm`
followed by `a.motion`. -/
theorem move_eq_move_residual_factor {X : ClosedSmooth4} {H : FramedLink → Type}
    {o : X.Orientation} {c : SurfaceData X}
    (F : Filling H X o c) (Φ : Diffeotopy (𝓡 4) ∞ X) (a : SupportedMotion X o) :
    move (move F (Φ.trans a.motion.symm)) a.motion = move F Φ := by
  rw [move_move]
  apply move_eq_of_final_eq
  rw [Diffeotopy.final_trans]
  exact residual_final_recover Φ a

/-- If `Φ.final` agrees with `a.motion.final` on a set `S`, then the left
residual `Φ.trans a.motion.symm` fixes every point of `S` at time `1`, while
preserving every common globally fixed point of `Φ` and `a` at all times. -/
theorem residual_kills_agreement_and_preserves_fixed {X : ClosedSmooth4}
    {o : X.Orientation} (Φ : Diffeotopy (𝓡 4) ∞ X) (a : SupportedMotion X o)
    {S : Set X} (hagree : ∀ x ∈ S, Φ.final x = a.motion.final x) :
    (∀ x ∈ S, (Φ.trans a.motion.symm).final x = x) ∧
    (∀ x, (∀ t, Φ (t, x) = x) → (∀ t, a.motion (t, x) = x) →
      ∀ t, (Φ.trans a.motion.symm) (t, x) = x) ∧
    (Φ.trans a.motion.symm).final.trans a.motion.final = Φ.final :=
  ⟨fun x hx => residual_final_fix_of_agree Φ a (hagree x hx),
    fun _ hΦ ha t => residual_fix Φ a hΦ ha t,
    residual_final_recover Φ a⟩

/-- Multi-step left-residual recovery: stripping an entire list `L` via
`reverseInvFactors L` and re-applying `L` recovers `Φ.final` exactly. -/
theorem residual_list_final_recover {X : ClosedSmooth4} {o : X.Orientation}
    (Φ : Diffeotopy (𝓡 4) ∞ X) (L : List (SupportedMotion X o)) :
    (Φ.trans (SupportedMotion.composite (reverseInvFactors L))).final.trans
      (SupportedMotion.composite L).final = Φ.final := by
  rw [Diffeotopy.final_trans, composite_reverseInvFactors_final, Diffeomorph.trans_assoc,
    Diffeomorph.symm_trans_self, Diffeomorph.trans_refl]

/-- Any point fixed throughout time by `Φ` and by every factor in `L` is fixed
throughout time by the list residual `Φ.trans (composite (reverseInvFactors L))`. -/
theorem residual_list_fix {X : ClosedSmooth4} {o : X.Orientation}
    (Φ : Diffeotopy (𝓡 4) ∞ X) (L : List (SupportedMotion X o)) {x : X}
    (hΦ : ∀ t, Φ (t, x) = x) (hL : ∀ a ∈ L, ∀ t, a.motion (t, x) = x) (t : I) :
    (Φ.trans (SupportedMotion.composite (reverseInvFactors L))) (t, x) = x := by
  rw [Diffeotopy.trans_apply, hΦ t]
  refine composite_fix_of_all_fix (reverseInvFactors L) ?_ t
  intro b hb s
  simp only [reverseInvFactors, List.mem_reverse, List.mem_map] at hb
  obtain ⟨a, ha, rfl⟩ := hb
  exact a.motion.symm_apply_eq_self_iff.mpr (hL a ha s)

end CutoffFactorLaws

/-! #### 3.3 Monotone time subdivisions & telescoping increments (`TimeSubdivision`) -/

section TimeSubdivisionLaws

variable {X : ClosedSmooth4}

/-- For `a ≤ b`, every affine time `intervalTime a b t` lies in `Icc a b`. -/
theorem intervalTime_mem_Icc {a b : I} (hab : a ≤ b) (t : I) :
    intervalTime a b t ∈ Icc a b :=
  ⟨Set.Icc.le_convexComb hab t, Set.Icc.convexComb_le hab t⟩

/-- The degenerate increment `timeIncrement Φ a a` has identity endpoint. -/
theorem timeIncrement_self_final (Φ : Diffeotopy (𝓡 4) ∞ X) (a : I) :
    (timeIncrement Φ a a).final = Diffeomorph.refl (𝓡 4) X ∞ := by
  rw [timeIncrement_final, Diffeomorph.symm_trans_self]

/-- The full-interval increment `timeIncrement Φ 0 1` has endpoint `Φ.final`. -/
theorem timeIncrement_zero_one_final (Φ : Diffeotopy (𝓡 4) ∞ X) :
    (timeIncrement Φ 0 1).final = Φ.final := by
  rw [timeIncrement_final, Diffeotopy.timeSlice_zero, Diffeomorph.symm_refl,
    Diffeomorph.refl_trans, ← Diffeotopy.final_def]

/-- Exact cocycle law for time-increment endpoints: composing `[a, b]` with
`[b, c]` telescopes to `[a, c]` without assuming commutativity. -/
theorem timeIncrement_final_trans (Φ : Diffeotopy (𝓡 4) ∞ X) (a b c : I) :
    (timeIncrement Φ a b).final.trans (timeIncrement Φ b c).final =
      (timeIncrement Φ a c).final := by
  rw [timeIncrement_final, timeIncrement_final, timeIncrement_final,
    Diffeomorph.trans_assoc, ← Diffeomorph.trans_assoc (Φ.timeSlice b),
    Diffeomorph.self_trans_symm, Diffeomorph.refl_trans]

/-- Reversing the endpoints of `timeIncrement` inverts its final diffeomorphism. -/
theorem timeIncrement_symm_final (Φ : Diffeotopy (𝓡 4) ∞ X) (a b : I) :
    (timeIncrement Φ a b).symm.final = (timeIncrement Φ b a).final := by
  rw [Diffeotopy.final_symm, timeIncrement_final, timeIncrement_final]
  have hinv : ((Φ.timeSlice b).symm.trans (Φ.timeSlice a)).trans
      ((Φ.timeSlice a).symm.trans (Φ.timeSlice b)) = Diffeomorph.refl (𝓡 4) X ∞ := by
    rw [Diffeomorph.trans_assoc, ← Diffeomorph.trans_assoc (Φ.timeSlice a),
      Diffeomorph.self_trans_symm, Diffeomorph.refl_trans, Diffeomorph.symm_trans_self]
  calc
    ((Φ.timeSlice a).symm.trans (Φ.timeSlice b)).symm
      = (Diffeomorph.refl (𝓡 4) X ∞).trans
          ((Φ.timeSlice a).symm.trans (Φ.timeSlice b)).symm := (Diffeomorph.refl_trans _).symm
    _ = (((Φ.timeSlice b).symm.trans (Φ.timeSlice a)).trans
          ((Φ.timeSlice a).symm.trans (Φ.timeSlice b))).trans
          ((Φ.timeSlice a).symm.trans (Φ.timeSlice b)).symm := by rw [hinv]
    _ = (Φ.timeSlice b).symm.trans (Φ.timeSlice a) := by
        rw [Diffeomorph.trans_assoc, Diffeomorph.self_trans_symm, Diffeomorph.trans_refl]

/-- Every time composite `timeComposite Φ τ n` fixes every globally fixed point
of `Φ` throughout time. -/
theorem timeComposite_fix (Φ : Diffeotopy (𝓡 4) ∞ X) (τ : ℕ → I) {x : X}
    (hx : ∀ t, Φ (t, x) = x) (n : ℕ) (t : I) :
    timeComposite Φ τ n (t, x) = x := by
  induction n with
  | zero => exact Diffeotopy.refl_apply (t, x)
  | succ n ih =>
    simpa only [timeComposite, Diffeotopy.trans_apply, ih] using
      timeIncrement_fix Φ (τ n) (τ (n + 1)) hx t

/-- When `τ 0 = 0` and `τ N = 1`, `timeComposite Φ τ N` recovers `Φ.final`
exactly and therefore produces the exact same transported filling `move F Φ`. -/
theorem move_timeComposite_eq {H : FramedLink → Type} {o : X.Orientation}
    {c : SurfaceData X} (F : Filling H X o c) (Φ : Diffeotopy (𝓡 4) ∞ X)
    {τ : ℕ → I} (h0 : τ 0 = 0) {N : ℕ} (hN : τ N = 1) :
    (timeComposite Φ τ N).final = Φ.final ∧
      move F (timeComposite Φ τ N) = move F Φ := by
  have hfin : (timeComposite Φ τ N).final = Φ.final :=
    (timeComposite_final Φ τ h0 N).trans
      ((congrArg Φ.timeSlice hN).trans Φ.final_def.symm)
  exact ⟨hfin, move_eq_of_final_eq F hfin⟩

/-- Bundled finite monotone time subdivision making every subinterval increment
uniformly small in an open diagonal neighborhood `U ⊆ X × X` on a compact set `K`. -/
structure TimeSubdivisionPackage (Φ : Diffeotopy (𝓡 4) ∞ X) (K : Set X)
    (U : Set (X × X)) where
  /-- Number of time steps. -/
  steps : ℕ
  /-- Strictly positive step count. -/
  steps_pos : 0 < steps
  /-- Monotone subdivision schedule `ℕ → I`. -/
  times : ℕ → I
  /-- Initial time is `0`. -/
  times_zero : times 0 = 0
  /-- Schedule is monotone. -/
  times_mono : Monotone times
  /-- Terminal time at `steps` is `1`. -/
  times_end : times steps = 1
  /-- Telescoping composite endpoint equals `Φ.final`. -/
  composite_final : (timeComposite Φ times steps).final = Φ.final
  /-- Every subinterval increment stays inside `U` on `K` throughout time. -/
  increment_small : ∀ n, ∀ t, ∀ x ∈ K,
    (timeIncrement Φ (times n) (times (n + 1)) (t, x), x) ∈ U

/-- Construct a `TimeSubdivisionPackage` via
`TimeSubdivision.exists_time_subdivision_small`. -/
theorem TimeSubdivisionPackage.exists (Φ : Diffeotopy (𝓡 4) ∞ X)
    {K : Set X} (hK : IsCompact K) {U : Set (X × X)} (hU : IsOpen U)
    (hdiag : ∀ x ∈ K, (x, x) ∈ U) :
    Nonempty (TimeSubdivisionPackage Φ K U) := by
  obtain ⟨N, τ, hN, h0, hmono, h1, hfin, hsmall⟩ :=
    exists_time_subdivision_small Φ hK hU hdiag
  exact ⟨⟨N, hN, τ, h0, hmono, h1, hfin, hsmall⟩⟩

/-- Every `TimeSubdivisionPackage` preserves all globally fixed points of `Φ`
both in every subinterval increment and in the full `timeComposite`. -/
theorem TimeSubdivisionPackage.preserves_fixed {Φ : Diffeotopy (𝓡 4) ∞ X}
    {K : Set X} {U : Set (X × X)} (P : TimeSubdivisionPackage Φ K U)
    {x : X} (hx : ∀ t, Φ (t, x) = x) :
    (∀ n t, timeIncrement Φ (P.times n) (P.times (n + 1)) (t, x) = x) ∧
    (∀ n t, timeComposite Φ P.times n (t, x) = x) :=
  ⟨fun n t => timeIncrement_fix Φ (P.times n) (P.times (n + 1)) hx t,
    fun n t => timeComposite_fix Φ P.times hx n t⟩

end TimeSubdivisionLaws

/-! #### 3.4 Uniform C¹ chartwise time subdivision & cutoff bridge (`TimeCharts`) -/

section TimeChartLaws

variable {X : ClosedSmooth4}

/-- `chartQuotient Φ ψ (a, b) y` agrees with reading the final diffeomorphism of
`timeIncrement Φ a b` in the chart `ψ`. -/
theorem chartQuotient_eq_timeIncrement_final (Φ : Diffeotopy (𝓡 4) ∞ X)
    (ψ : PartialDiffeomorph (𝓡 4) (𝓡 4) E4 X ∞) (a b : I) (y : E4) :
    chartQuotient Φ ψ (a, b) y = ψ.symm ((timeIncrement Φ a b).final (ψ y)) := by
  rw [chartQuotient, timeIncrement_final]
  simp [Diffeotopy.timeSlice_apply, Diffeotopy.symm_timeSlice_apply]

/-- `ChartSmall` is monotone in the threshold `ε`. -/
theorem chartSmall_mono {Φ : Diffeotopy (𝓡 4) ∞ X}
    {ψ : PartialDiffeomorph (𝓡 4) (𝓡 4) E4 X ∞} {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂)
    {q : (I × I) × E4} (h : ChartSmall Φ ψ ε₁ q) : ChartSmall Φ ψ ε₂ q :=
  ⟨h.1, h.2.1, h.2.2.1.trans_le hε, h.2.2.2.trans_le hε⟩

/-- On the time diagonal `(t, t)`, every chart point satisfies `ChartSmall` for
any strictly positive `ε`. -/
theorem chartSmall_diag (Φ : Diffeotopy (𝓡 4) ∞ X)
    (ψ : PartialDiffeomorph (𝓡 4) (𝓡 4) E4 X ∞) {ε : ℝ} (hε : 0 < ε)
    (t : I) {y : E4} (hy : y ∈ ψ.source) :
    ChartSmall Φ ψ ε ((t, t), y) := by
  refine ⟨hy, ?_, ?_, ?_⟩
  · simpa only [Φ.apply_symm_apply_mk] using ψ.map_source hy
  · simpa only [chartQuotient_diag Φ ψ t hy, sub_self, norm_zero] using hε
  · simpa only [fderiv_chartQuotient_diag Φ ψ t hy, sub_self, norm_zero] using hε

/-- Whenever `ChartSmall Φ ψ ε (p, y)` holds, the spatial slice
`chartQuotient Φ ψ p` is `ContDiffAt ℝ ∞` at `y`. -/
theorem chartSmall_contDiffAt {Φ : Diffeotopy (𝓡 4) ∞ X}
    {ψ : PartialDiffeomorph (𝓡 4) (𝓡 4) E4 X ∞} {ε : ℝ} {p : I × I} {y : E4}
    (h : ChartSmall Φ ψ ε (p, y)) :
    ContDiffAt ℝ ∞ (chartQuotient Φ ψ p) y := by
  have hjoint := contMDiffAt_chartQuotient Φ ψ (q := (p, y)) h.1 h.2.1
  have hslice : ContMDiffAt (𝓡 4) (𝓡 4) ∞ (chartQuotient Φ ψ p) y :=
    hjoint.comp y (contMDiffAt_const.prodMk contMDiffAt_id)
  exact contMDiffAt_iff_contDiffAt.mp hslice

/-- Bundled uniform `C¹` chartwise time subdivision over a finite family of
coordinate charts `ψ i`, compact coordinate sets `K i`, and positive thresholds
`ε i` (Paper F l.587–601, GM.6a). -/
structure ChartSubdivisionPackage {ι : Type*} (Φ : Diffeotopy (𝓡 4) ∞ X)
    (ψ : ι → PartialDiffeomorph (𝓡 4) (𝓡 4) E4 X ∞)
    (K : ι → Set E4) (ε : ι → ℝ) where
  /-- Number of time steps. -/
  steps : ℕ
  /-- Strictly positive step count. -/
  steps_pos : 0 < steps
  /-- Monotone subdivision schedule. -/
  times : ℕ → I
  /-- Initial time is `0`. -/
  times_zero : times 0 = 0
  /-- Schedule is monotone. -/
  times_mono : Monotone times
  /-- Terminal time at `steps` is `1`. -/
  times_end : times steps = 1
  /-- Telescoping endpoint recovers `Φ.final`. -/
  composite_final : (timeComposite Φ times steps).final = Φ.final
  /-- Uniform `ChartSmall` bounds across all steps, intermediate times, and charts. -/
  chart_small : ∀ n, ∀ s ∈ Icc (times n) (times (n + 1)), ∀ i, ∀ y ∈ K i,
    ChartSmall Φ (ψ i) (ε i) ((times n, s), y)

/-- Construct a `ChartSubdivisionPackage` via
`TimeCharts.exists_time_subdivision_charts`. -/
theorem ChartSubdivisionPackage.exists {ι : Type*} [Finite ι]
    (Φ : Diffeotopy (𝓡 4) ∞ X)
    (ψ : ι → PartialDiffeomorph (𝓡 4) (𝓡 4) E4 X ∞)
    (K : ι → Set E4) (hK : ∀ i, IsCompact (K i))
    (hsource : ∀ i, K i ⊆ (ψ i).source) (ε : ι → ℝ) (hε : ∀ i, 0 < ε i) :
    Nonempty (ChartSubdivisionPackage Φ ψ K ε) := by
  obtain ⟨N, τ, hN, h0, hmono, h1, hfin, hsmall⟩ :=
    exists_time_subdivision_charts Φ ψ K hK hsource ε hε
  exact ⟨⟨N, hN, τ, h0, hmono, h1, hfin, hsmall⟩⟩

/-- Evaluating a `ChartSubdivisionPackage` at the right endpoint `times (n + 1)`
of each step gives `ChartSmall` for every increment `(times n, times (n + 1))`. -/
theorem ChartSubdivisionPackage.step_endpoint_small {ι : Type*}
    {Φ : Diffeotopy (𝓡 4) ∞ X}
    {ψ : ι → PartialDiffeomorph (𝓡 4) (𝓡 4) E4 X ∞}
    {K : ι → Set E4} {ε : ι → ℝ}
    (P : ChartSubdivisionPackage Φ ψ K ε) (n : ℕ) (i : ι) {y : E4} (hy : y ∈ K i) :
    ChartSmall Φ (ψ i) (ε i) ((P.times n, P.times (n + 1)), y) :=
  P.chart_small n (P.times (n + 1)) ⟨P.times_mono (Nat.le_succ n), le_rfl⟩ i y hy

/-- Cross-leaf bridge (`TimeCharts` + `CutoffFactors` + `ResidualFamilies`):
for any ambient isotopy `Φ` and any finite family of oriented global discs `f i`
with smooth compactly supported cutoffs `χ i`, a single finite monotone time
subdivision produces, at every step `n` and every disc `i`, a ball-supported
cutoff factor `a` whose endpoint agrees with `(timeIncrement Φ (τ n) (τ (n+1))).final`
on the plateau `{f i y | χ i y = 1}` and fixes every globally fixed point of `Φ`. -/
theorem exists_stepwise_cutoff_factors_of_time_subdivision {o : X.Orientation}
    {ι : Type*} [Finite ι] (Φ : Diffeotopy (𝓡 4) ∞ X)
    (f : ι → SmoothEmbedding (𝓡 4) (𝓡 4) ∞ E4 X)
    (hfo : ∀ i, TauCeti.Manifold.Orientation.IsOrientationPreservingAt stdOrientation o (f i) 0)
    (χ : ι → E4 → ℝ) (hχ : ∀ i, ContDiff ℝ ∞ (χ i))
    (hcompact : ∀ i, HasCompactSupport (χ i)) :
    ∃ (N : ℕ) (τ : ℕ → I), 0 < N ∧ τ 0 = 0 ∧ Monotone τ ∧ τ N = 1 ∧
      (timeComposite Φ τ N).final = Φ.final ∧
      ∀ n i, ∃ a : SupportedMotion X o,
        range a.chart ⊆ range (f i) ∧
        (∀ y, χ i y = 1 → a.motion.final (f i y) =
          (timeIncrement Φ (τ n) (τ (n + 1))).final (f i y)) ∧
        (∀ t x, (∀ s, Φ (s, x) = x) → a.motion (t, x) = x) := by
  choose ε hε hcut using fun i =>
    exists_supportedMotion_cutoff (f i) (hfo i) (hχ i) (hcompact i)
  obtain ⟨P⟩ := ChartSubdivisionPackage.exists Φ (fun i => globalDiscChart (f i))
    (fun i => tsupport (χ i)) hcompact (fun i => by simp) ε hε
  refine ⟨P.steps, P.times, P.steps_pos, P.times_zero, P.times_mono, P.times_end,
    P.composite_final, fun n i => ?_⟩
  let g : E4 → E4 := chartQuotient Φ (globalDiscChart (f i)) (P.times n, P.times (n + 1))
  have hsmall (y : E4) (hy : y ∈ tsupport (χ i)) :
      ChartSmall Φ (globalDiscChart (f i)) (ε i) ((P.times n, P.times (n + 1)), y) :=
    P.step_endpoint_small n i hy
  obtain ⟨a, hsub, hform, hplat, hfixg⟩ := hcut i g
    (fun y hy => chartSmall_contDiffAt (hsmall y hy))
    (fun y hy => (hsmall y hy).2.2.1.le)
    (fun y hy => (hsmall y hy).2.2.2.le)
  refine ⟨a, hsub, ?_, ?_⟩
  · intro y hy
    have hmem : y ∈ tsupport (χ i) := subset_tsupport (χ i) (by simp [mem_support, hy])
    have htgt := (hsmall y hmem).2.1
    rw [hplat y hy]
    have hgdef : g y = (globalDiscChart (f i)).symm
        ((timeIncrement Φ (P.times n) (P.times (n + 1))).final (f i y)) := by
      simpa only [globalDiscChart_apply] using
        chartQuotient_eq_timeIncrement_final Φ (globalDiscChart (f i))
          (P.times n) (P.times (n + 1)) y
    have hmemtgt : (timeIncrement Φ (P.times n) (P.times (n + 1))).final (f i y) ∈
        (globalDiscChart (f i)).target := by
      simpa only [timeIncrement_final, Diffeomorph.coe_trans, comp_apply,
        Diffeotopy.timeSlice_apply, Diffeotopy.symm_timeSlice_apply,
        globalDiscChart_apply] using htgt
    rw [hgdef]
    simpa only [globalDiscChart_apply, PartialDiffeomorph.symm] using
      (globalDiscChart (f i)).right_inv hmemtgt
  · intro t x hx
    by_cases hxf : x ∈ range (f i)
    · obtain ⟨y, rfl⟩ := hxf
      refine hfixg t y ?_
      have hinc : (timeIncrement Φ (P.times n) (P.times (n + 1))).final (f i y) = f i y := by
        rw [Diffeotopy.final_apply]
        exact timeIncrement_fix Φ (P.times n) (P.times (n + 1)) hx 1
      have hgdef : g y = (globalDiscChart (f i)).symm
          ((timeIncrement Φ (P.times n) (P.times (n + 1))).final (f i y)) := by
        simpa only [globalDiscChart_apply] using
          chartQuotient_eq_timeIncrement_final Φ (globalDiscChart (f i))
            (P.times n) (P.times (n + 1)) y
      rw [hgdef, hinc]
      simpa only [globalDiscChart_apply, PartialDiffeomorph.symm] using
        (globalDiscChart (f i)).left_inv (by simp : y ∈ (globalDiscChart (f i)).source)
    · exact a.fix_of_chart_subset hsub t x hxf

end TimeChartLaws

end SmallDisplacementCutoffAndTimeCharts

/-! ### Section 4: Smooth Residual Families, Spatial Induction & Subordinate Fragmentation -/

section ResidualFamiliesAndAmbientFragmentation

/-! #### 4.1 Global disc charts & smooth residual families (`ResidualFamilies`) -/

section ResidualFamilyLaws

variable {X : ClosedSmooth4} {o : X.Orientation}

/-- The target of `globalDiscChart f` is exactly `range f`. -/
theorem globalDiscChart_target (f : SmoothEmbedding (𝓡 4) (𝓡 4) ∞ E4 X) :
    (globalDiscChart f).target = range f := by
  simp [globalDiscChart, Topology.IsOpenEmbedding.toOpenPartialHomeomorph_target]

/-- Left inverse law of `globalDiscChart f` at every point `y : E4`. -/
theorem globalDiscChart_symm_apply (f : SmoothEmbedding (𝓡 4) (𝓡 4) ∞ E4 X) (y : E4) :
    (globalDiscChart f).symm (f y) = y := by
  simpa only [globalDiscChart_apply, PartialDiffeomorph.symm] using
    (globalDiscChart f).left_inv (by simp : y ∈ (globalDiscChart f).source)

/-- Right inverse law of `globalDiscChart f` for any point in `range f`. -/
theorem globalDiscChart_apply_symm (f : SmoothEmbedding (𝓡 4) (𝓡 4) ∞ E4 X)
    {x : X} (hx : x ∈ range f) :
    f ((globalDiscChart f).symm x) = x := by
  have ht : x ∈ (globalDiscChart f).target := by
    rwa [globalDiscChart_target]
  simpa only [globalDiscChart_apply, PartialDiffeomorph.symm] using
    (globalDiscChart f).right_inv ht

/-- If `R p` fixes `ψ y` for `y ∈ ψ.source`, then `discCoordinate R ψ p y = y`. -/
theorem discCoordinate_eq_self_of_fix (R : FragmentParameter → X ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ X)
    (ψ : PartialDiffeomorph (𝓡 4) (𝓡 4) E4 X ∞) (p : FragmentParameter)
    {y : E4} (hy : y ∈ ψ.source) (hfix : R p (ψ y) = ψ y) :
    discCoordinate R ψ p y = y := by
  rw [discCoordinate, hfix]
  exact ψ.left_inv hy

/-- At any stationary parameter `p` with `R p = refl`, `discCoordinate R ψ p` is
the identity on `ψ.source`. -/
theorem discCoordinate_id (R : FragmentParameter → X ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ X)
    (ψ : PartialDiffeomorph (𝓡 4) (𝓡 4) E4 X ∞) {p : FragmentParameter}
    (hp : R p = Diffeomorph.refl (𝓡 4) X ∞) {y : E4} (hy : y ∈ ψ.source) :
    discCoordinate R ψ p y = y :=
  discCoordinate_eq_self_of_fix R ψ p hy (by simp [hp])

/-- Bundled smooth two-parameter residual family of diffeomorphisms of `X`
stationary on a compact parameter set `T ⊆ ℝ × ℝ` (Paper F l.587–601). -/
structure SmoothResidualFamily (X : ClosedSmooth4) where
  /-- Parameterized family of smooth diffeomorphisms `X ≃ₘ X`. -/
  family : FragmentParameter → X ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ X
  /-- Joint smoothness in `(p, x) ∈ (ℝ × ℝ) × X`. -/
  smooth : ContMDiff (FragmentModel.prod (𝓡 4)) (𝓡 4) ∞
    (fun q : FragmentParameter × X => family q.1 q.2)
  /-- Compact parameter subset on which the residual is stationary. -/
  stationarySet : Set FragmentParameter
  /-- Compactness of `stationarySet`. -/
  isCompact_stationary : IsCompact stationarySet
  /-- Exact identity on `stationarySet`. -/
  stationary : ∀ p ∈ stationarySet, family p = Diffeomorph.refl (𝓡 4) X ∞

/-- The trivial constantly-identity `SmoothResidualFamily` on any compact
parameter set `T`. -/
def SmoothResidualFamily.refl {T : Set FragmentParameter} (hT : IsCompact T) :
    SmoothResidualFamily X where
  family _ := Diffeomorph.refl (𝓡 4) X ∞
  smooth := contMDiff_snd
  stationarySet := T
  isCompact_stationary := hT
  stationary _ _ := rfl

/-- Extract an open parameter neighborhood of `R.stationarySet` where `R` stays
`C¹`-close to the identity on a compact subset `K ⊆ ψ.source`. -/
theorem SmoothResidualFamily.exists_coordinate_neighbourhood
    (R : SmoothResidualFamily X)
    (ψ : PartialDiffeomorph (𝓡 4) (𝓡 4) E4 X ∞)
    {K : Set E4} (hK : IsCompact K) (hsource : K ⊆ ψ.source)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ U : Set FragmentParameter, IsOpen U ∧ R.stationarySet ⊆ U ∧
      ∀ p ∈ U, ∀ y ∈ K, R.family p (ψ y) ∈ ψ.target ∧
        ‖discCoordinate R.family ψ p y - y‖ < ε ∧
        ‖fderiv ℝ (discCoordinate R.family ψ p) y - ContinuousLinearMap.id ℝ E4‖ < ε :=
  exists_residual_coordinate_neighbourhood R.smooth R.stationary ψ hK hsource hε

/-- Extract a jointly smooth `(1/2)`-Lipschitz localized displacement family for
`R` inside a global disc `f` with compact cutoff `χ`. -/
theorem SmoothResidualFamily.exists_cutoff_displacement_family
    (R : SmoothResidualFamily X)
    (f : SmoothEmbedding (𝓡 4) (𝓡 4) ∞ E4 X)
    {χ : E4 → ℝ} (hχ : ContDiff ℝ ∞ χ) (hcompact : HasCompactSupport χ) :
    ∃ (U : Set FragmentParameter) (u : FragmentParameter → E4 → E4),
      IsOpen U ∧ R.stationarySet ⊆ U ∧ ContDiff ℝ ∞ (uncurry u) ∧
      (∀ p, LipschitzWith (1 / 2) (u p)) ∧
      (∀ p y, y ∉ tsupport χ → u p y = 0) ∧
      (∀ p ∈ U, ∀ y, χ y = 1 → f (y + u p y) = R.family p (f y)) ∧
      (∀ p y, R.family p (f y) = f y → u p y = 0) :=
  exists_residual_cutoff_family R.smooth R.isCompact_stationary R.stationary f hχ hcompact

end ResidualFamilyLaws

/-! #### 4.2 Single-step smooth residual extraction (`ResidualStep`) -/

section ResidualStepLaws

variable {X : ClosedSmooth4} {o : X.Orientation}

/-- Bundled output of one spatial induction step applied to a
`SmoothResidualFamily` `R` on an oriented global disc `f` with compact cutoff
`χ` (Paper F l.587–601). -/
structure ResidualStepPackage (o : X.Orientation) (R : SmoothResidualFamily X)
    (f : SmoothEmbedding (𝓡 4) (𝓡 4) ∞ E4 X) (χ : E4 → ℝ) where
  /-- Open parameter neighborhood of `R.stationarySet`. -/
  openParam : Set FragmentParameter
  /-- Openness of `openParam`. -/
  isOpen_param : IsOpen openParam
  /-- Inclusion of `R.stationarySet` in `openParam`. -/
  stationary_subset : R.stationarySet ⊆ openParam
  /-- Parameterized family of ball-supported ambient corrections. -/
  correction : FragmentParameter → SupportedMotion X o
  /-- Joint smoothness of `(p, x) ↦ (correction p).motion.final x`. -/
  smooth_correction : ContMDiff (FragmentModel.prod (𝓡 4)) (𝓡 4) ∞
    (fun q : FragmentParameter × X => (correction q.1).motion.final q.2)
  /-- Every correction's ball chart lies inside `range f`. -/
  chart_subset : ∀ p, range (correction p).chart ⊆ range f
  /-- Exact agreement with `R.family p` on the plateau core for `p ∈ openParam`. -/
  agree_core : ∀ p ∈ openParam, ∀ y, χ y = 1 →
    (correction p).motion.final (f y) = R.family p (f y)
  /-- Every fixed point of `R.family p` is protected by `correction p` at all times. -/
  protect_fixed : ∀ p x, R.family p x = x → ∀ t, (correction p).motion (t, x) = x

/-- Construct a `ResidualStepPackage` via `ResidualStep.exists_smooth_residual_step`. -/
theorem ResidualStepPackage.exists (R : SmoothResidualFamily X)
    (f : SmoothEmbedding (𝓡 4) (𝓡 4) ∞ E4 X)
    (hfo : TauCeti.Manifold.Orientation.IsOrientationPreservingAt stdOrientation o f 0)
    {χ : E4 → ℝ} (hχ : ContDiff ℝ ∞ χ) (hcompact : HasCompactSupport χ) :
    Nonempty (ResidualStepPackage o R f χ) := by
  obtain ⟨U, a, hU, hTU, ha, hchart, hagree, hprot⟩ :=
    exists_smooth_residual_step R.smooth R.isCompact_stationary R.stationary f hfo hχ hcompact
  exact ⟨⟨U, hU, hTU, a, ha, hchart, hagree, hprot⟩⟩

/-- Every `ResidualStepPackage` canonically produces the next
`SmoothResidualFamily` `residualFamily R.family P.correction`, preserving joint
smoothness and stationarity on `R.stationarySet`. -/
def ResidualStepPackage.nextResidual {R : SmoothResidualFamily X}
    {f : SmoothEmbedding (𝓡 4) (𝓡 4) ∞ E4 X} {χ : E4 → ℝ}
    (P : ResidualStepPackage o R f χ) : SmoothResidualFamily X where
  family := residualFamily R.family P.correction
  smooth := contMDiff_residualFamily R.smooth P.smooth_correction
  stationarySet := R.stationarySet
  isCompact_stationary := R.isCompact_stationary
  stationary p hp := by
    apply Diffeomorph.ext
    intro x
    have hRx : R.family p x = x := by simp [R.stationary p hp]
    have hax : (P.correction p).motion.final x = x := by
      rw [Diffeotopy.final_apply]
      exact P.protect_fixed p x hRx 1
    simpa only [Diffeomorph.coe_refl, id_eq] using
      residualFamily_fix R.family P.correction p hRx hax

/-- Exact recovery equation: composing `P.nextResidual` with `P.correction`
recovers `R.family` at every parameter without commuting any factors. -/
theorem ResidualStepPackage.recovers {R : SmoothResidualFamily X}
    {f : SmoothEmbedding (𝓡 4) (𝓡 4) ∞ E4 X} {χ : E4 → ℝ}
    (P : ResidualStepPackage o R f χ) (p : FragmentParameter) :
    (P.nextResidual.family p).trans (P.correction p).motion.final = R.family p :=
  residualFamily_recover R.family P.correction p

/-- On `P.openParam`, `P.nextResidual` fixes every plateau core point `f y`
with `χ y = 1`. -/
theorem ResidualStepPackage.kills_core {R : SmoothResidualFamily X}
    {f : SmoothEmbedding (𝓡 4) (𝓡 4) ∞ E4 X} {χ : E4 → ℝ}
    (P : ResidualStepPackage o R f χ) {p : FragmentParameter} (hp : p ∈ P.openParam)
    {y : E4} (hy : χ y = 1) :
    P.nextResidual.family p (f y) = f y :=
  residualFamily_fix_of_agree R.family P.correction p (P.agree_core p hp y hy)

/-- Every fixed point of `R.family p` remains fixed by `P.nextResidual.family p`. -/
theorem ResidualStepPackage.preserves_fixed {R : SmoothResidualFamily X}
    {f : SmoothEmbedding (𝓡 4) (𝓡 4) ∞ E4 X} {χ : E4 → ℝ}
    (P : ResidualStepPackage o R f χ) (p : FragmentParameter) {x : X}
    (hx : R.family p x = x) :
    P.nextResidual.family p x = x :=
  residualFamily_fix R.family P.correction p hx
    (by rw [Diffeotopy.final_apply]; exact P.protect_fixed p x hx 1)

/-- Compact-support displacement extension wrapper lifting
`exists_supportedMotion_displacement_support` directly into a bundled
fixed-exterior statement. -/
theorem exists_supportedMotion_fixed_exterior
    (f : SmoothEmbedding (𝓡 4) (𝓡 4) ∞ E4 X)
    (hfo : TauCeti.Manifold.Orientation.IsOrientationPreservingAt stdOrientation o f 0)
    {u : E4 → E4} (hu : ContDiff ℝ ∞ u) (hlip : LipschitzWith (1 / 2) u)
    {K : Set E4} (hK : IsCompact K) (hzero : ∀ y ∉ K, u y = 0) :
    ∃ a : SupportedMotion X o, range a.chart ⊆ range f ∧
      (∀ y, a.motion.final (f y) = f (y + u y)) ∧
      (∀ t x, x ∉ f '' K → a.motion (t, x) = x) := by
  obtain ⟨a, hsub, hform, hfix⟩ :=
    exists_supportedMotion_displacement_support f hfo hu hlip hK hzero
  refine ⟨a, hsub, ?_, hfix⟩
  intro y
  rw [Diffeotopy.final_apply, hform 1 y]
  simp

end ResidualStepLaws

/-! #### 4.3 Finite-cover spatial induction & plateau covers (`FiniteFragmentation`) -/

section FiniteCoverAndInduction

variable {X : ClosedSmooth4} {o : X.Orientation}

/-- Bundled finite oriented disc and compact plateau-cutoff cover of `X`,
subordinate to an arbitrary open neighborhood assignment `W : X → Set X`
(Paper F l.587–601). -/
structure FragmentationCoverData (o : X.Orientation) (W : X → Set X) where
  /-- Finite set of centers in `X`. -/
  centers : Finset X
  /-- Oriented global discs indexed by `centers`. -/
  disc : centers → SmoothEmbedding (𝓡 4) (𝓡 4) ∞ E4 X
  /-- Smooth compactly supported scalar cutoffs indexed by `centers`. -/
  cutoff : centers → E4 → ℝ
  /-- Subordination of each entire disc to the prescribed neighborhood `W i`. -/
  disc_subset : ∀ i, range (disc i) ⊆ W i
  /-- Orientation preservation at `0` for every disc. -/
  disc_oriented : ∀ i,
    TauCeti.Manifold.Orientation.IsOrientationPreservingAt stdOrientation o (disc i) 0
  /-- Smoothness of every cutoff. -/
  cutoff_smooth : ∀ i, ContDiff ℝ ∞ (cutoff i)
  /-- Compact support of every cutoff. -/
  cutoff_compact : ∀ i, HasCompactSupport (cutoff i)
  /-- Every point of `X` lies on the unit plateau of at least one disc. -/
  covers_X : ∀ x : X, ∃ i y, cutoff i y = 1 ∧ disc i y = x

/-- Every open neighborhood assignment `W` with `x ∈ W x` admits a
`FragmentationCoverData` via `FragmentationCover.exists_fragmentation_cover`. -/
theorem FragmentationCoverData.exists (W : X → Set X) (hW : ∀ x, IsOpen (W x))
    (hxW : ∀ x, x ∈ W x) :
    Nonempty (FragmentationCoverData o W) := by
  obtain ⟨s, f, χ, hsub, hor, hsm, hcmp, hcov⟩ :=
    exists_fragmentation_cover (o := o) W hW hxW
  exact ⟨⟨s, f, χ, hsub, hor, hsm, hcmp, hcov⟩⟩

/-- Global (unconstrained) `FragmentationCoverData` for `W := fun _ => univ`. -/
theorem FragmentationCoverData.exists_univ (X : ClosedSmooth4) (o : X.Orientation) :
    Nonempty (FragmentationCoverData o (fun _ : X => univ)) :=
  FragmentationCoverData.exists (fun _ => univ) (fun _ => isOpen_univ) (fun _ => mem_univ _)

/-- Bundled result of running the finite spatial residual induction along an
arbitrary list `indices : List ι` of oriented discs and cutoffs. -/
structure FiniteResidualInductionPackage {ι : Type*} (o : X.Orientation)
    (f : ι → SmoothEmbedding (𝓡 4) (𝓡 4) ∞ E4 X) (χ : ι → E4 → ℝ)
    (indices : List ι) (R : SmoothResidualFamily X) where
  /-- Open parameter neighborhood of `R.stationarySet`. -/
  openParam : Set FragmentParameter
  /-- Openness of `openParam`. -/
  isOpen_param : IsOpen openParam
  /-- Inclusion of `R.stationarySet` in `openParam`. -/
  stationary_subset : R.stationarySet ⊆ openParam
  /-- Terminal smooth residual family after extracting all listed cores. -/
  residual : SmoothResidualFamily X
  /-- Parameterized finite list of ball-supported ambient factors. -/
  factors : FragmentParameter → List (SupportedMotion X o)
  /-- Exact endpoint recovery equation at every parameter. -/
  recovers : ∀ p, (residual.family p).trans (SupportedMotion.composite (factors p)).final =
    R.family p
  /-- Fixed-point preservation for both the residual and every extracted factor. -/
  preserves_fixed : ∀ p x, R.family p x = x →
    residual.family p x = x ∧ ∀ a ∈ factors p, ∀ t, a.motion (t, x) = x
  /-- Annihilation of all listed plateau cores for parameters in `openParam`. -/
  kills_cores : ∀ p ∈ openParam, ∀ i ∈ indices, ∀ y, χ i y = 1 →
    residual.family p (f i y) = f i y
  /-- Every extracted factor's ball chart lies inside one of the listed discs. -/
  charts_in_discs : ∀ p, ∀ a ∈ factors p, ∃ i ∈ indices, range a.chart ⊆ range (f i)

/-- Construct a `FiniteResidualInductionPackage` via
`FiniteFragmentation.exists_finite_residual`. -/
theorem FiniteResidualInductionPackage.exists {ι : Type*}
    (f : ι → SmoothEmbedding (𝓡 4) (𝓡 4) ∞ E4 X)
    (hfo : ∀ i, TauCeti.Manifold.Orientation.IsOrientationPreservingAt stdOrientation o (f i) 0)
    (χ : ι → E4 → ℝ) (hχ : ∀ i, ContDiff ℝ ∞ (χ i))
    (hcompact : ∀ i, HasCompactSupport (χ i))
    (indices : List ι) (R : SmoothResidualFamily X) :
    Nonempty (FiniteResidualInductionPackage o f χ indices R) := by
  obtain ⟨U, S, L, hU, hTU, hS, hrec, hprot, hcor, hch⟩ :=
    exists_finite_residual f hfo χ hχ hcompact R.isCompact_stationary indices
      R.family R.smooth R.stationary
  have hSstat : ∀ p ∈ R.stationarySet, S p = Diffeomorph.refl (𝓡 4) X ∞ :=
    fun p hp => Diffeomorph.ext fun x =>
      (hprot p x (by simp [R.stationary p hp])).1
  let Sfam : SmoothResidualFamily X := ⟨S, hS, R.stationarySet, R.isCompact_stationary, hSstat⟩
  exact ⟨⟨U, hU, hTU, Sfam, L, hrec, hprot, hcor, hch⟩⟩

/-- Bundled exact near-stationary factorization of a `SmoothResidualFamily`
using a finite plateau cover of `X` (Paper F l.587–601). -/
structure NearStationaryFactorizationPackage {ι : Type*} (o : X.Orientation)
    (f : ι → SmoothEmbedding (𝓡 4) (𝓡 4) ∞ E4 X) (R : SmoothResidualFamily X) where
  /-- Open parameter neighborhood of `R.stationarySet`. -/
  openParam : Set FragmentParameter
  /-- Openness of `openParam`. -/
  isOpen_param : IsOpen openParam
  /-- Inclusion of `R.stationarySet` in `openParam`. -/
  stationary_subset : R.stationarySet ⊆ openParam
  /-- Parameterized finite list of ball-supported factors. -/
  factors : FragmentParameter → List (SupportedMotion X o)
  /-- Exact endpoint factorization on `openParam`. -/
  factorizes : ∀ p ∈ openParam, (SupportedMotion.composite (factors p)).final = R.family p
  /-- Fixed-point protection at every parameter and every time. -/
  protects_fixed : ∀ p x, R.family p x = x → ∀ a ∈ factors p, ∀ t, a.motion (t, x) = x
  /-- Every factor's ball chart lies inside one of the cover discs. -/
  charts_in_discs : ∀ p, ∀ a ∈ factors p, ∃ i, range a.chart ⊆ range (f i)

/-- Construct a `NearStationaryFactorizationPackage` from any finite plateau
cover via `FiniteFragmentation.exists_finite_factorization_near_stationary`. -/
theorem NearStationaryFactorizationPackage.exists {ι : Type*} [Finite ι]
    (f : ι → SmoothEmbedding (𝓡 4) (𝓡 4) ∞ E4 X)
    (hfo : ∀ i, TauCeti.Manifold.Orientation.IsOrientationPreservingAt stdOrientation o (f i) 0)
    (χ : ι → E4 → ℝ) (hχ : ∀ i, ContDiff ℝ ∞ (χ i))
    (hcompact : ∀ i, HasCompactSupport (χ i))
    (hcover : ∀ x : X, ∃ i y, χ i y = 1 ∧ f i y = x)
    (R : SmoothResidualFamily X) :
    Nonempty (NearStationaryFactorizationPackage o f R) := by
  obtain ⟨U, L, hU, hTU, hfin, hprot, hch⟩ :=
    exists_finite_factorization_near_stationary f hfo χ hχ hcompact hcover
      R.isCompact_stationary R.family R.smooth R.stationary
  exact ⟨⟨U, hU, hTU, L, hfin, hprot, hch⟩⟩

/-- Combining `FragmentationCoverData` directly with
`NearStationaryFactorizationPackage` yields a near-stationary factorization
whose factors are subordinate to `W`. -/
theorem FragmentationCoverData.exists_near_stationary_factorization
    {W : X → Set X} (C : FragmentationCoverData o W) (R : SmoothResidualFamily X) :
    ∃ P : NearStationaryFactorizationPackage o C.disc R,
      ∀ p, ∀ a ∈ P.factors p, ∃ x : X, range a.chart ⊆ W x := by
  obtain ⟨P⟩ := NearStationaryFactorizationPackage.exists C.disc C.disc_oriented
    C.cutoff C.cutoff_smooth C.cutoff_compact C.covers_X R
  refine ⟨P, fun p a ha => ?_⟩
  obtain ⟨i, hi⟩ := P.charts_in_discs p a ha
  exact ⟨i.val, hi.trans (C.disc_subset i)⟩

end FiniteCoverAndInduction

/-! #### 4.4 Real-parameter retiming, subordinate fragmentation & GM.6a filling equivalence -/

section SubordinateAmbientFragmentation

variable {X : ClosedSmooth4} {H : FramedLink → Type} {o : X.Orientation}
  {c : SurfaceData X}

/-- The compact diagonal parameter set `{(t, t) | t ∈ I}` in `FragmentParameter`. -/
def unitIntervalDiagonal : Set FragmentParameter :=
  (fun t : I => ((t : ℝ), (t : ℝ))) '' univ

/-- `unitIntervalDiagonal` is compact in `ℝ × ℝ`. -/
theorem isCompact_unitIntervalDiagonal : IsCompact unitIntervalDiagonal :=
  isCompact_univ.image (continuous_subtypeVal.prodMk continuous_subtypeVal)

/-- Bundled real-parameter retiming of an ambient diffeotopy `Φ`, supplying a
boundaryless smooth quotient family `R` agreeing with `timeIncrement Ψ` on `I × I`. -/
structure RealQuotientFamilyPackage (Φ : Diffeotopy (𝓡 4) ∞ X) where
  /-- Retimed ambient diffeotopy with the same endpoint as `Φ`. -/
  retimed : Diffeotopy (𝓡 4) ∞ X
  /-- Endpoint preservation `retimed.final = Φ.final`. -/
  final_eq : retimed.final = Φ.final
  /-- Smooth two-parameter quotient family, stationary on `unitIntervalDiagonal`. -/
  residual : SmoothResidualFamily X
  /-- Exact stationary locus is `unitIntervalDiagonal`. -/
  stationarySet_eq : residual.stationarySet = unitIntervalDiagonal
  /-- Identity on the entire real diagonal `(t, t)`. -/
  diag_refl : ∀ t : ℝ, residual.family (t, t) = Diffeomorph.refl (𝓡 4) X ∞
  /-- Exact match with `timeIncrement retimed a b` for all `a, b ∈ I`. -/
  increment_eq : ∀ a b : I, (timeIncrement retimed a b).final = residual.family ((a : ℝ), (b : ℝ))
  /-- Every globally fixed point of `Φ` is fixed by `residual.family p` at all parameters. -/
  preserves_fixed : ∀ p x, (∀ t, Φ (t, x) = x) → residual.family p x = x

/-- Construct a `RealQuotientFamilyPackage` for any ambient isotopy `Φ` via
`AmbientFragmentation.exists_real_quotient_family`. -/
theorem RealQuotientFamilyPackage.exists (Φ : Diffeotopy (𝓡 4) ∞ X) :
    Nonempty (RealQuotientFamilyPackage Φ) := by
  obtain ⟨Ψ, R, hΨ, hR, hdiag, hinc, hfix⟩ := exists_real_quotient_family Φ
  let Rfam : SmoothResidualFamily X :=
    ⟨R, hR, unitIntervalDiagonal, isCompact_unitIntervalDiagonal,
      fun p ⟨t, _, ht⟩ => ht ▸ hdiag (t : ℝ)⟩
  exact ⟨⟨Ψ, hΨ, Rfam, rfl, hdiag, hinc, hfix⟩⟩

/-- Bundled subordinate ball-supported factorization of an ambient isotopy `Φ`
with respect to an open neighborhood assignment `W : X → Set X`
(Paper F l.587–601). -/
structure AmbientFactorizationPackage (o : X.Orientation)
    (Φ : Diffeotopy (𝓡 4) ∞ X) (W : X → Set X) where
  /-- Finite ordered list of ball-supported ambient factors. -/
  factors : List (SupportedMotion X o)
  /-- Exact endpoint match `(composite factors).final = Φ.final`. -/
  final_eq : (SupportedMotion.composite factors).final = Φ.final
  /-- Fixed-point protection throughout time for every globally fixed point of `Φ`. -/
  protects_fixed : ∀ x, (∀ t, Φ (t, x) = x) → ∀ a ∈ factors, ∀ t, a.motion (t, x) = x
  /-- Subordination of every factor's ball chart to the open cover `W`. -/
  subordinate : ∀ a ∈ factors, ∃ x : X, range a.chart ⊆ W x

/-- Strengthened open-cover-subordinate ambient fragmentation theorem uniting
`AmbientFragmentation`, `FragmentationCover`, `FiniteFragmentation`,
`ResidualStep`, `ResidualFamilies`, and `TimeSubdivision`: for ANY open
neighborhood assignment `W` with `x ∈ W x` and ANY ambient isotopy `Φ`, there
exists a finite ball-supported factorization whose factors are all subordinate
to `W` and protect every point globally fixed by `Φ` (Paper F l.587–601). -/
theorem exists_supported_factorization_subordinate (Φ : Diffeotopy (𝓡 4) ∞ X)
    (W : X → Set X) (hW : ∀ x, IsOpen (W x)) (hxW : ∀ x, x ∈ W x) :
    Nonempty (AmbientFactorizationPackage o Φ W) := by
  obtain ⟨Q⟩ := RealQuotientFamilyPackage.exists Φ
  obtain ⟨C⟩ := FragmentationCoverData.exists (o := o) W hW hxW
  obtain ⟨P, hsubW⟩ := C.exists_near_stationary_factorization Q.residual
  obtain ⟨N, τ, -, hzero, hmono, hone, hsmall⟩ := exists_time_subdivision
    (P.isOpen_param.preimage (show Continuous (fun p : I × I => ((p.1 : ℝ), (p.2 : ℝ))) from
      (continuous_subtypeVal.comp continuous_fst).prodMk
        (continuous_subtypeVal.comp continuous_snd)))
    (fun t => P.stationary_subset (Q.stationarySet_eq.symm ▸ ⟨t, mem_univ _, rfl⟩))
  have hLf (n : ℕ) :
      (SupportedMotion.composite (P.factors ((τ n : ℝ), (τ (n + 1) : ℝ)))).final =
        (timeIncrement Q.retimed (τ n) (τ (n + 1))).final :=
    (P.factorizes _ (hsmall n (τ (n + 1)) ⟨hmono (Nat.le_succ n), le_rfl⟩)).trans
      (Q.increment_eq _ _).symm
  let A (n : ℕ) := (List.range n).flatMap (fun k => P.factors ((τ k : ℝ), (τ (k + 1) : ℝ)))
  have hAf (n : ℕ) :
      (SupportedMotion.composite (A n)).final = (timeComposite Q.retimed τ n).final := by
    induction n with
    | zero => simp [A, timeComposite]
    | succ n ih =>
      simpa only [A, List.range_succ, List.flatMap_append, List.flatMap_cons,
        List.flatMap_nil, List.append_nil, SupportedMotion.composite_append_final,
        timeComposite, Diffeotopy.final_trans] using
        congrArg₂ Diffeomorph.trans ih (hLf n)
  have hfinal : (SupportedMotion.composite (A N)).final = Φ.final :=
    (hAf N).trans ((timeComposite_final Q.retimed τ hzero N).trans
      ((congrArg Q.retimed.timeSlice hone).trans (Q.retimed.final_def.symm.trans Q.final_eq)))
  refine ⟨⟨A N, hfinal, ?_, ?_⟩⟩
  · intro x hx a ha t
    obtain ⟨n, _, hn⟩ := List.mem_flatMap.mp ha
    exact P.protects_fixed _ x (Q.preserves_fixed _ x hx) a hn t
  · intro a ha
    obtain ⟨n, _, hn⟩ := List.mem_flatMap.mp ha
    exact hsubW _ a hn

/-- If an ambient isotopy `Φ` fixes every point outside an ambient region `O`
throughout time, then every ball-supported factor in its subordinate
factorization also fixes every point outside `O` throughout time. -/
theorem AmbientFactorizationPackage.preserves_exterior {Φ : Diffeotopy (𝓡 4) ∞ X}
    {W : X → Set X} (P : AmbientFactorizationPackage o Φ W) {O : Set X}
    (hfix : ∀ t, ∀ x ∉ O, Φ (t, x) = x) :
    ∀ a ∈ P.factors, ∀ t, ∀ x ∉ O, a.motion (t, x) = x :=
  fun a ha t x hx => P.protects_fixed x (fun s => hfix s x hx) a ha t

/-- Transporting any filling `F` along `P.factors` reproduces `move F Φ`
exactly and yields a genuine `EqvGen BallSupportedChange` chain. -/
theorem AmbientFactorizationPackage.transport_and_eqvGen
    {Φ : Diffeotopy (𝓡 4) ∞ X} {W : X → Set X}
    (P : AmbientFactorizationPackage o Φ W) (F : Filling H X o c) :
    SupportedMotion.transport F P.factors = move F Φ ∧
      Relation.EqvGen BallSupportedChange F (move F Φ) ∧
      List.IsChain BallSupportedChange (fillingStepList F P.factors) := by
  have htr : SupportedMotion.transport F P.factors = move F Φ :=
    (SupportedMotion.transport_eq_move P.factors F).trans
      (move_eq_of_final_eq F P.final_eq)
  exact ⟨htr, eqvGen_move_of_final_eq F Φ P.factors P.final_eq,
    fillingStepList_chain F P.factors⟩

/-- Direct GM.6a implication: any `RealizesMotion F G Φ e` on a closed oriented
four-manifold generates a finite `Relation.EqvGen BallSupportedChange` chain
between `F` and `G`, together with a subordinate factor list realizing `Φ.final`. -/
theorem exists_subordinate_factorization_of_realizesMotion
    {F G : Filling H X o c} {Φ : Diffeotopy (𝓡 4) ∞ X} {e : Fin F.n ≃ Fin G.n}
    (h : RealizesMotion F G Φ e) (W : X → Set X) (hW : ∀ x, IsOpen (W x))
    (hxW : ∀ x, x ∈ W x) :
    ∃ (P : AmbientFactorizationPackage o Φ W),
      SupportedMotion.transport F P.factors = move F Φ ∧
      BallSupportedChange (move F Φ) G ∧
      Relation.EqvGen BallSupportedChange F G := by
  obtain ⟨P⟩ := exists_supported_factorization_subordinate (o := o) Φ W hW hxW
  obtain ⟨β, hβ⟩ := exists_ballChart_closed X o
  have hstat : BallSupportedChange (move F Φ) G :=
    ballSupportedChange_of_stationary hβ h.from_move
  have heqv : Relation.EqvGen BallSupportedChange F G :=
    SupportedMotion.eqvGen_of_factorization h hβ P.factors P.final_eq.symm
  exact ⟨P, (P.transport_and_eqvGen F).1, hstat, heqv⟩

/-- Unconditional GM.6a filling equivalence (Paper F l.587–601): on every closed
oriented smooth four-manifold, two fillings are ambiently isotopic if and only
if they are connected by a finite chain of ball-supported changes. -/
theorem isotopic_iff_eqvGen_ballSupportedChange (F G : Filling H X o c) :
    F.Isotopic G ↔ Relation.EqvGen BallSupportedChange F G := by
  constructor
  · rintro ⟨Φ, e, hR⟩
    obtain ⟨L, hfin, -⟩ := exists_supported_factorization (o := o) Φ
    obtain ⟨β, hβ⟩ := exists_ballChart_closed X o
    exact SupportedMotion.eqvGen_of_factorization hR hβ L hfin.symm
  · exact eqvGen_ballSupportedChange_isotopic

/-- Combining ambient fragmentation with regular-cut avoidance: for any filling
`F`, any ambient isotopy `Φ`, and any continuous regular height function, there
is a single finite list of ball-supported factors whose composite first moves
`F` by `Φ` and then clears every input ball of the resulting filling from the
regular zero level `height ⁻¹' {0}`. -/
theorem exists_factors_move_then_avoid_regular_cut (F : Filling H X o c)
    (Φ : Diffeotopy (𝓡 4) ∞ X) (height : X → ℝ) (hcont : Continuous height)
    (hreg : ∀ x, height x = 0 → mfderiv (𝓡 4) 𝓘(ℝ, ℝ) height x ≠ 0) :
    ∃ (L₁ L₂ : List (SupportedMotion X o)),
      (SupportedMotion.composite L₁).final = Φ.final ∧
      SupportedMotion.transport F L₁ = move F Φ ∧
      Relation.EqvGen BallSupportedChange F (SupportedMotion.transport F (L₁ ++ L₂)) ∧
      F.Isotopic (SupportedMotion.transport F (L₁ ++ L₂)) ∧
      ∀ i, Disjoint ((SupportedMotion.transport F (L₁ ++ L₂)).chart i '' closedBall (0 : E4) 1)
        (height ⁻¹' {0}) := by
  obtain ⟨L₁, hfin₁, -⟩ := exists_supported_factorization (o := o) Φ
  have htr₁ : SupportedMotion.transport F L₁ = move F Φ :=
    (SupportedMotion.transport_eq_move L₁ F).trans (move_eq_of_final_eq F hfin₁)
  obtain ⟨P⟩ := exists_ballAvoidance_regular_cut_in (move F Φ) height hcont hreg
    isOpen_univ (fun _ => subset_univ _)
  refine ⟨L₁, P.factors, hfin₁, htr₁,
    SupportedMotion.eqvGen_transport (L₁ ++ P.factors) F,
    isotopic_transport F (L₁ ++ P.factors), ?_⟩
  rw [transport_append, htr₁]
  exact P.balls_avoid

end SubordinateAmbientFragmentation

end ResidualFamiliesAndAmbientFragmentation

/-! ### Section 5: Master Ambient Fragmentation & Ball Motion Unifying Assembly -/

section MasterAssembly

variable {X : ClosedSmooth4} {o : X.Orientation}

/-- Bundled Suite 1 — Filling Motion Groupoid, Collared Ball Charts, Coordinate
Extensions & Relative Disc Factors: unifies `Motion`, `Fragmentation`,
`DiscPlacement`, `BallCharts`, `BallChartMotion`, and `LocalFactors` for a
closed oriented smooth four-manifold `(X, o)` (Paper F l.587–601, 700–701). -/
structure FillingMotionAndDiscSuite (X : ClosedSmooth4) (o : X.Orientation) : Prop where
  /-- Existence of an oriented ball chart inside any open neighborhood of any point. -/
  local_ball_charts :
    ∀ {V : Set X}, IsOpen V → ∀ {x : X}, x ∈ V →
      ∃ β : E4 → X, IsBallChart o β ∧ x ∈ β '' ball (0 : E4) 1 ∧ range β ⊆ V
  /-- Every collared ball chart lifts to an oriented `SourceEmbeddingPackage`
  inside any open neighborhood of its closed ball. -/
  collared_source_embeddings :
    ∀ {β : E4 → X}, IsBallChart o β → ∀ {V : Set X}, IsOpen V →
      β '' closedBall (0 : E4) 1 ⊆ V → Nonempty (SourceEmbeddingPackage o β V)
  /-- Coordinate diffeotopies supported in compact subsets of the open unit ball
  extend through any oriented ball chart to `SupportedMotion` factors. -/
  coord_motion_extension :
    ∀ {β : E4 → X}, IsBallChart o β → ∀ (Λ : Diffeotopy (𝓡 4) ∞ E4) {K : Set E4},
      IsCompact K → K ⊆ ball (0 : E4) 1 → (∀ t z, z ∉ K → Λ (t, z) = z) →
      ∃ a : SupportedMotion X o, a.chart = β ∧
        (∀ t z, z ∈ closedBall (0 : E4) 1 → a.motion (t, β z) = β (Λ (t, z))) ∧
        (∀ t x, x ∉ β '' K → a.motion (t, x) = x)
  /-- Relative disc placements inside an oriented global disc lift to
  `LocalDiscFactorPackage`s. -/
  local_disc_factors :
    ∀ (f g : SmoothEmbedding (𝓡 4) (𝓡 4) ∞ E4 X), range g ⊆ range f →
      TauCeti.Manifold.Orientation.IsOrientationPreservingAt stdOrientation o f 0 →
      TauCeti.Manifold.Orientation.IsOrientationPreservingAt stdOrientation o g 0 →
      ∀ {A : Set E4}, IsCompact A → Nonempty (LocalDiscFactorPackage o f g A)
  /-- Regular ambient zero-level avoidance for any filling, stationary outside
  any open region `O` containing all closed input balls. -/
  regular_cut_avoidance :
    ∀ {H : FramedLink → Type} {c : SurfaceData X} (F : Filling H X o c)
      (height : X → ℝ), Continuous height →
      (∀ x, height x = 0 → mfderiv (𝓡 4) 𝓘(ℝ, ℝ) height x ≠ 0) →
      ∀ {O : Set X}, IsOpen O → (∀ i, F.chart i '' closedBall (0 : E4) 1 ⊆ O) →
      Nonempty (BallAvoidanceFactorizationPackage F (height ⁻¹' {0}) O)

/-- Bundled Suite 2 — Small Displacements, Quantitative C¹ Cutoffs, Monotone
Time Subdivisions & Chartwise C¹ Control: unifies `SmallDisplacement`,
`CutoffFactors`, `TimeSubdivision`, and `TimeCharts` (Paper F l.587–601). -/
structure LocalCutoffAndTimeChartSuite (X : ClosedSmooth4) (o : X.Orientation) : Prop where
  /-- Uniform derivative-bound small displacements extend to
  `SmallDisplacementFactorPackage`s inside any oriented global disc. -/
  small_displacement_extension :
    ∀ (f : SmoothEmbedding (𝓡 4) (𝓡 4) ∞ E4 X),
      TauCeti.Manifold.Orientation.IsOrientationPreservingAt stdOrientation o f 0 →
      ∀ {u : E4 → E4} {K : ℝ≥0}, ContDiff ℝ ∞ u → HasCompactSupport u →
      (∀ x, ‖fderiv ℝ u x‖ ≤ (K : ℝ)) → K < 1 →
      Nonempty (SmallDisplacementFactorPackage o f u)
  /-- Every smooth compactly supported cutoff admits a uniform quantitative `C¹`
  threshold producing `CutoffFactorPackage`s on any oriented global disc. -/
  uniform_cutoff_factors :
    ∀ (f : SmoothEmbedding (𝓡 4) (𝓡 4) ∞ E4 X),
      TauCeti.Manifold.Orientation.IsOrientationPreservingAt stdOrientation o f 0 →
      ∀ {χ : E4 → ℝ}, ContDiff ℝ ∞ χ → HasCompactSupport χ →
      ∃ ε > 0, ∀ g : E4 → E4,
        (∀ x ∈ tsupport χ, ContDiffAt ℝ ∞ g x) →
        (∀ x ∈ tsupport χ, ‖g x - x‖ ≤ ε) →
        (∀ x ∈ tsupport χ, ‖fderiv ℝ g x - ContinuousLinearMap.id ℝ E4‖ ≤ ε) →
        Nonempty (CutoffFactorPackage o f χ g)
  /-- Uniform `C⁰` finite monotone time subdivision on any compact set for any
  open diagonal neighborhood. -/
  uniform_c0_time_subdivision :
    ∀ (Φ : Diffeotopy (𝓡 4) ∞ X) {K : Set X}, IsCompact K →
      ∀ {U : Set (X × X)}, IsOpen U → (∀ x ∈ K, (x, x) ∈ U) →
      Nonempty (TimeSubdivisionPackage Φ K U)
  /-- Uniform `C¹` finite monotone chart subdivision across any finite family
  of `PartialDiffeomorph` charts, compact coordinate sets, and thresholds. -/
  uniform_c1_chart_subdivision :
    ∀ (Φ : Diffeotopy (𝓡 4) ∞ X) {n : ℕ}
      (ψ : Fin n → PartialDiffeomorph (𝓡 4) (𝓡 4) E4 X ∞)
      (K : Fin n → Set E4), (∀ i, IsCompact (K i)) →
      (∀ i, K i ⊆ (ψ i).source) → ∀ (ε : Fin n → ℝ), (∀ i, 0 < ε i) →
      Nonempty (ChartSubdivisionPackage Φ ψ K ε)

/-- Bundled Suite 3 — Smooth Residual Families, Spatial Induction, Plateau
Covers & Open-Cover-Subordinate Ambient Fragmentation: unifies
`ResidualFamilies`, `ResidualStep`, `FiniteFragmentation`, `FragmentationCover`,
and `AmbientFragmentation` (Paper F l.587–601). -/
structure SpatialResidualAndCoverSuite (X : ClosedSmooth4) (o : X.Orientation) : Prop where
  /-- Single-step smooth residual extraction along any oriented disc and compact
  cutoff. -/
  smooth_residual_step :
    ∀ (R : SmoothResidualFamily X) (f : SmoothEmbedding (𝓡 4) (𝓡 4) ∞ E4 X),
      TauCeti.Manifold.Orientation.IsOrientationPreservingAt stdOrientation o f 0 →
      ∀ {χ : E4 → ℝ}, ContDiff ℝ ∞ χ → HasCompactSupport χ →
      Nonempty (ResidualStepPackage o R f χ)
  /-- Finite-list spatial residual induction preserving joint smoothness,
  recovery, and fixed-point protection. -/
  finite_residual_induction :
    ∀ {n : ℕ} (f : Fin n → SmoothEmbedding (𝓡 4) (𝓡 4) ∞ E4 X),
      (∀ i, TauCeti.Manifold.Orientation.IsOrientationPreservingAt stdOrientation o (f i) 0) →
      ∀ (χ : Fin n → E4 → ℝ), (∀ i, ContDiff ℝ ∞ (χ i)) →
      (∀ i, HasCompactSupport (χ i)) →
      ∀ (indices : List (Fin n)) (R : SmoothResidualFamily X),
      Nonempty (FiniteResidualInductionPackage o f χ indices R)
  /-- Existence of a finite plateau-core `FragmentationCoverData` subordinate to
  any open neighborhood assignment `W`. -/
  subordinate_cover :
    ∀ (W : X → Set X), (∀ x, IsOpen (W x)) → (∀ x, x ∈ W x) →
      Nonempty (FragmentationCoverData o W)
  /-- Real-parameter smooth retiming for every ambient isotopy `Φ`. -/
  real_quotient_retiming :
    ∀ (Φ : Diffeotopy (𝓡 4) ∞ X), Nonempty (RealQuotientFamilyPackage Φ)
  /-- Open-cover-subordinate ambient isotopy fragmentation with fixed-point
  protection for every ambient isotopy `Φ` and every open cover `W`. -/
  subordinate_fragmentation :
    ∀ (Φ : Diffeotopy (𝓡 4) ∞ X) (W : X → Set X),
      (∀ x, IsOpen (W x)) → (∀ x, x ∈ W x) →
      Nonempty (AmbientFactorizationPackage o Φ W)

/-- Flagship Suite 1 — Complete GM.6a Characterization & Subordinate Filling
Fragmentation: unifies `Motion`, `Fragmentation`, `BallCharts`,
`FragmentationCover`, `FiniteFragmentation`, `ResidualStep`, `ResidualFamilies`,
`TimeSubdivision`, and `AmbientFragmentation` (Paper F l.587–601). -/
theorem flagship_gm6a_isotopic_iff_eqvGen_ballSupportedChange
    {H : FramedLink → Type} {c : SurfaceData X}
    (F G : Filling H X o c) (W : X → Set X) (hW : ∀ x, IsOpen (W x))
    (hxW : ∀ x, x ∈ W x) :
    (F.Isotopic G ↔ Relation.EqvGen BallSupportedChange F G) ∧
    (∀ {Φ : Diffeotopy (𝓡 4) ∞ X} {e : Fin F.n ≃ Fin G.n},
      RealizesMotion F G Φ e →
      ∃ P : AmbientFactorizationPackage o Φ W,
        SupportedMotion.transport F P.factors = move F Φ ∧
        BallSupportedChange (move F Φ) G ∧
        List.IsChain BallSupportedChange (fillingStepList F P.factors) ∧
        (fillingStepList F P.factors).head (fillingStepList_ne_nil F P.factors) = F ∧
        (fillingStepList F P.factors).getLast (fillingStepList_ne_nil F P.factors) = move F Φ) := by
  refine ⟨isotopic_iff_eqvGen_ballSupportedChange F G, ?_⟩
  intro Φ e hR
  obtain ⟨P, htr, hstat, -⟩ :=
    exists_subordinate_factorization_of_realizesMotion hR W hW hxW
  refine ⟨P, htr, hstat, fillingStepList_chain F P.factors,
    fillingStepList_head F P.factors, ?_⟩
  rw [fillingStepList_getLast, htr]

/-- Flagship Suite 2 — Disc Placements, Collared Ball Charts, Coordinate Motion
Extensions & Regular-Cut Avoidance Synthesis: unifies `Motion`, `DiscPlacement`,
`Fragmentation`, `BallCharts`, `BallChartMotion`, and `LocalFactors`
(Paper F l.587–601, 700–701). -/
theorem flagship_disc_placement_and_regular_cut_avoidance_synthesis
    {H : FramedLink → Type} {c : SurfaceData X}
    (F : Filling H X o c) (height : X → ℝ) (hcont : Continuous height)
    (hreg : ∀ x, height x = 0 → mfderiv (𝓡 4) 𝓘(ℝ, ℝ) height x ≠ 0)
    {O : Set X} (hO : IsOpen O) (hOc : IsPreconnected O)
    (hBO : ∀ i, F.chart i '' closedBall (0 : E4) 1 ⊆ O) :
    Nonempty (DiscPlacementData F O (height ⁻¹' {0})) ∧
    Nonempty (DiscPlacementMotionPackage F O (height ⁻¹' {0})) ∧
    (∃ P : BallAvoidanceFactorizationPackage F (height ⁻¹' {0}) O,
      let G := SupportedMotion.transport F P.factors
      F.Isotopic G ∧ Relation.EqvGen BallSupportedChange F G ∧
      (∀ t x, x ∉ O → SupportedMotion.composite P.factors (t, x) = x) ∧
      (∀ i, Disjoint (G.chart i '' closedBall (0 : E4) 1) (height ⁻¹' {0}))) ∧
    (∀ (i : Fin F.n) (Λ : Diffeotopy (𝓡 4) ∞ E4) {K : Set E4},
      IsCompact K → K ⊆ ball (0 : E4) 1 → (∀ t z, z ∉ K → Λ (t, z) = z) →
      ∃ a : SupportedMotion X o, a.chart = F.chart i ∧
        BallSupportedChange F (move F a.motion) ∧
        (∀ t z, z ∈ closedBall (0 : E4) 1 → a.motion (t, F.chart i z) = F.chart i (Λ (t, z))) ∧
        (∀ j ≠ i, ∀ t, ∀ y ∈ closedBall (0 : E4) 1,
          a.motion (t, F.chart j y) = F.chart j y)) := by
  have hDP : Nonempty (DiscPlacementData F O (height ⁻¹' {0})) :=
    exists_discPlacementData_avoiding_in F (isClosed_singleton.preimage hcont)
      (dense_compl_regular_cut height hreg) hO hOc hBO
  obtain ⟨D⟩ := hDP
  have hMP : Nonempty (DiscPlacementMotionPackage F O (height ⁻¹' {0})) :=
    D.exists_motion_package
  obtain ⟨P⟩ := exists_ballAvoidance_regular_cut_in F height hcont hreg hO hBO
  refine ⟨⟨D⟩, hMP, ⟨P, (P.isotopic_and_eqvGen).1, (P.isotopic_and_eqvGen).2.1,
    P.fix_outside_O, (P.isotopic_and_eqvGen).2.2⟩, ?_⟩
  intro i Λ K hK hKball hfix
  exact exists_supportedMotion_on_filling_ball F i Λ hK hKball hfix

/-- Flagship Suite 3 — Small Displacements, Quantitative C¹ Cutoffs & Uniform
Time-Chart Subdivision Synthesis: unifies `SmallDisplacement`, `CutoffFactors`,
`TimeSubdivision`, `TimeCharts`, and `ResidualFamilies` (Paper F l.587–601). -/
theorem flagship_cutoff_displacement_and_c1_time_subdivision_synthesis
    {ι : Type*} [Finite ι] (Φ : Diffeotopy (𝓡 4) ∞ X)
    (f : ι → SmoothEmbedding (𝓡 4) (𝓡 4) ∞ E4 X)
    (hfo : ∀ i, TauCeti.Manifold.Orientation.IsOrientationPreservingAt stdOrientation o (f i) 0)
    (χ : ι → E4 → ℝ) (hχ : ∀ i, ContDiff ℝ ∞ (χ i))
    (hcompact : ∀ i, HasCompactSupport (χ i)) :
    (∀ i, Nonempty (CutoffThresholdPackage (χ i))) ∧
    ∃ (N : ℕ) (τ : ℕ → I), 0 < N ∧ τ 0 = 0 ∧ Monotone τ ∧ τ N = 1 ∧
      (timeComposite Φ τ N).final = Φ.final ∧
      ∀ n i, ∃ a : SupportedMotion X o,
        range a.chart ⊆ range (f i) ∧
        (∀ y, χ i y = 1 →
          ((timeIncrement Φ (τ n) (τ (n + 1))).trans a.motion.symm).final (f i y) = f i y) ∧
        ((timeIncrement Φ (τ n) (τ (n + 1))).trans a.motion.symm).final.trans a.motion.final =
          (timeIncrement Φ (τ n) (τ (n + 1))).final ∧
        (∀ t x, (∀ s, Φ (s, x) = x) → a.motion (t, x) = x) := by
  refine ⟨fun i => CutoffThresholdPackage.exists (hχ i) (hcompact i), ?_⟩
  obtain ⟨N, τ, hN, h0, hmono, h1, hfin, hstep⟩ :=
    exists_stepwise_cutoff_factors_of_time_subdivision Φ f hfo χ hχ hcompact
  refine ⟨N, τ, hN, h0, hmono, h1, hfin, fun n i => ?_⟩
  obtain ⟨a, hsub, hagree, hfix⟩ := hstep n i
  refine ⟨a, hsub, fun y hy =>
    residual_final_fix_of_agree (timeIncrement Φ (τ n) (τ (n + 1))) a (hagree y hy).symm,
    residual_final_recover (timeIncrement Φ (τ n) (τ (n + 1))) a, hfix⟩

/-- Flagship Suite 4 — Smooth Residual Induction, Core Covers, Subordinate
Ambient Fragmentation & Regular-Cut Composition Synthesis: unifies
`ResidualFamilies`, `ResidualStep`, `FiniteFragmentation`, `FragmentationCover`,
`AmbientFragmentation`, `TimeSubdivision`, `Fragmentation`, `Motion`,
`BallCharts`, and `LocalFactors` (Paper F l.587–601, 700–701). -/
theorem flagship_smooth_residual_induction_and_subordinate_fragmentation_synthesis
    (Φ : Diffeotopy (𝓡 4) ∞ X) (W : X → Set X)
    (hW : ∀ x, IsOpen (W x)) (hxW : ∀ x, x ∈ W x) :
    Nonempty (RealQuotientFamilyPackage Φ) ∧
    Nonempty (FragmentationCoverData o W) ∧
    (∃ P : AmbientFactorizationPackage o Φ W,
      (SupportedMotion.composite P.factors).final = Φ.final ∧
      (SupportedMotion.composite (reverseInvFactors P.factors)).final = Φ.final.symm ∧
      (∀ x, (∀ t, Φ (t, x) = x) → ∀ a ∈ P.factors, ∀ t, a.motion (t, x) = x) ∧
      (∀ a ∈ P.factors, ∃ x : X, range a.chart ⊆ W x) ∧
      ∀ {H : FramedLink → Type} {c : SurfaceData X} (F : Filling H X o c),
        SupportedMotion.transport F P.factors = move F Φ ∧
        SupportedMotion.transport (move F Φ) (reverseInvFactors P.factors) = F ∧
        Relation.EqvGen BallSupportedChange F (move F Φ)) := by
  obtain ⟨Q⟩ := RealQuotientFamilyPackage.exists Φ
  obtain ⟨C⟩ := FragmentationCoverData.exists (o := o) W hW hxW
  obtain ⟨P⟩ := exists_supported_factorization_subordinate (o := o) Φ W hW hxW
  refine ⟨⟨Q⟩, ⟨C⟩, ⟨P, P.final_eq, ?_, P.protects_fixed, P.subordinate, ?_⟩⟩
  · rw [composite_reverseInvFactors_final, P.final_eq]
  · intro H c F
    have htr := (P.transport_and_eqvGen F).1
    refine ⟨htr, ?_, (P.transport_and_eqvGen F).2.1⟩
    rw [← htr]
    exact transport_reverseInvFactors F P.factors

/-- Top-level master bundle unifying all fifteen `ExoticS4.Lib.Movie.*`
fragmentation and ball-motion leaves on a closed oriented smooth four-manifold
`(X, o)`: packages the filling-motion & disc suite, the local cutoff & C¹
time-chart suite, the smooth residual & subordinate cover suite, the exact
GM.6a equivalence `F.Isotopic G ↔ Relation.EqvGen BallSupportedChange F G`,
diffeomorphism pushforward equivariance of `SupportedMotion` lists, and
combined move-then-avoid-regular-cut factorization
(Paper F l.587–601, 700–701). -/
structure MasterAmbientFragmentationBallMotionBundle
    (X : ClosedSmooth4) (o : X.Orientation) : Prop where
  /-- Suite 1 (`Motion`, `Fragmentation`, `DiscPlacement`, `BallCharts`,
  `BallChartMotion`, `LocalFactors`). -/
  motion_and_disc_suite : FillingMotionAndDiscSuite X o
  /-- Suite 2 (`SmallDisplacement`, `CutoffFactors`, `TimeSubdivision`,
  `TimeCharts`). -/
  cutoff_and_time_chart_suite : LocalCutoffAndTimeChartSuite X o
  /-- Suite 3 (`ResidualFamilies`, `ResidualStep`, `FiniteFragmentation`,
  `FragmentationCover`, `AmbientFragmentation`). -/
  residual_and_cover_suite : SpatialResidualAndCoverSuite X o
  /-- Unconditional GM.6a equivalence between filling isotopy and finite chains
  of ball-supported changes. -/
  gm6a_isotopic_iff_eqvGen :
    ∀ {H : FramedLink → Type} {c : SurfaceData X} (F G : Filling H X o c),
      F.Isotopic G ↔ Relation.EqvGen BallSupportedChange F G
  /-- Exact transport, reversal, and intermediate chain laws for all factor lists. -/
  supported_factor_algebra :
    ∀ {H : FramedLink → Type} {c : SurfaceData X} (F : Filling H X o c)
      (L : List (SupportedMotion X o)),
      SupportedMotion.transport F L = move F (SupportedMotion.composite L) ∧
      SupportedMotion.transport (SupportedMotion.transport F L) (reverseInvFactors L) = F ∧
      List.IsChain BallSupportedChange (fillingStepList F L) ∧
      (fillingStepList F L).length = L.length + 1
  /-- Diffeomorphism conjugation equivariance for `SupportedMotion` factor lists. -/
  diffeomorph_pushforward :
    ∀ {Y : ClosedSmooth4} {o' : Y.Orientation} (φ : X ≃ₘ⟮𝓡 4, 𝓡 4⟯ Y)
      (hφ : ∀ x, TauCeti.Manifold.Orientation.IsOrientationPreservingAt o o' φ x)
      (L : List (SupportedMotion X o)),
      (SupportedMotion.composite (L.map (supportedMotionMap φ hφ))).final =
        (φ.symm.trans (SupportedMotion.composite L).final).trans φ
  /-- Stepwise cutoff factorization of uniform `C¹` chart subdivisions. -/
  stepwise_cutoff_bridge :
    ∀ {n : ℕ} (Φ : Diffeotopy (𝓡 4) ∞ X)
      (f : Fin n → SmoothEmbedding (𝓡 4) (𝓡 4) ∞ E4 X),
      (∀ i, TauCeti.Manifold.Orientation.IsOrientationPreservingAt stdOrientation o (f i) 0) →
      ∀ (χ : Fin n → E4 → ℝ), (∀ i, ContDiff ℝ ∞ (χ i)) →
      (∀ i, HasCompactSupport (χ i)) →
      ∃ (N : ℕ) (τ : ℕ → I), 0 < N ∧ τ 0 = 0 ∧ Monotone τ ∧ τ N = 1 ∧
        (timeComposite Φ τ N).final = Φ.final ∧
        ∀ k i, ∃ a : SupportedMotion X o,
          range a.chart ⊆ range (f i) ∧
          (∀ y, χ i y = 1 → a.motion.final (f i y) =
            (timeIncrement Φ (τ k) (τ (k + 1))).final (f i y)) ∧
          (∀ t x, (∀ s, Φ (s, x) = x) → a.motion (t, x) = x)
  /-- Combined ambient-isotopy factorization followed by regular-cut clearance
  for every filling, ambient isotopy, and continuous regular height function. -/
  move_then_avoid_regular_cut :
    ∀ {H : FramedLink → Type} {c : SurfaceData X} (F : Filling H X o c)
      (Φ : Diffeotopy (𝓡 4) ∞ X) (height : X → ℝ), Continuous height →
      (∀ x, height x = 0 → mfderiv (𝓡 4) 𝓘(ℝ, ℝ) height x ≠ 0) →
      ∃ (L₁ L₂ : List (SupportedMotion X o)),
        (SupportedMotion.composite L₁).final = Φ.final ∧
        SupportedMotion.transport F L₁ = move F Φ ∧
        Relation.EqvGen BallSupportedChange F (SupportedMotion.transport F (L₁ ++ L₂)) ∧
        F.Isotopic (SupportedMotion.transport F (L₁ ++ L₂)) ∧
        ∀ i, Disjoint ((SupportedMotion.transport F (L₁ ++ L₂)).chart i '' closedBall (0 : E4) 1)
          (height ⁻¹' {0})

/-- Unconditional capstone theorem: every closed oriented smooth four-manifold
`(X, o)` canonically carries the complete fifteen-leaf
`MasterAmbientFragmentationBallMotionBundle X o`
(Paper F l.587–601, 700–701). -/
theorem master_ambient_fragmentation_ball_motion_unification
    (X : ClosedSmooth4) (o : X.Orientation) :
    MasterAmbientFragmentationBallMotionBundle X o where
  motion_and_disc_suite :=
    { local_ball_charts := fun {_} hV {_} hx => exists_ballChart_mem_open hV hx
      collared_source_embeddings := fun {_} hβ {_} hV hsub =>
        SourceEmbeddingPackage.exists hβ hV hsub
      coord_motion_extension := fun {_} hβ Λ {_} hK hKball hfix =>
        exists_supportedMotion_in_ballChart hβ Λ hK hKball hfix
      local_disc_factors := fun f g hg hfo hgo {_} hA =>
        LocalDiscFactorPackage.exists f g hg hfo hgo hA
      regular_cut_avoidance := fun {_ _} F height hcont hreg {_} hO hBO =>
        exists_ballAvoidance_regular_cut_in F height hcont hreg hO hBO }
  cutoff_and_time_chart_suite :=
    { small_displacement_extension := fun f hfo {_ _} hu hcmp hbd hK =>
        SmallDisplacementFactorPackage.exists_of_fderiv_bound f hfo hu hcmp hbd hK
      uniform_cutoff_factors := fun f hfo {_} hχ hcmp =>
        exists_cutoffFactorPackage_uniform f hfo hχ hcmp
      uniform_c0_time_subdivision := fun Φ {_} hK {_} hU hdiag =>
        TimeSubdivisionPackage.exists Φ hK hU hdiag
      uniform_c1_chart_subdivision := fun Φ {_} ψ K hK hsrc ε hε =>
        ChartSubdivisionPackage.exists Φ ψ K hK hsrc ε hε }
  residual_and_cover_suite :=
    { smooth_residual_step := fun R f hfo {_} hχ hcmp =>
        ResidualStepPackage.exists R f hfo hχ hcmp
      finite_residual_induction := fun {_} f hfo χ hχ hcmp indices R =>
        FiniteResidualInductionPackage.exists f hfo χ hχ hcmp indices R
      subordinate_cover := fun W hW hxW => FragmentationCoverData.exists W hW hxW
      real_quotient_retiming := fun Φ => RealQuotientFamilyPackage.exists Φ
      subordinate_fragmentation := fun Φ W hW hxW =>
        exists_supported_factorization_subordinate Φ W hW hxW }
  gm6a_isotopic_iff_eqvGen := fun {_ _} F G => isotopic_iff_eqvGen_ballSupportedChange F G
  supported_factor_algebra := fun {_ _} F L =>
    ⟨SupportedMotion.transport_eq_move L F,
      transport_reverseInvFactors F L,
      fillingStepList_chain F L,
      fillingStepList_length F L⟩
  diffeomorph_pushforward := fun {_ _} φ hφ L => composite_map_final φ hφ L
  stepwise_cutoff_bridge := fun {_} Φ f hfo χ hχ hcmp =>
    exists_stepwise_cutoff_factors_of_time_subdivision Φ f hfo χ hχ hcmp
  move_then_avoid_regular_cut := fun {_ _} F Φ height hcont hreg =>
    exists_factors_move_then_avoid_regular_cut F Φ height hcont hreg

end MasterAssembly

end ExoticS4.Lib.Movie.AmbientFragmentationBallMotionAssembly
