module

public import ExoticS4.Lib.Gluing.SmallDiskMovies
public import ExoticS4.Lib.Gluing.OneInputDiskMovies
public import ExoticS4.Lib.Gluing.MultiInputSplitBall
public import ExoticS4.Lib.Gluing.MultiInputDiskMovies
public import ExoticS4.Lib.Gluing.MultiInputKhovanovBridge
public import ExoticS4.Lib.Gluing.ArcMovieFunctoriality
public import ExoticS4.Lib.Gluing.ReturningCollar
public import ExoticS4.Lib.Gluing.CollarPathCategory
public import ExoticS4.Lib.Gluing.BandSlidePrimitive
public import ExoticS4.Lib.Gluing.BandSlideFilling
public import ExoticS4.Lib.Gluing.CutBaseChange
public import ExoticS4.Lib.Gluing.CutWidthPairing
public import ExoticS4.Lib.Gluing.IndependentPageHom
public import ExoticS4.Lib.Gluing.PageEndSlide
public import ExoticS4.Lib.Gluing.PositiveBank

/-!
# Multi-input disk movies, returning collars, band slides, cut base-change, and vacuum banks

This pure-library assembly unifies fifteen `ExoticS4.Lib.Gluing.*` leaf modules supporting
Paper F §§1–5, 8 and Paper X §§2, 5, 8 into five integrated layers:

1. **Normalized small-disk, one-input, and multi-input split-ball geometry**
   (`SmallDiskMovies`, `OneInputDiskMovies`, `MultiInputSplitBall`, `MultiInputDiskMovies`):
   ambient ball-isotopy equivalence calculus and motion inversion (`RealizesMotion.inverseBall`),
   unconditional radial normalization to the unit four-ball, nullary/unary state equivalences and
   degree additivity, equator cones and Möbius boost group laws, stereographic cap charts,
   unified `n`-input `splitInputs`/`splitInner`/`splitOrder` geometry, equatorial `S_n`
   permutation cobordisms (`splitPermCobordism`), and nested operadic grafting
   (`splitGraftFilling`, `splitGraftCobordism`, `splitGraft_eval_lasagnaAlgebra`).
2. **Multi-input Khovanov bridge, arc-movie functoriality, and derived gluing assembly**
   (`MultiInputKhovanovBridge`, `ArcMovieFunctoriality`, `SmallDiskMovies`, `OneInputDiskMovies`,
   `MultiInputSplitBall`, `MultiInputDiskMovies`, `PositiveBank`):
   equatorial unknot framing, shifted foam composition, presentation-level discharge of
   `SphericalFunctoriality` via `ArcSphericalPresentationLaws`, `GeometricSplitPresentationFamily`
   and `GeometricSplitMovieData` exact agreement with `LasagnaAlgebra` evaluations (nullary,
   unary, `splitInner`, `splitPerm`, `splitGraft`), `ArcDiskGluingInputs.toDerivedGluingTheory`
   with positive-bank stationary isotopy compatibility, and char-0 Laurent pigment reduction.
3. **Returning collars, linearized path categories, band-slide primitives, and recut fillings**
   (`ReturningCollar`, `CollarPathCategory`, `BandSlidePrimitive`, `BandSlideFilling`):
   `atMark` functoriality, `pathIso` groupoid functoriality, `ofMarkedIso`/`comparePath`/
   `twoPassages` stacking and associativity, chain-level `pathCategory` / `basisCycle` /
   `linearRotation` laws (identity, composition, two-sided inversion, homotopy invariance,
   strict naturality), `BarSlot` combinators and telescoping calculus, `cylinderAction_barSlot`
   and `footSlide_barSlot` primitives, and simultaneous cyclic recut + isotopic filling
   cohomology invariance (`recut_filling_boundary`).
4. **Derived cut base-change, width pairings, independent page Homs, page-end slides, and
   positive vacuum banks**
   (`CutBaseChange`, `CutWidthPairing`, `IndependentPageHom`, `PageEndSlide`, `PositiveBank`):
   `ofAlgHom` functoriality, derived base-change quasi-isomorphism and two-bar associativity
   (`extend`, `derived_square`, `readChangedBank`, `eq_readChangedBank`, `baseChange_insert`),
   two-sided `extendLeft` and `Bimodule.mapCaps` composition/cohomology isomorphism on
   `widthCofiber_caps`, full groupoid calculus for `PageReading.compareH`, cross-page transport
   of local nilpotency for Laurent page-end differences (`barEnd_of_layer_primitives`,
   `faceEnd_of_cut_primitives`), and stationary vacuum-bank normalization (`withVacuumBank`,
   `restrictBank_neg_withVacuumBank`, `cutTangle_withVacuumBank_eq_empty`,
   `markNeg_withVacuumBank`).
5. **Master unified assembly package and flagship cross-leaf theorems**
   (`MultiInputDiskCollarGluingPackage`):
   bundles all fifteen leaves into a coherent geometric-homological package and proves
   simultaneous cross-leaf discharge certificates uniting split-ball arc gluing, collar-path
   band-slide recuts, derived base-change width pairings, independent-page end slides, and
   positive vacuum banks.
-/

@[expose] public noncomputable section

namespace ExoticS4.Lib.Gluing.MultiInputDiskCollarGluingAssembly

open CategoryTheory Filter Metric Set Topology TauCeti
open scoped ContDiff Manifold TensorProduct Topology

/-! ## Section 1: Normalized small-disk, one-input, and multi-input split-ball geometry -/

section SplitBallMovieGeometry

open ExoticS4.Gl2.Tangle ExoticS4.Movie ExoticS4.ClosedDiskMovies

local notation "Sphere" => sphere (0 : E4) 1

/-! ### 1.1 Ambient ball-isotopy equivalence calculus and motion inversion -/

/-- `Filling.Isotopic` is an equivalence relation on fillings with fixed boundary data
(`OneInputDiskMovies`). -/
theorem filling_isotopic_equivalence {H : FramedLink → Type} {W : Type} [TopologicalSpace W]
    [ChartedSpace E4 W] [IsManifold (𝓡 4) ∞ W] {o : Manifold.Orientation (𝓡 4) W (Fin 4)}
    {c : SurfaceData W} :
    Equivalence (Filling.Isotopic (H := H) (W := W) (o := o) (c := c)) :=
  ⟨Filling.Isotopic.refl, fun h => h.symm, fun h₁ h₂ => h₁.trans h₂⟩

/-- `Filling.Isotopic` is reflexive on ball fillings. -/
theorem ballFilling_isotopic_refl {H : FramedLink → Type} {ℓ : FramedLink}
    (B : BallFilling H ℓ) : B.Isotopic B :=
  Filling.Isotopic.refl B

/-- `Filling.Isotopic` is symmetric on ball fillings. -/
theorem ballFilling_isotopic_symm {H : FramedLink → Type} {ℓ : FramedLink}
    {B₁ B₂ : BallFilling H ℓ} (h : B₁.Isotopic B₂) : B₂.Isotopic B₁ :=
  h.symm

/-- `Filling.Isotopic` is transitive on ball fillings. -/
theorem ballFilling_isotopic_trans {H : FramedLink → Type} {ℓ : FramedLink}
    {B₁ B₂ B₃ : BallFilling H ℓ} (h₁ : B₁.Isotopic B₂) (h₂ : B₂.Isotopic B₃) :
    B₁.Isotopic B₃ :=
  h₁.trans h₂

/-- `Filling.IsotopicAlong` chains across three fillings via diffeotopy concatenation. -/
theorem ballFilling_isotopicAlong_chain {H : FramedLink → Type} {ℓ : FramedLink}
    {B₁ B₂ B₃ : BallFilling H ℓ}
    {Φ Ψ : Diffeotopy (𝓡 4) ∞ E4} {e₁ : Fin B₁.n ≃ Fin B₂.n} {e₂ : Fin B₂.n ≃ Fin B₃.n}
    (h₁ : B₁.IsotopicAlong B₂ Φ e₁) (h₂ : B₂.IsotopicAlong B₃ Ψ e₂) :
    B₁.IsotopicAlong B₃ (Φ.trans Ψ) (e₁.trans e₂) :=
  h₁.trans h₂

/-- Inverting a realized ball motion twice recovers a motion back to the original target
(`SmallDiskMovies.RealizesMotion.inverseBall`). -/
theorem realizesMotion_inverseBall_involutive {H : FramedLink → Type} {ℓ : FramedLink}
    {F G : BallFilling H ℓ} {Φ : Diffeotopy (𝓡 4) ∞ E4} {e : Fin F.n ≃ Fin G.n}
    (h : RealizesMotion F G Φ e) :
    RealizesMotion F G Φ.symm.symm e.symm.symm :=
  h.inverseBall.inverseBall

/-- Inverting a realized ball motion produces an ambient isotopy in the reverse direction. -/
theorem realizesMotion_symm_isotopic {H : FramedLink → Type} {ℓ : FramedLink}
    {F G : BallFilling H ℓ} {Φ : Diffeotopy (𝓡 4) ∞ E4} {e : Fin F.n ≃ Fin G.n}
    (h : RealizesMotion F G Φ e) : G.Isotopic F :=
  h.inverseBall.isotopic

/-- Every ball filling admits an ambiently isotopic representative in the unit ball whose
radial collar presents it (`OneInputDiskMovies` + `MultiInputDiskMovies`). -/
theorem exists_unitBall_radial_self_presentation {n : ℕ} {ℓ : FramedLink}
    (B : BallFilling (fun _ => Option (Fin n)) ℓ) :
    ∃ B' : BallFilling (fun _ => Option (Fin n)) ℓ,
      B.Isotopic B' ∧ B'.IsInUnitBall ∧
      (SphericalCobordism.radial ℓ).presentsBall B' B' ∧
      (SphericalCobordism.radial ℓ).presentsBall B' B := by
  obtain ⟨B', hiso, hunit⟩ := B.exists_isotopic_isInUnitBall
  have hself := radial_presentsBall_of_isInUnitBall B' hunit
  exact ⟨B', hiso, hunit, hself, presentsBall_of_isotopic _ hself hiso.symm⟩

/-- `presentsBall` respects ambient isotopy in both directions on the target filling. -/
theorem presentsBall_iff_of_isotopic {n : ℕ} {src dst : FramedLink}
    (S : SphericalCobordism src dst)
    {inner : BallFilling (fun _ => Option (Fin n)) src}
    {target₁ target₂ : BallFilling (fun _ => Option (Fin n)) dst}
    (hiso : target₁.Isotopic target₂) :
    S.presentsBall inner target₁ ↔ S.presentsBall inner target₂ :=
  ⟨fun h => presentsBall_of_isotopic S h hiso,
   fun h => presentsBall_of_isotopic S h hiso.symm⟩

/-! ### 1.2 Nullary and unary split states, grading, and normalized exteriors -/

/-- Applying the inverse of `nullaryStates` to the vacuum class recovers the empty pure tensor
(`SmallDiskMovies`). -/
theorem nullaryStates_symm_vacuum {k : Type} [Field k] (T : FunctorialGl2Theory k)
    (hnorm : (T.spherical.diagram FramedLink.empty).diagram.complex = Diagram.vacuum)
    (links : Fin 0 → FramedLink) (x : ∀ i, T.linkHomology (links i)) :
    (nullaryStates T hnorm links).symm
        ((T.emptyLinkEquivVacuum hnorm).symm T.vacuumClass) =
      PiTensorProduct.tprod k x := by
  apply (nullaryStates T hnorm links).injective
  rw [LinearEquiv.apply_symm_apply]
  exact (nullaryStates_tprod T hnorm links x).symm

/-- `nullaryStates` sends every scalar multiple of the empty pure tensor to the corresponding
multiple of the reduced vacuum class. -/
theorem nullaryStates_smul_tprod {k : Type} [Field k] (T : FunctorialGl2Theory k)
    (hnorm : (T.spherical.diagram FramedLink.empty).diagram.complex = Diagram.vacuum)
    (links : Fin 0 → FramedLink) (c : k) (x : ∀ i, T.linkHomology (links i)) :
    nullaryStates T hnorm links (c • PiTensorProduct.tprod k x) =
      c • (T.emptyLinkEquivVacuum hnorm).symm T.vacuumClass := by
  rw [map_smul, nullaryStates_tprod]

/-- Applying the inverse of `oneInputStates` recovers the unary pure tensor. -/
theorem oneInputStates_symm_apply {k : Type} [Field k] (T : FunctorialGl2Theory k)
    (links : Fin 1 → FramedLink) (x : ∀ i, T.linkHomology (links i)) :
    (oneInputStates T links).symm (x 0) = PiTensorProduct.tprod k x := by
  apply (oneInputStates T links).injective
  rw [LinearEquiv.apply_symm_apply]
  exact (oneInputStates_tprod T links x).symm

/-- `oneInputStates` sends a homogeneous unary pure tensor to the same homological degree. -/
theorem oneInputStates_mem_grade_zero {k : Type} [Field k] (T : FunctorialGl2Theory k)
    (links : Fin 1 → FramedLink) (d : ℤ) (x : ∀ i, T.linkHomology (links i))
    (hx : x 0 ∈ T.linkGrade (links 0) d) :
    oneInputStates T links (PiTensorProduct.tprod k x) ∈ T.linkGrade (links 0) d := by
  have h := oneInputStates_grade T links (fun _ => d) x (fun i => by
    have hi : i = 0 := Subsingleton.elim _ _
    subst hi
    exact hx)
  simpa only [Fin.sum_univ_one] using h

/-- Unified nullary exterior presentation: both the unit-ball exterior (`SmallDiskMovies`) and
the unconditional exterior (`OneInputDiskMovies`) present the same tagged nullary filling. -/
theorem nullary_exteriors_both_present {ℓ : FramedLink}
    (B : BallFilling (fun _ => Unit) ℓ) (hn : B.n = 0) (hB : B.IsInUnitBall) :
    (nullaryExterior B hn hB).presentsBall
        (Filling.emptyBall (fun _ => Option (Fin B.n)))
        { B with label := fun i => some i } ∧
      (nullaryExteriorUnnormalized B hn).presentsBall
        (Filling.emptyBall (fun _ => Option (Fin B.n)))
        { B with label := fun i => some i } :=
  ⟨nullaryExterior_presents B hn hB, nullaryExteriorUnnormalized_presents B hn⟩

/-- Unified one-input exterior presentation: `oneInputExterior` presents any one-input filling
both via the radial shell and directly via `oneInputInner` (`SmallDiskMovies` +
`OneInputDiskMovies`). -/
theorem oneInput_exterior_both_present {ℓ : FramedLink}
    (B : BallFilling (fun _ => Unit) ℓ) (hn : B.n = 1) :
    (oneInputExterior B hn).presentsBall
        ((SphericalCobordism.radial (B.link ⟨0, by omega⟩)).labelled
          (H := fun _ => Option (Fin B.n)) (some ⟨0, by omega⟩))
        { B with label := fun i => some i } ∧
      (oneInputExterior B hn).presentsBall
        ((oneInputInner (B.link ∘ finCongr hn.symm)).mapLabels
          fun _ o => o.map (finCongr hn.symm))
        { B with label := fun i => some i } :=
  ⟨oneInputExterior_presents B hn, oneInputExterior_presents_oneInputInner B hn⟩

/-- Evaluating a nullary filling in any `LasagnaAlgebra` via `nullaryExteriorUnnormalized`
equals evaluating the empty ball under the exterior shell (`OneInputDiskMovies` +
`MultiInputDiskMovies`). -/
theorem nullaryExteriorUnnormalized_eval_lasagnaAlgebra {k : Type} [CommRing k]
    (A : LasagnaAlgebra k) {ℓ : FramedLink} (B : BallFilling A.H ℓ) (hn : B.n = 0) :
    (nullaryExteriorUnnormalized B.geometry hn).eval A (A.ev (Filling.emptyBall A.H)) =
      A.ev B := by
  rcases B with ⟨m, chart, link, label, surface, hball, hdisj, hsurf, hcol, hend⟩
  dsimp only at hn ⊢
  subst hn
  let B₀ : BallFilling A.H ℓ :=
    ⟨0, chart, link, label, surface, hball, hdisj, hsurf, hcol, hend⟩
  have h1 := splitInner_eval_lasagnaAlgebra A B₀ (nullaryExteriorUnnormalized B₀.geometry rfl)
    (nullaryExteriorUnnormalized_presents B₀.geometry rfl)
  rw [splitInner_eval_zero A link label] at h1
  exact h1

/-- Evaluating a one-input filling in any `LasagnaAlgebra` via `oneInputExterior` equals
applying the exterior shell to the sole input label (`OneInputDiskMovies` +
`MultiInputDiskMovies`). -/
theorem oneInputExterior_eval_lasagnaAlgebra {k : Type} [CommRing k]
    (A : LasagnaAlgebra k) {ℓ : FramedLink} (B : BallFilling A.H ℓ) (hn : B.n = 1) :
    (oneInputExterior B.geometry hn).eval A (B.label ⟨0, by omega⟩) = A.ev B := by
  rcases B with ⟨m, chart, link, label, surface, hball, hdisj, hsurf, hcol, hend⟩
  dsimp only at hn ⊢
  subst hn
  let B₁ : BallFilling A.H ℓ :=
    ⟨1, chart, link, label, surface, hball, hdisj, hsurf, hcol, hend⟩
  have h1 := splitInner_eval_lasagnaAlgebra A B₁ (oneInputExterior B₁.geometry rfl)
    (oneInputExterior_presents B₁.geometry rfl)
  rw [splitInner_eval_one A link label] at h1
  exact h1

/-! ### 1.3 Equator cones, Möbius boosts, stereographic caps, and radial sphere diffeos -/

/-- The Möbius boost along a unit vector `c` is an invertible action of `(0, ∞)` on `E4`
(`MultiInputSplitBall`). -/
theorem mobiusBoost_inv_left {c : E4} (hc : ‖c‖ = 1) {lam : ℝ} (hlam : 0 < lam) (y : E4) :
    mobiusBoost c lam⁻¹ (mobiusBoost c lam y) = y := by
  rw [mobiusBoost_comp hc hlam (inv_pos.mpr hlam), mul_inv_cancel₀ hlam.ne', mobiusBoost_one]

/-- Right-inverse law for the Möbius boost action of `(0, ∞)`. -/
theorem mobiusBoost_inv_right {c : E4} (hc : ‖c‖ = 1) {lam : ℝ} (hlam : 0 < lam) (y : E4) :
    mobiusBoost c lam (mobiusBoost c lam⁻¹ y) = y := by
  rw [mobiusBoost_comp hc (inv_pos.mpr hlam) hlam, inv_mul_cancel₀ hlam.ne', mobiusBoost_one]

/-- For every unit vector `c` and `lam > 0`, `mobiusBoost c lam` is a bijection on `E4`. -/
theorem mobiusBoost_bijective {c : E4} (hc : ‖c‖ = 1) {lam : ℝ} (hlam : 0 < lam) :
    Function.Bijective (mobiusBoost c lam) :=
  Function.bijective_iff_has_inverse.mpr
    ⟨mobiusBoost c lam⁻¹, mobiusBoost_inv_left hc hlam, mobiusBoost_inv_right hc hlam⟩

/-- For every unit vector `c` and `lam > 0`, `mobiusBoost c lam` maps the unit sphere to itself. -/
theorem mobiusBoost_mem_sphere_iff {c : E4} (hc : ‖c‖ = 1) {lam : ℝ} (hlam : 0 < lam) (y : E4) :
    mobiusBoost c lam y ∈ sphere (0 : E4) 1 ↔ y ∈ sphere (0 : E4) 1 := by
  simp only [mem_sphere_zero_iff_norm, norm_mobiusBoost hc hlam]

/-- Distinct equator cones for `n ≥ 2` never share a point, and none contains `0`. -/
theorem equatorCone_disjoint_and_zero_notMem {n : ℕ} (hn : 2 ≤ n) {i j : Fin n} (hij : i ≠ j) :
    Disjoint (openCone (equatorCenter n i : E4) (equatorAlpha n))
      (openCone (equatorCenter n j : E4) (equatorAlpha n)) ∧
      (0 : E4) ∉ openCone (equatorCenter n i : E4) (equatorAlpha n) ∧
      0 < equatorRadius n ∧ equatorRadius n ≤ 1 / 2 ∧
      0 < equatorAlpha n ∧ equatorAlpha n < 1 :=
  ⟨pairwise_disjoint_equatorCone hn hij,
   zero_notMem_openCone _ _,
   equatorRadius_pos hn,
   equatorRadius_le_half n,
   equatorAlpha_pos n,
   equatorAlpha_lt_one hn⟩

/-- Scaling a point inside an equator cone by a positive scalar keeps it in the same cone. -/
theorem smul_mem_equatorCone {n : ℕ} (i : Fin n) {t : ℝ} (ht : 0 < t) {y : E4} :
    t • y ∈ openCone (equatorCenter n i : E4) (equatorAlpha n) ↔
      y ∈ openCone (equatorCenter n i : E4) (equatorAlpha n) :=
  smul_mem_openCone ht

/-- Stereographic projection `stereo0` and `invStereo0` form inverse coordinates away from the
antipodal pole (`MultiInputDiskMovies`). -/
theorem stereo0_invStereo0_roundTrip (w : EuclideanSpace ℝ (Fin 3)) :
    stereo0 (invStereo0 w : E4) = w ∧ ‖(invStereo0 w : E4)‖ = 1 :=
  ⟨stereo0_invStereo0 w, norm_invStereoVec w⟩

/-- On the open northern cap `{u : Sphere | (u : E4) 0 ≠ -1}`, `invStereo0 ∘ stereo0` is the
identity. -/
theorem invStereo0_stereo0_eq {u : Sphere} (hu : (u : E4) 0 ≠ -1) :
    invStereo0 (stereo0 (u : E4)) = u :=
  invStereo0_stereo0 hu

/-- The radial sphere diffeomorphism preserves norms and restricts to the identity on the inner
ball `‖y‖ ≤ r₁` and to radial action of `Φ.final` on the outer region `r₂ ≤ ‖y‖`
(`MultiInputDiskMovies`). -/
theorem radialSphereDiffeo_profile (Φ : Diffeotopy (𝓡 3) ∞ Sphere) {r₁ r₂ : ℝ}
    (hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂) :
    (∀ y : E4, ‖radialSphereDiffeo Φ hr₁ hr₁₂ y‖ = ‖y‖) ∧
    (∀ y : E4, ‖y‖ ≤ r₁ → radialSphereDiffeo Φ hr₁ hr₁₂ y = y) ∧
    (∀ y : E4, r₂ ≤ ‖y‖ →
      radialSphereDiffeo Φ hr₁ hr₁₂ y = ‖y‖ • (Φ.final (normalizeSphere y) : E4)) :=
  ⟨fun y => norm_radialSphereDiffeo Φ hr₁ hr₁₂ y,
   fun _ hy => radialSphereDiffeo_of_le Φ hr₁ hr₁₂ hy,
   fun _ hy => radialSphereDiffeo_of_ge Φ hr₁ hr₁₂ hy⟩

/-- Composition of radial sphere diffeomorphisms matches diffeotopy concatenation. -/
theorem radialSphereDiffeo_comp_eq (Φ₁ Φ₂ : Diffeotopy (𝓡 3) ∞ Sphere) {r₁ r₂ : ℝ}
    (hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂) (y : E4) :
    radialSphereDiffeo (Φ₁.trans Φ₂) hr₁ hr₁₂ y =
      radialSphereDiffeo Φ₂ hr₁ hr₁₂ (radialSphereDiffeo Φ₁ hr₁ hr₁₂ y) :=
  radialSphereDiffeo_trans Φ₁ Φ₂ hr₁ hr₁₂ y

/-! ### 1.4 Unified `n`-input split ball, permutation symmetry, and nested operadic grafting -/

/-- Complete structural summary of the unified `n`-input split ball `splitInner links` for any
`n : ℕ` (`MultiInputSplitBall` + `MultiInputDiskMovies`). -/
theorem splitInner_summary {n : ℕ} (links : Fin n → FramedLink) :
    (splitInner links).n = n ∧
    (splitInner links).IsInUnitBall ∧
    StrictMono (splitOrder links) ∧
    (∀ i, (splitInner links).label i = some (splitOrder links i)) ∧
    (∀ i, (splitInner links).link i = links (splitOrder links i)) ∧
    (SphericalCobordism.radial (splitInputs links)).presentsBall
      (splitInner links) (splitInner links) ∧
    (SphericalCobordism.radial (splitInputs links)).presentsBall (splitInner links)
      { (splitInner links).reindex (splitOrder links).symm with label := fun i => some i } :=
  ⟨splitInner_n links,
   splitInner_unitBall links,
   strictMono_splitOrder links,
   splitInner_label links,
   splitInner_link links,
   splitInner_presents_self links,
   splitInner_presents_reindexed links⟩

/-- The inverse of `splitOrder` is also strictly monotone for every `n : ℕ`. -/
theorem strictMono_splitOrder_symm {n : ℕ} (links : Fin n → FramedLink) :
    StrictMono (splitOrder links).symm := fun a b hab => by
  refine (strictMono_splitOrder links).lt_iff_lt.mp ?_
  simpa only [Equiv.apply_symm_apply] using hab

/-- Evaluating `splitInnerLabelled` at `e = Equiv.refl _` under `splitPermCobordism` acts with
Koszul sign `+1`. -/
theorem splitPermCobordism_refl_eval_lasagnaAlgebra {k : Type} [CommRing k]
    (A : LasagnaAlgebra k) {n : ℕ} (links : Fin n → FramedLink)
    (v : ∀ i : Fin n, A.H (links i)) (degree : Fin n → ℤ)
    (hv : ∀ i : Fin n, v i ∈ A.grade (links i) (degree i)) :
    (splitPermCobordism links (Equiv.refl (Fin n))).eval A
        (A.ev (splitInnerLabelled links v)) =
      A.ev (splitInnerLabelled (links ∘ Equiv.refl (Fin n))
        (fun j => v (Equiv.refl (Fin n) j))) := by
  have h := splitPermCobordism_eval_lasagnaAlgebra A links (Equiv.refl (Fin n)) v degree hv
  simpa only [Lasagna.SignedInputs.sign_self, Units.val_one, Int.cast_one, one_smul] using h

/-- Complete structural summary of `splitGraftFilling` and `splitGraftCobordism` for nested
operadic grafting (`MultiInputDiskMovies`). -/
theorem splitGraft_geometry_summary {n m : ℕ} (outer : Fin n → FramedLink) (i : Fin n)
    (inner : Fin m → FramedLink) :
    (splitGraftFilling outer i inner).n = (n - 1) + m ∧
    (splitGraftFilling outer i inner).IsInUnitBall ∧
    StrictMono (Filling.graftPosition i ∘ graftEquiv i m) ∧
    (∀ u : Sphere,
      ((splitGraftSphereDiffeotopy outer i inner).final u : E4) ∈
          (splitInputs (graftLinks outer i inner)).cone ↔
        (u : E4) ∈ (splitInputs (Function.update outer i (splitInputs inner))).cone) :=
  ⟨splitGraftFilling_n outer i inner,
   splitGraftFilling_unitBall outer i inner,
   strictMono_graftPosition_comp_graftEquiv i m,
   splitGraftSphereDiffeotopy_cone outer i inner⟩

/-- Applying `splitInner_eval_lasagnaAlgebra` to the radial self-presentation of `splitInner`
recovers the radial identity on `splitInnerLabelled`. -/
theorem splitInner_radial_eval_lasagnaAlgebra {k : Type} [CommRing k] (A : LasagnaAlgebra k)
    {n : ℕ} (links : Fin n → FramedLink) (v : ∀ i : Fin n, A.H (links i)) :
    (SphericalCobordism.radial (splitInputs links)).eval A
        (A.ev (splitInnerLabelled links v)) =
      A.ev (splitInnerLabelled links v) := by
  rw [SphericalCobordism.eval_apply]
  exact A.ev_radial _ _ ⟨rfl, 1 / 2, by norm_num, rfl,
    Eventually.of_forall fun _ => rfl, rfl, Eventually.of_forall fun _ => rfl⟩

/-! ### 1.5 Section 1 bundled package -/

/-- Bundled geometric package uniting `SmallDiskMovies`, `OneInputDiskMovies`,
`MultiInputSplitBall`, and `MultiInputDiskMovies` on a chosen lasagna algebra and input tuple. -/
structure SplitBallMovieGeometryPackage (k : Type) [CommRing k] where
  /-- Ambient signed lasagna algebra. -/
  algebra : LasagnaAlgebra k
  /-- Arity of the outer split ball. -/
  outerArity : ℕ
  /-- Arity of the inner grafted split ball. -/
  innerArity : ℕ
  /-- Incoming framed links of the outer split ball. -/
  outerLinks : Fin outerArity → FramedLink
  /-- Chosen grafting slot in the outer split ball. -/
  graftSlot : Fin outerArity
  /-- Incoming framed links of the inner split ball. -/
  innerLinks : Fin innerArity → FramedLink
  /-- Permutation acting on the outer split ball. -/
  perm : Equiv.Perm (Fin outerArity)
  /-- Homogeneous degrees of the outer split-ball labels. -/
  outerDegrees : Fin outerArity → ℤ
  /-- Labels on the outer split ball. -/
  outerLabels : ∀ i : Fin outerArity, algebra.H (outerLinks i)
  /-- Homogeneity witness for the outer labels. -/
  outerLabels_grade : ∀ i, outerLabels i ∈ algebra.grade (outerLinks i) (outerDegrees i)
  /-- Labels on the outer split ball with slot `graftSlot` replaced by `splitInputs innerLinks`. -/
  graftOuterLabels :
    ∀ j : Fin outerArity,
      algebra.H (Function.update outerLinks graftSlot (splitInputs innerLinks) j)
  /-- Labels on the inner split ball. -/
  innerLabels : ∀ j : Fin innerArity, algebra.H (innerLinks j)
  /-- Matching of the inner split-ball evaluation with the grafted slot label. -/
  inner_eval_eq :
    algebra.ev (splitInnerLabelled innerLinks innerLabels) =
      (Function.update_self graftSlot (splitInputs innerLinks) outerLinks) ▸
        graftOuterLabels graftSlot

namespace SplitBallMovieGeometryPackage

/-- Unified Section 1 certificate: simultaneously certifies unit-ball placement, self-presentation,
grading, equatorial `S_n` Koszul reindexing, and nested operadic grafting associativity. -/
theorem geometry_certificate {k : Type} [CommRing k] (P : SplitBallMovieGeometryPackage k) :
    (splitInner P.outerLinks).IsInUnitBall ∧
    (SphericalCobordism.radial (splitInputs P.outerLinks)).presentsBall
      (splitInner P.outerLinks) (splitInner P.outerLinks) ∧
    (P.algebra.ev (splitInnerLabelled P.outerLinks P.outerLabels) ∈
      P.algebra.grade (splitInputs P.outerLinks) (∑ i, P.outerDegrees i)) ∧
    ((splitPermCobordism P.outerLinks P.perm).eval P.algebra
        (P.algebra.ev (splitInnerLabelled P.outerLinks P.outerLabels)) =
      ((Lasagna.SignedInputs.sign P.outerDegrees (Equiv.refl _) P.perm : ℤ) : k) •
        P.algebra.ev
          (splitInnerLabelled (P.outerLinks ∘ P.perm)
            (fun j => P.outerLabels (P.perm j)))) ∧
    ((splitGraftFilling P.outerLinks P.graftSlot P.innerLinks).IsInUnitBall ∧
      (splitGraftFilling P.outerLinks P.graftSlot P.innerLinks).n =
        (P.outerArity - 1) + P.innerArity) ∧
    (let outer' := Function.update P.outerLinks P.graftSlot (splitInputs P.innerLinks)
     let F_out := splitInnerLabelled outer' P.graftOuterLabels
     let i₀ : Fin F_out.n := (splitOrder outer').symm P.graftSlot
     have hlink : F_out.link i₀ = splitInputs P.innerLinks := by
       change (splitInner outer').link i₀ = splitInputs P.innerLinks
       rw [splitInner_link, Equiv.apply_symm_apply]
       exact Function.update_self P.graftSlot (splitInputs P.innerLinks) P.outerLinks
     let G_in : BallFilling P.algebra.H (F_out.link i₀) :=
       hlink.symm ▸ splitInnerLabelled P.innerLinks P.innerLabels
     P.algebra.ev (substBallFilling F_out i₀ G_in
       (ballFilling_cast_isInUnitBall hlink (splitInnerLabelled P.innerLinks P.innerLabels)
         (splitInnerLabelled_isInUnitBall P.innerLinks P.innerLabels))) =
       P.algebra.ev F_out) :=
  ⟨splitInner_unitBall P.outerLinks,
   splitInner_presents_self P.outerLinks,
   splitInner_eval_mem_grade P.algebra P.outerLinks P.outerDegrees P.outerLabels
     P.outerLabels_grade,
   splitPermCobordism_eval_lasagnaAlgebra P.algebra P.outerLinks P.perm P.outerLabels
     P.outerDegrees P.outerLabels_grade,
   ⟨splitGraftFilling_unitBall P.outerLinks P.graftSlot P.innerLinks,
    splitGraftFilling_n P.outerLinks P.graftSlot P.innerLinks⟩,
   splitGraft_eval_lasagnaAlgebra P.algebra P.outerLinks P.graftSlot P.innerLinks
     P.graftOuterLabels P.innerLabels P.inner_eval_eq⟩

end SplitBallMovieGeometryPackage

end SplitBallMovieGeometry

/-! ## Section 2: Multi-input Khovanov bridge, arc-movie functoriality, and derived gluing -/

section KhovanovArcGluing

open ExoticS4.Gl2 ExoticS4.Gl2.Tangle ExoticS4.Movie ExoticS4.ClosedDiskMovies

/-! ### 2.1 Equatorial unknot, shifted foam composition, and signed spherical functoriality -/

/-- The equatorial normal projection is surjective and vanishes precisely on the equatorial
plane `x 2 = 0 ∧ x 3 = 0` (`ArcMovieFunctoriality`). -/
theorem equatorialNormalProj_summary :
    Function.Surjective equatorialNormalProj ∧
    (∀ x : E4, equatorialNormalProj x = 0 ↔ x 2 = 0 ∧ x 3 = 0) :=
  ⟨equatorialNormalProj_surjective, equatorialNormalProj_eq_zero_iff⟩

/-- The equatorial unknot carries the exact cone and unit-normal framing required by the
matching-bend interface (`ArcMovieFunctoriality`). -/
theorem equatorialUnknot_summary :
    equatorialUnknot.cone = {x : E4 | x ≠ 0 ∧ x 2 = 0 ∧ x 3 = 0} ∧
    (∀ᶠ x in 𝓝ˢ equatorialUnknot.cone,
      equatorialUnknot.f x = ‖x‖⁻¹ • (WithLp.toLp 2 ![x 2, x 3] : E2)) :=
  ⟨equatorialUnknot_cone, equatorialUnknot_frame⟩

/-- Under `SphericalFunctoriality` discharged from `ArcSphericalPresentationLaws`, radial
cobordisms act by the identity, composition is strictly functorial, and filling-isotopic
cobordisms induce equal maps (`ArcMovieFunctoriality`). -/
theorem sphericalFunctoriality_of_presentationLaws {k : Type} [Field k]
    (T : FunctorialGl2Theory k) (L : ArcSphericalPresentationLaws T.signedMovies) :
    (T.spherical.diagram FramedLink.empty).diagram.complex = Diagram.vacuum ∧
    (∀ ℓ : FramedLink, T.cobordismMap (SphericalCobordism.radial ℓ) = LinearMap.id) ∧
    (∀ {ℓ₀ ℓ₁ ℓ₂ : FramedLink} (S₁ : SphericalCobordism ℓ₀ ℓ₁) (S₂ : SphericalCobordism ℓ₁ ℓ₂),
      T.cobordismMap (S₁.comp S₂) = (T.cobordismMap S₂).comp (T.cobordismMap S₁)) ∧
    (∀ {ℓ₀ ℓ₁ : FramedLink} {S₁ S₂ : SphericalCobordism ℓ₀ ℓ₁},
      S₁.filling.Isotopic S₂.filling → T.cobordismMap S₁ = T.cobordismMap S₂) :=
  let F := ArcSphericalPresentationLaws.toSphericalFunctorialityOf T L
  ⟨F.emptyDiagram, fun ℓ => F.radial_id ℓ, fun S₁ S₂ => F.comp_map S₁ S₂,
   fun h => F.filling_isotopic h⟩

/-- Collar-fixed isotopies between spherical cobordisms immediately yield equal cobordism maps
in `SignedSphericalMovies` (`ArcMovieFunctoriality`). -/
theorem signedSphericalMovies_collarFixed_eq
    {R k : Type} [CommRing R] [Field k] [Algebra k R] [Invertible (2 : R)]
    {P : Pigments R} {Label : Type}
    {templates : LocalTemplates.{0, 0, 0, u, v, w} P k Label}
    {closedBoundary : DiagramBoundary Empty}
    {realizesLink : SphericalLinkRealization P k closedBoundary}
    {spherical : SphericalMovieGeometry templates closedBoundary realizesLink}
    (M : SignedSphericalMovies spherical)
    {ℓ₀ ℓ₁ : FramedLink} {S₁ S₂ : SphericalCobordism ℓ₀ ℓ₁}
    {Φ : Diffeotopy (𝓡 4) ∞ E4} {e : Fin S₁.filling.n ≃ Fin S₂.filling.n}
    (hiso : S₁.filling.IsotopicAlong S₂.filling Φ e)
    (a b : ℝ) (ha : 1 / 2 < a) (hb : b < 1)
    (hcollar : ∀ t y, (‖y‖ ≤ a ∨ b ≤ ‖y‖) → Φ (t, y) = y) :
    M.mapCobordism S₁ = M.mapCobordism S₂ :=
  M.mapCobordism_eq_of_collarFixed hiso a b ha hb hcollar

/-! ### 2.2 `GeometricSplitPresentationFamily` and `GeometricSplitMovieData` bridge -/

/-- Shell and ball evaluation laws on `GeometricSplitMovieData` (`MultiInputKhovanovBridge`). -/
theorem geometricSplitMovieData_shell_and_eval {k : Type} [Field k]
    {T : FunctorialGl2Theory k} (D : GeometricSplitMovieData T) :
    (∀ {ℓ ℓ' : FramedLink} (S : SphericalCobordism ℓ ℓ'),
      S.eval D.toLasagnaAlgebra = T.cobordismMap S) ∧
    (∀ {ℓ : FramedLink} (B : BallFilling T.linkHomology ℓ),
      D.toLasagnaAlgebra.ev B =
        T.cobordismMap (D.exterior B.geometry)
          ((D.pres B.link).states (PiTensorProduct.tprod k B.label))) :=
  ⟨fun S => D.toLasagnaAlgebra_shell S, fun B => D.toLasagnaAlgebra_ev B⟩

/-- `splitInner` exterior agreement on `GeometricSplitMovieData` (`MultiInputKhovanovBridge`). -/
theorem geometricSplitMovieData_splitInner_exterior_eq {k : Type} [Field k]
    {T : FunctorialGl2Theory k} (D : GeometricSplitMovieData T)
    {ℓ : FramedLink} (B : BallFilling T.linkHomology ℓ) :
    T.cobordismMap (D.exterior B.geometry)
        (D.toLasagnaAlgebra.ev (splitInnerLabelled B.link B.label)) =
      T.cobordismMap (D.exterior B.geometry)
        ((D.pres B.link).states (PiTensorProduct.tprod k B.label)) :=
  D.splitInner_eval_exterior_eq_states B

/-- Equatorial `S_n` Koszul reindexing on `GeometricSplitMovieData`
(`MultiInputKhovanovBridge`). -/
theorem geometricSplitMovieData_splitPerm_eval {k : Type} [Field k]
    {T : FunctorialGl2Theory k} (D : GeometricSplitMovieData T)
    {n : ℕ} (links : Fin n → FramedLink) (e : Equiv.Perm (Fin n))
    (v : ∀ i : Fin n, T.linkHomology (links i)) (degree : Fin n → ℤ)
    (hv : ∀ i, v i ∈ T.linkGrade (links i) (degree i)) :
    T.cobordismMap (splitPermCobordism links e)
        (D.toLasagnaAlgebra.ev (splitInnerLabelled links v)) =
      ((Lasagna.SignedInputs.sign degree (Equiv.refl (Fin n)) e : ℤ) : k) •
        D.toLasagnaAlgebra.ev
          (splitInnerLabelled (links ∘ e) (fun j => v (e j))) :=
  D.splitPermCobordism_eval_agreement links e v degree hv

/-- On any `GeometricSplitMovieData`, nullary `splitInnerLabelled` evaluates directly to the
reduced vacuum class (`MultiInputKhovanovBridge`). -/
theorem geometricSplitMovieData_nullary_eval {k : Type} [Field k]
    {T : FunctorialGl2Theory k} (D : GeometricSplitMovieData T)
    (links : Fin 0 → FramedLink) (v : ∀ i : Fin 0, T.linkHomology (links i)) :
    D.toBallReadings.eval (splitInnerLabelled links v) =
      (T.emptyLinkEquivVacuum D.functoriality.emptyDiagram).symm T.vacuumClass :=
  D.toGeometricSplitPresentationFamily.eval_splitInnerLabelled_zero
    D.functoriality D.nullary_states links v

/-- On any `GeometricSplitMovieData`, unary `splitInnerLabelled` evaluates directly to the sole
input label (`MultiInputKhovanovBridge`). -/
theorem geometricSplitMovieData_unary_eval {k : Type} [Field k]
    {T : FunctorialGl2Theory k} (D : GeometricSplitMovieData T)
    (links : Fin 1 → FramedLink) (v : ∀ i : Fin 1, T.linkHomology (links i)) :
    D.toBallReadings.eval (splitInnerLabelled links v) = v 0 :=
  D.toGeometricSplitPresentationFamily.eval_splitInnerLabelled_one
    D.functoriality D.unary_states links v

/-- In `GeometricSplitMovieData`, `D.toLasagnaAlgebra.ev` of a nullary ball filling agrees
with `SmallDiskMovieLaws`'s `nullaryEval`, and of a unary ball filling agrees with
`oneInputEval` (`SmallDiskMovies` + `OneInputDiskMovies` + `MultiInputKhovanovBridge`). -/
theorem geometricSplitMovieData_ev_nullary_and_unary {k : Type} [Field k]
    {T : FunctorialGl2Theory k} (D : GeometricSplitMovieData T) :
    (∀ {ℓ : FramedLink} (B : BallFilling T.linkHomology ℓ) (hn : B.n = 0),
      D.toLasagnaAlgebra.ev B =
        KhovanovBallReading.nullaryEval T D.functoriality.emptyDiagram B hn) ∧
    (∀ {ℓ : FramedLink} (B : BallFilling T.linkHomology ℓ) (hn : B.n = 1),
      D.toLasagnaAlgebra.ev B = KhovanovBallReading.oneInputEval T B hn) := by
  constructor
  · intro ℓ B hn
    rw [D.toLasagnaAlgebra_ev B, ← D.toGeometricSplitPresentationFamily.toBallReadings_eval B]
    exact D.toGeometricSplitPresentationFamily.eval_eq_nullaryEval D.functoriality
      D.nullary_states B hn
  · intro ℓ B hn
    rw [D.toLasagnaAlgebra_ev B, ← D.toGeometricSplitPresentationFamily.toBallReadings_eval B]
    exact D.toGeometricSplitPresentationFamily.eval_eq_oneInputEval D.functoriality
      D.unary_states B hn

/-- Every `MultiSplitMovieData` automatically determines a `GeometricSplitPresentationFamily`
whose nullary and unary exteriors are `nullaryExteriorUnnormalized` and `oneInputExterior`
(`ArcMovieFunctoriality` + `MultiInputKhovanovBridge`). -/
def multiSplitToGeometricFamily {k : Type} [Field k] {T : FunctorialGl2Theory.{0, 0, 0} k}
    {emptyDiagram : (T.spherical.diagram FramedLink.empty).diagram.complex = Diagram.vacuum}
    (M : MultiSplitMovieData T emptyDiagram) : GeometricSplitPresentationFamily T where
  pres := M.pres
  exterior := M.exterior
  presents := M.presents

/-- The `SplitPresentationFamily` induced by `multiSplitToGeometricFamily M` matches
`splitInputs B.link` and `M.exterior B` on every ball filling. -/
theorem multiSplitToGeometricFamily_incoming_and_shell {k : Type} [Field k]
    {T : FunctorialGl2Theory.{0, 0, 0} k}
    {emptyDiagram : (T.spherical.diagram FramedLink.empty).diagram.complex = Diagram.vacuum}
    (M : MultiSplitMovieData T emptyDiagram) {ℓ : FramedLink}
    (B : BallFilling (fun _ => Unit) ℓ) :
    (multiSplitToGeometricFamily M).toSplitPresentationFamily.incoming B = splitInputs B.link ∧
    (multiSplitToGeometricFamily M).toSplitPresentationFamily.shell B = M.exterior B :=
  ⟨rfl, rfl⟩

/-- On a `MultiSplitMovieData`, the nullary presentation states send the empty pure tensor to
the reduced vacuum class, and the unary presentation states extract the sole input label
(`SmallDiskMovies` + `ArcMovieFunctoriality` + `MultiInputKhovanovBridge`). -/
theorem multiSplitMovieData_small_states {k : Type} [Field k]
    {T : FunctorialGl2Theory.{0, 0, 0} k}
    {emptyDiagram : (T.spherical.diagram FramedLink.empty).diagram.complex = Diagram.vacuum}
    (M : MultiSplitMovieData T emptyDiagram) :
    (∀ (links : Fin 0 → FramedLink) (x : ∀ i : Fin 0, T.linkHomology (links i)),
      (M.pres links).states (PiTensorProduct.tprod k x) =
        (T.emptyLinkEquivVacuum emptyDiagram).symm T.vacuumClass) ∧
    (∀ (links : Fin 1 → FramedLink) (x : ∀ i : Fin 1, T.linkHomology (links i)),
      (M.pres links).states (PiTensorProduct.tprod k x) = x 0) :=
  ⟨fun links x => eq_of_heq
      (splitLinkPresentationOfMulti_zero_states emptyDiagram M.presMulti rfl links x),
   fun links x => T.unaryPresentation_states_tprod links x⟩

/-- Direct evaluation of `splitInnerLabelled` at `n = 0` and `n = 1` via
`multiSplitToGeometricFamily M` recovers the vacuum class and sole input label. -/
theorem multiSplitToGeometricFamily_eval_small {k : Type} [Field k]
    {T : FunctorialGl2Theory.{0, 0, 0} k}
    {emptyDiagram : (T.spherical.diagram FramedLink.empty).diagram.complex = Diagram.vacuum}
    (M : MultiSplitMovieData T emptyDiagram) (F : SphericalFunctoriality T) :
    (∀ (links : Fin 0 → FramedLink) (v : ∀ i : Fin 0, T.linkHomology (links i)),
      (multiSplitToGeometricFamily M).toBallReadings.eval (splitInnerLabelled links v) =
        (T.emptyLinkEquivVacuum F.emptyDiagram).symm T.vacuumClass) ∧
    (∀ (links : Fin 1 → FramedLink) (v : ∀ i : Fin 1, T.linkHomology (links i)),
      (multiSplitToGeometricFamily M).toBallReadings.eval (splitInnerLabelled links v) = v 0) :=
  ⟨fun links v => (multiSplitToGeometricFamily M).eval_splitInnerLabelled_zero F
      (fun hn l x =>
        splitLinkPresentationOfMulti_zero_states F.emptyDiagram M.presMulti hn l x)
      links v,
   fun links v => (multiSplitToGeometricFamily M).eval_splitInnerLabelled_one F
      (fun hn l x => by
        subst hn
        exact heq_of_eq (T.unaryPresentation_states_tprod l x))
      links v⟩

/-! ### 2.3 `ArcDiskGluingInputs` to `DerivedGluingTheory` and Laurent char-0 specialization -/

/-- Comprehensive operational laws of `arcIn.toDerivedGluingTheory` assembled from
`ArcDiskGluingInputs`, uniting `ArcMovieFunctoriality`, `MultiInputDiskMovies`, and
`SmallDiskMovies` (`eval_emptyBall`, `shell`, `splitInner`, `splitPerm`). -/
theorem arcDiskGluingInputs_derivedGluing_laws {R k : Type} [CommRing R] [Field k]
    [Algebra k R] [Invertible (2 : R)] {P : Pigments R} {hT : Transcendental k P.teeVal}
    (arcIn : ArcDiskGluingInputs P hT) :
    let A := arcIn.toDerivedGluingTheory.lasagna.algebra
    let T := arcIn.toFunctorialGl2Theory
    (A.ev (Filling.emptyBall T.linkHomology) =
      (T.emptyLinkEquivVacuum arcIn.presentationLaws.emptyDiagram).symm T.vacuumClass) ∧
    (∀ {ℓ ℓ' : FramedLink} (c : SphericalCobordism ℓ ℓ'),
      c.eval A = T.cobordismMap c) ∧
    (∀ {ℓ : FramedLink} (B : BallFilling T.linkHomology ℓ)
        (S : SphericalCobordism (splitInputs B.link) ℓ),
      S.presentsBall (splitInner B.link) { B.geometry with label := fun i => some i } →
      T.cobordismMap S (A.ev (splitInnerLabelled B.link B.label)) = A.ev B) ∧
    (∀ {n : ℕ} (links : Fin n → FramedLink) (e : Equiv.Perm (Fin n))
        (v : ∀ i : Fin n, T.linkHomology (links i)) (degree : Fin n → ℤ),
      (∀ i, v i ∈ T.linkGrade (links i) (degree i)) →
      T.cobordismMap (splitPermCobordism links e) (A.ev (splitInnerLabelled links v)) =
        ((Lasagna.SignedInputs.sign degree (Equiv.refl (Fin n)) e : ℤ) : k) •
          A.ev (splitInnerLabelled (links ∘ e) (fun j => v (e j)))) := by
  intro A T
  refine ⟨arcIn.toDerivedGluingTheory_eval_emptyBall,
    fun c => arcIn.toDerivedGluingTheory_shell c, fun B S hS => ?_,
    fun links e v degree hv => ?_⟩
  · rw [← arcIn.toDerivedGluingTheory_shell S]
    exact splitInner_eval_lasagnaAlgebra A B S hS
  · rw [← arcIn.toDerivedGluingTheory_shell (splitPermCobordism links e)]
    exact splitPermCobordism_eval_lasagnaAlgebra A links e v degree hv

/-- Cross-leaf theorem (`ArcMovieFunctoriality` + `MultiInputDiskMovies`): nested operadic
grafting holds identically in the lasagna algebra of `arcIn.toDerivedGluingTheory`. -/
theorem arcDiskGluingInputs_splitGraft_eval {R k : Type} [CommRing R] [Field k]
    [Algebra k R] [Invertible (2 : R)] {P : Pigments R} {hT : Transcendental k P.teeVal}
    (arcIn : ArcDiskGluingInputs P hT) {n m : ℕ} (outer : Fin n → FramedLink) (i : Fin n)
    (inner : Fin m → FramedLink)
    (v_out : ∀ j : Fin n,
      arcIn.toFunctorialGl2Theory.linkHomology (Function.update outer i (splitInputs inner) j))
    (v_in : ∀ j : Fin m, arcIn.toFunctorialGl2Theory.linkHomology (inner j))
    (hv : arcIn.toDerivedGluingTheory.lasagna.algebra.ev (splitInnerLabelled inner v_in) =
      (Function.update_self i (splitInputs inner) outer) ▸ v_out i) :
    let A := arcIn.toDerivedGluingTheory.lasagna.algebra
    let outer' := Function.update outer i (splitInputs inner)
    let F_out := splitInnerLabelled outer' v_out
    let i₀ : Fin F_out.n := (splitOrder outer').symm i
    have hlink : F_out.link i₀ = splitInputs inner := by
      change (splitInner outer').link i₀ = splitInputs inner
      rw [splitInner_link, Equiv.apply_symm_apply]
      exact Function.update_self i (splitInputs inner) outer
    let G_in : BallFilling A.H (F_out.link i₀) :=
      hlink.symm ▸ splitInnerLabelled inner v_in
    A.ev (substBallFilling F_out i₀ G_in
      (ballFilling_cast_isInUnitBall hlink (splitInnerLabelled inner v_in)
        (splitInnerLabelled_isInUnitBall inner v_in))) = A.ev F_out :=
  splitGraft_eval_lasagnaAlgebra arcIn.toDerivedGluingTheory.lasagna.algebra
    outer i inner v_out v_in hv

/-- Cross-leaf theorem (`ArcMovieFunctoriality` + `PositiveBank`): stationary vacuum-bank
normalization of a positive filling yields a sign-one isotopy in
`arcIn.toDerivedGluingTheory.lasagna.algebra` and remains positive and transverse. -/
theorem arcDiskGluingInputs_positive_withVacuumBank_isotopy {R k : Type} [CommRing R] [Field k]
    [Algebra k R] [Invertible (2 : R)] {P : Pigments R} {hT : Transcendental k P.teeVal}
    (arcIn : ArcDiskGluingInputs P hT) {X : ClosedSmooth4} {o : X.Orientation}
    {c : SurfaceData X} {cut : Cut X}
    (G : Filling arcIn.toDerivedGluingTheory.lasagna.algebra.H X o c)
    (hpos : G.IsPositive cut) :
    G.SignedIsotopy arcIn.toDerivedGluingTheory.lasagna.algebra.grade
        (Filling.withVacuumBank hpos) 1 ∧
      (Filling.withVacuumBank hpos).IsPositive cut ∧
      (Filling.withVacuumBank hpos).TransverseAt cut :=
  ⟨Filling.signedIsotopy_withVacuumBank arcIn.toDerivedGluingTheory.lasagna.algebra G hpos,
   Filling.withVacuumBank_isPositive hpos,
   (Filling.withVacuumBank_isPositive hpos).transverseAt⟩

/-- Over any characteristic-zero field `k`, Laurent pigments exist automatically and reduce
`Nonempty (DerivedGluingTheory k)` to `ArcDiskGluingInputs` at `Pigments.laurent i hi`
(`ArcMovieFunctoriality`). -/
theorem charZero_laurent_gluing_reduction (k : Type) [Field k] [CharZero k]
    (h : ∀ (i : AlgebraicClosure k) (hi : i ^ 2 = -1),
      letI := algebraicClosureInvertibleTwo k
      letI := laurentInvertibleTwo k
      Nonempty (ArcDiskGluingInputs (k := k) (Pigments.laurent i hi)
        (Pigments.laurent_transcendental i hi
          (algebraMap k (AlgebraicClosure k)).injective))) :
    (∃ (i : AlgebraicClosure k) (hi : i ^ 2 = -1),
      letI := laurentInvertibleTwo k
      Transcendental k (Pigments.laurent i hi).teeVal) ∧
    Nonempty (DerivedGluingTheory k) :=
  ⟨exists_laurentPigments k, nonempty_derivedGluingTheory_of_laurentArcInputs k h⟩

/-! ### 2.4 Section 2 bundled package -/

/-- Bundled package uniting `MultiInputKhovanovBridge` and `ArcMovieFunctoriality` over
transcendental pigments `P`, carrying `ArcDiskGluingInputs` and a witness ball filling. -/
structure KhovanovArcGluingPackage {R k : Type} [CommRing R] [Field k] [Algebra k R]
    [Invertible (2 : R)] (P : Pigments R) (hT : Transcendental k P.teeVal) where
  /-- Unified arc disk gluing inputs. -/
  arcInputs : ArcDiskGluingInputs P hT
  /-- Boundary link of a witness ball filling. -/
  sampleLink : FramedLink
  /-- Witness ball filling evaluated in the assembled derived gluing theory. -/
  sampleBall : BallFilling arcInputs.toFunctorialGl2Theory.linkHomology sampleLink
  /-- Degree assignment for the witness ball filling labels. -/
  sampleDegrees : Fin sampleBall.n → ℤ
  /-- Homogeneity witness for the witness ball filling labels. -/
  sampleLabels_grade :
    ∀ i, sampleBall.label i ∈
      arcInputs.toFunctorialGl2Theory.linkGrade (sampleBall.link i) (sampleDegrees i)
  /-- Permutation acting on the witness ball filling's split ball. -/
  samplePerm : Equiv.Perm (Fin sampleBall.n)

namespace KhovanovArcGluingPackage

/-- Unified Section 2 certificate: simultaneously certifies empty-ball vacuum evaluation,
`splitInner` exterior evaluation, equatorial `S_n` Koszul reindexing on `toDerivedGluingTheory`,
and equatorial unknot matching. -/
theorem arc_gluing_certificate {R k : Type} [CommRing R] [Field k] [Algebra k R]
    [Invertible (2 : R)] {P : Pigments R} {hT : Transcendental k P.teeVal}
    (Q : KhovanovArcGluingPackage P hT) :
    let arcIn := Q.arcInputs
    let A := arcIn.toDerivedGluingTheory.lasagna.algebra
    let T := arcIn.toFunctorialGl2Theory
    (A.ev (Filling.emptyBall T.linkHomology) =
      (T.emptyLinkEquivVacuum arcIn.presentationLaws.emptyDiagram).symm T.vacuumClass) ∧
    (T.cobordismMap (arcIn.multiSplit.exterior Q.sampleBall.geometry)
        (A.ev (splitInnerLabelled Q.sampleBall.link Q.sampleBall.label)) =
      A.ev Q.sampleBall) ∧
    (T.cobordismMap (splitPermCobordism Q.sampleBall.link Q.samplePerm)
        (A.ev (splitInnerLabelled Q.sampleBall.link Q.sampleBall.label)) =
      ((Lasagna.SignedInputs.sign Q.sampleDegrees (Equiv.refl _) Q.samplePerm : ℤ) : k) •
        A.ev (splitInnerLabelled (Q.sampleBall.link ∘ Q.samplePerm)
          (fun j => Q.sampleBall.label (Q.samplePerm j)))) ∧
    (arcIn.round Matching.oneArc Matching.oneArc = equatorialUnknot) := by
  obtain ⟨hempty, _, hsplit, hperm⟩ := arcDiskGluingInputs_derivedGluing_laws Q.arcInputs
  exact ⟨hempty,
    hsplit Q.sampleBall (Q.arcInputs.multiSplit.exterior Q.sampleBall.geometry)
      (Q.arcInputs.multiSplit.presents Q.sampleBall.geometry),
    hperm Q.sampleBall.link Q.samplePerm Q.sampleBall.label Q.sampleDegrees Q.sampleLabels_grade,
    Q.arcInputs.round_oneArc⟩

end KhovanovArcGluingPackage

end KhovanovArcGluing

/-! ## Section 3: Returning collars, linearized path categories, band slides, and recuts -/

section ReturningCollarAndBandSlides

open ExoticS4.DGCat ExoticS4.DGCat.ReturningCollar ExoticS4.GComplex
  ExoticS4.Gl2 ExoticS4.Gl2.Tangle ExoticS4.Movie ExoticS4.Strict ExoticS4.Strict.Trace
  ExoticS4.SignedSweepReading

/-! ### 3.1 Returning collar natural quasi-isomorphisms and multi-passage stacking -/

/-- `atMark` commutes strictly with postcomposition by any dg functor (`ReturningCollar`). -/
theorem atMark_comp_obj {k : Type} [Field k] {P C B D : DGCat k}
    (J : DGFunctor (P.tensor C) B) (compare : DGFunctor B D) (p : P.Obj) (a : C.Obj) :
    (atMark (J.comp compare) p).obj a = compare.obj ((atMark J p).obj a) := rfl

/-- `atMark` on morphisms applies `J` with `P.id p` beside the morphism and then `compare`. -/
theorem atMark_comp_map {k : Type} [Field k] {P C B D : DGCat k}
    (J : DGFunctor (P.tensor C) B) (compare : DGFunctor B D) (p : P.Obj) (a b : C.Obj)
    (f : (C.Hom a b).V) :
    ((atMark (J.comp compare) p).map a b).f f =
      (compare.map ((atMark J p).obj a) ((atMark J p).obj b)).f
        (((atMark J p).map a b).f f) := rfl

/-- `pathIso` is invariant under endpoint-relative path homotopy (`ReturningCollar`). -/
theorem pathIso_congr {k : Type} [Field k] {P : DGCat k}
    {X : Type} [TopologicalSpace X] {x y : X}
    (paths : FundamentalGroupoid X ⥤ DegreeZero P) {γ δ : Path x y} (h : γ.Homotopic δ) :
    pathIso paths γ = pathIso paths δ :=
  congrArg (fun p => paths.mapIso (asIso (FundamentalGroupoid.fromPath p))) (Quotient.sound h)

/-- `pathIso` of the constant path is the identity isomorphism in `DegreeZero P`. -/
theorem pathIso_refl {k : Type} [Field k] {P : DGCat k}
    {X : Type} [TopologicalSpace X] (paths : FundamentalGroupoid X ⥤ DegreeZero P) (x : X) :
    (pathIso paths (Path.refl x)).hom = 𝟙 (paths.obj ⟨x⟩) := by
  change paths.map (FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk (Path.refl x))) =
    𝟙 (paths.obj ⟨x⟩)
  exact paths.map_id ⟨x⟩

/-- `pathIso` converts path concatenation into isomorphism composition in `DegreeZero P`. -/
theorem pathIso_trans {k : Type} [Field k] {P : DGCat k}
    {X : Type} [TopologicalSpace X] {x y z : X}
    (paths : FundamentalGroupoid X ⥤ DegreeZero P) (γ : Path x y) (δ : Path y z) :
    (pathIso paths (γ.trans δ)).hom =
      (pathIso paths γ).hom ≫ (pathIso paths δ).hom := by
  have hcomp : FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk (γ.trans δ)) =
      FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk γ) ≫
        FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk δ) := rfl
  change paths.map (FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk (γ.trans δ))) = _
  rw [hcomp]
  exact paths.map_comp _ _

/-- `pathIso` of the reversed path is the inverse of `pathIso`. -/
theorem pathIso_symm_hom {k : Type} [Field k] {P : DGCat k}
    {X : Type} [TopologicalSpace X] {x y : X}
    (paths : FundamentalGroupoid X ⥤ DegreeZero P) (γ : Path x y) :
    (pathIso paths γ.symm).hom = (pathIso paths γ).inv := by
  have h : (pathIso paths γ).hom ≫ (pathIso paths γ.symm).hom = 𝟙 (paths.obj ⟨x⟩) := by
    rw [← pathIso_trans]
    have htr : (γ.trans γ.symm).Homotopic (Path.refl x) := Path.Homotopic.trans_symm γ
    rw [pathIso_congr paths htr, pathIso_refl]
  calc (pathIso paths γ.symm).hom
      = 𝟙 _ ≫ (pathIso paths γ.symm).hom := (Category.id_comp _).symm
    _ = ((pathIso paths γ).inv ≫ (pathIso paths γ).hom) ≫ (pathIso paths γ.symm).hom := by
        rw [Iso.inv_hom_id]
    _ = (pathIso paths γ).inv ≫ ((pathIso paths γ).hom ≫ (pathIso paths γ.symm).hom) := by
        rw [Category.assoc]
    _ = (pathIso paths γ).inv := by rw [h, Category.comp_id]

/-- Forward components of `ofMarkedIso` are closed, degree `(0, 0)`, and strictly natural on
arbitrary (not necessarily closed or homogeneous) morphisms of `C` (`ReturningCollar`). -/
theorem ofMarkedIso_laws {k : Type} [Field k] {P C D : DGCat k}
    (J : DGFunctor (P.tensor C) D) {p q : DegreeZero P} (e : p ≅ q)
    (u : ModuleCycle (P.coyoneda q) p) (hu : cycleClass u = e.hom.val) :
    let η := (ofMarkedIso J e u hu).η
    (∀ a, (D.Hom ((atMark J p).obj a) ((atMark J q).obj a)).d (η a) = 0) ∧
    (∀ a, η a ∈ (D.Hom ((atMark J p).obj a) ((atMark J q).obj a)).deg 0 0) ∧
    (∀ a b (f : (C.Hom a b).V),
      D.compL _ _ _ (η b) (((atMark J p).map a b).f f) =
        D.compL _ _ _ (((atMark J q).map a b).f f) (η a)) :=
  ⟨(ofMarkedIso J e u hu).η_closed,
   (ofMarkedIso J e u hu).η_deg,
   (ofMarkedIso J e u hu).natural⟩

/-- Stacking three consecutive collar passages is strictly associative on chain components
(`ReturningCollar`). -/
theorem twoPassages_assoc_component {k : Type} [Field k] {P C B D : DGCat k}
    (compare : DGFunctor B D) (J : DGFunctor (P.tensor C) B)
    {p q r s : DegreeZero P} (e₁ : p ≅ q) (e₂ : q ≅ r) (e₃ : r ≅ s)
    (u : ModuleCycle (P.coyoneda q) p) (v : ModuleCycle (P.coyoneda r) q)
    (w : ModuleCycle (P.coyoneda s) r)
    (hu : cycleClass u = e₁.hom.val) (hv : cycleClass v = e₂.hom.val)
    (hw : cycleClass w = e₃.hom.val) (a : C.Obj) :
    D.compL _ _ _ ((ofMarkedIso (J.comp compare) e₃ w hw).η a)
        ((twoPassages compare J e₁ e₂ u v hu hv).η a) =
      D.compL _ _ _ ((twoPassages compare J e₂ e₃ v w hv hw).η a)
        ((ofMarkedIso (J.comp compare) e₁ u hu).η a) := by
  rw [twoPassages_component, twoPassages_component]
  exact (D.assoc _ _ _ _ _ _ _).symm

/-! ### 3.2 Linearized fundamental groupoid `pathCategory`, `basisCycle`, and `linearRotation` -/

/-- The basis cycle of the identity path is the dg unit of `pathCategory k X`
(`CollarPathCategory`). -/
theorem basisCycle_id {k X : Type} [Field k] [TopologicalSpace X]
    (a : FundamentalGroupoid X) :
    (basisCycle k (𝟙 a)).val = (pathCategory k X).id a := rfl

/-- Left and right path-reversal cancellation directly on `basisCycle` inside `pathCategory k X`
(`CollarPathCategory`). -/
theorem basisCycle_reverse_cancel {k X : Type} [Field k] [TopologicalSpace X]
    {x y : X} (γ : Path x y) :
    let f : FundamentalGroupoid.mk x ⟶ FundamentalGroupoid.mk y :=
      FundamentalGroupoid.fromPath (.mk γ)
    let g : FundamentalGroupoid.mk y ⟶ FundamentalGroupoid.mk x :=
      FundamentalGroupoid.fromPath (.mk γ.symm)
    (pathCategory k X).compL _ _ _ (basisCycle k g).val (basisCycle k f).val =
      (pathCategory k X).id ⟨x⟩ ∧
    (pathCategory k X).compL _ _ _ (basisCycle k f).val (basisCycle k g).val =
      (pathCategory k X).id ⟨y⟩ := by
  intro f g
  have hfg : f ≫ g = 𝟙 _ := Quotient.sound (Path.Homotopic.trans_symm γ)
  have hgf : g ≫ f = 𝟙 _ := Quotient.sound (Path.Homotopic.symm_trans γ)
  exact ⟨by rw [basisCycle_comp, hfg]; rfl, by rw [basisCycle_comp, hgf]; rfl⟩

/-- `basisCycle` of a concatenated path equals the dg composite of the two basis cycles. -/
theorem basisCycle_trans {k X : Type} [Field k] [TopologicalSpace X]
    {x y z : X} (γ : Path x y) (δ : Path y z) :
    (pathCategory k X).compL _ _ _
        (basisCycle k (FundamentalGroupoid.fromPath (.mk δ))).val
        (basisCycle k (FundamentalGroupoid.fromPath (.mk γ))).val =
      (basisCycle k (FundamentalGroupoid.fromPath (.mk (γ.trans δ)))).val :=
  basisCycle_comp (FundamentalGroupoid.fromPath (.mk γ))
    (FundamentalGroupoid.fromPath (.mk δ))

/-- The constant path produces the exact chain identity in the linearized collar model
(`CollarPathCategory`). -/
theorem linearRotation_refl {k X : Type} [Field k] [TopologicalSpace X]
    {B C D : DGCat k} (compare : DGFunctor B D)
    (place : DGFunctor ((pathCategory k X).tensor C) B) (x : X) (a : C.Obj) :
    (linearRotation compare place (Path.refl x)).η a =
      D.id ((place.comp compare).obj (⟨x⟩, a)) := by
  rw [linearRotation_component]
  exact ((inrFunctor (pathCategory k X) C a).comp (place.comp compare)).map_id ⟨x⟩

/-- Concatenating two collar paths equals composing their placed forward cylinders on chains
(`ReturningCollar` + `CollarPathCategory`). -/
theorem linearRotation_trans {k X : Type} [Field k] [TopologicalSpace X]
    {B C D : DGCat k} (compare : DGFunctor B D)
    (place : DGFunctor ((pathCategory k X).tensor C) B)
    {x y z : X} (γ : Path x y) (δ : Path y z) (a : C.Obj) :
    D.compL _ _ _ ((linearRotation compare place δ).η a)
        ((linearRotation compare place γ).η a) =
      (linearRotation compare place (γ.trans δ)).η a := by
  let H := (inrFunctor (pathCategory k X) C a).comp (place.comp compare)
  rw [linearRotation_component, linearRotation_component, linearRotation_component]
  change D.compL _ _ _ ((H.map _ _).f (basisCycle k _).val)
      ((H.map _ _).f (basisCycle k _).val) =
    (H.map _ _).f (basisCycle k _).val
  refine (H.map_comp _ _ _ _ _).symm.trans ?_
  change (H.map _ _).f ((pathCategory k X).compL _ _ _ _ _) = _
  rw [basisCycle_trans]

/-- Reversing first and then traversing forward also gives the exact chain identity in
`linearRotation` (`CollarPathCategory`). -/
theorem linearRotation_reverse_right {k X : Type} [Field k] [TopologicalSpace X]
    {B C D : DGCat k} (compare : DGFunctor B D)
    (place : DGFunctor ((pathCategory k X).tensor C) B)
    {x y : X} (γ : Path x y) (a : C.Obj) :
    D.compL _ _ _ ((linearRotation compare place γ).η a)
        ((linearRotation compare place γ.symm).η a) =
      D.id ((place.comp compare).obj (⟨y⟩, a)) := by
  have h := linearRotation_reverse compare place γ.symm a
  have hsymm : γ.symm.symm.Homotopic γ := by
    simpa only [Path.symm_symm] using Path.Homotopic.refl γ
  rw [linearRotation_congr compare place hsymm a] at h
  exact h

set_option backward.isDefEq.respectTransparency false in
/-- `linearRotation` agrees on chains with `twoPassages` when splitting a concatenated path
`γ.trans δ` (`ReturningCollar` + `CollarPathCategory`). -/
theorem linearRotation_trans_eq_twoPassages {k X : Type} [Field k] [TopologicalSpace X]
    {B C D : DGCat k} (compare : DGFunctor B D)
    (place : DGFunctor ((pathCategory k X).tensor C) B)
    {x y z : X} (γ : Path x y) (δ : Path y z) (a : C.Obj) :
    (linearRotation compare place (γ.trans δ)).η a =
      (twoPassages compare place
        (pathIso (basisReading k X) γ) (pathIso (basisReading k X) δ)
        (basisCycle k (FundamentalGroupoid.fromPath (.mk γ)))
        (basisCycle k (FundamentalGroupoid.fromPath (.mk δ)))
        rfl rfl).η a := by
  rw [twoPassages_component, ← linearRotation_trans compare place γ δ a,
    linearRotation_component, linearRotation_component,
    ofMarkedIso_component, ofMarkedIso_component]
  rfl

/-- Strict naturality of `linearRotation` on arbitrary (not necessarily closed) morphisms of `C`. -/
theorem linearRotation_natural {k X : Type} [Field k] [TopologicalSpace X]
    {B C D : DGCat k} (compare : DGFunctor B D)
    (place : DGFunctor ((pathCategory k X).tensor C) B)
    {x y : X} (γ : Path x y) (a b : C.Obj) (f : (C.Hom a b).V) :
    D.compL _ _ _ ((linearRotation compare place γ).η b)
        (((atMark (place.comp compare) ⟨x⟩).map a b).f f) =
      D.compL _ _ _ (((atMark (place.comp compare) ⟨y⟩).map a b).f f)
        ((linearRotation compare place γ).η a) :=
  (linearRotation compare place γ).natural a b f

/-! ### 3.3 Marked internal bar slots (`BarSlot`) and band-slide primitives -/

/-- The identity `BarSlot` on any graded complex (`BandSlidePrimitive`). -/
def barSlotId {k : Type} [CommRing k] (A : GComplex k) : BarSlot A A where
  insert := LinearMap.id
  primitive := LinearMap.id
  boundary _ := rfl

/-- Postcomposing a `BarSlot` with a closed chain map `φ : GComplex.Hom B B'` preserves the
signed boundary identity (`BandSlidePrimitive`). -/
def barSlotPostcomp {k : Type} [CommRing k] {A B B' : GComplex k}
    (S : BarSlot A B) (φ : GComplex.Hom B B') : BarSlot A B' where
  insert := φ.f ∘ₗ S.insert
  primitive := φ.f ∘ₗ S.primitive
  boundary x := by
    change B'.d (φ.f (S.primitive x)) = φ.f (S.insert (A.d x))
    rw [← φ.comm_apply, S.boundary]

/-- Scaling a `BarSlot` by a ground ring element preserves the signed boundary identity. -/
def barSlotSmul {k : Type} [CommRing k] {A B : GComplex k}
    (c : k) (S : BarSlot A B) : BarSlot A B where
  insert := c • S.insert
  primitive := c • S.primitive
  boundary x := by
    change B.d (c • S.primitive x) = c • S.insert (A.d x)
    rw [map_smul, S.boundary]

/-- Adding two `BarSlot`s with common source and target preserves the signed boundary identity. -/
def barSlotAdd {k : Type} [CommRing k] {A B : GComplex k}
    (S₁ S₂ : BarSlot A B) : BarSlot A B where
  insert := S₁.insert + S₂.insert
  primitive := S₁.primitive + S₂.primitive
  boundary x := by
    change B.d (S₁.primitive x + S₂.primitive x) = S₁.insert (A.d x) + S₂.insert (A.d x)
    rw [map_add, S₁.boundary, S₂.boundary]

/-- `BarSlot.action` specialized to cocycles: the differential term vanishes identically, leaving
a pure bounding chain (`BandSlidePrimitive`). -/
theorem barSlot_action_on_cocycle {k : Type} [CommRing k] {A B V : GComplex k}
    (S : BarSlot A B) (f g H : V.V →ₗ[k] A.V)
    (h : ∀ x, A.d (H x) + H (V.d x) = f x - g x) (x : V.cocycles) :
    B.d (S.primitive (H x.val)) = S.insert (f x.val) - S.insert (g x.val) := by
  have hx := S.action f g H h x.val
  have hd : V.d x.val = 0 := x.property
  simpa only [hd, map_zero, add_zero] using hx

/-- Two-step `BarSlot.telescope`: summing two adjacent signed primitives bounds the difference
between endpoints `pos 2` and `pos 0` (`BandSlidePrimitive`). -/
theorem barSlot_telescope_two {k : Type} [CommRing k] {B A₀ A₁ : GComplex k}
    (S₀ : BarSlot A₀ B) (S₁ : BarSlot A₁ B) (H₀ : A₀.V) (H₁ : A₁.V) (p₀ p₁ p₂ : B.V)
    (h₀ : S₀.insert (A₀.d H₀) = p₁ - p₀) (h₁ : S₁.insert (A₁.d H₁) = p₂ - p₁) :
    B.d (S₀.primitive H₀ + S₁.primitive H₁) = p₂ - p₀ := by
  rw [map_add, S₀.boundary, S₁.boundary, h₀, h₁]
  abel

/-- On any cocycle `x` of `linkComplex a`, `SignedBallMarking.cylinderAction_barSlot` yields an
exact bounding primitive in any marked bar slot `S`, with no residual differential term
(`BandSlidePrimitive`). -/
theorem cylinderAction_barSlot_cocycle {k : Type} [Field k] {T : Gl2DiskTheory k}
    {A : CoherentDiskAlgebra k T} {L : LasagnaTheory k} (M : SignedBallMarking A L)
    {a b : FramedLink} (c : SphericalCobordism a b) {c' : SphericalCobordism a b}
    (iso : c.Isotopic c')
    (m : M.evaluator.signed.spherical.Presentation a b
      (M.evaluator.signed.spherical.quantumDegree c))
    (hm : M.evaluator.signed.spherical.represents m c')
    {B : GComplex k} (S : BarSlot (M.evaluator.signed.linkComplex b) B)
    (x : (M.evaluator.signed.linkComplex a).cocycles) :
    let D := M.evaluator.signed
    let G := D.spherical
    let q := G.quantumDegree c
    let V := Diagram.vacuum (P := D.pigments) (k := k)
    let K := (G.diagram a).diagram.complex
    let N := (G.diagram b).diagram.complex
    let f := (G.film m).rawMap D.signedMovies.eventMap ≫ (G.targetNormalization b q).hom
    ∃ H ∈ (FoamCat.Reduced.homComplex K N).deg (-1) q,
      B.d (S.primitive (FoamCat.Reduced.homCompL V K N H x.val)) =
        S.insert ((M.cylinderAction c).f x.val) -
          S.insert ((FoamCat.Reduced.fillingAction V q f).f x.val) := by
  obtain ⟨H, hH, heq⟩ := M.cylinderAction_barSlot c iso m hm S
  have hspec := heq x.val
  have hx : (M.evaluator.signed.linkComplex a).d x.val = 0 := x.property
  simp only [hx, map_zero, add_zero] at hspec
  exact ⟨H, hH, hspec⟩

/-- `cylinderAction_barSlot_cocycle` composed with `BarSlot.cap` places the bounding primitive
directly in an internal bar layer `layerW M_r W` (`BandSlidePrimitive`). -/
theorem cylinderAction_barSlot_cap {k : Type} [Field k] {T : Gl2DiskTheory k}
    {A : CoherentDiskAlgebra k T} {L : LasagnaTheory k} (M : SignedBallMarking A L)
    {a b : FramedLink} (c : SphericalCobordism a b) {c' : SphericalCobordism a b}
    (iso : c.Isotopic c')
    (m : M.evaluator.signed.spherical.Presentation a b
      (M.evaluator.signed.spherical.quantumDegree c))
    (hm : M.evaluator.signed.spherical.represents m c')
    {C : DGCat k} {W : C.Obj → GComplex k} {obj : C.Obj}
    (S : BarSlot (M.evaluator.signed.linkComplex b) (W obj))
    (M_r : C.RightModule) (m_cyc : (M_r.obj obj).cocycles)
    (x : (M.evaluator.signed.linkComplex a).cocycles) :
    let D := M.evaluator.signed
    let G := D.spherical
    let q := G.quantumDegree c
    let V := Diagram.vacuum (P := D.pigments) (k := k)
    let K := (G.diagram a).diagram.complex
    let N := (G.diagram b).diagram.complex
    let f := (G.film m).rawMap D.signedMovies.eventMap ≫ (G.targetNormalization b q).hom
    ∃ H ∈ (FoamCat.Reduced.homComplex K N).deg (-1) q,
      (layerW M_r W).d ((S.cap M_r m_cyc).primitive (FoamCat.Reduced.homCompL V K N H x.val)) =
        (S.cap M_r m_cyc).insert ((M.cylinderAction c).f x.val) -
          (S.cap M_r m_cyc).insert ((FoamCat.Reduced.fillingAction V q f).f x.val) :=
  cylinderAction_barSlot_cocycle M c iso m hm (S.cap M_r m_cyc) x

/-- Postcomposing `RadialClosure.footSlide_barSlot` with any chain map `φ : GComplex.Hom Y Z`
yields the transported foot-slide primitive in `Z` (`BandSlidePrimitive`). -/
theorem footSlide_barSlot_postcomp {R k B : Type} [CommRing R] [CommRing k] [Algebra k R]
    [Invertible (2 : R)] {P : Pigments R} {L N : Cx (FoamCat P k (B ⊕ Unit))}
    (e : Cx.HEquiv L N) {Y Z : GComplex k}
    (S : BarSlot
      (Cx.homComplex₀ (k := k)
        ((Cx.map (Annular.RadialClosure.subdivideFoot (P := P) (k := k) (B := B) true ⋙
          Annular.RadialClosure.close)).obj L)
        ((Cx.map (Annular.RadialClosure.subdivideFoot (P := P) (k := k) (B := B) false ⋙
          Annular.RadialClosure.close)).obj L)) Y)
    (φ : GComplex.Hom Y Z) :
    let F₀ := Annular.RadialClosure.subdivideFoot (P := P) (k := k) (B := B) true ⋙
      Annular.RadialClosure.close
    let F₁ := Annular.RadialClosure.subdivideFoot (P := P) (k := k) (B := B) false ⋙
      Annular.RadialClosure.close
    let slide := Cx.mapNatTrans (Annular.RadialClosure.closedSlideNat (P := P) (k := k) (B := B))
    let via := ((Cx.map F₀).map e.hom ≫ slide.app N) ≫ (Cx.map F₁).map e.inv
    ∃ H ∈ Cx.homPart (k := k) ((Cx.map F₀).obj L) ((Cx.map F₁).obj L) (-1),
      Z.d (φ.f (S.primitive H)) = φ.f (S.insert via.f) - φ.f (S.insert (slide.app L).f) :=
  Annular.RadialClosure.footSlide_barSlot e (barSlotPostcomp S φ)

/-! ### 3.4 Simultaneous cyclic recut and isotopic filling boundary (`BandSlideFilling`) -/

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- Simultaneous cyclic recut and isotopic disk-filling invariance in cohomology: the two
placed sweep-plus-disk cocycles define the exact same class in `E.H` (`BandSlideFilling`). -/
theorem recut_filling_cls_eq {k : Type} [Field k] {T : Gl2DiskTheory k}
    {A : CoherentDiskAlgebra k T} {L : LasagnaTheory k} (M : SignedBallMarking A L)
    {i o : FramedLink} (c : SphericalCobordism i o) {c' : SphericalCobordism i o}
    (iso : c.Isotopic c')
    (m : M.evaluator.signed.spherical.Presentation i o
      (M.evaluator.signed.spherical.quantumDegree c))
    (hm : M.evaluator.signed.spherical.represents m c')
    {C : DGCat k} (P : Bimodule C C) {a b : C.Obj} (f : Segment (C.Hom b a))
    (g : Segment (P.obj a b)) (n : ℤ) {E : GComplex k}
    (place : GComplex.Hom ((complex P).tensor (M.evaluator.signed.linkComplex o)) E)
    (x : (M.evaluator.signed.linkComplex i).cocycles) :
    let D := M.evaluator.signed
    let G := D.spherical
    let q := G.quantumDegree c
    let V := Diagram.vacuum (P := D.pigments) (k := k)
    let film := (G.film m).rawMap D.signedMovies.eventMap ≫ (G.targetNormalization o q).hom
    let y : (D.linkComplex o).V := (M.cylinderAction c).f x.val
    let y' : (D.linkComplex o).V := (FoamCat.Reduced.fillingAction V q film).f x.val
    have h1 : E.d (place.f ((closeSegments P f g true n).val ⊗ₜ[k] y)) = 0 := by
      have hy : (D.linkComplex o).d y = 0 := (M.cylinderAction c).map_closed x.property
      rw [← place.comm_apply, GComplex.tensor_d_tmul,
        show (complex P).d (closeSegments P f g true n).val = 0 from
          (closeSegments P f g true n).property,
        hy, TensorProduct.zero_tmul, TensorProduct.tmul_zero, add_zero, map_zero]
    have h2 : E.d (place.f ((closeSegments P f g false n).val ⊗ₜ[k] y')) = 0 := by
      have hy' : (D.linkComplex o).d y' = 0 :=
        (FoamCat.Reduced.fillingAction V q film).map_closed x.property
      rw [← place.comm_apply, GComplex.tensor_d_tmul,
        show (complex P).d (closeSegments P f g false n).val = 0 from
          (closeSegments P f g false n).property,
        hy', TensorProduct.zero_tmul, TensorProduct.tmul_zero, add_zero, map_zero]
    E.cls (place.f ((closeSegments P f g true n).val ⊗ₜ[k] y)) h1 =
      E.cls (place.f ((closeSegments P f g false n).val ⊗ₜ[k] y')) h2 := by
  intro D G q V film y y' h1 h2
  obtain ⟨H, _, hbd⟩ := M.recut_filling_boundary c iso m hm P f g n place x
  exact E.cls_eq_of_sub_eq_d h1 h2 _ hbd

/-- Postcomposing `recut_filling_boundary` with any closed chain map `φ : GComplex.Hom E E'`
produces the simultaneous recut-and-filling primitive directly in `E'` (`BandSlideFilling`). -/
theorem recut_filling_boundary_postcomp {k : Type} [Field k] {T : Gl2DiskTheory k}
    {A : CoherentDiskAlgebra k T} {L : LasagnaTheory k} (M : SignedBallMarking A L)
    {i o : FramedLink} (c : SphericalCobordism i o) {c' : SphericalCobordism i o}
    (iso : c.Isotopic c')
    (m : M.evaluator.signed.spherical.Presentation i o
      (M.evaluator.signed.spherical.quantumDegree c))
    (hm : M.evaluator.signed.spherical.represents m c')
    {C : DGCat k} (P : Bimodule C C) {a b : C.Obj} (f : Segment (C.Hom b a))
    (g : Segment (P.obj a b)) (n : ℤ) {E E' : GComplex k}
    (place : GComplex.Hom ((complex P).tensor (M.evaluator.signed.linkComplex o)) E)
    (φ : GComplex.Hom E E')
    (x : (M.evaluator.signed.linkComplex i).cocycles) :
    let D := M.evaluator.signed
    let G := D.spherical
    let q := G.quantumDegree c
    let V := Diagram.vacuum (P := D.pigments) (k := k)
    let K := (G.diagram i).diagram.complex
    let N := (G.diagram o).diagram.complex
    let film := (G.film m).rawMap D.signedMovies.eventMap ≫ (G.targetNormalization o q).hom
    let y : (D.linkComplex o).V := (M.cylinderAction c).f x.val
    let y' : (D.linkComplex o).V := (FoamCat.Reduced.fillingAction V q film).f x.val
    ∃ H ∈ (FoamCat.Reduced.homComplex K N).deg (-1) q,
      E'.d (φ.f (place.f (recutChain P f g n ⊗ₜ[k] y +
        (closeSegments P f g false n).val ⊗ₜ[k] FoamCat.Reduced.homCompL V K N H x.val))) =
        φ.f (place.f ((closeSegments P f g true n).val ⊗ₜ[k] y)) -
          φ.f (place.f ((closeSegments P f g false n).val ⊗ₜ[k] y')) :=
  M.recut_filling_boundary c iso m hm P f g n (φ.comp place) x

/-! ### 3.5 Section 3 bundled package -/

/-- Bundled package uniting `ReturningCollar`, `CollarPathCategory`, `BandSlidePrimitive`, and
`BandSlideFilling`. -/
structure ReturningCollarBandSlidePackage (k : Type) [Field k] where
  /-- Parameter space of the framed collar. -/
  paramSpace : Type
  /-- Topology on `paramSpace`. -/
  paramTop : TopologicalSpace paramSpace
  /-- Ambient cut dg category placed beside the collar. -/
  cutCat : DGCat k
  /-- Intermediate dg category receiving the joint placement. -/
  midCat : DGCat k
  /-- Target dg category receiving the cut comparison. -/
  targetCat : DGCat k
  /-- Joint dg placement of the linearized collar path category and `cutCat`. -/
  place :
    letI := paramTop
    DGFunctor ((pathCategory k paramSpace).tensor cutCat) midCat
  /-- Cut comparison dg functor. -/
  compare : DGFunctor midCat targetCat
  /-- Source collar parameter. -/
  x₀ : paramSpace
  /-- Midpoint collar parameter. -/
  x₁ : paramSpace
  /-- Target collar parameter. -/
  x₂ : paramSpace
  /-- First collar path from `x₀` to `x₁`. -/
  γ₁ : letI := paramTop; Path x₀ x₁
  /-- Second collar path from `x₁` to `x₂`. -/
  γ₂ : letI := paramTop; Path x₁ x₂
  /-- Witness object of `cutCat`. -/
  cutObj : cutCat.Obj
  /-- Underlying `gl₂` disk theory for the signed ball marking. -/
  gl2 : Gl2DiskTheory k
  /-- Coherent disk algebra. -/
  disks : CoherentDiskAlgebra k gl2
  /-- Lasagna theory. -/
  lasagna : LasagnaTheory k
  /-- Signed ball marking for band-slide and recut-filling comparisons. -/
  marking : SignedBallMarking disks lasagna
  /-- Source framed link of the appended spherical cobordism. -/
  inLink : FramedLink
  /-- Target framed link of the appended spherical cobordism. -/
  outLink : FramedLink
  /-- First appended spherical cobordism. -/
  cob : SphericalCobordism inLink outLink
  /-- Isotopic spherical cobordism represented by `pres`. -/
  cob' : SphericalCobordism inLink outLink
  /-- Ambient spherical isotopy between `cob` and `cob'`. -/
  cob_iso : cob.Isotopic cob'
  /-- Presentation realizing `cob'`. -/
  pres :
    marking.evaluator.signed.spherical.Presentation inLink outLink
      (marking.evaluator.signed.spherical.quantumDegree cob)
  /-- Witness that `pres` represents `cob'`. -/
  pres_rep : marking.evaluator.signed.spherical.represents pres cob'
  /-- Underlying dg category for the cyclic sweep bimodule. -/
  sweepCat : DGCat k
  /-- Endobimodule of the regularized sweep. -/
  sweepBimod : Bimodule sweepCat sweepCat
  /-- Source object of the sweep segment. -/
  sweepSrc : sweepCat.Obj
  /-- Target object of the sweep segment. -/
  sweepDst : sweepCat.Obj
  /-- Regularized arrow segment in `sweepCat`. -/
  segArrow : Segment (sweepCat.Hom sweepDst sweepSrc)
  /-- Regularized bimodule segment in `sweepBimod`. -/
  segBimod : Segment (sweepBimod.obj sweepSrc sweepDst)
  /-- Laurent order at which the cyclic recut is evaluated. -/
  laurentOrder : ℤ
  /-- Exterior placement target complex. -/
  extTarget : GComplex k
  /-- Exterior placement chain map. -/
  extPlace :
    GComplex.Hom ((complex sweepBimod).tensor (marking.evaluator.signed.linkComplex outLink))
      extTarget
  /-- Marked internal bar slot on `linkComplex outLink`. -/
  barSlot : BarSlot (marking.evaluator.signed.linkComplex outLink) extTarget
  /-- Input cocycle in `linkComplex inLink`. -/
  inputCocycle : (marking.evaluator.signed.linkComplex inLink).cocycles

namespace ReturningCollarBandSlidePackage

/-- Unified Section 3 certificate: simultaneously certifies chain-level `linearRotation`
composition, two-sided path-reversal cancellation, `twoPassages` agreement, `BarSlot`
cylinder-action primitive on cocycles, and simultaneous cyclic recut + isotopic filling
boundary (`ReturningCollar`, `CollarPathCategory`, `BandSlidePrimitive`, `BandSlideFilling`). -/
theorem collar_bandSlide_certificate {k : Type} [Field k]
    (P : ReturningCollarBandSlidePackage k) :
    letI := P.paramTop
    (P.targetCat.compL _ _ _ ((linearRotation P.compare P.place P.γ₂).η P.cutObj)
        ((linearRotation P.compare P.place P.γ₁).η P.cutObj) =
      (linearRotation P.compare P.place (P.γ₁.trans P.γ₂)).η P.cutObj) ∧
    (P.targetCat.compL _ _ _ ((linearRotation P.compare P.place P.γ₁.symm).η P.cutObj)
        ((linearRotation P.compare P.place P.γ₁).η P.cutObj) =
      P.targetCat.id ((P.place.comp P.compare).obj (⟨P.x₀⟩, P.cutObj))) ∧
    ((linearRotation P.compare P.place (P.γ₁.trans P.γ₂)).η P.cutObj =
      (twoPassages P.compare P.place
        (pathIso (basisReading k P.paramSpace) P.γ₁)
        (pathIso (basisReading k P.paramSpace) P.γ₂)
        (basisCycle k (FundamentalGroupoid.fromPath (.mk P.γ₁)))
        (basisCycle k (FundamentalGroupoid.fromPath (.mk P.γ₂)))
        rfl rfl).η P.cutObj) ∧
    (let D := P.marking.evaluator.signed
     let G := D.spherical
     let q := G.quantumDegree P.cob
     let V := Diagram.vacuum (P := D.pigments) (k := k)
     let K := (G.diagram P.inLink).diagram.complex
     let N := (G.diagram P.outLink).diagram.complex
     let film := (G.film P.pres).rawMap D.signedMovies.eventMap ≫
       (G.targetNormalization P.outLink q).hom
     ∃ H ∈ (FoamCat.Reduced.homComplex K N).deg (-1) q,
       P.extTarget.d (P.barSlot.primitive (FoamCat.Reduced.homCompL V K N H P.inputCocycle.val)) =
         P.barSlot.insert ((P.marking.cylinderAction P.cob).f P.inputCocycle.val) -
           P.barSlot.insert ((FoamCat.Reduced.fillingAction V q film).f P.inputCocycle.val)) ∧
    (let D := P.marking.evaluator.signed
     let G := D.spherical
     let q := G.quantumDegree P.cob
     let V := Diagram.vacuum (P := D.pigments) (k := k)
     let K := (G.diagram P.inLink).diagram.complex
     let N := (G.diagram P.outLink).diagram.complex
     let film := (G.film P.pres).rawMap D.signedMovies.eventMap ≫
       (G.targetNormalization P.outLink q).hom
     let y : (D.linkComplex P.outLink).V := (P.marking.cylinderAction P.cob).f P.inputCocycle.val
     let y' : (D.linkComplex P.outLink).V :=
       (FoamCat.Reduced.fillingAction V q film).f P.inputCocycle.val
     ∃ H ∈ (FoamCat.Reduced.homComplex K N).deg (-1) q,
       P.extTarget.d (P.extPlace.f
         (recutChain P.sweepBimod P.segArrow P.segBimod P.laurentOrder ⊗ₜ[k] y +
           (closeSegments P.sweepBimod P.segArrow P.segBimod false P.laurentOrder).val ⊗ₜ[k]
             FoamCat.Reduced.homCompL V K N H P.inputCocycle.val)) =
         P.extPlace.f
           ((closeSegments P.sweepBimod P.segArrow P.segBimod true P.laurentOrder).val ⊗ₜ[k] y) -
         P.extPlace.f
           ((closeSegments P.sweepBimod P.segArrow P.segBimod false P.laurentOrder).val ⊗ₜ[k]
             y')) := by
  let _ := P.paramTop
  exact ⟨linearRotation_trans P.compare P.place P.γ₁ P.γ₂ P.cutObj,
    linearRotation_reverse P.compare P.place P.γ₁ P.cutObj,
    linearRotation_trans_eq_twoPassages P.compare P.place P.γ₁ P.γ₂ P.cutObj,
    cylinderAction_barSlot_cocycle P.marking P.cob P.cob_iso P.pres P.pres_rep P.barSlot
      P.inputCocycle,
    P.marking.recut_filling_boundary P.cob P.cob_iso P.pres P.pres_rep P.sweepBimod
      P.segArrow P.segBimod P.laurentOrder P.extPlace P.inputCocycle⟩

end ReturningCollarBandSlidePackage

end ReturningCollarAndBandSlides

/-! ## Section 4: Derived cut base-change, width pairings, independent pages, slides, vacuum -/

section CutBaseChangePageSlideVacuum

open ExoticS4.DGCat ExoticS4.DGCat.CutBaseChange ExoticS4.GComplex
  ExoticS4.Strict ExoticS4.Strict.Bimodule ExoticS4.MarkedExcision
  ExoticS4.MarkedExcision.PageReading ExoticS4.MarkedBanks ExoticS4.Filling

/-! ### 4.1 Derived cut base-change, algebra-hom functoriality, and two-bar associativity -/

/-- `CutBaseChange.ofAlgHom` preserves the identity algebra endomorphism strictly
(`CutBaseChange`). -/
theorem ofAlgHom_id {k A : Type} [Field k] [Ring A] [Algebra k A] (x : A) :
    ((ofAlgHom (k := k) (AlgHom.id k A)).map () ()).f x = x := rfl

/-- `CutBaseChange.ofAlgHom` respects composition of `k`-algebra homomorphisms strictly. -/
theorem ofAlgHom_comp {k A A' A'' : Type} [Field k] [Ring A] [Ring A'] [Ring A'']
    [Algebra k A] [Algebra k A'] [Algebra k A'']
    (σ : A →ₐ[k] A') (τ : A' →ₐ[k] A'') (x : A) :
    ((ofAlgHom (k := k) (τ.comp σ)).map () ()).f x =
      (((ofAlgHom (k := k) σ).comp (ofAlgHom (k := k) τ)).map () ()).f x := rfl

/-- Full derived base-change summary: quasi-isomorphism on every new coefficient object,
commutative square in the derived category, and length-zero bar-pair preservation
(`CutBaseChange`). -/
theorem cutBaseChange_extend_summary {k : Type} [Field k] {R S C D : DGCat k}
    (compare : DGFunctor C D) (coeff : DGFunctor R C) (b : C.Obj) (σ : DGFunctor R S)
    (ff : compare.IsQuasiFullyFaithful) :
    S.rightModuleQuasiIso (extend compare coeff b σ) ∧
    (σ.derivedInduceRight.map (R.rightModuleQuasiIso.Q.map (homMap compare coeff b)) ≫
        σ.derivedInduceRightFac.hom.app _ =
      σ.derivedInduceRightFac.hom.app _ ≫
        S.rightModuleQuasiIso.Q.map (extend compare coeff b σ)) ∧
    (∀ (s : S.Obj) (r : R.Obj) (f : (C.Hom (coeff.obj r) b).V) (w : (S.Hom s (σ.obj r)).V),
      let X := ((Bimodule.diagonal S).restrictTarget σ).left s
      ((extend compare coeff b σ).app s).f
          ((barPair (coeff.restrictRight (C.coyoneda b)) X r).f (f ⊗ₜ[k] w)) =
        (barPair _ X r).f (((compare.map (coeff.obj r) b).f f) ⊗ₜ[k] w)) :=
  ⟨extend_quasiIso compare coeff b σ ff,
   derived_square compare coeff b σ,
   fun s r f w => extend_pair compare coeff b σ s r f w⟩

/-- At every new coefficient object `s`, the base-changed right-module comparison induces an
explicit `k`-linear equivalence on cohomology (`CutBaseChange`). -/
def extendH {k : Type} [Field k] {R S C D : DGCat k}
    (compare : DGFunctor C D) (coeff : DGFunctor R C) (b : C.Obj) (σ : DGFunctor R S)
    (ff : compare.IsQuasiFullyFaithful) (s : S.Obj) :
    ((σ.induceRight (coeff.restrictRight (C.coyoneda b))).obj s).H ≃ₗ[k]
      ((σ.induceRight (coeff.restrictRight
        (compare.restrictRight (D.coyoneda (compare.obj b))))).obj s).H :=
  LinearEquiv.ofBijective ((extend compare coeff b σ).app s).mapH
    (extend_quasiIso compare coeff b σ ff s)

/-- Two-bar derived bank reading yields an explicit `k`-linear cohomology isomorphism whenever
`compare` is quasi-fully faithful and `bank` is an objectwise quasi-isomorphism
(`CutBaseChange`). -/
def readChangedBankH {k : Type} [Field k] {R B C D : DGCat k}
    (compare : DGFunctor C D) (coeff : DGFunctor R C) (b : C.Obj)
    (P : Bimodule R B) (M : B.RightModule)
    (bank : P.tensorRight M ⟶ coeff.restrictRight (C.coyoneda b))
    (X : R.LeftModule) (ff : compare.IsQuasiFullyFaithful) (hb : R.rightModuleQuasiIso bank) :
    (barTensor M (P.tensorLeft X)).H ≃ₗ[k]
      (barTensor (coeff.restrictRight (compare.restrictRight
        (D.coyoneda (compare.obj b)))) X).H :=
  LinearEquiv.ofBijective (readChangedBank compare coeff b P M bank X).mapH
    (readChangedBank_quasiIso compare coeff b P M bank X ff hb)

/-- Any two chain maps out of the two-bar complex that both read every coefficient word via
`compare ∘ bank` are strictly equal (`CutBaseChange.eq_readChangedBank`). -/
theorem readChangedBank_unique_pair {k : Type} [Field k] {R B C D : DGCat k}
    (compare : DGFunctor C D) (coeff : DGFunctor R C) (b : C.Obj)
    (P : Bimodule R B) (M : B.RightModule)
    (bank : P.tensorRight M ⟶ coeff.restrictRight (C.coyoneda b))
    (X : R.LeftModule)
    (g₁ g₂ : GComplex.Hom (barTensor M (P.tensorLeft X))
      (barTensor (coeff.restrictRight
        (compare.restrictRight (D.coyoneda (compare.obj b)))) X))
    (h₁ : ∀ n r (m : (barTensor M (P.left r)).V) (t : (barT X n r).V),
      g₁.f ((Bimodule.barAssocInv X.asBimodule P M.asBimodule () ()).f
        (Bimodule.tensorWord X.asBimodule (P.tensor M.asBimodule) () () n r m t)) =
      barLayerIncl _ X n (layerGen _ (barT X n) r
        ((compare.map (coeff.obj r) b).f ((bank.app r).f m)) t))
    (h₂ : ∀ n r (m : (barTensor M (P.left r)).V) (t : (barT X n r).V),
      g₂.f ((Bimodule.barAssocInv X.asBimodule P M.asBimodule () ()).f
        (Bimodule.tensorWord X.asBimodule (P.tensor M.asBimodule) () () n r m t)) =
      barLayerIncl _ X n (layerGen _ (barT X n) r
        ((compare.map (coeff.obj r) b).f ((bank.app r).f m)) t)) :
    g₁ = g₂ :=
  (eq_readChangedBank compare coeff b P M bank X g₁ h₁).trans
    (eq_readChangedBank compare coeff b P M bank X g₂ h₂).symm

/-- For a `MarkedExcision`, derived base change along `σ` is a quasi-isomorphism on every
target scalar object and preserves length-`n` marked-band insertions (`CutBaseChange`). -/
theorem markedExcision_baseChange_summary {k : Type} [Field k] {X : ClosedSmooth4}
    {cut : Cut X} {o : X.Orientation} {T : ThomModel} {S : cut.Seam}
    {F : FaceTheory k o cut T} {C : S.ProductCollar}
    (E : MarkedExcision F C) {A A' : DGCat k}
    (coeff : DGFunctor A (E.bands.relTensor E.negative E.positive)) (σ : DGFunctor A A')
    (y : (E.bands.relTensor E.negative E.positive).Obj) :
    A'.rightModuleQuasiIso (extend E.compare coeff y σ) ∧
    (∀ (r : A.Obj) (band : C.BandTangle (E.profile (coeff.obj r).1) (E.profile y.1))
        (n : ℕ) (s : A'.Obj)
        (pair : (((E.negative.homModule (coeff.obj r).2.1 y.2.1).obj (E.bandObj _ _ band)).tensor
          ((E.positive.homModule (coeff.obj r).2.2 y.2.2).obj (E.bandObj _ _ band))).V)
        (tail : (barT (((Bimodule.diagonal A').restrictTarget σ).left s) n r).V),
      let L := ((Bimodule.diagonal A').restrictTarget σ).left s
      let i := E.bands.relTensorInsert E.negative E.positive (coeff.obj r) y (E.bandObj _ _ band)
      ((extend E.compare coeff y σ).app s).f
          (barLayerIncl _ L n (layerGen _ (barT L n) r (i.f pair) tail)) =
        barLayerIncl _ L n (layerGen _ (barT L n) r
          ((E.insert (x := coeff.obj r) (y := y) band).f pair) tail)) :=
  ⟨extend_quasiIso E.compare coeff y σ E.compare_ff,
   fun r band n s pair tail => E.baseChange_insert coeff σ r y band n s pair tail⟩

/-! ### 4.2 Two-sided cut width pairings (`CutWidthPairing`) -/

/-- Outgoing left-module base change induces an explicit cohomology equivalence at every new
coefficient object (`CutWidthPairing`). -/
def extendLeftH {k : Type} [Field k] {C D R A : DGCat k}
    (compare : DGFunctor C D) (coeff : DGFunctor R C) (a : C.Obj) (σ : DGFunctor R A)
    (ff : compare.IsQuasiFullyFaithful) (d : A.Obj) :
    ((σ.induceLeft (coeff.restrictLeft (C.yoneda a))).obj d).H ≃ₗ[k]
      ((σ.induceLeft (coeff.restrictLeft
        (compare.restrictLeft (D.yoneda (compare.obj a))))).obj d).H :=
  LinearEquiv.ofBijective ((extendLeft compare coeff a σ).app d).mapH
    (extendLeft_quasiIso compare coeff a σ ff d)

/-- Objectwise quasi-isomorphisms on both caps induce an explicit `k`-linear cohomology
isomorphism on `barTensor M (W.tensorLeft X)` (`CutWidthPairing`). -/
def mapCapsH {k : Type} [Field k] {A B : DGCat k} (W : Bimodule A B)
    {M N : B.RightModule} {X Y : A.LeftModule} (m : M.Hom N) (l : X.Hom Y)
    (hm : ∀ b, (m.app b).QuasiIso) (hl : ∀ a, (l.app a).QuasiIso) :
    (barTensor M (W.tensorLeft X)).H ≃ₗ[k] (barTensor N (W.tensorLeft Y)).H :=
  LinearEquiv.ofBijective (W.mapCaps m l).mapH (W.mapCaps_quasiIso m l hm hl)

/-- `Bimodule.mapCaps` on cohomology factors strictly as left-cap map after right-cap map. -/
theorem mapCaps_mapH_eq_comp {k : Type} [Field k] {A B : DGCat k} (W : Bimodule A B)
    {M N : B.RightModule} {X Y : A.LeftModule} (m : M.Hom N) (l : X.Hom Y)
    (ξ : (barTensor M (W.tensorLeft X)).H) :
    (W.mapCaps m l).mapH ξ =
      (barMap N (W.mapTensorLeft l)).mapH ((barMapRight m (W.tensorLeft X)).mapH ξ) :=
  GComplex.Hom.mapH_comp (barMap N (W.mapTensorLeft l)) (barMapRight m (W.tensorLeft X)) ξ

/-- On two independently collared faces with finite cut reductions, the derived width-cofiber
cap comparison is an explicit `k`-linear cohomology isomorphism (`CutWidthPairing`). -/
def widthCofiberCapsH {k : Type} [Field k] {X : ClosedSmooth4} {o : X.Orientation}
    {T : ThomModel} {cutP cutN : Cut X} {seamP : cutP.Seam} {seamN : cutN.Seam}
    {collarP : seamP.ProductCollar} {collarN : seamN.ProductCollar}
    {P : MarkedBanks k T collarP} {N : MarkedBanks k T collarN}
    {FP : FaceTheory k o cutP T} {FN : FaceTheory k o cutN T}
    (pos : P.Reading FP) (neg : N.Reading FN)
    {Rpos Rneg A Old : DGCat k}
    (redP : ∀ x y, pos.Reduction x y) (redN : ∀ x y, neg.Reduction x y)
    (cP : DGFunctor Rpos (P.bands.relTensor P.negative P.positive))
    (cN : DGFunctor Rneg (N.bands.relTensor N.negative N.positive))
    (b : (P.bands.relTensor P.negative P.positive).Obj)
    (a : (N.bands.relTensor N.negative N.positive).Obj)
    (σP : DGFunctor Rpos A) (σN : DGFunctor Rneg A) (J : DGFunctor Old A) :
    (barTensor
        (σP.induceRight (cP.restrictRight
          ((P.bands.relTensor P.negative P.positive).coyoneda b)))
        ((J.widthCofiber (Bimodule.diagonal A)).tensorLeft
          (σN.induceLeft (cN.restrictLeft
            ((N.bands.relTensor N.negative N.positive).yoneda a))))).H ≃ₗ[k]
      (barTensor
        (σP.induceRight (cP.restrictRight (pos.functor.restrictRight
          (FP.C.coyoneda (pos.functor.obj b)))))
        ((J.widthCofiber (Bimodule.diagonal A)).tensorLeft
          (σN.induceLeft (cN.restrictLeft (neg.functor.restrictLeft
            (FN.C.yoneda (neg.functor.obj a))))))).H :=
  LinearEquiv.ofBijective
    ((J.widthCofiber (Bimodule.diagonal A)).mapCaps
      (extend pos.functor cP b σP) (extendLeft neg.functor cN a σN)).mapH
    (pos.widthCofiber_caps neg redP redN cP cN b a σP σN J)

/-! ### 4.3 Independent page readings and `compareH` groupoid calculus (`IndependentPageHom`) -/

/-- Comparing a page reading to itself is the identity equivalence (`IndependentPageHom`). -/
theorem compareH_self {k : Type} [Field k] {X : ClosedSmooth4} {cut : Cut X}
    {o : X.Orientation} {T : ThomModel} {F : FaceTheory k o cut T}
    {S : cut.Seam} {C : S.ProductCollar} {E : MarkedExcision F C}
    {s t : F.Link} (a : PageReading E s) (b : PageReading E t) (f : (a.hom b).H) :
    a.compareH b a b f = f := by
  simp only [PageReading.compareH, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]

/-- The inverse of `compareH` from `(a, b)` to `(a', b')` is `compareH` in the opposite
direction (`IndependentPageHom`). -/
theorem compareH_symm_apply {k : Type} [Field k] {X : ClosedSmooth4} {cut : Cut X}
    {o : X.Orientation} {T : ThomModel} {F : FaceTheory k o cut T}
    {S : cut.Seam} {C : S.ProductCollar} {E : MarkedExcision F C}
    {S' : cut.Seam} {C' : S'.ProductCollar} {E' : MarkedExcision F C'}
    {s t : F.Link} (a : PageReading E s) (b : PageReading E t)
    (a' : PageReading E' s) (b' : PageReading E' t) (f' : (a'.hom b').H) :
    (a.compareH b a' b').symm f' = a'.compareH b' a b f' := rfl

/-- Round-trip cancellation for `compareH` across two independent cuts. -/
theorem compareH_roundTrip {k : Type} [Field k] {X : ClosedSmooth4} {cut : Cut X}
    {o : X.Orientation} {T : ThomModel} {F : FaceTheory k o cut T}
    {S : cut.Seam} {C : S.ProductCollar} {E : MarkedExcision F C}
    {S' : cut.Seam} {C' : S'.ProductCollar} {E' : MarkedExcision F C'}
    {s t : F.Link} (a : PageReading E s) (b : PageReading E t)
    (a' : PageReading E' s) (b' : PageReading E' t) (f : (a.hom b).H) :
    a'.compareH b' a b (a.compareH b a' b' f) = f := by
  rw [compareH_trans, compareH_self]

private theorem hproj_eq_of_mem_Hdeg {k : Type} [Field k] (A : GComplex k) {h q : ℤ} {ξ : A.H}
    (hξ : ξ ∈ A.Hdeg h q) : A.HProj (h, q) ξ = ξ := by
  obtain ⟨⟨x, hx⟩, hdeg, rfl⟩ := hξ
  exact (A.HProj_cls (h, q) x hx).trans (A.cls_congr _ _ (A.proj_of_mem (h, q) hdeg))

/-- `compareH` preserves every cohomology bidegree `Hdeg h q` in both directions
(`IndependentPageHom`). -/
theorem compareH_mem_Hdeg_iff {k : Type} [Field k] {X : ClosedSmooth4} {cut : Cut X}
    {o : X.Orientation} {T : ThomModel} {F : FaceTheory k o cut T}
    {S : cut.Seam} {C : S.ProductCollar} {E : MarkedExcision F C}
    {S' : cut.Seam} {C' : S'.ProductCollar} {E' : MarkedExcision F C'}
    {s t : F.Link} (a : PageReading E s) (b : PageReading E t)
    (a' : PageReading E' s) (b' : PageReading E' t) (h q : ℤ) (f : (a.hom b).H) :
    a.compareH b a' b' f ∈ (a'.hom b').Hdeg h q ↔ f ∈ (a.hom b).Hdeg h q := by
  constructor
  · intro hf'
    have hface : a'.toFaceH b' (a.compareH b a' b' f) ∈
        (F.C.Hom (F.obj s) (F.obj t)).Hdeg h q :=
      (a'.toFace b').mapH_mem_Hdeg hf'
    have hsame : a.toFaceH b f = a'.toFaceH b' (a.compareH b a' b' f) :=
      (a.compareH_eq_iff b a' b' f _).mp rfl
    rw [← hsame] at hface
    have hproj : (F.C.Hom (F.obj s) (F.obj t)).HProj (h, q) (a.toFaceH b f) = a.toFaceH b f :=
      hproj_eq_of_mem_Hdeg (F.C.Hom (F.obj s) (F.obj t)) hface
    have hproj' : a.toFaceH b ((a.hom b).HProj (h, q) f) = a.toFaceH b f := by
      change (a.toFace b).mapH ((a.hom b).HProj (h, q) f) = (a.toFace b).mapH f
      rw [GComplex.Hom.mapH_HProj]
      exact hproj
    have heq : (a.hom b).HProj (h, q) f = f := (a.toFaceH b).injective hproj'
    rw [← heq]
    exact (a.hom b).HProj_mem (h, q) f
  · intro hf
    have hface : a.toFaceH b f ∈ (F.C.Hom (F.obj s) (F.obj t)).Hdeg h q :=
      (a.toFace b).mapH_mem_Hdeg hf
    have hsame : a.toFaceH b f = a'.toFaceH b' (a.compareH b a' b' f) :=
      (a.compareH_eq_iff b a' b' f _).mp rfl
    rw [hsame] at hface
    have hproj : (F.C.Hom (F.obj s) (F.obj t)).HProj (h, q)
        (a'.toFaceH b' (a.compareH b a' b' f)) = a'.toFaceH b' (a.compareH b a' b' f) :=
      hproj_eq_of_mem_Hdeg (F.C.Hom (F.obj s) (F.obj t)) hface
    have hproj' : a'.toFaceH b' ((a'.hom b').HProj (h, q) (a.compareH b a' b' f)) =
        a'.toFaceH b' (a.compareH b a' b' f) := by
      change (a'.toFace b').mapH ((a'.hom b').HProj (h, q) (a.compareH b a' b' f)) =
        (a'.toFace b').mapH (a.compareH b a' b' f)
      rw [GComplex.Hom.mapH_HProj]
      exact hproj
    have heq : (a'.hom b').HProj (h, q) (a.compareH b a' b' f) = a.compareH b a' b' f :=
      (a'.toFaceH b').injective hproj'
    rw [← heq]
    exact (a'.hom b').HProj_mem (h, q) (a.compareH b a' b' f)

/-- `toFaceH` sends the homology unit on `a` to the homology unit on `F.obj s`. -/
theorem toFaceH_comp_eq_compareH {k : Type} [Field k] {X : ClosedSmooth4} {cut : Cut X}
    {o : X.Orientation} {T : ThomModel} {F : FaceTheory k o cut T}
    {S : cut.Seam} {C : S.ProductCollar} {E : MarkedExcision F C}
    {S' : cut.Seam} {C' : S'.ProductCollar} {E' : MarkedExcision F C'}
    {s t : F.Link} (a : PageReading E s) (b : PageReading E t)
    (a' : PageReading E' s) (b' : PageReading E' t) (f : (a.hom b).H) :
    a'.toFaceH b' (a.compareH b a' b' f) = a.toFaceH b f :=
  ((a.compareH_eq_iff b a' b' f _).mp rfl).symm

/-! ### 4.4 Bar-length local nilpotency and cross-page Laurent end slides (`PageEndSlide`) -/

/-- The cut-end difference operator is additive in its target cocycle `v` (`PageEndSlide`). -/
theorem cutEndDifference_add_right {k : Type} [Field k] {X : ClosedSmooth4} {cut : Cut X}
    {o : X.Orientation} {T : ThomModel} {F : FaceTheory k o cut T}
    {S : cut.Seam} {C : S.ProductCollar} {E : MarkedExcision F C}
    {s t : F.Link} (a : PageReading E s) (b : PageReading E t)
    (u : (a.hom a).cocycles) (v₁ v₂ : (b.hom b).cocycles) (x : (a.hom b).V) :
    a.cutEndDifference b u (v₁ + v₂) x =
      a.cutEndDifference b u v₁ x +
        ((E.bands.relTensor E.negative E.positive).compL a.obj b.obj b.obj v₂.val) x := by
  simp only [cutEndDifference, LinearMap.sub_apply, LinearMap.flip_apply,
    Submodule.coe_add, map_add, LinearMap.add_apply]
  abel

/-- On zero end cocycles, `cutEndDifference` is identically zero. -/
theorem cutEndDifference_zero {k : Type} [Field k] {X : ClosedSmooth4} {cut : Cut X}
    {o : X.Orientation} {T : ThomModel} {F : FaceTheory k o cut T}
    {S : cut.Seam} {C : S.ProductCollar} {E : MarkedExcision F C}
    {s t : F.Link} (a : PageReading E s) (b : PageReading E t) (x : (a.hom b).V) :
    a.cutEndDifference b 0 0 x = 0 := by
  simp only [cutEndDifference, ZeroMemClass.coe_zero, map_zero, LinearMap.zero_apply, sub_self]

/-- The cohomology end-difference operator on an independently cut page `(a', b')`, induced
by transporting the marked end cocycles `(u, v)` from `(a, b)` via `compareH`
(`IndependentPageHom` + `PageEndSlide`). -/
def transportedEndDiff {k : Type} [Field k] {X : ClosedSmooth4}
    {cut : Cut X} {o : X.Orientation} {T : ThomModel} {F : FaceTheory k o cut T}
    {S : cut.Seam} {C : S.ProductCollar} {E : MarkedExcision F C}
    {S' : cut.Seam} {C' : S'.ProductCollar} {E' : MarkedExcision F C'}
    {s t : F.Link} (a : PageReading E s) (b : PageReading E t)
    (a' : PageReading E' s) (b' : PageReading E' t)
    (u : (a.hom a).cocycles) (v : (b.hom b).cocycles) :
    Module.End k (a'.hom b').H :=
  let R' := (E'.bands.relTensor E'.negative E'.positive).cohomologyCategory
  let U' : (a'.hom a').H := a.compareH a a' a' ((a.hom a).cls u.val u.property)
  let V' : (b'.hom b').H := b.compareH b b' b' ((b.hom b).cls v.val v.property)
  R'.compL a'.obj b'.obj b'.obj V' - (R'.compL a'.obj a'.obj b'.obj).flip U'

/-- **Cross-leaf theorem (`PageEndSlide` + `IndependentPageHom`)**: internal bar-layer
primitives on one collared cut `E` automatically imply local nilpotency of the transported
end-difference operator on ANY independently cut page `E'` at the same lifted endpoints! -/
theorem independentPage_endSlide_locallyNilpotent {k : Type} [Field k] {X : ClosedSmooth4}
    {cut : Cut X} {o : X.Orientation} {T : ThomModel} {F : FaceTheory k o cut T}
    {S : cut.Seam} {C : S.ProductCollar} {E : MarkedExcision F C}
    {S' : cut.Seam} {C' : S'.ProductCollar} {E' : MarkedExcision F C'}
    {s t : F.Link} (a : PageReading E s) (b : PageReading E t)
    (a' : PageReading E' s) (b' : PageReading E' t)
    (u : (a.hom a).cocycles) (v : (b.hom b).cocycles)
    (hv : (b.hom b).sgn v.val = v.val)
    (len : PreservesLengthLinear
      (E.negative.homModule (E.negObj a.profile a.negative) (E.negObj b.profile b.negative))
      (E.positive.homModule (E.posObj a.profile a.positive) (E.posObj b.profile b.positive))
      (a.cutEndDifference b u v))
    (primitive : ∀ n z,
      (barLayer
        (E.negative.homModule (E.negObj a.profile a.negative) (E.negObj b.profile b.negative))
        (E.positive.homModule (E.posObj a.profile a.positive) (E.posObj b.profile b.positive))
        n).d z = 0 →
      ∃ (j : ℕ) (p : (barLayer
        (E.negative.homModule (E.negObj a.profile a.negative) (E.negObj b.profile b.negative))
        (E.positive.homModule (E.posObj a.profile a.positive) (E.posObj b.profile b.positive))
        n).V),
        (barLayer
          (E.negative.homModule (E.negObj a.profile a.negative) (E.negObj b.profile b.negative))
          (E.positive.homModule (E.posObj a.profile a.positive) (E.posObj b.profile b.positive))
          n).d p =
          (barTopLinear
            (E.negative.homModule (E.negObj a.profile a.negative) (E.negObj b.profile b.negative))
            (E.positive.homModule (E.posObj a.profile a.positive) (E.posObj b.profile b.positive))
            (a.cutEndDifference b u v) n ^ j) z)
    (y : (a'.hom b').H) :
    ∃ j : ℕ, (transportedEndDiff a b a' b' u v ^ j) y = 0 := by
  let R' := (E'.bands.relTensor E'.negative E'.positive).cohomologyCategory
  let U' : (a'.hom a').H := a.compareH a a' a' ((a.hom a).cls u.val u.property)
  let V' : (b'.hom b').H := b.compareH b b' b' ((b.hom b).cls v.val v.property)
  let δ' := transportedEndDiff a b a' b' u v
  let U := a.toFaceH a ((a.hom a).cls u.val u.property)
  let V := b.toFaceH b ((b.hom b).cls v.val v.property)
  let δ : Module.End k (F.C.Hom (F.obj s) (F.obj t)).H :=
    (F.C.comp _ _ _).mapH₂ V - (F.C.comp _ _ _).mapH₂.flip U
  have hU' : a'.toFaceH a' U' = U := toFaceH_comp_eq_compareH a a a' a' _
  have hV' : b'.toFaceH b' V' = V := toFaceH_comp_eq_compareH b b b' b' _
  have hsemi : Function.Semiconj (a'.toFaceH b') δ' δ := by
    intro z
    change a'.toFaceH b' ((R'.comp a'.obj b'.obj b'.obj).f (V' ⊗ₜ[k] z) -
        (R'.comp a'.obj a'.obj b'.obj).f (z ⊗ₜ[k] U')) =
      (F.C.comp _ _ _).mapH₂ V (a'.toFaceH b' z) -
        (F.C.comp _ _ _).mapH₂ (a'.toFaceH b' z) U
    rw [map_sub, a'.toFaceH_comp b' b' V' z, a'.toFaceH_comp a' b' z U', hV', hU']
    exact congrArg₂ (· - ·)
      ((F.C.comp _ _ _).cohomologyTensor_tmul V (a'.toFaceH b' z))
      ((F.C.comp _ _ _).cohomologyTensor_tmul (a'.toFaceH b' z) U)
  obtain ⟨j, hj⟩ := a.faceEnd_of_cut_primitives b u v hv len primitive (a'.toFaceH b' y)
  refine ⟨j, (a'.toFaceH b').injective ?_⟩
  have hiter : a'.toFaceH b' ((δ' ^ j) y) = (δ ^ j) (a'.toFaceH b' y) := by
    simpa only [FunLike.coe_pow_eq_iterate] using hsemi.iterate_right j y
  rw [hiter, hj, map_zero]

/-! ### 4.5 Positive fillings, stationary vacuum-bank normalization, and exact empty markings -/

/-- `vacuumBankSurface` is idempotent on any surface data (`PositiveBank`). -/
theorem vacuumBankSurface_idempotent {X : ClosedSmooth4} (cut : Cut X) (S : SurfaceData X) :
    vacuumBankSurface cut (vacuumBankSurface cut S) = vacuumBankSurface cut S := by
  unfold vacuumBankSurface
  congr 1
  funext x
  by_cases hx : 0 < cut.f x
  · change (if 0 < cut.f x then (if 0 < cut.f x then S.f x else 0) else 0) =
      if 0 < cut.f x then S.f x else 0
    rw [ite_eq_left hx]
  · change (if 0 < cut.f x then (if 0 < cut.f x then S.f x else 0) else 0) =
      if 0 < cut.f x then S.f x else 0
    rw [ite_eq_right hx, ite_eq_right hx]

/-- On any positive point `0 < cut.f x`, `vacuumBankSurface` retains `S.f x` identically. -/
theorem vacuumBankSurface_apply_pos {X : ClosedSmooth4} (cut : Cut X) (S : SurfaceData X)
    {x : X} (hx : 0 < cut.f x) :
    (vacuumBankSurface cut S).f x = S.f x :=
  ite_eq_left hx

/-- On any nonpositive point `cut.f x ≤ 0`, `vacuumBankSurface` vanishes identically. -/
theorem vacuumBankSurface_apply_nonpos {X : ClosedSmooth4} (cut : Cut X) (S : SurfaceData X)
    {x : X} (hx : cut.f x ≤ 0) :
    (vacuumBankSurface cut S).f x = 0 :=
  ite_eq_right (not_lt_of_ge hx)

/-- `withVacuumBank` preserves the carrier, input charts, links, and labels strictly
(`PositiveBank`). -/
theorem withVacuumBank_fields {X : ClosedSmooth4} {H : FramedLink → Type} {o : X.Orientation}
    {c : SurfaceData X} {cut : Cut X} {F : Filling H X o c} (h : F.IsPositive cut) :
    (withVacuumBank h).n = F.n ∧
    (withVacuumBank h).surface.carrier = F.surface.carrier ∧
    (withVacuumBank h).IsPositive cut ∧
    (withVacuumBank h).TransverseAt cut ∧
    F.surface.SameGerm (withVacuumBank h).surface :=
  ⟨rfl, rfl, withVacuumBank_isPositive h, (withVacuumBank_isPositive h).transverseAt,
   vacuumBankSurface_sameGerm h⟩

/-- Complete geometric and vacuum-marking certificate for a positive filling whose lift is
constant and tube-free on the nonpositive bank (`PositiveBank`). -/
theorem positiveFilling_vacuum_certificate {k : Type} [Field k] {L : LasagnaTheory k}
    {X : ClosedSmooth4} {o : X.Orientation} {cut : Cut X} {T : ThomModel}
    {face : FaceTheory k o cut T} (caps : MarkedCutCaps k L face)
    {F : Filling L.algebra.H X o (SurfaceData.empty X)} (h : F.IsPositive cut)
    (ht : (withVacuumBank h).TransverseAt cut)
    (lift : FramedLift T ((withVacuumBank h).surface.pullback
      (Subtype.val : (withVacuumBank h).Exterior → X)))
    (htube : ∀ x : (withVacuumBank h).Exterior, cut.f x ≤ 0 → x ∉ lift.tube)
    (hpath : ∀ s (x : (withVacuumBank h).Exterior), cut.f x ≤ 0 →
      lift.path (s, x) = T.zero) :
    F.SignedIsotopy L.algebra.grade (withVacuumBank h) 1 ∧
    (withVacuumBank h).restrictBank ht .neg = BankRestriction.empty cut .neg ∧
    CutTangle.ofFilling ht lift = CutTangle.empty T ∧
    HEq (caps.markNeg (CutTangle.ofFilling ht lift)
        ((withVacuumBank h).restrictBank ht .neg)
        ((withVacuumBank h).restrictBankLift ht T lift .neg)
        (BankRestriction.restrict_matches ht lift .neg))
      (caps.markNeg face.vac (BankRestriction.empty cut .neg)
        (FramedLift.empty T Set.preimage_empty)
        (BankRestriction.empty_matches cut .neg T)) :=
  ⟨signedIsotopy_withVacuumBank L.algebra F h,
   restrictBank_neg_withVacuumBank h ht,
   cutTangle_withVacuumBank_eq_empty h ht lift
     (fun x => htube (ht.includeExterior x) x.property.le)
     (fun z => hpath z.1 (ht.includeExterior z.2) z.2.property.le),
   caps.markNeg_withVacuumBank h ht lift htube hpath⟩

/-! ### 4.6 Section 4 bundled package -/

/-- Bundled package uniting `CutBaseChange`, `CutWidthPairing`, `IndependentPageHom`,
`PageEndSlide`, and `PositiveBank`. -/
structure CutBaseChangePageSlideVacuumPackage (k : Type) [Field k] where
  /-- Ambient closed smooth 4-manifold. -/
  manifold : ClosedSmooth4
  /-- Orientation of `manifold`. -/
  orientation : manifold.Orientation
  /-- Separating regular cut hypersurface. -/
  cut : Cut manifold
  /-- Thom classifying space `K(ℤ, 2)`. -/
  thom : ThomModel
  /-- Lasagna theory for positive-bank vacuum markings. -/
  lasagna : LasagnaTheory k
  /-- Face theory on `cut.Face`. -/
  face : FaceTheory k orientation cut thom
  /-- Marked cut caps on `face`. -/
  caps : MarkedCutCaps k lasagna face
  /-- First cutting seam. -/
  seam₁ : cut.Seam
  /-- Product collar around `seam₁`. -/
  collar₁ : seam₁.ProductCollar
  /-- Marked excision on `collar₁`. -/
  excision₁ : MarkedExcision face collar₁
  /-- Second independent cutting seam. -/
  seam₂ : cut.Seam
  /-- Product collar around `seam₂`. -/
  collar₂ : seam₂.ProductCollar
  /-- Marked excision on `collar₂`. -/
  excision₂ : MarkedExcision face collar₂
  /-- Source lifted face link. -/
  srcLink : face.Link
  /-- Target lifted face link. -/
  dstLink : face.Link
  /-- Page reading of `srcLink` in `excision₁`. -/
  readSrc₁ : PageReading excision₁ srcLink
  /-- Page reading of `dstLink` in `excision₁`. -/
  readDst₁ : PageReading excision₁ dstLink
  /-- Page reading of `srcLink` in `excision₂`. -/
  readSrc₂ : PageReading excision₂ srcLink
  /-- Page reading of `dstLink` in `excision₂`. -/
  readDst₂ : PageReading excision₂ dstLink
  /-- Source coefficient dg category for base change on `excision₁`. -/
  coeffCat : DGCat k
  /-- Target extended coefficient dg category for base change on `excision₁`. -/
  extCat : DGCat k
  /-- Coefficient placement functor into `excision₁`'s relative tensor category. -/
  coeffFunctor :
    DGFunctor coeffCat (excision₁.bands.relTensor excision₁.negative excision₁.positive)
  /-- Base-change extension dg functor from `coeffCat` to `extCat`. -/
  extFunctor : DGFunctor coeffCat extCat
  /-- Positive-end marked banks on `collar₁`. -/
  banksPos : MarkedBanks k thom collar₁
  /-- Negative-end marked banks on `collar₂`. -/
  banksNeg : MarkedBanks k thom collar₂
  /-- Positive-end marked bank reading into `face`. -/
  readingPos : banksPos.Reading face
  /-- Negative-end marked bank reading into `face`. -/
  readingNeg : banksNeg.Reading face
  /-- Finite cut reduction data on `readingPos`. -/
  redPos : ∀ x y, readingPos.Reduction x y
  /-- Finite cut reduction data on `readingNeg`. -/
  redNeg : ∀ x y, readingNeg.Reduction x y
  /-- Positive-end coefficient dg category for the width pairing. -/
  coeffPosCat : DGCat k
  /-- Negative-end coefficient dg category for the width pairing. -/
  coeffNegCat : DGCat k
  /-- Target width-stage dg category receiving both extended caps. -/
  widthStageCat : DGCat k
  /-- Previous width-stage dg category feeding into `widthIncl`. -/
  oldWidthCat : DGCat k
  /-- Positive-end coefficient placement functor. -/
  coeffPos : DGFunctor coeffPosCat (banksPos.bands.relTensor banksPos.negative banksPos.positive)
  /-- Negative-end coefficient placement functor. -/
  coeffNeg : DGFunctor coeffNegCat (banksNeg.bands.relTensor banksNeg.negative banksNeg.positive)
  /-- Positive-end object in `banksPos`'s relative tensor category. -/
  endPos : (banksPos.bands.relTensor banksPos.negative banksPos.positive).Obj
  /-- Negative-end object in `banksNeg`'s relative tensor category. -/
  endNeg : (banksNeg.bands.relTensor banksNeg.negative banksNeg.positive).Obj
  /-- Positive-end scalar extension functor into `widthStageCat`. -/
  extPos : DGFunctor coeffPosCat widthStageCat
  /-- Negative-end scalar extension functor into `widthStageCat`. -/
  extNeg : DGFunctor coeffNegCat widthStageCat
  /-- Width-stage inclusion dg functor defining the width diagonal cofiber. -/
  widthIncl : DGFunctor oldWidthCat widthStageCat
  /-- Source marked end cocycle on `excision₁`. -/
  endCocycleSrc : (readSrc₁.hom readSrc₁).cocycles
  /-- Target marked end cocycle on `excision₁`. -/
  endCocycleDst : (readDst₁.hom readDst₁).cocycles
  /-- Even-parity witness for `endCocycleDst`. -/
  endCocycleDst_even : (readDst₁.hom readDst₁).sgn endCocycleDst.val = endCocycleDst.val
  /-- Bar-length preservation witness for `cutEndDifference`. -/
  endDiff_presLen :
    PreservesLengthLinear
      (excision₁.negative.homModule (excision₁.negObj readSrc₁.profile readSrc₁.negative)
        (excision₁.negObj readDst₁.profile readDst₁.negative))
      (excision₁.positive.homModule (excision₁.posObj readSrc₁.profile readSrc₁.positive)
        (excision₁.posObj readDst₁.profile readDst₁.positive))
      (readSrc₁.cutEndDifference readDst₁ endCocycleSrc endCocycleDst)
  /-- Cyclewise internal bar-layer primitives for `cutEndDifference`. -/
  endDiff_primitives :
    ∀ n z,
      (barLayer
        (excision₁.negative.homModule (excision₁.negObj readSrc₁.profile readSrc₁.negative)
          (excision₁.negObj readDst₁.profile readDst₁.negative))
        (excision₁.positive.homModule (excision₁.posObj readSrc₁.profile readSrc₁.positive)
          (excision₁.posObj readDst₁.profile readDst₁.positive)) n).d z = 0 →
      ∃ (j : ℕ) (p : (barLayer
        (excision₁.negative.homModule (excision₁.negObj readSrc₁.profile readSrc₁.negative)
          (excision₁.negObj readDst₁.profile readDst₁.negative))
        (excision₁.positive.homModule (excision₁.posObj readSrc₁.profile readSrc₁.positive)
          (excision₁.posObj readDst₁.profile readDst₁.positive)) n).V),
        (barLayer
          (excision₁.negative.homModule (excision₁.negObj readSrc₁.profile readSrc₁.negative)
            (excision₁.negObj readDst₁.profile readDst₁.negative))
          (excision₁.positive.homModule (excision₁.posObj readSrc₁.profile readSrc₁.positive)
            (excision₁.posObj readDst₁.profile readDst₁.positive)) n).d p =
          (barTopLinear
            (excision₁.negative.homModule (excision₁.negObj readSrc₁.profile readSrc₁.negative)
              (excision₁.negObj readDst₁.profile readDst₁.negative))
            (excision₁.positive.homModule (excision₁.posObj readSrc₁.profile readSrc₁.positive)
              (excision₁.posObj readDst₁.profile readDst₁.positive))
            (readSrc₁.cutEndDifference readDst₁ endCocycleSrc endCocycleDst) n ^ j) z
  /-- Positive filling on `(manifold, cut)`. -/
  posFilling : Filling lasagna.algebra.H manifold orientation (SurfaceData.empty manifold)
  /-- Positivity witness for `posFilling`. -/
  posFilling_isPos : posFilling.IsPositive cut
  /-- Transversality witness for `withVacuumBank posFilling_isPos`. -/
  posFilling_transverse : (withVacuumBank posFilling_isPos).TransverseAt cut
  /-- Full Thom lift on the exterior of `withVacuumBank posFilling_isPos`. -/
  posLift : FramedLift thom ((withVacuumBank posFilling_isPos).surface.pullback
    (Subtype.val : (withVacuumBank posFilling_isPos).Exterior → manifold))
  /-- Tube disjointness of `posLift` from the nonpositive bank. -/
  posLift_tube : ∀ x : (withVacuumBank posFilling_isPos).Exterior,
    cut.f x ≤ 0 → x ∉ posLift.tube
  /-- Path constancy of `posLift` on the nonpositive bank. -/
  posLift_path : ∀ s (x : (withVacuumBank posFilling_isPos).Exterior),
    cut.f x ≤ 0 → posLift.path (s, x) = thom.zero

namespace CutBaseChangePageSlideVacuumPackage

/-- Unified Section 4 certificate: simultaneously certifies derived cut base-change
quasi-isomorphism, two-sided `widthCofiber_caps` quasi-isomorphism, `compareH` round-trip
cancellation, cross-page local nilpotency of the transported end-difference on `excision₂`,
and exact positive-bank vacuum normalization (`CutBaseChange`, `CutWidthPairing`,
`IndependentPageHom`, `PageEndSlide`, `PositiveBank`). -/
theorem baseChange_slide_vacuum_certificate {k : Type} [Field k]
    (P : CutBaseChangePageSlideVacuumPackage k)
    (f : (P.readSrc₁.hom P.readDst₁).H) (y : (P.readSrc₂.hom P.readDst₂).H) :
    P.extCat.rightModuleQuasiIso
      (extend P.excision₁.compare P.coeffFunctor P.readDst₁.obj P.extFunctor) ∧
    ((P.widthIncl.widthCofiber (Bimodule.diagonal P.widthStageCat)).mapCaps
      (extend P.readingPos.functor P.coeffPos P.endPos P.extPos)
      (extendLeft P.readingNeg.functor P.coeffNeg P.endNeg P.extNeg)).QuasiIso ∧
    (P.readSrc₂.compareH P.readDst₂ P.readSrc₁ P.readDst₁
      (P.readSrc₁.compareH P.readDst₁ P.readSrc₂ P.readDst₂ f) = f) ∧
    (∃ j : ℕ,
      (transportedEndDiff P.readSrc₁ P.readDst₁ P.readSrc₂ P.readDst₂
        P.endCocycleSrc P.endCocycleDst ^ j) y = 0) ∧
    (P.posFilling.SignedIsotopy P.lasagna.algebra.grade (withVacuumBank P.posFilling_isPos) 1 ∧
      (withVacuumBank P.posFilling_isPos).restrictBank P.posFilling_transverse .neg =
        BankRestriction.empty P.cut .neg ∧
      CutTangle.ofFilling P.posFilling_transverse P.posLift = CutTangle.empty P.thom ∧
      HEq (P.caps.markNeg (CutTangle.ofFilling P.posFilling_transverse P.posLift)
          ((withVacuumBank P.posFilling_isPos).restrictBank P.posFilling_transverse .neg)
          ((withVacuumBank P.posFilling_isPos).restrictBankLift P.posFilling_transverse P.thom
            P.posLift .neg)
          (BankRestriction.restrict_matches P.posFilling_transverse P.posLift .neg))
        (P.caps.markNeg P.face.vac (BankRestriction.empty P.cut .neg)
          (FramedLift.empty P.thom Set.preimage_empty)
          (BankRestriction.empty_matches P.cut .neg P.thom))) :=
  ⟨extend_quasiIso P.excision₁.compare P.coeffFunctor P.readDst₁.obj P.extFunctor
      P.excision₁.compare_ff,
   P.readingPos.widthCofiber_caps P.readingNeg P.redPos P.redNeg P.coeffPos P.coeffNeg
     P.endPos P.endNeg P.extPos P.extNeg P.widthIncl,
   compareH_roundTrip P.readSrc₁ P.readDst₁ P.readSrc₂ P.readDst₂ f,
   independentPage_endSlide_locallyNilpotent P.readSrc₁ P.readDst₁ P.readSrc₂ P.readDst₂
     P.endCocycleSrc P.endCocycleDst P.endCocycleDst_even P.endDiff_presLen
     P.endDiff_primitives y,
   positiveFilling_vacuum_certificate P.caps P.posFilling_isPos P.posFilling_transverse
     P.posLift P.posLift_tube P.posLift_path⟩

end CutBaseChangePageSlideVacuumPackage

end CutBaseChangePageSlideVacuum

/-! ## Section 5: Master unified assembly package and flagship cross-leaf certificates -/

section MasterAssembly

open ExoticS4.Gl2 ExoticS4.Gl2.Tangle ExoticS4.Movie ExoticS4.ClosedDiskMovies
  ExoticS4.DGCat ExoticS4.DGCat.ReturningCollar ExoticS4.DGCat.CutBaseChange
  ExoticS4.GComplex ExoticS4.Strict ExoticS4.Strict.Bimodule ExoticS4.Strict.Trace
  ExoticS4.SignedSweepReading ExoticS4.MarkedExcision ExoticS4.MarkedExcision.PageReading
  ExoticS4.MarkedBanks ExoticS4.Filling

/-- Flagship cross-leaf theorem uniting `SmallDiskMovies`, `OneInputDiskMovies`,
`MultiInputSplitBall`, `MultiInputDiskMovies`, `MultiInputKhovanovBridge`, and
`ArcMovieFunctoriality`: simultaneously certifies unit-ball split geometry, equatorial `S_n`
Koszul reindexing, nested operadic grafting, empty-ball vacuum evaluation, and arc-input
`DerivedGluingTheory` exterior evaluation. -/
theorem master_splitBall_arc_gluing_certificate {R k : Type} [CommRing R] [Field k]
    [Algebra k R] [Invertible (2 : R)] {P : Pigments R} {hT : Transcendental k P.teeVal}
    (geomPkg : SplitBallMovieGeometryPackage k)
    (arcPkg : KhovanovArcGluingPackage P hT) :
    let arcIn := arcPkg.arcInputs
    let A := arcIn.toDerivedGluingTheory.lasagna.algebra
    let T := arcIn.toFunctorialGl2Theory
    (splitInner geomPkg.outerLinks).IsInUnitBall ∧
    (SphericalCobordism.radial (splitInputs geomPkg.outerLinks)).presentsBall
      (splitInner geomPkg.outerLinks) (splitInner geomPkg.outerLinks) ∧
    ((splitPermCobordism geomPkg.outerLinks geomPkg.perm).eval geomPkg.algebra
        (geomPkg.algebra.ev (splitInnerLabelled geomPkg.outerLinks geomPkg.outerLabels)) =
      ((Lasagna.SignedInputs.sign geomPkg.outerDegrees (Equiv.refl _) geomPkg.perm : ℤ) : k) •
        geomPkg.algebra.ev
          (splitInnerLabelled (geomPkg.outerLinks ∘ geomPkg.perm)
            (fun j => geomPkg.outerLabels (geomPkg.perm j)))) ∧
    ((splitGraftFilling geomPkg.outerLinks geomPkg.graftSlot geomPkg.innerLinks).IsInUnitBall ∧
      (splitGraftFilling geomPkg.outerLinks geomPkg.graftSlot geomPkg.innerLinks).n =
        (geomPkg.outerArity - 1) + geomPkg.innerArity) ∧
    (A.ev (Filling.emptyBall T.linkHomology) =
      (T.emptyLinkEquivVacuum arcIn.presentationLaws.emptyDiagram).symm T.vacuumClass) ∧
    (T.cobordismMap (arcIn.multiSplit.exterior arcPkg.sampleBall.geometry)
        (A.ev (splitInnerLabelled arcPkg.sampleBall.link arcPkg.sampleBall.label)) =
      A.ev arcPkg.sampleBall) ∧
    (arcIn.round Matching.oneArc Matching.oneArc = equatorialUnknot) := by
  obtain ⟨hunit, hself, _, hperm, hgraft, _⟩ := geomPkg.geometry_certificate
  obtain ⟨hempty, hsplit, _, hunknot⟩ := arcPkg.arc_gluing_certificate
  exact ⟨hunit, hself, hperm, hgraft, hempty, hsplit, hunknot⟩

/-- Flagship cross-leaf theorem uniting `ReturningCollar`, `CollarPathCategory`,
`BandSlidePrimitive`, and `BandSlideFilling`: simultaneously certifies chain-level
`linearRotation` composition, reversal cancellation, `twoPassages` stacking, `BarSlot`
cylinder-action primitives, and simultaneous cyclic recut + isotopic filling boundaries. -/
theorem master_collar_bandSlide_recut_certificate {k : Type} [Field k]
    (colPkg : ReturningCollarBandSlidePackage k) :
    letI := colPkg.paramTop
    (colPkg.targetCat.compL _ _ _
        ((linearRotation colPkg.compare colPkg.place colPkg.γ₂).η colPkg.cutObj)
        ((linearRotation colPkg.compare colPkg.place colPkg.γ₁).η colPkg.cutObj) =
      (linearRotation colPkg.compare colPkg.place (colPkg.γ₁.trans colPkg.γ₂)).η
        colPkg.cutObj) ∧
    (colPkg.targetCat.compL _ _ _
        ((linearRotation colPkg.compare colPkg.place colPkg.γ₁.symm).η colPkg.cutObj)
        ((linearRotation colPkg.compare colPkg.place colPkg.γ₁).η colPkg.cutObj) =
      colPkg.targetCat.id ((colPkg.place.comp colPkg.compare).obj (⟨colPkg.x₀⟩, colPkg.cutObj))) ∧
    ((linearRotation colPkg.compare colPkg.place (colPkg.γ₁.trans colPkg.γ₂)).η colPkg.cutObj =
      (twoPassages colPkg.compare colPkg.place
        (pathIso (basisReading k colPkg.paramSpace) colPkg.γ₁)
        (pathIso (basisReading k colPkg.paramSpace) colPkg.γ₂)
        (basisCycle k (FundamentalGroupoid.fromPath (.mk colPkg.γ₁)))
        (basisCycle k (FundamentalGroupoid.fromPath (.mk colPkg.γ₂)))
        rfl rfl).η colPkg.cutObj) ∧
    (let D := colPkg.marking.evaluator.signed
     let G := D.spherical
     let q := G.quantumDegree colPkg.cob
     let V := Diagram.vacuum (P := D.pigments) (k := k)
     let K := (G.diagram colPkg.inLink).diagram.complex
     let N := (G.diagram colPkg.outLink).diagram.complex
     let film := (G.film colPkg.pres).rawMap D.signedMovies.eventMap ≫
       (G.targetNormalization colPkg.outLink q).hom
     ∃ H ∈ (FoamCat.Reduced.homComplex K N).deg (-1) q,
       colPkg.extTarget.d
           (colPkg.barSlot.primitive (FoamCat.Reduced.homCompL V K N H colPkg.inputCocycle.val)) =
         colPkg.barSlot.insert ((colPkg.marking.cylinderAction colPkg.cob).f
             colPkg.inputCocycle.val) -
           colPkg.barSlot.insert ((FoamCat.Reduced.fillingAction V q film).f
             colPkg.inputCocycle.val)) ∧
    (let D := colPkg.marking.evaluator.signed
     let G := D.spherical
     let q := G.quantumDegree colPkg.cob
     let V := Diagram.vacuum (P := D.pigments) (k := k)
     let K := (G.diagram colPkg.inLink).diagram.complex
     let N := (G.diagram colPkg.outLink).diagram.complex
     let film := (G.film colPkg.pres).rawMap D.signedMovies.eventMap ≫
       (G.targetNormalization colPkg.outLink q).hom
     let y : (D.linkComplex colPkg.outLink).V :=
       (colPkg.marking.cylinderAction colPkg.cob).f colPkg.inputCocycle.val
     let y' : (D.linkComplex colPkg.outLink).V :=
       (FoamCat.Reduced.fillingAction V q film).f colPkg.inputCocycle.val
     ∃ H ∈ (FoamCat.Reduced.homComplex K N).deg (-1) q,
       colPkg.extTarget.d (colPkg.extPlace.f
           (recutChain colPkg.sweepBimod colPkg.segArrow colPkg.segBimod colPkg.laurentOrder
               ⊗ₜ[k] y +
             (closeSegments colPkg.sweepBimod colPkg.segArrow colPkg.segBimod false
                 colPkg.laurentOrder).val ⊗ₜ[k]
               FoamCat.Reduced.homCompL V K N H colPkg.inputCocycle.val)) =
         colPkg.extPlace.f ((closeSegments colPkg.sweepBimod colPkg.segArrow colPkg.segBimod true
             colPkg.laurentOrder).val ⊗ₜ[k] y) -
           colPkg.extPlace.f ((closeSegments colPkg.sweepBimod colPkg.segArrow colPkg.segBimod false
             colPkg.laurentOrder).val ⊗ₜ[k] y')) :=
  colPkg.collar_bandSlide_certificate

/-- Cross-leaf theorem uniting `ArcMovieFunctoriality`, `MultiInputDiskMovies`, and
`PositiveBank`: on the `LasagnaTheory` produced by `ArcDiskGluingInputs.toDerivedGluingTheory`,
any positive filling on a cut `(X, cut)` admits a stationary sign-one vacuum-bank
normalization whose negative bank is exact empty and marks as the face vacuum. -/
theorem master_arcGluing_positiveVacuum_bridge {R k : Type} [CommRing R] [Field k]
    [Algebra k R] [Invertible (2 : R)] {P : Pigments R} {hT : Transcendental k P.teeVal}
    (arcIn : ArcDiskGluingInputs P hT)
    {X : ClosedSmooth4} {o : X.Orientation} {cut : Cut X} {T : ThomModel}
    {face : FaceTheory k o cut T}
    (caps : MarkedCutCaps k arcIn.toDerivedGluingTheory.lasagna face)
    {F : Filling arcIn.toDerivedGluingTheory.lasagna.algebra.H X o (SurfaceData.empty X)}
    (hpos : F.IsPositive cut) (ht : (withVacuumBank hpos).TransverseAt cut)
    (lift : FramedLift T ((withVacuumBank hpos).surface.pullback
      (Subtype.val : (withVacuumBank hpos).Exterior → X)))
    (htube : ∀ x : (withVacuumBank hpos).Exterior, cut.f x ≤ 0 → x ∉ lift.tube)
    (hpath : ∀ s (x : (withVacuumBank hpos).Exterior), cut.f x ≤ 0 → lift.path (s, x) = T.zero) :
    F.SignedIsotopy arcIn.toDerivedGluingTheory.lasagna.algebra.grade (withVacuumBank hpos) 1 ∧
    (withVacuumBank hpos).restrictBank ht .neg = BankRestriction.empty cut .neg ∧
    CutTangle.ofFilling ht lift = CutTangle.empty T ∧
    HEq (caps.markNeg (CutTangle.ofFilling ht lift)
        ((withVacuumBank hpos).restrictBank ht .neg)
        ((withVacuumBank hpos).restrictBankLift ht T lift .neg)
        (BankRestriction.restrict_matches ht lift .neg))
      (caps.markNeg face.vac (BankRestriction.empty cut .neg)
        (FramedLift.empty T Set.preimage_empty)
        (BankRestriction.empty_matches cut .neg T)) :=
  positiveFilling_vacuum_certificate caps hpos ht lift htube hpath

/-- Master unified 15-leaf assembly package bundling Sections 1–4 into a single coherent
geometric-homological data structure with cross-section lasagna compatibility. -/
structure MultiInputDiskCollarGluingPackage {R k : Type} [CommRing R] [Field k] [Algebra k R]
    [Invertible (2 : R)] (P : Pigments R) (hT : Transcendental k P.teeVal) where
  /-- Section 1 package: small/one/multi-input split-ball geometry, `S_n` permutation, grafting. -/
  splitBallGeometry : SplitBallMovieGeometryPackage k
  /-- Section 2 package: multi-input Khovanov bridge and arc-movie derived gluing inputs. -/
  khovanovArcGluing : KhovanovArcGluingPackage P hT
  /-- Section 3 package: returning collar path category, band-slide primitives, recut fillings. -/
  collarBandSlide : ReturningCollarBandSlidePackage k
  /-- Section 4 package: derived cut base-change, width pairings, page slides, vacuum bank. -/
  cutBaseChangeVacuum : CutBaseChangePageSlideVacuumPackage k
  /-- Compatibility: Section 1's lasagna algebra is the algebra of Section 2's derived gluing
  theory. -/
  splitBall_algebra_eq :
    splitBallGeometry.algebra = khovanovArcGluing.arcInputs.toDerivedGluingTheory.lasagna.algebra
  /-- Compatibility: Section 3's signed ball marking uses Section 2's lasagna theory. -/
  collar_lasagna_eq :
    collarBandSlide.lasagna = khovanovArcGluing.arcInputs.toDerivedGluingTheory.lasagna
  /-- Compatibility: Section 4's positive-bank vacuum markings use Section 2's lasagna theory. -/
  cutVacuum_lasagna_eq :
    cutBaseChangeVacuum.lasagna = khovanovArcGluing.arcInputs.toDerivedGluingTheory.lasagna

namespace MultiInputDiskCollarGluingPackage

/-- Master 15-leaf unified certificate: from a single `MultiInputDiskCollarGluingPackage`,
simultaneously certifies:
1. split-ball unit-ball placement, radial self-presentation, equatorial `S_n` Koszul sign,
   and nested operadic grafting (`SmallDiskMovies`, `OneInputDiskMovies`, `MultiInputSplitBall`,
   `MultiInputDiskMovies`);
2. empty-ball vacuum evaluation, `splitInner` exterior evaluation, and equatorial unknot
   matching in `toDerivedGluingTheory` (`MultiInputKhovanovBridge`, `ArcMovieFunctoriality`);
3. chain-level `linearRotation` composition, path-reversal cancellation, `twoPassages` stacking,
   `BarSlot` cylinder-action primitives, and simultaneous cyclic recut + isotopic filling
   boundaries (`ReturningCollar`, `CollarPathCategory`, `BandSlidePrimitive`, `BandSlideFilling`);
4. derived cut base-change quasi-isomorphism, two-sided `widthCofiber_caps` quasi-isomorphism,
   `compareH` round-trip cancellation, cross-page transported local nilpotency on `excision₂`,
   and stationary sign-one positive-bank vacuum marking (`CutBaseChange`, `CutWidthPairing`,
   `IndependentPageHom`, `PageEndSlide`, `PositiveBank`). -/
theorem master_certificate {R k : Type} [CommRing R] [Field k] [Algebra k R]
    [Invertible (2 : R)] {P : Pigments R} {hT : Transcendental k P.teeVal}
    (M : MultiInputDiskCollarGluingPackage P hT)
    (f : (M.cutBaseChangeVacuum.readSrc₁.hom M.cutBaseChangeVacuum.readDst₁).H)
    (y : (M.cutBaseChangeVacuum.readSrc₂.hom M.cutBaseChangeVacuum.readDst₂).H) :
    let arcIn := M.khovanovArcGluing.arcInputs
    let A := arcIn.toDerivedGluingTheory.lasagna.algebra
    let T := arcIn.toFunctorialGl2Theory
    letI := M.collarBandSlide.paramTop
    (splitInner M.splitBallGeometry.outerLinks).IsInUnitBall ∧
    ((splitPermCobordism M.splitBallGeometry.outerLinks M.splitBallGeometry.perm).eval
        M.splitBallGeometry.algebra
        (M.splitBallGeometry.algebra.ev
          (splitInnerLabelled M.splitBallGeometry.outerLinks M.splitBallGeometry.outerLabels)) =
      ((Lasagna.SignedInputs.sign M.splitBallGeometry.outerDegrees (Equiv.refl _)
          M.splitBallGeometry.perm : ℤ) : k) •
        M.splitBallGeometry.algebra.ev
          (splitInnerLabelled (M.splitBallGeometry.outerLinks ∘ M.splitBallGeometry.perm)
            (fun j => M.splitBallGeometry.outerLabels (M.splitBallGeometry.perm j)))) ∧
    (A.ev (Filling.emptyBall T.linkHomology) =
      (T.emptyLinkEquivVacuum arcIn.presentationLaws.emptyDiagram).symm T.vacuumClass) ∧
    (T.cobordismMap (arcIn.multiSplit.exterior M.khovanovArcGluing.sampleBall.geometry)
        (A.ev (splitInnerLabelled M.khovanovArcGluing.sampleBall.link
          M.khovanovArcGluing.sampleBall.label)) =
      A.ev M.khovanovArcGluing.sampleBall) ∧
    (M.collarBandSlide.targetCat.compL _ _ _
        ((linearRotation M.collarBandSlide.compare M.collarBandSlide.place
            M.collarBandSlide.γ₂).η M.collarBandSlide.cutObj)
        ((linearRotation M.collarBandSlide.compare M.collarBandSlide.place
            M.collarBandSlide.γ₁).η M.collarBandSlide.cutObj) =
      (linearRotation M.collarBandSlide.compare M.collarBandSlide.place
          (M.collarBandSlide.γ₁.trans M.collarBandSlide.γ₂)).η M.collarBandSlide.cutObj) ∧
    (M.collarBandSlide.targetCat.compL _ _ _
        ((linearRotation M.collarBandSlide.compare M.collarBandSlide.place
            M.collarBandSlide.γ₁.symm).η M.collarBandSlide.cutObj)
        ((linearRotation M.collarBandSlide.compare M.collarBandSlide.place
            M.collarBandSlide.γ₁).η M.collarBandSlide.cutObj) =
      M.collarBandSlide.targetCat.id
        ((M.collarBandSlide.place.comp M.collarBandSlide.compare).obj
          (⟨M.collarBandSlide.x₀⟩, M.collarBandSlide.cutObj))) ∧
    (let D := M.collarBandSlide.marking.evaluator.signed
     let G := D.spherical
     let q := G.quantumDegree M.collarBandSlide.cob
     let V := Diagram.vacuum (P := D.pigments) (k := k)
     let K := (G.diagram M.collarBandSlide.inLink).diagram.complex
     let N := (G.diagram M.collarBandSlide.outLink).diagram.complex
     let film := (G.film M.collarBandSlide.pres).rawMap D.signedMovies.eventMap ≫
       (G.targetNormalization M.collarBandSlide.outLink q).hom
     let y₁ : (D.linkComplex M.collarBandSlide.outLink).V :=
       (M.collarBandSlide.marking.cylinderAction M.collarBandSlide.cob).f
         M.collarBandSlide.inputCocycle.val
     let y₂ : (D.linkComplex M.collarBandSlide.outLink).V :=
       (FoamCat.Reduced.fillingAction V q film).f M.collarBandSlide.inputCocycle.val
     ∃ H ∈ (FoamCat.Reduced.homComplex K N).deg (-1) q,
       M.collarBandSlide.extTarget.d (M.collarBandSlide.extPlace.f
           (recutChain M.collarBandSlide.sweepBimod M.collarBandSlide.segArrow
               M.collarBandSlide.segBimod M.collarBandSlide.laurentOrder ⊗ₜ[k] y₁ +
             (closeSegments M.collarBandSlide.sweepBimod M.collarBandSlide.segArrow
                 M.collarBandSlide.segBimod false M.collarBandSlide.laurentOrder).val ⊗ₜ[k]
               FoamCat.Reduced.homCompL V K N H M.collarBandSlide.inputCocycle.val)) =
         M.collarBandSlide.extPlace.f
           ((closeSegments M.collarBandSlide.sweepBimod M.collarBandSlide.segArrow
               M.collarBandSlide.segBimod true M.collarBandSlide.laurentOrder).val ⊗ₜ[k] y₁) -
           M.collarBandSlide.extPlace.f
             ((closeSegments M.collarBandSlide.sweepBimod M.collarBandSlide.segArrow
                 M.collarBandSlide.segBimod false M.collarBandSlide.laurentOrder).val ⊗ₜ[k]
               y₂)) ∧
    M.cutBaseChangeVacuum.extCat.rightModuleQuasiIso
      (extend M.cutBaseChangeVacuum.excision₁.compare M.cutBaseChangeVacuum.coeffFunctor
        M.cutBaseChangeVacuum.readDst₁.obj M.cutBaseChangeVacuum.extFunctor) ∧
    ((M.cutBaseChangeVacuum.widthIncl.widthCofiber
        (Bimodule.diagonal M.cutBaseChangeVacuum.widthStageCat)).mapCaps
      (extend M.cutBaseChangeVacuum.readingPos.functor M.cutBaseChangeVacuum.coeffPos
        M.cutBaseChangeVacuum.endPos M.cutBaseChangeVacuum.extPos)
      (extendLeft M.cutBaseChangeVacuum.readingNeg.functor M.cutBaseChangeVacuum.coeffNeg
        M.cutBaseChangeVacuum.endNeg M.cutBaseChangeVacuum.extNeg)).QuasiIso ∧
    (M.cutBaseChangeVacuum.readSrc₂.compareH M.cutBaseChangeVacuum.readDst₂
        M.cutBaseChangeVacuum.readSrc₁ M.cutBaseChangeVacuum.readDst₁
        (M.cutBaseChangeVacuum.readSrc₁.compareH M.cutBaseChangeVacuum.readDst₁
          M.cutBaseChangeVacuum.readSrc₂ M.cutBaseChangeVacuum.readDst₂ f) = f) ∧
    (∃ j : ℕ,
      (transportedEndDiff M.cutBaseChangeVacuum.readSrc₁ M.cutBaseChangeVacuum.readDst₁
        M.cutBaseChangeVacuum.readSrc₂ M.cutBaseChangeVacuum.readDst₂
        M.cutBaseChangeVacuum.endCocycleSrc M.cutBaseChangeVacuum.endCocycleDst ^ j) y = 0) ∧
    (M.cutBaseChangeVacuum.posFilling.SignedIsotopy
        M.cutBaseChangeVacuum.lasagna.algebra.grade
        (withVacuumBank M.cutBaseChangeVacuum.posFilling_isPos) 1 ∧
      (withVacuumBank M.cutBaseChangeVacuum.posFilling_isPos).restrictBank
          M.cutBaseChangeVacuum.posFilling_transverse .neg =
        BankRestriction.empty M.cutBaseChangeVacuum.cut .neg ∧
      CutTangle.ofFilling M.cutBaseChangeVacuum.posFilling_transverse
          M.cutBaseChangeVacuum.posLift =
        CutTangle.empty M.cutBaseChangeVacuum.thom) := by
  let _ := M.collarBandSlide.paramTop
  obtain ⟨hunit, _, hperm, _, hempty, hsplit, _⟩ :=
    master_splitBall_arc_gluing_certificate M.splitBallGeometry M.khovanovArcGluing
  obtain ⟨htrans, hrev, _, _, hrecut⟩ :=
    master_collar_bandSlide_recut_certificate M.collarBandSlide
  obtain ⟨hbc, hcaps, hcmp, hnil, hposIso, hbank, hcutEmpty, _⟩ :=
    M.cutBaseChangeVacuum.baseChange_slide_vacuum_certificate f y
  exact ⟨hunit, hperm, hempty, hsplit, htrans, hrev, hrecut, hbc, hcaps, hcmp, hnil,
    ⟨hposIso, hbank, hcutEmpty⟩⟩

end MultiInputDiskCollarGluingPackage

end MasterAssembly

end ExoticS4.Lib.Gluing.MultiInputDiskCollarGluingAssembly
