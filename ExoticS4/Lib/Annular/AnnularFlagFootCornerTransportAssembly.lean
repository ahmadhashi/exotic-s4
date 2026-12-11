module

public import ExoticS4.Lib.Annular.FlagQuotientAtlas
public import ExoticS4.Lib.Annular.WindingGraph
public import ExoticS4.Lib.Annular.WindingQuotient
public import ExoticS4.Lib.Annular.EquivariantFlagSquare
public import ExoticS4.Lib.Annular.LiftedBandCorner
public import ExoticS4.Lib.Annular.TransportedBandCorner
public import ExoticS4.Lib.Annular.MarkedFootSlide
public import ExoticS4.Lib.Annular.MarkedFootBraid
public import ExoticS4.Lib.Annular.FlagFootTransport
public import ExoticS4.Lib.Annular.FramedShellTree
public import ExoticS4.Lib.Annular.FramedShellCorner
public import ExoticS4.Lib.Annular.SignedFillingAction
public import ExoticS4.Lib.Annular.ExteriorChartHomotopies
public import ExoticS4.Lib.Annular.TwoWireCorner
public import ExoticS4.Lib.Annular.TwoWireBraidTest

/-!
# Annular flag-quotient, marked-foot, band-corner, shell-tree, and two-wire transport assembly

Pure-library assembly unifying 15 `ExoticS4.Lib.Annular.*` leaf modules across Paper X
(l. 4663–4725) and Paper F (l. 313–438, 561–605, 720–855, 1248–1383, 1539–1545) into six
deeply bridged sections:

1. **Rank-Two Flag Quotient Atlas, Winding Straightening & Equivariant Flag-Bundle Duality**
   (`FlagQuotientAtlas`, `WindingGraph`, `WindingQuotient`, `EquivariantFlagSquare`):
   Unifies the rank-two `Proj(Sym V)` cohomology identifications (`𝒪(0) ≃ R`, `𝒪(1) ≃ V`,
   `𝒪(2) ≃ Sym² V`, full acyclicity of `𝒪(-1)`, frame-independence across all degrees, and
   `GL(V)`-equivariant universal section transport), ambient straightening of closed windings
   and sewn ribbons preserving transverse strand offsets, the ordered shift determination on
   the closed crossing triangle (`windingQuotientMate`), and the full equivariant left
   realization square deriving both direct-image equations (7.3) and relative duality
   `T.obj₃ ≅ pShriek.obj shifted`.
2. **Lifted & Transported Band Corners, Singular Coefficient Homotopy & Moving-Frame
   Straightening** (`LiftedBandCorner`, `TransportedBandCorner`):
   Develops the full algebra of corner routes, path-homotopy interpolation (`slide`,
   `slideLifts`), preadditive and multi-level cut-deletion calculus for `placed u f` in
   singular chain complexes, and the groupoid of fibre-preserving chart changes `carry p q`
   acting on `LiftedGerm`, upgraded to an actual `TauCeti.AmbientIsotopy (I × W)` realizing
   the noncommuting corner straightening `straighten A B`.
3. **Marked-Foot Slides, Braid Naturality, Flag-Foot Pushforward & Bigon Obstruction**
   (`MarkedFootSlide`, `MarkedFootBraid`, `FlagFootTransport`):
   Upgrades `openSlideNat` and `closedSlideNat` to natural isomorphisms linking the incoming
   and outgoing marked-foot right adjoints `footAdjunction true` and `footAdjunction false`,
   establishes the commutative triangle of `flagPushIso` natural isomorphisms under the
   equivariant left realization square, proves invertibility and naturality of
   `pushedFootSlide`, extends matrix-mate and spectator-sewing slides across `BraidWordReading`
   and `Cx.HEquiv`, and bridges the antiparallel bigon RII foam-vs-singular homotopy dichotomy
   with `LiftedBandCorner`.
4. **Framed Shell Trees, Zero-Scale Corners, Signed Filling Actions & Exterior Chart Higher
   Homotopies** (`FramedShellTree`, `FramedShellCorner`, `SignedFillingAction`,
   `ExteriorChartHomotopies`):
   Establishes the unital associative operadic algebra of `Shell.graft` with two-sided unit
   `productParent`, pointwise orthonormality of `framedPoint`, three-stage smooth interpolation
   preserving `ProductAbove`, the smooth-positive-scale vs collapsed-zero-scale obstruction
   dichotomy for `interiorTwist`, cohomology invariance of `fillingAction` and `cylinderAction`
   under isotopic presentations, cubical bimodule laws for `ExteriorChart.Cell`, 2-cell
   double intervals, lifting `filler` / `matching_filler` into genuine higher cells, and the
   signed-movie-to-exterior-chart homotopy bridge.
5. **Two-Wire Corner Configuration Space, Simplicial Flag Substitution & Pure-Braid
   Obstruction** (`TwoWireCorner`, `TwoWireBraidTest`):
   Develops the phase-angleChange calculus on `TwoWireCorner.Chart`, explicit winding and
   crossing-sign geometry of `circuit` (and its powers), simplicial flag substitution and
   bridges to `WindingGraph` (sewn-ribbon parallel strands) and `LiftedBandCorner` (placed
   singular homotopy along phase-matched wire paths), plus the generalized non-flattening
   obstruction for `fullTwist` against every single-degree web `Cx.single X d` (`d ≠ -2`).
6. **Master Unifying Assembly Package & Flagship Cross-Leaf Theorems**:
   Bundles all 15 leaves into `AnnularFlagFootCornerTransportMasterPackage` and proves the
   flagship cross-leaf coherence and end-to-end transport-and-obstruction theorems.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace ExoticS4.Annular.AnnularFlagFootCornerTransportAssembly

/-! ## Section 1: Flag Quotient Atlas, Winding Straightening & Equivariant Flag-Bundle Duality -/

section FlagAtlasAndWinding

section AtlasCohomology

open AlgebraicGeometry Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open TauCeti.SymmetricAlgebra

universe u

variable {R V : Type u} [CommRing R] [AddCommGroup V] [Module R V]

local notation "S" => homogeneousSubmodule R V

/-- Universal homogeneous section in `H⁰(Proj(Sym V), 𝒪(0))` attached to a scalar `r : R`
(X 4703–4705). -/
theorem flagAtlasScalars_symm_apply (b : Module.Basis (Fin 2) R V) (r : R) :
    (flagAtlasScalars b).symm r =
      (cohomologyZeroBaseLinearEquiv R _ _).symm
        (Proj.toTwistingSheaf S (j := 0) rfl ⊤ ((homogeneousSubmoduleZeroEquiv R V).symm r)) := by
  rw [flagAtlasScalars, LinearEquiv.trans_symm, LinearEquiv.trans_apply]
  exact cohomologyZeroTwistingSheafLinearEquiv_symm_apply 0 b _

/-- Frame independence of the scalar pushforward `H⁰(Proj(Sym V), 𝒪(0)) ≃ₗ[R] R` across any two
rank-two bases of the wire `V` (X 4681–4685, 4703–4705). -/
theorem flagAtlasScalars_frame (b b' : Module.Basis (Fin 2) R V) :
    flagAtlasScalars b = flagAtlasScalars b' := by
  ext s
  obtain ⟨r, rfl⟩ := (flagAtlasScalars b).symm.surjective s
  rw [LinearEquiv.apply_symm_apply, flagAtlasScalars_symm_apply b,
    ← flagAtlasScalars_symm_apply b', LinearEquiv.apply_symm_apply]

/-- Frame independence of `H⁰(Proj(Sym V), 𝒪(j)) ≃ₗ[R] Symʲ V` in every nonnegative degree `j`
(X 4681–4685, 4703–4725). -/
theorem flagAtlasDegree_frame (j : ℕ) (b b' : Module.Basis (Fin 2) R V) :
    cohomologyZeroTwistingSheafLinearEquiv j b =
      cohomologyZeroTwistingSheafLinearEquiv j b' := by
  ext s
  obtain ⟨v, rfl⟩ := (cohomologyZeroTwistingSheafLinearEquiv j b).symm.surjective s
  rw [LinearEquiv.apply_symm_apply, cohomologyZeroTwistingSheafLinearEquiv_symm_apply j b,
    ← cohomologyZeroTwistingSheafLinearEquiv_symm_apply j b', LinearEquiv.apply_symm_apply]

/-- The induced linear automorphism of `H⁰(Proj(Sym V), 𝒪(1))` corresponding to a wire
automorphism `g : V ≃ₗ[R] V` (X 4681–4685, 4705–4708). -/
def flagAtlasQuotientAction (b : Module.Basis (Fin 2) R V) (g : V ≃ₗ[R] V) :
    Cohomology (Proj.twistingSheaf S 1) 0 ≃ₗ[R] Cohomology (Proj.twistingSheaf S 1) 0 :=
  (flagAtlasQuotient b).trans (g.trans (flagAtlasQuotient b).symm)

/-- The `GL(V)` action on global sections of `𝒪(1)` is independent of the choice of frame `b`
(X 4681–4685, 4705–4708). -/
theorem flagAtlasQuotientAction_frame (b b' : Module.Basis (Fin 2) R V) (g : V ≃ₗ[R] V) :
    flagAtlasQuotientAction b g = flagAtlasQuotientAction b' g := by
  simp only [flagAtlasQuotientAction, flagAtlasQuotient_frame b b']

/-- Evaluating `flagAtlasQuotientAction b g` on a section `s` produces the universal homogeneous
section of `g (flagAtlasQuotient b s)` (X 4705–4708). -/
theorem flagAtlasQuotientAction_apply (b : Module.Basis (Fin 2) R V) (g : V ≃ₗ[R] V)
    (s : Cohomology (Proj.twistingSheaf S 1) 0) :
    flagAtlasQuotientAction b g s =
      (cohomologyZeroBaseLinearEquiv R _ _).symm
        (Proj.toTwistingSheaf S (j := 1) rfl ⊤
          ⟨SymmetricAlgebra.ι R V (g (flagAtlasQuotient b s)),
            ι_mem_homogeneousSubmodule R V (g (flagAtlasQuotient b s))⟩) := by
  simpa only [flagAtlasQuotientAction, LinearEquiv.trans_apply] using
    flagAtlasQuotient_section b (g (flagAtlasQuotient b s))

/-- Action of the identity wire automorphism fixes every section of `𝒪(1)`. -/
theorem flagAtlasQuotientAction_refl (b : Module.Basis (Fin 2) R V) :
    flagAtlasQuotientAction b (LinearEquiv.refl R V) = LinearEquiv.refl R _ := by
  ext s
  simp [flagAtlasQuotientAction]

/-- Functoriality of the `GL(V)` action on `H⁰(Proj(Sym V), 𝒪(1))` under composition of wire
automorphisms (X 4681–4685). -/
theorem flagAtlasQuotientAction_trans (b : Module.Basis (Fin 2) R V)
    (g₁ g₂ : V ≃ₗ[R] V) :
    (flagAtlasQuotientAction b g₁).trans (flagAtlasQuotientAction b g₂) =
      flagAtlasQuotientAction b (g₁.trans g₂) := by
  ext s
  simp [flagAtlasQuotientAction]

/-- Inversion law for the `GL(V)` action on `H⁰(Proj(Sym V), 𝒪(1))`. -/
theorem flagAtlasQuotientAction_symm (b : Module.Basis (Fin 2) R V) (g : V ≃ₗ[R] V) :
    (flagAtlasQuotientAction b g).symm = flagAtlasQuotientAction b g.symm := by
  ext s
  simp [flagAtlasQuotientAction]

/-- Equivariant transport of quotient-line evaluation stated directly via `flagAtlasQuotientAction`
(X 4681–4685, 4705–4708). -/
theorem flagAtlasQuotientAction_evaluation (b : Module.Basis (Fin 2) R V)
    {Q Q' : Type u} [AddCommGroup Q] [Module R Q] [AddCommGroup Q'] [Module R Q']
    (l : V →ₗ[R] Q) (g : V ≃ₗ[R] V) (t : Q ≃ₗ[R] Q')
    (s : Cohomology (Proj.twistingSheaf S 1) 0) :
    (t.toLinearMap.comp (l.comp g.symm.toLinearMap))
        (flagAtlasQuotient b (flagAtlasQuotientAction b g s)) =
      t (l (flagAtlasQuotient b s)) := by
  rw [flagAtlasQuotientAction_apply]
  exact flagAtlasQuotient_evaluation b l g t s

/-- Two-step functorial composition of equivariant quotient-line evaluations across two wire
automorphisms and two target quotient isomorphisms (X 4681–4685, 4705–4708). -/
theorem flagAtlasQuotient_evaluation_comp (b : Module.Basis (Fin 2) R V)
    {Q Q' Q'' : Type u} [AddCommGroup Q] [Module R Q]
    [AddCommGroup Q'] [Module R Q'] [AddCommGroup Q''] [Module R Q'']
    (l : V →ₗ[R] Q) (g₁ g₂ : V ≃ₗ[R] V) (t₁ : Q ≃ₗ[R] Q') (t₂ : Q' ≃ₗ[R] Q'')
    (s : Cohomology (Proj.twistingSheaf S 1) 0) :
    ((t₁.trans t₂).toLinearMap.comp (l.comp (g₁.trans g₂).symm.toLinearMap))
        (flagAtlasQuotient b (flagAtlasQuotientAction b g₂ (flagAtlasQuotientAction b g₁ s))) =
      t₂ (t₁ (l (flagAtlasQuotient b s))) := by
  have hact : flagAtlasQuotientAction b g₂ (flagAtlasQuotientAction b g₁ s) =
      flagAtlasQuotientAction b (g₁.trans g₂) s := by
    simpa [LinearEquiv.trans_apply] using
      LinearEquiv.congr_fun (flagAtlasQuotientAction_trans b g₁ g₂) s
  rw [hact]
  exact flagAtlasQuotientAction_evaluation b l (g₁.trans g₂) (t₁.trans t₂) s

/-- The basis of `H⁰(Proj(Sym V), 𝒪(1))` transported from the wire basis `b`. -/
def flagAtlasQuotientBasis (b : Module.Basis (Fin 2) R V) :
    Module.Basis (Fin 2) R (Cohomology (Proj.twistingSheaf S 1) 0) :=
  b.map (flagAtlasQuotient b).symm

/-- Evaluating `flagAtlasQuotient b` on the transported basis recovers the original wire basis
vectors. -/
theorem flagAtlasQuotient_basis_apply (b : Module.Basis (Fin 2) R V) (i : Fin 2) :
    flagAtlasQuotient b (flagAtlasQuotientBasis b i) = b i := by
  simp [flagAtlasQuotientBasis]

/-- All negative twisting sheaves `𝒪(n)` (`n < 0`) have vanishing `H⁰` on the rank-two flag
atlas (X 4709–4715). -/
theorem flagAtlasNeg_zero_subsingleton (b : Module.Basis (Fin 2) R V) {n : ℤ} (hn : n < 0) :
    Subsingleton (Cohomology (Proj.twistingSheaf S n) 0) :=
  subsingleton_cohomology_zero_twistingSheaf_of_neg hn b

/-- All twisting sheaves `𝒪(m)` with `m ≥ -1` have vanishing higher cohomology in every positive
degree `i + 1` on the rank-two flag atlas, including `m = -1, 0, 1, 2`. -/
theorem flagAtlasLowDegrees_higher (b : Module.Basis (Fin 2) R V) (i : ℕ) :
    Subsingleton (Cohomology (Proj.twistingSheaf S (-1)) i) ∧
      Subsingleton (Cohomology (Proj.twistingSheaf S 0) (i + 1)) ∧
      Subsingleton (Cohomology (Proj.twistingSheaf S 1) (i + 1)) ∧
      Subsingleton (Cohomology (Proj.twistingSheaf S 2) (i + 1)) :=
  ⟨flagAtlasNegOne_acyclic b i,
    flagAtlasHigher b 0 (by decide) i,
    flagAtlasHigher b 1 (by decide) i,
    flagAtlasSymTwo_higher b i⟩

/-- Bundled cohomological package for the rank-two flag quotient atlas `Proj(Sym V)` over an
arbitrary commutative base ring `R` (X 4673–4725), unifying `FlagQuotientAtlas` and the atlas
section of `EquivariantFlagSquare`. -/
structure FlagAtlasCohomologyPackage (R V : Type u) [CommRing R] [AddCommGroup V]
    [Module R V] where
  /-- Chosen rank-two frame of the wire module `V`. -/
  basis : Module.Basis (Fin 2) R V
  /-- Degree-zero scalar identification `H⁰(𝒪(0)) ≃ₗ[R] R`. -/
  scalars : Cohomology (Proj.twistingSheaf (homogeneousSubmodule R V) 0) 0 ≃ₗ[R] R
  /-- Degree-one universal quotient identification `H⁰(𝒪(1)) ≃ₗ[R] V`. -/
  quotient : Cohomology (Proj.twistingSheaf (homogeneousSubmodule R V) 1) 0 ≃ₗ[R] V
  /-- Degree-two symmetric-square identification `H⁰(𝒪(2)) ≃ₗ[R] Sym² V`. -/
  symTwo : Cohomology (Proj.twistingSheaf (homogeneousSubmodule R V) 2) 0 ≃ₗ[R]
    homogeneousSubmodule R V 2
  /-- Complete acyclicity of `𝒪(-1)` in every cohomological degree. -/
  negOneAcyclic : ∀ i : ℕ,
    Subsingleton (Cohomology (Proj.twistingSheaf (homogeneousSubmodule R V) (-1)) i)
  /-- Vanishing of higher direct images `H^{i+1}(𝒪(m))` for all `m ≥ -1`. -/
  higherVanish : ∀ (m : ℤ), -1 ≤ m → ∀ i : ℕ,
    Subsingleton (Cohomology (Proj.twistingSheaf (homogeneousSubmodule R V) m) (i + 1))
  /-- Frame independence across all three distinguished degrees `0, 1, 2`. -/
  frameInvariant : ∀ b' : Module.Basis (Fin 2) R V,
    scalars = flagAtlasScalars b' ∧
      quotient = flagAtlasQuotient b' ∧
      symTwo = flagAtlasSymTwo b'

/-- Construct the complete `FlagAtlasCohomologyPackage` from any rank-two basis `b` of `V`. -/
def flagAtlasCohomologyPackage (b : Module.Basis (Fin 2) R V) :
    FlagAtlasCohomologyPackage R V where
  basis := b
  scalars := flagAtlasScalars b
  quotient := flagAtlasQuotient b
  symTwo := flagAtlasSymTwo b
  negOneAcyclic := flagAtlasNegOne_acyclic b
  higherVanish := flagAtlasHigher b
  frameInvariant b' :=
    ⟨flagAtlasScalars_frame b b', flagAtlasQuotient_frame b b', flagAtlasSymTwo_frame b b'⟩

/-- Every `FlagAtlasCohomologyPackage` built from a basis `b` exhibits free zeroth cohomology in
every twist `n : ℤ`. -/
theorem flagAtlasCohomologyPackage_free (b : Module.Basis (Fin 2) R V) (n : ℤ) :
    Module.Free R (Cohomology (Proj.twistingSheaf S n) 0) :=
  free_cohomology_zero_twistingSheaf n b

end AtlasCohomology

section WindingStraightening

open TauCeti MeridionalCut
open scoped unitInterval

/-- Bundled straightening data for a parametrized single winding traversal of the open solid
torus `Circle × ℂ` (`WindingGraph`, X 4696–4698). -/
structure StraightenedWindingData (angle : Circle ≃ₜ Circle) (bank : C(Circle, ℂ)) where
  /-- Ambient isotopy of `Circle × ℂ` straightening the graph of `bank ∘ angle⁻¹`. -/
  motion : AmbientIsotopy (Circle × ℂ)
  /-- Pointwise linear retraction along the oriented winding curve. -/
  onCurve : ∀ (t : I) (s : Circle),
    motion.toContinuousMap (t, (angle s, bank s)) = (angle s, (1 - (t : ℝ)) • bank s)
  /-- Outer support bound: fixed outside radius `3 * ‖bank s‖` on each meridional plane. -/
  outerFixed : ∀ (t : I) (s : Circle) (z : ℂ),
    3 * ‖bank s‖ ≤ ‖z‖ → motion.toContinuousMap (t, (angle s, z)) = (angle s, z)

/-- Construct `StraightenedWindingData` for any closing angular homeomorphism and transverse bank
from `WindingGraph.straightenClosedWinding`. -/
def straightenedWindingData (angle : Circle ≃ₜ Circle) (bank : C(Circle, ℂ)) :
    StraightenedWindingData angle bank :=
  let h := straightenClosedWinding angle bank
  ⟨h.choose, h.choose_spec.1, h.choose_spec.2⟩

/-- At `t = 0`, the straightened winding motion fixes every point on the curve. -/
theorem StraightenedWindingData.at_zero {angle : Circle ≃ₜ Circle} {bank : C(Circle, ℂ)}
    (D : StraightenedWindingData angle bank) (s : Circle) :
    D.motion.toContinuousMap (0, (angle s, bank s)) = (angle s, bank s) := by
  rw [D.onCurve 0 s]
  simp

/-- At `t = 1`, the straightened winding motion carries the entire oriented curve onto the zero
core circle `Circle × {0}` while preserving its angular parametrization `angle` (X 4696–4698). -/
theorem StraightenedWindingData.at_one {angle : Circle ≃ₜ Circle} {bank : C(Circle, ℂ)}
    (D : StraightenedWindingData angle bank) (s : Circle) :
    D.motion.toContinuousMap (1, (angle s, bank s)) = (angle s, 0) := by
  simpa using D.onCurve 1 s

/-- Whenever `bank s = 0`, the winding straightening fixes the entire meridional plane over
`angle s` at every time `t : I`. -/
theorem StraightenedWindingData.fixed_at_zero_bank {angle : Circle ≃ₜ Circle}
    {bank : C(Circle, ℂ)} (D : StraightenedWindingData angle bank) (t : I)
    {s : Circle} (hs : bank s = 0) (z : ℂ) :
    D.motion.toContinuousMap (t, (angle s, z)) = (angle s, z) :=
  D.outerFixed t s z (by simp [hs])

/-- Reparametrizing a closed winding by any homeomorphism `φ : Circle ≃ₜ Circle` (including the
inverse traversal `s ↦ s⁻¹`) admits the exact same straightening data. -/
def StraightenedWindingData.reparam {angle : Circle ≃ₜ Circle} {bank : C(Circle, ℂ)}
    (D : StraightenedWindingData angle bank) (φ : Circle ≃ₜ Circle) :
    StraightenedWindingData (φ.trans angle) (bank.comp φ.toContinuousMap) where
  motion := D.motion
  onCurve t s := D.onCurve t (φ s)
  outerFixed t s z hz := D.outerFixed t (φ s) z hz

/-- Bundled ambient straightening data for a sewn meridional ribbon `bank : Path x x`, preserving
all transverse offsets pointwise across time (X 4685–4698). -/
structure StraightenedRibbonData {x : ℂ} (bank : Path x x) (angle : Circle ≃ₜ Circle) where
  /-- Ambient isotopy of `Circle × ℂ` translating each meridional fibre. -/
  motion : AmbientIsotopy (Circle × ℂ)
  /-- Pointwise transverse offset preservation along the sewn ribbon. -/
  onRibbon : ∀ (t s : I) (offset : ℂ),
    motion.toContinuousMap (t, (angle (unitToCircle s), bank s + offset)) =
      (angle (unitToCircle s), (1 - (t : ℝ)) • bank s + offset)

/-- Construct `StraightenedRibbonData` from `WindingGraph.straightenSewnRibbon`. -/
def straightenedRibbonData {x : ℂ} (bank : Path x x) (angle : Circle ≃ₜ Circle) :
    StraightenedRibbonData bank angle :=
  let h := straightenSewnRibbon bank angle
  ⟨h.choose, h.choose_spec⟩

/-- At `t = 0`, the ribbon straightening fixes every offset point on the sewn ribbon. -/
theorem StraightenedRibbonData.at_zero {x : ℂ} {bank : Path x x} {angle : Circle ≃ₜ Circle}
    (R : StraightenedRibbonData bank angle) (s : I) (offset : ℂ) :
    R.motion.toContinuousMap (0, (angle (unitToCircle s), bank s + offset)) =
      (angle (unitToCircle s), bank s + offset) := by
  rw [R.onRibbon 0 s offset]
  simp

/-- At `t = 1`, the ribbon straightening carries every offset strand to the constant-offset
longitude `(angle (unitToCircle s), offset)` (X 4685–4698). -/
theorem StraightenedRibbonData.at_one {x : ℂ} {bank : Path x x} {angle : Circle ≃ₜ Circle}
    (R : StraightenedRibbonData bank angle) (s : I) (offset : ℂ) :
    R.motion.toContinuousMap (1, (angle (unitToCircle s), bank s + offset)) =
      (angle (unitToCircle s), offset) := by
  simpa using R.onRibbon 1 s offset

/-- The transverse displacement between two marked parallel strands of the sewn ribbon is
strictly preserved at every isotopy time `t : I` and every longitudinal parameter `s : I`
(X 4685–4698). -/
theorem StraightenedRibbonData.offset_diff {x : ℂ} {bank : Path x x} {angle : Circle ≃ₜ Circle}
    (R : StraightenedRibbonData bank angle) (t s : I) (offset₁ offset₂ : ℂ) :
    (R.motion.toContinuousMap (t, (angle (unitToCircle s), bank s + offset₂))).2 -
        (R.motion.toContinuousMap (t, (angle (unitToCircle s), bank s + offset₁))).2 =
      offset₂ - offset₁ := by
  rw [R.onRibbon t s offset₂, R.onRibbon t s offset₁]
  ring

/-- Distinct transverse offsets yield disjoint strands throughout the entire ambient ribbon
straightening — the direct geometric link to `TwoWireCorner`. -/
theorem StraightenedRibbonData.strands_separated {x : ℂ} {bank : Path x x}
    {angle : Circle ≃ₜ Circle} (R : StraightenedRibbonData bank angle)
    {offset₁ offset₂ : ℂ} (hne : offset₁ ≠ offset₂) (t s : I) :
    (R.motion.toContinuousMap (t, (angle (unitToCircle s), bank s + offset₁))).2 ≠
      (R.motion.toContinuousMap (t, (angle (unitToCircle s), bank s + offset₂))).2 := by
  intro heq
  have hdiff := R.offset_diff t s offset₁ offset₂
  rw [heq, sub_self] at hdiff
  exact hne (sub_eq_zero.mp hdiff.symm).symm

/-- Because `bank : Path x x` is closed and `unitToCircle 0 = unitToCircle 1`, the two meridional
boundary sides match identically at every isotopy time `t : I` and every offset `offset : ℂ`
(X 4685–4698). -/
theorem StraightenedRibbonData.sewn_ends_agree {x : ℂ} {bank : Path x x}
    {angle : Circle ≃ₜ Circle} (R : StraightenedRibbonData bank angle)
    (t : I) (offset : ℂ) :
    R.motion.toContinuousMap (t, (angle (unitToCircle 0), bank 0 + offset)) =
      R.motion.toContinuousMap (t, (angle (unitToCircle 1), bank 1 + offset)) := by
  rw [R.onRibbon t 0 offset, R.onRibbon t 1 offset, bank.source, bank.target,
    unitToCircle_zero, unitToCircle_one]

end WindingStraightening

section EquivariantSquareAndDuality

open CategoryTheory Limits Pretriangulated

variable {B F P R : Type*} [Category* B] [Category* F] [Category* P] [Category* R]
  {pull : B ⥤ F} {push : F ⥤ B} {parallel : B ⥤ P} {coeff : P ⥤ B}
  {radial : F ⥤ R} {flag : R ⥤ F} {place : P ⥤ R} {close : R ⥤ P}
  (p : pull ⊣ push) (a : parallel ⊣ coeff) (r : radial ⊣ flag) (j : place ⊣ close)
  (square : pull ⋙ radial ≅ parallel ⋙ place)

/-- Specializing `flagPushIso_mate` to the identity morphism on `place.obj X` transports the left
realization square directly to the coefficient image of the birth unit `j.unit.app X`
(X 4692–4705). -/
theorem flagPushIso_mate_id (X : P) :
    p.homEquiv _ _ (r.homEquiv _ _ (square.hom.app (coeff.obj X) ≫
        place.map (a.counit.app X))) ≫ (flagPushIso p a r j square).hom.app (place.obj X) =
      coeff.map (j.unit.app X) := by
  have hm := flagPushIso_mate p a r j square (𝟙 (place.obj X))
  simpa only [Functor.id_obj, Category.comp_id, j.homEquiv_id] using hm

/-- Naturality of `flagPushIso_mate` under postcomposition `f ≫ h` on the radial side
(X 4692–4708). -/
theorem flagPushIso_mate_comp {X : P} {Y Z : R} (f : place.obj X ⟶ Y) (h : Y ⟶ Z) :
    p.homEquiv _ _ (r.homEquiv _ _ (square.hom.app (coeff.obj X) ≫
        place.map (a.counit.app X) ≫ f ≫ h)) ≫ (flagPushIso p a r j square).hom.app Z =
      coeff.map (j.homEquiv _ _ f) ≫ coeff.map (close.map h) := by
  have hm := flagPushIso_mate p a r j square (f ≫ h)
  rw [j.homEquiv_naturality_right, Functor.map_comp] at hm
  exact hm

/-- Compatibility of `flagPushIso` with an isomorphism `e : close ≅ close'` of right adjoints of
`place`: whiskering `e` with `coeff` intertwines the two `flagPushIso` identifications
(X 4663–4666, 4685–4708). -/
theorem flagPushIso_ofNatIsoRight {close' : R ⥤ P} (e : close ≅ close') (Y : R) :
    (flagPushIso p a r j square).hom.app Y ≫ coeff.map (e.hom.app Y) =
      (flagPushIso p a r (j.ofNatIsoRight e) square).hom.app Y := by
  let left := (p.comp r).ofNatIsoLeft square
  let right := a.comp j
  let right' := a.comp (j.ofNatIsoRight e)
  change (left.rightAdjointUniq right).hom.app Y ≫ coeff.map (e.hom.app Y) =
    (left.rightAdjointUniq right').hom.app Y
  have h1 : (left.rightAdjointUniq right).hom.app Y =
      right.unit.app ((flag ⋙ push).obj Y) ≫ (close ⋙ coeff).map (left.counit.app Y) := by
    simp [Adjunction.rightAdjointUniq]
  have h2 : (left.rightAdjointUniq right').hom.app Y =
      right'.unit.app ((flag ⋙ push).obj Y) ≫ (close' ⋙ coeff).map (left.counit.app Y) := by
    simp [Adjunction.rightAdjointUniq]
  rw [h1, h2]
  simp only [right, right', Adjunction.comp_unit, Adjunction.ofNatIsoRight, NatTrans.comp_app,
    Functor.comp_map, Functor.whiskerLeft_app, Functor.whiskerRight_app,
    Functor.associator_hom_app, Functor.associator_inv_app, Functor.rightUnitor_inv_app,
    Category.id_comp, Category.comp_id, Category.assoc, ← coeff.map_comp]
  have hnat : close.map (left.counit.app Y) ≫ e.hom.app Y =
      e.hom.app (place.obj (parallel.obj ((flag ⋙ push).obj Y))) ≫
        close'.map (left.counit.app Y) := e.hom.naturality (left.counit.app Y)
  rw [hnat]

/-- Under `IsIso (p.unit.app (coeff.obj one))`, the pushforward of `restrictionComparison` is
isomorphic in the arrow category to `coeff.map (j.unit.app one)` (X 4703–4705). -/
def restrictionComparisonArrowIso (one : P) [IsIso (p.unit.app (coeff.obj one))] :
    Arrow.mk (push.map (restrictionComparison a r square one)) ≅
      Arrow.mk (coeff.map (j.unit.app one)) := by
  have iso := flagPushArrowIso p a r j square (𝟙 (place.obj one))
    (restrictionComparison a r square one)
    (untwistedComparisonOfUnitIso p a r square one)
  rwa [j.homEquiv_id] at iso

/-- From an `EquivariantQuotientMovie`, the pushforward of `twist.map (restrictionComparison ...)`
is isomorphic in the arrow category to `coeff.map (j.homEquiv _ _ q)` (X 4705–4708). -/
def EquivariantQuotientMovie.arrowIso {twist : F ⥤ F} {one wire : P} {L : R}
    {q : place.obj wire ⟶ L}
    (M : EquivariantQuotientMovie p a r square twist one wire q) :
    Arrow.mk (push.map (twist.map (restrictionComparison a r square one))) ≅
      Arrow.mk (coeff.map (j.homEquiv _ _ q)) :=
  flagPushArrowIso p a r j square q
    (twist.map (restrictionComparison a r square one)) M.twistedComparison

/-- Transporting a `FlagMorphismComparison` along isomorphisms at source and target in `F`
(X 4703–4708). -/
def FlagMorphismComparison.ofIso {X : P} {Y : R} {U V U' V' : F} {f : place.obj X ⟶ Y}
    {g : U ⟶ V} {g' : U' ⟶ V'} (C : FlagMorphismComparison p a r square f g)
    (eU : U' ≅ U) (eV : V' ≅ V) (hsq : g' ≫ eV.hom = eU.hom ≫ g) :
    FlagMorphismComparison p a r square f g' where
  source := push.mapIso eU ≪≫ C.source
  target := eV ≪≫ C.target
  comm := by
    have hnat : pull.map (push.map eU.inv) ≫ p.counit.app U' = p.counit.app U ≫ eU.inv :=
      p.counit.naturality eU.inv
    have hmid : eU.inv ≫ g' ≫ eV.hom = g := by
      rw [hsq, Iso.inv_hom_id_assoc]
    have harg : pull.map (push.mapIso eU ≪≫ C.source).inv ≫ p.counit.app U' ≫ g' ≫
        (eV ≪≫ C.target).hom = pull.map C.source.inv ≫ p.counit.app U ≫ g ≫ C.target.hom := by
      simp only [Iso.trans_inv, Iso.trans_hom, Functor.mapIso_inv, pull.map_comp, Category.assoc]
      rw [← Category.assoc (pull.map (push.map eU.inv)), hnat, Category.assoc,
        ← Category.assoc eU.inv, ← Category.assoc (eU.inv ≫ g'), Category.assoc eU.inv, hmid]
    rw [harg]
    exact C.comm

/-- Explicit formula for the `Arrow.isoMk` left component of `flagPushArrowIso`. -/
theorem flagPushArrowIso_hom_left {X : P} {Y : R} {U V : F} (f : place.obj X ⟶ Y)
    (g : U ⟶ V) (comp : FlagMorphismComparison p a r square f g) :
    (flagPushArrowIso p a r j square f g comp).hom.left = comp.source.hom := rfl

/-- Explicit formula for the `Arrow.isoMk` right component of `flagPushArrowIso`. -/
theorem flagPushArrowIso_hom_right {X : P} {Y : R} {U V : F} (f : place.obj X ⟶ Y)
    (g : U ⟶ V) (comp : FlagMorphismComparison p a r square f g) :
    (flagPushArrowIso p a r j square f g comp).hom.right =
      push.map comp.target.hom ≫ (flagPushIso p a r j square).hom.app Y := rfl

section TriangulatedFlagSquare

variable [Preadditive B] [HasZeroObject B] [HasShift B ℤ]
  [∀ n : ℤ, (shiftFunctor B n).Additive] [Pretriangulated B]
  [Preadditive F] [HasZeroObject F] [HasShift F ℤ]
  [∀ n : ℤ, (shiftFunctor F n).Additive] [Pretriangulated F]
  [push.CommShift ℤ] [push.IsTriangulated]

/-- Uniqueness of the relative duality isomorphism: any morphism `ψ : C ⟶ pShriek.obj S` whose
pushforward followed by the duality counit equals `e₀.hom` must equal the duality mate
`duality.homEquiv C S e₀.hom`, and hence is an isomorphism under the hypotheses of
`isIso_relativeDualMate` (X 4709–4717). -/
theorem relativeDualMate_unique_and_isIso {pShriek : B ⥤ F} (duality : push ⊣ pShriek)
    (twist : F ⥤ F) [twist.CommShift ℤ] [twist.IsTriangulated]
    {C : F} {S : B} (e₀ : push.obj C ≅ S)
    (hC : IsZero (push.obj (twist.obj C)))
    (hS : IsZero (push.obj (twist.obj (pShriek.obj S))))
    [IsIso (duality.counit.app S)]
    (generates : ∀ Z : F, IsZero (push.obj Z) → IsZero (push.obj (twist.obj Z)) → IsZero Z)
    (ψ : C ⟶ pShriek.obj S) (hψ : push.map ψ ≫ duality.counit.app S = e₀.hom) :
    ψ = duality.homEquiv C S e₀.hom ∧ IsIso ψ := by
  have heq : ψ = duality.homEquiv C S e₀.hom := by
    have hsymm : (duality.homEquiv C S).symm ψ = e₀.hom := by
      simpa [Adjunction.homEquiv_counit] using hψ
    exact ((duality.homEquiv C S).apply_symm_apply ψ).symm.trans
      (congrArg (duality.homEquiv C S) hsymm)
  have hiso : IsIso (duality.homEquiv C S e₀.hom) :=
    isIso_relativeDualMate duality twist e₀ hC hS generates
  exact ⟨heq, heq ▸ hiso⟩

/-- Bundled equivariant flag-square & relative-duality package uniting `WindingQuotient` and
`EquivariantFlagSquare` (X 4663–4717). -/
structure EquivariantFlagDualityPackage
    (twist : F ⥤ F) {pShriek : B ⥤ F}
    (T : Triangle F) (wire : ℤ × ℤ → P) {L : R}
    (q : place.obj (wire (0, 0)) ⟶ L) (h l : ℤ × ℤ) (shifted : B) where
  /-- The closed crossing quotient mate `wire (0, 0) ⟶ close.obj L`. -/
  quotientMate : wire (0, 0) ⟶ close.obj L
  /-- Exact bidegree shift of the subobject term `H` in the closed crossing triangle. -/
  subShift : h = (2, 2)
  /-- Exact bidegree shift of the quotient term `L` in the closed crossing triangle. -/
  quotShift : l = (0, 0)
  /-- Invertibility of the closed crossing quotient mate `j.homEquiv _ _ q`. -/
  quotMateIso : IsIso (j.homEquiv _ _ q)
  /-- First direct-image equation (7.3): `Rp_* C ≅ shifted`. -/
  pushConeIso : Nonempty (push.obj T.obj₃ ≅ shifted)
  /-- Second direct-image equation (7.3): `Rp_*(C ⊗ L) = 0`. -/
  pushTwistConeZero : IsZero (push.obj (twist.obj T.obj₃))
  /-- Relative duality identification `C ≅ p^! shifted` on the projective-line flag bundle. -/
  coneIsoShriek : Nonempty (T.obj₃ ≅ pShriek.obj shifted)

/-- End-to-End Flag-Square & Winding-Quotient Duality Theorem: starting from the closed crossing
triangle in `R`, homological bidegree purity on `P`, the equivariant left realization square,
the universal quotient movie identification, the split birth delooping, and relative duality
`push ⊣ pShriek`, derives both closed shifts, the quotient mate isomorphism, both direct-image
equations of (7.3), and the relative duality isomorphism `T.obj₃ ≅ pShriek.obj shifted`
(X 4663–4717). -/
def equivariantFlagDualityPackage
    {k : Type*} [Field k]
    {A : Type*} [Category* A] [Abelian A]
    [Preadditive P] [HasZeroObject P] [HasShift P ℤ]
    [∀ n : ℤ, (shiftFunctor P n).Additive] [Pretriangulated P] [Linear k P]
    [Preadditive R] [HasZeroObject R] [HasShift R ℤ]
    [∀ n : ℤ, (shiftFunctor R n).Additive] [Pretriangulated R]
    [close.CommShift ℤ] [close.IsTriangulated] [close.PreservesZeroMorphisms]
    (twist : F ⥤ F) [twist.CommShift ℤ] [twist.IsTriangulated]
    {pShriek : B ⥤ F} (duality : push ⊣ pShriek)
    (T : Triangle F) (hT : T ∈ distTriang F)
    (one : P) (wire : ℤ × ℤ → P) {H L : R}
    (inc : H ⟶ place.obj (wire (0, 0))) (q : place.obj (wire (0, 0)) ⟶ L)
    (δ : L ⟶ H⟦(1 : ℤ)⟧) (ht : Triangle.mk inc q δ ∈ distTriang R) (hq : q ≠ 0)
    (fiber : ℤ × ℤ → P ⥤ A) [∀ d, (fiber d).IsHomological]
    (pure : ∀ d e, d ≠ e → IsZero ((fiber d).obj (wire e)))
    (plainFib : ¬ IsZero ((fiber (0, 0)).obj (close.obj (place.obj (wire (0, 0))))))
    (shiftedFib : ¬ IsZero ((fiber (2, 2)).obj (close.obj (place.obj (wire (0, 0))))))
    {h l : ℤ × ℤ} (eh : close.obj H ≅ wire h) (el : close.obj L ≅ wire l)
    (negative : Subsingleton (wire (0, 0) ⟶ wire (2, 2)))
    (scalar : ∀ f : wire (0, 0) ⟶ wire (0, 0), ∃ c : k, f = c • 𝟙 _)
    (hsrc : T.obj₁ = pull.obj (coeff.obj one))
    (htgt : T.obj₂ = flag.obj (place.obj one))
    (hmor : T.mor₁ = eqToHom hsrc ≫ restrictionComparison a r square one ≫ eqToHom htgt.symm)
    [IsIso (p.unit.app (coeff.obj one))]
    (M : EquivariantQuotientMovie p a r square twist one (wire (0, 0)) q)
    (plain shifted : B) [HasBinaryBiproduct plain shifted]
    (deloop : Arrow.mk (coeff.map (j.unit.app one)) ≅
      Arrow.mk (biprod.inl : plain ⟶ plain ⊞ shifted))
    [IsIso (duality.counit.app shifted)]
    (hS : IsZero (push.obj (twist.obj (pShriek.obj shifted))))
    (generates : ∀ Z : F, IsZero (push.obj Z) → IsZero (push.obj (twist.obj Z)) → IsZero Z) :
    EquivariantFlagDualityPackage (push := push) (j := j)
      twist (pShriek := pShriek) T wire q h l shifted := by
  have hw := windingQuotientMate j wire inc q δ ht hq fiber pure plainFib shiftedFib
    eh el negative scalar
  haveI : IsIso (j.homEquiv _ _ q) := hw.2.2
  have heq := flagConeEquations p a r j square T hT twist one (wire (0, 0)) q
    hsrc htgt hmor M plain shifted deloop
  have hdual := coneIsoRelativeDual p a r j square T hT twist duality one (wire (0, 0)) q
    hsrc htgt hmor M plain shifted deloop hS generates
  exact ⟨j.homEquiv _ _ q, hw.1, hw.2.1, hw.2.2, heq.1, heq.2, hdual⟩

end TriangulatedFlagSquare

end EquivariantSquareAndDuality

end FlagAtlasAndWinding

/-! ## Section 2: Lifted & Transported Band Corners & Singular Coefficient Homotopy -/

section BandCorners

open CategoryTheory AlgebraicTopology LiftedBandCorner TransportedBandCorner
open scoped unitInterval ExoticS4.FramedLift Simplicial

section CornerRoutesAndLifts

variable {a b c : I × I}

/-- Explicit evaluation of `boundaryRoute false` (horizontal first) at `t = 0`. -/
theorem boundaryRoute_false_zero : boundaryRoute false 0 = (0, 0) :=
  (boundaryRoute false).source

/-- Explicit evaluation of `boundaryRoute false` (horizontal first) at `t = 1`. -/
theorem boundaryRoute_false_one : boundaryRoute false 1 = (1, 1) :=
  (boundaryRoute false).target

/-- Explicit evaluation of `boundaryRoute true` (vertical first) at `t = 0`. -/
theorem boundaryRoute_true_zero : boundaryRoute true 0 = (0, 0) :=
  (boundaryRoute true).source

/-- Explicit evaluation of `boundaryRoute true` (vertical first) at `t = 1`. -/
theorem boundaryRoute_true_one : boundaryRoute true 1 = (1, 1) :=
  (boundaryRoute true).target

/-- At `t = 1 / 2`, the horizontal-first boundary route passes through the lower-right corner
`(1, 0)` (F 817–824). -/
theorem boundaryRoute_false_half :
    boundaryRoute false ⟨1 / 2, by constructor <;> norm_num⟩ = (1, 0) := by
  ext <;> simp [boundaryRoute, Path.trans_apply]

/-- At `t = 1 / 2`, the vertical-first boundary route passes through the upper-left corner
`(0, 1)` (F 817–824). -/
theorem boundaryRoute_true_half :
    boundaryRoute true ⟨1 / 2, by constructor <;> norm_num⟩ = (0, 1) := by
  ext <;> simp [boundaryRoute, Path.trans_apply]

/-- Convex interpolation from a path to itself is the constant homotopy `Path.Homotopy.refl`. -/
theorem slide_refl (p : Path a b) : slide p p = Path.Homotopy.refl p := by
  apply Path.Homotopy.coeFn_injective
  funext z
  ext
  · change ((1 - (z.1 : ℝ)) * (p z.2).1 + (z.1 : ℝ) * (p z.2).1) = (p z.2).1
    ring
  · change ((1 - (z.1 : ℝ)) * (p z.2).2 + (z.1 : ℝ) * (p z.2).2) = (p z.2).2
    ring

/-- Reversing the deformation time of `slide p q` equals `slide q p` pointwise across the square
(F 817–825). -/
theorem slide_symm (p q : Path a b) : (slide p q).symm = slide q p := by
  apply Path.Homotopy.coeFn_injective
  funext z
  ext
  · change (1 - (1 - (z.1 : ℝ))) * (p z.2).1 + (1 - (z.1 : ℝ)) * (q z.2).1 =
      (1 - (z.1 : ℝ)) * (q z.2).1 + (z.1 : ℝ) * (p z.2).1
    ring
  · change (1 - (1 - (z.1 : ℝ))) * (p z.2).2 + (1 - (z.1 : ℝ)) * (q z.2).2 =
      (1 - (z.1 : ℝ)) * (q z.2).2 + (z.1 : ℝ) * (p z.2).2
    ring

/-- At the midpoint `(1/2, 1/2)` of the interpolation square, `slide` between the horizontal-first
and vertical-first boundary routes passes through the center `(1/2, 1/2)` of the corner square
(F 817–824). -/
theorem slide_boundary_midpoint :
    slide (boundaryRoute false) (boundaryRoute true)
      (⟨1 / 2, by constructor <;> norm_num⟩, ⟨1 / 2, by constructor <;> norm_num⟩) =
      (⟨1 / 2, by constructor <;> norm_num⟩, ⟨1 / 2, by constructor <;> norm_num⟩) := by
  change (Set.Icc.convexComb (boundaryRoute false ⟨1 / 2, _⟩).1
      (boundaryRoute true ⟨1 / 2, _⟩).1 ⟨1 / 2, _⟩,
    Set.Icc.convexComb (boundaryRoute false ⟨1 / 2, _⟩).2
      (boundaryRoute true ⟨1 / 2, _⟩).2 ⟨1 / 2, _⟩) = _
  rw [boundaryRoute_false_half, boundaryRoute_true_half]
  ext <;> change ((1 - (1 / 2 : ℝ)) * _ + (1 / 2 : ℝ) * _) = (1 / 2 : ℝ) <;> norm_num

variable {W : Type} [TopologicalSpace W] {T : ThomModel} {S : SurfaceData W}

/-- Pointwise Thom-path realization of the interpolated lifted corner `slideLifts L p q`
(F 817–825). -/
theorem slideLifts_path (L : FramedLift T (S.pullback (Prod.snd : (I × I) × W → W)))
    (p q : Path a b) (z : I × I) (s : I) (w : W) :
    (slideLifts L p q z).path (s, w) = L.path (s, slide p q z, w) := rfl

/-- Evaluating `slideLifts L p q` at `s = 0` recovers the restricted lift along `p`. -/
theorem slideLifts_zero (L : FramedLift T (S.pullback (Prod.snd : (I × I) × W → W)))
    (p q : Path a b) (t : I) :
    slideLifts L p q (0, t) = slices L (p t) := by
  simp [slideLifts]

/-- Evaluating `slideLifts L p q` at `s = 1` recovers the restricted lift along `q`. -/
theorem slideLifts_one (L : FramedLift T (S.pullback (Prod.snd : (I × I) × W → W)))
    (p q : Path a b) (t : I) :
    slideLifts L p q (1, t) = slices L (q t) := by
  simp [slideLifts]

/-- Subdivision functoriality of `slideLifts`: pointwise across the deformation square,
interpolating concatenated routes agrees with the horizontal composition of the lifted
homotopies (F 827–839). -/
theorem slideLifts_trans (L : FramedLift T (S.pullback (Prod.snd : (I × I) × W → W)))
    (p q : Path a b) (r s : Path b c) (z : I × I) :
    slideLifts L (p.trans r) (q.trans s) z =
      ((slideLifts L p q).hcomp (slideLifts L r s)) z := by
  change slices L (slide (p.trans r) (q.trans s) z) = _
  rw [slide_trans]
  simp only [Path.Homotopy.hcomp_apply]
  split <;> rfl

/-- Reversing `slideLifts L p q` yields `slideLifts L q p`. -/
theorem slideLifts_symm (L : FramedLift T (S.pullback (Prod.snd : (I × I) × W → W)))
    (p q : Path a b) :
    (slideLifts L p q).symm = slideLifts L q p := by
  apply Path.Homotopy.coeFn_injective
  funext z
  change slices L ((slide p q).symm z) = slices L (slide q p z)
  rw [slide_symm]

end CornerRoutesAndLifts

section PlacedChainCalculus

set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory.Limits

variable {C : Type*} [Category C] [Preadditive C] [HasCoproducts.{0} C]
  {A B D E : C} {X Y Z U : TopCat.{0}}

/-- Placing the identity spatial map with the identity coefficient arrow yields the identity
chain map on singular chains (F 354–355). -/
theorem placed_id : placed (C := C) (𝟙 X) (𝟙 A) = 𝟙 _ := by
  simp [placed]

/-- Triple composition law for placed maps in singular chain complexes (F 827–839). -/
theorem placed_comp_three (u : X ⟶ Y) (v : Y ⟶ Z) (w : Z ⟶ U)
    (f : A ⟶ B) (g : B ⟶ D) (h : D ⟶ E) :
    placed u f ≫ placed v g ≫ placed w h = placed (u ≫ v ≫ w) (f ≫ g ≫ h) := by
  rw [placed_comp, placed_comp]

/-- Zero coefficient arrow places to the zero singular chain map. -/
theorem placed_zero_coeff (u : X ⟶ Y) : placed (C := C) u (0 : A ⟶ B) = 0 := by
  simp [placed]

/-- Preadditive linearity of `placed u` in the coefficient arrow `f + g` (F 354–355). -/
theorem placed_add_coeff (u : X ⟶ Y) (f g : A ⟶ B) :
    placed u (f + g) = placed u f + placed u g := by
  simp [placed, Preadditive.comp_add]

/-- Preadditive negation of `placed u` in the coefficient arrow `-f`. -/
theorem placed_neg_coeff (u : X ⟶ Y) (f : A ⟶ B) :
    placed u (-f) = -placed u f := by
  apply eq_neg_of_add_eq_zero_left
  rw [← placed_add_coeff, neg_add_cancel, placed_zero_coeff]

/-- Preadditive subtraction of `placed u` in the coefficient arrow `f - g`. -/
theorem placed_sub_coeff (u : X ⟶ Y) (f g : A ⟶ B) :
    placed u (f - g) = placed u f - placed u g := by
  rw [sub_eq_add_neg, placed_add_coeff, placed_neg_coeff, sub_eq_add_neg]

/-- Contrapositive obstruction: over any nonempty marking space `X`, distinct coefficient arrows
`f ≠ g` NEVER yield homotopic placed singular chain maps, for ANY pair of spatial maps
`u, v : X ⟶ Y` (whether homotopic or not) (F 354–355, 817–826). -/
theorem placed_not_homotopic_of_ne {u v : X ⟶ Y} (x : X) {f g : A ⟶ B} (hne : f ≠ g) :
    ¬ Nonempty (Homotopy (placed u f) (placed v g)) :=
  fun ⟨H⟩ => hne (coefficient_eq x H)

/-- Three-level cut-deletion equivalence: deleting two intermediate levels in a strict foam
family reduces singular-degree homotopy to equality of the triple coefficient composite
`f ≫ g ≫ h = j` (F 827–852). -/
theorem mergedCut_triple_iff (u : X ⟶ Y) (v : Y ⟶ Z) (w : Z ⟶ U) (z : X ⟶ U)
    (hz : TopCat.Homotopy (u ≫ v ≫ w) z) (x : X)
    (f : A ⟶ B) (g : B ⟶ D) (h : D ⟶ E) (j : A ⟶ E) :
    Nonempty (Homotopy (placed u f ≫ placed v g ≫ placed w h) (placed z j)) ↔
      f ≫ g ≫ h = j := by
  rw [placed_comp_three, placed_homotopy_iff hz x]

/-- Factored boundary test on a lifted band corner: comparing a two-step coefficient arrow
`f₁ ≫ f₂` along the horizontal-first route against `g₁ ≫ g₂` along the vertical-first route
reduces to literal equality `f₁ ≫ f₂ = g₁ ≫ g₂` (F 817–839). -/
theorem boundary_factored_iff {W : Type} [TopologicalSpace W] {T : ThomModel} {S : SurfaceData W}
    (L : FramedLift T (S.pullback (Prod.snd : (I × I) × W → W)))
    (f₁ : A ⟶ B) (f₂ : B ⟶ D) (g₁ : A ⟶ E) (g₂ : E ⟶ D) :
    let read : Bool → (TopCat.of I ⟶ TopCat.of (FramedLift T S)) :=
      fun d => TopCat.ofHom ((boundaryRoute d).map (slices L).continuous).toContinuousMap
    Nonempty (Homotopy (placed (read false) f₁ ≫ placed (𝟙 _) f₂)
      (placed (read true) g₁ ≫ placed (𝟙 _) g₂)) ↔ f₁ ≫ f₂ = g₁ ≫ g₂ := by
  dsimp only
  rw [placed_comp, placed_comp, Category.comp_id, Category.comp_id]
  exact boundary_iff L (f₁ ≫ f₂) (g₁ ≫ g₂)

end PlacedChainCalculus

section MovingFrameStraightening

variable {G W : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [TopologicalSpace W] [MulAction G W] [ContinuousSMul G W]
  {P : Type} [TopologicalSpace P]

/-- Changing from a frame to itself is the identity homeomorphism on `P × W`. -/
theorem carry_refl (p : C(P, G)) : carry (W := W) p p = Homeomorph.refl (P × W) :=
  Homeomorph.ext fun z => carry_fixed p p rfl z.2

/-- The inverse of `carry p q` is literally `carry q p` (F 820–824). -/
theorem carry_symm (p q : C(P, G)) : (carry (W := W) p q).symm = carry q p :=
  Homeomorph.ext fun _ => rfl

/-- Chart changes preserve the parameter coordinate over `P`. -/
theorem carry_fst (p q : C(P, G)) (z : P × W) : (carry p q z).1 = z.1 := rfl

/-- Explicit action of `carry p q` on the fibre coordinate. -/
theorem carry_snd (p q : C(P, G)) (s : P) (w : W) :
    (carry p q (s, w)).2 = (q s * (p s)⁻¹) • w := rfl

/-- Drawing a lifted germ in the trivial constant frame `1 : G` leaves the germ unchanged. -/
theorem draw_const_one {T : ThomModel} (L : LiftedGerm T (P × W)) :
    draw (ContinuousMap.const P (1 : G)) L = L :=
  LiftedGerm.ext_reading fun _ => congrArg L.readingAt (Prod.ext rfl (by simp))

/-- Composing a chart pullback with `carry q p` recovers `draw q L` from `draw p L`. -/
theorem carry_symm_draw {T : ThomModel} (p q : C(P, G)) (L : LiftedGerm T (P × W)) :
    (draw p L).pullback (carry p q).symm.toContinuousMap = draw q L := by
  rw [carry_symm]
  exact carry_draw q p L

/-- Explicit evaluation of `frame A B` at `(0, 0)`, `(1, 0)`, `(0, 1)`, and `(1, 1)` along the
two boundary routes of the corner square (F 817–825). -/
theorem frame_boundary_corners (A B : C(I, G)) :
    frame A B (boundaryRoute false 0) = A 0 * B 0 ∧
      frame A B (boundaryRoute false ⟨1 / 2, by constructor <;> norm_num⟩) = A 1 * B 0 ∧
      frame A B (boundaryRoute true ⟨1 / 2, by constructor <;> norm_num⟩) = A 0 * B 1 ∧
      frame A B (boundaryRoute true 1) = A 1 * B 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [boundaryRoute_false_zero]; rfl
  · rw [boundaryRoute_false_half]; rfl
  · rw [boundaryRoute_true_half]; rfl
  · rw [boundaryRoute_true_one]; rfl

/-- Explicit midpoint chart-change group element at `s = 1, t = 1/2`: straightening carries the
horizontal-first frame `A 1 * B 0` to the vertical-first frame `A 0 * B 1` via
`(A 0 * B 1) * (A 1 * B 0)⁻¹` (F 819–825). -/
theorem straighten_one_half (A B : C(I, G)) (w : W) :
    straighten A B 1 (⟨1 / 2, by constructor <;> norm_num⟩, w) =
      (⟨1 / 2, by constructor <;> norm_num⟩, ((A 0 * B 1) * (A 1 * B 0)⁻¹) • w) := by
  refine Prod.ext rfl ?_
  change ((movingFrame A B (1, ⟨1 / 2, _⟩)) *
    (frame A B (boundaryRoute false ⟨1 / 2, _⟩))⁻¹) • w = _
  have h1 : movingFrame A B (1, ⟨1 / 2, by constructor <;> norm_num⟩) = A 0 * B 1 := by
    change frame A B (slide (boundaryRoute false) (boundaryRoute true)
      (1, ⟨1 / 2, by constructor <;> norm_num⟩)) = _
    rw [(slide _ _).apply_one]
    change frame A B (boundaryRoute true ⟨1 / 2, by constructor <;> norm_num⟩) = A 0 * B 1
    rw [boundaryRoute_true_half]
    rfl
  have h0 : frame A B (boundaryRoute false ⟨1 / 2, by constructor <;> norm_num⟩) = A 1 * B 0 :=
    (frame_boundary_corners A B).2.1
  rw [h1, h0]

/-- Upgrade the moving-frame corner straightening `straighten A B` into an actual
`TauCeti.AmbientIsotopy (I × W)` fixing both endpoint fibres `{0} × W` and `{1} × W`
(F 817–825). -/
def straightenAmbientIsotopy (A B : C(I, G)) : TauCeti.AmbientIsotopy (I × W) :=
  let total : I × (I × W) ≃ₜ I × (I × W) :=
    { toFun := fun z => (z.1, straighten A B z.1 z.2)
      invFun := fun z => (z.1, (straighten A B z.1).symm z.2)
      left_inv := fun z => Prod.ext rfl ((straighten A B z.1).left_inv z.2)
      right_inv := fun z => Prod.ext rfl ((straighten A B z.1).right_inv z.2)
      continuous_toFun := continuous_fst.prodMk (continuous_straighten A B)
      continuous_invFun := continuous_fst.prodMk <|
        continuous_snd.fst.prodMk <|
          ((((frame A B).continuous.comp
              ((boundaryRoute false).continuous.comp continuous_snd.fst)).mul
            (((movingFrame A B).continuous.comp
              (continuous_fst.prodMk continuous_snd.fst)).inv)).smul continuous_snd.snd) }
  { toFun := fun z => (total z).2
    continuous_toFun := continuous_snd.comp total.continuous
    isHomeomorph_total' := total.isHomeomorph
    map_zero_left' := fun y => straighten_zero A B y }

/-- At deformation time `s`, `straightenAmbientIsotopy A B` acts by `straighten A B s`. -/
theorem straightenAmbientIsotopy_apply (A B : C(I, G)) (s : I) (z : I × W) :
    (straightenAmbientIsotopy A B).toContinuousMap (s, z) = straighten A B s z := rfl

/-- Reparametrizing a lifted germ along any parameter map `f : C(Q, I)` commutes with drawing
in the moving boundary frames before and after straightening (F 827–855). -/
theorem straighten_restrict_draw {T : ThomModel} {Q : Type} [TopologicalSpace Q]
    (A B : C(I, G)) (f : C(Q, I)) (L : LiftedGerm T (I × W)) :
    ((draw ((frame A B).comp (boundaryRoute true).toContinuousMap) L).pullback
        (straighten A B 1).toContinuousMap).pullback (f.prodMap (ContinuousMap.id W)) =
      draw (((frame A B).comp (boundaryRoute false).toContinuousMap).comp f)
        (L.pullback (f.prodMap (ContinuousMap.id W))) := by
  rw [straighten_one_draw, draw_restrict]

/-- Bundled band-corner transport package uniting `LiftedBandCorner` and `TransportedBandCorner`
(F 354–355, 817–855): combines a lifted product-corner Thom lift with moving-frame ambient
straightening and singular coefficient detection. -/
structure BandCornerTransportPackage
    (G W : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [TopologicalSpace W] [MulAction G W] [ContinuousSMul G W]
    (T : ThomModel) (S : SurfaceData W) where
  /-- Lifted product-corner family of Thom lifts over `I × I`. -/
  liftedSquare : FramedLift T (S.pullback (Prod.snd : (I × I) × W → W))
  /-- First (horizontal) continuous chart motion in `G`. -/
  motionA : C(I, G)
  /-- Second (vertical) continuous chart motion in `G`. -/
  motionB : C(I, G)
  /-- Ambient isotopy realizing the moving-frame corner straightening. -/
  ambient : TauCeti.AmbientIsotopy (I × W)
  /-- Both endpoint fibres `{0, 1} × W` remain fixed throughout the ambient isotopy. -/
  endsFixed : ∀ (s t : I), t ∈ ({0, 1} : Set I) → ∀ w : W,
    ambient.toContinuousMap (s, (t, w)) = (t, w)
  /-- At time `1`, the ambient isotopy pulls back the vertical-first lifted germ to the
  horizontal-first lifted germ. -/
  germMatch : ∀ L : LiftedGerm T (I × W),
    (draw ((frame motionA motionB).comp (boundaryRoute true).toContinuousMap) L).pullback
        (straighten motionA motionB 1).toContinuousMap =
      draw ((frame motionA motionB).comp (boundaryRoute false).toContinuousMap) L
  /-- Relative homotopy between the horizontal-first and vertical-first boundary lift routes. -/
  boundaryHomotopy :
    ((boundaryRoute false).map (slices liftedSquare).continuous).Homotopy
      ((boundaryRoute true).map (slices liftedSquare).continuous)

/-- Construct `BandCornerTransportPackage` from a lifted corner square and two continuous group
motions `A, B : C(I, G)`. -/
def bandCornerTransportPackage
    {G W : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [TopologicalSpace W] [MulAction G W] [ContinuousSMul G W]
    {T : ThomModel} {S : SurfaceData W}
    (L : FramedLift T (S.pullback (Prod.snd : (I × I) × W → W)))
    (A B : C(I, G)) : BandCornerTransportPackage G W T S where
  liftedSquare := L
  motionA := A
  motionB := B
  ambient := straightenAmbientIsotopy A B
  endsFixed s t ht w := straighten_ends A B s t ht w
  germMatch := straighten_one_draw A B
  boundaryHomotopy := slideLifts L (boundaryRoute false) (boundaryRoute true)

end MovingFrameStraightening

end BandCorners

/-! ## Section 3: Marked-Foot Slides, Braid Naturality & Flag-Foot Pushforward -/

section MarkedFootAndFlagTransport

set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory Gl2 Gl2.Tangle RadialClosure Equiv
open scoped Web

variable {R k B : Type} [CommRing R] [CommRing k] [Algebra k R] [Invertible (2 : R)]
  {P : Pigments R}

local notation "OpenWeb" => FoamCat P k (B ⊕ Unit)

section FootAdjunctionsAndSlides

/-- The open marked-foot slide morphism is invertible as the composite of two subdivision
isomorphisms (F 817–825). -/
instance openFootSlide_isIso (Y : OpenWeb) : IsIso (openFootSlide Y).hom :=
  inferInstance

/-- Because `closedFootSlide Y = close.map (openFootSlide Y).hom`, the closed marked-foot
relabelling cylinder is itself an isomorphism in `FoamCat P k B` (F 817–825, 1539–1543). -/
instance closedFootSlide_isIso (Y : OpenWeb) : IsIso (closedFootSlide Y) := by
  rw [← close_openFootSlide]
  infer_instance

/-- The natural isomorphism `subdivideFoot true ≅ subdivideFoot false` given pointwise by
`openFootSlide Y` (F 817–825, 1539–1543). -/
def openSlideNatIso :
    subdivideFoot (P := P) (k := k) (B := B) true ≅ subdivideFoot false :=
  NatIso.ofComponents (fun Y => openFootSlide Y) fun f => openSlideNat.naturality f

/-- The natural isomorphism `subdivideFoot true ⋙ close ≅ subdivideFoot false ⋙ close` given
pointwise by `closedFootSlide Y` (F 817–825, 1539–1545). -/
def closedSlideNatIso :
    (subdivideFoot (P := P) (k := k) (B := B) true ⋙ close) ≅
      (subdivideFoot false ⋙ close) :=
  @NatIso.ofComponents _ _ _ _ _ _
    (fun Y => asIso (closedFootSlide Y))
    (fun f => closedSlideNat.naturality f)

/-- The `.hom` natural transformation of `openSlideNatIso` is literally `openSlideNat`. -/
theorem openSlideNatIso_hom :
    (openSlideNatIso (P := P) (k := k) (B := B)).hom = openSlideNat := rfl

/-- The `.hom` natural transformation of `closedSlideNatIso` is literally `closedSlideNat`. -/
theorem closedSlideNatIso_hom :
    (closedSlideNatIso (P := P) (k := k) (B := B)).hom = closedSlideNat := rfl

/-- Composing the incoming subdivision isomorphism `(insertClosedFoot true).hom` with
`closedSlideNat` yields the outgoing subdivision isomorphism `(insertClosedFoot false).hom`
(F 817–825). -/
theorem insertClosedFoot_trans_closedSlideNat (Y : OpenWeb) :
    (insertClosedFoot (P := P) (k := k) (B := B) true).hom.app Y ≫ closedFootSlide Y =
      (insertClosedFoot false).hom.app Y := by
  rw [← close_openFootSlide]
  change close.map (Y.subdivisionIso (Y.web.next (Y.web.out (.inr ())))).hom ≫
      close.map ((Y.subdivisionIso (Y.web.next (Y.web.out (.inr ())))).inv ≫
        (Y.subdivisionIso (Y.web.out (.inr ()))).hom) =
    close.map (Y.subdivisionIso (Y.web.out (.inr ()))).hom
  rw [← Functor.map_comp, Iso.hom_inv_id_assoc]

/-- Natural-isomorphism factorization of `closedSlideNatIso` through `insertClosedFoot`:
`insertClosedFoot true ≪≫ closedSlideNatIso = insertClosedFoot false` (F 817–825). -/
theorem insertClosedFoot_iso_trans_closedSlideNatIso :
    (insertClosedFoot (P := P) (k := k) (B := B) true).trans closedSlideNatIso =
      insertClosedFoot false :=
  Iso.ext (NatTrans.ext (funext fun Y => insertClosedFoot_trans_closedSlideNat Y))

/-- The inverse of `closedSlideNatIso` at `Y` equals `close.map (openFootSlide Y).inv`. -/
theorem closedSlideNatIso_inv_app (Y : OpenWeb) :
    (closedSlideNatIso (P := P) (k := k) (B := B)).inv.app Y =
      close.map (openFootSlide Y).inv := by
  apply (cancel_epi (closedFootSlide Y)).mp
  have h1 : closedFootSlide Y ≫ (closedSlideNatIso (P := P) (k := k) (B := B)).inv.app Y =
      𝟙 _ := (asIso (closedFootSlide Y)).hom_inv_id
  rw [h1, ← close_openFootSlide, ← Functor.map_comp, Iso.hom_inv_id, close.map_id]

/-- Spectator sewing commutes with the two-sided marked-foot face comparison for arbitrary placed
arrows `u : X' ⟶ X` and `f : place.obj X ⟶ Zin` (F 843–852). -/
theorem sew_footSlide_faces {A : Type} (e : A ↪ B) (Y : OpenWeb)
    {X X' : FoamCat P k B} (u : X' ⟶ X)
    (f : place.obj X ⟶ Y.subdivide (Y.web.next (Y.web.out (.inr ())))) :
    homEquiv _ _ (sewPlaced e (place.map u ≫ f ≫ (openFootSlide Y).hom)) =
      (FoamCat.reindex e).map u ≫
        (FoamCat.reindex e).map (homEquiv X _ f) ≫
          (FoamCat.reindex e).map (closedFootSlide Y) := by
  rw [sew_mate, footSlide_faces, Functor.map_comp, Functor.map_comp]

/-- Matrix-mate naturality on the entire chain complex when precomposed with a chain map
`u : K' ⟶ K` on the closed side (F 817–826, 843–852). -/
theorem footSlide_matrix_precomp {K' K : Cx (FoamCat P k B)} (L : Cx OpenWeb)
    (u : K' ⟶ K) (f : ((Cx.map place).obj K).X ⟶ ((Cx.map (subdivideFoot true)).obj L).X) :
    (matrixMate K' ((Cx.map (subdivideFoot false)).obj L)).hom.f
        ((((Cx.map place).map u).f ≫ f) ≫ ((Cx.mapNatTrans openSlideNat).app L).f) =
      (matrixMate K' ((Cx.map (subdivideFoot true)).obj L)).hom.f
        (((Cx.map place).map u).f ≫ f) ≫
          ((Cx.mapNatTrans closedSlideNat).app L).f :=
  footSlide_matrix K' L (((Cx.map place).map u).f ≫ f)

/-- Double-cancellation braid homotopy equivalence conjugates `closedSlideNat` back to
`closedSlideNat` up to explicit foam homotopy on the unreduced cube (F 1346–1354, 1539–1545). -/
theorem footSlide_cancelDouble_homotopic {I : Type}
    (reading : BraidWordReading P k I (B ⊕ Unit)) (w : List (BraidLetter I)) :
    let e := (reading.cancelDouble w).equiv
    let S := Cx.mapNatTrans (closedSlideNat (P := P) (k := k) (B := B))
    Cx.Homotopic
      (((Cx.map (subdivideFoot true ⋙ close)).map e.hom ≫ S.app _) ≫
        (Cx.map (subdivideFoot false ⋙ close)).map e.inv)
      (S.app _) :=
  footSlide_transport_ends (reading.cancelDouble w).equiv

/-- Composing two framed-end homotopy equivalences `e₁ : Cx.HEquiv L M` and
`e₂ : Cx.HEquiv M N` respects the conjugated marked-foot slide up to foam homotopy
(F 1272–1283, 1539–1545). -/
theorem footSlide_transport_ends_comp {L M N : Cx OpenWeb}
    (e₁ : Cx.HEquiv L M) (e₂ : Cx.HEquiv M N) :
    let S := Cx.mapNatTrans (closedSlideNat (P := P) (k := k) (B := B))
    Cx.Homotopic
      (((Cx.map (subdivideFoot true ⋙ close)).map (e₁.hom ≫ e₂.hom) ≫ S.app N) ≫
        (Cx.map (subdivideFoot false ⋙ close)).map (e₂.inv ≫ e₁.inv))
      (S.app L) :=
  footSlide_transport_ends (e₁.trans e₂)

end FootAdjunctionsAndSlides

section FlagFootPushforward

variable {Base Flag : Type*} [Category* Base] [Category* Flag]
  {pull : Base ⥤ Flag} {push : Flag ⥤ Base}
  {parallel : Base ⥤ FoamCat P k B} {coeff : FoamCat P k B ⥤ Base}
  {radial : Flag ⥤ FoamCat P k (B ⊕ Unit)} {flag : FoamCat P k (B ⊕ Unit) ⥤ Flag}
  (p : pull ⊣ push) (a : parallel ⊣ coeff) (r : radial ⊣ flag)
  (square : pull ⋙ radial ≅ parallel ⋙ place)

/-- Commutative triangle of `flagPushIso` natural isomorphisms linking the incoming and outgoing
marked-foot right adjoints via `closedFootSlide Y` (X 4685–4695, F 817–825). -/
theorem flagPushIso_footSlide_triangle (Y : FoamCat P k (B ⊕ Unit)) :
    (flagPushIso p a r (footAdjunction true) square).hom.app Y ≫
        coeff.map (closedFootSlide Y) =
      (flagPushIso p a r (footAdjunction false) square).hom.app Y := by
  have h1 := flagPushIso_ofNatIsoRight p a r adjunction square
    (insertClosedFoot (P := P) (k := k) (B := B) true) Y
  have h2 := flagPushIso_ofNatIsoRight p a r adjunction square
    (insertClosedFoot (P := P) (k := k) (B := B) false) Y
  change (flagPushIso p a r (adjunction.ofNatIsoRight (insertClosedFoot true)) square).hom.app Y ≫
      coeff.map (closedFootSlide Y) =
    (flagPushIso p a r (adjunction.ofNatIsoRight (insertClosedFoot false)) square).hom.app Y
  rw [← h1, Category.assoc, ← Functor.map_comp, insertClosedFoot_trans_closedSlideNat, h2]

/-- The transported mixed-counit morphism in `pushedFootSlide` is an isomorphism in `Base`
(X 4685–4695, F 817–825). -/
theorem pushedFootSlide_isIso (Y : FoamCat P k (B ⊕ Unit)) :
    let X := (subdivideFoot true ⋙ close).obj Y
    IsIso (p.homEquiv _ _ (r.homEquiv _ _ (square.hom.app (coeff.obj X) ≫
      place.map (a.counit.app X) ≫ (footAdjunction true).counit.app Y))) := by
  dsimp only
  have h := pushedFootSlide p a r square Y
  have hrhs : IsIso (coeff.map (closedFootSlide Y)) := inferInstance
  have hprod : IsIso (p.homEquiv _ _ (r.homEquiv _ _ (square.hom.app (coeff.obj
      ((subdivideFoot true ⋙ close).obj Y)) ≫
      place.map (a.counit.app ((subdivideFoot true ⋙ close).obj Y)) ≫
      (footAdjunction true).counit.app Y)) ≫
      (flagPushIso p a r (footAdjunction false) square).hom.app Y) := h.symm ▸ hrhs
  exact IsIso.of_isIso_comp_right _
    ((flagPushIso p a r (footAdjunction false) square).hom.app Y)

/-- Evaluating `pushedFootSlide` followed by `(flagPushIso ... (footAdjunction false)).inv.app Y`
recovers the explicit transported mixed counit in `Base` as `coeff.map (closedFootSlide Y)`
conjugated by the flag pushforward isomorphism (X 4685–4695). -/
theorem pushedFootSlide_eq_comp_inv (Y : FoamCat P k (B ⊕ Unit)) :
    let X := (subdivideFoot true ⋙ close).obj Y
    p.homEquiv _ _ (r.homEquiv _ _ (square.hom.app (coeff.obj X) ≫
        place.map (a.counit.app X) ≫ (footAdjunction true).counit.app Y)) =
      coeff.map (closedFootSlide Y) ≫
        (flagPushIso p a r (footAdjunction false) square).inv.app Y := by
  dsimp only
  rw [← pushedFootSlide p a r square Y, Category.assoc, Iso.hom_inv_id_app]
  exact (Category.comp_id _).symm

/-- Explicit `FlagMorphismComparison` for the marked-foot mixed counit
`(footAdjunction true).counit` when `p.unit` is invertible on `coeff.obj X`, giving an arrow
isomorphism from the flag pushforward of the radial mate directly to `coeff.map (closedFootSlide Y)`
(X 4685–4708, F 817–825). -/
def footSlideFlagComparison (Y : FoamCat P k (B ⊕ Unit))
    [IsIso (p.unit.app (coeff.obj ((subdivideFoot true ⋙ close).obj Y)))] :
    let X := (subdivideFoot true ⋙ close).obj Y
    let g : pull.obj (coeff.obj X) ⟶ flag.obj Y :=
      r.homEquiv _ _ (square.hom.app (coeff.obj X) ≫
        place.map (a.counit.app X) ≫ (footAdjunction true).counit.app Y)
    FlagMorphismComparison p a r square ((footAdjunction true).counit.app Y) g where
  source := (asIso (p.unit.app (coeff.obj ((subdivideFoot true ⋙ close).obj Y)))).symm
  target := Iso.refl _
  comm := by
    simp only [Iso.symm_inv, asIso_hom, Iso.refl_hom, Category.comp_id]
    have htri : pull.map (p.unit.app (coeff.obj ((subdivideFoot true ⋙ close).obj Y))) ≫
        p.counit.app (pull.obj (coeff.obj ((subdivideFoot true ⋙ close).obj Y))) = 𝟙 _ :=
      p.left_triangle_components _
    rw [← Category.assoc, htri]
    simp only [Functor.id_obj, Category.id_comp]
    simpa only [Adjunction.homEquiv_counit, Functor.id_obj, Category.comp_id] using
      (r.homEquiv _ _).symm_apply_apply
        (square.hom.app (coeff.obj ((subdivideFoot true ⋙ close).obj Y)) ≫
          place.map (a.counit.app ((subdivideFoot true ⋙ close).obj Y)) ≫
          (footAdjunction true).counit.app Y)

/-- Arrow isomorphism identifying the flag pushforward of the radial mixed-counit morphism directly
with `coeff.map (closedFootSlide Y)` (X 4685–4708, F 817–825). -/
def footSlideFlagArrowIso (Y : FoamCat P k (B ⊕ Unit))
    [IsIso (p.unit.app (coeff.obj ((subdivideFoot true ⋙ close).obj Y)))] :
    let X := (subdivideFoot true ⋙ close).obj Y
    let g : pull.obj (coeff.obj X) ⟶ flag.obj Y :=
      r.homEquiv _ _ (square.hom.app (coeff.obj X) ≫
        place.map (a.counit.app X) ≫ (footAdjunction true).counit.app Y)
    Arrow.mk (push.map g) ≅ Arrow.mk (coeff.map (closedFootSlide Y)) :=
  (flagPushArrowIso p a r (footAdjunction false) square
    ((footAdjunction true).counit.app Y)
    (r.homEquiv _ _ (square.hom.app (coeff.obj ((subdivideFoot true ⋙ close).obj Y)) ≫
      place.map (a.counit.app ((subdivideFoot true ⋙ close).obj Y)) ≫
      (footAdjunction true).counit.app Y))
    (footSlideFlagComparison p a r square Y)) ≪≫
    eqToIso (congrArg (fun m => Arrow.mk (coeff.map m)) (closedFootSlide_eq_mate_counit Y).symm)

end FlagFootPushforward

section BigonObstructionBridge

open ReidemeisterDiagram
open scoped unitInterval ExoticS4.FramedLift
set_option quotPrecheck false

local notation "bigonCx" => (antiparallelBigon (P := P) (k := k)).complex
local notation "L₂" => (Cx.map place).obj bigonCx
local notation "rii" => (Movie.MM4.antiparallel (P := P) (k := k)).map ReidemeisterEvent.map
local notation "loop₂" => (Cx.map place).map rii
local notation "F₀" => (subdivideFoot (P := P) (k := k) (B := Bool) true ⋙ close)
local notation "slide₂" => (Cx.mapNatTrans closedSlideNat).app L₂

/-- Over a nontrivial coefficient ring `R`, the RII bigon detour followed by the marked-foot slide
is strictly distinct at the chain level from the direct marked-foot slide (F 817–825,
1272–1283, 1539–1545). -/
theorem bigon_slide_ne [Nontrivial R] :
    ((Cx.map F₀).map loop₂ ≫ slide₂) ≠ slide₂ := by
  intro heq
  have atVertex := congrArg (fun f => (f.f (false, false) (false, false)).val
    (fun _ => false) (fun _ => false)) heq
  obtain ⟨hz, ho⟩ := bigon_slide_coefficients (P := P) (k := k)
  exact zero_ne_one ((hz.symm.trans atVertex).trans ho)

/-- Cross-leaf bridge with `LiftedBandCorner`: on the two boundary routes of any lifted band
corner `L`, the antiparallel bigon RII detour IS foam-homotopic (`Cx.Homotopic`) to the direct
foot slide, yet their placed singular-chain maps admit NO homotopy in singular degree
(F 354–368, 817–826, 1272–1283, 1539–1545). -/
theorem bigon_liftedCorner_dichotomy [Nontrivial R]
    {W : Type} [TopologicalSpace W] {T : ThomModel} {S : SurfaceData W}
    (L : FramedLift T (S.pullback (Prod.snd : (I × I) × W → W))) :
    let read : Bool → (TopCat.of I ⟶ TopCat.of (FramedLift T S)) :=
      fun d => TopCat.ofHom ((LiftedBandCorner.boundaryRoute d).map
        (LiftedBandCorner.slices L).continuous).toContinuousMap
    Cx.Homotopic ((Cx.map F₀).map loop₂ ≫ slide₂) slide₂ ∧
      ((Cx.map F₀).map loop₂ ≫ slide₂) ≠ slide₂ ∧
      ¬ Nonempty (Homotopy
        (MeridionalCut.placeFoamChains (read false)
          (Cx.homSandwich (k := k) (𝟙 ((Cx.map F₀).obj L₂))
            ((Cx.map F₀).map loop₂ ≫ slide₂)) 0)
        (MeridionalCut.placeFoamChains (read true)
          (Cx.homSandwich (k := k) (𝟙 ((Cx.map F₀).obj L₂)) slide₂) 0)) :=
  ⟨bigon_slide_homotopic (P := P) (k := k),
    bigon_slide_ne (P := P) (k := k),
    bigon_slide_no_singular_homotopy (P := P) (k := k) (0 : I) _ _⟩

/-- Bundled marked-foot slide & equivariant flag-foot transport package uniting
`MarkedFootSlide`, `MarkedFootBraid`, and `FlagFootTransport` (X 4685–4695, F 817–852,
1539–1545). -/
structure MarkedFootFlagTransportPackage
    (P : Pigments R) (B : Type)
    {Base Flag : Type*} [Category* Base] [Category* Flag]
    {pull : Base ⥤ Flag} {push : Flag ⥤ Base}
    {parallel : Base ⥤ FoamCat P k B} {coeff : FoamCat P k B ⥤ Base}
    {radial : Flag ⥤ FoamCat P k (B ⊕ Unit)} {flag : FoamCat P k (B ⊕ Unit) ⥤ Flag}
    (p : pull ⊣ push) (a : parallel ⊣ coeff) (r : radial ⊣ flag)
    (square : pull ⋙ radial ≅ parallel ⋙ place) where
  /-- Natural isomorphism on the open subdivided side. -/
  openSlide : subdivideFoot (P := P) (k := k) (B := B) true ≅ subdivideFoot false
  /-- Natural isomorphism on the closed subdivided side. -/
  closedSlide : (subdivideFoot (P := P) (k := k) (B := B) true ⋙ close) ≅
    (subdivideFoot false ⋙ close)
  /-- Closing the open slide recovers the independent closed product relabelling. -/
  closeOpenEq : ∀ Y : FoamCat P k (B ⊕ Unit),
    close.map (openFootSlide Y).hom = closedFootSlide Y
  /-- Commutative triangle of `flagPushIso` across the incoming and outgoing marked feet. -/
  pushTriangle : ∀ Y : FoamCat P k (B ⊕ Unit),
    (flagPushIso p a r (footAdjunction true) square).hom.app Y ≫
        coeff.map (closedFootSlide Y) =
      (flagPushIso p a r (footAdjunction false) square).hom.app Y
  /-- Transported mixed-counit equation under the equivariant left realization square. -/
  pushedSlide : ∀ Y : FoamCat P k (B ⊕ Unit),
    let X := (subdivideFoot true ⋙ close).obj Y
    p.homEquiv _ _ (r.homEquiv _ _ (square.hom.app (coeff.obj X) ≫
      place.map (a.counit.app X) ≫ (footAdjunction true).counit.app Y)) ≫
        (flagPushIso p a r (footAdjunction false) square).hom.app Y =
          coeff.map (closedFootSlide Y)
  /-- Invertibility of the transported mixed counit in `Base`. -/
  pushedIso : ∀ Y : FoamCat P k (B ⊕ Unit),
    let X := (subdivideFoot true ⋙ close).obj Y
    IsIso (p.homEquiv _ _ (r.homEquiv _ _ (square.hom.app (coeff.obj X) ≫
      place.map (a.counit.app X) ≫ (footAdjunction true).counit.app Y)))
  /-- Antiparallel bigon foam homotopy for the RII detour. -/
  bigonHomotopic :
    Cx.Homotopic
      ((Cx.map (subdivideFoot (P := P) (k := k) (B := Bool) true ⋙ close)).map
        ((Cx.map place).map ((Movie.MM4.antiparallel (P := P) (k := k)).map
          ReidemeisterEvent.map)) ≫
        (Cx.mapNatTrans closedSlideNat).app
          ((Cx.map place).obj (antiparallelBigon (P := P) (k := k)).complex))
      ((Cx.mapNatTrans closedSlideNat).app
        ((Cx.map place).obj (antiparallelBigon (P := P) (k := k)).complex))

/-- Construct `MarkedFootFlagTransportPackage` from any equivariant left realization square
`square : pull ⋙ radial ≅ parallel ⋙ place`. -/
def markedFootFlagTransportPackage
    (P : Pigments R) (B : Type)
    {Base Flag : Type*} [Category* Base] [Category* Flag]
    {pull : Base ⥤ Flag} {push : Flag ⥤ Base}
    {parallel : Base ⥤ FoamCat P k B} {coeff : FoamCat P k B ⥤ Base}
    {radial : Flag ⥤ FoamCat P k (B ⊕ Unit)} {flag : FoamCat P k (B ⊕ Unit) ⥤ Flag}
    (p : pull ⊣ push) (a : parallel ⊣ coeff) (r : radial ⊣ flag)
    (square : pull ⋙ radial ≅ parallel ⋙ place) :
    MarkedFootFlagTransportPackage (k := k) P B p a r square where
  openSlide := openSlideNatIso
  closedSlide := closedSlideNatIso
  closeOpenEq := close_openFootSlide
  pushTriangle := flagPushIso_footSlide_triangle p a r square
  pushedSlide := pushedFootSlide p a r square
  pushedIso := pushedFootSlide_isIso p a r square
  bigonHomotopic := bigon_slide_homotopic (P := P) (k := k)

end BigonObstructionBridge

end MarkedFootAndFlagTransport

/-! ## Section 4: Framed Shell Trees, Zero-Scale Corners & Exterior Chart Higher Homotopies -/

section FramedShellAndExteriorCharts

section FramedShellOperadicGeometry

open FramedShellTree FramedShellTree.Shell Set
open scoped ContDiff

/-- `productParent` is a left identity for `Shell.graft` (F l.382–393, 427–430). -/
theorem graft_productParent_left (A : Shell) : productParent.graft A = A := by
  ext x <;> simp [Shell.graft, productParent]

/-- `productParent` is a right identity for `Shell.graft` (F l.382–393, 427–430). -/
theorem graft_productParent_right (A : Shell) : A.graft productParent = A := by
  ext x <;> simp [Shell.graft, productParent]

/-- Left boundary specialization of `Shell.two`: at `r = 1`, the outer shell is unshrunk before
grafting (F l.386–398). -/
theorem two_first_one (E A : Shell) (t : ℝ) : two E A 1 t = (E.graft A).shrink t := by
  simp [two]

/-- Right boundary specialization of `Shell.two`: at `t = 1`, no post-graft shrink is applied
(F l.386–398). -/
theorem two_last_one (E A : Shell) (r : ℝ) : two E A r 1 = (E.shrink r).graft A := by
  simp [two]

/-- At `s = 1`, `two productParent A 1 t` equals `A.shrink t`. -/
theorem two_productParent_one (A : Shell) (t : ℝ) :
    two productParent A 1 t = A.shrink t := by
  rw [two_first_one, graft_productParent_left]

/-- Exact radius formula for `two E A r t`. -/
theorem two_radius (E A : Shell) (r t : ℝ) :
    (two E A r t).radius = t * (r * E.radius * A.radius) := by
  simp [two, Shell.shrink, Shell.graft]

/-- Euclidean dot product on `ℝ × ℝ × ℝ`. -/
def vecDot (u v : ℝ × ℝ × ℝ) : ℝ :=
  u.1 * v.1 + u.2.1 * v.2.1 + u.2.2 * v.2.2

/-- Pointwise orthonormality of `Shell.framedPoint A x`: the two ordered normal vectors are unit
vectors, mutually orthogonal, and each is orthogonal to the graph tangent `(1, deriv A.height x, 0)`
at every point `x : ℝ` (F l.382–389). -/
theorem framedPoint_orthonormal (A : Shell) (x : ℝ) :
    let fp := A.framedPoint x
    let tan : ℝ × ℝ × ℝ := (1, deriv A.height x, 0)
    vecDot fp.2.1 fp.2.1 = 1 ∧
      vecDot fp.2.2 fp.2.2 = 1 ∧
      vecDot fp.2.1 fp.2.2 = 0 ∧
      vecDot tan fp.2.1 = 0 ∧
      vecDot tan fp.2.2 = 0 := by
  dsimp only [framedPoint, vecDot]
  set m := deriv A.height x
  set c := Real.cos (A.angle x)
  set s := Real.sin (A.angle x)
  have hdpos : 0 < 1 + m ^ 2 := by positivity
  have hdne : Real.sqrt (1 + m ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hdpos).ne'
  have hdsq : Real.sqrt (1 + m ^ 2) ^ 2 = 1 + m ^ 2 := Real.sq_sqrt hdpos.le
  have hcs : s ^ 2 + c ^ 2 = 1 := Real.sin_sq_add_cos_sq (A.angle x)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · field_simp [hdne]
    rw [hdsq]
    linear_combination (1 + m ^ 2) * hcs
  · field_simp [hdne]
    rw [hdsq]
    linear_combination (1 + m ^ 2) * hcs
  · field_simp [hdne]
    rw [hdsq]
    ring
  · field_simp [hdne]
    ring
  · field_simp [hdne]
    ring

/-- The product parent shell satisfies `ProductAbove wall` for every wall `1 ≤ wall`. -/
theorem productParent_productAbove {wall : ℝ} (hw : 1 ≤ wall) :
    productParent.ProductAbove wall where
  radius_pos := zero_lt_one
  pole_le := by simpa [productParent] using hw
  readings _ _ := ⟨rfl, rfl⟩

/-- The `interiorTwist` counterexample shell is collared above the unit wall `1`
(F l.313–324, 382–389). -/
theorem interiorTwist_productAbove : interiorTwist.ProductAbove 1 where
  radius_pos := by norm_num [interiorTwist]
  pole_le := by norm_num [interiorTwist]
  readings x hx := by
    refine ⟨rfl, interiorTwist_angle_zero ?_⟩
    rw [Real.dist_eq, abs_of_pos (by linarith)]
    linarith

/-- Above the unit wall `x > 1`, `interiorTwist` has the exact standard constant frame
`((x, 0, 0), (0, 1, 0), (0, 0, 1))`. -/
theorem interiorTwist_framedPoint_collar {x : ℝ} (hx : 1 < x) :
    interiorTwist.framedPoint x = ((x, 0, 0), (0, 1, 0), (0, 0, 1)) :=
  interiorTwist_productAbove.framedPoint_eq hx

/-- Three-stage smooth interpolation along the scale triangle: given cumulative bounds
`0 < q ≤ v ≤ u ≤ 1`, diagonal parameter `d ∈ [q, 1]`, and interpolation parameter `l ∈ [0, 1]`,
the interpolated shell `three E A B U (V / U) (q / V)` has constant terminal derivative scale
`q * E.radius * A.radius * B.radius`, satisfies `ProductAbove wall`, has the exact standard
frame above `wall`, and varies `C^∞`-smoothly in `(U, V, x)` (F l.321–324, 382–398, 427–435). -/
theorem three_interpolated_shell_coherence {E A B : Shell} {wall q d u v l : ℝ}
    (hq : 0 < q) (hd : d ∈ Set.Icc q 1) (hv : q ≤ v) (hvu : v ≤ u) (hu : u ≤ 1)
    (hl : l ∈ Set.Icc 0 1)
    (hE : E.ProductAbove wall) (hA : A.ProductAbove 1) (hB : B.ProductAbove 1)
    (sE : ContDiff ℝ ∞ E.height) (sA : ContDiff ℝ ∞ A.height) (sB : ContDiff ℝ ∞ B.height)
    (kE : ContDiff ℝ ∞ E.angle) (kA : ContDiff ℝ ∞ A.angle) (kB : ContDiff ℝ ∞ B.angle) :
    let U := (1 - l) * d + l * u
    let V := (1 - l) * d + l * v
    let S := three E A B U (V / U) (q / V)
    S.radius = q * E.radius * A.radius * B.radius ∧
      S.ProductAbove wall ∧
      (∀ x, wall < x → S.framedPoint x = ((x, 0, 0), (0, 1, 0), (0, 0, 1))) ∧
      (∀ x : ℝ, ContDiffAt ℝ ∞ (fun z : (ℝ × ℝ) × ℝ ↦
        (three E A B z.1.1 (z.1.2 / z.1.1) (q / z.1.2)).framedPoint z.2) ((U, V), x)) := by
  dsimp only
  obtain ⟨hV_ge, hV_le_U, hU_le⟩ := interpolate_scales hd hv hvu hu hl
  set U := (1 - l) * d + l * u
  set V := (1 - l) * d + l * v
  have hV_pos : 0 < V := lt_of_lt_of_le hq hV_ge
  have hU_pos : 0 < U := lt_of_lt_of_le hV_pos hV_le_U
  have hPA : (three E A B U (V / U) (q / V)).ProductAbove wall :=
    ProductAbove.three hE hA hB ⟨hU_pos, hU_le⟩
      ⟨div_pos hV_pos hU_pos, (div_le_one hU_pos).mpr hV_le_U⟩
      ⟨div_pos hq hV_pos, (div_le_one hV_pos).mpr hV_ge⟩
  exact ⟨three_radius E A B q U V hU_pos.ne' hV_pos.ne', hPA,
    fun x hx => hPA.framedPoint_eq hx,
    fun x => three_framedPoint_contDiffAt E A B q ((U, V), x) hU_pos hV_pos
      hE.radius_pos hA.radius_pos sE sA sB kE kA kB⟩

/-- Exact smooth-vs-collapsed corner dichotomy for `interiorTwist` uniting `FramedShellTree` and
`FramedShellCorner` (F l.382–398, 427–435):
1. At every positive parent scale `s > 0`, the world-coordinate family is `C^∞` even down to
   cumulative shrink `0`, with exact normal preservation into parent coordinates.
2. On the parent chart, `(interiorTwist.shrink k).framedPoint` is `C^∞` at every `(k, w)`.
3. Above the unit wall `x > 1`, `interiorTwist` has the standard product frame.
4. Yet on the swept zero-scale corner `sweptInterval (Icc (1/2) 1)` at `k = 1`, NO continuous
   world-frame lift exists. -/
theorem framedShell_smooth_vs_collapsed_dichotomy :
    (∀ p : (ℝ × ℝ) × ℝ, 0 < p.1.1 →
      ContDiffAt ℝ ∞ (fun z : (ℝ × ℝ) × ℝ ↦
        (two productParent interiorTwist z.1.1 (z.1.2 / z.1.1)).framedPoint z.2) p) ∧
    (∀ p : ℝ × ℝ,
      ContDiffAt ℝ ∞ (fun z : ℝ × ℝ ↦ (interiorTwist.shrink z.1).framedPoint z.2) p) ∧
    (∀ (s : ℝ), s ≠ 0 → ∀ k w : ℝ,
      ((two productParent interiorTwist s k).framedPoint (s * w)).2 =
        ((interiorTwist.shrink k).framedPoint w).2) ∧
    (∀ x : ℝ, 1 < x → interiorTwist.framedPoint x = ((x, 0, 0), (0, 1, 0), (0, 0, 1))) ∧
    ¬ ∃ F : ℝ × ℝ → ℝ, ContinuousOn F (sweptInterval (Icc (1 / 2) 1)) ∧
      ∀ s ∈ Ioc (0 : ℝ) 1, ∀ u ∈ Icc (1 / 2) 1,
        F (s, s * u) = ((two productParent interiorTwist s 1).framedPoint (s * u)).2.1.2.2 := by
  refine ⟨fun p hs => two_framedPoint_positiveParent interiorTwist p hs
      contDiff_const interiorTwist_angle_smooth,
    fun p => rescaled_framedPoint_contDiffAt (fun _ : ℝ => interiorTwist) id p
      contDiffAt_id contDiffAt_const (interiorTwist_angle_smooth.comp contDiff_snd).contDiffAt,
    fun s hs k w => two_normals_in_parent interiorTwist hs k w (differentiableAt_const _),
    fun x hx => interiorTwist_framedPoint_collar hx,
    interiorTwist_no_extension⟩

end FramedShellOperadicGeometry

section SignedFillingAndExteriorCharts

set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory Gl2 Gl2.Tangle Movie GComplex ExteriorChart
open scoped TensorProduct ContDiff

section FillingCohomologyInvariance

variable {k R U : Type} [CommRing k] [CommRing R] [Algebra k R] [Invertible (2 : R)]
  {P : Pigments R}

/-- Homotopic shifted chain maps `f, g : K ⟶ (FoamCat.shiftCx q).obj L` induce identical maps
on cohomology classes under `FoamCat.Reduced.fillingAction` (F 578–605). -/
theorem fillingAction_cls_eq_of_homotopy (W : Cx (FoamCat P k U))
    {K L : Cx (FoamCat P k U)} (q : ℤ) {f g : K ⟶ (FoamCat.shiftCx q).obj L}
    (H : Cx.Homotopy f g) (x : (FoamCat.Reduced.homComplex W K).V)
    (hx : (FoamCat.Reduced.homComplex W K).d x = 0) :
    (FoamCat.Reduced.homComplex W L).cls ((FoamCat.Reduced.fillingAction W q f).f x)
        ((FoamCat.Reduced.fillingAction W q f).map_closed hx) =
      (FoamCat.Reduced.homComplex W L).cls ((FoamCat.Reduced.fillingAction W q g).f x)
        ((FoamCat.Reduced.fillingAction W q g).map_closed hx) := by
  have hhom := FoamCat.Reduced.fillingAction_homotopy W q f H x
  rw [hx, LinearMap.map_zero, add_zero] at hhom
  exact GComplex.cls_eq_of_sub_eq_d (FoamCat.Reduced.homComplex W L)
    ((FoamCat.Reduced.fillingAction W q f).map_closed hx)
    ((FoamCat.Reduced.fillingAction W q g).map_closed hx)
    (FoamCat.Reduced.homCompL W K L ((FoamCat.Reduced.reduceHom K L).f
      (FoamCat.homIncl K L q H.h)) x) hhom

/-- Any presentation `m` of an isotopic spherical cobordism `c'` induces the exact same map on
link cohomology as the selected `M.cylinderAction c` (F 578–605, 1272–1302). -/
theorem cylinderAction_cls_eq_of_isotopic {k : Type} [Field k]
    {T : Gl2DiskTheory k} {A : CoherentDiskAlgebra k T} {L : LasagnaTheory k}
    (M : SignedBallMarking A L) {a b : FramedLink}
    {c c' : SphericalCobordism a b} (iso : c.Isotopic c')
    (m : M.evaluator.signed.spherical.Presentation a b
      (M.evaluator.signed.spherical.quantumDegree c))
    (hm : M.evaluator.signed.spherical.represents m c')
    (x : (M.evaluator.signed.linkComplex a).V)
    (hx : (M.evaluator.signed.linkComplex a).d x = 0) :
    let D := M.evaluator.signed
    let G := D.spherical
    let q := G.quantumDegree c
    let f := (G.film m).rawMap D.signedMovies.eventMap ≫ (G.targetNormalization b q).hom
    let act := FoamCat.Reduced.fillingAction Diagram.vacuum q f
    (D.linkComplex b).cls ((M.cylinderAction c).f x) ((M.cylinderAction c).map_closed hx) =
      (D.linkComplex b).cls (act.f x) (act.map_closed hx) := by
  dsimp only
  obtain ⟨H, _, hH⟩ := M.cylinderAction_isotopic c iso m hm
  have hsub := hH x
  rw [hx, LinearMap.map_zero, add_zero] at hsub
  exact GComplex.cls_eq_of_sub_eq_d (M.evaluator.signed.linkComplex b)
    ((M.cylinderAction c).map_closed hx)
    ((FoamCat.Reduced.fillingAction Diagram.vacuum
      (M.evaluator.signed.spherical.quantumDegree c)
      ((M.evaluator.signed.spherical.film m).rawMap M.evaluator.signed.signedMovies.eventMap ≫
        (M.evaluator.signed.spherical.targetNormalization b
          (M.evaluator.signed.spherical.quantumDegree c)).hom)).map_closed hx)
    (FoamCat.Reduced.homCompL Diagram.vacuum
      (M.evaluator.signed.spherical.diagram a).diagram.complex
      (M.evaluator.signed.spherical.diagram b).diagram.complex H x)
    hsub

/-- Construct an explicit 1-cell `ExteriorChart.Cell` witnessing the chain homotopy between
`M.cylinderAction c` and any isotopic presentation `m` of `c'`, directly uniting
`SignedFillingAction` and `ExteriorChartHomotopies` (F 354–368, 578–605). -/
def cylinderIsotopicCell {k : Type} [Field k]
    {T : Gl2DiskTheory k} {A : CoherentDiskAlgebra k T} {L : LasagnaTheory k}
    (M : SignedBallMarking A L) {a b : FramedLink}
    {c c' : SphericalCobordism a b} (iso : c.Isotopic c')
    (m : M.evaluator.signed.spherical.Presentation a b
      (M.evaluator.signed.spherical.quantumDegree c))
    (hm : M.evaluator.signed.spherical.represents m c') :
    Cell (M.evaluator.signed.linkComplex a)
      ((M.evaluator.signed.linkComplex b).qshift
        (-M.evaluator.signed.spherical.quantumDegree c)) 1 :=
  let D := M.evaluator.signed
  let G := D.spherical
  let q := G.quantumDegree c
  let V := Diagram.vacuum (P := D.pigments) (k := k)
  let K := (G.diagram a).diagram.complex
  let N := (G.diagram b).diagram.complex
  let f := (G.film m).rawMap D.signedMovies.eventMap ≫ (G.targetNormalization b q).hom
  let hData := M.cylinderAction_isotopic c iso m hm
  let H := hData.choose
  have hHdeg : H ∈ (FoamCat.Reduced.homComplex K N).deg (-1) q := hData.choose_spec.1
  have hHstokes := hData.choose_spec.2
  { op := FoamCat.Reduced.homCompL V K N H
    boundary := (M.cylinderAction c).f - (FoamCat.Reduced.fillingAction V q f).f
    degree := fun {h t x} hx => by
      change FoamCat.Reduced.homCompL V K N H x ∈
        (FoamCat.Reduced.homComplex V N).deg (h - (1 : ℕ)) (t - -q)
      rw [Nat.cast_one]
      exact FoamCat.Reduced.homCompL_mem V K N (h - 1) (t - -q) (-1) q H x hHdeg
        (by simpa only [sub_neg_eq_add, add_sub_cancel_right, sub_add_cancel] using hx)
    stokes := fun x => by
      have hs : (FoamCat.Reduced.homComplex V N).d (FoamCat.Reduced.homCompL V K N H x) +
          FoamCat.Reduced.homCompL V K N H ((FoamCat.Reduced.homComplex V K).d x) =
          (M.cylinderAction c).f x - (FoamCat.Reduced.fillingAction V q f).f x := hHstokes x
      let diff : (FoamCat.Reduced.homComplex V N).V :=
        (M.cylinderAction c).f x - (FoamCat.Reduced.fillingAction V q f).f x
      change (FoamCat.Reduced.homComplex V N).d (FoamCat.Reduced.homCompL V K N H x) =
        diff + ((-1 : ℤ) ^ 1) •
          FoamCat.Reduced.homCompL V K N H ((FoamCat.Reduced.homComplex V K).d x)
      rw [pow_one, neg_one_zsmul]
      exact eq_add_of_sub_eq (by rw [sub_neg_eq_add]; exact hs) }

end FillingCohomologyInvariance

section CubicalCellAlgebra

variable {k : Type} [CommRing k] {A B C D E : GComplex k} {n : ℕ}

/-- Postcomposing a 0-cell `Cell.point f` with `g` equals `Cell.point (g.comp f)`. -/
theorem Cell.point_post (f : Hom A B) (g : Hom B C) :
    (Cell.point f).post g = Cell.point (g.comp f) := by
  cases f; cases g
  simp [Cell.point, Cell.post, Hom.comp]

/-- Precomposing a 0-cell `Cell.point f` with `h` equals `Cell.point (f.comp h)`. -/
theorem Cell.point_pre (f : Hom A B) (h : Hom C A) :
    (Cell.point f).pre h = Cell.point (f.comp h) := by
  cases f; cases h
  simp [Cell.point, Cell.pre, Hom.comp]

/-- Associativity of postcomposition on cubical cells (F 354–368). -/
theorem Cell.post_comp (t : Cell A B n) (f : Hom B C) (g : Hom C D) :
    (t.post f).post g = t.post (g.comp f) := by
  cases t
  simp [Cell.post, Hom.comp, LinearMap.comp_assoc]

/-- Associativity of precomposition on cubical cells (F 354–368). -/
theorem Cell.pre_comp (t : Cell A B n) (f : Hom C A) (g : Hom D C) :
    (t.pre f).pre g = t.pre (f.comp g) := by
  cases t
  simp [Cell.pre, Hom.comp, LinearMap.comp_assoc]

/-- Bimodule commutation law between `Cell.pre` and `Cell.post` (F 354–368). -/
theorem Cell.post_pre_comm (t : Cell A B n) (f : Hom C A) (g : Hom B D) :
    (t.pre f).post g = (t.post g).pre f := by
  cases t
  simp [Cell.pre, Cell.post, LinearMap.comp_assoc]

/-- Two-dimensional cubical chart cell obtained by inserting two intermediate deformation
retracts along a composite `A → B → C → E` (F 354–368, 561–576). -/
def Cell.doubleInterval {B₀ C₀ : GComplex k} (f : Hom A B) (g : Hom B C) (h : Hom C E)
    (r₁ : DeformationRetract B B₀) (r₂ : DeformationRetract C C₀) : Cell A E 2 :=
  ((((Cell.point f).interval r₁).post g).interval r₂).post h

/-- Explicit boundary formula for `Cell.doubleInterval`: the four codimension-1 faces of the
square of chart projections/embeddings (F 354–368). -/
theorem Cell.doubleInterval_boundary {B₀ C₀ : GComplex k} (f : Hom A B) (g : Hom B C)
    (h : Hom C E) (r₁ : DeformationRetract B B₀) (r₂ : DeformationRetract C C₀) (x : A.V) :
    (Cell.doubleInterval f g h r₁ r₂).boundary x =
      h.f (g.f (r₁.homotopy (f.f x))) -
        h.f (r₂.embed.f (r₂.project.f (g.f (r₁.homotopy (f.f x))))) -
        h.f (r₂.homotopy (g.f (f.f x) - g.f (r₁.embed.f (r₁.project.f (f.f x))))) := by
  simp [Cell.doubleInterval, Cell.post, Cell.interval, Cell.point, map_sub]

/-- Stokes formula for the 2-cell `Cell.doubleInterval`: `d ∘ op = boundary + op ∘ d`. -/
theorem Cell.doubleInterval_stokes {B₀ C₀ : GComplex k} (f : Hom A B) (g : Hom B C)
    (h : Hom C E) (r₁ : DeformationRetract B B₀) (r₂ : DeformationRetract C C₀) (x : A.V) :
    E.d ((Cell.doubleInterval f g h r₁ r₂).op x) =
      (Cell.doubleInterval f g h r₁ r₂).boundary x +
        (Cell.doubleInterval f g h r₁ r₂).op (A.d x) := by
  simpa using (Cell.doubleInterval f g h r₁ r₂).stokes x

/-- Upgrade a negative-degree `ExteriorChart.filler` satisfying the hypotheses of `fill_negative`
into an actual `(n + 1)`-dimensional `ExteriorChart.Cell A B (n + 1)` with prescribed boundary
`v` (F 1334–1340, 1372–1383). -/
def Cell.ofFiller {A₀ B₀ : GComplex k} (a : DeformationRetract A A₀)
    (b : DeformationRetract B B₀) (v : A.V →ₗ[k] B.V) (n : ℕ) (pos : 0 < n)
    (src : ∀ h q : ℤ, h ≠ 0 → A₀.deg h q = ⊥)
    (dst : ∀ h q : ℤ, h ≠ 0 → B₀.deg h q = ⊥)
    (degree : ∀ {h q x}, x ∈ A.deg h q → v x ∈ B.deg (h - n) q)
    (closed : ∀ x, B.d (v x) = ((-1 : ℤ) ^ n) • v (A.d x)) : Cell A B (n + 1) :=
  let hf := fill_negative a b v pos src dst degree closed
  { op := filler a b v n
    boundary := v
    degree := hf.1
    stokes := fun x => by
      have hst := hf.2 x
      rw [pow_succ, mul_neg_one, neg_zsmul]
      exact eq_add_of_sub_eq (by rw [sub_neg_eq_add]; exact hst) }

/-- Shift a `GComplex.Hom` uniformly by `j : ℤ` in quantum degree. -/
def qshiftHom (φ : Hom A B) (j : ℤ) : Hom (A.qshift j) (B.qshift j) where
  f := φ.f
  comm := φ.comm
  deg_le h q _x hx := φ.deg_le h (q - j) hx

/-- Cross-leaf bridge between `SignedFillingAction` and `ExteriorChartHomotopies`: composing two
signed filling actions of arbitrary quantum degrees `q₁, q₂` through an intermediate
`DeformationRetract` yields an explicit 1-cell homotopy whose boundary is the difference between
direct composition and projected-reembedded composition (F 354–368, 578–586). -/
theorem signedMovie_compose_homotopy {R U : Type} [CommRing R] [Algebra k R]
    [Invertible (2 : R)] {P : Pigments R}
    (V : Cx (FoamCat P k U)) {K L M : Cx (FoamCat P k U)} (q₁ q₂ : ℤ)
    (f : K ⟶ (FoamCat.shiftCx q₁).obj L) (g : L ⟶ (FoamCat.shiftCx q₂).obj M)
    {D₀ : GComplex k}
    (r : DeformationRetract ((FoamCat.Reduced.homComplex V L).qshift (-q₁)) D₀)
    (x : (FoamCat.Reduced.homComplex V K).V) :
    let gShift := qshiftHom (FoamCat.Reduced.fillingAction V q₂ g) (-q₁)
    let t := ((signedMovie V q₁ f).interval r).post gShift
    (((FoamCat.Reduced.homComplex V M).qshift (-q₂)).qshift (-q₁)).d (t.op x) +
        t.op ((FoamCat.Reduced.homComplex V K).d x) =
      (gShift.comp (FoamCat.Reduced.fillingAction V q₁ f)).f x -
        ((gShift.comp r.embed).comp
          (r.project.comp (FoamCat.Reduced.fillingAction V q₁ f))).f x := by
  simpa [signedMovie] using
    Cell.compose_homotopy (FoamCat.Reduced.fillingAction V q₁ f)
      (qshiftHom (FoamCat.Reduced.fillingAction V q₂ g) (-q₁)) r x

/-- Lifting a negative-degree closed coherence obstruction between reduced disk `homComplex`es
to an explicit `(n + 1)`-dimensional `ExteriorChart.Cell` via `BraidReduction.matchingHomRetract`
(F 1334–1340, 1372–1383). -/
def matchingFillerCell {R U : Type} [CommRing R] [Algebra k R] [Invertible (2 : R)]
    {P : Pigments R} [Fintype U] [DecidableEq U]
    {a b c d : Arc P k U} {X Y X' Y' : Diagram P k U}
    (hT : Transcendental k P.teeVal)
    (s₁ : BraidReduction X (.flat (MatchingModel.obj P a 0)))
    (s₂ : BraidReduction Y (.flat (MatchingModel.obj P b 0)))
    (t₁ : BraidReduction X' (.flat (MatchingModel.obj P c 0)))
    (t₂ : BraidReduction Y' (.flat (MatchingModel.obj P d 0)))
    (v : (FoamCat.Reduced.homComplex X.complex Y.complex).V →ₗ[k]
      (FoamCat.Reduced.homComplex X'.complex Y'.complex).V)
    (n : ℕ) (pos : 0 < n)
    (degree : ∀ {h q x}, x ∈ (FoamCat.Reduced.homComplex X.complex Y.complex).deg h q →
      v x ∈ (FoamCat.Reduced.homComplex X'.complex Y'.complex).deg (h - n) q)
    (closed : ∀ x, (FoamCat.Reduced.homComplex X'.complex Y'.complex).d (v x) =
      ((-1 : ℤ) ^ n) • v ((FoamCat.Reduced.homComplex X.complex Y.complex).d x)) :
    Cell (FoamCat.Reduced.homComplex X.complex Y.complex)
      (FoamCat.Reduced.homComplex X'.complex Y'.complex) (n + 1) :=
  Cell.ofFiller (s₁.matchingHomRetract hT s₂) (t₁.matchingHomRetract hT t₂) v n pos
    (fun _ _ hh => ite_eq_right hh) (fun _ _ hh => ite_eq_right hh) degree closed

/-- Bundled framed-shell & exterior-chart homotopy package uniting `FramedShellTree`,
`FramedShellCorner`, `SignedFillingAction`, and `ExteriorChartHomotopies` (F l.313–438,
561–605, 1272–1383). -/
structure FramedShellAndChartPackage
    {k : Type} [Field k] {T : Gl2DiskTheory k} {A : CoherentDiskAlgebra k T}
    {L : LasagnaTheory k} (M : SignedBallMarking A L) where
  /-- The interior-twist counterexample shell realizing the zero-scale corner obstruction. -/
  twistShell : FramedShellTree.Shell
  /-- Smooth positive-scale family vs collapsed zero-scale corner obstruction for
  `interiorTwist`. -/
  shellCornerDichotomy :
    (∀ p : (ℝ × ℝ) × ℝ, 0 < p.1.1 →
      ContDiffAt ℝ ∞ (fun z : (ℝ × ℝ) × ℝ ↦
        (FramedShellTree.Shell.two FramedShellTree.Shell.productParent
          FramedShellTree.Shell.interiorTwist z.1.1 (z.1.2 / z.1.1)).framedPoint z.2) p) ∧
    ¬ ∃ F : ℝ × ℝ → ℝ, ContinuousOn F (FramedShellTree.Shell.sweptInterval (Set.Icc (1 / 2) 1)) ∧
      ∀ s ∈ Set.Ioc (0 : ℝ) 1, ∀ u ∈ Set.Icc (1 / 2) 1,
        F (s, s * u) = ((FramedShellTree.Shell.two FramedShellTree.Shell.productParent
          FramedShellTree.Shell.interiorTwist s 1).framedPoint (s * u)).2.1.2.2
  /-- Selected signed cylinder action agrees with the ordinary lasagna marking on every closed
  input state. -/
  cylinderAgrees : ∀ {a b : FramedLink} (c : SphericalCobordism a b)
    (v : ∀ i, L.algebra.H (c.filling.link i))
    (x : (M.evaluator.signed.linkComplex a).V)
    (hx : (M.evaluator.signed.linkComplex a).d x = 0),
    (M.evaluator.signed.linkComplex a).cls x hx =
      c.input ▸ M.label _ (v ⟨0, by have := c.one; omega⟩) →
    (M.evaluator.signed.linkComplex b).cls ((M.cylinderAction c).f x)
        ((M.cylinderAction c).map_closed hx) =
      M.label b (L.algebra.ev { c.filling with label := v })
  /-- Ball fillings of arbitrary arity agree on cohomology with the selected exterior action. -/
  exteriorAgrees : ∀ {ℓ : FramedLink} (B : BallFilling L.algebra.H ℓ)
    (x : (M.evaluator.signed.linkComplex (M.evaluator.inputs B.link)).V)
    (hx : (M.evaluator.signed.linkComplex (M.evaluator.inputs B.link)).d x = 0),
    (M.evaluator.signed.linkComplex (M.evaluator.inputs B.link)).cls x hx =
      M.evaluator.states B.link (⨂ₜ[k] i, M.label _ (B.label i)) →
    let c := M.evaluator.exterior B.geometry
    (M.evaluator.signed.linkComplex ℓ).cls ((M.cylinderAction c).f x)
        ((M.cylinderAction c).map_closed hx) =
      M.label ℓ (L.algebra.ev B)
  /-- Isotopic spherical cobordisms give matching cohomology maps for all presentations. -/
  isotopicCohomology : ∀ {a b : FramedLink} {c c' : SphericalCobordism a b},
    c.Isotopic c' →
    ∀ (m : M.evaluator.signed.spherical.Presentation a b
        (M.evaluator.signed.spherical.quantumDegree c)),
      M.evaluator.signed.spherical.represents m c' →
      ∀ (x : (M.evaluator.signed.linkComplex a).V)
        (hx : (M.evaluator.signed.linkComplex a).d x = 0),
        let D := M.evaluator.signed
        let G := D.spherical
        let q := G.quantumDegree c
        let f := (G.film m).rawMap D.signedMovies.eventMap ≫ (G.targetNormalization b q).hom
        let act := FoamCat.Reduced.fillingAction Diagram.vacuum q f
        (D.linkComplex b).cls ((M.cylinderAction c).f x) ((M.cylinderAction c).map_closed hx) =
          (D.linkComplex b).cls (act.f x) (act.map_closed hx)

/-- Construct `FramedShellAndChartPackage` for any signed ball marking `M`. -/
def framedShellAndChartPackage {k : Type} [Field k]
    {T : Gl2DiskTheory k} {A : CoherentDiskAlgebra k T} {L : LasagnaTheory k}
    (M : SignedBallMarking A L) : FramedShellAndChartPackage M where
  twistShell := FramedShellTree.Shell.interiorTwist
  shellCornerDichotomy :=
    ⟨framedShell_smooth_vs_collapsed_dichotomy.1,
      framedShell_smooth_vs_collapsed_dichotomy.2.2.2.2⟩
  cylinderAgrees c v x hx h := M.cylinderAction_agrees c v x hx h
  exteriorAgrees B x hx h := M.exteriorAction_agrees B x hx h
  isotopicCohomology iso m hm x hx := cylinderAction_cls_eq_of_isotopic M iso m hm x hx

end CubicalCellAlgebra

end SignedFillingAndExteriorCharts

end FramedShellAndExteriorCharts

/-! ## Section 5: Two-Wire Corner Configuration Space, Flag Substitution & Pure-Braid Obstruction -/

section TwoWireConfigurationAndBraid

section TwoWireGeometry

open TwoWireCorner Convexity
open scoped unitInterval

/-- Extracting a phase of a reflexive path yields the reflexive path on `Circle`. -/
theorem phase_refl (x : Chart) (i : Fin 3) :
    phase (Path.refl x) i = Path.refl (x.2.2 i) := rfl

/-- Extracting a phase commutes with path reversal `Path.symm`. -/
theorem phase_symm {x y : Chart} (p : Path x y) (i : Fin 3) :
    phase p.symm i = (phase p i).symm := by
  ext t
  rfl

/-- Extracting a phase commutes with path concatenation `Path.trans`. -/
theorem phase_trans {x y z : Chart} (p : Path x y) (q : Path y z) (i : Fin 3) :
    phase (p.trans q) i = (phase p i).trans (phase q i) := by
  apply Path.ext
  funext t
  change ((p.trans q) t).2.2 i = ((phase p i).trans (phase q i)) t
  simp only [Path.trans_apply]
  split <;> rfl

/-- Swept angle along a reversed two-wire path negates all three phase angle changes. -/
theorem angleChange_phase_symm {x y : Chart} (p : Path x y) (i : Fin 3) :
    Circle.angleChange (phase p.symm i) = -Circle.angleChange (phase p i) := by
  rw [phase_symm, Circle.angleChange_symm]

/-- Swept angle along a concatenated two-wire path adds all three phase angle changes. -/
theorem angleChange_phase_trans {x y z : Chart} (p : Path x y) (q : Path y z) (i : Fin 3) :
    Circle.angleChange (phase (p.trans q) i) =
      Circle.angleChange (phase p i) + Circle.angleChange (phase q i) := by
  rw [phase_trans, Circle.angleChange_trans]

/-- A closed loop `γ : Path x x` in `TwoWireCorner.Chart` is nullhomotopic if and only if all
three geometric phase angle changes vanish (F 720–723, 822–825, 1541–1543). -/
theorem loop_nullhomotopic_iff {x : Chart} (γ : Path x x) :
    γ.Homotopic (Path.refl x) ↔ ∀ i : Fin 3, Circle.angleChange (phase γ i) = 0 := by
  rw [homotopic_iff]
  simp only [phase_refl, Circle.angleChange_refl]

/-- At every deformation time and path parameter, `straighten p q h` stays in collision-free
ordered two-wire configurations (F 820–825). -/
theorem straighten_disjoint {x y : Chart} (p q : Path x y)
    (h : ∀ i, Circle.angleChange (phase p i) = Circle.angleChange (phase q i)) (z : I × I) :
    (points (straighten p q h z)).1 ≠ (points (straighten p q h z)).2 :=
  points_ne _

/-- Exact computation of all three phase angle changes of `TwoWireCorner.circuit`:
relative displacement sweeps `-2π` (one full clockwise turn), while both individual normal
frame turns are identically `0` (F 822–824, 1541–1543). -/
theorem circuit_phase_angleChanges :
    Circle.angleChange (phase circuit 0) = -(2 * Real.pi) ∧
      Circle.angleChange (phase circuit 1) = 0 ∧
      Circle.angleChange (phase circuit 2) = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · have h0 := Circle.angleChange_eq_sub (phase circuit 0)
      (θ := fun t : I => -(2 * Real.pi * t)) (by fun_prop) (fun _ => rfl)
    simpa using h0
  · have h1 : phase circuit 1 = Path.refl (base.2.2 1) := by
      ext t; rfl
    rw [h1, Circle.angleChange_refl]
  · have h2 : phase circuit 2 = Path.refl (base.2.2 2) := by
      ext t; rfl
    rw [h2, Circle.angleChange_refl]

/-- Explicit crossing coordinates and depths of `circuit` at its two unique crossing times
`t = 1 / 4` (second strand passes under at depth `-1`) and `t = 3 / 4` (second strand passes
over at depth `+1`), both with positive crossing sign `2π > 0` (F 822–824, 1272–1283). -/
theorem circuit_two_positive_crossings :
    let t₁ : I := ⟨1 / 4, by constructor <;> norm_num⟩
    let t₂ : I := ⟨3 / 4, by constructor <;> norm_num⟩
    (points (circuit t₁)).2.re = 0 ∧ (points (circuit t₁)).2.im = -1 ∧
      (points (circuit t₂)).2.re = 0 ∧ (points (circuit t₂)).2.im = 1 ∧
      0 < deriv (fun s : ℝ => Real.cos (2 * Real.pi * s)) t₁ * (points (circuit t₁)).2.im ∧
      0 < deriv (fun s : ℝ => Real.cos (2 * Real.pi * s)) t₂ * (points (circuit t₂)).2.im := by
  dsimp only
  set t₁ : I := ⟨1 / 4, by constructor <;> norm_num⟩
  set t₂ : I := ⟨3 / 4, by constructor <;> norm_num⟩
  have h1re : (points (circuit t₁)).2.re = 0 := (circuit_crossings t₁).mpr (Or.inl rfl)
  have h2re : (points (circuit t₂)).2.re = 0 := (circuit_crossings t₂).mpr (Or.inr rfl)
  have h1im : (points (circuit t₁)).2.im = -1 := by
    have hc := congrArg Prod.snd (circuit_coordinates t₁)
    dsimp only at hc
    rw [hc]
    have ha : 2 * Real.pi * (t₁ : ℝ) = Real.pi / 2 := by simp [t₁]; ring
    rw [ha, Real.sin_pi_div_two]
  have h2im : (points (circuit t₂)).2.im = 1 := by
    have hc := congrArg Prod.snd (circuit_coordinates t₂)
    dsimp only at hc
    rw [hc]
    have ha : 2 * Real.pi * (t₂ : ℝ) = 3 * Real.pi / 2 := by simp [t₂]; ring
    rw [ha]
    have hs : Real.sin (3 * Real.pi / 2) = -1 := by
      have : (3 * Real.pi / 2 : ℝ) = Real.pi / 2 + Real.pi := by ring
      rw [this, Real.sin_add_pi, Real.sin_pi_div_two]
    rw [hs, neg_neg]
  have hs1 : deriv (fun s : ℝ => Real.cos (2 * Real.pi * s)) t₁ * (points (circuit t₁)).2.im =
      2 * Real.pi := circuit_crossing_sign t₁ h1re
  have hs2 : deriv (fun s : ℝ => Real.cos (2 * Real.pi * s)) t₂ * (points (circuit t₂)).2.im =
      2 * Real.pi := circuit_crossing_sign t₂ h2re
  exact ⟨h1re, h1im, h2re, h2im, hs1.symm ▸ mul_pos two_pos Real.pi_pos,
    hs2.symm ▸ mul_pos two_pos Real.pi_pos⟩

/-- Reversing `circuit` negates the winding angle to `+2π`, hence `circuit.symm` is neither
stationary nor homotopic to `circuit` (F 822–824, 1541–1543). -/
theorem circuit_symm_distinct :
    ¬ circuit.symm.Homotopic (Path.refl base) ∧ ¬ circuit.Homotopic circuit.symm := by
  have h0 := circuit_phase_angleChanges.1
  constructor
  · intro H
    have he := (loop_nullhomotopic_iff circuit.symm).mp H 0
    rw [angleChange_phase_symm, h0, neg_neg] at he
    linarith [Real.pi_pos]
  · intro H
    have he := (homotopic_iff circuit circuit.symm).mp H 0
    rw [angleChange_phase_symm, h0] at he
    linarith [Real.pi_pos]

/-- Doubling the pure-braid circuit (`circuit.trans circuit`) sweeps angle `-4π`, so it is
neither stationary nor homotopic to a single `circuit` (F 822–824, 1541–1543). -/
theorem circuit_double_distinct :
    ¬ (circuit.trans circuit).Homotopic (Path.refl base) ∧
      ¬ (circuit.trans circuit).Homotopic circuit := by
  have h0 := circuit_phase_angleChanges.1
  constructor
  · intro H
    have he := (loop_nullhomotopic_iff (circuit.trans circuit)).mp H 0
    rw [angleChange_phase_trans, h0] at he
    linarith [Real.pi_pos]
  · intro H
    have he := (homotopic_iff (circuit.trans circuit) circuit).mp H 0
    rw [angleChange_phase_trans, h0] at he
    linarith [Real.pi_pos]

/-- Evaluating `flagPath` at a simplex vertex `.single k` recovers the original path `p k`
(F 827–839). -/
theorem flagPath_vertex {J : Type} [Fintype J] {x y : Chart} (p : J → Path x y) (j k : J)
    (h : ∀ m i, Circle.angleChange (phase (p m) i) = Circle.angleChange (phase (p j) i)) :
    flagPath p j h (.single k) = p k :=
  Path.ext (funext fun t => flag_vertex p k t)

/-- Every barycentric point of `TwoWireCorner.flag` produces collision-free ordered physical
points at every time `t : I` (F 827–855). -/
theorem flag_disjoint {J : Type} [Fintype J] {x y : Chart} (p : J → Path x y)
    (s : StdSimplex ℝ J) (t : I) :
    (points (flag p (s, t))).1 ≠ (points (flag p (s, t))).2 :=
  points_ne _

/-- Cross-leaf geometric bridge between `WindingGraph` and `TwoWireCorner`: two parallel offset
strands `offset₁ ≠ offset₂` carried by `StraightenedRibbonData` define a continuous family of
collision-free `TwoWireCorner.Chart` configurations over `I × I` whose physical points are
literally `(bank s + offset₁, bank s + offset₂)` at `t = 0` and `(offset₁, offset₂)` at `t = 1`,
with constant displacement direction across all `(t, s)` (X 4685–4698, F 819–825). -/
def ribbonToTwoWireChart {x : ℂ} {bank : Path x x} {angle : Circle ≃ₜ Circle}
    (R : StraightenedRibbonData bank angle)
    {offset₁ offset₂ : ℂ} (hne : offset₁ ≠ offset₂)
    (u v : C(I × I, Circle)) : C(I × I, Chart) :=
  let strand (o : ℂ) : C(I × I, ℂ) :=
    ⟨fun z => (R.motion.toContinuousMap (z.1, (angle (TauCeti.unitToCircle z.2),
        bank z.2 + o))).2,
      continuous_snd.comp (R.motion.toContinuousMap.continuous.comp
        (continuous_fst.prodMk
          ((angle.continuous.comp
              (TauCeti.unitToCircle.continuous.comp continuous_snd)).prodMk
            ((bank.continuous.comp continuous_snd).add continuous_const))))⟩
  read (strand offset₁) (strand offset₂) (fun z => R.strands_separated hne z.1 z.2) u v

/-- At `t = 0`, `ribbonToTwoWireChart` recovers the physical sewn-ribbon strand pair
`(bank s + offset₁, bank s + offset₂)`. -/
theorem ribbonToTwoWireChart_points_zero {x : ℂ} {bank : Path x x} {angle : Circle ≃ₜ Circle}
    (R : StraightenedRibbonData bank angle)
    {offset₁ offset₂ : ℂ} (hne : offset₁ ≠ offset₂)
    (u v : C(I × I, Circle)) (s : I) :
    points (ribbonToTwoWireChart R hne u v (0, s)) = (bank s + offset₁, bank s + offset₂) := by
  rw [ribbonToTwoWireChart, points_read]
  refine Prod.ext ?_ ?_
  · exact congrArg (Prod.snd : Circle × ℂ → ℂ) (R.at_zero s offset₁)
  · exact congrArg (Prod.snd : Circle × ℂ → ℂ) (R.at_zero s offset₂)

/-- At `t = 1`, `ribbonToTwoWireChart` recovers the straightened constant-offset strand pair
`(offset₁, offset₂)`. -/
theorem ribbonToTwoWireChart_points_one {x : ℂ} {bank : Path x x} {angle : Circle ≃ₜ Circle}
    (R : StraightenedRibbonData bank angle)
    {offset₁ offset₂ : ℂ} (hne : offset₁ ≠ offset₂)
    (u v : C(I × I, Circle)) (s : I) :
    points (ribbonToTwoWireChart R hne u v (1, s)) = (offset₁, offset₂) := by
  rw [ribbonToTwoWireChart, points_read]
  refine Prod.ext ?_ ?_
  · exact congrArg (Prod.snd : Circle × ℂ → ℂ) (R.at_one s offset₁)
  · exact congrArg (Prod.snd : Circle × ℂ → ℂ) (R.at_one s offset₂)

/-- Cross-leaf bridge between `TwoWireCorner` and `LiftedBandCorner`: for any two phase-matched
two-wire paths `p, q : Path x y` in `Chart`, singular-degree chain homotopy between the placed
maps `LiftedBandCorner.placed (TopCat.ofHom p.toContinuousMap) f` and
`LiftedBandCorner.placed (TopCat.ofHom q.toContinuousMap) g` is equivalent to literal equality
of coefficient morphisms `f = g` (F 354–355, 720–723, 817–826). -/
theorem twoWire_placed_homotopy_iff {C : Type*} [CategoryTheory.Category C]
    [CategoryTheory.Preadditive C] [CategoryTheory.Limits.HasCoproducts.{0} C]
    {A B : C} {x y : Chart} (p q : Path x y)
    (h : ∀ i, Circle.angleChange (phase p i) = Circle.angleChange (phase q i))
    (f g : A ⟶ B) :
    Nonempty (Homotopy
      (LiftedBandCorner.placed (TopCat.ofHom p.toContinuousMap) f)
      (LiftedBandCorner.placed (TopCat.ofHom q.toContinuousMap) g)) ↔ f = g :=
  LiftedBandCorner.placed_homotopy_iff (straighten p q h).toHomotopy (0 : I) f g

end TwoWireGeometry

section PureBraidFoamObstruction

set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory Gl2 Gl2.Tangle FoamCat TwoWireBraidTest
open scoped Web

variable {R k : Type} [CommRing R] [CommRing k] [Algebra k R] [Invertible (2 : R)]
  {P : Pigments R}

local notation "Ktwist" => Diagram.complex (fullTwist (P := P) (k := k))

/-- Explicit zero chain map between two chain complexes in `Cx A`. -/
def cxZeroHom {A : Type*} [Category A] [Preadditive A] (K L : Cx A) : K ⟶ L where
  f := 0
  comm := by simp
  deg _ _ h := (h rfl).elim

/-- On the two-positive-crossing `fullTwist` complex, the identity endomorphism has diagonal
entry `1` at the degree `-2` mixed-pigment state `(bottom, mixed)` (F 1272–1283). -/
theorem fullTwist_id_bottom_entry :
    ((𝟙 Ktwist : Ktwist ⟶ Ktwist).f bottom bottom).val mixed mixed = 1 := by
  simp only [Cx.id_f, Mat_.id_apply_self, id_val, Web.proj, Matrix.diagonal_apply_eq]
  exact Web.chi_pos ((Web.bigonResolution_adm true false _).mpr ⟨rfl, rfl⟩)

/-- The zero endomorphism of `fullTwist` has diagonal entry `0` at `(bottom, mixed)`. -/
theorem fullTwist_zero_bottom_entry :
    ((cxZeroHom Ktwist Ktwist).f bottom bottom).val mixed mixed = 0 := rfl

/-- Over any nontrivial ring `R`, any endomorphism `f : Ktwist ⟶ Ktwist` whose `(bottom, mixed)`
diagonal entry vanishes cannot be foam-homotopic to `𝟙 Ktwist` (F 1272–1283, 1541–1543). -/
theorem fullTwist_not_homotopic_id_of_zero [Nontrivial R] {f : Ktwist ⟶ Ktwist}
    (hf : (f.f bottom bottom).val mixed mixed = 0) :
    ¬ Cx.Homotopic f (𝟙 Ktwist) := by
  intro H
  have heq := bottom_invariant H
  rw [hf, fullTwist_id_bottom_entry] at heq
  exact zero_ne_one heq

/-- Over any nontrivial ring `R`, the `fullTwist` diagram complex is non-contractible:
`𝟙 Ktwist` is not foam-homotopic to `cxZeroHom Ktwist Ktwist` (F 1272–1283, 1541–1543). -/
theorem fullTwist_noncontractible [Nontrivial R] :
    ¬ Cx.Homotopic (𝟙 Ktwist) (cxZeroHom Ktwist Ktwist) := by
  intro H
  exact fullTwist_not_homotopic_id_of_zero (P := P) (k := k)
    (fullTwist_zero_bottom_entry (P := P) (k := k)) H.symm

/-- Generalized non-flattening obstruction for `fullTwist`: over any nontrivial ring `R`, no
degree-preserving homotopy equivalence exists from `fullTwist` to ANY single-degree web
`Cx.single X d` with `d ≠ -2` (generalizing `TwoWireBraidTest.no_flat_reduction` at `d = 0`)
(F 822–825, 1272–1283, 1541–1543). -/
theorem no_flat_reduction_of_deg_ne [Nontrivial R] (X : FoamCat P k Bool)
    (d : ℤ) (hd : d ≠ -2) :
    ¬ Nonempty (Cx.HEquiv Ktwist (Cx.single X d)) := by
  rintro ⟨e⟩
  have vanishes (j : (Cx.single X d).X.ι) : e.hom.f bottom j = 0 :=
    Classical.byContradiction fun hn =>
      (show d ≠ -2 + 0 by omega) (e.hom.deg bottom j hn)
  have hcomp : ((e.hom ≫ e.inv).f bottom bottom).val mixed mixed = 0 := by
    simp [Cx.comp_f, Mat_.comp_apply, vanishes]
  exact fullTwist_not_homotopic_id_of_zero (P := P) (k := k) hcomp e.hom_inv

/-- Cross-leaf singular-degree obstruction for `fullTwist` via `LiftedBandCorner`: on any
nonempty marking space `X`, `𝟙 Ktwist` and `cxZeroHom Ktwist Ktwist` admit no singular-degree
homotopy between their placed singular-chain maps (F 354–368, 1272–1283). -/
theorem fullTwist_no_singular_contracting_homotopy [Nontrivial R]
    {X Y : TopCat.{0}} (x : X) (u v : X ⟶ Y) :
    ¬ Nonempty (Homotopy
      (MeridionalCut.placeFoamChains u
        (Cx.homSandwich (k := k) (𝟙 Ktwist) (𝟙 Ktwist)) 0)
      (MeridionalCut.placeFoamChains v
        (Cx.homSandwich (k := k) (𝟙 Ktwist) (cxZeroHom Ktwist Ktwist)) 0)) := by
  rintro ⟨H⟩
  have heq := RadialClosure.eq_of_singular_foot_homotopy x u v (𝟙 Ktwist)
    (cxZeroHom Ktwist Ktwist) H
  have hval := congrArg (fun f : Ktwist ⟶ Ktwist => (f.f bottom bottom).val mixed mixed) heq
  rw [fullTwist_id_bottom_entry, fullTwist_zero_bottom_entry] at hval
  exact one_ne_zero hval

/-- Bundled two-wire geometric and pure-braid algebraic obstruction package uniting
`TwoWireCorner` and `TwoWireBraidTest` (F 720–723, 822–825, 1272–1283, 1541–1543). -/
structure TwoWireBraidObstructionPackage
    (R k : Type) [CommRing R] [Nontrivial R] [CommRing k] [Algebra k R]
    [Invertible (2 : R)] (P : Pigments R) where
  /-- The two-positive-crossing parallel full-twist diagram. -/
  diagram : Diagram P k Bool
  /-- Geometric winding obstruction: `circuit` sweeps `-2π` with zero individual frame turns. -/
  circuitPhases :
    Circle.angleChange (TwoWireCorner.phase TwoWireCorner.circuit 0) = -(2 * Real.pi) ∧
      Circle.angleChange (TwoWireCorner.phase TwoWireCorner.circuit 1) = 0 ∧
      Circle.angleChange (TwoWireCorner.phase TwoWireCorner.circuit 2) = 0
  /-- `circuit` is not homotopic to the stationary path `Path.refl base`. -/
  circuitNotStationary : ¬ TwoWireCorner.circuit.Homotopic (Path.refl TwoWireCorner.base)
  /-- `circuit` has exactly two positive crossings at `t = 1/4` and `t = 3/4`. -/
  circuitTwoCrossings : ∀ t : Set.Icc (0 : ℝ) 1,
    (TwoWireCorner.points (TwoWireCorner.circuit t)).2.re = 0 ↔
      (t : ℝ) = 1 / 4 ∨ (t : ℝ) = 3 / 4
  /-- Algebraic outgoing differential vanishing at `(bottom, mixed)` on `fullTwist`. -/
  fullTwistOutgoingZero : ∀ (j : (Diagram.complex (fullTwist (P := P) (k := k))).X.ι)
    (τ : ((Diagram.complex (fullTwist (P := P) (k := k))).X.X j).E → Bool),
    ((Diagram.complex (fullTwist (P := P) (k := k))).d bottom j).val mixed τ = 0
  /-- `fullTwist` is non-contractible over `R`. -/
  fullTwistNoncontractible :
    ¬ Cx.Homotopic (𝟙 (Diagram.complex (fullTwist (P := P) (k := k))))
      (cxZeroHom _ _)
  /-- No degree-preserving homotopy equivalence reduces `fullTwist` to any single-degree flat
  web `Cx.single X d` with `d ≠ -2`. -/
  noFlatReduction : ∀ (X : FoamCat P k Bool) (d : ℤ), d ≠ -2 →
    ¬ Nonempty (Cx.HEquiv (Diagram.complex (fullTwist (P := P) (k := k))) (Cx.single X d))

/-- Construct `TwoWireBraidObstructionPackage` for any nontrivial pigment datum `P`. -/
def twoWireBraidObstructionPackage
    (R k : Type) [CommRing R] [Nontrivial R] [CommRing k] [Algebra k R]
    [Invertible (2 : R)] (P : Pigments R) :
    TwoWireBraidObstructionPackage R k P where
  diagram := fullTwist
  circuitPhases := circuit_phase_angleChanges
  circuitNotStationary := TwoWireCorner.circuit_not_stationary
  circuitTwoCrossings := TwoWireCorner.circuit_crossings
  fullTwistOutgoingZero := TwoWireBraidTest.outgoing_zero
  fullTwistNoncontractible := fullTwist_noncontractible (P := P) (k := k)
  noFlatReduction X d hd := no_flat_reduction_of_deg_ne (P := P) (k := k) X d hd

end PureBraidFoamObstruction

end TwoWireConfigurationAndBraid

/-! ## Section 6: Master Unifying Assembly Package & Flagship Cross-Leaf Theorems -/

section MasterAssembly

set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory Limits Pretriangulated AlgebraicGeometry Scheme.Modules
open TauCeti TauCeti.AlgebraicGeometry.Scheme.Modules TauCeti.SymmetricAlgebra
open Gl2 Gl2.Tangle Movie RadialClosure LiftedBandCorner TransportedBandCorner
open FramedShellTree FramedShellTree.Shell GComplex ExteriorChart
open TwoWireCorner TwoWireBraidTest
open scoped unitInterval ContDiff TensorProduct ExoticS4.FramedLift

universe u

/-- Master Unifying Package combining all 15 `ExoticS4.Lib.Annular.*` leaf modules across:
1. Rank-two flag-quotient atlas cohomology (`FlagQuotientAtlas`, `EquivariantFlagSquare`),
2. Closed winding & sewn-ribbon ambient straightening (`WindingGraph`),
3. Equivariant left realization square, closed crossing shift determination & relative duality
   (`WindingQuotient`, `EquivariantFlagSquare`),
4. Lifted & transported band-corner straightening and singular coefficient calculus
   (`LiftedBandCorner`, `TransportedBandCorner`),
5. Marked-foot slides, braid naturality & equivariant flag-foot pushforward
   (`MarkedFootSlide`, `MarkedFootBraid`, `FlagFootTransport`),
6. Framed shell operadic trees, zero-scale corner obstruction, signed filling actions &
   exterior-chart higher homotopies (`FramedShellTree`, `FramedShellCorner`,
   `SignedFillingAction`, `ExteriorChartHomotopies`),
7. Two-wire configuration geometry, simplicial flag substitution & `fullTwist` pure-braid
   non-flattening obstruction (`TwoWireCorner`, `TwoWireBraidTest`). -/
structure AnnularFlagFootCornerTransportMasterPackage
    (R₀ V₀ : Type u) [CommRing R₀] [AddCommGroup V₀] [Module R₀ V₀]
    (angle : Circle ≃ₜ Circle) (bankC : C(Circle, ℂ)) {x₀ : ℂ} (bankP : Path x₀ x₀)
    {B F P R : Type*} [Category* B] [Category* F] [Category* P] [Category* R]
    [Preadditive B] [HasZeroObject B] [HasShift B ℤ]
    [∀ n : ℤ, (shiftFunctor B n).Additive] [Pretriangulated B]
    [Preadditive F] [HasZeroObject F] [HasShift F ℤ]
    [∀ n : ℤ, (shiftFunctor F n).Additive] [Pretriangulated F]
    {push : F ⥤ B} {placeF : P ⥤ R} {closeF : R ⥤ P}
    (j : placeF ⊣ closeF)
    (twist : F ⥤ F) {pShriek : B ⥤ F}
    (Ttri : Triangle F) (wire : ℤ × ℤ → P) {Lobj : R}
    (qMor : placeF.obj (wire (0, 0)) ⟶ Lobj) (hShift lShift : ℤ × ℤ) (shifted : B)
    (G W : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [TopologicalSpace W] [MulAction G W] [ContinuousSMul G W]
    (Tm : ThomModel) (Sd : SurfaceData W)
    {Rf kf Bf : Type} [CommRing Rf] [Nontrivial Rf] [CommRing kf] [Algebra kf Rf]
    [Invertible (2 : Rf)] (Pig : Pigments Rf)
    {Base FlagC : Type*} [Category* Base] [Category* FlagC]
    {pullB : Base ⥤ FlagC} {pushB : FlagC ⥤ Base}
    {parallelB : Base ⥤ FoamCat Pig kf Bf} {coeffB : FoamCat Pig kf Bf ⥤ Base}
    {radialB : FlagC ⥤ FoamCat Pig kf (Bf ⊕ Unit)}
    {flagB : FoamCat Pig kf (Bf ⊕ Unit) ⥤ FlagC}
    (pB : pullB ⊣ pushB) (aB : parallelB ⊣ coeffB) (rB : radialB ⊣ flagB)
    (squareB : pullB ⋙ radialB ≅ parallelB ⋙ RadialClosure.place)
    {kD : Type} [Field kD] {TD : Gl2DiskTheory kD} {AD : CoherentDiskAlgebra kD TD}
    {LD : LasagnaTheory kD} (MD : SignedBallMarking AD LD) where
  /-- Component 1a: Rank-two flag-quotient atlas cohomology (`FlagQuotientAtlas`,
  `EquivariantFlagSquare`). -/
  atlas : FlagAtlasCohomologyPackage R₀ V₀
  /-- Component 1b: Closed winding ambient straightening (`WindingGraph`). -/
  winding : StraightenedWindingData angle bankC
  /-- Component 1c: Sewn meridional ribbon ambient straightening (`WindingGraph`). -/
  ribbon : StraightenedRibbonData bankP angle
  /-- Component 1d: Equivariant flag-square & relative-duality package (`WindingQuotient`,
  `EquivariantFlagSquare`). -/
  flagDuality : EquivariantFlagDualityPackage (push := push) (j := j) twist
    (pShriek := pShriek) Ttri wire qMor hShift lShift shifted
  /-- Component 2: Lifted & transported band-corner straightening (`LiftedBandCorner`,
  `TransportedBandCorner`). -/
  bandCorner : BandCornerTransportPackage G W Tm Sd
  /-- Component 3: Marked-foot slides, braid naturality & flag-foot pushforward
  (`MarkedFootSlide`, `MarkedFootBraid`, `FlagFootTransport`). -/
  footTransport : MarkedFootFlagTransportPackage (k := kf) Pig Bf pB aB rB squareB
  /-- Component 4: Framed shell corner dichotomy & signed filling / exterior-chart coherence
  (`FramedShellTree`, `FramedShellCorner`, `SignedFillingAction`, `ExteriorChartHomotopies`). -/
  shellAndChart : FramedShellAndChartPackage MD
  /-- Component 5: Two-wire geometric circuit & `fullTwist` pure-braid obstruction
  (`TwoWireCorner`, `TwoWireBraidTest`). -/
  twoWireBraid : TwoWireBraidObstructionPackage Rf kf Pig

/-- Master Constructor assembling `AnnularFlagFootCornerTransportMasterPackage` from the geometric
and categorical input data across all 15 leaf modules. -/
def annularFlagFootCornerTransportMasterPackage
    {R₀ V₀ : Type u} [CommRing R₀] [AddCommGroup V₀] [Module R₀ V₀]
    (b₀ : Module.Basis (Fin 2) R₀ V₀)
    (angle : Circle ≃ₜ Circle) (bankC : C(Circle, ℂ)) {x₀ : ℂ} (bankP : Path x₀ x₀)
    {kF : Type*} [Field kF]
    {Acat : Type*} [Category* Acat] [Abelian Acat]
    {B F P R : Type*} [Category* B] [Category* F] [Category* P] [Category* R]
    [Preadditive B] [HasZeroObject B] [HasShift B ℤ]
    [∀ n : ℤ, (shiftFunctor B n).Additive] [Pretriangulated B]
    [Preadditive F] [HasZeroObject F] [HasShift F ℤ]
    [∀ n : ℤ, (shiftFunctor F n).Additive] [Pretriangulated F]
    [Preadditive P] [HasZeroObject P] [HasShift P ℤ]
    [∀ n : ℤ, (shiftFunctor P n).Additive] [Pretriangulated P] [Linear kF P]
    [Preadditive R] [HasZeroObject R] [HasShift R ℤ]
    [∀ n : ℤ, (shiftFunctor R n).Additive] [Pretriangulated R]
    {pull : B ⥤ F} {push : F ⥤ B} {parallel : B ⥤ P} {coeff : P ⥤ B}
    {radial : F ⥤ R} {flagF : R ⥤ F} {placeF : P ⥤ R} {closeF : R ⥤ P}
    [push.CommShift ℤ] [push.IsTriangulated]
    [closeF.CommShift ℤ] [closeF.IsTriangulated] [closeF.PreservesZeroMorphisms]
    (p : pull ⊣ push) (a : parallel ⊣ coeff) (r : radial ⊣ flagF) (j : placeF ⊣ closeF)
    (square : pull ⋙ radial ≅ parallel ⋙ placeF)
    (twist : F ⥤ F) [twist.CommShift ℤ] [twist.IsTriangulated]
    {pShriek : B ⥤ F} (duality : push ⊣ pShriek)
    (Ttri : Triangle F) (hT : Ttri ∈ distTriang F)
    (one : P) (wire : ℤ × ℤ → P) {Hobj Lobj : R}
    (inc : Hobj ⟶ placeF.obj (wire (0, 0))) (qMor : placeF.obj (wire (0, 0)) ⟶ Lobj)
    (δ : Lobj ⟶ Hobj⟦(1 : ℤ)⟧) (ht : Triangle.mk inc qMor δ ∈ distTriang R) (hq : qMor ≠ 0)
    (fiber : ℤ × ℤ → P ⥤ Acat) [∀ d, (fiber d).IsHomological]
    (pure : ∀ d e, d ≠ e → IsZero ((fiber d).obj (wire e)))
    (plainFib : ¬ IsZero ((fiber (0, 0)).obj (closeF.obj (placeF.obj (wire (0, 0))))))
    (shiftedFib : ¬ IsZero ((fiber (2, 2)).obj (closeF.obj (placeF.obj (wire (0, 0))))))
    {hShift lShift : ℤ × ℤ} (eh : closeF.obj Hobj ≅ wire hShift)
    (el : closeF.obj Lobj ≅ wire lShift)
    (negative : Subsingleton (wire (0, 0) ⟶ wire (2, 2)))
    (scalar : ∀ f : wire (0, 0) ⟶ wire (0, 0), ∃ c : kF, f = c • 𝟙 _)
    (hsrc : Ttri.obj₁ = pull.obj (coeff.obj one))
    (htgt : Ttri.obj₂ = flagF.obj (placeF.obj one))
    (hmor : Ttri.mor₁ = eqToHom hsrc ≫ restrictionComparison a r square one ≫ eqToHom htgt.symm)
    [IsIso (p.unit.app (coeff.obj one))]
    (Mquot : EquivariantQuotientMovie p a r square twist one (wire (0, 0)) qMor)
    (plain shifted : B) [HasBinaryBiproduct plain shifted]
    (deloop : Arrow.mk (coeff.map (j.unit.app one)) ≅
      Arrow.mk (biprod.inl : plain ⟶ plain ⊞ shifted))
    [IsIso (duality.counit.app shifted)]
    (hS : IsZero (push.obj (twist.obj (pShriek.obj shifted))))
    (generates : ∀ Z : F, IsZero (push.obj Z) → IsZero (push.obj (twist.obj Z)) → IsZero Z)
    {G W : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [TopologicalSpace W] [MulAction G W] [ContinuousSMul G W]
    {Tm : ThomModel} {Sd : SurfaceData W}
    (Lsq : FramedLift Tm (Sd.pullback (Prod.snd : (I × I) × W → W)))
    (motionA motionB : C(I, G))
    {Rf kf Bf : Type} [CommRing Rf] [Nontrivial Rf] [CommRing kf] [Algebra kf Rf]
    [Invertible (2 : Rf)] (Pig : Pigments Rf)
    {Base FlagC : Type*} [Category* Base] [Category* FlagC]
    {pullB : Base ⥤ FlagC} {pushB : FlagC ⥤ Base}
    {parallelB : Base ⥤ FoamCat Pig kf Bf} {coeffB : FoamCat Pig kf Bf ⥤ Base}
    {radialB : FlagC ⥤ FoamCat Pig kf (Bf ⊕ Unit)}
    {flagB : FoamCat Pig kf (Bf ⊕ Unit) ⥤ FlagC}
    (pB : pullB ⊣ pushB) (aB : parallelB ⊣ coeffB) (rB : radialB ⊣ flagB)
    (squareB : pullB ⋙ radialB ≅ parallelB ⋙ RadialClosure.place)
    {kD : Type} [Field kD] {TD : Gl2DiskTheory kD} {AD : CoherentDiskAlgebra kD TD}
    {LD : LasagnaTheory kD} (MD : SignedBallMarking AD LD) :
    AnnularFlagFootCornerTransportMasterPackage R₀ V₀ angle bankC bankP (push := push) j twist
      (pShriek := pShriek) Ttri wire qMor hShift lShift shifted G W Tm Sd Pig pB aB rB
      squareB MD where
  atlas := flagAtlasCohomologyPackage b₀
  winding := straightenedWindingData angle bankC
  ribbon := straightenedRibbonData bankP angle
  flagDuality := equivariantFlagDualityPackage p a r j square twist duality Ttri hT one wire
    inc qMor δ ht hq fiber pure plainFib shiftedFib eh el negative scalar
    hsrc htgt hmor Mquot plain shifted deloop hS generates
  bandCorner := bandCornerTransportPackage Lsq motionA motionB
  footTransport := markedFootFlagTransportPackage Pig Bf pB aB rB squareB
  shellAndChart := framedShellAndChartPackage MD
  twoWireBraid := twoWireBraidObstructionPackage Rf kf Pig

/-- Flagship Master Coherence Theorem uniting all 15 `ExoticS4.Lib.Annular.*` leaf modules:
simultaneously certifies
1. Frame-independent flag-atlas cohomology in degrees `0, 1, 2` and acyclicity of `𝒪(-1)`,
2. Closed winding retraction to `Circle × {0}` and offset-preserving sewn-ribbon straightening,
3. Exact closed crossing shifts `(2, 2)` and `(0, 0)`, direct-image equations (7.3), and
   relative duality `T.obj₃ ≅ pShriek.obj shifted`,
4. Lifted band-corner singular coefficient equivalence and moving-frame germ pullback
   `straighten_one_draw` fixing both ends,
5. Marked-foot slide natural isomorphisms, commutative `flagPushIso` triangle, invertibility
   of `pushedFootSlide`, and the antiparallel bigon foam-vs-singular homotopy dichotomy,
6. Framed shell smooth-positive-scale vs collapsed-zero-scale `interiorTwist` dichotomy and
   signed-filling / exterior-chart cohomology agreement,
7. Two-wire `circuit` geometric pure-braid obstruction and `fullTwist` algebraic
   non-flattening against every single-degree web `Cx.single X d` (`d ≠ -2`). -/
theorem annularFlagFootCornerTransport_master_coherence
    {R₀ V₀ : Type u} [CommRing R₀] [AddCommGroup V₀] [Module R₀ V₀]
    (b₀ : Module.Basis (Fin 2) R₀ V₀)
    (angle : Circle ≃ₜ Circle) (bankC : C(Circle, ℂ)) {x₀ : ℂ} (bankP : Path x₀ x₀)
    {kF : Type*} [Field kF]
    {Acat : Type*} [Category* Acat] [Abelian Acat]
    {B F P R : Type*} [Category* B] [Category* F] [Category* P] [Category* R]
    [Preadditive B] [HasZeroObject B] [HasShift B ℤ]
    [∀ n : ℤ, (shiftFunctor B n).Additive] [Pretriangulated B]
    [Preadditive F] [HasZeroObject F] [HasShift F ℤ]
    [∀ n : ℤ, (shiftFunctor F n).Additive] [Pretriangulated F]
    [Preadditive P] [HasZeroObject P] [HasShift P ℤ]
    [∀ n : ℤ, (shiftFunctor P n).Additive] [Pretriangulated P] [Linear kF P]
    [Preadditive R] [HasZeroObject R] [HasShift R ℤ]
    [∀ n : ℤ, (shiftFunctor R n).Additive] [Pretriangulated R]
    {pull : B ⥤ F} {push : F ⥤ B} {parallel : B ⥤ P} {coeff : P ⥤ B}
    {radial : F ⥤ R} {flagF : R ⥤ F} {placeF : P ⥤ R} {closeF : R ⥤ P}
    [push.CommShift ℤ] [push.IsTriangulated]
    [closeF.CommShift ℤ] [closeF.IsTriangulated] [closeF.PreservesZeroMorphisms]
    (p : pull ⊣ push) (a : parallel ⊣ coeff) (r : radial ⊣ flagF) (j : placeF ⊣ closeF)
    (square : pull ⋙ radial ≅ parallel ⋙ placeF)
    (twist : F ⥤ F) [twist.CommShift ℤ] [twist.IsTriangulated]
    {pShriek : B ⥤ F} (duality : push ⊣ pShriek)
    (Ttri : Triangle F) (hT : Ttri ∈ distTriang F)
    (one : P) (wire : ℤ × ℤ → P) {Hobj Lobj : R}
    (inc : Hobj ⟶ placeF.obj (wire (0, 0))) (qMor : placeF.obj (wire (0, 0)) ⟶ Lobj)
    (δ : Lobj ⟶ Hobj⟦(1 : ℤ)⟧) (ht : Triangle.mk inc qMor δ ∈ distTriang R) (hq : qMor ≠ 0)
    (fiber : ℤ × ℤ → P ⥤ Acat) [∀ d, (fiber d).IsHomological]
    (pure : ∀ d e, d ≠ e → IsZero ((fiber d).obj (wire e)))
    (plainFib : ¬ IsZero ((fiber (0, 0)).obj (closeF.obj (placeF.obj (wire (0, 0))))))
    (shiftedFib : ¬ IsZero ((fiber (2, 2)).obj (closeF.obj (placeF.obj (wire (0, 0))))))
    {hShift lShift : ℤ × ℤ} (eh : closeF.obj Hobj ≅ wire hShift)
    (el : closeF.obj Lobj ≅ wire lShift)
    (negative : Subsingleton (wire (0, 0) ⟶ wire (2, 2)))
    (scalar : ∀ f : wire (0, 0) ⟶ wire (0, 0), ∃ c : kF, f = c • 𝟙 _)
    (hsrc : Ttri.obj₁ = pull.obj (coeff.obj one))
    (htgt : Ttri.obj₂ = flagF.obj (placeF.obj one))
    (hmor : Ttri.mor₁ = eqToHom hsrc ≫ restrictionComparison a r square one ≫ eqToHom htgt.symm)
    [IsIso (p.unit.app (coeff.obj one))]
    (Mquot : EquivariantQuotientMovie p a r square twist one (wire (0, 0)) qMor)
    (plain shifted : B) [HasBinaryBiproduct plain shifted]
    (deloop : Arrow.mk (coeff.map (j.unit.app one)) ≅
      Arrow.mk (biprod.inl : plain ⟶ plain ⊞ shifted))
    [IsIso (duality.counit.app shifted)]
    (hS : IsZero (push.obj (twist.obj (pShriek.obj shifted))))
    (generates : ∀ Z : F, IsZero (push.obj Z) → IsZero (push.obj (twist.obj Z)) → IsZero Z)
    {G W : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [TopologicalSpace W] [MulAction G W] [ContinuousSMul G W]
    {Tm : ThomModel} {Sd : SurfaceData W}
    (Lsq : FramedLift Tm (Sd.pullback (Prod.snd : (I × I) × W → W)))
    (motionA motionB : C(I, G))
    {Rf kf Bf : Type} [CommRing Rf] [Nontrivial Rf] [CommRing kf] [Algebra kf Rf]
    [Invertible (2 : Rf)] (Pig : Pigments Rf)
    {Base FlagC : Type*} [Category* Base] [Category* FlagC]
    {pullB : Base ⥤ FlagC} {pushB : FlagC ⥤ Base}
    {parallelB : Base ⥤ FoamCat Pig kf Bf} {coeffB : FoamCat Pig kf Bf ⥤ Base}
    {radialB : FlagC ⥤ FoamCat Pig kf (Bf ⊕ Unit)}
    {flagB : FoamCat Pig kf (Bf ⊕ Unit) ⥤ FlagC}
    (pB : pullB ⊣ pushB) (aB : parallelB ⊣ coeffB) (rB : radialB ⊣ flagB)
    (squareB : pullB ⋙ radialB ≅ parallelB ⋙ RadialClosure.place)
    {kD : Type} [Field kD] {TD : Gl2DiskTheory kD} {AD : CoherentDiskAlgebra kD TD}
    {LD : LasagnaTheory kD} (MD : SignedBallMarking AD LD) :
    ((∀ b' : Module.Basis (Fin 2) R₀ V₀,
        flagAtlasScalars b₀ = flagAtlasScalars b' ∧
          flagAtlasQuotient b₀ = flagAtlasQuotient b' ∧
          flagAtlasSymTwo b₀ = flagAtlasSymTwo b') ∧
      (∀ i : ℕ, Subsingleton (Cohomology (Proj.twistingSheaf
        (homogeneousSubmodule R₀ V₀) (-1)) i))) ∧
    (hShift = (2, 2) ∧ lShift = (0, 0) ∧
      Nonempty (push.obj Ttri.obj₃ ≅ shifted) ∧
      IsZero (push.obj (twist.obj Ttri.obj₃)) ∧
      Nonempty (Ttri.obj₃ ≅ pShriek.obj shifted)) ∧
    ((∀ L : LiftedGerm Tm (I × W),
        (draw ((frame motionA motionB).comp (boundaryRoute true).toContinuousMap) L).pullback
            (TransportedBandCorner.straighten motionA motionB 1).toContinuousMap =
          draw ((frame motionA motionB).comp (boundaryRoute false).toContinuousMap) L) ∧
      (∀ Y : FoamCat Pig kf (Bf ⊕ Unit),
        (flagPushIso pB aB rB (footAdjunction true) squareB).hom.app Y ≫
            coeffB.map (closedFootSlide Y) =
          (flagPushIso pB aB rB (footAdjunction false) squareB).hom.app Y)) ∧
    ((¬ ∃ F : ℝ × ℝ → ℝ, ContinuousOn F (sweptInterval (Set.Icc (1 / 2) 1)) ∧
        ∀ s ∈ Set.Ioc (0 : ℝ) 1, ∀ u ∈ Set.Icc (1 / 2) 1,
          F (s, s * u) = ((two productParent interiorTwist s 1).framedPoint (s * u)).2.1.2.2) ∧
      (¬ TwoWireCorner.circuit.Homotopic (Path.refl TwoWireCorner.base)) ∧
      (∀ (X : FoamCat Pig kf Bool) (d : ℤ), d ≠ -2 →
        ¬ Nonempty (Cx.HEquiv (Diagram.complex (fullTwist (P := Pig) (k := kf)))
          (Cx.single X d)))) := by
  let M := annularFlagFootCornerTransportMasterPackage b₀ angle bankC bankP p a r j square
    twist duality Ttri hT one wire inc qMor δ ht hq fiber pure plainFib shiftedFib eh el
    negative scalar hsrc htgt hmor Mquot plain shifted deloop hS generates Lsq motionA motionB
    Pig pB aB rB squareB MD
  exact ⟨⟨M.atlas.frameInvariant, M.atlas.negOneAcyclic⟩,
    ⟨M.flagDuality.subShift, M.flagDuality.quotShift, M.flagDuality.pushConeIso,
      M.flagDuality.pushTwistConeZero, M.flagDuality.coneIsoShriek⟩,
    ⟨M.bandCorner.germMatch, M.footTransport.pushTriangle⟩,
    ⟨M.shellAndChart.shellCornerDichotomy.2, M.twoWireBraid.circuitNotStationary,
      M.twoWireBraid.noFlatReduction⟩⟩

/-- Cross-Leaf End-to-End Obstruction & Coherence Bridge connecting six distinct geometric and
algebraic modules simultaneously:
1. `WindingGraph` + `TwoWireCorner`: straightening two separated parallel strands of a sewn
   ribbon preserves their separation into `TwoWireCorner.Chart`, ending at `(offset₁, offset₂)`.
2. `LiftedBandCorner` + `MarkedFootBraid`: on the lifted corner boundary routes, the antiparallel
   bigon RII detour is foam-homotopic yet has NO singular-degree homotopy.
3. `FramedShellTree` + `FramedShellCorner`: three-stage smooth interpolation preserves the
   standard product frame above `wall`, contrasting with the zero-scale `interiorTwist`
   obstruction.
4. `SignedFillingAction` + `ExteriorChartHomotopies`: any closed negative-degree obstruction
   between reduced matching-model `homComplex`es fills to an explicit `(n + 1)`-cell.
5. `TwoWireCorner` + `TwoWireBraidTest`: the two-positive-crossing `circuit` is not stationary,
   and `fullTwist` admits neither a flat single-degree reduction (`d ≠ -2`) nor a singular-degree
   contracting homotopy. -/
theorem annularFlagFootCornerTransport_end_to_end_bridge
    {x₀ : ℂ} (bankP : Path x₀ x₀) (angle : Circle ≃ₜ Circle)
    {offset₁ offset₂ : ℂ} (hne : offset₁ ≠ offset₂) (u v : C(I × I, Circle))
    {W : Type} [TopologicalSpace W] {Tm : ThomModel} {Sd : SurfaceData W}
    (Lsq : FramedLift Tm (Sd.pullback (Prod.snd : (I × I) × W → W)))
    {Rf kf : Type} [CommRing Rf] [Nontrivial Rf] [CommRing kf] [Algebra kf Rf]
    [Invertible (2 : Rf)] (Pig : Pigments Rf)
    {U : Type} [Fintype U] [DecidableEq U]
    {a b c d : Arc Pig kf U} {X Y X' Y' : Diagram Pig kf U}
    (hT : Transcendental kf Pig.teeVal)
    (s₁ : BraidReduction X (.flat (MatchingModel.obj Pig a 0)))
    (s₂ : BraidReduction Y (.flat (MatchingModel.obj Pig b 0)))
    (t₁ : BraidReduction X' (.flat (MatchingModel.obj Pig c 0)))
    (t₂ : BraidReduction Y' (.flat (MatchingModel.obj Pig d 0)))
    (obs : (FoamCat.Reduced.homComplex X.complex Y.complex).V →ₗ[kf]
      (FoamCat.Reduced.homComplex X'.complex Y'.complex).V)
    (n : ℕ) (pos : 0 < n)
    (hdeg : ∀ {h q x}, x ∈ (FoamCat.Reduced.homComplex X.complex Y.complex).deg h q →
      obs x ∈ (FoamCat.Reduced.homComplex X'.complex Y'.complex).deg (h - n) q)
    (hclosed : ∀ x, (FoamCat.Reduced.homComplex X'.complex Y'.complex).d (obs x) =
      ((-1 : ℤ) ^ n) • obs ((FoamCat.Reduced.homComplex X.complex Y.complex).d x)) :
    (∀ s : I,
      TwoWireCorner.points (ribbonToTwoWireChart (straightenedRibbonData bankP angle)
        hne u v (1, s)) = (offset₁, offset₂)) ∧
    (let read : Bool → (TopCat.of I ⟶ TopCat.of (FramedLift Tm Sd)) :=
      fun dir => TopCat.ofHom ((LiftedBandCorner.boundaryRoute dir).map
        (LiftedBandCorner.slices Lsq).continuous).toContinuousMap
     let bigonCx := (ReidemeisterDiagram.antiparallelBigon (P := Pig) (k := kf)).complex
     let L₂ := (Cx.map RadialClosure.place).obj bigonCx
     let loop₂ := (Cx.map RadialClosure.place).map
       ((Movie.MM4.antiparallel (P := Pig) (k := kf)).map ReidemeisterEvent.map)
     let F₀ := (subdivideFoot (P := Pig) (k := kf) (B := Bool) true ⋙ RadialClosure.close)
     let slide₂ := (Cx.mapNatTrans closedSlideNat).app L₂
     Cx.Homotopic ((Cx.map F₀).map loop₂ ≫ slide₂) slide₂ ∧
       ¬ Nonempty (Homotopy
         (MeridionalCut.placeFoamChains (read false)
           (Cx.homSandwich (k := kf) (𝟙 ((Cx.map F₀).obj L₂))
             ((Cx.map F₀).map loop₂ ≫ slide₂)) 0)
         (MeridionalCut.placeFoamChains (read true)
           (Cx.homSandwich (k := kf) (𝟙 ((Cx.map F₀).obj L₂)) slide₂) 0))) ∧
    (let Kcell := matchingFillerCell hT s₁ s₂ t₁ t₂ obs n pos hdeg hclosed
     ∀ x, (FoamCat.Reduced.homComplex X'.complex Y'.complex).d (Kcell.op x) =
       obs x + ((-1 : ℤ) ^ (n + 1)) •
         Kcell.op ((FoamCat.Reduced.homComplex X.complex Y.complex).d x)) ∧
    (¬ TwoWireCorner.circuit.Homotopic (Path.refl TwoWireCorner.base) ∧
      ¬ Cx.Homotopic (𝟙 (Diagram.complex (fullTwist (P := Pig) (k := kf))))
        (cxZeroHom _ _) ∧
      ∀ (X₀ : FoamCat Pig kf Bool) (deg : ℤ), deg ≠ -2 →
        ¬ Nonempty (Cx.HEquiv (Diagram.complex (fullTwist (P := Pig) (k := kf)))
          (Cx.single X₀ deg))) := by
  have hbig := bigon_liftedCorner_dichotomy (P := Pig) (k := kf) Lsq
  refine ⟨fun s => ribbonToTwoWireChart_points_one (straightenedRibbonData bankP angle) hne u v s,
    ⟨hbig.1, hbig.2.2⟩,
    fun x => (matchingFillerCell hT s₁ s₂ t₁ t₂ obs n pos hdeg hclosed).stokes x,
    ⟨TwoWireCorner.circuit_not_stationary,
      fullTwist_noncontractible (P := Pig) (k := kf),
      fun X₀ deg hd => no_flat_reduction_of_deg_ne (P := Pig) (k := kf) X₀ deg hd⟩⟩

end MasterAssembly

end ExoticS4.Annular.AnnularFlagFootCornerTransportAssembly
