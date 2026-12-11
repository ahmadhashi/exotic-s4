/-
Paper X, Sections 3, 8, and 10 (Matched Handle Arcs & Satellite Disk Assembly):
First-jet localization calculus and shifted telescopes, marked-disk defect projection and
classical trace-chart discriminant bridges, matched handle arcs with exterior Jacobian inversion,
all-orders polynomial equivalence and domain transfer, rounded product-bar meridian disk cuts,
charts, nonseparating boundaries, and theta bridge, together with satellite gluing groups,
torus-knot companions, meridional/twist fillings, and crossing-circle links.
-/
module

public import ExoticS4.Paper.Handles.BoundaryLocalization
public import ExoticS4.Paper.Handles.JetTelescope
public import ExoticS4.Paper.Handles.MarkedDisk
public import ExoticS4.Paper.Handles.MatchedArcEquiv
public import ExoticS4.Paper.Handles.MatchedArcs
public import ExoticS4.Paper.Handles.MatchedJacobian
public import ExoticS4.Paper.Handles.TraceCharts
public import ExoticS4.Paper.Manifold.ProductBarDiskBoundaries
public import ExoticS4.Paper.Manifold.ProductBarDiskCharts
public import ExoticS4.Paper.Manifold.ProductBarDiskCut
public import ExoticS4.Paper.Manifold.ProductBarThetaBridge
public import ExoticS4.Paper.Manifold.SatelliteCompanion
public import ExoticS4.Paper.Manifold.SatelliteFilling
public import ExoticS4.Paper.Manifold.SatelliteGroup
public import ExoticS4.Paper.Manifold.SatelliteLink

/-!
# Matched Handle Arcs and Satellite Disk Assembly

This module unifies 15 handle-layer and manifold-layer leaf modules across five interlocking
mathematical pillars and a top-level grand-unification package:

1. **First-Jet Localization Calculus & Shifted Telescopes** (`BoundaryLocalization`,
   `JetTelescope`):
   - Proves mutual commutativity of central `FirstJet` multiplications, compatibility with
     left/right composition, iterated bidegree shifts and differential commutativity, and
     word-homomorphism properties of `jetProduct` (including commutativity under list
     concatenation and preservation under DG functors).
   - Extends `FirstJetLocalization.invertible` from single generators to arbitrary denominator
     words, establishes the full bidirectional cohomology kernel characterization, constructs
     horizontal composition of `FirstJetSquare`s, and connects `FirstJet.placedNext` directly to
     `FirstJet.mul` and `jetProduct`, together with the filtered-colimit cohomology bijection on
     `FirstJet.placedLeftStages`.
2. **Marked-Disk Defect Projection & Classical Trace-Chart Bridges** (`MarkedDisk`, `TraceCharts`,
   `MatchedArcs`, `MatchedJacobian`):
   - Develops full two-sided composition functoriality of `DefectProjection.projectedHom` and
     `DefectProjection.unitAt`, monomorphism-induced faithfulness of `D.L.map`, isomorphism
     compatibility, and trivial-unit marked-Hom exactness directly in terms of `D.defectUnit`.
   - Establishes exact algebraic bridges between `TraceCharts` (`pants_reducibility`,
     `punctured_torus_quadratic`, `punctured_torus_discriminant`, `punctured_torus_norm`) and
     `MatchedArcs.freeCommutator` / `MatchedArcs.longitudeCommutator`, proving that the
     `TraceCharts` discriminant factor `(x - 4)(y - 4) + 4(d - 2)` evaluates literally to
     `MatchedJacobian.productTracePivotSquare` on bar 45 and
     `MatchedJacobian.secondTracePivotSquare` on bars 03 and 12.
3. **Matched Handle Arcs, Exterior Jacobian & All-Orders Domain Transfer** (`MatchedArcs`,
   `MatchedJacobian`, `MatchedArcEquiv`):
   - Characterizes the Table 2 polygon, slot, and cable matching fibers and cross-bar all-order
     identifications, arc-translation derivations, and compatibility with `toFinal`.
   - Extracts factor-by-factor unit certificates (including the punctured-torus discriminant)
     from `exteriorMinorTest`, proves rank-9 Jacobian linear independence on matched arc rings,
     and establishes finite-order domain transfer (`OrderRing`), injectivity of `orderZeroToArc`
     and `toFinal`, arc-weight-4 homogeneity of `firstJetProduct`, and the full domain tower
     through `Localization.Away (firstJetProduct a tests)` and `Ring a tests true`.
4. **Rounded Product-Bar Disk Cuts, Meridian Charts, Boundaries & Theta Bridge**
   (`ProductBarDiskCut`, `ProductBarDiskCharts`, `ProductBarDiskBoundaries`,
   `ProductBarThetaBridge`):
   - Proves compactness, path-connectedness, contractibility, and simple-connectedness of
     `diskCut` and the excised chart complement, exact radial membership/interior/lateral-boundary
     characterizations for `horizontalDiskChart` and `verticalDiskChart`, disjointness of the two
     meridian boundary circles, and the exact decomposition of `roundedCore` into `diskCut` plus
     the two disjoint open disk thickenings.
   - Characterizes the exact intersection of `thetaBridge` with both self cuffs, constructs the
     explicit projected loop `thetaBridgeTorusPath : Path torusBase torusBase` inside
     `puncturedTorus`, and proves that its class vanishes in `PathGroup puncturedTorus torusBase`
     and under `torusGroupEquiv`.
5. **Satellite Gluing Groups, Torus-Knot Companions, Fillings & Crossing-Circle Links**
   (`SatelliteGroup`, `SatelliteFilling`, `SatelliteCompanion`, `SatelliteLink`):
   - Constructs `SatelliteKnotGroup p` and `SatelliteBarGroup p`, proves unconditional meridian
     and self-circle normal generation for every odd `p`, universal abelianization into
     `Multiplicative ℤ` with vanishing of `companionLongitude p` in every abelian target (hence
     non-extension of `LinkGroup.paritySign`), the complete `p = 1` unknot-companion isomorphism
     chain `SatelliteKnotGroup 1 ≃* CyclicCompanion ≃* MeridianFilling ≃* ℤ`, and the `n = 0`
     double-twist unknot isomorphism `DoubleTwistGroup 0 ≃* ℤ`.
   - Builds the geometric-to-algebraic homomorphism
     `puncturedTorusToSatelliteBar p : PathGroup puncturedTorus torusBase →* SatelliteBarGroup p`
     vanishing on `thetaBridgeTorusPath`, sending `horizontalLoop.trans verticalLoop` to the
     satellite knot meridian, and normally generating `SatelliteBarGroup p` for every odd `p`.
6. **Master Grand-Unification Package & Cross-Pillar Theorems**:
   - Packages all five pillars into `MatchedHandleArcsSatelliteDiskPackage` and proves the
     end-to-end unification theorems simultaneously combining all 15 leaf modules.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace ExoticS4.Handles.MatchedHandleArcsSatelliteDiskAssembly

open CategoryTheory Matrix MvPolynomial Pretriangulated Set Topology Metric
open ExoticS4.Handles ExoticS4.Handles.MatchedArcs ExoticS4.Annular
open ExoticS4.Annular.DefectProjection ExoticS4.KnotBar
open ExoticS4.KnotBar.ProductBar ExoticS4.KnotBar.Satellite
open scoped ExoticS4.Annular Manifold ContDiff PowerSeries unitInterval

/-! ### Section 1: First-Jet Localization Calculus & Shifted Telescopes -/

section FirstJetLocalizationAndTelescope

variable {k : Type} [Field k] {C D E : DGCat k}

/-- By centrality, postcomposition by a first jet agrees with precomposition by its cycle. -/
theorem firstJet_mul_eq_precomp (j : FirstJet C) (a b : C.Obj) (x : (C.Hom a b).V) :
    j.mul a b x = C.compL a a b x (j.cycle a) :=
  j.central a b x

/-- Postcomposition by a first jet commutes with left composition in `C`. -/
theorem firstJet_mul_compL_left (j : FirstJet C) (a b c : C.Obj)
    (y : (C.Hom b c).V) (x : (C.Hom a b).V) :
    j.mul a c (C.compL a b c y x) = C.compL a b c (j.mul b c y) x := by
  simp only [FirstJet.mul]
  exact (C.compL_assoc a b c c x y (j.cycle c)).symm

/-- Postcomposition by a first jet also commutes with right composition in `C`. -/
theorem firstJet_mul_compL_right (j : FirstJet C) (a b c : C.Obj)
    (y : (C.Hom b c).V) (x : (C.Hom a b).V) :
    j.mul a c (C.compL a b c y x) = C.compL a b c y (j.mul a b x) := by
  calc
    j.mul a c (C.compL a b c y x) = C.compL a b c (j.mul b c y) x :=
      firstJet_mul_compL_left j a b c y x
    _ = C.compL a b c (C.compL b b c y (j.cycle b)) x := by
      rw [firstJet_mul_eq_precomp]
    _ = C.compL a b c y (C.compL a b b (j.cycle b) x) :=
      C.compL_assoc a b b c x (j.cycle b) y
    _ = C.compL a b c y (j.mul a b x) := rfl

/-- Any two strict central first jets commute as endomorphisms of every Hom complex. -/
theorem firstJet_mul_commute (j₁ j₂ : FirstJet C) (a b : C.Obj) :
    j₁.mul a b * j₂.mul a b = j₂.mul a b * j₁.mul a b := by
  ext x
  change j₁.mul a b (j₂.mul a b x) = j₂.mul a b (j₁.mul a b x)
  calc
    j₁.mul a b (j₂.mul a b x) = C.compL a b b (j₁.cycle b) (C.compL a a b x (j₂.cycle a)) := by
      rw [firstJet_mul_eq_precomp j₂]
      rfl
    _ = C.compL a a b (C.compL a b b (j₁.cycle b) x) (j₂.cycle a) :=
      (C.compL_assoc a a b b (j₂.cycle a) x (j₁.cycle b)).symm
    _ = j₂.mul a b (j₁.mul a b x) := (firstJet_mul_eq_precomp j₂ a b (j₁.mul a b x)).symm

/-- Applying a first jet preserves total degree `δ = h + q`. -/
theorem firstJet_mul_total_degree (j : FirstJet C) {a b : C.Obj} {h q : ℤ}
    {x : (C.Hom a b).V} (hx : x ∈ (C.Hom a b).deg h q) :
    ∃ h' q' : ℤ, h' + q' = h + q ∧ j.mul a b x ∈ (C.Hom a b).deg h' q' :=
  ⟨h - 2, q + 2, by omega, j.mul_mem hx⟩

/-- Iterated first-jet multiplication shifts bidegree by `(-2n, 2n)`. -/
theorem firstJet_mul_pow_mem (j : FirstJet C) {a b : C.Obj} (n : ℕ) {h q : ℤ}
    {x : (C.Hom a b).V} (hx : x ∈ (C.Hom a b).deg h q) :
    (j.mul a b ^ n) x ∈ (C.Hom a b).deg (h - 2 * n) (q + 2 * n) := by
  induction n with
  | zero =>
    simpa using hx
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp]
    have hmem := j.mul_mem ih
    have hh : h - 2 * (n : ℤ) - 2 = h - 2 * ((n + 1 : ℕ) : ℤ) := by omega
    have hq : q + 2 * (n : ℤ) + 2 = q + 2 * ((n + 1 : ℕ) : ℤ) := by omega
    rwa [hh, hq] at hmem

/-- Every power of a first-jet endomorphism commutes with the Hom differential. -/
theorem firstJet_mul_pow_d (j : FirstJet C) (a b : C.Obj) (n : ℕ) (x : (C.Hom a b).V) :
    (C.Hom a b).d ((j.mul a b ^ n) x) = (j.mul a b ^ n) ((C.Hom a b).d x) := by
  induction n with
  | zero =>
    simp
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, j.mul_d, ih]

/-- First-jet multiplication carries cycles to cycles. -/
theorem firstJet_mul_closed (j : FirstJet C) {a b : C.Obj} {x : (C.Hom a b).V}
    (hx : (C.Hom a b).d x = 0) : (C.Hom a b).d (j.mul a b x) = 0 := by
  rw [j.mul_d, hx, map_zero]

/-- The identity DG functor preserves every first jet. -/
theorem firstJet_preservedBy_id (j : FirstJet C) :
    j.PreservedBy j (DGCat.DGFunctor.id C) :=
  fun _ => rfl

/-- A DG functor preserving a first jet intertwines its multiplication endomorphisms. -/
theorem firstJet_preservedBy_mul_comm {j : FirstJet C} {j' : FirstJet D} {f : C.DGFunctor D}
    (hf : j.PreservedBy j' f) (a b : C.Obj) (x : (C.Hom a b).V) :
    (f.map a b).f (j.mul a b x) = j'.mul (f.obj a) (f.obj b) ((f.map a b).f x) := by
  have hmc := f.map_comp a b b x (j.cycle b)
  change (f.map a b).f (C.compL a b b (j.cycle b) x) =
    D.compL (f.obj a) (f.obj b) (f.obj b) ((f.map b b).f (j.cycle b)) ((f.map a b).f x) at hmc
  simpa only [FirstJet.mul, hf b] using hmc

/-- `jetProduct` on the empty denominator list is the identity endomorphism. -/
theorem jetProduct_nil {ι : Type} (jets : ι → FirstJet C) (a b : C.Obj) :
    jetProduct jets a b [] = 1 := rfl

/-- `jetProduct` on a cons list factors as head multiplication times tail product. -/
theorem jetProduct_cons {ι : Type} (jets : ι → FirstJet C) (a b : C.Obj) (i : ι) (s : List ι) :
    jetProduct jets a b (i :: s) = (jets i).mul a b * jetProduct jets a b s := rfl

/-- `jetProduct` is a monoid homomorphism from list concatenation to endomorphism composition. -/
theorem jetProduct_append {ι : Type} (jets : ι → FirstJet C) (a b : C.Obj) (s₁ s₂ : List ι) :
    jetProduct jets a b (s₁ ++ s₂) = jetProduct jets a b s₁ * jetProduct jets a b s₂ := by
  induction s₁ with
  | nil => simp [jetProduct]
  | cons i s ih =>
    simp only [List.cons_append, jetProduct, ih, mul_assoc]

/-- Replicating a single jet index `n` times produces the `n`-th power of its multiplication. -/
theorem jetProduct_replicate {ι : Type} (jets : ι → FirstJet C) (a b : C.Obj) (n : ℕ) (i : ι) :
    jetProduct jets a b (List.replicate n i) = (jets i).mul a b ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, jetProduct_cons, ih, pow_succ']

/-- Because first jets commute pairwise, any single jet commutes with any `jetProduct`. -/
theorem jetProduct_comm_cons {ι : Type} (jets : ι → FirstJet C) (a b : C.Obj)
    (i : ι) (s : List ι) :
    (jets i).mul a b * jetProduct jets a b s = jetProduct jets a b s * (jets i).mul a b := by
  induction s with
  | nil => simp [jetProduct]
  | cons j t ih =>
    calc
      (jets i).mul a b * ((jets j).mul a b * jetProduct jets a b t)
          = ((jets i).mul a b * (jets j).mul a b) * jetProduct jets a b t := (mul_assoc _ _ _).symm
      _ = ((jets j).mul a b * (jets i).mul a b) * jetProduct jets a b t := by
        rw [firstJet_mul_commute]
      _ = (jets j).mul a b * ((jets i).mul a b * jetProduct jets a b t) := mul_assoc _ _ _
      _ = (jets j).mul a b * (jetProduct jets a b t * (jets i).mul a b) := by rw [ih]
      _ = ((jets j).mul a b * jetProduct jets a b t) * (jets i).mul a b := (mul_assoc _ _ _).symm

/-- `jetProduct` commutes for any two denominator words `s₁` and `s₂`. -/
theorem jetProduct_comm {ι : Type} (jets : ι → FirstJet C) (a b : C.Obj) (s₁ s₂ : List ι) :
    jetProduct jets a b (s₁ ++ s₂) = jetProduct jets a b (s₂ ++ s₁) := by
  rw [jetProduct_append, jetProduct_append]
  induction s₁ with
  | nil => simp [jetProduct]
  | cons i t ih =>
    calc
      ((jets i).mul a b * jetProduct jets a b t) * jetProduct jets a b s₂
          = (jets i).mul a b * (jetProduct jets a b t * jetProduct jets a b s₂) := mul_assoc _ _ _
      _ = (jets i).mul a b * (jetProduct jets a b s₂ * jetProduct jets a b t) := by rw [ih]
      _ = ((jets i).mul a b * jetProduct jets a b s₂) * jetProduct jets a b t :=
        (mul_assoc _ _ _).symm
      _ = (jetProduct jets a b s₂ * (jets i).mul a b) * jetProduct jets a b t := by
        rw [jetProduct_comm_cons]
      _ = jetProduct jets a b s₂ * ((jets i).mul a b * jetProduct jets a b t) := mul_assoc _ _ _

/-- Every denominator word commutes with the Hom-complex differential. -/
theorem jetProduct_d {ι : Type} (jets : ι → FirstJet C) (a b : C.Obj) (s : List ι)
    (x : (C.Hom a b).V) :
    (C.Hom a b).d (jetProduct jets a b s x) = jetProduct jets a b s ((C.Hom a b).d x) := by
  induction s with
  | nil => simp [jetProduct]
  | cons i t ih =>
    rw [jetProduct_cons, mul_apply_eq_comp, mul_apply_eq_comp, (jets i).mul_d, ih]

/-- A denominator word of length `r` shifts bidegree by `(-2r, 2r)`. -/
theorem jetProduct_mem {ι : Type} (jets : ι → FirstJet C) {a b : C.Obj} (s : List ι)
    {h q : ℤ} {x : (C.Hom a b).V} (hx : x ∈ (C.Hom a b).deg h q) :
    jetProduct jets a b s x ∈ (C.Hom a b).deg (h - 2 * s.length) (q + 2 * s.length) := by
  induction s with
  | nil => simpa [jetProduct] using hx
  | cons i t ih =>
    rw [jetProduct_cons, mul_apply_eq_comp]
    have hmem := (jets i).mul_mem ih
    have hh : h - 2 * (t.length : ℤ) - 2 = h - 2 * ((i :: t).length : ℤ) := by
      simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
      omega
    have hq : q + 2 * (t.length : ℤ) + 2 = q + 2 * ((i :: t).length : ℤ) := by
      simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
      omega
    rwa [hh, hq] at hmem

/-- A DG functor preserving a family of first jets intertwines all mixed `jetProduct` words. -/
theorem jetProduct_preserved {ι : Type} {jets : ι → FirstJet C} {jets' : ι → FirstJet D}
    {f : C.DGFunctor D} (hf : ∀ i, (jets i).PreservedBy (jets' i) f)
    (a b : C.Obj) (s : List ι) (x : (C.Hom a b).V) :
    (f.map a b).f (jetProduct jets a b s x) =
      jetProduct jets' (f.obj a) (f.obj b) s ((f.map a b).f x) := by
  induction s with
  | nil => simp [jetProduct]
  | cons i t ih =>
    rw [jetProduct_cons, jetProduct_cons, mul_apply_eq_comp, mul_apply_eq_comp,
      firstJet_preservedBy_mul_comm (hf i), ih]

/-- In a `FirstJetLocalization`, every finite word `s : List ι` induces a cohomological
automorphism on every localized Hom complex (surjective and injective on cycles mod boundaries). -/
theorem firstJetLocalization_jetProduct_invertible {ι : Type}
    {jets : ι → FirstJet C} {localizedJets : ι → FirstJet D} {loc : C.DGFunctor D}
    (hloc : FirstJetLocalization jets localizedJets loc) (s : List ι) (a b : D.Obj) :
    let H := D.Hom a b
    let m := jetProduct localizedJets a b s
    (∀ y, H.d y = 0 → ∃ x z, H.d x = 0 ∧ m x = y + H.d z) ∧
    (∀ x z, H.d x = 0 → m x = H.d z → ∃ w, x = H.d w) := by
  induction s with
  | nil =>
    refine ⟨fun y hy => ⟨y, 0, hy, by simp [jetProduct]⟩,
      fun x z _ hxz => ⟨z, by simpa [jetProduct] using hxz⟩⟩
  | cons i t ih =>
    obtain ⟨hsurj_i, hinj_i⟩ := hloc.invertible i a b
    obtain ⟨hsurj_t, hinj_t⟩ := ih
    constructor
    · intro y hy
      obtain ⟨x₁, z₁, hx₁, heq₁⟩ := hsurj_i y hy
      obtain ⟨x₂, z₂, hx₂, heq₂⟩ := hsurj_t x₁ hx₁
      refine ⟨x₂, (localizedJets i).mul a b z₂ + z₁, hx₂, ?_⟩
      calc
        jetProduct localizedJets a b (i :: t) x₂
            = (localizedJets i).mul a b (jetProduct localizedJets a b t x₂) := rfl
        _ = (localizedJets i).mul a b (x₁ + (D.Hom a b).d z₂) := by rw [heq₂]
        _ = (localizedJets i).mul a b x₁ + (localizedJets i).mul a b ((D.Hom a b).d z₂) :=
          map_add _ _ _
        _ = (y + (D.Hom a b).d z₁) + (D.Hom a b).d ((localizedJets i).mul a b z₂) := by
          rw [heq₁, (localizedJets i).mul_d]
        _ = y + (D.Hom a b).d ((localizedJets i).mul a b z₂ + z₁) := by
          rw [map_add]
          abel
    · intro x z hx hxz
      have htx_closed : (D.Hom a b).d (jetProduct localizedJets a b t x) = 0 := by
        rw [jetProduct_d, hx, map_zero]
      obtain ⟨w₁, hw₁⟩ := hinj_i (jetProduct localizedJets a b t x) z htx_closed hxz
      exact hinj_t x w₁ hx hw₁

/-- Complete cohomological kernel characterization of `FirstJetLocalization`: a cycle `x` becomes a
boundary in the localization if and only if some denominator word `jetProduct jets a b s` sends `x`
to a boundary in `C`. -/
theorem firstJetLocalization_boundary_iff_torsion {ι : Type}
    {jets : ι → FirstJet C} {localizedJets : ι → FirstJet D} {loc : C.DGFunctor D}
    (hloc : FirstJetLocalization jets localizedJets loc) (a b : C.Obj)
    {x : (C.Hom a b).V} (hx : (C.Hom a b).d x = 0) :
    (∃ z, (loc.map a b).f x = (D.Hom (loc.obj a) (loc.obj b)).d z) ↔
      ∃ s : List ι, ∃ w, jetProduct jets a b s x = (C.Hom a b).d w := by
  constructor
  · rintro ⟨z, hz⟩
    exact hloc.torsion a b x z hx hz
  · rintro ⟨s, w, hsw⟩
    have hclosed : (D.Hom (loc.obj a) (loc.obj b)).d ((loc.map a b).f x) = 0 :=
      (loc.map a b).map_closed hx
    have hmul : jetProduct localizedJets (loc.obj a) (loc.obj b) s ((loc.map a b).f x) =
        (D.Hom (loc.obj a) (loc.obj b)).d ((loc.map a b).f w) := by
      rw [← jetProduct_preserved hloc.preserves a b s x, hsw, (loc.map a b).comm_apply]
    exact (firstJetLocalization_jetProduct_invertible hloc s (loc.obj a) (loc.obj b)).2
      ((loc.map a b).f x) ((loc.map a b).f w) hclosed hmul

/-- Horizontal composition of two compatible `FirstJetSquare`s along a shared middle
localization. -/
def firstJetSquareCompH {ι : Type} {C₁ C₂ C₃ C₁' C₂' C₃' : DGCat k}
    {f₁ : C₁.DGFunctor C₂} {f₂ : C₂.DGFunctor C₃}
    {g₁ : C₁'.DGFunctor C₂'} {g₂ : C₂'.DGFunctor C₃'}
    {j₁ : ι → FirstJet C₁} {j₂ : ι → FirstJet C₂} {j₃ : ι → FirstJet C₃}
    (sq₁ : FirstJetSquare f₁ g₁ j₁ j₂) (sq₂ : FirstJetSquare f₂ g₂ j₂ j₃)
    (htgt : sq₁.target = sq₂.source)
    (hjets : sq₁.targetJets = sq₂.sourceJets) :
    FirstJetSquare (f₁.comp f₂) (g₁.comp g₂) j₁ j₃ where
  source := sq₁.source
  target := sq₂.target
  sourceJets := sq₁.sourceJets
  targetJets := sq₂.targetJets
  preserves i := (sq₁.preserves i).comp (sq₂.preserves i)
  preservesLocalized i := (sq₁.preservesLocalized i).comp (hjets ▸ sq₂.preservesLocalized i)
  sourceLocalization := sq₁.sourceLocalization
  targetLocalization := sq₂.targetLocalization
  square := by
    calc
      sq₁.source.comp (g₁.comp g₂) = (sq₁.source.comp g₁).comp g₂ := rfl
      _ = (f₁.comp sq₁.target).comp g₂ := by rw [sq₁.square]
      _ = f₁.comp (sq₁.target.comp g₂) := rfl
      _ = f₁.comp (sq₂.source.comp g₂) := by rw [htgt]
      _ = f₁.comp (f₂.comp sq₂.target) := by rw [sq₂.square]
      _ = (f₁.comp f₂).comp sq₂.target := rfl

/-- Stage `0` of `jetStage` has the exact same graded pieces as the original complex. -/
theorem jetStage_zero_deg (V : GComplex k) (h q : ℤ) :
    (jetStage V 0).deg h q = V.deg h q := by
  simp [jetStage]

/-- Shifting a complex by `r` and then by `s` yields the exact `(r + s)`-shifted bidegrees. -/
theorem jetStage_add_deg (V : GComplex k) (r s : ℕ) (h q : ℤ) :
    (jetStage (jetStage V r) s).deg h q = (jetStage V (r + s)).deg h q := by
  change V.deg (h - 2 * (s : ℤ) - 2 * (r : ℤ)) (q + 2 * (s : ℤ) + 2 * (r : ℤ)) =
    V.deg (h - 2 * ((r + s : ℕ) : ℤ)) (q + 2 * ((r + s : ℕ) : ℤ))
  have hh : h - 2 * (s : ℤ) - 2 * (r : ℤ) = h - 2 * ((r + s : ℕ) : ℤ) := by
    simp only [Nat.cast_add]; omega
  have hq : q + 2 * (s : ℤ) + 2 * (r : ℤ) = q + 2 * ((r + s : ℕ) : ℤ) := by
    simp only [Nat.cast_add]; omega
  rw [hh, hq]

/-- `jetStageMap` preserves identity chain maps strictly. -/
theorem jetStageMap_id (V : GComplex k) (r : ℕ) :
    jetStageMap (GComplex.Hom.id V) r = GComplex.Hom.id (jetStage V r) := rfl

/-- `jetStageMap` preserves composition of chain maps strictly. -/
theorem jetStageMap_comp {U V W : GComplex k} (g : GComplex.Hom V W) (f : GComplex.Hom U V)
    (r : ℕ) :
    jetStageMap (g.comp f) r = (jetStageMap g r).comp (jetStageMap f r) := rfl

/-- When a DG functor `F` preserves a first jet `j` to `j'`, the placed left-module transition
depends only on `j'` at the placed object `F.obj b`. -/
theorem placedLeftNext_of_preserved {j : FirstJet C} {j' : FirstJet D} {F : C.DGFunctor D}
    (hF : j.PreservedBy j' F) (L : D.LeftModule) (b : C.Obj) (r : ℕ) :
    (j.placedLeftNext F L b r).f = (j'.placedLeftNext (DGCat.DGFunctor.id D) L (F.obj b) r).f := by
  change L.actL (F.obj b) (F.obj b) ((F.map b b).f (j.cycle b)) =
    L.actL (F.obj b) (F.obj b) (j'.cycle (F.obj b))
  rw [hF b]

/-- Cross-leaf bridge (`BoundaryLocalization` ↔ `JetTelescope`): when `F` preserves `j` to `j'`,
the underlying linear map of the representable telescope transition `j.placedNext F b a r` is
literally `j'.mul a (F.obj b)`. -/
theorem placedNext_eq_mul_of_preserved {j : FirstJet C} {j' : FirstJet D} {F : C.DGFunctor D}
    (hF : j.PreservedBy j' F) (b : C.Obj) (a : D.Obj) (r : ℕ) :
    (j.placedNext F b a r).f = j'.mul a (F.obj b) := by
  change D.compL a (F.obj b) (F.obj b) ((F.map b b).f (j.cycle b)) =
    D.compL a (F.obj b) (F.obj b) (j'.cycle (F.obj b))
  rw [hF b]

/-- Iterating the placed representable transition `n` times reproduces `jetProduct` along the
repeated denominator list `List.replicate n i`. -/
theorem placedNext_pow_eq_jetProduct {ι : Type} {jets : ι → FirstJet C}
    {jets' : ι → FirstJet D} {F : C.DGFunctor D}
    (hF : ∀ i, (jets i).PreservedBy (jets' i) F) (i : ι) (b : C.Obj) (a : D.Obj) (n : ℕ) :
    ((jets i).placedNext F b a 0).f ^ n = jetProduct jets' a (F.obj b) (List.replicate n i) := by
  rw [placedNext_eq_mul_of_preserved (hF i), jetProduct_replicate]

/-- The directed-colimit cohomology comparison on every placed first-jet telescope is bijective,
detecting all cocycles and coboundaries at finite jet stages. -/
theorem placedLeftStages_cohomologyMap_bijective (j : FirstJet C) (F : C.DGFunctor D)
    (L : D.LeftModule) (b : C.Obj) :
    Function.Bijective (j.placedLeftStages F L b).cohomologyMap :=
  (j.placedLeftStages F L b).cohomologyMap_bijective

/-- For any `r ≤ s`, the stage transition of `placedLeftStages` on the underlying module equals
the `(s - r)`-th power of `placedLeftNext` and commutes with `intoColimit`. -/
theorem placedLeftStages_transition_intoColimit (j : FirstJet C) (F : C.DGFunctor D)
    (L : D.LeftModule) (b : C.Obj) {r s : ℕ} (h : r ≤ s)
    (x : ((j.placedLeftStages F L b).stage r).V) :
    ((j.placedLeftStages F L b).intoColimit s).f
        (((j.placedLeftStages F L b).transition r s h).f x) =
      ((j.placedLeftStages F L b).intoColimit r).f x ∧
    HEq ((j.placedLeftStages F L b).transition r s h).f
      ((j.placedLeftNext F L b 0).f ^ (s - r)) :=
  ⟨(j.placedLeftStages F L b).intoColimit_transition h x,
    j.placedLeftStages_transition F L b h⟩

/-- Naturality of the placed Hom-complex transition across the two commuting composites of a
`FirstJetSquare`. -/
theorem placedNext_square_compat {ι : Type} {C' D' : DGCat k}
    {f : C.DGFunctor D} {g : C'.DGFunctor D'}
    {src : ι → FirstJet C} {tgt : ι → FirstJet D}
    (sq : FirstJetSquare f g src tgt) (i : ι) (a : C'.Obj) (b : C.Obj) (r : ℕ)
    (x : (jetStage (C'.Hom a (sq.source.obj b)) r).V) :
    (jetStageMap (g.map a (sq.source.obj b)) (r + 1)).f
        (((src i).placedNext sq.source b a r).f x) =
      ((src i).placedNext (sq.source.comp g) b (g.obj a) r).f
        ((jetStageMap (g.map a (sq.source.obj b)) r).f x) :=
  (src i).placedNext_natural sq.source g b a r x

/-- Packaged Pillar 1 uniting `BoundaryLocalization` (`FirstJetSquare`, `FirstJetLocalization`)
with `JetTelescope` (`placedLeftStages`, `placedNext`, colimit cohomology bijection). -/
structure FirstJetTelescopePillar {ι : Type} (C D C' D' : DGCat k)
    (f : C.DGFunctor D) (g : C'.DGFunctor D')
    (src : ι → FirstJet C) (tgt : ι → FirstJet D) where
  /-- The underlying commuting first-jet localization square. -/
  square : FirstJetSquare f g src tgt
  /-- Bijectivity of the filtered-colimit cohomology comparison on every placed left module. -/
  colimit_bijective : ∀ (i : ι) (L : C'.LeftModule) (b : C.Obj),
    Function.Bijective ((src i).placedLeftStages square.source L b).cohomologyMap
  /-- Word-level cohomological invertibility on the localized source. -/
  source_word_invertible : ∀ (s : List ι) (a b : C'.Obj),
    (∀ y, (C'.Hom a b).d y = 0 →
      ∃ x z, (C'.Hom a b).d x = 0 ∧
        jetProduct square.sourceJets a b s x = y + (C'.Hom a b).d z) ∧
    (∀ x z, (C'.Hom a b).d x = 0 →
      jetProduct square.sourceJets a b s x = (C'.Hom a b).d z →
        ∃ w, x = (C'.Hom a b).d w)
  /-- Word-level cohomological invertibility on the localized target. -/
  target_word_invertible : ∀ (s : List ι) (a b : D'.Obj),
    (∀ y, (D'.Hom a b).d y = 0 →
      ∃ x z, (D'.Hom a b).d x = 0 ∧
        jetProduct square.targetJets a b s x = y + (D'.Hom a b).d z) ∧
    (∀ x z, (D'.Hom a b).d x = 0 →
      jetProduct square.targetJets a b s x = (D'.Hom a b).d z →
        ∃ w, x = (D'.Hom a b).d w)

/-- Canonical constructor for `FirstJetTelescopePillar` from any `FirstJetSquare`. -/
def mkFirstJetTelescopePillar {ι : Type} {C' D' : DGCat k}
    {f : C.DGFunctor D} {g : C'.DGFunctor D'}
    {src : ι → FirstJet C} {tgt : ι → FirstJet D}
    (sq : FirstJetSquare f g src tgt) :
    FirstJetTelescopePillar C D C' D' f g src tgt where
  square := sq
  colimit_bijective i L b := placedLeftStages_cohomologyMap_bijective (src i) sq.source L b
  source_word_invertible s a b :=
    firstJetLocalization_jetProduct_invertible sq.sourceLocalization s a b
  target_word_invertible s a b :=
    firstJetLocalization_jetProduct_invertible sq.targetLocalization s a b

end FirstJetLocalizationAndTelescope

/-! ### Section 2: Marked-Disk Defect Projection & Classical Trace-Chart Bridges -/

section MarkedDiskAndTraceCharts

section MarkedDiskLayer

variable {k : Type} [Field k] {C : DGCat k} {one : C.Obj}
  {D : DefectRealization C one} (P : DefectProjection D)

/-- Left-composition compatibility of `DefectProjection.projectedHom` on compact tests. -/
theorem projectedHom_comp_left {X Y Z : D.coordinates.Compact}
    (f : X.obj ⟶ Y.obj) (g : Y.obj ⟶ Z.obj) :
    P.projectedHom.app (Opposite.op X, Z) (f ≫ g) =
      f ≫ P.projectedHom.app (Opposite.op Y, Z) g := by
  rw [P.projectedHom_eq, P.projectedHom_eq, Category.assoc]

/-- Right-composition compatibility of `DefectProjection.projectedHom` with `tensorWithDefect`. -/
theorem projectedHom_comp_right {X Y Z : D.coordinates.Compact}
    (f : X.obj ⟶ Y.obj) (g : Y.obj ⟶ Z.obj) :
    P.projectedHom.app (Opposite.op X, Z) (f ≫ g) =
      P.projectedHom.app (Opposite.op X, Y) f ≫ P.tensorWithDefect.map g := by
  rw [P.projectedHom_eq, P.projectedHom_eq, Category.assoc, Category.assoc, P.unitAt_natural]

/-- Conjugation formula for `unitAt` across an isomorphism `e : X ≅ Y` of compact labels. -/
theorem unitAt_iso_conj {X Y : D.coordinates.Compact} (e : X ≅ Y) :
    P.unitAt Y = e.inv.hom ≫ P.unitAt X ≫ P.tensorWithDefect.map e.hom.hom := by
  have hnat := P.unitAt_natural e.hom.hom
  rw [hnat, ← Category.assoc]
  have hinv : e.inv.hom ≫ e.hom.hom = 𝟙 Y.obj := by
    simp
  rw [hinv, Category.id_comp]

/-- When `P.unitAt Y` is a monomorphism, the realization functor `D.L` is faithful on `X ⟶ Y`. -/
theorem realize_injective_of_unitAt_mono {X Y : D.coordinates.Compact}
    [Mono (P.unitAt Y)] {a b : X ⟶ Y} (h : D.L.map a = D.L.map b) : a = b := by
  have hp : P.projectedHom.app (Opposite.op X, Y) a.hom =
      P.projectedHom.app (Opposite.op X, Y) b.hom := by
    change P.compare.hom.app (Opposite.op X, Y) (D.L.map a) =
      P.compare.hom.app (Opposite.op X, Y) (D.L.map b)
    rw [h]
  rw [P.projectedHom_eq, P.projectedHom_eq] at hp
  exact ObjectProperty.hom_ext _ ((cancel_mono (P.unitAt Y)).mp hp)

/-- Every classical arrow vanishes upon composing its projected realization with the cofiber
arrow `j` of a distinguished triangle on `unitAt Y`. -/
theorem markedHom_realize_comp_zero {X Y : D.coordinates.Compact}
    {E : DerivedCategory D.coordinates.Rep} {j : P.tensorWithDefect.obj Y.obj ⟶ E}
    {boundary : E ⟶ Y.obj⟦(1 : ℤ)⟧}
    (hT : Triangle.mk (P.unitAt Y) j boundary ∈ distTriang _)
    (a : X ⟶ Y) :
    P.compare.hom.app (Opposite.op X, Y) (D.L.map a) ≫ j = 0 :=
  (P.markedHom_exact hT (D.L.map a)).mpr ⟨a, rfl⟩

/-- At the trivial unit label, exactness of the marked Hom triangle is governed directly by
the adjunction-unit cofiber `Triangle.mk D.defectUnit j boundary`. -/
theorem markedHom_exact_trivial {X : D.coordinates.Compact}
    {E : DerivedCategory D.coordinates.Rep}
    (j : D.defect ⟶ E) (boundary : E ⟶ D.coordinates.unit⟦(1 : ℤ)⟧)
    (hT : Triangle.mk D.defectUnit j boundary ∈ distTriang _)
    (f : D.L.obj X ⟶ D.L.obj ⟨D.coordinates.unit, D.unit_compact⟩) :
    P.compare.hom.app (Opposite.op X, ⟨D.coordinates.unit, D.unit_compact⟩) f ≫
        (P.tensorUnitIso.hom ≫ j) = 0 ↔
      ∃ a : X ⟶ ⟨D.coordinates.unit, D.unit_compact⟩, D.L.map a = f :=
  P.markedHom_exact (P.markedTriangle_trivial j boundary hT) f

/-- On the trivial unit label, composing `projectedHom` with `P.tensorUnitIso.hom` recovers
postcomposition with `D.defectUnit`. -/
theorem projectedHom_trivial_comp_iso {X : D.coordinates.Compact}
    (f : X.obj ⟶ D.coordinates.unit) :
    P.projectedHom.app (Opposite.op X, ⟨D.coordinates.unit, D.unit_compact⟩) f ≫
        P.tensorUnitIso.hom = f ≫ D.defectUnit := by
  rw [P.projectedHom_eq, Category.assoc, P.unitAt_trivial]

/-- Packaged Pillar 2 for the marked-disk defect projection and its trivial-unit cofiber. -/
structure MarkedDiskRealizationPillar (C : DGCat k) (one : C.Obj) where
  /-- The winding-zero defect realization. -/
  realization : DefectRealization C one
  /-- The compact-test projection comparison. -/
  projection : DefectProjection realization
  /-- Cofiber object of the adjunction unit `D.defectUnit`. -/
  cofiber : DerivedCategory realization.coordinates.Rep
  /-- Cofiber map out of `D.defect`. -/
  cofiberMap : realization.defect ⟶ cofiber
  /-- Connecting boundary morphism into `unit[1]`. -/
  boundaryMap : cofiber ⟶ realization.coordinates.unit⟦(1 : ℤ)⟧
  /-- The adjunction-unit cofiber triangle is distinguished. -/
  distinguished : Triangle.mk realization.defectUnit cofiberMap boundaryMap ∈ distTriang _

/-- Exactness criterion extracted from a `MarkedDiskRealizationPillar` on any compact test `X`. -/
theorem MarkedDiskRealizationPillar.exact_at_unit (M : MarkedDiskRealizationPillar C one)
    {X : M.realization.coordinates.Compact}
    (f : M.realization.L.obj X ⟶
      M.realization.L.obj ⟨M.realization.coordinates.unit, M.realization.unit_compact⟩) :
    M.projection.compare.hom.app
        (Opposite.op X, ⟨M.realization.coordinates.unit, M.realization.unit_compact⟩) f ≫
        (M.projection.tensorUnitIso.hom ≫ M.cofiberMap) = 0 ↔
      ∃ a : X ⟶ ⟨M.realization.coordinates.unit, M.realization.unit_compact⟩,
        M.realization.L.map a = f :=
  markedHom_exact_trivial M.projection M.cofiberMap M.boundaryMap M.distinguished f

end MarkedDiskLayer

section TraceChartsAndMatchedBridge

variable {A : Type} [CommRing A]

/-- Sign-flip symmetry of the pants reducibility identity in the third trace variable. -/
theorem pants_reducibility_neg_third (a b c : A) :
    (a ^ 2 + b ^ 2 + (-c) ^ 2 - 4) ^ 2 - a ^ 2 * b ^ 2 * (-c) ^ 2 =
      (a ^ 2 + b ^ 2 + c ^ 2 - a * b * c - 4) *
        (a ^ 2 + b ^ 2 + c ^ 2 + a * b * c - 4) := by
  simpa [neg_sq] using pants_reducibility a b c

/-- Symmetry of the punctured-torus discriminant in the two squared-trace variables `(x, y)`. -/
theorem punctured_torus_discriminant_symm (x y d : A) :
    (x * y) ^ 2 - 4 * (x * y * (x + y - 2 - d)) =
      (y * x) ^ 2 - 4 * (y * x * (y + x - 2 - d)) := by
  rw [punctured_torus_discriminant, punctured_torus_discriminant]
  ring

/-- Symmetry of the punctured-torus norm under `d ↦ -d`. -/
theorem punctured_torus_norm_neg (x y d : A) :
    ((x - 4) * (y - 4) + 4 * (-d - 2)) *
        ((x - 4) * (y - 4) + 4 * (d - 2)) =
      ((x - 4) * (y - 4) - 8) ^ 2 - 16 * d ^ 2 := by
  rw [mul_comm]
  exact punctured_torus_norm x y d

/-- The punctured-torus discriminant factor `(x - 4)(y - 4) + 4(d - 2)` evaluated on a Fricke
commutator `d = a² + b² + c² - abc - 2` with `x = a²`, `y = b²` is literally the square
`(2c - ab)²` of the product-trace Jacobian pivot. -/
theorem punctured_torus_discriminant_factor_eq_pivot_sq (a b c : A) :
    (a ^ 2 - 4) * (b ^ 2 - 4) + 4 * ((a ^ 2 + b ^ 2 + c ^ 2 - a * b * c - 2) - 2) =
      (2 * c - a * b) ^ 2 := by
  ring

/-- Cross-leaf bridge (`TraceCharts` ↔ `MatchedJacobian`): on squared traces `(a², b², c²)`, the
`TraceCharts` discriminant factor equals `productTracePivotSquare`. -/
theorem traceChart_factor_eq_productTracePivotSquare (a b c : A) :
    (a ^ 2 - 4) * (b ^ 2 - 4) + 4 * ((a ^ 2 + b ^ 2 + c ^ 2 - a * b * c - 2) - 2) =
      productTracePivotSquare (a ^ 2) (b ^ 2) (c ^ 2) ((a * b - c) ^ 2) := by
  rw [productTracePivotSquare_of_traces]
  exact punctured_torus_discriminant_factor_eq_pivot_sq a b c

/-- Cross-leaf bridge (`TraceCharts` ↔ `MatchedJacobian`): evaluating `punctured_torus_discriminant`
at `(a², b², a² + b² + c² - abc - 2)` gives `a² b²` times `productTracePivotSquare`. -/
theorem punctured_torus_discriminant_eq_mul_productTracePivotSquare (a b c : A) :
    (a ^ 2 * b ^ 2) ^ 2 -
        4 * (a ^ 2 * b ^ 2 * (a ^ 2 + b ^ 2 - 2 - (a ^ 2 + b ^ 2 + c ^ 2 - a * b * c - 2))) =
      a ^ 2 * b ^ 2 * productTracePivotSquare (a ^ 2) (b ^ 2) (c ^ 2) ((a * b - c) ^ 2) := by
  rw [punctured_torus_discriminant, traceChart_factor_eq_productTracePivotSquare]

/-- Cross-leaf bridge (`TraceCharts` ↔ `MatchedJacobian`): permuting variables gives the exact
`secondTracePivotSquare` of bars 03 and 12 from the same `TraceCharts` discriminant factor. -/
theorem traceChart_factor_eq_secondTracePivotSquare (a b c : A) :
    (a ^ 2 - 4) * (c ^ 2 - 4) + 4 * ((a ^ 2 + b ^ 2 + c ^ 2 - a * b * c - 2) - 2) =
      secondTracePivotSquare (a ^ 2) (b ^ 2) (c ^ 2) ((a * b - c) ^ 2) := by
  rw [secondTracePivotSquare_of_traces]
  ring

/-- Cross-leaf bridge (`TraceCharts` ↔ `MatchedArcs`): `freeCommutator` satisfies the exact
punctured-torus quadratic of `TraceCharts` in `z = a * b * ab`. -/
theorem freeCommutator_satisfies_punctured_torus_quadratic {k : Type} [CommRing k]
    (a b ab : MvPolynomial Coordinate k) :
    (a * b * ab) ^ 2 - (a ^ 2 * b ^ 2) * (a * b * ab) +
      (a ^ 2 * b ^ 2) * (a ^ 2 + b ^ 2 - 2 - freeCommutator a b ab) = 0 := by
  unfold freeCommutator
  exact punctured_torus_quadratic a b ab

/-- Cross-leaf bridge (`TraceCharts` ↔ `MatchedArcs`): shifting `freeCommutator` by `-2` gives the
first pants reducibility factor, so multiplying by its `-ab` conjugate yields the `TraceCharts`
pants discriminant. -/
theorem freeCommutator_pants_reducibility {k : Type} [CommRing k]
    (a b ab : MvPolynomial Coordinate k) :
    (freeCommutator a b ab - 2) * (freeCommutator a b (-ab) - 2) =
      (a ^ 2 + b ^ 2 + ab ^ 2 - 4) ^ 2 - a ^ 2 * b ^ 2 * ab ^ 2 := by
  rw [pants_reducibility a b ab]
  unfold freeCommutator
  ring

/-- Cross-leaf bridge (`TraceCharts` ↔ `MatchedArcs`): the same pants factorization applies to
`longitudeCommutator - 2` up to the squared longitude coefficient `C h ^ 2`. -/
theorem longitudeCommutator_pants_reducibility {k : Type} [CommRing k]
    (a b : MvPolynomial Coordinate k) (c h : k) :
    (longitudeCommutator a b c h - 2) * (longitudeCommutator a b (-c) h - 2) =
      C h ^ 2 * ((a ^ 2 + b ^ 2 + C c ^ 2 - 4) ^ 2 - a ^ 2 * b ^ 2 * C c ^ 2) := by
  rw [pants_reducibility a b (C c)]
  unfold longitudeCommutator
  simp only [map_neg]
  ring

/-- Cross-leaf bridge (`TraceCharts` ↔ `MatchedArcs` ↔ `MatchedJacobian`): on the free-pair bar 45,
the `TraceCharts` discriminant of `(handle .a45 ^ 2, handle .b45 ^ 2, commutator45)` equals
`handle .a45 ^ 2 * handle .b45 ^ 2 * productTracePivotSquare ...`. -/
theorem bar45_punctured_torus_discriminant {k : Type} [CommRing k] :
    ((handle .a45 : MvPolynomial Coordinate k) ^ 2 * handle .b45 ^ 2) ^ 2 -
        4 * ((handle .a45 ^ 2 * handle .b45 ^ 2) *
          (handle .a45 ^ 2 + handle .b45 ^ 2 - 2 - commutator45)) =
      handle .a45 ^ 2 * handle .b45 ^ 2 *
        productTracePivotSquare (handle .a45 ^ 2) (handle .b45 ^ 2) (handle .ab45 ^ 2)
          ((handle .a45 * handle .b45 - handle .ab45) ^ 2) := by
  dsimp only [commutator45, freeCommutator]
  exact punctured_torus_discriminant_eq_mul_productTracePivotSquare
    (handle .a45 : MvPolynomial Coordinate k) (handle .b45) (handle .ab45)

/-- The `TraceCharts` punctured-torus norm on bar 45 factors into the bar-45 pivot square times its
`-commutator45` conjugate. -/
theorem bar45_punctured_torus_norm {k : Type} [CommRing k] :
    productTracePivotSquare ((handle .a45 : MvPolynomial Coordinate k) ^ 2)
        (handle .b45 ^ 2) (handle .ab45 ^ 2)
        ((handle .a45 * handle .b45 - handle .ab45) ^ 2) *
        ((handle .a45 ^ 2 - 4) * (handle .b45 ^ 2 - 4) + 4 * (-commutator45 - 2)) =
      ((handle .a45 ^ 2 - 4) * (handle .b45 ^ 2 - 4) - 8) ^ 2 - 16 * commutator45 ^ 2 := by
  dsimp only [commutator45, freeCommutator]
  rw [← traceChart_factor_eq_productTracePivotSquare
    (handle .a45 : MvPolynomial Coordinate k) (handle .b45) (handle .ab45)]
  exact punctured_torus_norm (handle .a45 ^ 2) (handle .b45 ^ 2) _

/-- Expressing `exteriorMinorTest` directly in terms of the three `TraceCharts` discriminant
factors for bars 03, 12, and 45. -/
theorem exteriorMinorTest_via_traceChart_discriminants {k : Type} [CommRing k]
    (a : ActiveData k) :
    let x : MvPolynomial Coordinate k := handle .a03
    let y : MvPolynomial Coordinate k := handle .b03
    let X₁ : MvPolynomial Coordinate k := handle .a12
    let Y : MvPolynomial Coordinate k := handle .b12
    let u : MvPolynomial Coordinate k := handle .a45
    let v : MvPolynomial Coordinate k := handle .b45
    let c : MvPolynomial Coordinate k := C a.c03
    let C₁ : MvPolynomial Coordinate k := C a.c12
    exteriorMinorTest a =
      2 ^ 10 * C a.h03 ^ 2 * C a.h12 ^ 2 * u ^ 2 * v ^ 2 *
        commutator45 ^ 2 * longitude12 a ^ 2 * longitude03 a ^ 2 *
        ((x ^ 2 - 4) * (c ^ 2 - 4) + 4 * (x ^ 2 + y ^ 2 + c ^ 2 - x * y * c - 4)) *
        ((X₁ ^ 2 - 4) * (C₁ ^ 2 - 4) + 4 * (X₁ ^ 2 + Y ^ 2 + C₁ ^ 2 - X₁ * Y * C₁ - 4)) *
        ((u ^ 2 - 4) * (v ^ 2 - 4) + 4 * (commutator45 - 2)) := by
  dsimp only [exteriorMinorTest, commutator45, freeCommutator]
  rw [secondTracePivotSquare_of_traces, secondTracePivotSquare_of_traces,
    productTracePivotSquare_of_traces]
  ring

end TraceChartsAndMatchedBridge

end MarkedDiskAndTraceCharts

/-! ### Section 3: Matched Handle Arcs, Exterior Jacobian & All-Orders Domain Transfer -/

section MatchedArcsJacobianAndDomain

section MatchedArcCombinatorics

variable {k : Type*} [CommRing k]

/-- Every one of the four polygons appears in the Table 2 matching assignment `matchPolygon`. -/
theorem matchPolygon_surjective : Function.Surjective matchPolygon := by
  intro j
  fin_cases j
  · exact ⟨0, rfl⟩
  · exact ⟨1, rfl⟩
  · exact ⟨3, rfl⟩
  · exact ⟨4, rfl⟩

/-- Every one of the four polygons appears in the torus slot assignment `slotPolygon`. -/
theorem slotPolygon_surjective : Function.Surjective slotPolygon := by
  intro j
  fin_cases j
  · exact ⟨0, rfl⟩
  · exact ⟨3, rfl⟩
  · exact ⟨4, rfl⟩
  · exact ⟨7, rfl⟩

/-- Exact cardinality of the Table 2 match fibers: polygon 0 has 4 strips, polygon 1 has 2,
polygon 2 has 3, and polygon 3 has 2. -/
theorem matchPolygon_fiber_card (j : Fin 4) :
    (Finset.univ.filter fun i : Fin 11 => matchPolygon i = j).card = ![4, 2, 3, 2] j := by
  fin_cases j <;> decide

/-- Exact cardinality of the torus slot fibers: polygon 0 has 4 slots, polygon 1 has 2,
polygon 2 has 3, and polygon 3 has 2 (matching the Table 2 multiplicities). -/
theorem slotPolygon_fiber_card (j : Fin 4) :
    (Finset.univ.filter fun i : Fin 11 => slotPolygon i = j).card = ![4, 2, 3, 2] j := by
  fin_cases j <;> decide

/-- Each polygon appears with identical multiplicity in `matchPolygon` and `slotPolygon`. -/
theorem matchPolygon_card_eq_slotPolygon_card (j : Fin 4) :
    (Finset.univ.filter fun i : Fin 11 => matchPolygon i = j).card =
      (Finset.univ.filter fun i : Fin 11 => slotPolygon i = j).card := by
  rw [matchPolygon_fiber_card, slotPolygon_fiber_card]

/-- Polygon 0 cross-bar reading equality: `a03²`, `longitude03²`, `b45²`, cable 0, and slots
`0, 1, 2, 10` all have identical jet coefficients at every order `n`. -/
theorem polygon0_all_readings_eq (a : ActiveData k) (tests : Set (MvPolynomial Coordinate k))
    (final : Bool) (n : ℕ) :
    let P := presentation a tests final
    P.read (handle .a03 ^ 2) n = polygonCoeff a tests final 0 n ∧
    P.read (longitude03 a ^ 2) n = polygonCoeff a tests final 0 n ∧
    P.read (handle .b45 ^ 2) n = polygonCoeff a tests final 0 n ∧
    cableCoeff a tests final 0 n = polygonCoeff a tests final 0 n ∧
    slotCoeff a tests final 0 n = polygonCoeff a tests final 0 n ∧
    slotCoeff a tests final 1 n = polygonCoeff a tests final 0 n ∧
    slotCoeff a tests final 2 n = polygonCoeff a tests final 0 n ∧
    slotCoeff a tests final 10 n = polygonCoeff a tests final 0 n :=
  ⟨handleCoeff_eq_polygon a tests final 0 n,
    handleCoeff_eq_polygon a tests final 2 n,
    handleCoeff_eq_polygon a tests final 7 n,
    rfl, rfl, rfl, rfl, rfl⟩

/-- Polygon 1 cross-bar reading equality: `b03²`, `longitude12²`, and slots `3, 6` all coincide
with `polygonCoeff ... 1 n` at every order `n`. -/
theorem polygon1_all_readings_eq (a : ActiveData k) (tests : Set (MvPolynomial Coordinate k))
    (final : Bool) (n : ℕ) :
    let P := presentation a tests final
    P.read (handle .b03 ^ 2) n = polygonCoeff a tests final 1 n ∧
    P.read (longitude12 a ^ 2) n = polygonCoeff a tests final 1 n ∧
    slotCoeff a tests final 3 n = polygonCoeff a tests final 1 n ∧
    slotCoeff a tests final 6 n = polygonCoeff a tests final 1 n :=
  ⟨handleCoeff_eq_polygon a tests final 1 n,
    handleCoeff_eq_polygon a tests final 5 n,
    rfl, rfl⟩

/-- Polygon 2 cross-bar reading equality: `a12²`, `a45²`, cable 1, and slots `4, 5, 9` all coincide
with `polygonCoeff ... 2 n` at every order `n`. -/
theorem polygon2_all_readings_eq (a : ActiveData k) (tests : Set (MvPolynomial Coordinate k))
    (final : Bool) (n : ℕ) :
    let P := presentation a tests final
    P.read (handle .a12 ^ 2) n = polygonCoeff a tests final 2 n ∧
    P.read (handle .a45 ^ 2) n = polygonCoeff a tests final 2 n ∧
    cableCoeff a tests final 1 n = polygonCoeff a tests final 2 n ∧
    slotCoeff a tests final 4 n = polygonCoeff a tests final 2 n ∧
    slotCoeff a tests final 5 n = polygonCoeff a tests final 2 n ∧
    slotCoeff a tests final 9 n = polygonCoeff a tests final 2 n :=
  ⟨handleCoeff_eq_polygon a tests final 3 n,
    handleCoeff_eq_polygon a tests final 6 n,
    rfl, rfl, rfl, rfl⟩

/-- Polygon 3 cross-bar reading equality: `b12²`, `commutator45²`, and slots `7, 8` all coincide
with `polygonCoeff ... 3 n` at every order `n`. -/
theorem polygon3_all_readings_eq (a : ActiveData k) (tests : Set (MvPolynomial Coordinate k))
    (final : Bool) (n : ℕ) :
    let P := presentation a tests final
    P.read (handle .b12 ^ 2) n = polygonCoeff a tests final 3 n ∧
    P.read (commutator45 ^ 2) n = polygonCoeff a tests final 3 n ∧
    slotCoeff a tests final 7 n = polygonCoeff a tests final 3 n ∧
    slotCoeff a tests final 8 n = polygonCoeff a tests final 3 n :=
  ⟨handleCoeff_eq_polygon a tests final 4 n,
    handleCoeff_eq_polygon a tests final 8 n,
    rfl, rfl⟩

/-- `toFinal` preserves every slot coefficient at every jet order. -/
theorem toFinal_slotCoeff (a : ActiveData k) (tests : Set (MvPolynomial Coordinate k))
    (i : Fin 11) (n : ℕ) :
    toFinal a tests (slotCoeff a tests false i n) = slotCoeff a tests true i n :=
  toFinal_polygonCoeff a tests (slotPolygon i) n

/-- `toFinal` preserves both free cable coefficients at every jet order. -/
theorem toFinal_cableCoeff (a : ActiveData k) (tests : Set (MvPolynomial Coordinate k))
    (i : Fin 2) (n : ℕ) :
    toFinal a tests (cableCoeff a tests false i n) = cableCoeff a tests true i n :=
  toFinal_polygonCoeff a tests (![0, 2] i) n

/-- `toFinal` preserves all nine squared handle readings at every jet order. -/
theorem toFinal_squaredReading (a : ActiveData k) (tests : Set (MvPolynomial Coordinate k))
    (i : Fin 9) (n : ℕ) :
    toFinal a tests ((presentation a tests false).read (squaredReading a i) n) =
      (presentation a tests true).read (squaredReading a i) n := by
  rw [handleCoeff_eq_polygon, handleCoeff_eq_polygon, toFinal_polygonCoeff]

/-- `toFinal` intertwines both joint match-jet homomorphisms (`matchToPolygons` and
`matchToHandlesAndCable`). -/
theorem toFinal_comp_matchToPolygons (a : ActiveData k) (tests : Set (MvPolynomial Coordinate k)) :
    (toFinal a tests).comp (matchToPolygons a tests false) = matchToPolygons a tests true := by
  ext ⟨i, n⟩
  simp [matchToPolygons, toFinal_polygonCoeff]

/-- `toFinal` intertwines `matchToHandlesAndCable` from the ordinary chart to the final chart. -/
theorem toFinal_comp_matchToHandlesAndCable (a : ActiveData k)
    (tests : Set (MvPolynomial Coordinate k)) :
    (toFinal a tests).comp (matchToHandlesAndCable a tests false) =
      matchToHandlesAndCable a tests true := by
  rw [matchToHandlesAndCable_eq, matchToHandlesAndCable_eq, toFinal_comp_matchToPolygons]

/-- On the final localized chart, the order-1 coefficient of every torus slot is a unit. -/
theorem slotCoeff_firstJet_unit (a : ActiveData k) (tests : Set (MvPolynomial Coordinate k))
    (i : Fin 11) : IsUnit (slotCoeff a tests true i 1) :=
  firstJet_unit a tests (slotPolygon i)

/-- On the final localized chart, the order-1 coefficient of both free cables is a unit. -/
theorem cableCoeff_firstJet_unit (a : ActiveData k) (tests : Set (MvPolynomial Coordinate k))
    (i : Fin 2) : IsUnit (cableCoeff a tests true i 1) :=
  firstJet_unit a tests (![0, 2] i)

/-- On the final localized chart, the order-1 coefficient of every squared handle reading is
a unit. -/
theorem handleCoeff_firstJet_unit (a : ActiveData k) (tests : Set (MvPolynomial Coordinate k))
    (i : Fin 9) : IsUnit ((presentation a tests true).read (squaredReading a i) 1) := by
  rw [handleCoeff_eq_polygon]
  exact firstJet_unit a tests _

/-- On any nontrivial final chart, every order-0 slot coefficient is nonconstant. -/
theorem slotCoeff_zero_ne_scalar (a : ActiveData k) (tests : Set (MvPolynomial Coordinate k))
    [Nontrivial (Ring a tests true)] (i : Fin 11) (c : k) :
    slotCoeff a tests true i 0 ≠ algebraMap k _ c :=
  polygonCoeff_zero_ne_scalar a tests (slotPolygon i) c

/-- On any nontrivial final chart, both order-0 cable coefficients are nonconstant. -/
theorem cableCoeff_zero_ne_scalar (a : ActiveData k) (tests : Set (MvPolynomial Coordinate k))
    [Nontrivial (Ring a tests true)] (i : Fin 2) (c : k) :
    cableCoeff a tests true i 0 ≠ algebraMap k _ c :=
  polygonCoeff_zero_ne_scalar a tests (![0, 2] i) c

/-- On any nontrivial final chart, every order-0 squared handle reading is nonconstant. -/
theorem handleCoeff_zero_ne_scalar (a : ActiveData k) (tests : Set (MvPolynomial Coordinate k))
    [Nontrivial (Ring a tests true)] (i : Fin 9) (c : k) :
    (presentation a tests true).read (squaredReading a i) 0 ≠ algebraMap k _ c := by
  rw [handleCoeff_eq_polygon]
  exact polygonCoeff_zero_ne_scalar a tests _ c

/-- Arc-translation differentiation shifts every polygon coefficient index by `+1` with factor
`n + 1`. -/
theorem derivative_polygonCoeff (a : ActiveData k) (tests : Set (MvPolynomial Coordinate k))
    (final : Bool) (j : Fin 4) (n : ℕ) :
    (presentation a tests final).derivative (polygonCoeff a tests final j n) =
      polygonCoeff a tests final j (n + 1) * ((n : Ring a tests final) + 1) :=
  (presentation a tests final).derivative_read (polygon j) n

/-- Arc-translation differentiation shifts every slot coefficient index by `+1`. -/
theorem derivative_slotCoeff (a : ActiveData k) (tests : Set (MvPolynomial Coordinate k))
    (final : Bool) (i : Fin 11) (n : ℕ) :
    (presentation a tests final).derivative (slotCoeff a tests final i n) =
      slotCoeff a tests final i (n + 1) * ((n : Ring a tests final) + 1) :=
  derivative_polygonCoeff a tests final (slotPolygon i) n

/-- Arc-translation differentiation shifts both cable coefficient indices by `+1`. -/
theorem derivative_cableCoeff (a : ActiveData k) (tests : Set (MvPolynomial Coordinate k))
    (final : Bool) (i : Fin 2) (n : ℕ) :
    (presentation a tests final).derivative (cableCoeff a tests final i n) =
      cableCoeff a tests final i (n + 1) * ((n : Ring a tests final) + 1) :=
  derivative_polygonCoeff a tests final (![0, 2] i) n

/-- Both framing coordinates `frame03` and `frame12` are units at order zero in every matched
arc ring. -/
theorem framing_ordinary_units (a : ActiveData k) (tests : Set (MvPolynomial Coordinate k))
    (final : Bool) :
    IsUnit ((presentation a tests final).read (handle .frame03) 0) ∧
    IsUnit ((presentation a tests final).read (handle .frame12) 0) :=
  ⟨(presentation a tests final).ordinary_unit ⟨handle .frame03, Or.inr (Or.inl rfl)⟩,
    (presentation a tests final).ordinary_unit ⟨handle .frame12, Or.inr (Or.inr rfl)⟩⟩

end MatchedArcCombinatorics

section ExteriorJacobianUnits

variable {k : Type} [CommRing k]

/-- `exteriorMinorTest a` always belongs to `ordinary (jacobianTests a tests)`. -/
theorem exteriorMinorTest_mem_ordinary_jacobianTests (a : ActiveData k)
    (tests : Set (MvPolynomial Coordinate k)) :
    exteriorMinorTest a ∈ ordinary (jacobianTests a tests) :=
  Or.inl (Set.mem_insert _ _)

/-- Inverting `exteriorMinorTest a` under a ring homomorphism `f` makes `f (pivotDet a)` a unit. -/
theorem pivotDet_isUnit_of_exteriorMinorTest {R : Type*} [CommRing R] (a : ActiveData k)
    (f : MvPolynomial Coordinate k →+* R) (hf : IsUnit (f (exteriorMinorTest a))) :
    IsUnit (f (pivotDet a)) := by
  rw [exteriorMinorTest_eq, pivotJacobian_det, map_pow] at hf
  exact (isUnit_pow_succ_iff (n := 1)).mp hf

/-- Every irreducible factor of `pivotDet a` (namely `2`, `h03`, `h12`, `a45`, `b45`,
`commutator45`, `longitude03`, `longitude12`, and the three trace pivots) becomes a unit whenever
`f (exteriorMinorTest a)` is a unit. -/
theorem exteriorMinorTest_factors_isUnit {R : Type*} [CommRing R] (a : ActiveData k)
    (f : MvPolynomial Coordinate k →+* R) (hf : IsUnit (f (exteriorMinorTest a))) :
    IsUnit (f 2) ∧
    IsUnit (f (C a.h03)) ∧
    IsUnit (f (C a.h12)) ∧
    IsUnit (f (handle .a45)) ∧
    IsUnit (f (handle .b45)) ∧
    IsUnit (f commutator45) ∧
    IsUnit (f (longitude03 a)) ∧
    IsUnit (f (longitude12 a)) ∧
    IsUnit (f (2 * handle .b03 - C a.c03 * handle .a03)) ∧
    IsUnit (f (2 * handle .b12 - C a.c12 * handle .a12)) ∧
    IsUnit (f (2 * handle .ab45 - handle .a45 * handle .b45)) := by
  have hd : IsUnit (f (pivotDet a)) := pivotDet_isUnit_of_exteriorMinorTest a f hf
  rw [pivotDet] at hd
  simp only [map_mul, map_pow] at hd
  have h1 := isUnit_of_mul_isUnit_left hd
  have h11 := isUnit_of_mul_isUnit_right hd
  have h2 := isUnit_of_mul_isUnit_left h1
  have h10 := isUnit_of_mul_isUnit_right h1
  have h3 := isUnit_of_mul_isUnit_left h2
  have h9 := isUnit_of_mul_isUnit_right h2
  have h4 := isUnit_of_mul_isUnit_left h3
  have h8 := isUnit_of_mul_isUnit_right h3
  have h5 := isUnit_of_mul_isUnit_left h4
  have h7 := isUnit_of_mul_isUnit_right h4
  have h6 := isUnit_of_mul_isUnit_left h5
  have hL03 := isUnit_of_mul_isUnit_right h5
  have h6a := isUnit_of_mul_isUnit_left h6
  have hL12 := isUnit_of_mul_isUnit_right h6
  have h6b := isUnit_of_mul_isUnit_left h6a
  have hC45 := isUnit_of_mul_isUnit_right h6a
  have h6c := isUnit_of_mul_isUnit_left h6b
  have hb45 := isUnit_of_mul_isUnit_right h6b
  have h2pow := isUnit_of_mul_isUnit_left h6c
  have ha45 := isUnit_of_mul_isUnit_right h6c
  have htwo : IsUnit (f 2) := (isUnit_pow_succ_iff (n := 4)).mp h2pow
  exact ⟨htwo, h7, h8, ha45, hb45, hC45, hL03, hL12, h9, h10, h11⟩

/-- Cross-leaf unit theorem (`TraceCharts` ↔ `MatchedJacobian`): inverting `exteriorMinorTest a`
simultaneously makes the `TraceCharts` punctured-torus discriminant on bar 45 a unit. -/
theorem bar45_punctured_torus_discriminant_isUnit {R : Type*} [CommRing R] (a : ActiveData k)
    (f : MvPolynomial Coordinate k →+* R) (hf : IsUnit (f (exteriorMinorTest a))) :
    IsUnit (f (((handle .a45 : MvPolynomial Coordinate k) ^ 2 * handle .b45 ^ 2) ^ 2 -
      4 * ((handle .a45 ^ 2 * handle .b45 ^ 2) *
        (handle .a45 ^ 2 + handle .b45 ^ 2 - 2 - commutator45)))) := by
  obtain ⟨_, _, _, ha45, hb45, _, _, _, _, _, hpiv45⟩ :=
    exteriorMinorTest_factors_isUnit a f hf
  rw [bar45_punctured_torus_discriminant, productTracePivotSquare_of_traces]
  simp only [map_mul, map_pow]
  exact ((ha45.pow 2).mul (hb45.pow 2)).mul (hpiv45.pow 2)

/-- Cross-leaf unit theorem: inverting `exteriorMinorTest a` makes all three `TraceCharts`
discriminant factors (bars 03, 12, and 45) units. -/
theorem all_traceChart_factors_isUnit {R : Type*} [CommRing R] (a : ActiveData k)
    (f : MvPolynomial Coordinate k →+* R) (hf : IsUnit (f (exteriorMinorTest a))) :
    IsUnit (f (secondTracePivotSquare (handle .a03 ^ 2) (handle .b03 ^ 2) (C a.c03 ^ 2)
      ((handle .a03 * handle .b03 - C a.c03) ^ 2))) ∧
    IsUnit (f (secondTracePivotSquare (handle .a12 ^ 2) (handle .b12 ^ 2) (C a.c12 ^ 2)
      ((handle .a12 * handle .b12 - C a.c12) ^ 2))) ∧
    IsUnit (f (productTracePivotSquare (handle .a45 ^ 2) (handle .b45 ^ 2) (handle .ab45 ^ 2)
      ((handle .a45 * handle .b45 - handle .ab45) ^ 2))) := by
  obtain ⟨_, _, _, _, _, _, _, _, hp03, hp12, hp45⟩ := exteriorMinorTest_factors_isUnit a f hf
  rw [secondTracePivotSquare_of_traces, secondTracePivotSquare_of_traces,
    productTracePivotSquare_of_traces]
  simp only [map_pow]
  exact ⟨hp03.pow 2, hp12.pow 2, hp45.pow 2⟩

/-- On both matched arc rings (`final = false` and `final = true`) with `jacobianTests a tests`,
the nine rows of the matching Jacobian are linearly independent at order zero. -/
theorem matchedArc_rankNine (a : ActiveData k) (tests : Set (MvPolynomial Coordinate k))
    (final : Bool) :
    LinearIndependent (Ring a (jacobianTests a tests) final)
      (fun (i : Fin 9) (v : Coordinate) =>
        constantReading (presentation a (jacobianTests a tests) final)
          (pderiv v (equation a (pivotRow i)))) := by
  apply rankNine a (constantReading (presentation a (jacobianTests a tests) final))
  have hunit := matchedArc_pivotJacobian_isUnit a tests final
  have hdet := (Matrix.isUnit_iff_isUnit_det _).mp hunit
  rw [exteriorMinorTest_eq, map_pow, RingHom.map_det]
  exact hdet.pow 2

end ExteriorJacobianUnits

section AllOrdersEquivAndDomain

variable {k : Type} [CommRing k]

attribute [local instance] fintypeCoordinate

/-- The ambient coordinate space of `MatchedArcs` has exact cardinality 13 (9 pivots + 4 free). -/
theorem card_coordinate_eq : Fintype.card Coordinate = 13 := by
  rw [Fintype.card_congr coordEquiv.symm, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]

/-- `coordChangeEquiv` preserves weighted homogeneity in both directions at every order `n`. -/
theorem coordChangeEquiv_weight_iff (a : ActiveData k) (tests : Set (MvPolynomial Coordinate k))
    (htest : exteriorMinorTest a ∈ ordinary tests) (n : ℕ)
    (p : PolyAmbient tests n) (d : ℤ) :
    IsWeightedHomogeneous (ambientWeight n) p d ↔
      IsWeightedHomogeneous (solvedWeight n) (coordChangeEquiv a tests htest n p) d := by
  constructor
  · exact ambientToSolved_weight a tests n
  · intro hp
    have hback := solvedToAmbient_weight a tests n hp
    have heq : solvedToAmbient a tests n (coordChangeEquiv a tests htest n p) = p :=
      (coordChangeEquiv a tests htest n).symm_apply_apply p
    rwa [heq] at hback

/-- Whenever `A₀ = OrderZeroRing a tests` is an integral domain and `exteriorMinorTest a ∈ ordinary
tests`, every finite-order matched ring `OrderRing a tests n` is an integral domain. -/
theorem orderRing_isDomain (a : ActiveData k) (tests : Set (MvPolynomial Coordinate k))
    [IsDomain (OrderZeroRing a tests)] (htest : exteriorMinorTest a ∈ ordinary tests) (n : ℕ) :
    IsDomain (OrderRing a tests n) := by
  let _ := orderRingAlgebra a tests n
  let e := orderRingEquiv a tests htest n
  have _ : IsDomain (MvPolynomial (Fin 4 × Fin n) (OrderZeroRing a tests)) := inferInstance
  have _ : NoZeroDivisors (OrderRing a tests n) :=
    e.injective.noZeroDivisors e (map_zero e) (map_mul e)
  have _ : Nontrivial (OrderRing a tests n) := e.symm.injective.nontrivial
  exact NoZeroDivisors.to_isDomain _

/-- The order-zero inclusion `orderZeroToArc : OrderZeroRing a tests →ₐ[k] Ring a tests false`
is injective whenever `exteriorMinorTest a ∈ ordinary tests`. -/
theorem orderZeroToArc_injective (a : ActiveData k) (tests : Set (MvPolynomial Coordinate k))
    (htest : exteriorMinorTest a ∈ ordinary tests) :
    Function.Injective (orderZeroToArc a tests) := by
  intro x y hxy
  have h := congrArg (ringFalseToFreeAll a tests htest) hxy
  rw [ringFalseToFreeAll_orderZeroToArc, ringFalseToFreeAll_orderZeroToArc] at h
  exact MvPolynomial.C_injective _ _ h

/-- Under `ringFalseEquiv`, the order-zero subring `OrderZeroRing a tests` embeds as the
constant polynomials in `MvPolynomial (Fin 4 × ℕ+) (OrderZeroRing a tests)`. -/
theorem ringFalseEquiv_orderZero (a : ActiveData k) (tests : Set (MvPolynomial Coordinate k))
    (htest : exteriorMinorTest a ∈ ordinary tests) (x : OrderZeroRing a tests) :
    letI := ringFalseAlgebra a tests
    ringFalseEquiv a tests htest (orderZeroToArc a tests x) = MvPolynomial.C x :=
  ringFalseToFreeAll_orderZeroToArc a tests htest x

/-- Every `orderZeroToArc a tests x` has arc weight `0` in `Ring a tests false`. -/
theorem orderZeroToArc_mem_weight_zero (a : ActiveData k) (tests : Set (MvPolynomial Coordinate k))
    (htest : exteriorMinorTest a ∈ ordinary tests) (x : OrderZeroRing a tests) :
    orderZeroToArc a tests x ∈ (presentation a tests false).homogeneousPart 0 := by
  let _ := ringFalseAlgebra a tests
  rw [ringFalseEquiv_weight a tests htest, ringFalseEquiv_orderZero a tests htest]
  exact isWeightedHomogeneous_C freeAllWeight x

/-- Conversely, every element of arc weight `0` in `Ring a tests false` lies in the image of
`orderZeroToArc a tests` (via `ringFalseEquiv`). -/
theorem mem_weight_zero_iff_range_orderZero (a : ActiveData k)
    (tests : Set (MvPolynomial Coordinate k))
    (htest : exteriorMinorTest a ∈ ordinary tests) (x : Ring a tests false) :
    x ∈ (presentation a tests false).homogeneousPart 0 ↔
      ∃ a0 : OrderZeroRing a tests, orderZeroToArc a tests a0 = x := by
  let _ := ringFalseAlgebra a tests
  constructor
  · intro hx
    have hw : IsWeightedHomogeneous freeAllWeight (ringFalseEquiv a tests htest x) 0 :=
      (ringFalseEquiv_weight a tests htest x 0).mp hx
    let p := ringFalseEquiv a tests htest x
    have hp : p = MvPolynomial.C (MvPolynomial.constantCoeff p) := by
      ext d
      rw [MvPolynomial.coeff_C]
      split_ifs with hd
      · subst hd
        exact (MvPolynomial.constantCoeff_eq p).symm
      · by_contra hne
        have hsum : Finsupp.weight freeAllWeight d = 0 := hw hne
        have hpos : ∃ u ∈ d.support, 0 < d u := by
          obtain ⟨u, hu⟩ : d.support.Nonempty := Finsupp.support_nonempty_iff.mpr (Ne.symm hd)
          exact ⟨u, hu, Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hu)⟩
        obtain ⟨u, hu, hdu⟩ := hpos
        have hle : (0 : ℤ) < Finsupp.weight freeAllWeight d := by
          rw [Finsupp.weight_apply, Finsupp.sum]
          refine Finset.sum_pos' (fun v _ => ?_) ⟨u, hu, ?_⟩
          · have hv : (0 : ℤ) ≤ freeAllWeight v := Int.natCast_nonneg v.2.val
            exact mul_nonneg (Int.natCast_nonneg _) hv
          · have hv : (0 : ℤ) < freeAllWeight u := Int.natCast_pos.mpr u.2.pos
            exact mul_pos (Int.natCast_pos.mpr hdu) hv
        omega
    refine ⟨MvPolynomial.constantCoeff p, (ringFalseEquiv a tests htest).injective ?_⟩
    rw [ringFalseEquiv_orderZero a tests htest, ← hp]
  · rintro ⟨a0, rfl⟩
    exact orderZeroToArc_mem_weight_zero a tests htest a0

/-- The product of the four first-jet polygon coefficients `firstJetProduct a tests` is
homogeneous of arc weight `4` in `Ring a tests false`. -/
theorem firstJetProduct_mem_weight_four (a : ActiveData k)
    (tests : Set (MvPolynomial Coordinate k)) :
    firstJetProduct a tests ∈ (presentation a tests false).homogeneousPart 4 := by
  let P := presentation a tests false
  let _ := P.gradedAlgebra
  rw [firstJetProduct, Fin.prod_univ_four]
  have h0 : polygonCoeff a tests false 0 1 ∈ P.homogeneousPart 1 :=
    P.read_mem_homogeneousPart (polygon 0) 1
  have h1 : polygonCoeff a tests false 1 1 ∈ P.homogeneousPart 1 :=
    P.read_mem_homogeneousPart (polygon 1) 1
  have h2 : polygonCoeff a tests false 2 1 ∈ P.homogeneousPart 1 :=
    P.read_mem_homogeneousPart (polygon 2) 1
  have h3 : polygonCoeff a tests false 3 1 ∈ P.homogeneousPart 1 :=
    P.read_mem_homogeneousPart (polygon 3) 1
  have h01 := SetLike.mul_mem_graded h0 h1
  have h012 := SetLike.mul_mem_graded h01 h2
  have h0123 := SetLike.mul_mem_graded h012 h3
  simpa using h0123

/-- Whenever `A₀` is an integral domain and `exteriorMinorTest a ∈ ordinary tests`, the product
`firstJetProduct a tests` is nonzero in `Ring a tests false`. -/
theorem firstJetProduct_ne_zero (a : ActiveData k) (tests : Set (MvPolynomial Coordinate k))
    [IsDomain (OrderZeroRing a tests)] (htest : exteriorMinorTest a ∈ ordinary tests) :
    firstJetProduct a tests ≠ 0 := by
  have _ : IsDomain (Ring a tests false) := ring_false_isDomain a tests htest
  rw [firstJetProduct, Finset.prod_ne_zero_iff]
  exact fun j _ => polygonCoeff_one_ne_zero a tests htest j

/-- Whenever `A₀` is an integral domain and `exteriorMinorTest a ∈ ordinary tests`, the
localization map `toFinal a tests : Ring a tests false →ₐ[k] Ring a tests true` is injective. -/
theorem toFinal_injective (a : ActiveData k) (tests : Set (MvPolynomial Coordinate k))
    [IsDomain (OrderZeroRing a tests)] (htest : exteriorMinorTest a ∈ ordinary tests) :
    Function.Injective (toFinal a tests) := by
  let _ := ringTrueAlgebra a tests
  have _ : IsDomain (Ring a tests false) := ring_false_isDomain a tests htest
  have _ : IsLocalization.Away (firstJetProduct a tests) (Ring a tests true) :=
    ringTrue_isLocalization a tests
  have hpi : firstJetProduct a tests ≠ 0 := firstJetProduct_ne_zero a tests htest
  have hle : Submonoid.powers (firstJetProduct a tests) ≤ nonZeroDivisors (Ring a tests false) := by
    rintro x ⟨n, rfl⟩
    rw [mem_nonZeroDivisors_iff_ne_zero]
    exact pow_ne_zero n hpi
  exact IsLocalization.injective (Ring a tests true) hle

/-- Every order-1 polygon, slot, and cable coefficient is nonzero on `Ring a tests true` under
the domain and exterior-Jacobian hypotheses. -/
theorem final_firstJet_coeffs_ne_zero (a : ActiveData k) (tests : Set (MvPolynomial Coordinate k))
    [IsDomain (OrderZeroRing a tests)] (htest : exteriorMinorTest a ∈ ordinary tests) :
    (∀ j : Fin 4, polygonCoeff a tests true j 1 ≠ 0) ∧
    (∀ i : Fin 11, slotCoeff a tests true i 1 ≠ 0) ∧
    (∀ i : Fin 2, cableCoeff a tests true i 1 ≠ 0) := by
  have _ : IsDomain (Ring a tests true) := ring_true_isDomain a tests htest
  exact ⟨fun j => (firstJet_unit a tests j).ne_zero,
    fun i => (slotCoeff_firstJet_unit a tests i).ne_zero,
    fun i => (cableCoeff_firstJet_unit a tests i).ne_zero⟩

/-- Under `[IsDomain (OrderZeroRing a tests)]` and `exteriorMinorTest a ∈ ordinary tests`,
all order-0 polygon, slot, and cable coefficients on the final ring are strictly nonconstant. -/
theorem final_orderZero_coeffs_ne_scalar (a : ActiveData k)
    (tests : Set (MvPolynomial Coordinate k))
    [IsDomain (OrderZeroRing a tests)] (htest : exteriorMinorTest a ∈ ordinary tests) (c : k) :
    (∀ j : Fin 4, polygonCoeff a tests true j 0 ≠ algebraMap k _ c) ∧
    (∀ i : Fin 11, slotCoeff a tests true i 0 ≠ algebraMap k _ c) ∧
    (∀ i : Fin 2, cableCoeff a tests true i 0 ≠ algebraMap k _ c) := by
  have _ : IsDomain (Ring a tests true) := ring_true_isDomain a tests htest
  exact ⟨fun j => polygonCoeff_zero_ne_scalar a tests j c,
    fun i => slotCoeff_zero_ne_scalar a tests i c,
    fun i => cableCoeff_zero_ne_scalar a tests i c⟩

/-- `finalEquivLocalization` sends each polygon coefficient on the final ring to the image of
the corresponding ordinary polygon coefficient in `Localization.Away (firstJetProduct a tests)`. -/
theorem finalEquivLocalization_polygonCoeff (a : ActiveData k)
    (tests : Set (MvPolynomial Coordinate k)) (j : Fin 4) (n : ℕ) :
    letI := ringTrueAlgebra a tests
    finalEquivLocalization a tests (polygonCoeff a tests true j n) =
      algebraMap (Ring a tests false) (Localization.Away (firstJetProduct a tests))
        (polygonCoeff a tests false j n) := by
  let _ := ringTrueAlgebra a tests
  rw [← toFinal_polygonCoeff a tests j n]
  exact (finalEquivLocalization a tests).commutes (polygonCoeff a tests false j n)

/-- `Localization.Away (firstJetProduct a tests)` is an integral domain whenever `A₀` is an
integral domain and `exteriorMinorTest a ∈ ordinary tests`. -/
theorem localization_away_firstJetProduct_isDomain (a : ActiveData k)
    (tests : Set (MvPolynomial Coordinate k))
    [IsDomain (OrderZeroRing a tests)] (htest : exteriorMinorTest a ∈ ordinary tests) :
    IsDomain (Localization.Away (firstJetProduct a tests)) := by
  let _ := ringTrueAlgebra a tests
  have _ : IsDomain (Ring a tests true) := ring_true_isDomain a tests htest
  let e := finalEquivLocalization a tests
  have _ : NoZeroDivisors (Localization.Away (firstJetProduct a tests)) :=
    e.symm.injective.noZeroDivisors e.symm (map_zero e.symm) (map_mul e.symm)
  have _ : Nontrivial (Localization.Away (firstJetProduct a tests)) := e.injective.nontrivial
  exact NoZeroDivisors.to_isDomain _

/-- Packaged Pillar 3 uniting `MatchedArcs`, `MatchedJacobian`, `MatchedArcEquiv`, and the
`TraceCharts` discriminant-inversion bridge. -/
structure MatchedArcDomainPillar (a : ActiveData k)
    (tests : Set (MvPolynomial Coordinate k)) : Prop where
  /-- The order-zero matched ring `A₀` is an integral domain. -/
  orderZeroDomain : IsDomain (OrderZeroRing a tests)
  /-- The exterior squared-minor test is inverted among the ordinary tests. -/
  exteriorTestMem : exteriorMinorTest a ∈ ordinary tests

/-- End-to-end matched-arc domain tower extracted from `MatchedArcDomainPillar`. -/
theorem MatchedArcDomainPillar.domain_tower {a : ActiveData k}
    {tests : Set (MvPolynomial Coordinate k)} (M : MatchedArcDomainPillar a tests) :
    (∀ n : ℕ, IsDomain (OrderRing a tests n)) ∧
    IsDomain (Ring a tests false) ∧
    IsDomain (Ring a tests true) ∧
    IsDomain (Localization.Away (firstJetProduct a tests)) ∧
    Function.Injective (orderZeroToArc a tests) ∧
    Function.Injective (toFinal a tests) ∧
    IsUnit (pivotJac a tests) ∧
    firstJetProduct a tests ≠ 0 := by
  have _ := M.orderZeroDomain
  exact ⟨orderRing_isDomain a tests M.exteriorTestMem,
    ring_false_isDomain a tests M.exteriorTestMem,
    ring_true_isDomain a tests M.exteriorTestMem,
    localization_away_firstJetProduct_isDomain a tests M.exteriorTestMem,
    orderZeroToArc_injective a tests M.exteriorTestMem,
    toFinal_injective a tests M.exteriorTestMem,
    pivotJac_isUnit a tests M.exteriorTestMem,
    firstJetProduct_ne_zero a tests M.exteriorTestMem⟩

/-- Specialization of `MatchedArcDomainPillar` to `jacobianTests a tests`. -/
theorem mkMatchedArcDomainPillar (a : ActiveData k) (tests : Set (MvPolynomial Coordinate k))
    [hdom : IsDomain (OrderZeroRing a (jacobianTests a tests))] :
    MatchedArcDomainPillar a (jacobianTests a tests) :=
  ⟨hdom, exteriorMinorTest_mem_ordinary_jacobianTests a tests⟩

end AllOrdersEquivAndDomain

end MatchedArcsJacobianAndDomain

/-! ### Section 4: Rounded Product-Bar Disk Cuts, Meridian Charts, Boundaries & Theta Bridge -/

section ProductBarDiskAndTheta

/-- The closed thickened horizontal meridian disk block inside `Ambient`. -/
abbrev horizontalClosedBlock : Set Ambient :=
  horizontalDiskChart '' (closedBall (0 : ℂ) 1 ×ˢ Icc (-1 : ℝ) 1)

/-- The closed thickened vertical meridian disk block inside `Ambient`. -/
abbrev verticalClosedBlock : Set Ambient :=
  verticalDiskChart '' (closedBall (0 : ℂ) 1 ×ˢ Icc (-1 : ℝ) 1)

/-- The open thickened horizontal meridian disk block excised from `roundedCore`. -/
abbrev horizontalOpenBlock : Set Ambient :=
  horizontalDiskChart '' (closedBall (0 : ℂ) 1 ×ˢ Ioo (-1 : ℝ) 1)

/-- The open thickened vertical meridian disk block excised from `roundedCore`. -/
abbrev verticalOpenBlock : Set Ambient :=
  verticalDiskChart '' (closedBall (0 : ℂ) 1 ×ˢ Ioo (-1 : ℝ) 1)

/-- The boundary circle of the central horizontal meridian disk (`s = 0`, `‖w‖ = 1`). -/
abbrev horizontalMeridianBoundary : Set Ambient :=
  horizontalDiskChart '' (sphere (0 : ℂ) 1 ×ˢ {0})

/-- The boundary circle of the central vertical meridian disk (`s = 0`, `‖w‖ = 1`). -/
abbrev verticalMeridianBoundary : Set Ambient :=
  verticalDiskChart '' (sphere (0 : ℂ) 1 ×ˢ {0})

/-- The excised core obtained by removing both open meridian disk thickenings. -/
abbrev excisedRoundedCore : Set Ambient :=
  roundedCore \ (horizontalOpenBlock ∪ verticalOpenBlock)

/-- The clipped disk-cut solid lies inside the compact rounded core. -/
theorem diskCut_subset_roundedCore : diskCut ⊆ roundedCore :=
  fun _ hp => hp.1

/-- The clipped disk-cut solid is closed in `Ambient`. -/
theorem diskCut_isClosed : IsClosed diskCut := by
  have hc0 : IsClosed roundedCore := isClosed_le coreEquation_contMDiff.continuous continuous_const
  have hc1 : IsClosed {p : Ambient | -(7 / 9 : ℝ) ≤ (p.1.1 : ℂ).re} :=
    isClosed_le continuous_const (by fun_prop)
  have hc2 : IsClosed {p : Ambient | -(7 / 9 : ℝ) ≤ (p.1.2 : ℂ).re} :=
    isClosed_le continuous_const (by fun_prop)
  exact hc0.inter (hc1.inter hc2)

/-- The clipped disk-cut solid is compact in `Ambient`. -/
theorem diskCut_isCompact : IsCompact diskCut :=
  isCompact_roundedCore.of_isClosed_subset diskCut_isClosed diskCut_subset_roundedCore

/-- The basepoint `((1, 1), 0)` lies in `diskCut`, certifying nonemptiness. -/
theorem basePoint_mem_diskCut : (((1 : Circle), (1 : Circle)), (0 : ℝ)) ∈ diskCut := by
  refine ⟨?_, ?_, ?_⟩
  · change (0 : ℝ) ^ 2 + 1 / 2 - (2 + ((1 : Circle) : ℂ).re + ((1 : Circle) : ℂ).re) ≤ 0
    norm_num
  · norm_num
  · norm_num

/-- `diskCut` is nonempty. -/
theorem diskCut_nonempty : diskCut.Nonempty :=
  ⟨(((1 : Circle), (1 : Circle)), (0 : ℝ)), basePoint_mem_diskCut⟩

/-- `diskCut` is a compact topological space. -/
theorem diskCut_compactSpace : CompactSpace diskCut :=
  isCompact_iff_compactSpace.mp diskCut_isCompact

/-- `diskCut` is contractible, transported from the closed unit three-ball via
`diskCutHomeomorphBall`. -/
theorem diskCut_contractible : ContractibleSpace diskCut := by
  have hconv : Convex ℝ (closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    convex_closedBall 0 1
  have _ : ContractibleSpace (closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    hconv.contractibleSpace ⟨0, mem_closedBall_self zero_le_one⟩
  exact diskCutHomeomorphBall.contractibleSpace

/-- `diskCut` is path-connected. -/
theorem diskCut_pathConnectedSpace : PathConnectedSpace diskCut := by
  have _ : ContractibleSpace diskCut := diskCut_contractible
  infer_instance

/-- `diskCut` is simply connected. -/
theorem diskCut_simplyConnectedSpace : SimplyConnectedSpace diskCut := by
  have _ : ContractibleSpace diskCut := diskCut_contractible
  infer_instance

/-- `diskCut` is path-connected as a subset of `Ambient`. -/
theorem diskCut_isPathConnected : IsPathConnected diskCut :=
  isPathConnected_iff_pathConnectedSpace.mpr diskCut_pathConnectedSpace

/-- The excised rounded core `roundedCore \ (horizontalOpenBlock ∪ verticalOpenBlock)` is
contractible via `coordinateDiskChartsCutBall`. -/
theorem excisedRoundedCore_contractible : ContractibleSpace excisedRoundedCore := by
  have _ : ContractibleSpace (closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    (convex_closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1).contractibleSpace
      ⟨0, mem_closedBall_self zero_le_one⟩
  exact coordinateDiskChartsCutBall.contractibleSpace

/-- The excised rounded core is path-connected. -/
theorem excisedRoundedCore_pathConnected : PathConnectedSpace excisedRoundedCore := by
  have _ : ContractibleSpace excisedRoundedCore := excisedRoundedCore_contractible
  infer_instance

/-- The excised rounded core is simply connected. -/
theorem excisedRoundedCore_simplyConnected : SimplyConnectedSpace excisedRoundedCore := by
  have _ : ContractibleSpace excisedRoundedCore := excisedRoundedCore_contractible
  infer_instance

/-- The excised rounded core is compact. -/
theorem excisedRoundedCore_isCompact : IsCompact excisedRoundedCore := by
  unfold excisedRoundedCore
  rw [coordinateDiskCharts_cut]
  exact diskCut_isCompact

/-- On the domain of `horizontalDiskChart`, membership in `roundedCore` is equivalent to lying
in the unit closed disk `‖p.1‖ ≤ 1`. -/
theorem horizontalDiskChart_mem_roundedCore_iff (p : ℂ × ℝ) (hp : p ∈ horizontalDiskChart.source) :
    horizontalDiskChart p ∈ roundedCore ↔ p.1 ∈ closedBall (0 : ℂ) 1 := by
  rw [mem_closedBall_zero_iff]
  change coreEquation (horizontalDiskChart p) ≤ 0 ↔ ‖p.1‖ ≤ 1
  rw [horizontalDiskChart_equation p hp]
  have hpos : 0 < 3 / 2 + 2 / 9 * p.2 ^ 2 := by positivity
  constructor
  · intro h
    have hle : ‖p.1‖ ^ 2 - 1 ≤ 0 := nonpos_of_mul_nonpos_right h hpos
    nlinarith [norm_nonneg p.1]
  · intro h
    have hsq : ‖p.1‖ ^ 2 ≤ 1 := by
      have := mul_self_le_mul_self (norm_nonneg p.1) h
      simpa [sq] using this
    exact mul_nonpos_of_nonneg_of_nonpos hpos.le (sub_nonpos.mpr hsq)

/-- On the domain of `horizontalDiskChart`, lying strictly inside the rounded core is equivalent
to lying in the open unit disk `‖p.1‖ < 1`. -/
theorem horizontalDiskChart_interior_iff (p : ℂ × ℝ) (hp : p ∈ horizontalDiskChart.source) :
    coreEquation (horizontalDiskChart p) < 0 ↔ p.1 ∈ ball (0 : ℂ) 1 := by
  rw [horizontalDiskChart_equation p hp, mem_ball_zero_iff]
  have hpos : 0 < 3 / 2 + 2 / 9 * p.2 ^ 2 := by positivity
  constructor
  · intro h
    have hlt : ‖p.1‖ ^ 2 - 1 < 0 := neg_of_mul_neg_right h hpos.le
    nlinarith [norm_nonneg p.1]
  · intro h
    have hsq : ‖p.1‖ ^ 2 < 1 := by
      have := mul_self_lt_mul_self (norm_nonneg p.1) h
      simpa [sq] using this
    exact mul_neg_of_pos_of_neg hpos (sub_neg.mpr hsq)

/-- The open horizontal disk thickening is contained in the closed horizontal block. -/
theorem horizontalOpenBlock_subset_closed : horizontalOpenBlock ⊆ horizontalClosedBlock :=
  image_mono (prod_mono_right Ioo_subset_Icc_self)

/-- The open vertical disk thickening is contained in the closed vertical block. -/
theorem verticalOpenBlock_subset_closed : verticalOpenBlock ⊆ verticalClosedBlock :=
  image_mono (prod_mono_right Ioo_subset_Icc_self)

/-- Both open disk thickenings are subsets of `roundedCore`. -/
theorem openDiskBlocks_subset_roundedCore :
    horizontalOpenBlock ⊆ roundedCore ∧ verticalOpenBlock ⊆ roundedCore :=
  ⟨horizontalOpenBlock_subset_closed.trans coordinateDiskCharts_subset.1,
    verticalOpenBlock_subset_closed.trans coordinateDiskCharts_subset.2⟩

/-- The two open meridian disk thickenings are disjoint. -/
theorem openDiskBlocks_disjoint : Disjoint horizontalOpenBlock verticalOpenBlock :=
  coordinateDiskCharts_disjoint.mono horizontalOpenBlock_subset_closed
    verticalOpenBlock_subset_closed

/-- `diskCut` is disjoint from the union of the two open meridian disk thickenings. -/
theorem diskCut_disjoint_openDiskBlocks :
    Disjoint diskCut (horizontalOpenBlock ∪ verticalOpenBlock) := by
  rw [← coordinateDiskCharts_cut]
  exact disjoint_sdiff_self_left

/-- Exact handlebody decomposition: `roundedCore` is the disjoint union of the closed three-ball
`diskCut` and the two disjoint open meridian disk thickenings. -/
theorem roundedCore_eq_diskCut_union_openDiskBlocks :
    roundedCore = diskCut ∪ (horizontalOpenBlock ∪ verticalOpenBlock) := by
  rw [← coordinateDiskCharts_cut, sdiff_union_of_subset]
  exact union_subset openDiskBlocks_subset_roundedCore.1 openDiskBlocks_subset_roundedCore.2

/-- The horizontal meridian boundary circle lies inside `horizontalClosedBlock`. -/
theorem horizontalMeridianBoundary_subset_closed :
    horizontalMeridianBoundary ⊆ horizontalClosedBlock :=
  image_mono (prod_mono sphere_subset_closedBall (singleton_subset_iff.mpr (by norm_num)))

/-- The vertical meridian boundary circle lies inside `verticalClosedBlock`. -/
theorem verticalMeridianBoundary_subset_closed :
    verticalMeridianBoundary ⊆ verticalClosedBlock :=
  image_mono (prod_mono sphere_subset_closedBall (singleton_subset_iff.mpr (by norm_num)))

/-- The two meridian boundary circles on the rounded surface are disjoint. -/
theorem meridianBoundaries_disjoint :
    Disjoint horizontalMeridianBoundary verticalMeridianBoundary :=
  coordinateDiskCharts_disjoint.mono horizontalMeridianBoundary_subset_closed
    verticalMeridianBoundary_subset_closed

/-- Every point of `horizontalMeridianBoundary` satisfies `coreEquation q = 0` (lies on the
rounded boundary). -/
theorem horizontalMeridianBoundary_coreEquation_zero {q : Ambient}
    (hq : q ∈ horizontalMeridianBoundary) : coreEquation q = 0 := by
  rcases hq with ⟨p, ⟨hp1, hp2⟩, rfl⟩
  have hmem : p ∈ closedBall (0 : ℂ) 1 ×ˢ Icc (-1 : ℝ) 1 :=
    ⟨sphere_subset_closedBall hp1, by rw [mem_singleton_iff.mp hp2]; norm_num⟩
  exact (horizontalDiskChart_on_boundary_iff p (horizontalDiskChart_contains hmem)).mpr hp1

/-- Every point of `verticalMeridianBoundary` satisfies `coreEquation q = 0`. -/
theorem verticalMeridianBoundary_coreEquation_zero {q : Ambient}
    (hq : q ∈ verticalMeridianBoundary) : coreEquation q = 0 := by
  rcases hq with ⟨p, ⟨hp1, hp2⟩, rfl⟩
  have hmem : p ∈ closedBall (0 : ℂ) 1 ×ˢ Icc (-1 : ℝ) 1 :=
    ⟨sphere_subset_closedBall hp1, by rw [mem_singleton_iff.mp hp2]; norm_num⟩
  exact (verticalDiskChart_on_boundary_iff p (verticalDiskChart_contains hmem)).mpr hp1

/-- Removing either meridian disk boundary leaves a connected, nonempty subset of
`RoundedBoundary`. -/
theorem meridianBoundaries_complements_connected :
    IsConnected {q : RoundedBoundary | q.val.val ∉ horizontalMeridianBoundary} ∧
    IsConnected {q : RoundedBoundary | q.val.val ∉ verticalMeridianBoundary} :=
  ⟨horizontalDisk_boundary_nonseparating.isConnected,
    verticalDisk_boundary_nonseparating.isConnected⟩

/-- The theta bridge is injective as a map `I → RoundedBoundary`. -/
theorem thetaBridge_injective : Function.Injective thetaBridge :=
  thetaBridge_isEmbedding.injective

/-- The two self-cuff basepoints `selfCuff true 1` and `selfCuff false 1` are distinct points of
`RoundedBoundary`. -/
theorem selfCuff_basepoints_ne : selfCuff true 1 ≠ selfCuff false 1 := by
  intro h
  have h01 : thetaBridge 0 = thetaBridge 1 := by
    rw [thetaBridge.source, thetaBridge.target, h]
  have hzero_eq_one : (0 : I) = (1 : I) := thetaBridge_injective h01
  have : (0 : ℝ) = 1 := congrArg Subtype.val hzero_eq_one
  norm_num at this

/-- The theta bridge identifies the unit interval homeomorphically with its embedded arc image
on `RoundedBoundary`. -/
def thetaBridgeRangeHomeomorph : I ≃ₜ Set.range thetaBridge :=
  thetaBridge_isEmbedding.toHomeomorph

/-- The image of the theta bridge on `RoundedBoundary` is compact, path-connected, and
contractible. -/
theorem thetaBridge_range_topology :
    IsCompact (Set.range thetaBridge) ∧
    IsPathConnected (Set.range thetaBridge) ∧
    ContractibleSpace (Set.range thetaBridge) := by
  have _ : ContractibleSpace I :=
    (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, left_mem_Icc.mpr zero_le_one⟩
  have hcomp : IsCompact (Set.range thetaBridge) := isCompact_range thetaBridge.continuous
  have hpc : IsPathConnected (Set.range thetaBridge) :=
    isPathConnected_range thetaBridge.continuous
  have hcontr : ContractibleSpace (Set.range thetaBridge) :=
    thetaBridgeRangeHomeomorph.symm.contractibleSpace
  exact ⟨hcomp, hpc, hcontr⟩

/-- The two self cuffs lie in disjoint open strips (opposite sheets) of `RoundedBoundary`, hence
have disjoint ranges. -/
theorem selfCuff_ranges_disjoint :
    Disjoint (Set.range (selfCuff true)) (Set.range (selfCuff false)) := by
  refine disjoint_left.mpr fun p ht hf => ?_
  have h1 := ((mem_range_selfCuff true p).mp ht).1
  have h2 := ((mem_range_selfCuff false p).mp hf).1
  change 0 < (1 : ℝ) * p.val.val.2 at h1
  change 0 < (-1 : ℝ) * p.val.val.2 at h2
  linarith

/-- Exact intersection of `thetaBridge` with both self cuffs: the bridge meets `selfCuff true`
exclusively at `t = 0` and `selfCuff false` exclusively at `t = 1`. -/
theorem thetaBridge_meets_selfCuff_iff (t : I) (b : Bool) :
    thetaBridge t ∈ Set.range (selfCuff b) ↔ (b = true ∧ t = 0) ∨ (b = false ∧ t = 1) := by
  constructor
  · intro hm
    by_cases h0 : t = 0
    · subst h0
      rw [thetaBridge.source] at hm
      cases b with
      | true => exact Or.inl ⟨rfl, rfl⟩
      | false =>
        exact False.elim (disjoint_left.mp selfCuff_ranges_disjoint ⟨1, rfl⟩ hm)
    · by_cases h1 : t = 1
      · subst h1
        rw [thetaBridge.target] at hm
        cases b with
        | false => exact Or.inr ⟨rfl, rfl⟩
        | true =>
          exact False.elim (disjoint_right.mp selfCuff_ranges_disjoint ⟨1, rfl⟩ hm)
      · have hpos : 0 < (t : ℝ) := lt_of_le_of_ne t.property.1 (fun h => h0 (Subtype.ext h.symm))
        have hlt : (t : ℝ) < 1 := lt_of_le_of_ne t.property.2 (fun h => h1 (Subtype.ext h))
        exact False.elim (thetaBridge_interior_avoids_self t hpos hlt b hm)
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rw [thetaBridge.source]
      exact ⟨1, rfl⟩
    · rw [thetaBridge.target]
      exact ⟨1, rfl⟩

/-- The reversed theta bridge `thetaBridge.symm` is also a topological embedding. -/
theorem thetaBridge_symm_isEmbedding : IsEmbedding thetaBridge.symm := by
  have hrev : IsHomeomorph (unitInterval.symm : I → I) :=
    (Homeomorph.mk
      ⟨unitInterval.symm, unitInterval.symm, unitInterval.symm_symm, unitInterval.symm_symm⟩
      unitInterval.continuous_symm unitInterval.continuous_symm).isHomeomorph
  exact thetaBridge_isEmbedding.comp hrev.isEmbedding

/-- Every point on `RoundedBoundary` has torus projection inside `puncturedTorus`. -/
theorem roundedBoundary_proj_mem_puncturedTorus (q : RoundedBoundary) :
    q.val.val.1 ∈ puncturedTorus := by
  have hzero : coreEquation q.val.val = 0 :=
    (Set.ext_iff.mp roundedCore_boundary q.val).mp q.property
  have hpos : 0 < torusRadiusSq q.val.val.1 := by
    have heq : q.val.val.2 ^ 2 + 1 / 2 - torusRadiusSq q.val.val.1 = 0 := hzero
    linarith [sq_nonneg q.val.val.2]
  exact (torusRadiusSq_pos_iff q.val.val.1).mp hpos

/-- Explicit torus-projection loop of `thetaBridge` inside `puncturedTorus`, based at
`torusBase = (1, 1)`. -/
def thetaBridgeTorusPath : Path torusBase torusBase where
  toFun t := ⟨(thetaBridge t).val.val.1, roundedBoundary_proj_mem_puncturedTorus (thetaBridge t)⟩
  continuous_toFun :=
    (continuous_fst.comp (continuous_subtypeVal.comp
      (continuous_subtypeVal.comp thetaBridge.continuous))).subtype_mk _
  source' := by
    apply Subtype.ext
    change (thetaBridge 0).val.val.1 = (1, 1)
    rw [thetaBridge.source, selfCuff_horizontal_torus]
  target' := by
    apply Subtype.ext
    change (thetaBridge 1).val.val.1 = (1, 1)
    rw [thetaBridge.target, selfCuff_vertical_torus]

/-- The torus-projected theta bridge loop is null-homotopic at `torusBase`. -/
theorem thetaBridgeTorusPath_homotopic_refl :
    thetaBridgeTorusPath.Homotopic (Path.refl torusBase) :=
  thetaBridge_projection_null thetaBridgeTorusPath (fun _ => rfl)

/-- The path-order fundamental group class of `thetaBridgeTorusPath` is trivial (`1`). -/
theorem pathClass_thetaBridgeTorusPath_eq_one :
    pathClass thetaBridgeTorusPath = 1 :=
  (pathClass_eq thetaBridgeTorusPath_homotopic_refl).trans pathClass_refl

/-- Under the van Kampen free-group identification `torusGroupEquiv`, `thetaBridgeTorusPath`
maps to `1 : FreeGroup (Fin 2)`. -/
theorem torusGroupEquiv_thetaBridgeTorusPath :
    torusGroupEquiv (pathClass thetaBridgeTorusPath) = 1 := by
  rw [pathClass_thetaBridgeTorusPath_eq_one, map_one]

/-- The reversed torus-projected bridge loop also represents the identity in `PathGroup`. -/
theorem pathClass_thetaBridgeTorusPath_symm_eq_one :
    pathClass thetaBridgeTorusPath.symm = 1 := by
  rw [pathClass_symm, pathClass_thetaBridgeTorusPath_eq_one, inv_one]

/-- Packaged Pillar 4 uniting `ProductBarDiskCut`, `ProductBarDiskCharts`,
`ProductBarDiskBoundaries`, and `ProductBarThetaBridge`. -/
structure ProductBarDiskThetaPillar : Prop where
  /-- The excised core equals `diskCut`. -/
  cut_eq : excisedRoundedCore = diskCut
  /-- `roundedCore` decomposes into `diskCut` and the two open disk thickenings. -/
  core_decomp : roundedCore = diskCut ∪ (horizontalOpenBlock ∪ verticalOpenBlock)
  /-- The two closed disk thickenings are disjoint. -/
  blocks_disjoint : Disjoint horizontalClosedBlock verticalClosedBlock
  /-- The two meridian disk boundaries are disjoint. -/
  boundaries_disjoint : Disjoint horizontalMeridianBoundary verticalMeridianBoundary
  /-- Both meridian disk boundaries are nonseparating on `RoundedBoundary`. -/
  boundaries_nonseparating :
    IsPathConnected {q : RoundedBoundary | q.val.val ∉ horizontalMeridianBoundary} ∧
    IsPathConnected {q : RoundedBoundary | q.val.val ∉ verticalMeridianBoundary}
  /-- `diskCut` is contractible. -/
  cut_contractible : ContractibleSpace diskCut
  /-- `thetaBridge` is an embedding meeting `selfCuff` exclusively at its endpoints. -/
  bridge_embedding : IsEmbedding thetaBridge
  /-- The torus projection of `thetaBridge` is trivial in `PathGroup puncturedTorus torusBase`. -/
  bridge_loop_trivial : pathClass thetaBridgeTorusPath = 1

/-- Canonical theorem certifying Pillar 4 unconditionally from the four `ProductBar*` leaves. -/
theorem mkProductBarDiskThetaPillar : ProductBarDiskThetaPillar :=
  ⟨coordinateDiskCharts_cut, roundedCore_eq_diskCut_union_openDiskBlocks,
    coordinateDiskCharts_disjoint, meridianBoundaries_disjoint,
    ⟨horizontalDisk_boundary_nonseparating, verticalDisk_boundary_nonseparating⟩,
    diskCut_contractible, thetaBridge_isEmbedding, pathClass_thetaBridgeTorusPath_eq_one⟩

end ProductBarDiskAndTheta

/-! ### Section 5: Satellite Gluing Groups, Torus-Knot Companions, Fillings & Links -/

section SatelliteCompanionAndLink

section GeneralSatelliteFunctoriality

variable {L₁ L₂ T₁ T₂ : Type*} [Group L₁] [Group L₂] [Group T₁] [Group T₂]

/-- Functorial map between peripheral gluing groups `GroupOf` induced by compatible link and
companion homomorphisms preserving the marked peripheral pairs. -/
def groupOfMap {mJ₁ lJ₁ : L₁} {mT₁ lT₁ : T₁} {mJ₂ lJ₂ : L₂} {mT₂ lT₂ : T₂}
    (f : L₁ →* L₂) (g : T₁ →* T₂)
    (hmJ : f mJ₁ = mJ₂) (hlJ : f lJ₁ = lJ₂)
    (hmT : g mT₁ = mT₂) (hlT : g lT₁ = lT₂) :
    GroupOf mJ₁ lJ₁ mT₁ lT₁ →* GroupOf mJ₂ lJ₂ mT₂ lT₂ :=
  Satellite.lift mJ₁ lJ₁ mT₁ lT₁
    ((Satellite.link mJ₂ lJ₂ mT₂ lT₂).comp f)
    ((Satellite.companion mJ₂ lJ₂ mT₂ lT₂).comp g)
    (by simp [hmJ, hlT, meridian_eq])
    (by simp [hlJ, hmT, longitude_eq])

/-- Action of `groupOfMap` on link-group elements. -/
theorem groupOfMap_link {mJ₁ lJ₁ : L₁} {mT₁ lT₁ : T₁} {mJ₂ lJ₂ : L₂} {mT₂ lT₂ : T₂}
    (f : L₁ →* L₂) (g : T₁ →* T₂)
    (hmJ : f mJ₁ = mJ₂) (hlJ : f lJ₁ = lJ₂)
    (hmT : g mT₁ = mT₂) (hlT : g lT₁ = lT₂) (x : L₁) :
    groupOfMap f g hmJ hlJ hmT hlT (Satellite.link mJ₁ lJ₁ mT₁ lT₁ x) =
      Satellite.link mJ₂ lJ₂ mT₂ lT₂ (f x) :=
  Satellite.lift_link _ _ _ _ _ _ _ _ x

/-- Action of `groupOfMap` on companion-group elements. -/
theorem groupOfMap_companion {mJ₁ lJ₁ : L₁} {mT₁ lT₁ : T₁} {mJ₂ lJ₂ : L₂} {mT₂ lT₂ : T₂}
    (f : L₁ →* L₂) (g : T₁ →* T₂)
    (hmJ : f mJ₁ = mJ₂) (hlJ : f lJ₁ = lJ₂)
    (hmT : g mT₁ = mT₂) (hlT : g lT₁ = lT₂) (y : T₁) :
    groupOfMap f g hmJ hlJ hmT hlT (Satellite.companion mJ₁ lJ₁ mT₁ lT₁ y) =
      Satellite.companion mJ₂ lJ₂ mT₂ lT₂ (g y) :=
  Satellite.lift_companion _ _ _ _ _ _ _ _ y

/-- Isomorphism of peripheral gluing groups induced by peripheral-preserving isomorphisms on the
link and companion groups. -/
def groupOfEquiv {mJ₁ lJ₁ : L₁} {mT₁ lT₁ : T₁} {mJ₂ lJ₂ : L₂} {mT₂ lT₂ : T₂}
    (eL : L₁ ≃* L₂) (eT : T₁ ≃* T₂)
    (hmJ : eL mJ₁ = mJ₂) (hlJ : eL lJ₁ = lJ₂)
    (hmT : eT mT₁ = mT₂) (hlT : eT lT₁ = lT₂) :
    GroupOf mJ₁ lJ₁ mT₁ lT₁ ≃* GroupOf mJ₂ lJ₂ mT₂ lT₂ :=
  MonoidHom.toMulEquiv
    (groupOfMap eL.toMonoidHom eT.toMonoidHom hmJ hlJ hmT hlT)
    (groupOfMap eL.symm.toMonoidHom eT.symm.toMonoidHom
      (by simp [← hmJ])
      (by simp [← hlJ])
      (by simp [← hmT])
      (by simp [← hlT]))
    (by
      apply Satellite.hom_ext
      · apply MonoidHom.ext; intro x
        simp [groupOfMap_link]
      · apply MonoidHom.ext; intro y
        simp [groupOfMap_companion])
    (by
      apply Satellite.hom_ext
      · apply MonoidHom.ext; intro x
        simp [groupOfMap_link]
      · apply MonoidHom.ext; intro y
        simp [groupOfMap_companion])

/-- Action of `groupOfEquiv` on link-group elements. -/
theorem groupOfEquiv_link {mJ₁ lJ₁ : L₁} {mT₁ lT₁ : T₁} {mJ₂ lJ₂ : L₂} {mT₂ lT₂ : T₂}
    (eL : L₁ ≃* L₂) (eT : T₁ ≃* T₂)
    (hmJ : eL mJ₁ = mJ₂) (hlJ : eL lJ₁ = lJ₂)
    (hmT : eT mT₁ = mT₂) (hlT : eT lT₁ = lT₂) (x : L₁) :
    groupOfEquiv eL eT hmJ hlJ hmT hlT (Satellite.link mJ₁ lJ₁ mT₁ lT₁ x) =
      Satellite.link mJ₂ lJ₂ mT₂ lT₂ (eL x) :=
  groupOfMap_link eL.toMonoidHom eT.toMonoidHom hmJ hlJ hmT hlT x

end GeneralSatelliteFunctoriality

section ConcreteSatelliteKnotAndBar

/-- The concrete satellite knot group `π₁ E(K(p))` obtained by gluing the crossing-circle link
`LinkGroup` to the torus-knot companion `TorusKnotGroup p` along `(m_J = λ_T, l_J = μ_T)`. -/
abbrev SatelliteKnotGroup (p : ℕ) :=
  GroupOf LinkGroup.mJ LinkGroup.lJ (companionMeridian p) (companionLongitude p)

/-- The concrete satellite knot-bar group `π₁ H(K(p)) = F(a, b) *_{ab = m_D} π₁ E(K(p))`. -/
abbrev SatelliteBarGroup (p : ℕ) :=
  BarGroupOf LinkGroup.mD LinkGroup.mJ LinkGroup.lJ (companionMeridian p) (companionLongitude p)

/-- Canonical inclusion of `LinkGroup` into `SatelliteKnotGroup p`. -/
abbrev satLink (p : ℕ) : LinkGroup →* SatelliteKnotGroup p :=
  Satellite.link LinkGroup.mJ LinkGroup.lJ (companionMeridian p) (companionLongitude p)

/-- Canonical inclusion of `TorusKnotGroup p` into `SatelliteKnotGroup p`. -/
abbrev satCompanion (p : ℕ) : TorusKnotGroup p →* SatelliteKnotGroup p :=
  Satellite.companion LinkGroup.mJ LinkGroup.lJ (companionMeridian p) (companionLongitude p)

/-- In `SatelliteKnotGroup p`, the peripheral torus gluing identifies every `m_J^a l_J^b` with
`μ_T^b λ_T^a`. -/
theorem satelliteKnot_torus_word (p : ℕ) (a b : ℤ) :
    satLink p (LinkGroup.mJ ^ a * LinkGroup.lJ ^ b) =
      satCompanion p (companionMeridian p ^ b * companionLongitude p ^ a) :=
  Satellite.torus_word LinkGroup.mJ LinkGroup.lJ (companionMeridian p) (companionLongitude p)
    (commute_companionMeridian_longitude p) a b

/-- In `SatelliteKnotGroup p`, the companion Seifert fiber `f = λ_T μ_T^{2p}` equals the link
peripheral slope `m_J l_J^{2p}`. -/
theorem satelliteKnot_fiber_eq (p : ℕ) :
    satCompanion p (companionFiber p) = satLink p (LinkGroup.mJ * LinkGroup.lJ ^ (2 * p)) := by
  rw [← companionLongitude_mul_meridian_pow p, map_mul, map_pow, map_mul, map_pow,
    ← meridian_eq, ← longitude_eq]

/-- In `SatelliteKnotGroup p`, the companion Seifert fiber commutes with every companion element,
and the link peripheral pairs `(m_J, l_J)` and `(l_D, m_D)` commute. -/
theorem satelliteKnot_peripheral_commutes (p : ℕ) :
    Commute (satLink p LinkGroup.mJ) (satLink p LinkGroup.lJ) ∧
    Commute (satLink p LinkGroup.lD) (satLink p LinkGroup.mD) ∧
    ∀ x : TorusKnotGroup p, Commute (satCompanion p (companionFiber p)) (satCompanion p x) :=
  ⟨LinkGroup.commute_mJ_lJ.map (satLink p),
    LinkGroup.commute_lD_mD.map (satLink p),
    fun x => (commute_companionFiber p x).map (satCompanion p)⟩

/-- Unconditional meridian normal generation for `SatelliteKnotGroup p` (every odd `p`),
discharging all three hypotheses of `Satellite.normallyGenerated` using `SatelliteLink` and
`SatelliteCompanion`. -/
theorem satelliteKnot_normallyGenerated {p : ℕ} (hp : Odd p) :
    Subgroup.normalClosure {satLink p LinkGroup.mD} = ⊤ :=
  Satellite.normallyGenerated LinkGroup.mD LinkGroup.mJ LinkGroup.lJ
    (companionMeridian p) (companionLongitude p)
    LinkGroup.normalClosure_meridians
    LinkGroup.lJ_mem_normalClosure_mD
    (normalClosure_companionMeridian hp)

/-- Unconditional self-circle normal generation for `SatelliteBarGroup p` (every odd `p`),
uniting `SatelliteGroup`, `SatelliteCompanion`, and `SatelliteLink`. -/
theorem satelliteBar_normallyGenerated {p : ℕ} (hp : Odd p) :
    Subgroup.normalClosure
      {(QuotientGroup.mk (Monoid.Coprod.inl (FreeGroup.of (0 : Fin 2))) : SatelliteBarGroup p),
       QuotientGroup.mk (Monoid.Coprod.inl (FreeGroup.of (1 : Fin 2)))} = ⊤ :=
  Satellite.bar_normallyGenerated LinkGroup.mD LinkGroup.mJ LinkGroup.lJ
    (companionMeridian p) (companionLongitude p)
    LinkGroup.normalClosure_meridians
    LinkGroup.lJ_mem_normalClosure_mD
    (normalClosure_companionMeridian hp)

/-- Under `LinkGroup.toUnknot`, both preferred longitudes `l_J` and `l_D` vanish. -/
theorem toUnknot_longitudes :
    LinkGroup.toUnknot LinkGroup.lJ = 1 ∧ LinkGroup.toUnknot LinkGroup.lD = 1 := by
  have hc : LinkGroup.toUnknot LinkGroup.c = 1 := by
    simp [LinkGroup.c, LinkGroup.toUnknot_u, LinkGroup.toUnknot_v]
  refine ⟨?_, ?_⟩
  · simp [LinkGroup.lJ, hc, LinkGroup.toUnknot_u]
  · simp [LinkGroup.lD, hc, LinkGroup.toUnknot_mJ]

/-- The canonical knot abelianization homomorphism `SatelliteKnotGroup p →* Multiplicative ℤ`
sending the knot meridian `m_D` to `+1`, killing `l_D`, `m_J`, `l_J`, and the entire companion. -/
def satelliteAbelianization (p : ℕ) : SatelliteKnotGroup p →* Multiplicative ℤ :=
  Satellite.lift LinkGroup.mJ LinkGroup.lJ (companionMeridian p) (companionLongitude p)
    LinkGroup.toUnknot 1
    (by simp [LinkGroup.toUnknot_mJ])
    (by simp [toUnknot_longitudes.1])

/-- `satelliteAbelianization p` sends the knot meridian `m_D` to `+1` and `l_D` to `1`. -/
theorem satelliteAbelianization_peripheral (p : ℕ) :
    satelliteAbelianization p (satLink p LinkGroup.mD) = Multiplicative.ofAdd 1 ∧
    satelliteAbelianization p (satLink p LinkGroup.lD) = 1 ∧
    satelliteAbelianization p (satLink p LinkGroup.mJ) = 1 ∧
    satelliteAbelianization p (satLink p LinkGroup.lJ) = 1 :=
  ⟨by rw [satelliteAbelianization, Satellite.lift_link]; exact LinkGroup.toUnknot_u,
    by rw [satelliteAbelianization, Satellite.lift_link]; exact toUnknot_longitudes.2,
    by rw [satelliteAbelianization, Satellite.lift_link]; exact LinkGroup.toUnknot_mJ,
    by rw [satelliteAbelianization, Satellite.lift_link]; exact toUnknot_longitudes.1⟩

/-- `satelliteAbelianization p` is surjective onto `Multiplicative ℤ` for every `p`. -/
theorem satelliteAbelianization_surjective (p : ℕ) :
    Function.Surjective (satelliteAbelianization p) := by
  intro z
  refine ⟨satLink p LinkGroup.mD ^ Multiplicative.toAdd z, ?_⟩
  rw [map_zpow, (satelliteAbelianization_peripheral p).1]
  exact cyclic_generator_zpow z

/-- Universal abelianization property of `SatelliteKnotGroup p` for every odd `p`: any
homomorphism `φ : SatelliteKnotGroup p →* A` into a commutative group factors uniquely through
`satelliteAbelianization p`, sending `x ↦ φ (satLink p m_D) ^ (satelliteAbelianization p x)`. -/
theorem satelliteAbelianization_universal {p : ℕ} (hp : Odd p) {A : Type*} [CommGroup A]
    (φ : SatelliteKnotGroup p →* A) :
    φ = (zpowersHom A (φ (satLink p LinkGroup.mD))).comp (satelliteAbelianization p) := by
  let ψ := (zpowersHom A (φ (satLink p LinkGroup.mD))).comp (satelliteAbelianization p)
  let diff : SatelliteKnotGroup p →* A :=
    { toFun := fun x => φ x * (ψ x)⁻¹
      map_one' := by simp
      map_mul' := fun x y => by
        simp only [map_mul, mul_inv]
        ac_rfl }
  have hker : Subgroup.normalClosure {satLink p LinkGroup.mD} ≤ diff.ker := by
    apply Subgroup.normalClosure_le_normal
    rw [Set.singleton_subset_iff, SetLike.mem_coe, MonoidHom.mem_ker]
    change φ (satLink p LinkGroup.mD) * (ψ (satLink p LinkGroup.mD))⁻¹ = 1
    have hψ : ψ (satLink p LinkGroup.mD) = φ (satLink p LinkGroup.mD) := by
      simp [ψ, (satelliteAbelianization_peripheral p).1]
    rw [hψ, mul_inv_cancel]
  rw [satelliteKnot_normallyGenerated hp, top_le_iff] at hker
  apply MonoidHom.ext
  intro x
  have hx : diff x = 1 := by
    rw [← MonoidHom.mem_ker, hker]
    trivial
  exact mul_inv_eq_one.mp hx

/-- In any commutative group `A`, every homomorphism out of `TorusKnotGroup p` (odd `p`) kills
the preferred companion longitude `λ_T` and maps `b_T ↦ μ_T^p`, `r ↦ μ_T^2`. -/
theorem torusKnot_commGroup_hom_longitude {p : ℕ} (hp : Odd p) {A : Type*} [CommGroup A]
    (g : TorusKnotGroup p →* A) :
    g (companionLongitude p) = 1 ∧
    g (companionAxis p) = g (companionMeridian p) ^ 2 ∧
    g (companionB p) = g (companionMeridian p) ^ p := by
  obtain ⟨m, rfl⟩ := hp
  have hm : (2 * m + 1 - 1) / 2 = m := by omega
  have hmer : g (companionMeridian (2 * m + 1)) =
      g (companionB (2 * m + 1)) * (g (companionAxis (2 * m + 1)) ^ m)⁻¹ := by
    rw [companionMeridian, hm, map_mul, map_inv, map_pow]
  have hrel : g (companionB (2 * m + 1)) ^ 2 = g (companionAxis (2 * m + 1)) ^ (2 * m + 1) := by
    simpa only [map_pow] using congrArg g (companionB_sq_eq_axis_pow (2 * m + 1))
  have haxis : g (companionAxis (2 * m + 1)) = g (companionMeridian (2 * m + 1)) ^ 2 := by
    rw [hmer, mul_pow, inv_pow, ← pow_mul, mul_comm m 2, hrel, pow_succ]
    group
  have hb : g (companionB (2 * m + 1)) = g (companionMeridian (2 * m + 1)) ^ (2 * m + 1) := by
    have h1 : g (companionB (2 * m + 1)) =
        g (companionMeridian (2 * m + 1)) * g (companionAxis (2 * m + 1)) ^ m :=
      eq_mul_of_mul_inv_eq hmer.symm
    rw [h1, haxis, ← pow_mul, ← pow_succ']
  have hlong : g (companionLongitude (2 * m + 1)) = 1 := by
    rw [companionLongitude, companionFiber, map_mul, map_inv, map_pow, map_pow, hb, ← pow_mul,
      mul_comm (2 * m + 1) 2, mul_inv_cancel]
  exact ⟨hlong, haxis, hb⟩

/-- Obstruction theorem (`SatelliteLink` ↔ `SatelliteCompanion`): for every odd `p`, the parity
sign character `LinkGroup.paritySign : LinkGroup →* ℤˣ` does NOT factor through
`satLink p : LinkGroup →* SatelliteKnotGroup p` (because `m_J = λ_T` is killed by every abelian
quotient of `TorusKnotGroup p`, whereas `paritySign m_J = -1`). -/
theorem no_paritySign_extension_to_satellite {p : ℕ} (hp : Odd p) :
    ¬ ∃ χ : SatelliteKnotGroup p →* ℤˣ, χ.comp (satLink p) = LinkGroup.paritySign := by
  rintro ⟨χ, hχ⟩
  have h1 : χ (satLink p LinkGroup.mJ) = -1 := by
    have := DFunLike.congr_fun hχ LinkGroup.mJ
    simpa [LinkGroup.paritySign_mJ] using this
  have h2 : χ (satLink p LinkGroup.mJ) = 1 := by
    rw [meridian_eq]
    exact (torusKnot_commGroup_hom_longitude hp (χ.comp (satCompanion p))).1
  rw [h2] at h1
  exact absurd h1 (by decide)

/-- The `p = 1` unknot-companion specialization identifies `SatelliteKnotGroup 1` with
`CyclicCompanion LinkGroup.mJ LinkGroup.lJ` via `torusKnotOneEquiv`. -/
def satelliteKnotOneEquivCyclic :
    SatelliteKnotGroup 1 ≃* CyclicCompanion LinkGroup.mJ LinkGroup.lJ :=
  groupOfEquiv (MulEquiv.refl LinkGroup) torusKnotOneEquiv
    rfl rfl torusKnotOneEquiv_meridian torusKnotOneEquiv_longitude

/-- Action of `satelliteKnotOneEquivCyclic` on link-group elements. -/
theorem satelliteKnotOneEquivCyclic_link (x : LinkGroup) :
    satelliteKnotOneEquivCyclic (satLink 1 x) =
      Satellite.link LinkGroup.mJ LinkGroup.lJ (Multiplicative.ofAdd (1 : ℤ)) 1 x :=
  groupOfEquiv_link (MulEquiv.refl LinkGroup) torusKnotOneEquiv
    rfl rfl torusKnotOneEquiv_meridian torusKnotOneEquiv_longitude x

/-- Composing with `cyclicCompanionEquiv` identifies `SatelliteKnotGroup 1` with the meridional
filling `MeridianFilling LinkGroup.mJ`. -/
def satelliteKnotOneEquivFilling :
    SatelliteKnotGroup 1 ≃* MeridianFilling LinkGroup.mJ :=
  satelliteKnotOneEquivCyclic.trans (cyclicCompanionEquiv LinkGroup.mJ LinkGroup.lJ)

/-- Complete `p = 1` unknot-companion chain (`SatelliteCompanion` → `SatelliteFilling` →
`SatelliteLink`): `SatelliteKnotGroup 1 ≃* Multiplicative ℤ`. -/
def satelliteKnotOneEquivInt : SatelliteKnotGroup 1 ≃* Multiplicative ℤ :=
  satelliteKnotOneEquivFilling.trans LinkGroup.meridianFillingEquiv

/-- Under `satelliteKnotOneEquivInt`, the knot meridian `m_D` maps to `+1` and `l_D` maps to
`1`, certifying that `K(1)` has the infinite-cyclic unknot peripheral group. -/
theorem satelliteKnotOneEquivInt_peripheral :
    satelliteKnotOneEquivInt (satLink 1 LinkGroup.mD) = Multiplicative.ofAdd 1 ∧
    satelliteKnotOneEquivInt (satLink 1 LinkGroup.lD) = 1 ∧
    satelliteKnotOneEquivInt (satLink 1 LinkGroup.mJ) = 1 := by
  have hlink (x : LinkGroup) :
      satelliteKnotOneEquivInt (satLink 1 x) =
        LinkGroup.meridianFillingEquiv (QuotientGroup.mk x) := by
    simp only [satelliteKnotOneEquivInt, satelliteKnotOneEquivFilling, MulEquiv.trans_apply]
    rw [satelliteKnotOneEquivCyclic_link, cyclicCompanionEquiv_link]
  refine ⟨?_, ?_, ?_⟩
  · rw [hlink, LinkGroup.meridianFillingEquiv_mD]
  · rw [hlink, LinkGroup.meridianFilling_lD_eq_one, map_one]
  · rw [hlink]
    change LinkGroup.meridianFillingEquiv
      (QuotientGroup.mk' (Subgroup.normalClosure {LinkGroup.mJ}) LinkGroup.mJ) = 1
    rw [meridianFilling_eq_one, map_one]

/-- In particular, `SatelliteKnotGroup 1` is abelian (every two elements commute). -/
theorem satelliteKnotOne_commute (x y : SatelliteKnotGroup 1) : Commute x y := by
  apply satelliteKnotOneEquivInt.injective
  simp only [map_mul]
  exact mul_comm _ _

/-- At twist parameter `n = 0`, `TwistFilling 0` is literally `MeridianFilling LinkGroup.mJ`. -/
def twistFillingZeroEquivMeridian :
    LinkGroup.TwistFilling 0 ≃* MeridianFilling LinkGroup.mJ :=
  QuotientGroup.quotientMulEquivOfEq (by simp [mul_one])

/-- Combining `twistFillingEquiv 0` with `LinkGroup.meridianFillingEquiv` proves that the
zero-twist double-twist knot group `DoubleTwistGroup 0` is isomorphic to `Multiplicative ℤ`. -/
def doubleTwistZeroEquivInt : LinkGroup.DoubleTwistGroup 0 ≃* Multiplicative ℤ :=
  (LinkGroup.twistFillingEquiv 0).symm.trans
    (twistFillingZeroEquivMeridian.trans LinkGroup.meridianFillingEquiv)

/-- For every `n : ℤ`, the first meridian `u = PresentedGroup.of 0` normally generates
`DoubleTwistGroup n`. -/
theorem doubleTwistGroup_normallyGenerated (n : ℤ) :
    Subgroup.normalClosure {(PresentedGroup.of 0 : LinkGroup.DoubleTwistGroup n)} = ⊤ := by
  let N := Subgroup.normalClosure {(PresentedGroup.of 0 : LinkGroup.DoubleTwistGroup n)}
  have h0 : (PresentedGroup.of 0 : LinkGroup.DoubleTwistGroup n) ∈ N :=
    Subgroup.subset_normalClosure rfl
  let u₀ : LinkGroup.DoubleTwistGroup n := PresentedGroup.of 0
  let v₀ : LinkGroup.DoubleTwistGroup n := PresentedGroup.of 1
  let c₀ : LinkGroup.DoubleTwistGroup n := (u₀⁻¹ * v₀) ^ 2
  let w₀ : LinkGroup.DoubleTwistGroup n := u₀ * c₀ * u₀⁻¹ * c₀⁻¹
  have hrel : w₀ ^ n * u₀ * (w₀ ^ n)⁻¹ = v₀ := by
    have h : PresentedGroup.mk {LinkGroup.doubleTwistRelator n}
        (LinkGroup.doubleTwistWWord ^ n * FreeGroup.of 0 *
          (LinkGroup.doubleTwistWWord ^ n)⁻¹ * (FreeGroup.of 1)⁻¹) = 1 :=
      PresentedGroup.one_of_mem rfl
    rw [LinkGroup.doubleTwistWWord] at h
    simp only [map_mul, map_inv, map_pow, map_zpow, mul_inv_eq_one] at h
    exact h
  have h1 : v₀ ∈ N := by
    rw [← hrel]
    have hN : N.Normal := inferInstance
    exact hN.conj_mem u₀ h0 (w₀ ^ n)
  rw [eq_top_iff]
  rintro x -
  obtain ⟨word, rfl⟩ := PresentedGroup.mk_surjective _ x
  induction word using FreeGroup.induction_on with
  | one => exact one_mem N
  | of i =>
    fin_cases i
    · exact h0
    · exact h1
  | inv_of _ ih => simpa only [map_inv] using inv_mem ih
  | mul _ _ iha ihb => simpa only [map_mul] using mul_mem iha ihb

/-- For every `n : ℤ`, the meridian `m_D` normally generates `LinkGroup.TwistFilling n`. -/
theorem twistFilling_normallyGenerated (n : ℤ) :
    Subgroup.normalClosure {(QuotientGroup.mk LinkGroup.mD : LinkGroup.TwistFilling n)} = ⊤ := by
  let e := LinkGroup.twistFillingEquiv n
  let N := Subgroup.normalClosure {(QuotientGroup.mk LinkGroup.mD : LinkGroup.TwistFilling n)}
  have he : e (QuotientGroup.mk LinkGroup.mD) = PresentedGroup.of 0 := by
    simp [e, LinkGroup.twistFillingEquiv, LinkGroup.toDoubleTwist, LinkGroup.toDoubleTwistAux,
      LinkGroup.doubleTwistGen, LinkGroup.mD, LinkGroup.u]
  have hle : Subgroup.normalClosure {(PresentedGroup.of 0 : LinkGroup.DoubleTwistGroup n)} ≤
      N.comap e.symm.toMonoidHom := by
    apply Subgroup.normalClosure_le_normal
    rw [Set.singleton_subset_iff]
    change e.symm (PresentedGroup.of 0) ∈ N
    rw [← he, e.symm_apply_apply]
    exact Subgroup.subset_normalClosure rfl
  rw [eq_top_iff]
  rintro x -
  have hx : e x ∈ N.comap e.symm.toMonoidHom :=
    hle ((doubleTwistGroup_normallyGenerated n).symm ▸ Subgroup.mem_top (e x))
  simpa [Subgroup.mem_comap] using hx

/-- Cross-leaf representation theorem (`SatelliteLink` ↔ `DoubleTwist`): every pair `u, v ∈ SL₂ K`
with `tr u = tr v = c`, `u ≠ v`, satisfying the Chebyshev relator equation (3.3), induces a
group homomorphism `DoubleTwistGroup n →* Matrix.SpecialLinearGroup (Fin 2) K`. -/
def doubleTwistGroupSL2Hom {K : Type*} [Field K] {u v : Matrix.SpecialLinearGroup (Fin 2) K}
    {c : K} (hu : Matrix.trace (u : Matrix (Fin 2) (Fin 2) K) = c)
    (hv : Matrix.trace (v : Matrix (Fin 2) (Fin 2) K) = c)
    (huv : u ≠ v) (n : ℤ)
    (hcheb : (Polynomial.Chebyshev.S K (n - 2)).eval
        (Matrix.trace ((ExoticS4.Characters.DoubleTwist.w u v :
          Matrix.SpecialLinearGroup (Fin 2) K) : Matrix (Fin 2) (Fin 2) K)) =
      (Polynomial.Chebyshev.S K (n - 1)).eval
        (Matrix.trace ((ExoticS4.Characters.DoubleTwist.w u v :
          Matrix.SpecialLinearGroup (Fin 2) K) : Matrix (Fin 2) (Fin 2) K)) *
        (1 - Matrix.trace ((u * v⁻¹ : Matrix.SpecialLinearGroup (Fin 2) K) :
            Matrix (Fin 2) (Fin 2) K) *
          (Matrix.trace ((u * v⁻¹ : Matrix.SpecialLinearGroup (Fin 2) K) :
            Matrix (Fin 2) (Fin 2) K) - 1) *
          (Matrix.trace ((u * v⁻¹ : Matrix.SpecialLinearGroup (Fin 2) K) :
            Matrix (Fin 2) (Fin 2) K) + 2 - c ^ 2))) :
    LinkGroup.DoubleTwistGroup n →* Matrix.SpecialLinearGroup (Fin 2) K :=
  PresentedGroup.toGroup (f := ![u, v]) <| by
    rintro _ ⟨⟩
    have hrel := (ExoticS4.Characters.DoubleTwist.relator_iff hu hv huv n).mpr hcheb
    have hw : FreeGroup.lift ![u, v] LinkGroup.doubleTwistWWord =
        ExoticS4.Characters.DoubleTwist.w u v := by
      simp only [LinkGroup.doubleTwistWWord, ExoticS4.Characters.DoubleTwist.w, map_mul, map_inv,
        FreeGroup.lift_apply_of, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, pow_two]
      group
    simp only [LinkGroup.doubleTwistRelator, map_mul, map_inv, map_zpow,
      FreeGroup.lift_apply_of, hw, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    exact mul_inv_eq_one.mpr hrel

/-- Cross-pillar geometric-to-algebraic bridge (`ProductBarTorus` + `ProductBarThetaBridge` ↔
`SatelliteGroup` + `SatelliteCompanion` + `SatelliteLink`): the canonical homomorphism from the
path-order fundamental group of the punctured torus into `SatelliteBarGroup p`, mapping the
two coordinate cutting circles to the two self-circle generators of `π₁ H(K(p))`. -/
def puncturedTorusToSatelliteBar (p : ℕ) :
    PathGroup puncturedTorus torusBase →* SatelliteBarGroup p :=
  ((QuotientGroup.mk' _).comp Monoid.Coprod.inl).comp torusGroupEquiv.toMonoidHom

/-- `puncturedTorusToSatelliteBar p` sends the horizontal and vertical coordinate loops of
`puncturedTorus` to the two self-circle generators of `SatelliteBarGroup p`. -/
theorem puncturedTorusToSatelliteBar_generators (p : ℕ) :
    puncturedTorusToSatelliteBar p (pathClass horizontalLoop) =
      QuotientGroup.mk (Monoid.Coprod.inl (FreeGroup.of (0 : Fin 2))) ∧
    puncturedTorusToSatelliteBar p (pathClass verticalLoop) =
      QuotientGroup.mk (Monoid.Coprod.inl (FreeGroup.of (1 : Fin 2))) := by
  refine ⟨?_, ?_⟩
  · simp [puncturedTorusToSatelliteBar, torusGroupEquiv_horizontal]
  · simp [puncturedTorusToSatelliteBar, torusGroupEquiv_vertical]

/-- `puncturedTorusToSatelliteBar p` sends the concatenated boundary loop
`horizontalLoop.trans verticalLoop` to the satellite knot meridian `satLink p m_D` inside
`SatelliteBarGroup p`. -/
theorem puncturedTorusToSatelliteBar_meridian (p : ℕ) :
    puncturedTorusToSatelliteBar p (pathClass (horizontalLoop.trans verticalLoop)) =
      QuotientGroup.mk (Monoid.Coprod.inr (satLink p LinkGroup.mD)) := by
  rw [pathClass_trans, map_mul, (puncturedTorusToSatelliteBar_generators p).1,
    (puncturedTorusToSatelliteBar_generators p).2]
  have hrel : (QuotientGroup.mk' (Subgroup.normalClosure
      {Pi1.knotBarRel (SatelliteKnotGroup p) (satLink p LinkGroup.mD)}))
      (Monoid.Coprod.inl (FreeGroup.of (0 : Fin 2) * FreeGroup.of (1 : Fin 2)) *
        (Monoid.Coprod.inr (satLink p LinkGroup.mD))⁻¹) = 1 :=
    (QuotientGroup.eq_one_iff _).2 (Subgroup.subset_normalClosure rfl)
  rw [map_mul, map_inv, mul_inv_eq_one] at hrel
  simpa only [QuotientGroup.mk'_apply, map_mul] using hrel

/-- Cross-pillar null-homotopy bridge: `puncturedTorusToSatelliteBar p` kills the projected
theta-bridge loop `thetaBridgeTorusPath` for every `p : ℕ`. -/
theorem puncturedTorusToSatelliteBar_thetaBridge (p : ℕ) :
    puncturedTorusToSatelliteBar p (pathClass thetaBridgeTorusPath) = 1 := by
  rw [pathClass_thetaBridgeTorusPath_eq_one, map_one]

/-- Cross-pillar normal-generation bridge: for every odd `p`, the images of the two coordinate
loops `horizontalLoop` and `verticalLoop` under `puncturedTorusToSatelliteBar p` normally generate
the entire satellite knot-bar group `SatelliteBarGroup p`. -/
theorem puncturedTorusToSatelliteBar_normallyGenerates {p : ℕ} (hp : Odd p) :
    Subgroup.normalClosure
      {puncturedTorusToSatelliteBar p (pathClass horizontalLoop),
       puncturedTorusToSatelliteBar p (pathClass verticalLoop)} = ⊤ := by
  rw [(puncturedTorusToSatelliteBar_generators p).1,
    (puncturedTorusToSatelliteBar_generators p).2]
  exact satelliteBar_normallyGenerated hp

/-- Packaged Pillar 5 uniting `SatelliteGroup`, `SatelliteFilling`, `SatelliteCompanion`,
`SatelliteLink`, and the `ProductBarThetaBridge` bar-group homomorphism for an odd companion
parameter `p`. -/
structure SatelliteCompanionLinkPillar (p : ℕ) : Prop where
  /-- The companion torus-knot parameter `p` is odd. -/
  odd_p : Odd p
  /-- Unconditional meridian normal generation of `SatelliteKnotGroup p`. -/
  knot_normallyGenerated : Subgroup.normalClosure {satLink p LinkGroup.mD} = ⊤
  /-- Unconditional self-circle normal generation of `SatelliteBarGroup p`. -/
  bar_normallyGenerated :
    Subgroup.normalClosure
      {puncturedTorusToSatelliteBar p (pathClass horizontalLoop),
       puncturedTorusToSatelliteBar p (pathClass verticalLoop)} = ⊤
  /-- The projected theta bridge vanishes in `SatelliteBarGroup p`. -/
  thetaBridge_trivial :
    puncturedTorusToSatelliteBar p (pathClass thetaBridgeTorusPath) = 1
  /-- The parity sign character does not extend to `SatelliteKnotGroup p`. -/
  no_parity_extension :
    ¬ ∃ χ : SatelliteKnotGroup p →* ℤˣ, χ.comp (satLink p) = LinkGroup.paritySign

/-- Canonical constructor certifying Pillar 5 for every odd `p`. -/
theorem mkSatelliteCompanionLinkPillar {p : ℕ} (hp : Odd p) :
    SatelliteCompanionLinkPillar p :=
  ⟨hp, satelliteKnot_normallyGenerated hp,
    puncturedTorusToSatelliteBar_normallyGenerates hp,
    puncturedTorusToSatelliteBar_thetaBridge p,
    no_paritySign_extension_to_satellite hp⟩

end ConcreteSatelliteKnotAndBar

end SatelliteCompanionAndLink

/-! ### Section 6: Master Grand-Unification Package & Cross-Pillar Theorems -/

section MasterGrandUnification

/-- Master grand-unification package simultaneously assembling all five pillars across all 15
imported handle-arc, first-jet telescope, marked-disk, trace-chart, product-bar disk/theta, and
satellite companion/filling/link leaves. -/
structure MatchedHandleArcsSatelliteDiskPackage
    {k : Type} [Field k] {ι : Type}
    {C D C' D' : DGCat k}
    (f : C.DGFunctor D) (g : C'.DGFunctor D')
    (src : ι → FirstJet C) (tgt : ι → FirstJet D)
    (one : C.Obj)
    (a : ActiveData k) (tests : Set (MvPolynomial Coordinate k))
    (p : ℕ) where
  /-- Pillar 1: First-jet localization square and shifted placed-jet telescopes. -/
  firstJetPillar : FirstJetTelescopePillar C D C' D' f g src tgt
  /-- Pillar 2: Marked-disk defect realization, projection comparison, and trivial-unit cofiber. -/
  markedDiskPillar : MarkedDiskRealizationPillar C one
  /-- Pillar 3: Matched handle arcs, exterior Jacobian inversion, and all-orders domain tower. -/
  matchedArcPillar : MatchedArcDomainPillar a tests
  /-- Pillar 4: Rounded product-bar disk cut, meridian charts, boundaries, and theta bridge. -/
  productBarPillar : ProductBarDiskThetaPillar
  /-- Pillar 5: Satellite gluing group, torus-knot companion, filling, and crossing-circle link. -/
  satellitePillar : SatelliteCompanionLinkPillar p

/-- Canonical constructor assembling `MatchedHandleArcsSatelliteDiskPackage` from a first-jet
square, a marked-disk pillar, an order-zero domain matched-arc ring with exterior Jacobian test,
and an odd companion parameter `p`. -/
def mkMatchedHandleArcsSatelliteDiskPackage
    {k : Type} [Field k] {ι : Type}
    {C D C' D' : DGCat k}
    {f : C.DGFunctor D} {g : C'.DGFunctor D'}
    {src : ι → FirstJet C} {tgt : ι → FirstJet D}
    {one : C.Obj}
    (sq : FirstJetSquare f g src tgt)
    (md : MarkedDiskRealizationPillar C one)
    {a : ActiveData k} {tests : Set (MvPolynomial Coordinate k)}
    [IsDomain (OrderZeroRing a tests)]
    (htest : exteriorMinorTest a ∈ ordinary tests)
    {p : ℕ} (hp : Odd p) :
    MatchedHandleArcsSatelliteDiskPackage f g src tgt one a tests p where
  firstJetPillar := mkFirstJetTelescopePillar sq
  markedDiskPillar := md
  matchedArcPillar := ⟨inferInstance, htest⟩
  productBarPillar := mkProductBarDiskThetaPillar
  satellitePillar := mkSatelliteCompanionLinkPillar hp

/-- **Master Theorem 1 (Matched Handle Arcs, Trace Charts & All-Orders Domain Transfer)**:
Unifies `TraceCharts`, `MatchedArcs`, `MatchedJacobian`, and `MatchedArcEquiv`: given an integral
domain order-zero ring `OrderZeroRing a tests` with `exteriorMinorTest a ∈ ordinary tests`,
establishes simultaneously the full domain tower (`OrderRing`, `Ring false`, `Ring true`,
`Localization.Away`), injectivity of `orderZeroToArc` and `toFinal`, invertibility of `pivotJac`
and the bar-45 `TraceCharts` discriminant in `AmbientZero`, equality of `matchToHandlesAndCable`
and `matchToPolygons`, arc-weight-4 homogeneity of `firstJetProduct`, and nonconstancy of all
order-0 polygon, slot, and cable readings on the final ring. -/
theorem master_matched_arc_trace_chart_domain_theorem
    {k : Type} [CommRing k] (a : ActiveData k) (tests : Set (MvPolynomial Coordinate k))
    (M : MatchedArcDomainPillar a tests) :
    (∀ n : ℕ, IsDomain (OrderRing a tests n)) ∧
    IsDomain (Ring a tests false) ∧
    IsDomain (Ring a tests true) ∧
    IsDomain (Localization.Away (firstJetProduct a tests)) ∧
    Function.Injective (orderZeroToArc a tests) ∧
    Function.Injective (toFinal a tests) ∧
    IsUnit (pivotJac a tests) ∧
    IsUnit (ambientZeroMap tests
      (((handle .a45 : MvPolynomial Coordinate k) ^ 2 * handle .b45 ^ 2) ^ 2 -
        4 * ((handle .a45 ^ 2 * handle .b45 ^ 2) *
          (handle .a45 ^ 2 + handle .b45 ^ 2 - 2 - commutator45)))) ∧
    matchToHandlesAndCable a tests true = matchToPolygons a tests true ∧
    firstJetProduct a tests ∈ (presentation a tests false).homogeneousPart 4 ∧
    (∀ (c : k) (j : Fin 4), polygonCoeff a tests true j 0 ≠ algebraMap k _ c) := by
  have _ := M.orderZeroDomain
  obtain ⟨hord, hfalse, htrue, hloc, hinj0, hinjF, hjac, _⟩ := M.domain_tower
  have hdisc := bar45_punctured_torus_discriminant_isUnit a (ambientZeroMap tests).toRingHom
    (ambientZeroMap_ordinary_unit tests ⟨exteriorMinorTest a, M.exteriorTestMem⟩)
  exact ⟨hord, hfalse, htrue, hloc, hinj0, hinjF, hjac, hdisc,
    matchToHandlesAndCable_eq a tests true,
    firstJetProduct_mem_weight_four a tests,
    fun c j => (final_orderZero_coeffs_ne_scalar a tests M.exteriorTestMem c).1 j⟩

/-- **Master Theorem 2 (First-Jet Localization, Shifted Telescopes & Marked Disk)**:
Unifies `BoundaryLocalization`, `JetTelescope`, and `MarkedDisk`: simultaneously delivers the
bidirectional cohomological torsion-kernel characterization on both source and target of a
`FirstJetSquare`, the identification of `placedNext` with `FirstJet.mul`, the filtered-colimit
cohomology bijection on every placed left-module telescope, and exactness of the marked-disk
trivial-unit Hom triangle. -/
theorem master_first_jet_telescope_marked_disk_theorem
    {k : Type} [Field k] {ι : Type} {C D C' D' : DGCat k}
    {f : C.DGFunctor D} {g : C'.DGFunctor D'}
    {src : ι → FirstJet C} {tgt : ι → FirstJet D} {one : C.Obj}
    (FJ : FirstJetTelescopePillar C D C' D' f g src tgt)
    (MD : MarkedDiskRealizationPillar C one) :
    (∀ (a b : C.Obj) (x : (C.Hom a b).V), (C.Hom a b).d x = 0 →
      ((∃ z, (FJ.square.source.map a b).f x =
          (C'.Hom (FJ.square.source.obj a) (FJ.square.source.obj b)).d z) ↔
        ∃ s : List ι, ∃ w, jetProduct src a b s x = (C.Hom a b).d w)) ∧
    (∀ (i : ι) (b : C.Obj) (a : C'.Obj) (r : ℕ),
      ((src i).placedNext FJ.square.source b a r).f =
        (FJ.square.sourceJets i).mul a (FJ.square.source.obj b)) ∧
    (∀ (i : ι) (L : C'.LeftModule) (b : C.Obj),
      Function.Bijective ((src i).placedLeftStages FJ.square.source L b).cohomologyMap) ∧
    (∀ (X : MD.realization.coordinates.Compact)
      (φ : MD.realization.L.obj X ⟶
        MD.realization.L.obj ⟨MD.realization.coordinates.unit, MD.realization.unit_compact⟩),
      MD.projection.compare.hom.app
          (Opposite.op X, ⟨MD.realization.coordinates.unit, MD.realization.unit_compact⟩) φ ≫
          (MD.projection.tensorUnitIso.hom ≫ MD.cofiberMap) = 0 ↔
        ∃ a : X ⟶ ⟨MD.realization.coordinates.unit, MD.realization.unit_compact⟩,
          MD.realization.L.map a = φ) :=
  ⟨fun a b _ hx => firstJetLocalization_boundary_iff_torsion FJ.square.sourceLocalization a b hx,
    fun i b a r => placedNext_eq_mul_of_preserved (FJ.square.sourceLocalization.preserves i) b a r,
    FJ.colimit_bijective,
    fun _ φ => MD.exact_at_unit φ⟩

/-- **Master Theorem 3 (Product-Bar Disk Cuts, Theta Bridge & Satellite Topology)**:
Unifies all 8 manifold leaves (`ProductBarDiskCut`, `ProductBarDiskCharts`,
`ProductBarDiskBoundaries`, `ProductBarThetaBridge`, `SatelliteGroup`, `SatelliteFilling`,
`SatelliteCompanion`, `SatelliteLink`): simultaneously delivers the contractible 3-ball
decomposition of `roundedCore`, disjointness and nonseparating boundaries of both meridian disks,
the exact self-cuff intersection and null-homotopy of `thetaBridge`, unconditional normal
generation of `SatelliteKnotGroup p` and `SatelliteBarGroup p` for odd `p`, the punctured-torus
bridge sending `horizontalLoop.trans verticalLoop` to the satellite meridian and killing
`thetaBridgeTorusPath`, non-extension of `paritySign`, the `p = 1` unknot isomorphism
`SatelliteKnotGroup 1 ≃* Multiplicative ℤ`, and the `n = 0` double-twist unknot isomorphism
`DoubleTwistGroup 0 ≃* Multiplicative ℤ`. -/
theorem master_product_bar_satellite_topology_theorem {p : ℕ} (hp : Odd p) :
    excisedRoundedCore = diskCut ∧
    roundedCore = diskCut ∪ (horizontalOpenBlock ∪ verticalOpenBlock) ∧
    ContractibleSpace diskCut ∧
    Disjoint horizontalMeridianBoundary verticalMeridianBoundary ∧
    IsPathConnected {q : RoundedBoundary | q.val.val ∉ horizontalMeridianBoundary} ∧
    IsPathConnected {q : RoundedBoundary | q.val.val ∉ verticalMeridianBoundary} ∧
    IsEmbedding thetaBridge ∧
    pathClass thetaBridgeTorusPath = 1 ∧
    Subgroup.normalClosure {satLink p LinkGroup.mD} = ⊤ ∧
    Subgroup.normalClosure
      {puncturedTorusToSatelliteBar p (pathClass horizontalLoop),
       puncturedTorusToSatelliteBar p (pathClass verticalLoop)} = ⊤ ∧
    puncturedTorusToSatelliteBar p (pathClass (horizontalLoop.trans verticalLoop)) =
      QuotientGroup.mk (Monoid.Coprod.inr (satLink p LinkGroup.mD)) ∧
    puncturedTorusToSatelliteBar p (pathClass thetaBridgeTorusPath) = 1 ∧
    (¬ ∃ χ : SatelliteKnotGroup p →* ℤˣ, χ.comp (satLink p) = LinkGroup.paritySign) ∧
    Nonempty (SatelliteKnotGroup 1 ≃* Multiplicative ℤ) ∧
    Nonempty (LinkGroup.DoubleTwistGroup 0 ≃* Multiplicative ℤ) :=
  ⟨coordinateDiskCharts_cut,
    roundedCore_eq_diskCut_union_openDiskBlocks,
    diskCut_contractible,
    meridianBoundaries_disjoint,
    horizontalDisk_boundary_nonseparating,
    verticalDisk_boundary_nonseparating,
    thetaBridge_isEmbedding,
    pathClass_thetaBridgeTorusPath_eq_one,
    satelliteKnot_normallyGenerated hp,
    puncturedTorusToSatelliteBar_normallyGenerates hp,
    puncturedTorusToSatelliteBar_meridian p,
    puncturedTorusToSatelliteBar_thetaBridge p,
    no_paritySign_extension_to_satellite hp,
    ⟨satelliteKnotOneEquivInt⟩,
    ⟨doubleTwistZeroEquivInt⟩⟩

/-- **Grand-Unification Theorem (All 15 Leaves)**:
From any `MatchedHandleArcsSatelliteDiskPackage`, extracts the unified mathematical conclusion
simultaneously joining all 15 handle-arc, first-jet, marked-disk, trace-chart, product-bar disk,
theta-bridge, and satellite companion/filling/link leaves. -/
theorem master_matched_handle_arcs_satellite_disk_unification
    {k : Type} [Field k] {ι : Type}
    {C D C' D' : DGCat k}
    {f : C.DGFunctor D} {g : C'.DGFunctor D'}
    {src : ι → FirstJet C} {tgt : ι → FirstJet D}
    {one : C.Obj}
    {a : ActiveData k} {tests : Set (MvPolynomial Coordinate k)}
    {p : ℕ}
    (pkg : MatchedHandleArcsSatelliteDiskPackage f g src tgt one a tests p) :
    (∀ (i : ι) (L : C'.LeftModule) (b : C.Obj),
      Function.Bijective
        ((src i).placedLeftStages pkg.firstJetPillar.square.source L b).cohomologyMap) ∧
    (∀ (X : pkg.markedDiskPillar.realization.coordinates.Compact)
      (φ : pkg.markedDiskPillar.realization.L.obj X ⟶
        pkg.markedDiskPillar.realization.L.obj
          ⟨pkg.markedDiskPillar.realization.coordinates.unit,
            pkg.markedDiskPillar.realization.unit_compact⟩),
      pkg.markedDiskPillar.projection.compare.hom.app
          (Opposite.op X, ⟨pkg.markedDiskPillar.realization.coordinates.unit,
            pkg.markedDiskPillar.realization.unit_compact⟩) φ ≫
          (pkg.markedDiskPillar.projection.tensorUnitIso.hom ≫
            pkg.markedDiskPillar.cofiberMap) = 0 ↔
        ∃ u : X ⟶ ⟨pkg.markedDiskPillar.realization.coordinates.unit,
            pkg.markedDiskPillar.realization.unit_compact⟩,
          pkg.markedDiskPillar.realization.L.map u = φ) ∧
    IsDomain (Ring a tests false) ∧
    IsDomain (Ring a tests true) ∧
    Function.Injective (toFinal a tests) ∧
    IsUnit (pivotJac a tests) ∧
    excisedRoundedCore = diskCut ∧
    ContractibleSpace diskCut ∧
    pathClass thetaBridgeTorusPath = 1 ∧
    Subgroup.normalClosure {satLink p LinkGroup.mD} = ⊤ ∧
    Subgroup.normalClosure
      {puncturedTorusToSatelliteBar p (pathClass horizontalLoop),
       puncturedTorusToSatelliteBar p (pathClass verticalLoop)} = ⊤ ∧
    puncturedTorusToSatelliteBar p (pathClass thetaBridgeTorusPath) = 1 ∧
    Nonempty (SatelliteKnotGroup 1 ≃* Multiplicative ℤ) := by
  obtain ⟨_, hfalse, htrue, _, _, hinjF, hjac, _, _, _, _⟩ :=
    master_matched_arc_trace_chart_domain_theorem a tests pkg.matchedArcPillar
  obtain ⟨_, _, hcolim, hexact⟩ :=
    master_first_jet_telescope_marked_disk_theorem pkg.firstJetPillar pkg.markedDiskPillar
  obtain ⟨hcut, _, hcontr, _, _, _, _, hloop, hknot, hbar, _, hbr, _, hunk, _⟩ :=
    master_product_bar_satellite_topology_theorem pkg.satellitePillar.odd_p
  exact ⟨hcolim, hexact, hfalse, htrue, hinjF, hjac, hcut, hcontr, hloop, hknot, hbar, hbr, hunk⟩

end MasterGrandUnification

end ExoticS4.Handles.MatchedHandleArcsSatelliteDiskAssembly
