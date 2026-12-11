/-
Unified local Hom certificate, Gaussian cancellation, integral foam/circle Hom,
bent turnback/Morse endpoint, and Carter–Saito MM14 planar cut assembly
(Bar-Natan §8.3, Lemmas 8.6–8.7, l.1930–1938; Paper F l.1201–1247, 1272–1283;
ETW §4.3).
-/
module

public import ExoticS4.Lib.Gl2.Tangle.Movie.Certificate
public import ExoticS4.Lib.Gl2.Tangle.Movie.SingleHom
public import ExoticS4.Lib.Gl2.Tangle.Movie.Reduction
public import ExoticS4.Lib.Gl2.Tangle.Movie.ZeroHom
public import ExoticS4.Lib.Gl2.Tangle.Movie.Cancellation
public import ExoticS4.Lib.Gl2.Tangle.Movie.Coefficient
public import ExoticS4.Lib.Gl2.Tangle.Movie.IntegralHom
public import ExoticS4.Lib.Gl2.Tangle.Movie.CircleHom
public import ExoticS4.Lib.Gl2.Tangle.Movie.Bent
public import ExoticS4.Lib.Gl2.Tangle.Movie.BentCoefficient
public import ExoticS4.Lib.Gl2.Tangle.Movie.BentMorse
public import ExoticS4.Lib.Gl2.Tangle.Movie.MM14
public import ExoticS4.Lib.Gl2.Tangle.Movie.MM14Cylinder
public import ExoticS4.Lib.Gl2.Tangle.Movie.MM14Endpoint
public import ExoticS4.Lib.Gl2.Tangle.Movie.MM14Differential

/-!
# Unified Local Hom, Bent Turnback & Carter–Saito MM14 Assembly

Pure-library flagship assembly unifying all fifteen local-Hom, integral/circle
Hom, bent turnback/Morse, and Carter–Saito MM14 modules of the shaded `gl(2)`
tangle/movie layer into one deeply integrated interface:

1. **Section 1 — Local Hom Certificate Engine, Single-Term Models, Gaussian
   Cancellation & Rank-Zero Vanishing (`LocalHomCertificatePackage`)**:
   Bridges `Certificate`, `SingleHom`, `Reduction`, `ZeroHom`, and
   `Cancellation`: develops the full algebraic calculus of `Cx.smulMap` and
   `Cx.zeroMap`, identity/composition/transport laws for `Cx.LocalHomReduction`
   and `Cx.SimpleLocalHom` (including unit rescaling and `HEquiv` pullback),
   single-term homotopy rigidity and unique scalar extraction, `ReductionToSingle`
   program length/functoriality/comparison calculus, rank-zero vanishing when
   surviving homological degrees differ, exact crossingless round-trip
   identities in arbitrary degree, and exterior-context lifting.
2. **Section 2 — Homotopy-Invariant Matrix Coefficients, Integral Foam Hom
   Bounds & Cup/Cap Circle Hom Coordinates (`IntegralCircleHomPackage`)**:
   Bridges `Coefficient`, `IntegralHom`, and `CircleHom`: establishes full
   linear/homotopy calculus for `FoamCat.movieCoefficient` (including exact
   pigment-independent R1/R2 cancellation tables), multiplicativity and matrix-entry
   characterization of `FoamCat.identityHomEquiv` and `FoamCat.localHomEquivOfIso`,
   integral rank-one `SimpleLocalHom` and `CrossinglessCertificateTarget`
   inhabitants on matching models, `curlStrand`, and `swapArcs` (both over any
   faithful `k → R` and over `ℤ` in characteristic zero), negative-degree
   vanishing, and cup/cap `SimpleLocalHom` certificates and basis uniqueness via
   `circleCupToEnd`, `circleCapToEnd`, `matchingCircleCupHomEquiv`, and
   `matchingCircleCapHomEquiv`.
3. **Section 3 — Two-Sided Bent R2 Turnbacks, Pigment-Complete Matrix Tests &
   Bent Morse/Curl Endpoints (`BentTurnbackMorsePackage`)**:
   Bridges `Bent`, `BentCoefficient`, and `BentMorse` with Sections 1–2:
   develops four-arc turnback admissibility and `strandIso`/`toCommonStrand`
   calculus, proves multiplicativity of `strandCoefficient` and
   `reducedCoefficient`, establishes the cross-leaf pigment-equality theorem
   (`curlStrand` integral spanning forces both pigment entries to agree, reducing
   the bent bigon homotopy criterion to a single pigment entry and identifying it
   with `curlStrandSimple`), and develops the full closed-curl (`dividedCircle`,
   `bareCircle`, `barePair`, cup/cap dictionary, `+1` round-trip coefficients)
   and turned-saddle (`saddleSource`, `saddleTarget`, `commonSaddle`,
   `closedSaddle`) interface.
4. **Section 4 — Carter–Saito MM14 Circle-Bearing Placements, Planar Cut
   Cylinders & Signed Saddle Differentials (`MM14PlanarCylinderPackage`)**:
   Bridges `MM14`, `MM14Cylinder`, `MM14Endpoint`, and `MM14Differential` with
   Sections 1–3: establishes the circle-bearing survivor bridge
   `MM14.survivor b = BentMorse.saddleSource false b`, proves exact vanishing of
   the `down`-then-`up` composite via `matching_negative_zero` and
   `circleCup_cap`, proves integral coordinate-one homotopy comparisons and
   context extensions for `MM14.down` and `MM14.up`, develops permutation order
   and edge-colour invariants for `exchangeArcs` and `termCylinder`, establishes
   `cutSmoothing`/`cutDegree`/`cutDifferential`/`planarCutIso` calculus, and
   proves the complete compression characterization
   `Homotopic φ (endpointComparison parallel).hom ↔ compressEndpoint parallel φ = 𝟙 _`.
5. **Section 5 — Cross-Leaf Polymorphic Unification & Context-Universal
   Transport (`TwoSidedModel`)**:
   Unifies bent turnback (`Bent.bigon`) and circle-bearing (`MM14.bigon`)
   two-sided placements under one polymorphic interface, connects every
   coefficient functional across all 15 leaves in a single dictionary, and lifts
   every local homotopy comparison through arbitrary nested `DiagramContext`s.
6. **Section 6 — Master Bundled Assembly & Flagship Cross-Leaf Theorems
   (`LocalHomBentMM14System`, `LocalHomBentMM14IntegralSystem`)**:
   Bundles all four packages over any faithful `k → R` and specializes to
   `k = ℤ` under `[CharZero R]`, culminating in flagship master theorems uniting
   all fifteen leaf modules.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace ExoticS4.Lib.Gl2.Tangle.Movie.LocalHomBentMM14Assembly

open CategoryTheory Equiv
open ExoticS4.Gl2
open ExoticS4.Gl2.Tangle
open ExoticS4.Gl2.Tangle.MovieTool
open scoped Web

/-! ### Section 1: Local Hom Certificate Engine, Single-Term Models,
Gaussian Cancellation & Rank-Zero Vanishing -/

section LocalHomCertificate

/-! #### 1.1 Algebraic calculus of `Cx.smulMap`, `Cx.zeroMap`, and `Cx.singleMap` -/

section CxAlgebra

variable {A : Type*} [Category A] [Preadditive A]

/-- The underlying matrix of `Cx.zeroMap` is literally `0`. -/
theorem zeroMap_f_eq (K L : Cx A) : (Cx.zeroMap K L).f = 0 := rfl

/-- Every matrix entry of `Cx.zeroMap` vanishes. -/
theorem zeroMap_f_apply (K L : Cx A) (i : K.X.ι) (j : L.X.ι) :
    (Cx.zeroMap K L).f i j = 0 := rfl

/-- Precomposing with `Cx.zeroMap` yields `Cx.zeroMap`. -/
theorem zeroMap_comp (K L N : Cx A) (ψ : L ⟶ N) :
    Cx.zeroMap K L ≫ ψ = Cx.zeroMap K N :=
  Cx.hom_ext (Limits.zero_comp (C := Mat_ A))

/-- Postcomposing with `Cx.zeroMap` yields `Cx.zeroMap`. -/
theorem comp_zeroMap (K L N : Cx A) (φ : K ⟶ L) :
    φ ≫ Cx.zeroMap L N = Cx.zeroMap K N :=
  Cx.hom_ext (Limits.comp_zero (C := Mat_ A))

/-- `Cx.singleMap 0 n` is equal on the nose to `Cx.zeroMap`. -/
theorem singleMap_zero (X Y : A) (n : ℤ) :
    Cx.singleMap (0 : X ⟶ Y) n = Cx.zeroMap (Cx.single X n) (Cx.single Y n) :=
  Cx.single_entry_ext rfl

/-- `Cx.singleMap (𝟙 X) n` is equal on the nose to `𝟙 (Cx.single X n)`. -/
theorem singleMap_id (X : A) (n : ℤ) :
    Cx.singleMap (𝟙 X) n = 𝟙 (Cx.single X n) :=
  Cx.single_entry_ext (by simp [Cx.singleMap, Cx.single, Mat_.id_apply_self])

/-- `Cx.singleMap` respects composition on the nose. -/
theorem singleMap_comp {X Y Z : A} (f : X ⟶ Y) (g : Y ⟶ Z) (n : ℤ) :
    Cx.singleMap (f ≫ g) n = Cx.singleMap f n ≫ Cx.singleMap g n := by
  apply Cx.single_entry_ext
  change f ≫ g = ∑ _ : Unit, f ≫ g
  simp

/-- Every chain map between single-term complexes in the same degree is `Cx.singleMap` of its
unique entry. -/
theorem single_eq_singleMap {X Y : A} {n : ℤ} (φ : Cx.single X n ⟶ Cx.single Y n) :
    φ = Cx.singleMap (φ.f () ()) n :=
  Cx.single_entry_ext rfl

/-- Two chain maps between single-term complexes are homotopic iff they are equal. -/
theorem single_homotopic_iff_eq {X Y : A} {n m : ℤ}
    {φ ψ : Cx.single X n ⟶ Cx.single Y m} :
    Cx.Homotopic φ ψ ↔ φ = ψ :=
  ⟨Cx.single_homotopic_eq, Cx.Homotopic.of_eq⟩

/-- Two chain maps between single-term complexes are homotopic iff their sole entries agree. -/
theorem single_homotopic_iff_entry_eq {X Y : A} {n m : ℤ}
    {φ ψ : Cx.single X n ⟶ Cx.single Y m} :
    Cx.Homotopic φ ψ ↔ φ.f () () = ψ.f () () :=
  single_homotopic_iff_eq.trans
    ⟨fun h => congrArg (fun χ => χ.f () ()) h, Cx.single_entry_ext⟩

/-- A single-term chain map is nullhomotopic iff its unique entry is zero. -/
theorem single_nullhomotopic_iff_entry_zero {X Y : A} {n m : ℤ}
    (φ : Cx.single X n ⟶ Cx.single Y m) :
    Cx.Homotopic φ (Cx.zeroMap _ _) ↔ φ.f () () = 0 :=
  single_homotopic_iff_entry_eq

/-- Applying an additive functor to `Cx.zeroMap` yields `Cx.zeroMap`. -/
theorem map_zeroMap {B : Type*} [Category B] [Preadditive B]
    (F : A ⥤ B) [F.Additive] (K L : Cx A) :
    (Cx.map F).map (Cx.zeroMap K L) =
      Cx.zeroMap ((Cx.map F).obj K) ((Cx.map F).obj L) := by
  apply Cx.hom_ext
  exact Cx.mapMat_map_zero F K.X L.X

/-- When `n ≠ m`, the Hom type `Cx.single X n ⟶ Cx.single Y m` is a subsingleton. -/
theorem single_hom_subsingleton_of_ne {X Y : A} {n m : ℤ} (hne : n ≠ m) :
    Subsingleton (Cx.single X n ⟶ Cx.single Y m) :=
  ⟨fun φ ψ => (Cx.single_map_zero_of_ne hne φ).trans (Cx.single_map_zero_of_ne hne ψ).symm⟩

/-- `Cx.HEquiv` round-trip cancellation in arbitrary homological degree `n`. -/
theorem reduced_roundTrip_deg {K : Cx A} {X : A} {n : ℤ}
    (e : Cx.HEquiv K (Cx.single X n)) :
    Cx.Homotopic (e.inv ≫ (e.hom ≫ e.inv) ≫ e.hom) (𝟙 (Cx.single X n)) := by
  simpa only [Category.assoc] using
    (e.inv_hom.comp_left (e.inv ≫ e.hom)).trans
      ((Cx.Homotopic.of_eq (Category.id_comp (e.inv ≫ e.hom))).trans e.inv_hom)

/-- After cancelling to a single term in degree `n`, the round trip equals the identity on the
nose. -/
theorem reduced_roundTrip_eq_id {K : Cx A} {X : A} {n : ℤ}
    (e : Cx.HEquiv K (Cx.single X n)) :
    e.inv ≫ (e.hom ≫ e.inv) ≫ e.hom = 𝟙 (Cx.single X n) :=
  Cx.single_homotopic_eq (reduced_roundTrip_deg e)

/-- After cancelling to a single term in degree `n`, the conjugated identity equals the identity
on the nose. -/
theorem reduced_id_eq_id {K : Cx A} {X : A} {n : ℤ}
    (e : Cx.HEquiv K (Cx.single X n)) :
    e.inv ≫ 𝟙 K ≫ e.hom = 𝟙 (Cx.single X n) := by
  simpa only [Category.id_comp] using Cx.single_homotopic_eq e.inv_hom

section LinearCx

variable {k : Type*} [CommRing k] [Linear k A]

/-- Entrywise evaluation of `Cx.smulMap`. -/
theorem smulMap_f_apply (c : k) {K L : Cx A} (φ : K ⟶ L) (i : K.X.ι) (j : L.X.ι) :
    (Cx.smulMap c φ).f i j = c • φ.f i j := rfl

/-- Scaling any chain map by `0` yields `Cx.zeroMap`. -/
theorem smulMap_zero {K L : Cx A} (φ : K ⟶ L) :
    Cx.smulMap (0 : k) φ = Cx.zeroMap K L := by
  apply Cx.hom_ext
  apply Mat_.hom_ext
  intro i j
  exact zero_smul k (φ.f i j)

/-- Scaling any chain map by `1` returns the chain map unchanged. -/
theorem smulMap_one {K L : Cx A} (φ : K ⟶ L) :
    Cx.smulMap (1 : k) φ = φ := by
  apply Cx.hom_ext
  apply Mat_.hom_ext
  intro i j
  exact one_smul k (φ.f i j)

/-- `Cx.smulMap` is associative with respect to multiplication in `k`. -/
theorem smulMap_mul (a b : k) {K L : Cx A} (φ : K ⟶ L) :
    Cx.smulMap (a * b) φ = Cx.smulMap a (Cx.smulMap b φ) := by
  apply Cx.hom_ext
  apply Mat_.hom_ext
  intro i j
  exact mul_smul a b (φ.f i j)

/-- Scaling `Cx.zeroMap` by any scalar still produces `Cx.zeroMap`. -/
theorem smulMap_zeroMap (c : k) (K L : Cx A) :
    Cx.smulMap c (Cx.zeroMap K L) = Cx.zeroMap K L := by
  apply Cx.hom_ext
  apply Mat_.hom_ext
  intro i j
  exact smul_zero c

/-- `Cx.smulMap` commutes with postcomposition. -/
theorem smulMap_comp_left (c : k) {K L N : Cx A} (φ : K ⟶ L) (ψ : L ⟶ N) :
    Cx.smulMap c φ ≫ ψ = Cx.smulMap c (φ ≫ ψ) := by
  apply Cx.hom_ext
  apply Mat_.hom_ext
  intro i j
  change (∑ t, (c • φ.f i t) ≫ ψ.f t j) = c • ∑ t, φ.f i t ≫ ψ.f t j
  simp only [Linear.smul_comp, Finset.smul_sum]

/-- `Cx.smulMap` commutes with precomposition. -/
theorem smulMap_comp_right (c : k) {K L N : Cx A} (φ : K ⟶ L) (ψ : L ⟶ N) :
    φ ≫ Cx.smulMap c ψ = Cx.smulMap c (φ ≫ ψ) := by
  apply Cx.hom_ext
  apply Mat_.hom_ext
  intro i j
  change (∑ t, φ.f i t ≫ (c • ψ.f t j)) = c • ∑ t, φ.f i t ≫ ψ.f t j
  simp only [Linear.comp_smul, Finset.smul_sum]

/-- `Cx.smulMap` preserves chain homotopy. -/
theorem smulMap_homotopic (c : k) {K L : Cx A} {φ ψ : K ⟶ L}
    (h : Cx.Homotopic φ ψ) :
    Cx.Homotopic (Cx.smulMap c φ) (Cx.smulMap c ψ) := by
  obtain ⟨H⟩ := h
  refine ⟨⟨fun i j => c • H.h i j, ?_, ?_⟩⟩
  · intro i j hne
    exact H.deg i j (fun hz => hne ((congrArg (c • ·) hz).trans (smul_zero c)))
  · apply Mat_.hom_ext
    intro i j
    have hij := congrFun (congrFun H.eq i) j
    have hsmul := congrArg (c • ·) hij
    simp only [Mat_.add_apply, Mat_.comp_apply, smul_add, Finset.smul_sum] at hsmul
    simpa only [Cx.smulMap, Mat_.add_apply, Mat_.comp_apply,
      Linear.comp_smul, Linear.smul_comp] using hsmul

/-- `Cx.smulMap` on a single-term map scales the base morphism. -/
theorem smulMap_singleMap (c : k) {X Y : A} (f : X ⟶ Y) (n : ℤ) :
    Cx.smulMap c (Cx.singleMap f n) = Cx.singleMap (c • f) n :=
  Cx.single_entry_ext rfl

end LinearCx
end CxAlgebra

/-! #### 1.2 `LocalHomReduction` and `SimpleLocalHom` functoriality and transport -/

section ReductionAndSimple

variable {A : Type*} [Category A] [Preadditive A]

/-- The identity local Hom reduction on any pair of complexes. -/
def localHomReductionRefl (K L : Cx A) : Cx.LocalHomReduction K L K L where
  bend := id
  unbend := id
  unbend_homotopic h := h
  unbend_bend φ := Cx.Homotopic.refl φ

/-- Composition of two local Hom reductions. -/
def localHomReductionTrans {K L B D B' D' : Cx A}
    (R₁ : Cx.LocalHomReduction K L B D) (R₂ : Cx.LocalHomReduction B D B' D') :
    Cx.LocalHomReduction K L B' D' where
  bend φ := R₂.bend (R₁.bend φ)
  unbend ψ := R₁.unbend (R₂.unbend ψ)
  unbend_homotopic h := R₁.unbend_homotopic (R₂.unbend_homotopic h)
  unbend_bend φ :=
    (R₁.unbend_homotopic (R₂.unbend_bend (R₁.bend φ))).trans (R₁.unbend_bend φ)

/-- Bending by explicit homotopy equivalences preserves chain homotopy. -/
theorem ofHEquivs_bend_homotopic {K L B D : Cx A}
    (eK : Cx.HEquiv K B) (eL : Cx.HEquiv L D) {φ ψ : K ⟶ L}
    (h : Cx.Homotopic φ ψ) :
    Cx.Homotopic ((Cx.LocalHomReduction.ofHEquivs eK eL).bend φ)
      ((Cx.LocalHomReduction.ofHEquivs eK eL).bend ψ) :=
  (h.comp_left eL.hom).comp_right eK.inv

/-- Bending by `HEquiv`s yields an exact `↔` homotopy criterion. -/
theorem ofHEquivs_homotopic_iff {K L B D : Cx A}
    (eK : Cx.HEquiv K B) (eL : Cx.HEquiv L D) {φ ψ : K ⟶ L} :
    Cx.Homotopic φ ψ ↔
      Cx.Homotopic ((Cx.LocalHomReduction.ofHEquivs eK eL).bend φ)
        ((Cx.LocalHomReduction.ofHEquivs eK eL).bend ψ) :=
  ⟨ofHEquivs_bend_homotopic eK eL, (Cx.LocalHomReduction.ofHEquivs eK eL).reflect⟩

/-- Bending by `HEquiv`s respects `Cx.zeroMap` on the nose. -/
theorem ofHEquivs_bend_zero {K L B D : Cx A}
    (eK : Cx.HEquiv K B) (eL : Cx.HEquiv L D) :
    (Cx.LocalHomReduction.ofHEquivs eK eL).bend (Cx.zeroMap K L) = Cx.zeroMap B D := by
  change eK.inv ≫ Cx.zeroMap K L ≫ eL.hom = Cx.zeroMap B D
  rw [zeroMap_comp, comp_zeroMap]

/-- Bending by `HEquiv`s maps `𝟙 K` homotopically to `𝟙 B`. -/
theorem ofHEquivs_bend_id {K B : Cx A} (eK : Cx.HEquiv K B) :
    Cx.Homotopic ((Cx.LocalHomReduction.ofHEquivs eK eK).bend (𝟙 K)) (𝟙 B) := by
  change Cx.Homotopic (eK.inv ≫ 𝟙 K ≫ eK.hom) (𝟙 B)
  simpa only [Category.id_comp] using eK.inv_hom

/-- Bending by `HEquiv`s is multiplicative up to homotopy. -/
theorem ofHEquivs_bend_comp {K L N B D E : Cx A}
    (eK : Cx.HEquiv K B) (eL : Cx.HEquiv L D) (eN : Cx.HEquiv N E)
    (φ : K ⟶ L) (ψ : L ⟶ N) :
    Cx.Homotopic
      ((Cx.LocalHomReduction.ofHEquivs eK eL).bend φ ≫
        (Cx.LocalHomReduction.ofHEquivs eL eN).bend ψ)
      ((Cx.LocalHomReduction.ofHEquivs eK eN).bend (φ ≫ ψ)) := by
  change Cx.Homotopic
    ((eK.inv ≫ φ ≫ eL.hom) ≫ (eL.inv ≫ ψ ≫ eN.hom))
    (eK.inv ≫ (φ ≫ ψ) ≫ eN.hom)
  have hmid : Cx.Homotopic ((eL.hom ≫ eL.inv) ≫ ψ) (𝟙 L ≫ ψ) :=
    eL.hom_inv.comp_left ψ
  rw [Category.id_comp] at hmid
  have hright := hmid.comp_right (eK.inv ≫ φ)
  have hleft := hright.comp_left eN.hom
  simpa only [Category.assoc] using hleft

/-- `ofHEquivs` commutes with `HEquiv.trans` on the nose on `bend` and `unbend`. -/
theorem ofHEquivs_trans_bend {K L B D B' D' : Cx A}
    (eK : Cx.HEquiv K B) (eL : Cx.HEquiv L D)
    (eB : Cx.HEquiv B B') (eD : Cx.HEquiv D D') (φ : K ⟶ L) :
    (Cx.LocalHomReduction.ofHEquivs (eK.trans eB) (eL.trans eD)).bend φ =
      (localHomReductionTrans (Cx.LocalHomReduction.ofHEquivs eK eL)
        (Cx.LocalHomReduction.ofHEquivs eB eD)).bend φ := by
  change (eB.inv ≫ eK.inv) ≫ φ ≫ (eL.hom ≫ eD.hom) =
    eB.inv ≫ (eK.inv ≫ φ ≫ eL.hom) ≫ eD.hom
  simp only [Category.assoc]

/-- Bending by `HEquiv`s commutes with `Cx.smulMap` on the nose. -/
theorem ofHEquivs_bend_smul {k : Type*} [CommRing k] [Linear k A]
    {K L B D : Cx A} (eK : Cx.HEquiv K B) (eL : Cx.HEquiv L D) (c : k) (φ : K ⟶ L) :
    (Cx.LocalHomReduction.ofHEquivs eK eL).bend (Cx.smulMap c φ) =
      Cx.smulMap c ((Cx.LocalHomReduction.ofHEquivs eK eL).bend φ) := by
  change eK.inv ≫ Cx.smulMap c φ ≫ eL.hom = Cx.smulMap c (eK.inv ≫ φ ≫ eL.hom)
  rw [smulMap_comp_left, smulMap_comp_right]

section SimpleLaws

variable {k : Type*} [CommRing k] [Linear k A]

/-- The tested coefficient of the generator of a `SimpleLocalHom` is `1`. -/
theorem simpleLocalHom_coefficient_generator {B D : Cx A}
    (S : Cx.SimpleLocalHom (k := k) B D) :
    S.coefficient S.generator = 1 := by
  have h := S.coefficient_smul 1
  rwa [smulMap_one] at h

/-- The tested coefficient of `Cx.zeroMap` in any `SimpleLocalHom` is `0`. -/
theorem simpleLocalHom_coefficient_zero {B D : Cx A}
    (S : Cx.SimpleLocalHom (k := k) B D) :
    S.coefficient (Cx.zeroMap B D) = 0 := by
  have h := S.coefficient_smul 0
  rwa [smulMap_zero] at h

/-- Two chain maps in a `SimpleLocalHom` are homotopic iff their coefficients coincide. -/
theorem simpleLocalHom_homotopic_iff {B D : Cx A}
    (S : Cx.SimpleLocalHom (k := k) B D) {φ ψ : B ⟶ D} :
    Cx.Homotopic φ ψ ↔ S.coefficient φ = S.coefficient ψ :=
  ⟨S.coefficient_homotopic, S.compare⟩

/-- A chain map is homotopic to `c • generator` iff its coefficient equals `c`. -/
theorem simpleLocalHom_homotopic_smul_iff {B D : Cx A}
    (S : Cx.SimpleLocalHom (k := k) B D) (φ : B ⟶ D) (c : k) :
    Cx.Homotopic φ (Cx.smulMap c S.generator) ↔ S.coefficient φ = c := by
  rw [simpleLocalHom_homotopic_iff S, S.coefficient_smul c]

/-- A chain map is homotopic to the generator iff its coefficient is `1`. -/
theorem simpleLocalHom_homotopic_generator_iff {B D : Cx A}
    (S : Cx.SimpleLocalHom (k := k) B D) (φ : B ⟶ D) :
    Cx.Homotopic φ S.generator ↔ S.coefficient φ = 1 := by
  rw [simpleLocalHom_homotopic_iff S, simpleLocalHom_coefficient_generator S]

/-- A chain map is nullhomotopic iff its coefficient is `0`. -/
theorem simpleLocalHom_nullhomotopic_iff {B D : Cx A}
    (S : Cx.SimpleLocalHom (k := k) B D) (φ : B ⟶ D) :
    Cx.Homotopic φ (Cx.zeroMap B D) ↔ S.coefficient φ = 0 := by
  rw [simpleLocalHom_homotopic_iff S, simpleLocalHom_coefficient_zero S]

/-- `S.coefficient` scales linearly under `Cx.smulMap`. -/
theorem simpleLocalHom_coefficient_smulMap {B D : Cx A}
    (S : Cx.SimpleLocalHom (k := k) B D) (c : k) (φ : B ⟶ D) :
    S.coefficient (Cx.smulMap c φ) = c * S.coefficient φ := by
  have h1 :
      Cx.Homotopic (Cx.smulMap c φ) (Cx.smulMap c (Cx.smulMap (S.coefficient φ) S.generator)) :=
    smulMap_homotopic c (S.normalized φ)
  rw [← smulMap_mul] at h1
  exact (S.coefficient_homotopic h1).trans (S.coefficient_smul _)

/-- Rescale the generator of a `SimpleLocalHom` by any unit `u : kˣ`. -/
def simpleLocalHomRescaleUnit {B D : Cx A}
    (S : Cx.SimpleLocalHom (k := k) B D) (u : kˣ) :
    Cx.SimpleLocalHom (k := k) B D where
  generator := Cx.smulMap (u : k) S.generator
  spans φ := ⟨(u⁻¹ : kˣ) * S.coefficient φ, by
    rw [← smulMap_mul]
    have hmul : ((u⁻¹ : kˣ) : k) * S.coefficient φ * (u : k) = S.coefficient φ := by
      calc ((u⁻¹ : kˣ) : k) * S.coefficient φ * (u : k)
          = ((u⁻¹ : kˣ) : k) * (u : k) * S.coefficient φ := by ring
        _ = 1 * S.coefficient φ := by rw [Units.inv_mul]
        _ = S.coefficient φ := one_mul _
    rw [hmul]
    exact S.normalized φ⟩
  coefficient φ := (u⁻¹ : kˣ) * S.coefficient φ
  coefficient_homotopic h := congrArg (((u⁻¹ : kˣ) : k) * ·) (S.coefficient_homotopic h)
  coefficient_smul c := by
    rw [← smulMap_mul, S.coefficient_smul]
    calc ((u⁻¹ : kˣ) : k) * (c * (u : k))
        = ((u⁻¹ : kˣ) : k) * (u : k) * c := by ring
      _ = 1 * c := by rw [Units.inv_mul]
      _ = c := one_mul _

/-- Pull back a `SimpleLocalHom` along explicit homotopy equivalences `eK : K ≃ B`,
`eL : L ≃ D`. -/
def simpleLocalHomTransportHEquiv {K L B D : Cx A}
    (eK : Cx.HEquiv K B) (eL : Cx.HEquiv L D)
    (S : Cx.SimpleLocalHom (k := k) B D) :
    Cx.SimpleLocalHom (k := k) K L where
  generator := (Cx.LocalHomReduction.ofHEquivs eK eL).unbend S.generator
  spans φ := by
    let red := Cx.LocalHomReduction.ofHEquivs eK eL
    refine ⟨S.coefficient (red.bend φ), ?_⟩
    have hb : Cx.Homotopic (red.bend φ) (Cx.smulMap (S.coefficient (red.bend φ)) S.generator) :=
      S.normalized (red.bend φ)
    have hunb : Cx.Homotopic (red.unbend (red.bend φ))
        (red.unbend (Cx.smulMap (S.coefficient (red.bend φ)) S.generator)) :=
      red.unbend_homotopic hb
    have hsmul : red.unbend (Cx.smulMap (S.coefficient (red.bend φ)) S.generator) =
        Cx.smulMap (S.coefficient (red.bend φ)) (red.unbend S.generator) := by
      change eK.hom ≫ Cx.smulMap _ S.generator ≫ eL.inv =
        Cx.smulMap _ (eK.hom ≫ S.generator ≫ eL.inv)
      rw [smulMap_comp_left, smulMap_comp_right]
    rw [hsmul] at hunb
    exact (red.unbend_bend φ).symm.trans hunb
  coefficient φ := S.coefficient ((Cx.LocalHomReduction.ofHEquivs eK eL).bend φ)
  coefficient_homotopic h := S.coefficient_homotopic (ofHEquivs_bend_homotopic eK eL h)
  coefficient_smul c := by
    let red := Cx.LocalHomReduction.ofHEquivs eK eL
    have h1 : red.bend (Cx.smulMap c (red.unbend S.generator)) =
        Cx.smulMap c (red.bend (red.unbend S.generator)) :=
      ofHEquivs_bend_smul eK eL c (red.unbend S.generator)
    have hbu : Cx.Homotopic (red.bend (red.unbend S.generator)) S.generator := by
      change Cx.Homotopic (eK.inv ≫ (eK.hom ≫ S.generator ≫ eL.inv) ≫ eL.hom) S.generator
      have hL := (eL.inv_hom.comp_right S.generator)
      rw [Category.comp_id] at hL
      have hK := (eK.inv_hom.comp_left (S.generator ≫ eL.inv ≫ eL.hom))
      rw [Category.id_comp] at hK
      simpa only [Category.assoc] using hK.trans hL
    rw [h1]
    exact (S.coefficient_homotopic (smulMap_homotopic c hbu)).trans (S.coefficient_smul c)

/-- Complete `↔` homotopy criterion for `ofHEquivs` paired with `SimpleLocalHom`. -/
theorem ofHEquivs_simple_homotopic_iff {K L B D : Cx A}
    (eK : Cx.HEquiv K B) (eL : Cx.HEquiv L D)
    (S : Cx.SimpleLocalHom (k := k) B D) {φ ψ : K ⟶ L} :
    Cx.Homotopic φ ψ ↔
      S.coefficient ((Cx.LocalHomReduction.ofHEquivs eK eL).bend φ) =
        S.coefficient ((Cx.LocalHomReduction.ofHEquivs eK eL).bend ψ) :=
  (ofHEquivs_homotopic_iff eK eL).trans (simpleLocalHom_homotopic_iff S)

/-- Coefficient of a `singleSimpleLocalHom` on a `singleMap` is literally `e f`. -/
theorem singleSimpleLocalHom_coefficient_singleMap {X Y : A} (n : ℤ)
    (e : (X ⟶ Y) ≃ₗ[k] k) (f : X ⟶ Y) :
    (Cx.singleSimpleLocalHom n e).coefficient (Cx.singleMap f n) = e f := rfl

/-- Two single-term maps are equal iff their `singleSimpleLocalHom` coefficients coincide. -/
theorem singleSimpleLocalHom_eq_iff {X Y : A} (n : ℤ)
    (e : (X ⟶ Y) ≃ₗ[k] k) {φ ψ : Cx.single X n ⟶ Cx.single Y n} :
    φ = ψ ↔
      (Cx.singleSimpleLocalHom n e).coefficient φ =
        (Cx.singleSimpleLocalHom n e).coefficient ψ :=
  ⟨fun h => congrArg _ h, fun h => Cx.single_homotopic_eq ((Cx.singleSimpleLocalHom n e).compare h)⟩

/-- `freeRankOneHom` sends the identity endomorphism of `ModuleCat.of k k` to `1`. -/
theorem freeRankOneHom_id :
    Cx.freeRankOneHom (k := k) (𝟙 (ModuleCat.of k k)) = 1 := rfl

/-- `freeRankOneSimple` assigns coefficient `1` to the identity chain map. -/
theorem freeRankOneSimple_coefficient_id :
    (Cx.freeRankOneSimple (k := k)).coefficient (𝟙 _) = 1 := by
  simp only [Cx.freeRankOneSimple, Cx.singleSimpleLocalHom, Cx.id_f, Cx.single,
    Mat_.id_apply_self, freeRankOneHom_id]

/-- The generator of `freeRankOneSimple` is the identity chain map. -/
theorem freeRankOneSimple_generator :
    (Cx.freeRankOneSimple (k := k)).generator = 𝟙 (Cx.single (ModuleCat.of k k) 0) := by
  apply Cx.single_entry_ext
  apply (Cx.freeRankOneHom (k := k)).injective
  simp only [Cx.freeRankOneSimple, Cx.singleSimpleLocalHom, Cx.singleMap, Cx.id_f, Cx.single,
    Mat_.id_apply_self, LinearEquiv.apply_symm_apply, freeRankOneHom_id]

end SimpleLaws
end ReductionAndSimple

/-! #### 1.3 `ReductionToSingle` program calculus and rank-zero vanishing -/

section ReductionPrograms

variable {A : Type*} [Category A] [Preadditive A]

/-- Number of elementary reduction steps (isos, Gaussian pivots, or vertex expansions) in a
`ReductionToSingle` program. -/
def reductionLength {X : A} {n : ℤ} : {K : Cx A} → Cx.ReductionToSingle X n K → ℕ
  | _, .stop => 0
  | _, .iso _ next => reductionLength next + 1
  | _, .pivot _ next => reductionLength next + 1
  | _, .expand _ _ next => reductionLength next + 1

/-- The empty cancellation program has length zero and evaluates to `HEquiv.refl`. -/
theorem reduction_stop_equiv (X : A) (n : ℤ) :
    (Cx.ReductionToSingle.stop (X := X) (n := n)).equiv = Cx.HEquiv.refl (Cx.single X n) := rfl

/-- A one-step isomorphism program directly converts `K ≅ single X n` to a `ReductionToSingle`. -/
def reductionOfIso {X : A} {n : ℤ} {K : Cx A} (e : K ≅ Cx.single X n) :
    Cx.ReductionToSingle X n K :=
  .iso e .stop

/-- A one-step pivot program reduces `K` when `D.complex = single X n`. -/
def reductionOfPivot {X : A} {n : ℤ} {K : Cx A} (D : Cx.SplitPivot K)
    (e : D.complex ≅ Cx.single X n) :
    Cx.ReductionToSingle X n K :=
  .pivot D (reductionOfIso e)

/-- The length of `reductionOfIso` is `1`. -/
theorem reductionLength_ofIso {X : A} {n : ℤ} {K : Cx A} (e : K ≅ Cx.single X n) :
    reductionLength (reductionOfIso e) = 1 := rfl

/-- Transport the homotopy equivalence computed by a `ReductionToSingle` program along any
additive functor `F : A ⥤ B`, landing on `Cx.single (F.obj X) n`. -/
def reductionMapHEquiv {B : Type*} [Category B] [Preadditive B]
    (F : A ⥤ B) [F.Additive] {X : A} {n : ℤ} {K : Cx A}
    (r : Cx.ReductionToSingle X n K) :
    Cx.HEquiv ((Cx.map F).obj K) (Cx.single (F.obj X) n) :=
  (r.equiv.map F).trans (Cx.HEquiv.ofIso (eqToIso (Cx.map_single F X n)))

/-- Complete `↔` homotopy criterion for equal-degree `ReductionToSingle` programs paired with a
base linear equivalence `e : (X ⟶ Y) ≃ₗ[k] k`. -/
theorem reduction_compare_homotopic_iff {k : Type*} [CommRing k] [Linear k A]
    {X Y : A} {n : ℤ} {K L : Cx A}
    (r : Cx.ReductionToSingle X n K) (s : Cx.ReductionToSingle Y n L)
    (e : (X ⟶ Y) ≃ₗ[k] k) {φ ψ : K ⟶ L} :
    Cx.Homotopic φ ψ ↔
      e ((r.equiv.inv ≫ φ ≫ s.equiv.hom).f () ()) =
        e ((r.equiv.inv ≫ ψ ≫ s.equiv.hom).f () ()) :=
  ofHEquivs_simple_homotopic_iff r.equiv s.equiv (Cx.singleSimpleLocalHom n e)

/-- A chain map between equal-degree reducible complexes is nullhomotopic iff its reduced base
coordinate vanishes. -/
theorem reduction_nullhomotopic_iff {k : Type*} [CommRing k] [Linear k A]
    {X Y : A} {n : ℤ} {K L : Cx A}
    (r : Cx.ReductionToSingle X n K) (s : Cx.ReductionToSingle Y n L)
    (e : (X ⟶ Y) ≃ₗ[k] k) (φ : K ⟶ L) :
    Cx.Homotopic φ (Cx.zeroMap K L) ↔
      e ((r.equiv.inv ≫ φ ≫ s.equiv.hom).f () ()) = 0 := by
  rw [reduction_compare_homotopic_iff r s e]
  have hz : (r.equiv.inv ≫ Cx.zeroMap K L ≫ s.equiv.hom).f () () = 0 := by
    rw [zeroMap_comp, comp_zeroMap]
    rfl
  rw [hz, map_zero]

/-- Scalar comparison via equal-degree cancellation programs: `φ ~ c • ψ` whenever the reduced
coordinate of `φ` is `c` times that of `ψ`. -/
theorem reduction_compare_smul {k : Type*} [CommRing k] [Linear k A]
    {X Y : A} {n : ℤ} {K L : Cx A}
    (r : Cx.ReductionToSingle X n K) (s : Cx.ReductionToSingle Y n L)
    (e : (X ⟶ Y) ≃ₗ[k] k) (c : k) {φ ψ : K ⟶ L}
    (h : e ((r.equiv.inv ≫ φ ≫ s.equiv.hom).f () ()) =
      c * e ((r.equiv.inv ≫ ψ ≫ s.equiv.hom).f () ())) :
    Cx.Homotopic φ (Cx.smulMap c ψ) := by
  rw [reduction_compare_homotopic_iff r s e]
  have hsm : r.equiv.inv ≫ Cx.smulMap c ψ ≫ s.equiv.hom =
      Cx.smulMap c (r.equiv.inv ≫ ψ ≫ s.equiv.hom) := by
    rw [smulMap_comp_left, smulMap_comp_right]
  rw [hsm, smulMap_f_apply, map_smul, smul_eq_mul]
  exact h

/-- When surviving homological degrees differ, any two chain maps are homotopic (rank-zero
vanishing), even after transporting along any additive functor `F`. -/
theorem reduction_map_homotopic_of_ne {B : Type*} [Category B] [Preadditive B]
    (F : A ⥤ B) [F.Additive] {X Y : A} {n m : ℤ} {K L : Cx A}
    (r : Cx.ReductionToSingle X n K) (s : Cx.ReductionToSingle Y m L) (hne : n ≠ m)
    (φ ψ : (Cx.map F).obj K ⟶ (Cx.map F).obj L) :
    Cx.Homotopic φ ψ :=
  (Cx.LocalHomReduction.ofHEquivs (reductionMapHEquiv F r) (reductionMapHEquiv F s)).reflect
    (.of_eq ((Cx.single_map_zero_of_ne hne _).trans (Cx.single_map_zero_of_ne hne _).symm))

/-- Rank-zero vanishing after additive functor transport: every map is nullhomotopic. -/
theorem reduction_map_nullhomotopic_of_ne {B : Type*} [Category B] [Preadditive B]
    (F : A ⥤ B) [F.Additive] {X Y : A} {n m : ℤ} {K L : Cx A}
    (r : Cx.ReductionToSingle X n K) (s : Cx.ReductionToSingle Y m L) (hne : n ≠ m)
    (φ : (Cx.map F).obj K ⟶ (Cx.map F).obj L) :
    Cx.Homotopic φ (Cx.zeroMap _ _) :=
  reduction_map_homotopic_of_ne F r s hne φ (Cx.zeroMap _ _)

end ReductionPrograms

/-! #### 1.4 Crossingless coefficients, certificate targets & context lifting -/

section CancellationAndContext

variable {R : Type*} [CommRing R] {P : Pigments R} {k : Type*} [CommRing k]
  [Algebra k R] [Invertible (2 : R)] {C : Type}

/-- `FoamCat.singleCoefficient` agrees identically with `FoamCat.movieCoefficient` at `() ()`. -/
theorem singleCoefficient_eq_movieCoefficient (X : FoamCat P k C) (σ : X.E → Bool)
    (φ : Cx.single X 0 ⟶ Cx.single X 0) :
    FoamCat.singleCoefficient X σ φ = FoamCat.movieCoefficient () () σ σ φ := rfl

/-- `FoamCat.singleCoefficient` vanishes on `Cx.zeroMap`. -/
theorem singleCoefficient_zero (X : FoamCat P k C) (σ : X.E → Bool) :
    FoamCat.singleCoefficient X σ (Cx.zeroMap _ _) = 0 := rfl

/-- `FoamCat.singleCoefficient` scales by `algebraMap k R c` under `Cx.smulMap c`. -/
theorem singleCoefficient_smul (X : FoamCat P k C) (σ : X.E → Bool)
    (c : k) (φ : Cx.single X 0 ⟶ Cx.single X 0) :
    FoamCat.singleCoefficient X σ (Cx.smulMap c φ) =
      algebraMap k R c * FoamCat.singleCoefficient X σ φ := by
  simp only [FoamCat.singleCoefficient, Cx.smulMap, FoamCat.smul_val, Matrix.smul_apply,
    Algebra.smul_def]

/-- `FoamCat.singleCoefficient` is automatically homotopy-invariant on `Cx.single X 0`. -/
theorem singleCoefficient_homotopic (X : FoamCat P k C) (σ : X.E → Bool)
    {φ ψ : Cx.single X 0 ⟶ Cx.single X 0} (h : Cx.Homotopic φ ψ) :
    FoamCat.singleCoefficient X σ φ = FoamCat.singleCoefficient X σ ψ :=
  congrArg (FoamCat.singleCoefficient X σ) (Cx.single_homotopic_eq h)

/-- Both the cancelled round trip and the cancelled stationary clip have equal diagonal
coefficient `+1` on every admissible state. -/
theorem reduced_roundTrip_eq_identity_coefficient (X : FoamCat P k C) (σ : X.E → Bool)
    (hσ : X.web.Adm σ) {K : Cx (FoamCat P k C)} (e : Cx.HEquiv K (Cx.single X 0)) :
    FoamCat.singleCoefficient X σ (e.inv ≫ (e.hom ≫ e.inv) ≫ e.hom) =
      FoamCat.singleCoefficient X σ (e.inv ≫ 𝟙 K ≫ e.hom) :=
  (FoamCat.reduced_roundTrip_coefficient X σ hσ e).trans
    (FoamCat.reduced_identity_coefficient X σ hσ e).symm

/-- Given an inhabitant of `CrossinglessCertificateTarget X` and a faithful coefficient map,
any chain map on `Cx.single X 0` whose admissible diagonal entry is `1` equals `𝟙 _`. -/
theorem crossinglessTarget_eq_id_of_entry_one {X : FoamCat P k C}
    (ht : FoamCat.CrossinglessCertificateTarget X)
    (hinj : Function.Injective (algebraMap k R))
    (σ : X.E → Bool) (hσ : X.web.Adm σ)
    {φ : Cx.single X 0 ⟶ Cx.single X 0}
    (hφ : FoamCat.singleCoefficient X σ φ = 1) :
    φ = 𝟙 (Cx.single X 0) := by
  obtain ⟨S, hgen⟩ := ht
  have hnorm : φ = Cx.smulMap (S.coefficient φ) (𝟙 (Cx.single X 0)) := by
    rw [← hgen]
    exact Cx.single_homotopic_eq (S.normalized φ)
  have hc : algebraMap k R (S.coefficient φ) = 1 := by
    have hcoeff := congrArg (FoamCat.singleCoefficient X σ) hnorm
    rw [hφ, singleCoefficient_smul, FoamCat.singleCoefficient_id X σ hσ, mul_one] at hcoeff
    exact hcoeff.symm
  have hcone : S.coefficient φ = 1 := hinj (hc.trans (map_one _).symm)
  rw [hnorm, hcone, smulMap_one]

/-- A local coefficient-equality comparison extends through any presented exterior context. -/
theorem movie_comparison_eq_in_context {C' : Type} (H : DiagramContext P k C C')
    {X Y : Diagram P k C} {B D : Cx (FoamCat P k C)}
    (red : Cx.LocalHomReduction X.complex Y.complex B D)
    (simple : Cx.SimpleLocalHom (k := k) B D) {φ ψ : X.complex ⟶ Y.complex}
    (h : simple.coefficient (red.bend φ) = simple.coefficient (red.bend ψ)) :
    Cx.Homotopic (H.map φ) (H.map ψ) :=
  H.map_homotopic (red.compare simple h)

/-- A local coefficient-one certificate extends through any pair of nested exterior contexts. -/
theorem movie_comparison_in_nested_context {C' C'' : Type}
    (H : DiagramContext P k C C') (J : DiagramContext P k C' C'')
    {X Y : Diagram P k C} {B D : Cx (FoamCat P k C)}
    (red : Cx.LocalHomReduction X.complex Y.complex B D)
    (simple : Cx.SimpleLocalHom (k := k) B D) {φ ψ : X.complex ⟶ Y.complex}
    (hφ : simple.coefficient (red.bend φ) = 1) (hψ : simple.coefficient (red.bend ψ) = 1) :
    Cx.Homotopic ((H.nest J).map φ) ((H.nest J).map ψ) :=
  movie_comparison_in_context (H.nest J) red simple hφ hψ

/-- A local rank-zero vanishing theorem from `ReductionToSingle` extends through any presented
exterior context. -/
theorem reduction_homotopic_of_ne_in_context {C' : Type} (H : DiagramContext P k C C')
    {X Y : Diagram P k C} {U V : FoamCat P k C} {n m : ℤ}
    (r : Cx.ReductionToSingle U n X.complex) (s : Cx.ReductionToSingle V m Y.complex)
    (hne : n ≠ m) (φ ψ : X.complex ⟶ Y.complex) :
    Cx.Homotopic (H.map φ) (H.map ψ) :=
  H.map_homotopic (r.homotopic_of_ne s hne φ ψ)

end CancellationAndContext

/-- Section 1 bundled package unifying `Certificate`, `SingleHom`, `Reduction`, `ZeroHom`, and
`Cancellation`. -/
structure LocalHomCertificatePackage (R : Type) [CommRing R] (P : Pigments R) (k : Type)
    [CommRing k] [Algebra k R] [Invertible (2 : R)] where
  /-- Rank-one free-module base Hom equivalence (`SingleHom`). -/
  freeRankOne : (ModuleCat.of k k ⟶ ModuleCat.of k k) ≃ₗ[k] k
  /-- Rank-one free-module `SimpleLocalHom` certificate (`SingleHom`). -/
  freeRankOneCert :
    Cx.SimpleLocalHom (k := k) (Cx.single (ModuleCat.of k k) 0)
      (Cx.single (ModuleCat.of k k) 0)
  /-- The generator of the free rank-one certificate is `𝟙` (`SingleHom`). -/
  freeRankOneCert_gen : freeRankOneCert.generator = 𝟙 _
  /-- Local certificate comparison in any exterior context (`Certificate`). -/
  context_compare : ∀ {C C' : Type} (H : DiagramContext P k C C')
    {X Y : Diagram P k C} {B D : Cx (FoamCat P k C)}
    (red : Cx.LocalHomReduction X.complex Y.complex B D)
    (simple : Cx.SimpleLocalHom (k := k) B D) {φ ψ : X.complex ⟶ Y.complex},
    simple.coefficient (red.bend φ) = 1 → simple.coefficient (red.bend ψ) = 1 →
    Cx.Homotopic (H.map φ) (H.map ψ)
  /-- Complete `↔` comparison for equal-degree `ReductionToSingle` programs (`Reduction`). -/
  program_iff : ∀ {C : Type} {U V : FoamCat P k C} {n : ℤ} {K L : Cx (FoamCat P k C)}
    (r : Cx.ReductionToSingle U n K) (s : Cx.ReductionToSingle V n L)
    (e : (U ⟶ V) ≃ₗ[k] k) {φ ψ : K ⟶ L},
    Cx.Homotopic φ ψ ↔
      e ((r.equiv.inv ≫ φ ≫ s.equiv.hom).f () ()) =
        e ((r.equiv.inv ≫ ψ ≫ s.equiv.hom).f () ())
  /-- Rank-zero vanishing for unequal-degree `ReductionToSingle` programs (`ZeroHom`). -/
  program_zero : ∀ {C : Type} {U V : FoamCat P k C} {n m : ℤ} {K L : Cx (FoamCat P k C)},
    Cx.ReductionToSingle U n K → Cx.ReductionToSingle V m L →
    n ≠ m → ∀ φ : K ⟶ L, Cx.Homotopic φ (Cx.zeroMap K L)
  /-- Admissible diagonal coefficient `+1` for cancelled round trips and identities
  (`Cancellation`). -/
  roundTrip_coeff : ∀ {C : Type} (X : FoamCat P k C) (σ : X.E → Bool),
    X.web.Adm σ → ∀ {K : Cx (FoamCat P k C)} (e : Cx.HEquiv K (Cx.single X 0)),
    FoamCat.singleCoefficient X σ (e.inv ≫ (e.hom ≫ e.inv) ≫ e.hom) = 1 ∧
      FoamCat.singleCoefficient X σ (e.inv ≫ 𝟙 K ≫ e.hom) = 1

/-- Canonical Section 1 local Hom certificate package. -/
def localHomCertificatePackage {R : Type} [CommRing R] {P : Pigments R} {k : Type}
    [CommRing k] [Algebra k R] [Invertible (2 : R)] :
    LocalHomCertificatePackage R P k where
  freeRankOne := Cx.freeRankOneHom
  freeRankOneCert := Cx.freeRankOneSimple
  freeRankOneCert_gen := freeRankOneSimple_generator
  context_compare := by
    intro C C' H X Y B D red simple φ ψ hφ hψ
    exact movie_comparison_in_context H red simple hφ hψ
  program_iff := fun r s e => reduction_compare_homotopic_iff r s e
  program_zero := fun r s hne φ => r.nullhomotopic_of_ne s hne φ
  roundTrip_coeff := by
    intro C X σ hσ K e
    exact ⟨FoamCat.reduced_roundTrip_coefficient X σ hσ e,
      FoamCat.reduced_identity_coefficient X σ hσ e⟩

end LocalHomCertificate

/-! ### Section 2: Homotopy-Invariant Matrix Coefficients, Integral Foam Hom Bounds
& Cup/Cap Circle Hom Coordinates -/

section IntegralCircleHom

/-! #### 2.1 Generic-fibre matrix coefficients and standard R1/R2 cancellations -/

section MovieCoefficients

variable {R : Type*} [CommRing R] {P : Pigments R} {k : Type*} [CommRing k]
  [Algebra k R] [Invertible (2 : R)] {C : Type}

/-- `FoamCat.movieCoefficient` vanishes on `Cx.zeroMap`. -/
theorem movieCoefficient_zero {K L : Cx (FoamCat P k C)} (i : K.X.ι) (j : L.X.ι)
    (σ : (K.X.X i).E → Bool) (τ : (L.X.X j).E → Bool) :
    FoamCat.movieCoefficient i j σ τ (Cx.zeroMap K L) = 0 := rfl

/-- On single-term complexes, `movieCoefficient` is unconditionally homotopy-invariant. -/
theorem movieCoefficient_homotopic_single {X Y : FoamCat P k C} {n m : ℤ}
    {φ ψ : Cx.single X n ⟶ Cx.single Y m} (h : Cx.Homotopic φ ψ)
    (σ : X.E → Bool) (τ : Y.E → Bool) :
    FoamCat.movieCoefficient () () σ τ φ = FoamCat.movieCoefficient () () σ τ ψ :=
  FoamCat.movieCoefficient_homotopic h () () σ τ (fun _ => rfl) (fun _ => rfl)

/-- General scalar extraction in a faithful generic fibre: if `φ ~ c • g`, `movieCoefficient g = 1`,
and `movieCoefficient φ = algebraMap k R d`, then `c = d`. -/
theorem movieCoefficient_scalar_eq [FaithfulSMul k R]
    {K L : Cx (FoamCat P k C)} {φ g : K ⟶ L} {c d : k}
    (h : Cx.Homotopic φ (Cx.smulMap c g)) (i : K.X.ι) (j : L.X.ι)
    (σ : (K.X.X i).E → Bool) (τ : (L.X.X j).E → Bool)
    (hK : ∀ t, K.d i t = 0) (hL : ∀ t, L.d t j = 0)
    (hg : FoamCat.movieCoefficient i j σ τ g = 1)
    (hφ : FoamCat.movieCoefficient i j σ τ φ = algebraMap k R d) :
    c = d := by
  apply FaithfulSMul.algebraMap_injective k R
  have heq := FoamCat.movieCoefficient_homotopic h i j σ τ hK hL
  rw [FoamCat.movieCoefficient_smul, hg, mul_one, hφ] at heq
  exact heq.symm

/-- Generalized spanning comparison in a faithful generic fibre: any two maps with equal
displayed `movieCoefficient` are homotopic (not restricted to value `1`). -/
theorem movieCoefficient_compare_eq [FaithfulSMul k R]
    {K L : Cx (FoamCat P k C)} (g : K ⟶ L)
    (spans : ∀ χ : K ⟶ L, ∃ c : k, Cx.Homotopic χ (Cx.smulMap c g))
    (i : K.X.ι) (j : L.X.ι) (σ : (K.X.X i).E → Bool) (τ : (L.X.X j).E → Bool)
    (hK : ∀ t, K.d i t = 0) (hL : ∀ t, L.d t j = 0)
    (hg : FoamCat.movieCoefficient i j σ τ g = 1) {φ ψ : K ⟶ L}
    (hEq : FoamCat.movieCoefficient i j σ τ φ = FoamCat.movieCoefficient i j σ τ ψ) :
    Cx.Homotopic φ ψ := by
  obtain ⟨c, hc⟩ := spans φ
  obtain ⟨d, hd⟩ := spans ψ
  have hcd : c = d := by
    apply FaithfulSMul.algebraMap_injective k R
    have h1 := FoamCat.movieCoefficient_homotopic hc i j σ τ hK hL
    have h2 := FoamCat.movieCoefficient_homotopic hd i j σ τ hK hL
    rw [FoamCat.movieCoefficient_smul, hg, mul_one] at h1 h2
    exact h1.symm.trans (hEq.trans h2)
  rw [hcd] at hc
  exact hc.trans hd.symm

/-- Under the terminal/initial differential hypotheses and a spanning generator `g` with
coefficient `1`, two maps are homotopic iff their displayed `movieCoefficient`s coincide. -/
theorem movieCoefficient_homotopic_iff [FaithfulSMul k R]
    {K L : Cx (FoamCat P k C)} (g : K ⟶ L)
    (spans : ∀ χ : K ⟶ L, ∃ c : k, Cx.Homotopic χ (Cx.smulMap c g))
    (i : K.X.ι) (j : L.X.ι) (σ : (K.X.X i).E → Bool) (τ : (L.X.X j).E → Bool)
    (hK : ∀ t, K.d i t = 0) (hL : ∀ t, L.d t j = 0)
    (hg : FoamCat.movieCoefficient i j σ τ g = 1) {φ ψ : K ⟶ L} :
    Cx.Homotopic φ ψ ↔
      FoamCat.movieCoefficient i j σ τ φ = FoamCat.movieCoefficient i j σ τ ψ :=
  ⟨fun h => FoamCat.movieCoefficient_homotopic h i j σ τ hK hL,
   movieCoefficient_compare_eq g spans i j σ τ hK hL hg⟩

/-- All three standard Reidemeister inverse-cancellation clips (antiparallel R2, positive R1,
negative R1) evaluate to `+1` on every pigment `s : Bool`. -/
theorem standard_reidemeister_cancellations_one (s : Bool) :
    FoamCat.movieCoefficient () () (fun _ => s) (fun _ => s)
      (FoamCat.RII.antiparallelInclusion (P := P) (k := k) ≫
        FoamCat.RII.antiparallelProjection) = 1 ∧
    FoamCat.movieCoefficient () () (fun _ => s) (fun _ => s)
      (FoamCat.positiveCurlInclusion (P := P) (k := k) ≫
        FoamCat.positiveCurlProjection) = 1 ∧
    FoamCat.movieCoefficient () () (fun _ => s) (fun _ => s)
      (FoamCat.negativeCurlInclusion (P := P) (k := k) ≫
        FoamCat.negativeCurlProjection) = 1 :=
  ⟨FoamCat.antiparallelCancellation_coefficient s,
   FoamCat.positiveCancellation_coefficient s,
   FoamCat.negativeCancellation_coefficient s⟩

/-- Pigment invariance of all three standard Reidemeister cancellation clips. -/
theorem standard_reidemeister_cancellations_pigment_eq :
    FoamCat.movieCoefficient () () (fun _ => false) (fun _ => false)
        (FoamCat.RII.antiparallelInclusion (P := P) (k := k) ≫
          FoamCat.RII.antiparallelProjection) =
      FoamCat.movieCoefficient () () (fun _ => true) (fun _ => true)
        (FoamCat.RII.antiparallelInclusion (P := P) (k := k) ≫
          FoamCat.RII.antiparallelProjection) ∧
    FoamCat.movieCoefficient () () (fun _ => false) (fun _ => false)
        (FoamCat.positiveCurlInclusion (P := P) (k := k) ≫
          FoamCat.positiveCurlProjection) =
      FoamCat.movieCoefficient () () (fun _ => true) (fun _ => true)
        (FoamCat.positiveCurlInclusion (P := P) (k := k) ≫
          FoamCat.positiveCurlProjection) ∧
    FoamCat.movieCoefficient () () (fun _ => false) (fun _ => false)
        (FoamCat.negativeCurlInclusion (P := P) (k := k) ≫
          FoamCat.negativeCurlProjection) =
      FoamCat.movieCoefficient () () (fun _ => true) (fun _ => true)
        (FoamCat.negativeCurlInclusion (P := P) (k := k) ≫
          FoamCat.negativeCurlProjection) :=
  ⟨(FoamCat.antiparallelCancellation_coefficient false).trans
      (FoamCat.antiparallelCancellation_coefficient true).symm,
   (FoamCat.positiveCancellation_coefficient false).trans
      (FoamCat.positiveCancellation_coefficient true).symm,
   (FoamCat.negativeCancellation_coefficient false).trans
      (FoamCat.negativeCancellation_coefficient true).symm⟩

end MovieCoefficients

/-! #### 2.2 Integral foam endomorphism bounds and cylinder transport -/

section IntegralBounds

variable {R : Type} [CommRing R] [Invertible (2 : R)]
  {k : Type} [CommRing k] [Algebra k R] {P : Pigments R} {C : Type}

/-- `FoamCat.scalarIdentity` sends `c` to `c • 𝟙 X`. -/
theorem scalarIdentity_apply (X : FoamCat P k C) (c : k) :
    FoamCat.scalarIdentity X c = c • 𝟙 X := rfl

/-- `FoamCat.scalarIdentity` sends `1` to `𝟙 X`. -/
theorem scalarIdentity_one (X : FoamCat P k C) :
    FoamCat.scalarIdentity X 1 = 𝟙 X := one_smul k (𝟙 X)

/-- `FoamCat.identityHomEquiv` evaluates to `1` on `𝟙 X`. -/
theorem identityHomEquiv_id (X : FoamCat P k C)
    (hspan : ∀ f : X ⟶ X, ∃ c : k, f = c • 𝟙 X)
    (hinj : Function.Injective (algebraMap k R)) :
    FoamCat.identityHomEquiv X hspan hinj (𝟙 X) = 1 := by
  have h := (FoamCat.identityHomEquiv X hspan hinj).apply_symm_apply 1
  rwa [FoamCat.identityHomEquiv_symm_one] at h

/-- `FoamCat.identityHomEquiv` evaluates to `c` on `c • 𝟙 X`. -/
theorem identityHomEquiv_smul_id (X : FoamCat P k C)
    (hspan : ∀ f : X ⟶ X, ∃ c : k, f = c • 𝟙 X)
    (hinj : Function.Injective (algebraMap k R)) (c : k) :
    FoamCat.identityHomEquiv X hspan hinj (c • 𝟙 X) = c := by
  rw [map_smul, identityHomEquiv_id, smul_eq_mul, mul_one]

/-- Inverse of `FoamCat.identityHomEquiv` is scalar multiplication of `𝟙 X`. -/
theorem identityHomEquiv_symm_apply (X : FoamCat P k C)
    (hspan : ∀ f : X ⟶ X, ∃ c : k, f = c • 𝟙 X)
    (hinj : Function.Injective (algebraMap k R)) (c : k) :
    (FoamCat.identityHomEquiv X hspan hinj).symm c = c • 𝟙 X := by
  apply (FoamCat.identityHomEquiv X hspan hinj).injective
  rw [LinearEquiv.apply_symm_apply, identityHomEquiv_smul_id]

/-- `FoamCat.identityHomEquiv` is multiplicative under categorical composition. -/
theorem identityHomEquiv_comp (X : FoamCat P k C)
    (hspan : ∀ f : X ⟶ X, ∃ c : k, f = c • 𝟙 X)
    (hinj : Function.Injective (algebraMap k R)) (f g : X ⟶ X) :
    FoamCat.identityHomEquiv X hspan hinj (f ≫ g) =
      FoamCat.identityHomEquiv X hspan hinj f * FoamCat.identityHomEquiv X hspan hinj g := by
  have hf : f = FoamCat.identityHomEquiv X hspan hinj f • 𝟙 X := by
    simpa only [FoamCat.identityHomEquiv_symm_one] using
      Cx.equiv_scalar_span (FoamCat.identityHomEquiv X hspan hinj) f
  have hg : g = FoamCat.identityHomEquiv X hspan hinj g • 𝟙 X := by
    simpa only [FoamCat.identityHomEquiv_symm_one] using
      Cx.equiv_scalar_span (FoamCat.identityHomEquiv X hspan hinj) g
  conv_lhs => rw [hf, hg]
  rw [Linear.smul_comp, Linear.comp_smul, Category.id_comp, ← mul_smul,
    identityHomEquiv_smul_id]

/-- Every admissible diagonal entry of an identity-spanned endomorphism agrees with every other
admissible diagonal entry. -/
theorem identity_span_admissible_entries_eq (X : FoamCat P k C)
    (hspan : ∀ f : X ⟶ X, ∃ c : k, f = c • 𝟙 X)
    (f : X ⟶ X) {σ τ : X.E → Bool} (hσ : X.web.Adm σ) (hτ : X.web.Adm τ) :
    f.val σ σ = f.val τ τ := by
  obtain ⟨c, rfl⟩ := hspan f
  simp only [FoamCat.smul_val, FoamCat.id_val, Matrix.smul_apply, Algebra.smul_def,
    Web.proj_apply_self, Web.chi_pos hσ, Web.chi_pos hτ, mul_one]

/-- Exact characterization of `identityHomEquiv f = c` via a single admissible matrix entry. -/
theorem identityHomEquiv_eq_iff_entry (X : FoamCat P k C)
    (hspan : ∀ f : X ⟶ X, ∃ c : k, f = c • 𝟙 X)
    (hinj : Function.Injective (algebraMap k R)) (f : X ⟶ X) (c : k)
    (σ : X.E → Bool) (hσ : X.web.Adm σ) :
    FoamCat.identityHomEquiv X hspan hinj f = c ↔ f.val σ σ = algebraMap k R c := by
  rw [FoamCat.identityHomEquiv_entry X hspan hinj f σ hσ]
  exact ⟨fun h => congrArg (algebraMap k R) h, fun h => hinj h⟩

/-- Any identity-spanned object with faithful `k → R` satisfies `CrossinglessCertificateTarget`. -/
theorem crossinglessCertificateTarget_of_span (X : FoamCat P k C)
    (hspan : ∀ f : X ⟶ X, ∃ c : k, f = c • 𝟙 X)
    (hinj : Function.Injective (algebraMap k R)) :
    FoamCat.CrossinglessCertificateTarget X :=
  ⟨FoamCat.identitySimple X hspan hinj 0, FoamCat.identitySimple_generator X hspan hinj 0⟩

/-- `identitySimple` assigns coefficient `1` to `𝟙 (Cx.single X n)`. -/
theorem identitySimple_coefficient_id (X : FoamCat P k C)
    (hspan : ∀ f : X ⟶ X, ∃ c : k, f = c • 𝟙 X)
    (hinj : Function.Injective (algebraMap k R)) (n : ℤ) :
    (FoamCat.identitySimple X hspan hinj n).coefficient (𝟙 _) = 1 := by
  rw [← FoamCat.identitySimple_generator X hspan hinj n]
  exact simpleLocalHom_coefficient_generator (FoamCat.identitySimple X hspan hinj n)

/-- Two chain maps on `Cx.single X n` for an identity-spanned object `X` are equal iff one
admissible diagonal entry of their matrices coincides. -/
theorem identitySimple_eq_iff_entry (X : FoamCat P k C)
    (hspan : ∀ f : X ⟶ X, ∃ c : k, f = c • 𝟙 X)
    (hinj : Function.Injective (algebraMap k R)) (n : ℤ)
    (σ : X.E → Bool) (hσ : X.web.Adm σ)
    {φ ψ : Cx.single X n ⟶ Cx.single X n} :
    φ = ψ ↔
      FoamCat.movieCoefficient () () σ σ φ = FoamCat.movieCoefficient () () σ σ ψ := by
  rw [singleSimpleLocalHom_eq_iff n (FoamCat.identityHomEquiv X hspan hinj)]
  change FoamCat.identityHomEquiv X hspan hinj (φ.f () ()) =
      FoamCat.identityHomEquiv X hspan hinj (ψ.f () ()) ↔
    (φ.f () ()).val σ σ = (ψ.f () ()).val σ σ
  rw [FoamCat.identityHomEquiv_entry X hspan hinj (φ.f () ()) σ hσ,
    FoamCat.identityHomEquiv_entry X hspan hinj (ψ.f () ()) σ hσ]
  exact ⟨fun h => congrArg (algebraMap k R) h, fun h => hinj h⟩

/-- `homToEndOfIso e` maps `e.hom` to `𝟙 X`. -/
theorem homToEndOfIso_hom {X Y : FoamCat P k C} (e : X ≅ Y) :
    FoamCat.homToEndOfIso e e.hom = 𝟙 X :=
  e.hom_inv_id

/-- `localHomEquivOfIso e` maps `e.hom` to `1`. -/
theorem localHomEquivOfIso_hom {X Y : FoamCat P k C} (e : X ≅ Y)
    (hspan : ∀ f : X ⟶ X, ∃ c : k, f = c • 𝟙 X)
    (hinj : Function.Injective (algebraMap k R)) :
    FoamCat.localHomEquivOfIso e hspan hinj e.hom = 1 := by
  change FoamCat.identityHomEquiv X hspan hinj (e.hom ≫ e.inv) = 1
  rw [e.hom_inv_id, identityHomEquiv_id]

/-- The positive basis element of `localHomEquivOfIso e` is `e.hom`. -/
theorem localHomEquivOfIso_symm_one {X Y : FoamCat P k C} (e : X ≅ Y)
    (hspan : ∀ f : X ⟶ X, ∃ c : k, f = c • 𝟙 X)
    (hinj : Function.Injective (algebraMap k R)) :
    (FoamCat.localHomEquivOfIso e hspan hinj).symm 1 = e.hom := by
  apply (FoamCat.localHomEquivOfIso e hspan hinj).injective
  rw [LinearEquiv.apply_symm_apply, localHomEquivOfIso_hom]

/-- Identity spanning transfers bidirectionally across any isomorphism `e : X ≅ Y`. -/
theorem scalar_span_iso_iff {X Y : FoamCat P k C} (e : X ≅ Y) :
    (∀ f : X ⟶ X, ∃ c : k, f = c • 𝟙 X) ↔ (∀ g : Y ⟶ Y, ∃ c : k, g = c • 𝟙 Y) :=
  ⟨FoamCat.scalar_span_of_iso e, FoamCat.scalar_span_of_iso e.symm⟩

/-- Compare two chain maps between complexes reducing to `MatchingModel.obj P a q` using a single
admissible diagonal entry of each reduced map. -/
theorem compare_matching_programs_entry {E : Type} [Fintype E] [DecidableEq E]
    (a : Arc P k E) (q n : ℤ) (hinj : Function.Injective (algebraMap k R))
    (σ : E → Bool) (hσ : (MatchingModel.obj P a q).web.Adm σ)
    {K L : Cx (FoamCat P k E)}
    (r : Cx.ReductionToSingle (MatchingModel.obj P a q) n K)
    (s : Cx.ReductionToSingle (MatchingModel.obj P a q) n L)
    {φ ψ : K ⟶ L}
    (hφ : ((r.equiv.inv ≫ φ ≫ s.equiv.hom).f () ()).val σ σ = 1)
    (hψ : ((r.equiv.inv ≫ ψ ≫ s.equiv.hom).f () ()).val σ σ = 1) :
    Cx.Homotopic φ ψ :=
  FoamCat.compare_matching_programs a q n hinj r s
    ((FoamCat.identityHomEquiv_eq_one_iff _ (FoamCat.matching_scalar a q) hinj _ σ hσ).mpr hφ)
    ((FoamCat.identityHomEquiv_eq_one_iff _ (FoamCat.matching_scalar a q) hinj _ σ hσ).mpr hψ)

/-- Compare two chain maps between complexes reducing to `curlStrand.shiftBy q` using a single
constant-pigment diagonal entry of each reduced map. -/
theorem compare_curlStrand_programs_entry (q n : ℤ)
    (hinj : Function.Injective (algebraMap k R)) (t : Bool)
    {K L : Cx (FoamCat P k Unit)}
    (r : Cx.ReductionToSingle ((FoamCat.curlStrand (P := P) (k := k)).shiftBy q) n K)
    (s : Cx.ReductionToSingle ((FoamCat.curlStrand (P := P) (k := k)).shiftBy q) n L)
    {φ ψ : K ⟶ L}
    (hφ : ((r.equiv.inv ≫ φ ≫ s.equiv.hom).f () ()).val (fun _ => t) (fun _ => t) = 1)
    (hψ : ((r.equiv.inv ≫ ψ ≫ s.equiv.hom).f () ()).val (fun _ => t) (fun _ => t) = 1) :
    Cx.Homotopic φ ψ :=
  FoamCat.compare_curlStrand_programs q n hinj r s
    ((FoamCat.identityHomEquiv_eq_one_iff _ (FoamCat.curlStrand_scalar q) hinj _
      (fun _ => t) (fun _ _ => rfl)).mpr hφ)
    ((FoamCat.identityHomEquiv_eq_one_iff _ (FoamCat.curlStrand_scalar q) hinj _
      (fun _ => t) (fun _ _ => rfl)).mpr hψ)

/-- Compare two chain maps between complexes reducing to `swapArcs.shiftBy q` using a single
constant-pigment diagonal entry of each reduced map. -/
theorem compare_swapArcs_programs_entry (q n : ℤ)
    (hinj : Function.Injective (algebraMap k R)) (t : Bool)
    {K L : Cx (FoamCat P k Bool)}
    (r : Cx.ReductionToSingle ((FoamCat.swapArcs (P := P) (k := k)).shiftBy q) n K)
    (s : Cx.ReductionToSingle ((FoamCat.swapArcs (P := P) (k := k)).shiftBy q) n L)
    {φ ψ : K ⟶ L}
    (hφ : ((r.equiv.inv ≫ φ ≫ s.equiv.hom).f () ()).val (fun _ => t) (fun _ => t) = 1)
    (hψ : ((r.equiv.inv ≫ ψ ≫ s.equiv.hom).f () ()).val (fun _ => t) (fun _ => t) = 1) :
    Cx.Homotopic φ ψ :=
  FoamCat.compare_swapArcs_programs q n hinj r s
    ((FoamCat.identityHomEquiv_eq_one_iff _ (FoamCat.swapArcs_scalar q) hinj _
      (fun _ => t) (fun _ _ => rfl)).mpr hφ)
    ((FoamCat.identityHomEquiv_eq_one_iff _ (FoamCat.swapArcs_scalar q) hinj _
      (fun _ => t) (fun _ _ => rfl)).mpr hψ)

/-- In characteristic zero, the integral matching coordinate evaluates to `1` on `𝟙`. -/
theorem matchingIntegralHomEquiv_id {E : Type} [Fintype E] [DecidableEq E] [CharZero R]
    (a : Arc P ℤ E) (n : ℤ) :
    FoamCat.matchingIntegralHomEquiv a n (𝟙 (MatchingModel.obj P a n)) = 1 :=
  identityHomEquiv_id _ (FoamCat.matching_scalar a n) Int.cast_injective

/-- In characteristic zero, the integral matching coordinate is multiplicative. -/
theorem matchingIntegralHomEquiv_comp {E : Type} [Fintype E] [DecidableEq E] [CharZero R]
    (a : Arc P ℤ E) (n : ℤ)
    (f g : MatchingModel.obj P a n ⟶ MatchingModel.obj P a n) :
    FoamCat.matchingIntegralHomEquiv a n (f ≫ g) =
      FoamCat.matchingIntegralHomEquiv a n f * FoamCat.matchingIntegralHomEquiv a n g :=
  identityHomEquiv_comp _ (FoamCat.matching_scalar a n) Int.cast_injective f g

end IntegralBounds

/-! #### 2.3 Negative-degree vanishing and integral cup/cap circle Hom coordinates -/

section CircleHomCoordinates

variable {R : Type} [CommRing R] [Invertible (2 : R)]
  {k : Type} [CommRing k] [Algebra k R] {P : Pigments R} {C : Type}

/-- Negative-degree matching Hom spaces are subsingletons. -/
theorem matching_hom_subsingleton_of_lt {E : Type} [Fintype E] [DecidableEq E]
    (a : Arc P k E) {n m : ℤ} (h : m < n) :
    Subsingleton (MatchingModel.obj P a n ⟶ MatchingModel.obj P a m) :=
  ⟨fun f g => (FoamCat.matching_negative_zero a h f).trans
    (FoamCat.matching_negative_zero a h g).symm⟩

/-- Every foam morphism from `(MatchingModel.obj P a q).shiftBy 1` to
`(MatchingModel.obj P a q).shiftBy (-1)` is zero. -/
theorem matching_shift_one_to_neg_one_zero {E : Type} [Fintype E] [DecidableEq E]
    (a : Arc P k E) (q : ℤ)
    (f : (MatchingModel.obj P a q).shiftBy 1 ⟶ (MatchingModel.obj P a q).shiftBy (-1)) :
    f = 0 :=
  FoamCat.matching_negative_zero a (show q + (-1) < q + 1 from by omega) f

/-- `circleCupToEnd` sends the undotted cup `X.circleCup` to `𝟙 (X.shiftBy 1)`. -/
theorem circleCupToEnd_circleCup (X : FoamCat P k C)
    (hzero : ∀ f : X.shiftBy 1 ⟶ X.shiftBy (-1), f = 0) :
    FoamCat.circleCupToEnd X hzero X.circleCup = 𝟙 (X.shiftBy 1) :=
  X.circleCup_dotCap

/-- The inverse of `circleCupToEnd` sends `𝟙 (X.shiftBy 1)` to `X.circleCup`. -/
theorem circleCupToEnd_symm_id (X : FoamCat P k C)
    (hzero : ∀ f : X.shiftBy 1 ⟶ X.shiftBy (-1), f = 0) :
    (FoamCat.circleCupToEnd X hzero).symm (𝟙 (X.shiftBy 1)) = X.circleCup := by
  change 𝟙 (X.shiftBy 1) ≫ X.circleCup = X.circleCup
  exact Category.id_comp _

/-- `circleCapToEnd` sends the undotted cap `X.circleCap` to `𝟙 (X.shiftBy (-1))`. -/
theorem circleCapToEnd_circleCap (X : FoamCat P k C)
    (hzero : ∀ f : X.shiftBy 1 ⟶ X.shiftBy (-1), f = 0) :
    FoamCat.circleCapToEnd X hzero X.circleCap = 𝟙 (X.shiftBy (-1)) :=
  X.circleDotCup_cap

/-- The inverse of `circleCapToEnd` sends `𝟙 (X.shiftBy (-1))` to `X.circleCap`. -/
theorem circleCapToEnd_symm_id (X : FoamCat P k C)
    (hzero : ∀ f : X.shiftBy 1 ⟶ X.shiftBy (-1), f = 0) :
    (FoamCat.circleCapToEnd X hzero).symm (𝟙 (X.shiftBy (-1))) = X.circleCap := by
  change X.circleCap ≫ 𝟙 (X.shiftBy (-1)) = X.circleCap
  exact Category.comp_id _

/-- `matchingCircleCupHomEquiv` assigns coordinate `1` to `circleCup`. -/
theorem matchingCircleCupHomEquiv_cup {E : Type} [Fintype E] [DecidableEq E]
    (a : Arc P k E) (q : ℤ) (hinj : Function.Injective (algebraMap k R)) :
    FoamCat.matchingCircleCupHomEquiv a q hinj (MatchingModel.obj P a q).circleCup = 1 := by
  rw [← FoamCat.matchingCircleCupHomEquiv_symm_one a q hinj]
  exact (FoamCat.matchingCircleCupHomEquiv a q hinj).apply_symm_apply 1

/-- `matchingCircleCapHomEquiv` assigns coordinate `1` to `circleCap`. -/
theorem matchingCircleCapHomEquiv_cap {E : Type} [Fintype E] [DecidableEq E]
    (a : Arc P k E) (q : ℤ) (hinj : Function.Injective (algebraMap k R)) :
    FoamCat.matchingCircleCapHomEquiv a q hinj (MatchingModel.obj P a q).circleCap = 1 := by
  rw [← FoamCat.matchingCircleCapHomEquiv_symm_one a q hinj]
  exact (FoamCat.matchingCircleCapHomEquiv a q hinj).apply_symm_apply 1

/-- `matchingCircleCupHomEquiv` assigns coordinate `c` to `c • circleCup`. -/
theorem matchingCircleCupHomEquiv_smul_cup {E : Type} [Fintype E] [DecidableEq E]
    (a : Arc P k E) (q : ℤ) (hinj : Function.Injective (algebraMap k R)) (c : k) :
    FoamCat.matchingCircleCupHomEquiv a q hinj (c • (MatchingModel.obj P a q).circleCup) = c := by
  rw [map_smul, matchingCircleCupHomEquiv_cup, smul_eq_mul, mul_one]

/-- `matchingCircleCapHomEquiv` assigns coordinate `c` to `c • circleCap`. -/
theorem matchingCircleCapHomEquiv_smul_cap {E : Type} [Fintype E] [DecidableEq E]
    (a : Arc P k E) (q : ℤ) (hinj : Function.Injective (algebraMap k R)) (c : k) :
    FoamCat.matchingCircleCapHomEquiv a q hinj (c • (MatchingModel.obj P a q).circleCap) = c := by
  rw [map_smul, matchingCircleCapHomEquiv_cap, smul_eq_mul, mul_one]

/-- Every foam morphism from `(MatchingModel.obj P a q).shiftBy 1` to
`(MatchingModel.obj P a q).circleObject` is a unique `k`-multiple of `circleCup`. -/
theorem matchingCircleCup_existsUnique {E : Type} [Fintype E] [DecidableEq E]
    (a : Arc P k E) (q : ℤ) (hinj : Function.Injective (algebraMap k R))
    (f : (MatchingModel.obj P a q).shiftBy 1 ⟶ (MatchingModel.obj P a q).circleObject) :
    ∃! c : k, f = c • (MatchingModel.obj P a q).circleCup := by
  refine ⟨FoamCat.matchingCircleCupHomEquiv a q hinj f, ?_, ?_⟩
  · simpa only [FoamCat.matchingCircleCupHomEquiv_symm_one] using
      Cx.equiv_scalar_span (FoamCat.matchingCircleCupHomEquiv a q hinj) f
  · intro d hd
    have he := congrArg (FoamCat.matchingCircleCupHomEquiv a q hinj) hd
    rw [matchingCircleCupHomEquiv_smul_cup] at he
    exact he.symm

/-- Every foam morphism from `(MatchingModel.obj P a q).circleObject` to
`(MatchingModel.obj P a q).shiftBy (-1)` is a unique `k`-multiple of `circleCap`. -/
theorem matchingCircleCap_existsUnique {E : Type} [Fintype E] [DecidableEq E]
    (a : Arc P k E) (q : ℤ) (hinj : Function.Injective (algebraMap k R))
    (f : (MatchingModel.obj P a q).circleObject ⟶ (MatchingModel.obj P a q).shiftBy (-1)) :
    ∃! c : k, f = c • (MatchingModel.obj P a q).circleCap := by
  refine ⟨FoamCat.matchingCircleCapHomEquiv a q hinj f, ?_, ?_⟩
  · simpa only [FoamCat.matchingCircleCapHomEquiv_symm_one] using
      Cx.equiv_scalar_span (FoamCat.matchingCircleCapHomEquiv a q hinj) f
  · intro d hd
    have he := congrArg (FoamCat.matchingCircleCapHomEquiv a q hinj) hd
    rw [matchingCircleCapHomEquiv_smul_cap] at he
    exact he.symm

/-- Single-term `SimpleLocalHom` certificate for the undotted cup line over any matching. -/
def matchingCircleCupSimple {E : Type} [Fintype E] [DecidableEq E]
    (a : Arc P k E) (q n : ℤ) (hinj : Function.Injective (algebraMap k R)) :
    Cx.SimpleLocalHom (k := k)
      (Cx.single ((MatchingModel.obj P a q).shiftBy 1) n)
      (Cx.single (MatchingModel.obj P a q).circleObject n) :=
  Cx.singleSimpleLocalHom n (FoamCat.matchingCircleCupHomEquiv a q hinj)

/-- Single-term `SimpleLocalHom` certificate for the undotted cap line over any matching. -/
def matchingCircleCapSimple {E : Type} [Fintype E] [DecidableEq E]
    (a : Arc P k E) (q n : ℤ) (hinj : Function.Injective (algebraMap k R)) :
    Cx.SimpleLocalHom (k := k)
      (Cx.single (MatchingModel.obj P a q).circleObject n)
      (Cx.single ((MatchingModel.obj P a q).shiftBy (-1)) n) :=
  Cx.singleSimpleLocalHom n (FoamCat.matchingCircleCapHomEquiv a q hinj)

/-- The generator of `matchingCircleCupSimple` is literally `Cx.singleMap circleCup n`. -/
theorem matchingCircleCupSimple_generator {E : Type} [Fintype E] [DecidableEq E]
    (a : Arc P k E) (q n : ℤ) (hinj : Function.Injective (algebraMap k R)) :
    (matchingCircleCupSimple a q n hinj).generator =
      Cx.singleMap (MatchingModel.obj P a q).circleCup n := by
  simp only [matchingCircleCupSimple, Cx.singleSimpleLocalHom,
    FoamCat.matchingCircleCupHomEquiv_symm_one]

/-- The generator of `matchingCircleCapSimple` is literally `Cx.singleMap circleCap n`. -/
theorem matchingCircleCapSimple_generator {E : Type} [Fintype E] [DecidableEq E]
    (a : Arc P k E) (q n : ℤ) (hinj : Function.Injective (algebraMap k R)) :
    (matchingCircleCapSimple a q n hinj).generator =
      Cx.singleMap (MatchingModel.obj P a q).circleCap n := by
  simp only [matchingCircleCapSimple, Cx.singleSimpleLocalHom,
    FoamCat.matchingCircleCapHomEquiv_symm_one]

/-- Any composite `cup-hom ≫ cap-hom` on a matching vanishes identically. -/
theorem matchingCircle_cup_comp_cap_zero {E : Type} [Fintype E] [DecidableEq E]
    (a : Arc P k E) (q : ℤ)
    (f : (MatchingModel.obj P a q).shiftBy 1 ⟶ (MatchingModel.obj P a q).circleObject)
    (g : (MatchingModel.obj P a q).circleObject ⟶ (MatchingModel.obj P a q).shiftBy (-1)) :
    f ≫ g = 0 :=
  matching_shift_one_to_neg_one_zero a q (f ≫ g)

/-- On the single-term complex level, composing any cup-line chain map with any cap-line chain
map produces `Cx.zeroMap`. -/
theorem matchingCircle_single_cup_comp_cap_zero {E : Type} [Fintype E] [DecidableEq E]
    (a : Arc P k E) (q n : ℤ)
    (φ : Cx.single ((MatchingModel.obj P a q).shiftBy 1) n ⟶
      Cx.single (MatchingModel.obj P a q).circleObject n)
    (ψ : Cx.single (MatchingModel.obj P a q).circleObject n ⟶
      Cx.single ((MatchingModel.obj P a q).shiftBy (-1)) n) :
    φ ≫ ψ = Cx.zeroMap _ _ := by
  apply Cx.single_entry_ext
  exact matching_shift_one_to_neg_one_zero a q ((φ ≫ ψ).f () ())

end CircleHomCoordinates

/-- Section 2 bundled package unifying `Coefficient`, `IntegralHom`, and `CircleHom` under
`hinj : Function.Injective (algebraMap k R)`. -/
structure IntegralCircleHomPackage (R : Type) [CommRing R] (P : Pigments R) (k : Type)
    [CommRing k] [Algebra k R] [Invertible (2 : R)] where
  /-- Standard antiparallel R2, positive R1, and negative R1 clips evaluate to `+1`
  (`Coefficient`). -/
  reidemeister_one : ∀ s : Bool,
    FoamCat.movieCoefficient () () (fun _ => s) (fun _ => s)
      (FoamCat.RII.antiparallelInclusion (P := P) (k := k) ≫
        FoamCat.RII.antiparallelProjection) = 1 ∧
    FoamCat.movieCoefficient () () (fun _ => s) (fun _ => s)
      (FoamCat.positiveCurlInclusion (P := P) (k := k) ≫
        FoamCat.positiveCurlProjection) = 1 ∧
    FoamCat.movieCoefficient () () (fun _ => s) (fun _ => s)
      (FoamCat.negativeCurlInclusion (P := P) (k := k) ≫
        FoamCat.negativeCurlProjection) = 1
  /-- Integral endomorphism coordinate on `curlStrand.shiftBy q` (`IntegralHom`). -/
  curlStrandEquiv : ∀ q : ℤ,
    ((FoamCat.curlStrand (P := P) (k := k)).shiftBy q ⟶
      (FoamCat.curlStrand (P := P) (k := k)).shiftBy q) ≃ₗ[k] k
  /-- Integral endomorphism coordinate on `swapArcs.shiftBy q` (`IntegralHom`). -/
  swapArcsEquiv : ∀ q : ℤ,
    ((FoamCat.swapArcs (P := P) (k := k)).shiftBy q ⟶
      (FoamCat.swapArcs (P := P) (k := k)).shiftBy q) ≃ₗ[k] k
  /-- Inhabited `CrossinglessCertificateTarget` for `curlStrand` and `swapArcs` (`IntegralHom`). -/
  targets : ∀ q : ℤ,
    FoamCat.CrossinglessCertificateTarget ((FoamCat.curlStrand (P := P) (k := k)).shiftBy q) ∧
    FoamCat.CrossinglessCertificateTarget ((FoamCat.swapArcs (P := P) (k := k)).shiftBy q)
  /-- Integral matching cup/cap `SimpleLocalHom` certificates and exact generators (`CircleHom`). -/
  cupCert : ∀ {E : Type} [Fintype E] [DecidableEq E] (a : Arc P k E) (q n : ℤ),
    Cx.SimpleLocalHom (k := k)
      (Cx.single ((MatchingModel.obj P a q).shiftBy 1) n)
      (Cx.single (MatchingModel.obj P a q).circleObject n)
  /-- Integral matching cap `SimpleLocalHom` certificate (`CircleHom`). -/
  capCert : ∀ {E : Type} [Fintype E] [DecidableEq E] (a : Arc P k E) (q n : ℤ),
    Cx.SimpleLocalHom (k := k)
      (Cx.single (MatchingModel.obj P a q).circleObject n)
      (Cx.single ((MatchingModel.obj P a q).shiftBy (-1)) n)
  /-- Generator normalization for `cupCert` and `capCert` (`CircleHom`). -/
  cupCap_generators : ∀ {E : Type} [Fintype E] [DecidableEq E] (a : Arc P k E) (q n : ℤ),
    (cupCert a q n).generator = Cx.singleMap (MatchingModel.obj P a q).circleCup n ∧
    (capCert a q n).generator = Cx.singleMap (MatchingModel.obj P a q).circleCap n
  /-- Negative-degree vanishing for all matching Hom spaces (`CircleHom`). -/
  negative_vanish : ∀ {E : Type} [Fintype E] [DecidableEq E] (a : Arc P k E) {n m : ℤ},
    m < n → ∀ f : MatchingModel.obj P a n ⟶ MatchingModel.obj P a m, f = 0

/-- Canonical Section 2 integral and circle Hom package under `hinj`. -/
def integralCircleHomPackage {R : Type} [CommRing R] {P : Pigments R} {k : Type}
    [CommRing k] [Algebra k R] [Invertible (2 : R)]
    (hinj : Function.Injective (algebraMap k R)) :
    IntegralCircleHomPackage R P k where
  reidemeister_one := standard_reidemeister_cancellations_one
  curlStrandEquiv q := FoamCat.curlStrandHomEquiv q hinj
  swapArcsEquiv q := FoamCat.swapArcsHomEquiv q hinj
  targets q := ⟨FoamCat.curlStrand_certificate q hinj, FoamCat.swapArcs_certificate q hinj⟩
  cupCert a q n := matchingCircleCupSimple a q n hinj
  capCert a q n := matchingCircleCapSimple a q n hinj
  cupCap_generators a q n :=
    ⟨matchingCircleCupSimple_generator a q n hinj,
     matchingCircleCapSimple_generator a q n hinj⟩
  negative_vanish := by
    intro E _ _ a n m h f
    exact FoamCat.matching_negative_zero a h f

end IntegralCircleHom

/-! ### Section 3: Two-Sided Bent R2 Turnbacks, Pigment-Complete Matrix Tests &
Bent Morse/Curl Endpoints -/

section BentTurnbackMorse

/-! #### 3.1 Two-sided bent R2 turnbacks, admissibility, and common-strand contractions -/

section BentTurnbacks

variable {R : Type} [CommRing R] [Invertible (2 : R)]
  {k : Type} [CommRing k] [Algebra k R] {P : Pigments R}

/-- `Bent.cut b` maps the unique unit boundary point to `b`. -/
theorem bent_cut_apply (b : Bool) : Bent.cut b () = b := rfl

/-- Left-cut bent bigon resolutions retain the left outgoing arc `.inl true`. -/
theorem bent_resolution_out_false (s t : Bool) :
    (Bent.resolution false s t).out () = .inl true :=
  Bent.resolution_out false s t

/-- Right-cut bent bigon resolutions retain the right outgoing arc `.inr true`. -/
theorem bent_resolution_out_true (s t : Bool) :
    (Bent.resolution true s t).out () = .inr true :=
  Bent.resolution_out true s t

/-- Every constant colouring is admissible on every left-cut bent bigon resolution. -/
theorem bent_resolution_left_adm_const (s t c : Bool) :
    (Bent.resolution false s t).Adm (fun _ => c) :=
  (Bent.resolution_left_adm s t (fun _ => c)).mpr ⟨⟨rfl, rfl⟩, rfl⟩

/-- Every constant colouring is admissible on every right-cut bent bigon resolution. -/
theorem bent_resolution_right_adm_const (s t c : Bool) :
    (Bent.resolution true s t).Adm (fun _ => c) :=
  (Bent.resolution_right_adm s t (fun _ => c)).mpr ⟨⟨rfl, rfl⟩, rfl⟩

/-- Every constant colouring is admissible on every bent bigon resolution (either cut). -/
theorem bent_resolution_adm_const (b s t c : Bool) :
    (Bent.resolution b s t).Adm (fun _ => c) := by
  cases b
  · exact bent_resolution_left_adm_const s t c
  · exact bent_resolution_right_adm_const s t c

/-- The left turnback strand `Bent.strand false` is definitionally `FoamCat.curlStrand`. -/
theorem bent_strand_false_eq :
    Bent.strand (P := P) (k := k) false = FoamCat.curlStrand := rfl

/-- On the left cut, `Bent.strandIso false` is the identity isomorphism on `curlStrand`. -/
theorem bent_strandIso_false :
    Bent.strandIso (P := P) (k := k) false = Iso.refl FoamCat.curlStrand := rfl

/-- Explicit shift-`n` isomorphism from `(Bent.strand b).shiftBy n` to
`FoamCat.curlStrand.shiftBy n`. -/
def bentStrandShiftIso (b : Bool) (n : ℤ) :
    (Bent.strand (P := P) (k := k) b).shiftBy n ≅
      (FoamCat.curlStrand (P := P) (k := k)).shiftBy n :=
  (FoamCat.shiftFunctor P k Unit n).mapIso (Bent.strandIso b)

/-- Cross-leaf bridge (`Bent` ↔ `IntegralHom`): every endomorphism of `(Bent.strand b).shiftBy n`
for either turnback cut `b` is a `k`-scalar multiple of `𝟙`. -/
theorem bent_strand_scalar (b : Bool) (n : ℤ)
    (f : (Bent.strand (P := P) (k := k) b).shiftBy n ⟶
      (Bent.strand (P := P) (k := k) b).shiftBy n) :
    ∃ c : k, f = c • 𝟙 ((Bent.strand (P := P) (k := k) b).shiftBy n) :=
  FoamCat.scalar_span_of_iso (bentStrandShiftIso b n).symm (FoamCat.curlStrand_scalar n) f

/-- Cross-leaf bridge (`Bent` ↔ `IntegralHom`): the endomorphism module of
`(Bent.strand b).shiftBy n` is linearly equivalent to `k` for either turnback cut `b`. -/
def bentStrandHomEquiv (b : Bool) (n : ℤ) (hinj : Function.Injective (algebraMap k R)) :
    ((Bent.strand (P := P) (k := k) b).shiftBy n ⟶
      (Bent.strand (P := P) (k := k) b).shiftBy n) ≃ₗ[k] k :=
  FoamCat.identityHomEquiv _ (bent_strand_scalar b n) hinj

/-- Cross-leaf bridge (`Bent` ↔ `Cancellation`/`IntegralHom`): both turnback strand
presentations satisfy `CrossinglessCertificateTarget`. -/
theorem bent_strand_certificate (b : Bool) (q : ℤ)
    (hinj : Function.Injective (algebraMap k R)) :
    FoamCat.CrossinglessCertificateTarget ((Bent.strand (P := P) (k := k) b).shiftBy q) :=
  crossinglessCertificateTarget_of_span _ (bent_strand_scalar b q) hinj

/-- Exact cancellation identity for `Bent.toCommonStrand`: its reduced round trip equals
`𝟙 (Cx.single FoamCat.curlStrand 0)` on the nose. -/
theorem bent_toCommonStrand_roundTrip_eq_id (parallel b : Bool) :
    (Bent.toCommonStrand (P := P) (k := k) parallel b).inv ≫
      ((Bent.toCommonStrand parallel b).hom ≫ (Bent.toCommonStrand parallel b).inv) ≫
      (Bent.toCommonStrand parallel b).hom =
      𝟙 (Cx.single FoamCat.curlStrand 0) :=
  reduced_roundTrip_eq_id (Bent.toCommonStrand parallel b)

/-- `Bent.toCommonStrand` reduces `𝟙` to `𝟙` on the nose. -/
theorem bent_toCommonStrand_inv_hom_eq_id (parallel b : Bool) :
    (Bent.toCommonStrand (P := P) (k := k) parallel b).inv ≫
      (Bent.toCommonStrand parallel b).hom =
      𝟙 (Cx.single FoamCat.curlStrand 0) :=
  Cx.single_homotopic_eq (Bent.toCommonStrand parallel b).inv_hom

/-- Complete `↔` homotopy criterion between any two bent bigons via `Bent.homReduction`. -/
theorem bent_homReduction_homotopic_iff {parallel b parallel' b' : Bool}
    {φ ψ : (Bent.bigon (P := P) (k := k) parallel b).complex ⟶
      (Bent.bigon parallel' b').complex} :
    Cx.Homotopic φ ψ ↔
      (Bent.homReduction parallel b parallel' b').bend φ =
        (Bent.homReduction parallel b parallel' b').bend ψ :=
  (ofHEquivs_homotopic_iff (Bent.toCommonStrand parallel b)
    (Bent.toCommonStrand parallel' b')).trans single_homotopic_iff_eq

end BentTurnbacks

/-! #### 3.2 Pigment-complete matrix tests & single-pigment integral bridge -/

section BentCoefficients

variable {R : Type} [CommRing R] [Invertible (2 : R)]
  {k : Type} [CommRing k] [Algebra k R] {P : Pigments R}

/-- `Bent.strandCoefficient` agrees identically with `FoamCat.singleCoefficient` at the constant
pigment assignment `fun _ => s`. -/
theorem strandCoefficient_eq_singleCoefficient
    (φ : Cx.single (FoamCat.curlStrand (P := P) (k := k)) 0 ⟶
      Cx.single FoamCat.curlStrand 0) (s : Bool) :
    Bent.strandCoefficient φ s =
      FoamCat.singleCoefficient FoamCat.curlStrand (fun _ => s) φ := rfl

/-- `Bent.strandCoefficient` vanishes on `Cx.zeroMap`. -/
theorem strandCoefficient_zero (s : Bool) :
    Bent.strandCoefficient (P := P) (k := k) (Cx.zeroMap _ _) s = 0 := rfl

/-- `Bent.strandCoefficient` evaluates to `1` on `𝟙 (Cx.single FoamCat.curlStrand 0)`. -/
theorem strandCoefficient_id (s : Bool) :
    Bent.strandCoefficient (P := P) (k := k) (𝟙 _) s = 1 :=
  FoamCat.singleCoefficient_id FoamCat.curlStrand (fun _ => s) (fun _ _ => rfl)

/-- `Bent.strandCoefficient` scales by `algebraMap k R c` under `Cx.smulMap c`. -/
theorem strandCoefficient_smul (c : k)
    (φ : Cx.single (FoamCat.curlStrand (P := P) (k := k)) 0 ⟶
      Cx.single FoamCat.curlStrand 0) (s : Bool) :
    Bent.strandCoefficient (Cx.smulMap c φ) s =
      algebraMap k R c * Bent.strandCoefficient φ s :=
  singleCoefficient_smul FoamCat.curlStrand (fun _ => s) c φ

/-- Cross-leaf theorem (`BentCoefficient` ↔ `IntegralHom`): because `curlStrand` endomorphisms
are integrally spanned by `𝟙`, both diagonal pigment entries of every `curlStrand` endomorphism
are unconditionally equal. -/
theorem curlStrand_pigments_equal
    (f : FoamCat.curlStrand (P := P) (k := k) ⟶ FoamCat.curlStrand) (s t : Bool) :
    f.val (fun _ => s) (fun _ => s) = f.val (fun _ => t) (fun _ => t) :=
  identity_span_admissible_entries_eq FoamCat.curlStrand (FoamCat.curlStrand_scalar 0) f
    (fun _ _ => rfl) (fun _ _ => rfl)

/-- Every chain endomorphism of `Cx.single FoamCat.curlStrand 0` has the same `strandCoefficient`
on both pigments `false` and `true`. -/
theorem strandCoefficient_pigment_independent
    (φ : Cx.single (FoamCat.curlStrand (P := P) (k := k)) 0 ⟶
      Cx.single FoamCat.curlStrand 0) (s t : Bool) :
    Bent.strandCoefficient φ s = Bent.strandCoefficient φ t :=
  curlStrand_pigments_equal (φ.f () ()) s t

/-- `Bent.strandCoefficient` is multiplicative under chain-map composition. -/
theorem strandCoefficient_comp
    (φ ψ : Cx.single (FoamCat.curlStrand (P := P) (k := k)) 0 ⟶
      Cx.single FoamCat.curlStrand 0) (s : Bool) :
    Bent.strandCoefficient (φ ≫ ψ) s =
      Bent.strandCoefficient φ s * Bent.strandCoefficient ψ s := by
  let f : FoamCat.curlStrand (P := P) (k := k) ⟶ FoamCat.curlStrand := φ.f () ()
  let g : FoamCat.curlStrand (P := P) (k := k) ⟶ FoamCat.curlStrand := ψ.f () ()
  obtain ⟨c, hc⟩ := FoamCat.curlStrand_scalar 0 f
  obtain ⟨d, hd⟩ := FoamCat.curlStrand_scalar 0 g
  change f = c • 𝟙 FoamCat.curlStrand at hc
  change g = d • 𝟙 FoamCat.curlStrand at hd
  have hcomp : f ≫ g = (c * d) • 𝟙 FoamCat.curlStrand := by
    rw [hc, hd, Linear.smul_comp, Linear.comp_smul, Category.id_comp, ← mul_smul, mul_comm]
  have hval : ∀ (a : k), (a • 𝟙 (FoamCat.curlStrand (P := P) (k := k))).val
      (fun _ => s) (fun _ => s) = algebraMap k R a := fun a => by
    simp only [FoamCat.smul_val, FoamCat.id_val, Matrix.smul_apply, Algebra.smul_def,
      Web.proj_apply_self, Web.chi_pos (show FoamCat.curlStrand.web.Adm (fun _ => s) from
        fun _ _ => rfl), mul_one]
  change (∑ _ : Unit, f ≫ g).val (fun _ => s) (fun _ => s) =
    f.val (fun _ => s) (fun _ => s) * g.val (fun _ => s) (fun _ => s)
  rw [Finset.univ_unique, Finset.sum_singleton, hcomp, hc, hd, hval (c * d), hval c, hval d,
    map_mul]

/-- Cross-leaf theorem (`BentCoefficient` ↔ `IntegralHom`): `Bent.reducedCoefficient` is
automatically independent of the pigment choice `s : Bool`. -/
theorem reducedCoefficient_pigment_independent {parallel b parallel' b' : Bool}
    (φ : (Bent.bigon (P := P) (k := k) parallel b).complex ⟶
      (Bent.bigon parallel' b').complex) (s t : Bool) :
    Bent.reducedCoefficient parallel b parallel' b' φ s =
      Bent.reducedCoefficient parallel b parallel' b' φ t :=
  strandCoefficient_pigment_independent _ s t

/-- Cross-leaf strengthening of `Bent.compare`: equality of `reducedCoefficient` at a SINGLE
pigment `s : Bool` already suffices to prove `Cx.Homotopic φ ψ`. -/
theorem bent_compare_single_pigment {parallel b parallel' b' : Bool} (s : Bool)
    {φ ψ : (Bent.bigon (P := P) (k := k) parallel b).complex ⟶
      (Bent.bigon parallel' b').complex}
    (h : Bent.reducedCoefficient parallel b parallel' b' φ s =
      Bent.reducedCoefficient parallel b parallel' b' ψ s) :
    Cx.Homotopic φ ψ :=
  Bent.compare fun t =>
    (reducedCoefficient_pigment_independent φ t s).trans
      (h.trans (reducedCoefficient_pigment_independent ψ s t))

/-- Single-pigment `↔` homotopy characterization between any two bent R2 endpoints. -/
theorem bent_homotopic_iff_single_pigment {parallel b parallel' b' : Bool} (s : Bool)
    {φ ψ : (Bent.bigon (P := P) (k := k) parallel b).complex ⟶
      (Bent.bigon parallel' b').complex} :
    Cx.Homotopic φ ψ ↔
      Bent.reducedCoefficient parallel b parallel' b' φ s =
        Bent.reducedCoefficient parallel b parallel' b' ψ s :=
  ⟨fun h => Bent.reducedCoefficient_homotopic h s, bent_compare_single_pigment s⟩

/-- Single-pigment identity test on any bent R2 endpoint. -/
theorem bent_compare_identity_single_pigment {parallel b : Bool} (s : Bool)
    {φ : (Bent.bigon (P := P) (k := k) parallel b).complex ⟶
      (Bent.bigon parallel b).complex}
    (h : Bent.reducedCoefficient parallel b parallel b φ s = 1) :
    Cx.Homotopic φ (𝟙 (Bent.bigon parallel b).complex) :=
  bent_compare_single_pigment s (h.trans (Bent.reducedCoefficient_identity parallel b s).symm)

/-- Single-pigment comparison extends through every presented exterior context. -/
theorem bent_compare_inContext_single_pigment {parallel b parallel' b' : Bool} {C : Type}
    (H : DiagramContext P k Unit C) (s : Bool)
    {φ ψ : (Bent.bigon (P := P) (k := k) parallel b).complex ⟶
      (Bent.bigon parallel' b').complex}
    (h : Bent.reducedCoefficient parallel b parallel' b' φ s =
      Bent.reducedCoefficient parallel b parallel' b' ψ s) :
    Cx.Homotopic (H.map φ) (H.map ψ) :=
  H.map_homotopic (bent_compare_single_pigment s h)

/-- `Bent.reducedCoefficient` is multiplicative under composition of bent R2 chain maps. -/
theorem bent_reducedCoefficient_comp {parallel b parallel' b' parallel'' b'' : Bool}
    (φ : (Bent.bigon (P := P) (k := k) parallel b).complex ⟶
      (Bent.bigon parallel' b').complex)
    (ψ : (Bent.bigon (P := P) (k := k) parallel' b').complex ⟶
      (Bent.bigon parallel'' b'').complex) (s : Bool) :
    Bent.reducedCoefficient parallel b parallel'' b'' (φ ≫ ψ) s =
      Bent.reducedCoefficient parallel b parallel' b' φ s *
        Bent.reducedCoefficient parallel' b' parallel'' b'' ψ s := by
  have hcomp := ofHEquivs_bend_comp (Bent.toCommonStrand parallel b)
    (Bent.toCommonStrand parallel' b') (Bent.toCommonStrand parallel'' b'') φ ψ
  have heq : Bent.reducedCoefficient parallel b parallel'' b'' (φ ≫ ψ) s =
      Bent.strandCoefficient
        ((Bent.homReduction parallel b parallel' b').bend φ ≫
          (Bent.homReduction parallel' b' parallel'' b'').bend ψ) s :=
    (Bent.strandCoefficient_homotopic hcomp s).symm
  exact heq.trans (strandCoefficient_comp _ _ s)

/-- `Bent.reducedCoefficient` vanishes on `Cx.zeroMap`. -/
theorem bent_reducedCoefficient_zero (parallel b parallel' b' s : Bool) :
    Bent.reducedCoefficient (P := P) (k := k) parallel b parallel' b' (Cx.zeroMap _ _) s = 0 := by
  change Bent.strandCoefficient
    ((Bent.homReduction parallel b parallel' b').bend (Cx.zeroMap _ _)) s = 0
  rw [Bent.homReduction, ofHEquivs_bend_zero]
  exact strandCoefficient_zero s

/-- `Bent.reducedCoefficient` scales by `algebraMap k R c` under `Cx.smulMap c`. -/
theorem bent_reducedCoefficient_smul {parallel b parallel' b' : Bool} (c : k)
    (φ : (Bent.bigon (P := P) (k := k) parallel b).complex ⟶
      (Bent.bigon parallel' b').complex) (s : Bool) :
    Bent.reducedCoefficient parallel b parallel' b' (Cx.smulMap c φ) s =
      algebraMap k R c * Bent.reducedCoefficient parallel b parallel' b' φ s := by
  change Bent.strandCoefficient
    ((Bent.homReduction parallel b parallel' b').bend (Cx.smulMap c φ)) s = _
  rw [Bent.homReduction, ofHEquivs_bend_smul]
  exact strandCoefficient_smul c _ s

/-- Full `SimpleLocalHom` certificate between ANY two bent R2 bigon complexes, constructed by
transporting `FoamCat.curlStrandSimple` along `Bent.toCommonStrand`. -/
def bentSimpleLocalHom (parallel b parallel' b' : Bool)
    (hinj : Function.Injective (algebraMap k R)) :
    Cx.SimpleLocalHom (k := k)
      (Bent.bigon (P := P) (k := k) parallel b).complex
      (Bent.bigon parallel' b').complex :=
  simpleLocalHomTransportHEquiv (Bent.toCommonStrand parallel b)
    (Bent.toCommonStrand parallel' b') (FoamCat.curlStrandSimple 0 0 hinj)

/-- Exact coefficient bridge: `Bent.reducedCoefficient` is the `algebraMap k R`-image of the
integral `bentSimpleLocalHom` coefficient. -/
theorem bent_reducedCoefficient_eq_algebraMap (parallel b parallel' b' s : Bool)
    (hinj : Function.Injective (algebraMap k R))
    (φ : (Bent.bigon (P := P) (k := k) parallel b).complex ⟶
      (Bent.bigon parallel' b').complex) :
    Bent.reducedCoefficient parallel b parallel' b' φ s =
      algebraMap k R ((bentSimpleLocalHom parallel b parallel' b' hinj).coefficient φ) :=
  FoamCat.identityHomEquiv_entry FoamCat.curlStrand (FoamCat.curlStrand_scalar 0) hinj
    (((Bent.homReduction parallel b parallel' b').bend φ).f () ())
    (fun _ => s) (fun _ _ => rfl)

/-- The integral `bentSimpleLocalHom` coefficient of `𝟙 (Bent.bigon parallel b).complex` is `1`. -/
theorem bentSimpleLocalHom_coefficient_id (parallel b : Bool)
    (hinj : Function.Injective (algebraMap k R)) :
    (bentSimpleLocalHom (P := P) (k := k) parallel b parallel b hinj).coefficient (𝟙 _) = 1 := by
  apply hinj
  rw [← bent_reducedCoefficient_eq_algebraMap parallel b parallel b false hinj (𝟙 _),
    Bent.reducedCoefficient_identity parallel b false, map_one]

end BentCoefficients

/-! #### 3.3 Bent Morse closures, closed R1 curls, and turned saddles -/

section BentMorseEndpoints

variable {R : Type} [CommRing R] [Invertible (2 : R)]
  {k : Type} [CommRing k] [Algebra k R] {P : Pigments R}

/-- Positive closed R1 curls carry quantum shift `+1`. -/
theorem curlShift_true : BentMorse.curlShift true = 1 := rfl

/-- Negative closed R1 curls carry quantum shift `-1`. -/
theorem curlShift_false : BentMorse.curlShift false = -1 := rfl

/-- Positive and negative closed R1 curls carry distinct quantum shifts. -/
theorem curlShift_ne : BentMorse.curlShift true ≠ BentMorse.curlShift false := by decide

/-- Direct cylinder isomorphism from `dividedCircle.shiftBy n` to `bareCircle n`. -/
def dividedToBareIso (n : ℤ) :
    (BentMorse.dividedCircle (P := P) (k := k)).shiftBy n ≅ BentMorse.bareCircle n :=
  (BentMorse.dividedCircleIso n).symm.trans (BentMorse.bareCircleIso n)

/-- Direct cylinder isomorphism from `circle.circleObject.shiftBy n` to `barePair n`. -/
def circleObjectToBarePairIso (n : ℤ) :
    (BentMorse.circle (P := P) (k := k)).circleObject.shiftBy n ≅ BentMorse.barePair n :=
  (BentMorse.circlePairIso n).trans (BentMorse.barePairIso n)

/-- Round trip of `BentMorse.closedCurlEquiv` reduces to `𝟙` on the nose. -/
theorem closedCurlEquiv_roundTrip_eq_id (positive : Bool) :
    (BentMorse.closedCurlEquiv (P := P) (k := k) positive).inv ≫
      ((BentMorse.closedCurlEquiv positive).hom ≫
        (BentMorse.closedCurlEquiv positive).inv) ≫
      (BentMorse.closedCurlEquiv positive).hom =
      𝟙 (Cx.single (BentMorse.circle.shiftBy (BentMorse.curlShift positive)) 0) :=
  reduced_roundTrip_eq_id (BentMorse.closedCurlEquiv positive)

/-- Round trip of `BentMorse.closedCurlToBare` reduces to `𝟙 (Cx.single (bareCircle _) 0)` on
the nose. -/
theorem closedCurlToBare_roundTrip_eq_id (positive : Bool) :
    (BentMorse.closedCurlToBare (P := P) (k := k) positive).inv ≫
      ((BentMorse.closedCurlToBare positive).hom ≫
        (BentMorse.closedCurlToBare positive).inv) ≫
      (BentMorse.closedCurlToBare positive).hom =
      𝟙 (Cx.single (BentMorse.bareCircle (BentMorse.curlShift positive)) 0) :=
  reduced_roundTrip_eq_id (BentMorse.closedCurlToBare positive)

/-- Both constant-pigment diagonal entries of the `closedCurlToBare` inverse cancellation are
literally `+1`. -/
theorem closedCurlToBare_coefficient (positive s : Bool) :
    FoamCat.movieCoefficient () () (fun _ => s) (fun _ => s)
      ((BentMorse.closedCurlToBare (P := P) (k := k) positive).inv ≫
        (BentMorse.closedCurlToBare positive).hom) = 1 :=
  (FoamCat.movieCoefficient_homotopic (BentMorse.closedCurlToBare positive).inv_hom () ()
    (fun _ => s) (fun _ => s) (fun _ => rfl) (fun _ => rfl)).trans
    (FoamCat.movieCoefficient_identity (BentMorse.bareCircle (BentMorse.curlShift positive)) 0 _
      (fun _ _ => rfl))

/-- Complete `↔` homotopy criterion on `closedCurl positive` via `closedCurlToBare`. -/
theorem closedCurl_homotopic_iff_bare (positive : Bool)
    {φ ψ : BentMorse.closedCurl (P := P) (k := k) positive ⟶
      BentMorse.closedCurl positive} :
    Cx.Homotopic φ ψ ↔
      (BentMorse.closedCurlToBare positive).inv ≫ φ ≫
          (BentMorse.closedCurlToBare positive).hom =
        (BentMorse.closedCurlToBare positive).inv ≫ ψ ≫
          (BentMorse.closedCurlToBare positive).hom :=
  (ofHEquivs_homotopic_iff (BentMorse.closedCurlToBare positive)
    (BentMorse.closedCurlToBare positive)).trans single_homotopic_iff_eq

/-- Composing the bare-core positive R1 inclusion cup with the bare-core negative R1 projection
cap yields zero (by `FoamCat.circleCup_cap`). -/
theorem positiveInclusion_comp_negativeProjection_zero :
    ((BentMorse.dividedCircleIso (P := P) (k := k) 1).hom ≫
      (FoamCat.reindex (BentMorse.noCuts Unit)).map FoamCat.positiveCurlInclusionFoam ≫
      (FoamCat.reindex (BentMorse.noCuts Unit)).map (eqToHom FoamCat.posCurl_last) ≫
      (BentMorse.circlePairIso 0).inv) ≫
    ((BentMorse.circlePairIso 0).hom ≫
      (FoamCat.reindex (BentMorse.noCuts Unit)).map FoamCat.negativeCurlProjectionFoam ≫
      (BentMorse.dividedCircleIso (-1)).inv) = 0 := by
  rw [BentMorse.positiveInclusion_cup, BentMorse.negativeProjection_cap]
  exact BentMorse.circle.circleCup_cap

/-- Single-term chain-map lift of the closed positive R1 inclusion cup dictionary. -/
theorem positiveInclusion_cup_singleMap :
    Cx.singleMap
      ((BentMorse.dividedCircleIso (P := P) (k := k) 1).hom ≫
        (FoamCat.reindex (BentMorse.noCuts Unit)).map FoamCat.positiveCurlInclusionFoam ≫
        (FoamCat.reindex (BentMorse.noCuts Unit)).map (eqToHom FoamCat.posCurl_last) ≫
        (BentMorse.circlePairIso 0).inv) 0 =
      Cx.singleMap BentMorse.circle.circleCup 0 :=
  congrArg (fun f => Cx.singleMap f 0) BentMorse.positiveInclusion_cup

/-- Single-term chain-map lift of the closed negative R1 projection cap dictionary. -/
theorem negativeProjection_cap_singleMap :
    Cx.singleMap
      ((BentMorse.circlePairIso (P := P) (k := k) 0).hom ≫
        (FoamCat.reindex (BentMorse.noCuts Unit)).map FoamCat.negativeCurlProjectionFoam ≫
        (BentMorse.dividedCircleIso (-1)).inv) 0 =
      Cx.singleMap BentMorse.circle.circleCap 0 :=
  congrArg (fun f => Cx.singleMap f 0) BentMorse.negativeProjection_cap

/-- The split-saddle source `BentMorse.saddleSource true b` is definitionally `Bent.strand b`. -/
theorem saddleSource_true_eq_bentStrand (b : Bool) :
    BentMorse.saddleSource (P := P) (k := k) true b = Bent.strand b := rfl

/-- The merge-saddle target `BentMorse.saddleTarget false b` equals `(Bent.strand b).shiftBy 1`. -/
theorem saddleTarget_false_eq_bentStrand_shift (b : Bool) :
    BentMorse.saddleTarget (P := P) (k := k) false b = (Bent.strand b).shiftBy 1 :=
  BentMorse.saddleTarget_eq false b

/-- For `split = true`, `BentMorse.saddleSourceIso true b` is definitionally `Bent.strandIso b`. -/
theorem saddleSourceIso_true_eq_strandIso (b : Bool) :
    BentMorse.saddleSourceIso (P := P) (k := k) true b = Bent.strandIso b := rfl

/-- Recover `BentMorse.saddle split b` from `BentMorse.commonSaddle split b` by conjugating with
the source and target cylinders. -/
theorem saddle_eq_from_commonSaddle (split b : Bool) :
    (BentMorse.saddleSourceIso (P := P) (k := k) split b).hom ≫
      BentMorse.commonSaddle split b ≫
      (BentMorse.saddleTargetIso split b).inv =
      BentMorse.saddle split b := by
  simp only [BentMorse.commonSaddle, Category.assoc, Iso.hom_inv_id_assoc,
    Iso.hom_inv_id, Category.comp_id]

/-- The unique matrix entry of `BentMorse.saddleMap` is literally `BentMorse.saddle`. -/
theorem saddleMap_entry (split b : Bool) :
    (BentMorse.saddleMap (P := P) (k := k) split b).f () () =
      BentMorse.saddle split b := rfl

/-- `BentMorse.closedSaddle` is the `noCuts`-reindexed image of `BentMorse.saddle`. -/
theorem closedSaddle_def (split b : Bool) :
    BentMorse.closedSaddle (P := P) (k := k) split b =
      (FoamCat.reindex (BentMorse.noCuts Unit)).map (BentMorse.saddle split b) := rfl

end BentMorseEndpoints

/-- Section 3 bundled package unifying `Bent`, `BentCoefficient`, and `BentMorse` with the
integral single-pigment bridge from Section 2. -/
structure BentTurnbackMorsePackage (R : Type) [CommRing R] (P : Pigments R) (k : Type)
    [CommRing k] [Algebra k R] [Invertible (2 : R)] where
  /-- Common-strand contractions for all four bent R2 endpoints (`Bent`). -/
  contraction : ∀ parallel b : Bool,
    Cx.HEquiv (Bent.bigon (P := P) (k := k) parallel b).complex
      (Cx.single FoamCat.curlStrand 0)
  /-- Full integral `SimpleLocalHom` certificates between any two bent R2 endpoints
  (`Bent` + `IntegralHom`). -/
  bentCert : ∀ parallel b parallel' b' : Bool,
    Cx.SimpleLocalHom (k := k)
      (Bent.bigon (P := P) (k := k) parallel b).complex
      (Bent.bigon parallel' b').complex
  /-- Single-pigment `↔` homotopy criterion on all four bent bigon endpoints
  (`BentCoefficient` + `IntegralHom`). -/
  singlePigment_iff : ∀ {parallel b parallel' b' : Bool} (s : Bool)
    {φ ψ : (Bent.bigon (P := P) (k := k) parallel b).complex ⟶
      (Bent.bigon parallel' b').complex},
    Cx.Homotopic φ ψ ↔
      Bent.reducedCoefficient parallel b parallel' b' φ s =
        Bent.reducedCoefficient parallel b parallel' b' ψ s
  /-- Both pigment coefficients of the bent round-trip cancellation equal `+1` (`Bent`). -/
  bent_cancel_one : ∀ parallel b s : Bool,
    FoamCat.movieCoefficient () () (fun _ => s) (fun _ => s)
      ((contraction parallel b).inv ≫ (contraction parallel b).hom) = 1
  /-- Closed R1 contractions to bare circles (`BentMorse`). -/
  closedCurlBare : ∀ positive : Bool,
    Cx.HEquiv (BentMorse.closedCurl (P := P) (k := k) positive)
      (Cx.single (BentMorse.bareCircle (BentMorse.curlShift positive)) 0)
  /-- Closed R1 round-trip cancellation coefficients equal `+1` (`BentMorse`). -/
  closedCurl_one : ∀ positive s : Bool,
    FoamCat.movieCoefficient () () (fun _ => s) (fun _ => s)
      ((closedCurlBare positive).inv ≫ (closedCurlBare positive).hom) = 1
  /-- Closed positive R1 cup and negative R1 cap dictionary (`BentMorse`). -/
  cupCap_dict :
    ((BentMorse.dividedCircleIso (P := P) (k := k) 1).hom ≫
      (FoamCat.reindex (BentMorse.noCuts Unit)).map FoamCat.positiveCurlInclusionFoam ≫
      (FoamCat.reindex (BentMorse.noCuts Unit)).map (eqToHom FoamCat.posCurl_last) ≫
      (BentMorse.circlePairIso 0).inv = BentMorse.circle.circleCup) ∧
    ((BentMorse.circlePairIso (P := P) (k := k) 0).hom ≫
      (FoamCat.reindex (BentMorse.noCuts Unit)).map FoamCat.negativeCurlProjectionFoam ≫
      (BentMorse.dividedCircleIso (-1)).inv = BentMorse.circle.circleCap)

/-- Canonical Section 3 bent turnback and Morse package under `hinj`. -/
def bentTurnbackMorsePackage {R : Type} [CommRing R] {P : Pigments R} {k : Type}
    [CommRing k] [Algebra k R] [Invertible (2 : R)]
    (hinj : Function.Injective (algebraMap k R)) :
    BentTurnbackMorsePackage R P k where
  contraction := Bent.toCommonStrand
  bentCert parallel b parallel' b' := bentSimpleLocalHom parallel b parallel' b' hinj
  singlePigment_iff := fun s => bent_homotopic_iff_single_pigment s
  bent_cancel_one := Bent.cancellation_coefficient
  closedCurlBare := BentMorse.closedCurlToBare
  closedCurl_one := closedCurlToBare_coefficient
  cupCap_dict := ⟨BentMorse.positiveInclusion_cup, BentMorse.negativeProjection_cap⟩

end BentTurnbackMorse

/-! ### Section 4: Carter–Saito MM14 Circle-Bearing Placements, Planar Cut Cylinders &
Signed Saddle Differentials -/

section MM14PlanarCylinder

/-! #### 4.1 MM14 circle-bearing placements, down/up movies, and integral coordinates -/

section MM14Movies

variable {R : Type} [CommRing R] [Invertible (2 : R)]
  {k : Type} [CommRing k] [Algebra k R] {P : Pigments R}

/-- Cross-leaf bridge (`MM14` ↔ `BentMorse`): the MM14 circle-bearing survivor is identical to
the merge-saddle source `BentMorse.saddleSource false b`. -/
theorem mm14_survivor_eq_saddleSource (b : Bool) :
    MovieMove.MM14.survivor (P := P) (k := k) b = BentMorse.saddleSource false b :=
  MovieMove.MM14.survivor_eq b

omit [Invertible (2 : R)] [CommRing k] [Algebra k R] in
/-- Exact matching-model identification of `MM14.birthSource`. -/
theorem mm14_birthSource_eq_matching :
    MovieMove.MM14.birthSource (P := P) (k := k) =
      (MatchingModel.obj P (⟨1⟩ : Arc P k Unit) 0).shiftBy 1 := rfl

omit [Invertible (2 : R)] [CommRing k] [Algebra k R] in
/-- Exact matching-model identification of `MM14.deathTarget`. -/
theorem mm14_deathTarget_eq_matching :
    MovieMove.MM14.deathTarget (P := P) (k := k) =
      (MatchingModel.obj P (⟨1⟩ : Arc P k Unit) 0).shiftBy (-1) := rfl

/-- Exact evaluation formula for `MM14.down`. -/
theorem mm14_down_map_eq (parallel b : Bool) :
    (MovieMove.MM14.down (P := P) (k := k) parallel b).map MovieMove.MM14.Event.map =
      Cx.singleMap FoamCat.curlCore.circleCup 0 ≫
        (MovieMove.MM14.toCircle parallel b).inv := rfl

/-- Exact evaluation formula for `MM14.up`. -/
theorem mm14_up_map_eq (parallel b : Bool) :
    (MovieMove.MM14.up (P := P) (k := k) parallel b).map MovieMove.MM14.Event.map =
      (MovieMove.MM14.toCircle parallel b).hom ≫
        Cx.singleMap FoamCat.curlCore.circleCap 0 := rfl

/-- Cross-leaf theorem (`MM14` ↔ `CircleHom` ↔ `ZeroHom`): composing `MM14.down` followed by
`MM14.up` yields literally `Cx.zeroMap` (the cup-then-cap composite vanishes by negative-degree
matching vanishing). -/
theorem mm14_down_comp_up_eq_zero (parallel b : Bool) :
    (MovieMove.MM14.down (P := P) (k := k) parallel b).map MovieMove.MM14.Event.map ≫
      (MovieMove.MM14.up parallel b).map MovieMove.MM14.Event.map =
      Cx.zeroMap _ _ := by
  apply Cx.single_entry_ext
  exact matching_shift_one_to_neg_one_zero (⟨1⟩ : Arc P k Unit) 0 _

/-- The concatenated `down`-then-`up` MM14 movie evaluates to `Cx.zeroMap`. -/
theorem mm14_down_then_up_map_eq_zero (parallel b : Bool) :
    ((MovieMove.MM14.down (P := P) (k := k) parallel b).then
      (MovieMove.MM14.up parallel b)).map MovieMove.MM14.Event.map =
      Cx.zeroMap _ _ :=
  mm14_down_comp_up_eq_zero parallel b

/-- Even across the opposite cut via `endpointComparison`, `down false ≫ endpointComparison ≫
up true` vanishes identically. -/
theorem mm14_down_endpoint_up_eq_zero (parallel : Bool) :
    (MovieMove.MM14.down (P := P) (k := k) parallel false).map MovieMove.MM14.Event.map ≫
      (MovieMove.MM14.endpointComparison parallel).hom ≫
      (MovieMove.MM14.up parallel true).map MovieMove.MM14.Event.map =
      Cx.zeroMap _ _ := by
  rw [MovieMove.MM14.up_endpointComparison]
  exact mm14_down_comp_up_eq_zero parallel false

/-- General faithful `k`-linear downward MM14 cup Hom coordinate (generalizing
`MM14.downIntegralCoordinate` from `ℤ` to any faithful `k → R`). -/
def mm14DownCoordinate (hinj : Function.Injective (algebraMap k R)) :
    MovieMove.MM14.DownHomCoordinate (P := P) (k := k) :=
  FoamCat.matchingCircleCupHomEquiv (⟨1⟩ : Arc P k Unit) 0 hinj

/-- General faithful `k`-linear upward MM14 cap Hom coordinate (generalizing
`MM14.upIntegralCoordinate` from `ℤ` to any faithful `k → R`). -/
def mm14UpCoordinate (hinj : Function.Injective (algebraMap k R)) :
    MovieMove.MM14.UpHomCoordinate (P := P) (k := k) :=
  FoamCat.matchingCircleCapHomEquiv (⟨1⟩ : Arc P k Unit) 0 hinj

/-- Single-term `SimpleLocalHom` certificate for the downward MM14 cup line over any faithful
`k → R`. -/
def mm14DownSimple (hinj : Function.Injective (algebraMap k R)) :
    Cx.SimpleLocalHom (k := k)
      (Cx.single (MovieMove.MM14.birthSource (P := P) (k := k)) 0)
      (Cx.single FoamCat.curlCore.circleObject 0) :=
  Cx.singleSimpleLocalHom 0 (mm14DownCoordinate hinj)

/-- Single-term `SimpleLocalHom` certificate for the upward MM14 cap line over any faithful
`k → R`. -/
def mm14UpSimple (hinj : Function.Injective (algebraMap k R)) :
    Cx.SimpleLocalHom (k := k)
      (Cx.single (FoamCat.curlCore (P := P) (k := k)).circleObject 0)
      (Cx.single MovieMove.MM14.deathTarget 0) :=
  Cx.singleSimpleLocalHom 0 (mm14UpCoordinate hinj)

/-- Over any faithful `k → R`, the downward MM14 clip has normalized cup coordinate `+1`. -/
theorem mm14_down_coordinate_one_faithful (hinj : Function.Injective (algebraMap k R))
    (parallel b : Bool) :
    (mm14DownSimple (P := P) (k := k) hinj).coefficient
      ((MovieMove.MM14.downReduction parallel b).bend
        ((MovieMove.MM14.down parallel b).map MovieMove.MM14.Event.map)) = 1 :=
  MovieMove.MM14.down_coordinate_one parallel b (mm14DownCoordinate hinj)
    (matchingCircleCupHomEquiv_cup (⟨1⟩ : Arc P k Unit) 0 hinj)

/-- Over any faithful `k → R`, the upward MM14 clip has normalized cap coordinate `+1`. -/
theorem mm14_up_coordinate_one_faithful (hinj : Function.Injective (algebraMap k R))
    (parallel b : Bool) :
    (mm14UpSimple (P := P) (k := k) hinj).coefficient
      ((MovieMove.MM14.upReduction parallel b).bend
        ((MovieMove.MM14.up parallel b).map MovieMove.MM14.Event.map)) = 1 :=
  MovieMove.MM14.up_coordinate_one parallel b (mm14UpCoordinate hinj)
    (matchingCircleCapHomEquiv_cap (⟨1⟩ : Arc P k Unit) 0 hinj)

/-- Complete `↔` homotopy criterion for identifying any chain map with `MM14.down` via its
faithful cup coordinate. -/
theorem mm14_down_homotopic_iff (hinj : Function.Injective (algebraMap k R))
    (parallel b : Bool)
    (φ : (Diagram.flat (MovieMove.MM14.birthSource (P := P) (k := k))).complex ⟶
      (MovieMove.MM14.bigon parallel b).complex) :
    Cx.Homotopic φ ((MovieMove.MM14.down parallel b).map MovieMove.MM14.Event.map) ↔
      (mm14DownSimple hinj).coefficient ((MovieMove.MM14.downReduction parallel b).bend φ) = 1 := by
  have h := ofHEquivs_simple_homotopic_iff (Cx.HEquiv.refl _)
    (MovieMove.MM14.toCircle parallel b) (mm14DownSimple hinj)
    (φ := φ) (ψ := (MovieMove.MM14.down parallel b).map MovieMove.MM14.Event.map)
  change Cx.Homotopic φ ((MovieMove.MM14.down parallel b).map MovieMove.MM14.Event.map) ↔
    (mm14DownSimple hinj).coefficient ((MovieMove.MM14.downReduction parallel b).bend φ) =
      (mm14DownSimple hinj).coefficient ((MovieMove.MM14.downReduction parallel b).bend
        ((MovieMove.MM14.down parallel b).map MovieMove.MM14.Event.map)) at h
  rw [mm14_down_coordinate_one_faithful hinj parallel b] at h
  exact h

/-- Complete `↔` homotopy criterion for identifying any chain map with `MM14.up` via its
faithful cap coordinate. -/
theorem mm14_up_homotopic_iff (hinj : Function.Injective (algebraMap k R))
    (parallel b : Bool)
    (φ : (MovieMove.MM14.bigon (P := P) (k := k) parallel b).complex ⟶
      (Diagram.flat MovieMove.MM14.deathTarget).complex) :
    Cx.Homotopic φ ((MovieMove.MM14.up parallel b).map MovieMove.MM14.Event.map) ↔
      (mm14UpSimple hinj).coefficient ((MovieMove.MM14.upReduction parallel b).bend φ) = 1 := by
  have h := ofHEquivs_simple_homotopic_iff (MovieMove.MM14.toCircle parallel b)
    (Cx.HEquiv.refl _) (mm14UpSimple hinj)
    (φ := φ) (ψ := (MovieMove.MM14.up parallel b).map MovieMove.MM14.Event.map)
  change Cx.Homotopic φ ((MovieMove.MM14.up parallel b).map MovieMove.MM14.Event.map) ↔
    (mm14UpSimple hinj).coefficient ((MovieMove.MM14.upReduction parallel b).bend φ) =
      (mm14UpSimple hinj).coefficient ((MovieMove.MM14.upReduction parallel b).bend
        ((MovieMove.MM14.up parallel b).map MovieMove.MM14.Event.map)) at h
  rw [mm14_up_coordinate_one_faithful hinj parallel b] at h
  exact h

/-- Context extension for any downward MM14 clip comparison with cup coordinate `1`. -/
theorem mm14_down_inContext_homotopic {C : Type} (H : DiagramContext P k Unit C)
    (hinj : Function.Injective (algebraMap k R)) (parallel b : Bool)
    (φ : (Diagram.flat (MovieMove.MM14.birthSource (P := P) (k := k))).complex ⟶
      (MovieMove.MM14.bigon parallel b).complex)
    (hφ : (mm14DownSimple hinj).coefficient
      ((MovieMove.MM14.downReduction parallel b).bend φ) = 1) :
    Cx.Homotopic (H.map φ)
      (H.map ((MovieMove.MM14.down parallel b).map MovieMove.MM14.Event.map)) :=
  movie_comparison_in_context H (MovieMove.MM14.downReduction parallel b)
    (mm14DownSimple hinj) hφ (mm14_down_coordinate_one_faithful hinj parallel b)

/-- Context extension for any upward MM14 clip comparison with cap coordinate `1`. -/
theorem mm14_up_inContext_homotopic {C : Type} (H : DiagramContext P k Unit C)
    (hinj : Function.Injective (algebraMap k R)) (parallel b : Bool)
    (φ : (MovieMove.MM14.bigon (P := P) (k := k) parallel b).complex ⟶
      (Diagram.flat MovieMove.MM14.deathTarget).complex)
    (hφ : (mm14UpSimple hinj).coefficient
      ((MovieMove.MM14.upReduction parallel b).bend φ) = 1) :
    Cx.Homotopic (H.map φ)
      (H.map ((MovieMove.MM14.up parallel b).map MovieMove.MM14.Event.map)) :=
  movie_comparison_in_context H (MovieMove.MM14.upReduction parallel b)
    (mm14UpSimple hinj) hφ (mm14_up_coordinate_one_faithful hinj parallel b)

/-- Reverse-direction intertwining of `MM14.down` with `(endpointComparison parallel).inv`. -/
theorem mm14_down_endpointComparison_inv (parallel : Bool) :
    (MovieMove.MM14.down (P := P) (k := k) parallel true).map MovieMove.MM14.Event.map ≫
      (MovieMove.MM14.endpointComparison parallel).inv =
      (MovieMove.MM14.down parallel false).map MovieMove.MM14.Event.map := by
  change (MovieMove.MM14.down (P := P) (k := k) parallel true).map MovieMove.MM14.Event.map ≫
    ((MovieMove.MM14.toCircle parallel true).hom ≫
      (MovieMove.MM14.toCircle parallel false).inv) =
    Cx.singleMap FoamCat.curlCore.circleCup 0 ≫ (MovieMove.MM14.toCircle parallel false).inv
  rw [← Category.assoc, MovieMove.MM14.reduced_down]

/-- Reverse-direction intertwining of `MM14.up` with `(endpointComparison parallel).inv`. -/
theorem mm14_up_endpointComparison_inv (parallel : Bool) :
    (MovieMove.MM14.endpointComparison (P := P) (k := k) parallel).inv ≫
      (MovieMove.MM14.up parallel false).map MovieMove.MM14.Event.map =
      (MovieMove.MM14.up parallel true).map MovieMove.MM14.Event.map := by
  change ((MovieMove.MM14.toCircle (P := P) (k := k) parallel true).hom ≫
    (MovieMove.MM14.toCircle parallel false).inv) ≫
    (MovieMove.MM14.up parallel false).map MovieMove.MM14.Event.map =
    (MovieMove.MM14.toCircle parallel true).hom ≫ Cx.singleMap FoamCat.curlCore.circleCap 0
  rw [Category.assoc, MovieMove.MM14.reduced_up]

/-- Characteristic-zero integral `↔` homotopy criterion for `MM14.down` using
`MM14.downIntegralCoordinate`. -/
theorem mm14_down_integral_homotopic_iff [CharZero R] (parallel b : Bool)
    (φ : (Diagram.flat (MovieMove.MM14.birthSource (P := P) (k := ℤ))).complex ⟶
      (MovieMove.MM14.bigon parallel b).complex) :
    Cx.Homotopic φ ((MovieMove.MM14.down parallel b).map MovieMove.MM14.Event.map) ↔
      (Cx.singleSimpleLocalHom 0 (MovieMove.MM14.downIntegralCoordinate (P := P))).coefficient
        ((MovieMove.MM14.downReduction parallel b).bend φ) = 1 :=
  mm14_down_homotopic_iff Int.cast_injective parallel b φ

/-- Characteristic-zero integral `↔` homotopy criterion for `MM14.up` using
`MM14.upIntegralCoordinate`. -/
theorem mm14_up_integral_homotopic_iff [CharZero R] (parallel b : Bool)
    (φ : (MovieMove.MM14.bigon (P := P) (k := ℤ) parallel b).complex ⟶
      (Diagram.flat MovieMove.MM14.deathTarget).complex) :
    Cx.Homotopic φ ((MovieMove.MM14.up parallel b).map MovieMove.MM14.Event.map) ↔
      (Cx.singleSimpleLocalHom 0 (MovieMove.MM14.upIntegralCoordinate (P := P))).coefficient
        ((MovieMove.MM14.upReduction parallel b).bend φ) = 1 :=
  mm14_up_homotopic_iff Int.cast_injective parallel b φ

end MM14Movies

/-! #### 4.2 Planar cut exchange permutations, edge colour table & term cylinders -/

section MM14Cylinders

/-- On every smoothing `(s, t)`, `exchangeArcs s t` transports the left retained arc `.inl true`
to the right retained arc `.inr true`. -/
theorem exchangeArcs_retained (s t : Bool) :
    MovieMove.MM14.exchangeArcs s t (.inl true) = .inr true := by
  decide +revert

/-- On the two middle smoothings (`s ≠ t`), `exchangeArcs s t` is an involution. -/
theorem exchangeArcs_sq_of_ne (s t : Bool) (h : s ≠ t) :
    MovieMove.MM14.exchangeArcs s t * MovieMove.MM14.exchangeArcs s t = 1 := by
  decide +revert

/-- On every smoothing `(s, t)`, `exchangeArcs s t` has order dividing `4`. -/
theorem exchangeArcs_pow_four (s t : Bool) :
    (MovieMove.MM14.exchangeArcs s t) ^ 4 = 1 := by
  decide +revert

/-- `exchangeArcs s t` commutes with the closed successor map `closedNext s t`. -/
theorem exchangeArcs_comm_closedNext (s t : Bool) (a : Bool ⊕ Bool) :
    MovieMove.MM14.exchangeArcs s t (MovieMove.MM14.closedNext s t a) =
      MovieMove.MM14.closedNext s t (MovieMove.MM14.exchangeArcs s t a) := by
  decide +revert

/-- Flipping the same crossing smoothing twice returns to the original smoothing pair. -/
theorem changedState_involutive (second s t : Bool) :
    let p := MovieMove.MM14.changedState second s t
    MovieMove.MM14.changedState second p.1 p.2 = (s, t) := by
  decide +revert

/-- The retained outgoing arc of `MM14.closedResolution b s t` is `retainedArc b`. -/
theorem closedResolution_out_eq (b s t : Bool) :
    (MovieMove.MM14.closedResolution b s t).out () = MovieMove.MM14.retainedArc b :=
  Web.bigonResolution_out s t b

/-- Every constant colouring is admissible on every `MM14.closedResolution b s t`. -/
theorem closedResolution_const_adm (b s t c : Bool) :
    (MovieMove.MM14.closedResolution b s t).Adm (fun _ => c) := by
  rw [MovieMove.MM14.closedState_iff]
  intro _ _
  rfl

/-- Constant colourings are fixed by `MM14.exchangedColour`. -/
theorem exchangedColour_const (s t c : Bool) :
    MovieMove.MM14.exchangedColour s t (fun _ => c) = fun _ => c := rfl

/-- `edgeColourTable` extraction: an active edge exists on the left cut iff it exists on the
right cut at the exchanged colouring. -/
theorem edgeState_iff_exchanged (second s t : Bool) (σ : Bool ⊕ Bool → Bool) :
    MovieMove.MM14.EdgeState false second s t σ ↔
      MovieMove.MM14.EdgeState true second s t (MovieMove.MM14.exchangedColour s t σ) :=
  (MovieMove.MM14.edgeColourTable second s t σ).1

/-- `edgeColourTable` extraction: on a nonzero edge, the exchanged colouring is invariant across
the edge and preserves the active saddle colour. -/
theorem edgeState_preserves (second s t : Bool) (σ : Bool ⊕ Bool → Bool)
    (h : MovieMove.MM14.EdgeState false second s t σ) :
    let p := MovieMove.MM14.changedState second s t
    let τ := MovieMove.MM14.exchangedColour s t σ
    MovieMove.MM14.ClosedState false p.1 p.2 σ ∧
      MovieMove.MM14.exchangedColour p.1 p.2 σ = τ ∧
      τ (MovieMove.MM14.activeArc second false) = σ (MovieMove.MM14.activeArc second false) :=
  (MovieMove.MM14.edgeColourTable second s t σ).2 h

/-- Inverse commuting square for `MM14.termCylinder` and `MM14.closedEdge`. -/
theorem termCylinder_inv_square {R : Type} [CommRing R] {P : Pigments R} {k : Type}
    [CommRing k] [Algebra k R] [Invertible (2 : R)]
    (second s t : Bool) (q : ℤ) :
    let p := MovieMove.MM14.changedState second s t
    (MovieMove.MM14.termCylinder (P := P) (k := k) s t q).inv ≫
      MovieMove.MM14.closedEdge false second s t q =
      MovieMove.MM14.closedEdge true second s t q ≫
        (MovieMove.MM14.termCylinder p.1 p.2 (q + 1)).inv := by
  intro p
  have hsq : MovieMove.MM14.closedEdge (P := P) (k := k) false second s t q ≫
      (MovieMove.MM14.termCylinder p.1 p.2 (q + 1)).hom =
      (MovieMove.MM14.termCylinder s t q).hom ≫
        MovieMove.MM14.closedEdge true second s t q :=
    MovieMove.MM14.termCylinder_square (P := P) (k := k) second s t q
  have h := congrArg (fun f => (MovieMove.MM14.termCylinder (P := P) (k := k) s t q).inv ≫
      f ≫ (MovieMove.MM14.termCylinder p.1 p.2 (q + 1)).inv) hsq
  simpa only [Category.assoc, Iso.hom_inv_id, Category.comp_id, Iso.inv_hom_id_assoc] using h

end MM14Cylinders

/-! #### 4.3 Cut cube differentials, `planarCutIso`, survivor action & compression -/

section MM14EndpointsAndDifferentials

variable {R : Type} [CommRing R] [Invertible (2 : R)]
  {k : Type} [CommRing k] [Algebra k R] {P : Pigments R}

/-- `MM14.cutSmoothing parallel` is an involution on `Bool`. -/
theorem cutSmoothing_involutive (parallel a : Bool) :
    MovieMove.MM14.cutSmoothing parallel (MovieMove.MM14.cutSmoothing parallel a) = a := by
  cases parallel <;> cases a <;> rfl

/-- Explicit values of `MM14.cutDegree` on all four cube vertices. -/
theorem cutDegree_values :
    MovieMove.MM14.cutDegree (false, false) = -1 ∧
    MovieMove.MM14.cutDegree (true, false) = 0 ∧
    MovieMove.MM14.cutDegree (false, true) = 0 ∧
    MovieMove.MM14.cutDegree (true, true) = 1 :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Diagonal entries of `MM14.cutDifferential` always vanish. -/
theorem cutDifferential_self_zero (parallel b : Bool) (p : Bool × Bool) :
    MovieMove.MM14.cutDifferential (P := P) (k := k) parallel b p p = 0 :=
  MovieMove.MM14.cutDifferential_zero parallel b p p (by omega)

/-- Both off-diagonal middle-degree entries of `MM14.cutDifferential` vanish. -/
theorem cutDifferential_middle_zero (parallel b : Bool) :
    MovieMove.MM14.cutDifferential (P := P) (k := k) parallel b (true, false) (false, true) = 0 ∧
    MovieMove.MM14.cutDifferential (P := P) (k := k) parallel b (false, true) (true, false) = 0 :=
  ⟨MovieMove.MM14.cutDifferential_zero parallel b (true, false) (false, true) (by decide),
   MovieMove.MM14.cutDifferential_zero parallel b (false, true) (true, false) (by decide)⟩

/-- Full lattice-level commuting square between `MM14.cutDifferential` and `MM14.termCylinder`
for every alignment and every pair of cube vertices `(p, q)`. -/
theorem cutDifferential_termCylinder_square (parallel : Bool) (p q : Bool × Bool) :
    MovieMove.MM14.cutDifferential (P := P) (k := k) parallel false p q ≫
      (MovieMove.MM14.termCylinder
        (MovieMove.MM14.cutSmoothing parallel q.1)
        (MovieMove.MM14.cutSmoothing parallel q.2)
        (MovieMove.MM14.cutDegree q)).hom =
    (MovieMove.MM14.termCylinder
        (MovieMove.MM14.cutSmoothing parallel p.1)
        (MovieMove.MM14.cutSmoothing parallel p.2)
        (MovieMove.MM14.cutDegree p)).hom ≫
      MovieMove.MM14.cutDifferential parallel true p q := by
  apply FoamCat.hom_ext
  rw [FoamCat.comp_val, FoamCat.comp_val,
    MovieMove.MM14.cutDifferential_eq, MovieMove.MM14.cutDifferential_eq,
    MovieMove.MM14.termCylinder_val, MovieMove.MM14.termCylinder_val]
  exact MovieMove.MM14.cutDifferentialMatrix_square (P := P) parallel p q

/-- Exact value `+1` of the survivor term cylinder on the exchanged boundary coordinates. -/
theorem survivorCylinder_apply_self (σ : Bool → Bool) :
    (MovieMove.MM14.termCylinder (P := P) (k := k) false true 0).hom.val
      (FoamCat.RII.expandC σ) (FoamCat.RII.expandC (σ ∘ swap false true)) = 1 := by
  rw [MovieMove.MM14.survivorCylinder_apply]
  exact Web.chi_pos rfl

/-- `MM14.planarCutIso` induces an explicit homotopy equivalence between the two MM14 cut
endpoints. -/
def planarCutHEquiv (parallel : Bool) :
    Cx.HEquiv (MovieMove.MM14.bigon (P := P) (k := k) parallel false).complex
      (MovieMove.MM14.bigon parallel true).complex :=
  Cx.HEquiv.ofIso (MovieMove.MM14.planarCutIso parallel)

/-- `MM14.compressEndpoint` is homotopy-invariant (in fact, detects homotopy classes on the
nose). -/
theorem compressEndpoint_homotopic (parallel : Bool)
    {φ ψ : (MovieMove.MM14.bigon (P := P) (k := k) parallel false).complex ⟶
      (MovieMove.MM14.bigon parallel true).complex}
    (h : Cx.Homotopic φ ψ) :
    MovieMove.MM14.compressEndpoint parallel φ =
      MovieMove.MM14.compressEndpoint parallel ψ :=
  Cx.single_homotopic_eq
    ((h.comp_left (MovieMove.MM14.toCircle parallel true).hom).comp_right
      (MovieMove.MM14.toCircle parallel false).inv)

/-- Complete `↔` homotopy criterion between any two maps of MM14 cut endpoints via
`MM14.compressEndpoint`. -/
theorem compressEndpoint_homotopic_iff (parallel : Bool)
    {φ ψ : (MovieMove.MM14.bigon (P := P) (k := k) parallel false).complex ⟶
      (MovieMove.MM14.bigon parallel true).complex} :
    Cx.Homotopic φ ψ ↔
      MovieMove.MM14.compressEndpoint parallel φ =
        MovieMove.MM14.compressEndpoint parallel ψ :=
  (ofHEquivs_homotopic_iff (MovieMove.MM14.toCircle parallel false)
    (MovieMove.MM14.toCircle parallel true)).trans single_homotopic_iff_eq

/-- `MM14.compressEndpoint` sends `(MM14.endpointComparison parallel).hom` to `𝟙 _` on the
nose. -/
theorem compressEndpoint_endpointComparison (parallel : Bool) :
    MovieMove.MM14.compressEndpoint parallel
      (MovieMove.MM14.endpointComparison (P := P) (k := k) parallel).hom =
      𝟙 (Cx.single FoamCat.curlCore.circleObject 0) := by
  apply Cx.single_homotopic_eq
  change Cx.Homotopic
    ((MovieMove.MM14.toCircle parallel false).inv ≫
      ((MovieMove.MM14.toCircle parallel false).hom ≫
        (MovieMove.MM14.toCircle parallel true).inv) ≫
      (MovieMove.MM14.toCircle parallel true).hom)
    (𝟙 _)
  simpa only [Category.assoc, Category.id_comp] using
    ((MovieMove.MM14.toCircle parallel false).inv_hom.comp_left
        ((MovieMove.MM14.toCircle parallel true).inv ≫
          (MovieMove.MM14.toCircle parallel true).hom)).trans
      (by simpa only [Category.id_comp] using (MovieMove.MM14.toCircle parallel true).inv_hom)

/-- Complete `↔` characterization: a cut map `φ` is homotopic to `(endpointComparison).hom` iff
`compressEndpoint parallel φ = 𝟙 _`. -/
theorem homotopic_endpointComparison_iff_compress (parallel : Bool)
    (φ : (MovieMove.MM14.bigon (P := P) (k := k) parallel false).complex ⟶
      (MovieMove.MM14.bigon parallel true).complex) :
    Cx.Homotopic φ (MovieMove.MM14.endpointComparison parallel).hom ↔
      MovieMove.MM14.compressEndpoint parallel φ = 𝟙 _ := by
  rw [compressEndpoint_homotopic_iff, compressEndpoint_endpointComparison]

/-- Whenever `planarCutIso` compresses to `𝟙 _`, it intertwines both the downward and upward MM14
movies up to homotopy, in every exterior context `H`. -/
theorem planarCutIso_inContext_events_of_compress {C : Type} (H : DiagramContext P k Unit C)
    (parallel : Bool)
    (h : MovieMove.MM14.compressEndpoint parallel
      (MovieMove.MM14.planarCutIso (P := P) (k := k) parallel).hom = 𝟙 _) :
    Cx.Homotopic
        (H.map ((MovieMove.MM14.down parallel false).map MovieMove.MM14.Event.map) ≫
          H.map (MovieMove.MM14.planarCutIso parallel).hom)
        (H.map ((MovieMove.MM14.down parallel true).map MovieMove.MM14.Event.map)) ∧
    Cx.Homotopic
        (H.map (MovieMove.MM14.planarCutIso parallel).hom ≫
          H.map ((MovieMove.MM14.up parallel true).map MovieMove.MM14.Event.map))
        (H.map ((MovieMove.MM14.up parallel false).map MovieMove.MM14.Event.map)) := by
  obtain ⟨hdown, hup⟩ := MovieMove.MM14.eventComparison_of_compress parallel
    (MovieMove.MM14.planarCutIso parallel).hom h
  exact ⟨by simpa only [DiagramContext.map_comp] using H.map_homotopic hdown,
         by simpa only [DiagramContext.map_comp] using H.map_homotopic hup⟩

end MM14EndpointsAndDifferentials

/-- Section 4 bundled package unifying `MM14`, `MM14Cylinder`, `MM14Endpoint`, and
`MM14Differential` over any faithful `k → R`. -/
structure MM14PlanarCylinderPackage (R : Type) [CommRing R] (P : Pigments R) (k : Type)
    [CommRing k] [Algebra k R] [Invertible (2 : R)] where
  /-- Circle-bearing survivor identification with `BentMorse.saddleSource false` (`MM14`). -/
  survivor_bridge : ∀ b : Bool,
    MovieMove.MM14.survivor (P := P) (k := k) b = BentMorse.saddleSource false b
  /-- Downward and upward `SimpleLocalHom` certificates (`MM14` + `CircleHom`). -/
  downCert : Cx.SimpleLocalHom (k := k)
    (Cx.single (MovieMove.MM14.birthSource (P := P) (k := k)) 0)
    (Cx.single FoamCat.curlCore.circleObject 0)
  /-- Upward `SimpleLocalHom` certificate (`MM14` + `CircleHom`). -/
  upCert : Cx.SimpleLocalHom (k := k)
    (Cx.single (FoamCat.curlCore (P := P) (k := k)).circleObject 0)
    (Cx.single MovieMove.MM14.deathTarget 0)
  /-- Both downward and upward clips evaluate to coordinate `+1`, and their composite vanishes
  (`MM14` + `CircleHom` + `ZeroHom`). -/
  down_up_laws : ∀ parallel b : Bool,
    downCert.coefficient ((MovieMove.MM14.downReduction parallel b).bend
      ((MovieMove.MM14.down parallel b).map MovieMove.MM14.Event.map)) = 1 ∧
    upCert.coefficient ((MovieMove.MM14.upReduction parallel b).bend
      ((MovieMove.MM14.up parallel b).map MovieMove.MM14.Event.map)) = 1 ∧
    (MovieMove.MM14.down (P := P) (k := k) parallel b).map MovieMove.MM14.Event.map ≫
      (MovieMove.MM14.up parallel b).map MovieMove.MM14.Event.map = Cx.zeroMap _ _
  /-- Termwise cylinder square commuting with the actual lattice saddle (`MM14Cylinder`). -/
  cylinder_square : ∀ (second s t : Bool) (q : ℤ),
    let p := MovieMove.MM14.changedState second s t
    MovieMove.MM14.closedEdge (P := P) (k := k) false second s t q ≫
      (MovieMove.MM14.termCylinder p.1 p.2 (q + 1)).hom =
      (MovieMove.MM14.termCylinder s t q).hom ≫
        MovieMove.MM14.closedEdge true second s t q
  /-- Signed saddle matrix comparison for the actual closed differential (`MM14Differential`). -/
  differential_eq : ∀ (parallel b : Bool) (p q : Bool × Bool),
    (MovieMove.MM14.cutDifferential (P := P) (k := k) parallel b p q).val =
      MovieMove.MM14.cutDifferentialMatrix (P := P) parallel b p q
  /-- Explicit planar cut isomorphism between the two MM14 endpoint complexes
  (`MM14Endpoint` + `MM14Differential`). -/
  planarIso : ∀ parallel : Bool,
    (MovieMove.MM14.bigon (P := P) (k := k) parallel false).complex ≅
      (MovieMove.MM14.bigon parallel true).complex
  /-- Complete compression characterization of `endpointComparison` (`MM14Endpoint`). -/
  compress_iff : ∀ (parallel : Bool)
    (φ : (MovieMove.MM14.bigon (P := P) (k := k) parallel false).complex ⟶
      (MovieMove.MM14.bigon parallel true).complex),
    Cx.Homotopic φ (MovieMove.MM14.endpointComparison parallel).hom ↔
      MovieMove.MM14.compressEndpoint parallel φ = 𝟙 _

/-- Canonical Section 4 MM14 planar cylinder package under `hinj`. -/
def mm14PlanarCylinderPackage {R : Type} [CommRing R] {P : Pigments R} {k : Type}
    [CommRing k] [Algebra k R] [Invertible (2 : R)]
    (hinj : Function.Injective (algebraMap k R)) :
    MM14PlanarCylinderPackage R P k where
  survivor_bridge := mm14_survivor_eq_saddleSource
  downCert := mm14DownSimple hinj
  upCert := mm14UpSimple hinj
  down_up_laws parallel b :=
    ⟨mm14_down_coordinate_one_faithful hinj parallel b,
     mm14_up_coordinate_one_faithful hinj parallel b,
     mm14_down_comp_up_eq_zero parallel b⟩
  cylinder_square := MovieMove.MM14.termCylinder_square
  differential_eq := MovieMove.MM14.cutDifferential_eq
  planarIso := MovieMove.MM14.planarCutIso
  compress_iff := homotopic_endpointComparison_iff_compress

end MM14PlanarCylinder

/-! ### Section 5: Cross-Leaf Polymorphic Unification & Context-Universal Transport -/

section CrossLeafUnification

variable {R : Type} [CommRing R] [Invertible (2 : R)]
  {k : Type} [CommRing k] [Algebra k R] {P : Pigments R}

/-- Polymorphic selector unifying the two concrete two-sided R2 closure geometries:
- `bent`: direct turnback closure (`Bent.exterior b`), surviving as one strand (`curlStrand`);
- `mm14Circle`: boundary-swapped closure (`MM14.exterior b`), surviving as one strand plus a
  circle (`curlCore.circleObject`). -/
inductive TwoSidedPlacement : Type
  | bent
  | mm14Circle
  deriving DecidableEq

namespace TwoSidedPlacement

/-- The exterior context selected by a `TwoSidedPlacement` and retained cut `b`. -/
def exterior (kind : TwoSidedPlacement) (b : Bool) : DiagramContext P k Bool Unit :=
  match kind with
  | .bent => Bent.exterior b
  | .mm14Circle => MovieMove.MM14.exterior b

/-- The placed two-crossing bigon diagram for either alignment and retained cut. -/
def bigon (kind : TwoSidedPlacement) (parallel b : Bool) : Diagram P k Unit :=
  match kind with
  | .bent => Bent.bigon parallel b
  | .mm14Circle => MovieMove.MM14.bigon parallel b

/-- The common surviving flat object of the contraction. -/
def targetObj (kind : TwoSidedPlacement) : FoamCat P k Unit :=
  match kind with
  | .bent => FoamCat.curlStrand
  | .mm14Circle => FoamCat.curlCore.circleObject

/-- The explicit homotopy equivalence contracting `kind.bigon parallel b` to
`Cx.single kind.targetObj 0`. -/
def contraction (kind : TwoSidedPlacement) (parallel b : Bool) :
    Cx.HEquiv (kind.bigon (P := P) (k := k) parallel b).complex
      (Cx.single (kind.targetObj (P := P) (k := k)) 0) :=
  match kind with
  | .bent => Bent.toCommonStrand parallel b
  | .mm14Circle => MovieMove.MM14.toCircle parallel b

/-- Polymorphic local Hom reduction between any two cuts/alignments of the same two-sided
placement family. -/
def homReduction (kind : TwoSidedPlacement) (parallel b parallel' b' : Bool) :
    Cx.LocalHomReduction
      (kind.bigon (P := P) (k := k) parallel b).complex
      (kind.bigon parallel' b').complex
      (Cx.single (kind.targetObj (P := P) (k := k)) 0)
      (Cx.single kind.targetObj 0) :=
  Cx.LocalHomReduction.ofHEquivs (kind.contraction parallel b) (kind.contraction parallel' b')

/-- Polymorphic comparison equivalence between the `false` and `true` cut endpoints. -/
def cutComparison (kind : TwoSidedPlacement) (parallel : Bool) :
    Cx.HEquiv (kind.bigon (P := P) (k := k) parallel false).complex
      (kind.bigon parallel true).complex :=
  (kind.contraction parallel false).trans (kind.contraction parallel true).symm

/-- For `mm14Circle`, `cutComparison` is definitionally `MM14.endpointComparison`. -/
theorem cutComparison_mm14Circle (parallel : Bool) :
    TwoSidedPlacement.mm14Circle.cutComparison (P := P) (k := k) parallel =
      MovieMove.MM14.endpointComparison parallel := rfl

/-- For `bent`, `homReduction` is definitionally `Bent.homReduction`. -/
theorem homReduction_bent (parallel b parallel' b' : Bool) :
    TwoSidedPlacement.bent.homReduction (P := P) (k := k) parallel b parallel' b' =
      Bent.homReduction parallel b parallel' b' := rfl

/-- Both two-sided placement families satisfy exact round-trip cancellation to `𝟙`. -/
theorem contraction_roundTrip_eq_id (kind : TwoSidedPlacement) (parallel b : Bool) :
    (kind.contraction (P := P) (k := k) parallel b).inv ≫
      ((kind.contraction parallel b).hom ≫ (kind.contraction parallel b).inv) ≫
      (kind.contraction parallel b).hom =
      𝟙 (Cx.single kind.targetObj 0) :=
  reduced_roundTrip_eq_id (kind.contraction parallel b)

/-- Universal `↔` homotopy criterion across both bent turnbacks and MM14 circle-bearing
endpoints: two maps are homotopic iff their reduced single-term chain maps coincide on the nose. -/
theorem homotopic_iff_reduced_eq (kind : TwoSidedPlacement) {parallel b parallel' b' : Bool}
    {φ ψ : (kind.bigon (P := P) (k := k) parallel b).complex ⟶
      (kind.bigon parallel' b').complex} :
    Cx.Homotopic φ ψ ↔
      (kind.homReduction parallel b parallel' b').bend φ =
        (kind.homReduction parallel b parallel' b').bend ψ :=
  (ofHEquivs_homotopic_iff (kind.contraction parallel b)
    (kind.contraction parallel' b')).trans single_homotopic_iff_eq

/-- For `mm14Circle`, the reduced map of `homReduction parallel false parallel true` is
definitionally `MM14.compressEndpoint parallel`. -/
theorem bend_mm14Circle_eq_compress (parallel : Bool)
    (φ : (MovieMove.MM14.bigon (P := P) (k := k) parallel false).complex ⟶
      (MovieMove.MM14.bigon parallel true).complex) :
    (TwoSidedPlacement.mm14Circle.homReduction parallel false parallel true).bend φ =
      MovieMove.MM14.compressEndpoint parallel φ := rfl

end TwoSidedPlacement

/-- Six-way cross-leaf coefficient dictionary uniting `Cancellation.singleCoefficient`,
`Coefficient.movieCoefficient`, `BentCoefficient.strandCoefficient`,
`BentCoefficient.reducedCoefficient`, `IntegralHom.identityHomEquiv`, and
`Certificate.SimpleLocalHom.coefficient` on the bent bigon model. -/
theorem unified_coefficient_dictionary (hinj : Function.Injective (algebraMap k R))
    (parallel b parallel' b' s : Bool)
    (φ : (Bent.bigon (P := P) (k := k) parallel b).complex ⟶
      (Bent.bigon parallel' b').complex) :
    let bentMap := (Bent.homReduction parallel b parallel' b').bend φ
    Bent.reducedCoefficient parallel b parallel' b' φ s =
      Bent.strandCoefficient bentMap s ∧
    Bent.strandCoefficient bentMap s =
      FoamCat.singleCoefficient FoamCat.curlStrand (fun _ => s) bentMap ∧
    FoamCat.singleCoefficient FoamCat.curlStrand (fun _ => s) bentMap =
      FoamCat.movieCoefficient () () (fun _ => s) (fun _ => s) bentMap ∧
    FoamCat.movieCoefficient () () (fun _ => s) (fun _ => s) bentMap =
      algebraMap k R (FoamCat.curlStrandHomEquiv 0 hinj (bentMap.f () ())) ∧
    algebraMap k R (FoamCat.curlStrandHomEquiv 0 hinj (bentMap.f () ())) =
      algebraMap k R ((bentSimpleLocalHom parallel b parallel' b' hinj).coefficient φ) := by
  refine ⟨rfl, rfl, rfl, ?_, rfl⟩
  exact FoamCat.identityHomEquiv_entry FoamCat.curlStrand (FoamCat.curlStrand_scalar 0) hinj
    (((Bent.homReduction parallel b parallel' b').bend φ).f () ())
    (fun _ => s) (fun _ _ => rfl)

/-- Context-universal transport across all local models: any pair of nested exterior contexts
`H.nest J` preserves (1) bent single-pigment comparisons, (2) MM14 downward/upward coordinate-one
comparisons, and (3) MM14 compressed planar-cut intertwining. -/
theorem context_universal_homotopy_transport {C' C'' : Type}
    (H : DiagramContext P k Unit C') (J : DiagramContext P k C' C'')
    (hinj : Function.Injective (algebraMap k R)) :
    (∀ (parallel b parallel' b' s : Bool)
      {φ ψ : (Bent.bigon (P := P) (k := k) parallel b).complex ⟶
        (Bent.bigon parallel' b').complex},
      Bent.reducedCoefficient parallel b parallel' b' φ s =
        Bent.reducedCoefficient parallel b parallel' b' ψ s →
      Cx.Homotopic ((H.nest J).map φ) ((H.nest J).map ψ)) ∧
    (∀ (parallel b : Bool)
      (φ : (Diagram.flat (MovieMove.MM14.birthSource (P := P) (k := k))).complex ⟶
        (MovieMove.MM14.bigon parallel b).complex),
      (mm14DownSimple hinj).coefficient ((MovieMove.MM14.downReduction parallel b).bend φ) = 1 →
      Cx.Homotopic ((H.nest J).map φ)
        ((H.nest J).map ((MovieMove.MM14.down parallel b).map MovieMove.MM14.Event.map))) ∧
    (∀ (parallel b : Bool)
      (φ : (MovieMove.MM14.bigon (P := P) (k := k) parallel b).complex ⟶
        (Diagram.flat MovieMove.MM14.deathTarget).complex),
      (mm14UpSimple hinj).coefficient ((MovieMove.MM14.upReduction parallel b).bend φ) = 1 →
      Cx.Homotopic ((H.nest J).map φ)
        ((H.nest J).map ((MovieMove.MM14.up parallel b).map MovieMove.MM14.Event.map))) ∧
    (∀ (parallel : Bool),
      MovieMove.MM14.compressEndpoint parallel
        (MovieMove.MM14.planarCutIso (P := P) (k := k) parallel).hom = 𝟙 _ →
      Cx.Homotopic
          ((H.nest J).map ((MovieMove.MM14.down parallel false).map MovieMove.MM14.Event.map) ≫
            (H.nest J).map (MovieMove.MM14.planarCutIso parallel).hom)
          ((H.nest J).map ((MovieMove.MM14.down parallel true).map MovieMove.MM14.Event.map)) ∧
      Cx.Homotopic
          ((H.nest J).map (MovieMove.MM14.planarCutIso parallel).hom ≫
            (H.nest J).map ((MovieMove.MM14.up parallel true).map MovieMove.MM14.Event.map))
          ((H.nest J).map ((MovieMove.MM14.up parallel false).map MovieMove.MM14.Event.map))) :=
  ⟨fun _ _ _ _ s _ _ h => bent_compare_inContext_single_pigment (H.nest J) s h,
   fun parallel b φ hφ => mm14_down_inContext_homotopic (H.nest J) hinj parallel b φ hφ,
   fun parallel b φ hφ => mm14_up_inContext_homotopic (H.nest J) hinj parallel b φ hφ,
   fun parallel h => planarCutIso_inContext_events_of_compress (H.nest J) parallel h⟩

end CrossLeafUnification

/-! ### Section 6: Master Bundled Assembly & Flagship Cross-Leaf Theorems -/

section MasterAssembly

/-- Master bundled assembly unifying all fifteen leaf modules (`Certificate`, `SingleHom`,
`Reduction`, `ZeroHom`, `Cancellation`, `Coefficient`, `IntegralHom`, `CircleHom`, `Bent`,
`BentCoefficient`, `BentMorse`, `MM14`, `MM14Cylinder`, `MM14Endpoint`, `MM14Differential`) over
any commutative coefficient ring `k` with faithful embedding `algebraMap k R`. -/
structure LocalHomBentMM14System (R : Type) [CommRing R] (P : Pigments R) (k : Type)
    [CommRing k] [Algebra k R] [Invertible (2 : R)] where
  /-- Section 1 local Hom certificate, single-term, reduction, zero-Hom, and cancellation
  package. -/
  certPkg : LocalHomCertificatePackage R P k
  /-- Section 2 generic-fibre coefficient, integral foam Hom, and cup/cap circle Hom package. -/
  integralPkg : IntegralCircleHomPackage R P k
  /-- Section 3 bent R2 turnback, single-pigment matrix test, and bent Morse/curl package. -/
  bentPkg : BentTurnbackMorsePackage R P k
  /-- Section 4 Carter–Saito MM14 circle-bearing placement, cylinder, endpoint, and differential
  package. -/
  mm14Pkg : MM14PlanarCylinderPackage R P k
  /-- Polymorphic two-sided `↔` homotopy criterion unifying `Bent.bigon` and `MM14.bigon`. -/
  twoSided_iff : ∀ (kind : TwoSidedPlacement) {parallel b parallel' b' : Bool}
    {φ ψ : (kind.bigon (P := P) (k := k) parallel b).complex ⟶
      (kind.bigon parallel' b').complex},
    Cx.Homotopic φ ψ ↔
      (kind.homReduction parallel b parallel' b').bend φ =
        (kind.homReduction parallel b parallel' b').bend ψ
  /-- Six-way cross-leaf coefficient dictionary on bent R2 reductions. -/
  coeff_dict : ∀ (parallel b parallel' b' s : Bool)
    (φ : (Bent.bigon (P := P) (k := k) parallel b).complex ⟶
      (Bent.bigon parallel' b').complex),
    Bent.reducedCoefficient parallel b parallel' b' φ s =
      algebraMap k R ((bentPkg.bentCert parallel b parallel' b').coefficient φ)

/-- Canonical master assembly over any faithful `k → R`. -/
def localHomBentMM14System {R : Type} [CommRing R] {P : Pigments R} {k : Type}
    [CommRing k] [Algebra k R] [Invertible (2 : R)]
    (hinj : Function.Injective (algebraMap k R)) :
    LocalHomBentMM14System R P k where
  certPkg := localHomCertificatePackage
  integralPkg := integralCircleHomPackage hinj
  bentPkg := bentTurnbackMorsePackage hinj
  mm14Pkg := mm14PlanarCylinderPackage hinj
  twoSided_iff := fun kind => kind.homotopic_iff_reduced_eq
  coeff_dict parallel b parallel' b' s φ :=
    bent_reducedCoefficient_eq_algebraMap parallel b parallel' b' s hinj φ

/-- Characteristic-zero integral (`k = ℤ`) master assembly extending `LocalHomBentMM14System` with
the dedicated `ℤ`-valued matching, curlStrand/swapArcs, and MM14 cup/cap coordinates. -/
structure LocalHomBentMM14IntegralSystem (R : Type) [CommRing R] (P : Pigments R)
    [Invertible (2 : R)] [CharZero R] extends LocalHomBentMM14System R P ℤ where
  /-- Integral matching endomorphism coordinate (`IntegralHom`). -/
  matchingIntegral : ∀ {E : Type} [Fintype E] [DecidableEq E] (a : Arc P ℤ E) (n : ℤ),
    (MatchingModel.obj P a n ⟶ MatchingModel.obj P a n) ≃ₗ[ℤ] ℤ
  /-- Integral `CrossinglessCertificateTarget` for `curlStrand` and `swapArcs` (`IntegralHom`). -/
  integral_targets : ∀ q : ℤ,
    FoamCat.CrossinglessCertificateTarget ((FoamCat.curlStrand (P := P) (k := ℤ)).shiftBy q) ∧
    FoamCat.CrossinglessCertificateTarget ((FoamCat.swapArcs (P := P) (k := ℤ)).shiftBy q)
  /-- Dedicated integral MM14 downward and upward coordinate-one certificates (`MM14`). -/
  mm14_integral_one : ∀ parallel b : Bool,
    (Cx.singleSimpleLocalHom 0 (MovieMove.MM14.downIntegralCoordinate (P := P))).coefficient
      ((MovieMove.MM14.downReduction parallel b).bend
        ((MovieMove.MM14.down parallel b).map MovieMove.MM14.Event.map)) = 1 ∧
    (Cx.singleSimpleLocalHom 0 (MovieMove.MM14.upIntegralCoordinate (P := P))).coefficient
      ((MovieMove.MM14.upReduction parallel b).bend
        ((MovieMove.MM14.up parallel b).map MovieMove.MM14.Event.map)) = 1

/-- Canonical characteristic-zero integral (`k = ℤ`) master assembly. -/
def localHomBentMM14IntegralSystem {R : Type} [CommRing R] {P : Pigments R}
    [Invertible (2 : R)] [CharZero R] :
    LocalHomBentMM14IntegralSystem R P where
  toLocalHomBentMM14System := localHomBentMM14System Int.cast_injective
  matchingIntegral := FoamCat.matchingIntegralHomEquiv
  integral_targets q :=
    ⟨FoamCat.curlStrand_integral_certificate q, FoamCat.swapArcs_integral_certificate q⟩
  mm14_integral_one parallel b :=
    ⟨MovieMove.MM14.down_integral_one parallel b, MovieMove.MM14.up_integral_one parallel b⟩

/-- Flagship cross-leaf master theorem uniting all fifteen modules over any faithful `k → R`:
(1) `freeRankOneSimple` identity generator & coefficient `1`;
(2) standard R1/R2 cancellation coefficients `+1` for both pigments;
(3) inhabited `CrossinglessCertificateTarget` on `curlStrand`, `swapArcs`, and both `Bent.strand`;
(4) matching cup/cap `SimpleLocalHom` generators and cup-then-cap vanishing;
(5) bent R2 single-pigment homotopy `↔` criterion;
(6) closed R1 cup/cap dictionary and bare-circle round-trip `+1`;
(7) MM14 survivor bridge, faithful down/up `+1` certificates, and down-then-up vanishing;
(8) MM14 signed saddle differential equality, `planarCutIso`, and compression characterization. -/
theorem flagship_local_hom_bent_mm14_master {R : Type} [CommRing R] {P : Pigments R} {k : Type}
    [CommRing k] [Algebra k R] [Invertible (2 : R)]
    (hinj : Function.Injective (algebraMap k R)) :
    ((Cx.freeRankOneSimple (k := k)).generator = 𝟙 _) ∧
    (∀ s : Bool,
      FoamCat.movieCoefficient () () (fun _ => s) (fun _ => s)
        (FoamCat.RII.antiparallelInclusion (P := P) (k := k) ≫
          FoamCat.RII.antiparallelProjection) = 1 ∧
      FoamCat.movieCoefficient () () (fun _ => s) (fun _ => s)
        (FoamCat.positiveCurlInclusion (P := P) (k := k) ≫
          FoamCat.positiveCurlProjection) = 1 ∧
      FoamCat.movieCoefficient () () (fun _ => s) (fun _ => s)
        (FoamCat.negativeCurlInclusion (P := P) (k := k) ≫
          FoamCat.negativeCurlProjection) = 1) ∧
    (∀ (q : ℤ) (b : Bool),
      FoamCat.CrossinglessCertificateTarget ((FoamCat.curlStrand (P := P) (k := k)).shiftBy q) ∧
      FoamCat.CrossinglessCertificateTarget ((FoamCat.swapArcs (P := P) (k := k)).shiftBy q) ∧
      FoamCat.CrossinglessCertificateTarget ((Bent.strand (P := P) (k := k) b).shiftBy q)) ∧
    (∀ (parallel b parallel' b' s : Bool)
      {φ ψ : (Bent.bigon (P := P) (k := k) parallel b).complex ⟶
        (Bent.bigon parallel' b').complex},
      Cx.Homotopic φ ψ ↔
        Bent.reducedCoefficient parallel b parallel' b' φ s =
          Bent.reducedCoefficient parallel b parallel' b' ψ s) ∧
    (∀ positive s : Bool,
      FoamCat.movieCoefficient () () (fun _ => s) (fun _ => s)
        ((BentMorse.closedCurlToBare (P := P) (k := k) positive).inv ≫
          (BentMorse.closedCurlToBare positive).hom) = 1) ∧
    (∀ parallel b : Bool,
      MovieMove.MM14.survivor (P := P) (k := k) b = BentMorse.saddleSource false b ∧
      (mm14DownSimple (P := P) (k := k) hinj).coefficient
        ((MovieMove.MM14.downReduction parallel b).bend
          ((MovieMove.MM14.down parallel b).map MovieMove.MM14.Event.map)) = 1 ∧
      (mm14UpSimple (P := P) (k := k) hinj).coefficient
        ((MovieMove.MM14.upReduction parallel b).bend
          ((MovieMove.MM14.up parallel b).map MovieMove.MM14.Event.map)) = 1 ∧
      (MovieMove.MM14.down (P := P) (k := k) parallel b).map MovieMove.MM14.Event.map ≫
        (MovieMove.MM14.up parallel b).map MovieMove.MM14.Event.map = Cx.zeroMap _ _) ∧
    (∀ (parallel b : Bool) (p q : Bool × Bool),
      (MovieMove.MM14.cutDifferential (P := P) (k := k) parallel b p q).val =
        MovieMove.MM14.cutDifferentialMatrix (P := P) parallel b p q) ∧
    (∀ (parallel : Bool)
      (φ : (MovieMove.MM14.bigon (P := P) (k := k) parallel false).complex ⟶
        (MovieMove.MM14.bigon parallel true).complex),
      Cx.Homotopic φ (MovieMove.MM14.endpointComparison parallel).hom ↔
        MovieMove.MM14.compressEndpoint parallel φ = 𝟙 _) :=
  ⟨freeRankOneSimple_generator,
   standard_reidemeister_cancellations_one,
   fun q b => ⟨FoamCat.curlStrand_certificate q hinj, FoamCat.swapArcs_certificate q hinj,
     bent_strand_certificate b q hinj⟩,
   fun _ _ _ _ s => bent_homotopic_iff_single_pigment s,
   closedCurlToBare_coefficient,
   fun parallel b => ⟨mm14_survivor_eq_saddleSource b,
     mm14_down_coordinate_one_faithful hinj parallel b,
     mm14_up_coordinate_one_faithful hinj parallel b,
     mm14_down_comp_up_eq_zero parallel b⟩,
   MovieMove.MM14.cutDifferential_eq,
   homotopic_endpointComparison_iff_compress⟩

/-- `[FaithfulSMul k R]` specialization of `flagship_local_hom_bent_mm14_master`. -/
theorem flagship_local_hom_bent_mm14_faithfulSMul {R : Type} [CommRing R] {P : Pigments R}
    {k : Type} [CommRing k] [Algebra k R] [Invertible (2 : R)] [FaithfulSMul k R] :
    ((Cx.freeRankOneSimple (k := k)).generator = 𝟙 _) ∧
    (∀ (parallel b parallel' b' s : Bool)
      {φ ψ : (Bent.bigon (P := P) (k := k) parallel b).complex ⟶
        (Bent.bigon parallel' b').complex},
      Cx.Homotopic φ ψ ↔
        Bent.reducedCoefficient parallel b parallel' b' φ s =
          Bent.reducedCoefficient parallel b parallel' b' ψ s) ∧
    (∀ parallel b : Bool,
      (mm14DownSimple (P := P) (k := k) (FaithfulSMul.algebraMap_injective k R)).coefficient
        ((MovieMove.MM14.downReduction parallel b).bend
          ((MovieMove.MM14.down parallel b).map MovieMove.MM14.Event.map)) = 1 ∧
      (mm14UpSimple (P := P) (k := k) (FaithfulSMul.algebraMap_injective k R)).coefficient
        ((MovieMove.MM14.upReduction parallel b).bend
          ((MovieMove.MM14.up parallel b).map MovieMove.MM14.Event.map)) = 1) ∧
    (∀ (parallel : Bool)
      (φ : (MovieMove.MM14.bigon (P := P) (k := k) parallel false).complex ⟶
        (MovieMove.MM14.bigon parallel true).complex),
      Cx.Homotopic φ (MovieMove.MM14.endpointComparison parallel).hom ↔
        MovieMove.MM14.compressEndpoint parallel φ = 𝟙 _) :=
  let h := flagship_local_hom_bent_mm14_master (P := P) (FaithfulSMul.algebraMap_injective k R)
  ⟨h.1, h.2.2.2.1, fun parallel b => ⟨(h.2.2.2.2.2.1 parallel b).2.1,
    (h.2.2.2.2.2.1 parallel b).2.2.1⟩, h.2.2.2.2.2.2.2⟩

/-- Characteristic-zero integral (`k = ℤ`) flagship master theorem uniting all fifteen leaves
over `ℤ`. -/
theorem flagship_local_hom_bent_mm14_integral_master {R : Type} [CommRing R] {P : Pigments R}
    [Invertible (2 : R)] [CharZero R] :
    (∀ q : ℤ,
      FoamCat.CrossinglessCertificateTarget ((FoamCat.curlStrand (P := P) (k := ℤ)).shiftBy q) ∧
      FoamCat.CrossinglessCertificateTarget ((FoamCat.swapArcs (P := P) (k := ℤ)).shiftBy q)) ∧
    (∀ (E : Type) [Fintype E] [DecidableEq E] (a : Arc P ℤ E) (n : ℤ),
      FoamCat.matchingIntegralHomEquiv a n (𝟙 (MatchingModel.obj P a n)) = 1) ∧
    (∀ parallel b : Bool,
      (Cx.singleSimpleLocalHom 0 (MovieMove.MM14.downIntegralCoordinate (P := P))).coefficient
        ((MovieMove.MM14.downReduction parallel b).bend
          ((MovieMove.MM14.down parallel b).map MovieMove.MM14.Event.map)) = 1 ∧
      (Cx.singleSimpleLocalHom 0 (MovieMove.MM14.upIntegralCoordinate (P := P))).coefficient
        ((MovieMove.MM14.upReduction parallel b).bend
          ((MovieMove.MM14.up parallel b).map MovieMove.MM14.Event.map)) = 1 ∧
      (MovieMove.MM14.down (P := P) (k := ℤ) parallel b).map MovieMove.MM14.Event.map ≫
        (MovieMove.MM14.up parallel b).map MovieMove.MM14.Event.map = Cx.zeroMap _ _) ∧
    (∀ (parallel : Bool)
      (φ : (MovieMove.MM14.bigon (P := P) (k := ℤ) parallel false).complex ⟶
        (MovieMove.MM14.bigon parallel true).complex),
      Cx.Homotopic φ (MovieMove.MM14.endpointComparison parallel).hom ↔
        MovieMove.MM14.compressEndpoint parallel φ = 𝟙 _) :=
  ⟨fun q => ⟨FoamCat.curlStrand_integral_certificate q, FoamCat.swapArcs_integral_certificate q⟩,
   fun _ _ _ a n => matchingIntegralHomEquiv_id a n,
   fun parallel b => ⟨MovieMove.MM14.down_integral_one parallel b,
     MovieMove.MM14.up_integral_one parallel b,
     mm14_down_comp_up_eq_zero parallel b⟩,
   homotopic_endpointComparison_iff_compress⟩

end MasterAssembly

end ExoticS4.Lib.Gl2.Tangle.Movie.LocalHomBentMM14Assembly
