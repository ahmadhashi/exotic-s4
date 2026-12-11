/-
Local homology, Van Kampen path subdivision, covering-space primitive germs, orientation duality,
augmented singular curves, nested subspaces, and homotopy four-sphere recognition assembly unifying
all sixteen remaining leaves of `ExoticS4/Lib/HomotopySphere/` and
`ExoticS4/Lib/Interfaces/HomotopySphere`:
`LocalHomology.{RealLine, Suspension, EuclideanCharts, LocalBoundaries, Stalks, RelativeSolutions,
CoveringSpace, GlobalSections, Orientation}`, `VanKampen.{Paths, Subdivision, SubspacePaths}`,
`AugmentedSingular.{Curves, LowDegrees}`, `NestedSubspaces`, and `Interfaces.HomotopySphere`.
-/
module

public import ExoticS4.Lib.HomotopySphere.LocalHomology.CoveringSpace
public import ExoticS4.Lib.HomotopySphere.LocalHomology.EuclideanCharts
public import ExoticS4.Lib.HomotopySphere.LocalHomology.GlobalSections
public import ExoticS4.Lib.HomotopySphere.LocalHomology.LocalBoundaries
public import ExoticS4.Lib.HomotopySphere.LocalHomology.Orientation
public import ExoticS4.Lib.HomotopySphere.LocalHomology.RealLine
public import ExoticS4.Lib.HomotopySphere.LocalHomology.RelativeSolutions
public import ExoticS4.Lib.HomotopySphere.LocalHomology.Stalks
public import ExoticS4.Lib.HomotopySphere.LocalHomology.Suspension
public import ExoticS4.Lib.HomotopySphere.VanKampen.Paths
public import ExoticS4.Lib.HomotopySphere.VanKampen.Subdivision
public import ExoticS4.Lib.HomotopySphere.VanKampen.SubspacePaths
public import ExoticS4.Lib.HomotopySphere.AugmentedSingular.Curves
public import ExoticS4.Lib.HomotopySphere.AugmentedSingular.LowDegrees
public import ExoticS4.Lib.HomotopySphere.NestedSubspaces
public import ExoticS4.Lib.Interfaces.HomotopySphere

/-!
# Local Homology, Van Kampen, and Orientation Assembly

This paper-layer module assembles and unifies all sixteen leaves listed above into a single
cohesive algebraic-topology framework, completing the assembly of `ExoticS4/Lib/HomotopySphere/`:

1. **Real Line, Punctured Suspension & Euclidean Charts** (`LocalHomology.RealLine`,
   `LocalHomology.Suspension`, `LocalHomology.EuclideanCharts`):
   establishes punctured homeomorphism calculus, reflection and translation symmetries on `ℝ`,
   slit-complement suspension concentration for `coordinateSpace (n + 1)`, radial-projection
   semigroup and ball-complement identities, Euclidean chart transport, homeomorphism and open
   subspace atlas inheritance, and `EuclideanLocalHomologyPackage`.
2. **Local Boundaries, Compact Stalk Separation & Relative Solutions**
   (`LocalHomology.LocalBoundaries`, `LocalHomology.Stalks`, `LocalHomology.RelativeSolutions`):
   develops the relative chain lattice (`complementChains`, `cycles`, `boundaries`), open
   neighborhood persistence, Mayer–Vietoris patching uniqueness on compact sets, convex-patch
   stalk bijections and canonical stalk-to-stalk transport with cocycle laws, affine torsor
   action of relative homology on `PrimitiveClass z K`, and `CompactStalkPrimitivePackage`.
3. **Covering Space of Primitive Germs, Monodromy, Global Sections & Orientation Duality**
   (`LocalHomology.CoveringSpace`, `LocalHomology.GlobalSections`, `LocalHomology.Orientation`):
   bridges `PrimitiveGerms.isCoveringMap_projection` directly to `VanKampen.Paths` via covering
   path-lifting monodromy (`germTransport`, `germMonodromy`), identifies `PrimitiveClass z univ`
   with continuous global sections on compact Hausdorff manifolds, equips `Homology R X (n + 1)`
   with basepoint-transition orientation units, proves top/below-top/above-top homology
   concentration, and bundles `CoveringSectionOrientationPackage`.
4. **Van Kampen Paths, Interval Subdivision, Subspace Paths & Nested Subspaces**
   (`VanKampen.Paths`, `VanKampen.Subdivision`, `VanKampen.SubspacePaths`, `NestedSubspaces`):
   develops `Transport` functoriality (group pushforward, products, gauge group action and
   equivalence), interval-subdivision parallel development (`Parallel`, `develop`) with existence
   and uniqueness, `RunsIn` and `within` subspace path calculus, `changeBasepoint` cocycles,
   `nestedSubtypeHomeomorph` transitivity and loop-group equivalences, and
   `VanKampenSubdivisionNestedPackage`.
5. **Augmented Singular Curves, Low Degrees & Hurewicz Transport**
   (`AugmentedSingular.Curves`, `AugmentedSingular.LowDegrees`):
   constructs the canonical Hurewicz transport
   `hurewiczTransport : VanKampen.Transport X (Multiplicative (homology k X 1))` and Hurewicz
   homomorphism `hurewiczHom` bridging `VanKampen.Paths` with `AugmentedSingular.Curves`, proves
   naturality, basepoint gauge laws, simple-connectivity triviality, `pathContraction` chain
   homotopy, `augmentationHomology` isomorphism, and `AugmentedCurvesHurewiczPackage`.
6. **Homotopy-Sphere Recognition Interface & Four-Manifold Bridge**
   (`Interfaces.HomotopySphere` + `LocalHomology.Orientation` + `AugmentedSingular.LowDegrees`):
   connects `ClosedSmooth4` directly to `HasEuclideanAtlas X 4` and `LocalHomology.Orientation`,
   establishes the exact Betti formula `eulerChar4 X = 2 + b₂(X)`, proves a six-way recognition
   equivalence for closed simply connected four-manifolds, certifies `standardS4`, and bundles
   `HomotopySphereRecognitionProfile`.
7. **Master Grand Unification**:
   combines all six pillar packages into `LocalHomologyVanKampenOrientationMasterAssembly`,
   synthesizing cross-leaf coherence across all sixteen modules.
-/

@[expose] public noncomputable section

namespace ExoticS4.Paper.HomotopySphere.LocalHomologyVanKampenOrientationAssembly

open Set Function Filter Topology Metric
open scoped unitInterval ContinuousMap Manifold
open OAI OAI.AlgebraicTopology
open OAI.AlgebraicTopology.LocalHomology
open OAI.AlgebraicTopology.LocalHomology.RelativeChains
open OAI.AlgebraicTopology.SingularChains
open OAI.AlgebraicTopology.SingularChains.Chains
open OAI.AlgebraicTopology.SingularChains.Rel

/-!
## Section 1: Real Line, Punctured Suspension & Euclidean Charts

We develop the punctured-homeomorphism calculus on `LocalHomology.RealLine`, the slit-complement
suspension induction on `LocalHomology.Suspension`, and the radial-projection and chart-transfer
machinery of `LocalHomology.EuclideanCharts`.
-/

section RealLineSuspensionEuclideanCharts

section RealLineCalculus

variable (R : Type*) [CommRing R]

/-- The reflection homeomorphism `x ↦ -x` on `ℝ` sends `0` to `0` and swaps the negative and
positive rays of `LineOne.PuncturedLine`. -/
def puncturedLineNegHomeomorph : LineOne.PuncturedLine ≃ₜ LineOne.PuncturedLine where
  toFun x := ⟨-x.val, neg_ne_zero.mpr x.prop⟩
  invFun x := ⟨-x.val, neg_ne_zero.mpr x.prop⟩
  left_inv x := Subtype.ext (neg_neg x.val)
  right_inv x := Subtype.ext (neg_neg x.val)
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- The reflection homeomorphism on the punctured real line is an involution. -/
theorem puncturedLineNegHomeomorph_involutive :
    Involutive (puncturedLineNegHomeomorph : LineOne.PuncturedLine → LineOne.PuncturedLine) :=
  fun x => Subtype.ext (neg_neg x.val)

/-- Negation on the punctured real line sends the negative ray onto the positive ray. -/
theorem puncturedLineNegHomeomorph_image_neg :
    puncturedLineNegHomeomorph '' LineOne.negativeRay = LineOne.positiveRay := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact neg_pos.mpr hy
  · intro hx
    refine ⟨puncturedLineNegHomeomorph x, ?_, puncturedLineNegHomeomorph_involutive x⟩
    exact neg_lt_zero.mpr hx

/-- Negation on the punctured real line sends the positive ray onto the negative ray. -/
theorem puncturedLineNegHomeomorph_image_pos :
    puncturedLineNegHomeomorph '' LineOne.positiveRay = LineOne.negativeRay := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact neg_lt_zero.mpr hy
  · intro hx
    refine ⟨puncturedLineNegHomeomorph x, ?_, puncturedLineNegHomeomorph_involutive x⟩
    exact neg_pos.mpr hx

/-- Negation induces a homeomorphism between the negative and positive rays of `ℝ \ {0}`. -/
def negativeToPositiveRayHomeomorph :
    ↥LineOne.negativeRay ≃ₜ ↥LineOne.positiveRay where
  toFun x := ⟨puncturedLineNegHomeomorph x.val, neg_pos.mpr x.prop⟩
  invFun x := ⟨puncturedLineNegHomeomorph x.val, neg_lt_zero.mpr x.prop⟩
  left_inv x := Subtype.ext (puncturedLineNegHomeomorph_involutive x.val)
  right_inv x := Subtype.ext (puncturedLineNegHomeomorph_involutive x.val)
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- A point `x` belongs to the punctured real line `puncturedSet a` iff `x ≠ a`. -/
theorem mem_puncturedSet_iff {V : Type*} {x a : V} :
    x ∈ puncturedSet a ↔ x ≠ a :=
  mem_puncture

/-- The preimage of a punctured set under a homeomorphism `e` is the punctured set at `e.symm w`. -/
theorem preimage_puncturedSet_symm {V W : Type*} [TopologicalSpace V] [TopologicalSpace W]
    (e : V ≃ₜ W) (w : W) :
    e ⁻¹' puncturedSet w = puncturedSet (e.symm w) := by
  ext x
  simp [puncturedSet, e.eq_symm_apply]

/-- For a homeomorphism `e : V ≃ₜ W` sending `v` to `w`, `punctureEquiv` transfers `Subsingleton`
vanishing of relative local homology in any degree `j`. -/
theorem punctureEquiv_subsingleton_iff {V W : Type*} [TopologicalSpace V] [TopologicalSpace W]
    [T1Space W] (e : V ≃ₜ W) {v : V} {w : W} (heq : e v = w) (j : ℕ) :
    Subsingleton (relativeHomology R (puncturedSet v) j) ↔
      Subsingleton (relativeHomology R (puncturedSet w) j) :=
  (punctureEquiv R e v w heq j).toEquiv.subsingleton_congr

/-- For a homeomorphism `e : V ≃ₜ W` sending `v` to `w`, `punctureEquiv` preserves `R`-module
rank-one identifications in any degree `j`. -/
theorem punctureEquiv_rank_one_iff {V W : Type*} [TopologicalSpace V] [TopologicalSpace W]
    [T1Space W] (e : V ≃ₜ W) {v : V} {w : W} (heq : e v = w) (j : ℕ) :
    Nonempty (relativeHomology R (puncturedSet v) j ≃ₗ[R] R) ↔
      Nonempty (relativeHomology R (puncturedSet w) j ≃ₗ[R] R) :=
  ⟨fun ⟨h⟩ => ⟨(punctureEquiv R e v w heq j).symm.trans h⟩,
   fun ⟨h⟩ => ⟨(punctureEquiv R e v w heq j).trans h⟩⟩

/-- The anti-diagonal element `equivKernel_degreeZero R a` has underlying value
`halfLineEquiv R (a, -a)`. -/
theorem equivKernel_degreeZero_val (a : R) :
    (LineOne.equivKernel_degreeZero R a).val = LineOne.halfLineEquiv R (a, -a) :=
  rfl

/-- The inclusion of `H₀(ℝ \ {0}; R)` into `H₀(ℝ; R)` vanishes on the anti-diagonal image of
`equivKernel_degreeZero`. -/
theorem inclusion_equivKernel_degreeZero (a : R) :
    (LineOne.puncturedSubcomplex R).inclusion.homologyMap 0
      (LineOne.equivKernel_degreeZero R a).val = 0 :=
  (LineOne.equivKernel_degreeZero R a).prop

/-- The local homology of `ℝ` at an arbitrary point `x : ℝ` in degree `1` is canonically
isomorphic to `R`. -/
def realLineLocalHomologyEquiv (x : ℝ) :
    relativeHomology R (puncturedSet x) 1 ≃ₗ[R] R :=
  (punctureEquiv R (Homeomorph.addRight (-x)) x 0 (add_neg_cancel x) 1).trans
    (LineOne.localHomology_one_equiv R)

/-- The local homology of `ℝ` at an arbitrary point `x : ℝ` vanishes in every degree `j ≠ 1`. -/
theorem realLineLocalHomology_vanishes (x : ℝ) {j : ℕ} (hj : j ≠ 1) :
    Subsingleton (relativeHomology R (puncturedSet x) j) := by
  have h := LineOne.vanishes_elsewhere R j hj
  exact (punctureEquiv_subsingleton_iff R (Homeomorph.addRight (-x)) (add_neg_cancel x) j).2 h

/-- Complete concentration profile of the local homology of `ℝ` at any point `x : ℝ`: rank one in
degree `1` and trivial in all other degrees. -/
theorem realLineLocalHomology_concentrated (x : ℝ) :
    Nonempty (relativeHomology R (puncturedSet x) 1 ≃ₗ[R] R) ∧
      ∀ j : ℕ, j ≠ 1 → Subsingleton (relativeHomology R (puncturedSet x) j) :=
  ⟨⟨realLineLocalHomologyEquiv R x⟩, fun _ hj => realLineLocalHomology_vanishes R x hj⟩

end RealLineCalculus

section SuspensionCalculus

variable (R : Type*) [CommRing R]

/-- The reflection `(t, v) ↦ (-t, v)` on `ℝ × V` restricts to a homeomorphism on the punctured
product `ℝ × V \ {0}`. -/
def puncturedProductFlip (V : Type*) [NormedAddCommGroup V] :
    Suspension.puncturedProduct V ≃ₜ Suspension.puncturedProduct V where
  toFun p := ⟨(-p.val.1, p.val.2), by
    intro h
    apply p.prop
    have h1 : -p.val.1 = 0 := congrArg Prod.fst h
    have h2 : p.val.2 = 0 := congrArg Prod.snd h
    exact Prod.ext (neg_eq_zero.mp h1) h2⟩
  invFun p := ⟨(-p.val.1, p.val.2), by
    intro h
    apply p.prop
    have h1 : -p.val.1 = 0 := congrArg Prod.fst h
    have h2 : p.val.2 = 0 := congrArg Prod.snd h
    exact Prod.ext (neg_eq_zero.mp h1) h2⟩
  left_inv p := Subtype.ext (Prod.ext (neg_neg p.val.1) rfl)
  right_inv p := Subtype.ext (Prod.ext (neg_neg p.val.1) rfl)
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- Flipping the first coordinate maps `Suspension.upperSet V` onto `Suspension.lowerSet V`. -/
theorem puncturedProductFlip_image_upper (V : Type*) [NormedAddCommGroup V] :
    puncturedProductFlip V '' Suspension.upperSet V = Suspension.lowerSet V := by
  ext p
  constructor
  · rintro ⟨q, hq, rfl⟩
    rcases hq with hq | hq
    · left
      change 0 < (-1 : ℝ) * (-q.val.1)
      linarith
    · exact Or.inr hq
  · intro hp
    refine ⟨puncturedProductFlip V p, ?_, Subtype.ext (Prod.ext (neg_neg p.val.1) rfl)⟩
    rcases hp with hp | hp
    · left
      change 0 < (1 : ℝ) * (-p.val.1)
      change 0 < (-1 : ℝ) * p.val.1 at hp
      linarith
    · exact Or.inr hp

/-- The overlap coordinates map `Suspension.overlapCoordinates V` is a right inverse to
`(height V, proj V)` on the overlap set. -/
theorem overlapCoordinates_height_proj (V : Type*) [NormedAddCommGroup V]
    (p : ↥(Suspension.overlap V)) :
    Suspension.overlapCoordinates V (Suspension.height V p, Suspension.proj V p) = p := by
  apply Subtype.ext
  apply Subtype.ext
  apply Subtype.ext
  rfl

/-- Applying `height V` after `overlapCoordinates V` recovers the real coordinate. -/
theorem height_overlapCoordinates (V : Type*) [NormedAddCommGroup V]
    (t : ℝ) (v : Punctured (0 : V)) :
    Suspension.height V (Suspension.overlapCoordinates V (t, v)) = t :=
  rfl

/-- Applying `proj V` after `overlapCoordinates V` recovers the punctured `V`-coordinate. -/
theorem proj_overlapCoordinates (V : Type*) [NormedAddCommGroup V]
    (t : ℝ) (v : Punctured (0 : V)) :
    Suspension.proj V (Suspension.overlapCoordinates V (t, v)) = v :=
  rfl

/-- The overlap of the upper and lower slit complements in `(ℝ × V) \ {0}` is homeomorphic to
`ℝ × (V \ {0})`. -/
def overlapHomeomorph (V : Type*) [NormedAddCommGroup V] :
    (ℝ × Punctured (0 : V)) ≃ₜ ↥(Suspension.overlap V) where
  toFun := Suspension.overlapCoordinates V
  invFun p := (Suspension.height V p, Suspension.proj V p)
  left_inv p := Prod.ext (height_overlapCoordinates V p.1 p.2) (proj_overlapCoordinates V p.1 p.2)
  right_inv := overlapCoordinates_height_proj V
  continuous_toFun := (Suspension.overlapCoordinates V).continuous
  continuous_invFun := (Suspension.height V).continuous.prodMk (Suspension.proj V).continuous

/-- Suspension preserves `Subsingleton` vanishing of punctured local homology shifted by one
degree. -/
theorem suspension_subsingleton_iff (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]
    (n : ℕ) :
    Subsingleton (relativeHomology R (puncturedSet (0 : ℝ × V)) (n + 2)) ↔
      Subsingleton (relativeHomology R (puncturedSet (0 : V)) (n + 1)) :=
  (Suspension.suspensionEquiv R V n).toEquiv.subsingleton_congr

/-- Suspension preserves rank-one identifications of punctured local homology shifted by one
degree. -/
theorem suspension_rank_one_iff (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] (n : ℕ) :
    Nonempty (relativeHomology R (puncturedSet (0 : ℝ × V)) (n + 2) ≃ₗ[R] R) ↔
      Nonempty (relativeHomology R (puncturedSet (0 : V)) (n + 1) ≃ₗ[R] R) :=
  ⟨fun ⟨e⟩ => ⟨(Suspension.suspensionEquiv R V n).symm.trans e⟩,
   fun ⟨e⟩ => ⟨(Suspension.suspensionEquiv R V n).trans e⟩⟩

/-- Local homology of `coordinateSpace (n + 1)` at an arbitrary point `x` in the top degree
`n + 1` is canonically isomorphic to `R`. -/
def coordinatePointEquiv (n : ℕ) (x : coordinateSpace (n + 1)) :
    relativeHomology R (puncturedSet x) (n + 1) ≃ₗ[R] R :=
  (HomologyAt.translationEquiv R x (n + 1)).trans (Suspension.rel_top R n)

/-- Local homology of `coordinateSpace (n + 1)` at an arbitrary point `x` vanishes in every
degree `j ≠ n + 1`. -/
theorem coordinatePoint_vanishes (n : ℕ) (x : coordinateSpace (n + 1)) {j : ℕ}
    (hj : j ≠ n + 1) :
    Subsingleton (relativeHomology R (puncturedSet x) j) := by
  have h := Suspension.rel_else R n j hj
  exact (HomologyAt.translationEquiv R x j).injective.subsingleton

/-- Complete concentration theorem for punctured Euclidean coordinate space `ℝ^{n+1}` at any
basepoint `x`. -/
theorem coordinatePoint_concentrated (n : ℕ) (x : coordinateSpace (n + 1)) :
    Nonempty (relativeHomology R (puncturedSet x) (n + 1) ≃ₗ[R] R) ∧
      ∀ j : ℕ, j ≠ n + 1 → Subsingleton (relativeHomology R (puncturedSet x) j) :=
  ⟨⟨coordinatePointEquiv R n x⟩, fun _ hj => coordinatePoint_vanishes R n x hj⟩

/-- **Invariance of dimension** for positive-dimensional Euclidean coordinate spaces: if
`coordinateSpace (n + 1)` is homeomorphic to `coordinateSpace (m + 1)`, then `n = m`. -/
theorem invariance_of_dimension_coordinateSpace {n m : ℕ}
    (e : coordinateSpace (n + 1) ≃ₜ coordinateSpace (m + 1)) :
    n = m := by
  by_contra hne
  have hneq : n + 1 ≠ m + 1 := by omega
  have hsub : Subsingleton (relativeHomology ℤ (puncturedSet (e 0)) (n + 1)) :=
    coordinatePoint_vanishes ℤ m (e 0) hneq
  have hsub0 :
      Subsingleton (relativeHomology ℤ (puncturedSet (0 : coordinateSpace (n + 1))) (n + 1)) :=
    (punctureEquiv_subsingleton_iff ℤ e rfl (n + 1)).2 hsub
  have hZ : Subsingleton ℤ :=
    (Suspension.rel_top ℤ n).symm.injective.subsingleton
  exact zero_ne_one (Subsingleton.elim (0 : ℤ) 1)

end SuspensionCalculus

section RadialProjectionAndCharts

variable (R : Type*) [CommRing R]

/-- At parameter `a = 0`, `RadialProjection.extendRadius` is the identity on `y`. -/
theorem extendRadius_zero {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (x y : V) :
    RadialProjection.extendRadius x y 0 = y := by
  simp [RadialProjection.extendRadius]

/-- Iterating `RadialProjection.extendRadius` along the same ray multiplies the radial dilation
factors: extending by `a` then by `b` is equivalent to extending by `a + b + a * b`. -/
theorem extendRadius_comp {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (x y : V) (a b : ℝ) :
    RadialProjection.extendRadius x (RadialProjection.extendRadius x y a) b =
      RadialProjection.extendRadius x y (a + b + a * b) := by
  unfold RadialProjection.extendRadius
  rw [add_sub_cancel_left, smul_smul]
  congr 1
  congr 1
  ring

/-- Distance from the center `x` along `extendRadius x y a` is strictly increasing in `a ≥ 0`
whenever `y ≠ x`. -/
theorem dist_extendRadius_strictMono {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {x y : V} (hy : y ≠ x) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    dist (RadialProjection.extendRadius x y a) x <
      dist (RadialProjection.extendRadius x y b) x := by
  rw [RadialProjection.dist_extendRadius x y ha,
    RadialProjection.dist_extendRadius x y (ha.trans hab.le)]
  exact mul_lt_mul_of_pos_right (by linarith) (dist_pos.mpr hy)

/-- `RadialProjection.projectOutside` always sends punctured points strictly outside `ball x r`. -/
theorem dist_projectOutside_gt {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {x : V} {K : Set V} {r : ℝ} (hr : 0 < r) (hK : K ⊆ ball x r) (y : Punctured x) :
    r < dist (RadialProjection.projectOutside hr hK y).val x := by
  change r < dist (RadialProjection.extendRadius x y.val (RadialProjection.scale r y)) x
  rw [RadialProjection.dist_extendRadius x y.val (RadialProjection.scale_nonneg hr y),
    RadialProjection.scale, add_mul, one_mul, div_mul_cancel₀ _ (dist_ne_zero.mpr y.prop)]
  linarith [dist_pos.mpr y.prop]

/-- Radial projection yields a linear equivalence between the relative homology outside a compact
convex set `K ⊆ V` and the local homology at any point `x ∈ K`. -/
def radialProjectionEquiv {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {K : Set V} {x : V} (hK : IsCompact K) (hconv : Convex ℝ K) (hx : x ∈ K) (j : ℕ) :
    relativeHomology R Kᶜ j ≃ₗ[R] relativeHomology R (puncturedSet x) j :=
  ChainMap.homologyEquiv _ (RadialProjection.quasi_away R hK hconv hx) j

/-- For any compact convex subset `K ⊆ coordinateSpace (n + 1)` containing `x`, the relative
homology `H_j(ℝ^{n+1}, ℝ^{n+1} \ K; R)` is isomorphic to `R` in degree `n + 1` and vanishes in
all other degrees. -/
theorem convexCompactCoordinateHomology (n : ℕ) {K : Set (coordinateSpace (n + 1))}
    (hK : IsCompact K) (hconv : Convex ℝ K) (hne : K.Nonempty) :
    Nonempty (relativeHomology R Kᶜ (n + 1) ≃ₗ[R] R) ∧
      ∀ j : ℕ, j ≠ n + 1 → Subsingleton (relativeHomology R Kᶜ j) := by
  obtain ⟨x, hx⟩ := hne
  refine ⟨⟨(radialProjectionEquiv R hK hconv hx (n + 1)).trans (coordinatePointEquiv R n x)⟩,
    fun j hj => ?_⟩
  have h := coordinatePoint_vanishes R n x hj
  exact (radialProjectionEquiv R hK hconv hx j).injective.subsingleton

/-- Precomposing a Euclidean chart with a homeomorphism of the target transports it to a chart on
the codomain. -/
def euclideanChartTransport {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {n : ℕ}
    (e : X ≃ₜ Y) (f : EuclideanChart X n) : EuclideanChart Y n :=
  ⟨e.toContinuousMap.comp f.val, e.isOpenEmbedding.comp f.prop⟩

/-- `HasEuclideanAtlas` is invariant under homeomorphisms. -/
theorem hasEuclideanAtlas_of_homeomorph {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {n : ℕ} (e : X ≃ₜ Y) (hX : HasEuclideanAtlas X n) : HasEuclideanAtlas Y n := by
  intro y
  obtain ⟨f, x, hx⟩ := hX (e.symm y)
  refine ⟨euclideanChartTransport e f, x, ?_⟩
  change e (f.val x) = y
  rw [hx, e.apply_symm_apply]

/-- `HasEuclideanAtlas` is preserved on every open subset `U ⊆ X`. -/
theorem hasEuclideanAtlas_of_isOpen {X : Type*} [TopologicalSpace X] {n : ℕ}
    (hX : HasEuclideanAtlas X n) {U : Set X} (hU : IsOpen U) : HasEuclideanAtlas (↥U) n := by
  intro ⟨x, hx⟩
  obtain ⟨f, p, hp⟩ := hX x
  have hopen : IsOpen (f.val ⁻¹' U) := hU.preimage f.val.continuous
  have hpU : p ∈ f.val ⁻¹' U := by simpa [hp] using hx
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hopen p hpU
  let g : coordinateSpace n → ↥(Metric.ball p r) := fun v =>
    ⟨p + (r / (1 + ‖v‖)) • v, by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_pos (div_pos hr (by positivity))]
      have h1 : ‖v‖ < 1 + ‖v‖ := by linarith
      have h2 : r / (1 + ‖v‖) * ‖v‖ < r / (1 + ‖v‖) * (1 + ‖v‖) :=
        mul_lt_mul_of_pos_left h1 (div_pos hr (by positivity))
      rwa [div_mul_cancel₀ _ (by positivity)] at h2⟩
  let ginv : ↥(Metric.ball p r) → coordinateSpace n := fun w =>
    (1 / (r - ‖w.val - p‖)) • (w.val - p)
  have hpos : ∀ w : ↥(Metric.ball p r), 0 < r - ‖w.val - p‖ := fun w => by
    have hw : ‖w.val - p‖ < r := by
      have h := w.prop
      rwa [Metric.mem_ball, dist_eq_norm] at h
    exact sub_pos.mpr hw
  let hball_homeo : coordinateSpace n ≃ₜ ↥(Metric.ball p r) :=
    { toFun := g
      invFun := ginv
      left_inv := fun v => by
        have hdenom : 0 < 1 + ‖v‖ := by positivity
        have hnorm : ‖(r / (1 + ‖v‖)) • v‖ = r * ‖v‖ / (1 + ‖v‖) := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hr hdenom)]
          ring
        have hsub : r - ‖(r / (1 + ‖v‖)) • v‖ = r / (1 + ‖v‖) := by
          rw [hnorm]
          field_simp [hdenom.ne']
          ring
        dsimp [g, ginv]
        rw [add_sub_cancel_left, hsub, smul_smul]
        have hmul : 1 / (r / (1 + ‖v‖)) * (r / (1 + ‖v‖)) = 1 := by
          have hpos' : r / (1 + ‖v‖) ≠ 0 := (div_pos hr hdenom).ne'
          field_simp [hpos']
        rw [hmul, one_smul]
      right_inv := fun w => by
        apply Subtype.ext
        have hw : 0 < r - ‖w.val - p‖ := hpos w
        have hnorm : ‖ginv w‖ = ‖w.val - p‖ / (r - ‖w.val - p‖) := by
          dsimp [ginv]
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hw)]
          ring
        have h1 : 1 + ‖ginv w‖ = r / (r - ‖w.val - p‖) := by
          rw [hnorm]
          field_simp [hw.ne']
          ring
        dsimp [g, ginv]
        rw [h1, smul_smul]
        have hcoeff : r / (r / (r - ‖w.val - p‖)) * (1 / (r - ‖w.val - p‖)) = 1 := by
          field_simp [hr.ne', hw.ne']
        rw [hcoeff, one_smul, add_sub_cancel]
      continuous_toFun := by
        apply Continuous.subtype_mk
        have hc : Continuous (fun v : coordinateSpace n => r / (1 + ‖v‖)) :=
          continuous_const.div (continuous_const.add continuous_norm) (fun v => by positivity)
        exact continuous_const.add (hc.smul continuous_id)
      continuous_invFun := by
        have hc : Continuous (fun w : ↥(Metric.ball p r) => 1 / (r - ‖w.val - p‖)) :=
          continuous_const.div
            (continuous_const.sub (continuous_subtypeVal.sub continuous_const).norm)
            (fun w => (hpos w).ne')
        exact hc.smul (continuous_subtypeVal.sub continuous_const) }
  let emb : C(coordinateSpace n, ↥U) :=
    ⟨fun v => ⟨f.val (hball_homeo v).val, hball (hball_homeo v).prop⟩,
      (f.val.continuous.comp (continuous_subtypeVal.comp hball_homeo.continuous)).subtype_mk _⟩
  have hemb : IsOpenEmbedding emb := by
    have hcomp : IsOpenEmbedding (Subtype.val ∘ emb) := by
      have : (Subtype.val ∘ emb : coordinateSpace n → X) =
          f.val ∘ (Subtype.val : ↥(Metric.ball p r) → coordinateSpace n) ∘ hball_homeo := rfl
      rw [this]
      exact f.prop.comp (Metric.isOpen_ball.isOpenEmbedding_subtypeVal.comp
        hball_homeo.isOpenEmbedding)
    refine IsOpenEmbedding.of_continuous_injective_isOpenMap emb.continuous
      (fun u v huv => hcomp.injective (congrArg Subtype.val huv)) (fun V hV => ?_)
    rw [isOpen_induced_iff]
    refine ⟨(Subtype.val ∘ emb) '' V, hcomp.isOpenMap V hV, ?_⟩
    ext w
    simp [Subtype.ext_iff]
  refine ⟨⟨emb, hemb⟩, 0, ?_⟩
  apply Subtype.ext
  change f.val (p + (r / (1 + ‖(0 : coordinateSpace n)‖)) • 0) = x
  simpa using hp

/-- Every coordinate space `coordinateSpace n` carries a canonical single-chart Euclidean atlas. -/
theorem hasEuclideanAtlas_coordinateSpace (n : ℕ) :
    HasEuclideanAtlas (coordinateSpace n) n := fun x =>
  ⟨⟨ContinuousMap.id _, Homeomorph.refl _ |>.isOpenEmbedding⟩, x, rfl⟩

/-- **Invariance of dimension for Euclidean manifolds**: if a nonempty Hausdorff space `X` admits
both an `(n + 1)`-dimensional and an `(m + 1)`-dimensional Euclidean atlas, then `n = m`. -/
theorem invariance_of_dimension_atlas {X : Type*} [TopologicalSpace X] [T1Space X] [Nonempty X]
    {n m : ℕ} (hn : HasEuclideanAtlas X (n + 1)) (hm : HasEuclideanAtlas X (m + 1)) :
    n = m := by
  by_contra hne
  let x : X := Classical.arbitrary X
  have h1 : Nonempty (HomologyAt ℤ X {x} (n + 1) ≃ₗ[ℤ] ℤ) := HomologyAt.rank_one_top ℤ hn x
  have h2 : Subsingleton (HomologyAt ℤ X {x} (n + 1)) :=
    HomologyAt.vanishes_elsewhere ℤ hm x (n + 1) (by omega)
  have hZ : Subsingleton ℤ := h1.some.symm.injective.subsingleton
  exact zero_ne_one (Subsingleton.elim (0 : ℤ) 1)

/-- Bundled pillar package unifying `LocalHomology.RealLine`, `LocalHomology.Suspension`, and
`LocalHomology.EuclideanCharts` for a topological `(n + 1)`-manifold `X` over a ring `R`. -/
structure EuclideanLocalHomologyPackage (R : Type*) [CommRing R]
    (X : Type*) [TopologicalSpace X] [T1Space X] (n : ℕ) where
  /-- The underlying Euclidean atlas of open embeddings `ℝ^{n+1} ↪ X`. -/
  atlas : HasEuclideanAtlas X (n + 1)
  /-- Pointwise top-degree local homology trivialization `H_{n+1}(X, X \ {x}; R) ≃ₗ[R] R`. -/
  topEquiv : ∀ x : X, HomologyAt R X {x} (n + 1) ≃ₗ[R] R
  /-- Pointwise off-degree local homology vanishing `H_j(X, X \ {x}; R) = 0` for `j ≠ n + 1`. -/
  vanishes_elsewhere : ∀ x : X, ∀ j : ℕ, j ≠ n + 1 → Subsingleton (HomologyAt R X {x} j)
  /-- Real-line base case concentration. -/
  real_line_concentrated : ∀ t : ℝ,
    Nonempty (relativeHomology R (puncturedSet t) 1 ≃ₗ[R] R) ∧
      ∀ j : ℕ, j ≠ 1 → Subsingleton (relativeHomology R (puncturedSet t) j)
  /-- Model coordinate space concentration at every point. -/
  model_concentrated : ∀ p : coordinateSpace (n + 1),
    Nonempty (relativeHomology R (puncturedSet p) (n + 1) ≃ₗ[R] R) ∧
      ∀ j : ℕ, j ≠ n + 1 → Subsingleton (relativeHomology R (puncturedSet p) j)

/-- Canonical construction of `EuclideanLocalHomologyPackage` from any Euclidean atlas. -/
def EuclideanLocalHomologyPackage.ofAtlas {X : Type*} [TopologicalSpace X] [T1Space X] {n : ℕ}
    (atlas : HasEuclideanAtlas X (n + 1)) : EuclideanLocalHomologyPackage R X n where
  atlas := atlas
  topEquiv x := (HomologyAt.rank_one_top R atlas x).some
  vanishes_elsewhere x j hj := HomologyAt.vanishes_elsewhere R atlas x j hj
  real_line_concentrated := realLineLocalHomology_concentrated R
  model_concentrated := coordinatePoint_concentrated R n

/-- Homeomorphism transport of `EuclideanLocalHomologyPackage`. -/
def EuclideanLocalHomologyPackage.transport {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [T1Space X] [T1Space Y] {n : ℕ} (P : EuclideanLocalHomologyPackage R X n) (e : X ≃ₜ Y) :
    EuclideanLocalHomologyPackage R Y n :=
  EuclideanLocalHomologyPackage.ofAtlas R (hasEuclideanAtlas_of_homeomorph e P.atlas)

/-- Restriction of `EuclideanLocalHomologyPackage` to any open subset `U ⊆ X`. -/
def EuclideanLocalHomologyPackage.restrictOpen {X : Type*} [TopologicalSpace X] [T1Space X]
    {n : ℕ} (P : EuclideanLocalHomologyPackage R X n) {U : Set X} (hU : IsOpen U) :
    EuclideanLocalHomologyPackage R (↥U) n :=
  EuclideanLocalHomologyPackage.ofAtlas R (hasEuclideanAtlas_of_isOpen P.atlas hU)

end RadialProjectionAndCharts

end RealLineSuspensionEuclideanCharts

/-!
## Section 2: Local Boundaries, Compact Stalk Separation & Relative Solutions

We unify `LocalHomology.LocalBoundaries`, `LocalHomology.Stalks`, and
`LocalHomology.RelativeSolutions`, establishing the relative-chain lattice, open-neighborhood
persistence, affine torsor structure on `PrimitiveClass z K`, convex-patch stalk transport with
cocycle laws, and unique compact Mayer–Vietoris patching.
-/

section LocalBoundariesStalksRelativeSolutions

section RelativeChainLattice

variable {R X : Type*} [CommRing R] [TopologicalSpace X]

/-- Finite unions convert `complementChains` into finite infima of submodules. -/
theorem complementChains_biUnion {ι : Type*} (s : Finset ι) (F : ι → Set X) (n : ℕ) :
    complementChains R (⋃ i ∈ s, F i) n = s.inf (fun i => complementChains R (F i) n) := by
  classical
  induction s using Finset.induction with
  | empty =>
    simp only [Finset.notMem_empty, iUnion_of_empty, iUnion_empty, Finset.inf_empty]
    rw [complementChains, compl_empty]
    ext x
    simp [mem_supportedIn_univ]
  | insert i s hi ih =>
    rw [Finset.set_biUnion_insert, complementChains_union, ih, Finset.inf_insert]

/-- Relative cycles are antitone with respect to finite unions: a cycle over a union is a cycle
over each piece. -/
theorem cycles_biUnion_le {ι : Type*} (s : Finset ι) (F : ι → Set X) (n : ℕ) :
    cycles R (⋃ i ∈ s, F i) (n + 1) ≤ s.inf (fun i => cycles R (F i) (n + 1)) := by
  rw [Finset.le_inf_iff]
  intro i hi
  exact cycles_antitone (subset_biUnion_of_mem hi)

/-- A chain in degree `n + 1` is a relative cycle over a finite union iff it is a relative cycle
over every piece in the union. -/
theorem cycles_biUnion_eq {ι : Type*} (s : Finset ι) (F : ι → Set X) (n : ℕ) :
    cycles R (⋃ i ∈ s, F i) (n + 1) = s.inf (fun i => cycles R (F i) (n + 1)) := by
  apply le_antisymm (cycles_biUnion_le s F n)
  intro x hx
  rw [cycle_iff_relative_boundary_zero, IsPrimitive, sub_zero, complementChains_biUnion]
  rw [Submodule.mem_finsetInf]
  intro i hi
  have hxi : x ∈ cycles R (F i) (n + 1) := (Submodule.mem_finsetInf.mp hx) i hi
  simpa [cycle_iff_relative_boundary_zero, IsPrimitive] using hxi

/-- Relative boundaries are antitone under finite unions. -/
theorem boundaries_biUnion_le {ι : Type*} (s : Finset ι) (F : ι → Set X) (n : ℕ) :
    boundaries R (⋃ i ∈ s, F i) n ≤ s.inf (fun i => boundaries R (F i) n) := by
  rw [Finset.le_inf_iff]
  intro i hi
  exact boundaries_antitone (subset_biUnion_of_mem hi)

/-- `IsPrimitive` is closed under scaling the pair `(z, x)` by any ring scalar `r : R`. -/
theorem isPrimitive_smul {U : Set X} {n : ℕ} {z : Chains R X n} {x : Chains R X (n + 1)}
    (r : R) (h : IsPrimitive U z x) : IsPrimitive U (r • z) (r • x) := by
  unfold IsPrimitive at h ⊢
  rw [map_smul, ← smul_sub]
  exact Submodule.smul_mem _ r h

/-- `IsPrimitive` is additive in the pair `(z, x)`. -/
theorem isPrimitive_add {U : Set X} {n : ℕ} {z₁ z₂ : Chains R X n} {x₁ x₂ : Chains R X (n + 1)}
    (h₁ : IsPrimitive U z₁ x₁) (h₂ : IsPrimitive U z₂ x₂) :
    IsPrimitive U (z₁ + z₂) (x₁ + x₂) := by
  unfold IsPrimitive at h₁ h₂ ⊢
  rw [map_add]
  have heq : boundary R n x₁ + boundary R n x₂ - (z₁ + z₂) =
      (boundary R n x₁ - z₁) + (boundary R n x₂ - z₂) := by abel
  rw [heq]
  exact Submodule.add_mem _ h₁ h₂

/-- `IsPrimitive` is closed under negation in the pair `(z, x)`. -/
theorem isPrimitive_neg {U : Set X} {n : ℕ} {z : Chains R X n} {x : Chains R X (n + 1)}
    (h : IsPrimitive U z x) : IsPrimitive U (-z) (-x) := by
  simpa using isPrimitive_smul (-1 : R) h

/-- Adding a relative cycle to a relative primitive preserves the primitive property. -/
theorem isPrimitive_add_cycle {U : Set X} {n : ℕ} {z : Chains R X n} {x c : Chains R X (n + 1)}
    (hx : IsPrimitive U z x) (hc : c ∈ cycles R U (n + 1)) :
    IsPrimitive U z (x + c) := by
  refine relative_boundary_congr U ?_ hx
  simpa [add_sub_cancel_left] using hc

/-- A chain is a relative primitive of `z` over `U ∪ V` iff it is a relative primitive of `z`
over both `U` and `V`. -/
theorem isPrimitive_union_iff {U V : Set X} {n : ℕ} {z : Chains R X n} {x : Chains R X (n + 1)} :
    IsPrimitive (U ∪ V) z x ↔ IsPrimitive U z x ∧ IsPrimitive V z x := by
  unfold IsPrimitive
  rw [complementChains_union, Submodule.mem_inf]

/-- A chain is a relative primitive of `z` over a finite union iff it is a relative primitive over
each member of the union. -/
theorem isPrimitive_biUnion_iff {ι : Type*} (s : Finset ι) (F : ι → Set X) {n : ℕ}
    {z : Chains R X n} {x : Chains R X (n + 1)} :
    IsPrimitive (⋃ i ∈ s, F i) z x ↔ ∀ i ∈ s, IsPrimitive (F i) z x := by
  unfold IsPrimitive
  rw [complementChains_biUnion, Submodule.mem_finsetInf]

/-- Any two chains that differ by a relative boundary over `U` share the same `IsPrimitive U z`
status. -/
theorem isPrimitive_iff_of_sub_mem_boundaries {U : Set X} {n : ℕ} {z : Chains R X n}
    {x y : Chains R X (n + 1)} (hxy : x - y ∈ boundaries R U (n + 1)) :
    IsPrimitive U z x ↔ IsPrimitive U z y := by
  constructor
  · intro hx
    refine relative_boundary_congr U ?_ hx
    have : y - x = -(x - y) := by abel
    rw [this]
    exact Submodule.neg_mem _ (m_le R U (n + 1) hxy)
  · intro hy
    exact relative_boundary_congr U (m_le R U (n + 1) hxy) hy

end RelativeChainLattice

section PrimitiveTorsorAndStalks

variable {R X : Type*} [CommRing R] [TopologicalSpace X]

/-- Translating a `PrimitiveClass z K` by a relative homology class in `HomologyAt R X K (n + 1)`.
This equips `PrimitiveClass z K` with a canonical action of `HomologyAt R X K (n + 1)`. -/
def addHomologyClass {n : ℕ} (z : Chains R X n) (K : Set X)
    (α : HomologyAt R X K (n + 1)) (c : PrimitiveClass z K) : PrimitiveClass z K :=
  let rep := (complementComplex R K).quotientComplex.exists_representative (n + 1) α
  let q := rep.choose
  let hq : q ∈ (complementComplex R K).quotientComplex.Z (n + 1) := rep.choose_spec.choose
  let lift := (complementComplex R K).shortExact.sur (n + 1) q
  let a : Chains R X (n + 1) := lift.choose
  have ha : a ∈ cycles R K (n + 1) := by
    change (complementComplex R K).quotientMap.f (n + 1) lift.choose ∈
      (complementComplex R K).quotientComplex.Z (n + 1)
    rw [lift.choose_spec]
    exact hq
  let crep := PrimitiveClass.exists_representative z c
  PrimitiveClass.ofPrimitive z K (crep.choose + a)
    (isPrimitive_add_cycle crep.choose_spec.choose ha)

/-- Explicit formula for `addHomologyClass` on representatives: adding the class of a relative
cycle `a ∈ cycles R K (n + 1)` to `ofPrimitive z K x hx` yields `ofPrimitive z K (x + a) _`. -/
theorem addHomologyClass_ofPrimitive {n : ℕ} (z : Chains R X n) (K : Set X)
    {a x : Chains R X (n + 1)} (ha : a ∈ cycles R K (n + 1)) (hx : IsPrimitive K z x) :
    addHomologyClass z K
      ((complementComplex R K).quotientComplex.cl (quotientMap R K (n + 1) a) ha)
      (PrimitiveClass.ofPrimitive z K x hx) =
      PrimitiveClass.ofPrimitive z K (x + a) (isPrimitive_add_cycle hx ha) := by
  unfold addHomologyClass
  dsimp only
  rw [PrimitiveClass.equal_iff]
  set rep := (complementComplex R K).quotientComplex.exists_representative (n + 1)
    ((complementComplex R K).quotientComplex.cl (quotientMap R K (n + 1) a) ha)
  set lift := (complementComplex R K).shortExact.sur (n + 1) rep.choose
  set a' : Chains R X (n + 1) := lift.choose
  set crep := PrimitiveClass.exists_representative z (PrimitiveClass.ofPrimitive z K x hx)
  set x' : Chains R X (n + 1) := crep.choose
  have hxx' : x' - x ∈ boundaries R K (n + 1) :=
    (PrimitiveClass.equal_iff z x' x crep.choose_spec.choose hx).1 crep.choose_spec.choose_spec
  have haa' : a' - a ∈ boundaries R K (n + 1) := by
    have hqeq : quotientMap R K (n + 1) a' = rep.choose := lift.choose_spec
    have ha' : a' ∈ cycles R K (n + 1) := by
      change quotientMap R K (n + 1) a' ∈ (complementComplex R K).quotientComplex.Z (n + 1)
      rw [hqeq]
      exact rep.choose_spec.choose
    have hcl : (complementComplex R K).quotientComplex.cl (quotientMap R K (n + 1) a') ha' =
        (complementComplex R K).quotientComplex.cl (quotientMap R K (n + 1) a) ha := by
      have : (complementComplex R K).quotientComplex.cl (quotientMap R K (n + 1) a') ha' =
          (complementComplex R K).quotientComplex.cl rep.choose rep.choose_spec.choose := by
        congr 1
      exact this.trans rep.choose_spec.choose_spec
    have hdiff := ((complementComplex R K).quotientComplex.class_eq_iff ha' ha).1 hcl
    change quotientMap R K (n + 1) (a' - a) ∈
      (complementComplex R K).quotientComplex.boundarySubmodule (n + 1)
    rw [map_sub]
    exact hdiff
  have hsplit : x' + a' - (x + a) = (x' - x) + (a' - a) := by abel
  rw [hsplit]
  exact Submodule.add_mem _ hxx' haa'

/-- The difference of two primitive classes `c₁, c₂ : PrimitiveClass z K` determines a canonical
relative homology class in `HomologyAt R X K (n + 1)`. -/
def subPrimitiveClass {n : ℕ} (z : Chains R X n) (K : Set X)
    (c₁ c₂ : PrimitiveClass z K) : HomologyAt R X K (n + 1) :=
  let r₁ := PrimitiveClass.exists_representative z c₁
  let r₂ := PrimitiveClass.exists_representative z c₂
  (complementComplex R K).quotientComplex.cl
    (quotientMap R K (n + 1) (r₁.choose - r₂.choose))
    (difference_mem_cycles K r₁.choose_spec.choose r₂.choose_spec.choose)

/-- Explicit formula for `subPrimitiveClass` on chain representatives. -/
theorem subPrimitiveClass_ofPrimitive {n : ℕ} (z : Chains R X n) (K : Set X)
    {x y : Chains R X (n + 1)} (hx : IsPrimitive K z x) (hy : IsPrimitive K z y) :
    subPrimitiveClass z K (PrimitiveClass.ofPrimitive z K x hx)
      (PrimitiveClass.ofPrimitive z K y hy) =
      (complementComplex R K).quotientComplex.cl
        (quotientMap R K (n + 1) (x - y)) (difference_mem_cycles K hx hy) := by
  unfold subPrimitiveClass
  dsimp only
  apply ((complementComplex R K).quotientComplex.class_eq_iff _ _).2
  set r₁ := PrimitiveClass.exists_representative z (PrimitiveClass.ofPrimitive z K x hx)
  set r₂ := PrimitiveClass.exists_representative z (PrimitiveClass.ofPrimitive z K y hy)
  have h₁ : r₁.choose - x ∈ boundaries R K (n + 1) :=
    (PrimitiveClass.equal_iff z r₁.choose x r₁.choose_spec.choose hx).1 r₁.choose_spec.choose_spec
  have h₂ : r₂.choose - y ∈ boundaries R K (n + 1) :=
    (PrimitiveClass.equal_iff z r₂.choose y r₂.choose_spec.choose hy).1 r₂.choose_spec.choose_spec
  have hsub : quotientMap R K (n + 1) (r₁.choose - r₂.choose) -
      quotientMap R K (n + 1) (x - y) =
      quotientMap R K (n + 1) ((r₁.choose - x) - (r₂.choose - y)) := by
    rw [← map_sub]
    congr 1
    abel
  rw [hsub]
  exact Submodule.sub_mem _ h₁ h₂

/-- Torsor identity: translating `c₂` by `subPrimitiveClass z K c₁ c₂` recovers `c₁`. -/
theorem addHomologyClass_subPrimitiveClass {n : ℕ} (z : Chains R X n) (K : Set X)
    (c₁ c₂ : PrimitiveClass z K) :
    addHomologyClass z K (subPrimitiveClass z K c₁ c₂) c₂ = c₁ := by
  obtain ⟨x, hx, rfl⟩ := PrimitiveClass.exists_representative z c₁
  obtain ⟨y, hy, rfl⟩ := PrimitiveClass.exists_representative z c₂
  rw [subPrimitiveClass_ofPrimitive, addHomologyClass_ofPrimitive, PrimitiveClass.equal_iff]
  have : y + (x - y) - x = 0 := by abel
  rw [this]
  exact Submodule.zero_mem _

/-- Torsor identity: taking the difference of `addHomologyClass z K α c` and `c` recovers `α`. -/
theorem subPrimitiveClass_addHomologyClass {n : ℕ} (z : Chains R X n) (K : Set X)
    (α : HomologyAt R X K (n + 1)) (c : PrimitiveClass z K) :
    subPrimitiveClass z K (addHomologyClass z K α c) c = α := by
  obtain ⟨q, hq, rfl⟩ := (complementComplex R K).quotientComplex.exists_representative (n + 1) α
  obtain ⟨a, haq⟩ := (complementComplex R K).shortExact.sur (n + 1) q
  let a' : Chains R X (n + 1) := a
  have ha'q : quotientMap R K (n + 1) a' = q := haq
  have ha : a' ∈ cycles R K (n + 1) := by
    change quotientMap R K (n + 1) a' ∈ (complementComplex R K).quotientComplex.Z (n + 1)
    rwa [ha'q]
  obtain ⟨x, hx, rfl⟩ := PrimitiveClass.exists_representative z c
  have hcl : (complementComplex R K).quotientComplex.cl q hq =
      (complementComplex R K).quotientComplex.cl (quotientMap R K (n + 1) a') ha := by
    congr 1
    exact ha'q.symm
  rw [hcl, addHomologyClass_ofPrimitive, subPrimitiveClass_ofPrimitive]
  congr 1
  rw [add_sub_cancel_left]

/-- Adding zero in `HomologyAt R X K (n + 1)` acts as the identity on `PrimitiveClass z K`. -/
theorem addHomologyClass_zero {n : ℕ} (z : Chains R X n) (K : Set X) (c : PrimitiveClass z K) :
    addHomologyClass z K 0 c = c := by
  obtain ⟨x, hx, rfl⟩ := PrimitiveClass.exists_representative z c
  have h0 : (0 : Chains R X (n + 1)) ∈ cycles R K (n + 1) := Submodule.zero_mem _
  have hcl : (0 : HomologyAt R X K (n + 1)) =
      (complementComplex R K).quotientComplex.cl (quotientMap R K (n + 1) 0) h0 := by
    simp
  rw [hcl, addHomologyClass_ofPrimitive, PrimitiveClass.equal_iff]
  simp

/-- Associativity of the torsor action of `HomologyAt R X K (n + 1)` on `PrimitiveClass z K`. -/
theorem addHomologyClass_add {n : ℕ} (z : Chains R X n) (K : Set X)
    (α β : HomologyAt R X K (n + 1)) (c : PrimitiveClass z K) :
    addHomologyClass z K (α + β) c = addHomologyClass z K α (addHomologyClass z K β c) := by
  obtain ⟨qa, hqa, rfl⟩ := (complementComplex R K).quotientComplex.exists_representative (n + 1) α
  obtain ⟨qb, hqb, rfl⟩ := (complementComplex R K).quotientComplex.exists_representative (n + 1) β
  obtain ⟨a0, haq⟩ := (complementComplex R K).shortExact.sur (n + 1) qa
  obtain ⟨b0, hbq⟩ := (complementComplex R K).shortExact.sur (n + 1) qb
  let a : Chains R X (n + 1) := a0
  let b : Chains R X (n + 1) := b0
  have ha'q : quotientMap R K (n + 1) a = qa := haq
  have hb'q : quotientMap R K (n + 1) b = qb := hbq
  have ha : a ∈ cycles R K (n + 1) := by
    change quotientMap R K (n + 1) a ∈ (complementComplex R K).quotientComplex.Z (n + 1)
    rwa [ha'q]
  have hb : b ∈ cycles R K (n + 1) := by
    change quotientMap R K (n + 1) b ∈ (complementComplex R K).quotientComplex.Z (n + 1)
    rwa [hb'q]
  obtain ⟨x, hx, rfl⟩ := PrimitiveClass.exists_representative z c
  have hcla : (complementComplex R K).quotientComplex.cl qa hqa =
      (complementComplex R K).quotientComplex.cl (quotientMap R K (n + 1) a) ha := by
    congr 1; exact ha'q.symm
  have hclb : (complementComplex R K).quotientComplex.cl qb hqb =
      (complementComplex R K).quotientComplex.cl (quotientMap R K (n + 1) b) hb := by
    congr 1; exact hb'q.symm
  rw [hcla, hclb]
  have hab : a + b ∈ cycles R K (n + 1) := Submodule.add_mem _ ha hb
  have hsum : (complementComplex R K).quotientComplex.cl (quotientMap R K (n + 1) a) ha +
      (complementComplex R K).quotientComplex.cl (quotientMap R K (n + 1) b) hb =
      (complementComplex R K).quotientComplex.cl (quotientMap R K (n + 1) (a + b)) hab := by
    rw [← (complementComplex R K).quotientComplex.add_cl ha hb]
    have hqadd : quotientMap R K (n + 1) a + quotientMap R K (n + 1) b =
        quotientMap R K (n + 1) (a + b) :=
      (map_add (quotientMap R K (n + 1)) a b).symm
    simp only [hqadd]
  rw [hsum, addHomologyClass_ofPrimitive, addHomologyClass_ofPrimitive,
    addHomologyClass_ofPrimitive, PrimitiveClass.equal_iff]
  have : x + (a + b) - (x + b + a) = 0 := by abel
  rw [this]
  exact Submodule.zero_mem _

/-- Fixing an anchor `c₀ : PrimitiveClass z K` yields an explicit bijection between
`HomologyAt R X K (n + 1)` and `PrimitiveClass z K`. -/
def primitiveClassEquivHomologyAt {n : ℕ} (z : Chains R X n) (K : Set X)
    (c₀ : PrimitiveClass z K) :
    HomologyAt R X K (n + 1) ≃ PrimitiveClass z K where
  toFun α := addHomologyClass z K α c₀
  invFun c := subPrimitiveClass z K c c₀
  left_inv α := subPrimitiveClass_addHomologyClass z K α c₀
  right_inv c := addHomologyClass_subPrimitiveClass z K c c₀

/-- For `z = 0`, `PrimitiveClass (0 : Chains R X n) K` is canonically in bijection with
`HomologyAt R X K (n + 1)` using the zero chain anchor. -/
def zeroPrimitiveClassEquivHomologyAt (R : Type*) [CommRing R] {X : Type*} [TopologicalSpace X]
    (K : Set X) (n : ℕ) :
    HomologyAt R X K (n + 1) ≃ PrimitiveClass (0 : Chains R X n) K :=
  primitiveClassEquivHomologyAt (0 : Chains R X n) K
    (PrimitiveClass.ofPrimitive 0 K 0 (by simp [IsPrimitive]))

/-- Restriction of `PrimitiveClass` along `K ⊆ K` is the identity. -/
theorem restrictClass_refl {n : ℕ} (z : Chains R X n) (K : Set X) (c : PrimitiveClass z K) :
    PrimitiveClass.restrictClass z (Subset.refl K) c = c := by
  obtain ⟨x, hx, rfl⟩ := PrimitiveClass.exists_representative z c
  rfl

/-- `restrictClass` is equivariant with respect to the torsor action of `HomologyAt`. -/
theorem restrictClass_addHomologyClass {n : ℕ} (z : Chains R X n) {L K : Set X} (hLK : L ⊆ K)
    (α : HomologyAt R X K (n + 1)) (c : PrimitiveClass z K) :
    PrimitiveClass.restrictClass z hLK (addHomologyClass z K α c) =
      addHomologyClass z L
        ((Subcomplex.extend (subcomplex_mono (R := R) (compl_subset_compl.mpr hLK))).homologyMap
          (n + 1) α)
        (PrimitiveClass.restrictClass z hLK c) := by
  obtain ⟨q, hq, rfl⟩ := (complementComplex R K).quotientComplex.exists_representative (n + 1) α
  obtain ⟨a0, haq⟩ := (complementComplex R K).shortExact.sur (n + 1) q
  let a : Chains R X (n + 1) := a0
  have ha'q : quotientMap R K (n + 1) a = q := haq
  have ha : a ∈ cycles R K (n + 1) := by
    change quotientMap R K (n + 1) a ∈ (complementComplex R K).quotientComplex.Z (n + 1)
    rwa [ha'q]
  obtain ⟨x, hx, rfl⟩ := PrimitiveClass.exists_representative z c
  have hcl : (complementComplex R K).quotientComplex.cl q hq =
      (complementComplex R K).quotientComplex.cl (quotientMap R K (n + 1) a) ha := by
    congr 1; exact ha'q.symm
  have hmap : (Subcomplex.extend
      (subcomplex_mono (R := R) (compl_subset_compl.mpr hLK))).homologyMap (n + 1)
      ((complementComplex R K).quotientComplex.cl (quotientMap R K (n + 1) a) ha) =
      (complementComplex R L).quotientComplex.cl (quotientMap R L (n + 1) a)
        (cycles_antitone hLK ha) :=
    rfl
  rw [hcl, addHomologyClass_ofPrimitive, hmap, PrimitiveClass.restrict_class_of_chain,
    PrimitiveClass.restrict_class_of_chain, addHomologyClass_ofPrimitive]

/-- On a Hausdorff space with a Euclidean atlas, `HomologyAt.DetectsBoundaries` implies stalk
injectivity of `HomologyAt R X K (n + 1)` for every compact set `K`: a relative class whose
stalk restriction vanishes at every `p ∈ K` is zero. -/
theorem homologyAt_eq_zero_of_stalks [T2Space X] {n : ℕ} (H : HasEuclideanAtlas X (n + 1))
    {K : Set X} (hK : IsCompact K) (α : HomologyAt R X K (n + 1))
    (hstalk : ∀ p, ∀ hp : p ∈ K,
      (Subcomplex.extend (subcomplex_mono (R := R)
        (compl_subset_compl.mpr (singleton_subset_iff.mpr hp)))).homologyMap (n + 1) α = 0) :
    α = 0 := by
  let e := zeroPrimitiveClassEquivHomologyAt R K n
  apply e.injective
  refine PrimitiveClass.compatible (0 : Chains R X n) H hK fun p hp => ?_
  have h1 : PrimitiveClass.toLocalHomology (0 : Chains R X n) hp (e α) =
      addHomologyClass (0 : Chains R X n) {p}
        ((Subcomplex.extend (subcomplex_mono (R := R)
          (compl_subset_compl.mpr (singleton_subset_iff.mpr hp)))).homologyMap (n + 1) α)
        (PrimitiveClass.toLocalHomology (0 : Chains R X n) hp
          (PrimitiveClass.ofPrimitive 0 K 0 (by simp [IsPrimitive]))) :=
    restrictClass_addHomologyClass (0 : Chains R X n) (singleton_subset_iff.mpr hp) α _
  have h2 : PrimitiveClass.toLocalHomology (0 : Chains R X n) hp (e 0) =
      PrimitiveClass.toLocalHomology (0 : Chains R X n) hp
        (PrimitiveClass.ofPrimitive 0 K 0 (by simp [IsPrimitive])) := by
    dsimp [e, zeroPrimitiveClassEquivHomologyAt, primitiveClassEquivHomologyAt]
    rw [addHomologyClass_zero]
  rw [h1, hstalk p hp, addHomologyClass_zero, h2]

/-- **Unique Mayer–Vietoris patching on compact sets**: given two compact subsets `K, L` of a
Hausdorff `(n + 1)`-manifold and primitive classes agreeing on `K ∩ L`, there exists a *unique*
primitive class on `K ∪ L` restricting to both. -/
theorem existsUnique_glue_compact [T2Space X] {n : ℕ} (z : Chains R X n)
    (H : HasEuclideanAtlas X (n + 1)) {K L : Set X} (hK : IsCompact K) (hL : IsCompact L)
    (x : PrimitiveClass z K) (y : PrimitiveClass z L)
    (hagree : PrimitiveClass.restrictClass z inter_subset_left x =
      PrimitiveClass.restrictClass z inter_subset_right y) :
    ∃! a : PrimitiveClass z (K ∪ L),
      PrimitiveClass.restrictClass z subset_union_left a = x ∧
      PrimitiveClass.restrictClass z subset_union_right a = y := by
  obtain ⟨a, haK, haL⟩ := PrimitiveClass.glue z hK.isClosed hL.isClosed x y hagree
  refine ⟨a, ⟨haK, haL⟩, ?_⟩
  rintro b ⟨hbK, hbL⟩
  refine PrimitiveClass.compatible z H (hK.union hL) fun p hp => ?_
  rcases hp with hpK | hpL
  · have h1 := PrimitiveClass.restriction_comp z (singleton_subset_iff.mpr hpK) subset_union_left b
    have h2 := PrimitiveClass.restriction_comp z (singleton_subset_iff.mpr hpK) subset_union_left a
    change PrimitiveClass.restrictClass z (singleton_subset_iff.mpr (Or.inl hpK)) b =
      PrimitiveClass.restrictClass z (singleton_subset_iff.mpr (Or.inl hpK)) a
    rw [← h1, ← h2, hbK, haK]
  · have h1 := PrimitiveClass.restriction_comp z (singleton_subset_iff.mpr hpL) subset_union_right b
    have h2 := PrimitiveClass.restriction_comp z (singleton_subset_iff.mpr hpL) subset_union_right a
    change PrimitiveClass.restrictClass z (singleton_subset_iff.mpr (Or.inr hpL)) b =
      PrimitiveClass.restrictClass z (singleton_subset_iff.mpr (Or.inr hpL)) a
    rw [← h1, ← h2, hbL, haL]

/-- Finite-intersection closure for `ConvexPatch`: any nonempty finite intersection of convex
patches in the same chart `f` is again a `ConvexPatch f`. -/
theorem convexPatch_biInter {ι : Type*} {n : ℕ} {f : EuclideanChart X (n + 1)}
    (s : Finset ι) (hs : s.Nonempty) (F : ι → Set X) (hF : ∀ i ∈ s, ConvexPatch f (F i)) :
    ConvexPatch f (⋂ i ∈ s, F i) := by
  classical
  induction s using Finset.induction with
  | empty => exact (Finset.not_nonempty_empty hs).elim
  | insert i s hi ih =>
    rw [Finset.set_biInter_insert]
    rcases s.eq_empty_or_nonempty with rfl | hsn
    · simpa using hF i (Finset.mem_insert_self i ∅)
    · exact (hF i (Finset.mem_insert_self i s)).inter
        (ih hsn fun j hj => hF j (Finset.mem_insert_of_mem hj))

/-- Transport of a `ConvexPatch` along a homeomorphism `e : X ≃ₜ Y`. -/
theorem convexPatch_transport {Y : Type*} [TopologicalSpace Y] {n : ℕ}
    (e : X ≃ₜ Y) {f : EuclideanChart X (n + 1)} {K : Set X} (hK : ConvexPatch f K) :
    ConvexPatch (euclideanChartTransport e f) (e '' K) := by
  obtain ⟨A, hAcomp, hAconv, rfl⟩ := hK.exists_compact_convex
  refine ⟨A, hAcomp, hAconv, ?_⟩
  ext y
  simp [euclideanChartTransport]

/-- Canonical stalk-to-stalk equivalence across any convex patch `K` containing `x` and `y`,
obtained by inverting `PrimitiveClass.bijective_toStalk` at `x` and restricting to `y`. -/
def patchStalkEquiv [T2Space X] {n : ℕ} (z : Chains R X n) {f : EuclideanChart X (n + 1)}
    {K : Set X} (hz : z ∈ cycles R K n) (hK : ConvexPatch f K) {x y : X}
    (hx : x ∈ K) (hy : y ∈ K) :
    PrimitiveClass z {x} ≃ PrimitiveClass z {y} :=
  (Equiv.ofBijective _ (PrimitiveClass.bijective_toStalk z hz hK hx)).symm.trans
    (Equiv.ofBijective _ (PrimitiveClass.bijective_toStalk z hz hK hy))

/-- Reflexivity cocycle law: `patchStalkEquiv` from `x` to `x` is the identity equivalence. -/
theorem patchStalkEquiv_refl [T2Space X] {n : ℕ} (z : Chains R X n) {f : EuclideanChart X (n + 1)}
    {K : Set X} (hz : z ∈ cycles R K n) (hK : ConvexPatch f K) {x : X} (hx : x ∈ K) :
    patchStalkEquiv z hz hK hx hx = Equiv.refl _ := by
  ext c
  simp [patchStalkEquiv]

/-- Symmetry cocycle law: the inverse of `patchStalkEquiv` from `x` to `y` is `patchStalkEquiv`
from `y` to `x`. -/
theorem patchStalkEquiv_symm [T2Space X] {n : ℕ} (z : Chains R X n) {f : EuclideanChart X (n + 1)}
    {K : Set X} (hz : z ∈ cycles R K n) (hK : ConvexPatch f K) {x y : X}
    (hx : x ∈ K) (hy : y ∈ K) :
    (patchStalkEquiv z hz hK hx hy).symm = patchStalkEquiv z hz hK hy hx := by
  ext c
  simp [patchStalkEquiv]

/-- Transitivity cocycle law: `patchStalkEquiv` composes cleanly across triples `x, y, w ∈ K`. -/
theorem patchStalkEquiv_trans [T2Space X] {n : ℕ} (z : Chains R X n) {f : EuclideanChart X (n + 1)}
    {K : Set X} (hz : z ∈ cycles R K n) (hK : ConvexPatch f K) {x y w : X}
    (hx : x ∈ K) (hy : y ∈ K) (hw : w ∈ K) :
    (patchStalkEquiv z hz hK hx hy).trans (patchStalkEquiv z hz hK hy hw) =
      patchStalkEquiv z hz hK hx hw := by
  ext c
  simp [patchStalkEquiv]

/-- Evaluating `patchStalkEquiv` on the stalk restriction of a patch class `c : PrimitiveClass z K`
recovers its restriction at the target point `y`. -/
theorem patchStalkEquiv_toLocalHomology [T2Space X] {n : ℕ} (z : Chains R X n)
    {f : EuclideanChart X (n + 1)} {K : Set X} (hz : z ∈ cycles R K n) (hK : ConvexPatch f K)
    {x y : X} (hx : x ∈ K) (hy : y ∈ K) (c : PrimitiveClass z K) :
    patchStalkEquiv z hz hK hx hy (PrimitiveClass.toLocalHomology z hx c) =
      PrimitiveClass.toLocalHomology z hy c := by
  dsimp [patchStalkEquiv]
  have h : (Equiv.ofBijective (PrimitiveClass.toLocalHomology z hx)
      (PrimitiveClass.bijective_toStalk z hz hK hx)).symm
      (PrimitiveClass.toLocalHomology z hx c) = c :=
    Equiv.symm_apply_apply
      (Equiv.ofBijective (PrimitiveClass.toLocalHomology z hx)
        (PrimitiveClass.bijective_toStalk z hz hK hx)) c
  rw [h]

/-- Bundled pillar package unifying `LocalHomology.LocalBoundaries`, `LocalHomology.Stalks`, and
`LocalHomology.RelativeSolutions` on a Hausdorff `(n + 1)`-manifold `X`. -/
structure CompactStalkPrimitivePackage (R : Type*) [CommRing R]
    (X : Type*) [TopologicalSpace X] [T2Space X] (n : ℕ) where
  /-- The underlying Euclidean atlas. -/
  atlas : HasEuclideanAtlas X (n + 1)
  /-- Torsor bijection identifying `HomologyAt R X K (n + 1)` with `PrimitiveClass z K` given an
  anchor. -/
  torsorEquiv : ∀ (z : Chains R X n) (K : Set X),
    PrimitiveClass z K → (HomologyAt R X K (n + 1) ≃ PrimitiveClass z K)
  /-- Every compact subset detects boundaries stalkwise in degrees `≥ n + 1`. -/
  detects_compact : ∀ {K : Set X}, IsCompact K → HomologyAt.DetectsBoundaries R n K
  /-- Relative homology of every compact subset vanishes strictly above degree `n + 1`. -/
  vanishes_above : ∀ {K : Set X}, IsCompact K → ∀ j : ℕ, n + 1 < j →
    Subsingleton (HomologyAt R X K j)
  /-- Relative homology classes on compact sets are detected by their stalk restrictions. -/
  stalk_injective : ∀ {K : Set X}, IsCompact K → ∀ α : HomologyAt R X K (n + 1),
    (∀ p, ∀ hp : p ∈ K,
      (Subcomplex.extend (subcomplex_mono (R := R)
        (compl_subset_compl.mpr (singleton_subset_iff.mpr hp)))).homologyMap (n + 1) α = 0) →
      α = 0
  /-- Unique compact Mayer–Vietoris patching of `PrimitiveClass`. -/
  existsUnique_glue : ∀ (z : Chains R X n) {K L : Set X}, IsCompact K → IsCompact L →
    ∀ (x : PrimitiveClass z K) (y : PrimitiveClass z L),
      PrimitiveClass.restrictClass z inter_subset_left x =
        PrimitiveClass.restrictClass z inter_subset_right y →
      ∃! a : PrimitiveClass z (K ∪ L),
        PrimitiveClass.restrictClass z subset_union_left a = x ∧
        PrimitiveClass.restrictClass z subset_union_right a = y
  /-- Pointwise nonemptiness of primitive stalks for every global `n`-cycle `z`. -/
  stalk_nonempty : ∀ (z : Chains R X n), z ∈ (singularComplex R X).Z n →
    ∀ x : X, Nonempty (PrimitiveClass z {x})

/-- Canonical construction of `CompactStalkPrimitivePackage` from a Euclidean atlas. -/
def CompactStalkPrimitivePackage.ofAtlas (R : Type*) [CommRing R]
    {X : Type*} [TopologicalSpace X] [T2Space X] {n : ℕ}
    (atlas : HasEuclideanAtlas X (n + 1)) : CompactStalkPrimitivePackage R X n where
  atlas := atlas
  torsorEquiv z K c₀ := primitiveClassEquivHomologyAt z K c₀
  detects_compact hK := HomologyAt.detects_compact R atlas hK
  vanishes_above hK j hj := HomologyAt.subsingleton_above_dimension R atlas hK j hj
  stalk_injective hK α hstalk := homologyAt_eq_zero_of_stalks atlas hK α hstalk
  existsUnique_glue := fun z {_ _} hK hL x y hagree =>
    existsUnique_glue_compact z atlas hK hL x y hagree
  stalk_nonempty z hz x := PrimitiveClass.stalk_nonempty z atlas hz x

end PrimitiveTorsorAndStalks

end LocalBoundariesStalksRelativeSolutions

/-!
## Section 3: Covering Space of Primitive Germs, Monodromy, Global Sections & Orientation Duality

We unify `LocalHomology.CoveringSpace`, `LocalHomology.GlobalSections`, and
`LocalHomology.Orientation`, and build a direct cross-leaf bridge to `VanKampen.Paths` via
covering-space path-lifting monodromy on `PrimitiveGerms z`.
-/

section CoveringSpaceGlobalSectionsOrientation

section PrimitiveGermsMonodromy

variable {R X : Type*} [CommRing R] [TopologicalSpace X]

/-- The fiber `PrimitiveGerms.basepoint ⁻¹' {x}` over `x : X` is canonically in bijection with
the stalk `PrimitiveClass z {x}`. -/
def germFiberEquiv {n : ℕ} (z : Chains R X n) (x : X) :
    (PrimitiveGerms.basepoint (z := z) ⁻¹' {x}) ≃ PrimitiveClass z {x} where
  toFun g := g.prop ▸ g.val.value
  invFun c := ⟨⟨x, c⟩, rfl⟩
  left_inv g := by
    rcases g with ⟨⟨b, v⟩, hg⟩
    change b = x at hg
    subst hg
    rfl
  right_inv _ := rfl

/-- Applying `germFiberEquiv` to `⟨⟨x, c⟩, rfl⟩` returns `c`. -/
theorem germFiberEquiv_mk {n : ℕ} (z : Chains R X n) (x : X) (c : PrimitiveClass z {x}) :
    germFiberEquiv z x ⟨⟨x, c⟩, rfl⟩ = c :=
  rfl

/-- Applying `(germFiberEquiv z x).symm` to `c` yields `⟨⟨x, c⟩, rfl⟩`. -/
theorem germFiberEquiv_symm_apply {n : ℕ} (z : Chains R X n) (x : X) (c : PrimitiveClass z {x}) :
    (germFiberEquiv z x).symm c = ⟨⟨x, c⟩, rfl⟩ :=
  rfl

/-- The local trivialization over `interior K` for a convex patch `K` upgrades to a homeomorphism
onto the preimage `basepoint ⁻¹' interior K`. -/
def localTrivializationHomeomorph [T2Space X] {n : ℕ} (z : Chains R X n)
    (hz : z ∈ (singularComplex R X).Z n) {f : EuclideanChart X (n + 1)} {K : Set X}
    (hK : ConvexPatch f K) :
    (↥(interior K) × PrimitiveClass z K) ≃ₜ ↥(PrimitiveGerms.basepoint (z := z) ⁻¹' interior K) :=
  ((PrimitiveGerms.isOpenEmbedding_localTrivialization z hz f hK).isEmbedding.toHomeomorph).trans
    (Homeomorph.setCongr (PrimitiveGerms.range_localTrivialization z hz f hK))

/-- **Cross-leaf bridge (`LocalHomology.CoveringSpace` ↔ `VanKampen.Paths`)**:
For any global `n`-cycle `z` on a Hausdorff `(n + 1)`-manifold `X`, covering-space path lifting
in `PrimitiveGerms z` defines a canonical bijection between stalks along any path homotopy class
`p : VanKampen.Arrow x y`. -/
def germTransport [T2Space X] {n : ℕ} (z : Chains R X n) (hz : z ∈ (singularComplex R X).Z n)
    (H : HasEuclideanAtlas X (n + 1)) {x y : X} (p : VanKampen.Arrow x y) :
    PrimitiveClass z {x} ≃ PrimitiveClass z {y} :=
  let cov := PrimitiveGerms.isCoveringMap_projection z hz H
  (germFiberEquiv z x).symm.trans
    ((Equiv.ofBijective _ (cov.monodromy_bijective p)).trans (germFiberEquiv z y))

/-- Reflexivity of covering-space stalk transport: transporting along the constant path class
`refl x` is the identity on `PrimitiveClass z {x}`. -/
theorem germTransport_refl [T2Space X] {n : ℕ} (z : Chains R X n)
    (hz : z ∈ (singularComplex R X).Z n) (H : HasEuclideanAtlas X (n + 1)) (x : X) :
    germTransport z hz H (Path.Homotopic.Quotient.refl x) = Equiv.refl _ := by
  ext c
  dsimp [germTransport]
  rw [IsCoveringMap.monodromy_refl]
  rfl

/-- Functoriality of covering-space stalk transport: transporting along a concatenated path class
`p ▷ q` equals transporting along `p` followed by transporting along `q`. -/
theorem germTransport_trans [T2Space X] {n : ℕ} (z : Chains R X n)
    (hz : z ∈ (singularComplex R X).Z n) (H : HasEuclideanAtlas X (n + 1))
    {x y w : X} (p : VanKampen.Arrow x y) (q : VanKampen.Arrow y w) :
    germTransport z hz H (p.trans q) =
      (germTransport z hz H p).trans (germTransport z hz H q) := by
  ext c
  dsimp [germTransport]
  rw [IsCoveringMap.monodromy_trans_apply]
  congr 2
  exact (Equiv.symm_apply_apply (germFiberEquiv z y) _).symm

/-- Reversing a path class inverts covering-space stalk transport. -/
theorem germTransport_symm [T2Space X] {n : ℕ} (z : Chains R X n)
    (hz : z ∈ (singularComplex R X).Z n) (H : HasEuclideanAtlas X (n + 1))
    {x y : X} (p : VanKampen.Arrow x y) :
    germTransport z hz H p.symm = (germTransport z hz H p).symm := by
  apply Equiv.symm_bijective.injective
  ext c
  have hcomp : (germTransport z hz H p.symm).trans (germTransport z hz H p) = Equiv.refl _ := by
    rw [← germTransport_trans z hz H p.symm p, Path.Homotopic.Quotient.symm_trans,
      germTransport_refl]
  have h1 := Equiv.congr_fun hcomp ((germTransport z hz H p.symm).symm c)
  simpa using h1.symm

/-- **Agreement of covering monodromy with local sections**: if a path `γ : Path x y` stays inside
the interior of a set `K` carrying a class `c : PrimitiveClass z K`, then `germTransport` along
`⟦γ⟧` sends the stalk of `c` at `x` to the stalk of `c` at `y`. -/
theorem germTransport_of_mem_interior [T2Space X] {n : ℕ} (z : Chains R X n)
    (hz : z ∈ (singularComplex R X).Z n) (H : HasEuclideanAtlas X (n + 1))
    {K : Set X} (c : PrimitiveClass z K) {x y : X} (γ : Path x y)
    (hγ : ∀ t : I, γ t ∈ interior K) :
    germTransport z hz H (Path.Homotopic.Quotient.mk γ)
      (PrimitiveClass.toLocalHomology z (interior_subset (by simpa using hγ 0)) c) =
      PrimitiveClass.toLocalHomology z (interior_subset (by simpa using hγ 1)) c := by
  let cov := PrimitiveGerms.isCoveringMap_projection z hz H
  let Γ : C(I, PrimitiveGerms z) :=
    ⟨fun t => PrimitiveGerms.localSection z c ⟨γ t, hγ t⟩,
      (PrimitiveGerms.continuous_section z c).comp (γ.continuous.subtype_mk hγ)⟩
  have hΓ_lifts : PrimitiveGerms.basepoint ∘ Γ = γ := by
    funext t
    rfl
  have hofClass_eq : ∀ {a b : X} (ha : a ∈ K) (hb : b ∈ K), a = b →
      PrimitiveGerms.ofClass z K a ha c = PrimitiveGerms.ofClass z K b hb c := by
    rintro a _ ha hb rfl
    rfl
  have hΓ_zero : Γ 0 = ((germFiberEquiv z x).symm
      (PrimitiveClass.toLocalHomology z (interior_subset (by simpa using hγ 0)) c)).val :=
    hofClass_eq (interior_subset (hγ 0)) (interior_subset (by simpa using hγ 0)) γ.source
  have hmono : cov.monodromy (Path.Homotopic.Quotient.mk γ)
      ((germFiberEquiv z x).symm
        (PrimitiveClass.toLocalHomology z (interior_subset (by simpa using hγ 0)) c)) =
      ⟨Γ 1, γ.target⟩ := by
    apply Subtype.ext
    exact cov.monodromy_eq_apply_one hΓ_lifts hΓ_zero
  dsimp [germTransport]
  rw [hmono]
  have hΓ_one : Γ 1 = PrimitiveGerms.ofClass z K y (interior_subset (by simpa using hγ 1)) c :=
    hofClass_eq (interior_subset (hγ 1)) (interior_subset (by simpa using hγ 1)) γ.target
  have hfib : (⟨Γ 1, γ.target⟩ : PrimitiveGerms.basepoint (z := z) ⁻¹' {y}) =
      (germFiberEquiv z y).symm
        (PrimitiveClass.toLocalHomology z (interior_subset (by simpa using hγ 1)) c) :=
    Subtype.ext hΓ_one
  rw [hfib, Equiv.apply_symm_apply]

/-- **Cross-leaf monodromy representation** (`LocalHomology.CoveringSpace` → `VanKampen.Paths`):
loop traversal in `VanKampen.Loops X x` acts on the stalk `PrimitiveClass z {x}` via an
explicit group homomorphism into `(Equiv.Perm (PrimitiveClass z {x}))ᵐᵒᵖ`. -/
def germMonodromy [T2Space X] {n : ℕ} (z : Chains R X n) (hz : z ∈ (singularComplex R X).Z n)
    (H : HasEuclideanAtlas X (n + 1)) (x : X) :
    VanKampen.Loops X x →* (Equiv.Perm (PrimitiveClass z {x}))ᵐᵒᵖ where
  toFun p := MulOpposite.op (germTransport z hz H (VanKampen.toPathClass p))
  map_one' := by
    rw [VanKampen.toPathClass_one, germTransport_refl]
    rfl
  map_mul' p q := by
    rw [VanKampen.toPathClass_mul, germTransport_trans]
    apply MulOpposite.unop_injective
    ext c
    rfl

/-- Compatibility of `germMonodromy` with basepoint change along a path class `p : Arrow x y`:
conjugating the monodromy at `y` by `germTransport p` recovers the monodromy at `x`. -/
theorem germMonodromy_changeBasepoint [T2Space X] {n : ℕ} (z : Chains R X n)
    (hz : z ∈ (singularComplex R X).Z n) (H : HasEuclideanAtlas X (n + 1))
    {x y : X} (p : VanKampen.Arrow x y) (u : VanKampen.Loops X y) :
    MulOpposite.unop (germMonodromy z hz H x (VanKampen.changeBasepoint p u)) =
      (germTransport z hz H p).trans
        ((MulOpposite.unop (germMonodromy z hz H y u)).trans (germTransport z hz H p).symm) := by
  change germTransport z hz H (p.trans ((VanKampen.toPathClass u).trans p.symm)) = _
  rw [germTransport_trans, germTransport_trans, germTransport_symm]
  rfl

/-- On a path-connected manifold, `germMonodromy` at `x₀` induces a `VanKampen.Transport` on `X`
valued in `(Equiv.Perm (PrimitiveClass z {x₀}))ᵐᵒᵖ`. -/
def germMonodromyTransport [T2Space X] [PathConnectedSpace X] {n : ℕ}
    (z : Chains R X n) (hz : z ∈ (singularComplex R X).Z n)
    (H : HasEuclideanAtlas X (n + 1)) (x₀ : X) :
    VanKampen.Transport X (Equiv.Perm (PrimitiveClass z {x₀}))ᵐᵒᵖ :=
  VanKampen.Transport.ofLoops (germMonodromy z hz H x₀)

/-- Restricting `germMonodromyTransport` to loops at `x₀` recovers `germMonodromy`. -/
theorem germMonodromyTransport_loops [T2Space X] [PathConnectedSpace X] {n : ℕ}
    (z : Chains R X n) (hz : z ∈ (singularComplex R X).Z n)
    (H : HasEuclideanAtlas X (n + 1)) (x₀ : X) :
    (germMonodromyTransport z hz H x₀).loops x₀ = germMonodromy z hz H x₀ :=
  VanKampen.Transport.loops_ofLoops _

/-- Over a simply connected manifold, covering-space stalk transport is path-independent: any two
path classes between `x` and `y` induce the exact same stalk bijection. -/
theorem germTransport_eq_of_simplyConnected [T2Space X] [SimplyConnectedSpace X] {n : ℕ}
    (z : Chains R X n) (hz : z ∈ (singularComplex R X).Z n) (H : HasEuclideanAtlas X (n + 1))
    {x y : X} (p q : VanKampen.Arrow x y) :
    germTransport z hz H p = germTransport z hz H q := by
  rw [Subsingleton.elim p q]

/-- Over a simply connected manifold, `germMonodromy` is the trivial homomorphism. -/
theorem germMonodromy_trivial_of_simplyConnected [T2Space X] [SimplyConnectedSpace X] {n : ℕ}
    (z : Chains R X n) (hz : z ∈ (singularComplex R X).Z n) (H : HasEuclideanAtlas X (n + 1))
    (x : X) (u : VanKampen.Loops X x) :
    germMonodromy z hz H x u = 1 := by
  have h1 : VanKampen.toPathClass u = Path.Homotopic.Quotient.refl x := Subsingleton.elim _ _
  have hu : u = 1 := VanKampen.toPathClass_injective x (by simpa using h1)
  rw [hu, map_one]

end PrimitiveGermsMonodromy

section GlobalSectionsAndOrientation

variable {R X : Type*} [CommRing R] [TopologicalSpace X]

/-- The type of continuous global sections of the covering projection
`PrimitiveGerms.basepoint : PrimitiveGerms z → X`. -/
abbrev GlobalGermSection {n : ℕ} (z : Chains R X n) : Type _ :=
  { F : C(X, PrimitiveGerms z) // ∀ x : X, (F x).basepoint = x }

/-- On a compact Hausdorff `(n + 1)`-manifold, a continuous section representing a compact set `K`
determines a *unique* `PrimitiveClass z K`. -/
theorem representsSection_unique [T2Space X] {n : ℕ} {z : Chains R X n}
    (H : HasEuclideanAtlas X (n + 1)) {F : C(X, PrimitiveGerms z)} {K : Set X} (hK : IsCompact K)
    {a b : PrimitiveClass z K}
    (ha : PrimitiveClass.RepresentsSection F a) (hb : PrimitiveClass.RepresentsSection F b) :
    a = b :=
  PrimitiveClass.compatible z H hK fun p hp =>
    (PrimitiveGerms.mk_eq_iff z).1 ((ha p hp).trans (hb p hp).symm)

/-- On a compact Hausdorff `(n + 1)`-manifold, every global `n`-cycle `z` yields an exact
bijection between `PrimitiveClass z univ` and continuous global sections `GlobalGermSection z`. -/
def globalPrimitiveEquivSection [T2Space X] [CompactSpace X] {n : ℕ}
    (z : Chains R X n) (hz : z ∈ (singularComplex R X).Z n)
    (H : HasEuclideanAtlas X (n + 1)) :
    PrimitiveClass z univ ≃ GlobalGermSection z :=
  Equiv.ofBijective
    (fun c => ⟨PrimitiveClass.globalSection z c, fun _ => rfl⟩)
    ⟨fun a b h =>
      PrimitiveClass.compatible z H isCompact_univ fun p _ =>
        (PrimitiveGerms.mk_eq_iff z).1 (by
          have h' : PrimitiveClass.globalSection z a = PrimitiveClass.globalSection z b :=
            congrArg Subtype.val h
          exact DFunLike.congr_fun h' p),
     fun ⟨F, hF⟩ => by
      obtain ⟨c, hc⟩ := PrimitiveClass.represented_compact H F hz hF isCompact_univ
      refine ⟨c, Subtype.ext (ContinuousMap.ext fun x => ?_)⟩
      exact hc x (mem_univ x)⟩

/-- On a compact Hausdorff simply connected locally path-connected `(n + 1)`-manifold, global
sections are in canonical bijection with the stalk `PrimitiveClass z {x}` at any basepoint `x`. -/
def globalSectionEquivStalk [T2Space X] [CompactSpace X] [SimplyConnectedSpace X]
    [LocallyPathConnectedSpace X] {n : ℕ} (z : Chains R X n)
    (hz : z ∈ (singularComplex R X).Z n) (H : HasEuclideanAtlas X (n + 1)) (x : X) :
    GlobalGermSection z ≃ PrimitiveClass z {x} :=
  (globalPrimitiveEquivSection z hz H).symm.trans
    (Equiv.ofBijective (PrimitiveClass.toLocalHomology z (mem_univ x))
      (PrimitiveClass.mono H hz x))

/-- On any Hausdorff `(n + 1)`-manifold, `germTransport` along any path `p : Arrow x y` agrees
with global stalk restriction of any global primitive class `c : PrimitiveClass z univ`. -/
theorem germTransport_eq_global_transfer [T2Space X] {n : ℕ} (z : Chains R X n)
    (hz : z ∈ (singularComplex R X).Z n) (H : HasEuclideanAtlas X (n + 1))
    {x y : X} (p : VanKampen.Arrow x y) (c : PrimitiveClass z univ) :
    germTransport z hz H p (PrimitiveClass.toLocalHomology z (mem_univ x) c) =
      PrimitiveClass.toLocalHomology z (mem_univ y) c := by
  induction p using Path.Homotopic.Quotient.ind with
  | mk γ =>
    have hγ : ∀ t : I, γ t ∈ interior (univ : Set X) := fun _ => by simp
    simpa using germTransport_of_mem_interior z hz H c γ hγ

/-- For any space `X`, global `0`-primitives over `univ` are in canonical bijection with top-degree
singular homology `Homology R X (n + 1)`. -/
def globalZeroPrimitiveEquivHomology (R : Type*) [CommRing R] {X : Type*} [TopologicalSpace X]
    (n : ℕ) :
    Homology R X (n + 1) ≃ PrimitiveClass (0 : Chains R X n) univ where
  toFun α :=
    let r := (singularComplex R X).exists_representative (n + 1) α
    PrimitiveClass.ofPrimitive 0 univ r.choose
      ((Orientation.zero_primitive_iff R).2 r.choose_spec.choose)
  invFun c :=
    let r := PrimitiveClass.exists_representative (0 : Chains R X n) c
    (singularComplex R X).cl r.choose
      ((Orientation.zero_primitive_iff R).1 r.choose_spec.choose)
  left_inv α := by
    dsimp only
    set r := (singularComplex R X).exists_representative (n + 1) α
    set c0 : Chains R X (n + 1) := r.choose
    have hc0 : IsPrimitive univ (0 : Chains R X n) c0 :=
      (Orientation.zero_primitive_iff R).2 r.choose_spec.choose
    set s := PrimitiveClass.exists_representative (0 : Chains R X n)
      (PrimitiveClass.ofPrimitive 0 univ c0 hc0)
    set c1 : Chains R X (n + 1) := s.choose
    have hdiff : c1 - c0 ∈ boundaries R univ (n + 1) :=
      (PrimitiveClass.equal_iff 0 c1 c0 s.choose_spec.choose hc0).1 s.choose_spec.choose_spec
    have hbd : c1 - c0 ∈ (singularComplex R X).boundarySubmodule (n + 1) :=
      (Orientation.boundaries_univ R _).1 hdiff
    have hz1 : c1 ∈ (singularComplex R X).Z (n + 1) :=
      (Orientation.zero_primitive_iff R).1 s.choose_spec.choose
    calc
      (singularComplex R X).cl c1 hz1
          = (singularComplex R X).cl c0 r.choose_spec.choose :=
            ((singularComplex R X).class_eq_iff hz1 r.choose_spec.choose).2 hbd
      _ = α := r.choose_spec.choose_spec
  right_inv c := by
    dsimp only
    set s := PrimitiveClass.exists_representative (0 : Chains R X n) c
    set c1 : Chains R X (n + 1) := s.choose
    have hz1 : c1 ∈ (singularComplex R X).Z (n + 1) :=
      (Orientation.zero_primitive_iff R).1 s.choose_spec.choose
    set r := (singularComplex R X).exists_representative (n + 1)
      ((singularComplex R X).cl c1 hz1)
    set c0 : Chains R X (n + 1) := r.choose
    have hbd : c0 - c1 ∈ (singularComplex R X).boundarySubmodule (n + 1) :=
      ((singularComplex R X).class_eq_iff r.choose_spec.choose hz1).1 r.choose_spec.choose_spec
    have hdiff : c0 - c1 ∈ boundaries R univ (n + 1) :=
      (Orientation.boundaries_univ R _).2 hbd
    have hc0 : IsPrimitive univ (0 : Chains R X n) c0 :=
      (Orientation.zero_primitive_iff R).2 r.choose_spec.choose
    calc
      PrimitiveClass.ofPrimitive 0 univ c0 hc0
          = PrimitiveClass.ofPrimitive 0 univ c1 s.choose_spec.choose :=
            (PrimitiveClass.equal_iff 0 c0 c1 hc0 s.choose_spec.choose).2 hdiff
      _ = c := s.choose_spec.choose_spec

/-- Canonical top-degree stalk linear isomorphism
`Homology R X (n + 1) ≃ₗ[R] HomologyAt R X {x} (n + 1)` on a closed simply connected locally
path-connected `(n + 1)`-manifold. -/
def orientationStalkEquiv (R : Type*) [CommRing R] {X : Type*} [TopologicalSpace X] [T2Space X]
    [CompactSpace X] [SimplyConnectedSpace X] [LocallyPathConnectedSpace X] {n : ℕ}
    (H : HasEuclideanAtlas X (n + 1)) (x : X) :
    Homology R X (n + 1) ≃ₗ[R] HomologyAt R X {x} (n + 1) :=
  LinearEquiv.ofBijective (Orientation.toLocalHomology R x) (Orientation.bijective_toStalk R H x)

/-- Canonical stalk-to-stalk linear isomorphism between `HomologyAt R X {x} (n + 1)` and
`HomologyAt R X {y} (n + 1)` mediated by the global top-degree homology `Homology R X (n + 1)`. -/
def globalStalkLinearEquiv (R : Type*) [CommRing R] {X : Type*} [TopologicalSpace X] [T2Space X]
    [CompactSpace X] [SimplyConnectedSpace X] [LocallyPathConnectedSpace X] {n : ℕ}
    (H : HasEuclideanAtlas X (n + 1)) (x y : X) :
    HomologyAt R X {x} (n + 1) ≃ₗ[R] HomologyAt R X {y} (n + 1) :=
  (orientationStalkEquiv R H x).symm.trans (orientationStalkEquiv R H y)

/-- Cocycle reflexivity for `globalStalkLinearEquiv`. -/
theorem globalStalkLinearEquiv_refl (R : Type*) [CommRing R] {X : Type*} [TopologicalSpace X]
    [T2Space X] [CompactSpace X] [SimplyConnectedSpace X] [LocallyPathConnectedSpace X] {n : ℕ}
    (H : HasEuclideanAtlas X (n + 1)) (x : X) :
    globalStalkLinearEquiv R H x x = LinearEquiv.refl R _ := by
  ext α
  simp [globalStalkLinearEquiv]

/-- Cocycle symmetry for `globalStalkLinearEquiv`. -/
theorem globalStalkLinearEquiv_symm (R : Type*) [CommRing R] {X : Type*} [TopologicalSpace X]
    [T2Space X] [CompactSpace X] [SimplyConnectedSpace X] [LocallyPathConnectedSpace X] {n : ℕ}
    (H : HasEuclideanAtlas X (n + 1)) (x y : X) :
    (globalStalkLinearEquiv R H x y).symm = globalStalkLinearEquiv R H y x := by
  ext α
  simp [globalStalkLinearEquiv]

/-- Cocycle transitivity for `globalStalkLinearEquiv`. -/
theorem globalStalkLinearEquiv_trans (R : Type*) [CommRing R] {X : Type*} [TopologicalSpace X]
    [T2Space X] [CompactSpace X] [SimplyConnectedSpace X] [LocallyPathConnectedSpace X] {n : ℕ}
    (H : HasEuclideanAtlas X (n + 1)) (x y w : X) :
    (globalStalkLinearEquiv R H x y).trans (globalStalkLinearEquiv R H y w) =
      globalStalkLinearEquiv R H x w := by
  ext α
  simp [globalStalkLinearEquiv]

/-- Transition automorphism `R ≃ₗ[R] R` comparing the orientation trivializations at two basepoints
`x` and `y`. -/
def orientationTransition (R : Type*) [CommRing R] {X : Type*} [TopologicalSpace X] [T2Space X]
    [CompactSpace X] [SimplyConnectedSpace X] [LocallyPathConnectedSpace X] {n : ℕ}
    (H : HasEuclideanAtlas X (n + 1)) (x y : X) :
    R ≃ₗ[R] R :=
  (Orientation.orientation R H x).symm.trans (Orientation.orientation R H y)

/-- The orientation transition between `x` and `y` corresponds to a canonical unit in `Rˣ`. -/
def orientationTransitionUnit (R : Type*) [CommRing R] {X : Type*} [TopologicalSpace X] [T2Space X]
    [CompactSpace X] [SimplyConnectedSpace X] [LocallyPathConnectedSpace X] {n : ℕ}
    (H : HasEuclideanAtlas X (n + 1)) (x y : X) : Rˣ where
  val := orientationTransition R H x y 1
  inv := (orientationTransition R H x y).symm 1
  val_inv := by
    have h := (orientationTransition R H x y).apply_symm_apply 1
    have hmul : orientationTransition R H x y ((orientationTransition R H x y).symm 1) =
        (orientationTransition R H x y).symm 1 * orientationTransition R H x y 1 := by
      simpa [smul_eq_mul, mul_one] using
        map_smul (orientationTransition R H x y) ((orientationTransition R H x y).symm 1) (1 : R)
    rw [mul_comm]
    exact hmul.symm.trans h
  inv_val := by
    have h := (orientationTransition R H x y).symm_apply_apply 1
    have hmul : (orientationTransition R H x y).symm (orientationTransition R H x y 1) =
        orientationTransition R H x y 1 * (orientationTransition R H x y).symm 1 := by
      simpa [smul_eq_mul, mul_one] using
        map_smul (orientationTransition R H x y).symm (orientationTransition R H x y 1) (1 : R)
    rw [mul_comm]
    exact hmul.symm.trans h

/-- Cocycle identity for orientation transition units: `u(x, x) = 1`. -/
theorem orientationTransitionUnit_refl (R : Type*) [CommRing R] {X : Type*} [TopologicalSpace X]
    [T2Space X] [CompactSpace X] [SimplyConnectedSpace X] [LocallyPathConnectedSpace X] {n : ℕ}
    (H : HasEuclideanAtlas X (n + 1)) (x : X) :
    orientationTransitionUnit R H x x = 1 := by
  ext
  simp [orientationTransitionUnit, orientationTransition]

/-- Cocycle identity for orientation transition units: `u(x, y) * u(y, w) = u(x, w)`. -/
theorem orientationTransitionUnit_mul (R : Type*) [CommRing R] {X : Type*} [TopologicalSpace X]
    [T2Space X] [CompactSpace X] [SimplyConnectedSpace X] [LocallyPathConnectedSpace X] {n : ℕ}
    (H : HasEuclideanAtlas X (n + 1)) (x y w : X) :
    orientationTransitionUnit R H x y * orientationTransitionUnit R H y w =
      orientationTransitionUnit R H x w := by
  ext
  change orientationTransition R H x y 1 * orientationTransition R H y w 1 =
    orientationTransition R H x w 1
  have hsmul : orientationTransition R H y w (orientationTransition R H x y 1) =
      orientationTransition R H x y 1 * orientationTransition R H y w 1 := by
    simpa [smul_eq_mul, mul_one] using
      map_smul (orientationTransition R H y w) (orientationTransition R H x y 1) (1 : R)
  rw [← hsmul]
  simp [orientationTransition]

/-- Fundamental class of a closed simply connected locally path-connected `(n + 1)`-manifold
associated to the orientation trivialization at a basepoint `x`. -/
def fundamentalClass (R : Type*) [CommRing R] {X : Type*} [TopologicalSpace X] [T2Space X]
    [CompactSpace X] [SimplyConnectedSpace X] [LocallyPathConnectedSpace X] {n : ℕ}
    (H : HasEuclideanAtlas X (n + 1)) (x : X) : Homology R X (n + 1) :=
  (Orientation.orientation R H x).symm 1

/-- Every top-degree homology class on a closed simply connected `(n + 1)`-manifold is a unique
`R`-scalar multiple of `fundamentalClass R H x`. -/
theorem existsUnique_smul_fundamentalClass (R : Type*) [CommRing R] {X : Type*}
    [TopologicalSpace X] [T2Space X] [CompactSpace X] [SimplyConnectedSpace X]
    [LocallyPathConnectedSpace X] {n : ℕ} (H : HasEuclideanAtlas X (n + 1)) (x : X)
    (α : Homology R X (n + 1)) :
    ∃! r : R, r • fundamentalClass R H x = α := by
  refine ⟨Orientation.orientation R H x α, ?_, ?_⟩
  · dsimp only
    unfold fundamentalClass
    rw [← map_smul, smul_eq_mul, mul_one, LinearEquiv.symm_apply_apply]
  · intro r hr
    have := congrArg (Orientation.orientation R H x) hr
    simpa [fundamentalClass, map_smul] using this

/-- Over a field `K`, the top-degree singular homology of a closed simply connected
`(n + 1)`-manifold has `finrank` equal to `1`. -/
theorem finrank_top_homology_eq_one (K : Type*) [Field K] {X : Type*} [TopologicalSpace X]
    [T2Space X] [CompactSpace X] [SimplyConnectedSpace X] [LocallyPathConnectedSpace X] {n : ℕ}
    (H : HasEuclideanAtlas X (n + 1)) :
    Module.finrank K (Homology K X (n + 1)) = 1 := by
  let x : X := Classical.arbitrary X
  exact (Orientation.orientation K H x).finrank_eq.trans (Module.finrank_self K)

/-- Over a field `K`, the singular homology one degree below the top dimension and strictly above
the top dimension both have `finrank` equal to `0`. -/
theorem finrank_below_and_above_eq_zero (K : Type*) [Field K] {X : Type*} [TopologicalSpace X]
    [T2Space X] [CompactSpace X] [SimplyConnectedSpace X] [LocallyPathConnectedSpace X] {n : ℕ}
    (H : HasEuclideanAtlas X (n + 1)) :
    Module.finrank K (Homology K X n) = 0 ∧
      ∀ j : ℕ, n + 1 < j → Module.finrank K (Homology K X j) = 0 := by
  refine ⟨?_, fun j hj => ?_⟩
  · have := Orientation.vanishes_below_top K H
    exact Module.finrank_zero_of_subsingleton
  · have := Orientation.vanishes_above_dimension K H j hj
    exact Module.finrank_zero_of_subsingleton

/-- Bundled pillar package unifying `LocalHomology.CoveringSpace`, `LocalHomology.GlobalSections`,
`LocalHomology.Orientation`, and the covering-monodromy bridge to `VanKampen.Paths`. -/
structure CoveringSectionOrientationPackage (R : Type*) [CommRing R]
    (X : Type*) [TopologicalSpace X] [T2Space X] [CompactSpace X]
    [SimplyConnectedSpace X] [LocallyPathConnectedSpace X] (n : ℕ) where
  /-- The underlying Euclidean atlas. -/
  atlas : HasEuclideanAtlas X (n + 1)
  /-- Covering projection property of `PrimitiveGerms z → X` for every global `n`-cycle `z`. -/
  covering_projection : ∀ (z : Chains R X n), z ∈ (singularComplex R X).Z n →
    IsCoveringMap (PrimitiveGerms.basepoint (z := z))
  /-- Triviality of covering monodromy over the simply connected base. -/
  monodromy_trivial : ∀ (z : Chains R X n) (hz : z ∈ (singularComplex R X).Z n) (x : X)
    (u : VanKampen.Loops X x), germMonodromy z hz atlas x u = 1
  /-- Bijectivity of global primitive evaluation at every basepoint. -/
  global_bijective : ∀ (z : Chains R X n), z ∈ (singularComplex R X).Z n → ∀ x : X,
    Bijective (PrimitiveClass.toLocalHomology z (mem_univ x))
  /-- Top-degree orientation isomorphism `H_{n+1}(X; R) ≃ₗ[R] R` at every basepoint `x`. -/
  orientation : X → (Homology R X (n + 1) ≃ₗ[R] R)
  /-- Vanishing one degree below top dimension: `H_n(X; R) = 0`. -/
  vanishes_below_top : Subsingleton (Homology R X n)
  /-- Vanishing strictly above top dimension: `H_j(X; R) = 0` for `j > n + 1`. -/
  vanishes_above_dimension : ∀ j : ℕ, n + 1 < j → Subsingleton (Homology R X j)

/-- Canonical construction of `CoveringSectionOrientationPackage` from a Euclidean atlas. -/
def CoveringSectionOrientationPackage.ofAtlas (R : Type*) [CommRing R]
    {X : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    [SimplyConnectedSpace X] [LocallyPathConnectedSpace X] {n : ℕ}
    (atlas : HasEuclideanAtlas X (n + 1)) : CoveringSectionOrientationPackage R X n where
  atlas := atlas
  covering_projection z hz := PrimitiveGerms.isCoveringMap_projection z hz atlas
  monodromy_trivial z hz x u := germMonodromy_trivial_of_simplyConnected z hz atlas x u
  global_bijective _ hz x := PrimitiveClass.mono atlas hz x
  orientation x := Orientation.orientation R atlas x
  vanishes_below_top := Orientation.vanishes_below_top R atlas
  vanishes_above_dimension j hj := Orientation.vanishes_above_dimension R atlas j hj

end GlobalSectionsAndOrientation

end CoveringSpaceGlobalSectionsOrientation

/-!
## Section 4: Van Kampen Paths, Interval Subdivision, Subspace Paths & Nested Subspaces

We unify `VanKampen.Paths`, `VanKampen.Subdivision`, `VanKampen.SubspacePaths`, and
`NestedSubspaces`, developing functorial `Transport` calculus (group pushforward, products, gauge
group action and equivalence), canonical interval-subdivision parallel development (`develop`),
subspace path closure laws (`RunsIn`, `within`, `changeBasepoint`), and `nestedSubtypeHomeomorph`
functoriality.
-/

section VanKampenSubdivisionNestedSubspaces

open OAI.AlgebraicTopology.VanKampen
open scoped OAI.AlgebraicTopology.VanKampen

section TransportAlgebra

variable {W X Y Z : Type*} [TopologicalSpace W] [TopologicalSpace X]
  [TopologicalSpace Y] [TopologicalSpace Z]
variable {G H J : Type*} [Group G] [Group H] [Group J]

/-- Pushing forward a `Transport X G` along a group homomorphism `φ : G →* H`. -/
def transportMapGroup (φ : G →* H) (T : Transport X G) : Transport X H where
  val p := φ (T.val p)
  val_id x := by simp
  val_trans p q := by simp

/-- Pushing forward along the identity homomorphism leaves a transport unchanged. -/
theorem transportMapGroup_id (T : Transport X G) :
    transportMapGroup (MonoidHom.id G) T = T := by
  ext x y p
  rfl

/-- Group pushforward of transports is functorial with respect to homomorphism composition. -/
theorem transportMapGroup_comp (φ : G →* H) (ψ : H →* J) (T : Transport X G) :
    transportMapGroup (ψ.comp φ) T = transportMapGroup ψ (transportMapGroup φ T) := by
  ext x y p
  rfl

/-- Group pushforward commutes with pullback along a continuous map `f : C(Y, X)`. -/
theorem transportMapGroup_pull (φ : G →* H) (T : Transport X G) (f : C(Y, X)) :
    (transportMapGroup φ T).pull f = transportMapGroup φ (T.pull f) := by
  ext x y p
  rfl

/-- Group pushforward commutes with gauge transformation by composing the gauge with `φ`. -/
theorem transportMapGroup_gauge (φ : G →* H) (T : Transport X G) (k : X → G) :
    transportMapGroup φ (T.gauge k) = (transportMapGroup φ T).gauge (φ ∘ k) := by
  ext x y p
  simp [transportMapGroup]

/-- The loop homomorphism of a pushed-forward transport is `φ.comp (T.loops x)`. -/
theorem transportMapGroup_loops (φ : G →* H) (T : Transport X G) (x : X) :
    (transportMapGroup φ T).loops x = φ.comp (T.loops x) := by
  ext u
  rfl

/-- The trivial `G`-valued transport on `X`, sending every path class to `1 : G`. -/
def trivialTransport (X : Type*) [TopologicalSpace X] (G : Type*) [Group G] :
    Transport X G where
  val _ := 1
  val_id _ := rfl
  val_trans _ _ := (mul_one 1).symm

/-- Pairing two transports `T : Transport X G` and `S : Transport X H` yields a product transport
valued in `G × H`. -/
def prodTransport (T : Transport X G) (S : Transport X H) : Transport X (G × H) where
  val p := (T.val p, S.val p)
  val_id x := Prod.ext (T.val_id x) (S.val_id x)
  val_trans p q := Prod.ext (T.val_trans p q) (S.val_trans p q)

/-- Projecting `prodTransport T S` onto the first factor recovers `T`. -/
theorem prodTransport_fst (T : Transport X G) (S : Transport X H) :
    transportMapGroup (MonoidHom.fst G H) (prodTransport T S) = T := by
  ext x y p
  rfl

/-- Projecting `prodTransport T S` onto the second factor recovers `S`. -/
theorem prodTransport_snd (T : Transport X G) (S : Transport X H) :
    transportMapGroup (MonoidHom.snd G H) (prodTransport T S) = S := by
  ext x y p
  rfl

/-- Pulling back a transport along `ContinuousMap.id X` is the identity. -/
theorem transport_pull_id (T : Transport X G) :
    T.pull (ContinuousMap.id X) = T := by
  ext x y p
  simp [Transport.val_pull]

/-- Gauge transformation by the constant identity gauge `fun _ => 1` is the identity. -/
theorem transport_gauge_one (T : Transport X G) :
    T.gauge (fun _ => (1 : G)) = T := by
  ext x y p
  simp

/-- Gauge transformations form a left group action on `Transport X G`: applying `k₁` then `k₂`
equals applying `fun x => k₂ x * k₁ x`. -/
theorem transport_gauge_mul (T : Transport X G) (k₁ k₂ : X → G) :
    (T.gauge k₁).gauge k₂ = T.gauge (fun x => k₂ x * k₁ x) := by
  ext x y p
  simp only [Transport.gauge_val, mul_inv_rev]
  group

/-- Gauge transformation by `fun x => (k x)⁻¹` inverts `T.gauge k`. -/
theorem transport_gauge_inv (T : Transport X G) (k : X → G) :
    (T.gauge k).gauge (fun x => (k x)⁻¹) = T := by
  rw [transport_gauge_mul]
  convert transport_gauge_one T using 2
  funext x
  exact inv_mul_cancel (k x)

/-- Gauge transformation conjugates the loop homomorphism at `x` by `k x`. -/
theorem transport_loops_gauge (T : Transport X G) (k : X → G) (x : X) (u : Loops X x) :
    (T.gauge k).loops x u = MulAut.conj (k x) (T.loops x u) := by
  simp [Transport.loops_apply, MulAut.conj_apply]

/-- Two transports `S, T : Transport X G` are gauge equivalent if `S = T.gauge k` for some
function `k : X → G`. -/
def GaugeEquiv (S T : Transport X G) : Prop :=
  ∃ k : X → G, S = T.gauge k

/-- `GaugeEquiv` is reflexive. -/
theorem GaugeEquiv.refl (T : Transport X G) : GaugeEquiv T T :=
  ⟨fun _ => 1, (transport_gauge_one T).symm⟩

/-- `GaugeEquiv` is symmetric. -/
theorem GaugeEquiv.symm {S T : Transport X G} (h : GaugeEquiv S T) : GaugeEquiv T S := by
  obtain ⟨k, rfl⟩ := h
  exact ⟨fun x => (k x)⁻¹, (transport_gauge_inv T k).symm⟩

/-- `GaugeEquiv` is transitive. -/
theorem GaugeEquiv.trans {R' S T : Transport X G}
    (h₁ : GaugeEquiv R' S) (h₂ : GaugeEquiv S T) : GaugeEquiv R' T := by
  obtain ⟨k₁, rfl⟩ := h₁
  obtain ⟨k₂, rfl⟩ := h₂
  exact ⟨fun x => k₁ x * k₂ x, transport_gauge_mul T k₂ k₁⟩

/-- On a path-connected space, two transports are gauge equivalent iff their loop homomorphisms at
a basepoint `x` are conjugate in `G`. -/
theorem gaugeEquiv_iff_loops_conj [PathConnectedSpace X] {S T : Transport X G} (x : X) :
    GaugeEquiv S T ↔ ∃ b : G, ∀ u : Loops X x, S.loops x u = MulAut.conj b (T.loops x u) := by
  constructor
  · rintro ⟨k, rfl⟩
    exact ⟨k x, fun u => transport_loops_gauge T k x u⟩
  · rintro ⟨b, hb⟩
    obtain ⟨k, hk, _⟩ := Transport.exists_gauge T S x b fun p => by
      simpa [Transport.loops_apply, MulAut.conj_apply] using hb (toLoop p)
    exact ⟨k, hk⟩

/-- `mapBasedLoops` on the identity map with the reflexive path is the identity homomorphism. -/
theorem mapBasedLoops_id (x : X) :
    mapBasedLoops (ContinuousMap.id X) (Path.Homotopic.Quotient.refl x) = MonoidHom.id _ :=
  MonoidHom.ext fun u => toPathClass_injective x (by
    change Path.Homotopic.Quotient.refl x ▷ (toPathClass u).map (ContinuousMap.id X) ▷
      (Path.Homotopic.Quotient.refl x).symm = toPathClass u
    simp only [rev_refl, Path.Homotopic.Quotient.refl_trans]
    induction (toPathClass u) using Path.Homotopic.Quotient.ind with
    | mk γ =>
      rw [← Path.Homotopic.Quotient.mk_map]
      have hid : γ.map (ContinuousMap.id X).continuous = γ := by
        ext t
        rfl
      rw [hid]
      exact Path.Homotopic.Quotient.trans_refl α⦃γ⦄)

/-- Composition law for `mapBasedLoops`: applying `f` with base path `a` then `g` with base path
`b` equals applying `g.comp f` with base path `b ▷ a.map g`. -/
theorem mapBasedLoops_comp {x : X} {y : Y} {z : Z} (f : C(X, Y)) (g : C(Y, Z))
    (a : Arrow y (f x)) (b : Arrow z (g y)) :
    (mapBasedLoops g b).comp (mapBasedLoops f a) =
      mapBasedLoops (g.comp f) (b ▷ a.map g) :=
  MonoidHom.ext fun u => toPathClass_injective z (by
    simp only [MonoidHom.comp_apply, toPathClass_mapBasedLoops, map_trans, map_rev,
      rev_trans, Path.Homotopic.Quotient.map_comp, Path.Homotopic.Quotient.trans_assoc])

/-- Homotopy invariance of `mapBasedLoops`: a homotopy `F : f.Homotopy g` intertwines
`mapBasedLoops f` and `mapBasedLoops g` via the evaluation path `F.evalAt x`. -/
theorem mapBasedLoops_homotopy {x : X} {y : Y} {f g : C(X, Y)} (F : f.Homotopy g)
    (a : Arrow y (f x)) :
    mapBasedLoops f a = mapBasedLoops g (a ▷ α⦃F.evalAt x⦄) :=
  MonoidHom.ext fun u => toPathClass_injective y (by
    have hnat := homotopy_naturality F (toPathClass u)
    simp only [toPathClass_mapBasedLoops, rev_trans]
    calc
      a ▷ (toPathClass u).map f ▷ a.symm
          = a ▷ ((toPathClass u).map f ▷ α⦃F.evalAt x⦄) ▷ α⦃F.evalAt x⦄.symm ▷ a.symm := by
            simp [Path.Homotopic.Quotient.trans_assoc]
      _ = a ▷ (α⦃F.evalAt x⦄ ▷ (toPathClass u).map g) ▷ α⦃F.evalAt x⦄.symm ▷ a.symm := by
            rw [hnat]
      _ = (a ▷ α⦃F.evalAt x⦄) ▷ (toPathClass u).map g ▷ (α⦃F.evalAt x⦄.symm ▷ a.symm) := by
            simp [Path.Homotopic.Quotient.trans_assoc])

end TransportAlgebra

section IntervalSubdivisionDevelopment

variable {X G : Type*} [TopologicalSpace X] [Group G]

/-- Clipping an interval parameter to `[a, b]` is idempotent whenever `a ≤ b`. -/
theorem clip_idempotent {a b : I} (hab : a ≤ b) (t : I) :
    clip a b (clip a b t) = clip a b t :=
  clip_eq (clip_mem hab t)

/-- `Transport.subpathValue` transforms by endpoint conjugation under a gauge transformation. -/
theorem subpathValue_gauge {U : Set X} (T : Transport U G) (k : U → G) (p : C(I, X))
    {a b : I} (hab : a ≤ b) (m : MapsTo p (Icc a b) U) :
    (T.gauge k).subpathValue p hab m =
      k ⟨p a, m (left_mem_Icc.mpr hab)⟩ * T.subpathValue p hab m *
        (k ⟨p b, m (right_mem_Icc.mpr hab)⟩)⁻¹ := by
  unfold Transport.subpathValue
  rw [Transport.gauge_path]

/-- Left multiplication by a constant `g : G` preserves `Parallel T p · d`. -/
theorem parallel_mul_left {ι : Type*} {U : ι → Set X} {T : ∀ i, Transport (U i) G}
    {p : C(I, X)} {k : I → G} {d : I} (hk : Parallel T p k d) (g : G) :
    Parallel T p (fun t => g * k t) d := by
  intro i a b hab hbd m
  rw [mul_assoc, hk i hab hbd m]

/-- Any global transport `S : Transport X G` restricts to a cover family satisfying
`AgreesOnOverlaps`. -/
theorem agreesOnOverlaps_of_global {ι : Type*} (U : ι → Set X) (S : Transport X G) :
    AgreesOnOverlaps (fun i => S.pull (into (U i))) := by
  intro i j a b c d p q hpq
  rw [Transport.path_pull, Transport.path_pull]
  exact S.path_congr hpq

/-- For a global transport `S : Transport X G` and any curve `p : C(I, X)`, the evaluation
`t ↦ (S.pull p).path (segmentPath 0 t)` is parallel along the restricted cover transports. -/
theorem parallel_of_global {ι : Type*} (U : ι → Set X) (S : Transport X G) (p : C(I, X)) :
    Parallel (fun i => S.pull (into (U i))) p
      (fun t => (S.pull p).path (segmentPath 0 t)) 1 := by
  intro i a b hab _ m
  rw [Transport.subpathValue_pull p S (U i) hab m, ← Transport.path_trans]
  apply Transport.path_homotopic
  exact SimplyConnectedSpace.paths_homotopic _ _

/-- Canonical parallel development along a continuous curve `p : C(I, X)` with initial value `1`,
produced by interval subdivision (`Parallel.extend`). -/
def develop {ι : Type*} {U : ι → Set X} (T : ∀ i, Transport (U i) G)
    (ou : ∀ i, IsOpen (U i)) (cu : ∀ x, ∃ i, x ∈ U i) (w : AgreesOnOverlaps T)
    (p : C(I, X)) : I → G :=
  (Parallel.extend ou cu w p).choose

/-- The canonical parallel development starts at `1 : G`. -/
theorem develop_zero {ι : Type*} {U : ι → Set X} (T : ∀ i, Transport (U i) G)
    (ou : ∀ i, IsOpen (U i)) (cu : ∀ x, ∃ i, x ∈ U i) (w : AgreesOnOverlaps T)
    (p : C(I, X)) :
    develop T ou cu w p 0 = 1 :=
  (Parallel.extend ou cu w p).choose_spec.1

/-- The canonical parallel development is parallel on the full unit interval `[0, 1]`. -/
theorem develop_parallel {ι : Type*} {U : ι → Set X} (T : ∀ i, Transport (U i) G)
    (ou : ∀ i, IsOpen (U i)) (cu : ∀ x, ∃ i, x ∈ U i) (w : AgreesOnOverlaps T)
    (p : C(I, X)) :
    Parallel T p (develop T ou cu w p) 1 :=
  (Parallel.extend ou cu w p).choose_spec.2

/-- Uniqueness of parallel development: any parallel function `k` on `[0, d]` agrees with
`k 0 * develop T ou cu w p t` for all `t ≤ d`. -/
theorem parallel_eq_mul_develop {ι : Type*} {U : ι → Set X} (T : ∀ i, Transport (U i) G)
    (ou : ∀ i, IsOpen (U i)) (cu : ∀ x, ∃ i, x ∈ U i) (w : AgreesOnOverlaps T)
    (p : C(I, X)) {k : I → G} {d : I} (hk : Parallel T p k d) {t : I} (ht : t ≤ d) :
    k t = k 0 * develop T ou cu w p t := by
  have hdev : Parallel T p (fun s => k 0 * develop T ou cu w p s) d :=
    parallel_mul_left ((develop_parallel T ou cu w p).monoEnd le_top) (k 0)
  have h0 : k 0 = k 0 * develop T ou cu w p 0 := by rw [develop_zero, mul_one]
  exact Parallel.uniqueOn ou cu hk hdev t ht h0

/-- When the local transports come from restricting a global transport `S : Transport X G`, the
subdivision development `develop` reproduces `(S.pull p).path (segmentPath 0 t)` everywhere. -/
theorem develop_eq_global {ι : Type*} {U : ι → Set X} (ou : ∀ i, IsOpen (U i))
    (cu : ∀ x, ∃ i, x ∈ U i) (S : Transport X G) (p : C(I, X)) (t : I) :
    develop (fun i => S.pull (into (U i))) ou cu (agreesOnOverlaps_of_global U S) p t =
      (S.pull p).path (segmentPath 0 t) := by
  have hglob := parallel_of_global U S p
  have h0 : (S.pull p).path (segmentPath 0 0) = 1 := by
    have hconst : segmentPath (0 : I) 0 = Path.refl 0 := by
      ext s
      simp [segmentPath]
    rw [hconst, Transport.path_refl]
  have h := parallel_eq_mul_develop (fun i => S.pull (into (U i))) ou cu
    (agreesOnOverlaps_of_global U S) p hglob (show t ≤ 1 from le_top)
  rw [h0, one_mul] at h
  exact h.symm

end IntervalSubdivisionDevelopment

section SubspacePathsAndNestedSubspaces

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Every path class runs inside `Set.univ`. -/
theorem runsIn_univ {x y : X} (p : Arrow x y) : RunsIn (univ : Set X) p := by
  induction p using Path.Homotopic.Quotient.ind with
  | mk r => exact RunsIn.mk (fun _ => mem_univ _)

/-- A product path class `prodPathClass p q` runs in `U ×ˢ V` whenever `p` runs in `U` and `q`
runs in `V`. -/
theorem runsIn_prod {x y : X} {a b : Y} {U : Set X} {V : Set Y}
    {p : Arrow x y} {q : Arrow a b} (hp : RunsIn U p) (hq : RunsIn V q) :
    RunsIn (U ×ˢ V) (prodPathClass p q) := by
  obtain ⟨r, rfl, hr⟩ := hp
  obtain ⟨s, rfl, hs⟩ := hq
  refine ⟨r.prod s, rfl, fun t => ⟨hr t, hs t⟩⟩

/-- Inverting `changeBasepoint p` yields `changeBasepoint p.symm`. -/
theorem changeBasepoint_symm {x y : X} (p : Arrow x y) :
    (changeBasepoint p).symm = changeBasepoint p.symm :=
  MulEquiv.ext fun u => toPathClass_injective y (by
    change toPathClass ((changeBasepoint p).symm u) = p.symm ▷ toPathClass u ▷ p.symm.symm
    simp [changeBasepoint])

/-- Evaluating a transport along a basepoint-changed loop conjugates by `T.val p`. -/
theorem transport_loops_changeBasepoint {G : Type*} [Group G] (T : Transport X G)
    {x y : X} (p : Arrow x y) (u : Loops X y) :
    T.loops x (changeBasepoint p u) = MulAut.conj (T.val p) (T.loops y u) := by
  simp [Transport.loops_apply, toPathClass_changeBasepoint, MulAut.conj_apply, mul_assoc]

/-- The inclusion `into t` composed with `into (subtypePreimage s t)` and the inverse of
`nestedSubtypeHomeomorph h` recovers the inclusion `into s`. -/
theorem into_comp_nestedSubtypeHomeomorph {s t : Set X} (h : s ⊆ t) :
    (into t).comp ((into (subtypePreimage s t)).comp
      (nestedSubtypeHomeomorph h).symm.toContinuousMap) = into s := by
  ext x
  rfl

/-- Functorial transitivity of `nestedSubtypeHomeomorph` along a nested chain `r ⊆ s ⊆ t`. -/
theorem nestedSubtypeHomeomorph_trans {r s t : Set X} (hrs : r ⊆ s) (hst : s ⊆ t)
    (x : subtypePreimage r t) :
    nestedSubtypeHomeomorph hrs
      ⟨⟨x.val.val, hrs x.prop⟩, x.prop⟩ =
      nestedSubtypeHomeomorph (hrs.trans hst) x :=
  rfl

/-- Pulling back a transport `T : Transport t G` along `into (subtypePreimage s t)` and
transporting via `(nestedSubtypeHomeomorph h).symm` equals pulling back `T` along the inclusion
`s ↪ t`. -/
theorem pull_nestedSubtypeHomeomorph {G : Type*} [Group G] {s t : Set X} (h : s ⊆ t)
    (T : Transport X G) :
    ((T.pull (into t)).pull (into (subtypePreimage s t))).pull
      (nestedSubtypeHomeomorph h).symm.toContinuousMap = T.pull (into s) := by
  rw [← Transport.pull_comp, ← Transport.pull_comp, into_comp_nestedSubtypeHomeomorph h]

/-- `nestedSubtypeHomeomorph h` induces a canonical group isomorphism between traversal-order
fundamental groups `Loops (subtypePreimage s t) x` and `Loops s (nestedSubtypeHomeomorph h x)`. -/
def nestedSubtypeLoopsEquiv {s t : Set X} (h : s ⊆ t) (x : subtypePreimage s t) :
    Loops (subtypePreimage s t) x ≃* Loops s (nestedSubtypeHomeomorph h x) :=
  let f : C(subtypePreimage s t, ↥s) := (nestedSubtypeHomeomorph h).toContinuousMap
  let g : C(↥s, subtypePreimage s t) := (nestedSubtypeHomeomorph h).symm.toContinuousMap
  let a : Arrow x (g (f x)) := Path.Homotopic.Quotient.refl x
  let b : Arrow (f x) (f x) := Path.Homotopic.Quotient.refl (f x)
  { toFun := mapBasedLoops f b
    invFun := mapBasedLoops g a
    left_inv := fun u => by
      have hcomp : (mapBasedLoops g a).comp (mapBasedLoops f b) = MonoidHom.id _ := by
        rw [mapBasedLoops_comp]
        have hmap : g.comp f = ContinuousMap.id _ := ContinuousMap.ext fun _ => rfl
        have hgen : ∀ (F : C(subtypePreimage s t, subtypePreimage s t))
            (hF : F = ContinuousMap.id _) (q : Arrow x (F x)),
            q = hF ▸ Path.Homotopic.Quotient.refl x → mapBasedLoops F q = MonoidHom.id _ := by
          rintro _ rfl _ rfl
          exact mapBasedLoops_id x
        refine hgen _ hmap _ ?_
        have hb : b.map g = Path.Homotopic.Quotient.refl (g (f x)) := map_refl g (f x)
        rw [hb]
        exact Path.Homotopic.Quotient.refl_trans _
      exact DFunLike.congr_fun hcomp u
    right_inv := fun v => by
      have hcomp : (mapBasedLoops f b).comp (mapBasedLoops g a) = MonoidHom.id _ := by
        rw [mapBasedLoops_comp]
        have hmap : f.comp g = ContinuousMap.id _ := ContinuousMap.ext fun _ => rfl
        have hgen : ∀ (F : C(↥s, ↥s)) (hF : F = ContinuousMap.id _)
            (q : Arrow (f x) (F (f x))),
            q = hF ▸ Path.Homotopic.Quotient.refl (f x) → mapBasedLoops F q = MonoidHom.id _ := by
          rintro _ rfl _ rfl
          exact mapBasedLoops_id (f x)
        refine hgen _ hmap _ ?_
        have ha : a.map f = Path.Homotopic.Quotient.refl (f x) := by
          change (Path.Homotopic.Quotient.refl x).map f = Path.Homotopic.Quotient.refl (f x)
          exact map_refl f x
        rw [ha]
        exact Path.Homotopic.Quotient.refl_trans _
      exact DFunLike.congr_fun hcomp v
    map_mul' := fun u v => map_mul _ u v }

/-- If a path class `p` in `t` runs in `subtypePreimage s t`, then its pushforward `p.map (into t)`
in `X` runs in `s`. -/
theorem runsIn_map_into_of_subtypePreimage {s t : Set X} {x y : t} {p : Arrow x y}
    (hp : RunsIn (subtypePreimage s t) p) :
    RunsIn s (p.map (into t)) :=
  hp.map fun _ hx => hx

/-- Conversely, when `s ⊆ t` and `t` is simply connected, any path class `p : Arrow x y` in `t`
whose endpoints lie in `s` and whose pushforward `p.map (into t)` runs in `s` already runs in
`subtypePreimage s t` (and lifts via `nestedSubtypeHomeomorph h`). -/
theorem runsIn_subtypePreimage_of_simplyConnected {s t : Set X} (h : s ⊆ t)
    [SimplyConnectedSpace t] {x y : t} {p : Arrow x y} (hp : RunsIn s (p.map (into t))) :
    RunsIn (subtypePreimage s t) p := by
  obtain ⟨r, _, hrs⟩ := hp
  let r' : Path x y :=
    { toFun := fun a => ⟨r a, h (hrs a)⟩
      continuous_toFun := r.continuous.subtype_mk (fun a => h (hrs a))
      source' := Subtype.ext r.source
      target' := Subtype.ext r.target }
  have heq : α⦃r'⦄ = p := Subsingleton.elim _ _
  exact heq ▸ RunsIn.mk (r := r') hrs

/-- Bundled pillar package unifying `VanKampen.Paths`, `VanKampen.Subdivision`,
`VanKampen.SubspacePaths`, and `NestedSubspaces` for an open cover `U` of `X` and group `G`. -/
structure VanKampenSubdivisionNestedPackage {ι : Type*} (X : Type*) [TopologicalSpace X]
    (G : Type*) [Group G] (U : ι → Set X) where
  /-- Each set in the cover is open. -/
  isOpen_cover : ∀ i, IsOpen (U i)
  /-- The cover is exhaustive. -/
  covers : ∀ x : X, ∃ i, x ∈ U i
  /-- Canonical parallel development for any compatible family of local transports. -/
  developMap : ∀ (T : ∀ i, Transport (U i) G), AgreesOnOverlaps T → C(I, X) → (I → G)
  /-- Every development starts at `1 : G`. -/
  developMap_zero : ∀ (T : ∀ i, Transport (U i) G) (w : AgreesOnOverlaps T) (p : C(I, X)),
    developMap T w p 0 = 1
  /-- Every development is parallel on `[0, 1]`. -/
  developMap_parallel : ∀ (T : ∀ i, Transport (U i) G) (w : AgreesOnOverlaps T) (p : C(I, X)),
    Parallel T p (developMap T w p) 1
  /-- Development on restrictions of a global transport reproduces global path transport. -/
  developMap_global : ∀ (S : Transport X G) (p : C(I, X)) (t : I),
    developMap (fun i => S.pull (into (U i))) (agreesOnOverlaps_of_global U S) p t =
      (S.pull p).path (segmentPath 0 t)
  /-- Basepoint-change isomorphism on traversal-order loops. -/
  basepointEquiv : ∀ {x y : X}, Arrow x y → (Loops X y ≃* Loops X x)
  /-- Nested-subspace homeomorphism for every inclusion `s ⊆ t`. -/
  nestedHomeo : ∀ {s t : Set X}, s ⊆ t → (subtypePreimage s t ≃ₜ s)

/-- Canonical construction of `VanKampenSubdivisionNestedPackage` from an open cover. -/
def VanKampenSubdivisionNestedPackage.ofCover {ι : Type*} (X : Type*) [TopologicalSpace X]
    (G : Type*) [Group G] (U : ι → Set X) (ou : ∀ i, IsOpen (U i))
    (cu : ∀ x : X, ∃ i, x ∈ U i) :
    VanKampenSubdivisionNestedPackage X G U where
  isOpen_cover := ou
  covers := cu
  developMap T w p := develop T ou cu w p
  developMap_zero T w p := develop_zero T ou cu w p
  developMap_parallel T w p := develop_parallel T ou cu w p
  developMap_global S p t := develop_eq_global ou cu S p t
  basepointEquiv p := changeBasepoint p
  nestedHomeo h := nestedSubtypeHomeomorph h

end SubspacePathsAndNestedSubspaces

end VanKampenSubdivisionNestedSubspaces

/-!
## Section 5: Augmented Singular Curves, Low Degrees & Hurewicz Transport

We unify `AugmentedSingular.Curves` and `AugmentedSingular.LowDegrees` and build a direct
cross-leaf bridge to `VanKampen.Paths`: the canonical **Hurewicz transport**
`hurewiczTransport : VanKampen.Transport X (Multiplicative (AugmentedSingular.homology k X 1))`
and **Hurewicz homomorphism** `hurewiczHom`, together with naturality, basepoint gauge laws,
simple-connectivity triviality, `pathContraction` chain homotopy, and degree-zero augmentation.
-/

section AugmentedCurvesLowDegreesHurewicz

open OAI.AlgebraicTopology.AugmentedComplex
open OAI.AlgebraicTopology.AugmentedSingular
open OAI.AlgebraicTopology.AugmentedSingular.Paths
open OAI.AlgebraicTopology.VanKampen

section CurvesAndHurewicz

variable {k : Type*} [CommRing k]
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Mapping a point chain along a continuous map `F : C(X, Y)` gives the point chain at `F x`. -/
theorem mapChains_pointChain (F : C(X, Y)) (x : X) :
    (mapChains (k := k) F).f (pointChain x) = pointChain (F x) := by
  rw [pointChain, pointChain, map_basis]
  rfl

/-- Mapping a based path chain along `F : C(X, Y)` gives the mapped path's chain. -/
theorem mapChains_basedPathChain (F : C(X, Y)) {x y : X} (p : Path x y) :
    (mapChains (k := k) F).f (basedPathChain p) = basedPathChain (p.map F.continuous) :=
  mapChains_pathChain p.toContinuousMap F

/-- The based path chain of a constant path `Path.refl x` is a boundary. -/
theorem basedPathChain_refl_isBoundary (x : X) :
    (chain k X).IsBoundary (basedPathChain (Path.refl x)) :=
  boundary_constant x

/-- The sum `basedPathChain p + basedPathChain p.symm` is a boundary in `chain k X`. -/
theorem basedPathChain_add_symm_isBoundary {x y : X} (p : Path x y) :
    (chain k X).IsBoundary (basedPathChain p + basedPathChain p.symm) := by
  have h1 : (chain k X).IsBoundary
      (basedPathChain p + basedPathChain p.symm - basedPathChain (p.trans p.symm)) :=
    isBoundary_trans_sub p p.symm
  have h2 : (chain k X).IsBoundary
      (basedPathChain (p.trans p.symm) - basedPathChain (Path.refl x)) :=
    isBoundary_sub_of_homotopic (Path.Homotopic.trans_symm p)
  have h3 : (chain k X).IsBoundary (basedPathChain (Path.refl x)) :=
    basedPathChain_refl_isBoundary x
  have heq : (basedPathChain p + basedPathChain p.symm : ChainGroup k X 2) =
      (basedPathChain p + basedPathChain p.symm - basedPathChain (p.trans p.symm)) +
        ((basedPathChain (p.trans p.symm) - basedPathChain (Path.refl x)) +
          basedPathChain (Path.refl x)) := by
    abel
  rw [heq]
  exact h1.add (h2.add h3)

/-- The based path chain of any loop `p : Path x x` is a 1-cycle in `ordinary k X`. -/
theorem loop_basedPathChain_cycle {x : X} (p : Path x x) :
    (ordinary k X).Cycle (basedPathChain (k := k) p : (ordinary k X).M 1) := by
  change (chain k X).d (basedPathChain p) = 0
  rw [boundary_basedPathChain, sub_self]

/-- In a path-connected space with basepoint `b`, the adjusted 1-chain
`basedPathChain p + basedPathChain (chosenPath b x) - basedPathChain (chosenPath b y)` closes
any path `p : Path x y` into a 1-cycle. -/
def hurewiczChain [PathConnectedSpace X] (b : X) {x y : X} (p : Path x y) :
    (ordinary k X).M 1 :=
  basedPathChain p + basedPathChain (chosenPath b x) - basedPathChain (chosenPath b y)

/-- `hurewiczChain b p` is always a 1-cycle in `ordinary k X`. -/
theorem hurewiczChain_cycle [PathConnectedSpace X] (b : X) {x y : X} (p : Path x y) :
    (ordinary k X).Cycle (hurewiczChain (k := k) b p) := by
  rw [Cycle.iff_d_eq_zero]
  change (chain k X).d
    (basedPathChain p + basedPathChain (chosenPath b x) - basedPathChain (chosenPath b y)) = 0
  rw [map_sub, map_add, boundary_basedPathChain, boundary_basedPathChain, boundary_basedPathChain]
  abel

/-- The `hurewiczChain` of a constant path `Path.refl x` is a boundary in `ordinary k X`. -/
theorem hurewiczChain_refl_isBoundary [PathConnectedSpace X] (b x : X) :
    (ordinary k X).IsBoundary (hurewiczChain (k := k) b (Path.refl x)) := by
  have heq : hurewiczChain (k := k) b (Path.refl x) = basedPathChain (Path.refl x) := by
    unfold hurewiczChain
    abel
  rw [heq]
  exact basedPathChain_refl_isBoundary x

/-- The `hurewiczChain` of a concatenation `p.trans q` is homologous to the sum of the
`hurewiczChain`s of `p` and `q`. -/
theorem hurewiczChain_trans_sub_isBoundary [PathConnectedSpace X] (b : X) {x y z : X}
    (p : Path x y) (q : Path y z) :
    (ordinary k X).IsBoundary
      (hurewiczChain (k := k) b p + hurewiczChain (k := k) b q -
        hurewiczChain (k := k) b (p.trans q)) := by
  have heq : hurewiczChain (k := k) b p + hurewiczChain (k := k) b q -
      hurewiczChain (k := k) b (p.trans q) =
      basedPathChain p + basedPathChain q - basedPathChain (p.trans q) := by
    unfold hurewiczChain
    abel
  rw [heq]
  exact isBoundary_trans_sub p q

/-- Homotopic paths have homologous `hurewiczChain`s. -/
theorem hurewiczChain_homotopic_sub_isBoundary [PathConnectedSpace X] (b : X) {x y : X}
    {p q : Path x y} (h : p.Homotopic q) :
    (ordinary k X).IsBoundary (hurewiczChain (k := k) b p - hurewiczChain (k := k) b q) := by
  have heq : hurewiczChain (k := k) b p - hurewiczChain (k := k) b q =
      basedPathChain p - basedPathChain q := by
    unfold hurewiczChain
    abel
  rw [heq]
  exact isBoundary_sub_of_homotopic h

/-- **Cross-leaf bridge (`VanKampen.Paths` ↔ `AugmentedSingular.Curves`)**:
On any path-connected space `X` with basepoint `b`, the closed path-chain construction defines a
canonical `VanKampen.Transport X (Multiplicative (homology k X 1))`. -/
def hurewiczTransport (k : Type*) [CommRing k] {X : Type*} [TopologicalSpace X]
    [PathConnectedSpace X] (b : X) :
    VanKampen.Transport X (Multiplicative (AugmentedSingular.homology k X 1)) :=
  VanKampen.Transport.mkPath
    (fun {x y} (p : Path x y) =>
      Multiplicative.ofAdd (homologyClass (hurewiczChain (k := k) b p) (hurewiczChain_cycle b p)))
    (fun x => by
      apply Multiplicative.toAdd.injective
      change homologyClass (hurewiczChain (k := k) b (Path.refl x)) _ = 0
      exact (class_zero _).2 (hurewiczChain_refl_isBoundary b x))
    (fun p q => by
      apply Multiplicative.toAdd.injective
      rw [toAdd_mul]
      change homologyClass (hurewiczChain (k := k) b (p.trans q)) _ =
        homologyClass (hurewiczChain (k := k) b p) _ +
          homologyClass (hurewiczChain (k := k) b q) _
      rw [← class_add]
      apply (class_eq _ _).2
      have h := hurewiczChain_trans_sub_isBoundary (k := k) b p q
      have hneg : hurewiczChain (k := k) b (p.trans q) -
          (hurewiczChain (k := k) b p + hurewiczChain (k := k) b q) =
          -(hurewiczChain (k := k) b p + hurewiczChain (k := k) b q -
            hurewiczChain (k := k) b (p.trans q)) := by abel
      rw [hneg]
      simpa using h.smul (-1 : k))
    (fun p q hpq => by
      congr 1
      exact (class_eq _ _).2 (hurewiczChain_homotopic_sub_isBoundary b hpq))

/-- Evaluating `hurewiczTransport k b` on a path `p : Path x y` yields the homology class of
`hurewiczChain b p`. -/
theorem hurewiczTransport_path [PathConnectedSpace X] (b : X) {x y : X} (p : Path x y) :
    (hurewiczTransport k b).path p =
      Multiplicative.ofAdd (homologyClass (hurewiczChain (k := k) b p) (hurewiczChain_cycle b p)) :=
  rfl

/-- Evaluating `hurewiczTransport k b` on a loop `p : Path x x` at any point `x` depends only on
`basedPathChain p` (independent of `chosenPath` and basepoint `b`). -/
theorem hurewiczTransport_loop [PathConnectedSpace X] (b x : X) (p : Path x x) :
    (hurewiczTransport k b).path p =
      Multiplicative.ofAdd
        (homologyClass (A := ordinary k X) (basedPathChain (k := k) p)
          (loop_basedPathChain_cycle p)) := by
  rw [hurewiczTransport_path]
  congr 1
  apply (class_eq _ _).2
  have h0 : (ordinary k X).IsBoundary (0 : (ordinary k X).M 1) := IsBoundary.zero
  convert h0 using 1
  change (basedPathChain (k := k) p + basedPathChain (chosenPath b x) -
    basedPathChain (chosenPath b x) : ChainGroup k X 2) - basedPathChain p = 0
  abel

/-- **Canonical Hurewicz homomorphism**: for any space `X` and basepoint `x : X`, maps
traversal-order fundamental group loops `VanKampen.Loops X x` into
`Multiplicative (homology k X 1)`. -/
def hurewiczHom (k : Type*) [CommRing k] {X : Type*} [TopologicalSpace X] (x : X) :
    VanKampen.Loops X x →* Multiplicative (AugmentedSingular.homology k X 1) where
  toFun u :=
    Quotient.liftOn (VanKampen.toPathClass u)
      (fun p : Path x x =>
        Multiplicative.ofAdd
          (homologyClass (A := ordinary k X) (basedPathChain (k := k) p)
            (loop_basedPathChain_cycle p)))
      (fun _ _ hpq =>
        congrArg Multiplicative.ofAdd ((class_eq _ _).2 (isBoundary_sub_of_homotopic hpq)))
  map_one' := by
    apply Multiplicative.toAdd.injective
    change homologyClass (A := ordinary k X) (basedPathChain (k := k) (Path.refl x)) _ = 0
    exact (class_zero _).2 (basedPathChain_refl_isBoundary x)
  map_mul' u v := by
    obtain ⟨p, hp⟩ := Quotient.exists_rep (VanKampen.toPathClass u)
    obtain ⟨q, hq⟩ := Quotient.exists_rep (VanKampen.toPathClass v)
    have hmul : VanKampen.toPathClass (u * v) = Path.Homotopic.Quotient.mk (p.trans q) := by
      rw [VanKampen.toPathClass_mul, ← hp, ← hq]
      rfl
    apply Multiplicative.toAdd.injective
    rw [toAdd_mul]
    change Multiplicative.toAdd (Quotient.liftOn (VanKampen.toPathClass (u * v)) _ _) =
      Multiplicative.toAdd (Quotient.liftOn (VanKampen.toPathClass u) _ _) +
        Multiplicative.toAdd (Quotient.liftOn (VanKampen.toPathClass v) _ _)
    rw [hmul, ← hp, ← hq]
    let cp : (ordinary k X).M 1 := basedPathChain (k := k) p
    let cq : (ordinary k X).M 1 := basedPathChain (k := k) q
    let cpq : (ordinary k X).M 1 := basedPathChain (k := k) (p.trans q)
    change homologyClass (A := ordinary k X) cpq (loop_basedPathChain_cycle (p.trans q)) =
      homologyClass (A := ordinary k X) cp (loop_basedPathChain_cycle p) +
        homologyClass (A := ordinary k X) cq (loop_basedPathChain_cycle q)
    rw [← class_add (A := ordinary k X) (loop_basedPathChain_cycle p) (loop_basedPathChain_cycle q)]
    apply (class_eq _ _).2
    have h1 : (ordinary k X).IsBoundary (cp + cq - cpq) := isBoundary_trans_sub (k := k) p q
    have h2 : (ordinary k X).IsBoundary (-(cp + cq - cpq)) := by simpa using h1.smul (-1 : k)
    convert h2 using 1
    abel

/-- Explicit formula for `hurewiczHom` on a concrete loop representative `p : Path x x`. -/
theorem hurewiczHom_mk (x : X) (p : Path x x) :
    hurewiczHom k x (VanKampen.toLoop (Path.Homotopic.Quotient.mk p)) =
      Multiplicative.ofAdd
        (homologyClass (A := ordinary k X) (basedPathChain (k := k) p)
          (loop_basedPathChain_cycle p)) :=
  rfl

/-- Agreement theorem: on a path-connected space `X`, the loop homomorphism of
`hurewiczTransport k b` at any point `x : X` is literally `hurewiczHom k x`! -/
theorem hurewiczTransport_loops_eq_hurewiczHom [PathConnectedSpace X] (b x : X) :
    (hurewiczTransport k b).loops x = hurewiczHom k x :=
  MonoidHom.ext fun u => by
    obtain ⟨p, hp⟩ := Quotient.exists_rep (VanKampen.toPathClass u)
    have hu : u = VanKampen.toLoop (Path.Homotopic.Quotient.mk p) :=
      VanKampen.toPathClass_injective x hp.symm
    rw [hu, hurewiczHom_mk]
    exact hurewiczTransport_loop (k := k) b x p

/-- Changing the basepoint `b₁ ↦ b₂` transforms `hurewiczTransport` by an explicit gauge
transformation (`VanKampen.Transport.gauge`). -/
theorem hurewiczTransport_gauge_basepoint [PathConnectedSpace X] (b₁ b₂ : X) :
    GaugeEquiv (hurewiczTransport k b₁) (hurewiczTransport k b₂) := by
  rw [gaugeEquiv_iff_loops_conj b₁]
  refine ⟨1, fun u => ?_⟩
  rw [hurewiczTransport_loops_eq_hurewiczHom (k := k),
    hurewiczTransport_loops_eq_hurewiczHom (k := k)]
  simp

/-- The Hurewicz homomorphism sends every commutator `u * v * u⁻¹ * v⁻¹` to `1` (factoring
through abelianization since `H₁(X; k)` is abelian). -/
theorem hurewiczHom_commutator (x : X) (u v : VanKampen.Loops X x) :
    hurewiczHom k x (u * v * u⁻¹ * v⁻¹) = 1 := by
  rw [map_mul, map_mul, map_mul, map_inv, map_inv]
  rw [mul_comm (hurewiczHom k x u) (hurewiczHom k x v), mul_assoc, mul_assoc,
    mul_inv_cancel_left, mul_inv_cancel]

/-- Induced homomorphism on ordinary degree-1 homology `homology k X 1 →ₗ[k] homology k Y 1`
from a continuous map `F : C(X, Y)`. -/
def ordinaryHomologyMap (k : Type*) [CommRing k] (F : C(X, Y)) (n : ℕ) :
    AugmentedSingular.homology k X n →ₗ[k] AugmentedSingular.homology k Y n :=
  ({ f := fun {m} => (mapChains (k := k) F).f (n := m + 1)
     comm := fun x => (mapChains (k := k) F).comm x } :
      (ordinary k X).Hom (ordinary k Y)).homologyMap n

/-- **Naturality of the Hurewicz homomorphism**: for any continuous map `F : C(X, Y)` and basepoint
`x : X`, `ordinaryHomologyMap k F 1` intertwines `hurewiczHom k x` and `hurewiczHom k (F x)`. -/
theorem hurewiczHom_natural (F : C(X, Y)) (x : X) (u : VanKampen.Loops X x) :
    Multiplicative.toAdd (hurewiczHom k (F x) (mapBasedLoops F (.refl (F x)) u)) =
      ordinaryHomologyMap k F 1 (Multiplicative.toAdd (hurewiczHom k x u)) := by
  obtain ⟨p, hp⟩ := Quotient.exists_rep (VanKampen.toPathClass u)
  have hu : u = VanKampen.toLoop (Path.Homotopic.Quotient.mk p) :=
    VanKampen.toPathClass_injective x hp.symm
  have hmap : mapBasedLoops F (.refl (F x)) u =
      VanKampen.toLoop (Path.Homotopic.Quotient.mk (p.map F.continuous)) := by
    apply VanKampen.toPathClass_injective (F x)
    rw [toPathClass_mapBasedLoops, rev_refl, Path.Homotopic.Quotient.refl_trans,
      Path.Homotopic.Quotient.trans_refl, ← hp]
    rfl
  rw [hmap, hu, hurewiczHom_mk, hurewiczHom_mk]
  change homologyClass (basedPathChain (k := k) (p.map F.continuous) : (ordinary k Y).M 1) _ =
    homologyClass ((mapChains (k := k) F).f (basedPathChain p) : (ordinary k Y).M 1) _
  have heq : (basedPathChain (k := k) (p.map F.continuous) : (ordinary k Y).M 1) =
      (mapChains (k := k) F).f (basedPathChain p) :=
    (mapChains_basedPathChain F p).symm
  simp only [heq]

/-- On a simply connected space `X`, `hurewiczTransport k b` is identically trivial, matching
`vanishes_first_homology`. -/
theorem hurewiczTransport_trivial_of_simplyConnected [SimplyConnectedSpace X] (b : X) :
    hurewiczTransport k b =
      trivialTransport X (Multiplicative (AugmentedSingular.homology k X 1)) := by
  ext x y p
  have hvan : Subsingleton (AugmentedSingular.homology k X 1) :=
    vanishes_iff.mp (vanishes_first_homology (k := k) (X := X))
  have hsub : Subsingleton (Multiplicative (AugmentedSingular.homology k X 1)) :=
    Equiv.subsingleton_congr Multiplicative.ofAdd |>.2 hvan
  exact Subsingleton.elim _ _

end CurvesAndHurewicz

section LowDegreesSummary

variable (k : Type*) [CommRing k]
variable {X : Type*} [TopologicalSpace X]

/-- Chain-homotopy identity for `pathContraction` in degree `1`:
`d (pathContraction b x) + basepointMap b (d x) = x`. -/
theorem pathContraction_chain_homotopy [PathConnectedSpace X] (b : X) (x : ChainGroup k X 1) :
    (chain k X).d (pathContraction b x) + basepointMap b ((chain k X).d x) = x := by
  rw [boundary_pathContraction]
  abel

/-- On a path-connected space `X`, the reduced degree-0 augmented singular homology
`reduced k X 0` is trivial (`Subsingleton`). -/
theorem reduced_zero_subsingleton [PathConnectedSpace X] :
    Subsingleton (AugmentedSingular.reduced k X 0) :=
  vanishes_iff.mp (vanishes_reduced_zero (k := k) (X := X))

/-- On a simply connected space `X`, the ordinary degree-1 singular homology
`homology k X 1` is trivial (`Subsingleton`). -/
theorem first_homology_subsingleton [SimplyConnectedSpace X] :
    Subsingleton (AugmentedSingular.homology k X 1) :=
  vanishes_iff.mp (vanishes_first_homology (k := k) (X := X))

/-- On a path-connected space `X`, the augmentation linear map `augmentationHomology` is bijective
and yields a canonical linear equivalence `homology k X 0 ≃ₗ[k] k`. -/
def degreeZeroHomologyEquiv [PathConnectedSpace X] :
    AugmentedSingular.homology k X 0 ≃ₗ[k] k :=
  (hom0 (k := k) (X := X)).some

/-- Over a field `K`, the degree-0 ordinary homology of a path-connected space has `finrank` 1,
and the degree-1 homology of a simply connected space has `finrank` 0. -/
theorem finrank_low_degrees (K : Type*) [Field K] [SimplyConnectedSpace X] :
    Module.finrank K (AugmentedSingular.homology K X 0) = 1 ∧
      Module.finrank K (AugmentedSingular.homology K X 1) = 0 := by
  refine ⟨(degreeZeroHomologyEquiv K).finrank_eq.trans (Module.finrank_self K), ?_⟩
  have := first_homology_subsingleton K (X := X)
  exact Module.finrank_zero_of_subsingleton

/-- Bundled pillar package unifying `AugmentedSingular.Curves`, `AugmentedSingular.LowDegrees`,
and the Hurewicz transport bridge to `VanKampen.Paths`. -/
structure AugmentedCurvesHurewiczPackage (k : Type*) [CommRing k]
    (X : Type*) [TopologicalSpace X] [PathConnectedSpace X] (b : X) where
  /-- Canonical degree-0 homology isomorphism `H₀(X; k) ≃ₗ[k] k`. -/
  degZeroEquiv : AugmentedSingular.homology k X 0 ≃ₗ[k] k
  /-- Vanishing of reduced degree-0 homology `H̃₀(X; k) = 0`. -/
  reduced_zero_vanishes : Subsingleton (AugmentedSingular.reduced k X 0)
  /-- Canonical Hurewicz transport `VanKampen.Transport X (Multiplicative (H₁(X; k)))`. -/
  transport : VanKampen.Transport X (Multiplicative (AugmentedSingular.homology k X 1))
  /-- Canonical Hurewicz homomorphism `Loops X b →* Multiplicative (H₁(X; k))`. -/
  hurewicz : VanKampen.Loops X b →* Multiplicative (AugmentedSingular.homology k X 1)
  /-- Agreement of the loop specialization of `transport` with `hurewicz`. -/
  transport_loops_eq : transport.loops b = hurewicz
  /-- Commutators vanish under `hurewicz`. -/
  commutator_trivial : ∀ u v : VanKampen.Loops X b, hurewicz (u * v * u⁻¹ * v⁻¹) = 1
  /-- Chain homotopy identity `d ∘ pathContraction + basepointMap ∘ d = id` in degree 1. -/
  contraction_homotopy : ∀ x : ChainGroup k X 1,
    (chain k X).d (pathContraction b x) + basepointMap b ((chain k X).d x) = x

/-- Canonical construction of `AugmentedCurvesHurewiczPackage` for any path-connected space `X`. -/
def AugmentedCurvesHurewiczPackage.ofSpace (k : Type*) [CommRing k]
    (X : Type*) [TopologicalSpace X] [PathConnectedSpace X] (b : X) :
    AugmentedCurvesHurewiczPackage k X b where
  degZeroEquiv := degreeZeroHomologyEquiv k
  reduced_zero_vanishes := reduced_zero_subsingleton k
  transport := hurewiczTransport k b
  hurewicz := hurewiczHom k b
  transport_loops_eq := hurewiczTransport_loops_eq_hurewiczHom b b
  commutator_trivial := hurewiczHom_commutator b
  contraction_homotopy := pathContraction_chain_homotopy k b

end LowDegreesSummary

end AugmentedCurvesLowDegreesHurewicz

/-!
## Section 6: Homotopy-Sphere Recognition Interface & Four-Manifold Bridge

We connect `ExoticS4.Lib.Interfaces.HomotopySphere` directly to `LocalHomology.Orientation` and
`AugmentedSingular.LowDegrees`, establishing the Euclidean atlas of any `ClosedSmooth4`, the exact
four-manifold Betti formula `eulerChar4 X = 2 + b₂(X)`, a six-way recognition equivalence, and
`HomotopySphereRecognitionProfile`.
-/

section HomotopySphereRecognitionBridge

open CategoryTheory
open ExoticS4
open ExoticS4.HomotopySphere

/-- Every `ClosedSmooth4` is locally path-connected via its `E4` charts. -/
theorem closedSmooth4_locallyPathConnected (X : ClosedSmooth4) :
    LocallyPathConnectedSpace X :=
  ChartedSpace.locallyPathConnectedSpace E4 X

/-- Every `ClosedSmooth4` is path-connected (being connected and locally path-connected). -/
theorem closedSmooth4_pathConnected (X : ClosedSmooth4) :
    PathConnectedSpace X := by
  have : LocallyPathConnectedSpace X := closedSmooth4_locallyPathConnected X
  exact pathConnectedSpace_iff_connectedSpace.2 inferInstance

/-- Every `ClosedSmooth4` carries a `LocalHomology.HasEuclideanAtlas X 4` in the local-homology
library. -/
theorem closedSmooth4_hasEuclideanAtlas (X : ClosedSmooth4) :
    HasEuclideanAtlas X (3 + 1) :=
  ExoticS4.HomotopySphere.hasEuclideanAtlas

/-- For any `X : ClosedSmooth4` with `[SimplyConnectedSpace X]`, `LocalHomology.Orientation`
provides a canonical `R`-linear orientation isomorphism `Homology R X 4 ≃ₗ[R] R` at every
basepoint `x : X`. -/
def closedSmooth4LocalOrientationEquiv (R : Type*) [CommRing R] (X : ClosedSmooth4)
    [SimplyConnectedSpace X] (x : X) :
    SingularChains.Homology R X 4 ≃ₗ[R] R := by
  haveI : LocallyPathConnectedSpace X := closedSmooth4_locallyPathConnected X
  exact Orientation.orientation R (closedSmooth4_hasEuclideanAtlas X) x

/-- Mathlib's top-degree integral singular homology `intHomology X 4` of a closed simply connected
smooth four-manifold is canonically isomorphic to `ℤ`. -/
def closedSmooth4IntHomologyFourEquiv (X : ClosedSmooth4) [SimplyConnectedSpace X] (x : X) :
    intHomology X 4 ≃ₗ[ℤ] ℤ :=
  (singularHomologyEquiv ℤ X 4).trans (closedSmooth4LocalOrientationEquiv ℤ X x)

/-- Mathlib's top-degree rational singular homology `ratHomology X 4` of a closed simply connected
smooth four-manifold is canonically isomorphic to `ℚ`. -/
def closedSmooth4RatHomologyFourEquiv (X : ClosedSmooth4) [SimplyConnectedSpace X] (x : X) :
    ratHomology X 4 ≃ₗ[ℚ] ℚ :=
  (singularHomologyEquiv ℚ X 4).trans (closedSmooth4LocalOrientationEquiv ℚ X x)

/-- Rational Betti numbers in degrees `0, 1, 3, 4` and above `4` for any closed simply connected
smooth four-manifold `X`. -/
theorem closedSmooth4_rational_betti_profile (X : ClosedSmooth4) [SimplyConnectedSpace X] :
    Module.finrank ℚ (ratHomology X 0) = 1 ∧
    Module.finrank ℚ (ratHomology X 1) = 0 ∧
    Module.finrank ℚ (ratHomology X 3) = 0 ∧
    Module.finrank ℚ (ratHomology X 4) = 1 ∧
    ∀ i : ℕ, 4 < i → Module.finrank ℚ (ratHomology X i) = 0 := by
  refine ⟨finrank_singularHomology_zero, ?_, ?_, finrank_singularHomology_four, ?_⟩
  · have : Subsingleton (ratHomology X 1) :=
      ModuleCat.isZero_iff_subsingleton.1 (isZero_singularHomology_one ℚ X)
    exact Module.finrank_zero_of_subsingleton
  · have : Subsingleton (ratHomology X 3) :=
      ModuleCat.isZero_iff_subsingleton.1 (isZero_singularHomology_three (X := X) ℚ)
    exact Module.finrank_zero_of_subsingleton
  · intro i hi
    have : Subsingleton (ratHomology X i) :=
      ModuleCat.isZero_iff_subsingleton.1 ((ratHomology_finite X i).2 hi)
    exact Module.finrank_zero_of_subsingleton

/-- **Exact four-manifold Betti formula**: for every closed simply connected smooth four-manifold
`X`, `eulerChar4 X = 2 + Module.finrank ℚ (ratHomology X 2)`. -/
theorem closedSmooth4_eulerChar_eq_two_add_b2 (X : ClosedSmooth4) [SimplyConnectedSpace X] :
    eulerChar4 X = 2 + (Module.finrank ℚ (ratHomology X 2) : ℤ) := by
  obtain ⟨h0, h1, h3, h4, _⟩ := closedSmooth4_rational_betti_profile X
  unfold eulerChar4
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, h0, h1, h3, h4]
  ring

/-- The Euler characteristic of any closed simply connected smooth four-manifold is at least `2`. -/
theorem closedSmooth4_two_le_eulerChar (X : ClosedSmooth4) [SimplyConnectedSpace X] :
    2 ≤ eulerChar4 X := by
  rw [closedSmooth4_eulerChar_eq_two_add_b2 X]
  omega

/-- Universal-coefficient clearing of denominators: vanishing of integral homology in positive
degree `n + 1` of any `FaceSystem` implies vanishing of rational homology in the same degree. -/
theorem rational_vanishing_of_integral (A : FaceSystem) {n : ℕ}
    (hZ : (A.chain ℤ).Vanishes (n + 1)) : (A.chain ℚ).Vanishes (n + 1) := by
  intro x hx
  obtain ⟨r, hr, z, hz⟩ := FaceSystem.clear_denominators x
  have hdz : (A.chain ℤ).d z = 0 := by
    apply FaceSystem.rationalize_injective A (n := n)
    change FaceSystem.changeCoefficients A (Int.castRingHom ℚ) n ((A.chain ℤ).d z) =
      FaceSystem.changeCoefficients A (Int.castRingHom ℚ) n 0
    rw [map_zero, ← FaceSystem.changeCoefficients_comm]
    have hz' : FaceSystem.changeCoefficients A (Int.castRingHom ℚ) (n + 1) z = (r : ℚ) • x :=
      hz.symm
    rw [hz', map_smul, (AugmentedComplex.Cycle.iff_d_eq_zero _).1 hx, smul_zero]
  obtain ⟨w, hw⟩ := hZ z ((AugmentedComplex.Cycle.iff_d_eq_zero _).2 hdz)
  refine ⟨(r : ℚ)⁻¹ • FaceSystem.rationalize (A.C (n + 2)) w, ?_⟩
  rw [map_smul]
  have hcomm : (A.chain ℚ).d (FaceSystem.rationalize (A.C (n + 2)) w) =
      FaceSystem.rationalize (A.C (n + 1)) ((A.chain ℤ).d w) :=
    FaceSystem.changeCoefficients_comm A (Int.castRingHom ℚ) w
  rw [hcomm, hw, ← hz, smul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hr.ne'), one_smul]

/-- **Six-way recognition equivalence** for a closed simply connected smooth four-manifold `X`:
Euler characteristic `2`, vanishing second rational Betti number, vanishing `ratHomology X 2`,
vanishing `intHomology X 2`, `IsIntegralHomologySphere4 X`, and vanishing
`SingularChains.Homology ℤ X 2` are all pairwise equivalent. -/
theorem closedSmooth4_recognition_tfae (X : ClosedSmooth4) [SimplyConnectedSpace X] :
    List.TFAE
      [ eulerChar4 X = 2,
        Module.finrank ℚ (ratHomology X 2) = 0,
        Limits.IsZero (ratHomology X 2),
        Limits.IsZero (intHomology X 2),
        IsIntegralHomologySphere4 X,
        Subsingleton (SingularChains.Homology ℤ X 2) ] := by
  tfae_have 1 ↔ 2 := by
    rw [closedSmooth4_eulerChar_eq_two_add_b2 X]
    omega
  tfae_have 2 → 3 := by
    intro h2
    have : Module.Finite ℚ (ratHomology X 2) := (ratHomology_finite X 2).1
    have : Subsingleton (ratHomology X 2) := Module.finrank_zero_iff.1 h2
    exact ModuleCat.isZero_of_subsingleton (ratHomology X 2)
  tfae_have 3 → 4 := by
    intro hq
    have hs : Subsingleton (SingularChains.Homology ℚ X 2) :=
      (isZero_singularHomology_iff ℚ X 2).1 hq
    exact (isZero_singularHomology_iff ℤ X 2).2 (H2_of_rational hs)
  tfae_have 4 → 5 := by
    intro hz i hi hi4
    have : i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases this with rfl | rfl | rfl
    · exact intHomology_one_isZero X
    · exact hz
    · exact intHomology_three_isZero X
  tfae_have 5 → 6 := fun h =>
    (isZero_singularHomology_iff ℤ X 2).1 (h 2 (by omega) (by omega))
  tfae_have 6 → 2 := by
    intro hZ
    have hZvan : (AugmentedSingular.chain ℤ X).Vanishes 3 :=
      AugmentedComplex.vanishes_iff.mpr hZ
    have hQvan : (AugmentedSingular.chain ℚ X).Vanishes 3 :=
      rational_vanishing_of_integral (AugmentedSingular.singular X) hZvan
    have hq : Subsingleton (SingularChains.Homology ℚ X 2) :=
      AugmentedComplex.vanishes_iff.mp hQvan
    have : Subsingleton (ratHomology X 2) :=
      (singularHomologyEquiv ℚ X 2).toEquiv.subsingleton_congr.2 hq
    exact Module.finrank_zero_of_subsingleton
  tfae_finish

/-- Any of the six equivalent conditions in `closedSmooth4_recognition_tfae` implies homotopy
equivalence with `S4`. -/
theorem closedSmooth4_homotopyEquiv_S4_of_b2_zero (X : ClosedSmooth4) [SimplyConnectedSpace X]
    (hb2 : Module.finrank ℚ (ratHomology X 2) = 0) :
    Nonempty (ContinuousMap.HomotopyEquiv X S4) := by
  have hχ : eulerChar4 X = 2 := ((closedSmooth4_recognition_tfae X).out 1 2).2 hb2
  exact homotopyEquiv_sphere_of_simplyConnected_of_eulerChar X hχ

/-- If `intHomology X 2` is free, finite, and of rank `0` over `ℤ`, then `X` is homotopy
equivalent to `S4`. -/
theorem closedSmooth4_homotopyEquiv_S4_of_free_intH2 (X : ClosedSmooth4) [SimplyConnectedSpace X]
    [Module.Free ℤ (intHomology X 2)] [Module.Finite ℤ (intHomology X 2)]
    (h0 : Module.finrank ℤ (intHomology X 2) = 0) :
    Nonempty (ContinuousMap.HomotopyEquiv X S4) := by
  have hz : Limits.IsZero (intHomology X 2) :=
    isZero_of_free_of_finrank_eq_zero (intHomology X 2) h0
  have hsph : IsIntegralHomologySphere4 X := ((closedSmooth4_recognition_tfae X).out 4 5).1 hz
  exact homotopyEquiv_sphere_of_homologySphere X hsph

/-- Bundled recognition profile unifying `Interfaces.HomotopySphere` with `LocalHomology` and
`AugmentedSingular` on a closed simply connected smooth four-manifold with `χ(X) = 2`. -/
structure HomotopySphereRecognitionProfile (X : ClosedSmooth4) [SimplyConnectedSpace X] where
  /-- Rational Euler characteristic equals `2`. -/
  euler_eq_two : eulerChar4 X = 2
  /-- Integral homology four-sphere certification (`H₁ = H₂ = H₃ = 0`). -/
  is_integral_sphere : IsIntegralHomologySphere4 X
  /-- Rational homology is finite-dimensional in every degree and vanishes for `i > 4`. -/
  rat_finite : ∀ i : ℕ,
    Module.Finite ℚ (ratHomology X i) ∧ (4 < i → Limits.IsZero (ratHomology X i))
  /-- Top-degree integral homology identification `H₄(X; ℤ) ≃ₗ[ℤ] ℤ` at every basepoint. -/
  intTopEquiv : X → (intHomology X 4 ≃ₗ[ℤ] ℤ)
  /-- Top-degree rational homology identification `H₄(X; ℚ) ≃ₗ[ℚ] ℚ` at every basepoint. -/
  ratTopEquiv : X → (ratHomology X 4 ≃ₗ[ℚ] ℚ)
  /-- Homotopy equivalence witness `X ≃ₕ S⁴`. -/
  homotopyEquivS4 : ContinuousMap.HomotopyEquiv X S4

/-- Canonical construction of `HomotopySphereRecognitionProfile` from `eulerChar4 X = 2`. -/
def HomotopySphereRecognitionProfile.ofEulerTwo (X : ClosedSmooth4) [SimplyConnectedSpace X]
    (hχ : eulerChar4 X = 2) : HomotopySphereRecognitionProfile X where
  euler_eq_two := hχ
  is_integral_sphere := isIntegralHomologySphere4_of_eulerChar X hχ
  rat_finite := ratHomology_finite X
  intTopEquiv := closedSmooth4IntHomologyFourEquiv X
  ratTopEquiv := closedSmooth4RatHomologyFourEquiv X
  homotopyEquivS4 := (homotopyEquiv_sphere_of_simplyConnected_of_eulerChar X hχ).some

end HomotopySphereRecognitionBridge

/-!
## Section 7: Master Grand Unification of All Sixteen Leaves

We assemble all six pillar packages into `LocalHomologyVanKampenOrientationMasterAssembly`,
providing a single unified entry point over a closed simply connected smooth four-manifold `X`
with `eulerChar4 X = 2`, an arbitrary open cover `U` with group `G`, and proving master
cross-leaf coherence theorems synthesizing all sixteen imported leaves.
-/

section MasterGrandUnification

open CategoryTheory
open ExoticS4
open ExoticS4.HomotopySphere
open OAI.AlgebraicTopology.VanKampen
open OAI.AlgebraicTopology.AugmentedSingular

/-- **Master Grand-Unification Assembly** uniting all sixteen leaves:
1. `EuclideanLocalHomologyPackage` (`RealLine`, `Suspension`, `EuclideanCharts`),
2. `CompactStalkPrimitivePackage` (`LocalBoundaries`, `Stalks`, `RelativeSolutions`),
3. `CoveringSectionOrientationPackage` (`CoveringSpace`, `GlobalSections`, `Orientation`),
4. `VanKampenSubdivisionNestedPackage` (`VanKampen.{Paths, Subdivision, SubspacePaths}`,
   `NestedSubspaces`),
5. `AugmentedCurvesHurewiczPackage` (`AugmentedSingular.{Curves, LowDegrees}` + Hurewicz
   transport bridge),
6. `HomotopySphereRecognitionProfile` (`Interfaces.HomotopySphere` + `ClosedSmooth4`). -/
structure LocalHomologyVanKampenOrientationMasterAssembly
    (R : Type*) [CommRing R] (G : Type*) [Group G] {ι : Type*}
    (X : ClosedSmooth4) [SimplyConnectedSpace X] [LocallyPathConnectedSpace X]
    (U : ι → Set X) (b : X) where
  /-- Pillar 1: real-line, suspension, and Euclidean chart local homology concentration. -/
  euclidean : EuclideanLocalHomologyPackage R X 3
  /-- Pillar 2: local boundaries, compact stalk separation, and primitive torsor patching. -/
  stalks : CompactStalkPrimitivePackage R X 3
  /-- Pillar 3: primitive-germ covering monodromy, global sections, and orientation duality. -/
  orientation : CoveringSectionOrientationPackage R X 3
  /-- Pillar 4: Van Kampen transport, interval subdivision development, and nested subspaces. -/
  vankampen : VanKampenSubdivisionNestedPackage X G U
  /-- Pillar 5: augmented singular curves, low-degree homology, and Hurewicz transport. -/
  hurewicz : AugmentedCurvesHurewiczPackage R X b
  /-- Pillar 6: Mathlib singular homology and Euler-two homotopy four-sphere recognition. -/
  recognition : HomotopySphereRecognitionProfile X

/-- Canonical master constructor building `LocalHomologyVanKampenOrientationMasterAssembly` from a
closed simply connected smooth four-manifold `X` with `eulerChar4 X = 2` and any open cover `U`. -/
def LocalHomologyVanKampenOrientationMasterAssembly.build
    (R : Type*) [CommRing R] (G : Type*) [Group G] {ι : Type*}
    (X : ClosedSmooth4) [SimplyConnectedSpace X] [LocallyPathConnectedSpace X]
    (U : ι → Set X) (ou : ∀ i, IsOpen (U i)) (cu : ∀ x : X, ∃ i, x ∈ U i)
    (b : X) (hχ : eulerChar4 X = 2) :
    LocalHomologyVanKampenOrientationMasterAssembly R G X U b where
  euclidean := EuclideanLocalHomologyPackage.ofAtlas R (closedSmooth4_hasEuclideanAtlas X)
  stalks := CompactStalkPrimitivePackage.ofAtlas R (closedSmooth4_hasEuclideanAtlas X)
  orientation := CoveringSectionOrientationPackage.ofAtlas R (closedSmooth4_hasEuclideanAtlas X)
  vankampen := VanKampenSubdivisionNestedPackage.ofCover X G U ou cu
  hurewicz := AugmentedCurvesHurewiczPackage.ofSpace R X b
  recognition := HomotopySphereRecognitionProfile.ofEulerTwo X hχ

/-- **Cross-pillar local-to-global stalk coherence**: in any master assembly over `X`, pointwise
local homology concentrates in degree `4`, compact subsets vanish above degree `4`, global
orientation identifies `H₄(X; R) ≃ₗ[R] R` with `H₃(X; R) = 0` and `H_j(X; R) = 0` (`j > 4`), and
Mathlib's `intHomology X 4` / `ratHomology X 4` are rank one while `H₁, H₂, H₃` vanish over `ℤ`. -/
theorem master_local_global_stalk_coherence
    {R : Type*} [CommRing R] {G : Type*} [Group G] {ι : Type*}
    {X : ClosedSmooth4} [SimplyConnectedSpace X] [LocallyPathConnectedSpace X]
    {U : ι → Set X} {b : X}
    (M : LocalHomologyVanKampenOrientationMasterAssembly R G X U b) (x : X) :
    Nonempty (HomologyAt R X {x} 4 ≃ₗ[R] R) ∧
    (∀ j : ℕ, j ≠ 4 → Subsingleton (HomologyAt R X {x} j)) ∧
    Nonempty (SingularChains.Homology R X 4 ≃ₗ[R] R) ∧
    Subsingleton (SingularChains.Homology R X 3) ∧
    (∀ j : ℕ, 4 < j → Subsingleton (SingularChains.Homology R X j)) ∧
    IsIntegralHomologySphere4 X ∧
    Nonempty (intHomology X 4 ≃ₗ[ℤ] ℤ) ∧
    Nonempty (ratHomology X 4 ≃ₗ[ℚ] ℚ) :=
  ⟨⟨M.euclidean.topEquiv x⟩,
   M.euclidean.vanishes_elsewhere x,
   ⟨M.orientation.orientation x⟩,
   M.orientation.vanishes_below_top,
   M.orientation.vanishes_above_dimension,
   M.recognition.is_integral_sphere,
   ⟨M.recognition.intTopEquiv x⟩,
   ⟨M.recognition.ratTopEquiv x⟩⟩

/-- **Cross-pillar monodromy, Hurewicz, and subdivision coherence**: simultaneously certifies
triviality of covering monodromy on `PrimitiveGerms z`, triviality of the Hurewicz transport
`hurewiczTransport R b`, exactness of interval-subdivision development against any global
transport `S`, and nested-subspace homeomorphisms on `X`. -/
theorem master_vanKampen_hurewicz_germ_coherence
    {R : Type*} [CommRing R] {G : Type*} [Group G] {ι : Type*}
    {X : ClosedSmooth4} [SimplyConnectedSpace X] [LocallyPathConnectedSpace X]
    {U : ι → Set X} {b : X}
    (M : LocalHomologyVanKampenOrientationMasterAssembly R G X U b) :
    (∀ (z : Chains R X 3) (hz : z ∈ (singularComplex R X).Z 3) (x : X)
      (u : VanKampen.Loops X x), germMonodromy z hz M.orientation.atlas x u = 1) ∧
    (hurewiczTransport R b =
      trivialTransport X (Multiplicative (AugmentedSingular.homology R X 1))) ∧
    (∀ (S : Transport X G) (p : C(I, X)) (t : I),
      M.vankampen.developMap (fun i => S.pull (into (U i))) (agreesOnOverlaps_of_global U S) p t =
        (S.pull p).path (segmentPath 0 t)) ∧
    (∀ {s t : Set X}, s ⊆ t → Nonempty (subtypePreimage s t ≃ₜ s)) :=
  ⟨M.orientation.monodromy_trivial,
   hurewiczTransport_trivial_of_simplyConnected b,
   M.vankampen.developMap_global,
   fun h => ⟨M.vankampen.nestedHomeo h⟩⟩

/-- **Cross-pillar orientation-unit and stalk-patching coherence**: for any two basepoints `x, y`
of `X`, the orientation transition unit satisfies the multiplicative cocycle law, compact subsets
enjoy unique Mayer–Vietoris `PrimitiveClass` patching, and `H₁(X; R) = 0` matches
`H̃₀(X; R) = 0`. -/
theorem master_orientation_patching_lowDegree_coherence
    {R : Type*} [CommRing R] {G : Type*} [Group G] {ι : Type*}
    {X : ClosedSmooth4} [SimplyConnectedSpace X] [LocallyPathConnectedSpace X]
    {U : ι → Set X} {b : X}
    (M : LocalHomologyVanKampenOrientationMasterAssembly R G X U b) (x y w : X) :
    orientationTransitionUnit R M.orientation.atlas x y *
        orientationTransitionUnit R M.orientation.atlas y w =
      orientationTransitionUnit R M.orientation.atlas x w ∧
    Subsingleton (AugmentedSingular.reduced R X 0) ∧
    Subsingleton (AugmentedSingular.homology R X 1) ∧
    Nonempty (AugmentedSingular.homology R X 0 ≃ₗ[R] R) ∧
    (∀ {K : Set X}, IsCompact K → ∀ j : ℕ, 4 < j → Subsingleton (HomologyAt R X K j)) :=
  ⟨orientationTransitionUnit_mul R M.orientation.atlas x y w,
   M.hurewicz.reduced_zero_vanishes,
   first_homology_subsingleton R,
   ⟨M.hurewicz.degZeroEquiv⟩,
   M.stalks.vanishes_above⟩

/-- **Top-level sixteen-leaf unification theorem**: for any closed simply connected smooth
four-manifold `X` with `eulerChar4 X = 2` (equivalently `b₂(X) = 0`), any commutative ring `R`,
any group `G`, and any open cover `U` of `X`, the full six-pillar master assembly exists and
simultaneously certifies local homology concentration, compact stalk separation, trivial germ
monodromy, subdivision parallel development, trivial Hurewicz transport, integral homology-sphere
status, and homotopy equivalence `X ≃ₕ S⁴`. -/
theorem sixteen_leaf_unification_certification
    (R : Type*) [CommRing R] (G : Type*) [Group G] {ι : Type*}
    (X : ClosedSmooth4) [SimplyConnectedSpace X]
    (U : ι → Set X) (ou : ∀ i, IsOpen (U i)) (cu : ∀ x : X, ∃ i, x ∈ U i)
    (hχ : eulerChar4 X = 2) :
    Nonempty (ContinuousMap.HomotopyEquiv X S4) ∧
    IsIntegralHomologySphere4 X ∧
    (∀ x : X, Nonempty (HomologyAt R X {x} 4 ≃ₗ[R] R)) ∧
    Subsingleton (SingularChains.Homology R X 3) ∧
    Subsingleton (AugmentedSingular.homology R X 1) ∧
    (∀ (S : Transport X G) (p : C(I, X)) (t : I),
      develop (fun i => S.pull (into (U i))) ou cu (agreesOnOverlaps_of_global U S) p t =
        (S.pull p).path (segmentPath 0 t)) := by
  have : LocallyPathConnectedSpace X := closedSmooth4_locallyPathConnected X
  let b : X := Classical.arbitrary X
  let M := LocalHomologyVanKampenOrientationMasterAssembly.build R G X U ou cu b hχ
  exact ⟨⟨M.recognition.homotopyEquivS4⟩,
    M.recognition.is_integral_sphere,
    fun x => ⟨M.euclidean.topEquiv x⟩,
    M.orientation.vanishes_below_top,
    first_homology_subsingleton R,
    M.vankampen.developMap_global⟩

end MasterGrandUnification

end ExoticS4.Paper.HomotopySphere.LocalHomologyVanKampenOrientationAssembly
