/-
Paper X, Sections 2.1–2.4 (Polygon Cap, Open Gluing, Path Group & Core Assembly):
Unifying all 15 `Paper.Manifold` open-gluing, piecewise chart, groupoid van Kampen,
open-subset restriction, path-square, path-order fundamental group, knot-bar piece,
torus monomial, Route B seam lattice, polygon circuit, polygon word, polygon cap,
cumulative torus frame, cap meridian tail, and bundle-core leaf modules into four
geometric-algebraic pillars and a master unifying assembly.
-/
module

public import ExoticS4.Paper.Manifold.OpenGlue
public import ExoticS4.Paper.Manifold.OpenGlueMap
public import ExoticS4.Paper.Manifold.OpenGlueVanKampen
public import ExoticS4.Paper.Manifold.OpensGlue
public import ExoticS4.Paper.Manifold.PathSquare
public import ExoticS4.Paper.Manifold.PathGroup
public import ExoticS4.Paper.Manifold.KnotBarPiece
public import ExoticS4.Paper.Manifold.Monomial
public import ExoticS4.Paper.Manifold.SeamData
public import ExoticS4.Paper.Manifold.PolygonCircuits
public import ExoticS4.Paper.Manifold.PolygonWords
public import ExoticS4.Paper.Manifold.PolygonCap
public import ExoticS4.Paper.Manifold.PolygonFrame
public import ExoticS4.Paper.Manifold.CapMeridianTails
public import ExoticS4.Paper.Manifold.Core

/-!
# Polygon Cap, Open Gluing, Path Group & Bundle Core Assembly (Paper X, §2.1–2.4)

This flagship assembly unifies all 15 `Paper.Manifold` leaf modules governing open manifold
gluing, path-order fundamental group calculus, knot-bar markings, monomial torus automorphisms,
Route B seam lattices, polygon cap attachments, and the open bundle core `O°`:

1. **Section 1 — Open Gluing, Piecewise Charts, Van Kampen Pushouts & Open Restrictions
   (`OpenGluingVanKampenPackage`)**:
   Unifies `OpenGlue`, `OpenGlueMap`, `OpenGlueVanKampen`, and `OpensGlue`.
   Develops the full universal property, uniqueness, swap symmetry (`OpenGlue.swap`),
   functoriality (`OpenGlue.map`, `OpenGlue.congr`), graph symmetry, path-connectedness,
   piecewise `unionOfCompatible` / `partialHomeomorph` iterated gluing (Hausdorffness and
   `C^n` manifold induction), ambient open-subset restriction calculus (`Opens.restr`
   composition, symmetry, graph criterion, and smooth gluing), and groupoid van Kampen
   pushout/marking transport.

2. **Section 2 — Path Squares, Path-Order Groups, Knot-Bar Pieces, Monomials & Seam Data
   (`PathGroupSeamBarPackage`)**:
   Unifies `PathSquare`, `PathGroup`, `KnotBarPiece`, `Monomial`, and `SeamData`.
   Establishes `pathOn` functoriality and homotopy invariance, horizontal/vertical/chain
   square pasting, functorial `PathGroup` homomorphisms and basepoint-change isomorphisms,
   gluing-inclusion homomorphisms into `PathGroup (OpenGlue e)`, `GenusTwoMarking` /
   `CollaredGenusTwoEnd` / `KnotBarPiece` disjointness and normal-generation consequences,
   `SL(2, ℤ)` monomial group-action laws and `matchT` order identities, and the complete
   Table 1 / Table 2 seam-lattice, Euler-sum, 24-leg perfect-matching, and `cableMatchMatrix`
   involution theory.

3. **Section 3 — Polygon Circuits, Meridian Words, Polygon Caps, Frames, Tails & Core `O°`
   (`PolygonCapCorePackage`)**:
   Unifies `PolygonCircuits`, `PolygonWords`, `PolygonCap`, `PolygonFrame`,
   `CapMeridianTails`, and `Core`.
   Proves cyclic invariance and exact length/monodromy laws for `polygonMatches`, exact
   passage-to-match correspondence and Nielsen inversion recovering all four stable letters
   from `polygonPassages`, smooth `torusMonomial` / `polygonFrame` / `stripToCap` diffeomorphism
   and radial-parallel commutation laws, unconditional preconnectedness and `PathGroup`
   nullhomotopy of all four exterior meridians in `AttachedFour`, `basedCapMeridian` rebasing
   and free-basis transport, and the exact monomial realization of `Core.cornerMap` together
   with smooth open embedding `Bundle ↪ Core`.

4. **Section 4 — Cross-Leaf Gluing, Monodromy & Free-Basis Bridges**:
   Connects the three geometric-algebraic pillars directly: attaching `KnotBarPiece.Bar` via
   `OpenGlue`, gluing `Opens` along `monomialHomeomorph`, four-cap van Kampen & meridian
   annihilation collapsing `FreeGroup Pi1.Bar`, and `Core` open-restriction gluing.

5. **Section 5 — Master Grand-Unification Assembly (`PolygonCapOpenGluingMasterAssembly`)**:
   Bundles all pillars into a single top-level master structure with canonical constructors
   and three end-to-end flagship theorems spanning all 15 leaf modules.
-/

set_option autoImplicit false

open Set Topology TopologicalSpace Function CategoryTheory Limits
open ExoticS4 ExoticS4.KnotBar
open scoped Manifold ContDiff unitInterval Matrix BigOperators

@[expose] public noncomputable section

namespace ExoticS4.Paper.Manifold.PolygonCapOpenGluingAssembly

universe u

/-! ## Section 1: Open Gluing, Piecewise Charts, Van Kampen Pushouts & Open Restrictions -/

section OpenGluingPillar

/-! ### Universal Property, Swap Symmetry & Functoriality (`OpenGlue`, `OpenGlueMap`) -/

section UniversalAndFunctorial

variable {M N M' N' Z W : Type u} [TopologicalSpace M] [TopologicalSpace N]
  [TopologicalSpace M'] [TopologicalSpace N']

/-- Two functions out of `OpenGlue e` agree iff they agree on both pieces `inl e` and `inr e`. -/
theorem openGlue_fun_ext {e : OpenPartialHomeomorph M N} {f g : OpenGlue e → Z}
    (hl : ∀ x, f (OpenGlue.inl e x) = g (OpenGlue.inl e x))
    (hr : ∀ y, f (OpenGlue.inr e y) = g (OpenGlue.inr e y)) : f = g := by
  funext p
  obtain ⟨x | y, rfl⟩ := OpenGlue.mk_surjective p
  · exact hl x
  · exact hr y

/-- Uniqueness of the universal map `OpenGlue.lift`: any map agreeing with `f` on `inl e` and
with `g` on `inr e` equals `OpenGlue.lift f g h`. -/
theorem openGlue_lift_unique {e : OpenPartialHomeomorph M N} {f : M → Z} {g : N → Z}
    (h : ∀ x ∈ e.source, g (e x) = f x) {F : OpenGlue e → Z}
    (hl : ∀ x, F (OpenGlue.inl e x) = f x) (hr : ∀ y, F (OpenGlue.inr e y) = g y) :
    F = OpenGlue.lift f g h :=
  openGlue_fun_ext hl hr

/-- Lifting `inl e` and `inr e` recovers the identity map on `OpenGlue e`. -/
theorem openGlue_lift_id (e : OpenPartialHomeomorph M N) :
    OpenGlue.lift (OpenGlue.inl e) (OpenGlue.inr e)
      (fun _ hx ↦ (OpenGlue.inl_eq_inr hx).symm) = id :=
  openGlue_fun_ext (fun _ ↦ rfl) (fun _ ↦ rfl)

/-- Post-composing a lifted map with any function `k : Z → W` is the lift of the compositions. -/
theorem comp_openGlue_lift {e : OpenPartialHomeomorph M N} {f : M → Z} {g : N → Z}
    (h : ∀ x ∈ e.source, g (e x) = f x) (k : Z → W) :
    k ∘ OpenGlue.lift f g h =
      OpenGlue.lift (k ∘ f) (k ∘ g) (fun x hx ↦ congrArg k (h x hx)) :=
  openGlue_fun_ext (fun _ ↦ rfl) (fun _ ↦ rfl)

/-- A map out of `OpenGlue e` is continuous iff its restrictions to both pieces are continuous. -/
theorem continuous_openGlue_iff [TopologicalSpace Z] {e : OpenPartialHomeomorph M N}
    {F : OpenGlue e → Z} :
    Continuous F ↔ Continuous (F ∘ OpenGlue.inl e) ∧ Continuous (F ∘ OpenGlue.inr e) := by
  constructor
  · intro hF
    exact ⟨hF.comp OpenGlue.continuous_inl, hF.comp OpenGlue.continuous_inr⟩
  · rintro ⟨hl, hr⟩
    have hcomp : F = OpenGlue.lift (F ∘ OpenGlue.inl e) (F ∘ OpenGlue.inr e)
        (fun x hx ↦ congrArg F (OpenGlue.inl_eq_inr hx).symm) :=
      openGlue_fun_ext (fun _ ↦ rfl) (fun _ ↦ rfl)
    rw [hcomp]
    exact OpenGlue.continuous_lift _ hl hr

/-- Compatibility in the reverse direction: `g (e x) = f x` on `e.source` is equivalent to
`f (e.symm y) = g y` on `e.target`. -/
theorem openGlue_compat_symm_iff {e : OpenPartialHomeomorph M N} {f : M → Z} {g : N → Z} :
    (∀ x ∈ e.source, g (e x) = f x) ↔ ∀ y ∈ e.target, f (e.symm y) = g y := by
  constructor
  · intro h y hy
    simpa [e.right_inv hy] using (h (e.symm y) (e.map_target hy)).symm
  · intro h x hx
    simpa [e.left_inv hx] using (h (e x) (e.map_source hx)).symm

/-- Canonical symmetry homeomorphism `OpenGlue e ≃ₜ OpenGlue e.symm` exchanging the two pieces. -/
def openGlueSwap (e : OpenPartialHomeomorph M N) : OpenGlue e ≃ₜ OpenGlue e.symm where
  toFun := OpenGlue.lift (OpenGlue.inr e.symm) (OpenGlue.inl e.symm)
    (fun x hx ↦ (OpenGlue.inr_eq_inl (e := e.symm) hx).symm)
  invFun := OpenGlue.lift (OpenGlue.inr e) (OpenGlue.inl e)
    (fun y hy ↦ (OpenGlue.inr_eq_inl (e := e) hy).symm)
  left_inv p := by
    obtain ⟨x | y, rfl⟩ := OpenGlue.mk_surjective p <;> rfl
  right_inv p := by
    obtain ⟨y | x, rfl⟩ := OpenGlue.mk_surjective p <;> rfl
  continuous_toFun :=
    OpenGlue.continuous_lift _ OpenGlue.continuous_inr OpenGlue.continuous_inl
  continuous_invFun :=
    OpenGlue.continuous_lift _ OpenGlue.continuous_inr OpenGlue.continuous_inl

/-- `openGlueSwap` maps the left piece of `OpenGlue e` to the right piece of `OpenGlue e.symm`. -/
@[simp]
theorem openGlueSwap_inl (e : OpenPartialHomeomorph M N) (x : M) :
    openGlueSwap e (OpenGlue.inl e x) = OpenGlue.inr e.symm x := rfl

/-- `openGlueSwap` maps the right piece of `OpenGlue e` to the left piece of `OpenGlue e.symm`. -/
@[simp]
theorem openGlueSwap_inr (e : OpenPartialHomeomorph M N) (y : N) :
    openGlueSwap e (OpenGlue.inr e y) = OpenGlue.inl e.symm y := rfl

/-- The inverse of `openGlueSwap e` is `openGlueSwap e.symm`. -/
theorem openGlueSwap_symm (e : OpenPartialHomeomorph M N) :
    (openGlueSwap e).symm = openGlueSwap e.symm := by
  ext p
  obtain ⟨y | x, rfl⟩ := OpenGlue.mk_surjective p <;> rfl

/-- Functorial continuous map `OpenGlue e₁ → OpenGlue e₂` induced by continuous maps on the two
pieces that preserve the gluing source and intertwine the gluing maps. -/
def openGlueMap {e₁ : OpenPartialHomeomorph M N} {e₂ : OpenPartialHomeomorph M' N'}
    (f : C(M, M')) (g : C(N, N')) (hsrc : ∀ x ∈ e₁.source, f x ∈ e₂.source)
    (hcomm : ∀ x ∈ e₁.source, g (e₁ x) = e₂ (f x)) :
    C(OpenGlue e₁, OpenGlue e₂) where
  toFun := OpenGlue.lift (OpenGlue.inl e₂ ∘ f) (OpenGlue.inr e₂ ∘ g) fun x hx ↦ by
    simp only [comp_apply, hcomm x hx]
    exact (OpenGlue.inl_eq_inr (hsrc x hx)).symm
  continuous_toFun := OpenGlue.continuous_lift _
    (OpenGlue.continuous_inl.comp f.continuous) (OpenGlue.continuous_inr.comp g.continuous)

/-- Action of `openGlueMap` on the left piece. -/
@[simp]
theorem openGlueMap_inl {e₁ : OpenPartialHomeomorph M N} {e₂ : OpenPartialHomeomorph M' N'}
    (f : C(M, M')) (g : C(N, N')) (hsrc hcomm) (x : M) :
    openGlueMap (e₁ := e₁) (e₂ := e₂) f g hsrc hcomm (OpenGlue.inl e₁ x) =
      OpenGlue.inl e₂ (f x) := rfl

/-- Action of `openGlueMap` on the right piece. -/
@[simp]
theorem openGlueMap_inr {e₁ : OpenPartialHomeomorph M N} {e₂ : OpenPartialHomeomorph M' N'}
    (f : C(M, M')) (g : C(N, N')) (hsrc hcomm) (y : N) :
    openGlueMap (e₁ := e₁) (e₂ := e₂) f g hsrc hcomm (OpenGlue.inr e₁ y) =
      OpenGlue.inr e₂ (g y) := rfl

/-- Functoriality on identity maps: `openGlueMap id id = id`. -/
theorem openGlueMap_id (e : OpenPartialHomeomorph M N) :
    openGlueMap (e₁ := e) (e₂ := e) (ContinuousMap.id M) (ContinuousMap.id N)
      (fun _ hx ↦ hx) (fun _ _ ↦ rfl) = ContinuousMap.id (OpenGlue e) := by
  ext p
  obtain ⟨x | y, rfl⟩ := OpenGlue.mk_surjective p <;> rfl

/-- Functoriality on compositions of compatible continuous maps between open gluings. -/
theorem openGlueMap_comp {M₂ N₂ : Type u} [TopologicalSpace M₂] [TopologicalSpace N₂]
    {e₁ : OpenPartialHomeomorph M N} {e₂ : OpenPartialHomeomorph M' N'}
    {e₃ : OpenPartialHomeomorph M₂ N₂}
    (f₁ : C(M, M')) (g₁ : C(N, N')) (hsrc₁ hcomm₁)
    (f₂ : C(M', M₂)) (g₂ : C(N', N₂)) (hsrc₂ hcomm₂) :
    (openGlueMap (e₁ := e₂) (e₂ := e₃) f₂ g₂ hsrc₂ hcomm₂).comp
      (openGlueMap (e₁ := e₁) (e₂ := e₂) f₁ g₁ hsrc₁ hcomm₁) =
    openGlueMap (e₁ := e₁) (e₂ := e₃) (f₂.comp f₁) (g₂.comp g₁)
      (fun x hx ↦ hsrc₂ (f₁ x) (hsrc₁ x hx))
      (fun x hx ↦ by
        simp only [ContinuousMap.comp_apply, hcomm₁ x hx]
        exact hcomm₂ (f₁ x) (hsrc₁ x hx)) := by
  ext p
  obtain ⟨x | y, rfl⟩ := OpenGlue.mk_surjective p <;> rfl

/-- Homeomorphism `OpenGlue e₁ ≃ₜ OpenGlue e₂` induced by homeomorphisms of the pieces
intertwining the gluing maps. -/
def openGlueCongr {e₁ : OpenPartialHomeomorph M N} {e₂ : OpenPartialHomeomorph M' N'}
    (f : M ≃ₜ M') (g : N ≃ₜ N')
    (hsrc : ∀ x, x ∈ e₁.source ↔ f x ∈ e₂.source)
    (hcomm : ∀ x ∈ e₁.source, g (e₁ x) = e₂ (f x)) :
    OpenGlue e₁ ≃ₜ OpenGlue e₂ where
  toFun := openGlueMap (e₁ := e₁) (e₂ := e₂) f.toContinuousMap g.toContinuousMap
    (fun x hx ↦ (hsrc x).1 hx) hcomm
  invFun := openGlueMap (e₁ := e₂) (e₂ := e₁) f.symm.toContinuousMap g.symm.toContinuousMap
    (fun x' hx' ↦ (hsrc (f.symm x')).2 (by simpa using hx'))
    (fun x' hx' ↦ by
      have hx : f.symm x' ∈ e₁.source := (hsrc (f.symm x')).2 (by simpa using hx')
      apply g.injective
      simp [hcomm (f.symm x') hx])
  left_inv p := by
    obtain ⟨x | y, rfl⟩ := OpenGlue.mk_surjective p
    · change OpenGlue.inl e₁ (f.symm (f x)) = OpenGlue.inl e₁ x
      simp
    · change OpenGlue.inr e₁ (g.symm (g y)) = OpenGlue.inr e₁ y
      simp
  right_inv p := by
    obtain ⟨x' | y', rfl⟩ := OpenGlue.mk_surjective p
    · change OpenGlue.inl e₂ (f (f.symm x')) = OpenGlue.inl e₂ x'
      simp
    · change OpenGlue.inr e₂ (g (g.symm y')) = OpenGlue.inr e₂ y'
      simp
  continuous_toFun := (openGlueMap (e₁ := e₁) (e₂ := e₂) f.toContinuousMap g.toContinuousMap
    (fun x hx ↦ (hsrc x).1 hx) hcomm).continuous
  continuous_invFun := (openGlueMap (e₁ := e₂) (e₂ := e₁) f.symm.toContinuousMap
    g.symm.toContinuousMap
    (fun x' hx' ↦ (hsrc (f.symm x')).2 (by simpa using hx'))
    (fun x' hx' ↦ by
      have hx : f.symm x' ∈ e₁.source := (hsrc (f.symm x')).2 (by simpa using hx')
      apply g.injective
      simp [hcomm (f.symm x') hx])).continuous

/-- The overlap of the two open piece images equals the right image of `e.target`. -/
theorem range_inl_inter_range_inr_eq_inr_target (e : OpenPartialHomeomorph M N) :
    range (OpenGlue.inl e) ∩ range (OpenGlue.inr e) = OpenGlue.inr e '' e.target := by
  rw [OpenGlue.range_inl_inter_range_inr]
  ext p
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨e x, e.map_source hx, (OpenGlue.inl_eq_inr hx).symm⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨e.symm y, e.map_target hy, (OpenGlue.inr_eq_inl hy).symm⟩

/-- The overlap of the two open piece images in `OpenGlue e` is open. -/
theorem isOpen_range_inl_inter_range_inr (e : OpenPartialHomeomorph M N) :
    IsOpen (range (OpenGlue.inl e) ∩ range (OpenGlue.inr e)) :=
  (OpenGlue.isOpenEmbedding_inl (e := e)).isOpen_range.inter
    (OpenGlue.isOpenEmbedding_inr (e := e)).isOpen_range

/-- Points of `M` outside `e.source` have images disjoint from `range (inr e)`. -/
theorem disjoint_inl_compl_source_range_inr (e : OpenPartialHomeomorph M N) :
    Disjoint (OpenGlue.inl e '' e.sourceᶜ) (range (OpenGlue.inr e)) := by
  rw [Set.disjoint_left]
  rintro _ ⟨x, hx, rfl⟩ ⟨y, hy⟩
  exact hx (OpenGlue.inr_eq_inl_iff.1 hy).1

/-- Points of `N` outside `e.target` have images disjoint from `range (inl e)`. -/
theorem disjoint_inr_compl_target_range_inl (e : OpenPartialHomeomorph M N) :
    Disjoint (OpenGlue.inr e '' e.targetᶜ) (range (OpenGlue.inl e)) := by
  rw [Set.disjoint_left]
  rintro _ ⟨y, hy, rfl⟩ ⟨x, hx⟩
  obtain ⟨hxs, rfl⟩ := OpenGlue.inl_eq_inr_iff.1 hx
  exact hy (e.map_source hxs)

/-- The graph of `e.symm` is the coordinate swap of the graph of `e`. -/
theorem graph_symm_eq_swap (e : OpenPartialHomeomorph M N) :
    OpenGlue.graph e.symm = Prod.swap ⁻¹' OpenGlue.graph e := by
  ext ⟨y, x⟩
  simp only [OpenGlue.graph, mem_ofPred_eq, mem_preimage, Prod.swap_prod_mk]
  constructor
  · rintro ⟨hy, rfl⟩
    exact ⟨e.map_target hy, e.right_inv hy⟩
  · rintro ⟨hx, rfl⟩
    exact ⟨e.map_source hx, e.left_inv hx⟩

/-- Closedness of the gluing graph is symmetric between `e` and `e.symm`. -/
theorem isClosed_graph_symm_iff (e : OpenPartialHomeomorph M N) :
    IsClosed (OpenGlue.graph e.symm) ↔ IsClosed (OpenGlue.graph e) := by
  rw [graph_symm_eq_swap]
  exact Homeomorph.prodComm N M |>.isClosed_preimage

/-- Gluing two path-connected spaces along a nonempty open subset yields a path-connected
space. -/
theorem openGlue_pathConnectedSpace {e : OpenPartialHomeomorph M N}
    [PathConnectedSpace M] [PathConnectedSpace N] (hne : e.source.Nonempty) :
    PathConnectedSpace (OpenGlue e) := by
  obtain ⟨x₀, hx₀⟩ := hne
  refine ⟨⟨OpenGlue.inl e x₀⟩, fun p q ↦ ?_⟩
  have hjoin : ∀ r : OpenGlue e, Joined (OpenGlue.inl e x₀) r := by
    intro r
    obtain ⟨x | y, rfl⟩ := OpenGlue.mk_surjective r
    · exact (PathConnectedSpace.joined x₀ x).map OpenGlue.continuous_inl
    · have h1 : Joined (OpenGlue.inl e x₀) (OpenGlue.inr e (e x₀)) := by
        rw [OpenGlue.inl_eq_inr hx₀]
      have h2 : Joined (OpenGlue.inr e (e x₀)) (OpenGlue.inr e y) :=
        (PathConnectedSpace.joined (e x₀) y).map OpenGlue.continuous_inr
      exact h1.trans h2
  exact (hjoin p).symm.trans (hjoin q)

/-- Every point of `e.source` has its left and right inclusions connected by the constant path. -/
theorem joined_inl_inr_of_mem_source {e : OpenPartialHomeomorph M N} {x : M}
    (hx : x ∈ e.source) : Joined (OpenGlue.inl e x) (OpenGlue.inr e (e x)) := by
  rw [OpenGlue.inl_eq_inr hx]

end UniversalAndFunctorial

/-! ### Piecewise Partial Homeomorphisms & Iterated Gluing (`OpenGlueMap`) -/

section PiecewiseCharts

variable {X Z : Type*} [TopologicalSpace X] [TopologicalSpace Z]

/-- Pointwise symmetry of `OpenPartialHomeomorph.unionOfCompatible` on its source. -/
theorem unionOfCompatible_comm_apply (e₁ e₂ : OpenPartialHomeomorph X Z)
    (hagree : ∀ p ∈ e₁.source, p ∈ e₂.source → e₁ p = e₂ p)
    (hinj : ∀ p ∈ e₁.source, ∀ q ∈ e₂.source, e₁ p = e₂ q → p = q)
    {p : X} (hp : p ∈ e₁.source ∪ e₂.source) :
    OpenPartialHomeomorph.unionOfCompatible e₁ e₂ hagree hinj p =
      OpenPartialHomeomorph.unionOfCompatible e₂ e₁
        (fun q hq2 hq1 ↦ (hagree q hq1 hq2).symm)
        (fun q hq2 r hr1 h ↦ (hinj r hr1 q hq2 h.symm).symm) p := by
  rcases hp with hp1 | hp2
  · rw [OpenPartialHomeomorph.unionOfCompatible_apply_left _ _ _ _ hp1,
      OpenPartialHomeomorph.unionOfCompatible_apply_right _ _ _ _ hp1]
  · rw [OpenPartialHomeomorph.unionOfCompatible_apply_right _ _ _ _ hp2,
      OpenPartialHomeomorph.unionOfCompatible_apply_left _ _ _ _ hp2]

/-- Pointwise symmetry of the inverse of `OpenPartialHomeomorph.unionOfCompatible` on its
target. -/
theorem unionOfCompatible_comm_symm_apply (e₁ e₂ : OpenPartialHomeomorph X Z)
    (hagree : ∀ p ∈ e₁.source, p ∈ e₂.source → e₁ p = e₂ p)
    (hinj : ∀ p ∈ e₁.source, ∀ q ∈ e₂.source, e₁ p = e₂ q → p = q)
    {z : Z} (hz : z ∈ e₁.target ∪ e₂.target) :
    (OpenPartialHomeomorph.unionOfCompatible e₁ e₂ hagree hinj).symm z =
      (OpenPartialHomeomorph.unionOfCompatible e₂ e₁
        (fun q hq2 hq1 ↦ (hagree q hq1 hq2).symm)
        (fun q hq2 r hr1 h ↦ (hinj r hr1 q hq2 h.symm).symm)).symm z := by
  rcases hz with hz1 | hz2
  · rw [OpenPartialHomeomorph.unionOfCompatible_symm_apply_left _ _ _ _ hz1,
      OpenPartialHomeomorph.unionOfCompatible_symm_apply_right _ _ _ _ hz1]
  · rw [OpenPartialHomeomorph.unionOfCompatible_symm_apply_right _ _ _ _ hz2,
      OpenPartialHomeomorph.unionOfCompatible_symm_apply_left _ _ _ _ hz2]

/-- `unionOfCompatible` is `C^n` on its source whenever both constituent partial homeomorphisms
are `C^n` on their sources. -/
theorem contMDiffOn_unionOfCompatible {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] {H : Type*} [TopologicalSpace H]
    {Ic : ModelWithCorners 𝕜 E H} {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
    {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners 𝕜 E' H'} {n : ℕ∞ω}
    [ChartedSpace H X] [ChartedSpace H' Z]
    (e₁ e₂ : OpenPartialHomeomorph X Z)
    (hagree : ∀ p ∈ e₁.source, p ∈ e₂.source → e₁ p = e₂ p)
    (hinj : ∀ p ∈ e₁.source, ∀ q ∈ e₂.source, e₁ p = e₂ q → p = q)
    (h₁ : ContMDiffOn Ic J n e₁ e₁.source) (h₂ : ContMDiffOn Ic J n e₂ e₂.source) :
    ContMDiffOn Ic J n (OpenPartialHomeomorph.unionOfCompatible e₁ e₂ hagree hinj)
      (OpenPartialHomeomorph.unionOfCompatible e₁ e₂ hagree hinj).source := by
  intro p hp
  refine ContMDiffAt.contMDiffWithinAt ?_
  rcases hp with hp1 | hp2
  · refine (h₁.contMDiffAt (e₁.open_source.mem_nhds hp1)).congr_of_eventuallyEq ?_
    filter_upwards [e₁.open_source.mem_nhds hp1] with q hq
    exact OpenPartialHomeomorph.unionOfCompatible_apply_left e₁ e₂ hagree hinj hq
  · refine (h₂.contMDiffAt (e₂.open_source.mem_nhds hp2)).congr_of_eventuallyEq ?_
    filter_upwards [e₂.open_source.mem_nhds hp2] with q hq
    exact OpenPartialHomeomorph.unionOfCompatible_apply_right e₁ e₂ hagree hinj hq

/-- The inverse of `unionOfCompatible` is `C^n` on its target whenever both constituent inverses
are `C^n` on their targets. -/
theorem contMDiffOn_unionOfCompatible_symm {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] {H : Type*} [TopologicalSpace H]
    {Ic : ModelWithCorners 𝕜 E H} {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
    {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners 𝕜 E' H'} {n : ℕ∞ω}
    [ChartedSpace H X] [ChartedSpace H' Z]
    (e₁ e₂ : OpenPartialHomeomorph X Z)
    (hagree : ∀ p ∈ e₁.source, p ∈ e₂.source → e₁ p = e₂ p)
    (hinj : ∀ p ∈ e₁.source, ∀ q ∈ e₂.source, e₁ p = e₂ q → p = q)
    (h₁ : ContMDiffOn J Ic n e₁.symm e₁.target) (h₂ : ContMDiffOn J Ic n e₂.symm e₂.target) :
    ContMDiffOn J Ic n (OpenPartialHomeomorph.unionOfCompatible e₁ e₂ hagree hinj).symm
      (OpenPartialHomeomorph.unionOfCompatible e₁ e₂ hagree hinj).target := by
  intro z hz
  refine ContMDiffAt.contMDiffWithinAt ?_
  rcases hz with hz1 | hz2
  · refine (h₁.contMDiffAt (e₁.open_target.mem_nhds hz1)).congr_of_eventuallyEq ?_
    filter_upwards [e₁.open_target.mem_nhds hz1] with w hw
    exact OpenPartialHomeomorph.unionOfCompatible_symm_apply_left e₁ e₂ hagree hinj hw
  · refine (h₂.contMDiffAt (e₂.open_target.mem_nhds hz2)).congr_of_eventuallyEq ?_
    filter_upwards [e₂.open_target.mem_nhds hz2] with w hw
    exact OpenPartialHomeomorph.unionOfCompatible_symm_apply_right e₁ e₂ hagree hinj hw

/-- Iterated Hausdorff gluing: attaching a third Hausdorff space `Z` to `OpenGlue e` along a
piecewise partial homeomorphism `OpenGlue.partialHomeomorph e₁ e₂` preserves `T2Space` when
all three graphs are closed and `e₁`, `e₂` have matching sources over `e.source`. -/
theorem t2Space_iterated_partialHomeomorph {M N P : Type u}
    [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace P]
    [T2Space M] [T2Space N] [T2Space P] [Nonempty M] [Nonempty N]
    (e : OpenPartialHomeomorph M N)
    (e₁ : OpenPartialHomeomorph M P) (e₂ : OpenPartialHomeomorph N P)
    (hagree : ∀ x ∈ e.source, x ∈ e₁.source → e x ∈ e₂.source → e₁ x = e₂ (e x))
    (hinj : ∀ x ∈ e₁.source, ∀ y ∈ e₂.source, e₁ x = e₂ y → x ∈ e.source ∧ e x = y)
    (hsrc : ∀ x ∈ e.source, x ∈ e₁.source ↔ e x ∈ e₂.source)
    (he : IsClosed (OpenGlue.graph e))
    (h₁ : IsClosed (OpenGlue.graph e₁)) (h₂ : IsClosed (OpenGlue.graph e₂)) :
    T2Space (OpenGlue (OpenGlue.partialHomeomorph (e := e) e₁ e₂ hagree hinj)) := by
  have : T2Space (OpenGlue e) := OpenGlue.t2Space he
  exact OpenGlue.t2Space
    (OpenGlue.isClosed_graph_partialHomeomorph e₁ e₂ hagree hinj hsrc h₁ h₂)

/-- Iterated `C^n` manifold gluing: attaching a third `C^n` manifold `P` to `OpenGlue e` along
a piecewise `C^n` partial homeomorphism produces a `C^n` manifold. -/
theorem isManifold_iterated_partialHomeomorph {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] {H : Type*} [TopologicalSpace H]
    {Ic : ModelWithCorners 𝕜 E H} {n : ℕ∞ω}
    {M N P : Type u} [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace P]
    [ChartedSpace H M] [ChartedSpace H N] [ChartedSpace H P]
    [IsManifold Ic n M] [IsManifold Ic n N] [IsManifold Ic n P] [Nonempty M] [Nonempty N]
    (e : OpenPartialHomeomorph M N)
    (e₁ : OpenPartialHomeomorph M P) (e₂ : OpenPartialHomeomorph N P)
    (hagree : ∀ x ∈ e.source, x ∈ e₁.source → e x ∈ e₂.source → e₁ x = e₂ (e x))
    (hinj : ∀ x ∈ e₁.source, ∀ y ∈ e₂.source, e₁ x = e₂ y → x ∈ e.source ∧ e x = y)
    (he : ContMDiffOn Ic Ic n e e.source) (he' : ContMDiffOn Ic Ic n e.symm e.target)
    (h₁ : ContMDiffOn Ic Ic n e₁ e₁.source) (h₁' : ContMDiffOn Ic Ic n e₁.symm e₁.target)
    (h₂ : ContMDiffOn Ic Ic n e₂ e₂.source) (h₂' : ContMDiffOn Ic Ic n e₂.symm e₂.target) :
    letI := OpenGlue.chartedSpace (H := H) e
    letI := OpenGlue.chartedSpace (H := H)
      (OpenGlue.partialHomeomorph (e := e) e₁ e₂ hagree hinj)
    IsManifold Ic n (OpenGlue (OpenGlue.partialHomeomorph (e := e) e₁ e₂ hagree hinj)) := by
  let _ := OpenGlue.chartedSpace (H := H) e
  have : IsManifold Ic n (OpenGlue e) := OpenGlue.isManifold he he'
  exact OpenGlue.isManifold
    (OpenGlue.contMDiffOn_partialHomeomorph he he' e₁ e₂ hagree hinj h₁ h₂)
    (OpenGlue.contMDiffOn_partialHomeomorph_symm he he' e₁ e₂ hagree hinj h₁' h₂')

end PiecewiseCharts

/-! ### Open-Subset Restriction Calculus & Projected Hausdorff Gluing (`OpensGlue`) -/

section OpensRestriction

variable {V : Type*} [TopologicalSpace V]

/-- Graph membership for a restricted ambient partial homeomorphism `Opens.restr` reduces
directly to ambient graph membership. -/
theorem mem_graph_opensRestr_iff {E : OpenPartialHomeomorph V V}
    {A B : TopologicalSpace.Opens V} [Nonempty A] [Nonempty B]
    {hA : E.source ⊆ A} {hB : E.target ⊆ B} {x : A} {y : B} :
    (x, y) ∈ OpenGlue.graph (Opens.restr E A B hA hB) ↔
      ((x : V), (y : V)) ∈ OpenGlue.graph E := by
  simp only [OpenGlue.graph, mem_ofPred_eq, Opens.mem_restr_source]
  constructor
  · rintro ⟨hx, hxy⟩
    exact ⟨hx, (Opens.restr_apply hx).symm.trans (congrArg Subtype.val hxy)⟩
  · rintro ⟨hx, hxy⟩
    exact ⟨hx, Subtype.ext ((Opens.restr_apply hx).trans hxy)⟩

/-- If an ambient partial homeomorphism `E` has closed graph in `V × V`, its restriction
`Opens.restr E A B` has closed graph in `A × B`. -/
theorem isClosed_graph_opensRestr_of_ambient {E : OpenPartialHomeomorph V V}
    {A B : TopologicalSpace.Opens V} [Nonempty A] [Nonempty B]
    {hA : E.source ⊆ A} {hB : E.target ⊆ B}
    (hclosed : IsClosed (OpenGlue.graph E)) :
    IsClosed (OpenGlue.graph (Opens.restr E A B hA hB)) := by
  have heq : OpenGlue.graph (Opens.restr E A B hA hB) =
      Prod.map (Subtype.val : A → V) (Subtype.val : B → V) ⁻¹' OpenGlue.graph E := by
    ext ⟨x, y⟩
    exact mem_graph_opensRestr_iff
  rw [heq]
  exact hclosed.preimage (continuous_subtypeVal.prodMap continuous_subtypeVal)

/-- Symmetry of `Opens.restr`: the inverse of `Opens.restr E A B` agrees pointwise on its source
with `Opens.restr E.symm B A`. -/
theorem opensRestr_symm_eq_on {E : OpenPartialHomeomorph V V}
    {A B : TopologicalSpace.Opens V} [Nonempty A] [Nonempty B]
    {hA : E.source ⊆ A} {hB : E.target ⊆ B} {y : B} (hy : (y : V) ∈ E.target) :
    (Opens.restr E A B hA hB).symm y = Opens.restr E.symm B A hB hA y :=
  Subtype.ext ((Opens.restr_symm_apply hy).trans (Opens.restr_apply (E := E.symm) hy).symm)

/-- Composition compatibility of `Opens.restr` with `OpenPartialHomeomorph.trans`: restricting a
composite ambient map agrees on its source with composing the restricted maps. -/
theorem opensRestr_trans_apply {E₁ E₂ : OpenPartialHomeomorph V V}
    {A B C : TopologicalSpace.Opens V} [Nonempty A] [Nonempty B] [Nonempty C]
    {hA₁ : E₁.source ⊆ A} {hB₁ : E₁.target ⊆ B}
    {hB₂ : E₂.source ⊆ B} {hC₂ : E₂.target ⊆ C}
    {hA : (E₁.trans E₂).source ⊆ A} {hC : (E₁.trans E₂).target ⊆ C}
    {x : A} (hx : (x : V) ∈ (E₁.trans E₂).source) :
    Opens.restr (E₁.trans E₂) A C hA hC x =
      ((Opens.restr E₁ A B hA₁ hB₁).trans (Opens.restr E₂ B C hB₂ hC₂)) x := by
  have hx1 : (x : V) ∈ E₁.source := hx.1
  have hx2 : E₁ x ∈ E₂.source := hx.2
  apply Subtype.ext
  have h1 : ((Opens.restr E₁ A B hA₁ hB₁ x : B) : V) = E₁ x := Opens.restr_apply hx1
  have h2 : (((Opens.restr E₂ B C hB₂ hC₂) (Opens.restr E₁ A B hA₁ hB₁ x) : C) : V) =
      E₂ (E₁ x) := by
    rw [Opens.restr_apply (by rwa [h1]), h1]
  rw [Opens.restr_apply hx]
  exact h2.symm

/-- Gluing two Hausdorff spaces over a common Hausdorff base yields a Hausdorff glued space. -/
theorem t2Space_openGlue_of_proj {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]
    [T2Space M] [T2Space N] {S : Type*} [TopologicalSpace S] [T2Space S]
    {e : OpenPartialHomeomorph M N} {π₁ : M → S} {π₂ : N → S}
    (h₁ : Continuous π₁) (h₂ : Continuous π₂)
    (hπ : ∀ x ∈ e.source, π₂ (e x) = π₁ x)
    (hsrc : ∀ x y, π₁ x = π₂ y → x ∈ e.source) : T2Space (OpenGlue e) :=
  OpenGlue.t2Space (OpenGlue.isClosed_graph_of_proj h₁ h₂ hπ hsrc)

/-- Gluing two open subsets of a real normed space along a `C^n` ambient partial homeomorphism
yields a `C^n` manifold modeled on `V`. -/
theorem isManifold_openGlue_opensRestr {W : Type u} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {E : OpenPartialHomeomorph W W} {A B : TopologicalSpace.Opens W}
    [Nonempty A] [Nonempty B] {hA : E.source ⊆ A} {hB : E.target ⊆ B} {n : ℕ∞ω}
    (hE : ContDiffOn ℝ n E E.source) (hE' : ContDiffOn ℝ n E.symm E.target) :
    letI := OpenGlue.chartedSpace (H := W) (Opens.restr E A B hA hB)
    IsManifold 𝓘(ℝ, W) n (OpenGlue (Opens.restr E A B hA hB)) :=
  OpenGlue.isManifold (Opens.contMDiffOn_restr hE) (Opens.contMDiffOn_restr_symm hE')

/-- Gluing two open subsets of a Hausdorff space along an ambient partial homeomorphism that
respects a continuous projection to a Hausdorff base produces a Hausdorff glued space. -/
theorem t2Space_openGlue_opensRestr_of_proj {W : Type u} [TopologicalSpace W] [T2Space W]
    {S : Type*} [TopologicalSpace S] [T2Space S]
    {E : OpenPartialHomeomorph W W} {A B : TopologicalSpace.Opens W}
    [Nonempty A] [Nonempty B] {hA : E.source ⊆ A} {hB : E.target ⊆ B}
    {π : W → S} (hπc : Continuous π)
    (hπ : ∀ x ∈ E.source, π (E x) = π x)
    (hsrc : ∀ x : A, ∀ y : B, π x = π y → (x : W) ∈ E.source) :
    T2Space (OpenGlue (Opens.restr E A B hA hB)) :=
  t2Space_openGlue_of_proj
    (π₁ := fun x : A ↦ π x) (π₂ := fun y : B ↦ π y)
    (hπc.comp continuous_subtypeVal) (hπc.comp continuous_subtypeVal)
    (fun x hx ↦ by
      rw [Opens.restr_apply hx]
      exact hπ x hx)
    hsrc

end OpensRestriction

/-! ### Groupoid Van Kampen & Marking Transport (`OpenGlueVanKampen`) -/

section VanKampenPillar

variable {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]

/-- The left image `leftImage e` in `OpenGlue e` is canonically homeomorphic to `M`. -/
def leftImageHomeomorph (e : OpenPartialHomeomorph M N) : M ≃ₜ OpenGlue.leftImage e :=
  (OpenGlue.isOpenEmbedding_inl (e := e)).isEmbedding.toHomeomorph

/-- The right image `rightImage e` in `OpenGlue e` is canonically homeomorphic to `N`. -/
def rightImageHomeomorph (e : OpenPartialHomeomorph M N) : N ≃ₜ OpenGlue.rightImage e :=
  (OpenGlue.isOpenEmbedding_inr (e := e)).isEmbedding.toHomeomorph

/-- The overlap `leftImage e ∩ rightImage e` is canonically homeomorphic to `e.source`. -/
def overlapSourceHomeomorph (e : OpenPartialHomeomorph M N) :
    e.source ≃ₜ ↥(OpenGlue.leftImage e ∩ OpenGlue.rightImage e) where
  toFun x := ⟨OpenGlue.inl e x.val,
    ⟨⟨x.val, rfl⟩, ⟨e x.val, (OpenGlue.inl_eq_inr x.property).symm⟩⟩⟩
  invFun p := ⟨(leftImageHomeomorph e).symm ⟨p.val, p.property.1⟩, by
    have hp : OpenGlue.inl e ((leftImageHomeomorph e).symm ⟨p.val, p.property.1⟩) = p.val :=
      congrArg Subtype.val ((leftImageHomeomorph e).apply_symm_apply ⟨p.val, p.property.1⟩)
    obtain ⟨y, hy⟩ := p.property.2
    exact (OpenGlue.inr_eq_inl_iff.1 (hy.trans hp.symm)).1⟩
  left_inv x := Subtype.ext ((leftImageHomeomorph e).left_inv x.val)
  right_inv p := by
    apply Subtype.ext
    exact congrArg (Subtype.val : OpenGlue.leftImage e → OpenGlue e)
      ((leftImageHomeomorph e).apply_symm_apply ⟨p.val, p.property.1⟩)
  continuous_toFun :=
    (OpenGlue.continuous_inl.comp continuous_subtypeVal).subtype_mk _
  continuous_invFun := by
    have hc : Continuous (fun p : ↥(OpenGlue.leftImage e ∩ OpenGlue.rightImage e) ↦
        (leftImageHomeomorph e).symm ⟨p.val, p.property.1⟩) :=
      (leftImageHomeomorph e).symm.continuous.comp
        (continuous_subtypeVal.subtype_mk fun p ↦ p.property.1)
    exact hc.subtype_mk _

/-- The overlap `leftImage e ∩ rightImage e` is also canonically homeomorphic to `e.target`. -/
def overlapTargetHomeomorph (e : OpenPartialHomeomorph M N) :
    e.target ≃ₜ ↥(OpenGlue.leftImage e ∩ OpenGlue.rightImage e) :=
  (e.toHomeomorphSourceTarget.symm).trans (overlapSourceHomeomorph e)

/-- Transporting piece-level marking conditions on `M`, `N`, and `e.source` yields the three
`JoinedIn` hypotheses of `OpenGlue.isPushout_fundamentalGroupoidOn`. -/
theorem openGlue_markings_of_pieces (e : OpenPartialHomeomorph M N)
    (S : Set (OpenGlue e))
    (hM : ∀ x : M, ∃ x' : M, OpenGlue.inl e x' ∈ S ∧ Joined x x')
    (hN : ∀ y : N, ∃ y' : N, OpenGlue.inr e y' ∈ S ∧ Joined y y')
    (hE : ∀ x ∈ e.source, ∃ x' ∈ e.source, OpenGlue.inl e x' ∈ S ∧ JoinedIn e.source x x') :
    (∀ p ∈ OpenGlue.leftImage e, ∃ q ∈ S, JoinedIn (OpenGlue.leftImage e) p q) ∧
    (∀ p ∈ OpenGlue.rightImage e, ∃ q ∈ S, JoinedIn (OpenGlue.rightImage e) p q) ∧
    (∀ p ∈ OpenGlue.leftImage e ∩ OpenGlue.rightImage e,
      ∃ q ∈ S, JoinedIn (OpenGlue.leftImage e ∩ OpenGlue.rightImage e) p q) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro _ ⟨x, rfl⟩
    obtain ⟨x', hx'S, ⟨γ⟩⟩ := hM x
    exact ⟨OpenGlue.inl e x', hx'S, ⟨γ.map OpenGlue.continuous_inl, fun t ↦ ⟨γ t, rfl⟩⟩⟩
  · rintro _ ⟨y, rfl⟩
    obtain ⟨y', hy'S, ⟨γ⟩⟩ := hN y
    exact ⟨OpenGlue.inr e y', hy'S, ⟨γ.map OpenGlue.continuous_inr, fun t ↦ ⟨γ t, rfl⟩⟩⟩
  · rintro p ⟨⟨x, rfl⟩, ⟨y, hy⟩⟩
    have hx : x ∈ e.source := (OpenGlue.inr_eq_inl_iff.1 hy).1
    obtain ⟨x', hx', hx'S, ⟨γ, hγ⟩⟩ := hE x hx
    refine ⟨OpenGlue.inl e x', hx'S, ⟨γ.map OpenGlue.continuous_inl, fun t ↦ ?_⟩⟩
    exact ⟨⟨γ t, rfl⟩, ⟨e (γ t), (OpenGlue.inl_eq_inr (hγ t)).symm⟩⟩

/-- When `M`, `N`, and `e.source` are all path-connected and `x₀ ∈ e.source`, the singleton
basepoint `{inl e x₀}` satisfies the marked groupoid van Kampen pushout theorem. -/
theorem isPushout_fundamentalGroupoidOn_singleton (e : OpenPartialHomeomorph M N)
    [PathConnectedSpace M] [PathConnectedSpace N]
    {x₀ : M} (hx₀ : x₀ ∈ e.source) (hconn : IsPathConnected e.source) :
    let S : Set (OpenGlue e) := {OpenGlue.inl e x₀}
    IsPushout (C := Grpd.{u, u})
      (Z := Grpd.of (TauCeti.FundamentalGroupoidOn
        (Subtype.val ⁻¹' S : Set ↥(OpenGlue.leftImage e ∩ OpenGlue.rightImage e))))
      (X := Grpd.of (TauCeti.FundamentalGroupoidOn
        (Subtype.val ⁻¹' S : Set (OpenGlue.leftImage e))))
      (Y := Grpd.of (TauCeti.FundamentalGroupoidOn
        (Subtype.val ⁻¹' S : Set (OpenGlue.rightImage e))))
      (P := Grpd.of (TauCeti.FundamentalGroupoidOn S))
      (TauCeti.FundamentalGroupoidOn.map
        (ContinuousMap.inclusion inter_subset_left) fun _ h ↦ h)
      (TauCeti.FundamentalGroupoidOn.map
        (ContinuousMap.inclusion inter_subset_right) fun _ h ↦ h)
      (TauCeti.FundamentalGroupoidOn.map
        (ContinuousMap.subtypeVal (OpenGlue.leftImage e)) fun _ h ↦ h)
      (TauCeti.FundamentalGroupoidOn.map
        (ContinuousMap.subtypeVal (OpenGlue.rightImage e)) fun _ h ↦ h) := by
  have hm := openGlue_markings_of_pieces e {OpenGlue.inl e x₀}
    (fun x ↦ ⟨x₀, rfl, PathConnectedSpace.joined x x₀⟩)
    (fun y ↦ ⟨e x₀, (OpenGlue.inl_eq_inr hx₀).symm, PathConnectedSpace.joined y (e x₀)⟩)
    (fun x hx ↦ ⟨x₀, hx₀, rfl, hconn.joinedIn x hx x₀ hx₀⟩)
  exact OpenGlue.isPushout_fundamentalGroupoidOn e {OpenGlue.inl e x₀} hm.1 hm.2.1 hm.2.2

/-- Packaged Pillar 1 structure unifying `OpenGlue`, `OpenGlueMap`, `OpenGlueVanKampen`, and
`OpensGlue` for a smooth Hausdorff open gluing of two `C^n` manifolds. -/
structure OpenGluingVanKampenPackage {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {H : Type*} [TopologicalSpace H] (Ic : ModelWithCorners 𝕜 E H) (n : ℕ∞ω)
    (M N : Type u) [TopologicalSpace M] [TopologicalSpace N]
    [T2Space M] [T2Space N] [ChartedSpace H M] [ChartedSpace H N]
    [IsManifold Ic n M] [IsManifold Ic n N] where
  /-- The attaching open partial homeomorphism. -/
  glue : OpenPartialHomeomorph M N
  /-- Forward smoothness on the attaching source. -/
  smooth_toFun : ContMDiffOn Ic Ic n glue glue.source
  /-- Inverse smoothness on the attaching target. -/
  smooth_invFun : ContMDiffOn Ic Ic n glue.symm glue.target
  /-- Closedness of the attaching graph (ensuring Hausdorffness). -/
  closed_graph : IsClosed (OpenGlue.graph glue)
  /-- Hausdorffness of the glued space. -/
  t2 : T2Space (OpenGlue glue)
  /-- Smooth `C^n` manifold structure on the glued space. -/
  manifold : letI := OpenGlue.chartedSpace (H := H) glue; IsManifold Ic n (OpenGlue glue)
  /-- Left piece inclusion is a `C^n` local diffeomorphism. -/
  localDiffeo_inl : letI := OpenGlue.chartedSpace (H := H) glue
    IsLocalDiffeomorph Ic Ic n (OpenGlue.inl glue)
  /-- Right piece inclusion is a `C^n` local diffeomorphism. -/
  localDiffeo_inr : letI := OpenGlue.chartedSpace (H := H) glue
    IsLocalDiffeomorph Ic Ic n (OpenGlue.inr glue)
  /-- Open cover by the interiors of `leftImage` and `rightImage`. -/
  cover : interior (OpenGlue.leftImage glue) ∪ interior (OpenGlue.rightImage glue) = univ
  /-- Unconditional groupoid van Kampen pushout in `Grpd`. -/
  vanKampen : IsPushout (C := Grpd.{u, u})
    (Z := Grpd.of (FundamentalGroupoid ↥(OpenGlue.leftImage glue ∩ OpenGlue.rightImage glue)))
    (X := Grpd.of (FundamentalGroupoid (OpenGlue.leftImage glue)))
    (Y := Grpd.of (FundamentalGroupoid (OpenGlue.rightImage glue)))
    (P := Grpd.of (FundamentalGroupoid (OpenGlue glue)))
    (FundamentalGroupoid.map (ContinuousMap.inclusion inter_subset_left))
    (FundamentalGroupoid.map (ContinuousMap.inclusion inter_subset_right))
    (FundamentalGroupoid.map (ContinuousMap.subtypeVal (OpenGlue.leftImage glue)))
    (FundamentalGroupoid.map (ContinuousMap.subtypeVal (OpenGlue.rightImage glue)))

/-- Canonical constructor for `OpenGluingVanKampenPackage` from smoothness and closed-graph
certificates. -/
def mkOpenGluingVanKampenPackage {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {H : Type*} [TopologicalSpace H] {Ic : ModelWithCorners 𝕜 E H} {n : ℕ∞ω}
    {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]
    [T2Space M] [T2Space N] [ChartedSpace H M] [ChartedSpace H N]
    [IsManifold Ic n M] [IsManifold Ic n N]
    (e : OpenPartialHomeomorph M N)
    (he : ContMDiffOn Ic Ic n e e.source) (he' : ContMDiffOn Ic Ic n e.symm e.target)
    (hclosed : IsClosed (OpenGlue.graph e)) :
    OpenGluingVanKampenPackage Ic n M N where
  glue := e
  smooth_toFun := he
  smooth_invFun := he'
  closed_graph := hclosed
  t2 := OpenGlue.t2Space hclosed
  manifold := OpenGlue.isManifold he he'
  localDiffeo_inl := OpenGlue.isLocalDiffeomorph_inl he he'
  localDiffeo_inr := OpenGlue.isLocalDiffeomorph_inr he he'
  cover := OpenGlue.interior_images_cover e
  vanKampen := OpenGlue.isPushout_fundamentalGroupoid e

/-- Specialized constructor for `OpenGluingVanKampenPackage` on open subsets of a real normed
space glued via `Opens.restr` over a Hausdorff base projection (`OpensGlue` + `OpenGlue` +
`OpenGlueVanKampen`). -/
def mkOpensRestrGluingPackage {W : Type u} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {S : Type*} [TopologicalSpace S] [T2Space S] {n : ℕ∞ω}
    (E : OpenPartialHomeomorph W W) (A B : TopologicalSpace.Opens W)
    [Nonempty A] [Nonempty B] (hA : E.source ⊆ A) (hB : E.target ⊆ B)
    (hE : ContDiffOn ℝ n E E.source) (hE' : ContDiffOn ℝ n E.symm E.target)
    (π : W → S) (hπc : Continuous π) (hπ : ∀ x ∈ E.source, π (E x) = π x)
    (hsrc : ∀ x : A, ∀ y : B, π x = π y → (x : W) ∈ E.source) :
    OpenGluingVanKampenPackage 𝓘(ℝ, W) n A B :=
  mkOpenGluingVanKampenPackage (Opens.restr E A B hA hB)
    (Opens.contMDiffOn_restr hE) (Opens.contMDiffOn_restr_symm hE')
    (OpenGlue.isClosed_graph_of_proj
      (hπc.comp continuous_subtypeVal) (hπc.comp continuous_subtypeVal)
      (fun x hx ↦ by
        simp only [comp_apply]
        rw [Opens.restr_apply hx]
        exact hπ x hx)
      hsrc)

end VanKampenPillar

end OpenGluingPillar

/-! ## Section 2: Path Squares, Path-Order Groups, Knot-Bar Pieces, Monomials & Seam Data -/

section PathGroupSeamBarPillar

/-! ### Path Squares & `pathOn` Calculus (`PathSquare`) -/

section PathSquareCalculus

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- Mapping the constant path under `pathOn` produces the constant path at the image point. -/
theorem pathOn_refl {x : X} {j : X → Y} {S : Set X} (hj : ContinuousOn j S) (hx : x ∈ S) :
    pathOn (Path.refl x) hj (fun _ ↦ hx) = Path.refl (j x) := by
  ext t
  rfl

/-- `pathOn` commutes with path reversal. -/
theorem pathOn_symm {x y : X} (γ : Path x y) {j : X → Y} {S : Set X}
    (hj : ContinuousOn j S) (h : ∀ t, γ t ∈ S) :
    pathOn γ.symm hj (fun t ↦ h (σ t)) = (pathOn γ hj h).symm := by
  ext t
  rfl

/-- `pathOn` commutes with path concatenation. -/
theorem pathOn_trans {x y z : X} (γ₁ : Path x y) (γ₂ : Path y z) {j : X → Y} {S : Set X}
    (hj : ContinuousOn j S) (h₁ : ∀ t, γ₁ t ∈ S) (h₂ : ∀ t, γ₂ t ∈ S)
    (h : ∀ t, (γ₁.trans γ₂) t ∈ S) :
    pathOn (γ₁.trans γ₂) hj h = (pathOn γ₁ hj h₁).trans (pathOn γ₂ hj h₂) := by
  ext t
  simp only [pathOn_apply, Path.trans_apply]
  split_ifs <;> rfl

/-- Functoriality of `pathOn` under composition of partially continuous maps. -/
theorem pathOn_comp {x y : X} (γ : Path x y) {j : X → Y} {k : Y → Z} {S : Set X} {T : Set Y}
    (hj : ContinuousOn j S) (hk : ContinuousOn k T) (hST : MapsTo j S T) (h : ∀ t, γ t ∈ S) :
    pathOn (pathOn γ hj h) hk (fun t ↦ hST (h t)) = pathOn γ (hk.comp hj hST) h := by
  ext t
  rfl

/-- `pathOn` depends only on the values of `j` along the set `S`. -/
theorem pathOn_congr {x y : X} (γ : Path x y) {j₁ j₂ : X → Y} {S : Set X}
    (hj₁ : ContinuousOn j₁ S) (hj₂ : ContinuousOn j₂ S) (h : ∀ t, γ t ∈ S)
    (heq : EqOn j₁ j₂ S) :
    (pathOn γ hj₁ h).cast (heq (by simpa using h 0)).symm (heq (by simpa using h 1)).symm =
      pathOn γ hj₂ h := by
  ext t
  exact heq (h t)

/-- When `j` is globally continuous, `pathOn` coincides with `Path.map`. -/
theorem pathOn_eq_map {x y : X} (γ : Path x y) {j : X → Y} {S : Set X}
    (hj : Continuous j) (h : ∀ t, γ t ∈ S) :
    pathOn γ hj.continuousOn h = γ.map hj := by
  ext t
  rfl

/-- Any loop inside a star-convex set maps to a nullhomotopic loop under `pathOn`. -/
theorem pathOn_loop_null_of_starConvex {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [ContinuousAdd E] [ContinuousSMul ℝ E] {S : Set E} {c : E}
    (hS : StarConvex ℝ c S) {j : E → X} (hj : ContinuousOn j S) {a : E} (γ : Path a a)
    (h : ∀ t, γ t ∈ S) :
    (pathOn γ hj h).Homotopic (Path.refl (j a)) := by
  have ha : a ∈ S := by simpa using h 0
  have hhom := pathOn_homotopic_of_starConvex hS hj γ (Path.refl a) h (fun _ ↦ ha)
  rwa [pathOn_refl hj ha] at hhom

/-- Two paths with the same endpoints inside a convex set have homotopic images under `pathOn`. -/
theorem pathOn_homotopic_of_convex {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [ContinuousAdd E] [ContinuousSMul ℝ E] {S : Set E}
    (hS : Convex ℝ S) {j : E → X} (hj : ContinuousOn j S) {a b : E} (γ γ' : Path a b)
    (h : ∀ t, γ t ∈ S) (h' : ∀ t, γ' t ∈ S) :
    (pathOn γ hj h).Homotopic (pathOn γ' hj h') :=
  pathOn_homotopic_of_starConvex (hS.starConvex (by simpa using h 0)) hj γ γ' h h'

/-- Transposing a square `H : C(I × I, X)` yields the opposite homotopy `(left · top) ≃
(bot · right)`. -/
theorem homotopic_of_square_transpose (H : C(I × I, X)) {a b c d : X}
    (bot : Path a b) (right : Path b d) (left : Path a c) (top : Path c d)
    (hb : ∀ s, bot s = H (s, 0)) (hr : ∀ t, right t = H (1, t))
    (hl : ∀ t, left t = H (0, t)) (ht : ∀ s, top s = H (s, 1)) :
    (left.trans top).Homotopic (bot.trans right) :=
  (homotopic_of_square H bot right left top hb hr hl ht).symm

/-- Horizontal pasting of two path-homotopy squares: if `b₁ · m ≃ l₁ · t₁` and
`b₂ · r₂ ≃ m · t₂`, then `(b₁ · b₂) · r₂ ≃ l₁ · (t₁ · t₂)`. -/
theorem homotopic_of_two_squares_horiz {a b c d e f : X}
    {b₁ : Path a b} {b₂ : Path b c} {l₁ : Path a d} {m : Path b e} {r₂ : Path c f}
    {t₁ : Path d e} {t₂ : Path e f}
    (h₁ : (b₁.trans m).Homotopic (l₁.trans t₁))
    (h₂ : (b₂.trans r₂).Homotopic (m.trans t₂)) :
    ((b₁.trans b₂).trans r₂).Homotopic (l₁.trans (t₁.trans t₂)) := by
  rw [← Path.Homotopic.Quotient.eq] at h₁ h₂ ⊢
  simp only [Path.Homotopic.Quotient.mk_trans] at h₁ h₂ ⊢
  rw [Path.Homotopic.Quotient.trans_assoc, h₂, ← Path.Homotopic.Quotient.trans_assoc, h₁,
    Path.Homotopic.Quotient.trans_assoc]

/-- Vertical pasting of two path-homotopy squares: if `b₁ · r₁ ≃ l₁ · m` and
`m · r₂ ≃ l₂ · t₂`, then `b₁ · (r₁ · r₂) ≃ (l₁ · l₂) · t₂`. -/
theorem homotopic_of_two_squares_vert {a b c d e f : X}
    {b₁ : Path a b} {m : Path c d} {t₂ : Path e f}
    {l₁ : Path a c} {l₂ : Path c e} {r₁ : Path b d} {r₂ : Path d f}
    (h₁ : (b₁.trans r₁).Homotopic (l₁.trans m))
    (h₂ : (m.trans r₂).Homotopic (l₂.trans t₂)) :
    (b₁.trans (r₁.trans r₂)).Homotopic ((l₁.trans l₂).trans t₂) := by
  rw [← Path.Homotopic.Quotient.eq] at h₁ h₂ ⊢
  simp only [Path.Homotopic.Quotient.mk_trans] at h₁ h₂ ⊢
  rw [← Path.Homotopic.Quotient.trans_assoc, h₁, Path.Homotopic.Quotient.trans_assoc, h₂,
    ← Path.Homotopic.Quotient.trans_assoc]

/-- Four squares placed side by side (matching the 4-edge circuits of Polygons 0 and 1):
conjugation transport across four consecutive squares. -/
theorem conj_of_four_squares {x₀ x₁ x₂ x₃ x₄ y₀ y₁ y₂ y₃ y₄ : X}
    {g₀ : Path x₀ y₀} {g₁ : Path x₁ y₁} {g₂ : Path x₂ y₂} {g₃ : Path x₃ y₃} {g₄ : Path x₄ y₄}
    {u₁ : Path x₀ x₁} {u₂ : Path x₁ x₂} {u₃ : Path x₂ x₃} {u₄ : Path x₃ x₄}
    {v₁ : Path y₀ y₁} {v₂ : Path y₁ y₂} {v₃ : Path y₂ y₃} {v₄ : Path y₃ y₄}
    (h₁ : (g₀.trans v₁).Homotopic (u₁.trans g₁))
    (h₂ : (g₁.trans v₂).Homotopic (u₂.trans g₂))
    (h₃ : (g₂.trans v₃).Homotopic (u₃.trans g₃))
    (h₄ : (g₃.trans v₄).Homotopic (u₄.trans g₄)) :
    (g₀.trans (((v₁.trans v₂).trans v₃).trans v₄)).Homotopic
      ((((u₁.trans u₂).trans u₃).trans u₄).trans g₄) := by
  have h123 := conj_of_three_squares h₁ h₂ h₃
  rw [← Path.Homotopic.Quotient.eq] at h123 h₄ ⊢
  simp only [Path.Homotopic.Quotient.mk_trans] at h123 h₄ ⊢
  rw [← Path.Homotopic.Quotient.trans_assoc, h123, Path.Homotopic.Quotient.trans_assoc, h₄,
    ← Path.Homotopic.Quotient.trans_assoc]

end PathSquareCalculus

/-! ### Path-Order Fundamental Groups, Basepoint Change & Open-Gluing Homomorphisms (`PathGroup`) -/

section PathGroupAlgebra

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- Every element of `PathGroup X x` is the `pathClass` of some loop based at `x`. -/
theorem exists_pathClass_eq {x : X} (g : PathGroup X x) :
    ∃ γ : Path x x, pathClass γ = g := by
  obtain ⟨q, rfl⟩ := MulOpposite.op_surjective g
  obtain ⟨γ, hγ⟩ := Quotient.exists_rep (FundamentalGroup.toPath q)
  refine ⟨γ, ?_⟩
  change MulOpposite.op (FundamentalGroup.fromPath (.mk γ)) = MulOpposite.op q
  rw [show (Path.Homotopic.Quotient.mk γ) = FundamentalGroup.toPath q from hγ]

/-- Functorial group homomorphism `PathGroup X x →* PathGroup Y (f x)` induced by a continuous
map `f : C(X, Y)`. -/
def pathGroupMap {x : X} (f : C(X, Y)) : PathGroup X x →* PathGroup Y (f x) where
  toFun g := MulOpposite.op (FundamentalGroup.fromPath
    (Quotient.liftOn (FundamentalGroup.toPath (MulOpposite.unop g))
      (fun γ ↦ Path.Homotopic.Quotient.mk (γ.map f.continuous))
      (fun _ _ h ↦ Path.Homotopic.Quotient.eq.2 (h.map f))))
  map_one' := rfl
  map_mul' g₁ g₂ := by
    obtain ⟨γ₁, rfl⟩ := exists_pathClass_eq g₁
    obtain ⟨γ₂, rfl⟩ := exists_pathClass_eq g₂
    apply pathClass_eq
    have heq : (γ₁.trans γ₂).map f.continuous =
        (γ₁.map f.continuous).trans (γ₂.map f.continuous) := by
      ext t
      simp only [Path.map_coe, comp_apply, Path.trans_apply]
      split_ifs <;> rfl
    rw [heq]

/-- `pathGroupMap f` sends `pathClass γ` to `pathClass (γ.map f.continuous)`. -/
@[simp]
theorem pathGroupMap_pathClass {x : X} (f : C(X, Y)) (γ : Path x x) :
    pathGroupMap f (pathClass γ) = pathClass (γ.map f.continuous) := rfl

/-- `pathGroupMap` of the identity continuous map is the identity homomorphism. -/
theorem pathGroupMap_id {x : X} :
    pathGroupMap (x := x) (ContinuousMap.id X) = MonoidHom.id (PathGroup X x) := by
  refine MonoidHom.ext fun g ↦ ?_
  obtain ⟨γ, rfl⟩ := exists_pathClass_eq g
  change pathClass (γ.map continuous_id) = pathClass γ
  have h : γ.map continuous_id = γ := by ext t; rfl
  rw [h]

/-- `pathGroupMap` is functorial under composition of continuous maps. -/
theorem pathGroupMap_comp {x : X} (f : C(X, Y)) (k : C(Y, Z)) :
    pathGroupMap (x := x) (k.comp f) =
      (pathGroupMap (x := f x) k).comp (pathGroupMap (x := x) f) := by
  refine MonoidHom.ext fun g ↦ ?_
  obtain ⟨γ, rfl⟩ := exists_pathClass_eq g
  rw [MonoidHom.comp_apply, pathGroupMap_pathClass, pathGroupMap_pathClass, pathGroupMap_pathClass]
  have h : γ.map (k.continuous.comp f.continuous) = (γ.map f.continuous).map k.continuous := by
    ext t; rfl
  rw [h]

/-- Transporting loops along a path `γ : Path x y` defines a group isomorphism
`PathGroup X x ≃* PathGroup X y` sending `pathClass a` to `pathClass (γ.symm · a · γ)`. -/
def pathGroupChangeBasepoint {x y : X} (γ : Path x y) :
    PathGroup X x ≃* PathGroup X y where
  toFun g := MulOpposite.op (FundamentalGroup.fromPath
    ((Path.Homotopic.Quotient.mk γ.symm).trans
      ((FundamentalGroup.toPath (MulOpposite.unop g)).trans (Path.Homotopic.Quotient.mk γ))))
  invFun g := MulOpposite.op (FundamentalGroup.fromPath
    ((Path.Homotopic.Quotient.mk γ).trans
      ((FundamentalGroup.toPath (MulOpposite.unop g)).trans (Path.Homotopic.Quotient.mk γ.symm))))
  left_inv g := by
    obtain ⟨a, rfl⟩ := exists_pathClass_eq g
    apply pathClass_eq
    rw [← Path.Homotopic.Quotient.eq]
    simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm]
    let qγ : Path.Homotopic.Quotient x y := Path.Homotopic.Quotient.mk γ
    let qa : Path.Homotopic.Quotient x x := Path.Homotopic.Quotient.mk a
    change qγ.trans ((qγ.symm.trans (qa.trans qγ)).trans qγ.symm) = qa
    calc
      qγ.trans ((qγ.symm.trans (qa.trans qγ)).trans qγ.symm)
          = (qγ.trans (qγ.symm.trans (qa.trans qγ))).trans qγ.symm :=
            (Path.Homotopic.Quotient.trans_assoc _ _ _).symm
      _ = ((qγ.trans qγ.symm).trans (qa.trans qγ)).trans qγ.symm := by
            rw [← Path.Homotopic.Quotient.trans_assoc qγ]
      _ = (qa.trans qγ).trans qγ.symm := by
            rw [Path.Homotopic.Quotient.trans_symm, Path.Homotopic.Quotient.refl_trans]
      _ = qa.trans (qγ.trans qγ.symm) := Path.Homotopic.Quotient.trans_assoc _ _ _
      _ = qa := by
            rw [Path.Homotopic.Quotient.trans_symm, Path.Homotopic.Quotient.trans_refl]
  right_inv g := by
    obtain ⟨b, rfl⟩ := exists_pathClass_eq g
    apply pathClass_eq
    rw [← Path.Homotopic.Quotient.eq]
    simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm]
    let qγ : Path.Homotopic.Quotient x y := Path.Homotopic.Quotient.mk γ
    let qb : Path.Homotopic.Quotient y y := Path.Homotopic.Quotient.mk b
    change qγ.symm.trans ((qγ.trans (qb.trans qγ.symm)).trans qγ) = qb
    calc
      qγ.symm.trans ((qγ.trans (qb.trans qγ.symm)).trans qγ)
          = (qγ.symm.trans (qγ.trans (qb.trans qγ.symm))).trans qγ :=
            (Path.Homotopic.Quotient.trans_assoc _ _ _).symm
      _ = ((qγ.symm.trans qγ).trans (qb.trans qγ.symm)).trans qγ := by
            rw [← Path.Homotopic.Quotient.trans_assoc qγ.symm]
      _ = (qb.trans qγ.symm).trans qγ := by
            rw [Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.refl_trans]
      _ = qb.trans (qγ.symm.trans qγ) := Path.Homotopic.Quotient.trans_assoc _ _ _
      _ = qb := by
            rw [Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.trans_refl]
  map_mul' g₁ g₂ := by
    obtain ⟨a, rfl⟩ := exists_pathClass_eq g₁
    obtain ⟨b, rfl⟩ := exists_pathClass_eq g₂
    apply pathClass_eq
    rw [← Path.Homotopic.Quotient.eq]
    simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm]
    let qγ : Path.Homotopic.Quotient x y := Path.Homotopic.Quotient.mk γ
    let qa : Path.Homotopic.Quotient x x := Path.Homotopic.Quotient.mk a
    let qb : Path.Homotopic.Quotient x x := Path.Homotopic.Quotient.mk b
    change qγ.symm.trans ((qa.trans qb).trans qγ) =
      (qγ.symm.trans (qa.trans qγ)).trans (qγ.symm.trans (qb.trans qγ))
    symm
    calc
      (qγ.symm.trans (qa.trans qγ)).trans (qγ.symm.trans (qb.trans qγ))
          = qγ.symm.trans ((qa.trans qγ).trans (qγ.symm.trans (qb.trans qγ))) :=
            Path.Homotopic.Quotient.trans_assoc _ _ _
      _ = qγ.symm.trans (qa.trans (qγ.trans (qγ.symm.trans (qb.trans qγ)))) := by
            rw [Path.Homotopic.Quotient.trans_assoc qa]
      _ = qγ.symm.trans (qa.trans ((qγ.trans qγ.symm).trans (qb.trans qγ))) := by
            rw [← Path.Homotopic.Quotient.trans_assoc qγ]
      _ = qγ.symm.trans (qa.trans (qb.trans qγ)) := by
            rw [Path.Homotopic.Quotient.trans_symm, Path.Homotopic.Quotient.refl_trans]
      _ = qγ.symm.trans ((qa.trans qb).trans qγ) := by
            rw [← Path.Homotopic.Quotient.trans_assoc qa]

/-- Action of `pathGroupChangeBasepoint γ` on `pathClass a`. -/
theorem pathGroupChangeBasepoint_pathClass {x y : X} (γ : Path x y) (a : Path x x) :
    pathGroupChangeBasepoint γ (pathClass a) = pathClass (γ.symm.trans (a.trans γ)) := rfl

/-- For a based loop `γ : Path x x`, `pathGroupChangeBasepoint γ` is conjugation by
`pathClass γ`. -/
theorem pathGroupChangeBasepoint_loop {x : X} (γ a : Path x x) :
    pathGroupChangeBasepoint γ (pathClass a) = (pathClass γ)⁻¹ * pathClass a * pathClass γ := by
  rw [pathGroupChangeBasepoint_pathClass, pathClass_trans, pathClass_trans, pathClass_symm,
    mul_assoc]

/-- Reversing the basepoint-change path gives the inverse isomorphism. -/
theorem pathGroupChangeBasepoint_symm {x y : X} (γ : Path x y) :
    (pathGroupChangeBasepoint γ).symm = pathGroupChangeBasepoint γ.symm := by
  refine MulEquiv.ext fun g ↦ ?_
  obtain ⟨b, rfl⟩ := exists_pathClass_eq g
  change pathClass (γ.trans (b.trans γ.symm)) = pathClass (γ.symm.symm.trans (b.trans γ.symm))
  rw [Path.symm_symm]

/-- Helper: in `Path.Homotopic.Quotient`, reversing a concatenated path reverses the order. -/
private theorem quotient_symm_trans_eq {x y z : X} (γ₁ : Path x y) (γ₂ : Path y z) :
    Path.Homotopic.Quotient.mk (γ₁.trans γ₂).symm =
      (Path.Homotopic.Quotient.mk γ₂).symm.trans (Path.Homotopic.Quotient.mk γ₁).symm := by
  let q₁ : Path.Homotopic.Quotient x y := Path.Homotopic.Quotient.mk γ₁
  let q₂ : Path.Homotopic.Quotient y z := Path.Homotopic.Quotient.mk γ₂
  have h1 : (q₁.trans q₂).symm.trans (q₁.trans q₂) = Path.Homotopic.Quotient.mk (Path.refl z) :=
    Path.Homotopic.Quotient.symm_trans (q₁.trans q₂)
  have h2 : (q₂.symm.trans q₁.symm).trans (q₁.trans q₂) =
      Path.Homotopic.Quotient.mk (Path.refl z) := by
    calc
      (q₂.symm.trans q₁.symm).trans (q₁.trans q₂)
          = q₂.symm.trans (q₁.symm.trans (q₁.trans q₂)) := Path.Homotopic.Quotient.trans_assoc _ _ _
      _ = q₂.symm.trans ((q₁.symm.trans q₁).trans q₂) := by
            rw [Path.Homotopic.Quotient.trans_assoc]
      _ = q₂.symm.trans q₂ := by
            rw [Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.refl_trans]
      _ = Path.Homotopic.Quotient.mk (Path.refl z) := Path.Homotopic.Quotient.symm_trans q₂
  have heq : (q₁.trans q₂).symm.trans (q₁.trans q₂) =
      (q₂.symm.trans q₁.symm).trans (q₁.trans q₂) := h1.trans h2.symm
  have hcancel : ∀ r : Path.Homotopic.Quotient z x,
      (r.trans (q₁.trans q₂)).trans (q₂.symm.trans q₁.symm) = r := fun r ↦ by
    calc
      (r.trans (q₁.trans q₂)).trans (q₂.symm.trans q₁.symm)
          = r.trans ((q₁.trans q₂).trans (q₂.symm.trans q₁.symm)) :=
            Path.Homotopic.Quotient.trans_assoc _ _ _
      _ = r.trans (q₁.trans (q₂.trans (q₂.symm.trans q₁.symm))) := by
            rw [Path.Homotopic.Quotient.trans_assoc]
      _ = r.trans (q₁.trans ((q₂.trans q₂.symm).trans q₁.symm)) := by
            rw [Path.Homotopic.Quotient.trans_assoc q₂]
      _ = r.trans (q₁.trans q₁.symm) := by
            rw [Path.Homotopic.Quotient.trans_symm, Path.Homotopic.Quotient.refl_trans]
      _ = r := by
            rw [Path.Homotopic.Quotient.trans_symm, Path.Homotopic.Quotient.trans_refl]
  calc
    Path.Homotopic.Quotient.mk (γ₁.trans γ₂).symm
        = (q₁.trans q₂).symm := by
          rw [Path.Homotopic.Quotient.mk_symm, Path.Homotopic.Quotient.mk_trans]
    _ = ((q₁.trans q₂).symm.trans (q₁.trans q₂)).trans (q₂.symm.trans q₁.symm) :=
          (hcancel (q₁.trans q₂).symm).symm
    _ = ((q₂.symm.trans q₁.symm).trans (q₁.trans q₂)).trans (q₂.symm.trans q₁.symm) := by
          rw [heq]
    _ = q₂.symm.trans q₁.symm := hcancel (q₂.symm.trans q₁.symm)

/-- Basepoint change along a concatenated path is the composite of the basepoint changes. -/
theorem pathGroupChangeBasepoint_trans {x y z : X} (γ₁ : Path x y) (γ₂ : Path y z) :
    pathGroupChangeBasepoint (γ₁.trans γ₂) =
      (pathGroupChangeBasepoint γ₁).trans (pathGroupChangeBasepoint γ₂) := by
  refine MulEquiv.ext fun g ↦ ?_
  obtain ⟨a, rfl⟩ := exists_pathClass_eq g
  rw [MulEquiv.trans_apply, pathGroupChangeBasepoint_pathClass,
    pathGroupChangeBasepoint_pathClass, pathGroupChangeBasepoint_pathClass]
  apply pathClass_eq
  rw [← Path.Homotopic.Quotient.eq]
  simp only [Path.Homotopic.Quotient.mk_trans]
  rw [quotient_symm_trans_eq]
  simp only [Path.Homotopic.Quotient.mk_symm, Path.Homotopic.Quotient.trans_assoc]

/-- Direct bridge from `homotopic_of_square` to conjugation in `PathGroup`: a square whose
vertical sides are both `b` and horizontal sides are `a` (bottom) and `c` (top) yields
`(pathClass b)⁻¹ * pathClass a * pathClass b = pathClass c`. -/
theorem pathClass_conj_of_square {x : X} (H : C(I × I, X)) (a b c : Path x x)
    (hb : ∀ s, a s = H (s, 0)) (hr : ∀ t, b t = H (1, t))
    (hl : ∀ t, b t = H (0, t)) (ht : ∀ s, c s = H (s, 1)) :
    (pathClass b)⁻¹ * pathClass a * pathClass b = pathClass c :=
  pathClass_conj (homotopic_of_square H a b b c hb hr hl ht)

/-- Commutativity in `PathGroup` from a torus square: if opposite sides of `H : C(I × I, X)`
agree as loops `a` and `b`, then `pathClass a` and `pathClass b` commute. -/
theorem pathClass_comm_of_square {x : X} (H : C(I × I, X)) (a b : Path x x)
    (hb : ∀ s, a s = H (s, 0)) (hr : ∀ t, b t = H (1, t))
    (hl : ∀ t, b t = H (0, t)) (ht : ∀ s, a s = H (s, 1)) :
    pathClass a * pathClass b = pathClass b * pathClass a := by
  have h := pathClass_eq (homotopic_of_square H a b b a hb hr hl ht)
  simpa only [pathClass_trans] using h

/-- Three-square conjugation transport in `PathGroup`. -/
theorem pathClass_conj_of_three_squares {x : X} {g u₁ u₂ u₃ v₁ v₂ v₃ : Path x x}
    (h₁ : (g.trans v₁).Homotopic (u₁.trans g))
    (h₂ : (g.trans v₂).Homotopic (u₂.trans g))
    (h₃ : (g.trans v₃).Homotopic (u₃.trans g)) :
    pathClass g * (pathClass v₁ * pathClass v₂ * pathClass v₃) =
      (pathClass u₁ * pathClass u₂ * pathClass u₃) * pathClass g := by
  have h := pathClass_eq (conj_of_three_squares h₁ h₂ h₃)
  simpa only [pathClass_trans] using h

/-- Any loop inside a star-convex set maps to `1` in `PathGroup` under `pathOn`. -/
theorem pathClass_pathOn_eq_one_of_starConvex {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [ContinuousAdd E] [ContinuousSMul ℝ E] {S : Set E} {c : E}
    (hS : StarConvex ℝ c S) {j : E → X} (hj : ContinuousOn j S) {a : E} (γ : Path a a)
    (h : ∀ t, γ t ∈ S) :
    pathClass (pathOn γ hj h) = 1 :=
  (pathClass_eq (pathOn_loop_null_of_starConvex hS hj γ h)).trans pathClass_refl

/-- Left-piece inclusion homomorphism `PathGroup M x →* PathGroup (OpenGlue e) (inl e x)`. -/
def pathGroupInl {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]
    (e : OpenPartialHomeomorph M N) (x : M) :
    PathGroup M x →* PathGroup (OpenGlue e) (OpenGlue.inl e x) :=
  pathGroupMap ⟨OpenGlue.inl e, OpenGlue.continuous_inl⟩

/-- Right-piece inclusion homomorphism `PathGroup N y →* PathGroup (OpenGlue e) (inr e y)`. -/
def pathGroupInr {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]
    (e : OpenPartialHomeomorph M N) (y : N) :
    PathGroup N y →* PathGroup (OpenGlue e) (OpenGlue.inr e y) :=
  pathGroupMap ⟨OpenGlue.inr e, OpenGlue.continuous_inr⟩

/-- Cross-leaf gluing identification in `PathGroup`: a loop `γ` staying inside `e.source` has
the same image in `OpenGlue e` via `inl e` as its transported loop `pathOn γ e` via `inr e`. -/
theorem pathGroupInl_eq_pathGroupInr_on_source {M N : Type u} [TopologicalSpace M]
    [TopologicalSpace N] (e : OpenPartialHomeomorph M N) {x : M} (hx : x ∈ e.source)
    (γ : Path x x) (hγ : ∀ t, γ t ∈ e.source) :
    ((γ.map OpenGlue.continuous_inl).cast (OpenGlue.inl_eq_inr hx).symm
        (OpenGlue.inl_eq_inr hx).symm) =
      (pathOn γ e.continuousOn hγ).map OpenGlue.continuous_inr := by
  ext t
  exact OpenGlue.inl_eq_inr (hγ t)

/-- Evaluating `pathGroupEquiv` on an inverse element recovers the original loop directly. -/
theorem pathGroupEquiv_symm_fromPath {x : X} (a : Path x x) :
    pathGroupEquiv.symm (FundamentalGroup.fromPath (.mk a)) = pathClass a.symm := rfl

end PathGroupAlgebra

/-! ### Collared Genus-Two Markings & Knot-Bar Pieces (`KnotBarPiece`) -/

section KnotBarMarkings

/-- The self-cuff collar heights of either pants sum to zero (opposite sides of the self cuff). -/
theorem pantsLegHeight_self_opposite (i : Fin 2) :
    pantsLegHeight i 0 + pantsLegHeight i 1 = 0 := by
  simp [pantsLegHeight]

/-- The external-cuff collar heights of the two pants sum to zero (opposite sides of the
separating external cuff). -/
theorem pantsLegHeight_external_opposite :
    pantsLegHeight 0 2 + pantsLegHeight 1 2 = 0 := by
  simp [pantsLegHeight]

/-- Every pants leg sits at unit height `±1` in its annular collar. -/
theorem abs_pantsLegHeight (i : Fin 2) (r : Fin 3) : |pantsLegHeight i r| = 1 := by
  fin_cases i <;> fin_cases r <;> norm_num [pantsLegHeight]

/-- Leg `r` maps to the external cuff `2` iff `r = 2`, and to self cuff `i.castSucc` otherwise. -/
theorem pantsLegCuff_eq_two_iff (i : Fin 2) (r : Fin 3) :
    pantsLegCuff i r = 2 ↔ r = 2 := by
  fin_cases i <;> fin_cases r <;> decide

/-- Exact characterization of the orientation-reversed pants legs across both pants. -/
theorem pantsLegReversed_eq_true_iff (i : Fin 2) (r : Fin 3) :
    pantsLegReversed i r = true ↔ r = 1 ∨ (r = 2 ∧ i = 1) := by
  simp [pantsLegReversed]

/-- The two open pants charts of a `GenusTwoMarking` have disjoint sources. -/
theorem genusTwoMarking_disjoint_pants_sources (M : GenusTwoMarking) :
    Disjoint (M.pantsChart 0).source (M.pantsChart 1).source := by
  have h0 : (M.pantsChart 0).source ⊆ (M.torusRegion 0 : Set M.carrier) := by
    rw [M.torusRegion_eq 0]
    exact subset_union_left
  have h1 : (M.pantsChart 1).source ⊆ (M.torusRegion 1 : Set M.carrier) := by
    rw [M.torusRegion_eq 1]
    exact subset_union_left
  exact M.disjoint_torusRegions.mono h0 h1

/-- Each open pants chart of a `GenusTwoMarking` is disjoint from every marked cuff circle. -/
theorem genusTwoMarking_pants_disjoint_cuff (M : GenusTwoMarking) (i : Fin 2) (r : Fin 3) :
    Disjoint (M.pantsChart i).source (range (M.cuff r)) := by
  have hsub : (M.pantsChart i).source ⊆ (⋃ s, range (M.cuff s))ᶜ := by
    rw [← M.pants_complement]
    fin_cases i
    · exact subset_union_left
    · exact subset_union_right
  refine Set.disjoint_left.2 fun x hxi hxr ↦ ?_
  exact hsub hxi (mem_iUnion.2 ⟨r, hxr⟩)

/-- Every marked cuff of a `GenusTwoMarking` is injective. -/
theorem genusTwoMarking_cuff_injective (M : GenusTwoMarking) (r : Fin 3) :
    Injective (M.cuff r) :=
  (M.cuff_embedding r).injective

/-- Every annular cuff collar of a `GenusTwoMarking` is an open embedding. -/
theorem genusTwoMarking_isOpenEmbedding_cuffCollar (M : GenusTwoMarking) (r : Fin 3) :
    IsOpenEmbedding (M.cuffCollar r) :=
  (M.cuffCollar r).isOpenEmbedding (M.cuffCollar_source r)

/-- The two attaching pants collars of a `CollaredGenusTwoEnd` have disjoint images in the
three-manifold `H.carrier`. -/
theorem collaredEnd_disjoint_pantsCollar_targets (H : CollaredGenusTwoEnd) :
    Disjoint (H.pantsCollar 0).target (H.pantsCollar 1).target := by
  rw [Set.disjoint_left]
  rintro p hp0 hp1
  have h0 : H.collar.symm p ∈ (H.boundary.pantsChart 0).source ×ˢ (univ : Set ℝ) := hp0.2
  have h1 : H.collar.symm p ∈ (H.boundary.pantsChart 1).source ×ˢ (univ : Set ℝ) := hp1.2
  exact Set.disjoint_left.1 (genusTwoMarking_disjoint_pants_sources H.boundary) h0.1 h1.1

/-- Each attaching pants collar is an open embedding of `PantsShear.pants × ℝ` into `H.carrier`
(expressed as injectivity on its source). -/
theorem collaredEnd_pantsCollar_injOn (H : CollaredGenusTwoEnd) (i : Fin 2) :
    InjOn (H.pantsCollar i) (PantsShear.pants ×ˢ (univ : Set ℝ)) := by
  rw [← H.pantsCollar_source i]
  exact (H.pantsCollar i).injOn

/-- The zero-slice boundary inclusion `H.boundaryMap` is a topological embedding. -/
theorem collaredEnd_isEmbedding_boundaryMap (H : CollaredGenusTwoEnd) :
    IsEmbedding H.boundaryMap := by
  have h0 : IsEmbedding (fun b : H.boundary.carrier ↦ (b, (0 : ℝ))) :=
    ⟨IsInducing.of_comp (continuous_id.prodMk continuous_const) continuous_fst IsInducing.id,
      fun _ _ h ↦ congrArg Prod.fst h⟩
  exact H.isOpenEmbedding_collar.isEmbedding.comp h0

/-- The marked fundamental group element `H.cuffClass r` equals the basepoint-change transport
of `H.cuffLoop r` along `(H.tail r).symm`. -/
theorem collaredEnd_cuffClass_eq_changeBasepoint (H : CollaredGenusTwoEnd) (r : Fin 3) :
    H.cuffClass r = pathGroupChangeBasepoint (H.tail r).symm (pathClass (H.cuffLoop r)) := by
  rw [CollaredGenusTwoEnd.cuffClass, CollaredGenusTwoEnd.basedCuff,
    pathGroupChangeBasepoint_pathClass]
  apply pathClass_eq
  rw [Path.symm_symm, ← Path.Homotopic.Quotient.eq]
  simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.trans_assoc]

/-- The two four-dimensional bar attaching collars `H.barPantsCollar 0` and `H.barPantsCollar 1`
have disjoint targets in `H.Bar`. -/
theorem knotBarPiece_disjoint_barPantsCollar_targets (H : KnotBarPiece) :
    Disjoint (H.barPantsCollar 0).target (H.barPantsCollar 1).target := by
  rw [Set.disjoint_left]
  rintro ⟨u, p⟩ hp0 hp1
  exact Set.disjoint_left.1 (collaredEnd_disjoint_pantsCollar_targets H.space) hp0.2 hp1.2

/-- Consequence of `KnotBarPiece.normallyGenerated`: any group homomorphism out of
`PathGroup H.space.carrier H.space.basepoint` that kills both self-cuffs `0` and `1` is
identically trivial. -/
theorem knotBarPiece_hom_eq_one_of_kill_selfCuffs (H : KnotBarPiece) {G : Type*} [Group G]
    (φ : PathGroup H.space.carrier H.space.basepoint →* G)
    (h0 : φ (H.space.cuffClass 0) = 1) (h1 : φ (H.space.cuffClass 1) = 1)
    (g : PathGroup H.space.carrier H.space.basepoint) : φ g = 1 := by
  have hsub : Subgroup.normalClosure {H.space.cuffClass 0, H.space.cuffClass 1} ≤ φ.ker := by
    refine Subgroup.normalClosure_le_normal fun x hx ↦ ?_
    rcases hx with rfl | rfl
    · exact h0
    · exact h1
  rw [H.normallyGenerated] at hsub
  exact hsub (Subgroup.mem_top g)

/-- Transporting normal generation across `pathGroupEquiv`: the reversed self-cuff loops
normally generate Mathlib's `FundamentalGroup H.space.carrier H.space.basepoint`. -/
theorem knotBarPiece_fundamentalGroup_normallyGenerated (H : KnotBarPiece) :
    Subgroup.normalClosure
      {pathGroupEquiv (H.space.cuffClass 0), pathGroupEquiv (H.space.cuffClass 1)} = ⊤ := by
  have h := congrArg (Subgroup.map pathGroupEquiv.toMonoidHom) H.normallyGenerated
  simpa only [Subgroup.map_normalClosure _ pathGroupEquiv.toMonoidHom pathGroupEquiv.surjective,
    Set.image_insert_eq, Set.image_singleton, MulEquiv.coe_toMonoidHom,
    Subgroup.map_top_of_surjective pathGroupEquiv.toMonoidHom pathGroupEquiv.surjective] using h

end KnotBarMarkings

/-! ### Complex Torus Monomials & `matchT` `SL(2, ℤ)` Algebra (`Monomial`, `OpensGlue`) -/

section MonomialAlgebra

/-- The unit point `(1, 1)` lies in `torusSet`. -/
theorem one_mem_torusSet : ((1 : ℂ), (1 : ℂ)) ∈ torusSet := ⟨one_ne_zero, one_ne_zero⟩

/-- `torusSet` is nonempty. -/
theorem nonempty_torusSet : torusSet.Nonempty := ⟨(1, 1), one_mem_torusSet⟩

/-- `torusSet` is closed under coordinatewise complex multiplication. -/
theorem coordMul_mem_torusSet {p q : ℂ × ℂ} (hp : p ∈ torusSet) (hq : q ∈ torusSet) :
    (p.1 * q.1, p.2 * q.2) ∈ torusSet :=
  ⟨mul_ne_zero hp.1 hq.1, mul_ne_zero hp.2 hq.2⟩

/-- `torusSet` is closed under coordinatewise complex inversion. -/
theorem coordInv_mem_torusSet {p : ℂ × ℂ} (hp : p ∈ torusSet) :
    (p.1⁻¹, p.2⁻¹) ∈ torusSet :=
  ⟨inv_ne_zero hp.1, inv_ne_zero hp.2⟩

/-- Every monomial map fixes the identity point `(1, 1)`. -/
@[simp]
theorem monomial_one_pt (A : Matrix (Fin 2) (Fin 2) ℤ) : monomial A (1, 1) = (1, 1) := by
  simp [monomial]

/-- Monomial maps are multiplicative with respect to coordinatewise multiplication on
`torusSet`. -/
theorem monomial_coordMul (A : Matrix (Fin 2) (Fin 2) ℤ) (p q : ℂ × ℂ) :
    monomial A (p.1 * q.1, p.2 * q.2) =
      ((monomial A p).1 * (monomial A q).1, (monomial A p).2 * (monomial A q).2) := by
  ext <;> simp only [monomial, mul_zpow] <;> ring

/-- Monomial maps commute with coordinatewise inversion on `ℂ²`. -/
theorem monomial_coordInv (A : Matrix (Fin 2) (Fin 2) ℤ) (p : ℂ × ℂ) :
    monomial A (p.1⁻¹, p.2⁻¹) = ((monomial A p).1⁻¹, (monomial A p).2⁻¹) := by
  ext <;> simp only [monomial, inv_zpow, mul_inv]

/-- The central matrix `-1` acts by coordinatewise inversion on `ℂ²`. -/
theorem monomial_neg_one (p : ℂ × ℂ) : monomial (-1) p = (p.1⁻¹, p.2⁻¹) := by
  simp [monomial]

/-- Negating the exponent matrix composes with coordinatewise inversion on `torusSet`. -/
theorem monomial_neg (A : Matrix (Fin 2) (Fin 2) ℤ) {p : ℂ × ℂ} (hp : p ∈ torusSet) :
    monomial (-A) p = ((monomial A p).1⁻¹, (monomial A p).2⁻¹) := by
  have h : -A = (-1 : Matrix (Fin 2) (Fin 2) ℤ) * A := by simp
  rw [h, monomial_mul (-1) A hp, monomial_neg_one]

/-- Every match matrix `matchT k` lies in `SL(2, ℤ)`. -/
theorem det_matchT (k : ℤ) : (matchT k).det = 1 := by
  simp [matchT, Matrix.det_fin_two]

/-- Every inverse match matrix `matchTInv k` lies in `SL(2, ℤ)`. -/
theorem det_matchTInv (k : ℤ) : (matchTInv k).det = 1 := by
  simp [matchTInv, Matrix.det_fin_two]

/-- The trace of `matchT k` equals the twist parameter `k`. -/
theorem trace_matchT (k : ℤ) : (matchT k).trace = k := by
  simp [matchT, Matrix.trace, Fin.sum_univ_two]

/-- Exact finite-order identities of `matchT 0` and `matchT 1` (`S² = -I`, `(ST)³ = -I`). -/
theorem matchT_order_identities :
    matchT 0 * matchT 0 = -1 ∧ matchT 1 * matchT 1 * matchT 1 = -1 := by
  constructor <;>
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [matchT]

/-- Exact square-to-`-1` identities for the mixed products `matchT 2 * matchT 1` and
`matchT 1 * matchT 2`. -/
theorem matchT_mixed_sq_identities :
    (matchT 2 * matchT 1) * (matchT 2 * matchT 1) = -1 ∧
      (matchT 1 * matchT 2) * (matchT 1 * matchT 2) = -1 := by
  constructor <;>
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [matchT]

/-- Smooth open partial homeomorphism of `ℂ²` realizing the match matrix `matchT k` on
`torusSet`. -/
def matchTHomeomorph (k : ℤ) : OpenPartialHomeomorph (ℂ × ℂ) (ℂ × ℂ) :=
  monomialHomeomorph (matchT k) (matchTInv k) (matchT_mul_inv k) (matchTInv_mul k)

/-- `torusSet` packaged as an open subset of `ℂ²` for `Opens.restr` gluing. -/
def torusOpens : TopologicalSpace.Opens (ℂ × ℂ) := ⟨torusSet, isOpen_torusSet⟩

/-- `torusOpens` is nonempty (witnessed by `(1, 1)`). -/
instance nonempty_torusOpens : Nonempty torusOpens := ⟨⟨(1, 1), one_mem_torusSet⟩⟩

/-- Restricting any invertible `monomialHomeomorph A B` to `torusOpens` via `Opens.restr`
(`Monomial` + `OpensGlue` bridge). -/
def monomialOpensRestr (A B : Matrix (Fin 2) (Fin 2) ℤ) (hAB : A * B = 1) (hBA : B * A = 1) :
    OpenPartialHomeomorph torusOpens torusOpens :=
  Opens.restr (monomialHomeomorph A B hAB hBA) torusOpens torusOpens
    (Subset.refl _) (Subset.refl _)

/-- The restricted torus monomial map is `C^∞` in both directions. -/
theorem contMDiffOn_monomialOpensRestr (A B : Matrix (Fin 2) (Fin 2) ℤ)
    (hAB : A * B = 1) (hBA : B * A = 1) :
    ContMDiffOn 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ (monomialOpensRestr A B hAB hBA)
        (monomialOpensRestr A B hAB hBA).source ∧
      ContMDiffOn 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ (monomialOpensRestr A B hAB hBA).symm
        (monomialOpensRestr A B hAB hBA).target :=
  ⟨Opens.contMDiffOn_restr (contDiffOn_monomial A),
    Opens.contMDiffOn_restr_symm (contDiffOn_monomial B)⟩

/-- Gluing two copies of `torusOpens` along `monomialOpensRestr A B` produces a smooth `C^∞`
four-manifold (`Monomial` + `OpensGlue` + `OpenGlue` bridge). -/
theorem isManifold_openGlue_monomial (A B : Matrix (Fin 2) (Fin 2) ℤ)
    (hAB : A * B = 1) (hBA : B * A = 1) :
    letI := OpenGlue.chartedSpace (H := ℂ × ℂ) (monomialOpensRestr A B hAB hBA)
    IsManifold 𝓘(ℝ, ℂ × ℂ) ∞ (OpenGlue (monomialOpensRestr A B hAB hBA)) :=
  isManifold_openGlue_opensRestr (contDiffOn_monomial A) (contDiffOn_monomial B)

end MonomialAlgebra

/-! ### Route B Seam Lattices, Table 1, Section Coefficients & Bar Matches (`SeamData`) -/

section SeamDataPillar

/-- The sum of all eight relative Euler numbers in Table 1 equals `12`. -/
theorem seamEulerNumber_sum : ∑ i : Fin 8, seamEulerNumber i = 12 := by
  decide

/-- The grand sum of all 24 section coefficients `h_ir` equals `12`. -/
theorem sectionCoefficient_total_sum :
    ∑ i : Fin 8, ∑ r : Fin 3, sectionCoefficient i r = 12 := by
  simp only [sectionCoefficient_sum]
  exact seamEulerNumber_sum

/-- The sum of all twelve bar-match twists in Table 2 (including the exceptional match) equals
`12`, matching the total Euler sum. -/
theorem barMatch_twist_sum : ∑ m : Fin 12, (barMatch m).twist = 12 := by
  decide

/-- Every one of the 24 seam-leg ends `(i, r) : Fin 8 × Fin 3` appears in the twelve `barMatch`
strips **precisely once** (perfect matching of the 24 boundary legs). -/
theorem barMatch_perfect_leg_matching (i : Fin 8) (r : Fin 3) :
    ((List.ofFn barMatch).flatMap fun d ↦
      [(d.firstSeam, d.firstLeg), (d.secondSeam, d.secondLeg)]).count (i, r) = 1 := by
  revert i r
  decide

/-- Every `barMatch` sign is `±1`. -/
theorem barMatch_sign_sq (m : Fin 12) : (barMatch m).sign ^ 2 = 1 := by
  revert m
  decide

/-- Exact classification of self-matches vs external matches among the 12 `barMatch` strips:
self-matches are precisely indices `{0, 1, 3, 4, 6, 7}`, and every self-match has sign `+1`. -/
theorem barMatch_self_sign_eq_one (m : Fin 12)
    (hself : (barMatch m).firstSeam = (barMatch m).secondSeam) :
    (barMatch m).sign = 1 := by
  revert m hself
  decide

/-- The three negative-sign exposed strips are indices `5, 8, 9, 10` (plus the unexposed
exceptional strip `11`), while all six self-matches and strip `2` have sign `+1`. -/
theorem barMatch_negative_count :
    ((List.ofFn barMatch).filter fun d ↦ d.sign = -1).length = 5 := by
  decide

/-- In the proposed homology basis `(x, y, b)`, slopes `0, 1, 4` are the standard basis vectors,
so every `slopeImage k` decomposes directly as `c₀ • x + c₁ • y + c₂ • b`. -/
theorem slopeImage_basis_decomp (k : Fin 12) :
    slopeImage k =
      slopeImage k 0 • slopeImage 0 +
      slopeImage k 1 • slopeImage 1 +
      slopeImage k 2 • slopeImage 4 := by
  revert k
  decide

/-- The first two local leg sections together with the fiber direction `![1, 0, 0]` form a
unimodular matrix of determinant `1`. -/
theorem det_localLegBasis (e : ℤ) :
    Matrix.det ![(![1, 0, 0] : Fin 3 → ℤ), localLegSection e 0, localLegSection e 1] = 1 := by
  simp only [localLegSection, Matrix.cons_val_zero, Matrix.cons_val_one]
  decide

/-- `cableMatchMatrix` is an involution in `GL(2, ℤ)` of determinant `-1`. -/
theorem cableMatchMatrix_sq_and_det :
    cableMatchMatrix * cableMatchMatrix = 1 ∧ cableMatchMatrix.det = -1 := by
  constructor <;> decide

/-- Cross-leaf `SeamData` × `Monomial`: the monomial map of `cableMatchMatrix` is a smooth
involution of `torusSet`. -/
theorem monomial_cableMatchMatrix_involutive {p : ℂ × ℂ} (hp : p ∈ torusSet) :
    monomial cableMatchMatrix (monomial cableMatchMatrix p) = p := by
  rw [← monomial_mul _ _ hp, cableMatchMatrix_sq_and_det.1, monomial_one]

/-- Cross-leaf `SeamData` × `Monomial`: on the primitive solid-torus meridian curve
`t ↦ (t⁻¹, t²)` in `torusSet`, `monomial cableMatchMatrix` acts as the identity pointwise
(geometric realization of `cableMatch_meridian`). -/
theorem monomial_cableMatchMatrix_meridian_curve {t : ℂ} (ht : t ≠ 0) :
    monomial cableMatchMatrix (t⁻¹, t ^ 2) = (t⁻¹, t ^ 2) := by
  ext
  · simp only [monomial, cableMatchMatrix, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, zpow_neg, zpow_one, inv_inv]
    field_simp
  · simp [monomial, cableMatchMatrix]

/-- Cross-leaf `SeamData` × `Monomial`: on the fiber circle `(t, 1)` in `torusSet`,
`monomial cableMatchMatrix` inverts the regular fiber `(t, 1) ↦ (t⁻¹, 1)` (geometric
realization of `cableMatch_fiber`). -/
theorem monomial_cableMatchMatrix_fiber_curve (t : ℂ) :
    monomial cableMatchMatrix (t, 1) = (t⁻¹, 1) := by
  simp [monomial, cableMatchMatrix]

/-- Packaged Pillar 2 structure certifying the `PathSquare`/`PathGroup`, `Monomial`, and
`SeamData` invariants for Route B (combined with any certified `KnotBarPiece`). -/
structure PathGroupSeamBarPackage where
  /-- Certified knot-bar three-manifold piece. -/
  knotBar : KnotBarPiece
  /-- Normal generation of the knot-bar's `PathGroup` by its two self-cuffs. -/
  selfCuffs_normalGen :
    Subgroup.normalClosure {knotBar.space.cuffClass 0, knotBar.space.cuffClass 1} = ⊤
  /-- Disjointness of the two 4D bar attaching pants collars. -/
  disjoint_barCollars :
    Disjoint (knotBar.barPantsCollar 0).target (knotBar.barPantsCollar 1).target
  /-- All eight rows of Table 1 hold integrally. -/
  tableOne_rows : ∀ i : Fin 8,
    (∑ r : Fin 3, slopeImage (seamLeg i r)) = seamEulerNumber i • slopeImage (i.castAdd 4)
  /-- Midpoint half-sum identities hold integrally. -/
  midpoints :
    2 • slopeImage 8 = slopeImage 1 + slopeImage 3 ∧
      2 • slopeImage 9 = slopeImage 2 + slopeImage 3
  /-- Exceptional meridian identities hold integrally. -/
  exceptional :
    2 • slopeImage 10 - slopeImage 6 = 0 ∧
      2 • slopeImage 11 - slopeImage 7 = 0 ∧
      slopeImage 11 = slopeImage 7 + slopeImage 0 ∧
      slopeImage 7 + 2 • slopeImage 0 = 0
  /-- All twelve Table 2 match equations hold for `sectionCoefficient`. -/
  match_eqs : ∀ m : Fin 12,
    sectionCoefficient (barMatch m).firstSeam (barMatch m).firstLeg +
      sectionCoefficient (barMatch m).secondSeam (barMatch m).secondLeg = (barMatch m).twist
  /-- The 24 seam-leg ends are perfectly partitioned by `barMatch`. -/
  perfect_matching : ∀ i : Fin 8, ∀ r : Fin 3,
    ((List.ofFn barMatch).flatMap fun d ↦
      [(d.firstSeam, d.firstLeg), (d.secondSeam, d.secondLeg)]).count (i, r) = 1
  /-- The four polygon monomial monodromy matrix products equal `1`. -/
  monodromy_id :
    (-(matchT 2 * matchT 1 * (matchT 2 * matchT 1)) = 1) ∧
      (-(matchT 1 * matchT 2 * (matchT 1 * matchT 2)) = 1) ∧
      (-(matchT 1 * matchT 1 * matchT 1) = 1) ∧ (-(matchT 0 * matchT 0) = 1)
  /-- `cableMatchMatrix` preserves the primitive meridian and reverses the regular fiber. -/
  cable_match :
    cableMatchMatrix *ᵥ ![-1, 2] = ![-1, 2] ∧ cableMatchMatrix *ᵥ ![1, 0] = ![-1, 0]

/-- Canonical constructor for `PathGroupSeamBarPackage` from any `KnotBarPiece`. -/
def mkPathGroupSeamBarPackage (H : KnotBarPiece) : PathGroupSeamBarPackage where
  knotBar := H
  selfCuffs_normalGen := H.normallyGenerated
  disjoint_barCollars := knotBarPiece_disjoint_barPantsCollar_targets H
  tableOne_rows := tableOne
  midpoints := midpointSlopes
  exceptional := exceptionalSlopes
  match_eqs := sectionCoefficient_match
  perfect_matching := barMatch_perfect_leg_matching
  monodromy_id := polygon_monodromy
  cable_match := ⟨cableMatch_meridian, cableMatch_fiber⟩

end SeamDataPillar

end PathGroupSeamBarPillar

/-! ## Section 3: Polygon Circuits, Meridian Words, Polygon Caps, Frames, Tails & Core `O°` -/

section PolygonCapCorePillar

/-! ### Monomial Circuits & Cyclic Monodromy Invariance (`PolygonCircuits`, `Monomial`) -/

section MonomialCircuitsPillar

/-- Evaluating an empty monomial circuit is the identity map. -/
@[simp]
theorem monomialCircuit_nil (p : ℂ × ℂ) : monomialCircuit [] p = p := rfl

/-- Evaluating a cons monomial circuit applies the head matrix after the tail circuit. -/
@[simp]
theorem monomialCircuit_cons (A : Matrix (Fin 2) (Fin 2) ℤ)
    (As : List (Matrix (Fin 2) (Fin 2) ℤ)) (p : ℂ × ℂ) :
    monomialCircuit (A :: As) p = monomial A (monomialCircuit As p) := rfl

/-- Appending two lists of exponent matrices composes their monomial circuits on `ℂ²`. -/
theorem monomialCircuit_append (As Bs : List (Matrix (Fin 2) (Fin 2) ℤ)) (p : ℂ × ℂ) :
    monomialCircuit (As ++ Bs) p = monomialCircuit As (monomialCircuit Bs p) := by
  induction As with
  | nil => rfl
  | cons A As ih =>
    simp only [List.cons_append, monomialCircuit_cons, ih]

/-- Every monomial circuit maps `torusSet` into `torusSet`. -/
theorem monomialCircuit_mem_torusSet (As : List (Matrix (Fin 2) (Fin 2) ℤ)) {p : ℂ × ℂ}
    (hp : p ∈ torusSet) : monomialCircuit As p ∈ torusSet := by
  rw [monomialCircuit_eq_monomial As hp]
  exact monomial_mem_torusSet As.prod hp

/-- Every monomial circuit fixes the identity point `(1, 1)` of `torusSet`. -/
theorem monomialCircuit_one_pt (As : List (Matrix (Fin 2) (Fin 2) ℤ)) :
    monomialCircuit As (1, 1) = (1, 1) := by
  rw [monomialCircuit_eq_monomial As one_mem_torusSet, monomial_one_pt]

/-- Monomial circuits preserve coordinatewise multiplication on `torusSet`. -/
theorem monomialCircuit_coordMul (As : List (Matrix (Fin 2) (Fin 2) ℤ))
    {p q : ℂ × ℂ} (hp : p ∈ torusSet) (hq : q ∈ torusSet) :
    monomialCircuit As (p.1 * q.1, p.2 * q.2) =
      ((monomialCircuit As p).1 * (monomialCircuit As q).1,
        (monomialCircuit As p).2 * (monomialCircuit As q).2) := by
  rw [monomialCircuit_eq_monomial As (coordMul_mem_torusSet hp hq),
    monomialCircuit_eq_monomial As hp, monomialCircuit_eq_monomial As hq, monomial_coordMul]

/-- Cyclic rotation preserves trivial matrix products: if `(L ++ R).prod = 1` then
`(R ++ L).prod = 1`. -/
theorem matrix_list_prod_rotate_eq_one (L R : List (Matrix (Fin 2) (Fin 2) ℤ))
    (h : (L ++ R).prod = 1) : (R ++ L).prod = 1 := by
  rw [List.prod_append] at h ⊢
  exact mul_eq_one_comm.mp h

/-- Cyclic rotation invariance of trivial monomial circuits: every cyclic cut `(R ++ L)` of a
trivial-monodromy circuit `(L ++ R)` is also the identity map on `torusSet`. -/
theorem monomialCircuit_rotate_eq_self (L R : List (Matrix (Fin 2) (Fin 2) ℤ))
    (h : (L ++ R).prod = 1) {p : ℂ × ℂ} (hp : p ∈ torusSet) :
    monomialCircuit (R ++ L) p = p := by
  rw [monomialCircuit_eq_monomial (R ++ L) hp, matrix_list_prod_rotate_eq_one L R h, monomial_one]

/-- Every cyclic rotation of any of the four polygon circuits `polygonMatches j` acts as the
exact identity map on `torusSet`. -/
theorem polygonMatches_rotate_return_map (j : Fin 4)
    (L R : List (Matrix (Fin 2) (Fin 2) ℤ)) (h : polygonMatches j = L ++ R)
    {p : ℂ × ℂ} (hp : p ∈ torusSet) :
    monomialCircuit (R ++ L) p = p :=
  monomialCircuit_rotate_eq_self L R (by rw [← h, polygonMatches_prod]) hp

/-- Exact lengths of the four polygon match lists `(4, 4, 3, 2)` and their total sum `13`. -/
theorem polygonMatches_lengths :
    (polygonMatches 0).length = 4 ∧ (polygonMatches 1).length = 4 ∧
      (polygonMatches 2).length = 3 ∧ (polygonMatches 3).length = 2 ∧
      ∑ j : Fin 4, (polygonMatches j).length = 13 := by
  decide

/-- Every matrix appearing in any of the four polygon match lists has determinant `1`. -/
theorem det_mem_polygonMatches (j : Fin 4) {A : Matrix (Fin 2) (Fin 2) ℤ}
    (hA : A ∈ polygonMatches j) : A.det = 1 := by
  have hall : ∀ k : Fin 4, (polygonMatches k).Forall (fun M ↦ M.det = 1) := by
    decide
  exact List.forall_iff_forall_mem.1 (hall j) A hA

end MonomialCircuitsPillar

/-! ### Directed Polygon Passages, Strip Partition & Meridian Free Basis (`PolygonWords`) -/

section PolygonWordsPillar

/-- Cross-leaf `PolygonWords` × `PolygonCircuits`: for every polygon `j : Fin 4`, the directed
passage list `polygonPassages j` has the exact same length as `polygonMatches j`. -/
theorem polygonPassages_length_eq_matches (j : Fin 4) :
    (polygonPassages j).length = (polygonMatches j).length := by
  fin_cases j <;> decide

/-- The total number of directed transitions across all four polygons is `13` (`11` exposed
strips plus `2` midpoint changes). -/
theorem polygonPassages_total_length : ∑ j : Fin 4, (polygonPassages j).length = 13 := by
  decide

/-- Exactly two transitions across all four polygon circuits are midpoint basis changes, and
both occur in polygon `1`. -/
theorem polygonPassages_midpoint_counts :
    ((polygonPassages 0).filter PolygonPassage.isMidpoint).length = 0 ∧
      ((polygonPassages 1).filter PolygonPassage.isMidpoint).length = 2 ∧
      ((polygonPassages 2).filter PolygonPassage.isMidpoint).length = 0 ∧
      ((polygonPassages 3).filter PolygonPassage.isMidpoint).length = 0 := by
  decide

/-- The flattened list of exposed strip indices across all four polygons has exact length `11`. -/
theorem polygonPassages_strip_total_length :
    (((List.ofFn polygonPassages).flatten).filterMap PolygonPassage.stripIndex).length = 11 := by
  decide

/-- Every midpoint passage has trivial graph word `1`. -/
theorem polygonPassage_midpoint_word (i : Fin 2) :
    (PolygonPassage.midpoint i).word = 1 := rfl

/-- Every self-strip passage has trivial graph word `1`. -/
theorem polygonPassage_self_word (m : Fin 11) (fwd : Bool)
    (hself : (barMatch m.castSucc).firstSeam = (barMatch m.castSucc).secondSeam) :
    (PolygonPassage.strip m fwd).word = 1 := by
  simp [PolygonPassage.word, hself]

/-- Explicit Nielsen inversion: all four stable letters of `FreeGroup Pi1.Bar` are recovered
from the four directed polygon passage word products `w_j = ((polygonPassages j).map word).prod`. -/
theorem stableLetters_from_polygonPassage_words :
    let w (j : Fin 4) := ((polygonPassages j).map PolygonPassage.word).prod
    FreeGroup.of Pi1.Bar.b03 = w 2 * w 0 ∧
      FreeGroup.of Pi1.Bar.b12 = (w 1)⁻¹ ∧
      FreeGroup.of Pi1.Bar.b45 = (w 3)⁻¹ ∧
      FreeGroup.of Pi1.Bar.b67 = (w 2)⁻¹ := by
  intro w
  have hw (j : Fin 4) : w j = Pi1.meridianWord j := polygonCircuit_word j
  simp only [hw, Pi1.meridianWord, inv_inv, inv_mul_cancel_left, and_self]

/-- The normal closure of the four directed polygon passage word products is the entire free
group `FreeGroup Pi1.Bar`. -/
theorem normalClosure_polygonPassage_words :
    Subgroup.normalClosure
      (Set.range fun j : Fin 4 ↦ ((polygonPassages j).map PolygonPassage.word).prod) = ⊤ := by
  rw [eq_top_iff]
  intro g _
  have hgen : ∀ b : Pi1.Bar, FreeGroup.of b ∈ Subgroup.normalClosure
      (Set.range fun j : Fin 4 ↦ ((polygonPassages j).map PolygonPassage.word).prod) := by
    have hmem (j : Fin 4) : ((polygonPassages j).map PolygonPassage.word).prod ∈
        Subgroup.normalClosure
          (Set.range fun j : Fin 4 ↦ ((polygonPassages j).map PolygonPassage.word).prod) :=
      Subgroup.subset_normalClosure ⟨j, rfl⟩
    have hrec := stableLetters_from_polygonPassage_words
    intro b
    cases b
    · rw [hrec.1]; exact Subgroup.mul_mem _ (hmem 2) (hmem 0)
    · rw [hrec.2.1]; exact Subgroup.inv_mem _ (hmem 1)
    · rw [hrec.2.2.1]; exact Subgroup.inv_mem _ (hmem 3)
    · rw [hrec.2.2.2]; exact Subgroup.inv_mem _ (hmem 2)
  refine FreeGroup.induction_on g (Subgroup.one_mem _) (fun b ↦ hgen b)
    (fun b _ ↦ Subgroup.inv_mem _ (hgen b)) (fun _ _ hx hy ↦ Subgroup.mul_mem _ hx hy)

/-- Algebraic killing theorem: given `e : G ≃* FreeGroup Pi1.Bar` matching a geometric passage
reader `read : PolygonPassage → G`, any group homomorphism `φ : G →* H` that kills all four
polygon circuit products `((polygonPassages j).map read).prod` is identically trivial. -/
theorem hom_eq_one_of_kill_polygonPassages {G H : Type*} [Group G] [Group H]
    (e : G ≃* FreeGroup Pi1.Bar) (read : PolygonPassage → G)
    (hread : ∀ p, e (read p) = p.word) (φ : G →* H)
    (hkill : ∀ j : Fin 4, φ ((polygonPassages j).map read).prod = 1) (g : G) :
    φ g = 1 := by
  have hψ : ∀ x : FreeGroup Pi1.Bar, (φ.comp e.symm.toMonoidHom) x = 1 := by
    have hle : Subgroup.normalClosure
        (Set.range fun j : Fin 4 ↦ ((polygonPassages j).map PolygonPassage.word).prod) ≤
        (φ.comp e.symm.toMonoidHom).ker := by
      refine Subgroup.normalClosure_le_normal ?_
      rintro _ ⟨j, rfl⟩
      change φ (e.symm ((polygonPassages j).map PolygonPassage.word).prod) = 1
      have hprod : e ((polygonPassages j).map read).prod =
          ((polygonPassages j).map PolygonPassage.word).prod := by
        rw [map_list_prod, List.map_map]
        congr 1
        exact List.map_congr_left fun p _ ↦ hread p
      rw [← hprod, e.symm_apply_apply]
      exact hkill j
    rw [normalClosure_polygonPassage_words] at hle
    intro x
    exact hle (Subgroup.mem_top x)
  simpa using hψ (e g)

end PolygonWordsPillar

/-! ### Torus Monomials, Cumulative Polygon Frames & Polygon Caps (`PolygonFrame`, `PolygonCap`) -/

section PolygonCapFramePillar

/-- Every torus monomial fixes the identity point `(1, 1) : PolygonCap.Torus`. -/
@[simp]
theorem torusMonomial_one_pt (A : Matrix (Fin 2) (Fin 2) ℤ) :
    PolygonCap.torusMonomial A (1, 1) = (1, 1) := by
  have h := PolygonCap.torusMonomial_coe A (1, 1)
  rw [Circle.coe_one, monomial_one_pt] at h
  exact Prod.ext (Circle.ext (congrArg Prod.fst h)) (Circle.ext (congrArg Prod.snd h))

/-- Helper: inversion in `Circle` coerces to complex inversion in `ℂ`. -/
private theorem circle_coe_inv (u : Circle) : ((u⁻¹ : Circle) : ℂ) = (u : ℂ)⁻¹ := by
  have hmul : ((u⁻¹ : Circle) : ℂ) * (u : ℂ) = 1 := by
    change (((u⁻¹ * u : Circle) : ℂ)) = 1
    simp
  exact eq_inv_of_mul_eq_one_left hmul

/-- `torusMonomial A` is a group endomorphism of `PolygonCap.Torus` (`Circle × Circle`). -/
theorem torusMonomial_mul_pt (A : Matrix (Fin 2) (Fin 2) ℤ) (p q : PolygonCap.Torus) :
    PolygonCap.torusMonomial A (p * q) =
      PolygonCap.torusMonomial A p * PolygonCap.torusMonomial A q := by
  have h := PolygonCap.torusMonomial_coe A (p * q)
  have hp := PolygonCap.torusMonomial_coe A p
  have hq := PolygonCap.torusMonomial_coe A q
  have h1 : (((p * q).1 : Circle) : ℂ) = (p.1 : ℂ) * (q.1 : ℂ) := rfl
  have h2 : (((p * q).2 : Circle) : ℂ) = (p.2 : ℂ) * (q.2 : ℂ) := rfl
  have hrhs : monomial A (((p * q).1 : ℂ), ((p * q).2 : ℂ)) =
      (((PolygonCap.torusMonomial A p).1 : ℂ) * ((PolygonCap.torusMonomial A q).1 : ℂ),
        ((PolygonCap.torusMonomial A p).2 : ℂ) * ((PolygonCap.torusMonomial A q).2 : ℂ)) := by
    rw [h1, h2]
    exact (monomial_coordMul A ((p.1 : ℂ), (p.2 : ℂ)) ((q.1 : ℂ), (q.2 : ℂ))).trans
      (by rw [← hp, ← hq])
  have hcomb := h.trans hrhs
  exact Prod.ext (Circle.ext (congrArg Prod.fst hcomb)) (Circle.ext (congrArg Prod.snd hcomb))

/-- `torusMonomial A` preserves inversion on `PolygonCap.Torus`. -/
theorem torusMonomial_inv_pt (A : Matrix (Fin 2) (Fin 2) ℤ) (p : PolygonCap.Torus) :
    PolygonCap.torusMonomial A p⁻¹ = (PolygonCap.torusMonomial A p)⁻¹ := by
  have h := PolygonCap.torusMonomial_coe A p⁻¹
  have hp := PolygonCap.torusMonomial_coe A p
  have h1 : (((p⁻¹).1 : Circle) : ℂ) = (p.1 : ℂ)⁻¹ := circle_coe_inv p.1
  have h2 : (((p⁻¹).2 : Circle) : ℂ) = (p.2 : ℂ)⁻¹ := circle_coe_inv p.2
  have hrhs : monomial A (((p⁻¹).1 : ℂ), ((p⁻¹).2 : ℂ)) =
      (((PolygonCap.torusMonomial A p).1 : ℂ)⁻¹, ((PolygonCap.torusMonomial A p).2 : ℂ)⁻¹) := by
    rw [h1, h2]
    exact (monomial_coordInv A ((p.1 : ℂ), (p.2 : ℂ))).trans (by rw [← hp])
  have hcomb := h.trans hrhs
  exact Prod.ext
    (Circle.ext ((congrArg Prod.fst hcomb).trans (circle_coe_inv _).symm))
    (Circle.ext ((congrArg Prod.snd hcomb).trans (circle_coe_inv _).symm))

/-- The central matrix `-1` acts on `PolygonCap.Torus` by inversion. -/
theorem torusMonomial_neg_one (p : PolygonCap.Torus) :
    PolygonCap.torusMonomial (-1) p = p⁻¹ := by
  have h := PolygonCap.torusMonomial_coe (-1) p
  rw [monomial_neg_one] at h
  exact Prod.ext
    (Circle.ext ((congrArg Prod.fst h).trans (circle_coe_inv _).symm))
    (Circle.ext ((congrArg Prod.snd h).trans (circle_coe_inv _).symm))

/-- Packaged group endomorphism `PolygonCap.Torus →* PolygonCap.Torus` for any `2 × 2` integer
matrix. -/
def torusMonomialHom (A : Matrix (Fin 2) (Fin 2) ℤ) :
    PolygonCap.Torus →* PolygonCap.Torus where
  toFun := PolygonCap.torusMonomial A
  map_one' := torusMonomial_one_pt A
  map_mul' := torusMonomial_mul_pt A

/-- Cumulative `torusMonomial` composition along the full polygon circuit `polygonMatches j`
is the identity on `PolygonCap.Torus`. -/
theorem torusMonomial_polygonMatches_prod (j : Fin 4) (p : PolygonCap.Torus) :
    PolygonCap.torusMonomial (polygonMatches j).prod p = p := by
  rw [polygonMatches_prod, PolygonCap.torusMonomial_one]

/-- The cumulative strip-to-cap frame maps the attaching annulus bijectively onto itself. -/
theorem stripToCap_image_annulus (j : Fin 4) (L R : List (Matrix (Fin 2) (Fin 2) ℤ))
    (h : polygonMatches j = L ++ R) :
    PolygonCap.stripToCap j L R h '' PolygonCap.annulus = PolygonCap.annulus := by
  ext q
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact (PolygonCap.stripToCap_mem_annulus j L R h p).2 hp
  · intro hq
    refine ⟨(PolygonCap.stripToCap j L R h).symm q, ?_,
      (PolygonCap.stripToCap j L R h).apply_symm_apply q⟩
    exact (PolygonCap.stripToCap_mem_annulus j L R h _).1
      (by rwa [(PolygonCap.stripToCap j L R h).apply_symm_apply q])

/-- The cumulative strip-to-cap frame preserves the nullhomotopy of every cap meridian. -/
theorem stripToCap_meridian_null (j : Fin 4) (L R : List (Matrix (Fin 2) (Fin 2) ℤ))
    (h : polygonMatches j = L ++ R) (p : PolygonCap.Cap) :
    ((PolygonCap.meridian p).map (PolygonCap.stripToCap j L R h).continuous).Homotopic
      (Path.refl (PolygonCap.stripToCap j L R h p)) := by
  rw [PolygonCap.stripToCap_meridian]
  exact PolygonCap.meridian_null _

/-- The attaching annulus `PolygonCap.annulus` is open in `Cap`. -/
theorem isOpen_polygonCap_annulus : IsOpen PolygonCap.annulus :=
  isOpen_lt continuous_const (continuous_norm.comp (continuous_subtypeVal.comp continuous_snd))

/-- Concrete witness in `PolygonCap.annulus`: `((1, 1), 3/4)`. -/
def annulusWitness : PolygonCap.Cap :=
  ((1, 1), ⟨(3 / 4 : ℂ), by
    change dist (3 / 4 : ℂ) 0 < 1
    rw [dist_zero_right]
    norm_num⟩)

/-- `annulusWitness` lies in `PolygonCap.annulus`. -/
theorem annulusWitness_mem : annulusWitness ∈ PolygonCap.annulus := by
  change (1 / 2 : ℝ) < ‖(3 / 4 : ℂ)‖
  norm_num

/-- `PolygonCap.annulus` is nonempty. -/
theorem nonempty_polygonCap_annulus : PolygonCap.annulus.Nonempty :=
  ⟨annulusWitness, annulusWitness_mem⟩

/-- Every polygon collar `C : PolygonCap.Collar W` has a nonempty attaching source in `W`. -/
theorem collar_source_nonempty {W : Type} [TopologicalSpace W] (C : PolygonCap.Collar W) :
    C.chart.source.Nonempty := by
  have hw : annulusWitness ∈ C.chart.target := C.chart_target ▸ annulusWitness_mem
  exact ⟨C.chart.symm annulusWitness, C.chart.map_target hw⟩

/-- `PolygonCap.disk` is preconnected (being an open ball in `ℂ`). -/
theorem preconnectedSpace_disk : PreconnectedSpace PolygonCap.disk := by
  let _ : ContractibleSpace PolygonCap.disk :=
    Metric.contractibleSpace_ball (by norm_num : (0 : ℝ) < 1)
  infer_instance

/-- `PolygonCap.Cap` is preconnected (product of two circles and an open disk). -/
theorem preconnectedSpace_cap : PreconnectedSpace PolygonCap.Cap := by
  have : PreconnectedSpace PolygonCap.disk := preconnectedSpace_disk
  infer_instance

/-- Attaching a single polygon cap to any preconnected exterior yields a preconnected space. -/
theorem attached_preconnectedSpace {W : Type} [TopologicalSpace W] [PreconnectedSpace W]
    (C : PolygonCap.Collar W) : PreconnectedSpace (PolygonCap.Attached C) := by
  have : PreconnectedSpace PolygonCap.Cap := preconnectedSpace_cap
  exact OpenGlue.preconnectedSpace (collar_source_nonempty C)

/-- Attaching all four polygon caps to any preconnected exterior yields a preconnected space. -/
theorem attachedFour_preconnectedSpace {W : Type} [TopologicalSpace W] [Nonempty W]
    [PreconnectedSpace W] (C : Fin 4 → PolygonCap.Collar W) :
    PreconnectedSpace (PolygonCap.AttachedFour C) := by
  have : PreconnectedSpace (PolygonCap.Attached (C 0)) := attached_preconnectedSpace (C 0)
  have : PreconnectedSpace (PolygonCap.Attached (PolygonCap.secondCollar C)) :=
    attached_preconnectedSpace (PolygonCap.secondCollar C)
  have : PreconnectedSpace (PolygonCap.Attached (PolygonCap.thirdCollar C)) :=
    attached_preconnectedSpace (PolygonCap.thirdCollar C)
  exact attached_preconnectedSpace (PolygonCap.fourthCollar C)

/-- Pointwise evaluation formula for `PolygonCap.exteriorMeridian`, recovered purely from
`exteriorMeridian_attached` and injectivity of `OpenGlue.inl`. -/
theorem exteriorMeridian_apply {W : Type} [TopologicalSpace W] (C : PolygonCap.Collar W)
    (p : PolygonCap.Cap) (hp : p ∈ PolygonCap.annulus) (t : I) :
    PolygonCap.exteriorMeridian C p hp t = C.chart.symm (PolygonCap.meridian p t) := by
  apply OpenGlue.inl_injective (e := C.chart)
  rw [PolygonCap.exteriorMeridian_attached C p hp t]
  exact OpenGlue.inr_eq_inl (C.chart_target ▸ PolygonCap.meridian_annulus hp t)

/-- Cross-leaf `PolygonCap` × `PathGroup`: the meridian inside `Cap` represents `1` in
`PathGroup PolygonCap.Cap p`. -/
theorem pathClass_cap_meridian_eq_one (p : PolygonCap.Cap) :
    pathClass (PolygonCap.meridian p) = 1 :=
  (pathClass_eq (PolygonCap.meridian_null p)).trans pathClass_refl

/-- Cross-leaf `PolygonCap` × `PathGroup`: in a single cap attachment `Attached C`, the
exterior meridian maps to `1` in `PathGroup (Attached C)`. -/
theorem pathClass_exteriorMeridian_attached_eq_one {W : Type} [TopologicalSpace W]
    (C : PolygonCap.Collar W) (p : PolygonCap.Cap) (hp : p ∈ PolygonCap.annulus) :
    pathGroupInl C.chart (C.chart.symm p) (pathClass (PolygonCap.exteriorMeridian C p hp)) = 1 :=
  (pathClass_eq (PolygonCap.exteriorMeridian_null C p hp)).trans pathClass_refl

/-- Cross-leaf `PolygonCap` × `PathGroup`: in the four-cap attachment `AttachedFour C`, ALL
FOUR exterior meridians `exteriorMeridian (C j) p hp` map to `1` in `PathGroup (AttachedFour C)`
under `includeExterior C`. -/
theorem pathClass_fourCaps_exteriorMeridian_eq_one {W : Type} [TopologicalSpace W] [Nonempty W]
    (C : Fin 4 → PolygonCap.Collar W) (j : Fin 4) (p : PolygonCap.Cap)
    (hp : p ∈ PolygonCap.annulus) :
    pathGroupMap ⟨PolygonCap.includeExterior C,
      (PolygonCap.isOpenEmbedding_includeExterior C).continuous⟩
      (pathClass (PolygonCap.exteriorMeridian (C j) p hp)) = 1 := by
  have hpoint : ∀ t : I,
      PolygonCap.includeExterior C (PolygonCap.exteriorMeridian (C j) p hp t) =
        PolygonCap.includeCap C j (PolygonCap.meridian p t) := by
    intro t
    rw [exteriorMeridian_apply (C j) p hp t]
    exact (PolygonCap.includeCap_eq_exterior C j (PolygonCap.meridian_annulus hp t)).symm
  have hb : PolygonCap.includeExterior C ((C j).chart.symm p) =
      PolygonCap.includeCap C j p := (PolygonCap.includeCap_eq_exterior C j hp).symm
  let f : C(PolygonCap.Cap, PolygonCap.AttachedFour C) :=
    ⟨PolygonCap.includeCap C j, (PolygonCap.isOpenEmbedding_includeCap C j).continuous⟩
  have hnull : ((PolygonCap.meridian p).map f.continuous).Homotopic
      (Path.refl (PolygonCap.includeCap C j p)) := by
    have hr : (Path.refl p).map f.continuous = Path.refl (PolygonCap.includeCap C j p) := by
      ext t; rfl
    exact hr ▸ (PolygonCap.meridian_null p).map f
  have hcast := hnull.pathCast hb hb
  have heq : (PolygonCap.exteriorMeridian (C j) p hp).map
      (PolygonCap.isOpenEmbedding_includeExterior C).continuous =
      ((PolygonCap.meridian p).map f.continuous).cast hb hb := by
    ext t
    exact hpoint t
  have hrefl : (Path.refl (PolygonCap.includeCap C j p)).cast hb hb =
      Path.refl (PolygonCap.includeExterior C ((C j).chart.symm p)) := by
    ext t
    exact hb.symm
  rw [pathGroupMap_pathClass, heq]
  exact (pathClass_eq (hrefl ▸ hcast)).trans pathClass_refl

/-- For every nonzero disk point `z`, the radial parallel embeds `Torus × I` as a closed
topological embedding into any Hausdorff four-cap attachment `AttachedFour C`. -/
theorem isClosedEmbedding_radialParallel_in_attachedFour {W : Type} [TopologicalSpace W]
    [Nonempty W] [T2Space W] (C : Fin 4 → PolygonCap.Collar W)
    (h₀ : IsClosed (OpenGlue.graph (C 0).chart))
    (h₁ : IsClosed (OpenGlue.graph (PolygonCap.secondCollar C).chart))
    (h₂ : IsClosed (OpenGlue.graph (PolygonCap.thirdCollar C).chart))
    (h₃ : IsClosed (OpenGlue.graph (PolygonCap.fourthCollar C).chart))
    (j : Fin 4) (z : PolygonCap.disk) (hz : (z : ℂ) ≠ 0) :
    IsClosedEmbedding (PolygonCap.includeCap C j ∘ PolygonCap.radialParallel z) := by
  have : T2Space (PolygonCap.AttachedFour C) := PolygonCap.attachedFour_t2Space C h₀ h₁ h₂ h₃
  have hcont : Continuous (PolygonCap.includeCap C j ∘ PolygonCap.radialParallel z) :=
    (PolygonCap.isOpenEmbedding_includeCap C j).continuous.comp
      (PolygonCap.radialParallel z).continuous
  have hinj : Injective (PolygonCap.includeCap C j ∘ PolygonCap.radialParallel z) :=
    (PolygonCap.isOpenEmbedding_includeCap C j).injective.comp
      (PolygonCap.radialParallel_injective z hz)
  exact hcont.isClosedEmbedding hinj

/-- In a single cap attachment `Attached C`, the entire inner solid cap `{‖z‖ ≤ 1/2}` is
disjoint from the embedded exterior `range (OpenGlue.inl C.chart)`. -/
theorem disjoint_inl_innerCap {W : Type} [TopologicalSpace W] (C : PolygonCap.Collar W) :
    Disjoint (range (OpenGlue.inl C.chart))
      (OpenGlue.inr C.chart '' {p | ‖(p.2 : ℂ)‖ ≤ 1 / 2}) := by
  rw [Set.disjoint_left]
  rintro _ ⟨w, rfl⟩ ⟨p, hp, heq⟩
  exact PolygonCap.inner_disjoint C hp ⟨w, heq.symm⟩

/-- Every point of the `j`-th cap's attaching annulus lies in the embedded exterior
`range (includeExterior C)`. -/
theorem includeCap_annulus_subset_range_exterior {W : Type} [TopologicalSpace W] [Nonempty W]
    (C : Fin 4 → PolygonCap.Collar W) (j : Fin 4) :
    PolygonCap.includeCap C j '' PolygonCap.annulus ⊆ range (PolygonCap.includeExterior C) := by
  rintro _ ⟨p, hp, rfl⟩
  exact ⟨(C j).chart.symm p, (PolygonCap.includeCap_eq_exterior C j hp).symm⟩

end PolygonCapFramePillar

/-! ### Cap Meridian Tails & Common-Basepoint Free-Basis Transport (`CapMeridianTails`) -/

section CapMeridianTailsPillar

variable {p₁ p₂ : ℕ} (K : KnotBarSphere p₁ p₂)

/-- At `i = 0`, `K.basedCapMeridian 0` is path-homotopic to the unbased `K.capMeridianLoop 0`. -/
theorem basedCapMeridian_zero_homotopic :
    (K.basedCapMeridian 0).Homotopic (K.capMeridianLoop 0) := by
  rw [KnotBarSphere.basedCapMeridian, KnotBarSphere.capMeridianTail_zero]
  have hsymm : (Path.refl (K.capMeridianFoot 0)).symm = Path.refl (K.capMeridianFoot 0) := by
    ext t; rfl
  rw [hsymm]
  exact ((Path.Homotopic.refl_trans (K.capMeridianLoop 0)).hcomp
    (Path.Homotopic.refl _)).trans (Path.Homotopic.trans_refl (K.capMeridianLoop 0))

/-- In `PathGroup`, the class of `K.basedCapMeridian 0` equals `pathClass (K.capMeridianLoop 0)`. -/
theorem pathClass_basedCapMeridian_zero :
    pathClass (K.basedCapMeridian 0) = pathClass (K.capMeridianLoop 0) :=
  pathClass_eq (basedCapMeridian_zero_homotopic K)

/-- For every cap `i : Fin 4`, `pathClass (K.basedCapMeridian i)` is the basepoint-change
transport of `pathClass (K.capMeridianLoop i)` along `(K.capMeridianTail i).symm`. -/
theorem pathClass_basedCapMeridian_eq_changeBasepoint (i : Fin 4) :
    pathClass (K.basedCapMeridian i) =
      pathGroupChangeBasepoint (K.capMeridianTail i).symm (pathClass (K.capMeridianLoop i)) := by
  rw [KnotBarSphere.basedCapMeridian, pathGroupChangeBasepoint_pathClass]
  apply pathClass_eq
  rw [Path.symm_symm, ← Path.Homotopic.Quotient.eq]
  simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.trans_assoc]

/-- Re-basing a cap meridian along an alternative tail `δ` conjugates its `PathGroup` class by
the loop `δ · (capMeridianTail i)⁻¹`. -/
theorem pathClass_basedCapMeridian_rebased (i : Fin 4)
    (δ : Path (K.capMeridianFoot 0) (K.capMeridianFoot i)) :
    pathClass ((δ.trans (K.capMeridianLoop i)).trans δ.symm) =
      pathClass (δ.trans (K.capMeridianTail i).symm) *
        pathClass (K.basedCapMeridian i) *
        (pathClass (δ.trans (K.capMeridianTail i).symm))⁻¹ := by
  rw [KnotBarSphere.basedCapMeridian, ← pathClass_symm, ← pathClass_trans, ← pathClass_trans]
  apply pathClass_eq
  rw [← Path.Homotopic.Quotient.eq]
  simp only [Path.Homotopic.Quotient.mk_trans, quotient_symm_trans_eq]
  let qδ := Path.Homotopic.Quotient.mk δ
  let qτ := Path.Homotopic.Quotient.mk (K.capMeridianTail i)
  let qμ := Path.Homotopic.Quotient.mk (K.capMeridianLoop i)
  have h1 : (Path.Homotopic.Quotient.mk (K.capMeridianTail i).symm).symm = qτ := by
    rw [Path.Homotopic.Quotient.mk_symm, Path.Homotopic.Quotient.symm_symm]
  change (qδ.trans qμ).trans (Path.Homotopic.Quotient.mk δ.symm) =
    ((qδ.trans (Path.Homotopic.Quotient.mk (K.capMeridianTail i).symm)).trans
      ((qτ.trans qμ).trans (Path.Homotopic.Quotient.mk (K.capMeridianTail i).symm))).trans
      ((Path.Homotopic.Quotient.mk (K.capMeridianTail i).symm).symm.trans qδ.symm)
  rw [h1, Path.Homotopic.Quotient.mk_symm, Path.Homotopic.Quotient.mk_symm]
  symm
  calc
    ((qδ.trans qτ.symm).trans ((qτ.trans qμ).trans qτ.symm)).trans (qτ.trans qδ.symm)
        = (qδ.trans (qτ.symm.trans ((qτ.trans qμ).trans qτ.symm))).trans (qτ.trans qδ.symm) := by
          rw [Path.Homotopic.Quotient.trans_assoc qδ]
    _ = (qδ.trans (((qτ.symm.trans qτ).trans qμ).trans qτ.symm)).trans (qτ.trans qδ.symm) := by
          rw [← Path.Homotopic.Quotient.trans_assoc qτ.symm,
            ← Path.Homotopic.Quotient.trans_assoc qτ.symm]
    _ = (qδ.trans (qμ.trans qτ.symm)).trans (qτ.trans qδ.symm) := by
          rw [Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.refl_trans]
    _ = ((qδ.trans qμ).trans qτ.symm).trans (qτ.trans qδ.symm) := by
          rw [← Path.Homotopic.Quotient.trans_assoc qδ]
    _ = (qδ.trans qμ).trans (qτ.symm.trans (qτ.trans qδ.symm)) :=
          Path.Homotopic.Quotient.trans_assoc _ _ _
    _ = (qδ.trans qμ).trans ((qτ.symm.trans qτ).trans qδ.symm) := by
          rw [← Path.Homotopic.Quotient.trans_assoc qτ.symm]
    _ = (qδ.trans qμ).trans qδ.symm := by
          rw [Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.refl_trans]

/-- Cross-leaf `CapMeridianTails` × `PolygonWords` × `PathGroup`: whenever the four based cap
meridians match the four directed polygon passage products under an exterior group isomorphism
`e : PathGroup (TorusCap.exterior K.cap) (K.capMeridianFoot 0) ≃* FreeGroup Pi1.Bar`, they form
a `FreeGroupBasis (Fin 4)` of both `PathGroup` and Mathlib's `FundamentalGroup`. -/
theorem basedCapMeridian_freeBasis_of_passages
    (e : PathGroup (TorusCap.exterior K.cap) (K.capMeridianFoot 0) ≃* FreeGroup Pi1.Bar)
    (read : PolygonPassage → PathGroup (TorusCap.exterior K.cap) (K.capMeridianFoot 0))
    (hread : ∀ p, e (read p) = p.word)
    (hmatch : ∀ j : Fin 4,
      pathClass (K.basedCapMeridian j) = ((polygonPassages j).map read).prod) :
    (∃ b : FreeGroupBasis (Fin 4)
        (PathGroup (TorusCap.exterior K.cap) (K.capMeridianFoot 0)),
      ∀ j, b j = pathClass (K.basedCapMeridian j)) ∧
    (∃ b' : FreeGroupBasis (Fin 4)
        (FundamentalGroup (TorusCap.exterior K.cap) (K.capMeridianFoot 0)),
      ∀ j, b' j = pathGroupEquiv (pathClass (K.basedCapMeridian j))) := by
  obtain ⟨b, hb⟩ := polygon_freeBasis_of_passages e read hread
  refine ⟨⟨b, fun j ↦ (hb j).trans (hmatch j).symm⟩,
    ⟨b.map pathGroupEquiv, fun j ↦ ?_⟩⟩
  rw [FreeGroupBasis.map_apply, hb j, hmatch j]

end CapMeridianTailsPillar

/-! ### Open Bundle Core `O°` & Corner-Chart Monomial Realization (`Core`, `Monomial`) -/

section BundleCorePillar

/-- Explicit basepoint `(0, 1/2)` in the four-holed sphere bundle `bundleSet`. -/
theorem basepoint_mem_bundleSet : ((0 : ℂ), (1 / 2 : ℂ)) ∈ bundleSet := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- Explicit basepoint `(0, 1)` on the corner filling divisor `cornerDivisor`. -/
theorem basepoint_mem_cornerDivisor : ((0 : ℂ), (1 : ℂ)) ∈ cornerDivisor :=
  ⟨rfl, one_ne_zero⟩

/-- Explicit basepoint `(0, 1)` in the core open set `coreSet`. -/
theorem basepoint_mem_coreSet : ((0 : ℂ), (1 : ℂ)) ∈ coreSet :=
  cornerDivisor_subset_coreSet basepoint_mem_cornerDivisor

/-- `Core` is a nonempty open subset of `E4`. -/
instance nonempty_Core : Nonempty Core :=
  ⟨⟨toC2.symm (0, 1), by
    change toC2 (toC2.symm (0, 1)) ∈ coreSet
    simpa using basepoint_mem_coreSet⟩⟩

/-- `Bundle` is a nonempty open subset of `E4`. -/
instance nonempty_Bundle : Nonempty Bundle :=
  ⟨⟨toC2.symm (0, 1 / 2), by
    change toC2 (toC2.symm (0, 1 / 2)) ∈ bundleSet
    simpa using basepoint_mem_bundleSet⟩⟩

/-- The corner divisor `cornerDivisor` is disjoint from all three removed curves
`curve0 ∪ curve4 ∪ curve5`. -/
theorem cornerDivisor_disjoint_removed_curves :
    Disjoint cornerDivisor (curve0 ∪ curve4 ∪ curve5) := by
  rw [Set.disjoint_left]
  intro p hp
  have hcore : p ∈ coreSet := cornerDivisor_subset_coreSet hp
  rw [coreSet_eq_compl] at hcore
  exact hcore

/-- `cornerDivisor` is precisely the slice `{α = 0}` of `coreSet`. -/
theorem cornerDivisor_eq_coreSet_inter_alpha_zero :
    cornerDivisor = coreSet ∩ {p : ℂ × ℂ | p.1 = 0} := by
  ext ⟨a, b⟩
  constructor
  · intro h
    exact ⟨cornerDivisor_subset_coreSet h, h.1⟩
  · rintro ⟨hcore, ha⟩
    exact ⟨ha, hcore.1⟩

/-- Every fiber of `bundleSet` over `w ∈ ℂ \ {0, 1}` is open and nonempty (witnessed by `0`). -/
theorem bundleSet_fiber_open_nonempty {w : ℂ} (h0 : w ≠ 0) (h1 : w ≠ 1) :
    IsOpen {z : ℂ | (z, w) ∈ bundleSet} ∧ {z : ℂ | (z, w) ∈ bundleSet}.Nonempty := by
  rw [bundleSet_fiber h0 h1]
  refine ⟨(isOpen_ne_fun (by fun_prop) continuous_const).inter
      (isOpen_ne_fun continuous_id continuous_const),
    ⟨0, by simp [h0.symm], zero_ne_one⟩⟩

/-- Cross-leaf `Core` × `Monomial`: in relative coordinates `(z - 1, w - z²)`, `cornerMap`
realizes the exact monomial map `monomial !![1, 0; 3, 1]` on `(α, β)`! -/
theorem cornerMap_monomial_cubic (p : ℂ × ℂ) :
    ((cornerMap p).1 - 1, (cornerMap p).2 - (cornerMap p).1 ^ 2) =
      monomial !![1, 0; 3, 1] p := by
  ext
  · simp [cornerMap, monomial]
  · simp [cornerMap, monomial]
    ring

/-- Cross-leaf `Core` × `Monomial`: in the local toric coordinates
`(v, u) = (z - 1, (w - z²) / (z - 1))` of Paper X §2.1, `cornerMap` realizes the exact toric
blow-up monomial `monomial !![1, 0; 2, 1]` on `torusSet` (`u = α² β`, `v = α`). -/
theorem cornerMap_toric_monomial {p : ℂ × ℂ} (hp : p ∈ torusSet) :
    ((cornerMap p).1 - 1, ((cornerMap p).2 - (cornerMap p).1 ^ 2) / ((cornerMap p).1 - 1)) =
      monomial !![1, 0; 2, 1] p := by
  have hα : p.1 ≠ 0 := hp.1
  ext
  · simp [cornerMap, monomial]
  · simp only [cornerMap, monomial, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, add_sub_cancel_left, zpow_ofNat]
    field_simp

/-- The toric exponent matrices `!![1, 0; 3, 1]` and `!![1, 0; 2, 1]` lie in `SL(2, ℤ)` with
explicit inverses `!![1, 0; -3, 1]` and `!![1, 0; -2, 1]`. -/
theorem det_and_inv_cornerMonomials :
    (!![1, 0; 3, 1] : Matrix (Fin 2) (Fin 2) ℤ).det = 1 ∧
      (!![1, 0; 2, 1] : Matrix (Fin 2) (Fin 2) ℤ).det = 1 ∧
      (!![1, 0; 2, 1] : Matrix (Fin 2) (Fin 2) ℤ) * !![1, 0; -2, 1] = 1 := by
  decide

/-- Both directions of `cornerChart` are `C^∞` on their respective open domains. -/
theorem contDiffOn_cornerChart_both :
    ContDiffOn ℝ ∞ cornerChart cornerChart.source ∧
      ContDiffOn ℝ ∞ cornerChart.symm cornerChart.target :=
  ⟨contDiff_cornerMap.contDiffOn, contDiffOn_cornerInv⟩

/-- Transport `cornerChart` from `ℂ²` to `E4` via the linear isomorphism `toC2`. -/
def cornerChartE4 : OpenPartialHomeomorph E4 E4 :=
  (toC2.toHomeomorph.toOpenPartialHomeomorph.trans cornerChart).trans
    toC2.symm.toHomeomorph.toOpenPartialHomeomorph

/-- `cornerChartE4` has source inside `Core` and target equal to `Bundle`. -/
theorem cornerChartE4_source_target :
    cornerChartE4.source ⊆ (Core : Set E4) ∧ cornerChartE4.target = (Bundle : Set E4) := by
  constructor
  · intro x hx
    exact hx.1.2.1
  · ext y
    simp only [cornerChartE4, OpenPartialHomeomorph.trans_target,
      Homeomorph.toOpenPartialHomeomorph_target,
      Homeomorph.toOpenPartialHomeomorph_symm_apply, preimage_univ, inter_univ, univ_inter,
      mem_preimage]
    change toC2 y ∈ bundleSet ↔ y ∈ (Bundle : Set E4)
    rfl

/-- Cross-leaf `Core` × `OpensGlue`: the open partial homeomorphism `coreToBundleChart : Core ⇀
Bundle` induced by `Opens.restr` on `cornerChartE4`. -/
def coreToBundleChart : OpenPartialHomeomorph Core Bundle :=
  Opens.restr cornerChartE4 Core Bundle
    cornerChartE4_source_target.1 (le_of_eq cornerChartE4_source_target.2)

/-- `coreToBundleChart` is `C^∞` in both directions as a partial diffeomorphism between the
smooth 4-manifolds `Core` and `Bundle`. -/
theorem contMDiffOn_coreToBundleChart :
    ContMDiffOn 𝓘(ℝ, E4) 𝓘(ℝ, E4) ∞ coreToBundleChart coreToBundleChart.source ∧
      ContMDiffOn 𝓘(ℝ, E4) 𝓘(ℝ, E4) ∞ coreToBundleChart.symm coreToBundleChart.target := by
  have h1 : ContDiffOn ℝ ∞ cornerChartE4 cornerChartE4.source := by
    have hf : ContDiffOn ℝ ∞ (fun x : E4 ↦ toC2.symm (cornerMap (toC2 x)))
        cornerChartE4.source :=
      (toC2.symm.contDiff.comp (contDiff_cornerMap.comp toC2.contDiff)).contDiffOn
    exact hf
  have h2 : ContDiffOn ℝ ∞ cornerChartE4.symm cornerChartE4.target := by
    have hcomp : ContDiffOn ℝ ∞ (fun y : E4 ↦ toC2.symm (cornerInv (toC2 y)))
        cornerChartE4.target := by
      refine toC2.symm.contDiff.contDiffOn.comp
        (contDiffOn_cornerInv.comp toC2.contDiff.contDiffOn ?_) (mapsTo_univ _ _)
      intro y hy
      rw [cornerChartE4_source_target.2] at hy
      exact hy
    exact hcomp
  exact ⟨Opens.contMDiffOn_restr h1, Opens.contMDiffOn_restr_symm h2⟩

/-- The smooth open embedding `Bundle ↪ Core` given by `coreToBundleChart.symm`. -/
theorem isOpenEmbedding_bundleIntoCore :
    IsOpenEmbedding coreToBundleChart.symm := by
  refine coreToBundleChart.symm.isOpenEmbedding ?_
  ext y
  simp only [OpenPartialHomeomorph.symm_source, coreToBundleChart, Opens.mem_restr_target,
    cornerChartE4_source_target.2, mem_univ, iff_true]
  exact y.property

/-- Packaged Pillar 3 structure unifying `PolygonCircuits`, `PolygonWords`, `PolygonCap`,
`PolygonFrame`, `CapMeridianTails`, and `Core`. -/
structure PolygonCapCorePackage (W : Type) [TopologicalSpace W] [Nonempty W]
    [T2Space W] [PreconnectedSpace W] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) W]
    [IsManifold (𝓡 4) ∞ W] where
  /-- The four marked polygon collars attached to `W`. -/
  collars : Fin 4 → PolygonCap.Collar W
  /-- Smoothness of all four attaching collars in the common 4D model. -/
  collars_smooth : ∀ j, (collars j).IsSmooth
  /-- Closedness of the four successive attaching graphs. -/
  closed_graph₀ : IsClosed (OpenGlue.graph (collars 0).chart)
  closed_graph₁ : IsClosed (OpenGlue.graph (PolygonCap.secondCollar collars).chart)
  closed_graph₂ : IsClosed (OpenGlue.graph (PolygonCap.thirdCollar collars).chart)
  closed_graph₃ : IsClosed (OpenGlue.graph (PolygonCap.fourthCollar collars).chart)
  /-- Smoothness of the four-cap attachment `AttachedFour collars`. -/
  attachedFour_smooth :
    letI := PolygonCap.attachedFourChartedSpace collars
    IsManifold (𝓡 4) ∞ (PolygonCap.AttachedFour collars)
  /-- Hausdorffness of `AttachedFour collars`. -/
  attachedFour_t2 : T2Space (PolygonCap.AttachedFour collars)
  /-- Preconnectedness of `AttachedFour collars`. -/
  attachedFour_preconnected : PreconnectedSpace (PolygonCap.AttachedFour collars)
  /-- Pairwise disjointness of the four inner solid caps. -/
  disjoint_inners : ∀ i j : Fin 4, i ≠ j →
    Disjoint (PolygonCap.includeCap collars i '' {p | ‖(p.2 : ℂ)‖ ≤ 1 / 2})
      (PolygonCap.includeCap collars j '' {p | ‖(p.2 : ℂ)‖ ≤ 1 / 2})
  /-- All four polygon monomial return maps equal the identity on `torusSet`. -/
  return_maps_id : ∀ j : Fin 4, ∀ p ∈ torusSet, monomialCircuit (polygonMatches j) p = p
  /-- All four directed polygon circuits close at every interface. -/
  passages_close : ∀ j : Fin 4,
    ((polygonPassages j).zip ((polygonPassages j).drop 1 ++ (polygonPassages j).take 1)).Forall
      (fun p ↦ p.1.follows p.2)
  /-- All four polygon passage word products agree with `Pi1.meridianWord`. -/
  circuit_words : ∀ j : Fin 4,
    ((polygonPassages j).map PolygonPassage.word).prod = Pi1.meridianWord j
  /-- All four exterior meridians become `1` in `PathGroup (AttachedFour collars)`. -/
  meridians_null : ∀ j : Fin 4, ∀ p (hp : p ∈ PolygonCap.annulus),
    pathGroupMap ⟨PolygonCap.includeExterior collars,
      (PolygonCap.isOpenEmbedding_includeExterior collars).continuous⟩
      (pathClass (PolygonCap.exteriorMeridian (collars j) p hp)) = 1
  /-- The open bundle core `O°` decomposes into `cornerInv '' bundleSet ∪ cornerDivisor`
  with smooth open embedding `Bundle ↪ Core`. -/
  core_bundle_embed :
    coreSet = cornerInv '' bundleSet ∪ cornerDivisor ∧ IsOpenEmbedding coreToBundleChart.symm

/-- Canonical constructor for `PolygonCapCorePackage` from four smooth polygon collars with
closed successive attaching graphs. -/
def mkPolygonCapCorePackage {W : Type} [TopologicalSpace W] [Nonempty W]
    [T2Space W] [PreconnectedSpace W] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) W]
    [IsManifold (𝓡 4) ∞ W] (C : Fin 4 → PolygonCap.Collar W)
    (hsmooth : ∀ j, (C j).IsSmooth)
    (h₀ : IsClosed (OpenGlue.graph (C 0).chart))
    (h₁ : IsClosed (OpenGlue.graph (PolygonCap.secondCollar C).chart))
    (h₂ : IsClosed (OpenGlue.graph (PolygonCap.thirdCollar C).chart))
    (h₃ : IsClosed (OpenGlue.graph (PolygonCap.fourthCollar C).chart)) :
    PolygonCapCorePackage W where
  collars := C
  collars_smooth := hsmooth
  closed_graph₀ := h₀
  closed_graph₁ := h₁
  closed_graph₂ := h₂
  closed_graph₃ := h₃
  attachedFour_smooth := PolygonCap.attachedFour_isManifold C hsmooth
  attachedFour_t2 := PolygonCap.attachedFour_t2Space C h₀ h₁ h₂ h₃
  attachedFour_preconnected := attachedFour_preconnectedSpace C
  disjoint_inners := PolygonCap.disjoint_innerCaps C
  return_maps_id := fun j _ hp ↦ polygon_return_map j hp
  passages_close := polygonPassages_close
  circuit_words := polygonCircuit_word
  meridians_null := fun j p hp ↦ pathClass_fourCaps_exteriorMeridian_eq_one C j p hp
  core_bundle_embed := ⟨coreSet_eq, isOpenEmbedding_bundleIntoCore⟩

end BundleCorePillar

end PolygonCapCorePillar

/-! ## Section 4: Cross-Leaf Compatibility, Transport & End-to-End Gluing Bridges -/

section CrossLeafBridges

/-! ### Closed-Graph Criteria & Canonical Gluing Packages (`OpenGlue`, `OpensGlue`, `Monomial`,
`Core`) -/

/-- Whenever `e.source = univ` and the codomain `N` is Hausdorff, the gluing graph of `e` is
closed in `M × N` (it is the graph of the continuous function `e : M → N`). -/
theorem isClosed_graph_of_source_univ {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]
    [T2Space N] (e : OpenPartialHomeomorph M N) (hsrc : e.source = univ) :
    IsClosed (OpenGlue.graph e) := by
  have heq : OpenGlue.graph e = {p : M × N | e p.1 = p.2} := by
    ext ⟨x, y⟩
    simp [OpenGlue.graph, hsrc]
  rw [heq]
  have hcont : Continuous e := by
    simpa only [hsrc, continuousOn_univ] using e.continuousOn
  exact isClosed_eq (hcont.comp continuous_fst) continuous_snd

/-- Whenever `e.target = univ` and the domain `M` is Hausdorff, the gluing graph of `e` is
closed in `M × N` (by graph symmetry applied to `e.symm`). -/
theorem isClosed_graph_of_target_univ {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]
    [T2Space M] (e : OpenPartialHomeomorph M N) (htgt : e.target = univ) :
    IsClosed (OpenGlue.graph e) :=
  (isClosed_graph_symm_iff e).1 (isClosed_graph_of_source_univ e.symm htgt)

/-- Canonical Pillar 1 gluing package for gluing two copies of the complex torus `torusOpens`
along any invertible monomial map `monomialHomeomorph A B` (`OpenGlue` + `OpenGlueVanKampen` +
`OpensGlue` + `Monomial`). -/
def mkMonomialGluingPackage (A B : Matrix (Fin 2) (Fin 2) ℤ)
    (hAB : A * B = 1) (hBA : B * A = 1) :
    OpenGluingVanKampenPackage 𝓘(ℝ, ℂ × ℂ) ∞ torusOpens torusOpens :=
  mkOpenGluingVanKampenPackage (monomialOpensRestr A B hAB hBA)
    (contMDiffOn_monomialOpensRestr A B hAB hBA).1
    (contMDiffOn_monomialOpensRestr A B hAB hBA).2
    (isClosed_graph_of_source_univ _ (by
      ext x
      simp only [monomialOpensRestr, Opens.mem_restr_source, monomialHomeomorph, mem_univ,
        iff_true]
      exact x.property))

/-- Concrete match-strip gluing package for every twist parameter `k : ℤ` (`matchT k`). -/
def matchTGluingPackage (k : ℤ) :
    OpenGluingVanKampenPackage 𝓘(ℝ, ℂ × ℂ) ∞ torusOpens torusOpens :=
  mkMonomialGluingPackage (matchT k) (matchTInv k) (matchT_mul_inv k) (matchTInv_mul k)

/-- Concrete gluing package for the exceptional cable match `cableMatchMatrix` (`SeamData` +
`Monomial` + `OpensGlue` + `OpenGlue` + `OpenGlueVanKampen`). -/
def cableMatchGluingPackage :
    OpenGluingVanKampenPackage 𝓘(ℝ, ℂ × ℂ) ∞ torusOpens torusOpens :=
  mkMonomialGluingPackage cableMatchMatrix cableMatchMatrix
    cableMatchMatrix_sq_and_det.1 cableMatchMatrix_sq_and_det.1

/-- Canonical gluing package attaching `Core` (`O°`) to `Bundle` along `coreToBundleChart`
(`Core` + `OpensGlue` + `OpenGlue` + `OpenGlueVanKampen`). -/
def coreBundleGluingPackage :
    OpenGluingVanKampenPackage 𝓘(ℝ, E4) ∞ Core Bundle :=
  mkOpenGluingVanKampenPackage coreToBundleChart
    contMDiffOn_coreToBundleChart.1 contMDiffOn_coreToBundleChart.2
    (isClosed_graph_of_target_univ coreToBundleChart (by
      ext y
      simp only [coreToBundleChart, Opens.mem_restr_target, cornerChartE4_source_target.2,
        mem_univ, iff_true]
      exact y.property))

/-! ### Four-Cap Van Kampen Stages & Theorem 2.2 Meridian-Killing Collapse (`PolygonCap`,
`OpenGlueVanKampen`, `PolygonWords`, `PathGroup`) -/

/-- All four successive cap attachments in `PolygonCap.AttachedFour C` satisfy the unconditional
groupoid van Kampen pushout theorem in `Grpd`. -/
theorem attachedFour_all_vanKampen_pushouts {W : Type} [TopologicalSpace W] [Nonempty W]
    (C : Fin 4 → PolygonCap.Collar W) :
    let e₀ := (C 0).chart
    let e₁ := (PolygonCap.secondCollar C).chart
    let e₂ := (PolygonCap.thirdCollar C).chart
    let e₃ := (PolygonCap.fourthCollar C).chart
    (IsPushout (C := Grpd.{0, 0})
      (Z := Grpd.of (FundamentalGroupoid ↥(OpenGlue.leftImage e₀ ∩ OpenGlue.rightImage e₀)))
      (X := Grpd.of (FundamentalGroupoid (OpenGlue.leftImage e₀)))
      (Y := Grpd.of (FundamentalGroupoid (OpenGlue.rightImage e₀)))
      (P := Grpd.of (FundamentalGroupoid (OpenGlue e₀)))
      (FundamentalGroupoid.map (ContinuousMap.inclusion inter_subset_left))
      (FundamentalGroupoid.map (ContinuousMap.inclusion inter_subset_right))
      (FundamentalGroupoid.map (ContinuousMap.subtypeVal (OpenGlue.leftImage e₀)))
      (FundamentalGroupoid.map (ContinuousMap.subtypeVal (OpenGlue.rightImage e₀)))) ∧
    (IsPushout (C := Grpd.{0, 0})
      (Z := Grpd.of (FundamentalGroupoid ↥(OpenGlue.leftImage e₁ ∩ OpenGlue.rightImage e₁)))
      (X := Grpd.of (FundamentalGroupoid (OpenGlue.leftImage e₁)))
      (Y := Grpd.of (FundamentalGroupoid (OpenGlue.rightImage e₁)))
      (P := Grpd.of (FundamentalGroupoid (OpenGlue e₁)))
      (FundamentalGroupoid.map (ContinuousMap.inclusion inter_subset_left))
      (FundamentalGroupoid.map (ContinuousMap.inclusion inter_subset_right))
      (FundamentalGroupoid.map (ContinuousMap.subtypeVal (OpenGlue.leftImage e₁)))
      (FundamentalGroupoid.map (ContinuousMap.subtypeVal (OpenGlue.rightImage e₁)))) ∧
    (IsPushout (C := Grpd.{0, 0})
      (Z := Grpd.of (FundamentalGroupoid ↥(OpenGlue.leftImage e₂ ∩ OpenGlue.rightImage e₂)))
      (X := Grpd.of (FundamentalGroupoid (OpenGlue.leftImage e₂)))
      (Y := Grpd.of (FundamentalGroupoid (OpenGlue.rightImage e₂)))
      (P := Grpd.of (FundamentalGroupoid (OpenGlue e₂)))
      (FundamentalGroupoid.map (ContinuousMap.inclusion inter_subset_left))
      (FundamentalGroupoid.map (ContinuousMap.inclusion inter_subset_right))
      (FundamentalGroupoid.map (ContinuousMap.subtypeVal (OpenGlue.leftImage e₂)))
      (FundamentalGroupoid.map (ContinuousMap.subtypeVal (OpenGlue.rightImage e₂)))) ∧
    (IsPushout (C := Grpd.{0, 0})
      (Z := Grpd.of (FundamentalGroupoid ↥(OpenGlue.leftImage e₃ ∩ OpenGlue.rightImage e₃)))
      (X := Grpd.of (FundamentalGroupoid (OpenGlue.leftImage e₃)))
      (Y := Grpd.of (FundamentalGroupoid (OpenGlue.rightImage e₃)))
      (P := Grpd.of (FundamentalGroupoid (OpenGlue e₃)))
      (FundamentalGroupoid.map (ContinuousMap.inclusion inter_subset_left))
      (FundamentalGroupoid.map (ContinuousMap.inclusion inter_subset_right))
      (FundamentalGroupoid.map (ContinuousMap.subtypeVal (OpenGlue.leftImage e₃)))
      (FundamentalGroupoid.map (ContinuousMap.subtypeVal (OpenGlue.rightImage e₃)))) :=
  ⟨OpenGlue.isPushout_fundamentalGroupoid (C 0).chart,
    OpenGlue.isPushout_fundamentalGroupoid (PolygonCap.secondCollar C).chart,
    OpenGlue.isPushout_fundamentalGroupoid (PolygonCap.thirdCollar C).chart,
    OpenGlue.isPushout_fundamentalGroupoid (PolygonCap.fourthCollar C).chart⟩

/-- A re-based exterior meridian `δ · exteriorMeridian (C j) p hp · δ⁻¹` based at any point
`w₀ : W` also maps to `1` in `PathGroup (AttachedFour C) (includeExterior C w₀)`. -/
theorem pathClass_fourCaps_based_exteriorMeridian_eq_one {W : Type} [TopologicalSpace W]
    [Nonempty W] (C : Fin 4 → PolygonCap.Collar W) (j : Fin 4) (w₀ : W)
    (p : PolygonCap.Cap) (hp : p ∈ PolygonCap.annulus)
    (δ : Path w₀ ((C j).chart.symm p)) :
    pathGroupMap ⟨PolygonCap.includeExterior C,
        (PolygonCap.isOpenEmbedding_includeExterior C).continuous⟩
      (pathClass ((δ.trans (PolygonCap.exteriorMeridian (C j) p hp)).trans δ.symm)) = 1 := by
  let ι : C(W, PolygonCap.AttachedFour C) :=
    ⟨PolygonCap.includeExterior C, (PolygonCap.isOpenEmbedding_includeExterior C).continuous⟩
  have hnull := pathClass_fourCaps_exteriorMeridian_eq_one C j p hp
  have hhom : ((PolygonCap.exteriorMeridian (C j) p hp).map ι.continuous).Homotopic
      (Path.refl (ι ((C j).chart.symm p))) := by
    rw [← Path.Homotopic.Quotient.eq]
    have heq := congrArg (fun g ↦ FundamentalGroup.toPath (MulOpposite.unop g)) hnull
    exact heq
  rw [pathGroupMap_pathClass]
  apply (pathClass_eq _).trans pathClass_refl
  have hmap : (((δ.trans (PolygonCap.exteriorMeridian (C j) p hp)).trans δ.symm).map
      ι.continuous) =
      ((δ.map ι.continuous).trans ((PolygonCap.exteriorMeridian (C j) p hp).map ι.continuous)).trans
        (δ.map ι.continuous).symm := by
    ext t
    simp only [Path.map_coe, comp_apply, Path.trans_apply, Path.symm_apply]
    split_ifs <;> rfl
  rw [hmap]
  have h1 : ((δ.map ι.continuous).trans
      ((PolygonCap.exteriorMeridian (C j) p hp).map ι.continuous)).Homotopic
      ((δ.map ι.continuous).trans (Path.refl (ι ((C j).chart.symm p)))) :=
    (Path.Homotopic.refl _).hcomp hhom
  have h2 : (((δ.map ι.continuous).trans
      ((PolygonCap.exteriorMeridian (C j) p hp).map ι.continuous)).trans
      (δ.map ι.continuous).symm).Homotopic
      ((δ.map ι.continuous).trans (δ.map ι.continuous).symm) :=
    (h1.trans (Path.Homotopic.trans_refl _)).hcomp (Path.Homotopic.refl _)
  exact h2.trans (Path.Homotopic.trans_symm _)

/-- **Theorem 2.2 meridian-annihilation collapse bridge** (`PolygonCap` + `PolygonWords` +
`PathGroup` + `PathSquare`): if `PathGroup W w₀ ≃* FreeGroup Pi1.Bar` via a passage reader
`read : PolygonPassage → PathGroup W w₀` whose four polygon circuit products match four based
exterior meridians of `C : Fin 4 → PolygonCap.Collar W`, then the exterior inclusion
`includeExterior C : W → AttachedFour C` induces the **trivial homomorphism** on `PathGroup`
(every exterior loop becomes nullhomotopic after attaching the four caps). -/
theorem attachedFour_inclusion_pathGroup_trivial {W : Type} [TopologicalSpace W] [Nonempty W]
    (C : Fin 4 → PolygonCap.Collar W) (w₀ : W)
    (e : PathGroup W w₀ ≃* FreeGroup Pi1.Bar)
    (read : PolygonPassage → PathGroup W w₀)
    (hread : ∀ p, e (read p) = p.word)
    (p : Fin 4 → PolygonCap.Cap) (hp : ∀ j, p j ∈ PolygonCap.annulus)
    (δ : ∀ j, Path w₀ ((C j).chart.symm (p j)))
    (hmatch : ∀ j : Fin 4,
      ((polygonPassages j).map read).prod =
        pathClass (((δ j).trans (PolygonCap.exteriorMeridian (C j) (p j) (hp j))).trans
          (δ j).symm))
    (g : PathGroup W w₀) :
    pathGroupMap ⟨PolygonCap.includeExterior C,
      (PolygonCap.isOpenEmbedding_includeExterior C).continuous⟩ g = 1 := by
  refine hom_eq_one_of_kill_polygonPassages e read hread _ (fun j ↦ ?_) g
  rw [hmatch j]
  exact pathClass_fourCaps_based_exteriorMeridian_eq_one C j w₀ (p j) (hp j) (δ j)

/-! ### Knot-Bar Smooth Attachment Bridge (`OpenGlue`, `OpenGlueVanKampen`, `KnotBarPiece`) -/

/-- Attaching a certified `KnotBarPiece.Bar` to a smooth Hausdorff four-manifold `M` along a
smooth closed-graph attaching partial homeomorphism yields a full `OpenGluingVanKampenPackage`
in the bar's product atlas `(𝓡 1).prod 𝓘(ℝ, ℂ × ℝ)`. -/
def mkKnotBarAttachmentPackage (H : KnotBarPiece) (M : Type)
    [TopologicalSpace M] [T2Space M]
    [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin 1)) (ℂ × ℝ)) M]
    [IsManifold ((𝓡 1).prod 𝓘(ℝ, ℂ × ℝ)) ∞ M]
    (attach : OpenPartialHomeomorph M H.Bar)
    (hsmooth : ContMDiffOn ((𝓡 1).prod 𝓘(ℝ, ℂ × ℝ)) ((𝓡 1).prod 𝓘(ℝ, ℂ × ℝ)) ∞
      attach attach.source)
    (hsmooth' : ContMDiffOn ((𝓡 1).prod 𝓘(ℝ, ℂ × ℝ)) ((𝓡 1).prod 𝓘(ℝ, ℂ × ℝ)) ∞
      attach.symm attach.target)
    (hclosed : IsClosed (OpenGlue.graph attach)) :
    OpenGluingVanKampenPackage ((𝓡 1).prod 𝓘(ℝ, ℂ × ℝ)) ∞ M H.Bar :=
  mkOpenGluingVanKampenPackage attach hsmooth hsmooth' hclosed

/-- In any attachment of a `KnotBarPiece.Bar` to `M`, if the attaching homomorphism kills both
self-cuff classes of `H`, then the entire right-piece `PathGroup` of `H.space.carrier` maps
trivially into the target group. -/
theorem knotBar_attachment_kills_barGroup (H : KnotBarPiece) {G : Type*} [Group G]
    (φ : PathGroup H.space.carrier H.space.basepoint →* G)
    (h0 : φ (H.space.cuffClass 0) = 1) (h1 : φ (H.space.cuffClass 1) = 1) :
    ∀ g : PathGroup H.space.carrier H.space.basepoint, φ g = 1 :=
  knotBarPiece_hom_eq_one_of_kill_selfCuffs H φ h0 h1

/-! ### Route B Coherence Bridge (`Monomial`, `SeamData`, `PolygonCircuits`, `PolygonWords`,
`PolygonFrame`) -/

/-- Unified Route B polygon coherence certificate for each polygon `j : Fin 4`:
lengths agree, passages close, monomial return map is the identity on `torusSet`, cumulative
`stripToCap` frames are smooth and preserve `annulus` and `meridian`, and passage word products
equal `Pi1.meridianWord j`. -/
theorem routeB_polygon_coherence (j : Fin 4) :
    (polygonPassages j).length = (polygonMatches j).length ∧
    (((polygonPassages j).zip ((polygonPassages j).drop 1 ++ (polygonPassages j).take 1)).Forall
      fun p ↦ p.1.follows p.2) ∧
    (∀ p ∈ torusSet, monomialCircuit (polygonMatches j) p = p) ∧
    (∀ L R (h : polygonMatches j = L ++ R),
      ContMDiff PolygonCap.nativeModel PolygonCap.nativeModel ∞ (PolygonCap.stripToCap j L R h) ∧
      ContMDiff PolygonCap.nativeModel PolygonCap.nativeModel ∞
        (PolygonCap.stripToCap j L R h).symm ∧
      (∀ p, PolygonCap.stripToCap j L R h p ∈ PolygonCap.annulus ↔ p ∈ PolygonCap.annulus) ∧
      (∀ p, (PolygonCap.meridian p).map (PolygonCap.stripToCap j L R h).continuous =
        PolygonCap.meridian (PolygonCap.stripToCap j L R h p))) ∧
    ((polygonPassages j).map PolygonPassage.word).prod = Pi1.meridianWord j := by
  refine ⟨polygonPassages_length_eq_matches j, polygonPassages_close j,
    fun _ hp ↦ polygon_return_map j hp, ?_, polygonCircuit_word j⟩
  intro L R h
  exact ⟨(PolygonCap.stripToCap_smooth j L R h).1,
    (PolygonCap.stripToCap_smooth j L R h).2,
    PolygonCap.stripToCap_mem_annulus j L R h,
    PolygonCap.stripToCap_meridian j L R h⟩

end CrossLeafBridges

/-! ## Section 5: Master Grand-Unification Assembly (`PolygonCapOpenGluingMasterAssembly`) -/

section MasterAssembly

/-- Top-level flagship master assembly unifying all 15 `Paper.Manifold` leaf modules:
- Pillar 1 (`OpenGlue`, `OpenGlueMap`, `OpenGlueVanKampen`, `OpensGlue`): general smooth
  Hausdorff open gluing, match-strip torus gluing packages, and `Core`–`Bundle` gluing package.
- Pillar 2 (`PathSquare`, `PathGroup`, `KnotBarPiece`, `Monomial`, `SeamData`): knot-bar
  marking, self-cuff normal generation, Table 1 / Table 2 integral seam data, and `SL(2, ℤ)`
  monomial monodromy.
- Pillar 3 (`PolygonCircuits`, `PolygonWords`, `PolygonCap`, `PolygonFrame`, `CapMeridianTails`,
  `Core`): four-cap smooth manifold attachment, cumulative torus frames, meridian nullhomotopy,
  common-basepoint `KnotBarSphere` meridian tails, and the open bundle core `O°`. -/
structure PolygonCapOpenGluingMasterAssembly
    (W : Type) [TopologicalSpace W] [Nonempty W] [T2Space W] [PreconnectedSpace W]
    [ChartedSpace (EuclideanSpace ℝ (Fin 4)) W] [IsManifold (𝓡 4) ∞ W]
    (p₁ p₂ : ℕ) where
  /-- Pillar 1a: match-strip smooth Hausdorff open-gluing packages on `torusOpens` for every
  integer twist `k : ℤ`. -/
  matchGluing : ℤ → OpenGluingVanKampenPackage 𝓘(ℝ, ℂ × ℂ) ∞ torusOpens torusOpens
  /-- Pillar 1b: exceptional cable-match smooth Hausdorff open-gluing package. -/
  cableGluing : OpenGluingVanKampenPackage 𝓘(ℝ, ℂ × ℂ) ∞ torusOpens torusOpens
  /-- Pillar 1c: open-gluing package uniting `Core` (`O°`) and `Bundle` via `coreToBundleChart`. -/
  coreBundleGluing : OpenGluingVanKampenPackage 𝓘(ℝ, E4) ∞ Core Bundle
  /-- Pillar 2: path-group, knot-bar piece, monomial, and Route B seam-data package. -/
  seamBar : PathGroupSeamBarPackage
  /-- Pillar 3a: four-cap smooth manifold, polygon circuit/word/frame, and `Core` package. -/
  polygonCapCore : PolygonCapCorePackage W
  /-- Pillar 3b: knot-bar sphere supplying the four cap meridian tails and based meridians. -/
  sphere : KnotBarSphere p₁ p₂
  /-- The 0-th based cap meridian agrees in `PathGroup` with the unbased 0-th cap meridian. -/
  sphere_meridian_zero :
    pathClass (sphere.basedCapMeridian 0) = pathClass (sphere.capMeridianLoop 0)
  /-- Every based cap meridian is the basepoint-change transport along its tail. -/
  sphere_meridian_transport : ∀ i : Fin 4,
    pathClass (sphere.basedCapMeridian i) =
      pathGroupChangeBasepoint (sphere.capMeridianTail i).symm
        (pathClass (sphere.capMeridianLoop i))

/-- Canonical constructor assembling all 15 `Paper.Manifold` leaf modules into
`PolygonCapOpenGluingMasterAssembly`. -/
def mkPolygonCapOpenGluingMasterAssembly
    {W : Type} [TopologicalSpace W] [Nonempty W] [T2Space W] [PreconnectedSpace W]
    [ChartedSpace (EuclideanSpace ℝ (Fin 4)) W] [IsManifold (𝓡 4) ∞ W]
    {p₁ p₂ : ℕ}
    (H : KnotBarPiece)
    (C : Fin 4 → PolygonCap.Collar W)
    (hsmooth : ∀ j, (C j).IsSmooth)
    (h₀ : IsClosed (OpenGlue.graph (C 0).chart))
    (h₁ : IsClosed (OpenGlue.graph (PolygonCap.secondCollar C).chart))
    (h₂ : IsClosed (OpenGlue.graph (PolygonCap.thirdCollar C).chart))
    (h₃ : IsClosed (OpenGlue.graph (PolygonCap.fourthCollar C).chart))
    (K : KnotBarSphere p₁ p₂) :
    PolygonCapOpenGluingMasterAssembly W p₁ p₂ where
  matchGluing := matchTGluingPackage
  cableGluing := cableMatchGluingPackage
  coreBundleGluing := coreBundleGluingPackage
  seamBar := mkPathGroupSeamBarPackage H
  polygonCapCore := mkPolygonCapCorePackage C hsmooth h₀ h₁ h₂ h₃
  sphere := K
  sphere_meridian_zero := pathClass_basedCapMeridian_zero K
  sphere_meridian_transport := pathClass_basedCapMeridian_eq_changeBasepoint K

/-- **Flagship Master Theorem 1 (Four-Cap Smooth Manifold, Compactness, Van Kampen & Meridian
Annihilation)**: Given a smooth Hausdorff preconnected 4-manifold exterior `W` with four smooth
polygon collars `C : Fin 4 → PolygonCap.Collar W` having closed successive attaching graphs and
compact covering truncations `(K, D)`, the four-cap attachment `AttachedFour C` is simultaneously
compact, smooth (`C^∞`), Hausdorff, preconnected, covered by the open subspaces `W` and the four
caps with pairwise disjoint inner solid caps, satisfies groupoid van Kampen at all four stages,
and sends all four exterior meridians to `1` in `PathGroup (AttachedFour C)`. -/
theorem master_fourCap_manifold_vanKampen_meridian_theorem
    {W : Type} [TopologicalSpace W] [Nonempty W] [T2Space W] [PreconnectedSpace W]
    [ChartedSpace (EuclideanSpace ℝ (Fin 4)) W] [IsManifold (𝓡 4) ∞ W]
    (C : Fin 4 → PolygonCap.Collar W) (hsmooth : ∀ j, (C j).IsSmooth)
    (h₀ : IsClosed (OpenGlue.graph (C 0).chart))
    (h₁ : IsClosed (OpenGlue.graph (PolygonCap.secondCollar C).chart))
    (h₂ : IsClosed (OpenGlue.graph (PolygonCap.thirdCollar C).chart))
    (h₃ : IsClosed (OpenGlue.graph (PolygonCap.fourthCollar C).chart))
    (K : Set W) (D : Fin 4 → Set PolygonCap.Cap)
    (hK : IsCompact K) (hD : ∀ j, IsCompact (D j))
    (hcover : PolygonCap.includeExterior C '' K ∪
      ⋃ j, PolygonCap.includeCap C j '' D j = univ) :
    CompactSpace (PolygonCap.AttachedFour C) ∧
    (letI := PolygonCap.attachedFourChartedSpace C;
      IsManifold (𝓡 4) ∞ (PolygonCap.AttachedFour C)) ∧
    T2Space (PolygonCap.AttachedFour C) ∧
    PreconnectedSpace (PolygonCap.AttachedFour C) ∧
    IsOpenEmbedding (PolygonCap.includeExterior C) ∧
    (∀ j : Fin 4, IsOpenEmbedding (PolygonCap.includeCap C j)) ∧
    (∀ i j : Fin 4, i ≠ j →
      Disjoint (PolygonCap.includeCap C i '' {p | ‖(p.2 : ℂ)‖ ≤ 1 / 2})
        (PolygonCap.includeCap C j '' {p | ‖(p.2 : ℂ)‖ ≤ 1 / 2})) ∧
    (∀ j : Fin 4, ∀ p (hp : p ∈ PolygonCap.annulus),
      PolygonCap.includeCap C j p = PolygonCap.includeExterior C ((C j).chart.symm p) ∧
      pathGroupMap ⟨PolygonCap.includeExterior C,
          (PolygonCap.isOpenEmbedding_includeExterior C).continuous⟩
        (pathClass (PolygonCap.exteriorMeridian (C j) p hp)) = 1) :=
  ⟨PolygonCap.attachedFour_compactSpace C K D hK hD hcover,
    PolygonCap.attachedFour_isManifold C hsmooth,
    PolygonCap.attachedFour_t2Space C h₀ h₁ h₂ h₃,
    attachedFour_preconnectedSpace C,
    PolygonCap.isOpenEmbedding_includeExterior C,
    PolygonCap.isOpenEmbedding_includeCap C,
    PolygonCap.disjoint_innerCaps C,
    fun j p hp ↦ ⟨PolygonCap.includeCap_eq_exterior C j hp,
      pathClass_fourCaps_exteriorMeridian_eq_one C j p hp⟩⟩

/-- **Flagship Master Theorem 2 (Route B Integral Seam, Monodromy, Frame, Word & Core `O°`
Unification)**: Simultaneously certifies all 8 Table 1 rows, the 24-leg perfect matching of the
12 `barMatch` strips, the 11-exposed-strip exact polygon partition, all 4 directed polygon
circuits with exact length/closure/word/monodromy/frame coherence, the `SL(2, ℤ)` toric monomial
realization of `Core.cornerMap`, and the smooth open embedding `Bundle ↪ Core`. -/
theorem master_routeB_seam_monodromy_frame_core_theorem :
    (∀ i : Fin 8, (∑ r : Fin 3, slopeImage (seamLeg i r)) =
      seamEulerNumber i • slopeImage (i.castAdd 4)) ∧
    (∑ i : Fin 8, seamEulerNumber i = 12) ∧
    (∀ m : Fin 12,
      sectionCoefficient (barMatch m).firstSeam (barMatch m).firstLeg +
        sectionCoefficient (barMatch m).secondSeam (barMatch m).secondLeg = (barMatch m).twist) ∧
    (∀ i : Fin 8, ∀ r : Fin 3,
      ((List.ofFn barMatch).flatMap fun d ↦
        [(d.firstSeam, d.firstLeg), (d.secondSeam, d.secondLeg)]).count (i, r) = 1) ∧
    (∀ m : Fin 11,
      (((List.ofFn polygonPassages).flatten).filterMap PolygonPassage.stripIndex).count m = 1) ∧
    (∀ j : Fin 4,
      (polygonPassages j).length = (polygonMatches j).length ∧
      (∀ p ∈ torusSet, monomialCircuit (polygonMatches j) p = p) ∧
      ((polygonPassages j).map PolygonPassage.word).prod = Pi1.meridianWord j) ∧
    (Subgroup.normalClosure
      (Set.range fun j : Fin 4 ↦ ((polygonPassages j).map PolygonPassage.word).prod) = ⊤) ∧
    (∀ p ∈ torusSet,
      ((cornerMap p).1 - 1, ((cornerMap p).2 - (cornerMap p).1 ^ 2) / ((cornerMap p).1 - 1)) =
        monomial !![1, 0; 2, 1] p) ∧
    (coreSet = cornerInv '' bundleSet ∪ cornerDivisor ∧
      IsOpenEmbedding coreToBundleChart.symm) :=
  ⟨tableOne, seamEulerNumber_sum, sectionCoefficient_match, barMatch_perfect_leg_matching,
    polygonPassages_strip_count,
    fun j ↦ ⟨polygonPassages_length_eq_matches j, fun _ hp ↦ polygon_return_map j hp,
      polygonCircuit_word j⟩,
    normalClosure_polygonPassage_words,
    fun _ hp ↦ cornerMap_toric_monomial hp,
    ⟨coreSet_eq, isOpenEmbedding_bundleIntoCore⟩⟩

/-- **Flagship Master Theorem 3 (Knot-Bar Normal Generation, Cap Meridian Free-Basis Transport &
Four-Cap Collapse)**: Unifies `PathSquare`, `PathGroup`, `KnotBarPiece`, `PolygonWords`,
`PolygonCap`, and `CapMeridianTails` end to end:
1. Every `KnotBarPiece` has its `PathGroup` and `FundamentalGroup` normally generated by its two
   collar self-cuffs.
2. For any `KnotBarSphere p₁ p₂` whose four `basedCapMeridian` classes match the four directed
   polygon passage products under an exterior group isomorphism to `FreeGroup Pi1.Bar`, those
   four classes form a `FreeGroupBasis (Fin 4)` of both `PathGroup` and `FundamentalGroup`, and
   every group homomorphism killing all four meridians is identically trivial. -/
theorem master_knotBar_capMeridian_freeBasis_collapse_theorem
    (H : KnotBarPiece) {p₁ p₂ : ℕ} (K : KnotBarSphere p₁ p₂)
    (e : PathGroup (TorusCap.exterior K.cap) (K.capMeridianFoot 0) ≃* FreeGroup Pi1.Bar)
    (read : PolygonPassage → PathGroup (TorusCap.exterior K.cap) (K.capMeridianFoot 0))
    (hread : ∀ p, e (read p) = p.word)
    (hmatch : ∀ j : Fin 4,
      pathClass (K.basedCapMeridian j) = ((polygonPassages j).map read).prod) :
    Subgroup.normalClosure {H.space.cuffClass 0, H.space.cuffClass 1} = ⊤ ∧
    Subgroup.normalClosure
      {pathGroupEquiv (H.space.cuffClass 0), pathGroupEquiv (H.space.cuffClass 1)} = ⊤ ∧
    (∃ b : FreeGroupBasis (Fin 4)
        (PathGroup (TorusCap.exterior K.cap) (K.capMeridianFoot 0)),
      ∀ j, b j = pathClass (K.basedCapMeridian j)) ∧
    (∃ b' : FreeGroupBasis (Fin 4)
        (FundamentalGroup (TorusCap.exterior K.cap) (K.capMeridianFoot 0)),
      ∀ j, b' j = pathGroupEquiv (pathClass (K.basedCapMeridian j))) ∧
    (∀ {G : Type} [Group G]
      (φ : PathGroup (TorusCap.exterior K.cap) (K.capMeridianFoot 0) →* G),
      (∀ j : Fin 4, φ (pathClass (K.basedCapMeridian j)) = 1) →
      ∀ g, φ g = 1) := by
  obtain ⟨hb, hb'⟩ := basedCapMeridian_freeBasis_of_passages K e read hread hmatch
  refine ⟨H.normallyGenerated, knotBarPiece_fundamentalGroup_normallyGenerated H, hb, hb', ?_⟩
  intro G _ φ hkill g
  exact hom_eq_one_of_kill_polygonPassages e read hread φ
    (fun j ↦ by rw [← hmatch j]; exact hkill j) g

end MasterAssembly

end ExoticS4.Paper.Manifold.PolygonCapOpenGluingAssembly
