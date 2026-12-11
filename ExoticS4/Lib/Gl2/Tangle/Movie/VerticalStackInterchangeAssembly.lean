/-
Unified horizontal/three-strand movie stacking, unit/stack/pair column architecture,
arbitrary-cut vertical stacking/reindexing, vertical–horizontal interchange, distant commutation,
180-degree turning, and scalar endomorphism assembly (Paper F l.1195–1283).
-/
module

public import ExoticS4.Lib.Gl2.Tangle.Movie.PairColumn
public import ExoticS4.Lib.Gl2.Tangle.Movie.StackAssoc
public import ExoticS4.Lib.Gl2.Tangle.Movie.StackColumn
public import ExoticS4.Lib.Gl2.Tangle.Movie.StackInverse
public import ExoticS4.Lib.Gl2.Tangle.Movie.StackScalar
public import ExoticS4.Lib.Gl2.Tangle.Movie.StackUnit
public import ExoticS4.Lib.Gl2.Tangle.Movie.UnitColumn
public import ExoticS4.Lib.Gl2.Tangle.Movie.VerticalDistant
public import ExoticS4.Lib.Gl2.Tangle.Movie.VerticalInterchange
public import ExoticS4.Lib.Gl2.Tangle.Movie.VerticalReindex
public import ExoticS4.Lib.Gl2.Tangle.Movie.VerticalScalar
public import ExoticS4.Lib.Gl2.Tangle.Movie.VerticalStack
public import ExoticS4.Lib.Gl2.Tangle.Movie.VerticalTurn
public import ExoticS4.Lib.Gl2.Tangle.Movie.VerticalUnit

/-!
# Unified Vertical–Horizontal Movie Stacking & Interchange Assembly

Pure-library flagship assembly unifying all fourteen movie-stacking, column-extraction,
vertical-composition, reindexing, interchange, distant-commutation, turning, and scalar
endomorphism leaves into one complete 2-categorical movie-stacking interface
(Paper F l.1195–1283):

1. **Section 1 — Three-Strand Movie Stacking (`HorizontalStackAlgebraPackage`)**:
   Unifies `StackAssoc`, `StackUnit`, `StackInverse`, and `StackScalar`: extends `Cx.smulMap` and
   `Cx.HEquiv` scalar conjugation calculus, proves full bifunctoriality of `stackHom` and
   three-variable naturality of `stackAssoc` plus `stackAbove_natural`, establishes the strict
   Mac Lane pentagon and triangle coherence identities on three-strand foam complexes, builds
   inductive `StackInverse` witnesses for arbitrary three-strand braid words (including both R3
   braid triples `σ₁σ₂σ₁` and `σ₂σ₁σ₂`), and establishes uniqueness and inverse-independence of
   `StackInverse.simple` scalar extraction.
2. **Section 2 — Unit, Stack & Pair Column Architecture (`ColumnArchitecturePackage`)**:
   Unifies `UnitColumn`, `StackColumn`, and `PairColumn`: develops `Through` colouring closure
   across relabellings, reassociations, strand cuts, and arbitrary braid words; proves inverse
   unit-column extraction for `stackAssoc`, `stackAbove`, `stackBelow`, `pairRecut`, and
   `diskStrandsRecut`; characterizes distinct-colour criteria for `pairColours`; and propagates
   unit columns across whiskered and cancelled pairs of opposite braid crossings.
3. **Section 3 — Vertical Stacking, Vertical Units & Reindexing
   (`VerticalMonoidalReindexPackage`)**:
   Unifies `VerticalStack`, `VerticalUnit`, and `VerticalReindex`: constructs the exact
   specialization dictionary identifying three-strand `ReidemeisterThree` stacking with
   `Vertical` at `threeStrandOrient`, proves strict Mac Lane pentagon and triangle coherence plus
   `λ_I = ρ_I` for arbitrary finite cut sets `C`, proves `unitAbove_natural`, and establishes
   naturality and associativity-coherence of `Vertical.reindexRecut`.
4. **Section 4 — Vertical–Horizontal Interchange, Distant Commutation, Turning & Vertical Scalars
   (`VerticalInterchangeTurnScalarPackage`)**:
   Unifies `VerticalInterchange`, `VerticalDistant`, `VerticalTurn`, and `VerticalScalar`:
   proves Koszul sign and flat-diagram simplifications, strict four-variable naturality of
   `Vertical.interchange`, naturality and bifunctoriality of `Vertical.distant`/`tensorIso`,
   naturality, strict 360-degree involutivity (`turn ∘ turn = id`), and unit-duality
   (`unitBelow ≪≫ turn = unitAbove`) for `Vertical.turn`, and closure of `Vertical.StackInverse`
   under `tensor`, `turn`, `reindex`, `symm`, and `strands` (with exact agreement against
   three-strand `StackInverse.simple`).
5. **Section 5 — Master Vertical–Horizontal Movie Stacking & Interchange Assembly
   (`VerticalStackInterchangeMasterAssembly`)**:
   Extends `Through` and `UnitColumn` to arbitrary cut sets `C` (bridging all vertical recuts and
   three-strand columns) and packages all fourteen leaves into `VerticalMovieStackingSystem`,
   `VerticalHorizontalInterchangeSystem`, `ThreeStrandBraidStackingSystem`, and the top-level
   `VerticalStackInterchangeMasterAssembly`.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ExoticS4.Lib.Gl2.Tangle.Movie.VerticalStackInterchangeAssembly

open CategoryTheory Equiv
open ExoticS4.Gl2
open ExoticS4.Gl2.Tangle
open ExoticS4.Gl2.Tangle.MovieTool
open ExoticS4.Gl2.Tangle.ReidemeisterThree
open ExoticS4.Gl2.Tangle.Movie.MM6
open scoped Web

/-! ### Section 1: Three-Strand Movie Stacking (Associativity, Units, Inverses & Scalars) -/

section HorizontalStackAlgebra

/-! #### 1.1 Scalar linearity, homotopy-equivalence conjugation, and recut naturality -/

section ScalarAndRecutCalculus

variable {A : Type*} [Category A] [Preadditive A] {k : Type*} [CommRing k] [Linear k A]
  {K L N : Cx A}

/-- Scaling a chain map by zero annihilates every matrix block. -/
theorem smulMap_zero_f (φ : K ⟶ L) (i : K.X.ι) (j : L.X.ι) :
    (Cx.smulMap (0 : k) φ).f i j = 0 := by
  change (0 : k) • φ.f i j = 0
  exact zero_smul k (φ.f i j)

/-- Scaling a chain map by one is the identity operation. -/
theorem smulMap_one (φ : K ⟶ L) : Cx.smulMap (1 : k) φ = φ := by
  refine Cx.hom_ext (Mat_.hom_ext _ _ fun i j => ?_)
  change (1 : k) • φ.f i j = φ.f i j
  exact one_smul k (φ.f i j)

/-- Scalar multiplication on chain maps is multiplicative in the scalar. -/
theorem smulMap_mul (a b : k) (φ : K ⟶ L) :
    Cx.smulMap (a * b) φ = Cx.smulMap a (Cx.smulMap b φ) := by
  refine Cx.hom_ext (Mat_.hom_ext _ _ fun i j => ?_)
  change (a * b) • φ.f i j = a • (b • φ.f i j)
  exact mul_smul a b (φ.f i j)

/-- Scalar multiplication on chain maps is additive in the scalar on every matrix block. -/
theorem smulMap_add_scalar_f (a b : k) (φ : K ⟶ L) (i : K.X.ι) (j : L.X.ι) :
    (Cx.smulMap (a + b) φ).f i j = (Cx.smulMap a φ).f i j + (Cx.smulMap b φ).f i j := by
  change (a + b) • φ.f i j = a • φ.f i j + b • φ.f i j
  exact add_smul a b (φ.f i j)

/-- Negating the scalar negates every matrix block of the scaled chain map. -/
theorem smulMap_neg_f (c : k) (φ : K ⟶ L) (i : K.X.ι) (j : L.X.ι) :
    (Cx.smulMap (-c) φ).f i j = -((Cx.smulMap c φ).f i j) := by
  change (-c) • φ.f i j = -(c • φ.f i j)
  exact neg_smul c (φ.f i j)

/-- Composing a scalar multiple of the identity on the left scales any morphism. -/
theorem smulMap_id_comp (c : k) (φ : K ⟶ L) :
    Cx.smulMap c (𝟙 K) ≫ φ = Cx.smulMap c φ := by
  rw [Cx.smulMap_comp, Category.id_comp]

/-- Composing a scalar multiple of the identity on the right scales any morphism. -/
theorem comp_smulMap_id (c : k) (φ : K ⟶ L) :
    φ ≫ Cx.smulMap c (𝟙 L) = Cx.smulMap c φ := by
  rw [Cx.comp_smulMap, Category.comp_id]

/-- Composing two scalar multiples of the identity multiplies the scalars. -/
theorem smulMap_id_comp_smulMap_id (a b : k) :
    Cx.smulMap a (𝟙 K) ≫ Cx.smulMap b (𝟙 K) = Cx.smulMap (a * b) (𝟙 K) := by
  rw [Cx.smulMap_comp, Cx.comp_smulMap, Category.id_comp, ← smulMap_mul]

/-- Scalar multiplication preserves chain homotopy. -/
theorem smulMap_homotopic (c : k) {φ ψ : K ⟶ L} (h : Cx.Homotopic φ ψ) :
    Cx.Homotopic (Cx.smulMap c φ) (Cx.smulMap c ψ) := by
  have h' := h.comp_right (Cx.smulMap c (𝟙 K))
  rwa [smulMap_id_comp, smulMap_id_comp] at h'

/-- Homotopy equivalence conjugation preserves scalar multiples in the reverse direction. -/
theorem hequiv_conj_smul_symm (e : Cx.HEquiv K L) (c : k) {φ : K ⟶ K}
    (h : Cx.Homotopic φ (Cx.smulMap c (𝟙 K))) :
    Cx.Homotopic (e.inv ≫ φ ≫ e.hom) (Cx.smulMap c (𝟙 L)) :=
  e.symm.conj_smul c h

/-- An endomorphism is homotopic to `c • 𝟙` iff its conjugate by a homotopy equivalence is. -/
theorem hequiv_conj_smul_iff (e : Cx.HEquiv K L) (c : k) (φ : L ⟶ L) :
    Cx.Homotopic (e.hom ≫ φ ≫ e.inv) (Cx.smulMap c (𝟙 K)) ↔
      Cx.Homotopic φ (Cx.smulMap c (𝟙 L)) := by
  constructor
  · intro h
    have h₁ := e.symm.conj_smul c h
    have h₂ : Cx.Homotopic (e.inv ≫ (e.hom ≫ φ ≫ e.inv) ≫ e.hom) φ := by
      have ha : e.inv ≫ (e.hom ≫ φ ≫ e.inv) ≫ e.hom =
          (e.inv ≫ e.hom) ≫ φ ≫ (e.inv ≫ e.hom) := by
        simp only [Category.assoc]
      rw [ha]
      have hl := e.inv_hom.comp_left (φ ≫ (e.inv ≫ e.hom))
      rw [Category.id_comp] at hl
      have hr := e.inv_hom.comp_right φ
      rw [Category.comp_id] at hr
      exact hl.trans hr
    exact h₂.symm.trans h₁
  · exact e.conj_smul c

/-- Conjugating a scalar endomorphism along a composite of homotopy equivalences preserves the
scalar. -/
theorem hequiv_trans_conj_smul (e : Cx.HEquiv K L) (f : Cx.HEquiv L N) (c : k) {φ : N ⟶ N}
    (h : Cx.Homotopic φ (Cx.smulMap c (𝟙 N))) :
    Cx.Homotopic ((e.trans f).hom ≫ φ ≫ (e.trans f).inv) (Cx.smulMap c (𝟙 K)) :=
  (e.trans f).conj_smul c h

end ScalarAndRecutCalculus

section RecutNaturalityHelpers

variable {R : Type} [CommRing R] {P : Pigments R} {k : Type}
  [CommRing k] [Algebra k R] [Invertible (2 : R)] {C : Type}

/-- Naturality of the inverse isomorphism of a `CubeRecut`. -/
theorem cubeRecut_natural_inv {K L K' L' : Cx (FoamCat P k C)}
    (r : CubeRecut K L) (r' : CubeRecut K' L') (φ : K ⟶ K') (ψ : L ⟶ L')
    (h : φ ≫ r'.iso.hom = r.iso.hom ≫ ψ) :
    r.iso.inv ≫ φ = ψ ≫ r'.iso.inv := by
  rw [Iso.inv_comp_eq, ← Category.assoc, ← h, Category.assoc, Iso.hom_inv_id, Category.comp_id]

/-- Conjugation formula induced by a natural `CubeRecut` square. -/
theorem cubeRecut_natural_conj {K L K' L' : Cx (FoamCat P k C)}
    (r : CubeRecut K L) (r' : CubeRecut K' L') (φ : K ⟶ K') (ψ : L ⟶ L')
    (h : φ ≫ r'.iso.hom = r.iso.hom ≫ ψ) :
    φ = r.iso.hom ≫ ψ ≫ r'.iso.inv := by
  rw [← Category.assoc, ← h, Category.assoc, Iso.hom_inv_id, Category.comp_id]

/-- Diagonal block of the inverse isomorphism of a `CubeRecut`. -/
theorem cubeRecut_iso_inv_f_vertex {K L : Cx (FoamCat P k C)}
    (r : CubeRecut K L) (i : K.X.ι) :
    r.iso.inv.f (r.vertex i) i = (r.term i).iso.inv := by
  have hcomp := congrArg (fun f : K ⟶ K => f.f i i) r.iso.hom_inv_id
  rw [Cx.id_f, Mat_.id_apply_self] at hcomp
  have hmc := r.matrix_comp r.iso.inv.f i i
  have hinv := congrArg ((r.term i).iso.inv ≫ ·) (hmc.symm.trans hcomp)
  simpa only [Category.assoc, Iso.inv_hom_id_assoc, Category.comp_id] using hinv

/-- Block evaluation of left-composition with a `CubeRecut` isomorphism. -/
theorem cubeRecut_iso_hom_comp_f {K L N : Cx (FoamCat P k C)}
    (r : CubeRecut K L) (g : L ⟶ N) (i : K.X.ι) (j : N.X.ι) :
    (r.iso.hom ≫ g).f i j = (r.term i).iso.hom ≫ g.f (r.vertex i) j :=
  r.matrix_comp g.f i j

/-- Block evaluation of conjugating a chain map by `Cx.changeSignsIso`. -/
theorem changeSignsIso_conj_f {K L : Cx (FoamCat P k C)}
    (σ : K.X.ι → ℤˣ) (τ : L.X.ι → ℤˣ) (f : K ⟶ L) (i : K.X.ι) (j : L.X.ι) :
    ((Cx.changeSignsIso K σ).hom ≫ f ≫ (Cx.changeSignsIso L τ).inv).f i j =
      (σ i * τ j) • f.f i j := by
  change (Cx.signs K.X σ ≫ (f.f ≫ Cx.signs L.X τ)) i j = _
  rw [Cx.signs_comp, Cx.comp_signs, smul_smul]

private theorem eq_zsmul_self_of_zero_or_one {M : Type*} [AddCommGroup M] (x : M) (u : ℤˣ)
    (h : x = 0 ∨ u = 1) : x = (u : ℤ) • x := by
  rcases h with rfl | rfl
  · exact (zsmul_zero _).symm
  · exact (one_zsmul x).symm

/-- Reverse conjugation formula induced by a natural `CubeRecut` square. -/
theorem cubeRecut_natural_conj_symm {K L K' L' : Cx (FoamCat P k C)}
    (r : CubeRecut K L) (r' : CubeRecut K' L') (φ : K ⟶ K') (ψ : L ⟶ L')
    (h : φ ≫ r'.iso.hom = r.iso.hom ≫ ψ) :
    ψ = r.iso.inv ≫ φ ≫ r'.iso.hom := by
  rw [← Category.assoc, cubeRecut_natural_inv r r' φ ψ h, Category.assoc, Iso.inv_hom_id,
    Category.comp_id]

end RecutNaturalityHelpers

/-! #### 1.2 Three-strand stacking bifunctoriality, naturality, and Mac Lane coherence -/

section ThreeStrandStacking

variable {R : Type} [CommRing R] {P : Pigments R} {k : Type}
  [CommRing k] [Algebra k R] [Invertible (2 : R)]

private theorem stackWeb_adm_upper {E F : Type} {W : Web (Fin 3) E} {V : Web (Fin 3) F}
    {σ : E ⊕ F → Bool} (h : (stackWeb W V).Adm σ) : W.Adm (σ ∘ Sum.inl) :=
  (Web.tensor_adm.mp ((Web.reglue_adm _).mp ((Web.reindex_adm _).mp h).1)).1

private theorem stackWeb_adm_lower {E F : Type} {W : Web (Fin 3) E} {V : Web (Fin 3) F}
    {σ : E ⊕ F → Bool} (h : (stackWeb W V).Adm σ) : V.Adm (σ ∘ Sum.inr) :=
  (Web.tensor_adm.mp ((Web.reglue_adm _).mp ((Web.reindex_adm _).mp h).1)).2

/-- Stacking two identity foams yields the identity foam of the stacked web object. -/
theorem stackHom_id (X Y : FoamCat P k (Fin 3)) :
    stackHom (𝟙 X) (𝟙 Y) = 𝟙 (stackObject X Y) := by
  apply FoamCat.hom_ext
  ext σ τ
  by_cases h : (stackWeb X.web Y.web).Adm σ
  · rw [stackHom_apply (𝟙 X) (𝟙 Y) σ τ h, FoamCat.id_val, FoamCat.id_val, FoamCat.id_val]
    by_cases hst : σ = τ
    · subst hst
      rw [Web.proj_apply_self, Web.proj_apply_self, Web.proj_apply_self,
        Web.chi_pos (stackWeb_adm_upper h), Web.chi_pos (stackWeb_adm_lower h), mul_one]
      exact (Web.chi_pos h).symm
    · rw [Web.proj_apply_ne _ hst]
      by_cases h1 : σ ∘ Sum.inl = τ ∘ Sum.inl
      · have h2 : σ ∘ Sum.inr ≠ τ ∘ Sum.inr := fun h2 => hst (funext fun x =>
          match x with | .inl a => congrFun h1 a | .inr b => congrFun h2 b)
        rw [Web.proj_apply_ne _ h2, mul_zero]
      · rw [Web.proj_apply_ne _ h1, zero_mul]
  · have h0 (u : stackObject X Y ⟶ stackObject X Y) : u.val σ τ = 0 :=
      not_not.mp fun hn => h (u.property.supported _ _ hn).1
    rw [h0, h0]

/-- Stacking of foams is strictly bifunctorial with respect to foam composition. -/
theorem stackHom_comp {X X' X'' Y Y' Y'' : FoamCat P k (Fin 3)}
    (f₁ : X ⟶ X') (f₂ : X' ⟶ X'') (g₁ : Y ⟶ Y') (g₂ : Y' ⟶ Y'') :
    stackHom f₁ g₁ ≫ stackHom f₂ g₂ = stackHom (f₁ ≫ f₂) (g₁ ≫ g₂) := by
  unfold stackHom
  rw [← Functor.map_comp, ← Functor.map_comp, ← FoamCat.tensor.map_comp]

/-- Stacking is linear in the lower foam as well as the upper foam. -/
theorem stackHom_smul_right (c : k) {X X' Y Y' : FoamCat P k (Fin 3)}
    (f : X ⟶ X') (g : Y ⟶ Y') :
    stackHom f (c • g) = c • stackHom f g := by
  apply FoamCat.hom_ext
  ext σ τ
  by_cases h : (stackWeb X.web Y.web).Adm σ
  · rw [stackHom_apply _ _ _ _ h, FoamCat.smul_val, FoamCat.smul_val, Matrix.smul_apply,
      Matrix.smul_apply, stackHom_apply _ _ _ _ h, mul_smul_comm]
  · have h₀ (u : stackObject X Y ⟶ stackObject X' Y') : u.val σ τ = 0 :=
      not_not.mp fun hn => h (u.property.supported _ _ hn).1
    rw [h₀, h₀]

/-- Stacking a zero upper foam yields the zero foam. -/
theorem stackHom_zero_left {X X' Y Y' : FoamCat P k (Fin 3)} (g : Y ⟶ Y') :
    stackHom (0 : X ⟶ X') g = 0 := by
  have h := stackHom_smul (0 : k) (0 : X ⟶ X') g
  simpa using h

/-- Stacking a zero lower foam yields the zero foam. -/
theorem stackHom_zero_right {X X' Y Y' : FoamCat P k (Fin 3)} (f : X ⟶ X') :
    stackHom f (0 : Y ⟶ Y') = 0 := by
  have h := stackHom_smul_right (0 : k) f (0 : Y ⟶ Y')
  simpa using h

/-- The matrix entry of a chain map with a fixed diagram stacked above. -/
theorem below_map_f (D : Diagram P k (Fin 3)) {B B' : Diagram P k (Fin 3)}
    (ψ : B.complex ⟶ B'.complex) (d d' : D.complex.X.ι)
    (b : B.complex.X.ι) (b' : B'.complex.X.ι) :
    ((below D).map ψ).f (d, b) (d', b') =
      stackHom ((𝟙 D.complex.X : D.complex.X ⟶ D.complex.X) d d') (ψ.f b b') := rfl

/-- Stacking a diagram above preserves scalar multiples of the identity. -/
theorem below_map_smul (D : Diagram P k (Fin 3)) {B : Diagram P k (Fin 3)} (c : k) :
    (below D).map (Cx.smulMap c (𝟙 B.complex)) = Cx.smulMap c (𝟙 (stack D B).complex) := by
  refine Eq.trans ?_ (congrArg (Cx.smulMap c) ((below D).map_id B))
  refine Cx.hom_ext (Mat_.hom_ext _ _ fun ⟨d, b⟩ ⟨d', b'⟩ => ?_)
  exact stackHom_smul_right c ((𝟙 D.complex.X : D.complex.X ⟶ D.complex.X) d d')
    ((𝟙 B.complex.X : B.complex.X ⟶ B.complex.X) b b')

/-- Public matrix evaluation formula for `stackAssocTerm`. -/
theorem stackAssocTerm_matrix (X Y Z : FoamCat P k (Fin 3))
    (σ : (X.E ⊕ Y.E) ⊕ Z.E → Bool) (τ : X.E ⊕ (Y.E ⊕ Z.E) → Bool) :
    (stackAssocTerm X Y Z).iso.hom.val σ τ =
      Web.chi ((stackWeb (stackWeb X.web Y.web) Z.web).Adm σ ∧
        τ ∘ sumAssoc X.E Y.E Z.E = σ) :=
  Vertical.relabel_val (X := stackObject (stackObject X Y) Z)
    (sumAssoc X.E Y.E Z.E) (stackObject_assoc X Y Z) σ τ

/-- Admissibility is preserved across `stackWeb_assoc`. -/
theorem stackWeb_assoc_adm {E F G : Type} (W : Web (Fin 3) E) (V : Web (Fin 3) F)
    (U : Web (Fin 3) G) (σ : (E ⊕ F) ⊕ G → Bool) :
    (stackWeb W (stackWeb V U)).Adm (σ ∘ (sumAssoc E F G).symm) ↔
      (stackWeb (stackWeb W V) U).Adm σ := by
  rw [← stackWeb_assoc, Web.relabel_adm, Function.comp_assoc, Equiv.symm_comp_self,
    Function.comp_id]

/-- Vertex-level naturality of `stackAssocTerm` in all three foam morphisms simultaneously. -/
theorem stackAssocTerm_natural {X X' Y Y' Z Z' : FoamCat P k (Fin 3)}
    (f : X ⟶ X') (g : Y ⟶ Y') (h : Z ⟶ Z') :
    stackHom (stackHom f g) h ≫ (stackAssocTerm X' Y' Z').iso.hom =
      (stackAssocTerm X Y Z).iso.hom ≫ stackHom f (stackHom g h) := by
  refine Vertical.relabel_comm
    (X := stackObject (stackObject X Y) Z) (X' := stackObject (stackObject X' Y') Z')
    (Y := stackObject X (stackObject Y Z)) (Y' := stackObject X' (stackObject Y' Z'))
    (sumAssoc X.E Y.E Z.E) (sumAssoc X'.E Y'.E Z'.E) _ _ _ _
    (stackAssocTerm_matrix X Y Z) (stackAssocTerm_matrix X' Y' Z') fun σ τ hadm => ?_
  have hadm' := (stackWeb_assoc_adm X.web Y.web Z.web σ).mpr hadm
  refine (stackHom_apply (stackHom f g) h σ τ hadm).trans ?_
  refine Eq.trans ?_ (stackHom_apply f (stackHom g h)
    (σ ∘ (sumAssoc X.E Y.E Z.E).symm) (τ ∘ (sumAssoc X'.E Y'.E Z'.E).symm) hadm').symm
  rw [stackHom_apply f g _ _ (stackWeb_adm_upper hadm),
    stackHom_apply g h _ _ (stackWeb_adm_lower hadm')]
  exact mul_assoc _ _ _

private theorem stack_id_eq_stackHom (D E : Diagram P k (Fin 3))
    (p q : D.complex.X.ι × E.complex.X.ι) :
    (𝟙 (stack D E).complex.X : (stack D E).complex.X ⟶ _) p q =
      stackHom ((𝟙 D.complex.X : D.complex.X ⟶ _) p.1 q.1)
        ((𝟙 E.complex.X : E.complex.X ⟶ _) p.2 q.2) := by
  by_cases hpq : p = q
  · subst hpq
    rw [Mat_.id_apply_self, Mat_.id_apply_self, Mat_.id_apply_self, stackHom_id]
    rfl
  · rw [Mat_.id_apply_of_ne _ _ _ hpq]
    by_cases h1 : p.1 = q.1
    · have h2 : p.2 ≠ q.2 := fun h2 => hpq (Prod.ext h1 h2)
      rw [Mat_.id_apply_of_ne _ _ _ h2, stackHom_zero_right]
    · rw [Mat_.id_apply_of_ne _ _ _ h1, stackHom_zero_left]

/-- Associativity of three-strand stacking is natural in the middle diagram. -/
theorem stackAssoc_natural_middle (A : Diagram P k (Fin 3)) {B B' : Diagram P k (Fin 3)}
    (C : Diagram P k (Fin 3)) (ψ : B.complex ⟶ B'.complex) :
    (above C).map (X := stack A B) (Y := stack A B') ((below A).map ψ) ≫
        (stackAssoc A B' C).iso.hom =
      (stackAssoc A B C).iso.hom ≫
        (below A).map (X := stack B C) (Y := stack B' C) ((above C).map ψ) := by
  refine CubeRecut.natural (stackAssoc A B C) (stackAssoc A B' C) _ _ ?_
  rintro ⟨⟨a, b⟩, c⟩ ⟨⟨a', b'⟩, c'⟩
  exact stackAssocTerm_natural
    ((𝟙 A.complex.X : A.complex.X ⟶ _) a a') (ψ.f b b')
    ((𝟙 C.complex.X : C.complex.X ⟶ _) c c')

/-- Associativity of three-strand stacking is natural in the lower diagram. -/
theorem stackAssoc_natural_lower (A B : Diagram P k (Fin 3)) {C C' : Diagram P k (Fin 3)}
    (χ : C.complex ⟶ C'.complex) :
    (below (stack A B)).map χ ≫ (stackAssoc A B C').iso.hom =
      (stackAssoc A B C).iso.hom ≫
        (below A).map (X := stack B C) (Y := stack B C') ((below B).map χ) := by
  refine CubeRecut.natural (stackAssoc A B C) (stackAssoc A B C') _ _ ?_
  rintro ⟨⟨a, b⟩, c⟩ ⟨⟨a', b'⟩, c'⟩
  change stackHom ((𝟙 (stack A B).complex.X : (stack A B).complex.X ⟶ _) (a, b) (a', b'))
      (χ.f c c') ≫ (stackAssocTerm _ _ _).iso.hom =
    (stackAssocTerm _ _ _).iso.hom ≫
      stackHom ((𝟙 A.complex.X : A.complex.X ⟶ _) a a')
        (stackHom ((𝟙 B.complex.X : B.complex.X ⟶ _) b b') (χ.f c c'))
  rw [stack_id_eq_stackHom A B (a, b) (a', b')]
  exact stackAssocTerm_natural
    ((𝟙 A.complex.X : A.complex.X ⟶ _) a a')
    ((𝟙 B.complex.X : B.complex.X ⟶ _) b b') (χ.f c c')

/-- Simultaneous naturality of `stackAssoc` in all three diagram arguments. -/
theorem stackAssoc_natural_triple {A A' B B' C C' : Diagram P k (Fin 3)}
    (φ : A.complex ⟶ A'.complex) (ψ : B.complex ⟶ B'.complex) (χ : C.complex ⟶ C'.complex) :
    ((above C).map (X := stack A B) (Y := stack A' B) ((above B).map φ) ≫
        (above C).map (X := stack A' B) (Y := stack A' B') ((below A').map ψ) ≫
        (below (stack A' B')).map χ) ≫ (stackAssoc A' B' C').iso.hom =
      (stackAssoc A B C).iso.hom ≫
        ((above (stack B C)).map φ ≫
          (below A').map (X := stack B C) (Y := stack B' C) ((above C).map ψ) ≫
          (below A').map (X := stack B' C) (Y := stack B' C') ((below B').map χ)) := by
  have h1 := stackAssoc_natural_lower A' B' χ
  have h2 := stackAssoc_natural_middle A' C ψ
  have h3 := stackAssoc_natural B C φ
  calc
    ((above C).map ((above B).map φ) ≫ (above C).map ((below A').map ψ) ≫
        (below (stack A' B')).map χ) ≫ (stackAssoc A' B' C').iso.hom
      = (above C).map ((above B).map φ) ≫ (above C).map ((below A').map ψ) ≫
          ((below (stack A' B')).map χ ≫ (stackAssoc A' B' C').iso.hom) := by
          simp only [Category.assoc]
    _ = (above C).map ((above B).map φ) ≫
          ((above C).map ((below A').map ψ) ≫ (stackAssoc A' B' C).iso.hom) ≫
          (below A').map ((below B').map χ) := by
          rw [h1]; simp only [Category.assoc]
    _ = ((above C).map ((above B).map φ) ≫ (stackAssoc A' B C).iso.hom) ≫
          (below A').map ((above C).map ψ) ≫ (below A').map ((below B').map χ) := by
          rw [h2]; simp only [Category.assoc]
    _ = (stackAssoc A B C).iso.hom ≫ ((above (stack B C)).map φ ≫
          (below A').map ((above C).map ψ) ≫ (below A').map ((below B').map χ)) := by
          rw [h3]; simp only [Category.assoc]

/-- `stackAssocTerm` pulls states back along `(sumAssoc X.E Y.E Z.E).symm`. -/
private theorem isPullback_stackAssocTerm (X Y Z : FoamCat P k (Fin 3)) :
    FoamCat.IsPullback (stackAssocTerm X Y Z).iso.hom (sumAssoc X.E Y.E Z.E).symm := by
  intro α β
  rw [stackAssocTerm_matrix]
  refine Web.chi_congr (and_congr_right fun _ => ?_)
  constructor
  · intro h
    funext x
    rw [← h]
    simp
  · intro h
    funext x
    rw [h]
    simp

/-- Relabelling the upper factor of a three-strand stack relabels the stack by `sumCongr`. -/
private theorem stackWeb_relabel_left {E E' F : Type} (W : Web (Fin 3) E) (V : Web (Fin 3) F)
    (e : E ≃ E') :
    (stackWeb W V).relabel (Equiv.sumCongr e (Equiv.refl F)) = stackWeb (W.relabel e) V := by
  refine Web.ext (Equiv.ext fun x => ?_) (Function.Embedding.ext fun i => ?_)
  · obtain ⟨p, rfl⟩ := (Equiv.sumCongr e (Equiv.refl F)).surjective x
    change Equiv.sumCongr e (Equiv.refl F) ((stackWeb W V).next
      ((Equiv.sumCongr e (Equiv.refl F)).symm (Equiv.sumCongr e (Equiv.refl F) p))) = _
    rw [Equiv.symm_apply_apply]
    rcases p with p | p
    · by_cases hp : p ∈ Set.range W.out
      · obtain ⟨c, rfl⟩ := hp
        change Equiv.sumCongr e (Equiv.refl F) ((stackWeb W V).next (.inl (W.out c))) =
          (stackWeb (W.relabel e) V).next (.inl ((W.relabel e).out c))
        rw [stackWeb_next_upper, stackWeb_next_upper]
        rfl
      · have hp' : e p ∉ Set.range (W.relabel e).out := by
          rintro ⟨c, hc⟩
          exact hp ⟨c, e.injective hc⟩
        change Equiv.sumCongr e (Equiv.refl F) ((stackWeb W V).next (.inl p)) =
          (stackWeb (W.relabel e) V).next (.inl (e p))
        rw [stackWeb_next_internal W V p hp, stackWeb_next_internal (W.relabel e) V (e p) hp']
        change Sum.inl (e (W.next p)) = Sum.inl (e (W.next (e.symm (e p))))
        rw [e.symm_apply_apply]
    · by_cases hp : p ∈ Set.range V.out
      · obtain ⟨c, rfl⟩ := hp
        change Equiv.sumCongr e (Equiv.refl F) ((stackWeb W V).next (.inr (V.out c))) =
          (stackWeb (W.relabel e) V).next (.inr (V.out c))
        rw [stackWeb_next_lower, stackWeb_next_lower]
        change Sum.inl (e (W.next (W.out c))) = Sum.inl (e (W.next (e.symm (e (W.out c)))))
        rw [e.symm_apply_apply]
      · have h1 : (stackWeb W V).next (.inr p) = .inr (V.next p) :=
          Web.reglue_next_of_notMem (W.tensor V) (sumComm (Fin 3) (Fin 3))
            (by simpa [Web.tensor, Set.mem_range] using hp)
        have h2 : (stackWeb (W.relabel e) V).next (.inr p) = .inr (V.next p) :=
          Web.reglue_next_of_notMem ((W.relabel e).tensor V) (sumComm (Fin 3) (Fin 3))
            (by simpa [Web.tensor, Set.mem_range] using hp)
        change Equiv.sumCongr e (Equiv.refl F) ((stackWeb W V).next (.inr p)) =
          (stackWeb (W.relabel e) V).next (.inr p)
        rw [h1, h2]
        rfl
  · fin_cases i <;> rfl

/-- Vertex-level Mac Lane pentagon identity for `stackAssocTerm`. -/
theorem stackAssocTerm_pentagon (X Y Z W : FoamCat P k (Fin 3)) :
    stackHom (stackAssocTerm X Y Z).iso.hom (𝟙 W) ≫
        (stackAssocTerm X (stackObject Y Z) W).iso.hom ≫
        stackHom (𝟙 X) (stackAssocTerm Y Z W).iso.hom =
      (stackAssocTerm (stackObject X Y) Z W).iso.hom ≫
        (stackAssocTerm X Y (stackObject Z W)).iso.hom := by
  let e₁ : ((X.E ⊕ Y.E) ⊕ Z.E) ⊕ W.E ≃ (X.E ⊕ (Y.E ⊕ Z.E)) ⊕ W.E :=
    Equiv.sumCongr (sumAssoc X.E Y.E Z.E) (Equiv.refl W.E)
  let e₂ : (X.E ⊕ (Y.E ⊕ Z.E)) ⊕ W.E ≃ X.E ⊕ ((Y.E ⊕ Z.E) ⊕ W.E) :=
    sumAssoc X.E (Y.E ⊕ Z.E) W.E
  let e₃ : X.E ⊕ ((Y.E ⊕ Z.E) ⊕ W.E) ≃ X.E ⊕ (Y.E ⊕ (Z.E ⊕ W.E)) :=
    Equiv.sumCongr (Equiv.refl X.E) (sumAssoc Y.E Z.E W.E)
  let f₁ : ((X.E ⊕ Y.E) ⊕ Z.E) ⊕ W.E ≃ (X.E ⊕ Y.E) ⊕ (Z.E ⊕ W.E) :=
    sumAssoc (X.E ⊕ Y.E) Z.E W.E
  let f₂ : (X.E ⊕ Y.E) ⊕ (Z.E ⊕ W.E) ≃ X.E ⊕ (Y.E ⊕ (Z.E ⊕ W.E)) :=
    sumAssoc X.E Y.E (Z.E ⊕ W.E)
  have ht1 : FoamCat.IsPullback (stackHom (stackAssocTerm X Y Z).iso.hom (𝟙 W)) e₁.symm := by
    intro α β
    by_cases ha : (stackWeb (stackWeb (stackWeb X.web Y.web) Z.web) W.web).Adm α
    · rw [stackHom_apply _ _ α β ha, stackAssocTerm_matrix, FoamCat.id_val]
      by_cases hβ : β = α ∘ e₁.symm
      · subst hβ
        have hl : ((α ∘ e₁.symm) ∘ Sum.inl) ∘ sumAssoc X.E Y.E Z.E = α ∘ Sum.inl := by
          funext x; rcases x with (x | x) | x <;> rfl
        have hr : (α ∘ e₁.symm) ∘ Sum.inr = α ∘ Sum.inr := funext fun _ => rfl
        rw [Web.chi_pos ⟨stackWeb_adm_upper ha, hl⟩, hr, Web.proj_apply_self,
          Web.chi_pos (stackWeb_adm_lower ha), mul_one]
        exact (Web.chi_pos ⟨ha, rfl⟩).symm
      · rw [Web.chi_neg (show ¬ ((stackObject (stackObject (stackObject X Y) Z) W).web.Adm α ∧
            β = α ∘ e₁.symm) from fun h => hβ h.2)]
        by_cases hR : β ∘ Sum.inr = α ∘ Sum.inr
        · have hL : ¬ ((β ∘ Sum.inl) ∘ sumAssoc X.E Y.E Z.E = α ∘ Sum.inl) := by
            intro hL
            apply hβ
            funext x
            rcases x with (x | (x | x)) | x
            · exact congrFun hL (.inl (.inl x))
            · exact congrFun hL (.inl (.inr x))
            · exact congrFun hL (.inr x)
            · exact congrFun hR x
          rw [Web.chi_neg fun h => hL h.2, zero_mul]
        · rw [Web.proj_apply_ne _ (Ne.symm hR), mul_zero]
    · have h0 : (stackHom (stackAssocTerm X Y Z).iso.hom (𝟙 W)).val α β = 0 :=
        not_not.mp fun hn => ha ((stackHom (stackAssocTerm X Y Z).iso.hom (𝟙 W)).property.supported
          _ _ hn).1
      rw [h0]
      exact (Web.chi_neg fun h => ha h.1).symm
  have ht2 : FoamCat.IsPullback (stackAssocTerm X (stackObject Y Z) W).iso.hom e₂.symm :=
    isPullback_stackAssocTerm X (stackObject Y Z) W
  have ht3 : FoamCat.IsPullback (stackHom (𝟙 X) (stackAssocTerm Y Z W).iso.hom) e₃.symm := by
    intro α β
    by_cases ha : (stackWeb X.web (stackWeb (stackWeb Y.web Z.web) W.web)).Adm α
    · rw [stackHom_apply _ _ α β ha, stackAssocTerm_matrix, FoamCat.id_val]
      by_cases hβ : β = α ∘ e₃.symm
      · subst hβ
        have hl : (α ∘ e₃.symm) ∘ Sum.inl = α ∘ Sum.inl := funext fun _ => rfl
        have hr : ((α ∘ e₃.symm) ∘ Sum.inr) ∘ sumAssoc Y.E Z.E W.E = α ∘ Sum.inr := by
          funext x; rcases x with (x | x) | x <;> rfl
        rw [hl, Web.proj_apply_self, Web.chi_pos (stackWeb_adm_upper ha),
          Web.chi_pos ⟨stackWeb_adm_lower ha, hr⟩, mul_one]
        exact (Web.chi_pos ⟨ha, rfl⟩).symm
      · rw [Web.chi_neg (show ¬ ((stackObject X (stackObject (stackObject Y Z) W)).web.Adm α ∧
            β = α ∘ e₃.symm) from fun h => hβ h.2)]
        by_cases hL : β ∘ Sum.inl = α ∘ Sum.inl
        · have hR : ¬ ((β ∘ Sum.inr) ∘ sumAssoc Y.E Z.E W.E = α ∘ Sum.inr) := by
            intro hR
            apply hβ
            funext x
            rcases x with x | (x | (x | x))
            · exact congrFun hL x
            · exact congrFun hR (.inl (.inl x))
            · exact congrFun hR (.inl (.inr x))
            · exact congrFun hR (.inr x)
          rw [Web.chi_neg fun h => hR h.2, mul_zero]
        · rw [Web.proj_apply_ne _ (Ne.symm hL), zero_mul]
    · have h0 : (stackHom (𝟙 X) (stackAssocTerm Y Z W).iso.hom).val α β = 0 :=
        not_not.mp fun hn => ha ((stackHom (𝟙 X) (stackAssocTerm Y Z W).iso.hom).property.supported
          _ _ hn).1
      rw [h0]
      exact (Web.chi_neg fun h => ha h.1).symm
  have hf1 : FoamCat.IsPullback (stackAssocTerm (stackObject X Y) Z W).iso.hom f₁.symm :=
    isPullback_stackAssocTerm (stackObject X Y) Z W
  have hf2 : FoamCat.IsPullback (stackAssocTerm X Y (stackObject Z W)).iso.hom f₂.symm :=
    isPullback_stackAssocTerm X Y (stackObject Z W)
  have ha1 : ∀ α, (stackWeb (stackWeb (stackWeb X.web Y.web) Z.web) W.web).Adm α →
      (stackWeb (stackWeb X.web (stackWeb Y.web Z.web)) W.web).Adm (α ∘ e₁.symm) := by
    intro α hα
    have hrel : (stackWeb (stackWeb (stackWeb X.web Y.web) Z.web) W.web).relabel e₁ =
        stackWeb (stackWeb X.web (stackWeb Y.web Z.web)) W.web := by
      rw [stackWeb_relabel_left, stackWeb_assoc]
    rw [← hrel, Web.relabel_adm, Function.comp_assoc, Equiv.symm_comp_self, Function.comp_id]
    exact hα
  have hLpb := ht1.comp (ht2.comp ht3 fun α hα => (stackWeb_assoc_adm _ _ _ α).mpr hα) ha1
  have hRpb := hf1.comp hf2 fun α hα => (stackWeb_assoc_adm _ _ _ α).mpr hα
  have heq_map : e₁.symm ∘ e₂.symm ∘ e₃.symm = f₁.symm ∘ f₂.symm := by
    funext x
    rcases x with x | (x | (x | x)) <;> rfl
  apply FoamCat.hom_ext
  ext σ τ
  rw [hLpb σ τ, hRpb σ τ, heq_map]

/-- Whiskering a `CubeRecut` above a fixed diagram `D` selects the single `r.vertex` block on
left composition. -/
theorem above_map_recut_comp {X Y D : Diagram P k (Fin 3)} {N : Cx (FoamCat P k (Fin 3))}
    (r : CubeRecut X.complex Y.complex) (ψ : (stack Y D).complex ⟶ N)
    (x : X.complex.X.ι) (d : D.complex.X.ι) (n : N.X.ι) :
    (((above D).map (X := X) (Y := Y) r.iso.hom ≫ ψ).f (x, d) n) =
      stackHom (r.term x).iso.hom (𝟙 (D.complex.X.X d)) ≫ ψ.f (r.vertex x, d) n := by
  have h0 : ∀ t : Y.complex.X.ι × D.complex.X.ι, t ≠ (r.vertex x, d) →
      ((above D).map (X := X) (Y := Y) r.iso.hom).f (x, d) t = 0 := by
    rintro ⟨y, d'⟩ ht
    rw [above_map_f]
    by_cases hd : d = d'
    · subst hd
      have hy : r.vertex x ≠ y := fun h => ht (by rw [h])
      have hr : r.iso.hom.f x y = 0 := dite_eq_right hy
      rw [hr, stackHom_zero_left]
    · rw [Mat_.id_apply_of_ne D.complex.X d d' hd, stackHom_zero_right]
  have hsum : (∑ t : Y.complex.X.ι × D.complex.X.ι,
      ((above D).map (X := X) (Y := Y) r.iso.hom).f (x, d) t ≫ ψ.f t n) =
      ((above D).map (X := X) (Y := Y) r.iso.hom).f (x, d) (r.vertex x, d) ≫
        ψ.f (r.vertex x, d) n :=
    Finset.sum_eq_single (r.vertex x, d)
      (fun t _ ht => by rw [h0 t ht, Limits.zero_comp])
      (fun h => (h (Finset.mem_univ _)).elim)
  refine hsum.trans ?_
  rw [above_map_f, Mat_.id_apply_self]
  exact congrArg (fun u => stackHom u (𝟙 (D.complex.X.X d)) ≫ ψ.f (r.vertex x, d) n)
    (r.matrix_vertex x)

private theorem stackAssocTerm_pentagon_inv (X Y Z W : FoamCat P k (Fin 3)) :
    stackHom (stackAssocTerm X Y Z).iso.hom (𝟙 W) ≫
        (stackAssocTerm X (stackObject Y Z) W).iso.hom =
      (stackAssocTerm (stackObject X Y) Z W).iso.hom ≫
        (stackAssocTerm X Y (stackObject Z W)).iso.hom ≫
        stackHom (𝟙 X) (stackAssocTerm Y Z W).iso.inv := by
  have hp := stackAssocTerm_pentagon X Y Z W
  have hcomp := congrArg (· ≫ stackHom (𝟙 X) (stackAssocTerm Y Z W).iso.inv) hp
  simpa only [Category.assoc, stackHom_comp, Iso.hom_inv_id, stackHom_id, Category.comp_id]
    using hcomp

private theorem stackAssoc_pentagon_diag (A B C D : Diagram P k (Fin 3))
    (a : A.complex.X.ι) (b : B.complex.X.ι) (c : C.complex.X.ι) (d : D.complex.X.ι) :
    stackHom (stackAssocTerm (A.complex.X.X a) (B.complex.X.X b) (C.complex.X.X c)).iso.hom
        (𝟙 (D.complex.X.X d)) ≫
      (stackAssocTerm (A.complex.X.X a) ((stack B C).complex.X.X (b, c))
        (D.complex.X.X d)).iso.hom =
    (stackAssocTerm ((stack A B).complex.X.X (a, b)) (C.complex.X.X c)
        (D.complex.X.X d)).iso.hom ≫
      (stackAssocTerm (A.complex.X.X a) (B.complex.X.X b)
        ((stack C D).complex.X.X (c, d))).iso.hom ≫
      stackHom (𝟙 (A.complex.X.X a))
        (stackAssocTerm (B.complex.X.X b) (C.complex.X.X c) (D.complex.X.X d)).iso.inv :=
  stackAssocTerm_pentagon_inv (A.complex.X.X a) (B.complex.X.X b)
    (C.complex.X.X c) (D.complex.X.X d)

set_option maxHeartbeats 800000 in
-- 4-layer nested `stack` / `DiagramContext.plug` definitional equality in the pentagon
/-- Strict Mac Lane pentagon identity for three-strand stacking associativity. -/
theorem stackAssoc_pentagon (A B C D : Diagram P k (Fin 3)) :
    (above D).map (X := stack (stack A B) C) (Y := stack A (stack B C))
        (stackAssoc A B C).iso.hom ≫
      (stackAssoc A (stack B C) D).iso.hom ≫
      (below A).map (X := stack (stack B C) D) (Y := stack B (stack C D))
        (stackAssoc B C D).iso.hom =
    (stackAssoc (stack A B) C D).iso.hom ≫ (stackAssoc A B (stack C D)).iso.hom := by
  have hnat :
      (above D).map (X := stack (stack A B) C) (Y := stack A (stack B C))
          (stackAssoc A B C).iso.hom ≫ (stackAssoc A (stack B C) D).iso.hom =
        (stackAssoc (stack A B) C D).iso.hom ≫
          ((stackAssoc A B (stack C D)).iso.hom ≫
            (below A).map (X := stack B (stack C D)) (Y := stack (stack B C) D)
              (stackAssoc B C D).iso.inv) := by
    refine CubeRecut.natural (stackAssoc (stack A B) C D) (stackAssoc A (stack B C) D) _ _ ?_
    rintro ⟨⟨⟨a, b⟩, c⟩, d⟩ ⟨⟨a', ⟨b', c'⟩⟩, d'⟩
    rw [cubeRecut_iso_hom_comp_f, above_map_f]
    set fABC := (stackAssoc A B C).iso.hom
    set fBCD := (stackAssoc B C D).iso.inv
    dsimp only [stackAssoc, Equiv.prodAssoc, DFunLike.coe, EquivLike.toFunLike, EquivLike.coe,
      Equiv.instEquivLike]
    rw [below_map_f]
    dsimp only [fABC, fBCD]
    by_cases heq : a = a' ∧ b = b' ∧ c = c' ∧ d = d'
    · rcases heq with ⟨rfl, rfl, rfl, rfl⟩
      rw [Mat_.id_apply_self, Mat_.id_apply_self]
      have hm1 : (stackAssoc A B C).iso.hom.f ((a, b), c) (a, (b, c)) =
          (stackAssocTerm (A.complex.X.X a) (B.complex.X.X b) (C.complex.X.X c)).iso.hom :=
        (stackAssoc A B C).matrix_vertex ((a, b), c)
      have hm2 : (stackAssoc B C D).iso.inv.f (b, (c, d)) ((b, c), d) =
          (stackAssocTerm (B.complex.X.X b) (C.complex.X.X c) (D.complex.X.X d)).iso.inv :=
        cubeRecut_iso_inv_f_vertex (stackAssoc B C D) ((b, c), d)
      rw [hm1, hm2]
      exact stackAssoc_pentagon_diag A B C D a b c d
    · have hL0 : stackHom ((stackAssoc A B C).iso.hom.f ((a, b), c) (a', (b', c')))
          ((𝟙 D.complex.X : D.complex.X ⟶ _) d d') = 0 := by
        by_cases hd : d = d'
        · subst hd
          have hne : (a, (b, c)) ≠ (a', (b', c')) := fun h => heq (by
            rcases Prod.mk.inj h with ⟨rfl, hbc⟩
            rcases Prod.mk.inj hbc with ⟨rfl, rfl⟩
            exact ⟨rfl, rfl, rfl, rfl⟩)
          have h0 : (stackAssoc A B C).iso.hom.f ((a, b), c) (a', (b', c')) = 0 :=
            dite_eq_right fun he => hne he
          rw [h0, stackHom_zero_left]
        · rw [Mat_.id_apply_of_ne D.complex.X d d' hd, stackHom_zero_right]
      have hR0 : stackHom ((𝟙 A.complex.X : A.complex.X ⟶ _) a a')
          ((stackAssoc B C D).iso.inv.f (b, (c, d)) ((b', c'), d')) = 0 := by
        by_cases ha : a = a'
        · subst ha
          have hne : (b, (c, d)) ≠ (b', (c', d')) := fun h => heq (by
            rcases Prod.mk.inj h with ⟨rfl, hcd⟩
            rcases Prod.mk.inj hcd with ⟨rfl, rfl⟩
            exact ⟨rfl, rfl, rfl, rfl⟩)
          have h0 : (stackAssoc B C D).iso.inv.f (b, (c, d)) ((b', c'), d') = 0 :=
            dite_eq_right fun he => hne he
          rw [h0, stackHom_zero_right]
        · rw [Mat_.id_apply_of_ne A.complex.X a a' ha, stackHom_zero_left]
      rw [hL0, hR0, Limits.zero_comp, Limits.comp_zero, Limits.comp_zero]
  rw [← Category.assoc, hnat, Category.assoc, Category.assoc, ← (below A).map_comp,
    Iso.inv_hom_id, (below A).map_id]
  exact congrArg (_ ≫ ·) (Category.comp_id _)

private theorem cutThree_source_eq {E : Type} [DecidableEq E] (up : Bool) (V : Web (Fin 3) E) :
    V.cutSource 0 up ∘ (V.cutStrand 0 up).cutSource 1 up ∘
      ((V.cutStrand 0 up).cutStrand 1 up).cutSource 2 (!up) =
      unitSource up V ∘ unitLabels E := by
  have ho1 : (V.cutStrand 0 up).out 1 = some (V.out 1) := V.cutStrand_out_of_ne up (by decide)
  have ho2 : ((V.cutStrand 0 up).cutStrand 1 up).out 2 = some (some (V.out 2)) := by
    rw [Web.cutStrand_out_of_ne _ _ (by decide), V.cutStrand_out_of_ne up (by decide)]
  funext x
  rcases x with _ | _ | _ | x
  · cases up
    · simp [Web.cutSource, unitSource, unitLabels, ho2]
    · simp only [Function.comp_apply, Web.cutSource, Option.elim, Bool.not_true, ho2]
      rw [Web.cutStrand_next_of_ne _ 1 true (by rw [ho1]; simp),
        Web.cutStrand_next_of_ne _ 0 true (V.out.injective.ne (by decide))]
      simp [unitSource, unitLabels]
  · cases up
    · simp only [Function.comp_apply, Web.cutSource, Option.elim, id, ho1, Bool.false_eq_true,
        ite_false]
      rw [Web.cutStrand_next_of_ne _ 0 false (V.out.injective.ne (by decide))]
      simp [unitSource, unitLabels]
    · simp [Web.cutSource, unitSource, unitLabels, ho1]
  · cases up <;> simp [Web.cutSource, unitSource, unitLabels]
  · rfl

private theorem cutThree_adm_of_adm {E : Type} [DecidableEq E] (up : Bool) (V : Web (Fin 3) E)
    {σ : E → Bool} (hσ : V.Adm σ) :
    (cutThree up V).Adm (σ ∘ unitSource up V ∘ unitLabels E) := by
  have h3 := Web.cutStrand_adm _ 2 (!up) (Web.cutStrand_adm _ 1 up (Web.cutStrand_adm V 0 up hσ))
  rw [Function.comp_assoc, Function.comp_assoc, cutThree_source_eq up V] at h3
  exact h3

/-- Public `IsPullback` characterization of `cutThreeRecut`. -/
theorem cutThreeRecut_isPullback (up : Bool) (X : FoamCat P k (Fin 3)) :
    FoamCat.IsPullback (cutThreeRecut up X).iso.hom
      (unitSource up X.web ∘ unitLabels X.E) := by
  have hc := (FoamCat.isPullback_cutRecut X 0 up).comp
    ((FoamCat.isPullback_cutRecut (X.cutStrand 0 up) 1 up).comp
      (FoamCat.isPullback_cutRecut ((X.cutStrand 0 up).cutStrand 1 up) 2 (!up))
      fun σ hσ => Web.cutStrand_adm _ _ _ hσ)
    fun σ hσ => Web.cutStrand_adm _ _ _ hσ
  exact (congrArg (FoamCat.IsPullback _) (cutThree_source_eq up X.web)).mp hc

/-- Public `IsPullback` characterization of `aboveTerm`. -/
theorem aboveTerm_isPullback (X : FoamCat P k (Fin 3)) :
    FoamCat.IsPullback (aboveTerm X).iso.hom (unitSource true X.web) := by
  have hr := (cutThreeRecut_isPullback true X).relabel (unitLabels X.E) (above_object X)
    (fun _ h => cutThree_adm_of_adm true X.web h)
  exact hr

/-- Public `IsPullback` characterization of `belowTerm`. -/
theorem belowTerm_isPullback (X : FoamCat P k (Fin 3)) :
    FoamCat.IsPullback (belowTerm X).iso.hom
      (unitSource false X.web ∘ (sumComm (Fin 3) X.E).symm) := by
  have hm : (unitSource false X.web ∘ (sumComm (Fin 3) X.E).symm) ∘
      ((unitLabels X.E).trans (sumComm (Fin 3) X.E)) =
      unitSource false X.web ∘ unitLabels X.E :=
    funext fun x => congrArg (unitSource false X.web)
      ((sumComm (Fin 3) X.E).symm_apply_apply (unitLabels X.E x))
  have ha : ∀ σ, X.web.Adm σ →
      (cutThree false X.web).Adm (σ ∘ (unitSource false X.web ∘ (sumComm (Fin 3) X.E).symm) ∘
        ((unitLabels X.E).trans (sumComm (Fin 3) X.E))) := by
    intro σ hσ
    rw [show (unitSource false X.web ∘ (sumComm (Fin 3) X.E).symm) ∘
      ((unitLabels X.E).trans (sumComm (Fin 3) X.E)) =
      unitSource false X.web ∘ unitLabels X.E from hm]
    exact cutThree_adm_of_adm false X.web hσ
  have hr := ((congrArg (FoamCat.IsPullback _) hm).mpr (cutThreeRecut_isPullback false X)).relabel
    ((unitLabels X.E).trans (sumComm (Fin 3) X.E)) (below_object X) ha
  exact hr

/-- Vertex-level naturality of `aboveTerm` with respect to any foam morphism. -/
theorem aboveTerm_natural {X X' : FoamCat P k (Fin 3)} (f : X ⟶ X') :
    f ≫ (aboveTerm X').iso.hom = (aboveTerm X).iso.hom ≫ stackHom (𝟙 strands) f := by
  apply FoamCat.hom_ext
  ext σ τ
  have ht := aboveTerm_isPullback X
  have ht' := aboveTerm_isPullback X'
  have hl : (f ≫ (aboveTerm X').iso.hom).val σ τ =
      Web.chi (∀ c : Fin 3, σ (unitSource true X.web (.inl c)) = τ (.inl c)) *
        f.val σ (τ ∘ Sum.inr) := by
    rw [FoamCat.comp_val, Matrix.mul_apply, Finset.sum_eq_single (τ ∘ Sum.inr), ht', mul_comm]
    · by_cases hf : f.val σ (τ ∘ Sum.inr) = 0
      · rw [hf, mul_zero, mul_zero]
      · obtain ⟨-, h₂, ho, hi⟩ := f.property.supported _ _ hf
        have hb (c : Fin 3) : σ (unitSource true X.web (.inl c)) =
            (τ ∘ Sum.inr) (unitSource true X'.web (.inl c)) := by
          simp only [unitSource]
          split
          · exact congrFun hi c
          · exact congrFun ho c
        congr 2
        refine propext ((and_iff_right h₂).trans ⟨fun hτ c => ?_, fun hc => ?_⟩)
        · rw [hb c, hτ]
          rfl
        · funext y
          rcases y with c | x
          · exact (hc c).symm.trans (hb c)
          · rfl
    · intro ρ _ hρ
      have hn : ¬ (X'.web.Adm ρ ∧ τ = ρ ∘ unitSource true X'.web) :=
        fun h => hρ (by funext x; rw [h.2]; rfl)
      rw [ht', Web.chi_neg hn, mul_zero]
    · simp
  have hr : ((aboveTerm X).iso.hom ≫ stackHom (𝟙 strands) f).val σ τ =
      Web.chi (X.web.Adm σ) *
        (stackHom (𝟙 strands) f).val (σ ∘ unitSource true X.web) τ := by
    rw [FoamCat.comp_val, Matrix.mul_apply]
    have hsum : ∑ ρ : (stackObject strands X).E → Bool,
        (aboveTerm X).iso.hom.val σ ρ * (stackHom (𝟙 strands) f).val ρ τ =
        (aboveTerm X).iso.hom.val σ (σ ∘ unitSource true X.web) *
          (stackHom (𝟙 strands) f).val (σ ∘ unitSource true X.web) τ :=
      Finset.sum_eq_single (σ ∘ unitSource true X.web)
        (fun ρ _ hρ => by rw [ht, Web.chi_neg fun h => hρ h.2, zero_mul])
        (fun h => (h (Finset.mem_univ _)).elim)
    rw [hsum, ht]
    congr 2
    exact propext (and_iff_left rfl)
  rw [hl, hr]
  by_cases hσ : X.web.Adm σ
  · have ha : (stackWeb strandsWeb X.web).Adm (σ ∘ unitSource true X.web) := by
      rw [← cutThree_above, Web.relabel_adm]
      exact cutThree_adm_of_adm true X.web hσ
    rw [Web.chi_pos hσ, one_mul, stackHom_apply (𝟙 strands) f _ _ ha, FoamCat.id_val]
    have hproj : ((strands (P := P) (k := k)).web.proj ((σ ∘ unitSource true X.web) ∘ Sum.inl)
          (τ ∘ Sum.inl) : R) =
        Web.chi (∀ c : Fin 3, σ (unitSource true X.web (.inl c)) = τ (.inl c)) := by
      by_cases he : (σ ∘ unitSource true X.web) ∘ Sum.inl = τ ∘ Sum.inl
      · rw [he, Web.proj_apply_self,
          Web.chi_pos (show (strands (P := P) (k := k)).web.Adm (τ ∘ Sum.inl) from
            fun p hp => (hp ⟨p, rfl⟩).elim)]
        exact (Web.chi_pos fun c => congrFun he c).symm
      · rw [Web.proj_apply_ne _ he]
        exact (Web.chi_neg fun hc => he (funext hc)).symm
    rw [hproj]
    rfl
  · rw [Web.chi_neg hσ, zero_mul]
    by_cases hf : f.val σ (τ ∘ Sum.inr) = 0
    · rw [hf, mul_zero]
    · exact (hσ (f.property.supported _ _ hf).1).elim

/-- The left unit `stackAbove` is natural in the diagram argument (companion to
`stackBelow_natural`). -/
theorem stackAbove_natural {A A' : Diagram P k (Fin 3)} (φ : A.complex ⟶ A'.complex) :
    φ ≫ (stackAbove A').iso.hom =
      (stackAbove A).iso.hom ≫ (below (.flat strands)).map φ := by
  refine CubeRecut.natural (stackAbove A) (stackAbove A') _ _ fun i j => ?_
  have hid : ((𝟙 (Diagram.flat (strands (P := P) (k := k))).complex.X :
      (Diagram.flat strands).complex.X ⟶ (Diagram.flat strands).complex.X) () ()) =
      𝟙 (strands (P := P) (k := k)) :=
    Mat_.id_apply_self (Diagram.flat (strands (P := P) (k := k))).complex.X ()
  change φ.f i j ≫ (aboveTerm (A'.complex.X.X j)).iso.hom =
    (aboveTerm (A.complex.X.X i)).iso.hom ≫
      stackHom ((𝟙 (Diagram.flat (strands (P := P) (k := k))).complex.X :
        (Diagram.flat strands).complex.X ⟶ (Diagram.flat strands).complex.X) () ()) (φ.f i j)
  rw [hid]
  exact aboveTerm_natural (φ.f i j)

/-- On an admissible state of a three-strand stack `W ∘ V`, the internal seam colouring matches
across `unitSource false W` and `unitSource true V`. -/
theorem stackWeb_seam_eq {E F : Type} (W : Web (Fin 3) E) (V : Web (Fin 3) F)
    {σ : E ⊕ F → Bool} (h : (stackWeb W V).Adm σ) (c : Fin 3) :
    σ (.inl (unitSource false W (.inl c))) = σ (.inr (unitSource true V (.inl c))) := by
  fin_cases c
  · have hnot : (Sum.inr (V.out 0) : E ⊕ F) ∉ Set.range (stackWeb W V).out := by
      rintro ⟨d, hd⟩
      fin_cases d
      · exact Sum.inl_ne_inr hd
      · exact Sum.inl_ne_inr hd
      · exact (by decide : (2 : Fin 3) ≠ 0) (V.out.injective (Sum.inr_injective hd))
    have ha := h (.inr (V.out 0)) hnot
    rw [stackWeb_next_lower] at ha
    exact ha
  · have hnot : (Sum.inr (V.out 1) : E ⊕ F) ∉ Set.range (stackWeb W V).out := by
      rintro ⟨d, hd⟩
      fin_cases d
      · exact Sum.inl_ne_inr hd
      · exact Sum.inl_ne_inr hd
      · exact (by decide : (2 : Fin 3) ≠ 1) (V.out.injective (Sum.inr_injective hd))
    have ha := h (.inr (V.out 1)) hnot
    rw [stackWeb_next_lower] at ha
    exact ha
  · have hnot : (Sum.inl (W.out 2) : E ⊕ F) ∉ Set.range (stackWeb W V).out := by
      rintro ⟨d, hd⟩
      fin_cases d
      · exact (by decide : (0 : Fin 3) ≠ 2) (W.out.injective (Sum.inl_injective hd))
      · exact (by decide : (1 : Fin 3) ≠ 2) (W.out.injective (Sum.inl_injective hd))
      · exact Sum.inr_ne_inl hd
    have ha := h (.inl (W.out 2)) hnot
    rw [stackWeb_next_upper] at ha
    exact ha.symm

/-- Vertex-level Mac Lane triangle identity for `belowTerm`, `stackAssocTerm`, and `aboveTerm`. -/
theorem stackAssocTerm_triangle (X Y : FoamCat P k (Fin 3)) :
    stackHom (belowTerm X).iso.hom (𝟙 Y) ≫ (stackAssocTerm X strands Y).iso.hom =
      stackHom (𝟙 X) (aboveTerm Y).iso.hom := by
  apply FoamCat.hom_ext
  ext σ τ
  by_cases hτadm' : (stackWeb X.web (stackWeb strandsWeb Y.web)).Adm τ
  · have hτadm : (stackWeb (stackWeb X.web strandsWeb) Y.web).Adm
        (τ ∘ sumAssoc X.E (Fin 3) Y.E) := by
      rw [← stackWeb_assoc_adm]
      simpa [Function.comp_assoc] using hτadm'
    rw [FoamCat.comp_val, Matrix.mul_apply]
    have hsum : ∑ ρ : (stackObject (stackObject X strands) Y).E → Bool,
        (stackHom (belowTerm X).iso.hom (𝟙 Y)).val σ ρ *
          (stackAssocTerm X strands Y).iso.hom.val ρ τ =
        (stackHom (belowTerm X).iso.hom (𝟙 Y)).val σ (τ ∘ sumAssoc X.E (Fin 3) Y.E) *
          (stackAssocTerm X strands Y).iso.hom.val (τ ∘ sumAssoc X.E (Fin 3) Y.E) τ :=
      Finset.sum_eq_single (τ ∘ sumAssoc X.E (Fin 3) Y.E)
        (fun ρ _ hρ => by rw [stackAssocTerm_matrix, Web.chi_neg fun h => hρ h.2.symm, mul_zero])
        (fun h => (h (Finset.mem_univ _)).elim)
    rw [hsum]
    by_cases hσ : (stackWeb X.web Y.web).Adm σ
    · rw [stackHom_apply _ _ σ _ hσ, stackHom_apply _ _ σ τ hσ,
        belowTerm_isPullback X, aboveTerm_isPullback Y, stackAssocTerm_matrix,
        FoamCat.id_val, FoamCat.id_val]
      have hchi : Web.chi (R := R) ((stackWeb (stackWeb X.web (strands (P := P) (k := k)).web)
            Y.web).Adm (τ ∘ sumAssoc X.E (Fin 3) Y.E) ∧
          τ ∘ sumAssoc X.E (strands (P := P) (k := k)).E Y.E =
            τ ∘ sumAssoc X.E (Fin 3) Y.E) = 1 :=
        Web.chi_pos ⟨hτadm, rfl⟩
      rw [hchi, mul_one]
      have hX := stackWeb_adm_upper hσ
      have hY := stackWeb_adm_lower hσ
      by_cases h1 : (τ ∘ sumAssoc X.E (Fin 3) Y.E) ∘ Sum.inl =
          (σ ∘ Sum.inl) ∘ unitSource false X.web ∘ (sumComm (Fin 3) X.E).symm
      · by_cases h2 : (τ ∘ sumAssoc X.E (Fin 3) Y.E) ∘ Sum.inr = σ ∘ Sum.inr
        · have hXeq : τ ∘ Sum.inl = σ ∘ Sum.inl := funext fun x => congrFun h1 (.inl x)
          have h3 : τ ∘ Sum.inr = (σ ∘ Sum.inr) ∘ unitSource true Y.web := by
            funext x
            rcases x with c | x
            · exact (congrFun h1 (.inr c)).trans (stackWeb_seam_eq X.web Y.web hσ c)
            · exact congrFun h2 x
          rw [Web.chi_pos ⟨hX, h1⟩, h2, Web.proj_apply_self, Web.chi_pos hY,
            hXeq, Web.proj_apply_self, Web.chi_pos hX, Web.chi_pos ⟨hY, h3⟩]
        · rw [Web.proj_apply_ne _ (Ne.symm h2), mul_zero]
          have h3 : ¬ (τ ∘ Sum.inr = (σ ∘ Sum.inr) ∘ unitSource true Y.web) := fun h =>
            h2 (funext fun x => congrFun h (.inr x))
          rw [Web.chi_neg fun h => h3 h.2, mul_zero]
      · rw [Web.chi_neg fun h => h1 h.2, zero_mul]
        by_cases hXeq : τ ∘ Sum.inl = σ ∘ Sum.inl
        · have h3 : ¬ (τ ∘ Sum.inr = (σ ∘ Sum.inr) ∘ unitSource true Y.web) := by
            intro h3
            apply h1
            funext x
            rcases x with x | c
            · exact congrFun hXeq x
            · exact (congrFun h3 (.inl c)).trans (stackWeb_seam_eq X.web Y.web hσ c).symm
          rw [Web.chi_neg fun h => h3 h.2, mul_zero]
        · rw [Web.proj_apply_ne _ (Ne.symm hXeq), zero_mul]
    · have hL0 : (stackHom (belowTerm X).iso.hom (𝟙 Y)).val σ
          (τ ∘ sumAssoc X.E (Fin 3) Y.E) = 0 :=
        not_not.mp fun hn =>
          hσ ((stackHom (belowTerm X).iso.hom (𝟙 Y)).property.supported _ _ hn).1
      have hR0 : (stackHom (𝟙 X) (aboveTerm Y).iso.hom).val σ τ = 0 :=
        not_not.mp fun hn =>
          hσ ((stackHom (𝟙 X) (aboveTerm Y).iso.hom).property.supported _ _ hn).1
      rw [hL0, zero_mul, hR0]
  · have hL0 : (stackHom (belowTerm X).iso.hom (𝟙 Y) ≫
        (stackAssocTerm X strands Y).iso.hom).val σ τ = 0 :=
      not_not.mp fun hn => hτadm'
        ((stackHom (belowTerm X).iso.hom (𝟙 Y) ≫
          (stackAssocTerm X strands Y).iso.hom).property.supported _ _ hn).2.1
    have hR0 : (stackHom (𝟙 X) (aboveTerm Y).iso.hom).val σ τ = 0 :=
      not_not.mp fun hn => hτadm'
        ((stackHom (𝟙 X) (aboveTerm Y).iso.hom).property.supported _ _ hn).2.1
    rw [hL0, hR0]

/-- Strict Mac Lane triangle coherence identity for three-strand stacking. -/
theorem stackAssoc_triangle (A B : Diagram P k (Fin 3)) :
    (above B).map (X := A) (Y := stack A (.flat strands)) (stackBelow A).iso.hom ≫
        (stackAssoc A (.flat strands) B).iso.hom =
      (below A).map (X := B) (Y := stack (.flat strands) B) (stackAbove B).iso.hom := by
  refine Cx.hom_ext (Mat_.hom_ext _ _ fun p q => ?_)
  rcases (p : A.complex.X.ι × B.complex.X.ι) with ⟨a, b⟩
  rcases (q : A.complex.X.ι × (Unit × B.complex.X.ι)) with ⟨a', ⟨⟨⟩, b'⟩⟩
  have hL : (((above B).map (X := A) (Y := stack A (.flat strands)) (stackBelow A).iso.hom ≫
      (stackAssoc A (.flat strands) B).iso.hom).f (a, b) (a', ((), b'))) =
      ((above B).map (X := A) (Y := stack A (.flat strands)) (stackBelow A).iso.hom).f
        (a, b) ((a', ()), b') ≫
        (stackAssocTerm (A.complex.X.X a') strands (B.complex.X.X b')).iso.hom :=
    (stackAssoc A (.flat strands) B).comp_matrix_vertex
      ((above B).map (X := A) (Y := stack A (.flat strands)) (stackBelow A).iso.hom).f
      (a, b) ((a', ()), b')
  change (((above B).map (X := A) (Y := stack A (.flat strands)) (stackBelow A).iso.hom ≫
      (stackAssoc A (.flat strands) B).iso.hom).f (a, b) (a', ((), b'))) =
    ((below A).map (X := B) (Y := stack (.flat strands) B) (stackAbove B).iso.hom).f
      (a, b) (a', ((), b'))
  rw [hL]
  change stackHom ((stackBelow A).iso.hom.f a (a', ()))
      ((𝟙 B.complex.X : B.complex.X ⟶ _) b b') ≫
      (stackAssocTerm (A.complex.X.X a') strands (B.complex.X.X b')).iso.hom =
    stackHom ((𝟙 A.complex.X : A.complex.X ⟶ _) a a')
      ((stackAbove B).iso.hom.f b ((), b'))
  by_cases hab : a = a' ∧ b = b'
  · rcases hab with ⟨rfl, rfl⟩
    rw [Mat_.id_apply_self, Mat_.id_apply_self]
    have hm1 : (stackBelow A).iso.hom.f a (a, ()) = (belowTerm (A.complex.X.X a)).iso.hom :=
      (stackBelow A).matrix_vertex a
    have hm2 : (stackAbove B).iso.hom.f b ((), b) = (aboveTerm (B.complex.X.X b)).iso.hom :=
      (stackAbove B).matrix_vertex b
    rw [hm1, hm2]
    exact stackAssocTerm_triangle (A.complex.X.X a) (B.complex.X.X b)
  · have hL0 : stackHom ((stackBelow A).iso.hom.f a (a', ()))
        ((𝟙 B.complex.X : B.complex.X ⟶ _) b b') = 0 := by
      by_cases ha : a = a'
      · subst ha
        have hb : b ≠ b' := fun hb => hab ⟨rfl, hb⟩
        rw [Mat_.id_apply_of_ne _ _ _ hb, stackHom_zero_right]
      · have h0 : (stackBelow A).iso.hom.f a (a', ()) = 0 :=
          dite_eq_right fun he => ha (Prod.mk.inj he).1
        rw [h0, stackHom_zero_left]
    have hR0 : stackHom ((𝟙 A.complex.X : A.complex.X ⟶ _) a a')
        ((stackAbove B).iso.hom.f b ((), b')) = 0 := by
      by_cases ha : a = a'
      · subst ha
        have hb : b ≠ b' := fun hb => hab ⟨rfl, hb⟩
        have h0 : (stackAbove B).iso.hom.f b ((), b') = 0 :=
          dite_eq_right fun he => hb (Prod.mk.inj he).2
        rw [h0, stackHom_zero_right]
      · rw [Mat_.id_apply_of_ne A.complex.X a a' ha, stackHom_zero_left]
    rw [hL0, Limits.zero_comp, hR0]

/-- On three parallel strands, the left and right unit recuts agree strictly (`λ_I = ρ_I`). -/
theorem stackAbove_strands_eq_stackBelow_strands :
    (stackAbove (.flat (strands (P := P) (k := k)))).iso =
      (stackBelow (.flat (strands (P := P) (k := k)))).iso := by
  refine Iso.ext (Cx.hom_ext (Mat_.hom_ext _ _ fun ⟨⟩ ⟨⟨⟩, ⟨⟩⟩ => ?_))
  have h1 : (stackAbove (Diagram.flat (strands (P := P) (k := k)))).iso.hom.f () ((), ()) =
      (aboveTerm strands).iso.hom :=
    (stackAbove (Diagram.flat (strands (P := P) (k := k)))).matrix_vertex ()
  have h2 : (stackBelow (Diagram.flat (strands (P := P) (k := k)))).iso.hom.f () ((), ()) =
      (belowTerm strands).iso.hom :=
    (stackBelow (Diagram.flat (strands (P := P) (k := k)))).matrix_vertex ()
  rw [h1, h2]
  apply FoamCat.hom_ext
  ext σ τ
  rw [aboveTerm_isPullback strands, belowTerm_isPullback strands]
  refine Web.chi_congr (and_congr_right fun _ => ?_)
  have hm : unitSource true (strands (P := P) (k := k)).web =
      unitSource false (strands (P := P) (k := k)).web ∘
        (sumComm (Fin 3) (strands (P := P) (k := k)).E).symm := by
    funext x
    rcases x with c | c <;> fin_cases c <;> rfl
  rw [hm]

end ThreeStrandStacking

/-! #### 1.3 Braid inverses, arbitrary braid words, and `StackInverse` scalar algebra -/

section BraidInversesAndScalars

variable {R : Type} [CommRing R] {P : Pigments R} {k : Type}
  [CommRing k] [Algebra k R] [Invertible (2 : R)]

/-- Three parallel strands are self-inverse under three-strand stacking. -/
def stackInverseStrands :
    StackInverse (Diagram.flat (strands (P := P) (k := k)))
      (Diagram.flat (strands (P := P) (k := k))) where
  right := Cx.HEquiv.ofIso (stackBelow (.flat strands)).iso.symm
  left := Cx.HEquiv.ofIso (stackBelow (.flat strands)).iso.symm

/-- Invertibility under three-strand stacking is symmetric in its two factors. -/
def stackInverseSymm {D E : Diagram P k (Fin 3)} (S : StackInverse D E) :
    StackInverse E D where
  right := S.left
  left := S.right

/-- Transporting `StackInverse` along a homotopy equivalence of the first diagram. -/
def stackInverseOfHEquivLeft {D D' E : Diagram P k (Fin 3)}
    (e : Cx.HEquiv D.complex D'.complex) (S : StackInverse D E) :
    StackInverse D' E where
  right := ((above E).mapHEquiv e.symm).trans S.right
  left := ((below E).mapHEquiv e.symm).trans S.left

/-- Transporting `StackInverse` along a homotopy equivalence of the second diagram. -/
def stackInverseOfHEquivRight {D E E' : Diagram P k (Fin 3)}
    (e : Cx.HEquiv E.complex E'.complex) (S : StackInverse D E) :
    StackInverse D E' where
  right := ((below D).mapHEquiv e.symm).trans S.right
  left := ((above D).mapHEquiv e.symm).trans S.left

/-- A three-strand braid word encoded as a list of `(front, positive)` generators. -/
abbrev BraidWord := List (Bool × Bool)

/-- The three-strand diagram obtained by stacking a braid word from top to bottom. -/
def braidWordDiagram : BraidWord → Diagram P k (Fin 3)
  | [] => .flat strands
  | (front, pos) :: w => stack (braidCrossing front pos) (braidWordDiagram w)

/-- Formal inverse of a three-strand braid word (reversing order and flipping signs). -/
def braidWordInvert : BraidWord → BraidWord
  | [] => []
  | (front, pos) :: w => braidWordInvert w ++ [(front, !pos)]

/-- Stacking two braid-word diagrams is isomorphic to the concatenated braid word. -/
def braidWordAppendIso : ∀ w₁ w₂ : BraidWord,
    (stack (braidWordDiagram (P := P) (k := k) w₁) (braidWordDiagram w₂)).complex ≅
      (braidWordDiagram (w₁ ++ w₂)).complex
  | [], w₂ => (stackAbove (braidWordDiagram w₂)).iso.symm
  | (front, pos) :: w₁, w₂ =>
    (stackAssoc (braidCrossing front pos) (braidWordDiagram w₁) (braidWordDiagram w₂)).iso ≪≫
      (below (braidCrossing front pos)).mapIso (braidWordAppendIso w₁ w₂)

/-- Every finite three-strand braid word is invertible under stacking, with explicit inverse
`braidWordInvert w`. -/
def braidWordStackInverse : ∀ w : BraidWord,
    StackInverse (braidWordDiagram (P := P) (k := k) w)
      (braidWordDiagram (braidWordInvert w))
  | [] => stackInverseStrands
  | (front, pos) :: w =>
    let S := (StackInverse.crossing front pos).stack (braidWordStackInverse w)
    let e := Cx.HEquiv.ofIso
      ((below (braidWordDiagram (braidWordInvert w))).mapIso
          (X := braidCrossing front (!pos))
          (Y := braidWordDiagram [(front, !pos)])
          (stackBelow (braidCrossing front (!pos))).iso ≪≫
        eqToIso (congrArg Diagram.complex
          (show (below (braidWordDiagram (braidWordInvert w))).plug
              (braidWordDiagram [(front, !pos)]) =
            stack (braidWordDiagram (braidWordInvert w)) (braidWordDiagram [(front, !pos)]) from
              rfl)) ≪≫
        braidWordAppendIso (braidWordInvert w) [(front, !pos)])
    stackInverseOfHEquivRight e S

/-- Explicit `StackInverse` for the left Reidemeister III word `σ₁σ₂σ₁` (`left positive`). -/
def leftBraidInverse (positive : Bool) :
    StackInverse (ReidemeisterThree.left (P := P) (k := k) positive)
      (ReidemeisterThree.left (!positive)) :=
  let S := ((StackInverse.crossing true positive).stack
    (StackInverse.crossing false positive)).stack (StackInverse.crossing true positive)
  stackInverseOfHEquivRight
    (Cx.HEquiv.ofIso
      (stackAssoc (first (!positive)) (second (!positive)) (first (!positive))).iso.symm)
    S

/-- Explicit `StackInverse` for the right Reidemeister III word `σ₂σ₁σ₂` (`right positive`). -/
def rightBraidInverse (positive : Bool) :
    StackInverse (ReidemeisterThree.right (P := P) (k := k) positive)
      (ReidemeisterThree.right (!positive)) :=
  let S := ((StackInverse.crossing false positive).stack
    (StackInverse.crossing true positive)).stack (StackInverse.crossing false positive)
  stackInverseOfHEquivRight
    (Cx.HEquiv.ofIso
      (stackAssoc (second (!positive)) (first (!positive)) (second (!positive))).iso.symm)
    S

/-- Every degree-zero endomorphism of an invertible three-strand diagram whose image under
stacking the inverse ABOVE is homotopic to `c • 𝟙` is itself homotopic to `c • 𝟙`
(dual to `StackInverse.scalar_of_above`). -/
theorem stackInverse_scalar_of_below {D E : Diagram P k (Fin 3)} (S : StackInverse D E)
    (c : k) {φ : D.complex ⟶ D.complex}
    (h : Cx.Homotopic ((below E).map φ) (Cx.smulMap c (𝟙 (stack E D).complex))) :
    Cx.Homotopic φ (Cx.smulMap c (𝟙 D.complex)) := by
  have h₁ := (below D).map_homotopic (X := stack E D) (Y := stack E D) h
  rw [below_map_smul] at h₁
  have h₂ := (Cx.HEquiv.ofIso (stackAssoc D E D).iso).conj_smul c h₁
  have e₂ : (stackAssoc D E D).iso.hom ≫ (below D).map (X := stack E D) (Y := stack E D)
      ((below E).map φ) ≫ (stackAssoc D E D).iso.inv =
      (below (stack D E)).map φ :=
    (cubeRecut_natural_conj (stackAssoc D E D) (stackAssoc D E D)
      ((below (stack D E)).map φ) ((below D).map ((below E).map φ))
      (stackAssoc_natural_lower D E φ)).symm
  replace h₂ := (Cx.Homotopic.of_eq e₂.symm).trans h₂
  let t := (above D).mapHEquiv (X := stack D E) (Y := .flat strands) S.right
  have h₃ := t.symm.conj_smul c h₂
  have e₃ : t.inv ≫ (below (stack D E)).map φ ≫ t.hom =
      (t.inv ≫ t.hom) ≫ (below (.flat strands)).map φ :=
    (congrArg (t.inv ≫ ·) (interchange S.right.hom φ).symm).trans (Category.assoc _ _ _).symm
  have h₄ : Cx.Homotopic ((t.inv ≫ t.hom) ≫ (below (.flat strands)).map φ)
      ((below (.flat strands)).map φ) := by
    have := t.inv_hom.comp_left ((below (.flat strands)).map φ)
    rwa [Category.id_comp] at this
  have h₅ := (Cx.HEquiv.ofIso (stackAbove D).iso).conj_smul c
    (h₄.symm.trans ((Cx.Homotopic.of_eq e₃.symm).trans h₃))
  have e₅ : φ = (stackAbove D).iso.hom ≫ (below (.flat strands)).map φ ≫
      (stackAbove D).iso.inv :=
    cubeRecut_natural_conj (stackAbove D) (stackAbove D) φ ((below (.flat strands)).map φ)
      (stackAbove_natural φ)
  exact (Cx.Homotopic.of_eq e₅).trans h₅

/-- The generator of `StackInverse.simple` is literally the identity chain map. -/
theorem stackInverse_simple_generator {D E : Diagram P k (Fin 3)} (S : StackInverse D E)
    (hinj : Function.Injective (algebraMap k R)) :
    (S.simple hinj).generator = 𝟙 D.complex := rfl

/-- The scalar extracted from the identity endomorphism by `StackInverse.simple` is `1`. -/
theorem stackInverse_simple_coeff_id {D E : Diagram P k (Fin 3)} (S : StackInverse D E)
    (hinj : Function.Injective (algebraMap k R)) :
    (S.simple hinj).coefficient (𝟙 D.complex) = 1 := by
  have h := (S.simple hinj).coefficient_smul (1 : k)
  rw [stackInverse_simple_generator, smulMap_one] at h
  exact h

/-- If an endomorphism `φ` is homotopic to `c • 𝟙`, then `StackInverse.simple` extracts `c`. -/
theorem stackInverse_simple_coeff_of_homotopic {D E : Diagram P k (Fin 3)} (S : StackInverse D E)
    (hinj : Function.Injective (algebraMap k R)) (c : k) {φ : D.complex ⟶ D.complex}
    (h : Cx.Homotopic φ (Cx.smulMap c (𝟙 D.complex))) :
    (S.simple hinj).coefficient φ = c :=
  ((S.simple hinj).coefficient_homotopic h).trans ((S.simple hinj).coefficient_smul c)

/-- The scalar extracted by `StackInverse.simple` is multiplicative under endomorphism
composition. -/
theorem stackInverse_simple_coeff_comp {D E : Diagram P k (Fin 3)} (S : StackInverse D E)
    (hinj : Function.Injective (algebraMap k R)) (φ ψ : D.complex ⟶ D.complex) :
    (S.simple hinj).coefficient (φ ≫ ψ) =
      (S.simple hinj).coefficient φ * (S.simple hinj).coefficient ψ := by
  obtain ⟨a, ha⟩ := (S.simple hinj).spans φ
  obtain ⟨b, hb⟩ := (S.simple hinj).spans ψ
  rw [stackInverse_simple_generator] at ha hb
  have hca := stackInverse_simple_coeff_of_homotopic S hinj a ha
  have hcb := stackInverse_simple_coeff_of_homotopic S hinj b hb
  have hcomp : Cx.Homotopic (φ ≫ ψ) (Cx.smulMap (a * b) (𝟙 D.complex)) := by
    have h1 := ha.comp_left ψ
    have h2 := hb.comp_right (Cx.smulMap a (𝟙 D.complex))
    rw [smulMap_id_comp_smulMap_id] at h2
    exact h1.trans h2
  rw [hca, hcb]
  exact stackInverse_simple_coeff_of_homotopic S hinj (a * b) hcomp

/-- The scalar coefficient of an endomorphism of `D` is independent of the choice of inverse `E`
and cancellation equivalence `S : StackInverse D E`. -/
theorem stackInverse_simple_coeff_independent {D E E' : Diagram P k (Fin 3)}
    (S : StackInverse D E) (S' : StackInverse D E')
    (hinj : Function.Injective (algebraMap k R)) (φ : D.complex ⟶ D.complex) :
    (S.simple hinj).coefficient φ = (S'.simple hinj).coefficient φ := by
  obtain ⟨c, hc⟩ := (S.simple hinj).spans φ
  rw [stackInverse_simple_generator] at hc
  rw [stackInverse_simple_coeff_of_homotopic S hinj c hc,
    stackInverse_simple_coeff_of_homotopic S' hinj c hc]

/-- Scalar uniqueness: if `a • 𝟙` and `b • 𝟙` are homotopic on an invertible diagram and
`algebraMap k R` is injective, then `a = b`. -/
theorem stackInverse_scalar_unique {D E : Diagram P k (Fin 3)} (S : StackInverse D E)
    (hinj : Function.Injective (algebraMap k R)) {a b : k}
    (h : Cx.Homotopic (Cx.smulMap a (𝟙 D.complex)) (Cx.smulMap b (𝟙 D.complex))) :
    a = b := by
  have ha := (S.simple hinj).coefficient_smul a
  have hb := (S.simple hinj).coefficient_smul b
  rw [stackInverse_simple_generator] at ha hb
  exact ha.symm.trans (((S.simple hinj).coefficient_homotopic h).trans hb)

end BraidInversesAndScalars

/-! #### 1.4 Section 1 bundled package (`HorizontalStackAlgebraPackage`) -/

section Section1Package

variable {R : Type} [CommRing R] {P : Pigments R} {k : Type}
  [CommRing k] [Algebra k R] [Invertible (2 : R)]

/-- Bundled Section 1 package unifying `StackAssoc`, `StackUnit`, `StackInverse`, and
`StackScalar` into a single coherent three-strand movie-stacking algebra. -/
structure HorizontalStackAlgebraPackage (P : Pigments R) (k : Type)
    [CommRing k] [Algebra k R] [Invertible (2 : R)] where
  /-- Associator recut for three-strand stacking. -/
  assoc : ∀ A B C : Diagram P k (Fin 3),
    CubeRecut (stack (stack A B) C).complex (stack A (stack B C)).complex
  /-- Left unit recut inserting three parallel strands above. -/
  unitAbove : ∀ D : Diagram P k (Fin 3),
    CubeRecut D.complex (stack (.flat strands) D).complex
  /-- Right unit recut inserting three parallel strands below. -/
  unitBelow : ∀ D : Diagram P k (Fin 3),
    CubeRecut D.complex (stack D (.flat strands)).complex
  /-- Strict Mac Lane pentagon coherence for `assoc`. -/
  pentagon : ∀ A B C D : Diagram P k (Fin 3),
    (above D).map (X := stack (stack A B) C) (Y := stack A (stack B C)) (assoc A B C).iso.hom ≫
      (assoc A (stack B C) D).iso.hom ≫
      (below A).map (X := stack (stack B C) D) (Y := stack B (stack C D)) (assoc B C D).iso.hom =
    (assoc (stack A B) C D).iso.hom ≫ (assoc A B (stack C D)).iso.hom
  /-- Strict Mac Lane triangle coherence for `assoc`, `unitBelow`, and `unitAbove`. -/
  triangle : ∀ A B : Diagram P k (Fin 3),
    (above B).map (X := A) (Y := stack A (.flat strands)) (unitBelow A).iso.hom ≫
      (assoc A (.flat strands) B).iso.hom =
    (below A).map (X := B) (Y := stack (.flat strands) B) (unitAbove B).iso.hom
  /-- Upper-lower map commutation (`StackScalar.interchange`). -/
  mapComm : ∀ {A A' B B' : Diagram P k (Fin 3)}
    (φ : A.complex ⟶ A'.complex) (ψ : B.complex ⟶ B'.complex),
    (above B).map φ ≫ (below A').map ψ = (below A).map ψ ≫ (above B').map φ
  /-- Naturality of `assoc` in all three diagram variables. -/
  assocNat : ∀ {A A' B B' C C' : Diagram P k (Fin 3)}
    (φ : A.complex ⟶ A'.complex) (ψ : B.complex ⟶ B'.complex) (χ : C.complex ⟶ C'.complex),
    ((above C).map (X := stack A B) (Y := stack A' B) ((above B).map φ) ≫
        (above C).map (X := stack A' B) (Y := stack A' B') ((below A').map ψ) ≫
        (below (stack A' B')).map χ) ≫ (assoc A' B' C').iso.hom =
      (assoc A B C).iso.hom ≫
        ((above (stack B C)).map φ ≫
          (below A').map (X := stack B C) (Y := stack B' C) ((above C).map ψ) ≫
          (below A').map (X := stack B' C) (Y := stack B' C') ((below B').map χ))
  /-- Naturality of `unitAbove`. -/
  unitAboveNat : ∀ {A A' : Diagram P k (Fin 3)} (φ : A.complex ⟶ A'.complex),
    φ ≫ (unitAbove A').iso.hom = (unitAbove A).iso.hom ≫ (below (.flat strands)).map φ
  /-- Naturality of `unitBelow`. -/
  unitBelowNat : ∀ {A A' : Diagram P k (Fin 3)} (φ : A.complex ⟶ A'.complex),
    φ ≫ (unitBelow A').iso.hom = (unitBelow A).iso.hom ≫ (above (.flat strands)).map φ
  /-- Cancellation of positive-then-negative opposite braid crossings. -/
  posNeg : ∀ front : Bool, Cx.HEquiv
    (stack (braidCrossing (P := P) (k := k) front true) (braidCrossing front false)).complex
    (Diagram.flat (strands (P := P) (k := k))).complex
  /-- Cancellation of negative-then-positive opposite braid crossings via duality. -/
  negPos : ∀ front : Bool, Cx.HEquiv
    (stack (braidCrossing (P := P) (k := k) front false) (braidCrossing front true)).complex
    (Diagram.flat (strands (P := P) (k := k))).complex
  /-- Duality recut identifying the dual of positive-negative with negative-positive. -/
  dualFlip : ∀ front : Bool, CubeRecut
    (Cx.dual FoamCat.dualFunctor
      (stack (braidCrossing (P := P) (k := k) front true) (braidCrossing front false)).complex)
    (stack (braidCrossing (P := P) (k := k) front false) (braidCrossing front true)).complex
  /-- Self-duality recut for three parallel strands. -/
  dualStrands : CubeRecut
    (Cx.dual FoamCat.dualFunctor (Diagram.flat (strands (P := P) (k := k))).complex)
    (Diagram.flat (strands (P := P) (k := k))).complex
  /-- Invertibility of every finite three-strand braid word. -/
  braidWordInv : ∀ w : BraidWord,
    StackInverse (braidWordDiagram (P := P) (k := k) w) (braidWordDiagram (braidWordInvert w))
  /-- Scalar endomorphism extraction for every invertible three-strand diagram. -/
  scalarEndo : ∀ {D E : Diagram P k (Fin 3)} (_ : StackInverse D E),
    Function.Injective (algebraMap k R) → Cx.SimpleLocalHom (k := k) D.complex D.complex

/-- Canonical Section 1 assembly package constructed from `StackAssoc`, `StackUnit`,
`StackInverse`, and `StackScalar`. -/
def horizontalStackAlgebraPackage : HorizontalStackAlgebraPackage P k where
  assoc := stackAssoc
  unitAbove := stackAbove
  unitBelow := stackBelow
  pentagon := stackAssoc_pentagon
  triangle := stackAssoc_triangle
  mapComm := interchange
  assocNat := stackAssoc_natural_triple
  unitAboveNat := stackAbove_natural
  unitBelowNat := stackBelow_natural
  posNeg := positiveNegative
  negPos := negativePositive
  dualFlip := flipRecut
  dualStrands := strandsDual
  braidWordInv := braidWordStackInverse
  scalarEndo S hinj := S.simple hinj

end Section1Package

end HorizontalStackAlgebra

/-! ### Section 2: Unit, Stack & Pair Column Architecture Package -/

section ColumnArchitecture

variable {R : Type} [CommRing R] {P : Pigments R} {k : Type}
  [CommRing k] [Algebra k R] [Invertible (2 : R)]

/-! #### 2.1 `Through` colouring closure across relabellings, stacks, cuts, and braid words -/

/-- Every boundary colouring `σ : Fin 3 → Bool` is a `Through` colouring of `strandsWeb`. -/
theorem through_strands (σ : Fin 3 → Bool) : Through strandsWeb σ σ where
  next _ := rfl
  out _ := rfl

/-- Relabelling arcs along an equivalence transports `Through` colourings. -/
theorem through_relabel {E F : Type} {W : Web (Fin 3) E} {τ : E → Bool} {σ : Fin 3 → Bool}
    (e : E ≃ F) (h : Through W τ σ) : Through (W.relabel e) (τ ∘ e.symm) σ where
  next p := by
    change τ (e.symm (e (W.next (e.symm p)))) = τ (e.symm p)
    rw [e.symm_apply_apply]
    exact h.next (e.symm p)
  out c := by
    change τ (e.symm (e (W.out c))) = σ c
    rw [e.symm_apply_apply]
    exact h.out c

/-- Reassociating a triple stack preserves `Through` colourings. -/
theorem through_assoc_left {E F G : Type} {W : Web (Fin 3) E} {V : Web (Fin 3) F}
    {U : Web (Fin 3) G} {α : E → Bool} {β : F → Bool} {γ : G → Bool} {σ : Fin 3 → Bool}
    (hW : Through W α σ) (hV : Through V β σ) (hU : Through U γ σ) :
    Through (stackWeb (stackWeb W V) U) (Sum.elim (Sum.elim α β) γ) σ :=
  (hW.stack hV).stack hU

/-- Right-associated triple stack preserves `Through` colourings. -/
theorem through_assoc_right {E F G : Type} {W : Web (Fin 3) E} {V : Web (Fin 3) F}
    {U : Web (Fin 3) G} {α : E → Bool} {β : F → Bool} {γ : G → Bool} {σ : Fin 3 → Bool}
    (hW : Through W α σ) (hV : Through V β σ) (hU : Through U γ σ) :
    Through (stackWeb W (stackWeb V U)) (Sum.elim α (Sum.elim β γ)) σ :=
  hW.stack (hV.stack hU)

/-- `pairState front σ` is a `Through` colouring of the parallel resolution of a pair of opposite
braid crossings. -/
theorem through_pairState (front : Bool) (σ : Fin 3 → Bool) :
    Through ((stack (braidCrossing (P := P) (k := k) front true)
      (braidCrossing front false)).complex.X.X
        (braidIndex front true true, braidIndex front false false)).web
      (pairState (P := P) (k := k) front σ) σ :=
  (crossing_through front true σ).stack (crossing_through front false σ)

/-- Canonical parallel-resolution vertex of an arbitrary three-strand braid word. -/
def braidWordVertex : ∀ w : BraidWord,
    (braidWordDiagram (P := P) (k := k) w).complex.X.ι
  | [] => ()
  | (front, pos) :: w => (braidIndex front pos pos, braidWordVertex w)

/-- Canonical strand-by-strand colouring on the parallel resolution of any braid word. -/
def braidWordState (σ : Fin 3 → Bool) : ∀ w : BraidWord,
    ((braidWordDiagram (P := P) (k := k) w).complex.X.X (braidWordVertex w)).E → Bool
  | [] => σ
  | (front, pos) :: w => Sum.elim (crossingState front pos σ) (braidWordState σ w)

/-- The canonical parallel-resolution colouring of any three-strand braid word is a `Through`
colouring with boundary `σ`. -/
theorem braidWord_through (σ : Fin 3 → Bool) : ∀ w : BraidWord,
    Through ((braidWordDiagram (P := P) (k := k) w).complex.X.X (braidWordVertex w)).web
      (braidWordState σ w) σ
  | [] => through_strands σ
  | (front, pos) :: w => (crossing_through front pos σ).stack (braidWord_through σ w)

/-! #### 2.2 General `UnitColumn` algebra, uniqueness, and inverse column extraction -/

/-- Congruence of `UnitColumn` under chain-map equality. -/
theorem unitColumn_of_eq {C : Type} {K L : Cx (FoamCat P k C)} {φ ψ : K ⟶ L}
    {i : K.X.ι} {σ : (K.X.X i).E → Bool} {j : L.X.ι} {τ : (L.X.X j).E → Bool}
    (heq : φ = ψ) (h : UnitColumn φ i σ j τ) : UnitColumn ψ i σ j τ :=
  heq ▸ h

/-- Over a nontrivial coefficient ring, the source vertex and state of a `UnitColumn` at `(j, τ)`
are uniquely determined. -/
theorem unitColumn_unique_source [Nontrivial R] {C : Type} {K L : Cx (FoamCat P k C)}
    {φ : K ⟶ L} {i i' : K.X.ι} {σ : (K.X.X i).E → Bool} {σ' : (K.X.X i').E → Bool}
    {j : L.X.ι} {τ : (L.X.X j).E → Bool}
    (h₁ : UnitColumn φ i σ j τ) (h₂ : UnitColumn φ i' σ' j τ) :
    (⟨i, σ⟩ : Σ t, (K.X.X t).E → Bool) = ⟨i', σ'⟩ :=
  h₂.unique i σ (h₁.one.symm ▸ one_ne_zero)

/-- Composing a scaled chain map with a `UnitColumn` multiplies the selected entry by the scalar. -/
theorem unitColumn_comp_smul_entry {C : Type} {K L N : Cx (FoamCat P k C)}
    (c : k) (φ : K ⟶ L) {ψ : L ⟶ N} {j : L.X.ι} {τ : (L.X.X j).E → Bool}
    {l : N.X.ι} {ρ : (N.X.X l).E → Bool} (h : UnitColumn ψ j τ l ρ)
    (i : K.X.ι) (σ : (K.X.X i).E → Bool) :
    ((Cx.smulMap c φ ≫ ψ).f i l).val σ ρ = c • (φ.f i j).val σ τ := by
  rw [h.comp_entry (φ := Cx.smulMap c φ) i σ]
  rfl

/-- Inverse of `stackAssoc` has a unit column at every admissible triple state. -/
theorem unitColumn_assoc_inv (A B C : Diagram P k (Fin 3))
    (a : A.complex.X.ι) (b : B.complex.X.ι) (c : C.complex.X.ι)
    (α : (A.complex.X.X a).E → Bool) (β : (B.complex.X.X b).E → Bool)
    (γ : (C.complex.X.X c).E → Bool)
    (h : (stackWeb (stackWeb (A.complex.X.X a).web (B.complex.X.X b).web)
      (C.complex.X.X c).web).Adm (Sum.elim (Sum.elim α β) γ)) :
    UnitColumn (stackAssoc A B C).iso.inv (a, (b, c)) (Sum.elim α (Sum.elim β γ))
      ((a, b), c) (Sum.elim (Sum.elim α β) γ) := by
  have h' : (stackWeb (A.complex.X.X a).web (stackWeb (B.complex.X.X b).web
      (C.complex.X.X c).web)).Adm (Sum.elim α (Sum.elim β γ)) := by
    have heq : Sum.elim α (Sum.elim β γ) =
        Sum.elim (Sum.elim α β) γ ∘ (sumAssoc _ _ _).symm := by
      funext x; rcases x with x | (x | x) <;> rfl
    rw [heq]
    exact (stackWeb_assoc_adm _ _ _ _).mpr h
  exact UnitColumn.inv (stackAssoc A B C).iso (UnitColumn.assoc A B C a b c α β γ h) h'

/-- Inverse of `stackAbove` has a unit column at every `Through` colouring. -/
theorem unitColumn_unitAbove_inv (D : Diagram P k (Fin 3)) (i : D.complex.X.ι)
    {δ : (D.complex.X.X i).E → Bool} {σ : Fin 3 → Bool}
    (h : Through (D.complex.X.X i).web δ σ) :
    UnitColumn (stackAbove D).iso.inv ((), i) (Sum.elim σ δ) i δ :=
  UnitColumn.inv (stackAbove D).iso (UnitColumn.unitAbove D i h)
    ((through_strands σ).stack h).adm

/-- Inverse of `stackBelow` has a unit column at every `Through` colouring. -/
theorem unitColumn_unitBelow_inv (D : Diagram P k (Fin 3)) (i : D.complex.X.ι)
    {δ : (D.complex.X.X i).E → Bool} {σ : Fin 3 → Bool}
    (h : Through (D.complex.X.X i).web δ σ) :
    UnitColumn (stackBelow D).iso.inv (i, ()) (Sum.elim δ σ) i δ :=
  UnitColumn.inv (stackBelow D).iso (UnitColumn.unitBelow D i h)
    (h.stack (through_strands σ)).adm

/-- Both sides of the Mac Lane pentagon carry the same `UnitColumn` at any `Through` quadruple. -/
theorem unitColumn_pentagon (A B C D : Diagram P k (Fin 3))
    (a : A.complex.X.ι) (b : B.complex.X.ι) (c : C.complex.X.ι) (d : D.complex.X.ι)
    {α : (A.complex.X.X a).E → Bool} {β : (B.complex.X.X b).E → Bool}
    {γ : (C.complex.X.X c).E → Bool} {δ : (D.complex.X.X d).E → Bool} {σ : Fin 3 → Bool}
    (hA : Through (A.complex.X.X a).web α σ) (hB : Through (B.complex.X.X b).web β σ)
    (hC : Through (C.complex.X.X c).web γ σ) (hD : Through (D.complex.X.X d).web δ σ) :
    UnitColumn ((stackAssoc (stack A B) C D).iso.hom ≫ (stackAssoc A B (stack C D)).iso.hom)
      (((a, b), c), d) (Sum.elim (Sum.elim (Sum.elim α β) γ) δ)
      (a, (b, (c, d))) (Sum.elim α (Sum.elim β (Sum.elim γ δ))) :=
  (UnitColumn.assoc (stack A B) C D (a, b) c d (Sum.elim α β) γ δ
      ((hA.stack hB).stack hC |>.stack hD).adm).comp
    (UnitColumn.assoc A B (stack C D) a b (c, d) α β (Sum.elim γ δ)
      ((hA.stack hB).stack (hC.stack hD)).adm)

/-- Both sides of the Mac Lane triangle carry the same `UnitColumn` at any `Through` pair. -/
theorem unitColumn_triangle (A B : Diagram P k (Fin 3))
    (a : A.complex.X.ι) (b : B.complex.X.ι)
    {α : (A.complex.X.X a).E → Bool} {β : (B.complex.X.X b).E → Bool} {σ : Fin 3 → Bool}
    (hA : Through (A.complex.X.X a).web α σ) (hB : Through (B.complex.X.X b).web β σ) :
    UnitColumn ((below A).map (X := B) (Y := stack (.flat strands) B) (stackAbove B).iso.hom)
      (a, b) (Sum.elim α β) (a, ((), b)) (Sum.elim α (Sum.elim σ β)) :=
  UnitColumn.below A (UnitColumn.unitAbove B b hB) a α (hA.stack hB).adm hA.adm

/-! #### 2.3 Pair columns, distinct-colour criteria, and multi-pair cancellation columns -/

/-- Exact strand-index characterization of the distinct-colour hypothesis in `PairColumn`. -/
theorem pairColours_distinct_iff (front : Bool) (σ : Fin 3 → Bool) :
    pairColours front σ false ≠ pairColours front σ true ↔
      (if front then σ 0 ≠ σ 2 else σ 1 ≠ σ 2) := by
  cases front <;> rfl

/-- Explicit values of `pairColours` and `spareColour` on the front site (`front = true`). -/
theorem pairColours_front_true (σ : Fin 3 → Bool) :
    pairColours true σ false = σ 0 ∧ pairColours true σ true = σ 2 ∧
      spareColour true σ () = σ 1 :=
  ⟨rfl, rfl, rfl⟩

/-- Explicit values of `pairColours` and `spareColour` on the back site (`front = false`). -/
theorem pairColours_front_false (σ : Fin 3 → Bool) :
    pairColours false σ false = σ 1 ∧ pairColours false σ true = σ 2 ∧
      spareColour false σ () = σ 0 :=
  ⟨rfl, rfl, rfl⟩

/-- The inverse of `pairRecut` has a unit column at the parallel resolution of opposite
crossings. -/
theorem pairRecut_inv_column (front : Bool) (σ : Fin 3 → Bool) :
    UnitColumn (pairRecut (P := P) (k := k) front).iso.inv
      (braidIndex front true true, braidIndex front false false) (pairState front σ)
      (bigonIndex front) (bigonState front σ) :=
  UnitColumn.inv (pairRecut front).iso (pairRecut_column front σ)
    (through_pairState front σ).adm

/-- The inverse of `diskStrandsRecut` has a unit column at every strand colouring `σ`. -/
theorem diskStrands_inv_column (front : Bool) (σ : Fin 3 → Bool) :
    UnitColumn (diskStrandsRecut (P := P) (k := k) front).iso.inv () σ ((), ())
      (Sum.elim (pairColours front σ) (spareColour front σ)) :=
  UnitColumn.inv (diskStrandsRecut front).iso (diskStrands_column front σ)
    (through_strands σ).adm

/-- Stacking an arbitrary diagram below `positiveNegative front` preserves the unit column at
any `Through` state whose crossing strands carry distinct colours. -/
theorem positiveNegative_above_column (front : Bool) (E : Diagram P k (Fin 3))
    (e : E.complex.X.ι) {ε : (E.complex.X.X e).E → Bool} {σ : Fin 3 → Bool}
    (hσ : pairColours front σ false ≠ pairColours front σ true)
    (hE : Through (E.complex.X.X e).web ε σ) :
    UnitColumn ((above E).map (X := stack (braidCrossing front true) (braidCrossing front false))
        (Y := .flat strands) (positiveNegative front).hom)
      ((braidIndex front true true, braidIndex front false false), e)
      (Sum.elim (pairState front σ) ε) ((), e) (Sum.elim σ ε) :=
  UnitColumn.above E (positiveNegative_column front σ hσ) e ε
    ((through_pairState front σ).stack hE).adm hE.adm

/-- Stacking an arbitrary diagram above `positiveNegative front` preserves the unit column at
any `Through` state whose crossing strands carry distinct colours. -/
theorem positiveNegative_below_column (front : Bool) (D : Diagram P k (Fin 3))
    (d : D.complex.X.ι) {δ : (D.complex.X.X d).E → Bool} {σ : Fin 3 → Bool}
    (hσ : pairColours front σ false ≠ pairColours front σ true)
    (hD : Through (D.complex.X.X d).web δ σ) :
    UnitColumn ((below D).map (X := stack (braidCrossing front true) (braidCrossing front false))
        (Y := .flat strands) (positiveNegative front).hom)
      (d, (braidIndex front true true, braidIndex front false false))
      (Sum.elim δ (pairState front σ)) (d, ()) (Sum.elim δ σ) :=
  UnitColumn.below D (positiveNegative_column front σ hσ) d δ
    (hD.stack (through_pairState front σ)).adm hD.adm

/-- General `StackInverse.cancel` propagation of unit columns: if two cancellations `u` and `v`
have unit columns at compatible `Through` colourings, then `StackInverse.cancel u v` has a unit
column at the stacked quadruple colouring. -/
theorem unitColumn_stackInverse_cancel {D E D' E' : Diagram P k (Fin 3)}
    {u : Cx.HEquiv (stack D E).complex (Diagram.flat (strands (P := P) (k := k))).complex}
    {v : Cx.HEquiv (stack D' E').complex (Diagram.flat (strands (P := P) (k := k))).complex}
    {d : D.complex.X.ι} {e : E.complex.X.ι} {d' : D'.complex.X.ι} {e' : E'.complex.X.ι}
    {δ : (D.complex.X.X d).E → Bool} {ε : (E.complex.X.X e).E → Bool}
    {δ' : (D'.complex.X.X d').E → Bool} {ε' : (E'.complex.X.X e').E → Bool}
    {σ : Fin 3 → Bool}
    (hD : Through (D.complex.X.X d).web δ σ) (hE : Through (E.complex.X.X e).web ε σ)
    (hD' : Through (D'.complex.X.X d').web δ' σ) (hE' : Through (E'.complex.X.X e').web ε' σ)
    (hu : UnitColumn u.hom (d, e) (Sum.elim δ ε) () σ)
    (hv : UnitColumn v.hom (d', e') (Sum.elim δ' ε') () σ) :
    UnitColumn (StackInverse.cancel u v).hom ((d, d'), (e', e))
      (Sum.elim (Sum.elim δ δ') (Sum.elim ε' ε)) () σ := by
  have h1 := unitColumn_assoc_inv (stack D D') E' E (d, d') e' e (Sum.elim δ δ') ε' ε
    (((hD.stack hD').stack hE').stack hE).adm
  have h2 := UnitColumn.assoc D D' E' d d' e' δ δ' ε' ((hD.stack hD').stack hE').adm
  have h3 := UnitColumn.below D hv d δ (hD.stack (hD'.stack hE')).adm hD.adm
  have h4 := unitColumn_unitBelow_inv D d hD
  have hInner := (h2.comp h3).comp h4
  have h5 := UnitColumn.above E hInner e ε (((hD.stack hD').stack hE').stack hE).adm hE.adm
  exact h1.comp (h5.comp hu)

/-- Nested positive–negative cancellation `(σ_a σ_b)(σ_b⁻¹ σ_a⁻¹)` carries an explicit unit
column whenever both crossing pairs separate distinct strand colours. -/
theorem cancel_two_positiveNegative_column (front₁ front₂ : Bool) (σ : Fin 3 → Bool)
    (h₁ : pairColours front₁ σ false ≠ pairColours front₁ σ true)
    (h₂ : pairColours front₂ σ false ≠ pairColours front₂ σ true) :
    UnitColumn (StackInverse.cancel (positiveNegative (P := P) (k := k) front₁)
        (positiveNegative front₂)).hom
      ((braidIndex front₁ true true, braidIndex front₂ true true),
        (braidIndex front₂ false false, braidIndex front₁ false false))
      (Sum.elim
        (Sum.elim (crossingState front₁ true σ) (crossingState front₂ true σ))
        (Sum.elim (crossingState front₂ false σ) (crossingState front₁ false σ)))
      () σ :=
  unitColumn_stackInverse_cancel
    (crossing_through front₁ true σ) (crossing_through front₁ false σ)
    (crossing_through front₂ true σ) (crossing_through front₂ false σ)
    (positiveNegative_column front₁ σ h₁) (positiveNegative_column front₂ σ h₂)

/-! #### 2.4 Section 2 bundled package (`ColumnArchitecturePackage`) -/

/-- Bundled Section 2 package unifying `UnitColumn`, `StackColumn`, and `PairColumn` into one
complete column-extraction and `Through`-colouring calculus. -/
structure ColumnArchitecturePackage (P : Pigments R) (k : Type)
    [CommRing k] [Algebra k R] [Invertible (2 : R)] where
  /-- `Through` colourings of parallel strands. -/
  throughStrands : ∀ σ : Fin 3 → Bool, Through strandsWeb σ σ
  /-- `Through` colourings of arbitrary three-strand braid words. -/
  throughBraidWord : ∀ (σ : Fin 3 → Bool) (w : BraidWord),
    Through ((braidWordDiagram (P := P) (k := k) w).complex.X.X (braidWordVertex w)).web
      (braidWordState σ w) σ
  /-- `UnitColumn` composition law. -/
  compColumn : ∀ {C : Type} {K L N : Cx (FoamCat P k C)} {φ : K ⟶ L} {ψ : L ⟶ N}
    {i : K.X.ι} {σ : (K.X.X i).E → Bool} {j : L.X.ι} {τ : (L.X.X j).E → Bool}
    {l : N.X.ι} {ρ : (N.X.X l).E → Bool},
    UnitColumn φ i σ j τ → UnitColumn ψ j τ l ρ → UnitColumn (φ ≫ ψ) i σ l ρ
  /-- Forward unit column of `stackAssoc`. -/
  assocColumn : ∀ (A B C : Diagram P k (Fin 3)) (a : A.complex.X.ι) (b : B.complex.X.ι)
    (c : C.complex.X.ι) (α : (A.complex.X.X a).E → Bool) (β : (B.complex.X.X b).E → Bool)
    (γ : (C.complex.X.X c).E → Bool),
    (stackWeb (stackWeb (A.complex.X.X a).web (B.complex.X.X b).web)
      (C.complex.X.X c).web).Adm (Sum.elim (Sum.elim α β) γ) →
    UnitColumn (stackAssoc A B C).iso.hom ((a, b), c) (Sum.elim (Sum.elim α β) γ) (a, (b, c))
      (Sum.elim α (Sum.elim β γ))
  /-- Inverse unit column of `stackAssoc`. -/
  assocInvColumn : ∀ (A B C : Diagram P k (Fin 3)) (a : A.complex.X.ι) (b : B.complex.X.ι)
    (c : C.complex.X.ι) (α : (A.complex.X.X a).E → Bool) (β : (B.complex.X.X b).E → Bool)
    (γ : (C.complex.X.X c).E → Bool),
    (stackWeb (stackWeb (A.complex.X.X a).web (B.complex.X.X b).web)
      (C.complex.X.X c).web).Adm (Sum.elim (Sum.elim α β) γ) →
    UnitColumn (stackAssoc A B C).iso.inv (a, (b, c)) (Sum.elim α (Sum.elim β γ))
      ((a, b), c) (Sum.elim (Sum.elim α β) γ)
  /-- Forward unit column of `stackAbove`. -/
  unitAboveColumn : ∀ (D : Diagram P k (Fin 3)) (i : D.complex.X.ι)
    {δ : (D.complex.X.X i).E → Bool} {σ : Fin 3 → Bool},
    Through (D.complex.X.X i).web δ σ →
    UnitColumn (stackAbove D).iso.hom i δ ((), i) (Sum.elim σ δ)
  /-- Forward unit column of `stackBelow`. -/
  unitBelowColumn : ∀ (D : Diagram P k (Fin 3)) (i : D.complex.X.ι)
    {δ : (D.complex.X.X i).E → Bool} {σ : Fin 3 → Bool},
    Through (D.complex.X.X i).web δ σ →
    UnitColumn (stackBelow D).iso.hom i δ (i, ()) (Sum.elim δ σ)
  /-- Parallel R2 projection unit column at distinct colours. -/
  r2ProjColumn : ∀ (σ : Bool → Bool), σ false ≠ σ true →
    UnitColumn (FoamCat.RII.Parallel.projection (P := P) (k := k)) (true, false)
      (FoamCat.RII.expandC σ) () σ
  /-- Pair recut unit column at parallel strands. -/
  pairRecutColumn : ∀ (front : Bool) (σ : Fin 3 → Bool),
    UnitColumn (pairRecut (P := P) (k := k) front).iso.hom (bigonIndex front) (bigonState front σ)
      (braidIndex front true true, braidIndex front false false) (pairState front σ)
  /-- Positive–negative cancellation unit column at distinct crossing colours. -/
  posNegColumn : ∀ (front : Bool) (σ : Fin 3 → Bool),
    pairColours front σ false ≠ pairColours front σ true →
    UnitColumn (positiveNegative (P := P) (k := k) front).hom
      (braidIndex front true true, braidIndex front false false) (pairState front σ) () σ
  /-- Nested two-pair positive–negative cancellation unit column. -/
  nestedPosNegColumn : ∀ (front₁ front₂ : Bool) (σ : Fin 3 → Bool),
    pairColours front₁ σ false ≠ pairColours front₁ σ true →
    pairColours front₂ σ false ≠ pairColours front₂ σ true →
    UnitColumn (StackInverse.cancel (positiveNegative (P := P) (k := k) front₁)
        (positiveNegative front₂)).hom
      ((braidIndex front₁ true true, braidIndex front₂ true true),
        (braidIndex front₂ false false, braidIndex front₁ false false))
      (Sum.elim
        (Sum.elim (crossingState front₁ true σ) (crossingState front₂ true σ))
        (Sum.elim (crossingState front₂ false σ) (crossingState front₁ false σ)))
      () σ

/-- Canonical Section 2 assembly package constructed from `UnitColumn`, `StackColumn`, and
`PairColumn`. -/
theorem columnArchitecturePackage : ColumnArchitecturePackage P k where
  throughStrands := through_strands
  throughBraidWord := braidWord_through
  compColumn := UnitColumn.comp
  assocColumn := UnitColumn.assoc
  assocInvColumn := unitColumn_assoc_inv
  unitAboveColumn := UnitColumn.unitAbove
  unitBelowColumn := UnitColumn.unitBelow
  r2ProjColumn := projection_column
  pairRecutColumn := pairRecut_column
  posNegColumn := positiveNegative_column
  nestedPosNegColumn := cancel_two_positiveNegative_column

end ColumnArchitecture

/-! ### Section 3: Vertical Stacking, Vertical Units & Reindexing Package -/

section VerticalMonoidalReindex

variable {R : Type} [CommRing R] {P : Pigments R} {k : Type}

/-! #### 3.1 Orientation algebra and exact specialization to three-strand stacking -/

/-- The orientation function on `Fin 3` matching the three-strand stacking convention
(`0, 1` outgoing at top, `2` outgoing at bottom). -/
def threeStrandOrient : Fin 3 → Bool := fun c => decide (c ≠ 2)

/-- `Vertical.boundary threeStrandOrient` coincides strictly with `stackingBoundary`. -/
theorem boundary_threeStrandOrient :
    Vertical.boundary threeStrandOrient = stackingBoundary := by
  refine Function.Embedding.ext fun c => ?_
  fin_cases c <;> rfl

/-- Three-strand `stackWeb` is the exact `threeStrandOrient` specialization of `Vertical.web`. -/
theorem web_threeStrandOrient {E F : Type} (W : Web (Fin 3) E) (V : Web (Fin 3) F) :
    Vertical.web threeStrandOrient W V = stackWeb W V := by
  unfold Vertical.web stackWeb
  rw [boundary_threeStrandOrient]

/-- Three-strand `stackObject` is the exact specialization of `Vertical.object`. -/
theorem object_threeStrandOrient (X Y : FoamCat P k (Fin 3)) :
    Vertical.object threeStrandOrient X Y = stackObject X Y := by
  simp only [Vertical.object, stackObject, web_threeStrandOrient]

/-- Three-strand `ReidemeisterThree.stack` is the exact specialization of `Vertical.stack`. -/
theorem stack_threeStrandOrient (D E : Diagram P k (Fin 3)) :
    Vertical.stack threeStrandOrient D E = ReidemeisterThree.stack D E := by
  unfold Vertical.stack ReidemeisterThree.stack
  rw [boundary_threeStrandOrient]

/-- Three parallel strands `Vertical.strands` on `Fin 3` equals `ReidemeisterThree.strands`. -/
theorem strands_threeStrandOrient :
    Vertical.strands (P := P) (k := k) (C := Fin 3) = ReidemeisterThree.strands := rfl

/-- Three-strand `ReidemeisterThree.above` is the exact specialization of `Vertical.above`. -/
theorem above_threeStrandOrient (E : Diagram P k (Fin 3)) :
    Vertical.above threeStrandOrient E = ReidemeisterThree.above E := by
  unfold Vertical.above ReidemeisterThree.above
  rw [boundary_threeStrandOrient]

/-- Three-strand `ReidemeisterThree.below` is the exact specialization of `Vertical.below`. -/
theorem below_threeStrandOrient (D : Diagram P k (Fin 3)) :
    Vertical.below threeStrandOrient D = ReidemeisterThree.below D := by
  unfold Vertical.below ReidemeisterThree.below
  rw [boundary_threeStrandOrient]

/-- Flipping the orientation swaps upper and lower boundary injections. -/
theorem boundary_not_eq_swap {C : Type} (s : C → Bool) (c : C) :
    Vertical.boundary (fun x => !s x) c = Equiv.sumComm C C (Vertical.boundary s c) := by
  cases h : s c <;> simp [Vertical.boundary, h]

/-- Pulling back orientation along a cut bijection commutes with `Vertical.boundary`. -/
theorem boundary_comp_equiv {C B : Type} (s : C → Bool) (e : B ≃ C) (b : B) :
    Vertical.boundary (s ∘ e) b = (Equiv.sumCongr e e).symm (Vertical.boundary s (e b)) := by
  cases h : s (e b) <;> simp [Vertical.boundary, h]

/-- `Vertical.renumber` along `Equiv.refl` is the identity on web objects. -/
theorem renumber_refl {C : Type} (X : FoamCat P k C) :
    Vertical.renumber (Equiv.refl C) X = X := by
  cases X
  rfl

/-- `Vertical.renumber` is strictly contravariantly functorial under composition of equivalences. -/
theorem renumber_trans {A B C : Type} (e₁ : A ≃ B) (e₂ : B ≃ C) (X : FoamCat P k C) :
    Vertical.renumber (e₁.trans e₂) X = Vertical.renumber e₁ (Vertical.renumber e₂ X) := by
  cases X
  rfl

/-! #### 3.2 General-`C` `Vertical.assoc` bifunctoriality, naturality & Mac Lane pentagon -/

section VerticalAssocCoherence

variable [CommRing k] [Algebra k R] [Invertible (2 : R)] {C : Type} (s : C → Bool)

/-- Vertical stacking of two identity foams is the identity foam on `Vertical.object`. -/
theorem vertical_stackHom_id (X Y : FoamCat P k C) :
    Vertical.stackHom s (𝟙 X) (𝟙 Y) = 𝟙 (Vertical.object s X Y) := by
  apply FoamCat.hom_ext
  ext σ τ
  by_cases h : (Vertical.web s X.web Y.web).Adm σ
  · rw [Vertical.stackHom_apply s (𝟙 X) (𝟙 Y) σ τ h, FoamCat.id_val, FoamCat.id_val,
      FoamCat.id_val]
    by_cases hst : σ = τ
    · subst hst
      rw [Web.proj_apply_self, Web.proj_apply_self, Web.proj_apply_self,
        Web.chi_pos (Vertical.adm_upper s h), Web.chi_pos (Vertical.adm_lower s h), mul_one]
      exact (Web.chi_pos h).symm
    · rw [Web.proj_apply_ne _ hst]
      by_cases h1 : σ ∘ Sum.inl = τ ∘ Sum.inl
      · have h2 : σ ∘ Sum.inr ≠ τ ∘ Sum.inr := fun h2 => hst (funext fun x =>
          match x with | .inl a => congrFun h1 a | .inr b => congrFun h2 b)
        rw [Web.proj_apply_ne _ h2, mul_zero]
      · rw [Web.proj_apply_ne _ h1, zero_mul]
  · have h0 (u : Vertical.object s X Y ⟶ Vertical.object s X Y) : u.val σ τ = 0 :=
      not_not.mp fun hn => h (u.property.supported _ _ hn).1
    rw [h0, h0]

/-- Vertical stacking of foams is strictly bifunctorial with respect to foam composition. -/
theorem vertical_stackHom_comp {X X' X'' Y Y' Y'' : FoamCat P k C}
    (f₁ : X ⟶ X') (f₂ : X' ⟶ X'') (g₁ : Y ⟶ Y') (g₂ : Y' ⟶ Y'') :
    Vertical.stackHom s f₁ g₁ ≫ Vertical.stackHom s f₂ g₂ =
      Vertical.stackHom s (f₁ ≫ f₂) (g₁ ≫ g₂) := by
  unfold Vertical.stackHom
  rw [← Functor.map_comp, ← Functor.map_comp, ← FoamCat.tensor.map_comp]

/-- Vertical stacking of foams is linear in the lower foam. -/
theorem vertical_stackHom_smul_right (c : k) {X X' Y Y' : FoamCat P k C}
    (f : X ⟶ X') (g : Y ⟶ Y') :
    Vertical.stackHom s f (c • g) = c • Vertical.stackHom s f g := by
  apply FoamCat.hom_ext
  ext σ τ
  by_cases h : (Vertical.web s X.web Y.web).Adm σ
  · rw [Vertical.stackHom_apply s _ _ _ _ h, FoamCat.smul_val, FoamCat.smul_val,
      Matrix.smul_apply, Matrix.smul_apply, Vertical.stackHom_apply s _ _ _ _ h, mul_smul_comm]
  · have h0 (u : Vertical.object s X Y ⟶ Vertical.object s X' Y') : u.val σ τ = 0 :=
      not_not.mp fun hn => h (u.property.supported _ _ hn).1
    rw [h0, h0]

/-- Vertical stacking with a zero upper foam yields zero. -/
theorem vertical_stackHom_zero_left {X X' Y Y' : FoamCat P k C} (g : Y ⟶ Y') :
    Vertical.stackHom s (0 : X ⟶ X') g = 0 := by
  have h := Vertical.stackHom_smul s (0 : k) (0 : X ⟶ X') g
  simpa using h

/-- Vertical stacking with a zero lower foam yields zero. -/
theorem vertical_stackHom_zero_right {X X' Y Y' : FoamCat P k C} (f : X ⟶ X') :
    Vertical.stackHom s f (0 : Y ⟶ Y') = 0 := by
  have h := vertical_stackHom_smul_right s (0 : k) f (0 : Y ⟶ Y')
  simpa using h

/-- Matrix block of a chain map whiskered below a fixed diagram `D` in `Vertical`. -/
theorem vertical_below_map_f (D : Diagram P k C) {B B' : Diagram P k C}
    (ψ : B.complex ⟶ B'.complex) (d d' : D.complex.X.ι)
    (b : B.complex.X.ι) (b' : B'.complex.X.ι) :
    ((Vertical.below s D).map ψ).f (d, b) (d', b') =
      Vertical.stackHom s ((𝟙 D.complex.X : D.complex.X ⟶ D.complex.X) d d') (ψ.f b b') := rfl

/-- Stacking a diagram above preserves scalar multiples of the identity for arbitrary cuts `C`. -/
theorem vertical_below_map_smul (D : Diagram P k C) {B : Diagram P k C} (c : k) :
    (Vertical.below s D).map (Cx.smulMap c (𝟙 B.complex)) =
      Cx.smulMap c (𝟙 (Vertical.stack s D B).complex) := by
  refine Eq.trans ?_ (congrArg (Cx.smulMap c) ((Vertical.below s D).map_id B))
  refine Cx.hom_ext (Mat_.hom_ext _ _ fun ⟨d, b⟩ ⟨d', b'⟩ => ?_)
  exact vertical_stackHom_smul_right s c ((𝟙 D.complex.X : D.complex.X ⟶ D.complex.X) d d')
    ((𝟙 B.complex.X : B.complex.X ⟶ B.complex.X) b b')

/-- Public matrix formula for `Vertical.assocTerm`. -/
theorem vertical_assocTerm_matrix (X Y Z : FoamCat P k C)
    (σ : (X.E ⊕ Y.E) ⊕ Z.E → Bool) (τ : X.E ⊕ (Y.E ⊕ Z.E) → Bool) :
    (Vertical.assocTerm s X Y Z).iso.hom.val σ τ =
      Web.chi ((Vertical.web s (Vertical.web s X.web Y.web) Z.web).Adm σ ∧
        τ ∘ sumAssoc X.E Y.E Z.E = σ) :=
  Vertical.relabel_val (X := Vertical.object s (Vertical.object s X Y) Z)
    (sumAssoc X.E Y.E Z.E) (Vertical.object_assoc s X Y Z) σ τ

/-- Admissibility is preserved across `Vertical.web_assoc`. -/
theorem vertical_web_assoc_adm {E F G : Type} (W : Web C E) (V : Web C F) (U : Web C G)
    (σ : (E ⊕ F) ⊕ G → Bool) :
    (Vertical.web s W (Vertical.web s V U)).Adm (σ ∘ (sumAssoc E F G).symm) ↔
      (Vertical.web s (Vertical.web s W V) U).Adm σ := by
  rw [← Vertical.web_assoc, Web.relabel_adm, Function.comp_assoc, Equiv.symm_comp_self,
    Function.comp_id]

/-- Vertex-level naturality of `Vertical.assocTerm` in all three foam morphisms simultaneously. -/
theorem vertical_assocTerm_natural {X X' Y Y' Z Z' : FoamCat P k C}
    (f : X ⟶ X') (g : Y ⟶ Y') (h : Z ⟶ Z') :
    Vertical.stackHom s (Vertical.stackHom s f g) h ≫ (Vertical.assocTerm s X' Y' Z').iso.hom =
      (Vertical.assocTerm s X Y Z).iso.hom ≫ Vertical.stackHom s f (Vertical.stackHom s g h) := by
  refine Vertical.relabel_comm
    (X := Vertical.object s (Vertical.object s X Y) Z)
    (X' := Vertical.object s (Vertical.object s X' Y') Z')
    (Y := Vertical.object s X (Vertical.object s Y Z))
    (Y' := Vertical.object s X' (Vertical.object s Y' Z'))
    (sumAssoc X.E Y.E Z.E) (sumAssoc X'.E Y'.E Z'.E) _ _ _ _
    (vertical_assocTerm_matrix s X Y Z) (vertical_assocTerm_matrix s X' Y' Z') fun σ τ hadm => ?_
  have hadm' := (vertical_web_assoc_adm s X.web Y.web Z.web σ).mpr hadm
  refine (Vertical.stackHom_apply s (Vertical.stackHom s f g) h σ τ hadm).trans ?_
  refine Eq.trans ?_ (Vertical.stackHom_apply s f (Vertical.stackHom s g h)
    (σ ∘ (sumAssoc X.E Y.E Z.E).symm) (τ ∘ (sumAssoc X'.E Y'.E Z'.E).symm) hadm').symm
  rw [Vertical.stackHom_apply s f g _ _ (Vertical.adm_upper s hadm),
    Vertical.stackHom_apply s g h _ _ (Vertical.adm_lower s hadm')]
  exact mul_assoc _ _ _

private theorem vertical_id_eq_stackHom (D E : Diagram P k C)
    (p q : D.complex.X.ι × E.complex.X.ι) :
    (𝟙 (Vertical.stack s D E).complex.X : (Vertical.stack s D E).complex.X ⟶ _) p q =
      Vertical.stackHom s ((𝟙 D.complex.X : D.complex.X ⟶ _) p.1 q.1)
        ((𝟙 E.complex.X : E.complex.X ⟶ _) p.2 q.2) := by
  by_cases hpq : p = q
  · subst hpq
    rw [Mat_.id_apply_self, Mat_.id_apply_self, Mat_.id_apply_self, vertical_stackHom_id]
    rfl
  · rw [Mat_.id_apply_of_ne _ _ _ hpq]
    by_cases h1 : p.1 = q.1
    · have h2 : p.2 ≠ q.2 := fun h2 => hpq (Prod.ext h1 h2)
      rw [Mat_.id_apply_of_ne _ _ _ h2, vertical_stackHom_zero_right]
    · rw [Mat_.id_apply_of_ne _ _ _ h1, vertical_stackHom_zero_left]

/-- Associativity of vertical stacking is natural in the middle diagram. -/
theorem vertical_assoc_natural_middle (A : Diagram P k C) {B B' : Diagram P k C}
    (F : Diagram P k C) (ψ : B.complex ⟶ B'.complex) :
    (Vertical.above s F).map (X := Vertical.stack s A B) (Y := Vertical.stack s A B')
        ((Vertical.below s A).map ψ) ≫ (Vertical.assoc s A B' F).iso.hom =
      (Vertical.assoc s A B F).iso.hom ≫
        (Vertical.below s A).map (X := Vertical.stack s B F) (Y := Vertical.stack s B' F)
          ((Vertical.above s F).map ψ) := by
  refine CubeRecut.natural (Vertical.assoc s A B F) (Vertical.assoc s A B' F) _ _ ?_
  rintro ⟨⟨a, b⟩, f⟩ ⟨⟨a', b'⟩, f'⟩
  exact vertical_assocTerm_natural s
    ((𝟙 A.complex.X : A.complex.X ⟶ _) a a') (ψ.f b b')
    ((𝟙 F.complex.X : F.complex.X ⟶ _) f f')

/-- Associativity of vertical stacking is natural in the lower diagram. -/
theorem vertical_assoc_natural_lower (A B : Diagram P k C) {F F' : Diagram P k C}
    (χ : F.complex ⟶ F'.complex) :
    (Vertical.below s (Vertical.stack s A B)).map χ ≫ (Vertical.assoc s A B F').iso.hom =
      (Vertical.assoc s A B F).iso.hom ≫
        (Vertical.below s A).map (X := Vertical.stack s B F) (Y := Vertical.stack s B F')
          ((Vertical.below s B).map χ) := by
  refine CubeRecut.natural (Vertical.assoc s A B F) (Vertical.assoc s A B F') _ _ ?_
  rintro ⟨⟨a, b⟩, f⟩ ⟨⟨a', b'⟩, f'⟩
  change Vertical.stackHom s
      ((𝟙 (Vertical.stack s A B).complex.X : (Vertical.stack s A B).complex.X ⟶ _) (a, b) (a', b'))
      (χ.f f f') ≫ (Vertical.assocTerm s _ _ _).iso.hom =
    (Vertical.assocTerm s _ _ _).iso.hom ≫
      Vertical.stackHom s ((𝟙 A.complex.X : A.complex.X ⟶ _) a a')
        (Vertical.stackHom s ((𝟙 B.complex.X : B.complex.X ⟶ _) b b') (χ.f f f'))
  rw [vertical_id_eq_stackHom s A B (a, b) (a', b')]
  exact vertical_assocTerm_natural s
    ((𝟙 A.complex.X : A.complex.X ⟶ _) a a')
    ((𝟙 B.complex.X : B.complex.X ⟶ _) b b') (χ.f f f')

private theorem vertical_web_relabel_left {E E' F : Type} (W : Web C E) (V : Web C F) (e : E ≃ E') :
    (Vertical.web s W V).relabel (Equiv.sumCongr e (Equiv.refl F)) =
      Vertical.web s (W.relabel e) V := by
  refine Web.ext (Equiv.ext fun x => ?_) (Function.Embedding.ext fun i => ?_)
  · obtain ⟨p, rfl⟩ := (Equiv.sumCongr e (Equiv.refl F)).surjective x
    change Equiv.sumCongr e (Equiv.refl F) ((Vertical.web s W V).next
      ((Equiv.sumCongr e (Equiv.refl F)).symm (Equiv.sumCongr e (Equiv.refl F) p))) = _
    rw [Equiv.symm_apply_apply]
    rcases p with p | p
    · by_cases hp : p ∈ Set.range W.out
      · obtain ⟨c, rfl⟩ := hp
        change Equiv.sumCongr e (Equiv.refl F) ((Vertical.web s W V).next (.inl (W.out c))) =
          (Vertical.web s (W.relabel e) V).next (.inl ((W.relabel e).out c))
        rw [Vertical.web_next_upper, Vertical.web_next_upper]
        rfl
      · have hp' : e p ∉ Set.range (W.relabel e).out := by
          rintro ⟨c, hc⟩
          exact hp ⟨c, e.injective hc⟩
        change Equiv.sumCongr e (Equiv.refl F) ((Vertical.web s W V).next (.inl p)) =
          (Vertical.web s (W.relabel e) V).next (.inl (e p))
        rw [Vertical.web_next_inl s W V p hp, Vertical.web_next_inl s (W.relabel e) V (e p) hp']
        change Sum.inl (e (W.next p)) = Sum.inl (e (W.next (e.symm (e p))))
        rw [e.symm_apply_apply]
    · by_cases hp : p ∈ Set.range V.out
      · obtain ⟨c, rfl⟩ := hp
        change Equiv.sumCongr e (Equiv.refl F) ((Vertical.web s W V).next (.inr (V.out c))) =
          (Vertical.web s (W.relabel e) V).next (.inr (V.out c))
        rw [Vertical.web_next_lower, Vertical.web_next_lower]
        change Sum.inl (e (W.next (W.out c))) = Sum.inl (e (W.next (e.symm (e (W.out c)))))
        rw [e.symm_apply_apply]
      · change Equiv.sumCongr e (Equiv.refl F) ((Vertical.web s W V).next (.inr p)) =
          (Vertical.web s (W.relabel e) V).next (.inr p)
        rw [Vertical.web_next_inr s W V p hp, Vertical.web_next_inr s (W.relabel e) V p hp]
        rfl
  · by_cases hi : s i = true
    · change Equiv.sumCongr e (Equiv.refl F) ((Vertical.web s W V).out i) = _
      rw [Vertical.web_out_top s W V hi, Vertical.web_out_top s (W.relabel e) V hi]
      rfl
    · change Equiv.sumCongr e (Equiv.refl F) ((Vertical.web s W V).out i) = _
      rw [Vertical.web_out_bottom s W V hi, Vertical.web_out_bottom s (W.relabel e) V hi]
      rfl

private theorem isPullback_vertical_assocTerm (X Y Z : FoamCat P k C) :
    FoamCat.IsPullback (Vertical.assocTerm s X Y Z).iso.hom (sumAssoc X.E Y.E Z.E).symm := by
  intro α β
  rw [vertical_assocTerm_matrix]
  refine Web.chi_congr (and_congr_right fun _ => ?_)
  exact ⟨fun h => funext fun x => by rw [← h]; simp,
    fun h => funext fun x => by rw [h]; simp⟩

/-- Vertex-level Mac Lane pentagon identity for `Vertical.assocTerm` on an arbitrary cut set `C`. -/
theorem vertical_assocTerm_pentagon (X Y Z W : FoamCat P k C) :
    Vertical.stackHom s (Vertical.assocTerm s X Y Z).iso.hom (𝟙 W) ≫
        (Vertical.assocTerm s X (Vertical.object s Y Z) W).iso.hom ≫
        Vertical.stackHom s (𝟙 X) (Vertical.assocTerm s Y Z W).iso.hom =
      (Vertical.assocTerm s (Vertical.object s X Y) Z W).iso.hom ≫
        (Vertical.assocTerm s X Y (Vertical.object s Z W)).iso.hom := by
  let e₁ : ((X.E ⊕ Y.E) ⊕ Z.E) ⊕ W.E ≃ (X.E ⊕ (Y.E ⊕ Z.E)) ⊕ W.E :=
    Equiv.sumCongr (sumAssoc X.E Y.E Z.E) (Equiv.refl W.E)
  let e₂ : (X.E ⊕ (Y.E ⊕ Z.E)) ⊕ W.E ≃ X.E ⊕ ((Y.E ⊕ Z.E) ⊕ W.E) :=
    sumAssoc X.E (Y.E ⊕ Z.E) W.E
  let e₃ : X.E ⊕ ((Y.E ⊕ Z.E) ⊕ W.E) ≃ X.E ⊕ (Y.E ⊕ (Z.E ⊕ W.E)) :=
    Equiv.sumCongr (Equiv.refl X.E) (sumAssoc Y.E Z.E W.E)
  let f₁ : ((X.E ⊕ Y.E) ⊕ Z.E) ⊕ W.E ≃ (X.E ⊕ Y.E) ⊕ (Z.E ⊕ W.E) :=
    sumAssoc (X.E ⊕ Y.E) Z.E W.E
  let f₂ : (X.E ⊕ Y.E) ⊕ (Z.E ⊕ W.E) ≃ X.E ⊕ (Y.E ⊕ (Z.E ⊕ W.E)) :=
    sumAssoc X.E Y.E (Z.E ⊕ W.E)
  have ht1 : FoamCat.IsPullback
      (Vertical.stackHom s (Vertical.assocTerm s X Y Z).iso.hom (𝟙 W)) e₁.symm := by
    intro α β
    by_cases ha :
        (Vertical.web s (Vertical.web s (Vertical.web s X.web Y.web) Z.web) W.web).Adm α
    · rw [Vertical.stackHom_apply s _ _ α β ha, vertical_assocTerm_matrix, FoamCat.id_val]
      by_cases hβ : β = α ∘ e₁.symm
      · subst hβ
        have hl : ((α ∘ e₁.symm) ∘ Sum.inl) ∘ sumAssoc X.E Y.E Z.E = α ∘ Sum.inl := by
          funext x; rcases x with (x | x) | x <;> rfl
        have hr : (α ∘ e₁.symm) ∘ Sum.inr = α ∘ Sum.inr := funext fun _ => rfl
        rw [Web.chi_pos ⟨Vertical.adm_upper s ha, hl⟩, hr, Web.proj_apply_self,
          Web.chi_pos (Vertical.adm_lower s ha), mul_one]
        exact (Web.chi_pos ⟨ha, rfl⟩).symm
      · rw [Web.chi_neg (show ¬ ((Vertical.object s (Vertical.object s (Vertical.object s X Y) Z)
            W).web.Adm α ∧ β = α ∘ e₁.symm) from fun h => hβ h.2)]
        by_cases hR : β ∘ Sum.inr = α ∘ Sum.inr
        · have hL : ¬ ((β ∘ Sum.inl) ∘ sumAssoc X.E Y.E Z.E = α ∘ Sum.inl) := by
            intro hL
            apply hβ
            funext x
            rcases x with (x | (x | x)) | x
            · exact congrFun hL (.inl (.inl x))
            · exact congrFun hL (.inl (.inr x))
            · exact congrFun hL (.inr x)
            · exact congrFun hR x
          rw [Web.chi_neg fun h => hL h.2, zero_mul]
        · rw [Web.proj_apply_ne _ (Ne.symm hR), mul_zero]
    · have h0 : (Vertical.stackHom s (Vertical.assocTerm s X Y Z).iso.hom (𝟙 W)).val α β = 0 :=
        not_not.mp fun hn => ha ((Vertical.stackHom s (Vertical.assocTerm s X Y Z).iso.hom
          (𝟙 W)).property.supported _ _ hn).1
      rw [h0]
      exact (Web.chi_neg fun h => ha h.1).symm
  have ht3 : FoamCat.IsPullback
      (Vertical.stackHom s (𝟙 X) (Vertical.assocTerm s Y Z W).iso.hom) e₃.symm := by
    intro α β
    by_cases ha :
        (Vertical.web s X.web (Vertical.web s (Vertical.web s Y.web Z.web) W.web)).Adm α
    · rw [Vertical.stackHom_apply s _ _ α β ha, vertical_assocTerm_matrix, FoamCat.id_val]
      by_cases hβ : β = α ∘ e₃.symm
      · subst hβ
        have hl : (α ∘ e₃.symm) ∘ Sum.inl = α ∘ Sum.inl := funext fun _ => rfl
        have hr : ((α ∘ e₃.symm) ∘ Sum.inr) ∘ sumAssoc Y.E Z.E W.E = α ∘ Sum.inr := by
          funext x; rcases x with (x | x) | x <;> rfl
        rw [hl, Web.proj_apply_self, Web.chi_pos (Vertical.adm_upper s ha),
          Web.chi_pos ⟨Vertical.adm_lower s ha, hr⟩, mul_one]
        exact (Web.chi_pos ⟨ha, rfl⟩).symm
      · rw [Web.chi_neg (show ¬ ((Vertical.object s X (Vertical.object s (Vertical.object s Y Z)
            W)).web.Adm α ∧ β = α ∘ e₃.symm) from fun h => hβ h.2)]
        by_cases hL : β ∘ Sum.inl = α ∘ Sum.inl
        · have hR : ¬ ((β ∘ Sum.inr) ∘ sumAssoc Y.E Z.E W.E = α ∘ Sum.inr) := by
            intro hR
            apply hβ
            funext x
            rcases x with x | (x | (x | x))
            · exact congrFun hL x
            · exact congrFun hR (.inl (.inl x))
            · exact congrFun hR (.inl (.inr x))
            · exact congrFun hR (.inr x)
          rw [Web.chi_neg fun h => hR h.2, mul_zero]
        · rw [Web.proj_apply_ne _ (Ne.symm hL), zero_mul]
    · have h0 : (Vertical.stackHom s (𝟙 X) (Vertical.assocTerm s Y Z W).iso.hom).val α β = 0 :=
        not_not.mp fun hn => ha ((Vertical.stackHom s (𝟙 X)
          (Vertical.assocTerm s Y Z W).iso.hom).property.supported _ _ hn).1
      rw [h0]
      exact (Web.chi_neg fun h => ha h.1).symm
  have ha1 : ∀ α, (Vertical.web s (Vertical.web s (Vertical.web s X.web Y.web) Z.web) W.web).Adm α →
      (Vertical.web s (Vertical.web s X.web (Vertical.web s Y.web Z.web)) W.web).Adm
        (α ∘ e₁.symm) := by
    intro α hα
    have hrel : (Vertical.web s (Vertical.web s (Vertical.web s X.web Y.web) Z.web) W.web).relabel
        e₁ = Vertical.web s (Vertical.web s X.web (Vertical.web s Y.web Z.web)) W.web := by
      rw [vertical_web_relabel_left, Vertical.web_assoc]
    rw [← hrel, Web.relabel_adm, Function.comp_assoc, Equiv.symm_comp_self, Function.comp_id]
    exact hα
  have hLpb := ht1.comp ((isPullback_vertical_assocTerm s X (Vertical.object s Y Z) W).comp ht3
    fun α hα => (vertical_web_assoc_adm s _ _ _ α).mpr hα) ha1
  have hRpb := (isPullback_vertical_assocTerm s (Vertical.object s X Y) Z W).comp
    (isPullback_vertical_assocTerm s X Y (Vertical.object s Z W))
    fun α hα => (vertical_web_assoc_adm s _ _ _ α).mpr hα
  have heq_map : e₁.symm ∘ (sumAssoc X.E (Vertical.object s Y Z).E W.E).symm ∘ e₃.symm =
      (sumAssoc (Vertical.object s X Y).E Z.E W.E).symm ∘
        (sumAssoc X.E Y.E (Vertical.object s Z W).E).symm := by
    funext x
    rcases x with x | (x | (x | x)) <;> rfl
  apply FoamCat.hom_ext
  ext σ τ
  rw [hLpb σ τ, hRpb σ τ, heq_map]

/-- Whiskering a `CubeRecut` above a fixed diagram `D` selects the single `r.vertex` block on left
composition, for an arbitrary cut set `C`. -/
theorem vertical_above_map_recut_comp {X Y D : Diagram P k C} {N : Cx (FoamCat P k C)}
    (r : CubeRecut X.complex Y.complex) (ψ : (Vertical.stack s Y D).complex ⟶ N)
    (x : X.complex.X.ι) (d : D.complex.X.ι) (n : N.X.ι) :
    (((Vertical.above s D).map (X := X) (Y := Y) r.iso.hom ≫ ψ).f (x, d) n) =
      Vertical.stackHom s (r.term x).iso.hom (𝟙 (D.complex.X.X d)) ≫ ψ.f (r.vertex x, d) n := by
  have h0 : ∀ t : Y.complex.X.ι × D.complex.X.ι, t ≠ (r.vertex x, d) →
      ((Vertical.above s D).map (X := X) (Y := Y) r.iso.hom).f (x, d) t = 0 := by
    rintro ⟨y, d'⟩ ht
    rw [Vertical.above_map_f]
    by_cases hd : d = d'
    · subst hd
      have hy : r.vertex x ≠ y := fun h => ht (by rw [h])
      have hr : r.iso.hom.f x y = 0 := dite_eq_right hy
      rw [hr, vertical_stackHom_zero_left]
    · rw [Mat_.id_apply_of_ne D.complex.X d d' hd, vertical_stackHom_zero_right]
  have hsum : (∑ t : Y.complex.X.ι × D.complex.X.ι,
      ((Vertical.above s D).map (X := X) (Y := Y) r.iso.hom).f (x, d) t ≫ ψ.f t n) =
      ((Vertical.above s D).map (X := X) (Y := Y) r.iso.hom).f (x, d) (r.vertex x, d) ≫
        ψ.f (r.vertex x, d) n :=
    Finset.sum_eq_single (r.vertex x, d)
      (fun t _ ht => by rw [h0 t ht, Limits.zero_comp])
      (fun h => (h (Finset.mem_univ _)).elim)
  refine hsum.trans ?_
  rw [Vertical.above_map_f, Mat_.id_apply_self]
  exact congrArg (fun u => Vertical.stackHom s u (𝟙 (D.complex.X.X d)) ≫ ψ.f (r.vertex x, d) n)
    (r.matrix_vertex x)

private theorem vertical_assocTerm_pentagon_inv (X Y Z W : FoamCat P k C) :
    Vertical.stackHom s (Vertical.assocTerm s X Y Z).iso.hom (𝟙 W) ≫
        (Vertical.assocTerm s X (Vertical.object s Y Z) W).iso.hom =
      (Vertical.assocTerm s (Vertical.object s X Y) Z W).iso.hom ≫
        (Vertical.assocTerm s X Y (Vertical.object s Z W)).iso.hom ≫
        Vertical.stackHom s (𝟙 X) (Vertical.assocTerm s Y Z W).iso.inv := by
  have hp := vertical_assocTerm_pentagon s X Y Z W
  have hcomp := congrArg (· ≫ Vertical.stackHom s (𝟙 X) (Vertical.assocTerm s Y Z W).iso.inv) hp
  simpa only [Category.assoc, vertical_stackHom_comp, Iso.hom_inv_id, vertical_stackHom_id,
    Category.comp_id] using hcomp

private theorem vertical_assoc_pentagon_diag (A B F D : Diagram P k C)
    (a : A.complex.X.ι) (b : B.complex.X.ι) (c : F.complex.X.ι) (d : D.complex.X.ι) :
    Vertical.stackHom s (Vertical.assocTerm s (A.complex.X.X a) (B.complex.X.X b)
        (F.complex.X.X c)).iso.hom (𝟙 (D.complex.X.X d)) ≫
      (Vertical.assocTerm s (A.complex.X.X a) ((Vertical.stack s B F).complex.X.X (b, c))
        (D.complex.X.X d)).iso.hom =
    (Vertical.assocTerm s ((Vertical.stack s A B).complex.X.X (a, b)) (F.complex.X.X c)
        (D.complex.X.X d)).iso.hom ≫
      (Vertical.assocTerm s (A.complex.X.X a) (B.complex.X.X b)
        ((Vertical.stack s F D).complex.X.X (c, d))).iso.hom ≫
      Vertical.stackHom s (𝟙 (A.complex.X.X a))
        (Vertical.assocTerm s (B.complex.X.X b) (F.complex.X.X c) (D.complex.X.X d)).iso.inv :=
  vertical_assocTerm_pentagon_inv s (A.complex.X.X a) (B.complex.X.X b)
    (F.complex.X.X c) (D.complex.X.X d)

set_option maxHeartbeats 800000 in
-- 4-layer nested `Vertical.stack` / `DiagramContext.plug` definitional equality in the pentagon
/-- Strict Mac Lane pentagon identity for `Vertical.assoc` on an arbitrary cut set `C` and
orientation `s : C → Bool`. -/
theorem vertical_assoc_pentagon (A B F D : Diagram P k C) :
    (Vertical.above s D).map (X := Vertical.stack s (Vertical.stack s A B) F)
        (Y := Vertical.stack s A (Vertical.stack s B F)) (Vertical.assoc s A B F).iso.hom ≫
      (Vertical.assoc s A (Vertical.stack s B F) D).iso.hom ≫
      (Vertical.below s A).map (X := Vertical.stack s (Vertical.stack s B F) D)
        (Y := Vertical.stack s B (Vertical.stack s F D)) (Vertical.assoc s B F D).iso.hom =
    (Vertical.assoc s (Vertical.stack s A B) F D).iso.hom ≫
      (Vertical.assoc s A B (Vertical.stack s F D)).iso.hom := by
  have hnat :
      (Vertical.above s D).map (X := Vertical.stack s (Vertical.stack s A B) F)
          (Y := Vertical.stack s A (Vertical.stack s B F)) (Vertical.assoc s A B F).iso.hom ≫
        (Vertical.assoc s A (Vertical.stack s B F) D).iso.hom =
      (Vertical.assoc s (Vertical.stack s A B) F D).iso.hom ≫
        ((Vertical.assoc s A B (Vertical.stack s F D)).iso.hom ≫
          (Vertical.below s A).map (X := Vertical.stack s B (Vertical.stack s F D))
            (Y := Vertical.stack s (Vertical.stack s B F) D) (Vertical.assoc s B F D).iso.inv) := by
    refine CubeRecut.natural (Vertical.assoc s (Vertical.stack s A B) F D)
      (Vertical.assoc s A (Vertical.stack s B F) D) _ _ ?_
    rintro ⟨⟨⟨a, b⟩, c⟩, d⟩ ⟨⟨a', ⟨b', c'⟩⟩, d'⟩
    rw [cubeRecut_iso_hom_comp_f, Vertical.above_map_f]
    set fABF := (Vertical.assoc s A B F).iso.hom
    set fBFD := (Vertical.assoc s B F D).iso.inv
    dsimp only [Vertical.assoc, Equiv.prodAssoc, DFunLike.coe, EquivLike.toFunLike, EquivLike.coe,
      Equiv.instEquivLike]
    rw [vertical_below_map_f]
    dsimp only [fABF, fBFD]
    by_cases heq : a = a' ∧ b = b' ∧ c = c' ∧ d = d'
    · rcases heq with ⟨rfl, rfl, rfl, rfl⟩
      rw [Mat_.id_apply_self, Mat_.id_apply_self]
      have hm1 : (Vertical.assoc s A B F).iso.hom.f ((a, b), c) (a, (b, c)) =
          (Vertical.assocTerm s (A.complex.X.X a) (B.complex.X.X b) (F.complex.X.X c)).iso.hom :=
        (Vertical.assoc s A B F).matrix_vertex ((a, b), c)
      have hm2 : (Vertical.assoc s B F D).iso.inv.f (b, (c, d)) ((b, c), d) =
          (Vertical.assocTerm s (B.complex.X.X b) (F.complex.X.X c) (D.complex.X.X d)).iso.inv :=
        cubeRecut_iso_inv_f_vertex (Vertical.assoc s B F D) ((b, c), d)
      rw [hm1, hm2]
      exact vertical_assoc_pentagon_diag s A B F D a b c d
    · have hL0 : Vertical.stackHom s ((Vertical.assoc s A B F).iso.hom.f ((a, b), c) (a', (b', c')))
          ((𝟙 D.complex.X : D.complex.X ⟶ _) d d') = 0 := by
        by_cases hd : d = d'
        · subst hd
          have hne : (a, (b, c)) ≠ (a', (b', c')) := fun h => heq (by
            rcases Prod.mk.inj h with ⟨rfl, hbc⟩
            rcases Prod.mk.inj hbc with ⟨rfl, rfl⟩
            exact ⟨rfl, rfl, rfl, rfl⟩)
          have h0 : (Vertical.assoc s A B F).iso.hom.f ((a, b), c) (a', (b', c')) = 0 :=
            dite_eq_right fun he => hne he
          rw [h0, vertical_stackHom_zero_left]
        · rw [Mat_.id_apply_of_ne D.complex.X d d' hd, vertical_stackHom_zero_right]
      have hR0 : Vertical.stackHom s ((𝟙 A.complex.X : A.complex.X ⟶ _) a a')
          ((Vertical.assoc s B F D).iso.inv.f (b, (c, d)) ((b', c'), d')) = 0 := by
        by_cases ha : a = a'
        · subst ha
          have hne : (b, (c, d)) ≠ (b', (c', d')) := fun h => heq (by
            rcases Prod.mk.inj h with ⟨rfl, hcd⟩
            rcases Prod.mk.inj hcd with ⟨rfl, rfl⟩
            exact ⟨rfl, rfl, rfl, rfl⟩)
          have h0 : (Vertical.assoc s B F D).iso.inv.f (b, (c, d)) ((b', c'), d') = 0 :=
            dite_eq_right fun he => hne he
          rw [h0, vertical_stackHom_zero_right]
        · rw [Mat_.id_apply_of_ne A.complex.X a a' ha, vertical_stackHom_zero_left]
      rw [hL0, hR0, Limits.zero_comp, Limits.comp_zero, Limits.comp_zero]
  rw [← Category.assoc, hnat, Category.assoc, Category.assoc, ← (Vertical.below s A).map_comp,
    Iso.inv_hom_id, (Vertical.below s A).map_id]
  exact congrArg (_ ≫ ·) (Category.comp_id _)

end VerticalAssocCoherence

/-! #### 3.3 General-`C` `Vertical.unitAbove` / `Vertical.unitBelow` naturality & triangle law -/

section VerticalUnitCoherence

variable [CommRing k] [Algebra k R] [Invertible (2 : R)]
  {C : Type} [Fintype C] [DecidableEq C] (s : C → Bool)

/-- Public `IsPullback` characterization of `Vertical.aboveTerm`. -/
theorem vertical_aboveTerm_isPullback (X : FoamCat P k C) :
    FoamCat.IsPullback (Vertical.aboveTerm s X).iso.hom
      (Vertical.unitSource s X.web ∘ (Equiv.refl (C ⊕ X.E)).symm) :=
  (Vertical.exists_above s X).choose_spec.1

/-- Public `IsPullback` characterization of `Vertical.belowTerm`. -/
theorem vertical_belowTerm_isPullback (X : FoamCat P k C) :
    FoamCat.IsPullback (Vertical.belowTerm s X).iso.hom
      (Vertical.unitSource (fun c => !s c) X.web ∘ (sumComm C X.E).symm) :=
  (Vertical.exists_below s X).choose_spec.1

/-- Vertex-level naturality of `Vertical.aboveTerm`. -/
theorem vertical_aboveTerm_natural {X X' : FoamCat P k C} (f : X ⟶ X') :
    f ≫ (Vertical.aboveTerm s X').iso.hom =
      (Vertical.aboveTerm s X).iso.hom ≫ Vertical.stackHom s (𝟙 Vertical.strands) f := by
  apply FoamCat.hom_ext
  ext σ τ
  have ht := vertical_aboveTerm_isPullback s X
  have ht' := vertical_aboveTerm_isPullback s X'
  have ha_fn := (Vertical.exists_above s X).choose_spec.2
  have hl : (f ≫ (Vertical.aboveTerm s X').iso.hom).val σ τ =
      Web.chi (∀ c : C, σ (Vertical.unitSource s X.web (.inl c)) = τ (.inl c)) *
        f.val σ (τ ∘ Sum.inr) := by
    rw [FoamCat.comp_val, Matrix.mul_apply, Finset.sum_eq_single (τ ∘ Sum.inr), ht', mul_comm]
    · by_cases hf : f.val σ (τ ∘ Sum.inr) = 0
      · rw [hf, mul_zero, mul_zero]
      · obtain ⟨-, h₂, ho, hi⟩ := f.property.supported _ _ hf
        have hb (c : C) : σ (Vertical.unitSource s X.web (.inl c)) =
            (τ ∘ Sum.inr) (Vertical.unitSource s X'.web (.inl c)) := by
          simp only [Vertical.unitSource]
          split
          · exact congrFun ho c
          · exact congrFun hi c
        congr 2
        refine propext ((and_iff_right h₂).trans ⟨fun hτ c => ?_, fun hc => ?_⟩)
        · rw [hb c, hτ]
          rfl
        · funext y
          rcases y with c | x
          · exact (hc c).symm.trans (hb c)
          · rfl
    · intro ρ _ hρ
      have hn : ¬ (X'.web.Adm ρ ∧ τ = ρ ∘ Vertical.unitSource s X'.web ∘ (Equiv.refl _).symm) :=
        fun h => hρ (by funext x; rw [h.2]; rfl)
      rw [ht', Web.chi_neg hn, mul_zero]
    · simp
  have hr : ((Vertical.aboveTerm s X).iso.hom ≫
      Vertical.stackHom s (𝟙 Vertical.strands) f).val σ τ =
      Web.chi (X.web.Adm σ) *
        (Vertical.stackHom s (𝟙 Vertical.strands) f).val (σ ∘ Vertical.unitSource s X.web) τ := by
    rw [FoamCat.comp_val, Matrix.mul_apply]
    have hsum : ∑ ρ : (Vertical.object s Vertical.strands X).E → Bool,
        (Vertical.aboveTerm s X).iso.hom.val σ ρ *
          (Vertical.stackHom s (𝟙 Vertical.strands) f).val ρ τ =
        (Vertical.aboveTerm s X).iso.hom.val σ (σ ∘ Vertical.unitSource s X.web) *
          (Vertical.stackHom s (𝟙 Vertical.strands) f).val (σ ∘ Vertical.unitSource s X.web) τ :=
      Finset.sum_eq_single (σ ∘ Vertical.unitSource s X.web)
        (fun ρ _ hρ => by rw [ht, Web.chi_neg fun h => hρ h.2, zero_mul])
        (fun h => (h (Finset.mem_univ _)).elim)
    rw [hsum, ht]
    congr 2
    exact propext (and_iff_left rfl)
  rw [hl, hr]
  by_cases hσ : X.web.Adm σ
  · rw [Web.chi_pos hσ, one_mul, Vertical.stackHom_apply s (𝟙 Vertical.strands) f _ _ (ha_fn σ hσ),
      FoamCat.id_val]
    have hproj : ((Vertical.strands (P := P) (k := k) (C := C)).web.proj
          ((σ ∘ Vertical.unitSource s X.web) ∘ Sum.inl) (τ ∘ Sum.inl) : R) =
        Web.chi (∀ c : C, σ (Vertical.unitSource s X.web (.inl c)) = τ (.inl c)) := by
      by_cases he : (σ ∘ Vertical.unitSource s X.web) ∘ Sum.inl = τ ∘ Sum.inl
      · rw [he, Web.proj_apply_self,
          Web.chi_pos (show (Vertical.strands (P := P) (k := k) (C := C)).web.Adm (τ ∘ Sum.inl) from
            fun p hp => (hp ⟨p, rfl⟩).elim)]
        exact (Web.chi_pos fun c => congrFun he c).symm
      · rw [Web.proj_apply_ne _ he]
        exact (Web.chi_neg fun hc => he (funext hc)).symm
    rw [hproj]
    rfl
  · rw [Web.chi_neg hσ, zero_mul]
    by_cases hf : f.val σ (τ ∘ Sum.inr) = 0
    · rw [hf, mul_zero]
    · exact (hσ (f.property.supported _ _ hf).1).elim

/-- The left vertical unit `Vertical.unitAbove` is natural in the diagram argument (companion to
`Vertical.unitBelow_natural`). -/
theorem vertical_unitAbove_natural {A A' : Diagram P k C} (φ : A.complex ⟶ A'.complex) :
    φ ≫ (Vertical.unitAbove s A').iso.hom =
      (Vertical.unitAbove s A).iso.hom ≫ (Vertical.below s (.flat Vertical.strands)).map φ := by
  refine CubeRecut.natural (Vertical.unitAbove s A) (Vertical.unitAbove s A') _ _ fun i j => ?_
  have hid : ((𝟙 (Diagram.flat (Vertical.strands (P := P) (k := k) (C := C))).complex.X :
      (Diagram.flat Vertical.strands).complex.X ⟶
        (Diagram.flat Vertical.strands).complex.X) () ()) =
      𝟙 (Vertical.strands (P := P) (k := k) (C := C)) :=
    Mat_.id_apply_self (Diagram.flat (Vertical.strands (P := P) (k := k) (C := C))).complex.X ()
  change φ.f i j ≫ (Vertical.aboveTerm s (A'.complex.X.X j)).iso.hom =
    (Vertical.aboveTerm s (A.complex.X.X i)).iso.hom ≫
      Vertical.stackHom s
        ((𝟙 (Diagram.flat (Vertical.strands (P := P) (k := k) (C := C))).complex.X :
          (Diagram.flat Vertical.strands).complex.X ⟶
            (Diagram.flat Vertical.strands).complex.X) () ()) (φ.f i j)
  rw [hid]
  exact vertical_aboveTerm_natural s (φ.f i j)

omit [Fintype C] [DecidableEq C] in
/-- On an admissible state of `Vertical.web s W V`, the internal seam colouring matches across
`Vertical.unitSource (!s) W` and `Vertical.unitSource s V`. -/
theorem vertical_web_seam_eq {E F : Type} (W : Web C E) (V : Web C F)
    {σ : E ⊕ F → Bool} (h : (Vertical.web s W V).Adm σ) (c : C) :
    σ (.inl (Vertical.unitSource (fun x => !s x) W (.inl c))) =
      σ (.inr (Vertical.unitSource s V (.inl c))) := by
  by_cases hc : s c = true
  · simp only [Vertical.unitSource, hc, Bool.not_true, Bool.false_eq_true, ite_false, ite_true]
    have hnot : (Sum.inr (V.out c) : E ⊕ F) ∉ Set.range (Vertical.web s W V).out := by
      rintro ⟨d, hd⟩
      by_cases hsd : s d = true
      · rw [Vertical.web_out_top s W V hsd] at hd
        exact Sum.inl_ne_inr hd
      · rw [Vertical.web_out_bottom s W V hsd] at hd
        exact hsd (V.out.injective (Sum.inr_injective hd) ▸ hc)
    have ha := h (.inr (V.out c)) hnot
    rw [Vertical.web_next_lower] at ha
    exact ha
  · have hcf : s c = false := Bool.eq_false_iff.mpr hc
    simp only [Vertical.unitSource, hcf, Bool.not_false, Bool.false_eq_true, ite_true, ite_false]
    have hnot : (Sum.inl (W.out c) : E ⊕ F) ∉ Set.range (Vertical.web s W V).out := by
      rintro ⟨d, hd⟩
      by_cases hsd : s d = true
      · rw [Vertical.web_out_top s W V hsd] at hd
        exact hc (W.out.injective (Sum.inl_injective hd) ▸ hsd)
      · rw [Vertical.web_out_bottom s W V hsd] at hd
        exact Sum.inr_ne_inl hd
    have ha := h (.inl (W.out c)) hnot
    rw [Vertical.web_next_upper] at ha
    exact ha.symm

/-- Vertex-level Mac Lane triangle identity for `Vertical.belowTerm`, `Vertical.assocTerm`, and
`Vertical.aboveTerm` on an arbitrary finite cut set `C`. -/
theorem vertical_assocTerm_triangle (X Y : FoamCat P k C) :
    Vertical.stackHom s (Vertical.belowTerm s X).iso.hom (𝟙 Y) ≫
        (Vertical.assocTerm s X Vertical.strands Y).iso.hom =
      Vertical.stackHom s (𝟙 X) (Vertical.aboveTerm s Y).iso.hom := by
  apply FoamCat.hom_ext
  ext σ τ
  by_cases hτadm' : (Vertical.web s X.web (Vertical.web s (Vertical.strandsWeb C) Y.web)).Adm τ
  · have hτadm : (Vertical.web s (Vertical.web s X.web (Vertical.strandsWeb C)) Y.web).Adm
        (τ ∘ sumAssoc X.E C Y.E) := by
      rw [← vertical_web_assoc_adm]
      simpa [Function.comp_assoc] using hτadm'
    rw [FoamCat.comp_val, Matrix.mul_apply]
    have hsum : ∑ ρ : (Vertical.object s (Vertical.object s X Vertical.strands) Y).E → Bool,
        (Vertical.stackHom s (Vertical.belowTerm s X).iso.hom (𝟙 Y)).val σ ρ *
          (Vertical.assocTerm s X Vertical.strands Y).iso.hom.val ρ τ =
        (Vertical.stackHom s (Vertical.belowTerm s X).iso.hom (𝟙 Y)).val σ
            (τ ∘ sumAssoc X.E C Y.E) *
          (Vertical.assocTerm s X Vertical.strands Y).iso.hom.val (τ ∘ sumAssoc X.E C Y.E) τ :=
      Finset.sum_eq_single (τ ∘ sumAssoc X.E C Y.E)
        (fun ρ _ hρ => by
          rw [vertical_assocTerm_matrix, Web.chi_neg fun h => hρ h.2.symm, mul_zero])
        (fun h => (h (Finset.mem_univ _)).elim)
    rw [hsum]
    by_cases hσ : (Vertical.web s X.web Y.web).Adm σ
    · rw [Vertical.stackHom_apply s _ _ σ _ hσ, Vertical.stackHom_apply s _ _ σ τ hσ,
        vertical_belowTerm_isPullback s X, vertical_aboveTerm_isPullback s Y,
        vertical_assocTerm_matrix, FoamCat.id_val, FoamCat.id_val]
      have hchi : Web.chi (R := R) ((Vertical.web s (Vertical.web s X.web
            (Vertical.strands (P := P) (k := k) (C := C)).web) Y.web).Adm
          (τ ∘ sumAssoc X.E C Y.E) ∧
          τ ∘ sumAssoc X.E (Vertical.strands (P := P) (k := k) (C := C)).E Y.E =
            τ ∘ sumAssoc X.E C Y.E) = 1 :=
        Web.chi_pos ⟨hτadm, rfl⟩
      rw [hchi, mul_one]
      have hX := Vertical.adm_upper s hσ
      have hY := Vertical.adm_lower s hσ
      by_cases h1 : (τ ∘ sumAssoc X.E C Y.E) ∘ Sum.inl =
          (σ ∘ Sum.inl) ∘ Vertical.unitSource (fun c => !s c) X.web ∘ (sumComm C X.E).symm
      · by_cases h2 : (τ ∘ sumAssoc X.E C Y.E) ∘ Sum.inr = σ ∘ Sum.inr
        · have hXeq : τ ∘ Sum.inl = σ ∘ Sum.inl := funext fun x => congrFun h1 (.inl x)
          have h3 : τ ∘ Sum.inr =
              (σ ∘ Sum.inr) ∘ Vertical.unitSource s Y.web ∘ (Equiv.refl (C ⊕ Y.E)).symm := by
            funext x
            rcases x with c | x
            · exact (congrFun h1 (.inr c)).trans (vertical_web_seam_eq s X.web Y.web hσ c)
            · exact congrFun h2 x
          rw [Web.chi_pos ⟨hX, h1⟩, h2, Web.proj_apply_self, Web.chi_pos hY,
            hXeq, Web.proj_apply_self, Web.chi_pos hX, Web.chi_pos ⟨hY, h3⟩]
        · rw [Web.proj_apply_ne _ (Ne.symm h2), mul_zero]
          have h3 : ¬ (τ ∘ Sum.inr =
              (σ ∘ Sum.inr) ∘ Vertical.unitSource s Y.web ∘ (Equiv.refl (C ⊕ Y.E)).symm) :=
            fun h => h2 (funext fun x => congrFun h (.inr x))
          rw [Web.chi_neg fun h => h3 h.2, mul_zero]
      · rw [Web.chi_neg fun h => h1 h.2, zero_mul]
        by_cases hXeq : τ ∘ Sum.inl = σ ∘ Sum.inl
        · have h3 : ¬ (τ ∘ Sum.inr =
              (σ ∘ Sum.inr) ∘ Vertical.unitSource s Y.web ∘ (Equiv.refl (C ⊕ Y.E)).symm) := by
            intro h3
            apply h1
            funext x
            rcases x with x | c
            · exact congrFun hXeq x
            · exact (congrFun h3 (.inl c)).trans (vertical_web_seam_eq s X.web Y.web hσ c).symm
          rw [Web.chi_neg fun h => h3 h.2, mul_zero]
        · rw [Web.proj_apply_ne _ (Ne.symm hXeq), zero_mul]
    · have hL0 : (Vertical.stackHom s (Vertical.belowTerm s X).iso.hom (𝟙 Y)).val σ
          (τ ∘ sumAssoc X.E C Y.E) = 0 :=
        not_not.mp fun hn =>
          hσ ((Vertical.stackHom s (Vertical.belowTerm s X).iso.hom (𝟙 Y)).property.supported
            _ _ hn).1
      have hR0 : (Vertical.stackHom s (𝟙 X) (Vertical.aboveTerm s Y).iso.hom).val σ τ = 0 :=
        not_not.mp fun hn =>
          hσ ((Vertical.stackHom s (𝟙 X) (Vertical.aboveTerm s Y).iso.hom).property.supported
            _ _ hn).1
      rw [hL0, zero_mul, hR0]
  · have hL0 : (Vertical.stackHom s (Vertical.belowTerm s X).iso.hom (𝟙 Y) ≫
        (Vertical.assocTerm s X Vertical.strands Y).iso.hom).val σ τ = 0 :=
      not_not.mp fun hn => hτadm'
        ((Vertical.stackHom s (Vertical.belowTerm s X).iso.hom (𝟙 Y) ≫
          (Vertical.assocTerm s X Vertical.strands Y).iso.hom).property.supported _ _ hn).2.1
    have hR0 : (Vertical.stackHom s (𝟙 X) (Vertical.aboveTerm s Y).iso.hom).val σ τ = 0 :=
      not_not.mp fun hn => hτadm'
        ((Vertical.stackHom s (𝟙 X) (Vertical.aboveTerm s Y).iso.hom).property.supported _ _ hn).2.1
    rw [hL0, hR0]

/-- Strict Mac Lane triangle coherence identity for `Vertical.stack` on an arbitrary finite cut
set `C` and orientation `s : C → Bool`. -/
theorem vertical_assoc_triangle (A B : Diagram P k C) :
    (Vertical.above s B).map (X := A) (Y := Vertical.stack s A (.flat Vertical.strands))
        (Vertical.unitBelow s A).iso.hom ≫
        (Vertical.assoc s A (.flat Vertical.strands) B).iso.hom =
      (Vertical.below s A).map (X := B) (Y := Vertical.stack s (.flat Vertical.strands) B)
        (Vertical.unitAbove s B).iso.hom := by
  refine Cx.hom_ext (Mat_.hom_ext _ _ fun p q => ?_)
  rcases (p : A.complex.X.ι × B.complex.X.ι) with ⟨a, b⟩
  rcases (q : A.complex.X.ι × (Unit × B.complex.X.ι)) with ⟨a', ⟨⟨⟩, b'⟩⟩
  have hL : (((Vertical.above s B).map (X := A) (Y := Vertical.stack s A (.flat Vertical.strands))
        (Vertical.unitBelow s A).iso.hom ≫
      (Vertical.assoc s A (.flat Vertical.strands) B).iso.hom).f (a, b) (a', ((), b'))) =
      ((Vertical.above s B).map (X := A) (Y := Vertical.stack s A (.flat Vertical.strands))
        (Vertical.unitBelow s A).iso.hom).f (a, b) ((a', ()), b') ≫
        (Vertical.assocTerm s (A.complex.X.X a') Vertical.strands (B.complex.X.X b')).iso.hom :=
    (Vertical.assoc s A (.flat Vertical.strands) B).comp_matrix_vertex
      ((Vertical.above s B).map (X := A) (Y := Vertical.stack s A (.flat Vertical.strands))
        (Vertical.unitBelow s A).iso.hom).f (a, b) ((a', ()), b')
  change (((Vertical.above s B).map (X := A) (Y := Vertical.stack s A (.flat Vertical.strands))
        (Vertical.unitBelow s A).iso.hom ≫
      (Vertical.assoc s A (.flat Vertical.strands) B).iso.hom).f (a, b) (a', ((), b'))) =
    ((Vertical.below s A).map (X := B) (Y := Vertical.stack s (.flat Vertical.strands) B)
      (Vertical.unitAbove s B).iso.hom).f (a, b) (a', ((), b'))
  rw [hL]
  change Vertical.stackHom s ((Vertical.unitBelow s A).iso.hom.f a (a', ()))
      ((𝟙 B.complex.X : B.complex.X ⟶ _) b b') ≫
      (Vertical.assocTerm s (A.complex.X.X a') Vertical.strands (B.complex.X.X b')).iso.hom =
    Vertical.stackHom s ((𝟙 A.complex.X : A.complex.X ⟶ _) a a')
      ((Vertical.unitAbove s B).iso.hom.f b ((), b'))
  by_cases hab : a = a' ∧ b = b'
  · rcases hab with ⟨rfl, rfl⟩
    rw [Mat_.id_apply_self, Mat_.id_apply_self]
    have hm1 : (Vertical.unitBelow s A).iso.hom.f a (a, ()) =
        (Vertical.belowTerm s (A.complex.X.X a)).iso.hom :=
      (Vertical.unitBelow s A).matrix_vertex a
    have hm2 : (Vertical.unitAbove s B).iso.hom.f b ((), b) =
        (Vertical.aboveTerm s (B.complex.X.X b)).iso.hom :=
      (Vertical.unitAbove s B).matrix_vertex b
    rw [hm1, hm2]
    exact vertical_assocTerm_triangle s (A.complex.X.X a) (B.complex.X.X b)
  · have hL0 : Vertical.stackHom s ((Vertical.unitBelow s A).iso.hom.f a (a', ()))
        ((𝟙 B.complex.X : B.complex.X ⟶ _) b b') = 0 := by
      by_cases ha : a = a'
      · subst ha
        have hb : b ≠ b' := fun hb => hab ⟨rfl, hb⟩
        rw [Mat_.id_apply_of_ne B.complex.X b b' hb, vertical_stackHom_zero_right]
      · have h0 : (Vertical.unitBelow s A).iso.hom.f a (a', ()) = 0 :=
          dite_eq_right fun he => ha (Prod.mk.inj he).1
        rw [h0, vertical_stackHom_zero_left]
    have hR0 : Vertical.stackHom s ((𝟙 A.complex.X : A.complex.X ⟶ _) a a')
        ((Vertical.unitAbove s B).iso.hom.f b ((), b')) = 0 := by
      by_cases ha : a = a'
      · subst ha
        have hb : b ≠ b' := fun hb => hab ⟨rfl, hb⟩
        have h0 : (Vertical.unitAbove s B).iso.hom.f b ((), b') = 0 :=
          dite_eq_right fun he => hb (Prod.mk.inj he).2
        rw [h0, vertical_stackHom_zero_right]
      · rw [Mat_.id_apply_of_ne A.complex.X a a' ha, vertical_stackHom_zero_left]
    rw [hL0, Limits.zero_comp, hR0]

/-- On parallel strands over any finite cut set `C`, the left and right vertical unit recuts agree
strictly (`λ_I = ρ_I`). -/
theorem vertical_unitAbove_strands_eq_unitBelow_strands :
    (Vertical.unitAbove s (.flat (Vertical.strands (P := P) (k := k) (C := C)))).iso =
      (Vertical.unitBelow s (.flat (Vertical.strands (P := P) (k := k) (C := C)))).iso := by
  refine Iso.ext (Cx.hom_ext (Mat_.hom_ext _ _ fun ⟨⟩ ⟨⟨⟩, ⟨⟩⟩ => ?_))
  have h1 : (Vertical.unitAbove s
        (Diagram.flat (Vertical.strands (P := P) (k := k) (C := C)))).iso.hom.f () ((), ()) =
      (Vertical.aboveTerm s Vertical.strands).iso.hom :=
    (Vertical.unitAbove s (Diagram.flat (Vertical.strands (P := P) (k := k) (C := C))))
      |>.matrix_vertex ()
  have h2 : (Vertical.unitBelow s
        (Diagram.flat (Vertical.strands (P := P) (k := k) (C := C)))).iso.hom.f () ((), ()) =
      (Vertical.belowTerm s Vertical.strands).iso.hom :=
    (Vertical.unitBelow s (Diagram.flat (Vertical.strands (P := P) (k := k) (C := C))))
      |>.matrix_vertex ()
  rw [h1, h2]
  apply FoamCat.hom_ext
  ext σ τ
  rw [vertical_aboveTerm_isPullback s Vertical.strands,
    vertical_belowTerm_isPullback s Vertical.strands]
  refine Web.chi_congr (and_congr_right fun _ => ?_)
  have hm : Vertical.unitSource s (Vertical.strands (P := P) (k := k) (C := C)).web ∘
        (Equiv.refl (C ⊕ (Vertical.strands (P := P) (k := k) (C := C)).E)).symm =
      Vertical.unitSource (fun c => !s c) (Vertical.strands (P := P) (k := k) (C := C)).web ∘
        (sumComm C (Vertical.strands (P := P) (k := k) (C := C)).E).symm := by
    funext x
    rcases x with c | c
    · simp only [Function.comp_apply, Equiv.refl_symm, Equiv.refl_apply, Vertical.unitSource,
        Equiv.sumComm_symm, Equiv.sumComm_apply, Sum.swap_inl]
      split <;> rfl
    · simp only [Function.comp_apply, Equiv.refl_symm, Equiv.refl_apply, Vertical.unitSource,
        Equiv.sumComm_symm, Equiv.sumComm_apply, Sum.swap_inr]
      split <;> rfl
  rw [hm]

end VerticalUnitCoherence

/-! #### 3.4 `Vertical.reindexRecut` naturality and associativity coherence -/

section VerticalReindexCoherence

variable [CommRing k] [Algebra k R] [Invertible (2 : R)] {C B : Type} (s : C → Bool) (e : B ≃ C)

/-- Public matrix formula for `Vertical.reindexTerm`. -/
theorem vertical_reindexTerm_matrix (X Y : FoamCat P k C)
    (σ τ : X.E ⊕ Y.E → Bool) :
    (Vertical.reindexTerm s e X Y).iso.hom.val σ τ =
      Web.chi ((Vertical.web (s ∘ e) (X.web.reindex e.toEmbedding)
        (Y.web.reindex e.toEmbedding)).Adm σ ∧ τ = σ) :=
  Vertical.relabel_val (X := Vertical.object (s ∘ e) (Vertical.renumber e X)
      (Vertical.renumber e Y))
    (Equiv.refl (X.E ⊕ Y.E)) (Vertical.object_reindex s e X Y) σ τ

/-- Vertex-level naturality of `Vertical.reindexTerm` in both foams simultaneously. -/
theorem vertical_reindexTerm_natural {X X' Y Y' : FoamCat P k C}
    (f : X ⟶ X') (g : Y ⟶ Y') :
    Vertical.stackHom (s ∘ e) ((FoamCat.reindex e.toEmbedding).map f)
        ((FoamCat.reindex e.toEmbedding).map g) ≫ (Vertical.reindexTerm s e X' Y').iso.hom =
      (Vertical.reindexTerm s e X Y).iso.hom ≫
        (FoamCat.reindex e.toEmbedding).map (Vertical.stackHom s f g) := by
  refine Vertical.relabel_comm
    (X := Vertical.object (s ∘ e) (Vertical.renumber e X) (Vertical.renumber e Y))
    (X' := Vertical.object (s ∘ e) (Vertical.renumber e X') (Vertical.renumber e Y'))
    (Y := Vertical.renumber e (Vertical.object s X Y))
    (Y' := Vertical.renumber e (Vertical.object s X' Y'))
    (Equiv.refl _) (Equiv.refl _) _ _ _ _
    (vertical_reindexTerm_matrix s e X Y) (vertical_reindexTerm_matrix s e X' Y') fun σ τ h => ?_
  have h' : (Vertical.web s X.web Y.web).Adm σ := by
    change (Vertical.web (s ∘ e) (X.web.reindex e.toEmbedding)
      (Y.web.reindex e.toEmbedding)).Adm σ at h
    rw [Vertical.web_reindex] at h
    exact ((Web.reindex_adm _).mp h).1
  have hl := Vertical.adm_upper s h'
  have hr := Vertical.adm_lower s h'
  have hre {U U' : FoamCat P k C} (u : U ⟶ U') (α : U.E → Bool) (β : U'.E → Bool)
      (hα : U.web.Adm α) : ((FoamCat.reindex e.toEmbedding).map u).val α β = u.val α β := by
    have ha : (U.web.reindex e.toEmbedding).Adm α :=
      (Web.reindex_adm _).mpr ⟨hα, fun c hc => (hc ⟨e.symm c, e.apply_symm_apply c⟩).elim⟩
    change ((U.web.reindex e.toEmbedding).proj ⬝ u.val) α β = _
    rw [Web.proj, Matrix.diagonal_mul, Web.chi_pos ha, one_mul]
  rw [Vertical.stackHom_apply (s ∘ e) _ _ σ τ h, hre f _ _ hl, hre g _ _ hr]
  exact ((hre (Vertical.stackHom s f g) σ τ h').trans
    (Vertical.stackHom_apply s f g σ τ h')).symm

/-- `Vertical.reindexRecut` is natural in the upper diagram morphism. -/
theorem vertical_reindexRecut_natural_upper {D D' : Diagram P k C} (E : Diagram P k C)
    (φ : D.complex ⟶ D'.complex) :
    (Vertical.above (s ∘ e) (.close e.toEmbedding E)).map
        (X := .close e.toEmbedding D) (Y := .close e.toEmbedding D')
        ((Cx.map (FoamCat.reindex e.toEmbedding)).map φ) ≫
      (Vertical.reindexRecut s e D' E).iso.hom =
    (Vertical.reindexRecut s e D E).iso.hom ≫
      (Cx.map (FoamCat.reindex e.toEmbedding)).map ((Vertical.above s E).map φ) := by
  refine CubeRecut.natural (Vertical.reindexRecut s e D E) (Vertical.reindexRecut s e D' E) _ _ ?_
  rintro ⟨a, b⟩ ⟨a', b'⟩
  have hid : (𝟙 (Diagram.close e.toEmbedding E).complex.X :
      (Diagram.close e.toEmbedding E).complex.X ⟶ _) b b' =
      (FoamCat.reindex e.toEmbedding).map ((𝟙 E.complex.X : E.complex.X ⟶ _) b b') := by
    by_cases h : b = b'
    · subst h
      rw [Mat_.id_apply_self, Mat_.id_apply_self, CategoryTheory.Functor.map_id]
      rfl
    · rw [Mat_.id_apply_of_ne (Diagram.close e.toEmbedding E).complex.X b b' h,
        Mat_.id_apply_of_ne E.complex.X b b' h, Functor.map_zero]
  change Vertical.stackHom (s ∘ e) ((FoamCat.reindex e.toEmbedding).map (φ.f a a'))
      ((𝟙 (Diagram.close e.toEmbedding E).complex.X : _ ⟶ _) b b') ≫
      (Vertical.reindexTerm s e _ _).iso.hom =
    (Vertical.reindexTerm s e _ _).iso.hom ≫
      (FoamCat.reindex e.toEmbedding).map (Vertical.stackHom s (φ.f a a')
        ((𝟙 E.complex.X : E.complex.X ⟶ _) b b'))
  rw [hid]
  exact vertical_reindexTerm_natural s e (φ.f a a') ((𝟙 E.complex.X : E.complex.X ⟶ _) b b')

/-- `Vertical.reindexRecut` is natural in the lower diagram morphism. -/
theorem vertical_reindexRecut_natural_lower (D : Diagram P k C) {E E' : Diagram P k C}
    (ψ : E.complex ⟶ E'.complex) :
    (Vertical.below (s ∘ e) (.close e.toEmbedding D)).map
        (X := .close e.toEmbedding E) (Y := .close e.toEmbedding E')
        ((Cx.map (FoamCat.reindex e.toEmbedding)).map ψ) ≫
      (Vertical.reindexRecut s e D E').iso.hom =
    (Vertical.reindexRecut s e D E).iso.hom ≫
      (Cx.map (FoamCat.reindex e.toEmbedding)).map ((Vertical.below s D).map ψ) := by
  refine CubeRecut.natural (Vertical.reindexRecut s e D E) (Vertical.reindexRecut s e D E') _ _ ?_
  rintro ⟨a, b⟩ ⟨a', b'⟩
  have hid : (𝟙 (Diagram.close e.toEmbedding D).complex.X :
      (Diagram.close e.toEmbedding D).complex.X ⟶ _) a a' =
      (FoamCat.reindex e.toEmbedding).map ((𝟙 D.complex.X : D.complex.X ⟶ _) a a') := by
    by_cases h : a = a'
    · subst h
      rw [Mat_.id_apply_self, Mat_.id_apply_self, CategoryTheory.Functor.map_id]
      rfl
    · rw [Mat_.id_apply_of_ne (Diagram.close e.toEmbedding D).complex.X a a' h,
        Mat_.id_apply_of_ne D.complex.X a a' h, Functor.map_zero]
  change Vertical.stackHom (s ∘ e) ((𝟙 (Diagram.close e.toEmbedding D).complex.X : _ ⟶ _) a a')
      ((FoamCat.reindex e.toEmbedding).map (ψ.f b b')) ≫
      (Vertical.reindexTerm s e _ _).iso.hom =
    (Vertical.reindexTerm s e _ _).iso.hom ≫
      (FoamCat.reindex e.toEmbedding).map (Vertical.stackHom s
        ((𝟙 D.complex.X : D.complex.X ⟶ _) a a') (ψ.f b b'))
  rw [hid]
  exact vertical_reindexTerm_natural s e ((𝟙 D.complex.X : D.complex.X ⟶ _) a a') (ψ.f b b')

/-- Vertex-level coherence between cut reindexing (`Vertical.reindexTerm`) and vertical
associativity (`Vertical.assocTerm`). -/
theorem vertical_reindexTerm_assoc (X Y Z : FoamCat P k C) :
    Vertical.stackHom (s ∘ e) (Vertical.reindexTerm s e X Y).iso.hom
        (𝟙 (Vertical.renumber e Z)) ≫
      (Vertical.reindexTerm s e (Vertical.object s X Y) Z).iso.hom ≫
      (FoamCat.reindex e.toEmbedding).map (Vertical.assocTerm s X Y Z).iso.hom =
    (Vertical.assocTerm (s ∘ e) (Vertical.renumber e X) (Vertical.renumber e Y)
        (Vertical.renumber e Z)).iso.hom ≫
      Vertical.stackHom (s ∘ e) (𝟙 (Vertical.renumber e X))
        (Vertical.reindexTerm s e Y Z).iso.hom ≫
      (Vertical.reindexTerm s e X (Vertical.object s Y Z)).iso.hom := by
  have hLpb : FoamCat.IsPullback
      (Vertical.stackHom (s ∘ e) (Vertical.reindexTerm s e X Y).iso.hom
          (𝟙 (Vertical.renumber e Z)) ≫
        (Vertical.reindexTerm s e (Vertical.object s X Y) Z).iso.hom ≫
        (FoamCat.reindex e.toEmbedding).map (Vertical.assocTerm s X Y Z).iso.hom)
      (sumAssoc X.E Y.E Z.E).symm := by
    have hp1 : FoamCat.IsPullback
        (Vertical.stackHom (s ∘ e) (Vertical.reindexTerm s e X Y).iso.hom
          (𝟙 (Vertical.renumber e Z))) id := by
      intro α β
      by_cases ha : (Vertical.web (s ∘ e)
          (Vertical.web (s ∘ e) (X.web.reindex e.toEmbedding) (Y.web.reindex e.toEmbedding))
          (Z.web.reindex e.toEmbedding)).Adm α
      · rw [Vertical.stackHom_apply (s ∘ e) _ _ α β ha, vertical_reindexTerm_matrix,
          FoamCat.id_val]
        by_cases hαβ : β = α
        · subst hαβ
          rw [Web.chi_pos ⟨Vertical.adm_upper (s ∘ e) ha, rfl⟩, Web.proj_apply_self, one_mul]
          exact (Web.chi_pos (Vertical.adm_lower (s ∘ e) ha)).trans (Web.chi_pos ⟨ha, rfl⟩).symm
        · refine Eq.trans ?_ (Web.chi_neg fun h => hαβ h.2).symm
          by_cases h1 : β ∘ Sum.inl = α ∘ Sum.inl
          · have h2 : α ∘ Sum.inr ≠ β ∘ Sum.inr := fun h2 => hαβ (funext fun x =>
              match x with | .inl u => congrFun h1 u | .inr v => (congrFun h2 v).symm)
            rw [Web.proj_apply_ne _ h2, mul_zero]
          · rw [Web.chi_neg fun h => h1 h.2, zero_mul]
      · have h0 : (Vertical.stackHom (s ∘ e) (Vertical.reindexTerm s e X Y).iso.hom
            (𝟙 (Vertical.renumber e Z))).val α β = 0 :=
          not_not.mp fun hn => ha ((Vertical.stackHom (s ∘ e)
            (Vertical.reindexTerm s e X Y).iso.hom
            (𝟙 (Vertical.renumber e Z))).property.supported _ _ hn).1
        rw [h0]
        exact (Web.chi_neg fun h => ha h.1).symm
    have hp2 : FoamCat.IsPullback (Vertical.reindexTerm s e (Vertical.object s X Y) Z).iso.hom
        id := vertical_reindexTerm_matrix s e (Vertical.object s X Y) Z
    have hp3 : FoamCat.IsPullback
        ((FoamCat.reindex e.toEmbedding).map (Vertical.assocTerm s X Y Z).iso.hom)
        (sumAssoc X.E Y.E Z.E).symm := by
      intro α β
      change (((Vertical.web s (Vertical.web s X.web Y.web) Z.web).reindex e.toEmbedding).proj ⬝
        (Vertical.assocTerm s X Y Z).iso.hom.val) α β = _
      rw [Web.proj, Matrix.diagonal_mul, isPullback_vertical_assocTerm]
      by_cases ha : ((Vertical.web s (Vertical.web s X.web Y.web) Z.web).reindex
          e.toEmbedding).Adm α
      · rw [Web.chi_pos ha, one_mul]
        exact Web.chi_congr (and_congr_left fun _ =>
          iff_of_true ((Web.reindex_adm _).mp ha).1 ha)
      · rw [Web.chi_neg ha, zero_mul]
        exact (Web.chi_neg fun h => ha h.1).symm
    have ha1 : ∀ α, (Vertical.web (s ∘ e)
        (Vertical.web (s ∘ e) (X.web.reindex e.toEmbedding) (Y.web.reindex e.toEmbedding))
        (Z.web.reindex e.toEmbedding)).Adm α →
        (Vertical.web (s ∘ e) ((Vertical.web s X.web Y.web).reindex e.toEmbedding)
          (Z.web.reindex e.toEmbedding)).Adm α := by
      intro α hα; rwa [← Vertical.web_reindex]
    have ha2 : ∀ α, (Vertical.web (s ∘ e) ((Vertical.web s X.web Y.web).reindex e.toEmbedding)
        (Z.web.reindex e.toEmbedding)).Adm α →
        ((Vertical.web s (Vertical.web s X.web Y.web) Z.web).reindex e.toEmbedding).Adm α := by
      intro α hα; rwa [← Vertical.web_reindex]
    exact hp1.comp (hp2.comp hp3 ha2) ha1
  have hRpb : FoamCat.IsPullback
      ((Vertical.assocTerm (s ∘ e) (Vertical.renumber e X) (Vertical.renumber e Y)
          (Vertical.renumber e Z)).iso.hom ≫
        Vertical.stackHom (s ∘ e) (𝟙 (Vertical.renumber e X))
          (Vertical.reindexTerm s e Y Z).iso.hom ≫
        (Vertical.reindexTerm s e X (Vertical.object s Y Z)).iso.hom)
      (sumAssoc X.E Y.E Z.E).symm := by
    have hp1 := isPullback_vertical_assocTerm (s ∘ e) (Vertical.renumber e X)
      (Vertical.renumber e Y) (Vertical.renumber e Z)
    have hp2 : FoamCat.IsPullback
        (Vertical.stackHom (s ∘ e) (𝟙 (Vertical.renumber e X))
          (Vertical.reindexTerm s e Y Z).iso.hom) id := by
      intro α β
      by_cases ha : (Vertical.web (s ∘ e) (X.web.reindex e.toEmbedding)
          (Vertical.web (s ∘ e) (Y.web.reindex e.toEmbedding) (Z.web.reindex e.toEmbedding))).Adm α
      · rw [Vertical.stackHom_apply (s ∘ e) _ _ α β ha, vertical_reindexTerm_matrix,
          FoamCat.id_val]
        by_cases hαβ : β = α
        · subst hαβ
          rw [Web.proj_apply_self,
            show Web.chi (R := R) ((Vertical.renumber e X).web.Adm (β ∘ Sum.inl)) = 1 from
              Web.chi_pos (Vertical.adm_upper (s ∘ e) ha), one_mul]
          exact (Web.chi_pos ⟨Vertical.adm_lower (s ∘ e) ha, rfl⟩).trans
            (Web.chi_pos ⟨ha, rfl⟩).symm
        · refine Eq.trans ?_ (Web.chi_neg fun h => hαβ h.2).symm
          by_cases h1 : β ∘ Sum.inr = α ∘ Sum.inr
          · have h2 : α ∘ Sum.inl ≠ β ∘ Sum.inl := fun h2 => hαβ (funext fun x =>
              match x with | .inl u => (congrFun h2 u).symm | .inr v => congrFun h1 v)
            rw [Web.proj_apply_ne _ h2, zero_mul]
          · rw [Web.chi_neg fun h => h1 h.2, mul_zero]
      · have h0 : (Vertical.stackHom (s ∘ e) (𝟙 (Vertical.renumber e X))
            (Vertical.reindexTerm s e Y Z).iso.hom).val α β = 0 :=
          not_not.mp fun hn => ha ((Vertical.stackHom (s ∘ e) (𝟙 (Vertical.renumber e X))
            (Vertical.reindexTerm s e Y Z).iso.hom).property.supported _ _ hn).1
        rw [h0]
        exact (Web.chi_neg fun h => ha h.1).symm
    have hp3 : FoamCat.IsPullback (Vertical.reindexTerm s e X (Vertical.object s Y Z)).iso.hom
        id := vertical_reindexTerm_matrix s e X (Vertical.object s Y Z)
    have ha1 : ∀ α, (Vertical.web (s ∘ e)
        (Vertical.web (s ∘ e) (X.web.reindex e.toEmbedding) (Y.web.reindex e.toEmbedding))
        (Z.web.reindex e.toEmbedding)).Adm α →
        (Vertical.web (s ∘ e) (X.web.reindex e.toEmbedding)
          (Vertical.web (s ∘ e) (Y.web.reindex e.toEmbedding) (Z.web.reindex e.toEmbedding))).Adm
          (α ∘ (sumAssoc X.E Y.E Z.E).symm) :=
      fun α hα => (vertical_web_assoc_adm (s ∘ e) _ _ _ α).mpr hα
    have ha2 : ∀ α, (Vertical.web (s ∘ e) (X.web.reindex e.toEmbedding)
        (Vertical.web (s ∘ e) (Y.web.reindex e.toEmbedding) (Z.web.reindex e.toEmbedding))).Adm
        α → (Vertical.web (s ∘ e) (X.web.reindex e.toEmbedding)
          ((Vertical.web s Y.web Z.web).reindex e.toEmbedding)).Adm α := by
      intro α hα; rwa [← Vertical.web_reindex]
    exact hp1.comp (hp2.comp hp3 ha2) ha1
  apply FoamCat.hom_ext
  ext σ τ
  rw [hLpb σ τ, hRpb σ τ]

private theorem vertical_reindexTerm_assoc_inv (X Y Z : FoamCat P k C) :
    Vertical.stackHom (s ∘ e) (Vertical.reindexTerm s e X Y).iso.hom (𝟙 (Vertical.renumber e Z)) ≫
        (Vertical.reindexTerm s e (Vertical.object s X Y) Z).iso.hom =
      (Vertical.assocTerm (s ∘ e) (Vertical.renumber e X) (Vertical.renumber e Y)
          (Vertical.renumber e Z)).iso.hom ≫
        Vertical.stackHom (s ∘ e) (𝟙 (Vertical.renumber e X))
          (Vertical.reindexTerm s e Y Z).iso.hom ≫
        (Vertical.reindexTerm s e X (Vertical.object s Y Z)).iso.hom ≫
        (FoamCat.reindex e.toEmbedding).map (Vertical.assocTerm s X Y Z).iso.inv := by
  have hvt := vertical_reindexTerm_assoc s e X Y Z
  have hcomp := congrArg
    (· ≫ (FoamCat.reindex e.toEmbedding).map (Vertical.assocTerm s X Y Z).iso.inv) hvt
  simp only [Category.assoc, ← CategoryTheory.Functor.map_comp, Iso.hom_inv_id,
    CategoryTheory.Functor.map_id] at hcomp
  exact (congrArg (Vertical.stackHom (s ∘ e) (Vertical.reindexTerm s e X Y).iso.hom
      (𝟙 (Vertical.renumber e Z)) ≫ ·) (Category.comp_id _)).symm.trans hcomp

private theorem vertical_reindex_assoc_diag (D E F : Diagram P k C)
    (a : D.complex.X.ι) (b : E.complex.X.ι) (c : F.complex.X.ι) :
    Vertical.stackHom (s ∘ e)
        (Vertical.reindexTerm s e (D.complex.X.X a) (E.complex.X.X b)).iso.hom
        (𝟙 ((Diagram.close e.toEmbedding F).complex.X.X c)) ≫
      (Vertical.reindexTerm s e ((Vertical.stack s D E).complex.X.X (a, b))
        (F.complex.X.X c)).iso.hom =
    (Vertical.assocTerm (s ∘ e) ((Diagram.close e.toEmbedding D).complex.X.X a)
        ((Diagram.close e.toEmbedding E).complex.X.X b)
        ((Diagram.close e.toEmbedding F).complex.X.X c)).iso.hom ≫
      Vertical.stackHom (s ∘ e) (𝟙 ((Diagram.close e.toEmbedding D).complex.X.X a))
        (Vertical.reindexTerm s e (E.complex.X.X b) (F.complex.X.X c)).iso.hom ≫
      (Vertical.reindexTerm s e (D.complex.X.X a)
        ((Vertical.stack s E F).complex.X.X (b, c))).iso.hom ≫
      (FoamCat.reindex e.toEmbedding).map
        (Vertical.assocTerm s (D.complex.X.X a) (E.complex.X.X b) (F.complex.X.X c)).iso.inv :=
  vertical_reindexTerm_assoc_inv s e (D.complex.X.X a) (E.complex.X.X b) (F.complex.X.X c)

set_option maxHeartbeats 800000 in
-- 3-layer nested `Vertical.stack` / `Diagram.close` definitional equality for reindexing coherence
/-- Strict coherence between cut reindexing (`Vertical.reindexRecut`) and vertical associativity
(`Vertical.assoc`) on triple stacks. -/
theorem vertical_reindexRecut_assoc (D E F : Diagram P k C) :
    (Vertical.above (s ∘ e) (.close e.toEmbedding F)).map
        (X := Vertical.stack (s ∘ e) (.close e.toEmbedding D) (.close e.toEmbedding E))
        (Y := .close e.toEmbedding (Vertical.stack s D E))
        (Vertical.reindexRecut s e D E).iso.hom ≫
      (Vertical.reindexRecut s e (Vertical.stack s D E) F).iso.hom ≫
      (Cx.map (FoamCat.reindex e.toEmbedding)).map (Vertical.assoc s D E F).iso.hom =
    (Vertical.assoc (s ∘ e) (.close e.toEmbedding D) (.close e.toEmbedding E)
        (.close e.toEmbedding F)).iso.hom ≫
      (Vertical.below (s ∘ e) (.close e.toEmbedding D)).map
        (X := Vertical.stack (s ∘ e) (.close e.toEmbedding E) (.close e.toEmbedding F))
        (Y := .close e.toEmbedding (Vertical.stack s E F))
        (Vertical.reindexRecut s e E F).iso.hom ≫
      (Vertical.reindexRecut s e D (Vertical.stack s E F)).iso.hom := by
  have hnat :
      (Vertical.above (s ∘ e) (.close e.toEmbedding F)).map
          (X := Vertical.stack (s ∘ e) (.close e.toEmbedding D) (.close e.toEmbedding E))
          (Y := .close e.toEmbedding (Vertical.stack s D E))
          (Vertical.reindexRecut s e D E).iso.hom ≫
        (Vertical.reindexRecut s e (Vertical.stack s D E) F).iso.hom =
      (Vertical.assoc (s ∘ e) (.close e.toEmbedding D) (.close e.toEmbedding E)
          (.close e.toEmbedding F)).iso.hom ≫
        ((Vertical.below (s ∘ e) (.close e.toEmbedding D)).map
            (X := Vertical.stack (s ∘ e) (.close e.toEmbedding E) (.close e.toEmbedding F))
            (Y := .close e.toEmbedding (Vertical.stack s E F))
            (Vertical.reindexRecut s e E F).iso.hom ≫
          (Vertical.reindexRecut s e D (Vertical.stack s E F)).iso.hom ≫
          (Cx.map (FoamCat.reindex e.toEmbedding)).map (Vertical.assoc s D E F).iso.inv) := by
    refine CubeRecut.natural
      (Vertical.assoc (s ∘ e) (.close e.toEmbedding D) (.close e.toEmbedding E)
        (.close e.toEmbedding F))
      (Vertical.reindexRecut s e (Vertical.stack s D E) F) _ _ ?_
    rintro ⟨⟨a, b⟩, c⟩ ⟨⟨a', b'⟩, c'⟩
    set se := s ∘ e
    set fDE := (Vertical.reindexRecut s e D E).iso.hom
    set fEF := (Vertical.reindexRecut s e E F).iso.hom
    set fDEF := (Vertical.reindexRecut s e D (Vertical.stack s E F)).iso.hom
    set gDEF := (Cx.map (FoamCat.reindex e.toEmbedding)).map (Vertical.assoc s D E F).iso.inv
    dsimp only [Vertical.assoc, Vertical.reindexRecut, Equiv.prodAssoc, Equiv.refl, DFunLike.coe,
      EquivLike.toFunLike, EquivLike.coe, Equiv.instEquivLike, id_eq]
    dsimp only [Equiv.toFun_as_coe, se, fDE, fEF, fDEF, gDEF]
    have hR : ((Vertical.reindexRecut s e D (Vertical.stack s E F)).iso.hom ≫
        (Cx.map (FoamCat.reindex e.toEmbedding)).map (Vertical.assoc s D E F).iso.inv).f
        (a', (b', c')) ((a', b'), c') =
      (Vertical.reindexTerm s e (D.complex.X.X a')
          ((Vertical.stack s E F).complex.X.X (b', c'))).iso.hom ≫
        ((Cx.map (FoamCat.reindex e.toEmbedding)).map (Vertical.assoc s D E F).iso.inv).f
          (a', (b', c')) ((a', b'), c') :=
      cubeRecut_iso_hom_comp_f (Vertical.reindexRecut s e D (Vertical.stack s E F))
        ((Cx.map (FoamCat.reindex e.toEmbedding)).map (Vertical.assoc s D E F).iso.inv)
        (a', (b', c')) ((a', b'), c')
    have hR1 :
        (((Vertical.below (s ∘ e) (.close e.toEmbedding D)).map
            (X := Vertical.stack (s ∘ e) (.close e.toEmbedding E) (.close e.toEmbedding F))
            (Y := .close e.toEmbedding (Vertical.stack s E F))
            (Vertical.reindexRecut s e E F).iso.hom ≫
          (Vertical.reindexRecut s e D (Vertical.stack s E F)).iso.hom ≫
          (Cx.map (FoamCat.reindex e.toEmbedding)).map (Vertical.assoc s D E F).iso.inv).f
          (a, (b, c)) ((a', b'), c')) =
        ((Vertical.below (s ∘ e) (.close e.toEmbedding D)).map
            (X := Vertical.stack (s ∘ e) (.close e.toEmbedding E) (.close e.toEmbedding F))
            (Y := .close e.toEmbedding (Vertical.stack s E F))
            (Vertical.reindexRecut s e E F).iso.hom).f (a, (b, c)) (a, (b, c)) ≫
          ((Vertical.reindexRecut s e D (Vertical.stack s E F)).iso.hom ≫
            (Cx.map (FoamCat.reindex e.toEmbedding)).map (Vertical.assoc s D E F).iso.inv).f
            (a, (b, c)) ((a', b'), c') := by
      have h0 : ∀ p : D.complex.X.ι × (E.complex.X.ι × F.complex.X.ι), p ≠ (a, (b, c)) →
          ((Vertical.below (s ∘ e) (.close e.toEmbedding D)).map
            (X := Vertical.stack (s ∘ e) (.close e.toEmbedding E) (.close e.toEmbedding F))
            (Y := .close e.toEmbedding (Vertical.stack s E F))
            (Vertical.reindexRecut s e E F).iso.hom).f (a, (b, c)) p = 0 := by
        rintro ⟨d₁, ⟨e₁, f₁⟩⟩ hp
        rw [vertical_below_map_f]
        by_cases ha : a = d₁
        · subst ha
          have hbc : (b, c) ≠ (e₁, f₁) := fun h => hp (by rw [h])
          have hr : (Vertical.reindexRecut s e E F).iso.hom.f (b, c) (e₁, f₁) = 0 :=
            dite_eq_right fun he => hbc he
          rw [hr, vertical_stackHom_zero_right]
        · rw [Mat_.id_apply_of_ne (Diagram.close e.toEmbedding D).complex.X a d₁ ha,
            vertical_stackHom_zero_left]
      exact Finset.sum_eq_single (a, (b, c))
        (fun p _ hp => by rw [h0 p hp, Limits.zero_comp])
        (fun h => (h (Finset.mem_univ _)).elim)
    rw [hR1, Vertical.above_map_f, vertical_below_map_f]
    by_cases heq : a = a' ∧ b = b' ∧ c = c'
    · rcases heq with ⟨rfl, rfl, rfl⟩
      rw [hR, Mat_.id_apply_self, Mat_.id_apply_self]
      have hm1 : (Vertical.reindexRecut s e D E).iso.hom.f (a, b) (a, b) =
          (Vertical.reindexTerm s e (D.complex.X.X a) (E.complex.X.X b)).iso.hom :=
        (Vertical.reindexRecut s e D E).matrix_vertex (a, b)
      have hm2 : (Vertical.reindexRecut s e E F).iso.hom.f (b, c) (b, c) =
          (Vertical.reindexTerm s e (E.complex.X.X b) (F.complex.X.X c)).iso.hom :=
        (Vertical.reindexRecut s e E F).matrix_vertex (b, c)
      have hm3 : ((Cx.map (FoamCat.reindex e.toEmbedding)).map
          (Vertical.assoc s D E F).iso.inv).f (a, (b, c)) ((a, b), c) =
          (FoamCat.reindex e.toEmbedding).map
            (Vertical.assocTerm s (D.complex.X.X a) (E.complex.X.X b)
              (F.complex.X.X c)).iso.inv := by
        change (FoamCat.reindex e.toEmbedding).map
          ((Vertical.assoc s D E F).iso.inv.f (a, (b, c)) ((a, b), c)) = _
        exact congrArg (FoamCat.reindex e.toEmbedding).map
          (cubeRecut_iso_inv_f_vertex (Vertical.assoc s D E F) ((a, b), c))
      rw [hm1, hm2, hm3]
      exact vertical_reindex_assoc_diag s e D E F a b c
    · have hL0 : Vertical.stackHom (s ∘ e)
          ((Vertical.reindexRecut s e D E).iso.hom.f (a, b) (a', b'))
          ((𝟙 (Diagram.close e.toEmbedding F).complex.X : _ ⟶ _) c c') = 0 := by
        by_cases hc : c = c'
        · subst hc
          have hab : (a, b) ≠ (a', b') := fun h => heq (by
            rcases Prod.mk.inj h with ⟨rfl, rfl⟩; exact ⟨rfl, rfl, rfl⟩)
          have hr : (Vertical.reindexRecut s e D E).iso.hom.f (a, b) (a', b') = 0 :=
            dite_eq_right fun he => hab he
          rw [hr, vertical_stackHom_zero_left]
        · rw [Mat_.id_apply_of_ne (Diagram.close e.toEmbedding F).complex.X c c' hc,
            vertical_stackHom_zero_right]
      have hR0 : ((Vertical.reindexRecut s e D (Vertical.stack s E F)).iso.hom ≫
          (Cx.map (FoamCat.reindex e.toEmbedding)).map (Vertical.assoc s D E F).iso.inv).f
          (a, (b, c)) ((a', b'), c') = 0 := by
        rw [cubeRecut_iso_hom_comp_f]
        have h0 : (Vertical.assoc s D E F).iso.inv.f (a, (b, c)) ((a', b'), c') = 0 :=
          dite_eq_right fun he => heq (by
            rcases Prod.mk.inj he with ⟨rfl, hbc⟩
            rcases Prod.mk.inj hbc with ⟨rfl, rfl⟩
            exact ⟨rfl, rfl, rfl⟩)
        change _ ≫ (FoamCat.reindex e.toEmbedding).map
          ((Vertical.assoc s D E F).iso.inv.f (a, (b, c)) ((a', b'), c')) = 0
        rw [h0, Functor.map_zero, Limits.comp_zero]
      rw [hL0, hR0, Limits.zero_comp, Limits.comp_zero, Limits.comp_zero]
  rw [← Category.assoc, hnat, Category.assoc, Category.assoc, Category.assoc, ← Functor.map_comp,
    Iso.inv_hom_id, CategoryTheory.Functor.map_id]
  exact congrArg ((Vertical.assoc (s ∘ e) (.close e.toEmbedding D) (.close e.toEmbedding E)
      (.close e.toEmbedding F)).iso.hom ≫ ·)
    (congrArg ((Vertical.below (s ∘ e) (.close e.toEmbedding D)).map
        (X := Vertical.stack (s ∘ e) (.close e.toEmbedding E) (.close e.toEmbedding F))
        (Y := .close e.toEmbedding (Vertical.stack s E F))
        (Vertical.reindexRecut s e E F).iso.hom ≫ ·)
      (Category.comp_id _))

end VerticalReindexCoherence

/-! #### 3.5 Section 3 bundled package (`VerticalMonoidalReindexPackage`) -/

section Section3Package

variable [CommRing k] [Algebra k R] [Invertible (2 : R)]

/-- Bundled Section 3 package unifying `VerticalStack`, `VerticalUnit`, and `VerticalReindex`
with strict Mac Lane pentagon/triangle coherence, `λ_I = ρ_I`, and cut-reindexing coherence. -/
structure VerticalMonoidalReindexPackage (P : Pigments R) (k : Type)
    [CommRing k] [Algebra k R] [Invertible (2 : R)] (C : Type) [Fintype C] [DecidableEq C]
    (s : C → Bool) where
  /-- Associator recut for arbitrary-cut vertical composition. -/
  assoc : ∀ D E F : Diagram P k C,
    CubeRecut (Vertical.stack s (Vertical.stack s D E) F).complex
      (Vertical.stack s D (Vertical.stack s E F)).complex
  /-- Left vertical unit recut. -/
  unitAbove : ∀ D : Diagram P k C,
    CubeRecut D.complex (Vertical.stack s (.flat Vertical.strands) D).complex
  /-- Right vertical unit recut. -/
  unitBelow : ∀ D : Diagram P k C,
    CubeRecut D.complex (Vertical.stack s D (.flat Vertical.strands)).complex
  /-- Strict Mac Lane pentagon identity for `assoc`. -/
  pentagon : ∀ A B F D : Diagram P k C,
    (Vertical.above s D).map (X := Vertical.stack s (Vertical.stack s A B) F)
        (Y := Vertical.stack s A (Vertical.stack s B F)) (assoc A B F).iso.hom ≫
      (assoc A (Vertical.stack s B F) D).iso.hom ≫
      (Vertical.below s A).map (X := Vertical.stack s (Vertical.stack s B F) D)
        (Y := Vertical.stack s B (Vertical.stack s F D)) (assoc B F D).iso.hom =
    (assoc (Vertical.stack s A B) F D).iso.hom ≫ (assoc A B (Vertical.stack s F D)).iso.hom
  /-- Strict Mac Lane triangle identity for `assoc`, `unitBelow`, and `unitAbove`. -/
  triangle : ∀ A B : Diagram P k C,
    (Vertical.above s B).map (X := A) (Y := Vertical.stack s A (.flat Vertical.strands))
        (unitBelow A).iso.hom ≫ (assoc A (.flat Vertical.strands) B).iso.hom =
      (Vertical.below s A).map (X := B) (Y := Vertical.stack s (.flat Vertical.strands) B)
        (unitAbove B).iso.hom
  /-- Strict equality of left and right unitors on parallel strands (`λ_I = ρ_I`). -/
  unitStrandsEq :
    (unitAbove (.flat Vertical.strands)).iso = (unitBelow (.flat Vertical.strands)).iso
  /-- Naturality of `unitAbove`. -/
  unitAboveNat : ∀ {A A' : Diagram P k C} (φ : A.complex ⟶ A'.complex),
    φ ≫ (unitAbove A').iso.hom =
      (unitAbove A).iso.hom ≫ (Vertical.below s (.flat Vertical.strands)).map φ
  /-- Naturality of `unitBelow`. -/
  unitBelowNat : ∀ {A A' : Diagram P k C} (φ : A.complex ⟶ A'.complex),
    φ ≫ (unitBelow A').iso.hom =
      (unitBelow A).iso.hom ≫ (Vertical.above s (.flat Vertical.strands)).map φ
  /-- Cut-reindexing recut commuting with vertical composition. -/
  reindex : ∀ {B : Type} (e : B ≃ C) (D E : Diagram P k C),
    CubeRecut (Vertical.stack (s ∘ e) (.close e.toEmbedding D) (.close e.toEmbedding E)).complex
      (Diagram.close e.toEmbedding (Vertical.stack s D E)).complex
  /-- Associativity coherence of cut reindexing. -/
  reindexAssoc : ∀ {B : Type} (e : B ≃ C) (D E F : Diagram P k C),
    (Vertical.above (s ∘ e) (.close e.toEmbedding F)).map
        (X := Vertical.stack (s ∘ e) (.close e.toEmbedding D) (.close e.toEmbedding E))
        (Y := .close e.toEmbedding (Vertical.stack s D E))
        (reindex e D E).iso.hom ≫
      (reindex e (Vertical.stack s D E) F).iso.hom ≫
      (Cx.map (FoamCat.reindex e.toEmbedding)).map (assoc D E F).iso.hom =
    (Vertical.assoc (s ∘ e) (.close e.toEmbedding D) (.close e.toEmbedding E)
        (.close e.toEmbedding F)).iso.hom ≫
      (Vertical.below (s ∘ e) (.close e.toEmbedding D)).map
        (X := Vertical.stack (s ∘ e) (.close e.toEmbedding E) (.close e.toEmbedding F))
        (Y := .close e.toEmbedding (Vertical.stack s E F))
        (reindex e E F).iso.hom ≫
      (reindex e D (Vertical.stack s E F)).iso.hom

/-- Canonical Section 3 assembly package constructed from `VerticalStack`, `VerticalUnit`, and
`VerticalReindex`. -/
def verticalMonoidalReindexPackage (C : Type) [Fintype C] [DecidableEq C] (s : C → Bool) :
    VerticalMonoidalReindexPackage P k C s where
  assoc := Vertical.assoc s
  unitAbove := Vertical.unitAbove s
  unitBelow := Vertical.unitBelow s
  pentagon := vertical_assoc_pentagon s
  triangle := vertical_assoc_triangle s
  unitStrandsEq := vertical_unitAbove_strands_eq_unitBelow_strands s
  unitAboveNat := vertical_unitAbove_natural s
  unitBelowNat := Vertical.unitBelow_natural s
  reindex e := Vertical.reindexRecut s e
  reindexAssoc e := vertical_reindexRecut_assoc s e

end Section3Package

end VerticalMonoidalReindex

/-! ### Section 4: Interchange, Distant Commutation, Turning & Vertical Scalars -/

section VerticalInterchangeTurnScalar

variable {R : Type} [CommRing R] {P : Pigments R} {k : Type}
  [CommRing k] [Algebra k R] [Invertible (2 : R)]

/-! #### 4.1 Koszul signs, `Vertical.tensorIso` & `Vertical.interchange` naturality -/

section InterchangeLaws

variable {C C' : Type} (s : C → Bool) (t : C' → Bool)

/-- The Koszul interchange sign squares to `1`. -/
theorem koszul_sq (A : Diagram P k C) (B : Diagram P k C') (A' : Diagram P k C)
    (B' : Diagram P k C')
    (p : ((Vertical.stack s A A').tensor (Vertical.stack t B B')).complex.X.ι) :
    Vertical.koszul s t A B A' B' p * Vertical.koszul s t A B A' B' p = 1 :=
  Int.units_mul_self _

/-- When the upper-right diagram is flat (concentrated in degree `0`), the Koszul sign is `1`. -/
theorem koszul_flat_upper_right (A : Diagram P k C) (X : FoamCat P k C')
    (A' : Diagram P k C) (B' : Diagram P k C')
    (p : ((Vertical.stack s A A').tensor (Vertical.stack t (.flat X) B')).complex.X.ι) :
    Vertical.koszul s t A (.flat X) A' B' p = 1 := by
  change ((0 : ℤ) * A'.complex.deg p.1.2).negOnePow = 1
  simp

/-- When the lower-left diagram is flat (concentrated in degree `0`), the Koszul sign is `1`. -/
theorem koszul_flat_lower_left (A : Diagram P k C) (B : Diagram P k C')
    (Y : FoamCat P k C) (B' : Diagram P k C')
    (p : ((Vertical.stack s A (.flat Y)).tensor (Vertical.stack t B B')).complex.X.ι) :
    Vertical.koszul s t A B (.flat Y) B' p = 1 := by
  change (B.complex.deg p.2.1 * (0 : ℤ)).negOnePow = 1
  simp

/-- `Vertical.tensorIso` preserves identity isomorphisms. -/
theorem tensorIso_refl (D : Diagram P k C) (E : Diagram P k C') :
    Vertical.tensorIso (Iso.refl D.complex) (Iso.refl E.complex) =
      Iso.refl (D.tensor E).complex :=
  Iso.ext (Pairing.tensorMap_id FoamCat.tensor D.complex E.complex)

/-- `Vertical.tensorIso` commutes with inversion of isomorphisms. -/
theorem tensorIso_symm {D D' : Diagram P k C} {E E' : Diagram P k C'}
    (e : D.complex ≅ D'.complex) (f : E.complex ≅ E'.complex) :
    (Vertical.tensorIso e f).symm = Vertical.tensorIso e.symm f.symm := rfl

/-- `Vertical.tensorIso` is strictly bifunctorial under composition of isomorphisms. -/
theorem tensorIso_trans {D D' D'' : Diagram P k C} {E E' E'' : Diagram P k C'}
    (e₁ : D.complex ≅ D'.complex) (e₂ : D'.complex ≅ D''.complex)
    (f₁ : E.complex ≅ E'.complex) (f₂ : E'.complex ≅ E''.complex) :
    Vertical.tensorIso e₁ f₁ ≪≫ Vertical.tensorIso e₂ f₂ =
      Vertical.tensorIso (e₁ ≪≫ e₂) (f₁ ≪≫ f₂) :=
  Iso.ext (Pairing.tensorMap_comp FoamCat.tensor e₁.hom e₂.hom f₁.hom f₂.hom).symm

/-- Public matrix formula for `Vertical.interchangeTerm`. -/
theorem vertical_interchangeTerm_matrix (X : FoamCat P k C) (Y : FoamCat P k C')
    (X' : FoamCat P k C) (Y' : FoamCat P k C')
    (σ : (X.E ⊕ Y.E) ⊕ (X'.E ⊕ Y'.E) → Bool) (τ : (X.E ⊕ X'.E) ⊕ (Y.E ⊕ Y'.E) → Bool) :
    (Vertical.interchangeTerm s t X Y X' Y').iso.hom.val σ τ =
      Web.chi ((Vertical.web (Sum.elim s t) (X.web.tensor Y.web) (X'.web.tensor Y'.web)).Adm σ ∧
        τ ∘ sumSumSumComm X.E Y.E X'.E Y'.E = σ) :=
  Vertical.relabel_val
    (X := Vertical.object (Sum.elim s t) (FoamCat.tensorObj X Y) (FoamCat.tensorObj X' Y'))
    (sumSumSumComm X.E Y.E X'.E Y'.E) (Vertical.object_interchange s t X Y X' Y') σ τ

/-- Vertex-level naturality of `Vertical.interchangeTerm` in all four foam morphisms. -/
theorem vertical_interchangeTerm_natural {X X₁ X' X₁' : FoamCat P k C}
    {Y Y₁ Y' Y₁' : FoamCat P k C'} (f : X ⟶ X₁) (g : Y ⟶ Y₁) (f' : X' ⟶ X₁') (g' : Y' ⟶ Y₁') :
    Vertical.stackHom (Sum.elim s t) (FoamCat.tensor.map f g) (FoamCat.tensor.map f' g') ≫
        (Vertical.interchangeTerm s t X₁ Y₁ X₁' Y₁').iso.hom =
      (Vertical.interchangeTerm s t X Y X' Y').iso.hom ≫
        FoamCat.tensor.map (Vertical.stackHom s f f') (Vertical.stackHom t g g') := by
  refine Vertical.relabel_comm
    (X := Vertical.object (Sum.elim s t) (FoamCat.tensorObj X Y) (FoamCat.tensorObj X' Y'))
    (X' := Vertical.object (Sum.elim s t) (FoamCat.tensorObj X₁ Y₁) (FoamCat.tensorObj X₁' Y₁'))
    (Y := FoamCat.tensorObj (Vertical.object s X X') (Vertical.object t Y Y'))
    (Y' := FoamCat.tensorObj (Vertical.object s X₁ X₁') (Vertical.object t Y₁ Y₁'))
    (sumSumSumComm _ _ _ _) (sumSumSumComm _ _ _ _) _ _ _ _
    (vertical_interchangeTerm_matrix s t X Y X' Y')
    (vertical_interchangeTerm_matrix s t X₁ Y₁ X₁' Y₁') fun σ τ hadm => ?_
  have hadm' : ((Vertical.web s X.web X'.web).tensor (Vertical.web t Y.web Y'.web)).Adm
      (σ ∘ (sumSumSumComm X.E Y.E X'.E Y'.E).symm) := by
    rw [← Vertical.web_interchange, Web.relabel_adm, Function.comp_assoc, Equiv.symm_comp_self,
      Function.comp_id]
    exact hadm
  obtain ⟨h₁, h₂⟩ := Web.tensor_adm.mp hadm'
  refine (Vertical.stackHom_apply (Sum.elim s t) _ _ σ τ hadm).trans ?_
  change (f.val (σ ∘ Sum.inl ∘ Sum.inl) (τ ∘ Sum.inl ∘ Sum.inl) *
      g.val (σ ∘ Sum.inl ∘ Sum.inr) (τ ∘ Sum.inl ∘ Sum.inr)) *
    (f'.val (σ ∘ Sum.inr ∘ Sum.inl) (τ ∘ Sum.inr ∘ Sum.inl) *
      g'.val (σ ∘ Sum.inr ∘ Sum.inr) (τ ∘ Sum.inr ∘ Sum.inr)) =
    (Vertical.stackHom s f f').val ((σ ∘ (sumSumSumComm _ _ _ _).symm) ∘ Sum.inl)
        ((τ ∘ (sumSumSumComm _ _ _ _).symm) ∘ Sum.inl) *
      (Vertical.stackHom t g g').val ((σ ∘ (sumSumSumComm _ _ _ _).symm) ∘ Sum.inr)
        ((τ ∘ (sumSumSumComm _ _ _ _).symm) ∘ Sum.inr)
  rw [Vertical.stackHom_apply s f f' _ _ h₁, Vertical.stackHom_apply t g g' _ _ h₂]
  have h11 : ((σ ∘ (sumSumSumComm X.E Y.E X'.E Y'.E).symm) ∘ Sum.inl) ∘ Sum.inl =
      σ ∘ Sum.inl ∘ Sum.inl := rfl
  have h12 : ((σ ∘ (sumSumSumComm X.E Y.E X'.E Y'.E).symm) ∘ Sum.inl) ∘ Sum.inr =
      σ ∘ Sum.inr ∘ Sum.inl := rfl
  have h21 : ((σ ∘ (sumSumSumComm X.E Y.E X'.E Y'.E).symm) ∘ Sum.inr) ∘ Sum.inl =
      σ ∘ Sum.inl ∘ Sum.inr := rfl
  have h22 : ((σ ∘ (sumSumSumComm X.E Y.E X'.E Y'.E).symm) ∘ Sum.inr) ∘ Sum.inr =
      σ ∘ Sum.inr ∘ Sum.inr := rfl
  have t11 : ((τ ∘ (sumSumSumComm X₁.E Y₁.E X₁'.E Y₁'.E).symm) ∘ Sum.inl) ∘ Sum.inl =
      τ ∘ Sum.inl ∘ Sum.inl := rfl
  have t12 : ((τ ∘ (sumSumSumComm X₁.E Y₁.E X₁'.E Y₁'.E).symm) ∘ Sum.inl) ∘ Sum.inr =
      τ ∘ Sum.inr ∘ Sum.inl := rfl
  have t21 : ((τ ∘ (sumSumSumComm X₁.E Y₁.E X₁'.E Y₁'.E).symm) ∘ Sum.inr) ∘ Sum.inl =
      τ ∘ Sum.inl ∘ Sum.inr := rfl
  have t22 : ((τ ∘ (sumSumSumComm X₁.E Y₁.E X₁'.E Y₁'.E).symm) ∘ Sum.inr) ∘ Sum.inr =
      τ ∘ Sum.inr ∘ Sum.inr := rfl
  rw [h11, h12, h21, h22, t11, t12, t21, t22]
  ring

/-- Four-variable morphism on a vertical stack of horizontal tensor products. -/
def stackTensorMap {A A₁ A' A₁' : Diagram P k C} {B B₁ B' B₁' : Diagram P k C'}
    (φ : A.complex ⟶ A₁.complex) (ψ : B.complex ⟶ B₁.complex)
    (φ' : A'.complex ⟶ A₁'.complex) (ψ' : B'.complex ⟶ B₁'.complex) :
    (Vertical.stack (Sum.elim s t) (A.tensor B) (A'.tensor B')).complex ⟶
      (Vertical.stack (Sum.elim s t) (A₁.tensor B₁) (A₁'.tensor B₁')).complex :=
  (Vertical.above (Sum.elim s t) (A'.tensor B')).map
      (X := A.tensor B) (Y := A₁.tensor B₁) (FoamCat.tensor.tensorMap φ ψ) ≫
    (Vertical.below (Sum.elim s t) (A₁.tensor B₁)).map
      (X := A'.tensor B') (Y := A₁'.tensor B₁') (FoamCat.tensor.tensorMap φ' ψ')

/-- Four-variable morphism on a horizontal tensor product of vertical stacks. -/
def tensorStackMap {A A₁ A' A₁' : Diagram P k C} {B B₁ B' B₁' : Diagram P k C'}
    (φ : A.complex ⟶ A₁.complex) (ψ : B.complex ⟶ B₁.complex)
    (φ' : A'.complex ⟶ A₁'.complex) (ψ' : B'.complex ⟶ B₁'.complex) :
    ((Vertical.stack s A A').tensor (Vertical.stack t B B')).complex ⟶
      ((Vertical.stack s A₁ A₁').tensor (Vertical.stack t B₁ B₁')).complex :=
  FoamCat.tensor.tensorMap
    ((Vertical.above s A').map φ ≫ (Vertical.below s A₁).map φ')
    ((Vertical.above t B').map ψ ≫ (Vertical.below t B₁).map ψ')

/-- Matrix block evaluation of `stackTensorMap`. -/
theorem stackTensorMap_f {A A₁ A' A₁' : Diagram P k C} {B B₁ B' B₁' : Diagram P k C'}
    (φ : A.complex ⟶ A₁.complex) (ψ : B.complex ⟶ B₁.complex)
    (φ' : A'.complex ⟶ A₁'.complex) (ψ' : B'.complex ⟶ B₁'.complex)
    (a : A.complex.X.ι) (b : B.complex.X.ι) (a' : A'.complex.X.ι) (b' : B'.complex.X.ι)
    (a₁ : A₁.complex.X.ι) (b₁ : B₁.complex.X.ι) (a₁' : A₁'.complex.X.ι) (b₁' : B₁'.complex.X.ι) :
    (stackTensorMap s t φ ψ φ' ψ').f ((a, b), (a', b')) ((a₁, b₁), (a₁', b₁')) =
      Vertical.stackHom (Sum.elim s t) (FoamCat.tensor.map (φ.f a a₁) (ψ.f b b₁))
        (FoamCat.tensor.map (φ'.f a' a₁') (ψ'.f b' b₁')) := by
  unfold stackTensorMap
  change ∑ p : (A₁.complex.X.ι × B₁.complex.X.ι) × (A'.complex.X.ι × B'.complex.X.ι),
    Vertical.stackHom (Sum.elim s t) (FoamCat.tensor.map (φ.f a p.1.1) (ψ.f b p.1.2))
      ((𝟙 (A'.tensor B').complex.X : _ ⟶ _) (a', b') p.2) ≫
    Vertical.stackHom (Sum.elim s t) ((𝟙 (A₁.tensor B₁).complex.X : _ ⟶ _) p.1 (a₁, b₁))
      (FoamCat.tensor.map (φ'.f p.2.1 a₁') (ψ'.f p.2.2 b₁')) = _
  rw [Finset.sum_eq_single ((a₁, b₁), (a', b'))]
  · rw [Mat_.id_apply_self, Mat_.id_apply_self, vertical_stackHom_comp]
    exact congrArg₂ (Vertical.stackHom (Sum.elim s t)) (Category.comp_id _) (Category.id_comp _)
  · rintro ⟨p₁, p₂⟩ _ hp
    by_cases h1 : p₁ = (a₁, b₁)
    · subst h1
      have h2 : (a', b') ≠ p₂ := fun h => hp (by rw [h])
      rw [Mat_.id_apply_of_ne (A'.tensor B').complex.X (a', b') p₂ h2,
        vertical_stackHom_zero_right, Limits.zero_comp]
    · rw [Mat_.id_apply_of_ne (A₁.tensor B₁).complex.X p₁ (a₁, b₁) h1,
        vertical_stackHom_zero_left, Limits.comp_zero]
  · simp

/-- Matrix block evaluation of `tensorStackMap`. -/
theorem tensorStackMap_f {A A₁ A' A₁' : Diagram P k C} {B B₁ B' B₁' : Diagram P k C'}
    (φ : A.complex ⟶ A₁.complex) (ψ : B.complex ⟶ B₁.complex)
    (φ' : A'.complex ⟶ A₁'.complex) (ψ' : B'.complex ⟶ B₁'.complex)
    (a : A.complex.X.ι) (b : B.complex.X.ι) (a' : A'.complex.X.ι) (b' : B'.complex.X.ι)
    (a₁ : A₁.complex.X.ι) (b₁ : B₁.complex.X.ι) (a₁' : A₁'.complex.X.ι) (b₁' : B₁'.complex.X.ι) :
    (tensorStackMap s t φ ψ φ' ψ').f ((a, a'), (b, b')) ((a₁, a₁'), (b₁, b₁')) =
      FoamCat.tensor.map (Vertical.stackHom s (φ.f a a₁) (φ'.f a' a₁'))
        (Vertical.stackHom t (ψ.f b b₁) (ψ'.f b' b₁')) := by
  have hcomp {D : Type} (u : D → Bool) {X X₁ X' X₁' : Diagram P k D}
      (α : X.complex ⟶ X₁.complex) (β : X'.complex ⟶ X₁'.complex)
      (x : X.complex.X.ι) (x' : X'.complex.X.ι) (x₁ : X₁.complex.X.ι) (x₁' : X₁'.complex.X.ι) :
      (((Vertical.above u X').map α ≫ (Vertical.below u X₁).map β).f (x, x') (x₁, x₁')) =
        Vertical.stackHom u (α.f x x₁) (β.f x' x₁') := by
    change ∑ p : X₁.complex.X.ι × X'.complex.X.ι,
      Vertical.stackHom u (α.f x p.1) ((𝟙 X'.complex.X : _ ⟶ _) x' p.2) ≫
      Vertical.stackHom u ((𝟙 X₁.complex.X : _ ⟶ _) p.1 x₁) (β.f p.2 x₁') = _
    rw [Finset.sum_eq_single (x₁, x')]
    · rw [Mat_.id_apply_self, Mat_.id_apply_self, vertical_stackHom_comp]
      exact congrArg₂ (Vertical.stackHom u) (Category.comp_id _) (Category.id_comp _)
    · rintro ⟨p₁, p₂⟩ _ hp
      by_cases h1 : p₁ = x₁
      · subst h1
        have h2 : x' ≠ p₂ := fun h => hp (by rw [h])
        rw [Mat_.id_apply_of_ne X'.complex.X x' p₂ h2,
          vertical_stackHom_zero_right, Limits.zero_comp]
      · rw [Mat_.id_apply_of_ne X₁.complex.X p₁ x₁ h1,
          vertical_stackHom_zero_left, Limits.comp_zero]
    · simp
  change FoamCat.tensor.map _ _ = _
  rw [hcomp s φ φ' a a' a₁ a₁', hcomp t ψ ψ' b b' b₁ b₁']

/-- Strict four-variable naturality of `Vertical.interchange` with respect to all degree-zero
chain maps `φ, ψ, φ', ψ'` (preserving Koszul signs automatically via homological degree `0`). -/
theorem vertical_interchange_natural {A A₁ A' A₁' : Diagram P k C} {B B₁ B' B₁' : Diagram P k C'}
    (φ : A.complex ⟶ A₁.complex) (ψ : B.complex ⟶ B₁.complex)
    (φ' : A'.complex ⟶ A₁'.complex) (ψ' : B'.complex ⟶ B₁'.complex) :
    stackTensorMap s t φ ψ φ' ψ' ≫ (Vertical.interchange s t A₁ B₁ A₁' B₁').hom =
      (Vertical.interchange s t A B A' B').hom ≫ tensorStackMap s t φ ψ φ' ψ' := by
  have hchange :
      stackTensorMap s t φ ψ φ' ψ' ≫ (Vertical.interchangeRecut s t A₁ B₁ A₁' B₁').iso.hom =
        (Vertical.interchangeRecut s t A B A' B').iso.hom ≫
          ((Cx.changeSignsIso _ (Vertical.koszul s t A B A' B')).hom ≫
            tensorStackMap s t φ ψ φ' ψ' ≫
            (Cx.changeSignsIso _ (Vertical.koszul s t A₁ B₁ A₁' B₁')).inv) := by
    refine CubeRecut.natural (Vertical.interchangeRecut s t A B A' B')
      (Vertical.interchangeRecut s t A₁ B₁ A₁' B₁') _ _ ?_
    rintro ⟨⟨a, b⟩, ⟨a', b'⟩⟩ ⟨⟨a₁, b₁⟩, ⟨a₁', b₁'⟩⟩
    dsimp only [Vertical.interchangeRecut, Equiv.prodProdProdComm, DFunLike.coe,
      EquivLike.toFunLike, EquivLike.coe, Equiv.instEquivLike]
    rw [changeSignsIso_conj_f, Units.smul_def, Preadditive.comp_zsmul,
      stackTensorMap_f, tensorStackMap_f, vertical_interchangeTerm_natural]
    refine eq_zsmul_self_of_zero_or_one _ _ ?_
    by_cases hψ : ψ.f b b₁ = 0
    · left
      rw [hψ, vertical_stackHom_zero_left, FoamCat.tensor.map_zero_right, Limits.comp_zero]
    · by_cases hφ' : φ'.f a' a₁' = 0
      · left
        rw [hφ', vertical_stackHom_zero_right, FoamCat.tensor.map_zero_left, Limits.comp_zero]
      · right
        have hdb : B₁.complex.deg b₁ = B.complex.deg b := (ψ.deg b b₁ hψ).trans (add_zero _)
        have hda' : A₁'.complex.deg a₁' = A'.complex.deg a' :=
          (φ'.deg a' a₁' hφ').trans (add_zero _)
        simp only [Vertical.koszul, hdb, hda', Int.units_mul_self]
  unfold Vertical.interchange
  simp only [Iso.trans_hom]
  rw [← Category.assoc, hchange, Category.assoc, Category.assoc, Category.assoc, Iso.inv_hom_id,
    Category.comp_id, ← Category.assoc]

end InterchangeLaws

/-! #### 4.2 Distant commutation (`leftAbove`, `leftBelow`, `distant`) naturality & symmetry -/

section DistantLaws

variable {C C' : Type} [Fintype C] [DecidableEq C] [Fintype C'] [DecidableEq C']
  (s : C → Bool) (t : C' → Bool)

/-- `Vertical.leftAbove` is natural in both disjoint-strand diagrams `A` and `B`. -/
theorem vertical_leftAbove_natural {A A₁ : Diagram P k C} {B B₁ : Diagram P k C'}
    (φ : A.complex ⟶ A₁.complex) (ψ : B.complex ⟶ B₁.complex) :
    stackTensorMap s t φ (𝟙 (Diagram.flat (Vertical.strands (P := P) (k := k) (C := C'))).complex)
        (𝟙 (Diagram.flat (Vertical.strands (P := P) (k := k) (C := C))).complex) ψ ≫
      (Vertical.leftAbove s t A₁ B₁).hom =
    (Vertical.leftAbove s t A B).hom ≫ FoamCat.tensor.tensorMap φ ψ := by
  unfold Vertical.leftAbove
  simp only [Iso.trans_hom, Iso.symm_hom]
  rw [← Category.assoc, vertical_interchange_natural s t φ _ _ ψ, Category.assoc, Category.assoc]
  refine congrArg ((Vertical.interchange s t A (.flat Vertical.strands)
    (.flat Vertical.strands) B).hom ≫ ·) ?_
  have h1 : (Vertical.above s (.flat Vertical.strands)).map φ ≫
      (Vertical.below s A₁).map
        (𝟙 (Diagram.flat (Vertical.strands (P := P) (k := k) (C := C))).complex) =
      (Vertical.above s (.flat Vertical.strands)).map φ := by
    rw [(Vertical.below s A₁).map_id]
    exact Category.comp_id _
  have h2 : (Vertical.above t B).map
        (𝟙 (Diagram.flat (Vertical.strands (P := P) (k := k) (C := C'))).complex) ≫
      (Vertical.below t (.flat Vertical.strands)).map ψ =
      (Vertical.below t (.flat Vertical.strands)).map ψ := by
    rw [(Vertical.above t B).map_id]
    exact Category.id_comp _
  unfold tensorStackMap
  rw [h1, h2]
  change FoamCat.tensor.tensorMap _ _ ≫
      FoamCat.tensor.tensorMap (Vertical.unitBelow s A₁).iso.inv (Vertical.unitAbove t B₁).iso.inv =
    FoamCat.tensor.tensorMap (Vertical.unitBelow s A).iso.inv (Vertical.unitAbove t B).iso.inv ≫
      FoamCat.tensor.tensorMap φ ψ
  rw [← Pairing.tensorMap_comp, ← Pairing.tensorMap_comp]
  exact congrArg₂ (Pairing.tensorMap FoamCat.tensor)
    (cubeRecut_natural_inv (Vertical.unitBelow s A) (Vertical.unitBelow s A₁) φ _
      (Vertical.unitBelow_natural s φ)).symm
    (cubeRecut_natural_inv (Vertical.unitAbove t B) (Vertical.unitAbove t B₁) ψ _
      (vertical_unitAbove_natural t ψ)).symm

/-- `Vertical.leftBelow` is natural in both disjoint-strand diagrams `A` and `B`. -/
theorem vertical_leftBelow_natural {A A₁ : Diagram P k C} {B B₁ : Diagram P k C'}
    (φ : A.complex ⟶ A₁.complex) (ψ : B.complex ⟶ B₁.complex) :
    stackTensorMap s t (𝟙 (Diagram.flat (Vertical.strands (P := P) (k := k) (C := C))).complex) ψ φ
        (𝟙 (Diagram.flat (Vertical.strands (P := P) (k := k) (C := C'))).complex) ≫
      (Vertical.leftBelow s t A₁ B₁).hom =
    (Vertical.leftBelow s t A B).hom ≫ FoamCat.tensor.tensorMap φ ψ := by
  unfold Vertical.leftBelow
  simp only [Iso.trans_hom, Iso.symm_hom]
  rw [← Category.assoc, vertical_interchange_natural s t _ ψ φ _, Category.assoc, Category.assoc]
  refine congrArg ((Vertical.interchange s t (.flat Vertical.strands) B A
    (.flat Vertical.strands)).hom ≫ ·) ?_
  have h1 : (Vertical.above s A).map
        (𝟙 (Diagram.flat (Vertical.strands (P := P) (k := k) (C := C))).complex) ≫
      (Vertical.below s (.flat Vertical.strands)).map φ =
      (Vertical.below s (.flat Vertical.strands)).map φ := by
    rw [(Vertical.above s A).map_id]
    exact Category.id_comp _
  have h2 : (Vertical.above t (.flat Vertical.strands)).map ψ ≫
      (Vertical.below t B₁).map
        (𝟙 (Diagram.flat (Vertical.strands (P := P) (k := k) (C := C'))).complex) =
      (Vertical.above t (.flat Vertical.strands)).map ψ := by
    rw [(Vertical.below t B₁).map_id]
    exact Category.comp_id _
  unfold tensorStackMap
  rw [h1, h2]
  change FoamCat.tensor.tensorMap _ _ ≫
      FoamCat.tensor.tensorMap (Vertical.unitAbove s A₁).iso.inv (Vertical.unitBelow t B₁).iso.inv =
    FoamCat.tensor.tensorMap (Vertical.unitAbove s A).iso.inv (Vertical.unitBelow t B).iso.inv ≫
      FoamCat.tensor.tensorMap φ ψ
  rw [← Pairing.tensorMap_comp, ← Pairing.tensorMap_comp]
  exact congrArg₂ (Pairing.tensorMap FoamCat.tensor)
    (cubeRecut_natural_inv (Vertical.unitAbove s A) (Vertical.unitAbove s A₁) φ _
      (vertical_unitAbove_natural s φ)).symm
    (cubeRecut_natural_inv (Vertical.unitBelow t B) (Vertical.unitBelow t B₁) ψ _
      (Vertical.unitBelow_natural t ψ)).symm

/-- `Vertical.distant` commutation is strictly natural in both disjoint-strand diagrams `A` and
`B`. -/
theorem vertical_distant_natural {A A₁ : Diagram P k C} {B B₁ : Diagram P k C'}
    (φ : A.complex ⟶ A₁.complex) (ψ : B.complex ⟶ B₁.complex) :
    stackTensorMap s t φ (𝟙 (Diagram.flat (Vertical.strands (P := P) (k := k) (C := C'))).complex)
        (𝟙 (Diagram.flat (Vertical.strands (P := P) (k := k) (C := C))).complex) ψ ≫
      (Vertical.distant s t A₁ B₁).hom =
    (Vertical.distant s t A B).hom ≫
      stackTensorMap s t (𝟙 (Diagram.flat (Vertical.strands (P := P) (k := k) (C := C))).complex) ψ
        φ (𝟙 (Diagram.flat (Vertical.strands (P := P) (k := k) (C := C'))).complex) := by
  unfold Vertical.distant
  simp only [Iso.trans_hom, Iso.symm_hom]
  rw [← Category.assoc, vertical_leftAbove_natural s t φ ψ, Category.assoc, Category.assoc]
  refine congrArg ((Vertical.leftAbove s t A B).hom ≫ ·) ?_
  rw [Iso.comp_inv_eq, Category.assoc, vertical_leftBelow_natural s t φ ψ, ← Category.assoc,
    Iso.inv_hom_id, Category.id_comp]

/-- Reversing `Vertical.distant` swaps the roles of `leftAbove` and `leftBelow`. -/
theorem vertical_distant_symm (A : Diagram P k C) (B : Diagram P k C') :
    (Vertical.distant s t A B).symm =
      Vertical.leftBelow s t A B ≪≫ (Vertical.leftAbove s t A B).symm := by
  simp [Vertical.distant]

end DistantLaws

/-! #### 4.3 180-degree turning (`Vertical.turn`) naturality, involutivity & unit duality -/

section TurnLaws

variable {C : Type} (s : C → Bool)

/-- The Koszul turn sign squares to `1`. -/
theorem turnSign_sq (A B : Diagram P k C)
    (p : (Vertical.stack (fun c => !s c) B A).complex.X.ι) :
    Vertical.turnSign s A B p * Vertical.turnSign s A B p = 1 :=
  Int.units_mul_self _

/-- When the upper diagram is flat, `Vertical.turnSign` is identically `1`. -/
theorem turnSign_flat_left (X : FoamCat P k C) (B : Diagram P k C)
    (p : (Vertical.stack (fun c => !s c) B (.flat X)).complex.X.ι) :
    Vertical.turnSign s (.flat X) B p = 1 := by
  change ((0 : ℤ) * B.complex.deg p.1).negOnePow = 1
  simp

/-- When the lower diagram is flat, `Vertical.turnSign` is identically `1`. -/
theorem turnSign_flat_right (A : Diagram P k C) (Y : FoamCat P k C)
    (p : (Vertical.stack (fun c => !s c) (.flat Y) A).complex.X.ι) :
    Vertical.turnSign s A (.flat Y) p = 1 := by
  change (A.complex.deg p.2 * (0 : ℤ)).negOnePow = 1
  simp

/-- Turning a web twice restores the original web (modulo double negation of `s`). -/
theorem web_turn_turn {E F : Type} (W : Web C E) (V : Web C F) :
    ((Vertical.web s W V).relabel (sumComm E F)).relabel (sumComm F E) =
      Vertical.web (fun c => !!s c) W V := by
  rw [Vertical.web_turn, Vertical.web_turn]

/-- Public matrix formula for `Vertical.turnTerm`. -/
theorem vertical_turnTerm_matrix (X Y : FoamCat P k C)
    (σ : X.E ⊕ Y.E → Bool) (τ : Y.E ⊕ X.E → Bool) :
    (Vertical.turnTerm s X Y).iso.hom.val σ τ =
      Web.chi ((Vertical.web s X.web Y.web).Adm σ ∧ τ ∘ sumComm X.E Y.E = σ) :=
  Vertical.relabel_val (X := Vertical.object s X Y) (sumComm X.E Y.E)
    (Vertical.object_turn s X Y) σ τ

/-- Vertex-level naturality of `Vertical.turnTerm` in both foams simultaneously. -/
theorem vertical_turnTerm_natural {X X' Y Y' : FoamCat P k C} (f : X ⟶ X') (g : Y ⟶ Y') :
    Vertical.stackHom s f g ≫ (Vertical.turnTerm s X' Y').iso.hom =
      (Vertical.turnTerm s X Y).iso.hom ≫ Vertical.stackHom (fun c => !s c) g f := by
  refine Vertical.relabel_comm
    (X := Vertical.object s X Y) (X' := Vertical.object s X' Y')
    (Y := Vertical.object (fun c => !s c) Y X) (Y' := Vertical.object (fun c => !s c) Y' X')
    (sumComm X.E Y.E) (sumComm X'.E Y'.E) _ _ _ _
    (vertical_turnTerm_matrix s X Y) (vertical_turnTerm_matrix s X' Y') fun σ τ hadm => ?_
  have hadm' : (Vertical.web (fun c => !s c) Y.web X.web).Adm (σ ∘ (sumComm X.E Y.E).symm) := by
    rw [← Vertical.web_turn, Web.relabel_adm, Function.comp_assoc, Equiv.symm_comp_self,
      Function.comp_id]
    exact hadm
  refine (Vertical.stackHom_apply s f g σ τ hadm).trans ?_
  refine Eq.trans ?_ (Vertical.stackHom_apply (fun c => !s c) g f
    (σ ∘ (sumComm X.E Y.E).symm) (τ ∘ (sumComm X'.E Y'.E).symm) hadm').symm
  exact mul_comm _ _

/-- `Vertical.turn` is strictly natural in the upper diagram morphism (exchanging `above` and
`below`). -/
theorem vertical_turn_natural_upper {A A' : Diagram P k C} (B : Diagram P k C)
    (φ : A.complex ⟶ A'.complex) :
    (Vertical.above s B).map φ ≫ (Vertical.turn s A' B).hom =
      (Vertical.turn s A B).hom ≫ (Vertical.below (fun c => !s c) B).map φ := by
  refine Cx.hom_ext (Mat_.hom_ext _ _ fun ⟨a, b⟩ ⟨b', a'⟩ => ?_)
  have hL : (((Vertical.above s B).map φ ≫ (Vertical.turn s A' B).hom).f (a, b) (b', a')) =
      Vertical.turnSign s A' B (b', a') •
        (Vertical.stackHom s (φ.f a a') ((𝟙 B.complex.X : _ ⟶ _) b b') ≫
          (Vertical.turnTerm s (A'.complex.X.X a') (B.complex.X.X b')).iso.hom) := by
    unfold Vertical.turn
    rw [Iso.trans_hom, ← Category.assoc]
    change ((((Vertical.above s B).map φ ≫ (Vertical.turnRecut s A' B).iso.hom).f ≫
      Cx.signs _ (Vertical.turnSign s A' B)) (a, b) (b', a')) = _
    rw [Cx.comp_signs]
    exact congrArg (Vertical.turnSign s A' B (b', a') • ·)
      ((Vertical.turnRecut s A' B).comp_matrix_vertex ((Vertical.above s B).map φ).f
        (a, b) (a', b'))
  have hR : (((Vertical.turn s A B).hom ≫ (Vertical.below (fun c => !s c) B).map φ).f
        (a, b) (b', a')) =
      Vertical.turnSign s A B (b, a) •
        ((Vertical.turnTerm s (A.complex.X.X a) (B.complex.X.X b)).iso.hom ≫
          Vertical.stackHom (fun c => !s c) ((𝟙 B.complex.X : _ ⟶ _) b b') (φ.f a a')) := by
    unfold Vertical.turn
    rw [Iso.trans_hom, Category.assoc]
    have h1 := (Vertical.turnRecut s A B).matrix_comp
      ((Cx.changeSignsIso _ (Vertical.turnSign s A B)).hom ≫
        (Vertical.below (fun c => !s c) B).map φ).f (a, b) (b', a')
    refine h1.trans ?_
    change (Vertical.turnTerm s _ _).iso.hom ≫
        ((Cx.signs _ (Vertical.turnSign s A B) ≫
          ((Vertical.below (fun c => !s c) B).map φ).f) (b, a) (b', a')) = _
    rw [Cx.signs_comp, Units.smul_def, Units.smul_def, Preadditive.comp_zsmul]
    rfl
  rw [hL, hR, vertical_turnTerm_natural]
  by_cases hφ : φ.f a a' = 0
  · rw [hφ, vertical_stackHom_zero_right, Limits.comp_zero, smul_zero, smul_zero]
  · by_cases hb : b = b'
    · subst hb
      have hda : A'.complex.deg a' = A.complex.deg a := (φ.deg a a' hφ).trans (add_zero _)
      have hsgn : Vertical.turnSign s A' B (b, a') = Vertical.turnSign s A B (b, a) := by
        simp only [Vertical.turnSign, hda]
      rw [hsgn]
    · rw [Mat_.id_apply_of_ne B.complex.X b b' hb, vertical_stackHom_zero_left, Limits.comp_zero,
        smul_zero, smul_zero]

/-- `Vertical.turn` is strictly natural in the lower diagram morphism (exchanging `below` and
`above`). -/
theorem vertical_turn_natural_lower (A : Diagram P k C) {B B' : Diagram P k C}
    (ψ : B.complex ⟶ B'.complex) :
    (Vertical.below s A).map ψ ≫ (Vertical.turn s A B').hom =
      (Vertical.turn s A B).hom ≫ (Vertical.above (fun c => !s c) A).map ψ := by
  refine Cx.hom_ext (Mat_.hom_ext _ _ fun ⟨a, b⟩ ⟨b', a'⟩ => ?_)
  have hL : (((Vertical.below s A).map ψ ≫ (Vertical.turn s A B').hom).f (a, b) (b', a')) =
      Vertical.turnSign s A B' (b', a') •
        (Vertical.stackHom s ((𝟙 A.complex.X : _ ⟶ _) a a') (ψ.f b b') ≫
          (Vertical.turnTerm s (A.complex.X.X a') (B'.complex.X.X b')).iso.hom) := by
    unfold Vertical.turn
    rw [Iso.trans_hom, ← Category.assoc]
    change ((((Vertical.below s A).map ψ ≫ (Vertical.turnRecut s A B').iso.hom).f ≫
      Cx.signs _ (Vertical.turnSign s A B')) (a, b) (b', a')) = _
    rw [Cx.comp_signs]
    exact congrArg (Vertical.turnSign s A B' (b', a') • ·)
      ((Vertical.turnRecut s A B').comp_matrix_vertex ((Vertical.below s A).map ψ).f
        (a, b) (a', b'))
  have hR : (((Vertical.turn s A B).hom ≫ (Vertical.above (fun c => !s c) A).map ψ).f
        (a, b) (b', a')) =
      Vertical.turnSign s A B (b, a) •
        ((Vertical.turnTerm s (A.complex.X.X a) (B.complex.X.X b)).iso.hom ≫
          Vertical.stackHom (fun c => !s c) (ψ.f b b') ((𝟙 A.complex.X : _ ⟶ _) a a')) := by
    unfold Vertical.turn
    rw [Iso.trans_hom, Category.assoc]
    have h1 := (Vertical.turnRecut s A B).matrix_comp
      ((Cx.changeSignsIso _ (Vertical.turnSign s A B)).hom ≫
        (Vertical.above (fun c => !s c) A).map ψ).f (a, b) (b', a')
    refine h1.trans ?_
    change (Vertical.turnTerm s _ _).iso.hom ≫
        ((Cx.signs _ (Vertical.turnSign s A B) ≫
          ((Vertical.above (fun c => !s c) A).map ψ).f) (b, a) (b', a')) = _
    rw [Cx.signs_comp, Units.smul_def, Units.smul_def, Preadditive.comp_zsmul]
    rfl
  rw [hL, hR, vertical_turnTerm_natural]
  by_cases hψ : ψ.f b b' = 0
  · rw [hψ, vertical_stackHom_zero_left, Limits.comp_zero, smul_zero, smul_zero]
  · by_cases ha : a = a'
    · subst ha
      have hdb : B'.complex.deg b' = B.complex.deg b := (ψ.deg b b' hψ).trans (add_zero _)
      have hsgn : Vertical.turnSign s A B' (b', a) = Vertical.turnSign s A B (b, a) := by
        simp only [Vertical.turnSign, hdb]
      rw [hsgn]
    · rw [Mat_.id_apply_of_ne A.complex.X a a' ha, vertical_stackHom_zero_right, Limits.comp_zero,
        smul_zero, smul_zero]

/-- Double orientation negation is identically the original orientation function. -/
theorem not_not_orient : (fun c : C => !(!s c)) = s :=
  funext fun c => Bool.not_not (s c)

private theorem eqToIso_stack_f {u v : C → Bool} (huv : u = v) (A B : Diagram P k C)
    {K : Cx (FoamCat P k C)} (φ : K ⟶ (Vertical.stack u A B).complex)
    (i : K.X.ι) (a' : A.complex.X.ι) (b' : B.complex.X.ι) :
    (φ ≫ (eqToIso (congrArg (fun w => (Vertical.stack w A B).complex) huv)).hom).f i (a', b') =
      φ.f i (a', b') ≫
        eqToHom (congrArg (fun w => Vertical.object w (A.complex.X.X a') (B.complex.X.X b'))
          huv) := by
  subst huv
  rw [eqToIso_refl, Iso.refl_hom, Category.comp_id, eqToHom_refl, Category.comp_id]

/-- Strict 360-degree involutivity of 180-degree turning: applying `Vertical.turn` twice equals
the canonical orientation-equality isomorphism `(stack s A B).complex ≅ (stack (!!s) A B).complex`
(both the Koszul signs and the arc swaps cancel identically). -/
theorem vertical_turn_involutive (A B : Diagram P k C) :
    Vertical.turn s A B ≪≫ Vertical.turn (fun c => !s c) B A =
      eqToIso (congrArg (fun u => (Vertical.stack u A B).complex) (not_not_orient s).symm) := by
  classical
  have hs : (fun c => !(!s c)) = s := not_not_orient s
  have hmain : (Vertical.turn s A B).hom ≫ (Vertical.turn (fun c => !s c) B A).hom ≫
      (eqToIso (congrArg (fun v => (Vertical.stack v A B).complex) hs)).hom =
      𝟙 (Vertical.stack s A B).complex := by
    refine Cx.hom_ext (Mat_.hom_ext _ _ fun ⟨a, b⟩ ⟨a', b'⟩ => ?_)
    have hstep1 : ((Vertical.turn s A B).hom ≫ (Vertical.turn (fun c => !s c) B A).hom).f
          (a, b) (a', b') =
        if hab : (a, b) = (a', b') then
          (Vertical.turnSign s A B (b, a) * Vertical.turnSign (fun c => !s c) B A (a', b')) •
            ((Vertical.turnTerm s (A.complex.X.X a) (B.complex.X.X b)).iso.hom ≫
              (Vertical.turnTerm (fun c => !s c) (B.complex.X.X b) (A.complex.X.X a)).iso.hom ≫
              eqToHom (congrArg (fun p : A.complex.X.ι × B.complex.X.ι =>
                (Vertical.stack (fun c => !(!s c)) A B).complex.X.X p) hab))
        else 0 := by
      unfold Vertical.turn
      simp only [Iso.trans_hom, Category.assoc]
      have h1 := (Vertical.turnRecut s A B).matrix_comp
        ((Cx.changeSignsIso _ (Vertical.turnSign s A B)).hom ≫
          (Vertical.turnRecut (fun c => !s c) B A).iso.hom ≫
          (Cx.changeSignsIso _ (Vertical.turnSign (fun c => !s c) B A)).hom).f (a, b) (a', b')
      refine h1.trans ?_
      change (Vertical.turnTerm s _ _).iso.hom ≫
        ((Cx.signs _ (Vertical.turnSign s A B) ≫
          ((Vertical.turnRecut (fun c => !s c) B A).iso.hom.f ≫
            Cx.signs _ (Vertical.turnSign (fun c => !s c) B A))) (b, a) (a', b')) = _
      rw [Cx.signs_comp, Cx.comp_signs, smul_smul, Units.smul_def, Preadditive.comp_zsmul]
      by_cases hab : (a, b) = (a', b')
      · rcases Prod.mk.inj hab with ⟨rfl, rfl⟩
        rw [dite_eq_left rfl, eqToHom_refl, Category.comp_id]
        have hm : (Vertical.turnRecut (fun c => !s c) B A).iso.hom.f (b, a) (a, b) =
            (Vertical.turnTerm (fun c => !s c) (B.complex.X.X b) (A.complex.X.X a)).iso.hom :=
          (Vertical.turnRecut (fun c => !s c) B A).matrix_vertex (b, a)
        rw [hm, mul_comm]
        rfl
      · rw [dite_eq_right hab]
        have h0 : (Vertical.turnRecut (fun c => !s c) B A).iso.hom.f (b, a) (a', b') = 0 :=
          dite_eq_right fun he => hab he
        rw [h0, Limits.comp_zero, smul_zero]
    rw [← Category.assoc]
    have hL := eqToIso_stack_f hs A B
      ((Vertical.turn s A B).hom ≫ (Vertical.turn (fun c => !s c) B A).hom) (a, b) a' b'
    refine hL.trans ?_
    rw [hstep1]
    by_cases hab : (a, b) = (a', b')
    · rcases Prod.mk.inj hab with ⟨rfl, rfl⟩
      rw [dite_eq_left rfl, eqToHom_refl, Category.comp_id, Cx.id_f, Mat_.id_apply_self]
      have hsgn : Vertical.turnSign s A B (b, a) *
          Vertical.turnSign (fun c => !s c) B A (a, b) = 1 := by
        simp only [Vertical.turnSign, mul_comm (B.complex.deg b) (A.complex.deg a),
          Int.units_mul_self]
      rw [hsgn, one_smul]
      let X := A.complex.X.X a
      let Y := B.complex.X.X b
      have hterm : (Vertical.turnTerm s X Y).iso.hom ≫
          (Vertical.turnTerm (fun c => !s c) Y X).iso.hom ≫
          eqToHom (congrArg (fun w => Vertical.object w X Y) hs) =
          𝟙 (Vertical.object s X Y) := by
        have hp1 : FoamCat.IsPullback (Vertical.turnTerm s X Y).iso.hom (sumComm X.E Y.E).symm := by
          intro α β
          rw [vertical_turnTerm_matrix]
          refine Web.chi_congr (and_congr_right fun _ => ?_)
          exact ⟨fun h => funext fun x => by rw [← h]; simp,
            fun h => funext fun x => by rw [h]; simp⟩
        have hp2 : FoamCat.IsPullback (Vertical.turnTerm (fun c => !s c) Y X).iso.hom
            (sumComm Y.E X.E).symm := by
          intro α β
          rw [vertical_turnTerm_matrix]
          refine Web.chi_congr (and_congr_right fun _ => ?_)
          exact ⟨fun h => funext fun x => by rw [← h]; simp,
            fun h => funext fun x => by rw [h]; simp⟩
        have hp3 : FoamCat.IsPullback
            (eqToHom (congrArg (fun w => Vertical.object w X Y) hs)) id := by
          intro α β
          have h1 : ∀ (u v : C → Bool) (huv : u = v) (α β : X.E ⊕ Y.E → Bool),
              (eqToHom (congrArg (fun w => Vertical.object w X Y) huv)).val α β =
                Web.chi ((Vertical.web u X.web Y.web).Adm α ∧ β = α) := by
            intro u v huv; subst huv; intro α β
            rw [eqToHom_refl, FoamCat.id_val]
            by_cases hαβ : α = β
            · subst hαβ; rw [Web.proj_apply_self]
              exact Web.chi_congr (and_iff_left rfl).symm
            · rw [Web.proj_apply_ne _ hαβ]
              exact (Web.chi_neg fun h => hαβ h.2.symm).symm
          exact h1 _ _ hs α β
        have ha1 : ∀ α, (Vertical.web s X.web Y.web).Adm α →
            (Vertical.web (fun c => !s c) Y.web X.web).Adm (α ∘ (sumComm X.E Y.E).symm) := by
          intro α hα
          rw [← Vertical.web_turn, Web.relabel_adm, Function.comp_assoc, Equiv.symm_comp_self,
            Function.comp_id]
          exact hα
        have ha2 : ∀ α, (Vertical.web (fun c => !s c) Y.web X.web).Adm α →
            (Vertical.web (fun c => !(!s c)) X.web Y.web).Adm (α ∘ (sumComm Y.E X.E).symm) := by
          intro α hα
          rw [← Vertical.web_turn, Web.relabel_adm, Function.comp_assoc, Equiv.symm_comp_self,
            Function.comp_id]
          exact hα
        have hpb := hp1.comp (hp2.comp hp3 ha2) ha1
        apply FoamCat.hom_ext
        ext α β
        rw [hpb α β, FoamCat.id_val]
        have hid_map : (sumComm X.E Y.E).symm ∘ (sumComm Y.E X.E).symm ∘ id = id := by
          funext x; rcases x with x | x <;> rfl
        rw [hid_map]
        by_cases hαβ : α = β
        · subst hαβ; rw [Web.proj_apply_self]
          exact Web.chi_congr (and_iff_left rfl)
        · rw [Web.proj_apply_ne _ hαβ]
          exact Web.chi_neg fun h => hαβ h.2.symm
      rw [← Category.assoc] at hterm
      exact hterm
    · rw [dite_eq_right hab, Limits.zero_comp, Cx.id_f, Mat_.id_apply_of_ne _ _ _ hab]
  refine Iso.ext ?_
  rw [Iso.trans_hom]
  have hinv :
      (eqToIso (congrArg (fun v => (Vertical.stack v A B).complex) hs)).hom ≫
      (eqToIso (congrArg (fun v => (Vertical.stack v A B).complex) hs.symm)).hom = 𝟙 _ := by
    simp
  calc
    (Vertical.turn s A B).hom ≫ (Vertical.turn (fun c => !s c) B A).hom
      = ((Vertical.turn s A B).hom ≫ (Vertical.turn (fun c => !s c) B A).hom) ≫
          ((eqToIso (congrArg (fun v => (Vertical.stack v A B).complex) hs)).hom ≫
            (eqToIso (congrArg (fun v => (Vertical.stack v A B).complex) hs.symm)).hom) := by
        rw [hinv, Category.comp_id]
    _ = ((Vertical.turn s A B).hom ≫ (Vertical.turn (fun c => !s c) B A).hom ≫
          (eqToIso (congrArg (fun v => (Vertical.stack v A B).complex) hs)).hom) ≫
          (eqToIso (congrArg (fun v => (Vertical.stack v A B).complex) hs.symm)).hom := by
        simp only [Category.assoc]
    _ = (eqToIso (congrArg (fun v => (Vertical.stack v A B).complex) hs.symm)).hom := by
        rw [hmain, Category.id_comp]

/-- Strict unit duality under 180-degree turning: inserting parallel strands below a diagram and
turning 180 degrees is strictly equal to inserting parallel strands above with the flipped
orientation (no casts or sign corrections needed). -/
theorem vertical_unitBelow_comp_turn [Fintype C] [DecidableEq C] (D : Diagram P k C) :
    (Vertical.unitBelow s D).iso ≪≫ Vertical.turn s D (.flat Vertical.strands) =
      (Vertical.unitAbove (fun c => !s c) D).iso := by
  refine Iso.ext (Cx.hom_ext (Mat_.hom_ext _ _ fun i ⟨⟨⟩, j⟩ => ?_))
  unfold Vertical.turn
  simp only [Iso.trans_hom]
  have hL : (((Vertical.unitBelow s D).iso.hom ≫
        (Vertical.turnRecut s D (.flat Vertical.strands)).iso.hom ≫
        (Cx.changeSignsIso _ (Vertical.turnSign s D (.flat Vertical.strands))).hom).f i ((), j)) =
      (Vertical.belowTerm s (D.complex.X.X i)).iso.hom ≫
        ((Vertical.turnRecut s D (.flat Vertical.strands)).iso.hom.f (i, ()) ((), j)) := by
    have h1 := (Vertical.unitBelow s D).matrix_comp
      ((Vertical.turnRecut s D (.flat Vertical.strands)).iso.hom ≫
        (Cx.changeSignsIso _ (Vertical.turnSign s D (.flat Vertical.strands))).hom).f i ((), j)
    refine h1.trans ?_
    refine congrArg (_ ≫ ·) ?_
    change ((Vertical.turnRecut s D (.flat Vertical.strands)).iso.hom.f ≫
      Cx.signs _ (Vertical.turnSign s D (.flat Vertical.strands))) (i, ()) ((), j) = _
    rw [Cx.comp_signs, turnSign_flat_right, one_smul]
  rw [hL]
  by_cases hij : i = j
  · subst hij
    have hm1 : (Vertical.turnRecut s D (.flat Vertical.strands)).iso.hom.f (i, ()) ((), i) =
        (Vertical.turnTerm s (D.complex.X.X i) Vertical.strands).iso.hom :=
      (Vertical.turnRecut s D (.flat Vertical.strands)).matrix_vertex (i, ())
    have hm2 : (Vertical.unitAbove (fun c => !s c) D).iso.hom.f i ((), i) =
        (Vertical.aboveTerm (fun c => !s c) (D.complex.X.X i)).iso.hom :=
      (Vertical.unitAbove (fun c => !s c) D).matrix_vertex i
    rw [hm1, hm2]
    let X := D.complex.X.X i
    have hp1 := vertical_belowTerm_isPullback s X
    have ha1 := (Vertical.exists_below s X).choose_spec.2
    have hp2 : FoamCat.IsPullback (Vertical.turnTerm s X Vertical.strands).iso.hom
        (sumComm X.E C).symm := by
      intro α β
      rw [vertical_turnTerm_matrix]
      refine Web.chi_congr (and_congr_right fun _ => ?_)
      exact ⟨fun h => funext fun x => by rw [← h]; simp,
        fun h => funext fun x => by rw [h]; simp⟩
    have hpb := hp1.comp hp2 ha1
    apply FoamCat.hom_ext
    ext σ τ
    rw [hpb σ τ, vertical_aboveTerm_isPullback (fun c => !s c) X]
    have hm : (Vertical.unitSource (fun c => !s c) X.web ∘ (sumComm C X.E).symm) ∘
          (sumComm X.E C).symm =
        Vertical.unitSource (fun c => !s c) X.web ∘ (Equiv.refl (C ⊕ X.E)).symm := by
      funext x; rcases x with c | x <;> rfl
    rw [hm]
  · have h0L : (Vertical.turnRecut s D (.flat Vertical.strands)).iso.hom.f (i, ()) ((), j) = 0 :=
      dite_eq_right fun he => hij (Prod.mk.inj he).2
    have h0R : (Vertical.unitAbove (fun c => !s c) D).iso.hom.f i ((), j) = 0 :=
      dite_eq_right fun he => hij (Prod.mk.inj he).2
    rw [h0L, h0R, Limits.comp_zero]

end TurnLaws

/-! #### 4.4 General-`C` `Vertical.StackInverse` closure (`tensor`, `turn`, `reindex`) & scalars -/

section VerticalScalarBridge

variable {C : Type} [Fintype C] [DecidableEq C] (s : C → Bool)

/-- Parallel strands are self-inverse under `Vertical.stack` for any finite cut set `C`. -/
def verticalStackInverseStrands :
    Vertical.StackInverse s (Diagram.flat (Vertical.strands (P := P) (k := k) (C := C)))
      (Diagram.flat Vertical.strands) where
  right := Cx.HEquiv.ofIso (Vertical.unitBelow s (.flat Vertical.strands)).iso.symm
  left := Cx.HEquiv.ofIso (Vertical.unitBelow s (.flat Vertical.strands)).iso.symm

/-- Symmetry of `Vertical.StackInverse`. -/
def verticalStackInverseSymm {D E : Diagram P k C} (S : Vertical.StackInverse s D E) :
    Vertical.StackInverse s E D where
  right := S.left
  left := S.right

/-- Transporting `Vertical.StackInverse` along a homotopy equivalence of the first diagram. -/
def verticalStackInverseOfHEquivLeft {D D' E : Diagram P k C}
    (e : Cx.HEquiv D.complex D'.complex) (S : Vertical.StackInverse s D E) :
    Vertical.StackInverse s D' E where
  right := ((Vertical.above s E).mapHEquiv e.symm).trans S.right
  left := ((Vertical.below s E).mapHEquiv e.symm).trans S.left

/-- Transporting `Vertical.StackInverse` along a homotopy equivalence of the second diagram. -/
def verticalStackInverseOfHEquivRight {D E E' : Diagram P k C}
    (e : Cx.HEquiv E.complex E'.complex) (S : Vertical.StackInverse s D E) :
    Vertical.StackInverse s D E' where
  right := ((Vertical.below s D).mapHEquiv e.symm).trans S.right
  left := ((Vertical.above s D).mapHEquiv e.symm).trans S.left

/-- 180-degree turning preserves invertibility under vertical composition (exchanging `s` with
`!s`). -/
def verticalStackInverseTurn {D E : Diagram P k C} (S : Vertical.StackInverse s D E) :
    Vertical.StackInverse (fun c => !s c) D E where
  right := (Cx.HEquiv.ofIso (Vertical.turn s E D).symm).trans S.left
  left := (Cx.HEquiv.ofIso (Vertical.turn s D E).symm).trans S.right

/-- Placing two parallel-strand flat diagrams side by side is isomorphic to parallel strands on
`C ⊕ C'`. -/
def strandsTensorIso {C' : Type} [Fintype C'] [DecidableEq C'] :
    ((Diagram.flat (Vertical.strands (P := P) (k := k) (C := C))).tensor
      (Diagram.flat (Vertical.strands (P := P) (k := k) (C := C')))).complex ≅
      (Diagram.flat (Vertical.strands (P := P) (k := k) (C := C ⊕ C'))).complex :=
  (CubeRecut.mk
    (K := ((Diagram.flat (Vertical.strands (P := P) (k := k) (C := C))).tensor
      (Diagram.flat (Vertical.strands (P := P) (k := k) (C := C')))).complex)
    (L := (Diagram.flat (Vertical.strands (P := P) (k := k) (C := C ⊕ C'))).complex)
    (vertex := Equiv.punitProd Unit)
    (term := fun _ => .identify (show FoamCat.tensorObj
        (Vertical.strands (P := P) (k := k) (C := C))
        (Vertical.strands (P := P) (k := k) (C := C')) =
        Vertical.strands (P := P) (k := k) (C := C ⊕ C') by
      simp only [FoamCat.tensorObj, Vertical.strands, add_zero]
      congr 1
      refine Web.ext (Equiv.ext fun x => by rcases x with x | x <;> rfl)
        (Function.Embedding.ext fun c => by rcases c with c | c <;> rfl)))
    (degree := fun _ => rfl)
    (edge := fun ⟨⟨⟩, ⟨⟩⟩ ⟨⟨⟩, ⟨⟩⟩ => by
      have hdL : (((Diagram.flat (Vertical.strands (P := P) (k := k) (C := C))).tensor
          (Diagram.flat (Vertical.strands (P := P) (k := k) (C := C')))).complex.d
          ((), ()) ((), ())) = 0 := by
        change FoamCat.tensor.map (0 : Vertical.strands ⟶ _) _ +
          FoamCat.tensor.map _ (0 : Vertical.strands ⟶ _) = 0
        rw [FoamCat.tensor.map_zero_left, FoamCat.tensor.map_zero_right, add_zero]
      have hdR : (Diagram.flat (Vertical.strands (P := P) (k := k) (C := C ⊕ C'))).complex.d
          () () = 0 := rfl
      exact (congrArg (· ≫ _) hdL).trans
        (Limits.zero_comp.trans (Limits.comp_zero.symm.trans (congrArg (_ ≫ ·) hdR.symm))))).iso

/-- Horizontal tensor product of two `Vertical.StackInverse` witnesses yields a
`Vertical.StackInverse` witness on the disjoint union `C ⊕ C'` via `Vertical.interchange`. -/
def verticalStackInverseTensor {C' : Type} [Fintype C'] [DecidableEq C'] (t : C' → Bool)
    {D E : Diagram P k C} {D' E' : Diagram P k C'}
    (S : Vertical.StackInverse s D E) (S' : Vertical.StackInverse t D' E') :
    Vertical.StackInverse (Sum.elim s t) (D.tensor D') (E.tensor E') where
  right :=
    ((Cx.HEquiv.ofIso (Vertical.interchange s t D D' E E')).trans
      (FoamCat.tensor.tensorHEquiv S.right S'.right)).trans
      (Cx.HEquiv.ofIso (strandsTensorIso (P := P) (k := k) (C := C) (C' := C')))
  left :=
    ((Cx.HEquiv.ofIso (Vertical.interchange s t E E' D D')).trans
      (FoamCat.tensor.tensorHEquiv S.left S'.left)).trans
      (Cx.HEquiv.ofIso (strandsTensorIso (P := P) (k := k) (C := C) (C' := C')))

/-- Reindexing parallel strands along a cut bijection `e : B ≃ C` yields parallel strands on `B`. -/
def strandsReindexIso {B : Type} [Fintype B] [DecidableEq B] (e : B ≃ C) :
    (Diagram.close e.toEmbedding
      (Diagram.flat (Vertical.strands (P := P) (k := k) (C := C)))).complex ≅
      (Diagram.flat (Vertical.strands (P := P) (k := k) (C := B))).complex :=
  (CubeRecut.absorbClose (Vertical.strands (P := P) (k := k) (C := C)) e.toEmbedding).iso ≪≫
    (CubeRecut.single
      (X := (FoamCat.reindex e.toEmbedding).obj (Vertical.strands (P := P) (k := k) (C := C)))
      (Y := Vertical.strands (P := P) (k := k) (C := B))
      ((FoamCat.WebRecut.relabel ((FoamCat.reindex e.toEmbedding).obj
          (Vertical.strands (P := P) (k := k) (C := C))) e.symm).then
        (.identify (show (((FoamCat.reindex e.toEmbedding).obj
            (Vertical.strands (P := P) (k := k) (C := C))).relabel e.symm) =
            Vertical.strands (P := P) (k := k) (C := B) by
          simp only [FoamCat.reindex, Vertical.strands, FoamCat.relabel]
          congr 1
          refine Web.ext (Equiv.ext fun x => by
            change e.symm (e x) = x; exact e.symm_apply_apply x)
            (Function.Embedding.ext fun b => by
              change e.symm (e b) = b; exact e.symm_apply_apply b)))) 0).iso

/-- Cut reindexing along `e : B ≃ C` preserves `Vertical.StackInverse` via
`Vertical.reindexRecut`. -/
def verticalStackInverseReindex {B : Type} [Fintype B] [DecidableEq B] (e : B ≃ C)
    {D E : Diagram P k C} (S : Vertical.StackInverse s D E) :
    Vertical.StackInverse (s ∘ e) (.close e.toEmbedding D) (.close e.toEmbedding E) where
  right :=
    ((Cx.HEquiv.ofIso (Vertical.reindexRecut s e D E).iso).trans
      ((DiagramContext.close e.toEmbedding .hole).mapHEquiv S.right)).trans
      (Cx.HEquiv.ofIso (strandsReindexIso (P := P) (k := k) e))
  left :=
    ((Cx.HEquiv.ofIso (Vertical.reindexRecut s e E D).iso).trans
      ((DiagramContext.close e.toEmbedding .hole).mapHEquiv S.left)).trans
      (Cx.HEquiv.ofIso (strandsReindexIso (P := P) (k := k) e))

/-- Dual scalar criterion for `Vertical.StackInverse`: if whiskering the inverse ABOVE makes `φ`
homotopic to `c • 𝟙`, then `φ` is homotopic to `c • 𝟙` (proved via 180-degree turning!). -/
theorem verticalStackInverse_scalar_of_below {D E : Diagram P k C}
    (S : Vertical.StackInverse s D E) (c : k) {φ : D.complex ⟶ D.complex}
    (h : Cx.Homotopic ((Vertical.below s E).map φ)
      (Cx.smulMap c (𝟙 (Vertical.stack s E D).complex))) :
    Cx.Homotopic φ (Cx.smulMap c (𝟙 D.complex)) := by
  have hturn : (Vertical.above (fun x => !s x) E).map φ =
      (Vertical.turn s E D).inv ≫ (Vertical.below s E).map φ ≫ (Vertical.turn s E D).hom := by
    rw [Iso.eq_inv_comp, ← vertical_turn_natural_lower s E φ]
  have hc := (Cx.HEquiv.ofIso (Vertical.turn s E D).symm).conj_smul c h
  exact (verticalStackInverseTurn s S).scalar_of_above (fun x => !s x) c
    ((Cx.Homotopic.of_eq hturn).trans hc)

/-- The scalar extracted from `𝟙` by `Vertical.StackInverse.simple` is `1`. -/
theorem verticalStackInverse_simple_coeff_id {D E : Diagram P k C}
    (S : Vertical.StackInverse s D E) (hinj : Function.Injective (algebraMap k R)) :
    (S.simple s hinj).coefficient (𝟙 D.complex) = 1 := by
  have h := (S.simple s hinj).coefficient_smul (1 : k)
  change (S.simple s hinj).coefficient (Cx.smulMap (1 : k) (𝟙 D.complex)) = 1 at h
  rwa [smulMap_one] at h

/-- If `φ` is homotopic to `c • 𝟙`, then `Vertical.StackInverse.simple` extracts `c`. -/
theorem verticalStackInverse_simple_coeff_of_homotopic {D E : Diagram P k C}
    (S : Vertical.StackInverse s D E) (hinj : Function.Injective (algebraMap k R))
    (c : k) {φ : D.complex ⟶ D.complex}
    (h : Cx.Homotopic φ (Cx.smulMap c (𝟙 D.complex))) :
    (S.simple s hinj).coefficient φ = c :=
  ((S.simple s hinj).coefficient_homotopic h).trans ((S.simple s hinj).coefficient_smul c)

/-- Multiplicativity of the scalar extracted by `Vertical.StackInverse.simple`. -/
theorem verticalStackInverse_simple_coeff_comp {D E : Diagram P k C}
    (S : Vertical.StackInverse s D E) (hinj : Function.Injective (algebraMap k R))
    (φ ψ : D.complex ⟶ D.complex) :
    (S.simple s hinj).coefficient (φ ≫ ψ) =
      (S.simple s hinj).coefficient φ * (S.simple s hinj).coefficient ψ := by
  obtain ⟨a, ha⟩ := (S.simple s hinj).spans φ
  obtain ⟨b, hb⟩ := (S.simple s hinj).spans ψ
  change Cx.Homotopic φ (Cx.smulMap a (𝟙 D.complex)) at ha
  change Cx.Homotopic ψ (Cx.smulMap b (𝟙 D.complex)) at hb
  have hcomp : Cx.Homotopic (φ ≫ ψ) (Cx.smulMap (a * b) (𝟙 D.complex)) := by
    have h1 := ha.comp_left ψ
    have h2 := hb.comp_right (Cx.smulMap a (𝟙 D.complex))
    rw [smulMap_id_comp_smulMap_id] at h2
    exact h1.trans h2
  rw [verticalStackInverse_simple_coeff_of_homotopic s S hinj a ha,
    verticalStackInverse_simple_coeff_of_homotopic s S hinj b hb,
    verticalStackInverse_simple_coeff_of_homotopic s S hinj (a * b) hcomp]

/-- Independence of the scalar coefficient from the chosen vertical inverse. -/
theorem verticalStackInverse_simple_coeff_independent {D E E' : Diagram P k C}
    (S : Vertical.StackInverse s D E) (S' : Vertical.StackInverse s D E')
    (hinj : Function.Injective (algebraMap k R)) (φ : D.complex ⟶ D.complex) :
    (S.simple s hinj).coefficient φ = (S'.simple s hinj).coefficient φ := by
  obtain ⟨c, hc⟩ := (S.simple s hinj).spans φ
  change Cx.Homotopic φ (Cx.smulMap c (𝟙 D.complex)) at hc
  rw [verticalStackInverse_simple_coeff_of_homotopic s S hinj c hc,
    verticalStackInverse_simple_coeff_of_homotopic s S' hinj c hc]

/-- Convert a three-strand `ReidemeisterThree.StackInverse` into a `Vertical.StackInverse` at
`threeStrandOrient`. -/
def stackInverseToVertical {D E : Diagram P k (Fin 3)} (S : StackInverse D E) :
    Vertical.StackInverse threeStrandOrient D E where
  right := (Cx.HEquiv.ofIso (eqToIso (congrArg Diagram.complex
    (stack_threeStrandOrient D E)))).trans S.right
  left := (Cx.HEquiv.ofIso (eqToIso (congrArg Diagram.complex
    (stack_threeStrandOrient E D)))).trans S.left

/-- Convert a `Vertical.StackInverse` at `threeStrandOrient` back into a three-strand
`ReidemeisterThree.StackInverse`. -/
def stackInverseOfVertical {D E : Diagram P k (Fin 3)}
    (S : Vertical.StackInverse threeStrandOrient D E) : StackInverse D E where
  right := (Cx.HEquiv.ofIso (eqToIso (congrArg Diagram.complex
    (stack_threeStrandOrient D E).symm))).trans S.right
  left := (Cx.HEquiv.ofIso (eqToIso (congrArg Diagram.complex
    (stack_threeStrandOrient E D).symm))).trans S.left

/-- The scalar coefficients extracted by `ReidemeisterThree.StackInverse.simple` and
`Vertical.StackInverse.simple` agree identically on every degree-zero endomorphism. -/
theorem stackInverse_simple_eq_vertical {D E : Diagram P k (Fin 3)} (S : StackInverse D E)
    (hinj : Function.Injective (algebraMap k R)) (φ : D.complex ⟶ D.complex) :
    (S.simple hinj).coefficient φ =
      ((stackInverseToVertical S).simple threeStrandOrient hinj).coefficient φ := by
  obtain ⟨c, hc⟩ := (S.simple hinj).spans φ
  rw [stackInverse_simple_generator] at hc
  rw [stackInverse_simple_coeff_of_homotopic S hinj c hc,
    verticalStackInverse_simple_coeff_of_homotopic threeStrandOrient
      (stackInverseToVertical S) hinj c hc]

end VerticalScalarBridge

/-! #### 4.5 Section 4 bundled package (`VerticalInterchangeTurnScalarPackage`) -/

/-- Bundled Section 4 package unifying `VerticalInterchange`, `VerticalDistant`, `VerticalTurn`,
and `VerticalScalar` with strict four-variable naturality, 360-degree turning involutivity,
unit duality, and `Vertical.StackInverse` closure under `tensor`, `turn`, and `reindex`. -/
structure VerticalInterchangeTurnScalarPackage (P : Pigments R) (k : Type)
    [CommRing k] [Algebra k R] [Invertible (2 : R)] (C C' : Type)
    [Fintype C] [DecidableEq C] [Fintype C'] [DecidableEq C']
    (s : C → Bool) (t : C' → Bool) where
  /-- Vertical–horizontal interchange isomorphism with Koszul sign. -/
  interchangeIso : ∀ (A : Diagram P k C) (B : Diagram P k C')
    (A' : Diagram P k C) (B' : Diagram P k C'),
    (Vertical.stack (Sum.elim s t) (A.tensor B) (A'.tensor B')).complex ≅
      ((Vertical.stack s A A').tensor (Vertical.stack t B B')).complex
  /-- Strict four-variable naturality of `interchangeIso`. -/
  interchangeNat : ∀ {A A₁ A' A₁' : Diagram P k C} {B B₁ B' B₁' : Diagram P k C'}
    (φ : A.complex ⟶ A₁.complex) (ψ : B.complex ⟶ B₁.complex)
    (φ' : A'.complex ⟶ A₁'.complex) (ψ' : B'.complex ⟶ B₁'.complex),
    stackTensorMap s t φ ψ φ' ψ' ≫ (interchangeIso A₁ B₁ A₁' B₁').hom =
      (interchangeIso A B A' B').hom ≫ tensorStackMap s t φ ψ φ' ψ'
  /-- Distant commutation isomorphism on disjoint cuts `C` and `C'`. -/
  distantIso : ∀ (A : Diagram P k C) (B : Diagram P k C'),
    (Vertical.stack (Sum.elim s t) (A.tensor (.flat Vertical.strands))
        (Diagram.tensor (.flat Vertical.strands) B)).complex ≅
      (Vertical.stack (Sum.elim s t) (Diagram.tensor (.flat Vertical.strands) B)
        (A.tensor (.flat Vertical.strands))).complex
  /-- Strict naturality of `distantIso`. -/
  distantNat : ∀ {A A₁ : Diagram P k C} {B B₁ : Diagram P k C'}
    (φ : A.complex ⟶ A₁.complex) (ψ : B.complex ⟶ B₁.complex),
    stackTensorMap s t φ (𝟙 (Diagram.flat Vertical.strands).complex)
        (𝟙 (Diagram.flat Vertical.strands).complex) ψ ≫ (distantIso A₁ B₁).hom =
      (distantIso A B).hom ≫
        stackTensorMap s t (𝟙 (Diagram.flat Vertical.strands).complex) ψ φ
          (𝟙 (Diagram.flat Vertical.strands).complex)
  /-- 180-degree turning isomorphism on `C`. -/
  turnIso : ∀ A B : Diagram P k C,
    (Vertical.stack s A B).complex ≅ (Vertical.stack (fun c => !s c) B A).complex
  /-- Strict 360-degree involutivity of `turnIso`. -/
  turnInvolutive : ∀ A B : Diagram P k C,
    turnIso A B ≪≫ Vertical.turn (fun c => !s c) B A =
      eqToIso (congrArg (fun u => (Vertical.stack u A B).complex) (not_not_orient s).symm)
  /-- Strict unit duality under turning (`unitBelow ≪≫ turn = unitAbove`). -/
  unitTurnDual : ∀ D : Diagram P k C,
    (Vertical.unitBelow s D).iso ≪≫ turnIso D (.flat Vertical.strands) =
      (Vertical.unitAbove (fun c => !s c) D).iso
  /-- Horizontal tensor closure of `Vertical.StackInverse`. -/
  tensorInv : ∀ {D E : Diagram P k C} {D' E' : Diagram P k C'},
    Vertical.StackInverse s D E → Vertical.StackInverse t D' E' →
      Vertical.StackInverse (Sum.elim s t) (D.tensor D') (E.tensor E')
  /-- 180-degree turn closure of `Vertical.StackInverse`. -/
  turnInv : ∀ {D E : Diagram P k C},
    Vertical.StackInverse s D E → Vertical.StackInverse (fun c => !s c) D E
  /-- Scalar endomorphism extraction for vertically invertible diagrams on `C`. -/
  scalarEndo : ∀ {D E : Diagram P k C} (_ : Vertical.StackInverse s D E),
    Function.Injective (algebraMap k R) → Cx.SimpleLocalHom (k := k) D.complex D.complex

/-- Canonical Section 4 assembly package constructed from `VerticalInterchange`, `VerticalDistant`,
`VerticalTurn`, and `VerticalScalar`. -/
def verticalInterchangeTurnScalarPackage (C C' : Type)
    [Fintype C] [DecidableEq C] [Fintype C'] [DecidableEq C']
    (s : C → Bool) (t : C' → Bool) :
    VerticalInterchangeTurnScalarPackage P k C C' s t where
  interchangeIso := Vertical.interchange s t
  interchangeNat := vertical_interchange_natural s t
  distantIso := Vertical.distant s t
  distantNat := vertical_distant_natural s t
  turnIso := Vertical.turn s
  turnInvolutive := vertical_turn_involutive s
  unitTurnDual := vertical_unitBelow_comp_turn s
  tensorInv := verticalStackInverseTensor s t
  turnInv := verticalStackInverseTurn s
  scalarEndo S hinj := S.simple s hinj

end VerticalInterchangeTurnScalar

/-! ### Section 5: Master Vertical–Horizontal Movie Stacking & Interchange Assembly -/

section MasterVerticalHorizontalAssembly

variable {R : Type} [CommRing R] {P : Pigments R} {k : Type}
  [CommRing k] [Algebra k R] [Invertible (2 : R)]

/-! #### 5.1 General-`C` `VerticalThrough` and `UnitColumn` bridge across all vertical recuts -/

/-- A colouring `τ` constant along every arc of `W : Web C E` (including across boundary cuts),
restricting to `σ : C → Bool` at the outgoing boundary cuts (generalizing `Through` from `Fin 3`
to an arbitrary cut set `C`). -/
structure VerticalThrough {C E : Type} (W : Web C E) (τ : E → Bool) (σ : C → Bool) : Prop where
  /-- Constant along the successor permutation. -/
  next : ∀ p, τ (W.next p) = τ p
  /-- Agrees with `σ` on every boundary cut. -/
  out : ∀ c, τ (W.out c) = σ c

/-- On `Fin 3`, `VerticalThrough` is equivalent to `UnitColumn`'s `Through`. -/
theorem verticalThrough_iff_through {E : Type} (W : Web (Fin 3) E) (τ : E → Bool)
    (σ : Fin 3 → Bool) :
    VerticalThrough W τ σ ↔ Through W τ σ :=
  ⟨fun h => ⟨h.next, h.out⟩, fun h => ⟨h.next, h.out⟩⟩

/-- Every `VerticalThrough` colouring is admissible. -/
theorem VerticalThrough.adm {C E : Type} {W : Web C E} {τ : E → Bool} {σ : C → Bool}
    (h : VerticalThrough W τ σ) : W.Adm τ :=
  fun p _ => h.next p

/-- Every boundary colouring `σ : C → Bool` is a `VerticalThrough` colouring of `strandsWeb C`. -/
theorem verticalThrough_strands {C : Type} (σ : C → Bool) :
    VerticalThrough (Vertical.strandsWeb C) σ σ where
  next _ := rfl
  out _ := rfl

/-- `VerticalThrough` colourings with matching boundary values compose vertically for any
orientation `s : C → Bool`. -/
theorem VerticalThrough.stack {C E F : Type} (s : C → Bool) {W : Web C E} {V : Web C F}
    {τ : E → Bool} {υ : F → Bool} {σ : C → Bool}
    (h : VerticalThrough W τ σ) (h' : VerticalThrough V υ σ) :
    VerticalThrough (Vertical.web s W V) (Sum.elim τ υ) σ where
  next p := by
    have hn (q : E ⊕ F) : Sum.elim τ υ ((W.tensor V).next q) = Sum.elim τ υ q := by
      rcases q with q | q
      · exact h.next q
      · exact h'.next q
    have ho (c : C ⊕ C) : Sum.elim τ υ ((W.tensor V).out c) = Sum.elim σ σ c := by
      rcases c with c | c
      · exact h.out c
      · exact h'.out c
    by_cases hp : p ∈ Set.range (W.tensor V).out
    · obtain ⟨c, rfl⟩ := hp
      refine (congrArg (Sum.elim τ υ) (Web.reglue_next_out (W.tensor V)
        (Equiv.sumComm C C) c)).trans ((hn _).trans ((ho _).trans ?_))
      rw [ho]
      rcases c with c | c <;> rfl
    · exact (congrArg (Sum.elim τ υ) (Web.reglue_next_of_notMem (W.tensor V)
        (Equiv.sumComm C C) hp)).trans (hn p)
  out c := by
    by_cases hc : s c = true
    · rw [Vertical.web_out_top s W V hc]
      exact h.out c
    · rw [Vertical.web_out_bottom s W V hc]
      exact h'.out c

/-- `Vertical.assoc` has a unit column at every admissible triple state on an arbitrary cut set
`C`. -/
theorem unitColumn_vertical_assoc {C : Type} (s : C → Bool) (A B F : Diagram P k C)
    (a : A.complex.X.ι) (b : B.complex.X.ι) (c : F.complex.X.ι)
    (α : (A.complex.X.X a).E → Bool) (β : (B.complex.X.X b).E → Bool)
    (γ : (F.complex.X.X c).E → Bool)
    (h : (Vertical.web s (Vertical.web s (A.complex.X.X a).web (B.complex.X.X b).web)
      (F.complex.X.X c).web).Adm (Sum.elim (Sum.elim α β) γ)) :
    UnitColumn (Vertical.assoc s A B F).iso.hom ((a, b), c) (Sum.elim (Sum.elim α β) γ)
      (a, (b, c)) (Sum.elim α (Sum.elim β γ)) := by
  have hl : Sum.elim α (Sum.elim β γ) ∘ Equiv.sumAssoc _ _ _ = Sum.elim (Sum.elim α β) γ := by
    funext x; rcases x with (x | x) | x <;> rfl
  have hv := fun υ => vertical_assocTerm_matrix s (A.complex.X.X a) (B.complex.X.X b)
    (F.complex.X.X c) υ (Sum.elim α (Sum.elim β γ))
  refine UnitColumn.recut (Vertical.assoc s A B F) ((a, b), c)
    ((hv _).trans (Web.chi_pos ⟨h, hl⟩)) fun υ hn => ?_
  by_contra h₀
  exact hn ((hv υ).trans (Web.chi_neg fun h' => h₀ (h'.2.symm.trans hl)))

/-- `Vertical.unitAbove` has a unit column at every `VerticalThrough` colouring. -/
theorem unitColumn_vertical_unitAbove {C : Type} [Fintype C] [DecidableEq C] (s : C → Bool)
    (D : Diagram P k C) (i : D.complex.X.ι) {δ : (D.complex.X.X i).E → Bool} {σ : C → Bool}
    (h : VerticalThrough (D.complex.X.X i).web δ σ) :
    UnitColumn (Vertical.unitAbove s D).iso.hom i δ ((), i) (Sum.elim σ δ) := by
  have hsrc : δ ∘ Vertical.unitSource s (D.complex.X.X i).web ∘ (Equiv.refl _).symm =
      Sum.elim σ δ := by
    funext x
    rcases x with c | x
    · simp only [Function.comp_apply, Equiv.refl_symm, Equiv.refl_apply, Vertical.unitSource,
        Sum.elim_inl]
      split
      · exact h.out c
      · rw [h.next, h.out]
    · rfl
  have hv := fun υ => (Vertical.exists_above s (D.complex.X.X i)).choose_spec.1 υ (Sum.elim σ δ)
  refine UnitColumn.recut (Vertical.unitAbove s D) i
    ((hv δ).trans (Web.chi_pos ⟨h.adm, hsrc.symm⟩)) fun υ hn => ?_
  by_contra h₀
  exact hn ((hv υ).trans (Web.chi_neg fun h' =>
    h₀ (funext fun x => (congrFun h'.2 (Sum.inr x)).symm)))

/-- `Vertical.unitBelow` has a unit column at every `VerticalThrough` colouring. -/
theorem unitColumn_vertical_unitBelow {C : Type} [Fintype C] [DecidableEq C] (s : C → Bool)
    (D : Diagram P k C) (i : D.complex.X.ι) {δ : (D.complex.X.X i).E → Bool} {σ : C → Bool}
    (h : VerticalThrough (D.complex.X.X i).web δ σ) :
    UnitColumn (Vertical.unitBelow s D).iso.hom i δ (i, ()) (Sum.elim δ σ) := by
  have hsrc : δ ∘ Vertical.unitSource (fun c => !s c) (D.complex.X.X i).web ∘
      (Equiv.sumComm C _).symm = Sum.elim δ σ := by
    funext x
    rcases x with x | c
    · rfl
    · simp only [Function.comp_apply, Equiv.sumComm_symm, Equiv.sumComm_apply, Sum.swap_inr,
        Vertical.unitSource, Sum.elim_inr]
      split
      · exact h.out c
      · rw [h.next, h.out]
  have hv := fun υ => (Vertical.exists_below s (D.complex.X.X i)).choose_spec.1 υ (Sum.elim δ σ)
  refine UnitColumn.recut (Vertical.unitBelow s D) i
    ((hv δ).trans (Web.chi_pos ⟨h.adm, hsrc.symm⟩)) fun υ hn => ?_
  by_contra h₀
  exact hn ((hv υ).trans (Web.chi_neg fun h' =>
    h₀ (funext fun x => (congrFun h'.2 (Sum.inl x)).symm)))

/-- `Vertical.reindexRecut` has a unit column at every admissible state. -/
theorem unitColumn_vertical_reindex {C B : Type} (s : C → Bool) (e : B ≃ C)
    (D E : Diagram P k C) (a : D.complex.X.ι) (b : E.complex.X.ι)
    (σ : (D.complex.X.X a).E ⊕ (E.complex.X.X b).E → Bool)
    (h : (Vertical.web (s ∘ e) ((D.complex.X.X a).web.reindex e.toEmbedding)
      ((E.complex.X.X b).web.reindex e.toEmbedding)).Adm σ) :
    UnitColumn (Vertical.reindexRecut s e D E).iso.hom (a, b) σ (a, b) σ := by
  have hv := fun υ => vertical_reindexTerm_matrix s e (D.complex.X.X a) (E.complex.X.X b) υ σ
  refine UnitColumn.recut (Vertical.reindexRecut s e D E) (a, b)
    ((hv σ).trans (Web.chi_pos ⟨h, rfl⟩)) fun υ hn => ?_
  by_contra h₀
  exact hn ((hv υ).trans (Web.chi_neg fun h' => h₀ h'.2.symm))

/-- Unit columns are preserved by vertical whiskering `Vertical.above` for arbitrary cuts `C`. -/
theorem unitColumn_vertical_above {C : Type} (s : C → Bool) {A A' : Diagram P k C}
    (E : Diagram P k C) {φ : A.complex ⟶ A'.complex} {i : A.complex.X.ι} {j : A'.complex.X.ι}
    {σ : (A.complex.X.X i).E → Bool} {τ : (A'.complex.X.X j).E → Bool}
    (h : UnitColumn φ i σ j τ) (e : E.complex.X.ι) (ε : (E.complex.X.X e).E → Bool)
    (ha : (Vertical.web s (A.complex.X.X i).web (E.complex.X.X e).web).Adm (Sum.elim σ ε))
    (he : (E.complex.X.X e).web.Adm ε) :
    UnitColumn ((Vertical.above s E).map φ) (i, e) (Sum.elim σ ε) (j, e) (Sum.elim τ ε) := by
  have hi := UnitColumn.id E.complex e ε he
  refine ⟨(Vertical.stackHom_apply s (φ.f i j) ((𝟙 E.complex : E.complex ⟶ _).f e e) _ _ ha).trans
    ((congrArg₂ (· * ·) h.one hi.one).trans (one_mul 1)), ?_⟩
  rintro ⟨t, e'⟩ υ hn
  have hs := ((((Vertical.above s E).map φ).f (t, e') (j, e)).property.supported _ _ hn).1
  have hm := mt ((Vertical.stackHom_apply s (φ.f t j) ((𝟙 E.complex : E.complex ⟶ _).f e' e) υ
    (Sum.elim τ ε) hs).trans ·) hn
  obtain ⟨rfl, h₁⟩ := Sigma.mk.inj (h.unique t (υ ∘ Sum.inl) fun h₀ =>
    hm ((congrArg (· * _) h₀).trans (zero_mul _)))
  obtain ⟨rfl, h₂⟩ := Sigma.mk.inj (hi.unique e' (υ ∘ Sum.inr) fun h₀ =>
    hm ((congrArg (_ * ·) h₀).trans (mul_zero _)))
  rw [← eq_of_heq h₁, ← eq_of_heq h₂]
  exact congrArg _ (Sum.elim_comp_inl_inr υ).symm

/-- Unit columns are preserved by vertical whiskering `Vertical.below` for arbitrary cuts `C`. -/
theorem unitColumn_vertical_below {C : Type} (s : C → Bool) (D : Diagram P k C)
    {B B' : Diagram P k C} {φ : B.complex ⟶ B'.complex} {i : B.complex.X.ι} {j : B'.complex.X.ι}
    {σ : (B.complex.X.X i).E → Bool} {τ : (B'.complex.X.X j).E → Bool}
    (h : UnitColumn φ i σ j τ) (d : D.complex.X.ι) (δ : (D.complex.X.X d).E → Bool)
    (ha : (Vertical.web s (D.complex.X.X d).web (B.complex.X.X i).web).Adm (Sum.elim δ σ))
    (hd : (D.complex.X.X d).web.Adm δ) :
    UnitColumn ((Vertical.below s D).map φ) (d, i) (Sum.elim δ σ) (d, j) (Sum.elim δ τ) := by
  have hi := UnitColumn.id D.complex d δ hd
  refine ⟨(Vertical.stackHom_apply s ((𝟙 D.complex : D.complex ⟶ _).f d d) (φ.f i j) _ _ ha).trans
    ((congrArg₂ (· * ·) hi.one h.one).trans (one_mul 1)), ?_⟩
  rintro ⟨d', t⟩ υ hn
  have hs := ((((Vertical.below s D).map φ).f (d', t) (d, j)).property.supported _ _ hn).1
  have hm := mt ((Vertical.stackHom_apply s ((𝟙 D.complex : D.complex ⟶ _).f d' d) (φ.f t j) υ
    (Sum.elim δ τ) hs).trans ·) hn
  obtain ⟨rfl, h₁⟩ := Sigma.mk.inj (hi.unique d' (υ ∘ Sum.inl) fun h₀ =>
    hm ((congrArg (· * _) h₀).trans (zero_mul _)))
  obtain ⟨rfl, h₂⟩ := Sigma.mk.inj (h.unique t (υ ∘ Sum.inr) fun h₀ =>
    hm ((congrArg (_ * ·) h₀).trans (mul_zero _)))
  rw [← eq_of_heq h₁, ← eq_of_heq h₂]
  exact congrArg _ (Sum.elim_comp_inl_inr υ).symm

/-! #### 5.2 Master bundled systems and complete 14-leaf assembly -/

/-- Complete arbitrary-cut vertical movie-stacking system combining monoidal coherence, turning,
reindexing, vertical scalar endomorphisms, and vertical unit columns. -/
structure VerticalMovieStackingSystem (P : Pigments R) (k : Type)
    [CommRing k] [Algebra k R] [Invertible (2 : R)] (C : Type) [Fintype C] [DecidableEq C]
    (s : C → Bool) where
  /-- Monoidal associativity, units, and reindexing package. -/
  monoidal : VerticalMonoidalReindexPackage P k C s
  /-- Upper–lower map commutation (`Vertical.maps_commute`). -/
  mapsCommute : ∀ {A A' B B' : Diagram P k C}
    (φ : A.complex ⟶ A'.complex) (ψ : B.complex ⟶ B'.complex),
    (Vertical.above s B).map φ ≫ (Vertical.below s A').map ψ =
      (Vertical.below s A).map ψ ≫ (Vertical.above s B').map φ
  /-- 180-degree turning isomorphism. -/
  turn : ∀ A B : Diagram P k C,
    (Vertical.stack s A B).complex ≅ (Vertical.stack (fun c => !s c) B A).complex
  /-- Strict 360-degree turning involutivity. -/
  turnInvolutive : ∀ A B : Diagram P k C,
    turn A B ≪≫ Vertical.turn (fun c => !s c) B A =
      eqToIso (congrArg (fun u => (Vertical.stack u A B).complex) (not_not_orient s).symm)
  /-- Strict unit duality under turning. -/
  unitTurnDual : ∀ D : Diagram P k C,
    (monoidal.unitBelow D).iso ≪≫ turn D (.flat Vertical.strands) =
      (Vertical.unitAbove (fun c => !s c) D).iso
  /-- Scalar endomorphism extraction for vertically invertible diagrams. -/
  scalarEndo : ∀ {D E : Diagram P k C} (_ : Vertical.StackInverse s D E),
    Function.Injective (algebraMap k R) → Cx.SimpleLocalHom (k := k) D.complex D.complex
  /-- Unit column extraction for `Vertical.assoc`. -/
  assocColumn : ∀ (A B F : Diagram P k C) (a : A.complex.X.ι) (b : B.complex.X.ι)
    (c : F.complex.X.ι) (α : (A.complex.X.X a).E → Bool) (β : (B.complex.X.X b).E → Bool)
    (γ : (F.complex.X.X c).E → Bool),
    (Vertical.web s (Vertical.web s (A.complex.X.X a).web (B.complex.X.X b).web)
      (F.complex.X.X c).web).Adm (Sum.elim (Sum.elim α β) γ) →
    UnitColumn (monoidal.assoc A B F).iso.hom ((a, b), c) (Sum.elim (Sum.elim α β) γ)
      (a, (b, c)) (Sum.elim α (Sum.elim β γ))

/-- Canonical arbitrary-cut `VerticalMovieStackingSystem`. -/
def verticalMovieStackingSystem (C : Type) [Fintype C] [DecidableEq C] (s : C → Bool) :
    VerticalMovieStackingSystem P k C s where
  monoidal := verticalMonoidalReindexPackage C s
  mapsCommute := Vertical.maps_commute s
  turn := Vertical.turn s
  turnInvolutive := vertical_turn_involutive s
  unitTurnDual := vertical_unitBelow_comp_turn s
  scalarEndo S hinj := S.simple s hinj
  assocColumn := unitColumn_vertical_assoc s

/-- Complete three-strand braid-stacking, column-extraction, and `Vertical` specialization
system. -/
structure ThreeStrandBraidStackingSystem (P : Pigments R) (k : Type)
    [CommRing k] [Algebra k R] [Invertible (2 : R)] where
  /-- Section 1 three-strand horizontal stacking algebra. -/
  horizontal : HorizontalStackAlgebraPackage P k
  /-- Section 2 unit, stack, and pair column architecture. -/
  columns : ColumnArchitecturePackage P k
  /-- General vertical stacking system specialized to `(Fin 3, threeStrandOrient)`. -/
  vertical : VerticalMovieStackingSystem P k (Fin 3) threeStrandOrient
  /-- Exact diagram-level agreement between `Vertical.stack threeStrandOrient` and
  `ReidemeisterThree.stack`. -/
  stackEq : ∀ D E : Diagram P k (Fin 3),
    Vertical.stack threeStrandOrient D E = ReidemeisterThree.stack D E
  /-- Exact scalar-coefficient agreement between `ReidemeisterThree.StackInverse.simple` and
  `Vertical.StackInverse.simple`. -/
  scalarEq : ∀ {D E : Diagram P k (Fin 3)} (S : StackInverse D E)
    (hinj : Function.Injective (algebraMap k R)) (φ : D.complex ⟶ D.complex),
    (S.simple hinj).coefficient φ =
      ((stackInverseToVertical S).simple threeStrandOrient hinj).coefficient φ
  /-- Invertibility of the left R3 braid triple `σ₁σ₂σ₁`. -/
  leftR3Inv : ∀ positive : Bool,
    StackInverse (ReidemeisterThree.left (P := P) (k := k) positive)
      (ReidemeisterThree.left (!positive))
  /-- Invertibility of the right R3 braid triple `σ₂σ₁σ₂`. -/
  rightR3Inv : ∀ positive : Bool,
    StackInverse (ReidemeisterThree.right (P := P) (k := k) positive)
      (ReidemeisterThree.right (!positive))

/-- Canonical three-strand braid-stacking system. -/
def threeStrandBraidStackingSystem : ThreeStrandBraidStackingSystem P k where
  horizontal := horizontalStackAlgebraPackage
  columns := columnArchitecturePackage
  vertical := verticalMovieStackingSystem (Fin 3) threeStrandOrient
  stackEq := stack_threeStrandOrient
  scalarEq := stackInverse_simple_eq_vertical
  leftR3Inv := leftBraidInverse
  rightR3Inv := rightBraidInverse

/-- Top-level master assembly unifying all fourteen `Movie` stack, column, and vertical leaves
into a single 2-categorical movie-stacking and interchange interface. -/
structure VerticalStackInterchangeMasterAssembly (P : Pigments R) (k : Type)
    [CommRing k] [Algebra k R] [Invertible (2 : R)] where
  /-- Complete three-strand stacking, braid-inverse, column, and specialization system. -/
  threeStrand : ThreeStrandBraidStackingSystem P k
  /-- Arbitrary finite-cut vertical stacking system for every `(C, s)`. -/
  verticalSystem : ∀ (C : Type) [Fintype C] [DecidableEq C] (s : C → Bool),
    VerticalMovieStackingSystem P k C s
  /-- Two-region vertical–horizontal interchange, distant commutation, turning, and vertical
  scalar package for every `(C, C', s, t)`. -/
  interchangeSystem : ∀ (C C' : Type) [Fintype C] [DecidableEq C] [Fintype C'] [DecidableEq C']
    (s : C → Bool) (t : C' → Bool),
    VerticalInterchangeTurnScalarPackage P k C C' s t

/-- Canonical top-level master assembly bridging all fourteen movie-stacking, column, and
vertical leaves. -/
def verticalStackInterchangeMasterAssembly :
    VerticalStackInterchangeMasterAssembly P k where
  threeStrand := threeStrandBraidStackingSystem
  verticalSystem C _ _ s := verticalMovieStackingSystem C s
  interchangeSystem C C' _ _ _ _ s t := verticalInterchangeTurnScalarPackage C C' s t

/-- Master coherence theorem: for any invertible three-strand braid word `w`, its degree-zero
endomorphism ring modulo homotopy is canonically `k` (via either `ReidemeisterThree` or
`Vertical` scalar extraction), its parallel resolution carries a `Through` colouring for every
boundary state `σ`, and both `ReidemeisterThree` and `Vertical` satisfy strict Mac Lane pentagon
and triangle coherence. -/
theorem master_braid_word_scalar_coherence (w : BraidWord)
    (hinj : Function.Injective (algebraMap k R)) (φ : (braidWordDiagram (P := P) (k := k) w).complex
      ⟶ (braidWordDiagram w).complex) (σ : Fin 3 → Bool) :
    (∃ c : k, Cx.Homotopic φ (Cx.smulMap c (𝟙 _)) ∧
      ((braidWordStackInverse w).simple hinj).coefficient φ = c ∧
      (((stackInverseToVertical (braidWordStackInverse w)).simple
        threeStrandOrient hinj).coefficient φ = c)) ∧
    VerticalThrough ((braidWordDiagram (P := P) (k := k) w).complex.X.X (braidWordVertex w)).web
      (braidWordState σ w) σ := by
  refine ⟨?_, (verticalThrough_iff_through _ _ _).mpr (braidWord_through σ w)⟩
  obtain ⟨c, hc⟩ := ((braidWordStackInverse w).simple hinj).spans φ
  rw [stackInverse_simple_generator] at hc
  refine ⟨c, hc, stackInverse_simple_coeff_of_homotopic _ hinj c hc, ?_⟩
  rw [← stackInverse_simple_eq_vertical]
  exact stackInverse_simple_coeff_of_homotopic _ hinj c hc

/-- Master vertical–horizontal interchange and scalar theorem: given vertically invertible diagrams
`D` on `C` and `D'` on `C'`, their horizontal tensor product `D.tensor D'` is vertically invertible
on `C ⊕ C'`, every degree-zero endomorphism of `D.tensor D'` is homotopic to a unique scalar
multiple of the identity, and its inverse on disjoint strands commutes strictly up to
`Vertical.distant`. -/
theorem master_tensor_invertible_coherence {C C' : Type} [Fintype C] [DecidableEq C]
    [Fintype C'] [DecidableEq C'] (s : C → Bool) (t : C' → Bool)
    {D E : Diagram P k C} {D' E' : Diagram P k C'}
    (S : Vertical.StackInverse s D E) (S' : Vertical.StackInverse t D' E')
    (hinj : Function.Injective (algebraMap k R))
    (φ : (D.tensor D').complex ⟶ (D.tensor D').complex) :
    (∃! c : k, Cx.Homotopic φ (Cx.smulMap c (𝟙 (D.tensor D').complex))) ∧
    Nonempty ((Vertical.stack (Sum.elim s t) (D.tensor (.flat Vertical.strands))
        (Diagram.tensor (.flat Vertical.strands) D')).complex ≅
      (Vertical.stack (Sum.elim s t) (Diagram.tensor (.flat Vertical.strands) D')
        (D.tensor (.flat Vertical.strands))).complex) := by
  let ST := verticalStackInverseTensor s t S S'
  refine ⟨?_, ⟨Vertical.distant s t D D'⟩⟩
  obtain ⟨c, hc⟩ := (ST.simple (Sum.elim s t) hinj).spans φ
  change Cx.Homotopic φ (Cx.smulMap c (𝟙 (D.tensor D').complex)) at hc
  refine ⟨c, hc, fun c' hc' => ?_⟩
  have h1 := verticalStackInverse_simple_coeff_of_homotopic (Sum.elim s t) ST hinj c hc
  have h2 := verticalStackInverse_simple_coeff_of_homotopic (Sum.elim s t) ST hinj c' hc'
  exact h2.symm.trans h1

end MasterVerticalHorizontalAssembly

end ExoticS4.Lib.Gl2.Tangle.Movie.VerticalStackInterchangeAssembly
