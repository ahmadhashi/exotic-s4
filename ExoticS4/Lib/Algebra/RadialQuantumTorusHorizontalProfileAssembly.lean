/-
Unified pure-algebra assembly bridging the radial winding lattice, radial quantum torus,
lattice third cohomology, radial associators, offset functionals, torus intersection numbers,
horizontal pole removal, length-zero reduction, profile algebra kernels and Galois-equivariant
base change, DVR torsion-free residue fibers, pole rescaling, valuation scales, rescaled
polynomial relations, and reciprocal polynomial points.
-/
module

public import ExoticS4.Lib.Algebra.RadialLambda
public import ExoticS4.Lib.Algebra.RadialQuantumTorus
public import ExoticS4.Lib.Algebra.LatticeThirdCohomology
public import ExoticS4.Lib.Algebra.RadialAssociator
public import ExoticS4.Lib.Algebra.OffsetFunctional
public import ExoticS4.Lib.Algebra.HorizontalPoles
public import ExoticS4.Lib.Algebra.HorizontalLengthZero
public import ExoticS4.Lib.Algebra.ProfileKernel
public import ExoticS4.Lib.Algebra.ProfileBaseChange
public import ExoticS4.Lib.Algebra.ResidueFiberTorsionFree
public import ExoticS4.Lib.Algebra.PoleRescaling
public import ExoticS4.Lib.Algebra.RescaledRelations
public import ExoticS4.Lib.Algebra.ReciprocalPoint
public import ExoticS4.Lib.Algebra.ValuationScale
public import ExoticS4.Lib.Algebra.TorusIntersection

/-!
# Radial Quantum Torus, Horizontal Profile, and Pole-Rescaling Assembly

This module unifies fifteen pure-algebra leaf modules in `ExoticS4.Lib.Algebra` into five
cohesive, deeply bridged algebraic packages and top-level master theorems:

1. **`RadialLatticePairingPackage`** (`RadialLambda`, `RadialQuantumTorus`,
   `LatticeThirdCohomology`, `OffsetFunctional`, `TorusIntersection`):
   * Identifies the three determinant/intersection pairings on `ℤ²` (`RadialLambda.detPair`,
     `OffsetFunctional.det`, `TorusIntersection.pairing`) and proves `2 * latticeForm u v =
     detPair u v` on the radial lattice `Λ = {(d, n) ∈ ℤ² : d ≡ n (mod 2)}`.
   * Proves `radialLatticeEquiv : Λ ≃+ ℤ × ℤ` intertwines `(basisVec₁, basisVec₂)` with the
     standard basis, transports `latticeForm` to `-detPair`, upgrades `radical_eq_bot` to full
     unimodularity `Λ ≃ₗ[ℤ] (Λ →ₗ[ℤ] ℤ)`, constructs a `Module.Basis (Fin 2) ℤ Λ`, and builds
     the symplectic `SL(2, ℤ)` action preserving `latticeForm`.
   * Bridges `OffsetFunctional` and `TorusIntersection` with `Λ`: exact kernel characterization
     on `2ℤ² ⊆ Λ`, range of `latticeForm` on primitive even axes, and exact half-pairing
     identification of the two-intersection count `2 |(m₁ + m₂) b₁ - m₁ b|` and its shift law.

2. **`RadialQuantumTorusAssociatorPackage`** (`RadialLambda`, `RadialQuantumTorus`,
   `LatticeThirdCohomology`, `RadialAssociator`):
   * Develops the structural theory of `RadialTorus R u := QuantumTorus R Λ u latticeForm`:
     quasi-commutation by `u ^ detPair a b`, base-change functoriality, equivalence with the
     standard `ℤ²` quantum torus via `radialLatticeEquiv`, the `SL(2, ℤ)`-automorphism group
     action, untwisting characterization (`u = 1`), and explicit center characterization
     (`Subalgebra.center = ⊥` when `u ^ 2` has no nontrivial torsion on `R`).
   * Bridges quantum-torus factor sets and `LatticeThirdCohomology` / `RadialAssociator`: proves
     `IsMultTwoCocycle α ↔ multCoboundary₂ α = 1`, exactness of `Z² → C² → Z³ → 1` (`H³(Λ, kˣ)
     = 0`), functoriality of `AssocCocycle`, bicharacter properties of `commPairing`, and the
     complete classification of symmetric 2-cocycles on `ℤ²` and `Λ` (every multiplicative
     2-cocycle on `Λ` is a 1-coboundary iff its commutator on `(basisVec₁, basisVec₂)` is `1`).

3. **`HorizontalFiltrationPolePackage`** (`HorizontalPoles`, `HorizontalLengthZero`):
   * Develops connection calculus (`horizontalSubmodule`, restriction, quotient, product, affine
     space structure, uniqueness of localized connections) and proves multi-step iterated pole
     removal along localization chains, yielding `horizontalSubmodule D δ ≃ₗ[R] horizontalSubmodule
     D δ'`.
   * Bridges `IsExhaustiveFiltration`, `IsIncreasingGenerator`, pole removal, and
     `HorizontalLengthZero`: filtration pullbacks/shifts, products of increasing generators, and
     length-zero reduction when positive-length quotients embed into increasing generators or
     localized lattices with pole-removal regularity.

4. **`HorizontalProfileResiduePackage`** (`ProfileKernel`, `ProfileBaseChange`,
   `ResidueFiberTorsionFree`, `HorizontalPoles`, `HorizontalLengthZero`):
   * Proves functoriality, injectivity, `evalEquiv`/`collision` compatibility, and tensor
     base-change equivalence `K ⊗[V] ProfileAlgebra V σ ≃ₐ[K] ProfileAlgebra K σ` for
     `ProfileAlgebra.baseChange`.
   * Proves group-action functoriality and coordinate-invariance for
     `ProfileBaseChange.galoisAction`, unifies `ProfileKernel` with `HorizontalLengthZero` and
     `ProfileBaseChange` (sign-idempotent basis of rank `2 ^ |σ|` for length-zero horizontal
     classes and Galois-equivariant base change), and lifts pole removal to
     `A ⊗[k] ProfileAlgebra k σ`.
   * Bridges `ResidueFiberTorsionFree` with `HorizontalPoles` and `ProfileBaseChange`: exactness
     of the residue sequence restricts to horizontal kernels `ker δ`, identifies the fraction
     field `K₀` of a DVR `V` with `Localization.Away π`, proves `ker δ_H ≃ ker δ_{K₀ ⊗ H}` under
     DVR pole removal at `π`, and proves uniqueness of integral sign-idempotent representatives.

5. **`ValuationPoleReciprocalPackage`** (`PoleRescaling`, `RescaledRelations`, `ReciprocalPoint`,
   `ValuationScale`, `ResidueFiberTorsionFree`, `ProfileKernel`, `ProfileBaseChange`):
   * Proves canonicity, proof-irrelevance, linearity, degree bounds, and strict positivity of
     `natDegree` for `normalized`, `reduced`, `reducedValue`, and `reciprocal`, plus uniqueness
     and pin specialization of reciprocal points.
   * Unifies `ValuationScale` with `PoleRescaling`, `RescaledRelations`, and `ReciprocalPoint`
     into the complete end-to-end existence theorem for a nonconstant polynomial reciprocal point
     hitting the prescribed pin at `U = 0` and preserving all original polynomial relations.
   * Connects pole rescaling to DVR uniformizers (`ResidueFiberTorsionFree`) and proves rigidity
     of reciprocal points on `ProfileAlgebra` (necessarily constant sign evaluations, annihilated
     by all derivations).

6. **Master Cross-Pillar Theorems and Grand Unification**:
   * Packages all five pillars into `RadialQuantumTorusHorizontalProfileMasterBundle` and proves
     the grand-unification theorem combining all fifteen leaves.
-/

@[expose] public noncomputable section

namespace ExoticS4.Lib.Algebra.RadialQuantumTorusHorizontalProfileAssembly

open TensorProduct Pointwise
open ExoticS4.RadialLambda
open ExoticS4.RadialQuantumTorus
open ExoticS4.LatticeThirdCohomology
open ExoticS4.RadialAssociator
open ExoticS4.OffsetFunctional
open ExoticS4.HorizontalPoles
open ExoticS4.HorizontalLengthZero
open ExoticS4.SignIdempotents
open ExoticS4.SignIdempotents.ProfileAlgebra
open ExoticS4.ProfileKernel
open ExoticS4.ProfileBaseChange
open ExoticS4.ResidueFiberTorsionFree
open ExoticS4.PoleRescaling
open ExoticS4.TorusIntersection

/-!
## Section 1: Unified Radial Lattice, Determinant Pairing, Offset Functional,
and Torus Intersection
-/

section RadialLatticePairing

/-- Abbreviation for the radial grading lattice `Λ = {(d, n) ∈ ℤ² : d ≡ n (mod 2)}`. -/
abbrev RadialLat : AddSubgroup (ℤ × ℤ) := radialLatticeAddSubgroup

/-! ### 1.1 Exact identification of the three determinant/intersection pairings on `ℤ²` -/

/-- `RadialLambda.detPair` agrees identically with `OffsetFunctional.det`. -/
theorem detPair_eq_offsetDet : detPair = OffsetFunctional.det :=
  funext fun _ => funext fun _ => rfl

/-- `RadialLambda.detPair` agrees identically with `TorusIntersection.pairing`. -/
theorem detPair_eq_torusPairing : detPair = TorusIntersection.pairing :=
  funext fun _ => funext fun _ => rfl

/-- `OffsetFunctional.det` agrees identically with `TorusIntersection.pairing`. -/
theorem offsetDet_eq_torusPairing : OffsetFunctional.det = TorusIntersection.pairing :=
  funext fun _ => funext fun _ => rfl

/-- Skew-symmetry of `detPair`. -/
theorem detPair_skew (u v : ℤ × ℤ) : detPair u v = -detPair v u := by
  simp only [detPair]; ring

/-- Diagonal vanishing of `detPair`. -/
theorem detPair_self (u : ℤ × ℤ) : detPair u u = 0 := by
  simp only [detPair]; ring

/-- Left additivity of `detPair`. -/
theorem detPair_add_left (u₁ u₂ v : ℤ × ℤ) :
    detPair (u₁ + u₂) v = detPair u₁ v + detPair u₂ v := by
  simp only [detPair, Prod.fst_add, Prod.snd_add]; ring

/-- Right additivity of `detPair`. -/
theorem detPair_add_right (u v₁ v₂ : ℤ × ℤ) :
    detPair u (v₁ + v₂) = detPair u v₁ + detPair u v₂ := by
  simp only [detPair, Prod.fst_add, Prod.snd_add]; ring

/-- Left scaling of `detPair`. -/
theorem detPair_smul_left (c : ℤ) (u v : ℤ × ℤ) :
    detPair (c • u) v = c * detPair u v := by
  simp only [detPair, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring

/-- Right scaling of `detPair`. -/
theorem detPair_smul_right (c : ℤ) (u v : ℤ × ℤ) :
    detPair u (c • v) = c * detPair u v := by
  simp only [detPair, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring

/-- On the radial lattice `Λ`, twice `latticeForm` recovers `detPair`. -/
theorem two_mul_latticeForm_eq_detPair (u v : ↥RadialLat) :
    2 * latticeForm u v = detPair u.val v.val := by
  rw [latticeForm_apply]
  obtain ⟨k, hk⟩ := detPair_even u.property v.property
  omega

/-- On `Λ`, twice `latticeForm` recovers `OffsetFunctional.det`. -/
theorem two_mul_latticeForm_eq_offsetDet (u v : ↥RadialLat) :
    2 * latticeForm u v = OffsetFunctional.det u.val v.val := by
  rw [← detPair_eq_offsetDet]
  exact two_mul_latticeForm_eq_detPair u v

/-- On `Λ`, twice `latticeForm` recovers `TorusIntersection.pairing`. -/
theorem two_mul_latticeForm_eq_torusPairing (u v : ↥RadialLat) :
    2 * latticeForm u v = TorusIntersection.pairing u.val v.val := by
  rw [← detPair_eq_torusPairing]
  exact two_mul_latticeForm_eq_detPair u v

/-- The standard alternating bilinear form on `ℤ × ℤ` given by `detPair`. -/
def stdDetForm : LinearMap.BilinForm ℤ (ℤ × ℤ) :=
  LinearMap.mk₂ ℤ detPair detPair_add_left
    (fun c u v => by simpa [smul_eq_mul] using detPair_smul_left c u v)
    detPair_add_right
    (fun c u v => by simpa [smul_eq_mul] using detPair_smul_right c u v)

/-- Evaluation of `stdDetForm` on pairs. -/
@[simp]
theorem stdDetForm_apply (u v : ℤ × ℤ) : stdDetForm u v = detPair u v := rfl

/-- `stdDetForm` is alternating. -/
theorem stdDetForm_isAlt : stdDetForm.IsAlt := fun u => detPair_self u

/-- `stdDetForm` is skew-symmetric. -/
theorem stdDetForm_skew (u v : ℤ × ℤ) : stdDetForm u v = -stdDetForm v u :=
  detPair_skew u v

/-- `latticeForm` is skew-symmetric. -/
theorem latticeForm_skew (u v : ↥RadialLat) : latticeForm u v = -latticeForm v u :=
  (latticeForm_isAlt.neg_eq v u).symm

/-! ### 1.2 Explicit basis, `radialLatticeEquiv` transport, unimodularity, and `SL(2, ℤ)` action -/

/-- `radialLatticeEquiv` sends `basisVec₁ = (1, 1)` to `(1, 0)`. -/
@[simp]
theorem radialLatticeEquiv_basisVec₁ : radialLatticeEquiv basisVec₁ = (1, 0) := by
  ext <;> simp [radialLatticeEquiv, basisVec₁]

/-- `radialLatticeEquiv` sends `basisVec₂ = (1, -1)` to `(0, 1)`. -/
@[simp]
theorem radialLatticeEquiv_basisVec₂ : radialLatticeEquiv basisVec₂ = (0, 1) := by
  ext <;> simp [radialLatticeEquiv, basisVec₂]

/-- Inverse image of `(1, 0)` under `radialLatticeEquiv` is `basisVec₁`. -/
@[simp]
theorem radialLatticeEquiv_symm_e₁ : radialLatticeEquiv.symm (1, 0) = basisVec₁ := by
  apply radialLatticeEquiv.injective
  simp

/-- Inverse image of `(0, 1)` under `radialLatticeEquiv` is `basisVec₂`. -/
@[simp]
theorem radialLatticeEquiv_symm_e₂ : radialLatticeEquiv.symm (0, 1) = basisVec₂ := by
  apply radialLatticeEquiv.injective
  simp

/-- Every `radialLatticeEquiv.symm (a, b)` is the `ℤ`-linear combination
`a • basisVec₁ + b • basisVec₂`. -/
theorem radialLatticeEquiv_symm_eq_linearComb (p : ℤ × ℤ) :
    radialLatticeEquiv.symm p = p.1 • basisVec₁ + p.2 • basisVec₂ := by
  ext <;> simp [radialLatticeEquiv, basisVec₁, basisVec₂, sub_eq_add_neg]

/-- Every element `u ∈ Λ` decomposes uniquely in the basis `(basisVec₁, basisVec₂)` with
coordinates given by `radialLatticeEquiv u`. -/
theorem radialLattice_decomp (u : ↥RadialLat) :
    u = (radialLatticeEquiv u).1 • basisVec₁ + (radialLatticeEquiv u).2 • basisVec₂ := by
  conv_lhs => rw [← radialLatticeEquiv.symm_apply_apply u]
  exact radialLatticeEquiv_symm_eq_linearComb (radialLatticeEquiv u)

/-- Upgrade `radialLatticeEquiv : Λ ≃+ ℤ × ℤ` to a `ℤ`-linear equivalence. -/
def radialLatticeLinearEquiv : ↥RadialLat ≃ₗ[ℤ] ℤ × ℤ :=
  radialLatticeEquiv.toIntLinearEquiv

/-- Explicit `ℤ`-module basis of `Λ` indexed by `Fin 2`, sending `0 ↦ basisVec₁` and
`1 ↦ basisVec₂`. -/
def radialLatticeBasis : Module.Basis (Fin 2) ℤ ↥RadialLat :=
  ((Module.Basis.prod (Module.Basis.singleton Unit ℤ) (Module.Basis.singleton Unit ℤ)).reindex
    { toFun := Sum.elim (fun _ => (0 : Fin 2)) (fun _ => (1 : Fin 2))
      invFun := fun i => if i = 0 then Sum.inl () else Sum.inr ()
      left_inv := by rintro (⟨⟩ | ⟨⟩) <;> rfl
      right_inv := by intro i; fin_cases i <;> rfl }).map radialLatticeLinearEquiv.symm

/-- The `0`-th basis vector of `radialLatticeBasis` is `basisVec₁ = (1, 1)`. -/
@[simp]
theorem radialLatticeBasis_zero : radialLatticeBasis 0 = basisVec₁ := by
  apply radialLatticeEquiv.injective
  ext <;> simp [radialLatticeBasis, radialLatticeLinearEquiv]

/-- The `1`-st basis vector of `radialLatticeBasis` is `basisVec₂ = (1, -1)`. -/
@[simp]
theorem radialLatticeBasis_one : radialLatticeBasis 1 = basisVec₂ := by
  apply radialLatticeEquiv.injective
  ext <;> simp [radialLatticeBasis, radialLatticeLinearEquiv]

/-- Transport of `latticeForm` along `radialLatticeEquiv.symm`:
`latticeForm (radialLatticeEquiv.symm p) (radialLatticeEquiv.symm q) = -detPair p q`. -/
theorem latticeForm_radialLatticeEquiv_symm (p q : ℤ × ℤ) :
    latticeForm (radialLatticeEquiv.symm p) (radialLatticeEquiv.symm q) = -detPair p q := by
  have h2 : 2 * latticeForm (radialLatticeEquiv.symm p) (radialLatticeEquiv.symm q) =
      2 * (-detPair p q) := by
    rw [two_mul_latticeForm_eq_detPair]
    change detPair (p.1 + p.2, p.1 - p.2) (q.1 + q.2, q.1 - q.2) = 2 * -detPair p q
    simp only [detPair]
    ring
  omega

/-- Expressing `latticeForm u v` via `radialLatticeEquiv` and `detPair`. -/
theorem latticeForm_eq_neg_detPair_equiv (u v : ↥RadialLat) :
    latticeForm u v = -detPair (radialLatticeEquiv u) (radialLatticeEquiv v) := by
  have h := latticeForm_radialLatticeEquiv_symm (radialLatticeEquiv u) (radialLatticeEquiv v)
  simpa using h

/-- Explicit pairing formulas against the two basis vectors of `Λ`. -/
theorem latticeForm_basisVec₁_right (u : ↥RadialLat) :
    latticeForm u basisVec₁ = (radialLatticeEquiv u).2 := by
  rw [latticeForm_eq_neg_detPair_equiv, radialLatticeEquiv_basisVec₁]
  simp [detPair]

/-- Pairing on the right with `basisVec₂` extracts `-((radialLatticeEquiv u).1)`. -/
theorem latticeForm_basisVec₂_right (u : ↥RadialLat) :
    latticeForm u basisVec₂ = -(radialLatticeEquiv u).1 := by
  rw [latticeForm_eq_neg_detPair_equiv, radialLatticeEquiv_basisVec₂]
  simp [detPair]

/-- Pairing on the left with `basisVec₁` extracts `-((radialLatticeEquiv v).2)`. -/
theorem latticeForm_basisVec₁_left (v : ↥RadialLat) :
    latticeForm basisVec₁ v = -(radialLatticeEquiv v).2 := by
  rw [latticeForm_skew, latticeForm_basisVec₁_right]

/-- Pairing on the left with `basisVec₂` extracts `(radialLatticeEquiv v).1`. -/
theorem latticeForm_basisVec₂_left (v : ↥RadialLat) :
    latticeForm basisVec₂ v = (radialLatticeEquiv v).1 := by
  rw [latticeForm_skew, latticeForm_basisVec₂_right, neg_neg]

/-- **Unimodularity of `latticeForm`**: upgrading `RadialQuantumTorus.radical_eq_bot` from mere
injectivity to a full `ℤ`-linear equivalence `Λ ≃ₗ[ℤ] (Λ →ₗ[ℤ] ℤ)`. -/
def latticeFormUnimodular : ↥RadialLat ≃ₗ[ℤ] (↥RadialLat →ₗ[ℤ] ℤ) :=
  LinearEquiv.ofBijective latticeForm
    ⟨by
      rw [← LinearMap.ker_eq_bot]
      ext u
      have hrad := radical_eq_bot
      have hmem : u ∈ (LinearMap.ker latticeForm).toAddSubgroup ↔
          u ∈ (⊥ : AddSubgroup ↥RadialLat) :=
        by rw [hrad]
      simpa using hmem,
    by
      intro f
      refine ⟨f basisVec₁ • basisVec₂ - f basisVec₂ • basisVec₁, ?_⟩
      apply radialLatticeBasis.ext
      intro i
      fin_cases i
      · simp only [Fin.zero_eta, radialLatticeBasis_zero, map_sub, map_zsmul, LinearMap.sub_apply,
          LinearMap.smul_apply, smul_eq_mul, latticeForm_isAlt.self_eq_zero,
          latticeForm_skew basisVec₂ basisVec₁, latticeForm_basis]
        ring
      · simp only [Fin.mk_one, radialLatticeBasis_one, map_sub, map_zsmul, LinearMap.sub_apply,
          LinearMap.smul_apply, smul_eq_mul, latticeForm_isAlt.self_eq_zero, latticeForm_basis]
        ring⟩

/-- Evaluation of `latticeFormUnimodular` agrees with `latticeForm`. -/
@[simp]
theorem latticeFormUnimodular_apply (u v : ↥RadialLat) :
    latticeFormUnimodular u v = latticeForm u v := rfl

/-- Explicit inverse formula for `latticeFormUnimodular`. -/
theorem latticeFormUnimodular_symm_apply (f : ↥RadialLat →ₗ[ℤ] ℤ) :
    latticeFormUnimodular.symm f = f basisVec₁ • basisVec₂ - f basisVec₂ • basisVec₁ := by
  apply latticeFormUnimodular.injective
  rw [LinearEquiv.apply_symm_apply]
  apply radialLatticeBasis.ext
  intro i
  fin_cases i
  · simp only [Fin.zero_eta, radialLatticeBasis_zero, latticeFormUnimodular_apply, map_sub,
      map_zsmul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
      latticeForm_isAlt.self_eq_zero, latticeForm_skew basisVec₂ basisVec₁, latticeForm_basis]
    ring
  · simp only [Fin.mk_one, radialLatticeBasis_one, latticeFormUnimodular_apply, map_sub,
      map_zsmul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
      latticeForm_isAlt.self_eq_zero, latticeForm_basis]
    ring

/-- If `radialLatticeEquiv u` is primitive in `ℤ²`, there exists `v ∈ Λ` with
`latticeForm u v = 1` (symplectic completion via Bézout's identity). -/
theorem exists_latticeForm_eq_one_of_primitive {u : ↥RadialLat}
    (hu : OffsetFunctional.Primitive (radialLatticeEquiv u)) :
    ∃ v : ↥RadialLat, latticeForm u v = 1 := by
  set p := radialLatticeEquiv u
  have hgcd : Int.gcd p.1 p.2 = 1 := hu.2
  refine ⟨radialLatticeEquiv.symm (Int.gcdB p.1 p.2, -Int.gcdA p.1 p.2), ?_⟩
  rw [latticeForm_eq_neg_detPair_equiv, radialLatticeEquiv.apply_symm_apply]
  have hbez : (Int.gcd p.1 p.2 : ℤ) = p.1 * Int.gcdA p.1 p.2 + p.2 * Int.gcdB p.1 p.2 :=
    Int.gcd_eq_gcd_ab p.1 p.2
  rw [hgcd, Nat.cast_one] at hbez
  simp only [detPair]
  linarith

/-- Action of a `2 × 2` integer matrix on `ℤ × ℤ`. -/
def matActIntProd (M : Matrix (Fin 2) (Fin 2) ℤ) (p : ℤ × ℤ) : ℤ × ℤ :=
  (M 0 0 * p.1 + M 0 1 * p.2, M 1 0 * p.1 + M 1 1 * p.2)

/-- `matActIntProd` scales `detPair` by `M.det`. -/
theorem detPair_matActIntProd (M : Matrix (Fin 2) (Fin 2) ℤ) (p q : ℤ × ℤ) :
    detPair (matActIntProd M p) (matActIntProd M q) = M.det * detPair p q := by
  simp only [matActIntProd, detPair, Matrix.det_fin_two]
  ring

/-- `matActIntProd` is multiplicative in the matrix. -/
theorem matActIntProd_mul (M N : Matrix (Fin 2) (Fin 2) ℤ) (p : ℤ × ℤ) :
    matActIntProd (M * N) p = matActIntProd M (matActIntProd N p) := by
  ext <;> simp [matActIntProd, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- `matActIntProd` of the identity matrix is the identity. -/
theorem matActIntProd_one (p : ℤ × ℤ) : matActIntProd (1 : Matrix (Fin 2) (Fin 2) ℤ) p = p := by
  ext <;> simp [matActIntProd]

/-- `matActIntProd` is additive in the vector. -/
theorem matActIntProd_add (M : Matrix (Fin 2) (Fin 2) ℤ) (p q : ℤ × ℤ) :
    matActIntProd M (p + q) = matActIntProd M p + matActIntProd M q := by
  ext <;> simp [matActIntProd] <;> ring

/-- Additive automorphism of `ℤ × ℤ` induced by `M ∈ SL(2, ℤ)`. -/
def sl2ActIntProd (M : Matrix.SpecialLinearGroup (Fin 2) ℤ) : (ℤ × ℤ) ≃+ (ℤ × ℤ) where
  toFun := matActIntProd M.val
  invFun := matActIntProd (M⁻¹).val
  left_inv p := by
    rw [← matActIntProd_mul, ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel,
      Matrix.SpecialLinearGroup.coe_one, matActIntProd_one]
  right_inv p := by
    rw [← matActIntProd_mul, ← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel,
      Matrix.SpecialLinearGroup.coe_one, matActIntProd_one]
  map_add' := matActIntProd_add M.val

/-- `sl2ActIntProd` preserves `detPair`. -/
theorem detPair_sl2ActIntProd (M : Matrix.SpecialLinearGroup (Fin 2) ℤ) (p q : ℤ × ℤ) :
    detPair (sl2ActIntProd M p) (sl2ActIntProd M q) = detPair p q := by
  change detPair (matActIntProd M.val p) (matActIntProd M.val q) = detPair p q
  rw [detPair_matActIntProd, M.prop, one_mul]

/-- The symplectic `SL(2, ℤ)`-automorphism of the radial lattice `Λ`, obtained by conjugating
`sl2ActIntProd` through `radialLatticeEquiv`. -/
def sl2Action (M : Matrix.SpecialLinearGroup (Fin 2) ℤ) : ↥RadialLat ≃+ ↥RadialLat :=
  radialLatticeEquiv.trans ((sl2ActIntProd M).trans radialLatticeEquiv.symm)

/-- `sl2Action` preserves `latticeForm`. -/
theorem latticeForm_sl2Action (M : Matrix.SpecialLinearGroup (Fin 2) ℤ) (u v : ↥RadialLat) :
    latticeForm (sl2Action M u) (sl2Action M v) = latticeForm u v := by
  simp only [sl2Action, AddEquiv.trans_apply]
  rw [latticeForm_radialLatticeEquiv_symm, detPair_sl2ActIntProd,
    ← latticeForm_eq_neg_detPair_equiv]

/-- `sl2Action 1 = AddEquiv.refl`. -/
theorem sl2Action_one : sl2Action (1 : Matrix.SpecialLinearGroup (Fin 2) ℤ) = AddEquiv.refl _ := by
  refine AddEquiv.ext fun u => ?_
  change radialLatticeEquiv.symm (matActIntProd (1 : Matrix (Fin 2) (Fin 2) ℤ)
    (radialLatticeEquiv u)) = u
  rw [matActIntProd_one, AddEquiv.symm_apply_apply]

/-- `sl2Action (M * N) = (sl2Action N).trans (sl2Action M)`. -/
theorem sl2Action_mul (M N : Matrix.SpecialLinearGroup (Fin 2) ℤ) (u : ↥RadialLat) :
    sl2Action (M * N) u = sl2Action M (sl2Action N u) := by
  simp only [sl2Action, AddEquiv.trans_apply, AddEquiv.apply_symm_apply]
  congr 1
  exact matActIntProd_mul M.val N.val (radialLatticeEquiv u)

/-! ### 1.3 Bridging `OffsetFunctional`, `TorusIntersection`, and `RadialLambda` -/

/-- Every even vector `2 • v` in `ℤ²` belongs to the radial lattice `Λ`. -/
theorem two_smul_mem_radialLattice (v : ℤ × ℤ) : (2 * v.1, 2 * v.2) ∈ radialLattice := by
  rw [mem_radialLattice_iff, Int.modEq_iff_dvd]
  exact ⟨v.2 - v.1, by ring⟩

/-- `basisVec₁ = (1, 1)` is primitive in the sense of `OffsetFunctional.Primitive`. -/
theorem basisVec₁_primitive : OffsetFunctional.Primitive basisVec₁.val := by
  refine ⟨by decide, by decide⟩

/-- `basisVec₂ = (1, -1)` is primitive in the sense of `OffsetFunctional.Primitive`. -/
theorem basisVec₂_primitive : OffsetFunctional.Primitive basisVec₂.val := by
  refine ⟨by decide, by decide⟩

/-- The absolute offset determinant of `(basisVec₁, basisVec₂)` is `2` (twice `|latticeForm|`). -/
theorem abs_offsetDet_basisVec₁_basisVec₂ :
    |OffsetFunctional.det basisVec₁.val basisVec₂.val| = 2 := by
  rw [← two_mul_latticeForm_eq_offsetDet, latticeForm_basis]
  norm_num

/-- Exact characterization of the kernel of the first offset functional on the even sublattice
`2ℤ² ⊆ Λ`: for primitive `x`, an even vector `v` satisfies `det x v = 0` iff `v ∈ 2ℤ • x`. -/
theorem offsetKernel_even_iff {x v : ℤ × ℤ} (hx : OffsetFunctional.Primitive x) :
    ((∃ a b : ℤ, v.1 = 2 * a ∧ v.2 = 2 * b) ∧ OffsetFunctional.det x v = 0) ↔
      ∃ k : ℤ, v = (2 * k * x.1, 2 * k * x.2) := by
  constructor
  · rintro ⟨hpar, hdet⟩
    exact even_smul_of_even hx hpar hdet
  · rintro ⟨k, rfl⟩
    refine ⟨⟨k * x.1, k * x.2, by ring, by ring⟩, ?_⟩
    rw [det_smul, det_self, mul_zero]

/-- Helper: every even multiple of a radial lattice vector lies in `RadialLat`. -/
theorem two_mul_mem_radialLat (k : ℤ) (x : ↥RadialLat) :
    (2 * k * x.val.1, 2 * k * x.val.2) ∈ RadialLat := by
  change (2 * k * x.val.1, 2 * k * x.val.2) ∈ radialLattice
  simpa only [mul_assoc] using two_smul_mem_radialLattice (k * x.val.1, k * x.val.2)

/-- For `x, y ∈ Λ`, the normalized pairing `latticeForm` evaluated on the even `x`-axis
`k ↦ ⟨(2 * k * x.1, 2 * k * x.2), _⟩` has image `|detPair x y| * ℤ = 2 * |latticeForm x y| * ℤ`. -/
theorem latticeForm_evenAxis_range (x y : ↥RadialLat) :
    Set.range (fun k : ℤ =>
      latticeForm y ⟨(2 * k * x.val.1, 2 * k * x.val.2), two_mul_mem_radialLat k x⟩) =
      Set.range (fun k : ℤ => (2 * |latticeForm x y|) * k) := by
  have hstep : ∀ k : ℤ,
      latticeForm y ⟨(2 * k * x.val.1, 2 * k * x.val.2), two_mul_mem_radialLat k x⟩ =
        2 * k * latticeForm y x := by
    intro k
    have h2 : 2 * latticeForm y ⟨(2 * k * x.val.1, 2 * k * x.val.2), two_mul_mem_radialLat k x⟩ =
        2 * (2 * k * latticeForm y x) := by
      rw [two_mul_latticeForm_eq_offsetDet, det_smul, ← two_mul_latticeForm_eq_offsetDet]
      ring
    omega
  simp_rw [hstep]
  have habs : |latticeForm x y| = |latticeForm y x| := by
    rw [latticeForm_skew, abs_neg]
  rw [habs]
  ext z
  constructor
  · rintro ⟨k, rfl⟩
    rcases le_or_gt 0 (latticeForm y x) with h | h
    · exact ⟨k, by rw [abs_of_nonneg h]; ring⟩
    · exact ⟨-k, by rw [abs_of_neg h]; ring⟩
  · rintro ⟨k, rfl⟩
    rcases le_or_gt 0 (latticeForm y x) with h | h
    · exact ⟨k, by rw [abs_of_nonneg h]; ring⟩
    · exact ⟨-k, by rw [abs_of_neg h]; ring⟩

/-- A torus slope class `(2 * m₁, b₁)` belongs to the radial lattice `Λ` iff `b₁` is even. -/
theorem twoIntersectionVec₁_mem_radialLattice_iff (m₁ b₁ : ℤ) :
    (2 * m₁, b₁) ∈ radialLattice ↔ Even b₁ := by
  rw [mem_radialLattice_iff, Int.modEq_iff_dvd]
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨m₁ + k, by linarith⟩
  · rintro ⟨k, hk⟩
    exact ⟨k - m₁, by linarith⟩

/-- The complementary torus slope class `(2 * m₂, b - b₁)` belongs to `Λ` iff `b - b₁` is even. -/
theorem twoIntersectionVec₂_mem_radialLattice_iff (m₂ b b₁ : ℤ) :
    (2 * m₂, b - b₁) ∈ radialLattice ↔ Even (b - b₁) :=
  twoIntersectionVec₁_mem_radialLattice_iff m₂ (b - b₁)

/-- When both two-intersection slope classes lie in `Λ` (equivalently `Even b₁` and `Even b`),
the absolute value of `latticeForm` is exactly half the `TorusIntersection` two-intersection
crossing count `2 * |(m₁ + m₂) * b₁ - m₁ * b|`. -/
theorem abs_latticeForm_twoIntersection {m₁ m₂ b b₁ : ℤ}
    (hb₁ : Even b₁) (hb : Even b) :
    have h₁ : (2 * m₁, b₁) ∈ radialLattice :=
      (twoIntersectionVec₁_mem_radialLattice_iff m₁ b₁).mpr hb₁
    have h₂ : (2 * m₂, b - b₁) ∈ radialLattice :=
      (twoIntersectionVec₂_mem_radialLattice_iff m₂ b b₁).mpr (hb.sub hb₁)
    |latticeForm ⟨(2 * m₁, b₁), h₁⟩ ⟨(2 * m₂, b - b₁), h₂⟩| =
      |(m₁ + m₂) * b₁ - m₁ * b| := by
  intro h₁ h₂
  have h2 : 2 * |latticeForm ⟨(2 * m₁, b₁), h₁⟩ ⟨(2 * m₂, b - b₁), h₂⟩| =
      2 * |(m₁ + m₂) * b₁ - m₁ * b| := by
    calc
      2 * |latticeForm ⟨(2 * m₁, b₁), h₁⟩ ⟨(2 * m₂, b - b₁), h₂⟩|
        = |(2 : ℤ) * latticeForm ⟨(2 * m₁, b₁), h₁⟩ ⟨(2 * m₂, b - b₁), h₂⟩| := by
          rw [abs_mul, abs_two]
      _ = |TorusIntersection.pairing (2 * m₁, b₁) (2 * m₂, b - b₁)| := by
          rw [two_mul_latticeForm_eq_torusPairing]
      _ = 2 * |(m₁ + m₂) * b₁ - m₁ * b| := abs_pairing_two_intersection m₁ m₂ b b₁
  omega

/-- Shifting `b₁ ↦ b₁ + 2 * c` preserves membership in `Λ` and shifts `latticeForm` by
`-2 * m₂ * c`, matching half of `TorusIntersection.pairing_two_intersection_shift`. -/
theorem latticeForm_twoIntersection_shift {m₁ m₂ b b₁ c : ℤ}
    (hb₁ : Even b₁) (hb : Even b) :
    have h₁ : (2 * m₁, b₁ + 2 * c) ∈ radialLattice :=
      (twoIntersectionVec₁_mem_radialLattice_iff m₁ (b₁ + 2 * c)).mpr (hb₁.add ⟨c, by ring⟩)
    have h₂ : (2 * m₂, b - b₁) ∈ radialLattice :=
      (twoIntersectionVec₂_mem_radialLattice_iff m₂ b b₁).mpr (hb.sub hb₁)
    latticeForm ⟨(2 * m₁, b₁ + 2 * c), h₁⟩ ⟨(2 * m₂, b - b₁), h₂⟩ =
      m₁ * b - (m₁ + m₂) * b₁ - 2 * m₂ * c := by
  intro h₁ h₂
  have h2 : 2 * latticeForm ⟨(2 * m₁, b₁ + 2 * c), h₁⟩ ⟨(2 * m₂, b - b₁), h₂⟩ =
      2 * (m₁ * b - (m₁ + m₂) * b₁ - 2 * m₂ * c) := by
    rw [two_mul_latticeForm_eq_torusPairing, pairing_two_intersection_shift]
    ring
  omega

/-- The exact shift difference in `TorusIntersection.pairing` under `b₁ ↦ b₁ + c` is
`-2 * m₂ * c`, independent of `m₁, b, b₁`. -/
theorem torusIntersection_shift_diff (m₁ m₂ b b₁ c : ℤ) :
    TorusIntersection.pairing (2 * m₁, b₁ + c) (2 * m₂, b - b₁) -
      TorusIntersection.pairing (2 * m₁, b₁) (2 * m₂, b - b₁) = -(2 * m₂ * c) := by
  have h1 := pairing_two_intersection_shift m₁ m₂ b b₁ c
  have h0 := pairing_two_intersection_shift m₁ m₂ b b₁ 0
  simp only [add_zero, mul_zero, sub_zero] at h0
  linarith

/-- On the two-intersection slope classes, the offset functional image `2 * |det x y| * ℤ`
is generated by `4 * |(m₁ + m₂) * b₁ - m₁ * b|`. -/
theorem offsetFunctional_image_twoIntersection (m₁ m₂ b b₁ : ℤ) :
    Set.range (fun k : ℤ =>
      OffsetFunctional.det (2 * m₂, b - b₁) (2 * k * (2 * m₁), 2 * k * b₁)) =
      Set.range (fun k : ℤ => (4 * |(m₁ + m₂) * b₁ - m₁ * b|) * k) := by
  have h := OffsetFunctional.det_image_eq (2 * m₁, b₁) (2 * m₂, b - b₁)
  rw [offsetDet_eq_torusPairing, abs_pairing_two_intersection] at h
  rw [offsetDet_eq_torusPairing, h]
  congr 1
  funext k
  ring

/-- **Package 1 (`RadialLatticePairingPackage`)**: bundles the radial lattice `Λ`, its explicit
`Fin 2`-basis, the unimodular normalized pairing `latticeForm`, the `SL(2, ℤ)`-symplectic action,
and the exact identification with `OffsetFunctional.det` and `TorusIntersection.pairing`. -/
structure RadialLatticePairingPackage where
  /-- Explicit additive equivalence `Λ ≃+ ℤ × ℤ`. -/
  equiv : ↥RadialLat ≃+ ℤ × ℤ
  /-- Explicit `ℤ`-module basis of `Λ`. -/
  basis : Module.Basis (Fin 2) ℤ ↥RadialLat
  /-- Unimodularity isomorphism `Λ ≃ₗ[ℤ] (Λ →ₗ[ℤ] ℤ)` induced by `latticeForm`. -/
  unimodular : ↥RadialLat ≃ₗ[ℤ] (↥RadialLat →ₗ[ℤ] ℤ)
  /-- `SL(2, ℤ)`-action preserving `latticeForm`. -/
  sl2 : Matrix.SpecialLinearGroup (Fin 2) ℤ → (↥RadialLat ≃+ ↥RadialLat)
  /-- `SL(2, ℤ)` preserves `latticeForm`. -/
  sl2_preserves : ∀ M u v, latticeForm (sl2 M u) (sl2 M v) = latticeForm u v
  /-- Twice `latticeForm` agrees simultaneously with `detPair`, `OffsetFunctional.det`, and
  `TorusIntersection.pairing`. -/
  two_mul_eq_all : ∀ u v : ↥RadialLat,
    2 * latticeForm u v = detPair u.val v.val ∧
    detPair u.val v.val = OffsetFunctional.det u.val v.val ∧
    OffsetFunctional.det u.val v.val = TorusIntersection.pairing u.val v.val

/-- The canonical `RadialLatticePairingPackage`. -/
def RadialLatticePairingPackage.canonical : RadialLatticePairingPackage where
  equiv := radialLatticeEquiv
  basis := radialLatticeBasis
  unimodular := latticeFormUnimodular
  sl2 := sl2Action
  sl2_preserves := latticeForm_sl2Action
  two_mul_eq_all u v :=
    ⟨two_mul_latticeForm_eq_detPair u v, rfl, rfl⟩

end RadialLatticePairing

/-!
## Section 2: Radial Quantum Torus, Cohomological Classification, and Associator Trivialization
-/

section RadialQuantumTorusCohomology

/-! ### 2.1 Structural theory of the radial quantum torus `RadialTorus R u` -/

/-- The based quantum torus on the radial lattice `Λ` with normalized determinant form
`latticeForm` and scalar unit `u : Rˣ`. -/
abbrev RadialTorus (R : Type*) [CommRing R] (u : Rˣ) : Type _ :=
  TauCeti.QuantumTorus R ↥RadialLat u latticeForm

/-- The normalized monomial `X^a` in `RadialTorus R u`. -/
abbrev radialMonomial {R : Type*} [CommRing R] (u : Rˣ) (a : ↥RadialLat) : RadialTorus R u :=
  TauCeti.QuantumTorus.monomial u latticeForm a

/-- Quasi-commutation in the radial quantum torus is governed by the unnormalized determinant
pairing `detPair a b = 2 * latticeForm a b`: `X^a * X^b = u ^ detPair a b • (X^b * X^a)`. -/
theorem radialTorus_quasiComm {R : Type*} [CommRing R] (u : Rˣ) (a b : ↥RadialLat) :
    radialMonomial u a * radialMonomial u b =
      ((u ^ (detPair a.val b.val) : Rˣ) : R) • (radialMonomial u b * radialMonomial u a) := by
  rw [← two_mul_latticeForm_eq_detPair]
  exact TauCeti.QuantumTorus.monomial_mul_monomial_eq_smul_mul latticeForm_isAlt a b

/-- Basis commutation relation: `X^{e₁} * X^{e₂} = u⁻¹ • X^{e₁ + e₂}`. -/
theorem radialTorus_basis_mul {R : Type*} [CommRing R] (u : Rˣ) :
    radialMonomial u basisVec₁ * radialMonomial u basisVec₂ =
      ((u⁻¹ : Rˣ) : R) • radialMonomial u (basisVec₁ + basisVec₂) := by
  rw [latticeMonomial_mul, latticeForm_basis, zpow_neg_one]

/-- Basis quasi-commutation: `X^{e₁} * X^{e₂} = u⁻² • (X^{e₂} * X^{e₁})`. -/
theorem radialTorus_basis_quasiComm {R : Type*} [CommRing R] (u : Rˣ) :
    radialMonomial u basisVec₁ * radialMonomial u basisVec₂ =
      ((u ^ (-2 : ℤ) : Rˣ) : R) • (radialMonomial u basisVec₂ * radialMonomial u basisVec₁) := by
  rw [radialTorus_quasiComm]
  have h : detPair basisVec₁.val basisVec₂.val = -2 := by
    rw [← two_mul_latticeForm_eq_detPair, latticeForm_basis]
    norm_num
  rw [h]

/-- In `RadialTorus R u`, the inverse of `X^a` is `X^{-a}`. -/
theorem radialTorus_mul_neg {R : Type*} [CommRing R] (u : Rˣ) (a : ↥RadialLat) :
    radialMonomial u a * radialMonomial u (-a) = 1 := by
  rw [latticeMonomial_mul, map_neg, latticeForm_isAlt.self_eq_zero, neg_zero, zpow_zero,
    Units.val_one, one_smul, add_neg_cancel, TauCeti.QuantumTorus.monomial_zero]

/-- Powers of monomials in `RadialTorus R u` satisfy `(X^a)^n = X^{n • a}`. -/
theorem radialTorus_monomial_pow {R : Type*} [CommRing R] (u : Rˣ) (a : ↥RadialLat) (n : ℕ) :
    radialMonomial u a ^ n = radialMonomial u (n • a) :=
  TauCeti.QuantumTorus.monomial_pow latticeForm_isAlt a n

/-- Base-change algebra homomorphism on `RadialTorus` induced by an algebra structure `R → S`. -/
def baseChangeRadialTorus {R S : Type*} [CommRing R] [CommRing S] [Algebra R S] (u : Rˣ) :
    RadialTorus R u →ₐ[R] RadialTorus S (Units.map (algebraMap R S : R →* S) u) :=
  TauCeti.QuantumTorus.lift u latticeForm
    (fun a => radialMonomial (Units.map (algebraMap R S : R →* S) u) a)
    TauCeti.QuantumTorus.monomial_zero
    (fun a b => by
      rw [latticeMonomial_mul]
      have hsc : ((Units.map (algebraMap R S : R →* S) u ^ latticeForm a b : Sˣ) : S) =
          algebraMap R S ((u ^ latticeForm a b : Rˣ) : R) := by
        rw [← map_zpow, Units.coe_map]
        rfl
      rw [hsc, algebraMap_smul])

/-- Action of `baseChangeRadialTorus` on normalized monomials. -/
@[simp]
theorem baseChangeRadialTorus_monomial {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (u : Rˣ) (a : ↥RadialLat) :
    baseChangeRadialTorus (S := S) u (radialMonomial u a) =
      radialMonomial (Units.map (algebraMap R S : R →* S) u) a :=
  TauCeti.QuantumTorus.lift_monomial _ _ _ a

/-- `baseChangeRadialTorus` is injective whenever `algebraMap R S` is injective. -/
theorem baseChangeRadialTorus_injective {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (u : Rˣ) (hinj : Function.Injective (algebraMap R S)) :
    Function.Injective (baseChangeRadialTorus (S := S) u) := by
  classical
  let uS := Units.map (algebraMap R S : R →* S) u
  have hcoeff : ∀ (f : RadialTorus R u) (a : ↥RadialLat),
      (TauCeti.QuantumTorus.basis uS latticeForm).repr (baseChangeRadialTorus (S := S) u f) a =
        algebraMap R S ((TauCeti.QuantumTorus.basis u latticeForm).repr f a) := by
    intro f a
    conv_lhs =>
      rw [← (TauCeti.QuantumTorus.basis u latticeForm).linearCombination_repr f,
        Finsupp.linearCombination_apply, Finsupp.sum]
    rw [map_sum]
    change ((TauCeti.QuantumTorus.basis uS latticeForm).repr.toLinearMap _) a = _
    rw [map_sum]
    change (Finsupp.applyAddHom a) _ = _
    rw [map_sum]
    have hterm : ∀ x ∈ ((TauCeti.QuantumTorus.basis u latticeForm).repr f).support,
        Finsupp.applyAddHom a
          ((TauCeti.QuantumTorus.basis uS latticeForm).repr.toLinearMap
            (baseChangeRadialTorus (S := S) u
              ((TauCeti.QuantumTorus.basis u latticeForm).repr f x •
                TauCeti.QuantumTorus.basis u latticeForm x))) =
          if x = a then algebraMap R S ((TauCeti.QuantumTorus.basis u latticeForm).repr f x)
          else 0 := by
      intro x _
      rw [Finsupp.applyAddHom_apply, LinearEquiv.coe_toLinearMap, map_smul,
        ← algebraMap_smul S, map_smul, TauCeti.QuantumTorus.basis_apply,
        baseChangeRadialTorus_monomial, TauCeti.QuantumTorus.basis_repr_monomial,
        Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
    split_ifs with h
    · rfl
    · rw [Finsupp.notMem_support_iff.mp h, map_zero]
  intro f g hfg
  apply (TauCeti.QuantumTorus.basis u latticeForm).repr.injective
  ext a
  apply hinj
  rw [← hcoeff f a, ← hcoeff g a, hfg]

/-- Algebra equivalence between `RadialTorus R u` and the standard `ℤ × ℤ` quantum torus with
parameter `u⁻¹` and form `stdDetForm`, induced by `radialLatticeEquiv`. -/
def radialTorusEquivIntProd (R : Type*) [CommRing R] (u : Rˣ) :
    RadialTorus R u ≃ₐ[R] TauCeti.QuantumTorus R (ℤ × ℤ) u⁻¹ stdDetForm :=
  AlgEquiv.ofAlgHom
    (TauCeti.QuantumTorus.lift u latticeForm
      (fun a => TauCeti.QuantumTorus.monomial u⁻¹ stdDetForm (radialLatticeEquiv a))
      (by simp)
      (fun a b => by
        rw [TauCeti.QuantumTorus.monomial_mul_monomial, map_add, stdDetForm_apply,
          latticeForm_eq_neg_detPair_equiv, zpow_neg, inv_zpow]))
    (TauCeti.QuantumTorus.lift u⁻¹ stdDetForm
      (fun p => radialMonomial u (radialLatticeEquiv.symm p))
      (by simp)
      (fun p q => by
        rw [latticeMonomial_mul, map_add, latticeForm_radialLatticeEquiv_symm,
          stdDetForm_apply, zpow_neg, inv_zpow]))
    (TauCeti.QuantumTorus.algHom_ext fun p => by simp)
    (TauCeti.QuantumTorus.algHom_ext fun a => by simp)

/-- Action of `radialTorusEquivIntProd` on monomials. -/
@[simp]
theorem radialTorusEquivIntProd_monomial {R : Type*} [CommRing R] (u : Rˣ) (a : ↥RadialLat) :
    radialTorusEquivIntProd R u (radialMonomial u a) =
      TauCeti.QuantumTorus.monomial u⁻¹ stdDetForm (radialLatticeEquiv a) := by
  simp [radialTorusEquivIntProd]

/-- Symplectic `SL(2, ℤ)`-automorphism of `RadialTorus R u` lifting `sl2Action`. -/
def sl2Aut {R : Type*} [CommRing R] (u : Rˣ) (M : Matrix.SpecialLinearGroup (Fin 2) ℤ) :
    RadialTorus R u ≃ₐ[R] RadialTorus R u :=
  AlgEquiv.ofAlgHom
    (TauCeti.QuantumTorus.lift u latticeForm
      (fun a => radialMonomial u (sl2Action M a))
      (by simp)
      (fun a b => by
        rw [latticeMonomial_mul, map_add, latticeForm_sl2Action]))
    (TauCeti.QuantumTorus.lift u latticeForm
      (fun a => radialMonomial u ((sl2Action M).symm a))
      (by simp)
      (fun a b => by
        rw [latticeMonomial_mul, map_add]
        have h := latticeForm_sl2Action M ((sl2Action M).symm a) ((sl2Action M).symm b)
        simp only [AddEquiv.apply_symm_apply] at h
        rw [h]))
    (TauCeti.QuantumTorus.algHom_ext fun a => by simp)
    (TauCeti.QuantumTorus.algHom_ext fun a => by simp)

/-- Action of `sl2Aut` on normalized monomials. -/
@[simp]
theorem sl2Aut_monomial {R : Type*} [CommRing R] (u : Rˣ)
    (M : Matrix.SpecialLinearGroup (Fin 2) ℤ) (a : ↥RadialLat) :
    sl2Aut u M (radialMonomial u a) = radialMonomial u (sl2Action M a) := by
  simp [sl2Aut]

/-- `sl2Aut` sends `1 ∈ SL(2, ℤ)` to the identity automorphism. -/
theorem sl2Aut_one {R : Type*} [CommRing R] (u : Rˣ) :
    sl2Aut u (1 : Matrix.SpecialLinearGroup (Fin 2) ℤ) = AlgEquiv.refl := by
  refine AlgEquiv.ext fun a => ?_
  have h := TauCeti.QuantumTorus.algHom_ext (f := (sl2Aut u 1).toAlgHom) (g := AlgHom.id R _)
    (fun x => by simp [sl2Action_one])
  exact AlgHom.congr_fun h a

/-- `sl2Aut` is a group action of `SL(2, ℤ)` on `RadialTorus R u`. -/
theorem sl2Aut_mul {R : Type*} [CommRing R] (u : Rˣ)
    (M N : Matrix.SpecialLinearGroup (Fin 2) ℤ) (x : RadialTorus R u) :
    sl2Aut u (M * N) x = sl2Aut u M (sl2Aut u N x) := by
  have h : (sl2Aut u (M * N)).toAlgHom = (sl2Aut u M).toAlgHom.comp (sl2Aut u N).toAlgHom := by
    apply TauCeti.QuantumTorus.algHom_ext
    intro a
    simp [sl2Action_mul]
  exact AlgHom.congr_fun h x

/-- All radial twist factors are trivial iff `u = 1`. -/
theorem radialTwist_trivial_iff {R : Type*} [CommRing R] (u : Rˣ) :
    (∀ a b : ↥RadialLat, u ^ (latticeForm a b) = 1) ↔ u = 1 := by
  constructor
  · intro h
    have h1 := h basisVec₁ basisVec₂
    rw [latticeForm_basis, zpow_neg_one, inv_eq_one] at h1
    exact h1
  · rintro rfl a b
    simp

/-- At `u = 1`, `RadialTorus R 1` is isomorphic as an `R`-algebra to the group algebra
`AddMonoidAlgebra R ↥RadialLat`. -/
def radialTorusUntwistedEquiv (R : Type*) [CommRing R] :
    RadialTorus R 1 ≃ₐ[R] AddMonoidAlgebra R ↥RadialLat :=
  TauCeti.QuantumTorus.untwistedEquiv 1 latticeForm (fun _ _ => one_zpow _)

/-- Coefficient characterization of the center of `RadialTorus R u`: an element `f` is central
iff for every exponent `a` and test vector `b`, `coeff(f, a) * (u ^ detPair a b - 1) = 0`. -/
theorem mem_center_radialTorus_iff {R : Type*} [CommRing R] (u : Rˣ) (f : RadialTorus R u) :
    f ∈ Subalgebra.center R (RadialTorus R u) ↔
      ∀ a b : ↥RadialLat,
        (TauCeti.QuantumTorus.basis u latticeForm).repr f a *
          (((u ^ (detPair a.val b.val) : Rˣ) : R) - 1) = 0 := by
  constructor
  · intro hf a b
    have hcomm : f * radialMonomial u b = radialMonomial u b * f :=
      (Subalgebra.mem_center_iff.mp hf (radialMonomial u b)).symm
    have hrepr := congrArg (fun x => (TauCeti.QuantumTorus.basis u latticeForm).repr x (a + b))
      hcomm
    rw [TauCeti.QuantumTorus.basis_repr_mul_monomial_apply_sub,
      TauCeti.QuantumTorus.basis_repr_monomial_mul_apply_sub, add_sub_cancel_right] at hrepr
    have hmul : (TauCeti.QuantumTorus.basis u latticeForm).repr f a *
        ((u ^ (latticeForm a b) : Rˣ) : R) * ((u ^ (latticeForm a b) : Rˣ) : R) =
        (TauCeti.QuantumTorus.basis u latticeForm).repr f a *
        ((u ^ (latticeForm b a) : Rˣ) : R) * ((u ^ (latticeForm a b) : Rˣ) : R) := by
      rw [hrepr]
    have h1 : ((u ^ (latticeForm a b) : Rˣ) : R) * ((u ^ (latticeForm a b) : Rˣ) : R) =
        ((u ^ (detPair a.val b.val) : Rˣ) : R) := by
      rw [← Units.val_mul, ← zpow_add, ← two_mul, two_mul_latticeForm_eq_detPair]
    have h2 : ((u ^ (latticeForm b a) : Rˣ) : R) * ((u ^ (latticeForm a b) : Rˣ) : R) = 1 := by
      rw [← Units.val_mul, ← zpow_add, latticeForm_skew b a, neg_add_cancel, zpow_zero,
        Units.val_one]
    rw [mul_assoc, h1, mul_assoc, h2, mul_one] at hmul
    rw [mul_sub, mul_one]
    exact sub_eq_zero.mpr hmul
  · intro h
    classical
    rw [Subalgebra.mem_center_iff]
    intro g
    conv_lhs =>
      rw [← (TauCeti.QuantumTorus.basis u latticeForm).linearCombination_repr g,
        Finsupp.linearCombination_apply, Finsupp.sum]
    conv_rhs =>
      rw [← (TauCeti.QuantumTorus.basis u latticeForm).linearCombination_repr g,
        Finsupp.linearCombination_apply, Finsupp.sum]
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [TauCeti.QuantumTorus.basis_apply, smul_mul_assoc, mul_smul_comm]
    congr 1
    apply (TauCeti.QuantumTorus.basis u latticeForm).repr.injective
    ext c
    rw [TauCeti.QuantumTorus.basis_repr_monomial_mul_apply_sub,
      TauCeti.QuantumTorus.basis_repr_mul_monomial_apply_sub]
    set a := c - b
    have hab : (TauCeti.QuantumTorus.basis u latticeForm).repr f a *
        ((u ^ (detPair a.val b.val) : Rˣ) : R) =
        (TauCeti.QuantumTorus.basis u latticeForm).repr f a := by
      have h' := h a b
      rw [mul_sub, mul_one] at h'
      exact sub_eq_zero.mp h'
    have hba : (TauCeti.QuantumTorus.basis u latticeForm).repr f a *
        ((u ^ (detPair a.val b.val) : Rˣ) : R) *
        ((u ^ (latticeForm b a) : Rˣ) : R) =
        (TauCeti.QuantumTorus.basis u latticeForm).repr f a *
        ((u ^ (latticeForm b a) : Rˣ) : R) := by
      rw [hab]
    have hprod : ((u ^ (detPair a.val b.val) : Rˣ) : R) * ((u ^ (latticeForm b a) : Rˣ) : R) =
        ((u ^ (latticeForm a b) : Rˣ) : R) := by
      rw [← Units.val_mul, ← zpow_add, ← two_mul_latticeForm_eq_detPair, latticeForm_skew b a]
      congr 2
      ring
    rw [mul_assoc, hprod] at hba
    exact hba.symm

/-- If `(u ^ 2) ^ m = 1`, then every `m`-th power monomial `X^{m • a}` is central in
`RadialTorus R u`. -/
theorem monomial_smul_mem_center_of_pow_eq_one {R : Type*} [CommRing R] (u : Rˣ)
    {m : ℤ} (hm : (u ^ (2 : ℤ)) ^ m = 1) (a : ↥RadialLat) :
    radialMonomial u (m • a) ∈ Subalgebra.center R (RadialTorus R u) := by
  rw [mem_center_radialTorus_iff]
  intro c b
  rw [TauCeti.QuantumTorus.basis_repr_monomial, Finsupp.single_apply]
  split_ifs with h
  · subst h
    have hdet : detPair (m • a).val b.val = 2 * m * latticeForm a b := by
      rw [← two_mul_latticeForm_eq_detPair, map_zsmul, LinearMap.smul_apply, smul_eq_mul]
      ring
    have hu : u ^ detPair (m • a).val b.val = 1 := by
      rw [hdet, zpow_mul, zpow_mul, hm, one_zpow]
    rw [hu, Units.val_one, sub_self, mul_zero]
  · simp

/-- **Trivial center theorem for the radial quantum torus**: if `u ^ (2 * k) - 1` is a
non-zero-divisor in `R` for every nonzero `k : ℤ` (in particular, if `R` is a domain and `u ^ 2`
is not a root of unity), then `Subalgebra.center R (RadialTorus R u) = ⊥`, i.e. every central
element is a scalar. -/
theorem center_radialTorus_eq_bot {R : Type*} [CommRing R] (u : Rˣ)
    (hu : ∀ k : ℤ, k ≠ 0 → IsSMulRegular R (((u ^ (2 * k) : Rˣ) : R) - 1)) :
    Subalgebra.center R (RadialTorus R u) = ⊥ := by
  rw [eq_bot_iff]
  intro f hf
  rw [Algebra.mem_bot]
  refine ⟨(TauCeti.QuantumTorus.basis u latticeForm).repr f 0, ?_⟩
  apply (TauCeti.QuantumTorus.basis u latticeForm).repr.injective
  ext a
  rw [TauCeti.QuantumTorus.basis_repr_algebraMap, Finsupp.single_apply]
  split_ifs with ha
  · subst ha; rfl
  · have hpair : ∃ b : ↥RadialLat, latticeForm a b ≠ 0 := by
      by_contra h
      push Not at h
      have hker : a ∈ (LinearMap.ker latticeForm).toAddSubgroup :=
        LinearMap.mem_ker.mpr (LinearMap.ext h)
      rw [radical_eq_bot, AddSubgroup.mem_bot] at hker
      exact ha hker.symm
    obtain ⟨b, hb⟩ := hpair
    have hcent := (mem_center_radialTorus_iff u f).mp hf a b
    rw [← two_mul_latticeForm_eq_detPair] at hcent
    have hreg := hu (latticeForm a b) hb
    have h0 : (((u ^ (2 * latticeForm a b) : Rˣ) : R) - 1) •
        (TauCeti.QuantumTorus.basis u latticeForm).repr f a =
        (((u ^ (2 * latticeForm a b) : Rˣ) : R) - 1) • (0 : R) := by
      rw [smul_eq_mul, mul_comm, hcent, smul_zero]
    exact (hreg h0).symm

/-! ### 2.2 Multiplicative 2-cocycles, commutator pairings, and exactness `Z² → C² → Z³ → 1` -/

/-- Multiplicative inhomogeneous 1-coboundary of `f : G → M`:
`(d¹ f)(x, y) = f y * (f (x + y))⁻¹ * f x`. -/
def multCoboundary₁ {G M : Type*} [AddGroup G] [CommGroup M] (f : G → M) (x y : G) : M :=
  f y * (f (x + y))⁻¹ * f x

/-- Multiplicative 2-cocycle condition for `α : G → G → M`:
`α y z * α x (y + z) = α (x + y) z * α x y`. -/
def IsMultTwoCocycle {G M : Type*} [AddGroup G] [CommGroup M] (α : G → G → M) : Prop :=
  ∀ x y z : G, α y z * α x (y + z) = α (x + y) z * α x y

/-- Commutator pairing of a 2-cochain `α : G → G → M`: `commPairing α x y = α x y * (α y x)⁻¹`. -/
def commPairing {G M : Type*} [CommGroup M] (α : G → G → M) (x y : G) : M :=
  α x y * (α y x)⁻¹

/-- `latticeForm` satisfies the additive 2-cocycle condition of `LatticeThirdCohomology`
(direct bridge from `RadialLambda.detPair_cocycle_div_two`). -/
theorem isTwoCocycle_latticeForm :
    IsTwoCocycle (fun u v : ↥RadialLat => latticeForm u v) := by
  intro u v w
  have hc := detPair_cocycle_div_two u.val v.val w.val u.property v.property w.property
  simp only [latticeForm_apply]
  change detPair v.val w.val / 2 - detPair (u.val.1 + v.val.1, u.val.2 + v.val.2) w.val / 2 +
      detPair u.val (v.val.1 + w.val.1, v.val.2 + w.val.2) / 2 - detPair u.val v.val / 2 = 0
  omega

/-- A multiplicative 2-cochain is a multiplicative 2-cocycle iff its multiplicative 2-coboundary
is identically `1`. -/
theorem isMultTwoCocycle_iff_multCoboundary₂_eq_one {G M : Type*} [AddGroup G] [CommGroup M]
    (α : G → G → M) :
    IsMultTwoCocycle α ↔ multCoboundary₂ α = 1 := by
  constructor
  · intro h
    funext x y z
    simp only [multCoboundary₂, Pi.one_apply]
    have hxyz := h x y z
    calc
      α y z * (α (x + y) z)⁻¹ * α x (y + z) * (α x y)⁻¹
        = (α y z * α x (y + z)) * ((α (x + y) z)⁻¹ * (α x y)⁻¹) := by ac_rfl
      _ = (α (x + y) z * α x y) * ((α (x + y) z)⁻¹ * (α x y)⁻¹) := by rw [hxyz]
      _ = 1 := by rw [mul_mul_mul_comm, mul_inv_cancel, mul_inv_cancel, mul_one]
  · intro h x y z
    have hxyz := congrFun (congrFun (congrFun h x) y) z
    simp only [multCoboundary₂, Pi.one_apply] at hxyz
    calc
      α y z * α x (y + z)
        = (α y z * (α (x + y) z)⁻¹ * α x (y + z) * (α x y)⁻¹) *
            (α (x + y) z * α x y) := by
          simp [mul_assoc, mul_left_comm, mul_comm]
      _ = α (x + y) z * α x y := by rw [hxyz, one_mul]

/-- Equivalence between `IsMultTwoCocycle α` and additive `IsTwoCocycle (Additive.ofMul ∘ α)`. -/
theorem isMultTwoCocycle_iff_additive {G M : Type*} [AddGroup G] [CommGroup M]
    (α : G → G → M) :
    IsMultTwoCocycle α ↔ IsTwoCocycle (fun x y => Additive.ofMul (α x y)) := by
  rw [isMultTwoCocycle_iff_multCoboundary₂_eq_one, multCoboundary₂_eq_iff_additive]
  constructor
  · intro h x y z
    exact congrFun (congrFun (congrFun h x) y) z
  · intro h
    funext x y z
    exact h x y z

/-- Equivalence between `multCoboundary₁ f = α` and additive `coboundary₁`. -/
theorem multCoboundary₁_eq_iff_additive {G M : Type*} [AddGroup G] [CommGroup M]
    (f : G → M) (α : G → G → M) :
    multCoboundary₁ f = α ↔
      coboundary₁ (fun x => Additive.ofMul (f x)) = (fun x y => Additive.ofMul (α x y)) := by
  constructor
  · intro h
    funext x y
    have hxy := congrFun (congrFun h x) y
    apply Additive.toMul.injective
    simp only [coboundary₁, toMul_add, toMul_sub, toMul_ofMul, div_eq_mul_inv]
    exact hxy
  · intro h
    funext x y
    have hxy := congrArg Additive.toMul (congrFun (congrFun h x) y)
    simp only [coboundary₁, toMul_add, toMul_sub, toMul_ofMul, div_eq_mul_inv] at hxy
    exact hxy

/-- Every multiplicative 1-coboundary is a multiplicative 2-cocycle. -/
theorem isMultTwoCocycle_multCoboundary₁ {G M : Type*} [AddGroup G] [CommGroup M] (f : G → M) :
    IsMultTwoCocycle (multCoboundary₁ f) := by
  rw [isMultTwoCocycle_iff_additive]
  have h := (multCoboundary₁_eq_iff_additive f (multCoboundary₁ f)).mp rfl
  rw [← h]
  exact isTwoCocycle_coboundary₁ _

/-- The quantum-torus factor set `(a, b) ↦ u ^ latticeForm a b` is a multiplicative 2-cocycle
on `Λ`. -/
theorem isMultTwoCocycle_radialFactorSet {R : Type*} [CommRing R] (u : Rˣ) :
    IsMultTwoCocycle (fun a b : ↥RadialLat => u ^ (latticeForm a b)) := by
  intro x y z
  rw [← zpow_add, ← zpow_add]
  congr 1
  have h : latticeForm y z - latticeForm (x + y) z + latticeForm x (y + z) - latticeForm x y = 0 :=
    isTwoCocycle_latticeForm x y z
  omega

/-- The multiplicative 2-coboundary of the radial quantum-torus factor set is identically `1`. -/
theorem multCoboundary₂_radialFactorSet {R : Type*} [CommRing R] (u : Rˣ) :
    multCoboundary₂ (fun a b : ↥RadialLat => u ^ (latticeForm a b)) = 1 :=
  (isMultTwoCocycle_iff_multCoboundary₂_eq_one _).mp (isMultTwoCocycle_radialFactorSet u)

/-- The commutator pairing of the radial quantum-torus factor set is `u ^ detPair x y`. -/
theorem commPairing_radialFactorSet {R : Type*} [CommRing R] (u : Rˣ) (x y : ↥RadialLat) :
    commPairing (fun a b : ↥RadialLat => u ^ (latticeForm a b)) x y =
      u ^ (detPair x.val y.val) := by
  simp only [commPairing, latticeForm_skew y x, zpow_neg, inv_inv, ← zpow_add, ← two_mul,
    two_mul_latticeForm_eq_detPair]

/-- The commutator pairing of any multiplicative 1-coboundary on an abelian group is trivial. -/
theorem commPairing_multCoboundary₁ {G M : Type*} [AddCommGroup G] [CommGroup M]
    (f : G → M) (x y : G) :
    commPairing (multCoboundary₁ f) x y = 1 := by
  simp only [commPairing, multCoboundary₁, add_comm y x]
  have h : f y * (f (x + y))⁻¹ * f x = f x * (f (x + y))⁻¹ * f y := by ac_rfl
  rw [h, mul_inv_cancel]

/-- `commPairing` is multiplicative in the 2-cochain. -/
theorem commPairing_mul {G M : Type*} [CommGroup M]
    (α₁ α₂ : G → G → M) (x y : G) :
    commPairing (α₁ * α₂) x y = commPairing α₁ x y * commPairing α₂ x y := by
  simp only [commPairing, Pi.mul_apply, mul_inv]
  ac_rfl

/-- `commPairing` is alternating (`commPairing α x x = 1`) and skew-inverse. -/
theorem commPairing_self {G M : Type*} [CommGroup M] (α : G → G → M) (x : G) :
    commPairing α x x = 1 := by
  simp [commPairing]

/-- `commPairing α y x = (commPairing α x y)⁻¹`. -/
theorem commPairing_skew {G M : Type*} [CommGroup M] (α : G → G → M) (x y : G) :
    commPairing α y x = (commPairing α x y)⁻¹ := by
  simp [commPairing]

/-- For any multiplicative 2-cocycle `α` on an abelian group `G`, `commPairing α` is
multiplicative in the first argument. -/
theorem commPairing_add_left {G M : Type*} [AddCommGroup G] [CommGroup M]
    {α : G → G → M} (hα : IsMultTwoCocycle α) (x y z : G) :
    commPairing α (x + y) z = commPairing α x z * commPairing α y z := by
  have h1 := hα x y z
  have h2 := hα x z y
  have h3 := hα z x y
  rw [add_comm z y] at h2
  rw [add_comm z x] at h3
  have hprod :
      (α (x + y) z * α x y) * (α z y * α x (y + z)) * (α (x + z) y * α z x) =
      (α y z * α x (y + z)) * (α (x + z) y * α x z) * (α x y * α z (x + y)) := by
    rw [← h1, h2, ← h3]
  have hsimp :
      (α (x + y) z * α z y * α z x) * (α x y * α x (y + z) * α (x + z) y) =
      (α y z * α x z * α z (x + y)) * (α x y * α x (y + z) * α (x + z) y) := by
    calc
      (α (x + y) z * α z y * α z x) * (α x y * α x (y + z) * α (x + z) y)
        = (α (x + y) z * α x y) * (α z y * α x (y + z)) * (α (x + z) y * α z x) := by ac_rfl
      _ = (α y z * α x (y + z)) * (α (x + z) y * α x z) * (α x y * α z (x + y)) := hprod
      _ = (α y z * α x z * α z (x + y)) * (α x y * α x (y + z) * α (x + z) y) := by ac_rfl
  have heq := mul_right_cancel hsimp
  simp only [commPairing]
  apply mul_right_cancel (b := α z (x + y) * α z x * α z y)
  calc
    α (x + y) z * (α z (x + y))⁻¹ * (α z (x + y) * α z x * α z y)
      = α (x + y) z * ((α z (x + y))⁻¹ * α z (x + y)) * α z x * α z y := by ac_rfl
    _ = α (x + y) z * α z y * α z x := by rw [inv_mul_cancel, mul_one]; ac_rfl
    _ = α y z * α x z * α z (x + y) := heq
    _ = (α x z * (α z x)⁻¹ * α z x) * (α y z * (α z y)⁻¹ * α z y) * α z (x + y) := by
        rw [inv_mul_cancel_right, inv_mul_cancel_right]; ac_rfl
    _ = α x z * (α z x)⁻¹ * (α y z * (α z y)⁻¹) * (α z (x + y) * α z x * α z y) := by ac_rfl

/-- Right multiplicativity of `commPairing` for any multiplicative 2-cocycle on an abelian group. -/
theorem commPairing_add_right {G M : Type*} [AddCommGroup G] [CommGroup M]
    {α : G → G → M} (hα : IsMultTwoCocycle α) (x y z : G) :
    commPairing α x (y + z) = commPairing α x y * commPairing α x z := by
  rw [commPairing_skew, commPairing_add_left hα y z x, mul_inv,
    ← commPairing_skew, ← commPairing_skew]

/-- `commPairing` on `0` vanishes (equals `1`). -/
theorem commPairing_zero_left {G M : Type*} [AddCommGroup G] [CommGroup M]
    {α : G → G → M} (hα : IsMultTwoCocycle α) (y : G) :
    commPairing α 0 y = 1 := by
  have h := commPairing_add_left hα 0 0 y
  rw [zero_add] at h
  exact mul_left_cancel (h.symm.trans (mul_one _).symm)

/-- `commPairing` on `z • x` is the `z`-th power. -/
theorem commPairing_zsmul_left {G M : Type*} [AddCommGroup G] [CommGroup M]
    {α : G → G → M} (hα : IsMultTwoCocycle α) (n : ℤ) (x y : G) :
    commPairing α (n • x) y = (commPairing α x y) ^ n := by
  let φ : Multiplicative ℤ →* M :=
    { toFun := fun m => commPairing α (m.toAdd • x) y
      map_one' := by simpa using commPairing_zero_left hα y
      map_mul' := fun a b => by
        change commPairing α ((a.toAdd + b.toAdd) • x) y = _
        rw [add_zsmul, commPairing_add_left hα] }
  simpa [φ] using φ.map_zpow (Multiplicative.ofAdd (1 : ℤ)) n

/-- `commPairing` on `z • y` is the `z`-th power. -/
theorem commPairing_zsmul_right {G M : Type*} [AddCommGroup G] [CommGroup M]
    {α : G → G → M} (hα : IsMultTwoCocycle α) (n : ℤ) (x y : G) :
    commPairing α x (n • y) = (commPairing α x y) ^ n := by
  rw [commPairing_skew, commPairing_zsmul_left hα, ← inv_zpow, ← commPairing_skew]

/-- On `Λ`, the entire commutator pairing of any multiplicative 2-cocycle `α` is determined by
its single value on `(basisVec₁, basisVec₂)`:
`commPairing α u v = (commPairing α basisVec₁ basisVec₂) ^ (-latticeForm u v)`. -/
theorem commPairing_radialLattice_eq_zpow {M : Type*} [CommGroup M]
    {α : ↥RadialLat → ↥RadialLat → M} (hα : IsMultTwoCocycle α) (u v : ↥RadialLat) :
    commPairing α u v = (commPairing α basisVec₁ basisVec₂) ^ (-latticeForm u v) := by
  set p := radialLatticeEquiv u
  set q := radialLatticeEquiv v
  have hu : u = p.1 • basisVec₁ + p.2 • basisVec₂ := radialLattice_decomp u
  have hv : v = q.1 • basisVec₁ + q.2 • basisVec₂ := radialLattice_decomp v
  have hl : -latticeForm u v = detPair p q := by
    rw [latticeForm_eq_neg_detPair_equiv, neg_neg]
  rw [hl]
  conv_lhs => rw [hu, hv]
  rw [commPairing_add_left hα, commPairing_add_right hα, commPairing_add_right hα,
    commPairing_zsmul_left hα, commPairing_zsmul_right hα, commPairing_self, one_zpow, one_zpow,
    one_mul, commPairing_zsmul_left hα, commPairing_zsmul_right hα,
    commPairing_zsmul_left hα, commPairing_zsmul_right hα,
    commPairing_zsmul_left hα, commPairing_zsmul_right hα, commPairing_self, one_zpow, one_zpow,
    mul_one, commPairing_skew α basisVec₂ basisVec₁, inv_zpow, inv_zpow, ← zpow_mul, ← zpow_mul,
    ← zpow_neg, ← zpow_add]
  rw [inv_zpow, ← zpow_neg]
  congr 1
  simp only [detPair]
  ring

/-- The multiplicative 2-coboundary map viewed as a group homomorphism from 2-cochains to
`AssocCocycle R`. -/
def multCoboundary₂Hom (R : Type*) [CommRing R] :
    (↥RadialLat → ↥RadialLat → Rˣ) →* AssocCocycle R where
  toFun β := ⟨multCoboundary₂ β, isMultThreeCocycle_multCoboundary₂ β⟩
  map_one' := Subtype.ext (funext fun x => funext fun y => funext fun z => by
    simp [multCoboundary₂])
  map_mul' β₁ β₂ := Subtype.ext (funext fun x => funext fun y => funext fun z => by
    simp only [Subgroup.coe_mul, multCoboundary₂, Pi.mul_apply, mul_inv]
    ac_rfl)

/-- Surjectivity of `multCoboundary₂Hom`: reformulation of `RadialAssociator.associator_trivialize`
as exactness at `AssocCocycle R`. -/
theorem multCoboundary₂Hom_surjective (R : Type*) [CommRing R] :
    Function.Surjective (multCoboundary₂Hom R) := by
  rintro ⟨ω, hω⟩
  obtain ⟨β, hβ⟩ := associator_trivialize ω hω
  exact ⟨β, Subtype.ext hβ⟩

/-- The kernel of `multCoboundary₂Hom R` is precisely the subgroup of multiplicative 2-cocycles
on `Λ`. -/
theorem mem_ker_multCoboundary₂Hom_iff {R : Type*} [CommRing R]
    (β : ↥RadialLat → ↥RadialLat → Rˣ) :
    β ∈ (multCoboundary₂Hom R).ker ↔ IsMultTwoCocycle β := by
  rw [MonoidHom.mem_ker, isMultTwoCocycle_iff_multCoboundary₂_eq_one]
  exact Subtype.ext_iff

/-- Any two trivializations `β₁, β₂` of the same associator cocycle `ω` differ by a
multiplicative 2-cocycle. -/
theorem trivializations_div_isMultTwoCocycle {R : Type*} [CommRing R]
    {ω : ↥RadialLat → ↥RadialLat → ↥RadialLat → Rˣ}
    {β₁ β₂ : ↥RadialLat → ↥RadialLat → Rˣ}
    (h₁ : multCoboundary₂ β₁ = ω) (h₂ : multCoboundary₂ β₂ = ω) :
    IsMultTwoCocycle (β₁ / β₂) := by
  rw [← mem_ker_multCoboundary₂Hom_iff, MonoidHom.mem_ker, div_eq_mul_inv, map_mul, map_inv]
  have h12 : multCoboundary₂Hom R β₁ = multCoboundary₂Hom R β₂ := Subtype.ext (h₁.trans h₂.symm)
  rw [h12, mul_inv_cancel]

/-- Functorial pushforward of scalar associator cocycles along any ring homomorphism
`φ : R →+* S`. -/
def mapAssocCocycle {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) :
    AssocCocycle R →* AssocCocycle S where
  toFun ω :=
    ⟨fun x y z => Units.map φ.toMonoidHom (ω.val x y z), fun x y z w => by
      have h := ω.prop x y z w
      have hm := congrArg (Units.map φ.toMonoidHom) h
      simpa only [map_mul] using hm⟩
  map_one' := Subtype.ext (funext fun _ => funext fun _ => funext fun _ => map_one _)
  map_mul' ω₁ ω₂ := Subtype.ext (funext fun _ => funext fun _ => funext fun _ => map_mul _ _ _)

/-- `mapAssocCocycle` commutes with `multCoboundary₂Hom`. -/
theorem mapAssocCocycle_multCoboundary₂Hom {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) (β : ↥RadialLat → ↥RadialLat → Rˣ) :
    mapAssocCocycle φ (multCoboundary₂Hom R β) =
      multCoboundary₂Hom S (fun x y => Units.map φ.toMonoidHom (β x y)) := by
  apply Subtype.ext
  funext x y z
  simp [mapAssocCocycle, multCoboundary₂Hom, multCoboundary₂, map_mul, map_inv]

/-- Formal vanishing of `H³(Λ, Rˣ)`: the quotient of `AssocCocycle R` by the range of
`multCoboundary₂Hom R` is a `Subsingleton`. -/
theorem assocCocycle_quotient_subsingleton (R : Type*) [CommRing R] :
    Subsingleton (AssocCocycle R ⧸ (multCoboundary₂Hom R).range) := by
  have htop : (multCoboundary₂Hom R).range = ⊤ :=
    MonoidHom.range_eq_top.mpr (multCoboundary₂Hom_surjective R)
  refine ⟨fun a b => ?_⟩
  induction a using QuotientGroup.induction_on with
  | H a =>
    induction b using QuotientGroup.induction_on with
    | H b =>
      exact QuotientGroup.eq.mpr (by rw [htop]; trivial)

/-! ### 2.3 Complete classification of symmetric 2-cocycles on `ℤ²` and `Λ` -/

/-- Every symmetric additive 2-cocycle on `ℤ × ℤ` is a 1-coboundary. -/
theorem exists_coboundary₁_intProd_of_symm {A : Type*} [AddCommGroup A]
    (α : (ℤ × ℤ) → (ℤ × ℤ) → A) (hα : IsTwoCocycle α) (hsym : ∀ u v, α u v = α v u) :
    ∃ f : (ℤ × ℤ) → A, coboundary₁ f = α := by
  -- Step 1: kill α on ℤ × {0}
  have hα₁ : IsTwoCocycle (fun x y : ℤ => α (x, 0) (y, 0)) := fun x y z => by
    simpa using hα (x, 0) (y, 0) (z, 0)
  obtain ⟨f₁, hf₁⟩ := exists_coboundary_int_two _ hα₁
  let g₁ : (ℤ × ℤ) → A := fun p => f₁ p.1
  let α₁ : (ℤ × ℤ) → (ℤ × ℤ) → A := fun u v => α u v - coboundary₁ g₁ u v
  have hα₁_coc : IsTwoCocycle α₁ := fun u v w => by
    have c1 := hα u v w
    have c2 := isTwoCocycle_coboundary₁ g₁ u v w
    simp only [α₁]
    calc
      (α v w - coboundary₁ g₁ v w) - (α (u + v) w - coboundary₁ g₁ (u + v) w) +
          (α u (v + w) - coboundary₁ g₁ u (v + w)) - (α u v - coboundary₁ g₁ u v)
        = (α v w - α (u + v) w + α u (v + w) - α u v) -
          (coboundary₁ g₁ v w - coboundary₁ g₁ (u + v) w +
            coboundary₁ g₁ u (v + w) - coboundary₁ g₁ u v) := by abel
      _ = 0 := by rw [c1, c2, sub_self]
  have hα₁_sym : ∀ u v, α₁ u v = α₁ v u := fun u v => by
    simp only [α₁, coboundary₁, hsym u v, add_comm u v]
    abel
  have hα₁_x : ∀ x y : ℤ, α₁ (x, 0) (y, 0) = 0 := fun x y => by
    have hxy := congrFun (congrFun hf₁ x) y
    simp only [α₁, coboundary₁, g₁, Prod.fst_add] at hxy ⊢
    rw [hxy, sub_self]
  -- Step 2: kill α₁ on {0} × ℤ
  have hα₂_int : IsTwoCocycle (fun x y : ℤ => α₁ (0, x) (0, y)) := fun x y z => by
    simpa using hα₁_coc (0, x) (0, y) (0, z)
  obtain ⟨f₂, hf₂⟩ := exists_coboundary_int_two _ hα₂_int
  have hf₂_zero : f₂ 0 = 0 := by
    have h0 := congrFun (congrFun hf₂ 0) 0
    have h00 := hα₁_x 0 0
    simp only [coboundary₁, add_zero, sub_self, zero_add] at h0
    exact h0.trans h00
  let g₂ : (ℤ × ℤ) → A := fun p => f₂ p.2
  let α₂ : (ℤ × ℤ) → (ℤ × ℤ) → A := fun u v => α₁ u v - coboundary₁ g₂ u v
  have hα₂_coc : IsTwoCocycle α₂ := fun u v w => by
    have c1 := hα₁_coc u v w
    have c2 := isTwoCocycle_coboundary₁ g₂ u v w
    simp only [α₂]
    calc
      (α₁ v w - coboundary₁ g₂ v w) - (α₁ (u + v) w - coboundary₁ g₂ (u + v) w) +
          (α₁ u (v + w) - coboundary₁ g₂ u (v + w)) - (α₁ u v - coboundary₁ g₂ u v)
        = (α₁ v w - α₁ (u + v) w + α₁ u (v + w) - α₁ u v) -
          (coboundary₁ g₂ v w - coboundary₁ g₂ (u + v) w +
            coboundary₁ g₂ u (v + w) - coboundary₁ g₂ u v) := by abel
      _ = 0 := by rw [c1, c2, sub_self]
  have hα₂_sym : ∀ u v, α₂ u v = α₂ v u := fun u v => by
    simp only [α₂, coboundary₁, hα₁_sym u v, add_comm u v]
    abel
  have hα₂_x : ∀ x y : ℤ, α₂ (x, 0) (y, 0) = 0 := fun x y => by
    simp [α₂, coboundary₁, g₂, hα₁_x, hf₂_zero]
  have hα₂_y : ∀ x y : ℤ, α₂ (0, x) (0, y) = 0 := fun x y => by
    have hxy := congrFun (congrFun hf₂ x) y
    simp only [α₂, coboundary₁, g₂, Prod.snd_add] at hxy ⊢
    rw [hxy, sub_self]
  -- Step 3: express α₂ explicitly as coboundary₁ (-h) where h (x, y) = α₂ (x, 0) (0, y)
  let h : (ℤ × ℤ) → A := fun p => -α₂ (p.1, 0) (0, p.2)
  have hleft : ∀ x₁ x₂ y : ℤ,
      α₂ (x₁, 0) (x₂, y) = α₂ (x₁ + x₂, 0) (0, y) - α₂ (x₂, 0) (0, y) := by
    intro x₁ x₂ y
    have hc := hα₂_coc (x₁, 0) (x₂, 0) (0, y)
    have hsum1 : ((x₁, 0) : ℤ × ℤ) + (x₂, 0) = (x₁ + x₂, 0) := by ext <;> simp
    have hsum2 : ((x₂, 0) : ℤ × ℤ) + (0, y) = (x₂, y) := by ext <;> simp
    rw [hsum1, hsum2, hα₂_x] at hc
    calc
      α₂ (x₁, 0) (x₂, y)
        = (α₂ (x₂, 0) (0, y) - α₂ (x₁ + x₂, 0) (0, y) + α₂ (x₁, 0) (x₂, y) - 0) +
            α₂ (x₁ + x₂, 0) (0, y) - α₂ (x₂, 0) (0, y) := by abel
      _ = α₂ (x₁ + x₂, 0) (0, y) - α₂ (x₂, 0) (0, y) := by rw [hc]; abel
  have hright : ∀ x y₁ y₂ : ℤ,
      α₂ (0, y₁) (x, y₂) = α₂ (x, 0) (0, y₁ + y₂) - α₂ (x, 0) (0, y₂) := by
    intro x y₁ y₂
    rw [hα₂_sym (0, y₁) (x, y₂)]
    have hc := hα₂_coc (x, 0) (0, y₂) (0, y₁)
    have hsum1 : ((x, 0) : ℤ × ℤ) + (0, y₂) = (x, y₂) := by ext <;> simp
    have hsum2 : ((0, y₂) : ℤ × ℤ) + (0, y₁) = (0, y₁ + y₂) := by ext <;> simp [add_comm]
    rw [hsum1, hsum2, hα₂_y] at hc
    calc
      α₂ (x, y₂) (0, y₁)
        = -(0 - α₂ (x, y₂) (0, y₁) + α₂ (x, 0) (0, y₁ + y₂) - α₂ (x, 0) (0, y₂)) +
            α₂ (x, 0) (0, y₁ + y₂) - α₂ (x, 0) (0, y₂) := by abel
      _ = α₂ (x, 0) (0, y₁ + y₂) - α₂ (x, 0) (0, y₂) := by rw [hc]; abel
  have hα₂_eq : coboundary₁ h = α₂ := by
    funext ⟨x₁, y₁⟩ ⟨x₂, y₂⟩
    have hc := hα₂_coc (x₁, 0) (0, y₁) (x₂, y₂)
    have hsum1 : ((x₁, 0) : ℤ × ℤ) + (0, y₁) = (x₁, y₁) := by ext <;> simp
    have hsum2 : ((0, y₁) : ℤ × ℤ) + (x₂, y₂) = (x₂, y₁ + y₂) := by ext <;> simp
    rw [hsum1, hsum2, hright x₂ y₁ y₂, hleft x₁ x₂ (y₁ + y₂)] at hc
    simp only [coboundary₁, h, Prod.fst_add, Prod.snd_add]
    calc
      -α₂ (x₂, 0) (0, y₂) - -α₂ (x₁ + x₂, 0) (0, y₁ + y₂) + -α₂ (x₁, 0) (0, y₁)
        = (α₂ (x₂, 0) (0, y₁ + y₂) - α₂ (x₂, 0) (0, y₂) - α₂ (x₁, y₁) (x₂, y₂) +
            (α₂ (x₁ + x₂, 0) (0, y₁ + y₂) - α₂ (x₂, 0) (0, y₁ + y₂)) -
            α₂ (x₁, 0) (0, y₁)) + α₂ (x₁, y₁) (x₂, y₂) := by abel
      _ = α₂ (x₁, y₁) (x₂, y₂) := by rw [hc]; abel
  refine ⟨g₁ + g₂ + h, ?_⟩
  funext u v
  have h2 := congrFun (congrFun hα₂_eq u) v
  simp only [α₂, α₁, coboundary₁, Pi.add_apply] at h2 ⊢
  calc
    (g₁ v + g₂ v + h v) - (g₁ (u + v) + g₂ (u + v) + h (u + v)) + (g₁ u + g₂ u + h u)
      = (g₁ v - g₁ (u + v) + g₁ u) + (g₂ v - g₂ (u + v) + g₂ u) +
        (h v - h (u + v) + h u) := by abel
    _ = (g₁ v - g₁ (u + v) + g₁ u) + (g₂ v - g₂ (u + v) + g₂ u) +
        (α u v - (g₁ v - g₁ (u + v) + g₁ u) - (g₂ v - g₂ (u + v) + g₂ u)) := by rw [h2]
    _ = α u v := by abel

/-- **Classification of 1-coboundaries on `Λ`**: a multiplicative 2-cocycle `α : Λ → Λ → M`
is a multiplicative 1-coboundary iff it is symmetric (`∀ x y, α x y = α y x`). -/
theorem exists_multCoboundary₁_radialLattice_iff_symm {M : Type*} [CommGroup M]
    {α : ↥RadialLat → ↥RadialLat → M} (hα : IsMultTwoCocycle α) :
    (∃ f : ↥RadialLat → M, multCoboundary₁ f = α) ↔ ∀ x y, α x y = α y x := by
  constructor
  · rintro ⟨f, rfl⟩ x y
    simp only [multCoboundary₁, add_comm y x]
    ac_rfl
  · intro hsym
    let α' : (ℤ × ℤ) → (ℤ × ℤ) → Additive M :=
      fun p q => Additive.ofMul (α (radialLatticeEquiv.symm p) (radialLatticeEquiv.symm q))
    have hα'_coc : IsTwoCocycle α' := by
      intro p q r
      have hadd := (isMultTwoCocycle_iff_additive α).mp hα
        (radialLatticeEquiv.symm p) (radialLatticeEquiv.symm q) (radialLatticeEquiv.symm r)
      simpa only [α', map_add] using hadd
    have hα'_sym : ∀ p q, α' p q = α' q p := fun p q =>
      congrArg Additive.ofMul (hsym _ _)
    obtain ⟨f', hf'⟩ := exists_coboundary₁_intProd_of_symm α' hα'_coc hα'_sym
    refine ⟨fun x => Additive.toMul (f' (radialLatticeEquiv x)), ?_⟩
    rw [multCoboundary₁_eq_iff_additive]
    funext x y
    have hxy := congrFun (congrFun hf' (radialLatticeEquiv x)) (radialLatticeEquiv y)
    simpa only [coboundary₁, α', map_add, AddEquiv.symm_apply_apply, ofMul_toMul] using hxy

/-- A multiplicative 2-cocycle `α` on `Λ` is a multiplicative 1-coboundary iff its commutator
pairing vanishes on the single basis pair `(basisVec₁, basisVec₂)`. -/
theorem exists_multCoboundary₁_radialLattice_iff_commPairing_basis {M : Type*} [CommGroup M]
    {α : ↥RadialLat → ↥RadialLat → M} (hα : IsMultTwoCocycle α) :
    (∃ f : ↥RadialLat → M, multCoboundary₁ f = α) ↔
      commPairing α basisVec₁ basisVec₂ = 1 := by
  rw [exists_multCoboundary₁_radialLattice_iff_symm hα]
  constructor
  · intro hsym
    simp [commPairing, hsym basisVec₁ basisVec₂]
  · intro h1 x y
    have hc := commPairing_radialLattice_eq_zpow hα x y
    rw [h1, one_zpow] at hc
    exact mul_inv_eq_one.mp hc

/-- Two multiplicative 2-cocycles `α₁, α₂` on `Λ` are cohomologous (differ by a 1-coboundary)
iff their commutator values on `(basisVec₁, basisVec₂)` coincide. -/
theorem multTwoCocycle_cohomologous_iff {M : Type*} [CommGroup M]
    {α₁ α₂ : ↥RadialLat → ↥RadialLat → M}
    (h₁ : IsMultTwoCocycle α₁) (h₂ : IsMultTwoCocycle α₂) :
    (∃ f : ↥RadialLat → M, α₁ = α₂ * multCoboundary₁ f) ↔
      commPairing α₁ basisVec₁ basisVec₂ = commPairing α₂ basisVec₁ basisVec₂ := by
  have hdiv : IsMultTwoCocycle (α₁ / α₂) := by
    intro x y z
    simp only [Pi.div_apply, div_eq_mul_inv]
    have e1 := h₁ x y z
    have e2 := h₂ x y z
    calc
      α₁ y z * (α₂ y z)⁻¹ * (α₁ x (y + z) * (α₂ x (y + z))⁻¹)
        = (α₁ y z * α₁ x (y + z)) * (α₂ y z * α₂ x (y + z))⁻¹ := by
          rw [mul_inv]; ac_rfl
      _ = (α₁ (x + y) z * α₁ x y) * (α₂ (x + y) z * α₂ x y)⁻¹ := by rw [e1, e2]
      _ = α₁ (x + y) z * (α₂ (x + y) z)⁻¹ * (α₁ x y * (α₂ x y)⁻¹) := by
          rw [mul_inv]; ac_rfl
  have hiff := exists_multCoboundary₁_radialLattice_iff_commPairing_basis hdiv
  have hcomm : commPairing (α₁ / α₂) basisVec₁ basisVec₂ =
      commPairing α₁ basisVec₁ basisVec₂ * (commPairing α₂ basisVec₁ basisVec₂)⁻¹ := by
    simp only [commPairing, Pi.div_apply, div_eq_mul_inv, mul_inv, inv_inv]
    simp [mul_assoc, mul_left_comm, mul_comm]
  rw [hcomm, mul_inv_eq_one] at hiff
  rw [← hiff]
  constructor
  · rintro ⟨f, hf⟩
    refine ⟨f, ?_⟩
    rw [hf, mul_div_cancel_left]
  · rintro ⟨f, hf⟩
    refine ⟨f, ?_⟩
    rw [hf, mul_div_cancel]

/-- A multiplicative 2-cocycle `α : Λ → Λ → Rˣ` is cohomologous to the radial quantum-torus
factor set `(a, b) ↦ u ^ latticeForm a b` iff `commPairing α basisVec₁ basisVec₂ = u ^ (-2)`. -/
theorem radialFactorSet_cohomologous_iff {R : Type*} [CommRing R] (u : Rˣ)
    {α : ↥RadialLat → ↥RadialLat → Rˣ} (hα : IsMultTwoCocycle α) :
    (∃ f : ↥RadialLat → Rˣ, α = (fun a b => u ^ (latticeForm a b)) * multCoboundary₁ f) ↔
      commPairing α basisVec₁ basisVec₂ = u ^ (-2 : ℤ) := by
  rw [multTwoCocycle_cohomologous_iff hα (isMultTwoCocycle_radialFactorSet u),
    commPairing_radialFactorSet]
  have h : detPair basisVec₁.val basisVec₂.val = -2 := by
    rw [← two_mul_latticeForm_eq_detPair, latticeForm_basis]
    norm_num
  rw [h]

/-- **Package 2 (`RadialQuantumTorusAssociatorPackage`)**: bundles the radial quantum torus
`RadialTorus R u`, its `ℤ²`-torus equivalence, `SL(2, ℤ)`-automorphism action, trivialization
exact sequence `Z² → C² → Z³ → 1`, and 2-cocycle commutator classification. -/
structure RadialQuantumTorusAssociatorPackage (R : Type*) [CommRing R] (u : Rˣ) where
  /-- Isomorphism `RadialTorus R u ≃ₐ[R] QuantumTorus R (ℤ × ℤ) u⁻¹ stdDetForm`. -/
  intProdEquiv : RadialTorus R u ≃ₐ[R] TauCeti.QuantumTorus R (ℤ × ℤ) u⁻¹ stdDetForm
  /-- `SL(2, ℤ)`-automorphism action on `RadialTorus R u`. -/
  sl2AutAction : Matrix.SpecialLinearGroup (Fin 2) ℤ → (RadialTorus R u ≃ₐ[R] RadialTorus R u)
  /-- Surjectivity of `multCoboundary₂Hom R` (`H³(Λ, Rˣ) = 0`). -/
  h3_surjective : Function.Surjective (multCoboundary₂Hom R)
  /-- Exact triviality of the quotient `AssocCocycle R ⧸ range (multCoboundary₂Hom R)`. -/
  h3_quotient_trivial : Subsingleton (AssocCocycle R ⧸ (multCoboundary₂Hom R).range)
  /-- The radial quantum-torus factor set lies in the kernel of `multCoboundary₂Hom R`. -/
  factorSet_in_ker : (fun a b : ↥RadialLat => u ^ (latticeForm a b)) ∈ (multCoboundary₂Hom R).ker

/-- Canonical construction of `RadialQuantumTorusAssociatorPackage` for any commutative ring `R`
and unit `u : Rˣ`. -/
def RadialQuantumTorusAssociatorPackage.canonical (R : Type*) [CommRing R] (u : Rˣ) :
    RadialQuantumTorusAssociatorPackage R u where
  intProdEquiv := radialTorusEquivIntProd R u
  sl2AutAction := sl2Aut u
  h3_surjective := multCoboundary₂Hom_surjective R
  h3_quotient_trivial := assocCocycle_quotient_subsingleton R
  factorSet_in_ker :=
    (mem_ker_multCoboundary₂Hom_iff _).mpr (isMultTwoCocycle_radialFactorSet u)

end RadialQuantumTorusCohomology

/-!
## Section 3: Horizontal Poles, Iterated Localization, Exhaustive Filtrations,
and Length-Zero Reduction
-/

section HorizontalFiltrationAndPoles

/-! ### 3.1 Connection calculus and horizontal submodules -/

section ConnectionCalculus

variable {R A L : Type*} [CommRing R] [CommRing A] [Algebra R A]
  [AddCommGroup L] [Module A L] [Module R L] [IsScalarTower R A L]

/-- The horizontal vectors `ker δ` of a `D`-connection `δ : L →+ L` form an `R`-submodule of `L`,
since every `R`-derivation vanishes on `algebraMap R A r`. -/
def horizontalSubmodule (D : Derivation R A A) {δ : L →+ L} (hδ : IsLeibniz D δ) :
    Submodule R L where
  carrier := {y | δ y = 0}
  zero_mem' := map_zero δ
  add_mem' {x y} hx hy := by
    change δ (x + y) = 0
    rw [map_add, hx, hy, add_zero]
  smul_mem' r {y} hy := by
    change δ (r • y) = 0
    rw [← algebraMap_smul A r y, hδ, D.map_algebraMap, zero_smul, zero_add, hy, smul_zero]

/-- Membership in `horizontalSubmodule D hδ` is vanishing of `δ`. -/
@[simp]
theorem mem_horizontalSubmodule_iff {D : Derivation R A A} {δ : L →+ L} (hδ : IsLeibniz D δ)
    (y : L) : y ∈ horizontalSubmodule D hδ ↔ δ y = 0 :=
  Iff.rfl

omit [Module R L] [IsScalarTower R A L] in
/-- Transport of a `D`-connection along an `A`-linear equivalence `e : L ≃ₗ[A] L'`. -/
theorem isLeibniz_conj {L' : Type*} [AddCommGroup L'] [Module A L']
    {D : Derivation R A A} {δ : L →+ L} (hδ : IsLeibniz D δ) (e : L ≃ₗ[A] L') :
    IsLeibniz D ((e.toAddEquiv.toAddMonoidHom.comp δ).comp e.symm.toAddEquiv.toAddMonoidHom) := by
  intro a y
  change e (δ (e.symm (a • y))) = D a • y + a • e (δ (e.symm y))
  rw [map_smul, hδ, map_add, map_smul, map_smul, LinearEquiv.apply_symm_apply]

/-- Restriction of a `D`-connection to a `δ`-stable `A`-submodule `N ≤ L`. -/
def restrictConnection {δ : L →+ L} (N : Submodule A L) (hN : ∀ y ∈ N, δ y ∈ N) :
    ↥N →+ ↥N where
  toFun y := ⟨δ y.val, hN y.val y.prop⟩
  map_zero' := Subtype.ext (map_zero δ)
  map_add' x y := Subtype.ext (map_add δ x.val y.val)

omit [Module R L] [IsScalarTower R A L] in
/-- The restricted connection on a `δ`-stable `A`-submodule satisfies the Leibniz rule. -/
theorem isLeibniz_restrictConnection {D : Derivation R A A} {δ : L →+ L} (hδ : IsLeibniz D δ)
    (N : Submodule A L) (hN : ∀ y ∈ N, δ y ∈ N) :
    IsLeibniz D (restrictConnection N hN) := by
  intro a y
  apply Subtype.ext
  exact hδ a y.val

/-- Product of two `D`-connections on `L₁ × L₂` is a `D`-connection. -/
theorem isLeibniz_prod {L₁ L₂ : Type*} [AddCommGroup L₁] [Module A L₁]
    [AddCommGroup L₂] [Module A L₂] {D : Derivation R A A}
    {δ₁ : L₁ →+ L₁} {δ₂ : L₂ →+ L₂} (h₁ : IsLeibniz D δ₁) (h₂ : IsLeibniz D δ₂) :
    IsLeibniz D (AddMonoidHom.prodMap δ₁ δ₂) := by
  intro a y
  ext
  · exact h₁ a y.1
  · exact h₂ a y.2

omit [Module R L] [IsScalarTower R A L] in
/-- Adding an `A`-linear endomorphism to a `D`-connection yields a `D`-connection. -/
theorem isLeibniz_add_linearMap {D : Derivation R A A} {δ : L →+ L} (hδ : IsLeibniz D δ)
    (φ : L →ₗ[A] L) :
    IsLeibniz D (δ + φ.toAddMonoidHom) := by
  intro a y
  change δ (a • y) + φ (a • y) = D a • y + a • (δ y + φ y)
  rw [hδ, map_smul, smul_add]
  abel

/-- The difference of two `D`-connections on `L` is `A`-linear. -/
def subConnectionLinearMap {D : Derivation R A A} {δ₁ δ₂ : L →+ L}
    (h₁ : IsLeibniz D δ₁) (h₂ : IsLeibniz D δ₂) : L →ₗ[A] L where
  toFun y := δ₁ y - δ₂ y
  map_add' x y := by simp only [map_add]; abel
  map_smul' a y := by
    change δ₁ (a • y) - δ₂ (a • y) = a • (δ₁ y - δ₂ y)
    rw [h₁, h₂, smul_sub]
    abel

omit [Module R L] [IsScalarTower R A L] in
/-- Uniqueness of a compatible `D`-connection on a localization `ι : L →ₗ[A] L'` away from `s`. -/
theorem eq_of_isLeibniz_localized {D : Derivation R A A} {δ : L →+ L}
    {s : A} {L' : Type*} [AddCommGroup L'] [Module A L']
    (ι : L →ₗ[A] L') [IsLocalizedModule.Away s ι]
    {δ₁ δ₂ : L' →+ L'} (h₁ : IsLeibniz D δ₁) (h₂ : IsLeibniz D δ₂)
    (hι₁ : ∀ y, δ₁ (ι y) = ι (δ y)) (hι₂ : ∀ y, δ₂ (ι y) = ι (δ y)) :
    δ₁ = δ₂ := by
  have hs' : ∀ n : ℕ, Function.Injective (s ^ n • · : L' → L') := fun n x₁ x₂ h => by
    have hu := IsLocalizedModule.map_units (S := .powers s) ι ⟨s ^ n, n, rfl⟩
    apply ((Module.End.isUnit_iff _).1 hu).injective
    simp only [Module.algebraMap_end_apply]
    exact h
  ext z
  obtain ⟨m, y, hy⟩ := IsLocalizedModule.Away.surj ι s z
  apply hs' m
  have h1 : δ₁ (s ^ m • z) = D (s ^ m) • z + s ^ m • δ₁ z := h₁ (s ^ m) z
  have h2 : δ₂ (s ^ m • z) = D (s ^ m) • z + s ^ m • δ₂ z := h₂ (s ^ m) z
  have heq : δ₁ (s ^ m • z) = δ₂ (s ^ m • z) := by
    rw [hy, hι₁, hι₂]
  rw [h1, h2] at heq
  exact add_left_cancel heq

end ConnectionCalculus

/-! ### 3.2 Pole removal isomorphism and multi-step iterated localization -/

section IteratedPoleRemoval

variable {R A L : Type*} [CommRing R] [CommRing A] [Algebra R A] [Algebra ℚ A]
  [AddCommGroup L] [Module A L] [Module R L] [IsScalarTower R A L]

/-- Under the pole-removal hypotheses of `HorizontalPoles.mem_range_of_horizontal`, the
localization map `ι : L →ₗ[A] L'` restricts to an `R`-linear isomorphism between horizontal
submodules `horizontalSubmodule D hδ ≃ₗ[R] horizontalSubmodule D hδ'`. -/
def horizontalEquivOfLocalized {D : Derivation R A A} {δ : L →+ L} (hδ : IsLeibniz D δ)
    {s : A} (hs : IsSMulRegular L s) (hDs : IsSMulRegular (QuotSMulTop s L) (D s))
    {L' : Type*} [AddCommGroup L'] [Module A L'] [Module R L'] [IsScalarTower R A L']
    {δ' : L' →+ L'} (hδ' : IsLeibniz D δ') (ι : L →ₗ[A] L') [IsLocalizedModule.Away s ι]
    (hι : ∀ y, δ' (ι y) = ι (δ y)) :
    horizontalSubmodule D hδ ≃ₗ[R] horizontalSubmodule D hδ' := by
  have hinj : Function.Injective ι := fun x₁ x₂ h => by
    obtain ⟨n, hn⟩ := IsLocalizedModule.Away.exists_of_eq s h
    exact (hs.pow n) hn
  refine LinearEquiv.ofBijective
    { toFun := fun y => ⟨ι y.val, by
        change δ' (ι y.val) = 0
        rw [hι, y.prop, map_zero]⟩
      map_add' := fun x y => Subtype.ext (map_add ι x.val y.val)
      map_smul' := fun r y => Subtype.ext (by
        change ι (r • y.val) = r • ι y.val
        rw [← algebraMap_smul A r, map_smul, algebraMap_smul]) }
    ⟨fun x y h => Subtype.ext (hinj (congrArg Subtype.val h)), fun z => ?_⟩
  obtain ⟨y, hy⟩ := mem_range_of_horizontal hδ hs hDs hδ' ι hι z.prop
  have hy0 : δ y = 0 := hinj (by rw [← hι, hy, z.prop, map_zero])
  exact ⟨⟨y, hy0⟩, Subtype.ext hy⟩

omit [Module R L] [IsScalarTower R A L] in
/-- Two-step iterated pole removal ("undo the other inversions in reverse order", X l.6233):
if `ι₁ : L →ₗ[A] L₁` inverts `s₁` and `ι₂ : L₁ →ₗ[A] L₂` inverts `s₂`, both satisfying the
regularity conditions, then every horizontal vector of `L₂` lies in `range (ι₂ ∘ₗ ι₁)`. -/
theorem mem_range_of_horizontal_comp {D : Derivation R A A}
    {δ : L →+ L} (hδ : IsLeibniz D δ)
    {s₁ s₂ : A}
    {L₁ L₂ : Type*} [AddCommGroup L₁] [Module A L₁] [AddCommGroup L₂] [Module A L₂]
    {δ₁ : L₁ →+ L₁} (hδ₁ : IsLeibniz D δ₁) {δ₂ : L₂ →+ L₂} (hδ₂ : IsLeibniz D δ₂)
    (ι₁ : L →ₗ[A] L₁) [IsLocalizedModule.Away s₁ ι₁]
    (ι₂ : L₁ →ₗ[A] L₂) [IsLocalizedModule.Away s₂ ι₂]
    (hs₁ : IsSMulRegular L s₁) (hDs₁ : IsSMulRegular (QuotSMulTop s₁ L) (D s₁))
    (hs₂ : IsSMulRegular L₁ s₂) (hDs₂ : IsSMulRegular (QuotSMulTop s₂ L₁) (D s₂))
    (hι₁ : ∀ y, δ₁ (ι₁ y) = ι₁ (δ y)) (hι₂ : ∀ y, δ₂ (ι₂ y) = ι₂ (δ₁ y))
    {z : L₂} (hz : δ₂ z = 0) :
    z ∈ LinearMap.range (ι₂.comp ι₁) := by
  have hinj₂ : Function.Injective ι₂ := fun x₁ x₂ h => by
    obtain ⟨n, hn⟩ := IsLocalizedModule.Away.exists_of_eq s₂ h
    exact (hs₂.pow n) hn
  obtain ⟨y₁, hy₁⟩ := mem_range_of_horizontal hδ₁ hs₂ hDs₂ hδ₂ ι₂ hι₂ hz
  have hy₁0 : δ₁ y₁ = 0 := hinj₂ (by rw [← hι₂, hy₁, hz, map_zero])
  obtain ⟨y₀, hy₀⟩ := mem_range_of_horizontal hδ hs₁ hDs₁ hδ₁ ι₁ hι₁ hy₁0
  exact ⟨y₀, by rw [LinearMap.comp_apply, hy₀, hy₁]⟩

/-- Two-step iterated pole removal gives an `R`-linear isomorphism of horizontal submodules. -/
def horizontalEquivOfLocalizedComp {D : Derivation R A A}
    {δ : L →+ L} (hδ : IsLeibniz D δ)
    {s₁ s₂ : A}
    {L₁ L₂ : Type*} [AddCommGroup L₁] [Module A L₁] [Module R L₁] [IsScalarTower R A L₁]
    [AddCommGroup L₂] [Module A L₂] [Module R L₂] [IsScalarTower R A L₂]
    {δ₁ : L₁ →+ L₁} (hδ₁ : IsLeibniz D δ₁) {δ₂ : L₂ →+ L₂} (hδ₂ : IsLeibniz D δ₂)
    (ι₁ : L →ₗ[A] L₁) [IsLocalizedModule.Away s₁ ι₁]
    (ι₂ : L₁ →ₗ[A] L₂) [IsLocalizedModule.Away s₂ ι₂]
    (hs₁ : IsSMulRegular L s₁) (hDs₁ : IsSMulRegular (QuotSMulTop s₁ L) (D s₁))
    (hs₂ : IsSMulRegular L₁ s₂) (hDs₂ : IsSMulRegular (QuotSMulTop s₂ L₁) (D s₂))
    (hι₁ : ∀ y, δ₁ (ι₁ y) = ι₁ (δ y)) (hι₂ : ∀ y, δ₂ (ι₂ y) = ι₂ (δ₁ y)) :
    horizontalSubmodule D hδ ≃ₗ[R] horizontalSubmodule D hδ₂ :=
  (horizontalEquivOfLocalized hδ hs₁ hDs₁ hδ₁ ι₁ hι₁).trans
    (horizontalEquivOfLocalized hδ₁ hs₂ hDs₂ hδ₂ ι₂ hι₂)

/-- Inductive `n`-step pole removal along a chain of localizations `L₀ → L₁ → ⋯ → Lₙ`:
if every step satisfies the pole-removal regularity hypotheses, any horizontal vector in `Lₙ`
lifts to a horizontal vector in `L₀`. -/
theorem exists_horizontal_lift_chain {D : Derivation R A A} (n : ℕ)
    (M : Fin (n + 1) → Type*) [∀ i, AddCommGroup (M i)] [∀ i, Module A (M i)]
    (δ : ∀ i, M i →+ M i) (hδ : ∀ i, IsLeibniz D (δ i))
    (s : Fin n → A)
    (ι : ∀ i : Fin n, M i.castSucc →ₗ[A] M i.succ)
    [∀ i : Fin n, IsLocalizedModule.Away (s i) (ι i)]
    (hs : ∀ i : Fin n, IsSMulRegular (M i.castSucc) (s i))
    (hDs : ∀ i : Fin n, IsSMulRegular (QuotSMulTop (s i) (M i.castSucc)) (D (s i)))
    (hι : ∀ (i : Fin n) (y : M i.castSucc), δ i.succ (ι i y) = ι i (δ i.castSucc y)) :
    ∀ z : M (Fin.last n), δ (Fin.last n) z = 0 →
      ∃ y : M 0, δ 0 y = 0 ∧
        (∀ P : (k : Fin (n + 1)) → M k → Prop,
          P 0 y → (∀ (i : Fin n) (x : M i.castSucc), P i.castSucc x → P i.succ (ι i x)) →
          P (Fin.last n) z) := by
  induction n with
  | zero =>
    intro z hz
    exact ⟨z, hz, fun P h0 _ => h0⟩
  | succ k ih =>
    intro z hz
    have hlast : (Fin.last k).succ = Fin.last (k + 1) := rfl
    have hinj : Function.Injective (ι (Fin.last k)) := fun x₁ x₂ h => by
      obtain ⟨m, hm⟩ := IsLocalizedModule.Away.exists_of_eq (s (Fin.last k)) h
      exact ((hs (Fin.last k)).pow m) hm
    obtain ⟨w, hw⟩ := mem_range_of_horizontal (hδ (Fin.last k).castSucc) (hs (Fin.last k))
      (hDs (Fin.last k)) (hδ (Fin.last k).succ) (ι (Fin.last k)) (hι (Fin.last k)) hz
    have hz' : δ (Fin.last k).succ z = 0 := hz
    have hw0 : δ (Fin.last k).castSucc w = 0 :=
      hinj (by rw [← hι (Fin.last k), hw, hz', map_zero])
    obtain ⟨y, hy0, hP⟩ := ih (fun i => M i.castSucc) (fun i => δ i.castSucc)
      (fun i => hδ i.castSucc) (fun i => s i.castSucc) (fun i => ι i.castSucc)
      (fun i => hs i.castSucc) (fun i => hDs i.castSucc) (fun i => hι i.castSucc) w hw0
    refine ⟨y, hy0, fun P h0 hstep => ?_⟩
    have hprev := hP (fun i x => P i.castSucc x) h0 (fun i x hx => hstep i.castSucc x hx)
    have hfin := hstep (Fin.last k) w hprev
    exact hw ▸ hfin

end IteratedPoleRemoval

/-! ### 3.3 Filtration calculus bridging `HorizontalPoles` and `HorizontalLengthZero` -/

section FiltrationBridge

variable {L L' : Type*} [AddCommGroup L] [AddCommGroup L']

/-- Pulling back an exhaustive filtration along an injective additive homomorphism preserves
`IsExhaustiveFiltration`. -/
theorem isExhaustiveFiltration_comap {F : ℤ → AddSubgroup L'}
    (hF : IsExhaustiveFiltration F) {φ : L →+ L'} (hφ : Function.Injective φ) :
    IsExhaustiveFiltration (fun j => (F j).comap φ) where
  mono _ _ hle _ hx := hF.mono hle hx
  eq_bot := by
    ext y
    simp only [AddSubgroup.mem_comap, hF.eq_bot, AddSubgroup.mem_bot]
    exact ⟨fun h => hφ (h.trans (map_zero φ).symm), fun h => by rw [h, map_zero]⟩
  exhaustive y := hF.exhaustive (φ y)

/-- Converting a `ℕ`-indexed exhaustive increasing filtration with `F 0 = ⊥` to a `ℤ`-indexed
`IsExhaustiveFiltration` via `j ↦ if j < 0 then ⊥ else F (j.toNat + 1)`. -/
theorem isExhaustiveFiltration_of_nat {F : ℕ → AddSubgroup L}
    (hmono : Monotone F) (hex : ∀ y, ∃ m, y ∈ F m) :
    IsExhaustiveFiltration (fun j : ℤ => if j < 0 then ⊥ else F (j.toNat + 1)) where
  mono a b hab := by
    intro x hx
    dsimp only at hx ⊢
    split_ifs at hx ⊢ with hb ha ha
    · exact hx
    · omega
    · rw [AddSubgroup.mem_bot] at hx
      rw [hx]
      exact zero_mem _
    · exact hmono (by omega) hx
  eq_bot := by simp
  exhaustive y := by
    obtain ⟨m, hm⟩ := hex y
    refine ⟨m, ?_⟩
    have hge : ¬ ((m : ℤ) < 0) := by omega
    simp only [ite_eq_right hge]
    exact hmono (by omega) hm

/-- Restricting an `IsIncreasingGenerator` along an injective homomorphism intertwining the
connections preserves `IsIncreasingGenerator`. -/
theorem isIncreasingGenerator_comap {δ : L →+ L} {δ' : L' →+ L'} {F : ℤ → AddSubgroup L'}
    (hF : IsIncreasingGenerator δ' F) {φ : L →+ L'} (hφ : Function.Injective φ)
    (hcomm : ∀ y, φ (δ y) = δ' (φ y)) :
    IsIncreasingGenerator δ (fun j => (F j).comap φ) where
  toIsExhaustiveFiltration := isExhaustiveFiltration_comap hF.toIsExhaustiveFiltration hφ
  apply_mem j y hy := by
    change φ (δ y) ∈ F (j + 1)
    rw [hcomm]
    exact hF.apply_mem j (φ y) hy
  gr_injective j y hy hδy := by
    change φ y ∈ F (j - 1)
    apply hF.gr_injective j (φ y) hy
    rw [← hcomm]
    exact hδy

/-- Product of two increasing generators is an increasing generator for the product connection. -/
theorem isIncreasingGenerator_prod {δ₁ : L →+ L} {δ₂ : L' →+ L'}
    {F₁ : ℤ → AddSubgroup L} {F₂ : ℤ → AddSubgroup L'}
    (h₁ : IsIncreasingGenerator δ₁ F₁) (h₂ : IsIncreasingGenerator δ₂ F₂) :
    IsIncreasingGenerator (AddMonoidHom.prodMap δ₁ δ₂) (fun j => (F₁ j).prod (F₂ j)) where
  mono a b hab x hx := ⟨h₁.mono hab hx.1, h₂.mono hab hx.2⟩
  eq_bot := by
    ext ⟨x, y⟩
    simp [h₁.eq_bot, h₂.eq_bot]
  exhaustive p := by
    obtain ⟨j₁, hj₁⟩ := h₁.exhaustive p.1
    obtain ⟨j₂, hj₂⟩ := h₂.exhaustive p.2
    exact ⟨max j₁ j₂, h₁.mono (le_max_left _ _) hj₁, h₂.mono (le_max_right _ _) hj₂⟩
  apply_mem j p hp := ⟨h₁.apply_mem j p.1 hp.1, h₂.apply_mem j p.2 hp.2⟩
  gr_injective j p hp hδp := ⟨h₁.gr_injective j p.1 hp.1 hδp.1, h₂.gr_injective j p.2 hp.2 hδp.2⟩

/-- **Family embedding reduction to length zero** (combining
`HorizontalLengthZero.mem_zero_of_horizontal` and `noHorizontal_quotient_of_embedding`): if each
positive-length quotient `F m / F (m - 1)` embeds via `φ m` into a group `G m` whose connection
`δ' m` has no nonzero horizontal vectors in `T m`, then every horizontal vector in `S` lies in
`F 0`. -/
theorem mem_zero_of_horizontal_of_embeddings {F : ℕ → AddSubgroup L} (hmono : Monotone F)
    (hex : ∀ y, ∃ m, y ∈ F m) {δ : L →+ L} {S : AddSubgroup L}
    (G : ℕ → Type*) [∀ m, AddCommGroup (G m)] (δ' : ∀ m, G m →+ G m)
    (T : ∀ m, AddSubgroup (G m)) (φ : ∀ m, L →+ G m)
    (hker : ∀ m, 0 < m → ∀ y ∈ F m, φ m y = 0 ↔ y ∈ F (m - 1))
    (hδ : ∀ m, 0 < m → ∀ y ∈ F m, φ m (δ y) = δ' m (φ m y))
    (hST : ∀ m, 0 < m → ∀ y ∈ S, y ∈ F m → φ m y ∈ T m)
    (hT : ∀ m, 0 < m → ∀ z ∈ T m, δ' m z = 0 → z = 0)
    {y : L} (hyS : y ∈ S) (hy : δ y = 0) :
    y ∈ F 0 :=
  mem_zero_of_horizontal hmono hex
    (fun m hm _ hyS' hyF hδy =>
      noHorizontal_quotient_of_embedding hmono (φ m) (hker m hm) (hδ m hm) (hST m hm)
        (hT m hm) hyS' hyF hδy)
    hyS hy

/-- **Length-zero reduction from increasing-generator embeddings** (bridging
`HorizontalPoles.IsIncreasingGenerator` and `HorizontalLengthZero`): if each positive-length
quotient `F m / F (m - 1)` embeds into an `IsIncreasingGenerator`, every horizontal vector in `S`
lies in `F 0`. -/
theorem mem_zero_of_horizontal_of_increasing_embeddings {F : ℕ → AddSubgroup L} (hmono : Monotone F)
    (hex : ∀ y, ∃ m, y ∈ F m) {δ : L →+ L} {S : AddSubgroup L}
    (G : ℕ → Type*) [∀ m, AddCommGroup (G m)] (δ' : ∀ m, G m →+ G m)
    (FG : ∀ m, ℤ → AddSubgroup (G m))
    (hinc : ∀ m, 0 < m → IsIncreasingGenerator (δ' m) (FG m))
    (φ : ∀ m, L →+ G m)
    (hker : ∀ m, 0 < m → ∀ y ∈ F m, φ m y = 0 ↔ y ∈ F (m - 1))
    (hδ : ∀ m, 0 < m → ∀ y ∈ F m, φ m (δ y) = δ' m (φ m y))
    {y : L} (hyS : y ∈ S) (hy : δ y = 0) :
    y ∈ F 0 :=
  mem_zero_of_horizontal_of_embeddings hmono hex G δ' (fun _ => ⊤) φ hker hδ
    (fun _ _ _ _ _ => AddSubgroup.mem_top _)
    (fun m hm _ _ hz => (hinc m hm).eq_zero_of_horizontal hz) hyS hy

/-- **Length-zero reduction from localized pole-removal quotients** (unifying pole removal,
increasing generators, and length-zero reduction): if each positive-length quotient embeds into
a localized module `L'_m` whose base lattice `L_m` satisfies pole-removal regularity at `s_m`
and has an increasing generator, then every horizontal vector in `S` lies in `F 0`. -/
theorem mem_zero_of_horizontal_of_localized_increasing
    {R A : Type*} [CommRing R] [CommRing A] [Algebra R A] [Algebra ℚ A]
    (D : Derivation R A A)
    {F : ℕ → AddSubgroup L} (hmono : Monotone F) (hex : ∀ y, ∃ m, y ∈ F m)
    {δ : L →+ L} {S : AddSubgroup L}
    (Base Loc : ℕ → Type*)
    [∀ m, AddCommGroup (Base m)] [∀ m, Module A (Base m)]
    [∀ m, AddCommGroup (Loc m)] [∀ m, Module A (Loc m)]
    (δB : ∀ m, Base m →+ Base m) (δL : ∀ m, Loc m →+ Loc m)
    (hδB : ∀ m, IsLeibniz D (δB m)) (hδL : ∀ m, IsLeibniz D (δL m))
    (s : ℕ → A) (ι : ∀ m, Base m →ₗ[A] Loc m)
    [∀ m, IsLocalizedModule.Away (s m) (ι m)]
    (hs : ∀ m, 0 < m → IsSMulRegular (Base m) (s m))
    (hDs : ∀ m, 0 < m → IsSMulRegular (QuotSMulTop (s m) (Base m)) (D (s m)))
    (hι : ∀ m y, δL m (ι m y) = ι m (δB m y))
    (FB : ∀ m, ℤ → AddSubgroup (Base m))
    (hinc : ∀ m, 0 < m → IsIncreasingGenerator (δB m) (FB m))
    (φ : ∀ m, L →+ Loc m)
    (hker : ∀ m, 0 < m → ∀ y ∈ F m, φ m y = 0 ↔ y ∈ F (m - 1))
    (hδ : ∀ m, 0 < m → ∀ y ∈ F m, φ m (δ y) = δL m (φ m y))
    {y : L} (hyS : y ∈ S) (hy : δ y = 0) :
    y ∈ F 0 := by
  refine mem_zero_of_horizontal_of_embeddings hmono hex Loc δL (fun _ => ⊤) φ hker hδ
    (fun _ _ _ _ _ => AddSubgroup.mem_top _) (fun m hm z _ hz => ?_) hyS hy
  have hinj : Function.Injective (ι m) := fun x₁ x₂ h => by
    obtain ⟨n, hn⟩ := IsLocalizedModule.Away.exists_of_eq (s m) h
    exact ((hs m hm).pow n) hn
  obtain ⟨w, hw⟩ := mem_range_of_horizontal (hδB m) (hs m hm) (hDs m hm) (hδL m) (ι m) (hι m) hz
  have hw0 : δB m w = 0 := hinj (by rw [← hι m, hw, hz, map_zero])
  have hwz : w = 0 := (hinc m hm).eq_zero_of_horizontal hw0
  rw [← hw, hwz, map_zero]

/-- **Package 3 (`HorizontalFiltrationPolePackage`)**: bundles a `D`-connection on `L`, a
pole-removal localization `ι : L →ₗ[A] L'`, and a `ℕ`-filtration whose horizontal classes in `S`
concentrate in length zero. -/
structure HorizontalFiltrationPolePackage (R A L L' : Type*) [CommRing R] [CommRing A]
    [Algebra R A] [Algebra ℚ A] [AddCommGroup L] [Module A L] [Module R L] [IsScalarTower R A L]
    [AddCommGroup L'] [Module A L'] [Module R L'] [IsScalarTower R A L']
    (D : Derivation R A A) (s : A) where
  /-- Connection on the lattice `L`. -/
  δ : L →+ L
  /-- Leibniz rule on `L`. -/
  hδ : IsLeibniz D δ
  /-- Connection on the localization `L'`. -/
  δ' : L' →+ L'
  /-- Leibniz rule on `L'`. -/
  hδ' : IsLeibniz D δ'
  /-- Localization map `L →ₗ[A] L'` away from `s`. -/
  ι : L →ₗ[A] L'
  /-- Localization property away from `s`. -/
  isLoc : IsLocalizedModule.Away s ι
  /-- Intertwining of connections. -/
  intertwine : ∀ y, δ' (ι y) = ι (δ y)
  /-- Regularity of `s` on `L`. -/
  reg_s : IsSMulRegular L s
  /-- Regularity of `D s` on `L / s L`. -/
  reg_Ds : IsSMulRegular (QuotSMulTop s L) (D s)
  /-- Induced `R`-linear equivalence of horizontal submodules. -/
  horizEquiv : horizontalSubmodule D hδ ≃ₗ[R] horizontalSubmodule D hδ'

/-- Canonical constructor of `HorizontalFiltrationPolePackage` from pole-removal data. -/
def HorizontalFiltrationPolePackage.mkOfRegular {R A L L' : Type*} [CommRing R] [CommRing A]
    [Algebra R A] [Algebra ℚ A] [AddCommGroup L] [Module A L] [Module R L] [IsScalarTower R A L]
    [AddCommGroup L'] [Module A L'] [Module R L'] [IsScalarTower R A L']
    (D : Derivation R A A) (s : A)
    (δ : L →+ L) (hδ : IsLeibniz D δ) (δ' : L' →+ L') (hδ' : IsLeibniz D δ')
    (ι : L →ₗ[A] L') [hloc : IsLocalizedModule.Away s ι]
    (hι : ∀ y, δ' (ι y) = ι (δ y))
    (hs : IsSMulRegular L s) (hDs : IsSMulRegular (QuotSMulTop s L) (D s)) :
    HorizontalFiltrationPolePackage R A L L' D s where
  δ := δ
  hδ := hδ
  δ' := δ'
  hδ' := hδ'
  ι := ι
  isLoc := hloc
  intertwine := hι
  reg_s := hs
  reg_Ds := hDs
  horizEquiv := horizontalEquivOfLocalized hδ hs hDs hδ' ι hι

end FiltrationBridge

end HorizontalFiltrationAndPoles

/-!
## Section 4: Profile Kernel, Base Change, Galois Equivariance, and Torsion-Free Residue Fibers
-/

section ProfileBaseChangeResidue

/-! ### 4.1 Functoriality, collision compatibility, and tensor base change of `ProfileAlgebra` -/

section ProfileAlgebraFunctoriality

/-- `ProfileAlgebra.baseChange V V` is the identity `V`-algebra homomorphism. -/
theorem profileBaseChange_id (V : Type*) [CommRing V] (σ : Type*) :
    ProfileAlgebra.baseChange V V (σ := σ) = AlgHom.id V _ := by
  ext s
  simp

/-- Functoriality of `ProfileAlgebra.baseChange` under towers of algebras `V → K₁ → K₂`. -/
theorem profileBaseChange_comp (V K₁ K₂ : Type*) [CommRing V] [CommRing K₁] [CommRing K₂]
    [Algebra V K₁] [Algebra K₁ K₂] [Algebra V K₂] [IsScalarTower V K₁ K₂] (σ : Type*) :
    ((ProfileAlgebra.baseChange K₁ K₂ (σ := σ)).restrictScalars V).comp
        (ProfileAlgebra.baseChange V K₁) =
      ProfileAlgebra.baseChange V K₂ := by
  ext s
  simp

/-- `ProfileAlgebra.baseChange` commutes with `SignIdempotents.eval` at every sign vector `ω`. -/
theorem eval_profileBaseChange {V K : Type*} [CommRing V] [CommRing K] [Algebra V K]
    {σ : Type*} (x : ProfileAlgebra V σ) (ω : σ → ℤˣ) :
    SignIdempotents.eval (ProfileAlgebra.baseChange V K x) ω =
      algebraMap V K (SignIdempotents.eval x ω) := by
  let lhs : ProfileAlgebra V σ →ₐ[V] K :=
    ((Pi.evalAlgHom K (fun _ => K) ω).comp SignIdempotents.eval |>.restrictScalars V).comp
      (ProfileAlgebra.baseChange V K)
  let rhs : ProfileAlgebra V σ →ₐ[V] K :=
    (Algebra.ofId V K).comp ((Pi.evalAlgHom V (fun _ => V) ω).comp SignIdempotents.eval)
  have heq : lhs = rhs := by
    ext s
    simp [lhs, rhs]
  exact AlgHom.congr_fun heq x

/-- `ProfileAlgebra.baseChange` commutes with `SignIdempotents.collision`. -/
theorem profileBaseChange_collision {V K : Type*} [CommRing V] [CommRing K] [Algebra V K]
    {I J : Type*} (x : ProfileAlgebra V (I × J)) :
    SignIdempotents.collision (ProfileAlgebra.baseChange V K x) =
      ProfileAlgebra.baseChange V K (SignIdempotents.collision x) := by
  have heq :
      ((SignIdempotents.collision (k := K) (I := I) (J := J)).restrictScalars V).comp
          (ProfileAlgebra.baseChange V K) =
        (ProfileAlgebra.baseChange V K).comp
          (SignIdempotents.collision (k := V) (I := I) (J := J)) := by
    ext p
    simp
  exact AlgHom.congr_fun heq x

/-- If `algebraMap V K` is injective and `2` is invertible in `V`, then
`ProfileAlgebra.baseChange V K` is injective for any finite `σ`. -/
theorem profileBaseChange_injective {V K : Type*} [CommRing V] [CommRing K] [Algebra V K]
    [Invertible (2 : V)] {σ : Type*} [Finite σ]
    (hinj : Function.Injective (algebraMap V K)) :
    Function.Injective (ProfileAlgebra.baseChange V K (σ := σ)) := by
  intro x y hxy
  apply SignIdempotents.eval_injective
  funext ω
  apply hinj
  rw [← eval_profileBaseChange, ← eval_profileBaseChange, hxy]

/-- Explicit `K`-algebra isomorphism `K ⊗[V] ProfileAlgebra V σ ≃ₐ[K] ProfileAlgebra K σ`
for any `V`-algebra `K` and any index type `σ`. -/
def profileBaseChangeTensorEquiv (V K : Type*) [CommRing V] [CommRing K] [Algebra V K]
    (σ : Type*) :
    K ⊗[V] ProfileAlgebra V σ ≃ₐ[K] ProfileAlgebra K σ := by
  let f : K ⊗[V] ProfileAlgebra V σ →ₐ[K] ProfileAlgebra K σ :=
    Algebra.TensorProduct.lift (Algebra.ofId K (ProfileAlgebra K σ))
      (ProfileAlgebra.baseChange V K) (fun _ _ => mul_comm _ _)
  let g : ProfileAlgebra K σ →ₐ[K] K ⊗[V] ProfileAlgebra V σ :=
    ProfileAlgebra.lift (fun s => (1 : K) ⊗ₜ[V] v s) fun s => by
      rw [sq, Algebra.TensorProduct.tmul_mul_tmul, one_mul, ← sq, v_sq]
      rfl
  refine AlgEquiv.ofAlgHom f g ?_ ?_
  · refine ProfileAlgebra.algHom_ext fun s => ?_
    change f (g (v s)) = v s
    have hgs : g (v s) = (1 : K) ⊗ₜ[V] v s := lift_v _ _ s
    rw [hgs]
    change Algebra.ofId K (ProfileAlgebra K σ) 1 * ProfileAlgebra.baseChange V K (v s) = v s
    rw [map_one, one_mul, ProfileAlgebra.baseChange_v]
  · apply Algebra.TensorProduct.ext
    · exact Subsingleton.elim _ _
    · refine ProfileAlgebra.algHom_ext fun s => ?_
      change g (f ((1 : K) ⊗ₜ[V] v s)) = (1 : K) ⊗ₜ[V] v s
      have hfs : f ((1 : K) ⊗ₜ[V] v s) = v s := by
        change Algebra.ofId K (ProfileAlgebra K σ) 1 * ProfileAlgebra.baseChange V K (v s) = v s
        rw [map_one, one_mul, ProfileAlgebra.baseChange_v]
      rw [hfs]
      exact lift_v _ _ s

/-- Action of `profileBaseChangeTensorEquiv` on `a ⊗ e_ω`. -/
theorem profileBaseChangeTensorEquiv_tmul_signIdempotent {V K : Type*} [CommRing V] [CommRing K]
    [Algebra V K] [Invertible (2 : V)] [Invertible (2 : K)] {σ : Type*} [Fintype σ]
    (a : K) (ω : σ → ℤˣ) :
    profileBaseChangeTensorEquiv V K σ (a ⊗ₜ[V] signIdempotent (k := V) ω) =
      a • signIdempotent (k := K) ω := by
  change (Algebra.ofId K (ProfileAlgebra K σ) a) *
      (ProfileAlgebra.baseChange V K (signIdempotent (k := V) ω)) = _
  rw [ProfileAlgebra.baseChange_signIdempotent, Algebra.ofId_apply, Algebra.smul_def]

end ProfileAlgebraFunctoriality

/-! ### 4.2 Galois action group structure and coordinates on `ProfileBaseChange` -/

section GaloisActionProperties

variable {k L M N : Type*} [Field k] [CommRing L] [Algebra k L]
  [AddCommGroup M] [Module k M] [AddCommGroup N] [Module k N]

/-- The Galois action of the identity automorphism `1 : L ≃ₐ[k] L` is the identity on
`ker (d.baseChange L)`. -/
theorem galoisAction_one (d : M →ₗ[k] N) (x : LinearMap.ker (d.baseChange L)) :
    galoisAction d (1 : L ≃ₐ[k] L) x = x := by
  apply Subtype.ext
  change (1 : L ≃ₐ[k] L).toLinearMap.rTensor M x.val = x.val
  have h1 : (1 : L ≃ₐ[k] L).toLinearMap = LinearMap.id := rfl
  rw [h1, LinearMap.rTensor_id, LinearMap.id_apply]

/-- Functoriality of `galoisAction` under composition of automorphisms `g * h`. -/
theorem galoisAction_mul (d : M →ₗ[k] N) (g h : L ≃ₐ[k] L)
    (x : LinearMap.ker (d.baseChange L)) :
    galoisAction d (g * h) x = galoisAction d g (galoisAction d h x) := by
  apply Subtype.ext
  change (g * h).toLinearMap.rTensor M x.val =
    g.toLinearMap.rTensor M (h.toLinearMap.rTensor M x.val)
  have hcomp : (g * h).toLinearMap = g.toLinearMap.comp h.toLinearMap := rfl
  rw [hcomp, LinearMap.rTensor_comp, LinearMap.comp_apply]

/-- `galoisAction d g` and `galoisAction d g.symm` are mutual inverses. -/
theorem galoisAction_symm_apply (d : M →ₗ[k] N) (g : L ≃ₐ[k] L)
    (x : LinearMap.ker (d.baseChange L)) :
    galoisAction d g.symm (galoisAction d g x) = x := by
  have h1 : g.symm * g = (1 : L ≃ₐ[k] L) := AlgEquiv.ext fun a => g.symm_apply_apply a
  rw [← galoisAction_mul, h1, galoisAction_one]

/-- Upgrade `galoisAction d g` to an additive equivalence of `ker (d.baseChange L)` intertwining
scalar multiplication by `g`. -/
def galoisActionAddEquiv (d : M →ₗ[k] N) (g : L ≃ₐ[k] L) :
    LinearMap.ker (d.baseChange L) ≃+ LinearMap.ker (d.baseChange L) where
  toFun := galoisAction d g
  invFun := galoisAction d g.symm
  left_inv := galoisAction_symm_apply d g
  right_inv x := by
    have h1 : g * g.symm = (1 : L ≃ₐ[k] L) := AlgEquiv.ext fun a => g.apply_symm_apply a
    rw [← galoisAction_mul, h1, galoisAction_one]
  map_add' x y := map_add (galoisAction d g) x y

/-- An element `x ∈ ker (d.baseChange L)` is fixed by `galoisAction d g` iff every coordinate
with respect to `kerBaseChangeBasis L d b` is fixed by `g`. -/
theorem galoisAction_fixed_iff_coords {ι : Type*} (d : M →ₗ[k] N)
    (b : Module.Basis ι k (LinearMap.ker d)) (g : L ≃ₐ[k] L)
    (x : LinearMap.ker (d.baseChange L)) :
    galoisAction d g x = x ↔
      ∀ i : ι, g ((kerBaseChangeBasis L d b).repr x i) = (kerBaseChangeBasis L d b).repr x i := by
  constructor
  · intro h i
    rw [← kerBaseChangeBasis_repr_galoisAction d g b x i, h]
  · intro h
    apply (kerBaseChangeBasis L d b).repr.injective
    ext i
    rw [kerBaseChangeBasis_repr_galoisAction, h i]

/-- Base change preserves the `finrank` of `ker d` for any basis `b`. -/
theorem finrank_ker_baseChange_of_basis [Nontrivial L] {ι : Type*} (d : M →ₗ[k] N)
    (b : Module.Basis ι k (LinearMap.ker d)) :
    Module.finrank L (LinearMap.ker (d.baseChange L)) = Module.finrank k (LinearMap.ker d) := by
  rw [Module.finrank_eq_nat_card_basis (kerBaseChangeBasis L d b),
    Module.finrank_eq_nat_card_basis b]

end GaloisActionProperties

/-! ### 4.3 Unifying `ProfileKernel`, `ProfileBaseChange`, `HorizontalLengthZero`, and
`HorizontalPoles` -/

section ProfileKernelBaseChangeBridge

/-- Explicit sign-idempotent basis of `ker D` for a `k`-derivation `D` on `A ⊗_k ProfileAlgebra k σ`
with `D (a ⊗ 1) = δ a ⊗ 1`, `ker δ = k · 1`, and `algebraMap k A` injective (combining
`ProfileKernel.derivation_eq_rTensor` and `ProfileKernel.kerBasis`). -/
def kerDerivationBasis {k : Type*} [CommRing k] [Invertible (2 : k)] (σ : Type*) [Finite σ]
    {A : Type*} [CommRing A] [Algebra k A]
    (D : Derivation k (A ⊗[k] ProfileAlgebra k σ) (A ⊗[k] ProfileAlgebra k σ))
    (δ : A →ₗ[k] A) (hD : ∀ a, D (a ⊗ₜ 1) = δ a ⊗ₜ 1)
    (hδ : LinearMap.ker δ = LinearMap.range (Algebra.linearMap k A))
    (hinj : Function.Injective (algebraMap k A)) :
    Module.Basis (σ → ℤˣ) k
      (LinearMap.ker (D : A ⊗[k] ProfileAlgebra k σ →ₗ[k] A ⊗[k] ProfileAlgebra k σ)) :=
  (kerBasis σ δ hδ hinj).map
    (LinearEquiv.ofEq _ _ (by rw [derivation_eq_rTensor D δ hD]))

/-- Evaluation of `kerDerivationBasis` on a sign profile `ω` gives `1 ⊗ e_ω`. -/
@[simp]
theorem kerDerivationBasis_apply {k : Type*} [CommRing k] [Invertible (2 : k)] {σ : Type*}
    [Fintype σ] {A : Type*} [CommRing A] [Algebra k A]
    (D : Derivation k (A ⊗[k] ProfileAlgebra k σ) (A ⊗[k] ProfileAlgebra k σ))
    (δ : A →ₗ[k] A) (hD : ∀ a, D (a ⊗ₜ 1) = δ a ⊗ₜ 1)
    (hδ : LinearMap.ker δ = LinearMap.range (Algebra.linearMap k A))
    (hinj : Function.Injective (algebraMap k A)) (ω : σ → ℤˣ) :
    (kerDerivationBasis σ D δ hD hδ hinj ω : A ⊗[k] ProfileAlgebra k σ) =
      1 ⊗ₜ signIdempotent ω := by
  simp [kerDerivationBasis]

/-- Rank of `ker D` on `A ⊗_k ProfileAlgebra k σ` is `2 ^ |σ|`. -/
theorem finrank_ker_derivation {k : Type*} [CommRing k] [Nontrivial k] [Invertible (2 : k)]
    {σ : Type*} [Finite σ] {A : Type*} [CommRing A] [Algebra k A]
    (D : Derivation k (A ⊗[k] ProfileAlgebra k σ) (A ⊗[k] ProfileAlgebra k σ))
    (δ : A →ₗ[k] A) (hD : ∀ a, D (a ⊗ₜ 1) = δ a ⊗ₜ 1)
    (hδ : LinearMap.ker δ = LinearMap.range (Algebra.linearMap k A))
    (hinj : Function.Injective (algebraMap k A)) :
    Module.finrank k
      (LinearMap.ker (D : A ⊗[k] ProfileAlgebra k σ →ₗ[k] A ⊗[k] ProfileAlgebra k σ)) =
      2 ^ Nat.card σ := by
  rw [Module.finrank_eq_nat_card_basis (kerDerivationBasis σ D δ hD hδ hinj), Nat.card_fun,
    Nat.card_eq_fintype_card (α := ℤˣ), Fintype.card_units_int]

/-- **Galois-equivariant base change of `ker D`** (combining `ProfileKernel` and
`ProfileBaseChange`, Paper X Theorem 15.2(2)): over a field `k` with `2` invertible, a `k`-algebra
`L`, and a nontrivial `k`-algebra `A`, the base-changed kernel `ker (D.toLinearMap.baseChange L)`
has `L`-basis `1 ⊗ (1 ⊗ e_ω)` of rank `2 ^ |σ|`, fixed by every `g : L ≃ₐ[k] L`, with
Galois-equivariant coordinates. -/
theorem ker_derivation_baseChange_galois {k L : Type*} [Field k] [Invertible (2 : k)]
    [CommRing L] [Nontrivial L] [Algebra k L]
    {σ : Type*} [Fintype σ] {A : Type*} [CommRing A] [Nontrivial A] [Algebra k A]
    (D : Derivation k (A ⊗[k] ProfileAlgebra k σ) (A ⊗[k] ProfileAlgebra k σ))
    (δ : A →ₗ[k] A) (hD : ∀ a, D (a ⊗ₜ 1) = δ a ⊗ₜ 1)
    (hδ : LinearMap.ker δ = LinearMap.range (Algebra.linearMap k A)) :
    let dD : A ⊗[k] ProfileAlgebra k σ →ₗ[k] A ⊗[k] ProfileAlgebra k σ := D.toLinearMap
    let b := kerBaseChangeBasis L dD
      (kerDerivationBasis σ D δ hD hδ (algebraMap k A).injective)
    (∀ ω : σ → ℤˣ, (b ω : L ⊗[k] (A ⊗[k] ProfileAlgebra k σ)) = 1 ⊗ₜ (1 ⊗ₜ signIdempotent ω)) ∧
    Module.finrank L (LinearMap.ker (dD.baseChange L)) = 2 ^ Nat.card σ ∧
    (∀ (g : L ≃ₐ[k] L) (ω : σ → ℤˣ), galoisAction dD g (b ω) = b ω) ∧
    (∀ (g : L ≃ₐ[k] L) (x : LinearMap.ker (dD.baseChange L)) (ω : σ → ℤˣ),
      b.repr (galoisAction dD g x) ω = g (b.repr x ω)) := by
  intro dD b
  refine ⟨fun ω => ?_, ?_, fun g ω => galoisAction_kerBaseChangeBasis dD g _ ω,
    fun g x ω => kerBaseChangeBasis_repr_galoisAction dD g _ x ω⟩
  · rw [coe_kerBaseChangeBasis, kerDerivationBasis_apply]
  · rw [finrank_ker_baseChange_of_basis
        (b := kerDerivationBasis σ D δ hD hδ (algebraMap k A).injective),
      finrank_ker_derivation D δ hD hδ (algebraMap k A).injective]

/-- **Length-zero horizontal cable kernel theorem** (Paper X Proposition 14.2, unifying
`HorizontalLengthZero` and `ProfileKernel`): if `L` is a `k`-module with an increasing exhaustive
filtration `F : ℕ → Submodule k L`, a `k`-linear connection `δL`, positive-length quotients with
no nonzero horizontal vectors in a `k`-submodule `S`, and a `k`-linear equivalence `e : ↥(S ⊓ F 0)
≃ₗ[k] A ⊗_k ProfileAlgebra k σ` intertwining `δL` on the `δL`-stable submodule `S ⊓ F 0` with a
derivation `D` (`D (a ⊗ 1) = δA a ⊗ 1`, `ker δA = k · 1`), then `LinearMap.ker δL ⊓ S` is
`k`-linearly equivalent to `ker D` and has `finrank k = 2 ^ |σ|`. -/
theorem horizontal_lengthZero_profile_finrank {k : Type*} [CommRing k] [Nontrivial k]
    [Invertible (2 : k)] {σ : Type*} [Finite σ]
    {A L : Type*} [CommRing A] [Algebra k A] [AddCommGroup L] [Module k L]
    (F : ℕ → Submodule k L) (hmono : Monotone F) (hex : ∀ y, ∃ m, y ∈ F m)
    (δL : L →ₗ[k] L) (S : Submodule k L)
    (hquot : ∀ m, 0 < m → ∀ y ∈ S, y ∈ F m → δL y ∈ F (m - 1) → y ∈ F (m - 1))
    (hstab : ∀ y ∈ S ⊓ F 0, δL y ∈ S ⊓ F 0)
    (D : Derivation k (A ⊗[k] ProfileAlgebra k σ) (A ⊗[k] ProfileAlgebra k σ))
    (δA : A →ₗ[k] A) (hD : ∀ a, D (a ⊗ₜ 1) = δA a ⊗ₜ 1)
    (hδA : LinearMap.ker δA = LinearMap.range (Algebra.linearMap k A))
    (hinj : Function.Injective (algebraMap k A))
    (e : ↥(S ⊓ F 0) ≃ₗ[k] A ⊗[k] ProfileAlgebra k σ)
    (he : ∀ y : ↥(S ⊓ F 0), e ⟨δL y.val, hstab y.val y.prop⟩ = D (e y)) :
    Nonempty (↥(LinearMap.ker δL ⊓ S) ≃ₗ[k]
      LinearMap.ker (D : A ⊗[k] ProfileAlgebra k σ →ₗ[k] A ⊗[k] ProfileAlgebra k σ)) ∧
    Module.finrank k ↥(LinearMap.ker δL ⊓ S) = 2 ^ Nat.card σ := by
  have hmem0 : ∀ y ∈ LinearMap.ker δL ⊓ S, y ∈ F 0 := fun y ⟨hy0, hyS⟩ =>
    mem_zero_of_horizontal (F := fun m => (F m).toAddSubgroup)
      (fun a b h => hmono h) hex (δ := δL.toAddMonoidHom) (S := S.toAddSubgroup)
      hquot hyS hy0
  let toF0 : ↥(LinearMap.ker δL ⊓ S) →ₗ[k] ↥(S ⊓ F 0) :=
    { toFun := fun y => ⟨y.val, y.prop.2, hmem0 y.val y.prop⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let fwd : ↥(LinearMap.ker δL ⊓ S) →ₗ[k]
      LinearMap.ker (D : A ⊗[k] ProfileAlgebra k σ →ₗ[k] A ⊗[k] ProfileAlgebra k σ) :=
    { toFun := fun y => ⟨e (toF0 y), by
        rw [LinearMap.mem_ker, Derivation.coeFn_coe, ← he]
        have h0 : (⟨δL (toF0 y).val, hstab (toF0 y).val (toF0 y).prop⟩ : ↥(S ⊓ F 0)) = 0 :=
          Subtype.ext y.prop.1
        rw [h0, map_zero]⟩
      map_add' := fun x y => Subtype.ext (by
        change e (toF0 (x + y)) = e (toF0 x) + e (toF0 y)
        rw [map_add, map_add])
      map_smul' := fun r x => Subtype.ext (by
        change e (toF0 (r • x)) = r • e (toF0 x)
        rw [map_smul, map_smul]) }
  let eqv : ↥(LinearMap.ker δL ⊓ S) ≃ₗ[k]
      LinearMap.ker (D : A ⊗[k] ProfileAlgebra k σ →ₗ[k] A ⊗[k] ProfileAlgebra k σ) :=
    LinearEquiv.ofBijective fwd
      ⟨fun x y h => by
        have h' : toF0 x = toF0 y := e.injective (congrArg Subtype.val h)
        have hval : (toF0 x).val = (toF0 y).val := congrArg Subtype.val h'
        exact Subtype.ext hval,
      fun z => by
        set y0 : ↥(S ⊓ F 0) := e.symm z.val
        have hy0 : δL y0.val = 0 := by
          have h1 : e ⟨δL y0.val, hstab y0.val y0.prop⟩ = 0 := by
            rw [he, LinearEquiv.apply_symm_apply]
            exact z.prop
          have h2 : (⟨δL y0.val, hstab y0.val y0.prop⟩ : ↥(S ⊓ F 0)) = 0 :=
            e.injective (h1.trans (map_zero e).symm)
          exact congrArg Subtype.val h2
        refine ⟨⟨y0.val, hy0, y0.prop.1⟩, Subtype.ext ?_⟩
        exact LinearEquiv.apply_symm_apply e z.val⟩
  refine ⟨⟨eqv⟩, ?_⟩
  rw [eqv.finrank_eq, finrank_ker_derivation D δA hD hδA hinj]

/-- Lifting `IsSMulRegular` from `A` to `A ⊗[k] ProfileAlgebra k σ` via the sign-idempotent basis
(bridging `HorizontalPoles` and `ProfileKernel`). -/
theorem isSMulRegular_tmul_one_profileAlgebra {k A : Type*} [CommRing k] [Invertible (2 : k)]
    [CommRing A] [Algebra k A] {σ : Type*} [Finite σ] {s : A} (hs : IsSMulRegular A s) :
    IsSMulRegular (A ⊗[k] ProfileAlgebra k σ) (s ⊗ₜ[k] (1 : ProfileAlgebra k σ)) := by
  classical
  have : Fintype σ := Fintype.ofFinite σ
  let e : A ⊗[k] ProfileAlgebra k σ ≃ₗ[A] (σ → ℤˣ) → A :=
    ((signBasis k σ).baseChange A).equivFun
  have he_smul : ∀ (a : A) (x : A ⊗[k] ProfileAlgebra k σ) (ω : σ → ℤˣ),
      e ((a ⊗ₜ[k] (1 : ProfileAlgebra k σ)) * x) ω = a * e x ω := by
    intro a x ω
    have hx : (a ⊗ₜ[k] (1 : ProfileAlgebra k σ)) * x = a • x := by
      induction x with
      | tmul b p =>
        rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, TensorProduct.smul_tmul', smul_eq_mul]
      | add x y hx hy => rw [mul_add, smul_add, hx, hy]
    rw [hx, map_smul, Pi.smul_apply, smul_eq_mul]
  intro x y hxy
  apply e.injective
  funext ω
  apply hs
  simpa [smul_eq_mul, he_smul] using congrFun (congrArg e hxy) ω

/-- Pole removal on `A ⊗[k] ProfileAlgebra k σ`: if `D` is a `k`-derivation extending a
`k`-derivation `dA` of `A` (`D (a ⊗ 1) = dA a ⊗ 1`), `s` is regular on `A`, and `dA s` is regular
on `A / s A`, then `(s ⊗ 1) • D y = m • D (s ⊗ 1) • y` forces `y ∈ (s ⊗ 1)^m • (A ⊗_k P)`. -/
theorem pole_removal_tensor_profileAlgebra {k A : Type*} [CommRing k] [Invertible (2 : k)]
    [CommRing A] [Algebra k A] [Algebra ℚ A] {σ : Type*} [Finite σ]
    (D : Derivation k (A ⊗[k] ProfileAlgebra k σ) (A ⊗[k] ProfileAlgebra k σ))
    (dA : Derivation k A A) (hD : ∀ a, D (a ⊗ₜ 1) = dA a ⊗ₜ 1)
    {s : A} (hs : IsSMulRegular A s) (hDs : IsSMulRegular (QuotSMulTop s A) (dA s))
    (m : ℕ) (y : A ⊗[k] ProfileAlgebra k σ)
    (hy : (s ⊗ₜ[k] (1 : ProfileAlgebra k σ)) • D y =
      m • (D (s ⊗ₜ[k] (1 : ProfileAlgebra k σ)) • y)) :
    ∃ w : A ⊗[k] ProfileAlgebra k σ,
      y = (s ⊗ₜ[k] (1 : ProfileAlgebra k σ)) ^ m • w := by
  classical
  have : Fintype σ := Fintype.ofFinite σ
  let e : A ⊗[k] ProfileAlgebra k σ ≃ₗ[A] (σ → ℤˣ) → A :=
    ((signBasis k σ).baseChange A).equivFun
  have hD_eq : ∀ x : A ⊗[k] ProfileAlgebra k σ, D x = dA.toLinearMap.rTensor _ x := fun x => by
    have h := derivation_eq_rTensor D dA.toLinearMap hD
    exact LinearMap.congr_fun h x
  have he_smul : ∀ (a : A) (x : A ⊗[k] ProfileAlgebra k σ),
      (a ⊗ₜ[k] (1 : ProfileAlgebra k σ)) • x = a • x := by
    intro a x
    change (a ⊗ₜ[k] (1 : ProfileAlgebra k σ)) * x = a • x
    induction x with
    | tmul b p =>
      rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, TensorProduct.smul_tmul', smul_eq_mul]
    | add x y hx hy => rw [mul_add, smul_add, hx, hy]
  have he_D : ∀ (x : A ⊗[k] ProfileAlgebra k σ) (ω : σ → ℤˣ),
      e (D x) ω = dA (e x ω) := by
    intro x ω
    rw [hD_eq]
    induction x with
    | tmul a p =>
      have hp : p = ∑ η, SignIdempotents.eval p η • signIdempotent (k := k) η :=
        (SignIdempotents.sum_eval_smul_signIdempotent p).symm
      rw [hp, LinearMap.rTensor_tmul, TensorProduct.tmul_sum, TensorProduct.tmul_sum,
        map_sum, map_sum, Finset.sum_apply, Finset.sum_apply, map_sum]
      refine Finset.sum_congr rfl fun η _ => ?_
      rw [Derivation.coeFn_coe, TensorProduct.tmul_smul, TensorProduct.tmul_smul,
        ← algebraMap_smul A (SignIdempotents.eval p η) (dA a ⊗ₜ[k] signIdempotent (k := k) η),
        ← algebraMap_smul A (SignIdempotents.eval p η) (a ⊗ₜ[k] signIdempotent (k := k) η),
        e.map_smul, e.map_smul, Pi.smul_apply, Pi.smul_apply]
      have hcoord : ∀ c : A, e (c ⊗ₜ[k] signIdempotent (k := k) η) ω =
          if η = ω then c else 0 := by
        intro c
        have hc : c ⊗ₜ[k] signIdempotent (k := k) η =
            c • ((signBasis k σ).baseChange A η) := by
          rw [Module.Basis.baseChange_apply, signBasis_apply, TensorProduct.smul_tmul',
            smul_eq_mul, mul_one]
        rw [hc, e.map_smul, Pi.smul_apply]
        change c * (((signBasis k σ).baseChange A).repr (((signBasis k σ).baseChange A) η) ω) = _
        rw [Module.Basis.repr_self, Finsupp.single_apply]
        split_ifs <;> simp
      rw [hcoord, hcoord]
      split_ifs
      · rw [smul_eq_mul, smul_eq_mul, dA.leibniz, dA.map_algebraMap, smul_zero, add_zero,
          smul_eq_mul, mul_comm]
      · simp
    | add x₁ x₂ h₁ h₂ => simp [h₁, h₂]
  have hy_coord : ∀ ω : σ → ℤˣ, s • dA (e y ω) = m • (dA s • e y ω) := by
    intro ω
    have h1 := congrFun (congrArg e hy) ω
    rw [hD s, he_smul, he_smul, e.map_smul, map_nsmul, e.map_smul] at h1
    change s • e (D y) ω = m • (dA s • e y ω) at h1
    rw [he_D] at h1
    exact h1
  have hdiv : ∀ ω : σ → ℤˣ, ∃ c : A, e y ω = s ^ m • c := fun ω =>
    exists_eq_pow_smul_of_smul_eq (D := dA) (δ := dA.toAddMonoidHom)
      (fun a b => by
        change dA (a * b) = dA a * b + a * dA b
        rw [dA.leibniz, smul_eq_mul, smul_eq_mul, add_comm, mul_comm b]) hs hDs m (e y ω)
      (hy_coord ω)
  choose c hc using hdiv
  refine ⟨e.symm c, ?_⟩
  have hpow : ∀ n : ℕ, (s ⊗ₜ[k] (1 : ProfileAlgebra k σ)) ^ n =
      (s ^ n) ⊗ₜ[k] (1 : ProfileAlgebra k σ) := by
    intro n
    induction n with
    | zero =>
      rw [pow_zero, pow_zero]
      rfl
    | succ n ih =>
      rw [pow_succ, pow_succ, ih, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
  rw [hpow m, he_smul]
  apply e.injective
  funext ω
  rw [e.map_smul, LinearEquiv.apply_symm_apply, Pi.smul_apply]
  exact hc ω

end ProfileKernelBaseChangeBridge

/-! ### 4.4 DVR Torsion-Free Residue Fibers bridged with `HorizontalPoles` and
`ProfileBaseChange` -/

section ResidueFiberBridge

/-- From exactness of `Hm → H --π--> H` with `Subsingleton Hm`, multiplication by `π` is regular
(`IsSMulRegular H π`), matching the regularity hypothesis of `HorizontalPoles`. -/
theorem isSMulRegular_uniformizer_of_exact {V H Hm : Type*} [CommRing V]
    [AddCommGroup H] [Module V H] [AddCommGroup Hm] [Module V Hm]
    [Subsingleton Hm] {π : V} {f : Hm →ₗ[V] H}
    (hf : Function.Exact f (LinearMap.lsmul V H π)) :
    IsSMulRegular H π :=
  injective_smul_of_exact hf

/-- **Horizontal restriction of the residue exact sequence**: if `Hm → H --π--> H --g--> Hk` is
exact with `Subsingleton Hm`, and `δ : H →ₗ[V] H`, `δk : Hk →ₗ[V] Hk` satisfy `g ∘ δ = δk ∘ g`,
then `0 → ker δ --π--> ker δ --g|--> ker δk` is also exact. -/
theorem exact_ker_residue_of_comm {V H Hk Hm : Type*} [CommRing V]
    [AddCommGroup H] [Module V H] [AddCommGroup Hk] [Module V Hk]
    [AddCommGroup Hm] [Module V Hm] [Subsingleton Hm]
    {π : V} {f : Hm →ₗ[V] H} {g : H →ₗ[V] Hk}
    (hf : Function.Exact f (LinearMap.lsmul V H π))
    (hg : Function.Exact (LinearMap.lsmul V H π) g)
    (δ : H →ₗ[V] H) (δk : Hk →ₗ[V] Hk) (hcomm : ∀ x, g (δ x) = δk (g x)) :
    let gKer : LinearMap.ker δ →ₗ[V] LinearMap.ker δk :=
      { toFun := fun x => ⟨g x.val, by rw [LinearMap.mem_ker, ← hcomm, x.prop, map_zero]⟩
        map_add' := fun x y => Subtype.ext (map_add g x.val y.val)
        map_smul' := fun r x => Subtype.ext (map_smul g r x.val) }
    Function.Injective (π • · : LinearMap.ker δ → LinearMap.ker δ) ∧
    Function.Exact (LinearMap.lsmul V (LinearMap.ker δ) π) gKer := by
  intro gKer
  have hinj : Function.Injective (π • · : H → H) := injective_smul_of_exact hf
  refine ⟨fun x y h => Subtype.ext (hinj (congrArg Subtype.val h)), fun x => ?_⟩
  constructor
  · intro hx
    have hgx : g x.val = 0 := congrArg Subtype.val hx
    obtain ⟨y, hy⟩ := (hg x.val).mp hgx
    have hy_ker : y ∈ LinearMap.ker δ := by
      rw [LinearMap.mem_ker]
      apply hinj
      change π • δ y = π • 0
      rw [smul_zero, ← map_smul]
      change δ (LinearMap.lsmul V H π y) = 0
      rw [hy]
      exact x.prop
    exact ⟨⟨y, hy_ker⟩, Subtype.ext hy⟩
  · rintro ⟨y, rfl⟩
    apply Subtype.ext
    exact (hg (π • y.val)).mpr ⟨y.val, rfl⟩

/-- Under the hypotheses of `exact_ker_residue_of_comm` over a DVR `V` with uniformizer `π` and
fraction field `K₀`, the horizontal submodule `ker δ` is torsion-free over `V`, `(ker δ) / π`
injects into `ker δk`, and `ker δ → K₀ ⊗[V] ker δ` is injective. -/
theorem horizontal_dvr_torsionFree_and_injective {V H Hk Hm K₀ : Type*} [CommRing V] [IsDomain V]
    [IsDiscreteValuationRing V] [AddCommGroup H] [Module V H] [AddCommGroup Hk] [Module V Hk]
    [AddCommGroup Hm] [Module V Hm] [Subsingleton Hm] [Field K₀] [Algebra V K₀]
    [IsFractionRing V K₀] {π : V} (hπ : Irreducible π)
    {f : Hm →ₗ[V] H} {g : H →ₗ[V] Hk}
    (hf : Function.Exact f (LinearMap.lsmul V H π))
    (hg : Function.Exact (LinearMap.lsmul V H π) g)
    (δ : H →ₗ[V] H) (δk : Hk →ₗ[V] Hk) (hcomm : ∀ x, g (δ x) = δk (g x)) :
    let _gKer : LinearMap.ker δ →ₗ[V] LinearMap.ker δk :=
      { toFun := fun x => ⟨g x.val, by rw [LinearMap.mem_ker, ← hcomm, x.prop, map_zero]⟩
        map_add' := fun x y => Subtype.ext (map_add g x.val y.val)
        map_smul' := fun r x => Subtype.ext (map_smul g r x.val) }
    have hexKer := (exact_ker_residue_of_comm hf hg δ δk hcomm).2
    Module.IsTorsionFree V (LinearMap.ker δ) ∧
    Function.Injective (quotientToResidue hexKer) ∧
    Function.Injective (fun x : LinearMap.ker δ => (1 : K₀) ⊗ₜ[V] x) := by
  intro _gKer hexKer
  have hfKer : Function.Exact (0 : PUnit →ₗ[V] LinearMap.ker δ)
      (LinearMap.lsmul V (LinearMap.ker δ) π) := by
    intro x
    constructor
    · intro hx
      have hinj := (exact_ker_residue_of_comm hf hg δ δk hcomm).1
      have hx0 : x = 0 := hinj (by simpa using hx)
      exact ⟨PUnit.unit, by simp [hx0]⟩
    · rintro ⟨_, rfl⟩
      simp
  exact ⟨isTorsionFree_of_exact hπ hfKer, quotientToResidue_injective hexKer,
    tmul_injective_of_exact hπ hfKer K₀⟩

/-- In a discrete valuation ring `V` with uniformizer `π` and fraction field `K₀`, `K₀` is the
localization `IsLocalization.Away π K₀` (since every nonzero element of `V` is a unit times a
power of `π`). -/
theorem isLocalization_away_uniformizer {V K₀ : Type*} [CommRing V] [IsDomain V]
    [IsDiscreteValuationRing V] [Field K₀] [Algebra V K₀] [IsFractionRing V K₀]
    {π : V} (hπ : Irreducible π) :
    IsLocalization.Away π K₀ := by
  refine ⟨⟨?_, ?_, ?_⟩⟩
  · rintro ⟨_, n, rfl⟩
    change IsUnit (algebraMap V K₀ (π ^ n))
    rw [map_pow]
    exact IsUnit.mk0 _ (pow_ne_zero n (by
      intro h
      exact hπ.ne_zero (IsFractionRing.injective V K₀ (h.trans (map_zero _).symm))))
  · intro z
    obtain ⟨⟨a, b, hb⟩, hab⟩ := IsLocalization.surj (nonZeroDivisors V) z
    have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
    obtain ⟨n, u, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hb0 hπ
    refine ⟨⟨a * (u⁻¹ : Vˣ), ⟨π ^ n, n, rfl⟩⟩, ?_⟩
    simp only [map_mul]
    have hmul : z * algebraMap V K₀ (u : V) * algebraMap V K₀ (π ^ n) = algebraMap V K₀ a := by
      simpa [map_mul, mul_assoc] using hab
    calc
      z * algebraMap V K₀ (π ^ n)
        = (z * algebraMap V K₀ (u : V) * algebraMap V K₀ (π ^ n)) *
            algebraMap V K₀ ((u⁻¹ : Vˣ) : V) := by
          have huinv : algebraMap V K₀ (u : V) * algebraMap V K₀ ((u⁻¹ : Vˣ) : V) = 1 := by
            rw [← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one]
          calc
            z * algebraMap V K₀ (π ^ n)
              = z * (algebraMap V K₀ (u : V) * algebraMap V K₀ ((u⁻¹ : Vˣ) : V)) *
                  algebraMap V K₀ (π ^ n) := by rw [huinv, mul_one]
            _ = (z * algebraMap V K₀ (u : V) * algebraMap V K₀ (π ^ n)) *
                  algebraMap V K₀ ((u⁻¹ : Vˣ) : V) := by ring
      _ = algebraMap V K₀ a * algebraMap V K₀ ((u⁻¹ : Vˣ) : V) := by rw [hmul]
  · intro x y hxy
    have h := IsFractionRing.injective V K₀ hxy
    exact ⟨⟨1, 0, pow_zero π⟩, by simp [h]⟩

/-- For a DVR `V` with uniformizer `π` and fraction field `K₀`, `x ↦ 1 ⊗ x : H → K₀ ⊗[V] H`
exhibits `K₀ ⊗[V] H` as `IsLocalizedModule.Away π`. -/
theorem isLocalizedModule_away_uniformizer_tensor {V H K₀ : Type*} [CommRing V] [IsDomain V]
    [IsDiscreteValuationRing V] [AddCommGroup H] [Module V H] [Field K₀] [Algebra V K₀]
    [IsFractionRing V K₀] {π : V} (hπ : Irreducible π) :
    IsLocalizedModule.Away π (TensorProduct.mk V K₀ H 1) := by
  have : IsLocalization.Away π K₀ := isLocalization_away_uniformizer hπ
  exact inferInstance

/-- **DVR Pole Removal + Residue-Fiber Torsion-Freeness Unification**:
over a DVR `V` with `[Algebra ℚ V]`, uniformizer `π`, fraction field `K₀`, exact residue sequence
`Hm → H --π--> H` (`Subsingleton Hm`), derivation `D : Derivation R V V` with `D π` regular on
`H / π H`, and compatible `D`-connections `δ` on `H` and `δ'` on `K₀ ⊗[V] H`, every horizontal
vector of the generic fiber `K₀ ⊗[V] H` comes from a UNIQUE horizontal vector of the integral
module `H`. -/
theorem horizontal_dvr_generic_eq_integral {R V H Hm K₀ : Type*} [CommRing R] [CommRing V]
    [IsDomain V] [IsDiscreteValuationRing V] [Algebra R V] [Algebra ℚ V]
    [AddCommGroup H] [Module V H]
    [AddCommGroup Hm] [Module V Hm] [Subsingleton Hm]
    [Field K₀] [Algebra V K₀] [IsFractionRing V K₀]
    {π : V} (hπ : Irreducible π) {f : Hm →ₗ[V] H}
    (hf : Function.Exact f (LinearMap.lsmul V H π))
    (D : Derivation R V V) {δ : H →+ H} (hδ : IsLeibniz D δ)
    (hDπ : IsSMulRegular (QuotSMulTop π H) (D π))
    {δ' : K₀ ⊗[V] H →+ K₀ ⊗[V] H} (hδ' : IsLeibniz D δ')
    (hι : ∀ y : H, δ' ((1 : K₀) ⊗ₜ[V] y) = (1 : K₀) ⊗ₜ[V] δ y) :
    ∀ z : K₀ ⊗[V] H, δ' z = 0 → ∃! y : H, δ y = 0 ∧ (1 : K₀) ⊗ₜ[V] y = z := by
  have : IsLocalizedModule.Away π (TensorProduct.mk V K₀ H 1) :=
    isLocalizedModule_away_uniformizer_tensor hπ
  have hs : IsSMulRegular H π := isSMulRegular_uniformizer_of_exact hf
  have hinj : Function.Injective (fun y : H => (1 : K₀) ⊗ₜ[V] y) :=
    tmul_injective_of_exact hπ hf K₀
  intro z hz
  obtain ⟨y, hy⟩ := mem_range_of_horizontal hδ hs hDπ hδ' (TensorProduct.mk V K₀ H 1) hι hz
  have hy' : (1 : K₀) ⊗ₜ[V] y = z := hy
  have hy0 : δ y = 0 := hinj (by
    change (1 : K₀) ⊗ₜ[V] δ y = (1 : K₀) ⊗ₜ[V] 0
    rw [← hι, hy', hz, TensorProduct.tmul_zero])
  refine ⟨y, ⟨hy0, hy'⟩, fun y' ⟨_, hy''⟩ => hinj (hy''.trans hy'.symm)⟩

/-- **Uniqueness and residue reduction of integral sign idempotents** (combining
`ProfileBaseChange.ProfileAlgebra.baseChange_signIdempotent` and
`ResidueFiberTorsionFree.tmul_injective_of_exact`): over a DVR `V` with `2` invertible, uniformizer
`π`, fraction field `K₀`, residue field `k`, and exact residue sequence `Hm → H --π--> H --g--> Hk`
(`Subsingleton Hm`), any two integral elements of `H` agreeing in `K₀ ⊗[V] H` coincide, and if
`φ_V : ProfileAlgebra V σ →ₗ[V] H` intertwines `g` with `φ_k ∘ baseChange V k`, then `g` sends the
integral sign-idempotent representative `φ_V (e_ω)` to the residue sign-idempotent image
`φ_k (e_ω)`. -/
theorem integral_signIdempotent_unique_and_reduces {V K₀ k H Hk Hm : Type*}
    [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] [Invertible (2 : V)]
    [Field K₀] [Algebra V K₀] [IsFractionRing V K₀]
    [Field k] [Algebra V k] [Invertible (2 : k)]
    [AddCommGroup H] [Module V H] [AddCommGroup Hk] [Module V Hk] [Module k Hk]
    [AddCommGroup Hm] [Module V Hm] [Subsingleton Hm]
    {π : V} (hπ : Irreducible π) {f : Hm →ₗ[V] H} {g : H →ₗ[V] Hk}
    (hf : Function.Exact f (LinearMap.lsmul V H π))
    (hg : Function.Exact (LinearMap.lsmul V H π) g)
    {σ : Type*} [Fintype σ]
    (φV : ProfileAlgebra V σ →ₗ[V] H) (φk : ProfileAlgebra k σ →ₗ[k] Hk)
    (hred : ∀ x : ProfileAlgebra V σ, g (φV x) = φk (ProfileAlgebra.baseChange V k x)) :
    (∀ x y : H, (1 : K₀) ⊗ₜ[V] x = (1 : K₀) ⊗ₜ[V] y → x = y) ∧
    Function.Injective (quotientToResidue hg) ∧
    (∀ ω : σ → ℤˣ, g (φV (signIdempotent (k := V) ω)) = φk (signIdempotent (k := k) ω)) := by
  refine ⟨fun x y h => tmul_injective_of_exact hπ hf K₀ h, quotientToResidue_injective hg,
    fun ω => ?_⟩
  rw [hred, ProfileAlgebra.baseChange_signIdempotent]

/-- **Package 4 (`HorizontalProfileResiduePackage`)**: bundles the Galois-equivariant base change
of a cable profile derivation kernel over a field `k` together with its `ProfileAlgebra` tensor
base-change equivalence. -/
structure HorizontalProfileResiduePackage (k L A : Type*) [Field k] [Invertible (2 : k)]
    [CommRing L] [Nontrivial L] [Algebra k L]
    [CommRing A] [Nontrivial A] [Algebra k A] (σ : Type*) [Fintype σ]
    (D : Derivation k (A ⊗[k] ProfileAlgebra k σ) (A ⊗[k] ProfileAlgebra k σ)) where
  /-- Scalar base-change equivalence `L ⊗[k] ProfileAlgebra k σ ≃ₐ[L] ProfileAlgebra L σ`. -/
  profileTensorEquiv : L ⊗[k] ProfileAlgebra k σ ≃ₐ[L] ProfileAlgebra L σ
  /-- Explicit `k`-basis of `ker D` indexed by sign profiles `σ → ℤˣ`. -/
  kerBasisBase : Module.Basis (σ → ℤˣ) k (LinearMap.ker D.toLinearMap)
  /-- Base-changed `L`-basis of `ker (D.toLinearMap.baseChange L)`. -/
  kerBasisExt : Module.Basis (σ → ℤˣ) L (LinearMap.ker (D.toLinearMap.baseChange L))
  /-- Rank equality `finrank L (ker (D.toLinearMap.baseChange L)) = 2 ^ |σ|`. -/
  finrank_L : Module.finrank L (LinearMap.ker (D.toLinearMap.baseChange L)) = 2 ^ Nat.card σ
  /-- Galois equivariance of coordinates in `kerBasisExt`. -/
  galois_coords : ∀ (g : L ≃ₐ[k] L)
    (x : LinearMap.ker (D.toLinearMap.baseChange L)) (ω : σ → ℤˣ),
    kerBasisExt.repr (galoisAction D.toLinearMap g x) ω = g (kerBasisExt.repr x ω)

/-- Canonical constructor of `HorizontalProfileResiduePackage` from `D (a ⊗ 1) = δ a ⊗ 1` and
`ker δ = k · 1`. -/
def HorizontalProfileResiduePackage.ofDerivation {k L A : Type*} [Field k] [Invertible (2 : k)]
    [CommRing L] [Nontrivial L] [Algebra k L]
    [CommRing A] [Nontrivial A] [Algebra k A] {σ : Type*} [Fintype σ]
    (D : Derivation k (A ⊗[k] ProfileAlgebra k σ) (A ⊗[k] ProfileAlgebra k σ))
    (δ : A →ₗ[k] A) (hD : ∀ a, D (a ⊗ₜ 1) = δ a ⊗ₜ 1)
    (hδ : LinearMap.ker δ = LinearMap.range (Algebra.linearMap k A)) :
    HorizontalProfileResiduePackage k L A σ D where
  profileTensorEquiv := profileBaseChangeTensorEquiv k L σ
  kerBasisBase := kerDerivationBasis σ D δ hD hδ (algebraMap k A).injective
  kerBasisExt := kerBaseChangeBasis L D.toLinearMap
    (kerDerivationBasis σ D δ hD hδ (algebraMap k A).injective)
  finrank_L := (ker_derivation_baseChange_galois D δ hD hδ).2.1
  galois_coords := (ker_derivation_baseChange_galois D δ hD hδ).2.2.2

end ResidueFiberBridge

end ProfileBaseChangeResidue

/-!
## Section 5: Pole Rescaling, Valuation Scale, Rescaled Relations, and Reciprocal Point Assembly
-/

section ValuationPoleReciprocal

open scoped PowerSeries

/-! ### 5.1 Canonicity, proof-irrelevance, linearity, and degree bounds -/

section PoleRescalingStructure

variable {O k : Type*} [CommRing O] [Field k]

/-- In an integral domain `O` with `b ≠ 0`, `normalized b d A low` is the unique power series `N`
satisfying `PowerSeries.rescale b A = PowerSeries.C (b ^ d) * N`. -/
theorem normalized_unique [IsDomain O] {b : O} (hb : b ≠ 0) (d : ℕ) (A : O⟦X⟧)
    (low : ∀ n < d, b ^ (d - n) ∣ A.coeff n) {N : O⟦X⟧}
    (hN : PowerSeries.rescale b A = PowerSeries.C (b ^ d) * N) :
    N = normalized b d A low := by
  have hC : (PowerSeries.C (b ^ d) : O⟦X⟧) ≠ 0 := fun h =>
    pow_ne_zero d hb (PowerSeries.C_injective (h.trans (map_zero _).symm))
  exact mul_left_cancel₀ hC (hN.symm.trans (rescale_eq b d A low))

/-- In an integral domain `O` with `b ≠ 0`, `normalized b d A low` is independent of the choice of
divisibility proof `low`. -/
theorem normalized_proof_irrel [IsDomain O] {b : O} (hb : b ≠ 0) (d : ℕ) (A : O⟦X⟧)
    (low₁ low₂ : ∀ n < d, b ^ (d - n) ∣ A.coeff n) :
    normalized b d A low₁ = normalized b d A low₂ :=
  normalized_unique hb d A low₂ (rescale_eq b d A low₁)

/-- Independence of `reduced` from the divisibility witness `low`. -/
theorem reduced_proof_irrel [IsDomain O] (res : O →+* k) {b : O} (hb : b ≠ 0) (d : ℕ) (A : O⟦X⟧)
    (low₁ low₂ : ∀ n < d, b ^ (d - n) ∣ A.coeff n) :
    reduced res b d A low₁ = reduced res b d A low₂ := by
  simp only [reduced, normalized_proof_irrel hb d A low₁ low₂]

/-- Independence of `reciprocal` from the divisibility witness `low`. -/
theorem reciprocal_proof_irrel [IsDomain O] (res : O →+* k) {b : O} (hb : b ≠ 0) (d : ℕ)
    (A : O⟦X⟧) (low₁ low₂ : ∀ n < d, b ^ (d - n) ∣ A.coeff n) :
    reciprocal res b d A low₁ = reciprocal res b d A low₂ := by
  simp only [reciprocal, reduced_proof_irrel res hb d A low₁ low₂]

/-- The degree-`d` coefficient of `normalized b d A low` is `A.coeff d`. -/
theorem coeff_normalized_top (b : O) (d : ℕ) (A : O⟦X⟧)
    (low : ∀ n < d, b ^ (d - n) ∣ A.coeff n) :
    (normalized b d A low).coeff d = A.coeff d := by
  simp [normalized]

/-- Additivity of `normalized` in an integral domain with `b ≠ 0`. -/
theorem normalized_add [IsDomain O] {b : O} (hb : b ≠ 0) (d : ℕ) (A₁ A₂ : O⟦X⟧)
    (low₁ : ∀ n < d, b ^ (d - n) ∣ A₁.coeff n)
    (low₂ : ∀ n < d, b ^ (d - n) ∣ A₂.coeff n) :
    normalized b d (A₁ + A₂)
      (fun n hn => by rw [map_add]; exact dvd_add (low₁ n hn) (low₂ n hn)) =
      normalized b d A₁ low₁ + normalized b d A₂ low₂ := by
  symm
  apply normalized_unique hb d (A₁ + A₂)
  rw [map_add, mul_add, rescale_eq b d A₁ low₁, rescale_eq b d A₂ low₂]

/-- Scalar compatibility of `normalized` with `PowerSeries.C r * A`. -/
theorem normalized_C_mul [IsDomain O] {b : O} (hb : b ≠ 0) (d : ℕ) (r : O) (A : O⟦X⟧)
    (low : ∀ n < d, b ^ (d - n) ∣ A.coeff n) :
    normalized b d (PowerSeries.C r * A)
      (fun n hn => by rw [PowerSeries.coeff_C_mul]; exact dvd_mul_of_dvd_right (low n hn) r) =
      PowerSeries.C r * normalized b d A low := by
  symm
  apply normalized_unique hb d (PowerSeries.C r * A)
  have hC : PowerSeries.rescale b (PowerSeries.C r) = PowerSeries.C r := by
    ext n
    cases n <;> simp [PowerSeries.coeff_C]
  rw [map_mul, hC, rescale_eq b d A low]
  ring

/-- The degree of the reciprocal polynomial is bounded by the pole order `d`. -/
theorem natDegree_reciprocal_le (res : O →+* k) (b : O) (d : ℕ) (A : O⟦X⟧)
    (low : ∀ n < d, b ^ (d - n) ∣ A.coeff n) :
    (reciprocal res b d A low).natDegree ≤ d := by
  calc
    (reciprocal res b d A low).natDegree
      ≤ max d (reduced res b d A low).natDegree := Polynomial.natDegree_reflect_le
    _ = d := max_eq_left (natDegree_reduced_le res b d A low)

/-- Explicit coefficient formula for `reciprocal`: for `m ≤ d`, the `m`-th coefficient of
`reciprocal` is the `(d - m)`-th coefficient of `reduced`. -/
theorem coeff_reciprocal_of_le (res : O →+* k) (b : O) (d : ℕ) (A : O⟦X⟧)
    (low : ∀ n < d, b ^ (d - n) ∣ A.coeff n) {m : ℕ} (hm : m ≤ d) :
    (reciprocal res b d A low).coeff m = (reduced res b d A low).coeff (d - m) := by
  simp [reciprocal, Polynomial.coeff_reflect, Polynomial.revAt_le hm]

/-- When a low coefficient `n < d` achieves the minimizing valuation (`A.coeff n = b ^ (d - n) * c`
with `c` a unit), the reciprocal polynomial has degree at least `d - n > 0`. -/
theorem natDegree_reciprocal_pos [IsDomain O] (res : O →+* k) (b : O) (hb : b ≠ 0) (d : ℕ)
    (A : O⟦X⟧) (low : ∀ n < d, b ^ (d - n) ∣ A.coeff n) {n : ℕ} (hn : n < d)
    {c : O} (hc : IsUnit c) (ha : A.coeff n = b ^ (d - n) * c) :
    0 < (reciprocal res b d A low).natDegree := by
  have hne : (reciprocal res b d A low).coeff (d - n) ≠ 0 := by
    rw [coeff_reciprocal_of_le res b d A low (Nat.sub_le d n), show d - (d - n) = n by omega]
    exact coeff_reduced_ne_zero res b hb d A low hn hc ha
  have hle : d - n ≤ (reciprocal res b d A low).natDegree :=
    Polynomial.le_natDegree_of_ne_zero hne
  omega

/-- Under the minimizing low-coefficient hypothesis, the reduced rational function
`reducedValue res b d A low` is nonconstant in `RatFunc k`. -/
theorem reducedValue_ne_C [IsDomain O] (res : O →+* k) (b : O) (hb : b ≠ 0) (d : ℕ)
    (A : O⟦X⟧) (low : ∀ n < d, b ^ (d - n) ∣ A.coeff n) {n : ℕ} (hn : n < d)
    {c : O} (hc : IsUnit c) (ha : A.coeff n = b ^ (d - n) * c) (a : k) :
    reducedValue res b d A low ≠ RatFunc.C a := by
  intro h
  rw [← aeval_reciprocal res b d A low] at h
  have hC : Polynomial.aeval (RatFunc.X⁻¹ : RatFunc k) (Polynomial.C a) = RatFunc.C a := by
    simp
  have hinj : Function.Injective (Polynomial.aeval (R := k) (RatFunc.X⁻¹ : RatFunc k)).toRingHom :=
    transcendental_iff_injective.mp (fun h' => RatFunc.transcendental_X (IsAlgebraic.inv_iff.mp h'))
  exact reciprocal_ne_C res b hb d A low hn hc ha a (hinj (h.trans hC.symm))

/-- Uniqueness of the reciprocal polynomial point on `Algebra.adjoin R (Set.range t)`. -/
theorem reciprocalPoint_unique {ι R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (t : ι → S) {χ₁ χ₂ : Algebra.adjoin R (Set.range t) →+* Polynomial k}
    (hC : ∀ a, χ₁ (algebraMap R _ a) = χ₂ (algebraMap R _ a))
    (hX : ∀ j, χ₁ (adjoinSymbol (R := R) t j) = χ₂ (adjoinSymbol (R := R) t j)) :
    χ₁ = χ₂ := by
  let ev := (MvPolynomial.aeval (R := R) t).codRestrict (Algebra.adjoin R (Set.range t))
    (fun p => by rw [← MvPolynomial.aeval_range]; exact ⟨p, rfl⟩)
  have hev : Function.Surjective ev := by
    rintro ⟨x, hx⟩
    rw [← MvPolynomial.aeval_range] at hx
    obtain ⟨p, hp⟩ := hx
    exact ⟨p, Subtype.ext hp⟩
  have hcomp : χ₁.comp ev.toRingHom = χ₂.comp ev.toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro a
      change χ₁ (ev (MvPolynomial.C a)) = χ₂ (ev (MvPolynomial.C a))
      have hCa : ev (MvPolynomial.C a) = algebraMap R _ a := Subtype.ext (MvPolynomial.aeval_C t a)
      rw [hCa, hC a]
    · intro j
      change χ₁ (ev (MvPolynomial.X j)) = χ₂ (ev (MvPolynomial.X j))
      have hXj : ev (MvPolynomial.X j) = adjoinSymbol (R := R) t j :=
        Subtype.ext (MvPolynomial.aeval_X t j)
      rw [hXj, hX j]
  refine RingHom.ext fun x => ?_
  obtain ⟨p, rfl⟩ := hev x
  exact RingHom.congr_fun hcomp p

/-- Specializing a reciprocal point `χ : S →+* Polynomial k` at `U = 0` gives the pin
homomorphism `S →+* k` sending each `t j` to `res ((A j).coeff d)`. -/
theorem reciprocalPoint_eval_zero_pin {ι R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (base : R →+* O) (res : O →+* k) (b : O) (d : ℕ) (A : ι → O⟦X⟧)
    (low : ∀ j n, n < d → b ^ (d - n) ∣ (A j).coeff n) (t : ι → S)
    (χ : S →+* Polynomial k)
    (hC : ∀ a, χ (algebraMap R S a) = Polynomial.C (res (base a)))
    (hX : ∀ j, χ (t j) = reciprocal res b d (A j) (low j)) :
    let pin : S →+* k := (Polynomial.evalRingHom (0 : k)).comp χ
    (∀ a, pin (algebraMap R S a) = res (base a)) ∧
    (∀ j, pin (t j) = res ((A j).coeff d)) := by
  intro pin
  refine ⟨fun a => ?_, fun j => ?_⟩
  · simp [pin, hC]
  · simp [pin, hX, reciprocal_eval_zero]

end PoleRescalingStructure

/-! ### 5.2 End-to-End Valuation-Scale + Pole-Rescaling + Reciprocal-Point Unification -/

section ValuationScaleReciprocalBridge

/-- Specializing `ValuationScale.exists_valuation_scale` to the finite set `ι × Fin d` of low
coefficients `(A j).coeff n` (`n < d`) with exponents `d - n > 0`: produces a single nonzero
scale `b : O` of zero residue achieving the minimal slope across all `j : ι` and `n < d`. -/
theorem exists_common_scale_for_series {K ι : Type*} [Field K] [IsAlgClosed K] [Finite ι]
    (O : ValuationSubring K) (d : ℕ) (A : ι → O⟦X⟧)
    (hres : ∀ j (n : ℕ), n < d → IsLocalRing.residue O ((A j).coeff n) = 0)
    (hne : ∃ j, ∃ n < d, (A j).coeff n ≠ 0) :
    ∃ b : O, b ≠ 0 ∧ IsLocalRing.residue O b = 0 ∧
      (∀ j n, n < d → b ^ (d - n) ∣ (A j).coeff n) ∧
      ∃ j₀, ∃ n₀ < d, (A j₀).coeff n₀ = b ^ (d - n₀) := by
  let a : ι × Fin d → O := fun p => (A p.1).coeff p.2.val
  let m : ι × Fin d → ℕ := fun p => d - p.2.val
  have hm : ∀ p : ι × Fin d, 0 < m p := fun p => Nat.sub_pos_of_lt p.2.isLt
  have hres' : ∀ p : ι × Fin d, IsLocalRing.residue O (a p) = 0 :=
    fun p => hres p.1 p.2.val p.2.isLt
  have hne' : ∃ p : ι × Fin d, a p ≠ 0 := by
    obtain ⟨j, n, hn, hnz⟩ := hne
    exact ⟨(j, ⟨n, hn⟩), hnz⟩
  obtain ⟨b, hb0, hbr, hdvd, ⟨j₀, ⟨n₀, hn₀⟩⟩, heq⟩ :=
    exists_valuation_scale O a m hm hres' hne'
  refine ⟨b, hb0, hbr, fun j n hn => hdvd (j, ⟨n, hn⟩), j₀, n₀, hn₀, heq⟩

/-- **Complete End-to-End Blueprint §3.2 Unification** (`ValuationScale` + `PoleRescaling` +
`RescaledRelations` + `ReciprocalPoint`):
over the valuation ring `O` of an algebraically closed field `K` with residue field
`k = IsLocalRing.ResidueField O`, given finitely many generators `t : ι → S` of an `R`-algebra
`S` and a Laurent-series point `φ : S →+* F` of common pole order `d` whose low coefficients
vanish in `k` and are not all zero, there exists a **nonconstant** polynomial-valued point
`χ : S →+* Polynomial k` over `res ∘ base` hitting the prescribed pin at `U = 0`, bounded in
degree by `d`, with `0 < (χ (t j₀)).natDegree` for some `j₀`, and recovering the relation-preserving
reduced rational-function point upon substituting `U = X⁻¹`. -/
theorem exists_nonconstant_reciprocal_point {K ι R F S : Type*} [Field K] [IsAlgClosed K]
    [Finite ι] [CommRing R] [Field F] [CommRing S] [Algebra R S]
    (O : ValuationSubring K) (t : ι → S) (ht : Algebra.adjoin R (Set.range t) = ⊤)
    (embed : O⟦X⟧ →+* F) (hinj : Function.Injective embed) (base : R →+* O)
    (d : ℕ) (A : ι → O⟦X⟧)
    (hres : ∀ j n, n < d → IsLocalRing.residue O ((A j).coeff n) = 0)
    (hne : ∃ j, ∃ n < d, (A j).coeff n ≠ 0)
    (φ : S →+* F)
    (hC : ∀ a, φ (algebraMap R S a) = embed (PowerSeries.C (base a)))
    (hX : ∀ j, embed (A j) = embed (PowerSeries.X ^ d) * φ (t j)) :
    ∃ (b : O) (low : ∀ j n, n < d → b ^ (d - n) ∣ (A j).coeff n)
      (χ : S →+* Polynomial (IsLocalRing.ResidueField O)),
      b ≠ 0 ∧ IsLocalRing.residue O b = 0 ∧
      (∀ a, χ (algebraMap R S a) = Polynomial.C (IsLocalRing.residue O (base a))) ∧
      (∀ j, χ (t j) = reciprocal (IsLocalRing.residue O) b d (A j) (low j)) ∧
      (∀ j, (χ (t j)).eval 0 = IsLocalRing.residue O ((A j).coeff d)) ∧
      (∀ j, (χ (t j)).natDegree ≤ d) ∧
      (∃ j₀, 0 < (χ (t j₀)).natDegree ∧ ∀ a, χ (t j₀) ≠ Polynomial.C a) := by
  obtain ⟨b, hb0, hbr, low, j₀, n₀, hn₀, heq⟩ :=
    exists_common_scale_for_series O d A hres hne
  obtain ⟨χ, hχC, hχX⟩ := exists_reciprocal_point_of_generators t ht embed hinj base
    (IsLocalRing.residue O) b hb0 hbr d A low φ hC hX
  have heq' : (A j₀).coeff n₀ = b ^ (d - n₀) * 1 := by rw [mul_one]; exact heq
  refine ⟨b, low, χ, hb0, hbr, hχC, hχX, ?_, ?_, j₀, ?_, ?_⟩
  · intro j
    rw [hχX j, reciprocal_eval_zero]
  · intro j
    rw [hχX j]
    exact natDegree_reciprocal_le _ b d (A j) (low j)
  · rw [hχX j₀]
    exact natDegree_reciprocal_pos _ b hb0 d (A j₀) (low j₀) hn₀ isUnit_one heq'
  · intro a
    rw [hχX j₀]
    exact reciprocal_ne_C _ b hb0 d (A j₀) (low j₀) hn₀ isUnit_one heq' a

end ValuationScaleReciprocalBridge

/-! ### 5.3 DVR Pole Rescaling and Rigidity of Reciprocal Points on `ProfileAlgebra` -/

section DVRAndProfileRigidity

/-- In any discrete valuation ring `O`, every uniformizer `π` (`Irreducible π`) vanishes under
`IsLocalRing.residue O`. -/
theorem dvr_uniformizer_residue_zero {O : Type*} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] {π : O} (hπ : Irreducible π) :
    IsLocalRing.residue O π = 0 :=
  (IsLocalRing.residue_eq_zero_iff π).mpr ((IsLocalRing.mem_maximalIdeal π).mpr hπ.not_isUnit)

/-- **DVR Pole-Rescaling Reciprocal Point** (bridging `ResidueFiberTorsionFree` and
`ReciprocalPoint` without `IsAlgClosed`): over a DVR `O` with uniformizer `π` and positive power
scale `b = π ^ e` (`0 < e`), any generating family with low-degree divisibility by `b ^ (d - n)`
induces a polynomial point over `IsLocalRing.ResidueField O` hitting the prescribed pin at `0`. -/
theorem dvr_exists_reciprocal_point {ι R O F S : Type*} [CommRing R] [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [Field F] [CommRing S] [Algebra R S]
    {π : O} (hπ : Irreducible π) {e : ℕ} (he : 0 < e)
    (t : ι → S) (ht : Algebra.adjoin R (Set.range t) = ⊤)
    (embed : O⟦X⟧ →+* F) (hinj : Function.Injective embed) (base : R →+* O)
    (d : ℕ) (A : ι → O⟦X⟧)
    (low : ∀ j n, n < d → (π ^ e) ^ (d - n) ∣ (A j).coeff n)
    (φ : S →+* F)
    (hC : ∀ a, φ (algebraMap R S a) = embed (PowerSeries.C (base a)))
    (hX : ∀ j, embed (A j) = embed (PowerSeries.X ^ d) * φ (t j)) :
    ∃ χ : S →+* Polynomial (IsLocalRing.ResidueField O),
      (∀ a, χ (algebraMap R S a) = Polynomial.C (IsLocalRing.residue O (base a))) ∧
      (∀ j, χ (t j) = reciprocal (IsLocalRing.residue O) (π ^ e) d (A j) (low j)) ∧
      (∀ j, (χ (t j)).eval 0 = IsLocalRing.residue O ((A j).coeff d)) := by
  have hb0 : π ^ e ≠ 0 := pow_ne_zero e hπ.ne_zero
  have hbr : IsLocalRing.residue O (π ^ e) = 0 := by
    rw [map_pow, dvr_uniformizer_residue_zero hπ, zero_pow he.ne']
  obtain ⟨χ, hχC, hχX⟩ := exists_reciprocal_point_of_generators t ht embed hinj base
    (IsLocalRing.residue O) (π ^ e) hb0 hbr d A low φ hC hX
  exact ⟨χ, hχC, hχX, fun j => by rw [hχX j, reciprocal_eval_zero]⟩

/-- In a polynomial ring `Polynomial k` over a domain `k`, every square root of `1` is `1` or
`-1` (hence a constant polynomial). -/
theorem polynomial_eq_one_or_neg_one_of_sq_eq_one {k : Type*} [CommRing k] [IsDomain k]
    {p : Polynomial k} (hp : p ^ 2 = 1) :
    p = 1 ∨ p = -1 := by
  have hfac : (p - 1) * (p + 1) = 0 := by
    calc
      (p - 1) * (p + 1) = p ^ 2 - 1 := by ring
      _ = 0 := sub_eq_zero.mpr hp
  rcases mul_eq_zero.mp hfac with h | h
  · exact Or.inl (sub_eq_zero.mp h)
  · exact Or.inr (eq_neg_of_add_eq_zero_left h)

/-- **Rigidity of polynomial points on `ProfileAlgebra`** (bridging `ReciprocalPoint`,
`ProfileKernel`, and `ProfileBaseChange`): for any domain `k`, every ring homomorphism
`χ : ProfileAlgebra R σ →+* Polynomial k` maps every generator `v s` to a constant sign
`Polynomial.C ((ω s : ℤ) : k)` for a sign profile `ω : σ → ℤˣ`; in particular, every
`k`-algebra homomorphism `ProfileAlgebra k σ →ₐ[k] Polynomial k` factors through `Polynomial.C`
and is annihilated by every `k`-derivation of `Polynomial k`. -/
theorem profileAlgebra_polynomial_point_rigidity {R k : Type*} [CommRing R] [CommRing k]
    [IsDomain k] {σ : Type*} (χ : ProfileAlgebra R σ →+* Polynomial k) :
    ∃ ω : σ → ℤˣ, ∀ s : σ, χ (v s) = Polynomial.C ((ω s : ℤ) : k) := by
  have hsign : ∀ s : σ, ∃ ε : ℤˣ, χ (v s) = Polynomial.C ((ε : ℤ) : k) := by
    intro s
    have hsq : (χ (v s)) ^ 2 = 1 := by
      rw [← map_pow, v_sq, map_one]
    rcases polynomial_eq_one_or_neg_one_of_sq_eq_one hsq with h | h
    · exact ⟨1, by simp [h]⟩
    · exact ⟨-1, by simp [h]⟩
  choose ω hω using hsign
  exact ⟨ω, hω⟩

/-- Every `k`-algebra map `χ : ProfileAlgebra k σ →ₐ[k] Polynomial k` over a domain `k` is
constant: `χ x = Polynomial.C (eval x ω)` for a sign profile `ω`. -/
theorem profileAlgebra_algHom_polynomial_eq_C {k : Type*} [CommRing k] [IsDomain k]
    {σ : Type*} (χ : ProfileAlgebra k σ →ₐ[k] Polynomial k) :
    ∃ ω : σ → ℤˣ, ∀ x : ProfileAlgebra k σ, χ x = Polynomial.C (SignIdempotents.eval x ω) := by
  obtain ⟨ω, hω⟩ := profileAlgebra_polynomial_point_rigidity χ.toRingHom
  refine ⟨ω, fun x => ?_⟩
  let rhs : ProfileAlgebra k σ →ₐ[k] Polynomial k :=
    (Polynomial.CAlgHom (R := k)).comp ((Pi.evalAlgHom k (fun _ => k) ω).comp SignIdempotents.eval)
  have heq : χ = rhs := by
    refine ProfileAlgebra.algHom_ext fun s => ?_
    simpa [rhs] using hω s
  exact AlgHom.congr_fun heq x

/-- Every `k`-algebra map `χ : ProfileAlgebra k σ →ₐ[k] Polynomial k` over a domain `k` with `2`
invertible is constant (`χ x = Polynomial.C (eval x ω)`) and annihilated by every `k`-derivation
of `Polynomial k`. -/
theorem profileAlgebra_algHom_polynomial_constant {k : Type*} [CommRing k] [IsDomain k]
    [Invertible (2 : k)] {σ : Type*} (χ : ProfileAlgebra k σ →ₐ[k] Polynomial k) :
    (∃ ω : σ → ℤˣ, ∀ x : ProfileAlgebra k σ, χ x = Polynomial.C (SignIdempotents.eval x ω)) ∧
    (∀ (M : Type*) [AddCommGroup M] [Module (Polynomial k) M] [Module k M]
      (D : Derivation k (Polynomial k) M) (x : ProfileAlgebra k σ), D (χ x) = 0) :=
  ⟨profileAlgebra_algHom_polynomial_eq_C χ, fun _ _ _ _ D x => derivation_apply_algHom D χ x⟩

/-- **Package 5 (`ValuationPoleReciprocalPackage`)**: packages a valuation subring `O ⊆ K`,
a common minimizing scale `b : O`, the normalized/reduced/reciprocal coordinates, and a
nonconstant reciprocal polynomial point `χ : S →+* Polynomial (ResidueField O)` hitting the pin
at `U = 0`. -/
structure ValuationPoleReciprocalPackage {K ι R S : Type*} [Field K] [CommRing R]
    [CommRing S] [Algebra R S] (O : ValuationSubring K) (t : ι → S) (base : R →+* O)
    (d : ℕ) (A : ι → O⟦X⟧) where
  /-- Common minimizing scale `b ∈ O`. -/
  scale : O
  /-- `b ≠ 0`. -/
  scale_ne_zero : scale ≠ 0
  /-- `b` lies in the maximal ideal (`residue O b = 0`). -/
  scale_res_zero : IsLocalRing.residue O scale = 0
  /-- Low-degree divisibility witnesses. -/
  low : ∀ j n, n < d → scale ^ (d - n) ∣ (A j).coeff n
  /-- Reciprocal polynomial point `χ : S →+* Polynomial (ResidueField O)`. -/
  point : S →+* Polynomial (IsLocalRing.ResidueField O)
  /-- Action on constants `R`. -/
  point_const : ∀ a, point (algebraMap R S a) = Polynomial.C (IsLocalRing.residue O (base a))
  /-- Action on marked generators `t j`. -/
  point_gen : ∀ j, point (t j) = reciprocal (IsLocalRing.residue O) scale d (A j) (low j)
  /-- Pin specialization at `U = 0`. -/
  pin_at_zero : ∀ j, (point (t j)).eval 0 = IsLocalRing.residue O ((A j).coeff d)
  /-- Existence of a nonconstant coordinate `χ (t j₀)`. -/
  nonconstant_coord : ∃ j₀, 0 < (point (t j₀)).natDegree

/-- Canonical construction of `ValuationPoleReciprocalPackage` from the hypotheses of
`exists_nonconstant_reciprocal_point`. -/
def ValuationPoleReciprocalPackage.ofValuationSeries {K ι R F S : Type*} [Field K] [IsAlgClosed K]
    [Finite ι] [CommRing R] [Field F] [CommRing S] [Algebra R S]
    (O : ValuationSubring K) (t : ι → S) (ht : Algebra.adjoin R (Set.range t) = ⊤)
    (embed : O⟦X⟧ →+* F) (hinj : Function.Injective embed) (base : R →+* O)
    (d : ℕ) (A : ι → O⟦X⟧)
    (hres : ∀ j n, n < d → IsLocalRing.residue O ((A j).coeff n) = 0)
    (hne : ∃ j, ∃ n < d, (A j).coeff n ≠ 0)
    (φ : S →+* F)
    (hC : ∀ a, φ (algebraMap R S a) = embed (PowerSeries.C (base a)))
    (hX : ∀ j, embed (A j) = embed (PowerSeries.X ^ d) * φ (t j)) :
    ValuationPoleReciprocalPackage O t base d A := by
  have hex := exists_nonconstant_reciprocal_point O t ht embed hinj base d A hres hne φ hC hX
  let b := Classical.choose hex
  have hb := Classical.choose_spec hex
  let low := Classical.choose hb
  have hlow := Classical.choose_spec hb
  let χ := Classical.choose hlow
  have hχ := Classical.choose_spec hlow
  exact
    { scale := b
      scale_ne_zero := hχ.1
      scale_res_zero := hχ.2.1
      low := low
      point := χ
      point_const := hχ.2.2.1
      point_gen := hχ.2.2.2.1
      pin_at_zero := hχ.2.2.2.2.1
      nonconstant_coord := ⟨hχ.2.2.2.2.2.2.choose, hχ.2.2.2.2.2.2.choose_spec.1⟩ }

end DVRAndProfileRigidity

end ValuationPoleReciprocal

/-!
## Section 6: Cross-Pillar Master Theorems and Grand Unification of All 15 Leaves
-/

section MasterGrandUnification

open scoped PowerSeries

/-- **Master Theorem 1 (Radial Lattice ↔ Quantum Torus ↔ Cohomology/Associator ↔ Offset &
Torus Intersection)**: unifies leaves 1–6 (`RadialLambda`, `RadialQuantumTorus`,
`LatticeThirdCohomology`, `RadialAssociator`, `OffsetFunctional`, `TorusIntersection`). -/
theorem master_radial_lattice_torus_associator_intersection {R : Type*} [CommRing R] (u : Rˣ)
    (hu : ∀ k : ℤ, k ≠ 0 → IsSMulRegular R (((u ^ (2 * k) : Rˣ) : R) - 1)) :
    (∀ x y : ↥RadialLat,
      2 * latticeForm x y = detPair x.val y.val ∧
      detPair x.val y.val = OffsetFunctional.det x.val y.val ∧
      OffsetFunctional.det x.val y.val = TorusIntersection.pairing x.val y.val) ∧
    Subalgebra.center R (RadialTorus R u) = ⊥ ∧
    Function.Surjective (multCoboundary₂Hom R) ∧
    (∀ α : ↥RadialLat → ↥RadialLat → Rˣ, IsMultTwoCocycle α →
      ((∃ f : ↥RadialLat → Rˣ, α = (fun a b => u ^ (latticeForm a b)) * multCoboundary₁ f) ↔
        commPairing α basisVec₁ basisVec₂ = u ^ (-2 : ℤ))) ∧
    (∀ m₁ m₂ b b₁ : ℤ,
      |TorusIntersection.pairing (2 * m₁, b₁) (2 * m₂, b - b₁)| =
        2 * |(m₁ + m₂) * b₁ - m₁ * b|) :=
  ⟨fun x y => (RadialLatticePairingPackage.canonical.two_mul_eq_all x y),
    center_radialTorus_eq_bot u hu,
    multCoboundary₂Hom_surjective R,
    fun _ hα => radialFactorSet_cohomologous_iff u hα,
    abs_pairing_two_intersection⟩

/-- **Master Theorem 2 (Horizontal Poles ↔ Length-Zero Reduction ↔ Profile Kernel ↔
Galois-Equivariant Base Change ↔ DVR Torsion-Free Residue Fibers)**: unifies leaves 7–11
(`HorizontalPoles`, `HorizontalLengthZero`, `ProfileKernel`, `ProfileBaseChange`,
`ResidueFiberTorsionFree`). -/
theorem master_horizontal_profile_baseChange_residueFiber
    {k L A : Type*} [Field k] [Invertible (2 : k)] [CommRing L] [Nontrivial L] [Algebra k L]
    [CommRing A] [Nontrivial A] [Algebra k A] {σ : Type*} [Fintype σ]
    (D : Derivation k (A ⊗[k] ProfileAlgebra k σ) (A ⊗[k] ProfileAlgebra k σ))
    (δA : A →ₗ[k] A) (hD : ∀ a, D (a ⊗ₜ 1) = δA a ⊗ₜ 1)
    (hδA : LinearMap.ker δA = LinearMap.range (Algebra.linearMap k A))
    {V K₀ H Hk Hm : Type*} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
    [Invertible (2 : V)] [Field K₀] [Algebra V K₀] [IsFractionRing V K₀]
    [Algebra V k] [AddCommGroup H] [Module V H] [AddCommGroup Hk] [Module V Hk]
    [Module k Hk] [AddCommGroup Hm] [Module V Hm] [Subsingleton Hm]
    {π : V} (hπ : Irreducible π) {f : Hm →ₗ[V] H} {g : H →ₗ[V] Hk}
    (hf : Function.Exact f (LinearMap.lsmul V H π))
    (hg : Function.Exact (LinearMap.lsmul V H π) g)
    (φV : ProfileAlgebra V σ →ₗ[V] H) (φk : ProfileAlgebra k σ →ₗ[k] Hk)
    (hred : ∀ x : ProfileAlgebra V σ, g (φV x) = φk (ProfileAlgebra.baseChange V k x)) :
    Module.finrank L (LinearMap.ker (D.toLinearMap.baseChange L)) = 2 ^ Nat.card σ ∧
    IsSMulRegular H π ∧
    Module.IsTorsionFree V H ∧
    Function.Injective (quotientToResidue hg) ∧
    (∀ x y : H, (1 : K₀) ⊗ₜ[V] x = (1 : K₀) ⊗ₜ[V] y → x = y) ∧
    (∀ ω : σ → ℤˣ, g (φV (signIdempotent (k := V) ω)) = φk (signIdempotent (k := k) ω)) := by
  have hgb := ker_derivation_baseChange_galois (L := L) D δA hD hδA
  have hres := integral_signIdempotent_unique_and_reduces (K₀ := K₀) hπ hf hg φV φk hred
  exact ⟨hgb.2.1, isSMulRegular_uniformizer_of_exact hf, isTorsionFree_of_exact hπ hf,
    hres.2.1, hres.1, hres.2.2⟩

/-- **Master Theorem 3 (Valuation Scale ↔ Pole Rescaling ↔ Rescaled Relations ↔
Reciprocal Point ↔ Profile Rigidity)**: unifies leaves 9, 10, 12, 13, 14, 15
(`ProfileKernel`, `ProfileBaseChange`, `PoleRescaling`, `RescaledRelations`, `ReciprocalPoint`,
`ValuationScale`). -/
theorem master_valuation_pole_rescaling_reciprocal_profile
    {K ι R F S : Type*} [Field K] [IsAlgClosed K] [Finite ι] [CommRing R] [Field F]
    [CommRing S] [Algebra R S]
    (O : ValuationSubring K)
    (t : ι → S) (ht : Algebra.adjoin R (Set.range t) = ⊤)
    (embed : O⟦X⟧ →+* F) (hinj : Function.Injective embed) (base : R →+* O)
    (d : ℕ) (A : ι → O⟦X⟧)
    (hres : ∀ j n, n < d → IsLocalRing.residue O ((A j).coeff n) = 0)
    (hne : ∃ j, ∃ n < d, (A j).coeff n ≠ 0)
    (φ : S →+* F)
    (hC : ∀ a, φ (algebraMap R S a) = embed (PowerSeries.C (base a)))
    (hX : ∀ j, embed (A j) = embed (PowerSeries.X ^ d) * φ (t j))
    {σ : Type*}
    (ψ : ProfileAlgebra (IsLocalRing.ResidueField O) σ →ₐ[IsLocalRing.ResidueField O]
      Polynomial (IsLocalRing.ResidueField O)) :
    Nonempty (ValuationPoleReciprocalPackage O t base d A) ∧
    (∃ ω : σ → ℤˣ, ∀ x, ψ x = Polynomial.C (SignIdempotents.eval x ω)) :=
  ⟨⟨ValuationPoleReciprocalPackage.ofValuationSeries O t ht embed hinj base d A hres hne φ hC hX⟩,
    profileAlgebra_algHom_polynomial_eq_C ψ⟩

/-- **Top-Level Grand-Unification Bundle (`RadialQuantumTorusHorizontalProfileMasterBundle`)**:
simultaneously packages all five cross-leaf packages spanning all fifteen leaves of
`ExoticS4.Lib.Algebra`. -/
structure RadialQuantumTorusHorizontalProfileMasterBundle
    {k L A K ι R S : Type*} [Field k] [Invertible (2 : k)]
    [CommRing L] [Nontrivial L] [Algebra k L]
    [CommRing A] [Nontrivial A] [Algebra k A]
    [Field K] [CommRing R] [CommRing S] [Algebra R S]
    (u : kˣ) (σ : Type*) [Fintype σ]
    (D : Derivation k (A ⊗[k] ProfileAlgebra k σ) (A ⊗[k] ProfileAlgebra k σ))
    (O : ValuationSubring K) (t : ι → S) (base : R →+* O) (d : ℕ) (B : ι → O⟦X⟧) where
  /-- Package 1: Radial lattice, unimodular pairing, `SL(2, ℤ)` action, offset & intersection. -/
  latticePairing : RadialLatticePairingPackage
  /-- Package 2: Radial quantum torus, `H³(Λ, kˣ) = 0`, and 2-cocycle classification. -/
  torusAssociator : RadialQuantumTorusAssociatorPackage k u
  /-- Package 4: Profile derivation kernel, tensor base change, and Galois equivariance. -/
  profileResidue : HorizontalProfileResiduePackage k L A σ D
  /-- Package 5: Valuation-scale pole rescaling and nonconstant reciprocal polynomial point. -/
  valuationReciprocal : ValuationPoleReciprocalPackage O t base d B

/-- **Grand-Unification Theorem of All 15 Leaves**: constructs the complete
`RadialQuantumTorusHorizontalProfileMasterBundle` and simultaneously establishes:
1. Unimodular radial-lattice pairing matching `OffsetFunctional.det` and
   `TorusIntersection.pairing`,
2. Exactness of `Z² → C² → Z³ → 1` (`H³(Λ, kˣ) = 0`) and `SL(2, ℤ)`-action on `RadialTorus k u`,
3. Pole removal and Galois-equivariant base change of rank `2 ^ |σ|` for the horizontal cable
   profile kernel,
4. DVR residue-fiber torsion-freeness and uniqueness of integral sign-idempotent representatives,
5. Nonconstant valuation-scaled reciprocal polynomial point hitting the prescribed pin at
   `U = 0`. -/
theorem grand_unification_all_fifteen_leaves
    {k L A K ι R F S : Type*} [Field k] [Invertible (2 : k)]
    [CommRing L] [Nontrivial L] [Algebra k L]
    [CommRing A] [Nontrivial A] [Algebra k A]
    [Field K] [IsAlgClosed K] [Finite ι] [CommRing R] [Field F] [CommRing S] [Algebra R S]
    (u : kˣ) (σ : Type*) [Fintype σ]
    (D : Derivation k (A ⊗[k] ProfileAlgebra k σ) (A ⊗[k] ProfileAlgebra k σ))
    (δA : A →ₗ[k] A) (hD : ∀ a, D (a ⊗ₜ 1) = δA a ⊗ₜ 1)
    (hδA : LinearMap.ker δA = LinearMap.range (Algebra.linearMap k A))
    (O : ValuationSubring K) (t : ι → S) (ht : Algebra.adjoin R (Set.range t) = ⊤)
    (embed : O⟦X⟧ →+* F) (hinj : Function.Injective embed) (base : R →+* O)
    (d : ℕ) (B : ι → O⟦X⟧)
    (hres : ∀ j n, n < d → IsLocalRing.residue O ((B j).coeff n) = 0)
    (hne : ∃ j, ∃ n < d, (B j).coeff n ≠ 0)
    (φ : S →+* F)
    (hC : ∀ a, φ (algebraMap R S a) = embed (PowerSeries.C (base a)))
    (hX : ∀ j, embed (B j) = embed (PowerSeries.X ^ d) * φ (t j))
    {V K₀ H Hk Hm : Type*} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
    [Invertible (2 : V)] [Field K₀] [Algebra V K₀] [IsFractionRing V K₀]
    [Algebra V k] [AddCommGroup H] [Module V H] [AddCommGroup Hk] [Module V Hk]
    [Module k Hk] [AddCommGroup Hm] [Module V Hm] [Subsingleton Hm]
    {π : V} (hπ : Irreducible π) {f : Hm →ₗ[V] H} {g : H →ₗ[V] Hk}
    (hf : Function.Exact f (LinearMap.lsmul V H π))
    (hg : Function.Exact (LinearMap.lsmul V H π) g)
    (φV : ProfileAlgebra V σ →ₗ[V] H) (φk : ProfileAlgebra k σ →ₗ[k] Hk)
    (hred : ∀ x : ProfileAlgebra V σ, g (φV x) = φk (ProfileAlgebra.baseChange V k x)) :
    Nonempty (RadialQuantumTorusHorizontalProfileMasterBundle
      (L := L) u σ D O t base d B) ∧
    (∀ m₁ m₂ b b₁ : ℤ,
      |TorusIntersection.pairing (2 * m₁, b₁) (2 * m₂, b - b₁)| =
        2 * |(m₁ + m₂) * b₁ - m₁ * b|) ∧
    Module.IsTorsionFree V H ∧
    Function.Injective (quotientToResidue hg) ∧
    (∀ ω : σ → ℤˣ, g (φV (signIdempotent (k := V) ω)) = φk (signIdempotent (k := k) ω)) := by
  have hbundle :
      RadialQuantumTorusHorizontalProfileMasterBundle (L := L) u σ D O t base d B :=
    { latticePairing := RadialLatticePairingPackage.canonical
      torusAssociator := RadialQuantumTorusAssociatorPackage.canonical k u
      profileResidue := HorizontalProfileResiduePackage.ofDerivation D δA hD hδA
      valuationReciprocal :=
        ValuationPoleReciprocalPackage.ofValuationSeries O t ht embed hinj base d B
          hres hne φ hC hX }
  have hres' := integral_signIdempotent_unique_and_reduces (K₀ := K₀) hπ hf hg φV φk hred
  exact ⟨⟨hbundle⟩, abs_pairing_two_intersection, isTorsionFree_of_exact hπ hf,
    hres'.2.1, hres'.2.2⟩

end MasterGrandUnification

end ExoticS4.Lib.Algebra.RadialQuantumTorusHorizontalProfileAssembly
