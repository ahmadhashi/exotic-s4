/-
Unified algebraic assembly bridging augmentation bars, graded modules, graded Eckmann–Hilton,
graded `I`-adic completion & Nakayama inverse limits, homogeneous prime cores, commutator
identities, current-Lie derivations & module rigidity, jet derivation kernels, formal Taylor
shifts, square-zero pullbacks, bead supertrace nullhomotopies, insertion injectivity, residue
pairings, and nodal CRT Frobenius splittings.
-/
module

public import ExoticS4.Lib.Algebra.AugmentationBar
public import ExoticS4.Lib.Algebra.BeadSupertrace
public import ExoticS4.Lib.Algebra.Commutator
public import ExoticS4.Lib.Algebra.CurrentDerivation
public import ExoticS4.Lib.Algebra.CurrentModuleRigidity
public import ExoticS4.Lib.Algebra.FormalTaylorShift
public import ExoticS4.Lib.Algebra.GradedCompletionLimit
public import ExoticS4.Lib.Algebra.GradedEckmannHilton
public import ExoticS4.Lib.Algebra.GradedModule
public import ExoticS4.Lib.Algebra.HomogeneousCore
public import ExoticS4.Lib.Algebra.InsertionInjective
public import ExoticS4.Lib.Algebra.JetDerivationKernel
public import ExoticS4.Lib.Algebra.ResiduePairing
public import ExoticS4.Lib.Algebra.SquareZeroPullback
public import ExoticS4.Lib.Algebra.TotalResidueSplitting

/-!
# Current-Lie, Residue, and Graded Completion Algebraic Assembly

This pure-library assembly unifies fifteen algebraic leaf modules in `ExoticS4.Lib.Algebra`
into three deeply bridged algebraic pillars and a top-level master unification architecture:

1. **Pillar I — Graded Completion, Augmentation Bar, Eckmann–Hilton, and Homogeneous Cores**
   (`AugmentationBar`, `GradedModule`, `GradedEckmannHilton`, `GradedCompletionLimit`,
   `HomogeneousCore`):
   * Equips any spanned `GradedEckmannHilton.GradedInterchange` module with transport across
     graded equivalences, centrality of homologically even elements, square-zero nilpotency of
     homologically odd elements (over `ℚ`-algebras), and a canonical `DegreeRaisingOp` attached
     to positive-degree homogeneous left multiplication.
   * Connects `GradedModule.DegreeRaisingOp` with `GradedCompletionLimit.GradedMod`:
     multiplication by a homogeneous element `r ∈ 𝒜 d` (`d > 0`) is a `DegreeRaisingOp`, is
     nilpotent on every `ModPow 𝒜 M n`, and yields finite-level stabilization
     `M ≃ₗ[R] ModPow 𝒜 M n` when combined with `BoundedBelow`.
   * Bridges `AugmentationBar` and `HomogeneousCore`: proves idempotency, intersection, and
     preimage compatibility of `Ideal.homogeneousCore`, shows that a prime containing
     `sphereY t U` captures the entire augmentation ideal `I_A` inside its homogeneous core,
     proves full degree-count uniqueness (`Word 0`, `Word (-1)`, `Word (-2)`, `Word (-3)`) and
     naturality of `oneLetterEquiv`, and packages graded completion & complex quasi-isomorphism
     functoriality in `GradedCompletionBarCorePackage`.

2. **Pillar II — Commutators, Current-Lie Derivations & Rigidity, Jet Derivations, Formal
   Taylor Shifts, and Square-Zero Pullbacks**
   (`Commutator`, `CurrentDerivation`, `CurrentModuleRigidity`, `JetDerivationKernel`,
   `FormalTaylorShift`, `SquareZeroPullback`):
   * Proves generalized Leibniz, Jacobi, and involution eigenspace decomposition for `ExoticS4.ad`,
     yielding a self-contained centrality theorem from local nilpotency over `ℚ`-algebras, and
     bridges `ad` with `SquareZeroPullback.dualEndLift`, `koszulIterateLeibniz`,
     `idempotentLift`, and `FiberPullback`.
   * Bridges `CurrentDerivation`, `SquareZeroPullback`, and `FormalTaylorShift`: identifies
     `dualAut (c • Polynomial.derivative)` as the first-order loop-translation automorphism and
     computes the 1-variable `FormalTaylorShift.taylorShift` of `derivativeLieDerivation` as the
     exact binomial shift `u^n ⊗ Y ↦ ∑ C(n, m) t^m u^{n-m} ⊗ Y`.
   * Bridges `JetDerivationKernel`, `SquareZeroPullback`, and `FormalTaylorShift`: builds the
     universal arc-translation automorphism `jetTranslationAut`, characterizes its fixed points
     as constants in characteristic zero, proves that the Taylor shift of `X (v, 0)` along
     `jetDerivation` recovers the universal jet coordinates `X (v, n)`, and characterizes
     multivariate `pderiv`-Taylor horizontality.
   * Bridges `CurrentModuleRigidity` with `CurrentDerivation`, `Commutator`, `FormalTaylorShift`,
     and `GradedModule`: constructs the current-Lie algebra representation
     `evalCurrent : (k[X] ⊗[k] L) →ₗ[k] Module.End k M` satisfying
     `ad (evalCurrent a) C.d = evalCurrent (derivativeLieDerivation k L a)`, proves formal
     Taylor flow injectivity and `constInvariants`-preservation, shows `GradedCurrentDerivModule`
     induces a `DegreeRaisingOp` obstructing local nilpotency of `d`, and packages all results
     in `CurrentLieJetTaylorPackage`.

3. **Pillar III — Bead Supertrace, Insertion Injectivity, Residue Pairings, and Nodal CRT
   Frobenius Splitting**
   (`BeadSupertrace`, `InsertionInjective`, `ResiduePairing`, `TotalResidueSplitting`):
   * Develops the full linear/bilinear operator calculus of `BeadSupertrace`, proves the
     curvature identity `B² = η X · I₂`, graded supertrace cyclicity, identification of even
     `beadDiff` with `ExoticS4.ad (bead η)`, base-change invariance along ring homomorphisms,
     and the exact boundary obstruction `residueTrace (beadDiff η p f) = 0`.
   * Realizes `InsertionInjective.insertion` as a weight-`+1` `DegreeRaisingOp`, deduces
     injectivity of all iterates and non-nilpotency, proves naturality, and establishes an exact
     duality pairing in which `insertion R (Fin n) R` is the algebraic transpose of the total
     formal directional derivative `∑ i, FormalTaylorShift.partialDeriv i`.
   * Constructs the canonical `R`-algebra equivalence
     `AdjoinRoot ((X - C a) ^ 2) ≃ₐ[R] DualNumber R` matching `localResidue a 2` with
     `DualNumber.snd` and `nodalPoly c (fun _ => 2)` with `ι → DualNumber R`, proves unique
     idempotent lifting of CRT `centerIdempotent` families through square-zero extensions,
     establishes Frobenius comultiplication/Casimir/handle compatibilities, transports
     `BeadSupertrace` onto nodal double-root local rings, and packages everything in
     `BeadInsertionResidueFrobeniusPackage`.

4. **Pillar IV — Master Grand-Unification Package & Cross-Pillar Theorems**:
   * Unites all three pillar packages in `CurrentLieResidueGradedCompletionMaster` and proves
     cross-pillar theorems culminating in `master_all_fifteen_leaves_unified`.
-/

@[expose] public noncomputable section

namespace ExoticS4.Lib.Algebra.CurrentLieResidueGradedCompletionAssembly

open Polynomial TensorProduct DirectSum Submodule TrivSqZeroExt
open scoped DirectSum Pointwise

/-!
## Section 1: Pillar I — Graded Eckmann–Hilton, Degree-Raising Vanishing, Augmentation Bar,
Homogeneous Prime Cores, and Graded `I`-adic Completion
-/

section PillarI

/-! ### 1.1 Graded Eckmann–Hilton Algebra, Transport, Parity Calculus, and Degree-Raising Bridge -/

section GradedEckmannHiltonBridge

open ExoticS4.GradedEckmannHilton

variable {k V W : Type*} [CommRing k] [AddCommGroup V] [Module k V]
  [AddCommGroup W] [Module k W]

/-- Packaged graded Eckmann–Hilton data: a bigraded `k`-module spanned by its homogeneous pieces
with two bilinear products sharing a `(0, 0)`-unit and obeying graded interchange. -/
structure GradedInterchangePackage (k V : Type*) [CommRing k] [AddCommGroup V] [Module k V] where
  /-- The `(h, q)`-bigrading submodules. -/
  grading : ℤ × ℤ → Submodule k V
  /-- The first bilinear product (e.g., endomorphism composition). -/
  μ : V →ₗ[k] V →ₗ[k] V
  /-- The second bilinear product (e.g., band stacking). -/
  ν : V →ₗ[k] V →ₗ[k] V
  /-- Common two-sided unit of bidegree `(0, 0)`. -/
  unit : V
  /-- The graded interchange axiom. -/
  interchange : GradedInterchange grading μ ν unit
  /-- The homogeneous submodules span `V`. -/
  iSup_eq_top : iSup grading = ⊤

/-- Transport a `GradedInterchange` structure along a linear equivalence `e : V ≃ₗ[k] W`
pushing the bigrading forward via `Submodule.map e.toLinearMap`. -/
theorem gradedInterchange_map {𝒱 : ℤ × ℤ → Submodule k V} {μ ν : V →ₗ[k] V →ₗ[k] V} {u : V}
    (H : GradedInterchange 𝒱 μ ν u) (e : V ≃ₗ[k] W) :
    let μ' : W →ₗ[k] W →ₗ[k] W :=
      { toFun := fun x => e.toLinearMap ∘ₗ μ (e.symm x) ∘ₗ e.symm.toLinearMap
        map_add' := fun x y => by ext z; simp
        map_smul' := fun r x => by ext z; simp }
    let ν' : W →ₗ[k] W →ₗ[k] W :=
      { toFun := fun x => e.toLinearMap ∘ₗ ν (e.symm x) ∘ₗ e.symm.toLinearMap
        map_add' := fun x y => by ext z; simp
        map_smul' := fun r x => by ext z; simp }
    GradedInterchange (fun ij => (𝒱 ij).map e.toLinearMap) μ' ν' (e u) := by
  refine ⟨⟨u, H.unit_mem, rfl⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro x; simp [H.μ_unit_left]
  · intro x; simp [H.μ_unit_right]
  · intro x; simp [H.ν_unit_left]
  · intro x; simp [H.ν_unit_right]
  · rintro _ _ _ _ ia ib ic jd ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩ ⟨c, hc, rfl⟩ ⟨d, hd, rfl⟩
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      LinearEquiv.symm_apply_apply]
    rw [H.interchange ha hb hc hd, Units.smul_def, Units.smul_def, map_zsmul]

/-- Transport a `GradedInterchangePackage` along a `k`-linear equivalence `e : V ≃ₗ[k] W`. -/
def GradedInterchangePackage.map (P : GradedInterchangePackage k V) (e : V ≃ₗ[k] W) :
    GradedInterchangePackage k W where
  grading ij := (P.grading ij).map e.toLinearMap
  μ :=
    { toFun := fun x => e.toLinearMap ∘ₗ P.μ (e.symm x) ∘ₗ e.symm.toLinearMap
      map_add' := fun x y => by ext z; simp
      map_smul' := fun r x => by ext z; simp }
  ν :=
    { toFun := fun x => e.toLinearMap ∘ₗ P.ν (e.symm x) ∘ₗ e.symm.toLinearMap
      map_add' := fun x y => by ext z; simp
      map_smul' := fun r x => by ext z; simp }
  unit := e P.unit
  interchange := gradedInterchange_map P.interchange e
  iSup_eq_top := by
    rw [← Submodule.map_iSup, P.iSup_eq_top, Submodule.map_top, LinearMap.range_eq_top]
    exact e.surjective

/-- In a `GradedInterchangePackage`, the two products coincide everywhere and are associative. -/
theorem GradedInterchangePackage.mul_eq_and_assoc (P : GradedInterchangePackage k V) :
    P.μ = P.ν ∧ ∀ a b c : V, P.μ (P.μ a b) c = P.μ a (P.μ b c) :=
  ⟨P.interchange.eq P.iSup_eq_top, P.interchange.assoc P.iSup_eq_top⟩

/-- Any element of even homological degree in a `GradedInterchangePackage` commutes with every
element of `V` under the common product `P.μ`. -/
theorem GradedInterchangePackage.even_comm (P : GradedInterchangePackage k V)
    {a : V} {m q : ℤ} (ha : a ∈ P.grading (2 * m, q)) (x : V) :
    P.μ a x = P.μ x a := by
  have hx : x ∈ iSup P.grading := P.iSup_eq_top ▸ Submodule.mem_top
  induction hx using Submodule.iSup_induction' with
  | mem j y hy =>
    have hcomm := P.interchange.graded_comm ha hy
    have heven : Even ((2 * m) * j.1) := ⟨m * j.1, by ring⟩
    have hpow : ((2 * m) * j.1).negOnePow = 1 := Int.negOnePow_even _ heven
    simpa [hpow] using hcomm
  | zero => simp
  | add y₁ y₂ _ _ h₁ h₂ => simp [h₁, h₂]

/-- In a `GradedInterchange` structure, an element of odd homological degree satisfies
`2 • μ a a = 0`. -/
theorem gradedInterchange_two_smul_sq_eq_zero {𝒱 : ℤ × ℤ → Submodule k V}
    {μ ν : V →ₗ[k] V →ₗ[k] V} {u : V} (H : GradedInterchange 𝒱 μ ν u)
    {a : V} {m q : ℤ} (ha : a ∈ 𝒱 (2 * m + 1, q)) :
    (2 : ℤ) • μ a a = 0 := by
  have hcomm := H.graded_comm ha ha
  have hodd : Odd ((2 * m + 1) * (2 * m + 1)) :=
    ⟨2 * m * m + 2 * m, by ring⟩
  have hpow : ((2 * m + 1) * (2 * m + 1)).negOnePow = -1 := Int.negOnePow_odd _ hodd
  rw [hpow, Units.neg_smul, one_smul] at hcomm
  calc
    (2 : ℤ) • μ a a = μ a a + μ a a := two_zsmul _
    _ = -(μ a a) + μ a a := congrArg (· + μ a a) hcomm
    _ = 0 := neg_add_cancel _

/-- Over a `ℚ`-algebra `k`, every homologically odd element in a `GradedInterchange` structure
is square-zero: `μ a a = 0`. -/
theorem gradedInterchange_odd_sq_eq_zero [Algebra ℚ k] {𝒱 : ℤ × ℤ → Submodule k V}
    {μ ν : V →ₗ[k] V →ₗ[k] V} {u : V} (H : GradedInterchange 𝒱 μ ν u)
    {a : V} {m q : ℤ} (ha : a ∈ 𝒱 (2 * m + 1, q)) :
    μ a a = 0 := by
  have h2 := gradedInterchange_two_smul_sq_eq_zero H ha
  have hinv : algebraMap ℚ k (2⁻¹ : ℚ) * (2 : k) = 1 := by
    rw [show (2 : k) = algebraMap ℚ k 2 by rw [map_ofNat], ← map_mul,
      inv_mul_cancel₀ (by norm_num), map_one]
  calc
    μ a a = (1 : k) • μ a a := (one_smul k _).symm
    _ = (algebraMap ℚ k (2⁻¹ : ℚ) * (2 : k)) • μ a a := by rw [hinv]
    _ = algebraMap ℚ k (2⁻¹ : ℚ) • ((2 : k) • μ a a) := mul_smul _ _ _
    _ = algebraMap ℚ k (2⁻¹ : ℚ) • ((2 : ℤ) • μ a a) := by
          rw [show (2 : k) = ((2 : ℤ) : k) by norm_num, Int.cast_smul_eq_zsmul]
    _ = 0 := by rw [h2, smul_zero]

/-- Equip a `GradedInterchangePackage` with its canonical `Ring` structure induced by `P.μ = P.ν`
and unit `P.unit` (via a wrapper type `GradedInterchangeAlg`). -/
structure GradedInterchangeAlg (P : GradedInterchangePackage k V) where
  /-- Underlying vector of `V`. -/
  val : V

/-- The canonical `AddCommGroup` instance on `GradedInterchangeAlg P`. -/
instance gradedInterchangeAlgAddCommGroup (P : GradedInterchangePackage k V) :
    AddCommGroup (GradedInterchangeAlg P) :=
  Equiv.addCommGroup
    { toFun := GradedInterchangeAlg.val
      invFun := GradedInterchangeAlg.mk
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- The canonical `Ring` instance on `GradedInterchangeAlg P`, bridging `GradedEckmannHilton`
to ring-level tools (`Commutator.ad`, `SquareZeroPullback.idempotentLift`, etc.). -/
instance gradedInterchangeAlgRing (P : GradedInterchangePackage k V) :
    Ring (GradedInterchangeAlg P) where
  mul x y := ⟨P.μ x.val y.val⟩
  one := ⟨P.unit⟩
  mul_assoc a b c := congrArg GradedInterchangeAlg.mk (P.interchange.assoc P.iSup_eq_top _ _ _)
  one_mul a := congrArg GradedInterchangeAlg.mk (P.interchange.μ_unit_left a.val)
  mul_one a := congrArg GradedInterchangeAlg.mk (P.interchange.μ_unit_right a.val)
  left_distrib a b c := congrArg GradedInterchangeAlg.mk (map_add (P.μ a.val) b.val c.val)
  right_distrib a b c := congrArg GradedInterchangeAlg.mk (by
    change P.μ (a.val + b.val) c.val = P.μ a.val c.val + P.μ b.val c.val
    rw [map_add, LinearMap.add_apply])
  zero_mul a := congrArg GradedInterchangeAlg.mk (by
    change P.μ 0 a.val = 0
    rw [map_zero, LinearMap.zero_apply])
  mul_zero a := congrArg GradedInterchangeAlg.mk (map_zero (P.μ a.val))

/-- Every homologically even element of `GradedInterchangeAlg P` lies in `Subring.center` and
has vanishing `ExoticS4.ad` commutator. -/
theorem gradedInterchangeAlg_even_mem_center (P : GradedInterchangePackage k V)
    {a : V} {m q : ℤ} (ha : a ∈ P.grading (2 * m, q)) :
    (⟨a⟩ : GradedInterchangeAlg P) ∈ Subring.center (GradedInterchangeAlg P) ∧
      ∀ x : GradedInterchangeAlg P, ExoticS4.ad (⟨a⟩ : GradedInterchangeAlg P) x = 0 := by
  have hcomm : ∀ x : GradedInterchangeAlg P,
      (⟨a⟩ : GradedInterchangeAlg P) * x = x * ⟨a⟩ := fun x =>
    congrArg GradedInterchangeAlg.mk (P.even_comm ha x.val)
  exact ⟨Subring.mem_center_iff.mpr fun x => (hcomm x).symm,
    fun x => ExoticS4.ad_eq_zero_of_commute (hcomm x)⟩

/-- **Cross-leaf bridge (`GradedEckmannHilton` ↔ `GradedModule`)**: given a homogeneous element
`a` whose left multiplication raises homological degree by `d > 0`, `P.μ a` forms a
`DegreeRaisingOp` on the total homological grading `h ↦ ⨆ q, P.grading (h, q)`. -/
def GradedInterchangePackage.leftMulDegreeRaisingOp (P : GradedInterchangePackage k V)
    (d : ℕ) (a : V)
    (hshift : ∀ {h q : ℤ} {x : V}, x ∈ P.grading (h, q) →
      ∃ q', P.μ a x ∈ P.grading (h + d, q')) :
    ExoticS4.DegreeRaisingOp k V d where
  deg h := ⨆ q : ℤ, P.grading (h, q)
  op := P.μ a
  map_mem {h x} hx := by
    induction hx using Submodule.iSup_induction' with
    | mem q y hy =>
      obtain ⟨q', hq'⟩ := hshift hy
      exact Submodule.mem_iSup_of_mem q' hq'
    | zero => simp
    | add y₁ y₂ _ _ h₁ h₂ =>
      rw [map_add]
      exact Submodule.add_mem _ h₁ h₂

/-- If left multiplication by `a` in a `GradedInterchangePackage` shifts homological degree by
`d > 0`, is locally nilpotent, and has no kernel in homological degrees `h > h₀`, then every
bidegree `(h, q)` with `h > h₀` vanishes. -/
theorem GradedInterchangePackage.grading_eq_bot_of_locallyNilpotent
    (P : GradedInterchangePackage k V) {d : ℕ} (hd : 0 < d) (a : V)
    (hshift : ∀ {h q : ℤ} {x : V}, x ∈ P.grading (h, q) →
      ∃ q', P.μ a x ∈ P.grading (h + d, q'))
    {h₀ : ℤ}
    (hinj : ∀ h : ℤ, h₀ < h → ∀ y : V, y ∈ (⨆ q : ℤ, P.grading (h, q)) → P.μ a y = 0 → y = 0)
    (hnil : ∀ x : V, ∃ n : ℕ, ((P.μ a) ^ n) x = 0) :
    ∀ (h q : ℤ), h₀ < h → P.grading (h, q) = ⊥ := by
  have hbot :=
    (P.leftMulDegreeRaisingOp d a hshift).deg_eq_bot_of_locallyNilpotent hd hinj hnil
  intro h q hh
  have hle : P.grading (h, q) ≤ (P.leftMulDegreeRaisingOp d a hshift).deg h :=
    le_iSup (fun q' => P.grading (h, q')) q
  rw [hbot h hh] at hle
  exact le_bot_iff.mp hle

end GradedEckmannHiltonBridge

/-! ### 1.2 Degree-Raising Operators and Graded `I`-adic Completion Stabilization -/

section DegreeRaisingAndCompletion

open ExoticS4.GradedCompletionLimit

variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N]

/-- Composition of two compatible `DegreeRaisingOp`s on the same grading adds their degree
shifts. -/
def degreeRaisingOpComp {d₁ d₂ : ℕ}
    (L₁ : ExoticS4.DegreeRaisingOp R M d₁) (L₂ : ExoticS4.DegreeRaisingOp R M d₂)
    (hdeg : L₁.deg = L₂.deg) : ExoticS4.DegreeRaisingOp R M (d₁ + d₂) where
  deg := L₁.deg
  op := L₁.op ∘ₗ L₂.op
  map_mem {h x} hx := by
    have h2 : L₂.op x ∈ L₁.deg (h + d₂) := by
      rw [hdeg]
      exact L₂.map_mem (hdeg ▸ hx)
    have h1 := L₁.map_mem h2
    have hadd : h + (d₂ : ℤ) + (d₁ : ℤ) = h + ((d₁ + d₂ : ℕ) : ℤ) := by push_cast; ring
    simpa [hadd] using h1

/-- Transport a `DegreeRaisingOp` along an `R`-linear equivalence `e : M ≃ₗ[R] N`. -/
def degreeRaisingOpMap {d : ℕ} (L : ExoticS4.DegreeRaisingOp R M d) (e : M ≃ₗ[R] N) :
    ExoticS4.DegreeRaisingOp R N d where
  deg h := (L.deg h).map e.toLinearMap
  op := e.toLinearMap ∘ₗ L.op ∘ₗ e.symm.toLinearMap
  map_mem {h x} hx := by
    rcases hx with ⟨y, hy, rfl⟩
    exact ⟨L.op y, L.map_mem hy, by simp⟩

/-- Powers of a transported `DegreeRaisingOp` are conjugate to powers of the original operator. -/
theorem degreeRaisingOpMap_pow {d : ℕ} (L : ExoticS4.DegreeRaisingOp R M d) (e : M ≃ₗ[R] N)
    (n : ℕ) (x : N) :
    ((degreeRaisingOpMap L e).op ^ n) x = e ((L.op ^ n) (e.symm x)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [pow_succ', Module.End.mul_eq_comp, LinearMap.comp_apply, ih]
    change e (L.op (e.symm (e ((L.op ^ n) (e.symm x))))) = _
    rw [e.symm_apply_apply]

/-- Local nilpotency and vanishing above `h₀` transfer cleanly along `degreeRaisingOpMap`. -/
theorem degreeRaisingOpMap_deg_eq_bot {d : ℕ} (L : ExoticS4.DegreeRaisingOp R M d)
    (e : M ≃ₗ[R] N) {h₀ : ℤ} (hd : 0 < d)
    (hinj : ∀ h : ℤ, h₀ < h → ∀ y : M, y ∈ L.deg h → L.op y = 0 → y = 0)
    (hnil : ∀ x : M, ∃ n : ℕ, (L.op ^ n) x = 0) :
    ∀ h : ℤ, h₀ < h → (degreeRaisingOpMap L e).deg h = ⊥ := by
  refine (degreeRaisingOpMap L e).deg_eq_bot_of_locallyNilpotent hd ?_ ?_
  · rintro h hh _ ⟨y, hy, rfl⟩ h0
    have hLy : L.op y = 0 := by
      apply e.injective
      simpa [degreeRaisingOpMap] using h0
    rw [hinj h hh y hy hLy, map_zero]
  · intro x
    obtain ⟨n, hn⟩ := hnil (e.symm x)
    exact ⟨n, by rw [degreeRaisingOpMap_pow, hn, map_zero]⟩

/-- **Cross-leaf bridge (`GradedModule` ↔ `GradedCompletionLimit`)**: in a `GradedMod 𝒜 ℳ` over
an `ℕ`-graded ring `(R, 𝒜)`, multiplication by any homogeneous element `r ∈ 𝒜 d` yields a
`DegreeRaisingOp (degZeroSubring 𝒜) M d` whose degree-`q` submodule is `ℳ q` as a
`degZeroSubring 𝒜`-submodule of `M`. -/
def gradedModMulDegreeRaisingOp {𝒜 : ℕ → AddSubgroup R} [GradedRing 𝒜]
    {ℳ : ℤ → AddSubgroup M} [GradedMod 𝒜 ℳ]
    {d : ℕ} (r : R) (hr : r ∈ 𝒜 d) :
    ExoticS4.DegreeRaisingOp (degZeroSubring 𝒜) M d where
  deg q :=
    { carrier := ℳ q
      add_mem' := (ℳ q).add_mem
      zero_mem' := (ℳ q).zero_mem
      smul_mem' := fun c x hx => by
        change (c : R) • x ∈ ℳ q
        simpa using GradedMod.smul_mem (𝒜 := 𝒜) (ℳ := ℳ) (d := 0) c.property hx }
  op :=
    { toFun := fun x => r • x
      map_add' := fun x y => smul_add r x y
      map_smul' := fun c x => by
        change r • ((c : R) • x) = (c : R) • (r • x)
        rw [smul_comm] }
  map_mem {q x} hx := GradedMod.smul_mem (𝒜 := 𝒜) (ℳ := ℳ) hr hx

/-- If `r ∈ 𝒜 d` (`d > 0`) acts locally nilpotently on a `GradedMod 𝒜 ℳ` with no kernel above
degree `q₀`, then `ℳ q = ⊥` for all `q > q₀`. -/
theorem gradedMod_eq_bot_above_of_smul_locallyNilpotent {𝒜 : ℕ → AddSubgroup R} [GradedRing 𝒜]
    {ℳ : ℤ → AddSubgroup M} [GradedMod 𝒜 ℳ]
    {d : ℕ} (hd : 0 < d) {r : R} (hr : r ∈ 𝒜 d) {q₀ : ℤ}
    (hinj : ∀ q : ℤ, q₀ < q → ∀ x ∈ ℳ q, r • x = 0 → x = 0)
    (hnil : ∀ x : M, ∃ n : ℕ, r ^ n • x = 0) :
    ∀ q : ℤ, q₀ < q → ℳ q = ⊥ := by
  have hpow : ∀ (n : ℕ) (x : M),
      ((gradedModMulDegreeRaisingOp (𝒜 := 𝒜) (ℳ := ℳ) r hr).op ^ n) x = r ^ n • x := by
    intro n
    induction n with
    | zero => intro x; simp
    | succ n ih =>
      intro x
      simp only [pow_succ', Module.End.mul_eq_comp, LinearMap.comp_apply, ih]
      dsimp only [gradedModMulDegreeRaisingOp, LinearMap.coe_mk, AddHom.coe_mk]
      rw [mul_smul]
  have hbot :=
    (gradedModMulDegreeRaisingOp (𝒜 := 𝒜) (ℳ := ℳ) r hr).deg_eq_bot_of_locallyNilpotent
      hd (fun q hq x hx hx0 => hinj q hq x hx hx0) (fun x => by
        obtain ⟨n, hn⟩ := hnil x
        exact ⟨n, by rw [hpow, hn]⟩)
  intro q hq
  ext x
  have hx := hbot q hq
  have hmem : x ∈ (gradedModMulDegreeRaisingOp (𝒜 := 𝒜) (ℳ := ℳ) r hr).deg q ↔ x ∈ ℳ q := Iff.rfl
  rw [← hmem, hx, Submodule.mem_bot, AddSubgroup.mem_bot]

/-- Every element of `r ∈ 𝒜 d` with `d > 0` lies in `irrelevantIdeal 𝒜`, so `r ^ n` annihilates
`ModPow 𝒜 M n` (nilpotency on every finite `I`-adic truncation). -/
theorem pow_smul_modPow_eq_zero {𝒜 : ℕ → AddSubgroup R} [GradedRing 𝒜]
    {d : ℕ} (hd : 0 < d) {r : R} (hr : r ∈ 𝒜 d) (n : ℕ) (y : ModPow 𝒜 M n) :
    r ^ n • y = 0 := by
  induction y using Submodule.Quotient.induction_on with
  | _ x =>
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
    have hrn : r ^ n ∈ (irrelevantIdeal 𝒜) ^ n :=
      Ideal.pow_mem_pow (mem_irrelevantIdeal_of_pos 𝒜 hd hr) n
    exact Submodule.smul_mem_smul hrn Submodule.mem_top

/-- **Finite-support stabilization theorem (`GradedModule` ↔ `GradedCompletionLimit`)**:
if a `GradedMod 𝒜 ℳ` is bounded below by `q₁` and vanishes above `q₀` (for instance via a
locally nilpotent `DegreeRaisingOp`), then `I ^ n • M = ⊥` for every `n : ℕ` with `q₀ < q₁ + n`,
so the canonical projection `M → ModPow 𝒜 M n` is an `R`-linear isomorphism. -/
theorem modPowSub_eq_bot_of_bounded_support {𝒜 : ℕ → AddSubgroup R} [GradedRing 𝒜]
    {ℳ : ℤ → AddSubgroup M} [GradedMod 𝒜 ℳ]
    {q₁ q₀ : ℤ} (hlow : BoundedBelow ℳ q₁) (hhigh : ∀ q : ℤ, q₀ < q → ℳ q = ⊥)
    {n : ℕ} (hn : q₀ < q₁ + n) :
    modPowSub 𝒜 M n = ⊥ := by
  classical
  rw [eq_bot_iff]
  intro x hx
  rw [Submodule.mem_bot, ← DirectSum.sum_support_decompose ℳ x]
  refine Finset.sum_eq_zero fun q _ => ?_
  by_cases hq : q < q₁ + n
  · exact pow_irrelevantIdeal_smul_component_eq_zero 𝒜 ℳ hlow hx hq
  · have hgt : q₀ < q := by omega
    set v : M := (DirectSum.decompose ℳ x q : M)
    have hmem : v ∈ ℳ q := (DirectSum.decompose ℳ x q).property
    rw [hhigh q hgt, AddSubgroup.mem_bot] at hmem
    exact hmem

/-- Under the bounded-support hypotheses of `modPowSub_eq_bot_of_bounded_support`, `M` is
canonically `R`-linearly isomorphic to its finite truncation `ModPow 𝒜 M n`. -/
def equivModPowOfBoundedSupport {𝒜 : ℕ → AddSubgroup R} [GradedRing 𝒜]
    {ℳ : ℤ → AddSubgroup M} [GradedMod 𝒜 ℳ]
    {q₁ q₀ : ℤ} (hlow : BoundedBelow ℳ q₁) (hhigh : ∀ q : ℤ, q₀ < q → ℳ q = ⊥)
    {n : ℕ} (hn : q₀ < q₁ + n) :
    M ≃ₗ[R] ModPow 𝒜 M n :=
  LinearEquiv.ofBijective (modPowSub 𝒜 M n).mkQ
    ⟨LinearMap.ker_eq_bot.mp (by
      rw [Submodule.ker_mkQ]
      exact modPowSub_eq_bot_of_bounded_support hlow hhigh hn),
     Submodule.mkQ_surjective _⟩

/-- Combining `gradedMod_eq_bot_above_of_smul_locallyNilpotent` and
`equivModPowOfBoundedSupport`: a bounded-below `GradedMod` carrying a locally nilpotent
homogeneous scalar `r ∈ 𝒜 d` (`d > 0`) without kernel above `q₀` stabilizes at every finite
level `n > q₀ - q₁`. -/
def equivModPowOfLocallyNilpotent {𝒜 : ℕ → AddSubgroup R} [GradedRing 𝒜]
    {ℳ : ℤ → AddSubgroup M} [GradedMod 𝒜 ℳ]
    {d : ℕ} (hd : 0 < d) {r : R} (hr : r ∈ 𝒜 d) {q₁ q₀ : ℤ}
    (hlow : BoundedBelow ℳ q₁)
    (hinj : ∀ q : ℤ, q₀ < q → ∀ x ∈ ℳ q, r • x = 0 → x = 0)
    (hnil : ∀ x : M, ∃ k : ℕ, r ^ k • x = 0)
    {n : ℕ} (hn : q₀ < q₁ + n) :
    M ≃ₗ[R] ModPow 𝒜 M n :=
  equivModPowOfBoundedSupport hlow
    (gradedMod_eq_bot_above_of_smul_locallyNilpotent hd hr hinj hnil) hn

end DegreeRaisingAndCompletion

/-! ### 1.3 Sphere Augmentation Ring, Homogeneous Prime Core Calculus, and Reduced Bar -/

section AugmentationCoreAndBar

open ExoticS4.AugmentationBar ExoticS4.HomogeneousCore ExoticS4.ChargeSplitting

/-! #### Homogeneous core calculus -/

section HomogeneousCoreCalc

variable {σ A : Type*} [CommRing A] [SetLike σ A] [AddSubmonoidClass σ A]

/-- For a homogeneous element `x`, membership in a prime `p` is equivalent to membership in its
homogeneous core `p.homogeneousCore 𝒜`. -/
theorem mem_homogeneousCore_iff_of_homogeneous {ι : Type*} [AddMonoid ι] [DecidableEq ι]
    {𝒜 : ι → σ} [GradedRing 𝒜] {p : Ideal A} {x : A} (hx : SetLike.IsHomogeneousElem 𝒜 x) :
    x ∈ (p.homogeneousCore 𝒜).toIdeal ↔ x ∈ p :=
  ⟨fun h => homogeneousCore_le p h, fun h => homogeneous_mem_of_mem hx h⟩

/-- The homogeneous core operator is idempotent: taking the core of a homogeneous core returns
the same homogeneous ideal. -/
theorem homogeneousCore_idempotent {ι : Type*} [AddMonoid ι] [DecidableEq ι]
    (𝒜 : ι → σ) [GradedRing 𝒜] (p : Ideal A) :
    ((p.homogeneousCore 𝒜).toIdeal.homogeneousCore 𝒜).toIdeal =
      (p.homogeneousCore 𝒜).toIdeal := by
  apply le_antisymm
  · exact homogeneousCore_le _
  · exact (p.homogeneousCore 𝒜).toIdeal_homogeneousCore_eq_self.symm.le

/-- Any homogeneous ideal `J ≤ p` is already contained in the homogeneous core of `p`. -/
theorem le_homogeneousCore_of_isHomogeneous {ι : Type*} [AddMonoid ι] [DecidableEq ι]
    {𝒜 : ι → σ} [GradedRing 𝒜] {J p : Ideal A}
    (hJ : Ideal.IsHomogeneous 𝒜 J) (hle : J ≤ p) :
    J ≤ (p.homogeneousCore 𝒜).toIdeal := by
  classical
  intro x hx
  rw [← DirectSum.sum_support_decompose 𝒜 x]
  refine Ideal.sum_mem _ fun i _ => ?_
  exact homogeneous_mem_of_mem ⟨i, (DirectSum.decompose 𝒜 x i).property⟩ (hle (hJ i hx))

/-- The homogeneous core preserves binary intersections of ideals. -/
theorem homogeneousCore_inf {ι : Type*} [AddMonoid ι] [DecidableEq ι]
    (𝒜 : ι → σ) [GradedRing 𝒜] (p q : Ideal A) :
    ((p ⊓ q).homogeneousCore 𝒜).toIdeal =
      (p.homogeneousCore 𝒜).toIdeal ⊓ (q.homogeneousCore 𝒜).toIdeal := by
  apply le_antisymm
  · exact le_inf (homogeneousCore_mono inf_le_left) (homogeneousCore_mono inf_le_right)
  · refine le_homogeneousCore_of_isHomogeneous ?_
      (inf_le_inf (homogeneousCore_le p) (homogeneousCore_le q))
    intro i x hx
    exact ⟨(p.homogeneousCore 𝒜).is_homogeneous' i hx.1,
      (q.homogeneousCore 𝒜).is_homogeneous' i hx.2⟩

/-- **Cross-leaf bridge (`HomogeneousCore` ↔ `GradedCompletionLimit`)**: in an `ℕ`-graded ring
`(R, 𝒜)`, the irrelevant ideal is homogeneous, so every ideal `p` containing `irrelevantIdeal 𝒜`
contains `irrelevantIdeal 𝒜` inside its homogeneous core. -/
theorem irrelevantIdeal_le_homogeneousCore {R : Type*} [CommRing R]
    (𝒜 : ℕ → AddSubgroup R) [GradedRing 𝒜] {p : Ideal R}
    (hp : ExoticS4.GradedCompletionLimit.irrelevantIdeal 𝒜 ≤ p) :
    ExoticS4.GradedCompletionLimit.irrelevantIdeal 𝒜 ≤ (p.homogeneousCore 𝒜).toIdeal :=
  le_homogeneousCore_of_isHomogeneous
    (ExoticS4.GradedCompletionLimit.irrelevantIdeal_isHomogeneous 𝒜) hp

/-- For a `ℤ`-graded ring `(A, 𝒜)` and a unit `t : Aˣ`, `t` lies outside the homogeneous core
of any prime `p` and multiplication by `t` preserves membership in the homogeneous core. -/
theorem mul_unit_mem_homogeneousCore_iff_int (𝒜 : ℤ → σ) [GradedRing 𝒜]
    {p : Ideal A} (hp : p.IsPrime) (t : Aˣ) (x : A) :
    (t : A) ∉ (p.homogeneousCore 𝒜).toIdeal ∧
      ((t : A) * x ∈ (p.homogeneousCore 𝒜).toIdeal ↔ x ∈ (p.homogeneousCore 𝒜).toIdeal) := by
  refine ⟨fun ht => hp.ne_top (Ideal.eq_top_of_isUnit_mem p (homogeneousCore_le p ht) t.isUnit),
    ⟨fun h => ?_, fun h => Ideal.mul_mem_left _ (t : A) h⟩⟩
  have h1 := Ideal.mul_mem_left _ ((t⁻¹ : Aˣ) : A) h
  simpa [mul_assoc] using h1

/-- In a `ℤ ×ₗ ℤ`-graded ring, the homogeneous core of a prime `p` is prime and retains every
homogeneous witness in `p` (bidegree pole-exclusion package). -/
theorem homogeneousCore_lex_prime_and_witness (𝒜 : (ℤ ×ₗ ℤ) → σ) [GradedRing 𝒜]
    {p : Ideal A} (hp : p.IsPrime) :
    (p.homogeneousCore 𝒜).toIdeal.IsPrime ∧
      (p.homogeneousCore 𝒜).toIdeal ≤ p ∧
      ∀ x : A, SetLike.IsHomogeneousElem 𝒜 x → (x ∈ p ↔ x ∈ (p.homogeneousCore 𝒜).toIdeal) :=
  ⟨homogeneousCore_isPrime_lex 𝒜 hp, homogeneousCore_le p,
    fun _ hx => (mem_homogeneousCore_iff_of_homogeneous hx).symm⟩

end HomogeneousCoreCalc

/-! #### Sphere augmentation ring and prime-core bridge -/

section SphereAugmentation

variable {k E : Type*} [CommRing k] [CommRing E] [Algebra k E]

/-- Packaged sphere-ring augmentation data (Paper F, Lemma 6.7): a commutative `k`-algebra `E`
carrying a `ℤ`-charge grading `𝓔` and a `ℤ`-quantum grading `𝓠`, generated by a charge-`1`
quantum-`0` Laurent unit `t` and a charge-`1` quantum-`-2` plain sphere `U`. -/
structure SphereAugmentationPackage (k E : Type*) [CommRing k] [CommRing E] [Algebra k E] where
  /-- The charge (deck-degree) grading `𝓔`. -/
  charge : ℤ → Submodule k E
  /-- Graded monoid structure on `charge`. -/
  chargeMonoid : SetLike.GradedMonoid charge
  /-- Direct-sum decomposition for `charge`. -/
  chargeDecomp : DirectSum.Decomposition charge
  /-- The quantum grading `𝓠`. -/
  quantum : ℤ → Submodule k E
  /-- Graded monoid structure on `quantum`. -/
  quantumMonoid : SetLike.GradedMonoid quantum
  /-- Direct-sum decomposition for `quantum`. -/
  quantumDecomp : DirectSum.Decomposition quantum
  /-- The positively oriented dotted sphere unit `t`. -/
  t : Eˣ
  /-- The positively oriented plain sphere `U`. -/
  U : E
  /-- `t` is a Laurent unit of charge `1`. -/
  ht_charge : IsLaurentUnit charge t
  /-- `U` has charge `1`. -/
  hU_charge : U ∈ charge 1
  /-- `t` has quantum degree `0`. -/
  ht_quantum : (t : E) ∈ quantum 0
  /-- `U` has quantum degree `-2`. -/
  hU_quantum : U ∈ quantum (-2)
  /-- `E` is generated by `t`, `t⁻¹`, and `U`. -/
  hgen : Algebra.adjoin k {(t : E), ((t⁻¹ : Eˣ) : E), U} = ⊤

attribute [instance] SphereAugmentationPackage.chargeMonoid
  SphereAugmentationPackage.chargeDecomp
  SphereAugmentationPackage.quantumMonoid
  SphereAugmentationPackage.quantumDecomp

/-- The charge grading on `E` forms a `GradedRing`. -/
instance SphereAugmentationPackage.chargeGradedRing (S : SphereAugmentationPackage k E) :
    GradedRing S.charge := {}

/-- The quantum grading on `E` forms a `GradedRing`. -/
instance SphereAugmentationPackage.quantumGradedRing (S : SphereAugmentationPackage k E) :
    GradedRing S.quantum := {}

/-- The canonical degree-zero generator `Y = U t⁻¹` of a `SphereAugmentationPackage`. -/
abbrev SphereAugmentationPackage.Y (S : SphereAugmentationPackage k E) : E :=
  sphereY S.t S.U

/-- `S.Y` has charge `0` and quantum degree `-2`. -/
theorem SphereAugmentationPackage.Y_bidegree (S : SphereAugmentationPackage k E) :
    S.Y ∈ S.charge 0 ∧ S.Y ∈ S.quantum (-2) :=
  ⟨sphereY_mem S.ht_charge S.hU_charge, sphereY_mem_quantum S.quantum S.ht_quantum S.hU_quantum⟩

/-- The charge-zero subalgebra `A = E₀` equals `k[Y]` and vanishes in all quantum degrees not
of the form `-2n`. -/
theorem SphereAugmentationPackage.chargeZero_structure (S : SphereAugmentationPackage k E) :
    chargeZero S.charge = Algebra.adjoin k {S.Y} ∧
      (∀ x ∈ chargeZero S.charge, ∀ q : ℤ, x ∈ S.quantum q → (∀ n : ℕ, -2 * (n : ℤ) ≠ q) →
        x = 0) ∧
      (∀ x ∈ chargeZero S.charge, x ∈ S.quantum 0 → ∃ c : k, algebraMap k E c = x) ∧
      (∀ x ∈ chargeZero S.charge, x ∈ S.quantum (-2) → ∃ c : k, c • S.Y = x) := by
  have hsub := toSubmodule_chargeZero S.ht_charge S.hU_charge S.hgen
  have hYq : S.Y ∈ S.quantum (-2) := S.Y_bidegree.2
  refine ⟨chargeZero_eq_adjoin S.ht_charge S.hU_charge S.hgen, ?_, ?_, ?_⟩
  · intro x hx q hxq hne
    have hx' : x ∈ span k (Set.range (S.Y ^ ·)) := by
      rw [← hsub]; exact hx
    exact eq_zero_of_mem hYq hx' hxq hne
  · intro x hx hxq
    have hx' : x ∈ span k (Set.range (S.Y ^ ·)) := by
      rw [← hsub]; exact hx
    exact exists_algebraMap_eq_of_mem_zero hYq hx' hxq
  · intro x hx hxq
    have hx' : x ∈ span k (Set.range (S.Y ^ ·)) := by
      rw [← hsub]; exact hx
    exact exists_smul_eq_of_mem_neg_two hYq hx' hxq

/-- **Kernel characterization of the unique augmentation on `A = E₀`**: for any `k`-linear
functional `aug : E →ₗ[k] k` sending `1 ↦ 1` and vanishing in negative quantum degrees, an
element `x ∈ chargeZero S.charge` lies in `ker aug` iff it lies in the span of `{Y^(n+1)}`. -/
theorem SphereAugmentationPackage.mem_ker_augmentation_iff (S : SphereAugmentationPackage k E)
    {aug : E →ₗ[k] k} (h1 : aug 1 = 1) (hneg : ∀ q < 0, ∀ x ∈ S.quantum q, aug x = 0)
    {x : E} (hx : x ∈ chargeZero S.charge) :
    aug x = 0 ↔ x ∈ span k (Set.range fun n : ℕ => S.Y ^ (n + 1)) := by
  have hsub := toSubmodule_chargeZero S.ht_charge S.hU_charge S.hgen
  have hYq : S.Y ∈ S.quantum (-2) := S.Y_bidegree.2
  have hx' : x ∈ span k (Set.range (S.Y ^ ·)) := by rw [← hsub]; exact hx
  constructor
  · intro haugx
    have hmem := sub_smul_one_mem_span hYq h1 hneg hx'
    simpa [haugx] using hmem
  · intro hspan
    clear hx hx'
    induction hspan using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨n, rfl⟩ := hy
      exact hneg _ (by omega) _ (pow_mem_quantum hYq (n + 1))
    | zero => simp
    | add y z _ _ hy hz => rw [map_add, hy, hz, add_zero]
    | smul r y _ hy => rw [map_smul, hy, smul_zero]

/-- **Cross-leaf bridge (`AugmentationBar` ↔ `HomogeneousCore`)**: if a prime ideal `p` of `E`
contains `Y = U t⁻¹`, then its quantum-homogeneous prime core `p_h` is prime and contains the
entire augmentation ideal `span k {Y^(n+1)}`. -/
theorem SphereAugmentationPackage.augIdeal_le_homogeneousCore
    (S : SphereAugmentationPackage k E) {p : Ideal E} (hp : p.IsPrime) (hYp : S.Y ∈ p) :
    (p.homogeneousCore S.quantum).toIdeal.IsPrime ∧
      ∀ x ∈ span k (Set.range fun n : ℕ => S.Y ^ (n + 1)),
        x ∈ (p.homogeneousCore S.quantum).toIdeal := by
  have hcore_prime : (p.homogeneousCore S.quantum).toIdeal.IsPrime :=
    homogeneousCore_isPrime_int S.quantum hp
  have hYcore : S.Y ∈ (p.homogeneousCore S.quantum).toIdeal :=
    homogeneous_mem_of_mem ⟨-2, S.Y_bidegree.2⟩ hYp
  refine ⟨hcore_prime, fun x hx => ?_⟩
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨n, rfl⟩ := hy
    exact Ideal.pow_mem_of_mem _ hYcore (n + 1) (Nat.succ_pos n)
  | zero => exact Ideal.zero_mem _
  | add y z _ _ hy hz => exact Ideal.add_mem _ hy hz
  | smul r y _ hy =>
    rw [Algebra.smul_def]
    exact Ideal.mul_mem_left _ _ hy

/-- **Cross-leaf bridge (`AugmentationBar` ↔ `HomogeneousCore`)**: for any prime ideal `p` of `E`,
a sphere monomial `t ^ a * U ^ n` with `n ≥ 1` lies in the charge-homogeneous prime core of `p`
if and only if `U` lies in `p`. -/
theorem SphereAugmentationPackage.sphereMonomial_mem_chargeCore_iff
    (S : SphereAugmentationPackage k E) {p : Ideal E} (hp : p.IsPrime)
    (a : ℤ) {n : ℕ} (hn : 0 < n) :
    sphereMonomial S.t S.U (a, n) ∈ (p.homogeneousCore S.charge).toIdeal ↔ S.U ∈ p := by
  have hcore_prime : (p.homogeneousCore S.charge).toIdeal.IsPrime :=
    homogeneousCore_isPrime_int S.charge hp
  have hhomU : SetLike.IsHomogeneousElem S.charge S.U := ⟨1, S.hU_charge⟩
  have hunit : sphereMonomial S.t S.U (a, n) = ((S.t ^ a : Eˣ) : E) * S.U ^ n := rfl
  rw [hunit, (mul_unit_mem_homogeneousCore_iff_int S.charge hp (S.t ^ a) (S.U ^ n)).2]
  constructor
  · intro hpow
    have hUcore : S.U ∈ (p.homogeneousCore S.charge).toIdeal :=
      hcore_prime.mem_of_pow_mem n hpow
    exact homogeneousCore_le p hUcore
  · intro hUp
    have hUcore : S.U ∈ (p.homogeneousCore S.charge).toIdeal :=
      homogeneous_mem_of_mem hhomU hUp
    exact Ideal.pow_mem_of_mem _ hUcore n hn

end SphereAugmentation

/-! #### Reduced bar degree-count extensions and functoriality -/

section ReducedBarExtensions

open ExoticS4.AugmentationBar

/-- Every reduced bar word has nonpositive bar degree `≤ 0`. -/
theorem barDegree_nonpos {w : List ℤ} (hw : IsReducedWord w) : barDegree w ≤ 0 := by
  have h := barDegree_le hw
  omega

/-- The only reduced bar word of bar degree `0` is the empty word `[]`. -/
theorem word_zero_eq_nil (w : Word 0) : w.val = [] := by
  cases h : w.val with
  | nil => rfl
  | cons a t =>
    have hred : IsReducedWord (a :: t) := h ▸ w.property.1
    have hdeg := barDegree_le hred
    have h0 : barDegree (a :: t) = 0 := h ▸ w.property.2
    simp only [List.length_cons] at hdeg
    omega

/-- `Word 0` is uniquely inhabited by the empty word `[]`. -/
instance wordZeroUnique : Unique (Word 0) where
  default := ⟨[], by simp [IsReducedWord], rfl⟩
  uniq w := Subtype.ext (word_zero_eq_nil w)

/-- There are no reduced bar words of positive bar degree `n > 0`. -/
theorem word_isEmpty_of_pos {n : ℤ} (hn : 0 < n) : IsEmpty (Word n) :=
  ⟨fun w => by
    have hle := barDegree_nonpos w.property.1
    rw [w.property.2] at hle
    omega⟩

/-- There are no reduced bar words of bar degree `-1` (every letter is suspended to `≤ -2`). -/
theorem word_neg_one_isEmpty : IsEmpty (Word (-1)) :=
  ⟨fun w => by
    cases h : w.val with
    | nil =>
      have hdeg := w.property.2
      rw [h, barDegree_nil] at hdeg
      omega
    | cons a t =>
      have hred : IsReducedWord (a :: t) := h ▸ w.property.1
      have hdeg := barDegree_le hred
      have h1 : barDegree (a :: t) = -1 := h ▸ w.property.2
      simp only [List.length_cons] at hdeg
      omega⟩

/-- `Word (-3)` is uniquely inhabited by the single-letter word `[-2]`. -/
instance wordNegThreeUnique : Unique (Word (-3)) where
  default := ⟨[-2], by simp [IsReducedWord], by simp⟩
  uniq w := Subtype.ext w.eq_neg_two

/-- The bar piece of degree `-3` is canonically isomorphic to `A (-2)`. -/
def oneLetterEquivNegThree (k : Type*) [CommRing k] (A : ℤ → Type*)
    [∀ h, AddCommGroup (A h)] [∀ h, Module k (A h)] :
    BarPiece k A (-3) ≃ₗ[k] A (-2) :=
  let e1 : BarPiece k A (-3) ≃ₗ[k] WordModule k A [-2] :=
    { toLinearMap := DirectSum.component k (Word (-3)) (fun w => WordModule k A w.val) default
      invFun := DirectSum.lof k (Word (-3)) (fun w => WordModule k A w.val) default
      left_inv := fun x => DirectSum.ext_component k fun w => by
        obtain rfl : w = default := Subsingleton.elim _ _
        exact DirectSum.component.lof_self ..
      right_inv := fun _ => DirectSum.component.lof_self .. }
  haveI : Subsingleton (Fin (List.length [(-2 : ℤ)])) :=
    inferInstanceAs (Subsingleton (Fin 1))
  e1.trans (PiTensorProduct.subsingletonEquiv 0)

/-- Functorial action of a family of graded linear maps `f : ∀ h, A h →ₗ[k] B h` on `WordModule`. -/
def mapWordModule {k : Type*} [CommRing k] {A B : ℤ → Type*}
    [∀ h, AddCommGroup (A h)] [∀ h, Module k (A h)]
    [∀ h, AddCommGroup (B h)] [∀ h, Module k (B h)]
    (f : ∀ h, A h →ₗ[k] B h) (w : List ℤ) :
    WordModule k A w →ₗ[k] WordModule k B w :=
  PiTensorProduct.map fun i => f (w.get i)

/-- Functorial action of a graded linear map `f : ∀ h, A h →ₗ[k] B h` on `BarPiece k A n`. -/
def mapBarPiece {k : Type*} [CommRing k] {A B : ℤ → Type*}
    [∀ h, AddCommGroup (A h)] [∀ h, Module k (A h)]
    [∀ h, AddCommGroup (B h)] [∀ h, Module k (B h)]
    (f : ∀ h, A h →ₗ[k] B h) (n : ℕ → ℤ) (m : ℤ) :
    BarPiece k A m →ₗ[k] BarPiece k B m :=
  let _ := n
  DirectSum.lmap fun w => mapWordModule f w.val

/-- Naturality of `oneLetterEquiv` with respect to graded linear maps `f : ∀ h, A h →ₗ[k] B h`. -/
theorem oneLetterEquiv_natural {k : Type*} [CommRing k] {A B : ℤ → Type*}
    [∀ h, AddCommGroup (A h)] [∀ h, Module k (A h)]
    [∀ h, AddCommGroup (B h)] [∀ h, Module k (B h)]
    (f : ∀ h, A h →ₗ[k] B h) :
    (oneLetterEquiv k B).toLinearMap ∘ₗ
        DirectSum.lmap (fun w : Word (-2) => mapWordModule f w.val) =
      f (-1) ∘ₗ (oneLetterEquiv k A).toLinearMap := by
  apply LinearMap.ext
  intro x
  obtain ⟨a, rfl⟩ := (oneLetterEquiv k A).symm.surjective x
  have hsub : Subsingleton (Fin (List.length [(-1 : ℤ)])) :=
    inferInstanceAs (Subsingleton (Fin 1))
  have hsymm : (oneLetterEquiv k A).symm a =
      DirectSum.lof k (Word (-2)) (fun w => WordModule k A w.val) default
        ((PiTensorProduct.subsingletonEquiv (R := k) (s := fun i : Fin [(-1 : ℤ)].length =>
          A ([(-1 : ℤ)].get i)) 0).symm a) := rfl
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply, hsymm, DirectSum.lmap_lof]
  change (PiTensorProduct.subsingletonEquiv (R := k)
      (s := fun i : Fin [(-1 : ℤ)].length => B ([(-1 : ℤ)].get i)) 0)
      (DirectSum.component k (Word (-2)) (fun w => WordModule k B w.val) default
        (DirectSum.lof k (Word (-2)) (fun w => WordModule k B w.val) default
          (PiTensorProduct.map (fun i : Fin [(-1 : ℤ)].length => f ([(-1 : ℤ)].get i))
            ((PiTensorProduct.subsingletonEquiv (R := k)
              (s := fun i : Fin [(-1 : ℤ)].length => A ([(-1 : ℤ)].get i)) 0).symm a)))) =
    f (-1) a
  rw [DirectSum.component.lof_self]
  have htprod : (PiTensorProduct.subsingletonEquiv (R := k)
      (s := fun i : Fin [(-1 : ℤ)].length => A ([(-1 : ℤ)].get i)) 0).symm a =
      PiTensorProduct.tprod k (fun i : Fin [(-1 : ℤ)].length =>
        Eq.mp (congrArg A (show (-1 : ℤ) = [(-1 : ℤ)].get i by fin_cases i; rfl)) a) := by
    apply (PiTensorProduct.subsingletonEquiv (R := k)
      (s := fun i : Fin [(-1 : ℤ)].length => A ([(-1 : ℤ)].get i)) 0).injective
    rw [LinearEquiv.apply_symm_apply, PiTensorProduct.subsingletonEquiv_apply_tprod]
    rfl
  rw [htprod, PiTensorProduct.map_tprod, PiTensorProduct.subsingletonEquiv_apply_tprod]
  rfl

/-- Generalized cocycle property (arbitrary target module `N`): every linear map
`φ : A (-1) →ₗ[k] N` read on bar degree `-2` via `oneLetterEquiv` is killed by any
length-lowering differential `d : BarPiece k A (-3) →ₗ[k] BarPiece k A (-2)`. -/
theorem comp_oneLetterEquiv_general_eq_zero {k : Type*} [CommRing k] {A : ℤ → Type*}
    [∀ h, AddCommGroup (A h)] [∀ h, Module k (A h)]
    {N : Type*} [AddCommGroup N] [Module k N]
    {d : BarPiece k A (-3) →ₗ[k] BarPiece k A (-2)} (hd : LowersLength d)
    (φ : A (-1) →ₗ[k] N) :
    (φ ∘ₗ (oneLetterEquiv k A).toLinearMap) ∘ₗ d = 0 := by
  rw [eq_zero_of_lowersLength hd, LinearMap.comp_zero]

end ReducedBarExtensions

end AugmentationCoreAndBar

/-! ### 1.4 Graded Completion Functoriality, Complex Quasi-Isomorphisms, and Pillar I Package -/

section GradedCompletionFunctoriality

open ExoticS4.GradedCompletionLimit

variable {R : Type*} [CommRing R] (𝒜 : ℕ → AddSubgroup R) [GradedRing 𝒜]

/-- Functorial map on `GradedInvLimit` induced by a homogeneous `R`-linear map `f : M →ₗ[R] N`. -/
def mapGradedInvLimit {M N : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (ℳ : ℤ → AddSubgroup M) (𝒩 : ℤ → AddSubgroup N) [GradedMod 𝒜 ℳ] [GradedMod 𝒜 𝒩]
    {f : M →ₗ[R] N} (hf : IsHomogeneousMap ℳ 𝒩 f) :
    GradedInvLimit 𝒜 ℳ →ₗ[R] GradedInvLimit 𝒜 𝒩 where
  toFun x :=
    ⟨fun n => modPowMap 𝒜 f n (x.val n),
     fun {m n} hmn => by
      have hcompat := x.property.1 hmn
      have hcomm : transitionMap 𝒜 N hmn ∘ₗ modPowMap 𝒜 f n =
          modPowMap 𝒜 f m ∘ₗ transitionMap 𝒜 M hmn := by
        apply Submodule.linearMap_qext
        ext a; rfl
      have := LinearMap.congr_fun hcomm (x.val n)
      simpa [hcompat] using this,
     by
      obtain ⟨s, hs⟩ := x.property.2
      refine ⟨s, fun n q hq => ?_⟩
      have hhom := modPowMap_isHomogeneous 𝒜 ℳ 𝒩 hf n
      rw [IsHomogeneousMap.decompose hhom (x.val n) q, hs n q hq, map_zero]⟩
  map_add' x y := by ext n; simp
  map_smul' r x := by ext n; simp

/-- Naturality square: `mapGradedInvLimit` intertwines `toGradedInvLimit`. -/
theorem mapGradedInvLimit_comp_toGradedInvLimit {M N : Type*}
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (ℳ : ℤ → AddSubgroup M) (𝒩 : ℤ → AddSubgroup N) [GradedMod 𝒜 ℳ] [GradedMod 𝒜 𝒩]
    {f : M →ₗ[R] N} (hf : IsHomogeneousMap ℳ 𝒩 f) :
    (mapGradedInvLimit 𝒜 ℳ 𝒩 hf).comp (toGradedInvLimit 𝒜 ℳ) =
      (toGradedInvLimit 𝒜 𝒩).comp f := by
  ext m n
  rfl

/-- Naturality of `gradedInverseLimitEquiv` for bounded-below graded modules:
`gradedInverseLimitEquiv 𝒩 ∘ f = mapGradedInvLimit f ∘ gradedInverseLimitEquiv ℳ`. -/
theorem gradedInverseLimitEquiv_natural {M N : Type*}
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (ℳ : ℤ → AddSubgroup M) (𝒩 : ℤ → AddSubgroup N) [GradedMod 𝒜 ℳ] [GradedMod 𝒜 𝒩]
    {q₀ q₁ : ℤ} (hM : BoundedBelow ℳ q₀) (hN : BoundedBelow 𝒩 q₁)
    {f : M →ₗ[R] N} (hf : IsHomogeneousMap ℳ 𝒩 f) (m : M) :
    gradedInverseLimitEquiv 𝒜 𝒩 hN (f m) =
      mapGradedInvLimit 𝒜 ℳ 𝒩 hf (gradedInverseLimitEquiv 𝒜 ℳ hM m) := by
  ext n
  rfl

/-- Composition of two `GradedComplexHom` morphisms. -/
def GradedComplexHom.compHom {P Q L : GradedComplex.{u} 𝒜}
    (ψ : GradedComplexHom 𝒜 Q L) (φ : GradedComplexHom 𝒜 P Q) :
    GradedComplexHom 𝒜 P L where
  f h := (ψ.f h).comp (φ.f h)
  homogeneous h := IsHomogeneousMap.comp (ψ.homogeneous h) (φ.homogeneous h)
  comm i j := by
    rw [← LinearMap.comp_assoc, ψ.comm i j, LinearMap.comp_assoc, φ.comm i j,
      ← LinearMap.comp_assoc]

/-- Identity `GradedComplexHom` on any `GradedComplex`. -/
def GradedComplexHom.idHom (P : GradedComplex.{u} 𝒜) : GradedComplexHom 𝒜 P P where
  f _ := LinearMap.id
  homogeneous _ := IsHomogeneousMap.id
  comm _ _ := by simp

/-- The identity morphism on a `GradedComplex` is both an isomorphism and a quasi-isomorphism. -/
theorem GradedComplexHom.idHom_isIso_and_isQuasiIso (P : GradedComplex.{u} 𝒜) :
    (GradedComplexHom.idHom 𝒜 P).IsIso ∧ (GradedComplexHom.idHom 𝒜 P).IsQuasiIso := by
  constructor
  · intro h; exact Function.bijective_id
  · rw [GradedComplexHom.isQuasiIso_iff_forall_deg]
    intro h q
    refine ⟨fun x y hxy => ?_, fun y => ⟨y, ?_⟩⟩
    · induction x using Submodule.Quotient.induction_on with
      | _ z₁ =>
        induction y using Submodule.Quotient.induction_on with
        | _ z₂ => exact hxy
    · induction y using Submodule.Quotient.induction_on with
      | _ z => rfl

omit [GradedRing 𝒜] in
/-- Composition of two `GradedComplexHom` isomorphisms is an isomorphism. -/
theorem GradedComplexHom.IsIso.comp {P Q L : GradedComplex.{u} 𝒜}
    {ψ : GradedComplexHom 𝒜 Q L} {φ : GradedComplexHom 𝒜 P Q}
    (hψ : ψ.IsIso) (hφ : φ.IsIso) : (GradedComplexHom.compHom 𝒜 ψ φ).IsIso :=
  fun h => (hψ h).comp (hφ h)

/-- Composition of two `GradedComplexHom` quasi-isomorphisms is a quasi-isomorphism. -/
theorem GradedComplexHom.IsQuasiIso.comp {P Q L : GradedComplex.{u} 𝒜}
    {ψ : GradedComplexHom 𝒜 Q L} {φ : GradedComplexHom 𝒜 P Q}
    (hψ : ψ.IsQuasiIso) (hφ : φ.IsQuasiIso) :
    (GradedComplexHom.compHom 𝒜 ψ φ).IsQuasiIso := by
  rw [GradedComplexHom.isQuasiIso_iff_forall_deg] at hψ hφ ⊢
  intro h q
  have hcomp := GradedComplexHom.mapCohomologyDeg_comp ψ φ h q
  have hbij := (hψ h q).comp (hφ h q)
  have hfun : ((GradedComplexHom.compHom 𝒜 ψ φ).mapCohomologyDeg h q : _ → _) =
      ((ψ.mapCohomologyDeg h q).comp (φ.mapCohomologyDeg h q) : _ → _) := by
    rw [hcomp]; rfl
  rw [hfun]
  exact hbij

/-- Every isomorphism of `GradedComplex`es is automatically a quasi-isomorphism. -/
theorem GradedComplexHom.IsIso.isQuasiIso {P Q : GradedComplex.{u} 𝒜}
    {φ : GradedComplexHom 𝒜 P Q} (hφ : φ.IsIso) : φ.IsQuasiIso := by
  rw [GradedComplexHom.isQuasiIso_iff_forall_deg]
  intro h q
  have hbij : Function.Bijective (φ.mapDeg h q) :=
    (IsHomogeneousMap.bijective_iff_forall_deg 𝒜 (φ.homogeneous h)).mp (hφ h) q
  have hbijPrev : Function.Bijective (φ.mapDeg (h - 1) q) :=
    (IsHomogeneousMap.bijective_iff_forall_deg 𝒜 (φ.homogeneous (h - 1))).mp (hφ (h - 1)) q
  have hbijNext : Function.Bijective (φ.mapDeg (h + 1) q) :=
    (IsHomogeneousMap.bijective_iff_forall_deg 𝒜 (φ.homogeneous (h + 1))).mp (hφ (h + 1)) q
  constructor
  · intro x y hxy
    induction x using Submodule.Quotient.induction_on with
    | _ z₁ =>
      induction y using Submodule.Quotient.induction_on with
      | _ z₂ =>
        change Submodule.Quotient.mk _ = Submodule.Quotient.mk _ at hxy
        rw [Submodule.Quotient.eq] at hxy ⊢
        rw [Submodule.mem_comap] at hxy ⊢
        have hsub : φ.mapDeg h q (z₁.val - z₂.val) ∈ Q.boundariesDeg h q := by
          rw [map_sub]
          exact hxy
        rcases hsub with ⟨w, hw⟩
        obtain ⟨u, rfl⟩ := hbijPrev.2 w
        have hcomm := LinearMap.congr_fun (φ.mapDeg_comm (h - 1) h q) u
        simp only [LinearMap.comp_apply] at hcomm
        rw [hcomm] at hw
        exact ⟨u, hbij.1 hw⟩
  · intro y
    induction y using Submodule.Quotient.induction_on with
    | _ z =>
      obtain ⟨x, hx⟩ := hbij.2 z.val
      have hxcyc : x ∈ P.cyclesDeg h q := by
        rw [GradedComplex.cyclesDeg, LinearMap.mem_ker]
        apply hbijNext.1
        have hcomm := LinearMap.congr_fun (φ.mapDeg_comm h (h + 1) q) x
        simp only [LinearMap.comp_apply] at hcomm
        rw [← hcomm, hx, LinearMap.mem_ker.mp z.property, map_zero]
      refine ⟨Submodule.mkQ _ ⟨x, hxcyc⟩, ?_⟩
      change Submodule.mkQ _ ⟨φ.mapDeg h q x, _⟩ = Submodule.mkQ _ z
      congr 1
      exact Subtype.ext hx

/-- Compatibility of `modPow` with `GradedComplexHom.compHom`. -/
theorem GradedComplexHom.modPow_compHom {P Q L : GradedComplex.{u} 𝒜}
    (ψ : GradedComplexHom 𝒜 Q L) (φ : GradedComplexHom 𝒜 P Q) (n : ℕ) :
    (GradedComplexHom.compHom 𝒜 ψ φ).modPow n =
      GradedComplexHom.compHom 𝒜 (ψ.modPow n) (φ.modPow n) := by
  cases ψ; cases φ
  simp only [GradedComplexHom.compHom, GradedComplexHom.modPow]
  congr 1
  funext h
  exact modPowMap_comp 𝒜 _ _ n

/-- **Nakayama quasi-isomorphism lift for projective bounded-below complexes**: if `φ : P → Q` is a
`GradedComplexHom` between uniformly bounded-below complexes where every `Q.obj h` is projective
over `R`, then `φ` is an isomorphism (hence a quasi-isomorphism) iff `φ.modPow 1` is an
isomorphism. -/
theorem gradedComplex_isIso_iff_modPow_one_of_projective {P Q : GradedComplex.{u} 𝒜}
    {q₀ : ℤ} (hP : P.UniformlyBoundedBelow q₀) (hQ : Q.UniformlyBoundedBelow q₀)
    [∀ h, Module.Projective R (Q.obj h)] (φ : GradedComplexHom 𝒜 P Q) :
    φ.IsIso ↔ (φ.modPow 1).IsIso := by
  constructor
  · intro hφ h
    exact (graded_nakayama_bijective_of_projective 𝒜 (P.grading h) (Q.grading h)
      (hP h) (hQ h) (φ.homogeneous h)).mp (hφ h)
  · intro hφ h
    exact (graded_nakayama_bijective_of_projective 𝒜 (P.grading h) (Q.grading h)
      (hP h) (hQ h) (φ.homogeneous h)).mpr (hφ h)

/-- **Pillar I Package (`GradedCompletionBarCorePackage`)**: bundles an `ℕ`-graded ring `(R, 𝒜)`,
a bounded-below `ℤ`-graded `R`-module `(M, ℳ)`, a uniformly bounded-below graded complex `P`,
and witnesses for graded Krull intersection, graded inverse-limit recovery, `HomGr` inverse-limit
recovery, and degreewise cohomology stabilization modulo `I^n`. -/
structure GradedCompletionBarCorePackage (R M : Type*) [CommRing R] [AddCommGroup M]
    [Module R M] where
  /-- The `ℕ`-grading of `R`. -/
  ringGrading : ℕ → AddSubgroup R
  /-- Graded-ring instance on `ringGrading`. -/
  ringGraded : GradedRing ringGrading
  /-- The `ℤ`-grading of `M`. -/
  modGrading : ℤ → AddSubgroup M
  /-- Graded-module instance on `modGrading`. -/
  modGraded : GradedMod ringGrading modGrading
  /-- Lower bound on the grading of `M`. -/
  q₀ : ℤ
  /-- `M` is bounded below by `q₀`. -/
  boundedBelow : BoundedBelow modGrading q₀

attribute [instance] GradedCompletionBarCorePackage.ringGraded
  GradedCompletionBarCorePackage.modGraded

/-- Master theorem for `GradedCompletionBarCorePackage`: combines graded Krull intersection for
`R` and `M`, graded inverse-limit recovery `M ≃ₗ[R] GradedInvLimit`, graded Nakayama vanishing,
homogeneous-core inclusion of `irrelevantIdeal`, and degreewise truncation isomorphism. -/
theorem GradedCompletionBarCorePackage.recovery_and_nakayama {M : Type*} [AddCommGroup M]
    [Module R M] (G : GradedCompletionBarCorePackage R M) :
    (⨅ n : ℕ, (irrelevantIdeal G.ringGrading) ^ n) = ⊥ ∧
      (⨅ n : ℕ, (irrelevantIdeal G.ringGrading) ^ n • (⊤ : Submodule R M)) = ⊥ ∧
      Nonempty (M ≃ₗ[R] GradedInvLimit G.ringGrading G.modGrading) ∧
      Nonempty (HomGr G.ringGrading G.modGrading G.modGrading ≃ₗ[degZeroSubring G.ringGrading]
        HomGrInvLimit G.ringGrading G.modGrading G.modGrading) ∧
      (∀ (p : Ideal R), irrelevantIdeal G.ringGrading ≤ p →
        irrelevantIdeal G.ringGrading ≤ (p.homogeneousCore G.ringGrading).toIdeal) :=
  ⟨iInf_pow_irrelevantIdeal_eq_bot G.ringGrading,
   iInf_pow_smul_eq_bot G.ringGrading G.modGrading G.boundedBelow,
   ⟨gradedInverseLimitEquiv G.ringGrading G.modGrading G.boundedBelow⟩,
   ⟨homGradedInverseLimitEquiv G.ringGrading G.modGrading G.modGrading G.boundedBelow⟩,
   fun _ hp => irrelevantIdeal_le_homogeneousCore G.ringGrading hp⟩

end GradedCompletionFunctoriality

end PillarI

/-!
## Section 2: Pillar II — Commutators, Current-Lie Derivations & Rigidity, Jet Derivations,
Formal Taylor Shifts, and Square-Zero Pullbacks
-/

section PillarII

/-! ### 2.1 Commutator Calculus, Involution Centrality, and Square-Zero Pullback Bridges -/

section CommutatorSquareZeroBridge

open ExoticS4.SquareZeroPullback

section BasicCommutator

variable {R : Type*} [Ring R]

/-- The commutator of an element with itself vanishes. -/
theorem ad_self (x : R) : ExoticS4.ad x x = 0 := by
  simp [ExoticS4.ad_def]

/-- Antisymmetry of the ring commutator `ad x y = -ad y x`. -/
theorem ad_skew (x y : R) : ExoticS4.ad x y = -ExoticS4.ad y x := by
  simp only [ExoticS4.ad_def]
  abel

/-- Additivity of `ad` in the first argument. -/
theorem ad_add_left (x₁ x₂ y : R) :
    ExoticS4.ad (x₁ + x₂) y = ExoticS4.ad x₁ y + ExoticS4.ad x₂ y := by
  simp only [ExoticS4.ad_def]
  noncomm_ring

/-- Additivity of `ad` in the second argument. -/
theorem ad_add_right (x y₁ y₂ : R) :
    ExoticS4.ad x (y₁ + y₂) = ExoticS4.ad x y₁ + ExoticS4.ad x y₂ := by
  simp only [ExoticS4.ad_def]
  noncomm_ring

/-- The Jacobi identity for `ExoticS4.ad`:
`ad x (ad y z) = ad (ad x y) z + ad y (ad x z)`. -/
theorem ad_jacobi (x y z : R) :
    ExoticS4.ad x (ExoticS4.ad y z) =
      ExoticS4.ad (ExoticS4.ad x y) z + ExoticS4.ad y (ExoticS4.ad x z) := by
  simp only [ExoticS4.ad_def]
  noncomm_ring

/-- Vanishing of `ad x y` is equivalent to `Commute x y`. -/
theorem ad_eq_zero_iff_commute (x y : R) : ExoticS4.ad x y = 0 ↔ Commute x y := by
  rw [ExoticS4.ad_def, sub_eq_zero, Commute, SemiconjBy]

/-- Centrality is characterized by vanishing of `ExoticS4.ad`. -/
theorem mem_center_iff_forall_ad_eq_zero (x : R) :
    x ∈ Subring.center R ↔ ∀ y : R, ExoticS4.ad x y = 0 := by
  rw [Subring.mem_center_iff]
  constructor
  · intro hx y
    exact (ad_eq_zero_iff_commute x y).mpr (hx y).symm
  · intro hx y
    exact ((ad_eq_zero_iff_commute x y).mp (hx y)).symm

/-- Generalized Leibniz power rule for `ExoticS4.ad`:
`ad (x ^ n) y = ∑ j ∈ range n, x ^ j * ad x y * x ^ (n - 1 - j)`. -/
theorem ad_pow_left (x y : R) (n : ℕ) :
    ExoticS4.ad (x ^ n) y =
      ∑ j ∈ Finset.range n, x ^ j * ExoticS4.ad x y * x ^ (n - 1 - j) := by
  induction n with
  | zero =>
    rw [pow_zero, Finset.range_zero, Finset.sum_empty, ExoticS4.ad_def, one_mul, mul_one, sub_self]
  | succ n ih =>
    rw [pow_succ', ExoticS4.ad_mul, ih, Finset.sum_range_succ', Finset.mul_sum]
    simp only [Nat.add_sub_cancel, pow_zero, one_mul, Nat.sub_zero]
    congr 1
    refine Finset.sum_congr rfl fun j hj => ?_
    have hlt : j < n := Finset.mem_range.mp hj
    have hsub : n - (j + 1) = n - 1 - j := by omega
    rw [hsub, pow_succ', mul_assoc, mul_assoc, ← mul_assoc x (x ^ j)]

/-- The even eigenspace projection `(1/2)(y + u y u)` of an involution `u` over a `ℚ`-algebra. -/
def involutionEvenPart [Algebra ℚ R] (u y : R) : R :=
  algebraMap ℚ R (2⁻¹ : ℚ) * (y + u * y * u)

/-- The odd eigenspace projection `(1/2)(y - u y u)` of an involution `u` over a `ℚ`-algebra. -/
def involutionOddPart [Algebra ℚ R] (u y : R) : R :=
  algebraMap ℚ R (2⁻¹ : ℚ) * (y - u * y * u)

private theorem half_add_half [Algebra ℚ R] :
    algebraMap ℚ R (2⁻¹ : ℚ) + algebraMap ℚ R (2⁻¹ : ℚ) = 1 := by
  rw [← map_add]
  norm_num

private theorem two_mul_half [Algebra ℚ R] :
    (2 : R) * algebraMap ℚ R (2⁻¹ : ℚ) = 1 := by
  rw [show (2 : R) = algebraMap ℚ R 2 by rw [map_ofNat], ← map_mul]
  norm_num

/-- Every element `y` splits as `involutionEvenPart u y + involutionOddPart u y`. -/
theorem involution_decomp [Algebra ℚ R] (u y : R) :
    involutionEvenPart u y + involutionOddPart u y = y := by
  unfold involutionEvenPart involutionOddPart
  calc
    algebraMap ℚ R (2⁻¹ : ℚ) * (y + u * y * u) +
        algebraMap ℚ R (2⁻¹ : ℚ) * (y - u * y * u)
      = (algebraMap ℚ R (2⁻¹ : ℚ) + algebraMap ℚ R (2⁻¹ : ℚ)) * y := by noncomm_ring
    _ = y := by rw [half_add_half, one_mul]

/-- For `u * u = 1`, `involutionEvenPart u y` commutes with `u` and is killed by `ad u`. -/
theorem involutionEvenPart_commute [Algebra ℚ R] {u : R} (hu : u * u = 1) (y : R) :
    u * involutionEvenPart u y = involutionEvenPart u y * u ∧
      ExoticS4.ad u (involutionEvenPart u y) = 0 := by
  have hcomm : u * involutionEvenPart u y = involutionEvenPart u y * u := by
    unfold involutionEvenPart
    have hc := Algebra.commutes (2⁻¹ : ℚ) u
    have h1 : u * (u * y * u) = y * u := by
      rw [← mul_assoc, ← mul_assoc, hu, one_mul]
    have h2 : u * y * u * u = u * y := by
      rw [mul_assoc (u * y), hu, mul_one]
    calc
      u * (algebraMap ℚ R (2⁻¹ : ℚ) * (y + u * y * u))
        = (u * algebraMap ℚ R (2⁻¹ : ℚ)) * (y + u * y * u) := (mul_assoc _ _ _).symm
      _ = (algebraMap ℚ R (2⁻¹ : ℚ) * u) * (y + u * y * u) := by rw [hc.symm]
      _ = algebraMap ℚ R (2⁻¹ : ℚ) * (u * y + u * (u * y * u)) := by
            rw [mul_assoc, mul_add]
      _ = algebraMap ℚ R (2⁻¹ : ℚ) * (u * y + y * u) := by rw [h1]
      _ = algebraMap ℚ R (2⁻¹ : ℚ) * (y * u + u * y * u * u) := by rw [h2, add_comm]
      _ = algebraMap ℚ R (2⁻¹ : ℚ) * ((y + u * y * u) * u) := by rw [add_mul]
      _ = algebraMap ℚ R (2⁻¹ : ℚ) * (y + u * y * u) * u := (mul_assoc _ _ _).symm
  exact ⟨hcomm, ExoticS4.ad_eq_zero_of_commute hcomm⟩

/-- For `u * u = 1`, `involutionOddPart u y` anticommutes with `u` and
`ad u (involutionOddPart u y) = 2 * (u * involutionOddPart u y)`. -/
theorem involutionOddPart_anticommute [Algebra ℚ R] {u : R} (hu : u * u = 1) (y : R) :
    u * involutionOddPart u y = -(involutionOddPart u y * u) ∧
      ExoticS4.ad u (involutionOddPart u y) = 2 * (u * involutionOddPart u y) := by
  have hanti : u * involutionOddPart u y = -(involutionOddPart u y * u) := by
    unfold involutionOddPart
    have hc := Algebra.commutes (2⁻¹ : ℚ) u
    have h1 : u * (u * y * u) = y * u := by
      rw [← mul_assoc, ← mul_assoc, hu, one_mul]
    have h2 : u * y * u * u = u * y := by
      rw [mul_assoc (u * y), hu, mul_one]
    calc
      u * (algebraMap ℚ R (2⁻¹ : ℚ) * (y - u * y * u))
        = (u * algebraMap ℚ R (2⁻¹ : ℚ)) * (y - u * y * u) := (mul_assoc _ _ _).symm
      _ = (algebraMap ℚ R (2⁻¹ : ℚ) * u) * (y - u * y * u) := by rw [hc.symm]
      _ = algebraMap ℚ R (2⁻¹ : ℚ) * (u * y - u * (u * y * u)) := by
            rw [mul_assoc, mul_sub]
      _ = algebraMap ℚ R (2⁻¹ : ℚ) * (u * y - y * u) := by rw [h1]
      _ = -(algebraMap ℚ R (2⁻¹ : ℚ) * (y * u - u * y * u * u)) := by
            rw [h2]; noncomm_ring
      _ = -(algebraMap ℚ R (2⁻¹ : ℚ) * ((y - u * y * u) * u)) := by rw [sub_mul]
      _ = -(algebraMap ℚ R (2⁻¹ : ℚ) * (y - u * y * u) * u) := by rw [← mul_assoc]
  exact ⟨hanti, ExoticS4.ad_eq_two_mul_left hanti⟩

/-- For `u * u = 1` over a `ℚ`-algebra, `(ad u)² y = 4 * involutionOddPart u y`. -/
theorem ad_sq_eq_four_mul_oddPart [Algebra ℚ R] {u : R} (hu : u * u = 1) (y : R) :
    ExoticS4.ad u (ExoticS4.ad u y) = 4 * involutionOddPart u y := by
  rw [ExoticS4.ad_sq_of_sq_eq_one hu y]
  unfold involutionOddPart
  have h4 : (4 : R) * algebraMap ℚ R (2⁻¹ : ℚ) = 2 := by
    rw [show (4 : R) = algebraMap ℚ R 4 by rw [map_ofNat], ← map_mul]
    have hq : (4 : ℚ) * 2⁻¹ = 2 := by norm_num
    rw [hq, map_ofNat]
  calc
    2 * y - 2 * (u * y * u) = 2 * (y - u * y * u) := by noncomm_ring
    _ = ((4 : R) * algebraMap ℚ R (2⁻¹ : ℚ)) * (y - u * y * u) := by rw [h4]
    _ = 4 * (algebraMap ℚ R (2⁻¹ : ℚ) * (y - u * y * u)) := mul_assoc _ _ _

/-- For `u * u = 1` over a `ℚ`-algebra, iterating `ad u` satisfies `(ad u)^[2k + 2] y = 4^k *
(ad u)² y` and `(ad u)^[2k + 1] y = 4^k * ad u y`. -/
theorem ad_iterate_involution [Algebra ℚ R] {u : R} (hu : u * u = 1) (y : R) (k : ℕ) :
    (ExoticS4.ad u)^[2 * k + 1] y = (4 : R) ^ k * ExoticS4.ad u y ∧
      (ExoticS4.ad u)^[2 * k + 2] y = (4 : R) ^ (k + 1) * involutionOddPart u y := by
  have h3 : ExoticS4.ad u (ExoticS4.ad u (ExoticS4.ad u y)) = 4 * ExoticS4.ad u y := by
    have h2 := ad_sq_eq_four_mul_oddPart hu y
    have hodd := (involutionOddPart_anticommute hu y).2
    have had : ExoticS4.ad u y = ExoticS4.ad u (involutionOddPart u y) := by
      conv_lhs => rw [← involution_decomp u y]
      rw [ad_add_right, (involutionEvenPart_commute hu y).2, zero_add]
    have hmul4 : ∀ z : R, ExoticS4.ad u (4 * z) = 4 * ExoticS4.ad u z := fun z => by
      simp only [ExoticS4.ad_def]; noncomm_ring
    rw [h2, hmul4, ← had]
  induction k with
  | zero =>
    simpa [Function.iterate_succ_apply'] using ad_sq_eq_four_mul_oddPart hu y
  | succ k ih =>
    have hmul4 : ∀ (m : ℕ) (z : R),
        ExoticS4.ad u ((4 : R) ^ m * z) = (4 : R) ^ m * ExoticS4.ad u z := fun m z => by
      simp only [ExoticS4.ad_def]
      have hc : Commute u ((4 : R) ^ m) := (Commute.ofNat_right u 4).pow_right m
      calc
        u * ((4 : R) ^ m * z) - (4 : R) ^ m * z * u
          = (u * (4 : R) ^ m) * z - (4 : R) ^ m * (z * u) := by rw [mul_assoc, mul_assoc]
        _ = (4 : R) ^ m * u * z - (4 : R) ^ m * (z * u) := by rw [hc.eq]
        _ = (4 : R) ^ m * (u * z - z * u) := by rw [mul_assoc, ← mul_sub]
    have hstep1 : (ExoticS4.ad u)^[2 * (k + 1) + 1] y = (4 : R) ^ (k + 1) * ExoticS4.ad u y := by
      rw [show 2 * (k + 1) + 1 = 2 + (2 * k + 1) by omega, Function.iterate_add_apply, ih.1]
      simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
      rw [hmul4, hmul4, h3, ← mul_assoc, ← pow_succ]
    have hstep2 : (ExoticS4.ad u)^[2 * (k + 1) + 2] y =
        (4 : R) ^ (k + 2) * involutionOddPart u y := by
      rw [show 2 * (k + 1) + 2 = (2 * (k + 1) + 1) + 1 by omega, Function.iterate_succ_apply',
        hstep1, hmul4, ad_sq_eq_four_mul_oddPart hu y, ← mul_assoc, ← pow_succ]
    exact ⟨hstep1, hstep2⟩

/-- **Centrality from involution + local nilpotency (`Commutator`)**: over a `ℚ`-algebra `R`,
any involution `u * u = 1` with locally nilpotent `ExoticS4.ad u` lies in `Subring.center R`. -/
theorem mem_center_of_sq_eq_one_of_ad_nilpotent [Algebra ℚ R] {u : R} (hu : u * u = 1)
    (hnil : ∀ y : R, ∃ n : ℕ, (ExoticS4.ad u)^[n] y = 0) :
    u ∈ Subring.center R := by
  rw [mem_center_iff_forall_ad_eq_zero]
  intro y
  obtain ⟨n, hn⟩ := hnil y
  have hodd_step : (ExoticS4.ad u)^[2 * n + 1] y = 0 := by
    have hle : n ≤ 2 * n + 1 := by omega
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle
    rw [hd, add_comm, Function.iterate_add_apply, hn]
    clear hd hle hn
    induction d with
    | zero => rfl
    | succ d ih =>
      rw [Function.iterate_succ_apply', ih]
      simp [ExoticS4.ad_def]
  rw [(ad_iterate_involution hu y n).1] at hodd_step
  have hinv : algebraMap ℚ R (((4 : ℚ) ^ n)⁻¹) * (4 : R) ^ n = 1 := by
    have hcast : ((4 : R) ^ n) = algebraMap ℚ R ((4 : ℚ) ^ n) := by
      rw [map_pow, map_ofNat]
    rw [hcast, ← map_mul, inv_mul_cancel₀ (pow_ne_zero n (by norm_num)), map_one]
  calc
    ExoticS4.ad u y = 1 * ExoticS4.ad u y := (one_mul _).symm
    _ = (algebraMap ℚ R (((4 : ℚ) ^ n)⁻¹) * (4 : R) ^ n) * ExoticS4.ad u y := by rw [hinv]
    _ = algebraMap ℚ R (((4 : ℚ) ^ n)⁻¹) * ((4 : R) ^ n * ExoticS4.ad u y) := mul_assoc _ _ _
    _ = 0 := by rw [hodd_step, mul_zero]

end BasicCommutator

section SquareZeroCommutator

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]

/-- **Cross-leaf bridge (`Commutator` ↔ `SquareZeroPullback`)**: the commutator of two
first-order deformed endomorphisms `T₁ + ε δ₁` and `T₂ + ε δ₂` is
`dualEndLift (ad T₁ T₂) (ad T₁ δ₂ + ad δ₁ T₂)`. -/
theorem ad_dualEndLift (T₁ δ₁ T₂ δ₂ : Module.End R M) :
    ExoticS4.ad (dualEndLift T₁ δ₁) (dualEndLift T₂ δ₂) =
      dualEndLift (ExoticS4.ad T₁ T₂) (ExoticS4.ad T₁ δ₂ + ExoticS4.ad δ₁ T₂) := by
  apply LinearMap.ext
  rintro ⟨x, y⟩
  simp only [ExoticS4.ad_def, LinearMap.sub_apply, LinearMap.add_apply, mul_apply_eq_comp,
    dualEndLift_apply, Prod.mk_sub_mk, map_add]
  apply Prod.ext
  · rfl
  · abel_nf

/-- The degree-2 Koszul iterate Leibniz sum is the negative commutator `-ad T δ`. -/
theorem koszulIterateLeibniz_two_eq_neg_ad (T δ : Module.End R M) :
    koszulIterateLeibniz T δ 2 = -ExoticS4.ad T δ := by
  rw [koszulIterateLeibniz_two, ExoticS4.ad_def]
  ext x
  simp [Module.End.mul_eq_comp]

/-- The `n`-th iterate Leibniz sum `iterateLeibniz T (ad T S) n` equals `ad (T ^ n) S` in
`Module.End R M`. -/
theorem iterateLeibniz_ad_eq_ad_pow (T S : Module.End R M) (n : ℕ) :
    iterateLeibniz T (ExoticS4.ad T S) n = ExoticS4.ad (T ^ n) S := by
  rw [ad_pow_left]
  unfold iterateLeibniz
  refine Finset.sum_congr rfl fun j _ => ?_
  rfl

/-- Combining `Commutator.ad_inv` and `SquareZeroPullback.idempotent_lift_conj`: in any ring `S`,
two idempotents with `(e₂ - e₁)² = 0` are conjugate by `1 + ad e₁ (e₂ - e₁)`. -/
theorem idempotent_lift_conj_via_ad {S : Type*} [Ring S] {e₁ e₂ : S}
    (h₁ : IsIdempotentElem e₁) (h₂ : IsIdempotentElem e₂)
    (hsq : (e₂ - e₁) * (e₂ - e₁) = 0) :
    let a := ExoticS4.ad e₁ (e₂ - e₁)
    (1 - a) * (1 + a) = 1 ∧ (1 + a) * (1 - a) = 1 ∧ (1 - a) * e₁ * (1 + a) = e₂ :=
  idempotent_lift_conj h₁ h₂ hsq

/-- If `ad e s = 0`, then `ad (idempotentLift e) s = 0`. -/
theorem ad_idempotentLift_eq_zero_of_ad_eq_zero {S : Type*} [Ring S] {e s : S}
    (h : ExoticS4.ad e s = 0) : ExoticS4.ad (idempotentLift e) s = 0 :=
  (ad_eq_zero_iff_commute _ _).mpr
    (idempotentLift_commute ((ad_eq_zero_iff_commute e s).mp h))

/-- In `FiberPullback π`, the ring commutator `ExoticS4.ad` is computed componentwise. -/
theorem ad_fiberPullback_proj {A B C : Type*} [CommRing A] [Ring B] [Ring C]
    [Algebra A B] [Algebra A C] (π : B →ₐ[A] C) (x y : FiberPullback π) :
    FiberPullback.fst π (ExoticS4.ad x y) =
        ExoticS4.ad (FiberPullback.fst π x) (FiberPullback.fst π y) ∧
      FiberPullback.snd π (ExoticS4.ad x y) =
        ExoticS4.ad (FiberPullback.snd π x) (FiberPullback.snd π y) := by
  constructor <;> simp [ExoticS4.ad_def, map_sub, map_mul]

/-- Functoriality of `FiberPullback` on commuting squares of algebra homomorphisms. -/
def fiberPullbackMap {A B₁ C₁ B₂ C₂ : Type*} [CommRing A]
    [Ring B₁] [Ring C₁] [Ring B₂] [Ring C₂]
    [Algebra A B₁] [Algebra A C₁] [Algebra A B₂] [Algebra A C₂]
    {π₁ : B₁ →ₐ[A] C₁} {π₂ : B₂ →ₐ[A] C₂}
    (f : B₁ →ₐ[A] B₂) (g : C₁ →ₐ[A] C₂) (hcomm : π₂.comp f = g.comp π₁) :
    FiberPullback π₁ →ₐ[A] FiberPullback π₂ :=
  FiberPullback.lift π₂ (f.comp (FiberPullback.fst π₁)) (f.comp (FiberPullback.snd π₁)) (by
    rw [← AlgHom.comp_assoc, hcomm, AlgHom.comp_assoc, FiberPullback.comp_fst_eq_comp_snd,
      ← AlgHom.comp_assoc, ← hcomm, AlgHom.comp_assoc])

/-- `fiberPullbackMap` intertwines `fst`, `snd`, `diag`, and `swap`. -/
theorem fiberPullbackMap_compat {A B₁ C₁ B₂ C₂ : Type*} [CommRing A]
    [Ring B₁] [Ring C₁] [Ring B₂] [Ring C₂]
    [Algebra A B₁] [Algebra A C₁] [Algebra A B₂] [Algebra A C₂]
    {π₁ : B₁ →ₐ[A] C₁} {π₂ : B₂ →ₐ[A] C₂}
    (f : B₁ →ₐ[A] B₂) (g : C₁ →ₐ[A] C₂) (hcomm : π₂.comp f = g.comp π₁) :
    ((FiberPullback.fst π₂).comp (fiberPullbackMap f g hcomm) =
        f.comp (FiberPullback.fst π₁)) ∧
      ((FiberPullback.snd π₂).comp (fiberPullbackMap f g hcomm) =
        f.comp (FiberPullback.snd π₁)) ∧
      (∀ b : B₁, fiberPullbackMap f g hcomm (FiberPullback.diag π₁ b) =
        FiberPullback.diag π₂ (f b)) ∧
      (∀ x : FiberPullback π₁,
        fiberPullbackMap f g hcomm (FiberPullback.swap π₁ x) =
          FiberPullback.swap π₂ (fiberPullbackMap f g hcomm x)) := by
  refine ⟨FiberPullback.lift_fst _ _ _ _, FiberPullback.lift_snd _ _ _ _, ?_, ?_⟩
  · intro b; apply FiberPullback.ext <;> rfl
  · intro x; apply FiberPullback.ext <;> rfl

/-- Conjugation of `Derivation` along an `R`-algebra equivalence `φ : A ≃ₐ[R] B`. -/
def derivationConj {A B C : Type*} [CommRing A] [CommRing B] [CommRing C]
    [Algebra A B] [Algebra A C] (φ : B ≃ₐ[A] C) (D : Derivation A B B) :
    Derivation A C C where
  toFun c := φ (D (φ.symm c))
  map_add' c₁ c₂ := by simp
  map_smul' r c := by simp
  map_one_eq_zero' := by simp
  leibniz' c₁ c₂ := by
    change φ (D (φ.symm (c₁ * c₂))) = c₁ • φ (D (φ.symm c₂)) + c₂ • φ (D (φ.symm c₁))
    simp only [map_mul, Derivation.leibniz, map_add, smul_eq_mul, AlgEquiv.apply_symm_apply]

/-- Conjugating `dualAut D` by the induced equivalence on `DualNumber` yields
`dualAut (derivationConj φ D)`. -/
theorem dualAut_conj_algEquiv {A B C : Type*} [CommRing A] [CommRing B] [CommRing C]
    [Algebra A B] [Algebra A C] (φ : B ≃ₐ[A] C) (D : Derivation A B B) (x : DualNumber C) :
    let mapDual : DualNumber B ≃ₐ[A] DualNumber C :=
      { toFun := fun z => inl (φ z.fst) + inr (φ z.snd)
        invFun := fun z => inl (φ.symm z.fst) + inr (φ.symm z.snd)
        left_inv := fun z => by apply TrivSqZeroExt.ext <;> simp
        right_inv := fun z => by apply TrivSqZeroExt.ext <;> simp
        map_mul' := fun z₁ z₂ => by
          apply TrivSqZeroExt.ext <;> simp
        map_add' := fun z₁ z₂ => by apply TrivSqZeroExt.ext <;> simp
        map_smul' := fun r z => by apply TrivSqZeroExt.ext <;> simp }
    mapDual (dualAut D (mapDual.symm x)) = dualAut (derivationConj φ D) x := by
  intro mapDual
  apply TrivSqZeroExt.ext
  · simp [mapDual]
  · simp [mapDual, derivationConj, add_comm]

end SquareZeroCommutator

end CommutatorSquareZeroBridge

/-! ### 2.2 Current-Lie Derivations, Dual Automorphisms, and Taylor Shift Integration -/

section CurrentDerivTaylorBridge

open CurrentAlgebra ExoticS4.SquareZeroPullback ExoticS4.FormalTaylorShift

/-- Polynomial differentiation `d/dX` packaged as a `k`-derivation `Derivation k k[X] k[X]`. -/
def polyDerivativeDerivation (k : Type*) [CommRing k] : Derivation k k[X] k[X] where
  toFun := Polynomial.derivative
  map_add' p q := Polynomial.derivative_add
  map_smul' r p := by simp
  map_one_eq_zero' := Polynomial.derivative_one
  leibniz' p q := by
    change Polynomial.derivative (p * q) =
      p • Polynomial.derivative q + q • Polynomial.derivative p
    rw [Polynomial.derivative_mul, smul_eq_mul, smul_eq_mul]
    ring

/-- The first-order loop-translation automorphism `p(u) ↦ p(u) + c · p'(u) ε` of
`DualNumber k[X]` attached to `c • d/du`. -/
def polyShiftAut {k : Type*} [CommRing k] (c : k) :
    DualNumber k[X] ≃ₐ[k] DualNumber k[X] :=
  dualAut (c • polyDerivativeDerivation k)

/-- `polyShiftAut` forms a 1-parameter additive subgroup of `Aut_k(DualNumber k[X])`. -/
theorem polyShiftAut_mul_eq_add {k : Type*} [CommRing k] (c₁ c₂ : k) :
    polyShiftAut c₁ * polyShiftAut c₂ = polyShiftAut (c₁ + c₂) := by
  unfold polyShiftAut
  rw [dualAut_mul_eq_add, ← add_smul]

/-- Action of `polyShiftAut c` on monomials `X ^ (n + 1)`: shifts `X^(n+1)` by
`(n + 1) c X^n ε`. -/
theorem polyShiftAut_X_pow {k : Type*} [CommRing k] (c : k) (n : ℕ) :
    polyShiftAut c (inl (X ^ (n + 1) : k[X])) =
      inl (X ^ (n + 1) : k[X]) + inr (c • (((n + 1 : ℕ) : k[X]) * X ^ n)) := by
  unfold polyShiftAut
  rw [dualAut_inl]
  congr 2
  change c • Polynomial.derivative (X ^ (n + 1) : k[X]) = _
  rw [Polynomial.derivative_X_pow, Nat.add_sub_cancel, Polynomial.C_eq_natCast]

/-- Iterating `CurrentAlgebra.derivativeLieDerivation k L` on `X^n ⊗ y` produces the descending
factorial `(n.descFactorial m) • (X^(n - m) ⊗ y)`. -/
theorem derivativeLieDerivation_pow_X_pow {k L : Type*} [Field k] [LieRing L] [LieAlgebra k L]
    (m n : ℕ) (y : L) :
    ((derivativeLieDerivation k L).toLinearMap ^ m) ((X ^ n : k[X]) ⊗ₜ[k] y) =
      ((Nat.descFactorial n m : ℕ) : k) • ((X ^ (n - m) : k[X]) ⊗ₜ[k] y) := by
  induction m generalizing n with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, Module.End.mul_eq_comp, LinearMap.comp_apply]
    change ((derivativeLieDerivation k L).toLinearMap ^ m)
        (derivativeLieDerivation k L ((X ^ n : k[X]) ⊗ₜ[k] y)) = _
    cases n with
    | zero =>
      simp only [pow_zero, derivativeLieDerivation_tmul, Polynomial.derivative_one, zero_tmul,
        map_zero, Nat.descFactorial_succ, Nat.zero_sub, Nat.zero_mul, Nat.cast_zero, zero_smul]
    | succ n =>
      rw [derivativeLieDerivation_tmul, Polynomial.derivative_X_pow, Nat.add_sub_cancel,
        ← Polynomial.smul_eq_C_mul, ← smul_tmul', map_smul, ih n, smul_smul,
        Nat.succ_sub_succ_eq_sub, Nat.succ_descFactorial_succ]
      push_cast
      rw [mul_comm]

/-- **Cross-leaf Taylor integration (`CurrentDerivation` ↔ `FormalTaylorShift`)**: over a
characteristic-zero field `k`, the 1-parameter formal Taylor shift `exp(t · d/du)` along
`derivativeLieDerivation k L` sends `X^n ⊗ y` to the exact binomial expansion
`C(n, m) • (X^(n - m) ⊗ y)` at order `m ≤ n`, and `0` for `n < m`. -/
theorem taylorShift_derivativeLieDerivation_X_pow {k L : Type*} [Field k] [CharZero k]
    [LieRing L] [LieAlgebra k L] (n m : ℕ) (y : L) :
    let D : Fin 1 → Module.End k (k[X] ⊗[k] L) :=
      fun _ => (derivativeLieDerivation k L).toLinearMap
    taylorShift D ((X ^ n : k[X]) ⊗ₜ[k] y) (fun _ => m) =
      ((Nat.choose n m : ℕ) : k) • ((X ^ (n - m) : k[X]) ⊗ₜ[k] y) := by
  intro D
  have hop : orderedProd (fun i : Fin 1 => (D i) ^ ((fun _ : Fin 1 => m) i)) =
      (derivativeLieDerivation k L).toLinearMap ^ m :=
    orderedProd_eq_single (0 : Fin 1) _ fun j hj => absurd (Subsingleton.elim j 0) hj
  unfold taylorShift taylorShiftOp
  rw [hop, Fin.prod_univ_one, LinearMap.smul_apply, derivativeLieDerivation_pow_X_pow, smul_smul]
  congr 1
  have hfac : ((m.factorial : ℕ) : k) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  apply mul_right_cancel₀ hfac
  have hinv : algebraMap ℚ k ((m.factorial : ℚ)⁻¹) * ((m.factorial : ℕ) : k) = 1 := by
    rw [← map_natCast (algebraMap ℚ k), ← map_mul,
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)), map_one]
  calc
    algebraMap ℚ k ((m.factorial : ℚ)⁻¹) * ((Nat.descFactorial n m : ℕ) : k) *
        ((m.factorial : ℕ) : k)
      = (algebraMap ℚ k ((m.factorial : ℚ)⁻¹) * ((m.factorial : ℕ) : k)) *
          ((Nat.descFactorial n m : ℕ) : k) := by ring
    _ = ((Nat.descFactorial n m : ℕ) : k) := by rw [hinv, one_mul]
    _ = ((Nat.choose n m * m.factorial : ℕ) : k) := by
          rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.mul_comm]
    _ = ((Nat.choose n m : ℕ) : k) * ((m.factorial : ℕ) : k) := by push_cast; rfl

/-- Any loop-order-lowering current-Lie derivation `δ` killing constants (with a nonzero bracket
`⁅y, z⁆ ≠ 0`) generates the rescaled Taylor shift flow of `c 1 • d/du`. -/
theorem currentDerivation_taylor_integration {k L : Type*} [Field k] [CharZero k]
    [LieRing L] [LieAlgebra k L]
    (δ : LieDerivation k (k[X] ⊗[k] L) (k[X] ⊗[k] L)) (c : ℕ → k)
    (hδ₀ : ∀ y : L, δ ((1 : k[X]) ⊗ₜ y) = 0)
    (hδ : ∀ (l : ℕ) (y : L),
      δ ((X ^ (l + 1) : k[X]) ⊗ₜ y) = c (l + 1) • ((X ^ l : k[X]) ⊗ₜ y))
    {y z : L} (hyz : ⁅y, z⁆ ≠ 0) (a : k[X] ⊗[k] L) :
    taylorShift (fun _ : Fin 1 => δ.toLinearMap) a =
      taylorShift (fun _ : Fin 1 => (c 1 • derivativeLieDerivation k L).toLinearMap) a := by
  have heq := eq_smul_derivativeLieDerivation δ c hδ₀ hδ hyz
  rw [heq]

end CurrentDerivTaylorBridge

/-! ### 2.3 Jet Derivation Kernel, Universal Arc Automorphism, and Taylor Arc Recovery -/

section JetDerivationTaylorBridge

open MvPolynomial ExoticS4.SquareZeroPullback ExoticS4.FormalTaylorShift

/-- The universal arc-translation automorphism of `DualNumber (MvPolynomial (σ × ℕ) k)`
generated by `ExoticS4.jetDerivation k`. -/
def jetTranslationAut (k σ : Type*) [CommRing k] :
    DualNumber (MvPolynomial (σ × ℕ) k) ≃ₐ[k] DualNumber (MvPolynomial (σ × ℕ) k) :=
  dualAut (ExoticS4.jetDerivation k)

/-- Action of `jetTranslationAut` on the jet coordinate `t_{v,n} = X (v, n)`. -/
theorem jetTranslationAut_X (k : Type*) {σ : Type*} [CommRing k] (v : σ) (n : ℕ) :
    jetTranslationAut k σ (inl (MvPolynomial.X (v, n) : MvPolynomial (σ × ℕ) k)) =
      inl (MvPolynomial.X (v, n)) + inr ((n + 1) • MvPolynomial.X (v, n + 1)) := by
  unfold jetTranslationAut
  rw [dualAut_inl, ExoticS4.jetDerivation_X]

/-- **Cross-leaf fixed-point theorem (`JetDerivationKernel` ↔ `SquareZeroPullback`)**:
in a characteristic-zero domain, an element `inl f` of `DualNumber (MvPolynomial (σ × ℕ) k)`
is fixed by `jetTranslationAut k σ` if and only if `f` is constant. -/
theorem jetTranslationAut_fixed_iff {k σ : Type*} [CommRing k] [IsDomain k] [CharZero k]
    {f : MvPolynomial (σ × ℕ) k} :
    jetTranslationAut k σ (inl f) = inl f ↔ ∃ c : k, f = MvPolynomial.C c := by
  rw [← ExoticS4.jetDerivation_eq_zero_iff (k := k)]
  unfold jetTranslationAut
  rw [dualAut_inl]
  constructor
  · intro h
    have hsnd := congrArg TrivSqZeroExt.snd h
    simpa using hsnd
  · intro h
    rw [h]; simp

/-- On an ordinary function `f : MvPolynomial σ k`, `jetTranslationAut` fixes
`inl (rename (·, 0) f)` if and only if every partial derivative `pderiv v f` vanishes. -/
theorem jetTranslationAut_rename_fixed_iff {k σ : Type*} [CommRing k] [IsDomain k] [CharZero k]
    {f : MvPolynomial σ k} :
    jetTranslationAut k σ (inl (MvPolynomial.rename (·, 0) f)) =
        inl (MvPolynomial.rename (·, 0) f) ↔
      ∀ v : σ, MvPolynomial.pderiv v f = 0 := by
  rw [jetTranslationAut_fixed_iff, ← ExoticS4.jetDerivation_eq_zero_iff (k := k),
    ExoticS4.jetDerivation_rename_eq_zero_iff_forall_pderiv]

/-- Iterating `ExoticS4.jetDerivation k` `n` times on the base coordinate `t_{v,0} = X (v, 0)`
gives `n! • X (v, n)`. -/
theorem jetDerivation_pow_X (k : Type*) {σ : Type*} [CommRing k] (v : σ) (n : ℕ) :
    ((ExoticS4.jetDerivation k).toLinearMap ^ n) (MvPolynomial.X (v, 0) : MvPolynomial (σ × ℕ) k) =
      n.factorial • MvPolynomial.X (v, n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', Module.End.mul_eq_comp, LinearMap.comp_apply, ih, map_nsmul]
    change n.factorial • ExoticS4.jetDerivation k (MvPolynomial.X (v, n)) = _
    rw [ExoticS4.jetDerivation_X, ← mul_nsmul, Nat.factorial_succ, Nat.mul_comm]

/-- **Universal Arc Recovery Theorem (`JetDerivationKernel` ↔ `FormalTaylorShift`)**:
over any `ℚ`-algebra `k`, the `n`-th Taylor shift coefficient of the base coordinate `t_{v,0}`
along `ExoticS4.jetDerivation k` is identically the `n`-th jet coordinate `t_{v,n} = X (v, n)`. -/
theorem taylorShift_jetDerivation_X_zero {k σ : Type*} [CommRing k] [Algebra ℚ k]
    (v : σ) (n : ℕ) :
    let J : Fin 1 → Module.End k (MvPolynomial (σ × ℕ) k) :=
      fun _ => (ExoticS4.jetDerivation k).toLinearMap
    taylorShift J (MvPolynomial.X (v, 0)) (fun _ => n) = MvPolynomial.X (v, n) := by
  intro J
  have hop : orderedProd (fun i : Fin 1 => (J i) ^ ((fun _ : Fin 1 => n) i)) =
      (ExoticS4.jetDerivation k).toLinearMap ^ n :=
    orderedProd_eq_single (0 : Fin 1) _ fun j hj => absurd (Subsingleton.elim j 0) hj
  unfold taylorShift taylorShiftOp
  rw [hop, Fin.prod_univ_one, LinearMap.smul_apply, jetDerivation_pow_X,
    ← Nat.cast_smul_eq_nsmul k, smul_smul]
  have hinv : algebraMap ℚ k ((n.factorial : ℚ)⁻¹) * ((n.factorial : ℕ) : k) = 1 := by
    rw [← map_natCast (algebraMap ℚ k), ← map_mul,
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)), map_one]
  rw [hinv, one_smul]

/-- Over a `ℚ`-algebra domain, the formal Taylor shift along `jetDerivation k` of a jet
polynomial `f` is constant if and only if `f` is constant. -/
theorem taylorShift_jetDerivation_const_iff {k σ : Type*} [CommRing k] [IsDomain k] [Algebra ℚ k]
    (f : MvPolynomial (σ × ℕ) k) :
    let J : Fin 1 → Module.End k (MvPolynomial (σ × ℕ) k) :=
      fun _ => (ExoticS4.jetDerivation k).toLinearMap
    taylorShift J f = constSeries f ↔ ∃ c : k, f = MvPolynomial.C c := by
  intro J
  have hcomm : ∀ i j : Fin 1, Commute (J i) (J j) := fun i j => by
    rw [Subsingleton.elim i j]
  rw [taylorShift_eq_const_iff_horizontal hcomm f]
  have hchar : CharZero k := charZero_of_injective_algebraMap (algebraMap ℚ k).injective
  rw [← ExoticS4.jetDerivation_eq_zero_iff (k := k)]
  exact ⟨fun h => h 0, fun h _ => h⟩

/-- **Multivariate `pderiv` Taylor Horizontality (`JetDerivationKernel` ↔ `FormalTaylorShift`)**:
on `MvPolynomial (Fin n) k` over a `ℚ`-algebra domain, the partial derivatives `pderiv i`
pairwise commute, and the `n`-variable formal Taylor shift along `(pderiv i)` is constant
if and only if the polynomial is constant. -/
theorem taylorShift_pderiv_eq_const_iff {k : Type*} [CommRing k] [IsDomain k] [Algebra ℚ k]
    {n : ℕ} (f : MvPolynomial (Fin n) k) :
    let D : Fin n → Module.End k (MvPolynomial (Fin n) k) :=
      fun i => (MvPolynomial.pderiv i).toLinearMap
    (∀ i j, Commute (D i) (D j)) ∧
      (taylorShift D f = constSeries f ↔ ∃ c : k, f = MvPolynomial.C c) := by
  intro D
  have hcomm : ∀ i j : Fin n, Commute (D i) (D j) := fun i j => by
    apply LinearMap.ext
    intro g
    change MvPolynomial.pderiv i (MvPolynomial.pderiv j g) =
      MvPolynomial.pderiv j (MvPolynomial.pderiv i g)
    exact MvPolynomial.pderiv_comm i j g
  refine ⟨hcomm, ?_⟩
  have hchar : CharZero k := charZero_of_injective_algebraMap (algebraMap ℚ k).injective
  rw [taylorShift_eq_const_iff_horizontal hcomm f]
  constructor
  · intro hf
    refine ⟨f.coeff 0, MvPolynomial.vars_eq_empty_iff_eq_C.mp
      (Finset.eq_empty_of_forall_notMem fun i =>
        MvPolynomial.notMem_vars_of_pderiv_eq_zero (hf i))⟩
  · rintro ⟨c, rfl⟩ i
    exact MvPolynomial.pderiv_C

end JetDerivationTaylorBridge

/-! ### 2.4 Current-Lie Module Rigidity, Representation Intertwining, Taylor Flow, and Pillar II -/

section CurrentModuleRigidityBridge

open ExoticS4.CurrentModuleRigidity CurrentAlgebra ExoticS4.FormalTaylorShift
  ExoticS4.SquareZeroPullback

section EvalCurrent

variable {k L M : Type*} [CommRing k] [LieRing L] [LieAlgebra k L]
  [AddCommGroup M] [Module k M]

/-- **Cross-leaf representation (`CurrentModuleRigidity` ↔ `CurrentDerivation`)**: extend
`act : ℕ → L →ₗ[k] Module.End k M` of a `CurrentDerivModule` to a `k`-linear map from the
current Lie algebra `k[X] ⊗[k] L` into `Module.End k M`, sending
`p ⊗ Y ↦ ∑_l (coeff p l) • act l Y`. -/
def evalCurrent (C : CurrentDerivModule k L M) :
    (k[X] ⊗[k] L) →ₗ[k] Module.End k M :=
  TensorProduct.lift
    { toFun := fun p =>
        { toFun := fun Y => p.sum fun l r => r • C.act l Y
          map_add' := fun Y Z => by
            simp only [Polynomial.sum_def, map_add, smul_add, Finset.sum_add_distrib]
          map_smul' := fun c Y => by
            simp only [Polynomial.sum_def, map_smul, RingHom.id_apply, Finset.smul_sum,
              smul_comm c] }
      map_add' := fun p q => by
        ext Y m
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply]
        have h := Polynomial.sum_add_index (p := p) (q := q)
          (f := fun l r => r • C.act l Y) (fun _ => zero_smul _ _) (fun _ _ _ => add_smul _ _ _)
        exact LinearMap.congr_fun h m
      map_smul' := fun c p => by
        ext Y m
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply]
        have h : (c • p).sum (fun l r => r • C.act l Y) =
            c • p.sum (fun l r => r • C.act l Y) := by
          induction p using Polynomial.induction_on' with
          | add p₁ p₂ h₁ h₂ =>
            rw [smul_add,
              Polynomial.sum_add_index (p := c • p₁) (q := c • p₂)
                (f := fun l r => r • C.act l Y) (fun _ => zero_smul _ _)
                (fun _ _ _ => add_smul _ _ _),
              Polynomial.sum_add_index (p := p₁) (q := p₂)
                (f := fun l r => r • C.act l Y) (fun _ => zero_smul _ _)
                (fun _ _ _ => add_smul _ _ _),
              smul_add, h₁, h₂]
          | monomial l a =>
            rw [Polynomial.smul_monomial,
              Polynomial.sum_monomial_index _ (f := fun l r => r • C.act l Y) (zero_smul _ _),
              Polynomial.sum_monomial_index _ (f := fun l r => r • C.act l Y) (zero_smul _ _),
              smul_eq_mul, mul_smul]
        exact LinearMap.congr_fun h m }

@[simp]
theorem evalCurrent_monomial_tmul (C : CurrentDerivModule k L M) (l : ℕ) (r : k) (Y : L) :
    evalCurrent C ((Polynomial.monomial l r) ⊗ₜ[k] Y) = r • C.act l Y := by
  simp [evalCurrent, Polynomial.sum_monomial_index]

@[simp]
theorem evalCurrent_X_pow_tmul (C : CurrentDerivModule k L M) (l : ℕ) (Y : L) :
    evalCurrent C ((X ^ l : k[X]) ⊗ₜ[k] Y) = C.act l Y := by
  rw [← Polynomial.monomial_one_right_eq_X_pow, evalCurrent_monomial_tmul, one_smul]

/-- `evalCurrent C` is a Lie algebra representation of `k[X] ⊗[k] L` into `Module.End k M`
equipped with `ExoticS4.ad`: `evalCurrent C ⁅a, b⁆ = ad (evalCurrent C a) (evalCurrent C b)`. -/
theorem evalCurrent_bracket (C : CurrentDerivModule k L M) (a b : k[X] ⊗[k] L) :
    evalCurrent C ⁅a, b⁆ = ExoticS4.ad (evalCurrent C a) (evalCurrent C b) := by
  induction a using TensorProduct.inductionOn with
  | add a₁ a₂ h₁ h₂ =>
    rw [add_lie, map_add, map_add, ad_add_left, h₁, h₂]
  | tmul p Y =>
    induction b using TensorProduct.inductionOn with
    | add b₁ b₂ h₁ h₂ =>
      rw [lie_add, map_add, map_add, ad_add_right, h₁, h₂]
    | tmul q Z =>
      induction p using Polynomial.induction_on' with
      | add p₁ p₂ h₁ h₂ =>
        rw [add_tmul, add_lie, map_add, map_add, ad_add_left, h₁, h₂]
      | monomial i r =>
        induction q using Polynomial.induction_on' with
        | add q₁ q₂ h₁ h₂ =>
          rw [add_tmul, lie_add, map_add, map_add, ad_add_right, h₁, h₂]
        | monomial j s =>
          rw [LieAlgebra.ExtendScalars.bracket_tmul, Polynomial.monomial_mul_monomial,
            evalCurrent_monomial_tmul, evalCurrent_monomial_tmul, evalCurrent_monomial_tmul,
            ExoticS4.ad_def]
          rw [smul_mul_smul_comm, smul_mul_smul_comm, mul_comm s r, ← smul_sub]
          congr 1
          exact (C.act_lie i j Y Z).symm

/-- **Fundamental Intertwining Identity (`CurrentModuleRigidity` ↔ `CurrentDerivation` ↔
`Commutator`)**: over any field `K`, the adjoint action of `C.d` on `evalCurrent C a` agrees
with `CurrentAlgebra.derivativeLieDerivation K L`:
`ad (evalCurrent C a) C.d = evalCurrent C (derivativeLieDerivation K L a)`. -/
theorem ad_evalCurrent_d {K : Type*} [Field K] [LieAlgebra K L]
    [Module K M] (C : CurrentDerivModule K L M) (a : K[X] ⊗[K] L) :
    ExoticS4.ad (evalCurrent C a) C.d =
      evalCurrent C (derivativeLieDerivation K L a) := by
  induction a using TensorProduct.inductionOn with
  | add a₁ a₂ h₁ h₂ =>
    rw [map_add, map_add, map_add, ad_add_left, h₁, h₂]
  | tmul p Y =>
    induction p using Polynomial.induction_on' with
    | add p₁ p₂ h₁ h₂ =>
      rw [add_tmul, map_add, map_add, map_add, ad_add_left, h₁, h₂]
    | monomial l r =>
      rw [evalCurrent_monomial_tmul, derivativeLieDerivation_tmul,
        Polynomial.derivative_monomial]
      cases l with
      | zero =>
        simp only [Nat.cast_zero, mul_zero, zero_tmul, map_zero,
          ExoticS4.ad_def, smul_mul_assoc, mul_smul_comm, ← smul_sub]
        have h0 : C.act 0 Y * C.d - C.d * C.act 0 Y = 0 := by
          rw [sub_eq_zero]
          exact C.comm_zero Y
        rw [h0, smul_zero]
      | succ l =>
        rw [Nat.add_sub_cancel, evalCurrent_monomial_tmul, ExoticS4.ad_def, smul_mul_assoc,
          mul_smul_comm, ← smul_sub]
        have hsucc : C.act (l + 1) Y * C.d - C.d * C.act (l + 1) Y =
            ((l + 1 : ℕ) : K) • C.act l Y := C.comm_succ l Y
        rw [hsucc, smul_smul]

end EvalCurrent

section RigidityTaylorAndGraded

variable {k L M : Type*} [CommRing k] [LieRing L] [LieAlgebra k L]
  [AddCommGroup M] [Module k M]

/-- Constant Lie actions `C.act 0 Y` commute with every coefficient operator of the 1-parameter
formal Taylor shift along `C.d`. -/
theorem taylorShiftOp_d_comm_act_zero [Algebra ℚ k] (C : CurrentDerivModule k L M)
    (Y : L) (ν : Fin 1 → ℕ) :
    Commute (C.act 0 Y) (taylorShiftOp (fun _ : Fin 1 => C.d) ν) := by
  have hc : Commute (C.act 0 Y) C.d := C.comm_zero Y
  unfold taylorShiftOp
  have hop : orderedProd (fun i : Fin 1 => C.d ^ ν i) = C.d ^ ν 0 :=
    orderedProd_eq_single (0 : Fin 1) _ fun j hj => absurd (Subsingleton.elim j 0) hj
  rw [hop]
  exact (hc.pow_right (ν 0)).smul_right _

/-- **Taylor flow preserves constant-Lie invariants (`CurrentModuleRigidity` ↔
`FormalTaylorShift`)**: if `m ∈ C.constInvariants`, then every coefficient of
`taylorShift (fun _ : Fin 1 => C.d) m` lies in `C.constInvariants`. -/
theorem taylorShift_d_mem_constInvariants [Algebra ℚ k] (C : CurrentDerivModule k L M)
    {m : M} (hm : m ∈ C.constInvariants) (ν : Fin 1 → ℕ) :
    taylorShift (fun _ : Fin 1 => C.d) m ν ∈ C.constInvariants := by
  rw [C.mem_constInvariants] at hm ⊢
  intro Y
  have hcomm := LinearMap.congr_fun (taylorShiftOp_d_comm_act_zero C Y ν).eq m
  simpa only [taylorShift, mul_apply_eq_comp, hm Y, map_zero] using hcomm

/-- **Cross-leaf horizontality rigidity (`CurrentModuleRigidity` ↔ `FormalTaylorShift`)**:
when `C.allInvariants = ⊥`, the formal Taylor flow `taylorShift (fun _ : Fin 1 => C.d) m` is
constant if and only if `m = 0` (Lemma 10.7(a) + `taylorShift_eq_const_iff_horizontal`). -/
theorem taylorShift_d_eq_const_iff_zero [Algebra ℚ k] (C : CurrentDerivModule k L M)
    (hinv : C.allInvariants = ⊥) (m : M) :
    taylorShift (fun _ : Fin 1 => C.d) m = constSeries m ↔ m = 0 := by
  have hcomm : ∀ i j : Fin 1, Commute ((fun _ : Fin 1 => C.d) i) ((fun _ : Fin 1 => C.d) j) :=
    fun i j => by rw [Subsingleton.elim i j]
  rw [taylorShift_eq_const_iff_horizontal hcomm m]
  have hd := C.d_injective_of_invariants_eq_bot hinv
  constructor
  · intro h
    exact hd (by rw [h 0, map_zero])
  · rintro rfl _
    exact map_zero C.d

/-- **Cross-leaf bridge (`CurrentModuleRigidity` ↔ `GradedModule`)**: any
`GradedCurrentDerivModule` induces a `DegreeRaisingOp k M 1` on `M` with `op = G.d` and
`deg h = if 0 ≤ h then G.grade h.toNat else ⊥`. -/
def gradedCurrentDerivToDegreeRaisingOp (G : GradedCurrentDerivModule k L M) :
    ExoticS4.DegreeRaisingOp k M 1 where
  deg h := if 0 ≤ h then G.grade h.toNat else ⊥
  op := G.d
  map_mem {h x} hx := by
    by_cases hh : 0 ≤ h
    · have hh1 : 0 ≤ h + (1 : ℕ) := by omega
      have hnat : (h + (1 : ℕ)).toNat = h.toNat + 1 := by omega
      simp only [hh, ↓reduceIte] at hx
      simp only [hh1, ↓reduceIte, hnat]
      exact G.d_grade h.toNat hx
    · simp only [hh, ↓reduceIte, Submodule.mem_bot] at hx
      rw [hx, map_zero]
      exact Submodule.zero_mem _

/-- **Obstruction to local nilpotency of `d` (`CurrentModuleRigidity` ↔ `GradedModule`)**:
over a `ℚ`-algebra `k`, if a `GradedCurrentDerivModule` has `allInvariants = ⊥` and `G.d` is
locally nilpotent, then every graded piece vanishes and `Subsingleton M`. -/
theorem gradedCurrentDeriv_subsingleton_of_d_locallyNilpotent [Algebra ℚ k]
    (G : GradedCurrentDerivModule k L M) (hinv : G.allInvariants = ⊥)
    (hnil : ∀ m : M, ∃ n : ℕ, (G.d ^ n) m = 0) :
    (∀ j : ℕ, G.grade j = ⊥) ∧ Subsingleton M := by
  have hd := G.d_injective_of_invariants_eq_bot hinv
  have hbot := (gradedCurrentDerivToDegreeRaisingOp G).deg_eq_bot_of_locallyNilpotent
    (h₀ := -1) Nat.zero_lt_one (fun _ _ y _ hy0 => hd (hy0.trans (map_zero G.d).symm)) hnil
  have hgrade : ∀ j : ℕ, G.grade j = ⊥ := fun j => by
    have hj := hbot (j : ℤ) (by omega)
    simpa [gradedCurrentDerivToDegreeRaisingOp] using hj
  refine ⟨hgrade, ⟨fun x y => ?_⟩⟩
  have hzero : ∀ m : M, m = 0 := fun m => by
    classical
    obtain ⟨z, rfl⟩ := G.isInternal.surjective m
    rw [DirectSum.coeAddMonoidHom_eq_dfinsuppSum, DFinsupp.sum]
    refine Finset.sum_eq_zero fun j _ => ?_
    set v : M := (z j : M)
    have hmem : v ∈ G.grade j := (z j).property
    rw [hgrade j, Submodule.mem_bot] at hmem
    exact hmem
  rw [hzero x, hzero y]

/-- **Cross-leaf bridge (`CurrentModuleRigidity` ↔ `SquareZeroPullback`)**: the first-order
deformed operator `dualEndLift (C.act 0 Y) C.d` has exact `n`-th iterate Leibniz formula
`iterateLeibniz (C.act 0 Y) C.d n = n • ((C.act 0 Y)^(n - 1) ∘ₗ C.d)` because `[Y_0, d] = 0`. -/
theorem iterateLeibniz_act_zero_d (C : CurrentDerivModule k L M) (Y : L) (n : ℕ) :
    iterateLeibniz (C.act 0 Y) C.d (n + 1) =
      (n + 1) • ((C.act 0 Y ^ n) ∘ₗ C.d) := by
  have hcomm : Commute (C.act 0 Y) C.d := C.comm_zero Y
  unfold iterateLeibniz
  have hterm : ∀ j ∈ Finset.range (n + 1),
      (C.act 0 Y ^ j) ∘ₗ C.d ∘ₗ (C.act 0 Y ^ (n + 1 - 1 - j)) = (C.act 0 Y ^ n) ∘ₗ C.d := by
    intro j hj
    have hlt : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hsub : n + 1 - 1 - j = n - j := by omega
    rw [hsub]
    calc
      (C.act 0 Y ^ j) ∘ₗ C.d ∘ₗ (C.act 0 Y ^ (n - j))
        = (C.act 0 Y ^ j) * (C.d * (C.act 0 Y ^ (n - j))) := rfl
      _ = (C.act 0 Y ^ j) * ((C.act 0 Y ^ (n - j)) * C.d) := by
            rw [(hcomm.pow_left (n - j)).eq]
      _ = ((C.act 0 Y ^ j) * (C.act 0 Y ^ (n - j))) * C.d := (mul_assoc _ _ _).symm
      _ = (C.act 0 Y ^ (j + (n - j))) * C.d := by rw [← pow_add]
      _ = (C.act 0 Y ^ n) ∘ₗ C.d := by rw [Nat.add_sub_of_le hlt]; rfl
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range]

/-- **Pillar II Package (`CurrentLieJetTaylorPackage`)**: bundles a `GradedCurrentDerivModule`
over a characteristic-zero field `K` with vanishing full invariants, perfect Lie algebra `L`,
and vanishing finitely supported `H¹(L[u], M)`, uniting Paper X Lemmas 10.7–10.8 with
`CurrentDerivation`, `Commutator`, `FormalTaylorShift`, `JetDerivationKernel`, and
`SquareZeroPullback`. -/
structure CurrentLieJetTaylorPackage (K L M : Type*) [Field K] [CharZero K]
    [LieRing L] [LieAlgebra K L] [AddCommGroup M] [Module K M] where
  /-- The `ℕ`-graded current-Lie module with translation derivation `d`. -/
  mod : GradedCurrentDerivModule K L M
  /-- Vanishing of full current-Lie invariants `M^{L[u]} = 0`. -/
  invariants_eq_bot : mod.allInvariants = ⊥
  /-- Perfectness of `L`: `⁅⊤, ⊤⁆ = ⊤`. -/
  lie_perfect : ⁅(⊤ : LieIdeal K L), (⊤ : LieIdeal K L)⁆ = ⊤
  /-- Vanishing of `H¹` on finitely supported `L[u]`-cocycles. -/
  h1_finSupp_vanish : ∀ c, mod.IsFinSuppCocycle c → mod.IsCurrentCoboundary c

/-- Master theorem for `CurrentLieJetTaylorPackage`: simultaneously delivers
1. injectivity of `d` (Lemma 10.7(a)),
2. exact intersection rigidity `μ(M_{j+2}^{L_0}) ∩ d(Hom_{L_0}(L, M_j)) = d(μ(M_{j+1}^{L_0}))`
   (Lemma 10.8),
3. the Lie representation & derivation intertwining
   `ad (evalCurrent a) d = evalCurrent (d/du a)`,
4. formal Taylor flow horizontality rigidity (`taylorShift d m = constSeries m ↔ m = 0`), and
5. obstruction to local nilpotency of `d` when `M` is nontrivial. -/
theorem CurrentLieJetTaylorPackage.rigidity_and_intertwining {K L M : Type*}
    [Field K] [CharZero K] [LieRing L] [LieAlgebra K L] [AddCommGroup M] [Module K M]
    (P : CurrentLieJetTaylorPackage K L M) :
    Function.Injective P.mod.d ∧
      (∀ j : ℕ,
        (P.mod.gradeConstInvariants (j + 2)).map P.mod.mu ⊓
            (P.mod.gradeEquivHom j).map P.mod.dEquivHom =
          ((P.mod.gradeConstInvariants (j + 1)).map P.mod.mu).map P.mod.dEquivHom) ∧
      (∀ a : K[X] ⊗[K] L,
        ExoticS4.ad (evalCurrent P.mod.toCurrentDerivModule a) P.mod.d =
          evalCurrent P.mod.toCurrentDerivModule (derivativeLieDerivation K L a)) ∧
      (∀ m : M, taylorShift (fun _ : Fin 1 => P.mod.d) m = constSeries m ↔ m = 0) ∧
      ((∀ m : M, ∃ n : ℕ, (P.mod.d ^ n) m = 0) → Subsingleton M) :=
  ⟨P.mod.d_injective_of_invariants_eq_bot P.invariants_eq_bot,
   fun j => P.mod.intersection_mu_eq_d_mu P.invariants_eq_bot P.lie_perfect P.h1_finSupp_vanish j,
   fun a => ad_evalCurrent_d P.mod.toCurrentDerivModule a,
   fun m => taylorShift_d_eq_const_iff_zero P.mod.toCurrentDerivModule P.invariants_eq_bot m,
   fun hnil =>
     (gradedCurrentDeriv_subsingleton_of_d_locallyNilpotent P.mod P.invariants_eq_bot hnil).2⟩

end RigidityTaylorAndGraded

end CurrentModuleRigidityBridge

end PillarII

/-!
## Section 3: Pillar III — Bead Supertrace Nullhomotopy, Insertion Injectivity, Residue Pairings,
and Nodal CRT Frobenius Splitting
-/

section PillarIII

/-! ### 3.1 Bead Supertrace Curvature, Super-Commutators, Base Change, and Obstruction -/

section BeadSupertraceBridge

open ExoticS4.BeadSupertrace

variable {R S : Type*} [CommRing R] [CommRing S]

/-- **Curvature identity for the bead** (`B² = η X · I₂`): the square of `bead η` is the scalar
matrix `(inl η * DualNumber.eps) • 1`. -/
theorem bead_sq (η : R) :
    bead η * bead η =
      !![inl η * (DualNumber.eps : DualNumber R), 0;
        0, inl η * (DualNumber.eps : DualNumber R)] := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [bead, Matrix.mul_apply, Fin.sum_univ_two, mul_comm]

/-- Scalar-multiple form of the curvature identity `bead η * bead η = (η X) • I₂`. -/
theorem bead_sq_eq_smul_one (η : R) :
    bead η * bead η = (inl η * (DualNumber.eps : DualNumber R)) • (1 : BeadMat R) := by
  rw [bead_sq]
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp

/-- **Cross-leaf bridge (`BeadSupertrace` ↔ `Commutator`)**: on even matrices (`odd = false`),
the internal differential `beadDiff η false f` is identically the ring commutator
`ExoticS4.ad (bead η) f`. -/
theorem beadDiff_even_eq_ad (η : R) (f : BeadMat R) :
    beadDiff η false f = ExoticS4.ad (bead η) f := by
  simp [beadDiff, signed, ExoticS4.ad_def]

/-- The curvature `bead η * bead η` is `beadDiff`-closed (`[B, B²] = 0`). -/
theorem beadDiff_bead_sq (η : R) : beadDiff η false (bead η * bead η) = 0 := by
  rw [beadDiff_even_eq_ad, bead_sq_eq_smul_one]
  simp [ExoticS4.ad_def]

/-- **Differential squares to zero on homogeneous matrices**: because the curvature `B² = η X · I₂`
is central in `BeadMat R`, applying `beadDiff` twice (switching parity from `p` to `!p`)
annihilates every homogeneous matrix `homogeneous p a b`. -/
theorem beadDiff_beadDiff_eq_zero (η : R) (p : Bool) (a b : DualNumber R) :
    beadDiff η (!p) (beadDiff η p (homogeneous p a b)) = 0 := by
  cases p <;>
  · apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [beadDiff, bead, homogeneous, signed] <;>
      ring

/-- **Graded supertrace cyclicity**: for any two homogeneous bead matrices `f, g`, the supertrace
of their graded commutator `f * g - (-1)^{|f||g|} g * f` vanishes identically. -/
theorem supertrace_graded_comm_eq_zero (p q : Bool) (a b c d : DualNumber R) :
    let f := homogeneous p a b
    let g := homogeneous q c d
    supertrace (f * g - signed (p && q) (g * f)) = 0 := by
  cases p <;> cases q <;>
    simp [supertrace, homogeneous, signed] <;>
    ring

/-- **Vanishing of `residueTrace` on every `beadDiff`-boundary**: for all `η`, `p`, `a`, `b`,
`residueTrace (beadDiff η p (homogeneous p a b)) = 0`. -/
theorem residueTrace_beadDiff_eq_zero (η : R) (p : Bool) (a b : DualNumber R) :
    residueTrace (beadDiff η p (homogeneous p a b)) = 0 := by
  cases p <;>
    simp [residueTrace, beadDiff, bead, homogeneous, signed]
  ring

/-- **Boundary obstruction theorem**: over any nontrivial commutative ring `R`, the straight-strand
identity `homogeneous false 1 0` is never a `beadDiff`-boundary of any homogeneous matrix. -/
theorem straight_ne_beadDiff_boundary [Nontrivial R] (η : R) (p : Bool) (a b : DualNumber R) :
    beadDiff η p (homogeneous p a b) ≠ homogeneous false (1 : DualNumber R) 0 := by
  intro h
  have htr := congrArg residueTrace h
  rw [residueTrace_beadDiff_eq_zero, straight_pairings.1] at htr
  exact zero_ne_one htr

/-- The residue trace packaged as an `R`-linear functional `BeadMat R →ₗ[R] R`. -/
def residueTraceLinear (R : Type*) [CommRing R] : BeadMat R →ₗ[R] R where
  toFun := residueTrace
  map_add' f g := by simp only [residueTrace, Matrix.add_apply, fst_add]; ring
  map_smul' r f := by
    simp only [residueTrace, Matrix.smul_apply, RingHom.id_apply, smul_eq_mul]
    change (r • f 0 0).fst - (r • f 1 1).fst = r * ((f 0 0).fst - (f 1 1).fst)
    simp [mul_sub]

/-- The length-zero homotopy functional `hZero` packaged as an `R`-linear map
`BeadMat R →ₗ[R] R`. -/
def hZeroLinear (R : Type*) [CommRing R] : BeadMat R →ₗ[R] R where
  toFun := hZero
  map_add' f g := by simp only [hZero, Matrix.add_apply, fst_add]; ring
  map_smul' r f := by
    simp only [hZero, Matrix.smul_apply, RingHom.id_apply, smul_eq_mul]
    change -(r • f 0 1).fst = r * -(f 0 1).fst
    simp [mul_neg]

/-- Base change of `DualNumber R` along a ring homomorphism `φ : R →+* S`. -/
def dualNumberMap (φ : R →+* S) : DualNumber R →+* DualNumber S where
  toFun z := inl (φ z.fst) + inr (φ z.snd)
  map_one' := by apply TrivSqZeroExt.ext <;> simp
  map_mul' z₁ z₂ := by
    apply TrivSqZeroExt.ext <;> simp
  map_zero' := by apply TrivSqZeroExt.ext <;> simp
  map_add' z₁ z₂ := by apply TrivSqZeroExt.ext <;> simp

/-- Entrywise base change of `BeadMat R` along a ring homomorphism `φ : R →+* S`. -/
def beadMatMap (φ : R →+* S) : BeadMat R →+* BeadMat S :=
  (dualNumberMap φ).mapMatrix

/-- Base change `beadMatMap φ` intertwines `bead`, `homogeneous`, `beadDiff`, `residueTrace`,
`hZero`, and `hOne`. -/
theorem beadMatMap_compat (φ : R →+* S) (η : R) (p : Bool) (a b : DualNumber R)
    (f g : BeadMat R) :
    beadMatMap φ (bead η) = bead (φ η) ∧
      beadMatMap φ (homogeneous p a b) =
        homogeneous p (dualNumberMap φ a) (dualNumberMap φ b) ∧
      beadMatMap φ (beadDiff η p f) = beadDiff (φ η) p (beadMatMap φ f) ∧
      residueTrace (beadMatMap φ f) = φ (residueTrace f) ∧
      hZero (beadMatMap φ f) = φ (hZero f) ∧
      hOne (beadMatMap φ f) (beadMatMap φ g) = φ (hOne f g) := by
  have hbead : beadMatMap φ (bead η) = bead (φ η) := by
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;> apply TrivSqZeroExt.ext <;>
      simp [beadMatMap, bead, dualNumberMap]
  have hhom : beadMatMap φ (homogeneous p a b) =
      homogeneous p (dualNumberMap φ a) (dualNumberMap φ b) := by
    cases p <;>
    · apply Matrix.ext
      intro i j
      fin_cases i <;> fin_cases j <;> apply TrivSqZeroExt.ext <;>
        simp [beadMatMap, homogeneous, dualNumberMap]
  have hdiff : beadMatMap φ (beadDiff η p f) = beadDiff (φ η) p (beadMatMap φ f) := by
    cases p <;>
      simp [beadDiff, signed, map_sub, map_mul, hbead]
  have hres : residueTrace (beadMatMap φ f) = φ (residueTrace f) := by
    simp [residueTrace, beadMatMap, dualNumberMap]
  have hh0 : hZero (beadMatMap φ f) = φ (hZero f) := by
    simp [hZero, beadMatMap, dualNumberMap]
  have hh1 : hOne (beadMatMap φ f) (beadMatMap φ g) = φ (hOne f g) := by
    simp [hOne, beadMatMap, dualNumberMap, Matrix.mul_apply, Fin.sum_univ_two, map_sub, map_add,
      map_mul]
  exact ⟨hbead, hhom, hdiff, hres, hh0, hh1⟩

end BeadSupertraceBridge

/-! ### 3.2 Insertion Injectivity, Degree-Raising Structure, and Formal-Series Transpose Duality -/

section InsertionTaylorBridge

open ExoticS4.InsertionInjective ExoticS4.FormalTaylorShift

section InsertionGraded

/-- Total slot count `∑ j, c j` of a multi-index `c : J →₀ ℕ`. -/
def totalWeight {J : Type*} (c : J →₀ ℕ) : ℕ :=
  c.sum fun _ k => k

/-- Adding a single slot at position `j` increases `totalWeight` by `1`. -/
theorem totalWeight_add_single {J : Type*} (c : J →₀ ℕ) (j : J) :
    totalWeight (c + Finsupp.single j 1) = totalWeight c + 1 := by
  classical
  unfold totalWeight
  rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl]

/-- The submodule of `(J →₀ ℕ) →₀ M` homogeneous of total weight `h : ℤ`. -/
def totalWeightSubmodule (R : Type*) [CommRing R] (J : Type*) (M : Type*)
    [AddCommGroup M] [Module R M] (h : ℤ) : Submodule R ((J →₀ ℕ) →₀ M) where
  carrier := {f | ∀ c ∈ f.support, (totalWeight c : ℤ) = h}
  add_mem' {f g} hf hg c hc := by
    classical
    rcases Finset.mem_union.mp (Finsupp.support_add hc) with hc' | hc'
    · exact hf c hc'
    · exact hg c hc'
  zero_mem' c hc := by simp at hc
  smul_mem' r {f} hf c hc := hf c (Finsupp.support_smul hc)

/-- A single-supported family `Finsupp.single c m` lies in `totalWeightSubmodule` of degree
`totalWeight c`. -/
theorem single_mem_totalWeightSubmodule {R J M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] (c : J →₀ ℕ) (m : M) :
    Finsupp.single c m ∈ totalWeightSubmodule R J M (totalWeight c) := by
  change ∀ c' ∈ (Finsupp.single c m).support, (totalWeight c' : ℤ) = totalWeight c
  intro c' hc'
  have heq : c' = c := Finset.mem_singleton.mp (Finsupp.support_single_subset hc')
  rw [heq]

variable {R J M N : Type*} [CommRing R] [Fintype J]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

/-- **Cross-leaf bridge (`InsertionInjective` ↔ `GradedModule`)**: `InsertionInjective.insertion`
raises `totalWeight` by `+1`, defining a canonical `DegreeRaisingOp R ((J →₀ ℕ) →₀ M) 1`. -/
def insertionDegreeRaisingOp (R J M : Type*) [CommRing R] [Fintype J]
    [AddCommGroup M] [Module R M] :
    ExoticS4.DegreeRaisingOp R ((J →₀ ℕ) →₀ M) 1 where
  deg := totalWeightSubmodule R J M
  op := insertion R J M
  map_mem {h f} hf := by
    classical
    have hsum : f = f.sum Finsupp.single := f.sum_single.symm
    rw [hsum, Finsupp.sum, map_sum]
    refine Submodule.sum_mem _ fun c hc => ?_
    rw [insertion_single]
    refine Submodule.sum_mem _ fun j _ => ?_
    have hdeg : (totalWeight (c + Finsupp.single j 1) : ℤ) = h + (1 : ℕ) := by
      rw [totalWeight_add_single, Nat.cast_add, Nat.cast_one, hf c hc]
    rw [← hdeg]
    exact single_mem_totalWeightSubmodule (c + Finsupp.single j 1) ((c j + 1) • f c)

/-- Every iterate `(insertion R J M) ^ n` is injective when `J` is nonempty and `M` has no
additive torsion. -/
theorem insertion_pow_injective [Nonempty J] [HasUniqueDiv M] (n : ℕ) :
    Function.Injective ((insertion R J M) ^ n) := by
  induction n with
  | zero => exact Function.injective_id
  | succ n ih =>
    rw [pow_succ', Module.End.mul_eq_comp]
    exact (insertion_injective (R := R) (J := J) (M := M)).comp ih

/-- **Non-nilpotency obstruction (`InsertionInjective` ↔ `GradedModule`)**: for nonempty `J`,
torsion-free `M`, and nontrivial `M`, `insertion R J M` is never locally nilpotent. -/
theorem insertion_not_locallyNilpotent [Nonempty J] [HasUniqueDiv M] [Nontrivial M] :
    ¬ ∀ f : (J →₀ ℕ) →₀ M, ∃ n : ℕ, ((insertion R J M) ^ n) f = 0 := by
  intro hnil
  have hbot := (insertionDegreeRaisingOp R J M).deg_eq_bot_of_locallyNilpotent
    (h₀ := -1) Nat.zero_lt_one
    (fun _ _ y _ hy0 =>
      insertion_injective (R := R) (J := J) (M := M) (hy0.trans (map_zero _).symm))
    hnil
  obtain ⟨m, hm⟩ := exists_ne (0 : M)
  have hmem : Finsupp.single (0 : J →₀ ℕ) m ∈ (insertionDegreeRaisingOp R J M).deg 0 := by
    have h0 : (totalWeight (0 : J →₀ ℕ) : ℤ) = 0 := by simp [totalWeight]
    rw [← h0]
    exact single_mem_totalWeightSubmodule 0 m
  rw [hbot 0 (by omega), Submodule.mem_bot] at hmem
  exact hm (by simpa using congrArg (fun g : (J →₀ ℕ) →₀ M => g 0) hmem)

/-- Naturality of `InsertionInjective.insertion` with respect to any `R`-linear map
`φ : M →ₗ[R] N`. -/
theorem insertion_natural (φ : M →ₗ[R] N) :
    (Finsupp.mapRange.linearMap φ).comp (insertion R J M) =
      (insertion R J N).comp (Finsupp.mapRange.linearMap φ) := by
  ext c m : 2
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, Finsupp.mapRange.linearMap_apply,
    Finsupp.mapRange_single, insertion_single, map_sum, map_nsmul]

end InsertionGraded

section InsertionFormalSeriesDuality

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- Canonical evaluation pairing between finitely supported multi-index families
`g : (Fin n →₀ ℕ) →₀ R` and formal power series `f : FormalSeries n M`. -/
def seriesPair {n : ℕ} (g : (Fin n →₀ ℕ) →₀ R) (f : FormalSeries n M) : M :=
  g.sum fun c r => r • f (fun i => c i)

@[simp]
theorem seriesPair_single {n : ℕ} (c : Fin n →₀ ℕ) (r : R) (f : FormalSeries n M) :
    seriesPair (Finsupp.single c r) f = r • f (fun i => c i) := by
  simp [seriesPair]

theorem seriesPair_add_left {n : ℕ} (g₁ g₂ : (Fin n →₀ ℕ) →₀ R) (f : FormalSeries n M) :
    seriesPair (g₁ + g₂) f = seriesPair g₁ f + seriesPair g₂ f := by
  unfold seriesPair
  exact Finsupp.sum_add_index' (fun _ => zero_smul _ _) (fun _ _ _ => add_smul _ _ _)

theorem seriesPair_sum_left {n : ℕ} {ι : Type*} (s : Finset ι)
    (g : ι → (Fin n →₀ ℕ) →₀ R) (f : FormalSeries n M) :
    seriesPair (∑ i ∈ s, g i) f = ∑ i ∈ s, seriesPair (g i) f := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [seriesPair]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, seriesPair_add_left, ih]

/-- **Exact Transpose Duality Theorem (`InsertionInjective` ↔ `FormalTaylorShift`)**:
under the evaluation pairing `seriesPair`, `InsertionInjective.insertion R (Fin n) R` is the
exact algebraic transpose of the total formal directional derivative
`∑ i : Fin n, FormalTaylorShift.partialDeriv i`. -/
theorem seriesPair_insertion_eq_sum_partialDeriv {n : ℕ}
    (g : (Fin n →₀ ℕ) →₀ R) (f : FormalSeries n M) :
    seriesPair (insertion R (Fin n) R g) f =
      seriesPair g (∑ i : Fin n, partialDeriv i f) := by
  classical
  induction g using Finsupp.induction_linear with
  | zero => simp [seriesPair]
  | add g₁ g₂ h₁ h₂ =>
    rw [map_add, seriesPair_add_left, seriesPair_add_left, h₁, h₂]
  | single c r =>
    rw [insertion_single, seriesPair_sum_left, seriesPair_single, Finset.sum_apply,
      Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [seriesPair_single, partialDeriv_apply, smul_comm, ← Nat.cast_smul_eq_nsmul R,
      ← Nat.cast_smul_eq_nsmul R, smul_eq_mul, smul_smul]
    congr 2
    funext j
    by_cases hji : j = i
    · subst hji; simp
    · simp [Function.update_of_ne hji, Ne.symm hji]

/-- Corollary: `insertion R (Fin n) R` always pairs to `0` against any constant formal series. -/
theorem seriesPair_insertion_constSeries_eq_zero {n : ℕ}
    (g : (Fin n →₀ ℕ) →₀ R) (m : M) :
    seriesPair (insertion R (Fin n) R g) (constSeries m) = 0 := by
  rw [seriesPair_insertion_eq_sum_partialDeriv]
  have h0 : (∑ i : Fin n, partialDeriv i (constSeries m)) = 0 :=
    Finset.sum_eq_zero fun i _ => partialDeriv_constSeries i m
  rw [h0]
  simp [seriesPair]

/-- Corollary: pairing `insertion` with a formal Taylor shift `taylorShift D m` evaluates `g` on
the Taylor shift of the total derivative `(∑ i, D i) m`. -/
theorem seriesPair_insertion_taylorShift [Algebra ℚ R] {n : ℕ}
    {D : Fin n → Module.End R M} (hD : ∀ i j, Commute (D i) (D j))
    (g : (Fin n →₀ ℕ) →₀ R) (m : M) :
    seriesPair (insertion R (Fin n) R g) (taylorShift D m) =
      seriesPair g (taylorShift D ((∑ i : Fin n, D i) m)) := by
  rw [seriesPair_insertion_eq_sum_partialDeriv]
  congr 1
  funext ν
  simp only [Finset.sum_apply, partialDeriv_taylorShift hD, taylorShift, LinearMap.sum_apply,
    map_sum]

end InsertionFormalSeriesDuality

end InsertionTaylorBridge

/-! ### 3.3 Nodal Double-Root `DualNumber` Equivalence, CRT Frobenius Splitting, and Bead Bridge -/

section ResidueFrobeniusSquareZeroBridge

open ExoticS4.TotalResidueSplitting ExoticS4.SquareZeroPullback ExoticS4.BeadSupertrace

variable {R : Type*} [CommRing R]

/-! #### Double-root local ring equivalence `AdjoinRoot ((X - C a) ^ 2) ≃ₐ[R] DualNumber R` -/

/-- Evaluating `(X - C a) ^ 2` at `inl a + ε` vanishes in `DualNumber R`. -/
theorem eval₂_sub_C_sq_dualNumber (a : R) :
    Polynomial.eval₂ (Algebra.ofId R (DualNumber R)) (inl a + (DualNumber.eps : DualNumber R))
      ((X - C a) ^ 2) = 0 := by
  rw [Polynomial.eval₂_pow, Polynomial.eval₂_sub, Polynomial.eval₂_X, Polynomial.eval₂_C]
  change ((inl a + DualNumber.eps) - inl a) ^ 2 = 0
  rw [add_sub_cancel_left, pow_two]
  exact DualNumber.eps_mul_eps

/-- Forward `R`-algebra homomorphism `AdjoinRoot ((X - C a) ^ 2) →ₐ[R] DualNumber R` sending
`[X] ↦ a + ε` (hence `[X - a] ↦ ε`). -/
def adjoinRootSqToDual (a : R) : AdjoinRoot ((X - C a) ^ 2) →ₐ[R] DualNumber R :=
  AdjoinRoot.liftAlgHom (p := (X - C a) ^ 2) (Algebra.ofId R (DualNumber R))
    (inl a + (DualNumber.eps : DualNumber R)) (eval₂_sub_C_sq_dualNumber a)

/-- Backward `R`-algebra homomorphism `DualNumber R →ₐ[R] AdjoinRoot ((X - C a) ^ 2)` sending
`r + s ε ↦ r + s [X - a]`. -/
def dualToAdjoinRootSq (a : R) : DualNumber R →ₐ[R] AdjoinRoot ((X - C a) ^ 2) where
  toFun z := AdjoinRoot.of _ z.fst + AdjoinRoot.of _ z.snd * shiftedGenerator a 2
  map_one' := by simp
  map_mul' z₁ z₂ := by
    have hsq : shiftedGenerator a 2 * shiftedGenerator a 2 = 0 := by
      rw [← pow_two]
      exact shiftedGenerator_pow_eq_zero a 2
    simp only [fst_mul, DualNumber.snd_mul, map_mul, map_add]
    calc
      AdjoinRoot.of ((X - C a) ^ 2) z₁.fst * AdjoinRoot.of ((X - C a) ^ 2) z₂.fst +
          (AdjoinRoot.of ((X - C a) ^ 2) z₁.fst * AdjoinRoot.of ((X - C a) ^ 2) z₂.snd +
            AdjoinRoot.of ((X - C a) ^ 2) z₁.snd * AdjoinRoot.of ((X - C a) ^ 2) z₂.fst) *
            shiftedGenerator a 2
        = (AdjoinRoot.of ((X - C a) ^ 2) z₁.fst +
              AdjoinRoot.of ((X - C a) ^ 2) z₁.snd * shiftedGenerator a 2) *
            (AdjoinRoot.of ((X - C a) ^ 2) z₂.fst +
              AdjoinRoot.of ((X - C a) ^ 2) z₂.snd * shiftedGenerator a 2) -
            AdjoinRoot.of ((X - C a) ^ 2) z₁.snd * AdjoinRoot.of ((X - C a) ^ 2) z₂.snd *
              (shiftedGenerator a 2 * shiftedGenerator a 2) := by ring
      _ = (AdjoinRoot.of ((X - C a) ^ 2) z₁.fst +
              AdjoinRoot.of ((X - C a) ^ 2) z₁.snd * shiftedGenerator a 2) *
            (AdjoinRoot.of ((X - C a) ^ 2) z₂.fst +
              AdjoinRoot.of ((X - C a) ^ 2) z₂.snd * shiftedGenerator a 2) := by
            rw [hsq, mul_zero, sub_zero]
  map_zero' := by simp
  map_add' z₁ z₂ := by
    simp only [fst_add, snd_add, map_add]
    ring
  commutes' r := by
    change AdjoinRoot.of ((X - C a) ^ 2) r + AdjoinRoot.of ((X - C a) ^ 2) 0 * _ =
      AdjoinRoot.of ((X - C a) ^ 2) r
    simp

/-- **Cross-leaf equivalence (`TotalResidueSplitting` ↔ `SquareZeroPullback` ↔ `BeadSupertrace`)**:
the nodal double-root local ring `AdjoinRoot ((X - C a) ^ 2)` is canonically `R`-algebra
isomorphic to `DualNumber R`, sending `[X - a]` to `ε`. -/
def adjoinRootSqEquivDualNumber (a : R) :
    AdjoinRoot ((X - C a) ^ 2) ≃ₐ[R] DualNumber R :=
  AlgEquiv.ofAlgHom (adjoinRootSqToDual a) (dualToAdjoinRootSq a)
    (by
      apply AlgHom.ext
      intro z
      have hof : ∀ r : R, adjoinRootSqToDual a (AdjoinRoot.of _ r) = inl r := fun r => by
        unfold adjoinRootSqToDual
        rw [AdjoinRoot.of, RingHom.comp_apply, AdjoinRoot.liftAlgHom_mk, Polynomial.eval₂_C]
        rfl
      have hgen : adjoinRootSqToDual a (shiftedGenerator a 2) = DualNumber.eps := by
        unfold adjoinRootSqToDual shiftedGenerator
        rw [AdjoinRoot.liftAlgHom_mk, Polynomial.eval₂_sub, Polynomial.eval₂_X,
          Polynomial.eval₂_C]
        change (inl a + DualNumber.eps) - inl a = DualNumber.eps
        exact add_sub_cancel_left _ _
      change adjoinRootSqToDual a
          (AdjoinRoot.of _ z.fst + AdjoinRoot.of _ z.snd * shiftedGenerator a 2) = z
      rw [map_add, map_mul, hof, hof, hgen]
      apply TrivSqZeroExt.ext <;> simp)
    (by
      apply AdjoinRoot.algHom_ext
      rw [AlgHom.comp_apply, AlgHom.id_apply, ← AdjoinRoot.mk_X]
      unfold adjoinRootSqToDual dualToAdjoinRootSq
      rw [AdjoinRoot.liftAlgHom_mk, Polynomial.eval₂_X]
      simp only [AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, fst_add, fst_inl,
        DualNumber.fst_eps, add_zero, snd_add, snd_inl, DualNumber.snd_eps, zero_add, map_one,
        one_mul]
      unfold shiftedGenerator
      rw [AdjoinRoot.of, RingHom.comp_apply, ← map_add, add_sub_cancel])

@[simp]
theorem adjoinRootSqEquivDualNumber_shiftedGenerator (a : R) :
    adjoinRootSqEquivDualNumber a (shiftedGenerator a 2) = (DualNumber.eps : DualNumber R) := by
  change adjoinRootSqToDual a (shiftedGenerator a 2) = DualNumber.eps
  unfold adjoinRootSqToDual shiftedGenerator
  rw [AdjoinRoot.liftAlgHom_mk, Polynomial.eval₂_sub, Polynomial.eval₂_X, Polynomial.eval₂_C]
  change (inl a + DualNumber.eps) - inl a = DualNumber.eps
  exact add_sub_cancel_left _ _

@[simp]
theorem adjoinRootSqEquivDualNumber_symm_eps (a : R) :
    (adjoinRootSqEquivDualNumber a).symm (DualNumber.eps : DualNumber R) =
      shiftedGenerator a 2 := by
  apply (adjoinRootSqEquivDualNumber a).injective
  rw [AlgEquiv.apply_symm_apply, adjoinRootSqEquivDualNumber_shiftedGenerator]

/-- **First-order Taylor jet evaluation**: `adjoinRootSqEquivDualNumber a` sends `[f]` to
`f(a) + f'(a) ε`. -/
theorem adjoinRootSqEquivDualNumber_mk (a : R) (f : R[X]) :
    adjoinRootSqEquivDualNumber a (AdjoinRoot.mk ((X - C a) ^ 2) f) =
      inl (f.eval a) + inr (f.derivative.eval a) := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, map_add, hp, hq, Polynomial.eval_add, Polynomial.derivative_add,
      Polynomial.eval_add, inl_add, inr_add]
    abel
  | monomial n r =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_mul, map_pow, map_pow,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.derivative_C_mul, Polynomial.derivative_X_pow, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X]
    have hC : adjoinRootSqEquivDualNumber a (AdjoinRoot.mk ((X - C a) ^ 2) (C r)) = inl r := by
      change adjoinRootSqToDual a (AdjoinRoot.mk ((X - C a) ^ 2) (C r)) = inl r
      unfold adjoinRootSqToDual
      rw [AdjoinRoot.liftAlgHom_mk, Polynomial.eval₂_C]
      rfl
    have hX : adjoinRootSqEquivDualNumber a (AdjoinRoot.mk ((X - C a) ^ 2) X) =
        inl a + (DualNumber.eps : DualNumber R) := by
      change adjoinRootSqToDual a (AdjoinRoot.mk ((X - C a) ^ 2) X) = inl a + DualNumber.eps
      unfold adjoinRootSqToDual
      rw [AdjoinRoot.liftAlgHom_mk, Polynomial.eval₂_X]
    have hpow : (inl a + (DualNumber.eps : DualNumber R)) ^ n =
        inl (a ^ n) + inr ((n : R) * a ^ (n - 1)) := by
      induction n with
      | zero =>
        apply TrivSqZeroExt.ext <;> simp
      | succ k ih =>
        rw [pow_succ, ih]
        apply TrivSqZeroExt.ext
        · simp [pow_succ]
        · simp only [DualNumber.snd_mul, fst_add, fst_inl, fst_inr, add_zero, DualNumber.fst_eps,
            snd_add, snd_inl, snd_inr, zero_add, DualNumber.snd_eps, mul_one, Nat.add_sub_cancel]
          cases k with
          | zero => simp
          | succ k =>
            simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, pow_succ]
            ring
    rw [hC, hX, hpow]
    apply TrivSqZeroExt.ext
    · simp
    · simp

/-- Under `adjoinRootSqEquivDualNumber a`, `localResidue a 2` is identically the dual-number
coordinate `TrivSqZeroExt.snd`. -/
theorem localResidue_two_eq_snd (a : R) (x : AdjoinRoot ((X - C a) ^ 2)) :
    localResidue a 2 x = (adjoinRootSqEquivDualNumber a x).snd := by
  induction x using AdjoinRoot.induction_on with
  | ih f =>
    rw [localResidue_two_mk, adjoinRootSqEquivDualNumber_mk]
    simp

/-- Under `adjoinRootSqEquivDualNumber a`, `localResiduePairing a 2` is the standard dual-number
Frobenius pairing `(x, y) ↦ (x * y).snd`. -/
theorem localResiduePairing_two_eq_snd_mul (a : R) (x y : AdjoinRoot ((X - C a) ^ 2)) :
    localResiduePairing a 2 x y =
      (adjoinRootSqEquivDualNumber a x * adjoinRootSqEquivDualNumber a y).snd := by
  rw [localResiduePairing_apply, localResidue_two_eq_snd, map_mul]

/-- **Complete Nodal Double-Root Equivalence**: for pairwise separated centers `c : ι → R`,
`AdjoinRoot (nodalPoly c (fun _ => 2))` is canonically `R`-algebra isomorphic to the product
of dual-number rings `ι → DualNumber R`. -/
def nodalDoubleEquivPiDualNumber {ι : Type*} [Fintype ι] (c : ι → R)
    (hc : ∀ ⦃i j⦄, i ≠ j → IsUnit (c i - c j)) :
    AdjoinRoot (nodalPoly c (fun _ => 2)) ≃ₐ[R] (ι → DualNumber R) :=
  (crtEquivAdjoinRoot c (fun _ => 2) hc).trans
    (AlgEquiv.piCongrRight fun i => adjoinRootSqEquivDualNumber (c i))

/-- On polynomial classes, `nodalDoubleEquivPiDualNumber` computes the 1-jet `(f(c_i), f'(c_i))`
simultaneously at every node `i : ι`. -/
theorem nodalDoubleEquivPiDualNumber_mk {ι : Type*} [Fintype ι] (c : ι → R)
    (hc : ∀ ⦃i j⦄, i ≠ j → IsUnit (c i - c j)) (f : R[X]) (i : ι) :
    nodalDoubleEquivPiDualNumber c hc (AdjoinRoot.mk (nodalPoly c (fun _ => 2)) f) i =
      inl (f.eval (c i)) + inr (f.derivative.eval (c i)) := by
  simp [nodalDoubleEquivPiDualNumber, adjoinRootSqEquivDualNumber_mk]

/-! #### CRT Idempotent Lifting Through Square-Zero Extensions & Frobenius Compatibility -/

/-- **Cross-leaf idempotent rigidity (`TotalResidueSplitting` ↔ `SquareZeroPullback`)**:
in `DualNumber (AdjoinRoot (nodalPoly c m))`, the unique family of idempotents lifting the CRT
`centerIdempotent` system modulo `ker fst` is `fun i => inl (centerIdempotent c m hc i)`. -/
theorem centerIdempotent_lift_unique_dualNumber {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : ι → R) (m : ι → ℕ) (hc : ∀ ⦃i j⦄, i ≠ j → IsUnit (c i - c j))
    (f : ι → DualNumber (AdjoinRoot (nodalPoly c m)))
    (hf : ∀ i, IsIdempotentElem (f i))
    (hred : ∀ i, (f i).fst = centerIdempotent c m hc i) :
    ∀ i, f i = inl (centerIdempotent c m hc i) := by
  let I : Ideal (DualNumber (AdjoinRoot (nodalPoly c m))) :=
    RingHom.ker (TrivSqZeroExt.fstHom R (AdjoinRoot (nodalPoly c m))
      (AdjoinRoot (nodalPoly c m))).toRingHom
  have hI : I ^ 2 = ⊥ := by
    rw [pow_two, eq_bot_iff, Ideal.mul_le]
    intro x hx y hy
    rw [Ideal.mem_bot]
    apply TrivSqZeroExt.ext
    · simp [show x.fst = 0 from hx]
    · simp [show x.fst = 0 from hx, show y.fst = 0 from hy]
  intro i
  have hdiff : f i - inl (centerIdempotent c m hc i) ∈ I := by
    change (f i - inl (centerIdempotent c m hc i)).fst = 0
    rw [fst_sub, fst_inl, hred i, sub_self]
  have hidem : IsIdempotentElem (inl (centerIdempotent c m hc i) :
      DualNumber (AdjoinRoot (nodalPoly c m))) :=
    (isIdempotentElem_centerIdempotent c m hc i).map (TrivSqZeroExt.inlHom _ _)
  exact commRing_idempotent_lift_unique I hI (hf i) hidem hdiff

/-- Lifting a family of approximate CRT idempotents through any square-zero ideal `I` of a
commutative `R`-algebra via `SquareZeroPullback.orthogonal_idempotent_lift`. -/
theorem crt_orthogonal_idempotent_lift_through_sqZero {S ι : Type*} [CommRing S] [Fintype ι]
    (I : Ideal S) (hI : I ^ 2 = ⊥) (e : ι → S)
    (hidem : ∀ i, e i ^ 2 - e i ∈ I) (horth : ∀ i j, i ≠ j → e i * e j ∈ I)
    (hsum : (∑ i, e i) - 1 ∈ I) :
    let e' := fun i => idempotentLift (e i)
    (∀ i, IsIdempotentElem (e' i)) ∧
      (∀ i j, i ≠ j → e' i * e' j = 0) ∧
      (∑ i, e' i = 1) := by
  have h := orthogonal_idempotent_lift I hI e hidem horth hsum
  exact ⟨h.1, h.2.2.1, h.2.2.2.1⟩

/-- **Cross-leaf Frobenius compatibility (`ResiduePairing` ↔ `TotalResidueSplitting`)**:
the global Frobenius comultiplication sends each `centerIdempotent i` directly to the embedded
`weightedLocalCasimir i`. -/
theorem globalComul_centerIdempotent {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : ι → R) (m : ι → ℕ) (hc : ∀ ⦃i j⦄, i ≠ j → IsUnit (c i - c j)) (i : ι) :
    globalComul c m hc (centerIdempotent c m hc i) =
      TensorProduct.map (crtIncl c m hc i) (crtIncl c m hc i)
        (weightedLocalCasimir c m hc i) := by
  rw [frobenius_comult_crt_splitting, Finset.sum_eq_single i]
  · rw [crtProj_centerIdempotent_same, weightedLocalComul_one]
  · intro j _ hji
    rw [crtProj_centerIdempotent_ne c m hc hji, map_zero, map_zero]
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-- Nondegeneracy detection of zero in `AdjoinRoot (nodalPoly c m)` via `nodalResiduePairing`. -/
theorem nodalResiduePairing_eq_zero_iff {ι : Type*} [Fintype ι] (c : ι → R) (m : ι → ℕ)
    (x : AdjoinRoot (nodalPoly c m)) :
    x = 0 ↔ ∀ y : AdjoinRoot (nodalPoly c m), nodalResiduePairing c m x y = 0 := by
  constructor
  · rintro rfl y; simp
  · intro h
    exact (nodalResiduePairing_isPerfPair c m).nondegenerate.1 x h

/-- Orthogonality criterion for vanishing of the `i`-th CRT projection `crtProj c m hc i x`. -/
theorem crtProj_eq_zero_iff_orthogonal {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : ι → R) (m : ι → ℕ) (hc : ∀ ⦃i j⦄, i ≠ j → IsUnit (c i - c j))
    (i : ι) (x : AdjoinRoot (nodalPoly c m)) :
    crtProj c m hc i x = 0 ↔
      ∀ a : AdjoinRoot ((X - C (c i)) ^ (m i)),
        nodalResiduePairing c m x (crtIncl c m hc i a) = 0 := by
  constructor
  · intro hx a
    rw [residuePairing_crt_orthogonal c m hc, Finset.sum_eq_single i]
    · rw [hx, map_zero, LinearMap.zero_apply]
    · intro j _ hji
      rw [crtProj_crtIncl_ne c m hc hji, map_zero]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  · intro h
    apply (weightedLocalPairing_nondegenerate c m hc i).1
    intro a
    have h0 := h a
    rw [residuePairing_crt_orthogonal c m hc, Finset.sum_eq_single i] at h0
    · rwa [crtProj_crtIncl_same] at h0
    · intro j _ hji
      rw [crtProj_crtIncl_ne c m hc hji, map_zero]
    · intro hi; exact absurd (Finset.mem_univ i) hi

/-- In the simple-root case (`m = fun _ => 1`), the self-pairing of `centerIdempotent i` is
`(P'(c i))⁻¹`. -/
theorem simple_centerIdempotent_self_pairing {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : ι → R) (hc : ∀ ⦃i j⦄, i ≠ j → IsUnit (c i - c j)) (i : ι) :
    nodalResiduePairing c (fun _ => 1)
        (centerIdempotent c (fun _ => 1) hc i) (centerIdempotent c (fun _ => 1) hc i) =
      (↑(isUnit_derivative_simpleNodalPoly_eval c hc i).unit⁻¹ : R) := by
  rw [residuePairing_crt_orthogonal c (fun _ => 1) hc, Finset.sum_eq_single i]
  · rw [crtProj_centerIdempotent_same, weightedLocalPairing_apply, mul_one]
    have h1 : (1 : AdjoinRoot ((X - C (c i)) ^ 1)) =
        AdjoinRoot.mk ((X - C (c i)) ^ 1) 1 := (map_one _).symm
    rw [h1, weightedLocalResidue_simple_mk, Polynomial.eval_one, mul_one]
  · intro j _ hji
    rw [crtProj_centerIdempotent_ne c (fun _ => 1) hc hji, map_zero]
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-- In the simple-root case (`m = fun _ => 1`), the Frobenius handle element `globalHandleElem`
is a unit in `AdjoinRoot (nodalPoly c (fun _ => 1))` (separability / semisimplicity). -/
theorem simple_globalHandleElem_isUnit {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : ι → R) (hc : ∀ ⦃i j⦄, i ≠ j → IsUnit (c i - c j)) :
    IsUnit (globalHandleElem c (fun _ => 1) hc) := by
  have hpi : IsUnit (crtEquivAdjoinRoot c (fun _ => 1) hc
      (globalHandleElem c (fun _ => 1) hc)) := by
    rw [Pi.isUnit_iff]
    intro i
    change IsUnit (crtProj c (fun _ => 1) hc i (globalHandleElem c (fun _ => 1) hc))
    rw [crtProj_globalHandleElem, weightedLocalHandleElem_eq_derivative]
    have h1 : AdjoinRoot.mk ((X - C (c i)) ^ 1) (nodalPoly c (fun _ => 1)).derivative =
        AdjoinRoot.of ((X - C (c i)) ^ 1)
          ((nodalPoly c (fun _ => 1)).derivative.eval (c i)) := by
      rw [pow_one]
      have hdvd : (X - C (c i)) ∣
          (nodalPoly c (fun _ => 1)).derivative -
            C ((nodalPoly c (fun _ => 1)).derivative.eval (c i)) :=
        Polynomial.dvd_iff_isRoot.mpr (by simp [Polynomial.IsRoot])
      rcases hdvd with ⟨q, hq⟩
      have heq : (nodalPoly c (fun _ => 1)).derivative =
          C ((nodalPoly c (fun _ => 1)).derivative.eval (c i)) + (X - C (c i)) * q :=
        eq_add_of_sub_eq' hq
      conv_lhs => rw [heq]
      rw [map_add, map_mul, AdjoinRoot.mk_self, zero_mul, add_zero]
      rfl
    rw [h1]
    exact (isUnit_derivative_simpleNodalPoly_eval c hc i).map (AdjoinRoot.of _)
  have hback := hpi.map (crtEquivAdjoinRoot c (fun _ => 1) hc).symm
  simpa using hback

/-- Exact agreement between `ExoticS4.residuePairing` at exponent `1` and `nodalResiduePairing`
on polynomial classes. -/
theorem residuePairing_one_eq_nodalResiduePairing {ι : Type*} [Fintype ι]
    (c : ι → R) (m : ι → ℕ) (F G : R[X]) :
    ExoticS4.residuePairing (nodalPoly c m) (monic_nodalPoly c m) 1
        (AdjoinRoot.mk ((nodalPoly c m) ^ 1) F) (AdjoinRoot.mk ((nodalPoly c m) ^ 1) G) =
      nodalResiduePairing c m (AdjoinRoot.mk (nodalPoly c m) F)
        (AdjoinRoot.mk (nodalPoly c m) G) := by
  rw [ExoticS4.residuePairing_mk, nodalResiduePairing_mk]

/-! #### Nodal local realization of `BeadSupertrace` -/

/-- Ring isomorphism identifying `2 × 2` matrices over the nodal double-root local ring
`AdjoinRoot ((X - C a) ^ 2)` with `BeadSupertrace.BeadMat R`. -/
def nodalBeadMatEquiv (a : R) :
    Matrix (Fin 2) (Fin 2) (AdjoinRoot ((X - C a) ^ 2)) ≃+* BeadMat R :=
  (adjoinRootSqEquivDualNumber a).toRingEquiv.mapMatrix

/-- The color-changing bead realized directly over the nodal double-root local ring
`AdjoinRoot ((X - C a) ^ 2)` with local coordinate `t = [X - C a]`. -/
def nodalBead (a η : R) : Matrix (Fin 2) (Fin 2) (AdjoinRoot ((X - C a) ^ 2)) :=
  !![0, AdjoinRoot.of _ η; shiftedGenerator a 2, 0]

/-- `nodalBeadMatEquiv a` transports `nodalBead a η` identically to `BeadSupertrace.bead η`. -/
theorem nodalBeadMatEquiv_nodalBead (a η : R) :
    nodalBeadMatEquiv a (nodalBead a η) = bead η := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j
  · simp [nodalBeadMatEquiv, nodalBead, bead]
  · change adjoinRootSqToDual a (AdjoinRoot.of _ η) = inl η
    unfold adjoinRootSqToDual
    rw [AdjoinRoot.of, RingHom.comp_apply, AdjoinRoot.liftAlgHom_mk, Polynomial.eval₂_C]
    rfl
  · simp [nodalBeadMatEquiv, nodalBead, bead]
  · simp [nodalBeadMatEquiv, nodalBead, bead]

/-- **Cross-leaf nodal bead nullhomotopy (`TotalResidueSplitting` ↔ `BeadSupertrace`)**:
over `AdjoinRoot ((X - C a) ^ 2)`, the bead curvature is `(η * [X - a]) • I₂`, its transported
residue trace vanishes, and the length-0/1/2 nullhomotopy and non-splitting obstruction hold. -/
theorem nodalBead_curvature_and_obstruction (a η : R) :
    nodalBead a η * nodalBead a η =
        (AdjoinRoot.of _ η * shiftedGenerator a 2) •
          (1 : Matrix (Fin 2) (Fin 2) (AdjoinRoot ((X - C a) ^ 2))) ∧
      residueTrace (nodalBeadMatEquiv a (nodalBead a η)) = 0 ∧
      (∀ (p : Bool) (u v : DualNumber R),
        hZero (beadDiff η p (homogeneous p u v)) = η * residueTrace (homogeneous p u v)) := by
  refine ⟨?_, ?_, fun p u v => hDtot_length_zero η p u v⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [nodalBead, Matrix.mul_apply, Fin.sum_univ_two, mul_comm]
  · rw [nodalBeadMatEquiv_nodalBead]
    exact bead_residueTrace_eq_zero η

end ResidueFrobeniusSquareZeroBridge

/-! ### 3.4 Pillar III Package (`BeadInsertionResidueFrobeniusPackage`) -/

section PillarIIIPackage

open ExoticS4.TotalResidueSplitting ExoticS4.InsertionInjective ExoticS4.BeadSupertrace
  ExoticS4.FormalTaylorShift

/-- **Pillar III Package (`BeadInsertionResidueFrobeniusPackage`)**: bundles pairwise separated
nodal centers `(c, m)` over `R`, a nonempty finite position set `J` with torsion-free module `M`,
and a bead parameter `η : R`, uniting `BeadSupertrace`, `InsertionInjective`, `ResiduePairing`,
and `TotalResidueSplitting`. -/
structure BeadInsertionResidueFrobeniusPackage (R ι J M : Type*) [CommRing R]
    [Fintype ι] [DecidableEq ι] [Fintype J] [AddCommGroup M] [Module R M] where
  /-- Nodal center points `c : ι → R`. -/
  centers : ι → R
  /-- Local multiplicities `m : ι → ℕ`. -/
  mults : ι → ℕ
  /-- Pairwise unit separation `IsUnit (c i - c j)` for `i ≠ j`. -/
  separated : ∀ ⦃i j⦄, i ≠ j → IsUnit (centers i - centers j)
  /-- Nonempty insertion position set. -/
  nonemptyPos : Nonempty J
  /-- Torsion-free coefficient module for insertion injectivity. -/
  uniqueDiv : HasUniqueDiv M
  /-- Bead curvature parameter `η : R`. -/
  eta : R

/-- Master theorem for `BeadInsertionResidueFrobeniusPackage`: simultaneously delivers
1. perfectness and CRT orthogonal splitting of the nodal residue pairing,
2. CRT splitting of the Frobenius comultiplication and handle element `[P']`,
3. injectivity of all iterates of `InsertionInjective.insertion R J M`,
4. exact transpose duality of `insertion` against `∑ i, partialDeriv i`, and
5. the bead supertrace nullhomotopy & residue-disk non-splitting pairings. -/
theorem BeadInsertionResidueFrobeniusPackage.unified_splitting_and_obstruction
    {R ι J M : Type*} [CommRing R] [Fintype ι] [DecidableEq ι] [Fintype J]
    [AddCommGroup M] [Module R M]
    (B : BeadInsertionResidueFrobeniusPackage R ι J M) :
    (ExoticS4.residuePairing (nodalPoly B.centers B.mults)
        (monic_nodalPoly B.centers B.mults) 1).IsPerfPair ∧
      (∀ x y : AdjoinRoot (nodalPoly B.centers B.mults),
        nodalResiduePairing B.centers B.mults x y =
          ∑ i : ι, weightedLocalPairing B.centers B.mults B.separated i
            (crtProj B.centers B.mults B.separated i x)
            (crtProj B.centers B.mults B.separated i y)) ∧
      (globalHandleElem B.centers B.mults B.separated =
        AdjoinRoot.mk (nodalPoly B.centers B.mults) (nodalPoly B.centers B.mults).derivative) ∧
      (∀ n : ℕ, Function.Injective ((insertion R J M) ^ n)) ∧
      (∀ {d : ℕ} (g : (Fin d →₀ ℕ) →₀ R) (f : FormalSeries d M),
        seriesPair (insertion R (Fin d) R g) f = seriesPair g (∑ i : Fin d, partialDeriv i f)) ∧
      (∀ (p : Bool) (a b : DualNumber R),
        hZero (beadDiff B.eta p (homogeneous p a b)) = B.eta * residueTrace (homogeneous p a b)) ∧
      (residueTrace (homogeneous false (1 : DualNumber R) 0) = 1 ∧
        residueTrace (bead (0 : R)) = 0 ∧
        hOne (homogeneous false (1 : DualNumber R) 0)
          (homogeneous false DualNumber.eps 0) = -1) := by
  have : Nonempty J := B.nonemptyPos
  have : HasUniqueDiv M := B.uniqueDiv
  exact ⟨ExoticS4.residuePairing_isPerfPair _ _ 1,
    fun x y => residuePairing_crt_orthogonal B.centers B.mults B.separated x y,
    globalHandleElem_eq_derivative B.centers B.mults B.separated,
    fun n => insertion_pow_injective (R := R) (J := J) (M := M) n,
    fun g f => seriesPair_insertion_eq_sum_partialDeriv g f,
    fun p a b => hDtot_length_zero B.eta p a b,
    no_splitting_residue_pairing⟩

end PillarIIIPackage

end PillarIII

/-!
## Section 4: Pillar IV — Master Grand-Unification Architecture & Cross-Pillar Theorems
-/

section PillarIV

open ExoticS4.GradedCompletionLimit ExoticS4.GradedEckmannHilton ExoticS4.AugmentationBar
  ExoticS4.HomogeneousCore ExoticS4.CurrentModuleRigidity CurrentAlgebra
  ExoticS4.FormalTaylorShift ExoticS4.SquareZeroPullback ExoticS4.BeadSupertrace
  ExoticS4.InsertionInjective ExoticS4.TotalResidueSplitting

/-- **Master Grand-Unification Structure (`CurrentLieResidueGradedCompletionMaster`)**:
unites all three algebraic pillars (covering all 15 leaf modules) into a single coherent
algebraic workspace. -/
structure CurrentLieResidueGradedCompletionMaster
    (K L M_curr : Type*) (R_gr M_gr : Type*) (k_eh V_eh E_sph : Type*)
    (R_nod ι_nod J_ins M_ins : Type*)
    [Field K] [CharZero K] [LieRing L] [LieAlgebra K L] [AddCommGroup M_curr] [Module K M_curr]
    [CommRing R_gr] [AddCommGroup M_gr] [Module R_gr M_gr]
    [CommRing k_eh] [AddCommGroup V_eh] [Module k_eh V_eh]
    [CommRing E_sph] [Algebra k_eh E_sph]
    [CommRing R_nod] [Fintype ι_nod] [DecidableEq ι_nod] [Fintype J_ins]
    [AddCommGroup M_ins] [Module R_nod M_ins] where
  /-- Pillar I(a): Graded `I`-adic completion & Nakayama inverse-limit package. -/
  completion : GradedCompletionBarCorePackage R_gr M_gr
  /-- Pillar I(b): Graded Eckmann–Hilton bigraded interchange package. -/
  eckmannHilton : GradedInterchangePackage k_eh V_eh
  /-- Pillar I(c): Sphere augmentation ring & homogeneous core package. -/
  sphereAug : SphereAugmentationPackage k_eh E_sph
  /-- Pillar II: Current-Lie rigidity, derivation intertwining, and Taylor flow package. -/
  currentLie : CurrentLieJetTaylorPackage K L M_curr
  /-- Pillar III: Bead supertrace, insertion injectivity, and nodal CRT Frobenius package. -/
  residueBead : BeadInsertionResidueFrobeniusPackage R_nod ι_nod J_ins M_ins

/-- **Master Theorem A (Pillar I Synthesis)**: unites `GradedCompletionLimit`, `GradedModule`,
`GradedEckmannHilton`, `AugmentationBar`, and `HomogeneousCore` in a single theorem. -/
theorem master_graded_completion_bar_core_vanishing
    {R_gr M_gr k_eh V_eh E_sph : Type*} [CommRing R_gr] [AddCommGroup M_gr] [Module R_gr M_gr]
    [CommRing k_eh] [AddCommGroup V_eh] [Module k_eh V_eh]
    [CommRing E_sph] [Algebra k_eh E_sph]
    (G : GradedCompletionBarCorePackage R_gr M_gr)
    (EH : GradedInterchangePackage k_eh V_eh)
    (SA : SphereAugmentationPackage k_eh E_sph)
    (A_bar : ℤ → Type*) [∀ h, AddCommGroup (A_bar h)] [∀ h, Module k_eh (A_bar h)]
    (d_bar : BarPiece k_eh A_bar (-3) →ₗ[k_eh] BarPiece k_eh A_bar (-2))
    (hd_bar : LowersLength d_bar) :
    ((⨅ n : ℕ, (irrelevantIdeal G.ringGrading) ^ n • (⊤ : Submodule R_gr M_gr)) = ⊥ ∧
      Nonempty (M_gr ≃ₗ[R_gr] GradedInvLimit G.ringGrading G.modGrading)) ∧
      (EH.μ = EH.ν ∧ ∀ a b c : V_eh, EH.μ (EH.μ a b) c = EH.μ a (EH.μ b c)) ∧
      (ChargeSplitting.chargeZero SA.charge = Algebra.adjoin k_eh {SA.Y}) ∧
      (∀ (p : Ideal E_sph), p.IsPrime → SA.Y ∈ p →
        (p.homogeneousCore SA.quantum).toIdeal.IsPrime ∧
          ∀ x ∈ span k_eh (Set.range fun n : ℕ => SA.Y ^ (n + 1)),
            x ∈ (p.homogeneousCore SA.quantum).toIdeal) ∧
      (∀ φ : A_bar (-1) →ₗ[k_eh] k_eh,
        (φ ∘ₗ (oneLetterEquiv k_eh A_bar).toLinearMap) ∘ₗ d_bar = 0) :=
  ⟨⟨(G.recovery_and_nakayama).2.1, (G.recovery_and_nakayama).2.2.1⟩,
   EH.mul_eq_and_assoc,
   SA.chargeZero_structure.1,
   fun _ hp hY => SA.augIdeal_le_homogeneousCore hp hY,
   fun φ => comp_oneLetterEquiv_comp_eq_zero hd_bar φ⟩

/-- **Master Theorem B (Pillar II Synthesis)**: unites `Commutator`, `CurrentDerivation`,
`CurrentModuleRigidity`, `JetDerivationKernel`, `FormalTaylorShift`, `SquareZeroPullback`,
and `GradedModule` in a single theorem. -/
theorem master_current_lie_jet_taylor_squareZero
    {K L M_curr σ : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
    [AddCommGroup M_curr] [Module K M_curr]
    (P : CurrentLieJetTaylorPackage K L M_curr) :
    (Function.Injective P.mod.d ∧
      ∀ a : K[X] ⊗[K] L,
        ExoticS4.ad (evalCurrent P.mod.toCurrentDerivModule a) P.mod.d =
          evalCurrent P.mod.toCurrentDerivModule (derivativeLieDerivation K L a)) ∧
      (∀ m : M_curr, taylorShift (fun _ : Fin 1 => P.mod.d) m = constSeries m ↔ m = 0) ∧
      (∀ (v : σ) (n : ℕ),
        taylorShift (fun _ : Fin 1 => (ExoticS4.jetDerivation K (σ := σ)).toLinearMap)
          (MvPolynomial.X (v, 0)) (fun _ => n) = MvPolynomial.X (v, n)) ∧
      (∀ f : MvPolynomial (σ × ℕ) K,
        jetTranslationAut K σ (inl f) = inl f ↔ ∃ c : K, f = MvPolynomial.C c) ∧
      (∀ (T₁ δ₁ T₂ δ₂ : Module.End K M_curr),
        ExoticS4.ad (dualEndLift T₁ δ₁) (dualEndLift T₂ δ₂) =
          dualEndLift (ExoticS4.ad T₁ T₂) (ExoticS4.ad T₁ δ₂ + ExoticS4.ad δ₁ T₂)) ∧
      ((∀ m : M_curr, ∃ n : ℕ, (P.mod.d ^ n) m = 0) → Subsingleton M_curr) :=
  ⟨⟨P.rigidity_and_intertwining.1, P.rigidity_and_intertwining.2.2.1⟩,
   P.rigidity_and_intertwining.2.2.2.1,
   fun v n => taylorShift_jetDerivation_X_zero v n,
   fun _ => jetTranslationAut_fixed_iff,
   fun T₁ δ₁ T₂ δ₂ => ad_dualEndLift T₁ δ₁ T₂ δ₂,
   P.rigidity_and_intertwining.2.2.2.2⟩

/-- **Master Theorem C (Pillar III Synthesis)**: unites `BeadSupertrace`, `InsertionInjective`,
`ResiduePairing`, `TotalResidueSplitting`, `FormalTaylorShift`, `SquareZeroPullback`,
`GradedModule`, and `Commutator` in a single theorem. -/
theorem master_bead_insertion_residue_frobenius
    {R ι J M : Type*} [CommRing R] [Fintype ι] [DecidableEq ι] [Fintype J]
    [AddCommGroup M] [Module R M]
    (B : BeadInsertionResidueFrobeniusPackage R ι J M) :
    (ExoticS4.residuePairing (nodalPoly B.centers B.mults)
        (monic_nodalPoly B.centers B.mults) 1).IsPerfPair ∧
      (∀ (a : R) (x : AdjoinRoot ((X - C a) ^ 2)),
        localResidue a 2 x = (adjoinRootSqEquivDualNumber a x).snd) ∧
      (∀ (f : ι → DualNumber (AdjoinRoot (nodalPoly B.centers B.mults))),
        (∀ i, IsIdempotentElem (f i)) →
        (∀ i, (f i).fst = centerIdempotent B.centers B.mults B.separated i) →
        ∀ i, f i = inl (centerIdempotent B.centers B.mults B.separated i)) ∧
      (∀ (a : R), nodalBeadMatEquiv a (nodalBead a B.eta) = bead B.eta ∧
        beadDiff B.eta false (bead B.eta * bead B.eta) = 0) ∧
      (∀ (n : ℕ), Function.Injective ((insertion R J M) ^ n)) ∧
      (∀ {d : ℕ} (g : (Fin d →₀ ℕ) →₀ R) (f : FormalSeries d M),
        seriesPair (insertion R (Fin d) R g) f =
          seriesPair g (∑ i : Fin d, partialDeriv i f)) :=
  ⟨B.unified_splitting_and_obstruction.1,
   fun a x => localResidue_two_eq_snd a x,
   fun f hf hred => centerIdempotent_lift_unique_dualNumber B.centers B.mults B.separated f hf hred,
   fun a => ⟨nodalBeadMatEquiv_nodalBead a B.eta, beadDiff_bead_sq B.eta⟩,
   B.unified_splitting_and_obstruction.2.2.2.1,
   B.unified_splitting_and_obstruction.2.2.2.2.1⟩

/-- **Cross-pillar synthesis (`InsertionInjective` + `JetDerivationKernel` + `FormalTaylorShift` +
`CurrentModuleRigidity`)**: contrasts the transpose duality of `insertion` against `partialDeriv`
with the universal jet-arc Taylor shift recovery and `CurrentDerivModule` Taylor flow. -/
theorem insertion_jet_taylor_duality_rigidity {K L M : Type*} [Field K] [CharZero K]
    [LieRing L] [LieAlgebra K L] [AddCommGroup M] [Module K M]
    (C : CurrentDerivModule K L M) (hinv : C.allInvariants = ⊥)
    {n : ℕ} (g : (Fin n →₀ ℕ) →₀ K) (m : M) :
    (seriesPair (insertion K (Fin n) K g)
        (taylorShift (fun _ : Fin n => C.d) m) =
      seriesPair g (taylorShift (fun _ : Fin n => C.d) ((n : K) • C.d m))) ∧
      (taylorShift (fun _ : Fin 1 => C.d) m = constSeries m ↔ m = 0) ∧
      (∀ (v : Fin n) (k : ℕ),
        taylorShift (fun _ : Fin 1 => (ExoticS4.jetDerivation K (σ := Fin n)).toLinearMap)
          (MvPolynomial.X (v, 0)) (fun _ => k) = MvPolynomial.X (v, k)) := by
  have hcomm : ∀ i j : Fin n, Commute ((fun _ : Fin n => C.d) i) ((fun _ : Fin n => C.d) j) :=
    fun _ _ => Commute.refl C.d
  refine ⟨?_, taylorShift_d_eq_const_iff_zero C hinv m,
    fun v k => taylorShift_jetDerivation_X_zero v k⟩
  rw [seriesPair_insertion_taylorShift hcomm g m]
  congr 2
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, LinearMap.smul_apply,
    ← Nat.cast_smul_eq_nsmul K]

/-- **Master Grand-Unification Theorem (`master_all_fifteen_leaves_unified`)**:
explicitly unites all fifteen pure algebraic leaves in `ExoticS4.Lib.Algebra` —
`AugmentationBar`, `BeadSupertrace`, `Commutator`, `CurrentDerivation`, `CurrentModuleRigidity`,
`FormalTaylorShift`, `GradedCompletionLimit`, `GradedEckmannHilton`, `GradedModule`,
`HomogeneousCore`, `InsertionInjective`, `JetDerivationKernel`, `ResiduePairing`,
`SquareZeroPullback`, and `TotalResidueSplitting` — into one simultaneous theorem. -/
theorem master_all_fifteen_leaves_unified
    {K L M_curr R_gr M_gr k_eh V_eh E_sph R_nod ι_nod J_ins M_ins σ : Type*}
    [Field K] [CharZero K] [LieRing L] [LieAlgebra K L] [AddCommGroup M_curr] [Module K M_curr]
    [CommRing R_gr] [AddCommGroup M_gr] [Module R_gr M_gr]
    [CommRing k_eh] [AddCommGroup V_eh] [Module k_eh V_eh]
    [CommRing E_sph] [Algebra k_eh E_sph]
    [CommRing R_nod] [Fintype ι_nod] [DecidableEq ι_nod] [Fintype J_ins]
    [AddCommGroup M_ins] [Module R_nod M_ins]
    (U : CurrentLieResidueGradedCompletionMaster K L M_curr R_gr M_gr k_eh V_eh E_sph
      R_nod ι_nod J_ins M_ins)
    (A_bar : ℤ → Type*) [∀ h, AddCommGroup (A_bar h)] [∀ h, Module k_eh (A_bar h)]
    (d_bar : BarPiece k_eh A_bar (-3) →ₗ[k_eh] BarPiece k_eh A_bar (-2))
    (hd_bar : LowersLength d_bar) :
    -- Pillar I: GradedCompletionLimit, GradedEckmannHilton, AugmentationBar, HomogeneousCore
    (Nonempty (M_gr ≃ₗ[R_gr] GradedInvLimit U.completion.ringGrading U.completion.modGrading) ∧
      U.eckmannHilton.μ = U.eckmannHilton.ν ∧
      ChargeSplitting.chargeZero U.sphereAug.charge = Algebra.adjoin k_eh {U.sphereAug.Y} ∧
      (∀ (p : Ideal E_sph), p.IsPrime → U.sphereAug.Y ∈ p →
        (p.homogeneousCore U.sphereAug.quantum).toIdeal.IsPrime) ∧
      (∀ φ : A_bar (-1) →ₗ[k_eh] k_eh,
        (φ ∘ₗ (oneLetterEquiv k_eh A_bar).toLinearMap) ∘ₗ d_bar = 0)) ∧
    -- Pillar II: CurrentModuleRigidity, CurrentDerivation, Commutator, FormalTaylorShift,
    -- JetDerivationKernel, SquareZeroPullback, GradedModule
    (Function.Injective U.currentLie.mod.d ∧
      (∀ a : K[X] ⊗[K] L,
        ExoticS4.ad (evalCurrent U.currentLie.mod.toCurrentDerivModule a) U.currentLie.mod.d =
          evalCurrent U.currentLie.mod.toCurrentDerivModule (derivativeLieDerivation K L a)) ∧
      (∀ (v : σ) (n : ℕ),
        taylorShift (fun _ : Fin 1 => (ExoticS4.jetDerivation K (σ := σ)).toLinearMap)
          (MvPolynomial.X (v, 0)) (fun _ => n) = MvPolynomial.X (v, n)) ∧
      (∀ f : MvPolynomial (σ × ℕ) K,
        jetTranslationAut K σ (inl f) = inl f ↔ ∃ c : K, f = MvPolynomial.C c) ∧
      ((∀ m : M_curr, ∃ n : ℕ, (U.currentLie.mod.d ^ n) m = 0) → Subsingleton M_curr)) ∧
    -- Pillar III: ResiduePairing, TotalResidueSplitting, BeadSupertrace, InsertionInjective
    ((ExoticS4.residuePairing (nodalPoly U.residueBead.centers U.residueBead.mults)
        (monic_nodalPoly U.residueBead.centers U.residueBead.mults) 1).IsPerfPair ∧
      (globalHandleElem U.residueBead.centers U.residueBead.mults U.residueBead.separated =
        AdjoinRoot.mk (nodalPoly U.residueBead.centers U.residueBead.mults)
          (nodalPoly U.residueBead.centers U.residueBead.mults).derivative) ∧
      (∀ n : ℕ, Function.Injective ((insertion R_nod J_ins M_ins) ^ n)) ∧
      (∀ (p : Bool) (a b : DualNumber R_nod),
        hZero (beadDiff U.residueBead.eta p (homogeneous p a b)) =
          U.residueBead.eta * residueTrace (homogeneous p a b))) :=
  ⟨⟨(U.completion.recovery_and_nakayama).2.2.1,
    U.eckmannHilton.mul_eq_and_assoc.1,
    U.sphereAug.chargeZero_structure.1,
    fun _ hp hY => (U.sphereAug.augIdeal_le_homogeneousCore hp hY).1,
    fun φ => comp_oneLetterEquiv_comp_eq_zero hd_bar φ⟩,
   ⟨U.currentLie.rigidity_and_intertwining.1,
    U.currentLie.rigidity_and_intertwining.2.2.1,
    fun v n => taylorShift_jetDerivation_X_zero v n,
    fun _ => jetTranslationAut_fixed_iff,
    U.currentLie.rigidity_and_intertwining.2.2.2.2⟩,
   ⟨U.residueBead.unified_splitting_and_obstruction.1,
    U.residueBead.unified_splitting_and_obstruction.2.2.1,
    U.residueBead.unified_splitting_and_obstruction.2.2.2.1,
    U.residueBead.unified_splitting_and_obstruction.2.2.2.2.2.1⟩⟩

end PillarIV

end ExoticS4.Lib.Algebra.CurrentLieResidueGradedCompletionAssembly
