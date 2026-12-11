/-
Paper X §§3.3–3.4 & §5.2 (I.19, Proposition 3.3, X 1103–1116, 1246–1265, 1292–1308, 1407–1411):
unified assembly of binary-quartic double covers, Hessian/sextic Jacobian maps, Weierstrass
invariant degree bounds, local valuation estimates on short Weierstrass charts, mixed alternating
derivation orders, ruled-surface pole tests, varying-prime and two-prime double-twist character
curves, dominant torsion fibers, peripheral specialization, simultaneous periodic torsion points,
common finite-field reductions, signed trace descent, and transcendental orbit-degree invariance.
-/
module

public import ExoticS4.Paper.Characters.QuarticFiber
public import ExoticS4.Paper.Characters.QuarticJacobian
public import ExoticS4.Paper.Characters.WeierstrassDegree
public import ExoticS4.Paper.Characters.WeierstrassPlace
public import ExoticS4.Paper.Characters.MixedDerivation
public import ExoticS4.Paper.Characters.WeierstrassChart
public import ExoticS4.Paper.Characters.RuledDifferential
public import ExoticS4.Paper.Characters.VaryingPrimes
public import ExoticS4.Paper.Characters.TwoPrimeCharacters
public import ExoticS4.Paper.Characters.TorsionFiber
public import ExoticS4.Paper.Characters.PeripheralSpecialization
public import ExoticS4.Paper.Characters.JointTorsionPoints
public import ExoticS4.Paper.Characters.PeriodicReduction
public import ExoticS4.Paper.Characters.TraceDescent
public import ExoticS4.Paper.Characters.TranscendentalDegree

/-!
# Weierstrass Quartic, Torsion Specialization & Trace Descent Assembly (Paper X §§3.3–3.4 & §5.2)

This module unifies fifteen geometric, arithmetic, and character-variety leaves of Paper X into
four cohesive mathematical packages and a top-level master assembly:

1. **Binary quartic double covers, Hessian/sextic Jacobian maps & Weierstrass invariant degree
   bounds (`QuarticJacobianDegreePackage`):** bridges `QuarticFiber` (`equation`, `FunctionField`,
   `irreducible_equation`, `root`, `root_sq`, `adjoin_root_eq_top`, `finrank_eq_two`,
   `genus_eq_one`, `infinityDivisor`, `infinityDivisor_nonneg`, `degree_infinityDivisor`),
   `QuarticJacobian` (`hessian`, `hessian_eq_derivative`, `sextic`, `covariant_identity`,
   `natDegree_hessian_le`, `isCoprime_hessian`, `jacobianX`, `jacobianX_degree`, `covariant_point`,
   `covariant_differential`, `jacobianX_transcendental`, `jacobianCubic`, `natDegree_jacobianCubic`,
   `jacobianEquation`, `irreducible_jacobianEquation`, `JacobianFunctionField`,
   `finrank_jacobianFunctionField`, `polynomialToCover`, `jacobianY`, `jacobianY_sq`,
   `jacobianXEquiv`, `jacobianXHom`, `jacobianEmbedding`, `jacobianEmbedding_X`,
   `jacobianEmbedding_Y`, `jacobianEmbedding_finrank`, `jacobianEmbedding_isSeparable`), and
   `WeierstrassDegree` (`weierstrass_j_degree_le`, `isCoprime_of_weierstrass_j_degree_eq`,
   `weierstrass_degree_eq_or_of_j_degree_eq`).
2. **Local Weierstrass place estimates, mixed derivations, short-chart regularity & ruled-surface
   pole test (`WeierstrassMixedPolePackage`):** bridges `WeierstrassPlace`
   (`weierstrass_differential_nonneg_of_unit_ordinate`,
   `weierstrass_differential_nonneg_of_unit_slope`,
   `weierstrass_differential_nonneg_of_unit_abscissa`,
   `weierstrass_differential_nonneg_of_abscissa_pole`,
   `weierstrass_differential_nonneg_at_base_zero`,
   `weierstrass_differential_nonneg_of_unit_coefficient`,
   `weierstrass_differential_nonneg_of_scaled`), `MixedDerivation` (`mixedDerivation`,
   `mixedDerivation_self`, `mixedDerivation_sub_constant`, `mixedDerivation_inv`,
   `ord_aeval_nonneg`, `ord_aeval_eq_zero`, `derivation_ord_nonneg_of_chart`,
   `mixedDerivation_ord_nonneg`, `mixedDerivation_ord_bound`, `place_addVal_eq_ord`,
   `place_addVal_nonneg_iff`, `mixedDerivation_addVal_bound`, `parameterDerivation_X`,
   `parameterDerivation_C`, `aeval_reflect_inv_mul_pow`, `coefficientDerivation_ord_nonneg_finite`,
   `parameterDerivation_ord_nonneg_finite`, `coefficientDerivation_ord_nonneg_infty`,
   `inverseParameterDerivation_ord_nonneg`), `WeierstrassChart` (`ord_aeval_over_base_nonneg`,
   `ord_aeval_over_base_eq_zero`, `ord_aeval_eq_zero_or_of_isCoprime`,
   `weierstrass_chart_mixed_ord_nonneg`), and `RuledDifferential`
   (`ruledDifferentialCoeff_eq_zero`), proving end-to-end unconditional constancy of Weierstrass
   and binary-quartic rational families attaining `j`-degree `12 * n` (`2 ≤ n`).
3. **Varying-prime & two-prime double-twist character curves, dominant torsion fibers & peripheral
   specialization (`VaryingPrimePeripheralPackage`):** bridges `VaryingPrimes`
   (`SpecializationField`, `IsPeripheralPoint`, `PeripheralRepresentation`,
   `IsPeripheralPoint.exists_meridian_eigenvalue`, `exists_prime_genericRepresentation`,
   `exists_prime_peripheralPoint`), `TwoPrimeCharacters` (`PeripheralRepresentation.map`,
   `PeripheralRepresentation.map_point`, `PeripheralRepresentation.map_wordTrace`,
   `IsPeripheralPoint.map`, `exists_two_prime_genericRepresentations`,
   `exists_two_prime_peripheralPoints`), `TorsionFiber` (`exists_torsion_trace_on_family`), and
   `PeripheralSpecialization` (`exists_integral_peripheral_model`,
   `specialize_two_peripheralPoints`, `exists_two_prime_peripheralPoints_over_base`,
   `auxiliaryCoordinates`, `exists_torsion_peripheral_representation`,
   `exists_periodic_word_representation`).
4. **Joint periodic torsion points, common finite-field reductions, signed trace descent &
   transcendental orbit-degree invariance (`PeriodicReductionDescentDegreePackage`):** bridges
   `JointTorsionPoints` (`PeripheralRepresentation.HasPeriodicWord`,
   `HasPeriodicWord.orderOf_eq`, `HasPeriodicWord.exists_congruent_twist`, `eval_four_map`,
   `exists_joint_periodic_representations`), `PeriodicReduction`
   (`exists_finite_residue_preserving`, `IsPeripheralReduction`,
   `exists_common_periodic_reduction`), `TraceDescent` (`regularAt_of_square`,
   `exists_regular_product_trace`, `exists_regular_bar45_coordinate`,
   `exists_regular_second_bar_meridian`, `freePairTraceSquares`,
   `exists_regular_external_circle_trace`, `eq_constant_of_square_and_specialization`,
   `longitude_external_circle_eq`), and `TranscendentalDegree` (`irreducible_map_ratFunc`,
   `minpoly_ratFunc_eq_map`, `natDegree_minpoly_ratFunc`,
   `natDegree_minpoly_adjoin_transcendental`).
5. **Master Weierstrass quartic, torsion specialization & trace descent assembly
   (`WeierstrassQuarticTorsionDescentMaster`):** connects all four packages and all fifteen leaf
   modules into unified geometric non-uniruledness, two-prime periodic reduction, signed trace
   descent, and transcendental orbit-degree invariance theorems.
-/

@[expose] public noncomputable section

open Polynomial TauCeti
open TauCeti.AlgebraicGeometry
open scoped IntermediateField

namespace ExoticS4.Characters.WeierstrassQuarticTorsionDescentAssembly

local notation "SL₂" => Matrix.SpecialLinearGroup (Fin 2)
local notation "SLmap" => Matrix.SpecialLinearGroup.map (n := Fin 2)

/-! ### 1. Binary Quartic Double Covers, Hessian/Sextic Jacobian Maps & Weierstrass Degree Bounds -/

section QuarticJacobianDegreeSection

open ExoticS4.Characters ExoticS4.Characters.QuarticFiber

section QuarticCoverAndCovariants

variable {R : Type*} [CommRing R]

/-- The short Weierstrass discriminant `4 (-27 I)³ + 27 (-27 J)²` is `-19683` times the
binary-quartic discriminant invariant `4 I³ - J²`. -/
theorem shortWeierstrassDisc_eq (I J : R) :
    4 * (-27 * I) ^ 3 + 27 * (-27 * J) ^ 2 = -19683 * (4 * I ^ 3 - J ^ 2) := by
  ring

/-- For any binary quartic `f`, the short Weierstrass discriminant of its Jacobian cubic
`X³ - 27 I X - 27 J` equals `-531441 * f.disc`. -/
theorem binaryQuartic_shortWeierstrassDisc_eq (f : BinaryQuartic R) :
    4 * (-27 * f.invI) ^ 3 + 27 * (-27 * f.invJ) ^ 2 = -531441 * f.disc := by
  have hrel := f.disc_relation
  linear_combination 19683 * hrel

/-- The Jacobian cubic `X³ - 27 I X - 27 J` is monic of degree `3` over any field. -/
theorem jacobianCubic_monic {K : Type*} [Field K] [CharZero K] (f : BinaryQuartic K) :
    (jacobianCubic f).Monic := by
  rw [Polynomial.Monic, Polynomial.leadingCoeff, natDegree_jacobianCubic f]
  simp [jacobianCubic]

/-- The Jacobian cubic is always nonzero over a characteristic-zero field. -/
theorem jacobianCubic_ne_zero {K : Type*} [Field K] [CharZero K] (f : BinaryQuartic K) :
    jacobianCubic f ≠ 0 :=
  (jacobianCubic_monic f).ne_zero

/-- The Hessian covariant `3 (f')² - 4 f f''` has degree at most `4` and is expressed via the
first two derivatives of `f.dehomogenize`. -/
theorem hessian_degree_and_formula (f : BinaryQuartic R) :
    (hessian f).natDegree ≤ 4 ∧
      hessian f = 3 * f.dehomogenize.derivative ^ 2 -
        4 * f.dehomogenize * f.dehomogenize.derivative.derivative :=
  ⟨natDegree_hessian_le f, hessian_eq_derivative f⟩

/-- The sextic covariant satisfies `3 * sextic f ^ 2 = H^3 - 48 I H f^2 - 64 J f^3`. -/
theorem covariant_syzygy_identity (f : BinaryQuartic R) :
    3 * sextic f ^ 2 = hessian f ^ 3 -
      48 * C f.invI * hessian f * f.dehomogenize ^ 2 - 64 * C f.invJ * f.dehomogenize ^ 3 :=
  covariant_identity f

/-- Scaling a binary quartic by `r` scales `invI` by `r²`, `invJ` by `r³`, and `disc` by `r⁶`. -/
theorem binaryQuartic_invariants_smul (r : R) (f : BinaryQuartic R) :
    (r • f).invI = r ^ 2 * f.invI ∧ (r • f).invJ = r ^ 3 * f.invJ ∧
      (r • f).disc = r ^ 6 * f.disc := by
  refine ⟨?_, ?_, BinaryQuartic.disc_smul r f⟩
  · simp [BinaryQuartic.invI_def]
    ring
  · simp [BinaryQuartic.invJ_def]
    ring

variable {K : Type*} [Field K]

/-- For a nonsingular binary quartic `f`, `f.dehomogenize` is nonzero, squarefree, and of degree
`3` or `4`. -/
theorem dehomogenize_nonsingular_props {f : BinaryQuartic K} (hf : f.disc ≠ 0) :
    f.dehomogenize ≠ 0 ∧ Squarefree f.dehomogenize ∧
      3 ≤ f.dehomogenize.natDegree ∧ f.dehomogenize.natDegree ≤ 4 := by
  have h := BinaryQuartic.disc_ne_zero_iff.mp hf
  exact ⟨h.2.ne_zero, h.2.squarefree, h.1, f.natDegree_dehomogenize_le⟩

/-- For a nonsingular binary quartic `f`, `4 * f.invI ^ 3 - f.invJ ^ 2 ≠ 0` in characteristic zero.
-/
theorem binaryQuartic_weierstrass_disc_ne_zero [CharZero K] {f : BinaryQuartic K}
    (hf : f.disc ≠ 0) :
    4 * f.invI ^ 3 - f.invJ ^ 2 ≠ 0 := by
  rw [← f.disc_relation]
  exact mul_ne_zero (by norm_num) hf

/-- For a nonsingular binary quartic `f`, `4 * (-27 * f.invI) ^ 3 + 27 * (-27 * f.invJ) ^ 2 ≠ 0`
in characteristic zero. -/
theorem binaryQuartic_shortWeierstrassDisc_ne_zero [CharZero K] {f : BinaryQuartic K}
    (hf : f.disc ≠ 0) :
    4 * (-27 * f.invI) ^ 3 + 27 * (-27 * f.invJ) ^ 2 ≠ 0 := by
  rw [binaryQuartic_shortWeierstrassDisc_eq]
  exact mul_ne_zero (by norm_num) hf

/-- The quartic cover root `root f` is nonzero whenever `f.disc ≠ 0`. -/
theorem quartic_root_ne_zero {f : BinaryQuartic K} [Fact (Irreducible (equation f))]
    (hf : f.disc ≠ 0) :
    root f ≠ 0 := by
  intro hw
  have hsq := root_sq f
  rw [hw, zero_pow (by decide : 2 ≠ 0)] at hsq
  have hinj : Function.Injective
      ((algebraMap (RatFunc K) (FunctionField f)).comp (algebraMap K[X] (RatFunc K))) :=
    (algebraMap (RatFunc K) (FunctionField f)).injective.comp (RatFunc.algebraMap_injective K)
  have h0 : f.dehomogenize = 0 := hinj (by simpa using hsq.symm)
  exact (dehomogenize_nonsingular_props hf).1 h0

/-- The quartic double-cover root is integral over `RatFunc K` with minimal polynomial `equation f`.
-/
theorem quartic_root_minpoly {f : BinaryQuartic K} [Fact (Irreducible (equation f))] :
    IsIntegral (RatFunc K) (root f) ∧ minpoly (RatFunc K) (root f) = equation f := by
  have hmon : (equation f).Monic := by
    unfold equation
    exact monic_X_pow_sub_C _ (by decide : 2 ≠ 0)
  have hirr : Irreducible (equation f) := Fact.out
  have haev : aeval (root f) (equation f) = 0 := by
    simp [equation, root_sq]
  refine ⟨⟨equation f, hmon, haev⟩, ?_⟩
  exact (minpoly.eq_of_irreducible_of_monic hirr haev hmon).symm

/-- Complete summary of the nonsingular binary-quartic double cover: irreducibility, degree `2`,
genus `1`, effective infinity divisor of degree `2`, and root generation. -/
theorem quartic_cover_summary [CharZero K] {f : BinaryQuartic K} [Fact (Irreducible (equation f))]
    (hf : f.disc ≠ 0) :
    Irreducible (equation f) ∧
      root f ≠ 0 ∧
      (RatFunc K)⟮root f⟯ = ⊤ ∧
      Module.finrank (RatFunc K) (FunctionField f) = 2 ∧
      genus K (FunctionField f) = 1 ∧
      0 ≤ infinityDivisor f ∧
      Divisor.degree (infinityDivisor f) = 2 :=
  ⟨irreducible_equation hf, quartic_root_ne_zero hf, adjoin_root_eq_top, finrank_eq_two hf,
    genus_eq_one hf, infinityDivisor_nonneg, degree_infinityDivisor hf⟩

/-- The Hessian covariant of a nonsingular binary quartic is nonzero and coprime to
`f.dehomogenize`. -/
theorem hessian_ne_zero_and_coprime [CharZero K] {f : BinaryQuartic K} (hf : f.disc ≠ 0) :
    hessian f ≠ 0 ∧ IsCoprime (hessian f) f.dehomogenize := by
  have hcop := isCoprime_hessian hf
  refine ⟨?_, hcop⟩
  intro hz
  rw [hz, isCoprime_zero_left] at hcop
  have hdeg := (dehomogenize_nonsingular_props hf).2.2.1
  have h0 : f.dehomogenize.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hcop
  omega

/-- Along a fibre point `(u, w)` of `w² = f(u)` (`w ≠ 0`) with nonzero sextic coordinate
`Y = (9/8) * sextic(u) / w³`, the pullback of the invariant Weierstrass differential `δ X / Y`
equals `(2/3) * (δ u / w)` for every `K`-derivation `δ`. This bridges `QuarticJacobian` directly
to the differential `D x / y` analyzed in `WeierstrassPlace` and `WeierstrassChart`. -/
theorem covariant_differential_ratio [CharZero K] {F : Type*} [Field F] [Algebra K F]
    (f : BinaryQuartic K) (δ : Derivation K F F) {u w : F} (hw : w ≠ 0)
    (h : w ^ 2 = aeval u f.dehomogenize)
    (hY : (9 / 8 : F) * aeval u (sextic f) / w ^ 3 ≠ 0) :
    δ (3 / 4 * aeval u (hessian f) / w ^ 2) / ((9 / 8 : F) * aeval u (sextic f) / w ^ 3) =
      (2 / 3 : F) * (δ u / w) := by
  rw [covariant_differential f δ hw h]
  rw [mul_assoc, mul_comm ((9 / 8 : F) * aeval u (sextic f) / w ^ 3), ← mul_assoc,
    mul_div_cancel_right₀ _ hY]
  ring

/-- Under the same nonvanishing hypotheses, `δ X / Y = 0` is equivalent to `δ u = 0`. -/
theorem covariant_differential_ratio_eq_zero_iff [CharZero K] {F : Type*} [Field F] [Algebra K F]
    (f : BinaryQuartic K) (δ : Derivation K F F) {u w : F} (hw : w ≠ 0)
    (h : w ^ 2 = aeval u f.dehomogenize)
    (hY : (9 / 8 : F) * aeval u (sextic f) / w ^ 3 ≠ 0) :
    δ (3 / 4 * aeval u (hessian f) / w ^ 2) / ((9 / 8 : F) * aeval u (sextic f) / w ^ 3) = 0 ↔
      δ u = 0 := by
  let : CharZero F := Algebra.charZero_of_charZero K F
  rw [covariant_differential_ratio f δ hw h hY]
  have h23 : (2 / 3 : F) ≠ 0 := by norm_num
  simp [h23, hw]

/-- Complete degree-8 field extension diamond between `K⟮jacobianX f⟯`, `RatFunc K`,
`JacobianFunctionField f`, and `FunctionField f`, together with separability and coordinate
formulas of `jacobianEmbedding`. -/
theorem jacobian_field_diamond [CharZero K] {f : BinaryQuartic K}
    [Fact (Irreducible (equation f))] (hf : f.disc ≠ 0) :
    let : Algebra (JacobianFunctionField f) (FunctionField f) :=
    (jacobianEmbedding hf).toRingHom.toAlgebra
    max (jacobianX f).num.natDegree (jacobianX f).denom.natDegree = 4 ∧
      Transcendental K (jacobianX f) ∧
      Module.finrank K⟮jacobianX f⟯ (RatFunc K) = 4 ∧
      Module.finrank (RatFunc K) (FunctionField f) = 2 ∧
      Module.finrank K⟮jacobianX f⟯ (FunctionField f) = 8 ∧
      Module.finrank (RatFunc K) (JacobianFunctionField f) = 2 ∧
      Module.finrank (JacobianFunctionField f) (FunctionField f) = 4 ∧
      Algebra.IsSeparable (JacobianFunctionField f) (FunctionField f) ∧
      jacobianEmbedding hf (algebraMap (RatFunc K) (JacobianFunctionField f) RatFunc.X) =
        algebraMap (RatFunc K) (FunctionField f) (jacobianX f) ∧
      jacobianEmbedding hf (AdjoinRoot.root (jacobianEquation f)) = jacobianY f := by
  let : Algebra (JacobianFunctionField f) (FunctionField f) :=
    (jacobianEmbedding hf).toRingHom.toAlgebra
  have hdeg : max (jacobianX f).num.natDegree (jacobianX f).denom.natDegree = 4 :=
    jacobianX_degree hf
  have hfr1 : Module.finrank K⟮jacobianX f⟯ (RatFunc K) = 4 := by
    rw [RatFunc.finrank_eq_max_natDegree, hdeg]
  have hfr2 : Module.finrank (RatFunc K) (FunctionField f) = 2 := finrank_eq_two hf
  have hfr8 : Module.finrank K⟮jacobianX f⟯ (FunctionField f) = 8 := by
    rw [← Module.finrank_mul_finrank K⟮jacobianX f⟯ (RatFunc K) (FunctionField f), hfr1, hfr2]
  exact ⟨hdeg, jacobianX_transcendental hf, hfr1, hfr2, hfr8, finrank_jacobianFunctionField f,
    jacobianEmbedding_finrank hf, jacobianEmbedding_isSeparable hf, jacobianEmbedding_X hf,
    jacobianEmbedding_Y hf⟩

end QuarticCoverAndCovariants

section WeierstrassDegreeAnalysis

variable {k : Type*} [Field k]

/-- The degree of a rational function `r ∈ RatFunc k`, defined as `max deg(num) deg(denom)`. -/
def ratFuncDegree (r : RatFunc k) : ℕ :=
  max r.num.natDegree r.denom.natDegree

/-- The Weierstrass `j`-invariant rational function associated to polynomial invariants `(I, J)`.
-/
def weierstrassJ (I J : k[X]) : RatFunc k :=
  algebraMap k[X] (RatFunc k) (1728 * (4 * I ^ 3)) /
    algebraMap k[X] (RatFunc k) (4 * I ^ 3 - J ^ 2)

/-- Weighted `(2, 3)`-scaling invariance of the Weierstrass `j`-quotient by any nonzero polynomial
factor `p : k[X]`. -/
theorem weierstrassJ_scale_poly {p I J : k[X]} (hp : p ≠ 0) :
    weierstrassJ (p ^ 2 * I) (p ^ 3 * J) = weierstrassJ I J := by
  unfold weierstrassJ
  have h1 : 1728 * (4 * (p ^ 2 * I) ^ 3) = p ^ 6 * (1728 * (4 * I ^ 3)) := by ring
  have h2 : 4 * (p ^ 2 * I) ^ 3 - (p ^ 3 * J) ^ 2 = p ^ 6 * (4 * I ^ 3 - J ^ 2) := by ring
  rw [h1, h2]
  rw [map_mul (algebraMap k[X] (RatFunc k)) (p ^ 6) (1728 * (4 * I ^ 3)),
    map_mul (algebraMap k[X] (RatFunc k)) (p ^ 6) (4 * I ^ 3 - J ^ 2)]
  exact mul_div_mul_left _ _ (RatFunc.algebraMap_ne_zero (pow_ne_zero 6 hp))

/-- Weighted `(2, 3)`-scaling invariance of `weierstrassJ` under nonzero ground-field scalars. -/
theorem weierstrassJ_scale_const {c : k} (hc : c ≠ 0) (I J : k[X]) :
    weierstrassJ (C c ^ 2 * I) (C c ^ 3 * J) = weierstrassJ I J :=
  weierstrassJ_scale_poly (C_ne_zero.mpr hc)

/-- Degree upper bound `ratFuncDegree (weierstrassJ I J) ≤ 12 * n` from `WeierstrassDegree`. -/
theorem weierstrassJ_degree_le {I J : k[X]} {n : ℕ}
    (hI : I.natDegree ≤ 4 * n) (hJ : J.natDegree ≤ 6 * n) :
    ratFuncDegree (weierstrassJ I J) ≤ 12 * n :=
  weierstrass_j_degree_le hI hJ

/-- When `weierstrassJ I J` attains positive degree `12 * n`, both `I` and `4 I³ - J²` are nonzero,
`I` and `J` are coprime, and at least one invariant attains its exact degree bound. -/
theorem weierstrass_degree_sharpness {I J : k[X]} {n : ℕ} (hn : 0 < n)
    (hI : I.natDegree ≤ 4 * n) (hJ : J.natDegree ≤ 6 * n)
    (hdeg : ratFuncDegree (weierstrassJ I J) = 12 * n) :
    I ≠ 0 ∧ 4 * I ^ 3 - J ^ 2 ≠ 0 ∧ IsCoprime I J ∧
      (I.natDegree = 4 * n ∨ J.natDegree = 6 * n) := by
  have hI0 : I ≠ 0 := by
    intro h0
    have : weierstrassJ I J = 0 := by simp [weierstrassJ, h0]
    simp [ratFuncDegree, this] at hdeg
    omega
  have hΔ0 : 4 * I ^ 3 - J ^ 2 ≠ 0 := by
    intro h0
    have : weierstrassJ I J = 0 := by simp [weierstrassJ, h0]
    simp [ratFuncDegree, this] at hdeg
    omega
  exact ⟨hI0, hΔ0, isCoprime_of_weierstrass_j_degree_eq hn hI hJ hdeg,
    weierstrass_degree_eq_or_of_j_degree_eq hI hJ hdeg⟩

/-- In characteristic zero, coprimality of `I` and `J` transfers to the short Weierstrass
polynomials `A = -27 * I` and `B = -27 * J`, preserving degree bounds, sharpness, and nonvanishing
of the short Weierstrass discriminant `4 A³ + 27 B²`. -/
theorem shortWeierstrass_polys_of_j_degree_eq [CharZero k] {I J : k[X]} {n : ℕ} (hn : 0 < n)
    (hI : I.natDegree ≤ 4 * n) (hJ : J.natDegree ≤ 6 * n)
    (hdeg : ratFuncDegree (weierstrassJ I J) = 12 * n) :
    let A : k[X] := C (-27) * I
    let B : k[X] := C (-27) * J
    A.natDegree ≤ 4 * n ∧ B.natDegree ≤ 6 * n ∧
      IsCoprime A B ∧
      (A.natDegree = 4 * n ∨ B.natDegree = 6 * n) ∧
      4 * A ^ 3 + 27 * B ^ 2 ≠ 0 := by
  obtain ⟨_, hΔ0, hcop, hsharp⟩ := weierstrass_degree_sharpness hn hI hJ hdeg
  have h27 : IsUnit (-27 : k) := isUnit_iff_ne_zero.mpr (by norm_num)
  have hAdeg : (C (-27 : k) * I).natDegree = I.natDegree := natDegree_C_mul_of_isUnit h27 I
  have hBdeg : (C (-27 : k) * J).natDegree = J.natDegree := natDegree_C_mul_of_isUnit h27 J
  have hcopC (p : k[X]) : IsCoprime (C (-27 : k)) p :=
    ⟨C (-27 : k)⁻¹, 0, by simp [← C_mul]⟩
  have hcopAB : IsCoprime (C (-27 : k) * I) (C (-27 : k) * J) := by
    have h1 : IsCoprime (C (-27 : k) * I) J := (hcopC J).mul_left hcop
    exact (hcopC (C (-27 : k) * I)).symm.mul_right h1
  have hdisc : 4 * (C (-27 : k) * I) ^ 3 + 27 * (C (-27 : k) * J) ^ 2 ≠ 0 := by
    have heq : 4 * (C (-27 : k) * I) ^ 3 + 27 * (C (-27 : k) * J) ^ 2 =
        C (-19683 : k) * (4 * I ^ 3 - J ^ 2) := by
      simp only [C_neg, C_ofNat]
      ring
    rw [heq]
    exact mul_ne_zero (C_ne_zero.mpr (by norm_num)) hΔ0
  exact ⟨hAdeg.le.trans hI, hBdeg.le.trans hJ, hcopAB, by rwa [hAdeg, hBdeg], hdisc⟩

/-- When `0 < n`, sharpness `A.natDegree = 4 * n ∨ B.natDegree = 6 * n` ensures that at least one
of the degree-reversed polynomials `reflect (4 * n) A` or `reflect (6 * n) B` has nonzero constant
term (and hence evaluates to a unit at the infinity coordinate `t⁻¹`). -/
theorem reflected_coeff_zero_ne_zero_or {A B : k[X]} {n : ℕ} (hn : 0 < n)
    (hsharp : A.natDegree = 4 * n ∨ B.natDegree = 6 * n) :
    (reflect (4 * n) A).coeff 0 ≠ 0 ∨ (reflect (6 * n) B).coeff 0 ≠ 0 := by
  rcases hsharp with hA | hB
  · left
    have hAz : A ≠ 0 := by
      intro hz
      rw [hz, natDegree_zero] at hA
      omega
    rw [coeff_reflect, revAt_le (Nat.zero_le _), Nat.sub_zero, ← hA]
    exact leadingCoeff_ne_zero.mpr hAz
  · right
    have hBz : B ≠ 0 := by
      intro hz
      rw [hz, natDegree_zero] at hB
      omega
    rw [coeff_reflect, revAt_le (Nat.zero_le _), Nat.sub_zero, ← hB]
    exact leadingCoeff_ne_zero.mpr hBz

/-- Bundled package unifying Leaves 1–3 (`QuarticFiber`, `QuarticJacobian`, `WeierstrassDegree`):
a nonsingular binary quartic `f` over a characteristic-zero field `K` together with polynomial
Weierstrass invariants `(I, J)` attaining `j`-degree `12 * n` (`0 < n`). -/
structure QuarticJacobianDegreePackage (K : Type*) [Field K] [CharZero K] where
  /-- Nonsingular binary quartic defining the genus-one double cover. -/
  f : BinaryQuartic K
  /-- Nonvanishing discriminant of the binary quartic. -/
  disc_ne_zero : f.disc ≠ 0
  /-- Polynomial invariant `I(t)` of the Weierstrass family. -/
  invIPoly : K[X]
  /-- Polynomial invariant `J(t)` of the Weierstrass family. -/
  invJPoly : K[X]
  /-- Positive degree-weight parameter (`j`-degree `= 12 * n`). -/
  weight : ℕ
  /-- Positivity of the degree weight. -/
  weight_pos : 0 < weight
  /-- Degree bound `deg I ≤ 4 * weight`. -/
  invI_natDegree_le : invIPoly.natDegree ≤ 4 * weight
  /-- Degree bound `deg J ≤ 6 * weight`. -/
  invJ_natDegree_le : invJPoly.natDegree ≤ 6 * weight
  /-- Sharpness: the `j`-invariant rational function attains degree `12 * weight`. -/
  j_degree_eq : ratFuncDegree (weierstrassJ invIPoly invJPoly) = 12 * weight

namespace QuarticJacobianDegreePackage

variable {K : Type*} [Field K] [CharZero K]

/-- The quartic double-cover equation is irreducible. -/
theorem eq_irreducible (P : QuarticJacobianDegreePackage K) : Irreducible (equation P.f) :=
  irreducible_equation P.disc_ne_zero

/-- Short Weierstrass linear coefficient polynomial `A = -27 * I`. -/
def shortA (P : QuarticJacobianDegreePackage K) : K[X] := C (-27) * P.invIPoly

/-- Short Weierstrass constant coefficient polynomial `B = -27 * J`. -/
def shortB (P : QuarticJacobianDegreePackage K) : K[X] := C (-27) * P.invJPoly

/-- Complete geometric summary of the binary-quartic double cover and its degree-4 separable
Jacobian map into the short Weierstrass curve. -/
theorem cover_and_jacobian_summary (P : QuarticJacobianDegreePackage K)
    [Fact (Irreducible (equation P.f))] :
    genus K (FunctionField P.f) = 1 ∧
      Divisor.degree (infinityDivisor P.f) = 2 ∧
      0 ≤ infinityDivisor P.f ∧
      Module.finrank (RatFunc K) (FunctionField P.f) = 2 ∧
      max (jacobianX P.f).num.natDegree (jacobianX P.f).denom.natDegree = 4 ∧
      Transcendental K (jacobianX P.f) ∧
      (letI := (jacobianEmbedding P.disc_ne_zero).toRingHom.toAlgebra;
        Module.finrank (JacobianFunctionField P.f) (FunctionField P.f) = 4 ∧
        Algebra.IsSeparable (JacobianFunctionField P.f) (FunctionField P.f)) :=
  ⟨genus_eq_one P.disc_ne_zero, degree_infinityDivisor P.disc_ne_zero, infinityDivisor_nonneg,
    finrank_eq_two P.disc_ne_zero, jacobianX_degree P.disc_ne_zero,
    jacobianX_transcendental P.disc_ne_zero,
    ⟨jacobianEmbedding_finrank P.disc_ne_zero,
      jacobianEmbedding_isSeparable P.disc_ne_zero⟩⟩

/-- Complete degree, coprimality, sharpness, and reflection summary for the Weierstrass
invariants `(I, J)` and short-chart polynomials `(shortA, shortB)`. -/
theorem invariant_degree_and_reflection_summary (P : QuarticJacobianDegreePackage K) :
    P.invIPoly ≠ 0 ∧
      4 * P.invIPoly ^ 3 - P.invJPoly ^ 2 ≠ 0 ∧
      IsCoprime P.invIPoly P.invJPoly ∧
      IsCoprime P.shortA P.shortB ∧
      P.shortA.natDegree ≤ 4 * P.weight ∧
      P.shortB.natDegree ≤ 6 * P.weight ∧
      (P.shortA.natDegree = 4 * P.weight ∨ P.shortB.natDegree = 6 * P.weight) ∧
      4 * P.shortA ^ 3 + 27 * P.shortB ^ 2 ≠ 0 ∧
      ((reflect (4 * P.weight) P.shortA).coeff 0 ≠ 0 ∨
        (reflect (6 * P.weight) P.shortB).coeff 0 ≠ 0) := by
  obtain ⟨hI0, hΔ0, hcopIJ, -⟩ :=
    weierstrass_degree_sharpness P.weight_pos P.invI_natDegree_le P.invJ_natDegree_le P.j_degree_eq
  obtain ⟨hAdeg, hBdeg, hcopAB, hsharpAB, hdiscAB⟩ :=
    shortWeierstrass_polys_of_j_degree_eq P.weight_pos P.invI_natDegree_le P.invJ_natDegree_le
      P.j_degree_eq
  exact ⟨hI0, hΔ0, hcopIJ, hcopAB, hAdeg, hBdeg, hsharpAB, hdiscAB,
    reflected_coeff_zero_ne_zero_or P.weight_pos hsharpAB⟩

end QuarticJacobianDegreePackage

end WeierstrassDegreeAnalysis

end QuarticJacobianDegreeSection

/-! ### 2. Local Weierstrass Place Estimates, Mixed Derivations, Short Charts & Ruled Pole Test -/

section WeierstrassMixedPoleSection

open ExoticS4.Characters ExoticS4.Characters.QuarticFiber

section MixedDerivationAlgebra

variable {k F : Type*} [Field k] [Field F] [Algebra k F]

/-- The mixed derivation is antisymmetric in its two derivation arguments. -/
theorem mixedDerivation_antisymm (d c : Derivation k F F) (t : F) :
    mixedDerivation c d t = -mixedDerivation d c t := by
  ext f
  simp only [mixedDerivation_apply, neg_apply]
  ring

/-- The mixed derivation vanishes identically when the two derivations coincide. -/
theorem mixedDerivation_same (d : Derivation k F F) (t : F) :
    mixedDerivation d d t = 0 := by
  ext f
  simp only [mixedDerivation_apply, zero_apply]
  ring

/-- Left scalar multiplication pulls out of the mixed derivation. -/
theorem mixedDerivation_smul_left (a : F) (d c : Derivation k F F) (t : F) :
    mixedDerivation (a • d) c t = a • mixedDerivation d c t := by
  ext f
  simp [mixedDerivation_apply]
  ring

/-- Right scalar multiplication pulls out of the mixed derivation. -/
theorem mixedDerivation_smul_right (a : F) (d c : Derivation k F F) (t : F) :
    mixedDerivation d (a • c) t = a • mixedDerivation d c t := by
  ext f
  simp [mixedDerivation_apply]
  ring

/-- Adding a ground-field constant to the base coordinate preserves the mixed derivation. -/
theorem mixedDerivation_add_constant (d c : Derivation k F F) (t : F) (a : k) :
    mixedDerivation d c (t + algebraMap k F a) = mixedDerivation d c t := by
  ext f
  simp [mixedDerivation_apply]

/-- Product rule in the first (base-coordinate) slot of `mixedDerivation`. -/
theorem mixedDerivation_mul_first (d c : Derivation k F F) (t₁ t₂ : F) :
    mixedDerivation d c (t₁ * t₂) =
      t₁ • mixedDerivation d c t₂ + t₂ • mixedDerivation d c t₁ := by
  ext f
  simp [mixedDerivation_apply, d.leibniz, c.leibniz]
  ring

/-- Power rule in the first slot of `mixedDerivation`. -/
theorem mixedDerivation_pow_first (d c : Derivation k F F) (t : F) (n : ℕ) :
    mixedDerivation d c (t ^ n) = ((n : F) * t ^ (n - 1)) • mixedDerivation d c t := by
  ext f
  simp [mixedDerivation_apply, d.leibniz_pow, c.leibniz_pow]
  ring

/-- The mixed derivation kills every polynomial in its base coordinate `t`. -/
theorem mixedDerivation_aeval (d c : Derivation k F F) (t : F) (p : k[X]) :
    mixedDerivation d c t (aeval t p) = 0 := by
  rw [(mixedDerivation d c t).map_aeval, mixedDerivation_self, smul_zero]

/-- Multiplying the argument by a power of the base coordinate pulls out of `mixedDerivation`. -/
theorem mixedDerivation_mul_pow (d c : Derivation k F F) (t x : F) (m : ℕ) :
    mixedDerivation d c t (t ^ m * x) = t ^ m * mixedDerivation d c t x := by
  rw [(mixedDerivation d c t).leibniz, (mixedDerivation d c t).leibniz_pow, mixedDerivation_self]
  simp

/-- Multiplying the argument by an integer power of the base coordinate pulls out of
`mixedDerivation`. -/
theorem mixedDerivation_mul_zpow (d c : Derivation k F F) {t : F} (x : F) (m : ℤ) :
    mixedDerivation d c t (t ^ m * x) = t ^ m * mixedDerivation d c t x := by
  rw [(mixedDerivation d c t).leibniz, (mixedDerivation d c t).leibniz_zpow, mixedDerivation_self]
  simp

/-- Exact transformation of the short-Weierstrass differential coefficient `D_t x / y` under
inversion of the base coordinate `u = t⁻¹` and weighted rescaling `(x', y') = (u^(2n) x, u^(3n) y)`.
For `n ≥ 2`, the factor `-u ^ (n - 2)` is integral at every pole of `t`. -/
theorem mixedDerivation_inv_weighted_rescale (d c : Derivation k F F) {t x y : F} (ht : t ≠ 0)
    (hy : y ≠ 0) {n : ℕ} (hn : 2 ≤ n) :
    mixedDerivation d c t x / y =
      -(t⁻¹ ^ (n - 2)) *
        (mixedDerivation d c t⁻¹ (t⁻¹ ^ (2 * n) * x) / (t⁻¹ ^ (3 * n) * y)) := by
  have hu : t⁻¹ ≠ 0 := inv_ne_zero ht
  have h1 : mixedDerivation d c t⁻¹ (t⁻¹ ^ (2 * n) * x) =
      t⁻¹ ^ (2 * n) * mixedDerivation d c t⁻¹ x :=
    mixedDerivation_mul_pow d c t⁻¹ x (2 * n)
  have h2 : mixedDerivation d c t⁻¹ x = -t⁻¹ ^ 2 * mixedDerivation d c t x := by
    rw [mixedDerivation_inv]
    simp [smul_eq_mul]
  rw [h1, h2]
  have hpow : t⁻¹ ^ (n - 2) * (t⁻¹ ^ (2 * n) * t⁻¹ ^ 2) = t⁻¹ ^ (3 * n) := by
    rw [← pow_add, ← pow_add]
    congr 1
    omega
  have h3n : t⁻¹ ^ (3 * n) ≠ 0 := pow_ne_zero _ hu
  have hden : t⁻¹ ^ (3 * n) * y ≠ 0 := mul_ne_zero h3n hy
  rw [← mul_div_assoc, div_eq_div_iff hy hden]
  calc
    mixedDerivation d c t x * (t⁻¹ ^ (3 * n) * y) =
        mixedDerivation d c t x * (t⁻¹ ^ (n - 2) * (t⁻¹ ^ (2 * n) * t⁻¹ ^ 2) * y) := by
      rw [hpow]
    _ = -(t⁻¹ ^ (n - 2)) * (t⁻¹ ^ (2 * n) * (-t⁻¹ ^ 2 * mixedDerivation d c t x)) * y := by
      ring

/-- The kernel of a `k`-derivation `D : Derivation k F F` forms an `IntermediateField k F`. -/
def derivationKernelField (D : Derivation k F F) : IntermediateField k F where
  carrier := {a : F | D a = 0}
  mul_mem' {a b} ha hb := by
    change D (a * b) = 0
    rw [D.leibniz, ha, hb]
    simp
  one_mem' := by
    change D 1 = 0
    exact D.map_one_eq_zero
  add_mem' {a b} ha hb := by
    change D (a + b) = 0
    rw [map_add, ha, hb, add_zero]
  zero_mem' := by
    change D 0 = 0
    exact map_zero D
  inv_mem' {a} ha := by
    change D a⁻¹ = 0
    rw [D.leibniz_inv, ha]
    simp
  algebraMap_mem' r := by
    change D (algebraMap k F r) = 0
    exact D.map_algebraMap r

/-- Any `k`-derivation vanishing on `t` vanishes on the entire intermediate field `k⟮t⟯`. -/
theorem derivation_eq_zero_on_adjoin (D : Derivation k F F) {t : F} (ht : D t = 0)
    (a : k⟮t⟯) : D (a : F) = 0 := by
  have hle : k⟮t⟯ ≤ derivationKernelField D := by
    rw [IntermediateField.adjoin_simple_le_iff]
    exact ht
  exact hle a.property

/-- Upgrade a `k`-derivation `D` satisfying `D t = 0` to a `k⟮t⟯`-derivation `Derivation k⟮t⟯ F F`.
This allows applying `QuarticFiber.covariant_differential` over `k⟮t⟯` directly to
`mixedDerivation d c t`! -/
def derivationOverAdjoin (D : Derivation k F F) {t : F} (ht : D t = 0) :
    Derivation k⟮t⟯ F F where
  toFun := D
  map_add' := map_add D
  map_smul' a x := by
    change D ((a : F) * x) = (a : F) * D x
    rw [D.leibniz, derivation_eq_zero_on_adjoin D ht a]
    simp
  map_one_eq_zero' := D.map_one_eq_zero
  leibniz' := D.leibniz

@[simp] theorem derivationOverAdjoin_apply (D : Derivation k F F) {t : F} (ht : D t = 0) (x : F) :
    derivationOverAdjoin D ht x = D x := rfl

/-- In `RatFunc L`, replacing `parameterDerivation L` by the infinity-regular derivation
`-RatFunc.X ^ 2 • parameterDerivation L` multiplies the mixed derivation by `-RatFunc.X ^ 2`. -/
theorem mixedDerivation_inverseParameter {L : Type*} [Field L] [Algebra k L]
    (δ : Derivation k L L) (t x : RatFunc L) :
    mixedDerivation (-(RatFunc.X : RatFunc L) ^ 2 • (parameterDerivation L).restrictScalars k)
        (coefficientDerivation δ) t x =
      -(RatFunc.X : RatFunc L) ^ 2 *
        mixedDerivation ((parameterDerivation L).restrictScalars k)
          (coefficientDerivation δ) t x := by
  rw [mixedDerivation_smul_left]
  rfl

end MixedDerivationAlgebra

section LocalWeierstrassAndUniversalPlaceRegularity

variable {k L F : Type*} [Field k] [Field L] [Field F]
  [Algebra k L] [Algebra L F] [Algebra k F] [IsScalarTower k L F]

private theorem addVal_nat_eq_zero [CharZero L] (P : Place L F) {m : ℕ} (hm : m ≠ 0) :
    P.valuation.addVal (m : F) = 0 := by
  let : CharZero F := Algebra.charZero_of_charZero L F
  rw [place_addVal_eq_ord P _ (Nat.cast_ne_zero.mpr hm), ← map_natCast (algebraMap L F),
    P.ord_algebraMap]
  rfl

private theorem charZero_of_algebraMap_target {A B : Type*} [Field A] [Field B]
    [Algebra A B] [CharZero B] : CharZero A :=
  charZero_of_inj_zero fun n hn ↦
    Nat.cast_eq_zero.mp (by
      have h : algebraMap A B (n : A) = algebraMap A B 0 := congrArg (algebraMap A B) hn
      simpa only [map_natCast, map_zero] using h)

/-- At a place `P` where `0 ≤ P.ord t` and `A, B : k[X]` are coprime, at least one of
`aeval t A` or `aeval t B` is a `P`-unit whenever `t` is transcendental over `k` (even if one of
`A` or `B` happens to be zero). -/
theorem addVal_aeval_eq_zero_or_of_isCoprime (P : Place L F) {t : F}
    (ht : Transcendental k t) (htInt : 0 ≤ P.ord t) {A B : k[X]} (hcop : IsCoprime A B) :
    P.valuation.addVal (aeval t A) = 0 ∨ P.valuation.addVal (aeval t B) = 0 := by
  by_cases hA0 : A = 0
  · right
    rw [hA0, isCoprime_zero_left] at hcop
    obtain ⟨c, hc⟩ := Polynomial.isUnit_iff.mp hcop
    have hc0 : c ≠ 0 := hc.1.ne_zero
    rw [← hc.2, aeval_C, place_addVal_eq_ord P _ ((map_ne_zero (algebraMap k F)).mpr hc0)]
    rw [IsScalarTower.algebraMap_apply k L F, P.ord_algebraMap]
    rfl
  · by_cases hB0 : B = 0
    · left
      rw [hB0, isCoprime_zero_right] at hcop
      obtain ⟨c, hc⟩ := Polynomial.isUnit_iff.mp hcop
      have hc0 : c ≠ 0 := hc.1.ne_zero
      rw [← hc.2, aeval_C, place_addVal_eq_ord P _ ((map_ne_zero (algebraMap k F)).mpr hc0)]
      rw [IsScalarTower.algebraMap_apply k L F, P.ord_algebraMap]
      rfl
    · have hAt : aeval t A ≠ 0 := fun h ↦ hA0 ((transcendental_iff_injective.mp ht)
        (h.trans (map_zero _).symm))
      have hBt : aeval t B ≠ 0 := fun h ↦ hB0 ((transcendental_iff_injective.mp ht)
        (h.trans (map_zero _).symm))
      rcases ord_aeval_eq_zero_or_of_isCoprime P htInt hcop hAt hBt with hA | hB
      · left
        rw [place_addVal_eq_ord P _ hAt, hA]
        rfl
      · right
        rw [place_addVal_eq_ord P _ hBt, hB]
        rfl

/-- Local regularity on the integral chart `0 ≤ P.ord t` when `A, B : k[X]` are coprime and
`4 A³ + 27 B² ≠ 0`: handles both unit values `P.ord t = 0` (via `WeierstrassChart`) and positive
orders `0 < P.ord t` (via `WeierstrassPlace.weierstrass_differential_nonneg_of_unit_coefficient`
and `MixedDerivation.mixedDerivation_addVal_bound`). -/
theorem weierstrass_mixed_ord_nonneg_of_base_nonneg [IsAlgClosed k] [CharZero L]
    (P : Place L F) (d c : Derivation k F F) {t x y : F} (ht : Transcendental k t)
    (htInt : 0 ≤ P.ord t) (hy : y ≠ 0)
    (hd : ∀ f, 0 ≤ P.ord f → 0 ≤ P.ord (d f))
    (hc : ∀ f, 0 ≤ P.ord f → 0 ≤ P.ord (c f))
    (A B : k[X]) (hcop : IsCoprime A B) (hΔ : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0)
    (hcurve : y ^ 2 = x ^ 3 + aeval t A * x + aeval t B) :
    0 ≤ P.ord (mixedDerivation d c t x / y) := by
  have hunit : P.valuation.addVal (aeval t A) = 0 ∨ P.valuation.addVal (aeval t B) = 0 :=
    addVal_aeval_eq_zero_or_of_isCoprime P ht htInt hcop
  rcases eq_or_lt_of_le htInt with ht0 | htpos
  · have hΔt : 4 * (aeval t A) ^ 3 + 27 * (aeval t B) ^ 2 ≠ 0 := by
      have hev : aeval t (4 * A ^ 3 + 27 * B ^ 2) =
          4 * (aeval t A) ^ 3 + 27 * (aeval t B) ^ 2 := by
        simp only [map_add, map_mul, map_pow, map_ofNat]
      rw [← hev]
      intro hz
      exact hΔ ((transcendental_iff_injective.mp ht) (hz.trans (map_zero _).symm))
    exact weierstrass_chart_mixed_ord_nonneg P d c ht htInt hy hd hc A B hΔt hcurve
      (fun _ ↦ hunit) (fun hpos ↦ by omega)
  · let v := P.valuation.addVal
    let D := mixedDerivation d c t
    have haInt : 0 ≤ v (aeval t A) :=
      (place_addVal_nonneg_iff P _).mpr (ord_aeval_over_base_nonneg P htInt A)
    have hbInt : 0 ≤ v (aeval t B) :=
      (place_addVal_nonneg_iff P _).mpr (ord_aeval_over_base_nonneg P htInt B)
    have h2 : v (2 : F) = 0 := addVal_nat_eq_zero P (m := 2) (by decide)
    have h3 : v (3 : F) = 0 := addVal_nat_eq_zero P (m := 3) (by decide)
    have h6 : v (6 : F) = 0 := addVal_nat_eq_zero P (m := 6) (by decide)
    have hkeep (f : F) : v f ≤ v (D f) := by
      have hnonneg : (0 : WithTop ℤ) ≤ (↑(P.ord t - 1) : WithTop ℤ) := by
        exact_mod_cast (show 0 ≤ P.ord t - 1 by omega)
      exact (le_add_of_nonneg_right hnonneg).trans (mixedDerivation_addVal_bound P d c hd hc t f)
    have hdrop : v x - 1 ≤ v (D x) := by
      have h := mixedDerivation_addVal_bound P d c hd hc t x
      calc
        v x - 1 = v x + (↑(-1 : ℤ) : WithTop ℤ) := by rw [sub_eq_add_neg]; rfl
        _ ≤ v x + (↑(P.ord t - 1) : WithTop ℤ) := by gcongr; omega
        _ ≤ v (D x) := h
    apply (place_addVal_nonneg_iff P _).mp
    exact weierstrass_differential_nonneg_of_unit_coefficient v D
      (mixedDerivation_aeval d c t A) (mixedDerivation_aeval d c t B)
      hcurve hy h2 h3 h6 haInt hbInt hunit hdrop (fun _ ↦ ⟨hkeep _, hkeep _, hkeep _⟩)

/-- Local regularity at a pole of the base coordinate (`P.ord t < 0`) via degree reversal
`reflect (4*n) A`, `reflect (6*n) B` and weighted rescaling `(u^(2n) x, u^(3n) y)` (`u = t⁻¹`),
requiring `2 ≤ n` and sharpness `A.natDegree = 4 * n ∨ B.natDegree = 6 * n`. -/
theorem weierstrass_mixed_ord_nonneg_of_base_neg [CharZero L]
    (P : Place L F) (d c : Derivation k F F) {t x y : F}
    (htNeg : P.ord t < 0) (hy : y ≠ 0)
    (hd : ∀ f, 0 ≤ P.ord f → 0 ≤ P.ord (d f))
    (hc : ∀ f, 0 ≤ P.ord f → 0 ≤ P.ord (c f))
    {A B : k[X]} {n : ℕ} (hn : 2 ≤ n)
    (hAdeg : A.natDegree ≤ 4 * n) (hBdeg : B.natDegree ≤ 6 * n)
    (hsharp : A.natDegree = 4 * n ∨ B.natDegree = 6 * n)
    (hcurve : y ^ 2 = x ^ 3 + aeval t A * x + aeval t B) :
    0 ≤ P.ord (mixedDerivation d c t x / y) := by
  have ht0 : t ≠ 0 := by rintro rfl; simp at htNeg
  let u : F := t⁻¹
  have hu0 : u ≠ 0 := inv_ne_zero ht0
  have huPos : 0 < P.ord u := by
    rw [P.ord_inv]
    omega
  let x' : F := u ^ (2 * n) * x
  let y' : F := u ^ (3 * n) * y
  have hy' : y' ≠ 0 := mul_ne_zero (pow_ne_zero _ hu0) hy
  let A' : k[X] := reflect (4 * n) A
  let B' : k[X] := reflect (6 * n) B
  have hAeq : aeval u A' = u ^ (4 * n) * aeval t A := by
    have h := aeval_reflect_inv_mul_pow (F := F) ht0 hAdeg
    have htpow : t ^ (4 * n) ≠ 0 := pow_ne_zero _ ht0
    have hmul : u ^ (4 * n) * t ^ (4 * n) = 1 := by
      rw [← mul_pow, inv_mul_cancel₀ ht0, one_pow]
    calc
      aeval u A' = aeval u A' * (t ^ (4 * n) * u ^ (4 * n)) := by
        rw [mul_comm (t ^ (4 * n)), hmul, mul_one]
      _ = (aeval u A' * t ^ (4 * n)) * u ^ (4 * n) := by ring
      _ = aeval t A * u ^ (4 * n) := by rw [h]
      _ = u ^ (4 * n) * aeval t A := by ring
  have hBeq : aeval u B' = u ^ (6 * n) * aeval t B := by
    have h := aeval_reflect_inv_mul_pow (F := F) ht0 hBdeg
    have hmul : u ^ (6 * n) * t ^ (6 * n) = 1 := by
      rw [← mul_pow, inv_mul_cancel₀ ht0, one_pow]
    calc
      aeval u B' = aeval u B' * (t ^ (6 * n) * u ^ (6 * n)) := by
        rw [mul_comm (t ^ (6 * n)), hmul, mul_one]
      _ = (aeval u B' * t ^ (6 * n)) * u ^ (6 * n) := by ring
      _ = aeval t B * u ^ (6 * n) := by rw [h]
      _ = u ^ (6 * n) * aeval t B := by ring
  have hcurve' : y' ^ 2 = x' ^ 3 + aeval u A' * x' + aeval u B' := by
    dsimp only [x', y']
    rw [hAeq, hBeq]
    have hmul := congrArg (fun z ↦ u ^ (6 * n) * z) hcurve
    have h6 : u ^ (6 * n) = (u ^ (3 * n)) ^ 2 := by rw [← pow_mul]; congr 1; omega
    have h6a : u ^ (6 * n) = (u ^ (2 * n)) ^ 3 := by rw [← pow_mul]; congr 1; omega
    have h6b : u ^ (6 * n) = u ^ (4 * n) * u ^ (2 * n) := by rw [← pow_add]; congr 1; omega
    calc
      (u ^ (3 * n) * y) ^ 2 = u ^ (6 * n) * y ^ 2 := by rw [mul_pow, ← h6]
      _ = u ^ (6 * n) * (x ^ 3 + aeval t A * x + aeval t B) := hmul
      _ = (u ^ (2 * n) * x) ^ 3 + u ^ (4 * n) * aeval t A * (u ^ (2 * n) * x) +
            u ^ (6 * n) * aeval t B := by
        rw [mul_pow, ← h6a]
        linear_combination (aeval t A * x) * h6b
  have hunit' : P.valuation.addVal (aeval u A') = 0 ∨ P.valuation.addVal (aeval u B') = 0 := by
    have aeval_ne_zero_of_coeff_zero_ne_zero (Q : k[X]) (hQ0 : Q.coeff 0 ≠ 0) :
        aeval u Q ≠ 0 := by
      intro hz
      have hconst : aeval u Q = algebraMap k F (Q.coeff 0) + u * aeval u Q.divX := by
        have hdecomp := congrArg (aeval u) (X_mul_divX_add Q)
        simp only [map_add, map_mul, aeval_X, aeval_C] at hdecomp
        rw [← hdecomp, add_comm]
      rw [hz] at hconst
      have heq : algebraMap k F (Q.coeff 0) = -(u * aeval u Q.divX) := by
        linear_combination -hconst
      have hord0 : P.ord (algebraMap k F (Q.coeff 0)) = 0 := by
        rw [IsScalarTower.algebraMap_apply k L F, P.ord_algebraMap]
      by_cases hdiv : aeval u Q.divX = 0
      · rw [hdiv, mul_zero, neg_zero] at heq
        exact hQ0 ((algebraMap k F).injective (heq.trans (map_zero _).symm))
      · have hordPos : 0 < P.ord (-(u * aeval u Q.divX)) := by
          rw [P.ord_neg, P.ord_mul hu0 hdiv]
          have := ord_aeval_over_base_nonneg P huPos.le Q.divX
          omega
        rw [heq] at hord0
        omega
    rcases reflected_coeff_zero_ne_zero_or (by omega : 0 < n) hsharp with hA0 | hB0
    · left
      rw [place_addVal_eq_ord P _ (aeval_ne_zero_of_coeff_zero_ne_zero A' hA0),
        ord_aeval_over_base_eq_zero P huPos hA0]
      rfl
    · right
      rw [place_addVal_eq_ord P _ (aeval_ne_zero_of_coeff_zero_ne_zero B' hB0),
        ord_aeval_over_base_eq_zero P huPos hB0]
      rfl
  let v := P.valuation.addVal
  let D' := mixedDerivation d c u
  have haInt' : 0 ≤ v (aeval u A') :=
    (place_addVal_nonneg_iff P _).mpr (ord_aeval_over_base_nonneg P huPos.le A')
  have hbInt' : 0 ≤ v (aeval u B') :=
    (place_addVal_nonneg_iff P _).mpr (ord_aeval_over_base_nonneg P huPos.le B')
  have h2 : v (2 : F) = 0 := addVal_nat_eq_zero P (m := 2) (by decide)
  have h3 : v (3 : F) = 0 := addVal_nat_eq_zero P (m := 3) (by decide)
  have h6 : v (6 : F) = 0 := addVal_nat_eq_zero P (m := 6) (by decide)
  have hkeep' (f : F) : v f ≤ v (D' f) := by
    have hnonneg : (0 : WithTop ℤ) ≤ (↑(P.ord u - 1) : WithTop ℤ) := by
      exact_mod_cast (show 0 ≤ P.ord u - 1 by omega)
    exact (le_add_of_nonneg_right hnonneg).trans (mixedDerivation_addVal_bound P d c hd hc u f)
  have hdrop' : v x' - 1 ≤ v (D' x') := by
    have h := mixedDerivation_addVal_bound P d c hd hc u x'
    calc
      v x' - 1 = v x' + (↑(-1 : ℤ) : WithTop ℤ) := by rw [sub_eq_add_neg]; rfl
      _ ≤ v x' + (↑(P.ord u - 1) : WithTop ℤ) := by gcongr; omega
      _ ≤ v (D' x') := h
  have hreg' : 0 ≤ P.ord (D' x' / y') :=
    (place_addVal_nonneg_iff P _).mp
      (weierstrass_differential_nonneg_of_unit_coefficient v D'
        (mixedDerivation_aeval d c u A') (mixedDerivation_aeval d c u B')
        hcurve' hy' h2 h3 h6 haInt' hbInt' hunit' hdrop' (fun _ ↦ ⟨hkeep' _, hkeep' _, hkeep' _⟩))
  rw [mixedDerivation_inv_weighted_rescale d c ht0 hy hn]
  change 0 ≤ P.ord (-(u ^ (n - 2)) * (D' x' / y'))
  by_cases hq0 : D' x' / y' = 0
  · rw [hq0, mul_zero, P.ord_zero]
  · have hpow0 : -(u ^ (n - 2)) ≠ 0 := neg_ne_zero.mpr (pow_ne_zero _ hu0)
    rw [P.ord_mul hpow0 hq0, P.ord_neg, P.ord_pow]
    have : 0 ≤ (n - 2 : ℕ) * P.ord u := mul_nonneg (Nat.cast_nonneg _) huPos.le
    omega

/-- **Universal placewise regularity theorem:** at EVERY place `P : Place L F` (with no
restriction on `P.ord t`), the short-Weierstrass mixed differential `mixedDerivation d c t x / y`
is integral whenever `A, B : k[X]` are coprime, have degrees `≤ 4n, 6n` (`2 ≤ n`), attain at least
one degree bound, and have nonzero discriminant `4 A³ + 27 B² ≠ 0`. -/
theorem weierstrass_mixed_ord_nonneg_everywhere [IsAlgClosed k] [CharZero L]
    (P : Place L F) (d c : Derivation k F F) {t x y : F} (ht : Transcendental k t) (hy : y ≠ 0)
    (hd : ∀ f, 0 ≤ P.ord f → 0 ≤ P.ord (d f))
    (hc : ∀ f, 0 ≤ P.ord f → 0 ≤ P.ord (c f))
    {A B : k[X]} {n : ℕ} (hn : 2 ≤ n)
    (hAdeg : A.natDegree ≤ 4 * n) (hBdeg : B.natDegree ≤ 6 * n)
    (hcop : IsCoprime A B) (hsharp : A.natDegree = 4 * n ∨ B.natDegree = 6 * n)
    (hΔ : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0)
    (hcurve : y ^ 2 = x ^ 3 + aeval t A * x + aeval t B) :
    0 ≤ P.ord (mixedDerivation d c t x / y) := by
  by_cases htInt : 0 ≤ P.ord t
  · exact weierstrass_mixed_ord_nonneg_of_base_nonneg P d c ht htInt hy hd hc A B hcop hΔ hcurve
  · exact weierstrass_mixed_ord_nonneg_of_base_neg P d c (lt_of_not_ge htInt) hy hd hc hn hAdeg
      hBdeg hsharp hcurve

omit [Algebra k L] [IsScalarTower k L F] in
/-- Scaled base-zero regularity theorem bridging
`WeierstrassPlace.weierstrass_differential_nonneg_at_base_zero`,
`WeierstrassPlace.weierstrass_differential_nonneg_of_scaled`, and `MixedDerivation`. -/
theorem weierstrass_scaled_base_zero_ord_nonneg [CharZero L]
    (P : Place L F) (d c : Derivation k F F) {t x y : F}
    (htPos : 0 < P.ord t) (hy : y ≠ 0)
    (hd : ∀ f, 0 ≤ P.ord f → 0 ≤ P.ord (d f))
    (hc : ∀ f, 0 ≤ P.ord f → 0 ≤ P.ord (c f))
    {A B : k[X]}
    (hcurve : (t ^ 6 * y) ^ 2 =
      (t ^ 4 * x) ^ 3 + aeval t A * (t ^ 4 * x) + aeval t B)
    (hxScaled : 0 ≤ P.ord (t ^ 4 * x))
    (hAv : (↑(2 * P.ord t) : WithTop ℤ) ≤ P.valuation.addVal (aeval t A))
    (hBv : (↑(3 * P.ord t) : WithTop ℤ) ≤ P.valuation.addVal (aeval t B))
    (hsharp : P.valuation.addVal (aeval t A) = ↑(2 * P.ord t) ∨
      P.valuation.addVal (aeval t B) = ↑(3 * P.ord t)) :
    0 ≤ P.ord (mixedDerivation d c t x / y) := by
  have ht0 : t ≠ 0 := by rintro rfl; simp at htPos
  let v := P.valuation.addVal
  let D := mixedDerivation d c t
  have h2 : v (2 : F) = 0 := addVal_nat_eq_zero P (m := 2) (by decide)
  have h3 : v (3 : F) = 0 := addVal_nat_eq_zero P (m := 3) (by decide)
  have h6 : v (6 : F) = 0 := addVal_nat_eq_zero P (m := 6) (by decide)
  have hscaled : 0 ≤ v (D (t ^ 4 * x) / (t ^ 6 * y)) :=
    weierstrass_differential_nonneg_at_base_zero v D htPos
      (mixedDerivation_aeval d c t A) (mixedDerivation_aeval d c t B) hcurve
      (mul_ne_zero (pow_ne_zero 6 ht0) hy) ((place_addVal_nonneg_iff P _).mpr hxScaled)
      h2 h3 h6 hAv hBv hsharp
      (mixedDerivation_addVal_bound P d c hd hc t _)
      (mixedDerivation_addVal_bound P d c hd hc t _)
      (mixedDerivation_addVal_bound P d c hd hc t _)
  apply (place_addVal_nonneg_iff P _).mp
  exact weierstrass_differential_nonneg_of_scaled v D ht0 hy (mixedDerivation_self d c t)
    ((place_addVal_nonneg_iff P _).mpr htPos.le) hscaled

end LocalWeierstrassAndUniversalPlaceRegularity

section RuledPoleTestAndConstancy

variable {k L : Type*} [Field k] [Field L] [Algebra k L]

/-- **Ruled-surface pole test for Weierstrass families (Leaves 4, 5, 6, 7):**
Over `RatFunc L`, for every `k`-derivation `δ : Derivation k L L`, the mixed differential
`mixedDerivation (parameterDerivation L) (coefficientDerivation δ) t x / y` has no finite poles
and is regular after multiplying by `RatFunc.X ^ 2` at infinity, hence vanishes identically by
`ruledDifferentialCoeff_eq_zero`. -/
theorem ruled_weierstrass_mixed_eq_zero [IsAlgClosed k] [CharZero L]
    (δ : Derivation k L L) {t x y : RatFunc L} (ht : Transcendental k t) (hy : y ≠ 0)
    {A B : k[X]} {n : ℕ} (hn : 2 ≤ n)
    (hAdeg : A.natDegree ≤ 4 * n) (hBdeg : B.natDegree ≤ 6 * n)
    (hcop : IsCoprime A B) (hsharp : A.natDegree = 4 * n ∨ B.natDegree = 6 * n)
    (hΔ : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0)
    (hcurve : y ^ 2 = x ^ 3 + aeval t A * x + aeval t B) :
    mixedDerivation ((parameterDerivation L).restrictScalars k)
      (coefficientDerivation δ) t x / y = 0 := by
  let d : Derivation k (RatFunc L) (RatFunc L) := (parameterDerivation L).restrictScalars k
  let c : Derivation k (RatFunc L) (RatFunc L) := coefficientDerivation δ
  apply ruledDifferentialCoeff_eq_zero
  · intro q hq
    exact weierstrass_mixed_ord_nonneg_everywhere (Place.adicOfIrreducible hq) d c ht hy
      (parameterDerivation_ord_nonneg_finite hq) (coefficientDerivation_ord_nonneg_finite δ hq)
      hn hAdeg hBdeg hcop hsharp hΔ hcurve
  · let dInf : Derivation k (RatFunc L) (RatFunc L) := -(RatFunc.X : RatFunc L) ^ 2 • d
    have hinf : 0 ≤ (Place.infty L).ord (mixedDerivation dInf c t x / y) :=
      weierstrass_mixed_ord_nonneg_everywhere (Place.infty L) dInf c ht hy
        inverseParameterDerivation_ord_nonneg (coefficientDerivation_ord_nonneg_infty δ)
        hn hAdeg hBdeg hcop hsharp hΔ hcurve
    have heq : mixedDerivation dInf c t x / y =
        -(RatFunc.X ^ 2 * (mixedDerivation d c t x / y)) := by
      rw [mixedDerivation_inverseParameter]
      ring
    rw [heq, (Place.infty L).ord_neg] at hinf
    exact hinf

/-- **Unconditional Weierstrass constancy theorem (Leaves 4–7 + `MatchingSpreading`):**
Any rational curve `(t, x, y)` in `RatFunc L` lying on a short Weierstrass family
`y² = x³ + A(t) x + B(t)` with coprime sharp-degree coefficients (`2 ≤ n`, `4 A³ + 27 B² ≠ 0`),
`y ≠ 0`, and `AlgebraicIndependent k ![t, x]` must be constant in all three coordinates! -/
theorem weierstrass_coordinates_constant_of_degree_bounds [IsAlgClosed k] [CharZero L]
    {t x y : RatFunc L} (htx : AlgebraicIndependent k ![t, x]) (hy : y ≠ 0)
    {A B : k[X]} {n : ℕ} (hn : 2 ≤ n)
    (hAdeg : A.natDegree ≤ 4 * n) (hBdeg : B.natDegree ≤ 6 * n)
    (hcop : IsCoprime A B) (hsharp : A.natDegree = 4 * n ∨ B.natDegree = 6 * n)
    (hΔ : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0)
    (hcurve : y ^ 2 = x ^ 3 + aeval t A * x + aeval t B) :
    ∃ t₀ x₀ y₀ : L, t = RatFunc.C t₀ ∧ x = RatFunc.C x₀ ∧ y = RatFunc.C y₀ := by
  let : CharZero k := charZero_of_algebraMap_target (A := k) (B := L)
  have ht : Transcendental k t := htx.transcendental (0 : Fin 2)
  have hconst : ∃ t₀ x₀ : L, t = RatFunc.C t₀ ∧ x = RatFunc.C x₀ := by
    apply coordinates_constant_of_mixed_pole_test htx (inv_ne_zero hy)
    intro δ
    have hzero := ruled_weierstrass_mixed_eq_zero δ ht hy hn hAdeg hBdeg hcop hsharp hΔ hcurve
    have hb : y⁻¹ * (parameterDerivation L t * coefficientDerivation δ x -
        parameterDerivation L x * coefficientDerivation δ t) = 0 := by
      have : y⁻¹ * (parameterDerivation L t * coefficientDerivation δ x -
          parameterDerivation L x * coefficientDerivation δ t) =
          mixedDerivation ((parameterDerivation L).restrictScalars k)
            (coefficientDerivation δ) t x / y := by
        simp only [mixedDerivation_apply]
        change y⁻¹ * (parameterDerivation L t * coefficientDerivation δ x -
          parameterDerivation L x * coefficientDerivation δ t) =
          (parameterDerivation L t * coefficientDerivation δ x -
            coefficientDerivation δ t * parameterDerivation L x) / y
        ring
      rw [this, hzero]
    rw [hb]
    refine ⟨fun q hq ↦ by simp, by simp⟩
  obtain ⟨t₀, x₀, rfl, rfl⟩ := hconst
  have hyDer : parameterDerivation L y = 0 := by
    have hsq := congrArg (parameterDerivation L) hcurve
    have hC (p : k[X]) : parameterDerivation L (aeval (RatFunc.C t₀) p) = 0 := by
      have hres := ((parameterDerivation L).restrictScalars k).map_aeval p (RatFunc.C t₀)
      change parameterDerivation L (aeval (RatFunc.C t₀) p) =
        aeval (RatFunc.C t₀) p.derivative • parameterDerivation L (RatFunc.C t₀) at hres
      rw [hres, parameterDerivation_C, smul_zero]
    simp only [map_add, (parameterDerivation L).leibniz_pow, (parameterDerivation L).leibniz,
      parameterDerivation_C, hC, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, Nat.reduceSub,
      pow_one, mul_zero, add_zero] at hsq
    have h2 : (2 : RatFunc L) ≠ 0 := by norm_num
    exact (mul_eq_zero.mp ((mul_eq_zero.mp hsq).resolve_left h2)).resolve_left hy
  obtain ⟨y₀, rfl⟩ := (parameterDerivation_eq_zero_iff L y).mp hyDer
  exact ⟨t₀, x₀, y₀, rfl, rfl, rfl⟩

/-- **Weierstrass constancy from `j`-degree `12 * n` (`2 ≤ n`) (Leaves 3–7):**
Directly connects `WeierstrassDegree` (`weierstrassJ I J` attaining degree `12 * n`) to the
constancy of every algebraically independent rational curve `(t, x, y)` on
`y² = x³ - 27 I(t) x - 27 J(t)`. -/
theorem weierstrass_coordinates_constant_of_j_degree_eq [IsAlgClosed k] [CharZero L]
    {t x y : RatFunc L} (htx : AlgebraicIndependent k ![t, x]) (hy : y ≠ 0)
    {I J : k[X]} {n : ℕ} (hn : 2 ≤ n)
    (hI : I.natDegree ≤ 4 * n) (hJ : J.natDegree ≤ 6 * n)
    (hdeg : ratFuncDegree (weierstrassJ I J) = 12 * n)
    (hcurve : y ^ 2 = x ^ 3 - 27 * aeval t I * x - 27 * aeval t J) :
    ∃ t₀ x₀ y₀ : L, t = RatFunc.C t₀ ∧ x = RatFunc.C x₀ ∧ y = RatFunc.C y₀ := by
  let : CharZero k := charZero_of_algebraMap_target (A := k) (B := L)
  obtain ⟨hAdeg, hBdeg, hcopAB, hsharpAB, hdiscAB⟩ :=
    shortWeierstrass_polys_of_j_degree_eq (by omega : 0 < n) hI hJ hdeg
  have hcurve' : y ^ 2 = x ^ 3 + aeval t (C (-27) * I) * x + aeval t (C (-27) * J) := by
    simp only [map_mul, map_neg, map_ofNat]
    linear_combination hcurve
  exact weierstrass_coordinates_constant_of_degree_bounds htx hy hn hAdeg hBdeg hcopAB hsharpAB
    hdiscAB hcurve'

/-- **Flagship Binary-Quartic Non-Uniruledness Theorem (Leaves 1–7 Unified!):**
Let `f : BinaryQuartic k⟮t⟯` be a binary quartic over `k⟮t⟯ ⊂ RatFunc L` whose invariants satisfy
`f.invI = aeval t I` and `f.invJ = aeval t J` for polynomial invariants `I, J : k[X]` attaining
`j`-degree `12 * n` (`2 ≤ n`). Then any `RatFunc L`-point `(t, u, w)` on the quartic double cover
`w² = aeval u f.dehomogenize` with `AlgebraicIndependent k ![t, u]`, `w ≠ 0`, and nonvanishing
sextic covariant `aeval u (sextic f) ≠ 0` is constant in all three coordinates `(t, u, w)`.

The proof routes the quartic point through `QuarticJacobian.covariant_point` and
`QuarticJacobian.covariant_differential` (using `derivationOverAdjoin`) onto the short Weierstrass
curve `y² = x³ - 27 I(t) x - 27 J(t)`, establishes global regularity of `D x / y = (2/3)(D u / w)`
via `WeierstrassDegree`, `WeierstrassPlace`, `MixedDerivation`, and `WeierstrassChart`, and
concludes constancy via `RuledDifferential` / `MatchingSpreading`. -/
theorem quartic_cover_coordinates_constant_of_j_degree_eq [IsAlgClosed k] [CharZero L]
    {t u w : RatFunc L} (htu : AlgebraicIndependent k ![t, u]) (hw : w ≠ 0)
    {I J : k[X]} {n : ℕ} (hn : 2 ≤ n)
    (hI : I.natDegree ≤ 4 * n) (hJ : J.natDegree ≤ 6 * n)
    (hdeg : ratFuncDegree (weierstrassJ I J) = 12 * n)
    (f : BinaryQuartic k⟮t⟯)
    (hfI : (f.invI : RatFunc L) = aeval t I)
    (hfJ : (f.invJ : RatFunc L) = aeval t J)
    (hcover : w ^ 2 = aeval u f.dehomogenize)
    (hsext : aeval u (sextic f) ≠ 0) :
    ∃ t₀ u₀ w₀ : L, t = RatFunc.C t₀ ∧ u = RatFunc.C u₀ ∧ w = RatFunc.C w₀ := by
  let : CharZero k := charZero_of_algebraMap_target (A := k) (B := L)
  let : CharZero k⟮t⟯ :=
    charZero_of_injective_algebraMap (algebraMap k k⟮t⟯).injective
  have ht : Transcendental k t := htu.transcendental (0 : Fin 2)
  obtain ⟨hAdeg, hBdeg, hcopAB, hsharpAB, hdiscAB⟩ :=
    shortWeierstrass_polys_of_j_degree_eq (by omega : 0 < n) hI hJ hdeg
  let Xc : RatFunc L := 3 / 4 * aeval u (hessian f) / w ^ 2
  let Yc : RatFunc L := 9 / 8 * aeval u (sextic f) / w ^ 3
  have hYc : Yc ≠ 0 := by
    dsimp only [Yc]
    exact div_ne_zero (mul_ne_zero (by norm_num) hsext) (pow_ne_zero 3 hw)
  have hweier : Yc ^ 2 = Xc ^ 3 + aeval t (C (-27) * I) * Xc + aeval t (C (-27) * J) := by
    have hpt := covariant_point (aeval (R := k⟮t⟯) u) f hw hcover
    change Yc ^ 2 = Xc ^ 3 - 27 * (f.invI : RatFunc L) * Xc - 27 * (f.invJ : RatFunc L) at hpt
    rw [hfI, hfJ] at hpt
    simp only [map_mul, map_neg, map_ofNat]
    linear_combination hpt
  have hconst : ∃ t₀ u₀ : L, t = RatFunc.C t₀ ∧ u = RatFunc.C u₀ := by
    apply coordinates_constant_of_mixed_pole_test htu
      (div_ne_zero (by norm_num : (2 / 3 : RatFunc L) ≠ 0) hw)
    intro δ
    let d : Derivation k (RatFunc L) (RatFunc L) := (parameterDerivation L).restrictScalars k
    let c : Derivation k (RatFunc L) (RatFunc L) := coefficientDerivation δ
    let D : Derivation k (RatFunc L) (RatFunc L) := mixedDerivation d c t
    let Dkt : Derivation k⟮t⟯ (RatFunc L) (RatFunc L) :=
      derivationOverAdjoin D (mixedDerivation_self d c t)
    have hzero : D Xc / Yc = 0 :=
      ruled_weierstrass_mixed_eq_zero δ ht hYc hn hAdeg hBdeg hcopAB hsharpAB hdiscAB hweier
    have hrat : D Xc / Yc = (2 / 3 : RatFunc L) * (D u / w) :=
      covariant_differential_ratio f Dkt hw hcover hYc
    have hb : (2 / 3 / w) * (parameterDerivation L t * coefficientDerivation δ u -
        parameterDerivation L u * coefficientDerivation δ t) = 0 := by
      have heq : (2 / 3 / w) * (parameterDerivation L t * coefficientDerivation δ u -
          parameterDerivation L u * coefficientDerivation δ t) =
          (2 / 3 : RatFunc L) * (D u / w) := by
        simp only [D, d, c, mixedDerivation_apply]
        change (2 / 3 / w) * (parameterDerivation L t * coefficientDerivation δ u -
            parameterDerivation L u * coefficientDerivation δ t) =
          (2 / 3 : RatFunc L) * ((parameterDerivation L t * coefficientDerivation δ u -
            coefficientDerivation δ t * parameterDerivation L u) / w)
        ring
      rw [heq, ← hrat, hzero]
    rw [hb]
    refine ⟨fun q hq ↦ by simp, by simp⟩
  obtain ⟨t₀, u₀, ht₀, hu₀⟩ := hconst
  let dParKt : Derivation k⟮t⟯ (RatFunc L) (RatFunc L) :=
    derivationOverAdjoin ((parameterDerivation L).restrictScalars k) (by
      change parameterDerivation L t = 0; rw [ht₀, parameterDerivation_C])
  have hwDer : parameterDerivation L w = 0 := by
    have hsq := congrArg dParKt hcover
    have huDer : dParKt u = 0 := by
      change parameterDerivation L u = 0
      rw [hu₀, parameterDerivation_C]
    simp only [dParKt.leibniz_pow, dParKt.map_aeval, huDer, smul_eq_mul, nsmul_eq_mul,
      Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_zero] at hsq
    change (2 : RatFunc L) * (w * parameterDerivation L w) = 0 at hsq
    have h2 : (2 : RatFunc L) ≠ 0 := by norm_num
    exact (mul_eq_zero.mp ((mul_eq_zero.mp hsq).resolve_left h2)).resolve_left hw
  obtain ⟨w₀, hw₀⟩ := (parameterDerivation_eq_zero_iff L w).mp hwDer
  exact ⟨t₀, u₀, w₀, ht₀, hu₀, hw₀⟩

/-- Bundled package unifying Leaves 4–7 (`WeierstrassPlace`, `MixedDerivation`,
`WeierstrassChart`, `RuledDifferential`) together with sharp-degree invariants from Leaf 3
(`WeierstrassDegree`): supplies universal placewise regularity, ruled-surface pole vanishing,
Weierstrass constancy, and binary-quartic non-uniruledness. -/
structure WeierstrassMixedPolePackage (k L : Type*) [Field k] [IsAlgClosed k] [Field L]
    [CharZero L] [Algebra k L] where
  /-- Polynomial invariant `I(t)` over `k`. -/
  invIPoly : k[X]
  /-- Polynomial invariant `J(t)` over `k`. -/
  invJPoly : k[X]
  /-- Degree-weight parameter (`2 ≤ weight`, `j`-degree `= 12 * weight`). -/
  weight : ℕ
  /-- Lower bound `2 ≤ weight` needed for the infinity-chart scaling factor `t⁻¹ ^ (weight - 2)`.
  -/
  two_le_weight : 2 ≤ weight
  /-- Degree bound `deg I ≤ 4 * weight`. -/
  invI_natDegree_le : invIPoly.natDegree ≤ 4 * weight
  /-- Degree bound `deg J ≤ 6 * weight`. -/
  invJ_natDegree_le : invJPoly.natDegree ≤ 6 * weight
  /-- Sharpness of the `j`-invariant degree `= 12 * weight`. -/
  j_degree_eq : ratFuncDegree (weierstrassJ invIPoly invJPoly) = 12 * weight

namespace WeierstrassMixedPolePackage

variable {k L : Type*} [Field k] [IsAlgClosed k] [Field L] [CharZero L] [Algebra k L]

/-- Short-chart linear coefficient `A = -27 * I`. -/
def shortA (P : WeierstrassMixedPolePackage k L) : k[X] := C (-27) * P.invIPoly

/-- Short-chart constant coefficient `B = -27 * J`. -/
def shortB (P : WeierstrassMixedPolePackage k L) : k[X] := C (-27) * P.invJPoly

/-- At any place `P_val : Place L F` and any pair of valuation-preserving derivations `(d, c)`,
the mixed short-Weierstrass differential is integral everywhere on `F`. -/
theorem placewise_regularity (P : WeierstrassMixedPolePackage k L)
    {F : Type*} [Field F] [Algebra L F] [Algebra k F] [IsScalarTower k L F]
    (vP : Place L F) (d c : Derivation k F F) {t x y : F}
    (ht : Transcendental k t) (hy : y ≠ 0)
    (hd : ∀ f, 0 ≤ vP.ord f → 0 ≤ vP.ord (d f))
    (hc : ∀ f, 0 ≤ vP.ord f → 0 ≤ vP.ord (c f))
    (hcurve : y ^ 2 = x ^ 3 - 27 * aeval t P.invIPoly * x - 27 * aeval t P.invJPoly) :
    0 ≤ vP.ord (mixedDerivation d c t x / y) := by
  let : CharZero k := charZero_of_algebraMap_target (A := k) (B := L)
  obtain ⟨hAdeg, hBdeg, hcopAB, hsharpAB, hdiscAB⟩ :=
    shortWeierstrass_polys_of_j_degree_eq (by have := P.two_le_weight; omega)
      P.invI_natDegree_le P.invJ_natDegree_le P.j_degree_eq
  have hcurve' : y ^ 2 = x ^ 3 + aeval t P.shortA * x + aeval t P.shortB := by
    simp only [shortA, shortB, map_mul, map_neg, map_ofNat]
    linear_combination hcurve
  exact weierstrass_mixed_ord_nonneg_everywhere vP d c ht hy hd hc P.two_le_weight hAdeg hBdeg
    hcopAB hsharpAB hdiscAB hcurve'

/-- Over `RatFunc L`, every coefficient derivation yields a vanishing mixed Weierstrass
differential coefficient. -/
theorem ruled_mixed_vanishing (P : WeierstrassMixedPolePackage k L)
    (δ : Derivation k L L) {t x y : RatFunc L} (ht : Transcendental k t) (hy : y ≠ 0)
    (hcurve : y ^ 2 = x ^ 3 - 27 * aeval t P.invIPoly * x - 27 * aeval t P.invJPoly) :
    mixedDerivation ((parameterDerivation L).restrictScalars k)
      (coefficientDerivation δ) t x / y = 0 := by
  let : CharZero k := charZero_of_algebraMap_target (A := k) (B := L)
  obtain ⟨hAdeg, hBdeg, hcopAB, hsharpAB, hdiscAB⟩ :=
    shortWeierstrass_polys_of_j_degree_eq (by have := P.two_le_weight; omega)
      P.invI_natDegree_le P.invJ_natDegree_le P.j_degree_eq
  have hcurve' : y ^ 2 = x ^ 3 + aeval t P.shortA * x + aeval t P.shortB := by
    simp only [shortA, shortB, map_mul, map_neg, map_ofNat]
    linear_combination hcurve
  exact ruled_weierstrass_mixed_eq_zero δ ht hy P.two_le_weight hAdeg hBdeg hcopAB hsharpAB
    hdiscAB hcurve'

/-- Unconditional constancy on the short Weierstrass surface. -/
theorem weierstrass_constant (P : WeierstrassMixedPolePackage k L)
    {t x y : RatFunc L} (htx : AlgebraicIndependent k ![t, x]) (hy : y ≠ 0)
    (hcurve : y ^ 2 = x ^ 3 - 27 * aeval t P.invIPoly * x - 27 * aeval t P.invJPoly) :
    ∃ t₀ x₀ y₀ : L, t = RatFunc.C t₀ ∧ x = RatFunc.C x₀ ∧ y = RatFunc.C y₀ :=
  weierstrass_coordinates_constant_of_j_degree_eq htx hy P.two_le_weight
    P.invI_natDegree_le P.invJ_natDegree_le P.j_degree_eq hcurve

/-- Unconditional constancy on any binary-quartic double cover with invariants `(invIPoly,
invJPoly)`. -/
theorem quartic_cover_constant (P : WeierstrassMixedPolePackage k L)
    {t u w : RatFunc L} (htu : AlgebraicIndependent k ![t, u]) (hw : w ≠ 0)
    (f : BinaryQuartic k⟮t⟯)
    (hfI : (f.invI : RatFunc L) = aeval t P.invIPoly)
    (hfJ : (f.invJ : RatFunc L) = aeval t P.invJPoly)
    (hcover : w ^ 2 = aeval u f.dehomogenize)
    (hsext : aeval u (sextic f) ≠ 0) :
    ∃ t₀ u₀ w₀ : L, t = RatFunc.C t₀ ∧ u = RatFunc.C u₀ ∧ w = RatFunc.C w₀ :=
  quartic_cover_coordinates_constant_of_j_degree_eq htu hw P.two_le_weight
    P.invI_natDegree_le P.invJ_natDegree_le P.j_degree_eq f hfI hfJ hcover hsext

end WeierstrassMixedPolePackage

end RuledPoleTestAndConstancy

end WeierstrassMixedPoleSection

/-! ### 3. Varying-Prime & Two-Prime Double-Twist Curves, Torsion Fibers & Specialization -/

section VaryingPrimePeripheralSection

open ExoticS4.Characters ExoticS4.Characters.DoubleTwist

section PeripheralRepresentationInvariants

variable {K : Type*} [Field K] {n m : ℤ}

/-- A peripheral representation has regular meridians: both `tr u ^ 2 ≠ 4` and `tr v ^ 2 ≠ 4`. -/
theorem peripheral_meridian_trace_sq_ne_four (x : PeripheralRepresentation K n m) :
    SL2.tr x.u ^ 2 ≠ 4 ∧ SL2.tr x.v ^ 2 ≠ 4 := by
  have hu : SL2.tr x.u ^ 2 ≠ 4 := by
    intro h
    have hsub : SL2.tr x.u ^ 2 - 4 = 0 := sub_eq_zero.mpr h
    have hq := x.quotient
    rw [hsub, div_zero] at hq
    exact x.nonzero hq.symm
  exact ⟨hu, x.equalTrace ▸ hu⟩

/-- The `m`-th longitude power in a peripheral representation is regular (`tr ^ 2 ≠ 4`). -/
theorem peripheral_longitude_trace_sq_ne_four (x : PeripheralRepresentation K n m) :
    SL2.tr ((w x.v x.u ^ n * w x.u x.v ^ n) ^ m) ^ 2 ≠ 4 := by
  intro h
  have hsub : SL2.tr ((w x.v x.u ^ n * w x.u x.v ^ n) ^ m) ^ 2 - 4 = 0 := sub_eq_zero.mpr h
  have hq := x.quotient
  rw [hsub, zero_div] at hq
  exact x.nonzero hq.symm

/-- The two meridians of a peripheral representation do not commute and are distinct, non-scalar
elements of `SL₂(K)`. -/
theorem peripheral_not_commute_and_ne (x : PeripheralRepresentation K n m) :
    x.u * x.v ≠ x.v * x.u ∧ x.u ≠ x.v ∧ x.u ≠ 1 ∧ x.v ≠ 1 := by
  have hnc : x.u * x.v ≠ x.v * x.u := by
    intro hcomm
    have h1 : x.u * x.v * x.u⁻¹ * x.v⁻¹ = 1 := by
      rw [hcomm]
      group
    apply x.irreducible
    rw [h1, SL2.tr_one]
  refine ⟨hnc, fun h ↦ hnc (by rw [h]), fun h ↦ hnc (by simp [h]), fun h ↦ hnc (by simp [h])⟩

/-- Over an algebraically closed characteristic-zero field, the meridian of any peripheral
representation has distinct nonzero eigenvalues `q, q⁻¹` with `q + q⁻¹ = tr u`. -/
theorem peripheral_exists_meridian_eigenvalue [IsAlgClosed K] [CharZero K]
    (x : PeripheralRepresentation K n m) :
    ∃ q : K, q ≠ 0 ∧ q ^ 2 ≠ 1 ∧ q + q⁻¹ = SL2.tr x.u :=
  x.isPeripheralPoint.exists_meridian_eigenvalue

/-- The peripheral point coordinates `(c, h)` occupy entries `2` and `3` of
`auxiliaryCoordinates x.u x.v x.h`. -/
theorem auxiliaryCoordinates_peripheral_entries (x : PeripheralRepresentation K n m) :
    auxiliaryCoordinates x.u x.v x.h 0 = SL2.tr (w x.u x.v) ∧
      auxiliaryCoordinates x.u x.v x.h 1 = SL2.tr (x.u * x.v⁻¹) ∧
      auxiliaryCoordinates x.u x.v x.h 2 = x.point.1 ∧
      auxiliaryCoordinates x.u x.v x.h 3 = x.point.2 :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Functoriality of `PeripheralRepresentation.map`: mapping by the identity homomorphism fixes
the matrices, longitude parameter, and peripheral point. -/
theorem peripheral_map_id (x : PeripheralRepresentation K n m) :
    (x.map (RingHom.id K)).u = x.u ∧
      (x.map (RingHom.id K)).v = x.v ∧
      (x.map (RingHom.id K)).h = x.h ∧
      (x.map (RingHom.id K)).point = x.point := by
  refine ⟨?_, ?_, rfl, ?_⟩
  · apply Subtype.ext; ext i j; rfl
  · apply Subtype.ext; ext i j; rfl
  · simp [PeripheralRepresentation.map_point]

/-- Functoriality of `PeripheralRepresentation.map` under composition of field homomorphisms. -/
theorem peripheral_map_comp {L F : Type*} [Field L] [Field F]
    (φ : K →+* L) (ψ : L →+* F) (x : PeripheralRepresentation K n m) :
    ((x.map φ).map ψ).u = (x.map (ψ.comp φ)).u ∧
      ((x.map φ).map ψ).v = (x.map (ψ.comp φ)).v ∧
      ((x.map φ).map ψ).h = (x.map (ψ.comp φ)).h ∧
      ((x.map φ).map ψ).point = (x.map (ψ.comp φ)).point := by
  refine ⟨?_, ?_, rfl, ?_⟩
  · apply Subtype.ext; ext i j; rfl
  · apply Subtype.ext; ext i j; rfl
  · simp [PeripheralRepresentation.map_point]

/-- Extending scalars commutes with `auxiliaryCoordinates`. -/
theorem peripheral_map_auxiliaryCoordinates {L : Type*} [Field L] (φ : K →+* L)
    (x : PeripheralRepresentation K n m) :
    auxiliaryCoordinates (x.map φ).u (x.map φ).v (x.map φ).h =
      fun i ↦ φ (auxiliaryCoordinates x.u x.v x.h i) := by
  funext i
  fin_cases i
  · exact x.map_wordTrace φ
  · change SL2.tr (SLmap φ x.u * (SLmap φ x.v)⁻¹) = φ (SL2.tr (x.u * x.v⁻¹))
    rw [← map_inv, ← map_mul]
    simp only [SL2.tr, Matrix.trace_fin_two, Matrix.SpecialLinearGroup.map_apply_coe,
      Matrix.map_apply, map_add]
  · change (x.map φ).point.1 = φ x.point.1
    rw [PeripheralRepresentation.map_point]
  · rfl

/-- Any peripheral point `(c, h)` has `c ^ 2 ≠ 4` and `h ≠ 0`. -/
theorem isPeripheralPoint_nondegenerate {z : K × K} (hz : IsPeripheralPoint n m z) :
    z.1 ^ 2 ≠ 4 ∧ z.2 ≠ 0 := by
  obtain ⟨_, _, _, _, _, _, hquot, hnz⟩ := hz
  refine ⟨fun h ↦ hnz ?_, hnz⟩
  have hsub : z.1 ^ 2 - 4 = 0 := sub_eq_zero.mpr h
  rw [hsub, div_zero] at hquot
  exact hquot.symm

end PeripheralRepresentationInvariants

section MultiPolynomialOpenDensity

variable {k : Type*} [Field k]

/-- **Multi-polynomial one-prime density (`VaryingPrimes`):**
Every finite collection `S` of nonzero bivariate polynomials in `(c, h)` is simultaneously
nonvanishing at a generic double-twist representation with transcendental word trace for an
arbitrarily large prime `p ≥ max 5 N`. -/
theorem exists_prime_genericRepresentation_finset [CharZero k] [IsAlgClosed k] (N : ℕ)
    (twist power : ℕ → ℤ) (htwist : ∀ p : ℕ, twist p = 2 * p ∨ twist p = -(2 * p))
    (hpower : ∀ p : ℕ, p.Prime → 5 ≤ p → power p ≠ 0)
    (S : Finset k[X][X]) (hS : ∀ P ∈ S, P ≠ 0) :
    ∃ p : ℕ, p.Prime ∧ N ≤ p ∧ 5 ≤ p ∧
      ∃ x : PeripheralRepresentation (SpecializationField k) (twist p) (power p),
        Transcendental k (SL2.tr (w x.u x.v)) ∧
          ∀ P ∈ S, P.aevalAeval x.point.1 x.point.2 ≠ 0 := by
  classical
  have hprod : (∏ P ∈ S, P) ≠ 0 := Finset.prod_ne_zero_iff.mpr hS
  obtain ⟨p, hp, hN, hp5, x, htr, hne⟩ :=
    exists_prime_genericRepresentation N twist power htwist hpower (∏ P ∈ S, P) hprod
  refine ⟨p, hp, hN, hp5, x, htr, fun P hP ↦ ?_⟩
  rw [map_prod] at hne
  exact Finset.prod_ne_zero_iff.mp hne P hP

/-- **Multi-polynomial two-prime generic density (`TwoPrimeCharacters`):**
Every finite collection `S` of nonzero 4-variable polynomials in `(c, C, h, H')` is simultaneously
nonvanishing at two generic double-twist representations over
`SpecializationField (SpecializationField k)` with distinct arbitrarily large primes `N ≤ p < q`
and transcendental word traces. -/
theorem exists_two_prime_genericRepresentations_finset [CharZero k] [IsAlgClosed k] (N : ℕ)
    (twist power : ℕ → ℤ) (htwist : ∀ p : ℕ, twist p = 2 * p ∨ twist p = -(2 * p))
    (hpower : ∀ p : ℕ, p.Prime → 5 ≤ p → power p ≠ 0)
    (S : Finset (MvPolynomial (Fin 4) k)) (hS : ∀ P ∈ S, P ≠ 0) :
    let K := SpecializationField (SpecializationField k)
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ N ≤ p ∧ 5 ≤ p ∧ p < q ∧
      ∃ (x : PeripheralRepresentation K (twist p) (power p))
        (y : PeripheralRepresentation K (twist q) (power q)),
        Transcendental k (SL2.tr (w x.u x.v)) ∧ Transcendental k (SL2.tr (w y.u y.v)) ∧
          ∀ P ∈ S, MvPolynomial.aeval ![x.point.1, y.point.1, x.point.2, y.point.2] P ≠ 0 := by
  classical
  have hprod : (∏ P ∈ S, P) ≠ 0 := Finset.prod_ne_zero_iff.mpr hS
  obtain ⟨p, q, hp, hq, hN, hp5, hpq, x, y, hx, hy, hne⟩ :=
    exists_two_prime_genericRepresentations N twist power htwist hpower (∏ P ∈ S, P) hprod
  refine ⟨p, q, hp, hq, hN, hp5, hpq, x, y, hx, hy, fun P hP ↦ ?_⟩
  rw [map_prod] at hne
  exact Finset.prod_ne_zero_iff.mp hne P hP

/-- **Multi-polynomial specialization of two peripheral points (`PeripheralSpecialization`):**
Any finite set of 4-variable polynomial open conditions satisfied by two peripheral points in an
extension `K / k` is simultaneously realized by peripheral points over the algebraically closed
ground field `k`. -/
theorem specialize_two_peripheralPoints_finset {K : Type*} [Field K] [Algebra k K] [IsAlgClosed k]
    {n m n' m' : ℤ} {z z' : K × K}
    (hz : IsPeripheralPoint n m z) (hz' : IsPeripheralPoint n' m' z')
    (S : Finset (MvPolynomial (Fin 4) k))
    (hS : ∀ P ∈ S, MvPolynomial.aeval ![z.1, z'.1, z.2, z'.2] P ≠ 0) :
    ∃ y y' : k × k, IsPeripheralPoint n m y ∧ IsPeripheralPoint n' m' y' ∧
      ∀ P ∈ S, MvPolynomial.aeval ![y.1, y'.1, y.2, y'.2] P ≠ 0 := by
  classical
  have hprod : MvPolynomial.aeval ![z.1, z'.1, z.2, z'.2] (∏ P ∈ S, P) ≠ 0 := by
    rw [map_prod]
    exact Finset.prod_ne_zero_iff.mpr hS
  obtain ⟨y, y', hy, hy', hne⟩ :=
    specialize_two_peripheralPoints hz hz' (∏ P ∈ S, P) hprod
  refine ⟨y, y', hy, hy', fun P hP ↦ ?_⟩
  rw [map_prod] at hne
  exact Finset.prod_ne_zero_iff.mp hne P hP

/-- **Multi-polynomial two-prime peripheral density over the ground field
(`TwoPrimeCharacters` + `PeripheralSpecialization`):**
Every finite collection of nonzero 4-variable polynomials is simultaneously nonvanishing at two
prime-twist peripheral points over `k` itself. -/
theorem exists_two_prime_peripheralPoints_over_base_finset [CharZero k] [IsAlgClosed k] (N : ℕ)
    (twist power : ℕ → ℤ) (htwist : ∀ p : ℕ, twist p = 2 * p ∨ twist p = -(2 * p))
    (hpower : ∀ p : ℕ, p.Prime → 5 ≤ p → power p ≠ 0)
    (S : Finset (MvPolynomial (Fin 4) k)) (hS : ∀ P ∈ S, P ≠ 0) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ N ≤ p ∧ 5 ≤ p ∧ p < q ∧
      ∃ z z' : k × k, IsPeripheralPoint (twist p) (power p) z ∧
        IsPeripheralPoint (twist q) (power q) z' ∧
        ∀ P ∈ S, MvPolynomial.aeval ![z.1, z'.1, z.2, z'.2] P ≠ 0 := by
  classical
  have hprod : (∏ P ∈ S, P) ≠ 0 := Finset.prod_ne_zero_iff.mpr hS
  obtain ⟨p, q, hp, hq, hN, hp5, hpq, z, z', hz, hz', hne⟩ :=
    exists_two_prime_peripheralPoints_over_base k N twist power htwist hpower (∏ P ∈ S, P) hprod
  refine ⟨p, q, hp, hq, hN, hp5, hpq, z, z', hz, hz', fun P hP ↦ ?_⟩
  rw [map_prod] at hne
  exact Finset.prod_ne_zero_iff.mp hne P hP

end MultiPolynomialOpenDensity

section TorsionFibersAndIntegralModels

/-- **Torsion fiber specialization on a transcendental finite-type domain (`TorsionFiber`):**
Given a finite-type `k`-domain `A` containing a transcendental element `s : A` and a finite set
`T : Finset A` of nonzero elements, there exist an arbitrarily large prime `p > max 2 N`, a
primitive `p`-th root `ζ : k`, and a `k`-algebra specialization `φ : A →ₐ[k] k` sending `s` to
`ζ + ζ⁻¹` while keeping every element of `T` nonzero. -/
theorem exists_torsion_trace_on_transcendental_domain {k A : Type*} [Field k] [CharZero k]
    [IsAlgClosed k] [CommRing A] [IsDomain A] [Algebra k A] [Algebra.FiniteType k A]
    {s : A} (hs : Transcendental k s) (T : Finset A) (hT : ∀ a ∈ T, a ≠ 0) (N : ℕ) :
    ∃ p : ℕ, p.Prime ∧ max 2 N < p ∧ ∃ ζ : k, IsPrimitiveRoot ζ p ∧
      ∃ φ : A →ₐ[k] k, φ s = ζ + ζ⁻¹ ∧ ∀ a ∈ T, φ a ≠ 0 := by
  let e : k[X] →ₐ[k] A := aeval s
  let : Algebra k[X] A := e.toRingHom.toAlgebra
  have : IsScalarTower k k[X] A := IsScalarTower.of_algebraMap_eq fun r ↦ (e.commutes r).symm
  have : Algebra.FiniteType k[X] A := Algebra.FiniteType.of_restrictScalars_finiteType k k[X] A
  obtain ⟨p, hp, hN, ζ, hζ, φ, hX, hT'⟩ := exists_torsion_trace_on_family
    (show Function.Injective (algebraMap k[X] A) from transcendental_iff_injective.mp hs) T hT N
  change φ (aeval s X) = ζ + ζ⁻¹ at hX
  exact ⟨p, hp, hN, ζ, hζ, φ, by simpa using hX, hT'⟩

/-- Packaged torsion specialization of a `PeripheralRepresentation` with transcendental word trace
(`TorsionFiber` + `PeripheralSpecialization` + `JointTorsionPoints.HasPeriodicWord`): produces a
ground-field `PeripheralRepresentation k n m` with periodic word of prime order `p > max 2 N`,
exact `orderOf (w a.u a.v) = p`, and all tests in `T` preserved. -/
theorem exists_periodic_peripheral_of_transcendental {k K : Type*} [Field k] [CharZero k]
    [IsAlgClosed k] [Field K] [Algebra k K] {n m : ℤ}
    (x : PeripheralRepresentation K n m) (hs : Transcendental k (SL2.tr (w x.u x.v)))
    (T : Finset (MvPolynomial (Fin 4) k))
    (hT : ∀ P ∈ T, MvPolynomial.aeval (auxiliaryCoordinates x.u x.v x.h) P ≠ 0) (N : ℕ) :
    ∃ p : ℕ, p.Prime ∧ max 2 N < p ∧ ∃ a : PeripheralRepresentation k n m,
      a.HasPeriodicWord p ∧ orderOf (w a.u a.v) = p ∧
        ∀ P ∈ T, MvPolynomial.aeval (auxiliaryCoordinates a.u a.v a.h) P ≠ 0 := by
  obtain ⟨p, hp, hN, ζ, hζ, u, v, h', heq, hrel, hirr, hquot, hnz, htr, hpow, hT'⟩ :=
    exists_torsion_peripheral_representation x.u x.v x.h x.equalTrace x.relator x.irreducible
      hs x.quotient x.nonzero T hT N
  let a : PeripheralRepresentation k n m := ⟨u, v, h', heq, hrel, hirr, hquot, hnz⟩
  have hper : a.HasPeriodicWord p := ⟨ζ, hζ, htr, hpow⟩
  exact ⟨p, hp, hN, a, hper, hper.orderOf_eq hp, hT'⟩

/-- Packaged periodic word existence for any fixed double-twist exponent `5 ≤ n.natAbs` and nonzero
longitude power `m ≠ 0` (`PeripheralSpecialization` + `JointTorsionPoints`). -/
theorem exists_periodic_peripheral_rep (k : Type*) [Field k] [CharZero k] [IsAlgClosed k]
    {n m : ℤ} (hn : 5 ≤ n.natAbs) (hm : m ≠ 0) (N : ℕ) :
    ∃ p : ℕ, p.Prime ∧ max 2 N < p ∧ ∃ a : PeripheralRepresentation k n m,
      a.HasPeriodicWord p ∧ orderOf (w a.u a.v) = p := by
  obtain ⟨p, hp, hN, ζ, hζ, u, v, heq, hrel, hirr, htr, hpow, hnz⟩ :=
    exists_periodic_word_representation k hn hm N
  let a : PeripheralRepresentation k n m :=
    ⟨u, v, (SL2.tr ((w v u ^ n * w u v ^ n) ^ m) ^ 2 - 4) / (SL2.tr u ^ 2 - 4),
      heq, hrel, hirr, rfl, hnz⟩
  have hper : a.HasPeriodicWord p := ⟨ζ, hζ, htr, hpow⟩
  exact ⟨p, hp, hN, a, hper, hper.orderOf_eq hp⟩

/-- Bridging `PeripheralSpecialization.exists_integral_peripheral_model` directly to
`PeriodicReduction.IsPeripheralReduction`: any specialization `φ : A →+* F` avoiding the integral
bad element `d ≠ 0` yields a peripheral representation `y` related to `x` by
`IsPeripheralReduction A φ x y`. -/
theorem exists_integral_model_with_reduction {K : Type u} [Field K] {n m : ℤ}
    (x : PeripheralRepresentation K n m) (A : Subalgebra ℤ K)
    (hu : ∀ i j, x.u.val i j ∈ A) (hv : ∀ i j, x.v.val i j ∈ A) (hh : x.h ∈ A) :
    ∃ d : A, d ≠ 0 ∧ ∀ (F : Type u) [Field F] (φ : A →+* F), φ d ≠ 0 →
      ∃ y : PeripheralRepresentation F n m, IsPeripheralReduction A φ x y := by
  obtain ⟨U, V, H, d, hU, hV, hH, hd, hspec⟩ :=
    exists_integral_peripheral_model x A hu hv hh
  refine ⟨d, hd, fun F _ φ hφ ↦ ?_⟩
  obtain ⟨y, hyu, hyv, hyh⟩ := hspec F φ hφ
  exact ⟨y, U, V, H, hU, hV, hH, hyu.symm, hyv.symm, hyh.symm⟩

/-- Bundled package unifying Leaves 8–11 (`VaryingPrimes`, `TwoPrimeCharacters`, `TorsionFiber`,
`PeripheralSpecialization`): a ground field `k`, twist/power prescriptions, prime lower bound `N`,
and a nonzero 4-variable peripheral open condition `P`, delivering simultaneous two-prime generic
transcendental representations and ground-field peripheral points. -/
structure VaryingPrimePeripheralPackage (k : Type*) [Field k] [CharZero k] [IsAlgClosed k] where
  /-- Lower bound on the first prime twist. -/
  primeBound : ℕ
  /-- Double-twist exponent prescription (`±2p`). -/
  twist : ℕ → ℤ
  /-- Longitude power prescription (nonzero for primes `p ≥ 5`). -/
  power : ℕ → ℤ
  /-- Verification that `twist p = ±2p`. -/
  twist_spec : ∀ p : ℕ, twist p = 2 * p ∨ twist p = -(2 * p)
  /-- Verification that `power p ≠ 0` for primes `p ≥ 5`. -/
  power_spec : ∀ p : ℕ, p.Prime → 5 ≤ p → power p ≠ 0
  /-- Prescribed nonzero 4-variable peripheral open condition on `(c, C, h, H')`. -/
  openPoly : MvPolynomial (Fin 4) k
  /-- Nonvanishing of the open condition polynomial. -/
  openPoly_ne_zero : openPoly ≠ 0

namespace VaryingPrimePeripheralPackage

variable {k : Type*} [Field k] [CharZero k] [IsAlgClosed k]

/-- Produces two distinct primes `primeBound ≤ p < q` (`5 ≤ p`) and generic transcendental
peripheral representations over `SpecializationField (SpecializationField k)` avoiding
`openPoly`. -/
theorem generic_two_prime_realization (P : VaryingPrimePeripheralPackage k) :
    let K := SpecializationField (SpecializationField k)
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ P.primeBound ≤ p ∧ 5 ≤ p ∧ p < q ∧
      ∃ (x : PeripheralRepresentation K (P.twist p) (P.power p))
        (y : PeripheralRepresentation K (P.twist q) (P.power q)),
        Transcendental k (SL2.tr (w x.u x.v)) ∧ Transcendental k (SL2.tr (w y.u y.v)) ∧
          MvPolynomial.aeval ![x.point.1, y.point.1, x.point.2, y.point.2] P.openPoly ≠ 0 :=
  exists_two_prime_genericRepresentations P.primeBound P.twist P.power P.twist_spec P.power_spec
    P.openPoly P.openPoly_ne_zero

/-- Produces two distinct primes `primeBound ≤ p < q` (`5 ≤ p`) and ground-field peripheral points
over `k` itself avoiding `openPoly`, with distinct meridian eigenvalues. -/
theorem ground_field_two_prime_realization (P : VaryingPrimePeripheralPackage k) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ P.primeBound ≤ p ∧ 5 ≤ p ∧ p < q ∧
      ∃ z z' : k × k, IsPeripheralPoint (P.twist p) (P.power p) z ∧
        IsPeripheralPoint (P.twist q) (P.power q) z' ∧
        (∃ q₁ : k, q₁ ≠ 0 ∧ q₁ ^ 2 ≠ 1 ∧ q₁ + q₁⁻¹ = z.1) ∧
        (∃ q₂ : k, q₂ ≠ 0 ∧ q₂ ^ 2 ≠ 1 ∧ q₂ + q₂⁻¹ = z'.1) ∧
        MvPolynomial.aeval ![z.1, z'.1, z.2, z'.2] P.openPoly ≠ 0 := by
  obtain ⟨p, q, hp, hq, hN, hp5, hpq, z, z', hz, hz', hne⟩ :=
    exists_two_prime_peripheralPoints_over_base k P.primeBound P.twist P.power P.twist_spec
      P.power_spec P.openPoly P.openPoly_ne_zero
  exact ⟨p, q, hp, hq, hN, hp5, hpq, z, z', hz, hz', hz.exists_meridian_eigenvalue,
    hz'.exists_meridian_eigenvalue, hne⟩

/-- Produces a ground-field periodic representation for any prime `p ≥ 5` with word order exceeding
any prescribed bound `M`. -/
theorem single_prime_periodic_realization (P : VaryingPrimePeripheralPackage k) {p : ℕ}
    (hp : p.Prime) (hp5 : 5 ≤ p) (M : ℕ) :
    ∃ r : ℕ, r.Prime ∧ max 2 M < r ∧
      ∃ a : PeripheralRepresentation k (P.twist p) (P.power p),
        a.HasPeriodicWord r ∧ orderOf (w a.u a.v) = r := by
  have hn : 5 ≤ (P.twist p).natAbs := by
    rcases P.twist_spec p with h | h <;> rw [h] <;>
      simp only [Int.natAbs_neg, Int.natAbs_mul, Int.natAbs_natCast] <;>
      change 5 ≤ 2 * p <;> omega
  exact exists_periodic_peripheral_rep k hn (P.power_spec p hp hp5) M

end VaryingPrimePeripheralPackage

end TorsionFibersAndIntegralModels

end VaryingPrimePeripheralSection

/-! ### 4. Joint Periodic Points, Common Finite Reductions, Trace Descent & Orbit Degrees -/

section PeriodicReductionDescentDegreeSection

open ExoticS4.Characters ExoticS4.Characters.DoubleTwist

section PeriodicWordsAndCommonReductions

/-- Field homomorphisms preserve `HasPeriodicWord`. -/
theorem hasPeriodicWord_map {K F : Type*} [Field K] [Field F] (φ : K →+* F) {n m : ℤ}
    {x : PeripheralRepresentation K n m} {p : ℕ} (hx : x.HasPeriodicWord p) :
    (x.map φ).HasPeriodicWord p := by
  obtain ⟨ζ, hζ, htr, hpow⟩ := hx
  refine ⟨φ ζ, hζ.map_of_injective φ.injective, ?_, ?_⟩
  · rw [x.map_wordTrace φ, htr, map_add, map_inv₀]
  · change w (SLmap φ x.u) (SLmap φ x.v) ^ p = 1
    have hw : w (SLmap φ x.u) (SLmap φ x.v) = SLmap φ (w x.u x.v) := by
      simp [w]
    rw [hw, ← map_pow, hpow, map_one]

/-- When `2 < p` and `x.HasPeriodicWord p`, the word trace is regular (`tr (w u v) ^ 2 ≠ 4`) and
`w x.u x.v ≠ 1`. -/
theorem hasPeriodicWord_regular_and_ne_one {K : Type*} [Field K] {n m : ℤ}
    {x : PeripheralRepresentation K n m} {p : ℕ} (hp2 : 2 < p) (hx : x.HasPeriodicWord p) :
    SL2.tr (w x.u x.v) ^ 2 ≠ 4 ∧ w x.u x.v ≠ 1 := by
  obtain ⟨ζ, hζ, htr, _⟩ := hx
  have hζ0 : ζ ≠ 0 := hζ.ne_zero (by omega)
  have hζ2 : ζ ^ 2 ≠ 1 := fun h ↦ by
    have hd := (hζ.pow_eq_one_iff_dvd 2).mp h
    have := Nat.le_of_dvd (by decide) hd
    omega
  have hreg : SL2.tr (w x.u x.v) ^ 2 ≠ 4 := by
    rw [htr]
    intro h
    have hdiff : (ζ - ζ⁻¹) ^ 2 = 0 := by
      have : (ζ + ζ⁻¹) ^ 2 - 4 = (ζ - ζ⁻¹) ^ 2 := by
        field_simp [hζ0]
        ring
      rw [← this, h, sub_self]
    have hinv : ζ = ζ⁻¹ := sub_eq_zero.mp (sq_eq_zero_iff.mp hdiff)
    apply hζ2
    calc
      ζ ^ 2 = ζ * ζ := pow_two ζ
      _ = ζ * ζ⁻¹ := by rw [← hinv]
      _ = 1 := mul_inv_cancel₀ hζ0
  refine ⟨hreg, fun h1 ↦ hreg ?_⟩
  rw [h1, SL2.tr_one]
  norm_num

/-- In a periodic peripheral representation of order `p > 0`, the word trace `tr (w x.u x.v)` is
integral over any subfield `k₀` of `K` (in particular over `ℚ`). -/
theorem hasPeriodicWord_isIntegral_wordTrace {k₀ K : Type*} [Field k₀] [Field K] [Algebra k₀ K]
    {n m : ℤ} {x : PeripheralRepresentation K n m} {p : ℕ} (hp : 0 < p)
    (hx : x.HasPeriodicWord p) :
    IsIntegral k₀ (SL2.tr (w x.u x.v)) := by
  obtain ⟨ζ, hζ, htr, _⟩ := hx
  rw [htr]
  have h1 : IsIntegral k₀ ζ := (hζ.isIntegral hp).tower_top
  have h2 : IsIntegral k₀ ζ⁻¹ := (hζ.inv.isIntegral hp).tower_top
  exact h1.add h2

/-- Over any characteristic-zero field `K`, a periodic peripheral representation of prime order
`p > 2` has real cyclotomic word-trace degree `(minpoly ℚ (SL2.tr (w x.u x.v))).natDegree =
(p - 1) / 2`. -/
theorem hasPeriodicWord_natDegree_minpoly_rat {K : Type*} [Field K] [CharZero K] {n m : ℤ}
    {x : PeripheralRepresentation K n m} {p : ℕ} (hp : p.Prime) (hp2 : 2 < p)
    (hx : x.HasPeriodicWord p) :
    (minpoly ℚ (SL2.tr (w x.u x.v))).natDegree = (p - 1) / 2 := by
  obtain ⟨ζ, hζ, htr, _⟩ := hx
  rw [htr]
  exact natDegree_cyclotomicTrace_prime hp hp2 hζ

/-- Simultaneous congruent twist shifting for two periodic representations `(a, b)`: preserves the
exact matrices, peripheral points, periods, and any 4-variable polynomial test. -/
theorem exists_joint_congruent_twists {K : Type*} [Field K] {n₁ m₁ n₂ m₂ : ℤ}
    {a : PeripheralRepresentation K n₁ m₁} {b : PeripheralRepresentation K n₂ m₂}
    {r₁ r₂ : ℕ} (ha : a.HasPeriodicWord r₁) (hb : b.HasPeriodicWord r₂)
    {n₁' n₂' : ℤ} (he₁ : n₁' ≡ n₁ [ZMOD r₁]) (he₂ : n₂' ≡ n₂ [ZMOD r₂]) :
    ∃ (a' : PeripheralRepresentation K n₁' m₁) (b' : PeripheralRepresentation K n₂' m₂),
      a'.u = a.u ∧ a'.v = a.v ∧ a'.point = a.point ∧ a'.HasPeriodicWord r₁ ∧
      b'.u = b.u ∧ b'.v = b.v ∧ b'.point = b.point ∧ b'.HasPeriodicWord r₂ := by
  obtain ⟨a', hau, hav, _, hap, ha'⟩ := ha.exists_congruent_twist he₁
  obtain ⟨b', hbu, hbv, _, hbp, hb'⟩ := hb.exists_congruent_twist he₂
  exact ⟨a', b', hau, hav, hap, ha', hbu, hbv, hbp, hb'⟩

/-- **Full two-prime periodic specialization over the ground field (Leaves 8–12 unified!):**
From any nonzero 4-variable open condition `P`, twist/power families, prime bound `N`, and
word-order bound `M`, produces distinct primes `N ≤ p < q` (`5 ≤ p`), distinct prime word orders
`max 2 M < r₁ < r₂`, and ground-field periodic representations `a, b` over `k` with exact orders
`r₁, r₂`, real cyclotomic trace degrees `(r₁ - 1)/2, (r₂ - 1)/2`, and `P(a.point, b.point) ≠ 0`. -/
theorem exists_two_prime_joint_periodic_over_base {k : Type*} [Field k] [CharZero k]
    [IsAlgClosed k] (N M : ℕ) (twist power : ℕ → ℤ)
    (htwist : ∀ p : ℕ, twist p = 2 * p ∨ twist p = -(2 * p))
    (hpower : ∀ p : ℕ, p.Prime → 5 ≤ p → power p ≠ 0)
    (P : MvPolynomial (Fin 4) k) (hP : P ≠ 0) :
    ∃ p q r₁ r₂ : ℕ, p.Prime ∧ q.Prime ∧ r₁.Prime ∧ r₂.Prime ∧
      N ≤ p ∧ 5 ≤ p ∧ p < q ∧ max 2 M < r₁ ∧ r₁ < r₂ ∧
      ∃ (a : PeripheralRepresentation k (twist p) (power p))
        (b : PeripheralRepresentation k (twist q) (power q)),
        a.HasPeriodicWord r₁ ∧ b.HasPeriodicWord r₂ ∧
        orderOf (w a.u a.v) = r₁ ∧ orderOf (w b.u b.v) = r₂ ∧
        (minpoly ℚ (SL2.tr (w a.u a.v))).natDegree = (r₁ - 1) / 2 ∧
        (minpoly ℚ (SL2.tr (w b.u b.v))).natDegree = (r₂ - 1) / 2 ∧
        MvPolynomial.aeval ![a.point.1, b.point.1, a.point.2, b.point.2] P ≠ 0 := by
  obtain ⟨p, q, hp, hq, hN, hp5, hpq, x, y, hx, hy, hxy⟩ :=
    exists_two_prime_genericRepresentations N twist power htwist hpower P hP
  obtain ⟨r₁, r₂, hr₁, hr₂, hM, hr₁₂, a, b, ha, hb, hab⟩ :=
    exists_joint_periodic_representations x y hx hy P hxy M
  have hr₁_gt2 : 2 < r₁ := lt_of_le_of_lt (le_max_left 2 M) hM
  have hr₂_gt2 : 2 < r₂ := lt_trans hr₁_gt2 hr₁₂
  exact ⟨p, q, r₁, r₂, hp, hq, hr₁, hr₂, hN, hp5, hpq, hM, hr₁₂, a, b, ha, hb,
    ha.orderOf_eq hr₁, hb.orderOf_eq hr₂,
    hasPeriodicWord_natDegree_minpoly_rat hr₁ hr₁_gt2 ha,
    hasPeriodicWord_natDegree_minpoly_rat hr₂ hr₂_gt2 hb, hab⟩

/-- `IsPeripheralReduction` commutes with evaluation of any 4-variable integer polynomial on two
reduced peripheral representations. -/
theorem isPeripheralReduction_eval_four {K F : Type*} [Field K] [Field F]
    {n₁ m₁ n₂ m₂ : ℤ} {A : Subalgebra ℤ K} {φ : A →+* F}
    {x₁ : PeripheralRepresentation K n₁ m₁} {y₁ : PeripheralRepresentation F n₁ m₁}
    {x₂ : PeripheralRepresentation K n₂ m₂} {y₂ : PeripheralRepresentation F n₂ m₂}
    (h₁ : IsPeripheralReduction A φ x₁ y₁) (h₂ : IsPeripheralReduction A φ x₂ y₂)
    (P : MvPolynomial (Fin 4) ℤ) :
    ∃ a : A, A.val a = MvPolynomial.aeval ![x₁.point.1, x₂.point.1, x₁.h, x₂.h] P ∧
      φ a = MvPolynomial.aeval ![y₁.point.1, y₂.point.1, y₁.h, y₂.h] P := by
  obtain ⟨U₁, V₁, H₁, hU₁, _, hH₁, hyU₁, _, hyH₁⟩ := h₁
  obtain ⟨U₂, V₂, H₂, hU₂, _, hH₂, hyU₂, _, hyH₂⟩ := h₂
  refine ⟨MvPolynomial.aeval ![SL2.tr U₁, SL2.tr U₂, H₁, H₂] P, ?_, ?_⟩
  · have htr (U : SL₂ A) : A.val (SL2.tr U) = SL2.tr (SLmap A.val.toRingHom U) := by
      simp [SL2.tr, Matrix.trace_fin_two, Matrix.SpecialLinearGroup.map]
    rw [eval_four_map, htr, htr, hU₁, hU₂, hH₁, hH₂]
    rfl
  · have htrφ (U : SL₂ A) : φ (SL2.tr U) = SL2.tr (SLmap φ U) := by
      simp [SL2.tr, Matrix.trace_fin_two, Matrix.SpecialLinearGroup.map]
    let φa : A →ₐ[ℤ] F := φ.toIntAlgHom
    change φa (MvPolynomial.aeval ![SL2.tr U₁, SL2.tr U₂, H₁, H₂] P) = _
    rw [eval_four_map]
    change MvPolynomial.aeval ![φ (SL2.tr U₁), φ (SL2.tr U₂), φ H₁, φ H₂] P = _
    rw [htrφ, htrφ, hyU₁, hyU₂, hyH₁, hyH₂]
    rfl

/-- Multi-element finite-residue reduction (`PeriodicReduction.exists_finite_residue_preserving`):
any finite set `T` of nonzero elements in a finite-type characteristic-zero `ℤ`-domain survives at
a maximal ideal with finite residue field of characteristic `> B`. -/
theorem exists_finite_residue_preserving_finset {A : Type*} [CommRing A] [IsDomain A] [CharZero A]
    [Algebra.FiniteType ℤ A] (T : Finset A) (hT : ∀ a ∈ T, a ≠ 0) (B : ℕ) :
    ∃ (I : Ideal A) (_hI : I.IsMaximal), letI := Ideal.Quotient.field I
      Finite (A ⧸ I) ∧ B < ringChar (A ⧸ I) ∧ ∀ a ∈ T, Ideal.Quotient.mk I a ≠ 0 := by
  classical
  have hprod : (∏ a ∈ T, a) ≠ 0 := Finset.prod_ne_zero_iff.mpr hT
  obtain ⟨I, hI, hfin, hchar, hne⟩ := exists_finite_residue_preserving hprod B
  refine ⟨I, hI, hfin, hchar, fun a ha ↦ ?_⟩
  rw [map_prod] at hne
  exact Finset.prod_ne_zero_iff.mp hne a ha

/-- **Full two-prime periodic specialization + common finite-field reduction pipeline
(Leaves 8–13 unified!):**
Produces primes `N ≤ p < q`, distinct prime word orders `max 2 M < r₁ < r₂`, ground-field periodic
representations `a, b` over `k` avoiding `P`, AND for every finite collection `T` of integer
polynomial tests nonvanishing at `(a, b)` and every characteristic bound `B`, supplies a common
finite-field reduction `A ⧸ I` of characteristic `> max B (max r₁ r₂)` with `IsPeripheralReduction`,
preserving both exact prime word orders `r₁, r₂` and every test in `T`. -/
theorem exists_two_prime_periodic_with_common_reduction {k : Type u} [Field k] [CharZero k]
    [IsAlgClosed k] (N M : ℕ) (twist power : ℕ → ℤ)
    (htwist : ∀ p : ℕ, twist p = 2 * p ∨ twist p = -(2 * p))
    (hpower : ∀ p : ℕ, p.Prime → 5 ≤ p → power p ≠ 0)
    (P : MvPolynomial (Fin 4) k) (hP : P ≠ 0) :
    ∃ p q r₁ r₂ : ℕ, p.Prime ∧ q.Prime ∧ r₁.Prime ∧ r₂.Prime ∧
      N ≤ p ∧ 5 ≤ p ∧ p < q ∧ max 2 M < r₁ ∧ r₁ < r₂ ∧
      ∃ (a : PeripheralRepresentation k (twist p) (power p))
        (b : PeripheralRepresentation k (twist q) (power q)),
        a.HasPeriodicWord r₁ ∧ b.HasPeriodicWord r₂ ∧
        orderOf (w a.u a.v) = r₁ ∧ orderOf (w b.u b.v) = r₂ ∧
        MvPolynomial.aeval ![a.point.1, b.point.1, a.point.2, b.point.2] P ≠ 0 ∧
        ∀ (T : Finset (MvPolynomial (Fin 4) ℤ))
          (_hT : ∀ Q ∈ T, MvPolynomial.aeval ![a.point.1, b.point.1, a.h, b.h] Q ≠ 0) (B : ℕ),
          ∃ (A : Subalgebra ℤ k) (_ : Algebra.FiniteType ℤ A) (I : Ideal A) (_hI : I.IsMaximal),
            letI := Ideal.Quotient.field I
            Finite (A ⧸ I) ∧ max B (max r₁ r₂) < ringChar (A ⧸ I) ∧
              ∃ (y₁ : PeripheralRepresentation (A ⧸ I) (twist p) (power p))
                (y₂ : PeripheralRepresentation (A ⧸ I) (twist q) (power q)),
                IsPeripheralReduction A (Ideal.Quotient.mk I) a y₁ ∧
                IsPeripheralReduction A (Ideal.Quotient.mk I) b y₂ ∧
                y₁.HasPeriodicWord r₁ ∧ y₂.HasPeriodicWord r₂ ∧
                orderOf (w y₁.u y₁.v) = r₁ ∧ orderOf (w y₂.u y₂.v) = r₂ ∧
                ∀ Q ∈ T, MvPolynomial.aeval ![y₁.point.1, y₂.point.1, y₁.h, y₂.h] Q ≠ 0 := by
  obtain ⟨p, q, r₁, r₂, hp, hq, hr₁, hr₂, hN, hp5, hpq, hM, hr₁₂, a, b, ha, hb, hoa, hob, _, _,
    hab⟩ := exists_two_prime_joint_periodic_over_base N M twist power htwist hpower P hP
  refine ⟨p, q, r₁, r₂, hp, hq, hr₁, hr₂, hN, hp5, hpq, hM, hr₁₂, a, b, ha, hb, hoa, hob, hab, ?_⟩
  intro T hT B
  let nVec : Fin 2 → ℤ := ![twist p, twist q]
  let mVec : Fin 2 → ℤ := ![power p, power q]
  let xVec : ∀ i : Fin 2, PeripheralRepresentation k (nVec i) (mVec i) := fun i ↦
    match i with
    | ⟨0, _⟩ => a
    | ⟨1, _⟩ => b
  let rVec : Fin 2 → ℕ := ![r₁, r₂]
  have hrVec : ∀ i : Fin 2, 2 < rVec i := by
    intro i
    fin_cases i
    · exact lt_of_le_of_lt (le_max_left 2 M) hM
    · exact lt_trans (lt_of_le_of_lt (le_max_left 2 M) hM) hr₁₂
  have hxVec : ∀ i : Fin 2, (xVec i).HasPeriodicWord (rVec i) := by
    intro i
    fin_cases i
    · exact ha
    · exact hb
  obtain ⟨A, hA, I, hI, hfin, hchar, yVec, hred, hyPer, hyT⟩ :=
    exists_common_periodic_reduction xVec rVec hrVec hxVec T hT B
  let : Field (A ⧸ I) := Ideal.Quotient.field I
  refine ⟨A, hA, I, hI, hfin, hchar, yVec 0, yVec 1, hred 0, hred 1, hyPer 0, hyPer 1,
    (hyPer 0).orderOf_eq hr₁, (hyPer 1).orderOf_eq hr₂, hyT⟩

end PeriodicWordsAndCommonReductions

section SignedTraceDescentAndRegularity

open TauCeti.RationalSpecialization SL2

variable {L E : Type*} [Field L] [Field E] [Algebra (RatFunc L) E]

/-- Generalization of `TraceDescent.regularAt_of_square`: a rational function is regular at `s`
whenever any positive power `f ^ k` (`0 < k`) is regular at `s`. -/
theorem regularAt_of_pow {f : RatFunc L} {s : L} {k : ℕ} (hk : 0 < k)
    (h : (f ^ k).denom.eval s ≠ 0) : f.denom.eval s ≠ 0 := by
  let P := TauCeti.Place.adicOfIrreducible (Polynomial.irreducible_X_sub_C s)
  have he (r : RatFunc L) : r.denom.eval s ≠ 0 ↔ 0 ≤ P.ord r :=
    mem_regularSubring_iff.symm.trans
      (mem_regularSubring_iff_mem_integers.trans P.mem_integers_iff_ord_nonneg)
  apply (he f).mpr
  have hord := (he (f ^ k)).mp h
  rw [P.ord_pow] at hord
  have hkz : (0 : ℤ) < (k : ℤ) := by exact_mod_cast hk
  nlinarith

/-- Regularity at `s` is closed under addition, subtraction, multiplication, and constants. -/
theorem regularAt_ring_ops {f g : RatFunc L} {s : L}
    (hf : f.denom.eval s ≠ 0) (hg : g.denom.eval s ≠ 0) (c : L) :
    (f + g).denom.eval s ≠ 0 ∧ (f - g).denom.eval s ≠ 0 ∧
      (f * g).denom.eval s ≠ 0 ∧ (RatFunc.C c).denom.eval s ≠ 0 := by
  have hf' : f ∈ regularSubring s := mem_regularSubring_iff.mpr hf
  have hg' : g ∈ regularSubring s := mem_regularSubring_iff.mpr hg
  have hc' : (RatFunc.C c).denom.eval s ≠ 0 := by simp
  exact ⟨mem_regularSubring_iff.mp (add_mem hf' hg'),
    mem_regularSubring_iff.mp (sub_mem hf' hg'),
    mem_regularSubring_iff.mp (mul_mem hf' hg'), hc'⟩

/-- Descending a product trace whose squared trace `p` is constant forces the signed product trace
itself to equal the constant `RatFunc.C (tr (g₀ * h₀))`
(`TraceDescent.exists_regular_product_trace` + `eq_constant_of_square_and_specialization`). -/
theorem exists_constant_product_trace_of_constant_square (g h : SL₂ E) (g₀ h₀ : SL₂ L)
    (x y m : RatFunc L) (U : Set L) {s : L} (hs : s ∈ U)
    (hx : algebraMap (RatFunc L) E x = tr g) (hy : algebraMap (RatFunc L) E y = tr h)
    (hp : algebraMap (RatFunc L) E (RatFunc.C (tr (g₀ * h₀) ^ 2)) = tr (g * h) ^ 2)
    (hm : algebraMap (RatFunc L) E m = tr (g * h⁻¹) ^ 2)
    (hreg : ∀ a ∈ U, x.denom.eval a ≠ 0 ∧ y.denom.eval a ≠ 0 ∧ m.denom.eval a ≠ 0)
    (hpin : x.eval (RingHom.id L) s = tr g₀ ∧ y.eval (RingHom.id L) s = tr h₀ ∧
      m.eval (RingHom.id L) s = tr (g₀ * h₀⁻¹) ^ 2)
    (hxy : 2 * tr g₀ * tr h₀ ≠ 0) :
    algebraMap (RatFunc L) E (RatFunc.C (tr (g₀ * h₀))) = tr (g * h) := by
  have hreg' : ∀ a ∈ U, x.denom.eval a ≠ 0 ∧ y.denom.eval a ≠ 0 ∧
      (RatFunc.C (tr (g₀ * h₀) ^ 2)).denom.eval a ≠ 0 ∧ m.denom.eval a ≠ 0 := by
    intro a ha
    have ⟨rx, ry, rm⟩ := hreg a ha
    exact ⟨rx, ry, (regularAt_ring_ops rx ry _).2.2.2, rm⟩
  have hpin' : x.eval (RingHom.id L) s = tr g₀ ∧ y.eval (RingHom.id L) s = tr h₀ ∧
      (RatFunc.C (tr (g₀ * h₀) ^ 2)).eval (RingHom.id L) s = tr (g₀ * h₀) ^ 2 ∧
      m.eval (RingHom.id L) s = tr (g₀ * h₀⁻¹) ^ 2 :=
    ⟨hpin.1, hpin.2.1, by rw [RatFunc.eval_C, RingHom.id_apply], hpin.2.2⟩
  obtain ⟨z, hz, hsq, _, hzpin⟩ :=
    exists_regular_product_trace g h g₀ h₀ x y (RatFunc.C (tr (g₀ * h₀) ^ 2)) m U hs
      hx hy hp hm hreg' hpin' hxy
  have hconst : z = RatFunc.C (tr (g₀ * h₀)) :=
    eq_constant_of_square_and_specialization hsq hzpin
  rwa [← hconst]

/-- Bar-45 combined descent (`exists_regular_external_circle_trace` with `b = 1` feeding into
`exists_regular_bar45_coordinate`): given regular squared traces `r` realizing
`freePairTraceSquares g h` and regular signed coordinates `(X, x, p, m)` on `U`, recovers BOTH the
commutator trace `Y = tr(g h g⁻¹ h⁻¹)` and the signed Fricke coordinate `Z = 2 tr(g h) - tr g tr h`
regularly on `U` with exact pin values and `Z ^ 2 = (X ^ 2 - 4) * (x ^ 2 - 4) + 4 * (Y - 2)`. -/
theorem exists_regular_bar45_coordinate_and_commutator (g h : SL₂ E) (g₀ h₀ : SL₂ L)
    (h2 : (2 : L) ≠ 0) (X x p m : RatFunc L) (r : Fin 4 → RatFunc L) (U : Set L) {s : L}
    (hs : s ∈ U)
    (hX : algebraMap (RatFunc L) E X = tr g) (hx : algebraMap (RatFunc L) E x = tr h)
    (hp : algebraMap (RatFunc L) E p = tr (g * h) ^ 2)
    (hm : algebraMap (RatFunc L) E m = tr (g * h⁻¹) ^ 2)
    (hr : ∀ i, algebraMap (RatFunc L) E (r i) = freePairTraceSquares g h i)
    (hreg : ∀ a ∈ U, X.denom.eval a ≠ 0 ∧ x.denom.eval a ≠ 0 ∧
      p.denom.eval a ≠ 0 ∧ m.denom.eval a ≠ 0)
    (hregR : ∀ a ∈ U, ∀ i, (r i).denom.eval a ≠ 0)
    (hpin : X.eval (RingHom.id L) s = tr g₀ ∧ x.eval (RingHom.id L) s = tr h₀ ∧
      p.eval (RingHom.id L) s = tr (g₀ * h₀) ^ 2 ∧ m.eval (RingHom.id L) s = tr (g₀ * h₀⁻¹) ^ 2)
    (hpinR : ∀ i, (r i).eval (RingHom.id L) s = freePairTraceSquares g₀ h₀ i)
    (hXx : 2 * tr g₀ * tr h₀ ≠ 0) :
    ∃ Y Z : RatFunc L,
      algebraMap (RatFunc L) E Y = tr (g * h * g⁻¹ * h⁻¹) ∧
      algebraMap (RatFunc L) E Z = 2 * tr (g * h) - tr g * tr h ∧
      (∀ a ∈ U, Y.denom.eval a ≠ 0 ∧ Z.denom.eval a ≠ 0) ∧
      Y.eval (RingHom.id L) s = tr (g₀ * h₀ * g₀⁻¹ * h₀⁻¹) ∧
      Z.eval (RingHom.id L) s = 2 * tr (g₀ * h₀) - tr g₀ * tr h₀ ∧
      Z ^ 2 = (X ^ 2 - 4) * (x ^ 2 - 4) + 4 * (Y - 2) := by
  obtain ⟨Y, hY, hYreg, hYpin⟩ :=
    exists_regular_external_circle_trace g h g₀ h₀ (1 : L) h2 r U hs hr hregR hpinR
  have hY' : algebraMap (RatFunc L) E Y = tr (g * h * g⁻¹ * h⁻¹) := by
    rw [hY]
    simp only [map_one, one_mul]
    ring
  have hYpin' : Y.eval (RingHom.id L) s = tr (g₀ * h₀ * g₀⁻¹ * h₀⁻¹) := by
    rw [hYpin]
    ring
  obtain ⟨Z, hZ, hZreg, hZpin, hZsq⟩ :=
    exists_regular_bar45_coordinate g h g₀ h₀ X x Y p m U hs hX hx hY' hp hm hreg hpin hXx
  exact ⟨Y, Z, hY', hZ, fun a ha ↦ ⟨hYreg a ha, hZreg a ha⟩, hYpin', hZpin, hZsq⟩

/-- Knot-bar external-circle descent with commuting longitude
(`exists_regular_external_circle_trace` + `longitude_external_circle_eq`): when the longitude
satisfies `lam = α • 1 + β • (g * h)` with constant longitude coefficient squared `b = β² ∈ L`,
the polynomially recovered external-circle function descends `tr (g * lam * g⁻¹ * lam⁻¹)` with
regularity on `U` and exact specialization to `tr (g₀ * lam₀ * g₀⁻¹ * lam₀⁻¹)`. -/
theorem exists_regular_knotBar_longitude_commutator (g h lam : SL₂ E) (g₀ h₀ lam₀ : SL₂ L)
    (α : E) (α₀ β : L) (h2 : (2 : L) ≠ 0)
    (hlam : lam.val = α • 1 + (algebraMap (RatFunc L) E (RatFunc.C β)) • (g.val * h.val))
    (hlam₀ : lam₀.val = α₀ • 1 + β • (g₀.val * h₀.val))
    (r : Fin 4 → RatFunc L) (U : Set L) {s : L} (hs : s ∈ U)
    (hr : ∀ i, algebraMap (RatFunc L) E (r i) = freePairTraceSquares g h i)
    (hreg : ∀ a ∈ U, ∀ i, (r i).denom.eval a ≠ 0)
    (hpin : ∀ i, (r i).eval (RingHom.id L) s = freePairTraceSquares g₀ h₀ i) :
    ∃ w : RatFunc L,
      algebraMap (RatFunc L) E w = tr (g * lam * g⁻¹ * lam⁻¹) ∧
      (∀ a ∈ U, w.denom.eval a ≠ 0) ∧
      w.eval (RingHom.id L) s = tr (g₀ * lam₀ * g₀⁻¹ * lam₀⁻¹) := by
  obtain ⟨w, hw, hwreg, hwpin⟩ :=
    exists_regular_external_circle_trace g h g₀ h₀ (β ^ 2) h2 r U hs hr hreg hpin
  refine ⟨w, ?_, hwreg, ?_⟩
  · rw [hw, map_pow, map_pow, ← longitude_external_circle_eq g h lam α _ hlam]
  · rw [hwpin, ← longitude_external_circle_eq g₀ h₀ lam₀ α₀ β hlam₀]

/-- Data for simultaneous signed trace descent across all three bars (first knot bar, second knot
bar, and bar 45) on an open set `U ⊆ L` containing the pin `s`. -/
structure ThreeBarSignedTraceDescentData (L E : Type*) [Field L] [Field E]
    [Algebra (RatFunc L) E] where
  /-- Characteristic ≠ 2 on `L`. -/
  two_ne_zero : (2 : L) ≠ 0
  /-- Open set of regular parameter values. -/
  U : Set L
  /-- Pin parameter value in `U`. -/
  s : L
  /-- Membership of the pin in `U`. -/
  s_mem : s ∈ U
  /-- Bar 1 generic first matrix `g₁`. -/
  g₁ : SL₂ E
  /-- Bar 1 generic second matrix `h₁`. -/
  h₁ : SL₂ E
  /-- Bar 1 pin first matrix `g₁₀`. -/
  g₁₀ : SL₂ L
  /-- Bar 1 pin second matrix `h₁₀`. -/
  h₁₀ : SL₂ L
  /-- Bar 1 regular trace coordinate `x₁` for `tr g₁`. -/
  x₁ : RatFunc L
  /-- Bar 1 regular trace coordinate `y₁` for `tr h₁`. -/
  y₁ : RatFunc L
  /-- Bar 1 regular squared-trace coordinate `p₁` for `tr (g₁ * h₁) ^ 2`. -/
  p₁ : RatFunc L
  /-- Bar 1 regular squared-trace coordinate `m₁` for `tr (g₁ * h₁⁻¹) ^ 2`. -/
  m₁ : RatFunc L
  hx₁ : algebraMap (RatFunc L) E x₁ = tr g₁
  hy₁ : algebraMap (RatFunc L) E y₁ = tr h₁
  hp₁ : algebraMap (RatFunc L) E p₁ = tr (g₁ * h₁) ^ 2
  hm₁ : algebraMap (RatFunc L) E m₁ = tr (g₁ * h₁⁻¹) ^ 2
  hreg₁ : ∀ a ∈ U, x₁.denom.eval a ≠ 0 ∧ y₁.denom.eval a ≠ 0 ∧
    p₁.denom.eval a ≠ 0 ∧ m₁.denom.eval a ≠ 0
  hpin₁ : x₁.eval (RingHom.id L) s = tr g₁₀ ∧ y₁.eval (RingHom.id L) s = tr h₁₀ ∧
    p₁.eval (RingHom.id L) s = tr (g₁₀ * h₁₀) ^ 2 ∧
    m₁.eval (RingHom.id L) s = tr (g₁₀ * h₁₀⁻¹) ^ 2
  hprod₁ : 2 * tr g₁₀ * tr h₁₀ ≠ 0
  /-- Bar 2 generic first matrix `g₂`. -/
  g₂ : SL₂ E
  /-- Bar 2 generic second matrix `h₂`. -/
  h₂ : SL₂ E
  /-- Bar 2 pin first matrix `g₂₀`. -/
  g₂₀ : SL₂ L
  /-- Bar 2 pin second matrix `h₂₀`. -/
  h₂₀ : SL₂ L
  /-- Bar 2 regular product-trace coordinate `C₂` for `tr (g₂ * h₂)`. -/
  C₂ : RatFunc L
  /-- Bar 2 regular second-meridian coordinate `Y₂` for `tr h₂`. -/
  Y₂ : RatFunc L
  /-- Bar 2 regular squared-trace coordinate `p₂` for `tr g₂ ^ 2`. -/
  p₂ : RatFunc L
  /-- Bar 2 regular squared-trace coordinate `m₂` for `tr (g₂ * h₂ * h₂) ^ 2`. -/
  m₂ : RatFunc L
  hC₂ : algebraMap (RatFunc L) E C₂ = tr (g₂ * h₂)
  hY₂ : algebraMap (RatFunc L) E Y₂ = tr h₂
  hp₂ : algebraMap (RatFunc L) E p₂ = tr g₂ ^ 2
  hm₂ : algebraMap (RatFunc L) E m₂ = tr (g₂ * h₂ * h₂) ^ 2
  hreg₂ : ∀ a ∈ U, C₂.denom.eval a ≠ 0 ∧ Y₂.denom.eval a ≠ 0 ∧
    p₂.denom.eval a ≠ 0 ∧ m₂.denom.eval a ≠ 0
  hpin₂ : C₂.eval (RingHom.id L) s = tr (g₂₀ * h₂₀) ∧ Y₂.eval (RingHom.id L) s = tr h₂₀ ∧
    p₂.eval (RingHom.id L) s = tr g₂₀ ^ 2 ∧
    m₂.eval (RingHom.id L) s = tr (g₂₀ * h₂₀ * h₂₀) ^ 2
  hprod₂ : 2 * tr (g₂₀ * h₂₀) * tr h₂₀ ≠ 0
  /-- Bar 45 generic first matrix `g₃`. -/
  g₃ : SL₂ E
  /-- Bar 45 generic second matrix `h₃`. -/
  h₃ : SL₂ E
  /-- Bar 45 pin first matrix `g₃₀`. -/
  g₃₀ : SL₂ L
  /-- Bar 45 pin second matrix `h₃₀`. -/
  h₃₀ : SL₂ L
  /-- Bar 45 regular trace coordinate `X₃` for `tr g₃`. -/
  X₃ : RatFunc L
  /-- Bar 45 regular trace coordinate `x₃` for `tr h₃`. -/
  x₃ : RatFunc L
  /-- Bar 45 regular squared-trace coordinate `p₃` for `tr (g₃ * h₃) ^ 2`. -/
  p₃ : RatFunc L
  /-- Bar 45 regular squared-trace coordinate `m₃` for `tr (g₃ * h₃⁻¹) ^ 2`. -/
  m₃ : RatFunc L
  /-- Bar 45 regular squared-trace 4-tuple `r₃` realizing `freePairTraceSquares g₃ h₃`. -/
  r₃ : Fin 4 → RatFunc L
  hX₃ : algebraMap (RatFunc L) E X₃ = tr g₃
  hx₃ : algebraMap (RatFunc L) E x₃ = tr h₃
  hp₃ : algebraMap (RatFunc L) E p₃ = tr (g₃ * h₃) ^ 2
  hm₃ : algebraMap (RatFunc L) E m₃ = tr (g₃ * h₃⁻¹) ^ 2
  hr₃ : ∀ i, algebraMap (RatFunc L) E (r₃ i) = freePairTraceSquares g₃ h₃ i
  hreg₃ : ∀ a ∈ U, X₃.denom.eval a ≠ 0 ∧ x₃.denom.eval a ≠ 0 ∧
    p₃.denom.eval a ≠ 0 ∧ m₃.denom.eval a ≠ 0
  hregR₃ : ∀ a ∈ U, ∀ i, (r₃ i).denom.eval a ≠ 0
  hpin₃ : X₃.eval (RingHom.id L) s = tr g₃₀ ∧ x₃.eval (RingHom.id L) s = tr h₃₀ ∧
    p₃.eval (RingHom.id L) s = tr (g₃₀ * h₃₀) ^ 2 ∧
    m₃.eval (RingHom.id L) s = tr (g₃₀ * h₃₀⁻¹) ^ 2
  hpinR₃ : ∀ i, (r₃ i).eval (RingHom.id L) s = freePairTraceSquares g₃₀ h₃₀ i
  hprod₃ : 2 * tr g₃₀ * tr h₃₀ ≠ 0

/-- **Simultaneous three-bar signed trace descent (`TraceDescent`):**
Recovers simultaneously:
1. the signed product trace `z₁` on bar 1 (regular on `U`, specializing to `tr (g₁₀ * h₁₀)`);
2. the signed first meridian `X₂` on bar 2 (regular on `U`, specializing to `tr g₂₀`);
3. the signed commutator `Y₃` and Fricke coordinate `Z₃` on bar 45 (regular on `U`, satisfying
   `Z₃ ^ 2 = (X₃ ^ 2 - 4) * (x₃ ^ 2 - 4) + 4 * (Y₃ - 2)`). -/
theorem ThreeBarSignedTraceDescentData.descend_all
    (D : ThreeBarSignedTraceDescentData L E) :
    ∃ (z₁ X₂ Y₃ Z₃ : RatFunc L),
      algebraMap (RatFunc L) E z₁ = tr (D.g₁ * D.h₁) ∧ z₁ ^ 2 = D.p₁ ∧
      z₁.eval (RingHom.id L) D.s = tr (D.g₁₀ * D.h₁₀) ∧
      algebraMap (RatFunc L) E X₂ = tr D.g₂ ∧ X₂ ^ 2 = D.p₂ ∧
      X₂.eval (RingHom.id L) D.s = tr D.g₂₀ ∧
      algebraMap (RatFunc L) E Y₃ = tr (D.g₃ * D.h₃ * D.g₃⁻¹ * D.h₃⁻¹) ∧
      algebraMap (RatFunc L) E Z₃ = 2 * tr (D.g₃ * D.h₃) - tr D.g₃ * tr D.h₃ ∧
      Y₃.eval (RingHom.id L) D.s = tr (D.g₃₀ * D.h₃₀ * D.g₃₀⁻¹ * D.h₃₀⁻¹) ∧
      Z₃.eval (RingHom.id L) D.s = 2 * tr (D.g₃₀ * D.h₃₀) - tr D.g₃₀ * tr D.h₃₀ ∧
      Z₃ ^ 2 = (D.X₃ ^ 2 - 4) * (D.x₃ ^ 2 - 4) + 4 * (Y₃ - 2) ∧
      ∀ a ∈ D.U, z₁.denom.eval a ≠ 0 ∧ X₂.denom.eval a ≠ 0 ∧
        Y₃.denom.eval a ≠ 0 ∧ Z₃.denom.eval a ≠ 0 := by
  obtain ⟨z₁, hz₁, hz₁sq, hz₁reg, hz₁pin⟩ :=
    exists_regular_product_trace D.g₁ D.h₁ D.g₁₀ D.h₁₀ D.x₁ D.y₁ D.p₁ D.m₁ D.U D.s_mem
      D.hx₁ D.hy₁ D.hp₁ D.hm₁ D.hreg₁ D.hpin₁ D.hprod₁
  obtain ⟨X₂, hX₂, hX₂sq, hX₂reg, hX₂pin⟩ :=
    exists_regular_second_bar_meridian D.g₂ D.h₂ D.g₂₀ D.h₂₀ D.C₂ D.Y₂ D.p₂ D.m₂ D.U D.s_mem
      D.hC₂ D.hY₂ D.hp₂ D.hm₂ D.hreg₂ D.hpin₂ D.hprod₂
  obtain ⟨Y₃, Z₃, hY₃, hZ₃, hYZreg, hY₃pin, hZ₃pin, hZ₃sq⟩ :=
    exists_regular_bar45_coordinate_and_commutator D.g₃ D.h₃ D.g₃₀ D.h₃₀ D.two_ne_zero
      D.X₃ D.x₃ D.p₃ D.m₃ D.r₃ D.U D.s_mem D.hX₃ D.hx₃ D.hp₃ D.hm₃ D.hr₃ D.hreg₃ D.hregR₃
      D.hpin₃ D.hpinR₃ D.hprod₃
  exact ⟨z₁, X₂, Y₃, Z₃, hz₁, hz₁sq, hz₁pin, hX₂, hX₂sq, hX₂pin, hY₃, hZ₃, hY₃pin, hZ₃pin, hZ₃sq,
    fun a ha ↦ ⟨hz₁reg a ha, hX₂reg a ha, (hYZreg a ha).1, (hYZreg a ha).2⟩⟩

end SignedTraceDescentAndRegularity

section TranscendentalDegreeBridges

variable {K : Type*} [Field K]

/-- Adjoining a rational function variable preserves BOTH the minimal polynomial degree and the
simple extension `finrank` of every algebraic element `a`. -/
theorem minpoly_and_finrank_ratFunc {L : Type*} [Field L] [Algebra K L] [Algebra (RatFunc K) L]
    [IsScalarTower K (RatFunc K) L] {a : L} (ha : IsIntegral K a) :
    minpoly (RatFunc K) a = (minpoly K a).map (algebraMap K (RatFunc K)) ∧
      (minpoly (RatFunc K) a).natDegree = (minpoly K a).natDegree ∧
      Module.finrank (RatFunc K) (RatFunc K)⟮a⟯ = Module.finrank K K⟮a⟯ := by
  have ha' : IsIntegral (RatFunc K) a := ha.tower_top
  refine ⟨minpoly_ratFunc_eq_map ha, natDegree_minpoly_ratFunc ha, ?_⟩
  rw [IntermediateField.adjoin.finrank ha', IntermediateField.adjoin.finrank ha,
    natDegree_minpoly_ratFunc ha]

/-- Adjoining a transcendental element `t : E` preserves BOTH `(minpoly _ a).natDegree` and
`Module.finrank _ _⟮a⟯` for every element `a` algebraic over `K`. -/
theorem minpoly_and_finrank_adjoin_transcendental {E : Type*} [Field E] [Algebra K E]
    {t a : E} (ht : Transcendental K t) (ha : IsIntegral K a) :
    (minpoly K⟮t⟯ a).natDegree = (minpoly K a).natDegree ∧
      Module.finrank K⟮t⟯ K⟮t⟯⟮a⟯ = Module.finrank K K⟮a⟯ := by
  have ha' : IsIntegral K⟮t⟯ a := ha.tower_top
  refine ⟨natDegree_minpoly_adjoin_transcendental ht ha, ?_⟩
  rw [IntermediateField.adjoin.finrank ha', IntermediateField.adjoin.finrank ha,
    natDegree_minpoly_adjoin_transcendental ht ha]

/-- Iterated rational-tower invariance: adjoining two successive rational variables
`K ↪ RatFunc K ↪ RatFunc (RatFunc K)` preserves `(minpoly _ a).natDegree`. -/
theorem natDegree_minpoly_ratFunc_two {L : Type*} [Field L] [Algebra K L] [Algebra (RatFunc K) L]
    [Algebra (RatFunc (RatFunc K)) L] [IsScalarTower K (RatFunc K) L]
    [IsScalarTower (RatFunc K) (RatFunc (RatFunc K)) L] {a : L} (ha : IsIntegral K a) :
    (minpoly (RatFunc (RatFunc K)) a).natDegree = (minpoly K a).natDegree := by
  have ha1 : IsIntegral (RatFunc K) a := ha.tower_top
  rw [natDegree_minpoly_ratFunc (K := RatFunc K) ha1, natDegree_minpoly_ratFunc (K := K) ha]

/-- **Two-variable transcendental invariance (`TranscendentalDegree`):**
Given a rational extension `K ↪ RatFunc K ↪ E` and a second element `t : E` transcendental over
`RatFunc K`, adjoining `t` preserves `(minpoly _ a).natDegree` for every element `a : E` algebraic
over `K`. -/
theorem natDegree_minpoly_ratFunc_adjoin_transcendental {E : Type*} [Field E] [Algebra K E]
    [Algebra (RatFunc K) E] [IsScalarTower K (RatFunc K) E] {t a : E}
    (ht : Transcendental (RatFunc K) t) (ha : IsIntegral K a) :
    (minpoly (RatFunc K)⟮t⟯ a).natDegree = (minpoly K a).natDegree := by
  have ha₁ : IsIntegral (RatFunc K) a := ha.tower_top
  rw [natDegree_minpoly_adjoin_transcendental ht ha₁, natDegree_minpoly_ratFunc ha]

/-- Given `AlgebraicIndependent K ![t₁, t₂]` in `E / K`, both `t₁` over `K` and `t₂` over `K⟮t₁⟯`
are transcendental, and adjoining `t₁` preserves the minimal polynomial degree of every algebraic
element `a : E`. -/
theorem transcendental_pair_and_minpoly_degree {E : Type*} [Field E] [Algebra K E]
    {t₁ t₂ a : E} (ht : AlgebraicIndependent K ![t₁, t₂]) (ha : IsIntegral K a) :
    Transcendental K t₁ ∧ Transcendental K⟮t₁⟯ t₂ ∧
      (minpoly K⟮t₁⟯ a).natDegree = (minpoly K a).natDegree := by
  have ht₁ : Transcendental K t₁ := ht.transcendental (0 : Fin 2)
  have ht₂ : Transcendental K⟮t₁⟯ t₂ := by
    have h := transcendental_other_coordinate ht (by decide : (0 : Fin 2) ≠ 1)
    have h0 : ![t₁, t₂] 0 = t₁ := rfl
    have h1 : ![t₁, t₂] 1 = t₂ := rfl
    revert h
    generalize ![t₁, t₂] 0 = x at h0
    generalize ![t₁, t₂] 1 = y at h1
    subst h0 h1
    exact id
  exact ⟨ht₁, ht₂, natDegree_minpoly_adjoin_transcendental ht₁ ha⟩

/-- **Cross-leaf bridge (Leaf 2 `QuarticJacobian` + Leaf 15 `TranscendentalDegree`):**
For any nonsingular binary quartic `f` over a characteristic-zero field `K`, adjoining the first
Jacobian coordinate `jacobianX f` preserves the minimal polynomial degree of every element `a`
algebraic over `K` in any overfield `E` of `RatFunc K`. -/
theorem natDegree_minpoly_adjoin_jacobianX [CharZero K] {f : BinaryQuartic K} (hf : f.disc ≠ 0)
    {E : Type*} [Field E] [Algebra K E] [Algebra (RatFunc K) E] [IsScalarTower K (RatFunc K) E]
    {a : E} (ha : IsIntegral K a) :
    (minpoly K⟮algebraMap (RatFunc K) E (QuarticFiber.jacobianX f)⟯ a).natDegree =
      (minpoly K a).natDegree := by
  have htr : Transcendental K (algebraMap (RatFunc K) E (QuarticFiber.jacobianX f)) :=
    (transcendental_algebraMap_iff (algebraMap (RatFunc K) E).injective).mpr
      (QuarticFiber.jacobianX_transcendental hf)
  exact natDegree_minpoly_adjoin_transcendental htr ha

/-- **Cross-leaf bridge (Leaf 12 `JointTorsionPoints` + Leaf 15 `TranscendentalDegree` +
`CyclotomicTrace`):**
For any periodic peripheral representation `x` of prime order `p > 2` in a characteristic-zero
field `E`, adjoining ANY transcendental element `t : E` over `ℚ` (such as a generic double-twist
word trace from `VaryingPrimes`/`TwoPrimeCharacters`!) preserves the exact orbit degree
`(minpoly ℚ⟮t⟯ (SL2.tr (w x.u x.v))).natDegree = (p - 1) / 2`! -/
theorem natDegree_minpoly_periodic_word_over_transcendental {E : Type*} [Field E] [CharZero E]
    {n m : ℤ} {x : PeripheralRepresentation E n m} {p : ℕ} (hp : p.Prime) (hp2 : 2 < p)
    (hx : x.HasPeriodicWord p) {t : E} (ht : Transcendental ℚ t) :
    (minpoly ℚ⟮t⟯ (SL2.tr (w x.u x.v))).natDegree = (p - 1) / 2 := by
  have hint : IsIntegral ℚ (SL2.tr (w x.u x.v)) :=
    hasPeriodicWord_isIntegral_wordTrace (by omega) hx
  rw [natDegree_minpoly_adjoin_transcendental ht hint,
    hasPeriodicWord_natDegree_minpoly_rat hp hp2 hx]

/-- **Cross-leaf bridge (Leaf 8/9 `TwoPrimeCharacters` + Leaf 12 `JointTorsionPoints` +
Leaf 15 `TranscendentalDegree`):**
When `a` is a periodic representation over `k` of prime order `r > 2` and `y` is a generic
double-twist representation over an extension `E / k` with `Transcendental k (SL2.tr (w y.u y.v))`,
the word trace of `a` (embedded in `E`) retains its exact cyclotomic degree `(r - 1) / 2` even
after adjoining `SL2.tr (w y.u y.v)` over `ℚ`! -/
theorem natDegree_minpoly_periodic_over_generic_wordTrace {k E : Type*} [Field k] [CharZero k]
    [Field E] [CharZero E] [Algebra k E] {n₁ m₁ n₂ m₂ : ℤ}
    (a : PeripheralRepresentation k n₁ m₁) {r : ℕ} (hr : r.Prime) (hr2 : 2 < r)
    (ha : a.HasPeriodicWord r) (y : PeripheralRepresentation E n₂ m₂)
    (hy : Transcendental k (SL2.tr (w y.u y.v))) :
    let aE := a.map (algebraMap k E)
    (minpoly ℚ⟮SL2.tr (w y.u y.v)⟯ (SL2.tr (w aE.u aE.v))).natDegree = (r - 1) / 2 := by
  have htrQ : Transcendental ℚ (SL2.tr (w y.u y.v)) :=
    hy.restrictScalars (algebraMap ℚ k).injective
  exact natDegree_minpoly_periodic_word_over_transcendental hr hr2
    (hasPeriodicWord_map (algebraMap k E) ha) htrQ

/-- Bundled package unifying Leaves 12–15 (`JointTorsionPoints`, `PeriodicReduction`,
`TraceDescent`, `TranscendentalDegree`): combines a ground-field periodic pair with distinct prime
word orders `r₁ < r₂`, a three-bar signed trace descent system over `RatFunc L`, and the resulting
reduction and transcendental orbit-degree invariance theorems. -/
structure PeriodicReductionDescentDegreePackage (k L E : Type) [Field k] [CharZero k]
    [IsAlgClosed k] [Field L] [Field E] [Algebra (RatFunc L) E] where
  /-- Twist exponent for the first periodic knot. -/
  n₁ : ℤ
  /-- Longitude power for the first periodic knot. -/
  m₁ : ℤ
  /-- Twist exponent for the second periodic knot. -/
  n₂ : ℤ
  /-- Longitude power for the second periodic knot. -/
  m₂ : ℤ
  /-- First prime word order (`2 < r₁`). -/
  r₁ : ℕ
  /-- Second prime word order (`r₁ < r₂`). -/
  r₂ : ℕ
  r₁_prime : r₁.Prime
  r₂_prime : r₂.Prime
  two_lt_r₁ : 2 < r₁
  r₁_lt_r₂ : r₁ < r₂
  /-- First ground-field periodic representation. -/
  rep₁ : PeripheralRepresentation k n₁ m₁
  /-- Second ground-field periodic representation. -/
  rep₂ : PeripheralRepresentation k n₂ m₂
  /-- Periodicity witness for `rep₁`. -/
  periodic₁ : rep₁.HasPeriodicWord r₁
  /-- Periodicity witness for `rep₂`. -/
  periodic₂ : rep₂.HasPeriodicWord r₂
  /-- Three-bar signed trace descent configuration over `RatFunc L`. -/
  descentData : ThreeBarSignedTraceDescentData L E

namespace PeriodicReductionDescentDegreePackage

variable {k L E : Type} [Field k] [CharZero k] [IsAlgClosed k]
  [Field L] [Field E] [Algebra (RatFunc L) E]

/-- Exact prime word orders and real cyclotomic degrees of both periodic representations. -/
theorem periodic_orders_and_degrees (P : PeriodicReductionDescentDegreePackage k L E) :
    orderOf (w P.rep₁.u P.rep₁.v) = P.r₁ ∧
      orderOf (w P.rep₂.u P.rep₂.v) = P.r₂ ∧
      (minpoly ℚ (SL2.tr (w P.rep₁.u P.rep₁.v))).natDegree = (P.r₁ - 1) / 2 ∧
      (minpoly ℚ (SL2.tr (w P.rep₂.u P.rep₂.v))).natDegree = (P.r₂ - 1) / 2 :=
  ⟨P.periodic₁.orderOf_eq P.r₁_prime, P.periodic₂.orderOf_eq P.r₂_prime,
    hasPeriodicWord_natDegree_minpoly_rat P.r₁_prime P.two_lt_r₁ P.periodic₁,
    hasPeriodicWord_natDegree_minpoly_rat P.r₂_prime (lt_trans P.two_lt_r₁ P.r₁_lt_r₂) P.periodic₂⟩

/-- Adjoining any `ℚ`-transcendental parameter `t : k` preserves both periodic word-trace degrees.
-/
theorem orbit_degrees_preserved_by_transcendental (P : PeriodicReductionDescentDegreePackage k L E)
    {t : k} (ht : Transcendental ℚ t) :
    (minpoly ℚ⟮t⟯ (SL2.tr (w P.rep₁.u P.rep₁.v))).natDegree = (P.r₁ - 1) / 2 ∧
      (minpoly ℚ⟮t⟯ (SL2.tr (w P.rep₂.u P.rep₂.v))).natDegree = (P.r₂ - 1) / 2 :=
  ⟨natDegree_minpoly_periodic_word_over_transcendental P.r₁_prime P.two_lt_r₁ P.periodic₁ ht,
    natDegree_minpoly_periodic_word_over_transcendental P.r₂_prime
      (lt_trans P.two_lt_r₁ P.r₁_lt_r₂) P.periodic₂ ht⟩

/-- Common finite-field reduction of `(rep₁, rep₂)` preserving any finite set `T` of integer
nonvanishing tests and exceeding characteristic bound `max B (max r₁ r₂)`. -/
theorem common_finite_reduction (P : PeriodicReductionDescentDegreePackage k L E)
    (T : Finset (MvPolynomial (Fin 4) ℤ))
    (hT : ∀ Q ∈ T, MvPolynomial.aeval ![P.rep₁.point.1, P.rep₂.point.1, P.rep₁.h, P.rep₂.h] Q ≠ 0)
    (B : ℕ) :
    ∃ (A : Subalgebra ℤ k) (_ : Algebra.FiniteType ℤ A) (I : Ideal A) (_hI : I.IsMaximal),
      letI := Ideal.Quotient.field I
      Finite (A ⧸ I) ∧ max B (max P.r₁ P.r₂) < ringChar (A ⧸ I) ∧
        ∃ (y₁ : PeripheralRepresentation (A ⧸ I) P.n₁ P.m₁)
          (y₂ : PeripheralRepresentation (A ⧸ I) P.n₂ P.m₂),
          IsPeripheralReduction A (Ideal.Quotient.mk I) P.rep₁ y₁ ∧
          IsPeripheralReduction A (Ideal.Quotient.mk I) P.rep₂ y₂ ∧
          y₁.HasPeriodicWord P.r₁ ∧ y₂.HasPeriodicWord P.r₂ ∧
          orderOf (w y₁.u y₁.v) = P.r₁ ∧ orderOf (w y₂.u y₂.v) = P.r₂ ∧
          ∀ Q ∈ T, MvPolynomial.aeval ![y₁.point.1, y₂.point.1, y₁.h, y₂.h] Q ≠ 0 := by
  let nVec : Fin 2 → ℤ := ![P.n₁, P.n₂]
  let mVec : Fin 2 → ℤ := ![P.m₁, P.m₂]
  let xVec : ∀ i : Fin 2, PeripheralRepresentation k (nVec i) (mVec i) := fun i ↦
    match i with
    | ⟨0, _⟩ => P.rep₁
    | ⟨1, _⟩ => P.rep₂
  let rVec : Fin 2 → ℕ := ![P.r₁, P.r₂]
  have hrVec : ∀ i : Fin 2, 2 < rVec i := by
    intro i
    fin_cases i
    · exact P.two_lt_r₁
    · exact lt_trans P.two_lt_r₁ P.r₁_lt_r₂
  have hxVec : ∀ i : Fin 2, (xVec i).HasPeriodicWord (rVec i) := by
    intro i
    fin_cases i
    · exact P.periodic₁
    · exact P.periodic₂
  obtain ⟨A, hA, I, hI, hfin, hchar, yVec, hred, hyPer, hyT⟩ :=
    exists_common_periodic_reduction xVec rVec hrVec hxVec T hT B
  let : Field (A ⧸ I) := Ideal.Quotient.field I
  refine ⟨A, hA, I, hI, hfin, hchar, yVec 0, yVec 1, hred 0, hred 1, hyPer 0, hyPer 1,
    (hyPer 0).orderOf_eq P.r₁_prime, (hyPer 1).orderOf_eq P.r₂_prime, hyT⟩

/-- Simultaneous signed trace descent across all three bars from `descentData`. -/
theorem signed_descent (P : PeriodicReductionDescentDegreePackage k L E) :
    ∃ (z₁ X₂ Y₃ Z₃ : RatFunc L),
      algebraMap (RatFunc L) E z₁ = SL2.tr (P.descentData.g₁ * P.descentData.h₁) ∧
      z₁ ^ 2 = P.descentData.p₁ ∧
      z₁.eval (RingHom.id L) P.descentData.s = SL2.tr (P.descentData.g₁₀ * P.descentData.h₁₀) ∧
      algebraMap (RatFunc L) E X₂ = SL2.tr P.descentData.g₂ ∧
      X₂ ^ 2 = P.descentData.p₂ ∧
      X₂.eval (RingHom.id L) P.descentData.s = SL2.tr P.descentData.g₂₀ ∧
      algebraMap (RatFunc L) E Y₃ =
        SL2.tr (P.descentData.g₃ * P.descentData.h₃ * P.descentData.g₃⁻¹ * P.descentData.h₃⁻¹) ∧
      algebraMap (RatFunc L) E Z₃ =
        2 * SL2.tr (P.descentData.g₃ * P.descentData.h₃) -
          SL2.tr P.descentData.g₃ * SL2.tr P.descentData.h₃ ∧
      Y₃.eval (RingHom.id L) P.descentData.s =
        SL2.tr (P.descentData.g₃₀ * P.descentData.h₃₀ *
          P.descentData.g₃₀⁻¹ * P.descentData.h₃₀⁻¹) ∧
      Z₃.eval (RingHom.id L) P.descentData.s =
        2 * SL2.tr (P.descentData.g₃₀ * P.descentData.h₃₀) -
          SL2.tr P.descentData.g₃₀ * SL2.tr P.descentData.h₃₀ ∧
      Z₃ ^ 2 = (P.descentData.X₃ ^ 2 - 4) * (P.descentData.x₃ ^ 2 - 4) + 4 * (Y₃ - 2) ∧
      ∀ a ∈ P.descentData.U, z₁.denom.eval a ≠ 0 ∧ X₂.denom.eval a ≠ 0 ∧
        Y₃.denom.eval a ≠ 0 ∧ Z₃.denom.eval a ≠ 0 :=
  P.descentData.descend_all

end PeriodicReductionDescentDegreePackage

end TranscendentalDegreeBridges

end PeriodicReductionDescentDegreeSection

/-! ### 5. Master Assembly & Flagship Cross-Leaf Theorems (All 15 Leaves Unified) -/

section MasterWeierstrassQuarticTorsionDescentSection

open ExoticS4.Characters ExoticS4.Characters.QuarticFiber ExoticS4.Characters.DoubleTwist
open SL2

/-- **Master Assembly Package (`WeierstrassQuarticTorsionDescentMaster`):**
Unites all four thematic packages and all fifteen leaf modules of Paper X §§3.3–3.4 & §5.2:
1. `sec1Quartic` (`QuarticFiber`, `QuarticJacobian`, `WeierstrassDegree`);
2. `sec2PoleTest` (`WeierstrassPlace`, `MixedDerivation`, `WeierstrassChart`, `RuledDifferential`);
3. `sec3VaryingPrimes` (`VaryingPrimes`, `TwoPrimeCharacters`, `TorsionFiber`,
   `PeripheralSpecialization`);
4. `sec4TorsionDescent` (`JointTorsionPoints`, `PeriodicReduction`, `TraceDescent`,
   `TranscendentalDegree`);
with cross-package coherence linking the Weierstrass invariants `(invIPoly, invJPoly, weight)` of
Sections 1 and 2 and linking the open condition `openPoly` of Section 3 to the ground-field
periodic pair of Section 4. -/
structure WeierstrassQuarticTorsionDescentMaster (k L E : Type) [Field k] [CharZero k]
    [IsAlgClosed k] [Field L] [CharZero L] [Algebra k L] [Field E] [Algebra (RatFunc L) E] where
  /-- Section 1 package: nonsingular binary quartic cover, Jacobian map & Weierstrass `j`-degree.
  -/
  sec1Quartic : QuarticJacobianDegreePackage k
  /-- Section 2 package: local Weierstrass valuation estimates, mixed derivations & ruled pole
  test. -/
  sec2PoleTest : WeierstrassMixedPolePackage k L
  /-- Section 3 package: varying-prime and two-prime double-twist character curves & specialization.
  -/
  sec3VaryingPrimes : VaryingPrimePeripheralPackage k
  /-- Section 4 package: joint periodic torsion points, common finite reductions, signed trace
  descent & transcendental orbit-degree invariance. -/
  sec4TorsionDescent : PeriodicReductionDescentDegreePackage k L E
  /-- Cross-package coherence (Sections 1 & 2): matching `I`-invariant polynomial. -/
  invI_eq : sec1Quartic.invIPoly = sec2PoleTest.invIPoly
  /-- Cross-package coherence (Sections 1 & 2): matching `J`-invariant polynomial. -/
  invJ_eq : sec1Quartic.invJPoly = sec2PoleTest.invJPoly
  /-- Cross-package coherence (Sections 1 & 2): matching degree weight. -/
  weight_eq : sec1Quartic.weight = sec2PoleTest.weight
  /-- Cross-package coherence (Sections 3 & 4): the ground-field periodic pair avoids
  `sec3VaryingPrimes.openPoly`. -/
  periodic_avoids_openPoly :
    MvPolynomial.aeval
      ![sec4TorsionDescent.rep₁.point.1, sec4TorsionDescent.rep₂.point.1,
        sec4TorsionDescent.rep₁.h, sec4TorsionDescent.rep₂.h]
      sec3VaryingPrimes.openPoly ≠ 0

namespace WeierstrassQuarticTorsionDescentMaster

variable {k L E : Type} [Field k] [CharZero k] [IsAlgClosed k]
  [Field L] [CharZero L] [Algebra k L] [Field E] [Algebra (RatFunc L) E]

/-- **Master Theorem 1 (Sections 1 + 2 — Leaves 1–7 Unified):**
From a coherent `WeierstrassQuarticTorsionDescentMaster`, simultaneously delivers:
1. genus-1 binary-quartic double cover with effective degree-2 infinity divisor and degree-4
   separable Hessian/sextic Jacobian map (`QuarticFiber`, `QuarticJacobian`);
2. sharp Weierstrass `j`-degree `12 * weight` (`2 ≤ weight`), coprimality of `(I, J)` and
   `(-27 I, -27 J)`, and reflection nonvanishing (`WeierstrassDegree`);
3. universal placewise regularity of the mixed differential on every short Weierstrass chart
   (`WeierstrassPlace`, `MixedDerivation`, `WeierstrassChart`);
4. vanishing of the ruled differential coefficient and unconditional constancy of every
   algebraically independent rational family on both the short Weierstrass surface and any
   binary-quartic double cover with invariants `(I, J)` (`RuledDifferential`, `QuarticJacobian`). -/
theorem master_quartic_jacobian_weierstrass_pole_test
    (M : WeierstrassQuarticTorsionDescentMaster k L E)
    [Fact (Irreducible (equation M.sec1Quartic.f))] :
    -- (1) Quartic double cover & degree-4 separable Jacobian map (Leaves 1–2)
    (genus k (FunctionField M.sec1Quartic.f) = 1 ∧
      Divisor.degree (infinityDivisor M.sec1Quartic.f) = 2 ∧
      0 ≤ infinityDivisor M.sec1Quartic.f ∧
      max (jacobianX M.sec1Quartic.f).num.natDegree
        (jacobianX M.sec1Quartic.f).denom.natDegree = 4 ∧
      Transcendental k (jacobianX M.sec1Quartic.f) ∧
      (letI := (jacobianEmbedding M.sec1Quartic.disc_ne_zero).toRingHom.toAlgebra;
        Module.finrank (JacobianFunctionField M.sec1Quartic.f)
          (FunctionField M.sec1Quartic.f) = 4 ∧
        Algebra.IsSeparable (JacobianFunctionField M.sec1Quartic.f)
          (FunctionField M.sec1Quartic.f))) ∧
    -- (2) Weierstrass invariant coprimality, sharpness & discriminant nonvanishing (Leaf 3)
    (IsCoprime M.sec1Quartic.invIPoly M.sec1Quartic.invJPoly ∧
      IsCoprime M.sec1Quartic.shortA M.sec1Quartic.shortB ∧
      4 * M.sec1Quartic.shortA ^ 3 + 27 * M.sec1Quartic.shortB ^ 2 ≠ 0) ∧
    -- (3) Ruled-surface mixed differential vanishing & Weierstrass constancy (Leaves 4–7)
    (∀ {t x y : RatFunc L}, AlgebraicIndependent k ![t, x] → y ≠ 0 →
      y ^ 2 = x ^ 3 - 27 * aeval t M.sec1Quartic.invIPoly * x -
        27 * aeval t M.sec1Quartic.invJPoly →
      (∀ δ : Derivation k L L,
        mixedDerivation ((parameterDerivation L).restrictScalars k)
          (coefficientDerivation δ) t x / y = 0) ∧
      ∃ t₀ x₀ y₀ : L, t = RatFunc.C t₀ ∧ x = RatFunc.C x₀ ∧ y = RatFunc.C y₀) ∧
    -- (4) Binary-quartic cover non-uniruledness via covariant pullback (Leaves 1–7)
    (∀ {t u w : RatFunc L}, AlgebraicIndependent k ![t, u] → w ≠ 0 →
      ∀ (f : BinaryQuartic k⟮t⟯),
        (f.invI : RatFunc L) = aeval t M.sec1Quartic.invIPoly →
        (f.invJ : RatFunc L) = aeval t M.sec1Quartic.invJPoly →
        w ^ 2 = aeval u f.dehomogenize →
        aeval u (sextic f) ≠ 0 →
        ∃ t₀ u₀ w₀ : L, t = RatFunc.C t₀ ∧ u = RatFunc.C u₀ ∧ w = RatFunc.C w₀) := by
  have hcov := M.sec1Quartic.cover_and_jacobian_summary
  have hinv := M.sec1Quartic.invariant_degree_and_reflection_summary
  refine ⟨⟨hcov.1, hcov.2.1, hcov.2.2.1, hcov.2.2.2.2.1, hcov.2.2.2.2.2.1, hcov.2.2.2.2.2.2⟩,
    ⟨hinv.2.2.1, hinv.2.2.2.1, hinv.2.2.2.2.2.2.2.1⟩, ?_, ?_⟩
  · intro t x y htx hy hcurve
    rw [M.invI_eq, M.invJ_eq] at hcurve
    have ht : Transcendental k t := htx.transcendental (0 : Fin 2)
    exact ⟨fun δ ↦ M.sec2PoleTest.ruled_mixed_vanishing δ ht hy hcurve,
      M.sec2PoleTest.weierstrass_constant htx hy hcurve⟩
  · intro t u w htu hw f hfI hfJ hcover hsext
    rw [M.invI_eq] at hfI
    rw [M.invJ_eq] at hfJ
    exact M.sec2PoleTest.quartic_cover_constant htu hw f hfI hfJ hcover hsext

/-- **Master Theorem 2 (Sections 3 + 4 — Leaves 8–13 & 15 Unified):**
From a coherent `WeierstrassQuarticTorsionDescentMaster`, simultaneously delivers:
1. fresh two-prime generic transcendental realizations and ground-field peripheral points avoiding
   `sec3VaryingPrimes.openPoly` (`VaryingPrimes`, `TwoPrimeCharacters`, `PeripheralSpecialization`);
2. fresh two-prime ground-field periodic specializations of arbitrarily large distinct prime word
   orders with common finite-field reduction (`TorsionFiber`, `JointTorsionPoints`,
   `PeriodicReduction`);
3. exact prime word orders, congruent twist shifting, common finite-field reduction, and
   `ℚ⟮t⟯`-orbit-degree invariance for the bundled periodic pair `(rep₁, rep₂)` under ANY
   transcendental parameter `t` (`TranscendentalDegree`, `CyclotomicTrace`). -/
theorem master_two_prime_periodic_reduction_orbit_degree
    (M : WeierstrassQuarticTorsionDescentMaster k L E) :
    -- (1) Two-prime generic & ground-field peripheral realizations (Leaves 8–9, 11)
    (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ M.sec3VaryingPrimes.primeBound ≤ p ∧ 5 ≤ p ∧ p < q ∧
      ∃ z z' : k × k,
        IsPeripheralPoint (M.sec3VaryingPrimes.twist p) (M.sec3VaryingPrimes.power p) z ∧
        IsPeripheralPoint (M.sec3VaryingPrimes.twist q) (M.sec3VaryingPrimes.power q) z' ∧
        MvPolynomial.aeval ![z.1, z'.1, z.2, z'.2] M.sec3VaryingPrimes.openPoly ≠ 0) ∧
    -- (2) Arbitrary-order joint periodic specialization + common finite reduction (Leaves 8–13)
    (∀ M_ord : ℕ, ∃ p q r₁ r₂ : ℕ, p.Prime ∧ q.Prime ∧ r₁.Prime ∧ r₂.Prime ∧
      M.sec3VaryingPrimes.primeBound ≤ p ∧ 5 ≤ p ∧ p < q ∧ max 2 M_ord < r₁ ∧ r₁ < r₂ ∧
      ∃ (a : PeripheralRepresentation k (M.sec3VaryingPrimes.twist p)
          (M.sec3VaryingPrimes.power p))
        (b : PeripheralRepresentation k (M.sec3VaryingPrimes.twist q)
          (M.sec3VaryingPrimes.power q)),
        a.HasPeriodicWord r₁ ∧ b.HasPeriodicWord r₂ ∧
        orderOf (w a.u a.v) = r₁ ∧ orderOf (w b.u b.v) = r₂ ∧
        MvPolynomial.aeval ![a.point.1, b.point.1, a.point.2, b.point.2]
          M.sec3VaryingPrimes.openPoly ≠ 0) ∧
    -- (3) Bundled periodic pair: exact orders, orbit degree invariance & common reduction
    (orderOf (w M.sec4TorsionDescent.rep₁.u M.sec4TorsionDescent.rep₁.v) =
        M.sec4TorsionDescent.r₁ ∧
      orderOf (w M.sec4TorsionDescent.rep₂.u M.sec4TorsionDescent.rep₂.v) =
        M.sec4TorsionDescent.r₂ ∧
      (∀ t : k, Transcendental ℚ t →
        (minpoly ℚ⟮t⟯
          (SL2.tr (w M.sec4TorsionDescent.rep₁.u M.sec4TorsionDescent.rep₁.v))).natDegree =
          (M.sec4TorsionDescent.r₁ - 1) / 2 ∧
        (minpoly ℚ⟮t⟯
          (SL2.tr (w M.sec4TorsionDescent.rep₂.u M.sec4TorsionDescent.rep₂.v))).natDegree =
          (M.sec4TorsionDescent.r₂ - 1) / 2) ∧
      ∀ (T : Finset (MvPolynomial (Fin 4) ℤ)),
        (∀ Q ∈ T, MvPolynomial.aeval
          ![M.sec4TorsionDescent.rep₁.point.1, M.sec4TorsionDescent.rep₂.point.1,
            M.sec4TorsionDescent.rep₁.h, M.sec4TorsionDescent.rep₂.h] Q ≠ 0) →
        ∀ B : ℕ,
          ∃ (A : Subalgebra ℤ k) (_ : Algebra.FiniteType ℤ A) (I : Ideal A) (_hI : I.IsMaximal),
            letI := Ideal.Quotient.field I
            Finite (A ⧸ I) ∧
              max B (max M.sec4TorsionDescent.r₁ M.sec4TorsionDescent.r₂) < ringChar (A ⧸ I) ∧
              ∃ (y₁ : PeripheralRepresentation (A ⧸ I)
                  M.sec4TorsionDescent.n₁ M.sec4TorsionDescent.m₁)
                (y₂ : PeripheralRepresentation (A ⧸ I)
                  M.sec4TorsionDescent.n₂ M.sec4TorsionDescent.m₂),
                IsPeripheralReduction A (Ideal.Quotient.mk I) M.sec4TorsionDescent.rep₁ y₁ ∧
                IsPeripheralReduction A (Ideal.Quotient.mk I) M.sec4TorsionDescent.rep₂ y₂ ∧
                orderOf (w y₁.u y₁.v) = M.sec4TorsionDescent.r₁ ∧
                orderOf (w y₂.u y₂.v) = M.sec4TorsionDescent.r₂ ∧
                ∀ Q ∈ T, MvPolynomial.aeval ![y₁.point.1, y₂.point.1, y₁.h, y₂.h] Q ≠ 0) := by
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨p, q, hp, hq, hN, hp5, hpq, z, z', hz, hz', _, _, hne⟩ :=
      M.sec3VaryingPrimes.ground_field_two_prime_realization
    exact ⟨p, q, hp, hq, hN, hp5, hpq, z, z', hz, hz', hne⟩
  · intro M_ord
    obtain ⟨p, q, r₁, r₂, hp, hq, hr₁, hr₂, hN, hp5, hpq, hM, hr₁₂, a, b, ha, hb, hoa, hob, _, _,
      hab⟩ := exists_two_prime_joint_periodic_over_base M.sec3VaryingPrimes.primeBound M_ord
        M.sec3VaryingPrimes.twist M.sec3VaryingPrimes.power M.sec3VaryingPrimes.twist_spec
        M.sec3VaryingPrimes.power_spec M.sec3VaryingPrimes.openPoly
        M.sec3VaryingPrimes.openPoly_ne_zero
    exact ⟨p, q, r₁, r₂, hp, hq, hr₁, hr₂, hN, hp5, hpq, hM, hr₁₂, a, b, ha, hb, hoa, hob, hab⟩
  · have hord := M.sec4TorsionDescent.periodic_orders_and_degrees
    refine ⟨hord.1, hord.2.1,
      fun t ht ↦ M.sec4TorsionDescent.orbit_degrees_preserved_by_transcendental ht,
      fun T hT B ↦ ?_⟩
    obtain ⟨A, hA, I, hI, hfin, hchar, y₁, y₂, hr1, hr2, _, _, ho1, ho2, hT'⟩ :=
      M.sec4TorsionDescent.common_finite_reduction T hT B
    exact ⟨A, hA, I, hI, hfin, hchar, y₁, y₂, hr1, hr2, ho1, ho2, hT'⟩

/-- **Master Theorem 3 (Sections 1 + 4 — Leaves 2, 14, 15 Unified):**
Simultaneous three-bar signed trace descent (`TraceDescent`) together with minimal-polynomial
degree invariance across `RatFunc k`, `RatFunc (RatFunc k)`, and `k⟮jacobianX f⟯`
(`QuarticJacobian` + `TranscendentalDegree`). -/
theorem master_signed_trace_descent_and_transcendental_degree
    (M : WeierstrassQuarticTorsionDescentMaster k L E) :
    -- (1) Simultaneous three-bar signed trace descent (Leaf 14)
    (∃ (z₁ X₂ Y₃ Z₃ : RatFunc L),
      algebraMap (RatFunc L) E z₁ = tr (M.sec4TorsionDescent.descentData.g₁ *
        M.sec4TorsionDescent.descentData.h₁) ∧
      z₁ ^ 2 = M.sec4TorsionDescent.descentData.p₁ ∧
      z₁.eval (RingHom.id L) M.sec4TorsionDescent.descentData.s =
        tr (M.sec4TorsionDescent.descentData.g₁₀ * M.sec4TorsionDescent.descentData.h₁₀) ∧
      algebraMap (RatFunc L) E X₂ = tr M.sec4TorsionDescent.descentData.g₂ ∧
      X₂ ^ 2 = M.sec4TorsionDescent.descentData.p₂ ∧
      X₂.eval (RingHom.id L) M.sec4TorsionDescent.descentData.s =
        tr M.sec4TorsionDescent.descentData.g₂₀ ∧
      algebraMap (RatFunc L) E Y₃ = tr (M.sec4TorsionDescent.descentData.g₃ *
        M.sec4TorsionDescent.descentData.h₃ * M.sec4TorsionDescent.descentData.g₃⁻¹ *
        M.sec4TorsionDescent.descentData.h₃⁻¹) ∧
      algebraMap (RatFunc L) E Z₃ =
        2 * tr (M.sec4TorsionDescent.descentData.g₃ * M.sec4TorsionDescent.descentData.h₃) -
          tr M.sec4TorsionDescent.descentData.g₃ * tr M.sec4TorsionDescent.descentData.h₃ ∧
      Z₃ ^ 2 = (M.sec4TorsionDescent.descentData.X₃ ^ 2 - 4) *
        (M.sec4TorsionDescent.descentData.x₃ ^ 2 - 4) + 4 * (Y₃ - 2) ∧
      ∀ a ∈ M.sec4TorsionDescent.descentData.U,
        z₁.denom.eval a ≠ 0 ∧ X₂.denom.eval a ≠ 0 ∧
        Y₃.denom.eval a ≠ 0 ∧ Z₃.denom.eval a ≠ 0) ∧
    -- (2) Transcendental orbit-degree invariance over `jacobianX f` (Leaves 2 & 15)
    (∀ {F : Type*} [Field F] [Algebra k F] [Algebra (RatFunc k) F] [IsScalarTower k (RatFunc k) F]
      {a : F}, IsIntegral k a →
      (minpoly (RatFunc k) a).natDegree = (minpoly k a).natDegree ∧
      (minpoly k⟮algebraMap (RatFunc k) F (jacobianX M.sec1Quartic.f)⟯ a).natDegree =
        (minpoly k a).natDegree) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨z₁, X₂, Y₃, Z₃, hz₁, hz₁sq, hz₁pin, hX₂, hX₂sq, hX₂pin, hY₃, hZ₃, _, _, hZ₃sq,
      hreg⟩ := M.sec4TorsionDescent.signed_descent
    exact ⟨z₁, X₂, Y₃, Z₃, hz₁, hz₁sq, hz₁pin, hX₂, hX₂sq, hX₂pin, hY₃, hZ₃, hZ₃sq, hreg⟩
  · intro F _ _ _ _ a ha
    exact ⟨natDegree_minpoly_ratFunc ha,
      natDegree_minpoly_adjoin_jacobianX M.sec1Quartic.disc_ne_zero ha⟩

/-- **Capstone Theorem (Paper X §§3.3–3.4 & §5.2 — All 15 `Paper.Characters` Leaves Unified):**
From a single coherent `WeierstrassQuarticTorsionDescentMaster k L E`, simultaneously delivers:
1. the genus-1 binary-quartic double cover, degree-2 effective infinity divisor, and degree-4
   separable Hessian/sextic Jacobian map (`QuarticFiber`, `QuarticJacobian`);
2. sharp `j`-degree `12 * weight`, coprimality, and unconditional constancy of every algebraically
   independent rational family on both the Weierstrass curve and any binary-quartic cover with
   invariants `(I, J)` (`WeierstrassDegree`, `WeierstrassPlace`, `MixedDerivation`,
   `WeierstrassChart`, `RuledDifferential`);
3. two-prime generic transcendental realizations, ground-field peripheral points, and
   arbitrary-order joint periodic torsion specializations avoiding `openPoly` (`VaryingPrimes`,
   `TwoPrimeCharacters`, `TorsionFiber`, `PeripheralSpecialization`, `JointTorsionPoints`);
4. common finite-field reduction of the bundled periodic pair preserving exact prime word orders
   and all nonvanishing integer tests (`PeriodicReduction`);
5. simultaneous three-bar signed trace descent on `U` (`TraceDescent`) and transcendental
   orbit-degree invariance over both `ℚ⟮t⟯` and `k⟮jacobianX f⟯` (`TranscendentalDegree`). -/
theorem capstone_weierstrass_quartic_torsion_descent
    (M : WeierstrassQuarticTorsionDescentMaster k L E)
    [Fact (Irreducible (equation M.sec1Quartic.f))] :
    -- (1) Quartic double cover, infinity divisor & degree-4 separable Jacobian map (Leaves 1–2)
    (genus k (FunctionField M.sec1Quartic.f) = 1 ∧
      Divisor.degree (infinityDivisor M.sec1Quartic.f) = 2 ∧
      (letI := (jacobianEmbedding M.sec1Quartic.disc_ne_zero).toRingHom.toAlgebra;
        Module.finrank (JacobianFunctionField M.sec1Quartic.f)
          (FunctionField M.sec1Quartic.f) = 4 ∧
        Algebra.IsSeparable (JacobianFunctionField M.sec1Quartic.f)
          (FunctionField M.sec1Quartic.f))) ∧
    -- (2) Sharp Weierstrass j-degree & binary-quartic non-uniruledness (Leaves 1–7)
    (IsCoprime M.sec1Quartic.invIPoly M.sec1Quartic.invJPoly ∧
      ∀ {t u w : RatFunc L}, AlgebraicIndependent k ![t, u] → w ≠ 0 →
        ∀ (f : BinaryQuartic k⟮t⟯),
          (f.invI : RatFunc L) = aeval t M.sec1Quartic.invIPoly →
          (f.invJ : RatFunc L) = aeval t M.sec1Quartic.invJPoly →
          w ^ 2 = aeval u f.dehomogenize →
          aeval u (sextic f) ≠ 0 →
          ∃ t₀ u₀ w₀ : L, t = RatFunc.C t₀ ∧ u = RatFunc.C u₀ ∧ w = RatFunc.C w₀) ∧
    -- (3) Two-prime peripheral density & joint periodic specialization (Leaves 8–12)
    (∀ M_ord : ℕ, ∃ p q r₁ r₂ : ℕ, p.Prime ∧ q.Prime ∧ r₁.Prime ∧ r₂.Prime ∧
      M.sec3VaryingPrimes.primeBound ≤ p ∧ 5 ≤ p ∧ p < q ∧ max 2 M_ord < r₁ ∧ r₁ < r₂ ∧
      ∃ (a : PeripheralRepresentation k (M.sec3VaryingPrimes.twist p)
          (M.sec3VaryingPrimes.power p))
        (b : PeripheralRepresentation k (M.sec3VaryingPrimes.twist q)
          (M.sec3VaryingPrimes.power q)),
        a.HasPeriodicWord r₁ ∧ b.HasPeriodicWord r₂ ∧
        orderOf (w a.u a.v) = r₁ ∧ orderOf (w b.u b.v) = r₂ ∧
        MvPolynomial.aeval ![a.point.1, b.point.1, a.point.2, b.point.2]
          M.sec3VaryingPrimes.openPoly ≠ 0) ∧
    -- (4) Common finite-field reduction of bundled periodic pair (Leaf 13)
    (∀ (T : Finset (MvPolynomial (Fin 4) ℤ)),
      (∀ Q ∈ T, MvPolynomial.aeval
        ![M.sec4TorsionDescent.rep₁.point.1, M.sec4TorsionDescent.rep₂.point.1,
          M.sec4TorsionDescent.rep₁.h, M.sec4TorsionDescent.rep₂.h] Q ≠ 0) →
      ∀ B : ℕ,
        ∃ (A : Subalgebra ℤ k) (_ : Algebra.FiniteType ℤ A) (I : Ideal A) (_hI : I.IsMaximal),
          letI := Ideal.Quotient.field I
          Finite (A ⧸ I) ∧
            max B (max M.sec4TorsionDescent.r₁ M.sec4TorsionDescent.r₂) < ringChar (A ⧸ I) ∧
            ∃ (y₁ : PeripheralRepresentation (A ⧸ I)
                M.sec4TorsionDescent.n₁ M.sec4TorsionDescent.m₁)
              (y₂ : PeripheralRepresentation (A ⧸ I)
                M.sec4TorsionDescent.n₂ M.sec4TorsionDescent.m₂),
              IsPeripheralReduction A (Ideal.Quotient.mk I) M.sec4TorsionDescent.rep₁ y₁ ∧
              IsPeripheralReduction A (Ideal.Quotient.mk I) M.sec4TorsionDescent.rep₂ y₂ ∧
              orderOf (w y₁.u y₁.v) = M.sec4TorsionDescent.r₁ ∧
              orderOf (w y₂.u y₂.v) = M.sec4TorsionDescent.r₂ ∧
              ∀ Q ∈ T, MvPolynomial.aeval ![y₁.point.1, y₂.point.1, y₁.h, y₂.h] Q ≠ 0) ∧
    -- (5) Three-bar signed trace descent & transcendental orbit-degree invariance (Leaves 14–15)
    ((∃ (z₁ X₂ Y₃ Z₃ : RatFunc L),
        algebraMap (RatFunc L) E z₁ = tr (M.sec4TorsionDescent.descentData.g₁ *
          M.sec4TorsionDescent.descentData.h₁) ∧
        algebraMap (RatFunc L) E X₂ = tr M.sec4TorsionDescent.descentData.g₂ ∧
        algebraMap (RatFunc L) E Y₃ = tr (M.sec4TorsionDescent.descentData.g₃ *
          M.sec4TorsionDescent.descentData.h₃ * M.sec4TorsionDescent.descentData.g₃⁻¹ *
          M.sec4TorsionDescent.descentData.h₃⁻¹) ∧
        Z₃ ^ 2 = (M.sec4TorsionDescent.descentData.X₃ ^ 2 - 4) *
          (M.sec4TorsionDescent.descentData.x₃ ^ 2 - 4) + 4 * (Y₃ - 2) ∧
        ∀ a ∈ M.sec4TorsionDescent.descentData.U,
          z₁.denom.eval a ≠ 0 ∧ X₂.denom.eval a ≠ 0 ∧
          Y₃.denom.eval a ≠ 0 ∧ Z₃.denom.eval a ≠ 0) ∧
      (∀ t : k, Transcendental ℚ t →
        (minpoly ℚ⟮t⟯
          (SL2.tr (w M.sec4TorsionDescent.rep₁.u M.sec4TorsionDescent.rep₁.v))).natDegree =
            (M.sec4TorsionDescent.r₁ - 1) / 2 ∧
        (minpoly ℚ⟮t⟯
          (SL2.tr (w M.sec4TorsionDescent.rep₂.u M.sec4TorsionDescent.rep₂.v))).natDegree =
            (M.sec4TorsionDescent.r₂ - 1) / 2) ∧
      (∀ {F : Type*} [Field F] [Algebra k F] [Algebra (RatFunc k) F]
        [IsScalarTower k (RatFunc k) F] {a : F}, IsIntegral k a →
        (minpoly k⟮algebraMap (RatFunc k) F (jacobianX M.sec1Quartic.f)⟯ a).natDegree =
          (minpoly k a).natDegree)) := by
  have hm1 := M.master_quartic_jacobian_weierstrass_pole_test
  have hm2 := M.master_two_prime_periodic_reduction_orbit_degree
  have hm3 := M.master_signed_trace_descent_and_transcendental_degree
  refine ⟨⟨hm1.1.1, hm1.1.2.1, hm1.1.2.2.2.2.2⟩, ⟨hm1.2.1.1, hm1.2.2.2⟩, hm2.2.1, hm2.2.2.2.2.2,
    ?_, hm2.2.2.2.2.1, fun ha ↦ (hm3.2 ha).2⟩
  obtain ⟨z₁, X₂, Y₃, Z₃, hz₁, _, _, hX₂, _, _, hY₃, _, hZ₃sq, hreg⟩ := hm3.1
  exact ⟨z₁, X₂, Y₃, Z₃, hz₁, hX₂, hY₃, hZ₃sq, hreg⟩

end WeierstrassQuarticTorsionDescentMaster

end MasterWeierstrassQuarticTorsionDescentSection

end ExoticS4.Characters.WeierstrassQuarticTorsionDescentAssembly


