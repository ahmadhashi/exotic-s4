module

public import ExoticS4.Lib.Annular.ArcChains
public import ExoticS4.Lib.Annular.Normalization
public import ExoticS4.Lib.Annular.RelativeChains
public import ExoticS4.Lib.Annular.UnreducedChains
public import ExoticS4.Lib.Annular.IdentitySector
public import ExoticS4.Lib.Annular.MatchingCupAdjoints
public import ExoticS4.Lib.Annular.MatchingFoamCut
public import ExoticS4.Lib.Annular.OuterMark
public import ExoticS4.Lib.Annular.OuterMarkCount
public import ExoticS4.Lib.Annular.CocenterFlip
public import ExoticS4.Lib.Annular.MarkedCocenter
public import ExoticS4.Lib.Annular.PlanarStack
public import ExoticS4.Lib.Annular.OrientedCore
public import ExoticS4.Lib.Annular.CutCoherence
public import ExoticS4.Lib.Annular.ReducedBand

/-!
# Matching cocenter, cyclic chains, cup adjoints, planar stacking & reduced band assembly

Pure-library assembly unifying 15 `ExoticS4.Lib.Annular.*` leaf modules across five bridged
sections:

1. **Positive, Normalized & Unreduced Matching Cyclic Chains, Identity Sector & Foam Cut**
   (`ArcChains`, `Normalization`, `RelativeChains`, `UnreducedChains`, `IdentitySector`,
   `MatchingFoamCut`):
   Develops the strict circle-drop and degree-zero/positive-weight splitting calculus on `Arc₀`
   and `matchingDisk`, proves full three-way cohomology equivalences and `(h ≤ 0, h + q ≥ 0)`
   support transfer (`CohHLE 0`, `CohGE 0`) across positive, relative normalized, and unreduced
   cyclic matching chains, characterizes the bidegree-`(0, 0)` identity sector and its cocycle
   and length-zero retraction properties, and lifts the entire equivalence and identity-sector
   bridge across `noncrossingDGComparison` to `foamMatchingDisk` and `foamCutMap`.
2. **Matching Cup Adjoints, Graded Hom Ranks & Non-Representability**
   (`MatchingCupAdjoints`, bridged with `ArcChains`, `Normalization`, `MatchingFoamCut`):
   Establishes diagonal/off-diagonal Hom finrank bounds on `matchingDisk` and `foamMatchingDisk`,
   degree-zero and degree-two cohomology ranks at `m = 0` vs `m = 1`, shift-invariant
   non-representability of the two-foot cup under both homological and quantum shifts, and
   impossibility of normalized left/right adjunctions on both the arc matching model and the
   reduced foam matching model.
3. **Nested Outer-Mark Elimination, Two-Ray Ballot Bounds & Weight-Two Marked Cocenter**
   (`OuterMark`, `OuterMarkCount`, `CocenterFlip`, `MarkedCocenter`, bridged with `ArcChains`,
   `Normalization`, `RelativeChains`, `UnreducedChains`, `MatchingFoamCut`):
   Develops enclosing-depth and parent-pair surgery combinatorics (including exact circle drop
   and quantum-degree-one proof for parent flip saddles), characterizes `cutOuterPerm` and
   `outerMarkEmbedding` in every arity (including exact zero-foot vanishing and positivity for
   `m ≥ 1`), proves that every cocenter / cyclic-trace functional on `matchingDisk` (and in
   particular the canonical projection to cyclic Hochschild cohomology `(complex hT r).H`,
   `(normalizedComplex hT r).H`, `(unreducedComplex hT r).H`, and the foam cut cohomology)
   automatically satisfies `RestorativeBalance`, and deduces the two-ray ballot upper bound
   `TauCeti.halfCount (2 * m) 2` on the weight-two cyclic cocenter.
4. **Planar Cut Stacking, Seam-Marked Oriented Cores, Three-Way Coherence & Reduced Band Actions**
   (`PlanarStack`, `OrientedCore`, `CutCoherence`, `ReducedBand`):
   Develops the full `seam`/`exterior` biadditive interchange calculus for `PlanarStack.pairing`
   and `complexHEquiv`, winding parity/additivity/reversal/negation calculus for `SeamedWeb` and
   oriented parallel `core P` alongside `MeridionalCut` longitudinal degree, naturality and
   conjugation laws for the three-way associativity isomorphism `objAssocIso` and `unitWeb` /
   `seamUnit`, and full `k`-bilinear interchange and associativity coherence for the reduced
   foam band action `reducedPairing` and `reducedAssocIso`.
5. **Master Matching Cocenter, Cyclic Chains & Reduced Band Assembly**:
   Bundles all four packages into `MatchingCocenterCyclicChainsMasterPackage` and proves
   flagship cross-leaf theorems uniting all 15 leaves.
-/

@[expose] public noncomputable section

set_option maxSynthPendingDepth 16
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ExoticS4.Annular.MatchingCocenterCyclicChainsAssembly

open CategoryTheory Equiv ExoticS4.Gl2 ExoticS4.Gl2.Annular ExoticS4.Annular
open ExoticS4.Hochschild ExoticS4.Hochschild.Unreduced

/-! ## Section 1: Positive, Normalized & Unreduced Cyclic Chains, Identity Sector & Foam Cut -/

section MatchingCyclicChainsAndFoamCut

section ArcAndMatchingWeightCalculus

variable {O R k : Type} [Fintype O] [CommRing R] [Invertible (2 : R)]
  [CommRing k] [Algebra k R] {P : Pigments R}

omit [Invertible (2 : R)] [CommRing k] [Algebra k R] in
/-- Distinct arc objects have strictly fewer closed circles than base points. -/
theorem circles_lt_of_ne {a b : Arc P k O} (hab : a ≠ b) :
    Arc₀.circles a b < Fintype.card O :=
  lt_of_le_of_ne (circles_le a b) fun h => hab (eq_of_circles_eq_card a b h)

/-- The circle count reaches `Fintype.card O` if and only if the two arc objects coincide. -/
theorem circles_eq_card_iff (a b : Arc P k O) :
    Arc₀.circles a b = Fintype.card O ↔ a = b :=
  ⟨eq_of_circles_eq_card a b, fun h => h ▸ Arc₀.circles_self a⟩

omit [Invertible (2 : R)] [CommRing k] [Algebra k R] in
/-- Every dotted basis arrow has either degree zero or strictly positive quantum degree. -/
theorem dotted_degree_eq_zero_or_pos (a b : Arc P k O)
    (S : Finset (Quotient (Perm.SameCycle.setoid (b.perm⁻¹ * a.perm)))) :
    Arc₀.degree a b S = 0 ∨ 0 < Arc₀.degree a b S := by
  have h := dotted_degree_nonneg a b S
  omega

/-- A dotted basis arrow has strictly positive quantum degree iff it is off-diagonal or dotted. -/
theorem dotted_degree_pos_iff (a b : Arc P k O)
    (S : Finset (Quotient (Perm.SameCycle.setoid (b.perm⁻¹ * a.perm)))) :
    0 < Arc₀.degree a b S ↔ a ≠ b ∨ S.Nonempty := by
  constructor
  · intro hpos
    by_contra h
    push Not at h
    have h0 : Arc₀.degree a b S = 0 :=
      (dotted_degree_zero_iff a b S).2 ⟨h.1, h.2⟩
    omega
  · intro h
    rcases dotted_degree_eq_zero_or_pos a b S with h0 | hpos
    · rcases (dotted_degree_zero_iff a b S).1 h0 with ⟨rfl, rfl⟩
      rcases h with hne | ⟨x, hx⟩
      · exact (hne rfl).elim
      · exact (Finset.notMem_empty x hx).elim
    · exact hpos

variable (hT : Transcendental k P.teeVal)

/-- Every negative-degree morphism in `Arc₀` vanishes. -/
theorem eq_zero_of_mem_homDeg_neg {a b : Arc P k O} {q : ℤ} (hq : q < 0)
    {x : (Arc₀.reduce P k O).obj a ⟶ (Arc₀.reduce P k O).obj b}
    (hx : x ∈ Arc₀.homDeg hT a b q) : x = 0 := by
  rw [homDeg_neg hT a b hq] at hx
  exact (Submodule.mem_bot k).1 hx

/-- Every degree-zero off-diagonal morphism in `Arc₀` vanishes. -/
theorem eq_zero_of_mem_homDeg_zero_of_ne {a b : Arc P k O} (hab : a ≠ b)
    {x : (Arc₀.reduce P k O).obj a ⟶ (Arc₀.reduce P k O).obj b}
    (hx : x ∈ Arc₀.homDeg hT a b 0) : x = 0 := by
  rw [homDeg_zero_of_ne hT a b hab] at hx
  exact (Submodule.mem_bot k).1 hx

/-- Every degree-zero endomorphism in `Arc₀` is a `k`-scalar multiple of the identity. -/
theorem exists_smul_id_of_mem_homDeg_zero {a : Arc P k O}
    {x : (Arc₀.reduce P k O).obj a ⟶ (Arc₀.reduce P k O).obj a}
    (hx : x ∈ Arc₀.homDeg hT a a 0) :
    ∃ t : k, x = t • 𝟙 ((Arc₀.reduce P k O).obj a) := by
  rw [homDeg_self_zero hT a] at hx
  obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.1 hx
  exact ⟨t, ht.symm⟩

/-- Degree-zero and positive-weight arc morphisms meet trivially. -/
theorem hom_zero_inf_positive_eq_bot (a b : Arc P k O) :
    Arc₀.homDeg hT a b 0 ⊓ positiveHom hT a b = ⊥ :=
  (hom_zero_isCompl_positive hT a b).inf_eq_bot

/-- Degree-zero and positive-weight arc morphisms span the entire morphism space. -/
theorem hom_zero_sup_positive_eq_top (a b : Arc P k O) :
    Arc₀.homDeg hT a b 0 ⊔ positiveHom hT a b = ⊤ :=
  (hom_zero_isCompl_positive hT a b).sup_eq_top

/-- Any morphism between distinct arc objects lies in the positive-weight submodule. -/
theorem positiveHom_eq_top_of_ne {a b : Arc P k O} (hab : a ≠ b) :
    positiveHom hT a b = ⊤ := by
  have h := hom_zero_sup_positive_eq_top hT a b
  rw [homDeg_zero_of_ne hT a b hab, bot_sup_eq] at h
  exact h

/-- A morphism lying in both degree zero and positive weight is zero. -/
theorem eq_zero_of_mem_homDeg_zero_and_positive {a b : Arc P k O}
    {x : (Arc₀.reduce P k O).obj a ⟶ (Arc₀.reduce P k O).obj b}
    (h0 : x ∈ Arc₀.homDeg hT a b 0) (hp : x ∈ positiveHom hT a b) : x = 0 := by
  have hmem : x ∈ Arc₀.homDeg hT a b 0 ⊓ positiveHom hT a b := ⟨h0, hp⟩
  rw [hom_zero_inf_positive_eq_bot hT a b] at hmem
  exact (Submodule.mem_bot k).1 hmem

/-- Every arc morphism decomposes uniquely as a degree-zero piece plus a positive-weight piece. -/
theorem existsUnique_zero_add_positive (a b : Arc P k O)
    (x : (Arc₀.reduce P k O).obj a ⟶ (Arc₀.reduce P k O).obj b) :
    ∃! p : (Arc₀.homDeg hT a b 0) × (positiveHom hT a b), p.1.val + p.2.val = x := by
  have hmem : x ∈ Arc₀.homDeg hT a b 0 ⊔ positiveHom hT a b := by
    rw [hom_zero_sup_positive_eq_top hT a b]
    trivial
  obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.1 hmem
  refine ⟨⟨⟨u, hu⟩, ⟨v, hv⟩⟩, huv, ?_⟩
  rintro ⟨⟨u', hu'⟩, ⟨v', hv'⟩⟩ h'
  have hsub : u' - u = v - v' := by
    have hsum : u' + v' = u + v := h'.trans huv.symm
    exact eq_sub_of_add_eq (by rw [sub_add_eq_add_sub, hsum, add_sub_cancel_left])
  have h0 : u' - u ∈ Arc₀.homDeg hT a b 0 := Submodule.sub_mem _ hu' hu
  have hp : u' - u ∈ positiveHom hT a b := hsub ▸ Submodule.sub_mem _ hv hv'
  have hz : u' - u = 0 := eq_zero_of_mem_homDeg_zero_and_positive hT h0 hp
  have hu_eq : u' = u := sub_eq_zero.1 hz
  have hv_eq : v' = v := by
    rw [hz] at hsub
    exact (sub_eq_zero.1 hsub.symm).symm
  exact Prod.ext (Subtype.ext hu_eq) (Subtype.ext hv_eq)

/-- Under relative reduction, any degree-zero morphism maps to zero. -/
theorem reducedHomEquivPositive_mk_zero {a b : Arc P k O}
    {x : (Arc₀.reduce P k O).obj a ⟶ (Arc₀.reduce P k O).obj b}
    (hx : x ∈ Arc₀.homDeg hT a b 0) :
    reducedHomEquivPositive hT a b (Submodule.Quotient.mk x) = 0 := by
  have hq : (Submodule.Quotient.mk x :
      ((Arc₀.reduce P k O).obj a ⟶ (Arc₀.reduce P k O).obj b) ⧸ Arc₀.homDeg hT a b 0) = 0 :=
    (Submodule.Quotient.mk_eq_zero _).2 hx
  rw [hq, map_zero]

/-- The inverse of `reducedHomEquivPositive` takes a positive arrow to its coset. -/
theorem reducedHomEquivPositive_symm_apply {a b : Arc P k O} (x : positiveHom hT a b) :
    (reducedHomEquivPositive hT a b).symm x = Submodule.Quotient.mk x.val := by
  apply (reducedHomEquivPositive hT a b).injective
  rw [LinearEquiv.apply_symm_apply, reducedHomEquivPositive_mk]

/-- On positive-weight arrows, quotienting by degree zero is injective. -/
theorem mk_injective_on_positive (a b : Arc P k O) :
    Function.Injective (fun x : positiveHom hT a b =>
      (Submodule.Quotient.mk x.val :
        ((Arc₀.reduce P k O).obj a ⟶ (Arc₀.reduce P k O).obj b) ⧸ Arc₀.homDeg hT a b 0)) := by
  intro x y hxy
  have := congrArg (reducedHomEquivPositive hT a b) hxy
  simpa only [reducedHomEquivPositive_mk] using this

/-- Every positive-degree `homDeg` piece is contained in `positiveHom`. -/
theorem homDeg_le_positiveHom (a b : Arc P k O) {q : ℤ} (hq : 0 < q) :
    Arc₀.homDeg hT a b q ≤ positiveHom hT a b :=
  le_iSup_of_le q (le_iSup_of_le hq le_rfl)

omit [Invertible (2 : R)] [CommRing k] [Algebra k R] in
/-- Two noncrossing matchings have the same arc image iff they are equal. -/
theorem matching_toArc_eq_iff {m : ℕ} (r a b : Matching m) :
    Matching.toArc P k r a = Matching.toArc P k r b ↔ a = b :=
  (matching_toArc_injective (P := P) (k := k) r).eq_iff

/-- For noncrossing matchings on `2 * m` feet, the closed circle count is at most `m`. -/
theorem matching_circleCount_le {m : ℕ} (a b : Matching m) : a.circleCount b ≤ m := by
  classical
  have h1 : a.circleCount b =
      Fintype.card (Quotient (Perm.SameCycle.setoid (a.evenPerm b))) :=
    (Matching.card_cycles_evenPerm a b).symm.trans Nat.card_eq_fintype_card
  rw [h1]
  exact (Fintype.card_le_of_surjective (Quotient.mk _) Quotient.mk_surjective).trans_eq
    (Matching.card_evens a)

/-- Two noncrossing matchings on `2 * m` feet form `m` closed circles iff they are equal. -/
theorem matching_circleCount_eq_iff {m : ℕ} (a b : Matching m) :
    a.circleCount b = m ↔ a = b := by
  constructor
  · intro h
    classical
    have hc : Fintype.card (Quotient (Perm.SameCycle.setoid (a.evenPerm b))) =
        Fintype.card (Matching.Evens m) :=
      Nat.card_eq_fintype_card.symm.trans
        ((Matching.card_cycles_evenPerm a b).trans (h.trans (Matching.card_evens a).symm))
    have hinj : Function.Injective
        (Quotient.mk (Perm.SameCycle.setoid (a.evenPerm b))) :=
      ((Fintype.bijective_iff_surjective_and_card _).2 ⟨Quotient.mk_surjective, hc.symm⟩).1
    have h1 : a.evenPerm b = 1 :=
      Equiv.ext fun x => hinj (Quotient.sound ((Perm.SameCycle.refl _ x).apply_left))
    have hev : ∀ i : Fin (2 * m), Even i.val → a.σ i = b.σ i := fun i hi => by
      have happly := congrArg (fun π : Perm (Matching.Evens m) => (π ⟨i, hi⟩).val) h1
      change b.σ (a.σ i) = i at happly
      exact b.σ.injective (by rw [b.invol]; exact happly)
    have hσ : a.σ = b.σ := Equiv.ext fun i => by
      by_cases hi : Even i.val
      · exact hev i hi
      · exact b.σ.injective (by
          simpa only [Matching.σ_σ] using (hev (a.σ i) ((a.even_apply_iff i).2 hi)).symm)
    cases a; cases b; cases hσ; rfl
  · rintro rfl
    exact a.circleCount_self

/-- Distinct noncrossing matchings on `2 * m` feet form strictly fewer than `m` circles. -/
theorem matching_circleCount_lt_of_ne {m : ℕ} {a b : Matching m} (hab : a ≠ b) :
    a.circleCount b < m :=
  lt_of_le_of_ne (matching_circleCount_le a b)
    fun h => hab ((matching_circleCount_eq_iff a b).1 h)

/-- Negative quantum-degree Hom pieces vanish in `matchingDisk hT r`. -/
theorem matchingDisk_hom_neg_eq_bot {m : ℕ} (r a b : Matching m) {q : ℤ} (hq : q < 0) :
    ((matchingDisk hT r).Hom a b).deg 0 q = ⊥ :=
  homDeg_neg hT (Matching.toArc P k r a) (Matching.toArc P k r b) hq

/-- Every non-zero homological degree piece of a `matchingDisk` Hom complex vanishes. -/
theorem matchingDisk_hom_hdeg_ne_zero {m : ℕ} (r a b : Matching m) {h q : ℤ} (hh : h ≠ 0) :
    ((matchingDisk hT r).Hom a b).deg h q = ⊥ := by
  change (if h = 0 then Arc₀.homDeg hT (Matching.toArc P k r a) (Matching.toArc P k r b) q
    else ⊥) = ⊥
  simp [hh]

/-- The differential on every `matchingDisk` Hom complex is identically zero. -/
theorem matchingDisk_hom_d_eq_zero {m : ℕ} (r a b : Matching m) :
    ((matchingDisk hT r).Hom a b).d = 0 := rfl

end ArcAndMatchingWeightCalculus

section ThreeWayCyclicComparison

variable {R k : Type} [CommRing R] [Invertible (2 : R)] [CommRing k] [Algebra k R]
  {P : Pigments R} (hT : Transcendental k P.teeVal)

/-- Helper: if a chain map `φ : A → B` is a quasi-isomorphism, it induces a `LinearEquiv` on `H`. -/
def quasiIsoEquivH {A B : GComplex k} (φ : GComplex.Hom A B) (hφ : φ.QuasiIso) :
    A.H ≃ₗ[k] B.H :=
  LinearEquiv.ofBijective φ.mapH hφ

@[simp] theorem quasiIsoEquivH_apply {A B : GComplex k} (φ : GComplex.Hom A B)
    (hφ : φ.QuasiIso) (ξ : A.H) :
    quasiIsoEquivH φ hφ ξ = φ.mapH ξ := rfl

/-- Projection onto `H^{h,q}` fixes every element of `H^{h,q}`. -/
theorem HProj_of_mem {A : GComplex k} {h q : ℤ} {ξ : A.H} (hξ : ξ ∈ A.Hdeg h q) :
    A.HProj (h, q) ξ = ξ := by
  obtain ⟨x, hx_d, hx_deg, rfl⟩ := A.exists_cls_of_mem_Hdeg hξ
  rw [GComplex.HProj_cls]
  have hp : A.proj (h, q) x = x := A.proj_of_mem (h, q) hx_deg
  simp [GComplex.cls, hp]

/-- Any quasi-isomorphism transfers `Hdeg h q = ⊥` in both directions. -/
theorem Hdeg_eq_bot_iff_of_quasiIso {A B : GComplex k} (φ : GComplex.Hom A B)
    (hφ : φ.QuasiIso) (h q : ℤ) :
    A.Hdeg h q = ⊥ ↔ B.Hdeg h q = ⊥ := by
  constructor
  · intro hA
    rw [Submodule.eq_bot_iff]
    intro η hη
    obtain ⟨ξ, rfl⟩ := hφ.2 η
    have hξ : φ.mapH (A.HProj (h, q) ξ) = φ.mapH ξ := by
      rw [GComplex.Hom.mapH_HProj, HProj_of_mem hη]
    have hproj : A.HProj (h, q) ξ ∈ A.Hdeg h q := A.HProj_mem (h, q) ξ
    rw [hA, Submodule.mem_bot] at hproj
    rw [← hξ, hproj, map_zero]
  · intro hB
    rw [Submodule.eq_bot_iff]
    intro ξ hξ
    have hmem : φ.mapH ξ ∈ B.Hdeg h q := φ.mapH_mem_Hdeg hξ
    rw [hB, Submodule.mem_bot] at hmem
    exact hφ.1 (hmem.trans (map_zero φ.mapH).symm)

/-- Any quasi-isomorphism transfers `CohHLE n` in both directions. -/
theorem cohHLE_iff_of_quasiIso {A B : GComplex k} (φ : GComplex.Hom A B)
    (hφ : φ.QuasiIso) (n : ℤ) :
    A.CohHLE n ↔ B.CohHLE n :=
  ⟨fun hA h q hh => (Hdeg_eq_bot_iff_of_quasiIso φ hφ h q).1 (hA h q hh),
   fun hB h q hh => (Hdeg_eq_bot_iff_of_quasiIso φ hφ h q).2 (hB h q hh)⟩

/-- Any quasi-isomorphism transfers `CohGE n` in both directions. -/
theorem cohGE_iff_of_quasiIso {A B : GComplex k} (φ : GComplex.Hom A B)
    (hφ : φ.QuasiIso) (n : ℤ) :
    A.CohGE n ↔ B.CohGE n :=
  ⟨fun hA => GComplex.CohGE.of_surjective φ hφ.2 hA,
   fun hB => GComplex.CohGE.of_injective φ hφ.1 hB⟩

/-- If `A.deg h q = ⊥`, then `A.Hdeg h q = ⊥`. -/
theorem Hdeg_eq_bot_of_deg_eq_bot {A : GComplex k} {h q : ℤ} (h0 : A.deg h q = ⊥) :
    A.Hdeg h q = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro ξ hξ
  obtain ⟨x, hx_d, hx_deg, rfl⟩ := A.exists_cls_of_mem_Hdeg hξ
  rw [h0, Submodule.mem_bot] at hx_deg
  subst hx_deg
  rfl

/-- If `A.deg h q = ⊥` whenever `h + q < n`, then `A.CohGE n`. -/
theorem cohGE_of_deg_delta_eq_bot {A : GComplex k} {n : ℤ}
    (h0 : ∀ h q : ℤ, h + q < n → A.deg h q = ⊥) : A.CohGE n := by
  intro m hm
  unfold GComplex.Hδ
  rw [iSup_eq_bot]
  intro h
  exact Hdeg_eq_bot_of_deg_eq_bot (h0 h (m - h) (by omega))

/-- Chain-map composition identity `normalizedInsert ∘ normalizedProject = id`. -/
theorem normalizedInsert_comp_project {m : ℕ} (r : Matching m) :
    (normalizedInsert hT r).comp (normalizedProject hT r) =
      GComplex.Hom.id (normalizedComplex hT r) := by
  cases h : normalizedInsert hT r
  cases h' : normalizedProject hT r
  have hf : ((normalizedInsert hT r).comp (normalizedProject hT r)).f =
      (GComplex.Hom.id (normalizedComplex hT r)).f :=
    relativeInsert_project (matchingDisk hT r)
  simp only [h, h', GComplex.Hom.comp, GComplex.Hom.id] at hf ⊢
  congr 1

/-- Chain-map composition identity `normalizedProject ∘ normalizedInsert = id`. -/
theorem normalizedProject_comp_insert {m : ℕ} (r : Matching m) :
    (normalizedProject hT r).comp (normalizedInsert hT r) =
      GComplex.Hom.id (complex hT r) := by
  cases h : normalizedProject hT r
  cases h' : normalizedInsert hT r
  have hf : ((normalizedProject hT r).comp (normalizedInsert hT r)).f =
      (GComplex.Hom.id (complex hT r)).f :=
    relativeProject_insert (matchingDisk hT r)
  simp only [h, h', GComplex.Hom.comp, GComplex.Hom.id] at hf ⊢
  congr 1

/-- `normalizedInsert hT r` is a quasi-isomorphism on cohomology. -/
theorem normalizedInsert_quasiIso {m : ℕ} (r : Matching m) :
    (normalizedInsert hT r).QuasiIso := by
  refine ⟨Function.LeftInverse.injective (g := (normalizedProject hT r).mapH) fun ξ => ?_,
    Function.RightInverse.surjective (g := (normalizedProject hT r).mapH) fun ξ => ?_⟩
  · rw [← GComplex.Hom.mapH_comp, normalizedProject_comp_insert, GComplex.Hom.mapH_id]
  · rw [← GComplex.Hom.mapH_comp, normalizedInsert_comp_project, GComplex.Hom.mapH_id]

/-- `normalizedProject hT r` is a quasi-isomorphism on cohomology. -/
theorem normalizedProject_quasiIso {m : ℕ} (r : Matching m) :
    (normalizedProject hT r).QuasiIso := by
  refine ⟨Function.LeftInverse.injective (g := (normalizedInsert hT r).mapH) fun ξ => ?_,
    Function.RightInverse.surjective (g := (normalizedInsert hT r).mapH) fun ξ => ?_⟩
  · rw [← GComplex.Hom.mapH_comp, normalizedInsert_comp_project, GComplex.Hom.mapH_id]
  · rw [← GComplex.Hom.mapH_comp, normalizedProject_comp_insert, GComplex.Hom.mapH_id]

/-- Explicit cohomology linear equivalence between positive and normalized matching chains. -/
def positiveToNormalizedHEquiv {m : ℕ} (r : Matching m) :
    (complex hT r).H ≃ₗ[k] (normalizedComplex hT r).H :=
  quasiIsoEquivH (normalizedInsert hT r) (normalizedInsert_quasiIso hT r)

/-- Explicit cohomology linear equivalence between unreduced and positive matching chains. -/
def unreducedToPositiveHEquiv {m : ℕ} (r : Matching m) :
    (unreducedComplex hT r).H ≃ₗ[k] (complex hT r).H :=
  quasiIsoEquivH (unreducedProject hT r) (unreducedProject_quasiIso hT r)

/-- Explicit cohomology linear equivalence between unreduced and normalized matching chains. -/
def unreducedToNormalizedHEquiv {m : ℕ} (r : Matching m) :
    (unreducedComplex hT r).H ≃ₗ[k] (normalizedComplex hT r).H :=
  quasiIsoEquivH (unreducedMkQ hT r) (unreducedMkQ_quasiIso hT r)

/-- Pointwise strong deformation retraction on unreduced matching chains. -/
theorem unreduced_contraction_apply {m : ℕ} (r : Matching m) (x : (unreducedComplex hT r).V) :
    (unreducedComplex hT r).d (unreducedHomotopy hT r x) +
      unreducedHomotopy hT r ((unreducedComplex hT r).d x) =
      x - (unreducedInsert hT r).f ((unreducedProject hT r).f x) :=
  LinearMap.congr_fun (unreduced_contraction hT r) x

/-- The cyclic contracting homotopy lands inside the degenerate submodule. -/
theorem unreducedHomotopy_mem_degenerates {m : ℕ} (r : Matching m)
    (x : (unreducedComplex hT r).V) :
    unreducedHomotopy hT r x ∈ degenerates (matchingDisk hT r) :=
  homotopy_mem_degenerates (C := matchingDisk hT r) x

/-- The unreduced differential preserves the degenerate submodule. -/
theorem unreduced_d_mem_degenerates {m : ℕ} (r : Matching m)
    {x : (unreducedComplex hT r).V} (hx : x ∈ degenerates (matchingDisk hT r)) :
    (unreducedComplex hT r).d x ∈ degenerates (matchingDisk hT r) :=
  boundary_mem_degenerates (C := matchingDisk hT r) hx

/-- Every degenerate cycle in `unreducedComplex hT r` is a degenerate boundary. -/
theorem unreduced_degenerates_acyclic {m : ℕ} (r : Matching m)
    {x : (unreducedComplex hT r).V} (hx : x ∈ degenerates (matchingDisk hT r))
    (hd : (unreducedComplex hT r).d x = 0) :
    (unreducedComplex hT r).d (unreducedHomotopy hT r x) = x :=
  (degenerates_acyclic (C := matchingDisk hT r) hx hd).2

/-- `unreducedProject ∘ unreducedInsert = id` on positive matching chains. -/
theorem unreducedProject_comp_insert {m : ℕ} (r : Matching m) :
    (unreducedProject hT r).comp (unreducedInsert hT r) = GComplex.Hom.id (complex hT r) := by
  cases h : unreducedProject hT r
  cases h' : unreducedInsert hT r
  have hf : ((unreducedProject hT r).comp (unreducedInsert hT r)).f =
      (GComplex.Hom.id (complex hT r)).f := by
    exact project_insert (matchingDisk hT r)
  simp only [h, h', GComplex.Hom.comp, GComplex.Hom.id] at hf ⊢
  congr 1

/-- The quotient map `unreducedMkQ` factors as `normalizedInsert ∘ unreducedProject`. -/
theorem unreducedMkQ_eq_comp {m : ℕ} (r : Matching m) :
    unreducedMkQ hT r = (normalizedInsert hT r).comp (unreducedProject hT r) := rfl

/-- Triangle coherence on cohomology:
`unreducedToNormalized = positiveToNormalized ∘ unreducedToPositive`. -/
theorem unreducedToNormalizedHEquiv_eq_trans {m : ℕ} (r : Matching m) :
    unreducedToNormalizedHEquiv hT r =
      (unreducedToPositiveHEquiv hT r).trans (positiveToNormalizedHEquiv hT r) := by
  ext ξ
  change (unreducedMkQ hT r).mapH ξ =
    (normalizedInsert hT r).mapH ((unreducedProject hT r).mapH ξ)
  rw [unreducedMkQ_eq_comp, GComplex.Hom.mapH_comp]

/-- The positive matching cyclic complex has cohomology supported in `h ≤ 0`. -/
theorem complex_cohHLE_zero {m : ℕ} (r : Matching m) : (complex hT r).CohHLE 0 :=
  fun _ _ hh => Hdeg_eq_bot_of_deg_eq_bot (complex_degree_h hT r hh)

/-- The positive matching cyclic complex has cohomology supported in `δ = h + q ≥ 0`. -/
theorem complex_cohGE_zero {m : ℕ} (r : Matching m) : (complex hT r).CohGE 0 :=
  cohGE_of_deg_delta_eq_bot fun _ _ hq => complex_degree_delta hT r hq

/-- The relative normalized matching complex has cohomology supported in `h ≤ 0`. -/
theorem normalizedComplex_cohHLE_zero {m : ℕ} (r : Matching m) :
    (normalizedComplex hT r).CohHLE 0 :=
  fun _ _ hh => Hdeg_eq_bot_of_deg_eq_bot (normalizedComplex_degree_h hT r hh)

/-- The relative normalized matching complex has cohomology supported in `δ = h + q ≥ 0`. -/
theorem normalizedComplex_cohGE_zero {m : ℕ} (r : Matching m) :
    (normalizedComplex hT r).CohGE 0 :=
  cohGE_of_deg_delta_eq_bot fun _ _ hq => normalizedComplex_degree_delta hT r hq

/-- The full unreduced matching cyclic complex has cohomology supported in `h ≤ 0`. -/
theorem unreducedComplex_cohHLE_zero {m : ℕ} (r : Matching m) :
    (unreducedComplex hT r).CohHLE 0 :=
  (cohHLE_iff_of_quasiIso (unreducedProject hT r) (unreducedProject_quasiIso hT r) 0).2
    (complex_cohHLE_zero hT r)

/-- The full unreduced matching cyclic complex has cohomology supported in `δ = h + q ≥ 0`. -/
theorem unreducedComplex_cohGE_zero {m : ℕ} (r : Matching m) :
    (unreducedComplex hT r).CohGE 0 :=
  (cohGE_iff_of_quasiIso (unreducedProject hT r) (unreducedProject_quasiIso hT r) 0).2
    (complex_cohGE_zero hT r)

/-- The identity chain map on any `GComplex` is a quasi-isomorphism. -/
theorem id_quasiIso (A : GComplex k) : (GComplex.Hom.id A).QuasiIso := by
  have heq : ⇑(GComplex.Hom.id A).mapH = id := funext (GComplex.Hom.mapH_id A)
  rw [GComplex.Hom.QuasiIso, heq]
  exact Function.bijective_id

/-- All three matching cyclic complexes are pairwise `GComplex.QuasiIsomorphic`. -/
theorem cyclic_three_way_quasiIsomorphic {m : ℕ} (r : Matching m) :
    GComplex.QuasiIsomorphic (unreducedComplex hT r) (complex hT r) ∧
      GComplex.QuasiIsomorphic (complex hT r) (normalizedComplex hT r) ∧
      GComplex.QuasiIsomorphic (unreducedComplex hT r) (normalizedComplex hT r) :=
  ⟨⟨unreducedComplex hT r, GComplex.Hom.id _, unreducedProject hT r,
      id_quasiIso _, unreducedProject_quasiIso hT r⟩,
   ⟨complex hT r, GComplex.Hom.id _, normalizedInsert hT r,
      id_quasiIso _, normalizedInsert_quasiIso hT r⟩,
   ⟨unreducedComplex hT r, GComplex.Hom.id _, unreducedMkQ hT r,
      id_quasiIso _, unreducedMkQ_quasiIso hT r⟩⟩

end ThreeWayCyclicComparison

section IdentitySectorAndFoamCutBridge

variable {R k : Type} [CommRing R] [Invertible (2 : R)] [CommRing k] [Algebra k R]
  {P : Pigments R} (hT : Transcendental k P.teeVal)

/-- The undotted diagonal coordinate extracts the scalar on any scalar multiple of the identity. -/
theorem undottedCoordinate_smul_identity {m : ℕ} (r a : Matching m) (t : k) :
    undottedCoordinate hT r a (t • (matchingDisk hT r).id a) = t := by
  rw [map_smul, undottedCoordinate_identity, smul_eq_mul, mul_one]

/-- Length-zero coordinate extraction is a left inverse to `identityInsert` on `matchingDisk`. -/
theorem lengthZero_comp_matching_identityInsert {m : ℕ} (r : Matching m) :
    Hochschild.lengthZero (C := matchingDisk hT r) (undottedCoordinate hT r) ∘ₗ
      Hochschild.identityInsert (matchingDisk hT r) = LinearMap.id :=
  Hochschild.lengthZero_identityInsert (C := matchingDisk hT r) (undottedCoordinate hT r)
    (undottedCoordinate_identity hT r)

/-- Applying `lengthZero` recovers the `Finsupp` coordinate from `identitySectorEquiv`. -/
theorem lengthZero_identitySectorEquiv {m : ℕ} (r : Matching m) (v : Matching m →₀ k) :
    Hochschild.lengthZero (C := matchingDisk hT r) (undottedCoordinate hT r)
      (identitySectorEquiv hT r v).val = v :=
  LinearMap.congr_fun (lengthZero_comp_matching_identityInsert hT r) v

/-- Every bidegree-`(0, 0)` positive matching chain is a cocycle for the cyclic differential. -/
theorem complex_d_eq_zero_of_mem_deg_zero {m : ℕ} (r : Matching m)
    {x : (complex hT r).V} (hx : x ∈ (complex hT r).deg 0 0) :
    (complex hT r).d x = 0 := by
  have hd : (complex hT r).d x ∈ (complex hT r).deg 1 0 := (complex hT r).d_deg 0 0 x hx
  rw [complex_degree_h hT r (by norm_num : (0 : ℤ) < 1), Submodule.mem_bot] at hd
  exact hd

/-- Every bidegree-`(0, 0)` normalized matching chain is a cocycle for the cyclic differential. -/
theorem normalizedComplex_d_eq_zero_of_mem_deg_zero {m : ℕ} (r : Matching m)
    {x : (normalizedComplex hT r).V} (hx : x ∈ (normalizedComplex hT r).deg 0 0) :
    (normalizedComplex hT r).d x = 0 := by
  have hd : (normalizedComplex hT r).d x ∈ (normalizedComplex hT r).deg 1 0 :=
    (normalizedComplex hT r).d_deg 0 0 x hx
  rw [normalizedComplex_degree_h hT r (by norm_num : (0 : ℤ) < 1), Submodule.mem_bot] at hd
  exact hd

/-- `normalizedIdentitySectorEquiv` agrees with `normalizedInsert ∘ identitySectorEquiv`. -/
theorem normalizedIdentitySectorEquiv_val {m : ℕ} (r : Matching m) (v : Matching m →₀ k) :
    (normalizedIdentitySectorEquiv hT r v).val =
      (normalizedInsert hT r).f (identitySectorEquiv hT r v).val := rfl

/-- Evaluating `normalizedIdentitySectorEquiv` on a single generator gives the normalized
identity. -/
theorem normalizedIdentitySectorEquiv_single {m : ℕ} (r a : Matching m) (t : k) :
    (normalizedIdentitySectorEquiv hT r (Finsupp.single a t)).val =
      t • (normalizedInsert hT r).f
        (Hochschild.tensor (matchingDisk hT r) (identityWord (matchingDisk hT r) a)) := by
  rw [normalizedIdentitySectorEquiv_val, identitySectorEquiv_single, map_smul]

/-- Projecting `normalizedIdentitySectorEquiv` recovers `identitySectorEquiv`. -/
theorem normalizedProject_normalizedIdentitySectorEquiv {m : ℕ} (r : Matching m)
    (v : Matching m →₀ k) :
    (normalizedProject hT r).f (normalizedIdentitySectorEquiv hT r v).val =
      (identitySectorEquiv hT r v).val := by
  rw [normalizedIdentitySectorEquiv_val]
  exact LinearMap.congr_fun (relativeProject_insert (matchingDisk hT r)) _

/-- Every matching type `Matching m` is finite (since `Matching.σ` injects into permutations). -/
theorem finite_matching (m : ℕ) : Finite (Matching m) :=
  Finite.of_injective (fun a : Matching m => a.σ) fun a b h => by
    cases a; cases b; cases h; rfl

/-- Over a field, the bidegree-`(0, 0)` matching chain space has dimension
`Nat.card (Matching m)`. -/
theorem finrank_complex_deg_zero {K : Type} [Field K] [Algebra K R]
    (hTK : Transcendental K P.teeVal) {m : ℕ} (r : Matching m) :
    Module.finrank K ((complex hTK r).deg 0 0) = Nat.card (Matching m) := by
  have : Finite (Matching m) := finite_matching m
  let : Fintype (Matching m) := Fintype.ofFinite (Matching m)
  rw [← (identitySectorEquiv hTK r).finrank_eq, Module.finrank_finsupp_self,
    Nat.card_eq_fintype_card]

/-- Over a field, the normalized bidegree-`(0, 0)` matching chain space has dimension
`Nat.card (Matching m)`. -/
theorem finrank_normalizedComplex_deg_zero {K : Type} [Field K] [Algebra K R]
    (hTK : Transcendental K P.teeVal) {m : ℕ} (r : Matching m) :
    Module.finrank K ((normalizedComplex hTK r).deg 0 0) = Nat.card (Matching m) := by
  have : Finite (Matching m) := finite_matching m
  let : Fintype (Matching m) := Fintype.ofFinite (Matching m)
  rw [← (normalizedIdentitySectorEquiv hTK r).finrank_eq, Module.finrank_finsupp_self,
    Nat.card_eq_fintype_card]

/-- The unreduced-to-normalized foam cut map sends a named foam identity to the normalized
matching identity class in `(normalizedComplex hT r).deg 0 0`. -/
theorem foamCutMap_identity {m : ℕ} (r a : Matching m) :
    (foamCutMap hT r).f
      (Unreduced.tensor (foamMatchingDisk (k := k) P r)
        (Unreduced.forget (identityWord (foamMatchingDisk (k := k) P r) a))) =
      (normalizedIdentitySectorEquiv hT r (Finsupp.single a 1)).val := by
  let : ScalarWeightZero (foamMatchingDisk (k := k) P r) := foamScalarWeightZero hT r
  have hmk : (mkQHom (foamMatchingDisk (k := k) P r)).f
      (Unreduced.tensor (foamMatchingDisk (k := k) P r)
        (Unreduced.forget (identityWord (foamMatchingDisk (k := k) P r) a))) =
      (relativeInsert (foamMatchingDisk (k := k) P r)).f
        (Hochschild.tensor (foamMatchingDisk (k := k) P r)
          (identityWord (foamMatchingDisk (k := k) P r) a)) := by
    change (relativeInsert (foamMatchingDisk (k := k) P r)).f
      (Unreduced.project (foamMatchingDisk (k := k) P r)
        (Unreduced.tensor (foamMatchingDisk (k := k) P r)
          (Unreduced.forget (identityWord (foamMatchingDisk (k := k) P r) a)))) = _
    simp only [Unreduced.project_tensor, Unreduced.forget, Unreduced.evaluate_forget,
      identityWord, Hochschild.cyclic]
  change (normalizedFoamCutMap hT r).f ((mkQHom (foamMatchingDisk (k := k) P r)).f _) = _
  rw [hmk, normalizedFoamCutMap_identity hT r a, normalizedIdentitySectorEquiv_single, one_smul]

/-- Explicit cohomology linear equivalence from the normalized foam cut to normalized arc chains. -/
def normalizedFoamCutHEquiv {m : ℕ} (r : Matching m) :
    (relativeComplex (foamMatchingDisk (k := k) P r)).H ≃ₗ[k] (normalizedComplex hT r).H :=
  quasiIsoEquivH (normalizedFoamCutMap hT r) (normalizedFoamCutMap_quasiIso hT r)

/-- Explicit cohomology linear equivalence from the unreduced foam cut to normalized arc chains. -/
def foamCutHEquiv {m : ℕ} (r : Matching m) :
    (Unreduced.complex (foamMatchingDisk (k := k) P r)).H ≃ₗ[k] (normalizedComplex hT r).H :=
  quasiIsoEquivH (foamCutMap hT r) (foamCutMap_quasiIso hT r)

/-- Explicit cohomology linear equivalence from the unreduced foam cut to positive arc chains. -/
def foamCutToPositiveHEquiv {m : ℕ} (r : Matching m) :
    (Unreduced.complex (foamMatchingDisk (k := k) P r)).H ≃ₗ[k] (complex hT r).H :=
  (foamCutHEquiv hT r).trans (positiveToNormalizedHEquiv hT r).symm

/-- Explicit cohomology linear equivalence from the unreduced foam cut to unreduced arc chains. -/
def foamCutToUnreducedArcHEquiv {m : ℕ} (r : Matching m) :
    (Unreduced.complex (foamMatchingDisk (k := k) P r)).H ≃ₗ[k] (unreducedComplex hT r).H :=
  (foamCutHEquiv hT r).trans (unreducedToNormalizedHEquiv hT r).symm

include hT in
/-- The normalized foam cut complex has cohomology supported in `h ≤ 0`. -/
theorem normalizedFoamCut_cohHLE_zero {m : ℕ} (r : Matching m) :
    (relativeComplex (foamMatchingDisk (k := k) P r)).CohHLE 0 :=
  (cohHLE_iff_of_quasiIso (normalizedFoamCutMap hT r) (normalizedFoamCutMap_quasiIso hT r) 0).2
    (normalizedComplex_cohHLE_zero hT r)

include hT in
/-- The normalized foam cut complex has cohomology supported in `δ = h + q ≥ 0`. -/
theorem normalizedFoamCut_cohGE_zero {m : ℕ} (r : Matching m) :
    (relativeComplex (foamMatchingDisk (k := k) P r)).CohGE 0 :=
  (cohGE_iff_of_quasiIso (normalizedFoamCutMap hT r) (normalizedFoamCutMap_quasiIso hT r) 0).2
    (normalizedComplex_cohGE_zero hT r)

include hT in
/-- The unreduced foam cut complex has cohomology supported in `h ≤ 0`. -/
theorem unreducedFoamCut_cohHLE_zero {m : ℕ} (r : Matching m) :
    (Unreduced.complex (foamMatchingDisk (k := k) P r)).CohHLE 0 :=
  (cohHLE_iff_of_quasiIso (foamCutMap hT r) (foamCutMap_quasiIso hT r) 0).2
    (normalizedComplex_cohHLE_zero hT r)

include hT in
/-- The unreduced foam cut complex has cohomology supported in `δ = h + q ≥ 0`. -/
theorem unreducedFoamCut_cohGE_zero {m : ℕ} (r : Matching m) :
    (Unreduced.complex (foamMatchingDisk (k := k) P r)).CohGE 0 :=
  (cohGE_iff_of_quasiIso (foamCutMap hT r) (foamCutMap_quasiIso hT r) 0).2
    (normalizedComplex_cohGE_zero hT r)

/-- Five-way cohomology comparison package for a fixed matching reference `r : Matching m`. -/
structure MatchingCyclicChainsPackage {m : ℕ} (r : Matching m) where
  /-- Cohomology equivalence from positive to normalized matching cyclic chains. -/
  posToNormH : (complex hT r).H ≃ₗ[k] (normalizedComplex hT r).H
  /-- Cohomology equivalence from unreduced to positive matching cyclic chains. -/
  unredToPosH : (unreducedComplex hT r).H ≃ₗ[k] (complex hT r).H
  /-- Cohomology equivalence from unreduced to normalized matching cyclic chains. -/
  unredToNormH : (unreducedComplex hT r).H ≃ₗ[k] (normalizedComplex hT r).H
  /-- Cohomology equivalence from normalized foam cut to normalized arc cyclic chains. -/
  normFoamToNormH :
    (relativeComplex (foamMatchingDisk (k := k) P r)).H ≃ₗ[k] (normalizedComplex hT r).H
  /-- Cohomology equivalence from unreduced foam cut to normalized arc cyclic chains. -/
  foamToNormH :
    (Unreduced.complex (foamMatchingDisk (k := k) P r)).H ≃ₗ[k] (normalizedComplex hT r).H
  /-- Free-module identification of the bidegree-`(0, 0)` positive identity sector. -/
  idSectorPos : (Matching m →₀ k) ≃ₗ[k] (complex hT r).deg 0 0
  /-- Free-module identification of the bidegree-`(0, 0)` normalized identity sector. -/
  idSectorNorm : (Matching m →₀ k) ≃ₗ[k] (normalizedComplex hT r).deg 0 0
  cohHLE_pos : (complex hT r).CohHLE 0
  cohGE_pos : (complex hT r).CohGE 0
  cohHLE_unred : (unreducedComplex hT r).CohHLE 0
  cohGE_unred : (unreducedComplex hT r).CohGE 0
  cohHLE_foam : (Unreduced.complex (foamMatchingDisk (k := k) P r)).CohHLE 0
  cohGE_foam : (Unreduced.complex (foamMatchingDisk (k := k) P r)).CohGE 0
  foam_id_compat : ∀ a : Matching m,
    (foamCutMap hT r).f
      (Unreduced.tensor (foamMatchingDisk (k := k) P r)
        (Unreduced.forget (identityWord (foamMatchingDisk (k := k) P r) a))) =
      (idSectorNorm (Finsupp.single a 1)).val

/-- Canonical instance of `MatchingCyclicChainsPackage` unifying all 6 cyclic-chain leaves. -/
def matchingCyclicChainsPackage {m : ℕ} (r : Matching m) :
    MatchingCyclicChainsPackage hT r where
  posToNormH := positiveToNormalizedHEquiv hT r
  unredToPosH := unreducedToPositiveHEquiv hT r
  unredToNormH := unreducedToNormalizedHEquiv hT r
  normFoamToNormH := normalizedFoamCutHEquiv hT r
  foamToNormH := foamCutHEquiv hT r
  idSectorPos := identitySectorEquiv hT r
  idSectorNorm := normalizedIdentitySectorEquiv hT r
  cohHLE_pos := complex_cohHLE_zero hT r
  cohGE_pos := complex_cohGE_zero hT r
  cohHLE_unred := unreducedComplex_cohHLE_zero hT r
  cohGE_unred := unreducedComplex_cohGE_zero hT r
  cohHLE_foam := unreducedFoamCut_cohHLE_zero hT r
  cohGE_foam := unreducedFoamCut_cohGE_zero hT r
  foam_id_compat := foamCutMap_identity hT r

end IdentitySectorAndFoamCutBridge

end MatchingCyclicChainsAndFoamCut

/-! ## Section 2: Matching Cup Adjoints, Graded Hom Ranks & Non-Representability -/

section MatchingCupAdjointsAndRanks

variable {R k : Type} [CommRing R] [Invertible (2 : R)] [Field k] [Algebra k R]
  {P : Pigments R} (hT : Transcendental k P.teeVal)

/-- Diagonal Hom finrank in `matchingDisk hT r` is `2 ^ m`. -/
theorem matchingDisk_self_hom_finrank {m : ℕ} (r a : Matching m) :
    Module.finrank k ((matchingDisk hT r).Hom a a).V = 2 ^ m := by
  rw [matchingDisk_hom_finrank, a.circleCount_self]

/-- Diagonal cohomology finrank in `matchingDisk hT r` is `2 ^ m`. -/
theorem matchingDisk_self_homology_finrank {m : ℕ} (r a : Matching m) :
    Module.finrank k ((matchingDisk hT r).Hom a a).H = 2 ^ m := by
  rw [matchingDisk_homology_finrank, a.circleCount_self]

/-- Off-diagonal Hom finrank in `matchingDisk hT r` is strictly smaller than `2 ^ m`. -/
theorem matchingDisk_ne_hom_finrank_lt {m : ℕ} (r : Matching m) {a b : Matching m}
    (hab : a ≠ b) :
    Module.finrank k ((matchingDisk hT r).Hom a b).V < 2 ^ m := by
  rw [matchingDisk_hom_finrank]
  exact Nat.pow_lt_pow_right (by norm_num) (matching_circleCount_lt_of_ne hab)

/-- Off-diagonal cohomology finrank in `matchingDisk hT r` is strictly smaller than `2 ^ m`. -/
theorem matchingDisk_ne_homology_finrank_lt {m : ℕ} (r : Matching m) {a b : Matching m}
    (hab : a ≠ b) :
    Module.finrank k ((matchingDisk hT r).Hom a b).H < 2 ^ m := by
  rw [matchingDisk_homology_finrank]
  exact Nat.pow_lt_pow_right (by norm_num) (matching_circleCount_lt_of_ne hab)

/-- Total Hom finrank in `matchingDisk hT r` is always bounded above by `2 ^ m`. -/
theorem matchingDisk_hom_finrank_le {m : ℕ} (r a b : Matching m) :
    Module.finrank k ((matchingDisk hT r).Hom a b).V ≤ 2 ^ m := by
  rw [matchingDisk_hom_finrank]
  exact Nat.pow_le_pow_right (by norm_num) (matching_circleCount_le a b)

/-- Total Hom finrank reaches `2 ^ m` iff the two matching objects coincide. -/
theorem matchingDisk_hom_finrank_eq_max_iff {m : ℕ} (r a b : Matching m) :
    Module.finrank k ((matchingDisk hT r).Hom a b).V = 2 ^ m ↔ a = b := by
  rw [matchingDisk_hom_finrank]
  constructor
  · intro h
    have hc : a.circleCount b = m := Nat.pow_right_injective (by norm_num) h
    exact (matching_circleCount_eq_iff a b).1 hc
  · rintro rfl
    rw [a.circleCount_self]

/-- Zero-foot matching Hom spaces are one-dimensional. -/
theorem matchingZero_hom_finrank (r x y : Matching 0) :
    Module.finrank k ((matchingDisk hT r).Hom x y).V = 1 := by
  rw [matchingDisk_hom_finrank]
  simp [Matching.circleCount]

/-- Zero-foot matching cohomology Hom spaces are one-dimensional. -/
theorem matchingZero_homology_finrank (r x y : Matching 0) :
    Module.finrank k ((matchingDisk hT r).Hom x y).H = 1 := by
  rw [matchingDisk_homology_finrank]
  simp [Matching.circleCount]

/-- One-cup (two-foot) diagonal matching Hom spaces are two-dimensional. -/
theorem matchingOne_self_hom_finrank (s a : Matching 1) :
    Module.finrank k ((matchingDisk hT s).Hom a a).V = 2 := by
  simpa using matchingDisk_self_hom_finrank hT s a

/-- One-cup (two-foot) diagonal matching cohomology Hom spaces are two-dimensional. -/
theorem matchingOne_self_homology_finrank (s a : Matching 1) :
    Module.finrank k ((matchingDisk hT s).Hom a a).H = 2 := by
  simpa using matchingDisk_self_homology_finrank hT s a

/-- Degree-zero diagonal Hom space in `matchingDisk hT r` has finrank `1`. -/
theorem matchingDisk_homDeg_zero_finrank_self {m : ℕ} (r a : Matching m) :
    Module.finrank k (((matchingDisk hT r).Hom a a).deg 0 0) = 1 := by
  have hne : (matchingDisk hT r).id a ≠ 0 := by
    intro h0
    have h1 := undottedCoordinate_identity hT r a
    rw [h0, map_zero] at h1
    exact zero_ne_one h1
  rw [matching_hom_self_zero hT r a, finrank_span_singleton hne]

/-- Degree-zero off-diagonal Hom space in `matchingDisk hT r` has finrank `0`. -/
theorem matchingDisk_homDeg_zero_finrank_ne {m : ℕ} (r : Matching m) {a b : Matching m}
    (hab : a ≠ b) :
    Module.finrank k (((matchingDisk hT r).Hom a b).deg 0 0) = 0 := by
  rw [matching_hom_zero_of_ne hT r a b hab, finrank_bot]

/-- The actual linear equivalence between foam and arc Hom complexes on matchings. -/
def foamToArcHomEquiv {m : ℕ} (r a b : Matching m) :
    ((foamMatchingDisk (k := k) P r).Hom a b).V ≃ₗ[k] ((matchingDisk hT r).Hom a b).V :=
  LinearEquiv.ofLinearMap
    ((Tangle.MatchingModel.noncrossingDGComparison P hT r).map a b).f
    ((Tangle.MatchingModel.fromArcDGOn P hT (Matching.toArc P k r)).map a b).f
    (LinearMap.ext (Tangle.MatchingModel.toArcDGOn_fromArcDGOn P hT (Matching.toArc P k r) a b))
    (LinearMap.ext (Tangle.MatchingModel.fromArcDGOn_toArcDGOn P hT (Matching.toArc P k r) a b))

/-- The actual cohomology linear equivalence between foam and arc Hom complexes on matchings. -/
def foamToArcHomHEquiv {m : ℕ} (r a b : Matching m) :
    ((foamMatchingDisk (k := k) P r).Hom a b).H ≃ₗ[k] ((matchingDisk hT r).Hom a b).H :=
  quasiIsoEquivH ((Tangle.MatchingModel.noncrossingDGComparison P hT r).map a b)
    (Tangle.MatchingModel.noncrossingDGComparison_quasiFullyFaithful P hT r a b)

include hT in
/-- Total Hom finrank in `foamMatchingDisk P r` equals `2 ^ a.circleCount b`. -/
theorem foamMatchingDisk_hom_finrank {m : ℕ} (r a b : Matching m) :
    Module.finrank k ((foamMatchingDisk (k := k) P r).Hom a b).V = 2 ^ a.circleCount b :=
  (foamToArcHomEquiv hT r a b).finrank_eq.trans (matchingDisk_hom_finrank hT r a b)

include hT in
/-- Total cohomology finrank in `foamMatchingDisk P r` equals `2 ^ a.circleCount b`. -/
theorem foamMatchingDisk_homology_finrank {m : ℕ} (r a b : Matching m) :
    Module.finrank k ((foamMatchingDisk (k := k) P r).Hom a b).H = 2 ^ a.circleCount b :=
  (foamToArcHomHEquiv hT r a b).finrank_eq.trans (matchingDisk_homology_finrank hT r a b)

include hT in
/-- The cup identity and dot ranks `(1, 1)` in `H^{0,0}` and `H^{0,2}` transport to
`foamMatchingDisk`. -/
theorem foamMatchingCup_graded_ranks (s a : Matching 1) :
    let E := (foamMatchingDisk (k := k) P s).Hom a a
    Module.finrank k (E.Hdeg 0 0) = 1 ∧ Module.finrank k (E.Hdeg 0 2) = 1 := by
  have harc := matchingCup_graded_ranks hT s a
  let φ := (Tangle.MatchingModel.noncrossingDGComparison P hT s).map a a
  have hq : φ.QuasiIso :=
    Tangle.MatchingModel.noncrossingDGComparison_quasiFullyFaithful P hT s a a
  have hdeg_eq : ∀ q : ℤ,
      Module.finrank k (((foamMatchingDisk (k := k) P s).Hom a a).Hdeg 0 q) =
        Module.finrank k (((matchingDisk hT s).Hom a a).Hdeg 0 q) := by
    intro q
    let e : (((foamMatchingDisk (k := k) P s).Hom a a).Hdeg 0 q) ≃ₗ[k]
        (((matchingDisk hT s).Hom a a).Hdeg 0 q) :=
      { toFun := fun ξ => ⟨φ.mapH ξ.val, φ.mapH_mem_Hdeg ξ.property⟩
        invFun := fun η =>
          ⟨((quasiIsoEquivH φ hq).symm η.val), by
            have hinv := (quasiIsoEquivH φ hq).apply_symm_apply η.val
            have hproj : φ.mapH
                (((foamMatchingDisk (k := k) P s).Hom a a).HProj (0, q)
                  ((quasiIsoEquivH φ hq).symm η.val)) =
                φ.mapH ((quasiIsoEquivH φ hq).symm η.val) := by
              rw [GComplex.Hom.mapH_HProj, ← quasiIsoEquivH_apply φ hq, hinv]
              exact HProj_of_mem (A := (matchingDisk hT s).Hom a a) η.property
            have heq := hq.1 hproj
            rw [← heq]
            exact GComplex.HProj_mem _ (0, q) _⟩
        map_add' := fun x y => Subtype.ext (map_add φ.mapH x.val y.val)
        map_smul' := fun c x => Subtype.ext (map_smul φ.mapH c x.val)
        left_inv := fun x => Subtype.ext ((quasiIsoEquivH φ hq).symm_apply_apply x.val)
        right_inv := fun y => Subtype.ext ((quasiIsoEquivH φ hq).apply_symm_apply y.val) }
    exact e.finrank_eq
  exact ⟨(hdeg_eq 0).trans harc.1, (hdeg_eq 2).trans harc.2⟩

/-- Helper: `GComplex.shift` preserves total cohomology finrank. -/
theorem shift_homology_finrank (A : GComplex k) :
    Module.finrank k A.shift.H = Module.finrank k A.H := by
  have hc : A.shift.cocycles = A.cocycles := by
    ext x
    change (-A.d) x = 0 ↔ A.d x = 0
    simp
  have hb : A.shift.coboundaries = A.coboundaries := by
    ext x
    change (∃ y, (-A.d) y = x) ↔ (∃ y, A.d y = x)
    constructor
    · rintro ⟨y, rfl⟩; exact ⟨-y, by simp⟩
    · rintro ⟨y, rfl⟩; exact ⟨-y, by simp⟩
  let f : A.shift.cocycles →ₗ[k] A.cocycles := (LinearEquiv.ofEq _ _ hc).toLinearMap
  let g : A.cocycles →ₗ[k] A.shift.cocycles := (LinearEquiv.ofEq _ _ hc).symm.toLinearMap
  let fwd : A.shift.H →ₗ[k] A.H :=
    Submodule.mapQ _ _ f (by
      rintro ⟨x, hx⟩ hmem
      exact hb ▸ hmem)
  let bwd : A.H →ₗ[k] A.shift.H :=
    Submodule.mapQ _ _ g (by
      rintro ⟨x, hx⟩ hmem
      exact hb.symm ▸ hmem)
  let e : A.shift.H ≃ₗ[k] A.H :=
    LinearEquiv.ofLinearMap fwd bwd
      (Submodule.linearMap_qext _ <| LinearMap.ext fun ⟨x, hx⟩ => rfl)
      (Submodule.linearMap_qext _ <| LinearMap.ext fun ⟨x, hx⟩ => rfl)
  exact e.finrank_eq

/-- Helper: `GComplex.unshift` preserves total cohomology finrank. -/
theorem unshift_homology_finrank (A : GComplex k) :
    Module.finrank k A.unshift.H = Module.finrank k A.H := by
  have hc : A.unshift.cocycles = A.cocycles := by
    ext x
    change (-A.d) x = 0 ↔ A.d x = 0
    simp
  have hb : A.unshift.coboundaries = A.coboundaries := by
    ext x
    change (∃ y, (-A.d) y = x) ↔ (∃ y, A.d y = x)
    constructor
    · rintro ⟨y, rfl⟩; exact ⟨-y, by simp⟩
    · rintro ⟨y, rfl⟩; exact ⟨-y, by simp⟩
  let f : A.unshift.cocycles →ₗ[k] A.cocycles := (LinearEquiv.ofEq _ _ hc).toLinearMap
  let g : A.cocycles →ₗ[k] A.unshift.cocycles := (LinearEquiv.ofEq _ _ hc).symm.toLinearMap
  let fwd : A.unshift.H →ₗ[k] A.H :=
    Submodule.mapQ _ _ f (by
      rintro ⟨x, hx⟩ hmem
      exact hb ▸ hmem)
  let bwd : A.H →ₗ[k] A.unshift.H :=
    Submodule.mapQ _ _ g (by
      rintro ⟨x, hx⟩ hmem
      exact hb.symm ▸ hmem)
  let e : A.unshift.H ≃ₗ[k] A.H :=
    LinearEquiv.ofLinearMap fwd bwd
      (Submodule.linearMap_qext _ <| LinearMap.ext fun ⟨x, hx⟩ => rfl)
      (Submodule.linearMap_qext _ <| LinearMap.ext fun ⟨x, hx⟩ => rfl)
  exact e.finrank_eq

/-- Helper: `GComplex.qshift` preserves total cohomology finrank. -/
theorem qshift_homology_finrank (A : GComplex k) (q : ℤ) :
    Module.finrank k (A.qshift q).H = Module.finrank k A.H := rfl

/-- Any two `QuasiIsomorphic` complexes over a field have equal total cohomology finrank. -/
theorem finrank_H_eq_of_quasiIsomorphic {A B : GComplex k}
    (h : GComplex.QuasiIsomorphic A B) :
    Module.finrank k A.H = Module.finrank k B.H := by
  rcases h with ⟨Z, f, g, hf, hg⟩
  exact ((quasiIsoEquivH f hf).symm.trans (quasiIsoEquivH g hg)).finrank_eq

/-- The bent two-foot cup is not representable even after a homological shift `[1]` and
arbitrary quantum shift `{q}`. -/
theorem matchingCup_not_representable_shift (r : Matching 0) (s a : Matching 1)
    (x y : Matching 0) (q : ℤ) :
    ¬ GComplex.QuasiIsomorphic ((matchingDisk hT s).Hom a a)
      ((((matchingDisk hT r).Hom x y).shift).qshift q) := by
  intro hq
  have hr := finrank_H_eq_of_quasiIsomorphic hq
  rw [qshift_homology_finrank, shift_homology_finrank,
    matchingOne_self_homology_finrank, matchingZero_homology_finrank] at hr
  exact (by decide : (2 : ℕ) ≠ 1) hr

include hT in
/-- The bent two-foot cup is also not representable in `foamMatchingDisk` by any shifted
zero-foot foam matching. -/
theorem foamMatchingCup_not_representable (r : Matching 0) (s a : Matching 1)
    (x y : Matching 0) (q : ℤ) :
    ¬ GComplex.QuasiIsomorphic ((foamMatchingDisk (k := k) P s).Hom a a)
      (((foamMatchingDisk (k := k) P r).Hom x y).qshift q) := by
  intro hq
  have hr := finrank_H_eq_of_quasiIsomorphic hq
  rw [qshift_homology_finrank, foamMatchingDisk_homology_finrank hT s a a,
    foamMatchingDisk_homology_finrank hT r x y, a.circleCount_self] at hr
  have hz : x.circleCount y = 0 := by simp [Matching.circleCount]
  rw [hz] at hr
  exact (by decide : (2 : ℕ) ≠ 1) hr

/-- Symmetry: no zero-foot shifted Hom complex is quasi-isomorphic to the two-foot cup. -/
theorem matchingCup_not_representable_symm (r : Matching 0) (s a : Matching 1)
    (x y : Matching 0) (q : ℤ) :
    ¬ GComplex.QuasiIsomorphic (((matchingDisk hT r).Hom x y).qshift q)
      ((matchingDisk hT s).Hom a a) := by
  rintro ⟨Z, f, g, hf, hg⟩
  exact matchingCup_not_representable hT r s a x y q ⟨Z, g, f, hg, hf⟩

include hT in
/-- In the reduced foam matching model, no object-valued normalized right adjoint can implement
the two-foot cup. -/
theorem no_foamMatching_right_adjunction {r : Matching 0} {s : Matching 1}
    (F : DGCat.DGFunctor (foamMatchingDisk (k := k) P r) (foamMatchingDisk (k := k) P s))
    (G : DGCat.DGFunctor (foamMatchingDisk (k := k) P s) (foamMatchingDisk (k := k) P r)) :
    IsEmpty (Strict.NormalizedAdjunction F G) := by
  refine ⟨fun adj => ?_⟩
  have e : ((foamMatchingDisk (k := k) P s).Hom (F.obj r) (F.obj r)).V ≃ₗ[k]
      ((foamMatchingDisk (k := k) P r).Hom r (G.obj (F.obj r))).V :=
    LinearEquiv.ofBijective (adj.mate r (F.obj r)).f
      ⟨Function.LeftInverse.injective (adj.unmate_mate r (F.obj r)),
       Function.RightInverse.surjective (adj.mate_unmate r (F.obj r))⟩
  have hrank := e.finrank_eq
  rw [foamMatchingDisk_hom_finrank hT s (F.obj r) (F.obj r),
    foamMatchingDisk_hom_finrank hT r r (G.obj (F.obj r)), (F.obj r).circleCount_self] at hrank
  have hz : r.circleCount (G.obj (F.obj r)) = 0 := by simp [Matching.circleCount]
  rw [hz] at hrank
  exact (by decide : (2 : ℕ) ≠ 1) hrank

include hT in
/-- In the reduced foam matching model, no object-valued normalized left adjoint can implement
the two-foot cup. -/
theorem no_foamMatching_left_adjunction {r : Matching 0} {s : Matching 1}
    (F : DGCat.DGFunctor (foamMatchingDisk (k := k) P r) (foamMatchingDisk (k := k) P s))
    (G : DGCat.DGFunctor (foamMatchingDisk (k := k) P s) (foamMatchingDisk (k := k) P r)) :
    IsEmpty (Strict.NormalizedAdjunction G F) := by
  refine ⟨fun adj => ?_⟩
  have e : ((foamMatchingDisk (k := k) P s).Hom (F.obj r) (F.obj r)).V ≃ₗ[k]
      ((foamMatchingDisk (k := k) P r).Hom (G.obj (F.obj r)) r).V :=
    LinearEquiv.ofBijective (adj.unmate (F.obj r) r).f
      ⟨Function.LeftInverse.injective (adj.mate_unmate (F.obj r) r),
       Function.RightInverse.surjective (adj.unmate_mate (F.obj r) r)⟩
  have hrank := e.finrank_eq
  rw [foamMatchingDisk_hom_finrank hT s (F.obj r) (F.obj r),
    foamMatchingDisk_hom_finrank hT r (G.obj (F.obj r)) r, (F.obj r).circleCount_self] at hrank
  have hz : (G.obj (F.obj r)).circleCount r = 0 := by simp [Matching.circleCount]
  rw [hz] at hrank
  exact (by decide : (2 : ℕ) ≠ 1) hrank

/-- Bundled cup-adjoint obstruction and graded-rank separation package on both arc and foam
matching categories. -/
structure MatchingCupObstructionPackage (r : Matching 0) (s : Matching 1) where
  /-- Cohomology Hom equivalence between zero-foot foam and arc matchings. -/
  foamToArcZeroHEquiv : ∀ x y : Matching 0,
    ((foamMatchingDisk (k := k) P r).Hom x y).H ≃ₗ[k] ((matchingDisk hT r).Hom x y).H
  /-- Cohomology self-Hom equivalence between two-foot cup foam and arc matchings. -/
  foamToArcCupHEquiv : ∀ a : Matching 1,
    ((foamMatchingDisk (k := k) P s).Hom a a).H ≃ₗ[k] ((matchingDisk hT s).Hom a a).H
  zero_hom_rank : ∀ x y : Matching 0,
    Module.finrank k ((matchingDisk hT r).Hom x y).V = 1
  one_self_rank : ∀ a : Matching 1,
    Module.finrank k ((matchingDisk hT s).Hom a a).V = 2
  arc_cup_graded : ∀ a : Matching 1,
    Module.finrank k (((matchingDisk hT s).Hom a a).Hdeg 0 0) = 1 ∧
      Module.finrank k (((matchingDisk hT s).Hom a a).Hdeg 0 2) = 1
  foam_cup_graded : ∀ a : Matching 1,
    Module.finrank k (((foamMatchingDisk (k := k) P s).Hom a a).Hdeg 0 0) = 1 ∧
      Module.finrank k (((foamMatchingDisk (k := k) P s).Hom a a).Hdeg 0 2) = 1
  arc_not_rep : ∀ (a : Matching 1) (x y : Matching 0) (q : ℤ),
    ¬ GComplex.QuasiIsomorphic ((matchingDisk hT s).Hom a a)
        (((matchingDisk hT r).Hom x y).qshift q)
  foam_not_rep : ∀ (a : Matching 1) (x y : Matching 0) (q : ℤ),
    ¬ GComplex.QuasiIsomorphic ((foamMatchingDisk (k := k) P s).Hom a a)
        (((foamMatchingDisk (k := k) P r).Hom x y).qshift q)
  no_arc_right_adj :
    ∀ (F : DGCat.DGFunctor (matchingDisk hT r) (matchingDisk hT s))
      (G : DGCat.DGFunctor (matchingDisk hT s) (matchingDisk hT r)),
      IsEmpty (Strict.NormalizedAdjunction F G)
  no_arc_left_adj :
    ∀ (F : DGCat.DGFunctor (matchingDisk hT r) (matchingDisk hT s))
      (G : DGCat.DGFunctor (matchingDisk hT s) (matchingDisk hT r)),
      IsEmpty (Strict.NormalizedAdjunction G F)
  no_foam_right_adj :
    ∀ (F : DGCat.DGFunctor (foamMatchingDisk (k := k) P r) (foamMatchingDisk (k := k) P s))
      (G : DGCat.DGFunctor (foamMatchingDisk (k := k) P s) (foamMatchingDisk (k := k) P r)),
      IsEmpty (Strict.NormalizedAdjunction F G)
  no_foam_left_adj :
    ∀ (F : DGCat.DGFunctor (foamMatchingDisk (k := k) P r) (foamMatchingDisk (k := k) P s))
      (G : DGCat.DGFunctor (foamMatchingDisk (k := k) P s) (foamMatchingDisk (k := k) P r)),
      IsEmpty (Strict.NormalizedAdjunction G F)

/-- Canonical instance of `MatchingCupObstructionPackage`. -/
def matchingCupObstructionPackage (r : Matching 0) (s : Matching 1) :
    MatchingCupObstructionPackage hT r s where
  foamToArcZeroHEquiv x y := foamToArcHomHEquiv hT r x y
  foamToArcCupHEquiv a := foamToArcHomHEquiv hT s a a
  zero_hom_rank := matchingZero_hom_finrank hT r
  one_self_rank := matchingOne_self_hom_finrank hT s
  arc_cup_graded := matchingCup_graded_ranks hT s
  foam_cup_graded := foamMatchingCup_graded_ranks hT s
  arc_not_rep := matchingCup_not_representable hT r s
  foam_not_rep := foamMatchingCup_not_representable hT r s
  no_arc_right_adj F G := no_matching_right_adjunction hT F G
  no_arc_left_adj F G := no_matching_left_adjunction hT F G
  no_foam_right_adj F G := no_foamMatching_right_adjunction hT F G
  no_foam_left_adj F G := no_foamMatching_left_adjunction hT F G

end MatchingCupAdjointsAndRanks

/-! ## Section 3: Nested Outer-Mark Elimination, Two-Ray Ballot Bounds & Weight-Two Cocenter -/

section OuterMarkAndMarkedCocenter

section EnclosingAndParentSurgery

variable {m : ℕ}

/-- No foot encloses itself. -/
theorem enclosing_not_mem_self (a : Matching m) (i : Fin (2 * m)) :
    i ∉ a.enclosing i := by
  simp [Matching.mem_enclosing]

/-- Every element of `a.enclosing i` is strictly less than `i`. -/
theorem lt_of_mem_enclosing {a : Matching m} {i j : Fin (2 * m)} (hj : j ∈ a.enclosing i) :
    j < i :=
  ((a.mem_enclosing i j).1 hj).1

/-- Every element of `a.enclosing i` has partner strictly greater than `i`. -/
theorem lt_sigma_of_mem_enclosing {a : Matching m} {i j : Fin (2 * m)} (hj : j ∈ a.enclosing i) :
    i < a.σ j :=
  ((a.mem_enclosing i j).1 hj).2

/-- Foot `0` is never enclosed by any cup. -/
theorem enclosing_zero_eq_empty (a : Matching m) (hm : 0 < m) :
    a.enclosing ⟨0, by omega⟩ = ∅ := by
  ext j
  simp only [Matching.mem_enclosing, Finset.notMem_empty, iff_false, not_and]
  intro hj
  exact absurd hj (Nat.not_lt_zero j.val)

/-- On zero feet there are no cup marks. -/
theorem isEmpty_cupMark_zero : IsEmpty (Matching.CupMark 0) :=
  ⟨fun x => Fin.elim0 x.2.val⟩

/-- On zero feet there are no outer marks. -/
theorem isEmpty_outerMark_zero : IsEmpty (Matching.OuterMark 0) :=
  ⟨fun x => Fin.elim0 x.val.2.val⟩

/-- The cardinality of `OuterMark 0` is `0`. -/
theorem card_outerMark_zero : Nat.card (Matching.OuterMark 0) = 0 := by
  have : IsEmpty (Matching.OuterMark 0) := isEmpty_outerMark_zero
  simp

/-- On any positive number of cups (`m > 0`), foot `0` of any matching yields an outer mark. -/
def zeroOuterMark (a : Matching m) (hm : 0 < m) : Matching.OuterMark m :=
  let z : Fin (2 * m) := ⟨0, by omega⟩
  have hlt : z < a.σ z := lt_of_le_of_ne (Nat.zero_le (a.σ z).val) (a.noFix z).symm
  ⟨⟨a, ⟨z, hlt⟩⟩, enclosing_zero_eq_empty a hm⟩

/-- Whenever `a : Matching m` exists and `m > 0`, `OuterMark m` is nonempty. -/
theorem outerMark_nonempty_of_matching (a : Matching m) (hm : 0 < m) :
    Nonempty (Matching.OuterMark m) :=
  ⟨zeroOuterMark a hm⟩

/-- Whenever `a : Matching m` exists and `m > 0`, `Nat.card (OuterMark m) > 0`. -/
theorem card_outerMark_pos_of_matching (a : Matching m) (hm : 0 < m) :
    0 < Nat.card (Matching.OuterMark m) := by
  have : Nonempty (Matching.OuterMark m) := outerMark_nonempty_of_matching a hm
  exact Nat.card_pos

/-- For a parent pair `p`, the outer left foot is strictly less than the outer right foot. -/
theorem parentPair_outer_lt_sigma {a : Matching m} (p : Matching.ParentPair a) :
    p.outer < a.σ p.outer :=
  p.left_lt.trans (p.inner_lt.trans p.right_lt)

/-- For a parent pair `p`, the inner left foot is strictly less than the outer right foot. -/
theorem parentPair_inner_lt_sigma_outer {a : Matching m} (p : Matching.ParentPair a) :
    p.inner < a.σ p.outer :=
  p.inner_lt.trans p.right_lt

/-- Parent surgery genuinely produces a distinct matching (`p.flip ≠ a`). -/
theorem parentPair_flip_ne_self {a : Matching m} (p : Matching.ParentPair a) :
    p.flip ≠ a := by
  intro h
  have hσ := congrArg (fun b : Matching m => b.σ p.outer) h
  rw [p.lefts.1] at hσ
  exact (ne_of_lt (p.inner_lt.trans p.right_lt)) hσ

/-- The enclosing depth of the inner cup is strictly one greater than that of its
immediate parent. -/
theorem parentPair_enclosing_inner_card {a : Matching m} (p : Matching.ParentPair a) :
    (a.enclosing p.inner).card = (a.enclosing p.outer).card + 1 := by
  rw [p.enclosing_parent, Finset.card_insert_of_notMem (enclosing_not_mem_self a p.outer)]

/-- Both restored cups after parent surgery have the same enclosing depth as the parent cup. -/
theorem parentPair_flip_enclosing_cards {a : Matching m} (p : Matching.ParentPair a) :
    (p.flip.enclosing p.outer).card = (a.enclosing p.outer).card ∧
      (p.flip.enclosing (a.σ p.inner)).card = (a.enclosing p.outer).card := by
  rw [p.enclosing_after.1, p.enclosing_after.2]
  exact ⟨rfl, rfl⟩

/-- Both restored cups in `p.flip` are properly left-to-right oriented. -/
theorem parentPair_flip_cups_oriented {a : Matching m} (p : Matching.ParentPair a) :
    p.outer < p.flip.σ p.outer ∧ a.σ p.inner < p.flip.σ (a.σ p.inner) :=
  ⟨p.lefts.1 ▸ p.left_lt, p.lefts.2 ▸ p.right_lt⟩

/-- Opening an outer cup gives an involution on `Fin (2 * m)`. -/
theorem cutOuterPerm_invol (a : Matching m) (i x : Fin (2 * m)) :
    Matching.cutOuterPerm a i (Matching.cutOuterPerm a i x) = x := by
  have hi := a.invol
  have hinj := a.σ.injective
  simp only [Matching.cutOuterPerm_apply]
  split_ifs <;> grind

/-- `cutOuterPerm a i` fixes the left foot `i`. -/
@[simp] theorem cutOuterPerm_self_left (a : Matching m) (i : Fin (2 * m)) :
    Matching.cutOuterPerm a i i = i := by
  simp [Matching.cutOuterPerm_apply]

/-- `cutOuterPerm a i` fixes the right foot `a.σ i`. -/
@[simp] theorem cutOuterPerm_self_right (a : Matching m) (i : Fin (2 * m)) :
    Matching.cutOuterPerm a i (a.σ i) = a.σ i := by
  simp [Matching.cutOuterPerm_apply]

/-- A foot is fixed by `cutOuterPerm a i` iff it is an endpoint of the cut cup `{i, a.σ i}`. -/
theorem cutOuterPerm_eq_self_iff (a : Matching m) (i x : Fin (2 * m)) :
    Matching.cutOuterPerm a i x = x ↔ x = i ∨ x = a.σ i := by
  rw [Matching.cutOuterPerm_apply]
  split_ifs with h
  · exact ⟨fun _ => h, fun _ => rfl⟩
  · exact ⟨fun hx => (a.noFix x hx).elim, fun hx => (h hx).elim⟩

/-- The two-ray ballot bound at `m = 0` gives `0 = TauCeti.halfCount 0 2`. -/
theorem card_outerMark_zero_eq_halfCount :
    Nat.card (Matching.OuterMark 0) = TauCeti.halfCount 0 2 := by
  have : IsEmpty (TauCeti.HalfDiagram 0 2) :=
    ⟨fun D => by have := D.defects_le; omega⟩
  rw [card_outerMark_zero, ← TauCeti.card_halfDiagram 0 2, Fintype.card_eq_zero]

/-- The even-foot coordinate is invariant under moving to the partner foot of the same cup. -/
theorem evenFoot_sigma (a : Matching m) (i : Fin (2 * m)) :
    a.evenFoot (a.σ i) = a.evenFoot i := by
  unfold Matching.evenFoot
  have he := a.even_apply_iff i
  by_cases hi : Even i.val
  · have hns : ¬ Even (a.σ i).val := by intro hs; exact (he.1 hs) hi
    simp only [dite_eq_right hns, dite_eq_left hi, a.invol]
  · have hs : Even (a.σ i).val := he.2 hi
    simp only [dite_eq_left hs, dite_eq_right hi]

/-- Every even foot is the `evenFoot` of itself. -/
@[simp] theorem evenFoot_of_even (a : Matching m) (p : Matching.Evens m) :
    a.evenFoot p.val = p := by
  unfold Matching.evenFoot
  simp [p.property]

/-- `a.evenFoot` is surjective onto `Matching.Evens m`. -/
theorem evenFoot_surjective (a : Matching m) : Function.Surjective a.evenFoot :=
  fun p => ⟨p.val, evenFoot_of_even a p⟩

/-- Two feet have the same `evenFoot` iff they lie on the same cup of `a`. -/
theorem evenFoot_eq_iff (a : Matching m) (i j : Fin (2 * m)) :
    a.evenFoot i = a.evenFoot j ↔ i = j ∨ i = a.σ j := by
  constructor
  · intro h
    have hv := congrArg Subtype.val h
    unfold Matching.evenFoot at hv
    have hinj := a.σ.injective
    have hi := a.invol
    split_ifs at hv <;> grind
  · rintro (rfl | rfl)
    · rfl
    · exact evenFoot_sigma a j

open Classical in
/-- A transposition `swap u v` with `u ≠ v` on a finite type `O` has `Fintype.card O - 1` cycles. -/
theorem card_cycles_swap_add_one {O : Type} [Fintype O] [DecidableEq O] {u v : O} (huv : u ≠ v) :
    Fintype.card (Quotient (Perm.SameCycle.setoid (swap u v))) + 1 = Fintype.card O := by
  let f : {x : O // x ≠ v} → Quotient (Perm.SameCycle.setoid (swap u v)) :=
    fun x => Quotient.mk _ x.val
  have hbij : Function.Bijective f := by
    refine ⟨?_, ?_⟩
    · intro x y hxy
      have hsc : (swap u v).SameCycle x.val y.val := Quotient.exact hxy
      obtain ⟨n, hn⟩ := hsc
      have hpow : ∀ (k : ℤ) (z : O), ((swap u v) ^ k) z = z ∨
          (z = u ∧ ((swap u v) ^ k) z = v) ∨ (z = v ∧ ((swap u v) ^ k) z = u) := by
        intro k z
        have hsq : (swap u v) * (swap u v) = 1 := swap_mul_self u v
        have hmod : (swap u v) ^ k = 1 ∨ (swap u v) ^ k = swap u v := by
          rcases Int.even_or_odd k with ⟨r, rfl⟩ | ⟨r, rfl⟩
          · left
            rw [← two_mul, zpow_mul, zpow_two, hsq, one_zpow]
          · right
            rw [zpow_add, zpow_one, zpow_mul, zpow_two, hsq, one_zpow, one_mul]
        rcases hmod with h1 | h1
        · left; rw [h1]; rfl
        · rw [h1]
          by_cases hzu : z = u
          · right; left; exact ⟨hzu, by rw [hzu, swap_apply_left]⟩
          · by_cases hzv : z = v
            · right; right; exact ⟨hzv, by rw [hzv, swap_apply_right]⟩
            · left; exact swap_apply_of_ne_of_ne hzu hzv
      rcases hpow n x.val with h1 | ⟨_, h2⟩ | ⟨h3, _⟩
      · exact Subtype.ext (h1.symm.trans hn)
      · exact (y.property (hn.symm.trans h2)).elim
      · exact (x.property h3).elim
    · intro c
      obtain ⟨x, rfl⟩ := Quotient.mk_surjective c
      by_cases hxv : x = v
      · refine ⟨⟨u, huv⟩, Quotient.sound ?_⟩
        rw [hxv]
        exact ⟨1, by simp⟩
      · exact ⟨⟨x, hxv⟩, rfl⟩
  have hcard : Fintype.card {x : O // x ≠ v} =
      Fintype.card (Quotient (Perm.SameCycle.setoid (swap u v))) :=
    Fintype.card_of_bijective hbij
  rw [← hcard]
  have h1 : Fintype.card {x : O // x ≠ v} = Fintype.card O - Fintype.card {x : O // x = v} :=
    Fintype.card_subtype_compl (fun x : O => x = v)
  have h2 : Fintype.card {x : O // x = v} = 1 := Fintype.card_unique
  have h3 : Fintype.card {x : O // x = v} ≤ Fintype.card O :=
    Fintype.card_subtype_le (fun x : O => x = v)
  omega

/-- Parent-child surgery drops the circle count by exactly `1`: `a.circleCount p.flip + 1 = m`. -/
theorem parentPair_flip_circleCount_add_one {a : Matching m} (p : Matching.ParentPair a) :
    a.circleCount p.flip + 1 = m := by
  classical
  rw [← Matching.card_cycles_evenPerm, Nat.card_eq_fintype_card, p.evenPerm_flip]
  exact (card_cycles_swap_add_one p.evenFoot_ne).trans (Matching.card_evens a)

/-- The reverse permutation `p.flip.evenPerm a` is the same transposition of even feet. -/
theorem parentPair_evenPerm_flip_symm {a : Matching m} (p : Matching.ParentPair a) :
    p.flip.evenPerm a = swap (a.evenFoot p.outer) (a.evenFoot p.inner) := by
  have h1 : (a.evenPerm p.flip)⁻¹ = p.flip.evenPerm a := by
    apply inv_eq_of_mul_eq_one_right
    have hm := Matching.evenPerm_mul p.flip a p.flip
    have hself : p.flip.evenPerm p.flip = 1 := by
      ext x
      exact congrArg Fin.val (p.flip.invol x.val)
    rw [hm, hself]
  rw [← h1, p.evenPerm_flip, Equiv.swap_inv]

/-- In `Arc₀`, the undotted parent-surgery saddle from `a` to `p.flip` has exact quantum
degree `1`. -/
theorem parentPair_flip_dotted_degree_one {R k : Type} [CommRing R] [Invertible (2 : R)]
    [CommRing k] [Algebra k R] {P : Pigments R} (r : Matching m) {a : Matching m}
    (p : Matching.ParentPair a) :
    Arc₀.degree (Matching.toArc P k r a) (Matching.toArc P k r p.flip) ∅ = 1 := by
  have hc : Arc₀.circles (Matching.toArc P k r a) (Matching.toArc P k r p.flip) =
      a.circleCount p.flip := Matching.circles_toArc a p.flip P k r
  have hdrop := parentPair_flip_circleCount_add_one p
  unfold Arc₀.degree
  rw [hc, Matching.card_evens a, Finset.card_empty]
  omega

/-- In `Arc₀`, the reverse undotted parent-surgery saddle from `p.flip` to `a` also has exact
quantum degree `1`. -/
theorem parentPair_flip_dotted_reverse_degree_one {R k : Type} [CommRing R] [Invertible (2 : R)]
    [CommRing k] [Algebra k R] {P : Pigments R} (r : Matching m) {a : Matching m}
    (p : Matching.ParentPair a) :
    Arc₀.degree (Matching.toArc P k r p.flip) (Matching.toArc P k r a) ∅ = 1 := by
  classical
  have hperm : (Matching.toArc P k r a).perm⁻¹ * (Matching.toArc P k r p.flip).perm =
      swap (a.evenFoot p.outer) (a.evenFoot p.inner) :=
    (Matching.toArc_perm p.flip a P k r).trans (parentPair_evenPerm_flip_symm p)
  have hdrop : Arc₀.circles (Matching.toArc P k r p.flip) (Matching.toArc P k r a) + 1 = m := by
    unfold Arc₀.circles
    rw [hperm]
    exact (card_cycles_swap_add_one p.evenFoot_ne).trans (Matching.card_evens a)
  unfold Arc₀.degree
  rw [Matching.card_evens a, Finset.card_empty]
  omega

end EnclosingAndParentSurgery

section MarkedCocenterAndCyclicBridge

variable {R k M : Type} [CommRing R] [Invertible (2 : R)] [Field k] [Algebra k R]
  [AddCommGroup M] [Module k M] {P : Pigments R} (hT : Transcendental k P.teeVal)

/-- Every single-sheet dot lies in diagonal quantum degree `2`. -/
theorem dot₀_mem_homDeg_two {m : ℕ} (a : Arc P k (Matching.Evens m)) (p : Matching.Evens m) :
    Arc₀.dot₀ a p ∈ Arc₀.homDeg hT a a 2 := by
  rw [homDeg_two hT a]
  exact Submodule.subset_span ⟨p, rfl⟩

/-- The opposite-saddle composite `dotted₀ a b ∅ ≫ dotted₀ b a ∅` lies in diagonal quantum
degree `2`. -/
theorem opposite_saddles_mem_homDeg_two {m : ℕ} {a b : Arc P k (Matching.Evens m)}
    {p q : Matching.Evens m} (hpq : p ≠ q) (hab : b.perm⁻¹ * a.perm = swap p q) :
    Arc₀.dotted₀ hT a b ∅ ≫ Arc₀.dotted₀ hT b a ∅ ∈ Arc₀.homDeg hT a a 2 := by
  rw [Arc₀.opposite_saddles hT hpq hab]
  exact Submodule.add_mem _ (dot₀_mem_homDeg_two hT a p) (dot₀_mem_homDeg_two hT a q)

/-- `sheetClass` is invariant when moving from a foot to its partner on the same cup. -/
theorem sheetClass_sigma {m : ℕ} (r : Matching m)
    (read : (a : Matching m) →
      ((Arc₀.reduce P k (Matching.Evens m)).obj (Matching.toArc P k r a) ⟶
       (Arc₀.reduce P k (Matching.Evens m)).obj (Matching.toArc P k r a)) →ₗ[k] M)
    (a : Matching m) (i : Fin (2 * m)) :
    sheetClass r read a (a.σ i) = sheetClass r read a i := by
  simp [sheetClass, evenFoot_sigma]

/-- Moving to the partner foot negates `orientedClass` because every cup connects opposite
parities. -/
theorem orientedClass_sigma {m : ℕ} (r : Matching m)
    (read : (a : Matching m) →
      ((Arc₀.reduce P k (Matching.Evens m)).obj (Matching.toArc P k r a) ⟶
       (Arc₀.reduce P k (Matching.Evens m)).obj (Matching.toArc P k r a)) →ₗ[k] M)
    (a : Matching m) (i : Fin (2 * m)) :
    orientedClass r read a (a.σ i) = -orientedClass r read a i := by
  unfold orientedClass
  have he := a.even_apply_iff i
  by_cases hi : Even i.val
  · have hns : ¬ Even (a.σ i).val := fun h => (he.1 h) hi
    simp [hi, hns, sheetClass_sigma]
  · have hs : Even (a.σ i).val := he.2 hi
    simp [hi, hs, sheetClass_sigma]

/-- The outer-mark spans of `sheetClass` and `orientedClass` coincide identically. -/
theorem span_sheetClass_outer_eq_orientedClass_outer {m : ℕ} (r : Matching m)
    (read : (a : Matching m) →
      ((Arc₀.reduce P k (Matching.Evens m)).obj (Matching.toArc P k r a) ⟶
       (Arc₀.reduce P k (Matching.Evens m)).obj (Matching.toArc P k r a)) →ₗ[k] M) :
    Submodule.span k (Set.range fun x : Matching.OuterMark m =>
        sheetClass r read x.val.1 x.val.2) =
      Submodule.span k (Set.range fun x : Matching.OuterMark m =>
        orientedClass r read x.val.1 x.val.2) := by
  refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
  · rintro _ ⟨x, rfl⟩
    have hx : orientedClass r read x.val.1 x.val.2 ∈
        Submodule.span k (Set.range fun y : Matching.OuterMark m =>
          orientedClass r read y.val.1 y.val.2) :=
      Submodule.subset_span ⟨x, rfl⟩
    unfold orientedClass at hx
    split_ifs at hx
    · exact hx
    · exact (Submodule.neg_mem_iff _).1 hx
  · rintro _ ⟨x, rfl⟩
    have hx : sheetClass r read x.val.1 x.val.2 ∈
        Submodule.span k (Set.range fun y : Matching.OuterMark m =>
          sheetClass r read y.val.1 y.val.2) :=
      Submodule.subset_span ⟨x, rfl⟩
    dsimp only [orientedClass]
    split_ifs
    · exact hx
    · exact Submodule.neg_mem _ hx

/-- Any cyclic trace family `read a (f ≫ g) = read b (g ≫ f)` automatically satisfies
`RestorativeBalance`. -/
theorem restorativeBalance_of_cyclic_trace {m : ℕ} (r : Matching m)
    (read : (a : Matching m) →
      ((Arc₀.reduce P k (Matching.Evens m)).obj (Matching.toArc P k r a) ⟶
       (Arc₀.reduce P k (Matching.Evens m)).obj (Matching.toArc P k r a)) →ₗ[k] M)
    (htrace : ∀ (a b : Matching m)
      (f : (Arc₀.reduce P k (Matching.Evens m)).obj (Matching.toArc P k r a) ⟶
           (Arc₀.reduce P k (Matching.Evens m)).obj (Matching.toArc P k r b))
      (g : (Arc₀.reduce P k (Matching.Evens m)).obj (Matching.toArc P k r b) ⟶
           (Arc₀.reduce P k (Matching.Evens m)).obj (Matching.toArc P k r a)),
      read a (f ≫ g) = read b (g ≫ f)) :
    RestorativeBalance hT r read :=
  fun a p => htrace a p.flip _ _

/-- Post-composition by any `k`-linear map preserves `RestorativeBalance`. -/
theorem restorativeBalance_comp {N : Type} [AddCommGroup N] [Module k N] {m : ℕ} (r : Matching m)
    {read : (a : Matching m) →
      ((Arc₀.reduce P k (Matching.Evens m)).obj (Matching.toArc P k r a) ⟶
       (Arc₀.reduce P k (Matching.Evens m)).obj (Matching.toArc P k r a)) →ₗ[k] M}
    (balance : RestorativeBalance hT r read) (ψ : M →ₗ[k] N) :
    RestorativeBalance hT r (fun a => ψ ∘ₗ read a) :=
  fun a p => congrArg ψ (balance a p)

/-- Post-composition maps `markedImage` functorially onto `markedImage`. -/
theorem markedImage_comp {N : Type} [AddCommGroup N] [Module k N] {m : ℕ} (r : Matching m)
    (read : (a : Matching m) →
      ((Arc₀.reduce P k (Matching.Evens m)).obj (Matching.toArc P k r a) ⟶
       (Arc₀.reduce P k (Matching.Evens m)).obj (Matching.toArc P k r a)) →ₗ[k] M)
    (ψ : M →ₗ[k] N) :
    markedImage hT r (fun a => ψ ∘ₗ read a) = (markedImage hT r read).map ψ := by
  unfold markedImage
  rw [Submodule.map_iSup]
  congr 1
  funext a
  exact Submodule.map_comp (read a) ψ _

/-- On zero feet (`m = 0`), every balanced weight-two `markedImage` vanishes identically. -/
theorem markedImage_zero_eq_bot (r : Matching 0)
    (read : (a : Matching 0) →
      ((Arc₀.reduce P k (Matching.Evens 0)).obj (Matching.toArc P k r a) ⟶
       (Arc₀.reduce P k (Matching.Evens 0)).obj (Matching.toArc P k r a)) →ₗ[k] M)
    (balance : RestorativeBalance hT r read) :
    markedImage hT r read = ⊥ := by
  have hle := markedImage_le_outer hT r read balance
  have hempty : Set.range (fun x : Matching.OuterMark 0 =>
      orientedClass r read x.val.1 x.val.2) = ∅ := by
    ext y
    simp only [Set.mem_range, Set.mem_empty_iff_false, iff_false, not_exists]
    intro x
    exact Fin.elim0 x.val.2.val
  rw [hempty, Submodule.span_empty] at hle
  exact le_bot_iff.1 hle

/-- On zero feet (`m = 0`), the weight-two marked image has finrank `0`. -/
theorem finrank_markedImage_zero (r : Matching 0)
    (read : (a : Matching 0) →
      ((Arc₀.reduce P k (Matching.Evens 0)).obj (Matching.toArc P k r a) ⟶
       (Arc₀.reduce P k (Matching.Evens 0)).obj (Matching.toArc P k r a)) →ₗ[k] M)
    (balance : RestorativeBalance hT r read) :
    Module.finrank k (markedImage hT r read) = 0 := by
  rw [markedImage_zero_eq_bot hT r read balance, finrank_bot]

/-- Projecting a diagonal `Arc₀` endomorphism onto quantum degree `2` and embedding as a
length-zero cyclic tensor defines a `k`-linear map into `chains hT r`. -/
def lengthZeroWeightTwoIncl {m : ℕ} (r a : Matching m) :
    ((Arc₀.reduce P k (Matching.Evens m)).obj (Matching.toArc P k r a) ⟶
     (Arc₀.reduce P k (Matching.Evens m)).obj (Matching.toArc P k r a)) →ₗ[k] chains hT r where
  toFun u :=
    Hochschild.tensor (matchingDisk hT r)
      ⟨a, ⟨a, ⟨2, ((matchingDisk hT r).Hom a a).proj (0, 2) u,
        ((matchingDisk hT r).Hom a a).proj_mem (0, 2) u⟩,
        Hochschild.Path.nil (C := matchingDisk hT r) a⟩⟩
  map_add' u v := by
    have hproj : ((matchingDisk hT r).Hom a a).proj (0, 2) (u + v) =
        ((matchingDisk hT r).Hom a a).proj (0, 2) u +
          ((matchingDisk hT r).Hom a a).proj (0, 2) v := map_add _ u v
    let fu : Hochschild.Arrow (matchingDisk hT r) a a :=
      ⟨2, ((matchingDisk hT r).Hom a a).proj (0, 2) u,
        ((matchingDisk hT r).Hom a a).proj_mem (0, 2) u⟩
    let fv : Hochschild.Arrow (matchingDisk hT r) a a :=
      ⟨2, ((matchingDisk hT r).Hom a a).proj (0, 2) v,
        ((matchingDisk hT r).Hom a a).proj_mem (0, 2) v⟩
    have hadd : (⟨2, ((matchingDisk hT r).Hom a a).proj (0, 2) (u + v),
        ((matchingDisk hT r).Hom a a).proj_mem (0, 2) (u + v)⟩ :
        Hochschild.Arrow (matchingDisk hT r) a a) = fu.add fv rfl :=
      Hochschild.Arrow.ext rfl hproj
    change Hochschild.tensor (matchingDisk hT r)
      (Hochschild.cyclic (matchingDisk hT r) _
        (Hochschild.Path.nil (C := matchingDisk hT r) a)) = _
    rw [hadd]
    exact Hochschild.tensor_coeff_add (matchingDisk hT r) fu fv rfl
      (Hochschild.Path.nil (C := matchingDisk hT r) a)
  map_smul' c u := by
    have hproj : ((matchingDisk hT r).Hom a a).proj (0, 2) (c • u) =
        c • ((matchingDisk hT r).Hom a a).proj (0, 2) u := map_smul _ c u
    let fu : Hochschild.Arrow (matchingDisk hT r) a a :=
      ⟨2, ((matchingDisk hT r).Hom a a).proj (0, 2) u,
        ((matchingDisk hT r).Hom a a).proj_mem (0, 2) u⟩
    have hsmul : (⟨2, ((matchingDisk hT r).Hom a a).proj (0, 2) (c • u),
        ((matchingDisk hT r).Hom a a).proj_mem (0, 2) (c • u)⟩ :
        Hochschild.Arrow (matchingDisk hT r) a a) = fu.smul c :=
      Hochschild.Arrow.ext rfl hproj
    change Hochschild.tensor (matchingDisk hT r)
      (Hochschild.cyclic (matchingDisk hT r) _
        (Hochschild.Path.nil (C := matchingDisk hT r) a)) = _
    rw [hsmul]
    exact Hochschild.tensor_coeff_smul (matchingDisk hT r) c fu
      (Hochschild.Path.nil (C := matchingDisk hT r) a)

/-- On any quantum-degree-`2` diagonal endomorphism `u`, `lengthZeroWeightTwoIncl` returns the
exact length-zero cyclic tensor of `u`. -/
theorem lengthZeroWeightTwoIncl_of_mem {m : ℕ} (r a : Matching m)
    {u : (Arc₀.reduce P k (Matching.Evens m)).obj (Matching.toArc P k r a) ⟶
         (Arc₀.reduce P k (Matching.Evens m)).obj (Matching.toArc P k r a)}
    (hu : u ∈ Arc₀.homDeg hT (Matching.toArc P k r a) (Matching.toArc P k r a) 2) :
    lengthZeroWeightTwoIncl hT r a u =
      Hochschild.tensor (matchingDisk hT r)
        ⟨a, ⟨a, ⟨2, u, hu⟩, Hochschild.Path.nil (C := matchingDisk hT r) a⟩⟩ := by
  have hu' : u ∈ ((matchingDisk hT r).Hom a a).deg 0 2 := hu
  have hp : ((matchingDisk hT r).Hom a a).proj (0, 2) u = u :=
    ((matchingDisk hT r).Hom a a).proj_of_mem (0, 2) hu'
  have heq : (⟨2, ((matchingDisk hT r).Hom a a).proj (0, 2) u,
      ((matchingDisk hT r).Hom a a).proj_mem (0, 2) u⟩ :
      Hochschild.Arrow (matchingDisk hT r) a a) = ⟨2, u, hu'⟩ :=
    Hochschild.Arrow.ext rfl hp
  change Hochschild.tensor (matchingDisk hT r)
    ⟨a, ⟨a, _, Hochschild.Path.nil (C := matchingDisk hT r) a⟩⟩ = _
  rw [heq]

/-- Every value of `lengthZeroWeightTwoIncl` lies in bidegree `(0, 2)` of `complex hT r`. -/
theorem lengthZeroWeightTwoIncl_mem_deg {m : ℕ} (r a : Matching m)
    (u : (Arc₀.reduce P k (Matching.Evens m)).obj (Matching.toArc P k r a) ⟶
         (Arc₀.reduce P k (Matching.Evens m)).obj (Matching.toArc P k r a)) :
    lengthZeroWeightTwoIncl hT r a u ∈ (Gl2.Annular.complex hT r).deg 0 2 :=
  Hochschild.tensor_mem_degree (C := matchingDisk hT r)
    ⟨a, ⟨a, ⟨2, ((matchingDisk hT r).Hom a a).proj (0, 2) u,
      ((matchingDisk hT r).Hom a a).proj_mem (0, 2) u⟩,
      Hochschild.Path.nil (C := matchingDisk hT r) a⟩⟩

/-- Every value of `lengthZeroWeightTwoIncl` is a cocycle for the cyclic boundary
`boundary hT r`. -/
theorem boundary_lengthZeroWeightTwoIncl {m : ℕ} (r a : Matching m)
    (u : (Arc₀.reduce P k (Matching.Evens m)).obj (Matching.toArc P k r a) ⟶
         (Arc₀.reduce P k (Matching.Evens m)).obj (Matching.toArc P k r a)) :
    boundary hT r (lengthZeroWeightTwoIncl hT r a u) = 0 := by
  have hd : (Gl2.Annular.complex hT r).d (lengthZeroWeightTwoIncl hT r a u) ∈
      (Gl2.Annular.complex hT r).deg 1 2 :=
    (Gl2.Annular.complex hT r).d_deg 0 2 _ (lengthZeroWeightTwoIncl_mem_deg hT r a u)
  rw [complex_degree_h hT r (by norm_num : (0 : ℤ) < 1), Submodule.mem_bot] at hd
  exact hd

/-- **Chain-Level Parent-Flip Boundary Identity**: the difference between the two saddle-product
orders on a parent pair `p` is an EXACT cyclic boundary in `chains hT r`! -/
theorem lengthZeroWeightTwoIncl_parentFlip_sub_mem_range_boundary {m : ℕ} (r : Matching m)
    (a : Matching m) (p : Matching.ParentPair a) :
    let A := Matching.toArc P k r a
    let B := Matching.toArc P k r p.flip
    lengthZeroWeightTwoIncl hT r p.flip (Arc₀.dotted₀ hT B A ∅ ≫ Arc₀.dotted₀ hT A B ∅) -
      lengthZeroWeightTwoIncl hT r a (Arc₀.dotted₀ hT A B ∅ ≫ Arc₀.dotted₀ hT B A ∅) ∈
      LinearMap.range (boundary hT r) := by
  intro A B
  have hf_deg : Arc₀.dotted₀ hT A B ∅ ∈ ((matchingDisk hT r).Hom a p.flip).deg 0 1 := by
    change Arc₀.dotted₀ hT A B ∅ ∈ Arc₀.homDeg hT A B 1
    exact Submodule.subset_span
      ⟨⟨∅, parentPair_flip_dotted_degree_one (P := P) (k := k) r p⟩, rfl⟩
  have hg_deg : Arc₀.dotted₀ hT B A ∅ ∈ ((matchingDisk hT r).Hom p.flip a).deg 0 1 := by
    change Arc₀.dotted₀ hT B A ∅ ∈ Arc₀.homDeg hT B A 1
    exact Submodule.subset_span
      ⟨⟨∅, parentPair_flip_dotted_reverse_degree_one (P := P) (k := k) r p⟩, rfl⟩
  let f : Hochschild.Arrow (matchingDisk hT r) a p.flip := ⟨1, Arc₀.dotted₀ hT A B ∅, hf_deg⟩
  let g : Hochschild.Arrow (matchingDisk hT r) p.flip a := ⟨1, Arc₀.dotted₀ hT B A ∅, hg_deg⟩
  let w : Hochschild.Word (matchingDisk hT r) :=
    ⟨a, ⟨p.flip, g, Hochschild.Path.cons f (by norm_num)
      (Hochschild.Path.nil (C := matchingDisk hT r) p.flip)⟩⟩
  refine ⟨Hochschild.tensor (matchingDisk hT r) w, ?_⟩
  have hbd : boundary hT r (Hochschild.tensor (matchingDisk hT r) w) =
      Hochschild.tensor (matchingDisk hT r)
          ⟨p.flip, ⟨p.flip, g.comp f, Hochschild.Path.nil (C := matchingDisk hT r) p.flip⟩⟩ -
        Hochschild.tensor (matchingDisk hT r)
          ⟨a, ⟨a, f.comp g, Hochschild.Path.nil (C := matchingDisk hT r) a⟩⟩ := by
    change Hochschild.boundary (matchingDisk hT r) (Hochschild.tensor (matchingDisk hT r) w) = _
    rw [Hochschild.boundary_tensor, Hochschild.boundaryEval, Hochschild.boundary_one, map_sub]
    rfl
  have hperm_ab : B.perm⁻¹ * A.perm = swap (a.evenFoot p.outer) (a.evenFoot p.inner) :=
    (Matching.toArc_perm a p.flip P k r).trans p.evenPerm_flip
  have hperm_ba : A.perm⁻¹ * B.perm = swap (a.evenFoot p.outer) (a.evenFoot p.inner) := by
    simpa using congrArg Inv.inv hperm_ab
  have hab2 : Arc₀.dotted₀ hT A B ∅ ≫ Arc₀.dotted₀ hT B A ∅ ∈ Arc₀.homDeg hT A A 2 :=
    opposite_saddles_mem_homDeg_two hT p.evenFoot_ne hperm_ab
  have hba2 : Arc₀.dotted₀ hT B A ∅ ≫ Arc₀.dotted₀ hT A B ∅ ∈ Arc₀.homDeg hT B B 2 :=
    opposite_saddles_mem_homDeg_two hT p.evenFoot_ne hperm_ba
  have hfg : (f.comp g).val = Arc₀.dotted₀ hT A B ∅ ≫ Arc₀.dotted₀ hT B A ∅ := by
    change TensorProduct.lift
      (Linear.comp ((Arc₀.reduce P k _).obj A) ((Arc₀.reduce P k _).obj B)
        ((Arc₀.reduce P k _).obj A)).flip (g.val ⊗ₜ[k] f.val) = _
    exact TensorProduct.lift.tmul g.val f.val
  have hgf : (g.comp f).val = Arc₀.dotted₀ hT B A ∅ ≫ Arc₀.dotted₀ hT A B ∅ := by
    change TensorProduct.lift
      (Linear.comp ((Arc₀.reduce P k _).obj B) ((Arc₀.reduce P k _).obj A)
        ((Arc₀.reduce P k _).obj B)).flip (f.val ⊗ₜ[k] g.val) = _
    exact TensorProduct.lift.tmul f.val g.val
  have heq_fg : f.comp g =
      ⟨2, Arc₀.dotted₀ hT A B ∅ ≫ Arc₀.dotted₀ hT B A ∅, hab2⟩ :=
    Hochschild.Arrow.ext rfl hfg
  have heq_gf : g.comp f =
      ⟨2, Arc₀.dotted₀ hT B A ∅ ≫ Arc₀.dotted₀ hT A B ∅, hba2⟩ :=
    Hochschild.Arrow.ext rfl hgf
  rw [hbd, heq_fg, heq_gf,
    lengthZeroWeightTwoIncl_of_mem hT r a hab2,
    lengthZeroWeightTwoIncl_of_mem hT r p.flip hba2]

/-- Any `k`-linear functional `ψ : chains hT r →ₗ[k] M` factoring through the cyclic cocenter
(`ψ ∘ₗ boundary hT r = 0`) induces a weight-two reader on all matching endomorphisms. -/
def cyclicWeightTwoRead {m : ℕ} (r : Matching m) (ψ : chains hT r →ₗ[k] M) (a : Matching m) :
    ((Arc₀.reduce P k (Matching.Evens m)).obj (Matching.toArc P k r a) ⟶
     (Arc₀.reduce P k (Matching.Evens m)).obj (Matching.toArc P k r a)) →ₗ[k] M :=
  ψ ∘ₗ lengthZeroWeightTwoIncl hT r a

/-- **Automatic Restorative Balance for Cyclic Cocenter Functionals**: any functional killing
`boundary hT r` satisfies `RestorativeBalance` on every parent-child pair! -/
theorem cyclicWeightTwoRead_restorativeBalance {m : ℕ} (r : Matching m)
    (ψ : chains hT r →ₗ[k] M) (hψ : ψ ∘ₗ boundary hT r = 0) :
    RestorativeBalance hT r (cyclicWeightTwoRead hT r ψ) := by
  intro a p
  obtain ⟨z, hz⟩ := lengthZeroWeightTwoIncl_parentFlip_sub_mem_range_boundary hT r a p
  have h0 : ψ (lengthZeroWeightTwoIncl hT r p.flip
        (Arc₀.dotted₀ hT (Matching.toArc P k r p.flip) (Matching.toArc P k r a) ∅ ≫
          Arc₀.dotted₀ hT (Matching.toArc P k r a) (Matching.toArc P k r p.flip) ∅) -
      lengthZeroWeightTwoIncl hT r a
        (Arc₀.dotted₀ hT (Matching.toArc P k r a) (Matching.toArc P k r p.flip) ∅ ≫
          Arc₀.dotted₀ hT (Matching.toArc P k r p.flip) (Matching.toArc P k r a) ∅)) = 0 := by
    rw [← hz]
    exact LinearMap.congr_fun hψ z
  rw [map_sub, sub_eq_zero] at h0
  exact h0.symm

/-- **Ballot Upper Bound for Any Cyclic Cocenter Functional**: the weight-two diagonal image of
any functional killing `boundary hT r` has finrank at most `TauCeti.halfCount (2 * m) 2`. -/
theorem finrank_cyclicWeightTwoRead_le {m : ℕ} (r : Matching m)
    (ψ : chains hT r →ₗ[k] M) (hψ : ψ ∘ₗ boundary hT r = 0) :
    Module.finrank k (markedImage hT r (cyclicWeightTwoRead hT r ψ)) ≤
      TauCeti.halfCount (2 * m) 2 :=
  finrank_markedImage_le hT r (cyclicWeightTwoRead hT r ψ)
    (cyclicWeightTwoRead_restorativeBalance hT r ψ hψ)

/-- The actual cyclic cocenter quotient `chains hT r ⧸ LinearMap.range (boundary hT r)`. -/
abbrev MatchingCocenter {m : ℕ} (r : Matching m) : Type :=
  chains hT r ⧸ LinearMap.range (boundary hT r)

/-- Canonical weight-two reader into the actual cyclic cocenter `MatchingCocenter hT r`. -/
def cocenterWeightTwoRead {m : ℕ} (r : Matching m) (a : Matching m) :
    ((Arc₀.reduce P k (Matching.Evens m)).obj (Matching.toArc P k r a) ⟶
     (Arc₀.reduce P k (Matching.Evens m)).obj (Matching.toArc P k r a)) →ₗ[k]
      MatchingCocenter hT r :=
  cyclicWeightTwoRead hT r (LinearMap.range (boundary hT r)).mkQ a

/-- The actual cyclic cocenter satisfies `RestorativeBalance`. -/
theorem cocenterWeightTwoRead_restorativeBalance {m : ℕ} (r : Matching m) :
    RestorativeBalance hT r (cocenterWeightTwoRead hT r) :=
  cyclicWeightTwoRead_restorativeBalance hT r (LinearMap.range (boundary hT r)).mkQ <|
    LinearMap.ext fun x => (Submodule.Quotient.mk_eq_zero _).2 ⟨x, rfl⟩

/-- **Ballot Bound on the Actual Cyclic Cocenter**: the weight-two diagonal subspace of
`chains hT r ⧸ LinearMap.range (boundary hT r)` has dimension `≤ TauCeti.halfCount (2 * m) 2`. -/
theorem finrank_cocenter_weightTwo_le {m : ℕ} (r : Matching m) :
    Module.finrank k (markedImage hT r (cocenterWeightTwoRead hT r)) ≤
      TauCeti.halfCount (2 * m) 2 :=
  finrank_markedImage_le hT r (cocenterWeightTwoRead hT r)
    (cocenterWeightTwoRead_restorativeBalance hT r)

/-- Canonical weight-two reader directly into the cyclic cohomology `(complex hT r).H`. -/
def complexHWeightTwoRead {m : ℕ} (r : Matching m) (a : Matching m) :
    ((Arc₀.reduce P k (Matching.Evens m)).obj (Matching.toArc P k r a) ⟶
     (Arc₀.reduce P k (Matching.Evens m)).obj (Matching.toArc P k r a)) →ₗ[k]
      (complex hT r).H where
  toFun u := (complex hT r).cls (lengthZeroWeightTwoIncl hT r a u)
    (boundary_lengthZeroWeightTwoIncl hT r a u)
  map_add' u v := by
    simp only [GComplex.cls, map_add]
    rfl
  map_smul' c u := by
    simp only [GComplex.cls, map_smul, RingHom.id_apply]
    rfl

/-- The weight-two reader into cyclic cohomology `(complex hT r).H` satisfies
`RestorativeBalance`. -/
theorem complexHWeightTwoRead_restorativeBalance {m : ℕ} (r : Matching m) :
    RestorativeBalance hT r (complexHWeightTwoRead hT r) := by
  intro a p
  obtain ⟨z, hz⟩ := lengthZeroWeightTwoIncl_parentFlip_sub_mem_range_boundary hT r a p
  change Submodule.Quotient.mk _ = Submodule.Quotient.mk _
  symm
  rw [Submodule.Quotient.eq]
  change lengthZeroWeightTwoIncl hT r p.flip _ - lengthZeroWeightTwoIncl hT r a _ ∈
    LinearMap.range (boundary hT r)
  exact ⟨z, hz⟩

/-- **Ballot Bound on Positive Cyclic Cohomology**: the weight-two diagonal image inside
`(complex hT r).H` has dimension at most `TauCeti.halfCount (2 * m) 2`. -/
theorem finrank_complexH_weightTwo_le {m : ℕ} (r : Matching m) :
    Module.finrank k (markedImage hT r (complexHWeightTwoRead hT r)) ≤
      TauCeti.halfCount (2 * m) 2 :=
  finrank_markedImage_le hT r (complexHWeightTwoRead hT r)
    (complexHWeightTwoRead_restorativeBalance hT r)

/-- **Ballot Bound on Normalized Cyclic Cohomology**: transporting `complexHWeightTwoRead` via
`positiveToNormalizedHEquiv` satisfies `RestorativeBalance` and the same two-ray ballot bound. -/
theorem finrank_normalizedComplexH_weightTwo_le {m : ℕ} (r : Matching m) :
    Module.finrank k
      (markedImage hT r
        (fun a => (positiveToNormalizedHEquiv hT r).toLinearMap ∘ₗ complexHWeightTwoRead hT r a)) ≤
      TauCeti.halfCount (2 * m) 2 :=
  finrank_markedImage_le hT r _
    (restorativeBalance_comp hT r (complexHWeightTwoRead_restorativeBalance hT r)
      (positiveToNormalizedHEquiv hT r).toLinearMap)

/-- **Ballot Bound on Unreduced Cyclic Cohomology**: transporting via
`(unreducedToPositiveHEquiv hT r).symm` satisfies `RestorativeBalance` and the ballot bound. -/
theorem finrank_unreducedComplexH_weightTwo_le {m : ℕ} (r : Matching m) :
    Module.finrank k
      (markedImage hT r
        (fun a =>
          (unreducedToPositiveHEquiv hT r).symm.toLinearMap ∘ₗ complexHWeightTwoRead hT r a)) ≤
      TauCeti.halfCount (2 * m) 2 :=
  finrank_markedImage_le hT r _
    (restorativeBalance_comp hT r (complexHWeightTwoRead_restorativeBalance hT r)
      (unreducedToPositiveHEquiv hT r).symm.toLinearMap)

/-- **Ballot Bound on Unreduced Foam Cut Cohomology**: transporting via
`(foamCutToPositiveHEquiv hT r).symm` satisfies `RestorativeBalance` and the ballot bound. -/
theorem finrank_foamCutH_weightTwo_le {m : ℕ} (r : Matching m) :
    Module.finrank k
      (markedImage hT r
        (fun a =>
          (foamCutToPositiveHEquiv hT r).symm.toLinearMap ∘ₗ complexHWeightTwoRead hT r a)) ≤
      TauCeti.halfCount (2 * m) 2 :=
  finrank_markedImage_le hT r _
    (restorativeBalance_comp hT r (complexHWeightTwoRead_restorativeBalance hT r)
      (foamCutToPositiveHEquiv hT r).symm.toLinearMap)

/-- Bundled outer-mark elimination, ballot counting, signed flip, and weight-two cocenter
package for a fixed reference matching `r : Matching m`. -/
structure MarkedCocenterOuterPackage {m : ℕ} (r : Matching m) where
  /-- Injection from outer-marked cups into Tau Ceti's two-defect half-diagrams. -/
  outerEmbed : Matching.OuterMark m ↪ TauCeti.HalfDiagram (2 * m) 2
  card_outer_le : Nat.card (Matching.OuterMark m) ≤ TauCeti.halfCount (2 * m) 2
  parent_circle_drop : ∀ {a : Matching m} (p : Matching.ParentPair a),
    a.circleCount p.flip + 1 = m
  parent_saddle_deg : ∀ {a : Matching m} (p : Matching.ParentPair a),
    Arc₀.degree (Matching.toArc P k r a) (Matching.toArc P k r p.flip) ∅ = 1
  cocenter_balance : RestorativeBalance hT r (cocenterWeightTwoRead hT r)
  complexH_balance : RestorativeBalance hT r (complexHWeightTwoRead hT r)
  cocenter_outer_span :
    markedImage hT r (cocenterWeightTwoRead hT r) ≤
      Submodule.span k (Set.range fun x : Matching.OuterMark m =>
        orientedClass r (cocenterWeightTwoRead hT r) x.val.1 x.val.2)
  cocenter_finrank_le :
    Module.finrank k (markedImage hT r (cocenterWeightTwoRead hT r)) ≤
      TauCeti.halfCount (2 * m) 2
  complexH_finrank_le :
    Module.finrank k (markedImage hT r (complexHWeightTwoRead hT r)) ≤
      TauCeti.halfCount (2 * m) 2
  foamCutH_finrank_le :
    Module.finrank k
      (markedImage hT r
        (fun a =>
          (foamCutToPositiveHEquiv hT r).symm.toLinearMap ∘ₗ complexHWeightTwoRead hT r a)) ≤
      TauCeti.halfCount (2 * m) 2

/-- Canonical instance of `MarkedCocenterOuterPackage` unifying `OuterMark`, `OuterMarkCount`,
`CocenterFlip`, `MarkedCocenter`, and the cyclic/foam chain complexes. -/
def markedCocenterOuterPackage {m : ℕ} (r : Matching m) :
    MarkedCocenterOuterPackage hT r where
  outerEmbed := Matching.outerMarkEmbedding m
  card_outer_le := Matching.card_outerMark_le m
  parent_circle_drop p := parentPair_flip_circleCount_add_one p
  parent_saddle_deg p := parentPair_flip_dotted_degree_one (P := P) (k := k) r p
  cocenter_balance := cocenterWeightTwoRead_restorativeBalance hT r
  complexH_balance := complexHWeightTwoRead_restorativeBalance hT r
  cocenter_outer_span :=
    markedImage_le_outer hT r (cocenterWeightTwoRead hT r)
      (cocenterWeightTwoRead_restorativeBalance hT r)
  cocenter_finrank_le := finrank_cocenter_weightTwo_le hT r
  complexH_finrank_le := finrank_complexH_weightTwo_le hT r
  foamCutH_finrank_le := finrank_foamCutH_weightTwo_le hT r

end MarkedCocenterAndCyclicBridge

end OuterMarkAndMarkedCocenter

/-! ## Section 4: Planar Cut Stacking, Seam-Marked Oriented Cores, Coherence & Reduced Bands -/

section PlanarStackOrientedCoreAndReducedBand

section PlanarStackCalculus

variable {A B D F : Type}

/-- `PlanarStack.seam` fixes the left exterior boundary `A`. -/
@[simp] theorem seam_inl_inl (a : A) :
    PlanarStack.seam (B := B) (D := D) (.inl (.inl a)) = .inl (.inl a) := rfl

/-- `PlanarStack.seam` fixes the right exterior boundary `D`. -/
@[simp] theorem seam_inr_inr (d : D) :
    PlanarStack.seam (A := A) (B := B) (.inr (.inr d)) = .inr (.inr d) := rfl

/-- `PlanarStack.seam` is an involution on `(A ⊕ B) ⊕ (B ⊕ D)`. -/
@[simp] theorem seam_invol (x : (A ⊕ B) ⊕ (B ⊕ D)) :
    PlanarStack.seam (PlanarStack.seam x) = x := by
  rcases x with ((a | b) | (b | d)) <;> rfl

/-- `PlanarStack.seam` equals its own inverse. -/
theorem seam_symm :
    (PlanarStack.seam (A := A) (B := B) (D := D)).symm = PlanarStack.seam := by
  ext x
  rcases x with ((a | b) | (b | d)) <;> rfl

/-- `PlanarStack.seam` squares to the identity permutation. -/
theorem seam_mul_self :
    PlanarStack.seam (A := A) (B := B) (D := D) * PlanarStack.seam = 1 := by
  ext x
  exact seam_invol x

/-- `PlanarStack.seam` fixes every exterior label. -/
theorem seam_exterior (x : A ⊕ D) :
    PlanarStack.seam (PlanarStack.exterior (B := B) x) = PlanarStack.exterior x := by
  cases x <;> rfl

/-- Middle labels are never in the range of `PlanarStack.exterior`. -/
theorem inl_inr_not_mem_range_exterior (b : B) :
    Sum.inl (Sum.inr b) ∉ Set.range (PlanarStack.exterior (A := A) (B := B) (D := D)) := by
  rintro ⟨a | d, h⟩ <;> cases h

/-- Right-side middle labels are never in the range of `PlanarStack.exterior`. -/
theorem inr_inl_not_mem_range_exterior (b : B) :
    Sum.inr (Sum.inl b) ∉ Set.range (PlanarStack.exterior (A := A) (B := B) (D := D)) := by
  rintro ⟨a | d, h⟩ <;> cases h

variable {R k : Type} [CommRing R] {P : Pigments R} [CommRing k] [Algebra k R]
  [Invertible (2 : R)]

/-- Left additivity of `PlanarStack.map`. -/
theorem planarStack_map_add_left {X X' : Tangle.FoamCat P k (A ⊕ B)}
    {Y Y' : Tangle.FoamCat P k (B ⊕ D)} (f₁ f₂ : X ⟶ X') (g : Y ⟶ Y') :
    PlanarStack.map (f₁ + f₂) g = PlanarStack.map f₁ g + PlanarStack.map f₂ g :=
  PlanarStack.pairing.map_add_left f₁ f₂ g

/-- Right additivity of `PlanarStack.map`. -/
theorem planarStack_map_add_right {X X' : Tangle.FoamCat P k (A ⊕ B)}
    {Y Y' : Tangle.FoamCat P k (B ⊕ D)} (f : X ⟶ X') (g₁ g₂ : Y ⟶ Y') :
    PlanarStack.map f (g₁ + g₂) = PlanarStack.map f g₁ + PlanarStack.map f g₂ :=
  PlanarStack.pairing.map_add_right f g₁ g₂

/-- `PlanarStack.map` kills `0` in the left variable. -/
@[simp] theorem planarStack_map_zero_left {X X' : Tangle.FoamCat P k (A ⊕ B)}
    {Y Y' : Tangle.FoamCat P k (B ⊕ D)} (g : Y ⟶ Y') :
    PlanarStack.map (0 : X ⟶ X') g = 0 := by
  have h := planarStack_map_add_left (0 : X ⟶ X') 0 g
  rw [zero_add] at h
  exact left_eq_add.1 h

/-- `PlanarStack.map` kills `0` in the right variable. -/
@[simp] theorem planarStack_map_zero_right {X X' : Tangle.FoamCat P k (A ⊕ B)}
    {Y Y' : Tangle.FoamCat P k (B ⊕ D)} (f : X ⟶ X') :
    PlanarStack.map f (0 : Y ⟶ Y') = 0 := by
  have h := planarStack_map_add_right f (0 : Y ⟶ Y') 0
  rw [zero_add] at h
  exact left_eq_add.1 h

/-- `PlanarStack.map` respects negation in the left variable. -/
theorem planarStack_map_neg_left {X X' : Tangle.FoamCat P k (A ⊕ B)}
    {Y Y' : Tangle.FoamCat P k (B ⊕ D)} (f : X ⟶ X') (g : Y ⟶ Y') :
    PlanarStack.map (-f) g = -PlanarStack.map f g := by
  apply eq_neg_of_add_eq_zero_left
  rw [← planarStack_map_add_left, neg_add_cancel, planarStack_map_zero_left]

/-- `PlanarStack.map` respects negation in the right variable. -/
theorem planarStack_map_neg_right {X X' : Tangle.FoamCat P k (A ⊕ B)}
    {Y Y' : Tangle.FoamCat P k (B ⊕ D)} (f : X ⟶ X') (g : Y ⟶ Y') :
    PlanarStack.map f (-g) = -PlanarStack.map f g := by
  apply eq_neg_of_add_eq_zero_left
  rw [← planarStack_map_add_right, neg_add_cancel, planarStack_map_zero_right]

/-- `PlanarStack.map` respects subtraction in the left variable. -/
theorem planarStack_map_sub_left {X X' : Tangle.FoamCat P k (A ⊕ B)}
    {Y Y' : Tangle.FoamCat P k (B ⊕ D)} (f₁ f₂ : X ⟶ X') (g : Y ⟶ Y') :
    PlanarStack.map (f₁ - f₂) g = PlanarStack.map f₁ g - PlanarStack.map f₂ g := by
  rw [sub_eq_add_neg, planarStack_map_add_left, planarStack_map_neg_left, ← sub_eq_add_neg]

/-- `PlanarStack.map` respects subtraction in the right variable. -/
theorem planarStack_map_sub_right {X X' : Tangle.FoamCat P k (A ⊕ B)}
    {Y Y' : Tangle.FoamCat P k (B ⊕ D)} (f : X ⟶ X') (g₁ g₂ : Y ⟶ Y') :
    PlanarStack.map f (g₁ - g₂) = PlanarStack.map f g₁ - PlanarStack.map f g₂ := by
  rw [sub_eq_add_neg, planarStack_map_add_right, planarStack_map_neg_right, ← sub_eq_add_neg]

/-- Left functoriality of `PlanarStack.map` with fixed right object. -/
theorem planarStack_map_comp_left {X X' X'' : Tangle.FoamCat P k (A ⊕ B)}
    {Y : Tangle.FoamCat P k (B ⊕ D)} (f : X ⟶ X') (f' : X' ⟶ X'') :
    PlanarStack.map (f ≫ f') (𝟙 Y) = PlanarStack.map f (𝟙 Y) ≫ PlanarStack.map f' (𝟙 Y) := by
  rw [← PlanarStack.map_comp, Category.id_comp]

/-- Right functoriality of `PlanarStack.map` with fixed left object. -/
theorem planarStack_map_comp_right {X : Tangle.FoamCat P k (A ⊕ B)}
    {Y Y' Y'' : Tangle.FoamCat P k (B ⊕ D)} (g : Y ⟶ Y') (g' : Y' ⟶ Y'') :
    PlanarStack.map (𝟙 X) (g ≫ g') = PlanarStack.map (𝟙 X) g ≫ PlanarStack.map (𝟙 X) g' := by
  rw [← PlanarStack.map_comp, Category.id_comp]

/-- Left-then-right interchange decomposition of `PlanarStack.map`. -/
theorem planarStack_interchange_left {X X' : Tangle.FoamCat P k (A ⊕ B)}
    {Y Y' : Tangle.FoamCat P k (B ⊕ D)} (f : X ⟶ X') (g : Y ⟶ Y') :
    PlanarStack.map f g = PlanarStack.map f (𝟙 Y) ≫ PlanarStack.map (𝟙 X') g := by
  rw [← PlanarStack.map_comp, Category.comp_id, Category.id_comp]

/-- Right-then-left interchange decomposition of `PlanarStack.map`. -/
theorem planarStack_interchange_right {X X' : Tangle.FoamCat P k (A ⊕ B)}
    {Y Y' : Tangle.FoamCat P k (B ⊕ D)} (f : X ⟶ X') (g : Y ⟶ Y') :
    PlanarStack.map f g = PlanarStack.map (𝟙 X) g ≫ PlanarStack.map f (𝟙 Y') := by
  rw [← PlanarStack.map_comp, Category.id_comp, Category.comp_id]

/-- Left scalar linearity of `PlanarStack.map`. -/
theorem planarStack_map_smul_left {X X' : Tangle.FoamCat P k (A ⊕ B)}
    {Y Y' : Tangle.FoamCat P k (B ⊕ D)} (c : k) (f : X ⟶ X') (g : Y ⟶ Y') :
    PlanarStack.map (c • f) g = c • PlanarStack.map f g := by
  apply Tangle.FoamCat.hom_ext
  ext σ τ
  simp only [PlanarStack.map_val_apply, Tangle.FoamCat.smul_val, Matrix.smul_apply,
    Algebra.smul_def]
  ring

/-- Right scalar linearity of `PlanarStack.map`. -/
theorem planarStack_map_smul_right {X X' : Tangle.FoamCat P k (A ⊕ B)}
    {Y Y' : Tangle.FoamCat P k (B ⊕ D)} (c : k) (f : X ⟶ X') (g : Y ⟶ Y') :
    PlanarStack.map f (c • g) = c • PlanarStack.map f g := by
  apply Tangle.FoamCat.hom_ext
  ext σ τ
  simp only [PlanarStack.map_val_apply, Tangle.FoamCat.smul_val, Matrix.smul_apply,
    Algebra.smul_def]
  ring

/-- Simultaneous scalar bilinearity of `PlanarStack.map`. -/
theorem planarStack_map_smul_both {X X' : Tangle.FoamCat P k (A ⊕ B)}
    {Y Y' : Tangle.FoamCat P k (B ⊕ D)} (c₁ c₂ : k) (f : X ⟶ X') (g : Y ⟶ Y') :
    PlanarStack.map (c₁ • f) (c₂ • g) = (c₁ * c₂) • PlanarStack.map f g := by
  rw [planarStack_map_smul_left, planarStack_map_smul_right, smul_smul]

/-- Complex-level stacking preserves a chain homotopy equivalence in the left factor. -/
def planarStackComplexHEquivLeft {K K' : Tangle.Cx (Tangle.FoamCat P k (A ⊕ B))}
    (e : Tangle.Cx.HEquiv K K') (L : Tangle.Cx (Tangle.FoamCat P k (B ⊕ D))) :
    Tangle.Cx.HEquiv (PlanarStack.complex K L) (PlanarStack.complex K' L) :=
  PlanarStack.complexHEquiv e (Tangle.Cx.HEquiv.refl L)

/-- Complex-level stacking preserves a chain homotopy equivalence in the right factor. -/
def planarStackComplexHEquivRight (K : Tangle.Cx (Tangle.FoamCat P k (A ⊕ B)))
    {L L' : Tangle.Cx (Tangle.FoamCat P k (B ⊕ D))} (f : Tangle.Cx.HEquiv L L') :
    Tangle.Cx.HEquiv (PlanarStack.complex K L) (PlanarStack.complex K L') :=
  PlanarStack.complexHEquiv (Tangle.Cx.HEquiv.refl K) f

end PlanarStackCalculus

section OrientedCoreCalculus

variable {C : Type}

/-- Iterating `web.next` preserves the tangle orientation of a `SeamedWeb`. -/
theorem seamedWeb_direction_iterate_next (W : SeamedWeb C) (n : ℕ) (p : Fin W.size) :
    W.direction ((W.web.next^[n]) p) = W.direction p := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, ih, W.direction_next]

/-- Moving backwards along `web.next.symm` preserves the tangle orientation of a `SeamedWeb`. -/
theorem seamedWeb_direction_symm_next (W : SeamedWeb C) (p : Fin W.size) :
    W.direction (W.web.next.symm p) = W.direction p := by
  have h := W.direction_next (W.web.next.symm p)
  simpa using h.symm

/-- `seamSign` equals `1` iff the outgoing strand at `c` has positive direction. -/
theorem seamedWeb_seamSign_eq_one_iff (W : SeamedWeb C) (c : C) :
    W.seamSign c = 1 ↔ W.direction (W.web.out c) = true := by
  unfold SeamedWeb.seamSign
  cases h : W.direction (W.web.out c) <;> simp

/-- `seamSign` equals `-1` iff the outgoing strand at `c` has negative direction. -/
theorem seamedWeb_seamSign_eq_neg_one_iff (W : SeamedWeb C) (c : C) :
    W.seamSign c = -1 ↔ W.direction (W.web.out c) = false := by
  unfold SeamedWeb.seamSign
  cases h : W.direction (W.web.out c) <;> simp

/-- Every seam crossing sign squares to `1`. -/
@[simp] theorem seamedWeb_seamSign_sq (W : SeamedWeb C) (c : C) :
    W.seamSign c * W.seamSign c = 1 := by
  unfold SeamedWeb.seamSign
  cases W.direction (W.web.out c) <;> simp

/-- Every seam crossing sign lies in `[-1, 1]`. -/
theorem seamedWeb_seamSign_bounds (W : SeamedWeb C) (c : C) :
    -1 ≤ W.seamSign c ∧ W.seamSign c ≤ 1 := by
  unfold SeamedWeb.seamSign
  cases W.direction (W.web.out c) <;> norm_num

/-- The total winding number of a `SeamedWeb` is bounded in magnitude by `Fintype.card C`. -/
theorem seamedWeb_winding_bounds [Fintype C] (W : SeamedWeb C) :
    -(Fintype.card C : ℤ) ≤ W.winding ∧ W.winding ≤ Fintype.card C := by
  unfold SeamedWeb.winding
  constructor
  · calc
      -(Fintype.card C : ℤ) = ∑ _c : C, (-1 : ℤ) := by simp
      _ ≤ ∑ c : C, W.seamSign c := Finset.sum_le_sum fun c _ => (seamedWeb_seamSign_bounds W c).1
  · calc
      ∑ c : C, W.seamSign c ≤ ∑ _c : C, (1 : ℤ) :=
        Finset.sum_le_sum fun c _ => (seamedWeb_seamSign_bounds W c).2
      _ = Fintype.card C := by simp

/-- The empty parallel core has winding number `0`. -/
@[simp] theorem core_winding_nil : (core []).winding = 0 := by
  rw [core_winding]
  simp

/-- A singleton parallel core `[b]` has winding number `1` if `b = true` and `-1` if `b = false`. -/
@[simp] theorem core_winding_singleton (b : Bool) :
    (core [b]).winding = if b then 1 else -1 := by
  rw [core_winding]
  simp

/-- Prepending an oriented strand shifts the core winding by `±1`. -/
theorem core_winding_cons (b : Bool) (P : List Bool) :
    (core (b :: P)).winding = (if b then 1 else -1) + (core P).winding := by
  rw [core_winding, core_winding]
  exact Fin.sum_univ_succ (fun i : Fin (b :: P).length =>
    if (b :: P).get i = true then (1 : ℤ) else -1)

/-- Concatenating two parallel core words adds their winding numbers. -/
theorem core_winding_append (P Q : List Bool) :
    (core (P ++ Q)).winding = (core P).winding + (core Q).winding := by
  induction P with
  | nil => rw [List.nil_append, core_winding_nil, zero_add]
  | cons b P ih =>
    simp only [List.cons_append, core_winding_cons, ih, add_assoc]

/-- Reversing all strand orientations negates the parallel core winding number. -/
theorem core_winding_map_not (P : List Bool) :
    (core (P.map (!·))).winding = -(core P).winding := by
  induction P with
  | nil => rw [List.map_nil, core_winding_nil, neg_zero]
  | cons b P ih =>
    rw [List.map_cons, core_winding_cons, core_winding_cons, ih]
    cases b <;> (dsimp; ring)

/-- Reversing the list order of parallel cores preserves the total winding number. -/
theorem core_winding_reverse (P : List Bool) :
    (core P.reverse).winding = (core P).winding := by
  induction P with
  | nil => simp
  | cons b P ih =>
    rw [List.reverse_cons, core_winding_append, ih, core_winding_singleton, core_winding_cons,
      add_comm]

/-- Replicating a single orientation `n` times produces winding `±n`. -/
theorem core_winding_replicate (n : ℕ) (b : Bool) :
    (core (List.replicate n b)).winding = if b then (n : ℤ) else -(n : ℤ) := by
  induction n with
  | zero =>
    rw [List.replicate_zero, core_winding_nil]
    cases b <;> simp
  | succ n ih =>
    rw [List.replicate_succ, core_winding_cons, ih]
    cases b
    · simp [add_comm]
    · simp [add_comm]

/-- The winding number of `core P` is bounded by `± P.length`. -/
theorem core_winding_bounds (P : List Bool) :
    -(P.length : ℤ) ≤ (core P).winding ∧ (core P).winding ≤ P.length := by
  simpa only [Fintype.card_fin] using seamedWeb_winding_bounds (core P)

/-- The longitudinal degree sum of parallel cores in `MeridionalCut.SolidTorus` is independent
of the choice of disk placement points. -/
theorem core_longitude_independent (P : List Bool)
    (point₁ point₂ : Fin P.length → MeridionalCut.Disk) :
    (∑ i : Fin P.length, Circle.degree
        (MeridionalCut.longitude (MeridionalCut.coreInterval (point₁ i) (P.get i)))) =
    (∑ i : Fin P.length, Circle.degree
        (MeridionalCut.longitude (MeridionalCut.coreInterval (point₂ i) (P.get i)))) := by
  rw [← core_winding_eq_longitude P point₁, ← core_winding_eq_longitude P point₂]

/-- Sewing the disk shadow of parallel cores yields the identity permutation on `Fin P.length`. -/
theorem core_diskShadow_next {R k : Type} [CommRing R] {Pig : Pigments R}
    [CommRing k] [Algebra k R] [Invertible (2 : R)] (P : List Bool) (i : Fin P.length) :
    ((core P).diskShadow (P := Pig) (k := k)).web.next i = i := rfl

/-- Stacking the foam objects of two `SeamedWeb`s across a shared boundary `B` glues their
middle outgoing ends crosswise. -/
theorem seamedWeb_stack_middle_next {A B D R k : Type} [CommRing R] {Pig : Pigments R}
    [CommRing k] [Algebra k R] [Invertible (2 : R)]
    (W₁ : SeamedWeb (A ⊕ B)) (W₂ : SeamedWeb (B ⊕ D)) (b : B) :
    let X := W₁.toFinWeb.toFoam Pig k
    let Y := W₂.toFinWeb.toFoam Pig k
    (PlanarStack.obj X Y).web.next (.inl (X.web.out (.inr b))) =
      .inr (Y.web.next (Y.web.out (.inl b))) ∧
    (PlanarStack.obj X Y).web.next (.inr (Y.web.out (.inl b))) =
      .inl (X.web.next (X.web.out (.inr b))) :=
  ⟨PlanarStack.middle_next_left _ _ b, PlanarStack.middle_next_right _ _ b⟩

end OrientedCoreCalculus

section CutCoherenceAndReducedBandCalculus

variable {A B D F E₁ E₂ E₃ : Type}

/-- Symmetry of three-way web reassociation. -/
theorem web_assoc_symm (X : Tangle.Web (A ⊕ B) E₁) (Y : Tangle.Web (B ⊕ D) E₂)
    (Z : Tangle.Web (D ⊕ F) E₃) :
    (PlanarStack.web X (PlanarStack.web Y Z)).relabel (Equiv.sumAssoc E₁ E₂ E₃).symm =
      PlanarStack.web (PlanarStack.web X Y) Z := by
  rw [← PlanarStack.web_assoc X Y Z, Tangle.Web.relabel_relabel_symm]

/-- Admissibility transfers faithfully across three-way web reassociation. -/
theorem web_adm_sumAssoc_iff (X : Tangle.Web (A ⊕ B) E₁) (Y : Tangle.Web (B ⊕ D) E₂)
    (Z : Tangle.Web (D ⊕ F) E₃) (σ : (E₁ ⊕ E₂) ⊕ E₃ → Bool) :
    (PlanarStack.web X (PlanarStack.web Y Z)).Adm (σ ∘ (Equiv.sumAssoc E₁ E₂ E₃).symm) ↔
      (PlanarStack.web (PlanarStack.web X Y) Z).Adm σ := by
  rw [← PlanarStack.web_assoc X Y Z, Tangle.Web.relabel_adm]
  simp [Function.comp_def]

/-- `unitWeb B` has an involutive successor permutation swapping left and right copies of `B`. -/
@[simp] theorem unitWeb_next_invol (x : B ⊕ B) :
    (PlanarStack.unitWeb B).next ((PlanarStack.unitWeb B).next x) = x := by
  cases x <;> rfl

/-- Every strand of `unitWeb B` is an outgoing boundary end, so every colouring is admissible. -/
theorem unitWeb_adm_all (σ : B ⊕ B → Bool) : (PlanarStack.unitWeb B).Adm σ := by
  intro p hp
  exact (hp ⟨p, rfl⟩).elim

variable {R k : Type} [CommRing R] {P : Pigments R} [CommRing k] [Algebra k R]
  [Invertible (2 : R)]

/-- Naturality of the inverse associativity isomorphism `(objAssocIso X Y Z).inv`. -/
theorem objAssocIso_inv_natural {X X' : Tangle.FoamCat P k (A ⊕ B)}
    {Y Y' : Tangle.FoamCat P k (B ⊕ D)} {Z Z' : Tangle.FoamCat P k (D ⊕ F)}
    (f : X ⟶ X') (g : Y ⟶ Y') (h : Z ⟶ Z') :
    (PlanarStack.objAssocIso X Y Z).inv ≫ PlanarStack.map (PlanarStack.map f g) h =
      PlanarStack.map f (PlanarStack.map g h) ≫ (PlanarStack.objAssocIso X' Y' Z').inv := by
  rw [Iso.inv_comp_eq, ← Category.assoc, PlanarStack.objAssocIso_natural f g h,
    Category.assoc, Iso.hom_inv_id, Category.comp_id]

/-- Conjugating `map (map f g) h` by `objAssocIso` produces `map f (map g h)`. -/
theorem objAssocIso_conjugate_map {X X' : Tangle.FoamCat P k (A ⊕ B)}
    {Y Y' : Tangle.FoamCat P k (B ⊕ D)} {Z Z' : Tangle.FoamCat P k (D ⊕ F)}
    (f : X ⟶ X') (g : Y ⟶ Y') (h : Z ⟶ Z') :
    (PlanarStack.objAssocIso X Y Z).inv ≫ PlanarStack.map (PlanarStack.map f g) h ≫
        (PlanarStack.objAssocIso X' Y' Z').hom =
      PlanarStack.map f (PlanarStack.map g h) := by
  rw [← Category.assoc, objAssocIso_inv_natural f g h, Category.assoc, Iso.inv_hom_id,
    Category.comp_id]

/-- Simultaneous `teeRel` congruence in both stacking arguments. -/
theorem teeRel_map_both {X X' : Tangle.FoamCat P k (A ⊕ B)}
    {Y Y' : Tangle.FoamCat P k (B ⊕ D)} {f f' : X ⟶ X'} {g g' : Y ⟶ Y'}
    (hf : Tangle.FoamCat.teeRel f f') (hg : Tangle.FoamCat.teeRel g g') :
    Tangle.FoamCat.teeRel (PlanarStack.map f g) (PlanarStack.map f' g') := by
  simpa only [Tangle.FoamCat.teeRel, sub_add_sub_cancel] using
    add_mem (PlanarStack.teeRel_map_left hf g) (PlanarStack.teeRel_map_right f' hg)

/-- `reducedMap` preserves identities. -/
theorem reducedMap_id (X : Tangle.FoamCat₀ P k (A ⊕ B)) (Y : Tangle.FoamCat₀ P k (B ⊕ D)) :
    PlanarStack.reducedMap (𝟙 X) (𝟙 Y) = 𝟙 (PlanarStack.reducedObj X Y) :=
  (PlanarStack.reducedPairing P k A B D).map_id X Y

/-- `reducedMap` preserves composition (reduced foam interchange law). -/
theorem reducedMap_comp {X X' X'' : Tangle.FoamCat₀ P k (A ⊕ B)}
    {Y Y' Y'' : Tangle.FoamCat₀ P k (B ⊕ D)}
    (f : X ⟶ X') (f' : X' ⟶ X'') (g : Y ⟶ Y') (g' : Y' ⟶ Y'') :
    PlanarStack.reducedMap (f ≫ f') (g ≫ g') =
      PlanarStack.reducedMap f g ≫ PlanarStack.reducedMap f' g' :=
  (PlanarStack.reducedPairing P k A B D).map_comp f f' g g'

/-- Left additivity of `reducedMap`. -/
theorem reducedMap_add_left {X X' : Tangle.FoamCat₀ P k (A ⊕ B)}
    {Y Y' : Tangle.FoamCat₀ P k (B ⊕ D)} (f₁ f₂ : X ⟶ X') (g : Y ⟶ Y') :
    PlanarStack.reducedMap (f₁ + f₂) g =
      PlanarStack.reducedMap f₁ g + PlanarStack.reducedMap f₂ g :=
  (PlanarStack.reducedPairing P k A B D).map_add_left f₁ f₂ g

/-- Right additivity of `reducedMap`. -/
theorem reducedMap_add_right {X X' : Tangle.FoamCat₀ P k (A ⊕ B)}
    {Y Y' : Tangle.FoamCat₀ P k (B ⊕ D)} (f : X ⟶ X') (g₁ g₂ : Y ⟶ Y') :
    PlanarStack.reducedMap f (g₁ + g₂) =
      PlanarStack.reducedMap f g₁ + PlanarStack.reducedMap f g₂ :=
  (PlanarStack.reducedPairing P k A B D).map_add_right f g₁ g₂

/-- `reducedMap` kills `0` in the left variable. -/
@[simp] theorem reducedMap_zero_left {X X' : Tangle.FoamCat₀ P k (A ⊕ B)}
    {Y Y' : Tangle.FoamCat₀ P k (B ⊕ D)} (g : Y ⟶ Y') :
    PlanarStack.reducedMap (0 : X ⟶ X') g = 0 := by
  have h := reducedMap_add_left (0 : X ⟶ X') 0 g
  rw [zero_add] at h
  exact left_eq_add.1 h

/-- `reducedMap` kills `0` in the right variable. -/
@[simp] theorem reducedMap_zero_right {X X' : Tangle.FoamCat₀ P k (A ⊕ B)}
    {Y Y' : Tangle.FoamCat₀ P k (B ⊕ D)} (f : X ⟶ X') :
    PlanarStack.reducedMap f (0 : Y ⟶ Y') = 0 := by
  have h := reducedMap_add_right f (0 : Y ⟶ Y') 0
  rw [zero_add] at h
  exact left_eq_add.1 h

/-- Left negation law for `reducedMap`. -/
theorem reducedMap_neg_left {X X' : Tangle.FoamCat₀ P k (A ⊕ B)}
    {Y Y' : Tangle.FoamCat₀ P k (B ⊕ D)} (f : X ⟶ X') (g : Y ⟶ Y') :
    PlanarStack.reducedMap (-f) g = -PlanarStack.reducedMap f g := by
  apply eq_neg_of_add_eq_zero_left
  rw [← reducedMap_add_left, neg_add_cancel, reducedMap_zero_left]

/-- Right negation law for `reducedMap`. -/
theorem reducedMap_neg_right {X X' : Tangle.FoamCat₀ P k (A ⊕ B)}
    {Y Y' : Tangle.FoamCat₀ P k (B ⊕ D)} (f : X ⟶ X') (g : Y ⟶ Y') :
    PlanarStack.reducedMap f (-g) = -PlanarStack.reducedMap f g := by
  apply eq_neg_of_add_eq_zero_left
  rw [← reducedMap_add_right, neg_add_cancel, reducedMap_zero_right]

/-- Left subtraction law for `reducedMap`. -/
theorem reducedMap_sub_left {X X' : Tangle.FoamCat₀ P k (A ⊕ B)}
    {Y Y' : Tangle.FoamCat₀ P k (B ⊕ D)} (f₁ f₂ : X ⟶ X') (g : Y ⟶ Y') :
    PlanarStack.reducedMap (f₁ - f₂) g =
      PlanarStack.reducedMap f₁ g - PlanarStack.reducedMap f₂ g := by
  rw [sub_eq_add_neg, reducedMap_add_left, reducedMap_neg_left, ← sub_eq_add_neg]

/-- Right subtraction law for `reducedMap`. -/
theorem reducedMap_sub_right {X X' : Tangle.FoamCat₀ P k (A ⊕ B)}
    {Y Y' : Tangle.FoamCat₀ P k (B ⊕ D)} (f : X ⟶ X') (g₁ g₂ : Y ⟶ Y') :
    PlanarStack.reducedMap f (g₁ - g₂) =
      PlanarStack.reducedMap f g₁ - PlanarStack.reducedMap f g₂ := by
  rw [sub_eq_add_neg, reducedMap_add_right, reducedMap_neg_right, ← sub_eq_add_neg]

/-- Simultaneous scalar bilinearity of `reducedMap`. -/
theorem reducedMap_smul_both {X X' : Tangle.FoamCat₀ P k (A ⊕ B)}
    {Y Y' : Tangle.FoamCat₀ P k (B ⊕ D)} (c₁ c₂ : k) (f : X ⟶ X') (g : Y ⟶ Y') :
    PlanarStack.reducedMap (c₁ • f) (c₂ • g) = (c₁ * c₂) • PlanarStack.reducedMap f g := by
  rw [PlanarStack.reducedMap_smul_left, PlanarStack.reducedMap_smul_right, smul_smul]

/-- Left-then-right interchange decomposition for `reducedMap`. -/
theorem reducedMap_interchange_left {X X' : Tangle.FoamCat₀ P k (A ⊕ B)}
    {Y Y' : Tangle.FoamCat₀ P k (B ⊕ D)} (f : X ⟶ X') (g : Y ⟶ Y') :
    PlanarStack.reducedMap f g =
      PlanarStack.reducedMap f (𝟙 Y) ≫ PlanarStack.reducedMap (𝟙 X') g := by
  rw [← reducedMap_comp, Category.comp_id, Category.id_comp]

/-- Right-then-left interchange decomposition for `reducedMap`. -/
theorem reducedMap_interchange_right {X X' : Tangle.FoamCat₀ P k (A ⊕ B)}
    {Y Y' : Tangle.FoamCat₀ P k (B ⊕ D)} (f : X ⟶ X') (g : Y ⟶ Y') :
    PlanarStack.reducedMap f g =
      PlanarStack.reducedMap (𝟙 X) g ≫ PlanarStack.reducedMap f (𝟙 Y') := by
  rw [← reducedMap_comp, Category.id_comp, Category.comp_id]

/-- Naturality of the inverse reduced associativity isomorphism `(reducedAssocIso X Y Z).inv`. -/
theorem reducedAssocIso_inv_natural {X X' : Tangle.FoamCat₀ P k (A ⊕ B)}
    {Y Y' : Tangle.FoamCat₀ P k (B ⊕ D)} {Z Z' : Tangle.FoamCat₀ P k (D ⊕ F)}
    (f : X ⟶ X') (g : Y ⟶ Y') (h : Z ⟶ Z') :
    (PlanarStack.reducedAssocIso X Y Z).inv ≫
        PlanarStack.reducedMap (PlanarStack.reducedMap f g) h =
      PlanarStack.reducedMap f (PlanarStack.reducedMap g h) ≫
        (PlanarStack.reducedAssocIso X' Y' Z').inv := by
  rw [Iso.inv_comp_eq, ← Category.assoc, PlanarStack.reducedAssocIso_natural f g h,
    Category.assoc, Iso.hom_inv_id, Category.comp_id]

/-- Conjugating `reducedMap (reducedMap f g) h` by `reducedAssocIso` produces
`reducedMap f (reducedMap g h)`. -/
theorem reducedAssocIso_conjugate {X X' : Tangle.FoamCat₀ P k (A ⊕ B)}
    {Y Y' : Tangle.FoamCat₀ P k (B ⊕ D)} {Z Z' : Tangle.FoamCat₀ P k (D ⊕ F)}
    (f : X ⟶ X') (g : Y ⟶ Y') (h : Z ⟶ Z') :
    (PlanarStack.reducedAssocIso X Y Z).inv ≫
        PlanarStack.reducedMap (PlanarStack.reducedMap f g) h ≫
        (PlanarStack.reducedAssocIso X' Y' Z').hom =
      PlanarStack.reducedMap f (PlanarStack.reducedMap g h) := by
  rw [← Category.assoc, reducedAssocIso_inv_natural f g h, Category.assoc, Iso.inv_hom_id,
    Category.comp_id]

/-- Complex-level reduced stacking of `PlanarStack.complex` via `FoamCat₀.reduceCx` preserves
chain homotopy equivalences in both inputs. -/
def reducedComplexHEquiv {K K' : Tangle.Cx (Tangle.FoamCat P k (A ⊕ B))}
    {L L' : Tangle.Cx (Tangle.FoamCat P k (B ⊕ D))}
    (e : Tangle.Cx.HEquiv K K') (f : Tangle.Cx.HEquiv L L') :
    Tangle.Cx.HEquiv
      ((Tangle.FoamCat₀.reduceCx (P := P) (k := k) (C := A ⊕ D)).obj (PlanarStack.complex K L))
      ((Tangle.FoamCat₀.reduceCx (P := P) (k := k) (C := A ⊕ D)).obj (PlanarStack.complex K' L')) :=
  Tangle.FoamCat₀.reduceHEquiv (PlanarStack.complexHEquiv e f)

/-- Bundled planar cut stacking, seam-marked oriented core, three-way coherence, and reduced
foam band action package. -/
structure PlanarStackReducedBandPackage (P : Pigments R) (k : Type) [CommRing k] [Algebra k R]
    (A B D F : Type) where
  /-- Biadditive planar stacking pairing on raw `FoamCat`. -/
  rawPairing :
    Tangle.Pairing (Tangle.FoamCat P k (A ⊕ B)) (Tangle.FoamCat P k (B ⊕ D))
      (Tangle.FoamCat P k (A ⊕ D))
  /-- Biadditive reduced foam band pairing on `FoamCat₀`. -/
  redPairing :
    Tangle.Pairing (Tangle.FoamCat₀ P k (A ⊕ B)) (Tangle.FoamCat₀ P k (B ⊕ D))
      (Tangle.FoamCat₀ P k (A ⊕ D))
  /-- Three-way associativity relabelling isomorphism on raw `FoamCat`. -/
  rawAssoc :
    ∀ (X : Tangle.FoamCat P k (A ⊕ B)) (Y : Tangle.FoamCat P k (B ⊕ D))
      (Z : Tangle.FoamCat P k (D ⊕ F)),
      PlanarStack.obj (PlanarStack.obj X Y) Z ≅ PlanarStack.obj X (PlanarStack.obj Y Z)
  /-- Three-way associativity relabelling isomorphism on reduced `FoamCat₀`. -/
  redAssoc :
    ∀ (X : Tangle.FoamCat₀ P k (A ⊕ B)) (Y : Tangle.FoamCat₀ P k (B ⊕ D))
      (Z : Tangle.FoamCat₀ P k (D ⊕ F)),
      PlanarStack.reducedObj (PlanarStack.reducedObj X Y) Z ≅
        PlanarStack.reducedObj X (PlanarStack.reducedObj Y Z)
  rawAssoc_nat :
    ∀ {X X' : Tangle.FoamCat P k (A ⊕ B)} {Y Y' : Tangle.FoamCat P k (B ⊕ D)}
      {Z Z' : Tangle.FoamCat P k (D ⊕ F)} (f : X ⟶ X') (g : Y ⟶ Y') (h : Z ⟶ Z'),
      (rawAssoc X Y Z).hom ≫ PlanarStack.map f (PlanarStack.map g h) =
        PlanarStack.map (PlanarStack.map f g) h ≫ (rawAssoc X' Y' Z').hom
  redAssoc_nat :
    ∀ {X X' : Tangle.FoamCat₀ P k (A ⊕ B)} {Y Y' : Tangle.FoamCat₀ P k (B ⊕ D)}
      {Z Z' : Tangle.FoamCat₀ P k (D ⊕ F)} (f : X ⟶ X') (g : Y ⟶ Y') (h : Z ⟶ Z'),
      (redAssoc X Y Z).hom ≫ PlanarStack.reducedMap f (PlanarStack.reducedMap g h) =
        PlanarStack.reducedMap (PlanarStack.reducedMap f g) h ≫ (redAssoc X' Y' Z').hom
  red_smul_both :
    ∀ {X X' : Tangle.FoamCat₀ P k (A ⊕ B)} {Y Y' : Tangle.FoamCat₀ P k (B ⊕ D)}
      (c₁ c₂ : k) (f : X ⟶ X') (g : Y ⟶ Y'),
      PlanarStack.reducedMap (c₁ • f) (c₂ • g) = (c₁ * c₂) • PlanarStack.reducedMap f g
  core_longitudinal :
    ∀ (W : List Bool) (point : Fin W.length → MeridionalCut.Disk),
      (core W).winding = ∑ i : Fin W.length,
        Circle.degree (MeridionalCut.longitude (MeridionalCut.coreInterval (point i) (W.get i)))

/-- Canonical instance of `PlanarStackReducedBandPackage` unifying `PlanarStack`, `OrientedCore`,
`CutCoherence`, and `ReducedBand`. -/
def planarStackReducedBandPackage (P : Pigments R) (k : Type) [CommRing k] [Algebra k R]
    (A B D F : Type) : PlanarStackReducedBandPackage P k A B D F where
  rawPairing := PlanarStack.pairing
  redPairing := PlanarStack.reducedPairing P k A B D
  rawAssoc := PlanarStack.objAssocIso
  redAssoc := PlanarStack.reducedAssocIso
  rawAssoc_nat := PlanarStack.objAssocIso_natural
  redAssoc_nat := PlanarStack.reducedAssocIso_natural
  red_smul_both := reducedMap_smul_both
  core_longitudinal := core_winding_eq_longitude

end CutCoherenceAndReducedBandCalculus

end PlanarStackOrientedCoreAndReducedBand

/-! ## Section 5: Master Matching Cocenter, Cyclic Chains & Reduced Band Assembly -/

section MasterAssembly

variable {R k : Type} [CommRing R] [Invertible (2 : R)] [Field k] [Algebra k R]
  {P : Pigments R} (hT : Transcendental k P.teeVal)

/-- Master bundled package uniting all 15 `ExoticS4.Lib.Annular.*` leaf modules across the
four thematic pillars:
1. Positive / normalized / unreduced cyclic matching chains, identity sector & foam cut;
2. Two-foot cup graded ranks, non-representability & arc/foam adjunction obstructions;
3. Nested outer-mark elimination, two-ray ballot bounds & weight-two cyclic cocenter;
4. Planar cut stacking, seam-marked oriented cores, three-way coherence & reduced band actions. -/
structure MatchingCocenterCyclicChainsMasterPackage {m : ℕ} (r : Matching m)
    (r₀ : Matching 0) (s₁ : Matching 1) (A B D F : Type) where
  /-- Cyclic chain comparison, support bounds, identity sector, and foam cut package. -/
  cyclicChains : MatchingCyclicChainsPackage hT r
  /-- Two-foot cup graded-rank separation, non-representability, and adjunction obstructions. -/
  cupObstruction : MatchingCupObstructionPackage hT r₀ s₁
  /-- Outer-mark elimination, ballot counting, parent surgery, and weight-two cocenter package. -/
  markedCocenter : MarkedCocenterOuterPackage hT r
  /-- Planar cut stacking, oriented cores, associativity coherence, and reduced band package. -/
  planarBand : PlanarStackReducedBandPackage P k A B D F

/-- Canonical constructor for `MatchingCocenterCyclicChainsMasterPackage`. -/
def matchingCocenterCyclicChainsMasterPackage {m : ℕ} (r : Matching m)
    (r₀ : Matching 0) (s₁ : Matching 1) (A B D F : Type) :
    MatchingCocenterCyclicChainsMasterPackage hT r r₀ s₁ A B D F where
  cyclicChains := matchingCyclicChainsPackage hT r
  cupObstruction := matchingCupObstructionPackage hT r₀ s₁
  markedCocenter := markedCocenterOuterPackage hT r
  planarBand := planarStackReducedBandPackage P k A B D F

/-- **Flagship Theorem 1 (Five-Way Cyclic & Foam Cut Master Equivalence)**:
All five cyclic chain models of the matching category — positive arc, relative normalized arc,
unreduced arc, relative normalized foam, and unreduced foam — have pairwise isomorphic
cohomology, identical `(h ≤ 0, h + q ≥ 0)` support bounds, and matching bidegree-`(0, 0)`
identity sectors of dimension `Nat.card (Matching m)`. -/
theorem master_five_way_cyclic_foam_equivalence {m : ℕ} (r : Matching m) :
    Nonempty ((complex hT r).H ≃ₗ[k] (normalizedComplex hT r).H) ∧
      Nonempty ((unreducedComplex hT r).H ≃ₗ[k] (complex hT r).H) ∧
      Nonempty ((Unreduced.complex (foamMatchingDisk (k := k) P r)).H ≃ₗ[k]
        (normalizedComplex hT r).H) ∧
      ((complex hT r).CohHLE 0 ∧ (complex hT r).CohGE 0) ∧
      ((unreducedComplex hT r).CohHLE 0 ∧ (unreducedComplex hT r).CohGE 0) ∧
      ((Unreduced.complex (foamMatchingDisk (k := k) P r)).CohHLE 0 ∧
        (Unreduced.complex (foamMatchingDisk (k := k) P r)).CohGE 0) ∧
      Module.finrank k ((complex hT r).deg 0 0) = Nat.card (Matching m) ∧
      Module.finrank k ((normalizedComplex hT r).deg 0 0) = Nat.card (Matching m) :=
  ⟨⟨positiveToNormalizedHEquiv hT r⟩,
   ⟨unreducedToPositiveHEquiv hT r⟩,
   ⟨foamCutHEquiv hT r⟩,
   ⟨complex_cohHLE_zero hT r, complex_cohGE_zero hT r⟩,
   ⟨unreducedComplex_cohHLE_zero hT r, unreducedComplex_cohGE_zero hT r⟩,
   ⟨unreducedFoamCut_cohHLE_zero hT r, unreducedFoamCut_cohGE_zero hT r⟩,
   finrank_complex_deg_zero hT r,
   finrank_normalizedComplex_deg_zero hT r⟩

/-- **Flagship Theorem 2 (Cup Non-Representability, Adjunction Obstruction & Cocenter
Rank Separation)**: At `m = 0` vs `m = 1`, unites the `(1, 1)` graded cup ranks in `H^{0,0}`
and `H^{0,2}`, non-representability in both arc and foam models, impossibility of normalized
left/right adjunctions in both models, and exact zero-foot cocenter vanishing alongside the
one-cup cocenter ballot bound. -/
theorem master_cup_obstruction_and_cocenter_rank_separation
    (r₀ : Matching 0) (s₁ a₁ : Matching 1) (x₀ y₀ : Matching 0) (q : ℤ) :
    (Module.finrank k (((matchingDisk hT s₁).Hom a₁ a₁).Hdeg 0 0) = 1 ∧
      Module.finrank k (((matchingDisk hT s₁).Hom a₁ a₁).Hdeg 0 2) = 1) ∧
    (Module.finrank k (((foamMatchingDisk (k := k) P s₁).Hom a₁ a₁).Hdeg 0 0) = 1 ∧
      Module.finrank k (((foamMatchingDisk (k := k) P s₁).Hom a₁ a₁).Hdeg 0 2) = 1) ∧
    ¬ GComplex.QuasiIsomorphic ((matchingDisk hT s₁).Hom a₁ a₁)
        (((matchingDisk hT r₀).Hom x₀ y₀).qshift q) ∧
    ¬ GComplex.QuasiIsomorphic ((foamMatchingDisk (k := k) P s₁).Hom a₁ a₁)
        (((foamMatchingDisk (k := k) P r₀).Hom x₀ y₀).qshift q) ∧
    (∀ (F : DGCat.DGFunctor (matchingDisk hT r₀) (matchingDisk hT s₁))
       (G : DGCat.DGFunctor (matchingDisk hT s₁) (matchingDisk hT r₀)),
       IsEmpty (Strict.NormalizedAdjunction F G) ∧
         IsEmpty (Strict.NormalizedAdjunction G F)) ∧
    (∀ (F : DGCat.DGFunctor (foamMatchingDisk (k := k) P r₀) (foamMatchingDisk (k := k) P s₁))
       (G : DGCat.DGFunctor (foamMatchingDisk (k := k) P s₁) (foamMatchingDisk (k := k) P r₀)),
       IsEmpty (Strict.NormalizedAdjunction F G) ∧
         IsEmpty (Strict.NormalizedAdjunction G F)) ∧
    Module.finrank k (markedImage hT r₀ (cocenterWeightTwoRead hT r₀)) = 0 ∧
    Module.finrank k (markedImage hT s₁ (cocenterWeightTwoRead hT s₁)) ≤
      TauCeti.halfCount 2 2 :=
  ⟨matchingCup_graded_ranks hT s₁ a₁,
   foamMatchingCup_graded_ranks hT s₁ a₁,
   matchingCup_not_representable hT r₀ s₁ a₁ x₀ y₀ q,
   foamMatchingCup_not_representable hT r₀ s₁ a₁ x₀ y₀ q,
   fun F G => ⟨no_matching_right_adjunction hT F G, no_matching_left_adjunction hT F G⟩,
   fun F G => ⟨no_foamMatching_right_adjunction hT F G, no_foamMatching_left_adjunction hT F G⟩,
   finrank_markedImage_zero hT r₀ (cocenterWeightTwoRead hT r₀)
     (cocenterWeightTwoRead_restorativeBalance hT r₀),
   finrank_cocenter_weightTwo_le hT s₁⟩

/-- **Flagship Theorem 3 (Cyclic Cohomology Weight-Two Ballot Bound Across All Models)**:
For every arity `m` and reference matching `r`, the actual cyclic cocenter and the weight-two
diagonal subspaces of positive, normalized, unreduced, and reduced-foam cyclic cohomology all
satisfy `RestorativeBalance`, outer-mark spanning, and the two-ray ballot dimension bound
`TauCeti.halfCount (2 * m) 2`. -/
theorem master_cyclic_cohomology_weightTwo_ballot_bound {m : ℕ} (r : Matching m) :
    Nat.card (Matching.OuterMark m) ≤ TauCeti.halfCount (2 * m) 2 ∧
    RestorativeBalance hT r (cocenterWeightTwoRead hT r) ∧
    RestorativeBalance hT r (complexHWeightTwoRead hT r) ∧
    Module.finrank k (markedImage hT r (cocenterWeightTwoRead hT r)) ≤
      TauCeti.halfCount (2 * m) 2 ∧
    Module.finrank k (markedImage hT r (complexHWeightTwoRead hT r)) ≤
      TauCeti.halfCount (2 * m) 2 ∧
    Module.finrank k
      (markedImage hT r
        (fun a => (positiveToNormalizedHEquiv hT r).toLinearMap ∘ₗ complexHWeightTwoRead hT r a)) ≤
      TauCeti.halfCount (2 * m) 2 ∧
    Module.finrank k
      (markedImage hT r
        (fun a =>
          (unreducedToPositiveHEquiv hT r).symm.toLinearMap ∘ₗ complexHWeightTwoRead hT r a)) ≤
      TauCeti.halfCount (2 * m) 2 ∧
    Module.finrank k
      (markedImage hT r
        (fun a =>
          (foamCutToPositiveHEquiv hT r).symm.toLinearMap ∘ₗ complexHWeightTwoRead hT r a)) ≤
      TauCeti.halfCount (2 * m) 2 :=
  ⟨Matching.card_outerMark_le m,
   cocenterWeightTwoRead_restorativeBalance hT r,
   complexHWeightTwoRead_restorativeBalance hT r,
   finrank_cocenter_weightTwo_le hT r,
   finrank_complexH_weightTwo_le hT r,
   finrank_normalizedComplexH_weightTwo_le hT r,
   finrank_unreducedComplexH_weightTwo_le hT r,
   finrank_foamCutH_weightTwo_le hT r⟩

/-- **Flagship Theorem 4 (Oriented Core, Planar Cut Stacking & Reduced Band Master Coherence)**:
Unifies seam-marked parallel core winding and longitudinal degree with three-way planar cut
associativity and reduced `T = 0` foam band bilinearity and associativity coherence. -/
theorem master_oriented_core_planar_stack_reduced_band_coherence {A B D F : Type}
    (W₁ W₂ : List Bool) (point : Fin (W₁ ++ W₂).length → MeridionalCut.Disk)
    {X X' : Tangle.FoamCat₀ P k (A ⊕ B)} {Y Y' : Tangle.FoamCat₀ P k (B ⊕ D)}
    {Z Z' : Tangle.FoamCat₀ P k (D ⊕ F)}
    (f : X ⟶ X') (g : Y ⟶ Y') (h : Z ⟶ Z') (c₁ c₂ : k) :
    (core (W₁ ++ W₂)).winding = (core W₁).winding + (core W₂).winding ∧
    (core (W₁ ++ W₂)).winding =
      ∑ i : Fin (W₁ ++ W₂).length,
        Circle.degree (MeridionalCut.longitude
          (MeridionalCut.coreInterval (point i) ((W₁ ++ W₂).get i))) ∧
    PlanarStack.reducedMap (c₁ • f) (c₂ • g) = (c₁ * c₂) • PlanarStack.reducedMap f g ∧
    (PlanarStack.reducedAssocIso X Y Z).hom ≫
        PlanarStack.reducedMap f (PlanarStack.reducedMap g h) =
      PlanarStack.reducedMap (PlanarStack.reducedMap f g) h ≫
        (PlanarStack.reducedAssocIso X' Y' Z').hom ∧
    (PlanarStack.reducedAssocIso X Y Z).inv ≫
        PlanarStack.reducedMap (PlanarStack.reducedMap f g) h ≫
        (PlanarStack.reducedAssocIso X' Y' Z').hom =
      PlanarStack.reducedMap f (PlanarStack.reducedMap g h) :=
  ⟨core_winding_append W₁ W₂,
   core_winding_eq_longitude (W₁ ++ W₂) point,
   reducedMap_smul_both c₁ c₂ f g,
   PlanarStack.reducedAssocIso_natural f g h,
   reducedAssocIso_conjugate f g h⟩

/-- **Capstone Theorem (All 15 Annular Leaves Unified)**:
Simultaneously extracts the five-way cyclic/foam cohomology equivalence and support bounds,
the cup non-representability and arc/foam adjunction obstructions, the cyclic cocenter
outer-mark ballot bound across all models, and the oriented-core / reduced-band stacking
coherence from `matchingCocenterCyclicChainsMasterPackage`. -/
theorem master_all_fifteen_leaves_coherence {m : ℕ} (r : Matching m)
    (r₀ : Matching 0) (s₁ a₁ : Matching 1) (x₀ y₀ : Matching 0) (q : ℤ)
    {A B D F : Type} (W : List Bool) (point : Fin W.length → MeridionalCut.Disk)
    {X X' : Tangle.FoamCat₀ P k (A ⊕ B)} {Y Y' : Tangle.FoamCat₀ P k (B ⊕ D)}
    {Z Z' : Tangle.FoamCat₀ P k (D ⊕ F)} (f : X ⟶ X') (g : Y ⟶ Y') (h : Z ⟶ Z') :
    let pkg := matchingCocenterCyclicChainsMasterPackage hT r r₀ s₁ A B D F
    ((Unreduced.complex (foamMatchingDisk (k := k) P r)).CohHLE 0 ∧
      (Unreduced.complex (foamMatchingDisk (k := k) P r)).CohGE 0) ∧
    (¬ GComplex.QuasiIsomorphic ((matchingDisk hT s₁).Hom a₁ a₁)
        (((matchingDisk hT r₀).Hom x₀ y₀).qshift q) ∧
      ¬ GComplex.QuasiIsomorphic ((foamMatchingDisk (k := k) P s₁).Hom a₁ a₁)
        (((foamMatchingDisk (k := k) P r₀).Hom x₀ y₀).qshift q)) ∧
    (Module.finrank k (markedImage hT r (cocenterWeightTwoRead hT r)) ≤
        TauCeti.halfCount (2 * m) 2 ∧
      Module.finrank k (markedImage hT r (complexHWeightTwoRead hT r)) ≤
        TauCeti.halfCount (2 * m) 2) ∧
    ((core W).winding = ∑ i : Fin W.length,
        Circle.degree (MeridionalCut.longitude (MeridionalCut.coreInterval (point i) (W.get i))) ∧
      (pkg.planarBand.redAssoc X Y Z).hom ≫
          PlanarStack.reducedMap f (PlanarStack.reducedMap g h) =
        PlanarStack.reducedMap (PlanarStack.reducedMap f g) h ≫
          (pkg.planarBand.redAssoc X' Y' Z').hom) := by
  let pkg := matchingCocenterCyclicChainsMasterPackage hT r r₀ s₁ A B D F
  exact ⟨⟨pkg.cyclicChains.cohHLE_foam, pkg.cyclicChains.cohGE_foam⟩,
    ⟨pkg.cupObstruction.arc_not_rep a₁ x₀ y₀ q, pkg.cupObstruction.foam_not_rep a₁ x₀ y₀ q⟩,
    ⟨pkg.markedCocenter.cocenter_finrank_le, pkg.markedCocenter.complexH_finrank_le⟩,
    ⟨pkg.planarBand.core_longitudinal W point, pkg.planarBand.redAssoc_nat f g h⟩⟩

end MasterAssembly

end ExoticS4.Annular.MatchingCocenterCyclicChainsAssembly
