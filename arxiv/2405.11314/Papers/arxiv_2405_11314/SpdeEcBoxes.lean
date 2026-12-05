module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yvain Bruned, Yingtong Hou, "Multi-indices
   coproducts from ODEs to singular SPDEs", arXiv:2405.11314, https://arxiv.org/abs/2405.11314,
   DOI: https://doi.org/10.1090/tran/9411. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_11314.SpdeInsertion

/-!
# Finite Combinatorial Boxes for the SPDE Extraction-Contraction Coproduct `Δ⁻`

Formalization of the bigrading finiteness boxes for the SPDE extraction-contraction coproduct
`Δ⁻` in Section 5.3 of Y. Bruned and Y. Hou, *Multi-indices coproducts from ODEs to singular
SPDEs* (`arXiv:2405.11314`), under standard Lean axioms:

1. **Support monotonicity and coordinate bounds under `spdeWordOp`**:
   `spdeSetMaxNCoord`, `spdeWordOp_support_rel`.
2. **Finite populated multi-index and forest boxes without `[Fintype L]`**:
   `spdeEcPopulatedBox`, `spdeEcForestsOfNorm`, `spdeEcPopTuplesOfNorm`, and vanishing outside the
   box (`spdePair_prod_spdeWordOp_eq_zero_of_notMem_forests`).
-/

public section

namespace Papers.arxiv_2405_11314.Spde

open MvPolynomial

/-! ### 1. Support Bounds Under `spdeWordOp` and Finite Combinatorial Boxes -/

section EcBoxes

private lemma finsupp_finset_sum_apply {ι α M : Type*} [AddCommMonoid M]
    (s : Finset ι) (g : ι → α →₀ M) (a : α) : (∑ i ∈ s, g i) a = ∑ i ∈ s, g i a := by
  classical induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, Finsupp.add_apply, Finset.sum_insert hi, ih]

private lemma sum_single_inj_apply {ι α : Type*} [Fintype ι] [DecidableEq α]
    (emb : ι → α) (hemb : Function.Injective emb) (g : ι → ℕ) (a : α) :
    (∑ i : ι, Finsupp.single (emb i) (g i)) a =
      if h : ∃ i, emb i = a then g h.choose else 0 := by
  classical rw [finsupp_finset_sum_apply]; split_ifs with ha
  · rw [Finset.sum_eq_single ha.choose (fun j _ hj ↦ Finsupp.single_eq_of_ne fun h ↦
      hj (hemb (h.symm.trans ha.choose_spec.symm))) (fun h ↦ absurd (Finset.mem_univ _) h),
      ha.choose_spec, Finsupp.single_eq_same]
  · exact Finset.sum_eq_zero fun j _ ↦ Finsupp.single_eq_of_ne fun h ↦ ha ⟨j, h.symm⟩

private lemma le_spdeNorm_of_mem {L : Type*} {d : ℕ} {β : (L × CanonWord d) →₀ ℕ}
    (x : L × CanonWord d) : β x ≤ spdeNorm β := by
  rw [spdeNorm_def]; exact Finsupp.le_degree x β

private lemma spdeCoordB_def {L : Type*} {d : ℕ} (i : Fin (d + 1)) (γ : (L × CanonWord d) →₀ ℕ) :
    spdeCoordB i γ = γ.sum fun x r ↦ r * x.2.1 i := rfl

private lemma orderedDecompositions_congr {σ : Type*} (d₁ d₂ : DecidableEq σ) (n : ℕ)
    (β : σ →₀ ℕ) :
    @Finsupp.orderedDecompositions σ d₁ n β = @Finsupp.orderedDecompositions σ d₂ n β := by
  ext; simp only [Finsupp.mem_orderedDecompositions]

private lemma mem_support_linearMap_apply {σ R : Type*} [CommSemiring R]
    (T : MvPolynomial σ R →ₗ[R] MvPolynomial σ R) {p : MvPolynomial σ R} {γ : σ →₀ ℕ}
    (hγ : γ ∈ (T p).support) :
    ∃ δ ∈ p.support, γ ∈ (T (monomial δ (p.coeff δ))).support := by
  classical
  have hγ' : γ ∈ (∑ δ ∈ p.support, T (monomial δ (p.coeff δ))).support := by
    rwa [← map_sum, ← p.as_sum]
  exact Finset.mem_biUnion.mp (support_sum hγ')

private lemma support_pow_rel {σ R : Type*} [CommSemiring R]
    (T : MvPolynomial σ R →ₗ[R] MvPolynomial σ R) (P : (σ →₀ ℕ) → (σ →₀ ℕ) → Prop)
    (hrefl : ∀ δ, P δ δ) (htrans : ∀ α β γ, P α β → P β γ → P α γ)
    (hstep : ∀ δ a γ, γ ∈ (T (monomial δ a)).support → P δ γ) :
    ∀ k δ a γ, γ ∈ ((T ^ k) (monomial δ a)).support → P δ γ
  | 0, δ, a, γ, hγ => by
    rw [pow_zero, one_apply_eq_self] at hγ
    rw [Finset.mem_singleton.mp (support_monomial_subset hγ)]
    exact hrefl δ
  | k + 1, δ, a, γ, hγ => by
    rw [pow_succ', mul_apply_eq_comp] at hγ
    obtain ⟨η, hη, hγη⟩ := mem_support_linearMap_apply T hγ
    exact htrans δ η γ (support_pow_rel T P hrefl htrans hstep k δ a η hη) (hstep η _ γ hγη)

private lemma support_listProd_rel {σ R : Type*} [CommSemiring R]
    (P : (σ →₀ ℕ) → (σ →₀ ℕ) → Prop) (hrefl : ∀ δ, P δ δ)
    (htrans : ∀ α β γ, P α β → P β γ → P α γ) :
    ∀ (ls : List (MvPolynomial σ R →ₗ[R] MvPolynomial σ R)),
      (∀ T ∈ ls, ∀ δ a γ, γ ∈ (T (monomial δ a)).support → P δ γ) →
      ∀ δ a γ, γ ∈ (ls.prod (monomial δ a)).support → P δ γ
  | [], _, δ, a, γ, hγ => by
    rw [List.prod_nil, one_apply_eq_self] at hγ
    rw [Finset.mem_singleton.mp (support_monomial_subset hγ)]
    exact hrefl δ
  | T :: ls, hls, δ, a, γ, hγ => by
    rw [List.prod_cons, mul_apply_eq_comp] at hγ
    obtain ⟨η, hη, hγη⟩ := mem_support_linearMap_apply T hγ
    exact htrans δ η γ
      (support_listProd_rel P hrefl htrans ls (fun S hS ↦ hls S (List.mem_cons_of_mem T hS))
        δ a η hη)
      (hls T List.mem_cons_self η _ γ hγη)

private lemma support_noncommProd_pow_rel {M σ R : Type*} [CommSemiring R]
    (T : M → (MvPolynomial σ R →ₗ[R] MvPolynomial σ R)) (k : M → ℕ)
    (P : (σ →₀ ℕ) → (σ →₀ ℕ) → Prop) (hrefl : ∀ δ, P δ δ)
    (htrans : ∀ α β γ, P α β → P β γ → P α γ)
    (hstep : ∀ m δ a γ, γ ∈ (T m (monomial δ a)).support → P δ γ) :
    ∀ (s : Finset M) (hc : (↑s : Set M).Pairwise (Function.onFun Commute fun m ↦ T m ^ k m))
      {δ : σ →₀ ℕ} {a : R} {γ : σ →₀ ℕ},
      γ ∈ (s.noncommProd (fun m ↦ T m ^ k m) hc (monomial δ a)).support → P δ γ := by
  classical
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro hc δ a γ hγ
    rw [Finset.noncommProd_empty, one_apply_eq_self] at hγ
    rw [Finset.mem_singleton.mp (support_monomial_subset hγ)]
    exact hrefl δ
  | insert m s hm ih =>
    intro hc δ a γ hγ
    have hcs : (↑s : Set M).Pairwise (Function.onFun Commute fun m' ↦ T m' ^ k m') :=
      hc.mono (by intro _ h; exact Finset.mem_insert_of_mem h)
    rw [Finset.noncommProd_insert_of_notMem s m _ hc hm, mul_apply_eq_comp] at hγ
    obtain ⟨η, hη, hγη⟩ := mem_support_linearMap_apply (T m ^ k m) hγ
    exact htrans δ η γ (ih hcs hη) (support_pow_rel (T m) P hrefl htrans (hstep m) (k m) η _ γ hγη)

private lemma support_pow_coord {σ R : Type*} [CommSemiring R]
    (T : MvPolynomial σ R →ₗ[R] MvPolynomial σ R) (φ : (σ →₀ ℕ) → ℕ) (c : ℕ)
    (hstep : ∀ δ a γ, γ ∈ (T (monomial δ a)).support → φ δ ≤ φ γ + c) :
    ∀ k δ a γ, γ ∈ ((T ^ k) (monomial δ a)).support → φ δ ≤ φ γ + k * c
  | 0, δ, a, γ, hγ => by
    rw [pow_zero, one_apply_eq_self] at hγ
    rw [Finset.mem_singleton.mp (support_monomial_subset hγ)]
    omega
  | k + 1, δ, a, γ, hγ => by
    rw [pow_succ', mul_apply_eq_comp] at hγ
    obtain ⟨η, hη, hγη⟩ := mem_support_linearMap_apply T hγ
    have h1 := support_pow_coord T φ c hstep k δ a η hη
    have h2 := hstep η _ γ hγη
    rw [add_mul, one_mul]; omega

private lemma support_listProd_coord {σ R : Type*} [CommSemiring R] (φ : (σ →₀ ℕ) → ℕ) :
    ∀ (ls : List (MvPolynomial σ R →ₗ[R] MvPolynomial σ R)),
      (∀ T ∈ ls, ∀ δ a γ, γ ∈ (T (monomial δ a)).support → φ δ ≤ φ γ) →
      ∀ δ a γ, γ ∈ (ls.prod (monomial δ a)).support → φ δ ≤ φ γ
  | [], _, δ, a, γ, hγ => by
    rw [List.prod_nil, one_apply_eq_self] at hγ
    rw [Finset.mem_singleton.mp (support_monomial_subset hγ)]
  | T :: ls, hls, δ, a, γ, hγ => by
    rw [List.prod_cons, mul_apply_eq_comp] at hγ
    obtain ⟨η, hη, hγη⟩ := mem_support_linearMap_apply T hγ
    exact (support_listProd_coord φ ls (fun S hS ↦ hls S (List.mem_cons_of_mem T hS))
      δ a η hη).trans (hls T List.mem_cons_self η _ γ hγη)

private lemma support_noncommProd_pow_coord {M σ R : Type*} [CommSemiring R]
    (T : M → (MvPolynomial σ R →ₗ[R] MvPolynomial σ R)) (k : M → ℕ) (φ : (σ →₀ ℕ) → ℕ)
    (c : M → ℕ) (hstep : ∀ m δ a γ, γ ∈ (T m (monomial δ a)).support → φ δ ≤ φ γ + c m) :
    ∀ (s : Finset M) (hc : (↑s : Set M).Pairwise (Function.onFun Commute fun m ↦ T m ^ k m))
      {δ : σ →₀ ℕ} {a : R} {γ : σ →₀ ℕ},
      γ ∈ (s.noncommProd (fun m ↦ T m ^ k m) hc (monomial δ a)).support →
      φ δ ≤ φ γ + ∑ m ∈ s, k m * c m := by
  classical
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro hc δ a γ hγ
    rw [Finset.noncommProd_empty, one_apply_eq_self] at hγ
    rw [Finset.mem_singleton.mp (support_monomial_subset hγ), Finset.sum_empty, add_zero]
  | insert m s hm ih =>
    intro hc δ a γ hγ
    have hcs : (↑s : Set M).Pairwise (Function.onFun Commute fun m' ↦ T m' ^ k m') :=
      hc.mono (by intro _ h; exact Finset.mem_insert_of_mem h)
    rw [Finset.noncommProd_insert_of_notMem s m _ hc hm, mul_apply_eq_comp] at hγ
    obtain ⟨η, hη, hγη⟩ := mem_support_linearMap_apply (T m ^ k m) hγ
    have h1 := ih hcs hη
    have h2 := support_pow_coord (T m) φ (c m) (hstep m) (k m) η _ γ hγη
    rw [Finset.sum_insert hm]; omega

private lemma spdeCoordB_add {L : Type*} {d : ℕ} (i : Fin (d + 1)) (α β : (L × CanonWord d) →₀ ℕ) :
    spdeCoordB i (α + β) = spdeCoordB i α + spdeCoordB i β :=
  Finsupp.sum_add_index' (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _)

private lemma spdeCoordB_single {L : Type*} {d : ℕ} (i : Fin (d + 1)) (x : L × CanonWord d)
    (r : ℕ) : spdeCoordB i (Finsupp.single x r) = r * x.2.1 i :=
  Finsupp.sum_single_index (zero_mul _)

private lemma spdeCoordB_sub_single_add {L : Type*} {d : ℕ} (i : Fin (d + 1))
    {δ : (L × CanonWord d) →₀ ℕ} {x : L × CanonWord d} (hx : 0 < δ x) (x' : L × CanonWord d) :
    spdeCoordB i (δ - Finsupp.single x 1 + Finsupp.single x' 1) + x.2.1 i =
      spdeCoordB i δ + x'.2.1 i := by
  have hle : Finsupp.single x 1 ≤ δ := Finsupp.single_le_iff.mpr hx
  have hs := congrArg (spdeCoordB i) (tsub_add_cancel_of_le hle).symm
  simp only [spdeCoordB_add, spdeCoordB_single, one_mul] at hs ⊢
  omega

private lemma support_sub_single_add_rel {L : Type*} {d : ℕ} {δ : (L × CanonWord d) →₀ ℕ}
    {x x' : L × CanonWord d} (hx1 : x'.1 = x.1) (hx2 : x.2.2 ≤ x'.2.2) :
    ∀ y ∈ δ.support, ∃ z ∈ (δ - Finsupp.single x 1 + Finsupp.single x' 1).support,
      z.1 = y.1 ∧ y.2.2 ≤ z.2.2 := by
  classical
  intro y hy
  by_cases hyx : y = x
  · refine ⟨x', Finsupp.mem_support_iff.mpr ?_, hyx ▸ hx1, hyx ▸ hx2⟩
    rw [Finsupp.add_apply, Finsupp.single_eq_same]; omega
  · refine ⟨y, Finsupp.mem_support_iff.mpr ?_, rfl, le_rfl⟩
    rw [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply,
      ite_eq_right_iff.mpr (fun h ↦ absurd h.symm hyx), tsub_zero]
    have hypos := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hy)
    omega

private lemma spdePartial_support_rel {L R : Type*} [CommSemiring R] {d : ℕ}
    (j : Fin (d + 1)) {δ γ : (L × CanonWord d) →₀ ℕ} {a : R}
    (hγ : γ ∈ (spdePartial L R j (monomial δ a)).support) :
    (∀ i, spdeCoordB i δ ≤ spdeCoordB i γ) ∧
      (∀ y ∈ δ.support, ∃ z ∈ γ.support, z.1 = y.1 ∧ y.2.2 ≤ z.2.2) := by
  classical
  rw [spdePartial_monomial_eq_sum_elementaryShift] at hγ
  obtain ⟨x, hx, hγx⟩ := Finset.mem_biUnion.mp (support_sum hγ)
  have hxpos : 0 < δ x := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hx)
  rw [elementaryShift_monomial, ite_eq_left_iff.mpr (fun h ↦ absurd hxpos h)] at hγx
  rw [Finset.mem_singleton.mp (support_monomial_subset hγx)]
  refine ⟨fun i ↦ ?_, support_sub_single_add_rel rfl le_rfl⟩
  have hc := spdeCoordB_sub_single_add i hxpos (x.1, (x.2.1 + Pi.single j 1, x.2.2))
  dsimp only [Pi.add_apply] at hc; omega

private lemma spdeDeriv_support_rel {L R : Type*} [CommSemiring R] {d : ℕ}
    (m : Fin (d + 1) → ℕ) {δ γ : (L × CanonWord d) →₀ ℕ} {a : R}
    (hγ : γ ∈ (spdeDeriv L R m (monomial δ a)).support) :
    (∀ i, spdeCoordB i δ ≤ spdeCoordB i γ + m i) ∧
      (∀ y ∈ δ.support, ∃ z ∈ γ.support, z.1 = y.1 ∧ y.2.2 ≤ z.2.2) := by
  classical
  rw [spdeDeriv_monomial_eq_sum_elementaryShift] at hγ
  obtain ⟨x, hx, hγx⟩ := Finset.mem_biUnion.mp (support_sum hγ)
  obtain ⟨l, hl, hγl⟩ := Finset.mem_biUnion.mp (support_sum hγx)
  have hxpos : 0 < δ x := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hx)
  rw [smul_eq_C_mul, elementaryShift_monomial, ite_eq_left_iff.mpr (fun h ↦ absurd hxpos h),
    C_mul_monomial] at hγl
  rw [Finset.mem_singleton.mp (support_monomial_subset hγl)]
  obtain ⟨hlx, hlm⟩ := mem_shiftSet_iff.mp hl
  refine ⟨fun i ↦ ?_, support_sub_single_add_rel rfl fun u ↦ Nat.le_add_right _ _⟩
  have hc := spdeCoordB_sub_single_add i hxpos (x.1, (x.2.1 - l, x.2.2 + Finsupp.single (m - l) 1))
  dsimp only [Pi.sub_apply] at hc
  have h1 : l i ≤ x.2.1 i := hlx i
  have h2 : l i ≤ m i := hlm i
  omega

private lemma spdeWordOp_support_rel {L R : Type*} [CommSemiring R] {d : ℕ} (w : CanonWord d)
    {δ γ : (L × CanonWord d) →₀ ℕ} {a : R}
    (hγ : γ ∈ (spdeWordOp L R w (monomial δ a)).support) :
    (∀ i, spdeCoordB i δ ≤ spdeCoordB i γ + canonLength w * (w.2.support.sup fun m ↦ m i)) ∧
      (∀ y ∈ δ.support, ∃ z ∈ γ.support, z.1 = y.1 ∧ y.2.2 ≤ z.2.2) := by
  rw [spdeWordOp_def, LinearMap.comp_apply] at hγ
  obtain ⟨η, hη, hγη⟩ := mem_support_linearMap_apply (spdePartialPow L R w.1) hγ
  let P : ((L × CanonWord d) →₀ ℕ) → ((L × CanonWord d) →₀ ℕ) → Prop :=
    fun α β ↦ ∀ y ∈ α.support, ∃ z ∈ β.support, z.1 = y.1 ∧ y.2.2 ≤ z.2.2
  have hP_rel : ∀ α β γ, P α β → P β γ → P α γ := fun _ _ _ h1 h2 y hy ↦
    let ⟨z, hz, h11, h12⟩ := h1 y hy
    let ⟨u, hu, h21, h22⟩ := h2 z hz
    ⟨u, hu, h21.trans h11, h12.trans h22⟩
  have hpart_coord : ∀ i, spdeCoordB i η ≤ spdeCoordB i γ := fun i ↦ by
    rw [spdePartialPow_def] at hγη
    refine support_listProd_coord (spdeCoordB i) _ (fun T hT δ' a' γ' hγ' ↦ ?_) η _ γ hγη
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hT
    simpa [one_mul] using support_pow_coord (spdePartial L R j).toLinearMap (spdeCoordB i) 0
      (fun _ _ _ h ↦ (spdePartial_support_rel j h).1 i) (w.1 j) δ' a' γ' hγ'
  have hpart_rel : P η γ := by
    rw [spdePartialPow_def] at hγη
    refine support_listProd_rel P (fun _ y hy ↦ ⟨y, hy, rfl, le_rfl⟩) hP_rel _
      (fun T hT δ' a' γ' hγ' ↦ ?_) η _ γ hγη
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hT
    exact support_pow_rel (spdePartial L R j).toLinearMap P (fun _ y hy ↦ ⟨y, hy, rfl, le_rfl⟩)
      hP_rel (fun _ _ _ h ↦ (spdePartial_support_rel j h).2) (w.1 j) δ' a' γ' hγ'
  refine ⟨fun i ↦ ?_, hP_rel δ η γ (support_noncommProd_pow_rel
    (fun m ↦ (spdeDeriv L R m).toLinearMap) w.2 P (fun _ y hy ↦ ⟨y, hy, rfl, le_rfl⟩) hP_rel
    (fun m _ _ _ h ↦ (spdeDeriv_support_rel m h).2) w.2.support _ hη) hpart_rel⟩
  have hder := support_noncommProd_pow_coord (fun m ↦ (spdeDeriv L R m).toLinearMap) w.2
    (spdeCoordB i) (fun m ↦ m i) (fun m _ _ _ h ↦ (spdeDeriv_support_rel m h).1 i)
    w.2.support _ hη
  have hsum : ∑ m ∈ w.2.support, w.2 m * m i ≤
      canonLength w * (w.2.support.sup fun m ↦ m i) := by
    rw [show canonLength w = w.2.degree from rfl, Finsupp.degree_apply, Finset.sum_mul]
    exact Finset.sum_le_sum fun m hm ↦ Nat.mul_le_mul_left _ (Finset.le_sup (f := fun m ↦ m i) hm)
  have hp := hpart_coord i; omega

/-- Maximum `j`-th coordinate of any `\mathbf{n}`-letter appearing in `S_W`. -/
def spdeSetMaxNCoord {d : ℕ} (S_W : Finset (CanonWord d)) (j : Fin (d + 1)) : ℕ :=
  S_W.sup fun w ↦ w.2.support.sup fun m ↦ m j

/-- Definitional expansion of `spdeSetMaxNCoord`. -/
theorem spdeSetMaxNCoord_def {d : ℕ} (S_W : Finset (CanonWord d)) (j : Fin (d + 1)) :
    spdeSetMaxNCoord S_W j = S_W.sup fun w ↦ w.2.support.sup fun m ↦ m j := by rfl

/-- Finite variable box supporting all extraction-contraction multi-indices contributing to `β`
using words from `S_W`. -/
noncomputable def spdeEcVarBox {L : Type*} {d : ℕ} (β : (L × CanonWord d) →₀ ℕ)
    (S_W : Finset (CanonWord d)) : Finset (L × CanonWord d) := (by
  classical
  let lBox : Finset L := β.support.image Prod.fst
  let uBox : Finset (Fin (d + 1) → ℕ) := Fintype.piFinset fun j ↦
    Finset.range (spdeCoordB j β + spdeTotalN β * spdeSetMaxNCoord S_W j + 1)
  let vBox : Finset ((Fin (d + 1) → ℕ) →₀ ℕ) := β.support.biUnion fun z ↦
    (Fintype.piFinset fun m : z.2.2.support ↦ Finset.range (z.2.2 m + 1)).image
      fun c ↦ ∑ m : z.2.2.support, Finsupp.single m.1 (c m)
  exact lBox ×ˢ (uBox ×ˢ vBox))

/-- Definitional expansion of `spdeEcVarBox`. -/
theorem spdeEcVarBox_def {L : Type*} {d : ℕ} (β : (L × CanonWord d) →₀ ℕ)
    (S_W : Finset (CanonWord d)) :
    spdeEcVarBox β S_W = (by
      classical
      let lBox : Finset L := β.support.image Prod.fst
      let uBox : Finset (Fin (d + 1) → ℕ) := Fintype.piFinset fun j ↦
        Finset.range (spdeCoordB j β + spdeTotalN β * spdeSetMaxNCoord S_W j + 1)
      let vBox : Finset ((Fin (d + 1) → ℕ) →₀ ℕ) := β.support.biUnion fun z ↦
        (Fintype.piFinset fun m : z.2.2.support ↦ Finset.range (z.2.2 m + 1)).image
          fun c ↦ ∑ m : z.2.2.support, Finsupp.single m.1 (c m)
      exact lBox ×ˢ (uBox ×ˢ vBox)) := by rfl

/-- Finite box of populated multi-indices `γ : SpdePopulated L d` capable of contributing to
`β` under simultaneous word insertions from `S_W`, finite without `[Fintype L]`. -/
noncomputable def spdeEcPopulatedBox {L : Type*} {d : ℕ} (β : (L × CanonWord d) →₀ ℕ)
    (S_W : Finset (CanonWord d)) : Finset (SpdePopulated L d) := (by
  classical
  exact (((Fintype.piFinset fun _ : spdeEcVarBox β S_W ↦ Finset.range (spdeNorm β + 1)).image
    fun c ↦ ∑ y : spdeEcVarBox β S_W, Finsupp.single y.1 (c y)).filter
      (fun γ ↦ spdeNorm γ ≤ spdeNorm β)).subtype IsSpdePopulated)

/-- Definitional expansion of `spdeEcPopulatedBox`. -/
theorem spdeEcPopulatedBox_def {L : Type*} {d : ℕ} (β : (L × CanonWord d) →₀ ℕ)
    (S_W : Finset (CanonWord d)) :
    spdeEcPopulatedBox β S_W = (by
      classical
      exact (((Fintype.piFinset fun _ : spdeEcVarBox β S_W ↦ Finset.range (spdeNorm β + 1)).image
        fun c ↦ ∑ y : spdeEcVarBox β S_W, Finsupp.single y.1 (c y)).filter
          (fun γ ↦ spdeNorm γ ≤ spdeNorm β)).subtype IsSpdePopulated) := by rfl

/-- Membership characterization for `spdeEcPopulatedBox β S_W`. -/
theorem mem_spdeEcPopulatedBox_iff {L : Type*} {d : ℕ} (β : (L × CanonWord d) →₀ ℕ)
    (S_W : Finset (CanonWord d)) (γ : SpdePopulated L d) :
    γ ∈ spdeEcPopulatedBox β S_W ↔
      spdeNorm γ.1 ≤ spdeNorm β ∧
      ∀ y ∈ γ.1.support,
        (∀ j : Fin (d + 1),
          y.2.1 j ≤ spdeCoordB j β + spdeTotalN β * spdeSetMaxNCoord S_W j) ∧
        (∃ z₁ ∈ β.support, z₁.1 = y.1) ∧ (∃ z₂ ∈ β.support, y.2.2 ≤ z₂.2.2) := by
  classical
  rw [spdeEcPopulatedBox_def, Finset.mem_subtype, Finset.mem_filter, Finset.mem_image]
  refine ⟨fun ⟨⟨c, _, hc⟩, hnorm⟩ ↦ ⟨hnorm, fun y hy ↦ ?_⟩, fun ⟨hnorm, hsupp⟩ ↦ ?_⟩
  · have hy_var : y ∈ spdeEcVarBox β S_W := by
      by_contra hnot
      have h0 : γ.1 y = 0 := by
        rw [← hc, sum_single_inj_apply _ Subtype.val_injective]
        split_ifs with h
        · exact absurd (h.choose_spec ▸ h.choose.2) hnot
        · rfl
      exact Finsupp.mem_support_iff.mp hy h0
    rw [spdeEcVarBox_def] at hy_var
    obtain ⟨hy1, hy2⟩ := Finset.mem_product.mp hy_var
    obtain ⟨hy21, hy22⟩ := Finset.mem_product.mp hy2
    obtain ⟨z₁, hz₁, hz₁e⟩ := Finset.mem_image.mp hy1
    obtain ⟨z₂, hz₂, hz₂v⟩ := Finset.mem_biUnion.mp hy22
    obtain ⟨c', hc', hc'e⟩ := Finset.mem_image.mp hz₂v
    refine ⟨fun j ↦ Nat.lt_succ_iff.mp (Finset.mem_range.mp (Fintype.mem_piFinset.mp hy21 j)),
      ⟨z₁, hz₁, hz₁e⟩, ⟨z₂, hz₂, fun m ↦ ?_⟩⟩
    by_cases hm' : m ∈ z₂.2.2.support
    · have hcm : y.2.2 m = c' ⟨m, hm'⟩ := by
        rw [← hc'e, sum_single_inj_apply _ Subtype.val_injective]
        split_ifs with h
        · exact congrArg c' (Subtype.ext h.choose_spec)
        · exact absurd ⟨⟨m, hm'⟩, rfl⟩ h
      rw [hcm]
      exact Nat.lt_succ_iff.mp (Finset.mem_range.mp (Fintype.mem_piFinset.mp hc' ⟨m, hm'⟩))
    · have hm0 : y.2.2 m = 0 := by
        rw [← hc'e, sum_single_inj_apply _ Subtype.val_injective]
        split_ifs with h
        · exact absurd (h.choose_spec ▸ h.choose.2) hm'
        · rfl
      rw [hm0]
      exact Nat.zero_le _
  · refine ⟨⟨fun y ↦ γ.1 y.1, Fintype.mem_piFinset.mpr fun y ↦ Finset.mem_range.mpr
      (Nat.lt_succ_of_le ((le_spdeNorm_of_mem y.1).trans hnorm)), ?_⟩, hnorm⟩
    ext y; rw [sum_single_inj_apply _ Subtype.val_injective]; split_ifs with hy
    · exact congrArg γ.1 hy.choose_spec
    · refine (Finsupp.notMem_support_iff.mp fun hm ↦ hy ⟨⟨y, ?_⟩, rfl⟩).symm
      obtain ⟨hyu, ⟨z₁, hz₁, hz₁e⟩, ⟨z₂, hz₂, hz₂e⟩⟩ := hsupp y hm
      refine Finset.mem_product.mpr ⟨Finset.mem_image.mpr ⟨z₁, hz₁, hz₁e⟩,
        Finset.mem_product.mpr ⟨Fintype.mem_piFinset.mpr fun j ↦
          Finset.mem_range.mpr (Nat.lt_succ_of_le (hyu j)),
          Finset.mem_biUnion.mpr ⟨z₂, hz₂, Finset.mem_image.mpr
            ⟨fun m ↦ y.2.2 m.1, Fintype.mem_piFinset.mpr fun m ↦
              Finset.mem_range.mpr (Nat.lt_succ_of_le (hz₂e m.1)), ?_⟩⟩⟩⟩
      ext m; rw [sum_single_inj_apply _ Subtype.val_injective]; split_ifs with hm'
      · exact congrArg y.2.2 hm'.choose_spec
      · exact (Nat.eq_zero_of_le_zero ((hz₂e m).trans (Finsupp.notMem_support_iff.mp
          fun hmm ↦ hm' ⟨⟨m, hmm⟩, rfl⟩).le)).symm

/-- `spdeEcPopulatedBox 0 S_W = ∅`. -/
@[simp, grind =] theorem spdeEcPopulatedBox_zero {L : Type*} {d : ℕ}
    (S_W : Finset (CanonWord d)) :
    spdeEcPopulatedBox (0 : (L × CanonWord d) →₀ ℕ) S_W = ∅ := by
  ext γ; simp only [Finset.notMem_empty, iff_false]
  intro hγ
  have hnorm := ((mem_spdeEcPopulatedBox_iff 0 S_W γ).mp hγ).1
  rw [spdeNorm_zero] at hnorm
  exact (lt_of_lt_of_le γ.2.spdeNorm_pos hnorm).false

private lemma mul_spdeNorm_le_spdeTreeNorm {L : Type*} {d : ℕ} (f : SpdePopulated L d →₀ ℕ)
    (γ : SpdePopulated L d) : f γ * spdeNorm γ.1 ≤ spdeTreeNorm f := by
  by_cases hm : γ ∈ f.support
  · rw [spdeTreeNorm_def, Finsupp.sum]
    exact Finset.single_le_sum (f := fun a ↦ f a * spdeNorm a.1) (fun _ _ ↦ Nat.zero_le _) hm
  · rw [Finsupp.notMem_support_iff.mp hm, zero_mul]; exact Nat.zero_le _

/-- Finite set of all nonempty forests `f` of total norm `spdeNorm β` whose trees lie in
`spdeEcPopulatedBox β S_W`. -/
noncomputable def spdeEcForestsOfNorm {L : Type*} {d : ℕ} (β : (L × CanonWord d) →₀ ℕ)
    (S_W : Finset (CanonWord d)) : Finset (SpdePopulated L d →₀ ℕ) := (by
  classical
  exact ((Fintype.piFinset fun _ : spdeEcPopulatedBox β S_W ↦ Finset.range (spdeNorm β + 1)).image
    fun c ↦ ∑ γ : spdeEcPopulatedBox β S_W, Finsupp.single γ.1 (c γ)).filter
    fun f ↦ f ≠ 0 ∧ spdeTreeNorm f = spdeNorm β)

/-- Definitional expansion of `spdeEcForestsOfNorm`. -/
theorem spdeEcForestsOfNorm_def {L : Type*} {d : ℕ} (β : (L × CanonWord d) →₀ ℕ)
    (S_W : Finset (CanonWord d)) :
    spdeEcForestsOfNorm β S_W = (by
      classical
      exact ((Fintype.piFinset fun _ : spdeEcPopulatedBox β S_W ↦
          Finset.range (spdeNorm β + 1)).image
        fun c ↦ ∑ γ : spdeEcPopulatedBox β S_W, Finsupp.single γ.1 (c γ)).filter
        fun f ↦ f ≠ 0 ∧ spdeTreeNorm f = spdeNorm β) := by rfl

/-- Membership characterization for `spdeEcForestsOfNorm β S_W`. -/
theorem mem_spdeEcForestsOfNorm_iff {L : Type*} {d : ℕ} (β : (L × CanonWord d) →₀ ℕ)
    (S_W : Finset (CanonWord d)) (f : SpdePopulated L d →₀ ℕ) :
    f ∈ spdeEcForestsOfNorm β S_W ↔
      f ≠ 0 ∧ spdeTreeNorm f = spdeNorm β ∧ ∀ γ ∈ f.support, γ ∈ spdeEcPopulatedBox β S_W := by
  classical
  rw [spdeEcForestsOfNorm_def, Finset.mem_filter, Finset.mem_image]
  refine ⟨fun ⟨⟨c, _, hc⟩, hf0, hfnorm⟩ ↦ ⟨hf0, hfnorm, fun γ hγ ↦ ?_⟩,
    fun ⟨hf0, hfnorm, hbox⟩ ↦ ⟨⟨fun γ : spdeEcPopulatedBox β S_W ↦ f γ.1, ?_, ?_⟩, hf0, hfnorm⟩⟩
  · by_contra hnot
    have h0 : f γ = 0 := by
      rw [← hc, sum_single_inj_apply _ Subtype.val_injective]
      split_ifs with h
      · exact absurd (h.choose_spec ▸ h.choose.2) hnot
      · rfl
    exact Finsupp.mem_support_iff.mp hγ h0
  · rw [Fintype.mem_piFinset]; intro γ
    exact Finset.mem_range.mpr (lt_of_le_of_lt
      ((Nat.le_mul_of_pos_right (f γ.1) γ.1.2.spdeNorm_pos).trans
        (mul_spdeNorm_le_spdeTreeNorm f γ.1))
      (Nat.lt_succ_of_le hfnorm.le))
  · ext γ; rw [sum_single_inj_apply _ Subtype.val_injective]; split_ifs with hγ
    · exact congrArg f hγ.choose_spec
    · exact (Finsupp.notMem_support_iff.mp fun hm ↦ hγ ⟨⟨γ, hbox γ hm⟩, rfl⟩).symm

/-- `spdeEcForestsOfNorm 0 S_W = ∅`. -/
@[simp, grind =] theorem spdeEcForestsOfNorm_zero {L : Type*} {d : ℕ}
    (S_W : Finset (CanonWord d)) :
    spdeEcForestsOfNorm (0 : (L × CanonWord d) →₀ ℕ) S_W = ∅ := by
  ext f; simp only [Finset.notMem_empty, iff_false]
  intro hf
  obtain ⟨hf0, hfnorm, _⟩ := (mem_spdeEcForestsOfNorm_iff 0 S_W f).mp hf
  rw [spdeNorm_zero, spdeTreeNorm_eq_zero_iff] at hfnorm
  exact hf0 hfnorm

/-- Finite set of tuples `w : Fin n → CanonWord d` drawn from `S_W` whose base-zero product
`spdeBaseTupleMultiIndex w` is populated. -/
noncomputable def spdeEcPopTuplesOfNorm {d : ℕ} (n : ℕ) (S_W : Finset (CanonWord d)) :
    Finset (Fin n → CanonWord d) :=
  (Fintype.piFinset fun _ : Fin n ↦ S_W).filter
    fun w ↦ ∑ i : Fin n, (1 - (canonLength (w i) : ℤ)) = 1

/-- Definitional expansion of `spdeEcPopTuplesOfNorm`. -/
theorem spdeEcPopTuplesOfNorm_def {d : ℕ} (n : ℕ) (S_W : Finset (CanonWord d)) :
    spdeEcPopTuplesOfNorm n S_W = (Fintype.piFinset fun _ : Fin n ↦ S_W).filter
      fun w ↦ ∑ i : Fin n, (1 - (canonLength (w i) : ℤ)) = 1 := by rfl

/-- Membership characterization for `spdeEcPopTuplesOfNorm n S_W`. -/
@[simp, grind =] theorem mem_spdeEcPopTuplesOfNorm_iff {d n : ℕ} {S_W : Finset (CanonWord d)}
    {w : Fin n → CanonWord d} :
    w ∈ spdeEcPopTuplesOfNorm n S_W ↔
      (∀ i : Fin n, w i ∈ S_W) ∧ ∑ i : Fin n, (1 - (canonLength (w i) : ℤ)) = 1 := by
  simp [spdeEcPopTuplesOfNorm_def]

/-- Characterization of `spdeEcPopTuplesOfNorm` via `IsSpdeBaseZero`. -/
theorem mem_spdeEcPopTuplesOfNorm_iff_isSpdeBaseZero {L : Type*} [Zero L] {d n : ℕ}
    {S_W : Finset (CanonWord d)} {w : Fin n → CanonWord d} :
    w ∈ spdeEcPopTuplesOfNorm n S_W ↔
      (∀ i : Fin n, w i ∈ S_W) ∧ IsSpdeBaseZero (spdeBaseTupleMultiIndex (L := L) w) := by
  rw [mem_spdeEcPopTuplesOfNorm_iff, isSpdeBaseZero_spdeBaseTupleMultiIndex_iff]

/-- Any forest `spdeTreeOfTuple g` outside `spdeEcForestsOfNorm β S_W` pairs to `0` against
`monomial β 1` whenever `β ≠ 0` and all words `w i` lie in `S_W`. -/
theorem spdePair_prod_spdeWordOp_eq_zero_of_notMem_forests {L 𝕜 : Type*} [Field 𝕜] {d n : ℕ}
    (g : Fin n → SpdePopulated L d) (w : Fin n → CanonWord d)
    {β : (L × CanonWord d) →₀ ℕ} (hβ : β ≠ 0) {S_W : Finset (CanonWord d)}
    (hw : ∀ i : Fin n, w i ∈ S_W) (hf : spdeTreeOfTuple g ∉ spdeEcForestsOfNorm β S_W) :
    spdePair (∏ i : Fin n, spdeWordOp L 𝕜 (w i) (monomial (g i).1 1)) (monomial β 1) = 0 := by
  classical
  by_cases hp : spdePair (∏ i : Fin n, spdeWordOp L 𝕜 (w i) (monomial (g i).1 1))
      (monomial β 1) = 0
  · exact hp
  · exfalso; apply hf
    rw [spdePair_prod_monomial_one, orderedDecompositions_congr _ inferInstance n β] at hp
    have hex : ∃ hatβ ∈ Finsupp.orderedDecompositions n β,
        ∏ i : Fin n, spdePair (spdeWordOp L 𝕜 (w i) (monomial (g i).1 1))
          (monomial (hatβ i) 1) ≠ 0 := by
      by_contra hnone; push Not at hnone
      exact hp (Finset.sum_eq_zero hnone)
    have ⟨hatβ, h⟩ := hex
    have hhatβ := h.1
    have hprod := h.2
    have hhat_sum : ∑ i : Fin n, hatβ i = β :=
      Finsupp.mem_orderedDecompositions.mp hhatβ
    have hmem_supp : ∀ i : Fin n,
        hatβ i ∈ (spdeWordOp L 𝕜 (w i) (monomial (g i).1 (1 : 𝕜))).support :=
      fun i ↦ Finsupp.mem_support_iff.mpr fun h0 ↦
        (Finset.prod_ne_zero_iff.mp hprod i (Finset.mem_univ i))
          (by simp [spdePair_monomial_right, h0])
    have hn_pos : 0 < n := by
      rcases n with _ | n
      · exact absurd (by simpa using hhat_sum.symm) hβ
      · exact Nat.succ_pos n
    have hf0 : spdeTreeOfTuple g ≠ 0 := fun h0 ↦ by
      have hl := congrArg spdeTreeLength h0
      rw [spdeTreeLength_ofTuple, spdeTreeLength_zero] at hl; omega
    have hfnorm : spdeTreeNorm (spdeTreeOfTuple g) = spdeNorm β := by
      rw [spdeTreeNorm_ofTuple, ← hhat_sum, spdeNorm_sum]
      exact Finset.sum_congr rfl fun i _ ↦
        (spdeNorm_of_mem_support_spdeWordOp (w i) (hmem_supp i)).symm
    rw [mem_spdeEcForestsOfNorm_iff]
    refine ⟨hf0, hfnorm, fun γ hγ ↦ ?_⟩
    obtain ⟨i, rfl⟩ := (mem_support_spdeTreeOfTuple_iff g γ).mp hγ
    have hle_hat : hatβ i ≤ β := fun x ↦ by
      rw [← hhat_sum, finsupp_finset_sum_apply]
      exact Finset.single_le_sum (f := fun j ↦ (hatβ j) x) (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_univ i)
    have hlen_le : canonLength (w i) ≤ spdeTotalN β := by
      have hfert : spdeFertility (hatβ i) = 1 - (canonLength (w i) : ℤ) := by
        rw [spdeFertility_of_mem_support_spdeWordOp (w i) (hmem_supp i),
          (isSpdePopulated_iff _).mp (g i).2]
      rw [spdeFertility_eq_spdeNorm_sub_spdeTotalN] at hfert
      have hnpos : 1 ≤ spdeNorm (hatβ i) := by
        rw [spdeNorm_of_mem_support_spdeWordOp (w i) (hmem_supp i)]
        exact (g i).2.spdeNorm_pos
      have htot_le : spdeTotalN (hatβ i) ≤ spdeTotalN β := by
        rw [spdeTotalN_def, spdeTotalN_def, Finsupp.sum, Finsupp.sum]
        refine (Finset.sum_le_sum_of_subset_of_nonneg (Finsupp.support_mono hle_hat)
          fun _ _ _ ↦ Nat.zero_le _).trans (Finset.sum_le_sum fun y _ ↦
            Nat.mul_le_mul_right _ (hle_hat y))
      omega
    obtain ⟨hcb, hrel⟩ := spdeWordOp_support_rel (w i) (hmem_supp i)
    refine (mem_spdeEcPopulatedBox_iff β S_W (g i)).mpr ⟨?_, fun y hy ↦ ?_⟩
    · rw [← hfnorm, spdeTreeNorm_ofTuple]
      exact Finset.single_le_sum (f := fun j ↦ spdeNorm (g j).1) (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_univ i)
    · obtain ⟨z, hz, hz1, hz2⟩ := hrel y hy
      have hzβ : z ∈ β.support := Finsupp.support_mono hle_hat hz
      refine ⟨fun j ↦ ?_, ⟨z, hzβ, hz1⟩, ⟨z, hzβ, hz2⟩⟩
      have hy_cb : y.2.1 j ≤ spdeCoordB j (g i).1 := by
        rw [spdeCoordB_def, Finsupp.sum]
        have hypos : 1 ≤ (g i).1 y := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hy)
        exact (Nat.le_mul_of_pos_left _ hypos).trans
          (Finset.single_le_sum (f := fun x ↦ (g i).1 x * x.2.1 j) (fun _ _ ↦ Nat.zero_le _) hy)
      have hcb_le : spdeCoordB j (hatβ i) ≤ spdeCoordB j β := by
        rw [spdeCoordB_def, spdeCoordB_def, Finsupp.sum, Finsupp.sum]
        exact (Finset.sum_le_sum_of_subset_of_nonneg (Finsupp.support_mono hle_hat)
          fun _ _ _ ↦ Nat.zero_le _).trans (Finset.sum_le_sum fun x _ ↦
            Nat.mul_le_mul_right _ (hle_hat x))
      have hsup_le : ((w i).2.support.sup fun m ↦ m j) ≤ spdeSetMaxNCoord S_W j :=
        Finset.le_sup (f := fun w' : CanonWord d ↦ w'.2.support.sup fun m ↦ m j) (hw i)
      have hcb_i := hcb j
      have hmul := Nat.mul_le_mul hlen_le hsup_le
      omega

end EcBoxes

end Papers.arxiv_2405_11314.Spde
