module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bryce Alan Christopherson, Darian Colgrove,
   "Conditional Park--Pham Bounds under Positive Correlation", arXiv:2402.17872v3,
   https://arxiv.org/abs/2402.17872v3. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_17872.ConditionalBounds
public import Papers.arxiv_2402_17872.PermutationClass

/-!
# Examples and Joint Non-Vacuity Witnesses

Section 5 (Examples 5.1, 5.2, and 5.4) and Remark 3.4 of Christopherson & Colgrove,
*Conditional Park--Pham Bounds under Positive Correlation* (`arXiv:2402.17872v3`), together with
joint non-vacuity witnesses:
- **Remark 3.4 & Example 5.1**: `evenParitySet`, `mem_evenParitySet_iff`, `evenParitySet_nonempty`,
  `liftRight_evenParitySet_not_isUpperSet`, `liftRight_evenParitySet_not_isLowerSet`,
  `example51_nonmonotone_cond_bound`, `example51_witness`
- **Example 5.2**: `example52_poset_perm_bound`, `example52_permClass_bound`
- **Example 5.4**: `pBiasedMeasure_half_image_principalIdeal`, `example54_prob_half_eq`,
  `example54_hittingFamily_half_eq`, `example54_posCorr_half_iff`, `example54_posCorr_eventually`,
  `example54_stack_sortable_bound`
- **Joint witnesses**: `example54_witness_k2_n3`, `upper_image_poset_corollary_witness`
-/

public section
noncomputable section

namespace Papers.arxiv_2402_17872

open BooleanFunction MeasureTheory ProbabilityTheory

/-! ### Example 5.1 and Remark 3.4: Nonmonotone Independent Conditioning -/

section NonmonotoneConditioning

/-- The event $\mathcal{H} = \{T \subseteq Z : |T| \text{ is even}\}$ of even-cardinality
subsets. -/
@[expose] def evenParitySet (Z : Type*) : Set (Finset Z) := {T | Even T.card}

/-- Membership characterization for `evenParitySet`. -/
@[simp] lemma mem_evenParitySet_iff {Z : Type*} {T : Finset Z} :
    T ∈ evenParitySet Z ↔ Even T.card := Iff.rfl

/-- `evenParitySet Z` is nonempty (contains `∅`). -/
lemma evenParitySet_nonempty (Z : Type*) : (evenParitySet Z).Nonempty := ⟨∅, by simp⟩

/-- When `Z` is nonempty, `liftRight (evenParitySet Z)` is not an upper set. -/
lemma liftRight_evenParitySet_not_isUpperSet {Y Z : Type*} [Nonempty Z] :
    ¬ IsUpperSet (liftRight (Y := Y) (evenParitySet Z)) := by
  intro hUp
  obtain ⟨z⟩ := ‹Nonempty Z›
  have hEmpty : (∅ : Finset (Y ⊕ Z)) ∈ liftRight (Y := Y) (evenParitySet Z) := by simp
  have hSing := hUp (Finset.empty_subset {Sum.inr z}) hEmpty
  rw [mem_liftRight_iff, mem_evenParitySet_iff,
    show ({Sum.inr z} : Finset (Y ⊕ Z)).preimage Sum.inr Sum.inr_injective.injOn = {z} by
      ext w; simp,
    Finset.card_singleton] at hSing
  exact Nat.not_even_one hSing

/-- When `2 ≤ Fintype.card Z`, `liftRight (evenParitySet Z)` is not a lower set. -/
lemma liftRight_evenParitySet_not_isLowerSet {Y Z : Type*} [Fintype Z]
    (hZ : 2 ≤ Fintype.card Z) :
    ¬ IsLowerSet (liftRight (Y := Y) (evenParitySet Z)) := by
  let _ := Classical.decEq Y; let _ := Classical.decEq Z
  intro hLow
  have _ : Nontrivial Z := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨z₁, z₂, hne⟩ := exists_pair_ne Z
  have hPair : ({Sum.inr z₁, Sum.inr z₂} : Finset (Y ⊕ Z)) ∈
      liftRight (Y := Y) (evenParitySet Z) := by
    rw [mem_liftRight_iff, mem_evenParitySet_iff,
      show ({Sum.inr z₁, Sum.inr z₂} : Finset (Y ⊕ Z)).preimage Sum.inr
        Sum.inr_injective.injOn = {z₁, z₂} by ext w; simp, Finset.card_pair hne]
    exact even_two
  have hSub : ({Sum.inr z₁} : Finset (Y ⊕ Z)) ≤ {Sum.inr z₁, Sum.inr z₂} := by
    intro x hx; simp only [Finset.mem_singleton] at hx; simp [hx]
  have hSing := hLow hSub hPair
  rw [mem_liftRight_iff, mem_evenParitySet_iff,
    show ({Sum.inr z₁} : Finset (Y ⊕ Z)).preimage Sum.inr Sum.inr_injective.injOn = {z₁} by
      ext w; simp, Finset.card_singleton] at hSing
  exact Nat.not_even_one hSing

/-- Example 5.1: independent-coordinate conditional Park–Pham bound for the nonmonotone
even-parity conditioning event on $Z$. -/
theorem example51_nonmonotone_cond_bound {Y Z : Type*} [Fintype Y] [Fintype Z]
    {𝒢 : Set (Finset Y)} (h𝒢 : IsNontrivialUpperSet 𝒢) {p ε : ℝ}
    (hp : p ∈ Set.Ioo (0 : ℝ) 1) (hε : ε ∈ Set.Ioo (0 : ℝ) 1)
    (hpGt : 48 * expectationThreshold (liftLeft (Z := Z) 𝒢) *
      Real.logb 2 ((maxMinimalCard (liftLeft (Z := Z) 𝒢) : ℝ) / ε) < p) :
    1 - ε < (@ProbabilityTheory.cond (Finset (Y ⊕ Z)) ⊤
      (pBiasedProbMeasure p (Set.Ioo_subset_Icc_self hp))
      (liftRight (Y := Y) (evenParitySet Z)) (liftLeft (Z := Z) 𝒢)).toReal :=
  independent_coordinate_conditioning h𝒢 (evenParitySet_nonempty Z) hp hε hpGt

/-- Concrete joint non-vacuity witness for Example 5.1 and Remark 3.4 with `Y = Fin 100`,
`Z = Fin 2`, `p = 1 / 2`, and `ε = 1 / 2`. -/
theorem example51_witness :
    let Y := Fin 100; let Z := Fin 2
    let 𝒢 : Set (Finset Y) := hittingFamily (Finset.univ : Finset Y)
    let ℱ : Set (Finset (Y ⊕ Z)) := liftLeft (Z := Z) 𝒢
    let B : Set (Finset (Y ⊕ Z)) := liftRight (Y := Y) (evenParitySet Z)
    IsNontrivialUpperSet 𝒢 ∧ ¬ IsUpperSet B ∧ ¬ IsLowerSet B ∧
      48 * expectationThreshold ℱ * Real.logb 2 ((maxMinimalCard ℱ : ℝ) / (1 / 2)) < 1 / 2 ∧
      (1 / 2 : ℝ) < (@ProbabilityTheory.cond (Finset (Y ⊕ Z)) ⊤
        (pBiasedProbMeasure (1 / 2) ⟨by norm_num, by norm_num⟩) B ℱ).toReal := by
  intro Y Z 𝒢 ℱ B
  have h𝒢 : IsNontrivialUpperSet 𝒢 := isNontrivialUpperSet_hittingFamily Finset.univ_nonempty
  have hNotUp : ¬ IsUpperSet B := liftRight_evenParitySet_not_isUpperSet
  have hNotLow : ¬ IsLowerSet B :=
    liftRight_evenParitySet_not_isLowerSet (by decide : 2 ≤ Fintype.card Z)
  let T : Finset (Y ⊕ Z) := Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩
  have hℱEq : ℱ = hittingFamily T := by
    ext S
    simp only [ℱ, 𝒢, T, mem_liftLeft_iff, mem_hittingFamily_iff, Finset.mem_preimage,
      Finset.mem_univ, true_and, Finset.mem_map, Function.Embedding.coeFn_mk]
    exact ⟨fun ⟨y, hy⟩ ↦ ⟨Sum.inl y, ⟨y, rfl⟩, hy⟩, fun ⟨x, ⟨y, hyEq⟩, hxS⟩ ↦ ⟨y, hyEq ▸ hxS⟩⟩
  have hTNe : T.Nonempty := ⟨Sum.inl 0, Finset.mem_map_of_mem _ (Finset.mem_univ 0)⟩
  have hTCard : T.card = 100 := by simp [T, Y]
  have hBound :
      48 * expectationThreshold ℱ * Real.logb 2 ((maxMinimalCard ℱ : ℝ) / (1 / 2)) < 1 / 2 := by
    rw [hℱEq, expectationThreshold_hittingFamily hTNe, maxMinimalCard_hittingFamily hTNe, hTCard]
    rw [show ((1 : ℕ) : ℝ) / (1 / 2 : ℝ) = 2 by norm_num, Real.logb_self_eq_one one_lt_two]
    norm_num
  have hCond :
      (1 / 2 : ℝ) < (@ProbabilityTheory.cond (Finset (Y ⊕ Z)) ⊤
        (pBiasedProbMeasure (1 / 2) ⟨by norm_num, by norm_num⟩) B ℱ).toReal := by
    simpa only [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] using
      example51_nonmonotone_cond_bound (Z := Z) h𝒢
        (⟨by norm_num, by norm_num⟩ : (1 / 2 : ℝ) ∈ Set.Ioo 0 1)
        (⟨by norm_num, by norm_num⟩ : (1 / 2 : ℝ) ∈ Set.Ioo 0 1) hBound
  exact ⟨h𝒢, hNotUp, hNotLow, hBound, hCond⟩

end NonmonotoneConditioning

/-! ### Example 5.2: Permutation Pattern Classes -/

section PermutationExample

/-- Example 5.2 (general finite-poset form): for a nonempty upper set `U` in a finite poset `P`
with minimal elements `M`, positive correlation of `hittingFamily M` with
`range (Order.principalIdealEmbedding P)` and `(24 / |M|) * log₂(1 / ε) < p` imply
`1 - ε < ν_p(U)`. -/
theorem example52_poset_perm_bound {P : Type*} [PartialOrder P] [Fintype P]
    (U : UpperSet P) (hU : (U : Set P).Nonempty)
    {p ε : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) (hε : ε ∈ Set.Ioo (0 : ℝ) 1)
    (hCorr : PositivelyCorrelated p (hittingFamily (posetMinimalElements (U : Set P)))
      (Set.range (Order.principalIdealEmbedding P)))
    (hpGt : (24 / ((posetMinimalElements (U : Set P)).card : ℝ)) * Real.logb 2 (1 / ε) < p) :
    1 - ε < (inducedPosetMeasure (Order.principalIdealEmbedding P)
      (Order.principalIdealEmbedding P).injective hp ⟨hU.some⟩ (U : Set P)).toReal := by
  have hpGt' :
      48 * expectationThreshold (hittingFamily (posetMinimalElements (U : Set P))) *
        Real.logb 2
          ((maxMinimalCard (hittingFamily (posetMinimalElements (U : Set P))) : ℝ) / ε) < p := by
    rw [expectationThreshold_hittingFamily_posetMinimal U hU,
      maxMinimalCard_hittingFamily_posetMinimal U hU, Nat.cast_one]
    simpa only [show ∀ x : ℝ, 48 * (1 / (2 * x)) = 24 / x from fun x ↦ by ring] using hpGt
  exact boolean_lift_theorem hp ⟨hU.some⟩ (Order.principalIdealEmbedding P)
    (Order.principalIdealEmbedding P).injective (U : Set P)
    (isNontrivialUpperSet_hittingFamily_posetMinimal U hU)
    (hittingFamily_posetMinimal_inter_range_principalIdeal U) hCorr hε hpGt'

/-- Example 5.2 (truncated permutation class `C_{\le n}`): hitting-family reduction, parameter
identities `ℓ(ℰ_M) = 1` and `q(ℰ_M) = 1 / (2|M|)`, and conditional Park–Pham bound. -/
theorem example52_permClass_bound (C : Set PatternPerm) (n : ℕ)
    (U : UpperSet {σ : WithBot PatternPerm // σ ∈ truncPermClass C n})
    (hU : (U : Set {σ : WithBot PatternPerm // σ ∈ truncPermClass C n}).Nonempty) :
    let P := {σ : WithBot PatternPerm // σ ∈ truncPermClass C n}
    let M := posetMinimalElements (U : Set P)
    IsNontrivialUpperSet (hittingFamily M) ∧
      hittingFamily M ∩ Set.range (Order.principalIdealEmbedding P) =
        (Order.principalIdealEmbedding P) '' (U : Set P) ∧
      maxMinimalCard (hittingFamily M) = 1 ∧
      expectationThreshold (hittingFamily M) = 1 / (2 * (M.card : ℝ)) ∧
      ∀ {p ε : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1), ε ∈ Set.Ioo (0 : ℝ) 1 →
        PositivelyCorrelated p (hittingFamily M) (Set.range (Order.principalIdealEmbedding P)) →
        (24 / (M.card : ℝ)) * Real.logb 2 (1 / ε) < p →
        1 - ε < (inducedPosetMeasure (Order.principalIdealEmbedding P)
          (Order.principalIdealEmbedding P).injective hp ⟨hU.some⟩ (U : Set P)).toReal := by
  intro P M
  refine ⟨isNontrivialUpperSet_hittingFamily_posetMinimal U hU,
    hittingFamily_posetMinimal_inter_range_principalIdeal U,
    maxMinimalCard_hittingFamily_posetMinimal U hU,
    expectationThreshold_hittingFamily_posetMinimal U hU, ?_⟩
  exact fun hp hε hCorr hpGt ↦ example52_poset_perm_bound U hU hp hε hCorr hpGt

end PermutationExample

/-! ### Example 5.4: Stack-Sortable Permutations $\mathrm{Av}(231)$ -/

section StackSortableExample

private lemma catalan_pos : ∀ n : ℕ, 0 < catalan n
  | 0 => by simp [catalan_zero]
  | n + 1 => by
    rw [catalan_succ]
    have h0 : 0 < catalan 0 * catalan n := mul_pos (by simp [catalan_zero]) (catalan_pos n)
    have hLe := Finset.single_le_sum (f := fun i : Fin (n + 1) ↦ catalan i * catalan (n - i))
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ (0 : Fin (n + 1)))
    simpa using h0.trans_le hLe

/-- At $p = 1/2$, the $p$-biased measure of `(Order.principalIdealEmbedding Q) '' S` is
`|S| / 2 ^ |Q|`. -/
lemma pBiasedMeasure_half_image_principalIdeal {Q : Type*} [PartialOrder Q] [Fintype Q]
    (S : Set Q) [DecidablePred (· ∈ S)] :
    pBiasedMeasure (1 / 2 : ℝ) ((Order.principalIdealEmbedding Q) '' S) =
      ((Finset.univ.filter (· ∈ S)).card : ℝ) / (2 : ℝ) ^ Fintype.card Q := by
  let _ : DecidablePred (· ∈ (Order.principalIdealEmbedding Q) '' S) := Classical.decPred _
  rw [pBiasedMeasure_half]
  have hFilter :
      Finset.univ.filter (· ∈ (Order.principalIdealEmbedding Q) '' S) =
        (Finset.univ.filter (· ∈ S)).map
          ⟨Order.principalIdealEmbedding Q, (Order.principalIdealEmbedding Q).injective⟩ := by
    ext T
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Function.Embedding.coeFn_mk, Set.mem_image]
  rw [hFilter, Finset.card_map]

/-- Exact probability $\nu_{1/2}(\mathcal{U}_{k,n}) = \frac{\sum_{r=k}^n \mathrm{Cat}_r}
{\sum_{r=0}^n \mathrm{Cat}_r}$ in $\mathrm{Av}(231)_{\le n}$. -/
theorem example54_prob_half_eq {k n : ℕ} (hk : 1 ≤ k) :
    (inducedPosetMeasure
      (Order.principalIdealEmbedding
        {σ : WithBot PatternPerm // σ ∈ truncPermClass av231Class n})
      (Order.principalIdealEmbedding _).injective (p := 1 / 2) ⟨by norm_num, by norm_num⟩
      ⟨⟨⊥, bot_mem_truncPermClass _ _⟩⟩
      (av231UpperSet k n :
        Set {σ : WithBot PatternPerm // σ ∈ truncPermClass av231Class n})).toReal =
      (∑ r ∈ Finset.Icc k n, (catalan r : ℝ)) /
        (∑ r ∈ Finset.range (n + 1), (catalan r : ℝ)) := by
  let P := {σ : WithBot PatternPerm // σ ∈ truncPermClass av231Class n}
  rw [rv_conversion, pBiasedProbMeasure_cond_apply_toReal,
    Set.inter_eq_left.mpr (Set.image_subset_range _ _),
    pBiasedMeasure_half_image_principalIdeal (av231UpperSet k n : Set P),
    show Set.range (Order.principalIdealEmbedding P) =
        (Order.principalIdealEmbedding P) '' (Set.univ : Set P) from
      Set.image_univ.symm,
    pBiasedMeasure_half_image_principalIdeal (Set.univ : Set P),
    div_div_div_cancel_right₀ (by positivity : ((2 : ℝ) ^ Fintype.card P) ≠ 0)]
  have hNum :
      (Finset.univ.filter (· ∈ (av231UpperSet k n : Set P))).card =
        ∑ r ∈ Finset.Icc k n, catalan r := by
    simpa only [SetLike.mem_coe] using card_av231UpperSet (n := n) hk
  have hDen :
      (Finset.univ.filter (· ∈ (Set.univ : Set P))).card =
        ∑ r ∈ Finset.range (n + 1), catalan r := by
    dsimp only [P]
    simp only [Set.mem_univ, Finset.filter_true, Finset.card_univ, Fintype.card_coe]
    exact card_truncPermClass_av231 n
  rw [hNum, hDen]; push_cast; rfl

/-- At $p = 1/2$, $\mu_{1/2}(\mathcal{E}_M) = 1 - (1/2)^{\mathrm{Cat}_k}$. -/
theorem example54_hittingFamily_half_eq {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    pBiasedMeasure (1 / 2 : ℝ)
      (hittingFamily (posetMinimalElements (av231UpperSet k n :
        Set {σ : WithBot PatternPerm // σ ∈ truncPermClass av231Class n}))) =
      1 - (1 / 2 : ℝ) ^ catalan k := by
  rw [pBiasedMeasure_hittingFamily, card_posetMinimalElements_av231UpperSet hk hkn]
  norm_num

/-- Positive correlation at $p = 1/2$ in $\mathrm{Av}(231)_{\le n}$ holds if and only if
$\sum_{r=0}^{k-1} \mathrm{Cat}_r \le 2^{-\mathrm{Cat}_k} \sum_{r=0}^n \mathrm{Cat}_r$. -/
theorem example54_posCorr_half_iff {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    PositivelyCorrelated (1 / 2)
      (hittingFamily (posetMinimalElements (av231UpperSet k n :
        Set {σ : WithBot PatternPerm // σ ∈ truncPermClass av231Class n})))
      (Set.range (Order.principalIdealEmbedding
        {σ : WithBot PatternPerm // σ ∈ truncPermClass av231Class n})) ↔
      (∑ r ∈ Finset.range k, (catalan r : ℝ)) ≤
        (2 : ℝ) ^ (-(catalan k : ℝ)) * (∑ r ∈ Finset.range (n + 1), (catalan r : ℝ)) := by
  let P := {σ : WithBot PatternPerm // σ ∈ truncPermClass av231Class n}
  let U := av231UpperSet k n
  let M := posetMinimalElements (U : Set P)
  have hBPos : 0 < pBiasedMeasure (1 / 2 : ℝ) (Set.range (Order.principalIdealEmbedding P)) :=
    pBiasedMeasure_pos_of_nonempty ⟨by norm_num, by norm_num⟩
      ⟨Order.principalIdealEmbedding P ⟨⊥, bot_mem_truncPermClass _ _⟩,
        ⟨⊥, bot_mem_truncPermClass _ _⟩, rfl⟩
  have hCut :
      hittingFamily M ∩ Set.range (Order.principalIdealEmbedding P) =
        (Order.principalIdealEmbedding P) '' (U : Set P) :=
    hittingFamily_posetMinimal_inter_range_principalIdeal U
  have hProb :
      pBiasedMeasure (1 / 2 : ℝ) ((Order.principalIdealEmbedding P) '' (U : Set P)) /
          pBiasedMeasure (1 / 2 : ℝ) (Set.range (Order.principalIdealEmbedding P)) =
        (∑ r ∈ Finset.Icc k n, (catalan r : ℝ)) /
          (∑ r ∈ Finset.range (n + 1), (catalan r : ℝ)) := by
    have hEq :
        pBiasedMeasure (1 / 2 : ℝ) ((Order.principalIdealEmbedding P) '' (U : Set P)) =
          pBiasedMeasure (1 / 2 : ℝ)
            ((Order.principalIdealEmbedding P) '' (U : Set P) ∩
              Set.range (Order.principalIdealEmbedding P)) := by
      rw [Set.inter_eq_left.mpr (Set.image_subset_range _ _)]
    rw [hEq, ← pBiasedProbMeasure_cond_apply_toReal (1 / 2 : ℝ)
        (⟨by norm_num, by norm_num⟩ : (1 / 2 : ℝ) ∈ Set.Icc 0 1)
        ((Order.principalIdealEmbedding P) '' (U : Set P))
        (Set.range (Order.principalIdealEmbedding P)),
      ← rv_conversion (Order.principalIdealEmbedding P)
        (Order.principalIdealEmbedding P).injective
        (⟨by norm_num, by norm_num⟩ : (1 / 2 : ℝ) ∈ Set.Ioo 0 1)
        ⟨⟨⊥, bot_mem_truncPermClass _ _⟩⟩ (U : Set P)]
    exact example54_prob_half_eq hk
  have hPow : (1 / 2 : ℝ) ^ catalan k = (2 : ℝ) ^ (-(catalan k : ℝ)) := by
    rw [one_div, inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg (by norm_num)]
  have hSumSplit :
      ∑ r ∈ Finset.range (n + 1), (catalan r : ℝ) =
        (∑ r ∈ Finset.range k, (catalan r : ℝ)) + (∑ r ∈ Finset.Icc k n, (catalan r : ℝ)) := by
    have hDisj : Disjoint (Finset.range k) (Finset.Icc k n) :=
      Finset.disjoint_left.mpr fun r h1 h2 ↦ by
        rw [Finset.mem_range] at h1; rw [Finset.mem_Icc] at h2; omega
    have hUnion : Finset.range (n + 1) = Finset.range k ∪ Finset.Icc k n := by
      ext r; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Icc]; omega
    rw [hUnion, Finset.sum_union hDisj]
  have hSumPos : 0 < ∑ r ∈ Finset.range (n + 1), (catalan r : ℝ) :=
    lt_of_lt_of_le (by exact_mod_cast catalan_pos 0)
      (Finset.single_le_sum (f := fun r ↦ (catalan r : ℝ)) (fun r _ ↦ Nat.cast_nonneg _)
        (Finset.mem_range.mpr (Nat.succ_pos n)))
  rw [positivelyCorrelated_def, hCut, ← le_div_iff₀ hBPos, hProb,
    example54_hittingFamily_half_eq hk hkn, hPow, le_div_iff₀ hSumPos]
  constructor <;> intro h <;> linarith

/-- For every fixed `k ≥ 1`, positive correlation at `p = 1/2` holds for all sufficiently large
`n ≥ k`. -/
theorem example54_posCorr_eventually (k : ℕ) (hk : 1 ≤ k) :
    ∃ N : ℕ, k ≤ N ∧ ∀ n, N ≤ n →
      PositivelyCorrelated (1 / 2)
        (hittingFamily (posetMinimalElements (av231UpperSet k n :
          Set {σ : WithBot PatternPerm // σ ∈ truncPermClass av231Class n})))
        (Set.range (Order.principalIdealEmbedding
          {σ : WithBot PatternPerm // σ ∈ truncPermClass av231Class n})) := by
  let c : ℕ := 2 ^ catalan k * ∑ r ∈ Finset.range k, catalan r
  refine ⟨max k c, le_max_left k c, fun n hn ↦ ?_⟩
  have hkn : k ≤ n := (le_max_left k c).trans hn
  have hcn : c ≤ n := (le_max_right k c).trans hn
  rw [example54_posCorr_half_iff hk hkn]
  have hSumGe : n + 1 ≤ ∑ r ∈ Finset.range (n + 1), catalan r := by
    calc n + 1 = ∑ _r ∈ Finset.range (n + 1), 1 := by simp
      _ ≤ ∑ r ∈ Finset.range (n + 1), catalan r := Finset.sum_le_sum fun r _ ↦ catalan_pos r
  have hReal :
      (2 : ℝ) ^ catalan k * (∑ r ∈ Finset.range k, (catalan r : ℝ)) ≤
        ∑ r ∈ Finset.range (n + 1), (catalan r : ℝ) := by
    exact_mod_cast (show c ≤ n + 1 by omega).trans hSumGe
  have hPos : (0 : ℝ) < (2 : ℝ) ^ catalan k := by positivity
  calc ∑ r ∈ Finset.range k, (catalan r : ℝ)
      ≤ (∑ r ∈ Finset.range (n + 1), (catalan r : ℝ)) / (2 : ℝ) ^ catalan k :=
        (le_div_iff₀ hPos).mpr (by linarith)
    _ = (2 : ℝ) ^ (-(catalan k : ℝ)) * (∑ r ∈ Finset.range (n + 1), (catalan r : ℝ)) := by
        rw [div_eq_mul_inv, mul_comm, ← Real.rpow_natCast, ← Real.rpow_neg (by norm_num)]

/-- Example 5.4: conditional Park–Pham lower bound `ν_{1/2}(U_{k,n}) > 1 - ε` for stack-sortable
permutations when `ε > 2^(-Cat_k / 48)` and `n` is sufficiently large. -/
theorem example54_stack_sortable_bound (k : ℕ) (hk : 1 ≤ k) :
    ∃ N : ℕ, k ≤ N ∧ ∀ n, N ≤ n →
      ∀ ε ∈ Set.Ioo ((2 : ℝ) ^ (-(catalan k : ℝ) / 48)) 1,
        1 - ε < (inducedPosetMeasure
          (Order.principalIdealEmbedding
            {σ : WithBot PatternPerm // σ ∈ truncPermClass av231Class n})
          (Order.principalIdealEmbedding _).injective (p := 1 / 2) ⟨by norm_num, by norm_num⟩
          ⟨⟨⊥, bot_mem_truncPermClass _ _⟩⟩
          (av231UpperSet k n :
            Set {σ : WithBot PatternPerm // σ ∈ truncPermClass av231Class n})).toReal := by
  obtain ⟨N, hkN, hCorrAll⟩ := example54_posCorr_eventually k hk
  refine ⟨N, hkN, fun n hn ε hε ↦ ?_⟩
  have hkn : k ≤ n := hkN.trans hn
  have hεPos : 0 < ε := (by positivity : (0 : ℝ) < (2 : ℝ) ^ (-(catalan k : ℝ) / 48)).trans hε.1
  have hCatPos : (0 : ℝ) < (catalan k : ℝ) := by exact_mod_cast catalan_pos k
  have hpGt :
      (24 / ((posetMinimalElements (av231UpperSet k n :
          Set {σ : WithBot PatternPerm // σ ∈ truncPermClass av231Class n})).card : ℝ)) *
        Real.logb 2 (1 / ε) < 1 / 2 := by
    rw [card_posetMinimalElements_av231UpperSet hk hkn, one_div, Real.logb_inv]
    have hLogLt := (Real.lt_logb_iff_rpow_lt one_lt_two hεPos).mpr hε.1
    calc (24 / (catalan k : ℝ)) * (-Real.logb 2 ε)
        < (24 / (catalan k : ℝ)) * ((catalan k : ℝ) / 48) :=
          mul_lt_mul_of_pos_left (by linarith) (by positivity)
      _ = 1 / 2 := by field_simp; norm_num
  exact example52_poset_perm_bound (av231UpperSet k n) (av231UpperSet_nonempty hk hkn)
    ⟨by norm_num, by norm_num⟩ ⟨hεPos, hε.2⟩ (hCorrAll n hn) hpGt

end StackSortableExample

/-! ### Joint Non-Vacuity Witnesses -/

section NonVacuityWitnesses

/-- Concrete joint non-vacuity witness for Example 5.4 at `k = 2`, `n = 3`, `ε = 98 / 100`,
and `p = 1 / 2` (`Cat_2 = 2`, `|Av(231)_{\le 3}| = 9`). -/
theorem example54_witness_k2_n3 :
    let P := {σ : WithBot PatternPerm // σ ∈ truncPermClass av231Class 3}
    let M := posetMinimalElements (av231UpperSet 2 3 : Set P)
    PositivelyCorrelated (1 / 2) (hittingFamily M)
        (Set.range (Order.principalIdealEmbedding P)) ∧
      (2 : ℝ) ^ (-(catalan 2 : ℝ) / 48) < 98 / 100 ∧
      (1 - (98 / 100 : ℝ)) <
        (inducedPosetMeasure (Order.principalIdealEmbedding P)
          (Order.principalIdealEmbedding P).injective
          (p := 1 / 2) ⟨by norm_num, by norm_num⟩
          ⟨⟨⊥, bot_mem_truncPermClass _ _⟩⟩ (av231UpperSet 2 3 : Set P)).toReal := by
  intro P M
  have hk : (1 : ℕ) ≤ 2 := by norm_num
  have hkn : (2 : ℕ) ≤ 3 := by norm_num
  have hCorr : PositivelyCorrelated (1 / 2) (hittingFamily M)
      (Set.range (Order.principalIdealEmbedding P)) := by
    rw [example54_posCorr_half_iff hk hkn, Finset.sum_range_succ, Finset.sum_range_one,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
      catalan_zero, catalan_one, catalan_two, catalan_three]
    norm_num
  have hPowLt : (2 : ℝ) ^ (-(catalan 2 : ℝ) / 48) < 98 / 100 := by
    rw [catalan_two, Nat.cast_ofNat, show (-(2 : ℝ) / 48) = -((24 : ℝ)⁻¹) by norm_num,
      Real.rpow_neg (by norm_num), inv_lt_comm₀ (by positivity) (by norm_num)]
    have hRat : ((98 / 100 : ℝ)⁻¹) ^ (24 : ℕ) < 2 := by norm_num
    have hRpow : ((98 / 100 : ℝ)⁻¹) ^ (24 : ℕ) < ((2 : ℝ) ^ ((24 : ℝ)⁻¹)) ^ (24 : ℕ) := by
      rwa [← Real.rpow_natCast (2 ^ ((24 : ℝ)⁻¹)) 24,
        ← Real.rpow_mul (by norm_num), Nat.cast_ofNat, inv_mul_cancel₀ (by norm_num),
        Real.rpow_one]
    exact lt_of_pow_lt_pow_left₀ 24 (by positivity) hRpow
  have hpGt :
      (24 / ((posetMinimalElements (av231UpperSet 2 3 : Set P)).card : ℝ)) *
        Real.logb 2 (1 / (98 / 100 : ℝ)) < 1 / 2 := by
    rw [card_posetMinimalElements_av231UpperSet hk hkn, catalan_two, Nat.cast_ofNat,
      one_div, Real.logb_inv]
    have hLogLt : -(2 : ℝ) / 48 < Real.logb 2 (98 / 100 : ℝ) :=
      (Real.lt_logb_iff_rpow_lt one_lt_two (by norm_num)).mpr
        (by simpa only [catalan_two, Nat.cast_ofNat] using hPowLt)
    linarith
  exact ⟨hCorr, hPowLt, example52_poset_perm_bound (av231UpperSet 2 3)
    (av231UpperSet_nonempty hk hkn) ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
    hCorr hpGt⟩

/-- Concrete joint non-vacuity witness for Corollary 4.4 (`upper_image_poset_corollary`, and hence
Theorem 3.1 Harris's inequality and Remark 3.2) using `P = {S : Finset (Fin 100) // S.Nonempty}`,
`f = Subtype.val`, `U = {S | ∃ i : Fin 99, i.castSucc ∈ S.1}`, `p = 1 / 2`, and `ε = 1 / 2`. -/
theorem upper_image_poset_corollary_witness :
    let P := {S : Finset (Fin 100) // S.Nonempty}
    let f : P ↪o Finset (Fin 100) := ⟨⟨Subtype.val, Subtype.val_injective⟩, Iff.rfl⟩
    let U : UpperSet P :=
      ⟨{S : P | ∃ i : Fin 99, i.castSucc ∈ S.1}, fun _ _ hST ⟨i, hi⟩ ↦ ⟨i, hST hi⟩⟩
    let ℱ : Set (Finset (Fin 100)) :=
      (upperClosure (f '' (U : Set P)) : Set (Finset (Fin 100)))
    (U : Set P).Nonempty ∧ IsUpperSet (Set.range f) ∧ IsNontrivialUpperSet ℱ ∧
      48 * expectationThreshold ℱ * Real.logb 2 ((maxMinimalCard ℱ : ℝ) / (1 / 2)) < 1 / 2 ∧
      (1 / 2 : ℝ) <
        (inducedPosetMeasure f f.injective (p := 1 / 2) ⟨by norm_num, by norm_num⟩
          ⟨⟨{0}, Finset.singleton_nonempty 0⟩⟩ (U : Set P)).toReal := by
  intro P f U ℱ
  have hU : (U : Set P).Nonempty := ⟨⟨{0}, Finset.singleton_nonempty 0⟩, ⟨0, by simp⟩⟩
  have hImgUpper : IsUpperSet (Set.range f) := by
    rintro S T hST ⟨⟨S', hS'⟩, rfl⟩; exact ⟨⟨T, hS'.mono hST⟩, rfl⟩
  let H : Finset (Fin 100) := Finset.univ.image Fin.castSucc
  have hℱEq : ℱ = hittingFamily H := by
    ext T
    simp only [ℱ, H, SetLike.mem_coe, mem_upperClosure, Set.mem_image, mem_hittingFamily_iff,
      Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨_, ⟨S, ⟨i, hi⟩, rfl⟩, hST⟩
      exact ⟨i.castSucc, ⟨i, rfl⟩, hST hi⟩
    · rintro ⟨x, ⟨i, rfl⟩, hxT⟩
      exact ⟨{i.castSucc}, ⟨⟨{i.castSucc}, Finset.singleton_nonempty _⟩, ⟨i, by simp⟩, rfl⟩,
        Finset.singleton_subset_iff.mpr hxT⟩
  have hHNe : H.Nonempty := ⟨(0 : Fin 99).castSucc, Finset.mem_image_of_mem _ (Finset.mem_univ 0)⟩
  have hHCard : H.card = 99 := by
    rw [Finset.card_image_of_injective _ (Fin.castSucc_injective 99), Finset.card_fin]
  have hℱ : IsNontrivialUpperSet ℱ := hℱEq ▸ isNontrivialUpperSet_hittingFamily hHNe
  have hBound :
      48 * expectationThreshold ℱ * Real.logb 2 ((maxMinimalCard ℱ : ℝ) / (1 / 2)) < 1 / 2 := by
    rw [hℱEq, expectationThreshold_hittingFamily hHNe, maxMinimalCard_hittingFamily hHNe, hHCard,
      show ((1 : ℕ) : ℝ) / (1 / 2 : ℝ) = 2 by norm_num, Real.logb_self_eq_one one_lt_two]
    norm_num
  have hRes :
      (1 / 2 : ℝ) <
        (inducedPosetMeasure f f.injective (p := 1 / 2) ⟨by norm_num, by norm_num⟩
          ⟨⟨{0}, Finset.singleton_nonempty 0⟩⟩ (U : Set P)).toReal := by
    simpa only [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] using
      upper_image_poset_corollary U hU f hImgUpper hℱ
        (⟨by norm_num, by norm_num⟩ : (1 / 2 : ℝ) ∈ Set.Ioo 0 1)
        (⟨by norm_num, by norm_num⟩ : (1 / 2 : ℝ) ∈ Set.Ioo 0 1) hBound
  exact ⟨hU, hImgUpper, hℱ, hBound, hRes⟩

end NonVacuityWitnesses

end Papers.arxiv_2402_17872
