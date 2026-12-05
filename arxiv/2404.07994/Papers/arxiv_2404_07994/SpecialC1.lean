module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michał Boczek, Tomasz Józefiak, Marek
   Kaluszka, Andrzej Okolewski, "The Choquet-like operator with respect to an admissible order
   as a tool for aggregating multivalued data", arXiv:2404.07994 (v1),
   https://arxiv.org/abs/2404.07994v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_07994.Aggregation
public import Papers.arxiv_2404_07994.MulOps

import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Special Cases of the Type-I Choquet-like Operator (Sections 4.1.1 and 4.1.2)

This module formalizes Sections 4.1.1 (`sec:Gdis`) and 4.1.2 (`sec:4.1.1`) of Boczek, Józefiak,
Kaluszka, and Okolewski (`arXiv:2404.07994v1`), characterizing when the Type-I Choquet-like
operator `C^I` is an `n`-ary `K`-valued aggregation function for:

1. **Dissimilarity-multiplication kernels** `G(x, b₁, b₂) = δ(b₁, b₂) ⊙ x` (Section 4.1.1):
   Corollary 4.5 (`cor:4.5`), Corollary 4.6 (unconditional on `ivUnitK`), Remark 4.7 (`rem:4.7a`,
   specialization to `(α, β)`-orders), and Corollary 4.8 (unconditional on `vvUnitK k`, `0 < k`,
   plus specialization to `lexOrderVec k`).
2. **Difference-argument kernels** `G(x, b₁, b₂) = F(x, b₁ - b₂)` (Section 4.1.2):
   Corollary 4.9 (`cor:4.9`), bounded Jensen's functional equation on `unitInterval`,
   Corollary 4.10 on `ivUnitK`, and Corollary 4.11 on `vvUnitK k` together with the real (`k = 1`)
   specialization on `realUnitK`.

All results are proved under standard Lean axioms.

## Main declarations

- `realDissimDiffCond`, `realDissimDiffCond_iff`: difference condition
  `δ(b₁, b₂) = δ(b₁, 0) - δ(b₂, 0)` for `b₂ ≤ b₁`.
- `isChoquetMonoBoundary_I_dissim_iff`, `isChoquetAggregation_I_dissim_iff`: Corollary 4.5.
- `isChoquetAggregation_I_dissim_iv_iff`, `isChoquetAggregation_I_dissim_alphaBeta_iff`:
  Corollary 4.6 and Remark 4.7.
- `isChoquetAggregation_I_dissim_vv_iff`, `isChoquetAggregation_I_dissim_lexVec_iff`:
  Corollary 4.8 and its lexicographic specialization.
- `subUnit`, `midUnit`: truncated subtraction and midpoint on `unitInterval`.
- `isChoquetMonoBoundary_I_sub_iff`, `isChoquetAggregation_I_sub_iff`: repaired Corollary 4.9.
- `bounded_jensen_unitInterval`: bounded solutions of Jensen's equation on `[0, 1]` are affine.
- `isChoquetMonoBoundary_I_sub_iv_iff`, `isChoquetAggregation_I_sub_iv_iff`: repaired
  Corollary 4.10.
- `isChoquetMonoBoundary_I_sub_vv_iff`, `isChoquetAggregation_I_sub_vv_iff`,
  `isChoquetAggregation_I_sub_real_iff`: repaired Corollary 4.11 and real specialization.

## Source correspondence

- `main.tex` (`arXiv:2404.07994v1`):
  - Section 4.1.1 (`sec:Gdis`): `cor:4.5`, Corollary 4.6, `rem:4.7a`, Corollary 4.8.
  - Section 4.1.2 (`sec:4.1.1`): `cor:4.9`, bounded Jensen equation, Corollary 4.10,
    Corollary 4.11.
- Source discrepancies: see `README.md#formalization-notes` (Items 1, 2, and 3).
-/

public section

namespace Papers.arxiv_2404_07994

section Helpers

private lemma finSum_succ_front {U : Type*} [AddCommSemigroup U] {k : ℕ}
    (f : Fin (k + 2) → U) :
    finSum (Nat.succ_pos (k + 1)) f =
      f 0 + finSum (Nat.succ_pos k) (fun i : Fin (k + 1) ↦ f i.succ) := by
  induction k with
  | zero =>
    rw [finSum_two, finSum_one]; rfl
  | succ m ih =>
    rw [finSum_succ, ih (fun i ↦ f i.castSucc), finSum_succ, add_assoc]
    rfl

private lemma chainNext_succ {k : ℕ} (b : Fin (k + 2) → unitInterval) (j : Fin (k + 1)) :
    chainNext (fun i : Fin (k + 1) ↦ b i.succ) j = chainNext b j.succ := by
  rw [chainNext_def, chainNext_def]
  by_cases h1 : j.val + 1 < k + 1
  · have h2 : j.succ.val + 1 < k + 2 := by simp only [Fin.val_succ]; omega
    simp only [h1, h2, ↓reduceDIte]
    rfl
  · have h2 : ¬ j.succ.val + 1 < k + 2 := by simp only [Fin.val_succ]; omega
    simp only [h1, h2, ↓reduceDIte]

private lemma finSum_iv_fst {n : ℕ} (hn : 0 < n) (f : Fin n → NonemptyInterval NNReal) :
    (finSum hn f).fst = ∑ i : Fin n, (f i).fst := by
  rw [finSum_eq_sum]
  exact map_sum (⟨⟨fun x : NonemptyInterval NNReal ↦ x.fst, rfl⟩, fun _ _ ↦ rfl⟩ :
    NonemptyInterval NNReal →+ NNReal) f Finset.univ

end Helpers

section DissimMul

variable {U : Type*}

/-- The difference-type condition `δ(b₁, b₂) = δ(b₁, 0) - δ(b₂, 0)` for all `b₂ ≤ b₁` in `[0, 1]`
(Section 4.1.1, equation `(rdes:1)`). -/
def realDissimDiffCond (δ : unitInterval → unitInterval → unitInterval) : Prop :=
  ∀ b₁ b₂ : unitInterval, b₂ ≤ b₁ → (δ b₁ b₂ : ℝ) = (δ b₁ 0 : ℝ) - (δ b₂ 0 : ℝ)

/-- Definitional unfolding of `realDissimDiffCond`. -/
@[simp, grind =]
lemma realDissimDiffCond_iff {δ : unitInterval → unitInterval → unitInterval} :
    realDissimDiffCond δ ↔
      ∀ b₁ b₂ : unitInterval, b₂ ≤ b₁ → (δ b₁ b₂ : ℝ) = (δ b₁ 0 : ℝ) - (δ b₂ 0 : ℝ) := by
  rfl

private lemma finSum_mul_dissim_chain_succ [AddCommSemigroup U] {K : Set U}
    {mul : NNReal → K → U} (hdist : IsMulRightDistrib mul)
    {δ : unitInterval → unitInterval → unitInterval} (hdiff : realDissimDiffCond δ) :
    ∀ {m : ℕ} (b : Fin (m + 1) → unitInterval), Antitone b → ∀ (x : K),
      finSum (Nat.succ_pos m) (fun i ↦ mul (unitInterval.toNNReal (δ (b i) (chainNext b i))) x) =
        mul (unitInterval.toNNReal (δ (b 0) 0)) x
  | 0, b, _, x => by
    rw [finSum_one]
    have hlast : (0 : Fin 1) = Fin.last 0 := rfl
    rw [hlast, chainNext_last]
  | k + 1, b, hanti, x => by
    rw [finSum_succ_front]
    have hanti' : Antitone (fun j : Fin (k + 1) ↦ b j.succ) :=
      fun i j hij ↦ hanti (Fin.succ_le_succ_iff.mpr hij)
    have htail :
        finSum (Nat.succ_pos k)
          (fun j : Fin (k + 1) ↦ mul (unitInterval.toNNReal (δ (b j.succ) (chainNext b j.succ)))
            x) =
          mul (unitInterval.toNNReal (δ (b (0 : Fin (k + 1)).succ) 0)) x := by
      simpa only [chainNext_succ] using
        finSum_mul_dissim_chain_succ hdist hdiff (fun j ↦ b j.succ) hanti' x
    rw [htail]
    have hc0 : chainNext b (0 : Fin (k + 2)) = b (0 : Fin (k + 1)).succ := by
      rw [chainNext_of_lt b 0 (by simp)]; rfl
    rw [hc0, ← (isMulRightDistrib_iff.mp hdist)]
    congr 1
    apply NNReal.coe_injective
    simp only [NNReal.coe_add, unitInterval.coe_toNNReal]
    have hle : b (0 : Fin (k + 1)).succ ≤ b 0 := hanti (Fin.zero_le _)
    have hd := hdiff (b 0) (b (0 : Fin (k + 1)).succ) hle
    linarith

private lemma finSum_mul_dissim_chain [AddCommSemigroup U] {K : Set U}
    {mul : NNReal → K → U} (hdist : IsMulRightDistrib mul)
    {δ : unitInterval → unitInterval → unitInterval} (hdiff : realDissimDiffCond δ)
    {n : ℕ} (hn : 0 < n) (b : Fin n → unitInterval) (hanti : Antitone b) (x : K) :
    finSum hn (fun i ↦ mul (unitInterval.toNNReal (δ (b i) (chainNext b i))) x) =
      mul (unitInterval.toNNReal (δ (b ⟨0, hn⟩) 0)) x := by
  cases n with
  | zero => exact absurd hn (Nat.lt_irrefl 0)
  | succ m => exact finSum_mul_dissim_chain_succ hdist hdiff b hanti x

private lemma sum_dissim_chain_succ {δ : unitInterval → unitInterval → unitInterval}
    (hdiff : realDissimDiffCond δ) :
    ∀ {m : ℕ} (b : Fin (m + 1) → unitInterval), Antitone b →
      ∑ i : Fin (m + 1), (δ (b i) (chainNext b i) : ℝ) = (δ (b 0) 0 : ℝ)
  | 0, b, _ => by
    rw [Fin.sum_univ_one]
    have hlast : (0 : Fin 1) = Fin.last 0 := rfl
    rw [hlast, chainNext_last]
  | k + 1, b, hanti => by
    rw [Fin.sum_univ_succ]
    have hanti' : Antitone (fun j : Fin (k + 1) ↦ b j.succ) :=
      fun i j hij ↦ hanti (Fin.succ_le_succ_iff.mpr hij)
    have htail :
        ∑ j : Fin (k + 1), (δ (b j.succ) (chainNext b j.succ) : ℝ) =
          (δ (b (0 : Fin (k + 1)).succ) 0 : ℝ) := by
      simpa only [chainNext_succ] using
        sum_dissim_chain_succ hdiff (fun j ↦ b j.succ) hanti'
    rw [htail]
    have hc0 : chainNext b (0 : Fin (k + 2)) = b (0 : Fin (k + 1)).succ := by
      rw [chainNext_of_lt b 0 (by simp)]; rfl
    rw [hc0]
    have hle : b (0 : Fin (k + 1)).succ ≤ b 0 := hanti (Fin.zero_le _)
    have hd := hdiff (b 0) (b (0 : Fin (k + 1)).succ) hle
    linarith

private lemma sum_dissim_chain {δ : unitInterval → unitInterval → unitInterval}
    (hdiff : realDissimDiffCond δ) {n : ℕ} (hn : 0 < n) (b : Fin n → unitInterval)
    (hanti : Antitone b) :
    ∑ i : Fin n, (δ (b i) (chainNext b i) : ℝ) = (δ (b ⟨0, hn⟩) 0 : ℝ) := by
  cases n with
  | zero => exact absurd hn (Nat.lt_irrefl 0)
  | succ m => exact sum_dissim_chain_succ hdiff b hanti

private lemma sum_toNNReal_dissim_upperSet {δ : unitInterval → unitInterval → unitInterval}
    (hδ : IsDissimilarityFun (inferInstance : LinearOrder ℝ)
      (0 : unitInterval) (1 : unitInterval) δ)
    (hdiff : realDissimDiffCond δ) {n : ℕ} (hn : 0 < n) (μ : Capacity n)
    (σ : Equiv.Perm (Fin n)) :
    ∑ i : Fin n, unitInterval.toNNReal (δ (μ (upperSet σ i)) (μ (nextUpperSet σ i))) = 1 := by
  have hδ' := isDissimilarityFun_iff.mp hδ
  let b : Fin n → unitInterval := fun i ↦ μ (upperSet σ i)
  have hb0 : b ⟨0, hn⟩ = 1 := by simp [b, upperSet_zero hn σ]
  have hanti : Antitone b := fun i j hij ↦ μ.mono (upperSet_subset_of_le σ hij)
  apply NNReal.coe_injective
  simp only [NNReal.coe_sum, unitInterval.coe_toNNReal, NNReal.coe_one]
  have hsum := sum_dissim_chain hdiff hn b hanti
  have h10 : δ 1 0 = 1 := by rw [hδ'.1 1 0, hδ'.2.1]
  have hcongr : ∑ i : Fin n, (δ (μ (upperSet σ i)) (μ (nextUpperSet σ i)) : ℝ) =
      ∑ i : Fin n, (δ (b i) (chainNext b i) : ℝ) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [chainNext_upperSet μ σ i]
  rw [hcongr, hsum, hb0, h10]
  rfl

/-- Corollary 4.5 (`cor:4.5`), monotonicity and boundary characterization for
`G(x, b₁, b₂) = δ(b₁, b₂) ⊙ x` when `3 ≤ n`. -/
theorem isChoquetMonoBoundary_I_dissim_iff [AddCommSemigroup U] {leP : PartialOrder U}
    {leA : LinearOrder U} {K : Set U} {zeroK oneK : U}
    (hK : IsBoundedSubset leP K zeroK oneK) (hadm : IsAdmissibleOrder leP leA)
    (hstrict : IsStrictOrderCompatAdd leA.toPartialOrder) {n : ℕ} (hn : 3 ≤ n)
    (mul : NNReal → K → U)
    (hmem : ∀ (c : unitInterval) (x : K), mul (unitInterval.toNNReal c) x ∈ K)
    (hmul : IsMulOp ⟨zeroK, hK.zero_mem⟩ mul) (hdist : IsMulRightDistrib mul)
    (hcancel : HasMulCancel ⟨oneK, hK.one_mem⟩ mul)
    (hcompat : IsOrderCompatMul leA.toPartialOrder mul)
    (δ : unitInterval → unitInterval → unitInterval)
    (hδ : IsDissimilarityFun (inferInstance : LinearOrder ℝ)
      (0 : unitInterval) (1 : unitInterval) δ) :
    IsChoquetMonoBoundary leA ⟨zeroK, hK.zero_mem⟩ ⟨oneK, hK.one_mem⟩ (by omega : 0 < n)
        (fun x _ b₁ b₂ ↦ ⟨mul (unitInterval.toNNReal (δ b₁ b₂)) x, hmem (δ b₁ b₂) x⟩) ↔
      realDissimDiffCond δ := by
  let zK : K := ⟨zeroK, hK.zero_mem⟩
  let oK : K := ⟨oneK, hK.one_mem⟩
  let G : K → unitInterval → unitInterval → K :=
    fun x b₁ b₂ ↦ ⟨mul (unitInterval.toNNReal (δ b₁ b₂)) x, hmem (δ b₁ b₂) x⟩
  have hδ' := isDissimilarityFun_iff.mp hδ
  have hdist' := isMulRightDistrib_iff.mp hdist
  have hmul' := isMulOp_iff.mp hmul
  have hcompat' := isOrderCompatMul_iff.mp hcompat
  have h10 : δ 1 0 = 1 := by rw [hδ'.1 1 0, hδ'.2.1]
  have hWD_of_diff : realDissimDiffCond δ →
      ∀ (x : K) (b₁ b₂ c d : unitInterval), b₂ ≤ c → c ≤ b₁ → b₂ ≤ d → d ≤ b₁ →
        (G x b₁ c : U) + (G x c b₂ : U) = (G x b₁ d : U) + (G x d b₂ : U) := by
    intro hdiff x b₁ b₂ c d hbc hcb hbd hdb
    change mul (unitInterval.toNNReal (δ b₁ c)) x + mul (unitInterval.toNNReal (δ c b₂)) x =
      mul (unitInterval.toNNReal (δ b₁ d)) x + mul (unitInterval.toNNReal (δ d b₂)) x
    rw [← hdist', ← hdist']
    congr 1
    apply NNReal.coe_injective
    simp only [NNReal.coe_add, unitInterval.coe_toNNReal]
    have h1 := hdiff b₁ c hcb
    have h2 := hdiff c b₂ hbc
    have h3 := hdiff b₁ d hdb
    have h4 := hdiff d b₂ hbd
    linarith
  have hmono : ∀ (b₁ b₂ : unitInterval), b₂ ≤ b₁ →
      IsNonDecreasingOn leA Set.univ (fun x ↦ (G x b₁ b₂ : U)) :=
    fun b₁ b₂ _ ↦ isNonDecreasingOn_iff.mpr fun x₁ x₂ _ _ hle ↦ hcompat' (δ b₁ b₂) x₁ x₂ hle
  by_cases hn4 : 4 ≤ n
  · rw [isChoquetMonoBoundary_I_ge_four_iff hK hadm hstrict hn4 G]
    constructor
    · rintro ⟨hWD, _, _, _⟩ b₁ b₂ hb
      have h := hWD oK b₁ 0 b₂ 0 unitInterval.nonneg' hb le_rfl unitInterval.nonneg'
      change mul (unitInterval.toNNReal (δ b₁ b₂)) oK + mul (unitInterval.toNNReal (δ b₂ 0)) oK =
        mul (unitInterval.toNNReal (δ b₁ 0)) oK + mul (unitInterval.toNNReal (δ 0 0)) oK at h
      rw [← hdist', ← hdist'] at h
      have hsum := mul_cancel_sum_two hstrict hdist hcancel h
      have h00 : (δ 0 0 : ℝ) = 0 := congrArg Subtype.val (hδ'.2.2.1 0)
      linarith
    · intro hdiff
      refine ⟨hWD_of_diff hdiff, hmono, ?_, ?_⟩
      · intro b hb0 hanti
        have hsum := finSum_mul_dissim_chain hdist hdiff (by omega : 0 < n) b hanti zK
        rw [hb0, h10, unitInterval.toNNReal_one, hmul'.1 zK] at hsum
        exact hsum
      · intro b hb0 hanti
        have hsum := finSum_mul_dissim_chain hdist hdiff (by omega : 0 < n) b hanti oK
        rw [hb0, h10, unitInterval.toNNReal_one, hmul'.1 oK] at hsum
        exact hsum
  · have hn3 : n = 3 := by omega
    subst hn3
    rw [isChoquetMonoBoundary_I_three_iff hK hadm hstrict G]
    constructor
    · rintro ⟨⟨_, hWD2⟩, _, _, _⟩ b₁ b₂ hb
      have h := hWD2 oK b₁ b₂ 0 hb unitInterval.nonneg'
      change mul (unitInterval.toNNReal (δ b₁ b₂)) oK + mul (unitInterval.toNNReal (δ b₂ 0)) oK =
        mul (unitInterval.toNNReal (δ b₁ 0)) oK + mul (unitInterval.toNNReal (δ 0 0)) oK at h
      rw [← hdist', ← hdist'] at h
      have hsum := mul_cancel_sum_two hstrict hdist hcancel h
      have h00 : (δ 0 0 : ℝ) = 0 := congrArg Subtype.val (hδ'.2.2.1 0)
      linarith
    · intro hdiff
      have hthree : ∀ (x : K) (b₁ b₂ : unitInterval), b₂ ≤ b₁ →
          (G x 1 b₁ : U) + (G x b₁ b₂ : U) + (G x b₂ 0 : U) = x.1 := by
        intro x b₁ b₂ hb
        let b : Fin 3 → unitInterval :=
          fun i ↦ if i.val = 0 then 1 else if i.val = 1 then b₁ else b₂
        have hanti : Antitone b := by
          intro i j hij
          have hle : i.val ≤ j.val := hij
          dsimp only [b]
          split_ifs
          all_goals first | exact le_rfl | exact unitInterval.le_one _ | exact hb | omega
        have hsum := finSum_mul_dissim_chain_succ hdist hdiff b hanti x
        rw [finSum_three] at hsum
        have hc0 : chainNext b (0 : Fin 3) = b₁ := by simp [b]
        have hc1 : chainNext b (1 : Fin 3) = b₂ := by simp [b]
        have hc2 : chainNext b (2 : Fin 3) = 0 := chainNext_last (k := 2) b
        have hb0 : b (0 : Fin 3) = 1 := by simp [b]
        have hb1 : b (1 : Fin 3) = b₁ := by simp [b]
        have hb2 : b (2 : Fin 3) = b₂ := by simp [b]
        rw [hc0, hc1, hc2, hb0, hb1, hb2, h10, unitInterval.toNNReal_one, hmul'.1 x] at hsum
        exact hsum
      refine ⟨⟨fun x b c d hbc hbd ↦
          hWD_of_diff hdiff x 1 b c d hbc (unitInterval.le_one c) hbd (unitInterval.le_one d),
        fun x b c d hcb hdb ↦
          hWD_of_diff hdiff x b 0 c d unitInterval.nonneg' hcb unitInterval.nonneg' hdb⟩,
        hmono, fun b₁ b₂ hb ↦ hthree zK b₁ b₂ hb, fun b₁ b₂ hb ↦ hthree oK b₁ b₂ hb⟩

/-- Corollary 4.5 (`cor:4.5`), repaired `K`-valued aggregation characterization for
`G(x, b₁, b₂) = δ(b₁, b₂) ⊙ x` (adjoining `ChoquetRangeClosed`). -/
theorem isChoquetAggregation_I_dissim_iff [AddCommSemigroup U] {leP : PartialOrder U}
    {leA : LinearOrder U} {K : Set U} {zeroK oneK : U}
    (hK : IsBoundedSubset leP K zeroK oneK) (hadm : IsAdmissibleOrder leP leA)
    (hstrict : IsStrictOrderCompatAdd leA.toPartialOrder) {n : ℕ} (hn : 3 ≤ n)
    (mul : NNReal → K → U)
    (hmem : ∀ (c : unitInterval) (x : K), mul (unitInterval.toNNReal c) x ∈ K)
    (hmul : IsMulOp ⟨zeroK, hK.zero_mem⟩ mul) (hdist : IsMulRightDistrib mul)
    (hcancel : HasMulCancel ⟨oneK, hK.one_mem⟩ mul)
    (hcompat : IsOrderCompatMul leA.toPartialOrder mul)
    (δ : unitInterval → unitInterval → unitInterval)
    (hδ : IsDissimilarityFun (inferInstance : LinearOrder ℝ)
      (0 : unitInterval) (1 : unitInterval) δ) :
    IsChoquetAggregation leA ⟨zeroK, hK.zero_mem⟩ ⟨oneK, hK.one_mem⟩ (by omega : 0 < n)
        (fun x _ b₁ b₂ ↦ ⟨mul (unitInterval.toNNReal (δ b₁ b₂)) x, hmem (δ b₁ b₂) x⟩) ↔
      realDissimDiffCond δ ∧
        ChoquetRangeClosed leA ⟨zeroK, hK.zero_mem⟩ (by omega : 0 < n)
          (fun x _ b₁ b₂ ↦ ⟨mul (unitInterval.toNNReal (δ b₁ b₂)) x, hmem (δ b₁ b₂) x⟩) := by
  rw [isChoquetAggregation_iff,
    isChoquetMonoBoundary_I_dissim_iff hK hadm hstrict hn mul hmem hmul hdist
      hcancel hcompat δ hδ]

/-- Corollary 4.6 (unconditional on `ivUnitK`): for `3 ≤ n`, `G(x, b₁, b₂) = δ(b₁, b₂) ⊙_iv x`
yields an `n`-ary interval-valued aggregation function w.r.t. `leA` iff `realDissimDiffCond δ`. -/
theorem isChoquetAggregation_I_dissim_iv_iff {leA : LinearOrder (NonemptyInterval NNReal)}
    (hadm : IsAdmissibleOrder intervalPartialOrder leA)
    (hstrict : IsStrictOrderCompatAdd leA.toPartialOrder)
    (hcompat : IsOrderCompatMul leA.toPartialOrder (K := ivUnitK) (fun c x ↦ ivMul c x.1))
    {n : ℕ} (hn : 3 ≤ n) (δ : unitInterval → unitInterval → unitInterval)
    (hδ : IsDissimilarityFun (inferInstance : LinearOrder ℝ)
      (0 : unitInterval) (1 : unitInterval) δ) :
    IsChoquetAggregation leA ⟨ivZero, ivZero_mem_ivUnitK⟩ ⟨ivOne, ivOne_mem_ivUnitK⟩
        (by omega : 0 < n)
        (fun x _ b₁ b₂ ↦
          ⟨ivMul (unitInterval.toNNReal (δ b₁ b₂)) x.1,
            ivMul_mem_ivUnitK (NNReal.coe_le_coe.mp (δ b₁ b₂).2.2) x.2⟩) ↔
      realDissimDiffCond δ := by
  rw [isChoquetAggregation_I_dissim_iff isBoundedSubset_ivUnitK hadm hstrict hn
    (fun c x ↦ ivMul c x.1)
    (fun c x ↦ ivMul_mem_ivUnitK (NNReal.coe_le_coe.mp c.2.2) x.2)
    isMulOp_ivMul isMulRightDistrib_ivMul hasMulCancel_ivMul hcompat δ hδ]
  refine ⟨fun h ↦ h.1, fun hdiff ↦ ⟨hdiff, choquetRangeClosed_iff.mpr fun X μ σ _ ↦ ?_⟩⟩
  rw [choquetOp_def]
  exact iv_convex_comb_mem_ivUnitK (by omega : 0 < n)
    (sum_toNNReal_dissim_upperSet hδ hdiff (by omega : 0 < n) μ σ)
    (fun i ↦ (X (σ i)).2)

/-- Remark 4.7 (`rem:4.7a`): specialization of Corollary 4.6 to any `(α, β)`-order on
`NonemptyInterval ℝ≥0`. -/
theorem isChoquetAggregation_I_dissim_alphaBeta_iff (α β : unitInterval) (hαβ : α ≠ β)
    {n : ℕ} (hn : 3 ≤ n) (δ : unitInterval → unitInterval → unitInterval)
    (hδ : IsDissimilarityFun (inferInstance : LinearOrder ℝ)
      (0 : unitInterval) (1 : unitInterval) δ) :
    IsChoquetAggregation (alphaBetaOrder α β hαβ) ⟨ivZero, ivZero_mem_ivUnitK⟩
        ⟨ivOne, ivOne_mem_ivUnitK⟩ (by omega : 0 < n)
        (fun x _ b₁ b₂ ↦
          ⟨ivMul (unitInterval.toNNReal (δ b₁ b₂)) x.1,
            ivMul_mem_ivUnitK (NNReal.coe_le_coe.mp (δ b₁ b₂).2.2) x.2⟩) ↔
      realDissimDiffCond δ :=
  isChoquetAggregation_I_dissim_iv_iff
    (isAdmissibleOrder_alphaBetaOrder α β hαβ)
    (isStrictOrderCompatAdd_alphaBetaOrder α β hαβ)
    (isOrderCompatMul_alphaBetaOrder_ivMul α β hαβ) hn δ hδ

/-- Corollary 4.8 (unconditional on `vvUnitK k` for `0 < k`): for `3 ≤ n`,
`G(x, b₁, b₂) = δ(b₁, b₂) ⊙_vv x` yields an `n`-ary vector-valued aggregation function w.r.t.
`leA` iff `realDissimDiffCond δ`. -/
theorem isChoquetAggregation_I_dissim_vv_iff {k : ℕ} (hk : 0 < k)
    {leA : LinearOrder (Fin k → NNReal)}
    (hadm : IsAdmissibleOrder (inferInstance : PartialOrder (Fin k → NNReal)) leA)
    (hstrict : IsStrictOrderCompatAdd leA.toPartialOrder)
    (hcompat : IsOrderCompatMul leA.toPartialOrder (K := vvUnitK k) (fun c x ↦ vvMul c x.1))
    {n : ℕ} (hn : 3 ≤ n) (δ : unitInterval → unitInterval → unitInterval)
    (hδ : IsDissimilarityFun (inferInstance : LinearOrder ℝ)
      (0 : unitInterval) (1 : unitInterval) δ) :
    IsChoquetAggregation leA ⟨vvZero k, vvZero_mem_vvUnitK k⟩ ⟨vvOne k, vvOne_mem_vvUnitK k⟩
        (by omega : 0 < n)
        (fun x _ b₁ b₂ ↦
          ⟨vvMul (unitInterval.toNNReal (δ b₁ b₂)) x.1,
            vvMul_mem_vvUnitK (NNReal.coe_le_coe.mp (δ b₁ b₂).2.2) x.2⟩) ↔
      realDissimDiffCond δ := by
  rw [isChoquetAggregation_I_dissim_iff (isBoundedSubset_vvUnitK k) hadm hstrict hn
    (fun c x ↦ vvMul c x.1)
    (fun c x ↦ vvMul_mem_vvUnitK (NNReal.coe_le_coe.mp c.2.2) x.2)
    (isMulOp_vvMul k) (isMulRightDistrib_vvMul k) (hasMulCancel_vvMul hk) hcompat δ hδ]
  refine ⟨fun h ↦ h.1, fun hdiff ↦ ⟨hdiff, choquetRangeClosed_iff.mpr fun X μ σ _ ↦ ?_⟩⟩
  rw [choquetOp_def]
  exact vv_convex_comb_mem_vvUnitK (by omega : 0 < n)
    (sum_toNNReal_dissim_upperSet hδ hdiff (by omega : 0 < n) μ σ)
    (fun i ↦ (X (σ i)).2)

/-- Specialization of Corollary 4.8 to the lexicographic order `lexOrderVec k`. -/
theorem isChoquetAggregation_I_dissim_lexVec_iff {k : ℕ} (hk : 0 < k)
    {n : ℕ} (hn : 3 ≤ n) (δ : unitInterval → unitInterval → unitInterval)
    (hδ : IsDissimilarityFun (inferInstance : LinearOrder ℝ)
      (0 : unitInterval) (1 : unitInterval) δ) :
    IsChoquetAggregation (lexOrderVec k) ⟨vvZero k, vvZero_mem_vvUnitK k⟩
        ⟨vvOne k, vvOne_mem_vvUnitK k⟩ (by omega : 0 < n)
        (fun x _ b₁ b₂ ↦
          ⟨vvMul (unitInterval.toNNReal (δ b₁ b₂)) x.1,
            vvMul_mem_vvUnitK (NNReal.coe_le_coe.mp (δ b₁ b₂).2.2) x.2⟩) ↔
      realDissimDiffCond δ :=
  isChoquetAggregation_I_dissim_vv_iff hk
    (isAdmissibleOrder_lexOrderVec k)
    (isStrictOrderCompatAdd_lexOrderVec k)
    (isOrderCompatMul_lexOrderVec_vvMul k) hn δ hδ

end DissimMul

section SubKernel

variable {U : Type*}

/-- Truncated difference `max (b₁ - b₂) 0` on `unitInterval`, agreeing with `b₁ - b₂` whenever
`b₂ ≤ b₁`. -/
def subUnit (b₁ b₂ : unitInterval) : unitInterval :=
  ⟨max ((b₁ : ℝ) - (b₂ : ℝ)) 0, by
    have := b₁.2.1; have := b₁.2.2; have := b₂.2.1; have := b₂.2.2
    exact ⟨le_max_right _ _, max_le (by linarith) zero_le_one⟩⟩

/-- Definitional coercion formula for `subUnit`. -/
lemma subUnit_coe (b₁ b₂ : unitInterval) :
    (subUnit b₁ b₂ : ℝ) = max ((b₁ : ℝ) - (b₂ : ℝ)) 0 := by
  rfl

/-- Coercion of `subUnit b₁ b₂` to `ℝ` when `b₂ ≤ b₁`. -/
@[simp]
lemma subUnit_coe_of_le {b₁ b₂ : unitInterval} (h : b₂ ≤ b₁) :
    (subUnit b₁ b₂ : ℝ) = (b₁ : ℝ) - (b₂ : ℝ) := by
  rw [subUnit_coe, max_eq_left]
  have h' : (b₂ : ℝ) ≤ (b₁ : ℝ) := h
  linarith

/-- Subtracting `0` leaves any element of `unitInterval` unchanged. -/
@[simp]
lemma subUnit_zero (b : unitInterval) : subUnit b 0 = b := by
  ext
  rw [subUnit_coe_of_le unitInterval.nonneg']
  simp

/-- Subtracting an element of `unitInterval` from itself gives `0`. -/
@[simp]
lemma subUnit_self (b : unitInterval) : subUnit b b = 0 := by
  ext
  rw [subUnit_coe_of_le le_rfl]
  simp

/-- Midpoint `(a + b) / 2` of two elements of `unitInterval`. -/
noncomputable def midUnit (a b : unitInterval) : unitInterval :=
  ⟨((a : ℝ) + (b : ℝ)) / 2, by
    have := a.2.1; have := a.2.2; have := b.2.1; have := b.2.2
    exact ⟨by linarith, by linarith⟩⟩

/-- Coercion of `midUnit a b` to `ℝ`. -/
@[simp]
lemma midUnit_coe (a b : unitInterval) :
    (midUnit a b : ℝ) = ((a : ℝ) + (b : ℝ)) / 2 := by
  rfl

private lemma sum_subUnit_chain_succ :
    ∀ {m : ℕ} (b : Fin (m + 1) → unitInterval), Antitone b →
      ∑ i : Fin (m + 1), (subUnit (b i) (chainNext b i) : ℝ) = (b 0 : ℝ)
  | 0, b, _ => by
    rw [Fin.sum_univ_one]
    have hlast : (0 : Fin 1) = Fin.last 0 := rfl
    rw [hlast, chainNext_last, subUnit_zero]
  | k + 1, b, hanti => by
    rw [Fin.sum_univ_succ]
    have hanti' : Antitone (fun j : Fin (k + 1) ↦ b j.succ) :=
      fun i j hij ↦ hanti (Fin.succ_le_succ_iff.mpr hij)
    have htail :
        ∑ j : Fin (k + 1), (subUnit (b j.succ) (chainNext b j.succ) : ℝ) =
          (b (0 : Fin (k + 1)).succ : ℝ) := by
      simpa only [chainNext_succ] using
        sum_subUnit_chain_succ (fun j ↦ b j.succ) hanti'
    rw [htail]
    have hc0 : chainNext b (0 : Fin (k + 2)) = b (0 : Fin (k + 1)).succ := by
      rw [chainNext_of_lt b 0 (by simp)]; rfl
    rw [hc0, subUnit_coe_of_le (hanti (Fin.zero_le _))]
    linarith

private lemma sum_subUnit_chain {n : ℕ} (hn : 0 < n) (b : Fin n → unitInterval)
    (hanti : Antitone b) :
    ∑ i : Fin n, (subUnit (b i) (chainNext b i) : ℝ) = (b ⟨0, hn⟩ : ℝ) := by
  cases n with
  | zero => exact absurd hn (Nat.lt_irrefl 0)
  | succ m => exact sum_subUnit_chain_succ b hanti

private lemma exists_chain_of_sum_eq_one {n : ℕ} (hn : 0 < n) (w : Fin n → unitInterval)
    (hw : ∑ i : Fin n, (w i : ℝ) = 1) :
    ∃ b : Fin n → unitInterval, b ⟨0, hn⟩ = 1 ∧ Antitone b ∧
      ∀ i : Fin n, subUnit (b i) (chainNext b i) = w i := by
  let b : Fin n → unitInterval := fun i ↦
    ⟨∑ j ∈ Finset.Ici i, (w j : ℝ),
      ⟨Finset.sum_nonneg fun j _ ↦ (w j).2.1,
        (Finset.sum_le_univ_sum_of_nonneg fun j ↦ (w j).2.1).trans_eq hw⟩⟩
  have hb0 : b ⟨0, hn⟩ = 1 := by
    ext
    have hIci : Finset.Ici (⟨0, hn⟩ : Fin n) = Finset.univ := by
      ext j; simp [Fin.le_def]
    simp only [b, hIci, hw, Set.Icc.coe_one]
  have hanti : Antitone b := fun i j hij ↦
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ici_subset_Ici.mpr hij)
      (fun k _ _ ↦ (w k).2.1)
  refine ⟨b, hb0, hanti, fun i ↦ ?_⟩
  ext
  have hle : chainNext b i ≤ b i := by
    rw [chainNext_def]
    split_ifs with h
    · have hij : i ≤ ⟨i.val + 1, h⟩ := by simp [Fin.le_def]
      exact hanti hij
    · exact unitInterval.nonneg'
  rw [subUnit_coe_of_le hle, chainNext_def]
  split_ifs with hi
  · have hIci : Finset.Ici i = insert i (Finset.Ici ⟨i.val + 1, hi⟩) := by
      ext k
      simp only [Finset.mem_Ici, Finset.mem_insert, Fin.le_def, Fin.ext_iff]
      omega
    have hnotmem : i ∉ Finset.Ici (⟨i.val + 1, hi⟩ : Fin n) := by
      simp [Fin.le_def]
    have hsum : (b i : ℝ) = (w i : ℝ) + (b ⟨i.val + 1, hi⟩ : ℝ) := by
      simp only [b, hIci, Finset.sum_insert hnotmem]
    linarith
  · have hIci : Finset.Ici i = {i} := by
      ext k
      simp only [Finset.mem_Ici, Finset.mem_singleton, Fin.le_def, Fin.ext_iff]
      have hk := k.isLt
      omega
    simp only [b, hIci, Finset.sum_singleton, Set.Icc.coe_zero, sub_zero]

private lemma jensen_all_of_sum_le_one [AddCommSemigroup U] (hcancel : HasAddCancel U)
    {f : unitInterval → U}
    (hle : ∀ u v : unitInterval, (u : ℝ) + (v : ℝ) ≤ 1 →
      f u + f v = f (midUnit u v) + f (midUnit u v)) :
    ∀ a b : unitInterval, f a + f b = f (midUnit a b) + f (midUnit a b) := by
  have hhalf : ∀ t : unitInterval, f t + f 0 = f (midUnit t 0) + f (midUnit t 0) :=
    fun t ↦ hle t 0 (by simp [t.2.2])
  intro a b
  have hsum : (midUnit a 0 : ℝ) + (midUnit b 0 : ℝ) ≤ 1 := by
    have := a.2.2; have := b.2.2; simp only [midUnit_coe, Set.Icc.coe_zero]; linarith
  have hmid : midUnit (midUnit a 0) (midUnit b 0) = midUnit (midUnit a b) 0 := by
    ext; simp only [midUnit_coe, Set.Icc.coe_zero]; ring
  have huv := hle (midUnit a 0) (midUnit b 0) hsum
  rw [hmid] at huv
  have hdouble :
      (f (midUnit a 0) + f (midUnit b 0)) + (f (midUnit a 0) + f (midUnit b 0)) =
        (f (midUnit (midUnit a b) 0) + f (midUnit (midUnit a b) 0)) +
          (f (midUnit (midUnit a b) 0) + f (midUnit (midUnit a b) 0)) := by
    rw [huv]
  have hlhs :
      (f (midUnit a 0) + f (midUnit b 0)) + (f (midUnit a 0) + f (midUnit b 0)) =
        (f a + f b) + (f 0 + f 0) := by
    calc (f (midUnit a 0) + f (midUnit b 0)) + (f (midUnit a 0) + f (midUnit b 0))
        = (f (midUnit a 0) + f (midUnit a 0)) + (f (midUnit b 0) + f (midUnit b 0)) := by ac_rfl
      _ = (f a + f 0) + (f b + f 0) := by rw [← hhalf a, ← hhalf b]
      _ = (f a + f b) + (f 0 + f 0) := by ac_rfl
  have hrhs :
      (f (midUnit (midUnit a b) 0) + f (midUnit (midUnit a b) 0)) +
          (f (midUnit (midUnit a b) 0) + f (midUnit (midUnit a b) 0)) =
        (f (midUnit a b) + f (midUnit a b)) + (f 0 + f 0) := by
    calc (f (midUnit (midUnit a b) 0) + f (midUnit (midUnit a b) 0)) +
            (f (midUnit (midUnit a b) 0) + f (midUnit (midUnit a b) 0))
        = (f (midUnit a b) + f 0) + (f (midUnit a b) + f 0) := by rw [← hhalf (midUnit a b)]
      _ = (f (midUnit a b) + f (midUnit a b)) + (f 0 + f 0) := by ac_rfl
  rw [hlhs, hrhs] at hdouble
  exact (hasAddCancel_iff.mp hcancel) hdouble

/-- Corollary 4.9 (`cor:4.9`, repaired with `hzz : zeroK + zeroK = zeroK`), monotonicity and
boundary characterization for `G(x, b₁, b₂) = F(x, b₁ - b₂)` when `3 ≤ n`. -/
theorem isChoquetMonoBoundary_I_sub_iff [AddCommSemigroup U] {leP : PartialOrder U}
    {leA : LinearOrder U} {K : Set U} {zeroK oneK : U}
    (hK : IsBoundedSubset leP K zeroK oneK) (hadm : IsAdmissibleOrder leP leA)
    (hstrict : IsStrictOrderCompatAdd leA.toPartialOrder) (hzz : zeroK + zeroK = zeroK)
    {n : ℕ} (hn : 3 ≤ n) (F : K → unitInterval → K) :
    IsChoquetMonoBoundary leA ⟨zeroK, hK.zero_mem⟩ ⟨oneK, hK.one_mem⟩ (by omega : 0 < n)
        (fun x _ b₁ b₂ ↦ F x (subUnit b₁ b₂)) ↔
      (∀ (x : K) (a b : unitInterval),
        (F x a : U) + (F x b : U) = (F x (midUnit a b) : U) + (F x (midUnit a b) : U)) ∧
      (∀ b : unitInterval, IsNonDecreasingOn leA Set.univ (fun x ↦ (F x b : U))) ∧
      (∀ b : unitInterval, (F ⟨zeroK, hK.zero_mem⟩ b).1 = zeroK) ∧
      (∀ w : Fin n → unitInterval, (∑ i : Fin n, (w i : ℝ)) = 1 →
        finSum (by omega : 0 < n) (fun i ↦ (F ⟨oneK, hK.one_mem⟩ (w i)).1) = oneK) := by
  let zK : K := ⟨zeroK, hK.zero_mem⟩
  let oK : K := ⟨oneK, hK.one_mem⟩
  let G : K → unitInterval → unitInterval → K := fun x b₁ b₂ ↦ F x (subUnit b₁ b₂)
  have hcancel : HasAddCancel U := hasAddCancel_of_admissible_strictCompat hstrict
  have hWD_of_jensen :
      (∀ (x : K) (a b : unitInterval),
        (F x a : U) + (F x b : U) = (F x (midUnit a b) : U) + (F x (midUnit a b) : U)) →
      ∀ (x : K) (b₁ b₂ c d : unitInterval), b₂ ≤ c → c ≤ b₁ → b₂ ≤ d → d ≤ b₁ →
        (G x b₁ c : U) + (G x c b₂ : U) = (G x b₁ d : U) + (G x d b₂ : U) := by
    intro hJ x b₁ b₂ c d hbc hcb hbd hdb
    have hmid :
        midUnit (subUnit b₁ c) (subUnit c b₂) = midUnit (subUnit b₁ d) (subUnit d b₂) := by
      ext
      simp only [midUnit_coe, subUnit_coe_of_le hcb, subUnit_coe_of_le hbc,
        subUnit_coe_of_le hdb, subUnit_coe_of_le hbd]
      ring
    dsimp only [G]
    rw [hJ x (subUnit b₁ c) (subUnit c b₂), hJ x (subUnit b₁ d) (subUnit d b₂), hmid]
  have hmono_iff :
      (∀ (b₁ b₂ : unitInterval), b₂ ≤ b₁ →
        IsNonDecreasingOn leA Set.univ (fun x ↦ (G x b₁ b₂ : U))) ↔
      ∀ b : unitInterval, IsNonDecreasingOn leA Set.univ (fun x ↦ (F x b : U)) := by
    constructor
    · intro h b
      have hb := h b 0 unitInterval.nonneg'
      simpa only [G, subUnit_zero] using hb
    · intro h b₁ b₂ _
      exact h (subUnit b₁ b₂)
  have hone_iff :
      (∀ (b : Fin n → unitInterval), b ⟨0, by omega⟩ = 1 → Antitone b →
        finSum (by omega : 0 < n) (fun i ↦ (G oK (b i) (chainNext b i) : U)) = oneK) ↔
      (∀ w : Fin n → unitInterval, (∑ i : Fin n, (w i : ℝ)) = 1 →
        finSum (by omega : 0 < n) (fun i ↦ (F oK (w i)).1) = oneK) := by
    constructor
    · intro hchain w hw
      obtain ⟨b, hb0, hanti, hsub⟩ := exists_chain_of_sum_eq_one (by omega : 0 < n) w hw
      rw [← hchain b hb0 hanti]
      exact finSum_congr (by omega) fun i ↦ by simp only [G, hsub i]
    · intro hw b hb0 hanti
      have hsum : ∑ i : Fin n, (subUnit (b i) (chainNext b i) : ℝ) = 1 := by
        rw [sum_subUnit_chain (by omega : 0 < n) b hanti, hb0, Set.Icc.coe_one]
      exact hw (fun i ↦ subUnit (b i) (chainNext b i)) hsum
  by_cases hn4 : 4 ≤ n
  · rw [isChoquetMonoBoundary_I_ge_four_iff hK hadm hstrict hn4 G]
    have hzero_iff :
        (∀ (b : Fin n → unitInterval), b ⟨0, by omega⟩ = 1 → Antitone b →
          finSum (by omega : 0 < n) (fun i ↦ (G zK (b i) (chainNext b i) : U)) = zeroK) ↔
        ∀ b : unitInterval, (F zK b).1 = zeroK := by
      rw [zero_boundary_iff_forall_eq_zero hK hadm hstrict hzz hn (fun x _ b₁ b₂ ↦ G x b₁ b₂)]
      constructor
      · intro h b
        simpa only [G, subUnit_zero] using h b 0 unitInterval.nonneg'
      · intro h b₁ b₂ _
        exact h (subUnit b₁ b₂)
    constructor
    · rintro ⟨hWD, hmono, h0, h1⟩
      refine ⟨fun x ↦ jensen_all_of_sum_le_one hcancel fun u v huv ↦ ?_,
        hmono_iff.mp hmono, hzero_iff.mp h0, hone_iff.mp h1⟩
      let b : unitInterval := ⟨(u : ℝ) + (v : ℝ), ⟨by linarith [u.2.1, v.2.1], huv⟩⟩
      have hvb : v ≤ b := by
        change (v : ℝ) ≤ (u : ℝ) + (v : ℝ); linarith [u.2.1]
      have hmb : midUnit u v ≤ b := by
        change ((u : ℝ) + (v : ℝ)) / 2 ≤ (u : ℝ) + (v : ℝ); linarith [u.2.1, v.2.1]
      have h := hWD x b 0 v (midUnit u v) unitInterval.nonneg' hvb unitInterval.nonneg' hmb
      have hsub1 : subUnit b v = u := by
        ext; rw [subUnit_coe_of_le hvb]; change (u : ℝ) + (v : ℝ) - (v : ℝ) = (u : ℝ); ring
      have hsub2 : subUnit b (midUnit u v) = midUnit u v := by
        ext; rw [subUnit_coe_of_le hmb]; simp only [midUnit_coe]
        change (u : ℝ) + (v : ℝ) - ((u : ℝ) + (v : ℝ)) / 2 = ((u : ℝ) + (v : ℝ)) / 2; ring
      simpa only [G, hsub1, hsub2, subUnit_zero] using h
    · rintro ⟨hJ, hmono, h0, h1⟩
      exact ⟨hWD_of_jensen hJ, hmono_iff.mpr hmono, hzero_iff.mpr h0, hone_iff.mpr h1⟩
  · have hn3 : n = 3 := by omega
    subst hn3
    rw [isChoquetMonoBoundary_I_three_iff hK hadm hstrict G]
    have hchain3 : ∀ (x : K) (t : U),
        (∀ b₁ b₂ : unitInterval, b₂ ≤ b₁ →
          (G x 1 b₁ : U) + (G x b₁ b₂ : U) + (G x b₂ 0 : U) = t) ↔
        ∀ b : Fin 3 → unitInterval, b ⟨0, by decide⟩ = 1 → Antitone b →
          finSum (by decide : 0 < 3) (fun i ↦ (G x (b i) (chainNext b i) : U)) = t := by
      intro x t
      constructor
      · intro h b hb0 hanti
        rw [finSum_three]
        have hb0' : b (0 : Fin 3) = 1 := hb0
        have hc0 : chainNext b (0 : Fin 3) = b 1 := chainNext_of_lt b 0 (by decide)
        have hc1 : chainNext b (1 : Fin 3) = b 2 := chainNext_of_lt b 1 (by decide)
        have hc2 : chainNext b (2 : Fin 3) = 0 := chainNext_last b
        rw [hb0', hc0, hc1, hc2]
        exact h (b 1) (b 2) (hanti (by decide : (1 : Fin 3) ≤ 2))
      · intro h b₁ b₂ hb
        let b : Fin 3 → unitInterval :=
          fun i ↦ if i.val = 0 then 1 else if i.val = 1 then b₁ else b₂
        have hanti : Antitone b := by
          intro i j hij
          have hle : i.val ≤ j.val := hij
          dsimp only [b]
          split_ifs
          all_goals first | exact le_rfl | exact unitInterval.le_one _ | exact hb | omega
        have hs := h b rfl hanti
        rw [finSum_three] at hs
        have hc0 : chainNext b (0 : Fin 3) = b₁ := by simp [b]
        have hc1 : chainNext b (1 : Fin 3) = b₂ := by simp [b]
        have hc2 : chainNext b (2 : Fin 3) = 0 := chainNext_last (k := 2) b
        rw [hc0, hc1, hc2] at hs
        simpa [b] using hs
    have hzero_iff :
        (∀ b₁ b₂ : unitInterval, b₂ ≤ b₁ →
          (G zK 1 b₁ : U) + (G zK b₁ b₂ : U) + (G zK b₂ 0 : U) = zeroK) ↔
        ∀ b : unitInterval, (F zK b).1 = zeroK := by
      rw [hchain3 zK zeroK,
        zero_boundary_iff_forall_eq_zero hK hadm hstrict hzz (le_refl 3)
          (fun x _ b₁ b₂ ↦ G x b₁ b₂)]
      constructor
      · intro h b
        simpa only [G, subUnit_zero] using h b 0 unitInterval.nonneg'
      · intro h b₁ b₂ _
        exact h (subUnit b₁ b₂)
    constructor
    · rintro ⟨⟨_, hWD2⟩, hmono, h0, h1⟩
      refine ⟨fun x ↦ jensen_all_of_sum_le_one hcancel fun u v huv ↦ ?_,
        hmono_iff.mp hmono, hzero_iff.mp h0, hone_iff.mp ((hchain3 oK oneK).mp h1)⟩
      let b : unitInterval := ⟨(u : ℝ) + (v : ℝ), ⟨by linarith [u.2.1, v.2.1], huv⟩⟩
      have hvb : v ≤ b := by
        change (v : ℝ) ≤ (u : ℝ) + (v : ℝ); linarith [u.2.1]
      have hmb : midUnit u v ≤ b := by
        change ((u : ℝ) + (v : ℝ)) / 2 ≤ (u : ℝ) + (v : ℝ); linarith [u.2.1, v.2.1]
      have h := hWD2 x b v (midUnit u v) hvb hmb
      have hsub1 : subUnit b v = u := by
        ext; rw [subUnit_coe_of_le hvb]; change (u : ℝ) + (v : ℝ) - (v : ℝ) = (u : ℝ); ring
      have hsub2 : subUnit b (midUnit u v) = midUnit u v := by
        ext; rw [subUnit_coe_of_le hmb]; simp only [midUnit_coe]
        change (u : ℝ) + (v : ℝ) - ((u : ℝ) + (v : ℝ)) / 2 = ((u : ℝ) + (v : ℝ)) / 2; ring
      simpa only [G, hsub1, hsub2, subUnit_zero] using h
    · rintro ⟨hJ, hmono, h0, h1⟩
      refine ⟨⟨fun x b c d hbc hbd ↦
          hWD_of_jensen hJ x 1 b c d hbc (unitInterval.le_one c) hbd (unitInterval.le_one d),
        fun x b c d hcb hdb ↦
          hWD_of_jensen hJ x b 0 c d unitInterval.nonneg' hcb unitInterval.nonneg' hdb⟩,
        hmono_iff.mpr hmono, hzero_iff.mpr h0, (hchain3 oK oneK).mpr (hone_iff.mpr h1)⟩

/-- Corollary 4.9 (`cor:4.9`), repaired `K`-valued aggregation characterization for
`G(x, b₁, b₂) = F(x, b₁ - b₂)` (adjoining `ChoquetRangeClosed`). -/
theorem isChoquetAggregation_I_sub_iff [AddCommSemigroup U] {leP : PartialOrder U}
    {leA : LinearOrder U} {K : Set U} {zeroK oneK : U}
    (hK : IsBoundedSubset leP K zeroK oneK) (hadm : IsAdmissibleOrder leP leA)
    (hstrict : IsStrictOrderCompatAdd leA.toPartialOrder) (hzz : zeroK + zeroK = zeroK)
    {n : ℕ} (hn : 3 ≤ n) (F : K → unitInterval → K) :
    IsChoquetAggregation leA ⟨zeroK, hK.zero_mem⟩ ⟨oneK, hK.one_mem⟩ (by omega : 0 < n)
        (fun x _ b₁ b₂ ↦ F x (subUnit b₁ b₂)) ↔
      ((∀ (x : K) (a b : unitInterval),
          (F x a : U) + (F x b : U) = (F x (midUnit a b) : U) + (F x (midUnit a b) : U)) ∧
        (∀ b : unitInterval, IsNonDecreasingOn leA Set.univ (fun x ↦ (F x b : U))) ∧
        (∀ b : unitInterval, (F ⟨zeroK, hK.zero_mem⟩ b).1 = zeroK) ∧
        (∀ w : Fin n → unitInterval, (∑ i : Fin n, (w i : ℝ)) = 1 →
          finSum (by omega : 0 < n) (fun i ↦ (F ⟨oneK, hK.one_mem⟩ (w i)).1) = oneK)) ∧
      ChoquetRangeClosed leA ⟨zeroK, hK.zero_mem⟩ (by omega : 0 < n)
        (fun x _ b₁ b₂ ↦ F x (subUnit b₁ b₂)) := by
  rw [isChoquetAggregation_iff, isChoquetMonoBoundary_I_sub_iff hK hadm hstrict hzz hn F]

/-- Bounded Jensen's functional equation on `[0, 1]`: every bounded function
`g : unitInterval → ℝ` satisfying `g a + g b = 2 * g ((a + b) / 2)` is affine. -/
theorem bounded_jensen_unitInterval {g : unitInterval → ℝ}
    (hbdd : ∃ M : ℝ, ∀ t : unitInterval, |g t| ≤ M)
    (hjensen : ∀ a b : unitInterval, g a + g b = 2 * g (midUnit a b)) :
    ∀ t : unitInterval, g t = (g 1 - g 0) * (t : ℝ) + g 0 := by
  let h : unitInterval → ℝ := fun t ↦ g t - ((g 1 - g 0) * (t : ℝ) + g 0)
  have h0 : h 0 = 0 := by simp [h]
  have h1 : h 1 = 0 := by simp [h]
  have hjensen_h : ∀ a b : unitInterval, h a + h b = 2 * h (midUnit a b) := by
    intro a b
    have hg := hjensen a b
    dsimp only [h]
    rw [midUnit_coe]
    linarith
  obtain ⟨M, hM⟩ := hbdd
  let B : ℝ := M + |g 1 - g 0| + |g 0|
  have hB : ∀ t : unitInterval, |h t| ≤ B := by
    intro t
    have h1' : |h t| ≤ |g t| + |(g 1 - g 0) * (t : ℝ) + g 0| := abs_sub _ _
    have h2' : |(g 1 - g 0) * (t : ℝ) + g 0| ≤ |(g 1 - g 0) * (t : ℝ)| + |g 0| := abs_add_le _ _
    have h3' : |(g 1 - g 0) * (t : ℝ)| ≤ |g 1 - g 0| := by
      rw [abs_mul, abs_of_nonneg t.2.1]
      exact mul_le_of_le_one_right (abs_nonneg _) t.2.2
    have hMt := hM t
    dsimp only [B]
    linarith
  have hdouble : ∀ s : unitInterval, ∃ s' : unitInterval, |h s'| = 2 * |h s| := by
    intro s
    by_cases hs : (s : ℝ) ≤ 1 / 2
    · let s' : unitInterval := ⟨2 * (s : ℝ), ⟨by linarith [s.2.1], by linarith⟩⟩
      have hmid : midUnit 0 s' = s := by
        ext; simp only [midUnit_coe, Set.Icc.coe_zero, s']; ring
      have heq := hjensen_h 0 s'
      rw [h0, hmid, zero_add] at heq
      refine ⟨s', ?_⟩
      rw [heq, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    · let s' : unitInterval := ⟨2 * (s : ℝ) - 1, ⟨by linarith, by linarith [s.2.2]⟩⟩
      have hmid : midUnit s' 1 = s := by
        ext; simp only [midUnit_coe, Set.Icc.coe_one, s']; ring
      have heq := hjensen_h s' 1
      rw [h1, hmid, add_zero] at heq
      refine ⟨s', ?_⟩
      rw [heq, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  intro t
  have hiter : ∀ m : ℕ, ∃ s : unitInterval, |h s| = (2 : ℝ) ^ m * |h t| := by
    intro m
    induction m with
    | zero => exact ⟨t, by simp⟩
    | succ k ih =>
      obtain ⟨s, hs⟩ := ih
      obtain ⟨s', hs'⟩ := hdouble s
      refine ⟨s', ?_⟩
      rw [hs', hs, pow_succ']
      ring
  have hht : h t = 0 := by
    by_contra hne
    have hpos : 0 < |h t| := abs_pos.mpr hne
    obtain ⟨m, hm⟩ := exists_nat_gt (B / |h t|)
    have hpow_nat : m < 2 ^ m := Nat.lt_two_pow_self
    have hpow : (m : ℝ) < (2 : ℝ) ^ m := by exact_mod_cast hpow_nat
    have hlt_div : B / |h t| < (2 : ℝ) ^ m := lt_trans hm hpow
    have hlt : B < (2 : ℝ) ^ m * |h t| := (div_lt_iff₀ hpos).mp hlt_div
    obtain ⟨s, hs⟩ := hiter m
    linarith [hB s]
  dsimp only [h] at hht
  linarith

private lemma sum_affine_of_sum_eq_one {n : ℕ} {w : Fin n → unitInterval}
    (hw : ∑ i : Fin n, (w i : ℝ) = 1) (c d : ℝ) :
    ∑ i : Fin n, ((w i : ℝ) * c + d) = c + (n : ℝ) * d := by
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, hw, one_mul, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]

private lemma basisWeight_sum_eq_one {n : ℕ} (hn : 0 < n) :
    ∑ i : Fin n, ((if i.val = 0 then (1 : unitInterval) else 0 : unitInterval) : ℝ) = 1 := by
  have hite : ∀ i : Fin n,
      ((if i.val = 0 then (1 : unitInterval) else 0 : unitInterval) : ℝ) =
        if i = ⟨0, hn⟩ then (1 : ℝ) else 0 := by
    intro i
    by_cases hi : i.val = 0
    · have hi0 : i = ⟨0, hn⟩ := Fin.ext hi
      simp [hi0]
    · have hi0 : i ≠ ⟨0, hn⟩ := fun h ↦ hi (congrArg Fin.val h)
      simp [hi, hi0]
  simp_rw [hite]
  simp

/-- Corollary 4.10 (repaired, monotonicity and boundary characterization on `ivUnitK`): for
`3 ≤ n`, `G(x, b₁, b₂) = F(x, b₁ - b₂)` satisfies monotonicity and boundary conditions iff `F`
admits an affine representation `F(x, a) = [a C^l(x) + D^l(x), a C^u(x) + D^u(x)]` with
real-valued coefficients satisfying the endpoint bounds, interval monotonicity w.r.t. `leA`,
and boundary conditions. -/
theorem isChoquetMonoBoundary_I_sub_iv_iff {leA : LinearOrder (NonemptyInterval NNReal)}
    (hadm : IsAdmissibleOrder intervalPartialOrder leA)
    (hstrict : IsStrictOrderCompatAdd leA.toPartialOrder) {n : ℕ} (hn : 3 ≤ n)
    (F : ivUnitK → unitInterval → ivUnitK) :
    IsChoquetMonoBoundary leA ⟨ivZero, ivZero_mem_ivUnitK⟩ ⟨ivOne, ivOne_mem_ivUnitK⟩
        (by omega : 0 < n) (fun x _ b₁ b₂ ↦ F x (subUnit b₁ b₂)) ↔
      ∃ Cl Cu Dl Du : ivUnitK → ℝ,
        (∀ (x : ivUnitK) (a : unitInterval),
          ((F x a).1.fst : ℝ) = (a : ℝ) * Cl x + Dl x ∧
          ((F x a).1.snd : ℝ) = (a : ℝ) * Cu x + Du x) ∧
        (∀ (x : ivUnitK) (a : unitInterval),
          0 ≤ (a : ℝ) * Cl x + Dl x ∧
          (a : ℝ) * Cl x + Dl x ≤ (a : ℝ) * Cu x + Du x ∧
          (a : ℝ) * Cu x + Du x ≤ 1) ∧
        (∀ a : unitInterval, IsNonDecreasingOn leA Set.univ (fun x ↦ (F x a).1)) ∧
        (Cl ⟨ivZero, ivZero_mem_ivUnitK⟩ = 0 ∧ Dl ⟨ivZero, ivZero_mem_ivUnitK⟩ = 0 ∧
         Cu ⟨ivZero, ivZero_mem_ivUnitK⟩ = 0 ∧ Du ⟨ivZero, ivZero_mem_ivUnitK⟩ = 0) ∧
        (Cl ⟨ivOne, ivOne_mem_ivUnitK⟩ + (n : ℝ) * Dl ⟨ivOne, ivOne_mem_ivUnitK⟩ = 1 ∧
         Cu ⟨ivOne, ivOne_mem_ivUnitK⟩ + (n : ℝ) * Du ⟨ivOne, ivOne_mem_ivUnitK⟩ = 1) := by
  let zK : ivUnitK := ⟨ivZero, ivZero_mem_ivUnitK⟩
  let oK : ivUnitK := ⟨ivOne, ivOne_mem_ivUnitK⟩
  rw [isChoquetMonoBoundary_I_sub_iff isBoundedSubset_ivUnitK hadm hstrict
    (ivZero_add ivZero) hn F]
  constructor
  · rintro ⟨hJ, hmono, h0, h1⟩
    let Cl : ivUnitK → ℝ := fun x ↦ ((F x 1).1.fst : ℝ) - ((F x 0).1.fst : ℝ)
    let Cu : ivUnitK → ℝ := fun x ↦ ((F x 1).1.snd : ℝ) - ((F x 0).1.snd : ℝ)
    let Dl : ivUnitK → ℝ := fun x ↦ ((F x 0).1.fst : ℝ)
    let Du : ivUnitK → ℝ := fun x ↦ ((F x 0).1.snd : ℝ)
    have hrepr : ∀ (x : ivUnitK) (a : unitInterval),
        ((F x a).1.fst : ℝ) = (a : ℝ) * Cl x + Dl x ∧
        ((F x a).1.snd : ℝ) = (a : ℝ) * Cu x + Du x := by
      intro x a
      have hgl : ∀ t : unitInterval, ((F x t).1.fst : ℝ) = Cl x * (t : ℝ) + Dl x :=
        bounded_jensen_unitInterval
          ⟨1, fun t ↦ by
            rw [abs_of_nonneg (F x t).1.fst.coe_nonneg]
            exact NNReal.coe_le_coe.mpr (ivUnitK_fst_le_one (F x t).2)⟩
          (fun u v ↦ by
            have h := congrArg (fun z : NonemptyInterval NNReal ↦ (z.fst : ℝ)) (hJ x u v)
            simp only [NonemptyInterval.fst_add, NNReal.coe_add] at h
            linarith)
      have hgu : ∀ t : unitInterval, ((F x t).1.snd : ℝ) = Cu x * (t : ℝ) + Du x :=
        bounded_jensen_unitInterval
          ⟨1, fun t ↦ by
            rw [abs_of_nonneg (F x t).1.snd.coe_nonneg]
            exact NNReal.coe_le_coe.mpr (mem_ivUnitK_iff.mp (F x t).2)⟩
          (fun u v ↦ by
            have h := congrArg (fun z : NonemptyInterval NNReal ↦ (z.snd : ℝ)) (hJ x u v)
            simp only [NonemptyInterval.snd_add, NNReal.coe_add] at h
            linarith)
      exact ⟨by rw [hgl a, mul_comm], by rw [hgu a, mul_comm]⟩
    refine ⟨Cl, Cu, Dl, Du, hrepr, ?_, hmono, ?_, ?_⟩
    · intro x a
      rw [← (hrepr x a).1, ← (hrepr x a).2]
      exact ⟨(F x a).1.fst.coe_nonneg, NNReal.coe_le_coe.mpr (F x a).1.fst_le_snd,
        NNReal.coe_le_coe.mpr (mem_ivUnitK_iff.mp (F x a).2)⟩
    · have hz0 := h0 0
      have hz1 := h0 1
      have h0f : ((F zK 0).1.fst : ℝ) = 0 := by rw [hz0, ivZero_fst, NNReal.coe_zero]
      have h1f : ((F zK 1).1.fst : ℝ) = 0 := by rw [hz1, ivZero_fst, NNReal.coe_zero]
      have h0s : ((F zK 0).1.snd : ℝ) = 0 := by rw [hz0, ivZero_snd, NNReal.coe_zero]
      have h1s : ((F zK 1).1.snd : ℝ) = 0 := by rw [hz1, ivZero_snd, NNReal.coe_zero]
      refine ⟨by dsimp only [Cl]; linarith, h0f, by dsimp only [Cu]; linarith, h0s⟩
    · let w : Fin n → unitInterval := fun i ↦ if i.val = 0 then 1 else 0
      have hw : ∑ i : Fin n, (w i : ℝ) = 1 := basisWeight_sum_eq_one (by omega : 0 < n)
      have hone := h1 w hw
      have hfst : ∑ i : Fin n, ((F oK (w i)).1.fst : ℝ) = 1 := by
        have h := congrArg (fun z : NonemptyInterval NNReal ↦ (z.fst : ℝ)) hone
        rw [finSum_iv_fst, NNReal.coe_sum] at h
        simpa [ivOne_fst] using h
      have hsnd : ∑ i : Fin n, ((F oK (w i)).1.snd : ℝ) = 1 := by
        have h := congrArg (fun z : NonemptyInterval NNReal ↦ (z.snd : ℝ)) hone
        rw [finSum_iv_snd, NNReal.coe_sum] at h
        simpa [ivOne_snd] using h
      rw [Finset.sum_congr rfl fun i _ ↦ (hrepr oK (w i)).1, sum_affine_of_sum_eq_one hw] at hfst
      rw [Finset.sum_congr rfl fun i _ ↦ (hrepr oK (w i)).2, sum_affine_of_sum_eq_one hw] at hsnd
      exact ⟨hfst, hsnd⟩
  · rintro ⟨Cl, Cu, Dl, Du, hrepr, _, hmono, ⟨hCl0, hDl0, hCu0, hDu0⟩, ⟨hCl1, hCu1⟩⟩
    refine ⟨?_, hmono, ?_, ?_⟩
    · intro x a b
      apply NonemptyInterval.toProd_injective
      apply Prod.ext <;> apply NNReal.coe_injective
      · simp only [NonemptyInterval.fst_add, NNReal.coe_add, (hrepr x _).1, midUnit_coe]
        ring
      · simp only [NonemptyInterval.snd_add, NNReal.coe_add, (hrepr x _).2, midUnit_coe]
        ring
    · intro a
      apply NonemptyInterval.toProd_injective
      apply Prod.ext <;> apply NNReal.coe_injective
      · rw [(hrepr zK a).1, hCl0, hDl0]; simp
      · rw [(hrepr zK a).2, hCu0, hDu0]; simp
    · intro w hw
      apply NonemptyInterval.toProd_injective
      apply Prod.ext <;> apply NNReal.coe_injective
      · rw [finSum_iv_fst, NNReal.coe_sum,
          Finset.sum_congr rfl fun i _ ↦ (hrepr oK (w i)).1,
          sum_affine_of_sum_eq_one hw, hCl1, ivOne_fst, NNReal.coe_one]
      · rw [finSum_iv_snd, NNReal.coe_sum,
          Finset.sum_congr rfl fun i _ ↦ (hrepr oK (w i)).2,
          sum_affine_of_sum_eq_one hw, hCu1, ivOne_snd, NNReal.coe_one]

/-- Corollary 4.10 (repaired `ivUnitK`-valued aggregation characterization, adjoining
`ChoquetRangeClosed`). -/
theorem isChoquetAggregation_I_sub_iv_iff {leA : LinearOrder (NonemptyInterval NNReal)}
    (hadm : IsAdmissibleOrder intervalPartialOrder leA)
    (hstrict : IsStrictOrderCompatAdd leA.toPartialOrder) {n : ℕ} (hn : 3 ≤ n)
    (F : ivUnitK → unitInterval → ivUnitK) :
    IsChoquetAggregation leA ⟨ivZero, ivZero_mem_ivUnitK⟩ ⟨ivOne, ivOne_mem_ivUnitK⟩
        (by omega : 0 < n) (fun x _ b₁ b₂ ↦ F x (subUnit b₁ b₂)) ↔
      (∃ Cl Cu Dl Du : ivUnitK → ℝ,
        (∀ (x : ivUnitK) (a : unitInterval),
          ((F x a).1.fst : ℝ) = (a : ℝ) * Cl x + Dl x ∧
          ((F x a).1.snd : ℝ) = (a : ℝ) * Cu x + Du x) ∧
        (∀ (x : ivUnitK) (a : unitInterval),
          0 ≤ (a : ℝ) * Cl x + Dl x ∧
          (a : ℝ) * Cl x + Dl x ≤ (a : ℝ) * Cu x + Du x ∧
          (a : ℝ) * Cu x + Du x ≤ 1) ∧
        (∀ a : unitInterval, IsNonDecreasingOn leA Set.univ (fun x ↦ (F x a).1)) ∧
        (Cl ⟨ivZero, ivZero_mem_ivUnitK⟩ = 0 ∧ Dl ⟨ivZero, ivZero_mem_ivUnitK⟩ = 0 ∧
         Cu ⟨ivZero, ivZero_mem_ivUnitK⟩ = 0 ∧ Du ⟨ivZero, ivZero_mem_ivUnitK⟩ = 0) ∧
        (Cl ⟨ivOne, ivOne_mem_ivUnitK⟩ + (n : ℝ) * Dl ⟨ivOne, ivOne_mem_ivUnitK⟩ = 1 ∧
         Cu ⟨ivOne, ivOne_mem_ivUnitK⟩ + (n : ℝ) * Du ⟨ivOne, ivOne_mem_ivUnitK⟩ = 1)) ∧
      ChoquetRangeClosed leA ⟨ivZero, ivZero_mem_ivUnitK⟩ (by omega : 0 < n)
        (fun x _ b₁ b₂ ↦ F x (subUnit b₁ b₂)) := by
  rw [isChoquetAggregation_iff, isChoquetMonoBoundary_I_sub_iv_iff hadm hstrict hn F]

/-- Corollary 4.11 (repaired, monotonicity and boundary characterization on `vvUnitK k`): for
`3 ≤ n`, `G(x, b₁, b₂) = F(x, b₁ - b₂)` satisfies monotonicity and boundary conditions iff each
coordinate `j : Fin k` admits an affine representation `a C_j(x) + D_j(x)` with real-valued
coefficients satisfying the `[0, 1]` bounds, vector monotonicity w.r.t. `leA`, and boundary
conditions. -/
theorem isChoquetMonoBoundary_I_sub_vv_iff {k : ℕ} {leA : LinearOrder (Fin k → NNReal)}
    (hadm : IsAdmissibleOrder (inferInstance : PartialOrder (Fin k → NNReal)) leA)
    (hstrict : IsStrictOrderCompatAdd leA.toPartialOrder) {n : ℕ} (hn : 3 ≤ n)
    (F : vvUnitK k → unitInterval → vvUnitK k) :
    IsChoquetMonoBoundary leA ⟨vvZero k, vvZero_mem_vvUnitK k⟩ ⟨vvOne k, vvOne_mem_vvUnitK k⟩
        (by omega : 0 < n) (fun x _ b₁ b₂ ↦ F x (subUnit b₁ b₂)) ↔
      ∃ C D : Fin k → vvUnitK k → ℝ,
        (∀ (j : Fin k) (x : vvUnitK k) (a : unitInterval),
          ((F x a).1 j : ℝ) = (a : ℝ) * C j x + D j x) ∧
        (∀ (j : Fin k) (x : vvUnitK k) (a : unitInterval),
          0 ≤ (a : ℝ) * C j x + D j x ∧ (a : ℝ) * C j x + D j x ≤ 1) ∧
        (∀ a : unitInterval, IsNonDecreasingOn leA Set.univ (fun x ↦ (F x a).1)) ∧
        (∀ j : Fin k,
          C j ⟨vvZero k, vvZero_mem_vvUnitK k⟩ = 0 ∧
          D j ⟨vvZero k, vvZero_mem_vvUnitK k⟩ = 0) ∧
        (∀ j : Fin k,
          C j ⟨vvOne k, vvOne_mem_vvUnitK k⟩ +
            (n : ℝ) * D j ⟨vvOne k, vvOne_mem_vvUnitK k⟩ = 1) := by
  let zK : vvUnitK k := ⟨vvZero k, vvZero_mem_vvUnitK k⟩
  let oK : vvUnitK k := ⟨vvOne k, vvOne_mem_vvUnitK k⟩
  rw [isChoquetMonoBoundary_I_sub_iff (isBoundedSubset_vvUnitK k) hadm hstrict
    (vvZero_add k (vvZero k)) hn F]
  constructor
  · rintro ⟨hJ, hmono, h0, h1⟩
    let C : Fin k → vvUnitK k → ℝ := fun j x ↦ ((F x 1).1 j : ℝ) - ((F x 0).1 j : ℝ)
    let D : Fin k → vvUnitK k → ℝ := fun j x ↦ ((F x 0).1 j : ℝ)
    have hrepr : ∀ (j : Fin k) (x : vvUnitK k) (a : unitInterval),
        ((F x a).1 j : ℝ) = (a : ℝ) * C j x + D j x := by
      intro j x a
      have hg : ∀ t : unitInterval, ((F x t).1 j : ℝ) = C j x * (t : ℝ) + D j x :=
        bounded_jensen_unitInterval
          ⟨1, fun t ↦ by
            rw [abs_of_nonneg ((F x t).1 j).coe_nonneg]
            exact NNReal.coe_le_coe.mpr (mem_vvUnitK_iff.mp (F x t).2 j)⟩
          (fun u v ↦ by
            have h := congrArg (fun z : Fin k → NNReal ↦ (z j : ℝ)) (hJ x u v)
            simp only [Pi.add_apply, NNReal.coe_add] at h
            linarith)
      rw [hg a, mul_comm]
    refine ⟨C, D, hrepr, ?_, hmono, ?_, ?_⟩
    · intro j x a
      rw [← hrepr j x a]
      exact ⟨((F x a).1 j).coe_nonneg, NNReal.coe_le_coe.mpr (mem_vvUnitK_iff.mp (F x a).2 j)⟩
    · intro j
      have hz0 : ((F zK 0).1 j : ℝ) = 0 := by rw [h0 0]; simp
      have hz1 : ((F zK 1).1 j : ℝ) = 0 := by rw [h0 1]; simp
      exact ⟨by dsimp only [C]; linarith, hz0⟩
    · intro j
      let w : Fin n → unitInterval := fun i ↦ if i.val = 0 then 1 else 0
      have hw : ∑ i : Fin n, (w i : ℝ) = 1 := basisWeight_sum_eq_one (by omega : 0 < n)
      have hone := congrArg (fun z : Fin k → NNReal ↦ (z j : ℝ)) (h1 w hw)
      rw [finSum_eq_sum, Finset.sum_apply, NNReal.coe_sum, vvOne_apply, NNReal.coe_one,
        Finset.sum_congr rfl fun i _ ↦ hrepr j oK (w i), sum_affine_of_sum_eq_one hw] at hone
      exact hone
  · rintro ⟨C, D, hrepr, _, hmono, h0, h1⟩
    refine ⟨?_, hmono, ?_, ?_⟩
    · intro x a b
      funext j
      apply NNReal.coe_injective
      simp only [Pi.add_apply, NNReal.coe_add, hrepr j x _, midUnit_coe]
      ring
    · intro a
      funext j
      apply NNReal.coe_injective
      rw [hrepr j zK a, (h0 j).1, (h0 j).2, vvZero_apply]
      simp
    · intro w hw
      funext j
      apply NNReal.coe_injective
      rw [finSum_eq_sum, Finset.sum_apply, NNReal.coe_sum,
        Finset.sum_congr rfl fun i _ ↦ hrepr j oK (w i),
        sum_affine_of_sum_eq_one hw, h1 j, vvOne_apply, NNReal.coe_one]

/-- Corollary 4.11 (repaired `vvUnitK k`-valued aggregation characterization, adjoining
`ChoquetRangeClosed`). -/
theorem isChoquetAggregation_I_sub_vv_iff {k : ℕ} {leA : LinearOrder (Fin k → NNReal)}
    (hadm : IsAdmissibleOrder (inferInstance : PartialOrder (Fin k → NNReal)) leA)
    (hstrict : IsStrictOrderCompatAdd leA.toPartialOrder) {n : ℕ} (hn : 3 ≤ n)
    (F : vvUnitK k → unitInterval → vvUnitK k) :
    IsChoquetAggregation leA ⟨vvZero k, vvZero_mem_vvUnitK k⟩ ⟨vvOne k, vvOne_mem_vvUnitK k⟩
        (by omega : 0 < n) (fun x _ b₁ b₂ ↦ F x (subUnit b₁ b₂)) ↔
      (∃ C D : Fin k → vvUnitK k → ℝ,
        (∀ (j : Fin k) (x : vvUnitK k) (a : unitInterval),
          ((F x a).1 j : ℝ) = (a : ℝ) * C j x + D j x) ∧
        (∀ (j : Fin k) (x : vvUnitK k) (a : unitInterval),
          0 ≤ (a : ℝ) * C j x + D j x ∧ (a : ℝ) * C j x + D j x ≤ 1) ∧
        (∀ a : unitInterval, IsNonDecreasingOn leA Set.univ (fun x ↦ (F x a).1)) ∧
        (∀ j : Fin k,
          C j ⟨vvZero k, vvZero_mem_vvUnitK k⟩ = 0 ∧
          D j ⟨vvZero k, vvZero_mem_vvUnitK k⟩ = 0) ∧
        (∀ j : Fin k,
          C j ⟨vvOne k, vvOne_mem_vvUnitK k⟩ +
            (n : ℝ) * D j ⟨vvOne k, vvOne_mem_vvUnitK k⟩ = 1)) ∧
      ChoquetRangeClosed leA ⟨vvZero k, vvZero_mem_vvUnitK k⟩ (by omega : 0 < n)
        (fun x _ b₁ b₂ ↦ F x (subUnit b₁ b₂)) := by
  rw [isChoquetAggregation_iff, isChoquetMonoBoundary_I_sub_vv_iff hadm hstrict hn F]

/-- Real (`k = 1`) specialization of Corollary 4.11 on `realUnitK ⊆ ℝ≥0`: range closure holds
automatically because `realUnitK` is the order interval `[0, 1]` in `ℝ≥0`. -/
theorem isChoquetAggregation_I_sub_real_iff {n : ℕ} (hn : 3 ≤ n)
    (F : realUnitK → unitInterval → realUnitK) :
    IsChoquetAggregation (inferInstance : LinearOrder NNReal)
        ⟨(0 : NNReal), isBoundedSubset_realUnitK.zero_mem⟩
        ⟨(1 : NNReal), isBoundedSubset_realUnitK.one_mem⟩
        (by omega : 0 < n) (fun x _ b₁ b₂ ↦ F x (subUnit b₁ b₂)) ↔
      ∃ C D : realUnitK → ℝ,
        (∀ (x : realUnitK) (a : unitInterval),
          ((F x a).1 : ℝ) = (a : ℝ) * C x + D x) ∧
        (∀ (x : realUnitK) (a : unitInterval),
          0 ≤ (a : ℝ) * C x + D x ∧ (a : ℝ) * C x + D x ≤ 1) ∧
        (∀ a : unitInterval,
          IsNonDecreasingOn (inferInstance : LinearOrder NNReal) Set.univ
            (fun x ↦ (F x a).1)) ∧
        (C ⟨(0 : NNReal), isBoundedSubset_realUnitK.zero_mem⟩ = 0 ∧
         D ⟨(0 : NNReal), isBoundedSubset_realUnitK.zero_mem⟩ = 0) ∧
        (C ⟨(1 : NNReal), isBoundedSubset_realUnitK.one_mem⟩ +
          (n : ℝ) * D ⟨(1 : NNReal), isBoundedSubset_realUnitK.one_mem⟩ = 1) := by
  let zK : realUnitK := ⟨(0 : NNReal), isBoundedSubset_realUnitK.zero_mem⟩
  let oK : realUnitK := ⟨(1 : NNReal), isBoundedSubset_realUnitK.one_mem⟩
  have hadm : IsAdmissibleOrder (inferInstance : PartialOrder NNReal)
      (inferInstance : LinearOrder NNReal) := isAdmissibleOrder_iff.mpr fun _ _ h ↦ h
  have hagg :
      IsChoquetAggregation (inferInstance : LinearOrder NNReal) zK oK (by omega : 0 < n)
          (fun x _ b₁ b₂ ↦ F x (subUnit b₁ b₂)) ↔
        IsChoquetMonoBoundary (inferInstance : LinearOrder NNReal) zK oK (by omega : 0 < n)
          (fun x _ b₁ b₂ ↦ F x (subUnit b₁ b₂)) := by
    rw [isChoquetAggregation_iff]
    exact ⟨fun h ↦ h.1, fun h ↦
      ⟨h, choquetRangeClosed_of_orderInterval isBoundedSubset_realUnitK hadm
        real_orderInterval h⟩⟩
  rw [hagg, isChoquetMonoBoundary_I_sub_iff isBoundedSubset_realUnitK hadm
    real_isStrictOrderCompatAdd (zero_add (0 : NNReal)) hn F]
  constructor
  · rintro ⟨hJ, hmono, h0, h1⟩
    let C : realUnitK → ℝ := fun x ↦ ((F x 1).1 : ℝ) - ((F x 0).1 : ℝ)
    let D : realUnitK → ℝ := fun x ↦ ((F x 0).1 : ℝ)
    have hrepr : ∀ (x : realUnitK) (a : unitInterval),
        ((F x a).1 : ℝ) = (a : ℝ) * C x + D x := by
      intro x a
      have hg : ∀ t : unitInterval, ((F x t).1 : ℝ) = C x * (t : ℝ) + D x :=
        bounded_jensen_unitInterval
          ⟨1, fun t ↦ by
            rw [abs_of_nonneg (F x t).1.coe_nonneg]
            exact NNReal.coe_le_coe.mpr (mem_realUnitK_iff.mp (F x t).2)⟩
          (fun u v ↦ by
            have h := congrArg NNReal.toReal (hJ x u v)
            simp only [NNReal.coe_add] at h
            linarith)
      rw [hg a, mul_comm]
    refine ⟨C, D, hrepr, ?_, hmono, ?_, ?_⟩
    · intro x a
      rw [← hrepr x a]
      exact ⟨(F x a).1.coe_nonneg, NNReal.coe_le_coe.mpr (mem_realUnitK_iff.mp (F x a).2)⟩
    · have hz0 : ((F zK 0).1 : ℝ) = 0 := by rw [h0 0]; rfl
      have hz1 : ((F zK 1).1 : ℝ) = 0 := by rw [h0 1]; rfl
      exact ⟨by dsimp only [C]; linarith, hz0⟩
    · let w : Fin n → unitInterval := fun i ↦ if i.val = 0 then 1 else 0
      have hw : ∑ i : Fin n, (w i : ℝ) = 1 := basisWeight_sum_eq_one (by omega : 0 < n)
      have hone := congrArg NNReal.toReal (h1 w hw)
      rw [finSum_eq_sum, NNReal.coe_sum, NNReal.coe_one,
        Finset.sum_congr rfl fun i _ ↦ hrepr oK (w i), sum_affine_of_sum_eq_one hw] at hone
      exact hone
  · rintro ⟨C, D, hrepr, _, hmono, ⟨hC0, hD0⟩, h1⟩
    refine ⟨?_, hmono, ?_, ?_⟩
    · intro x a b
      apply NNReal.coe_injective
      simp only [NNReal.coe_add, hrepr x _, midUnit_coe]
      ring
    · intro a
      apply NNReal.coe_injective
      rw [hrepr zK a, hC0, hD0]
      simp
    · intro w hw
      apply NNReal.coe_injective
      rw [finSum_eq_sum, NNReal.coe_sum,
        Finset.sum_congr rfl fun i _ ↦ hrepr oK (w i),
        sum_affine_of_sum_eq_one hw, h1, NNReal.coe_one]

end SubKernel

end Papers.arxiv_2404_07994
