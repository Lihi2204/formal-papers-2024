module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ashish Khisti, M. Reza Ebrahimi, Hassan
   Dbouk, Arash Behboodi, Roland Memisevic, Christos Louizos, "Multi-Draft Speculative Sampling:
   Canonical Decomposition and Theoretical Limits", arXiv:2410.18234 (v2),
   https://arxiv.org/abs/2410.18234. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fin.Tuple.Sort
public import Papers.arxiv_2410_18234.TruncatedLp

import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Heterogeneous Two-Draft Linear Program and Truncated LP (`arXiv:2410.18234v2`)

This module formalizes Appendix I of `arXiv:2410.18234v2`, extending two-draft importance-weighted
speculative sampling and the truncated linear-programming approximation to independent heterogeneous
draft distributions `X_1 ∼ p_1` and `X_2 ∼ p_2` on `Fin n`.

## Main declarations

* `Papers.«arxiv-2410.18234».IsOrderedPairWeightMatrix`,
  `Papers.«arxiv-2410.18234».nonIidOrderedPairKernel`,
  `Papers.«arxiv-2410.18234».nonIidTwoDraftMarginal`,
  `Papers.«arxiv-2410.18234».exists_orderedPairWeights_eq_kernel`,
  `Papers.«arxiv-2410.18234».exists_isMaxOn_nonIidTwoDraftLP`,
  `Papers.«arxiv-2410.18234».nonIidTwoDraftLP_sSup_eq_optimalSelectionAcceptProb`,
  `Papers.«arxiv-2410.18234».nonIidTwoDraftLP_attains_optimalSelectionAcceptProb`.
* `Papers.«arxiv-2410.18234».nonIidTruncatedWeights`,
  `Papers.«arxiv-2410.18234».nonIidTruncatedFormulaLiteral`,
  `Papers.«arxiv-2410.18234».nonIidTruncatedFormulaRepaired`,
  `Papers.«arxiv-2410.18234».nonIidTwoDraftMarginal_nonIidTruncatedWeights`,
  `Papers.«arxiv-2410.18234».isProbDist_nonIidTruncatedFormulaRepaired`,
  `Papers.«arxiv-2410.18234».nonIidTwoDraftMarginal_tail_of_zero_gt`,
  `Papers.«arxiv-2410.18234».sum_nonIidTruncatedFormulaLiteral_eq`,
  `Papers.«arxiv-2410.18234».nonIidTruncatedFormulaLiteral_counterexample`.
* `Papers.«arxiv-2410.18234».nonIidTruncatedObjective_split`,
  `Papers.«arxiv-2410.18234».isMaxOn_nonIidTruncatedObjective_iff`,
  `Papers.«arxiv-2410.18234».exists_isMaxOn_nonIidTruncatedPrefixObjective`,
  `Papers.«arxiv-2410.18234».nonIidTruncated_suboptimality_bound`,
  `Papers.«arxiv-2410.18234».nonIidTruncated_algorithm_acceptProb_ge`,
  `Papers.«arxiv-2410.18234».nonIidTruncated_sorted_penalty_le`,
  `Papers.«arxiv-2410.18234».nonIidTruncated_sortDesc_penalty_le`,
  `Papers.«arxiv-2410.18234».nonIidTruncated_nontrivial_witness`.

## Source correspondence

* `appendix/noniid_bin.tex` (lines 1--14): ordered-pair weights
  `w_{i,j}, w_{j,i}`, five-term marginal `p_I(i)`, and full LP over `0 ≤ w_{i,j} ≤ 1`.
* `appendix/noniid_bin.tex` (lines 14--26): sorting by
  `q_i - p_{1,i} p_{2,i}`, truncated weights, marginal formulas, and suboptimality lower bound
  (see `README.md#formalization-notes` for the literal vs. repaired marginal and weight
  formulations).
-/

@[expose] public section

open scoped BigOperators

namespace Papers.arxiv_2410_18234

open ProbabilityTheory

/-! ### Ordered-pair two-draft LP (`appendix/noniid_bin.tex`, lines 1--14) -/

section OrderedPairLP

/-- An ordered-pair weight matrix `w : Fin n → Fin n → ℝ` is valid when every off-diagonal entry
`w i j` (`i ≠ j`) lies in `[0, 1]`. -/
def IsOrderedPairWeightMatrix {n : ℕ} (w : Fin n → Fin n → ℝ) : Prop :=
  (∀ i j : Fin n, i ≠ j → 0 ≤ w i j) ∧ (∀ i j : Fin n, i ≠ j → w i j ≤ 1)

lemma isOrderedPairWeightMatrix_def {n : ℕ} (w : Fin n → Fin n → ℝ) :
    IsOrderedPairWeightMatrix w =
      ((∀ i j : Fin n, i ≠ j → 0 ≤ w i j) ∧ (∀ i j : Fin n, i ≠ j → w i j ≤ 1)) := rfl

@[simp, grind =]
lemma isOrderedPairWeightMatrix_iff {n : ℕ} (w : Fin n → Fin n → ℝ) :
    IsOrderedPairWeightMatrix w ↔
      (∀ i j : Fin n, i ≠ j → 0 ≤ w i j) ∧ (∀ i j : Fin n, i ≠ j → w i j ≤ 1) := Iff.rfl

/-- Two-draft support-restricted selection kernel on `Fin n` parameterized by an ordered-pair
weight matrix `w : Fin n → Fin n → ℝ`: selects `x 0` deterministically when `x 0 = x 1`; when
`x 0 < x 1`, selects `x 0` with probability `w (x 0) (x 1)` and `x 1` with `1 - w (x 0) (x 1)`;
when `x 1 < x 0`, selects `x 1` with probability `w (x 0) (x 1)` and `x 0` with
`1 - w (x 0) (x 1)`. -/
def nonIidOrderedPairKernel {n : ℕ} (w : Fin n → Fin n → ℝ) (x : Fin 2 → Fin n) (y : Fin n) : ℝ :=
  if x 0 = x 1 then (if y = x 0 then 1 else 0)
  else if x 0 < x 1 then
    if y = x 0 then w (x 0) (x 1) else if y = x 1 then 1 - w (x 0) (x 1) else 0
  else
    if y = x 1 then w (x 0) (x 1) else if y = x 0 then 1 - w (x 0) (x 1) else 0

lemma nonIidOrderedPairKernel_def {n : ℕ} (w : Fin n → Fin n → ℝ) :
    nonIidOrderedPairKernel w = fun x y ↦
      if x 0 = x 1 then (if y = x 0 then 1 else 0)
      else if x 0 < x 1 then
        if y = x 0 then w (x 0) (x 1) else if y = x 1 then 1 - w (x 0) (x 1) else 0
      else
        if y = x 1 then w (x 0) (x 1) else if y = x 0 then 1 - w (x 0) (x 1) else 0 := rfl

@[simp, grind =]
lemma nonIidOrderedPairKernel_apply {n : ℕ} (w : Fin n → Fin n → ℝ)
    (x : Fin 2 → Fin n) (y : Fin n) :
    nonIidOrderedPairKernel w x y =
      if x 0 = x 1 then (if y = x 0 then 1 else 0)
      else if x 0 < x 1 then
        if y = x 0 then w (x 0) (x 1) else if y = x 1 then 1 - w (x 0) (x 1) else 0
      else
        if y = x 1 then w (x 0) (x 1) else if y = x 0 then 1 - w (x 0) (x 1) else 0 := rfl

/-- Five-term intermediate token marginal `p_I(i)` on `Fin n` induced by two independent
heterogeneous drafts `X_1 ∼ p₁` and `X_2 ∼ p₂` under ordered-pair weights `w`. -/
def nonIidTwoDraftMarginal {n : ℕ} (p₁ p₂ : Fin n → ℝ) (w : Fin n → Fin n → ℝ) (i : Fin n) : ℝ :=
  p₁ i * p₂ i +
    (∑ j ∈ Finset.univ.filter fun j : Fin n ↦ j < i, p₁ i * p₂ j * (1 - w i j)) +
    (∑ j ∈ Finset.univ.filter fun j : Fin n ↦ i < j, p₁ i * p₂ j * w i j) +
    (∑ j ∈ Finset.univ.filter fun j : Fin n ↦ j < i, p₁ j * p₂ i * (1 - w j i)) +
    ∑ j ∈ Finset.univ.filter fun j : Fin n ↦ i < j, p₁ j * p₂ i * w j i

lemma nonIidTwoDraftMarginal_def {n : ℕ} (p₁ p₂ : Fin n → ℝ) (w : Fin n → Fin n → ℝ) :
    nonIidTwoDraftMarginal p₁ p₂ w = fun i ↦
      p₁ i * p₂ i +
        (∑ j ∈ Finset.univ.filter fun j : Fin n ↦ j < i, p₁ i * p₂ j * (1 - w i j)) +
        (∑ j ∈ Finset.univ.filter fun j : Fin n ↦ i < j, p₁ i * p₂ j * w i j) +
        (∑ j ∈ Finset.univ.filter fun j : Fin n ↦ j < i, p₁ j * p₂ i * (1 - w j i)) +
        ∑ j ∈ Finset.univ.filter fun j : Fin n ↦ i < j, p₁ j * p₂ i * w j i := rfl

@[simp, grind =]
lemma nonIidTwoDraftMarginal_apply {n : ℕ} (p₁ p₂ : Fin n → ℝ) (w : Fin n → Fin n → ℝ)
    (i : Fin n) :
    nonIidTwoDraftMarginal p₁ p₂ w i =
      p₁ i * p₂ i +
        (∑ j ∈ Finset.univ.filter fun j : Fin n ↦ j < i, p₁ i * p₂ j * (1 - w i j)) +
        (∑ j ∈ Finset.univ.filter fun j : Fin n ↦ i < j, p₁ i * p₂ j * w i j) +
        (∑ j ∈ Finset.univ.filter fun j : Fin n ↦ j < i, p₁ j * p₂ i * (1 - w j i)) +
        ∑ j ∈ Finset.univ.filter fun j : Fin n ↦ i < j, p₁ j * p₂ i * w j i := rfl

private lemma isProbDist_pairDraft {n : ℕ} {p₁ p₂ : Fin n → ℝ}
    (hp₁ : IsProbDist p₁) (hp₂ : IsProbDist p₂) :
    IsProbDist (nonIidProductDraftDist ![p₁, p₂]) :=
  isProbDist_nonIidProductDraftDist fun r ↦ by fin_cases r <;> assumption

private lemma fin2_sum_eq_double_sum {α : Type*} [Fintype α] (g : (Fin 2 → α) → ℝ) :
    ∑ x : Fin 2 → α, g x = ∑ a : α, ∑ b : α, g ![a, b] := by
  rw [← Fintype.sum_prod_type (fun q : α × α ↦ g ![q.1, q.2])]
  exact Fintype.sum_equiv (finTwoArrowEquiv α) _ _ fun x ↦
    congrArg g (funext fun k ↦ by fin_cases k <;> rfl)

private lemma continuous_finset_sum {ι α β : Type*} [TopologicalSpace α] [TopologicalSpace β]
    [AddCommMonoid β] [ContinuousAdd β] (s : Finset ι) (f : ι → α → β)
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun a ↦ ∑ i ∈ s, f i a) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using continuous_const
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self _ _)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma csSup_eq_of_isMaxOn {α : Type*} {f : α → ℝ} {s : Set α} {x : α}
    (hx : x ∈ s) (hmax : IsMaxOn f s x) : sSup (f '' s) = f x := by
  refine le_antisymm (csSup_le (Set.Nonempty.image f ⟨x, hx⟩) ?_)
    (le_csSup ⟨f x, ?_⟩ (Set.mem_image_of_mem f hx)) <;>
    (rintro _ ⟨y, hy, rfl⟩; exact hmax hy)

private lemma exists_isMaxOn_orderedPair_of_diag_invariant {n : ℕ}
    {f : (Fin n → Fin n → ℝ) → ℝ} (hf_cont : Continuous f)
    (hf_diag : ∀ w : Fin n → Fin n → ℝ, f (fun i j ↦ if i = j then 0 else w i j) = f w) :
    ∃ wStar : Fin n → Fin n → ℝ,
      IsOrderedPairWeightMatrix wStar ∧ IsMaxOn f {w | IsOrderedPairWeightMatrix w} wStar := by
  let box₀ : Set (Fin n → Fin n → ℝ) := Set.univ.pi fun i ↦ Set.univ.pi fun j ↦
    if i = j then Set.Icc (0 : ℝ) 0 else Set.Icc (0 : ℝ) 1
  have hcompact : IsCompact box₀ := isCompact_univ_pi fun i ↦ isCompact_univ_pi fun j ↦ by
    split_ifs <;> exact isCompact_Icc
  have hne : box₀.Nonempty := ⟨0, fun i _ j _ ↦ by dsimp; split_ifs <;> simp⟩
  obtain ⟨wStar, hwStar_mem, hwStar_max⟩ := hcompact.exists_isMaxOn hne hf_cont.continuousOn
  have hwStar : IsOrderedPairWeightMatrix wStar :=
    ⟨fun i j hij ↦ by
      have h := hwStar_mem i (Set.mem_univ i) j (Set.mem_univ j)
      dsimp at h; rw [ite_eq_right hij] at h; exact h.1,
     fun i j hij ↦ by
      have h := hwStar_mem i (Set.mem_univ i) j (Set.mem_univ j)
      dsimp at h; rw [ite_eq_right hij] at h; exact h.2⟩
  refine ⟨wStar, hwStar, fun w hw ↦ (hf_diag w).symm.trans_le (hwStar_max fun i _ j _ ↦ ?_)⟩
  dsimp; split_ifs with hij
  · simp
  · exact ⟨hw.1 i j hij, hw.2 i j hij⟩

private lemma continuous_nonIidTwoDraftMarginal {n : ℕ} (p₁ p₂ : Fin n → ℝ) (i : Fin n) :
    Continuous (fun w : Fin n → Fin n → ℝ ↦ nonIidTwoDraftMarginal p₁ p₂ w i) := by
  have heval (a b : Fin n) : Continuous (fun w : Fin n → Fin n → ℝ ↦ w a b) :=
    (continuous_apply b).comp (continuous_apply a)
  simp_rw [nonIidTwoDraftMarginal_apply]
  exact (((continuous_const.add
    (continuous_finset_sum _ _ fun j _ ↦ continuous_const.mul (continuous_const.sub (heval i j))))
    |>.add (continuous_finset_sum _ _ fun j _ ↦ continuous_const.mul (heval i j)))
    |>.add (continuous_finset_sum _ _ fun j _ ↦
      continuous_const.mul (continuous_const.sub (heval j i))))
    |>.add (continuous_finset_sum _ _ fun j _ ↦ continuous_const.mul (heval j i))

private lemma nonIidTwoDraftMarginal_diag_zero {n : ℕ} (p₁ p₂ : Fin n → ℝ)
    (w : Fin n → Fin n → ℝ) (i : Fin n) :
    nonIidTwoDraftMarginal p₁ p₂ (fun a b ↦ if a = b then 0 else w a b) i =
      nonIidTwoDraftMarginal p₁ p₂ w i := by
  have e1 : (∑ j ∈ Finset.univ.filter fun j : Fin n ↦ j < i,
      p₁ i * p₂ j * (1 - if i = j then 0 else w i j)) =
      ∑ j ∈ Finset.univ.filter fun j : Fin n ↦ j < i, p₁ i * p₂ j * (1 - w i j) :=
    Finset.sum_congr rfl fun j hj ↦ by rw [ite_eq_right (Finset.mem_filter.1 hj).2.ne']
  have e2 : (∑ j ∈ Finset.univ.filter fun j : Fin n ↦ i < j,
      p₁ i * p₂ j * (if i = j then 0 else w i j)) =
      ∑ j ∈ Finset.univ.filter fun j : Fin n ↦ i < j, p₁ i * p₂ j * w i j :=
    Finset.sum_congr rfl fun j hj ↦ by rw [ite_eq_right (Finset.mem_filter.1 hj).2.ne]
  have e3 : (∑ j ∈ Finset.univ.filter fun j : Fin n ↦ j < i,
      p₁ j * p₂ i * (1 - if j = i then 0 else w j i)) =
      ∑ j ∈ Finset.univ.filter fun j : Fin n ↦ j < i, p₁ j * p₂ i * (1 - w j i) :=
    Finset.sum_congr rfl fun j hj ↦ by rw [ite_eq_right (Finset.mem_filter.1 hj).2.ne]
  have e4 : (∑ j ∈ Finset.univ.filter fun j : Fin n ↦ i < j,
      p₁ j * p₂ i * (if j = i then 0 else w j i)) =
      ∑ j ∈ Finset.univ.filter fun j : Fin n ↦ i < j, p₁ j * p₂ i * w j i :=
    Finset.sum_congr rfl fun j hj ↦ by rw [ite_eq_right (Finset.mem_filter.1 hj).2.ne']
  rw [nonIidTwoDraftMarginal_apply, nonIidTwoDraftMarginal_apply, e1, e2, e3, e4]

private lemma sum_nonIidOrderedPairKernel_eq_one {n : ℕ} (w : Fin n → Fin n → ℝ)
    (x : Fin 2 → Fin n) : (∑ y : Fin n, nonIidOrderedPairKernel w x y) = 1 := by
  have hite (a b : Fin n) (hab : a ≠ b) (c : ℝ) (y : Fin n) :
      (if y = a then c else if y = b then 1 - c else 0) =
        (if y = a then c else 0) + (if y = b then 1 - c else 0) := by
    split_ifs <;> simp_all
  simp_rw [nonIidOrderedPairKernel_apply]
  split_ifs with h01 hlt
  · simp
  · simp_rw [hite _ _ h01]; simp [Finset.sum_add_distrib]
  · simp_rw [hite _ _ (Ne.symm h01)]; simp [Finset.sum_add_distrib]

/-- Whenever `w` satisfies `IsOrderedPairWeightMatrix w`, `nonIidOrderedPairKernel w` is a valid
two-draft support-restricted (importance-weighted) selection kernel on `Fin n`. -/
theorem isImportanceWeightedKernel_nonIidOrderedPairKernel {n : ℕ} {w : Fin n → Fin n → ℝ}
    (hw : IsOrderedPairWeightMatrix w) :
    IsImportanceWeightedKernel (nonIidOrderedPairKernel w) := by
  rw [isImportanceWeightedKernel_iff, isSelectionKernel_iff]
  refine ⟨fun x ↦ isProbDist_iff.mpr ⟨fun y ↦ ?_, sum_nonIidOrderedPairKernel_eq_one w x⟩,
    fun x y hy ↦ ?_⟩
  · rw [nonIidOrderedPairKernel_apply]
    split_ifs with h01 <;>
      first | exact zero_le_one | exact le_rfl | exact hw.1 (x 0) (x 1) h01 |
        exact sub_nonneg.2 (hw.2 (x 0) (x 1) h01)
  · have hy0 : y ≠ x 0 := fun h ↦ hy (h ▸ Finset.mem_image_of_mem x (Finset.mem_univ 0))
    have hy1 : y ≠ x 1 := fun h ↦ hy (h ▸ Finset.mem_image_of_mem x (Finset.mem_univ 1))
    rw [nonIidOrderedPairKernel_apply]; split_ifs <;> rfl

/-- Under independent heterogeneous drafts `nonIidProductDraftDist ![p₁, p₂]`, the kernel
`nonIidOrderedPairKernel w` induces the exact five-term marginal `nonIidTwoDraftMarginal p₁ p₂ w`.
-/
theorem importanceMarginal_nonIidOrderedPairKernel {n : ℕ} (p₁ p₂ : Fin n → ℝ)
    (w : Fin n → Fin n → ℝ) :
    importanceMarginal (nonIidProductDraftDist ![p₁, p₂]) (nonIidOrderedPairKernel w) =
      nonIidTwoDraftMarginal p₁ p₂ w := by
  ext i
  rw [importanceMarginal_apply, nonIidTwoDraftMarginal_apply, fin2_sum_eq_double_sum]
  let L : Finset (Fin n) := Finset.univ.filter fun j : Fin n ↦ j < i
  let R : Finset (Fin n) := Finset.univ.filter fun j : Fin n ↦ i < j
  have herase : Finset.univ.erase i = L ∪ R := by
    ext j; simp only [L, R, Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union,
      Finset.mem_filter, true_and]; omega
  have hdisj : Disjoint L R := Finset.disjoint_left.2 fun j hj1 hj2 ↦ by
    simp only [L, R, Finset.mem_filter, Finset.mem_univ, true_and] at hj1 hj2; omega
  have hsplit (f : Fin n → ℝ) : (∑ a : Fin n, f a) = f i + (∑ a ∈ L, f a) + ∑ a ∈ R, f a := by
    rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ i), herase, Finset.sum_union hdisj,
      add_assoc]
  have hother {a : Fin n} (hai : a ≠ i) :
      (∑ b : Fin n,
        nonIidProductDraftDist ![p₁, p₂] ![a, b] * nonIidOrderedPairKernel w ![a, b] i) =
        nonIidProductDraftDist ![p₁, p₂] ![a, i] * nonIidOrderedPairKernel w ![a, i] i := by
    refine Finset.sum_eq_single i (fun b _ hbi ↦ ?_) (fun h ↦ False.elim (h (Finset.mem_univ i)))
    by_cases hab : a = b
    · subst hab; simp [nonIidOrderedPairKernel_apply, hai.symm]
    · by_cases hlt : a < b <;> simp [nonIidOrderedPairKernel_apply, hab, hlt, hai.symm, hbi.symm]
  rw [hsplit, hsplit]
  have d0 : nonIidProductDraftDist ![p₁, p₂] ![i, i] * nonIidOrderedPairKernel w ![i, i] i =
      p₁ i * p₂ i := by
    simp [nonIidProductDraftDist_apply, Fin.prod_univ_two, nonIidOrderedPairKernel_apply]
  have rL : (∑ j ∈ L,
      nonIidProductDraftDist ![p₁, p₂] ![i, j] * nonIidOrderedPairKernel w ![i, j] i) =
      ∑ j ∈ L, p₁ i * p₂ j * (1 - w i j) := Finset.sum_congr rfl fun j hj ↦ by
    have hji : j < i := (Finset.mem_filter.1 hj).2
    simp [nonIidProductDraftDist_apply, Fin.prod_univ_two, nonIidOrderedPairKernel_apply,
      hji.ne', not_lt.2 hji.le]
  have rR : (∑ j ∈ R,
      nonIidProductDraftDist ![p₁, p₂] ![i, j] * nonIidOrderedPairKernel w ![i, j] i) =
      ∑ j ∈ R, p₁ i * p₂ j * w i j := Finset.sum_congr rfl fun j hj ↦ by
    have hij : i < j := (Finset.mem_filter.1 hj).2
    simp [nonIidProductDraftDist_apply, Fin.prod_univ_two, nonIidOrderedPairKernel_apply,
      hij.ne, hij]
  have cL : (∑ j ∈ L, ∑ b : Fin n,
      nonIidProductDraftDist ![p₁, p₂] ![j, b] * nonIidOrderedPairKernel w ![j, b] i) =
      ∑ j ∈ L, p₁ j * p₂ i * (1 - w j i) := Finset.sum_congr rfl fun j hj ↦ by
    have hji : j < i := (Finset.mem_filter.1 hj).2
    rw [hother hji.ne]
    simp [nonIidProductDraftDist_apply, Fin.prod_univ_two, nonIidOrderedPairKernel_apply,
      hji.ne, hji.ne', hji]
  have cR : (∑ j ∈ R, ∑ b : Fin n,
      nonIidProductDraftDist ![p₁, p₂] ![j, b] * nonIidOrderedPairKernel w ![j, b] i) =
      ∑ j ∈ R, p₁ j * p₂ i * w j i := Finset.sum_congr rfl fun j hj ↦ by
    have hij : i < j := (Finset.mem_filter.1 hj).2
    rw [hother hij.ne']
    simp [nonIidProductDraftDist_apply, Fin.prod_univ_two, nonIidOrderedPairKernel_apply,
      hij.ne', not_lt.2 hij.le]
  rw [d0, rL, rR, cL, cR]

private lemma sum_nonIidTwoDraftMarginal_eq_one {n : ℕ} {p₁ p₂ : Fin n → ℝ}
    (hp₁ : IsProbDist p₁) (hp₂ : IsProbDist p₂) (w : Fin n → Fin n → ℝ) :
    (∑ i : Fin n, nonIidTwoDraftMarginal p₁ p₂ w i) = 1 := by
  simp_rw [← importanceMarginal_nonIidOrderedPairKernel, importanceMarginal_apply]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, sum_nonIidOrderedPairKernel_eq_one, mul_one]
  exact (isProbDist_pairDraft hp₁ hp₂).sum_eq_one

/-- Whenever `p₁` and `p₂` are probability distributions on `Fin n` and `w` satisfies
`IsOrderedPairWeightMatrix w`, `nonIidTwoDraftMarginal p₁ p₂ w` is a probability distribution on
`Fin n`. -/
theorem isProbDist_nonIidTwoDraftMarginal {n : ℕ} {p₁ p₂ : Fin n → ℝ}
    (hp₁ : IsProbDist p₁) (hp₂ : IsProbDist p₂)
    {w : Fin n → Fin n → ℝ} (hw : IsOrderedPairWeightMatrix w) :
    IsProbDist (nonIidTwoDraftMarginal p₁ p₂ w) := by
  rw [← importanceMarginal_nonIidOrderedPairKernel]
  exact isProbDist_importanceMarginal (isProbDist_pairDraft hp₁ hp₂)
    ((isImportanceWeightedKernel_iff _).mp
      (isImportanceWeightedKernel_nonIidOrderedPairKernel hw)).1

/-- Under `nonIidProductDraftDist ![p₁, p₂]`, the two-step importance acceptance functional of
`nonIidOrderedPairKernel w` equals `∑ i : Fin n, min (q i) (nonIidTwoDraftMarginal p₁ p₂ w i)`. -/
theorem importanceAcceptProb_nonIidOrderedPairKernel {n : ℕ} (p₁ p₂ q : Fin n → ℝ)
    (w : Fin n → Fin n → ℝ) :
    importanceAcceptProb (nonIidProductDraftDist ![p₁, p₂]) q (nonIidOrderedPairKernel w) =
      ∑ i : Fin n, min (q i) (nonIidTwoDraftMarginal p₁ p₂ w i) := by
  rw [importanceAcceptProb_apply, importanceMarginal_nonIidOrderedPairKernel]

/-- Every two-draft support-restricted selection kernel `β : (Fin 2 → Fin n) → Fin n → ℝ`
coincides identically with `nonIidOrderedPairKernel w` for some ordered-pair weight matrix `w`
satisfying `IsOrderedPairWeightMatrix w`. -/
theorem exists_orderedPairWeights_eq_kernel {n : ℕ}
    {β : (Fin 2 → Fin n) → Fin n → ℝ} (hβ : IsImportanceWeightedKernel β) :
    ∃ w : Fin n → Fin n → ℝ, IsOrderedPairWeightMatrix w ∧ nonIidOrderedPairKernel w = β := by
  rcases (isImportanceWeightedKernel_iff β).mp hβ with ⟨hβ_sel, hβ_supp⟩
  rw [isSelectionKernel_iff] at hβ_sel
  let w : Fin n → Fin n → ℝ := fun i j ↦ if i < j then β ![i, j] i else β ![i, j] j
  have hw : IsOrderedPairWeightMatrix w :=
    ⟨fun i j _ ↦ by dsimp [w]; split_ifs <;> exact (hβ_sel _).nonneg _,
     fun i j _ ↦ by dsimp [w]; split_ifs <;> exact (hβ_sel _).le_one _⟩
  refine ⟨w, hw, funext fun x ↦ funext fun y ↦ ?_⟩
  rw [nonIidOrderedPairKernel_apply]
  have hx_pair : (![x 0, x 1] : Fin 2 → Fin n) = x := funext fun r ↦ by fin_cases r <;> rfl
  have hzero : ∀ z : Fin n, z ≠ x 0 → z ≠ x 1 → β x z = 0 := fun z hz0 hz1 ↦
    hβ_supp x z fun him ↦ by
      rcases Finset.mem_image.1 him with ⟨r, _, rfl⟩
      fin_cases r <;> first | exact hz0 rfl | exact hz1 rfl
  by_cases h01 : x 0 = x 1
  · rw [ite_eq_left h01]
    by_cases hy0 : y = x 0
    · rw [ite_eq_left hy0, hy0]
      have h1 := (hβ_sel x).sum_eq_one
      rw [Finset.sum_eq_single (x 0) (fun z _ hz ↦ hzero z hz (h01 ▸ hz))
        (fun h ↦ False.elim (h (Finset.mem_univ _)))] at h1
      exact h1.symm
    · rw [ite_eq_right hy0]; exact (hzero y hy0 (h01 ▸ hy0)).symm
  · rw [ite_eq_right h01]
    have hpair : β x (x 0) + β x (x 1) = 1 := by
      have h1 := (hβ_sel x).sum_eq_one
      have hsub : ∀ z ∈ Finset.univ, z ∉ ({x 0, x 1} : Finset (Fin n)) → β x z = 0 := by
        intro z _ hz; rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hz
        exact hzero z hz.1 hz.2
      rwa [← Finset.sum_subset (Finset.subset_univ ({x 0, x 1} : Finset (Fin n))) hsub,
        Finset.sum_pair h01] at h1
    dsimp only [w]
    split_ifs with hlt hy0 hy1 hy1' hy0'
    · rw [hy0, hx_pair]
    · rw [hy1, hx_pair]; linarith
    · exact (hzero y hy0 hy1).symm
    · rw [hy1', hx_pair]
    · rw [hy0', hx_pair]; linarith
    · exact (hzero y hy0' hy1').symm

/-- For any vectors `p₁, p₂, q : Fin n → ℝ`, the heterogeneous two-draft linear-program objective
`w ↦ ∑ i : Fin n, min (q i) (nonIidTwoDraftMarginal p₁ p₂ w i)` attains its maximum on
`{w | IsOrderedPairWeightMatrix w}`. -/
theorem exists_isMaxOn_nonIidTwoDraftLP {n : ℕ} (p₁ p₂ q : Fin n → ℝ) :
    ∃ wStar : Fin n → Fin n → ℝ,
      IsOrderedPairWeightMatrix wStar ∧
        IsMaxOn (fun w ↦ ∑ i : Fin n, min (q i) (nonIidTwoDraftMarginal p₁ p₂ w i))
          {w | IsOrderedPairWeightMatrix w} wStar :=
  exists_isMaxOn_orderedPair_of_diag_invariant
    (continuous_finset_sum _ _ fun i _ ↦
      continuous_const.min (continuous_nonIidTwoDraftMarginal p₁ p₂ i))
    (fun w ↦ Finset.sum_congr rfl fun i _ ↦
      congrArg (min (q i)) (nonIidTwoDraftMarginal_diag_zero p₁ p₂ w i))

/-- For probability distributions `p₁`, `p₂`, and `q` on `Fin n`, the supremum of the heterogeneous
two-draft LP objective `∑ i : Fin n, min (q i) (nonIidTwoDraftMarginal p₁ p₂ w i)` over
`{w | IsOrderedPairWeightMatrix w}` equals
`optimalSelectionAcceptProb (nonIidProductDraftDist ![p₁, p₂]) q`. -/
theorem nonIidTwoDraftLP_sSup_eq_optimalSelectionAcceptProb {n : ℕ}
    {p₁ p₂ q : Fin n → ℝ} (hp₁ : IsProbDist p₁) (hp₂ : IsProbDist p₂) (hq : IsProbDist q) :
    sSup ((fun w ↦ ∑ i : Fin n, min (q i) (nonIidTwoDraftMarginal p₁ p₂ w i)) ''
      {w | IsOrderedPairWeightMatrix w}) =
      optimalSelectionAcceptProb (nonIidProductDraftDist ![p₁, p₂]) q := by
  obtain ⟨wStar, hwStar, hmaxW⟩ := exists_isMaxOn_nonIidTwoDraftLP p₁ p₂ q
  obtain ⟨βStar, hβStar, hmaxB⟩ :=
    exists_isMaxOn_importanceAcceptProb (nonIidProductDraftDist ![p₁, p₂]) q
  obtain ⟨_, _, himp⟩ := composedSpeculativeKernel_attains_optimalSelectionAcceptProb
    (isProbDist_pairDraft hp₁ hp₂) hq hβStar hmaxB
  rw [csSup_eq_of_isMaxOn hwStar hmaxW, ← himp]
  refine le_antisymm ?_ ?_
  · rw [← importanceAcceptProb_nonIidOrderedPairKernel p₁ p₂ q wStar]
    exact hmaxB (isImportanceWeightedKernel_nonIidOrderedPairKernel hwStar)
  · obtain ⟨w, hw, rfl⟩ := exists_orderedPairWeights_eq_kernel hβStar
    rw [importanceAcceptProb_nonIidOrderedPairKernel]; exact hmaxW hw

/-- Whenever `wStar` maximizes the heterogeneous two-draft LP objective over
`{w | IsOrderedPairWeightMatrix w}` for probability distributions `p₁`, `p₂`, and `q`, its LP
objective equals `optimalSelectionAcceptProb (nonIidProductDraftDist ![p₁, p₂]) q`, and composing
`nonIidOrderedPairKernel wStar` with single-draft speculative sampling yields a target-preserving
selection kernel attaining `optimalSelectionAcceptProb (nonIidProductDraftDist ![p₁, p₂]) q`. -/
theorem nonIidTwoDraftLP_attains_optimalSelectionAcceptProb {n : ℕ}
    {p₁ p₂ q : Fin n → ℝ} (hp₁ : IsProbDist p₁) (hp₂ : IsProbDist p₂) (hq : IsProbDist q)
    {wStar : Fin n → Fin n → ℝ} (hwStar : IsOrderedPairWeightMatrix wStar)
    (hmax : IsMaxOn (fun w ↦ ∑ i : Fin n, min (q i) (nonIidTwoDraftMarginal p₁ p₂ w i))
      {w | IsOrderedPairWeightMatrix w} wStar) :
    (∑ i : Fin n, min (q i) (nonIidTwoDraftMarginal p₁ p₂ wStar i)) =
        optimalSelectionAcceptProb (nonIidProductDraftDist ![p₁, p₂]) q ∧
      IsTargetPreservingKernel (nonIidProductDraftDist ![p₁, p₂]) q
        (composedSpeculativeKernel (nonIidProductDraftDist ![p₁, p₂]) q
          (nonIidOrderedPairKernel wStar)) ∧
      selectionAcceptProb (nonIidProductDraftDist ![p₁, p₂])
        (composedSpeculativeKernel (nonIidProductDraftDist ![p₁, p₂]) q
          (nonIidOrderedPairKernel wStar)) =
        optimalSelectionAcceptProb (nonIidProductDraftDist ![p₁, p₂]) q := by
  have hobj : (∑ i : Fin n, min (q i) (nonIidTwoDraftMarginal p₁ p₂ wStar i)) =
      optimalSelectionAcceptProb (nonIidProductDraftDist ![p₁, p₂]) q := by
    rw [← nonIidTwoDraftLP_sSup_eq_optimalSelectionAcceptProb hp₁ hp₂ hq]
    exact (csSup_eq_of_isMaxOn hwStar hmax).symm
  have hβ : IsImportanceWeightedKernel (nonIidOrderedPairKernel wStar) :=
    isImportanceWeightedKernel_nonIidOrderedPairKernel hwStar
  have hmaxB : IsMaxOn (importanceAcceptProb (nonIidProductDraftDist ![p₁, p₂]) q)
      {β | IsImportanceWeightedKernel β} (nonIidOrderedPairKernel wStar) := by
    intro β hβ'; obtain ⟨w, hw, rfl⟩ := exists_orderedPairWeights_eq_kernel hβ'
    change importanceAcceptProb (nonIidProductDraftDist ![p₁, p₂]) q (nonIidOrderedPairKernel w) ≤
      importanceAcceptProb (nonIidProductDraftDist ![p₁, p₂]) q (nonIidOrderedPairKernel wStar)
    rw [importanceAcceptProb_nonIidOrderedPairKernel, importanceAcceptProb_nonIidOrderedPairKernel]
    exact hmax hw
  obtain ⟨htp, hsel, _⟩ := composedSpeculativeKernel_attains_optimalSelectionAcceptProb
    (isProbDist_pairDraft hp₁ hp₂) hq hβ hmaxB
  exact ⟨hobj, htp, hsel⟩

end OrderedPairLP

/-! ### Non-identical truncated LP, literal discrepancy, and sharp repair
(`appendix/noniid_bin.tex`, lines 14--26) -/

section NonIidTruncatedLP

private lemma finset_univ_eq_union_cutoff (n s : ℕ) :
    (Finset.univ : Finset (Fin n)) =
      (Finset.univ.filter fun i : Fin n ↦ i.val < s) ∪
        (Finset.univ.filter fun i : Fin n ↦ s ≤ i.val) := by
  ext i; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
  exact lt_or_ge i.val s

private lemma disjoint_filter_cutoff (n s : ℕ) :
    Disjoint (Finset.univ.filter fun i : Fin n ↦ i.val < s)
      (Finset.univ.filter fun i : Fin n ↦ s ≤ i.val) :=
  Finset.disjoint_left.2 fun i hi1 hi2 ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi1 hi2; omega

private lemma filter_gt_split_cutoff {n s : ℕ} {i : Fin n} (his : i.val < s) :
    (Finset.univ.filter fun j : Fin n ↦ i < j) =
      (Finset.univ.filter fun j : Fin n ↦ i < j ∧ j.val < s) ∪
        (Finset.univ.filter fun j : Fin n ↦ s ≤ j.val) ∧
    Disjoint (Finset.univ.filter fun j : Fin n ↦ i < j ∧ j.val < s)
      (Finset.univ.filter fun j : Fin n ↦ s ≤ j.val) := by
  refine ⟨by ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
    Fin.lt_def]; omega, Finset.disjoint_left.2 fun j hj1 hj2 ↦ ?_⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj1 hj2; omega

/-- Truncated ordered-pair weight completion on `Fin n` with cutoff `s : ℕ`: sets the weight to `1`
whenever `(i.val < s ∧ s ≤ j.val)`, `(s ≤ i.val ∧ j.val < s)`, or `(s ≤ i.val ∧ s ≤ j.val ∧ i ≠ j)`,
while retaining `w i j` on `{i | i.val < s}` pairs. -/
def nonIidTruncatedWeights {n : ℕ} (s : ℕ) (w : Fin n → Fin n → ℝ) (i j : Fin n) : ℝ :=
  if i.val < s ∧ s ≤ j.val then 1
  else if s ≤ i.val ∧ j.val < s then 1
  else if s ≤ i.val ∧ s ≤ j.val ∧ i ≠ j then 1
  else w i j

lemma nonIidTruncatedWeights_def {n : ℕ} (s : ℕ) (w : Fin n → Fin n → ℝ) :
    nonIidTruncatedWeights s w = fun i j ↦
      if i.val < s ∧ s ≤ j.val then 1
      else if s ≤ i.val ∧ j.val < s then 1
      else if s ≤ i.val ∧ s ≤ j.val ∧ i ≠ j then 1
      else w i j := rfl

@[simp, grind =]
lemma nonIidTruncatedWeights_apply {n : ℕ} (s : ℕ) (w : Fin n → Fin n → ℝ) (i j : Fin n) :
    nonIidTruncatedWeights s w i j =
      if i.val < s ∧ s ≤ j.val then 1
      else if s ≤ i.val ∧ j.val < s then 1
      else if s ≤ i.val ∧ s ≤ j.val ∧ i ≠ j then 1
      else w i j := rfl

private lemma nonIidTruncatedWeights_lt {n s : ℕ} (w : Fin n → Fin n → ℝ) {i j : Fin n}
    (hi : i.val < s) (hj : j.val < s) : nonIidTruncatedWeights s w i j = w i j := by
  rw [nonIidTruncatedWeights_apply]; split_ifs <;> first | rfl | omega

private lemma nonIidTruncatedWeights_ge_left {n s : ℕ} (w : Fin n → Fin n → ℝ) {i j : Fin n}
    (hij : i ≠ j) (hi : s ≤ i.val) : nonIidTruncatedWeights s w i j = 1 := by
  simp only [nonIidTruncatedWeights_apply, hij, ne_eq, not_false_eq_true, and_true]
  split_ifs <;> first | rfl | omega

private lemma nonIidTruncatedWeights_ge_right {n s : ℕ} (w : Fin n → Fin n → ℝ) {i j : Fin n}
    (hij : i ≠ j) (hj : s ≤ j.val) : nonIidTruncatedWeights s w i j = 1 := by
  simp only [nonIidTruncatedWeights_apply, hij, ne_eq, not_false_eq_true, and_true]
  split_ifs <;> first | rfl | omega

/-- Whenever `w` satisfies `IsOrderedPairWeightMatrix w`, the truncated completion
`nonIidTruncatedWeights s w` also satisfies `IsOrderedPairWeightMatrix`. -/
theorem nonIidTruncatedWeights_valid {n : ℕ} (s : ℕ) {w : Fin n → Fin n → ℝ}
    (hw : IsOrderedPairWeightMatrix w) :
    IsOrderedPairWeightMatrix (nonIidTruncatedWeights s w) := by
  refine ⟨fun i j hij ↦ ?_, fun i j hij ↦ ?_⟩
  · rw [nonIidTruncatedWeights_apply]; split_ifs <;> first | exact zero_le_one | exact hw.1 i j hij
  · rw [nonIidTruncatedWeights_apply]; split_ifs <;> first | exact le_rfl | exact hw.2 i j hij

/-- Unrepaired truncated marginal expression on `Fin n` with cutoff `s : ℕ` that leaves the two
`i < j` sums ranging over all `j > i` in `Fin n` while simultaneously adding the cross-term sum
`∑_{s ≤ j.val} (p₁ j * p₂ i + p₁ i * p₂ j)` when `i.val < s`. -/
def nonIidTruncatedFormulaLiteral {n : ℕ} (s : ℕ) (p₁ p₂ : Fin n → ℝ)
    (w : Fin n → Fin n → ℝ) (i : Fin n) : ℝ :=
  if i.val < s then
    p₁ i * p₂ i +
      (∑ j ∈ Finset.univ.filter fun j : Fin n ↦ j < i, p₁ i * p₂ j * (1 - w i j)) +
      (∑ j ∈ Finset.univ.filter fun j : Fin n ↦ i < j, p₁ i * p₂ j * w i j) +
      (∑ j ∈ Finset.univ.filter fun j : Fin n ↦ j < i, p₁ j * p₂ i * (1 - w j i)) +
      (∑ j ∈ Finset.univ.filter fun j : Fin n ↦ i < j, p₁ j * p₂ i * w j i) +
      ∑ j ∈ Finset.univ.filter fun j : Fin n ↦ s ≤ j.val, (p₁ j * p₂ i + p₁ i * p₂ j)
  else
    p₁ i * p₂ i + ∑ j ∈ Finset.univ.filter fun j : Fin n ↦ i < j, (p₁ j * p₂ i + p₁ i * p₂ j)

lemma nonIidTruncatedFormulaLiteral_def {n : ℕ} (s : ℕ) (p₁ p₂ : Fin n → ℝ)
    (w : Fin n → Fin n → ℝ) :
    nonIidTruncatedFormulaLiteral s p₁ p₂ w = fun i ↦
      if i.val < s then
        p₁ i * p₂ i +
          (∑ j ∈ Finset.univ.filter fun j : Fin n ↦ j < i, p₁ i * p₂ j * (1 - w i j)) +
          (∑ j ∈ Finset.univ.filter fun j : Fin n ↦ i < j, p₁ i * p₂ j * w i j) +
          (∑ j ∈ Finset.univ.filter fun j : Fin n ↦ j < i, p₁ j * p₂ i * (1 - w j i)) +
          (∑ j ∈ Finset.univ.filter fun j : Fin n ↦ i < j, p₁ j * p₂ i * w j i) +
          ∑ j ∈ Finset.univ.filter fun j : Fin n ↦ s ≤ j.val, (p₁ j * p₂ i + p₁ i * p₂ j)
      else
        p₁ i * p₂ i +
          ∑ j ∈ Finset.univ.filter fun j : Fin n ↦ i < j, (p₁ j * p₂ i + p₁ i * p₂ j) := rfl

@[simp, grind =]
lemma nonIidTruncatedFormulaLiteral_apply {n : ℕ} (s : ℕ) (p₁ p₂ : Fin n → ℝ)
    (w : Fin n → Fin n → ℝ) (i : Fin n) :
    nonIidTruncatedFormulaLiteral s p₁ p₂ w i =
      if i.val < s then
        p₁ i * p₂ i +
          (∑ j ∈ Finset.univ.filter fun j : Fin n ↦ j < i, p₁ i * p₂ j * (1 - w i j)) +
          (∑ j ∈ Finset.univ.filter fun j : Fin n ↦ i < j, p₁ i * p₂ j * w i j) +
          (∑ j ∈ Finset.univ.filter fun j : Fin n ↦ j < i, p₁ j * p₂ i * (1 - w j i)) +
          (∑ j ∈ Finset.univ.filter fun j : Fin n ↦ i < j, p₁ j * p₂ i * w j i) +
          ∑ j ∈ Finset.univ.filter fun j : Fin n ↦ s ≤ j.val, (p₁ j * p₂ i + p₁ i * p₂ j)
      else
        p₁ i * p₂ i +
          ∑ j ∈ Finset.univ.filter fun j : Fin n ↦ i < j, (p₁ j * p₂ i + p₁ i * p₂ j) := rfl

/-- Repaired closed-form truncated marginal distribution on `Fin n` with cutoff `s : ℕ` for two
independent heterogeneous drafts `p₁, p₂`: restricts the two `i < j` weighted sums in the
`i.val < s` branch to `j.val < s` so cross-pairs are counted once. -/
def nonIidTruncatedFormulaRepaired {n : ℕ} (s : ℕ) (p₁ p₂ : Fin n → ℝ)
    (w : Fin n → Fin n → ℝ) (i : Fin n) : ℝ :=
  if i.val < s then
    p₁ i * p₂ i +
      (∑ j ∈ Finset.univ.filter fun j : Fin n ↦ j < i, p₁ i * p₂ j * (1 - w i j)) +
      (∑ j ∈ Finset.univ.filter fun j : Fin n ↦ i < j ∧ j.val < s, p₁ i * p₂ j * w i j) +
      (∑ j ∈ Finset.univ.filter fun j : Fin n ↦ j < i, p₁ j * p₂ i * (1 - w j i)) +
      (∑ j ∈ Finset.univ.filter fun j : Fin n ↦ i < j ∧ j.val < s, p₁ j * p₂ i * w j i) +
      ∑ j ∈ Finset.univ.filter fun j : Fin n ↦ s ≤ j.val, (p₁ j * p₂ i + p₁ i * p₂ j)
  else
    p₁ i * p₂ i + ∑ j ∈ Finset.univ.filter fun j : Fin n ↦ i < j, (p₁ j * p₂ i + p₁ i * p₂ j)

lemma nonIidTruncatedFormulaRepaired_def {n : ℕ} (s : ℕ) (p₁ p₂ : Fin n → ℝ)
    (w : Fin n → Fin n → ℝ) :
    nonIidTruncatedFormulaRepaired s p₁ p₂ w = fun i ↦
      if i.val < s then
        p₁ i * p₂ i +
          (∑ j ∈ Finset.univ.filter fun j : Fin n ↦ j < i, p₁ i * p₂ j * (1 - w i j)) +
          (∑ j ∈ Finset.univ.filter fun j : Fin n ↦ i < j ∧ j.val < s, p₁ i * p₂ j * w i j) +
          (∑ j ∈ Finset.univ.filter fun j : Fin n ↦ j < i, p₁ j * p₂ i * (1 - w j i)) +
          (∑ j ∈ Finset.univ.filter fun j : Fin n ↦ i < j ∧ j.val < s, p₁ j * p₂ i * w j i) +
          ∑ j ∈ Finset.univ.filter fun j : Fin n ↦ s ≤ j.val, (p₁ j * p₂ i + p₁ i * p₂ j)
      else
        p₁ i * p₂ i +
          ∑ j ∈ Finset.univ.filter fun j : Fin n ↦ i < j, (p₁ j * p₂ i + p₁ i * p₂ j) := rfl

@[simp, grind =]
lemma nonIidTruncatedFormulaRepaired_apply {n : ℕ} (s : ℕ) (p₁ p₂ : Fin n → ℝ)
    (w : Fin n → Fin n → ℝ) (i : Fin n) :
    nonIidTruncatedFormulaRepaired s p₁ p₂ w i =
      if i.val < s then
        p₁ i * p₂ i +
          (∑ j ∈ Finset.univ.filter fun j : Fin n ↦ j < i, p₁ i * p₂ j * (1 - w i j)) +
          (∑ j ∈ Finset.univ.filter fun j : Fin n ↦ i < j ∧ j.val < s, p₁ i * p₂ j * w i j) +
          (∑ j ∈ Finset.univ.filter fun j : Fin n ↦ j < i, p₁ j * p₂ i * (1 - w j i)) +
          (∑ j ∈ Finset.univ.filter fun j : Fin n ↦ i < j ∧ j.val < s, p₁ j * p₂ i * w j i) +
          ∑ j ∈ Finset.univ.filter fun j : Fin n ↦ s ≤ j.val, (p₁ j * p₂ i + p₁ i * p₂ j)
      else
        p₁ i * p₂ i +
          ∑ j ∈ Finset.univ.filter fun j : Fin n ↦ i < j, (p₁ j * p₂ i + p₁ i * p₂ j) := rfl

/-- Evaluating `nonIidTwoDraftMarginal p₁ p₂` at the truncated weight completion
`nonIidTruncatedWeights s w` yields `nonIidTruncatedFormulaRepaired s p₁ p₂ w` identically. -/
theorem nonIidTwoDraftMarginal_nonIidTruncatedWeights {n : ℕ} (s : ℕ)
    (p₁ p₂ : Fin n → ℝ) (w : Fin n → Fin n → ℝ) :
    nonIidTwoDraftMarginal p₁ p₂ (nonIidTruncatedWeights s w) =
      nonIidTruncatedFormulaRepaired s p₁ p₂ w := by
  ext i
  rw [nonIidTwoDraftMarginal_apply, nonIidTruncatedFormulaRepaired_apply]
  split_ifs with his
  · obtain ⟨hR_split, hR_disj⟩ := filter_gt_split_cutoff his
    have h1 : (∑ j ∈ Finset.univ.filter fun j : Fin n ↦ j < i,
        p₁ i * p₂ j * (1 - nonIidTruncatedWeights s w i j)) =
        ∑ j ∈ Finset.univ.filter fun j : Fin n ↦ j < i, p₁ i * p₂ j * (1 - w i j) :=
      Finset.sum_congr rfl fun j hj ↦ by
        rw [nonIidTruncatedWeights_lt w his (lt_trans (Finset.mem_filter.1 hj).2 his)]
    have h3 : (∑ j ∈ Finset.univ.filter fun j : Fin n ↦ j < i,
        p₁ j * p₂ i * (1 - nonIidTruncatedWeights s w j i)) =
        ∑ j ∈ Finset.univ.filter fun j : Fin n ↦ j < i, p₁ j * p₂ i * (1 - w j i) :=
      Finset.sum_congr rfl fun j hj ↦ by
        rw [nonIidTruncatedWeights_lt w (lt_trans (Finset.mem_filter.1 hj).2 his) his]
    have h2 : (∑ j ∈ Finset.univ.filter fun j : Fin n ↦ i < j,
        p₁ i * p₂ j * nonIidTruncatedWeights s w i j) =
        (∑ j ∈ Finset.univ.filter fun j : Fin n ↦ i < j ∧ j.val < s, p₁ i * p₂ j * w i j) +
          ∑ j ∈ Finset.univ.filter fun j : Fin n ↦ s ≤ j.val, p₁ i * p₂ j := by
      rw [hR_split, Finset.sum_union hR_disj]
      refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun j hj ↦ ?_)
        (Finset.sum_congr rfl fun j hj ↦ ?_)
      · rw [nonIidTruncatedWeights_lt w his (Finset.mem_filter.1 hj).2.2]
      · have hsj : s ≤ j.val := (Finset.mem_filter.1 hj).2
        rw [nonIidTruncatedWeights_ge_right w (fun h ↦ by subst h; omega) hsj, mul_one]
    have h4 : (∑ j ∈ Finset.univ.filter fun j : Fin n ↦ i < j,
        p₁ j * p₂ i * nonIidTruncatedWeights s w j i) =
        (∑ j ∈ Finset.univ.filter fun j : Fin n ↦ i < j ∧ j.val < s, p₁ j * p₂ i * w j i) +
          ∑ j ∈ Finset.univ.filter fun j : Fin n ↦ s ≤ j.val, p₁ j * p₂ i := by
      rw [hR_split, Finset.sum_union hR_disj]
      refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun j hj ↦ ?_)
        (Finset.sum_congr rfl fun j hj ↦ ?_)
      · rw [nonIidTruncatedWeights_lt w (Finset.mem_filter.1 hj).2.2 his]
      · have hsj : s ≤ j.val := (Finset.mem_filter.1 hj).2
        rw [nonIidTruncatedWeights_ge_left w (fun h ↦ by subst h; omega) hsj, mul_one]
    rw [h1, h2, h3, h4, Finset.sum_add_distrib]; ring
  · have hsi : s ≤ i.val := Nat.le_of_not_lt his
    have h1 : (∑ j ∈ Finset.univ.filter fun j : Fin n ↦ j < i,
        p₁ i * p₂ j * (1 - nonIidTruncatedWeights s w i j)) = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by
        rw [nonIidTruncatedWeights_ge_left w (Finset.mem_filter.1 hj).2.ne' hsi]; ring
    have h3 : (∑ j ∈ Finset.univ.filter fun j : Fin n ↦ j < i,
        p₁ j * p₂ i * (1 - nonIidTruncatedWeights s w j i)) = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by
        rw [nonIidTruncatedWeights_ge_right w (Finset.mem_filter.1 hj).2.ne hsi]; ring
    have h2 : (∑ j ∈ Finset.univ.filter fun j : Fin n ↦ i < j,
        p₁ i * p₂ j * nonIidTruncatedWeights s w i j) =
        ∑ j ∈ Finset.univ.filter fun j : Fin n ↦ i < j, p₁ i * p₂ j :=
      Finset.sum_congr rfl fun j hj ↦ by
        rw [nonIidTruncatedWeights_ge_left w (Finset.mem_filter.1 hj).2.ne hsi, mul_one]
    have h4 : (∑ j ∈ Finset.univ.filter fun j : Fin n ↦ i < j,
        p₁ j * p₂ i * nonIidTruncatedWeights s w j i) =
        ∑ j ∈ Finset.univ.filter fun j : Fin n ↦ i < j, p₁ j * p₂ i :=
      Finset.sum_congr rfl fun j hj ↦ by
        rw [nonIidTruncatedWeights_ge_right w (Finset.mem_filter.1 hj).2.ne' hsi, mul_one]
    rw [h1, h2, h3, h4, Finset.sum_add_distrib]; ring

/-- For any probability distributions `p₁` and `p₂` on `Fin n` and any matrix
`w : Fin n → Fin n → ℝ`, `nonIidTruncatedFormulaRepaired s p₁ p₂ w` sums to `1`. -/
theorem sum_nonIidTruncatedFormulaRepaired_eq_one {n : ℕ} (s : ℕ)
    {p₁ p₂ : Fin n → ℝ} (hp₁ : IsProbDist p₁) (hp₂ : IsProbDist p₂) (w : Fin n → Fin n → ℝ) :
    (∑ i : Fin n, nonIidTruncatedFormulaRepaired s p₁ p₂ w i) = 1 := by
  simp_rw [← nonIidTwoDraftMarginal_nonIidTruncatedWeights]
  exact sum_nonIidTwoDraftMarginal_eq_one hp₁ hp₂ (nonIidTruncatedWeights s w)

/-- Whenever `p₁` and `p₂` are probability distributions on `Fin n` and `w` satisfies
`IsOrderedPairWeightMatrix w`, `nonIidTruncatedFormulaRepaired s p₁ p₂ w` is a probability
distribution on `Fin n`. -/
theorem isProbDist_nonIidTruncatedFormulaRepaired {n : ℕ} (s : ℕ)
    {p₁ p₂ : Fin n → ℝ} (hp₁ : IsProbDist p₁) (hp₂ : IsProbDist p₂)
    {w : Fin n → Fin n → ℝ} (hw : IsOrderedPairWeightMatrix w) :
    IsProbDist (nonIidTruncatedFormulaRepaired s p₁ p₂ w) := by
  rw [← nonIidTwoDraftMarginal_nonIidTruncatedWeights]
  exact isProbDist_nonIidTwoDraftMarginal hp₁ hp₂ (nonIidTruncatedWeights_valid s hw)

/-- If an ordered-pair weight matrix `w'` sets `w' i j = w' j i = 1` on cross-pairs between
`{i | i.val < s}` and `{j | s ≤ j.val}` while setting `w' i j = 1` and `w' j i = 0` for tail pairs
`s ≤ i.val` with `i < j`, then for `s ≤ i.val` the induced marginal equals
`p₁ i * p₂ i + (∑_{j < i, s ≤ j.val} p₁ i * p₂ j) + (∑_{i < j} p₁ i * p₂ j)` (always selecting the
first draft `X_1` when both drafts fall in `{j | s ≤ j.val}`). -/
theorem nonIidTwoDraftMarginal_tail_of_zero_gt {n : ℕ} (s : ℕ) (p₁ p₂ : Fin n → ℝ)
    {w' : Fin n → Fin n → ℝ}
    (hcross₁ : ∀ i j : Fin n, i.val < s → s ≤ j.val → w' i j = 1)
    (hcross₂ : ∀ i j : Fin n, s ≤ i.val → j.val < s → w' i j = 1)
    (htail_lt : ∀ i j : Fin n, s ≤ i.val → i < j → w' i j = 1)
    (htail_gt : ∀ i j : Fin n, s ≤ i.val → i < j → w' j i = 0)
    {i : Fin n} (hi : s ≤ i.val) :
    nonIidTwoDraftMarginal p₁ p₂ w' i =
      p₁ i * p₂ i +
        (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j < i ∧ s ≤ j.val), p₁ i * p₂ j) +
        ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i < j), p₁ i * p₂ j := by
  rw [nonIidTwoDraftMarginal_apply]
  let L₁ : Finset (Fin n) := Finset.univ.filter fun j : Fin n ↦ j < i ∧ j.val < s
  let L₂ : Finset (Fin n) := Finset.univ.filter fun j : Fin n ↦ j < i ∧ s ≤ j.val
  have hL_split : (Finset.univ.filter fun j : Fin n ↦ j < i) = L₁ ∪ L₂ := by
    ext j; simp only [L₁, L₂, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    exact ⟨fun h ↦ (lt_or_ge j.val s).imp (⟨h, ·⟩) (⟨h, ·⟩), fun h ↦ h.elim And.left And.left⟩
  have hL_disj : Disjoint L₁ L₂ := Finset.disjoint_left.2 fun j hj1 hj2 ↦ by
    simp only [L₁, L₂, Finset.mem_filter, Finset.mem_univ, true_and] at hj1 hj2; omega
  have h1 : (∑ j ∈ Finset.univ.filter fun j : Fin n ↦ j < i, p₁ i * p₂ j * (1 - w' i j)) =
      ∑ j ∈ L₂, p₁ i * p₂ j := by
    rw [hL_split, Finset.sum_union hL_disj]
    have hL₁ : (∑ j ∈ L₁, p₁ i * p₂ j * (1 - w' i j)) = 0 := Finset.sum_eq_zero fun j hj ↦ by
      rw [hcross₂ i j hi (Finset.mem_filter.1 hj).2.2]; ring
    have hL₂ : (∑ j ∈ L₂, p₁ i * p₂ j * (1 - w' i j)) = ∑ j ∈ L₂, p₁ i * p₂ j :=
      Finset.sum_congr rfl fun j hj ↦ by
        rcases (Finset.mem_filter.1 hj).2 with ⟨hji, hsj⟩; rw [htail_gt j i hsj hji]; ring
    rw [hL₁, zero_add, hL₂]
  have h2 : (∑ j ∈ Finset.univ.filter fun j : Fin n ↦ i < j, p₁ i * p₂ j * w' i j) =
      ∑ j ∈ Finset.univ.filter fun j : Fin n ↦ i < j, p₁ i * p₂ j :=
    Finset.sum_congr rfl fun j hj ↦ by rw [htail_lt i j hi (Finset.mem_filter.1 hj).2, mul_one]
  have h3 : (∑ j ∈ Finset.univ.filter fun j : Fin n ↦ j < i, p₁ j * p₂ i * (1 - w' j i)) = 0 :=
    Finset.sum_eq_zero fun j hj ↦ by
      have hji : j < i := (Finset.mem_filter.1 hj).2
      rcases lt_or_ge j.val s with hjs | hsj
      · rw [hcross₁ j i hjs hi]; ring
      · rw [htail_lt j i hsj hji]; ring
  have h4 : (∑ j ∈ Finset.univ.filter fun j : Fin n ↦ i < j, p₁ j * p₂ i * w' j i) = 0 :=
    Finset.sum_eq_zero fun j hj ↦ by rw [htail_gt i j hi (Finset.mem_filter.1 hj).2, mul_zero]
  rw [h1, h2, h3, h4]; ring

/-- Universal excess identity for `nonIidTruncatedFormulaLiteral`: for any probability distributions
`p₁` and `p₂` on `Fin n` and any matrix `w : Fin n → Fin n → ℝ`, the sum of
`nonIidTruncatedFormulaLiteral s p₁ p₂ w` equals `1` plus the double-counted cross-block weight sum
over `i.val < s ≤ j.val`. -/
theorem sum_nonIidTruncatedFormulaLiteral_eq {n : ℕ} (s : ℕ)
    {p₁ p₂ : Fin n → ℝ} (hp₁ : IsProbDist p₁) (hp₂ : IsProbDist p₂) (w : Fin n → Fin n → ℝ) :
    (∑ i : Fin n, nonIidTruncatedFormulaLiteral s p₁ p₂ w i) =
      1 + ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.val < s),
        ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ s ≤ j.val),
          (p₁ i * p₂ j * w i j + p₁ j * p₂ i * w j i) := by
  have hdiff : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      nonIidTruncatedFormulaLiteral s p₁ p₂ w i =
        nonIidTruncatedFormulaRepaired s p₁ p₂ w i +
          if i.val < s then
            ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ s ≤ j.val),
              (p₁ i * p₂ j * w i j + p₁ j * p₂ i * w j i)
          else 0 := fun i _ ↦ by
    rw [nonIidTruncatedFormulaLiteral_apply, nonIidTruncatedFormulaRepaired_apply]
    split_ifs with his
    · obtain ⟨hR_split, hR_disj⟩ := filter_gt_split_cutoff his
      have hadd : (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ s ≤ j.val),
          (p₁ i * p₂ j * w i j + p₁ j * p₂ i * w j i)) =
          (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ s ≤ j.val), p₁ i * p₂ j * w i j) +
            ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ s ≤ j.val), p₁ j * p₂ i * w j i :=
        Finset.sum_add_distrib
      rw [hR_split, Finset.sum_union hR_disj, Finset.sum_union hR_disj, hadd]; ring
    · ring
  rw [Finset.sum_congr rfl hdiff, Finset.sum_add_distrib,
    sum_nonIidTruncatedFormulaRepaired_eq_one s hp₁ hp₂ w, ← Finset.sum_filter]

/-- Explicit counterexample on `Fin 2` with cutoff `s = 1` and distinct strictly positive sorted
distributions `p₁ = (1/3, 2/3)`, `p₂ = (2/3, 1/3)`, and `q = (3/4, 1/4)`: `q i - p₁ i * p₂ i` is
strictly decreasing (`19/36 > 1/36`), every valid ordered-pair weight matrix `w` setting cross
weight `w 0 1 = 1` gives `∑ i, nonIidTruncatedFormulaLiteral 1 p₁ p₂ w i ≥ 10 / 9 ≠ 1`, and the
truncated weight completion of `1 / 2` gives exact total mass `14 / 9`. -/
theorem nonIidTruncatedFormulaLiteral_counterexample :
    let p₁ : Fin 2 → ℝ := ![1 / 3, 2 / 3]
    let p₂ : Fin 2 → ℝ := ![2 / 3, 1 / 3]
    let q : Fin 2 → ℝ := ![3 / 4, 1 / 4]
    (IsProbDist p₁ ∧ IsProbDist p₂ ∧ IsProbDist q ∧ p₁ ≠ p₂) ∧
      StrictAnti (fun i : Fin 2 ↦ q i - p₁ i * p₂ i) ∧
      (∀ w : Fin 2 → Fin 2 → ℝ, IsOrderedPairWeightMatrix w → w 0 1 = 1 →
        10 / 9 ≤ ∑ i : Fin 2, nonIidTruncatedFormulaLiteral 1 p₁ p₂ w i ∧
          (∑ i : Fin 2, nonIidTruncatedFormulaLiteral 1 p₁ p₂ w i) ≠ 1) ∧
      (∑ i : Fin 2,
        nonIidTruncatedFormulaLiteral 1 p₁ p₂
          (nonIidTruncatedWeights 1 (fun _ _ ↦ 1 / 2)) i) = 14 / 9 := by
  intro p₁ p₂ q
  have hp₁ : IsProbDist p₁ := isProbDist_iff.mpr
    ⟨fun i ↦ by fin_cases i <;> dsimp [p₁] <;> norm_num, by simp [p₁]; norm_num⟩
  have hp₂ : IsProbDist p₂ := isProbDist_iff.mpr
    ⟨fun i ↦ by fin_cases i <;> dsimp [p₂] <;> norm_num, by simp [p₂]; norm_num⟩
  have hq : IsProbDist q := isProbDist_iff.mpr
    ⟨fun i ↦ by fin_cases i <;> dsimp [q] <;> norm_num, by simp [q]; norm_num⟩
  have hne12 : p₁ ≠ p₂ := fun h ↦ by have h0 := congr_fun h 0; simp [p₁, p₂] at h0; norm_num at h0
  have hanti : StrictAnti (fun i : Fin 2 ↦ q i - p₁ i * p₂ i) := fun i j hij ↦ by
    fin_cases i <;> fin_cases j
    all_goals first | exact absurd hij (by decide) | (dsimp [p₁, p₂, q]; norm_num)
  have hf_lt : (Finset.univ.filter fun i : Fin 2 ↦ i.val < 1) = {0} := by decide
  have hf_ge : (Finset.univ.filter fun j : Fin 2 ↦ 1 ≤ j.val) = {1} := by decide
  refine ⟨⟨hp₁, hp₂, hq, hne12⟩, hanti, fun w hw hw01 ↦ ?_, ?_⟩
  · rw [sum_nonIidTruncatedFormulaLiteral_eq 1 hp₁ hp₂ w, hf_lt, hf_ge,
      Finset.sum_singleton, Finset.sum_singleton, hw01]
    have hw10 : 0 ≤ w 1 0 := hw.1 1 0 (by decide)
    dsimp [p₁, p₂]; exact ⟨by linarith, by linarith⟩
  · rw [sum_nonIidTruncatedFormulaLiteral_eq 1 hp₁ hp₂, hf_lt, hf_ge,
      Finset.sum_singleton, Finset.sum_singleton]
    dsimp [p₁, p₂, nonIidTruncatedWeights]; norm_num

/-- The full repaired heterogeneous truncated-LP objective decomposes into the `s`-token prefix
objective `∑_{i < s} min (q i) (nonIidTruncatedFormulaRepaired s p₁ p₂ w i)` plus a constant tail
sum over `s ≤ i.val` independent of `w`. -/
theorem nonIidTruncatedObjective_split {n : ℕ} (s : ℕ) (p₁ p₂ q : Fin n → ℝ)
    (w : Fin n → Fin n → ℝ) :
    (∑ i : Fin n, min (q i) (nonIidTruncatedFormulaRepaired s p₁ p₂ w i)) =
      (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.val < s),
        min (q i) (nonIidTruncatedFormulaRepaired s p₁ p₂ w i)) +
      ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ s ≤ i.val),
        min (q i) (p₁ i * p₂ i +
          ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i < j), (p₁ j * p₂ i + p₁ i * p₂ j)) := by
  conv_lhs => rw [finset_univ_eq_union_cutoff n s, Finset.sum_union (disjoint_filter_cutoff n s)]
  refine congrArg (_ + ·) (Finset.sum_congr rfl fun i hi ↦ ?_)
  rw [nonIidTruncatedFormulaRepaired_apply, ite_eq_right (not_lt.2 (Finset.mem_filter.1 hi).2)]

/-- Because the tail sum over `s ≤ i.val` is independent of `w`, maximizing the full objective
`∑ i, min (q i) (nonIidTruncatedFormulaRepaired s p₁ p₂ w i)` over any constraint set `S` is
equivalent to maximizing the `s`-token prefix objective over `S`. -/
theorem isMaxOn_nonIidTruncatedObjective_iff {n : ℕ} (s : ℕ) (p₁ p₂ q : Fin n → ℝ)
    (S : Set (Fin n → Fin n → ℝ)) (w₀ : Fin n → Fin n → ℝ) :
    IsMaxOn (fun w ↦ ∑ i : Fin n, min (q i) (nonIidTruncatedFormulaRepaired s p₁ p₂ w i)) S w₀ ↔
      IsMaxOn (fun w ↦ ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.val < s),
        min (q i) (nonIidTruncatedFormulaRepaired s p₁ p₂ w i)) S w₀ := by
  simp only [IsMaxOn, IsMaxFilter, Filter.eventually_principal]
  constructor <;> intro hmax w hw <;>
    linarith [hmax w hw, nonIidTruncatedObjective_split s p₁ p₂ q w,
      nonIidTruncatedObjective_split s p₁ p₂ q w₀]

/-- For any `s : ℕ` and vectors `p₁, p₂, q : Fin n → ℝ`, the `s`-token heterogeneous prefix LP
objective `w ↦ ∑_{i < s} min (q i) (nonIidTruncatedFormulaRepaired s p₁ p₂ w i)` attains its
maximum on `{w | IsOrderedPairWeightMatrix w}`. -/
theorem exists_isMaxOn_nonIidTruncatedPrefixObjective {n : ℕ} (s : ℕ) (p₁ p₂ q : Fin n → ℝ) :
    ∃ wAlg : Fin n → Fin n → ℝ,
      IsOrderedPairWeightMatrix wAlg ∧
        IsMaxOn
          (fun w ↦ ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.val < s),
            min (q i) (nonIidTruncatedFormulaRepaired s p₁ p₂ w i))
          {w | IsOrderedPairWeightMatrix w} wAlg := by
  have hcont_w : Continuous (nonIidTruncatedWeights (n := n) s) :=
    continuous_pi fun i ↦ continuous_pi fun j ↦ by
      simp_rw [nonIidTruncatedWeights_apply]
      split_ifs <;>
        first | exact continuous_const | exact (continuous_apply j).comp (continuous_apply i)
  refine exists_isMaxOn_orderedPair_of_diag_invariant ?_ fun w ↦ ?_
  · refine continuous_finset_sum _ _ fun i _ ↦ continuous_const.min ?_
    simp_rw [← nonIidTwoDraftMarginal_nonIidTruncatedWeights]
    exact (continuous_nonIidTwoDraftMarginal p₁ p₂ i).comp hcont_w
  · refine Finset.sum_congr rfl fun i _ ↦ congrArg (min (q i)) ?_
    simp_rw [← nonIidTwoDraftMarginal_nonIidTruncatedWeights]
    rw [← nonIidTwoDraftMarginal_diag_zero p₁ p₂ (nonIidTruncatedWeights s w) i]
    refine congrArg (fun u ↦ nonIidTwoDraftMarginal p₁ p₂ u i) (funext fun a ↦ funext fun b ↦ ?_)
    by_cases hab : a = b
    · subst hab
      simp only [nonIidTruncatedWeights_apply, ne_eq, not_true_eq_false, and_false, ↓reduceIte]
      split_ifs <;> first | rfl | omega
    · simp only [nonIidTruncatedWeights_apply, hab, ↓reduceIte]

/-- For any optimal full-alphabet ordered-pair weight matrix `wStar` maximizing
`∑ i, min (q i) (nonIidTwoDraftMarginal p₁ p₂ w i)` on `{w | IsOrderedPairWeightMatrix w}`, the
truncated completion `nonIidTruncatedWeights s wStar` induces a target-preserving two-step
speculative kernel whose intermediate LP objective and selection acceptance probability are both at
least `optimalSelectionAcceptProb (nonIidProductDraftDist ![p₁, p₂]) q` minus the tail penalty
`∑_{i ≥ s} max (q i - p₁ i * p₂ i) 0`. -/
theorem nonIidTruncated_suboptimality_bound {n : ℕ} (s : ℕ)
    {p₁ p₂ q : Fin n → ℝ} (hp₁ : IsProbDist p₁) (hp₂ : IsProbDist p₂) (hq : IsProbDist q)
    {wStar : Fin n → Fin n → ℝ} (hwStar : IsOrderedPairWeightMatrix wStar)
    (hmax : IsMaxOn (fun w ↦ ∑ i : Fin n, min (q i) (nonIidTwoDraftMarginal p₁ p₂ w i))
      {w | IsOrderedPairWeightMatrix w} wStar) :
    IsTargetPreservingKernel (nonIidProductDraftDist ![p₁, p₂]) q
      (composedSpeculativeKernel (nonIidProductDraftDist ![p₁, p₂]) q
        (nonIidOrderedPairKernel (nonIidTruncatedWeights s wStar))) ∧
    optimalSelectionAcceptProb (nonIidProductDraftDist ![p₁, p₂]) q -
      (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ s ≤ i.val), max (q i - p₁ i * p₂ i) 0) ≤
      ∑ i : Fin n, min (q i) (nonIidTruncatedFormulaRepaired s p₁ p₂ wStar i) ∧
    optimalSelectionAcceptProb (nonIidProductDraftDist ![p₁, p₂]) q -
      (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ s ≤ i.val), max (q i - p₁ i * p₂ i) 0) ≤
      selectionAcceptProb (nonIidProductDraftDist ![p₁, p₂])
        (composedSpeculativeKernel (nonIidProductDraftDist ![p₁, p₂]) q
          (nonIidOrderedPairKernel (nonIidTruncatedWeights s wStar))) := by
  obtain ⟨hopt_eq, _, _⟩ :=
    nonIidTwoDraftLP_attains_optimalSelectionAcceptProb hp₁ hp₂ hq hwStar hmax
  have hβ_trunc :=
    isImportanceWeightedKernel_nonIidOrderedPairKernel (nonIidTruncatedWeights_valid s hwStar)
  obtain ⟨htp, hcomp_ge⟩ := suboptimalTwoStepScheme_joint_targetPreserving_and_ge
    (isProbDist_pairDraft hp₁ hp₂) hq hβ_trunc
  rw [importanceAcceptProb_nonIidOrderedPairKernel,
    nonIidTwoDraftMarginal_nonIidTruncatedWeights] at hcomp_ge
  have hle1 : ∀ i : Fin n, i.val < s →
      nonIidTwoDraftMarginal p₁ p₂ wStar i ≤
        nonIidTruncatedFormulaRepaired s p₁ p₂ wStar i := fun i his ↦ by
    rw [nonIidTwoDraftMarginal_apply, nonIidTruncatedFormulaRepaired_apply, ite_eq_left his]
    obtain ⟨hR_split, hR_disj⟩ := filter_gt_split_cutoff his
    rw [hR_split, Finset.sum_union hR_disj, Finset.sum_union hR_disj]
    have hR₂_le : (∑ j ∈ Finset.univ.filter fun j : Fin n ↦ s ≤ j.val, p₁ i * p₂ j * wStar i j) +
        (∑ j ∈ Finset.univ.filter fun j : Fin n ↦ s ≤ j.val, p₁ j * p₂ i * wStar j i) ≤
        ∑ j ∈ Finset.univ.filter fun j : Fin n ↦ s ≤ j.val, (p₁ j * p₂ i + p₁ i * p₂ j) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun j hj ↦ ?_
      have hsj : s ≤ j.val := (Finset.mem_filter.1 hj).2
      have hij : i ≠ j := fun h ↦ by subst h; omega
      linarith [mul_le_of_le_one_right (mul_nonneg (hp₁.nonneg i) (hp₂.nonneg j))
          (hwStar.2 i j hij),
        mul_le_of_le_one_right (mul_nonneg (hp₁.nonneg j) (hp₂.nonneg i)) (hwStar.2 j i hij.symm)]
    linarith
  have hle2 : ∀ i : Fin n, s ≤ i.val →
      p₁ i * p₂ i ≤ nonIidTruncatedFormulaRepaired s p₁ p₂ wStar i := fun i hsi ↦ by
    rw [nonIidTruncatedFormulaRepaired_apply, ite_eq_right (not_lt.2 hsi)]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun j _ ↦
      add_nonneg (mul_nonneg (hp₁.nonneg j) (hp₂.nonneg i))
        (mul_nonneg (hp₁.nonneg i) (hp₂.nonneg j)))
  have hlp_ge : optimalSelectionAcceptProb (nonIidProductDraftDist ![p₁, p₂]) q -
      (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ s ≤ i.val), max (q i - p₁ i * p₂ i) 0) ≤
      ∑ i : Fin n, min (q i) (nonIidTruncatedFormulaRepaired s p₁ p₂ wStar i) := by
    rw [← hopt_eq]; simp_rw [min_comm (q _)]; exact truncatedLp_penalty_sandwich s hle1 hle2
  exact ⟨htp, hlp_ge, hlp_ge.trans hcomp_ge⟩

/-- For any ordered-pair weight matrix `wAlg` maximizing the `s`-token heterogeneous prefix LP
objective `∑_{i < s} min (q i) (nonIidTruncatedFormulaRepaired s p₁ p₂ w i)` over
`{w | IsOrderedPairWeightMatrix w}`, composing the truncated kernel
`nonIidOrderedPairKernel (nonIidTruncatedWeights s wAlg)` with single-draft speculative sampling
yields a target-preserving two-draft selection kernel whose acceptance probability is at least
`optimalSelectionAcceptProb (nonIidProductDraftDist ![p₁, p₂]) q` minus the tail penalty
`∑_{i ≥ s} max (q i - p₁ i * p₂ i) 0`. -/
theorem nonIidTruncated_algorithm_acceptProb_ge {n : ℕ} (s : ℕ)
    {p₁ p₂ q : Fin n → ℝ} (hp₁ : IsProbDist p₁) (hp₂ : IsProbDist p₂) (hq : IsProbDist q)
    {wAlg : Fin n → Fin n → ℝ} (hwAlg : IsOrderedPairWeightMatrix wAlg)
    (hmax : IsMaxOn
      (fun w ↦ ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.val < s),
        min (q i) (nonIidTruncatedFormulaRepaired s p₁ p₂ w i))
      {w | IsOrderedPairWeightMatrix w} wAlg) :
    IsTargetPreservingKernel (nonIidProductDraftDist ![p₁, p₂]) q
      (composedSpeculativeKernel (nonIidProductDraftDist ![p₁, p₂]) q
        (nonIidOrderedPairKernel (nonIidTruncatedWeights s wAlg))) ∧
    optimalSelectionAcceptProb (nonIidProductDraftDist ![p₁, p₂]) q -
      (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ s ≤ i.val), max (q i - p₁ i * p₂ i) 0) ≤
      selectionAcceptProb (nonIidProductDraftDist ![p₁, p₂])
        (composedSpeculativeKernel (nonIidProductDraftDist ![p₁, p₂]) q
          (nonIidOrderedPairKernel (nonIidTruncatedWeights s wAlg))) := by
  obtain ⟨wStar, hwStar, hmaxStar⟩ := exists_isMaxOn_nonIidTwoDraftLP p₁ p₂ q
  obtain ⟨_, hstar_ge, _⟩ := nonIidTruncated_suboptimality_bound s hp₁ hp₂ hq hwStar hmaxStar
  have hdom : (∑ i : Fin n, min (q i) (nonIidTruncatedFormulaRepaired s p₁ p₂ wStar i)) ≤
      ∑ i : Fin n, min (q i) (nonIidTruncatedFormulaRepaired s p₁ p₂ wAlg i) :=
    ((isMaxOn_nonIidTruncatedObjective_iff s p₁ p₂ q {w | IsOrderedPairWeightMatrix w} wAlg).mpr
      hmax) hwStar
  have hβ_alg :=
    isImportanceWeightedKernel_nonIidOrderedPairKernel (nonIidTruncatedWeights_valid s hwAlg)
  obtain ⟨htp, hcomp_ge⟩ := suboptimalTwoStepScheme_joint_targetPreserving_and_ge
    (isProbDist_pairDraft hp₁ hp₂) hq hβ_alg
  rw [importanceAcceptProb_nonIidOrderedPairKernel,
    nonIidTwoDraftMarginal_nonIidTruncatedWeights] at hcomp_ge
  exact ⟨htp, (hstar_ge.trans hdom).trans hcomp_ge⟩

/-- When `Fin n` is ordered in decreasing order of `q i - p₁ i * p₂ i` (`Antitone`), the tail
penalty `∑_{i ≥ s} max (q i - p₁ i * p₂ i) 0` minimizes
`∑_{i ≥ s} max (q (σ i) - p₁ (σ i) * p₂ (σ i)) 0` over all permutations `σ : Equiv.Perm (Fin n)`.
-/
theorem nonIidTruncated_sorted_penalty_le {n : ℕ} (s : ℕ) {p₁ p₂ q : Fin n → ℝ}
    (hsort : Antitone fun i : Fin n ↦ q i - p₁ i * p₂ i) (σ : Equiv.Perm (Fin n)) :
    (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ s ≤ i.val), max (q i - p₁ i * p₂ i) 0) ≤
      ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ s ≤ i.val),
        max (q (σ i) - p₁ (σ i) * p₂ (σ i)) 0 := by
  have h := truncatedLp_sorted_penalty_le s (p := 0) (q := fun i ↦ q i - p₁ i * p₂ i)
    (by simpa using hsort) σ
  simpa using h

/-- For arbitrary unsorted vectors `p₁, p₂, q : Fin n → ℝ`, the descending sort permutation
`τ = Tuple.sortDesc (fun i ↦ q i - p₁ i * p₂ i)` orders `i ↦ q (τ i) - p₁ (τ i) * p₂ (τ i)` in
decreasing (`Antitone`) order and minimizes `∑_{i ≥ s} max (q (σ i) - p₁ (σ i) * p₂ (σ i)) 0` over
every permutation `σ : Equiv.Perm (Fin n)`. -/
theorem nonIidTruncated_sortDesc_penalty_le {n : ℕ} (s : ℕ) (p₁ p₂ q : Fin n → ℝ)
    (σ : Equiv.Perm (Fin n)) :
    let τ : Equiv.Perm (Fin n) := Tuple.sortDesc (fun i ↦ q i - p₁ i * p₂ i)
    Antitone (fun i : Fin n ↦ q (τ i) - p₁ (τ i) * p₂ (τ i)) ∧
      (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ s ≤ i.val),
          max (q (τ i) - p₁ (τ i) * p₂ (τ i)) 0) ≤
        ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ s ≤ i.val),
          max (q (σ i) - p₁ (σ i) * p₂ (σ i)) 0 := by
  intro τ
  have hanti : Antitone (fun i : Fin n ↦ q (τ i) - p₁ (τ i) * p₂ (τ i)) :=
    Tuple.antitone_sortDesc (fun i : Fin n ↦ q i - p₁ i * p₂ i)
  have hpen := nonIidTruncated_sorted_penalty_le s (p₁ := p₁ ∘ τ) (p₂ := p₂ ∘ τ) (q := q ∘ τ)
    hanti (τ⁻¹ * σ)
  exact ⟨hanti, by simpa [Function.comp_apply, Equiv.Perm.mul_apply] using hpen⟩

/-- Explicit binary (`Fin 2`) witness with cutoff `s = 1`, distinct strictly positive draft
distributions `p₁ = (1/3, 2/3) ≠ p₂ = (2/3, 1/3)`, and distinct target `q = (3/4, 1/4)`: an
asymmetric ordered-pair weight matrix `wStar` (`wStar 0 1 = 3/4 ≠ 1 = wStar 1 0`) achieves exact
marginal matching `nonIidTwoDraftMarginal p₁ p₂ wStar = q` and full optimal acceptance probability
`1`, while the `1`-token prefix truncated LP has strictly positive tail penalty `1 / 36`, exact
repaired LP objective `35 / 36 = 1 - 1 / 36`, and acceptance probability at least `35 / 36`. -/
theorem nonIidTruncated_nontrivial_witness :
    ∃ (p₁ p₂ q : Fin 2 → ℝ) (wStar wAlg : Fin 2 → Fin 2 → ℝ),
      IsProbDist p₁ ∧ IsProbDist p₂ ∧ IsProbDist q ∧ p₁ ≠ p₂ ∧ p₁ ≠ q ∧ p₂ ≠ q ∧
      IsOrderedPairWeightMatrix wStar ∧ wStar 0 1 ≠ wStar 1 0 ∧
      nonIidTwoDraftMarginal p₁ p₂ wStar = q ∧
      optimalSelectionAcceptProb (nonIidProductDraftDist ![p₁, p₂]) q = 1 ∧
      (∑ i ∈ Finset.univ.filter (fun i : Fin 2 ↦ 1 ≤ i.val), max (q i - p₁ i * p₂ i) 0) = 1 / 36 ∧
      IsOrderedPairWeightMatrix wAlg ∧
      (∑ i : Fin 2, min (q i) (nonIidTruncatedFormulaRepaired 1 p₁ p₂ wAlg i)) = 35 / 36 ∧
      IsTargetPreservingKernel (nonIidProductDraftDist ![p₁, p₂]) q
        (composedSpeculativeKernel (nonIidProductDraftDist ![p₁, p₂]) q
          (nonIidOrderedPairKernel (nonIidTruncatedWeights 1 wAlg))) ∧
      35 / 36 ≤ selectionAcceptProb (nonIidProductDraftDist ![p₁, p₂])
        (composedSpeculativeKernel (nonIidProductDraftDist ![p₁, p₂]) q
          (nonIidOrderedPairKernel (nonIidTruncatedWeights 1 wAlg))) := by
  let p₁ : Fin 2 → ℝ := ![1 / 3, 2 / 3]
  let p₂ : Fin 2 → ℝ := ![2 / 3, 1 / 3]
  let q : Fin 2 → ℝ := ![3 / 4, 1 / 4]
  let wStar : Fin 2 → Fin 2 → ℝ := fun i j ↦ if i = 0 ∧ j = 1 then 3 / 4 else 1
  let wAlg : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ 1 / 2
  obtain ⟨⟨hp₁, hp₂, hq, h12⟩, _, _, _⟩ := nonIidTruncatedFormulaLiteral_counterexample
  have h1q : p₁ ≠ q := fun h ↦ by have h0 := congr_fun h 0; simp [p₁, q] at h0; norm_num at h0
  have h2q : p₂ ≠ q := fun h ↦ by have h0 := congr_fun h 0; simp [p₂, q] at h0; norm_num at h0
  have hwStar : IsOrderedPairWeightMatrix wStar :=
    ⟨fun i j _ ↦ by dsimp [wStar]; split_ifs <;> norm_num,
     fun i j _ ↦ by dsimp [wStar]; split_ifs <;> norm_num⟩
  have hasym : wStar 0 1 ≠ wStar 1 0 := by dsimp [wStar]; norm_num
  have h0lt : (Finset.univ.filter fun j : Fin 2 ↦ j < 0) = ∅ := by decide
  have h0gt : (Finset.univ.filter fun j : Fin 2 ↦ (0 : Fin 2) < j) = {1} := by decide
  have h1lt : (Finset.univ.filter fun j : Fin 2 ↦ j < 1) = {0} := by decide
  have h1gt : (Finset.univ.filter fun j : Fin 2 ↦ (1 : Fin 2) < j) = ∅ := by decide
  have hmarg : nonIidTwoDraftMarginal p₁ p₂ wStar = q := by
    ext i; fin_cases i <;>
      simp only [Fin.zero_eta, Fin.mk_one, nonIidTwoDraftMarginal_apply, h0lt, h0gt, h1lt, h1gt,
        Finset.sum_empty, Finset.sum_singleton] <;>
      (dsimp [p₁, p₂, q, wStar]; norm_num)
  have hopt1 : optimalSelectionAcceptProb (nonIidProductDraftDist ![p₁, p₂]) q = 1 := by
    rw [optimalSelectionAcceptProb_eq_one_iff_exists_marginal_eq
      (isProbDist_pairDraft hp₁ hp₂) hq]
    exact ⟨nonIidOrderedPairKernel wStar, isImportanceWeightedKernel_nonIidOrderedPairKernel hwStar,
      (importanceMarginal_nonIidOrderedPairKernel p₁ p₂ wStar).trans hmarg⟩
  have hf_lt : (Finset.univ.filter fun i : Fin 2 ↦ i.val < 1) = {0} := by decide
  have hf_ge : (Finset.univ.filter fun i : Fin 2 ↦ 1 ≤ i.val) = {1} := by decide
  have hf_emp : (Finset.univ.filter fun j : Fin 2 ↦ (0 : Fin 2) < j ∧ j.val < 1) = ∅ := by decide
  have hpen : (∑ i ∈ Finset.univ.filter (fun i : Fin 2 ↦ 1 ≤ i.val),
      max (q i - p₁ i * p₂ i) 0) = 1 / 36 := by
    rw [hf_ge, Finset.sum_singleton]; dsimp [p₁, p₂, q]; norm_num
  have hwAlg : IsOrderedPairWeightMatrix wAlg :=
    ⟨fun _ _ _ ↦ by norm_num, fun _ _ _ ↦ by norm_num⟩
  have hmaxAlg : IsMaxOn
      (fun w ↦ ∑ i ∈ Finset.univ.filter (fun i : Fin 2 ↦ i.val < 1),
        min (q i) (nonIidTruncatedFormulaRepaired 1 p₁ p₂ w i))
      {w | IsOrderedPairWeightMatrix w} wAlg := fun w _ ↦ by
    change (∑ i ∈ Finset.univ.filter (fun i : Fin 2 ↦ i.val < 1),
        min (q i) (nonIidTruncatedFormulaRepaired 1 p₁ p₂ w i)) ≤
      ∑ i ∈ Finset.univ.filter (fun i : Fin 2 ↦ i.val < 1),
        min (q i) (nonIidTruncatedFormulaRepaired 1 p₁ p₂ wAlg i)
    rw [hf_lt, Finset.sum_singleton, Finset.sum_singleton]
    simp only [nonIidTruncatedFormulaRepaired_apply, show (0 : Fin 2).val < 1 by decide,
      ↓reduceIte, h0lt, hf_emp, hf_ge, Finset.sum_empty, Finset.sum_singleton]
    exact le_rfl
  have hfull_val :
      (∑ i : Fin 2, min (q i) (nonIidTruncatedFormulaRepaired 1 p₁ p₂ wAlg i)) = 35 / 36 := by
    rw [Fin.sum_univ_two]
    simp only [nonIidTruncatedFormulaRepaired_apply, show (0 : Fin 2).val < 1 by decide,
      show ¬ (1 : Fin 2).val < 1 by decide, ↓reduceIte, h0lt, hf_emp, hf_ge, h1gt,
      Finset.sum_empty, Finset.sum_singleton]
    dsimp [p₁, p₂, q]; norm_num
  obtain ⟨htp, hacc_ge⟩ := nonIidTruncated_algorithm_acceptProb_ge 1 hp₁ hp₂ hq hwAlg hmaxAlg
  rw [hopt1, hpen] at hacc_ge
  exact ⟨p₁, p₂, q, wStar, wAlg, hp₁, hp₂, hq, h12, h1q, h2q, hwStar, hasym, hmarg, hopt1, hpen,
    hwAlg, hfull_val, htp, by linarith⟩

end NonIidTruncatedLP

end Papers.arxiv_2410_18234
