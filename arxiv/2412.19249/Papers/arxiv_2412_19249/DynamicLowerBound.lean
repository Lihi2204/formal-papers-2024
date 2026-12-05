module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aryan Agarwala, Guy Even, "A Space Lower
   Bound for Approximate Membership with Duplicate Insertions or Deletions of Nonelements",
   arXiv:2412.19249, https://arxiv.org/abs/2412.19249. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2412_19249.DynamicReduction
public import Papers.arxiv_2412_19249.StaticLowerBound
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Space Lower Bound for Dynamic Filters with Duplicate Insertions or Deletions of Nonelements

This module formalizes the main theorem of Agarwala and Even (`arXiv:2412.19249`), Theorem
`thm:dupilicate ins deletion of nonelement` (`main.tex:499-517`, proof at `main.tex:627`):

- **Explicit lower bound** (`dynamicFilter_space_lower_bound` and its strengthening
  `dynamicFilter_space_lower_bound_noDupInsert` requiring only deletions of nonelements per
  `main.tex:519`, plus `dynamicFilter_space_lower_bound_dupInsert` for filters supporting duplicate
  insertions via Claim `claim:reductions`):
  `F.space ≥ (1 / 2) * (1 - epsPos - 1 / n) * log₂ C(u, n) - 2 * n`.
- **Linear counting lower bound** (`dynamicFilter_space_linear_lower_bound`): Carter–Floyd–Gill–
  Markowsky–Wegman style lower bound `F.space ≥ n * (-log₂ (1 - c / 4)) - log₂ (4 / c)` when
  `epsPos ≤ 1 - c`, `u ≥ 2 * n`, and `n * pFail ≤ 1 / 2`.
- **Asymptotic `Ω(log₂ C(u, n))` lower bound** (`dynamicFilter_space_lower_bound_omega`, the
  "Moreover" clause of Theorem `thm:dupilicate ins deletion of nonelement`, `main.tex:512-516`):
  combines the reduction lower bound and the linear counting lower bound to establish
  `F.space ≥ C * log₂ C(u, n)` unconditionally for all `u ≥ 2 * n` (even when `u = Θ(n)`) once
  `n` is sufficiently large and `epsPos ≤ 1 - c`.

## Main results

* `Papers.arxiv_2412_19249.dynamicFilter_space_lower_bound_noDupInsert`: Theorem
  `thm:dupilicate ins deletion of nonelement` (Part 1) assuming only deletions of nonelements.
* `Papers.arxiv_2412_19249.dynamicFilter_space_lower_bound`: Theorem
  `thm:dupilicate ins deletion of nonelement` (Part 1) for all `(u, n)`-sequences.
* `Papers.arxiv_2412_19249.dynamicFilter_space_lower_bound_dupInsert`: duplicate-insertions
  corollary via Claim `claim:reductions`.
* `Papers.arxiv_2412_19249.dynamicFilter_space_linear_lower_bound`: linear space lower bound
  for `u ≥ 2 * n` and `epsPos ≤ 1 - c`.
* `Papers.arxiv_2412_19249.dynamicFilter_space_lower_bound_omega`: Theorem
  `thm:dupilicate ins deletion of nonelement` (Part 2, "Moreover" clause).
-/

public section

namespace Papers.arxiv_2412_19249

open Cslib

/-- Theorem `thm:dupilicate ins deletion of nonelement` (Part 1, `main.tex:499-511`, generalized
per `main.tex:519` to dynamic filters supporting deletions of nonelements without requiring
duplicate insertions):
if `F` is valid on `IsNoDupUNSeq u n` with `2 * n * pFail ≤ 1 / (1 + n * epsPos) - 2 ^ (-n)`,
`epsPos ≤ 1 - 1 / n`, and `u ≥ 2 * n`, then
`F.space ≥ (1 / 2) * (1 - epsPos - 1 / n) * log₂ C(u, n) - 2 * n`. -/
theorem dynamicFilter_space_lower_bound_noDupInsert {u n : ℕ} {pFail epsPos : ℝ}
    {F : DynamicFilter u}
    (hF : F.IsValidOnSeqClass (IsNoDupUNSeq u n) pFail epsPos)
    (hpFail : 2 * (n : ℝ) * pFail ≤ 1 / (1 + (n : ℝ) * epsPos) - (2 : ℝ) ^ (-(n : ℤ)))
    (heps : epsPos ≤ 1 - 1 / (n : ℝ))
    (hu : 2 * n ≤ u) :
    (1 / 2 : ℝ) * (1 - epsPos - 1 / (n : ℝ)) * Real.logb 2 (u.choose n) - 2 * (n : ℝ) ≤
      (F.space : ℝ) := by
  let Fstar := F.toReachWitnessBased (IsNoDupUNSeq u n)
  have hFstar_valid : Fstar.IsValidOnSeqClass (IsNoDupUNSeq u n) pFail epsPos :=
    F.toReachWitnessBased_isValidOnSeqClass hF
      (fun _ h ↦ h.toIsUNSeq.getElem?_zero)
      (fun _ k h ↦ h.take_succ k)
      (fun _ x h ↦ isNoDupUNSeq_append_query h x)
  have hFstar_wb : Fstar.IsReachWitnessBased (IsNoDupUNSeq u n) :=
    F.toReachWitnessBased_isReachWitnessBased (IsNoDupUNSeq u n)
  have hstatic : Fstar.toNStaticFilter.IsNStatic n (2 * (n : ℝ) * pFail) epsPos :=
    toNStaticFilter_isNStatic hFstar_valid hFstar_wb
  have hlb := nStaticFilter_space_lower_bound hstatic heps hu hpFail
  have hspace : (Fstar.toNStaticFilter.space : ℝ) = 2 * (F.space : ℝ) := by
    rw [DynamicFilter.toNStaticFilter_space, DynamicFilter.toReachWitnessBased_space]
    push_cast
    ring
  linarith

/-- Theorem `thm:dupilicate ins deletion of nonelement` (Part 1, `main.tex:499-511`):
for any dynamic filter `F ∈ F_dynamic(u, n, pFail, epsPos)` correct on `(u, n)`-sequences with
(i) `2 * n * pFail ≤ 1 / (1 + n * epsPos) - 2 ^ (-n)`, (ii) `epsPos ≤ 1 - 1 / n`, and
(iii) `u ≥ 2 * n`, it holds that
`F.space ≥ (1 / 2) * (1 - epsPos - 1 / n) * log₂ C(u, n) - 2 * n`. -/
theorem dynamicFilter_space_lower_bound {u n : ℕ} {pFail epsPos : ℝ} {F : DynamicFilter u}
    (hF : F.IsDynamicFilter n pFail epsPos)
    (hpFail : 2 * (n : ℝ) * pFail ≤ 1 / (1 + (n : ℝ) * epsPos) - (2 : ℝ) ^ (-(n : ℤ)))
    (heps : epsPos ≤ 1 - 1 / (n : ℝ))
    (hu : 2 * n ≤ u) :
    (1 / 2 : ℝ) * (1 - epsPos - 1 / (n : ℝ)) * Real.logb 2 (u.choose n) - 2 * (n : ℝ) ≤
      (F.space : ℝ) :=
  dynamicFilter_space_lower_bound_noDupInsert hF.toNoDup hpFail heps hu

/-- Duplicate-insertions corollary via Claim `claim:reductions`: any dynamic filter supporting
duplicate insertions at capacity `n + 1` (`IsNoDelNonelemUNSeq u (n + 1)`) with
`4 * n * pFail ≤ 1 / (1 + n * epsPos) - 2 ^ (-n)`, `epsPos ≤ 1 - 1 / n`, and `u ≥ 2 * n`
satisfies `F.space ≥ (1 / 2) * (1 - epsPos - 1 / n) * log₂ C(u, n) - 2 * n`. -/
theorem dynamicFilter_space_lower_bound_dupInsert {u n : ℕ} {pFail epsPos : ℝ}
    {F : DynamicFilter u}
    (hF : F.IsValidOnSeqClass (IsNoDelNonelemUNSeq u (n + 1)) pFail epsPos)
    (hpFail : 4 * (n : ℝ) * pFail ≤ 1 / (1 + (n : ℝ) * epsPos) - (2 : ℝ) ^ (-(n : ℤ)))
    (heps : epsPos ≤ 1 - 1 / (n : ℝ))
    (hu : 2 * n ≤ u) :
    (1 / 2 : ℝ) * (1 - epsPos - 1 / (n : ℝ)) * Real.logb 2 (u.choose n) - 2 * (n : ℝ) ≤
      (F.space : ℝ) := by
  have hred := reduceDelNonelemToDupInsert_isDynamicFilter hF
  have hp : 2 * (n : ℝ) * (2 * pFail) ≤ 1 / (1 + (n : ℝ) * epsPos) - (2 : ℝ) ^ (-(n : ℤ)) := by
    linarith
  have hlb := dynamicFilter_space_lower_bound hred hp heps hu
  simpa only [DynamicFilter.reduceDelNonelemToDupInsert_space] using hlb

/-- Auxiliary linear space lower bound (Carter et al. counting argument): if `F` is valid on
`IsNoDupUNSeq u n`, `1 ≤ n`, `2 * n ≤ u`, `0 < c`, `epsPos ≤ 1 - c`, and `n * pFail ≤ 1 / 2`,
then `F.space ≥ n * (-log₂ (1 - c / 4)) - log₂ (4 / c)`. -/
theorem dynamicFilter_space_linear_lower_bound {u n : ℕ} {pFail epsPos c : ℝ}
    {F : DynamicFilter u}
    (hF : F.IsValidOnSeqClass (IsNoDupUNSeq u n) pFail epsPos)
    (hc : 0 < c) (heps : epsPos ≤ 1 - c) (hn : 1 ≤ n) (hu : 2 * n ≤ u)
    (hp : (n : ℝ) * pFail ≤ 1 / 2) :
    (n : ℝ) * (-Real.logb 2 (1 - c / 4)) - Real.logb 2 (4 / c) ≤ (F.space : ℝ) := by
  classical
  have hc1 : c ≤ 1 := by linarith [hF.epsPos_nonneg]
  have hnu : n ≤ u := by omega
  have hun_pos : (0 : ℝ) < (u - n : ℕ) := by
    have : 1 ≤ u - n := by omega
    exact_mod_cast this
  have h1c2_pos : 0 < 1 - c / 2 := by linarith
  have h1c4_pos : 0 < 1 - c / 4 := by linarith
  set Sets : Finset (Finset (Fin u)) := (Finset.univ : Finset (Fin u)).powersetCard n
  set fpSet : BitString F.randLen → Finset (Fin u) → Finset (Fin u) :=
    fun r S ↦ (Finset.univ \ S).filter fun x ↦ (F.query r (F.stateInsert r S) x).2 = true
  set good : BitString F.randLen → Finset (Fin u) → Prop :=
    fun r S ↦ F.stateInsert r S ≠ none ∧
      ((fpSet r S).card : ℝ) ≤ (1 - c / 2) * ((u - n : ℕ) : ℝ)
  -- Step 1: For every S ∈ Sets, Pr_r[good r S] ≥ c / 4
  have hgood_prob : ∀ S ∈ Sets, c / 4 ≤ unifProb (fun r ↦ good r S) := by
    intro S hS_mem
    have hS_card : S.card = n := (Finset.mem_powersetCard.mp hS_mem).2
    have hS_le : S.card ≤ n := hS_card.le
    set NonFail : Finset (BitString F.randLen) :=
      Finset.univ.filter fun r ↦ F.stateInsert r S ≠ none
    set Bad : Finset (BitString F.randLen) :=
      NonFail.filter fun r ↦ (1 - c / 2) * ((u - n : ℕ) : ℝ) < ((fpSet r S).card : ℝ)
    set GoodR : Finset (BitString F.randLen) :=
      NonFail.filter fun r ↦ ((fpSet r S).card : ℝ) ≤ (1 - c / 2) * ((u - n : ℕ) : ℝ)
    have hpowL_pos : (0 : ℝ) < (2 : ℝ) ^ F.randLen := by positivity
    -- Bound expected false positives over non-fail executions
    have hcard_compl : (Finset.univ \ S).card = u - n := by
      simp [Finset.card_sdiff, hS_card]
    have hexp :
        ∑ r ∈ NonFail, ((fpSet r S).card : ℝ) ≤
          (1 - c) * ((u - n : ℕ) : ℝ) * (NonFail.card : ℝ) := by
      have hswap :
          ∑ r ∈ NonFail, ((fpSet r S).card : ℝ) =
            ∑ x ∈ Finset.univ \ S,
              ((NonFail.filter fun r ↦ (F.query r (F.stateInsert r S) x).2 = true).card : ℝ) := by
        have h1 : ∀ r ∈ NonFail, ((fpSet r S).card : ℝ) =
            ∑ x ∈ Finset.univ \ S,
              if (F.query r (F.stateInsert r S) x).2 = true then (1 : ℝ) else 0 := by
          intro r _
          rw [Finset.card_filter, Nat.cast_sum]
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          split_ifs <;> simp
        rw [Finset.sum_congr rfl h1, Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [Finset.card_filter, Nat.cast_sum]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        split_ifs <;> simp
      rw [hswap]
      have hterm : ∀ x ∈ Finset.univ \ S,
          ((NonFail.filter fun r ↦ (F.query r (F.stateInsert r S) x).2 = true).card : ℝ) ≤
            (1 - c) * (NonFail.card : ℝ) := by
        intro x hx
        have hxS : x ∉ S := (Finset.mem_sdiff.mp hx).2
        have hops : IsNoDupUNSeq u n (seqInsert S ++ [.query x]) :=
          isNoDupUNSeq_append_query (isNoDupUNSeq_seqInsert hS_le) x
        have hget : (seqInsert S ++ [.query x])[(seqInsert S).length]? = some (.query x) := by simp
        have hds : datasetAt (seqInsert S ++ [.query x]) (seqInsert S).length = S := by
          rw [datasetAt_eq_stepDataset hget, stepDataset_query, datasetBefore_eq_datasetAfter_take,
            List.take_left, datasetAfter_seqInsert]
        have hsnd := (condProb_le_iff _ _ _).mp
          (hF.soundness _ hops (seqInsert S).length x hget (by rwa [hds]))
        have hsb : ∀ r, F.stateBefore r (seqInsert S ++ [.query x]) (seqInsert S).length =
            F.stateInsert r S := fun r ↦ by
          rw [DynamicFilter.stateBefore_eq_stateAfter_take, List.take_left]; rfl
        have hL_eq : unifProb (fun r ↦ F.queryAnsAt r (seqInsert S ++ [.query x])
              (seqInsert S).length x = true ∧
              F.stateBefore r (seqInsert S ++ [.query x]) (seqInsert S).length ≠ none) =
            ((NonFail.filter fun r ↦ (F.query r (F.stateInsert r S) x).2 = true).card : ℝ) /
              (2 : ℝ) ^ F.randLen := by
          rw [unifProb_eq_card_div]
          congr 3
          ext r
          simp only [NonFail, Finset.mem_filter, Finset.mem_univ, true_and]
          rw [DynamicFilter.queryAnsAt_eq, hsb r, and_comm]
        have hR_eq : unifProb (fun r ↦ F.stateBefore r (seqInsert S ++ [.query x])
              (seqInsert S).length ≠ none) =
            (NonFail.card : ℝ) / (2 : ℝ) ^ F.randLen := by
          rw [unifProb_eq_card_div]
          congr 3
          ext r
          simp only [NonFail, Finset.mem_filter, Finset.mem_univ, true_and, hsb r]
        rw [hL_eq, hR_eq] at hsnd
        have hmul := mul_le_mul_of_nonneg_right hsnd hpowL_pos.le
        have hL_simpl :
            ((NonFail.filter fun r ↦ (F.query r (F.stateInsert r S) x).2 = true).card : ℝ) /
              (2 : ℝ) ^ F.randLen * (2 : ℝ) ^ F.randLen =
            ((NonFail.filter fun r ↦ (F.query r (F.stateInsert r S) x).2 = true).card : ℝ) := by
          field_simp
        have hR_simpl :
            epsPos * ((NonFail.card : ℝ) / (2 : ℝ) ^ F.randLen) * (2 : ℝ) ^ F.randLen =
            epsPos * (NonFail.card : ℝ) := by
          field_simp
        have hnf_nn : (0 : ℝ) ≤ (NonFail.card : ℝ) := Nat.cast_nonneg _
        nlinarith
      calc ∑ x ∈ Finset.univ \ S,
            ((NonFail.filter fun r ↦ (F.query r (F.stateInsert r S) x).2 = true).card : ℝ)
          ≤ ∑ _x ∈ Finset.univ \ S, ((1 - c) * (NonFail.card : ℝ)) := Finset.sum_le_sum hterm
        _ = (1 - c) * ((u - n : ℕ) : ℝ) * (NonFail.card : ℝ) := by
            rw [Finset.sum_const, hcard_compl, nsmul_eq_mul]; ring
    -- Markov's inequality on Bad
    have hmarkov : (Bad.card : ℝ) ≤ ((1 - c) / (1 - c / 2)) * (NonFail.card : ℝ) := by
      have hbad_sum :
          (1 - c / 2) * ((u - n : ℕ) : ℝ) * (Bad.card : ℝ) ≤
            ∑ r ∈ NonFail, ((fpSet r S).card : ℝ) := by
        calc (1 - c / 2) * ((u - n : ℕ) : ℝ) * (Bad.card : ℝ)
            = ∑ _r ∈ Bad, ((1 - c / 2) * ((u - n : ℕ) : ℝ)) := by
                rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
          _ ≤ ∑ r ∈ Bad, ((fpSet r S).card : ℝ) :=
                Finset.sum_le_sum fun r hr ↦ le_of_lt (Finset.mem_filter.mp hr).2
          _ ≤ ∑ r ∈ NonFail, ((fpSet r S).card : ℝ) :=
                Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                  (fun _ _ _ ↦ Nat.cast_nonneg _)
      have hcomb : ((1 - c / 2) * (Bad.card : ℝ)) * ((u - n : ℕ) : ℝ) ≤
          ((1 - c) * (NonFail.card : ℝ)) * ((u - n : ℕ) : ℝ) := by linarith
      have hdiv := le_of_mul_le_mul_right hcomb hun_pos
      rw [div_mul_eq_mul_div, le_div_iff₀ h1c2_pos]
      linarith
    -- Combine with Pr[stateInsert ≠ none] ≥ 1 / 2
    have hpart : GoodR.card + Bad.card = NonFail.card := by
      have hEq : Bad = NonFail.filter
          (fun r ↦ ¬(((fpSet r S).card : ℝ) ≤ (1 - c / 2) * ((u - n : ℕ) : ℝ))) := by
        ext r; simp only [Bad, Finset.mem_filter, not_le]
      rw [hEq]
      exact Finset.card_filter_add_card_filter_not _
    have hGoodR_eq : GoodR = Finset.univ.filter (fun r ↦ good r S) := by
      ext r; simp only [GoodR, NonFail, good, Finset.mem_filter, Finset.mem_univ, true_and]
    have hnf_ge : 1 / 2 ≤ unifProb (fun r ↦ F.stateInsert r S ≠ none) := by
      have hfail := F.unifProb_stateInsert_eq_none_le hF hS_le
      rw [hS_card] at hfail
      have hcompl := unifProb_add_compl (fun r ↦ F.stateInsert r S = none)
      linarith
    have hnf_card : (NonFail.card : ℝ) / (2 : ℝ) ^ F.randLen =
        unifProb (fun r ↦ F.stateInsert r S ≠ none) :=
      (unifProb_eq_card_div (fun r ↦ F.stateInsert r S ≠ none)).symm
    have hgood_eq : unifProb (fun r ↦ good r S) =
        (NonFail.card : ℝ) / (2 : ℝ) ^ F.randLen - (Bad.card : ℝ) / (2 : ℝ) ^ F.randLen := by
      rw [unifProb_eq_card_div, ← hGoodR_eq]
      have hpartR : (GoodR.card : ℝ) + (Bad.card : ℝ) = (NonFail.card : ℝ) := by
        exact_mod_cast hpart
      rw [← sub_div, show (NonFail.card : ℝ) - (Bad.card : ℝ) = (GoodR.card : ℝ) by linarith]
    have hbad_div : (Bad.card : ℝ) / (2 : ℝ) ^ F.randLen ≤
        ((1 - c) / (1 - c / 2)) * ((NonFail.card : ℝ) / (2 : ℝ) ^ F.randLen) := by
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right hmarkov hpowL_pos.le
    have hfrac : c / 2 ≤ 1 - (1 - c) / (1 - c / 2) := by
      have hsub : 1 - (1 - c) / (1 - c / 2) = (c / 2) / (1 - c / 2) := by
        rw [one_sub_div h1c2_pos.ne']
        ring
      rw [hsub, le_div_iff₀ h1c2_pos]
      nlinarith
    nlinarith
  -- Step 2: Averaging over r
  have hsum_ge : (c / 4) * (u.choose n : ℝ) ≤ ∑ S ∈ Sets, unifProb (fun r ↦ good r S) := by
    have hcardSets : Sets.card = u.choose n := by
      simp only [Sets, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    calc (c / 4) * (u.choose n : ℝ)
        = ∑ _S ∈ Sets, (c / 4) := by rw [Finset.sum_const, hcardSets, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ S ∈ Sets, unifProb (fun r ↦ good r S) := Finset.sum_le_sum hgood_prob
  obtain ⟨rStar, hrStar⟩ := exists_card_filter_ge_of_sum_unifProb Sets good hsum_ge
  -- Step 3: Fiber counting over non-fail states m : BitString F.space
  set GoodSets : Finset (Finset (Fin u)) := Sets.filter (good rStar)
  set Mmax : ℕ := ⌊(1 - c / 4) * (u : ℝ)⌋₊
  have hMmax_le_u : Mmax ≤ u := by
    have h1 : (Mmax : ℝ) ≤ (1 - c / 4) * (u : ℝ) := Nat.floor_le (by positivity)
    have h2 : (1 - c / 4) * (u : ℝ) ≤ (u : ℝ) := by nlinarith
    exact_mod_cast h1.trans h2
  have hfiber : ∀ m : BitString F.space,
      (GoodSets.filter fun S ↦ F.stateInsert rStar S = some m).card ≤ Mmax.choose n := by
    intro m
    set Fib := GoodSets.filter fun S ↦ F.stateInsert rStar S = some m
    by_cases hFib : Fib.Nonempty
    · obtain ⟨S₀, hS₀⟩ := hFib
      set Y : Finset (Fin u) := Finset.univ.filter fun x ↦ (F.query rStar (some m) x).2 = true
      have hFib_sub : Fib ⊆ Y.powersetCard n := by
        intro S hS
        have hS_good : S ∈ GoodSets := (Finset.mem_filter.mp hS).1
        have hS_st : F.stateInsert rStar S = some m := (Finset.mem_filter.mp hS).2
        have hS_card : S.card = n := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hS_good).1).2
        rw [Finset.mem_powersetCard]
        refine ⟨?_, hS_card⟩
        intro x hx
        simp only [Y, Finset.mem_filter, Finset.mem_univ, true_and]
        have hops : IsNoDupUNSeq u n (seqInsert S ++ [.query x]) :=
          isNoDupUNSeq_append_query (isNoDupUNSeq_seqInsert hS_card.le) x
        have hget : (seqInsert S ++ [.query x])[(seqInsert S).length]? = some (.query x) := by simp
        have hds : datasetAt (seqInsert S ++ [.query x]) (seqInsert S).length = S := by
          rw [datasetAt_eq_stepDataset hget, stepDataset_query, datasetBefore_eq_datasetAfter_take,
            List.take_left, datasetAfter_seqInsert]
        have hcomp := hF.completeness _ hops (seqInsert S).length x hget rStar
          (Or.inl (by rwa [hds]))
        rw [DynamicFilter.queryAnsAt_eq, DynamicFilter.stateBefore_eq_stateAfter_take,
          List.take_left] at hcomp
        change (F.query rStar (F.stateInsert rStar S) x).2 = true at hcomp
        rwa [hS_st] at hcomp
      have hY_card : Y.card ≤ Mmax := by
        have hS₀_good := (Finset.mem_filter.mp (Finset.mem_filter.mp hS₀).1).2
        have hS₀_st := (Finset.mem_filter.mp hS₀).2
        have hS₀_card : S₀.card = n :=
          (Finset.mem_powersetCard.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hS₀).1).1).2
        have hS₀_sub : S₀ ⊆ Y := (Finset.mem_powersetCard.mp (hFib_sub hS₀)).1
        have hY_split : Y.card = S₀.card + (Y \ S₀).card := by
          have := Finset.card_sdiff_add_card_eq_card hS₀_sub
          omega
        have hdiff_eq : Y \ S₀ = fpSet rStar S₀ := by
          ext x
          simp only [Y, fpSet, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and,
            hS₀_st]
          tauto
        have hY_real : (Y.card : ℝ) ≤ (1 - c / 4) * (u : ℝ) := by
          rw [hY_split, hS₀_card, hdiff_eq, Nat.cast_add]
          have hfp := hS₀_good.2
          have hsub_cast : ((u - n : ℕ) : ℝ) = (u : ℝ) - (n : ℝ) := Nat.cast_sub hnu
          have hu2n : 2 * (n : ℝ) ≤ (u : ℝ) := by exact_mod_cast hu
          rw [hsub_cast] at hfp
          nlinarith
        exact Nat.le_floor hY_real
      calc Fib.card ≤ (Y.powersetCard n).card := Finset.card_le_card hFib_sub
        _ = Y.card.choose n := Finset.card_powersetCard n Y
        _ ≤ Mmax.choose n := Nat.choose_le_choose n hY_card
    · rw [Finset.not_nonempty_iff_eq_empty.mp hFib, Finset.card_empty]
      exact Nat.zero_le _
  have hGood_le : GoodSets.card ≤ 2 ^ F.space * Mmax.choose n := by
    have hbi : GoodSets ⊆
        (Finset.univ : Finset (BitString F.space)).biUnion
          (fun m ↦ GoodSets.filter fun S ↦ F.stateInsert rStar S = some m) := by
      intro S hS
      have hne : F.stateInsert rStar S ≠ none := (Finset.mem_filter.mp hS).2.1
      cases hm : F.stateInsert rStar S with
      | none => exact absurd hm hne
      | some m =>
        rw [Finset.mem_biUnion]
        exact ⟨m, Finset.mem_univ m, Finset.mem_filter.mpr ⟨hS, hm⟩⟩
    calc GoodSets.card
        ≤ ((Finset.univ : Finset (BitString F.space)).biUnion
            (fun m ↦ GoodSets.filter fun S ↦ F.stateInsert rStar S = some m)).card :=
          Finset.card_le_card hbi
      _ ≤ ∑ m : BitString F.space,
            (GoodSets.filter fun S ↦ F.stateInsert rStar S = some m).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _m : BitString F.space, Mmax.choose n := Finset.sum_le_sum fun m _ ↦ hfiber m
      _ = 2 ^ F.space * Mmax.choose n := by
          rw [Finset.sum_const, Finset.card_univ, BitString.card, smul_eq_mul]
  -- Step 4: Contracted binomial ratio bound and log₂
  have hMmax_real : (Mmax : ℝ) ≤ (1 - c / 4) * (u : ℝ) := Nat.floor_le (by positivity)
  have hratio : (Mmax.choose n : ℝ) ≤ (1 - c / 4) ^ n * (u.choose n : ℝ) :=
    choose_le_pow_mul_choose h1c4_pos.le (by linarith) hMmax_le_u hMmax_real
  have hcn_pos : (0 : ℝ) < (u.choose n : ℝ) := by exact_mod_cast Nat.choose_pos hnu
  have hcomb : (c / 4) * (u.choose n : ℝ) ≤
      (2 : ℝ) ^ F.space * ((1 - c / 4) ^ n * (u.choose n : ℝ)) := by
    have hGood_real : (GoodSets.card : ℝ) ≤ (2 : ℝ) ^ F.space * (Mmax.choose n : ℝ) := by
      exact_mod_cast hGood_le
    calc (c / 4) * (u.choose n : ℝ)
        ≤ (GoodSets.card : ℝ) := hrStar
      _ ≤ (2 : ℝ) ^ F.space * (Mmax.choose n : ℝ) := hGood_real
      _ ≤ (2 : ℝ) ^ F.space * ((1 - c / 4) ^ n * (u.choose n : ℝ)) := by gcongr
  have hcancel : c / 4 ≤ (2 : ℝ) ^ F.space * (1 - c / 4) ^ n := by
    have : (c / 4) * (u.choose n : ℝ) ≤
        ((2 : ℝ) ^ F.space * (1 - c / 4) ^ n) * (u.choose n : ℝ) := by linarith
    exact le_of_mul_le_mul_right this hcn_pos
  have hlog := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) hcancel
  rw [Real.logb_mul (by positivity) (by positivity), Real.logb_pow, Real.logb_pow,
    Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one,
    show Real.logb 2 (c / 4) = -Real.logb 2 (4 / c) by
      rw [← Real.logb_inv, inv_div]] at hlog
  linarith

/-- Theorem `thm:dupilicate ins deletion of nonelement` (Part 2, "Moreover" clause,
`main.tex:512-516`, generalized to `IsNoDupUNSeq`):
for every constant `c > 0`, there exist `C > 0` and `N : ℕ` such that for all `n ≥ N`,
`u ≥ 2 * n`, `epsPos ≤ 1 - c`, `2 * n * pFail ≤ 1 / (1 + n * epsPos) - 2 ^ (-n)`, and any
dynamic filter `F` valid on `IsNoDupUNSeq u n`, `F.space ≥ C * log₂ C(u, n)`. -/
theorem dynamicFilter_space_lower_bound_omega_noDupInsert {c : ℝ} (hc : 0 < c) :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ {u n : ℕ} {pFail epsPos : ℝ} {F : DynamicFilter u},
      N ≤ n → 2 * n ≤ u →
      F.IsValidOnSeqClass (IsNoDupUNSeq u n) pFail epsPos →
      epsPos ≤ 1 - c →
      2 * (n : ℝ) * pFail ≤ 1 / (1 + (n : ℝ) * epsPos) - (2 : ℝ) ^ (-(n : ℤ)) →
      C * Real.logb 2 (u.choose n) ≤ (F.space : ℝ) := by
  by_cases hc1 : c ≤ 1
  · set αc : ℝ := -Real.logb 2 (1 - c / 4)
    have h1c4_pos : 0 < 1 - c / 4 := by linarith
    have h1c4_lt : 1 - c / 4 < 1 := by linarith
    have hαc_pos : 0 < αc := by
      simp only [αc, neg_pos]
      exact Real.logb_neg (by norm_num) h1c4_pos h1c4_lt
    set Bc : ℝ := Real.logb 2 (4 / c)
    set C : ℝ := c / (4 * (1 + 4 / αc))
    have hC_pos : 0 < C := by positivity
    set N : ℕ := max 1 (max ⌈2 / c⌉₊ ⌈2 * max Bc 0 / αc⌉₊)
    refine ⟨C, hC_pos, N, ?_⟩
    intro u n pFail epsPos F hnN hu hF heps hpFail
    have hn1 : 1 ≤ n := (le_max_left _ _).trans hnN
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
    have h2c_le : 2 / c ≤ (n : ℝ) := by
      have h := (le_max_left _ _).trans ((le_max_right 1 _).trans hnN)
      exact (Nat.le_ceil _).trans (by exact_mod_cast h)
    have hinv_le : 1 / (n : ℝ) ≤ c / 2 := by
      rw [div_le_iff₀ hn_pos]
      have hmul := (div_le_iff₀ hc).mp h2c_le
      linarith
    have heps_n : epsPos ≤ 1 - 1 / (n : ℝ) := by linarith
    -- Bound 1 from reduction + N-static lower bound
    have hB1 := dynamicFilter_space_lower_bound_noDupInsert hF hpFail heps_n hu
    have hlog_nn : 0 ≤ Real.logb 2 (u.choose n) :=
      Real.logb_nonneg (by norm_num) (by exact_mod_cast Nat.choose_pos (by omega : n ≤ u))
    have hB1' : (c / 4) * Real.logb 2 (u.choose n) - 2 * (n : ℝ) ≤ (F.space : ℝ) := by
      have hcoeff : c / 2 ≤ 1 - epsPos - 1 / (n : ℝ) := by linarith
      have hmul : (1 / 2 : ℝ) * (c / 2) * Real.logb 2 (u.choose n) ≤
          (1 / 2 : ℝ) * (1 - epsPos - 1 / (n : ℝ)) * Real.logb 2 (u.choose n) := by
        nlinarith
      linarith
    -- Bound 2 from Carter et al. linear lower bound
    have hnp_le : (n : ℝ) * pFail ≤ 1 / 2 := by
      have hden : 1 ≤ 1 + (n : ℝ) * epsPos := by
        have : 0 ≤ (n : ℝ) * epsPos := mul_nonneg hn_pos.le hF.epsPos_nonneg
        linarith
      have hinv1 : 1 / (1 + (n : ℝ) * epsPos) ≤ 1 := (div_le_one (by linarith)).mpr hden
      have h2pos : (0 : ℝ) < (2 : ℝ) ^ (-(n : ℤ)) := by positivity
      linarith
    have hB2 := dynamicFilter_space_linear_lower_bound hF hc heps hn1 hu hnp_le
    have hBc_le : max Bc 0 ≤ (αc / 2) * (n : ℝ) := by
      have h := (le_max_right _ _).trans ((le_max_right 1 _).trans hnN)
      have hn_ge : 2 * max Bc 0 / αc ≤ (n : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast h)
      have hmul := (div_le_iff₀ hαc_pos).mp hn_ge
      linarith
    have hB2' : (αc / 2) * (n : ℝ) ≤ (F.space : ℝ) := by
      have : Bc ≤ max Bc 0 := le_max_left _ _
      linarith
    have hB2_scaled : 2 * (n : ℝ) ≤ (4 / αc) * (F.space : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_left hB2' (by positivity : (0 : ℝ) ≤ 4 / αc)
      have hsimpl : (4 / αc) * ((αc / 2) * (n : ℝ)) = 2 * (n : ℝ) := by field_simp; ring
      linarith
    -- Convex combination cancels 2 * n
    have hsum : (c / 4) * Real.logb 2 (u.choose n) ≤ (1 + 4 / αc) * (F.space : ℝ) := by
      linarith
    have hden_pos : 0 < 1 + 4 / αc := by positivity
    calc C * Real.logb 2 (u.choose n)
        = ((c / 4) * Real.logb 2 (u.choose n)) / (1 + 4 / αc) := by
            simp only [C]
            rw [div_mul_eq_mul_div, ← div_div, div_mul_eq_mul_div]
      _ ≤ ((1 + 4 / αc) * (F.space : ℝ)) / (1 + 4 / αc) := by gcongr
      _ = (F.space : ℝ) := by field_simp
  · -- If c > 1, then epsPos ≤ 1 - c < 0 contradicts epsPos ≥ 0
    refine ⟨1, zero_lt_one, 1, ?_⟩
    intro u n pFail epsPos F _ _ hF heps _
    linarith [hF.epsPos_nonneg]

/-- Theorem `thm:dupilicate ins deletion of nonelement` (Part 2, "Moreover" clause,
`main.tex:512-516`): if `epsPos ≤ 1 - c` for a constant `c > 0`, then any dynamic filter
`F ∈ F_dynamic(u, n, pFail, epsPos)` with `u ≥ 2 * n` and
`2 * n * pFail ≤ 1 / (1 + n * epsPos) - 2 ^ (-n)` requires space `Ω(log₂ C(u, n))`. -/
theorem dynamicFilter_space_lower_bound_omega {c : ℝ} (hc : 0 < c) :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ {u n : ℕ} {pFail epsPos : ℝ} {F : DynamicFilter u},
      N ≤ n → 2 * n ≤ u →
      F.IsDynamicFilter n pFail epsPos →
      epsPos ≤ 1 - c →
      2 * (n : ℝ) * pFail ≤ 1 / (1 + (n : ℝ) * epsPos) - (2 : ℝ) ^ (-(n : ℤ)) →
      C * Real.logb 2 (u.choose n) ≤ (F.space : ℝ) := by
  obtain ⟨C, hC, N, hN⟩ := dynamicFilter_space_lower_bound_omega_noDupInsert hc
  exact ⟨C, hC, N, fun hnN hu hF heps hpFail ↦ hN hnN hu hF.toNoDup heps hpFail⟩

end Papers.arxiv_2412_19249
