module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shay Golan, Arseny M. Shur, "Expected
   Density of Random Minimizers", arXiv:2410.16968, https://arxiv.org/abs/2410.16968. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_16968.Algorithm
public import Papers.arxiv_2410_16968.Defs
public import Papers.arxiv_2410_16968.GeneralCase
public import Papers.arxiv_2410_16968.WeinerBounds
public import Papers.arxiv_2410_16968.WeinerDescent

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Global Functional Correctness for Truncated Weiner Prefix-Tree Traversal

Completes the global rational accumulation and functional-correctness proofs for Theorem
`\label{t:compute_rand}` of Shay Golan and Arseny M. Shur, *Expected Density of Random
Minimizers* (`arXiv:2410.16968v2`, `CC BY 4.0`), under standard Lean axioms, building on the space
and time bounds (`WeinerBounds`) and invariant preservation (`WeinerDescent`).

## Main declarations

- **Global DFS rational accumulation and Theorem `t:compute_rand`**: `dfsPrefixTree_prob_eq_sum`,
  `computeRandDensity_eq_randDensity`, `compute_rand_spec`.

## Source correspondence

Corresponds to Theorem `\label{t:compute_rand}` (Section 2, lines 199–235) of
`arxiv.tex` (`arXiv:2410.16968v2`).

## Formalization Notes

None for Section 2.
-/

public section

namespace Papers.arxiv_2410_16968

section GlobalDfsCorrectness

private lemma dfsNode_fst_of_wf {σ k : ℕ} (hk : 1 ≤ k) :
    ∀ (rem : ℕ) {st : TruncSuffixState σ} (_ : WFTruncState k st)
      (stack : List (UndoFrame σ)) (acc : DfsResult),
      (dfsNode k rem st stack acc).1 = st
  | 0, _, _, _, _ => rfl
  | rem + 1, st, hwf, stack, acc => by
    rw [dfsNode_succ_eq_foldl]
    suffices ∀ (l : List (Fin σ)) (cur : TruncSuffixState σ × DfsResult),
        cur.1 = st → (l.foldl (dfsFoldStep k rem stack) cur).1 = st from
      this (List.finRange σ) (st, acc) rfl
    intro l
    induction l with
    | nil => intro cur hcur; exact hcur
    | cons a as ihl =>
      intro cur hcur
      rw [List.foldl_cons]
      apply ihl
      rcases cur with ⟨st0, acc0⟩
      dsimp only at hcur; subst st0
      rw [dfsFoldStep_def]
      dsimp only
      have hspec := descend_ascend_wf_spec hk hwf a
      by_cases hr : rem == 0
      · simp only [hr, ↓reduceIte]; exact hspec.2.2
      · simp only [hr, Bool.false_eq_true, ↓reduceIte]
        rw [dfsNode_fst_of_wf hk rem hspec.1]
        exact hspec.2.2

private lemma sum_map_finRange {α : Type*} [AddCommMonoid α] (σ : ℕ) (f : Fin σ → α) :
    ((List.finRange σ).map f).sum = ∑ a : Fin σ, f a := by
  have huniv : (Finset.univ : Finset (Fin σ)) = (List.finRange σ).toFinset := by
    ext x; simp
  rw [huniv, List.sum_toFinset f (List.nodup_finRange σ)]

private def wordLenOneEquiv (σ : ℕ) : Fin σ ≃ WordLen σ 1 where
  toFun a := ⟨[a], rfl⟩
  invFun s := s.1[0]'(by rw [s.2]; omega)
  left_inv _ := rfl
  right_inv s := by
    apply WordLen.ext_getElem
    intro i hi
    have hi0 : i = 0 := by omega
    subst hi0; rfl

private def wordLenConsEquiv (σ m : ℕ) : Fin σ × WordLen σ m ≃ WordLen σ (m + 1) where
  toFun p := WordLen.cons p.1 p.2
  invFun s := (s.1[0]'(by rw [s.2]; omega), ⟨s.1.tail, by simp [s.2]⟩)
  left_inv p := by ext <;> simp
  right_inv s := by
    ext1
    rcases s with ⟨l, hl⟩
    cases l with
    | nil => simp at hl
    | cons _ _ => rfl

private lemma distinctKMers_eq_of_val_eq_local {σ m₁ m₂ k : ℕ}
    {u₁ : WordLen σ m₁} {u₂ : WordLen σ m₂} (h : u₁.1 = u₂.1) (hk₁ : k ≤ m₁) (hk₂ : k ≤ m₂) :
    distinctKMers k u₁ hk₁ = distinctKMers k u₂ hk₂ :=
  distinctKMers_eq_of_val_eq h hk₁ hk₂

private lemma dfsNode_prob_spec {σ k w : ℕ} (hk : 1 ≤ k) (hw : 1 ≤ w) :
    ∀ (m : ℕ) {st : TruncSuffixState σ} (_ : WFTruncState k st)
      (hlen : st.chars.size + (m + 1) = w + k)
      (stack : List (UndoFrame σ)) (acc : DfsResult) (_ : 0 < acc.probDen),
      let res := (dfsNode k (m + 1) st stack acc).2
      0 < res.probDen ∧
        (res.probNum : ℚ) / (res.probDen : ℚ) =
          (acc.probNum : ℚ) / (acc.probDen : ℚ) +
            ∑ s : WordLen σ (m + 1),
              probGamechanger σ k w ⟨st.chars.toList ++ s.1, by simp [s.2]; omega⟩
  | 0, st, hwf, hlen, stack, acc, hden => by
    rw [dfsNode_succ_eq_foldl]
    let term : Fin σ → ℚ := fun a ↦
      probGamechanger σ k w ⟨st.chars.toList ++ [a], by simp; omega⟩
    suffices ∀ (l : List (Fin σ)) (cur : TruncSuffixState σ × DfsResult),
        cur.1 = st → 0 < cur.2.probDen →
        let out := (l.foldl (dfsFoldStep k 0 stack) cur).2
        0 < out.probDen ∧
          (out.probNum : ℚ) / (out.probDen : ℚ) =
            (cur.2.probNum : ℚ) / (cur.2.probDen : ℚ) + (l.map term).sum by
      obtain ⟨hd_out, hq_out⟩ := this (List.finRange σ) (st, acc) rfl hden
      refine ⟨hd_out, ?_⟩
      dsimp only at hq_out
      rw [hq_out, sum_map_finRange, ← Equiv.sum_comp (wordLenOneEquiv σ)]
      rfl
    intro l
    induction l with
    | nil => intro cur _ hd; exact ⟨hd, by simp⟩
    | cons a as ihl =>
      intro cur hcur hd0
      rcases cur with ⟨st0, acc0⟩
      dsimp only at hcur hd0; subst st0
      rw [List.foldl_cons, List.map_cons, List.sum_cons]
      have hspec := descend_ascend_wf_spec hk hwf a
      let st1 := (descendWeiner k st a).1
      let u : WordLen σ (w + k - 1) := ⟨st.chars.toList, by simp; omega⟩
      have hkm_prev : st.kmersCount = distinctKMers k u (by omega) := by
        rw [hwf.kmers_ge (by omega)]
        exact distinctKMers_eq_of_val_eq_local
          (u₁ := (⟨st.chars.toList, Array.length_toList⟩ : WordLen σ st.chars.size))
          (u₂ := u) rfl (by omega) (by omega)
      have hkm_next : st1.kmersCount = distinctKMers k (snocWK hk u a) := by
        rw [hspec.1.kmers_ge (by rw [hspec.2.1, Array.size_push]; omega)]
        exact distinctKMers_eq_of_val_eq_local
          (u₁ := (⟨st1.chars.toList, Array.length_toList⟩ : WordLen σ st1.chars.size))
          (u₂ := snocWK hk u a)
          (by
            have hst1 : st1.chars = st.chars.push a := hspec.2.1
            change st1.chars.toList = (snocWK hk u a).1
            rw [hst1, Array.toList_push, snocWK_val])
          (by rw [hspec.2.1, Array.size_push]; omega) (by omega)
      have hden1_pos : 0 < st1.kmersCount := by
        rw [hkm_next]; exact distinctKMers_pos k (snocWK hk u a) (by omega)
      have hstep_fst : (dfsFoldStep k 0 stack (st, acc0) a).1 = st := by
        rw [dfsFoldStep_def]; dsimp only; simp only [beq_self_eq_true, ↓reduceIte]; exact hspec.2.2
      have hstep_pos : 0 < (dfsFoldStep k 0 stack (st, acc0) a).2.probDen := by
        rw [dfsFoldStep_def]; dsimp only; simp only [beq_self_eq_true, ↓reduceIte]
        exact Nat.mul_pos hd0 hden1_pos
      obtain ⟨hd_end, hq_end⟩ := ihl _ hstep_fst hstep_pos
      refine ⟨hd_end, ?_⟩
      rw [hq_end]
      rw [dfsFoldStep_def]; dsimp only
      simp only [beq_self_eq_true, ↓reduceIte]
      have hterm_eq :
          (((if st1.kmersCount == st.kmersCount + 1 then (2 : ℕ) else 1) : ℚ) /
            (st1.kmersCount : ℚ)) = term a := by
        have hiff : (st1.kmersCount == st.kmersCount + 1) = true ↔
            hasUniqueSuffixKMer k w (snocWK hk u a) := by
          rw [beq_iff_eq, hkm_next, hkm_prev,
            ← hasUniqueSuffixKMer_iff_distinctKMers_succ hk hw u a]
        have hsnoc_eq : snocWK hk u a = ⟨st.chars.toList ++ [a], by simp; omega⟩ := rfl
        dsimp only [term]
        rw [← hsnoc_eq, probGamechanger_eq_ite_div hw (snocWK hk u a), hkm_next]
        by_cases huq : hasUniqueSuffixKMer k w (snocWK hk u a)
        · have hpos : (st1.kmersCount == st.kmersCount + 1) = true := hiff.mpr huq
          rw [ite_eq_left_iff.mpr fun h ↦ absurd huq h]
          rw [← hkm_next, ite_eq_left_iff.mpr fun h ↦ absurd hpos h]
          norm_num
        · have hne_b : (st1.kmersCount == st.kmersCount + 1) = false :=
            Bool.eq_false_iff.mpr fun h ↦ huq (hiff.mp h)
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h huq]
          rw [← hkm_next, hne_b]
          norm_num
      have hd0_q : (acc0.probDen : ℚ) ≠ 0 := by positivity
      have hd1_q : (st1.kmersCount : ℚ) ≠ 0 := by positivity
      change (((acc0.probNum * st1.kmersCount +
          (if st1.kmersCount == st.kmersCount + 1 then 2 else 1) * acc0.probDen : ℕ) : ℚ) /
          ((acc0.probDen * st1.kmersCount : ℕ) : ℚ)) + (as.map term).sum =
        (acc0.probNum : ℚ) / (acc0.probDen : ℚ) + (term a + (as.map term).sum)
      rw [← hterm_eq]
      push_cast
      field_simp
      ring
  | m + 1, st, hwf, hlen, stack, acc, hden => by
    rw [dfsNode_succ_eq_foldl]
    let term : Fin σ → ℚ := fun a ↦
      ∑ s : WordLen σ (m + 1),
        probGamechanger σ k w ⟨(st.chars.toList ++ [a]) ++ s.1, by simp [s.2]; omega⟩
    suffices ∀ (l : List (Fin σ)) (cur : TruncSuffixState σ × DfsResult),
        cur.1 = st → 0 < cur.2.probDen →
        let out := (l.foldl (dfsFoldStep k (m + 1) stack) cur).2
        0 < out.probDen ∧
          (out.probNum : ℚ) / (out.probDen : ℚ) =
            (cur.2.probNum : ℚ) / (cur.2.probDen : ℚ) + (l.map term).sum by
      obtain ⟨hd_out, hq_out⟩ := this (List.finRange σ) (st, acc) rfl hden
      refine ⟨hd_out, ?_⟩
      dsimp only at hq_out
      rw [hq_out, sum_map_finRange]
      congr 1
      rw [← Equiv.sum_comp (wordLenConsEquiv σ (m + 1)), Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
      congr 1; ext1; simp [wordLenConsEquiv]
    intro l
    induction l with
    | nil => intro cur _ hd; exact ⟨hd, by simp⟩
    | cons a as ihl =>
      intro cur hcur hd0
      rcases cur with ⟨st0, acc0⟩
      dsimp only at hcur hd0; subst st0
      rw [List.foldl_cons, List.map_cons, List.sum_cons]
      have hspec := descend_ascend_wf_spec hk hwf a
      obtain ⟨hd_sub, hq_sub⟩ := dfsNode_prob_spec hk hw m hspec.1
        (by rw [hspec.2.1, Array.size_push]; omega)
        ((descendWeiner k st a).2.1 :: stack)
        { acc0 with
          totalTime := acc0.totalTime + (descendWeiner k st a).2.2
          maxSpace := max acc0.maxSpace
            (((descendWeiner k st a).2.1 :: stack).length +
              (descendWeiner k st a).1.nodes.size) }
        hd0
      have hstep_fst : (dfsFoldStep k (m + 1) stack (st, acc0) a).1 = st := by
        rw [dfsFoldStep_def]; dsimp only
        simp only [Nat.add_one_ne_zero, beq_iff_eq, ↓reduceIte]
        rw [dfsNode_fst_of_wf hk (m + 1) hspec.1]; exact hspec.2.2
      have hstep_pos : 0 < (dfsFoldStep k (m + 1) stack (st, acc0) a).2.probDen := by
        rw [dfsFoldStep_def]; dsimp only
        simp only [Nat.add_one_ne_zero, beq_iff_eq, ↓reduceIte]
        exact hd_sub
      obtain ⟨hd_end, hq_end⟩ := ihl _ hstep_fst hstep_pos
      refine ⟨hd_end, ?_⟩
      rw [hq_end]
      rw [dfsFoldStep_def]; dsimp only
      simp only [Nat.add_one_ne_zero, beq_iff_eq, ↓reduceIte]
      rw [hq_sub]
      have hterm_eq :
          (∑ s : WordLen σ (m + 1),
            probGamechanger σ k w
              ⟨(descendWeiner k st a).1.chars.toList ++ s.1, by
                rw [hspec.2.1]; simp [s.2]; omega⟩) = term a := by
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        congr 1; ext1; simp [hspec.2.1]
      rw [hterm_eq]; dsimp only; ring

/-- Exact rational sum computed by `dfsPrefixTree σ k w` ($k \ge 1$, $w \ge 1$): positive
denominator and exact agreement with $\sum_{v \in \Sigma^{w+k}} P_{\sigma, k}(v)$. -/
theorem dfsPrefixTree_prob_eq_sum {σ k w : ℕ} (hk : 1 ≤ k) (hw : 1 ≤ w) :
    0 < (dfsPrefixTree σ k w).probDen ∧
      ((dfsPrefixTree σ k w).probNum : ℚ) / ((dfsPrefixTree σ k w).probDen : ℚ) =
        ∑ v : WordLen σ (w + k), probGamechanger σ k w v := by
  let init := initTruncState σ
  let initAcc : DfsResult :=
    { probNum := 0, probDen := 1, totalTime := 1, maxSpace := init.nodes.size }
  have hspec := dfsNode_prob_spec (σ := σ) hk hw (w + k - 1) (wfTruncState_init σ hk)
    (by simp only [initTruncState_chars, Array.size_empty]; omega) [] initAcc Nat.zero_lt_one
  have hwk : w + k - 1 + 1 = w + k := by omega
  have hden : 0 < (dfsPrefixTree σ k w).probDen := by
    rw [dfsPrefixTree_def]
    dsimp only
    rw [← hwk]
    exact hspec.1
  refine ⟨hden, ?_⟩
  rw [dfsPrefixTree_def]
  dsimp only
  have hsub : ((dfsNode k (w + k) init [] initAcc).2.probNum : ℚ) /
      ((dfsNode k (w + k) init [] initAcc).2.probDen : ℚ) =
      ((dfsNode k (w + k - 1 + 1) init [] initAcc).2.probNum : ℚ) /
        ((dfsNode k (w + k - 1 + 1) init [] initAcc).2.probDen : ℚ) := by
    congr 2 <;> rw [hwk]
  rw [hsub, hspec.2]
  have h0 : (initAcc.probNum : ℚ) / (initAcc.probDen : ℚ) = 0 := by simp [initAcc]
  rw [h0, zero_add]
  let e : WordLen σ (w + k - 1 + 1) ≃ WordLen σ (w + k) :=
    { toFun := fun s ↦ ⟨s.1, by rw [s.2]; omega⟩
      invFun := fun v ↦ ⟨v.1, by rw [v.2]; omega⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  congr 1

/-- Functional correctness of the truncated Weiner prefix-tree DFS:
`computeRandDensity σ k w` equals the exact expected density `randDensity σ k w` for all
$\sigma \ge 1$, $k \ge 1$, $w \ge 1$. -/
theorem computeRandDensity_eq_randDensity {σ k w : ℕ} (hσ : 1 ≤ σ) (hk : 1 ≤ k) (hw : 1 ≤ w) :
    computeRandDensity σ k w = randDensity σ k w := by
  obtain ⟨hden_pos, hsum⟩ := dfsPrefixTree_prob_eq_sum (σ := σ) hk hw
  have hσ_pos : (0 : ℚ) < (σ : ℚ) ^ (w + k) := by positivity
  have hden_ne : ((dfsPrefixTree σ k w).probDen : ℚ) ≠ 0 := by positivity
  rw [computeRandDensity_def, computeRandStats_def]
  dsimp only
  rw [randDensity_eq_avg_probGamechanger, ← hsum]
  field_simp

/-- Complete specification of the general-case algorithm: for
$\sigma \ge 2$, $k \ge 1$, $w \ge 1$, `computeRandDensity σ k w` computes `randDensity σ k w` in
at most $14 k \sigma^{w+k}$ elementary steps (`O(k \sigma^{w+k})` time) and at most
$3(w + k) + 2$ stack frames plus suffix-tree nodes (`O(w + k)` space). -/
theorem compute_rand_spec {σ k w : ℕ} (hσ : 2 ≤ σ) (hk : 1 ≤ k) (hw : 1 ≤ w) :
    computeRandDensity σ k w = randDensity σ k w ∧
      (dfsPrefixTree σ k w).totalTime ≤ 14 * k * σ ^ (w + k) ∧
      (dfsPrefixTree σ k w).maxSpace ≤ 3 * (w + k) + 2 :=
  ⟨computeRandDensity_eq_randDensity (by omega) hk hw,
    dfsPrefixTree_totalTime_le w hσ hk,
    dfsPrefixTree_maxSpace_le σ k w⟩

end GlobalDfsCorrectness

end Papers.arxiv_2410_16968
