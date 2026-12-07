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

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2410_16968.Algorithm

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Global Space and Time Bounds for Truncated Weiner Prefix-Tree Traversal

Formalizes the global $O(w + k)$ space and $O(k \sigma^{w + k})$ time bounds for `dfsPrefixTree`
and `computeRandStats` from the proof of Theorem `\label{t:compute_rand}` in Section 2 of Shay
Golan and Arseny M. Shur, *Expected Density of Random Minimizers* (`arXiv:2410.16968v2`,
`CC BY 4.0`), under standard Lean axioms.

## Main declarations

- **Space bounds**: `dfsNode_nodes_size`, `dfsPrefixTree_maxSpace_le`,
  `computeRandStats_space_le`, `dfsPrefixTree_maxSpace_le_mul`,
  `dfsPrefixTree_maxSpace_isBigO`, `dfsPrefixTree_maxSpace_isBigO_window`.
- **Time bounds**: `dfsTimeBound`, `dfsTimeBound_zero`, `dfsTimeBound_succ`,
  `dfsPrefixTree_totalTime_le`, `computeRandStats_time_le`,
  `dfsPrefixTree_totalTime_isBigO`, `dfsPrefixTree_totalTime_isBigO_window`.

## Source correspondence

Corresponds to the space and running-time analysis of Theorem `\label{t:compute_rand}`
(Section 2, lines 199–235) of `arxiv.tex` (`arXiv:2410.16968v2`).

## Formalization Notes

None for Section 2.
-/

public section

namespace Papers.arxiv_2410_16968

section GlobalResourceBounds

/-- Prefix-tree DFS preserves `nodes.size` across every subtree call. -/
theorem dfsNode_nodes_size {σ : ℕ} (k rem : ℕ) (st : TruncSuffixState σ)
    (stack : List (UndoFrame σ)) (acc : DfsResult) :
    (dfsNode k rem st stack acc).1.nodes.size = st.nodes.size := by
  induction rem generalizing st stack acc with
  | zero => simp
  | succ rem ih =>
    rw [dfsNode_succ_eq_foldl]
    suffices ∀ (l : List (Fin σ)) (cur : TruncSuffixState σ × DfsResult),
        (l.foldl (dfsFoldStep k rem stack) cur).1.nodes.size = cur.1.nodes.size from
      this (List.finRange σ) (st, acc)
    intro l
    induction l with
    | nil => intro _; rfl
    | cons a as ihl =>
      intro cur
      rw [List.foldl_cons, ihl]
      rw [dfsFoldStep_def]
      dsimp only
      have hres := descend_ascend_resource_bounds k cur.1 a
      by_cases hr : rem == 0
      · simp only [hr, ↓reduceIte]
        exact (hres.2.2 _ rfl).2
      · simp only [hr, Bool.false_eq_true, ↓reduceIte]
        exact (hres.2.2 _ (ih _ _ _)).2

private lemma dfsNode_maxSpace_le_aux {σ : ℕ} (k rem : ℕ) (st : TruncSuffixState σ)
    (stack : List (UndoFrame σ)) (acc : DfsResult) {B : ℕ}
    (hacc : acc.maxSpace ≤ B) (hsp : stack.length + st.nodes.size + 3 * rem ≤ B) :
    (dfsNode k rem st stack acc).2.maxSpace ≤ B := by
  induction rem generalizing st stack acc with
  | zero => simpa using hacc
  | succ rem ih =>
    rw [dfsNode_succ_eq_foldl]
    suffices ∀ (l : List (Fin σ)) (cur : TruncSuffixState σ × DfsResult),
        cur.1.nodes.size = st.nodes.size → cur.2.maxSpace ≤ B →
        (l.foldl (dfsFoldStep k rem stack) cur).2.maxSpace ≤ B from
      this (List.finRange σ) (st, acc) rfl hacc
    intro l
    induction l with
    | nil => intro _ _ hcur; exact hcur
    | cons a as ihl =>
      intro cur hsz hcur
      rw [List.foldl_cons]
      have hres := descend_ascend_resource_bounds k cur.1 a
      have hsp1 : ((descendWeiner k cur.1 a).2.1 :: stack).length +
          (descendWeiner k cur.1 a).1.nodes.size ≤ B := by
        have := hres.2.1; simp only [List.length_cons]; omega
      by_cases hr : rem == 0
      · apply ihl
        · rw [dfsFoldStep_def]; dsimp only; simp only [hr, ↓reduceIte]
          exact ((hres.2.2 _ rfl).2).trans hsz
        · rw [dfsFoldStep_def]; dsimp only; simp only [hr, ↓reduceIte]
          exact max_le hcur hsp1
      · apply ihl
        · rw [dfsFoldStep_def]; dsimp only; simp only [hr, Bool.false_eq_true, ↓reduceIte]
          exact ((hres.2.2 _ (dfsNode_nodes_size k rem _ _ _)).2).trans hsz
        · rw [dfsFoldStep_def]; dsimp only; simp only [hr, Bool.false_eq_true, ↓reduceIte]
          apply ih _ _ _ (max_le hcur hsp1)
          have := hres.2.1; simp only [List.length_cons]; omega

/-- Peak memory `maxSpace` (`stack.length + nodes.size`) of `dfsPrefixTree σ k w` is at most
$3(w + k) + 2$. -/
theorem dfsPrefixTree_maxSpace_le (σ k w : ℕ) :
    (dfsPrefixTree σ k w).maxSpace ≤ 3 * (w + k) + 2 := by
  rw [dfsPrefixTree_def]
  dsimp only
  apply dfsNode_maxSpace_le_aux
  · simp
  · simp; omega

/-- Linear $O(w + k)$ space bound for `computeRandStats σ k w`. -/
theorem computeRandStats_space_le (σ k w : ℕ) :
    (computeRandStats σ k w).2.2 ≤ 3 * (w + k) + 2 := by
  rw [computeRandStats_def]
  exact dfsPrefixTree_maxSpace_le σ k w

/-- Uniform $5(w + k)$ space bound when $1 \le w + k$. -/
theorem dfsPrefixTree_maxSpace_le_mul {σ k w : ℕ} (hwk : 1 ≤ w + k) :
    (dfsPrefixTree σ k w).maxSpace ≤ 5 * (w + k) := by
  have := dfsPrefixTree_maxSpace_le σ k w
  omega

/-- Asymptotic $O(k + w)$ peak-space bound jointly in $(k, w)$ along `Filter.atTop`. -/
theorem dfsPrefixTree_maxSpace_isBigO (σ : ℕ) :
    (fun p : ℕ × ℕ ↦ ((dfsPrefixTree σ p.1 p.2).maxSpace : ℝ)) =O[Filter.atTop]
      (fun p : ℕ × ℕ ↦ (p.1 + p.2 : ℝ)) := by
  refine Asymptotics.IsBigO.of_bound 5 ?_
  filter_upwards [Filter.eventually_ge_atTop ((1, 1) : ℕ × ℕ)] with p hp
  have hp1 : 1 ≤ p.1 := hp.1
  have hp2 : 1 ≤ p.2 := hp.2
  have hle : ((dfsPrefixTree σ p.1 p.2).maxSpace : ℝ) ≤ (5 * (p.2 + p.1) : ℕ) := by
    exact_mod_cast dfsPrefixTree_maxSpace_le_mul (σ := σ) (k := p.1) (w := p.2) (by omega)
  have hnn : (0 : ℝ) ≤ (p.1 : ℝ) + (p.2 : ℝ) := by positivity
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg hnn]
  push_cast at hle
  linarith

/-- Asymptotic $O(w + k)$ peak-space bound in $w$ along `Filter.atTop`. -/
theorem dfsPrefixTree_maxSpace_isBigO_window (σ k : ℕ) :
    (fun w : ℕ ↦ ((dfsPrefixTree σ k w).maxSpace : ℝ)) =O[Filter.atTop]
      (fun w : ℕ ↦ (w + k : ℝ)) := by
  refine Asymptotics.IsBigO.of_bound 5 ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with w hw
  have hle : ((dfsPrefixTree σ k w).maxSpace : ℝ) ≤ (5 * (w + k) : ℕ) := by
    exact_mod_cast dfsPrefixTree_maxSpace_le_mul (σ := σ) (k := k) (w := w) (by omega)
  have hnn : (0 : ℝ) ≤ (w : ℝ) + (k : ℝ) := by positivity
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg hnn]
  push_cast at hle
  linarith

/-- Recurrence upper-bounding the elementary operations of `dfsNode k rem` over `Fin σ`. -/
def dfsTimeBound (σ k : ℕ) : ℕ → ℕ
  | 0 => 0
  | m + 1 => σ * (dfsTimeBound σ k m + (3 * k + 4))

/-- Definitional base case `dfsTimeBound σ k 0 = 0`. -/
@[simp]
theorem dfsTimeBound_zero (σ k : ℕ) : dfsTimeBound σ k 0 = 0 := by rfl

/-- Definitional step recurrence for `dfsTimeBound σ k (m + 1)`. -/
@[simp]
theorem dfsTimeBound_succ (σ k m : ℕ) :
    dfsTimeBound σ k (m + 1) = σ * (dfsTimeBound σ k m + (3 * k + 4)) := by rfl

private lemma dfsNode_totalTime_le {σ : ℕ} (k rem : ℕ) (st : TruncSuffixState σ)
    (stack : List (UndoFrame σ)) (acc : DfsResult) :
    (dfsNode k rem st stack acc).2.totalTime ≤ acc.totalTime + dfsTimeBound σ k rem := by
  induction rem generalizing st stack acc with
  | zero => simp
  | succ rem ih =>
    rw [dfsNode_succ_eq_foldl]
    suffices ∀ (l : List (Fin σ)) (cur : TruncSuffixState σ × DfsResult),
        (l.foldl (dfsFoldStep k rem stack) cur).2.totalTime ≤
          cur.2.totalTime + l.length * (dfsTimeBound σ k rem + (3 * k + 4)) by
      simpa [List.length_finRange, dfsTimeBound_succ] using this (List.finRange σ) (st, acc)
    intro l
    induction l with
    | nil => intro cur; simp
    | cons a as ihl =>
      intro cur
      rw [List.foldl_cons, List.length_cons]
      have hd : (descendWeiner k cur.1 a).2.2 ≤ 3 * k + 2 :=
        (descend_ascend_resource_bounds k cur.1 a).1
      refine (ihl _).trans ?_
      rw [dfsFoldStep_def]
      dsimp only
      by_cases hr : rem == 0
      · have hrem0 : rem = 0 := beq_iff_eq.mp hr
        simp only [hr, ↓reduceIte, ascendWeiner_steps]
        rw [hrem0, dfsTimeBound_zero, zero_add]; linarith
      · simp only [hr, Bool.false_eq_true, ↓reduceIte, ascendWeiner_steps]
        let res := descendWeiner k cur.1 a
        have hsub := ih res.1 (res.2.1 :: stack)
          { cur.2 with
            totalTime := cur.2.totalTime + res.2.2
            maxSpace := max cur.2.maxSpace ((res.2.1 :: stack).length + res.1.nodes.size) }
        dsimp only [res] at hsub; linarith

private lemma sub_one_mul_dfsTimeBound {σ : ℕ} (hσ : 1 ≤ σ) (k m : ℕ) :
    (σ - 1) * dfsTimeBound σ k m = (3 * k + 4) * σ * (σ ^ m - 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hpow : 1 ≤ σ ^ m := Nat.one_le_pow m σ hσ
    have hgeo : σ * (σ ^ m - 1) + (σ - 1) = σ ^ (m + 1) - 1 := by
      have h1 : σ * (σ ^ m - 1) + σ = σ ^ (m + 1) := by
        rw [pow_succ', ← Nat.mul_add_one]
        congr 1; omega
      omega
    calc (σ - 1) * dfsTimeBound σ k (m + 1)
        = σ * ((σ - 1) * dfsTimeBound σ k m + (σ - 1) * (3 * k + 4)) := by
          rw [dfsTimeBound_succ]; ring
      _ = σ * ((3 * k + 4) * σ * (σ ^ m - 1) + (σ - 1) * (3 * k + 4)) := by rw [ih]
      _ = (3 * k + 4) * σ * (σ * (σ ^ m - 1) + (σ - 1)) := by ring
      _ = (3 * k + 4) * σ * (σ ^ (m + 1) - 1) := by rw [hgeo]

private lemma dfsTimeBound_le_of_two_le {σ : ℕ} (hσ : 2 ≤ σ) (k m : ℕ) :
    dfsTimeBound σ k m ≤ 2 * (3 * k + 4) * (σ ^ m - 1) := by
  have hpos : 0 < σ - 1 := by omega
  apply Nat.le_of_mul_le_mul_left _ hpos
  rw [sub_one_mul_dfsTimeBound (by omega) k m]
  have h2 : σ ≤ 2 * (σ - 1) := by omega
  calc (3 * k + 4) * σ * (σ ^ m - 1)
      ≤ (3 * k + 4) * (2 * (σ - 1)) * (σ ^ m - 1) := by gcongr
    _ = (σ - 1) * (2 * (3 * k + 4) * (σ ^ m - 1)) := by ring

/-- Global worst-case running-time bound $O(k \sigma^{w+k})$ for `dfsPrefixTree σ k w` when
$\sigma \ge 2$ and $k \ge 1$. -/
theorem dfsPrefixTree_totalTime_le {σ k : ℕ} (w : ℕ) (hσ : 2 ≤ σ) (hk : 1 ≤ k) :
    (dfsPrefixTree σ k w).totalTime ≤ 14 * k * σ ^ (w + k) := by
  rw [dfsPrefixTree_def]
  dsimp only
  have h1 := dfsNode_totalTime_le k (w + k) (initTruncState σ) []
    { probNum := 0, probDen := 1, totalTime := 1, maxSpace := (initTruncState σ).nodes.size }
  dsimp only at h1
  have h2 := dfsTimeBound_le_of_two_le hσ k (w + k)
  have hpow : 1 ≤ σ ^ (w + k) := Nat.one_le_pow (w + k) σ (by omega)
  have hk14 : 2 * (3 * k + 4) ≤ 14 * k := by omega
  have hmul : 2 * (3 * k + 4) * (σ ^ (w + k) - 1) ≤ 14 * k * (σ ^ (w + k) - 1) :=
    Nat.mul_le_mul_right _ hk14
  have hsub : 14 * k * (σ ^ (w + k) - 1) + 14 * k = 14 * k * σ ^ (w + k) := by
    rw [← Nat.mul_add_one]
    congr 1; omega
  omega

/-- Global $O(k \sigma^{w+k})$ running-time bound for `computeRandStats σ k w`. -/
theorem computeRandStats_time_le {σ k : ℕ} (w : ℕ) (hσ : 2 ≤ σ) (hk : 1 ≤ k) :
    (computeRandStats σ k w).2.1 ≤ 14 * k * σ ^ (w + k) := by
  rw [computeRandStats_def]
  exact dfsPrefixTree_totalTime_le w hσ hk

/-- Asymptotic $O(k \sigma^{w+k})$ running-time bound jointly in $(k, w)$ along `Filter.atTop`
for $\sigma \ge 2$. -/
theorem dfsPrefixTree_totalTime_isBigO {σ : ℕ} (hσ : 2 ≤ σ) :
    (fun p : ℕ × ℕ ↦ ((dfsPrefixTree σ p.1 p.2).totalTime : ℝ)) =O[Filter.atTop]
      (fun p : ℕ × ℕ ↦ (p.1 : ℝ) * (σ : ℝ) ^ (p.2 + p.1)) := by
  refine Asymptotics.IsBigO.of_bound 14 ?_
  filter_upwards [Filter.eventually_ge_atTop ((1, 1) : ℕ × ℕ)] with p hp
  have hle : ((dfsPrefixTree σ p.1 p.2).totalTime : ℝ) ≤
      (14 * p.1 * σ ^ (p.2 + p.1) : ℕ) := by
    exact_mod_cast dfsPrefixTree_totalTime_le p.2 hσ hp.1
  have hnn : (0 : ℝ) ≤ (p.1 : ℝ) * (σ : ℝ) ^ (p.2 + p.1) := by positivity
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg hnn]
  push_cast at hle
  linarith

/-- Asymptotic $O(k \sigma^{w+k})$ running-time bound in $w$ along `Filter.atTop` for
$\sigma \ge 2$ and $k \ge 1$. -/
theorem dfsPrefixTree_totalTime_isBigO_window {σ k : ℕ} (hσ : 2 ≤ σ) (hk : 1 ≤ k) :
    (fun w : ℕ ↦ ((dfsPrefixTree σ k w).totalTime : ℝ)) =O[Filter.atTop]
      (fun w : ℕ ↦ (k : ℝ) * (σ : ℝ) ^ (w + k)) := by
  refine Asymptotics.IsBigO.of_bound 14 ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with w _
  have hle : ((dfsPrefixTree σ k w).totalTime : ℝ) ≤ (14 * k * σ ^ (w + k) : ℕ) := by
    exact_mod_cast dfsPrefixTree_totalTime_le w hσ hk
  have hnn : (0 : ℝ) ≤ (k : ℝ) * (σ : ℝ) ^ (w + k) := by positivity
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg hnn]
  push_cast at hle
  linarith

end GlobalResourceBounds

end Papers.arxiv_2410_16968
