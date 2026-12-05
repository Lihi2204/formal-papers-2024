module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zexi Cai, Wenbo Fei, Doudou Zhou, "MATES:
   Multi-view Aggregated Two-Sample Test", arXiv:2412.16684 (v1),
   https://arxiv.org/abs/2412.16684v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.TwoSampleTest.GraphAsymptotic
public import Papers.arxiv_2412_16684.Theory
import Mathlib.MeasureTheory.Measure.Portmanteau
import TauCeti.Probability.Distributions.ChiSquared.Basic

/-!
# MATES Section 4: Asymptotic View-Collinearity Counterexample and Multi-View Witness

Formalization in Lean 4 under standard Lean axioms of two asymptotic multi-view ($S = 2$)
constructions on canonical similarity-graph carriers for Section 4 of
*MATES: Multi-view Aggregated Two-Sample Test* by Zexi Cai, Wenbo Fei, and Doudou Zhou
(`arXiv:2412.16684v1`):
1. **Block-matching graph family (`blockMatchingMatrix`)**: $\{0, 1\}$-weighted similarity graphs
   with disjoint matched edges $\{4b, 4b + 1\}$ across blocks $b \in [\mathrm{lo}, \mathrm{hi})$
   in `Fin N`, with closed-form invariants $W_1, W_2, W_3, \widetilde{W}_2, \widetilde{W}_3$,
   bounded vertex degree $\le 1$, and identically zero cross-view $2$-path hub sums and $4$-cycle
   counts on all multi-view linear combinations.
2. **Asymptotic view-collinearity counterexample (`collinearMatchingViews`,
   `theorem4_counterexample_without_corr_bound`)**: on $N_k = 4(k + 2)$ ($m_k = n_k = 2(k + 2)$),
   two $\{0, 1\}$-weighted similarity views satisfy every standing and local hypothesis written in
   Theorem 4 — including $m_k, n_k \to \infty$, $m_k / N_k \to 1 / 2$,
   symmetric hollow nonnegative weights, finite-sample positive definiteness
   $\boldsymbol{\Sigma}_w \succ 0$, $\boldsymbol{\Sigma}_{\mathrm{diff}} \succ 0$,
   $\boldsymbol{\Sigma}_S \succ 0$ at every $k$, and Conditions (1)–(5) — while
   $T_2 \ge 3 / 4$ holds for every permutation $\sigma \in \mathfrak{S}_{N_k}$, precluding
   convergence in distribution to $\chi^2_4$ because the view correlation quadratic forms vanish
   asymptotically (`tendsto_corrMatrix_collinearMatchingViews_zero`).
3. **Asymptotic multi-view non-vacuity witness (`disjointMatchingViews`,
   `disjointMatchingViews_satisfies_all_conditions`)**: on $N_k = 8(k + 2)$
   ($m_k = n_k = 4(k + 2)$), two disjoint $\{0, 1\}$-weighted block-matching views simultaneously
   satisfy $\boldsymbol{\Sigma}_w \succ 0$, $\boldsymbol{\Sigma}_{\mathrm{diff}} \succ 0$,
   uniform view correlation lower bounds $\mathbf{R}_{w,k} \succeq \frac{1}{4}\mathbf{I}_2$ and
   $\mathbf{R}_{\mathrm{diff},k} \succeq \frac{1}{4}\mathbf{I}_2$, Lemma 1 sparse-graph Conditions
   (1') and (2') ($\beta = 0, \gamma = 1 / 2$), and Conditions (1)–(5) of Theorem 4.

## Source correspondence

Corresponds to `arXiv:2412.16684v1`, Section 4, Theorem 4 (`\label{thm:limitDist}`, pp. 18–19) and
Lemma 1 (`\label{thm:lemma}`, p. 19), and Supplement S.2.4–S.2.5.

## Formalization Notes

Theorem 4 (`\label{thm:limitDist}`, `arxiv.tex` lines 798–811) in `arXiv:2412.16684v1` states that
Conditions (1)–(5) suffice for $T_S \xrightarrow{d} \chi^2_{2S}$. When $S \ge 2$, the proof in
Supplement S.2.4 requires $b_0^{(s)} = O(1 / \sqrt{W_2^{(s,s)}})$ for the whitened Cramér–Wold
weights, which fails if the view correlation matrices $\mathbf{R}_{w,k}$ or
$\mathbf{R}_{\mathrm{diff},k}$ become asymptotically singular even though
$\boldsymbol{\Sigma}_w \succ 0$ and $\boldsymbol{\Sigma}_{\mathrm{diff}} \succ 0$ hold at every
finite $k$. `theorem4_counterexample_without_corr_bound` establishes this counterexample under
standard Lean axioms; see `README.md#formalization-notes`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti.Probability WithLp
open scoped BigOperators ENNReal Finset MatrixOrder NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2412_16684

/-! ### 1. Block-Matching Similarity Graphs and Exact Finite-Sample Invariants -/

section BlockMatching

/-- $\{0, 1\}$-weighted block-matching similarity matrix on `Fin N` placing unit-weight undirected
edges $\{4b, 4b + 1\}$ in blocks $b \in [\mathrm{lo}, \mathrm{hi})$. -/
def blockMatchingMatrix (N lo hi : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j : Fin N ↦
    if i.val / 4 = j.val / 4 ∧ lo ≤ i.val / 4 ∧ i.val / 4 < hi ∧
        ((i.val % 4 = 0 ∧ j.val % 4 = 1) ∨ (i.val % 4 = 1 ∧ j.val % 4 = 0))
    then 1 else 0

/-- Definitional unfolding of `blockMatchingMatrix`. -/
theorem blockMatchingMatrix_def (N lo hi : ℕ) :
    blockMatchingMatrix N lo hi =
      Matrix.of fun i j : Fin N ↦
        if i.val / 4 = j.val / 4 ∧ lo ≤ i.val / 4 ∧ i.val / 4 < hi ∧
            ((i.val % 4 = 0 ∧ j.val % 4 = 1) ∨ (i.val % 4 = 1 ∧ j.val % 4 = 0))
        then 1 else 0 := by
  unfold blockMatchingMatrix; rfl

/-- Entrywise evaluation of `blockMatchingMatrix`. -/
@[simp, grind =]
theorem blockMatchingMatrix_apply (N lo hi : ℕ) (i j : Fin N) :
    blockMatchingMatrix N lo hi i j =
      if i.val / 4 = j.val / 4 ∧ lo ≤ i.val / 4 ∧ i.val / 4 < hi ∧
          ((i.val % 4 = 0 ∧ j.val % 4 = 1) ∨ (i.val % 4 = 1 ∧ j.val % 4 = 0))
      then 1 else 0 := by
  unfold blockMatchingMatrix; rfl

/-- `blockMatchingMatrix N lo hi` is symmetric. -/
@[simp]
theorem isSymm_blockMatchingMatrix (N lo hi : ℕ) :
    (blockMatchingMatrix N lo hi).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, blockMatchingMatrix_apply]
  split_ifs <;> first | rfl | omega

/-- `blockMatchingMatrix N lo hi` is hollow. -/
theorem isHollowMatrix_blockMatchingMatrix (N lo hi : ℕ) :
    IsHollowMatrix (blockMatchingMatrix N lo hi) := fun i ↦ by
  rw [blockMatchingMatrix_apply, ite_eq_right_iff]; intro h; omega

/-- Every entry of `blockMatchingMatrix N lo hi` is nonnegative. -/
theorem blockMatchingMatrix_nonneg (N lo hi : ℕ) (i j : Fin N) :
    0 ≤ blockMatchingMatrix N lo hi i j := by
  rw [blockMatchingMatrix_apply]; split_ifs <;> norm_num

/-- Every entry of `blockMatchingMatrix N lo hi` is bounded above by $1$. -/
theorem blockMatchingMatrix_le_one (N lo hi : ℕ) (i j : Fin N) :
    blockMatchingMatrix N lo hi i j ≤ 1 := by
  rw [blockMatchingMatrix_apply]; split_ifs <;> norm_num

/-- Entrywise product of two `blockMatchingMatrix` matrices equals the `blockMatchingMatrix` on
$[\max(\mathrm{lo}_1, \mathrm{lo}_2), \min(\mathrm{hi}_1, \mathrm{hi}_2))$. -/
theorem blockMatchingMatrix_mul_apply (N lo₁ hi₁ lo₂ hi₂ : ℕ) (i j : Fin N) :
    blockMatchingMatrix N lo₁ hi₁ i j * blockMatchingMatrix N lo₂ hi₂ i j =
      blockMatchingMatrix N (max lo₁ lo₂) (min hi₁ hi₂) i j := by
  simp only [blockMatchingMatrix_apply]
  split_ifs <;> norm_num <;> omega

private lemma blockMatchingMatrix_apply_eq_partner {N lo hi : ℕ} (hhi : 4 * hi ≤ N)
    (i j : Fin N) :
    blockMatchingMatrix N lo hi i j =
      if h : lo ≤ i.val / 4 ∧ i.val / 4 < hi ∧ i.val % 4 < 2 then
        (if j = ⟨4 * (i.val / 4) + (1 - i.val % 4), by omega⟩ then 1 else 0)
      else 0 := by
  rw [blockMatchingMatrix_apply]
  by_cases h : lo ≤ i.val / 4 ∧ i.val / 4 < hi ∧ i.val % 4 < 2
  · rw [dite_eq_left h]
    by_cases hj : j = ⟨4 * (i.val / 4) + (1 - i.val % 4), by omega⟩
    · have hjv : j.val = 4 * (i.val / 4) + (1 - i.val % 4) := congrArg Fin.val hj
      rw [ite_eq_left (by omega), ite_eq_left hj]
    · have hc : ¬(i.val / 4 = j.val / 4 ∧ lo ≤ i.val / 4 ∧ i.val / 4 < hi ∧
          ((i.val % 4 = 0 ∧ j.val % 4 = 1) ∨ (i.val % 4 = 1 ∧ j.val % 4 = 0))) :=
        fun hc' ↦ hj (by ext; dsimp; omega)
      rw [ite_eq_right hc, ite_eq_right hj]
  · rw [ite_eq_right (by omega), dite_eq_right h]

/-- When $4 \cdot \mathrm{hi} \le N$, the row sum `graphRowSum (blockMatchingMatrix N lo hi) i` is
$1$ on the active matched vertices ($\mathrm{lo} \le \lfloor i / 4 \rfloor < \mathrm{hi}$ and
$i \bmod 4 < 2$) and $0$ elsewhere. -/
theorem graphRowSum_blockMatchingMatrix {N lo hi : ℕ} (hhi : 4 * hi ≤ N) (i : Fin N) :
    graphRowSum (blockMatchingMatrix N lo hi) i =
      if lo ≤ i.val / 4 ∧ i.val / 4 < hi ∧ i.val % 4 < 2 then 1 else 0 := by
  rw [graphRowSum_apply]
  simp_rw [blockMatchingMatrix_apply_eq_partner hhi i]
  by_cases h : lo ≤ i.val / 4 ∧ i.val / 4 < hi ∧ i.val % 4 < 2
  · simp_rw [dite_eq_left h, ite_eq_left h]; simp [Finset.mem_univ]
  · simp_rw [dite_eq_right h, ite_eq_right h]; simp

/-- When $4 \cdot \mathrm{hi} \le N$, every vertex has at most $1$ nonzero incident edge in
`blockMatchingMatrix N lo hi`. -/
theorem card_support_blockMatchingMatrix_le_one {N lo hi : ℕ} (hhi : 4 * hi ≤ N) (i : Fin N) :
    #{j : Fin N | blockMatchingMatrix N lo hi i j ≠ 0} ≤ 1 := by
  simp_rw [blockMatchingMatrix_apply_eq_partner hhi i]
  by_cases h : lo ≤ i.val / 4 ∧ i.val / 4 < hi ∧ i.val % 4 < 2
  · simp_rw [dite_eq_left h]
    let j₀ : Fin N := ⟨4 * (i.val / 4) + (1 - i.val % 4), by omega⟩
    have hsub : ({j : Fin N | (if j = j₀ then (1 : ℝ) else 0) ≠ 0} : Finset (Fin N)) ⊆ {j₀} := by
      intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq,
        ite_eq_right_iff, one_ne_zero, imp_false, Decidable.not_not] at hj
      exact Finset.mem_singleton.mpr hj
    exact (Finset.card_le_card hsub).trans (by simp)
  · simp_rw [dite_eq_right h]; simp

/-- When $4 \cdot \mathrm{hi} \le N$, `graphMaxAbsRowSum (blockMatchingMatrix N lo hi) ≤ 1`. -/
theorem graphMaxAbsRowSum_blockMatchingMatrix_le_one {N lo hi : ℕ} (hhi : 4 * hi ≤ N) :
    graphMaxAbsRowSum (blockMatchingMatrix N lo hi) ≤ 1 := by
  rw [graphMaxAbsRowSum_le_iff _ zero_le_one]
  intro i; rw [graphRowSum_blockMatchingMatrix hhi i]; split_ifs <;> norm_num

private lemma card_active_blockVertices {N lo hi : ℕ} (hhi : 4 * hi ≤ N) :
    #{i : Fin N | lo ≤ i.val / 4 ∧ i.val / 4 < hi ∧ i.val % 4 < 2} = 2 * (hi - lo) := by
  rw [← Finset.card_range (2 * (hi - lo))]
  refine Finset.card_bij (fun (i : Fin N) _ ↦ 2 * (i.val / 4 - lo) + i.val % 4) ?_ ?_ ?_
  · intro i hi_mem
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range] at hi_mem ⊢
    omega
  · intro i₁ h₁ i₂ h₂ heq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
    ext; omega
  · intro t ht
    simp only [Finset.mem_range] at ht
    refine ⟨⟨4 * (lo + t / 2) + t % 2, by omega⟩, ?_, by dsimp only; omega⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega

/-- Closed-form total edge weight $W_1 = 2(\mathrm{hi} - \mathrm{lo})$ of
`blockMatchingMatrix`. -/
theorem graphWeightSum1_blockMatchingMatrix {N lo hi : ℕ} (hhi : 4 * hi ≤ N) :
    graphWeightSum1 (blockMatchingMatrix N lo hi) = 2 * ((hi - lo : ℕ) : ℝ) := by
  rw [graphWeightSum1_eq_sum_graphRowSum]
  simp_rw [graphRowSum_blockMatchingMatrix hhi, Finset.sum_boole, card_active_blockVertices hhi]
  push_cast; ring

/-- Closed-form Frobenius inner product
$W_2 = 2(\min(\mathrm{hi}_1, \mathrm{hi}_2) - \max(\mathrm{lo}_1, \mathrm{lo}_2))$ for two
`blockMatchingMatrix` matrices. -/
theorem graphWeightSum2_blockMatchingMatrix {N lo₁ hi₁ lo₂ hi₂ : ℕ}
    (hhi : 4 * min hi₁ hi₂ ≤ N) :
    graphWeightSum2 (blockMatchingMatrix N lo₁ hi₁) (blockMatchingMatrix N lo₂ hi₂) =
      2 * ((min hi₁ hi₂ - max lo₁ lo₂ : ℕ) : ℝ) := by
  rw [graphWeightSum2_def]
  simp_rw [blockMatchingMatrix_mul_apply, ← graphWeightSum1_def]
  exact graphWeightSum1_blockMatchingMatrix hhi

/-- Closed-form row-sum inner product
$W_3 = 2(\min(\mathrm{hi}_1, \mathrm{hi}_2) - \max(\mathrm{lo}_1, \mathrm{lo}_2))$ for two
`blockMatchingMatrix` matrices. -/
theorem graphWeightSum3_blockMatchingMatrix {N lo₁ hi₁ lo₂ hi₂ : ℕ}
    (hhi₁ : 4 * hi₁ ≤ N) (hhi₂ : 4 * hi₂ ≤ N) :
    graphWeightSum3 (blockMatchingMatrix N lo₁ hi₁) (blockMatchingMatrix N lo₂ hi₂) =
      2 * ((min hi₁ hi₂ - max lo₁ lo₂ : ℕ) : ℝ) := by
  have hmin : 4 * min hi₁ hi₂ ≤ N := by omega
  rw [graphWeightSum3_eq_sum_mul_graphRowSum]
  have hrow (i : Fin N) :
      graphRowSum (blockMatchingMatrix N lo₁ hi₁) i *
          graphRowSum (blockMatchingMatrix N lo₂ hi₂) i =
        graphRowSum (blockMatchingMatrix N (max lo₁ lo₂) (min hi₁ hi₂)) i := by
    rw [graphRowSum_blockMatchingMatrix hhi₁, graphRowSum_blockMatchingMatrix hhi₂,
      graphRowSum_blockMatchingMatrix hmin]
    split_ifs <;> norm_num <;> omega
  simp_rw [hrow, ← graphWeightSum1_eq_sum_graphRowSum]
  exact graphWeightSum1_blockMatchingMatrix hmin

/-- Closed-form fourth-moment edge concentration sum
$\sum_i (\sum_j W_{ij}^2)^2 = 2(\mathrm{hi} - \mathrm{lo})$ for `blockMatchingMatrix`. -/
theorem graphEdgeFourthMomentSum_blockMatchingMatrix {N lo hi : ℕ} (hhi : 4 * hi ≤ N) :
    graphEdgeFourthMomentSum (blockMatchingMatrix N lo hi) = 2 * ((hi - lo : ℕ) : ℝ) := by
  rw [graphEdgeFourthMomentSum_def]
  have hsq (i j : Fin N) :
      (blockMatchingMatrix N lo hi i j) ^ 2 = blockMatchingMatrix N lo hi i j := by
    rw [sq, blockMatchingMatrix_mul_apply, max_self, min_self]
  simp_rw [hsq, ← graphRowSum_apply, graphRowSum_blockMatchingMatrix hhi]
  have hite (i : Fin N) :
      (if lo ≤ i.val / 4 ∧ i.val / 4 < hi ∧ i.val % 4 < 2 then (1 : ℝ) else 0) ^ 2 =
        if lo ≤ i.val / 4 ∧ i.val / 4 < hi ∧ i.val % 4 < 2 then 1 else 0 := by
    split_ifs <;> norm_num
  simp_rw [hite, Finset.sum_boole, card_active_blockVertices hhi]
  push_cast; ring

/-- Closed-form centered row-sum inner product $\widetilde{W}_3$ for two `blockMatchingMatrix`
matrices. -/
theorem graphCenteredWeight3_blockMatchingMatrix {N lo₁ hi₁ lo₂ hi₂ : ℕ}
    (hhi₁ : 4 * hi₁ ≤ N) (hhi₂ : 4 * hi₂ ≤ N) :
    graphCenteredWeight3 (blockMatchingMatrix N lo₁ hi₁) (blockMatchingMatrix N lo₂ hi₂) =
      2 * ((min hi₁ hi₂ - max lo₁ lo₂ : ℕ) : ℝ) -
        4 * ((hi₁ - lo₁ : ℕ) : ℝ) * ((hi₂ - lo₂ : ℕ) : ℝ) / (N : ℝ) := by
  rw [graphCenteredWeight3_def, graphWeightSum3_blockMatchingMatrix hhi₁ hhi₂,
    graphWeightSum1_blockMatchingMatrix hhi₁, graphWeightSum1_blockMatchingMatrix hhi₂]
  ring

/-- Closed-form self-centered invariant $\widetilde{W}_3 = 2r(1 - 2r / N)$ for
`blockMatchingMatrix N lo hi` with $r = \mathrm{hi} - \mathrm{lo}$. -/
theorem graphCenteredWeight3_blockMatchingMatrix_self {N lo hi : ℕ} (hhi : 4 * hi ≤ N) :
    graphCenteredWeight3 (blockMatchingMatrix N lo hi) (blockMatchingMatrix N lo hi) =
      2 * ((hi - lo : ℕ) : ℝ) * (1 - 2 * ((hi - lo : ℕ) : ℝ) / (N : ℝ)) := by
  rw [graphCenteredWeight3_blockMatchingMatrix hhi hhi, min_self, max_self]; ring

/-- Closed-form double-centered Frobenius inner product
$\widetilde{W}_2 - \frac{2}{N - 2}\widetilde{W}_3$ for two `blockMatchingMatrix` matrices when
$4 \le N$. -/
theorem graphDoubleCenteredInner_blockMatchingMatrix {N lo₁ hi₁ lo₂ hi₂ : ℕ} (hN : 4 ≤ N)
    (hhi₁ : 4 * hi₁ ≤ N) (hhi₂ : 4 * hi₂ ≤ N) :
    graphCenteredWeight2 (blockMatchingMatrix N lo₁ hi₁) (blockMatchingMatrix N lo₂ hi₂) -
        2 / ((N : ℝ) - 2) *
          graphCenteredWeight3 (blockMatchingMatrix N lo₁ hi₁) (blockMatchingMatrix N lo₂ hi₂) =
      2 * ((N : ℝ) - 4) / ((N : ℝ) - 2) * ((min hi₁ hi₂ - max lo₁ lo₂ : ℕ) : ℝ) +
        4 / (((N : ℝ) - 1) * ((N : ℝ) - 2)) *
          ((hi₁ - lo₁ : ℕ) : ℝ) * ((hi₂ - lo₂ : ℕ) : ℝ) := by
  have hN4 : (4 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN0 : (N : ℝ) ≠ 0 := by linarith
  have hN1 : (N : ℝ) - 1 ≠ 0 := by linarith
  have hN2 : (N : ℝ) - 2 ≠ 0 := by linarith
  rw [graphCenteredWeight2_def, graphWeightSum2_blockMatchingMatrix (by omega),
    graphWeightSum1_blockMatchingMatrix hhi₁, graphWeightSum1_blockMatchingMatrix hhi₂,
    graphCenteredWeight3_blockMatchingMatrix hhi₁ hhi₂]
  field_simp; ring

/-- When $4 \cdot \mathrm{hi} \le N$ and $\mathrm{lo} < \mathrm{hi}$,
`blockMatchingMatrix N lo hi` satisfies $\widetilde{W}_3 \ge \mathrm{hi} - \mathrm{lo}$ and
$\mathrm{graphMaxHubRatio} \le 1 / \sqrt{\mathrm{hi} - \mathrm{lo}}$. -/
theorem graphMaxHubRatio_blockMatchingMatrix_le {N lo hi : ℕ} (hhi : 4 * hi ≤ N)
    (hlo : lo < hi) :
    ((hi - lo : ℕ) : ℝ) ≤
        graphCenteredWeight3 (blockMatchingMatrix N lo hi) (blockMatchingMatrix N lo hi) ∧
      graphMaxHubRatio (blockMatchingMatrix N lo hi) ≤ 1 / √((hi - lo : ℕ) : ℝ) := by
  set r : ℕ := hi - lo
  have hr_pos : 0 < (r : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN_ge : 4 * (r : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 4 * r ≤ N by omega)
  have hN_pos : 0 < (N : ℝ) := by linarith
  have hratio_le : 2 * (r : ℝ) / (N : ℝ) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ hN_pos (by norm_num)]; linarith
  have hW3_ge : (r : ℝ) ≤
      graphCenteredWeight3 (blockMatchingMatrix N lo hi) (blockMatchingMatrix N lo hi) := by
    rw [graphCenteredWeight3_blockMatchingMatrix_self hhi]; nlinarith
  refine ⟨hW3_ge, ?_⟩
  have hmax_le : graphMaxAbsCenteredRowSum (blockMatchingMatrix N lo hi) ≤ 1 := by
    rw [graphMaxAbsCenteredRowSum_def, ← NNReal.coe_one, NNReal.coe_le_coe, Finset.sup_le_iff]
    intro i _
    rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs, NNReal.coe_one,
      graphCenteredRowVec_apply, graphRowSum_blockMatchingMatrix hhi,
      graphWeightSum1_blockMatchingMatrix hhi]
    have h0 : 0 ≤ 2 * (r : ℝ) / (N : ℝ) := by positivity
    split_ifs <;> exact abs_le.mpr ⟨by linarith, by linarith⟩
  rw [graphMaxHubRatio_def]
  exact div_le_div₀ zero_le_one hmax_le (Real.sqrt_pos.mpr hr_pos) (Real.sqrt_le_sqrt hW3_ge)

private def IsBlockMatchingSupported {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) : Prop :=
  ∀ i j : Fin N, A i j ≠ 0 →
    i.val / 4 = j.val / 4 ∧ ((i.val % 4 = 0 ∧ j.val % 4 = 1) ∨ (i.val % 4 = 1 ∧ j.val % 4 = 0))

private lemma isBlockMatchingSupported_blockMatchingMatrix (N lo hi : ℕ) :
    IsBlockMatchingSupported (blockMatchingMatrix N lo hi) := by
  intro i j hij
  rw [blockMatchingMatrix_apply] at hij
  split_ifs at hij with h
  · exact ⟨h.1, h.2.2.2⟩
  · exact (hij rfl).elim

private lemma isBlockMatchingSupported_graphAggregatedMatrix {N S : ℕ} (b : Fin S → ℝ)
    {W : Fin S → Matrix (Fin N) (Fin N) ℝ}
    (hW : ∀ s : Fin S, IsBlockMatchingSupported (W s)) :
    IsBlockMatchingSupported (graphAggregatedMatrix b W) := by
  intro i j hij
  rw [graphAggregatedMatrix_apply] at hij
  obtain ⟨s, _, hs⟩ := Finset.exists_ne_zero_of_sum_ne_zero hij
  exact hW s i j (right_ne_zero_of_mul hs)

/-- For any multi-view family `W` of `blockMatchingMatrix` views and any aggregation weights `b`,
the cross-view two-path hub sum `graphTwoPathHubSum`, 4-cycle sum `graphFourCycleSum`, and active
4-cycle count `graphFourCycleCount` vanish identically. -/
theorem blockMatching_twoPath_and_fourCycle_eq_zero {N S : ℕ} (lo hi : Fin S → ℕ)
    (b : Fin S → ℝ) :
    let W : Fin S → Matrix (Fin N) (Fin N) ℝ := fun s ↦ blockMatchingMatrix N (lo s) (hi s)
    graphTwoPathHubSum (graphAggregatedMatrix b W) W = 0 ∧
      graphFourCycleSum (graphAggregatedMatrix b W) = 0 ∧
      graphFourCycleCount (graphAggregatedMatrix b W) = 0 := by
  intro W
  let A := graphAggregatedMatrix b W
  have hA : IsBlockMatchingSupported A :=
    isBlockMatchingSupported_graphAggregatedMatrix b fun s ↦
      isBlockMatchingSupported_blockMatchingMatrix N (lo s) (hi s)
  have hcol {i j : Fin N} (hij : i ≠ j) (l : Fin N) : A i l * A j l = 0 := by
    by_contra hne
    have hi' := hA i l (left_ne_zero_of_mul hne)
    have hj' := hA j l (right_ne_zero_of_mul hne)
    exact hij (Fin.ext (by omega))
  have hfour {i j r l : Fin N} (hil : i ≠ l) : A j i * A i r * A j l * A r l = 0 := by
    have hrow : A j i * A j l = 0 := by
      by_contra hne
      have hi' := hA j i (left_ne_zero_of_mul hne)
      have hl' := hA j l (right_ne_zero_of_mul hne)
      exact hil (Fin.ext (by omega))
    linear_combination (A i r * A r l) * hrow
  refine ⟨?_, ?_, ?_⟩
  · rw [graphTwoPathHubSum_def]
    exact Finset.sum_eq_zero fun l _ ↦ Finset.sum_eq_zero fun i _ ↦
      Finset.sum_eq_zero fun j hj ↦ by
        rw [hcol (Finset.mem_erase.mp hj).1.symm l, zero_mul, zero_mul]
  · rw [graphFourCycleSum_def]
    exact Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦
      Finset.sum_eq_zero fun r _ ↦ Finset.sum_eq_zero fun l hl ↦
        hfour (Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).1.symm
  · rw [graphFourCycleCount_def]
    exact Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦
      Finset.sum_eq_zero fun r _ ↦ Finset.sum_eq_zero fun l hl ↦ by
        rw [ite_eq_right_iff]
        intro hne
        exact (hne (hfour (Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).1.symm)).elim

private lemma tendsto_inv_sqrt_add_one_zero :
    Tendsto (fun k : ℕ ↦ 1 / √((k : ℝ) + 1)) atTop (𝓝 0) := by
  have htop : Tendsto (fun k : ℕ ↦ √((k : ℝ) + 1)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  exact (tendsto_inv_atTop_zero.comp htop).congr fun _ ↦ (one_div _).symm

private lemma blockMatching_singleView_conditions
    {N lo hi : ℕ → ℕ} {C_N : ℕ} (hCN : 0 < C_N)
    (hlo : ∀ k, lo k < hi k) (hhi : ∀ k, 4 * hi k ≤ N k)
    (hr : ∀ k, k + 1 ≤ hi k - lo k) (hN_le : ∀ k, N k ≤ C_N * (hi k - lo k)) :
    let M := fun k ↦ blockMatchingMatrix (N k) (lo k) (hi k)
    (∃ C₁ : ℝ, 0 < C₁ ∧ ∀ k,
      graphEdgeFourthMomentSum (M k) ≤
        C₁ * (graphWeightSum2 (M k) (M k)) ^ 2 / (N k : ℝ)) ∧
      Tendsto (fun k ↦ graphLyapunovThirdMomentRatio (M k)) atTop (𝓝 0) ∧
      Tendsto (fun k ↦ graphMaxDegreeRatio (M k)) atTop (𝓝 0) := by
  intro M
  have hN1 (k : ℕ) : 1 ≤ N k := by have := hlo k; have := hhi k; omega
  have hr_pos (k : ℕ) : 0 < ((hi k - lo k : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (by have := hlo k; omega)
  refine ⟨⟨(C_N : ℝ), Nat.cast_pos.mpr hCN, fun k ↦ ?_⟩, ?_, ?_⟩
  · set r : ℕ := hi k - lo k
    have hNk_pos : 0 < (N k : ℝ) := Nat.cast_pos.mpr (hN1 k)
    have hNk_le : (N k : ℝ) ≤ (C_N : ℝ) * (r : ℝ) := by exact_mod_cast hN_le k
    have hr_cast : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (show 1 ≤ r by have := hlo k; omega)
    rw [graphEdgeFourthMomentSum_blockMatchingMatrix (hhi k),
      graphWeightSum2_blockMatchingMatrix (by have := hhi k; omega), min_self, max_self,
      le_div_iff₀ hNk_pos]
    nlinarith
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      tendsto_inv_sqrt_add_one_zero (Eventually.of_forall fun k ↦ ?_)
      (Eventually.of_forall fun k ↦ ?_)
    · have hhub := graphMaxHubRatio_blockMatchingMatrix_le (hhi k) (hlo k)
      exact (graphLyapunovThirdMomentRatio_le_graphMaxHubRatio (hN1 k)
        ((hr_pos k).trans_le hhub.1)).1
    · have hhub := graphMaxHubRatio_blockMatchingMatrix_le (hhi k) (hlo k)
      have hr_ge : (k : ℝ) + 1 ≤ ((hi k - lo k : ℕ) : ℝ) := by exact_mod_cast hr k
      have hle1 := (graphLyapunovThirdMomentRatio_le_graphMaxHubRatio (hN1 k)
        ((hr_pos k).trans_le hhub.1)).2
      exact (hle1.trans hhub.2).trans (div_le_div_of_nonneg_left zero_le_one
        (Real.sqrt_pos.mpr (by positivity)) (Real.sqrt_le_sqrt hr_ge))
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      tendsto_inv_sqrt_add_one_zero
      (Eventually.of_forall fun k ↦ graphMaxDegreeRatio_nonneg (M k))
      (Eventually.of_forall fun k ↦ ?_)
    have hr_ge : (k : ℝ) + 1 ≤ 2 * ((hi k - lo k : ℕ) : ℝ) := by
      have hk_le : (k : ℝ) + 1 ≤ ((hi k - lo k : ℕ) : ℝ) := by exact_mod_cast hr k
      linarith
    rw [graphMaxDegreeRatio_def, graphWeightSum2_blockMatchingMatrix (by have := hhi k; omega),
      min_self, max_self]
    exact div_le_div₀ zero_le_one (graphMaxAbsRowSum_blockMatchingMatrix_le_one (hhi k))
      (Real.sqrt_pos.mpr (by positivity)) (Real.sqrt_le_sqrt hr_ge)

end BlockMatching

/-! ### 2. Asymptotic View-Collinearity Counterexample for Theorem 4 -/

section CollinearCounterexample

/-- Two-view ($S = 2$) block-matching similarity graphs on `Fin N` at step $k$: view $0$ places
$k + 1$ matched edges in blocks $1, \dots, k + 1$ (leaving block $0$ empty), while view $1$ places
$k + 2$ matched edges in blocks $0, \dots, k + 1$. -/
def collinearMatchingViews (N k : ℕ) (s : Fin 2) : Matrix (Fin N) (Fin N) ℝ :=
  if s = 0 then blockMatchingMatrix N 1 (k + 2) else blockMatchingMatrix N 0 (k + 2)

/-- Definitional unfolding of `collinearMatchingViews`. -/
theorem collinearMatchingViews_def (N k : ℕ) (s : Fin 2) :
    collinearMatchingViews N k s =
      if s = 0 then blockMatchingMatrix N 1 (k + 2) else blockMatchingMatrix N 0 (k + 2) := by
  unfold collinearMatchingViews; rfl

private lemma balanced_sample_limits {m n N : ℕ → ℕ} {c : ℕ} (hc : 0 < c)
    (hm : ∀ k, m k = c * (k + 2)) (hn : ∀ k, n k = c * (k + 2))
    (hmn : ∀ k, m k + n k = N k) :
    Tendsto m atTop atTop ∧ Tendsto n atTop atTop ∧ Tendsto N atTop atTop ∧
      Tendsto (fun k ↦ (m k : ℝ) / (N k : ℝ)) atTop (𝓝 (1 / 2 : ℝ)) := by
  have hNk (k : ℕ) : N k = 2 * (c * (k + 2)) := by
    have := hm k; have := hn k; have := hmn k; omega
  have htop (f : ℕ → ℕ) (hf : ∀ k, k ≤ f k) : Tendsto f atTop atTop :=
    tendsto_atTop.mpr fun B ↦ eventually_atTop.mpr ⟨B, fun k hk ↦ hk.trans (hf k)⟩
  refine ⟨htop m fun k ↦ by rw [hm k]; nlinarith, htop n fun k ↦ by rw [hn k]; nlinarith,
    htop N fun k ↦ by rw [hNk k]; nlinarith, tendsto_const_nhds.congr fun k ↦ ?_⟩
  rw [hm k, hNk k]; push_cast
  have hc_pos : 0 < (c : ℝ) := Nat.cast_pos.mpr hc
  have hd : 2 * ((c : ℝ) * ((k : ℝ) + 2)) ≠ 0 := by positivity
  rw [eq_div_iff hd]; ring

/-- View $0$ of `collinearMatchingViews`. -/
@[simp]
theorem collinearMatchingViews_zero (N k : ℕ) :
    collinearMatchingViews N k 0 = blockMatchingMatrix N 1 (k + 2) := by
  unfold collinearMatchingViews; rfl

/-- View $1$ of `collinearMatchingViews`. -/
@[simp]
theorem collinearMatchingViews_one (N k : ℕ) :
    collinearMatchingViews N k 1 = blockMatchingMatrix N 0 (k + 2) := by
  unfold collinearMatchingViews; rfl

private lemma blockMatching_rowDiff {N lo hi b : ℕ} (hhi : 4 * hi ≤ N) (hb : 4 * b + 2 < N) :
    graphCenteredRowVec (blockMatchingMatrix N lo hi) ⟨4 * b, by omega⟩ -
      graphCenteredRowVec (blockMatchingMatrix N lo hi) ⟨4 * b + 2, by omega⟩ =
      if lo ≤ b ∧ b < hi then 1 else 0 := by
  rw [graphCenteredRowVec_apply, graphCenteredRowVec_apply,
    graphRowSum_blockMatchingMatrix hhi, graphRowSum_blockMatchingMatrix hhi]
  have h₂ : ¬(lo ≤ (4 * b + 2) / 4 ∧ (4 * b + 2) / 4 < hi ∧ (4 * b + 2) % 4 < 2) := by omega
  dsimp only; rw [ite_eq_right h₂]
  by_cases h₀ : lo ≤ b ∧ b < hi
  · have h₀' : lo ≤ (4 * b) / 4 ∧ (4 * b) / 4 < hi ∧ (4 * b) % 4 < 2 := by omega
    rw [ite_eq_left h₀', ite_eq_left h₀]; ring
  · have h₀' : ¬(lo ≤ (4 * b) / 4 ∧ (4 * b) / 4 < hi ∧ (4 * b) % 4 < 2) := by omega
    rw [ite_eq_right h₀', ite_eq_right h₀]; ring

private lemma blockMatching_block_alt {N lo hi b : ℕ} (hb : 4 * b + 3 < N) :
    blockMatchingMatrix N lo hi ⟨4 * b, by omega⟩ ⟨4 * b + 1, by omega⟩ +
      blockMatchingMatrix N lo hi ⟨4 * b + 2, by omega⟩ ⟨4 * b + 3, by omega⟩ -
      blockMatchingMatrix N lo hi ⟨4 * b, by omega⟩ ⟨4 * b + 2, by omega⟩ -
      blockMatchingMatrix N lo hi ⟨4 * b + 1, by omega⟩ ⟨4 * b + 3, by omega⟩ =
      if lo ≤ b ∧ b < hi then 1 else 0 := by
  have h01 : blockMatchingMatrix N lo hi ⟨4 * b, by omega⟩ ⟨4 * b + 1, by omega⟩ =
      if lo ≤ b ∧ b < hi then 1 else 0 := by
    rw [blockMatchingMatrix_apply]; dsimp only
    split_ifs <;> first | rfl | omega
  have h23 : blockMatchingMatrix N lo hi ⟨4 * b + 2, by omega⟩ ⟨4 * b + 3, by omega⟩ = 0 := by
    rw [blockMatchingMatrix_apply, ite_eq_right_iff]; intro h; dsimp at h; omega
  have h02 : blockMatchingMatrix N lo hi ⟨4 * b, by omega⟩ ⟨4 * b + 2, by omega⟩ = 0 := by
    rw [blockMatchingMatrix_apply, ite_eq_right_iff]; intro h; dsimp at h; omega
  have h13 : blockMatchingMatrix N lo hi ⟨4 * b + 1, by omega⟩ ⟨4 * b + 3, by omega⟩ = 0 := by
    rw [blockMatchingMatrix_apply, ite_eq_right_iff]; intro h; dsimp at h; omega
  rw [h01, h23, h02, h13]; ring

private lemma posDef_two_blockMatching {N m n lo₀ hi₀ lo₁ hi₁ b₀ b₁ : ℕ}
    (hmn : m + n = N) (hm : 2 ≤ m) (hn : 2 ≤ n)
    (hhi₀ : 4 * hi₀ ≤ N) (hhi₁ : 4 * hi₁ ≤ N)
    (hb₀_N : 4 * b₀ + 3 < N) (hb₁_N : 4 * b₁ + 3 < N)
    (hb₀_0 : lo₀ ≤ b₀ ∧ b₀ < hi₀)
    (hb₁_0 : ¬(lo₀ ≤ b₁ ∧ b₁ < hi₀)) (hb₁_1 : lo₁ ≤ b₁ ∧ b₁ < hi₁) :
    let W : Fin 2 → Matrix (Fin N) (Fin N) ℝ :=
      fun s ↦ if s = 0 then blockMatchingMatrix N lo₀ hi₀ else blockMatchingMatrix N lo₁ hi₁
    (multiViewCovW N m n W).PosDef ∧
      (multiViewCovDiff N m n W).PosDef ∧
      (multiViewCovMatrix N m n W).PosDef := by
  intro W
  have hW0 : W 0 = blockMatchingMatrix N lo₀ hi₀ := rfl
  have hW1 : W 1 = blockMatchingMatrix N lo₁ hi₁ := rfl
  have hSymm (s : Fin 2) : (W s).IsSymm := by fin_cases s <;> simp [W]
  have hHollow (s : Fin 2) : IsHollowMatrix (W s) := by
    fin_cases s <;> exact isHollowMatrix_blockMatchingMatrix _ _ _
  have hLI_diff : LinearIndependent ℝ (fun s : Fin 2 ↦ graphCenteredRowVec (W s)) :=
    Fintype.linearIndependent_iff.mpr fun g hg s ↦ by
      rw [Fin.sum_univ_two] at hg
      have heval (v : Fin N) :
          g 0 * graphCenteredRowVec (W 0) v + g 1 * graphCenteredRowVec (W 1) v = 0 := by
        simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using congrFun hg v
      have hrow (b : ℕ) (hb : 4 * b + 2 < N) :
          g 0 * (if lo₀ ≤ b ∧ b < hi₀ then (1 : ℝ) else 0) +
            g 1 * (if lo₁ ≤ b ∧ b < hi₁ then (1 : ℝ) else 0) = 0 := by
        rw [← blockMatching_rowDiff hhi₀ hb, ← blockMatching_rowDiff hhi₁ hb, ← hW0, ← hW1]
        linarith [heval ⟨4 * b, by omega⟩, heval ⟨4 * b + 2, by omega⟩]
      have eq1 := hrow b₁ (by omega); rw [ite_eq_right hb₁_0, ite_eq_left hb₁_1] at eq1
      have hg1 : g 1 = 0 := by linarith
      have eq0 := hrow b₀ (by omega); rw [ite_eq_left hb₀_0, hg1, zero_mul] at eq0
      have hg0 : g 0 = 0 := by linarith
      fin_cases s <;> assumption
  have hLI_w : LinearIndependent ℝ (fun s : Fin 2 ↦ graphDoubleCenteredMatrix (W s)) :=
    Fintype.linearIndependent_iff.mpr fun g hg s ↦ by
      rw [Fin.sum_univ_two] at hg
      have heval (i j : Fin N) :
          g 0 * graphDoubleCenteredMatrix (W 0) i j +
            g 1 * graphDoubleCenteredMatrix (W 1) i j = 0 := by
        simpa [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] using
          congrFun (congrFun hg i) j
      have halt (b : ℕ) (hb : 4 * b + 3 < N) :
          g 0 * (if lo₀ ≤ b ∧ b < hi₀ then (1 : ℝ) else 0) +
            g 1 * (if lo₁ ≤ b ∧ b < hi₁ then (1 : ℝ) else 0) = 0 := by
        let x₀ : Fin N := ⟨4 * b, by omega⟩
        let x₁ : Fin N := ⟨4 * b + 1, by omega⟩
        let x₂ : Fin N := ⟨4 * b + 2, by omega⟩
        let x₃ : Fin N := ⟨4 * b + 3, by omega⟩
        have h01 : x₀ ≠ x₁ := fun h ↦ by have := congrArg Fin.val h; dsimp [x₀, x₁] at this; omega
        have h23 : x₂ ≠ x₃ := fun h ↦ by have := congrArg Fin.val h; dsimp [x₂, x₃] at this; omega
        have h02 : x₀ ≠ x₂ := fun h ↦ by have := congrArg Fin.val h; dsimp [x₀, x₂] at this; omega
        have h13 : x₁ ≠ x₃ := fun h ↦ by have := congrArg Fin.val h; dsimp [x₁, x₃] at this; omega
        have hdc (A : Matrix (Fin N) (Fin N) ℝ) :
            graphDoubleCenteredMatrix A x₀ x₁ + graphDoubleCenteredMatrix A x₂ x₃ -
              graphDoubleCenteredMatrix A x₀ x₂ - graphDoubleCenteredMatrix A x₁ x₃ =
              A x₀ x₁ + A x₂ x₃ - A x₀ x₂ - A x₁ x₃ := by
          rw [graphDoubleCenteredMatrix_apply_of_ne A h01,
            graphDoubleCenteredMatrix_apply_of_ne A h23,
            graphDoubleCenteredMatrix_apply_of_ne A h02,
            graphDoubleCenteredMatrix_apply_of_ne A h13]
          ring
        rw [← blockMatching_block_alt (lo := lo₀) (hi := hi₀) hb,
          ← blockMatching_block_alt (lo := lo₁) (hi := hi₁) hb, ← hW0, ← hW1,
          ← hdc (W 0), ← hdc (W 1)]
        linarith [heval x₀ x₁, heval x₂ x₃, heval x₀ x₂, heval x₁ x₃]
      have eq1 := halt b₁ hb₁_N; rw [ite_eq_right hb₁_0, ite_eq_left hb₁_1] at eq1
      have hg1 : g 1 = 0 := by linarith
      have eq0 := halt b₀ hb₀_N; rw [ite_eq_left hb₀_0, hg1, zero_mul] at eq0
      have hg0 : g 0 = 0 := by linarith
      fin_cases s <;> assumption
  have hPosW : (multiViewCovW N m n W).PosDef :=
    (theorem3_posDef_covW_iff hmn hm hn hSymm hHollow).mpr hLI_w
  have hPosDiff : (multiViewCovDiff N m n W).PosDef :=
    (theorem3_posDef_covDiff_iff hmn (by omega) (by omega) W).mpr hLI_diff
  exact ⟨hPosW, hPosDiff, (posDef_multiViewCovMatrix_iff hmn (by omega) W).mpr ⟨hPosW, hPosDiff⟩⟩

private lemma posDef_collinearMatchingViews {m n N k : ℕ}
    (hm : m = 2 * (k + 2)) (hn : n = 2 * (k + 2)) (hmn : m + n = N) :
    (multiViewCovW N m n (collinearMatchingViews N k)).PosDef ∧
      (multiViewCovDiff N m n (collinearMatchingViews N k)).PosDef ∧
      (multiViewCovMatrix N m n (collinearMatchingViews N k)).PosDef := by
  have hP := posDef_two_blockMatching (N := N) (m := m) (n := n)
    (lo₀ := 1) (hi₀ := k + 2) (lo₁ := 0) (hi₁ := k + 2) (b₀ := 1) (b₁ := 0)
    hmn (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    ⟨le_refl 1, by omega⟩ (by omega) ⟨le_refl 0, by omega⟩
  have hw : (fun s : Fin 2 ↦ if s = 0 then blockMatchingMatrix N 1 (k + 2)
      else blockMatchingMatrix N 0 (k + 2)) = collinearMatchingViews N k := by
    ext s i j; fin_cases s <;> simp [Fin.zero_eta, Fin.mk_one]
  rwa [hw] at hP

private lemma inner_toEuclideanLin_symm_mul {I₀ : Type*} [Fintype I₀] [DecidableEq I₀]
    {A B : Matrix I₀ I₀ ℝ} (hA : A.IsSymm) (u w : EuclideanSpace ℝ I₀) :
    ⟪A.toEuclideanLin u, B.toEuclideanLin w⟫ = ⟪u, (A * B).toEuclideanLin w⟫ := by
  have hd : B.mulVec w.ofLp ⬝ᵥ A.mulVec u.ofLp = (A * B).mulVec w.ofLp ⬝ᵥ u.ofLp := by
    rw [dotProduct_comm, ← Matrix.vecMul_transpose, hA.eq, ← Matrix.dotProduct_mulVec,
      Matrix.mulVec_mulVec, dotProduct_comm]
  simpa only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toEuclideanLin,
    Matrix.toLpLin_apply, dotProduct] using hd

private lemma sq_inner_le_mul_mahalanobisForm {I₀ : Type*} [Fintype I₀] [DecidableEq I₀]
    {S : Matrix I₀ I₀ ℝ} (hS : S.PosDef) (e v : EuclideanSpace ℝ I₀) :
    ⟪e, v⟫ ^ 2 ≤ ⟪e, S.toEuclideanLin e⟫ * mahalanobisForm S v := by
  let SqrtS := CFC.sqrt S
  have hsq : SqrtS * SqrtS = S := CFC.sqrt_mul_sqrt_self S hS.posSemidef.nonneg
  have hpsd : SqrtS.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg S)
  have hsymm : SqrtS.IsSymm := by
    rw [Matrix.IsSymm, ← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact hpsd.isHermitian.eq
  have hu : IsUnit SqrtS.det := isUnit_iff_ne_zero.mpr fun h ↦ by
    have hp := hS.det_pos; rw [← hsq, Matrix.det_mul, h, mul_zero] at hp; exact lt_irrefl 0 hp
  let x : EuclideanSpace ℝ I₀ := SqrtS.toEuclideanLin e
  let y : EuclideanSpace ℝ I₀ := SqrtS⁻¹.toEuclideanLin v
  have hxy : ⟪x, y⟫ = ⟪e, v⟫ := by
    have h1 : (1 : Matrix I₀ I₀ ℝ).toEuclideanLin v = v := by simp
    rw [inner_toEuclideanLin_symm_mul hsymm, Matrix.mul_nonsing_inv _ hu, h1]
  have hxx : ⟪x, x⟫ = ⟪e, S.toEuclideanLin e⟫ := by
    rw [inner_toEuclideanLin_symm_mul hsymm, hsq]
  have hyy : ⟪y, y⟫ = mahalanobisForm S v := by
    rw [real_inner_self_eq_norm_sq, ← mahalanobisForm_eq_norm_sq_inv_cfcSqrt hS v]
  have hcs := real_inner_mul_inner_self_le x y
  rwa [hxy, hxx, hyy, ← sq] at hcs

private lemma graphStatW_singleEdge_zero_or_one {N q : ℕ} (hq : 1 ≤ q) (hN : N = 4 * q)
    (σ : Equiv.Perm (Fin N)) :
    graphStatW N (2 * q) (2 * q) (blockMatchingMatrix N 0 1) σ = 0 ∨
      graphStatW N (2 * q) (2 * q) (blockMatchingMatrix N 0 1) σ = 1 := by
  let v₀ : Fin N := ⟨0, by omega⟩
  let v₁ : Fin N := ⟨1, by omega⟩
  let i₀ : Fin N := σ.symm v₀
  let i₁ : Fin N := σ.symm v₁
  have hi_ne : i₀ ≠ i₁ := fun h ↦ by
    have hv : v₀ = v₁ := by simpa [i₀, i₁] using congrArg σ h
    exact (by decide : (0 : ℕ) ≠ 1) (congrArg Fin.val hv)
  have hentry (i j : Fin N) :
      blockMatchingMatrix N 0 1 (σ i) (σ j) =
        if (i = i₀ ∧ j = i₁) ∨ (i = i₁ ∧ j = i₀) then 1 else 0 := by
    rw [blockMatchingMatrix_apply]
    have hiff : ((σ i).val / 4 = (σ j).val / 4 ∧ 0 ≤ (σ i).val / 4 ∧ (σ i).val / 4 < 1 ∧
        (((σ i).val % 4 = 0 ∧ (σ j).val % 4 = 1) ∨ ((σ i).val % 4 = 1 ∧ (σ j).val % 4 = 0))) ↔
        ((i = i₀ ∧ j = i₁) ∨ (i = i₁ ∧ j = i₀)) := by
      constructor
      · intro h
        have hpair (u : Fin N) {r : ℕ} (hu4 : (σ u).val < 4) (humod : (σ u).val % 4 = r)
            (hr : r < 2) : u = σ.symm ⟨r, by omega⟩ := by
          apply σ.injective; ext; rw [σ.apply_symm_apply]; dsimp; omega
        rcases h.2.2.2 with ⟨h0, h1⟩ | ⟨h1, h0⟩
        · exact Or.inl ⟨hpair i (by omega) h0 (by omega), hpair j (by omega) h1 (by omega)⟩
        · exact Or.inr ⟨hpair i (by omega) h1 (by omega), hpair j (by omega) h0 (by omega)⟩
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp [i₀, i₁, v₀, v₁]
    by_cases hc : (i = i₀ ∧ j = i₁) ∨ (i = i₁ ∧ j = i₀)
    · rw [ite_eq_left (hiff.mpr hc), ite_eq_left hc]
    · rw [ite_eq_right (mt hiff.mp hc), ite_eq_right hc]
  have hsum_set (S : Finset (Fin N)) :
      (∑ i ∈ S, ∑ j ∈ S, blockMatchingMatrix N 0 1 (σ i) (σ j)) =
        if i₀ ∈ S ∧ i₁ ∈ S then 2 else 0 := by
    simp_rw [hentry]
    by_cases hmem : i₀ ∈ S ∧ i₁ ∈ S
    · rw [ite_eq_left hmem, ← Finset.add_sum_erase _ _ hmem.1,
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hi_ne.symm, hmem.2⟩)]
      have hrow0 : (∑ j ∈ S, if (i₀ = i₀ ∧ j = i₁) ∨ (i₀ = i₁ ∧ j = i₀) then (1 : ℝ) else 0) =
          1 := by
        rw [← Finset.add_sum_erase _ _ hmem.2]
        simp only [true_and, hi_ne, false_and, or_false, ↓reduceIte]
        have hz : (∑ x ∈ S.erase i₁, if x = i₁ then (1 : ℝ) else 0) = 0 :=
          Finset.sum_eq_zero fun x hx ↦ ite_eq_right (Finset.mem_erase.mp hx).1
        linarith
      have hrow1 : (∑ j ∈ S, if (i₁ = i₀ ∧ j = i₁) ∨ (i₁ = i₁ ∧ j = i₀) then (1 : ℝ) else 0) =
          1 := by
        rw [← Finset.add_sum_erase _ _ hmem.1]
        simp only [hi_ne.symm, false_and, true_and, false_or, ↓reduceIte]
        have hz : (∑ x ∈ S.erase i₀, if x = i₀ then (1 : ℝ) else 0) = 0 :=
          Finset.sum_eq_zero fun x hx ↦ ite_eq_right (Finset.mem_erase.mp hx).1
        linarith
      have hrest : (∑ x ∈ (S.erase i₀).erase i₁,
          ∑ j ∈ S, if (x = i₀ ∧ j = i₁) ∨ (x = i₁ ∧ j = i₀) then (1 : ℝ) else 0) = 0 :=
        Finset.sum_eq_zero fun x hx ↦ Finset.sum_eq_zero fun _ _ ↦ by
          simp [(Finset.mem_erase.mp hx).1,
            (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1]
      linarith
    · rw [ite_eq_right hmem]
      refine Finset.sum_eq_zero fun i hi ↦ Finset.sum_eq_zero fun j hj ↦ ?_
      rw [ite_eq_right_iff]; rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact (hmem ⟨hi, hj⟩).elim
      · exact (hmem ⟨hj, hi⟩).elim
  have hN_cast : (N : ℝ) = 4 * (q : ℝ) := by exact_mod_cast hN
  have hq_cast : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hdenom : 4 * (q : ℝ) - 2 ≠ 0 := by linarith
  rw [graphStatW_def, graphStatX_def, graphStatY_def, hsum_set, hsum_set, hN_cast]
  push_cast
  by_cases hx0 : i₀ ∈ graphSampleX N (2 * q) <;> by_cases hx1 : i₁ ∈ graphSampleX N (2 * q)
  · have hy0 : i₀ ∉ graphSampleY N (2 * q) := by
      rw [mem_graphSampleX_iff] at hx0; rw [mem_graphSampleY_iff]; omega
    right; simp only [hx0, hx1, and_self, hy0, false_and, ↓reduceIte, mul_zero, add_zero]
    rw [div_mul_eq_mul_div, div_eq_iff hdenom]; ring
  · have hy0 : i₀ ∉ graphSampleY N (2 * q) := by
      rw [mem_graphSampleX_iff] at hx0; rw [mem_graphSampleY_iff]; omega
    left; simp [hx0, hx1, hy0]
  · have hy1 : i₁ ∉ graphSampleY N (2 * q) := by
      rw [mem_graphSampleX_iff] at hx1; rw [mem_graphSampleY_iff]; omega
    left; simp [hx0, hx1, hy1]
  · have hy0 : i₀ ∈ graphSampleY N (2 * q) := by
      rw [mem_graphSampleX_iff] at hx0; rw [mem_graphSampleY_iff]; omega
    have hy1 : i₁ ∈ graphSampleY N (2 * q) := by
      rw [mem_graphSampleX_iff] at hx1; rw [mem_graphSampleY_iff]; omega
    right; simp only [hx0, hx1, hy0, hy1, and_self, ↓reduceIte, mul_zero, zero_add]
    rw [div_mul_eq_mul_div, div_eq_iff hdenom]; ring

/-- For $m = n = 2(k + 2)$ and $N = 4(k + 2)$, the MATES statistic on `collinearMatchingViews N k`
satisfies $3 / 4 \le T_2(\sigma)$ for every permutation $\sigma \in \mathfrak{S}_N$. -/
theorem matesTestStat_collinearMatchingViews_ge_three_quarters {m n N k : ℕ}
    (hm : m = 2 * (k + 2)) (hn : n = 2 * (k + 2)) (hmn : m + n = N)
    (σ : Equiv.Perm (Fin N)) :
    (3 / 4 : ℝ) ≤ matesTestStat N m n (collinearMatchingViews N k) σ := by
  let q : ℕ := k + 2
  have hq2 : 2 ≤ q := by dsimp [q]; omega
  have hN_eq : N = 4 * q := by dsimp [q]; omega
  obtain ⟨hPosW, hPosDiff, hPosS⟩ := posDef_collinearMatchingViews hm hn hmn
  have hdecomp := theorem2_orthogonal_decomposition hmn (by omega) hPosS σ
  have hdiff_nn := mahalanobisForm_nonneg hPosDiff
    (multiViewCenteredDiff N m n (collinearMatchingViews N k) σ)
  let E : Matrix (Fin N) (Fin N) ℝ := blockMatchingMatrix N 0 1
  have hdiff_entry (i j : Fin N) :
      collinearMatchingViews N k 1 i j - collinearMatchingViews N k 0 i j = E i j := by
    simp only [collinearMatchingViews_one, collinearMatchingViews_zero, E,
      blockMatchingMatrix_apply]
    split_ifs <;> norm_num <;> omega
  let e : EuclideanSpace ℝ (Fin 2) := toLp 2 ![-1, 1]
  have hcs := sq_inner_le_mul_mahalanobisForm hPosW e
    (multiViewCenteredW N m n (collinearMatchingViews N k) σ)
  have hinner_v :
      ⟪e, multiViewCenteredW N m n (collinearMatchingViews N k) σ⟫ =
        graphStatW N m n E σ - graphMeanW N m n E := by
    have hX : graphStatX m (collinearMatchingViews N k 1) σ -
        graphStatX m (collinearMatchingViews N k 0) σ = graphStatX m E σ := by
      simp only [graphStatX_def, ← Finset.sum_sub_distrib, hdiff_entry]
    have hY : graphStatY m (collinearMatchingViews N k 1) σ -
        graphStatY m (collinearMatchingViews N k 0) σ = graphStatY m E σ := by
      simp only [graphStatY_def, ← Finset.sum_sub_distrib, hdiff_entry]
    have hW1 : graphWeightSum1 (collinearMatchingViews N k 1) -
        graphWeightSum1 (collinearMatchingViews N k 0) = graphWeightSum1 E := by
      simp only [graphWeightSum1_def, ← Finset.sum_sub_distrib, hdiff_entry]
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_two, e,
      Matrix.cons_val_zero, Matrix.cons_val_one, multiViewCenteredW_apply,
      graphStatW_def, graphMeanW_def, graphMeanX_def, graphMeanY_def]
    linear_combination
      (((n : ℝ) - 1) / ((N : ℝ) - 2)) * hX + (((m : ℝ) - 1) / ((N : ℝ) - 2)) * hY -
        ((((n : ℝ) - 1) / ((N : ℝ) - 2)) *
            ((m : ℝ) * ((m : ℝ) - 1) / ((N : ℝ) * ((N : ℝ) - 1))) +
          (((m : ℝ) - 1) / ((N : ℝ) - 2)) *
            ((n : ℝ) * ((n : ℝ) - 1) / ((N : ℝ) * ((N : ℝ) - 1)))) * hW1
  have hq_cast : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq2
  have hm_cast : (m : ℝ) = 2 * (q : ℝ) := by dsimp [q]; rw [hm]; push_cast; ring
  have hn_cast : (n : ℝ) = 2 * (q : ℝ) := by dsimp [q]; rw [hn]; push_cast; ring
  have hN_cast : (N : ℝ) = 4 * (q : ℝ) := by exact_mod_cast hN_eq
  have hp0 : 0 < 4 * (q : ℝ) := by linarith
  have hp1 : 0 < 4 * (q : ℝ) - 1 := by linarith
  have hp2 : 0 < 4 * (q : ℝ) - 2 := by linarith
  have hp3 : 0 < 4 * (q : ℝ) - 3 := by linarith
  have hd1 : 4 * (q : ℝ) - 1 ≠ 0 := hp1.ne'
  have hd2 : 4 * (q : ℝ) - 2 ≠ 0 := hp2.ne'
  have hinner_cov :
      ⟪e, (multiViewCovW N m n (collinearMatchingViews N k)).toEuclideanLin e⟫ =
        2 * (q : ℝ) * (2 * (q : ℝ) - 1) / (4 * (q : ℝ) - 1) ^ 2 := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toEuclideanLin,
      Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, e,
      Matrix.cons_val_zero, Matrix.cons_val_one, multiViewCovW_apply,
      collinearMatchingViews_zero, collinearMatchingViews_one]
    have h00 := graphDoubleCenteredInner_blockMatchingMatrix (N := N) (lo₁ := 1) (hi₁ := k + 2)
      (lo₂ := 1) (hi₂ := k + 2) (by omega) (by omega) (by omega)
    have h01 := graphDoubleCenteredInner_blockMatchingMatrix (N := N) (lo₁ := 1) (hi₁ := k + 2)
      (lo₂ := 0) (hi₂ := k + 2) (by omega) (by omega) (by omega)
    have h10 := graphDoubleCenteredInner_blockMatchingMatrix (N := N) (lo₁ := 0) (hi₁ := k + 2)
      (lo₂ := 1) (hi₂ := k + 2) (by omega) (by omega) (by omega)
    have h11 := graphDoubleCenteredInner_blockMatchingMatrix (N := N) (lo₁ := 0) (hi₁ := k + 2)
      (lo₂ := 0) (hi₂ := k + 2) (by omega) (by omega) (by omega)
    rw [graphCovWW_def, graphCovWW_def, graphCovWW_def, graphCovWW_def, h00, h01, h10, h11]
    have hs1 : ((min (k + 2) (k + 2) - max 1 1 : ℕ) : ℝ) = (q : ℝ) - 1 := by
      rw [min_self, max_self]; dsimp [q]; push_cast; ring
    have hs01 : ((min (k + 2) (k + 2) - max 1 0 : ℕ) : ℝ) = (q : ℝ) - 1 := by
      rw [min_self, (show max 1 0 = 1 by decide)]; dsimp [q]; push_cast; ring
    have hs10 : ((min (k + 2) (k + 2) - max 0 1 : ℕ) : ℝ) = (q : ℝ) - 1 := by
      rw [min_self, (show max 0 1 = 1 by decide)]; dsimp [q]; push_cast; ring
    have hs0 : ((k + 2 - 0 : ℕ) : ℝ) = (q : ℝ) := rfl
    have hsq1 : ((k + 2 - 1 : ℕ) : ℝ) = (q : ℝ) - 1 := by dsimp [q]; push_cast; ring
    rw [hs1, hs01, hs10, min_self, max_self, hs0, hsq1, hm_cast, hn_cast, hN_cast]
    let C := 2 * (2 * (q : ℝ)) * (2 * (q : ℝ)) * (2 * (q : ℝ) - 1) * (2 * (q : ℝ) - 1) /
      (4 * (q : ℝ) * (4 * (q : ℝ) - 1) * (4 * (q : ℝ) - 2) * (4 * (q : ℝ) - 3))
    change _ = 2 * (q : ℝ) * (2 * (q : ℝ) - 1) / (4 * (q : ℝ) - 1) ^ 2
    refine Eq.trans ?_ (show C * (2 * (4 * (q : ℝ) - 4) / (4 * (q : ℝ) - 2) +
        4 / ((4 * (q : ℝ) - 1) * (4 * (q : ℝ) - 2))) =
        2 * (q : ℝ) * (2 * (q : ℝ) - 1) / (4 * (q : ℝ) - 1) ^ 2 from ?_)
    · ring
    · dsimp only [C]
      have hsum : 2 * (4 * (q : ℝ) - 4) / (4 * (q : ℝ) - 2) +
          4 / ((4 * (q : ℝ) - 1) * (4 * (q : ℝ) - 2)) =
          (2 * (4 * (q : ℝ) - 3) * (2 * (q : ℝ) - 1) * 2) /
            ((4 * (q : ℝ) - 1) * (4 * (q : ℝ) - 2)) := by
        rw [div_add_div _ _ hd2 (mul_ne_zero hd1 hd2),
          div_eq_div_iff (by positivity) (by positivity)]
        ring
      rw [hsum, div_mul_div_comm, div_eq_div_iff (by positivity) (by positivity)]
      ring
  have hmeanE : graphMeanW N m n E = (2 * (q : ℝ) - 1) / (4 * (q : ℝ) - 1) := by
    rw [graphMeanW_def, graphMeanX_def, graphMeanY_def,
      graphWeightSum1_blockMatchingMatrix (N := N) (lo := 0) (hi := 1) (by omega),
      hm_cast, hn_cast, hN_cast]
    simp only [Nat.sub_zero, Nat.cast_one]
    rw [← add_mul, ← add_div,
      (show 2 * (q : ℝ) - 1 + (2 * (q : ℝ) - 1) = 4 * (q : ℝ) - 2 by ring),
      div_self hd2, one_mul, div_mul_eq_mul_div, div_eq_div_iff (by positivity) hd1]
    ring
  have hsq_ge :
      ((2 * (q : ℝ) - 1) / (4 * (q : ℝ) - 1)) ^ 2 ≤
        (graphStatW N m n E σ - graphMeanW N m n E) ^ 2 := by
    have hstat : graphStatW N m n E σ = 0 ∨ graphStatW N m n E σ = 1 := by
      rw [hm, hn]; exact graphStatW_singleEdge_zero_or_one (by omega : 1 ≤ q) hN_eq σ
    rcases hstat with h0 | h1
    · rw [h0, hmeanE]; ring_nf; exact le_rfl
    · rw [h1, hmeanE]
      have h1_sub : 1 - (2 * (q : ℝ) - 1) / (4 * (q : ℝ) - 1) =
          2 * (q : ℝ) / (4 * (q : ℝ) - 1) := by
        rw [sub_eq_iff_eq_add, ← add_div, eq_div_iff hd1]; ring
      rw [h1_sub, div_pow, div_pow]
      exact div_le_div_of_nonneg_right (by nlinarith) (sq_nonneg _)
  rw [hinner_v, hinner_cov] at hcs
  have hcov_pos : 0 < 2 * (q : ℝ) * (2 * (q : ℝ) - 1) / (4 * (q : ℝ) - 1) ^ 2 := by
    have : 0 < 2 * (q : ℝ) - 1 := by linarith
    positivity
  have hmah_ge :
      (2 * (q : ℝ) - 1) / (2 * (q : ℝ)) ≤
        mahalanobisForm (multiViewCovW N m n (collinearMatchingViews N k))
          (multiViewCenteredW N m n (collinearMatchingViews N k) σ) := by
    have hle := hsq_ge.trans hcs
    rw [← div_le_iff₀' hcov_pos] at hle
    refine (le_of_eq ?_).trans hle
    have h2q1 : 2 * (q : ℝ) - 1 ≠ 0 := by linarith
    rw [div_pow, div_div_div_cancel_right₀ (pow_ne_zero 2 hd1), sq, mul_comm (2 * (q : ℝ)),
      mul_div_mul_left _ _ h2q1]
  have h34 : (3 / 4 : ℝ) ≤ (2 * (q : ℝ) - 1) / (2 * (q : ℝ)) := by
    rw [div_le_div_iff₀ (by norm_num) (by linarith)]; linarith
  linarith

/-- Along `collinearMatchingViews`, the quadratic forms of both view correlation matrices
$\mathbf{R}_{w,k}$ and $\mathbf{R}_{\mathrm{diff},k}$ at $\mathbf{e} = (-1, 1)^{\mathsf{T}}$
converge to $0$ as $k \to \infty$, exhibiting asymptotic collinearity of the two views. -/
theorem tendsto_corrMatrix_collinearMatchingViews_zero
    (m n N : ℕ → ℕ)
    (hm : ∀ k, m k = 2 * (k + 2)) (hn : ∀ k, n k = 2 * (k + 2))
    (hmn : ∀ k, m k + n k = N k) :
    let e : Fin 2 → ℝ := ![-1, 1]
    Tendsto (fun k ↦
        e ⬝ᵥ (covToCorrMatrix
          (multiViewCovW (N k) (m k) (n k) (collinearMatchingViews (N k) k))).mulVec e)
      atTop (𝓝 0) ∧
      Tendsto (fun k ↦
        e ⬝ᵥ (covToCorrMatrix
          (multiViewCovDiff (N k) (m k) (n k) (collinearMatchingViews (N k) k))).mulVec e)
      atTop (𝓝 0) := by
  intro e
  have hquad {M : Matrix (Fin 2) (Fin 2) ℝ} (hPos : M.PosDef) :
      0 ≤ e ⬝ᵥ (covToCorrMatrix M).mulVec e ∧
        e ⬝ᵥ (covToCorrMatrix M).mulVec e = 2 * (1 - M 0 1 / (√(M 0 0) * √(M 1 1))) := by
    have h00 : 0 < M 0 0 := hPos.diag_pos
    have h11 : 0 < M 1 1 := hPos.diag_pos
    have hsymm : M 1 0 = M 0 1 := by
      have hs : M.IsSymm := by
        rw [Matrix.IsSymm, ← Matrix.conjTranspose_eq_transpose_of_trivial]
        exact hPos.isHermitian.eq
      exact hs.apply 0 1
    have hR00 : M 0 0 / (√(M 0 0) * √(M 0 0)) = 1 := by
      rw [Real.mul_self_sqrt h00.le, div_self h00.ne']
    have hR11 : M 1 1 / (√(M 1 1) * √(M 1 1)) = 1 := by
      rw [Real.mul_self_sqrt h11.le, div_self h11.ne']
    have heq : e ⬝ᵥ (covToCorrMatrix M).mulVec e = 2 * (1 - M 0 1 / (√(M 0 0) * √(M 1 1))) := by
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, e, covToCorrMatrix_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, hR00, hR11, hsymm, mul_comm √(M 1 1) √(M 0 0)]
      ring
    let u : Fin 2 → ℝ := fun s ↦ e s / √(M s s)
    have hpos_vec : 0 ≤ u ⬝ᵥ M.mulVec u := by
      simpa using hPos.posSemidef.dotProduct_mulVec_nonneg u
    have hrew : u ⬝ᵥ M.mulVec u = e ⬝ᵥ (covToCorrMatrix M).mulVec e := by
      simp only [u, Matrix.mulVec, dotProduct, Fin.sum_univ_two, covToCorrMatrix_apply]; ring
    exact ⟨hrew ▸ hpos_vec, heq⟩
  have hratio_lim : Tendsto (fun k : ℕ ↦ 2 * (1 - √(((k : ℝ) + 1) / ((k : ℝ) + 3))))
      atTop (𝓝 0) := by
    have hdiv : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1) / ((k : ℝ) + 3)) atTop (𝓝 1) := by
      have h1 : Tendsto (fun k : ℕ ↦ (1 : ℝ) - 2 / ((k : ℝ) + 3)) atTop (𝓝 (1 - 0)) :=
        tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
      rw [sub_zero] at h1
      refine h1.congr fun k ↦ ?_
      have hd : (k : ℝ) + 3 ≠ 0 := by positivity
      rw [sub_eq_iff_eq_add, ← add_div, eq_div_iff hd]; ring
    have hs := (Real.continuous_sqrt.tendsto 1).comp hdiv
    rw [Real.sqrt_one] at hs
    simpa using tendsto_const_nhds (x := (2 : ℝ)).mul (tendsto_const_nhds (x := (1 : ℝ)).sub hs)
  have hNk (k : ℕ) : N k = 4 * (k + 2) := by have := hm k; have := hn k; have := hmn k; omega
  have hPos (k : ℕ) := posDef_collinearMatchingViews (hm k) (hn k) (hmn k)
  refine ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hratio_lim
      (Eventually.of_forall fun k ↦ (hquad (hPos k).1).1) (Eventually.of_forall fun k ↦ ?_),
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hratio_lim
      (Eventually.of_forall fun k ↦ (hquad (hPos k).2.1).1) (Eventually.of_forall fun k ↦ ?_)⟩
  · let M := multiViewCovW (N k) (m k) (n k) (collinearMatchingViews (N k) k)
    have hPosM : M.PosDef := (hPos k).1
    rw [(hquad hPosM).2]
    have h00_pos : 0 < M 0 0 := hPosM.diag_pos
    have h11_pos : 0 < M 1 1 := hPosM.diag_pos
    have h4N : 4 ≤ N k := by have := hNk k; omega
    have h4hi : 4 * (k + 2) ≤ N k := by have := hNk k; omega
    have h00 := graphDoubleCenteredInner_blockMatchingMatrix h4N h4hi h4hi (lo₁ := 1) (lo₂ := 1)
    have h01 := graphDoubleCenteredInner_blockMatchingMatrix h4N h4hi h4hi (lo₁ := 1) (lo₂ := 0)
    have h11 := graphDoubleCenteredInner_blockMatchingMatrix h4N h4hi h4hi (lo₁ := 0) (lo₂ := 0)
    have hs1 : ((min (k + 2) (k + 2) - max 1 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by
      rw [min_self, max_self]; push_cast; ring
    have hs01 : ((min (k + 2) (k + 2) - max 1 0 : ℕ) : ℝ) = (k : ℝ) + 1 := by
      rw [min_self, (show max 1 0 = 1 by decide)]; push_cast; ring
    have hs0 : ((k + 2 - 0 : ℕ) : ℝ) = (k : ℝ) + 2 := by push_cast; ring
    have hsq1 : ((k + 2 - 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
    have hM01_eq : ((k : ℝ) + 2) * M 0 1 = ((k : ℝ) + 1) * M 1 1 := by
      dsimp only [M]
      rw [multiViewCovW_apply, multiViewCovW_apply, collinearMatchingViews_zero,
        collinearMatchingViews_one, graphCovWW_def, graphCovWW_def, h01, h11, hs01,
        min_self, max_self, hs0, hsq1]
      ring
    have hM00_le : M 0 0 ≤ M 0 1 := by
      dsimp only [M]
      rw [multiViewCovW_apply, multiViewCovW_apply, collinearMatchingViews_zero,
        collinearMatchingViews_one, graphCovWW_def, graphCovWW_def, h00, h01, hs1, hs01,
        hs0, hsq1]
      have hN8 : (8 : ℝ) ≤ (N k : ℝ) := by exact_mod_cast (show 8 ≤ N k by have := hNk k; omega)
      have hm4 : (4 : ℝ) ≤ (m k : ℝ) := by exact_mod_cast (show 4 ≤ m k by have := hm k; omega)
      have hn4 : (4 : ℝ) ≤ (n k : ℝ) := by exact_mod_cast (show 4 ≤ n k by have := hn k; omega)
      have hc_nn : 0 ≤ 2 * (m k : ℝ) * (n k : ℝ) * ((m k : ℝ) - 1) * ((n k : ℝ) - 1) /
          ((N k : ℝ) * ((N k : ℝ) - 1) * ((N k : ℝ) - 2) * ((N k : ℝ) - 3)) := by
        have : 0 < (m k : ℝ) - 1 := by linarith
        have : 0 < (n k : ℝ) - 1 := by linarith
        have : 0 < (N k : ℝ) - 1 := by linarith
        have : 0 < (N k : ℝ) - 2 := by linarith
        have : 0 < (N k : ℝ) - 3 := by linarith
        positivity
      have hb_nn : 0 ≤ 4 / (((N k : ℝ) - 1) * ((N k : ℝ) - 2)) := by
        have : 0 < (N k : ℝ) - 1 := by linarith
        have : 0 < (N k : ℝ) - 2 := by linarith
        positivity
      refine mul_le_mul_of_nonneg_left ?_ hc_nn
      nlinarith
    have hM01_pos : 0 < M 0 1 := h00_pos.trans_le hM00_le
    have hsq_le : ((k : ℝ) + 1) / ((k : ℝ) + 3) ≤ (M 0 1 / (√(M 0 0) * √(M 1 1))) ^ 2 := by
      rw [div_pow, mul_pow, Real.sq_sqrt h00_pos.le, Real.sq_sqrt h11_pos.le,
        div_le_div_iff₀ (by positivity) (mul_pos h00_pos h11_pos)]
      nlinarith [mul_le_mul_of_nonneg_right hM00_le h11_pos.le]
    have hsqrt_le : √(((k : ℝ) + 1) / ((k : ℝ) + 3)) ≤ M 0 1 / (√(M 0 0) * √(M 1 1)) := by
      have hnn : 0 ≤ M 0 1 / (√(M 0 0) * √(M 1 1)) := by positivity
      simpa only [Real.sqrt_sq hnn] using Real.sqrt_le_sqrt hsq_le
    linarith
  · let M := multiViewCovDiff (N k) (m k) (n k) (collinearMatchingViews (N k) k)
    have hPosM : M.PosDef := (hPos k).2.1
    rw [(hquad hPosM).2]
    have h00_pos : 0 < M 0 0 := hPosM.diag_pos
    have h11_pos : 0 < M 1 1 := hPosM.diag_pos
    have hN_cast : (N k : ℝ) = 4 * ((k : ℝ) + 2) := by rw [hNk k]; push_cast; ring
    have h4hi : 4 * (k + 2) ≤ N k := by have := hNk k; omega
    have h00 := graphCenteredWeight3_blockMatchingMatrix h4hi h4hi (lo₁ := 1) (lo₂ := 1)
    have h01 := graphCenteredWeight3_blockMatchingMatrix h4hi h4hi (lo₁ := 1) (lo₂ := 0)
    have h11 := graphCenteredWeight3_blockMatchingMatrix h4hi h4hi (lo₁ := 0) (lo₂ := 0)
    have hs1 : ((min (k + 2) (k + 2) - max 1 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by
      rw [min_self, max_self]; push_cast; ring
    have hs01 : ((min (k + 2) (k + 2) - max 1 0 : ℕ) : ℝ) = (k : ℝ) + 1 := by
      rw [min_self, (show max 1 0 = 1 by decide)]; push_cast; ring
    have hs0 : ((k + 2 - 0 : ℕ) : ℝ) = (k : ℝ) + 2 := by push_cast; ring
    have hsq1 : ((k + 2 - 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
    have hW3_01 : graphCenteredWeight3 (blockMatchingMatrix (N k) 1 (k + 2))
        (blockMatchingMatrix (N k) 0 (k + 2)) = (k : ℝ) + 1 := by
      rw [h01, hs01, hsq1, hs0, hN_cast]; field_simp; ring
    have hW3_11 : graphCenteredWeight3 (blockMatchingMatrix (N k) 0 (k + 2))
        (blockMatchingMatrix (N k) 0 (k + 2)) = (k : ℝ) + 2 := by
      rw [h11, min_self, max_self, hs0, hN_cast]; field_simp; ring
    have hW3_00 : graphCenteredWeight3 (blockMatchingMatrix (N k) 1 (k + 2))
        (blockMatchingMatrix (N k) 1 (k + 2)) =
        ((k : ℝ) + 1) * ((k : ℝ) + 3) / ((k : ℝ) + 2) := by
      rw [h00, hs1, hsq1, hN_cast]; field_simp; ring
    have hM01_pos : 0 < M 0 1 := by
      dsimp only [M]
      rw [multiViewCovDiff_apply, collinearMatchingViews_zero, collinearMatchingViews_one,
        graphCovDiff_def, hW3_01]
      have hN8 : (8 : ℝ) ≤ (N k : ℝ) := by exact_mod_cast (show 8 ≤ N k by have := hNk k; omega)
      have hm4 : (4 : ℝ) ≤ (m k : ℝ) := by exact_mod_cast (show 4 ≤ m k by have := hm k; omega)
      have hn4 : (4 : ℝ) ≤ (n k : ℝ) := by exact_mod_cast (show 4 ≤ n k by have := hn k; omega)
      have : 0 < (N k : ℝ) - 1 := by linarith
      positivity
    have hsq_eq : (M 0 1 / (√(M 0 0) * √(M 1 1))) ^ 2 = ((k : ℝ) + 1) / ((k : ℝ) + 3) := by
      rw [div_pow, mul_pow, Real.sq_sqrt h00_pos.le, Real.sq_sqrt h11_pos.le,
        div_eq_div_iff (mul_pos h00_pos h11_pos).ne' (by positivity)]
      dsimp only [M]
      rw [multiViewCovDiff_apply, multiViewCovDiff_apply, multiViewCovDiff_apply,
        collinearMatchingViews_zero, collinearMatchingViews_one, graphCovDiff_def,
        graphCovDiff_def, graphCovDiff_def, hW3_00, hW3_01, hW3_11]
      field_simp
    have hsqrt_eq : M 0 1 / (√(M 0 0) * √(M 1 1)) = √(((k : ℝ) + 1) / ((k : ℝ) + 3)) := by
      have hnn : 0 ≤ M 0 1 / (√(M 0 0) * √(M 1 1)) := by positivity
      rw [← hsq_eq, Real.sqrt_sq hnn]
    rw [hsqrt_eq]

private lemma chiSquaredMeasure_four_Ioo_pos :
    0 < (chiSquaredMeasure (2 * ((2 : ℕ) : ℝ))) (Set.Ioo 0 (3 / 4)) := by
  have h22 : (2 : ℝ) * ((2 : ℕ) : ℝ) = 4 := by norm_num
  rw [h22, chiSquaredMeasure_eq_withDensity (by norm_num : (0 : ℝ) < 4)]
  let J : Set ℝ := Set.Icc (1 / 4) (1 / 2)
  have hJ_sub : J ⊆ Set.Ioo 0 (3 / 4) := fun x hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hJ_meas : MeasurableSet J := measurableSet_Icc
  let c : ℝ := (1 / 4) * Real.exp (-1) / (4 * Real.Gamma 2)
  have hGamma_pos : 0 < Real.Gamma 2 := Real.Gamma_pos_of_pos (by norm_num)
  have hc_pos : 0 < c := by positivity
  have hpdf_ge : ∀ x ∈ J, ENNReal.ofReal c ≤ chiSquaredPDF 4 x := by
    intro x hx
    rw [chiSquaredPDF_of_nonneg (by linarith [hx.1])]
    refine ENNReal.ofReal_le_ofReal ?_
    have hexp : Real.exp (-1) ≤ Real.exp (-x / 2) := Real.exp_le_exp.mpr (by linarith [hx.2])
    have hp1 : ((4 : ℝ) / 2 - 1) = 1 := by norm_num
    have hp2 : ((4 : ℝ) / 2) = 2 := by norm_num
    have h2pow : (2 : ℝ) ^ (2 : ℝ) = 4 := by norm_num
    rw [hp1, hp2, Real.rpow_one, h2pow]
    exact div_le_div_of_nonneg_right
      (mul_le_mul hx.1 hexp (Real.exp_pos _).le (by linarith [hx.1])) (by positivity)
  have hvol_pos : 0 < ENNReal.ofReal c * volume J := by
    rw [Real.volume_Icc]
    exact ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hc_pos).ne'
      (ENNReal.ofReal_pos.mpr (by norm_num)).ne'
  refine hvol_pos.trans_le ?_
  calc
    ENNReal.ofReal c * volume J
        = ∫⁻ _x in J, ENNReal.ofReal c ∂volume := (setLIntegral_const J _).symm
    _ ≤ ∫⁻ x in J, chiSquaredPDF 4 x ∂volume := setLIntegral_mono' hJ_meas hpdf_ge
    _ = (volume.withDensity (chiSquaredPDF 4)) J := (withDensity_apply _ hJ_meas).symm
    _ ≤ (volume.withDensity (chiSquaredPDF 4)) (Set.Ioo 0 (3 / 4)) := measure_mono hJ_sub

/-- **Asymptotic view-collinearity counterexample**: for $m_k = n_k = 2(k + 2)$ and
$N_k = 4(k + 2)$, the two-view $\{0, 1\}$ block-matching sequence `collinearMatchingViews`
satisfies $m_k, n_k, N_k \to \infty$, $m_k / N_k \to 1 / 2 \in (0, 1)$, symmetry, hollowness,
entrywise nonnegativity, finite-sample positive definiteness $\boldsymbol{\Sigma}_w \succ 0$,
$\boldsymbol{\Sigma}_{\mathrm{diff}} \succ 0$, $\boldsymbol{\Sigma}_S \succ 0$ at every $k$, and
all five edge-fourth-moment, Lyapunov third-moment, degree, two-path hub, and four-cycle
regularity hypotheses, yet $T_2$ does **not** converge in distribution to $\chi^2_4$. -/
theorem theorem4_counterexample_without_corr_bound
    (m n N : ℕ → ℕ)
    (hm : ∀ k, m k = 2 * (k + 2)) (hn : ∀ k, n k = 2 * (k + 2))
    (hmn : ∀ k, m k + n k = N k)
    [∀ k, MeasurableSpace (Equiv.Perm (Fin (N k)))]
    [∀ k, MeasurableSingletonClass (Equiv.Perm (Fin (N k)))] :
    let W := fun k ↦ collinearMatchingViews (N k) k
    Tendsto m atTop atTop ∧
      Tendsto n atTop atTop ∧
      Tendsto N atTop atTop ∧
      Tendsto (fun k ↦ (m k : ℝ) / (N k : ℝ)) atTop (𝓝 (1 / 2 : ℝ)) ∧
      (∀ k s, (W k s).IsSymm ∧ IsHollowMatrix (W k s) ∧ ∀ i j, 0 ≤ W k s i j) ∧
      (∀ k, (multiViewCovW (N k) (m k) (n k) (W k)).PosDef ∧
        (multiViewCovDiff (N k) (m k) (n k) (W k)).PosDef ∧
        (multiViewCovMatrix (N k) (m k) (n k) (W k)).PosDef) ∧
      (∀ s : Fin 2, ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ k,
        graphEdgeFourthMomentSum (W k s) ≤
          C₁ * (graphWeightSum2 (W k s) (W k s)) ^ 2 / (N k : ℝ)) ∧
      (∀ s : Fin 2, Tendsto (fun k ↦ graphLyapunovThirdMomentRatio (W k s)) atTop (𝓝 0)) ∧
      (∀ s : Fin 2, Tendsto (fun k ↦ graphMaxDegreeRatio (W k s)) atTop (𝓝 0)) ∧
      (∀ b : ℕ → Fin 2 → ℝ,
        (∀ s : Fin 2, ∃ C_b : ℝ, 0 < C_b ∧ ∀ k,
          |b k s| ≤ C_b / √(graphWeightSum2 (W k s) (W k s))) →
        Tendsto (fun k ↦ graphTwoPathHubSum (graphAggregatedMatrix (b k) (W k)) (W k))
          atTop (𝓝 0)) ∧
      (∀ b : ℕ → Fin 2 → ℝ,
        (∀ s : Fin 2, ∃ C_b : ℝ, 0 < C_b ∧ ∀ k,
          |b k s| ≤ C_b / √(graphWeightSum2 (W k s) (W k s))) →
        Tendsto (fun k ↦ graphFourCycleSum (graphAggregatedMatrix (b k) (W k)))
          atTop (𝓝 0)) ∧
      ¬ TendstoInDistribution
        (fun k ↦ matesTestStat (N k) (m k) (n k) (W k))
        atTop (id : ℝ → ℝ)
        (fun k ↦ Equiv.Perm.uniformMeasure (Fin (N k)))
        (chiSquaredMeasure (2 * ((2 : ℕ) : ℝ))) := by
  intro W
  have hNk (k : ℕ) : N k = 4 * (k + 2) := by have := hm k; have := hn k; have := hmn k; omega
  obtain ⟨hm_top, hn_top, hN_top, hp_lim⟩ := balanced_sample_limits (by decide) hm hn hmn
  have hcond_v0 := blockMatching_singleView_conditions (N := N) (lo := fun _ ↦ 1)
    (hi := fun k ↦ k + 2) (C_N := 8) (by decide) (fun _ ↦ by omega)
    (fun k ↦ by have := hNk k; omega) (fun _ ↦ by omega) (fun k ↦ by have := hNk k; omega)
  have hcond_v1 := blockMatching_singleView_conditions (N := N) (lo := fun _ ↦ 0)
    (hi := fun k ↦ k + 2) (C_N := 8) (by decide) (fun _ ↦ by omega)
    (fun k ↦ by have := hNk k; omega) (fun _ ↦ by omega) (fun k ↦ by have := hNk k; omega)
  have hW_eq (k : ℕ) :
      W k = fun s : Fin 2 ↦
        blockMatchingMatrix (N k) (if s = 0 then 1 else 0) (k + 2) := by
    ext s i j; fin_cases s <;> simp [W, Fin.zero_eta, Fin.mk_one]
  refine ⟨hm_top, hn_top, hN_top, hp_lim, ?_,
    fun k ↦ posDef_collinearMatchingViews (hm k) (hn k) (hmn k), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k s; fin_cases s
    · simpa only [W, Fin.zero_eta, collinearMatchingViews_zero] using
        ⟨isSymm_blockMatchingMatrix _ _ _, isHollowMatrix_blockMatchingMatrix _ _ _,
          blockMatchingMatrix_nonneg _ _ _⟩
    · simpa only [W, Fin.mk_one, collinearMatchingViews_one] using
        ⟨isSymm_blockMatchingMatrix _ _ _, isHollowMatrix_blockMatchingMatrix _ _ _,
          blockMatchingMatrix_nonneg _ _ _⟩
  · intro s; fin_cases s
    · simpa only [W, Fin.zero_eta, collinearMatchingViews_zero] using hcond_v0.1
    · simpa only [W, Fin.mk_one, collinearMatchingViews_one] using hcond_v1.1
  · intro s; fin_cases s
    · simpa only [W, Fin.zero_eta, collinearMatchingViews_zero] using hcond_v0.2.1
    · simpa only [W, Fin.mk_one, collinearMatchingViews_one] using hcond_v1.2.1
  · intro s; fin_cases s
    · simpa only [W, Fin.zero_eta, collinearMatchingViews_zero] using hcond_v0.2.2
    · simpa only [W, Fin.mk_one, collinearMatchingViews_one] using hcond_v1.2.2
  · intro b _
    refine tendsto_const_nhds.congr fun k ↦ ?_
    rw [hW_eq k]
    exact (blockMatching_twoPath_and_fourCycle_eq_zero
      (fun s : Fin 2 ↦ if s = 0 then 1 else 0) (fun _ : Fin 2 ↦ k + 2) (b k)).1.symm
  · intro b _
    refine tendsto_const_nhds.congr fun k ↦ ?_
    rw [hW_eq k]
    exact (blockMatching_twoPath_and_fourCycle_eq_zero
      (fun s : Fin 2 ↦ if s = 0 then 1 else 0) (fun _ : Fin 2 ↦ k + 2) (b k)).2.1.symm
  · intro hTendsto
    have hport := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hTendsto.tendsto
      (isOpen_Ioo (a := (0 : ℝ)) (b := 3 / 4))
    have hzero (k : ℕ) :
        ((Equiv.Perm.uniformMeasure (Fin (N k))).map
          (matesTestStat (N k) (m k) (n k) (W k))) (Set.Ioo 0 (3 / 4)) = 0 := by
      rw [Measure.map_apply_of_aemeasurable (hTendsto.forall_aemeasurable k)
        isOpen_Ioo.measurableSet]
      have hemp : matesTestStat (N k) (m k) (n k) (W k) ⁻¹' Set.Ioo 0 (3 / 4) = ∅ :=
        Set.eq_empty_of_forall_notMem fun σ hσ ↦ by
          have hge := matesTestStat_collinearMatchingViews_ge_three_quarters
            (hm k) (hn k) (hmn k) σ
          linarith [hσ.2]
      rw [hemp, measure_empty]
    change ((chiSquaredMeasure (2 * ((2 : ℕ) : ℝ))).map id) (Set.Ioo 0 (3 / 4)) ≤
      atTop.liminf (fun k ↦
        ((Equiv.Perm.uniformMeasure (Fin (N k))).map
          (matesTestStat (N k) (m k) (n k) (W k))) (Set.Ioo 0 (3 / 4))) at hport
    simp only [Measure.map_id, hzero, liminf_const] at hport
    exact not_lt_of_ge hport chiSquaredMeasure_four_Ioo_pos

end CollinearCounterexample

/-! ### 3. Asymptotic Multi-View ($S = 2$) Non-Vacuity Witness (`disjointMatchingViews`) -/

section DisjointMultiViewWitness

/-- Disjoint two-view ($S = 2$) block-matching similarity graphs on `Fin N` at step $k$: view $0$
places $k + 1$ matched edges in blocks $0, \dots, k$, while view $1$ places $k + 1$ matched edges
in disjoint blocks $k + 2, \dots, 2k + 2$ (leaving blocks $k + 1$ and $2k + 3$ empty on
$N = 8(k + 2)$). -/
def disjointMatchingViews (N k : ℕ) (s : Fin 2) : Matrix (Fin N) (Fin N) ℝ :=
  if s = 0 then blockMatchingMatrix N 0 (k + 1)
  else blockMatchingMatrix N (k + 2) (2 * k + 3)

/-- Definitional unfolding of `disjointMatchingViews`. -/
theorem disjointMatchingViews_def (N k : ℕ) (s : Fin 2) :
    disjointMatchingViews N k s =
      if s = 0 then blockMatchingMatrix N 0 (k + 1)
      else blockMatchingMatrix N (k + 2) (2 * k + 3) := by
  unfold disjointMatchingViews; rfl

/-- View $0$ of `disjointMatchingViews`. -/
@[simp]
theorem disjointMatchingViews_zero (N k : ℕ) :
    disjointMatchingViews N k 0 = blockMatchingMatrix N 0 (k + 1) := by
  unfold disjointMatchingViews; rfl

/-- View $1$ of `disjointMatchingViews`. -/
@[simp]
theorem disjointMatchingViews_one (N k : ℕ) :
    disjointMatchingViews N k 1 = blockMatchingMatrix N (k + 2) (2 * k + 3) := by
  unfold disjointMatchingViews; rfl

private lemma corr_quad_ge_of_diag_eq {M : Matrix (Fin 2) (Fin 2) ℝ}
    (h00 : 0 < M 0 0) (hdiag : M 1 1 = M 0 0) (hsymm : M 1 0 = M 0 1)
    (hoff : |M 0 1| ≤ (1 / 2 : ℝ) * M 0 0) (x : Fin 2 → ℝ) :
    (1 / 4 : ℝ) * (x ⬝ᵥ x) ≤ x ⬝ᵥ (covToCorrMatrix M).mulVec x := by
  have h11 : 0 < M 1 1 := hdiag ▸ h00
  have hR00 : M 0 0 / (√(M 0 0) * √(M 0 0)) = 1 := by
    rw [Real.mul_self_sqrt h00.le, div_self h00.ne']
  have hR11 : M 1 1 / (√(M 1 1) * √(M 1 1)) = 1 := by
    rw [Real.mul_self_sqrt h11.le, div_self h11.ne']
  have hR01 : M 0 1 / (√(M 0 0) * √(M 1 1)) = M 0 1 / M 0 0 := by
    rw [hdiag, Real.mul_self_sqrt h00.le]
  have hR10 : M 1 0 / (√(M 1 1) * √(M 0 0)) = M 0 1 / M 0 0 := by
    rw [hsymm, hdiag, Real.mul_self_sqrt h00.le]
  set ρ : ℝ := M 0 1 / M 0 0
  have hρ_abs : |ρ| ≤ 1 / 2 := by
    rw [abs_div, abs_of_pos h00, div_le_iff₀ h00]; exact hoff
  obtain ⟨hρ_lo, hρ_hi⟩ := abs_le.mp hρ_abs
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, covToCorrMatrix_apply,
    hR00, hR11, hR01, hR10]
  have hid : x 0 * (1 * x 0 + ρ * x 1) + x 1 * (ρ * x 0 + 1 * x 1) -
      (1 / 4 : ℝ) * (x 0 * x 0 + x 1 * x 1) =
      (1 / 4 : ℝ) * ((x 0) ^ 2 + (x 1) ^ 2) +
        (1 / 4 : ℝ) * ((1 + 2 * ρ) * (x 0 + x 1) ^ 2 + (1 - 2 * ρ) * (x 0 - x 1) ^ 2) := by
    ring
  have h1_nn : 0 ≤ 1 + 2 * ρ := by linarith
  have h2_nn : 0 ≤ 1 - 2 * ρ := by linarith
  have hrhs_nn : 0 ≤ (1 / 4 : ℝ) * ((x 0) ^ 2 + (x 1) ^ 2) +
      (1 / 4 : ℝ) * ((1 + 2 * ρ) * (x 0 + x 1) ^ 2 + (1 - 2 * ρ) * (x 0 - x 1) ^ 2) := by
    positivity
  linarith

/-- **Asymptotic two-view ($S = 2$) non-vacuity witness**: on $m_k = n_k = 4(k + 2)$ and
$N_k = 8(k + 2)$, `disjointMatchingViews` simultaneously satisfies all sample-size, bounded-degree
sparse-graph ($\beta = 0, \gamma = 1 / 2, d_k = 1, w_k = 1, c_2 = 1 / 16$), positive-definiteness,
uniform view correlation ($c_{\mathrm{corr}} = 1 / 4$), sparse hub/square-count, and asymptotic
moment, hub, and four-cycle hypotheses under standard Lean axioms. -/
theorem disjointMatchingViews_satisfies_all_conditions
    (m n N : ℕ → ℕ)
    (hm : ∀ k, m k = 4 * (k + 2)) (hn : ∀ k, n k = 4 * (k + 2))
    (hmn : ∀ k, m k + n k = N k) :
    let W := fun k ↦ disjointMatchingViews (N k) k
    (Tendsto m atTop atTop ∧
      Tendsto n atTop atTop ∧
      Tendsto N atTop atTop ∧
      Tendsto (fun k ↦ (m k : ℝ) / (N k : ℝ)) atTop (𝓝 (1 / 2 : ℝ))) ∧
      (∀ k s, (W k s).IsSymm ∧ IsHollowMatrix (W k s) ∧
        (∀ i j, 0 ≤ W k s i j ∧ W k s i j ≤ 1) ∧
        (∀ i : Fin (N k), (#{j : Fin (N k) | W k s i j ≠ 0} : ℝ) ≤ 1) ∧
        (1 / 16 : ℝ) * (N k : ℝ) ≤ graphWeightSum2 (W k s) (W k s) ∧
        0 < graphCenteredWeight3 (W k s) (W k s)) ∧
      (∀ k, (multiViewCovW (N k) (m k) (n k) (W k)).PosDef ∧
        (multiViewCovDiff (N k) (m k) (n k) (W k)).PosDef ∧
        (multiViewCovMatrix (N k) (m k) (n k) (W k)).PosDef) ∧
      (∀ k (x : Fin 2 → ℝ),
        (1 / 4 : ℝ) * (x ⬝ᵥ x) ≤
          x ⬝ᵥ (covToCorrMatrix (multiViewCovW (N k) (m k) (n k) (W k))).mulVec x ∧
        (1 / 4 : ℝ) * (x ⬝ᵥ x) ≤
          x ⬝ᵥ (covToCorrMatrix (multiViewCovDiff (N k) (m k) (n k) (W k))).mulVec x) ∧
      ((∀ k s, graphMaxHubRatio (W k s) ≤ 4 * (N k : ℝ) ^ (-(1 / 2 : ℝ))) ∧
        (∀ b : ℕ → Fin 2 → ℝ, ∀ k,
          graphFourCycleCount (graphAggregatedMatrix (b k) (W k)) = 0)) ∧
      ((∀ s : Fin 2, ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ k,
          graphEdgeFourthMomentSum (W k s) ≤
            C₁ * (graphWeightSum2 (W k s) (W k s)) ^ 2 / (N k : ℝ)) ∧
        (∀ s : Fin 2, Tendsto (fun k ↦ graphLyapunovThirdMomentRatio (W k s)) atTop (𝓝 0)) ∧
        (∀ s : Fin 2, Tendsto (fun k ↦ graphMaxDegreeRatio (W k s)) atTop (𝓝 0)) ∧
        (∀ b : ℕ → Fin 2 → ℝ,
          (∀ s : Fin 2, ∃ C_b : ℝ, 0 < C_b ∧ ∀ k,
            |b k s| ≤ C_b / √(graphWeightSum2 (W k s) (W k s))) →
          Tendsto (fun k ↦ graphTwoPathHubSum (graphAggregatedMatrix (b k) (W k)) (W k))
            atTop (𝓝 0)) ∧
        (∀ b : ℕ → Fin 2 → ℝ,
          (∀ s : Fin 2, ∃ C_b : ℝ, 0 < C_b ∧ ∀ k,
            |b k s| ≤ C_b / √(graphWeightSum2 (W k s) (W k s))) →
          Tendsto (fun k ↦ graphFourCycleSum (graphAggregatedMatrix (b k) (W k)))
            atTop (𝓝 0))) := by
  intro W
  have hNk (k : ℕ) : N k = 8 * (k + 2) := by have := hm k; have := hn k; have := hmn k; omega
  have hcond_v0 := blockMatching_singleView_conditions (N := N) (lo := fun _ ↦ 0)
    (hi := fun k ↦ k + 1) (C_N := 16) (by decide) (fun _ ↦ by omega)
    (fun k ↦ by have := hNk k; omega) (fun _ ↦ by omega) (fun k ↦ by have := hNk k; omega)
  have hcond_v1 := blockMatching_singleView_conditions (N := N) (lo := fun k ↦ k + 2)
    (hi := fun k ↦ 2 * k + 3) (C_N := 16) (by decide) (fun _ ↦ by omega)
    (fun k ↦ by have := hNk k; omega) (fun _ ↦ by omega) (fun k ↦ by have := hNk k; omega)
  have hW_eq (k : ℕ) :
      W k = fun s : Fin 2 ↦
        blockMatchingMatrix (N k) (if s = 0 then 0 else k + 2)
          (if s = 0 then k + 1 else 2 * k + 3) := by
    ext s i j; fin_cases s <;> simp [W, Fin.zero_eta, Fin.mk_one]
  have hPos (k : ℕ) :
      (multiViewCovW (N k) (m k) (n k) (W k)).PosDef ∧
        (multiViewCovDiff (N k) (m k) (n k) (W k)).PosDef ∧
        (multiViewCovMatrix (N k) (m k) (n k) (W k)).PosDef := by
    have hP := posDef_two_blockMatching (N := N k) (m := m k) (n := n k)
      (lo₀ := 0) (hi₀ := k + 1) (lo₁ := k + 2) (hi₁ := 2 * k + 3) (b₀ := 0) (b₁ := k + 2)
      (hmn k) (by have := hm k; omega) (by have := hn k; omega)
      (by have := hNk k; omega) (by have := hNk k; omega)
      (by have := hNk k; omega) (by have := hNk k; omega)
      ⟨le_refl 0, by omega⟩ (by omega) ⟨le_refl (k + 2), by omega⟩
    have hw : (fun s : Fin 2 ↦ if s = 0 then blockMatchingMatrix (N k) 0 (k + 1)
        else blockMatchingMatrix (N k) (k + 2) (2 * k + 3)) = W k := by
      ext s i j; fin_cases s <;> simp [W, Fin.zero_eta, Fin.mk_one]
    rwa [hw] at hP
  refine ⟨balanced_sample_limits (by decide) hm hn hmn, ?_, hPos, ?_, ?_, ?_⟩
  · intro k s
    have hlo_hi (lo hi : ℕ) (hlo : lo < hi) (hhi : 4 * hi ≤ N k) (hr : hi - lo = k + 1) :
        let M := blockMatchingMatrix (N k) lo hi
        M.IsSymm ∧ IsHollowMatrix M ∧ (∀ i j, 0 ≤ M i j ∧ M i j ≤ 1) ∧
          (∀ i : Fin (N k), (#{j : Fin (N k) | M i j ≠ 0} : ℝ) ≤ 1) ∧
          (1 / 16 : ℝ) * (N k : ℝ) ≤ graphWeightSum2 M M ∧
          0 < graphCenteredWeight3 M M := by
      intro M
      refine ⟨isSymm_blockMatchingMatrix _ _ _, isHollowMatrix_blockMatchingMatrix _ _ _,
        fun i j ↦ ⟨blockMatchingMatrix_nonneg _ _ _ i j, blockMatchingMatrix_le_one _ _ _ i j⟩,
        fun i ↦ by exact_mod_cast card_support_blockMatchingMatrix_le_one hhi i, ?_, ?_⟩
      · rw [graphWeightSum2_blockMatchingMatrix (by omega), min_self, max_self, hr, hNk k]
        push_cast; linarith
      · have hhub := graphMaxHubRatio_blockMatchingMatrix_le hhi hlo
        have hr_pos : 0 < ((hi - lo : ℕ) : ℝ) := by rw [hr]; positivity
        exact hr_pos.trans_le hhub.1
    fin_cases s
    · simpa only [W, Fin.zero_eta, disjointMatchingViews_zero] using
        hlo_hi 0 (k + 1) (by omega) (by have := hNk k; omega) (by omega)
    · simpa only [W, Fin.mk_one, disjointMatchingViews_one] using
        hlo_hi (k + 2) (2 * k + 3) (by omega) (by have := hNk k; omega) (by omega)
  · intro k x
    let r : ℕ := k + 1
    have hNk_eq : N k = 8 * (k + 2) := hNk k
    have hr0 : (k + 1 - 0 : ℕ) = r := by omega
    have hr1 : (2 * k + 3 - (k + 2) : ℕ) = r := by omega
    have hr01 : (min (k + 1) (2 * k + 3) - max 0 (k + 2) : ℕ) = 0 := by omega
    have hPosk := hPos k
    refine ⟨?_, ?_⟩
    · let M := multiViewCovW (N k) (m k) (n k) (W k)
      have h00_pos : 0 < M 0 0 := hPosk.1.diag_pos
      have hsymm : M 1 0 = M 0 1 := by
        simp only [M, multiViewCovW_apply]; exact graphCovWW_comm _ _ _ _ _
      have h00 := graphDoubleCenteredInner_blockMatchingMatrix (N := N k)
        (lo₁ := 0) (hi₁ := k + 1) (lo₂ := 0) (hi₂ := k + 1)
        (by omega) (by omega) (by omega)
      have h11 := graphDoubleCenteredInner_blockMatchingMatrix (N := N k)
        (lo₁ := k + 2) (hi₁ := 2 * k + 3) (lo₂ := k + 2) (hi₂ := 2 * k + 3)
        (by omega) (by omega) (by omega)
      have h01 := graphDoubleCenteredInner_blockMatchingMatrix (N := N k)
        (lo₁ := 0) (hi₁ := k + 1) (lo₂ := k + 2) (hi₂ := 2 * k + 3)
        (by omega) (by omega) (by omega)
      have hdiag : M 1 1 = M 0 0 := by
        dsimp only [M, W]
        rw [multiViewCovW_apply, multiViewCovW_apply, disjointMatchingViews_zero,
          disjointMatchingViews_one, graphCovWW_def, graphCovWW_def, h00, h11, min_self,
          max_self, min_self, max_self, hr0, hr1]
      have hoff : |M 0 1| ≤ (1 / 2 : ℝ) * M 0 0 := by
        dsimp only [M, W]
        rw [multiViewCovW_apply, multiViewCovW_apply, disjointMatchingViews_zero,
          disjointMatchingViews_one, graphCovWW_def, graphCovWW_def, h00, h01, min_self,
          max_self, hr0, hr1, hr01, Nat.cast_zero, mul_zero, zero_add]
        have hN16 : (16 : ℝ) ≤ (N k : ℝ) := by exact_mod_cast (show 16 ≤ N k by omega)
        have hc_nn : 0 ≤ 2 * (m k : ℝ) * (n k : ℝ) * ((m k : ℝ) - 1) * ((n k : ℝ) - 1) /
            ((N k : ℝ) * ((N k : ℝ) - 1) * ((N k : ℝ) - 2) * ((N k : ℝ) - 3)) := by
          have : (4 : ℝ) ≤ (m k : ℝ) := by exact_mod_cast (show 4 ≤ m k by have := hm k; omega)
          have : (4 : ℝ) ≤ (n k : ℝ) := by exact_mod_cast (show 4 ≤ n k by have := hn k; omega)
          have : 0 < (m k : ℝ) - 1 := by linarith
          have : 0 < (n k : ℝ) - 1 := by linarith
          have : 0 < (N k : ℝ) - 1 := by linarith
          have : 0 < (N k : ℝ) - 2 := by linarith
          have : 0 < (N k : ℝ) - 3 := by linarith
          positivity
        have hN_pos1 : 0 < (N k : ℝ) - 1 := by linarith
        have hN_pos2 : 0 < (N k : ℝ) - 2 := by linarith
        have h01_nn : 0 ≤ 4 / (((N k : ℝ) - 1) * ((N k : ℝ) - 2)) * (r : ℝ) * (r : ℝ) := by
          positivity
        rw [abs_of_nonneg (mul_nonneg hc_nn h01_nn)]
        have hr_le : 8 * (r : ℝ) ≤ (N k : ℝ) := by exact_mod_cast (show 8 * r ≤ N k by omega)
        have hinner_le : 4 / (((N k : ℝ) - 1) * ((N k : ℝ) - 2)) * (r : ℝ) * (r : ℝ) ≤
            (1 / 2 : ℝ) * (2 * ((N k : ℝ) - 4) / ((N k : ℝ) - 2) * (r : ℝ) +
              4 / (((N k : ℝ) - 1) * ((N k : ℝ) - 2)) * (r : ℝ) * (r : ℝ)) := by
          have hdiv : (2 * (r : ℝ) * (r : ℝ)) / (((N k : ℝ) - 1) * ((N k : ℝ) - 2)) ≤
              (((N k : ℝ) - 4) * (r : ℝ)) / ((N k : ℝ) - 2) := by
            rw [div_le_div_iff₀ (mul_pos hN_pos1 hN_pos2) hN_pos2]
            have hquad_le : 2 * (r : ℝ) ≤ ((N k : ℝ) - 4) * ((N k : ℝ) - 1) := by
              nlinarith [Nat.cast_nonneg (α := ℝ) r]
            have hmul := mul_le_mul_of_nonneg_right hquad_le
              (mul_nonneg (Nat.cast_nonneg (α := ℝ) r) hN_pos2.le)
            linarith [show 2 * (r : ℝ) * ((r : ℝ) * ((N k : ℝ) - 2)) =
                2 * (r : ℝ) * (r : ℝ) * ((N k : ℝ) - 2) by ring,
              show ((N k : ℝ) - 4) * ((N k : ℝ) - 1) * ((r : ℝ) * ((N k : ℝ) - 2)) =
                ((N k : ℝ) - 4) * (r : ℝ) * (((N k : ℝ) - 1) * ((N k : ℝ) - 2)) by ring]
          have hdiff : 0 ≤ (1 / 2 : ℝ) * (2 * ((N k : ℝ) - 4) / ((N k : ℝ) - 2) * (r : ℝ) +
              4 / (((N k : ℝ) - 1) * ((N k : ℝ) - 2)) * (r : ℝ) * (r : ℝ)) -
              4 / (((N k : ℝ) - 1) * ((N k : ℝ) - 2)) * (r : ℝ) * (r : ℝ) := by
            have heq : (1 / 2 : ℝ) * (2 * ((N k : ℝ) - 4) / ((N k : ℝ) - 2) * (r : ℝ) +
                4 / (((N k : ℝ) - 1) * ((N k : ℝ) - 2)) * (r : ℝ) * (r : ℝ)) -
                4 / (((N k : ℝ) - 1) * ((N k : ℝ) - 2)) * (r : ℝ) * (r : ℝ) =
                (((N k : ℝ) - 4) * (r : ℝ)) / ((N k : ℝ) - 2) -
                  (2 * (r : ℝ) * (r : ℝ)) / (((N k : ℝ) - 1) * ((N k : ℝ) - 2)) := by ring
            rw [heq]; linarith
          linarith
        exact (mul_le_mul_of_nonneg_left hinner_le hc_nn).trans_eq (by ring)
      exact corr_quad_ge_of_diag_eq h00_pos hdiag hsymm hoff x
    · let M := multiViewCovDiff (N k) (m k) (n k) (W k)
      have h00_pos : 0 < M 0 0 := hPosk.2.1.diag_pos
      have hsymm : M 1 0 = M 0 1 := by
        simp only [M, multiViewCovDiff_apply]; exact graphCovDiff_comm _ _ _ _ _
      have h00 := graphCenteredWeight3_blockMatchingMatrix (N := N k)
        (lo₁ := 0) (hi₁ := k + 1) (lo₂ := 0) (hi₂ := k + 1) (by omega) (by omega)
      have h11 := graphCenteredWeight3_blockMatchingMatrix (N := N k)
        (lo₁ := k + 2) (hi₁ := 2 * k + 3) (lo₂ := k + 2) (hi₂ := 2 * k + 3)
        (by omega) (by omega)
      have h01 := graphCenteredWeight3_blockMatchingMatrix (N := N k)
        (lo₁ := 0) (hi₁ := k + 1) (lo₂ := k + 2) (hi₂ := 2 * k + 3) (by omega) (by omega)
      have hdiag : M 1 1 = M 0 0 := by
        dsimp only [M, W]
        rw [multiViewCovDiff_apply, multiViewCovDiff_apply, disjointMatchingViews_zero,
          disjointMatchingViews_one, graphCovDiff_def, graphCovDiff_def, h00, h11, min_self,
          max_self, min_self, max_self, hr0, hr1]
      have hoff : |M 0 1| ≤ (1 / 2 : ℝ) * M 0 0 := by
        dsimp only [M, W]
        rw [multiViewCovDiff_apply, multiViewCovDiff_apply, disjointMatchingViews_zero,
          disjointMatchingViews_one, graphCovDiff_def, graphCovDiff_def, h00, h01, min_self,
          max_self, hr0, hr1, hr01, Nat.cast_zero, mul_zero, zero_sub, mul_neg, abs_neg]
        have hd_nn : 0 ≤ 4 * (m k : ℝ) * (n k : ℝ) / ((N k : ℝ) * ((N k : ℝ) - 1)) := by
          have : (16 : ℝ) ≤ (N k : ℝ) := by exact_mod_cast (show 16 ≤ N k by omega)
          have : 0 < (N k : ℝ) - 1 := by linarith
          positivity
        have hN_pos : 0 < (N k : ℝ) := Nat.cast_pos.mpr (by omega)
        let u : ℝ := (r : ℝ) * (r : ℝ) / (N k : ℝ)
        have hu_nn : 0 ≤ u := by positivity
        have hrew : 4 * (r : ℝ) * (r : ℝ) / (N k : ℝ) = 4 * u := by dsimp [u]; ring
        rw [hrew, abs_of_nonneg (by positivity)]
        have hr_le : 8 * (r : ℝ) ≤ (N k : ℝ) := by exact_mod_cast (show 8 * r ≤ N k by omega)
        have hu_le : 6 * u ≤ (r : ℝ) := by
          have h1 : 6 * ((r : ℝ) * (r : ℝ)) / (N k : ℝ) ≤ (r : ℝ) := by
            rw [div_le_iff₀ hN_pos]; nlinarith [Nat.cast_nonneg (α := ℝ) r]
          have h2 : 6 * u = 6 * ((r : ℝ) * (r : ℝ)) / (N k : ℝ) := by dsimp [u]; ring
          linarith
        have hfrac : 4 * u ≤ (1 / 2 : ℝ) * (2 * (r : ℝ) - 4 * u) := by linarith
        exact (mul_le_mul_of_nonneg_left hfrac hd_nn).trans_eq (by ring)
      exact corr_quad_ge_of_diag_eq h00_pos hdiag hsymm hoff x
  · refine ⟨fun k s ↦ ?_, fun b k ↦ ?_⟩
    · have hub_le (lo hi : ℕ) (hlo : lo < hi) (hhi : 4 * hi ≤ N k) (hr : hi - lo = k + 1) :
          graphMaxHubRatio (blockMatchingMatrix (N k) lo hi) ≤
            4 * (N k : ℝ) ^ (-(1 / 2 : ℝ)) := by
        have hhub := (graphMaxHubRatio_blockMatchingMatrix_le hhi hlo).2
        rw [hr] at hhub
        have hN_le : (N k : ℝ) ≤ 16 * ((k + 1 : ℕ) : ℝ) := by
          exact_mod_cast (show N k ≤ 16 * (k + 1) by have := hNk k; omega)
        have hN_pos : 0 < (N k : ℝ) := Nat.cast_pos.mpr (by have := hNk k; omega)
        have hsqrt_le : √(N k : ℝ) ≤ 4 * √((k + 1 : ℕ) : ℝ) := by
          have h16 : √(16 * ((k + 1 : ℕ) : ℝ)) = 4 * √((k + 1 : ℕ) : ℝ) := by
            rw [Real.sqrt_mul (by norm_num), (show (16 : ℝ) = 4 ^ 2 by norm_num),
              Real.sqrt_sq (by norm_num)]
          exact h16 ▸ Real.sqrt_le_sqrt hN_le
        have hrpow : (N k : ℝ) ^ (-(1 / 2 : ℝ)) = 1 / √(N k : ℝ) := by
          rw [Real.rpow_neg hN_pos.le, ← Real.sqrt_eq_rpow, one_div]
        rw [hrpow]
        refine hhub.trans ?_
        rw [mul_one_div, div_le_div_iff₀ (Real.sqrt_pos.mpr (by positivity))
          (Real.sqrt_pos.mpr hN_pos)]
        linarith
      fin_cases s
      · simpa only [W, Fin.zero_eta, disjointMatchingViews_zero] using
          hub_le 0 (k + 1) (by omega) (by have := hNk k; omega) (by omega)
      · simpa only [W, Fin.mk_one, disjointMatchingViews_one] using
          hub_le (k + 2) (2 * k + 3) (by omega) (by have := hNk k; omega) (by omega)
    · rw [hW_eq k]
      exact (blockMatching_twoPath_and_fourCycle_eq_zero
        (fun s : Fin 2 ↦ if s = 0 then 0 else k + 2)
        (fun s : Fin 2 ↦ if s = 0 then k + 1 else 2 * k + 3) (b k)).2.2
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro s; fin_cases s
      · simpa only [W, Fin.zero_eta, disjointMatchingViews_zero] using hcond_v0.1
      · simpa only [W, Fin.mk_one, disjointMatchingViews_one] using hcond_v1.1
    · intro s; fin_cases s
      · simpa only [W, Fin.zero_eta, disjointMatchingViews_zero] using hcond_v0.2.1
      · simpa only [W, Fin.mk_one, disjointMatchingViews_one] using hcond_v1.2.1
    · intro s; fin_cases s
      · simpa only [W, Fin.zero_eta, disjointMatchingViews_zero] using hcond_v0.2.2
      · simpa only [W, Fin.mk_one, disjointMatchingViews_one] using hcond_v1.2.2
    · intro b _
      refine tendsto_const_nhds.congr fun k ↦ ?_
      rw [hW_eq k]
      exact (blockMatching_twoPath_and_fourCycle_eq_zero
        (fun s : Fin 2 ↦ if s = 0 then 0 else k + 2)
        (fun s : Fin 2 ↦ if s = 0 then k + 1 else 2 * k + 3) (b k)).1.symm
    · intro b _
      refine tendsto_const_nhds.congr fun k ↦ ?_
      rw [hW_eq k]
      exact (blockMatching_twoPath_and_fourCycle_eq_zero
        (fun s : Fin 2 ↦ if s = 0 then 0 else k + 2)
        (fun s : Fin 2 ↦ if s = 0 then k + 1 else 2 * k + 3) (b k)).2.1.symm

end DisjointMultiViewWitness

end Papers.arxiv_2412_16684

end
