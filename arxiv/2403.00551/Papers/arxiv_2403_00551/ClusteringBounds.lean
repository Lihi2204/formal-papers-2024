module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Natalia Markovich, Maksim Ryzhov, Marijus
   Vaičiulis, "Inferences for Random Graphs Evolved by Clustering Attachment", arXiv:2403.00551
   (v1), https://arxiv.org/abs/2403.00551. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2403_00551.GraphEvolution

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Fin.VecNotation
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Single-Step and Asymptotic Bounds for Mean Clustering Coefficients (`arXiv:2403.00551v1`)

Formalization of Section 3.2 and Appendix A.3 of Markovich, Ryzhov, and Vaičiulis
(`arXiv:2403.00551v1`), establishing exact single-step increment identities, sharp case-by-case
increment bounds, Proposition 1, Remark 1 (general $m_0 \ge 1$ bounds, harmonic and logarithmic
multi-step bounds, and vanishing increments), Remark 2 (non-monotonicity of $\overline{C}_t$),
and Examples 1 and 2 ($C_4$ and $C_4$ with a chord).

## Main declarations

- `Papers.arxiv_2403_00551.localClusteringCoeff_sub_appendNode`,
  `Papers.arxiv_2403_00551.localClusteringCoeff_sub_appendNode_pair`:
  single-step mean clustering increment identity.
- `Papers.arxiv_2403_00551.localClusteringCoeff_sub_appendNode_pair_not_adj_deg_le_one`,
  `Papers.arxiv_2403_00551.localClusteringCoeff_sub_appendNode_pair_not_adj_deg_ge_two_le_one`,
  `Papers.arxiv_2403_00551.localClusteringCoeff_sub_appendNode_pair_not_adj_deg_ge_two`,
  `Papers.arxiv_2403_00551.localClusteringCoeff_sub_appendNode_pair_adj_deg_eq_one`,
  `Papers.arxiv_2403_00551.localClusteringCoeff_sub_appendNode_pair_adj_deg_ge_two_eq_one`,
  `Papers.arxiv_2403_00551.localClusteringCoeff_sub_appendNode_pair_adj_deg_ge_two`,
  `Papers.arxiv_2403_00551.localClusteringCoeff_sub_appendNode_pair_bounds`:
  all six sub-cases of Appendix A.3 and combined single-step bounds for $m_0 = 2$.
- `Papers.arxiv_2403_00551.prop1_clusteringIncrementBounds`:
  Proposition 1 (`\label{Prop1}`, Eq. `\label{ineqa-01}`).
- `Papers.arxiv_2403_00551.remark1_generalM0Bounds`,
  `Papers.arxiv_2403_00551.shiftedHarmonic`,
  `Papers.arxiv_2403_00551.remark1_shiftedHarmonicBound`,
  `Papers.arxiv_2403_00551.remark1_harmonicBound`,
  `Papers.arxiv_2403_00551.log_sub_one_le_shiftedHarmonic`,
  `Papers.arxiv_2403_00551.shiftedHarmonic_le_one_add_log`,
  `Papers.arxiv_2403_00551.remark1_logBound`,
  `Papers.arxiv_2403_00551.remark1_tendsto_zero`:
  Remark 1(1)–(4) bounds and convergence of increments to zero.
- `Papers.arxiv_2403_00551.remark2_not_monotone`:
  Remark 2 non-monotonicity witness.
- `Papers.arxiv_2403_00551.example1Graph`,
  `Papers.arxiv_2403_00551.example1Attach`,
  `Papers.arxiv_2403_00551.example1Seq`,
  `Papers.arxiv_2403_00551.nodeTriangleCount_example1Seq`,
  `Papers.arxiv_2403_00551.vertexClusteringCoeff_example1Seq`,
  `Papers.arxiv_2403_00551.localClusteringCoeff_example1Seq`:
  Example 1 on $C_4$.
- `Papers.arxiv_2403_00551.example2Graph`,
  `Papers.arxiv_2403_00551.example2Seq`,
  `Papers.arxiv_2403_00551.vertexClusteringCoeff_example2Seq_one`,
  `Papers.arxiv_2403_00551.vertexClusteringCoeff_example2Seq_three`,
  `Papers.arxiv_2403_00551.vertexClusteringCoeff_example2Seq_zero`,
  `Papers.arxiv_2403_00551.vertexClusteringCoeff_example2Seq_two`,
  `Papers.arxiv_2403_00551.vertexClusteringCoeff_example2Seq_of_ge_four`,
  `Papers.arxiv_2403_00551.localClusteringCoeff_example2Seq`,
  `Papers.arxiv_2403_00551.tendsto_localClusteringCoeff_example2Seq`,
  `Papers.arxiv_2403_00551.appendixA3_strictPos_counterexample`,
  `Papers.arxiv_2403_00551.remark1_part3_counterexample`:
  Example 2 on $C_4$ with diagonal, converging to $1$, and counterexamples
  to the strict lower bound in Eq. `\label{s03}` and the unshifted index range in Remark 1(3).

## Source correspondence

- `subsec3.2ANOR.tex` (`arXiv:2403.00551v1`):
  - Example 1, Example 2, Proposition 1 (`\label{Prop1}`,
    Eq. `\label{ineqa-01}`), Remark 1(1)–(4), and Remark 2.
- `appendix.tex` (`arXiv:2403.00551v1`, Section `\label{A.3}`):
  - Increment identity Eq. `\label{sa0}` and sub-case bounds Eqs. `\label{s00}`, `\label{s06}`.

## Formalization Notes

- In `appendix.tex` (`arXiv:2403.00551v1`), Eqs. `\label{s00}`, and
  `\label{s03}` write the strict lower bound $0 < \overline{C}_t - \overline{C}_{t+1}$ using
  $\overline{C}_t \ge 0$. When $\overline{C}_t = 0$ (for example, on the triangle-free initial
  graph $C_4$ of Example 1, where $\overline{C}_t = \overline{C}_{t+1} = 0$), the difference equals
  $0$. The formalization proves the sharp non-strict lower bound
  $0 \le \overline{C}_t - \overline{C}_{t+1}$ (`appendixA3_strictPos_counterexample`).
- In `subsec3.2ANOR.tex` (`arXiv:2403.00551v1`), Remark 1(3) states
  $|\overline{C}_{t'} - \overline{C}_t| \le 3 (H(t') - H(t))$ with
  $H(t) = \sum_{s=1}^{t-1} 1/s$ for $0 \le t < t'$. At $t = 0, t' = 1$, $H(1) - H(0) = 0$ whereas
  $|\overline{C}_1 - \overline{C}_0| = \frac{1}{6}$ on $K_3$ (`remark1_part3_counterexample`), and
  at $t = 1$, the denominator $t - 1 = 0$ in $\ln(\mathrm{e}(t' - 1)/(t - 1))$ vanishes. For
  $0 \le t \le t'$ the shifted bound $3 (H(t' + 1) - H(t + 1))$ holds, while $3 (H(t') - H(t))$
  holds for $1 \le t < t'$ and the logarithmic bound holds for $2 \le t < t'$.
-/

@[expose] public section

open Filter Finset SimpleGraph
open scoped Topology

namespace Papers.arxiv_2403_00551

section SingleStepIdentity

private lemma sum_vertexClusteringCoeff_eq_card_mul {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] :
    ∑ v : Fin n, G.vertexClusteringCoeff v = (n : ℝ) * G.localClusteringCoeff := by
  rw [G.localClusteringCoeff_def, Fintype.card_fin]
  by_cases hn : n = 0
  · subst hn
    simp
  · have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    rw [mul_div_cancel₀ _ hn0]

/-- Single-step mean clustering increment identity in general attachment-set `W` form under
`appendNode G W`. -/
theorem localClusteringCoeff_sub_appendNode {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (W : Finset (Fin n)) :
    G.localClusteringCoeff - (appendNode G W).localClusteringCoeff =
      -((∑ v ∈ W,
          ((appendNode G W).vertexClusteringCoeff v.castSucc - G.vertexClusteringCoeff v)) +
        (appendNode G W).vertexClusteringCoeff (Fin.last n)) / ((n + 1 : ℕ) : ℝ) +
      (1 / ((n + 1 : ℕ) : ℝ)) * G.localClusteringCoeff := by
  let G' := appendNode G W
  have hsumG : ∑ v : Fin n, G.vertexClusteringCoeff v = (n : ℝ) * G.localClusteringCoeff :=
    sum_vertexClusteringCoeff_eq_card_mul G
  have hsumG' : ∑ x : Fin (n + 1), G'.vertexClusteringCoeff x =
      ((n + 1 : ℕ) : ℝ) * G'.localClusteringCoeff :=
    sum_vertexClusteringCoeff_eq_card_mul G'
  have hdiff : ∑ v : Fin n, (G'.vertexClusteringCoeff v.castSucc - G.vertexClusteringCoeff v) =
      ∑ v ∈ W, (G'.vertexClusteringCoeff v.castSucc - G.vertexClusteringCoeff v) := by
    refine (Finset.sum_subset (Finset.subset_univ W) fun v _ hv ↦ ?_).symm
    rw [vertexClusteringCoeff_appendNode_castSucc_of_notMem G W hv, sub_self]
  rw [Finset.sum_sub_distrib, hsumG] at hdiff
  have hcast : ∑ v : Fin n, G'.vertexClusteringCoeff v.castSucc =
      (n : ℝ) * G.localClusteringCoeff +
        ∑ v ∈ W, (G'.vertexClusteringCoeff v.castSucc - G.vertexClusteringCoeff v) := by
    linarith
  rw [Fin.sum_univ_castSucc, hcast] at hsumG'
  have hn1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hcast_n1 : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
  have hG' : G'.localClusteringCoeff =
      ((n : ℝ) * G.localClusteringCoeff +
        (∑ v ∈ W, (G'.vertexClusteringCoeff v.castSucc - G.vertexClusteringCoeff v)) +
        G'.vertexClusteringCoeff (Fin.last n)) / ((n + 1 : ℕ) : ℝ) := by
    rw [eq_div_iff hn1, mul_comm, ← hsumG']
  change G.localClusteringCoeff - G'.localClusteringCoeff = _
  rw [hG', hcast_n1]
  field_simp
  ring

/-- Single-step mean clustering increment identity when attaching a new node to a pair `{j₁, j₂}`
of distinct existing nodes. -/
theorem localClusteringCoeff_sub_appendNode_pair {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] {j₁ j₂ : Fin n} (hne : j₁ ≠ j₂) :
    G.localClusteringCoeff - (appendNode G {j₁, j₂}).localClusteringCoeff =
      -(((appendNode G {j₁, j₂}).vertexClusteringCoeff j₁.castSucc -
          G.vertexClusteringCoeff j₁) +
        ((appendNode G {j₁, j₂}).vertexClusteringCoeff j₂.castSucc -
          G.vertexClusteringCoeff j₂) +
        (appendNode G {j₁, j₂}).vertexClusteringCoeff (Fin.last n)) / ((n + 1 : ℕ) : ℝ) +
      (1 / ((n + 1 : ℕ) : ℝ)) * G.localClusteringCoeff := by
  rw [localClusteringCoeff_sub_appendNode G {j₁, j₂}, Finset.sum_pair hne]

end SingleStepIdentity

section AppendixA3Bounds

private lemma vertexClusteringCoeff_sub_not_adj_deg_le_one {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] {j₁ j₂ : Fin n} (hne : j₁ ≠ j₂) (hadj : ¬ G.Adj j₁ j₂)
    (hdeg : G.degree j₁ ≤ 1) :
    (appendNode G {j₁, j₂}).vertexClusteringCoeff j₁.castSucc - G.vertexClusteringCoeff j₁ = 0 := by
  rw [vertexClusteringCoeff_appendNode_pair_not_adj G hne hadj,
    G.vertexClusteringCoeff_eq_zero_of_degree_le_one hdeg]
  simp [hdeg]

private lemma vertexClusteringCoeff_sub_not_adj_deg_ge_two {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] {j₁ j₂ : Fin n} (hne : j₁ ≠ j₂) (hadj : ¬ G.Adj j₁ j₂)
    (hdeg : 2 ≤ G.degree j₁) :
    -(2 / 3 : ℝ) ≤
        (appendNode G {j₁, j₂}).vertexClusteringCoeff j₁.castSucc -
          G.vertexClusteringCoeff j₁ ∧
      (appendNode G {j₁, j₂}).vertexClusteringCoeff j₁.castSucc -
          G.vertexClusteringCoeff j₁ ≤ 0 := by
  rw [vertexClusteringCoeff_appendNode_pair_not_adj G hne hadj]
  have hnot : ¬ (G.degree j₁ ≤ 1) := by omega
  simp only [hnot, ↓reduceIte]
  set c := G.vertexClusteringCoeff j₁
  have hc0 : 0 ≤ c := G.vertexClusteringCoeff_nonneg j₁
  have hc1 : c ≤ 1 := G.vertexClusteringCoeff_le_one j₁
  have hk2 : (2 : ℝ) ≤ G.degree j₁ := by exact_mod_cast hdeg
  have hk_add : (0 : ℝ) < (G.degree j₁ : ℝ) + 1 := by linarith
  have hdiff : (((G.degree j₁ : ℝ) - 1) / ((G.degree j₁ : ℝ) + 1)) * c - c =
      -(2 * c / ((G.degree j₁ : ℝ) + 1)) := by
    field_simp
    ring
  rw [hdiff]
  have hle1 : 2 * c / ((G.degree j₁ : ℝ) + 1) ≤ (2 / 3 : ℝ) := by
    have hnum : 2 * c ≤ 2 := by linarith
    have hden : (3 : ℝ) ≤ (G.degree j₁ : ℝ) + 1 := by linarith
    have h1 : 2 * c / ((G.degree j₁ : ℝ) + 1) ≤ 2 / ((G.degree j₁ : ℝ) + 1) :=
      div_le_div_of_nonneg_right hnum hk_add.le
    have h2 : (2 : ℝ) / ((G.degree j₁ : ℝ) + 1) ≤ 2 / 3 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) hden
    linarith
  have hge0 : 0 ≤ 2 * c / ((G.degree j₁ : ℝ) + 1) := by positivity
  constructor <;> linarith

private lemma vertexClusteringCoeff_sub_adj_deg_eq_one {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] {j₁ j₂ : Fin n} (hne : j₁ ≠ j₂) (hadj : G.Adj j₁ j₂)
    (hdeg : G.degree j₁ = 1) :
    (appendNode G {j₁, j₂}).vertexClusteringCoeff j₁.castSucc - G.vertexClusteringCoeff j₁ = 1 := by
  rw [vertexClusteringCoeff_appendNode_pair_adj G hne hadj,
    G.vertexClusteringCoeff_eq_zero_of_degree_le_one (by omega : G.degree j₁ ≤ 1)]
  simp [hdeg]

private lemma vertexClusteringCoeff_sub_adj_deg_ge_two {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] {j₁ j₂ : Fin n} (hne : j₁ ≠ j₂) (hadj : G.Adj j₁ j₂)
    (hdeg : 2 ≤ G.degree j₁) :
    -(2 / 3 : ℝ) ≤
        (appendNode G {j₁, j₂}).vertexClusteringCoeff j₁.castSucc - G.vertexClusteringCoeff j₁ ∧
      (appendNode G {j₁, j₂}).vertexClusteringCoeff j₁.castSucc - G.vertexClusteringCoeff j₁ ≤
        (1 / 3 : ℝ) := by
  rw [vertexClusteringCoeff_appendNode_pair_adj G hne hadj]
  have hnot : G.degree j₁ ≠ 1 := by omega
  simp only [hnot, ↓reduceIte]
  set c := G.vertexClusteringCoeff j₁
  have hc0 : 0 ≤ c := G.vertexClusteringCoeff_nonneg j₁
  have hc1 : c ≤ 1 := G.vertexClusteringCoeff_le_one j₁
  have hk2 : (2 : ℝ) ≤ G.degree j₁ := by exact_mod_cast hdeg
  have hk0 : (0 : ℝ) < G.degree j₁ := by linarith
  have hk_add : (0 : ℝ) < (G.degree j₁ : ℝ) + 1 := by linarith
  have hdiff : (((G.degree j₁ : ℝ) - 1) / ((G.degree j₁ : ℝ) + 1)) * c +
      2 / ((G.degree j₁ : ℝ) * ((G.degree j₁ : ℝ) + 1)) - c =
      (2 / ((G.degree j₁ : ℝ) + 1)) * (1 / (G.degree j₁ : ℝ) - c) := by
    field_simp
    ring
  rw [hdiff]
  constructor
  · have h1 : -1 ≤ 1 / (G.degree j₁ : ℝ) - c := by
      have hpos : 0 < 1 / (G.degree j₁ : ℝ) := by positivity
      linarith
    have h2 : (2 / ((G.degree j₁ : ℝ) + 1)) * (-1 : ℝ) ≤
        (2 / ((G.degree j₁ : ℝ) + 1)) * (1 / (G.degree j₁ : ℝ) - c) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    have h3 : (2 : ℝ) / ((G.degree j₁ : ℝ) + 1) ≤ 2 / 3 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
    linarith
  · have h1 : 1 / (G.degree j₁ : ℝ) - c ≤ 1 / (G.degree j₁ : ℝ) := by linarith
    have h2 : (2 / ((G.degree j₁ : ℝ) + 1)) * (1 / (G.degree j₁ : ℝ) - c) ≤
        (2 / ((G.degree j₁ : ℝ) + 1)) * (1 / (G.degree j₁ : ℝ)) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    have h3 : (2 / ((G.degree j₁ : ℝ) + 1)) * (1 / (G.degree j₁ : ℝ)) =
        2 / ((G.degree j₁ : ℝ) * ((G.degree j₁ : ℝ) + 1)) := by
      field_simp
    have hden : (6 : ℝ) ≤ (G.degree j₁ : ℝ) * ((G.degree j₁ : ℝ) + 1) := by nlinarith
    have h4 : 2 / ((G.degree j₁ : ℝ) * ((G.degree j₁ : ℝ) + 1)) ≤ (2 / 6 : ℝ) :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) hden
    linarith

private lemma pair_increment_bounds_of_num {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] {j₁ j₂ : Fin n} (hne : j₁ ≠ j₂) {a b : ℝ}
    (ha : a ≤ -(((appendNode G {j₁, j₂}).vertexClusteringCoeff j₁.castSucc -
        G.vertexClusteringCoeff j₁) +
      ((appendNode G {j₁, j₂}).vertexClusteringCoeff j₂.castSucc -
        G.vertexClusteringCoeff j₂) +
      (appendNode G {j₁, j₂}).vertexClusteringCoeff (Fin.last n)) + G.localClusteringCoeff)
    (hb : -(((appendNode G {j₁, j₂}).vertexClusteringCoeff j₁.castSucc -
        G.vertexClusteringCoeff j₁) +
      ((appendNode G {j₁, j₂}).vertexClusteringCoeff j₂.castSucc -
        G.vertexClusteringCoeff j₂) +
      (appendNode G {j₁, j₂}).vertexClusteringCoeff (Fin.last n)) + G.localClusteringCoeff ≤ b) :
    a / ((n + 1 : ℕ) : ℝ) ≤
        G.localClusteringCoeff - (appendNode G {j₁, j₂}).localClusteringCoeff ∧
      G.localClusteringCoeff - (appendNode G {j₁, j₂}).localClusteringCoeff ≤
        b / ((n + 1 : ℕ) : ℝ) := by
  rw [localClusteringCoeff_sub_appendNode_pair G hne]
  have hn1 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  have heq : -(((appendNode G {j₁, j₂}).vertexClusteringCoeff j₁.castSucc -
        G.vertexClusteringCoeff j₁) +
      ((appendNode G {j₁, j₂}).vertexClusteringCoeff j₂.castSucc -
        G.vertexClusteringCoeff j₂) +
      (appendNode G {j₁, j₂}).vertexClusteringCoeff (Fin.last n)) / ((n + 1 : ℕ) : ℝ) +
      (1 / ((n + 1 : ℕ) : ℝ)) * G.localClusteringCoeff =
      (-(((appendNode G {j₁, j₂}).vertexClusteringCoeff j₁.castSucc -
        G.vertexClusteringCoeff j₁) +
      ((appendNode G {j₁, j₂}).vertexClusteringCoeff j₂.castSucc -
        G.vertexClusteringCoeff j₂) +
      (appendNode G {j₁, j₂}).vertexClusteringCoeff (Fin.last n)) +
      G.localClusteringCoeff) / ((n + 1 : ℕ) : ℝ) := by
    ring
  rw [heq]
  exact ⟨div_le_div_of_nonneg_right ha hn1.le, div_le_div_of_nonneg_right hb hn1.le⟩

/-- Single-step decrement bounds when `¬ G.Adj j₁ j₂` and both `j₁, j₂` have degree `≤ 1`:
`0 ≤ C_t - C_{t+1} ≤ 1 / (n + 1)`. -/
theorem localClusteringCoeff_sub_appendNode_pair_not_adj_deg_le_one {n : ℕ}
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] {j₁ j₂ : Fin n} (hne : j₁ ≠ j₂)
    (hadj : ¬ G.Adj j₁ j₂) (hdeg₁ : G.degree j₁ ≤ 1) (hdeg₂ : G.degree j₂ ≤ 1) :
    0 ≤ G.localClusteringCoeff - (appendNode G {j₁, j₂}).localClusteringCoeff ∧
      G.localClusteringCoeff - (appendNode G {j₁, j₂}).localClusteringCoeff ≤
        1 / ((n + 1 : ℕ) : ℝ) := by
  have h1 := vertexClusteringCoeff_sub_not_adj_deg_le_one G hne hadj hdeg₁
  have h2 : (appendNode G {j₁, j₂}).vertexClusteringCoeff j₂.castSucc -
      G.vertexClusteringCoeff j₂ = 0 := by
    rw [Finset.pair_comm]
    exact vertexClusteringCoeff_sub_not_adj_deg_le_one G hne.symm
      (fun h ↦ hadj h.symm) hdeg₂
  have h3 := vertexClusteringCoeff_appendNode_pair_last_not_adj G hne hadj
  have hC0 : 0 ≤ G.localClusteringCoeff := G.localClusteringCoeff_nonneg
  have hC1 : G.localClusteringCoeff ≤ 1 := G.localClusteringCoeff_le_one
  have h := pair_increment_bounds_of_num G hne (a := 0) (b := 1)
    (by linarith) (by linarith)
  simpa only [zero_div] using h

/-- Single-step decrement bounds when `¬ G.Adj j₁ j₂`, `2 ≤ G.degree j₁`, and
`G.degree j₂ ≤ 1`: `0 ≤ C_t - C_{t+1} ≤ (5 / 3) / (n + 1)`. -/
theorem localClusteringCoeff_sub_appendNode_pair_not_adj_deg_ge_two_le_one {n : ℕ}
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] {j₁ j₂ : Fin n} (hne : j₁ ≠ j₂)
    (hadj : ¬ G.Adj j₁ j₂) (hdeg₁ : 2 ≤ G.degree j₁) (hdeg₂ : G.degree j₂ ≤ 1) :
    0 ≤ G.localClusteringCoeff - (appendNode G {j₁, j₂}).localClusteringCoeff ∧
      G.localClusteringCoeff - (appendNode G {j₁, j₂}).localClusteringCoeff ≤
        (5 / 3 : ℝ) / ((n + 1 : ℕ) : ℝ) := by
  obtain ⟨h1l, h1u⟩ := vertexClusteringCoeff_sub_not_adj_deg_ge_two G hne hadj hdeg₁
  have h2 : (appendNode G {j₁, j₂}).vertexClusteringCoeff j₂.castSucc -
      G.vertexClusteringCoeff j₂ = 0 := by
    rw [Finset.pair_comm]
    exact vertexClusteringCoeff_sub_not_adj_deg_le_one G hne.symm
      (fun h ↦ hadj h.symm) hdeg₂
  have h3 := vertexClusteringCoeff_appendNode_pair_last_not_adj G hne hadj
  have hC0 : 0 ≤ G.localClusteringCoeff := G.localClusteringCoeff_nonneg
  have hC1 : G.localClusteringCoeff ≤ 1 := G.localClusteringCoeff_le_one
  have h := pair_increment_bounds_of_num G hne (a := 0) (b := 5 / 3)
    (by linarith) (by linarith)
  simpa only [zero_div] using h

/-- Single-step decrement bounds when `¬ G.Adj j₁ j₂` and both `j₁, j₂` have degree `≥ 2`:
`0 ≤ C_t - C_{t+1} ≤ (7 / 3) / (n + 1)`. -/
theorem localClusteringCoeff_sub_appendNode_pair_not_adj_deg_ge_two {n : ℕ}
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] {j₁ j₂ : Fin n} (hne : j₁ ≠ j₂)
    (hadj : ¬ G.Adj j₁ j₂) (hdeg₁ : 2 ≤ G.degree j₁) (hdeg₂ : 2 ≤ G.degree j₂) :
    0 ≤ G.localClusteringCoeff - (appendNode G {j₁, j₂}).localClusteringCoeff ∧
      G.localClusteringCoeff - (appendNode G {j₁, j₂}).localClusteringCoeff ≤
        (7 / 3 : ℝ) / ((n + 1 : ℕ) : ℝ) := by
  obtain ⟨h1l, h1u⟩ := vertexClusteringCoeff_sub_not_adj_deg_ge_two G hne hadj hdeg₁
  have h2 : -(2 / 3 : ℝ) ≤
      (appendNode G {j₁, j₂}).vertexClusteringCoeff j₂.castSucc - G.vertexClusteringCoeff j₂ ∧
      (appendNode G {j₁, j₂}).vertexClusteringCoeff j₂.castSucc - G.vertexClusteringCoeff j₂ ≤
        0 := by
    rw [Finset.pair_comm]
    exact vertexClusteringCoeff_sub_not_adj_deg_ge_two G hne.symm
      (fun h ↦ hadj h.symm) hdeg₂
  have h3 := vertexClusteringCoeff_appendNode_pair_last_not_adj G hne hadj
  have hC0 : 0 ≤ G.localClusteringCoeff := G.localClusteringCoeff_nonneg
  have hC1 : G.localClusteringCoeff ≤ 1 := G.localClusteringCoeff_le_one
  have h := pair_increment_bounds_of_num G hne (a := 0) (b := 7 / 3)
    (by linarith) (by linarith)
  simpa only [zero_div] using h

/-- Single-step decrement bounds when `G.Adj j₁ j₂` and both `j₁, j₂` have degree `= 1`:
`-3 / (n + 1) ≤ C_t - C_{t+1} ≤ -2 / (n + 1)`. -/
theorem localClusteringCoeff_sub_appendNode_pair_adj_deg_eq_one {n : ℕ}
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] {j₁ j₂ : Fin n} (hne : j₁ ≠ j₂)
    (hadj : G.Adj j₁ j₂) (hdeg₁ : G.degree j₁ = 1) (hdeg₂ : G.degree j₂ = 1) :
    -3 / ((n + 1 : ℕ) : ℝ) ≤
        G.localClusteringCoeff - (appendNode G {j₁, j₂}).localClusteringCoeff ∧
      G.localClusteringCoeff - (appendNode G {j₁, j₂}).localClusteringCoeff ≤
        -2 / ((n + 1 : ℕ) : ℝ) := by
  have h1 := vertexClusteringCoeff_sub_adj_deg_eq_one G hne hadj hdeg₁
  have h2 : (appendNode G {j₁, j₂}).vertexClusteringCoeff j₂.castSucc -
      G.vertexClusteringCoeff j₂ = 1 := by
    rw [Finset.pair_comm]
    exact vertexClusteringCoeff_sub_adj_deg_eq_one G hne.symm hadj.symm hdeg₂
  have h3 := vertexClusteringCoeff_appendNode_pair_last_adj G hne hadj
  have hC0 : 0 ≤ G.localClusteringCoeff := G.localClusteringCoeff_nonneg
  have hC1 : G.localClusteringCoeff ≤ 1 := G.localClusteringCoeff_le_one
  exact pair_increment_bounds_of_num G hne (a := -3) (b := -2) (by linarith) (by linarith)

/-- Single-step decrement bounds when `G.Adj j₁ j₂`, `2 ≤ G.degree j₁`, and `G.degree j₂ = 1`:
`-(7 / 3) / (n + 1) ≤ C_t - C_{t+1} ≤ -(1 / 3) / (n + 1)`. -/
theorem localClusteringCoeff_sub_appendNode_pair_adj_deg_ge_two_eq_one {n : ℕ}
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] {j₁ j₂ : Fin n} (hne : j₁ ≠ j₂)
    (hadj : G.Adj j₁ j₂) (hdeg₁ : 2 ≤ G.degree j₁) (hdeg₂ : G.degree j₂ = 1) :
    -(7 / 3 : ℝ) / ((n + 1 : ℕ) : ℝ) ≤
        G.localClusteringCoeff - (appendNode G {j₁, j₂}).localClusteringCoeff ∧
      G.localClusteringCoeff - (appendNode G {j₁, j₂}).localClusteringCoeff ≤
        -(1 / 3 : ℝ) / ((n + 1 : ℕ) : ℝ) := by
  obtain ⟨h1l, h1u⟩ := vertexClusteringCoeff_sub_adj_deg_ge_two G hne hadj hdeg₁
  have h2 : (appendNode G {j₁, j₂}).vertexClusteringCoeff j₂.castSucc -
      G.vertexClusteringCoeff j₂ = 1 := by
    rw [Finset.pair_comm]
    exact vertexClusteringCoeff_sub_adj_deg_eq_one G hne.symm hadj.symm hdeg₂
  have h3 := vertexClusteringCoeff_appendNode_pair_last_adj G hne hadj
  have hC0 : 0 ≤ G.localClusteringCoeff := G.localClusteringCoeff_nonneg
  have hC1 : G.localClusteringCoeff ≤ 1 := G.localClusteringCoeff_le_one
  exact pair_increment_bounds_of_num G hne (a := -(7 / 3)) (b := -(1 / 3))
    (by linarith) (by linarith)

/-- Single-step decrement bounds when `G.Adj j₁ j₂` and both `j₁, j₂` have degree `≥ 2`:
`-(5 / 3) / (n + 1) ≤ C_t - C_{t+1} ≤ (4 / 3) / (n + 1)`. -/
theorem localClusteringCoeff_sub_appendNode_pair_adj_deg_ge_two {n : ℕ}
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] {j₁ j₂ : Fin n} (hne : j₁ ≠ j₂)
    (hadj : G.Adj j₁ j₂) (hdeg₁ : 2 ≤ G.degree j₁) (hdeg₂ : 2 ≤ G.degree j₂) :
    -(5 / 3 : ℝ) / ((n + 1 : ℕ) : ℝ) ≤
        G.localClusteringCoeff - (appendNode G {j₁, j₂}).localClusteringCoeff ∧
      G.localClusteringCoeff - (appendNode G {j₁, j₂}).localClusteringCoeff ≤
        (4 / 3 : ℝ) / ((n + 1 : ℕ) : ℝ) := by
  obtain ⟨h1l, h1u⟩ := vertexClusteringCoeff_sub_adj_deg_ge_two G hne hadj hdeg₁
  have h2 : -(2 / 3 : ℝ) ≤
      (appendNode G {j₁, j₂}).vertexClusteringCoeff j₂.castSucc - G.vertexClusteringCoeff j₂ ∧
      (appendNode G {j₁, j₂}).vertexClusteringCoeff j₂.castSucc - G.vertexClusteringCoeff j₂ ≤
        (1 / 3 : ℝ) := by
    rw [Finset.pair_comm]
    exact vertexClusteringCoeff_sub_adj_deg_ge_two G hne.symm hadj.symm hdeg₂
  have h3 := vertexClusteringCoeff_appendNode_pair_last_adj G hne hadj
  have hC0 : 0 ≤ G.localClusteringCoeff := G.localClusteringCoeff_nonneg
  have hC1 : G.localClusteringCoeff ≤ 1 := G.localClusteringCoeff_le_one
  exact pair_increment_bounds_of_num G hne (a := -(5 / 3)) (b := 4 / 3)
    (by linarith) (by linarith)

/-- Combined single-step increment bounds for attaching to any pair `{j₁, j₂}` of distinct
vertices: `-3 / (n + 1) ≤ C_t - C_{t+1} ≤ (7 / 3) / (n + 1)`. -/
theorem localClusteringCoeff_sub_appendNode_pair_bounds {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] {j₁ j₂ : Fin n} (hne : j₁ ≠ j₂) :
    -3 / ((n + 1 : ℕ) : ℝ) ≤
        G.localClusteringCoeff - (appendNode G {j₁, j₂}).localClusteringCoeff ∧
      G.localClusteringCoeff - (appendNode G {j₁, j₂}).localClusteringCoeff ≤
        (7 / 3 : ℝ) / ((n + 1 : ℕ) : ℝ) := by
  have hn1 : (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by positivity
  by_cases hadj : G.Adj j₁ j₂
  · have hk₁ : 1 ≤ G.degree j₁ := by
      rw [← card_neighborFinset_eq_degree]
      exact Finset.card_pos.mpr ⟨j₂, (G.mem_neighborFinset j₁ j₂).mpr hadj⟩
    have hk₂ : 1 ≤ G.degree j₂ := by
      rw [← card_neighborFinset_eq_degree]
      exact Finset.card_pos.mpr ⟨j₁, (G.mem_neighborFinset j₂ j₁).mpr hadj.symm⟩
    rcases (by omega : G.degree j₁ = 1 ∨ 2 ≤ G.degree j₁) with h1 | h1 <;>
      rcases (by omega : G.degree j₂ = 1 ∨ 2 ≤ G.degree j₂) with h2 | h2
    · obtain ⟨hl, hu⟩ := localClusteringCoeff_sub_appendNode_pair_adj_deg_eq_one
        G hne hadj h1 h2
      exact ⟨hl, hu.trans (div_le_div_of_nonneg_right (by norm_num) hn1)⟩
    · have hswap := localClusteringCoeff_sub_appendNode_pair_adj_deg_ge_two_eq_one
        G hne.symm hadj.symm h2 h1
      rw [Finset.pair_comm] at hswap
      exact ⟨(div_le_div_of_nonneg_right (by norm_num) hn1).trans hswap.1,
        hswap.2.trans (div_le_div_of_nonneg_right (by norm_num) hn1)⟩
    · obtain ⟨hl, hu⟩ := localClusteringCoeff_sub_appendNode_pair_adj_deg_ge_two_eq_one
        G hne hadj h1 h2
      exact ⟨(div_le_div_of_nonneg_right (by norm_num) hn1).trans hl,
        hu.trans (div_le_div_of_nonneg_right (by norm_num) hn1)⟩
    · obtain ⟨hl, hu⟩ := localClusteringCoeff_sub_appendNode_pair_adj_deg_ge_two
        G hne hadj h1 h2
      exact ⟨(div_le_div_of_nonneg_right (by norm_num) hn1).trans hl,
        hu.trans (div_le_div_of_nonneg_right (by norm_num) hn1)⟩
  · rcases (by omega : G.degree j₁ ≤ 1 ∨ 2 ≤ G.degree j₁) with h1 | h1 <;>
      rcases (by omega : G.degree j₂ ≤ 1 ∨ 2 ≤ G.degree j₂) with h2 | h2
    · obtain ⟨hl, hu⟩ := localClusteringCoeff_sub_appendNode_pair_not_adj_deg_le_one
        G hne hadj h1 h2
      exact ⟨(div_nonpos_of_nonpos_of_nonneg (by norm_num) hn1).trans hl,
        hu.trans (div_le_div_of_nonneg_right (by norm_num) hn1)⟩
    · have hswap := localClusteringCoeff_sub_appendNode_pair_not_adj_deg_ge_two_le_one
        G hne.symm (fun h ↦ hadj h.symm) h2 h1
      rw [Finset.pair_comm] at hswap
      exact ⟨(div_nonpos_of_nonpos_of_nonneg (by norm_num) hn1).trans hswap.1,
        hswap.2.trans (div_le_div_of_nonneg_right (by norm_num) hn1)⟩
    · obtain ⟨hl, hu⟩ := localClusteringCoeff_sub_appendNode_pair_not_adj_deg_ge_two_le_one
        G hne hadj h1 h2
      exact ⟨(div_nonpos_of_nonpos_of_nonneg (by norm_num) hn1).trans hl,
        hu.trans (div_le_div_of_nonneg_right (by norm_num) hn1)⟩
    · obtain ⟨hl, hu⟩ := localClusteringCoeff_sub_appendNode_pair_not_adj_deg_ge_two
        G hne hadj h1 h2
      exact ⟨(div_nonpos_of_nonpos_of_nonneg (by norm_num) hn1).trans hl, hu⟩

end AppendixA3Bounds

section Proposition1

private lemma localClusteringCoeff_eq_of_eq {V : Type*} [Fintype V] {G₁ G₂ : SimpleGraph V}
    [inst₁ : DecidableRel G₁.Adj] [inst₂ : DecidableRel G₂.Adj] (h : G₁ = G₂) :
    @localClusteringCoeff V G₁ _ inst₁ = @localClusteringCoeff V G₂ _ inst₂ := by
  subst h
  congr 1

/-- Single-step mean clustering increment bounds for any deterministic attachment sequence with
`m₀ = 2` and any step `t ≥ 0`:
`-3 / (n₀ + t + 1) ≤ C_t - C_{t+1} ≤ (7 / 3) / (n₀ + t + 1)`. -/
theorem prop1_clusteringIncrementBounds {n₀ : ℕ} (G₀ : SimpleGraph (Fin n₀))
    [DecidableRel G₀.Adj] (W : (t : ℕ) → Finset (Fin (n₀ + t)))
    (hW : ∀ t, (W t).card = 2) (t : ℕ) :
    -3 / ((n₀ + t + 1 : ℕ) : ℝ) ≤
        (caDeterministicSeq G₀ W t).localClusteringCoeff -
          (caDeterministicSeq G₀ W (t + 1)).localClusteringCoeff ∧
      (caDeterministicSeq G₀ W t).localClusteringCoeff -
          (caDeterministicSeq G₀ W (t + 1)).localClusteringCoeff ≤
        (7 / 3 : ℝ) / ((n₀ + t + 1 : ℕ) : ℝ) := by
  obtain ⟨j₁, j₂, hne, hWt⟩ := Finset.card_eq_two.mp (hW t)
  have hnext : (caDeterministicSeq G₀ W (t + 1)).localClusteringCoeff =
      (appendNode (caDeterministicSeq G₀ W t) {j₁, j₂}).localClusteringCoeff :=
    localClusteringCoeff_eq_of_eq (by rw [caDeterministicSeq_succ, hWt])
  rw [hnext]
  exact localClusteringCoeff_sub_appendNode_pair_bounds (caDeterministicSeq G₀ W t) hne

end Proposition1

section Remark1

/-- Generalization of the single-step mean clustering increment bounds to arbitrary attachment size
`m₀ ≥ 1` (and `1 ≤ n₀`): `-(m₀ + 1) / (n₀ + t + 1) ≤ C_t - C_{t+1} ≤ (m₀ + 1) / (n₀ + t + 1)`. -/
theorem remark1_generalM0Bounds {n₀ m₀ : ℕ} (G₀ : SimpleGraph (Fin n₀))
    [DecidableRel G₀.Adj] (W : (t : ℕ) → Finset (Fin (n₀ + t)))
    (hW : ∀ t, (W t).card = m₀) (hm₀ : 1 ≤ m₀) (hn₀ : 1 ≤ n₀) (t : ℕ) :
    -(m₀ + 1 : ℝ) / ((n₀ + t + 1 : ℕ) : ℝ) ≤
        (caDeterministicSeq G₀ W t).localClusteringCoeff -
          (caDeterministicSeq G₀ W (t + 1)).localClusteringCoeff ∧
      (caDeterministicSeq G₀ W t).localClusteringCoeff -
          (caDeterministicSeq G₀ W (t + 1)).localClusteringCoeff ≤
        (m₀ + 1 : ℝ) / ((n₀ + t + 1 : ℕ) : ℝ) := by
  let Gt := caDeterministicSeq G₀ W t
  let Gt1 := appendNode Gt (W t)
  have hnext : (caDeterministicSeq G₀ W (t + 1)).localClusteringCoeff = Gt1.localClusteringCoeff :=
    localClusteringCoeff_eq_of_eq (caDeterministicSeq_succ G₀ W t)
  change Gt.localClusteringCoeff - (caDeterministicSeq G₀ W (t + 1)).localClusteringCoeff ≥ _ ∧ _
  rw [hnext, localClusteringCoeff_sub_appendNode Gt (W t)]
  have hm₀_real : (1 : ℝ) ≤ m₀ := by exact_mod_cast hm₀
  have hsum_le : ∑ v ∈ W t, (Gt1.vertexClusteringCoeff v.castSucc - Gt.vertexClusteringCoeff v) ≤
      (m₀ : ℝ) := by
    have hpt : ∀ v ∈ W t,
        Gt1.vertexClusteringCoeff v.castSucc - Gt.vertexClusteringCoeff v ≤ (1 : ℝ) := by
      intro v _
      have h1 := Gt1.vertexClusteringCoeff_le_one v.castSucc
      have h2 := Gt.vertexClusteringCoeff_nonneg v
      linarith
    calc ∑ v ∈ W t, (Gt1.vertexClusteringCoeff v.castSucc - Gt.vertexClusteringCoeff v)
        ≤ ∑ _v ∈ W t, (1 : ℝ) := Finset.sum_le_sum hpt
      _ = (m₀ : ℝ) := by simp [hW t]
  have hle_sum : -(m₀ : ℝ) ≤
      ∑ v ∈ W t, (Gt1.vertexClusteringCoeff v.castSucc - Gt.vertexClusteringCoeff v) := by
    have hpt : ∀ v ∈ W t,
        (-1 : ℝ) ≤ Gt1.vertexClusteringCoeff v.castSucc - Gt.vertexClusteringCoeff v := by
      intro v _
      have h1 := Gt1.vertexClusteringCoeff_nonneg v.castSucc
      have h2 := Gt.vertexClusteringCoeff_le_one v
      linarith
    calc -(m₀ : ℝ)
        = ∑ _v ∈ W t, (-1 : ℝ) := by simp [hW t]
      _ ≤ ∑ v ∈ W t, (Gt1.vertexClusteringCoeff v.castSucc - Gt.vertexClusteringCoeff v) :=
          Finset.sum_le_sum hpt
  have hlast0 : 0 ≤ Gt1.vertexClusteringCoeff (Fin.last (n₀ + t)) :=
    Gt1.vertexClusteringCoeff_nonneg _
  have hlast1 : Gt1.vertexClusteringCoeff (Fin.last (n₀ + t)) ≤ 1 :=
    Gt1.vertexClusteringCoeff_le_one _
  have hC0 : 0 ≤ Gt.localClusteringCoeff := Gt.localClusteringCoeff_nonneg
  have hC1 : Gt.localClusteringCoeff ≤ 1 := Gt.localClusteringCoeff_le_one
  have hn1 : (0 : ℝ) < ((n₀ + t + 1 : ℕ) : ℝ) := by
    have h2 : (2 : ℝ) ≤ ((n₀ + t + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ n₀ + t + 1)
    linarith
  have heq : -((∑ v ∈ W t,
        (Gt1.vertexClusteringCoeff v.castSucc - Gt.vertexClusteringCoeff v)) +
      Gt1.vertexClusteringCoeff (Fin.last (n₀ + t))) / ((n₀ + t + 1 : ℕ) : ℝ) +
      (1 / ((n₀ + t + 1 : ℕ) : ℝ)) * Gt.localClusteringCoeff =
      (-((∑ v ∈ W t,
        (Gt1.vertexClusteringCoeff v.castSucc - Gt.vertexClusteringCoeff v)) +
      Gt1.vertexClusteringCoeff (Fin.last (n₀ + t))) + Gt.localClusteringCoeff) /
      ((n₀ + t + 1 : ℕ) : ℝ) := by
    ring
  rw [ge_iff_le, heq]
  exact ⟨div_le_div_of_nonneg_right (by linarith) hn1.le,
    div_le_div_of_nonneg_right (by linarith) hn1.le⟩

/-- Shifted harmonic sum `H(t) = ∑ s ∈ Finset.Ico 1 t, 1 / s = ∑_{s=1}^{t-1} 1 / s`. -/
noncomputable def shiftedHarmonic (t : ℕ) : ℝ :=
  ∑ s ∈ Finset.Ico 1 t, (1 : ℝ) / (s : ℝ)

/-- Definitional unfolding of `shiftedHarmonic`. -/
theorem shiftedHarmonic_def (t : ℕ) :
    shiftedHarmonic t = ∑ s ∈ Finset.Ico 1 t, (1 : ℝ) / (s : ℝ) :=
  rfl

/-- `shiftedHarmonic 0 = 0`. -/
@[simp]
theorem shiftedHarmonic_zero : shiftedHarmonic 0 = 0 := by
  simp [shiftedHarmonic_def]

/-- `shiftedHarmonic 1 = 0`. -/
theorem shiftedHarmonic_one : shiftedHarmonic 1 = 0 := by
  simp [shiftedHarmonic_def]

/-- Recurrence `shiftedHarmonic (t + 1) = shiftedHarmonic t + 1 / t` for all `t : ℕ`. -/
@[simp]
theorem shiftedHarmonic_succ (t : ℕ) :
    shiftedHarmonic (t + 1) = shiftedHarmonic t + (1 : ℝ) / (t : ℝ) := by
  by_cases ht : t = 0
  · subst ht
    simp [shiftedHarmonic_one]
  · have ht1 : 1 ≤ t := by omega
    rw [shiftedHarmonic_def, shiftedHarmonic_def, Finset.sum_Ico_succ_top ht1]

/-- Shifted harmonic multi-step bound (valid for all `0 ≤ t ≤ t'`):
`|C_{t'} - C_t| ≤ 3 * (H(t' + 1) - H(t + 1))`. -/
theorem remark1_shiftedHarmonicBound {n₀ : ℕ} (G₀ : SimpleGraph (Fin n₀))
    [DecidableRel G₀.Adj] (W : (t : ℕ) → Finset (Fin (n₀ + t)))
    (hW : ∀ t, (W t).card = 2) {t t' : ℕ} (htt' : t ≤ t') :
    |(caDeterministicSeq G₀ W t').localClusteringCoeff -
        (caDeterministicSeq G₀ W t).localClusteringCoeff| ≤
      3 * (shiftedHarmonic (t' + 1) - shiftedHarmonic (t + 1)) := by
  induction t', htt' using Nat.le_induction with
  | base =>
    simp
  | succ k hk ih =>
    have hstep := prop1_clusteringIncrementBounds G₀ W hW k
    have habs : |(caDeterministicSeq G₀ W (k + 1)).localClusteringCoeff -
        (caDeterministicSeq G₀ W k).localClusteringCoeff| ≤
        3 / ((n₀ + k + 1 : ℕ) : ℝ) := by
      rw [abs_le]
      have h73 : (7 / 3 : ℝ) / ((n₀ + k + 1 : ℕ) : ℝ) ≤ 3 / ((n₀ + k + 1 : ℕ) : ℝ) := by
        refine div_le_div_of_nonneg_right (by norm_num) (by positivity)
      have hneg : -3 / ((n₀ + k + 1 : ℕ) : ℝ) = -(3 / ((n₀ + k + 1 : ℕ) : ℝ)) := neg_div _ _
      constructor <;> linarith [hstep.1, hstep.2]
    have hden : (3 : ℝ) / ((n₀ + k + 1 : ℕ) : ℝ) ≤ 3 / ((k + 1 : ℕ) : ℝ) := by
      refine div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_
      exact_mod_cast (by omega : k + 1 ≤ n₀ + k + 1)
    have htri : |(caDeterministicSeq G₀ W (k + 1)).localClusteringCoeff -
        (caDeterministicSeq G₀ W t).localClusteringCoeff| ≤
        |(caDeterministicSeq G₀ W (k + 1)).localClusteringCoeff -
          (caDeterministicSeq G₀ W k).localClusteringCoeff| +
        |(caDeterministicSeq G₀ W k).localClusteringCoeff -
          (caDeterministicSeq G₀ W t).localClusteringCoeff| := by
      have hsplit : (caDeterministicSeq G₀ W (k + 1)).localClusteringCoeff -
          (caDeterministicSeq G₀ W t).localClusteringCoeff =
          ((caDeterministicSeq G₀ W (k + 1)).localClusteringCoeff -
            (caDeterministicSeq G₀ W k).localClusteringCoeff) +
          ((caDeterministicSeq G₀ W k).localClusteringCoeff -
            (caDeterministicSeq G₀ W t).localClusteringCoeff) := by
        ring
      rw [hsplit]
      exact abs_add_le _ _
    have hsh : 3 * (shiftedHarmonic (k + 1 + 1) - shiftedHarmonic (t + 1)) =
        3 * (shiftedHarmonic (k + 1) - shiftedHarmonic (t + 1)) + 3 / ((k + 1 : ℕ) : ℝ) := by
      rw [shiftedHarmonic_succ (k + 1)]
      push_cast
      ring
    linarith

/-- Unshifted harmonic multi-step bound (for `1 ≤ t` and `t < t'`):
`|C_{t'} - C_t| ≤ 3 * (H(t') - H(t))`. -/
theorem remark1_harmonicBound {n₀ : ℕ} (G₀ : SimpleGraph (Fin n₀))
    [DecidableRel G₀.Adj] (W : (t : ℕ) → Finset (Fin (n₀ + t)))
    (hW : ∀ t, (W t).card = 2) {t t' : ℕ} (ht : 1 ≤ t) (htt' : t < t') :
    |(caDeterministicSeq G₀ W t').localClusteringCoeff -
        (caDeterministicSeq G₀ W t).localClusteringCoeff| ≤
      3 * (shiftedHarmonic t' - shiftedHarmonic t) := by
  have h1 := remark1_shiftedHarmonicBound G₀ W hW htt'.le
  have hinv : (1 : ℝ) / (t' : ℝ) ≤ (1 : ℝ) / (t : ℝ) := by
    refine one_div_le_one_div_of_le (by exact_mod_cast ht) (by exact_mod_cast htt'.le)
  have hsh : shiftedHarmonic (t' + 1) - shiftedHarmonic (t + 1) ≤
      shiftedHarmonic t' - shiftedHarmonic t := by
    rw [shiftedHarmonic_succ t', shiftedHarmonic_succ t]
    linarith
  linarith

private lemma log_le_shiftedHarmonic {t : ℕ} (ht : 1 ≤ t) :
    Real.log (t : ℝ) ≤ shiftedHarmonic t := by
  induction t, ht using Nat.le_induction with
  | base =>
    simp
  | succ k hk ih =>
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
    have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by linarith
    have hlog := Real.log_le_sub_one_of_pos (div_pos hk1_pos hk_pos)
    rw [Real.log_div hk1_pos.ne' hk_pos.ne'] at hlog
    have hsub : ((k : ℝ) + 1) / (k : ℝ) - 1 = (1 : ℝ) / (k : ℝ) := by
      field_simp
      ring
    rw [hsub] at hlog
    rw [shiftedHarmonic_succ k]
    push_cast
    linarith

/-- Lower logarithmic bound `log(t - 1) ≤ H(t)` for `2 ≤ t`. -/
theorem log_sub_one_le_shiftedHarmonic {t : ℕ} (ht : 2 ≤ t) :
    Real.log ((t : ℝ) - 1) ≤ shiftedHarmonic t := by
  have ht1_pos : (0 : ℝ) < (t : ℝ) - 1 := by
    have h2 : (2 : ℝ) ≤ t := by exact_mod_cast ht
    linarith
  have hle : (t : ℝ) - 1 ≤ (t : ℝ) := by linarith
  exact (Real.log_le_log ht1_pos hle).trans (log_le_shiftedHarmonic (by omega))

/-- Upper logarithmic bound `H(t) ≤ 1 + log(t - 1)` for `2 ≤ t`. -/
theorem shiftedHarmonic_le_one_add_log {t : ℕ} (ht : 2 ≤ t) :
    shiftedHarmonic t ≤ 1 + Real.log ((t : ℝ) - 1) := by
  induction t, ht using Nat.le_induction with
  | base =>
    have h2 : shiftedHarmonic 2 = 1 := by
      rw [show (2 : ℕ) = 1 + 1 from rfl, shiftedHarmonic_succ 1, shiftedHarmonic_one]
      norm_num
    rw [h2]
    norm_num
  | succ k hk ih =>
    have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
    have hk_sub_pos : (0 : ℝ) < (k : ℝ) - 1 := by linarith
    have hlog := Real.log_le_sub_one_of_pos (div_pos hk_sub_pos hk_pos)
    rw [Real.log_div hk_sub_pos.ne' hk_pos.ne'] at hlog
    have hsub : ((k : ℝ) - 1) / (k : ℝ) - 1 = -((1 : ℝ) / (k : ℝ)) := by
      field_simp
      ring
    rw [hsub] at hlog
    rw [shiftedHarmonic_succ k]
    have hcast : ((k + 1 : ℕ) : ℝ) - 1 = (k : ℝ) := by push_cast; ring
    rw [hcast]
    linarith

/-- Logarithmic multi-step bound (for `2 ≤ t` and `t < t'`):
`|C_{t'} - C_t| ≤ 3 * log(e * (t' - 1) / (t - 1))`. -/
theorem remark1_logBound {n₀ : ℕ} (G₀ : SimpleGraph (Fin n₀))
    [DecidableRel G₀.Adj] (W : (t : ℕ) → Finset (Fin (n₀ + t)))
    (hW : ∀ t, (W t).card = 2) {t t' : ℕ} (ht : 2 ≤ t) (htt' : t < t') :
    |(caDeterministicSeq G₀ W t').localClusteringCoeff -
        (caDeterministicSeq G₀ W t).localClusteringCoeff| ≤
      3 * Real.log (Real.exp 1 * ((t' : ℝ) - 1) / ((t : ℝ) - 1)) := by
  have hh := remark1_harmonicBound G₀ W hW (by omega) htt'
  have hlo := log_sub_one_le_shiftedHarmonic ht
  have hhi := shiftedHarmonic_le_one_add_log (by omega : 2 ≤ t')
  have ht_pos : (0 : ℝ) < (t : ℝ) - 1 := by
    have h2 : (2 : ℝ) ≤ t := by exact_mod_cast ht
    linarith
  have ht'_pos : (0 : ℝ) < (t' : ℝ) - 1 := by
    have h3 : (3 : ℝ) ≤ t' := by exact_mod_cast (by omega : 3 ≤ t')
    linarith
  have hlog_eq : Real.log (Real.exp 1 * ((t' : ℝ) - 1) / ((t : ℝ) - 1)) =
      1 + Real.log ((t' : ℝ) - 1) - Real.log ((t : ℝ) - 1) := by
    rw [Real.log_div (mul_ne_zero (Real.exp_ne_zero 1) ht'_pos.ne') ht_pos.ne',
      Real.log_mul (Real.exp_ne_zero 1) ht'_pos.ne', Real.log_exp]
  rw [hlog_eq]
  linarith

/-- Single-step clustering increments `C_t - C_{t+1}` converge to `0` as `t → ∞`. -/
theorem remark1_tendsto_zero {n₀ : ℕ} (G₀ : SimpleGraph (Fin n₀))
    [DecidableRel G₀.Adj] (W : (t : ℕ) → Finset (Fin (n₀ + t)))
    (hW : ∀ t, (W t).card = 2) :
    Tendsto
      (fun t ↦ (caDeterministicSeq G₀ W t).localClusteringCoeff -
        (caDeterministicSeq G₀ W (t + 1)).localClusteringCoeff)
      atTop (nhds 0) := by
  have hden : Tendsto (fun t : ℕ ↦ ((n₀ + t + 1 : ℕ) : ℝ)) atTop atTop := by
    have hadd : Tendsto (fun t : ℕ ↦ (t : ℝ) + ((n₀ + 1 : ℕ) : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    refine hadd.congr fun t ↦ ?_
    push_cast
    ring
  have hlo : Tendsto (fun t : ℕ ↦ (-3 : ℝ) / ((n₀ + t + 1 : ℕ) : ℝ)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop hden
  have hhi : Tendsto (fun t : ℕ ↦ (7 / 3 : ℝ) / ((n₀ + t + 1 : ℕ) : ℝ)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop hden
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlo hhi
    (fun t ↦ (prop1_clusteringIncrementBounds G₀ W hW t).1)
    (fun t ↦ (prop1_clusteringIncrementBounds G₀ W hW t).2)

end Remark1

section Remark2

private def remark2AdjBool (u v : Fin 3) : Bool :=
  (u == 0 && v == 1) || (u == 1 && v == 0)

private def remark2Graph : SimpleGraph (Fin 3) where
  Adj u v := remark2AdjBool u v = true
  symm := ⟨fun u v ↦ by revert u v; decide⟩
  loopless := ⟨fun u ↦ by revert u; decide⟩

private instance instDecidableRelRemark2GraphAdj : DecidableRel remark2Graph.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (remark2AdjBool u v = true))

private def remark2Attach (t : ℕ) : Finset (Fin (3 + t)) :=
  {⟨0, by omega⟩, ⟨1, by omega⟩}

private lemma vertexClusteringCoeff_eq_of_eq {V : Type*} [Fintype V] {G₁ G₂ : SimpleGraph V}
    [inst₁ : DecidableRel G₁.Adj] [inst₂ : DecidableRel G₂.Adj] (h : G₁ = G₂) (v : V) :
    @vertexClusteringCoeff V G₁ _ inst₁ v = @vertexClusteringCoeff V G₂ _ inst₂ v := by
  subst h
  congr 1

private lemma degree_eq_of_eq {V : Type*} [Fintype V] {G₁ G₂ : SimpleGraph V}
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] (h : G₁ = G₂) (v : V) :
    G₁.degree v = G₂.degree v := by
  subst h
  congr 1
  exact Subsingleton.elim _ _

private lemma nodeTriangleCount_eq_of_eq {V : Type*} [Fintype V] {G₁ G₂ : SimpleGraph V}
    [inst₁ : DecidableRel G₁.Adj] [inst₂ : DecidableRel G₂.Adj] (h : G₁ = G₂) (v : V) :
    @nodeTriangleCount V _ G₁ inst₁ v = @nodeTriangleCount V _ G₂ inst₂ v := by
  subst h
  congr 1

/-- Non-monotonicity of mean clustering coefficients: the sequence
`t ↦ (caDeterministicSeq G₀ W t).localClusteringCoeff` is neither monotone nor antitone in
general. Witnessed by starting from a `3`-vertex graph with single edge `0 - 1` and attaching
each new vertex to `{0, 1}`, yielding `C̄₀ = 0`, `C̄₁ = 3 / 4`, and `C̄₂ = 2 / 3`. -/
theorem remark2_not_monotone :
    ∃ (G₀ : SimpleGraph (Fin 3)) (_ : DecidableRel G₀.Adj)
      (W : (t : ℕ) → Finset (Fin (3 + t))),
      (∀ t, (W t).card = 2) ∧
      ¬ Monotone (fun t ↦ (caDeterministicSeq G₀ W t).localClusteringCoeff) ∧
      ¬ Antitone (fun t ↦ (caDeterministicSeq G₀ W t).localClusteringCoeff) := by
  have h01 : remark2Graph.Adj 0 1 := by decide
  have hd0 : remark2Graph.degree 0 = 1 := by decide
  have hd1 : remark2Graph.degree 1 = 1 := by decide
  have hd2 : remark2Graph.degree 2 = 0 := by decide
  have hC0 : (caDeterministicSeq remark2Graph remark2Attach 0).localClusteringCoeff = 0 := by
    rw [localClusteringCoeff_eq_of_eq (caDeterministicSeq_zero remark2Graph remark2Attach),
      remark2Graph.localClusteringCoeff_def, Fintype.card_fin, Fin.sum_univ_three,
      remark2Graph.vertexClusteringCoeff_eq_zero_of_degree_le_one (by omega),
      remark2Graph.vertexClusteringCoeff_eq_zero_of_degree_le_one (by omega),
      remark2Graph.vertexClusteringCoeff_eq_zero_of_degree_le_one (by omega)]
    norm_num
  let G₁ := appendNode remark2Graph {0, 1}
  have hG₁_eq : caDeterministicSeq remark2Graph remark2Attach 1 = G₁ := by
    rw [caDeterministicSeq_succ, caDeterministicSeq_zero]
    rfl
  have hc1_0 : G₁.vertexClusteringCoeff 0 = 1 := by
    rw [show (0 : Fin 4) = (0 : Fin 3).castSucc from rfl,
      vertexClusteringCoeff_appendNode_pair_adj remark2Graph (by decide) h01]
    simp [hd0]
  have hc1_1 : G₁.vertexClusteringCoeff 1 = 1 := by
    have hswap : G₁.vertexClusteringCoeff 1 =
        (appendNode remark2Graph {1, 0}).vertexClusteringCoeff (1 : Fin 3).castSucc :=
      vertexClusteringCoeff_eq_of_eq (by rw [Finset.pair_comm]) _
    rw [hswap, vertexClusteringCoeff_appendNode_pair_adj remark2Graph (by decide) h01.symm]
    simp [hd1]
  have hc1_2 : G₁.vertexClusteringCoeff 2 = 0 := by
    rw [show (2 : Fin 4) = (2 : Fin 3).castSucc from rfl,
      vertexClusteringCoeff_appendNode_castSucc_of_notMem remark2Graph {0, 1} (by decide),
      remark2Graph.vertexClusteringCoeff_eq_zero_of_degree_le_one (by omega)]
  have hc1_3 : G₁.vertexClusteringCoeff 3 = 1 := by
    rw [show (3 : Fin 4) = Fin.last 3 from rfl]
    exact vertexClusteringCoeff_appendNode_pair_last_adj remark2Graph (by decide) h01
  have hC1 : (caDeterministicSeq remark2Graph remark2Attach 1).localClusteringCoeff = 3 / 4 := by
    rw [localClusteringCoeff_eq_of_eq hG₁_eq, G₁.localClusteringCoeff_def, Fintype.card_fin,
      Fin.sum_univ_four, hc1_0, hc1_1, hc1_2, hc1_3]
    norm_num
  let G₂ := appendNode G₁ {0, 1}
  have hG₂_eq : caDeterministicSeq remark2Graph remark2Attach 2 = G₂ := by
    rw [caDeterministicSeq_succ, hG₁_eq]
    rfl
  have h01' : G₁.Adj 0 1 := by
    rw [show (0 : Fin 4) = (0 : Fin 3).castSucc from rfl,
      show (1 : Fin 4) = (1 : Fin 3).castSucc from rfl,
      appendNode_adj_castSucc_castSucc]
    exact h01
  have hd1_0 : G₁.degree 0 = 2 := by
    rw [show (0 : Fin 4) = (0 : Fin 3).castSucc from rfl, degree_appendNode_castSucc]
    simp [hd0]
  have hd1_1 : G₁.degree 1 = 2 := by
    rw [show (1 : Fin 4) = (1 : Fin 3).castSucc from rfl, degree_appendNode_castSucc]
    simp [hd1]
  have hc2_0 : G₂.vertexClusteringCoeff 0 = 2 / 3 := by
    rw [show (0 : Fin 5) = (0 : Fin 4).castSucc from rfl,
      vertexClusteringCoeff_appendNode_pair_adj G₁ (by decide) h01']
    simp [hd1_0, hc1_0]
    norm_num
  have hc2_1 : G₂.vertexClusteringCoeff 1 = 2 / 3 := by
    have hswap : G₂.vertexClusteringCoeff 1 =
        (appendNode G₁ {1, 0}).vertexClusteringCoeff (1 : Fin 4).castSucc :=
      vertexClusteringCoeff_eq_of_eq (by rw [Finset.pair_comm]) _
    rw [hswap, vertexClusteringCoeff_appendNode_pair_adj G₁ (by decide) h01'.symm]
    simp [hd1_1, hc1_1]
    norm_num
  have hc2_2 : G₂.vertexClusteringCoeff 2 = 0 := by
    rw [show (2 : Fin 5) = (2 : Fin 4).castSucc from rfl,
      vertexClusteringCoeff_appendNode_castSucc_of_notMem G₁ {0, 1} (by decide), hc1_2]
  have hc2_3 : G₂.vertexClusteringCoeff 3 = 1 := by
    rw [show (3 : Fin 5) = (3 : Fin 4).castSucc from rfl,
      vertexClusteringCoeff_appendNode_castSucc_of_notMem G₁ {0, 1} (by decide), hc1_3]
  have hc2_4 : G₂.vertexClusteringCoeff 4 = 1 := by
    rw [show (4 : Fin 5) = Fin.last 4 from rfl]
    exact vertexClusteringCoeff_appendNode_pair_last_adj G₁ (by decide) h01'
  have hC2 : (caDeterministicSeq remark2Graph remark2Attach 2).localClusteringCoeff = 2 / 3 := by
    rw [localClusteringCoeff_eq_of_eq hG₂_eq, G₂.localClusteringCoeff_def, Fintype.card_fin,
      Fin.sum_univ_five, hc2_0, hc2_1, hc2_2, hc2_3, hc2_4]
    norm_num
  refine ⟨remark2Graph, instDecidableRelRemark2GraphAdj, remark2Attach, fun t ↦ ?_, ?_, ?_⟩
  · exact Finset.card_pair (by simp [Fin.ext_iff])
  · intro hmono
    have hle := hmono (by omega : 1 ≤ 2)
    dsimp only at hle
    rw [hC1, hC2] at hle
    norm_num at hle
  · intro hanti
    have hle := hanti (by omega : 0 ≤ 1)
    dsimp only at hle
    rw [hC0, hC1] at hle
    norm_num at hle

end Remark2

section Examples1And2

/-- Boolean adjacency predicate for the `4`-cycle `example1Graph`. -/
def example1AdjBool (u v : Fin 4) : Bool :=
  (u == 0 && v == 1) || (u == 1 && v == 0) ||
  (u == 1 && v == 2) || (u == 2 && v == 1) ||
  (u == 2 && v == 3) || (u == 3 && v == 2) ||
  (u == 3 && v == 0) || (u == 0 && v == 3)

/-- Initial graph $G_0 = C_4$ on `Fin 4` for Example 1, with cycle
`0 - 1 - 2 - 3 - 0`. -/
def example1Graph : SimpleGraph (Fin 4) where
  Adj u v := example1AdjBool u v = true
  symm := ⟨fun u v ↦ by revert u v; decide⟩
  loopless := ⟨fun u ↦ by revert u; decide⟩

instance instDecidableRelExample1GraphAdj : DecidableRel example1Graph.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (example1AdjBool u v = true))

/-- Attachment pair `{0, 2}` at step `t` for Examples 1 and 2. -/
def example1Attach (t : ℕ) : Finset (Fin (4 + t)) :=
  {⟨0, by omega⟩, ⟨2, by omega⟩}

/-- Deterministic CA sequence for Example 1, starting from $C_4$ and
attaching each new node to `{0, 2}`. -/
def example1Seq (t : ℕ) : SimpleGraph (Fin (4 + t)) :=
  caDeterministicSeq example1Graph example1Attach t

instance instDecidableRelExample1SeqAdj (t : ℕ) : DecidableRel (example1Seq t).Adj :=
  instDecidableRelCaDeterministicSeqAdj example1Graph example1Attach t

/-- Base step of `example1Seq`. -/
@[simp]
theorem example1Seq_zero : example1Seq 0 = example1Graph :=
  caDeterministicSeq_zero example1Graph example1Attach

/-- Inductive step of `example1Seq`. -/
@[simp]
theorem example1Seq_succ (t : ℕ) :
    example1Seq (t + 1) = appendNode (example1Seq t) (example1Attach t) :=
  caDeterministicSeq_succ example1Graph example1Attach t

private lemma example1Seq_not_adj_and_nodeTriangleCount (t : ℕ) :
    ¬ (example1Seq t).Adj ⟨0, by omega⟩ ⟨2, by omega⟩ ∧
      ∀ v : Fin (4 + t), nodeTriangleCount (example1Seq t) v = 0 := by
  induction t with
  | zero =>
    refine ⟨by rw [example1Seq_zero]; decide, fun v ↦ ?_⟩
    rw [nodeTriangleCount_eq_of_eq example1Seq_zero v]
    have h2 := two_mul_nodeTriangleCount example1Graph v
    have htri : example1Graph.triangleCountAt v = 0 := by
      revert v
      decide
    omega
  | succ k ih =>
    obtain ⟨hnadj, htri⟩ := ih
    have hne : (⟨0, by omega⟩ : Fin (4 + k)) ≠ ⟨2, by omega⟩ := by simp [Fin.ext_iff]
    have hseq : example1Seq (k + 1) = appendNode (example1Seq k) (example1Attach k) :=
      example1Seq_succ k
    constructor
    · rw [hseq, show (⟨0, by omega⟩ : Fin (4 + (k + 1))) = (⟨0, by omega⟩ : Fin (4 + k)).castSucc
          from rfl,
        show (⟨2, by omega⟩ : Fin (4 + (k + 1))) = (⟨2, by omega⟩ : Fin (4 + k)).castSucc
          from rfl,
        appendNode_adj_castSucc_castSucc]
      exact hnadj
    · intro v
      rw [nodeTriangleCount_eq_of_eq hseq v]
      induction v using Fin.lastCases with
      | last =>
        change nodeTriangleCount (appendNode (example1Seq k) (example1Attach k))
          (Fin.last (4 + k)) = 0
        rw [example1Attach, nodeTriangleCount_appendNode_pair_last (example1Seq k) hne,
          ite_eq_right_iff]
        intro hadj
        exact False.elim (hnadj hadj)
      | cast u =>
        rw [nodeTriangleCount_appendNode_castSucc, htri u, zero_add]
        split_ifs with hu
        · rw [example1Attach, Finset.mem_insert, Finset.mem_singleton] at hu
          have hf : (example1Attach k).filter ((example1Seq k).Adj u) = ∅ := by
            ext x
            simp only [example1Attach, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton,
              Finset.notMem_empty, iff_false, not_and]
            rintro (rfl | rfl) hadj
            · rcases hu with rfl | rfl
              · exact (example1Seq k).loopless.irrefl _ hadj
              · exact hnadj hadj.symm
            · rcases hu with rfl | rfl
              · exact hnadj hadj
              · exact (example1Seq k).loopless.irrefl _ hadj
          simp [hf]
        · rfl

/-- Example 1: every vertex in `example1Seq t` has zero triangles
(`Δ_{i, t} = 0`). -/
theorem nodeTriangleCount_example1Seq (t : ℕ) (v : Fin (4 + t)) :
    nodeTriangleCount (example1Seq t) v = 0 :=
  (example1Seq_not_adj_and_nodeTriangleCount t).2 v

/-- Example 1: every vertex in `example1Seq t` has zero clustering
coefficient (`c_{i, t} = 0`). -/
theorem vertexClusteringCoeff_example1Seq (t : ℕ) (v : Fin (4 + t)) :
    (example1Seq t).vertexClusteringCoeff v = 0 := by
  rw [vertexClusteringCoeff_eq_piecewise, nodeTriangleCount_example1Seq t v]
  split_ifs <;> simp

/-- Example 1: the mean clustering coefficient of `example1Seq t` is `0`
for all `t ≥ 0`. -/
theorem localClusteringCoeff_example1Seq (t : ℕ) :
    (example1Seq t).localClusteringCoeff = 0 := by
  rw [(example1Seq t).localClusteringCoeff_def,
    Finset.sum_eq_zero fun v _ ↦ vertexClusteringCoeff_example1Seq t v, zero_div]

/-- Boolean adjacency predicate for the chordal `4`-cycle `example2Graph`. -/
def example2AdjBool (u v : Fin 4) : Bool :=
  example1AdjBool u v || (u == 0 && v == 2) || (u == 2 && v == 0)

/-- Initial graph for Example 2: $C_4$ (`0 - 1 - 2 - 3 - 0`) with the
diagonal chord `0 - 2`. -/
def example2Graph : SimpleGraph (Fin 4) where
  Adj u v := example2AdjBool u v = true
  symm := ⟨fun u v ↦ by revert u v; decide⟩
  loopless := ⟨fun u ↦ by revert u; decide⟩

instance instDecidableRelExample2GraphAdj : DecidableRel example2Graph.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (example2AdjBool u v = true))

/-- Deterministic CA sequence for Example 2, starting from `example2Graph`
and attaching each new node to `{0, 2}`. -/
def example2Seq (t : ℕ) : SimpleGraph (Fin (4 + t)) :=
  caDeterministicSeq example2Graph example1Attach t

instance instDecidableRelExample2SeqAdj (t : ℕ) : DecidableRel (example2Seq t).Adj :=
  instDecidableRelCaDeterministicSeqAdj example2Graph example1Attach t

/-- Base step of `example2Seq`. -/
@[simp]
theorem example2Seq_zero : example2Seq 0 = example2Graph :=
  caDeterministicSeq_zero example2Graph example1Attach

/-- Inductive step of `example2Seq`. -/
@[simp]
theorem example2Seq_succ (t : ℕ) :
    example2Seq (t + 1) = appendNode (example2Seq t) (example1Attach t) :=
  caDeterministicSeq_succ example2Graph example1Attach t

private lemma degree_eq_sum_ite {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (v : V) :
    G.degree v = ∑ u : V, if G.Adj v u then 1 else 0 := by
  rw [← card_neighborFinset_eq_degree]
  have hf : G.neighborFinset v = Finset.univ.filter (G.Adj v) := by
    ext u
    simp [mem_neighborFinset]
  rw [hf, Finset.card_filter]

private lemma example2Graph_adj_iff (u v : Fin 4) :
    example2Graph.Adj u v ↔ example2AdjBool u v = true :=
  Iff.rfl

private lemma example2Graph_degree_eval (v : Fin 4) :
    example2Graph.degree v =
      (if example2AdjBool v 0 = true then 1 else 0) +
      (if example2AdjBool v 1 = true then 1 else 0) +
      (if example2AdjBool v 2 = true then 1 else 0) +
      (if example2AdjBool v 3 = true then 1 else 0) := by
  rw [degree_eq_sum_ite, Fin.sum_univ_four]
  simp only [example2Graph_adj_iff]

private lemma example2Graph_nodeTriangleCount_one :
    nodeTriangleCount example2Graph 1 = 1 := by
  have h2 := two_mul_nodeTriangleCount example2Graph 1
  have htri : example2Graph.triangleCountAt 1 = 2 := by decide
  omega

private lemma example2Graph_nodeTriangleCount_three :
    nodeTriangleCount example2Graph 3 = 1 := by
  have h2 := two_mul_nodeTriangleCount example2Graph 3
  have htri : example2Graph.triangleCountAt 3 = 2 := by decide
  omega

private lemma example2Graph_nodeTriangleCount_zero :
    nodeTriangleCount example2Graph 0 = 2 := by
  have h2 := two_mul_nodeTriangleCount example2Graph 0
  have htri : example2Graph.triangleCountAt 0 = 4 := by decide
  omega

private lemma example2Graph_nodeTriangleCount_two :
    nodeTriangleCount example2Graph 2 = 2 := by
  have h2 := two_mul_nodeTriangleCount example2Graph 2
  have htri : example2Graph.triangleCountAt 2 = 4 := by decide
  omega

private lemma example2Seq_adj_and_degrees (t : ℕ) :
    (example2Seq t).Adj ⟨0, by omega⟩ ⟨2, by omega⟩ ∧
      (example2Seq t).degree ⟨0, by omega⟩ = t + 3 ∧
      (example2Seq t).degree ⟨2, by omega⟩ = t + 3 := by
  induction t with
  | zero =>
    have hadj : (example2Seq 0).Adj ⟨0, by omega⟩ ⟨2, by omega⟩ := by
      rw [example2Seq_zero, example2Graph_adj_iff]
      decide
    have hd0 : (example2Seq 0).degree ⟨0, by omega⟩ = 3 := by
      rw [degree_eq_of_eq example2Seq_zero ⟨0, by omega⟩]
      change example2Graph.degree 0 = 3
      rw [example2Graph_degree_eval]
      decide
    have hd2 : (example2Seq 0).degree ⟨2, by omega⟩ = 3 := by
      rw [degree_eq_of_eq example2Seq_zero ⟨2, by omega⟩]
      change example2Graph.degree 2 = 3
      rw [example2Graph_degree_eval]
      decide
    exact ⟨hadj, hd0, hd2⟩
  | succ k ih =>
    obtain ⟨hadj, hd0, hd2⟩ := ih
    have hseq : example2Seq (k + 1) = appendNode (example2Seq k) (example1Attach k) :=
      example2Seq_succ k
    refine ⟨?_, ?_, ?_⟩
    · rw [hseq, show (⟨0, by omega⟩ : Fin (4 + (k + 1))) = (⟨0, by omega⟩ : Fin (4 + k)).castSucc
          from rfl,
        show (⟨2, by omega⟩ : Fin (4 + (k + 1))) = (⟨2, by omega⟩ : Fin (4 + k)).castSucc
          from rfl,
        appendNode_adj_castSucc_castSucc]
      exact hadj
    · rw [degree_eq_of_eq hseq,
        show (⟨0, by omega⟩ : Fin (4 + (k + 1))) = (⟨0, by omega⟩ : Fin (4 + k)).castSucc
          from rfl,
        degree_appendNode_castSucc]
      have hmem : (⟨0, by omega⟩ : Fin (4 + k)) ∈ example1Attach k := by
        simp [example1Attach]
      rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hmem)), hd0]
    · rw [degree_eq_of_eq hseq,
        show (⟨2, by omega⟩ : Fin (4 + (k + 1))) = (⟨2, by omega⟩ : Fin (4 + k)).castSucc
          from rfl,
        degree_appendNode_castSucc]
      have hmem : (⟨2, by omega⟩ : Fin (4 + k)) ∈ example1Attach k := by
        simp [example1Attach]
      rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hmem)), hd2]

/-- Example 2: vertex `1` has clustering coefficient `1` for all `t ≥ 0`. -/
theorem vertexClusteringCoeff_example2Seq_one (t : ℕ) :
    (example2Seq t).vertexClusteringCoeff ⟨1, by omega⟩ = 1 := by
  induction t with
  | zero =>
    have hd : example2Graph.degree 1 = 2 := by
      rw [example2Graph_degree_eval]
      decide
    rw [vertexClusteringCoeff_eq_of_eq example2Seq_zero ⟨1, by omega⟩]
    change example2Graph.vertexClusteringCoeff 1 = 1
    rw [vertexClusteringCoeff_eq_piecewise, hd, example2Graph_nodeTriangleCount_one]
    norm_num
  | succ k ih =>
    have hseq : example2Seq (k + 1) = appendNode (example2Seq k) (example1Attach k) :=
      example2Seq_succ k
    have hnmem : (⟨1, by omega⟩ : Fin (4 + k)) ∉ example1Attach k := by
      simp [example1Attach, Fin.ext_iff]
    rw [vertexClusteringCoeff_eq_of_eq hseq,
      show (⟨1, by omega⟩ : Fin (4 + (k + 1))) = (⟨1, by omega⟩ : Fin (4 + k)).castSucc from rfl,
      vertexClusteringCoeff_appendNode_castSucc_of_notMem (example2Seq k) (example1Attach k) hnmem]
    exact ih

/-- Example 2: vertex `3` has clustering coefficient `1` for all `t ≥ 0`. -/
theorem vertexClusteringCoeff_example2Seq_three (t : ℕ) :
    (example2Seq t).vertexClusteringCoeff ⟨3, by omega⟩ = 1 := by
  induction t with
  | zero =>
    have hd : example2Graph.degree 3 = 2 := by
      rw [example2Graph_degree_eval]
      decide
    rw [vertexClusteringCoeff_eq_of_eq example2Seq_zero ⟨3, by omega⟩]
    change example2Graph.vertexClusteringCoeff 3 = 1
    rw [vertexClusteringCoeff_eq_piecewise, hd, example2Graph_nodeTriangleCount_three]
    norm_num
  | succ k ih =>
    have hseq : example2Seq (k + 1) = appendNode (example2Seq k) (example1Attach k) :=
      example2Seq_succ k
    have hnmem : (⟨3, by omega⟩ : Fin (4 + k)) ∉ example1Attach k := by
      simp [example1Attach, Fin.ext_iff]
    rw [vertexClusteringCoeff_eq_of_eq hseq,
      show (⟨3, by omega⟩ : Fin (4 + (k + 1))) = (⟨3, by omega⟩ : Fin (4 + k)).castSucc from rfl,
      vertexClusteringCoeff_appendNode_castSucc_of_notMem (example2Seq k) (example1Attach k) hnmem]
    exact ih

/-- Example 2: vertex `0` has clustering coefficient `2 / (t + 3)` for all
`t ≥ 0`. -/
theorem vertexClusteringCoeff_example2Seq_zero (t : ℕ) :
    (example2Seq t).vertexClusteringCoeff ⟨0, by omega⟩ = 2 / ((t : ℝ) + 3) := by
  induction t with
  | zero =>
    have hd : example2Graph.degree 0 = 3 := by
      rw [example2Graph_degree_eval]
      decide
    rw [vertexClusteringCoeff_eq_of_eq example2Seq_zero ⟨0, by omega⟩]
    have h0 : example2Graph.vertexClusteringCoeff 0 = 2 / ((0 : ℝ) + 3) := by
      rw [vertexClusteringCoeff_eq_piecewise, hd, example2Graph_nodeTriangleCount_zero]
      norm_num
    simpa using h0
  | succ k ih =>
    have hseq : example2Seq (k + 1) = appendNode (example2Seq k) (example1Attach k) :=
      example2Seq_succ k
    have hne : (⟨0, by omega⟩ : Fin (4 + k)) ≠ ⟨2, by omega⟩ := by simp [Fin.ext_iff]
    obtain ⟨hadj, hd0, _⟩ := example2Seq_adj_and_degrees k
    rw [vertexClusteringCoeff_eq_of_eq hseq,
      show (⟨0, by omega⟩ : Fin (4 + (k + 1))) = (⟨0, by omega⟩ : Fin (4 + k)).castSucc from rfl]
    change (appendNode (example2Seq k)
        {⟨0, by omega⟩, ⟨2, by omega⟩}).vertexClusteringCoeff
      (⟨0, by omega⟩ : Fin (4 + k)).castSucc = _
    rw [vertexClusteringCoeff_appendNode_pair_adj (example2Seq k) hne hadj]
    simp only [hd0, ih]
    push_cast
    have hk3 : (k : ℝ) + 3 ≠ 0 := by positivity
    have hk4 : (k : ℝ) + 4 ≠ 0 := by positivity
    field_simp
    ring

/-- Example 2: vertex `2` has clustering coefficient `2 / (t + 3)` for all
`t ≥ 0`. -/
theorem vertexClusteringCoeff_example2Seq_two (t : ℕ) :
    (example2Seq t).vertexClusteringCoeff ⟨2, by omega⟩ = 2 / ((t : ℝ) + 3) := by
  induction t with
  | zero =>
    have hd : example2Graph.degree 2 = 3 := by
      rw [example2Graph_degree_eval]
      decide
    rw [vertexClusteringCoeff_eq_of_eq example2Seq_zero ⟨2, by omega⟩]
    have h2 : example2Graph.vertexClusteringCoeff 2 = 2 / ((0 : ℝ) + 3) := by
      rw [vertexClusteringCoeff_eq_piecewise, hd, example2Graph_nodeTriangleCount_two]
      norm_num
    simpa using h2
  | succ k ih =>
    have hseq : example2Seq (k + 1) = appendNode (example2Seq k) (example1Attach k) :=
      example2Seq_succ k
    have hne : (⟨2, by omega⟩ : Fin (4 + k)) ≠ ⟨0, by omega⟩ := by simp [Fin.ext_iff]
    obtain ⟨hadj, _, hd2⟩ := example2Seq_adj_and_degrees k
    rw [vertexClusteringCoeff_eq_of_eq hseq,
      show (⟨2, by omega⟩ : Fin (4 + (k + 1))) = (⟨2, by omega⟩ : Fin (4 + k)).castSucc from rfl]
    have hpair : example1Attach k = {⟨2, by omega⟩, ⟨0, by omega⟩} :=
      Finset.pair_comm (⟨0, by omega⟩ : Fin (4 + k)) ⟨2, by omega⟩
    rw [hpair, vertexClusteringCoeff_appendNode_pair_adj (example2Seq k) hne hadj.symm]
    simp only [hd2, ih]
    push_cast
    have hk3 : (k : ℝ) + 3 ≠ 0 := by positivity
    have hk4 : (k : ℝ) + 4 ≠ 0 := by positivity
    field_simp
    ring

/-- Example 2: every appended vertex `i ≥ 4` has clustering coefficient `1`
for all `t` with `i < 4 + t`. -/
theorem vertexClusteringCoeff_example2Seq_of_ge_four (t i : ℕ) (hi4 : 4 ≤ i) (hi : i < 4 + t) :
    (example2Seq t).vertexClusteringCoeff ⟨i, hi⟩ = 1 := by
  induction t generalizing i with
  | zero =>
    omega
  | succ k ih =>
    have hseq : example2Seq (k + 1) = appendNode (example2Seq k) (example1Attach k) :=
      example2Seq_succ k
    rw [vertexClusteringCoeff_eq_of_eq hseq]
    by_cases hik : i = 4 + k
    · subst hik
      rw [show (⟨4 + k, hi⟩ : Fin (4 + (k + 1))) = Fin.last (4 + k) from rfl]
      have hne : (⟨0, by omega⟩ : Fin (4 + k)) ≠ ⟨2, by omega⟩ := by simp [Fin.ext_iff]
      exact vertexClusteringCoeff_appendNode_pair_last_adj (example2Seq k) hne
        (example2Seq_adj_and_degrees k).1
    · have hik' : i < 4 + k := by omega
      have hnmem : (⟨i, hik'⟩ : Fin (4 + k)) ∉ example1Attach k := by
        simp only [example1Attach, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
        omega
      rw [show (⟨i, hi⟩ : Fin (4 + (k + 1))) = (⟨i, hik'⟩ : Fin (4 + k)).castSucc from rfl,
        vertexClusteringCoeff_appendNode_castSucc_of_notMem (example2Seq k) (example1Attach k)
          hnmem]
      exact ih i hi4 hik'

private lemma sum_vertexClusteringCoeff_example2Seq (t : ℕ) :
    ∑ v : Fin (4 + t), (example2Seq t).vertexClusteringCoeff v =
      4 / ((t : ℝ) + 3) + ((t : ℝ) + 2) := by
  induction t with
  | zero =>
    rw [Fin.sum_univ_four]
    have h0 := vertexClusteringCoeff_example2Seq_zero 0
    have h1 := vertexClusteringCoeff_example2Seq_one 0
    have h2 := vertexClusteringCoeff_example2Seq_two 0
    have h3 := vertexClusteringCoeff_example2Seq_three 0
    change (example2Seq 0).vertexClusteringCoeff ⟨0, by omega⟩ +
        (example2Seq 0).vertexClusteringCoeff ⟨1, by omega⟩ +
        (example2Seq 0).vertexClusteringCoeff ⟨2, by omega⟩ +
        (example2Seq 0).vertexClusteringCoeff ⟨3, by omega⟩ = _
    rw [h0, h1, h2, h3]
    norm_num
  | succ k ih =>
    have hseq : example2Seq (k + 1) = appendNode (example2Seq k) (example1Attach k) :=
      example2Seq_succ k
    have hcongr : ∑ v : Fin (4 + (k + 1)), (example2Seq (k + 1)).vertexClusteringCoeff v =
        ∑ v : Fin ((4 + k) + 1),
          (appendNode (example2Seq k) (example1Attach k)).vertexClusteringCoeff v :=
      Finset.sum_congr rfl fun v _ ↦ vertexClusteringCoeff_eq_of_eq hseq v
    rw [hcongr, Fin.sum_univ_castSucc]
    have hne : (⟨0, by omega⟩ : Fin (4 + k)) ≠ ⟨2, by omega⟩ := by simp [Fin.ext_iff]
    have hlast : (appendNode (example2Seq k) (example1Attach k)).vertexClusteringCoeff
        (Fin.last (4 + k)) = 1 :=
      vertexClusteringCoeff_appendNode_pair_last_adj (example2Seq k) hne
        (example2Seq_adj_and_degrees k).1
    have hdiff : ∑ v : Fin (4 + k),
        ((appendNode (example2Seq k) (example1Attach k)).vertexClusteringCoeff v.castSucc -
          (example2Seq k).vertexClusteringCoeff v) =
        ∑ v ∈ example1Attach k,
          ((appendNode (example2Seq k) (example1Attach k)).vertexClusteringCoeff v.castSucc -
            (example2Seq k).vertexClusteringCoeff v) := by
      refine (Finset.sum_subset (Finset.subset_univ (example1Attach k)) fun v _ hv ↦ ?_).symm
      rw [vertexClusteringCoeff_appendNode_castSucc_of_notMem (example2Seq k) (example1Attach k) hv,
        sub_self]
    have hpair : example1Attach k = {⟨0, by omega⟩, ⟨2, by omega⟩} := rfl
    rw [Finset.sum_sub_distrib, ih] at hdiff
    conv_rhs at hdiff => rw [hpair, Finset.sum_pair hne, ← hpair]
    have hc0' : (appendNode (example2Seq k) (example1Attach k)).vertexClusteringCoeff
        (⟨0, by omega⟩ : Fin (4 + k)).castSucc = 2 / ((k : ℝ) + 4) := by
      have h := vertexClusteringCoeff_example2Seq_zero (k + 1)
      rw [vertexClusteringCoeff_eq_of_eq hseq ⟨0, by omega⟩] at h
      rw [show (⟨0, by omega⟩ : Fin (4 + k)).castSucc = ⟨0, by omega⟩ from rfl, h]
      push_cast
      ring
    have hc2' : (appendNode (example2Seq k) (example1Attach k)).vertexClusteringCoeff
        (⟨2, by omega⟩ : Fin (4 + k)).castSucc = 2 / ((k : ℝ) + 4) := by
      have h := vertexClusteringCoeff_example2Seq_two (k + 1)
      rw [vertexClusteringCoeff_eq_of_eq hseq ⟨2, by omega⟩] at h
      rw [show (⟨2, by omega⟩ : Fin (4 + k)).castSucc = ⟨2, by omega⟩ from rfl, h]
      push_cast
      ring
    have hc0 : (example2Seq k).vertexClusteringCoeff ⟨0, by omega⟩ = 2 / ((k : ℝ) + 3) :=
      vertexClusteringCoeff_example2Seq_zero k
    have hc2 : (example2Seq k).vertexClusteringCoeff ⟨2, by omega⟩ = 2 / ((k : ℝ) + 3) :=
      vertexClusteringCoeff_example2Seq_two k
    rw [hc0', hc2', hc0, hc2, sub_eq_iff_eq_add] at hdiff
    rw [hdiff, hlast]
    push_cast
    ring

/-- Example 2: the mean clustering coefficient of `example2Seq t` equals
`4 / ((t + 3) * (t + 4)) + (t + 2) / (t + 4)` for all `t ≥ 0`. -/
theorem localClusteringCoeff_example2Seq (t : ℕ) :
    (example2Seq t).localClusteringCoeff =
      4 / (((t : ℝ) + 3) * ((t : ℝ) + 4)) + ((t : ℝ) + 2) / ((t : ℝ) + 4) := by
  rw [(example2Seq t).localClusteringCoeff_def, Fintype.card_fin,
    sum_vertexClusteringCoeff_example2Seq t,
    show ((4 + t : ℕ) : ℝ) = (t : ℝ) + 4 from by push_cast; ring,
    add_div, div_div]

/-- Example 2: the mean clustering coefficient of `example2Seq t` converges
to `1` as `t → ∞`. -/
theorem tendsto_localClusteringCoeff_example2Seq :
    Tendsto (fun t ↦ (example2Seq t).localClusteringCoeff) atTop (nhds 1) := by
  simp_rw [localClusteringCoeff_example2Seq]
  have h1 : Tendsto (fun t : ℕ ↦ (4 : ℝ) / (((t : ℝ) + 3) * ((t : ℝ) + 4))) atTop (nhds 0) := by
    have ha : Tendsto (fun t : ℕ ↦ (4 : ℝ) / ((t : ℝ) + 3)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hb : Tendsto (fun t : ℕ ↦ (1 : ℝ) / ((t : ℝ) + 4)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hmul : Tendsto (fun t : ℕ ↦ ((4 : ℝ) / ((t : ℝ) + 3)) * ((1 : ℝ) / ((t : ℝ) + 4)))
        atTop (nhds (0 * 0)) :=
      ha.mul hb
    rw [mul_zero] at hmul
    refine hmul.congr fun t ↦ ?_
    have ht3 : (t : ℝ) + 3 ≠ 0 := by positivity
    have ht4 : (t : ℝ) + 4 ≠ 0 := by positivity
    field_simp
  have h2 : Tendsto (fun t : ℕ ↦ ((t : ℝ) + 2) / ((t : ℝ) + 4)) atTop (nhds 1) := by
    have hev : (fun t : ℕ ↦ ((t : ℝ) + 2) / ((t : ℝ) + 4)) =ᶠ[atTop]
        fun t : ℕ ↦ (1 + (2 : ℝ) / (t : ℝ)) / (1 + (4 : ℝ) / (t : ℝ)) := by
      refine eventually_atTop.mpr ⟨1, fun t ht ↦ ?_⟩
      have ht0 : (t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp
    rw [tendsto_congr' hev]
    have hz2 : Tendsto (fun t : ℕ ↦ (2 : ℝ) / (t : ℝ)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have hz4 : Tendsto (fun t : ℕ ↦ (4 : ℝ) / (t : ℝ)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have hnum : Tendsto (fun t : ℕ ↦ (1 : ℝ) + (2 : ℝ) / (t : ℝ)) atTop (nhds (1 + 0)) :=
      tendsto_const_nhds.add hz2
    have hden : Tendsto (fun t : ℕ ↦ (1 : ℝ) + (4 : ℝ) / (t : ℝ)) atTop (nhds (1 + 0)) :=
      tendsto_const_nhds.add hz4
    simpa only [Pi.div_def, add_zero, div_one] using hnum.div hden (by norm_num)
  simpa only [zero_add] using h1.add h2

/-- Counterexample to the strict inequality `0 < C_t - C_{t+1}` printed in Appendix A.3 Eq.
`\label{s03}`: on `example1Graph` ($C_4$ with $\|V_0\| = 4 \ge 2$) and `{0, 2}`, all hypotheses
of Case (a) (`0 ≠ 2`, `¬ example1Graph.Adj 0 2`, `2 ≤ example1Graph.degree 0`, and
`2 ≤ example1Graph.degree 2`) hold, yet the single-step decrement equals `0`. -/
theorem appendixA3_strictPos_counterexample :
    (0 : Fin 4) ≠ 2 ∧ ¬ example1Graph.Adj 0 2 ∧
      2 ≤ example1Graph.degree 0 ∧ 2 ≤ example1Graph.degree 2 ∧
      example1Graph.localClusteringCoeff -
        (appendNode example1Graph {0, 2}).localClusteringCoeff = 0 := by
  have hd0 : example1Graph.degree 0 = 2 := by rw [degree_eq_sum_ite, Fin.sum_univ_four]; decide
  have hd2 : example1Graph.degree 2 = 2 := by rw [degree_eq_sum_ite, Fin.sum_univ_four]; decide
  have hC0 : example1Graph.localClusteringCoeff = 0 := by
    rw [← localClusteringCoeff_eq_of_eq example1Seq_zero]; exact localClusteringCoeff_example1Seq 0
  have hC1 : (appendNode example1Graph {0, 2}).localClusteringCoeff = 0 := by
    rw [← localClusteringCoeff_eq_of_eq (by rw [example1Seq_succ, example1Seq_zero]; rfl :
      example1Seq 1 = _)]
    exact localClusteringCoeff_example1Seq 1
  refine ⟨by decide, by decide, by omega, by omega, ?_⟩
  rw [hC0, hC1, sub_zero]

/-- Counterexample to the unshifted harmonic/logarithmic index range in Remark 1(3)
(`subsec3.2ANOR.tex`, lines 98–126): on $G_0 = K_3$ (`⊤ : SimpleGraph (Fin 3)`, satisfying
$\|V_0\| = 3 \ge 2$ and $\|\tilde{V}_0\| = 3 \ge 2$) attaching each new node to `{0, 1}`, we have
$\overline{C}_0 = 1$, $\overline{C}_1 = \frac{5}{6}$, and $\overline{C}_2 = \frac{4}{5}$, so
$|\overline{C}_1 - \overline{C}_0| = \frac{1}{6} > 0 = 3(H(1) - H(0))$ at $(t, t') = (0, 1)$, while
at $(t, t') = (1, 2)$ the denominator $t - 1$ vanishes and
$|\overline{C}_2 - \overline{C}_1| = \frac{1}{30} > 0$. -/
theorem remark1_part3_counterexample :
    let G₀ : SimpleGraph (Fin 3) := ⊤
    let W : (t : ℕ) → Finset (Fin (3 + t)) := fun _ ↦ {⟨0, by omega⟩, ⟨1, by omega⟩}
    let seq := caDeterministicSeq G₀ W
    2 ≤ Fintype.card (Fin 3) ∧
    2 ≤ (activeClusteringVertices G₀).card ∧
    (seq 0).localClusteringCoeff = 1 ∧
    (seq 1).localClusteringCoeff = 5 / 6 ∧
    (seq 2).localClusteringCoeff = 4 / 5 ∧
    3 * (shiftedHarmonic 1 - shiftedHarmonic 0) <
      |(seq 1).localClusteringCoeff - (seq 0).localClusteringCoeff| ∧
    ((1 : ℝ) - 1 = 0 ∧
      0 < |(seq 2).localClusteringCoeff - (seq 1).localClusteringCoeff|) := by
  intro G₀ W seq
  have hc0 : ∀ v : Fin 3, G₀.vertexClusteringCoeff v = 1 :=
    fun v ↦ SimpleGraph.vertexClusteringCoeff_top_fin (by norm_num) v
  have hact : activeClusteringVertices G₀ = Finset.univ := by
    ext v; simp [mem_activeClusteringVertices, hc0 v]
  have h01 : G₀.Adj 0 1 := by decide
  have hd0 : G₀.degree 0 = 2 := by decide
  have hd1 : G₀.degree 1 = 2 := by decide
  have hC0 : (seq 0).localClusteringCoeff = 1 :=
    SimpleGraph.localClusteringCoeff_top_fin (by norm_num)
  let G₁ := appendNode G₀ {0, 1}
  have hc1_0 : G₁.vertexClusteringCoeff 0 = 2 / 3 := by
    rw [show (0 : Fin 4) = (0 : Fin 3).castSucc from rfl,
      vertexClusteringCoeff_appendNode_pair_adj G₀ (by decide) h01]; simp [hd0, hc0 0]; norm_num
  have hc1_1 : G₁.vertexClusteringCoeff 1 = 2 / 3 := by
    rw [show (1 : Fin 4) = (1 : Fin 3).castSucc from rfl,
      vertexClusteringCoeff_eq_of_eq (show G₁ = appendNode G₀ {1, 0} by
        simp [G₁, Finset.pair_comm]) (1 : Fin 3).castSucc,
      vertexClusteringCoeff_appendNode_pair_adj G₀ (by decide) h01.symm]
    simp [hd1, hc0 1]; norm_num
  have hc1_2 : G₁.vertexClusteringCoeff 2 = 1 := by
    rw [show (2 : Fin 4) = (2 : Fin 3).castSucc from rfl,
      vertexClusteringCoeff_appendNode_castSucc_of_notMem G₀ {0, 1} (by decide), hc0 2]
  have hC1 : (seq 1).localClusteringCoeff = 5 / 6 := by
    change G₁.localClusteringCoeff = 5 / 6
    rw [G₁.localClusteringCoeff_def, Fintype.card_fin, Fin.sum_univ_four, hc1_0, hc1_1, hc1_2,
      show (3 : Fin 4) = Fin.last 3 from rfl,
      vertexClusteringCoeff_appendNode_pair_last_adj G₀ (by decide) h01]; norm_num
  let G₂ := appendNode G₁ {0, 1}
  have h01' : G₁.Adj 0 1 :=
    (appendNode_adj_castSucc_castSucc G₀ {0, 1} (0 : Fin 3) (1 : Fin 3)).mpr h01
  have hd1_0 : G₁.degree 0 = 3 := by
    rw [show (0 : Fin 4) = (0 : Fin 3).castSucc from rfl, degree_appendNode_castSucc]; simp [hd0]
  have hd1_1 : G₁.degree 1 = 3 := by
    rw [show (1 : Fin 4) = (1 : Fin 3).castSucc from rfl, degree_appendNode_castSucc]; simp [hd1]
  have hc2_0 : G₂.vertexClusteringCoeff 0 = 1 / 2 := by
    rw [show (0 : Fin 5) = (0 : Fin 4).castSucc from rfl,
      vertexClusteringCoeff_appendNode_pair_adj G₁ (by decide) h01']; simp [hd1_0, hc1_0]; norm_num
  have hc2_1 : G₂.vertexClusteringCoeff 1 = 1 / 2 := by
    rw [show (1 : Fin 5) = (1 : Fin 4).castSucc from rfl,
      vertexClusteringCoeff_eq_of_eq (show G₂ = appendNode G₁ {1, 0} by
        simp [G₂, Finset.pair_comm]) (1 : Fin 4).castSucc,
      vertexClusteringCoeff_appendNode_pair_adj G₁ (by decide) h01'.symm]
    simp [hd1_1, hc1_1]; norm_num
  have hc2_2 : G₂.vertexClusteringCoeff 2 = 1 := by
    rw [show (2 : Fin 5) = (2 : Fin 4).castSucc from rfl,
      vertexClusteringCoeff_appendNode_castSucc_of_notMem G₁ {0, 1} (by decide), hc1_2]
  have hc2_3 : G₂.vertexClusteringCoeff 3 = 1 := by
    rw [show (3 : Fin 5) = (3 : Fin 4).castSucc from rfl,
      vertexClusteringCoeff_appendNode_castSucc_of_notMem G₁ {0, 1} (by decide),
      show (3 : Fin 4) = Fin.last 3 from rfl,
      vertexClusteringCoeff_appendNode_pair_last_adj G₀ (by decide) h01]
  have hC2 : (seq 2).localClusteringCoeff = 4 / 5 := by
    change G₂.localClusteringCoeff = 4 / 5
    rw [G₂.localClusteringCoeff_def, Fintype.card_fin, Fin.sum_univ_five, hc2_0, hc2_1, hc2_2,
      hc2_3, show (4 : Fin 5) = Fin.last 4 from rfl,
      vertexClusteringCoeff_appendNode_pair_last_adj G₁ (by decide) h01']; norm_num
  refine ⟨by simp, by rw [hact, Finset.card_univ, Fintype.card_fin]; omega, hC0, hC1, hC2,
    by rw [shiftedHarmonic_one, shiftedHarmonic_zero, hC1, hC0]; norm_num,
    ⟨sub_self 1, by rw [hC2, hC1]; norm_num⟩⟩

end Examples1And2
end Papers.arxiv_2403_00551
