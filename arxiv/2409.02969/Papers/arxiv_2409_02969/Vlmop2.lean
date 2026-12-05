module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Xiaoyuan Zhang, Liang Zhao,
Yingying Yu, Xi Lin, Yifan Chen, Han Zhao, and Qingfu Zhang, "LibMOON: A
Gradient-based MultiObjective OptimizatioN Library in PyTorch",
arXiv:2409.02969 (v1), https://arxiv.org/abs/2409.02969. Original paper
copyright (c) 2024 the author(s), licensed under Creative Commons Attribution
4.0 International (CC BY 4.0, https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See
Papers/arxiv_2409_02969/README.md.
-/

public import Papers.arxiv_2409_02969.Aggregation

import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# The VLMOP2 Synthetic Benchmark Problem and Non-Convex Pareto Front Analysis

This module formalizes the VLMOP2 synthetic multiobjective benchmark problem and the theoretical
analysis of finite Pareto solvers and Pareto set learning from Sections 4.1 and 4.2
(`\label{sec:results}`, lines 397–495) of `arXiv:2409.02969v1` (*LibMOON: A Gradient-based
MultiObjective OptimizatioN Library in PyTorch*):

- **VLMOP2 objective functions and diagonal parameterization (`vlmop2F1`, `vlmop2F2`, `vlmop2Obj`,
  `vlmop2Diag`, Section 4.1, line 398)**:
  For dimension $n \in \mathbb{N}$ and decision vector $\theta \in \mathbb{R}^n$,
  $$f_1(\theta) = 1 - \exp\!\left(-\sum_{i=1}^n \left(\theta_i - \frac{1}{\sqrt{n}}\right)^2\right),
    \qquad
    f_2(\theta)
      = 1 - \exp\!\left(-\sum_{i=1}^n \left(\theta_i + \frac{1}{\sqrt{n}}\right)^2\right).$$
  We establish the range bounds $0 \le f_k(\theta) < 1$, reflection symmetry
  $f_1(-\theta) = f_2(\theta)$ and $f_2(-\theta) = f_1(\theta)$, the diagonal line parameterization
  `vlmop2Diag n t := fun _ ↦ t / √n`, and closed-form diagonal evaluations for $n > 0$:
  $f_1(\mathrm{diag}(t)) = 1 - \exp(-(t - 1)^2)$ and
  $f_2(\mathrm{diag}(t)) = 1 - \exp(-(t + 1)^2)$, including the endpoints $t = \pm 1$ and center
  $t = 0$.
- **Orthogonal diagonal projection and exact global Pareto set characterization
  (`vlmop2MeanCoord`, `isEfficient_vlmop2Obj_iff`, `isWeaklyEfficient_vlmop2Obj_iff`,
  `paretoSet_vlmop2Obj_eq`)**:
  Defining the normalized mean coordinate
  $\bar{t}(\theta) = (\sum_{i=1}^n \theta_i) / \sqrt{n}$, we prove the exact orthogonal
  sum-of-squares decomposition
  $$\sum_{i=1}^n \left(\theta_i \mp \frac{1}{\sqrt{n}}\right)^2
    = (\bar{t}(\theta) \mp 1)^2
      + \sum_{i=1}^n \left(\theta_i - \frac{\bar{t}(\theta)}{\sqrt{n}}\right)^2.$$
  Consequently, projecting any off-diagonal decision $\theta$ onto
  `vlmop2Diag n (vlmop2MeanCoord n θ)` strongly dominates $\theta$ in both objectives, while any
  diagonal point with $t > 1$ (resp. $t < -1$) is strongly dominated by the endpoint $t = 1$ (resp.
  $t = -1$). Conversely, every diagonal point with $t \in [-1, 1]$ is strictly Pareto optimal on
  $\mathbb{R}^n$, yielding the exact global characterizations
  $$\mathrm{PS}(\mathrm{VLMOP2}) = \mathrm{WPS}(\mathrm{VLMOP2})
    = \left\{\left(\frac{t}{\sqrt{n}}, \dots, \frac{t}{\sqrt{n}}\right)
      \;\middle|\; t \in [-1, 1]\right\}.$$
- **Analytical proof of Pareto-front non-convexity, failure of Linear Scalarization (`Agg-LS`), and
  exact recovery by Tchebycheff (`Agg-Tche`, Sections 4.1–4.2, lines 398, 448, 450, 480–483)**:
  We prove $e^{-1} < 1/2$, so at the center Pareto solution $t = 0$, the midpoint of the two
  endpoint objective vectors $\frac{1}{2} L(\mathrm{diag}(-1)) + \frac{1}{2} L(\mathrm{diag}(1))
  = \left(\frac{1 - e^{-4}}{2}, \frac{1 - e^{-4}}{2}\right)$ strongly dominates
  $L(\mathrm{diag}(0)) = (1 - e^{-1}, 1 - e^{-1})$. As a consequence, for every nonnegative nonzero
  preference vector $\lambda \in \mathbb{R}^2$ (in particular every $\lambda \in \Delta_2$ and every
  $\lambda \in \Delta_2^\circ$), `vlmop2Diag n 0` fails to minimize `lsAgg lam (vlmop2Obj n)` on
  $\mathbb{R}^n$ (`not_isMinOn_lsAgg_vlmop2Diag_zero`). By contrast, every interior Pareto solution
  `vlmop2Diag n t` with $t \in (-1, 1)$ is an exact global minimizer of Tchebycheff scalarization
  `tcheAgg lam 0 (vlmop2Obj n)` with reciprocal preference weights
  $\lambda_i = 1 / f_i(\mathrm{diag}(t)) > 0$ (`isMinOn_tcheAgg_inv_vlmop2Diag`,
  `exists_pos_weights_isMinOn_tcheAgg_vlmop2Diag`).

## Main declarations

- `Papers.arxiv_2409_02969.vlmop2F1`, `Papers.arxiv_2409_02969.vlmop2F2`,
  `Papers.arxiv_2409_02969.vlmop2Obj`, `Papers.arxiv_2409_02969.vlmop2F1_nonneg`,
  `Papers.arxiv_2409_02969.vlmop2F1_lt_one`, `Papers.arxiv_2409_02969.vlmop2F2_nonneg`,
  `Papers.arxiv_2409_02969.vlmop2F2_lt_one`, `Papers.arxiv_2409_02969.vlmop2F1_neg`,
  `Papers.arxiv_2409_02969.vlmop2F2_neg`.
- `Papers.arxiv_2409_02969.vlmop2Diag`, `Papers.arxiv_2409_02969.sum_sub_sq_vlmop2Diag`,
  `Papers.arxiv_2409_02969.sum_add_sq_vlmop2Diag`,
  `Papers.arxiv_2409_02969.vlmop2F1_vlmop2Diag`,
  `Papers.arxiv_2409_02969.vlmop2F2_vlmop2Diag`,
  `Papers.arxiv_2409_02969.vlmop2F1_vlmop2Diag_one`,
  `Papers.arxiv_2409_02969.vlmop2F2_vlmop2Diag_one`,
  `Papers.arxiv_2409_02969.vlmop2F1_vlmop2Diag_neg_one`,
  `Papers.arxiv_2409_02969.vlmop2F2_vlmop2Diag_neg_one`,
  `Papers.arxiv_2409_02969.vlmop2F1_vlmop2Diag_zero`,
  `Papers.arxiv_2409_02969.vlmop2F2_vlmop2Diag_zero`.
- `Papers.arxiv_2409_02969.vlmop2MeanCoord`,
  `Papers.arxiv_2409_02969.sum_sub_sq_eq_vlmop2MeanCoord_add`,
  `Papers.arxiv_2409_02969.sum_add_sq_eq_vlmop2MeanCoord_add`,
  `Papers.arxiv_2409_02969.vlmop2Obj_vlmop2Diag_le`,
  `Papers.arxiv_2409_02969.vlmop2Obj_vlmop2Diag_lt_of_ne_vlmop2Diag`,
  `Papers.arxiv_2409_02969.stronglyDominates_vlmop2Obj_one_of_one_lt`,
  `Papers.arxiv_2409_02969.stronglyDominates_vlmop2Obj_neg_one_of_lt_neg_one`.
- `Papers.arxiv_2409_02969.eq_vlmop2Diag_of_vlmop2Obj_le`,
  `Papers.arxiv_2409_02969.isEfficient_vlmop2Diag`,
  `Papers.arxiv_2409_02969.isEfficient_vlmop2Obj_iff`,
  `Papers.arxiv_2409_02969.isWeaklyEfficient_vlmop2Obj_iff`,
  `Papers.arxiv_2409_02969.paretoSet_vlmop2Obj_eq`,
  `Papers.arxiv_2409_02969.weakParetoSet_vlmop2Obj_eq`.
- `Papers.arxiv_2409_02969.exp_neg_one_lt_half`,
  `Papers.arxiv_2409_02969.half_lt_one_sub_exp_neg_one`,
  `Papers.arxiv_2409_02969.vlmop2_midpoint_strictly_above_chord`,
  `Papers.arxiv_2409_02969.stronglyDominates_midpoint_vlmop2Obj_zero`,
  `Papers.arxiv_2409_02969.not_isMinOn_lsAgg_vlmop2Diag_zero`,
  `Papers.arxiv_2409_02969.not_isMinOn_lsAgg_vlmop2Diag_zero_of_stdSimplexSet`,
  `Papers.arxiv_2409_02969.not_isMinOn_lsAgg_vlmop2Diag_zero_of_posSimplexSet`,
  `Papers.arxiv_2409_02969.isMinOn_tcheAgg_inv_vlmop2Diag`,
  `Papers.arxiv_2409_02969.exists_pos_weights_isMinOn_tcheAgg_vlmop2Diag`,
  `Papers.arxiv_2409_02969.exists_posSimplexSet_isMinOn_tcheAgg_vlmop2Diag`.

## Source correspondence

Anchored to `main.tex`:
- Section 4.1 (`\label{sec:results}`, line 398): `vlmop2F1`, `vlmop2F2`, `vlmop2Obj`, `vlmop2Diag`,
  `vlmop2MeanCoord`, `isEfficient_vlmop2Diag`, `isEfficient_vlmop2Obj_iff`,
  `isWeaklyEfficient_vlmop2Obj_iff`, `paretoSet_vlmop2Obj_eq`, `weakParetoSet_vlmop2Obj_eq`.
- Section 4.1 (lines 398, 448) and Section 4.2 (line 480): `exp_neg_one_lt_half`,
  `half_lt_one_sub_exp_neg_one`, `vlmop2_midpoint_strictly_above_chord`,
  `stronglyDominates_midpoint_vlmop2Obj_zero`, `not_isMinOn_lsAgg_vlmop2Diag_zero`,
  `not_isMinOn_lsAgg_vlmop2Diag_zero_of_stdSimplexSet`,
  `not_isMinOn_lsAgg_vlmop2Diag_zero_of_posSimplexSet`.
- Section 4.1 (lines 450, 455) and Section 4.2 (lines 481–483):
  `isMinOn_tcheAgg_inv_vlmop2Diag`, `exists_pos_weights_isMinOn_tcheAgg_vlmop2Diag`,
  `exists_posSimplexSet_isMinOn_tcheAgg_vlmop2Diag`, `isMinOn_mtcheAgg_vlmop2Diag`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2409_02969

open Multiobjective

/-! ### VLMOP2 objective functions and diagonal solution family -/

section ObjectivesAndDiagonal

/-- First objective function of the $n$-dimensional VLMOP2 problem (Section 4.1, line 398):
`vlmop2F1 n θ := 1 - exp (- ∑ i : Fin n, (θ i - 1 / √n) ^ 2)`. -/
noncomputable def vlmop2F1 (n : ℕ) (θ : Fin n → ℝ) : ℝ :=
  1 - Real.exp (- ∑ i : Fin n, (θ i - 1 / Real.sqrt (n : ℝ)) ^ 2)

/-- Definitional equality for `Papers.arxiv_2409_02969.vlmop2F1`. -/
theorem vlmop2F1_def (n : ℕ) (θ : Fin n → ℝ) :
    vlmop2F1 n θ = 1 - Real.exp (- ∑ i : Fin n, (θ i - 1 / Real.sqrt (n : ℝ)) ^ 2) := by rfl

/-- Evaluation lemma for `Papers.arxiv_2409_02969.vlmop2F1`. -/
@[simp, grind =]
theorem vlmop2F1_apply (n : ℕ) (θ : Fin n → ℝ) :
    vlmop2F1 n θ = 1 - Real.exp (- ∑ i : Fin n, (θ i - 1 / Real.sqrt (n : ℝ)) ^ 2) := by rfl

/-- Second objective function of the $n$-dimensional VLMOP2 problem (Section 4.1, line 398):
`vlmop2F2 n θ := 1 - exp (- ∑ i : Fin n, (θ i + 1 / √n) ^ 2)`. -/
noncomputable def vlmop2F2 (n : ℕ) (θ : Fin n → ℝ) : ℝ :=
  1 - Real.exp (- ∑ i : Fin n, (θ i + 1 / Real.sqrt (n : ℝ)) ^ 2)

/-- Definitional equality for `Papers.arxiv_2409_02969.vlmop2F2`. -/
theorem vlmop2F2_def (n : ℕ) (θ : Fin n → ℝ) :
    vlmop2F2 n θ = 1 - Real.exp (- ∑ i : Fin n, (θ i + 1 / Real.sqrt (n : ℝ)) ^ 2) := by rfl

/-- Evaluation lemma for `Papers.arxiv_2409_02969.vlmop2F2`. -/
@[simp, grind =]
theorem vlmop2F2_apply (n : ℕ) (θ : Fin n → ℝ) :
    vlmop2F2 n θ = 1 - Real.exp (- ∑ i : Fin n, (θ i + 1 / Real.sqrt (n : ℝ)) ^ 2) := by rfl

/-- Bi-objective vector map `vlmop2Obj n θ := ![vlmop2F1 n θ, vlmop2F2 n θ]` of the $n$-dimensional
VLMOP2 problem (Section 4.1, line 398). -/
noncomputable def vlmop2Obj (n : ℕ) (θ : Fin n → ℝ) : Fin 2 → ℝ :=
  ![vlmop2F1 n θ, vlmop2F2 n θ]

/-- Definitional equality for `Papers.arxiv_2409_02969.vlmop2Obj`. -/
theorem vlmop2Obj_def (n : ℕ) (θ : Fin n → ℝ) :
    vlmop2Obj n θ = ![vlmop2F1 n θ, vlmop2F2 n θ] := by rfl

/-- Evaluation lemma for `Papers.arxiv_2409_02969.vlmop2Obj`. -/
@[simp, grind =]
theorem vlmop2Obj_apply (n : ℕ) (θ : Fin n → ℝ) :
    vlmop2Obj n θ = ![vlmop2F1 n θ, vlmop2F2 n θ] := by rfl

/-- First coordinate projection `vlmop2Obj n θ 0 = vlmop2F1 n θ`. -/
theorem vlmop2Obj_zero (n : ℕ) (θ : Fin n → ℝ) :
    vlmop2Obj n θ 0 = vlmop2F1 n θ := by rfl

/-- Second coordinate projection `vlmop2Obj n θ 1 = vlmop2F2 n θ`. -/
theorem vlmop2Obj_one (n : ℕ) (θ : Fin n → ℝ) :
    vlmop2Obj n θ 1 = vlmop2F2 n θ := by rfl

/-- `vlmop2F1 n θ` is always nonnegative. -/
theorem vlmop2F1_nonneg (n : ℕ) (θ : Fin n → ℝ) : 0 ≤ vlmop2F1 n θ := by
  rw [vlmop2F1_apply, sub_nonneg, Real.exp_le_one_iff, Left.neg_nonpos_iff]
  exact Finset.sum_nonneg fun i _ ↦ sq_nonneg _

/-- `vlmop2F1 n θ` is strictly bounded above by `1`. -/
theorem vlmop2F1_lt_one (n : ℕ) (θ : Fin n → ℝ) : vlmop2F1 n θ < 1 := by
  rw [vlmop2F1_apply]
  exact sub_lt_self 1 (Real.exp_pos _)

/-- `vlmop2F2 n θ` is always nonnegative. -/
theorem vlmop2F2_nonneg (n : ℕ) (θ : Fin n → ℝ) : 0 ≤ vlmop2F2 n θ := by
  rw [vlmop2F2_apply, sub_nonneg, Real.exp_le_one_iff, Left.neg_nonpos_iff]
  exact Finset.sum_nonneg fun i _ ↦ sq_nonneg _

/-- `vlmop2F2 n θ` is strictly bounded above by `1`. -/
theorem vlmop2F2_lt_one (n : ℕ) (θ : Fin n → ℝ) : vlmop2F2 n θ < 1 := by
  rw [vlmop2F2_apply]
  exact sub_lt_self 1 (Real.exp_pos _)

/-- Both coordinates of `vlmop2Obj n θ` are nonnegative. -/
theorem vlmop2Obj_nonneg (n : ℕ) (θ : Fin n → ℝ) (i : Fin 2) : 0 ≤ vlmop2Obj n θ i := by
  fin_cases i
  · exact vlmop2F1_nonneg n θ
  · exact vlmop2F2_nonneg n θ

/-- Both coordinates of `vlmop2Obj n θ` are strictly less than `1`. -/
theorem vlmop2Obj_lt_one (n : ℕ) (θ : Fin n → ℝ) (i : Fin 2) : vlmop2Obj n θ i < 1 := by
  fin_cases i
  · exact vlmop2F1_lt_one n θ
  · exact vlmop2F2_lt_one n θ

/-- Reflection symmetry exchanging `vlmop2F1` and `vlmop2F2`: `vlmop2F1 n (-θ) = vlmop2F2 n θ`. -/
theorem vlmop2F1_neg (n : ℕ) (θ : Fin n → ℝ) : vlmop2F1 n (-θ) = vlmop2F2 n θ := by
  simp only [vlmop2F1_apply, vlmop2F2_apply, Pi.neg_apply]
  congr 3
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- Reflection symmetry exchanging `vlmop2F2` and `vlmop2F1`: `vlmop2F2 n (-θ) = vlmop2F1 n θ`. -/
theorem vlmop2F2_neg (n : ℕ) (θ : Fin n → ℝ) : vlmop2F2 n (-θ) = vlmop2F1 n θ := by
  simp only [vlmop2F1_apply, vlmop2F2_apply, Pi.neg_apply]
  congr 3
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- Diagonal decision vector `vlmop2Diag n t := fun _ ↦ t / √n` parameterizing the main diagonal of
$\mathbb{R}^n$ in units of $1 / \sqrt{n}$. -/
noncomputable def vlmop2Diag (n : ℕ) (t : ℝ) : Fin n → ℝ :=
  fun _ ↦ t / Real.sqrt (n : ℝ)

/-- Definitional equality for `Papers.arxiv_2409_02969.vlmop2Diag`. -/
theorem vlmop2Diag_def (n : ℕ) (t : ℝ) :
    vlmop2Diag n t = fun _ ↦ t / Real.sqrt (n : ℝ) := by rfl

/-- Coordinate evaluation lemma for `Papers.arxiv_2409_02969.vlmop2Diag`. -/
@[simp, grind =]
theorem vlmop2Diag_apply (n : ℕ) (t : ℝ) (i : Fin n) :
    vlmop2Diag n t i = t / Real.sqrt (n : ℝ) := by rfl

/-- At `t = 0`, `vlmop2Diag n 0` is the zero vector `0 : Fin n → ℝ`. -/
@[simp]
theorem vlmop2Diag_zero (n : ℕ) : vlmop2Diag n 0 = 0 := by
  ext i
  simp only [vlmop2Diag_apply, zero_div, Pi.zero_apply]

/-- Negating the diagonal parameter `t` negates the diagonal vector `vlmop2Diag n t`. -/
theorem vlmop2Diag_neg (n : ℕ) (t : ℝ) : vlmop2Diag n (-t) = -vlmop2Diag n t := by
  ext i
  simp only [vlmop2Diag_apply, neg_div, Pi.neg_apply]

/-- For `0 < n`, the diagonal parameterization `vlmop2Diag n : ℝ → (Fin n → ℝ)` is injective. -/
theorem vlmop2Diag_injective {n : ℕ} (hn : 0 < n) : Function.Injective (vlmop2Diag n) := by
  intro t₁ t₂ h
  have h0 := congrFun h ⟨0, hn⟩
  simp only [vlmop2Diag_apply] at h0
  have hsqrt_ne : Real.sqrt (n : ℝ) ≠ 0 :=
    Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr hn)
  exact (div_left_inj₀ hsqrt_ne).mp h0

/-- For `0 < n`, the shifted squared distance sum along `vlmop2Diag n t` satisfies
`∑ i : Fin n, (vlmop2Diag n t i - c / √n) ^ 2 = (t - c) ^ 2`. -/
theorem sum_sub_div_sqrt_sq_vlmop2Diag {n : ℕ} (hn : 0 < n) (t c : ℝ) :
    (∑ i : Fin n, (vlmop2Diag n t i - c / Real.sqrt (n : ℝ)) ^ 2) = (t - c) ^ 2 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hsq : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt hn_pos.le
  simp only [vlmop2Diag_apply, ← sub_div, div_pow, hsq, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_div_cancel₀ _ hn_pos.ne']

/-- Closed-form sum of squares for the first VLMOP2 objective on the diagonal (`0 < n`):
`∑ i : Fin n, (vlmop2Diag n t i - 1 / √n) ^ 2 = (t - 1) ^ 2`. -/
theorem sum_sub_sq_vlmop2Diag {n : ℕ} (hn : 0 < n) (t : ℝ) :
    (∑ i : Fin n, (vlmop2Diag n t i - 1 / Real.sqrt (n : ℝ)) ^ 2) = (t - 1) ^ 2 :=
  sum_sub_div_sqrt_sq_vlmop2Diag hn t 1

/-- Closed-form sum of squares for the second VLMOP2 objective on the diagonal (`0 < n`):
`∑ i : Fin n, (vlmop2Diag n t i + 1 / √n) ^ 2 = (t + 1) ^ 2`. -/
theorem sum_add_sq_vlmop2Diag {n : ℕ} (hn : 0 < n) (t : ℝ) :
    (∑ i : Fin n, (vlmop2Diag n t i + 1 / Real.sqrt (n : ℝ)) ^ 2) = (t + 1) ^ 2 := by
  simpa only [sub_neg_eq_add, neg_div] using sum_sub_div_sqrt_sq_vlmop2Diag hn t (-1)

/-- Closed-form evaluation of `vlmop2F1` on the diagonal (`0 < n`):
`vlmop2F1 n (vlmop2Diag n t) = 1 - exp (- (t - 1) ^ 2)`. -/
theorem vlmop2F1_vlmop2Diag {n : ℕ} (hn : 0 < n) (t : ℝ) :
    vlmop2F1 n (vlmop2Diag n t) = 1 - Real.exp (- (t - 1) ^ 2) := by
  rw [vlmop2F1_apply, sum_sub_sq_vlmop2Diag hn]

/-- Closed-form evaluation of `vlmop2F2` on the diagonal (`0 < n`):
`vlmop2F2 n (vlmop2Diag n t) = 1 - exp (- (t + 1) ^ 2)`. -/
theorem vlmop2F2_vlmop2Diag {n : ℕ} (hn : 0 < n) (t : ℝ) :
    vlmop2F2 n (vlmop2Diag n t) = 1 - Real.exp (- (t + 1) ^ 2) := by
  rw [vlmop2F2_apply, sum_add_sq_vlmop2Diag hn]

/-- Evaluation of `vlmop2F1` at the upper diagonal endpoint `t = 1` (`0 < n`):
`vlmop2F1 n (vlmop2Diag n 1) = 0`. -/
theorem vlmop2F1_vlmop2Diag_one {n : ℕ} (hn : 0 < n) :
    vlmop2F1 n (vlmop2Diag n 1) = 0 := by
  rw [vlmop2F1_vlmop2Diag hn]
  norm_num

/-- Evaluation of `vlmop2F2` at the upper diagonal endpoint `t = 1` (`0 < n`):
`vlmop2F2 n (vlmop2Diag n 1) = 1 - exp (-4)`. -/
theorem vlmop2F2_vlmop2Diag_one {n : ℕ} (hn : 0 < n) :
    vlmop2F2 n (vlmop2Diag n 1) = 1 - Real.exp (-4) := by
  rw [vlmop2F2_vlmop2Diag hn]
  norm_num

/-- Evaluation of `vlmop2F1` at the lower diagonal endpoint `t = -1` (`0 < n`):
`vlmop2F1 n (vlmop2Diag n (-1)) = 1 - exp (-4)`. -/
theorem vlmop2F1_vlmop2Diag_neg_one {n : ℕ} (hn : 0 < n) :
    vlmop2F1 n (vlmop2Diag n (-1)) = 1 - Real.exp (-4) := by
  rw [vlmop2F1_vlmop2Diag hn]
  norm_num

/-- Evaluation of `vlmop2F2` at the lower diagonal endpoint `t = -1` (`0 < n`):
`vlmop2F2 n (vlmop2Diag n (-1)) = 0`. -/
theorem vlmop2F2_vlmop2Diag_neg_one {n : ℕ} (hn : 0 < n) :
    vlmop2F2 n (vlmop2Diag n (-1)) = 0 := by
  rw [vlmop2F2_vlmop2Diag hn]
  norm_num

/-- Evaluation of `vlmop2F1` at the center diagonal point `t = 0` (`0 < n`):
`vlmop2F1 n (vlmop2Diag n 0) = 1 - exp (-1)`. -/
theorem vlmop2F1_vlmop2Diag_zero {n : ℕ} (hn : 0 < n) :
    vlmop2F1 n (vlmop2Diag n 0) = 1 - Real.exp (-1) := by
  rw [vlmop2F1_vlmop2Diag hn]
  norm_num

/-- Evaluation of `vlmop2F2` at the center diagonal point `t = 0` (`0 < n`):
`vlmop2F2 n (vlmop2Diag n 0) = 1 - exp (-1)`. -/
theorem vlmop2F2_vlmop2Diag_zero {n : ℕ} (hn : 0 < n) :
    vlmop2F2 n (vlmop2Diag n 0) = 1 - Real.exp (-1) := by
  rw [vlmop2F2_vlmop2Diag hn]
  norm_num

/-- For `0 < n` and `t ≠ 1`, `vlmop2F1 n (vlmop2Diag n t)` is strictly positive. -/
theorem vlmop2F1_vlmop2Diag_pos {n : ℕ} (hn : 0 < n) {t : ℝ} (ht : t ≠ 1) :
    0 < vlmop2F1 n (vlmop2Diag n t) := by
  rw [vlmop2F1_vlmop2Diag hn, sub_pos, Real.exp_lt_one_iff, neg_lt_zero]
  exact sq_pos_of_ne_zero (sub_ne_zero.mpr ht)

/-- For `0 < n` and `t ≠ -1`, `vlmop2F2 n (vlmop2Diag n t)` is strictly positive. -/
theorem vlmop2F2_vlmop2Diag_pos {n : ℕ} (hn : 0 < n) {t : ℝ} (ht : t ≠ -1) :
    0 < vlmop2F2 n (vlmop2Diag n t) := by
  rw [vlmop2F2_vlmop2Diag hn, sub_pos, Real.exp_lt_one_iff, neg_lt_zero]
  exact sq_pos_of_ne_zero (by intro h; apply ht; linarith)

/-- For `0 < n` and `t ∈ Set.Ioo (-1 : ℝ) 1`, both coordinates of `vlmop2Obj n (vlmop2Diag n t)` are
strictly positive. -/
theorem vlmop2Obj_vlmop2Diag_pos {n : ℕ} (hn : 0 < n) {t : ℝ}
    (ht : t ∈ Set.Ioo (-1 : ℝ) 1) (i : Fin 2) :
    0 < vlmop2Obj n (vlmop2Diag n t) i := by
  fin_cases i
  · exact vlmop2F1_vlmop2Diag_pos hn ht.2.ne
  · exact vlmop2F2_vlmop2Diag_pos hn ht.1.ne'

end ObjectivesAndDiagonal

/-! ### Orthogonal projection onto the diagonal and exact global Pareto set -/

section OrthogonalProjectionAndParetoSet

/-- Normalized mean coordinate `vlmop2MeanCoord n θ := (∑ i : Fin n, θ i) / √n`, the coordinate of
the orthogonal projection of `θ` onto the diagonal line `t ↦ vlmop2Diag n t`. -/
noncomputable def vlmop2MeanCoord (n : ℕ) (θ : Fin n → ℝ) : ℝ :=
  (∑ i : Fin n, θ i) / Real.sqrt (n : ℝ)

/-- Definitional equality for `Papers.arxiv_2409_02969.vlmop2MeanCoord`. -/
theorem vlmop2MeanCoord_def (n : ℕ) (θ : Fin n → ℝ) :
    vlmop2MeanCoord n θ = (∑ i : Fin n, θ i) / Real.sqrt (n : ℝ) := by rfl

/-- Evaluation lemma for `Papers.arxiv_2409_02969.vlmop2MeanCoord`. -/
@[simp, grind =]
theorem vlmop2MeanCoord_apply (n : ℕ) (θ : Fin n → ℝ) :
    vlmop2MeanCoord n θ = (∑ i : Fin n, θ i) / Real.sqrt (n : ℝ) := by rfl

/-- For `0 < n`, `vlmop2MeanCoord n` is a left inverse to `vlmop2Diag n`. -/
theorem vlmop2MeanCoord_vlmop2Diag {n : ℕ} (hn : 0 < n) (t : ℝ) :
    vlmop2MeanCoord n (vlmop2Diag n t) = t := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hsq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
  simp only [vlmop2MeanCoord_apply, vlmop2Diag_apply, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  rw [mul_div_assoc', div_div, hsq, mul_div_cancel_left₀ _ hn_pos.ne']

/-- For `0 < n`, the residuals `θ i - vlmop2Diag n (vlmop2MeanCoord n θ) i` sum to zero. -/
theorem sum_sub_vlmop2Diag_vlmop2MeanCoord {n : ℕ} (hn : 0 < n) (θ : Fin n → ℝ) :
    (∑ i : Fin n, (θ i - vlmop2Diag n (vlmop2MeanCoord n θ) i)) = 0 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hsq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
  simp only [vlmop2Diag_apply, vlmop2MeanCoord_apply, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, div_div, hsq]
  rw [mul_div_cancel₀ _ hn_pos.ne', sub_self]

/-- General orthogonal sum-of-squares decomposition along the diagonal line (`0 < n`): for any shift
`c : ℝ`,
`∑ i : Fin n, (θ i - c / √n) ^ 2 = (vlmop2MeanCoord n θ - c) ^ 2 +`
`∑ i : Fin n, (θ i - vlmop2Diag n (vlmop2MeanCoord n θ) i) ^ 2`. -/
theorem sum_sub_div_sqrt_sq_eq_vlmop2MeanCoord_add {n : ℕ} (hn : 0 < n) (θ : Fin n → ℝ) (c : ℝ) :
    (∑ i : Fin n, (θ i - c / Real.sqrt (n : ℝ)) ^ 2) =
      (vlmop2MeanCoord n θ - c) ^ 2 +
        ∑ i : Fin n, (θ i - vlmop2Diag n (vlmop2MeanCoord n θ) i) ^ 2 := by
  have hterm :
      ∀ i : Fin n,
        (θ i - c / Real.sqrt (n : ℝ)) ^ 2 =
          ((vlmop2Diag n (vlmop2MeanCoord n θ) i - c / Real.sqrt (n : ℝ)) ^ 2 +
            2 * ((vlmop2MeanCoord n θ - c) / Real.sqrt (n : ℝ)) *
              (θ i - vlmop2Diag n (vlmop2MeanCoord n θ) i)) +
            (θ i - vlmop2Diag n (vlmop2MeanCoord n θ) i) ^ 2 := by
    intro i
    simp only [vlmop2Diag_apply, sub_div]
    ring
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [sum_sub_vlmop2Diag_vlmop2MeanCoord hn θ, mul_zero, add_zero,
    sum_sub_div_sqrt_sq_vlmop2Diag hn (vlmop2MeanCoord n θ) c]

/-- **Orthogonal sum-of-squares decomposition for `vlmop2F1`** (`0 < n`):
`∑ i : Fin n, (θ i - 1 / √n) ^ 2 = (vlmop2MeanCoord n θ - 1) ^ 2 +`
`∑ i : Fin n, (θ i - vlmop2Diag n (vlmop2MeanCoord n θ) i) ^ 2`. -/
theorem sum_sub_sq_eq_vlmop2MeanCoord_add {n : ℕ} (hn : 0 < n) (θ : Fin n → ℝ) :
    (∑ i : Fin n, (θ i - 1 / Real.sqrt (n : ℝ)) ^ 2) =
      (vlmop2MeanCoord n θ - 1) ^ 2 +
        ∑ i : Fin n, (θ i - vlmop2Diag n (vlmop2MeanCoord n θ) i) ^ 2 :=
  sum_sub_div_sqrt_sq_eq_vlmop2MeanCoord_add hn θ 1

/-- **Orthogonal sum-of-squares decomposition for `vlmop2F2`** (`0 < n`):
`∑ i : Fin n, (θ i + 1 / √n) ^ 2 = (vlmop2MeanCoord n θ + 1) ^ 2 +`
`∑ i : Fin n, (θ i - vlmop2Diag n (vlmop2MeanCoord n θ) i) ^ 2`. -/
theorem sum_add_sq_eq_vlmop2MeanCoord_add {n : ℕ} (hn : 0 < n) (θ : Fin n → ℝ) :
    (∑ i : Fin n, (θ i + 1 / Real.sqrt (n : ℝ)) ^ 2) =
      (vlmop2MeanCoord n θ + 1) ^ 2 +
        ∑ i : Fin n, (θ i - vlmop2Diag n (vlmop2MeanCoord n θ) i) ^ 2 := by
  simpa only [sub_neg_eq_add, neg_div] using
    sum_sub_div_sqrt_sq_eq_vlmop2MeanCoord_add hn θ (-1)

/-- The orthogonal residual sum of squares vanishes if and only if `θ` lies on the diagonal
`vlmop2Diag n (vlmop2MeanCoord n θ)`. -/
theorem sum_sub_vlmop2Diag_sq_eq_zero_iff {n : ℕ} (θ : Fin n → ℝ) :
    (∑ i : Fin n, (θ i - vlmop2Diag n (vlmop2MeanCoord n θ) i) ^ 2) = 0 ↔
      θ = vlmop2Diag n (vlmop2MeanCoord n θ) := by
  rw [Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ sq_nonneg _]
  simp only [Finset.mem_univ, sq_eq_zero_iff, sub_eq_zero, forall_const, funext_iff]

/-- When `θ ≠ vlmop2Diag n (vlmop2MeanCoord n θ)`, the orthogonal residual sum of squares is
strictly positive. -/
theorem sum_sub_vlmop2Diag_sq_pos_of_ne {n : ℕ} {θ : Fin n → ℝ}
    (hne : θ ≠ vlmop2Diag n (vlmop2MeanCoord n θ)) :
    0 < ∑ i : Fin n, (θ i - vlmop2Diag n (vlmop2MeanCoord n θ) i) ^ 2 := by
  have hnonneg : 0 ≤ ∑ i : Fin n, (θ i - vlmop2Diag n (vlmop2MeanCoord n θ) i) ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  exact lt_of_le_of_ne hnonneg fun h ↦ hne ((sum_sub_vlmop2Diag_sq_eq_zero_iff θ).mp h.symm)

/-- Projecting any decision vector `θ` onto the diagonal `vlmop2Diag n (vlmop2MeanCoord n θ)`
weakly decreases both VLMOP2 objectives (`0 < n`). -/
theorem vlmop2Obj_vlmop2Diag_le {n : ℕ} (hn : 0 < n) (θ : Fin n → ℝ) :
    vlmop2Obj n (vlmop2Diag n (vlmop2MeanCoord n θ)) ≤ vlmop2Obj n θ := by
  have hres : 0 ≤ ∑ i : Fin n, (θ i - vlmop2Diag n (vlmop2MeanCoord n θ) i) ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  intro i
  fin_cases i
  · simp only [Fin.zero_eta, vlmop2Obj_apply, Matrix.cons_val_zero, vlmop2F1_vlmop2Diag hn,
      vlmop2F1_apply, sum_sub_sq_eq_vlmop2MeanCoord_add hn θ]
    exact sub_le_sub_left (Real.exp_le_exp.mpr (by linarith)) 1
  · simp only [Fin.mk_one, vlmop2Obj_apply, Matrix.cons_val_one, vlmop2F2_vlmop2Diag hn,
      vlmop2F2_apply, sum_add_sq_eq_vlmop2MeanCoord_add hn θ]
    exact sub_le_sub_left (Real.exp_le_exp.mpr (by linarith)) 1

/-- Projecting any off-diagonal decision vector `θ ≠ vlmop2Diag n (vlmop2MeanCoord n θ)` onto the
diagonal `vlmop2Diag n (vlmop2MeanCoord n θ)` strongly dominates `θ` in both VLMOP2 objectives
(`0 < n`). -/
theorem vlmop2Obj_vlmop2Diag_lt_of_ne_vlmop2Diag {n : ℕ} (hn : 0 < n) {θ : Fin n → ℝ}
    (hne : θ ≠ vlmop2Diag n (vlmop2MeanCoord n θ)) :
    StronglyDominates (vlmop2Obj n (vlmop2Diag n (vlmop2MeanCoord n θ))) (vlmop2Obj n θ) := by
  have hres : 0 < ∑ i : Fin n, (θ i - vlmop2Diag n (vlmop2MeanCoord n θ) i) ^ 2 :=
    sum_sub_vlmop2Diag_sq_pos_of_ne hne
  rw [stronglyDominates_fin_two]
  simp only [vlmop2Obj_apply, Matrix.cons_val_zero, Matrix.cons_val_one, vlmop2F1_vlmop2Diag hn,
    vlmop2F2_vlmop2Diag hn, vlmop2F1_apply, vlmop2F2_apply, sum_sub_sq_eq_vlmop2MeanCoord_add hn θ,
    sum_add_sq_eq_vlmop2MeanCoord_add hn θ]
  exact ⟨sub_lt_sub_left (Real.exp_lt_exp.mpr (by linarith)) 1,
    sub_lt_sub_left (Real.exp_lt_exp.mpr (by linarith)) 1⟩

/-- For `0 < n` and `1 < t`, the diagonal endpoint `vlmop2Diag n 1` strongly dominates
`vlmop2Diag n t` in both VLMOP2 objectives. -/
theorem stronglyDominates_vlmop2Obj_one_of_one_lt {n : ℕ} (hn : 0 < n) {t : ℝ} (ht : 1 < t) :
    StronglyDominates (vlmop2Obj n (vlmop2Diag n 1)) (vlmop2Obj n (vlmop2Diag n t)) := by
  rw [stronglyDominates_fin_two]
  simp only [vlmop2Obj_apply, Matrix.cons_val_zero, Matrix.cons_val_one, vlmop2F1_vlmop2Diag hn,
    vlmop2F2_vlmop2Diag hn]
  exact ⟨sub_lt_sub_left (Real.exp_lt_exp.mpr (by nlinarith)) 1,
    sub_lt_sub_left (Real.exp_lt_exp.mpr (by nlinarith)) 1⟩

/-- For `0 < n` and `t < -1`, the diagonal endpoint `vlmop2Diag n (-1)` strongly dominates
`vlmop2Diag n t` in both VLMOP2 objectives. -/
theorem stronglyDominates_vlmop2Obj_neg_one_of_lt_neg_one {n : ℕ} (hn : 0 < n) {t : ℝ}
    (ht : t < -1) :
    StronglyDominates (vlmop2Obj n (vlmop2Diag n (-1))) (vlmop2Obj n (vlmop2Diag n t)) := by
  rw [stronglyDominates_fin_two]
  simp only [vlmop2Obj_apply, Matrix.cons_val_zero, Matrix.cons_val_one, vlmop2F1_vlmop2Diag hn,
    vlmop2F2_vlmop2Diag hn]
  exact ⟨sub_lt_sub_left (Real.exp_lt_exp.mpr (by nlinarith)) 1,
    sub_lt_sub_left (Real.exp_lt_exp.mpr (by nlinarith)) 1⟩

/-- **Strict decision-space uniqueness of VLMOP2 diagonal Pareto solutions** (`0 < n`): for any
`t ∈ Set.Icc (-1 : ℝ) 1` and `θ : Fin n → ℝ`, if `vlmop2Obj n θ ≤ vlmop2Obj n (vlmop2Diag n t)`,
then `θ = vlmop2Diag n t`. -/
theorem eq_vlmop2Diag_of_vlmop2Obj_le {n : ℕ} (hn : 0 < n) {t : ℝ}
    (ht : t ∈ Set.Icc (-1 : ℝ) 1) {θ : Fin n → ℝ}
    (hle : vlmop2Obj n θ ≤ vlmop2Obj n (vlmop2Diag n t)) :
    θ = vlmop2Diag n t := by
  let s : ℝ := vlmop2MeanCoord n θ
  let R : ℝ := ∑ i : Fin n, (θ i - vlmop2Diag n s i) ^ 2
  have hR_nonneg : 0 ≤ R := Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  have h0 := hle 0
  have h1 := hle 1
  simp only [vlmop2Obj_apply, Matrix.cons_val_zero, Matrix.cons_val_one, vlmop2F1_vlmop2Diag hn,
    vlmop2F2_vlmop2Diag hn, vlmop2F1_apply, vlmop2F2_apply, sum_sub_sq_eq_vlmop2MeanCoord_add hn θ,
    sum_add_sq_eq_vlmop2MeanCoord_add hn θ, sub_le_sub_iff_left, Real.exp_le_exp,
    neg_le_neg_iff] at h0 h1
  have hid :
      (1 + t) * ((s - 1) ^ 2 + R - (t - 1) ^ 2) +
        (1 - t) * ((s + 1) ^ 2 + R - (t + 1) ^ 2) =
        2 * (s - t) ^ 2 + 2 * R := by ring
  have hcomb_nonpos :
      (1 + t) * ((s - 1) ^ 2 + R - (t - 1) ^ 2) +
        (1 - t) * ((s + 1) ^ 2 + R - (t + 1) ^ 2) ≤ 0 := by
    nlinarith [ht.1, ht.2, h0, h1]
  have hst : s = t := by
    have hsq_le : (s - t) ^ 2 ≤ 0 := by linarith [hid, hcomb_nonpos, hR_nonneg]
    have hsq_eq : (s - t) ^ 2 = 0 := le_antisymm hsq_le (sq_nonneg _)
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq_eq)
  have hR_zero : R = 0 := by
    have hR_le : R ≤ 0 := by linarith [hid, hcomb_nonpos, sq_nonneg (s - t)]
    exact le_antisymm hR_le hR_nonneg
  have hθ_eq : θ = vlmop2Diag n s := (sum_sub_vlmop2Diag_sq_eq_zero_iff θ).mp hR_zero
  exact hst ▸ hθ_eq

/-- **Global Pareto optimality of `vlmop2Diag n t` for $t \in [-1, 1]$** (`0 < n`): every point on
the diagonal segment `vlmop2Diag n '' Set.Icc (-1 : ℝ) 1` is globally Pareto optimal on
`Set.univ : Set (Fin n → ℝ)` for `vlmop2Obj n`. -/
theorem isEfficient_vlmop2Diag {n : ℕ} (hn : 0 < n) {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    IsEfficient Set.univ (vlmop2Obj n) (vlmop2Diag n t) :=
  isEfficient_iff_eq_of_le.mpr
    ⟨Set.mem_univ _, fun _ _ hle ↦ congrArg (vlmop2Obj n) (eq_vlmop2Diag_of_vlmop2Obj_le hn ht hle)⟩

/-- **Exact characterization of the global weak Pareto set of VLMOP2** (`0 < n`): a decision vector
`θ : Fin n → ℝ` is weakly Pareto optimal for `vlmop2Obj n` on `Set.univ` if and only if
`θ = vlmop2Diag n t` for some `t ∈ Set.Icc (-1 : ℝ) 1`. -/
theorem isWeaklyEfficient_vlmop2Obj_iff {n : ℕ} (hn : 0 < n) (θ : Fin n → ℝ) :
    IsWeaklyEfficient Set.univ (vlmop2Obj n) θ ↔
      ∃ t ∈ Set.Icc (-1 : ℝ) 1, θ = vlmop2Diag n t := by
  constructor
  · intro hW
    by_cases hdiag : θ = vlmop2Diag n (vlmop2MeanCoord n θ)
    · let t : ℝ := vlmop2MeanCoord n θ
      have ht : t ∈ Set.Icc (-1 : ℝ) 1 := by
        refine ⟨?_, ?_⟩
        · by_contra! hlt
          exact hW.not_stronglyDominates (Set.mem_univ (vlmop2Diag n (-1)))
            (hdiag ▸ stronglyDominates_vlmop2Obj_neg_one_of_lt_neg_one hn hlt)
        · by_contra! hgt
          exact hW.not_stronglyDominates (Set.mem_univ (vlmop2Diag n 1))
            (hdiag ▸ stronglyDominates_vlmop2Obj_one_of_one_lt hn hgt)
      exact ⟨t, ht, hdiag⟩
    · exfalso
      exact hW.not_stronglyDominates (Set.mem_univ (vlmop2Diag n (vlmop2MeanCoord n θ)))
        (vlmop2Obj_vlmop2Diag_lt_of_ne_vlmop2Diag hn hdiag)
  · rintro ⟨t, ht, rfl⟩
    exact (isEfficient_vlmop2Diag hn ht).isWeaklyEfficient

/-- **Exact characterization of the global Pareto set of VLMOP2** (`0 < n`): a decision vector
`θ : Fin n → ℝ` is Pareto optimal for `vlmop2Obj n` on `Set.univ` if and only if
`θ = vlmop2Diag n t` for some `t ∈ Set.Icc (-1 : ℝ) 1`. -/
theorem isEfficient_vlmop2Obj_iff {n : ℕ} (hn : 0 < n) (θ : Fin n → ℝ) :
    IsEfficient Set.univ (vlmop2Obj n) θ ↔
      ∃ t ∈ Set.Icc (-1 : ℝ) 1, θ = vlmop2Diag n t :=
  ⟨fun hEff ↦ (isWeaklyEfficient_vlmop2Obj_iff hn θ).mp hEff.isWeaklyEfficient,
   fun ⟨_, ht, hθ⟩ ↦ hθ ▸ isEfficient_vlmop2Diag hn ht⟩

/-- On VLMOP2 (`0 < n`), weak Pareto optimality and strict Pareto optimality on `Set.univ` coincide
for all decision vectors `θ : Fin n → ℝ`. -/
theorem isWeaklyEfficient_vlmop2Obj_iff_isEfficient {n : ℕ} (hn : 0 < n) (θ : Fin n → ℝ) :
    IsWeaklyEfficient Set.univ (vlmop2Obj n) θ ↔ IsEfficient Set.univ (vlmop2Obj n) θ :=
  (isWeaklyEfficient_vlmop2Obj_iff hn θ).trans (isEfficient_vlmop2Obj_iff hn θ).symm

/-- **Global Pareto set of VLMOP2** (`0 < n`):
`paretoSet Set.univ (vlmop2Obj n) = vlmop2Diag n '' Set.Icc (-1 : ℝ) 1`. -/
theorem paretoSet_vlmop2Obj_eq {n : ℕ} (hn : 0 < n) :
    paretoSet Set.univ (vlmop2Obj n) = vlmop2Diag n '' Set.Icc (-1 : ℝ) 1 := by
  ext θ
  rw [mem_paretoSet_iff, isEfficient_vlmop2Obj_iff hn]
  simp only [Set.mem_image, eq_comm]

/-- **Global weak Pareto set of VLMOP2** (`0 < n`):
`weakParetoSet Set.univ (vlmop2Obj n) = vlmop2Diag n '' Set.Icc (-1 : ℝ) 1`. -/
theorem weakParetoSet_vlmop2Obj_eq {n : ℕ} (hn : 0 < n) :
    weakParetoSet Set.univ (vlmop2Obj n) = vlmop2Diag n '' Set.Icc (-1 : ℝ) 1 := by
  ext θ
  rw [mem_weakParetoSet_iff, isWeaklyEfficient_vlmop2Obj_iff hn]
  simp only [Set.mem_image, eq_comm]

end OrthogonalProjectionAndParetoSet

/-! ### Non-convexity of the VLMOP2 Pareto front, failure of `Agg-LS`, and recovery by `Agg-Tche` -/

section NonConvexityAndScalarization

/-- Strict exponential bound `exp (-1) < 1 / 2` (from `2 = 1 + 1 < exp 1`). -/
theorem exp_neg_one_lt_half : Real.exp (-1) < 1 / 2 := by
  have h2 : (2 : ℝ) < Real.exp 1 := by
    linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
  have hprod : Real.exp (-1) * Real.exp 1 = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hpos : 0 < Real.exp (-1) := Real.exp_pos (-1)
  nlinarith

/-- Consequently, `1 / 2 < 1 - exp (-1)`, the common objective value of VLMOP2 at the center Pareto
solution `vlmop2Diag n 0`. -/
theorem half_lt_one_sub_exp_neg_one : (1 / 2 : ℝ) < 1 - Real.exp (-1) := by
  linarith [exp_neg_one_lt_half]

/-- The endpoint objective value `1 - exp (-4)` satisfies `1 - exp (-4) < 2 * (1 - exp (-1))`. -/
private lemma one_sub_exp_neg_four_lt_two_mul_one_sub_exp_neg_one :
    1 - Real.exp (-4) < 2 * (1 - Real.exp (-1)) := by
  linarith [half_lt_one_sub_exp_neg_one, Real.exp_pos (-4)]

/-- **Analytical proof of VLMOP2 Pareto-front non-convexity at the midpoint $t = 0$**
(Section 4.1, line 398): in both objectives $f_1$ and $f_2$, the center Pareto objective value
$f_k(\mathrm{diag}(0)) = 1 - e^{-1}$ lies strictly above the midpoint of the chord joining the two
Pareto-front endpoints $\mathrm{diag}(-1)$ and $\mathrm{diag}(1)$. -/
theorem vlmop2_midpoint_strictly_above_chord {n : ℕ} (hn : 0 < n) :
    (1 / 2 : ℝ) * vlmop2F1 n (vlmop2Diag n (-1)) + (1 / 2 : ℝ) * vlmop2F1 n (vlmop2Diag n 1) <
        vlmop2F1 n (vlmop2Diag n 0) ∧
      (1 / 2 : ℝ) * vlmop2F2 n (vlmop2Diag n (-1)) + (1 / 2 : ℝ) * vlmop2F2 n (vlmop2Diag n 1) <
        vlmop2F2 n (vlmop2Diag n 0) := by
  rw [vlmop2F1_vlmop2Diag_neg_one hn, vlmop2F1_vlmop2Diag_one hn, vlmop2F1_vlmop2Diag_zero hn,
    vlmop2F2_vlmop2Diag_neg_one hn, vlmop2F2_vlmop2Diag_one hn, vlmop2F2_vlmop2Diag_zero hn]
  have h := one_sub_exp_neg_four_lt_two_mul_one_sub_exp_neg_one
  exact ⟨by linarith, by linarith⟩

/-- In objective space $\mathbb{R}^2$, the convex combination
`(1 / 2 : ℝ) • vlmop2Obj n (vlmop2Diag n (-1)) + (1 / 2 : ℝ) • vlmop2Obj n (vlmop2Diag n 1)` of the
two endpoint Pareto objective vectors strongly dominates the center Pareto objective vector
`vlmop2Obj n (vlmop2Diag n 0)` (`0 < n`), witnessing that the VLMOP2 Pareto front is non-convex
(concave toward the utopia point). -/
theorem stronglyDominates_midpoint_vlmop2Obj_zero {n : ℕ} (hn : 0 < n) :
    StronglyDominates
      ((1 / 2 : ℝ) • vlmop2Obj n (vlmop2Diag n (-1)) +
        (1 / 2 : ℝ) • vlmop2Obj n (vlmop2Diag n 1))
      (vlmop2Obj n (vlmop2Diag n 0)) := by
  rw [stronglyDominates_fin_two]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, vlmop2Obj_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  exact vlmop2_midpoint_strictly_above_chord hn

/-- Closed-form evaluation of linear scalarization `lsAgg lam (vlmop2Obj n)` along the diagonal
`vlmop2Diag n t` (`0 < n`). -/
theorem lsAgg_vlmop2Obj_vlmop2Diag {n : ℕ} (hn : 0 < n) (lam : Fin 2 → ℝ) (t : ℝ) :
    lsAgg lam (vlmop2Obj n) (vlmop2Diag n t) =
      lam 0 * (1 - Real.exp (- (t - 1) ^ 2)) + lam 1 * (1 - Real.exp (- (t + 1) ^ 2)) := by
  simp only [lsAgg_apply, Fin.sum_univ_two, vlmop2Obj_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, vlmop2F1_vlmop2Diag hn, vlmop2F2_vlmop2Diag hn]

/-- Linear scalarization value at the center Pareto solution `vlmop2Diag n 0` (`0 < n`):
`lsAgg lam (vlmop2Obj n) (vlmop2Diag n 0) = (lam 0 + lam 1) * (1 - exp (-1))`. -/
theorem lsAgg_vlmop2Obj_vlmop2Diag_zero {n : ℕ} (hn : 0 < n) (lam : Fin 2 → ℝ) :
    lsAgg lam (vlmop2Obj n) (vlmop2Diag n 0) = (lam 0 + lam 1) * (1 - Real.exp (-1)) := by
  rw [lsAgg_vlmop2Obj_vlmop2Diag hn]
  norm_num
  ring

/-- Linear scalarization value at the upper Pareto endpoint `vlmop2Diag n 1` (`0 < n`):
`lsAgg lam (vlmop2Obj n) (vlmop2Diag n 1) = lam 1 * (1 - exp (-4))`. -/
theorem lsAgg_vlmop2Obj_vlmop2Diag_one {n : ℕ} (hn : 0 < n) (lam : Fin 2 → ℝ) :
    lsAgg lam (vlmop2Obj n) (vlmop2Diag n 1) = lam 1 * (1 - Real.exp (-4)) := by
  rw [lsAgg_vlmop2Obj_vlmop2Diag hn]
  norm_num

/-- Linear scalarization value at the lower Pareto endpoint `vlmop2Diag n (-1)` (`0 < n`):
`lsAgg lam (vlmop2Obj n) (vlmop2Diag n (-1)) = lam 0 * (1 - exp (-4))`. -/
theorem lsAgg_vlmop2Obj_vlmop2Diag_neg_one {n : ℕ} (hn : 0 < n) (lam : Fin 2 → ℝ) :
    lsAgg lam (vlmop2Obj n) (vlmop2Diag n (-1)) = lam 0 * (1 - Real.exp (-4)) := by
  rw [lsAgg_vlmop2Obj_vlmop2Diag hn]
  norm_num

/-- **Failure of Linear Scalarization (`Agg-LS`) on VLMOP2** (Sections 4.1–4.2, lines 398, 448,
480): although the center solution `vlmop2Diag n 0` is globally Pareto optimal on `Set.univ`
(`isEfficient_vlmop2Diag`), for every nonnegative nonzero preference vector `lam : Fin 2 → ℝ`,
`vlmop2Diag n 0` fails to minimize `lsAgg lam (vlmop2Obj n)` on `Set.univ` because at least one of
the two endpoints `vlmop2Diag n 1` or `vlmop2Diag n (-1)` achieves a strictly smaller linear
scalarization value. -/
theorem not_isMinOn_lsAgg_vlmop2Diag_zero {n : ℕ} (hn : 0 < n) {lam : Fin 2 → ℝ}
    (hlam : ∀ i, 0 ≤ lam i) (hpos : ∃ i, 0 < lam i) :
    ¬ IsMinOn (lsAgg lam (vlmop2Obj n)) Set.univ (vlmop2Diag n 0) := by
  intro hmin
  have h1 : lsAgg lam (vlmop2Obj n) (vlmop2Diag n 0) ≤
      lsAgg lam (vlmop2Obj n) (vlmop2Diag n 1) := hmin (Set.mem_univ _)
  have h2 : lsAgg lam (vlmop2Obj n) (vlmop2Diag n 0) ≤
      lsAgg lam (vlmop2Obj n) (vlmop2Diag n (-1)) := hmin (Set.mem_univ _)
  rw [lsAgg_vlmop2Obj_vlmop2Diag_zero hn, lsAgg_vlmop2Obj_vlmop2Diag_one hn] at h1
  rw [lsAgg_vlmop2Obj_vlmop2Diag_zero hn, lsAgg_vlmop2Obj_vlmop2Diag_neg_one hn] at h2
  have hsum_pos : 0 < lam 0 + lam 1 := by
    rcases Fin.exists_fin_two.mp hpos with h0 | h1
    · linarith [hlam 1]
    · linarith [hlam 0]
  have hlt := one_sub_exp_neg_four_lt_two_mul_one_sub_exp_neg_one
  nlinarith

/-- For every preference vector `lam ∈ stdSimplexSet 2`, `vlmop2Diag n 0` fails to minimize
`lsAgg lam (vlmop2Obj n)` on `Set.univ` (`0 < n`). -/
theorem not_isMinOn_lsAgg_vlmop2Diag_zero_of_stdSimplexSet {n : ℕ} (hn : 0 < n)
    {lam : Fin 2 → ℝ} (hlam : lam ∈ stdSimplexSet 2) :
    ¬ IsMinOn (lsAgg lam (vlmop2Obj n)) Set.univ (vlmop2Diag n 0) := by
  rw [mem_stdSimplexSet_iff] at hlam
  have hsum : lam 0 + lam 1 = 1 := by simpa only [Fin.sum_univ_two] using hlam.2
  have hpos : ∃ i : Fin 2, 0 < lam i := by
    by_contra! hle
    have h0 := hle 0
    have h1 := hle 1
    linarith
  exact not_isMinOn_lsAgg_vlmop2Diag_zero hn hlam.1 hpos

/-- For every strictly positive preference vector `lam ∈ posSimplexSet (Fin 2)`, `vlmop2Diag n 0`
fails to minimize `lsAgg lam (vlmop2Obj n)` on `Set.univ` (`0 < n`). -/
theorem not_isMinOn_lsAgg_vlmop2Diag_zero_of_posSimplexSet {n : ℕ} (hn : 0 < n)
    {lam : Fin 2 → ℝ} (hlam : lam ∈ posSimplexSet (Fin 2)) :
    ¬ IsMinOn (lsAgg lam (vlmop2Obj n)) Set.univ (vlmop2Diag n 0) :=
  not_isMinOn_lsAgg_vlmop2Diag_zero_of_stdSimplexSet hn (posSimplexSet_subset_stdSimplexSet 2 hlam)

/-- **Exact recovery of every interior VLMOP2 Pareto solution by Tchebycheff scalarization with
reciprocal preference weights** (Section 4.1, line 450; Section 4.2, lines 481–483): for `0 < n` and
any interior parameter `t ∈ Set.Ioo (-1 : ℝ) 1`, the Pareto-optimal solution `vlmop2Diag n t`
globally minimizes `tcheAgg (fun i ↦ (vlmop2Obj n (vlmop2Diag n t) i)⁻¹) 0 (vlmop2Obj n)` over
`Set.univ : Set (Fin n → ℝ)`. -/
theorem isMinOn_tcheAgg_inv_vlmop2Diag {n : ℕ} (hn : 0 < n) {t : ℝ}
    (ht : t ∈ Set.Ioo (-1 : ℝ) 1) :
    IsMinOn (tcheAgg (fun i ↦ (vlmop2Obj n (vlmop2Diag n t) i)⁻¹) 0 (vlmop2Obj n))
      Set.univ (vlmop2Diag n t) := by
  have hW : IsWeaklyEfficient Set.univ (vlmop2Obj n) (vlmop2Diag n t) :=
    (isEfficient_vlmop2Diag hn (Set.Ioo_subset_Icc_self ht)).isWeaklyEfficient
  have hz : ∀ i : Fin 2, (0 : Fin 2 → ℝ) i < vlmop2Obj n (vlmop2Diag n t) i :=
    fun i ↦ vlmop2Obj_vlmop2Diag_pos hn ht i
  simpa only [Pi.zero_apply, sub_zero] using isMinOn_tcheAgg_inv_sub_of_isWeaklyEfficient hW hz

/-- **Existence of strictly positive Tchebycheff weights recovering any interior VLMOP2 Pareto
solution** (Sections 4.1–4.2, lines 450, 455, 481–483): for `0 < n` and any
`t ∈ Set.Ioo (-1 : ℝ) 1`, there exists a strictly positive weight vector `lam : Fin 2 → ℝ`
(`∀ i, 0 < lam i`) such that `vlmop2Diag n t` globally minimizes `tcheAgg lam 0 (vlmop2Obj n)` on
`Set.univ`. -/
theorem exists_pos_weights_isMinOn_tcheAgg_vlmop2Diag {n : ℕ} (hn : 0 < n) {t : ℝ}
    (ht : t ∈ Set.Ioo (-1 : ℝ) 1) :
    ∃ lam : Fin 2 → ℝ,
      (∀ i, 0 < lam i) ∧ IsMinOn (tcheAgg lam 0 (vlmop2Obj n)) Set.univ (vlmop2Diag n t) :=
  ⟨fun i ↦ (vlmop2Obj n (vlmop2Diag n t) i)⁻¹,
    fun i ↦ inv_pos.mpr (vlmop2Obj_vlmop2Diag_pos hn ht i),
    isMinOn_tcheAgg_inv_vlmop2Diag hn ht⟩

/-- **Existence of normalized simplex weights in `posSimplexSet (Fin 2)` recovering any interior
VLMOP2 Pareto solution via Tchebycheff scalarization** (`0 < n`, `t ∈ Set.Ioo (-1 : ℝ) 1`). -/
theorem exists_posSimplexSet_isMinOn_tcheAgg_vlmop2Diag {n : ℕ} (hn : 0 < n) {t : ℝ}
    (ht : t ∈ Set.Ioo (-1 : ℝ) 1) :
    ∃ lam ∈ posSimplexSet (Fin 2),
      IsMinOn (tcheAgg lam 0 (vlmop2Obj n)) Set.univ (vlmop2Diag n t) := by
  let yStar : Fin 2 → ℝ := vlmop2Obj n (vlmop2Diag n t)
  have hyStar : ∀ i : Fin 2, 0 < yStar i := vlmop2Obj_vlmop2Diag_pos hn ht
  let lam : Fin 2 → ℝ := reciprocalSimplexWeight yStar
  have hlam : lam ∈ posSimplexSet (Fin 2) := reciprocalSimplexWeight_mem_posSimplexSet hyStar
  have hW : IsWeaklyEfficient Set.univ (vlmop2Obj n) (vlmop2Diag n t) :=
    (isEfficient_vlmop2Diag hn (Set.Ioo_subset_Icc_self ht)).isWeaklyEfficient
  refine ⟨lam, hlam, isMinOn_iff.mpr fun θ hθ ↦ ?_⟩
  obtain ⟨i₀, hi₀⟩ := (isWeaklyEfficient_iff_exists_le.mp hW).2 θ hθ
  rw [tcheAgg_le_iff]
  intro i
  calc lam i * (vlmop2Obj n (vlmop2Diag n t) i - (0 : Fin 2 → ℝ) i)
      = lam i₀ * (vlmop2Obj n (vlmop2Diag n t) i₀ - (0 : Fin 2 → ℝ) i₀) := by
        simp only [Pi.zero_apply, sub_zero, lam]
        exact reciprocalSimplexWeight_mul_eq_mul hyStar i i₀
    _ ≤ lam i₀ * (vlmop2Obj n θ i₀ - (0 : Fin 2 → ℝ) i₀) :=
        mul_le_mul_of_nonneg_left (sub_le_sub_right hi₀ _) (hlam.1 i₀).le
    _ ≤ tcheAgg lam 0 (vlmop2Obj n) θ :=
        le_tcheAgg lam 0 (vlmop2Obj n) θ i₀

/-- **Exact recovery of every interior VLMOP2 Pareto solution by Modified Tchebycheff
scalarization** (`0 < n`, `t ∈ Set.Ioo (-1 : ℝ) 1`): `vlmop2Diag n t` globally minimizes
`mtcheAgg (vlmop2Obj n (vlmop2Diag n t)) 0 (vlmop2Obj n)` over `Set.univ`. -/
theorem isMinOn_mtcheAgg_vlmop2Diag {n : ℕ} (hn : 0 < n) {t : ℝ}
    (ht : t ∈ Set.Ioo (-1 : ℝ) 1) :
    IsMinOn (mtcheAgg (vlmop2Obj n (vlmop2Diag n t)) 0 (vlmop2Obj n))
      Set.univ (vlmop2Diag n t) := by
  have hW : IsWeaklyEfficient Set.univ (vlmop2Obj n) (vlmop2Diag n t) :=
    (isEfficient_vlmop2Diag hn (Set.Ioo_subset_Icc_self ht)).isWeaklyEfficient
  have hz : ∀ i : Fin 2, (0 : Fin 2 → ℝ) i < vlmop2Obj n (vlmop2Diag n t) i :=
    fun i ↦ vlmop2Obj_vlmop2Diag_pos hn ht i
  simpa only [Pi.zero_apply, sub_zero] using isMinOn_mtcheAgg_sub_of_isWeaklyEfficient hW hz

end NonConvexityAndScalarization

end Papers.arxiv_2409_02969
