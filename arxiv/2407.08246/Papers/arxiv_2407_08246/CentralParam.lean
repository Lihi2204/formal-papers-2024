module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: José A. Adell, "Explicit estimates for the
   Stirling numbers of the second kind", arXiv:2407.08246v1, https://arxiv.org/abs/2407.08246v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_08246.Basic

import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

/-!
# Saddle-Point Parameter, Variances, and Characteristic-Function Expansion

This module formalizes the first part of Section 4 of José A. Adell's preprint *Explicit estimates
for the Stirling numbers of the second kind* (`arXiv:2407.08246`), establishing the saddle-point
parameter $q = q(n, m) \in (0, 1)$, the variances $\sigma_m^2(q)$ and $\sigma_{m-1}^2(q)$, and
the characteristic-function expansion with cubic Taylor remainder in Lean with standard Lean
axioms.

## Main declarations

- Saddle-point equation and unique parameter $q(n, m)$:
  `adellMean`, `adellMean_eq_integral`, `strictMonoOn_adellMean`, `continuousOn_adellMean`,
  `tendsto_adellMean_atTop`, `existsUnique_adellQParam`, `adellQParam`, `adellQParam_mem_Ioo`,
  `adellMean_adellQParam`, `adellQParam_eq_of_eq`, `not_exists_adellQParam_of_eq`.
- Variances $\sigma_m^2(q)$ and $\sigma_{m-1}^2(q)$:
  `adellSigmaSq`, `adellSigmaPrevSq`, `adellSigma`, `adellSigmaPrev`,
  `variance_geomSum_adellProdMeasure`, `adellSigmaSq_eq_add`.
- Characteristic-function expansion with cubic Taylor remainder:
  `geomErrorCoeff`, `adellErrorCoeff`, `norm_adellErrorCoeff_le`, `integral_cexp_sub_adellMean`.

## Source correspondence

Source file: `AdellARXIV2024.tex` (Section 4):
- Equation `(4.15)`: `adellMean`, `existsUnique_adellQParam`, `adellQParam`,
  `not_exists_adellQParam_of_eq`.
- Equations `(4.16)`–`(4.18)`: `adellSigmaSq`, `adellSigmaPrevSq`, `adellSigma`,
  `adellSigmaPrev`, `variance_geomSum_adellProdMeasure`, `adellSigmaSq_eq_add`.
- Lemma `\label{l6}` and `(4.19.2)`–`(4.22)`: `geomErrorCoeff`, `adellErrorCoeff`,
  `norm_adellErrorCoeff_le`, `integral_cexp_sub_adellMean`.

## Formalization notes

Section 4 (`arXiv:2407.08246`, lines 172 and 386–390) assumes $m \le n$ and $m \ge 2$ and states
that equation `(4.15)` has a unique solution $q = q(n, m) \in (0, 1)$, without stating $m < n$.
At the boundary $n = m$, the right-hand side of `(4.15)` vanishes while $\mathbb{E}W_m(q) > 0$ for
all $q \in (0, 1)$, so no solution in $(0, 1)$ exists (`not_exists_adellQParam_of_eq`).
-/

@[expose] public section

namespace Papers.arxiv_2407_08246

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal Topology

/-! ### Saddle-Point Parameter Equation -/

section SaddlePointParam

/-- The mean $\mathbb{E}[W_m(q)] = \sum_{j=1}^m \frac{q_j}{1 - q_j}$ of Adell's geometric sum
with failure probabilities $q_j = q j / m$. -/
def adellMean (q : ℝ) (m : ℕ) : ℝ :=
  ∑ j : Fin m, adellQ q m j / (1 - adellQ q m j)

/-- Definitional unfolding of `adellMean`. -/
theorem adellMean_def (q : ℝ) (m : ℕ) :
    adellMean q m = ∑ j : Fin m, adellQ q m j / (1 - adellQ q m j) :=
  rfl

/-- At $q = 0$, the mean `adellMean 0 m` vanishes. -/
@[simp]
theorem adellMean_zero_left (m : ℕ) : adellMean 0 m = 0 := by
  simp [adellMean_def, adellQ_def]

/-- When $m = 0$, the mean `adellMean q 0` vanishes. -/
@[simp]
theorem adellMean_zero_right (q : ℝ) : adellMean q 0 = 0 := by
  simp [adellMean_def]

/-- Splitting the last term $j = m$ out of `adellMean q m` for $m \ge 1$. -/
theorem adellMean_eq_sum_add {q : ℝ} {m : ℕ} (hm : 1 ≤ m) :
    adellMean q m =
      (∑ j : Fin (m - 1), (q * adellVQ m j) / (1 - q * adellVQ m j)) + q / (1 - q) := by
  rcases m with _ | k
  · omega
  have hlast : adellQ q (k + 1) (Fin.last k) = q := by
    rw [adellQ_def, Fin.val_last]; push_cast
    have hk : ((k : ℝ) + 1) ≠ 0 := by positivity
    field_simp [hk]
  rw [adellMean_def, Fin.sum_univ_castSucc, hlast]
  refine congrArg (· + q / (1 - q)) (Finset.sum_congr rfl fun j _ ↦ ?_)
  rw [adellQ_def, adellVQ_def, Fin.val_castSucc]

/-- Expectation identity $\mathrm{adellMean}(q, m) = \mathbb{E}[W_m(q)]$ for $q \in [0, 1)$. -/
theorem adellMean_eq_integral {q : ℝ} (hq : q ∈ Set.Ico (0 : ℝ) 1) (m : ℕ) :
    adellMean q m = ∫ ω, (geomSum ω : ℝ) ∂adellProdMeasure m q := by
  rw [adellProdMeasure_def, integral_cast_geomSum (adellQ_mem_Ico hq m), adellMean_def]

/-- Nonnegativity of `adellMean q m` for $q \in [0, 1)$. -/
theorem adellMean_nonneg {q : ℝ} (hq : q ∈ Set.Ico (0 : ℝ) 1) (m : ℕ) : 0 ≤ adellMean q m := by
  rw [adellMean_def]
  exact Finset.sum_nonneg fun j _ ↦
    div_nonneg (adellQ_mem_Ico hq m j).1 (sub_pos.2 (adellQ_mem_Ico hq m j).2).le

/-- Strict positivity of `adellMean q m` for $m \ge 1$ and $q \in (0, 1)$. -/
theorem adellMean_pos {m : ℕ} (hm : 1 ≤ m) {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    0 < adellMean q m := by
  rw [adellMean_def]
  exact Finset.sum_pos
    (fun j _ ↦ div_pos (adellQ_mem_Ioo hq m j).1 (sub_pos.2 (adellQ_mem_Ioo hq m j).2))
    ⟨⟨0, hm⟩, Finset.mem_univ _⟩

/-- For $m \ge 1$, `q ↦ adellMean q m` is strictly increasing on $[0, 1)$. -/
theorem strictMonoOn_adellMean {m : ℕ} (hm : 1 ≤ m) :
    StrictMonoOn (fun q ↦ adellMean q m) (Set.Ico (0 : ℝ) 1) := by
  intro q₁ hq₁ q₂ hq₂ hlt
  dsimp only
  rw [adellMean_def, adellMean_def]
  refine Finset.sum_lt_sum_of_nonempty ⟨⟨0, hm⟩, Finset.mem_univ _⟩ fun j _ ↦ ?_
  have hj₁ := adellQ_mem_Ico hq₁ m j
  have hj₂ := adellQ_mem_Ico hq₂ m j
  have hc_pos : 0 < ((j : ℕ) + 1 : ℝ) / (m : ℝ) := div_pos (by positivity) (Nat.cast_pos.2 hm)
  have hq_lt : adellQ q₁ m j < adellQ q₂ m j := by
    rw [adellQ_def, adellQ_def]; exact mul_lt_mul_of_pos_right hlt hc_pos
  rw [div_lt_div_iff₀ (sub_pos.2 hj₁.2) (sub_pos.2 hj₂.2)]
  nlinarith

/-- For every $m$, `q ↦ adellMean q m` is continuous on $[0, 1)$. -/
theorem continuousOn_adellMean (m : ℕ) :
    ContinuousOn (fun q ↦ adellMean q m) (Set.Ico (0 : ℝ) 1) := by
  have hfun : (fun q ↦ adellMean q m) = fun q ↦ ∑ j : Fin m, adellQ q m j / (1 - adellQ q m j) :=
    funext fun q ↦ adellMean_def q m
  rw [hfun]
  refine continuousOn_finsetSum _ fun j _ ↦ ?_
  have hq_cont : Continuous (fun q : ℝ ↦ adellQ q m j) := by simp_rw [adellQ_def]; fun_prop
  exact hq_cont.continuousOn.div (continuousOn_const.sub hq_cont.continuousOn)
    fun q hq ↦ (sub_pos.2 (adellQ_mem_Ico hq m j).2).ne'

/-- For $m \ge 1$, `adellMean q m → +∞` as $q \to 1^-$. -/
theorem tendsto_adellMean_atTop {m : ℕ} (hm : 1 ≤ m) :
    Filter.Tendsto (fun q ↦ adellMean q m) (𝓝[<] 1) Filter.atTop := by
  have h_inv : Filter.Tendsto (fun q : ℝ ↦ (1 - q)⁻¹ - 1) (𝓝[<] 1) Filter.atTop := by
    have hsub : Filter.Tendsto (fun q : ℝ ↦ 1 - q) (𝓝[<] 1) (𝓝[>] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · have h0 : ContinuousWithinAt (fun q : ℝ ↦ 1 - q) (Set.Iio 1) 1 :=
          (by fun_prop : Continuous fun q : ℝ ↦ 1 - q).continuousWithinAt
        rw [ContinuousWithinAt, sub_self] at h0; exact h0
      · filter_upwards [self_mem_nhdsWithin] with q hq; exact sub_pos.2 hq
    exact (tendsto_inv_nhdsGT_zero.comp hsub).atTop_add tendsto_const_nhds
  refine Filter.tendsto_atTop_mono' _ ?_ h_inv
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with q hq
  have h1q : 1 - q ≠ 0 := (sub_pos.2 hq.2).ne'
  have hdiv : (1 - q)⁻¹ - 1 = q / (1 - q) := by field_simp [h1q]; ring
  have hnonneg : 0 ≤ ∑ j : Fin (m - 1), (q * adellVQ m j) / (1 - q * adellVQ m j) :=
    Finset.sum_nonneg fun j _ ↦ by
      have hv := adellVQ_mem_Ioo m j
      have hlt : q * adellVQ m j < 1 :=
        (mul_le_mul_of_nonneg_left hv.2.le hq.1.le).trans_lt (by simpa using hq.2)
      exact div_nonneg (mul_nonneg hq.1.le hv.1.le) (sub_pos.2 hlt).le
  rw [adellMean_eq_sum_add hm, hdiv]
  linarith

/-- For $1 \le m < n$, there exists a unique $q \in (0, 1)$ solving $\mathrm{adellMean}(q, m) =
n - m$. -/
theorem existsUnique_adellQParam {m n : ℕ} (hm : 1 ≤ m) (hmn : m < n) :
    ∃! q ∈ Set.Ioo (0 : ℝ) 1, adellMean q m = (n - m : ℝ) := by
  have hy_pos : (0 : ℝ) < (n : ℝ) - (m : ℝ) := sub_pos.2 (by exact_mod_cast hmn)
  have hev : ∀ᶠ b : ℝ in 𝓝[<] 1, ((n : ℝ) - (m : ℝ) < adellMean b m) ∧ b ∈ Set.Ioo (0 : ℝ) 1 :=
    ((tendsto_adellMean_atTop hm).eventually_gt_atTop ((n : ℝ) - (m : ℝ))).and
      (Ioo_mem_nhdsLT zero_lt_one)
  obtain ⟨b, hb_gt, hb_mem⟩ := hev.exists
  have hcont : ContinuousOn (fun q ↦ adellMean q m) (Set.Icc 0 b) :=
    (continuousOn_adellMean m).mono fun x hx ↦ ⟨hx.1, hx.2.trans_lt hb_mem.2⟩
  have hy_mem : (n : ℝ) - (m : ℝ) ∈ Set.Icc (adellMean 0 m) (adellMean b m) := by
    rw [adellMean_zero_left]; exact ⟨hy_pos.le, hb_gt.le⟩
  obtain ⟨q, hq_icc, hq_eq⟩ := intermediate_value_Icc hb_mem.1.le hcont hy_mem
  dsimp only at hq_eq
  have hq_pos : 0 < q := by
    rcases hq_icc.1.eq_or_lt with rfl | hpos
    · rw [adellMean_zero_left] at hq_eq; linarith
    · exact hpos
  have hq_mem : q ∈ Set.Ioo (0 : ℝ) 1 := ⟨hq_pos, hq_icc.2.trans_lt hb_mem.2⟩
  refine ⟨q, ⟨hq_mem, hq_eq⟩, fun q' ⟨hq'_mem, hq'_eq⟩ ↦ ?_⟩
  exact (strictMonoOn_adellMean hm).injOn (Set.Ioo_subset_Ico_self hq'_mem)
    (Set.Ioo_subset_Ico_self hq_mem) (hq'_eq.trans hq_eq.symm)

/-- The unique saddle-point failure probability $q(n, m) \in (0, 1)$ solving
$\mathbb{E}[W_m(q)] = n - m$ when $1 \le m < n$, defaulted to $1 / 2$ outside that range. -/
noncomputable def adellQParam (n m : ℕ) : ℝ :=
  if h : 1 ≤ m ∧ m < n then (existsUnique_adellQParam h.1 h.2).exists.choose else 1 / 2

/-- Definitional unfolding of `adellQParam`. -/
theorem adellQParam_def (n m : ℕ) :
    adellQParam n m =
      if h : 1 ≤ m ∧ m < n then (existsUnique_adellQParam h.1 h.2).exists.choose else 1 / 2 :=
  rfl

/-- For $1 \le m < n$, `adellQParam n m` lies in $(0, 1)$. -/
theorem adellQParam_mem_Ioo {m n : ℕ} (hm : 1 ≤ m) (hmn : m < n) :
    adellQParam n m ∈ Set.Ioo (0 : ℝ) 1 := by
  rw [adellQParam_def]
  split_ifs with h
  · exact (existsUnique_adellQParam hm hmn).exists.choose_spec.1
  · exact absurd ⟨hm, hmn⟩ h

/-- For $1 \le m < n$, `adellQParam n m` solves $\mathrm{adellMean}(q, m) = n - m$. -/
theorem adellMean_adellQParam {m n : ℕ} (hm : 1 ≤ m) (hmn : m < n) :
    adellMean (adellQParam n m) m = (n - m : ℝ) := by
  rw [adellQParam_def]
  split_ifs with h
  · exact (existsUnique_adellQParam hm hmn).exists.choose_spec.2
  · exact absurd ⟨hm, hmn⟩ h

/-- Any $q \in (0, 1)$ solving $\mathrm{adellMean}(q, m) = n - m$ equals `adellQParam n m`. -/
theorem adellQParam_eq_of_eq {m n : ℕ} (hm : 1 ≤ m) {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1)
    (hmean : adellMean q m = (n - m : ℝ)) :
    adellQParam n m = q := by
  have hpos : (0 : ℝ) < (n : ℝ) - (m : ℝ) := by rw [← hmean]; exact adellMean_pos hm hq
  have hmn : m < n := by exact_mod_cast sub_pos.1 hpos
  exact (strictMonoOn_adellMean hm).injOn
    (Set.Ioo_subset_Ico_self (adellQParam_mem_Ioo hm hmn))
    (Set.Ioo_subset_Ico_self hq) ((adellMean_adellQParam hm hmn).trans hmean.symm)

/-- At the boundary $n = m$ (with $m \ge 1$), no $q \in (0, 1)$ satisfies
$\mathrm{adellMean}(q, m) = m - m$. -/
theorem not_exists_adellQParam_of_eq {m : ℕ} (hm : 1 ≤ m) :
    ¬ ∃ q ∈ Set.Ioo (0 : ℝ) 1, adellMean q m = (m - m : ℝ) := by
  rintro ⟨q, hq, hmean⟩
  linarith [adellMean_pos hm hq]

end SaddlePointParam

/-! ### Variances of $W_m(q)$ and $W_{m-1}(q)$ -/

section Variances

/-- Variance $\sigma_m^2(q) = \sum_{j=1}^m \frac{q_j}{(1 - q_j)^2}$ of $W_m(q)$. -/
def adellSigmaSq (q : ℝ) (m : ℕ) : ℝ :=
  ∑ j : Fin m, adellQ q m j / (1 - adellQ q m j) ^ 2

/-- Definitional unfolding of `adellSigmaSq`. -/
theorem adellSigmaSq_def (q : ℝ) (m : ℕ) :
    adellSigmaSq q m = ∑ j : Fin m, adellQ q m j / (1 - adellQ q m j) ^ 2 :=
  rfl

/-- Partial variance $\sigma_{m-1}^2(q) = \sum_{j=1}^{m-1} \frac{qj/m}{(1 - qj/m)^2}$ of
$W_{m-1}(q)$. -/
def adellSigmaPrevSq (q : ℝ) (m : ℕ) : ℝ :=
  ∑ j : Fin (m - 1), (q * adellVQ m j) / (1 - q * adellVQ m j) ^ 2

/-- Definitional unfolding of `adellSigmaPrevSq`. -/
theorem adellSigmaPrevSq_def (q : ℝ) (m : ℕ) :
    adellSigmaPrevSq q m = ∑ j : Fin (m - 1), (q * adellVQ m j) / (1 - q * adellVQ m j) ^ 2 :=
  rfl

/-- Standard deviation $\sigma_m(q) = \sqrt{\sigma_m^2(q)}$. -/
def adellSigma (q : ℝ) (m : ℕ) : ℝ :=
  Real.sqrt (adellSigmaSq q m)

/-- Definitional unfolding of `adellSigma`. -/
theorem adellSigma_def (q : ℝ) (m : ℕ) : adellSigma q m = Real.sqrt (adellSigmaSq q m) :=
  rfl

/-- Standard deviation $\sigma_{m-1}(q) = \sqrt{\sigma_{m-1}^2(q)}$. -/
def adellSigmaPrev (q : ℝ) (m : ℕ) : ℝ :=
  Real.sqrt (adellSigmaPrevSq q m)

/-- Definitional unfolding of `adellSigmaPrev`. -/
theorem adellSigmaPrev_def (q : ℝ) (m : ℕ) :
    adellSigmaPrev q m = Real.sqrt (adellSigmaPrevSq q m) :=
  rfl

/-- Variance identity $\mathrm{Var}(W_m(q)) = \sigma_m^2(q)$ for $q \in [0, 1)$. -/
theorem variance_geomSum_adellProdMeasure {q : ℝ} (hq : q ∈ Set.Ico (0 : ℝ) 1) (m : ℕ) :
    variance (fun ω ↦ (geomSum ω : ℝ)) (adellProdMeasure m q) = adellSigmaSq q m := by
  rw [adellProdMeasure_def, variance_cast_geomSum (adellQ_mem_Ico hq m), adellSigmaSq_def]

/-- Variance decomposition $\sigma_m^2(q) = \sigma_{m-1}^2(q) + \frac{q}{(1 - q)^2}$ for
$m \ge 1$. -/
theorem adellSigmaSq_eq_add {q : ℝ} {m : ℕ} (hm : 1 ≤ m) :
    adellSigmaSq q m = adellSigmaPrevSq q m + q / (1 - q) ^ 2 := by
  rcases m with _ | k
  · omega
  have hlast : adellQ q (k + 1) (Fin.last k) = q := by
    rw [adellQ_def, Fin.val_last]; push_cast
    have hk : ((k : ℝ) + 1) ≠ 0 := by positivity
    field_simp [hk]
  rw [adellSigmaSq_def, Fin.sum_univ_castSucc, hlast, adellSigmaPrevSq_def]
  refine congrArg (· + q / (1 - q) ^ 2) (Finset.sum_congr rfl fun j _ ↦ ?_)
  rw [adellQ_def, adellVQ_def, Fin.val_castSucc]

/-- Nonnegativity of `adellSigmaSq q m` when $0 \le q$. -/
theorem adellSigmaSq_nonneg {q : ℝ} (hq : 0 ≤ q) (m : ℕ) : 0 ≤ adellSigmaSq q m := by
  rw [adellSigmaSq_def]
  exact Finset.sum_nonneg fun j _ ↦
    div_nonneg (by rw [adellQ_def]; exact mul_nonneg hq (by positivity)) (sq_nonneg _)

/-- Nonnegativity of `adellSigmaPrevSq q m` when $0 \le q$. -/
theorem adellSigmaPrevSq_nonneg {q : ℝ} (hq : 0 ≤ q) (m : ℕ) : 0 ≤ adellSigmaPrevSq q m := by
  rw [adellSigmaPrevSq_def]
  exact Finset.sum_nonneg fun j _ ↦
    div_nonneg (mul_nonneg hq (adellVQ_mem_Ioo m j).1.le) (sq_nonneg _)

/-- Positivity of $\sigma_m^2(q)$ for $m \ge 1$ and $q \in (0, 1)$. -/
theorem adellSigmaSq_pos {m : ℕ} (hm : 1 ≤ m) {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    0 < adellSigmaSq q m := by
  rw [adellSigmaSq_def]
  exact Finset.sum_pos
    (fun j _ ↦ div_pos (adellQ_mem_Ioo hq m j).1
      (sq_pos_of_pos (sub_pos.2 (adellQ_mem_Ioo hq m j).2)))
    ⟨⟨0, hm⟩, Finset.mem_univ _⟩

/-- Positivity of $\sigma_{m-1}^2(q)$ for $m \ge 2$ and $q \in (0, 1)$. -/
theorem adellSigmaPrevSq_pos {m : ℕ} (hm : 2 ≤ m) {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    0 < adellSigmaPrevSq q m := by
  rw [adellSigmaPrevSq_def]
  refine Finset.sum_pos (fun j _ ↦ ?_) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  have hv := adellVQ_mem_Ioo m j
  have hlt : q * adellVQ m j < 1 :=
    (mul_le_mul_of_nonneg_left hv.2.le hq.1.le).trans_lt (by simpa using hq.2)
  exact div_pos (mul_pos hq.1 hv.1) (sq_pos_of_pos (sub_pos.2 hlt))

/-- Positivity of $\sigma_m(q)$ for $m \ge 1$ and $q \in (0, 1)$. -/
theorem adellSigma_pos {m : ℕ} (hm : 1 ≤ m) {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    0 < adellSigma q m :=
  Real.sqrt_pos.2 (adellSigmaSq_pos hm hq)

/-- Positivity of $\sigma_{m-1}(q)$ for $m \ge 2$ and $q \in (0, 1)$. -/
theorem adellSigmaPrev_pos {m : ℕ} (hm : 2 ≤ m) {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    0 < adellSigmaPrev q m :=
  Real.sqrt_pos.2 (adellSigmaPrevSq_pos hm hq)

/-- Squaring `adellSigma q m` recovers `adellSigmaSq q m` for $0 \le q$. -/
@[simp]
theorem adellSigma_sq {q : ℝ} (hq : 0 ≤ q) (m : ℕ) : adellSigma q m ^ 2 = adellSigmaSq q m := by
  rw [adellSigma_def, Real.sq_sqrt (adellSigmaSq_nonneg hq m)]

/-- Squaring `adellSigmaPrev q m` recovers `adellSigmaPrevSq q m` for $0 \le q$. -/
@[simp]
theorem adellSigmaPrev_sq {q : ℝ} (hq : 0 ≤ q) (m : ℕ) :
    adellSigmaPrev q m ^ 2 = adellSigmaPrevSq q m := by
  rw [adellSigmaPrev_def, Real.sq_sqrt (adellSigmaPrevSq_nonneg hq m)]

/-- Monotonicity of `q ↦ adellSigmaSq q m` on $[0, 1)$. -/
theorem monoOn_adellSigmaSq (m : ℕ) :
    MonotoneOn (fun q ↦ adellSigmaSq q m) (Set.Ico (0 : ℝ) 1) := by
  intro q₁ hq₁ q₂ hq₂ hle
  dsimp only; rw [adellSigmaSq_def, adellSigmaSq_def]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have hj₁ := adellQ_mem_Ico hq₁ m j
  have hj₂ := adellQ_mem_Ico hq₂ m j
  have hq_le : adellQ q₁ m j ≤ adellQ q₂ m j := by
    rw [adellQ_def, adellQ_def]; exact mul_le_mul_of_nonneg_right hle (by positivity)
  refine div_le_div₀ hj₂.1 hq_le (sq_pos_of_pos (sub_pos.2 hj₂.2)) ?_
  exact sq_le_sq' (by linarith [hj₁.2, hj₂.2]) (by linarith)

/-- Monotonicity of `q ↦ adellSigmaPrevSq q m` on $[0, 1)$. -/
theorem monoOn_adellSigmaPrevSq (m : ℕ) :
    MonotoneOn (fun q ↦ adellSigmaPrevSq q m) (Set.Ico (0 : ℝ) 1) := by
  intro q₁ hq₁ q₂ hq₂ hle
  dsimp only; rw [adellSigmaPrevSq_def, adellSigmaPrevSq_def]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have hv := adellVQ_mem_Ioo m j
  have hj₁_lt : q₁ * adellVQ m j < 1 :=
    (mul_le_mul_of_nonneg_left hv.2.le hq₁.1).trans_lt (by simpa using hq₁.2)
  have hj₂_lt : q₂ * adellVQ m j < 1 :=
    (mul_le_mul_of_nonneg_left hv.2.le hq₂.1).trans_lt (by simpa using hq₂.2)
  have hnum : q₁ * adellVQ m j ≤ q₂ * adellVQ m j := mul_le_mul_of_nonneg_right hle hv.1.le
  refine div_le_div₀ (mul_nonneg hq₂.1 hv.1.le) hnum (sq_pos_of_pos (sub_pos.2 hj₂_lt)) ?_
  exact sq_le_sq' (by linarith [hj₁_lt, hj₂_lt]) (by linarith)

end Variances

/-! ### Characteristic-Function Expansion with Cubic Taylor Remainder -/

section CharFunExpansion

private lemma hasSum_nat_add_one_mul_pow {r : ℝ} (hr : r ∈ Set.Ico (0 : ℝ) 1) :
    HasSum (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) * r ^ (k + 1)) (r / (1 - r) ^ 2) := by
  have hp0 : geomFailProb r ≠ 0 := geomFailProb_ne_zero hr.2
  have hint : Integrable (Nat.cast : ℕ → ℝ) (geometricMeasure (geomFailProb r)) := by
    simpa only [geomFailMeasure_def] using integrable_cast_geomFailMeasure r
  have hs : HasSum (fun k : ℕ ↦ (1 - r) * r ^ k * (k : ℝ)) (r / (1 - r)) := by
    have h0 := hasSum_integral_geometricMeasure hp0 hint
    rw [← geomFailMeasure_def, integral_geomFailMeasure_cast hr] at h0
    refine h0.congr_fun fun k ↦ ?_
    rw [smul_eq_mul, coe_geomFailProb ⟨hr.1, hr.2.le⟩, sub_sub_cancel]; ring
  have hs0 : HasSum (fun k : ℕ ↦ (1 - r) * r ^ k * (k : ℝ))
      (r / (1 - r) + ∑ i ∈ Finset.range 1, (1 - r) * r ^ i * (i : ℝ)) := by simpa using hs
  have hs1 := (hasSum_nat_add_iff 1).2 hs0
  have h1r : 1 - r ≠ 0 := (sub_pos.2 hr.2).ne'
  refine (hs1.mul_left (1 - r)⁻¹).congr_fun (fun k ↦ ?_) |>.trans_eq (by field_simp [h1r])
  rw [← mul_assoc, ← mul_assoc, inv_mul_cancel₀ h1r, one_mul, mul_comm]

private lemma hasSum_nat_add_one_sq_mul_pow {r : ℝ} (hr : r ∈ Set.Ico (0 : ℝ) 1) :
    HasSum (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) ^ 2 * r ^ (k + 1))
      ((r + r ^ 2) / (1 - r) ^ 3) := by
  have hp0 : geomFailProb r ≠ 0 := geomFailProb_ne_zero hr.2
  have hint : Integrable (fun k : ℕ ↦ (k : ℝ) ^ 2) (geometricMeasure (geomFailProb r)) := by
    simpa only [geomFailMeasure_def] using integrable_pow_cast_geomFailMeasure r 2
  have hs : HasSum (fun k : ℕ ↦ (1 - r) * r ^ k * (k : ℝ) ^ 2) ((r + r ^ 2) / (1 - r) ^ 2) := by
    have h0 := hasSum_integral_geometricMeasure hp0 hint
    rw [← geomFailMeasure_def, integral_sq_geomFailMeasure_cast hr] at h0
    refine h0.congr_fun fun k ↦ ?_
    rw [smul_eq_mul, coe_geomFailProb ⟨hr.1, hr.2.le⟩, sub_sub_cancel]; ring
  have hs0 : HasSum (fun k : ℕ ↦ (1 - r) * r ^ k * (k : ℝ) ^ 2)
      ((r + r ^ 2) / (1 - r) ^ 2 + ∑ i ∈ Finset.range 1, (1 - r) * r ^ i * (i : ℝ) ^ 2) := by
    simpa using hs
  have hs1 := (hasSum_nat_add_iff 1).2 hs0
  have h1r : 1 - r ≠ 0 := (sub_pos.2 hr.2).ne'
  refine (hs1.mul_left (1 - r)⁻¹).congr_fun (fun k ↦ ?_) |>.trans_eq (by field_simp [h1r])
  rw [← mul_assoc, ← mul_assoc, inv_mul_cancel₀ h1r, one_mul, mul_comm]

/-- Single-coordinate cubic error coefficient in the characteristic-function expansion of a
geometric random variable with failure probability `r`. -/
def geomErrorCoeff (r θ : ℝ) : ℂ :=
  (1 / 6 : ℂ) *
    ∑' k : ℕ, ((k + 1 : ℕ) : ℂ) ^ 2 * (r : ℂ) ^ (k + 1) *
      ∫ x : ℝ, Complex.exp (Complex.I * (θ : ℂ) * ((k + 1 : ℕ) : ℂ) * (x : ℂ))
        ∂betaMeasure 1 (3 : ℝ)

/-- Definitional unfolding of `geomErrorCoeff`. -/
theorem geomErrorCoeff_def (r θ : ℝ) :
    geomErrorCoeff r θ =
      (1 / 6 : ℂ) *
        ∑' k : ℕ, ((k + 1 : ℕ) : ℂ) ^ 2 * (r : ℂ) ^ (k + 1) *
          ∫ x : ℝ, Complex.exp (Complex.I * (θ : ℂ) * ((k + 1 : ℕ) : ℂ) * (x : ℂ))
            ∂betaMeasure 1 (3 : ℝ) :=
  rfl

private lemma norm_integral_cexp_beta3 (θ : ℝ) (k : ℕ) :
    ‖∫ x : ℝ, Complex.exp (Complex.I * (θ : ℂ) * ((k + 1 : ℕ) : ℂ) * (x : ℂ))
      ∂betaMeasure 1 (3 : ℝ)‖ ≤ 1 := by
  have _ : IsProbabilityMeasure (betaMeasure 1 (3 : ℝ)) :=
    isProbabilityMeasureBeta one_pos (by norm_num)
  have hle :
      ‖∫ x : ℝ, Complex.exp (Complex.I * (θ : ℂ) * ((k + 1 : ℕ) : ℂ) * (x : ℂ))
          ∂betaMeasure 1 (3 : ℝ)‖ ≤
        1 * (betaMeasure 1 (3 : ℝ)).real Set.univ := by
    refine norm_integral_le_of_norm_le_const (ae_of_all _ fun x ↦ ?_)
    have harg : Complex.I * (θ : ℂ) * ((k + 1 : ℕ) : ℂ) * (x : ℂ) =
        Complex.I * ((θ * ((k + 1 : ℕ) : ℝ) * x : ℝ) : ℂ) := by push_cast; ring
    rw [harg, Complex.norm_exp_I_mul_ofReal]
  simpa only [probReal_univ, mul_one] using hle

private lemma summable_geomErrorCoeff_series {r : ℝ} (hr : r ∈ Set.Ico (0 : ℝ) 1) (θ : ℝ) :
    Summable (fun k : ℕ ↦
      ((k + 1 : ℕ) : ℂ) ^ 2 * (r : ℂ) ^ (k + 1) *
        ∫ x : ℝ, Complex.exp (Complex.I * (θ : ℂ) * ((k + 1 : ℕ) : ℂ) * (x : ℂ))
          ∂betaMeasure 1 (3 : ℝ)) := by
  refine Summable.of_norm_bounded (hasSum_nat_add_one_sq_mul_pow hr).summable fun k ↦ ?_
  rw [norm_mul, norm_mul, norm_pow, Complex.norm_natCast, norm_pow, Complex.norm_real,
    Real.norm_of_nonneg hr.1]
  have hpos : 0 ≤ ((k + 1 : ℕ) : ℝ) ^ 2 * r ^ (k + 1) :=
    mul_nonneg (sq_nonneg _) (pow_nonneg hr.1 _)
  simpa only [mul_one] using mul_le_mul_of_nonneg_left (norm_integral_cexp_beta3 θ k) hpos

private lemma norm_geomErrorCoeff_le {r q : ℝ} (hr : r ∈ Set.Ico (0 : ℝ) 1) (hrq : r ≤ q)
    (hq : q < 1) (θ : ℝ) :
    ‖geomErrorCoeff r θ‖ ≤ (r / (1 - r) ^ 2) / (3 * (1 - q)) := by
  have hs := summable_geomErrorCoeff_series hr θ
  have hsum_bd :
      ‖∑' k : ℕ, ((k + 1 : ℕ) : ℂ) ^ 2 * (r : ℂ) ^ (k + 1) *
          ∫ x : ℝ, Complex.exp (Complex.I * (θ : ℂ) * ((k + 1 : ℕ) : ℂ) * (x : ℂ))
            ∂betaMeasure 1 (3 : ℝ)‖ ≤
        (r + r ^ 2) / (1 - r) ^ 3 := by
    refine (norm_tsum_le_tsum_norm hs.norm).trans ?_
    refine (Summable.tsum_le_tsum (fun k ↦ ?_) hs.norm
      (hasSum_nat_add_one_sq_mul_pow hr).summable).trans_eq
      (hasSum_nat_add_one_sq_mul_pow hr).tsum_eq
    rw [norm_mul, norm_mul, norm_pow, Complex.norm_natCast, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg hr.1]
    have hpos : 0 ≤ ((k + 1 : ℕ) : ℝ) ^ 2 * r ^ (k + 1) :=
      mul_nonneg (sq_nonneg _) (pow_nonneg hr.1 _)
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (norm_integral_cexp_beta3 θ k) hpos
  have hrr : r + r ^ 2 ≤ 2 * r := by nlinarith [hr.1, hr.2]
  have h1r : 0 < 1 - r := sub_pos.2 hr.2
  have h1q : 0 < 1 - q := sub_pos.2 hq
  calc
    ‖geomErrorCoeff r θ‖ = (1 / 6) *
        ‖∑' k : ℕ, ((k + 1 : ℕ) : ℂ) ^ 2 * (r : ℂ) ^ (k + 1) *
          ∫ x : ℝ, Complex.exp (Complex.I * (θ : ℂ) * ((k + 1 : ℕ) : ℂ) * (x : ℂ))
            ∂betaMeasure 1 (3 : ℝ)‖ := by
      rw [geomErrorCoeff_def, norm_mul, show ‖(1 / 6 : ℂ)‖ = 1 / 6 by norm_num]
    _ ≤ (1 / 6) * ((r + r ^ 2) / (1 - r) ^ 3) :=
      mul_le_mul_of_nonneg_left hsum_bd (by norm_num)
    _ ≤ (1 / 6) * ((2 * r) / ((1 - q) * (1 - r) ^ 2)) := by
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      rw [show (1 - r) ^ 3 = (1 - r) * (1 - r) ^ 2 by ring]
      exact div_le_div₀ (mul_nonneg (by norm_num) hr.1) hrr (mul_pos h1q (sq_pos_of_pos h1r))
        (mul_le_mul_of_nonneg_right (sub_le_sub_left hrq 1) (sq_nonneg _))
    _ = (r / (1 - r) ^ 2) / (3 * (1 - q)) := by field_simp [h1r.ne', h1q.ne']; ring

private lemma char_geomFailMeasure_centered_eq {r : ℝ} (hr : r ∈ Set.Ico (0 : ℝ) 1) (θ : ℝ) :
    ∫ k : ℕ, Complex.exp (Complex.I * (θ : ℂ) * ((k : ℂ) - ((r / (1 - r) : ℝ) : ℂ)))
        ∂geomFailMeasure r =
      Complex.exp (-((r / (1 - r) ^ 2 : ℝ) : ℂ) * (θ : ℂ) ^ 2 / 2 -
        Complex.I * geomErrorCoeff r θ * (θ : ℂ) ^ 3) := by
  have hr_norm : ‖(r : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg hr.1]; exact hr.2
  have hre_norm : ‖(r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))‖ < 1 := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.1, Complex.norm_exp_I_mul_ofReal,
      mul_one]
    exact hr.2
  have hlog1 : HasSum (fun k : ℕ ↦ (r : ℂ) ^ (k + 1) / ((k + 1 : ℕ) : ℂ))
      (-Complex.log (1 - (r : ℂ))) := by
    simpa only [Nat.cast_add, Nat.cast_one] using Complex.hasSum_taylorSeries_neg_log' hr_norm
  have hlog2 :
      HasSum (fun k : ℕ ↦
          ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ^ (k + 1) / ((k + 1 : ℕ) : ℂ))
        (-Complex.log (1 - (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))) := by
    simpa only [Nat.cast_add, Nat.cast_one] using Complex.hasSum_taylorSeries_neg_log' hre_norm
  have h1r_ne : (1 - (r : ℂ)) ≠ 0 :=
    sub_ne_zero.2 fun h ↦ hr.2.ne (Complex.ofReal_inj.1 h.symm)
  have h1re_ne : (1 - (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ≠ 0 := fun h ↦ by
    have hnorm : ‖(r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))‖ = 1 := by
      rw [← sub_eq_zero.1 h]; simp
    linarith
  have hexp_inv1 :
      (1 - (r : ℂ)) = Complex.exp (-∑' k : ℕ, (r : ℂ) ^ (k + 1) / ((k + 1 : ℕ) : ℂ)) := by
    rw [hlog1.tsum_eq, neg_neg, Complex.exp_log h1r_ne]
  have hexp_inv2 :
      (1 - (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))⁻¹ =
        Complex.exp (∑' k : ℕ,
          ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ^ (k + 1) / ((k + 1 : ℕ) : ℂ)) := by
    rw [hlog2.tsum_eq, Complex.exp_neg, Complex.exp_log h1re_ne]
  have hmean_sum : HasSum (fun k : ℕ ↦ (r : ℂ) ^ (k + 1)) ((r : ℂ) / (1 - (r : ℂ))) :=
    ((hasSum_geometric_of_norm_lt_one hr_norm).mul_left (r : ℂ)).congr_fun fun k ↦ by
      rw [pow_succ']
  have hvar_sum :
      HasSum (fun k : ℕ ↦ ((k + 1 : ℕ) : ℂ) * (r : ℂ) ^ (k + 1))
        (((r / (1 - r) ^ 2 : ℝ) : ℂ)) :=
    (Complex.ofRealCLM.hasSum (hasSum_nat_add_one_mul_pow hr)).congr_fun fun k ↦ by
      simp [Complex.ofRealCLM_apply]
  let E : ℕ → ℂ := fun k ↦
    ∫ x : ℝ, Complex.exp (Complex.I * (θ : ℂ) * ((k + 1 : ℕ) : ℂ) * (x : ℂ))
      ∂betaMeasure 1 (3 : ℝ)
  have hterm (k : ℕ) :
      -((θ : ℂ) ^ 2 / 2) * (((k + 1 : ℕ) : ℂ) * (r : ℂ) ^ (k + 1)) -
          Complex.I * (θ : ℂ) ^ 3 * ((1 / 6 : ℂ) * (((k + 1 : ℕ) : ℂ) ^ 2 * (r : ℂ) ^ (k + 1) *
            E k)) =
        ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ^ (k + 1) / ((k + 1 : ℕ) : ℂ) -
          (r : ℂ) ^ (k + 1) / ((k + 1 : ℕ) : ℂ) -
          Complex.I * (θ : ℂ) * (r : ℂ) ^ (k + 1) := by
    have hk_ne : ((k + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero k)
    have hcexp_pow :
        Complex.exp (Complex.I * (θ : ℂ)) ^ (k + 1) =
          Complex.exp (Complex.I * (θ : ℂ) * ((k + 1 : ℕ) : ℂ)) := by
      rw [← Complex.exp_nat_mul]; congr 1; ring
    have htay := cexp_eq_sum_add_integral_betaMeasure (k := 3) (by norm_num)
      (Complex.I * (θ : ℂ) * ((k + 1 : ℕ) : ℂ))
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero,
      Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one, Nat.factorial_two,
      Nat.cast_ofNat] at htay
    change _ = 1 + _ + _ + _ / ((3 : ℕ).factorial : ℂ) * E k at htay
    rw [show ((3 : ℕ).factorial : ℂ) = 6 by norm_num [Nat.factorial]] at htay
    have hpow2 : (Complex.I * (θ : ℂ) * ((k + 1 : ℕ) : ℂ)) ^ 2 =
        -(θ : ℂ) ^ 2 * ((k + 1 : ℕ) : ℂ) ^ 2 := by
      rw [mul_pow, mul_pow, Complex.I_sq]; ring
    have hpow3 : (Complex.I * (θ : ℂ) * ((k + 1 : ℕ) : ℂ)) ^ 3 =
        -Complex.I * (θ : ℂ) ^ 3 * ((k + 1 : ℕ) : ℂ) ^ 3 := by
      calc (Complex.I * (θ : ℂ) * ((k + 1 : ℕ) : ℂ)) ^ 3
          = Complex.I ^ 2 * Complex.I * (θ : ℂ) ^ 3 * ((k + 1 : ℕ) : ℂ) ^ 3 := by ring
        _ = _ := by rw [Complex.I_sq]; ring
    rw [mul_pow, hcexp_pow, htay, hpow2, hpow3]
    field_simp [hk_ne]; ring
  have hsum_left :
      HasSum (fun k : ℕ ↦
          ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ^ (k + 1) / ((k + 1 : ℕ) : ℂ) -
            (r : ℂ) ^ (k + 1) / ((k + 1 : ℕ) : ℂ) - Complex.I * (θ : ℂ) * (r : ℂ) ^ (k + 1))
        ((∑' k : ℕ, ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ^ (k + 1) /
            ((k + 1 : ℕ) : ℂ)) - (∑' k : ℕ, (r : ℂ) ^ (k + 1) / ((k + 1 : ℕ) : ℂ)) -
          Complex.I * (θ : ℂ) * ((r / (1 - r) : ℝ) : ℂ)) :=
    (hlog2.summable.hasSum.sub hlog1.summable.hasSum).sub
      (by simpa only [Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_one] using
        hmean_sum.mul_left (Complex.I * (θ : ℂ)))
  have herr_sum :
      HasSum (fun k : ℕ ↦ (1 / 6 : ℂ) * (((k + 1 : ℕ) : ℂ) ^ 2 * (r : ℂ) ^ (k + 1) * E k))
        (geomErrorCoeff r θ) := by
    rw [geomErrorCoeff_def]
    exact (summable_geomErrorCoeff_series hr θ).hasSum.mul_left (1 / 6 : ℂ)
  have hsum_right :
      HasSum (fun k : ℕ ↦
          -((θ : ℂ) ^ 2 / 2) * (((k + 1 : ℕ) : ℂ) * (r : ℂ) ^ (k + 1)) -
            Complex.I * (θ : ℂ) ^ 3 * ((1 / 6 : ℂ) * (((k + 1 : ℕ) : ℂ) ^ 2 * (r : ℂ) ^ (k + 1) *
              E k)))
        (-((θ : ℂ) ^ 2 / 2) * (((r / (1 - r) ^ 2 : ℝ) : ℂ)) -
          Complex.I * (θ : ℂ) ^ 3 * geomErrorCoeff r θ) :=
    (hvar_sum.mul_left (-((θ : ℂ) ^ 2 / 2))).sub (herr_sum.mul_left (Complex.I * (θ : ℂ) ^ 3))
  have hexp_eq := (hsum_left.congr_fun hterm).unique hsum_right
  have hint_shift :
      ∫ k : ℕ, Complex.exp (Complex.I * (θ : ℂ) * ((k : ℂ) - ((r / (1 - r) : ℝ) : ℂ)))
          ∂geomFailMeasure r =
        Complex.exp (-Complex.I * (θ : ℂ) * ((r / (1 - r) : ℝ) : ℂ)) *
          ((1 - (r : ℂ)) / (1 - (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))) := by
    rw [← integral_exp_I_mul_geomFailMeasure hr θ, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun k ↦ ?_)
    dsimp only; rw [← Complex.exp_add]; congr 1; ring
  rw [hint_shift, hexp_inv1]
  nth_rw 2 [div_eq_mul_inv]
  rw [hexp_inv2, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  linear_combination hexp_eq

/-- The cubic error coefficient $a_m(\theta)$ in the characteristic-function expansion of
$W_m(q) - \mathbb{E}[W_m(q)]$. -/
def adellErrorCoeff (q : ℝ) (m : ℕ) (θ : ℝ) : ℂ :=
  ∑ j : Fin m, geomErrorCoeff (adellQ q m j) θ

/-- Definitional unfolding of `adellErrorCoeff`. -/
theorem adellErrorCoeff_def (q : ℝ) (m : ℕ) (θ : ℝ) :
    adellErrorCoeff q m θ = ∑ j : Fin m, geomErrorCoeff (adellQ q m j) θ :=
  rfl

/-- Uniform upper bound $|a_m(\theta)| \le \frac{\sigma_m^2}{3(1 - q)}$ for $q \in [0, 1)$ and
all $\theta \in \mathbb{R}$. -/
theorem norm_adellErrorCoeff_le {q : ℝ} (hq : q ∈ Set.Ico (0 : ℝ) 1) (m : ℕ) (θ : ℝ) :
    ‖adellErrorCoeff q m θ‖ ≤ adellSigmaSq q m / (3 * (1 - q)) := by
  rw [adellErrorCoeff_def, adellSigmaSq_def, Finset.sum_div]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  have hj := adellQ_mem_Ico hq m j
  have hj_le : adellQ q m j ≤ q := by
    rw [adellQ_def]
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.2 (Nat.lt_of_le_of_lt (Nat.zero_le j.1) j.isLt)
    exact mul_le_of_le_one_right hq.1
      ((div_le_one hm_pos).2 (by exact_mod_cast Nat.succ_le_of_lt j.isLt))
  exact norm_geomErrorCoeff_le hj hj_le hq.2 θ

/-- Product formula for the centered characteristic function of $W_m(q)$ for $q \in [0, 1)$. -/
theorem char_centered_adellProdMeasure_eq {q : ℝ} (hq : q ∈ Set.Ico (0 : ℝ) 1)
    (m : ℕ) (θ : ℝ) :
    ∫ ω, Complex.exp (Complex.I * (θ : ℂ) * ((geomSum ω : ℂ) - (adellMean q m : ℂ)))
        ∂adellProdMeasure m q =
      Complex.exp (-Complex.I * (θ : ℂ) * (adellMean q m : ℂ)) *
        ∏ j : Fin m, (1 - (adellQ q m j : ℂ)) /
          (1 - (adellQ q m j : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) := by
  have h1 :
      (fun ω : Fin m → ℕ ↦
          Complex.exp (Complex.I * (θ : ℂ) * ((geomSum ω : ℂ) - (adellMean q m : ℂ)))) =
        fun ω ↦ Complex.exp (-Complex.I * (θ : ℂ) * (adellMean q m : ℂ)) *
          Complex.exp (Complex.I * (θ : ℂ) * (geomSum ω : ℂ)) := by
    ext ω; rw [← Complex.exp_add]; congr 1; ring
  rw [h1, integral_const_mul, adellProdMeasure_def,
    integral_exp_I_mul_geomSum (adellQ_mem_Ico hq m) θ]

/-- Characteristic-function expansion of $W_m(q) - \mathbb{E}[W_m(q)]$ for $q \in [0, 1)$:
$$\mathbb{E}\!\left[e^{i \theta (W_m(q) - \mathbb{E}[W_m(q)])}\right]
  = \exp\!\left(-\frac{\sigma_m^2 \theta^2}{2} - i a_m(\theta) \theta^3\right).$$ -/
theorem integral_cexp_sub_adellMean {q : ℝ} (hq : q ∈ Set.Ico (0 : ℝ) 1) (m : ℕ) (θ : ℝ) :
    ∫ ω, Complex.exp (Complex.I * (θ : ℂ) * ((geomSum ω : ℂ) - (adellMean q m : ℂ)))
        ∂adellProdMeasure m q =
      Complex.exp (-((adellSigmaSq q m : ℂ) * (θ : ℂ) ^ 2 / 2) -
        Complex.I * adellErrorCoeff q m θ * (θ : ℂ) ^ 3) := by
  have hadell := adellQ_mem_Ico hq m
  have h2 (j : Fin m) :
      (∫ k : ℕ, Complex.exp (Complex.I * (θ : ℂ) *
            ((k : ℂ) - ((adellQ q m j / (1 - adellQ q m j) : ℝ) : ℂ)))
          ∂geomFailMeasure (adellQ q m j)) =
        Complex.exp (-Complex.I * (θ : ℂ) * ((adellQ q m j / (1 - adellQ q m j) : ℝ) : ℂ)) *
          ∫ k : ℕ, Complex.exp (Complex.I * (θ : ℂ) * (k : ℂ))
            ∂geomFailMeasure (adellQ q m j) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun k ↦ ?_)
    dsimp only; rw [← Complex.exp_add]; congr 1; ring
  have hprod :
      ∫ ω, Complex.exp (Complex.I * (θ : ℂ) * ((geomSum ω : ℂ) - (adellMean q m : ℂ)))
          ∂adellProdMeasure m q =
        ∏ j : Fin m,
          ∫ k : ℕ, Complex.exp (Complex.I * (θ : ℂ) *
              ((k : ℂ) - ((adellQ q m j / (1 - adellQ q m j) : ℝ) : ℂ)))
            ∂geomFailMeasure (adellQ q m j) := by
    rw [char_centered_adellProdMeasure_eq hq m θ]
    simp_rw [h2, integral_exp_I_mul_geomFailMeasure (hadell _) θ, Finset.prod_mul_distrib,
      ← Complex.exp_sum]
    congr 2; rw [adellMean_def, Complex.ofReal_sum, Finset.mul_sum]
  rw [hprod]
  simp_rw [char_geomFailMeasure_centered_eq (hadell _) θ, ← Complex.exp_sum]
  congr 1
  have hsum_term (j : Fin m) :
      -((adellQ q m j / (1 - adellQ q m j) ^ 2 : ℝ) : ℂ) * (θ : ℂ) ^ 2 / 2 -
          Complex.I * geomErrorCoeff (adellQ q m j) θ * (θ : ℂ) ^ 3 =
        -((θ : ℂ) ^ 2 / 2) * ((adellQ q m j / (1 - adellQ q m j) ^ 2 : ℝ) : ℂ) +
          -(Complex.I * (θ : ℂ) ^ 3) * geomErrorCoeff (adellQ q m j) θ := by ring
  simp_rw [hsum_term, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [← Complex.ofReal_sum, ← adellSigmaSq_def, ← adellErrorCoeff_def]
  ring

end CharFunExpansion

end

end Papers.arxiv_2407_08246
