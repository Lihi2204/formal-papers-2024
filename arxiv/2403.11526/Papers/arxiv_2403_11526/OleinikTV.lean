module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabio Ancona, Mohamed Bentaibi, Francesco
   Rossi, "On the continuum limit of the Follow-the-Leader model and its stability",
   arXiv:2403.11526, https://arxiv.org/abs/2403.11526, DOI:
   https://doi.org/10.3934/dcds.2024132. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_11526.FtlDynamics

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Basic.Real.Sign
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Discrete Oleinik Condition and Total Variation Bounds

This module establishes the discrete Oleinik-type one-sided estimate for Follow-the-Leader (FtL)
evolutions under the standing velocity assumptions `(V1)` and `(V2)`, together with the discrete
total variation contraction property under `(V1)` and the uniform total variation bounds for
positive times under `(V1)` and `(V2)`.

## Main declarations

* `Papers.arxiv_2403_11526.discreteTotalVariation`,
  `Papers.arxiv_2403_11526.discreteVelTotalVariation`: total variation functionals of the
  discrete density and composed velocity profile on $\mathbb{R}$.
* `Papers.arxiv_2403_11526.discreteOleinikRatio`,
  `Papers.arxiv_2403_11526.discreteOleinik_mul_le_one`,
  `Papers.arxiv_2403_11526.discreteOleinik_le_one_div`,
  `Papers.arxiv_2403_11526.discreteOleinik_last_le_one_div`,
  `Papers.arxiv_2403_11526.not_discreteOleinik_at_zero`: non-divided and divided discrete
  Oleinik estimates, together with an explicit counterexample at $t = 0$ to the unguarded divided
  form.
* `Papers.arxiv_2403_11526.discreteTotalVariation_le_init`: contractivity of the discrete density
  total variation along FtL solutions under `IsVelocityV1`.
* `Papers.arxiv_2403_11526.discreteVelTotalVariation_le_two_mul_vmax_add`,
  `Papers.arxiv_2403_11526.discreteVelTotalVariation_le_oleinik`,
  `Papers.arxiv_2403_11526.discreteTotalVariation_le_mul_discreteVelTotalVariation`,
  `Papers.arxiv_2403_11526.discreteTotalVariation_le_of_isVelocityV2`,
  `Papers.arxiv_2403_11526.exists_discreteTotalVariation_le_of_isVelocityV2`: uniform velocity
  and density total variation estimates for $t > 0$ and $t \ge \delta > 0$ under `IsVelocityV1`
  and `IsVelocityV2`.

## Source correspondence (`arXiv:2403.11526v1`)

* Discrete Oleinik-type condition.
* Discrete total variation contraction and uniform BV estimates.

## Formalization Notes

* In Lemma 2.7 (`main.tex:1011`), the divided inequality
  $\frac{v(\rho_{j+1}^N(t)) - v(\rho_j^N(t))}{x_{j+1}^N(t) - x_j^N(t)} \le \frac{1}{t}$ is stated
  for all $t \ge 0$; under Lean's totalization $1 / 0 = 0$ (and as a meaningful quotient without
  division by zero), this requires $t > 0$ (`discreteOleinik_le_one_div`), whereas at $t \ge 0$
  only the non-divided form `t * discreteOleinikRatio v N x t j ≤ 1` (`discreteOleinik_mul_le_one`)
  holds unconditionally, as shown by `not_discreteOleinik_at_zero`.
* In the proof of Proposition 3.4(ii) (`main.tex:1124`), the exterior value of $v(\rho^{E,N}(t))$
  is $v(0) = v_{\max}$ (giving boundary jumps $|v(\rho_0^N) - v(0)| + |v(\rho_{N-1}^N) - v(0)|$),
  which yields $\mathrm{TV}(v(\rho^{E,N}(t)); \mathbb{R}) \le 2 v_{\max} + 2 (\bar{x}_N -
  \bar{x}_0) / t$ (hence also $\le 4 v_{\max} + 2 (\bar{x}_N - \bar{x}_0) / t$), and under
  `HasUniformBoundedInitialSupport x K` the initial span $\bar{x}_N - \bar{x}_0$ is bounded by
  the diameter of $K$ rather than its Lebesgue measure (which can be zero for finite $K$).
-/

public section

noncomputable section

namespace Papers.arxiv_2403_11526

open MeasureTheory Set Filter
open scoped NNReal Topology

/-! ### Discrete total variation functionals -/

/-- Discrete total variation $\mathrm{TV}(\rho^{E,N}(t); \mathbb{R}) = \rho_0^N(t) +
\sum_{j=0}^{N-2} |\rho_{j+1}^N(t) - \rho_j^N(t)| + \rho_{N-1}^N(t)$ for $N > 0$ (and $0$ for
$N = 0$). -/
def discreteTotalVariation (N : ℕ) (x : ℝ → Fin (N + 1) → ℝ) (t : ℝ) : ℝ :=
  if hN : 0 < N then
    discreteDensity N x t ⟨0, hN⟩ +
      (∑ j : Fin (N - 1),
        |discreteDensity N x t ⟨j.val + 1, by omega⟩ -
          discreteDensity N x t ⟨j.val, by omega⟩|) +
      discreteDensity N x t ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩
  else 0

lemma discreteTotalVariation_def (N : ℕ) (x : ℝ → Fin (N + 1) → ℝ) (t : ℝ) :
    discreteTotalVariation N x t =
      if hN : 0 < N then
        discreteDensity N x t ⟨0, hN⟩ +
          (∑ j : Fin (N - 1),
            |discreteDensity N x t ⟨j.val + 1, by omega⟩ -
              discreteDensity N x t ⟨j.val, by omega⟩|) +
          discreteDensity N x t ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩
      else 0 := by rfl

@[simp, grind =]
lemma discreteTotalVariation_apply (N : ℕ) (x : ℝ → Fin (N + 1) → ℝ) (t : ℝ) :
    discreteTotalVariation N x t =
      if hN : 0 < N then
        discreteDensity N x t ⟨0, hN⟩ +
          (∑ j : Fin (N - 1),
            |discreteDensity N x t ⟨j.val + 1, by omega⟩ -
              discreteDensity N x t ⟨j.val, by omega⟩|) +
          discreteDensity N x t ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩
      else 0 := by rfl

/-- Evaluation of `discreteTotalVariation` when $0 < N$. -/
lemma discreteTotalVariation_of_pos {N : ℕ} (hN : 0 < N) (x : ℝ → Fin (N + 1) → ℝ) (t : ℝ) :
    discreteTotalVariation N x t =
      discreteDensity N x t ⟨0, hN⟩ +
        (∑ j : Fin (N - 1),
          |discreteDensity N x t ⟨j.val + 1, by omega⟩ -
            discreteDensity N x t ⟨j.val, by omega⟩|) +
        discreteDensity N x t ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ := by
  simp [hN]

/-- Evaluation of `discreteTotalVariation` when $N = 0$. -/
lemma discreteTotalVariation_zero (x : ℝ → Fin 1 → ℝ) (t : ℝ) :
    discreteTotalVariation 0 x t = 0 := by simp

/-- Non-negativity of `discreteTotalVariation` along any FtL solution for $t \ge 0$. -/
theorem IsFtLSolution.discreteTotalVariation_nonneg {v : ℝ → ℝ} {N : ℕ}
    {xBar : Fin (N + 1) → ℝ} {x : ℝ → Fin (N + 1) → ℝ} (hx : IsFtLSolution v N xBar x)
    {t : ℝ} (ht : 0 ≤ t) : 0 ≤ discreteTotalVariation N x t := by
  rw [discreteTotalVariation_of_pos hx.pos]
  have h0 := (hx.discreteDensity_mem_Ioc ht ⟨0, hx.pos⟩).1.le
  have hlast := (hx.discreteDensity_mem_Ioc ht ⟨N - 1, Nat.sub_lt hx.pos zero_lt_one⟩).1.le
  have hsum : 0 ≤ ∑ j : Fin (N - 1),
      |discreteDensity N x t ⟨j.val + 1, by omega⟩ -
        discreteDensity N x t ⟨j.val, by omega⟩| :=
    Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  linarith

/-- Total variation on $\mathbb{R}$ of the composed velocity profile $v(\rho^{E,N}(t))$ (which
takes value $v(0)$ outside $[x_0(t), x_N(t))$):
$|v(\rho_0^N(t)) - v(0)| + \sum_{j=0}^{N-2} |v(\rho_{j+1}^N(t)) - v(\rho_j^N(t))| +
|v(\rho_{N-1}^N(t)) - v(0)|$ for $N > 0$, and $0$ for $N = 0$. -/
def discreteVelTotalVariation (v : ℝ → ℝ) (N : ℕ) (x : ℝ → Fin (N + 1) → ℝ) (t : ℝ) : ℝ :=
  if hN : 0 < N then
    |v (discreteDensity N x t ⟨0, hN⟩) - v 0| +
      (∑ j : Fin (N - 1),
        |v (discreteDensity N x t ⟨j.val + 1, by omega⟩) -
          v (discreteDensity N x t ⟨j.val, by omega⟩)|) +
      |v (discreteDensity N x t ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩) - v 0|
  else 0

lemma discreteVelTotalVariation_def (v : ℝ → ℝ) (N : ℕ) (x : ℝ → Fin (N + 1) → ℝ)
    (t : ℝ) :
    discreteVelTotalVariation v N x t =
      if hN : 0 < N then
        |v (discreteDensity N x t ⟨0, hN⟩) - v 0| +
          (∑ j : Fin (N - 1),
            |v (discreteDensity N x t ⟨j.val + 1, by omega⟩) -
              v (discreteDensity N x t ⟨j.val, by omega⟩)|) +
          |v (discreteDensity N x t ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩) - v 0|
      else 0 := by rfl

@[simp, grind =]
lemma discreteVelTotalVariation_apply (v : ℝ → ℝ) (N : ℕ) (x : ℝ → Fin (N + 1) → ℝ)
    (t : ℝ) :
    discreteVelTotalVariation v N x t =
      if hN : 0 < N then
        |v (discreteDensity N x t ⟨0, hN⟩) - v 0| +
          (∑ j : Fin (N - 1),
            |v (discreteDensity N x t ⟨j.val + 1, by omega⟩) -
              v (discreteDensity N x t ⟨j.val, by omega⟩)|) +
          |v (discreteDensity N x t ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩) - v 0|
      else 0 := by rfl

/-- Evaluation of `discreteVelTotalVariation` when $0 < N$. -/
lemma discreteVelTotalVariation_of_pos (v : ℝ → ℝ) {N : ℕ} (hN : 0 < N)
    (x : ℝ → Fin (N + 1) → ℝ) (t : ℝ) :
    discreteVelTotalVariation v N x t =
      |v (discreteDensity N x t ⟨0, hN⟩) - v 0| +
        (∑ j : Fin (N - 1),
          |v (discreteDensity N x t ⟨j.val + 1, by omega⟩) -
            v (discreteDensity N x t ⟨j.val, by omega⟩)|) +
        |v (discreteDensity N x t ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩) - v 0| := by
  simp [hN]

/-- Evaluation of `discreteVelTotalVariation` when $N = 0$. -/
lemma discreteVelTotalVariation_zero (v : ℝ → ℝ) (x : ℝ → Fin 1 → ℝ) (t : ℝ) :
    discreteVelTotalVariation v 0 x t = 0 := by simp

/-- Unconditional non-negativity of `discreteVelTotalVariation`. -/
theorem discreteVelTotalVariation_nonneg (v : ℝ → ℝ) (N : ℕ) (x : ℝ → Fin (N + 1) → ℝ)
    (t : ℝ) : 0 ≤ discreteVelTotalVariation v N x t := by
  rw [discreteVelTotalVariation_apply]
  split_ifs with hN
  · exact add_nonneg (add_nonneg (abs_nonneg _) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))
      (abs_nonneg _)
  · exact le_rfl

/-! ### Discrete Oleinik-type ratio and Lemma 2.7 -/

/-- Discrete Oleinik velocity-difference quotient
$W_j^N(t) = N \rho_j^N(t) (v(\rho_{j+1}^N(t)) - v(\rho_j^N(t)))$ for $j < N - 1$, and
$N \rho_{N-1}^N(t) (v(0) - v(\rho_{N-1}^N(t)))$ at the leading cell $j = N - 1$. -/
def discreteOleinikRatio (v : ℝ → ℝ) (N : ℕ) (x : ℝ → Fin (N + 1) → ℝ) (t : ℝ)
    (j : Fin N) : ℝ :=
  if h : j.val + 1 < N then
    (N : ℝ) * discreteDensity N x t j *
      (v (discreteDensity N x t ⟨j.val + 1, h⟩) - v (discreteDensity N x t j))
  else
    (N : ℝ) * discreteDensity N x t j *
      (v 0 - v (discreteDensity N x t j))

lemma discreteOleinikRatio_def (v : ℝ → ℝ) (N : ℕ) (x : ℝ → Fin (N + 1) → ℝ) (t : ℝ)
    (j : Fin N) :
    discreteOleinikRatio v N x t j =
      if h : j.val + 1 < N then
        (N : ℝ) * discreteDensity N x t j *
          (v (discreteDensity N x t ⟨j.val + 1, h⟩) - v (discreteDensity N x t j))
      else
        (N : ℝ) * discreteDensity N x t j *
          (v 0 - v (discreteDensity N x t j)) := by rfl

@[simp, grind =]
lemma discreteOleinikRatio_apply (v : ℝ → ℝ) (N : ℕ) (x : ℝ → Fin (N + 1) → ℝ) (t : ℝ)
    (j : Fin N) :
    discreteOleinikRatio v N x t j =
      if h : j.val + 1 < N then
        (N : ℝ) * discreteDensity N x t j *
          (v (discreteDensity N x t ⟨j.val + 1, h⟩) - v (discreteDensity N x t j))
      else
        (N : ℝ) * discreteDensity N x t j *
          (v 0 - v (discreteDensity N x t j)) := by rfl

/-- Interior evaluation of `discreteOleinikRatio` as a difference quotient over
$x_{j+1}(t) - x_j(t)$ when $N > 0$. -/
theorem discreteOleinikRatio_eq_div (v : ℝ → ℝ) {N : ℕ} (hN : 0 < N)
    (x : ℝ → Fin (N + 1) → ℝ) (t : ℝ) (j : Fin (N - 1)) :
    discreteOleinikRatio v N x t ⟨j.val, by omega⟩ =
      (v (discreteDensity N x t ⟨j.val + 1, by omega⟩) -
          v (discreteDensity N x t ⟨j.val, by omega⟩)) /
        (x t ⟨j.val + 1, by omega⟩ - x t ⟨j.val, by omega⟩) := by
  have hj : (⟨j.val, by omega⟩ : Fin N).val + 1 < N := by simp; omega
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  rw [discreteOleinikRatio_apply]
  split_ifs with h
  · rw [discreteDensity_apply, Fin.succ_mk, Fin.castSucc_mk]
    have hmul : (N : ℝ) * (((1 : ℝ) / N) / (x t ⟨j.val + 1, by omega⟩ - x t ⟨j.val, by omega⟩)) =
        1 / (x t ⟨j.val + 1, by omega⟩ - x t ⟨j.val, by omega⟩) := by
      rw [mul_div_assoc', mul_one_div_cancel hN_ne]
    rw [hmul, one_div, inv_mul_eq_div]
  · exact absurd hj h

/-- Leading-cell evaluation of `discreteOleinikRatio` at $j = N - 1$ as a difference quotient
over $x_N(t) - x_{N-1}(t)$ when $N > 0$. -/
theorem discreteOleinikRatio_last_eq_div (v : ℝ → ℝ) {N : ℕ} (hN : 0 < N)
    (x : ℝ → Fin (N + 1) → ℝ) (t : ℝ) :
    discreteOleinikRatio v N x t ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ =
      (v 0 - v (discreteDensity N x t ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩)) /
        (x t (Fin.last N) - x t ⟨N - 1, by omega⟩) := by
  have hnot : ¬ ((⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ : Fin N).val + 1 < N) := by simp; omega
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hsucc : (⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ : Fin N).succ = Fin.last N := by
    ext; simp [Fin.last]; omega
  have hcast : (⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ : Fin N).castSucc =
      ⟨N - 1, by omega⟩ := rfl
  rw [discreteOleinikRatio_apply, dite_eq_right_of_eq_false (eq_false hnot),
    discreteDensity_apply, hsucc, hcast]
  have hmul : (N : ℝ) * (((1 : ℝ) / N) / (x t (Fin.last N) - x t ⟨N - 1, by omega⟩)) =
      1 / (x t (Fin.last N) - x t ⟨N - 1, by omega⟩) := by
    rw [mul_div_assoc', mul_one_div_cancel hN_ne]
  rw [hmul, one_div, inv_mul_eq_div]

/-! ### Private analytic helpers for `discreteOleinik_mul_le_one` -/

private lemma exists_monotone_neg_deriv_mul_of_isVelocityV1_isVelocityV2 {v : ℝ → ℝ} {L : ℝ≥0}
    (hv1 : IsVelocityV1 v L) (hv2 : IsVelocityV2 v) :
    ∃ h : ℝ → ℝ, MonotoneOn h (Icc 0 1) ∧ (∀ ρ ∈ Ioc (0 : ℝ) 1, 0 < h ρ) ∧
      ∀ᵐ ρ ∂volume.restrict (Icc 0 1), ρ * deriv v ρ = -h ρ := by
  obtain ⟨_, _, c, hc_neg, hc_ae⟩ := (isVelocityV1_iff v L).mp hv1
  obtain ⟨g, hg_anti, hg_ae⟩ := (isVelocityV2_iff v).mp hv2
  refine ⟨fun ρ ↦ -g ρ, hg_anti.neg, fun ρ hρ ↦ ?_, ?_⟩
  · have hsub : Ioo (0 : ℝ) ρ ⊆ Icc 0 1 :=
      (Ioo_subset_Ioo_right hρ.2).trans Ioo_subset_Icc_self
    have hpos : 0 < volume.restrict (Icc (0 : ℝ) 1) (Ioo 0 ρ) := by
      rw [Measure.restrict_apply measurableSet_Ioo, inter_eq_left.mpr hsub, Real.volume_Ioo]
      exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hρ.1)
    have hex : ∃ r ∈ Ioo (0 : ℝ) ρ, r * deriv v r = g r ∧ deriv v r ≤ c := by
      by_contra hnone
      have hae : ∀ᵐ r ∂volume.restrict (Icc (0 : ℝ) 1), r ∉ Ioo 0 ρ := by
        filter_upwards [hg_ae, hc_ae] with r hr1 hr2 hmem
        exact hnone ⟨r, hmem, hr1, hr2⟩
      have hzero : volume.restrict (Icc (0 : ℝ) 1) (Ioo 0 ρ) = 0 := by
        rw [← compl_compl (Ioo 0 ρ), ← mem_ae_iff]
        exact hae
      exact hpos.ne' hzero
    obtain ⟨r, hr_mem, hr_g, hr_c⟩ := hex
    have hgr_neg : g r < 0 := by
      rw [← hr_g]
      exact mul_neg_of_pos_of_neg hr_mem.1 (hr_c.trans_lt hc_neg)
    have hle : g ρ ≤ g r :=
      hg_anti ⟨hr_mem.1.le, hr_mem.2.le.trans hρ.2⟩ ⟨hρ.1.le, hρ.2⟩ hr_mem.2.le
    linarith
  · filter_upwards [hg_ae] with ρ hρ
    simp [hρ]

private lemma sub_between_log_of_isVelocityV1 {v : ℝ → ℝ} {L : ℝ≥0}
    (hv_lip : LipschitzOnWith L v (Icc 0 1)) {h : ℝ → ℝ} (hh_mono : MonotoneOn h (Icc 0 1))
    (hh_ae : ∀ᵐ ρ ∂volume.restrict (Icc 0 1), ρ * deriv v ρ = -h ρ)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ 1) :
    h a * (Real.log b - Real.log a) ≤ v a - v b ∧
      v a - v b ≤ h b * (Real.log b - Real.log a) := by
  have hsub : uIcc a b ⊆ Icc 0 1 := by
    rw [uIcc_of_le hab]
    exact Icc_subset_Icc ha.le hb
  have hac : AbsolutelyContinuousOnInterval v a b :=
    (hv_lip.mono hsub).absolutelyContinuousOnInterval
  have hftc : v a - v b = ∫ ρ in a..b, (-deriv v) ρ := by
    change v a - v b = ∫ ρ in a..b, -deriv v ρ
    rw [intervalIntegral.integral_neg, hac.integral_deriv_eq_sub, neg_sub]
  have hcont_inv : ContinuousOn (fun ρ : ℝ ↦ ρ⁻¹) (uIcc a b) := by
    refine continuousOn_inv₀.mono fun ρ hρ ↦ ?_
    rw [uIcc_of_le hab] at hρ
    exact (ha.trans_le hρ.1).ne'
  have hi_inv : IntervalIntegrable (fun ρ : ℝ ↦ ρ⁻¹) volume a b :=
    hcont_inv.intervalIntegrable
  have hinv : ∫ ρ in a..b, ρ⁻¹ = Real.log b - Real.log a :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun ρ hρ ↦ Real.hasDerivAt_log (by rw [uIcc_of_le hab] at hρ; exact (ha.trans_le hρ.1).ne'))
      hi_inv
  have hae_eq : ∀ᵐ ρ ∂volume.restrict (Icc a b), ρ * deriv v ρ = -h ρ :=
    ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc ha.le hb) hh_ae
  have hae_bound : ∀ᵐ ρ ∂volume.restrict (Icc a b),
      h a * ρ⁻¹ ≤ -deriv v ρ ∧ -deriv v ρ ≤ h b * ρ⁻¹ := by
    filter_upwards [hae_eq, ae_restrict_mem measurableSet_Icc] with ρ hρ_eq hρ_mem
    have hρ_pos : 0 < ρ := ha.trans_le hρ_mem.1
    have hderiv_eq : -deriv v ρ = h ρ * ρ⁻¹ := by
      have h1 : deriv v ρ = -(h ρ * ρ⁻¹) := by
        field_simp [hρ_pos.ne']
        linarith
      linarith
    have ha_mem : a ∈ Icc (0 : ℝ) 1 := ⟨ha.le, hab.trans hb⟩
    have hb_mem : b ∈ Icc (0 : ℝ) 1 := ⟨(ha.trans_le hab).le, hb⟩
    have hρ_icc : ρ ∈ Icc (0 : ℝ) 1 := ⟨hρ_pos.le, hρ_mem.2.trans hb⟩
    rw [hderiv_eq]
    exact ⟨mul_le_mul_of_nonneg_right (hh_mono ha_mem hρ_icc hρ_mem.1) (by positivity),
      mul_le_mul_of_nonneg_right (hh_mono hρ_icc hb_mem hρ_mem.2) (by positivity)⟩
  have hleft_int := intervalIntegral.integral_mono_ae_restrict hab (hi_inv.const_mul (h a))
    hac.intervalIntegrable_deriv.neg (hae_bound.mono fun _ p ↦ p.1)
  have hright_int := intervalIntegral.integral_mono_ae_restrict hab hac.intervalIntegrable_deriv.neg
    (hi_inv.const_mul (h b)) (hae_bound.mono fun _ p ↦ p.2)
  rw [intervalIntegral.integral_const_mul, hinv, ← hftc] at hleft_int hright_int
  exact ⟨hleft_int, hright_int⟩

private lemma deriv_comp_of_monotone_ae_mul_deriv {v : ℝ → ℝ} {L : ℝ≥0}
    (hv_lip : LipschitzOnWith L v (Icc 0 1)) {h : ℝ → ℝ} (hh_mono : MonotoneOn h (Icc 0 1))
    (hh_ae : ∀ᵐ ρ ∂volume.restrict (Icc 0 1), ρ * deriv v ρ = -h ρ)
    {r : ℝ → ℝ} {t r' : ℝ} (ht : 0 < t) (hr_mem : ∀ s ≥ 0, r s ∈ Ioc (0 : ℝ) 1)
    (hr_deriv : HasDerivAt r r' t) (hvr_diff : DifferentiableAt ℝ (fun s ↦ v (r s)) t) :
    deriv (fun s ↦ v (r s)) t = -h (r t) * (r' / r t) := by
  by_cases hr0 : r' = 0
  · subst hr0
    have hbig : (fun s ↦ v (r s) - v (r t)) =O[𝓝 t] fun s ↦ r s - r t := by
      refine Asymptotics.IsBigO.of_bound (L : ℝ) ?_
      filter_upwards [Ici_mem_nhds ht] with s hs
      rw [Real.norm_eq_abs, Real.norm_eq_abs]
      simpa [Real.dist_eq] using hv_lip.dist_le_mul (r s) (Ioc_subset_Icc_self (hr_mem s hs))
        (r t) (Ioc_subset_Icc_self (hr_mem t ht.le))
    have hlit : (fun s ↦ r s - r t) =o[𝓝 t] fun s ↦ s - t := by
      simpa using (hasDerivAt_iff_isLittleO.mp hr_deriv)
    have hvr0 : HasDerivAt (fun s ↦ v (r s)) 0 t := by
      rw [hasDerivAt_iff_isLittleO]
      simpa using hbig.trans_isLittleO hlit
    simp [hvr0.deriv]
  let D := deriv (fun s ↦ v (r s)) t
  have hD : Tendsto (slope (fun s ↦ v (r s)) t) (𝓝[≠] t) (𝓝 D) :=
    hasDerivAt_iff_tendsto_slope.mp hvr_diff.hasDerivAt
  have hlog : Tendsto (slope (fun s ↦ Real.log (r s)) t) (𝓝[≠] t) (𝓝 (r' / r t)) :=
    hasDerivAt_iff_tendsto_slope.mp (hr_deriv.log (hr_mem t ht.le).1.ne')
  have hr_slope : Tendsto (slope r t) (𝓝[≠] t) (𝓝 r') :=
    hasDerivAt_iff_tendsto_slope.mp hr_deriv
  have h_Ioi : 𝓝[>] t ≤ 𝓝[≠] t := nhdsWithin_mono t fun _ h ↦ ne_of_gt h
  have h_Iio : 𝓝[<] t ≤ 𝓝[≠] t := nhdsWithin_mono t fun _ h ↦ ne_of_lt h
  have h_pos_ev : ∀ {f : Filter ℝ}, f ≤ 𝓝 t → ∀ᶠ s in f, 0 < s := fun hf ↦
    (lt_mem_nhds ht).filter_mono hf
  have h_bound_lt : ∀ s : ℝ, 0 < s → s ≠ t → r t < r s →
      (t < s → h (r t) * slope (fun u ↦ Real.log (r u)) t s ≤
        -slope (fun u ↦ v (r u)) t s) ∧
      (s < t → -h (r t) * slope (fun u ↦ Real.log (r u)) t s ≤
        slope (fun u ↦ v (r u)) t s) := by
    intro s hs_pos _ hrt_lt
    have hsand := (sub_between_log_of_isVelocityV1 hv_lip hh_mono hh_ae
      (hr_mem t ht.le).1 hrt_lt.le (hr_mem s hs_pos.le).2).1
    refine ⟨fun hts ↦ ?_, fun hst ↦ ?_⟩
    · have hst_pos : 0 < s - t := sub_pos.mpr hts
      have h1 := div_le_div_of_nonneg_right hsand hst_pos.le
      rw [slope_def_field, slope_def_field]
      linarith [show h (r t) * ((Real.log (r s) - Real.log (r t)) / (s - t)) =
          h (r t) * (Real.log (r s) - Real.log (r t)) / (s - t) by ring,
        show -((v (r s) - v (r t)) / (s - t)) = (v (r t) - v (r s)) / (s - t) by ring]
    · have hts_pos : 0 < t - s := sub_pos.mpr hst
      have h1 := div_le_div_of_nonneg_right hsand hts_pos.le
      rw [slope_def_field, slope_def_field]
      have hne1 : s - t ≠ 0 := sub_ne_zero.mpr hst.ne
      have hne2 : t - s ≠ 0 := sub_ne_zero.mpr hst.ne'
      have hl : -h (r t) * ((Real.log (r s) - Real.log (r t)) / (s - t)) =
          h (r t) * (Real.log (r s) - Real.log (r t)) / (t - s) := by
        field_simp [hne1, hne2]; ring
      have hr : (v (r t) - v (r s)) / (t - s) = (v (r s) - v (r t)) / (s - t) := by
        field_simp [hne1, hne2]; ring
      linarith
  have h_bound_gt : ∀ s : ℝ, 0 < s → s ≠ t → r s < r t →
      (t < s → slope (fun u ↦ v (r u)) t s ≤
        -h (r t) * slope (fun u ↦ Real.log (r u)) t s) ∧
      (s < t → -slope (fun u ↦ v (r u)) t s ≤
        h (r t) * slope (fun u ↦ Real.log (r u)) t s) := by
    intro s hs_pos _ hrs_lt
    have hsand := (sub_between_log_of_isVelocityV1 hv_lip hh_mono hh_ae
      (hr_mem s hs_pos.le).1 hrs_lt.le (hr_mem t ht.le).2).2
    refine ⟨fun hts ↦ ?_, fun hst ↦ ?_⟩
    · have hst_pos : 0 < s - t := sub_pos.mpr hts
      have h1 := div_le_div_of_nonneg_right hsand hst_pos.le
      rw [slope_def_field, slope_def_field]
      linarith [show h (r t) * (Real.log (r t) - Real.log (r s)) / (s - t) =
          -h (r t) * ((Real.log (r s) - Real.log (r t)) / (s - t)) by ring,
        show (v (r s) - v (r t)) / (s - t) = (v (r s) - v (r t)) / (s - t) by rfl]
    · have hts_pos : 0 < t - s := sub_pos.mpr hst
      have h1 := div_le_div_of_nonneg_right hsand hts_pos.le
      rw [slope_def_field, slope_def_field]
      have hne1 : s - t ≠ 0 := sub_ne_zero.mpr hst.ne
      have hne2 : t - s ≠ 0 := sub_ne_zero.mpr hst.ne'
      have hl : -((v (r s) - v (r t)) / (s - t)) = (v (r s) - v (r t)) / (t - s) := by
        field_simp [hne1, hne2]; ring
      have hr : h (r t) * ((Real.log (r s) - Real.log (r t)) / (s - t)) =
          h (r t) * (Real.log (r t) - Real.log (r s)) / (t - s) := by
        field_simp [hne1, hne2]; ring
      linarith
  rcases lt_or_gt_of_ne hr0 with hr_neg | hr_pos
  · have hev : ∀ᶠ s in 𝓝[≠] t, slope r t s < 0 := hr_slope.eventually (gt_mem_nhds hr_neg)
    have h_le : D ≤ -h (r t) * (r' / r t) := by
      refine le_of_tendsto_of_tendsto (hD.mono_left h_Ioi)
        ((tendsto_const_nhds.mul hlog).mono_left h_Ioi) ?_
      filter_upwards [h_pos_ev nhdsWithin_le_nhds, eventually_mem_nhdsWithin,
        hev.filter_mono h_Ioi] with s hs_pos hts hsn
      rw [slope_def_field] at hsn
      have hrs_lt : r s < r t := sub_neg.mp (by
        have h1 : (r s - r t) / (s - t) * (s - t) < 0 := mul_neg_of_neg_of_pos hsn (sub_pos.mpr hts)
        rwa [div_mul_cancel₀ _ (sub_ne_zero.mpr hts.ne')] at h1)
      exact (h_bound_gt s hs_pos hts.ne' hrs_lt).1 hts
    have h_ge : -h (r t) * (r' / r t) ≤ D := by
      refine le_of_tendsto_of_tendsto ((tendsto_const_nhds.mul hlog).mono_left h_Iio)
        (hD.mono_left h_Iio) ?_
      filter_upwards [h_pos_ev nhdsWithin_le_nhds, eventually_mem_nhdsWithin,
        hev.filter_mono h_Iio] with s hs_pos hst hsn
      rw [slope_def_field] at hsn
      have hrt_lt : r t < r s := sub_pos.mp (by
        have h1 : 0 < (r s - r t) / (s - t) * (s - t) := mul_pos_of_neg_of_neg hsn (sub_neg.mpr hst)
        rwa [div_mul_cancel₀ _ (sub_ne_zero.mpr hst.ne)] at h1)
      exact (h_bound_lt s hs_pos hst.ne hrt_lt).2 hst
    exact le_antisymm h_le h_ge
  · have hev : ∀ᶠ s in 𝓝[≠] t, 0 < slope r t s := hr_slope.eventually (lt_mem_nhds hr_pos)
    have h_ge : h (r t) * (r' / r t) ≤ -D := by
      refine le_of_tendsto_of_tendsto ((tendsto_const_nhds.mul hlog).mono_left h_Ioi)
        (hD.neg.mono_left h_Ioi) ?_
      filter_upwards [h_pos_ev nhdsWithin_le_nhds, eventually_mem_nhdsWithin,
        hev.filter_mono h_Ioi] with s hs_pos hts hsp
      rw [slope_def_field] at hsp
      have hrt_lt : r t < r s := sub_pos.mp (by
        have h1 : 0 < (r s - r t) / (s - t) * (s - t) := mul_pos hsp (sub_pos.mpr hts)
        rwa [div_mul_cancel₀ _ (sub_ne_zero.mpr hts.ne')] at h1)
      exact (h_bound_lt s hs_pos hts.ne' hrt_lt).1 hts
    have h_le : -D ≤ h (r t) * (r' / r t) := by
      refine le_of_tendsto_of_tendsto (hD.neg.mono_left h_Iio)
        ((tendsto_const_nhds.mul hlog).mono_left h_Iio) ?_
      filter_upwards [h_pos_ev nhdsWithin_le_nhds, eventually_mem_nhdsWithin,
        hev.filter_mono h_Iio] with s hs_pos hst hsp
      rw [slope_def_field] at hsp
      have hrs_lt : r s < r t := sub_neg.mp (by
        have h1 : (r s - r t) / (s - t) * (s - t) < 0 := mul_neg_of_pos_of_neg hsp (sub_neg.mpr hst)
        rwa [div_mul_cancel₀ _ (sub_ne_zero.mpr hst.ne)] at h1)
      exact (h_bound_gt s hs_pos hst.ne hrs_lt).2 hst
    linarith [le_antisymm h_le h_ge]

private lemma hasDerivWithinAt_discreteDensity_unified {v : ℝ → ℝ} {N : ℕ}
    {xBar : Fin (N + 1) → ℝ} {x : ℝ → Fin (N + 1) → ℝ}
    (hx : IsFtLSolution v N xBar x) {t : ℝ} (ht : 0 ≤ t) (k : Fin N) :
    HasDerivWithinAt (fun s ↦ discreteDensity N x s k)
      (-discreteDensity N x t k * discreteOleinikRatio v N x t k) (Ici 0) t := by
  rw [discreteOleinikRatio_apply]
  split_ifs with hk
  · let j : Fin (N - 1) := ⟨k.val, by omega⟩
    have hj0 : (⟨j.val, by omega⟩ : Fin N) = k := Fin.ext rfl
    have hj1 : (⟨j.val + 1, by omega⟩ : Fin N) = ⟨k.val + 1, hk⟩ := Fin.ext rfl
    have hd := hx.hasDerivWithinAt_discreteDensity_castSucc ht j
    rw [hj0, hj1] at hd
    exact hd.congr_deriv (by ring)
  · have hk_last : (⟨N - 1, Nat.sub_lt hx.pos zero_lt_one⟩ : Fin N) = k := by
      have hk_lt := k.isLt; ext; change N - 1 = k.val; omega
    have hd := hx.hasDerivWithinAt_discreteDensity_last ht
    rw [hk_last] at hd
    exact hd.congr_deriv (by rw [vmax_apply]; ring)

private lemma lipschitzOnWith_discreteDensity {v : ℝ → ℝ} {L : ℝ≥0} (hv : IsVelocityV1 v L)
    {N : ℕ} {xBar : Fin (N + 1) → ℝ} {x : ℝ → Fin (N + 1) → ℝ}
    (hx : IsFtLSolution v N xBar x) (k : Fin N) :
    LipschitzOnWith ⟨(N : ℝ) * vmax v, mul_nonneg (Nat.cast_nonneg N) hv.vmax_pos.le⟩
      (fun s ↦ discreteDensity N x s k) (Ici 0) := by
  refine Convex.lipschitzOnWith_of_nnNorm_hasDerivWithin_le (convex_Ici 0)
    (f' := fun s ↦ -discreteDensity N x s k * discreteOleinikRatio v N x s k)
    (fun s hs ↦ hasDerivWithinAt_discreteDensity_unified hx hs k) (fun s hs ↦ ?_)
  refine NNReal.coe_le_coe.mp ?_
  rw [coe_nnNorm, Real.norm_eq_abs]
  have hρ := hx.discreteDensity_mem_Ioc hs k
  have hv_k := hv.bounds (Ioc_subset_Icc_self hρ)
  have hρ_sq : (discreteDensity N x s k) ^ 2 ≤ 1 := by nlinarith [hρ.1, hρ.2]
  dsimp [discreteOleinikRatio]
  split_ifs with hk
  · have hv_k1 := hv.bounds (Ioc_subset_Icc_self (hx.discreteDensity_mem_Ioc hs ⟨k.val + 1, hk⟩))
    have hrew : -discreteDensity N x s k * ((N : ℝ) * discreteDensity N x s k *
          (v (discreteDensity N x s ⟨k.val + 1, hk⟩) - v (discreteDensity N x s k))) =
        (N : ℝ) * (discreteDensity N x s k) ^ 2 *
          (v (discreteDensity N x s k) - v (discreteDensity N x s ⟨k.val + 1, hk⟩)) := by ring
    rw [hrew, abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg N), abs_of_nonneg (sq_nonneg _)]
    have hd : |v (discreteDensity N x s k) - v (discreteDensity N x s ⟨k.val + 1, hk⟩)| ≤ vmax v :=
      abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
    calc
      (N : ℝ) * (discreteDensity N x s k) ^ 2 *
          |v (discreteDensity N x s k) - v (discreteDensity N x s ⟨k.val + 1, hk⟩)|
        ≤ (N : ℝ) * 1 * vmax v :=
          mul_le_mul (mul_le_mul_of_nonneg_left hρ_sq (Nat.cast_nonneg N)) hd
            (abs_nonneg _) (mul_nonneg (Nat.cast_nonneg N) zero_le_one)
      _ = (N : ℝ) * vmax v := by ring
  · have hrew : -discreteDensity N x s k * ((N : ℝ) * discreteDensity N x s k *
          (v 0 - v (discreteDensity N x s k))) =
        (N : ℝ) * (discreteDensity N x s k) ^ 2 *
          (v (discreteDensity N x s k) - v 0) := by ring
    rw [hrew, abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg N), abs_of_nonneg (sq_nonneg _)]
    have hv0 : v 0 = vmax v := (vmax_apply v).symm
    have hd : |v (discreteDensity N x s k) - v 0| ≤ vmax v :=
      abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
    calc
      (N : ℝ) * (discreteDensity N x s k) ^ 2 * |v (discreteDensity N x s k) - v 0|
        ≤ (N : ℝ) * 1 * vmax v :=
          mul_le_mul (mul_le_mul_of_nonneg_left hρ_sq (Nat.cast_nonneg N)) hd
            (abs_nonneg _) (mul_nonneg (Nat.cast_nonneg N) zero_le_one)
      _ = (N : ℝ) * vmax v := by ring

private lemma lipschitzOnWith_mul_discreteOleinikRatio {v : ℝ → ℝ} {L : ℝ≥0}
    (hv : IsVelocityV1 v L) {N : ℕ} {xBar : Fin (N + 1) → ℝ} {x : ℝ → Fin (N + 1) → ℝ}
    (hx : IsFtLSolution v N xBar x) {T : ℝ} (hT : 0 ≤ T) (j : Fin N) :
    ∃ K : ℝ≥0, LipschitzOnWith K (fun s ↦ s * discreteOleinikRatio v N x s j) (Icc 0 T) := by
  let Kρ : ℝ≥0 := ⟨(N : ℝ) * vmax v, mul_nonneg (Nat.cast_nonneg N) hv.vmax_pos.le⟩
  have hρ_lip : ∀ k : Fin N, LipschitzOnWith Kρ (fun s ↦ discreteDensity N x s k) (Icc 0 T) :=
    fun k ↦ (lipschitzOnWith_discreteDensity hv hx k).mono Icc_subset_Ici_self
  have hv_lip : ∀ k : Fin N,
      LipschitzOnWith (L * Kρ) (fun s ↦ v (discreteDensity N x s k)) (Icc 0 T) :=
    fun k ↦ hv.lipschitzOnWith.comp (hρ_lip k) fun s hs ↦
      Ioc_subset_Icc_self (hx.discreteDensity_mem_Ioc hs.1 k)
  let KΔ : ℝ≥0 := L * Kρ + L * Kρ
  have hΔ_lip : ∃ Δ : ℝ → ℝ,
      (∀ s, discreteOleinikRatio v N x s j = (N : ℝ) * discreteDensity N x s j * Δ s) ∧
      LipschitzOnWith KΔ Δ (Icc 0 T) ∧ (∀ s ∈ Icc 0 T, |Δ s| ≤ vmax v) := by
    by_cases hj : j.val + 1 < N
    · refine ⟨fun s ↦ v (discreteDensity N x s ⟨j.val + 1, hj⟩) - v (discreteDensity N x s j),
        fun s ↦ by simp [discreteOleinikRatio, hj], (hv_lip ⟨j.val + 1, hj⟩).sub (hv_lip j),
        fun s hs ↦ ?_⟩
      have hb1 := hv.bounds (Ioc_subset_Icc_self (hx.discreteDensity_mem_Ioc hs.1 ⟨j.val + 1, hj⟩))
      have hb0 := hv.bounds (Ioc_subset_Icc_self (hx.discreteDensity_mem_Ioc hs.1 j))
      exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
    · refine ⟨fun s ↦ v 0 - v (discreteDensity N x s j),
        fun s ↦ by simp [discreteOleinikRatio, hj], ?_, fun s hs ↦ ?_⟩
      · exact ((LipschitzWith.const (v 0)).weaken bot_le).lipschitzOnWith.sub (hv_lip j)
      · have hb0 := hv.bounds (Ioc_subset_Icc_self (hx.discreteDensity_mem_Ioc hs.1 j))
        have hv0 : v 0 = vmax v := (vmax_apply v).symm
        exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
  obtain ⟨Δ, hΔ_eq, hΔ_lip, hΔ_bd⟩ := hΔ_lip
  let KW : ℝ≥0 := ⟨(N : ℝ) * ((Kρ : ℝ) * vmax v + (KΔ : ℝ)),
    mul_nonneg (Nat.cast_nonneg N) (add_nonneg (mul_nonneg Kρ.coe_nonneg hv.vmax_pos.le)
      KΔ.coe_nonneg)⟩
  have hW_lip : LipschitzOnWith KW (fun s ↦ discreteOleinikRatio v N x s j) (Icc 0 T) := by
    refine LipschitzOnWith.of_dist_le_mul fun s₁ hs₁ s₂ hs₂ ↦ ?_
    simp_rw [Real.dist_eq]
    rw [hΔ_eq s₁, hΔ_eq s₂]
    have hρ2 : |discreteDensity N x s₂ j| ≤ 1 := by
      have hm := hx.discreteDensity_mem_Ioc hs₂.1 j
      rw [abs_of_pos hm.1]
      exact hm.2
    have h1 := (hρ_lip j).dist_le_mul s₁ hs₁ s₂ hs₂
    have h2 := hΔ_lip.dist_le_mul s₁ hs₁ s₂ hs₂
    simp_rw [Real.dist_eq] at h1 h2
    have hident : (N : ℝ) * discreteDensity N x s₁ j * Δ s₁ -
          (N : ℝ) * discreteDensity N x s₂ j * Δ s₂ =
        (N : ℝ) * ((discreteDensity N x s₁ j - discreteDensity N x s₂ j) * Δ s₁ +
          discreteDensity N x s₂ j * (Δ s₁ - Δ s₂)) := by ring
    rw [hident, abs_mul, abs_of_nonneg (Nat.cast_nonneg N)]
    have hA : |discreteDensity N x s₁ j - discreteDensity N x s₂ j| * |Δ s₁| ≤
        (Kρ : ℝ) * |s₁ - s₂| * vmax v :=
      mul_le_mul h1 (hΔ_bd s₁ hs₁) (abs_nonneg _) (mul_nonneg Kρ.coe_nonneg (abs_nonneg _))
    have hB : |discreteDensity N x s₂ j| * |Δ s₁ - Δ s₂| ≤ 1 * ((KΔ : ℝ) * |s₁ - s₂|) :=
      mul_le_mul hρ2 h2 (abs_nonneg _) zero_le_one
    have htri := (abs_add_le
      ((discreteDensity N x s₁ j - discreteDensity N x s₂ j) * Δ s₁)
      (discreteDensity N x s₂ j * (Δ s₁ - Δ s₂))).trans
      (add_le_add (le_of_eq (abs_mul _ _)) (le_of_eq (abs_mul _ _)))
    have hcomb : (N : ℝ) * (|discreteDensity N x s₁ j - discreteDensity N x s₂ j| * |Δ s₁| +
        |discreteDensity N x s₂ j| * |Δ s₁ - Δ s₂|) ≤ (KW : ℝ) * |s₁ - s₂| := by
      have hKW : (KW : ℝ) = (N : ℝ) * ((Kρ : ℝ) * vmax v + (KΔ : ℝ)) := rfl
      rw [hKW]
      nlinarith [Nat.cast_nonneg (α := ℝ) N]
    exact (mul_le_mul_of_nonneg_left htri (Nat.cast_nonneg N)).trans hcomb
  let KM : ℝ≥0 := ⟨(N : ℝ) * vmax v + T * (KW : ℝ),
    add_nonneg (mul_nonneg (Nat.cast_nonneg N) hv.vmax_pos.le) (mul_nonneg hT KW.coe_nonneg)⟩
  refine ⟨KM, LipschitzOnWith.of_dist_le_mul fun s₁ hs₁ s₂ hs₂ ↦ ?_⟩
  simp_rw [Real.dist_eq]
  have hW_bd : |discreteOleinikRatio v N x s₁ j| ≤ (N : ℝ) * vmax v := by
    rw [hΔ_eq s₁, abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg N)]
    have hρ1 : |discreteDensity N x s₁ j| ≤ 1 := by
      have hm := hx.discreteDensity_mem_Ioc hs₁.1 j
      rw [abs_of_pos hm.1]
      exact hm.2
    have hm1 := mul_le_mul hρ1 (hΔ_bd s₁ hs₁) (abs_nonneg _) zero_le_one
    nlinarith [Nat.cast_nonneg (α := ℝ) N]
  have hs2_bd : |s₂| ≤ T := by
    rw [abs_of_nonneg hs₂.1]
    exact hs₂.2
  have hW_dist := hW_lip.dist_le_mul s₁ hs₁ s₂ hs₂
  simp_rw [Real.dist_eq] at hW_dist
  have hident : s₁ * discreteOleinikRatio v N x s₁ j - s₂ * discreteOleinikRatio v N x s₂ j =
      (s₁ - s₂) * discreteOleinikRatio v N x s₁ j +
        s₂ * (discreteOleinikRatio v N x s₁ j - discreteOleinikRatio v N x s₂ j) := by ring
  rw [hident]
  have htri : |(s₁ - s₂) * discreteOleinikRatio v N x s₁ j +
        s₂ * (discreteOleinikRatio v N x s₁ j - discreteOleinikRatio v N x s₂ j)| ≤
      |s₁ - s₂| * |discreteOleinikRatio v N x s₁ j| +
        |s₂| * |discreteOleinikRatio v N x s₁ j - discreteOleinikRatio v N x s₂ j| :=
    (abs_add_le _ _).trans (add_le_add (le_of_eq (abs_mul _ _)) (le_of_eq (abs_mul _ _)))
  have hA : |s₁ - s₂| * |discreteOleinikRatio v N x s₁ j| ≤ |s₁ - s₂| * ((N : ℝ) * vmax v) :=
    mul_le_mul_of_nonneg_left hW_bd (abs_nonneg _)
  have hB : |s₂| * |discreteOleinikRatio v N x s₁ j - discreteOleinikRatio v N x s₂ j| ≤
      T * ((KW : ℝ) * |s₁ - s₂|) :=
    mul_le_mul hs2_bd hW_dist (abs_nonneg _) hT
  have hKM : (KM : ℝ) = (N : ℝ) * vmax v + T * (KW : ℝ) := rfl
  rw [hKM]
  linarith [htri, hA, hB, show |s₁ - s₂| * ((N : ℝ) * vmax v) + T * ((KW : ℝ) * |s₁ - s₂|) =
    ((N : ℝ) * vmax v + T * (KW : ℝ)) * |s₁ - s₂| by ring]

/-- Discrete Oleinik-type condition (non-divided form, Lemma 2.7): under `IsVelocityV1` and
`IsVelocityV2`, along any FtL solution, $t \, W_j^N(t) \le 1$ for every $t \ge 0$ and every
$j \in \{0, \dots, N - 1\}$. -/
theorem discreteOleinik_mul_le_one {v : ℝ → ℝ} {L : ℝ≥0} (hv1 : IsVelocityV1 v L)
    (hv2 : IsVelocityV2 v) {N : ℕ} {xBar : Fin (N + 1) → ℝ} {x : ℝ → Fin (N + 1) → ℝ}
    (hx : IsFtLSolution v N xBar x) {t : ℝ} (ht : 0 ≤ t) (j : Fin N) :
    t * discreteOleinikRatio v N x t j ≤ 1 := by
  let hne : (Finset.univ : Finset (Fin N)).Nonempty := ⟨⟨0, hx.pos⟩, Finset.mem_univ _⟩
  let M : ℝ → ℝ := fun s ↦ Finset.univ.sup' hne fun k ↦ s * discreteOleinikRatio v N x s k
  suffices hM_le : ∀ T ≥ 0, M T ≤ 1 by
    exact (Finset.le_sup' (f := fun k ↦ t * discreteOleinikRatio v N x t k)
      (Finset.mem_univ j)).trans (hM_le t ht)
  intro T hT
  by_contra hlt
  push Not at hlt
  have hT_pos : 0 < T := by
    rcases hT.eq_or_lt with rfl | hpos
    · have hM0 : M 0 = 0 := by simp [M]
      linarith
    · exact hpos
  obtain ⟨h, hh_mono, hh_pos, hh_ae⟩ :=
    exists_monotone_neg_deriv_mul_of_isVelocityV1_isVelocityV2 hv1 hv2
  choose K_fn hK_fn using fun k ↦ lipschitzOnWith_mul_discreteOleinikRatio hv1 hx hT k
  let K_M : ℝ≥0 := Finset.univ.sup K_fn
  have h_lip_each : ∀ k : Fin N,
      LipschitzOnWith K_M (fun s ↦ s * discreteOleinikRatio v N x s k) (Icc 0 T) :=
    fun k ↦ (hK_fn k).weaken (Finset.le_sup (Finset.mem_univ k))
  have hM_lip : LipschitzOnWith K_M M (Icc 0 T) := by
    refine LipschitzOnWith.of_dist_le_mul fun s₁ hs₁ s₂ hs₂ ↦ ?_
    have hside : ∀ a ∈ Icc 0 T, ∀ b ∈ Icc 0 T, M a - M b ≤ (K_M : ℝ) * |a - b| := by
      intro a ha b hb
      refine sub_le_iff_le_add.mpr ?_
      dsimp only [M]
      rw [Finset.sup'_le_iff]
      intro k _
      have hkd := (h_lip_each k).dist_le_mul a ha b hb
      simp_rw [Real.dist_eq] at hkd
      have hk_le := (le_abs_self _).trans hkd
      have hb_le : b * discreteOleinikRatio v N x b k ≤ M b :=
        Finset.le_sup' (f := fun j ↦ b * discreteOleinikRatio v N x b j) (Finset.mem_univ k)
      linarith
    simp_rw [Real.dist_eq]
    rw [abs_le]
    refine ⟨?_, hside s₁ hs₁ s₂ hs₂⟩
    have h2 := hside s₂ hs₂ s₁ hs₁
    rw [abs_sub_comm] at h2
    linarith
  let S : Set ℝ := {s ∈ Icc 0 T | M s ≤ 1}
  have h0_mem : 0 ∈ S := ⟨⟨le_rfl, hT⟩, by simp [M]⟩
  have hS_ne : S.Nonempty := ⟨0, h0_mem⟩
  have hS_bdd : BddAbove S := ⟨T, fun _ hs ↦ hs.1.2⟩
  let t₀ : ℝ := sSup S
  have ht₀_ge : 0 ≤ t₀ := le_csSup hS_bdd h0_mem
  have ht₀_le : t₀ ≤ T := csSup_le hS_ne fun _ hs ↦ hs.1.2
  have hS_closed : IsClosed S := by
    have hS_eq : S = Icc 0 T ∩ M ⁻¹' Iic 1 := rfl
    rw [hS_eq]
    exact hM_lip.continuousOn.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have ht₀_mem : t₀ ∈ S := hS_closed.csSup_mem hS_ne hS_bdd
  have ht₀_lt : t₀ < T := by
    rcases ht₀_le.eq_or_lt with heq | hlt'
    · exfalso; have : M T ≤ 1 := heq ▸ ht₀_mem.2; linarith
    · exact hlt'
  have hM_gt : ∀ s ∈ Ioc t₀ T, 1 < M s := by
    intro s hs
    by_contra hle
    push Not at hle
    exact not_le_of_gt hs.1 (le_csSup hS_bdd ⟨⟨ht₀_ge.trans hs.1.le, hs.2⟩, hle⟩)
  have hM_lip_u : LipschitzOnWith K_M M (uIcc t₀ T) := by
    rw [uIcc_of_le ht₀_lt.le]
    exact hM_lip.mono (Icc_subset_Icc ht₀_ge le_rfl)
  have hac_M : AbsolutelyContinuousOnInterval M t₀ T := hM_lip_u.absolutelyContinuousOnInterval
  have hftc : 0 < ∫ s in t₀..T, deriv M s := by
    rw [hac_M.integral_deriv_eq_sub]
    linarith [ht₀_mem.2]
  have hv_lip_each : ∀ k : Fin N,
      AbsolutelyContinuousOnInterval (fun s ↦ v (discreteDensity N x s k)) 0 T := by
    intro k
    have hρ_lip : LipschitzOnWith
        ⟨(N : ℝ) * vmax v, mul_nonneg (Nat.cast_nonneg N) hv1.vmax_pos.le⟩
        (fun s ↦ discreteDensity N x s k) (Icc 0 T) :=
      (lipschitzOnWith_discreteDensity hv1 hx k).mono Icc_subset_Ici_self
    have hlip := hv1.lipschitzOnWith.comp hρ_lip
      fun s hs ↦ Ioc_subset_Icc_self (hx.discreteDensity_mem_Ioc hs.1 k)
    rw [← uIcc_of_le hT] at hlip
    exact hlip.absolutelyContinuousOnInterval
  have hae_v_diff : ∀ᵐ s ∂volume, ∀ k : Fin N, s ∈ uIcc 0 T →
      DifferentiableAt ℝ (fun u ↦ v (discreteDensity N x u k)) s :=
    ae_all_iff.mpr fun k ↦ (hv_lip_each k).ae_differentiableAt
  have hnot_T : ∀ᵐ s ∂volume, s ≠ T := by rw [ae_iff]; simp
  have hae_nonpos : ∀ᵐ s ∂volume.restrict (Ioc t₀ T), deriv M s ≤ 0 := by
    rw [ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [hac_M.ae_differentiableAt, hae_v_diff, hnot_T] with s hM_diff hv_diff hne_T
      hs_ioc
    have hs_ioo : s ∈ Ioo t₀ T := ⟨hs_ioc.1, lt_of_le_of_ne hs_ioc.2 hne_T⟩
    have hs_pos : 0 < s := ht₀_ge.trans_lt hs_ioo.1
    have hMs_diff : DifferentiableAt ℝ M s :=
      hM_diff (by rw [uIcc_of_le ht₀_lt.le]; exact Ioo_subset_Icc_self hs_ioo)
    have hvs_diff : ∀ k : Fin N, DifferentiableAt ℝ (fun u ↦ v (discreteDensity N x u k)) s :=
      fun k ↦ hv_diff k (by rw [uIcc_of_le hT]; exact ⟨hs_pos.le, hs_ioo.2.le⟩)
    obtain ⟨j, -, hj_eq⟩ := Finset.exists_mem_eq_sup' hne
      (fun k ↦ s * discreteOleinikRatio v N x s k)
    have hMs_gt : 1 < M s := hM_gt s hs_ioc
    have hWj_pos : 0 < discreteOleinikRatio v N x s j := by nlinarith [hj_eq]
    have hρ_deriv : ∀ k : Fin N, HasDerivAt (fun u ↦ discreteDensity N x u k)
        (-discreteDensity N x s k * discreteOleinikRatio v N x s k) s := fun k ↦
      (hasDerivWithinAt_discreteDensity_unified hx hs_pos.le k).hasDerivAt (Ici_mem_nhds hs_pos)
    have hv_deriv : ∀ k : Fin N,
        HasDerivAt (fun u ↦ v (discreteDensity N x u k))
          (h (discreteDensity N x s k) * discreteOleinikRatio v N x s k) s := by
      intro k
      have hρ_pos : 0 < discreteDensity N x s k := (hx.discreteDensity_mem_Ioc hs_pos.le k).1
      have hdv := deriv_comp_of_monotone_ae_mul_deriv hv1.lipschitzOnWith hh_mono hh_ae
        hs_pos (fun u hu ↦ hx.discreteDensity_mem_Ioc hu k) (hρ_deriv k) (hvs_diff k)
      have heq_val : -h (discreteDensity N x s k) *
            ((-discreteDensity N x s k * discreteOleinikRatio v N x s k) /
              discreteDensity N x s k) =
          h (discreteDensity N x s k) * discreteOleinikRatio v N x s k := by
        field_simp [hρ_pos.ne']
      rw [heq_val] at hdv
      exact hdv ▸ (hvs_diff k).hasDerivAt
    have hWj_deriv : ∃ W' : ℝ, HasDerivAt (fun u ↦ discreteOleinikRatio v N x u j) W' s ∧
        W' ≤ -(discreteOleinikRatio v N x s j) ^ 2 := by
      by_cases hj_lt : j.val + 1 < N
      · let j₁ : Fin N := ⟨j.val + 1, hj_lt⟩
        let ρ₀ := discreteDensity N x s j
        let ρ₁ := discreteDensity N x s j₁
        let W₀ := discreteOleinikRatio v N x s j
        let W₁ := discreteOleinikRatio v N x s j₁
        have hW_fn : (fun u ↦ discreteOleinikRatio v N x u j) =
            fun u ↦ (N : ℝ) * discreteDensity N x u j *
              (v (discreteDensity N x u j₁) - v (discreteDensity N x u j)) := by
          ext u; simp [discreteOleinikRatio, hj_lt, j₁]
        refine ⟨(N : ℝ) * (-ρ₀ * W₀) * (v ρ₁ - v ρ₀) +
            (N : ℝ) * ρ₀ * (h ρ₁ * W₁ - h ρ₀ * W₀), ?_, ?_⟩
        · rw [hW_fn]
          exact ((hρ_deriv j).const_mul (N : ℝ)).mul ((hv_deriv j₁).fun_sub (hv_deriv j))
        · have hρ₀_mem := hx.discreteDensity_mem_Ioc hs_pos.le j
          have hρ₁_mem := hx.discreteDensity_mem_Ioc hs_pos.le j₁
          have hW₀_def : W₀ = (N : ℝ) * ρ₀ * (v ρ₁ - v ρ₀) := by
            simp [W₀, hj_lt, ρ₀, ρ₁, j₁]
          have hv_lt : v ρ₀ < v ρ₁ := by
            have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hx.pos
            have hprod_pos : 0 < (N : ℝ) * ρ₀ := mul_pos hN_pos hρ₀_mem.1
            nlinarith [hW₀_def, hWj_pos]
          have hρ₁_lt : ρ₁ < ρ₀ := by
            by_contra hle; push Not at hle
            have := hv1.antitoneOn (Ioc_subset_Icc_self hρ₀_mem)
              (Ioc_subset_Icc_self hρ₁_mem) hle
            linarith
          have hh_le : h ρ₁ ≤ h ρ₀ :=
            hh_mono (Ioc_subset_Icc_self hρ₁_mem) (Ioc_subset_Icc_self hρ₀_mem) hρ₁_lt.le
          have hW₁_le : W₁ ≤ W₀ := by
            have hmax : s * W₁ ≤ s * W₀ := by
              rw [← hj_eq]
              exact Finset.le_sup' (f := fun k ↦ s * discreteOleinikRatio v N x s k)
                (Finset.mem_univ j₁)
            exact le_of_mul_le_mul_left hmax hs_pos
          have hterm_nonpos : h ρ₁ * W₁ - h ρ₀ * W₀ ≤ 0 := by
            have h1 := mul_le_mul_of_nonneg_left hW₁_le (hh_pos ρ₁ hρ₁_mem).le
            have h2 := mul_le_mul_of_nonneg_right hh_le hWj_pos.le
            linarith
          have hNρ₀_nonneg : 0 ≤ (N : ℝ) * ρ₀ :=
            mul_nonneg (Nat.cast_nonneg N) hρ₀_mem.1.le
          have hrew : (N : ℝ) * (-ρ₀ * W₀) * (v ρ₁ - v ρ₀) +
              (N : ℝ) * ρ₀ * (h ρ₁ * W₁ - h ρ₀ * W₀) =
              -W₀ ^ 2 + (N : ℝ) * ρ₀ * (h ρ₁ * W₁ - h ρ₀ * W₀) := by
            rw [hW₀_def]; ring
          rw [hrew]; nlinarith
      · let ρ₀ := discreteDensity N x s j
        let W₀ := discreteOleinikRatio v N x s j
        have hW_fn : (fun u ↦ discreteOleinikRatio v N x u j) =
            fun u ↦ (N : ℝ) * discreteDensity N x u j * (v 0 - v (discreteDensity N x u j)) := by
          ext u; simp [discreteOleinikRatio, hj_lt]
        refine ⟨(N : ℝ) * (-ρ₀ * W₀) * (v 0 - v ρ₀) + (N : ℝ) * ρ₀ * (-(h ρ₀ * W₀)), ?_, ?_⟩
        · rw [hW_fn]
          have hd_sub : HasDerivAt (fun u ↦ v 0 - v (discreteDensity N x u j))
              (-(h ρ₀ * W₀)) s :=
            ((hasDerivAt_const s (v 0)).fun_sub (hv_deriv j)).congr_deriv (by ring)
          exact ((hρ_deriv j).const_mul (N : ℝ)).mul hd_sub
        · have hρ₀_mem := hx.discreteDensity_mem_Ioc hs_pos.le j
          have hW₀_def : W₀ = (N : ℝ) * ρ₀ * (v 0 - v ρ₀) := by simp [W₀, hj_lt, ρ₀]
          have hrew : (N : ℝ) * (-ρ₀ * W₀) * (v 0 - v ρ₀) + (N : ℝ) * ρ₀ * (-(h ρ₀ * W₀)) =
              -W₀ ^ 2 - (N : ℝ) * ρ₀ * (h ρ₀ * W₀) := by
            rw [hW₀_def]; ring
          have hnonneg : 0 ≤ (N : ℝ) * ρ₀ * (h ρ₀ * W₀) :=
            mul_nonneg (mul_nonneg (Nat.cast_nonneg N) hρ₀_mem.1.le)
              (mul_nonneg (hh_pos ρ₀ hρ₀_mem).le hWj_pos.le)
          linarith
    obtain ⟨W', hW'_deriv, hW'_le⟩ := hWj_deriv
    have hfj_deriv : HasDerivAt (fun u ↦ u * discreteOleinikRatio v N x u j)
        (1 * discreteOleinikRatio v N x s j + s * W') s :=
      (hasDerivAt_id s).mul hW'_deriv
    have hmin : IsLocalMin (fun u ↦ M u - u * discreteOleinikRatio v N x u j) s := by
      refine Filter.Eventually.of_forall fun u ↦ ?_
      have h1 : u * discreteOleinikRatio v N x u j ≤ M u :=
        Finset.le_sup' (f := fun k ↦ u * discreteOleinikRatio v N x u k) (Finset.mem_univ j)
      have h2 : M s - s * discreteOleinikRatio v N x s j = 0 := sub_eq_zero.mpr hj_eq
      linarith
    have hderiv_sub := hmin.deriv_eq_zero
    have hsub := hMs_diff.hasDerivAt.fun_sub hfj_deriv
    rw [hsub.deriv] at hderiv_sub
    have hderiv_eq : deriv M s = 1 * discreteOleinikRatio v N x s j + s * W' := by linarith
    rw [hderiv_eq]
    have hsW := mul_le_mul_of_nonneg_left hW'_le hs_pos.le
    have hMs_eq : M s = s * discreteOleinikRatio v N x s j := hj_eq
    have hle1 : 1 * discreteOleinikRatio v N x s j + s * W' ≤
        discreteOleinikRatio v N x s j * (1 - M s) := by nlinarith
    exact hle1.trans (mul_nonpos_of_nonneg_of_nonpos hWj_pos.le (by linarith))
  have hint_nonpos : ∫ s in t₀..T, deriv M s ≤ 0 := by
    rw [intervalIntegral.integral_of_le ht₀_lt.le]
    exact integral_nonpos_of_ae hae_nonpos
  linarith

/-- Discrete Oleinik-type condition (divided form, Lemma 2.7): for $t > 0$ and every
$j \in \{0, \dots, N - 2\}$,
$\frac{v(\rho_{j+1}^N(t)) - v(\rho_j^N(t))}{x_{j+1}^N(t) - x_j^N(t)} \le \frac{1}{t}$. -/
theorem discreteOleinik_le_one_div {v : ℝ → ℝ} {L : ℝ≥0} (hv1 : IsVelocityV1 v L)
    (hv2 : IsVelocityV2 v) {N : ℕ} {xBar : Fin (N + 1) → ℝ} {x : ℝ → Fin (N + 1) → ℝ}
    (hx : IsFtLSolution v N xBar x) {t : ℝ} (ht : 0 < t) (j : Fin (N - 1)) :
    (v (discreteDensity N x t ⟨j.val + 1, by omega⟩) -
        v (discreteDensity N x t ⟨j.val, by omega⟩)) /
      (x t ⟨j.val + 1, by omega⟩ - x t ⟨j.val, by omega⟩) ≤ 1 / t := by
  rw [← discreteOleinikRatio_eq_div v hx.pos x t j, le_div_iff₀ ht, mul_comm]
  exact discreteOleinik_mul_le_one hv1 hv2 hx ht.le ⟨j.val, by omega⟩

/-- Leading-cell discrete Oleinik-type condition (divided form): for $t > 0$,
$\frac{v(0) - v(\rho_{N-1}^N(t))}{x_N^N(t) - x_{N-1}^N(t)} \le \frac{1}{t}$. -/
theorem discreteOleinik_last_le_one_div {v : ℝ → ℝ} {L : ℝ≥0} (hv1 : IsVelocityV1 v L)
    (hv2 : IsVelocityV2 v) {N : ℕ} {xBar : Fin (N + 1) → ℝ} {x : ℝ → Fin (N + 1) → ℝ}
    (hx : IsFtLSolution v N xBar x) {t : ℝ} (ht : 0 < t) :
    (v 0 - v (discreteDensity N x t ⟨N - 1, Nat.sub_lt hx.pos zero_lt_one⟩)) /
      (x t (Fin.last N) - x t ⟨N - 1, by omega⟩) ≤ 1 / t := by
  rw [← discreteOleinikRatio_last_eq_div v hx.pos x t, le_div_iff₀ ht, mul_comm]
  exact discreteOleinik_mul_le_one hv1 hv2 hx ht.le ⟨N - 1, Nat.sub_lt hx.pos zero_lt_one⟩

/-- Counterexample at $t = 0$ to the unguarded divided Oleinik inequality under Lean's
totalization $1 / 0 = 0$: taking $v(\rho) = 1 - \rho$, $N = 2$, and $\bar{x} = (0, 1/2, 3/2)$ gives
a strictly positive velocity-difference quotient at $t = 0$ exceeding $1 / 0 = 0$. -/
theorem not_discreteOleinik_at_zero :
    ∃ (v : ℝ → ℝ) (L : ℝ≥0) (N : ℕ) (xBar : Fin (N + 1) → ℝ) (x : ℝ → Fin (N + 1) → ℝ),
      IsVelocityV1 v L ∧ IsVelocityV2 v ∧ IsFtLSolution v N xBar x ∧
      ∃ j : Fin (N - 1),
        ¬ ((v (discreteDensity N x 0 ⟨j.val + 1, by omega⟩) -
            v (discreteDensity N x 0 ⟨j.val, by omega⟩)) /
          (x 0 ⟨j.val + 1, by omega⟩ - x 0 ⟨j.val, by omega⟩) ≤ 1 / (0 : ℝ)) := by
  let v : ℝ → ℝ := fun ρ ↦ 1 - ρ
  let xBar : Fin 3 → ℝ := ![0, 1 / 2, 3 / 2]
  have hv_lip : LipschitzWith (1 : ℝ≥0) v := by
    refine LipschitzWith.of_dist_le_mul fun a b ↦ ?_
    simp only [v, NNReal.coe_one, one_mul, Real.dist_eq]
    rw [show 1 - a - (1 - b) = -(a - b) by ring, abs_neg]
  have hv_deriv : ∀ ρ : ℝ, deriv v ρ = -1 := fun ρ ↦ by
    have hd : HasDerivAt v (0 - 1) ρ := (hasDerivAt_const ρ (1 : ℝ)).fun_sub (hasDerivAt_id ρ)
    exact (hd.congr_deriv (by ring)).deriv
  have hv1 : IsVelocityV1 v 1 := by
    rw [isVelocityV1_iff]
    refine ⟨hv_lip.lipschitzOnWith, by simp [v], -1, by norm_num, ?_⟩
    exact Eventually.of_forall fun ρ ↦ by rw [hv_deriv ρ]
  have hv2 : IsVelocityV2 v := by
    rw [isVelocityV2_iff]
    refine ⟨fun ρ ↦ -ρ, fun a _ b _ hab ↦ by linarith, ?_⟩
    exact Eventually.of_forall fun ρ ↦ by rw [hv_deriv ρ]; ring
  have hxBar : IsInitialVehicleConfig 2 xBar := by
    rw [isInitialVehicleConfig_iff]
    intro j
    fin_cases j <;> norm_num [xBar]
  obtain ⟨x, hx⟩ := exists_isFtLSolution hv1 (by decide : 0 < 2) hxBar
  refine ⟨v, 1, 2, xBar, x, hv1, hv2, hx, ⟨0, by decide⟩, ?_⟩
  have hx0 : x 0 ⟨0, by decide⟩ = 0 := by simpa [xBar] using hx.init ⟨0, by decide⟩
  have hx1 : x 0 ⟨1, by decide⟩ = 1 / 2 := by simpa [xBar] using hx.init ⟨1, by decide⟩
  have hx2 : x 0 ⟨2, by decide⟩ = 3 / 2 := by simpa [xBar] using hx.init ⟨2, by decide⟩
  have hd0 : discreteDensity 2 x 0 ⟨0, by decide⟩ = 1 := by
    rw [discreteDensity_apply]
    change ((1 : ℝ) / 2) / (x 0 ⟨1, by decide⟩ - x 0 ⟨0, by decide⟩) = 1
    rw [hx1, hx0]; norm_num
  have hd1 : discreteDensity 2 x 0 ⟨1, by decide⟩ = 1 / 2 := by
    rw [discreteDensity_apply]
    change ((1 : ℝ) / 2) / (x 0 ⟨2, by decide⟩ - x 0 ⟨1, by decide⟩) = 1 / 2
    rw [hx2, hx1]; norm_num
  change ¬ ((v (discreteDensity 2 x 0 ⟨1, by decide⟩) -
      v (discreteDensity 2 x 0 ⟨0, by decide⟩)) /
    (x 0 ⟨1, by decide⟩ - x 0 ⟨0, by decide⟩) ≤ 1 / (0 : ℝ))
  rw [hd1, hd0, hx1, hx0]
  norm_num [v]

/-! ### Proposition 3.4(i): discrete total variation contraction under `(V1)` -/

private lemma sum_abs_le_of_sum_sign_mul_deriv_nonpos {ι : Type*} [Fintype ι]
    {f f' : ι → ℝ → ℝ} {K : ℝ≥0} {t : ℝ} (ht : 0 ≤ t)
    (hlip : ∀ i, LipschitzOnWith K (f i) (Icc 0 t))
    (hderiv : ∀ s ∈ Ioo 0 t, ∀ i, HasDerivAt (f i) (f' i s) s)
    (hsum : ∀ s ∈ Ioo 0 t, ∑ i : ι, Real.sign (f i s) * f' i s ≤ 0) :
    ∑ i : ι, |f i t| ≤ ∑ i : ι, |f i 0| := by
  rcases ht.eq_or_lt with rfl | ht_pos
  · exact le_rfl
  have hlip_abs : LipschitzWith 1 (fun r : ℝ ↦ |r|) := by
    refine LipschitzWith.of_dist_le_mul fun a b ↦ ?_
    simpa [NNReal.coe_one, one_mul, Real.dist_eq] using abs_abs_sub_abs_le_abs_sub a b
  have hac_abs : ∀ i : ι, AbsolutelyContinuousOnInterval (fun s ↦ |f i s|) 0 t := fun i ↦
    hlip_abs.comp_absolutelyContinuousOnInterval
      ((hlip i).mono (by rw [uIcc_of_le ht_pos.le])).absolutelyContinuousOnInterval
  have hftc : (∑ i : ι, |f i t|) - ∑ i : ι, |f i 0| =
      ∫ s in (0 : ℝ)..t, ∑ i : ι, deriv (fun u ↦ |f i u|) s := by
    rw [← Finset.sum_sub_distrib,
      intervalIntegral.integral_finsetSum fun i _ ↦ (hac_abs i).intervalIntegrable_deriv]
    exact Finset.sum_congr rfl fun i _ ↦ ((hac_abs i).integral_deriv_eq_sub).symm
  have hnot_t : ∀ᵐ s ∂volume, s ≠ t := by rw [ae_iff]; simp
  have hae_nonpos : ∀ᵐ s ∂volume.restrict (Ioc 0 t),
      ∑ i : ι, deriv (fun u ↦ |f i u|) s ≤ 0 := by
    rw [ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [hnot_t] with s hne hs_ioc
    have hs_ioo : s ∈ Ioo 0 t := ⟨hs_ioc.1, lt_of_le_of_ne hs_ioc.2 hne⟩
    have hterm : ∀ i : ι, deriv (fun u ↦ |f i u|) s = Real.sign (f i s) * f' i s := by
      intro i
      have hcont : ContinuousAt (f i) s := (hderiv s hs_ioo i).continuousAt
      rcases lt_trichotomy (f i s) 0 with hneg | hzero | hpos
      · have hev : (fun u ↦ |f i u|) =ᶠ[𝓝 s] fun u ↦ -f i u :=
          (hcont.eventually (gt_mem_nhds hneg)).mono fun _ hu ↦ abs_of_neg hu
        rw [hev.deriv_eq, (hderiv s hs_ioo i).fun_neg.deriv, Real.sign_of_neg hneg]; ring
      · have hmin : IsLocalMin (fun u ↦ |f i u|) s :=
          Filter.Eventually.of_forall fun u ↦ by simp [hzero]
        rw [hmin.deriv_eq_zero, hzero, Real.sign_zero, zero_mul]
      · have hev : (fun u ↦ |f i u|) =ᶠ[𝓝 s] f i :=
          (hcont.eventually (lt_mem_nhds hpos)).mono fun _ hu ↦ abs_of_pos hu
        rw [hev.deriv_eq, (hderiv s hs_ioo i).deriv, Real.sign_of_pos hpos, one_mul]
    simp_rw [hterm]
    exact hsum s hs_ioo
  have hint_le : ∫ s in (0 : ℝ)..t, ∑ i : ι, deriv (fun u ↦ |f i u|) s ≤ 0 := by
    rw [intervalIntegral.integral_of_le ht_pos.le]
    exact integral_nonpos_of_ae hae_nonpos
  linarith

private lemma sum_by_parts_fin_zero_ends {N : ℕ} (σ : Fin (N + 1) → ℝ)
    (r' : Fin (N + 2) → ℝ) (h0 : r' 0 = 0) (hN : r' (Fin.last (N + 1)) = 0) :
    ∑ i : Fin (N + 1), σ i * (r' i.succ - r' i.castSucc) =
      ∑ j : Fin N, (σ j.castSucc - σ j.succ) * r' j.castSucc.succ := by
  have hsplit1 : ∑ i : Fin (N + 1), σ i * r' i.succ =
      ∑ j : Fin N, σ j.castSucc * r' j.castSucc.succ := by
    rw [Fin.sum_univ_castSucc]
    have hlast : (Fin.last N).succ = Fin.last (N + 1) := rfl
    rw [hlast, hN, mul_zero, add_zero]
  have hsplit2 : ∑ i : Fin (N + 1), σ i * r' i.castSucc =
      ∑ j : Fin N, σ j.succ * r' j.castSucc.succ := by
    rw [Fin.sum_univ_succ]
    have hcast0 : (0 : Fin (N + 1)).castSucc = 0 := rfl
    rw [hcast0, h0, mul_zero, zero_add]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have heq : j.succ.castSucc = j.castSucc.succ := by ext; simp
    rw [heq]
  simp_rw [mul_sub, Finset.sum_sub_distrib, hsplit1, hsplit2, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ by ring

private lemma real_sign_ge_neg_one (a : ℝ) : -1 ≤ Real.sign a := by
  rcases lt_trichotomy a 0 with h | rfl | h
  · rw [Real.sign_of_neg h]
  · rw [Real.sign_zero]; norm_num
  · rw [Real.sign_of_pos h]; norm_num

private lemma real_sign_le_one (a : ℝ) : Real.sign a ≤ 1 := by
  rcases lt_trichotomy a 0 with h | rfl | h
  · rw [Real.sign_of_neg h]; norm_num
  · rw [Real.sign_zero]; norm_num
  · rw [Real.sign_of_pos h]

private def extDensity (N : ℕ) (x : ℝ → Fin (N + 1) → ℝ) (s : ℝ) (k : Fin (N + 2)) : ℝ :=
  if hk0 : k.val = 0 then 0
  else if hkN : k.val ≤ N then discreteDensity N x s ⟨k.val - 1, by omega⟩
  else 0

private lemma extDensity_zero (N : ℕ) (x : ℝ → Fin (N + 1) → ℝ) (s : ℝ) :
    extDensity N x s 0 = 0 := by simp [extDensity]

private lemma extDensity_last (N : ℕ) (x : ℝ → Fin (N + 1) → ℝ) (s : ℝ) :
    extDensity N x s (Fin.last (N + 1)) = 0 := by
  simp [extDensity, Fin.last]

private lemma extDensity_castSucc_succ {N : ℕ} (x : ℝ → Fin (N + 1) → ℝ) (s : ℝ)
    (j : Fin N) : extDensity N x s j.castSucc.succ = discreteDensity N x s j := by
  have h1 : j.castSucc.succ.val ≠ 0 := by simp
  have h2 : j.castSucc.succ.val ≤ N := by
    change j.val + 1 ≤ N
    exact j.isLt
  have hj : (⟨j.castSucc.succ.val - 1, by omega⟩ : Fin N) = j := by ext; simp
  dsimp only [extDensity]
  rw [dite_eq_right_of_eq_false (eq_false h1), dite_eq_left_of_eq_true (eq_true h2)]
  exact congrArg (discreteDensity N x s) hj

private lemma extDensity_mem_Icc {v : ℝ → ℝ} {N : ℕ} {xBar : Fin (N + 1) → ℝ}
    {x : ℝ → Fin (N + 1) → ℝ} (hx : IsFtLSolution v N xBar x) {s : ℝ} (hs : 0 ≤ s)
    (k : Fin (N + 2)) : extDensity N x s k ∈ Icc (0 : ℝ) 1 := by
  dsimp only [extDensity]
  split_ifs
  · exact ⟨le_rfl, zero_le_one⟩
  · exact Ioc_subset_Icc_self (hx.discreteDensity_mem_Ioc hs _)
  · exact ⟨le_rfl, zero_le_one⟩

private lemma hasDerivWithinAt_extDensity {v : ℝ → ℝ} {N : ℕ} {xBar : Fin (N + 1) → ℝ}
    {x : ℝ → Fin (N + 1) → ℝ} (hx : IsFtLSolution v N xBar x) {s : ℝ} (hs : 0 ≤ s)
    (k : Fin (N + 2)) :
    HasDerivWithinAt (fun u ↦ extDensity N x u k)
      (if h : k.val = 0 ∨ ¬ k.val ≤ N then 0
      else (N : ℝ) * (extDensity N x s k) ^ 2 *
        (v (extDensity N x s k) - v (extDensity N x s ⟨k.val + 1, by omega⟩))) (Ici 0) s := by
  by_cases hk0 : k.val = 0
  · have hfn : (fun u ↦ extDensity N x u k) = fun _ ↦ 0 := by
      ext u; dsimp only [extDensity]
      exact dite_eq_left_of_eq_true (eq_true hk0)
    rw [hfn, dite_eq_left_of_eq_true (eq_true (Or.inl hk0))]
    exact hasDerivWithinAt_const s (Ici 0) 0
  · by_cases hkN : k.val ≤ N
    · have hnot : ¬ (k.val = 0 ∨ ¬ k.val ≤ N) := not_or.mpr ⟨hk0, not_not.mpr hkN⟩
      rw [dite_eq_right_of_eq_false (eq_false hnot)]
      let j : Fin N := ⟨k.val - 1, by omega⟩
      have hfn : (fun u ↦ extDensity N x u k) = fun u ↦ discreteDensity N x u j := by
        ext u; dsimp only [extDensity]
        rw [dite_eq_right_of_eq_false (eq_false hk0), dite_eq_left_of_eq_true (eq_true hkN)]
      have hk_val : extDensity N x s k = discreteDensity N x s j := congrFun hfn s
      rw [hfn, hk_val]
      by_cases hj_lt : j.val + 1 < N
      · let j' : Fin (N - 1) := ⟨j.val, by omega⟩
        have hj0 : (⟨j'.val, by omega⟩ : Fin N) = j := Fin.ext rfl
        have hj1 : (⟨j'.val + 1, by omega⟩ : Fin N) = ⟨j.val + 1, hj_lt⟩ := Fin.ext rfl
        have hd := hx.hasDerivWithinAt_discreteDensity_castSucc hs j'
        rw [hj0, hj1] at hd
        have hk1_eq : (⟨k.val + 1, by omega⟩ : Fin (N + 2)) =
            (⟨j.val + 1, hj_lt⟩ : Fin N).castSucc.succ := by
          ext; dsimp [j]; simp; omega
        rw [hk1_eq, extDensity_castSucc_succ]
        exact hd
      · have hj_last : j = ⟨N - 1, Nat.sub_lt hx.pos zero_lt_one⟩ := by
          have := j.isLt; ext; change j.val = N - 1; omega
        have hd := hx.hasDerivWithinAt_discreteDensity_last hs
        rw [← hj_last] at hd
        have hkN_eq : k.val = N := by
          have hj_val : j.val + 1 ≥ N := Nat.le_of_not_lt hj_lt
          have hj_ltN := j.isLt
          dsimp [j] at hj_val hj_ltN
          omega
        have hk1_eq : (⟨k.val + 1, by omega⟩ : Fin (N + 2)) =
            Fin.last (N + 1) := by
          ext; simp [Fin.last, hkN_eq]
        rw [hk1_eq, extDensity_last]
        exact hd.congr_deriv (by rw [vmax_apply]; ring)
    · have hfn : (fun u ↦ extDensity N x u k) = fun _ ↦ 0 := by
        ext u; dsimp only [extDensity]
        rw [dite_eq_right_of_eq_false (eq_false hk0), dite_eq_right_of_eq_false (eq_false hkN)]
      rw [hfn, dite_eq_left_of_eq_true (eq_true (Or.inr hkN))]
      exact hasDerivWithinAt_const s (Ici 0) 0

private lemma lipschitzOnWith_extDensity {v : ℝ → ℝ} {L : ℝ≥0} (hv : IsVelocityV1 v L)
    {N : ℕ} {xBar : Fin (N + 1) → ℝ} {x : ℝ → Fin (N + 1) → ℝ}
    (hx : IsFtLSolution v N xBar x) (k : Fin (N + 2)) :
    LipschitzOnWith ⟨(N : ℝ) * vmax v, mul_nonneg (Nat.cast_nonneg N) hv.vmax_pos.le⟩
      (fun u ↦ extDensity N x u k) (Ici 0) := by
  by_cases hk0 : k.val = 0
  · have hfn : (fun u ↦ extDensity N x u k) = fun _ ↦ 0 := by
      ext u; dsimp only [extDensity]
      exact dite_eq_left_of_eq_true (eq_true hk0)
    rw [hfn]; exact ((LipschitzWith.const (0 : ℝ)).weaken bot_le).lipschitzOnWith
  · by_cases hkN : k.val ≤ N
    · let j : Fin N := ⟨k.val - 1, by omega⟩
      have hfn : (fun u ↦ extDensity N x u k) = fun u ↦ discreteDensity N x u j := by
        ext u; dsimp only [extDensity]
        rw [dite_eq_right_of_eq_false (eq_false hk0), dite_eq_left_of_eq_true (eq_true hkN)]
      rw [hfn]; exact lipschitzOnWith_discreteDensity hv hx j
    · have hfn : (fun u ↦ extDensity N x u k) = fun _ ↦ 0 := by
        ext u; dsimp only [extDensity]
        rw [dite_eq_right_of_eq_false (eq_false hk0), dite_eq_right_of_eq_false (eq_false hkN)]
      rw [hfn]; exact ((LipschitzWith.const (0 : ℝ)).weaken bot_le).lipschitzOnWith

/-- Proposition 3.4(i): under `IsVelocityV1`, the discrete total variation is non-increasing
in time along any FtL solution, $\mathrm{TV}(\rho^{E,N}(t); \mathbb{R}) \le
\mathrm{TV}(\rho^{E,N}(0); \mathbb{R})$ for all $t \ge 0$. -/
theorem discreteTotalVariation_le_init {v : ℝ → ℝ} {L : ℝ≥0} (hv : IsVelocityV1 v L)
    {N : ℕ} {xBar : Fin (N + 1) → ℝ} {x : ℝ → Fin (N + 1) → ℝ}
    (hx : IsFtLSolution v N xBar x) {t : ℝ} (ht : 0 ≤ t) :
    discreteTotalVariation N x t ≤ discreteTotalVariation N x 0 := by
  let r' : Fin (N + 2) → ℝ → ℝ := fun k s ↦
    if h : k.val = 0 ∨ ¬ k.val ≤ N then 0
    else (N : ℝ) * (extDensity N x s k) ^ 2 *
      (v (extDensity N x s k) - v (extDensity N x s ⟨k.val + 1, by omega⟩))
  let f : Fin (N + 1) → ℝ → ℝ := fun i s ↦
    extDensity N x s i.succ - extDensity N x s i.castSucc
  let f' : Fin (N + 1) → ℝ → ℝ := fun i s ↦ r' i.succ s - r' i.castSucc s
  have hsum_abs_eq : ∀ s ≥ 0, ∑ i : Fin (N + 1), |f i s| = discreteTotalVariation N x s := by
    intro s hs
    have hN_pos := hx.pos
    rw [discreteTotalVariation_of_pos hN_pos, Fin.sum_univ_succ]
    have h0_eq : |f 0 s| = discreteDensity N x s ⟨0, hN_pos⟩ := by
      have hf0 : f 0 s = discreteDensity N x s ⟨0, hN_pos⟩ := by
        have h0_cast : (0 : Fin (N + 1)).castSucc = 0 := rfl
        have h0_succ : (0 : Fin (N + 1)).succ = (⟨0, hN_pos⟩ : Fin N).castSucc.succ := rfl
        dsimp only [f]
        rw [h0_cast, extDensity_zero, h0_succ, extDensity_castSucc_succ, sub_zero]
      rw [hf0, abs_of_pos (hx.discreteDensity_mem_Ioc hs ⟨0, hN_pos⟩).1]
    let g : ℕ → ℝ := fun k ↦ if hk : k < N then |f (⟨k, hk⟩ : Fin N).succ s| else 0
    have hsplit : ∑ i : Fin N, |f i.succ s| =
        (∑ j : Fin (N - 1), g j.val) + g (N - 1) := by
      have h1 : ∑ i : Fin N, |f i.succ s| = ∑ k ∈ Finset.range N, g k := by
        rw [← Fin.sum_univ_eq_sum_range]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        dsimp only [g]
        rw [dite_eq_left_of_eq_true (eq_true i.isLt)]
      have hsub_eq : N = (N - 1) + 1 := (Nat.sub_add_cancel hN_pos).symm
      rw [h1]
      conv_lhs => rw [hsub_eq, Finset.sum_range_succ]
      rw [← Fin.sum_univ_eq_sum_range]
    have hmid_eq : ∑ j : Fin (N - 1), g j.val = ∑ j : Fin (N - 1),
        |discreteDensity N x s ⟨j.val + 1, by omega⟩ -
          discreteDensity N x s ⟨j.val, by omega⟩| := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hjN : j.val < N := by omega
      dsimp only [g]
      rw [dite_eq_left_of_eq_true (eq_true hjN)]
      have h1 : (⟨j.val, hjN⟩ : Fin N).succ.succ =
          (⟨j.val + 1, by omega⟩ : Fin N).castSucc.succ := by ext; simp
      have h0 : (⟨j.val, hjN⟩ : Fin N).succ.castSucc =
          (⟨j.val, hjN⟩ : Fin N).castSucc.succ := by ext; simp
      dsimp only [f]
      rw [h1, h0, extDensity_castSucc_succ, extDensity_castSucc_succ]
    have hlast_eq : g (N - 1) = discreteDensity N x s ⟨N - 1, Nat.sub_lt hN_pos zero_lt_one⟩ := by
      have hlt : N - 1 < N := Nat.sub_lt hN_pos zero_lt_one
      dsimp only [g]
      rw [dite_eq_left_of_eq_true (eq_true hlt)]
      have h1 : (⟨N - 1, hlt⟩ : Fin N).succ.succ = Fin.last (N + 1) := by
        ext; simp [Fin.last]; omega
      have h0 : (⟨N - 1, hlt⟩ : Fin N).succ.castSucc =
          (⟨N - 1, hlt⟩ : Fin N).castSucc.succ := by ext; simp
      dsimp only [f]
      rw [h1, h0, extDensity_last, extDensity_castSucc_succ, zero_sub, abs_neg,
        abs_of_pos (hx.discreteDensity_mem_Ioc hs ⟨N - 1, hlt⟩).1]
    rw [h0_eq, hsplit, hmid_eq, hlast_eq]
    ring
  let Kρ : ℝ≥0 := ⟨(N : ℝ) * vmax v, mul_nonneg (Nat.cast_nonneg N) hv.vmax_pos.le⟩
  rw [← hsum_abs_eq t ht, ← hsum_abs_eq 0 le_rfl]
  refine sum_abs_le_of_sum_sign_mul_deriv_nonpos (f := f) (f' := f') (K := Kρ + Kρ) ht ?_ ?_ ?_
  · intro i
    exact ((lipschitzOnWith_extDensity hv hx i.succ).mono Icc_subset_Ici_self).sub
      ((lipschitzOnWith_extDensity hv hx i.castSucc).mono Icc_subset_Ici_self)
  · intro s hs i
    exact ((hasDerivWithinAt_extDensity hx hs.1.le i.succ).hasDerivAt (Ici_mem_nhds hs.1)).sub
      ((hasDerivWithinAt_extDensity hx hs.1.le i.castSucc).hasDerivAt (Ici_mem_nhds hs.1))
  · intro s hs
    have h0' : r' 0 s = 0 := by simp [r']
    have hN' : r' (Fin.last (N + 1)) s = 0 := by simp [r', Fin.last]
    rw [sum_by_parts_fin_zero_ends (fun i ↦ Real.sign (f i s)) (fun k ↦ r' k s) h0' hN']
    refine Finset.sum_nonpos fun j _ ↦ ?_
    have hj_val : j.castSucc.succ.val = j.val + 1 := rfl
    have hnot : ¬ (j.castSucc.succ.val = 0 ∨ ¬ j.castSucc.succ.val ≤ N) := by
      have := j.isLt; omega
    have hj_succ : (⟨j.castSucc.succ.val + 1, by have := j.isLt; omega⟩ : Fin (N + 2)) =
        j.succ.succ := by
      ext; simp
    have hr'_val : r' j.castSucc.succ s =
        (N : ℝ) * (extDensity N x s j.castSucc.succ) ^ 2 *
          (v (extDensity N x s j.castSucc.succ) - v (extDensity N x s j.succ.succ)) := by
      dsimp only [r']
      rw [dite_eq_right_of_eq_false (eq_false hnot), hj_succ]
    have hf_succ : f j.succ s = extDensity N x s j.succ.succ -
        extDensity N x s j.castSucc.succ := by
      have heq : j.succ.castSucc = j.castSucc.succ := by ext; simp
      simp [f, heq]
    have hcoeff_nonneg : 0 ≤ (N : ℝ) * (extDensity N x s j.castSucc.succ) ^ 2 := by positivity
    have ha := extDensity_mem_Icc hx hs.1.le j.castSucc.succ
    have hb := extDensity_mem_Icc hx hs.1.le j.succ.succ
    rcases lt_trichotomy (extDensity N x s j.castSucc.succ)
        (extDensity N x s j.succ.succ) with hlt | heq | hgt
    · have hsign : Real.sign (f j.succ s) = 1 := by
        rw [hf_succ]; exact Real.sign_of_pos (sub_pos.mpr hlt)
      have hdiff_nonpos : Real.sign (f j.castSucc s) - Real.sign (f j.succ s) ≤ 0 := by
        rw [hsign]; linarith [real_sign_le_one (f j.castSucc s)]
      have hv_nonneg : 0 ≤ v (extDensity N x s j.castSucc.succ) -
          v (extDensity N x s j.succ.succ) :=
        sub_nonneg.mpr (hv.antitoneOn ha hb hlt.le)
      rw [hr'_val]
      exact mul_nonpos_of_nonpos_of_nonneg hdiff_nonpos (mul_nonneg hcoeff_nonneg hv_nonneg)
    · rw [hr'_val, heq, sub_self, mul_zero, mul_zero]
    · have hsign : Real.sign (f j.succ s) = -1 := by
        rw [hf_succ]; exact Real.sign_of_neg (sub_neg.mpr hgt)
      have hdiff_nonneg : 0 ≤ Real.sign (f j.castSucc s) - Real.sign (f j.succ s) := by
        rw [hsign]; linarith [real_sign_ge_neg_one (f j.castSucc s)]
      have hv_nonpos : v (extDensity N x s j.castSucc.succ) -
          v (extDensity N x s j.succ.succ) ≤ 0 :=
        sub_nonpos.mpr (hv.antitoneOn hb ha hgt.le)
      rw [hr'_val]
      exact mul_nonpos_of_nonneg_of_nonpos hdiff_nonneg
        (mul_nonpos_of_nonneg_of_nonpos hcoeff_nonneg hv_nonpos)

/-! ### Proposition 3.4(ii): uniform total variation bounds under `(V1)` and `(V2)` -/

private lemma sum_fin_sub_pred_eq {N : ℕ} (hN : 0 < N) (u : Fin N → ℝ) :
    ∑ j : Fin (N - 1), (u ⟨j.val + 1, by omega⟩ - u ⟨j.val, by omega⟩) =
      u ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ - u ⟨0, hN⟩ := by
  have hgen : ∀ m : ℕ, ∀ hm : m < N,
      ∑ j : Fin m, (u ⟨j.val + 1, by omega⟩ - u ⟨j.val, by omega⟩) =
        u ⟨m, hm⟩ - u ⟨0, hN⟩ := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      rw [Fin.sum_univ_castSucc]
      have hprev := ih (by omega)
      have hsum_eq : (∑ i : Fin m,
            (u ⟨(i.castSucc).val + 1, by omega⟩ - u ⟨(i.castSucc).val, by omega⟩)) =
          ∑ j : Fin m, (u ⟨j.val + 1, by omega⟩ - u ⟨j.val, by omega⟩) :=
        Finset.sum_congr rfl fun _ _ ↦ rfl
      rw [hsum_eq, hprev]; dsimp [Fin.last]; ring
  exact hgen (N - 1) (Nat.sub_lt hN zero_lt_one)

private lemma sum_fin_sub_pred_eq_pos {N : ℕ} (hN : 0 < N) (u : Fin (N + 1) → ℝ) :
    (∑ j : Fin (N - 1), (u ⟨j.val + 1, by omega⟩ - u ⟨j.val, by omega⟩)) +
        (u (Fin.last N) - u ⟨N - 1, by omega⟩) =
      u (Fin.last N) - u 0 := by
  have hgen : ∀ m : ℕ, ∀ hm : m < N,
      (∑ j : Fin m, (u ⟨j.val + 1, by omega⟩ - u ⟨j.val, by omega⟩)) =
        u ⟨m, by omega⟩ - u 0 := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      rw [Fin.sum_univ_castSucc]
      have hprev := ih (by omega)
      have hsum_eq : (∑ i : Fin m,
            (u ⟨(i.castSucc).val + 1, by omega⟩ - u ⟨(i.castSucc).val, by omega⟩)) =
          ∑ j : Fin m, (u ⟨j.val + 1, by omega⟩ - u ⟨j.val, by omega⟩) :=
        Finset.sum_congr rfl fun _ _ ↦ rfl
      rw [hsum_eq, hprev]; dsimp [Fin.last]; ring
  rw [hgen (N - 1) (Nat.sub_lt hN zero_lt_one)]
  ring

/-- Sharp Oleinik velocity total variation bound for all $t > 0$ under `IsVelocityV1` and
`IsVelocityV2`:
$\mathrm{TV}(v(\rho^{E,N}(t)); \mathbb{R}) \le 2 v_{\max} + 2 (\bar{x}_N - \bar{x}_0) / t$. -/
theorem discreteVelTotalVariation_le_two_mul_vmax_add {v : ℝ → ℝ} {L : ℝ≥0}
    (hv1 : IsVelocityV1 v L) (hv2 : IsVelocityV2 v) {N : ℕ} {xBar : Fin (N + 1) → ℝ}
    {x : ℝ → Fin (N + 1) → ℝ} (hx : IsFtLSolution v N xBar x) {t : ℝ} (ht : 0 < t) :
    discreteVelTotalVariation v N x t ≤
      2 * vmax v + 2 * (xBar (Fin.last N) - xBar 0) / t := by
  have hN := hx.pos
  rw [discreteVelTotalVariation_of_pos v hN]
  have hb0 := hv1.bounds (Ioc_subset_Icc_self (hx.discreteDensity_mem_Ioc ht.le ⟨0, hN⟩))
  have hbLast := hv1.bounds
    (Ioc_subset_Icc_self (hx.discreteDensity_mem_Ioc ht.le ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩))
  have hv0 : v 0 = vmax v := (vmax_apply v).symm
  rw [hv0, abs_of_nonpos (sub_nonpos.mpr hb0.2), abs_of_nonpos (sub_nonpos.mpr hbLast.2)]
  have habs_eq : ∀ r : ℝ, |r| = 2 * max r 0 - r := fun r ↦ by
    rcases le_total 0 r with h | h
    · rw [abs_of_nonneg h, max_eq_left h]; ring
    · rw [abs_of_nonpos h, max_eq_right h]; ring
  have hsum_abs : (∑ j : Fin (N - 1),
        |v (discreteDensity N x t ⟨j.val + 1, by omega⟩) -
          v (discreteDensity N x t ⟨j.val, by omega⟩)|) =
      2 * (∑ j : Fin (N - 1),
        max (v (discreteDensity N x t ⟨j.val + 1, by omega⟩) -
          v (discreteDensity N x t ⟨j.val, by omega⟩)) 0) -
        (v (discreteDensity N x t ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩) -
          v (discreteDensity N x t ⟨0, hN⟩)) := by
    have h1 : ∀ j : Fin (N - 1),
        |v (discreteDensity N x t ⟨j.val + 1, by omega⟩) -
          v (discreteDensity N x t ⟨j.val, by omega⟩)| =
        2 * max (v (discreteDensity N x t ⟨j.val + 1, by omega⟩) -
          v (discreteDensity N x t ⟨j.val, by omega⟩)) 0 -
          (v (discreteDensity N x t ⟨j.val + 1, by omega⟩) -
            v (discreteDensity N x t ⟨j.val, by omega⟩)) := fun _ ↦ habs_eq _
    rw [Finset.sum_congr rfl fun j _ ↦ h1 j, Finset.sum_sub_distrib, ← Finset.mul_sum,
      sum_fin_sub_pred_eq hN (fun k ↦ v (discreteDensity N x t k))]
  have hmax_le : ∀ j : Fin (N - 1),
      max (v (discreteDensity N x t ⟨j.val + 1, by omega⟩) -
          v (discreteDensity N x t ⟨j.val, by omega⟩)) 0 ≤
        (x t ⟨j.val + 1, by omega⟩ - x t ⟨j.val, by omega⟩) / t := by
    intro j
    have hmono := hx.strictMono ht.le
    have hidx : (⟨j.val, by omega⟩ : Fin (N + 1)) < ⟨j.val + 1, by omega⟩ := by
      simp [Fin.lt_def]
    have hgap_pos : 0 < x t ⟨j.val + 1, by omega⟩ - x t ⟨j.val, by omega⟩ :=
      sub_pos.mpr (hmono hidx)
    have hle_div := discreteOleinik_le_one_div hv1 hv2 hx ht j
    rw [div_le_iff₀ hgap_pos] at hle_div
    exact max_le (by linarith [show 1 / t * (x t ⟨j.val + 1, by omega⟩ - x t ⟨j.val, by omega⟩) =
      (x t ⟨j.val + 1, by omega⟩ - x t ⟨j.val, by omega⟩) / t by ring])
      (div_nonneg hgap_pos.le ht.le)
  have hlast_le : vmax v - v (discreteDensity N x t ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩) ≤
      (x t (Fin.last N) - x t ⟨N - 1, by omega⟩) / t := by
    have hmono := hx.strictMono ht.le
    have hidx : (⟨N - 1, by omega⟩ : Fin (N + 1)) < Fin.last N := by
      simp [Fin.lt_def, Fin.last]; omega
    have hgap_pos : 0 < x t (Fin.last N) - x t ⟨N - 1, by omega⟩ := sub_pos.mpr (hmono hidx)
    have hle_div := discreteOleinik_last_le_one_div hv1 hv2 hx ht
    rw [vmax_apply]
    rw [div_le_iff₀ hgap_pos] at hle_div
    linarith [show 1 / t * (x t (Fin.last N) - x t ⟨N - 1, by omega⟩) =
      (x t (Fin.last N) - x t ⟨N - 1, by omega⟩) / t by ring]
  have hsum_pos : (∑ j : Fin (N - 1),
        max (v (discreteDensity N x t ⟨j.val + 1, by omega⟩) -
          v (discreteDensity N x t ⟨j.val, by omega⟩)) 0) +
      (vmax v - v (discreteDensity N x t ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩)) ≤
      (x t (Fin.last N) - x t 0) / t := by
    calc
      _ ≤ (∑ j : Fin (N - 1), (x t ⟨j.val + 1, by omega⟩ - x t ⟨j.val, by omega⟩) / t) +
          (x t (Fin.last N) - x t ⟨N - 1, by omega⟩) / t :=
        add_le_add (Finset.sum_le_sum fun j _ ↦ hmax_le j) hlast_le
      _ = ((∑ j : Fin (N - 1), (x t ⟨j.val + 1, by omega⟩ - x t ⟨j.val, by omega⟩)) +
          (x t (Fin.last N) - x t ⟨N - 1, by omega⟩)) / t := by
        simp_rw [← Finset.sum_div, add_div]
      _ = (x t (Fin.last N) - x t 0) / t := by rw [sum_fin_sub_pred_eq_pos hN (x t)]
  have hspan : (x t (Fin.last N) - x t 0) / t ≤
      vmax v + (xBar (Fin.last N) - xBar 0) / t := by
    calc
      (x t (Fin.last N) - x t 0) / t
        ≤ (xBar (Fin.last N) - xBar 0 + t * vmax v) / t :=
          div_le_div_of_nonneg_right (hx.span_le_init_add_mul_vmax hv1 ht.le) ht.le
      _ = vmax v + (xBar (Fin.last N) - xBar 0) / t := by
          field_simp [ht.ne']; ring
  rw [hsum_abs, mul_div_assoc]
  linarith

/-- Discrete velocity total variation bound via the discrete Oleinik condition for $t > 0$
under `IsVelocityV1` and `IsVelocityV2`:
$\mathrm{TV}(v(\rho^{E,N}(t)); \mathbb{R}) \le 4 v_{\max} + 2 (\bar{x}_N - \bar{x}_0) / t$. -/
theorem discreteVelTotalVariation_le_oleinik {v : ℝ → ℝ} {L : ℝ≥0} (hv1 : IsVelocityV1 v L)
    (hv2 : IsVelocityV2 v) {N : ℕ} {xBar : Fin (N + 1) → ℝ} {x : ℝ → Fin (N + 1) → ℝ}
    (hx : IsFtLSolution v N xBar x) {t : ℝ} (ht : 0 < t) :
    discreteVelTotalVariation v N x t ≤
      4 * vmax v + 2 * (xBar (Fin.last N) - xBar 0) / t := by
  have h2 := discreteVelTotalVariation_le_two_mul_vmax_add hv1 hv2 hx ht
  linarith [hv1.vmax_pos]

/-- Comparison between the discrete density total variation and the discrete velocity total
variation via an inverse Lipschitz constant $C_{\mathrm{inv}}$ of $v$ on $[0, 1]$. -/
theorem discreteTotalVariation_le_mul_discreteVelTotalVariation {v : ℝ → ℝ} {N : ℕ}
    {xBar : Fin (N + 1) → ℝ} {x : ℝ → Fin (N + 1) → ℝ} (hx : IsFtLSolution v N xBar x)
    {t : ℝ} (ht : 0 ≤ t) {C_inv : ℝ}
    (hC : ∀ ⦃ρ₁ ρ₂ : ℝ⦄, ρ₁ ∈ Icc 0 1 → ρ₂ ∈ Icc 0 1 → |ρ₁ - ρ₂| ≤ C_inv * |v ρ₁ - v ρ₂|) :
    discreteTotalVariation N x t ≤ C_inv * discreteVelTotalVariation v N x t := by
  have hN := hx.pos
  rw [discreteTotalVariation_of_pos hN, discreteVelTotalVariation_of_pos v hN]
  have h0_mem := hx.discreteDensity_mem_Ioc ht ⟨0, hN⟩
  have hlast_mem := hx.discreteDensity_mem_Ioc ht ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩
  have hzero_mem : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h0 : discreteDensity N x t ⟨0, hN⟩ ≤
      C_inv * |v (discreteDensity N x t ⟨0, hN⟩) - v 0| := by
    have := hC (Ioc_subset_Icc_self h0_mem) hzero_mem
    rwa [sub_zero, abs_of_pos h0_mem.1] at this
  have hlast : discreteDensity N x t ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ ≤
      C_inv * |v (discreteDensity N x t ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩) - v 0| := by
    have := hC (Ioc_subset_Icc_self hlast_mem) hzero_mem
    rwa [sub_zero, abs_of_pos hlast_mem.1] at this
  have hmid : ∑ j : Fin (N - 1),
        |discreteDensity N x t ⟨j.val + 1, by omega⟩ -
          discreteDensity N x t ⟨j.val, by omega⟩| ≤
      C_inv * ∑ j : Fin (N - 1),
        |v (discreteDensity N x t ⟨j.val + 1, by omega⟩) -
          v (discreteDensity N x t ⟨j.val, by omega⟩)| := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ hC
      (Ioc_subset_Icc_self (hx.discreteDensity_mem_Ioc ht ⟨j.val + 1, by omega⟩))
      (Ioc_subset_Icc_self (hx.discreteDensity_mem_Ioc ht ⟨j.val, by omega⟩))
  linarith

/-- Proposition 3.4(ii) (single trajectory): under `IsVelocityV1` and `IsVelocityV2`, for any
$\delta > 0$ there exists $C > 0$ such that $\mathrm{TV}(\rho^{E,N}(t); \mathbb{R}) \le C$
for all $t \ge \delta$. -/
theorem discreteTotalVariation_le_of_isVelocityV2 {v : ℝ → ℝ} {L : ℝ≥0}
    (hv1 : IsVelocityV1 v L) (hv2 : IsVelocityV2 v) {N : ℕ} {xBar : Fin (N + 1) → ℝ}
    {x : ℝ → Fin (N + 1) → ℝ} (hx : IsFtLSolution v N xBar x) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C > 0, ∀ t ≥ δ, discreteTotalVariation N x t ≤ C := by
  obtain ⟨C_inv, hC_inv_pos, hC_inv⟩ := hv1.exists_abs_sub_le_mul_abs_sub
  have hspan_nonneg : 0 ≤ xBar (Fin.last N) - xBar 0 :=
    sub_nonneg.mpr ((hx.initialConfig.strictMono hx.pos).monotone (Fin.zero_le _))
  refine ⟨C_inv * (4 * vmax v + 2 * (xBar (Fin.last N) - xBar 0) / δ), ?_, fun t ht ↦ ?_⟩
  · exact mul_pos hC_inv_pos (by positivity [hv1.vmax_pos])
  · have ht_pos : 0 < t := hδ.trans_le ht
    have htv := (discreteTotalVariation_le_mul_discreteVelTotalVariation hx ht_pos.le hC_inv).trans
      (mul_le_mul_of_nonneg_left (discreteVelTotalVariation_le_oleinik hv1 hv2 hx ht_pos)
        hC_inv_pos.le)
    have hdiv : (xBar (Fin.last N) - xBar 0) / t ≤ (xBar (Fin.last N) - xBar 0) / δ :=
      div_le_div_of_nonneg_left hspan_nonneg hδ ht
    refine htv.trans (mul_le_mul_of_nonneg_left ?_ hC_inv_pos.le)
    rw [mul_div_assoc, mul_div_assoc]
    linarith [hdiv]

/-- Proposition 3.4(ii) (uniform in $N$): under `IsVelocityV1`, `IsVelocityV2`, and
`HasUniformBoundedInitialSupport x K`, for any $\delta > 0$ there exists $C > 0$ independent of
$N$ such that $\mathrm{TV}(\rho^{E,N}(t); \mathbb{R}) \le C$ for all $N > 0$ and $t \ge \delta$. -/
theorem exists_discreteTotalVariation_le_of_isVelocityV2 {v : ℝ → ℝ} {L : ℝ≥0}
    (hv1 : IsVelocityV1 v L) (hv2 : IsVelocityV2 v)
    {x : (N : ℕ) → ℝ → Fin (N + 1) → ℝ} {K : Set ℝ}
    (hK : HasUniformBoundedInitialSupport x K)
    (hx : ∀ N : ℕ, 0 < N → IsFtLSolution v N (x N 0) (x N))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ C > 0, ∀ N : ℕ, 0 < N → ∀ t ≥ δ, discreteTotalVariation N (x N) t ≤ C := by
  obtain ⟨C_inv, hC_inv_pos, hC_inv⟩ := hv1.exists_abs_sub_le_mul_abs_sub
  obtain ⟨hK_bdd, hK_mem⟩ := (hasUniformBoundedInitialSupport_iff x K).mp hK
  obtain ⟨R, hR⟩ := hK_bdd.subset_closedBall (0 : ℝ)
  let R₀ : ℝ := max R 0
  have hR₀_nonneg : 0 ≤ R₀ := le_max_right R 0
  refine ⟨C_inv * (4 * vmax v + 2 * (2 * R₀) / δ), ?_, fun N hN t ht ↦ ?_⟩
  · exact mul_pos hC_inv_pos (by positivity [hv1.vmax_pos])
  · have ht_pos : 0 < t := hδ.trans_le ht
    have hxN := hx N hN
    have htv := (discreteTotalVariation_le_mul_discreteVelTotalVariation hxN ht_pos.le hC_inv).trans
      (mul_le_mul_of_nonneg_left (discreteVelTotalVariation_le_oleinik hv1 hv2 hxN ht_pos)
        hC_inv_pos.le)
    have hmem_last := hR (hK_mem N hN (Fin.last N))
    have hmem_zero := hR (hK_mem N hN 0)
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_le] at hmem_last hmem_zero
    have hspan_le : x N 0 (Fin.last N) - x N 0 0 ≤ 2 * R₀ := by linarith [le_max_left R 0]
    have hdiv : (x N 0 (Fin.last N) - x N 0 0) / t ≤ (2 * R₀) / δ :=
      (div_le_div_of_nonneg_right hspan_le ht_pos.le).trans
        (div_le_div_of_nonneg_left (by linarith) hδ ht)
    refine htv.trans (mul_le_mul_of_nonneg_left ?_ hC_inv_pos.le)
    rw [mul_div_assoc, mul_div_assoc]
    linarith [hdiv]

end Papers.arxiv_2403_11526
