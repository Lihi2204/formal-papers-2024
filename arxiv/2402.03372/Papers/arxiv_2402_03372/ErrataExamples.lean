module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kamal Saleh, "On a Simple Continuation for
   Partial Sums", arXiv:2402.03372 (v1), https://arxiv.org/abs/2402.03372. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_03372.ApplicationsAndErrata
public import Papers.arxiv_2402_03372.CalculusAndPDE

import PaperLib.Analysis.SpecialFunctions.Polygamma
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import TauCeti.Analysis.SpecialFunctions.Gamma.Real

/-!
# Source Discrepancy Counterexamples for `arXiv:2402.03372v1`

Compiling counterexamples on genuine real-valued functions documenting the statement discrepancies
listed in `README.md#formalization-notes` (`ref.tex:65, 94, 100, 102, 149`).

## Main declarations

- `Papers.arxiv_2402_03372.erratum_alternating_even_start_counterexample`: lower index `k = 0` vs
  `k = 1` in the alternating monotone decomposition (`ref.tex:65`).
- `Papers.arxiv_2402_03372.erratum_lower_taylor_counterexample`: constant/linear offset and
  inner shift in the lower-bound Taylor expansion around $y = x + 1$ (`ref.tex:94`).
- `Papers.arxiv_2402_03372.erratum_integral_upper_sign_counterexample`: sign of the integral
  term when integrating `contSum` with respect to the upper bound (`ref.tex:100`).
- `Papers.arxiv_2402_03372.erratum_integral_lower_sign_counterexample`: overall sign of the
  series when integrating `contSum` with respect to the lower bound (`ref.tex:102`).
- `Papers.arxiv_2402_03372.erratum_genHarmonic_antidiff_coeff_counterexample`: coefficient
  $-(m - 1)$ vs $-1 / (m - 1)$ in the antiderivative identity for $H_x^{(m-1)}$ (`ref.tex:149`).
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2402_03372

private lemma integral_inv_shifted_nonneg (c : ℝ) (hc : 0 ≤ c + 1) :
    0 ≤ ∫ t in (c + 1)..(c + 2), t⁻¹ :=
  intervalIntegral.integral_nonneg (a := c + 1) (b := c + 2) (by linarith)
    fun t ht ↦ inv_nonneg.mpr (by linarith [ht.1])

private lemma hasSum_inv_sq_sub_add_one {c : ℝ} (hc : 0 < c) :
    HasSum (fun k : ℕ ↦ (((k : ℝ) + c) ^ 2)⁻¹ - (((k : ℝ) + c + 1) ^ 2)⁻¹) ((c ^ 2)⁻¹) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg]
  · have hpart : ∀ N : ℕ,
        (∑ k ∈ Finset.range N, ((((k : ℝ) + c) ^ 2)⁻¹ - (((k : ℝ) + c + 1) ^ 2)⁻¹)) =
          (c ^ 2)⁻¹ - (((N : ℝ) + c) ^ 2)⁻¹ := by
      intro N
      induction N with
      | zero => simp
      | succ N ih =>
        rw [Finset.sum_range_succ, ih]
        push_cast
        ring
    simp_rw [hpart]
    have ht : Tendsto (fun N : ℕ ↦ (((N : ℝ) + c) ^ 2)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp
        (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := c))))
    simpa using (tendsto_const_nhds (x := (c ^ 2)⁻¹)).sub ht
  · exact fun _ ↦ sub_nonneg.mpr
      (inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) (by linarith) 2))

/-- Counterexample to the even-subsum lower index `k = 0` in `ref.tex:65` at $n = 1$. -/
theorem erratum_alternating_even_start_counterexample :
    let g : ℝ → ℝ := fun t ↦ (t + 1)⁻¹
    (∑ k ∈ Finset.Icc (0 : ℕ) (1 / 2), g ((2 * k : ℕ) : ℝ)) -
      (∑ k ∈ Finset.Icc (1 : ℕ) ((1 + 1) / 2), g ((2 * k - 1 : ℕ) : ℝ)) ≠
      ∑ k ∈ Finset.Icc (1 : ℕ) 1, Real.cos (Real.pi * (k : ℝ)) * g (k : ℝ) := by
  intro g; rw [show (1 : ℕ) / 2 = 0 by norm_num, show ((1 : ℕ) + 1) / 2 = 1 by norm_num]
  simp only [Finset.Icc_self, Finset.sum_singleton, Nat.mul_zero, Nat.cast_zero,
    zero_add, inv_one, mul_one, Nat.cast_one, Real.cos_pi, g]; norm_num

/-- Counterexample to the lower-bound Taylor expansion around $y = x + 1$ in `ref.tex:94`. -/
theorem erratum_lower_taylor_counterexample :
    let f : ℝ → ℝ := fun t ↦ t⁻¹
    contSum f 0 2 1 ≠
      0 * (2 - 1 + 1) + f 1 +
        ∑' k : ℕ, ((2 - 1 - 1) ^ (k + 1) / ((k + 1).factorial : ℝ)) *
          ∑' n : ℕ, iteratedDeriv (k + 1) f ((n : ℝ) + 1) := by
  intro f
  rw [show contSum f 0 2 1 = 0 from by
    rw [show (1 : ℝ) = 2 - 1 by norm_num]; exact contSum_self_sub_one f 0 2,
    show (fun k : ℕ ↦ ((2 - 1 - 1 : ℝ) ^ (k + 1) / ((k + 1).factorial : ℝ)) *
      ∑' n : ℕ, iteratedDeriv (k + 1) f ((n : ℝ) + 1)) = fun _ ↦ 0 from funext fun k ↦ by
      rw [show (2 - 1 - 1 : ℝ) = 0 by norm_num, zero_pow (Nat.succ_ne_zero k)]; ring, tsum_zero]
  dsimp [f]; norm_num

/-- Counterexample to the upper-bound integral sign in `ref.tex:100`. -/
theorem erratum_integral_upper_sign_counterexample :
    let f : ℝ → ℝ := fun t ↦ t⁻¹
    (∫ t in (0 : ℝ)..1, contSum f 0 1 t) ≠
      0 + ∑' k : ℕ, (f ((k : ℝ) + 1) * (1 - 0) + ∫ t in ((k : ℝ) + 1)..((k : ℝ) + 2), f t) := by
  intro f
  have hlhs : (∫ t in (0 : ℝ)..1, contSum f 0 1 t) = Real.eulerMascheroniConstant := by
    rw [show (fun t : ℝ ↦ contSum f 0 1 t) = harmonicCont from funext fun t ↦ by
      rw [harmonicCont_def, contSum_def, contSumOne_def]; simp [f], integral_harmonicCont_zero_one]
  have hgamma_pos : 0 < Real.eulerMascheroniConstant := by
    linarith [Real.one_half_lt_eulerMascheroniConstant]
  have hgamma_lt : Real.eulerMascheroniConstant < 1 :=
    Real.eulerMascheroniConstant_lt_two_thirds.trans (by norm_num)
  let term : ℕ → ℝ := fun k ↦ f ((k : ℝ) + 1) * (1 - 0) + ∫ t in ((k : ℝ) + 1)..((k : ℝ) + 2), f t
  have hterm_nonneg : ∀ k : ℕ, 0 ≤ term k := fun k ↦ by
    dsimp [term, f]; have h1 : (0 : ℝ) ≤ ((k : ℝ) + 1)⁻¹ * (1 - 0) := by positivity
    linarith [integral_inv_shifted_nonneg (k : ℝ) (by positivity)]
  have hterm0 : 1 ≤ term 0 := by
    dsimp [term, f]; simp only [Nat.cast_zero, zero_add, inv_one, sub_zero, mul_one]
    have h2 := integral_inv_shifted_nonneg 0 (by norm_num); rw [zero_add, zero_add] at h2; linarith
  rw [hlhs, zero_add]
  by_cases hs : Summable term
  · linarith [hterm0.trans (hs.le_tsum 0 fun k _ ↦ hterm_nonneg k)]
  · rw [tsum_eq_zero_of_not_summable hs]; linarith

/-- Counterexample to the lower-bound integral sign in `ref.tex:102`. -/
theorem erratum_integral_lower_sign_counterexample :
    let f : ℝ → ℝ := fun t ↦ t⁻¹
    (∫ t in (1 : ℝ)..2, contSum f 0 t 1) ≠
      0 - ∑' k : ℕ, ((∫ t in ((k : ℝ) + 1)..((k : ℝ) + 2), f t) + f ((k : ℝ) + 2) * (2 - 1)) := by
  intro f
  have h1_val : harmonicCont 1 = 1 := by simpa [harmonic] using harmonicCont_nat_eq_harmonic 1
  have hrefl : (∫ t in (1 : ℝ)..2, contSum f 0 t 1) = 1 - Real.eulerMascheroniConstant := by
    rw [show (fun t : ℝ ↦ contSum f 0 t 1) = fun t : ℝ ↦ -contSum f 0 (1 + 1) (t - 1) from
      funext fun t ↦ contSum_reflection f 0 t 1,
      intervalIntegral.integral_neg, intervalIntegral.integral_comp_sub_right]
    norm_num
    have hae : ∀ᵐ u : ℝ ∂volume, u ∈ Set.uIoc (0 : ℝ) 1 →
        contSum f 0 2 u = harmonicCont u - 1 := by
      rw [Set.uIoc_of_le zero_le_one]; refine Filter.Eventually.of_forall fun u hu ↦ ?_
      have hu_pos : 0 < u := hu.1
      have hdiff := (summable_harmonicCont_term (x := u) (fun k ↦ by positivity)).tsum_sub
        (summable_harmonicCont_term (x := 1) (fun k ↦ by positivity))
      rw [show (∑' k : ℕ, ((((k : ℝ) + 1)⁻¹ - ((k : ℝ) + u + 1)⁻¹) -
          (((k : ℝ) + 1)⁻¹ - ((k : ℝ) + 1 + 1)⁻¹))) =
          ∑' k : ℕ, (((k : ℝ) + 2)⁻¹ - ((k : ℝ) + u + 1)⁻¹) from
          tsum_congr fun k ↦ by ring] at hdiff
      have hH_u : (∑' k : ℕ, (((k : ℝ) + 1)⁻¹ - ((k : ℝ) + u + 1)⁻¹)) = harmonicCont u := by
        rw [harmonicCont_def, contSumOne_def, zero_mul, zero_add]
      have hH_1 : (∑' k : ℕ, (((k : ℝ) + 1)⁻¹ - ((k : ℝ) + 1 + 1)⁻¹)) = 1 := by
        have h := h1_val; rwa [harmonicCont_def, contSumOne_def, zero_mul, zero_add] at h
      rw [hH_u, hH_1] at hdiff; rw [contSum_def, zero_mul, zero_add]; dsimp [f]; linarith
    have hdig_cont : ContinuousOn Real.digamma (Set.Ioi 0) := by
      simpa [funext Real.polygamma_zero] using (Real.contDiffOn_polygamma_Ioi 0).continuousOn
    have hcont_H : ContinuousOn harmonicCont (Set.uIcc 0 1) :=
      ((hdig_cont.comp (continuous_id.add (continuous_const (y := (1 : ℝ)))).continuousOn
        fun u hu ↦ by rw [Set.uIcc_of_le zero_le_one] at hu; simp; linarith [hu.1]).add
        (continuousOn_const (c := Real.eulerMascheroniConstant))).congr fun u hu ↦ by
        rw [Set.uIcc_of_le zero_le_one] at hu; simp only [Function.comp_apply, Pi.add_apply]
        exact harmonicCont_eq_digamma_add_eulerMascheroni (by linarith [hu.1])
    rw [intervalIntegral.integral_congr_ae hae,
      intervalIntegral.integral_sub hcont_H.intervalIntegrable intervalIntegrable_const,
      integral_harmonicCont_zero_one, intervalIntegral.integral_const, smul_eq_mul]; ring
  have hlhs_pos : 0 < ∫ t in (1 : ℝ)..2, contSum f 0 t 1 := by
    linarith [Real.eulerMascheroniConstant_lt_two_thirds]
  have hrhs_nonpos :
      0 - ∑' k : ℕ, ((∫ t in ((k : ℝ) + 1)..((k : ℝ) + 2), f t) + f ((k : ℝ) + 2) * (2 - 1)) ≤
        0 := by
    have hnonneg :
        ∀ k : ℕ, 0 ≤ (∫ t in ((k : ℝ) + 1)..((k : ℝ) + 2), f t) + f ((k : ℝ) + 2) * (2 - 1) := by
      intro k; dsimp [f]; have h2 : (0 : ℝ) ≤ ((k : ℝ) + 2)⁻¹ * (2 - 1) := by positivity
      linarith [integral_inv_shifted_nonneg (k : ℝ) (by positivity)]
    linarith [tsum_nonneg (L := SummationFilter.unconditional ℕ) hnonneg]
  linarith

/-- Counterexample to the coefficient $-(m - 1)$ in `ref.tex:149` at $m = 3$, $x = 2$. -/
theorem erratum_genHarmonic_antidiff_coeff_counterexample :
    -((3 : ℝ) - 1) * genHarmonicCont (3 - 1) 2 ≠
      (∫ t in (0 : ℝ)..2, genHarmonicCont 3 t) - (riemannZeta 3).re * 2 := by
  have htrue := antidiffContSum_inv_pow_eq (m := 3) (by norm_num) (x := 2) (by norm_num)
  have h31_nat : 3 - 1 = 2 := rfl
  have h31_real : ((3 : ℕ) : ℝ) - 1 = 2 := by norm_num
  rw [h31_nat, h31_real, Nat.cast_ofNat] at htrue
  have hH2 : genHarmonicCont 2 2 = 5 / 4 := by
    rw [genHarmonicCont_def, contSumOne_def, zero_mul, zero_add]
    have hadd := ((hasSum_inv_sq_sub_add_one zero_lt_one).add
      (hasSum_inv_sq_sub_add_one (by norm_num : (0 : ℝ) < 2))).tsum_eq
    rw [show (∑' k : ℕ, ((((k : ℝ) + 1) ^ 2)⁻¹ - (((k : ℝ) + 2 + 1) ^ 2)⁻¹)) =
        ∑' k : ℕ, (((((k : ℝ) + 1) ^ 2)⁻¹ - (((k : ℝ) + 1 + 1) ^ 2)⁻¹) +
          ((((k : ℝ) + 2) ^ 2)⁻¹ - (((k : ℝ) + 2 + 1) ^ 2)⁻¹)) from
        tsum_congr fun k ↦ by ring_nf, hadd]; norm_num
  intro heq; have h2eq := heq.trans htrue.symm; rw [h31_nat, hH2] at h2eq; linarith

end Papers.arxiv_2402_03372
