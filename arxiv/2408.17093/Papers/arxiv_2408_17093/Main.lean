module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladan Jaguzović, "On Hollenbeck-Verbitsky
   conjecture for $4/3 < p < 2$ and reverse Riesz-type inequalities for $2<p<4$",
   arXiv:2408.17093, https://arxiv.org/abs/2408.17093. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2408_17093.Bridge
public import Papers.arxiv_2408_17093.DirectRieszSecondCase
public import Papers.arxiv_2408_17093.ReverseRieszSecondCase

import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Main Theorems and Remark 2 Counterexamples/Repairs for `arxiv:2408.17093`

Combines the analytic subharmonic-integration bridge (`Bridge`), the two-variable polar reductions
(`TwoVarReduction`), and the one-variable boundary analyses (`LemmaOneAndFirstCase`,
`DirectRieszSecondCase`, `ReverseRieszFirstCase`, `ReverseRieszSecondCase`) to establish all main
results of `arXiv:2408.17093`:

* `Papers.arxiv_2408_17093.hvPhi_counterexample_at_four_sec_sq`: Section 1 (`L123`) explicit
  failure of the two-variable inequality at `r = 1/2`, `t = π/2`, `p = 3/2`, `s = 4 = sec²(π/(2p))`.
* `Papers.arxiv_2408_17093.simplified_main_inequality_direct`,
  `Papers.arxiv_2408_17093.main_inequality_direct`: unconditional two-variable (`\Phi \ge 0`) and
  complex polar inequalities (`(1)` and `(2)`) for `4/3 < p < 2`.
* `direct_riesz_type_inequality`: **Theorem 1**, the sharp Hollenbeck–Verbitsky inequality for
  `4/3 < p < 2` and `0 < s ≤ p / (p - 1)`.
* `Papers.arxiv_2408_17093.simplified_main_inequality_reverse`,
  `Papers.arxiv_2408_17093.reverse_boundary_inequality`,
  `Papers.arxiv_2408_17093.main_inequality_reverse`: unconditional two-variable (`\Phi \le 0`),
  `t = 0` boundary, and complex polar inequalities for `2 < p < 4`.
* `reverse_riesz_type_inequality`: **Theorem 2**, the sharp reverse Riesz-type inequality for
  `2 < p < 4` and `s ≥ p / (p - 1)`.
* `Papers.arxiv_2408_17093.remark2_const_counterexample`,
  `Papers.arxiv_2408_17093.remark2_const_refutation`,
  `Papers.arxiv_2408_17093.reverse_riesz_powerMean_form`,
  `Papers.arxiv_2408_17093.remark2_monotonicity_counterexample`,
  `Papers.arxiv_2408_17093.remark2_monotonicity_refutation`,
  `Papers.arxiv_2408_17093.reverse_riesz_rhs_monotone`: explicit counterexamples refuting the two
  Remark 2 slips (`L571` `2 cos(π/p)` constant and `L573` "decreasing" monotonicity in `s`),
  together with the repaired power-mean inequality and monotonicity theorems.

## Source correspondence

Corresponds to
`Riesz-inequalities-and-reverse-Riesz-inequalities.tex`
(as retrieved, `arXiv:2408.17093`), Section 1 (L123–148), Section 2 (L150–167), and Section 3
(L566–579), under standard Lean axioms.

## Source notes

* In Remark 1 (L140), `\csc^2 \frac{\omega}{2p}` prints `\omega` for `\pi`.
* In Remark 2 (L571, L573), the constant `2 cos(π/p)` and the claim that the RHS is decreasing in
  `s` are repaired via `reverse_riesz_powerMean_form` (constant `2 cos(π/(2p))`) and
  `reverse_riesz_rhs_monotone` (nondecreasing in `s > 0`), with formal counterexamples in
  `remark2_const_counterexample` and `remark2_monotonicity_counterexample` (see
  `README.md#formalization-notes`).
-/

public section

noncomputable section

namespace Papers.arxiv_2408_17093

open Complex MeasureTheory

/-! ### Section 1 Counterexample (`s = 4 = sec²(π/(2p))`) and Direct Riesz Theorem 1 -/

/-- Section 1 (L123) counterexample showing `hvPhi (1/2) (π/2) (3/2) s < 0` at
`s = sec² (π / (2 * (3/2))) = 4`. -/
theorem hvPhi_counterexample_at_four_sec_sq :
    (Real.cos (Real.pi / (2 * (3 / 2 : ℝ))))⁻¹ ^ 2 = 4 ∧
      hvPhi (1 / 2) (Real.pi / 2) (3 / 2)
        ((Real.cos (Real.pi / (2 * (3 / 2 : ℝ))))⁻¹ ^ 2) < 0 := by
  have hsec : (Real.cos (Real.pi / (2 * (3 / 2 : ℝ))))⁻¹ ^ 2 = 4 := by
    rw [show Real.pi / (2 * (3 / 2 : ℝ)) = Real.pi / 3 by ring, Real.cos_pi_div_three]
    norm_num
  exact ⟨hsec, hsec ▸ hvPhi_counterexample_at_four⟩

/-- Equation `(2)`: `0 ≤ hvPhi r t p (rieszConjExp p)` for
`4 / 3 < p < 2`, `r ∈ [0, 1]`, and `t ∈ [-π, π]`. -/
theorem simplified_main_inequality_direct {p r t : ℝ} (hp1 : 4 / 3 < p) (hp2 : p < 2)
    (hr : r ∈ Set.Icc (0 : ℝ) 1) (ht : t ∈ Set.Icc (-Real.pi) Real.pi) :
    0 ≤ hvPhi r t p (rieszConjExp p) :=
  hvPhi_nonneg_of_hvF_nonneg hp1 hp2
    (fun _ hx ↦ hvF_nonneg_of_mem_Ioo ⟨hp1, hp2⟩ hx) r hr t ht

/-- Equation `(1)`: pointwise Hollenbeck–Verbitsky inequality for
`4 / 3 < p < 2` and `z, w ∈ ℂ`. -/
theorem main_inequality_direct {p : ℝ} (hp1 : 4 / 3 < p) (hp2 : p < 2) (z w : ℂ) :
    0 ≤ -(((‖z‖ ^ rieszConjExp p + ‖w‖ ^ rieszConjExp p) / 2) ^ (p / rieszConjExp p)) +
        ‖z + star w‖ ^ p / (2 ^ p * Real.cos (Real.pi / (2 * p)) ^ p) -
        Real.tan (Real.pi / (2 * p)) * Complex.powerAngleKernel (p / 2) (z * w) :=
  pointwise_direct_riesz_ineq hp1 hp2
    (fun _ hx ↦ hvF_nonneg_of_mem_Ioo ⟨hp1, hp2⟩ hx) z w

/-- **Theorem 1**: For `4 / 3 < p < 2` and
`0 < s ≤ p / (p - 1)`, for all `f ∈ L^p(𝕋)`,
`‖(|P₊ f|^s + |P₋ f|^s)^(1/s)‖_p ≤ C_{s,p} ‖f‖_p`, where
`C_{s,p} = rieszOptConst s p = 2^(1/s) / (2 cos (π / (2p)))`.

Note: `rieszPlus p _` and `rieszMinus p _` are definitionally equal to `AddCircle.rieszProjection`
and `AddCircle.coRieszProjection` on `Lp ℂ (ENNReal.ofReal p) (AddCircle.haarAddCircle (T := 1))`
via `rieszPlus_eq_rieszProjection` and `rieszMinus_eq_coRieszProjection`. -/
theorem direct_riesz_type_inequality {p s : ℝ} (hp1 : 4 / 3 < p) (hp2 : p < 2)
    (hs1 : 0 < s) (hs2 : s ≤ rieszConjExp p)
    (f : Lp ℂ (ENNReal.ofReal p) (AddCircle.haarAddCircle (T := 1))) :
    (eLpNorm (fun t ↦
        (‖rieszPlus p (lt_trans (by norm_num) hp1) f t‖ ^ s +
          ‖rieszMinus p (lt_trans (by norm_num) hp1) f t‖ ^ s) ^ (1 / s))
      (ENNReal.ofReal p) (AddCircle.haarAddCircle (T := 1))).toReal ≤
      rieszOptConst s p * ‖f‖ :=
  direct_riesz_of_hvF_nonneg hp1 hp2 hs1 hs2
    (fun _ hx ↦ hvF_nonneg_of_mem_Ioo ⟨hp1, hp2⟩ hx) f

/-! ### Reverse Riesz Inequalities and Theorem 2 -/

/-- Two-variable polar inequality `hvPhi r t p (rieszConjExp p) ≤ 0` for `2 < p < 4`,
`r ∈ [0, 1]`, and `t ∈ [-π, π]`. -/
theorem simplified_main_inequality_reverse {p r t : ℝ} (hp1 : 2 < p) (hp2 : p < 4)
    (hr : r ∈ Set.Icc (0 : ℝ) 1) (ht : t ∈ Set.Icc (-Real.pi) Real.pi) :
    hvPhi r t p (rieszConjExp p) ≤ 0 :=
  hvPhi_nonpos_of_hvF_nonpos hp1 hp2
    (fun _ hx ↦ hvF_nonpos_of_mem_Ioo ⟨hp1, hp2⟩ hx) r hr t ht

/-- Section 3 (`L576–578`) `t = 0` reverse boundary inequality:
`(1 + r)^p / (2^p cos^p(π / (2p))) - ((1 + r^s) / 2)^(p / s) - r^(p/2) tan(π / (2p)) ≤ 0`
for `2 < p < 4`, `s = rieszConjExp p`, and `r ∈ [0, 1]`. -/
theorem reverse_boundary_inequality {p r : ℝ} (hp1 : 2 < p) (hp2 : p < 4)
    (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    (1 + r) ^ p / (2 ^ p * Real.cos (Real.pi / (2 * p)) ^ p) -
        ((1 + r ^ rieszConjExp p) / 2) ^ (p / rieszConjExp p) -
        r ^ (p / 2) * Real.tan (Real.pi / (2 * p)) ≤ 0 := by
  have hs_ne : rieszConjExp p ≠ 0 := by
    linarith [rieszConjExp_mem_Ioo_four_thirds_two hp1 hp2]
  have hphi := hvPhi_zero_eq_rpow_mul_hvF (p := p) hr.1 hs_ne
  simp only [hvPhi_apply, Real.cos_zero, mul_one, zero_mul, zero_div] at hphi
  have hle : hvPhi r 0 p (rieszConjExp p) ≤ 0 := by
    rw [hvPhi_zero_eq_rpow_mul_hvF hr.1 hs_ne]
    exact mul_nonpos_of_nonneg_of_nonpos (Real.rpow_nonneg (by linarith [hr.1]) _)
      (hvF_nonpos_of_mem_Ioo ⟨hp1, hp2⟩ hr)
  simp only [hvPhi_apply, Real.cos_zero, mul_one, zero_mul, zero_div] at hle
  have hpow : (1 + r ^ 2 + 2 * r) ^ (p / 2) = (1 + r) ^ p := by
    rw [show 1 + r ^ 2 + 2 * r = (1 + r) ^ (2 : ℕ) by ring,
      ← Real.rpow_natCast (1 + r) 2, ← Real.rpow_mul (by linarith [hr.1])]
    congr 1; ring
  rw [hpow] at hle
  linarith

/-- Pointwise reverse Hollenbeck–Verbitsky inequality for `2 < p < 4` and `z, w ∈ ℂ`. -/
theorem main_inequality_reverse {p : ℝ} (hp1 : 2 < p) (hp2 : p < 4) (z w : ℂ) :
    ‖z + star w‖ ^ p / (2 ^ p * Real.cos (Real.pi / (2 * p)) ^ p) -
        ((‖z‖ ^ rieszConjExp p + ‖w‖ ^ rieszConjExp p) / 2) ^ (p / rieszConjExp p) -
        Real.tan (Real.pi / (2 * p)) * Complex.powerAngleKernel (p / 2) (z * w) ≤ 0 :=
  pointwise_reverse_riesz_ineq hp1 hp2
    (fun _ hx ↦ hvF_nonpos_of_mem_Ioo ⟨hp1, hp2⟩ hx) z w

/-- **Theorem 2**: For `2 < p < 4` and
`p / (p - 1) ≤ s`, for all `f ∈ L^p(𝕋)`,
`‖f‖_p ≤ 2^(1 - 1/s) cos(π / (2p)) ‖(|P₊ f|^s + |P₋ f|^s)^(1/s)‖_p`. -/
theorem reverse_riesz_type_inequality {p s : ℝ} (hp1 : 2 < p) (hp2 : p < 4)
    (hs : rieszConjExp p ≤ s)
    (f : Lp ℂ (ENNReal.ofReal p) (AddCircle.haarAddCircle (T := 1))) :
    ‖f‖ ≤
      reverseRieszOptConst s p *
        (eLpNorm (fun t ↦
            (‖rieszPlus p (lt_trans (by norm_num) hp1) f t‖ ^ s +
              ‖rieszMinus p (lt_trans (by norm_num) hp1) f t‖ ^ s) ^ (1 / s))
          (ENNReal.ofReal p) (AddCircle.haarAddCircle (T := 1))).toReal :=
  reverse_riesz_of_hvF_nonpos hp1 hp2 hs
    (fun _ hx ↦ hvF_nonpos_of_mem_Ioo ⟨hp1, hp2⟩ hx) f

/-! ### Remark 2 (`L571–573`): Counterexamples and Sharp Repairs -/

private lemma fourierLp_zero_norm {p : ℝ} (hp : 1 < p)
    (h1 : Fact (1 ≤ ENNReal.ofReal p)) :
    ‖fourierLp (T := 1) (ENNReal.ofReal p) 0‖ = 1 := by
  have hpE_ne0 : ENNReal.ofReal p ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr (by linarith)
  set f₀ : Lp ℂ (ENNReal.ofReal p) (AddCircle.haarAddCircle (T := 1)) :=
    fourierLp (T := 1) (ENNReal.ofReal p) 0
  have hae : (fun t ↦ ‖(f₀ : AddCircle (1 : ℝ) → ℂ) t‖) =ᵐ[AddCircle.haarAddCircle (T := 1)]
      fun _ ↦ (1 : ℝ) := by
    filter_upwards [coeFn_fourierLp (T := 1) (ENNReal.ofReal p) 0] with t ht
    rw [ht, fourier_apply, Circle.norm_coe]
  rw [Lp.norm_def, ← eLpNorm_norm _ (Lp.aestronglyMeasurable f₀), eLpNorm_congr_ae hae,
    eLpNorm_const (1 : ℝ) hpE_ne0 (IsProbabilityMeasure.ne_zero _)]
  simp [measure_univ]

private lemma fourierLp_zero_powerMean_eLpNorm {p s : ℝ} (hp : 1 < p) (hs : 0 < s)
    (h1 : Fact (1 ≤ ENNReal.ofReal p)) :
    (eLpNorm (fun t ↦
        powerMeanTwo s
          ‖rieszPlus p hp (fourierLp (T := 1) (ENNReal.ofReal p) 0) t‖
          ‖rieszMinus p hp (fourierLp (T := 1) (ENNReal.ofReal p) 0) t‖)
      (ENNReal.ofReal p) (AddCircle.haarAddCircle (T := 1))).toReal = (2 : ℝ) ^ (-(1 / s)) := by
  have hpE_ne0 : ENNReal.ofReal p ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr (by linarith)
  set f₀ : Lp ℂ (ENNReal.ofReal p) (AddCircle.haarAddCircle (T := 1)) :=
    fourierLp (T := 1) (ENNReal.ofReal p) 0
  have hP : rieszPlus p hp f₀ = f₀ := by simp [f₀]
  have hM : rieszMinus p hp f₀ = 0 := by simp [f₀]
  have hae :
      (fun t ↦ powerMeanTwo s ‖rieszPlus p hp f₀ t‖ ‖rieszMinus p hp f₀ t‖)
        =ᵐ[AddCircle.haarAddCircle (T := 1)]
      fun _ ↦ (2 : ℝ) ^ (-(1 / s)) := by
    have hP_ae : (rieszPlus p hp f₀ : AddCircle (1 : ℝ) → ℂ) =ᵐ[AddCircle.haarAddCircle (T := 1)]
        fourier (T := (1 : ℝ)) 0 := by
      rw [hP]; exact coeFn_fourierLp (T := 1) (ENNReal.ofReal p) 0
    have hM_ae : (rieszMinus p hp f₀ : AddCircle (1 : ℝ) → ℂ) =ᵐ[AddCircle.haarAddCircle (T := 1)]
        0 := by
      rw [hM]; exact Lp.coeFn_zero ℂ (ENNReal.ofReal p) (AddCircle.haarAddCircle (T := 1))
    filter_upwards [hP_ae, hM_ae] with t htP htM
    rw [htP, htM, Pi.zero_apply, norm_zero, fourier_apply, Circle.norm_coe]
    simp only [powerMeanTwo_apply, abs_one, abs_zero, Real.one_rpow, Real.zero_rpow hs.ne',
      add_zero, one_div, Real.inv_rpow zero_le_two, Real.rpow_neg zero_le_two]
  rw [eLpNorm_congr_ae hae,
    eLpNorm_const ((2 : ℝ) ^ (-(1 / s))) hpE_ne0 (IsProbabilityMeasure.ne_zero _)]
  simp [measure_univ, Real.eNorm_eq_ofReal_abs, abs_of_nonneg (Real.rpow_nonneg zero_le_two _),
    ENNReal.toReal_ofReal (Real.rpow_nonneg zero_le_two _)]

/-- Explicit counterexample to the literal Remark 2 (`L571`) constant `2 cos (π / p)`:
for `p = 3 ∈ (2, 4)`, `s = 3 / 2 = rieszConjExp 3`, and the constant unit function
`f₀ = fourierLp (T := 1) (ENNReal.ofReal 3) 0`,
`2 * cos (π / 3) * ‖powerMeanTwo (3/2) |P₊ f₀| |P₋ f₀|‖_3 < ‖f₀‖_3`. -/
theorem remark2_const_counterexample :
    ∃ p ∈ Set.Ioo (2 : ℝ) 4, ∃ s : ℝ, rieszConjExp p ≤ s ∧
      ∃ hp : 1 < p, ∃ f : Lp ℂ (ENNReal.ofReal p) (AddCircle.haarAddCircle (T := 1)),
        2 * Real.cos (Real.pi / p) *
          (eLpNorm (fun t ↦ powerMeanTwo s ‖rieszPlus p hp f t‖ ‖rieszMinus p hp f t‖)
            (ENNReal.ofReal p) (AddCircle.haarAddCircle (T := 1))).toReal < ‖f‖ := by
  have hp_mem : (3 : ℝ) ∈ Set.Ioo (2 : ℝ) 4 := by norm_num
  have hp1 : (1 : ℝ) < 3 := by norm_num
  have h1 : Fact (1 ≤ ENNReal.ofReal 3) :=
    ⟨by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp1.le⟩
  have hs_eq : rieszConjExp 3 ≤ (3 / 2 : ℝ) := by simp [rieszConjExp_apply]; norm_num
  refine ⟨3, hp_mem, 3 / 2, hs_eq, hp1, fourierLp (T := 1) (ENNReal.ofReal 3) 0, ?_⟩
  rw [fourierLp_zero_norm hp1 h1, fourierLp_zero_powerMean_eLpNorm hp1 (by norm_num) h1]
  rw [Real.cos_pi_div_three, show 2 * (1 / 2 : ℝ) = 1 by norm_num, one_mul]
  exact Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by norm_num)

/-- Refutation of the universal literal Remark 2 (`L571`) inequality with constant
`2 * Real.cos (Real.pi / p)`. -/
theorem remark2_const_refutation :
    ¬ ∀ p ∈ Set.Ioo (2 : ℝ) 4, ∀ s : ℝ, rieszConjExp p ≤ s →
      ∀ (hp : 1 < p) (f : Lp ℂ (ENNReal.ofReal p) (AddCircle.haarAddCircle (T := 1))),
        ‖f‖ ≤ 2 * Real.cos (Real.pi / p) *
          (eLpNorm (fun t ↦ powerMeanTwo s ‖rieszPlus p hp f t‖ ‖rieszMinus p hp f t‖)
            (ENNReal.ofReal p) (AddCircle.haarAddCircle (T := 1))).toReal := by
  intro hall
  obtain ⟨p, hp_mem, s, hs, hp1, f, hlt⟩ := remark2_const_counterexample
  exact not_le_of_gt hlt (hall p hp_mem s hs hp1 f)

/-- Repaired Remark 2 (`L571`) inequality in power-mean form with sharp constant
`2 * Real.cos (Real.pi / (2 * p))` for `2 < p < 4` and `rieszConjExp p ≤ s`. -/
theorem reverse_riesz_powerMean_form {p s : ℝ} (hp1 : 2 < p) (hp2 : p < 4)
    (hs : rieszConjExp p ≤ s)
    (f : Lp ℂ (ENNReal.ofReal p) (AddCircle.haarAddCircle (T := 1))) :
    ‖f‖ ≤
      2 * Real.cos (Real.pi / (2 * p)) *
        (eLpNorm (fun t ↦
            powerMeanTwo s ‖rieszPlus p (lt_trans (by norm_num) hp1) f t‖
              ‖rieszMinus p (lt_trans (by norm_num) hp1) f t‖)
          (ENNReal.ofReal p) (AddCircle.haarAddCircle (T := 1))).toReal :=
  reverse_riesz_powerMean_of_hvF_nonpos hp1 hp2 hs
    (fun _ hx ↦ hvF_nonpos_of_mem_Ioo ⟨hp1, hp2⟩ hx) f

/-- Explicit counterexample to the literal Remark 2 (`L573`) claim that the RHS is decreasing
with respect to `s`: for `p = 3 ∈ (2, 4)`, `s₁ = 3/2 < s₂ = 2`, and the constant unit function
`f₀ = fourierLp (T := 1) (ENNReal.ofReal 3) 0`, both the literal (`2 cos(π/p)`) and repaired
(`2 cos(π/(2p))`) power-mean RHS expressions are strictly smaller at `s₁` than at `s₂`. -/
theorem remark2_monotonicity_counterexample :
    ∃ p ∈ Set.Ioo (2 : ℝ) 4, ∃ s₁ s₂ : ℝ, rieszConjExp p ≤ s₁ ∧ s₁ < s₂ ∧
      ∃ hp : 1 < p, ∃ f : Lp ℂ (ENNReal.ofReal p) (AddCircle.haarAddCircle (T := 1)),
        (2 * Real.cos (Real.pi / p) *
          (eLpNorm (fun t ↦ powerMeanTwo s₁ ‖rieszPlus p hp f t‖ ‖rieszMinus p hp f t‖)
            (ENNReal.ofReal p) (AddCircle.haarAddCircle (T := 1))).toReal <
         2 * Real.cos (Real.pi / p) *
          (eLpNorm (fun t ↦ powerMeanTwo s₂ ‖rieszPlus p hp f t‖ ‖rieszMinus p hp f t‖)
            (ENNReal.ofReal p) (AddCircle.haarAddCircle (T := 1))).toReal) ∧
        (2 * Real.cos (Real.pi / (2 * p)) *
          (eLpNorm (fun t ↦ powerMeanTwo s₁ ‖rieszPlus p hp f t‖ ‖rieszMinus p hp f t‖)
            (ENNReal.ofReal p) (AddCircle.haarAddCircle (T := 1))).toReal <
         2 * Real.cos (Real.pi / (2 * p)) *
          (eLpNorm (fun t ↦ powerMeanTwo s₂ ‖rieszPlus p hp f t‖ ‖rieszMinus p hp f t‖)
            (ENNReal.ofReal p) (AddCircle.haarAddCircle (T := 1))).toReal) := by
  have hp_mem : (3 : ℝ) ∈ Set.Ioo (2 : ℝ) 4 := by norm_num
  have hp1 : (1 : ℝ) < 3 := by norm_num
  have h1 : Fact (1 ≤ ENNReal.ofReal 3) :=
    ⟨by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp1.le⟩
  have hs_eq : rieszConjExp 3 ≤ (3 / 2 : ℝ) := by simp [rieszConjExp_apply]; norm_num
  refine ⟨3, hp_mem, 3 / 2, 2, hs_eq, by norm_num, hp1,
    fourierLp (T := 1) (ENNReal.ofReal 3) 0, ?_⟩
  rw [fourierLp_zero_powerMean_eLpNorm hp1 (by norm_num) h1,
    fourierLp_zero_powerMean_eLpNorm hp1 (by norm_num) h1]
  have hrpow_lt : (2 : ℝ) ^ (-(1 / (3 / 2 : ℝ))) < (2 : ℝ) ^ (-(1 / (2 : ℝ))) :=
    Real.rpow_lt_rpow_of_exponent_lt one_lt_two (by norm_num)
  have hcos1_pos : 0 < 2 * Real.cos (Real.pi / 3) := by rw [Real.cos_pi_div_three]; norm_num
  have hcos2_pos : 0 < 2 * Real.cos (Real.pi / (2 * 3)) :=
    mul_pos zero_lt_two (cos_pi_div_two_mul_pos hp1)
  exact ⟨mul_lt_mul_of_pos_left hrpow_lt hcos1_pos, mul_lt_mul_of_pos_left hrpow_lt hcos2_pos⟩

/-- Refutation of the Remark 2 (`L573`) statement that the RHS is decreasing (antitone) in `s`. -/
theorem remark2_monotonicity_refutation :
    ¬ ∀ p ∈ Set.Ioo (2 : ℝ) 4, ∀ s₁ s₂ : ℝ, rieszConjExp p ≤ s₁ → s₁ ≤ s₂ →
      ∀ (hp : 1 < p) (f : Lp ℂ (ENNReal.ofReal p) (AddCircle.haarAddCircle (T := 1))),
        2 * Real.cos (Real.pi / (2 * p)) *
          (eLpNorm (fun t ↦ powerMeanTwo s₂ ‖rieszPlus p hp f t‖ ‖rieszMinus p hp f t‖)
            (ENNReal.ofReal p) (AddCircle.haarAddCircle (T := 1))).toReal ≤
        2 * Real.cos (Real.pi / (2 * p)) *
          (eLpNorm (fun t ↦ powerMeanTwo s₁ ‖rieszPlus p hp f t‖ ‖rieszMinus p hp f t‖)
            (ENNReal.ofReal p) (AddCircle.haarAddCircle (T := 1))).toReal := by
  intro hdec
  obtain ⟨p, hp_mem, s₁, s₂, hs₁, hs₁₂, hp1, f, _, hlt⟩ := remark2_monotonicity_counterexample
  exact not_le_of_gt hlt (hdec p hp_mem s₁ s₂ hs₁ hs₁₂.le hp1 f)

/-- Repaired Remark 2 (`L573`) monotonicity: for `2 < p` and `0 < s₁ ≤ s₂`, both the
power-mean RHS and the `reverseRieszOptConst s p` RHS are nondecreasing in `s`, so the bound for
all `s ≥ rieszConjExp p` reduces to the case `s = rieszConjExp p`. -/
theorem reverse_riesz_rhs_monotone {p s₁ s₂ : ℝ} (hp1 : 2 < p)
    (hs1 : 0 < s₁) (hs12 : s₁ ≤ s₂)
    (f : Lp ℂ (ENNReal.ofReal p) (AddCircle.haarAddCircle (T := 1))) :
    2 * Real.cos (Real.pi / (2 * p)) *
        (eLpNorm (fun t ↦
            powerMeanTwo s₁ ‖rieszPlus p (lt_trans (by norm_num) hp1) f t‖
              ‖rieszMinus p (lt_trans (by norm_num) hp1) f t‖)
          (ENNReal.ofReal p) (AddCircle.haarAddCircle (T := 1))).toReal ≤
      2 * Real.cos (Real.pi / (2 * p)) *
        (eLpNorm (fun t ↦
            powerMeanTwo s₂ ‖rieszPlus p (lt_trans (by norm_num) hp1) f t‖
              ‖rieszMinus p (lt_trans (by norm_num) hp1) f t‖)
          (ENNReal.ofReal p) (AddCircle.haarAddCircle (T := 1))).toReal := by
  have hp : 1 < p := lt_trans (by norm_num) hp1
  have hs2 : 0 < s₂ := lt_of_lt_of_le hs1 hs12
  have hmono_eLp :
      eLpNorm (fun t ↦ powerMeanTwo s₁ ‖rieszPlus p hp f t‖ ‖rieszMinus p hp f t‖)
        (ENNReal.ofReal p) (AddCircle.haarAddCircle (T := 1)) ≤
      eLpNorm (fun t ↦ powerMeanTwo s₂ ‖rieszPlus p hp f t‖ ‖rieszMinus p hp f t‖)
        (ENNReal.ofReal p) (AddCircle.haarAddCircle (T := 1)) := by
    refine eLpNorm_mono_real (memLp_powerMeanTwo_riesz hp hs1 f).aestronglyMeasurable fun t ↦ ?_
    rw [Real.norm_of_nonneg (powerMeanTwo_nonneg s₁ _ _)]
    exact powerMeanTwo_mono hs1 hs12 _ _
  have hmono := ENNReal.toReal_mono (memLp_powerMeanTwo_riesz hp hs2 f).eLpNorm_lt_top.ne hmono_eLp
  exact mul_le_mul_of_nonneg_left hmono (mul_pos zero_lt_two (cos_pi_div_two_mul_pos hp)).le

end Papers.arxiv_2408_17093

end
