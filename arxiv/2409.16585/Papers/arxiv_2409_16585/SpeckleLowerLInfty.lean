module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Reihaneh Malekian, Hao Xing, Arian Maleki,
   "Is Speckle Noise More Challenging to Mitigate Than Additive Noise?", arXiv:2409.16585,
   https://arxiv.org/abs/2409.16585, DOI: https://doi.org/10.1109/tit.2025.3578430. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_16585.BumpAndHypotheses
public import Papers.arxiv_2409_16585.SpeckleUpperLInfty

import PaperLib.Probability.GaussianTail.WeightedChiSquared
import PaperLib.Statistics.HighDimensional.LikelihoodFano
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Speckle Minimax $L^\infty$ Lower Bound and $\Theta$ Rate

Establishes the minimax $L^\infty([0, 1])$ lower bound and sharp two-sided $\Theta$ rate for the
speckle regression model `Y_i = f(i / n) ξ_i + τ_i` (`ξ_i ~ N(0, 1)`, `τ_i ~ N(0, σ^2)`) over the
bounded `β`-Hölder class `boundedHolderClass h_low β L` (`0 < h_low < 1`, `0 < β`, `0 < L`) under
standard Lean axioms:

1. Bandwidth scale `speckleDeltaLInf` (`\label{choice of delta for infinity norm}`, `L1121`) and
   quantitative logarithmic, Riemann-sum (`r = 2, 3, 4`), and Gaussian moment estimates.
2. Non-i.i.d. Berry–Esseen and weighted chi-squared concentration for single-bump hypotheses
   `singleBumpHypothesis`, proving the likelihood-ratio lower-tail lemma
   `likelihoodRatio_speckle_linf_prob_gt` (`\label{lem:likelihoodratio2}`, `L1145–1335`).
3. Tsybakov likelihood-ratio Fano reduction via `coreAvgVec` (`L1153–1167`), yielding the
   non-asymptotic polynomial-noise lower bound `speckleMinimaxRiskLInf_ge_of_rpow_bound` as well
   as `speckleMinimaxRiskLInf_lower_of_isBigO` and `speckleMinimaxRiskLInf_lower_of_isLittleO`.
4. Combined two-sided minimax rate theorems `speckleMinimaxRiskLInf_bounds` and
   `speckleMinimaxRiskLInf_isTheta` (`\label{l_infty}`, `L294–300`, generalizing `η ∈ (0, 1)` to
   all `0 < η`), paired with `speckleMinimaxRiskLInf_nonvacuity_witness`.

## Main declarations

* `Papers.arxiv_2409_16585.speckleDeltaLInf`
* `Papers.arxiv_2409_16585.likelihoodRatio_speckle_linf_prob_gt`
* `Papers.arxiv_2409_16585.speckleMinimaxRiskLInf_ge_of_rpow_bound`
* `Papers.arxiv_2409_16585.speckleMinimaxRiskLInf_lower_of_isBigO`
* `Papers.arxiv_2409_16585.speckleMinimaxRiskLInf_lower_of_isLittleO`
* `Papers.arxiv_2409_16585.speckleMinimaxRiskLInf_bounds`
* `Papers.arxiv_2409_16585.speckleMinimaxRiskLInf_isTheta`
* `Papers.arxiv_2409_16585.speckleMinimaxRiskLInf_nonvacuity_witness`

## Source correspondence

Corresponds to `arXiv:2409.16585` (`ex_article_ReviewPhase2.tex`,
`\label{l_infty}` at `L294–300` and `\label{choice of delta for infinity norm}`,
`\label{lem:likelihoodratio2}` at `L1109–1335`, with `0 < h_low < 1` enforcing the standing
non-degeneracy repair).
-/

public section

noncomputable section

open Asymptotics Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2409_16585

/-! ### 1. Bandwidth Scale `speckleDeltaLInf`, Logarithmic Bounds, and Gaussian Moments -/

section BandwidthAndElementary

/-- Bandwidth parameter `((log (n / (1 + σ^2)^2)) / (n / (1 + σ^2)^2))^(1 / (2β + 1))` for the
single-bump `L^\infty` hypothesis family. -/
def speckleDeltaLInf (n : ℕ) (σ β : ℝ) : ℝ :=
  (Real.log ((n : ℝ) / (1 + σ ^ 2) ^ 2) / ((n : ℝ) / (1 + σ ^ 2) ^ 2)) ^ (1 / (2 * β + 1))

/-- Definitional unfolding of `speckleDeltaLInf`. -/
theorem speckleDeltaLInf_def (n : ℕ) (σ β : ℝ) :
    speckleDeltaLInf n σ β =
      (Real.log ((n : ℝ) / (1 + σ ^ 2) ^ 2) / ((n : ℝ) / (1 + σ ^ 2) ^ 2)) ^
        (1 / (2 * β + 1)) := by
  rfl

/-- Pointwise evaluation of `speckleDeltaLInf`. -/
@[simp, grind =]
theorem speckleDeltaLInf_apply (n : ℕ) (σ β : ℝ) :
    speckleDeltaLInf n σ β =
      (Real.log ((n : ℝ) / (1 + σ ^ 2) ^ 2) / ((n : ℝ) / (1 + σ ^ 2) ^ 2)) ^
        (1 / (2 * β + 1)) := by
  rfl

/-- Strict positivity of `speckleDeltaLInf n σ β` whenever `(1 + σ ^ 2) ^ 2 < n`. -/
theorem speckleDeltaLInf_pos {n : ℕ} {σ : ℝ} (hR : (1 + σ ^ 2) ^ 2 < (n : ℝ)) (β : ℝ) :
    0 < speckleDeltaLInf n σ β := by
  have hden : 0 < (1 + σ ^ 2) ^ 2 := by positivity
  have h1 : 1 < (n : ℝ) / (1 + σ ^ 2) ^ 2 := (one_lt_div hden).mpr hR
  rw [speckleDeltaLInf_apply]
  exact Real.rpow_pos_of_pos (div_pos (Real.log_pos h1) (zero_lt_one.trans h1)) _

/-- Power identity `speckleDeltaLInf n σ β ^ (2 * β + 1) = log R / R` for `0 < β` and
`R = n / (1 + σ ^ 2) ^ 2 > 1`. -/
theorem speckleDeltaLInf_rpow {n : ℕ} {σ β : ℝ} (hβ : 0 < β)
    (hR : (1 + σ ^ 2) ^ 2 < (n : ℝ)) :
    speckleDeltaLInf n σ β ^ (2 * β + 1) =
      Real.log ((n : ℝ) / (1 + σ ^ 2) ^ 2) / ((n : ℝ) / (1 + σ ^ 2) ^ 2) := by
  have hden : 0 < (1 + σ ^ 2) ^ 2 := by positivity
  have h1 : 1 < (n : ℝ) / (1 + σ ^ 2) ^ 2 := (one_lt_div hden).mpr hR
  have hbase : 0 < Real.log ((n : ℝ) / (1 + σ ^ 2) ^ 2) / ((n : ℝ) / (1 + σ ^ 2) ^ 2) :=
    div_pos (Real.log_pos h1) (zero_lt_one.trans h1)
  rw [speckleDeltaLInf_apply, ← Real.rpow_mul hbase.le,
    one_div_mul_cancel (by linarith : 2 * β + 1 ≠ 0), Real.rpow_one]

private lemma speckleDeltaLInf_mul_rpow_eq_log {n : ℕ} {σ β : ℝ} (hβ : 0 < β)
    (hR : (1 + σ ^ 2) ^ 2 < (n : ℝ)) :
    (n : ℝ) * speckleDeltaLInf n σ β ^ (2 * β + 1) / (1 + σ ^ 2) ^ 2 =
      Real.log ((n : ℝ) / (1 + σ ^ 2) ^ 2) := by
  have hden : 0 < (1 + σ ^ 2) ^ 2 := by positivity
  have hR_pos : 0 < (n : ℝ) / (1 + σ ^ 2) ^ 2 := div_pos (hden.trans hR) hden
  rw [speckleDeltaLInf_rpow hβ hR]
  calc (n : ℝ) * (Real.log ((n : ℝ) / (1 + σ ^ 2) ^ 2) / ((n : ℝ) / (1 + σ ^ 2) ^ 2)) /
          (1 + σ ^ 2) ^ 2
      = ((n : ℝ) / (1 + σ ^ 2) ^ 2) *
          (Real.log ((n : ℝ) / (1 + σ ^ 2) ^ 2) / ((n : ℝ) / (1 + σ ^ 2) ^ 2)) := by ring
    _ = Real.log ((n : ℝ) / (1 + σ ^ 2) ^ 2) := mul_div_cancel₀ _ hR_pos.ne'

private lemma inv_one_sub_sub_one_ge {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1) :
    s + s ^ 2 ≤ 1 / (1 - s) - 1 := by
  rw [le_sub_iff_add_le, le_div_iff₀ (sub_pos.mpr hs1)]; nlinarith [sq_nonneg s]

private lemma neg_sub_two_sq_le_log_one_sub {s : ℝ} (hs1 : s ≤ 1 / 2) :
    -s - 2 * s ^ 2 ≤ Real.log (1 - s) := by
  have h1 : 0 < 1 - s := by linarith
  have hexp : 1 / (1 - s) ≤ Real.exp (s + 2 * s ^ 2) :=
    ((div_le_iff₀ h1).mpr (by nlinarith : (1 : ℝ) ≤ (1 + s + 2 * s ^ 2) * (1 - s))).trans
      (by linarith [Real.add_one_le_exp (s + 2 * s ^ 2)])
  have hrec : Real.exp (-(s + 2 * s ^ 2)) ≤ 1 - s := by
    rw [Real.exp_neg]
    exact (inv_anti₀ (div_pos one_pos h1) hexp).trans_eq (by simp)
  simpa only [neg_add, ← sub_eq_add_neg] using (Real.le_log_iff_exp_le h1).mpr hrec

private lemma log_le_two_mul_sqrt {u : ℝ} (hu : 0 < u) : Real.log u ≤ 2 * Real.sqrt u := by
  have hrt : 0 < Real.sqrt u := Real.sqrt_pos.mpr hu
  have hsq : Real.log u = 2 * Real.log (Real.sqrt u) := by
    conv_lhs => rw [← Real.sq_sqrt hu.le, Real.log_pow, Nat.cast_ofNat]
  linarith [Real.log_le_sub_one_of_pos hrt]

private lemma log_le_div_four_of_ge_sixty_four {u : ℝ} (hu : 64 ≤ u) : Real.log u ≤ u / 4 := by
  have hu_pos : 0 < u := by linarith
  have h8 : 8 ≤ Real.sqrt u := by
    rw [Real.le_sqrt (by norm_num) hu_pos.le]; linarith
  have hmul : 8 * Real.sqrt u ≤ u := by
    calc 8 * Real.sqrt u ≤ Real.sqrt u * Real.sqrt u :=
          mul_le_mul_of_nonneg_right h8 (Real.sqrt_nonneg u)
      _ = u := Real.mul_self_sqrt hu_pos.le
  linarith [log_le_two_mul_sqrt hu_pos]

private lemma rpow_le_n_mul_speckleDeltaLInf {n : ℕ} {σ β : ℝ} (hβ : 0 < β)
    (hRe : Real.exp 1 ≤ (n : ℝ) / (1 + σ ^ 2) ^ 2) :
    ((n : ℝ) / (1 + σ ^ 2) ^ 2) ^ (2 * β / (2 * β + 1)) ≤ (n : ℝ) * speckleDeltaLInf n σ β := by
  set R := (n : ℝ) / (1 + σ ^ 2) ^ 2
  have hR1 : 1 < R :=
    (by linarith [Real.add_one_lt_exp one_ne_zero] : 1 < Real.exp 1).trans_le hRe
  have hR_pos : 0 < R := zero_lt_one.trans hR1
  have hlog1 : 1 ≤ Real.log R := (Real.le_log_iff_exp_le hR_pos).mpr hRe
  have hR_le_n : R ≤ (n : ℝ) := div_le_self (Nat.cast_nonneg n) (by nlinarith [sq_nonneg σ])
  have hrpow : R ^ (-1 / (2 * β + 1)) ≤ speckleDeltaLInf n σ β := by
    rw [speckleDeltaLInf_apply, show (-1 / (2 * β + 1) : ℝ) = -(1 / (2 * β + 1)) by ring,
      Real.rpow_neg hR_pos.le, ← Real.inv_rpow hR_pos.le, one_div]
    exact Real.rpow_le_rpow (inv_nonneg.mpr hR_pos.le)
      (by rw [← one_div]; exact div_le_div_of_nonneg_right hlog1 hR_pos.le) (by positivity)
  have hexp : (1 : ℝ) + (-1 / (2 * β + 1)) = 2 * β / (2 * β + 1) := by
    field_simp [(by linarith : 2 * β + 1 ≠ 0)]; ring
  calc R ^ (2 * β / (2 * β + 1))
      = R * R ^ (-1 / (2 * β + 1)) := by
          nth_rw 2 [← Real.rpow_one R]; rw [← Real.rpow_add hR_pos, hexp]
    _ ≤ (n : ℝ) * speckleDeltaLInf n σ β :=
          mul_le_mul hR_le_n hrpow (Real.rpow_nonneg hR_pos.le _) (Nat.cast_nonneg n)

private lemma inv_two_mul_le_floor_inv {δ : ℝ} (hδ : 0 < δ) (hδ_half : δ ≤ 1 / 2) :
    1 / (2 * δ) ≤ (Nat.floor δ⁻¹ : ℝ) := by
  have hlt : δ⁻¹ < (Nat.floor δ⁻¹ : ℝ) + 1 := Nat.lt_floor_add_one δ⁻¹
  have hinv2 : 2 ≤ δ⁻¹ := (le_inv_comm₀ zero_lt_two hδ).mpr (by linarith)
  rw [one_div, mul_inv]; linarith

private lemma log_floor_inv_speckleDeltaLInf_ge {n : ℕ} {σ β : ℝ} (hβ : 0 < β)
    (hRe : Real.exp 1 ≤ (n : ℝ) / (1 + σ ^ 2) ^ 2)
    (hlogR64 : 64 ≤ Real.log ((n : ℝ) / (1 + σ ^ 2) ^ 2))
    (hlogR2 : 4 * (2 * β + 1) * Real.log 2 ≤ Real.log ((n : ℝ) / (1 + σ ^ 2) ^ 2))
    (hδ_half : speckleDeltaLInf n σ β ≤ 1 / 2) :
    Real.log ((n : ℝ) / (1 + σ ^ 2) ^ 2) / (2 * (2 * β + 1)) ≤
      Real.log (Nat.floor (speckleDeltaLInf n σ β)⁻¹ : ℝ) := by
  set R := (n : ℝ) / (1 + σ ^ 2) ^ 2
  set L_R := Real.log R
  set δ := speckleDeltaLInf n σ β
  have hden : 0 < (1 + σ ^ 2) ^ 2 := by positivity
  have hR1 : 1 < R :=
    (by linarith [Real.add_one_lt_exp one_ne_zero] : 1 < Real.exp 1).trans_le hRe
  have hR_pos : 0 < R := zero_lt_one.trans hR1
  have hR_lt_n : (1 + σ ^ 2) ^ 2 < (n : ℝ) := (one_lt_div hden).mp hR1
  have hδ_pos : 0 < δ := speckleDeltaLInf_pos hR_lt_n β
  have hLR_pos : 0 < L_R := by linarith
  have hm_lo : 1 / (2 * δ) ≤ (Nat.floor δ⁻¹ : ℝ) := inv_two_mul_le_floor_inv hδ_pos hδ_half
  have hlog_m : -Real.log 2 - Real.log δ ≤ Real.log (Nat.floor δ⁻¹ : ℝ) := by
    have h1 := Real.log_le_log (by positivity) hm_lo
    rwa [one_div, Real.log_inv, Real.log_mul two_ne_zero hδ_pos.ne', neg_add, ← sub_eq_add_neg]
      at h1
  have hlog_δ : -Real.log δ = (L_R - Real.log L_R) / (2 * β + 1) := by
    dsimp [δ]; rw [speckleDeltaLInf_apply, Real.log_rpow (div_pos hLR_pos hR_pos),
      Real.log_div hLR_pos.ne' hR_pos.ne']
    change -(1 / (2 * β + 1) * (Real.log L_R - L_R)) = _; ring
  have hll : Real.log L_R ≤ L_R / 4 := log_le_div_four_of_ge_sixty_four hlogR64
  have h2b : 0 < 2 * β + 1 := by linarith
  have hlog2_le : Real.log 2 ≤ L_R / (4 * (2 * β + 1)) :=
    (le_div_iff₀' (by positivity)).mpr hlogR2
  have hneg_δ : 3 * L_R / (4 * (2 * β + 1)) ≤ -Real.log δ := by
    rw [hlog_δ, le_div_iff₀ h2b]
    calc 3 * L_R / (4 * (2 * β + 1)) * (2 * β + 1) = 3 * L_R / 4 := by field_simp [h2b.ne']
      _ ≤ L_R - Real.log L_R := by linarith
  linarith [show 3 * L_R / (4 * (2 * β + 1)) - L_R / (4 * (2 * β + 1)) =
      L_R / (2 * (2 * β + 1)) by field_simp [h2b.ne']; ring]

private lemma integrable_pow_gaussianReal (k : ℕ) :
    Integrable (fun z : ℝ ↦ z ^ k) (gaussianReal 0 1) :=
  ((memLp_id_gaussianReal (μ := 0) (v := 1) (k : ℝ≥0)).integrable_norm_pow').mono'
    (by fun_prop) (ae_of_all _ fun z ↦ by simp [Real.norm_eq_abs])

private lemma integral_sq_sub_one_gaussianReal :
    ∫ z : ℝ, (z ^ 2 - 1) ∂gaussianReal 0 1 = 0 := by
  rw [integral_sub (integrable_pow_gaussianReal 2) (integrable_const 1),
    TauCeti.Probability.integral_sq_gaussianReal, NNReal.coe_one, zero_pow two_ne_zero, add_zero,
    integral_const, probReal_univ, one_smul, sub_self]

private lemma integral_sq_sub_one_sq_gaussianReal :
    ∫ z : ℝ, (z ^ 2 - 1) ^ 2 ∂gaussianReal 0 1 = 2 := by
  have h4 : ∫ z : ℝ, z ^ 4 ∂gaussianReal 0 1 = 3 := by
    simpa [Nat.doubleFactorial] using
      TauCeti.Probability.integral_sub_pow_two_mul_gaussianReal 0 1 2
  have h2 : ∫ z : ℝ, z ^ 2 ∂gaussianReal 0 1 = 1 := by
    simpa using TauCeti.Probability.integral_sq_gaussianReal 0 1
  have h42 := (integrable_pow_gaussianReal 4).sub ((integrable_pow_gaussianReal 2).const_mul 2)
  rw [show (fun z : ℝ ↦ (z ^ 2 - 1) ^ 2) = fun z ↦ (z ^ 4 - 2 * z ^ 2) + 1 by ext z; ring,
    integral_add (f := fun z ↦ z ^ 4 - 2 * z ^ 2) (g := fun _ ↦ 1) h42 (integrable_const 1),
    integral_sub (f := fun z ↦ z ^ 4) (g := fun z ↦ 2 * z ^ 2) (integrable_pow_gaussianReal 4)
      ((integrable_pow_gaussianReal 2).const_mul 2),
    integral_const_mul, integral_const, probReal_univ, one_smul, h4, h2]; norm_num

private lemma integrable_and_integral_abs_sq_sub_one_cube_gaussianReal :
    Integrable (fun z : ℝ ↦ |z ^ 2 - 1| ^ 3) (gaussianReal 0 1) ∧
      ∫ z : ℝ, |z ^ 2 - 1| ^ 3 ∂gaussianReal 0 1 ≤ 28 := by
  let g1 : ℝ → ℝ := fun z ↦ z ^ 6 + 3 * z ^ 4
  let g2 : ℝ → ℝ := fun z ↦ g1 z + 3 * z ^ 2
  let g : ℝ → ℝ := fun z ↦ g2 z + 1
  have hg1 : Integrable g1 (gaussianReal 0 1) :=
    (integrable_pow_gaussianReal 6).add ((integrable_pow_gaussianReal 4).const_mul 3)
  have hg2 : Integrable g2 (gaussianReal 0 1) :=
    hg1.add ((integrable_pow_gaussianReal 2).const_mul 3)
  have hg_int : Integrable g (gaussianReal 0 1) := hg2.add (integrable_const 1)
  have hpt : ∀ z : ℝ, |z ^ 2 - 1| ^ 3 ≤ g z := fun z ↦
    (pow_le_pow_left₀ (abs_nonneg _) ((abs_add_le _ _).trans_eq
      (by rw [abs_of_nonneg (sq_nonneg z), abs_neg, abs_one])) 3).trans_eq
      (by dsimp [g, g2, g1]; ring)
  have hint : Integrable (fun z : ℝ ↦ |z ^ 2 - 1| ^ 3) (gaussianReal 0 1) :=
    hg_int.mono' (by fun_prop) (ae_of_all _ fun z ↦ by
      rw [Real.norm_of_nonneg (pow_nonneg (abs_nonneg _) 3)]; exact hpt z)
  have h6 : ∫ z : ℝ, z ^ 6 ∂gaussianReal 0 1 = 15 := by
    simpa [Nat.doubleFactorial] using
      TauCeti.Probability.integral_sub_pow_two_mul_gaussianReal 0 1 3
  have h4 : ∫ z : ℝ, z ^ 4 ∂gaussianReal 0 1 = 3 := by
    simpa [Nat.doubleFactorial] using
      TauCeti.Probability.integral_sub_pow_two_mul_gaussianReal 0 1 2
  have h2 : ∫ z : ℝ, z ^ 2 ∂gaussianReal 0 1 = 1 := by
    simpa using TauCeti.Probability.integral_sq_gaussianReal 0 1
  have hg_val : ∫ z : ℝ, g z ∂gaussianReal 0 1 = 28 := by
    rw [show g = fun z ↦ g2 z + 1 from rfl, integral_add hg2 (integrable_const 1),
      show g2 = fun z ↦ g1 z + 3 * z ^ 2 from rfl,
      integral_add hg1 ((integrable_pow_gaussianReal 2).const_mul 3),
      show g1 = fun z ↦ z ^ 6 + 3 * z ^ 4 from rfl,
      integral_add (integrable_pow_gaussianReal 6) ((integrable_pow_gaussianReal 4).const_mul 3),
      integral_const_mul, integral_const_mul, integral_const, probReal_univ, one_smul, h6, h4, h2]
    norm_num
  exact ⟨hint, (integral_mono hint hg_int hpt).trans_eq hg_val⟩

private lemma cdf_gaussianReal_zero_one_le_quarter {x : ℝ} (hx : x ≤ -2) :
    cdf (gaussianReal 0 1) x ≤ 1 / 4 := by
  have hmarkov := mul_meas_ge_le_integral_of_nonneg (μ := gaussianReal 0 1)
    (ae_of_all _ fun z : ℝ ↦ sq_nonneg z) (integrable_pow_gaussianReal 2) 4
  have h2 : ∫ z : ℝ, z ^ 2 ∂gaussianReal 0 1 = 1 := by
    simpa using TauCeti.Probability.integral_sq_gaussianReal 0 1
  rw [h2] at hmarkov
  have hsub : Set.Iic x ⊆ {z : ℝ | (4 : ℝ) ≤ z ^ 2} := fun z hz ↦ by
    have hz2 : z ≤ -2 := (Set.mem_Iic.mp hz).trans hx
    change (4 : ℝ) ≤ z ^ 2; nlinarith [sq_nonneg (z + 2)]
  have hle : cdf (gaussianReal 0 1) x ≤ (gaussianReal 0 1).real {z : ℝ | (4 : ℝ) ≤ z ^ 2} := by
    rw [cdf_eq_real]; exact measureReal_mono hsub
  linarith

private lemma speckleSampleMeasure_std_coords {n : ℕ} (hn : 1 ≤ n) (σ : ℝ) {h_low β L : ℝ}
    (hh : 0 < h_low) {ν : ℝ → ℝ} (hν : ν ∈ boundedHolderClass h_low β L) :
    let P := speckleSampleMeasure n σ ν
    let Z : Fin n → (Fin n → ℝ) → ℝ := fun i y ↦ y i / √(speckleVariance n σ ν i : ℝ)
    iIndepFun Z P ∧ ∀ i : Fin n, HasLaw (Z i) (gaussianReal 0 1) P := by
  intro P Z
  have hind_eval : iIndepFun (fun (i : Fin n) (y : Fin n → ℝ) ↦ y i) P := by
    change iIndepFun (fun i (y : Fin n → ℝ) ↦ id (y i))
      (Measure.pi fun i ↦ gaussianReal 0 (speckleVariance n σ ν i))
    exact iIndepFun_pi (X := fun _ ↦ (id : ℝ → ℝ)) fun _ ↦ aemeasurable_id
  refine ⟨hind_eval.comp (fun i x ↦ x / √(speckleVariance n σ ν i : ℝ))
    fun _ ↦ by fun_prop, fun i ↦ ⟨(by fun_prop : Measurable (Z i)).aemeasurable, ?_⟩⟩
  have hev : P.map (fun y : Fin n → ℝ ↦ y i) = gaussianReal 0 (speckleVariance n σ ν i) := by
    change (Measure.pi fun j : Fin n ↦ gaussianReal 0 (speckleVariance n σ ν j)).map
      (Function.eval i) = _
    exact (measurePreserving_eval (fun j : Fin n ↦ gaussianReal 0 (speckleVariance n σ ν j))
      i).map_eq
  have hcomp : Z i = (fun x : ℝ ↦ (√(speckleVariance n σ ν i : ℝ))⁻¹ * x) ∘
      (fun y : Fin n → ℝ ↦ y i) := by ext y; simp [Z, div_eq_inv_mul]
  have hv_pos : 0 < (speckleVariance n σ ν i : ℝ) :=
    NNReal.coe_pos.mpr (speckleVariance_pos_of_mem hn σ hh hν i)
  rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop), hev, gaussianReal_map_const_mul,
    mul_zero]
  congr 1; apply NNReal.coe_injective
  rw [NNReal.coe_mul, NNReal.coe_mk, NNReal.coe_one, inv_pow, Real.sq_sqrt hv_pos.le,
    inv_mul_cancel₀ hv_pos.ne']

private lemma measureReal_inter_compl_ge {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsFiniteMeasure P] (A B : Set Ω) : P.real A - P.real B ≤ P.real (A ∩ Bᶜ) := by
  have hsub : A ⊆ (A ∩ Bᶜ) ∪ B := fun x hx ↦ by
    by_cases hxB : x ∈ B <;> [exact Or.inr hxB; exact Or.inl ⟨hx, hxB⟩]
  have hmeas : P A ≤ P (A ∩ Bᶜ) + P B := (measure_mono hsub).trans (measure_union_le _ _)
  have hreal := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
    ⟨measure_ne_top P _, measure_ne_top P _⟩) hmeas
  rw [ENNReal.toReal_add (measure_ne_top P _) (measure_ne_top P _)] at hreal
  simp only [Measure.real_def] at hreal ⊢; linarith

end BandwidthAndElementary

/-! ### 2. Single-Bump Moment Bounds and Likelihood-Ratio Tail -/

section SingleBumpLikelihoodRatio

private lemma sum_singleBump_sub_const_one_pow_bounds {n m p : ℕ} {β L' δ : ℝ} {φ : ℝ → ℝ}
    (hφ : IsBasicFunction β L' φ) (hp : 1 ≤ p) (hn : 1 ≤ n) (hδ : 0 < δ)
    (hmδ : (m : ℝ) * δ ≤ 1) (hnδ : 1 ≤ (n : ℝ) * δ) (r : Fin m) :
    let err := ((p : ℝ) * bumpSup φ ^ (p - 1) * bumpDerivSup φ) * (3 / ((n : ℝ) * δ))
    ((n : ℝ) * δ ^ ((p : ℝ) * β + 1)) * ((∫ u : ℝ, φ u ^ p) - err) ≤
        ∑ i : Fin n, (1 - singleBumpHypothesis β δ φ r (gridPoint n i)) ^ p ∧
      ∑ i : Fin n, (1 - singleBumpHypothesis β δ φ r (gridPoint n i)) ^ p ≤
        ((n : ℝ) * δ ^ ((p : ℝ) * β + 1)) * ((∫ u : ℝ, φ u ^ p) + err) := by
  intro err
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hr_le : (r : ℝ) * δ + δ ≤ 1 := by
    linarith [mul_le_mul_of_nonneg_right (by exact_mod_cast r.isLt : (r : ℝ) + 1 ≤ m) hδ.le]
  have hterm : ∀ i : Fin n, (1 - singleBumpHypothesis β δ φ r (gridPoint n i)) ^ p =
      δ ^ ((p : ℝ) * β) * φ ((gridPoint n i - bumpCenter δ r) / δ) ^ p := fun i ↦ by
    rw [singleBumpHypothesis_apply, sub_sub_cancel, rescaledBump_apply, mul_pow,
      ← Real.rpow_natCast, ← Real.rpow_mul hδ.le, mul_comm β]
  have hsum : ∑ i : Fin n, (1 - singleBumpHypothesis β δ φ r (gridPoint n i)) ^ p =
      ((n : ℝ) * δ ^ ((p : ℝ) * β + 1)) *
        (((n : ℝ) * δ)⁻¹ * ∑ i : Fin n, φ ((gridPoint n i - bumpCenter δ r) / δ) ^ p) := by
    simp_rw [hterm, ← Finset.mul_sum]
    rw [Real.rpow_add hδ, Real.rpow_one]; field_simp [hn_pos.ne', hδ.ne']
  have habs := abs_sub_le_iff.mp (riemannSum_rescaledBump_pow_error hφ hp hn hδ hr_le hnδ)
  have hfac_nn : 0 ≤ (n : ℝ) * δ ^ ((p : ℝ) * β + 1) := by positivity
  rw [hsum]
  exact ⟨mul_le_mul_of_nonneg_left (by dsimp only [err]; linarith [habs.2]) hfac_nn,
    mul_le_mul_of_nonneg_left (by dsimp only [err]; linarith [habs.1]) hfac_nn⟩

private lemma singleBump_s_coord_bounds {n : ℕ} {β L' δ σ : ℝ} {φ : ℝ → ℝ}
    (hφ : IsBasicFunction β L' φ) (hδ : 0 < δ)
    (hsmall : δ ^ β * bumpSup φ ≤ 1 / 4) (r : ℕ) (i : Fin n) :
    let ν := singleBumpHypothesis β δ φ r
    let h := 1 - ν (gridPoint n i)
    let s := (1 - ν (gridPoint n i) ^ 2) / (σ ^ 2 + 1)
    0 ≤ s ∧ s ≤ 2 * δ ^ β * bumpSup φ ∧ s ≤ 1 / 2 ∧
      h / (1 + σ ^ 2) ≤ s ∧ s ≤ 2 * h / (1 + σ ^ 2) ∧
      1 - s = (σ ^ 2 + ν (gridPoint n i) ^ 2) / (σ ^ 2 + 1) := by
  intro ν h s
  have hh_eq : h = rescaledBump β δ φ r (gridPoint n i) := by
    dsimp only [h, ν]; rw [singleBumpHypothesis_apply, sub_sub_cancel]
  have hh0 : 0 ≤ h := hh_eq ▸ rescaledBump_nonneg hφ hδ.le r _
  have hh_bd : h ≤ δ ^ β * bumpSup φ := hh_eq ▸ rescaledBump_le hφ hδ.le r _
  have hh_q : h ≤ 1 / 4 := hh_bd.trans hsmall
  have h1s_den : 0 < σ ^ 2 + 1 := by positivity
  have hs_eq : s = h * (2 - h) / (1 + σ ^ 2) := by
    dsimp only [s, h]; field_simp [h1s_den.ne', (by linarith : 1 + σ ^ 2 ≠ 0)]; ring
  have hs0 : 0 ≤ s := by
    rw [hs_eq]; exact div_nonneg (mul_nonneg hh0 (by linarith)) (by positivity)
  have hs_lo : h / (1 + σ ^ 2) ≤ s := by
    rw [hs_eq]; exact div_le_div_of_nonneg_right (le_mul_of_one_le_right hh0 (by linarith))
      (by positivity)
  have hs_hi : s ≤ 2 * h / (1 + σ ^ 2) := by
    rw [hs_eq]; exact div_le_div_of_nonneg_right (by nlinarith [hh0, hh_q]) (by positivity)
  have hs_le_d : s ≤ 2 * δ ^ β * bumpSup φ := hs_hi.trans (by
    calc 2 * h / (1 + σ ^ 2) ≤ 2 * h := div_le_self (by positivity) (by linarith [sq_nonneg σ])
      _ ≤ 2 * (δ ^ β * bumpSup φ) := mul_le_mul_of_nonneg_left hh_bd zero_le_two
      _ = 2 * δ ^ β * bumpSup φ := by ring)
  have h1s : 1 - s = (σ ^ 2 + ν (gridPoint n i) ^ 2) / (σ ^ 2 + 1) := by
    dsimp only [s]; field_simp [h1s_den.ne']; ring
  exact ⟨hs0, hs_le_d, hs_le_d.trans (by linarith), hs_lo, hs_hi, h1s⟩

private lemma singleBump_s_sum_pow_bounds {n p : ℕ} {β L' δ σ : ℝ} {φ : ℝ → ℝ}
    (hφ : IsBasicFunction β L' φ) (hδ : 0 < δ)
    (hsmall : δ ^ β * bumpSup φ ≤ 1 / 4) (r : ℕ) :
    let ν := singleBumpHypothesis β δ φ r
    let s : Fin n → ℝ := fun i ↦ (1 - ν (gridPoint n i) ^ 2) / (σ ^ 2 + 1)
    (1 / (1 + σ ^ 2) ^ p) * ∑ i : Fin n, (1 - ν (gridPoint n i)) ^ p ≤ ∑ i : Fin n, s i ^ p ∧
      ∑ i : Fin n, s i ^ p ≤
        (2 ^ p / (1 + σ ^ 2) ^ p) * ∑ i : Fin n, (1 - ν (gridPoint n i)) ^ p := by
  intro ν s
  have hpt : ∀ i : Fin n,
      (1 / (1 + σ ^ 2) ^ p) * (1 - ν (gridPoint n i)) ^ p ≤ s i ^ p ∧
        s i ^ p ≤ (2 ^ p / (1 + σ ^ 2) ^ p) * (1 - ν (gridPoint n i)) ^ p := fun i ↦ by
    obtain ⟨hs0, _, _, hlo, hhi, _⟩ := singleBump_s_coord_bounds hφ hδ hsmall r i (σ := σ)
    have hh0 : 0 ≤ 1 - ν (gridPoint n i) := by
      dsimp only [ν]; rw [singleBumpHypothesis_apply, sub_sub_cancel]
      exact rescaledBump_nonneg hφ hδ.le r _
    have hden : 0 ≤ 1 + σ ^ 2 := by positivity
    have heq : (1 / (1 + σ ^ 2) ^ p) * (1 - ν (gridPoint n i)) ^ p =
        ((1 - ν (gridPoint n i)) / (1 + σ ^ 2)) ^ p := by rw [div_pow, one_div]; ring
    exact ⟨heq ▸ pow_le_pow_left₀ (div_nonneg hh0 hden) hlo p,
      (pow_le_pow_left₀ hs0 hhi p).trans_eq (by rw [div_pow, mul_pow]; ring)⟩
  rw [Finset.mul_sum, Finset.mul_sum]
  exact ⟨Finset.sum_le_sum fun i _ ↦ (hpt i).1, Finset.sum_le_sum fun i _ ↦ (hpt i).2⟩

private lemma singleBump_s_sum_all_bounds {n m : ℕ} {β L' δ σ L_R : ℝ} {φ : ℝ → ℝ}
    (hφ : IsBasicFunction β L' φ) (hn : 1 ≤ n) (hδ_pos : 0 < δ)
    (hmδ : (m : ℝ) * δ ≤ 1) (hLR1 : 1 ≤ L_R)
    (hdel_eq : (n : ℝ) * δ ^ (2 * β + 1) / (1 + σ ^ 2) ^ 2 = L_R)
    (hsmall_q : δ ^ β * bumpSup φ ≤ 1 / 4)
    (hδ_3 : 8 * δ ^ β * ((∫ u : ℝ, φ u ^ 3) + 1) ≤ bumpL2NormSq φ / 4)
    (hδ_4 : 16 * δ ^ β * Real.sqrt ((∫ u : ℝ, φ u ^ 4) + 1) ≤ bumpL2NormSq φ / 4)
    (hE2 : (2 * bumpSup φ * bumpDerivSup φ) * (3 / ((n : ℝ) * δ)) ≤ bumpL2NormSq φ / 16)
    (hE3 : (3 * bumpSup φ ^ 2 * bumpDerivSup φ) * (3 / ((n : ℝ) * δ)) ≤ 1)
    (hE4 : (4 * bumpSup φ ^ 3 * bumpDerivSup φ) * (3 / ((n : ℝ) * δ)) ≤ 1)
    (hnδ : 1 ≤ (n : ℝ) * δ) (r : Fin m) :
    let ν := singleBumpHypothesis β δ φ r
    let s : Fin n → ℝ := fun i ↦ (1 - ν (gridPoint n i) ^ 2) / (σ ^ 2 + 1)
    (1 / 2 : ℝ) * L_R * bumpL2NormSq φ ≤ ∑ i : Fin n, s i ^ 2 ∧
      ∑ i : Fin n, s i ^ 2 ≤ 5 * L_R * bumpL2NormSq φ ∧
      2 * ∑ i : Fin n, s i ^ 2 + ∑ i : Fin n, s i ^ 3 +
        2 * Real.sqrt (Real.log 3) * Real.sqrt (∑ i : Fin n, s i ^ 4) ≤
          9 * L_R * bumpL2NormSq φ := by
  intro ν s
  have hI2_eq : ∫ u : ℝ, φ u ^ 2 = bumpL2NormSq φ := (bumpL2NormSq_def φ).symm
  have hI2_pos : 0 < bumpL2NormSq φ := bumpL2NormSq_pos hφ
  have hI3_nn : 0 ≤ (∫ u : ℝ, φ u ^ 3) + 1 :=
    add_nonneg (integral_nonneg fun u ↦ pow_nonneg (nonneg_of_isBasicFunction hφ u) 3) zero_le_one
  have hI4_nn : 0 ≤ (∫ u : ℝ, φ u ^ 4) + 1 :=
    add_nonneg (integral_nonneg fun u ↦ pow_nonneg (nonneg_of_isBasicFunction hφ u) 4) zero_le_one
  have h1s_ge : (1 : ℝ) ≤ 1 + σ ^ 2 := by linarith [sq_nonneg σ]
  have h1s_sq : (1 : ℝ) ≤ (1 + σ ^ 2) ^ 2 := by nlinarith [sq_nonneg σ]
  have hpow2 := sum_singleBump_sub_const_one_pow_bounds hφ one_le_two hn hδ_pos hmδ hnδ r
  have hpow3 := sum_singleBump_sub_const_one_pow_bounds hφ (by decide : 1 ≤ 3) hn hδ_pos hmδ hnδ r
  have hpow4 := sum_singleBump_sub_const_one_pow_bounds hφ (by decide : 1 ≤ 4) hn hδ_pos hmδ hnδ r
  have hs2 := singleBump_s_sum_pow_bounds (n := n) (p := 2) hφ hδ_pos hsmall_q r (σ := σ)
  have hs3 := singleBump_s_sum_pow_bounds (n := n) (p := 3) hφ hδ_pos hsmall_q r (σ := σ)
  have hs4 := singleBump_s_sum_pow_bounds (n := n) (p := 4) hφ hδ_pos hsmall_q r (σ := σ)
  have hsum_s2_lo : (1 / 2 : ℝ) * L_R * bumpL2NormSq φ ≤ ∑ i : Fin n, s i ^ 2 := by
    have hpow2' : ((n : ℝ) * δ ^ (2 * β + 1)) * ((15 / 16 : ℝ) * bumpL2NormSq φ) ≤
        ∑ i : Fin n, (1 - ν (gridPoint n i)) ^ 2 := by
      have hsub := hpow2.1
      rw [show ((2 : ℕ) : ℝ) = 2 by norm_num, hI2_eq, show (2 : ℕ) - 1 = 1 by rfl,
        pow_one] at hsub
      exact (mul_le_mul_of_nonneg_left (by linarith) (by positivity)).trans hsub
    calc (1 / 2 : ℝ) * L_R * bumpL2NormSq φ
        ≤ L_R * ((15 / 16 : ℝ) * bumpL2NormSq φ) := by nlinarith
      _ = (1 / (1 + σ ^ 2) ^ 2) * (((n : ℝ) * δ ^ (2 * β + 1)) *
            ((15 / 16 : ℝ) * bumpL2NormSq φ)) := by rw [← hdel_eq]; ring
      _ ≤ (1 / (1 + σ ^ 2) ^ 2) * ∑ i : Fin n, (1 - ν (gridPoint n i)) ^ 2 :=
            mul_le_mul_of_nonneg_left hpow2' (by positivity)
      _ ≤ ∑ i : Fin n, s i ^ 2 := hs2.1
  have hsum_s2_hi : ∑ i : Fin n, s i ^ 2 ≤ (17 / 4 : ℝ) * L_R * bumpL2NormSq φ := by
    have hpow2' : ∑ i : Fin n, (1 - ν (gridPoint n i)) ^ 2 ≤
        ((n : ℝ) * δ ^ (2 * β + 1)) * ((17 / 16 : ℝ) * bumpL2NormSq φ) := by
      have hsub := hpow2.2
      rw [show ((2 : ℕ) : ℝ) = 2 by norm_num, hI2_eq, show (2 : ℕ) - 1 = 1 by rfl,
        pow_one] at hsub
      exact hsub.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
    calc ∑ i : Fin n, s i ^ 2
        ≤ (2 ^ 2 / (1 + σ ^ 2) ^ 2) * ∑ i : Fin n, (1 - ν (gridPoint n i)) ^ 2 := hs2.2
      _ ≤ (4 / (1 + σ ^ 2) ^ 2) * (((n : ℝ) * δ ^ (2 * β + 1)) *
            ((17 / 16 : ℝ) * bumpL2NormSq φ)) := by rw [show (2 : ℝ) ^ 2 = 4 by norm_num]; gcongr
      _ = (17 / 4 : ℝ) * ((n : ℝ) * δ ^ (2 * β + 1) / (1 + σ ^ 2) ^ 2) * bumpL2NormSq φ := by ring
      _ = (17 / 4 : ℝ) * L_R * bumpL2NormSq φ := by rw [hdel_eq]
  have hsum_s3_hi : ∑ i : Fin n, s i ^ 3 ≤ (1 / 4 : ℝ) * L_R * bumpL2NormSq φ := by
    have hpow3' : ∑ i : Fin n, (1 - ν (gridPoint n i)) ^ 3 ≤
        ((n : ℝ) * δ ^ (3 * β + 1)) * ((∫ u : ℝ, φ u ^ 3) + 1) := by
      have hsub := hpow3.2; rw [show ((3 : ℕ) : ℝ) = 3 by norm_num] at hsub
      have hle : (∫ u : ℝ, φ u ^ 3) + 3 * bumpSup φ ^ (3 - 1) * bumpDerivSup φ *
          (3 / ((n : ℝ) * δ)) ≤ (∫ u : ℝ, φ u ^ 3) + 1 := by
        simpa [Nat.reduceSub] using add_le_add_right hE3 (∫ u : ℝ, φ u ^ 3)
      exact hsub.trans (mul_le_mul_of_nonneg_left hle (by positivity))
    have hfac3 : (n : ℝ) * δ ^ (3 * β + 1) / (1 + σ ^ 2) ^ 3 ≤ L_R * δ ^ β := by
      rw [show 3 * β + 1 = (2 * β + 1) + β by ring, Real.rpow_add hδ_pos]
      calc (n : ℝ) * (δ ^ (2 * β + 1) * δ ^ β) / (1 + σ ^ 2) ^ 3
          = ((n : ℝ) * δ ^ (2 * β + 1) / (1 + σ ^ 2) ^ 2) * (δ ^ β / (1 + σ ^ 2)) := by
              rw [div_mul_div_comm, mul_assoc (n : ℝ), ← pow_succ]
        _ = L_R * (δ ^ β / (1 + σ ^ 2)) := by rw [hdel_eq]
        _ ≤ L_R * (δ ^ β / 1) := mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_left (Real.rpow_nonneg hδ_pos.le _) zero_lt_one h1s_ge)
            (by linarith)
        _ = L_R * δ ^ β := by rw [div_one]
    calc ∑ i : Fin n, s i ^ 3
        ≤ (2 ^ 3 / (1 + σ ^ 2) ^ 3) * ∑ i : Fin n, (1 - ν (gridPoint n i)) ^ 3 := hs3.2
      _ ≤ (8 / (1 + σ ^ 2) ^ 3) * (((n : ℝ) * δ ^ (3 * β + 1)) *
            ((∫ u : ℝ, φ u ^ 3) + 1)) := by rw [show (2 : ℝ) ^ 3 = 8 by norm_num]; gcongr
      _ = 8 * ((n : ℝ) * δ ^ (3 * β + 1) / (1 + σ ^ 2) ^ 3) * ((∫ u : ℝ, φ u ^ 3) + 1) := by ring
      _ ≤ 8 * (L_R * δ ^ β) * ((∫ u : ℝ, φ u ^ 3) + 1) := by gcongr
      _ = L_R * (8 * δ ^ β * ((∫ u : ℝ, φ u ^ 3) + 1)) := by ring
      _ ≤ L_R * (bumpL2NormSq φ / 4) := mul_le_mul_of_nonneg_left hδ_3 (by linarith)
      _ = (1 / 4 : ℝ) * L_R * bumpL2NormSq φ := by ring
  have hsum_s4_term :
      2 * Real.sqrt (Real.log 3) * Real.sqrt (∑ i : Fin n, s i ^ 4) ≤
        (1 / 4 : ℝ) * L_R * bumpL2NormSq φ := by
    have hpow4' : ∑ i : Fin n, (1 - ν (gridPoint n i)) ^ 4 ≤
        ((n : ℝ) * δ ^ (4 * β + 1)) * ((∫ u : ℝ, φ u ^ 4) + 1) := by
      have hsub := hpow4.2; rw [show ((4 : ℕ) : ℝ) = 4 by norm_num] at hsub
      have hle : (∫ u : ℝ, φ u ^ 4) + 4 * bumpSup φ ^ (4 - 1) * bumpDerivSup φ *
          (3 / ((n : ℝ) * δ)) ≤ (∫ u : ℝ, φ u ^ 4) + 1 := by
        simpa [Nat.reduceSub] using add_le_add_right hE4 (∫ u : ℝ, φ u ^ 4)
      exact hsub.trans (mul_le_mul_of_nonneg_left hle (by positivity))
    have hfac4 : (n : ℝ) * δ ^ (4 * β + 1) / (1 + σ ^ 2) ^ 4 ≤ L_R * δ ^ (2 * β) := by
      rw [show 4 * β + 1 = (2 * β + 1) + 2 * β by ring, Real.rpow_add hδ_pos]
      calc (n : ℝ) * (δ ^ (2 * β + 1) * δ ^ (2 * β)) / (1 + σ ^ 2) ^ 4
          = ((n : ℝ) * δ ^ (2 * β + 1) / (1 + σ ^ 2) ^ 2) *
              (δ ^ (2 * β) / (1 + σ ^ 2) ^ 2) := by
              rw [div_mul_div_comm, mul_assoc (n : ℝ), ← pow_add]
        _ = L_R * (δ ^ (2 * β) / (1 + σ ^ 2) ^ 2) := by rw [hdel_eq]
        _ ≤ L_R * (δ ^ (2 * β) / 1) := mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_left (Real.rpow_nonneg hδ_pos.le _) zero_lt_one h1s_sq)
            (by linarith)
        _ = L_R * δ ^ (2 * β) := by rw [div_one]
    have hsum_s4_hi : ∑ i : Fin n, s i ^ 4 ≤
        16 * L_R * δ ^ (2 * β) * ((∫ u : ℝ, φ u ^ 4) + 1) := by
      calc ∑ i : Fin n, s i ^ 4
          ≤ (2 ^ 4 / (1 + σ ^ 2) ^ 4) * ∑ i : Fin n, (1 - ν (gridPoint n i)) ^ 4 := hs4.2
        _ ≤ (16 / (1 + σ ^ 2) ^ 4) * (((n : ℝ) * δ ^ (4 * β + 1)) *
              ((∫ u : ℝ, φ u ^ 4) + 1)) := by rw [show (2 : ℝ) ^ 4 = 16 by norm_num]; gcongr
        _ = 16 * ((n : ℝ) * δ ^ (4 * β + 1) / (1 + σ ^ 2) ^ 4) *
              ((∫ u : ℝ, φ u ^ 4) + 1) := by ring
        _ ≤ 16 * (L_R * δ ^ (2 * β)) * ((∫ u : ℝ, φ u ^ 4) + 1) := by gcongr
        _ = 16 * L_R * δ ^ (2 * β) * ((∫ u : ℝ, φ u ^ 4) + 1) := by ring
    have hlog3_le : 2 * Real.sqrt (Real.log 3) ≤ 4 := by
      have hlog3 : Real.log 3 < 2 := (Real.log_lt_iff_lt_exp (by norm_num)).mpr
        (by linarith [Real.add_one_lt_exp (by norm_num : (2 : ℝ) ≠ 0)])
      linarith [(Real.sqrt_lt' (by norm_num)).mpr (by linarith : Real.log 3 < 2 ^ 2)]
    have hrt_LR : Real.sqrt L_R ≤ L_R :=
      Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
    have hrt_del : Real.sqrt (δ ^ (2 * β)) = δ ^ β := by
      rw [show 2 * β = β + β by ring, Real.rpow_add hδ_pos,
        Real.sqrt_mul_self (Real.rpow_nonneg hδ_pos.le _)]
    have hrt_s4 : Real.sqrt (∑ i : Fin n, s i ^ 4) ≤
        4 * L_R * δ ^ β * Real.sqrt ((∫ u : ℝ, φ u ^ 4) + 1) := by
      calc Real.sqrt (∑ i : Fin n, s i ^ 4)
          ≤ Real.sqrt (16 * L_R * δ ^ (2 * β) * ((∫ u : ℝ, φ u ^ 4) + 1)) :=
            Real.sqrt_le_sqrt hsum_s4_hi
        _ = 4 * Real.sqrt L_R * δ ^ β * Real.sqrt ((∫ u : ℝ, φ u ^ 4) + 1) := by
            rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
              Real.sqrt_mul (by norm_num), show (16 : ℝ) = 4 ^ 2 by norm_num,
              Real.sqrt_sq (by norm_num), hrt_del]
        _ ≤ 4 * L_R * δ ^ β * Real.sqrt ((∫ u : ℝ, φ u ^ 4) + 1) := by gcongr
    calc 2 * Real.sqrt (Real.log 3) * Real.sqrt (∑ i : Fin n, s i ^ 4)
        ≤ 4 * (4 * L_R * δ ^ β * Real.sqrt ((∫ u : ℝ, φ u ^ 4) + 1)) :=
          mul_le_mul hlog3_le hrt_s4 (Real.sqrt_nonneg _) (by norm_num)
      _ = L_R * (16 * δ ^ β * Real.sqrt ((∫ u : ℝ, φ u ^ 4) + 1)) := by ring
      _ ≤ L_R * (bumpL2NormSq φ / 4) := mul_le_mul_of_nonneg_left hδ_4 (by linarith)
      _ = (1 / 4 : ℝ) * L_R * bumpL2NormSq φ := by ring
  exact ⟨hsum_s2_lo, by nlinarith, by linarith⟩

private lemma berryEsseen_linf_threshold_le_neg_two {β L_R I2 B : ℝ}
    (hβ : 0 < β) (hLR_pos : 0 < L_R)
    (hI2_lt : I2 < 1 / (36 * (2 * β + 1)))
    (hLR_ge : 640 * (2 * β + 1) ^ 2 * I2 ≤ L_R)
    (hB_pos : 0 < B) (hB_hi : B ≤ 10 * L_R * I2) :
    L_R * (9 * I2 - 1 / (2 * (2 * β + 1))) / Real.sqrt B ≤ -2 := by
  have h2b : 0 < 2 * β + 1 := by linarith
  have h9I2 : 9 * I2 ≤ 1 / (4 * (2 * β + 1)) := by
    have hmul := mul_lt_mul_of_pos_left hI2_lt (by norm_num : (0 : ℝ) < 9)
    refine hmul.le.trans_eq ?_; field_simp [h2b.ne']; ring
  have hgap : 1 / (4 * (2 * β + 1)) ≤ 1 / (2 * (2 * β + 1)) - 9 * I2 := by
    have hsub : 1 / (2 * (2 * β + 1)) - 1 / (4 * (2 * β + 1)) = 1 / (4 * (2 * β + 1)) := by
      field_simp [h2b.ne']; ring
    linarith
  have hrt_le : 2 * Real.sqrt B ≤ L_R / (4 * (2 * β + 1)) := by
    have h4B : 2 * Real.sqrt B ≤ Real.sqrt (40 * L_R * I2) := by
      calc 2 * Real.sqrt B = Real.sqrt 4 * Real.sqrt B := by
              rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
        _ = Real.sqrt (4 * B) := (Real.sqrt_mul (by norm_num) B).symm
        _ ≤ Real.sqrt (40 * L_R * I2) := Real.sqrt_le_sqrt (by linarith)
    refine h4B.trans (Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩)
    rw [div_pow, le_div_iff₀ (by positivity)]
    calc 40 * L_R * I2 * (4 * (2 * β + 1)) ^ 2
        = (640 * (2 * β + 1) ^ 2 * I2) * L_R := by ring
      _ ≤ L_R * L_R := mul_le_mul_of_nonneg_right hLR_ge hLR_pos.le
      _ = L_R ^ 2 := (sq L_R).symm
  rw [div_le_iff₀ (Real.sqrt_pos.mpr hB_pos)]
  have hnum : L_R * (9 * I2 - 1 / (2 * (2 * β + 1))) ≤ -(L_R / (4 * (2 * β + 1))) := by
    have hmul := mul_le_mul_of_nonneg_left hgap hLR_pos.le
    linarith [show L_R * (1 / (4 * (2 * β + 1))) = L_R / (4 * (2 * β + 1)) by ring]
  linarith

private lemma berryEsseen_singleBump_tail_ge {n m : ℕ} {h_low β L δ σ L_R : ℝ} {φ : ℝ → ℝ}
    (hh0 : 0 < h_low) (hβ : 0 < β) (hn : 1 ≤ n) (hδ : 0 < δ)
    (hLR1 : 1 ≤ L_R) (hsmall : δ ^ β * bumpSup φ ≤ 1 / 4)
    (hC_BE : 27 * (28 * δ ^ β * bumpSup φ) / (Real.sqrt (bumpL2NormSq φ) / 2) ≤ 1 / 12)
    (hφ : IsBasicFunction β (L / 2) φ) (r : Fin m)
    (hν_mem : singleBumpHypothesis β δ φ r ∈ boundedHolderClass h_low β L)
    (hsum_s2_lo : (1 / 2 : ℝ) * L_R * bumpL2NormSq φ ≤
      ∑ i : Fin n, ((1 - singleBumpHypothesis β δ φ r (gridPoint n i) ^ 2) / (σ ^ 2 + 1)) ^ 2)
    (hsum_s2_hi : ∑ i : Fin n, ((1 - singleBumpHypothesis β δ φ r (gridPoint n i) ^ 2) /
        (σ ^ 2 + 1)) ^ 2 ≤ 5 * L_R * bumpL2NormSq φ)
    (hLR_ge : 640 * (2 * β + 1) ^ 2 * bumpL2NormSq φ ≤ L_R)
    (hI2_lt : bumpL2NormSq φ < 1 / (36 * (2 * β + 1))) :
    let ν := singleBumpHypothesis β δ φ r
    let P := speckleSampleMeasure n σ ν
    let s : Fin n → ℝ := fun i ↦ (1 - ν (gridPoint n i) ^ 2) / (σ ^ 2 + 1)
    (2 / 3 : ℝ) ≤ P.real {y : Fin n → ℝ |
      L_R * (9 * bumpL2NormSq φ - 1 / (2 * (2 * β + 1))) <
        ∑ i : Fin n, s i * (y i ^ 2 / (1 + σ ^ 2) - 1 + s i)} := by
  intro ν P s
  obtain ⟨hind_Z, hZ⟩ := speckleSampleMeasure_std_coords hn σ hh0 hν_mem
  let Z : Fin n → (Fin n → ℝ) → ℝ := fun i y ↦ y i / √(speckleVariance n σ ν i : ℝ)
  let X : Fin n → (Fin n → ℝ) → ℝ := fun i y ↦ s i * (y i ^ 2 / (1 + σ ^ 2) - 1 + s i)
  have hX_Z : ∀ i : Fin n, ∀ y : Fin n → ℝ, X i y = s i * (1 - s i) * (Z i y ^ 2 - 1) := by
    intro i y
    have hv_pos : 0 < (speckleVariance n σ ν i : ℝ) :=
      NNReal.coe_pos.mpr (speckleVariance_pos_of_mem hn σ hh0 hν_mem i)
    have h1s : 1 - s i = (σ ^ 2 + ν (gridPoint n i) ^ 2) / (σ ^ 2 + 1) :=
      (singleBump_s_coord_bounds hφ hδ hsmall r i (σ := σ)).2.2.2.2.2
    have hvar : (speckleVariance n σ ν i : ℝ) = (1 + σ ^ 2) * (1 - s i) := by
      rw [coe_speckleVariance, h1s]; field_simp [(by positivity : σ ^ 2 + 1 ≠ 0)]; ring
    have hdiv : Z i y ^ 2 = y i ^ 2 / (speckleVariance n σ ν i : ℝ) := by
      dsimp [Z]; rw [div_pow]; congr 1; exact Real.sq_sqrt hv_pos.le
    have h1s_pos : 0 < 1 - s i := by
      linarith [(singleBump_s_coord_bounds hφ hδ hsmall r i (σ := σ)).2.2.1]
    dsimp [X]; rw [hdiv, hvar]; field_simp [(by positivity : 1 + σ ^ 2 ≠ 0), h1s_pos.ne']; ring
  have hind_X : iIndepFun X P := by
    have heq : X = fun i y ↦ s i * (1 - s i) * (Z i y ^ 2 - 1) := funext fun i ↦ funext (hX_Z i)
    rw [heq]; exact hind_Z.comp (fun i z ↦ s i * (1 - s i) * (z ^ 2 - 1)) fun _ ↦ by fun_prop
  have hX_meas : ∀ i : Fin n, AEMeasurable (X i) P := fun i ↦
    (measurable_const.mul ((((measurable_pi_apply i).pow_const 2).div_const _ |>.sub_const
      1).add_const _)).aemeasurable
  have hcomp_mul : ∀ i : Fin n, ∀ y : Fin n → ℝ,
      |X i y| ^ 3 = |s i * (1 - s i)| ^ 3 * |Z i y ^ 2 - 1| ^ 3 := fun i y ↦ by
    rw [hX_Z i y, abs_mul, mul_pow]
  have hint3 : ∀ i : Fin n, Integrable (fun y ↦ |X i y| ^ 3) P := fun i ↦
    ((hZ i).integrable_comp
      integrable_and_integral_abs_sq_sub_one_cube_gaussianReal.1 |>.const_mul
        (|s i * (1 - s i)| ^ 3)).congr (ae_of_all _ fun y ↦ (hcomp_mul i y).symm)
  have hmean : ∀ i : Fin n, ∫ y, X i y ∂P = 0 := fun i ↦ by
    have hcomp : X i = fun y ↦ s i * (1 - s i) * (((fun z : ℝ ↦ z ^ 2 - 1) ∘ Z i) y) :=
      funext (hX_Z i)
    rw [hcomp, integral_const_mul, (hZ i).integral_comp (by fun_prop),
      integral_sq_sub_one_gaussianReal, mul_zero]
  have hvar_i : ∀ i : Fin n, ∫ y, X i y ^ 2 ∂P = 2 * s i ^ 2 * (1 - s i) ^ 2 := fun i ↦ by
    have hcomp : (fun y ↦ X i y ^ 2) =
        fun y ↦ (s i ^ 2 * (1 - s i) ^ 2) * (((fun z : ℝ ↦ (z ^ 2 - 1) ^ 2) ∘ Z i) y) :=
      funext fun y ↦ by dsimp only [Function.comp_def]; rw [hX_Z i y]; ring
    rw [hcomp, integral_const_mul, (hZ i).integral_comp (by fun_prop),
      integral_sq_sub_one_sq_gaussianReal]; ring
  set B := ∑ i : Fin n, ∫ y, X i y ^ 2 ∂P
  have hB_eq : B = 2 * ∑ i : Fin n, s i ^ 2 * (1 - s i) ^ 2 := by
    dsimp [B]; simp_rw [hvar_i]
    rw [show (fun x ↦ 2 * s x ^ 2 * (1 - s x) ^ 2) = fun x ↦ 2 * (s x ^ 2 * (1 - s x) ^ 2) by
      ext x; ring, ← Finset.mul_sum]
  have hI2_pos : 0 < bumpL2NormSq φ := bumpL2NormSq_pos hφ
  have hB_lo : bumpL2NormSq φ / 4 ≤ B := by
    have hterm_lo :
        (1 / 4 : ℝ) * ∑ i : Fin n, s i ^ 2 ≤ ∑ i : Fin n, s i ^ 2 * (1 - s i) ^ 2 := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i _ ↦ ?_
      have hs_half := (singleBump_s_coord_bounds hφ hδ hsmall r i (σ := σ)).2.2.1
      have hsq : 1 / 4 ≤ (1 - s i) ^ 2 := by nlinarith
      calc 1 / 4 * s i ^ 2 = s i ^ 2 * (1 / 4) := mul_comm _ _
        _ ≤ s i ^ 2 * (1 - s i) ^ 2 := mul_le_mul_of_nonneg_left hsq (sq_nonneg _)
    rw [hB_eq]; nlinarith
  have hB_pos : 0 < B := (div_pos hI2_pos (by norm_num)).trans_le hB_lo
  have hB_hi : B ≤ 10 * L_R * bumpL2NormSq φ := by
    have hterm_hi : ∑ i : Fin n, s i ^ 2 * (1 - s i) ^ 2 ≤ ∑ i : Fin n, s i ^ 2 :=
      Finset.sum_le_sum fun i _ ↦ by
        obtain ⟨_, _, hs_half, _, _, _⟩ := singleBump_s_coord_bounds hφ hδ hsmall r i (σ := σ)
        exact mul_le_of_le_one_right (sq_nonneg _) (by nlinarith)
    rw [hB_eq]; linarith
  let κ := 28 * δ ^ β * bumpSup φ
  have hκ : ∀ i : Fin n, ∫ y, |X i y| ^ 3 ∂P ≤ κ * ∫ y, X i y ^ 2 ∂P := fun i ↦ by
    obtain ⟨hs0, hs_d, hs_half, _, _, _⟩ := singleBump_s_coord_bounds hφ hδ hsmall r i (σ := σ)
    have h1s0 : 0 ≤ 1 - s i := by linarith
    have hcomp : (fun y ↦ |X i y| ^ 3) =
        fun y ↦ (s i ^ 3 * (1 - s i) ^ 3) * (((fun z : ℝ ↦ |z ^ 2 - 1| ^ 3) ∘ Z i) y) :=
      funext fun y ↦ by
        dsimp only [Function.comp_def]
        rw [hcomp_mul i y, abs_mul, abs_of_nonneg hs0, abs_of_nonneg h1s0, mul_pow]
    rw [hcomp, integral_const_mul, (hZ i).integral_comp (by fun_prop), hvar_i i]
    have h2_nn : 0 ≤ 2 * (s i ^ 2 * (1 - s i) ^ 2) := by positivity
    calc s i ^ 3 * (1 - s i) ^ 3 * ∫ z : ℝ, |z ^ 2 - 1| ^ 3 ∂gaussianReal 0 1
        ≤ s i ^ 3 * (1 - s i) ^ 3 * 28 :=
          mul_le_mul_of_nonneg_left integrable_and_integral_abs_sq_sub_one_cube_gaussianReal.2
            (mul_nonneg (pow_nonneg hs0 3) (pow_nonneg h1s0 3))
      _ = (14 * (s i * (1 - s i))) * (2 * (s i ^ 2 * (1 - s i) ^ 2)) := by ring
      _ ≤ κ * (2 * (s i ^ 2 * (1 - s i) ^ 2)) := by
          refine mul_le_mul_of_nonneg_right ?_ h2_nn
          have h1 : s i * (1 - s i) ≤ 2 * δ ^ β * bumpSup φ :=
            (mul_le_of_le_one_right hs0 (by linarith)).trans hs_d
          dsimp [κ]; linarith
      _ = κ * (2 * s i ^ 2 * (1 - s i) ^ 2) := by ring
  set x_r := L_R * (9 * bumpL2NormSq φ - 1 / (2 * (2 * β + 1))) / Real.sqrt B
  have hx_le : x_r ≤ -2 := berryEsseen_linf_threshold_le_neg_two hβ
    (zero_lt_one.trans_le hLR1) hI2_lt hLR_ge hB_pos hB_hi
  have hbe := berryEsseen_non_iid_kappa_fin hX_meas hind_X hint3 hmean hB_pos hκ x_r
  have hbe_err : 27 * κ / Real.sqrt B ≤ 1 / 12 := by
    have hrt_lo : Real.sqrt (bumpL2NormSq φ) / 2 ≤ Real.sqrt B := by
      calc Real.sqrt (bumpL2NormSq φ) / 2 = Real.sqrt (bumpL2NormSq φ / 4) := by
              rw [Real.sqrt_div hI2_pos.le, show (4 : ℝ) = 2 ^ 2 by norm_num,
                Real.sqrt_sq zero_le_two]
        _ ≤ Real.sqrt B := Real.sqrt_le_sqrt hB_lo
    have hnum_nn : 0 ≤ 27 * κ :=
      mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (by norm_num)
        (Real.rpow_nonneg hδ.le _)) (bumpSup_pos hφ).le)
    exact (div_le_div_of_nonneg_left hnum_nn (div_pos (Real.sqrt_pos.mpr hI2_pos) zero_lt_two)
      hrt_lo).trans hC_BE
  have hcdf_le := cdf_gaussianReal_zero_one_le_quarter hx_le
  have hle_prob : P.real {y : Fin n → ℝ | (∑ i : Fin n, X i y) / Real.sqrt B ≤ x_r} ≤ 1 / 3 := by
    have habs := (abs_le.mp hbe).2; linarith
  have hcompl_eq : {y : Fin n → ℝ | x_r < (∑ i : Fin n, X i y) / Real.sqrt B} =
      ({y : Fin n → ℝ | (∑ i : Fin n, X i y) / Real.sqrt B ≤ x_r})ᶜ := by
    ext y; simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le]
  have hmeas_le : MeasurableSet {y : Fin n → ℝ | (∑ i : Fin n, X i y) / Real.sqrt B ≤ x_r} :=
    measurableSet_le (Measurable.div_const (Finset.measurable_sum _ fun i _ ↦
      measurable_const.mul ((((measurable_pi_apply i).pow_const 2).div_const _ |>.sub_const
        1).add_const _)) _) measurable_const
  have hgt_prob :
      (2 / 3 : ℝ) ≤ P.real {y : Fin n → ℝ | x_r < (∑ i : Fin n, X i y) / Real.sqrt B} := by
    rw [hcompl_eq, measureReal_compl hmeas_le, probReal_univ]; linarith
  refine hgt_prob.trans_eq ?_
  congr 1; ext y
  simp only [Set.mem_ofPred_eq, x_r, div_lt_div_iff_of_pos_right (Real.sqrt_pos.mpr hB_pos), X]

private lemma singleBump_likelihoodRatio_event_subset {n m : ℕ} {h_low β L δ σ L_R : ℝ}
    {φ : ℝ → ℝ} (hh0 : 0 < h_low) (hn1 : 1 ≤ n) (hδ_pos : 0 < δ)
    (hsmall_q : δ ^ β * bumpSup φ ≤ 1 / 4) (hφ : IsBasicFunction β (L / 2) φ)
    (r : Fin m) (hν_mem : singleBumpHypothesis β δ φ r ∈ boundedHolderClass h_low β L)
    (hm2 : 2 ≤ m) (hlogm : L_R / (2 * (2 * β + 1)) ≤ Real.log (m : ℝ))
    (h9_bound :
      let s : Fin n → ℝ := fun i ↦
        (1 - singleBumpHypothesis β δ φ r (gridPoint n i) ^ 2) / (σ ^ 2 + 1)
      2 * ∑ i : Fin n, s i ^ 2 + ∑ i : Fin n, s i ^ 3 +
        2 * Real.sqrt (Real.log 3) * Real.sqrt (∑ i : Fin n, s i ^ 4) ≤
          9 * L_R * bumpL2NormSq φ)
    {lam_r : ℝ} (hlam_ge : 1 / 2 ≤ lam_r) :
    let ν := singleBumpHypothesis β δ φ r
    let s : Fin n → ℝ := fun i ↦ (1 - ν (gridPoint n i) ^ 2) / (σ ^ 2 + 1)
    let Z : Fin n → (Fin n → ℝ) → ℝ := fun i y ↦ y i / √(speckleVariance n σ ν i : ℝ)
    let a : Fin n → ℝ := fun i ↦ s i ^ 2 * (1 - s i)
    {y : Fin n → ℝ | L_R * (9 * bumpL2NormSq φ - 1 / (2 * (2 * β + 1))) <
        ∑ i : Fin n, s i * (y i ^ 2 / (1 + σ ^ 2) - 1 + s i)} ∩
      ({y : Fin n → ℝ | (∑ i : Fin n, a i * Z i y ^ 2) - ∑ i : Fin n, a i <
        -2 * Real.sqrt (∑ i : Fin n, a i ^ 2) * Real.sqrt (Real.log 3)})ᶜ ⊆
      {y : Fin n → ℝ | -(2 * lam_r * Real.log (m : ℝ)) <
        (∑ i : Fin n, y i ^ 2 / (1 + σ ^ 2) *
            ((σ ^ 2 + 1) / (σ ^ 2 + ν (gridPoint n i) ^ 2) - 1)) +
          ∑ i : Fin n, Real.log ((σ ^ 2 + ν (gridPoint n i) ^ 2) / (σ ^ 2 + 1))} := by
  intro ν s Z a y ⟨hy_clt, hy_nbad⟩
  simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt] at hy_clt hy_nbad ⊢
  have hlogm_nn : 0 ≤ Real.log (m : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ m))
  have hlam_logm : L_R / (2 * (2 * β + 1)) ≤ 2 * lam_r * Real.log (m : ℝ) :=
    hlogm.trans (by nlinarith)
  have ha_sq_le : ∑ i : Fin n, a i ^ 2 ≤ ∑ i : Fin n, s i ^ 4 := Finset.sum_le_sum fun i _ ↦ by
    obtain ⟨_, _, hs_half, _, _, _⟩ := singleBump_s_coord_bounds hφ hδ_pos hsmall_q r i (σ := σ)
    calc a i ^ 2 = s i ^ 4 * (1 - s i) ^ 2 := by dsimp [a]; ring
      _ ≤ s i ^ 4 := mul_le_of_le_one_right (by positivity) (by nlinarith)
  have hbad_ge : -(2 * Real.sqrt (Real.log 3) * Real.sqrt (∑ i : Fin n, s i ^ 4)) ≤
      (∑ i : Fin n, a i * Z i y ^ 2) - ∑ i : Fin n, a i := by
    have hrt := Real.sqrt_le_sqrt ha_sq_le; nlinarith [Real.sqrt_nonneg (Real.log 3)]
  have hquad_eq : ∑ i : Fin n, s i ^ 2 * (y i ^ 2 / (1 + σ ^ 2) - 2) =
      ((∑ i : Fin n, a i * Z i y ^ 2) - ∑ i : Fin n, a i) -
        (∑ i : Fin n, s i ^ 2 + ∑ i : Fin n, s i ^ 3) := by
    have hterm : ∀ i : Fin n, a i * Z i y ^ 2 = s i ^ 2 * (y i ^ 2 / (1 + σ ^ 2)) := fun i ↦ by
      have hv_pos : 0 < (speckleVariance n σ ν i : ℝ) :=
        NNReal.coe_pos.mpr (speckleVariance_pos_of_mem hn1 σ hh0 hν_mem i)
      have h1s : 1 - s i = (σ ^ 2 + ν (gridPoint n i) ^ 2) / (σ ^ 2 + 1) :=
        (singleBump_s_coord_bounds hφ hδ_pos hsmall_q r i (σ := σ)).2.2.2.2.2
      have hvar : (speckleVariance n σ ν i : ℝ) = (1 + σ ^ 2) * (1 - s i) := by
        rw [coe_speckleVariance, h1s]; field_simp [(by positivity : σ ^ 2 + 1 ≠ 0)]; ring
      have hdiv : Z i y ^ 2 = y i ^ 2 / (speckleVariance n σ ν i : ℝ) := by
        dsimp [Z]; rw [div_pow]; congr 1; exact Real.sq_sqrt hv_pos.le
      have h1s_pos : 0 < 1 - s i := by
        linarith [(singleBump_s_coord_bounds hφ hδ_pos hsmall_q r i (σ := σ)).2.2.1]
      dsimp [a]; rw [hdiv, hvar]; field_simp [(by positivity : 1 + σ ^ 2 ≠ 0), h1s_pos.ne']
    have hsub_sum : ∑ i : Fin n, s i ^ 2 * (y i ^ 2 / (1 + σ ^ 2) - 2) =
        ∑ i : Fin n, a i * Z i y ^ 2 - 2 * ∑ i : Fin n, s i ^ 2 := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [hterm i]; ring
    have ha_sum : ∑ i : Fin n, a i = ∑ i : Fin n, s i ^ 2 - ∑ i : Fin n, s i ^ 3 := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by dsimp [a]; ring
    linarith
  have hsum_ge : ∑ i : Fin n, s i * (y i ^ 2 / (1 + σ ^ 2) - 1) +
        ∑ i : Fin n, s i ^ 2 * (y i ^ 2 / (1 + σ ^ 2) - 2) ≤
      (∑ i : Fin n, y i ^ 2 / (1 + σ ^ 2) *
          ((σ ^ 2 + 1) / (σ ^ 2 + ν (gridPoint n i) ^ 2) - 1)) +
        ∑ i : Fin n, Real.log ((σ ^ 2 + ν (gridPoint n i) ^ 2) / (σ ^ 2 + 1)) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    obtain ⟨hs0, _, hs_half, _, _, h1s⟩ :=
      singleBump_s_coord_bounds hφ hδ_pos hsmall_q r i (σ := σ)
    have hinv_eq : (σ ^ 2 + 1) / (σ ^ 2 + ν (gridPoint n i) ^ 2) = 1 / (1 - s i) := by
      rw [h1s, one_div_div]
    rw [hinv_eq, ← h1s]
    linarith [inv_one_sub_sub_one_ge hs0 (by linarith), neg_sub_two_sq_le_log_one_sub hs_half,
      mul_le_mul_of_nonneg_left (inv_one_sub_sub_one_ge hs0 (by linarith))
        (by positivity : 0 ≤ y i ^ 2 / (1 + σ ^ 2))]
  have hlin_eq : ∑ i : Fin n, s i * (y i ^ 2 / (1 + σ ^ 2) - 1) =
      (∑ i : Fin n, s i * (y i ^ 2 / (1 + σ ^ 2) - 1 + s i)) - ∑ i : Fin n, s i ^ 2 := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hmul9 : L_R * (9 * bumpL2NormSq φ - 1 / (2 * (2 * β + 1))) =
      9 * L_R * bumpL2NormSq φ - L_R / (2 * (2 * β + 1)) := by ring
  linarith

private def likelihoodRatioLInfThresholdC (h_low β : ℝ) (φ : ℝ → ℝ) : ℝ :=
  let I2 := bumpL2NormSq φ
  let I3 := ∫ u : ℝ, φ u ^ 3
  let I4 := ∫ u : ℝ, φ u ^ 4
  let C_BE := 2 * 27 * 28 * bumpSup φ / Real.sqrt I2
  min (1 / 4 : ℝ)
    (min ((min (1 - h_low) (1 / 4) / bumpSup φ) ^ (1 / β))
      (min ((I2 / (32 * (I3 + 1))) ^ (1 / β))
        (min ((I2 / (64 * Real.sqrt (I4 + 1))) ^ (1 / β))
          ((1 / (12 * C_BE)) ^ (1 / β)))))

private def likelihoodRatioLInfMinR (β : ℝ) (φ : ℝ → ℝ) : ℝ :=
  let I2 := bumpL2NormSq φ
  let A2 := (2 * bumpSup φ * bumpDerivSup φ) * 3 / (I2 / 16)
  let A3 := (3 * bumpSup φ ^ 2 * bumpDerivSup φ) * 3
  let A4 := (4 * bumpSup φ ^ 3 * bumpDerivSup φ) * 3
  let A0 := max 1 (max A2 (max A3 A4))
  let L_min := max 64 (max (4 * (2 * β + 1) * Real.log 2) (640 * (2 * β + 1) ^ 2 * I2))
  max (Real.exp L_min) (A0 ^ ((2 * β + 1) / (2 * β)))

private lemma likelihoodRatioLInfThresholdC_pos {h_low β L' : ℝ} {φ : ℝ → ℝ}
    (hh1 : h_low < 1) (hφ : IsBasicFunction β L' φ) :
    0 < likelihoodRatioLInfThresholdC h_low β φ := by
  have hI2 := bumpL2NormSq_pos hφ; have hsup := bumpSup_pos hφ
  have hI3 : 0 ≤ ∫ u : ℝ, φ u ^ 3 :=
    integral_nonneg fun u ↦ pow_nonneg (nonneg_of_isBasicFunction hφ u) 3
  have hI4 : 0 ≤ ∫ u : ℝ, φ u ^ 4 :=
    integral_nonneg fun u ↦ pow_nonneg (nonneg_of_isBasicFunction hφ u) 4
  have h1h : 0 < min (1 - h_low) (1 / 4) := lt_min (sub_pos.mpr hh1) (by norm_num)
  dsimp [likelihoodRatioLInfThresholdC]; positivity

private lemma likelihoodRatioLInfThresholdC_bounds {h_low β L' δ : ℝ} {φ : ℝ → ℝ}
    (hh1 : h_low < 1) (hβ : 0 < β) (hφ : IsBasicFunction β L' φ)
    (hδ0 : 0 < δ) (hδ : δ ≤ likelihoodRatioLInfThresholdC h_low β φ) :
    δ ≤ 1 / 4 ∧ δ ^ β * bumpSup φ ≤ min (1 - h_low) (1 / 4) ∧
      8 * δ ^ β * ((∫ u : ℝ, φ u ^ 3) + 1) ≤ bumpL2NormSq φ / 4 ∧
      16 * δ ^ β * Real.sqrt ((∫ u : ℝ, φ u ^ 4) + 1) ≤ bumpL2NormSq φ / 4 ∧
      27 * (28 * δ ^ β * bumpSup φ) / (Real.sqrt (bumpL2NormSq φ) / 2) ≤ 1 / 12 := by
  have hI2 := bumpL2NormSq_pos hφ; have hsup := bumpSup_pos hφ
  have hI3 : 0 ≤ ∫ u : ℝ, φ u ^ 3 :=
    integral_nonneg fun u ↦ pow_nonneg (nonneg_of_isBasicFunction hφ u) 3
  have hI4 : 0 ≤ ∫ u : ℝ, φ u ^ 4 :=
    integral_nonneg fun u ↦ pow_nonneg (nonneg_of_isBasicFunction hφ u) 4
  have h1h : 0 < min (1 - h_low) (1 / 4) := lt_min (sub_pos.mpr hh1) (by norm_num)
  dsimp [likelihoodRatioLInfThresholdC] at hδ
  have hrpow_b : ∀ {A : ℝ}, 0 ≤ A → δ ≤ A ^ (1 / β) → δ ^ β ≤ A := fun hA h ↦
    (Real.rpow_le_rpow hδ0.le h hβ.le).trans_eq
      (by rw [← Real.rpow_mul hA, one_div_mul_cancel hβ.ne', Real.rpow_one])
  refine ⟨hδ.trans (min_le_left _ _), ?_, ?_, ?_, ?_⟩
  · have hp := hrpow_b (div_nonneg h1h.le hsup.le) (hδ.trans ((min_le_right _ _).trans
      (min_le_left _ _)))
    calc δ ^ β * bumpSup φ ≤ (min (1 - h_low) (1 / 4) / bumpSup φ) * bumpSup φ :=
          mul_le_mul_of_nonneg_right hp hsup.le
      _ = min (1 - h_low) (1 / 4) := div_mul_cancel₀ _ hsup.ne'
  · have hI3_pos : 0 < (∫ u : ℝ, φ u ^ 3) + 1 := by linarith
    have hp := hrpow_b (div_nonneg hI2.le (by positivity))
      (hδ.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
    calc 8 * δ ^ β * ((∫ u : ℝ, φ u ^ 3) + 1)
        ≤ 8 * (bumpL2NormSq φ / (32 * ((∫ u : ℝ, φ u ^ 3) + 1))) *
            ((∫ u : ℝ, φ u ^ 3) + 1) := by gcongr
      _ = bumpL2NormSq φ / 4 := by field_simp [hI3_pos.ne']; ring
  · have hI4_pos : 0 < Real.sqrt ((∫ u : ℝ, φ u ^ 4) + 1) := Real.sqrt_pos.mpr (by linarith)
    have hp := hrpow_b (div_nonneg hI2.le (by positivity))
      (hδ.trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
        (min_le_left _ _)))))
    calc 16 * δ ^ β * Real.sqrt ((∫ u : ℝ, φ u ^ 4) + 1)
        ≤ 16 * (bumpL2NormSq φ / (64 * Real.sqrt ((∫ u : ℝ, φ u ^ 4) + 1))) *
            Real.sqrt ((∫ u : ℝ, φ u ^ 4) + 1) := by gcongr
      _ = bumpL2NormSq φ / 4 := by field_simp [hI4_pos.ne']; ring
  · set C_BE := 2 * 27 * 28 * bumpSup φ / Real.sqrt (bumpL2NormSq φ)
    have hCBE_pos : 0 < C_BE := by positivity
    have hp := hrpow_b (by positivity)
      (hδ.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans (min_le_right _ _)))))
    have hlhs_eq : 27 * (28 * δ ^ β * bumpSup φ) / (Real.sqrt (bumpL2NormSq φ) / 2) =
        C_BE * δ ^ β := by
      dsimp [C_BE]; field_simp [(Real.sqrt_pos.mpr hI2).ne']
    rw [hlhs_eq]
    calc C_BE * δ ^ β ≤ C_BE * (1 / (12 * C_BE)) :=
          mul_le_mul_of_nonneg_left hp hCBE_pos.le
      _ = 1 / 12 := by field_simp [hCBE_pos.ne']

private lemma likelihoodRatioLInfMinR_props {β L' : ℝ} {φ : ℝ → ℝ}
    (hβ : 0 < β) (hφ : IsBasicFunction β L' φ) :
    let R_0 := likelihoodRatioLInfMinR β φ
    Real.exp 1 < R_0 ∧
      ∀ {n : ℕ} {σ : ℝ}, R_0 ≤ (n : ℝ) / (1 + σ ^ 2) ^ 2 →
        let R := (n : ℝ) / (1 + σ ^ 2) ^ 2
        let δ := speckleDeltaLInf n σ β
        (1 + σ ^ 2) ^ 2 < (n : ℝ) ∧
        64 ≤ Real.log R ∧
        4 * (2 * β + 1) * Real.log 2 ≤ Real.log R ∧
        640 * (2 * β + 1) ^ 2 * bumpL2NormSq φ ≤ Real.log R ∧
        1 ≤ (n : ℝ) * δ ∧
        (2 * bumpSup φ * bumpDerivSup φ) * (3 / ((n : ℝ) * δ)) ≤ bumpL2NormSq φ / 16 ∧
        (3 * bumpSup φ ^ 2 * bumpDerivSup φ) * (3 / ((n : ℝ) * δ)) ≤ 1 ∧
        (4 * bumpSup φ ^ 3 * bumpDerivSup φ) * (3 / ((n : ℝ) * δ)) ≤ 1 := by
  intro R_0
  have hI2 := bumpL2NormSq_pos hφ
  set A2 := (2 * bumpSup φ * bumpDerivSup φ) * 3 / (bumpL2NormSq φ / 16)
  set A3 := (3 * bumpSup φ ^ 2 * bumpDerivSup φ) * 3
  set A4 := (4 * bumpSup φ ^ 3 * bumpDerivSup φ) * 3
  set A0 := max 1 (max A2 (max A3 A4))
  set L_min := max 64 (max (4 * (2 * β + 1) * Real.log 2)
    (640 * (2 * β + 1) ^ 2 * bumpL2NormSq φ))
  have hgt_e1 : Real.exp 1 < R_0 :=
    (Real.exp_lt_exp.mpr ((by norm_num : (1 : ℝ) < 64).trans_le (le_max_left _ _))).trans_le
      (le_max_left _ _)
  refine ⟨hgt_e1, fun {n} {σ} hR ↦ ?_⟩
  set R := (n : ℝ) / (1 + σ ^ 2) ^ 2
  set δ := speckleDeltaLInf n σ β
  have hRe : Real.exp 1 ≤ R := hgt_e1.le.trans hR
  have hR1 : 1 < R :=
    (by linarith [Real.add_one_lt_exp one_ne_zero] : 1 < Real.exp 1).trans_le hRe
  have hR_pos : 0 < R := zero_lt_one.trans hR1
  have hR_lt_n : (1 + σ ^ 2) ^ 2 < (n : ℝ) := (one_lt_div (by positivity)).mp hR1
  have hLmin_le : L_min ≤ Real.log R :=
    (Real.le_log_iff_exp_le hR_pos).mpr ((le_max_left _ _).trans hR)
  have hA0_rpow : A0 ^ ((2 * β + 1) / (2 * β)) ≤ R := (le_max_right _ _).trans hR
  have hA0_nd : A0 ≤ (n : ℝ) * δ := by
    have hrp := Real.rpow_le_rpow (by positivity) hA0_rpow
      (by positivity : 0 ≤ 2 * β / (2 * β + 1))
    rw [← Real.rpow_mul (by positivity),
      show (2 * β + 1) / (2 * β) * (2 * β / (2 * β + 1)) = 1 by
        field_simp [hβ.ne', (by linarith : 2 * β + 1 ≠ 0)], Real.rpow_one] at hrp
    exact hrp.trans (rpow_le_n_mul_speckleDeltaLInf hβ hRe)
  have hnd1 : 1 ≤ (n : ℝ) * δ := (le_max_left 1 _).trans hA0_nd
  have hnd_pos : 0 < (n : ℝ) * δ := zero_lt_one.trans_le hnd1
  have hA2 : A2 ≤ (n : ℝ) * δ := (le_max_left _ _).trans ((le_max_right 1 _).trans hA0_nd)
  have hA3 : A3 ≤ (n : ℝ) * δ :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans ((le_max_right 1 _).trans hA0_nd)
  have hA4 : A4 ≤ (n : ℝ) * δ :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans ((le_max_right 1 _).trans hA0_nd)
  refine ⟨hR_lt_n, (le_max_left _ _).trans hLmin_le,
    ((le_max_left _ _).trans (le_max_right _ _)).trans hLmin_le,
    ((le_max_right _ _).trans (le_max_right _ _)).trans hLmin_le,
    hnd1, ?_, ?_, ?_⟩
  · rw [mul_div_assoc', div_le_iff₀ hnd_pos]
    calc (2 * bumpSup φ * bumpDerivSup φ) * 3 = (bumpL2NormSq φ / 16) * A2 := by
          dsimp [A2]; field_simp [hI2.ne']
      _ ≤ (bumpL2NormSq φ / 16) * ((n : ℝ) * δ) :=
          mul_le_mul_of_nonneg_left hA2 (by positivity)
  · rw [mul_div_assoc', div_le_one hnd_pos]; exact hA3
  · rw [mul_div_assoc', div_le_one hnd_pos]; exact hA4

/-- **Likelihood ratio lower-tail bound for single-bump hypotheses**: for `0 < h_low < 1`,
`0 < β`, and any basic bump function `φ` for `Σ(β, L / 2)` with
`bumpL2NormSq φ < 1 / (36 * (2 * β + 1))`, there exist `c_* > 0`, `R_0 > exp 1`, and `λ < 1`
(`1 / 2 < λ`) such that whenever `R_0 ≤ n / (1 + σ ^ 2) ^ 2` and `speckleDeltaLInf n σ β ≤ c_*`,
all single-bump hypotheses belong to `boundedHolderClass h_low β L` and satisfy
`P_{ν_r}(Λ(ν_0, ν_r) > m^{-λ_r}) > 1 / 6` for all `λ_r ≥ 1 / 2`. -/
theorem likelihoodRatio_speckle_linf_prob_gt {h_low β L : ℝ} (hh0 : 0 < h_low) (hh1 : h_low < 1)
    (hβ : 0 < β) {φ : ℝ → ℝ} (hφ : IsBasicFunction β (L / 2) φ)
    (hφ_l2 : bumpL2NormSq φ < 1 / (36 * (2 * β + 1))) :
    ∃ c_star > 0, ∃ R_0 > Real.exp 1, ∃ lam < (1 : ℝ), 1 / 2 < lam ∧
      ∀ n : ℕ, 1 ≤ n → ∀ σ : ℝ,
        R_0 ≤ (n : ℝ) / (1 + σ ^ 2) ^ 2 →
        speckleDeltaLInf n σ β ≤ c_star →
        2 ≤ Nat.floor (speckleDeltaLInf n σ β)⁻¹ ∧
        (Nat.floor (speckleDeltaLInf n σ β)⁻¹ : ℝ) * speckleDeltaLInf n σ β ≤ 1 ∧
        (fun _ : ℝ ↦ (1 : ℝ)) ∈ boundedHolderClass h_low β L ∧
        (∀ r : Fin (Nat.floor (speckleDeltaLInf n σ β)⁻¹),
          singleBumpHypothesis β (speckleDeltaLInf n σ β) φ r ∈ boundedHolderClass h_low β L) ∧
        ∀ (r : Fin (Nat.floor (speckleDeltaLInf n σ β)⁻¹)) {lam_r : ℝ}, 1 / 2 ≤ lam_r →
          (1 / 6 : ℝ) <
            (speckleSampleMeasure n σ (singleBumpHypothesis β (speckleDeltaLInf n σ β) φ r)).real
              {y | ENNReal.ofReal ((Nat.floor (speckleDeltaLInf n σ β)⁻¹ : ℝ) ^ (-lam_r)) <
                (speckleSampleMeasure n σ (fun _ ↦ 1)).rnDeriv
                  (speckleSampleMeasure n σ
                    (singleBumpHypothesis β (speckleDeltaLInf n σ β) φ r)) y} := by
  let c_star := likelihoodRatioLInfThresholdC h_low β φ
  have hc_pos : 0 < c_star := likelihoodRatioLInfThresholdC_pos hh1 hφ
  let R_0 := likelihoodRatioLInfMinR β φ
  obtain ⟨hR0_gt, hR0_props⟩ := likelihoodRatioLInfMinR_props hβ hφ
  have hL_pos : 0 < L := by linarith [pos_const_of_isBasicFunction hφ]
  refine ⟨c_star, hc_pos, R_0, hR0_gt, 3 / 4, by norm_num, by norm_num,
    fun n hn1 σ hR_ge hδ_le ↦ ?_⟩
  obtain ⟨hR_lt_n, hlog64, hlog2, hlog_clt, hnδ, hE2, hE3, hE4⟩ := hR0_props hR_ge
  set R := (n : ℝ) / (1 + σ ^ 2) ^ 2
  set L_R := Real.log R
  set δ := speckleDeltaLInf n σ β
  have hδ_pos : 0 < δ := speckleDeltaLInf_pos hR_lt_n β
  set m := Nat.floor δ⁻¹
  obtain ⟨hδ_q, hδ_sup, hδ_3, hδ_4, hδ_BE⟩ :=
    likelihoodRatioLInfThresholdC_bounds hh1 hβ hφ hδ_pos hδ_le
  have hm4 : 4 ≤ m := Nat.le_floor ((le_inv_comm₀ (by norm_num) hδ_pos).mpr
    (by linarith : δ ≤ (4 : ℝ)⁻¹))
  have hm2 : 2 ≤ m := by omega
  have hmδ : (m : ℝ) * δ ≤ 1 :=
    (mul_le_mul_of_nonneg_right (Nat.floor_le (inv_pos.mpr hδ_pos).le) hδ_pos.le).trans_eq
      (inv_mul_cancel₀ hδ_pos.ne')
  have hν0_mem : (fun _ : ℝ ↦ (1 : ℝ)) ∈ boundedHolderClass h_low β L :=
    const_one_mem_boundedHolderClass hh1.le hL_pos.le
  have hν_mem : ∀ r : Fin m, singleBumpHypothesis β δ φ r ∈ boundedHolderClass h_low β L :=
    fun r ↦ singleBumpHypothesis_mem_boundedHolderClass hφ hβ hδ_pos
      (hδ_sup.trans (min_le_left _ _)) r
  refine ⟨hm2, hmδ, hν0_mem, hν_mem, fun r {lam_r} hlam_r ↦ ?_⟩
  let ν := singleBumpHypothesis β δ φ r
  let P := speckleSampleMeasure n σ ν
  let s : Fin n → ℝ := fun i ↦ (1 - ν (gridPoint n i) ^ 2) / (σ ^ 2 + 1)
  have hsmall_q : δ ^ β * bumpSup φ ≤ 1 / 4 := hδ_sup.trans (min_le_right _ _)
  have hRe : Real.exp 1 ≤ R := hR0_gt.le.trans hR_ge
  have hLR1 : 1 ≤ L_R := by linarith [hlog64]
  have hdel_eq : (n : ℝ) * δ ^ (2 * β + 1) / (1 + σ ^ 2) ^ 2 = L_R :=
    speckleDeltaLInf_mul_rpow_eq_log hβ hR_lt_n
  obtain ⟨hsum_s2_lo, hsum_s2_5, h9_bound⟩ := singleBump_s_sum_all_bounds hφ hn1 hδ_pos hmδ
    hLR1 hdel_eq hsmall_q hδ_3 hδ_4 hE2 hE3 hE4 hnδ r
  have hbe_tail := berryEsseen_singleBump_tail_ge hh0 hβ hn1 hδ_pos hLR1 hsmall_q hδ_BE hφ r
    (hν_mem r) hsum_s2_lo hsum_s2_5 hlog_clt hφ_l2
  obtain ⟨hind_Z, hZ⟩ := speckleSampleMeasure_std_coords hn1 σ hh0 (hν_mem r)
  let Z : Fin n → (Fin n → ℝ) → ℝ := fun i y ↦ y i / √(speckleVariance n σ ν i : ℝ)
  let a : Fin n → ℝ := fun i ↦ s i ^ 2 * (1 - s i)
  have ha_nn : ∀ i ∈ Finset.univ, 0 ≤ a i := fun i _ ↦ by
    obtain ⟨_, _, hs_half, _, _, _⟩ := singleBump_s_coord_bounds hφ hδ_pos hsmall_q r i (σ := σ)
    exact mul_nonneg (sq_nonneg _) (by linarith)
  have hchi := hind_Z.measureReal_sum_mul_sq_sub_lt_gaussianReal_le hZ a Finset.univ ha_nn
    ((Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)).trans (Real.log_le_log zero_lt_two
      (by norm_num : (2 : ℝ) ≤ 3)))
  rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 3), inv_eq_one_div] at hchi
  let E_clt : Set (Fin n → ℝ) := {y : Fin n → ℝ |
    L_R * (9 * bumpL2NormSq φ - 1 / (2 * (2 * β + 1))) <
      ∑ i : Fin n, s i * (y i ^ 2 / (1 + σ ^ 2) - 1 + s i)}
  let E_bad : Set (Fin n → ℝ) := {y : Fin n → ℝ |
    (∑ i : Fin n, a i * Z i y ^ 2) - ∑ i : Fin n, a i <
      -2 * Real.sqrt (∑ i : Fin n, a i ^ 2) * Real.sqrt (Real.log 3)}
  have hprob_inter : (1 / 3 : ℝ) ≤ P.real (E_clt ∩ E_badᶜ) := by
    have h1 : (2 / 3 : ℝ) ≤ P.real E_clt := hbe_tail
    linarith [measureReal_inter_compl_ge P E_clt E_bad, hchi]
  have hlogm := log_floor_inv_speckleDeltaLInf_ge hβ hRe hlog64 hlog2 (by linarith)
  have hsub_F := singleBump_likelihoodRatio_event_subset hh0 hn1 hδ_pos hsmall_q hφ r (hν_mem r)
    hm2 hlogm h9_bound hlam_r
  let F_exp : Set (Fin n → ℝ) := {y : Fin n → ℝ | -(2 * lam_r * Real.log (m : ℝ)) <
    (∑ i : Fin n, y i ^ 2 / (1 + σ ^ 2) *
        ((σ ^ 2 + 1) / (σ ^ 2 + ν (gridPoint n i) ^ 2) - 1)) +
      ∑ i : Fin n, Real.log ((σ ^ 2 + ν (gridPoint n i) ^ 2) / (σ ^ 2 + 1))}
  have hP_F : (1 / 3 : ℝ) ≤ P.real F_exp := hprob_inter.trans (measureReal_mono hsub_F)
  have hae_mem : ∀ᵐ y ∂P, y ∈ F_exp →
      ENNReal.ofReal ((m : ℝ) ^ (-lam_r)) <
        (speckleSampleMeasure n σ (fun _ ↦ 1)).rnDeriv P y := by
    filter_upwards [rnDeriv_speckleSampleMeasure_const_one_ae hn1 σ hh0 (hν_mem r)]
      with y hy hyF
    rw [hy, ENNReal.ofReal_lt_ofReal_iff (Real.exp_pos _)]
    have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
    simp only [F_exp, Set.mem_ofPred_eq] at hyF
    rw [Real.rpow_def_of_pos hm_pos, Real.exp_lt_exp]
    have hrewrite : (∑ i : Fin n, y i ^ 2 / (2 * (1 + σ ^ 2)) *
          ((σ ^ 2 + 1) / (σ ^ 2 + ν (gridPoint n i) ^ 2) - 1)) =
        (1 / 2 : ℝ) * ∑ i : Fin n, y i ^ 2 / (1 + σ ^ 2) *
          ((σ ^ 2 + 1) / (σ ^ 2 + ν (gridPoint n i) ^ 2) - 1) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [show 2 * (1 + σ ^ 2) = (1 + σ ^ 2) * 2 by ring, div_mul_eq_div_div]; ring
    rw [hrewrite, ← mul_add]; linarith
  have hP_rn : P.real F_exp ≤ P.real {y | ENNReal.ofReal ((m : ℝ) ^ (-lam_r)) <
      (speckleSampleMeasure n σ (fun _ ↦ 1)).rnDeriv P y} :=
    ENNReal.toReal_mono (measure_ne_top P _) (measure_mono_ae hae_mem)
  exact lt_of_lt_of_le (by norm_num) (hP_F.trans hP_rn)

end SingleBumpLikelihoodRatio

/-! ### 3. Tsybakov Reduction and Minimax $L^\infty$ Lower Bounds (`L1153–1167`) -/

section MinimaxLowerLInfty

private lemma speckleMinimaxRiskLInf_ge_mul_delta_rpow {h_low β L : ℝ}
    (hh0 : 0 < h_low) (hh1 : h_low < 1) (hβ : 0 < β) {φ : ℝ → ℝ}
    (hφ : IsBasicFunction β (L / 2) φ) (hφ_l2 : bumpL2NormSq φ < 1 / (36 * (2 * β + 1))) :
    ∃ c_star > 0, ∃ R_0 > Real.exp 1,
      ∀ {n : ℕ}, 1 ≤ n → ∀ {σ : ℝ},
        R_0 ≤ (n : ℝ) / (1 + σ ^ 2) ^ 2 →
        speckleDeltaLInf n σ β ≤ c_star →
        ENNReal.ofReal ((bumpCoreIntegral φ / 12) * speckleDeltaLInf n σ β ^ β) ≤
          speckleMinimaxRiskLInf n σ h_low β L := by
  obtain ⟨c_star, hc_pos, R_0, hR0_gt, lam, hlam, hhalf_lam, hLR⟩ :=
    likelihoodRatio_speckle_linf_prob_gt hh0 hh1 hβ hφ hφ_l2
  refine ⟨c_star, hc_pos, R_0, hR0_gt, fun {n} hn1 {σ} hR_ge hδ_le ↦ ?_⟩
  have hR1 : 1 < (n : ℝ) / (1 + σ ^ 2) ^ 2 :=
    (by linarith [Real.add_one_lt_exp one_ne_zero] : 1 < Real.exp 1).trans_le
      (hR0_gt.le.trans hR_ge)
  set δ := speckleDeltaLInf n σ β
  have hδ_pos : 0 < δ := speckleDeltaLInf_pos ((one_lt_div (by positivity)).mp hR1) β
  set m := Nat.floor δ⁻¹
  obtain ⟨hm2, hmδ, hν0_mem, hνs_mem, htail⟩ := hLR n hn1 σ hR_ge hδ_le
  let ν : Fin (m + 1) → ℝ → ℝ := Fin.cons (fun _ ↦ 1) (fun r ↦ singleBumpHypothesis β δ φ r)
  have hν_mem : ∀ q : Fin (m + 1), ν q ∈ boundedHolderClass h_low β L := fun q ↦ by
    cases q using Fin.cases with
    | zero => exact hν0_mem
    | succ r => exact hνs_mem r
  let P : Fin (m + 1) → Measure (Fin n → ℝ) := fun q ↦ speckleSampleMeasure n σ (ν q)
  let θ : Fin (m + 1) → (Fin m → ℝ) := fun q ↦ coreAvgVec m δ (ν q)
  have hcore_pos : 0 < bumpCoreIntegral φ := bumpCoreIntegral_pos hφ
  let s : ℝ := bumpCoreIntegral φ * δ ^ β
  have hs_nn : 0 ≤ s := by positivity
  have hsep : ∀ j k : Fin (m + 1), j ≠ k → 2 * s ≤ dist (θ j) (θ k) := fun j k hjk ↦ by
    have hge := dist_coreAvgVec_singleBump_ge hφ hδ_pos (ν := ν) rfl
      (fun r ↦ by simp [ν, Fin.cons_succ]) hjk
    exact (by dsimp [s]; ring : 2 * s = (2 * bumpCoreIntegral φ) * δ ^ β) ▸ hge
  let lamj : Fin m → ℝ := fun _ ↦ 1 / 2
  have hlamj : ∀ r : Fin m, lamj r < lam := fun _ ↦ hhalf_lam
  have hpStar : ∀ r : Fin m, (1 / 6 : ℝ) <
      (P r.succ).real {y | ENNReal.ofReal ((m : ℝ) ^ (-lamj r)) <
        (P 0).rnDeriv (P r.succ) y} := fun r ↦ by
    simpa only [P, ν, Fin.cons_zero, Fin.cons_succ, lamj] using htail r (le_rfl : (1 / 2 : ℝ) ≤ _)
  rw [speckleMinimaxRiskLInf_def]; refine le_iInf₂ fun νHat hν ↦ ?_
  let θHat : (Fin n → ℝ) → (Fin m → ℝ) := fun y ↦
    coreAvgVec m δ (fun x ↦ max 0 (min 1 (νHat y x)))
  have hθHat_meas : Measurable θHat := measurable_coreAvgVec_clamp m δ hν
  have hdist_meas : ∀ q : Fin (m + 1), Measurable fun y ↦ dist (θHat y) (θ q) := fun q ↦
    (continuous_id.dist continuous_const).measurable.comp hθHat_meas
  have hmiss := PaperLib.ProbabilityTheory.tsybakov_likelihoodRatio_det_miss_ge
    (one_le_two.trans hm2) (P := P) hsep hlam hlamj hpStar θHat hdist_meas
  obtain ⟨q₀, hq₀⟩ := exists_eq_ciSup_of_finite (f := fun q : Fin (m + 1) ↦
    (P q).real {y : Fin n → ℝ | s ≤ dist (θHat y) (θ q)})
  rw [← hq₀] at hmiss
  let A : Set (Fin n → ℝ) := {y : Fin n → ℝ | s ≤ dist (θHat y) (θ q₀)}
  have hA : MeasurableSet A := measurableSet_le measurable_const (hdist_meas q₀)
  have hν_ae : AEStronglyMeasurable (ν q₀) (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
    (hν_mem q₀).1.contDiffOn.continuousOn.aestronglyMeasurable measurableSet_Icc
  have hν_bd : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ ν q₀ x ∧ ν q₀ x ≤ 1 := fun x hx ↦
    ⟨hh0.le.trans ((hν_mem q₀).2 x hx).1, ((hν_mem q₀).2 x hx).2⟩
  have hmul : (bumpCoreIntegral φ / 12) * δ ^ β ≤ s * (P q₀).real A := by
    have h1 : (1 / 12 : ℝ) ≤ (P q₀).real A := by linarith
    calc (bumpCoreIntegral φ / 12) * δ ^ β = s * (1 / 12) := by dsimp [s]; ring
      _ ≤ s * (P q₀).real A := mul_le_mul_of_nonneg_left h1 hs_nn
  refine ((ENNReal.ofReal_le_ofReal hmul).trans ?_).trans
    (le_iSup₂ (f := fun f (_ : f ∈ boundedHolderClass h_low β L) ↦
      lInfRiskOnUnit (speckleSampleMeasure n σ f) νHat f) (ν q₀) (hν_mem q₀))
  rw [ENNReal.ofReal_mul hs_nn, ofReal_measureReal (measure_ne_top (P q₀) A),
    ← lintegral_indicator_const hA, lInfRiskOnUnit_def]
  exact lintegral_mono fun y ↦ by
    by_cases hy : y ∈ A
    · simp only [Set.indicator_of_mem hy]
      exact (ENNReal.ofReal_le_ofReal hy).trans
        (dist_coreAvgVec_clamp_le_eLpNorm hδ_pos hmδ hν hν_ae hν_bd y)
    · simp only [Set.indicator_of_notMem hy, zero_le]

private lemma one_add_sq_sq_bounds (σ : ℝ) :
    max 1 (σ ^ 4) ≤ (1 + σ ^ 2) ^ 2 ∧ (1 + σ ^ 2) ^ 2 ≤ 4 * max 1 (σ ^ 4) := by
  refine ⟨max_le (by nlinarith [sq_nonneg σ]) (by nlinarith [sq_nonneg σ]), ?_⟩
  rcases le_or_gt (σ ^ 2) 1 with h | h <;>
    nlinarith [sq_nonneg (σ ^ 2), le_max_left (1 : ℝ) (σ ^ 4), le_max_right (1 : ℝ) (σ ^ 4)]

/-- **Non-asymptotic speckle $L^\infty$ minimax lower bound under polynomial noise growth**: for
`0 < h_low < 1`, `0 < β`, `0 < L`, and `0 < η`, there exists `c > 0` depending only on
`h_low, β, L, η` such that for every `C₀ > 0`, there exists `N₀ ≥ 4` with
`ENNReal.ofReal (c * (max 1 (σ ^ 4) * log n / n) ^ (β / (2 * β + 1))) ≤
  speckleMinimaxRiskLInf n σ h_low β L` for all `n ≥ N₀` and `σ ^ 4 ≤ C₀ * n ^ (1 - η)`. -/
theorem speckleMinimaxRiskLInf_ge_of_rpow_bound {h_low β L η : ℝ}
    (hh0 : 0 < h_low) (hh1 : h_low < 1) (hβ : 0 < β) (hL : 0 < L) (hη : 0 < η) :
    ∃ c > 0, ∀ C₀ : ℝ, 0 < C₀ → ∃ N₀ : ℕ, 4 ≤ N₀ ∧ ∀ {n : ℕ}, N₀ ≤ n → ∀ {σ : ℝ},
      σ ^ 4 ≤ C₀ * (n : ℝ) ^ (1 - η) →
      ENNReal.ofReal (c * (max 1 (σ ^ 4) * Real.log n / (n : ℝ)) ^ (β / (2 * β + 1))) ≤
        speckleMinimaxRiskLInf n σ h_low β L := by
  set η' : ℝ := min η (1 / 2)
  have hη'_pos : 0 < η' := lt_min hη (by norm_num)
  have hη'_le : η' ≤ η := min_le_left _ _
  have hη'_half : η' ≤ 1 / 2 := min_le_right _ _
  obtain ⟨c_φ, hc_φ, hφ_l2⟩ := exists_scaledBasicBump_l2NormSq_lt (β := β) hL
    (by positivity : 0 < 1 / (36 * (2 * β + 1)))
  let φ := scaledBasicBump β L c_φ
  have hφ : IsBasicFunction β (L / 2) φ := isBasicFunction_scaledBasicBump hL hc_φ
  obtain ⟨c_star, hc_pos, R_0, hR0_gt, hlb⟩ :=
    speckleMinimaxRiskLInf_ge_mul_delta_rpow hh0 hh1 hβ hφ hφ_l2
  have hcore_pos : 0 < bumpCoreIntegral φ := bumpCoreIntegral_pos hφ
  let c : ℝ := (bumpCoreIntegral φ / 12) * (η' / 2) ^ (β / (2 * β + 1))
  refine ⟨c, by positivity, fun C₀ hC₀ ↦ ?_⟩
  let K : ℝ := 4 * max 1 C₀
  have hK_pos : 0 < K := by positivity
  let R_1 : ℝ := max R_0 ((2 / c_star ^ (2 * β + 1)) ^ 2)
  let M_0 : ℝ := max K R_1
  have hM0_pos : 0 < M_0 := lt_of_lt_of_le hK_pos (le_max_left _ _)
  let N₀ : ℕ := max 4 (Nat.ceil (M_0 ^ (2 / η')))
  refine ⟨N₀, le_max_left 4 _, fun {n} hn {σ} hσ4 ↦ ?_⟩
  have hn4 : 4 ≤ n := (le_max_left 4 _).trans hn
  have hn1_nat : 1 ≤ n := by omega
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn1_nat
  have hn_pos : (0 : ℝ) < n := by positivity
  have hM0_le : M_0 ≤ (n : ℝ) ^ (η' / 2) := by
    have hceil : M_0 ^ (2 / η') ≤ (n : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right 4 _).trans hn)
    have hrp := Real.rpow_le_rpow (by positivity) hceil (by positivity : 0 ≤ η' / 2)
    rwa [← Real.rpow_mul hM0_pos.le,
      show 2 / η' * (η' / 2) = 1 by field_simp [hη'_pos.ne'], Real.rpow_one] at hrp
  have hK_le : K ≤ (n : ℝ) ^ (η' / 2) := (le_max_left _ _).trans hM0_le
  have hR1_le : R_1 ≤ (n : ℝ) ^ (η' / 2) := (le_max_right _ _).trans hM0_le
  have hden_hi : (1 + σ ^ 2) ^ 2 ≤ K * (n : ℝ) ^ (1 - η') := by
    have hpow_le : (n : ℝ) ^ (1 - η) ≤ (n : ℝ) ^ (1 - η') :=
      Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
    have h1_le_pow : 1 ≤ (n : ℝ) ^ (1 - η') := Real.one_le_rpow hn1 (by linarith)
    have hmax_le : max 1 (σ ^ 4) ≤ max 1 C₀ * (n : ℝ) ^ (1 - η') := max_le
      (one_le_mul_of_one_le_of_one_le (le_max_left _ _) h1_le_pow)
      ((hσ4.trans (mul_le_mul_of_nonneg_left hpow_le hC₀.le)).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)))
    exact (one_add_sq_sq_bounds σ).2.trans
      ((mul_le_mul_of_nonneg_left hmax_le (by norm_num)).trans_eq (by dsimp [K]; ring))
  set R := (n : ℝ) / (1 + σ ^ 2) ^ 2
  have hR_ge_pow : (n : ℝ) ^ (η' / 2) ≤ R := by
    have heq_div : (n : ℝ) / (K * (n : ℝ) ^ (1 - η')) = K⁻¹ * (n : ℝ) ^ η' := by
      calc (n : ℝ) / (K * (n : ℝ) ^ (1 - η'))
          = K⁻¹ * ((n : ℝ) ^ (1 : ℝ) / (n : ℝ) ^ (1 - η')) := by rw [Real.rpow_one]; ring
        _ = K⁻¹ * (n : ℝ) ^ η' := by rw [← Real.rpow_sub hn_pos, sub_sub_cancel]
    have h1 : K⁻¹ * (n : ℝ) ^ η' ≤ R :=
      heq_div ▸ div_le_div_of_nonneg_left hn_pos.le (by positivity : 0 < (1 + σ ^ 2) ^ 2) hden_hi
    have hsplit : (n : ℝ) ^ η' = (n : ℝ) ^ (η' / 2) * (n : ℝ) ^ (η' / 2) := by
      rw [← Real.rpow_add hn_pos, add_halves]
    have hK_mul : 1 ≤ K⁻¹ * (n : ℝ) ^ (η' / 2) := (one_le_inv_mul₀ hK_pos).mpr hK_le
    calc (n : ℝ) ^ (η' / 2) ≤ (K⁻¹ * (n : ℝ) ^ (η' / 2)) * (n : ℝ) ^ (η' / 2) :=
          le_mul_of_one_le_left (Real.rpow_nonneg hn_pos.le _) hK_mul
      _ = K⁻¹ * (n : ℝ) ^ η' := by rw [hsplit, mul_assoc]
      _ ≤ R := h1
  have hR_ge_R1 : R_1 ≤ R := hR1_le.trans hR_ge_pow
  have hR_ge_R0 : R_0 ≤ R := (le_max_left _ _).trans hR_ge_R1
  have hR_pos : 0 < R := (Real.exp_pos 1).trans (hR0_gt.trans_le hR_ge_R0)
  have hlog_nn : 0 ≤ Real.log R :=
    Real.log_nonneg ((by linarith [Real.add_one_lt_exp one_ne_zero] : 1 ≤ Real.exp 1).trans
      (hR0_gt.le.trans hR_ge_R0))
  have hδ_le_c : speckleDeltaLInf n σ β ≤ c_star := by
    have hrt_ge : 2 / c_star ^ (2 * β + 1) ≤ Real.sqrt R := by
      have hsq := Real.sqrt_le_sqrt ((le_max_right _ _).trans hR_ge_R1)
      rwa [Real.sqrt_sq (by positivity)] at hsq
    have hdiv_le : Real.log R / R ≤ c_star ^ (2 * β + 1) := by
      have hrt_pos : 0 < Real.sqrt R := Real.sqrt_pos.mpr hR_pos
      calc Real.log R / R ≤ 2 * Real.sqrt R / R :=
            div_le_div_of_nonneg_right (log_le_two_mul_sqrt hR_pos) hR_pos.le
        _ = 2 / Real.sqrt R := by
            conv_lhs => arg 2; rw [← Real.mul_self_sqrt hR_pos.le]
            field_simp [hrt_pos.ne']
        _ ≤ c_star ^ (2 * β + 1) :=
            (div_le_iff₀ hrt_pos).mpr ((div_le_iff₀ (by positivity)).mp hrt_ge |>.trans_eq
              (mul_comm _ _))
    have hrp := Real.rpow_le_rpow (div_nonneg hlog_nn hR_pos.le) hdiv_le
      (by positivity : 0 ≤ 1 / (2 * β + 1))
    rwa [← Real.rpow_mul (by positivity),
      mul_one_div_cancel (by linarith : 2 * β + 1 ≠ 0), Real.rpow_one] at hrp
  have hlogR_ge : (η' / 2) * Real.log n ≤ Real.log R := by
    have hlog := Real.log_le_log (Real.rpow_pos_of_pos hn_pos _) hR_ge_pow
    rwa [Real.log_rpow hn_pos] at hlog
  have hlogn_nn : 0 ≤ Real.log n := Real.log_natCast_nonneg n
  have hratio_ge : (η' / 2) * (max 1 (σ ^ 4) * Real.log n / (n : ℝ)) ≤ Real.log R / R := by
    have hrew : Real.log R / R = (1 + σ ^ 2) ^ 2 * Real.log R / (n : ℝ) := by
      dsimp only [R]; rw [div_div_eq_mul_div, mul_comm]
    rw [hrew, show (η' / 2) * (max 1 (σ ^ 4) * Real.log n / (n : ℝ)) =
      max 1 (σ ^ 4) * ((η' / 2) * Real.log n) / (n : ℝ) by ring]
    exact div_le_div_of_nonneg_right
      (mul_le_mul (one_add_sq_sq_bounds σ).1 hlogR_ge (by positivity) (by positivity)) hn_pos.le
  have hdelta_pow_ge : (η' / 2) ^ (β / (2 * β + 1)) *
      (max 1 (σ ^ 4) * Real.log n / (n : ℝ)) ^ (β / (2 * β + 1)) ≤
      speckleDeltaLInf n σ β ^ β := by
    have hbase_nn : 0 ≤ max 1 (σ ^ 4) * Real.log n / (n : ℝ) := by positivity
    rw [← Real.mul_rpow (by positivity) hbase_nn, speckleDeltaLInf_apply,
      ← Real.rpow_mul (div_nonneg hlog_nn hR_pos.le), one_div_mul_eq_div]
    exact Real.rpow_le_rpow (by positivity) hratio_ge (by positivity)
  refine (ENNReal.ofReal_le_ofReal ?_).trans (hlb hn1_nat hR_ge_R0 hδ_le_c)
  calc c * (max 1 (σ ^ 4) * Real.log n / (n : ℝ)) ^ (β / (2 * β + 1))
      = (bumpCoreIntegral φ / 12) * ((η' / 2) ^ (β / (2 * β + 1)) *
          (max 1 (σ ^ 4) * Real.log n / (n : ℝ)) ^ (β / (2 * β + 1))) := by dsimp [c]; ring
    _ ≤ (bumpCoreIntegral φ / 12) * speckleDeltaLInf n σ β ^ β :=
        mul_le_mul_of_nonneg_left hdelta_pow_ge (by positivity)

/-- **Asymptotic speckle $L^\infty$ minimax lower bound under `σ n ^ 4 = O(n ^ (1 - η))`**: for
`0 < h_low < 1`, `0 < β`, `0 < L`, `0 < η`, and `σ n ^ 4 = O(n ^ (1 - η))`, there exists `c > 0`
such that eventually `c * (max 1 (σ n ^ 4) * log n / n) ^ (β / (2 * β + 1)) ≤
  (speckleMinimaxRiskLInf n (σ n) h_low β L).toReal`. -/
theorem speckleMinimaxRiskLInf_lower_of_isBigO {h_low β L η : ℝ}
    (hh0 : 0 < h_low) (hh1 : h_low < 1) (hβ : 0 < β) (hL : 0 < L) (hη : 0 < η)
    {σ : ℕ → ℝ} (hσ : (fun n ↦ σ n ^ 4) =O[Filter.atTop] (fun n : ℕ ↦ (n : ℝ) ^ (1 - η))) :
    ∃ c > 0, ∀ᶠ n in Filter.atTop,
      c * (max 1 (σ n ^ 4) * Real.log n / (n : ℝ)) ^ (β / (2 * β + 1)) ≤
        (speckleMinimaxRiskLInf n (σ n) h_low β L).toReal := by
  obtain ⟨c, hc_pos, hlb⟩ := speckleMinimaxRiskLInf_ge_of_rpow_bound hh0 hh1 hβ hL hη
  obtain ⟨C₀, hC₀_pos, hbd⟩ := hσ.exists_pos
  obtain ⟨N₀, _, hN₀⟩ := hlb C₀ hC₀_pos
  refine ⟨c, hc_pos, ?_⟩
  filter_upwards [eventually_ge_atTop N₀, hbd.bound] with n hn hσb
  have hσ_le : σ n ^ 4 ≤ C₀ * (n : ℝ) ^ (1 - η) := by
    rwa [Real.norm_of_nonneg (by positivity),
      Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)] at hσb
  have hfin : speckleMinimaxRiskLInf n (σ n) h_low β L ≠ ⊤ :=
    ((speckleMinimaxRiskLInf_le_one n (σ n) hh0.le).trans_lt ENNReal.one_lt_top).ne
  have hlog_nn : 0 ≤ Real.log n := Real.log_natCast_nonneg n
  have hrate_nn : 0 ≤ (max 1 (σ n ^ 4) * Real.log n / (n : ℝ)) ^ (β / (2 * β + 1)) :=
    Real.rpow_nonneg (by positivity) _
  exact (ENNReal.toReal_ofReal (mul_nonneg hc_pos.le hrate_nn)).symm.trans_le
    (ENNReal.toReal_mono hfin (hN₀ hn hσ_le))

/-- **Asymptotic speckle $L^\infty$ minimax lower bound under `σ n ^ 4 = o(n ^ (1 - η))`**. -/
theorem speckleMinimaxRiskLInf_lower_of_isLittleO {h_low β L η : ℝ}
    (hh0 : 0 < h_low) (hh1 : h_low < 1) (hβ : 0 < β) (hL : 0 < L) (hη : 0 < η)
    {σ : ℕ → ℝ} (hσ : (fun n ↦ σ n ^ 4) =o[Filter.atTop] (fun n : ℕ ↦ (n : ℝ) ^ (1 - η))) :
    ∃ c > 0, ∀ᶠ n in Filter.atTop,
      c * (max 1 (σ n ^ 4) * Real.log n / (n : ℝ)) ^ (β / (2 * β + 1)) ≤
        (speckleMinimaxRiskLInf n (σ n) h_low β L).toReal :=
  speckleMinimaxRiskLInf_lower_of_isBigO hh0 hh1 hβ hL hη hσ.isBigO

end MinimaxLowerLInfty

/-! ### 4. Two-Sided Minimax $L^\infty$ Rate Theorems and Witness -/

section MainMinimaxTheorems

/-- **Two-sided speckle $L^\infty$ minimax risk bounds**: for `0 < h_low < 1`, `0 < β`, `0 < L`,
and `0 < η`, there exist `c > 0` and `C > 0` depending only on `h_low, β, L, η` such that for
every noise sequence `σ : ℕ → ℝ` satisfying `σ n ^ 4 = o(n ^ (1 - η))`, eventually along
`Filter.atTop`,
`c * (max 1 (σ n ^ 4) * log n / n) ^ (β / (2 * β + 1)) ≤
  (speckleMinimaxRiskLInf n (σ n) h_low β L).toReal ≤
  C * (max 1 (σ n ^ 4) * log n / n) ^ (β / (2 * β + 1))`. -/
theorem speckleMinimaxRiskLInf_bounds {h_low β L η : ℝ}
    (hh0 : 0 < h_low) (hh1 : h_low < 1) (hβ : 0 < β) (hL : 0 < L) (hη : 0 < η) :
    ∃ c > 0, ∃ C > 0, ∀ (σ : ℕ → ℝ),
      ((fun n ↦ σ n ^ 4) =o[Filter.atTop] (fun n : ℕ ↦ (n : ℝ) ^ (1 - η))) →
      ∀ᶠ n in Filter.atTop,
        c * (max 1 (σ n ^ 4) * Real.log n / (n : ℝ)) ^ (β / (2 * β + 1)) ≤
          (speckleMinimaxRiskLInf n (σ n) h_low β L).toReal ∧
        (speckleMinimaxRiskLInf n (σ n) h_low β L).toReal ≤
          C * (max 1 (σ n ^ 4) * Real.log n / (n : ℝ)) ^ (β / (2 * β + 1)) := by
  obtain ⟨c, hc_pos, hlb⟩ := speckleMinimaxRiskLInf_ge_of_rpow_bound hh0 hh1 hβ hL hη
  obtain ⟨N_hi, C, _, hC_pos, hub⟩ := speckleMinimaxRiskLInf_upper_of_le_rpow hh0 hβ hL hη
  refine ⟨c, hc_pos, C, hC_pos, fun σ hσ ↦ ?_⟩
  obtain ⟨N_lo, _, h_lo⟩ := hlb 1 zero_lt_one
  filter_upwards [eventually_ge_atTop (max N_lo N_hi), hσ.bound zero_lt_one] with n hn hσb
  have hσ_le : σ n ^ 4 ≤ (n : ℝ) ^ (1 - η) := by
    rwa [Real.norm_of_nonneg (by positivity), one_mul,
      Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)] at hσb
  have hσ_le1 : σ n ^ 4 ≤ 1 * (n : ℝ) ^ (1 - η) := by linarith
  have hfin : speckleMinimaxRiskLInf n (σ n) h_low β L ≠ ⊤ :=
    ((speckleMinimaxRiskLInf_le_one n (σ n) hh0.le).trans_lt ENNReal.one_lt_top).ne
  have hlog_nn : 0 ≤ Real.log n := Real.log_natCast_nonneg n
  have hrate_nn : 0 ≤ (max 1 (σ n ^ 4) * Real.log n / (n : ℝ)) ^ (β / (2 * β + 1)) :=
    Real.rpow_nonneg (by positivity) _
  exact ⟨(ENNReal.toReal_ofReal (mul_nonneg hc_pos.le hrate_nn)).symm.trans_le
      (ENNReal.toReal_mono hfin (h_lo ((le_max_left _ _).trans hn) hσ_le1)),
    (hub ((le_max_right _ _).trans hn) hσ_le).2⟩

/-- **Asymptotic `Θ` rate for the speckle $L^\infty$ minimax risk**: for `0 < h_low < 1`,
`0 < β`, `0 < L`, `0 < η`, and `σ n ^ 4 = o(n ^ (1 - η))`,
`(speckleMinimaxRiskLInf n (σ n) h_low β L).toReal =Θ[Filter.atTop]
  (max 1 (σ n ^ 4) * log n / n) ^ (β / (2 * β + 1))`. -/
theorem speckleMinimaxRiskLInf_isTheta {h_low β L η : ℝ}
    (hh0 : 0 < h_low) (hh1 : h_low < 1) (hβ : 0 < β) (hL : 0 < L) (hη : 0 < η)
    {σ : ℕ → ℝ} (hσ : (fun n ↦ σ n ^ 4) =o[Filter.atTop] (fun n : ℕ ↦ (n : ℝ) ^ (1 - η))) :
    (fun n : ℕ ↦ (speckleMinimaxRiskLInf n (σ n) h_low β L).toReal) =Θ[Filter.atTop]
      (fun n : ℕ ↦ (max 1 (σ n ^ 4) * Real.log n / (n : ℝ)) ^ (β / (2 * β + 1))) := by
  obtain ⟨c, hc_pos, C, _, hbd⟩ := speckleMinimaxRiskLInf_bounds hh0 hh1 hβ hL hη
  have hev := hbd σ hσ
  refine ⟨IsBigOWith.isBigO (c := C) (IsBigOWith.of_bound ?_),
      IsBigOWith.isBigO (c := c⁻¹) (IsBigOWith.of_bound ?_)⟩
  · filter_upwards [hev] with n hn
    have hlog_nn : 0 ≤ Real.log n := Real.log_natCast_nonneg n
    have hrate_nn : 0 ≤ (max 1 (σ n ^ 4) * Real.log n / (n : ℝ)) ^ (β / (2 * β + 1)) :=
      Real.rpow_nonneg (by positivity) _
    rw [Real.norm_of_nonneg ENNReal.toReal_nonneg, Real.norm_of_nonneg hrate_nn]
    exact hn.2
  · filter_upwards [hev] with n hn
    have hlog_nn : 0 ≤ Real.log n := Real.log_natCast_nonneg n
    have hrate_nn : 0 ≤ (max 1 (σ n ^ 4) * Real.log n / (n : ℝ)) ^ (β / (2 * β + 1)) :=
      Real.rpow_nonneg (by positivity) _
    rw [Real.norm_of_nonneg hrate_nn, Real.norm_of_nonneg ENNReal.toReal_nonneg]
    exact (le_inv_mul_iff₀ hc_pos).mpr hn.1

/-- Concrete intended-domain non-vacuity witness at `h_low = 1 / 4`, `β = 3 / 2`, `L = 1`,
`η = 1 / 2`, and diverging noise `σ n = (n : ℝ) ^ (1 / 16 : ℝ)`: exhibits a non-constant element
of `boundedHolderClass (1 / 4) (3 / 2) 1`, verifies `σ n ^ 4 = o(n ^ (1 - 1 / 2))`, and
instantiates `speckleMinimaxRiskLInf_isTheta`. -/
theorem speckleMinimaxRiskLInf_nonvacuity_witness :
    linearHolderWitness ∈ boundedHolderClass (1 / 4) (3 / 2) 1 ∧
      linearHolderWitness 0 ≠ linearHolderWitness 1 ∧
      ((fun n : ℕ ↦ ((n : ℝ) ^ (1 / 16 : ℝ)) ^ 4) =o[Filter.atTop]
        (fun n : ℕ ↦ (n : ℝ) ^ (1 - (1 / 2 : ℝ)))) ∧
      ((fun n : ℕ ↦
          (speckleMinimaxRiskLInf n ((n : ℝ) ^ (1 / 16 : ℝ)) (1 / 4) (3 / 2) 1).toReal)
        =Θ[Filter.atTop]
        (fun n : ℕ ↦
          (max 1 (((n : ℝ) ^ (1 / 16 : ℝ)) ^ 4) * Real.log n / (n : ℝ)) ^
            ((3 / 2 : ℝ) / (2 * (3 / 2 : ℝ) + 1)))) := by
  have hσ : (fun n : ℕ ↦ ((n : ℝ) ^ (1 / 16 : ℝ)) ^ 4) =o[Filter.atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ (1 - (1 / 2 : ℝ))) := by
    have hlim : Tendsto (fun n : ℕ ↦ ((n : ℝ) ^ (-(1 / 4 : ℝ)))) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp tendsto_natCast_atTop_atTop
    refine (Asymptotics.isLittleO_iff_tendsto' ?_).mpr ?_
    · filter_upwards [eventually_ge_atTop 1] with n hn h0
      exact absurd h0 (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) _).ne'
    · refine hlim.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      rw [← Real.rpow_natCast ((n : ℝ) ^ (1 / 16 : ℝ)) 4, ← Real.rpow_mul hn_pos.le,
        Nat.cast_ofNat, ← Real.rpow_sub hn_pos]
      congr 1; norm_num
  exact ⟨linearHolderWitness_mem_boundedHolderClass.1,
    linearHolderWitness_mem_boundedHolderClass.2, hσ,
    speckleMinimaxRiskLInf_isTheta (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) hσ⟩

end MainMinimaxTheorems

end Papers.arxiv_2409_16585

end
