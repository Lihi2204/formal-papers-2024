module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paulo M. Carvalho-Neto, Renato Fehlberg
   Júnior, "The Riemann-Liouville fractional integral in Bochner-Lebesgue spaces III",
   arXiv:2408.10180, https://arxiv.org/abs/2408.10180, DOI:
   https://doi.org/10.1016/j.jmaa.2024.129023. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2408_10180.CriticalWeakBound
public import Papers.arxiv_2408_10180.KarapetyantsRubin

import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import TauCeti.Analysis.SpecialFunctions.Pow.Integral

/-!
# Critical-Order Boundedness of the Riemann–Liouville Fractional Integral

Establishes the $L^p \to L^q$ and $L^p \to K_\gamma$ boundedness theory for the left-sided
Riemann–Liouville fractional integral $J_{t_0, t}^{1/p}$ at the critical order $\alpha = 1 / p$ on
Bochner–Lebesgue spaces $L^p(t_0, t_1; X)$ ($1 < p < \infty$):

1. **Critical $L^p \to L^q$ inequality**: proves
   $$\|J_{t_0, t}^{1/p} f\|_{L^q(t_0, t_1; X)} \le
     C(p, q) (t_1 - t_0)^{1/q} \|f\|_{L^p(t_0, t_1; X)}$$
   for all $p > 1$ and $q \ge 1$ via finite-measure layer-cake integration of the off-diagonal
   weak-$L^{pq/(p - 1)}$ tail estimate from `Papers.«arxiv-2408.10180».CriticalWeakBound`, and
   constructs the continuous linear operator
   $J_{t_0, t}^{1/p} : L^p(t_0, t_1; X) \to L^q(t_0, t_1; X)$.
2. **Boundedness into Karapetyants–Rubin spaces**: proves uniform boundedness of
   $r^{-(p - 1)/p} C(p, r) (t_1 - t_0)^{1/r}$ for $r \ge 1$ and constructs the continuous linear
   operator $J_{t_0, t}^{1/p} : L^p(t_0, t_1; X) \to K_\gamma(t_0, t_1; X)$ for all
   $\gamma \ge (p - 1) / p$.

## Main declarations

- `Papers.«arxiv-2408.10180».eLpNorm_riemannLiouvilleIntegral_inv_le`,
  `Papers.«arxiv-2408.10180».memLp_riemannLiouvilleIntegral_inv_self`,
  `Papers.«arxiv-2408.10180».norm_riemannLiouvilleIntegral_inv_lp_le`,
  `Papers.«arxiv-2408.10180».criticalRLLpToLqCLM`,
  `Papers.«arxiv-2408.10180».norm_criticalRLLpToLqCLM_apply_le`,
  `Papers.«arxiv-2408.10180».norm_criticalRLLpToLqCLM_le`: critical $L^p \to L^q$ seminorm and
  norm inequalities and bundled continuous linear operator.
- `Papers.«arxiv-2408.10180».krENorm_riemannLiouvilleIntegral_inv_le`,
  `Papers.«arxiv-2408.10180».memKR_riemannLiouvilleIntegral_inv`,
  `Papers.«arxiv-2408.10180».krNorm_riemannLiouvilleIntegral_inv_le`,
  `Papers.«arxiv-2408.10180».criticalRLToKRCLM`,
  `Papers.«arxiv-2408.10180».norm_criticalRLToKRCLM_apply_le`,
  `Papers.«arxiv-2408.10180».exists_pos_norm_criticalRLToKRCLM_le`: boundedness of
  $J_{t_0, t}^{1/p} : L^p(t_0, t_1; X) \to K_\gamma(t_0, t_1; X)$ for $\gamma \ge (p - 1) / p$.

## Source correspondence

* `main.tex` (Section 5, `\label{HL01}`, `\label{neweq0-1}`,
  `\label{neweq00}`, `\label{neweq1}`, `\label{neweq2}`, lines 538–562):
  - `Papers.«arxiv-2408.10180».eLpNorm_riemannLiouvilleIntegral_inv_le`,
    `Papers.«arxiv-2408.10180».memLp_riemannLiouvilleIntegral_inv_self`,
    `Papers.«arxiv-2408.10180».norm_riemannLiouvilleIntegral_inv_lp_le`,
    `Papers.«arxiv-2408.10180».criticalRLLpToLqCLM`,
    `Papers.«arxiv-2408.10180».norm_criticalRLLpToLqCLM_apply_le`,
    `Papers.«arxiv-2408.10180».norm_criticalRLLpToLqCLM_le`.
* `main.tex` (Section 5, `\label{final022}`, lines 606–631):
  - `Papers.«arxiv-2408.10180».krENorm_riemannLiouvilleIntegral_inv_le`,
    `Papers.«arxiv-2408.10180».memKR_riemannLiouvilleIntegral_inv`,
    `Papers.«arxiv-2408.10180».krNorm_riemannLiouvilleIntegral_inv_le`,
    `Papers.«arxiv-2408.10180».criticalRLToKRCLM`,
    `Papers.«arxiv-2408.10180».coeFn_criticalRLToKRCLM_toAEEqFun`,
    `Papers.«arxiv-2408.10180».norm_criticalRLToKRCLM_apply_le`,
    `Papers.«arxiv-2408.10180».exists_pos_norm_criticalRLToKRCLM_le`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2408_10180

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

/-! ### Layer-Cake Interpolation and Critical $L^p \to L^q$ Inequality -/

section CriticalLpToLq

private lemma eLpNorm_le_of_weak_tail
    {X : Type*} [NormedAddCommGroup X] {p q t₀ t₁ W : ℝ} {g : ℝ → X}
    (hp : 1 < p) (hq : 1 < q) (ht : t₀ < t₁) (hW : 0 ≤ W)
    (hg : AEStronglyMeasurable g (volume.restrict (Ioo t₀ t₁)))
    (htail : ∀ lam : ℝ, 0 < lam →
      (volume.restrict (Ioo t₀ t₁)) {x | ENNReal.ofReal lam < ‖g x‖ₑ} ≤
        ENNReal.ofReal ((W / lam) ^ (p * q / (p - 1)))) :
    eLpNorm g (ENNReal.ofReal q) (volume.restrict (Ioo t₀ t₁)) ≤
      ENNReal.ofReal (p ^ (1 / q) * (t₁ - t₀) ^ (1 / (p * q)) * W) := by
  set μ := volume.restrict (Ioo t₀ t₁)
  set d := t₁ - t₀
  set s := p * q / (p - 1)
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hd : 0 < d := sub_pos.mpr ht
  have hs0 : 0 < s := div_pos (mul_pos hp0 hq0) hp1
  have hsq : 0 < s - q := by
    have : s - q = q / (p - 1) := by dsimp [s]; field_simp [hp1.ne']; ring
    rw [this]; positivity
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hq0).ne'
    ENNReal.ofReal_ne_top hg, ENNReal.toReal_ofReal hq0.le]
  have hcake := TauCeti.lintegral_rpow_eq_lintegral_meas_ofReal_lt_mul μ hg.eNorm hq0
  rcases eq_or_lt_of_le hW with rfl | hW_pos
  · have hzero : ∫⁻ x, ‖g x‖ₑ ^ q ∂μ = 0 := by
      rw [hcake]
      suffices ∫⁻ lam in Ioi (0 : ℝ),
          μ {x | ENNReal.ofReal lam < ‖g x‖ₑ} * ENNReal.ofReal (lam ^ (q - 1)) = 0 by
        rw [this, mul_zero]
      refine (setLIntegral_congr_fun measurableSet_Ioi (g := 0) fun lam hlam ↦ ?_).trans (by simp)
      have ht0 := htail lam hlam
      rw [zero_div, Real.zero_rpow hs0.ne', ENNReal.ofReal_zero, nonpos_iff_eq_zero] at ht0
      rw [ht0, zero_mul, Pi.zero_apply]
    rw [hzero, ENNReal.zero_rpow_of_pos (one_div_pos.mpr hq0)]
    exact bot_le
  set lam₀ := W * d ^ (-1 / s)
  have hlam₀ : 0 < lam₀ := mul_pos hW_pos (Real.rpow_pos_of_pos hd _)
  have hsplit := (lintegral_inter_add_sdiff (μ := volume)
    (fun lam : ℝ ↦ μ {x | ENNReal.ofReal lam < ‖g x‖ₑ} * ENNReal.ofReal (lam ^ (q - 1)))
    (Ioi (0 : ℝ)) measurableSet_Iic (B := Iic lam₀)).symm
  have hset1 : Ioi (0 : ℝ) ∩ Iic lam₀ = Ioc (0 : ℝ) lam₀ := Ioi_inter_Iic
  have hset2 : Ioi (0 : ℝ) \ Iic lam₀ = Ioi lam₀ := by
    rw [Set.sdiff_eq, compl_Iic, Ioi_inter_Ioi, max_eq_right hlam₀.le]
  rw [hset1, hset2] at hsplit
  have hlow : ∫⁻ lam in Ioc (0 : ℝ) lam₀,
        μ {x | ENNReal.ofReal lam < ‖g x‖ₑ} * ENNReal.ofReal (lam ^ (q - 1)) ≤
      ENNReal.ofReal (d ^ (1 / p) * W ^ q / q) := by
    rw [← setLIntegral_congr Ioo_ae_eq_Ioc]
    have hμ_le : ∀ lam : ℝ, μ {x | ENNReal.ofReal lam < ‖g x‖ₑ} ≤ ENNReal.ofReal d := fun _ ↦
      (measure_mono (subset_univ _)).trans_eq (by simp [μ, d, Real.volume_Ioo])
    calc ∫⁻ lam in Ioo (0 : ℝ) lam₀,
          μ {x | ENNReal.ofReal lam < ‖g x‖ₑ} * ENNReal.ofReal (lam ^ (q - 1))
        ≤ ∫⁻ lam in Ioo (0 : ℝ) lam₀, ENNReal.ofReal d * ENNReal.ofReal (lam ^ (q - 1)) :=
          setLIntegral_mono (by fun_prop) fun lam _ ↦ mul_le_mul' (hμ_le lam) le_rfl
      _ = ENNReal.ofReal d * ∫⁻ lam in Ioo (0 : ℝ) lam₀, ENNReal.ofReal (lam ^ (q - 1)) :=
          lintegral_const_mul _ (by fun_prop)
      _ = ENNReal.ofReal (d ^ (1 / p) * W ^ q / q) := by
          rw [TauCeti.lintegral_ofReal_rpow_Ioo (by linarith) hlam₀.le, sub_add_cancel,
            ← ENNReal.ofReal_mul hd.le]
          congr 1
          dsimp only [lam₀]
          have hexp : 1 + -1 / s * q = 1 / p := by
            dsimp [s]; field_simp [hp0.ne', hq0.ne', hp1.ne']; ring
          rw [Real.mul_rpow hW_pos.le (by positivity), ← Real.rpow_mul hd.le]
          calc d * (W ^ q * d ^ (-1 / s * q) / q)
              = (d * d ^ (-1 / s * q)) * W ^ q / q := by ring
            _ = d ^ (1 / p) * W ^ q / q := by
                rw [← Real.rpow_one_add' hd.le (by rw [hexp]; positivity), hexp]
  have hhigh : ∫⁻ lam in Ioi lam₀,
        μ {x | ENNReal.ofReal lam < ‖g x‖ₑ} * ENNReal.ofReal (lam ^ (q - 1)) ≤
      ENNReal.ofReal (d ^ (1 / p) * W ^ q / (s - q)) := by
    calc ∫⁻ lam in Ioi lam₀,
          μ {x | ENNReal.ofReal lam < ‖g x‖ₑ} * ENNReal.ofReal (lam ^ (q - 1))
        ≤ ∫⁻ lam in Ioi lam₀,
            ENNReal.ofReal (W ^ s) * ENNReal.ofReal (lam ^ (q - 1 - s)) := by
          refine setLIntegral_mono' measurableSet_Ioi fun lam (hlam_gt : lam₀ < lam) ↦ ?_
          have hlam_pos : 0 < lam := hlam₀.trans hlam_gt
          refine (mul_le_mul' (htail lam hlam_pos) le_rfl).trans_eq ?_
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          rw [Real.div_rpow hW_pos.le hlam_pos.le, div_eq_mul_inv, mul_assoc,
            ← Real.rpow_neg hlam_pos.le, ← Real.rpow_add hlam_pos]
          congr 2; ring
      _ = ENNReal.ofReal (W ^ s) * ∫⁻ lam in Ioi lam₀, ENNReal.ofReal (lam ^ (q - 1 - s)) :=
          lintegral_const_mul _ (by fun_prop)
      _ = ENNReal.ofReal (d ^ (1 / p) * W ^ q / (s - q)) := by
          rw [TauCeti.lintegral_ofReal_rpow_Ioi_of_lt (by linarith) hlam₀,
            ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          have hqs : q - 1 - s + 1 = -(s - q) := by ring
          rw [hqs]
          dsimp only [lam₀]
          rw [Real.mul_rpow hW_pos.le (by positivity), ← Real.rpow_mul hd.le]
          have hW_pow : W ^ s * W ^ (-(s - q)) = W ^ q := by
            rw [← Real.rpow_add hW_pos]; congr 1; ring
          have hd_exp : -1 / s * -(s - q) = 1 / p := by
            dsimp [s]; field_simp [hp0.ne', hq0.ne', hp1.ne']; ring
          rw [hd_exp]
          calc W ^ s * (-(W ^ (-(s - q)) * d ^ (1 / p)) / -(s - q))
              = d ^ (1 / p) * (W ^ s * W ^ (-(s - q))) / (s - q) := by
                field_simp [hsq.ne']
            _ = d ^ (1 / p) * W ^ q / (s - q) := by rw [hW_pow]
  have hint_le : ∫⁻ x, ‖g x‖ₑ ^ q ∂μ ≤ ENNReal.ofReal (p * d ^ (1 / p) * W ^ q) := by
    rw [hcake, hsplit]
    calc ENNReal.ofReal q *
            ((∫⁻ lam in Ioc (0 : ℝ) lam₀,
              μ {x | ENNReal.ofReal lam < ‖g x‖ₑ} * ENNReal.ofReal (lam ^ (q - 1))) +
              ∫⁻ lam in Ioi lam₀,
                μ {x | ENNReal.ofReal lam < ‖g x‖ₑ} * ENNReal.ofReal (lam ^ (q - 1)))
        ≤ ENNReal.ofReal q *
            (ENNReal.ofReal (d ^ (1 / p) * W ^ q / q) +
              ENNReal.ofReal (d ^ (1 / p) * W ^ q / (s - q))) :=
          mul_le_mul' le_rfl (add_le_add hlow hhigh)
      _ = ENNReal.ofReal (p * d ^ (1 / p) * W ^ q) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul hq0.le]
          congr 1
          have hsum : q * (1 / q + 1 / (s - q)) = p := by
            dsimp [s]; field_simp [hp0.ne', hq0.ne', hp1.ne', hsq.ne']; ring
          calc q * (d ^ (1 / p) * W ^ q / q + d ^ (1 / p) * W ^ q / (s - q))
              = (q * (1 / q + 1 / (s - q))) * d ^ (1 / p) * W ^ q := by ring
            _ = p * d ^ (1 / p) * W ^ q := by rw [hsum]
  refine (ENNReal.rpow_le_rpow hint_le (by positivity)).trans_eq ?_
  rw [ENNReal.ofReal_rpow_of_pos (by positivity), Real.mul_rpow (by positivity) (by positivity),
    Real.mul_rpow hp0.le (by positivity), ← Real.rpow_mul hd.le, ← Real.rpow_mul hW_pos.le,
    mul_one_div_cancel hq0.ne', Real.rpow_one, one_div_mul_one_div]

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Critical $L^p \to L^q$ inequality in extended nonnegative seminorm: for $p > 1$, $q \ge 1$,
$t_0 \le t_1$, and $f \in L^p(t_0, t_1; X)$,
$$\|J_{t_0, t}^{1/p} f\|_{L^q(t_0, t_1; X)} \le
  C(p, q) (t_1 - t_0)^{1/q} \|f\|_{L^p(t_0, t_1; X)}.$$ -/
theorem eLpNorm_riemannLiouvilleIntegral_inv_le {p q t₀ t₁ : ℝ} {f : ℝ → X}
    (hp : 1 < p) (hq : 1 ≤ q) (ht : t₀ ≤ t₁)
    (hf : MemLp f (ENNReal.ofReal p) (volume.restrict (Ioo t₀ t₁))) :
    eLpNorm (riemannLiouvilleIntegral (1 / p) t₀ f) (ENNReal.ofReal q)
        (volume.restrict (Ioo t₀ t₁)) ≤
      ENNReal.ofReal (criticalRLConst p q * (t₁ - t₀) ^ (1 / q)) *
        eLpNorm f (ENNReal.ofReal p) (volume.restrict (Ioo t₀ t₁)) := by
  set μ := volume.restrict (Ioo t₀ t₁)
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hq0 : 0 < q := zero_lt_one.trans_le hq
  rcases eq_or_lt_of_le ht with rfl | ht_lt
  · have hμ0 : μ = 0 := by simp [μ]
    simp [hμ0]
  have hd : 0 < t₁ - t₀ := sub_pos.mpr ht_lt
  have : Fact (volume (Ioo t₀ t₁) < ∞) := ⟨measure_Ioo_lt_top⟩
  rcases eq_or_lt_of_le hq with rfl | hq1
  · rw [ENNReal.ofReal_one, div_one, Real.rpow_one]
    have hcomp := eLpNorm_le_eLpNorm_mul_rpow_measure_univ_of_pos
      (μ := μ) (f := f) (p := 1) (q := ENNReal.ofReal p)
      (ENNReal.one_le_ofReal.mpr hp.le) zero_lt_one
    have hμ_univ : μ univ = ENNReal.ofReal (t₁ - t₀) := by simp [μ, Real.volume_Ioo]
    have hf1 : MemLp f 1 μ := hf.mono_exponent (ENNReal.one_le_ofReal.mpr hp.le)
    have hrl1 := eLpNorm_riemannLiouvilleIntegral_le (one_div_pos.mpr hp0) le_rfl ht_lt.le hf1
    have hG : 0 < Real.Gamma (1 / p) := Real.Gamma_pos_of_pos (one_div_pos.mpr hp0)
    have hp_le_const : p / Real.Gamma (1 / p) ≤ criticalRLConst p 1 := by
      rw [criticalRLConst_one_right hp0.ne']
      have hexp : 1 ≤ 2 - 1 / p := by
        have : 1 / p < 1 := (div_lt_one hp0).mpr hp
        linarith
      have hp_pow : p ≤ p ^ (2 - 1 / p) := by
        simpa using Real.rpow_le_rpow_of_exponent_le hp.le hexp
      have hp_pow2 : p ≤ 2 * p ^ (2 - 1 / p) := by
        linarith [Real.rpow_pos_of_pos hp0 (2 - 1 / p)]
      exact div_le_div_of_nonneg_right hp_pow2 hG.le
    calc eLpNorm (riemannLiouvilleIntegral (1 / p) t₀ f) 1 μ
        ≤ ENNReal.ofReal ((t₁ - t₀) ^ (1 / p) / Real.Gamma (1 / p + 1)) * eLpNorm f 1 μ := hrl1
      _ ≤ ENNReal.ofReal ((t₁ - t₀) ^ (1 / p) / Real.Gamma (1 / p + 1)) *
            (eLpNorm f (ENNReal.ofReal p) μ * (μ univ) ^ ((1 : ℝ) / (1 : ℝ≥0∞).toReal -
              1 / (ENNReal.ofReal p).toReal)) := by
          gcongr
      _ = ENNReal.ofReal (p / Real.Gamma (1 / p) * (t₁ - t₀)) * eLpNorm f (ENNReal.ofReal p) μ := by
          rw [hμ_univ, ENNReal.toReal_one, div_one, ENNReal.toReal_ofReal hp0.le,
            ENNReal.ofReal_rpow_of_pos hd]
          rw [mul_comm (eLpNorm f (ENNReal.ofReal p) μ), ← mul_assoc,
            ← ENNReal.ofReal_mul (by positivity)]
          congr 2
          rw [Real.Gamma_add_one (one_div_pos.mpr hp0).ne', div_mul_eq_mul_div,
            ← Real.rpow_add hd, add_sub_cancel, Real.rpow_one]
          field_simp [hp0.ne', hG.ne']
      _ ≤ ENNReal.ofReal (criticalRLConst p 1 * (t₁ - t₀)) * eLpNorm f (ENNReal.ofReal p) μ := by
          gcongr
  · set r := p * q / (p + q - 1)
    have hpq : 0 < p + q - 1 := by linarith
    have hr1 : 1 < r := by dsimp [r]; rw [one_lt_div hpq]; nlinarith
    have hr_pos : 0 < r := zero_lt_one.trans hr1
    have hr_lt_p : r < p := by
      dsimp [r]; rw [div_lt_iff₀ hpq]; nlinarith
    have hr_le_p_enn : ENNReal.ofReal r ≤ ENNReal.ofReal p := ENNReal.ofReal_le_ofReal hr_lt_p.le
    have hfr : MemLp f (ENNReal.ofReal r) μ := hf.mono_exponent hr_le_p_enn
    have hJ_meas : AEStronglyMeasurable (riemannLiouvilleIntegral (1 / p) t₀ f) μ :=
      (memLp_riemannLiouvilleIntegral (one_div_pos.mpr hp0)
        (ENNReal.one_le_ofReal.mpr hp.le) hf).aestronglyMeasurable
    set Nr := (eLpNorm f (ENNReal.ofReal r) μ).toReal
    set W := criticalRLWeakFactor p q * Nr
    have hW_nn : 0 ≤ W := mul_nonneg (criticalRLWeakFactor_pos hp hq1).le ENNReal.toReal_nonneg
    have htail : ∀ lam : ℝ, 0 < lam →
        μ {x | ENNReal.ofReal lam < ‖riemannLiouvilleIntegral (1 / p) t₀ f x‖ₑ} ≤
          ENNReal.ofReal ((W / lam) ^ (p * q / (p - 1))) := by
      intro lam hlam
      have h := measure_lt_enorm_riemannLiouvilleIntegral_inv_le hp hq1 hlam hfr
      simpa only [criticalRLWeakFactor_def, Nr, W, r, μ] using h
    have hLq := eLpNorm_le_of_weak_tail hp hq1 ht_lt hW_nn hJ_meas htail
    have hNr_le : Nr ≤
        (t₁ - t₀) ^ ((p - 1) / (p * q)) * (eLpNorm f (ENNReal.ofReal p) μ).toReal := by
      have hcomp := eLpNorm_le_eLpNorm_mul_rpow_measure_univ_of_pos
        (μ := μ) (f := f) hr_le_p_enn (ENNReal.ofReal_pos.mpr hr_pos)
      have hμ_univ : μ univ = ENNReal.ofReal (t₁ - t₀) := by simp [μ, Real.volume_Ioo]
      rw [hμ_univ, ENNReal.toReal_ofReal hr_pos.le, ENNReal.toReal_ofReal hp0.le,
        ENNReal.ofReal_rpow_of_pos hd] at hcomp
      have hexp : 1 / r - 1 / p = (p - 1) / (p * q) := by
        dsimp [r]; field_simp [hp0.ne', hq0.ne', hpq.ne']; ring
      rw [hexp] at hcomp
      have hfin : eLpNorm f (ENNReal.ofReal p) μ *
          ENNReal.ofReal ((t₁ - t₀) ^ ((p - 1) / (p * q))) ≠ ⊤ :=
        ENNReal.mul_ne_top hf.eLpNorm_ne_top ENNReal.ofReal_ne_top
      have htr := ENNReal.toReal_mono hfin hcomp
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), mul_comm] at htr
      exact htr
    refine hLq.trans ?_
    have heq_f : eLpNorm f (ENNReal.ofReal p) μ =
        ENNReal.ofReal (eLpNorm f (ENNReal.ofReal p) μ).toReal :=
      (ENNReal.ofReal_toReal hf.eLpNorm_ne_top).symm
    have hconst_nn : 0 ≤ criticalRLConst p q * (t₁ - t₀) ^ (1 / q) :=
      mul_nonneg (criticalRLConst_pos hp hq).le (Real.rpow_nonneg hd.le _)
    rw [heq_f, ← ENNReal.ofReal_mul hconst_nn]
    refine ENNReal.ofReal_le_ofReal ?_
    calc p ^ (1 / q) * (t₁ - t₀) ^ (1 / (p * q)) * W
        = p ^ (1 / q) * criticalRLWeakFactor p q * (t₁ - t₀) ^ (1 / (p * q)) * Nr := by
          dsimp [W]; ring
      _ ≤ p ^ (1 / q) * criticalRLWeakFactor p q * (t₁ - t₀) ^ (1 / (p * q)) *
            ((t₁ - t₀) ^ ((p - 1) / (p * q)) * (eLpNorm f (ENNReal.ofReal p) μ).toReal) := by
          have hpos_c : 0 ≤ p ^ (1 / q) * criticalRLWeakFactor p q * (t₁ - t₀) ^ (1 / (p * q)) := by
            have := criticalRLWeakFactor_pos hp hq1; positivity
          exact mul_le_mul_of_nonneg_left hNr_le hpos_c
      _ = criticalRLConst p q * (t₁ - t₀) ^ (1 / q) *
            (eLpNorm f (ENNReal.ofReal p) μ).toReal := by
          rw [p_rpow_inv_mul_criticalRLWeakFactor hp hq1]
          have hd_pow : (t₁ - t₀) ^ (1 / (p * q)) * (t₁ - t₀) ^ ((p - 1) / (p * q)) =
              (t₁ - t₀) ^ (1 / q) := by
            rw [← Real.rpow_add hd]
            congr 1; field_simp [hp0.ne', hq0.ne']; ring
          calc criticalRLConst p q * (t₁ - t₀) ^ (1 / (p * q)) *
                ((t₁ - t₀) ^ ((p - 1) / (p * q)) * (eLpNorm f (ENNReal.ofReal p) μ).toReal)
              = criticalRLConst p q *
                  ((t₁ - t₀) ^ (1 / (p * q)) * (t₁ - t₀) ^ ((p - 1) / (p * q))) *
                  (eLpNorm f (ENNReal.ofReal p) μ).toReal := by ring
            _ = criticalRLConst p q * (t₁ - t₀) ^ (1 / q) *
                  (eLpNorm f (ENNReal.ofReal p) μ).toReal := by rw [hd_pow]

/-- For $p > 1$, $q \ge 1$, and $f \in L^p(t_0, t_1; X)$, the critical Riemann–Liouville fractional
integral $J_{t_0, t}^{1/p} f$ belongs to $L^q(t_0, t_1; X)$. -/
theorem memLp_riemannLiouvilleIntegral_inv_self {p q t₀ t₁ : ℝ} {f : ℝ → X}
    (hp : 1 < p) (hq : 1 ≤ q)
    (hf : MemLp f (ENNReal.ofReal p) (volume.restrict (Ioo t₀ t₁))) :
    MemLp (riemannLiouvilleIntegral (1 / p) t₀ f) (ENNReal.ofReal q)
      (volume.restrict (Ioo t₀ t₁)) := by
  rw [memLp_iff]
  rcases le_or_gt t₁ t₀ with hle | hlt
  · simp [Ioo_eq_empty_of_le hle]
  · exact (eLpNorm_riemannLiouvilleIntegral_inv_le hp hq hlt.le hf).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf)

/-- Critical $L^p \to L^q$ norm bound on `Lp` elements: for $p > 1$, $q \ge 1$, $t_0 \le t_1$, and
$f \in L^p(t_0, t_1; X)$,
$$\|J_{t_0, t}^{1/p} f\|_{L^q(t_0, t_1; X)} \le
  C(p, q) (t_1 - t_0)^{1/q} \|f\|_{L^p(t_0, t_1; X)}.$$ -/
theorem norm_riemannLiouvilleIntegral_inv_lp_le {p q t₀ t₁ : ℝ}
    (hp : 1 < p) (hq : 1 ≤ q) (ht : t₀ ≤ t₁)
    (f : Lp X (ENNReal.ofReal p) (volume.restrict (Ioo t₀ t₁))) :
    ‖(memLp_riemannLiouvilleIntegral_inv_self hp hq (Lp.memLp f)).toLp
        (riemannLiouvilleIntegral (1 / p) t₀ (⇑f))‖ ≤
      criticalRLConst p q * (t₁ - t₀) ^ (1 / q) * ‖f‖ := by
  rw [Lp.norm_toLp, Lp.norm_def]
  have hbound := eLpNorm_riemannLiouvilleIntegral_inv_le hp hq ht (Lp.memLp f)
  have hfin : ENNReal.ofReal (criticalRLConst p q * (t₁ - t₀) ^ (1 / q)) *
      eLpNorm (⇑f) (ENNReal.ofReal p) (volume.restrict (Ioo t₀ t₁)) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top f)
  have hc_nn : 0 ≤ criticalRLConst p q * (t₁ - t₀) ^ (1 / q) :=
    mul_nonneg (criticalRLConst_pos hp hq).le (Real.rpow_nonneg (sub_nonneg.mpr ht) _)
  refine (ENNReal.toReal_mono hfin hbound).trans_eq ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hc_nn]

variable (X) in
/-- Bundled continuous $\mathbb{R}$-linear critical Riemann–Liouville fractional integral operator
$J_{t_0, t}^{1/p} : L^p(t_0, t_1; X) \to L^q(t_0, t_1; X)$ for $p > 1$ and $q \ge 1$. -/
noncomputable def criticalRLLpToLqCLM {p q : ℝ} (hp : 1 < p) (hq : 1 ≤ q)
    [Fact (1 ≤ ENNReal.ofReal p)] [Fact (1 ≤ ENNReal.ofReal q)] (t₀ t₁ : ℝ) :
    Lp X (ENNReal.ofReal p) (volume.restrict (Ioo t₀ t₁)) →L[ℝ]
      Lp X (ENNReal.ofReal q) (volume.restrict (Ioo t₀ t₁)) :=
  have : Fact (volume (Ioo t₀ t₁) < ∞) := ⟨measure_Ioo_lt_top⟩
  LinearMap.mkContinuous
    { toFun := fun f ↦ (memLp_riemannLiouvilleIntegral_inv_self hp hq (Lp.memLp f)).toLp
        (riemannLiouvilleIntegral (1 / p) t₀ (⇑f))
      map_add' := fun f g ↦ by
        apply Lp.ext
        have hα : 0 < 1 / p := one_div_pos.mpr (zero_lt_one.trans hp)
        have hf_int : IntegrableOn (⇑f) (Ioo t₀ t₁) :=
          memLp_one_iff_integrable.mp ((Lp.memLp f).mono_exponent Fact.out)
        have hg_int : IntegrableOn (⇑g) (Ioo t₀ t₁) :=
          memLp_one_iff_integrable.mp ((Lp.memLp g).mono_exponent Fact.out)
        have hsum : riemannLiouvilleIntegral (1 / p) t₀ (⇑f + ⇑g) =ᵐ[volume.restrict (Ioo t₀ t₁)]
            riemannLiouvilleIntegral (1 / p) t₀ (⇑f) +
              riemannLiouvilleIntegral (1 / p) t₀ (⇑g) := by
          filter_upwards [ae_riemannLiouvilleIntegrable hα hf_int,
            ae_riemannLiouvilleIntegrable hα hg_int] with _ hfx hgx
          exact riemannLiouvilleIntegral_add hfx hgx
        refine (MemLp.coeFn_toLp _).trans ?_
        refine ((riemannLiouvilleIntegral_ae_eq_of_ae_eq (Lp.coeFn_add f g)).trans hsum).trans ?_
        exact ((MemLp.coeFn_toLp _).add (MemLp.coeFn_toLp _)).symm.trans (Lp.coeFn_add _ _).symm
      map_smul' := fun c f ↦ by
        apply Lp.ext
        simp only [RingHom.id_apply]
        have hsmul : riemannLiouvilleIntegral (1 / p) t₀ (c • ⇑f) =
            c • riemannLiouvilleIntegral (1 / p) t₀ (⇑f) :=
          funext (riemannLiouvilleIntegral_const_smul (1 / p) t₀ c (⇑f))
        refine (MemLp.coeFn_toLp _).trans ?_
        refine ((riemannLiouvilleIntegral_ae_eq_of_ae_eq (Lp.coeFn_smul c f)).trans
          (EventuallyEq.of_eq hsmul)).trans ?_
        exact ((MemLp.coeFn_toLp _).const_smul c).symm.trans (Lp.coeFn_smul c _).symm }
    (criticalRLConst p q * (max 0 (t₁ - t₀)) ^ (1 / q))
    (fun f ↦ by
      change ‖(memLp_riemannLiouvilleIntegral_inv_self hp hq (Lp.memLp f)).toLp
        (riemannLiouvilleIntegral (1 / p) t₀ (⇑f))‖ ≤ _
      rcases le_or_gt t₁ t₀ with hle | hlt
      · have h0 : volume.restrict (Ioo t₀ t₁) = 0 := by simp [Ioo_eq_empty_of_le hle]
        simp only [Lp.norm_toLp, h0, eLpNorm_measure_zero, ENNReal.toReal_zero]
        exact mul_nonneg (mul_nonneg (criticalRLConst_pos hp hq).le
          (Real.rpow_nonneg (le_max_left _ _) _)) (norm_nonneg _)
      · rw [max_eq_right (sub_nonneg.mpr hlt.le)]
        exact norm_riemannLiouvilleIntegral_inv_lp_le hp hq hlt.le f)

@[simp, grind =]
theorem criticalRLLpToLqCLM_apply {p q : ℝ} (hp : 1 < p) (hq : 1 ≤ q)
    [Fact (1 ≤ ENNReal.ofReal p)] [Fact (1 ≤ ENNReal.ofReal q)] (t₀ t₁ : ℝ)
    (f : Lp X (ENNReal.ofReal p) (volume.restrict (Ioo t₀ t₁))) :
    criticalRLLpToLqCLM X hp hq t₀ t₁ f =
      (memLp_riemannLiouvilleIntegral_inv_self hp hq (Lp.memLp f)).toLp
        (riemannLiouvilleIntegral (1 / p) t₀ (⇑f)) := by
  rw [criticalRLLpToLqCLM]; rfl

/-- `criticalRLLpToLqCLM X hp hq t₀ t₁ f` is represented almost everywhere on $(t_0, t_1)$ by
`MeasureTheory.riemannLiouvilleIntegral (1 / p) t₀ (⇑f)`. -/
theorem coeFn_criticalRLLpToLqCLM {p q : ℝ} (hp : 1 < p) (hq : 1 ≤ q)
    [Fact (1 ≤ ENNReal.ofReal p)] [Fact (1 ≤ ENNReal.ofReal q)] {t₀ t₁ : ℝ}
    (f : Lp X (ENNReal.ofReal p) (volume.restrict (Ioo t₀ t₁))) :
    ⇑(criticalRLLpToLqCLM X hp hq t₀ t₁ f) =ᵐ[volume.restrict (Ioo t₀ t₁)]
      riemannLiouvilleIntegral (1 / p) t₀ (⇑f) := by
  rw [criticalRLLpToLqCLM_apply]
  exact MemLp.coeFn_toLp _

/-- Pointwise $L^p \to L^q$ bound for `criticalRLLpToLqCLM`: for $p > 1$, $q \ge 1$, and
$t_0 \le t_1$,
$\|J_{t_0, t}^{1/p} f\|_{L^q(t_0, t_1; X)} \le C(p, q)(t_1 - t_0)^{1/q} \|f\|_{L^p(t_0, t_1; X)}$.
-/
theorem norm_criticalRLLpToLqCLM_apply_le {p q t₀ t₁ : ℝ} (hp : 1 < p) (hq : 1 ≤ q)
    [Fact (1 ≤ ENNReal.ofReal p)] [Fact (1 ≤ ENNReal.ofReal q)] (ht : t₀ ≤ t₁)
    (f : Lp X (ENNReal.ofReal p) (volume.restrict (Ioo t₀ t₁))) :
    ‖criticalRLLpToLqCLM X hp hq t₀ t₁ f‖ ≤
      criticalRLConst p q * (t₁ - t₀) ^ (1 / q) * ‖f‖ := by
  rw [criticalRLLpToLqCLM_apply]
  exact norm_riemannLiouvilleIntegral_inv_lp_le hp hq ht f

/-- Operator-norm bound $\|J_{t_0, t}^{1/p}\|_{\mathcal{L}(L^p, L^q)} \le
C(p, q)(t_1 - t_0)^{1/q}$ for $p > 1$, $q \ge 1$, and $t_0 \le t_1$. -/
theorem norm_criticalRLLpToLqCLM_le {p q t₀ t₁ : ℝ} (hp : 1 < p) (hq : 1 ≤ q)
    [Fact (1 ≤ ENNReal.ofReal p)] [Fact (1 ≤ ENNReal.ofReal q)] (ht : t₀ ≤ t₁) :
    ‖criticalRLLpToLqCLM X hp hq t₀ t₁‖ ≤ criticalRLConst p q * (t₁ - t₀) ^ (1 / q) :=
  ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg (criticalRLConst_pos hp hq).le (Real.rpow_nonneg (sub_nonneg.mpr ht) _))
    (norm_criticalRLLpToLqCLM_apply_le hp hq ht)

end CriticalLpToLq

/-! ### Boundedness into Karapetyants–Rubin Spaces $K_\gamma(t_0, t_1; X)$ -/

section CriticalKR

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

private lemma rpow_neg_one_sub_inv_mul_criticalRLConst_le {p r : ℝ} (hp : 1 < p) (hr : 1 ≤ r) :
    r ^ (-(p - 1) / p) * criticalRLConst p r ≤ 2 * p ^ 2 / Real.Gamma (1 / p) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  have hpr : 0 < p + r - 1 := by linarith
  have hG : 0 < Real.Gamma (1 / p) := Real.Gamma_pos_of_pos (one_div_pos.mpr hp0)
  have hp_exp_le : (p + p / r - 1 / r) / (p + r - 1) ≤ 2 := by
    rw [div_le_iff₀ hpr]
    have h1 : p / r ≤ p := div_le_self hp0.le hr
    linarith [one_div_pos.mpr hr0]
  have hp_pow_le : p ^ ((p + p / r - 1 / r) / (p + r - 1)) ≤ p ^ 2 := by
    calc p ^ ((p + p / r - 1 / r) / (p + r - 1))
        ≤ p ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hp.le hp_exp_le
      _ = p ^ 2 := by norm_cast
  have hr_factor_le : r ^ (-(p - 1) / p) *
      (r - 1) ^ ((r - 1) * (1 - 1 / p) / (p + r - 1)) ≤ 1 := by
    rcases eq_or_lt_of_le hr with rfl | hr1
    · simp
    · have hr1_pos : 0 < r - 1 := sub_pos.mpr hr1
      have hsub_le : r - 1 ≤ r := by linarith
      have hexp_nn : 0 ≤ (r - 1) * (1 - 1 / p) / (p + r - 1) := by
        have h1p : 0 < 1 - 1 / p := sub_pos.mpr ((div_lt_one hp0).mpr hp)
        positivity
      have h1 : (r - 1) ^ ((r - 1) * (1 - 1 / p) / (p + r - 1)) ≤
          r ^ ((r - 1) * (1 - 1 / p) / (p + r - 1)) :=
        Real.rpow_le_rpow hr1_pos.le hsub_le hexp_nn
      have h2 : r ^ (-(p - 1) / p) * r ^ ((r - 1) * (1 - 1 / p) / (p + r - 1)) ≤ 1 := by
        rw [← Real.rpow_add hr0]
        have hsum_le : -(p - 1) / p + (r - 1) * (1 - 1 / p) / (p + r - 1) ≤ 0 := by
          have : -(p - 1) / p + (r - 1) * (1 - 1 / p) / (p + r - 1) =
              -(p - 1) / (p + r - 1) := by
            field_simp [hp0.ne', hpr.ne']; ring
          rw [this]
          exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hp1.le) hpr.le
        exact (Real.rpow_le_rpow_of_exponent_le hr hsum_le).trans_eq (Real.rpow_zero r)
      exact (mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hr0.le _)).trans h2
  rw [criticalRLConst_def]
  calc r ^ (-(p - 1) / p) *
        (2 * p ^ ((p + p / r - 1 / r) / (p + r - 1)) *
          (r - 1) ^ ((r - 1) * (1 - 1 / p) / (p + r - 1)) / Real.Gamma (1 / p))
      = (2 * p ^ ((p + p / r - 1 / r) / (p + r - 1)) / Real.Gamma (1 / p)) *
          (r ^ (-(p - 1) / p) * (r - 1) ^ ((r - 1) * (1 - 1 / p) / (p + r - 1))) := by ring
    _ ≤ (2 * p ^ 2 / Real.Gamma (1 / p)) * 1 := by
        apply mul_le_mul
        · gcongr
        · exact hr_factor_le
        · positivity
        · positivity
    _ = 2 * p ^ 2 / Real.Gamma (1 / p) := mul_one _

/-- Uniform $K_\gamma$ bound in extended nonnegative seminorm: for $p > 1$,
$\gamma \ge (p - 1) / p$, $t_0 \le t_1$, and $f \in L^p(t_0, t_1; X)$,
$$\|J_{t_0, t}^{1/p} f\|_{K_\gamma(t_0, t_1; X)} \le
  \frac{2 p^2 \max(1, t_1 - t_0)}{\Gamma(1/p)} \|f\|_{L^p(t_0, t_1; X)}.$$ -/
theorem krENorm_riemannLiouvilleIntegral_inv_le {p γ t₀ t₁ : ℝ} {f : ℝ → X}
    (hp : 1 < p) (hγ : (p - 1) / p ≤ γ) (ht : t₀ ≤ t₁)
    (hf : MemLp f (ENNReal.ofReal p) (volume.restrict (Ioo t₀ t₁))) :
    krENorm γ t₀ t₁ (riemannLiouvilleIntegral (1 / p) t₀ f) ≤
      ENNReal.ofReal (2 * p ^ 2 * max 1 (t₁ - t₀) / Real.Gamma (1 / p)) *
        eLpNorm f (ENNReal.ofReal p) (volume.restrict (Ioo t₀ t₁)) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hG : 0 < Real.Gamma (1 / p) := Real.Gamma_pos_of_pos (one_div_pos.mpr hp0)
  have hM1 : 1 ≤ max 1 (t₁ - t₀) := le_max_left _ _
  have hγ_pos : 0 ≤ (p - 1) / p := div_nonneg (sub_pos.mpr hp).le hp0.le
  refine (krENorm_mono_right hγ t₀ t₁ _).trans ?_
  rw [krENorm_le_iff]
  intro r hr
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  have h_inv := eLpNorm_riemannLiouvilleIntegral_inv_le hp hr ht hf
  have hconst_nn : 0 ≤ criticalRLConst p r * (t₁ - t₀) ^ (1 / r) :=
    mul_nonneg (criticalRLConst_pos hp hr).le (Real.rpow_nonneg (sub_nonneg.mpr ht) _)
  have hlen_le : (t₁ - t₀) ^ (1 / r) ≤ max 1 (t₁ - t₀) := by
    calc (t₁ - t₀) ^ (1 / r) ≤ (max 1 (t₁ - t₀)) ^ (1 / r) :=
          Real.rpow_le_rpow (sub_nonneg.mpr ht) (le_max_right _ _) (by positivity)
      _ ≤ (max 1 (t₁ - t₀)) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hM1 (div_le_one_of_le₀ hr hr0.le)
      _ = max 1 (t₁ - t₀) := Real.rpow_one _
  have hr_neg : -((p - 1) / p) = -(p - 1) / p := by ring
  calc ENNReal.ofReal (r ^ (-((p - 1) / p))) *
        eLpNorm (riemannLiouvilleIntegral (1 / p) t₀ f) (ENNReal.ofReal r)
          (volume.restrict (Ioo t₀ t₁))
      ≤ ENNReal.ofReal (r ^ (-((p - 1) / p))) *
          (ENNReal.ofReal (criticalRLConst p r * (t₁ - t₀) ^ (1 / r)) *
            eLpNorm f (ENNReal.ofReal p) (volume.restrict (Ioo t₀ t₁))) :=
        mul_le_mul' le_rfl h_inv
    _ = ENNReal.ofReal (r ^ (-(p - 1) / p) * criticalRLConst p r * (t₁ - t₀) ^ (1 / r)) *
          eLpNorm f (ENNReal.ofReal p) (volume.restrict (Ioo t₀ t₁)) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg hr0.le _), hr_neg, mul_assoc]
    _ ≤ ENNReal.ofReal (2 * p ^ 2 * max 1 (t₁ - t₀) / Real.Gamma (1 / p)) *
          eLpNorm f (ENNReal.ofReal p) (volume.restrict (Ioo t₀ t₁)) := by
        refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
        have h1 := rpow_neg_one_sub_inv_mul_criticalRLConst_le hp hr
        calc r ^ (-(p - 1) / p) * criticalRLConst p r * (t₁ - t₀) ^ (1 / r)
            ≤ (2 * p ^ 2 / Real.Gamma (1 / p)) * max 1 (t₁ - t₀) :=
              mul_le_mul h1 hlen_le (Real.rpow_nonneg (sub_nonneg.mpr ht) _) (by positivity)
          _ = 2 * p ^ 2 * max 1 (t₁ - t₀) / Real.Gamma (1 / p) := by ring

/-- For $p > 1$, $\gamma \ge (p - 1) / p$, and $f \in L^p(t_0, t_1; X)$, the critical
Riemann–Liouville fractional integral $J_{t_0, t}^{1/p} f$ belongs to $K_\gamma(t_0, t_1; X)$. -/
theorem memKR_riemannLiouvilleIntegral_inv {p γ t₀ t₁ : ℝ} {f : ℝ → X}
    (hp : 1 < p) (hγ : (p - 1) / p ≤ γ)
    (hf : MemLp f (ENNReal.ofReal p) (volume.restrict (Ioo t₀ t₁))) :
    MemKR γ t₀ t₁ (riemannLiouvilleIntegral (1 / p) t₀ f) := by
  rw [memKR_iff_krENorm_lt_top]
  rcases le_or_gt t₁ t₀ with hle | hlt
  · have hμ0 : volume.restrict (Ioo t₀ t₁) = 0 := by simp [Ioo_eq_empty_of_le hle]
    simp [krENorm_def, hμ0]
  · exact (krENorm_riemannLiouvilleIntegral_inv_le hp hγ hlt.le hf).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf.eLpNorm_lt_top)

/-- Real $K_\gamma$ norm bound for the critical Riemann–Liouville fractional integral: for $p > 1$,
$\gamma \ge (p - 1) / p$, $t_0 \le t_1$, and $f \in L^p(t_0, t_1; X)$,
$$\|J_{t_0, t}^{1/p} f\|_{K_\gamma(t_0, t_1; X)} \le
  \frac{2 p^2 \max(1, t_1 - t_0)}{\Gamma(1/p)} \|f\|_{L^p(t_0, t_1; X)}.$$ -/
theorem krNorm_riemannLiouvilleIntegral_inv_le {p γ t₀ t₁ : ℝ}
    (hp : 1 < p) (hγ : (p - 1) / p ≤ γ) (ht : t₀ ≤ t₁)
    (f : Lp X (ENNReal.ofReal p) (volume.restrict (Ioo t₀ t₁))) :
    krNorm γ t₀ t₁ (riemannLiouvilleIntegral (1 / p) t₀ (⇑f)) ≤
      (2 * p ^ 2 * max 1 (t₁ - t₀) / Real.Gamma (1 / p)) * ‖f‖ := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hG : 0 < Real.Gamma (1 / p) := Real.Gamma_pos_of_pos (one_div_pos.mpr hp0)
  have hc_nn : 0 ≤ 2 * p ^ 2 * max 1 (t₁ - t₀) / Real.Gamma (1 / p) := by positivity
  rw [krNorm_def, Lp.norm_def, ← ENNReal.toReal_ofReal hc_nn, ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top f))
    (krENorm_riemannLiouvilleIntegral_inv_le hp hγ ht (Lp.memLp f))

variable (X) in
/-- Bundled continuous $\mathbb{R}$-linear operator
$J_{t_0, t}^{1/p} : L^p(t_0, t_1; X) \to K_\gamma(t_0, t_1; X)$ for $p > 1$ and
$\gamma \ge (p - 1) / p$. -/
noncomputable def criticalRLToKRCLM {p γ : ℝ} (hp : 1 < p) (hγ : (p - 1) / p ≤ γ)
    [Fact (1 ≤ ENNReal.ofReal p)] (t₀ t₁ : ℝ) :
    Lp X (ENNReal.ofReal p) (volume.restrict (Ioo t₀ t₁)) →L[ℝ]
      KarapetyantsRubin X γ t₀ t₁ :=
  have : Fact (volume (Ioo t₀ t₁) < ∞) := ⟨measure_Ioo_lt_top⟩
  LinearMap.mkContinuous
    { toFun := fun f ↦
        let hkr := memKR_riemannLiouvilleIntegral_inv hp hγ (Lp.memLp f)
        ⟨AEEqFun.mk (riemannLiouvilleIntegral (1 / p) t₀ (⇑f)) hkr.aestronglyMeasurable,
          by
            rw [mem_krSubmodule_iff]
            exact hkr.congr_ae (AEEqFun.coeFn_mk _ _).symm⟩
      map_add' := fun f g ↦ by
        ext1
        apply AEEqFun.ext
        have hα : 0 < 1 / p := one_div_pos.mpr (zero_lt_one.trans hp)
        have hf_int : IntegrableOn (⇑f) (Ioo t₀ t₁) :=
          memLp_one_iff_integrable.mp ((Lp.memLp f).mono_exponent Fact.out)
        have hg_int : IntegrableOn (⇑g) (Ioo t₀ t₁) :=
          memLp_one_iff_integrable.mp ((Lp.memLp g).mono_exponent Fact.out)
        have hsum : riemannLiouvilleIntegral (1 / p) t₀ (⇑f + ⇑g) =ᵐ[volume.restrict (Ioo t₀ t₁)]
            riemannLiouvilleIntegral (1 / p) t₀ (⇑f) +
              riemannLiouvilleIntegral (1 / p) t₀ (⇑g) := by
          filter_upwards [ae_riemannLiouvilleIntegrable hα hf_int,
            ae_riemannLiouvilleIntegrable hα hg_int] with _ hfx hgx
          exact riemannLiouvilleIntegral_add hfx hgx
        refine (AEEqFun.coeFn_mk _ _).trans ?_
        refine ((riemannLiouvilleIntegral_ae_eq_of_ae_eq (Lp.coeFn_add f g)).trans hsum).trans ?_
        exact ((AEEqFun.coeFn_mk _ _).add (AEEqFun.coeFn_mk _ _)).symm.trans
          (AEEqFun.coeFn_add _ _).symm
      map_smul' := fun c f ↦ by
        ext1
        apply AEEqFun.ext
        simp only [RingHom.id_apply, KarapetyantsRubin.smul_toAEEqFun]
        have hsmul : riemannLiouvilleIntegral (1 / p) t₀ (c • ⇑f) =
            c • riemannLiouvilleIntegral (1 / p) t₀ (⇑f) :=
          funext (riemannLiouvilleIntegral_const_smul (1 / p) t₀ c (⇑f))
        refine (AEEqFun.coeFn_mk _ _).trans ?_
        refine ((riemannLiouvilleIntegral_ae_eq_of_ae_eq (Lp.coeFn_smul c f)).trans
          (EventuallyEq.of_eq hsmul)).trans ?_
        exact ((AEEqFun.coeFn_mk _ _).const_smul c).symm.trans (AEEqFun.coeFn_smul c _).symm }
    (2 * p ^ 2 * max 1 (t₁ - t₀) / Real.Gamma (1 / p))
    (fun f ↦ by
      change krNorm γ t₀ t₁ (⇑(AEEqFun.mk (riemannLiouvilleIntegral (1 / p) t₀ (⇑f)) _)) ≤ _
      rw [krNorm_congr_ae (AEEqFun.coeFn_mk _ _)]
      rcases le_or_gt t₁ t₀ with hle | hlt
      · have h0 : volume.restrict (Ioo t₀ t₁) = 0 := by simp [Ioo_eq_empty_of_le hle]
        have hp0 : 0 < p := zero_lt_one.trans hp
        have hG : 0 < Real.Gamma (1 / p) := Real.Gamma_pos_of_pos (one_div_pos.mpr hp0)
        simp only [krNorm_def, krENorm_def, h0, eLpNorm_measure_zero, mul_zero]
        rw [ENNReal.iSup_eq_zero.mpr (by simp), ENNReal.toReal_zero]
        positivity
      · exact krNorm_riemannLiouvilleIntegral_inv_le hp hγ hlt.le f)

/-- `criticalRLToKRCLM X hp hγ t₀ t₁ f` is represented almost everywhere on $(t_0, t_1)$ by
`MeasureTheory.riemannLiouvilleIntegral (1 / p) t₀ (⇑f)`. -/
theorem coeFn_criticalRLToKRCLM_toAEEqFun {p γ : ℝ} (hp : 1 < p) (hγ : (p - 1) / p ≤ γ)
    [Fact (1 ≤ ENNReal.ofReal p)] (t₀ t₁ : ℝ)
    (f : Lp X (ENNReal.ofReal p) (volume.restrict (Ioo t₀ t₁))) :
    ⇑(criticalRLToKRCLM X hp hγ t₀ t₁ f).toAEEqFun =ᵐ[volume.restrict (Ioo t₀ t₁)]
      riemannLiouvilleIntegral (1 / p) t₀ (⇑f) := by
  change ⇑(AEEqFun.mk (riemannLiouvilleIntegral (1 / p) t₀ (⇑f)) _) =ᵐ[_] _
  exact AEEqFun.coeFn_mk _ _

/-- Pointwise $L^p \to K_\gamma$ norm bound for `criticalRLToKRCLM`: for $p > 1$,
$\gamma \ge (p - 1) / p$, and $t_0 \le t_1$,
$$\|J_{t_0, t}^{1/p} f\|_{K_\gamma(t_0, t_1; X)} \le
  \frac{2 p^2 \max(1, t_1 - t_0)}{\Gamma(1/p)} \|f\|_{L^p(t_0, t_1; X)}.$$ -/
theorem norm_criticalRLToKRCLM_apply_le {p γ t₀ t₁ : ℝ} (hp : 1 < p) (hγ : (p - 1) / p ≤ γ)
    [Fact (1 ≤ ENNReal.ofReal p)] (ht : t₀ ≤ t₁)
    (f : Lp X (ENNReal.ofReal p) (volume.restrict (Ioo t₀ t₁))) :
    ‖criticalRLToKRCLM X hp hγ t₀ t₁ f‖ ≤
      (2 * p ^ 2 * max 1 (t₁ - t₀) / Real.Gamma (1 / p)) * ‖f‖ := by
  rw [KarapetyantsRubin.norm_def,
    krNorm_congr_ae (coeFn_criticalRLToKRCLM_toAEEqFun (X := X) hp hγ t₀ t₁ f)]
  exact krNorm_riemannLiouvilleIntegral_inv_le hp hγ ht f

/-- Operator-norm bound for $J_{t_0, t}^{1/p} : L^p(t_0, t_1; X) \to K_\gamma(t_0, t_1; X)$:
for $p > 1$ and $\gamma \ge (p - 1) / p$, there exists $M > 0$ such that
$\|J_{t_0, t}^{1/p} f\|_{K_\gamma(t_0, t_1; X)} \le M \|f\|_{L^p(t_0, t_1; X)}$ for every
$f \in L^p(t_0, t_1; X)$. -/
theorem exists_pos_norm_criticalRLToKRCLM_le {p γ : ℝ} (hp : 1 < p) (hγ : (p - 1) / p ≤ γ)
    [Fact (1 ≤ ENNReal.ofReal p)] (t₀ t₁ : ℝ) :
    ∃ M > 0, ∀ f : Lp X (ENNReal.ofReal p) (volume.restrict (Ioo t₀ t₁)),
      ‖criticalRLToKRCLM X hp hγ t₀ t₁ f‖ ≤ M * ‖f‖ := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hG : 0 < Real.Gamma (1 / p) := Real.Gamma_pos_of_pos (one_div_pos.mpr hp0)
  have hM : 0 < 2 * p ^ 2 * max 1 (t₁ - t₀) / Real.Gamma (1 / p) := by positivity
  refine ⟨2 * p ^ 2 * max 1 (t₁ - t₀) / Real.Gamma (1 / p), hM, fun f ↦ ?_⟩
  rcases le_or_gt t₁ t₀ with hle | hlt
  · have h0 : volume.restrict (Ioo t₀ t₁) = 0 := by simp [Ioo_eq_empty_of_le hle]
    have hnorm0 : ‖criticalRLToKRCLM X hp hγ t₀ t₁ f‖ = 0 := by
      rw [KarapetyantsRubin.norm_def,
        krNorm_congr_ae (coeFn_criticalRLToKRCLM_toAEEqFun (X := X) hp hγ t₀ t₁ f),
        krNorm_def, krENorm_def]
      simp [h0]
    rw [hnorm0]
    exact mul_nonneg hM.le (norm_nonneg f)
  · exact norm_criticalRLToKRCLM_apply_le hp hγ hlt.le f

end CriticalKR

end Papers.arxiv_2408_10180
