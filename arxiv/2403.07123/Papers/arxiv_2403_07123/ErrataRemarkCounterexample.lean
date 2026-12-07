module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mümün Can, Levent Kargın, Mehmet Cenkci,
   Ayhan Dil, "On certain harmonic zeta functions", arXiv:2403.07123,
   https://arxiv.org/abs/2403.07123. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_07123.AltHarmonicAnalytic
public import Papers.arxiv_2403_07123.Defs
public import Papers.arxiv_2403_07123.OddZetaAndSums

import PaperLib.Analysis.SpecialFunctions.ExpLogIntegral.RamanujanSoldner
import PaperLib.NumberTheory.ColossallyAbundant.ZetaZeroOrdinates
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.MeasureTheory.Integral.RpowLaplace

/-!
# Erratum 6 Counterexample (`arXiv:2403.07123`, `C_H_Zeta.tex`:582–626)

Compiling, `sorry`-free counterexample on canonical carriers proving:

- `pos_deriv_etaH_one_re`: `0 < Re(η_H'(1, 1))`, hence `γ_{\widetilde{H}}(1) ≠ 0`.
- `erratum6_remark_etaH_deriv_one`: `\eta_H^{(1)}(1) = -\gamma_{\widetilde{H}}(1) ≠
  \gamma_{\widetilde{H}}(1)`, disproving the introductory remark `\eta_H^{(v)}(1) =
  \gamma_{\widetilde{H}}(n)` (`C_H_Zeta.tex`:625–626).
- `erratum6_table_one_shift`: substituting `+\gamma_{\widetilde{H}}(v)` for `\eta_H^{(v)}(1)`
  in Eqs. (39) and (40) at `n = 1` produces nonzero shifts `2 γ_{\widetilde{H}}(1)` and
  `-4 γ_{\widetilde{H}}(1)`, explaining the sign-inverted `n ≥ 1` table entries in
  `C_H_Zeta.tex`:582–620.
-/

public section

open Complex Real Filter MeasureTheory Finset
open scoped Topology

namespace Papers.arxiv_2403_07123

private lemma log_one_add_div_one_add_mono {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ 1) :
    Real.log (1 + u) / (1 + u) ≤ Real.log (1 + v) / (1 + v) := by
  let f : ℝ → ℝ := fun t ↦ Real.log t / t
  have hmono : MonotoneOn f (Set.Icc 1 2) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 1 2) ?_ ?_ ?_
    · exact (Real.continuousOn_log.mono fun t (ht : t ∈ Set.Icc (1 : ℝ) 2) ↦
        Set.mem_compl_singleton_iff.mpr (by linarith [ht.1])).div continuousOn_id
        fun t (ht : t ∈ Set.Icc (1 : ℝ) 2) ↦ by linarith [ht.1]
    · intro t ht
      rw [interior_Icc] at ht
      exact ((Real.differentiableAt_log (by linarith [ht.1])).div differentiableAt_id
        (by simp only [id_eq]; linarith [ht.1])).differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      have ht_pos : 0 < t := by linarith [ht.1]
      have hd : HasDerivAt f ((1 - Real.log t) / t ^ 2) t := by
        have h := (Real.hasDerivAt_log ht_pos.ne').div (hasDerivAt_id' t) ht_pos.ne'
        refine h.congr_deriv ?_
        field_simp [ht_pos.ne']
      rw [hd.deriv]
      have hlog_lt : Real.log t < 1 :=
        lt_trans (Real.log_lt_log ht_pos ht.2) (by linarith [Real.log_two_lt_d9])
      exact div_nonneg (by linarith) (sq_nonneg t)
  exact hmono (by constructor <;> linarith) (by constructor <;> linarith) (by linarith)

private lemma sub_sq_div_two_le_log_one_add {u : ℝ} (hu : 0 ≤ u) :
    u - u ^ 2 / 2 ≤ Real.log (1 + u) := by
  let f : ℝ → ℝ := fun t ↦ Real.log (1 + t) - (t - t ^ 2 / 2)
  have hmono : MonotoneOn f (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
    · exact (Real.continuousOn_log.comp (continuousOn_const.add continuousOn_id)
        fun t (ht : t ∈ Set.Ici (0 : ℝ)) ↦
          Set.mem_compl_singleton_iff.mpr
            (by simpa using (by linarith [Set.mem_Ici.mp ht] : 1 + t ≠ 0))).sub
        (continuousOn_id.sub ((continuousOn_pow 2).div_const 2))
    · intro t ht
      rw [interior_Ici] at ht
      have ht1 : 0 < 1 + t := by linarith [Set.mem_Ioi.mp ht]
      exact (((Real.differentiableAt_log ht1.ne').comp t
        (differentiableAt_const 1 |>.add differentiableAt_id)).sub
        (differentiableAt_id.sub ((differentiableAt_id.pow 2).div_const 2))).differentiableWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      have ht0 : 0 < t := ht
      have hd1 : HasDerivAt (fun x : ℝ ↦ Real.log (1 + x)) ((1 + t)⁻¹) t := by
        have h := (Real.hasDerivAt_log (by linarith : 1 + t ≠ 0)).comp t
          ((hasDerivAt_id' t).const_add 1)
        simpa [Function.comp_def, one_mul] using h
      have hd2 : HasDerivAt (fun x : ℝ ↦ x - x ^ 2 / 2) (1 - t) t := by
        have hsq : HasDerivAt (fun x : ℝ ↦ x ^ 2 / 2) t t := by
          simpa using ((hasDerivAt_pow 2 t).div_const 2)
        exact (hasDerivAt_id' t).sub hsq
      have hd_sub := (hd1.sub hd2).deriv
      change 0 ≤ deriv (fun x : ℝ ↦ Real.log (1 + x) - (x - x ^ 2 / 2)) t
      rw [show (fun x : ℝ ↦ Real.log (1 + x) - (x - x ^ 2 / 2)) =
          ((fun x : ℝ ↦ Real.log (1 + x)) - (fun x : ℝ ↦ x - x ^ 2 / 2)) from rfl, hd_sub]
      have hrew : (1 + t)⁻¹ - (1 - t) = t ^ 2 / (1 + t) := by
        field_simp [(by linarith : 1 + t ≠ 0)]; ring
      rw [hrew]
      positivity
  have h0 := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hu) hu
  dsimp only [f] at h0
  simp only [add_zero, Real.log_one, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    zero_div, sub_self] at h0
  linarith

private lemma etaHKernel_g_continuous :
    Continuous (fun t : ℝ ↦ Real.log (1 + Real.exp (-t)) / (1 + Real.exp (-t))) := by
  have h1 : Continuous (fun t : ℝ ↦ 1 + Real.exp (-t)) :=
    continuous_const.add (Real.continuous_exp.comp continuous_neg)
  have hlog : Continuous (fun t : ℝ ↦ Real.log (1 + Real.exp (-t))) :=
    h1.log fun t ↦ by positivity
  exact hlog.div h1 fun t ↦ by positivity

private lemma deriv_etaH_one_re_eq :
    (deriv (fun s : ℂ ↦ etaH s 1) 1).re =
      ∫ t in Set.Ioi (0 : ℝ),
        (Real.eulerMascheroniConstant + Real.log t) *
          (Real.log (1 + Real.exp (-t)) / (1 + Real.exp (-t))) := by
  let g : ℝ → ℝ := fun t ↦ Real.log (1 + Real.exp (-t)) / (1 + Real.exp (-t))
  let F : ℂ → ℂ := fun s ↦ ∫ t in Set.Ioi (0 : ℝ), (t : ℂ) ^ (s - 1) * (g t : ℂ)
  let V : Set ℂ := {s : ℂ | (1 / 2 : ℝ) < s.re ∧ s.re < 2}
  have hV_nhds : V ∈ 𝓝 (1 : ℂ) := IsOpen.mem_nhds
    ((isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt Complex.continuous_re continuous_const)) ⟨by norm_num, by norm_num⟩
  have hg_cont_r : Continuous g := etaHKernel_g_continuous
  have hg_cont : ContinuousOn (fun t : ℝ ↦ (g t : ℂ)) (Set.Ioi 0) :=
    (Complex.continuous_ofReal.comp hg_cont_r).continuousOn
  have hg_bound : ∀ t : ℝ, 0 ≤ g t ∧ g t ≤ Real.exp (-t) := fun t ↦ by
    have hnn : 0 ≤ g t := div_nonneg (Real.log_nonneg (by linarith [Real.exp_pos (-t)]))
      (by positivity)
    have hlog : Real.log (1 + Real.exp (-t)) ≤ Real.exp (-t) := by
      have h := Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + Real.exp (-t))
      linarith
    exact ⟨hnn, (div_le_self (Real.log_nonneg (by linarith [Real.exp_pos (-t)]))
      (by linarith [Real.exp_pos (-t)])).trans hlog⟩
  let dom : ℝ → ℝ := fun t ↦
    if t ≤ 1 then 8 * t ^ (-(3 / 4 : ℝ)) else 2 * (t ^ (2 : ℝ) * Real.exp (-(1 * t)))
  have hdom_int : IntegrableOn dom (Set.Ioi 0) := by
    have h1 : IntegrableOn (fun t : ℝ ↦ 8 * t ^ (-(3 / 4 : ℝ))) (Set.Ioc 0 1) :=
      ((intervalIntegral.intervalIntegrable_rpow' (by norm_num : -1 < -(3 / 4 : ℝ))).1).const_mul 8
    have h2 : IntegrableOn (fun t : ℝ ↦ 2 * (t ^ (2 : ℝ) * Real.exp (-(1 * t)))) (Set.Ioi 1) :=
      MeasureTheory.IntegrableOn.congr_fun
        (((TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi (a := 3) (r := 1)
          (by norm_num) one_pos).mono_set
          (Set.Ioi_subset_Ioi (by norm_num : (0 : ℝ) ≤ 1))).const_mul 2)
        (fun t _ ↦ by simp [show (3 : ℝ) - 1 = 2 by norm_num]) measurableSet_Ioi
    have hset : Set.Ioc (0 : ℝ) 1 ∪ Set.Ioi 1 = Set.Ioi 0 := by
      ext t; simp only [Set.mem_union, Set.mem_Ioc, Set.mem_Ioi]; constructor
      · rintro (⟨h0, _⟩ | h1)
        · exact h0
        · linarith
      · intro h0
        rcases le_or_gt t 1 with ht1 | ht1
        · exact Or.inl ⟨h0, ht1⟩
        · exact Or.inr ht1
    rw [← hset]
    exact (h1.congr_fun (fun t ht ↦ by simp [dom, ht.2]) measurableSet_Ioc).union
      (h2.congr_fun (fun t ht ↦ by simp [dom, not_le.mpr ht]) measurableSet_Ioi)
  have hdom_bound : ∀ t ∈ Set.Ioi (0 : ℝ), ∀ s ∈ V,
      ‖(t : ℂ) ^ (s - 1) * (Real.log t : ℂ) * (g t : ℂ)‖ ≤ dom t := by
    intro t ht s hs
    have ht0 : 0 < t := ht
    rw [norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht0, Complex.norm_real,
      Complex.norm_real, Real.norm_eq_abs, Real.norm_of_nonneg (hg_bound t).1,
      Complex.sub_re, Complex.one_re]
    dsimp only [dom]
    split_ifs with ht1
    · have hpow_le : t ^ (s.re - 1) ≤ t ^ (-(1 / 2 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_ge ht0 ht1 (by linarith [hs.1])
      have hlog_le : |Real.log t| ≤ 8 * t ^ (-(1 / 4 : ℝ)) := by
        have h1_4 : -(Real.log t) ≤ 4 * t ^ (-(1 / 4 : ℝ)) := by
          have h := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos ht0 (-(1 / 4 : ℝ)))
          rw [Real.log_rpow ht0] at h
          linarith
        rw [abs_of_nonpos (Real.log_nonpos ht0.le ht1)]
        linarith [Real.rpow_nonneg ht0.le (-(1 / 4 : ℝ))]
      have hmul_pow : t ^ (-(1 / 2 : ℝ)) * t ^ (-(1 / 4 : ℝ)) = t ^ (-(3 / 4 : ℝ)) := by
        rw [← Real.rpow_add ht0]; norm_num
      have hexp_le : g t ≤ 1 :=
        (hg_bound t).2.trans (Real.exp_le_one_iff.mpr (by linarith))
      calc t ^ (s.re - 1) * |Real.log t| * g t
          ≤ t ^ (-(1 / 2 : ℝ)) * (8 * t ^ (-(1 / 4 : ℝ))) * 1 :=
            mul_le_mul (mul_le_mul hpow_le hlog_le (abs_nonneg _) (Real.rpow_nonneg ht0.le _))
              hexp_le (hg_bound t).1 (by positivity)
        _ = 8 * t ^ (-(3 / 4 : ℝ)) := by rw [mul_one]; linear_combination 8 * hmul_pow
    · push Not at ht1
      have hpow_le : t ^ (s.re - 1) ≤ t ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le ht1.le (by linarith [hs.2])
      have hlog_le : |Real.log t| ≤ t := by
        rw [abs_of_nonneg (Real.log_nonneg ht1.le)]
        linarith [Real.log_le_sub_one_of_pos ht0]
      have hmul_pow : t ^ (1 : ℝ) * t = t ^ (2 : ℝ) := by
        rw [Real.rpow_one, Real.rpow_two, sq]
      have hterm_nn : 0 ≤ t ^ (2 : ℝ) * Real.exp (-(1 * t)) :=
        mul_nonneg (Real.rpow_nonneg ht0.le (2 : ℝ)) (Real.exp_pos _).le
      calc t ^ (s.re - 1) * |Real.log t| * g t
          ≤ t ^ (1 : ℝ) * t * Real.exp (-t) :=
            mul_le_mul (mul_le_mul hpow_le hlog_le (abs_nonneg _) (Real.rpow_nonneg ht0.le _))
              (hg_bound t).2 (hg_bound t).1 (by positivity)
        _ = 1 * (t ^ (2 : ℝ) * Real.exp (-(1 * t))) := by rw [hmul_pow, one_mul, one_mul]
        _ ≤ 2 * (t ^ (2 : ℝ) * Real.exp (-(1 * t))) := by linarith
  have hF_meas : ∀ᶠ s in 𝓝 (1 : ℂ), AEStronglyMeasurable
      (fun t : ℝ ↦ (t : ℂ) ^ (s - 1) * (g t : ℂ)) (volume.restrict (Set.Ioi (0 : ℝ))) :=
    Eventually.of_forall fun s ↦ (ContinuousOn.mul (fun t ht ↦
      (Complex.continuousAt_ofReal_cpow_const t (s - 1)
        (.inr (ne_of_gt ht))).continuousWithinAt) hg_cont).aestronglyMeasurable measurableSet_Ioi
  have hint_g : IntegrableOn g (Set.Ioi 0) :=
    (integrableOn_exp_neg_Ioi (0 : ℝ)).mono' hg_cont_r.aestronglyMeasurable (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
      simpa [Real.norm_of_nonneg (hg_bound t).1, Real.norm_of_nonneg (Real.exp_pos _).le] using
        (hg_bound t).2)
  have hF_int : Integrable (fun t : ℝ ↦ (t : ℂ) ^ ((1 : ℂ) - 1) * (g t : ℂ))
      (volume.restrict (Set.Ioi (0 : ℝ))) := by
    have hev : (fun t : ℝ ↦ (t : ℂ) ^ ((1 : ℂ) - 1) * (g t : ℂ)) = fun t : ℝ ↦ (g t : ℂ) := by
      ext t; simp
    rw [hev]
    exact Complex.ofRealCLM.integrable_comp hint_g
  have hF'_meas : AEStronglyMeasurable
      (fun t : ℝ ↦ (t : ℂ) ^ ((1 : ℂ) - 1) * (Real.log t : ℂ) * (g t : ℂ))
      (volume.restrict (Set.Ioi (0 : ℝ))) :=
    (ContinuousOn.mul (ContinuousOn.mul (fun t ht ↦
      (Complex.continuousAt_ofReal_cpow_const t ((1 : ℂ) - 1)
        (.inr (ne_of_gt ht))).continuousWithinAt)
      (fun t ht ↦ (Complex.continuous_ofReal.continuousAt.comp
        (Real.continuousAt_log (ne_of_gt ht))).continuousWithinAt))
      hg_cont).aestronglyMeasurable measurableSet_Ioi
  have h_bound : ∀ᵐ t : ℝ ∂volume.restrict (Set.Ioi (0 : ℝ)), ∀ s ∈ V,
      ‖(t : ℂ) ^ (s - 1) * (Real.log t : ℂ) * (g t : ℂ)‖ ≤ dom t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht s hs
    exact hdom_bound t ht s hs
  have h_diff : ∀ᵐ t : ℝ ∂volume.restrict (Set.Ioi (0 : ℝ)), ∀ s ∈ V,
      HasDerivAt (fun w : ℂ ↦ (t : ℂ) ^ (w - 1) * (g t : ℂ))
        ((t : ℂ) ^ (s - 1) * (Real.log t : ℂ) * (g t : ℂ)) s := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht s _
    have ht0 : 0 < t := ht
    have hlog : (t : ℂ).log = (Real.log t : ℂ) := (Complex.ofReal_log ht0.le).symm
    have h1 : HasDerivAt (fun w : ℂ ↦ w - 1) 1 s := by
      simpa using (differentiableAt_id.sub_const (1 : ℂ)).hasDerivAt
    have hcp : HasDerivAt (fun w : ℂ ↦ (t : ℂ) ^ (w - 1))
        ((t : ℂ) ^ (s - 1) * (Real.log t : ℂ)) s := by
      simpa [hlog] using h1.const_cpow (.inl (Complex.ofReal_ne_zero.mpr ht0.ne'))
    exact hcp.mul_const (g t : ℂ)
  have hd_F := (hasDerivAt_integral_of_dominated_loc_of_deriv_le hV_nhds hF_meas hF_int hF'_meas
    h_bound hdom_int h_diff).2
  have hd_gam : HasDerivAt (fun s : ℂ ↦ (Complex.Gamma s)⁻¹)
      (Real.eulerMascheroniConstant : ℂ) 1 := by
    have hd := (Complex.differentiable_one_div_Gamma 1).hasDerivAt
    have hval : deriv (fun s : ℂ ↦ (Complex.Gamma s)⁻¹) 1 = (Real.eulerMascheroniConstant : ℂ) := by
      simpa [invGammaDerivAtOne_def, iteratedDeriv_one] using invGammaDerivAtOne_one
    rwa [hval] at hd
  have hev_eta : (fun s : ℂ ↦ (Complex.Gamma s)⁻¹ * F s) =ᶠ[𝓝 (1 : ℂ)]
      fun s : ℂ ↦ etaH s 1 := by
    filter_upwards [hV_nhds] with s hs
    have hsre : 0 < s.re := by linarith [hs.1]
    rw [etaH_eq_gamma_inv_integral zero_lt_one hsre]
    congr 1
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    rw [etaHKernel_one_eq_log_div ht, ← Complex.ofReal_neg, ← Complex.ofReal_exp,
      ← Complex.ofReal_one, ← Complex.ofReal_add, ← Complex.ofReal_log (by positivity),
      ← Complex.ofReal_div]
  have hd_eta := (hd_gam.mul hd_F).congr_of_eventuallyEq hev_eta.symm
  rw [hd_eta.deriv, Complex.Gamma_one, inv_one, one_mul]
  have hint_logg : IntegrableOn (fun t : ℝ ↦ Real.log t * g t) (Set.Ioi 0) := by
    have hint_c : IntegrableOn (fun t : ℝ ↦ ((Real.log t * g t : ℝ) : ℂ)) (Set.Ioi 0) :=
      MeasureTheory.IntegrableOn.congr_fun (hdom_int.mono' hF'_meas (by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        exact hdom_bound t ht 1 ⟨by norm_num, by norm_num⟩))
        (fun t _ ↦ by simp [Complex.ofReal_mul]) measurableSet_Ioi
    exact MeasureTheory.IntegrableOn.congr_fun (Complex.reCLM.integrable_comp hint_c)
      (fun t _ ↦ by simp) measurableSet_Ioi
  have hF1_eq : ∫ t in Set.Ioi (0 : ℝ), (t : ℂ) ^ ((1 : ℂ) - 1) * (g t : ℂ) =
      ((∫ t in Set.Ioi (0 : ℝ), g t : ℝ) : ℂ) := by
    have hcongr : ∫ t in Set.Ioi (0 : ℝ), (t : ℂ) ^ ((1 : ℂ) - 1) * (g t : ℂ) =
        ∫ t in Set.Ioi (0 : ℝ), ((g t : ℝ) : ℂ) :=
      MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by simp
    rw [hcongr]
    simpa [Complex.ofRealCLM_apply] using Complex.ofRealCLM.integral_comp_comm hint_g
  have hF'1_eq : ∫ t in Set.Ioi (0 : ℝ),
      (t : ℂ) ^ ((1 : ℂ) - 1) * (Real.log t : ℂ) * (g t : ℂ) =
      ((∫ t in Set.Ioi (0 : ℝ), Real.log t * g t : ℝ) : ℂ) := by
    have hcongr : ∫ t in Set.Ioi (0 : ℝ),
        (t : ℂ) ^ ((1 : ℂ) - 1) * (Real.log t : ℂ) * (g t : ℂ) =
        ∫ t in Set.Ioi (0 : ℝ), (((Real.log t * g t : ℝ) : ℂ)) :=
      MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by
        simp [Complex.ofReal_mul]
    rw [hcongr]
    simpa [Complex.ofRealCLM_apply] using Complex.ofRealCLM.integral_comp_comm hint_logg
  rw [hF1_eq, hF'1_eq, ← Complex.ofReal_mul, ← Complex.ofReal_add, Complex.ofReal_re,
    ← MeasureTheory.integral_const_mul,
    ← MeasureTheory.integral_add (hint_g.const_mul Real.eulerMascheroniConstant) hint_logg]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  ring

private lemma etaH_deriv_dom_integrableOn :
    let g : ℝ → ℝ := fun t ↦ Real.log (1 + Real.exp (-t)) / (1 + Real.exp (-t))
    IntegrableOn (fun t : ℝ ↦ (Real.eulerMascheroniConstant + Real.log t) * g t) (Set.Ioi 0) := by
  intro g
  let f : ℝ → ℝ := fun t ↦ (Real.eulerMascheroniConstant + Real.log t) * g t
  have hg_bound : ∀ t : ℝ, 0 ≤ g t ∧ g t ≤ Real.exp (-t) := fun t ↦ by
    have hnn : 0 ≤ g t := div_nonneg (Real.log_nonneg (by linarith [Real.exp_pos (-t)]))
      (by positivity)
    have hlog : Real.log (1 + Real.exp (-t)) ≤ Real.exp (-t) := by
      have h := Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + Real.exp (-t))
      linarith
    exact ⟨hnn, (div_le_self (Real.log_nonneg (by linarith [Real.exp_pos (-t)]))
      (by linarith [Real.exp_pos (-t)])).trans hlog⟩
  have h1 : IntegrableOn (fun t : ℝ ↦ Real.exp (-t) + 4 * t ^ (-(1 / 4 : ℝ))) (Set.Ioc 0 1) :=
    (((integrableOn_exp_neg_Ioi (0 : ℝ)).mono_set Set.Ioc_subset_Ioi_self).add
      (((intervalIntegral.intervalIntegrable_rpow' (by norm_num : -1 < -(1 / 4 : ℝ))).1).const_mul
        4)).congr_fun (fun _ _ ↦ rfl) measurableSet_Ioc
  have h2 : IntegrableOn (fun t : ℝ ↦ Real.exp (-t) + t ^ (1 : ℝ) * Real.exp (-(1 * t)))
      (Set.Ioi 1) :=
    (((integrableOn_exp_neg_Ioi (0 : ℝ)).mono_set
        (Set.Ioi_subset_Ioi (by norm_num : (0 : ℝ) ≤ 1))).add
      ((TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi (a := 2) (r := 1)
        (by norm_num) one_pos).mono_set
        (Set.Ioi_subset_Ioi (by norm_num : (0 : ℝ) ≤ 1)) |>.congr_fun
        (fun t _ ↦ by simp [show (2 : ℝ) - 1 = 1 by norm_num]) measurableSet_Ioi)).congr_fun
      (fun _ _ ↦ rfl) measurableSet_Ioi
  have hset : Set.Ioc (0 : ℝ) 1 ∪ Set.Ioi 1 = Set.Ioi 0 := by
    ext t; simp only [Set.mem_union, Set.mem_Ioc, Set.mem_Ioi]; constructor
    · rintro (⟨h0, _⟩ | h1)
      · exact h0
      · linarith
    · intro h0
      rcases le_or_gt t 1 with ht1 | ht1
      · exact Or.inl ⟨h0, ht1⟩
      · exact Or.inr ht1
  let dom' : ℝ → ℝ := fun t ↦ if t ≤ 1 then Real.exp (-t) + 4 * t ^ (-(1 / 4 : ℝ))
    else Real.exp (-t) + t ^ (1 : ℝ) * Real.exp (-(1 * t))
  have hdom'_int : IntegrableOn dom' (Set.Ioi 0) := by
    rw [← hset]
    exact (h1.congr_fun (fun t ht ↦ by simp [dom', ht.2]) measurableSet_Ioc).union
      (h2.congr_fun (fun t ht ↦ by simp [dom', not_le.mpr ht]) measurableSet_Ioi)
  refine hdom'_int.mono' (((continuousOn_const.add (Real.continuousOn_log.mono fun t ht ↦
      ne_of_gt ht)).mul etaHKernel_g_continuous.continuousOn).aestronglyMeasurable
      measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hg_bound t).1]
  have hγ_le : Real.eulerMascheroniConstant ≤ 1 := by
    linarith [Real.eulerMascheroniConstant_lt_d6]
  have habs_le : |Real.eulerMascheroniConstant + Real.log t| ≤ 1 + |Real.log t| := by
    calc |Real.eulerMascheroniConstant + Real.log t|
        ≤ |Real.eulerMascheroniConstant| + |Real.log t| := abs_add_le _ _
      _ ≤ 1 + |Real.log t| := by
          rw [abs_of_nonneg (by linarith [Real.eulerMascheroniConstant_gt_d6])]; linarith
  have hle_dom : |Real.eulerMascheroniConstant + Real.log t| * g t ≤
      (1 + |Real.log t|) * Real.exp (-t) :=
    mul_le_mul habs_le (hg_bound t).2 (hg_bound t).1 (by positivity)
  refine hle_dom.trans ?_
  dsimp only [dom']
  split_ifs with ht1
  · have hlog_le : |Real.log t| ≤ 4 * t ^ (-(1 / 4 : ℝ)) := by
      have h := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos ht (-(1 / 4 : ℝ)))
      rw [Real.log_rpow ht] at h
      rw [abs_of_nonpos (Real.log_nonpos ht.le ht1)]
      linarith
    have hmul_le : |Real.log t| * Real.exp (-t) ≤ 4 * t ^ (-(1 / 4 : ℝ)) :=
      (mul_le_mul_of_nonneg_right hlog_le (Real.exp_pos _).le).trans
        (mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr (by linarith)))
    linarith
  · push Not at ht1
    have hlog_le : |Real.log t| ≤ t := by
      rw [abs_of_nonneg (Real.log_nonneg ht1.le)]
      linarith [Real.log_le_sub_one_of_pos ht]
    have hmul_le : |Real.log t| * Real.exp (-t) ≤ t ^ (1 : ℝ) * Real.exp (-(1 * t)) := by
      rw [Real.rpow_one, one_mul]
      exact mul_le_mul_of_nonneg_right hlog_le (Real.exp_pos _).le
    linarith

private lemma neg_part_etaH_deriv_one_bound :
    -(∫ t in Set.Ioc (0 : ℝ) (Real.exp (-Real.eulerMascheroniConstant)),
        (Real.eulerMascheroniConstant + Real.log t) *
          (Real.log (1 + Real.exp (-t)) / (1 + Real.exp (-t)))) ≤ (195 / 1000 : ℝ) := by
  let g : ℝ → ℝ := fun t ↦ Real.log (1 + Real.exp (-t)) / (1 + Real.exp (-t))
  let c : ℝ := Real.exp (-Real.eulerMascheroniConstant)
  have hc_pos : 0 < c := Real.exp_pos _
  have hlogc : Real.log c = -Real.eulerMascheroniConstant := Real.log_exp _
  have hg_le : ∀ t ∈ Set.Ioc (0 : ℝ) c, g t ≤ Real.log 2 / 2 := fun t ht ↦ by
    simpa [g, one_add_one_eq_two] using log_one_add_div_one_add_mono (Real.exp_pos (-t)).le
      (Real.exp_le_one_iff.mpr (by linarith [ht.1])) le_rfl
  have hg_nn : ∀ t : ℝ, 0 ≤ g t := fun t ↦
    div_nonneg (Real.log_nonneg (by linarith [Real.exp_pos (-t)])) (by positivity)
  have hpt : ∀ t ∈ Set.Ioc (0 : ℝ) c,
      -((Real.eulerMascheroniConstant + Real.log t) * g t) ≤
        (Real.log 2 / 2) * (-(Real.eulerMascheroniConstant + Real.log t)) := fun t ht ↦ by
    have hnonneg : 0 ≤ -(Real.eulerMascheroniConstant + Real.log t) := by
      have hle : Real.log t ≤ Real.log c := Real.log_le_log ht.1 ht.2
      linarith [hlogc]
    calc -((Real.eulerMascheroniConstant + Real.log t) * g t)
        = g t * (-(Real.eulerMascheroniConstant + Real.log t)) := by ring
      _ ≤ (Real.log 2 / 2) * (-(Real.eulerMascheroniConstant + Real.log t)) :=
          mul_le_mul_of_nonneg_right (hg_le t ht) hnonneg
  have hint_lhs : IntegrableOn
      (fun t : ℝ ↦ -((Real.eulerMascheroniConstant + Real.log t) * g t)) (Set.Ioc 0 c) :=
    (etaH_deriv_dom_integrableOn.mono_set Set.Ioc_subset_Ioi_self).neg
  have hint_rhs : IntegrableOn (fun t : ℝ ↦ -(Real.eulerMascheroniConstant + Real.log t))
      (Set.Ioc 0 c) :=
    ((continuousOn_const.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self).add
      (intervalIntegral.intervalIntegrable_log' (a := 0) (b := c)).1).neg
  have hmono_int : -(∫ t in Set.Ioc (0 : ℝ) c,
      (Real.eulerMascheroniConstant + Real.log t) * g t) ≤
      (Real.log 2 / 2) * ∫ t in Set.Ioc (0 : ℝ) c,
        -(Real.eulerMascheroniConstant + Real.log t) := by
    rw [← MeasureTheory.integral_neg, ← MeasureTheory.integral_const_mul]
    refine MeasureTheory.setIntegral_mono_on hint_lhs (hint_rhs.const_mul (Real.log 2 / 2))
      measurableSet_Ioc hpt
  have hval_log : ∫ t in Set.Ioc (0 : ℝ) c, -(Real.eulerMascheroniConstant + Real.log t) = c := by
    have heq1 : ∫ t in Set.Ioc (0 : ℝ) c, -(Real.eulerMascheroniConstant + Real.log t) =
        -(∫ t in (0 : ℝ)..c, Real.eulerMascheroniConstant) - ∫ t in (0 : ℝ)..c, Real.log t := by
      rw [← intervalIntegral.integral_of_le hc_pos.le, intervalIntegral.integral_neg,
        intervalIntegral.integral_add intervalIntegrable_const
          (intervalIntegral.intervalIntegrable_log' (b := c))]
      ring
    rw [heq1, intervalIntegral.integral_const, smul_eq_mul, sub_zero, integral_log]
    simp only [zero_mul, sub_zero, add_zero]
    rw [hlogc]
    ring
  rw [hval_log] at hmono_int
  have hc_ub : c < 100 / 178 := by
    rw [show c = (Real.exp Real.eulerMascheroniConstant)⁻¹ from Real.exp_neg _]
    exact inv_lt_of_inv_lt₀ (by norm_num) (by linarith [Real.exp_eulerMascheroniConstant_gt])
  have hlog2_ub : Real.log 2 / 2 < 347 / 1000 := by linarith [Real.log_two_lt_d9]
  have hprod : (Real.log 2 / 2) * c < (347 / 1000 : ℝ) * (100 / 178) :=
    mul_lt_mul' hlog2_ub.le hc_ub hc_pos.le (by norm_num)
  linarith

private lemma exp_neg_quad_bounds :
    (223 / 1000 : ℝ) < Real.exp (-(3 / 2 : ℝ)) ∧ Real.exp (-(3 / 2 : ℝ)) < 224 / 1000 ∧
      (135 / 1000 : ℝ) < Real.exp (-2) ∧ Real.exp (-2) < 136 / 1000 ∧
      (49 / 1000 : ℝ) < Real.exp (-3) ∧ Real.exp (-3) < 50 / 1000 ∧
      (18 / 1000 : ℝ) < Real.exp (-4) ∧ Real.exp (-4) < 19 / 1000 := by
  have he1_lo : (367879 / 1000000 : ℝ) < Real.exp (-1) := by linarith [Real.exp_neg_one_gt_d9]
  have he1_hi : Real.exp (-1) < 367880 / 1000000 := by linarith [Real.exp_neg_one_lt_d9]
  have he32_sq : Real.exp (-(3 / 2 : ℝ)) ^ 2 = (Real.exp (-1)) ^ 3 := by
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; ring_nf
  have he32_lo : (223 / 1000 : ℝ) < Real.exp (-(3 / 2 : ℝ)) := by
    have hpow : (223 / 1000 : ℝ) ^ 2 < (Real.exp (-1)) ^ 3 := by
      have : (367879 / 1000000 : ℝ) ^ 3 < (Real.exp (-1)) ^ 3 :=
        pow_lt_pow_left₀ he1_lo (by norm_num) (by norm_num)
      linarith [show (223 / 1000 : ℝ) ^ 2 < (367879 / 1000000 : ℝ) ^ 3 by norm_num]
    rw [← he32_sq] at hpow
    nlinarith [Real.exp_pos (-(3 / 2 : ℝ))]
  have he32_hi : Real.exp (-(3 / 2 : ℝ)) < 224 / 1000 := by
    have hpow : (Real.exp (-1)) ^ 3 < (224 / 1000 : ℝ) ^ 2 := by
      have : (Real.exp (-1)) ^ 3 < (367880 / 1000000 : ℝ) ^ 3 :=
        pow_lt_pow_left₀ he1_hi (Real.exp_pos _).le (by norm_num)
      linarith [show (367880 / 1000000 : ℝ) ^ 3 < (224 / 1000 : ℝ) ^ 2 by norm_num]
    rw [← he32_sq] at hpow
    nlinarith [Real.exp_pos (-(3 / 2 : ℝ))]
  have he2_eq : Real.exp (-2) = (Real.exp (-1)) ^ 2 := by rw [← Real.exp_nat_mul]; ring_nf
  have he3_eq : Real.exp (-3) = (Real.exp (-1)) ^ 3 := by rw [← Real.exp_nat_mul]; ring_nf
  have he4_eq : Real.exp (-4) = (Real.exp (-1)) ^ 4 := by rw [← Real.exp_nat_mul]; ring_nf
  have he2_lo : (135 / 1000 : ℝ) < Real.exp (-2) := by
    rw [he2_eq]
    have h := pow_lt_pow_left₀ he1_lo (by norm_num) (by norm_num : 2 ≠ 0)
    linarith [show (135 / 1000 : ℝ) < (367879 / 1000000 : ℝ) ^ 2 by norm_num]
  have he2_hi : Real.exp (-2) < 136 / 1000 := by
    rw [he2_eq]
    have h := pow_lt_pow_left₀ he1_hi (Real.exp_pos _).le (by norm_num : 2 ≠ 0)
    linarith [show (367880 / 1000000 : ℝ) ^ 2 < (136 / 1000 : ℝ) by norm_num]
  have he3_lo : (49 / 1000 : ℝ) < Real.exp (-3) := by
    rw [he3_eq]
    have h := pow_lt_pow_left₀ he1_lo (by norm_num) (by norm_num : 3 ≠ 0)
    linarith [show (49 / 1000 : ℝ) < (367879 / 1000000 : ℝ) ^ 3 by norm_num]
  have he3_hi : Real.exp (-3) < 50 / 1000 := by
    rw [he3_eq]
    have h := pow_lt_pow_left₀ he1_hi (Real.exp_pos _).le (by norm_num : 3 ≠ 0)
    linarith [show (367880 / 1000000 : ℝ) ^ 3 < (50 / 1000 : ℝ) by norm_num]
  have he4_lo : (18 / 1000 : ℝ) < Real.exp (-4) := by
    rw [he4_eq]
    have h := pow_lt_pow_left₀ he1_lo (by norm_num) (by norm_num : 4 ≠ 0)
    linarith [show (18 / 1000 : ℝ) < (367879 / 1000000 : ℝ) ^ 4 by norm_num]
  have he4_hi : Real.exp (-4) < 19 / 1000 := by
    rw [he4_eq]
    have h := pow_lt_pow_left₀ he1_hi (Real.exp_pos _).le (by norm_num : 4 ≠ 0)
    linarith [show (367880 / 1000000 : ℝ) ^ 4 < (19 / 1000 : ℝ) by norm_num]
  exact ⟨he32_lo, he32_hi, he2_lo, he2_hi, he3_lo, he3_hi, he4_lo, he4_hi⟩

private lemma quad_div_mono {u u0 u1 : ℝ} (hu0u : u0 ≤ u) (huu1 : u ≤ u1) (hu1 : u1 ≤ 1)
    (hu0 : 0 ≤ u0) : (u0 - u0 ^ 2 / 2) / (1 + u1) ≤ (u - u ^ 2 / 2) / (1 + u) := by
  have hnum : u0 - u0 ^ 2 / 2 ≤ u - u ^ 2 / 2 := by nlinarith
  have hden : 1 + u ≤ 1 + u1 := by linarith
  calc (u0 - u0 ^ 2 / 2) / (1 + u1)
      ≤ (u - u ^ 2 / 2) / (1 + u1) := div_le_div_of_nonneg_right hnum (by linarith)
    _ ≤ (u - u ^ 2 / 2) / (1 + u) :=
        div_le_div_of_nonneg_left (by nlinarith) (by linarith) hden

private lemma etaH_deriv_piece_lower {a b : ℝ} (ha1 : 1 ≤ a) (hab : a ≤ b) :
    ((Real.exp (-b) - Real.exp (-b) ^ 2 / 2) / (1 + Real.exp (-b))) *
        (Real.eulerMascheroniConstant * (b - a) +
          (b * Real.log b - b - (a * Real.log a - a))) ≤
      ∫ t in Set.Ioc a b, (Real.eulerMascheroniConstant + Real.log t) *
        (Real.log (1 + Real.exp (-t)) / (1 + Real.exp (-t))) := by
  let g : ℝ → ℝ := fun t ↦ Real.log (1 + Real.exp (-t)) / (1 + Real.exp (-t))
  let c : ℝ := Real.exp (-Real.eulerMascheroniConstant)
  have hc_lt_one : c < 1 :=
    Real.exp_lt_one_iff.mpr (by linarith [Real.eulerMascheroniConstant_gt_d6])
  have hc_pos : 0 < c := Real.exp_pos _
  have ha0 : 0 < a := zero_lt_one.trans_le ha1
  have hgb_le : (Real.exp (-b) - Real.exp (-b) ^ 2 / 2) / (1 + Real.exp (-b)) ≤ g b :=
    div_le_div_of_nonneg_right (sub_sq_div_two_le_log_one_add (Real.exp_pos (-b)).le)
      (by positivity)
  have hpt : ∀ t ∈ Set.Ioc a b,
      ((Real.exp (-b) - Real.exp (-b) ^ 2 / 2) / (1 + Real.exp (-b))) *
        (Real.eulerMascheroniConstant + Real.log t) ≤
      (Real.eulerMascheroniConstant + Real.log t) * g t := fun t ht ↦ by
    have ht_pos : 0 < t := lt_of_lt_of_le ha0 ht.1.le
    have hlogt : 0 ≤ Real.eulerMascheroniConstant + Real.log t := by
      have h0 : 0 ≤ Real.log t := Real.log_nonneg (ha1.trans ht.1.le)
      linarith [Real.eulerMascheroniConstant_gt_d6]
    have hgb : g b ≤ g t :=
      log_one_add_div_one_add_mono (Real.exp_pos _).le (Real.exp_le_exp.mpr (by linarith [ht.2]))
        (Real.exp_le_one_iff.mpr (by linarith))
    rw [mul_comm _ (g t)]
    exact mul_le_mul_of_nonneg_right (hgb_le.trans hgb) hlogt
  have hint1 : IntegrableOn (fun t : ℝ ↦ Real.eulerMascheroniConstant + Real.log t)
      (Set.Ioc a b) :=
    (continuousOn_const.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self).add
      ((Real.continuousOn_log.mono fun t (ht : t ∈ Set.Icc a b) ↦
        (ha0.trans_le ht.1).ne').integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
  have hint2 : IntegrableOn (fun t : ℝ ↦ (Real.eulerMascheroniConstant + Real.log t) * g t)
      (Set.Ioc a b) :=
    etaH_deriv_dom_integrableOn.mono_set
      (Set.Ioc_subset_Ioi_self.trans (Set.Ioi_subset_Ioi ha0.le))
  have hmono := MeasureTheory.setIntegral_mono_on (hint1.const_mul _) hint2 measurableSet_Ioc hpt
  rw [MeasureTheory.integral_const_mul, ← intervalIntegral.integral_of_le hab,
    intervalIntegral.integral_add intervalIntegrable_const
      ((Real.continuousOn_log.mono fun t ht ↦ by
        rw [Set.uIcc_of_le hab] at ht; exact (ha0.trans_le ht.1).ne').intervalIntegrable),
    intervalIntegral.integral_const, smul_eq_mul, integral_log] at hmono
  exact hmono.trans_eq' (by ring)

private lemma pos_part_etaH_deriv_one_bound :
    (21 / 100 : ℝ) ≤ ∫ t in Set.Ioi (Real.exp (-Real.eulerMascheroniConstant)),
      (Real.eulerMascheroniConstant + Real.log t) *
        (Real.log (1 + Real.exp (-t)) / (1 + Real.exp (-t))) := by
  let g : ℝ → ℝ := fun t ↦ Real.log (1 + Real.exp (-t)) / (1 + Real.exp (-t))
  let c : ℝ := Real.exp (-Real.eulerMascheroniConstant)
  have hc_lt_one : c < 1 :=
    Real.exp_lt_one_iff.mpr (by linarith [Real.eulerMascheroniConstant_gt_d6])
  have hc_pos : 0 < c := Real.exp_pos _
  have hlogc : Real.log c = -Real.eulerMascheroniConstant := Real.log_exp _
  have hg_nn : ∀ t : ℝ, 0 ≤ g t := fun t ↦
    div_nonneg (Real.log_nonneg (by linarith [Real.exp_pos (-t)])) (by positivity)
  have hf_nn : ∀ t ∈ Set.Ioi c, 0 ≤ (Real.eulerMascheroniConstant + Real.log t) * g t := by
    intro t ht
    have hlogt : 0 ≤ Real.eulerMascheroniConstant + Real.log t := by
      linarith [Real.log_le_log hc_pos (le_of_lt ht), hlogc]
    exact mul_nonneg hlogt (hg_nn t)
  have hf_int : IntegrableOn (fun t : ℝ ↦ (Real.eulerMascheroniConstant + Real.log t) * g t)
      (Set.Ioi c) :=
    etaH_deriv_dom_integrableOn.mono_set (Set.Ioi_subset_Ioi hc_pos.le)
  have hsub1 : Set.Ioc (1 : ℝ) (3 / 2) ⊆ Set.Ioi c :=
    Set.Ioc_subset_Ioi_self.trans (Set.Ioi_subset_Ioi hc_lt_one.le)
  have hsub2 : Set.Ioc (3 / 2 : ℝ) 2 ⊆ Set.Ioi c :=
    Set.Ioc_subset_Ioi_self.trans (Set.Ioi_subset_Ioi (by linarith))
  have hsub3 : Set.Ioc (2 : ℝ) 3 ⊆ Set.Ioi c :=
    Set.Ioc_subset_Ioi_self.trans (Set.Ioi_subset_Ioi (by linarith))
  have hsub4 : Set.Ioc (3 : ℝ) 4 ⊆ Set.Ioi c :=
    Set.Ioc_subset_Ioi_self.trans (Set.Ioi_subset_Ioi (by linarith))
  have hunion : Set.Ioc (1 : ℝ) (3 / 2) ∪ Set.Ioc (3 / 2 : ℝ) 2 ∪ Set.Ioc (2 : ℝ) 3 ∪
      Set.Ioc (3 : ℝ) 4 ⊆ Set.Ioi c :=
    Set.union_subset (Set.union_subset (Set.union_subset hsub1 hsub2) hsub3) hsub4
  have hset_mono := MeasureTheory.setIntegral_mono_set hf_int
    (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ hf_nn t ht)
    (Filter.Eventually.of_forall fun _ hx ↦ hunion hx)
  have hdisj12 : Disjoint (Set.Ioc (1 : ℝ) (3 / 2)) (Set.Ioc (3 / 2 : ℝ) 2) :=
    Set.Ioc_disjoint_Ioc_of_le le_rfl
  have hdisj123 : Disjoint (Set.Ioc (1 : ℝ) (3 / 2) ∪ Set.Ioc (3 / 2 : ℝ) 2) (Set.Ioc (2 : ℝ) 3) :=
    Set.disjoint_union_left.mpr
      ⟨Set.Ioc_disjoint_Ioc_of_le (by norm_num), Set.Ioc_disjoint_Ioc_of_le le_rfl⟩
  have hdisj1234 : Disjoint (Set.Ioc (1 : ℝ) (3 / 2) ∪ Set.Ioc (3 / 2 : ℝ) 2 ∪ Set.Ioc (2 : ℝ) 3)
      (Set.Ioc (3 : ℝ) 4) :=
    Set.disjoint_union_left.mpr ⟨Set.disjoint_union_left.mpr
      ⟨Set.Ioc_disjoint_Ioc_of_le (by norm_num), Set.Ioc_disjoint_Ioc_of_le (by norm_num)⟩,
      Set.Ioc_disjoint_Ioc_of_le le_rfl⟩
  rw [MeasureTheory.setIntegral_union hdisj1234 measurableSet_Ioc
      (hf_int.mono_set (Set.union_subset (Set.union_subset hsub1 hsub2) hsub3))
      (hf_int.mono_set hsub4),
    MeasureTheory.setIntegral_union hdisj123 measurableSet_Ioc
      (hf_int.mono_set (Set.union_subset hsub1 hsub2)) (hf_int.mono_set hsub3),
    MeasureTheory.setIntegral_union hdisj12 measurableSet_Ioc
      (hf_int.mono_set hsub1) (hf_int.mono_set hsub2)] at hset_mono
  have h1 := etaH_deriv_piece_lower (a := 1) (b := 3 / 2) le_rfl (by norm_num)
  have h2 := etaH_deriv_piece_lower (a := 3 / 2) (b := 2) (by norm_num) (by norm_num)
  have h3 := etaH_deriv_piece_lower (a := 2) (b := 3) (by norm_num) (by norm_num)
  have h4 := etaH_deriv_piece_lower (a := 3) (b := 4) (by norm_num) (by norm_num)
  obtain ⟨he32_lo, he32_hi, he2_lo, he2_hi, he3_lo, he3_hi, he4_lo, he4_hi⟩ := exp_neg_quad_bounds
  have hg32 : (16 / 100 : ℝ) ≤
      (Real.exp (-(3 / 2 : ℝ)) - Real.exp (-(3 / 2 : ℝ)) ^ 2 / 2) /
        (1 + Real.exp (-(3 / 2 : ℝ))) :=
    le_trans (by norm_num) (quad_div_mono he32_lo.le he32_hi.le (by norm_num) (by norm_num))
  have hg2 : (11 / 100 : ℝ) ≤
      (Real.exp (-2) - Real.exp (-2) ^ 2 / 2) / (1 + Real.exp (-2)) :=
    le_trans (by norm_num) (quad_div_mono he2_lo.le he2_hi.le (by norm_num) (by norm_num))
  have hg3 : (45 / 1000 : ℝ) ≤
      (Real.exp (-3) - Real.exp (-3) ^ 2 / 2) / (1 + Real.exp (-3)) :=
    le_trans (by norm_num) (quad_div_mono he3_lo.le he3_hi.le (by norm_num) (by norm_num))
  have hg4 : (17 / 1000 : ℝ) ≤
      (Real.exp (-4) - Real.exp (-4) ^ 2 / 2) / (1 + Real.exp (-4)) :=
    le_trans (by norm_num) (quad_div_mono he4_lo.le he4_hi.le (by norm_num) (by norm_num))
  have hlog32 : Real.log (3 / 2) = Real.log 3 - Real.log 2 :=
    Real.log_div (by norm_num) (by norm_num)
  have hlog4 : Real.log 4 = 2 * Real.log 2 := Real.log_four_eq
  have hγ_gt : 577 / 1000 < Real.eulerMascheroniConstant := by
    linarith [Real.eulerMascheroniConstant_gt_d6]
  have hlog2_gt : 693 / 1000 < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog2_lt : Real.log 2 < 694 / 1000 := by linarith [Real.log_two_lt_d9]
  have hlog3_gt : 1098 / 1000 < Real.log 3 := by linarith [Real.log_three_gt_d9]
  have hlog3_lt : Real.log 3 < 1099 / 1000 := by linarith [Real.log_three_lt_d9]
  have hi1 : (39 / 100 : ℝ) ≤ Real.eulerMascheroniConstant * (3 / 2 - 1) +
      (3 / 2 * Real.log (3 / 2) - 3 / 2 - (1 * Real.log 1 - 1)) := by
    rw [Real.log_one, hlog32]; linarith
  have hi2 : (56 / 100 : ℝ) ≤ Real.eulerMascheroniConstant * (2 - 3 / 2) +
      (2 * Real.log 2 - 2 - (3 / 2 * Real.log (3 / 2) - 3 / 2)) := by
    rw [hlog32]; linarith
  have hi3 : (148 / 100 : ℝ) ≤ Real.eulerMascheroniConstant * (3 - 2) +
      (3 * Real.log 3 - 3 - (2 * Real.log 2 - 2)) := by linarith
  have hi4 : (182 / 100 : ℝ) ≤ Real.eulerMascheroniConstant * (4 - 3) +
      (4 * Real.log 4 - 4 - (3 * Real.log 3 - 3)) := by rw [hlog4]; linarith
  have hp1 : (16 / 100 : ℝ) * (39 / 100) ≤
      ∫ t in Set.Ioc (1 : ℝ) (3 / 2), (Real.eulerMascheroniConstant + Real.log t) * g t :=
    (mul_le_mul hg32 hi1 (by norm_num) (by linarith [hg32])).trans h1
  have hp2 : (11 / 100 : ℝ) * (56 / 100) ≤
      ∫ t in Set.Ioc (3 / 2 : ℝ) 2, (Real.eulerMascheroniConstant + Real.log t) * g t :=
    (mul_le_mul hg2 hi2 (by norm_num) (by linarith [hg2])).trans h2
  have hp3 : (45 / 1000 : ℝ) * (148 / 100) ≤
      ∫ t in Set.Ioc (2 : ℝ) 3, (Real.eulerMascheroniConstant + Real.log t) * g t :=
    (mul_le_mul hg3 hi3 (by norm_num) (by linarith [hg3])).trans h3
  have hp4 : (17 / 1000 : ℝ) * (182 / 100) ≤
      ∫ t in Set.Ioc (3 : ℝ) 4, (Real.eulerMascheroniConstant + Real.log t) * g t :=
    (mul_le_mul hg4 hi4 (by norm_num) (by linarith [hg4])).trans h4
  linarith

/-- Strict positivity of the real part of $\eta_H'(1, 1)$. -/
theorem pos_deriv_etaH_one_re : 0 < (deriv (fun s : ℂ ↦ etaH s 1) 1).re := by
  let g : ℝ → ℝ := fun t ↦ Real.log (1 + Real.exp (-t)) / (1 + Real.exp (-t))
  let f : ℝ → ℝ := fun t ↦ (Real.eulerMascheroniConstant + Real.log t) * g t
  let c : ℝ := Real.exp (-Real.eulerMascheroniConstant)
  have hc_pos : 0 < c := Real.exp_pos _
  have hsplit : Set.Ioc (0 : ℝ) c ∪ Set.Ioi c = Set.Ioi 0 := by
    ext t; simp only [Set.mem_union, Set.mem_Ioc, Set.mem_Ioi]; constructor
    · rintro (⟨h0, _⟩ | hc)
      · exact h0
      · exact hc_pos.trans hc
    · intro h0
      rcases le_or_gt t c with htc | htc
      · exact Or.inl ⟨h0, htc⟩
      · exact Or.inr htc
  have hint_tot : IntegrableOn f (Set.Ioi 0) := etaH_deriv_dom_integrableOn
  have hint_union : ∫ t in Set.Ioi (0 : ℝ), f t =
      (∫ t in Set.Ioc (0 : ℝ) c, f t) + (∫ t in Set.Ioi c, f t) := by
    rw [← hsplit]
    exact MeasureTheory.setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hint_tot.mono_set (hsplit ▸ Set.subset_union_left))
      (hint_tot.mono_set (hsplit ▸ Set.subset_union_right))
  rw [deriv_etaH_one_re_eq]
  change 0 < ∫ t in Set.Ioi (0 : ℝ), f t
  rw [hint_union]
  linarith [neg_part_etaH_deriv_one_bound, pos_part_etaH_deriv_one_bound]

/-- Erratum 6 (`C_H_Zeta.tex`:625–626): the introductory remark omits the alternating sign
`(-1)^v`, since `\eta_H^{(1)}(1) = -\gamma_{\widetilde{H}}(1) \ne \gamma_{\widetilde{H}}(1)`. -/
theorem erratum6_remark_etaH_deriv_one :
    iteratedDeriv 1 (fun s : ℂ ↦ etaH s 1) 1 ≠ gammaHTilde 1 ∧ gammaHTilde 1 ≠ 0 := by
  have hpos := pos_deriv_etaH_one_re
  have heq : iteratedDeriv 1 (fun s : ℂ ↦ etaH s 1) 1 = -gammaHTilde 1 := by
    simpa only [pow_one, neg_one_mul] using iteratedDeriv_etaH_one 1
  have hne0 : gammaHTilde 1 ≠ 0 := by
    intro h0
    rw [h0, neg_zero, iteratedDeriv_one] at heq
    rw [heq, Complex.zero_re] at hpos
    exact lt_irrefl 0 hpos
  refine ⟨fun h ↦ hne0 ?_, hne0⟩
  rw [heq] at h
  have h2 : (2 : ℂ) * gammaHTilde 1 = 0 := by linear_combination -h
  exact (mul_eq_zero.mp h2).resolve_left two_ne_zero

/-- Erratum 6 (`C_H_Zeta.tex`:582–583, 625–626): substituting `+\gamma_{\widetilde{H}}(v)` in
place of `\eta_H^{(v)}(1)` in Eqs. (39) and (40) at `n = 1` produces nonzero shifts
`2 \gamma_{\widetilde{H}}(1)` and `-4 \gamma_{\widetilde{H}}(1)`. -/
theorem erratum6_table_one_shift :
    let gammaO_printed_subst : ℂ :=
      (-1 : ℂ) ^ 1 * ((Real.log 2 : ℂ) / ((1 : ℂ) + 2) + (Real.eulerMascheroniConstant : ℂ)) *
          (Real.log 2 : ℂ) ^ 2 / ((1 : ℂ) + 1) -
        (1 / 2 : ℂ) * gammaH 1 1 +
        (-1 : ℂ) ^ 1 * ∑ v ∈ Finset.range 2, ((1 : ℕ).choose v : ℂ) *
          ((-1 : ℂ) ^ v * gammaH v 1 - gammaHTilde v) * (Real.log 2 : ℂ) ^ (1 - v)
    let dCoeff_printed_subst : ℂ :=
      -gammaH 1 (1 / 2) +
        2 * (-1 : ℂ) ^ 1 * ((Real.log 2 : ℂ) / ((1 : ℂ) + 2) +
          (Real.eulerMascheroniConstant : ℂ)) * (Real.log 2 : ℂ) ^ 2 / ((1 : ℂ) + 1) +
        2 * (-1 : ℂ) ^ 1 * ∑ v ∈ Finset.range 2, ((1 : ℕ).choose v : ℂ) *
          ((-1 : ℂ) ^ v * gammaH v 1 + gammaHTilde v) * (Real.log 2 : ℂ) ^ (1 - v)
    gammaO_printed_subst ≠ gammaO 1 ∧ dCoeff_printed_subst ≠ dCoeff 1 := by
  dsimp only
  have h0 : iteratedDeriv 0 (fun s : ℂ ↦ etaH s 1) 1 = gammaHTilde 0 := by
    simpa only [pow_zero, one_mul] using iteratedDeriv_etaH_one 0
  have h1 : iteratedDeriv 1 (fun s : ℂ ↦ etaH s 1) 1 = -gammaHTilde 1 := by
    simpa only [pow_one, neg_one_mul] using iteratedDeriv_etaH_one 1
  have hne0 := (erratum6_remark_etaH_deriv_one).2
  refine ⟨fun h ↦ hne0 ?_, fun h ↦ hne0 ?_⟩
  · rw [gammaO_eq 1] at h
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, h0, h1,
      Nat.choose_self, Nat.cast_one] at h
    have hdiff : (2 : ℂ) * gammaHTilde 1 = 0 := by linear_combination h
    exact (mul_eq_zero.mp hdiff).resolve_left two_ne_zero
  · rw [dCoeff_eq 1] at h
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, h0, h1,
      Nat.choose_self, Nat.cast_one] at h
    have hdiff : (-4 : ℂ) * gammaHTilde 1 = 0 := by linear_combination h
    exact (mul_eq_zero.mp hdiff).resolve_left (by norm_num)

end Papers.arxiv_2403_07123
