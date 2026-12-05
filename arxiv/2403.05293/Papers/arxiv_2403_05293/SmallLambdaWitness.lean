module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hristo Papazov, Scott Pesme, Nicolas
   Flammarion, "Leveraging Continuous Time to Understand Momentum When Training Diagonal Linear
   Networks", arXiv:2403.05293 (v1), https://arxiv.org/abs/2403.05293v1. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2403_05293.SmallLambdaLaw

import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Concrete $d = 2 > n = 1$ Non-Vacuity & Erratum #4 Witness for Appendix C.5

This module constructs an explicit $d = 2 > n = 1$ family of continuous-time DLN-MGF solutions
parameterised by $\lambda \in (0, 1/16)$ that jointly inhabits all 11 hypotheses of
`behavior_of_delta_asymptotics` (`SmallLambdaLaw`) and demonstrates that the main-text squared
display (`Sections/Implicit_Bias.tex:176`) fails with asymptotic ratio $2 \neq 1$ under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `behavior_of_delta_non_vacuity_and_squared_counterexample`.
-/

public section

namespace Papers.arxiv_2403_05293

open Asymptotics Filter MeasureTheory Set
open scoped ContDiff InnerProductSpace RealInnerProductSpace Topology

section Helpers

private lemma tendsto_euclidean_iff_sw {d : ℕ} {α : Type*} {l : Filter α}
    {f : α → EuclideanSpace ℝ (Fin d)} {x : EuclideanSpace ℝ (Fin d)} :
    Tendsto f l (𝓝 x) ↔ ∀ i, Tendsto (fun t ↦ (f t).ofLp i) l (𝓝 (x.ofLp i)) := by
  let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d ↦ ℝ)
  constructor
  · intro h i
    exact (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.continuousAt.tendsto.comp h
  · intro h
    have he : Tendsto (fun t ↦ e (f t)) l (𝓝 (e x)) :=
      tendsto_pi_nhds.mpr fun i ↦ by
        dsimp only [e]; simpa only [PiLp.coe_continuousLinearEquiv] using h i
    simpa only [Function.comp_def, ContinuousLinearEquiv.symm_apply_apply] using
      e.symm.continuous.continuousAt.tendsto.comp he

private lemma differentiable_of_contDiff_two_sw {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : ℝ → E} (hf : ContDiff ℝ 2 f) :
    Differentiable ℝ f ∧ Differentiable ℝ (deriv f) := by
  have h2 : ContDiff ℝ ((1 : ℕ∞ω) + 1) f := hf
  have hsucc := (contDiff_succ_iff_deriv (n := (1 : ℕ∞ω))).mp h2
  exact ⟨hsucc.1, (contDiff_one_iff_deriv.mp hsucc.2.2).1⟩

private lemma continuous_secondDeriv_sw {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) :
    Continuous (deriv (deriv f)) :=
  (contDiff_one_iff_deriv.mp ((contDiff_succ_iff_deriv (n := (1 : ℕ∞ω))).mp hf).2.2).2

private lemma wPlus_wMinus_ne_zero_sw {d : ℕ} {a b : EuclideanSpace ℝ (Fin d)}
    {i : Fin d} (hΔ : 0 < (balancedness a b).ofLp i) :
    (wPlus a b).ofLp i ≠ 0 ∧ (wMinus a b).ofLp i ≠ 0 := by
  rw [balancedness_ofLp_eq_abs_wPlus_mul_wMinus] at hΔ
  exact mul_ne_zero_iff.mp (abs_pos.mp hΔ)

private lemma deriv_ofLp_eq_sw {d : ℕ} {f : ℝ → EuclideanSpace ℝ (Fin d)}
    (hf : Differentiable ℝ f) (i : Fin d) (t : ℝ) :
    deriv (fun s ↦ (f s).ofLp i) t = (deriv f t).ofLp i :=
  (((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt t (hf t).hasDerivAt) :
    HasDerivAt (fun s ↦ (f s).ofLp i) ((deriv f t).ofLp i) t).deriv

private lemma integrableOn_Ici_of_continuousOn_nonneg_le {h : ℝ → ℝ}
    (hh : ContinuousOn h (Ici 0)) (hnn : ∀ t, 0 ≤ h t) {B : ℝ}
    (hbd : ∀ T ≥ 0, ∫ t in (0 : ℝ)..T, h t ≤ B) :
    IntegrableOn h (Ici 0) volume ∧ ∫ t in Ici (0 : ℝ), h t ≤ B := by
  have hloc : ∀ T : ℝ, IntegrableOn h (Ioc 0 T) volume := fun T ↦ by
    rcases le_or_gt 0 T with hT | hT
    · exact (hh.mono Icc_subset_Ici_self).integrableOn_Icc.mono_set Ioc_subset_Icc_self
    · rw [Ioc_eq_empty (not_lt.mpr hT.le)]; exact integrableOn_empty
  have hioi : IntegrableOn h (Ioi 0) volume := by
    refine integrableOn_Ioi_of_intervalIntegral_norm_bounded B 0 hloc tendsto_id ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
    have hnorm : ∫ t in (0 : ℝ)..T, ‖h t‖ = ∫ t in (0 : ℝ)..T, h t :=
      intervalIntegral.integral_congr fun t _ ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (hnn t)]
    rw [hnorm]
    exact hbd T hT
  have hici : IntegrableOn h (Ici 0) volume := by rwa [integrableOn_Ici_iff_integrableOn_Ioi]
  have hlim : Tendsto (fun T : ℝ ↦ ∫ t in (0 : ℝ)..T, h t) atTop
      (𝓝 (∫ t in Ici (0 : ℝ), h t)) := by
    rw [integral_Ici_eq_integral_Ioi]
    exact intervalIntegral_tendsto_integral_Ioi 0 hioi tendsto_id
  have hle : ∫ t in Ici (0 : ℝ), h t ≤ B :=
    le_of_tendsto hlim (eventually_ge_atTop (0 : ℝ) |>.mono fun T hT ↦ hbd T hT)
  exact ⟨hici, hle⟩

private lemma abs_sq_sub_sq_integral_le_sw {n d : ℕ}
    {X : Fin n → EuclideanSpace ℝ (Fin d)} {y : Fin n → ℝ} {lam : ℝ} (hlam : 0 < lam)
    {u v : ℝ → EuclideanSpace ℝ (Fin d)} (h : IsDLNMGFSolution X y lam u v) (i : Fin d)
    {t : ℝ} (ht : 0 ≤ t) :
    |2 * lam * ∫ s in (0 : ℝ)..t,
        ((deriv u s).ofLp i ^ 2 - (deriv v s).ofLp i ^ 2) *
          (1 - Real.exp (-(t - s) / lam))| ≤
      2 * lam * (1 - Real.exp (-t / lam)) *
        leastSquaresLoss X y (predictor (u 0) (v 0)) := by
  let E₀ := leastSquaresLoss X y (predictor (u 0) (v 0))
  rcases differentiable_of_contDiff_two_sw h.contDiff_u with ⟨_, hu2⟩
  rcases differentiable_of_contDiff_two_sw h.contDiff_v with ⟨_, hv2⟩
  let g : ℝ → ℝ := fun s ↦
    ((deriv u s).ofLp i ^ 2 - (deriv v s).ofLp i ^ 2) * (1 - Real.exp (-(t - s) / lam))
  let G : ℝ → ℝ := fun s ↦
    (‖deriv u s‖ ^ 2 + ‖deriv v s‖ ^ 2) * (1 - Real.exp (-t / lam))
  have hg_cont : Continuous g := by
    have hdu := ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp hu2.continuous).pow 2
    have hdv := ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp hv2.continuous).pow 2
    exact (hdu.sub hdv).mul (continuous_const.sub (Real.continuous_exp.comp
      (((continuous_const.sub continuous_id).neg).div_const lam)))
  have hG_cont : Continuous G :=
    ((hu2.continuous.norm.pow 2).add (hv2.continuous.norm.pow 2)).mul continuous_const
  have hof_le : ∀ x : EuclideanSpace ℝ (Fin d), x.ofLp i ^ 2 ≤ ‖x‖ ^ 2 := fun x ↦ by
    have h1 : |x.ofLp i| ≤ ‖x‖ := by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le x i
    simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h1 2
  have hmono : ∫ s in (0 : ℝ)..t, |g s| ≤ ∫ s in (0 : ℝ)..t, G s := by
    refine intervalIntegral.integral_mono_on ht (hg_cont.abs.intervalIntegrable 0 t)
      (hG_cont.intervalIntegrable 0 t) fun s hs ↦ ?_
    have hexp_ge : Real.exp (-t / lam) ≤ Real.exp (-(t - s) / lam) :=
      Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (by linarith [hs.1]) hlam.le)
    have hexp_le1 : Real.exp (-(t - s) / lam) ≤ 1 :=
      Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by linarith [hs.2]) hlam.le)
    have hker_nn : 0 ≤ 1 - Real.exp (-(t - s) / lam) := by linarith
    have hker_le : 1 - Real.exp (-(t - s) / lam) ≤ 1 - Real.exp (-t / lam) := by linarith
    have hdiff_le : |(deriv u s).ofLp i ^ 2 - (deriv v s).ofLp i ^ 2| ≤
        ‖deriv u s‖ ^ 2 + ‖deriv v s‖ ^ 2 := by
      calc |(deriv u s).ofLp i ^ 2 - (deriv v s).ofLp i ^ 2|
          ≤ |(deriv u s).ofLp i ^ 2| + |(deriv v s).ofLp i ^ 2| := abs_sub _ _
        _ = (deriv u s).ofLp i ^ 2 + (deriv v s).ofLp i ^ 2 := by
            rw [abs_of_nonneg (sq_nonneg _), abs_of_nonneg (sq_nonneg _)]
        _ ≤ ‖deriv u s‖ ^ 2 + ‖deriv v s‖ ^ 2 := add_le_add (hof_le _) (hof_le _)
    rw [abs_mul, abs_of_nonneg hker_nn]
    exact mul_le_mul hdiff_le hker_le hker_nn (by positivity)
  have hint_norm : ∫ s in (0 : ℝ)..t, (‖deriv u s‖ ^ 2 + ‖deriv v s‖ ^ 2) ≤ E₀ := by
    have hid := isDLNMGFSolution_energy_add_integral_eq h ht
    have hL := leastSquaresLoss_nonneg X y (predictor (u t) (v t))
    have hkin : 0 ≤ (lam / 2) * (‖deriv u t‖ ^ 2 + ‖deriv v t‖ ^ 2) := by positivity
    dsimp only [E₀]; linarith
  have hker0 : 0 ≤ 1 - Real.exp (-t / lam) := by
    have hexp := Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht)
      hlam.le)
    linarith
  have hint_G : ∫ s in (0 : ℝ)..t, G s ≤ (1 - Real.exp (-t / lam)) * E₀ := by
    change ∫ s in (0 : ℝ)..t, (‖deriv u s‖ ^ 2 + ‖deriv v s‖ ^ 2) * (1 - Real.exp (-t / lam)) ≤ _
    rw [intervalIntegral.integral_mul_const, mul_comm]
    exact mul_le_mul_of_nonneg_left hint_norm hker0
  have hint_abs := (intervalIntegral.abs_integral_le_integral_abs ht).trans (hmono.trans hint_G)
  rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * lam)]
  calc 2 * lam * |∫ s in (0 : ℝ)..t, g s|
      ≤ 2 * lam * ((1 - Real.exp (-t / lam)) * E₀) :=
        mul_le_mul_of_nonneg_left hint_abs (by positivity)
    _ = 2 * lam * (1 - Real.exp (-t / lam)) * E₀ := by ring

private lemma l2_acc_bound_sw {lam : ℝ} (hlam : 0 < lam)
    {p q : ℝ → ℝ} (hp : ContDiff ℝ 2 p) (hq : ContDiff ℝ 2 q)
    (hdp0 : deriv p 0 = 0)
    (hq_bd : ∀ t ≥ 0, |q t| ≤ 3) (hpq_bd : ∀ t ≥ 0, |p t * q t| ≤ 2)
    (hdp_bd : ∀ t ≥ 0, |deriv p t| ≤ 6)
    (hode : ∀ t ≥ 0, lam * deriv (deriv p) t + deriv p t + p t * q t ^ 2 = 0)
    {T : ℝ} (hT : 0 ≤ T)
    (hen : ∫ t in (0 : ℝ)..T, (deriv p t ^ 2 + deriv q t ^ 2) ≤ 2) :
    ∫ t in (0 : ℝ)..T, (lam * deriv (deriv p) t) ^ 2 ≤ 58 * lam := by
  rcases differentiable_of_contDiff_two_sw hp with ⟨hp1, hp2⟩
  rcases differentiable_of_contDiff_two_sw hq with ⟨hq1, hq2⟩
  have hp2_cont : Continuous (deriv (deriv p)) := continuous_secondDeriv_sw hp
  let G : ℝ → ℝ := fun t ↦ (lam / 2) * deriv p t ^ 2 + lam * deriv p t * (p t * q t ^ 2)
  let R : ℝ → ℝ := fun t ↦ deriv p t ^ 2 * q t ^ 2 + 2 * (p t * q t) * (deriv p t * deriv q t)
  let G' : ℝ → ℝ := fun t ↦ -(lam * deriv (deriv p) t) ^ 2 + lam * R t
  have hG_deriv : ∀ t ≥ (0 : ℝ), HasDerivAt G (G' t) t := fun t ht ↦ by
    have h1 : HasDerivAt (fun s ↦ (lam / 2) * deriv p s ^ 2)
        (lam * deriv p t * deriv (deriv p) t) t := by
      refine (((hp2 t).hasDerivAt.pow 2).const_mul (lam / 2)).congr_deriv ?_
      simp only [Nat.cast_ofNat]; ring
    have hq2d : HasDerivAt (fun s ↦ q s ^ 2) (2 * q t * deriv q t) t := by
      refine ((hq1 t).hasDerivAt.pow 2).congr_deriv ?_
      simp only [Nat.cast_ofNat]; ring
    have hpq2 : HasDerivAt (fun s ↦ p s * q s ^ 2)
        (deriv p t * q t ^ 2 + p t * (2 * q t * deriv q t)) t :=
      (hp1 t).hasDerivAt.mul hq2d
    have h2 : HasDerivAt (fun s ↦ (lam * deriv p s) * (p s * q s ^ 2))
        ((lam * deriv (deriv p) t) * (p t * q t ^ 2) +
          (lam * deriv p t) * (deriv p t * q t ^ 2 + p t * (2 * q t * deriv q t))) t :=
      ((hp2 t).hasDerivAt.const_mul lam).mul hpq2
    refine (h1.add h2).congr_deriv ?_
    have hode_t : deriv p t + p t * q t ^ 2 = -(lam * deriv (deriv p) t) := by
      linarith [hode t ht]
    calc lam * deriv p t * deriv (deriv p) t +
          (lam * deriv (deriv p) t * (p t * q t ^ 2) +
            lam * deriv p t * (deriv p t * q t ^ 2 + p t * (2 * q t * deriv q t)))
        = lam * deriv (deriv p) t * (deriv p t + p t * q t ^ 2) +
            lam * (deriv p t ^ 2 * q t ^ 2 + 2 * (p t * q t) * (deriv p t * deriv q t)) := by
            ring
      _ = lam * deriv (deriv p) t * (-(lam * deriv (deriv p) t)) + lam * R t := by
            rw [hode_t]
      _ = G' t := by dsimp [G']; ring
  have hG_cont : Continuous G :=
    ((continuous_const.mul (hp2.continuous.pow 2)).add
      ((continuous_const.mul hp2.continuous).mul (hp1.continuous.mul (hq1.continuous.pow 2))))
  have hA_cont : Continuous (fun t ↦ (lam * deriv (deriv p) t) ^ 2) :=
    (continuous_const.mul hp2_cont).pow 2
  have hR_cont : Continuous R :=
    ((hp2.continuous.pow 2).mul (hq1.continuous.pow 2)).add
      ((continuous_const.mul (hp1.continuous.mul hq1.continuous)).mul
        (hp2.continuous.mul hq2.continuous))
  have hG'_cont : Continuous G' := hA_cont.neg.add (continuous_const.mul hR_cont)
  have hftc : ∫ t in (0 : ℝ)..T, G' t = G T - G 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT hG_cont.continuousOn
      (fun t ht ↦ hG_deriv t ht.1.le) (hG'_cont.intervalIntegrable (μ := volume) 0 T)
  have hG0 : G 0 = 0 := by simp [G, hdp0]
  have hsplit : ∫ t in (0 : ℝ)..T, G' t =
      -(∫ t in (0 : ℝ)..T, (lam * deriv (deriv p) t) ^ 2) +
        lam * ∫ t in (0 : ℝ)..T, R t := by
    have hadd := intervalIntegral.integral_add
      (hA_cont.neg.intervalIntegrable (μ := volume) 0 T)
      (((continuous_const : Continuous fun _ : ℝ ↦ lam).mul hR_cont).intervalIntegrable
        (μ := volume) 0 T)
    change ∫ t in (0 : ℝ)..T, (-(lam * deriv (deriv p) t) ^ 2 + lam * R t) = _
    simpa only [Pi.neg_apply, Pi.mul_apply, intervalIntegral.integral_neg,
      intervalIntegral.integral_const_mul] using hadd
  rw [hsplit, hG0, sub_zero] at hftc
  have hGT_lb : -(36 * lam) ≤ G T := by
    have hkin : 0 ≤ (lam / 2) * deriv p T ^ 2 := by positivity
    have hprod_le : |p T * q T ^ 2| ≤ 6 := by
      rw [show p T * q T ^ 2 = (p T * q T) * q T by ring, abs_mul]
      exact (mul_le_mul (hpq_bd T hT) (hq_bd T hT) (abs_nonneg _) (by norm_num)).trans_eq
        (by norm_num)
    have hcross_le : |lam * deriv p T * (p T * q T ^ 2)| ≤ 36 * lam := by
      rw [abs_mul, abs_mul, abs_of_pos hlam]
      calc lam * |deriv p T| * |p T * q T ^ 2| ≤ lam * 6 * 6 := by
            gcongr; exact hdp_bd T hT
        _ = 36 * lam := by ring
    dsimp only [G]
    linarith [(abs_le.mp hcross_le).1]
  have hR_le : ∀ t ∈ Icc (0 : ℝ) T, R t ≤ 11 * (deriv p t ^ 2 + deriv q t ^ 2) := fun t ht ↦ by
    have hq_sq : q t ^ 2 ≤ 9 := by
      have h1 := pow_le_pow_left₀ (abs_nonneg _) (hq_bd t ht.1) 2
      rw [sq_abs] at h1; linarith
    have hterm1 : deriv p t ^ 2 * q t ^ 2 ≤ 9 * deriv p t ^ 2 := by
      nlinarith [sq_nonneg (deriv p t)]
    have hcross : 2 * (p t * q t) * (deriv p t * deriv q t) ≤
        2 * (deriv p t ^ 2 + deriv q t ^ 2) := by
      have h1 : 2 * (p t * q t) * (deriv p t * deriv q t) ≤
          2 * |p t * q t| * |deriv p t * deriv q t| := by
        calc 2 * (p t * q t) * (deriv p t * deriv q t)
            ≤ |2 * (p t * q t) * (deriv p t * deriv q t)| := le_abs_self _
          _ = 2 * |p t * q t| * |deriv p t * deriv q t| := by
              rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have hpq := hpq_bd t ht.1
      have h2 : 2 * |p t * q t| * |deriv p t * deriv q t| ≤ 4 * |deriv p t * deriv q t| := by
        calc 2 * |p t * q t| * |deriv p t * deriv q t|
            ≤ 2 * 2 * |deriv p t * deriv q t| := by gcongr
          _ = 4 * |deriv p t * deriv q t| := by ring
      have h3 : 2 * |deriv p t * deriv q t| ≤ deriv p t ^ 2 + deriv q t ^ 2 := by
        rw [abs_mul]
        nlinarith [sq_abs (deriv p t), sq_abs (deriv q t),
          sq_nonneg (|deriv p t| - |deriv q t|)]
      linarith
    dsimp only [R]
    nlinarith [sq_nonneg (deriv q t)]
  have hR_int : ∫ t in (0 : ℝ)..T, R t ≤ 22 := by
    have hsum_cont : Continuous (fun t ↦ 11 * (deriv p t ^ 2 + deriv q t ^ 2)) :=
      continuous_const.mul ((hp2.continuous.pow 2).add (hq2.continuous.pow 2))
    have hmono := intervalIntegral.integral_mono_on hT
      (hR_cont.intervalIntegrable (μ := volume) 0 T)
      (hsum_cont.intervalIntegrable (μ := volume) 0 T) hR_le
    rw [intervalIntegral.integral_const_mul] at hmono
    linarith
  have hlamR : lam * ∫ t in (0 : ℝ)..T, R t ≤ 22 * lam :=
    (mul_le_mul_of_nonneg_left hR_int hlam.le).trans_eq (by ring)
  linarith

end Helpers

section Witness

private lemma witness_estimates {lam : ℝ} (hlam : lam ∈ Ioo (0 : ℝ) (1 / 16))
    {u v : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hu0 : u 0 = !₂[(2 : ℝ), 2]) (hv0 : v 0 = !₂[(1 : ℝ), 0])
    (hsol : IsDLNMGFSolution (fun _ : Fin 1 ↦ !₂[(1 : ℝ), 0]) (fun _ ↦ 0) lam u v) :
    ∃ uInf vInf : EuclideanSpace ℝ (Fin 2),
      (∀ t ≥ 0, ∀ j, 0 < (balancedness (u t) (v t)).ofLp j) ∧
      Tendsto u atTop (𝓝 uInf) ∧
      Tendsto v atTop (𝓝 vInf) ∧
      (∀ j, 0 < (balancedness uInf vInf).ofLp j) ∧
      IntegrableOn (fun t ↦ (gradLeastSquaresLoss (fun _ : Fin 1 ↦ !₂[(1 : ℝ), 0]) (fun _ ↦ 0)
        (predictor (u t) (v t))).ofLp 0 ^ 2) (Ici 0) volume ∧
      (1 / 36 : ℝ) ≤ ∫ t in Ici (0 : ℝ), (gradLeastSquaresLoss (fun _ : Fin 1 ↦ !₂[(1 : ℝ), 0])
        (fun _ ↦ 0) (predictor (u t) (v t))).ofLp 0 ^ 2 ∧
      IntegrableOn (fun t ↦
        (lam * (deriv (deriv (fun s ↦ (wPlus (u s) (v s)).ofLp 0)) t /
          (wPlus (u t) (v t)).ofLp 0)) ^ 2) (Ici 0) volume ∧
      IntegrableOn (fun t ↦
        (lam * (deriv (deriv (fun s ↦ (wMinus (u s) (v s)).ofLp 0)) t /
          (wMinus (u t) (v t)).ofLp 0)) ^ 2) (Ici 0) volume ∧
      ∫ t in Ici (0 : ℝ),
        (lam * (deriv (deriv (fun s ↦ (wPlus (u s) (v s)).ofLp 0)) t /
          (wPlus (u t) (v t)).ofLp 0)) ^ 2 ≤ 1200 * lam ∧
      ∫ t in Ici (0 : ℝ),
        (lam * (deriv (deriv (fun s ↦ (wMinus (u s) (v s)).ofLp 0)) t /
          (wMinus (u t) (v t)).ofLp 0)) ^ 2 ≤ 1200 * lam := by
  let X : Fin 1 → EuclideanSpace ℝ (Fin 2) := fun _ ↦ !₂[(1 : ℝ), 0]
  let y : Fin 1 → ℝ := fun _ ↦ (0 : ℝ)
  have hlam0 : 0 < lam := hlam.1
  have hlam16 : lam ≤ 1 / 16 := hlam.2.le
  have hE₀ : leastSquaresLoss X y (predictor (u 0) (v 0)) = 2 := by
    rw [hu0, hv0, leastSquaresLoss_def]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Nat.cast_one,
      PiLp.inner_apply, Real.inner_apply, Fin.sum_univ_two, predictor_ofLp, X, y]
    norm_num
  have hgrad1_zero : ∀ θ : EuclideanSpace ℝ (Fin 2),
      (gradLeastSquaresLoss X y θ).ofLp 1 = 0 := fun θ ↦ by
    simp [gradLeastSquaresLoss_ofLp, X]
  have hcoord := (isDLNMGFSolution_iff_coord X y lam u v).mp hsol
  have hu1_const : ∀ t ≥ (0 : ℝ), (u t).ofLp 1 = 2 := fun t ht ↦ by
    let f : ℝ → ℝ := fun s ↦ (u s).ofLp 1 - 2
    have hf_c2 : ContDiff ℝ 2 f := (hcoord.1 1).sub contDiff_const
    have hf0 : f 0 = 0 := by simp [f, hu0]
    have hdf0 : deriv f 0 = 0 := by
      have hderiv : deriv f = deriv (fun s ↦ (u s).ofLp 1) := by ext s; exact deriv_sub_const 2
      rw [hderiv, hcoord.2.2.1 1]
    have hode : ∀ s ≥ 0, lam * deriv (deriv f) s + deriv f s + 0 * f s = 0 := fun s hs ↦ by
      have hderiv : deriv f = deriv (fun r ↦ (u r).ofLp 1) := by ext r; exact deriv_sub_const 2
      have hode_u := (hcoord.2.2.2.2 s hs 1).1
      rw [hgrad1_zero, zero_mul, add_zero] at hode_u
      rw [hderiv, zero_mul, add_zero]
      exact hode_u
    have hz := scalar_secondOrder_linear_ode_zero_of_zero hlam0 continuousOn_const
      hf_c2 le_rfl hf0 hdf0 hode t ht
    linarith
  have hv1_const : ∀ t ≥ (0 : ℝ), (v t).ofLp 1 = 0 := fun t ht ↦ by
    let f : ℝ → ℝ := fun s ↦ (v s).ofLp 1
    have hf_c2 : ContDiff ℝ 2 f := hcoord.2.1 1
    have hf0 : f 0 = 0 := by simp [f, hv0]
    have hdf0 : deriv f 0 = 0 := hcoord.2.2.2.1 1
    have hode : ∀ s ≥ 0, lam * deriv (deriv f) s + deriv f s + 0 * f s = 0 := fun s hs ↦ by
      have hode_v := (hcoord.2.2.2.2 s hs 1).2
      rw [hgrad1_zero, zero_mul, add_zero] at hode_v
      rw [zero_mul, add_zero]
      exact hode_v
    exact scalar_secondOrder_linear_ode_zero_of_zero hlam0 continuousOn_const
      hf_c2 le_rfl hf0 hdf0 hode t ht
  let a : ℝ → ℝ := fun t ↦ (u t).ofLp 0
  let b : ℝ → ℝ := fun t ↦ (v t).ofLp 0
  let g : ℝ → ℝ := fun t ↦ a t * b t
  have hg_eq : ∀ t, (gradLeastSquaresLoss X y (predictor (u t) (v t))).ofLp 0 = g t := fun t ↦ by
    simp only [gradLeastSquaresLoss_ofLp, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, Nat.cast_one, div_one, PiLp.inner_apply, Real.inner_apply,
      Fin.sum_univ_two, predictor_ofLp, X, y, g, a, b]
    norm_num
  have hL_eq : ∀ t, leastSquaresLoss X y (predictor (u t) (v t)) = (1 / 2 : ℝ) * g t ^ 2 :=
    fun t ↦ by
      simp only [leastSquaresLoss_def, Finset.univ_unique, Fin.default_eq_zero,
        Finset.sum_singleton, Nat.cast_one, PiLp.inner_apply, Real.inner_apply,
        Fin.sum_univ_two, predictor_ofLp, X, y, g, a, b]
      norm_num
  have hen_int : ∀ t ≥ (0 : ℝ), ∫ s in (0 : ℝ)..t, (‖deriv u s‖ ^ 2 + ‖deriv v s‖ ^ 2) ≤ 2 :=
    fun t ht ↦ by
      have hen := isDLNMGFSolution_energy_add_integral_eq hsol ht
      have hL_nn : 0 ≤ leastSquaresLoss X y (predictor (u t) (v t)) := leastSquaresLoss_nonneg _ _ _
      have hkin : 0 ≤ (lam / 2) * (‖deriv u t‖ ^ 2 + ‖deriv v t‖ ^ 2) := by positivity
      linarith
  have hg_bd : ∀ t ≥ (0 : ℝ), |g t| ≤ 2 := fun t ht ↦ by
    have hen := isDLNMGFSolution_energy_add_integral_eq hsol ht
    have hkin : 0 ≤ (lam / 2) * (‖deriv u t‖ ^ 2 + ‖deriv v t‖ ^ 2) := by positivity
    have hint : 0 ≤ ∫ s in (0 : ℝ)..t, (‖deriv u s‖ ^ 2 + ‖deriv v s‖ ^ 2) :=
      intervalIntegral.integral_nonneg ht fun _ _ ↦ by positivity
    have hsq : g t ^ 2 ≤ 2 ^ 2 := by rw [hL_eq] at hen; linarith
    exact abs_le.mpr (abs_le_of_sq_le_sq' hsq (by norm_num))
  have hsq_sub_bounds : ∀ t ≥ (0 : ℝ), 11 / 4 ≤ a t ^ 2 - b t ^ 2 ∧ a t ^ 2 - b t ^ 2 ≤ 13 / 4 :=
    fun t ht ↦ by
      have hid := isDLNMGFSolution_sq_sub_sq_eq hlam0 hsol 0 ht
      have habs := abs_sq_sub_sq_integral_le_sw hlam0 hsol 0 ht
      have h0diff : (u 0).ofLp 0 ^ 2 - (v 0).ofLp 0 ^ 2 = 3 := by
        rw [hu0, hv0]; norm_num
      have hmul : 2 * lam * (1 - Real.exp (-t / lam)) *
          leastSquaresLoss X y (predictor (u 0) (v 0)) ≤ 1 / 4 := by
        have hker : 1 - Real.exp (-t / lam) ≤ 1 := by linarith [Real.exp_pos (-t / lam)]
        have h1 : 2 * lam * (1 - Real.exp (-t / lam)) * 2 ≤ 2 * lam * 1 * 2 := by
          gcongr
        rw [hE₀]; linarith
      set I := 2 * lam * ∫ s in (0 : ℝ)..t,
        ((deriv u s).ofLp 0 ^ 2 - (deriv v s).ofLp 0 ^ 2) * (1 - Real.exp (-(t - s) / lam))
      have hI_le : |I| ≤ 1 / 4 := habs.trans hmul
      have hI_bounds := abs_le.mp hI_le
      change a t ^ 2 - b t ^ 2 = (u 0).ofLp 0 ^ 2 - (v 0).ofLp 0 ^ 2 + I at hid
      rw [h0diff] at hid
      constructor <;> linarith
  have hΔ_lb : ∀ t ≥ (0 : ℝ), ∀ j : Fin 2, 11 / 4 ≤ (balancedness (u t) (v t)).ofLp j :=
    fun t ht j ↦ by
      fin_cases j
      · rw [balancedness_ofLp]
        have h1 := (hsq_sub_bounds t ht).1
        change 11 / 4 ≤ |a t ^ 2 - b t ^ 2|
        exact h1.trans (le_abs_self _)
      · rw [balancedness_ofLp]
        change 11 / 4 ≤ |(u t).ofLp 1 ^ 2 - (v t).ofLp 1 ^ 2|
        rw [hu1_const t ht, hv1_const t ht]
        norm_num
  have hΔ_pos : ∀ t ≥ (0 : ℝ), ∀ j : Fin 2, 0 < (balancedness (u t) (v t)).ofLp j :=
    fun t ht j ↦ lt_of_lt_of_le (by norm_num) (hΔ_lb t ht j)
  have hsum_sq_le : ∀ t ≥ (0 : ℝ), a t ^ 2 + b t ^ 2 ≤ 6 := fun t ht ↦ by
    have hdiff_abs : |a t ^ 2 - b t ^ 2| ≤ 13 / 4 :=
      abs_le.mpr ⟨by linarith [(hsq_sub_bounds t ht).1], (hsq_sub_bounds t ht).2⟩
    have hdiff_sq : (a t ^ 2 - b t ^ 2) ^ 2 ≤ (13 / 4 : ℝ) ^ 2 := by
      have h1 := pow_le_pow_left₀ (abs_nonneg _) hdiff_abs 2
      rw [sq_abs] at h1; exact h1
    have hprod_sq : (a t * b t) ^ 2 ≤ 4 := by
      have h1 := pow_le_pow_left₀ (abs_nonneg _) (hg_bd t ht) 2
      rw [sq_abs] at h1; dsimp only [g] at h1; linarith
    have hsum_sq : (a t ^ 2 + b t ^ 2) ^ 2 ≤ 6 ^ 2 := by nlinarith
    nlinarith [sq_nonneg (a t), sq_nonneg (b t)]
  have ha_bd : ∀ t ≥ (0 : ℝ), |a t| ≤ 3 := fun t ht ↦ by
    have hsq : a t ^ 2 ≤ 3 ^ 2 := by linarith [hsum_sq_le t ht, sq_nonneg (b t)]
    exact abs_le.mpr (abs_le_of_sq_le_sq' hsq (by norm_num))
  have hb_bd : ∀ t ≥ (0 : ℝ), |b t| ≤ 3 := fun t ht ↦ by
    have hsq : b t ^ 2 ≤ 3 ^ 2 := by linarith [hsum_sq_le t ht, sq_nonneg (a t)]
    exact abs_le.mpr (abs_le_of_sq_le_sq' hsq (by norm_num))
  have hbdd : ∃ R : ℝ, ∀ t ≥ (0 : ℝ), ‖u t‖ ≤ R ∧ ‖v t‖ ≤ R := by
    refine ⟨4, fun t ht ↦ ?_⟩
    have hu_sq : ‖u t‖ ^ 2 ≤ 16 := by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
      simp only [Real.norm_eq_abs, sq_abs, hu1_const t ht]
      nlinarith [hsum_sq_le t ht, sq_nonneg (b t)]
    have hv_sq : ‖v t‖ ^ 2 ≤ 16 := by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
      simp only [Real.norm_eq_abs, sq_abs, hv1_const t ht]
      nlinarith [hsum_sq_le t ht, sq_nonneg (a t)]
    exact ⟨by nlinarith [norm_nonneg (u t)], by nlinarith [norm_nonneg (v t)]⟩
  obtain ⟨uInf, vInf, hu, hv, _, _, _⟩ := mgf_converges_of_bounded hlam0 hsol hbdd
  have hΔInf_pos : ∀ j : Fin 2, 0 < (balancedness uInf vInf).ofLp j := fun j ↦ by
    have hΔ_j : Tendsto (fun t ↦ (balancedness (u t) (v t)).ofLp j) atTop
        (𝓝 ((balancedness uInf vInf).ofLp j)) := by
      simp only [balancedness_ofLp]
      exact (((tendsto_euclidean_iff_sw.mp hu j).pow 2).sub
        ((tendsto_euclidean_iff_sw.mp hv j).pow 2)).abs
    have hle : (11 / 4 : ℝ) ≤ (balancedness uInf vInf).ofLp j :=
      ge_of_tendsto hΔ_j (eventually_ge_atTop (0 : ℝ) |>.mono fun t ht ↦ hΔ_lb t ht j)
    linarith
  have ha_c2 : ContDiff ℝ 2 a := hcoord.1 0
  have hb_c2 : ContDiff ℝ 2 b := hcoord.2.1 0
  rcases differentiable_of_contDiff_two_sw ha_c2 with ⟨ha1, ha2⟩
  rcases differentiable_of_contDiff_two_sw hb_c2 with ⟨hb1, hb2⟩
  rcases differentiable_of_contDiff_two_sw hsol.contDiff_u with ⟨hu1_d, _⟩
  rcases differentiable_of_contDiff_two_sw hsol.contDiff_v with ⟨hv1_d, _⟩
  have hda0 : deriv a 0 = 0 := hcoord.2.2.1 0
  have hdb0 : deriv b 0 = 0 := hcoord.2.2.2.1 0
  have hode_a : ∀ t ≥ (0 : ℝ), lam * deriv (deriv a) t + deriv a t + a t * b t ^ 2 = 0 :=
    fun t ht ↦ by
      have h1 := (hcoord.2.2.2.2 t ht 0).1
      rw [hg_eq] at h1
      change lam * deriv (deriv a) t + deriv a t + g t * b t = 0 at h1
      dsimp only [g] at h1
      linarith
  have hode_b : ∀ t ≥ (0 : ℝ), lam * deriv (deriv b) t + deriv b t + b t * a t ^ 2 = 0 :=
    fun t ht ↦ by
      have h1 := (hcoord.2.2.2.2 t ht 0).2
      rw [hg_eq] at h1
      change lam * deriv (deriv b) t + deriv b t + g t * a t = 0 at h1
      dsimp only [g] at h1
      linarith
  have hda_bd : ∀ t ≥ (0 : ℝ), |deriv a t| ≤ 6 := fun t ht ↦
    Optimization.ode_regularity_linfty hlam0 (fun s _ ↦ (ha2 s).hasDerivAt) hda0
      ((ha1.continuous.mul (hb1.continuous.pow 2)).continuousOn) hode_a
      (fun s hs ↦ by
        change |a s * b s ^ 2| ≤ 6
        rw [show a s * b s ^ 2 = (a s * b s) * b s by ring, abs_mul]
        exact (mul_le_mul (hg_bd s hs) (hb_bd s hs) (abs_nonneg _) (by norm_num)).trans_eq
          (by norm_num))
      ht
  have hdb_bd : ∀ t ≥ (0 : ℝ), |deriv b t| ≤ 6 := fun t ht ↦
    Optimization.ode_regularity_linfty hlam0 (fun s _ ↦ (hb2 s).hasDerivAt) hdb0
      ((hb1.continuous.mul (ha1.continuous.pow 2)).continuousOn) hode_b
      (fun s hs ↦ by
        change |b s * a s ^ 2| ≤ 6
        rw [show b s * a s ^ 2 = (a s * b s) * a s by ring, abs_mul]
        exact (mul_le_mul (hg_bd s hs) (ha_bd s hs) (abs_nonneg _) (by norm_num)).trans_eq
          (by norm_num))
      ht
  have hderiv_sq_le : ∀ t, deriv a t ^ 2 + deriv b t ^ 2 ≤ ‖deriv u t‖ ^ 2 + ‖deriv v t‖ ^ 2 :=
    fun t ↦ by
      rw [deriv_ofLp_eq_sw hu1_d 0 t, deriv_ofLp_eq_sw hv1_d 0 t]
      have hdu_le : (deriv u t).ofLp 0 ^ 2 ≤ ‖deriv u t‖ ^ 2 := by
        have h1 : |(deriv u t).ofLp 0| ≤ ‖deriv u t‖ := by
          simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (deriv u t) 0
        simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h1 2
      have hdv_le : (deriv v t).ofLp 0 ^ 2 ≤ ‖deriv v t‖ ^ 2 := by
        have h1 : |(deriv v t).ofLp 0| ≤ ‖deriv v t‖ := by
          simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (deriv v t) 0
        simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h1 2
      exact add_le_add hdu_le hdv_le
  have hderiv_int_le : ∀ T ≥ (0 : ℝ), ∫ t in (0 : ℝ)..T, (deriv a t ^ 2 + deriv b t ^ 2) ≤ 2 :=
    fun T hT ↦ by
      have h1_cont : Continuous (fun t ↦ deriv a t ^ 2 + deriv b t ^ 2) :=
        (ha2.continuous.pow 2).add (hb2.continuous.pow 2)
      have h2_cont : Continuous (fun t ↦ ‖deriv u t‖ ^ 2 + ‖deriv v t‖ ^ 2) :=
        ((differentiable_of_contDiff_two_sw hsol.contDiff_u).2.continuous.norm.pow 2).add
          ((differentiable_of_contDiff_two_sw hsol.contDiff_v).2.continuous.norm.pow 2)
      exact (intervalIntegral.integral_mono_on hT (h1_cont.intervalIntegrable 0 T)
        (h2_cont.intervalIntegrable 0 T) fun t _ ↦ hderiv_sq_le t).trans (hen_int T hT)
  have hg_sq_le : ∀ T ≥ (0 : ℝ), ∫ t in (0 : ℝ)..T, g t ^ 2 ≤ 3 := fun T hT ↦ by
    let F : ℝ → ℝ := fun t ↦ lam * (a t * deriv a t + b t * deriv b t) +
      (1 / 2 : ℝ) * (a t ^ 2 + b t ^ 2)
    let F' : ℝ → ℝ := fun t ↦ lam * (deriv a t ^ 2 + deriv b t ^ 2) - 2 * g t ^ 2
    have hF_deriv : ∀ t ≥ (0 : ℝ), HasDerivAt F (F' t) t := fun t ht ↦ by
      have hda := ((ha1 t).hasDerivAt.mul (ha2 t).hasDerivAt)
      have hdb := ((hb1 t).hasDerivAt.mul (hb2 t).hasDerivAt)
      have ha2d : HasDerivAt (fun s ↦ a s ^ 2) (2 * a t * deriv a t) t := by
        refine ((ha1 t).hasDerivAt.pow 2).congr_deriv ?_; simp only [Nat.cast_ofNat]; ring
      have hb2d : HasDerivAt (fun s ↦ b s ^ 2) (2 * b t * deriv b t) t := by
        refine ((hb1 t).hasDerivAt.pow 2).congr_deriv ?_; simp only [Nat.cast_ofNat]; ring
      refine (((hda.add hdb).const_mul lam).add ((ha2d.add hb2d).const_mul (1 / 2))).congr_deriv ?_
      have hoa : lam * deriv (deriv a) t + deriv a t = -(a t * b t ^ 2) := by
        linarith [hode_a t ht]
      have hob : lam * deriv (deriv b) t + deriv b t = -(b t * a t ^ 2) := by
        linarith [hode_b t ht]
      calc lam * (deriv a t * deriv a t + a t * deriv (deriv a) t +
              (deriv b t * deriv b t + b t * deriv (deriv b) t)) +
            (1 / 2 : ℝ) * (2 * a t * deriv a t + 2 * b t * deriv b t)
          = lam * (deriv a t ^ 2 + deriv b t ^ 2) +
              a t * (lam * deriv (deriv a) t + deriv a t) +
              b t * (lam * deriv (deriv b) t + deriv b t) := by ring
        _ = lam * (deriv a t ^ 2 + deriv b t ^ 2) +
              a t * (-(a t * b t ^ 2)) + b t * (-(b t * a t ^ 2)) := by rw [hoa, hob]
        _ = F' t := by dsimp [F', g]; ring
    have hF_cont : Continuous F :=
      (continuous_const.mul ((ha1.continuous.mul ha2.continuous).add
        (hb1.continuous.mul hb2.continuous))).add
        (continuous_const.mul ((ha1.continuous.pow 2).add (hb1.continuous.pow 2)))
    have hF'_cont : Continuous F' :=
      (continuous_const.mul ((ha2.continuous.pow 2).add (hb2.continuous.pow 2))).sub
        (continuous_const.mul ((ha1.continuous.mul hb1.continuous).pow 2))
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT hF_cont.continuousOn
      (fun t ht ↦ hF_deriv t ht.1.le) (hF'_cont.intervalIntegrable (μ := volume) 0 T)
    have hsplit : ∫ t in (0 : ℝ)..T, F' t =
        lam * (∫ t in (0 : ℝ)..T, (deriv a t ^ 2 + deriv b t ^ 2)) -
          2 * ∫ t in (0 : ℝ)..T, g t ^ 2 := by
      have hsub := intervalIntegral.integral_sub
        (((continuous_const : Continuous fun _ : ℝ ↦ lam).mul ((ha2.continuous.pow 2).add
          (hb2.continuous.pow 2))).intervalIntegrable (μ := volume) 0 T)
        (((continuous_const : Continuous fun _ : ℝ ↦ (2 : ℝ)).mul
          ((ha1.continuous.mul hb1.continuous).pow 2)).intervalIntegrable (μ := volume) 0 T)
      change ∫ t in (0 : ℝ)..T,
        (lam * (deriv a t ^ 2 + deriv b t ^ 2) - 2 * g t ^ 2) = _
      simpa only [Pi.mul_apply, Pi.pow_apply, Pi.add_apply, g,
        intervalIntegral.integral_const_mul] using hsub
    have hF0 : F 0 = 5 / 2 := by
      have ha0 : a 0 = 2 := by simp [a, hu0]
      have hb0 : b 0 = 1 := by simp [b, hv0]
      dsimp [F]
      rw [ha0, hb0, hda0, hdb0]
      norm_num
    rw [hsplit, hF0] at hftc
    have hFT_lb : -(36 * lam) ≤ F T := by
      have hsq_nn : 0 ≤ (1 / 2 : ℝ) * (a T ^ 2 + b T ^ 2) := by positivity
      have habs : |lam * (a T * deriv a T + b T * deriv b T)| ≤ 36 * lam := by
        rw [abs_mul, abs_of_pos hlam0]
        have hsum : |a T * deriv a T + b T * deriv b T| ≤ 36 := by
          refine (abs_add_le _ _).trans ?_
          rw [abs_mul, abs_mul]
          have h1 : |a T| * |deriv a T| ≤ 3 * 6 :=
            mul_le_mul (ha_bd T hT) (hda_bd T hT) (abs_nonneg _) (by norm_num)
          have h2 : |b T| * |deriv b T| ≤ 3 * 6 :=
            mul_le_mul (hb_bd T hT) (hdb_bd T hT) (abs_nonneg _) (by norm_num)
          linarith
        nlinarith
      dsimp only [F]
      linarith [(abs_le.mp habs).1]
    have hlam_int : lam * ∫ t in (0 : ℝ)..T, (deriv a t ^ 2 + deriv b t ^ 2) ≤ 2 * lam :=
      (mul_le_mul_of_nonneg_left (hderiv_int_le T hT) hlam0.le).trans_eq (mul_comm _ _)
    linarith
  have hg_cont : Continuous (fun t ↦ g t ^ 2) :=
    (ha1.continuous.mul hb1.continuous).pow 2
  obtain ⟨hgrad_ici, _⟩ := integrableOn_Ici_of_continuousOn_nonneg_le hg_cont.continuousOn
    (fun t ↦ sq_nonneg (g t)) hg_sq_le
  have hg_ge_one : ∀ t ∈ Icc (0 : ℝ) (1 / 36), 1 ≤ g t := fun t ht ↦ by
    by_cases ht0 : t = 0
    · subst ht0; simp [g, a, b, hu0, hv0]
    · have ht_pos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
      have hg_deriv : ∀ s ∈ Ioo (0 : ℝ) t,
          HasDerivAt g (deriv a s * b s + a s * deriv b s) s := fun s _ ↦
        (ha1 s).hasDerivAt.mul (hb1 s).hasDerivAt
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g
        (fun s ↦ deriv a s * b s + a s * deriv b s) ht_pos
        (ha1.continuous.mul hb1.continuous).continuousOn hg_deriv
      have hc0 : 0 ≤ c := hc.1.le
      have hder_bd : |deriv a c * b c + a c * deriv b c| ≤ 36 := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul]
        have h1 := mul_le_mul (hda_bd c hc0) (hb_bd c hc0) (abs_nonneg _) (by norm_num)
        have h2 := mul_le_mul (ha_bd c hc0) (hdb_bd c hc0) (abs_nonneg _) (by norm_num)
        linarith
      have hslope_eq : g t - g 0 = (deriv a c * b c + a c * deriv b c) * (t - 0) := by
        have htne : t - 0 ≠ 0 := sub_ne_zero.mpr ht_pos.ne'
        rw [hslope, div_mul_cancel₀ _ htne]
      have hdiff_le : |g t - g 0| ≤ 1 := by
        rw [hslope_eq, abs_mul, sub_zero, abs_of_pos ht_pos]
        exact (mul_le_mul hder_bd ht.2 ht_pos.le (by norm_num)).trans (by norm_num)
      have hg0 : g 0 = 2 := by simp [g, a, b, hu0, hv0]
      linarith [(abs_le.mp hdiff_le).1]
  have hgrad_lb : (1 / 36 : ℝ) ≤ ∫ t in Ici (0 : ℝ),
      (gradLeastSquaresLoss X y (predictor (u t) (v t))).ofLp 0 ^ 2 := by
    have hsub : Icc (0 : ℝ) (1 / 36) ⊆ Ici (0 : ℝ) := fun t ht ↦ ht.1
    have h1 : (1 / 36 : ℝ) = ∫ _ in Icc (0 : ℝ) (1 / 36), (1 : ℝ) := by
      rw [setIntegral_const, Measure.real_def, Real.volume_Icc,
        ENNReal.toReal_ofReal (by norm_num), smul_eq_mul]
      norm_num
    have h2 : ∫ _ in Icc (0 : ℝ) (1 / 36), (1 : ℝ) ≤
        ∫ t in Icc (0 : ℝ) (1 / 36), g t ^ 2 := by
      refine setIntegral_mono_on continuousOn_const.integrableOn_Icc
        (hg_cont.continuousOn.integrableOn_Icc) measurableSet_Icc fun t ht ↦ ?_
      have hgt := hg_ge_one t ht
      nlinarith
    have h3 : ∫ t in Icc (0 : ℝ) (1 / 36), g t ^ 2 ≤ ∫ t in Ici (0 : ℝ), g t ^ 2 :=
      setIntegral_mono_set hgrad_ici (Eventually.of_forall fun _ ↦ sq_nonneg _)
        (Eventually.of_forall fun _ ht ↦ hsub ht)
    have hgrad_ici' : ∫ t in Ici (0 : ℝ), g t ^ 2 = ∫ t in Ici (0 : ℝ),
        (gradLeastSquaresLoss X y (predictor (u t) (v t))).ofLp 0 ^ 2 :=
      setIntegral_congr_fun measurableSet_Ici fun t _ ↦ by dsimp only; rw [hg_eq t]
    linarith
  have hwP_d2 : ∀ t, deriv (deriv (fun s ↦ (wPlus (u s) (v s)).ofLp 0)) t =
      deriv (deriv a) t + deriv (deriv b) t := fun t ↦ by
    have h1 : deriv (fun s ↦ (wPlus (u s) (v s)).ofLp 0) = fun s ↦ deriv a s + deriv b s := by
      ext s; simp only [wPlus_ofLp]; exact deriv_add (ha1 s) (hb1 s)
    rw [h1]
    exact deriv_add (ha2 t) (hb2 t)
  have hwM_d2 : ∀ t, deriv (deriv (fun s ↦ (wMinus (u s) (v s)).ofLp 0)) t =
      deriv (deriv a) t - deriv (deriv b) t := fun t ↦ by
    have h1 : deriv (fun s ↦ (wMinus (u s) (v s)).ofLp 0) = fun s ↦ deriv a s - deriv b s := by
      ext s; simp only [wMinus_ofLp]; exact deriv_sub (ha1 s) (hb1 s)
    rw [h1]
    exact deriv_sub (ha2 t) (hb2 t)
  have hw_sq_lb : ∀ t ≥ (0 : ℝ), (1 / 5 : ℝ) ≤ (wPlus (u t) (v t)).ofLp 0 ^ 2 ∧
      (1 / 5 : ℝ) ≤ (wMinus (u t) (v t)).ofLp 0 ^ 2 := fun t ht ↦ by
    have hwP_ub : |(wPlus (u t) (v t)).ofLp 0| ≤ 6 := by
      rw [wPlus_ofLp]; change |a t + b t| ≤ 6
      exact ((abs_add_le _ _).trans (add_le_add (ha_bd t ht) (hb_bd t ht))).trans_eq (by norm_num)
    have hwM_ub : |(wMinus (u t) (v t)).ofLp 0| ≤ 6 := by
      rw [wMinus_ofLp]; change |a t - b t| ≤ 6
      exact ((abs_sub _ _).trans (add_le_add (ha_bd t ht) (hb_bd t ht))).trans_eq (by norm_num)
    have hbal_t : 11 / 4 ≤ |(wPlus (u t) (v t)).ofLp 0| * |(wMinus (u t) (v t)).ofLp 0| := by
      rw [← abs_mul, ← balancedness_ofLp_eq_abs_wPlus_mul_wMinus]
      exact hΔ_lb t ht 0
    have hwP_lb : 11 / 24 ≤ |(wPlus (u t) (v t)).ofLp 0| := by
      have hmul : |(wPlus (u t) (v t)).ofLp 0| * |(wMinus (u t) (v t)).ofLp 0| ≤
          |(wPlus (u t) (v t)).ofLp 0| * 6 :=
        mul_le_mul_of_nonneg_left hwM_ub (abs_nonneg _)
      linarith
    have hwM_lb : 11 / 24 ≤ |(wMinus (u t) (v t)).ofLp 0| := by
      have hmul : |(wPlus (u t) (v t)).ofLp 0| * |(wMinus (u t) (v t)).ofLp 0| ≤
          6 * |(wMinus (u t) (v t)).ofLp 0| :=
        mul_le_mul_of_nonneg_right hwP_ub (abs_nonneg _)
      linarith
    have hP_sq : (11 / 24 : ℝ) ^ 2 ≤ (wPlus (u t) (v t)).ofLp 0 ^ 2 := by
      simpa [sq_abs] using pow_le_pow_left₀ (by norm_num) hwP_lb 2
    have hM_sq : (11 / 24 : ℝ) ^ 2 ≤ (wMinus (u t) (v t)).ofLp 0 ^ 2 := by
      simpa [sq_abs] using pow_le_pow_left₀ (by norm_num) hwM_lb 2
    exact ⟨by linarith, by linarith⟩
  have haccA_le : ∀ T ≥ (0 : ℝ), ∫ t in (0 : ℝ)..T, (lam * deriv (deriv a) t) ^ 2 ≤ 58 * lam :=
    fun T hT ↦ l2_acc_bound_sw hlam0 ha_c2 hb_c2 hda0 hb_bd hg_bd hda_bd hode_a hT
      (hderiv_int_le T hT)
  have haccB_le : ∀ T ≥ (0 : ℝ), ∫ t in (0 : ℝ)..T, (lam * deriv (deriv b) t) ^ 2 ≤ 58 * lam :=
    fun T hT ↦ l2_acc_bound_sw hlam0 hb_c2 ha_c2 hdb0 ha_bd
      (fun t ht ↦ by rw [mul_comm]; exact hg_bd t ht) hdb_bd hode_b hT
      ((intervalIntegral.integral_congr fun _ _ ↦ by ring).trans_le (hderiv_int_le T hT))
  have ha2_cont : Continuous (deriv (deriv a)) := continuous_secondDeriv_sw ha_c2
  have hb2_cont : Continuous (deriv (deriv b)) := continuous_secondDeriv_sw hb_c2
  have haccA_cont : Continuous (fun t ↦ (lam * deriv (deriv a) t) ^ 2) :=
    (continuous_const.mul ha2_cont).pow 2
  have haccB_cont : Continuous (fun t ↦ (lam * deriv (deriv b) t) ^ 2) :=
    (continuous_const.mul hb2_cont).pow 2
  let fP : ℝ → ℝ := fun t ↦ (lam * (deriv (deriv (fun s ↦ (wPlus (u s) (v s)).ofLp 0)) t /
    (wPlus (u t) (v t)).ofLp 0)) ^ 2
  let fM : ℝ → ℝ := fun t ↦ (lam * (deriv (deriv (fun s ↦ (wMinus (u s) (v s)).ofLp 0)) t /
    (wMinus (u t) (v t)).ofLp 0)) ^ 2
  have hfP_c2 : ContDiff ℝ 2 (fun s ↦ (wPlus (u s) (v s)).ofLp 0) := by
    simpa only [wPlus_ofLp] using ha_c2.add hb_c2
  have hfM_c2 : ContDiff ℝ 2 (fun s ↦ (wMinus (u s) (v s)).ofLp 0) := by
    simpa only [wMinus_ofLp] using ha_c2.sub hb_c2
  have hfP_contOn : ContinuousOn fP (Ici 0) :=
    (continuousOn_const.mul (ContinuousOn.div (s := Ici 0)
      (continuous_secondDeriv_sw hfP_c2).continuousOn
      (differentiable_of_contDiff_two_sw hfP_c2).1.continuous.continuousOn
      fun t ht ↦ (wPlus_wMinus_ne_zero_sw (hΔ_pos t ht 0)).1)).pow 2
  have hfM_contOn : ContinuousOn fM (Ici 0) :=
    (continuousOn_const.mul (ContinuousOn.div (s := Ici 0)
      (continuous_secondDeriv_sw hfM_c2).continuousOn
      (differentiable_of_contDiff_two_sw hfM_c2).1.continuous.continuousOn
      fun t ht ↦ (wPlus_wMinus_ne_zero_sw (hΔ_pos t ht 0)).2)).pow 2
  have hbound_to_ici : ∀ (f : ℝ → ℝ), ContinuousOn f (Ici 0) →
      (∀ t ≥ (0 : ℝ), f t ≤ 10 * ((lam * deriv (deriv a) t) ^ 2 + (lam * deriv (deriv b) t) ^ 2)) →
      (∀ t, 0 ≤ f t) →
      IntegrableOn f (Ici 0) volume ∧ ∫ t in Ici (0 : ℝ), f t ≤ 1200 * lam := by
    intro f hf_c hf_le hf_nn
    refine integrableOn_Ici_of_continuousOn_nonneg_le hf_c hf_nn fun T hT ↦ ?_
    have hdom_cont : Continuous (fun t ↦
        10 * ((lam * deriv (deriv a) t) ^ 2 + (lam * deriv (deriv b) t) ^ 2)) :=
      continuous_const.mul (haccA_cont.add haccB_cont)
    have hf_int : IntervalIntegrable f volume 0 T :=
      (hf_c.mono (by rw [uIcc_of_le hT]; exact Icc_subset_Ici_self)).intervalIntegrable
    have hmono := intervalIntegral.integral_mono_on hT hf_int
      (hdom_cont.intervalIntegrable (μ := volume) 0 T) fun t ht ↦ hf_le t ht.1
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add (haccA_cont.intervalIntegrable (μ := volume) 0 T)
        (haccB_cont.intervalIntegrable (μ := volume) 0 T)] at hmono
    linarith [haccA_le T hT, haccB_le T hT]
  obtain ⟨hfP_ici, hfP_ub⟩ := hbound_to_ici fP hfP_contOn (fun t ht ↦ by
    have hsq_num : (lam * (deriv (deriv a) t + deriv (deriv b) t)) ^ 2 ≤
        2 * ((lam * deriv (deriv a) t) ^ 2 + (lam * deriv (deriv b) t) ^ 2) := by
      nlinarith [sq_nonneg (lam * deriv (deriv a) t - lam * deriv (deriv b) t)]
    have hden := (hw_sq_lb t ht).1
    have hfP_eq : fP t = (lam * (deriv (deriv a) t + deriv (deriv b) t)) ^ 2 /
        (wPlus (u t) (v t)).ofLp 0 ^ 2 := by
      dsimp [fP]; rw [hwP_d2 t]; ring
    rw [hfP_eq, div_le_iff₀ (by linarith)]
    nlinarith) (fun _ ↦ sq_nonneg _)
  obtain ⟨hfM_ici, hfM_ub⟩ := hbound_to_ici fM hfM_contOn (fun t ht ↦ by
    have hsq_num : (lam * (deriv (deriv a) t - deriv (deriv b) t)) ^ 2 ≤
        2 * ((lam * deriv (deriv a) t) ^ 2 + (lam * deriv (deriv b) t) ^ 2) := by
      nlinarith [sq_nonneg (lam * deriv (deriv a) t + lam * deriv (deriv b) t)]
    have hden := (hw_sq_lb t ht).2
    have hfM_eq : fM t = (lam * (deriv (deriv a) t - deriv (deriv b) t)) ^ 2 /
        (wMinus (u t) (v t)).ofLp 0 ^ 2 := by
      dsimp [fM]; rw [hwM_d2 t]; ring
    rw [hfM_eq, div_le_iff₀ (by linarith)]
    nlinarith) (fun _ ↦ sq_nonneg _)
  have hgrad_int : IntegrableOn (fun t ↦ (gradLeastSquaresLoss X y
      (predictor (u t) (v t))).ofLp 0 ^ 2) (Ici 0) volume :=
    hgrad_ici.congr_fun (fun t _ ↦ by dsimp only; rw [hg_eq t]) measurableSet_Ici
  exact ⟨uInf, vInf, hΔ_pos, hu, hv, hΔInf_pos, hgrad_int, hgrad_lb, hfP_ici, hfM_ici,
    hfP_ub, hfM_ub⟩

/-- **Verified Joint Non-Vacuity & Erratum #4 Squared-Display Counterexample ($d = 2 > n = 1$)**:
with $X_0 = (1, 0)$, $y_0 = 0$, $u_0 = (2, 2)$, $v_0 = (1, 0)$, and $\lambda \in (0, 1/16)$, the
resulting family of MGF trajectories jointly satisfies all 11 assumptions of
`behavior_of_delta_asymptotics` at coordinate $i = 0$ and refutes the squared display of
`Sections/Implicit_Bias.tex:176` with asymptotic ratio $2 \neq 1$. -/
theorem behavior_of_delta_non_vacuity_and_squared_counterexample :
    let X : Fin 1 → EuclideanSpace ℝ (Fin 2) := fun _ ↦ !₂[(1 : ℝ), 0]
    let y : Fin 1 → ℝ := fun _ ↦ (0 : ℝ)
    let u₀ : EuclideanSpace ℝ (Fin 2) := !₂[(2 : ℝ), 2]
    let v₀ : EuclideanSpace ℝ (Fin 2) := !₂[(1 : ℝ), 0]
    ∃ (u v : ℝ → ℝ → EuclideanSpace ℝ (Fin 2)) (uInf vInf : ℝ → EuclideanSpace ℝ (Fin 2)),
      (∀ lam > 0, u lam 0 = u₀ ∧ v lam 0 = v₀) ∧
      (∀ᶠ lam in 𝓝[>] (0 : ℝ), IsDLNMGFSolution X y lam (u lam) (v lam)) ∧
      (∀ᶠ lam in 𝓝[>] (0 : ℝ),
        ∀ t ≥ 0, ∀ j, 0 < (balancedness (u lam t) (v lam t)).ofLp j) ∧
      (∀ᶠ lam in 𝓝[>] (0 : ℝ), Tendsto (u lam) atTop (𝓝 (uInf lam))) ∧
      (∀ᶠ lam in 𝓝[>] (0 : ℝ), Tendsto (v lam) atTop (𝓝 (vInf lam))) ∧
      (∀ᶠ lam in 𝓝[>] (0 : ℝ), ∀ j, 0 < (balancedness (uInf lam) (vInf lam)).ofLp j) ∧
      (∀ᶠ lam in 𝓝[>] (0 : ℝ),
        IntegrableOn (fun t ↦ (gradLeastSquaresLoss X y (predictor (u lam t) (v lam t))).ofLp 0 ^ 2)
          (Ici 0) volume) ∧
      (∀ᶠ lam in 𝓝[>] (0 : ℝ),
        0 < ∫ t in Ici (0 : ℝ),
          (gradLeastSquaresLoss X y (predictor (u lam t) (v lam t))).ofLp 0 ^ 2) ∧
      (∀ᶠ lam in 𝓝[>] (0 : ℝ),
        IntegrableOn (fun t ↦
          (lam * (deriv (deriv (fun s ↦ (wPlus (u lam s) (v lam s)).ofLp 0)) t /
            (wPlus (u lam t) (v lam t)).ofLp 0)) ^ 2) (Ici 0) volume) ∧
      (∀ᶠ lam in 𝓝[>] (0 : ℝ),
        IntegrableOn (fun t ↦
          (lam * (deriv (deriv (fun s ↦ (wMinus (u lam s) (v lam s)).ofLp 0)) t /
            (wMinus (u lam t) (v lam t)).ofLp 0)) ^ 2) (Ici 0) volume) ∧
      Tendsto (fun lam : ℝ ↦
        (∫ t in Ici (0 : ℝ),
          (lam * (deriv (deriv (fun s ↦ (wPlus (u lam s) (v lam s)).ofLp 0)) t /
            (wPlus (u lam t) (v lam t)).ofLp 0)) ^ 2) /
        (∫ t in Ici (0 : ℝ),
          (gradLeastSquaresLoss X y (predictor (u lam t) (v lam t))).ofLp 0 ^ 2))
        (𝓝[>] 0) (𝓝 0) ∧
      Tendsto (fun lam : ℝ ↦
        (∫ t in Ici (0 : ℝ),
          (lam * (deriv (deriv (fun s ↦ (wMinus (u lam s) (v lam s)).ofLp 0)) t /
            (wMinus (u lam t) (v lam t)).ofLp 0)) ^ 2) /
        (∫ t in Ici (0 : ℝ),
          (gradLeastSquaresLoss X y (predictor (u lam t) (v lam t))).ofLp 0 ^ 2))
        (𝓝[>] 0) (𝓝 0) ∧
      Tendsto (fun lam ↦
        (-Real.log (((balancedness (uInf lam) (vInf lam)).ofLp 0 /
            (balancedness (u lam 0) (v lam 0)).ofLp 0) ^ 2) / lam) /
        (2 * ∫ t in Ici (0 : ℝ),
          (gradLeastSquaresLoss X y (predictor (u lam t) (v lam t))).ofLp 0 ^ 2))
        (𝓝[>] 0) (𝓝 2) ∧
      ¬ Asymptotics.IsEquivalent (𝓝[>] (0 : ℝ))
        (fun lam ↦ -Real.log (((balancedness (uInf lam) (vInf lam)).ofLp 0 /
            (balancedness (u lam 0) (v lam 0)).ofLp 0) ^ 2) / lam)
        (fun lam ↦ 2 * ∫ t in Ici (0 : ℝ),
          (gradLeastSquaresLoss X y (predictor (u lam t) (v lam t))).ofLp 0 ^ 2) := by
  intro X y u₀ v₀
  have hex : ∀ lam : ℝ, 0 < lam →
      ∃ u v : ℝ → EuclideanSpace ℝ (Fin 2),
        u 0 = u₀ ∧ v 0 = v₀ ∧ IsDLNMGFSolution X y lam u v :=
    fun lam hlam ↦ exists_isDLNMGFSolution X y hlam u₀ v₀
  let u : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) := fun lam ↦
    if hlam : 0 < lam then (hex lam hlam).choose else fun _ ↦ u₀
  let v : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) := fun lam ↦
    if hlam : 0 < lam then (hex lam hlam).choose_spec.choose else fun _ ↦ v₀
  have hinit : ∀ lam > (0 : ℝ), u lam 0 = u₀ ∧ v lam 0 = v₀ := fun lam hlam ↦ by
    dsimp [u, v]
    rw [dite_eq_left_of_eq_true (eq_true hlam), dite_eq_left_of_eq_true (eq_true hlam)]
    have hs := (hex lam hlam).choose_spec.choose_spec
    exact ⟨hs.1, hs.2.1⟩
  have hsol_pos : ∀ lam > (0 : ℝ), IsDLNMGFSolution X y lam (u lam) (v lam) := fun lam hlam ↦ by
    dsimp [u, v]
    rw [dite_eq_left_of_eq_true (eq_true hlam), dite_eq_left_of_eq_true (eq_true hlam)]
    exact (hex lam hlam).choose_spec.choose_spec.2.2
  have hest : ∀ lam ∈ Ioo (0 : ℝ) (1 / 16),
      ∃ uInf vInf : EuclideanSpace ℝ (Fin 2),
        (∀ t ≥ 0, ∀ j, 0 < (balancedness (u lam t) (v lam t)).ofLp j) ∧
        Tendsto (u lam) atTop (𝓝 uInf) ∧
        Tendsto (v lam) atTop (𝓝 vInf) ∧
        (∀ j, 0 < (balancedness uInf vInf).ofLp j) ∧
        IntegrableOn (fun t ↦ (gradLeastSquaresLoss X y
          (predictor (u lam t) (v lam t))).ofLp 0 ^ 2) (Ici 0) volume ∧
        (1 / 36 : ℝ) ≤ ∫ t in Ici (0 : ℝ), (gradLeastSquaresLoss X y
          (predictor (u lam t) (v lam t))).ofLp 0 ^ 2 ∧
        IntegrableOn (fun t ↦
          (lam * (deriv (deriv (fun s ↦ (wPlus (u lam s) (v lam s)).ofLp 0)) t /
            (wPlus (u lam t) (v lam t)).ofLp 0)) ^ 2) (Ici 0) volume ∧
        IntegrableOn (fun t ↦
          (lam * (deriv (deriv (fun s ↦ (wMinus (u lam s) (v lam s)).ofLp 0)) t /
            (wMinus (u lam t) (v lam t)).ofLp 0)) ^ 2) (Ici 0) volume ∧
        ∫ t in Ici (0 : ℝ),
          (lam * (deriv (deriv (fun s ↦ (wPlus (u lam s) (v lam s)).ofLp 0)) t /
            (wPlus (u lam t) (v lam t)).ofLp 0)) ^ 2 ≤ 1200 * lam ∧
        ∫ t in Ici (0 : ℝ),
          (lam * (deriv (deriv (fun s ↦ (wMinus (u lam s) (v lam s)).ofLp 0)) t /
            (wMinus (u lam t) (v lam t)).ofLp 0)) ^ 2 ≤ 1200 * lam :=
    fun lam hlam ↦ witness_estimates hlam (hinit lam hlam.1).1
      (hinit lam hlam.1).2 (hsol_pos lam hlam.1)
  let uInf : ℝ → EuclideanSpace ℝ (Fin 2) := fun lam ↦
    if hlam : lam ∈ Ioo (0 : ℝ) (1 / 16) then (hest lam hlam).choose else 0
  let vInf : ℝ → EuclideanSpace ℝ (Fin 2) := fun lam ↦
    if hlam : lam ∈ Ioo (0 : ℝ) (1 / 16) then (hest lam hlam).choose_spec.choose else 0
  have hpkg : ∀ lam ∈ Ioo (0 : ℝ) (1 / 16),
      (∀ t ≥ 0, ∀ j, 0 < (balancedness (u lam t) (v lam t)).ofLp j) ∧
      Tendsto (u lam) atTop (𝓝 (uInf lam)) ∧
      Tendsto (v lam) atTop (𝓝 (vInf lam)) ∧
      (∀ j, 0 < (balancedness (uInf lam) (vInf lam)).ofLp j) ∧
      IntegrableOn (fun t ↦ (gradLeastSquaresLoss X y
        (predictor (u lam t) (v lam t))).ofLp 0 ^ 2) (Ici 0) volume ∧
      (1 / 36 : ℝ) ≤ ∫ t in Ici (0 : ℝ), (gradLeastSquaresLoss X y
        (predictor (u lam t) (v lam t))).ofLp 0 ^ 2 ∧
      IntegrableOn (fun t ↦
        (lam * (deriv (deriv (fun s ↦ (wPlus (u lam s) (v lam s)).ofLp 0)) t /
          (wPlus (u lam t) (v lam t)).ofLp 0)) ^ 2) (Ici 0) volume ∧
      IntegrableOn (fun t ↦
        (lam * (deriv (deriv (fun s ↦ (wMinus (u lam s) (v lam s)).ofLp 0)) t /
          (wMinus (u lam t) (v lam t)).ofLp 0)) ^ 2) (Ici 0) volume ∧
      ∫ t in Ici (0 : ℝ),
        (lam * (deriv (deriv (fun s ↦ (wPlus (u lam s) (v lam s)).ofLp 0)) t /
          (wPlus (u lam t) (v lam t)).ofLp 0)) ^ 2 ≤ 1200 * lam ∧
      ∫ t in Ici (0 : ℝ),
        (lam * (deriv (deriv (fun s ↦ (wMinus (u lam s) (v lam s)).ofLp 0)) t /
          (wMinus (u lam t) (v lam t)).ofLp 0)) ^ 2 ≤ 1200 * lam := by
    intro lam hlam
    dsimp [uInf, vInf]
    rw [dite_eq_left_of_eq_true (eq_true hlam), dite_eq_left_of_eq_true (eq_true hlam)]
    exact (hest lam hlam).choose_spec.choose_spec
  have hmem : Ioo (0 : ℝ) (1 / 16) ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT (by norm_num)
  have hsol : ∀ᶠ lam in 𝓝[>] (0 : ℝ), IsDLNMGFSolution X y lam (u lam) (v lam) :=
    Filter.eventually_of_mem hmem fun lam hlam ↦ hsol_pos lam hlam.1
  have hΔ : ∀ᶠ lam in 𝓝[>] (0 : ℝ),
      ∀ t ≥ 0, ∀ j, 0 < (balancedness (u lam t) (v lam t)).ofLp j :=
    Filter.eventually_of_mem hmem fun lam hlam ↦ (hpkg lam hlam).1
  have hu : ∀ᶠ lam in 𝓝[>] (0 : ℝ), Tendsto (u lam) atTop (𝓝 (uInf lam)) :=
    Filter.eventually_of_mem hmem fun lam hlam ↦ (hpkg lam hlam).2.1
  have hv : ∀ᶠ lam in 𝓝[>] (0 : ℝ), Tendsto (v lam) atTop (𝓝 (vInf lam)) :=
    Filter.eventually_of_mem hmem fun lam hlam ↦ (hpkg lam hlam).2.2.1
  have hΔInf : ∀ᶠ lam in 𝓝[>] (0 : ℝ), ∀ j, 0 < (balancedness (uInf lam) (vInf lam)).ofLp j :=
    Filter.eventually_of_mem hmem fun lam hlam ↦ (hpkg lam hlam).2.2.2.1
  have hgrad_int : ∀ᶠ lam in 𝓝[>] (0 : ℝ),
      IntegrableOn (fun t ↦ (gradLeastSquaresLoss X y (predictor (u lam t) (v lam t))).ofLp 0 ^ 2)
        (Ici 0) volume :=
    Filter.eventually_of_mem hmem fun lam hlam ↦ (hpkg lam hlam).2.2.2.2.1
  have hgrad_pos : ∀ᶠ lam in 𝓝[>] (0 : ℝ),
      0 < ∫ t in Ici (0 : ℝ),
        (gradLeastSquaresLoss X y (predictor (u lam t) (v lam t))).ofLp 0 ^ 2 :=
    Filter.eventually_of_mem hmem fun lam hlam ↦ by linarith [(hpkg lam hlam).2.2.2.2.2.1]
  have haccP_int : ∀ᶠ lam in 𝓝[>] (0 : ℝ),
      IntegrableOn (fun t ↦
        (lam * (deriv (deriv (fun s ↦ (wPlus (u lam s) (v lam s)).ofLp 0)) t /
          (wPlus (u lam t) (v lam t)).ofLp 0)) ^ 2) (Ici 0) volume :=
    Filter.eventually_of_mem hmem fun lam hlam ↦ (hpkg lam hlam).2.2.2.2.2.2.1
  have haccM_int : ∀ᶠ lam in 𝓝[>] (0 : ℝ),
      IntegrableOn (fun t ↦
        (lam * (deriv (deriv (fun s ↦ (wMinus (u lam s) (v lam s)).ofLp 0)) t /
          (wMinus (u lam t) (v lam t)).ofLp 0)) ^ 2) (Ici 0) volume :=
    Filter.eventually_of_mem hmem fun lam hlam ↦ (hpkg lam hlam).2.2.2.2.2.2.2.1
  have hlim_bd : Tendsto (fun lam : ℝ ↦ 43200 * lam) (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (fun lam : ℝ ↦ (43200 : ℝ) * lam) (𝓝 0) (𝓝 ((43200 : ℝ) * 0)) :=
      tendsto_const_nhds.mul tendsto_id
    rw [mul_zero] at h1
    exact h1.mono_left nhdsWithin_le_nhds
  have hratio_zero : ∀ (F : ℝ → ℝ → ℝ),
      (∀ lam ∈ Ioo (0 : ℝ) (1 / 16), ∫ t in Ici (0 : ℝ), F lam t ^ 2 ≤ 1200 * lam) →
      Tendsto (fun lam : ℝ ↦ (∫ t in Ici (0 : ℝ), F lam t ^ 2) /
        (∫ t in Ici (0 : ℝ),
          (gradLeastSquaresLoss X y (predictor (u lam t) (v lam t))).ofLp 0 ^ 2))
        (𝓝[>] 0) (𝓝 0) := by
    intro F hF_ub
    refine squeeze_zero' (Eventually.of_forall fun lam ↦ div_nonneg
        (setIntegral_nonneg measurableSet_Ici fun _ _ ↦ sq_nonneg _)
        (setIntegral_nonneg measurableSet_Ici fun _ _ ↦ sq_nonneg _))
      ?_ hlim_bd
    filter_upwards [hmem] with lam hlam
    have h1 := (hpkg lam hlam).2.2.2.2.2.1
    have h2 := hF_ub lam hlam
    rw [div_le_iff₀ (by linarith)]
    calc ∫ t in Ici (0 : ℝ), F lam t ^ 2
        ≤ 1200 * lam := h2
      _ = 43200 * lam * (1 / 36) := by ring
      _ ≤ 43200 * lam * ∫ t in Ici (0 : ℝ),
          (gradLeastSquaresLoss X y (predictor (u lam t) (v lam t))).ofLp 0 ^ 2 :=
          mul_le_mul_of_nonneg_left h1 (by linarith [hlam.1])
  have haccP_ratio := hratio_zero
    (fun lam t ↦ lam * (deriv (deriv (fun s ↦ (wPlus (u lam s) (v lam s)).ofLp 0)) t /
      (wPlus (u lam t) (v lam t)).ofLp 0))
    fun lam hlam ↦ (hpkg lam hlam).2.2.2.2.2.2.2.2.1
  have haccM_ratio := hratio_zero
    (fun lam t ↦ lam * (deriv (deriv (fun s ↦ (wMinus (u lam s) (v lam s)).ofLp 0)) t /
      (wMinus (u lam t) (v lam t)).ofLp 0))
    fun lam hlam ↦ (hpkg lam hlam).2.2.2.2.2.2.2.2.2
  have href := not_behavior_of_delta_squared_of_assumptions (0 : Fin 2) hsol hΔ hu hv hΔInf
    hgrad_int hgrad_pos haccP_int haccM_int haccP_ratio haccM_ratio
  exact ⟨u, v, uInf, vInf, hinit, hsol, hΔ, hu, hv, hΔInf, hgrad_int, hgrad_pos, haccP_int,
    haccM_int, haccP_ratio, haccM_ratio, href.1, href.2⟩

end Witness

end Papers.arxiv_2403_05293
