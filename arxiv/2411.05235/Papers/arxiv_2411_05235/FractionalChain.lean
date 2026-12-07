module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sebastian Builes, Jhoana P Romero-Leiton,
   Leon A. Valencia, "A comparative study of three mathematical approaches applied to the
   reversal of AMR", arXiv:2411.05235, https://arxiv.org/abs/2411.05235v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.CaputoComparison
public import Papers.arxiv_2411_05235.Model

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Papers.arxiv_2411_05235.FractionalKernels
import Papers.arxiv_2411_05235.FractionalRegularity

/-!
# AMR Caputo Open-Interval Regularity and Convex Chain Inequalities

Specializes `exists_weighted_deriv_of_solvesCaputoIVPOn_Icc` to the antimicrobial-resistance
drift `amrDrift N μ γ β ε` (`ε ≥ 0`) along nonnegative Volterra–Caputo solutions `R`, proving
`ContDiffOn ℝ 1 R (Ioo 0 T)`, `O(s^(α - 1))` derivative bounds, `RiemannLiouvilleIntegrable` of
`deriv R`, and the pointwise Caputo identity `caputoDeriv α 0 R t = amrDrift N μ γ β ε (R t)`
without assuming $C^1$ regularity at `t = 0`. Also proves the open-interval convex Caputo
chain inequality on `[0, t]`.

## Main declarations

* `Papers.arxiv_2411_05235.contDiffOn_Ioo_and_rpow_bound_of_solvesCaputoIVPOn`
* `Papers.arxiv_2411_05235.caputoDeriv_eq_amrDrift_of_solvesCaputoIVPOn`
* `Papers.arxiv_2411_05235.caputoDeriv_comp_le_of_tangent_le_of_open`
* `Papers.arxiv_2411_05235.caputoDeriv_comp_convex_le_of_open`
* `Papers.arxiv_2411_05235.caputoDeriv_sub_sq_le_of_open`
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ContDiff

namespace Papers.arxiv_2411_05235

/-! ### 1. Open-Interval Regularity and Pointwise Caputo Identity for `amrDrift` -/

section AMRRegularity

private def amrDriftDeriv (N μ γ β ε R : ℝ) : ℝ :=
  β * ((1 / (1 + ε * R) ^ 2) * (N - R) - R / (1 + ε * R)) - (γ + μ)

private lemma continuousOn_amrDriftDeriv_of_pos {N μ γ β ε a b : ℝ}
    (hpole : ∀ x ∈ Icc a b, 0 < 1 + ε * x) :
    ContinuousOn (amrDriftDeriv N μ γ β ε) (Icc a b) := by
  have hden : ContinuousOn (fun R : ℝ ↦ 1 + ε * R) (Icc a b) :=
    continuousOn_const.add (continuousOn_const.mul continuousOn_id)
  have hq1 : ContinuousOn (fun R : ℝ ↦ 1 / (1 + ε * R) ^ 2) (Icc a b) :=
    continuousOn_const.div (hden.pow 2) fun x hx ↦ pow_ne_zero 2 (hpole x hx).ne'
  have hq2 : ContinuousOn (fun R : ℝ ↦ R / (1 + ε * R)) (Icc a b) :=
    continuousOn_id.div hden fun x hx ↦ (hpole x hx).ne'
  exact (continuousOn_const.mul
    ((hq1.mul (continuousOn_const.sub continuousOn_id)).sub hq2)).sub continuousOn_const

private lemma hasDerivAt_amrDrift_of_ne (N μ γ β ε : ℝ) {R : ℝ} (h1 : 1 + ε * R ≠ 0) :
    HasDerivAt (amrDrift N μ γ β ε) (amrDriftDeriv N μ γ β ε R) R := by
  have hden : HasDerivAt (fun x : ℝ ↦ 1 + ε * x) ε R := by
    simpa using ((hasDerivAt_id' R).const_mul ε).const_add 1
  have hq : HasDerivAt (fun x : ℝ ↦ x / (1 + ε * x)) (1 / (1 + ε * R) ^ 2) R := by
    refine ((hasDerivAt_id' R).div hden h1).congr_deriv ?_
    ring
  have hsub : HasDerivAt (fun x : ℝ ↦ N - x) (-1) R := by
    simpa using (hasDerivAt_id' R).const_sub N
  have hprod := (hq.const_mul β).mul hsub
  have hlin : HasDerivAt (fun x : ℝ ↦ (γ + μ) * x) (γ + μ) R := by
    simpa using (hasDerivAt_id' R).const_mul (γ + μ)
  rw [amrDrift_def]
  exact (hprod.sub hlin).congr_deriv (by dsimp [amrDriftDeriv]; ring)

private lemma exists_smooth_ext_of_solvesCaputoIVPOn_Icc {α N μ γ β ε R₀ T b : ℝ}
    {R : ℝ → ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hε : 0 ≤ ε)
    (hsol : ODE.SolvesCaputoIVPOn α (amrDrift N μ γ β ε) R₀ T R)
    (hR_nn : ∀ s ∈ Ico 0 T, 0 ≤ R s) (hb : b ∈ Ioo 0 T) :
    ∃ K : ℝ, 0 ≤ K ∧ ContDiffOn ℝ 1 R (Ioo 0 b) ∧
      (∀ s ∈ Ioo 0 b, |deriv R s| ≤ K * s ^ (α - 1)) ∧
      (∀ t ∈ Ioo 0 b, caputoDeriv α 0 R t = amrDrift N μ γ β ε (R t)) := by
  have hcc_sub : Icc 0 b ⊆ Ico 0 T := fun s hs ↦ ⟨hs.1, hs.2.trans_lt hb.2⟩
  have hR_cont : ContinuousOn R (Icc 0 b) := hsol.continuousOn.mono hcc_sub
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hR_cont
  let M : ℝ := max M₀ 0
  have hM : 0 ≤ M := le_max_right _ _
  have hR_mem : ∀ s ∈ Icc 0 b, R s ∈ Icc 0 M := fun s hs ↦
    ⟨hR_nn s (hcc_sub hs),
      (le_abs_self (R s)).trans ((Real.norm_eq_abs _ ▸ hM₀ s hs).trans (le_max_left _ _))⟩
  have hpole : ∀ u ∈ Icc 0 M, 0 < 1 + ε * u := fun u hu ↦ by linarith [mul_nonneg hε hu.1]
  let g : ℝ → ℝ := fun u ↦ amrDriftDeriv N μ γ β ε (ODE.clampIcc 0 M u)
  have hg_cont : Continuous g :=
    (continuousOn_amrDriftDeriv_of_pos hpole).comp_continuous (ODE.continuous_clampIcc 0 M)
      (ODE.clampIcc_mem_Icc hM)
  obtain ⟨M₁', hM₁'⟩ :=
    isCompact_Icc.exists_bound_of_continuousOn (continuousOn_amrDriftDeriv_of_pos hpole)
  let M₁ : ℝ := max M₁' 0
  have hM₁ : 0 ≤ M₁ := le_max_right _ _
  have hg_bd : ∀ u : ℝ, |g u| ≤ M₁ := fun u ↦
    (Real.norm_eq_abs _ ▸ hM₁' _ (ODE.clampIcc_mem_Icc hM u)).trans (le_max_left _ _)
  let f_ext : ℝ → ℝ := fun u ↦ amrDrift N μ γ β ε 0 + ∫ v in (0 : ℝ)..u, g v
  have hf_deriv : ∀ u : ℝ, HasDerivAt f_ext (g u) u := fun u ↦ by
    have hii : IntervalIntegrable g volume 0 u := hg_cont.continuousOn.intervalIntegrable
    exact (intervalIntegral.integral_hasDerivAt_right hii
      ⟨univ, Filter.univ_mem, hg_cont.aestronglyMeasurable.mono_measure Measure.restrict_le_self⟩
      hg_cont.continuousAt).const_add _
  have hf_eq : ∀ u ∈ Icc 0 M, f_ext u = amrDrift N μ γ β ε u := by
    intro u hu
    have hii : IntervalIntegrable g volume 0 u := hg_cont.continuousOn.intervalIntegrable
    have hder : ∀ v ∈ uIcc 0 u, HasDerivAt (amrDrift N μ γ β ε) (g v) v := by
      intro v hv
      rw [uIcc_of_le hu.1] at hv
      have hv_M : v ∈ Icc 0 M := ⟨hv.1, hv.2.trans hu.2⟩
      have hd := hasDerivAt_amrDrift_of_ne N μ γ β ε (hpole v hv_M).ne'
      change HasDerivAt (amrDrift N μ γ β ε) (amrDriftDeriv N μ γ β ε (ODE.clampIcc 0 M v)) v
      rwa [ODE.clampIcc_of_mem hv_M]
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hder hii
    dsimp [f_ext]
    linarith
  have hx_vol : ∀ t ∈ Icc 0 b, R t = R₀ + riemannLiouvilleIntegral α 0 (f_ext ∘ R) t := by
    intro t ht
    rw [hsol.eq_at (hcc_sub ht)]
    congr 1
    exact riemannLiouvilleIntegral_congr fun s hs ↦ by
      have hs_cc : s ∈ Icc 0 b := ⟨hs.1.le, hs.2.le.trans ht.2⟩
      exact (hf_eq (R s) (hR_mem s hs_cc)).symm
  obtain ⟨K, hK, hR_c1, hR_bd, hR_cap⟩ :=
    exists_weighted_deriv_of_solvesCaputoIVPOn_Icc hα0 hα1 hb.1 hf_deriv hg_cont hM₁ hg_bd
      hR_cont hsol.apply_zero hx_vol
  refine ⟨K, hK, hR_c1, hR_bd, fun t ht ↦ ?_⟩
  rw [hR_cap t ht]
  exact hf_eq (R t) (hR_mem t (Ioo_subset_Icc_self ht))

/-- Along any nonnegative Volterra–Caputo solution `R` of `amrDrift` on `[0, T)` (`0 < α < 1`,
`ε ≥ 0`), `R` is `C¹((0, T))`, satisfies `|deriv R s| ≤ K * s ^ (α - 1)` on every `(0, b)` with
`b ∈ (0, T)`, has `RiemannLiouvilleIntegrable (1 - α) 0 (deriv R) t`, and satisfies the pointwise
Caputo differential equation `caputoDeriv α 0 R t = amrDrift N μ γ β ε (R t)` for all
`t ∈ (0, T)`. -/
theorem contDiffOn_Ioo_and_rpow_bound_of_solvesCaputoIVPOn {α N μ γ β ε R₀ T : ℝ} {R : ℝ → ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hε : 0 ≤ ε)
    (hsol : ODE.SolvesCaputoIVPOn α (amrDrift N μ γ β ε) R₀ T R)
    (hR_nn : ∀ s ∈ Ico 0 T, 0 ≤ R s) :
    ContDiffOn ℝ 1 R (Ioo 0 T) ∧
      (∀ b ∈ Ioo 0 T, ∃ K : ℝ, 0 ≤ K ∧ ∀ s ∈ Ioo 0 b, |deriv R s| ≤ K * s ^ (α - 1)) ∧
      (∀ t ∈ Ioo 0 T, RiemannLiouvilleIntegrable (1 - α) 0 (deriv R) t) ∧
      (∀ t ∈ Ioo 0 T, caputoDeriv α 0 R t = amrDrift N μ γ β ε (R t)) := by
  have hc1 : ContDiffOn ℝ 1 R (Ioo 0 T) := by
    intro t ht
    let b : ℝ := (t + T) / 2
    have hb : b ∈ Ioo 0 T := ⟨by dsimp [b]; linarith [ht.1, ht.2], by dsimp [b]; linarith [ht.2]⟩
    have htb : t ∈ Ioo 0 b := ⟨ht.1, by dsimp [b]; linarith [ht.2]⟩
    obtain ⟨_, _, hR_c1_b, _, _⟩ :=
      exists_smooth_ext_of_solvesCaputoIVPOn_Icc hα0 hα1 hε hsol hR_nn hb
    exact ((hR_c1_b t htb).contDiffAt (isOpen_Ioo.mem_nhds htb)).contDiffWithinAt
  have hbd : ∀ b ∈ Ioo 0 T, ∃ K : ℝ, 0 ≤ K ∧ ∀ s ∈ Ioo 0 b, |deriv R s| ≤ K * s ^ (α - 1) := by
    intro b hb
    obtain ⟨K, hK, _, hK_bd, _⟩ :=
      exists_smooth_ext_of_solvesCaputoIVPOn_Icc hα0 hα1 hε hsol hR_nn hb
    exact ⟨K, hK, hK_bd⟩
  have hrl : ∀ t ∈ Ioo 0 T, RiemannLiouvilleIntegrable (1 - α) 0 (deriv R) t := by
    intro t ht
    obtain ⟨K, hK, hK_bd⟩ := hbd t ht
    have hd_cont : ContinuousOn (deriv R) (Ioo 0 t) :=
      (hc1.continuousOn_derivWithin isOpen_Ioo.uniqueDiffOn le_rfl).mono
        (Ioo_subset_Ioo_right ht.2.le) |>.congr fun s hs ↦
          (derivWithin_of_isOpen isOpen_Ioo ⟨hs.1, hs.2.trans ht.2⟩).symm
    exact riemannLiouvilleIntegrable_of_abs_le_rpow hα0 hα1 ht.1.le hK hd_cont hK_bd
  have hcap : ∀ t ∈ Ioo 0 T, caputoDeriv α 0 R t = amrDrift N μ γ β ε (R t) := by
    intro t ht
    let b : ℝ := (t + T) / 2
    have hb : b ∈ Ioo 0 T := ⟨by dsimp [b]; linarith [ht.1, ht.2], by dsimp [b]; linarith [ht.2]⟩
    have htb : t ∈ Ioo 0 b := ⟨ht.1, by dsimp [b]; linarith [ht.2]⟩
    obtain ⟨_, _, _, _, h_eq⟩ := exists_smooth_ext_of_solvesCaputoIVPOn_Icc hα0 hα1 hε hsol hR_nn hb
    exact h_eq t htb
  exact ⟨hc1, hbd, hrl, hcap⟩

/-- Pointwise Caputo differential identity `caputoDeriv α 0 R t = amrDrift N μ γ β ε (R t)` on
`(0, T)` along any nonnegative Volterra–Caputo solution `R` (`0 < α < 1`, `ε ≥ 0`), without
assuming $C^1$ regularity at `t = 0`. -/
theorem caputoDeriv_eq_amrDrift_of_solvesCaputoIVPOn {α N μ γ β ε R₀ T t : ℝ} {R : ℝ → ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hε : 0 ≤ ε)
    (hsol : ODE.SolvesCaputoIVPOn α (amrDrift N μ γ β ε) R₀ T R)
    (hR_nn : ∀ s ∈ Ico 0 T, 0 ≤ R s) (ht : t ∈ Ioo 0 T) :
    caputoDeriv α 0 R t = amrDrift N μ γ β ε (R t) :=
  (contDiffOn_Ioo_and_rpow_bound_of_solvesCaputoIVPOn hα0 hα1 hε hsol hR_nn).2.2.2 t ht

end AMRRegularity

/-! ### 2. Open-Interval Convex Caputo Chain Inequalities (`0 < α < 1`) -/

section OpenConvexChain

/-- **Open-interval Caputo tangent-dominance inequality**: if `0 < α < 1`, `t ∈ (0, b)`, `x` and
`V_x` are continuous on `[0, t]` and `C¹` on `(0, b)` with `RiemannLiouvilleIntegrable` derivatives
of order `1 - α` at `t`, and `V_x s ≥ V_x t + v' * (x s - x t)` on `[0, t]`, then
`caputoDeriv α 0 V_x t ≤ v' * caputoDeriv α 0 x t`. -/
theorem caputoDeriv_comp_le_of_tangent_le_of_open {α b t : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (ht : t ∈ Ioo 0 b) {x V_x : ℝ → ℝ}
    (hx_cont : ContinuousOn x (Icc 0 t)) (hx_c1 : ContDiffOn ℝ 1 x (Ioo 0 b))
    (hx_rl : RiemannLiouvilleIntegrable (1 - α) 0 (deriv x) t)
    (hV_cont : ContinuousOn V_x (Icc 0 t)) (hV_c1 : ContDiffOn ℝ 1 V_x (Ioo 0 b))
    (hV_rl : RiemannLiouvilleIntegrable (1 - α) 0 (deriv V_x) t)
    (v' : ℝ) (htan : ∀ s ∈ Icc 0 t, V_x t + v' * (x s - x t) ≤ V_x s) :
    caputoDeriv α 0 V_x t ≤ v' * caputoDeriv α 0 x t := by
  have h1α : 0 < 1 - α := by linarith
  have hG : 0 < Real.Gamma (1 - α) := Real.Gamma_pos_of_pos h1α
  let φ : ℝ → ℝ := fun s ↦ V_x s - V_x t - v' * (x s - x t)
  have hφ_cont : ContinuousOn φ (Icc 0 t) :=
    (hV_cont.sub continuousOn_const).sub
      (continuousOn_const.mul (hx_cont.sub continuousOn_const))
  have hφ_c1 : ContDiffOn ℝ 1 φ (Ioo 0 b) :=
    (hV_c1.sub contDiffOn_const).sub (contDiffOn_const.mul (hx_c1.sub contDiffOn_const))
  have hφ_nn : ∀ s ∈ Icc 0 t, 0 ≤ φ s := fun s hs ↦ by
    have h := htan s hs
    dsimp [φ]
    linarith
  have hφ_t : φ t = 0 := by dsimp [φ]; ring
  have hφ_deriv : ∀ s ∈ Ioo 0 b, HasDerivAt φ (deriv V_x s - v' * deriv x s) s := by
    intro s hs
    have hdV : HasDerivAt V_x (deriv V_x s) s :=
      ((hV_c1 s hs).contDiffAt (isOpen_Ioo.mem_nhds hs)).differentiableAt one_ne_zero |>.hasDerivAt
    have hdx : HasDerivAt x (deriv x s) s :=
      ((hx_c1 s hs).contDiffAt (isOpen_Ioo.mem_nhds hs)).differentiableAt one_ne_zero |>.hasDerivAt
    exact (hdV.sub_const (V_x t)).sub ((hdx.sub_const (x t)).const_mul v')
  have hdφ_rl : RiemannLiouvilleIntegrable (1 - α) 0 (deriv φ) t := by
    have heq : EqOn (deriv φ) (deriv V_x - v' • deriv x) (Ioo 0 t) := fun s hs ↦ by
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      exact (hφ_deriv s ⟨hs.1, hs.2.trans ht.2⟩).deriv
    rw [riemannLiouvilleIntegrable_iff]
    refine (hV_rl.sub (hx_rl.smul v')).congr_fun (fun s hs ↦ ?_) measurableSet_Ioo
    rw [heq hs]
  have hcap_φ : caputoDeriv α 0 φ t = caputoDeriv α 0 V_x t - v' * caputoDeriv α 0 x t := by
    have heq : EqOn (deriv φ) (deriv V_x - v' • deriv x) (Ioo 0 t) := fun s hs ↦ by
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      exact (hφ_deriv s ⟨hs.1, hs.2.trans ht.2⟩).deriv
    rw [caputoDeriv_def, caputoDeriv_def, caputoDeriv_def, riemannLiouvilleIntegral_congr heq]
    have hsub := riemannLiouvilleIntegral_sub (α := 1 - α) (a := 0) (x := t) hV_rl (hx_rl.smul v')
    rwa [riemannLiouvilleIntegral_const_smul, smul_eq_mul] at hsub
  have hcc_half : Icc (t / 2) t ⊆ Ioo 0 b := fun s hs ↦
    ⟨lt_of_lt_of_le (by linarith [ht.1]) hs.1, hs.2.trans_lt ht.2⟩
  have hφ_c1_half : ContDiffOn ℝ 1 φ (Icc (t / 2) t) := hφ_c1.mono hcc_half
  let dφ : ℝ → ℝ := derivWithin φ (Icc (t / 2) t)
  have hdφ_cont : ContinuousOn dφ (Icc (t / 2) t) :=
    hφ_c1_half.continuousOn_derivWithin (uniqueDiffOn_Icc (by linarith [ht.1])) le_rfl
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hdφ_cont
  let M' : ℝ := max M 0
  have hM'_bd : ∀ s ∈ Icc (t / 2) t, |dφ s| ≤ M' := fun s hs ↦
    (Real.norm_eq_abs _ ▸ hM s hs).trans (le_max_left _ _)
  have hφ_lipT : ∀ δ ∈ Ioo 0 (t / 2), |φ (t - δ)| ≤ M' * δ := by
    intro δ hδ
    have hsub_δ : Icc (t - δ) t ⊆ Icc (t / 2) t := Icc_subset_Icc_left (by linarith [hδ.2])
    have hftc := intervalIntegral.integral_deriv_of_contDiffOn_Icc (hφ_c1_half.mono hsub_δ)
      (by linarith [hδ.1])
    rw [hφ_t, zero_sub, intervalIntegral.integral_of_le (by linarith [hδ.1]),
      integral_Ioc_eq_integral_Ioo] at hftc
    have hcongr : ∫ s in Ioo (t - δ) t, deriv φ s = ∫ s in Ioo (t - δ) t, dφ s := by
      refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
      have hs_oo : s ∈ Ioo (t / 2) t := ⟨by linarith [hδ.2, hs.1], hs.2⟩
      exact (derivWithin_of_mem_nhds (Icc_mem_nhds hs_oo.1 hs_oo.2)).symm
    rw [hcongr] at hftc
    have hint : IntegrableOn (fun _ : ℝ ↦ M') (Ioo (t - δ) t) :=
      integrableOn_const (hs := measure_Ioo_lt_top.ne)
    have hbd_int : ‖∫ s in Ioo (t - δ) t, dφ s‖ ≤ M' * δ := by
      refine (norm_integral_le_of_norm_le hint ?_).trans ?_
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
        exact Real.norm_eq_abs _ ▸ hM'_bd s ⟨by linarith [hδ.2, hs.1], hs.2.le⟩
      · rw [setIntegral_const, Measure.real_def, Real.volume_Ioo, show t - (t - δ) = δ by ring,
          ENNReal.toReal_ofReal hδ.1.le, smul_eq_mul]
        linarith
    have habs : |φ (t - δ)| = ‖∫ s in Ioo (t - δ) t, dφ s‖ := by
      rw [Real.norm_eq_abs, hftc, abs_neg]
    linarith
  have hdom_int : IntegrableOn
      (fun s : ℝ ↦ ((t - s) ^ (-α) / Real.Gamma (1 - α)) * deriv φ s) (Ioo 0 t) := by
    rw [riemannLiouvilleIntegrable_iff] at hdφ_rl
    simpa [show (1 - α - 1 : ℝ) = -α by ring, smul_eq_mul] using hdφ_rl
  have hcap_eq : caputoDeriv α 0 φ t =
      ∫ s in Ioo 0 t, ((t - s) ^ (-α) / Real.Gamma (1 - α)) * deriv φ s := by
    rw [caputoDeriv_def, riemannLiouvilleIntegral_def]
    refine setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
    rw [show (1 - α - 1 : ℝ) = -α by ring, smul_eq_mul]
  have hibp : ∀ δ ∈ Ioo 0 (t / 2), ∀ ε ∈ Ioo 0 (t / 2),
      ∫ s in Ioo ε (t - δ), ((t - s) ^ (-α) / Real.Gamma (1 - α)) * deriv φ s ≤
        (δ ^ (-α) * φ (t - δ) - (t - ε) ^ (-α) * φ ε) / Real.Gamma (1 - α) := by
    intro δ hδ ε hε
    have hlt_εδ : ε < t - δ := by linarith [hδ.2, hε.2]
    have hsub_oo : Icc ε (t - δ) ⊆ Ioo 0 b := fun s hs ↦
      ⟨hε.1.trans_le hs.1, (hs.2.trans (by linarith [hδ.1])).trans_lt ht.2⟩
    let g : ℝ → ℝ := fun s ↦ ((t - s) ^ (-α) / Real.Gamma (1 - α)) * φ s
    have hg_c1 : ContDiffOn ℝ 1 g (Icc ε (t - δ)) := by
      refine (((contDiffOn_const.sub contDiffOn_id).rpow_const_of_ne fun s hs ↦ ?_).div_const
        _).mul (hφ_c1.mono hsub_oo)
      dsimp; linarith [hs.2, hδ.1]
    have hftc := intervalIntegral.integral_deriv_of_contDiffOn_Icc hg_c1 hlt_εδ.le
    rw [intervalIntegral.integral_of_le hlt_εδ.le, integral_Ioc_eq_integral_Ioo] at hftc
    have hder_pt : ∀ s ∈ Ioo ε (t - δ), deriv g s =
        ((t - s) ^ (-α) / Real.Gamma (1 - α)) * deriv φ s +
          (α * (t - s) ^ (-α - 1) / Real.Gamma (1 - α)) * φ s := by
      intro s hs
      have hts : 0 < t - s := by linarith [hs.2, hδ.1]
      have hs_oo : s ∈ Ioo 0 b := hsub_oo (Ioo_subset_Icc_self hs)
      have hd1 : HasDerivAt (fun u ↦ (t - u) ^ (-α) / Real.Gamma (1 - α))
          (α * (t - s) ^ (-α - 1) / Real.Gamma (1 - α)) s := by
        have hp := (((hasDerivAt_const s t).sub (hasDerivAt_id s)).rpow_const
          (p := -α) (Or.inl hts.ne')).div_const (Real.Gamma (1 - α))
        exact hp.congr_deriv (by dsimp; ring)
      have hd2 : HasDerivAt φ (deriv φ s) s :=
        ((hφ_c1 s hs_oo).contDiffAt (isOpen_Ioo.mem_nhds hs_oo)).differentiableAt
          one_ne_zero |>.hasDerivAt
      exact ((hd1.mul hd2).congr_deriv (by ring)).deriv
    have hint1 : IntegrableOn
        (fun s ↦ ((t - s) ^ (-α) / Real.Gamma (1 - α)) * deriv φ s) (Ioo ε (t - δ)) :=
      hdom_int.mono_set (Ioo_subset_Ioo hε.1.le (by linarith [hδ.1]))
    have hint2 : IntegrableOn
        (fun s ↦ (α * (t - s) ^ (-α - 1) / Real.Gamma (1 - α)) * φ s) (Ioo ε (t - δ)) := by
      have hc : ContinuousOn
          (fun s ↦ (α * (t - s) ^ (-α - 1) / Real.Gamma (1 - α)) * φ s) (Icc ε (t - δ)) :=
        (((continuousOn_const.mul ((continuousOn_const.sub continuousOn_id).rpow_const fun s hs ↦
          Or.inl (by dsimp; linarith [hs.2, hδ.1]))).div_const _).mul
          ((hφ_c1.mono hsub_oo).continuousOn))
      exact hc.integrableOn_Icc.mono_set Ioo_subset_Icc_self
    rw [setIntegral_congr_fun measurableSet_Ioo hder_pt, integral_add hint1 hint2] at hftc
    have hpos_int : 0 ≤ ∫ s in Ioo ε (t - δ),
        (α * (t - s) ^ (-α - 1) / Real.Gamma (1 - α)) * φ s := by
      refine setIntegral_nonneg measurableSet_Ioo fun s hs ↦ ?_
      have hts : 0 < t - s := by linarith [hs.2, hδ.1]
      exact mul_nonneg (div_nonneg (mul_nonneg hα0.le (Real.rpow_pos_of_pos hts _).le) hG.le)
        (hφ_nn s ⟨(hε.1.trans hs.1).le, by linarith [hs.2, hδ.1]⟩)
    dsimp [g] at hftc
    rw [show t - (t - δ) = δ by ring] at hftc
    linarith [show (δ ^ (-α) / Real.Gamma (1 - α)) * φ (t - δ) -
        ((t - ε) ^ (-α) / Real.Gamma (1 - α)) * φ ε =
      (δ ^ (-α) * φ (t - δ) - (t - ε) ^ (-α) * φ ε) / Real.Gamma (1 - α) by ring]
  have hδ_le : ∀ δ ∈ Ioo 0 (t / 2),
      ∫ s in Ioo 0 (t - δ), ((t - s) ^ (-α) / Real.Gamma (1 - α)) * deriv φ s ≤
        (δ ^ (-α) * φ (t - δ) - t ^ (-α) * φ 0) / Real.Gamma (1 - α) := by
    intro δ hδ
    have htend_lhs : Tendsto
        (fun ε : ℝ ↦ ∫ s in Ioo ε (t - δ), ((t - s) ^ (-α) / Real.Gamma (1 - α)) * deriv φ s)
        (𝓝[>] 0)
        (𝓝 (∫ s in Ioo 0 (t - δ), ((t - s) ^ (-α) / Real.Gamma (1 - α)) * deriv φ s)) := by
      have hsub_tδ : Ioo 0 (t - δ) ⊆ Ioo 0 t := Ioo_subset_Ioo_right (by linarith [hδ.1])
      have hdom_tδ : IntegrableOn
          (fun s : ℝ ↦ ((t - s) ^ (-α) / Real.Gamma (1 - α)) * deriv φ s) (Ioo 0 (t - δ)) :=
        hdom_int.mono_set hsub_tδ
      have hrew : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
          (∫ s in Ioo ε (t - δ), ((t - s) ^ (-α) / Real.Gamma (1 - α)) * deriv φ s) =
            ∫ s in Ioo 0 (t - δ), (Ioo ε (t - δ)).indicator
              (fun u ↦ ((t - u) ^ (-α) / Real.Gamma (1 - α)) * deriv φ u) s := by
        filter_upwards [Ioo_mem_nhdsGT (hδ.1.trans hδ.2)] with ε hε
        have hsub : Ioo ε (t - δ) ⊆ Ioo 0 (t - δ) := Ioo_subset_Ioo_left hε.1.le
        rw [integral_indicator measurableSet_Ioo, Measure.restrict_restrict_of_subset hsub]
      refine (tendsto_integral_filter_of_dominated_convergence
        (fun u ↦ ‖((t - u) ^ (-α) / Real.Gamma (1 - α)) * deriv φ u‖) ?_ ?_ hdom_tδ.norm
        ?_).congr' (hrew.mono fun _ h ↦ h.symm)
      · exact Eventually.of_forall fun ε ↦ hdom_tδ.aestronglyMeasurable.indicator measurableSet_Ioo
      · exact Eventually.of_forall fun ε ↦ by
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with u _
          exact norm_indicator_le_norm_self _ u
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [Ioo_mem_nhdsGT hu.1] with ε hε
        simp only [indicator_of_mem (show u ∈ Ioo ε (t - δ) from ⟨hε.2, hu.2⟩)]
    have htend_rhs : Tendsto
        (fun ε : ℝ ↦ (δ ^ (-α) * φ (t - δ) - (t - ε) ^ (-α) * φ ε) / Real.Gamma (1 - α))
        (𝓝[>] 0)
        (𝓝 ((δ ^ (-α) * φ (t - δ) - t ^ (-α) * φ 0) / Real.Gamma (1 - α))) := by
      have hφ_t0 : Tendsto φ (𝓝[>] 0) (𝓝 (φ 0)) := by
        refine (hφ_cont 0 ⟨le_rfl, ht.1.le⟩).mono_left ?_
        rw [nhdsWithin_le_iff]
        filter_upwards [Ioo_mem_nhdsGT ht.1] with ε hε
        exact ⟨hε.1.le, hε.2.le⟩
      have hrpow_t0 : Tendsto (fun ε : ℝ ↦ (t - ε) ^ (-α)) (𝓝[>] 0) (𝓝 (t ^ (-α))) := by
        have hca : ContinuousAt (fun ε : ℝ ↦ (t - ε) ^ (-α)) 0 :=
          (continuousAt_const.sub continuousAt_id).rpow_const (Or.inl (by simp [ht.1.ne']))
        simpa using hca.tendsto.mono_left nhdsWithin_le_nhds
      exact (tendsto_const_nhds.sub (hrpow_t0.mul hφ_t0)).div_const _
    refine le_of_tendsto_of_tendsto htend_lhs htend_rhs ?_
    filter_upwards [Ioo_mem_nhdsGT (by linarith [ht.1] : 0 < t / 2)] with ε hε
    exact hibp δ hδ ε hε
  have htend_int : Tendsto
      (fun δ : ℝ ↦ ∫ s in Ioo 0 (t - δ), ((t - s) ^ (-α) / Real.Gamma (1 - α)) * deriv φ s)
      (𝓝[>] 0) (𝓝 (caputoDeriv α 0 φ t)) := by
    rw [hcap_eq]
    have hrew : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
        (∫ s in Ioo 0 (t - δ), ((t - s) ^ (-α) / Real.Gamma (1 - α)) * deriv φ s) =
          ∫ s in Ioo 0 t, (Ioo 0 (t - δ)).indicator
            (fun u ↦ ((t - u) ^ (-α) / Real.Gamma (1 - α)) * deriv φ u) s := by
      filter_upwards [Ioo_mem_nhdsGT ht.1] with δ hδ
      have hsub : Ioo 0 (t - δ) ⊆ Ioo 0 t := Ioo_subset_Ioo_right (by linarith [hδ.1])
      rw [integral_indicator measurableSet_Ioo, Measure.restrict_restrict_of_subset hsub]
    refine (tendsto_integral_filter_of_dominated_convergence
      (fun u ↦ ‖((t - u) ^ (-α) / Real.Gamma (1 - α)) * deriv φ u‖) ?_ ?_ hdom_int.norm
      ?_).congr' (hrew.mono fun _ h ↦ h.symm)
    · exact Eventually.of_forall fun δ ↦ hdom_int.aestronglyMeasurable.indicator measurableSet_Ioo
    · exact Eventually.of_forall fun δ ↦ by
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with u _
        exact norm_indicator_le_norm_self _ u
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr hu.2)] with δ hδ
      simp only [indicator_of_mem (show u ∈ Ioo 0 (t - δ) from ⟨hu.1, by linarith [hδ.2]⟩)]
  have htend_rhs : Tendsto
      (fun δ : ℝ ↦ (δ ^ (-α) * φ (t - δ) - t ^ (-α) * φ 0) / Real.Gamma (1 - α))
      (𝓝[>] 0) (𝓝 (-(t ^ (-α) / Real.Gamma (1 - α)) * φ 0)) := by
    have htend_err : Tendsto (fun δ : ℝ ↦ δ ^ (-α) * φ (t - δ)) (𝓝[>] 0) (𝓝 0) := by
      have htend_rpow : Tendsto (fun δ : ℝ ↦ M' * δ ^ (1 - α)) (𝓝[>] 0) (𝓝 0) := by
        have hc : ContinuousAt (fun δ : ℝ ↦ M' * δ ^ (1 - α)) 0 :=
          continuousAt_const.mul (Real.continuousAt_rpow_const 0 (1 - α) (Or.inr h1α.le))
        simpa [Real.zero_rpow h1α.ne'] using hc.tendsto.mono_left nhdsWithin_le_nhds
      refine squeeze_zero_norm' ?_ htend_rpow
      filter_upwards [Ioo_mem_nhdsGT (by linarith [ht.1] : 0 < t / 2)] with δ hδ
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hδ.1 _)]
      calc δ ^ (-α) * |φ (t - δ)|
          ≤ δ ^ (-α) * (M' * δ) :=
            mul_le_mul_of_nonneg_left (hφ_lipT δ hδ) (Real.rpow_pos_of_pos hδ.1 _).le
        _ = M' * (δ ^ (-α) * δ ^ (1 : ℝ)) := by rw [Real.rpow_one]; ring
        _ = M' * δ ^ (1 - α) := by
            rw [← Real.rpow_add hδ.1, show -α + 1 = 1 - α by ring]
    simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using
      (htend_err.sub (tendsto_const_nhds (x := t ^ (-α) * φ 0))).div_const (Real.Gamma (1 - α))
  have hmain_le : caputoDeriv α 0 φ t ≤ -(t ^ (-α) / Real.Gamma (1 - α)) * φ 0 := by
    refine le_of_tendsto_of_tendsto htend_int htend_rhs ?_
    filter_upwards [Ioo_mem_nhdsGT (by linarith [ht.1] : 0 < t / 2)] with δ hδ
    exact hδ_le δ hδ
  have h0_nn : 0 ≤ (t ^ (-α) / Real.Gamma (1 - α)) * φ 0 :=
    mul_nonneg (div_nonneg (Real.rpow_pos_of_pos ht.1 _).le hG.le) (hφ_nn 0 ⟨le_rfl, ht.1.le⟩)
  linarith [hcap_φ, hmain_le, h0_nn]

/-- **Open-interval convex Caputo chain inequality**: if `0 < α < 1`, `t ∈ (0, b)`, `x` is
continuous on `[0, t]` and `C¹` on `(0, b)` taking values in a convex set `S`, `V` is convex on
`S` and differentiable at `x t` with derivative `v'`, `V ∘ x` is continuous on `[0, t]` and `C¹` on
`(0, b)`, and both `deriv x` and `deriv (V ∘ x)` are `RiemannLiouvilleIntegrable (1 - α) 0 _ t`,
then `caputoDeriv α 0 (V ∘ x) t ≤ v' * caputoDeriv α 0 x t`. -/
theorem caputoDeriv_comp_convex_le_of_open {α b t : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (ht : t ∈ Ioo 0 b) {x V : ℝ → ℝ} {S : Set ℝ}
    (hx_cont : ContinuousOn x (Icc 0 t)) (hx_c1 : ContDiffOn ℝ 1 x (Ioo 0 b))
    (hx_rl : RiemannLiouvilleIntegrable (1 - α) 0 (deriv x) t)
    (hxS : ∀ s ∈ Icc 0 t, x s ∈ S) (hV_conv : ConvexOn ℝ S V)
    (hV_cont : ContinuousOn (V ∘ x) (Icc 0 t)) (hV_c1 : ContDiffOn ℝ 1 (V ∘ x) (Ioo 0 b))
    (hV_rl : RiemannLiouvilleIntegrable (1 - α) 0 (deriv (V ∘ x)) t)
    {v' : ℝ} (hV_deriv : HasDerivAt V v' (x t)) :
    caputoDeriv α 0 (V ∘ x) t ≤ v' * caputoDeriv α 0 x t := by
  have htan : ∀ s ∈ Icc 0 t, V (x t) + v' * (x s - x t) ≤ V (x s) := by
    intro s hs
    let d : ℝ := x s - x t
    have ht_mem : t ∈ Icc 0 t := ⟨ht.1.le, le_rfl⟩
    have hconv_r : ∀ r ∈ Ioo (0 : ℝ) 1,
        (V (x t + r * d) - V (x t)) / r ≤ V (x s) - V (x t) := by
      intro r hr
      have h1r : 0 ≤ 1 - r := sub_nonneg.mpr hr.2.le
      have hcomb : (1 - r) • x t + r • x s = x t + r * d := by
        dsimp [d]; ring
      have hineq := hV_conv.2 (hxS t ht_mem) (hxS s hs) h1r hr.1.le (by ring)
      rw [hcomb, smul_eq_mul, smul_eq_mul] at hineq
      rw [div_le_iff₀ hr.1]
      linarith
    have hlim : Tendsto (fun r : ℝ ↦ (V (x t + r * d) - V (x t)) / r) (𝓝[>] 0) (𝓝 (v' * d)) := by
      have hslope : Tendsto (fun u : ℝ ↦ (u - x t)⁻¹ * (V u - V (x t))) (𝓝[≠] (x t)) (𝓝 v') :=
        hasDerivAt_iff_tendsto_slope.mp hV_deriv
      rcases eq_or_ne d 0 with hd0 | hd_ne
      · simp [hd0]
      · have hmap : Tendsto (fun r : ℝ ↦ x t + r * d) (𝓝[>] 0) (𝓝[≠] (x t)) := by
          refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
          · have hca : ContinuousAt (fun r : ℝ ↦ x t + r * d) 0 :=
              continuousAt_const.add (continuousAt_id.mul continuousAt_const)
            simpa using hca.tendsto.mono_left nhdsWithin_le_nhds
          · filter_upwards [self_mem_nhdsWithin] with r hr
            intro heq
            have h0 : r * d = 0 := by linarith [mem_singleton_iff.mp heq]
            exact hr.ne' ((mul_eq_zero.mp h0).resolve_right hd_ne)
        have hcomp := (hslope.comp hmap).mul_const d
        refine hcomp.congr' (Eventually.of_forall fun r ↦ ?_)
        dsimp
        rcases eq_or_ne r 0 with rfl | hr_ne
        · simp
        · field_simp [hr_ne, hd_ne]
          ring
    have hle : v' * d ≤ V (x s) - V (x t) :=
      le_of_tendsto hlim (by
        filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with r hr
        exact hconv_r r hr)
    dsimp [d] at hle
    linarith
  exact caputoDeriv_comp_le_of_tangent_le_of_open hα0 hα1 ht hx_cont hx_c1 hx_rl
    hV_cont hV_c1 hV_rl v' htan

/-- **Open-interval quadratic Caputo inequality**: if `0 < α < 1`, `t ∈ (0, b)`, `x` is
continuous on `[0, t]` and `C¹` on `(0, b)`, and both `deriv x` and
`deriv (fun s ↦ (x s - c) ^ 2)` are `RiemannLiouvilleIntegrable (1 - α) 0 _ t`, then
`caputoDeriv α 0 (fun s ↦ (x s - c) ^ 2) t ≤ 2 * (x t - c) * caputoDeriv α 0 x t`. -/
theorem caputoDeriv_sub_sq_le_of_open {α b t : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (ht : t ∈ Ioo 0 b) {x : ℝ → ℝ}
    (hx_cont : ContinuousOn x (Icc 0 t)) (hx_c1 : ContDiffOn ℝ 1 x (Ioo 0 b))
    (hx_rl : RiemannLiouvilleIntegrable (1 - α) 0 (deriv x) t)
    (c : ℝ) (hV_rl : RiemannLiouvilleIntegrable (1 - α) 0 (deriv (fun s ↦ (x s - c) ^ 2)) t) :
    caputoDeriv α 0 (fun s ↦ (x s - c) ^ 2) t ≤ 2 * (x t - c) * caputoDeriv α 0 x t := by
  have hV_cont : ContinuousOn (fun s ↦ (x s - c) ^ 2) (Icc 0 t) :=
    (hx_cont.sub continuousOn_const).pow 2
  have hV_c1 : ContDiffOn ℝ 1 (fun s ↦ (x s - c) ^ 2) (Ioo 0 b) :=
    (hx_c1.sub contDiffOn_const).pow 2
  have htan : ∀ s ∈ Icc 0 t, (x t - c) ^ 2 + 2 * (x t - c) * (x s - x t) ≤ (x s - c) ^ 2 :=
    fun s _ ↦ by nlinarith [sq_nonneg (x s - x t)]
  exact caputoDeriv_comp_le_of_tangent_le_of_open hα0 hα1 ht hx_cont hx_c1 hx_rl
    hV_cont hV_c1 hV_rl (2 * (x t - c)) htan

end OpenConvexChain

end Papers.arxiv_2411_05235

end
