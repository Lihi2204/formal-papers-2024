module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shigeng Sun, Jorge Nocedal, "A Trust-Region
   Algorithm for Noisy Equality Constrained Optimization", arXiv:2411.02665 (v1),
   https://arxiv.org/abs/2411.02665. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_02665.Defs

import PaperLib.Optimization.NonlinearProgramming.MeritFunction
import PaperLib.Optimization.NonlinearProgramming.NullSpaceProjection

/-!
# Feasibility-Phase Bounds for the Noisy Byrd–Omojokun Algorithm

Formalization of Section 3.1 (`\label{sec:algorithmBO}`–`\label{monomerit}`) of
`arXiv:2411.02665v1`: normal-step Cauchy decrease (Lemma 1), accuracy of the merit-function model
(Lemma 2), feasibility trust-region increase and lower bound (Lemma 3, Corollary 1), rescaled
noisy merit reduction (Lemma 4), and objective-shift invariance / rescaled merit monotonicity
(Observation 1).

## Main declarations

- **Lemma 1**: `vpred_cauchy_decrease`.
- **Lemma 2**: `abs_ared_sub_pred_le`.
- **Lemma 3**: `min_feasDeltaBar_eq`, `trustRegion_increase_feasibility`.
- **Corollary 1**: `trustRegion_lower_bound_feasibility`.
- **Lemma 4**: `vpred_ge_of_feas_margin`,
  `noisy_merit_reduction_feasibility`.
- **Observation 1**: `shiftObjective`, `isByrdOmojokunRun_shiftObjective`,
  `noisyRescaledMeritPhi_antitone_of_nonneg`.

## Formalization Notes

None in this module's statements; the objective-shift reduction in Observation 1 is explicitly
packaged via `shiftObjective` so `0 ≤ f̃(x_k)` and `0 ≤ f(x_k)` hold for all `k`.
-/

public section

open Filter InnerProductSpace Module

namespace Papers.arxiv_2411_02665

section Helpers

lemma inner_adjoint_comp_self_eq_norm_sq {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    (A : E →L[ℝ] F) (x : E) :
    inner ℝ x ((A.adjoint.comp A) x) = ‖A x‖ ^ 2 := by
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right,
    real_inner_self_eq_norm_sq]

lemma feasErrorLevel_nonneg (C : ByrdOmojokunConstants) {Mc nu : ℝ}
    (hMc : 0 ≤ Mc) (hnu : 0 < nu) : 0 ≤ feasErrorLevel C Mc nu := by
  rw [feasErrorLevel_def]
  have h1 : 0 ≤ C.xi * Mc / (C.pi1 * C.zeta) :=
    div_nonneg (mul_nonneg C.xi_pos.le hMc) (mul_nonneg C.pi1_pos.le C.zeta_pos.le)
  have h2 : 0 ≤ C.epsG / nu + C.epsA :=
    add_nonneg (div_nonneg C.epsG_nonneg hnu.le) C.epsA_nonneg
  exact mul_nonneg h1 h2

lemma feasErrorLevel_antitone (C : ByrdOmojokunConstants) {Mc : ℝ} (hMc : 0 ≤ Mc)
    {nu1 nu2 : ℝ} (hnu1 : 0 < nu1) (hle : nu1 ≤ nu2) :
    feasErrorLevel C Mc nu2 ≤ feasErrorLevel C Mc nu1 := by
  rw [feasErrorLevel_def, feasErrorLevel_def]
  have h1 : 0 ≤ C.xi * Mc / (C.pi1 * C.zeta) :=
    div_nonneg (mul_nonneg C.xi_pos.le hMc) (mul_nonneg C.pi1_pos.le C.zeta_pos.le)
  refine mul_le_mul_of_nonneg_left (add_le_add ?_ le_rfl) h1
  exact div_le_div_of_nonneg_left C.epsG_nonneg hnu1 hle

lemma noiseErrorSum_nonneg (C : ByrdOmojokunConstants) {nu : ℝ} (hnu : 0 < nu) :
    0 ≤ noiseErrorSum C nu := by
  rw [noiseErrorSum_def]
  exact add_nonneg (div_nonneg C.epsF_nonneg hnu.le) C.epsC_nonneg

lemma noiseErrorSum_antitone (C : ByrdOmojokunConstants) {nu1 nu2 : ℝ}
    (hnu1 : 0 < nu1) (hle : nu1 ≤ nu2) :
    noiseErrorSum C nu2 ≤ noiseErrorSum C nu1 := by
  rw [noiseErrorSum_def, noiseErrorSum_def]
  exact add_le_add (div_le_div_of_nonneg_left C.epsF_nonneg hnu1 hle) le_rfl

lemma feasStepScale_nonneg (Lf MW Lc MA nu0 : ℝ) :
    0 ≤ feasStepScale Lf MW Lc MA nu0 := by
  rw [feasStepScale_def]
  exact (sq_nonneg MA).trans ((le_max_right Lc _).trans (le_max_right _ _))

lemma feasDeltaBar_nonneg (C : ByrdOmojokunConstants) {Lf MW Lc MA Mc nu0 gamma : ℝ}
    (hgamma : 0 ≤ gamma) :
    0 ≤ feasDeltaBar C Lf MW Lc MA Mc nu0 gamma := by
  rw [feasDeltaBar_def]
  have hM : 0 ≤ feasStepScale Lf MW Lc MA nu0 := feasStepScale_nonneg Lf MW Lc MA nu0
  have h1 : 0 ≤ C.pi1 * C.zeta := mul_nonneg C.pi1_pos.le C.zeta_pos.le
  have h2 : 0 ≤ C.xi * max 1 Mc * feasStepScale Lf MW Lc MA nu0 :=
    mul_nonneg (mul_nonneg C.xi_pos.le (zero_le_one.trans (le_max_left 1 Mc))) hM
  exact mul_nonneg (div_nonneg h1 h2) hgamma

lemma feasChi_nonneg (C : ByrdOmojokunConstants) {Lf MW Lc MA Mc nu0 : ℝ}
    (hMc : 0 ≤ Mc) :
    0 ≤ feasChi C Lf MW Lc MA Mc nu0 := by
  rw [feasChi_def]
  have hp0 := C.pi0_pos
  have hp1 := C.pi1_pos
  have hzeta := C.zeta_pos
  have htau := C.tau_pos
  have hxi := C.xi_pos
  have hM := feasStepScale_nonneg Lf MW Lc MA nu0
  have hmax1 : (0 : ℝ) ≤ max 1 Mc := zero_le_one.trans (le_max_left 1 Mc)
  positivity

lemma feasChi_pos (C : ByrdOmojokunConstants) {Lf MW Lc MA Mc nu0 : ℝ}
    (hMc : 0 < Mc) (hM : 0 < feasStepScale Lf MW Lc MA nu0) :
    0 < feasChi C Lf MW Lc MA Mc nu0 := by
  rw [feasChi_def]
  have hp0 := C.pi0_pos
  have hp1 := C.pi1_pos
  have hzeta := C.zeta_pos
  have htau := C.tau_pos
  have hxi := C.xi_pos
  have hmax1 : (0 : ℝ) < max 1 Mc := zero_lt_one.trans_le (le_max_left 1 Mc)
  positivity

lemma feasGamma_pos (C : ByrdOmojokunConstants) {Lf MW Lc MA Mc nu0 nuAnchor mu : ℝ}
    (hMc : 0 ≤ Mc) (hnu : 0 < nuAnchor) (hmu : 0 < mu) :
    0 < feasGamma C Lf MW Lc MA Mc nu0 nuAnchor mu := by
  rw [feasGamma_def]
  have hEv : 0 ≤ feasErrorLevel C Mc nuAnchor := feasErrorLevel_nonneg C hMc hnu
  have hrad : feasErrorLevel C Mc nuAnchor ^ 2 ≤
      feasErrorLevel C Mc nuAnchor ^ 2 +
        8 * noiseErrorSum C nuAnchor / feasChi C Lf MW Lc MA Mc nu0 :=
    le_add_of_nonneg_right (div_nonneg (mul_nonneg (by norm_num) (noiseErrorSum_nonneg C hnu))
      (feasChi_nonneg C hMc))
  have hsqrt : feasErrorLevel C Mc nuAnchor ≤
      Real.sqrt (feasErrorLevel C Mc nuAnchor ^ 2 +
        8 * noiseErrorSum C nuAnchor / feasChi C Lf MW Lc MA Mc nu0) :=
    calc feasErrorLevel C Mc nuAnchor
        = Real.sqrt (feasErrorLevel C Mc nuAnchor ^ 2) := (Real.sqrt_sq hEv).symm
      _ ≤ Real.sqrt (feasErrorLevel C Mc nuAnchor ^ 2 +
            8 * noiseErrorSum C nuAnchor / feasChi C Lf MW Lc MA Mc nu0) :=
          Real.sqrt_le_sqrt hrad
  linarith only [hsqrt, hmu]

end Helpers

/-! ### 1. Lemma 1: Normal-Step Cauchy Decrease -/

section Lemma1

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- **Lemma 1**: The step `p_k` computed by Algorithm 1 satisfies
`vpred_k(p_k) ≥ (‖Ã_k^* c̃_k‖ / (2 ‖c̃_k‖)) * min (ζ Δ_k) (‖Ã_k^* c̃_k‖ / ‖Ã_k^* Ã_k‖)`. -/
theorem vpred_cauchy_decrease {C : ByrdOmojokunConstants} {P : NoisyEqualityProblem E F}
    {it : ByrdOmojokunIterate E} (h : IsByrdOmojokunRun C P it) (k : ℕ) :
    (‖(P.ATilde (it.x k)).adjoint (P.cTilde (it.x k))‖ / (2 * ‖P.cTilde (it.x k)‖)) *
        min (C.zeta * it.delta k)
          (‖(P.ATilde (it.x k)).adjoint (P.cTilde (it.x k))‖ /
            ‖(P.ATilde (it.x k)).adjoint.comp (P.ATilde (it.x k))‖) ≤
      vpred P (it.x k) (it.p k) := by
  set A := P.ATilde (it.x k)
  set c := P.cTilde (it.x k)
  set g := A.adjoint c
  set G := A.adjoint.comp A
  by_cases hg : g = 0
  · rw [hg, norm_zero, zero_div, zero_mul]
    exact h.vpred_nonneg k
  by_cases hc : c = 0
  · exfalso; apply hg; simp [g, hc]
  have hg_pos : 0 < ‖g‖ := norm_pos_iff.mpr hg
  have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc
  have hA_ne : A ≠ 0 := by
    intro hA0
    apply hg
    have hadj0 : A.adjoint = 0 := by rw [hA0, map_zero]
    simp [g, hadj0]
  have hG_ne : G ≠ 0 := fun hG0 ↦
    hA_ne (ContinuousLinearMap.adjoint_comp_self_eq_zero_iff.mp hG0)
  have hG_pos : 0 < ‖G‖ := norm_pos_iff.mpr hG_ne
  set t := min (C.zeta * it.delta k / ‖g‖) (1 / ‖G‖)
  have ht_pos : 0 < t :=
    lt_min (div_pos (mul_pos C.zeta_pos (h.delta_pos k)) hg_pos) (div_pos one_pos hG_pos)
  set v : E := (-t) • g
  have hv_norm : ‖v‖ ≤ C.zeta * it.delta k := by
    rw [norm_smul, norm_neg, Real.norm_of_nonneg ht_pos.le]
    calc t * ‖g‖ ≤ (C.zeta * it.delta k / ‖g‖) * ‖g‖ :=
          mul_le_mul_of_nonneg_right (min_le_left _ _) hg_pos.le
      _ = C.zeta * it.delta k := div_mul_cancel₀ _ hg_pos.ne'
  have hv_opt := h.v_opt k v hv_norm
  have hsq_step : ‖A v + c‖ ^ 2 ≤ ‖c‖ ^ 2 - t * ‖g‖ ^ 2 := by
    have hexp : ‖A v + c‖ ^ 2 =
        ‖c‖ ^ 2 - 2 * t * inner ℝ c (A g) + t ^ 2 * ‖A g‖ ^ 2 := by
      have hAv : A v = (-t) • A g := map_smul A (-t) g
      rw [hAv, norm_add_sq_real, norm_smul, norm_neg, Real.norm_of_nonneg ht_pos.le,
        real_inner_smul_left, real_inner_comm (A g) c]
      ring
    have hinner : inner ℝ c (A g) = ‖g‖ ^ 2 := by
      rw [← ContinuousLinearMap.adjoint_inner_left]
      exact real_inner_self_eq_norm_sq g
    have hAg_sq : ‖A g‖ ^ 2 ≤ ‖G‖ * ‖g‖ ^ 2 := by
      rw [← inner_adjoint_comp_self_eq_norm_sq A g]
      calc inner ℝ g (G g) ≤ |inner ℝ g (G g)| := le_abs_self _
        _ ≤ ‖g‖ * ‖G g‖ := abs_real_inner_le_norm g (G g)
        _ ≤ ‖g‖ * (‖G‖ * ‖g‖) := mul_le_mul_of_nonneg_left (G.le_opNorm g) hg_pos.le
        _ = ‖G‖ * ‖g‖ ^ 2 := by ring
    have ht_G : t * ‖G‖ ≤ 1 := by
      calc t * ‖G‖ ≤ (1 / ‖G‖) * ‖G‖ := mul_le_mul_of_nonneg_right (min_le_right _ _) hG_pos.le
        _ = 1 := div_mul_cancel₀ 1 hG_pos.ne'
    have hquad : t ^ 2 * ‖A g‖ ^ 2 ≤ t * ‖g‖ ^ 2 := by
      calc t ^ 2 * ‖A g‖ ^ 2 ≤ t ^ 2 * (‖G‖ * ‖g‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hAg_sq (sq_nonneg t)
        _ = (t * ‖G‖) * (t * ‖g‖ ^ 2) := by ring
        _ ≤ 1 * (t * ‖g‖ ^ 2) :=
            mul_le_mul_of_nonneg_right ht_G (mul_nonneg ht_pos.le (sq_nonneg ‖g‖))
        _ = t * ‖g‖ ^ 2 := one_mul _
    rw [hexp, hinner]
    linarith only [hquad]
  have hsq_vk : ‖A (it.v k) + c‖ ^ 2 ≤ ‖c‖ ^ 2 - t * ‖g‖ ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hv_opt |>.trans hsq_step
  have hvk_le_c : ‖A (it.v k) + c‖ ≤ ‖c‖ := by
    have h1 : ‖A (it.v k) + c‖ ^ 2 ≤ ‖c‖ ^ 2 :=
      hsq_vk.trans (sub_le_self _ (mul_nonneg ht_pos.le (sq_nonneg ‖g‖)))
    exact (sq_le_sq₀ (norm_nonneg _) hc_pos.le).mp h1
  have hdiff_mul : t * ‖g‖ ^ 2 ≤ (‖c‖ - ‖A (it.v k) + c‖) * (2 * ‖c‖) := by
    calc t * ‖g‖ ^ 2 ≤ ‖c‖ ^ 2 - ‖A (it.v k) + c‖ ^ 2 := by linarith only [hsq_vk]
      _ = (‖c‖ - ‖A (it.v k) + c‖) * (‖c‖ + ‖A (it.v k) + c‖) := by ring
      _ ≤ (‖c‖ - ‖A (it.v k) + c‖) * (2 * ‖c‖) := by
          refine mul_le_mul_of_nonneg_left (by linarith only [hvk_le_c]) (sub_nonneg.mpr hvk_le_c)
  have hvpred_ge : t * ‖g‖ ^ 2 / (2 * ‖c‖) ≤ vpred P (it.x k) (it.p k) := by
    rw [vpred_apply, h.p_eq_lin k]
    exact (div_le_iff₀ (by positivity : 0 < 2 * ‖c‖)).mpr hdiff_mul
  have hmin_eq : t * ‖g‖ = min (C.zeta * it.delta k) (‖g‖ / ‖G‖) := by
    dsimp only [t]
    rw [min_mul_of_nonneg _ _ hg_pos.le, div_mul_cancel₀ _ hg_pos.ne', one_div_mul_eq_div]
  calc (‖g‖ / (2 * ‖c‖)) * min (C.zeta * it.delta k) (‖g‖ / ‖G‖)
      = (‖g‖ / (2 * ‖c‖)) * (t * ‖g‖) := by rw [hmin_eq]
    _ = t * ‖g‖ ^ 2 / (2 * ‖c‖) := by ring
    _ ≤ vpred P (it.x k) (it.p k) := hvpred_ge

end Lemma1

/-! ### 2. Lemma 2: Accuracy of the Model of the Merit Function -/

section Lemma2

private lemma abs_normal_model_sub_cTilde_le {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {C : ByrdOmojokunConstants} {P : NoisyEqualityProblem E F} {Lc : ℝ}
    (hc_diff : Differentiable ℝ P.c)
    (hc_lip : ∀ y z : E, ‖fderiv ℝ P.c y - fderiv ℝ P.c z‖ ≤ Lc * ‖y - z‖)
    (hdA : ∀ z : E, ‖P.deltaA z‖ ≤ C.epsA)
    (hdC : ∀ z : E, ‖P.deltaC z‖ ≤ C.epsC) (x p : E) :
    |‖P.ATilde x p + P.cTilde x‖ - ‖P.cTilde (x + p)‖| ≤
      (Lc / 2) * ‖p‖ ^ 2 + C.epsA * ‖p‖ + 2 * C.epsC := by
  let rem : F := P.c (x + p) - P.c x - fderiv ℝ P.c x p
  have hc_taylor : ‖P.c (x + (1 : ℝ) • p) - P.c x - (1 : ℝ) • fderiv ℝ P.c x p‖ ≤
      (Lc / 2) * 1 ^ 2 * ‖p‖ ^ 2 :=
    Optimization.norm_sub_fderiv_le_of_fderiv_lipschitzOn_segment zero_le_one
      (fun _ _ ↦ Set.mem_univ _) (fun z _ ↦ hc_diff z) (fun y _ z _ ↦ hc_lip y z)
  have hrem_bd : ‖rem‖ ≤ (Lc / 2) * ‖p‖ ^ 2 := by
    simpa only [rem, one_smul, one_pow, mul_one] using hc_taylor
  have h1 : |‖P.ATilde x p + P.cTilde x‖ - ‖P.cTilde (x + p)‖| ≤
      ‖(P.ATilde x p + P.cTilde x) - P.cTilde (x + p)‖ := abs_norm_sub_norm_le _ _
  have hid :
      (P.ATilde x p + P.cTilde x) - P.cTilde (x + p) =
        (-rem + P.deltaA x p) + (P.deltaC x - P.deltaC (x + p)) := by
    have hA : P.ATilde x = fderiv ℝ P.c x + P.deltaA x := by rw [P.deltaA_apply]; abel
    have hc1 : P.cTilde x = P.c x + P.deltaC x := by rw [P.deltaC_apply]; abel
    have hc2 : P.cTilde (x + p) = P.c (x + p) + P.deltaC (x + p) := by rw [P.deltaC_apply]; abel
    rw [hA, add_apply, hc1, hc2]
    dsimp only [rem]
    abel
  have h_dA : ‖P.deltaA x p‖ ≤ C.epsA * ‖p‖ :=
    ((P.deltaA x).le_opNorm p).trans (mul_le_mul_of_nonneg_right (hdA x) (norm_nonneg p))
  have hrem_dA : ‖-rem + P.deltaA x p‖ ≤ ‖rem‖ + ‖P.deltaA x p‖ :=
    (norm_add_le (-rem) (P.deltaA x p)).trans (add_le_add (norm_neg rem).le le_rfl)
  have hdc : ‖P.deltaC x - P.deltaC (x + p)‖ ≤ ‖P.deltaC x‖ + ‖P.deltaC (x + p)‖ :=
    norm_sub_le _ _
  calc |‖P.ATilde x p + P.cTilde x‖ - ‖P.cTilde (x + p)‖|
      ≤ ‖(-rem + P.deltaA x p) + (P.deltaC x - P.deltaC (x + p))‖ := hid ▸ h1
    _ ≤ ‖-rem + P.deltaA x p‖ + ‖P.deltaC x - P.deltaC (x + p)‖ := norm_add_le _ _
    _ ≤ (‖rem‖ + ‖P.deltaA x p‖) + (‖P.deltaC x‖ + ‖P.deltaC (x + p)‖) :=
        add_le_add hrem_dA hdc
    _ ≤ ((Lc / 2) * ‖p‖ ^ 2 + C.epsA * ‖p‖) + (C.epsC + C.epsC) :=
        add_le_add (add_le_add hrem_bd h_dA) (add_le_add (hdC x) (hdC (x + p)))
    _ = (Lc / 2) * ‖p‖ ^ 2 + C.epsA * ‖p‖ + 2 * C.epsC := by ring

private lemma abs_tangential_model_sub_fTilde_le {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {C : ByrdOmojokunConstants} {P : NoisyEqualityProblem E F} {Lf MW : ℝ}
    (hf_diff : Differentiable ℝ P.f)
    (hf_lip : ∀ y z : E, ‖gradient P.f y - gradient P.f z‖ ≤ Lf * ‖y - z‖)
    {W : E →L[ℝ] E} (hW : ‖W‖ ≤ MW)
    (hdF : ∀ z : E, |P.deltaF z| ≤ C.epsF)
    (hdG : ∀ z : E, ‖P.deltaG z‖ ≤ C.epsG) (x p : E) :
    |P.f x - P.f (x + p) + inner ℝ p (gradient P.f x) +
      (P.deltaF x - P.deltaF (x + p) + inner ℝ p (P.deltaG x) +
        (1 / 2 : ℝ) * inner ℝ p (W p))| ≤
      ((Lf + MW) / 2) * ‖p‖ ^ 2 + C.epsG * ‖p‖ + 2 * C.epsF := by
  have hf_taylor : |P.f (x + (1 : ℝ) • p) - P.f x - 1 * inner ℝ (gradient P.f x) p| ≤
      (Lf / 2) * 1 ^ 2 * ‖p‖ ^ 2 :=
    Optimization.abs_sub_inner_gradient_le_of_gradient_lipschitzOn_segment zero_le_one
      (fun _ _ ↦ Set.mem_univ _) (fun z _ ↦ hf_diff z) (fun y _ z _ ↦ hf_lip y z)
  have hf_taylor' : |P.f (x + p) - P.f x - inner ℝ (gradient P.f x) p| ≤
      (Lf / 2) * ‖p‖ ^ 2 := by
    simpa only [one_smul, one_mul, one_pow, mul_one] using hf_taylor
  have hobj_bd :
      |P.f x - P.f (x + p) + inner ℝ p (gradient P.f x)| ≤ (Lf / 2) * ‖p‖ ^ 2 := by
    have heq : P.f x - P.f (x + p) + inner ℝ p (gradient P.f x) =
        -(P.f (x + p) - P.f x - inner ℝ (gradient P.f x) p) := by
      rw [real_inner_comm p (gradient P.f x)]
      ring
    rw [heq, abs_neg]
    exact hf_taylor'
  have hW_bd : |(1 / 2 : ℝ) * inner ℝ p (W p)| ≤ (MW / 2) * ‖p‖ ^ 2 := by
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2)]
    have h1 : |inner ℝ p (W p)| ≤ ‖p‖ * ‖W p‖ := abs_real_inner_le_norm p (W p)
    have h2 : ‖W p‖ ≤ MW * ‖p‖ :=
      (W.le_opNorm p).trans (mul_le_mul_of_nonneg_right hW (norm_nonneg p))
    calc (1 / 2 : ℝ) * |inner ℝ p (W p)|
        ≤ (1 / 2 : ℝ) * (‖p‖ * (MW * ‖p‖)) :=
          mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left h2 (norm_nonneg p)))
            (by positivity)
      _ = (MW / 2) * ‖p‖ ^ 2 := by ring
  have hg_bd : |inner ℝ p (P.deltaG x)| ≤ C.epsG * ‖p‖ := by
    calc |inner ℝ p (P.deltaG x)| ≤ ‖p‖ * ‖P.deltaG x‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖p‖ * C.epsG := mul_le_mul_of_nonneg_left (hdG x) (norm_nonneg p)
      _ = C.epsG * ‖p‖ := mul_comm _ _
  have hdF_bd : |P.deltaF x - P.deltaF (x + p)| ≤ C.epsF + C.epsF :=
    (abs_sub (P.deltaF x) (P.deltaF (x + p))).trans (add_le_add (hdF x) (hdF (x + p)))
  calc |P.f x - P.f (x + p) + inner ℝ p (gradient P.f x) +
        (P.deltaF x - P.deltaF (x + p) + inner ℝ p (P.deltaG x) +
          (1 / 2 : ℝ) * inner ℝ p (W p))|
      ≤ |P.f x - P.f (x + p) + inner ℝ p (gradient P.f x)| +
          |P.deltaF x - P.deltaF (x + p) + inner ℝ p (P.deltaG x) +
            (1 / 2 : ℝ) * inner ℝ p (W p)| := abs_add_le _ _
    _ ≤ |P.f x - P.f (x + p) + inner ℝ p (gradient P.f x)| +
          (|P.deltaF x - P.deltaF (x + p) + inner ℝ p (P.deltaG x)| +
            |(1 / 2 : ℝ) * inner ℝ p (W p)|) :=
          add_le_add le_rfl (abs_add_le _ _)
    _ ≤ |P.f x - P.f (x + p) + inner ℝ p (gradient P.f x)| +
          ((|P.deltaF x - P.deltaF (x + p)| + |inner ℝ p (P.deltaG x)|) +
            |(1 / 2 : ℝ) * inner ℝ p (W p)|) :=
          add_le_add le_rfl (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ (Lf / 2) * ‖p‖ ^ 2 + (((C.epsF + C.epsF) + C.epsG * ‖p‖) + (MW / 2) * ‖p‖ ^ 2) :=
          add_le_add hobj_bd (add_le_add (add_le_add hdF_bd hg_bd) hW_bd)
    _ = ((Lf + MW) / 2) * ‖p‖ ^ 2 + C.epsG * ‖p‖ + 2 * C.epsF := by ring

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- **Lemma 2 (`\label{lem2_res}`, Accuracy of the Model of the Merit Function)**:
Under Assumptions 1–3,
`|ared_k(p_k) - pred_k(p_k)| ≤ M_L(ν_k) Δ_k² + (ε_g + ν_k ε_A) Δ_k + 2(ε_f + ν_k ε_c)`. -/
theorem abs_ared_sub_pred_le {C : ByrdOmojokunConstants} {P : NoisyEqualityProblem E F}
    {it : ByrdOmojokunIterate E} {Lf Lc MA MW Mc fMin : ℝ}
    (hRun : IsByrdOmojokunRun C P it) (hSmooth : HasSmoothProblem P Lf Lc)
    (hBdd : HasBoundedIterates P it MA MW Mc fMin) (hNoise : HasBoundedNoise C P) (k : ℕ) :
    |ared P (it.x k) (it.p k) (it.nu k) - predRed P (it.W k) (it.x k) (it.p k) (it.nu k)| ≤
      feasModelLip Lf MW Lc (it.nu k) * it.delta k ^ 2 +
        (C.epsG + it.nu k * C.epsA) * it.delta k +
        2 * (C.epsF + it.nu k * C.epsC) := by
  have hnu_pos : 0 < it.nu k := hRun.nu_pos k
  have hdel_pos : 0 < it.delta k := hRun.delta_pos k
  have hp_norm : ‖it.p k‖ ≤ it.delta k := hRun.p_norm k
  have hdecomp :
      ared P (it.x k) (it.p k) (it.nu k) - predRed P (it.W k) (it.x k) (it.p k) (it.nu k) =
        (P.f (it.x k) - P.f (it.x k + it.p k) + inner ℝ (it.p k) (gradient P.f (it.x k)) +
          (P.deltaF (it.x k) - P.deltaF (it.x k + it.p k) +
            inner ℝ (it.p k) (P.deltaG (it.x k)) +
            (1 / 2 : ℝ) * inner ℝ (it.p k) (it.W k (it.p k)))) +
          it.nu k * (‖P.ATilde (it.x k) (it.p k) + P.cTilde (it.x k)‖ -
            ‖P.cTilde (it.x k + it.p k)‖) := by
    rw [ared_apply, noisyMeritPhi_apply, noisyMeritPhi_apply, predRed_eq_vpred_sub, vpred_apply]
    have hf1 : P.fTilde (it.x k) = P.f (it.x k) + P.deltaF (it.x k) := by
      rw [P.deltaF_apply]; ring
    have hf2 : P.fTilde (it.x k + it.p k) = P.f (it.x k + it.p k) + P.deltaF (it.x k + it.p k) := by
      rw [P.deltaF_apply]; ring
    have hg1 : P.gTilde (it.x k) = gradient P.f (it.x k) + P.deltaG (it.x k) := by
      rw [P.deltaG_apply]; abel
    rw [hf1, hf2, hg1, inner_add_right]
    ring
  have hpart1 := abs_tangential_model_sub_fTilde_le hSmooth.f_diff hSmooth.grad_lip
    (hBdd.W_bound k) hNoise.deltaF_bound hNoise.deltaG_bound (it.x k) (it.p k)
  have hc_term_bd := abs_normal_model_sub_cTilde_le hSmooth.c_diff hSmooth.jac_lip
    hNoise.deltaA_bound hNoise.deltaC_bound (it.x k) (it.p k)
  have hsq_le : ‖it.p k‖ ^ 2 ≤ it.delta k ^ 2 :=
    sq_le_sq' (by linarith only [norm_nonneg (it.p k), hdel_pos]) hp_norm
  have hmax_le : (1 / 2 : ℝ) * (Lf + MW + it.nu k * Lc) ≤ feasModelLip Lf MW Lc (it.nu k) := by
    rw [feasModelLip_def]
    linarith only [le_max_left (Lf + MW) (it.nu k * Lc), le_max_right (Lf + MW) (it.nu k * Lc)]
  have hcomb :
      |ared P (it.x k) (it.p k) (it.nu k) - predRed P (it.W k) (it.x k) (it.p k) (it.nu k)| ≤
        (1 / 2 : ℝ) * (Lf + MW + it.nu k * Lc) * ‖it.p k‖ ^ 2 +
          (C.epsG + it.nu k * C.epsA) * ‖it.p k‖ + 2 * (C.epsF + it.nu k * C.epsC) := by
    rw [hdecomp]
    have ha := abs_add_le
      (P.f (it.x k) - P.f (it.x k + it.p k) + inner ℝ (it.p k) (gradient P.f (it.x k)) +
        (P.deltaF (it.x k) - P.deltaF (it.x k + it.p k) +
          inner ℝ (it.p k) (P.deltaG (it.x k)) +
          (1 / 2 : ℝ) * inner ℝ (it.p k) (it.W k (it.p k))))
      (it.nu k * (‖P.ATilde (it.x k) (it.p k) + P.cTilde (it.x k)‖ -
        ‖P.cTilde (it.x k + it.p k)‖))
    rw [abs_mul, abs_of_pos hnu_pos] at ha
    have hnu_bd := mul_le_mul_of_nonneg_left hc_term_bd hnu_pos.le
    calc |P.f (it.x k) - P.f (it.x k + it.p k) + inner ℝ (it.p k) (gradient P.f (it.x k)) +
            (P.deltaF (it.x k) - P.deltaF (it.x k + it.p k) +
              inner ℝ (it.p k) (P.deltaG (it.x k)) +
              (1 / 2 : ℝ) * inner ℝ (it.p k) (it.W k (it.p k))) +
            it.nu k * (‖P.ATilde (it.x k) (it.p k) + P.cTilde (it.x k)‖ -
              ‖P.cTilde (it.x k + it.p k)‖)|
        ≤ (((Lf + MW) / 2) * ‖it.p k‖ ^ 2 + C.epsG * ‖it.p k‖ + 2 * C.epsF) +
            it.nu k * ((Lc / 2) * ‖it.p k‖ ^ 2 + C.epsA * ‖it.p k‖ + 2 * C.epsC) :=
          ha.trans (add_le_add hpart1 hnu_bd)
      _ = (1 / 2 : ℝ) * (Lf + MW + it.nu k * Lc) * ‖it.p k‖ ^ 2 +
            (C.epsG + it.nu k * C.epsA) * ‖it.p k‖ + 2 * (C.epsF + it.nu k * C.epsC) := by ring
  have h1 : (1 / 2 : ℝ) * (Lf + MW + it.nu k * Lc) * ‖it.p k‖ ^ 2 ≤
      feasModelLip Lf MW Lc (it.nu k) * it.delta k ^ 2 := by
    have hnn : 0 ≤ (1 / 2 : ℝ) * (Lf + MW + it.nu k * Lc) := by
      have : 0 ≤ Lf + MW + it.nu k * Lc :=
        add_nonneg (add_nonneg hSmooth.Lf_nonneg hBdd.MW_nonneg)
          (mul_nonneg hnu_pos.le hSmooth.Lc_nonneg)
      positivity
    calc (1 / 2 : ℝ) * (Lf + MW + it.nu k * Lc) * ‖it.p k‖ ^ 2
        ≤ (1 / 2 : ℝ) * (Lf + MW + it.nu k * Lc) * it.delta k ^ 2 :=
          mul_le_mul_of_nonneg_left hsq_le hnn
      _ ≤ feasModelLip Lf MW Lc (it.nu k) * it.delta k ^ 2 :=
          mul_le_mul_of_nonneg_right hmax_le (sq_nonneg _)
  have h2 : (C.epsG + it.nu k * C.epsA) * ‖it.p k‖ ≤ (C.epsG + it.nu k * C.epsA) * it.delta k :=
    mul_le_mul_of_nonneg_left hp_norm
      (add_nonneg C.epsG_nonneg (mul_nonneg hnu_pos.le C.epsA_nonneg))
  exact hcomb.trans (add_le_add (add_le_add h1 h2) le_rfl)

end Lemma2

/-! ### 3. Lemma 3 & Corollary 1: Feasibility Trust-Region Increase and Lower Bound -/

section Lemma3Cor1

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- **Lemma 3 (`\label{tr-lbBO}`, `Noisy_BO.tex` L521)**:
If `‖Ã_k^* c̃_k‖ > E_v(k) + γ` for `γ > 0`, then `min (Δ̄(γ)) (‖Ã_k^* c̃_k‖ / ‖Ã_k^* Ã_k‖) = Δ̄(γ)`
(assuming Assumption 2 iterate bounds). -/
theorem min_feasDeltaBar_eq {C : ByrdOmojokunConstants} {P : NoisyEqualityProblem E F}
    {it : ByrdOmojokunIterate E} {Lf Lc MA MW Mc fMin gamma : ℝ}
    (hRun : IsByrdOmojokunRun C P it)
    (hBdd : HasBoundedIterates P it MA MW Mc fMin)
    (hgamma : 0 < gamma) (k : ℕ)
    (hgrad : feasErrorLevel C Mc (it.nu k) + gamma <
      ‖(P.ATilde (it.x k)).adjoint (P.cTilde (it.x k))‖) :
    min (feasDeltaBar C Lf MW Lc MA Mc (it.nu 0) gamma)
      (‖(P.ATilde (it.x k)).adjoint (P.cTilde (it.x k))‖ /
        ‖(P.ATilde (it.x k)).adjoint.comp (P.ATilde (it.x k))‖) =
      feasDeltaBar C Lf MW Lc MA Mc (it.nu 0) gamma := by
  refine min_eq_left (le_of_lt ?_)
  set A := P.ATilde (it.x k)
  set c := P.cTilde (it.x k)
  set G := A.adjoint.comp A
  have hEv_nn : 0 ≤ feasErrorLevel C Mc (it.nu k) :=
    feasErrorLevel_nonneg C hBdd.Mc_nonneg (hRun.nu_pos k)
  have hAc_gt : gamma < ‖A.adjoint c‖ := lt_of_le_of_lt (le_add_of_nonneg_left hEv_nn) hgrad
  have hA_ne : A ≠ 0 := fun h0 ↦ by
    have : ‖A.adjoint c‖ = 0 := by simp [h0]
    rw [this] at hAc_gt; exact hgamma.not_gt hAc_gt
  have hG_ne : G ≠ 0 := fun h0 ↦
    hA_ne (ContinuousLinearMap.adjoint_comp_self_eq_zero_iff.mp h0)
  have hG_pos : 0 < ‖G‖ := norm_pos_iff.mpr hG_ne
  have hMA_pos : 0 < MA := (norm_pos_iff.mpr hA_ne).trans_le (hBdd.A_bound k)
  have hG_le_sq : ‖G‖ ≤ MA ^ 2 := by
    have heq : ‖G‖ = ‖A‖ ^ 2 := by
      dsimp only [G]
      rw [ContinuousLinearMap.norm_adjoint_comp_self, sq]
    rw [heq]
    exact sq_le_sq' (by linarith only [norm_nonneg A, hMA_pos]) (hBdd.A_bound k)
  have hM_ge : MA ^ 2 ≤ feasStepScale Lf MW Lc MA (it.nu 0) := by
    rw [feasStepScale_def]
    exact (le_max_right Lc _).trans (le_max_right _ _)
  have hM_pos : 0 < feasStepScale Lf MW Lc MA (it.nu 0) :=
    (sq_pos_of_pos hMA_pos).trans_le hM_ge
  have hconst_lt : C.pi1 * C.zeta / C.xi < 1 := by
    rw [C.xi_def]
    have hpi0 : 1 - C.pi0 ≠ 0 := (sub_pos.mpr C.pi0_lt_one).ne'
    have hdiv : C.pi1 * C.zeta / (2 / (1 - C.pi0)) =
        (1 / 2 : ℝ) * (C.pi1 * C.zeta) * (1 - C.pi0) := by
      field_simp [hpi0]
    rw [hdiv]
    have h1 : C.pi1 * C.zeta ≤ 1 := by
      calc C.pi1 * C.zeta ≤ 1 * 1 :=
            mul_le_mul C.pi1_lt_one.le C.zeta_lt_one.le C.zeta_pos.le zero_le_one
        _ = 1 := one_mul 1
    have h2 : (1 / 2 : ℝ) * (C.pi1 * C.zeta) * (1 - C.pi0) < 1 * 1 * 1 := by
      nlinarith [C.pi1_pos, C.zeta_pos, C.pi0_pos, C.pi0_lt_one]
    linarith only [h2]
  have hdel_lt : feasDeltaBar C Lf MW Lc MA Mc (it.nu 0) gamma < gamma / MA ^ 2 := by
    rw [feasDeltaBar_def]
    have hmax1 : (1 : ℝ) ≤ max 1 Mc := le_max_left 1 Mc
    have hstep1 :
        (C.pi1 * C.zeta / (C.xi * max 1 Mc * feasStepScale Lf MW Lc MA (it.nu 0))) * gamma <
          (1 / (max 1 Mc * feasStepScale Lf MW Lc MA (it.nu 0))) * gamma := by
      have hcoef : C.pi1 * C.zeta / (C.xi * max 1 Mc * feasStepScale Lf MW Lc MA (it.nu 0)) <
          1 / (max 1 Mc * feasStepScale Lf MW Lc MA (it.nu 0)) := by
        have heq1 : C.pi1 * C.zeta / (C.xi * max 1 Mc * feasStepScale Lf MW Lc MA (it.nu 0)) =
            (C.pi1 * C.zeta / C.xi) / (max 1 Mc * feasStepScale Lf MW Lc MA (it.nu 0)) := by ring
        rw [heq1]
        exact div_lt_div_of_pos_right hconst_lt (mul_pos (zero_lt_one.trans_le hmax1) hM_pos)
      exact mul_lt_mul_of_pos_right hcoef hgamma
    have hstep2 :
        (1 / (max 1 Mc * feasStepScale Lf MW Lc MA (it.nu 0))) * gamma ≤ gamma / MA ^ 2 := by
      have hprod : MA ^ 2 ≤ max 1 Mc * feasStepScale Lf MW Lc MA (it.nu 0) := by
        calc MA ^ 2 = 1 * MA ^ 2 := (one_mul _).symm
          _ ≤ max 1 Mc * feasStepScale Lf MW Lc MA (it.nu 0) :=
              mul_le_mul hmax1 hM_ge (sq_nonneg MA) (zero_le_one.trans hmax1)
      calc (1 / (max 1 Mc * feasStepScale Lf MW Lc MA (it.nu 0))) * gamma
          = gamma / (max 1 Mc * feasStepScale Lf MW Lc MA (it.nu 0)) := by ring
        _ ≤ gamma / MA ^ 2 := div_le_div_of_nonneg_left hgamma.le (sq_pos_of_pos hMA_pos) hprod
    exact hstep1.trans_le hstep2
  have hchain : gamma / MA ^ 2 < ‖A.adjoint c‖ / ‖G‖ := by
    calc gamma / MA ^ 2 ≤ gamma / ‖G‖ := div_le_div_of_nonneg_left hgamma.le hG_pos hG_le_sq
      _ < ‖A.adjoint c‖ / ‖G‖ := div_lt_div_of_pos_right hAc_gt hG_pos
  exact hdel_lt.trans hchain

/-- **Lemma 3 (`\label{tr-lbBO}`, `Noisy_BO.tex` L522–523)**:
Under Assumptions 1–3, if `‖Ã_k^* c̃_k‖ > E_v(k) + γ` (`γ > 0`) and `Δ_k ≤ Δ̄(γ)`, then the step
`p_k` is accepted (`π₀ < ρ_k`) and `Δ_{k+1} = τ Δ_k`. -/
theorem trustRegion_increase_feasibility {C : ByrdOmojokunConstants}
    {P : NoisyEqualityProblem E F} {it : ByrdOmojokunIterate E}
    {Lf Lc MA MW Mc fMin gamma : ℝ}
    (hRun : IsByrdOmojokunRun C P it) (hSmooth : HasSmoothProblem P Lf Lc)
    (hBdd : HasBoundedIterates P it MA MW Mc fMin) (hNoise : HasBoundedNoise C P)
    (hgamma : 0 < gamma) (k : ℕ)
    (hgrad : feasErrorLevel C Mc (it.nu k) + gamma <
      ‖(P.ATilde (it.x k)).adjoint (P.cTilde (it.x k))‖)
    (hdel : it.delta k ≤ feasDeltaBar C Lf MW Lc MA Mc (it.nu 0) gamma) :
    C.pi0 < relaxedRatio C P (it.W k) (it.x k) (it.p k) (it.nu k) ∧
      it.x (k + 1) = it.x k + it.p k ∧
      it.delta (k + 1) = C.tau * it.delta k := by
  set A := P.ATilde (it.x k)
  set c := P.cTilde (it.x k)
  set nuk := it.nu k
  set delk := it.delta k
  have hnu_pos : 0 < nuk := hRun.nu_pos k
  have hdel_pos : 0 < delk := hRun.delta_pos k
  have hp1 := C.pi1_pos
  have hzeta := C.zeta_pos
  have hxi := C.xi_pos
  have heg := C.epsG_nonneg
  have hea := C.epsA_nonneg
  have hEv_nn : 0 ≤ feasErrorLevel C Mc nuk := feasErrorLevel_nonneg C hBdd.Mc_nonneg hnu_pos
  have hAc_gt : gamma < ‖A.adjoint c‖ := lt_of_le_of_lt (le_add_of_nonneg_left hEv_nn) hgrad
  have hc_ne : c ≠ 0 := fun h0 ↦ by
    have : ‖A.adjoint c‖ = 0 := by simp [h0]
    rw [this] at hAc_gt; exact hgamma.not_gt hAc_gt
  have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc_ne
  have hMc_pos : 0 < Mc := hc_pos.trans_le (hBdd.c_bound k)
  have hmin_bar := min_feasDeltaBar_eq (Lf := Lf) (Lc := Lc) hRun hBdd hgamma k hgrad
  have hmin_zeta :
      min (C.zeta * delk) (‖A.adjoint c‖ / ‖A.adjoint.comp A‖) = C.zeta * delk := by
    refine min_eq_left ?_
    have hz : C.zeta * delk ≤ feasDeltaBar C Lf MW Lc MA Mc (it.nu 0) gamma :=
      (mul_le_of_le_one_left hdel_pos.le C.zeta_lt_one.le).trans hdel
    have hbar_le : feasDeltaBar C Lf MW Lc MA Mc (it.nu 0) gamma ≤
        ‖A.adjoint c‖ / ‖A.adjoint.comp A‖ := by
      rw [← hmin_bar]
      exact min_le_right _ _
    exact hz.trans hbar_le
  have hlem1 := vpred_cauchy_decrease hRun k
  rw [hmin_zeta] at hlem1
  have hAc_div_c : C.xi / (C.pi1 * C.zeta) * (C.epsG / nuk + C.epsA) + gamma / Mc <
      ‖A.adjoint c‖ / ‖c‖ := by
    have hmul : (C.xi / (C.pi1 * C.zeta) * (C.epsG / nuk + C.epsA) + gamma / Mc) * Mc =
        feasErrorLevel C Mc nuk + gamma := by
      rw [feasErrorLevel_def]
      field_simp [hMc_pos.ne']
    have h1 : C.xi / (C.pi1 * C.zeta) * (C.epsG / nuk + C.epsA) + gamma / Mc <
        ‖A.adjoint c‖ / Mc := by
      rw [lt_div_iff₀ hMc_pos, hmul]
      exact hgrad
    have h2 : ‖A.adjoint c‖ / Mc ≤ ‖A.adjoint c‖ / ‖c‖ :=
      div_le_div_of_nonneg_left (norm_nonneg _) hc_pos (hBdd.c_bound k)
    exact h1.trans_le h2
  have hvpred_lb :
      (1 / 2 : ℝ) * (C.xi * (C.epsG / nuk + C.epsA) +
        C.pi1 * C.zeta * gamma / Mc) * delk < vpred P (it.x k) (it.p k) * C.pi1 := by
    have hpos_coef : 0 < C.pi1 * C.zeta * delk / 2 := by positivity
    have hmul_lt := mul_lt_mul_of_pos_right hAc_div_c hpos_coef
    have h1 : (C.xi / (C.pi1 * C.zeta) * (C.epsG / nuk + C.epsA) + gamma / Mc) *
        (C.pi1 * C.zeta * delk / 2) =
        (1 / 2 : ℝ) * (C.xi * (C.epsG / nuk + C.epsA) +
          C.pi1 * C.zeta * gamma / Mc) * delk := by
      have hpz : C.pi1 * C.zeta ≠ 0 := (mul_pos hp1 hzeta).ne'
      field_simp [hpz, hMc_pos.ne']
    have h2 : ‖A.adjoint c‖ / ‖c‖ * (C.pi1 * C.zeta * delk / 2) =
        (‖A.adjoint c‖ / (2 * ‖c‖) * (C.zeta * delk)) * C.pi1 := by ring
    rw [h1, h2] at hmul_lt
    exact hmul_lt.trans_le (mul_le_mul_of_nonneg_right hlem1 hp1.le)
  have hML_bound : feasModelLip Lf MW Lc nuk / nuk ≤ feasStepScale Lf MW Lc MA (it.nu 0) := by
    rw [feasModelLip_def, feasStepScale_def, div_le_iff₀ hnu_pos]
    have hnu0_le : it.nu 0 ≤ nuk := hRun.nu_zero_le k
    rcases le_total (Lf + MW) (nuk * Lc) with hmax | hmax
    · rw [max_eq_right hmax, mul_comm _ Lc]
      exact mul_le_mul_of_nonneg_right ((le_max_left Lc _).trans (le_max_right _ _)) hnu_pos.le
    · rw [max_eq_left hmax]
      have h1 : (Lf + MW) / it.nu 0 ≤ max ((Lf + MW) / it.nu 0) (max Lc (MA ^ 2)) :=
        le_max_left _ _
      have hnn : 0 ≤ (Lf + MW) / it.nu 0 :=
        div_nonneg (add_nonneg hSmooth.Lf_nonneg hBdd.MW_nonneg) (hRun.nu_pos 0).le
      calc Lf + MW = ((Lf + MW) / it.nu 0) * it.nu 0 :=
            (div_mul_cancel₀ _ (hRun.nu_pos 0).ne').symm
        _ ≤ max ((Lf + MW) / it.nu 0) (max Lc (MA ^ 2)) * nuk :=
            mul_le_mul h1 hnu0_le (hRun.nu_pos 0).le (hnn.trans h1)
  have hMdel_bound :
      feasStepScale Lf MW Lc MA (it.nu 0) * delk + (C.epsG / nuk + C.epsA) ≤
        (1 / C.xi) * (C.pi1 * C.zeta * gamma / Mc + C.xi * (C.epsG / nuk + C.epsA)) := by
    have hMA_pos : 0 < MA := by
      have : 0 < ‖A‖ := norm_pos_iff.mpr fun h0 ↦ by
        have : ‖A.adjoint c‖ = 0 := by simp [h0]
        rw [this] at hAc_gt; exact hgamma.not_gt hAc_gt
      exact this.trans_le (hBdd.A_bound k)
    have hM_pos : 0 < feasStepScale Lf MW Lc MA (it.nu 0) := by
      rw [feasStepScale_def]
      exact (sq_pos_of_pos hMA_pos).trans_le ((le_max_right Lc _).trans (le_max_right _ _))
    have hmax1 : Mc ≤ max 1 Mc := le_max_right 1 Mc
    have hbar_calc :
        feasStepScale Lf MW Lc MA (it.nu 0) * feasDeltaBar C Lf MW Lc MA Mc (it.nu 0) gamma =
          C.pi1 * C.zeta * gamma / (C.xi * max 1 Mc) := by
      rw [feasDeltaBar_def]
      field_simp [hM_pos.ne']
    have hbar_le : C.pi1 * C.zeta * gamma / (C.xi * max 1 Mc) ≤
        C.pi1 * C.zeta * gamma / (C.xi * Mc) :=
      div_le_div_of_nonneg_left (mul_nonneg (mul_nonneg hp1.le hzeta.le) hgamma.le)
        (mul_pos hxi hMc_pos) (mul_le_mul_of_nonneg_left hmax1 hxi.le)
    calc feasStepScale Lf MW Lc MA (it.nu 0) * delk + (C.epsG / nuk + C.epsA)
        ≤ feasStepScale Lf MW Lc MA (it.nu 0) *
            feasDeltaBar C Lf MW Lc MA Mc (it.nu 0) gamma + (C.epsG / nuk + C.epsA) :=
          add_le_add (mul_le_mul_of_nonneg_left hdel hM_pos.le) le_rfl
      _ = C.pi1 * C.zeta * gamma / (C.xi * max 1 Mc) + (C.epsG / nuk + C.epsA) := by
          rw [hbar_calc]
      _ ≤ C.pi1 * C.zeta * gamma / (C.xi * Mc) + (C.epsG / nuk + C.epsA) :=
          add_le_add hbar_le le_rfl
      _ = (1 / C.xi) * (C.pi1 * C.zeta * gamma / Mc + C.xi * (C.epsG / nuk + C.epsA)) := by
          field_simp [hxi.ne']
  set S := C.pi1 * C.zeta * gamma / Mc + C.xi * (C.epsG / nuk + C.epsA)
  have hS_pos : 0 < S := by positivity
  have hlem2 := abs_ared_sub_pred_le hRun hSmooth hBdd hNoise k
  have hnum_le :
      |ared P (it.x k) (it.p k) nuk - predRed P (it.W k) (it.x k) (it.p k) nuk| ≤
        nuk * ((1 / C.xi) * S * delk + 2 * (C.epsF / nuk + C.epsC)) := by
    have hrewrite :
        feasModelLip Lf MW Lc nuk * delk ^ 2 + (C.epsG + nuk * C.epsA) * delk +
          2 * (C.epsF + nuk * C.epsC) =
          nuk * ((feasModelLip Lf MW Lc nuk / nuk * delk + (C.epsG / nuk + C.epsA)) * delk +
            2 * (C.epsF / nuk + C.epsC)) := by
      field_simp [hnu_pos.ne']
    rw [hrewrite] at hlem2
    have hinner :
        (feasModelLip Lf MW Lc nuk / nuk * delk + (C.epsG / nuk + C.epsA)) * delk +
          2 * (C.epsF / nuk + C.epsC) ≤
          (1 / C.xi) * S * delk + 2 * (C.epsF / nuk + C.epsC) := by
      refine add_le_add (mul_le_mul_of_nonneg_right ?_ hdel_pos.le) le_rfl
      calc feasModelLip Lf MW Lc nuk / nuk * delk + (C.epsG / nuk + C.epsA)
          ≤ feasStepScale Lf MW Lc MA (it.nu 0) * delk + (C.epsG / nuk + C.epsA) :=
            add_le_add (mul_le_mul_of_nonneg_right hML_bound hdel_pos.le) le_rfl
        _ ≤ (1 / C.xi) * S := hMdel_bound
    exact hlem2.trans (mul_le_mul_of_nonneg_left hinner hnu_pos.le)
  have hden_gt :
      nuk * ((1 / 2 : ℝ) * S * delk + C.xi * (C.epsF / nuk + C.epsC)) <
        predRed P (it.W k) (it.x k) (it.p k) nuk + C.xi * (C.epsF + nuk * C.epsC) := by
    have hvpred_lb' : (1 / 2 : ℝ) * S * delk < vpred P (it.x k) (it.p k) * C.pi1 := by
      dsimp only [S]
      linarith only [hvpred_lb]
    have h1 : nuk * ((1 / 2 : ℝ) * S * delk + C.xi * (C.epsF / nuk + C.epsC)) <
        nuk * (vpred P (it.x k) (it.p k) * C.pi1 + C.xi * (C.epsF / nuk + C.epsC)) :=
      mul_lt_mul_of_pos_left (add_lt_add_of_lt_of_le hvpred_lb' le_rfl) hnu_pos
    have h2 : nuk * (vpred P (it.x k) (it.p k) * C.pi1 + C.xi * (C.epsF / nuk + C.epsC)) =
        C.pi1 * nuk * vpred P (it.x k) (it.p k) + C.xi * (C.epsF + nuk * C.epsC) := by
      field_simp [hnu_pos.ne']
    rw [h2] at h1
    exact h1.trans_le (add_le_add (hRun.pred_ge_pi1_nu_vpred k) le_rfl)
  set den := predRed P (it.W k) (it.x k) (it.p k) nuk + C.xi * (C.epsF + nuk * C.epsC)
  have hden_lhs_pos : 0 < nuk * ((1 / 2 : ℝ) * S * delk + C.xi * (C.epsF / nuk + C.epsC)) := by
    have h_inner : 0 < (1 / 2 : ℝ) * S * delk + C.xi * (C.epsF / nuk + C.epsC) := by
      have hpos : 0 < (1 / 2 : ℝ) * S * delk := by positivity
      have hnn : 0 ≤ C.xi * (C.epsF / nuk + C.epsC) :=
        mul_nonneg hxi.le (add_nonneg (div_nonneg C.epsF_nonneg hnu_pos.le) C.epsC_nonneg)
      linarith only [hpos, hnn]
    exact mul_pos hnu_pos h_inner
  have hden_pos : 0 < den := hden_lhs_pos.trans hden_gt
  have hratio_rel :
      nuk * ((1 / C.xi) * S * delk + 2 * (C.epsF / nuk + C.epsC)) =
        (2 / C.xi) * (nuk * ((1 / 2 : ℝ) * S * delk + C.xi * (C.epsF / nuk + C.epsC))) := by
    field_simp [hxi.ne']
  have habs_lt : |relaxedRatio C P (it.W k) (it.x k) (it.p k) nuk - 1| < 1 - C.pi0 := by
    rw [relaxedRatio_apply]
    have heq :
        (ared P (it.x k) (it.p k) nuk + C.xi * (C.epsF + nuk * C.epsC)) / den - 1 =
          (ared P (it.x k) (it.p k) nuk - predRed P (it.W k) (it.x k) (it.p k) nuk) / den := by
      field_simp [hden_pos.ne']
      ring
    rw [heq, abs_div, abs_of_pos hden_pos, div_lt_iff₀ hden_pos, ← C.two_div_xi]
    calc |ared P (it.x k) (it.p k) nuk - predRed P (it.W k) (it.x k) (it.p k) nuk|
        ≤ (2 / C.xi) * (nuk * ((1 / 2 : ℝ) * S * delk + C.xi * (C.epsF / nuk + C.epsC))) :=
          hratio_rel ▸ hnum_le
      _ < (2 / C.xi) * den := mul_lt_mul_of_pos_left hden_gt (div_pos two_pos hxi)
  have hpi0 : C.pi0 < relaxedRatio C P (it.W k) (it.x k) (it.p k) nuk := by
    linarith only [(abs_lt.mp habs_lt).1]
  refine ⟨hpi0, ?_⟩
  rcases hRun.step_update k with ⟨_, hx, hδ⟩ | ⟨hle, _, _⟩
  · exact ⟨hx, hδ⟩
  · exact absurd hpi0 hle.not_gt

/-- **Corollary 1 (`\label{cor1}`, Lower Bound of Trust Region Radius)**:
Under Assumptions 1–3, if for some `γ > 0` and `K : ℕ` we have
`‖Ã_k^* c̃_k‖ > E_v(k) + γ` for all `k ≥ K`, then there exists `K̂ ≥ K` such that for all
`k ≥ K̂`, `Δ_k > Δ̄(γ) / τ`. -/
theorem trustRegion_lower_bound_feasibility {C : ByrdOmojokunConstants}
    {P : NoisyEqualityProblem E F} {it : ByrdOmojokunIterate E}
    {Lf Lc MA MW Mc fMin gamma : ℝ}
    (hRun : IsByrdOmojokunRun C P it) (hSmooth : HasSmoothProblem P Lf Lc)
    (hBdd : HasBoundedIterates P it MA MW Mc fMin) (hNoise : HasBoundedNoise C P)
    (hgamma : 0 < gamma) (K : ℕ)
    (hgrad : ∀ k ≥ K, feasErrorLevel C Mc (it.nu k) + gamma <
      ‖(P.ATilde (it.x k)).adjoint (P.cTilde (it.x k))‖) :
    ∃ KHat ≥ K, ∀ k ≥ KHat,
      feasDeltaBar C Lf MW Lc MA Mc (it.nu 0) gamma / C.tau < it.delta k := by
  set dbar := feasDeltaBar C Lf MW Lc MA Mc (it.nu 0) gamma
  have hex_above : ∃ KHat ≥ K, dbar < it.delta KHat := by
    by_contra! hle
    have hpow : ∀ m : ℕ, it.delta (K + m) = C.tau ^ m * it.delta K := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        have hstep := (trustRegion_increase_feasibility hRun hSmooth hBdd hNoise hgamma (K + m)
          (hgrad (K + m) (Nat.le_add_right K m)) (hle (K + m) (Nat.le_add_right K m))).2.2
        rw [← add_assoc, hstep, ih, pow_succ]
        ring
    have htend : Tendsto (fun m : ℕ ↦ C.tau ^ m * it.delta K) atTop atTop :=
      (tendsto_pow_atTop_atTop_of_one_lt C.tau_gt_one).atTop_mul_const (hRun.delta_pos K)
    obtain ⟨m, hm⟩ := (tendsto_atTop.mp htend (dbar + 1)).exists
    have hle_m := hle (K + m) (Nat.le_add_right K m)
    rw [hpow m] at hle_m
    linarith only [hm, hle_m]
  obtain ⟨KHat, hKHat_ge, hKHat_gt⟩ := hex_above
  refine ⟨KHat, hKHat_ge, fun k hk ↦ ?_⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  clear hk
  have h_ind : dbar / C.tau < it.delta (KHat + m) := by
    induction m with
    | zero =>
      simp only [add_zero]
      by_cases hd0 : dbar = 0
      · rw [hd0, zero_div]; exact hRun.delta_pos KHat
      · have hd_pos : 0 < dbar :=
          lt_of_le_of_ne (feasDeltaBar_nonneg C hgamma.le) (Ne.symm hd0)
        exact (div_lt_self hd_pos C.tau_gt_one).trans hKHat_gt
    | succ m ih =>
      rw [← add_assoc]
      by_cases hle : it.delta (KHat + m) ≤ dbar
      · have hinc := (trustRegion_increase_feasibility hRun hSmooth hBdd hNoise hgamma (KHat + m)
          (hgrad (KHat + m) (hKHat_ge.trans (Nat.le_add_right KHat m))) hle).2.2
        rw [hinc]
        have hmul : dbar < C.tau * it.delta (KHat + m) := by
          have := mul_lt_mul_of_pos_left ih C.tau_pos
          rwa [mul_div_cancel₀ _ C.tau_pos.ne'] at this
        have hd_nn : 0 ≤ dbar := feasDeltaBar_nonneg C hgamma.le
        exact (div_le_self hd_nn C.tau_gt_one.le).trans_lt hmul
      · have hgt : dbar < it.delta (KHat + m) := lt_of_not_ge hle
        rcases hRun.step_update (KHat + m) with ⟨_, _, hδ⟩ | ⟨_, _, hδ⟩
        · rw [hδ]
          have h1 : dbar / C.tau < it.delta (KHat + m) := ih
          have h2 : it.delta (KHat + m) ≤ C.tau * it.delta (KHat + m) :=
            le_mul_of_one_le_left (hRun.delta_pos _).le C.tau_gt_one.le
          exact h1.trans_le h2
        · rw [hδ]
          exact div_lt_div_of_pos_right hgt C.tau_pos
  exact h_ind

end Lemma3Cor1

/-! ### 4. Lemma 4: Merit Function Reduction in Feasibility -/

section Lemma4

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- **Lemma 4 (`\label{noisyfuncredBO}`, Part 1)**: Under iterate bounds (Assumption 2), for `k'`,
`mu > 0`, and `k ≥ k'`, if `‖Ã_k^* c̃_k‖ > E_v(k') + γ_{k'}` and `Δ_k ≥ Δ̄_{k'} / τ`, then
`vpred_k(p_k) ≥ (χ / (π₀ π₁)) * (E_v(k') + γ_{k'}) * γ_{k'}`. -/
theorem vpred_ge_of_feas_margin {C : ByrdOmojokunConstants}
    {P : NoisyEqualityProblem E F} {it : ByrdOmojokunIterate E}
    {Lf Lc MA MW Mc fMin mu : ℝ}
    (hRun : IsByrdOmojokunRun C P it)
    (hBdd : HasBoundedIterates P it MA MW Mc fMin)
    (hmu : 0 < mu) {k' k : ℕ} (hk : k' ≤ k)
    (hgrad : feasErrorLevel C Mc (it.nu k') +
      feasGamma C Lf MW Lc MA Mc (it.nu 0) (it.nu k') mu <
      ‖(P.ATilde (it.x k)).adjoint (P.cTilde (it.x k))‖)
    (hdel : feasDeltaBar C Lf MW Lc MA Mc (it.nu 0)
      (feasGamma C Lf MW Lc MA Mc (it.nu 0) (it.nu k') mu) / C.tau ≤ it.delta k) :
    (feasChi C Lf MW Lc MA Mc (it.nu 0) / (C.pi0 * C.pi1)) *
      (feasErrorLevel C Mc (it.nu k') + feasGamma C Lf MW Lc MA Mc (it.nu 0) (it.nu k') mu) *
      feasGamma C Lf MW Lc MA Mc (it.nu 0) (it.nu k') mu ≤
      vpred P (it.x k) (it.p k) := by
  set gam := feasGamma C Lf MW Lc MA Mc (it.nu 0) (it.nu k') mu
  set Evk' := feasErrorLevel C Mc (it.nu k')
  have hEv_nn : 0 ≤ Evk' := feasErrorLevel_nonneg C hBdd.Mc_nonneg (hRun.nu_pos k')
  have hgam_pos : 0 < gam := feasGamma_pos C hBdd.Mc_nonneg (hRun.nu_pos k') hmu
  have hEv_mono : feasErrorLevel C Mc (it.nu k) ≤ Evk' :=
    feasErrorLevel_antitone C hBdd.Mc_nonneg (hRun.nu_pos k') (hRun.nu_mono hk)
  have hgrad_k : feasErrorLevel C Mc (it.nu k) + gam <
      ‖(P.ATilde (it.x k)).adjoint (P.cTilde (it.x k))‖ :=
    (add_le_add hEv_mono le_rfl).trans_lt hgrad
  have hmin_bar := min_feasDeltaBar_eq (Lf := Lf) (Lc := Lc) hRun hBdd hgam_pos k hgrad_k
  have hAc_gt : gam < ‖(P.ATilde (it.x k)).adjoint (P.cTilde (it.x k))‖ :=
    lt_of_le_of_lt (le_add_of_nonneg_left (feasErrorLevel_nonneg C hBdd.Mc_nonneg (hRun.nu_pos k)))
      hgrad_k
  have hc_ne : P.cTilde (it.x k) ≠ 0 := fun h0 ↦ by
    have : ‖(P.ATilde (it.x k)).adjoint (P.cTilde (it.x k))‖ = 0 := by simp [h0]
    rw [this] at hAc_gt; exact hgam_pos.not_gt hAc_gt
  have hc_pos : 0 < ‖P.cTilde (it.x k)‖ := norm_pos_iff.mpr hc_ne
  have hMc_pos : 0 < Mc := hc_pos.trans_le (hBdd.c_bound k)
  have hA_ne : P.ATilde (it.x k) ≠ 0 := fun h0 ↦ by
    have : ‖(P.ATilde (it.x k)).adjoint (P.cTilde (it.x k))‖ = 0 := by simp [h0]
    rw [this] at hAc_gt; exact hgam_pos.not_gt hAc_gt
  have hMA_pos : 0 < MA := (norm_pos_iff.mpr hA_ne).trans_le (hBdd.A_bound k)
  have hM_pos : 0 < feasStepScale Lf MW Lc MA (it.nu 0) := by
    rw [feasStepScale_def]
    exact (sq_pos_of_pos hMA_pos).trans_le ((le_max_right Lc _).trans (le_max_right _ _))
  have hmin_tau :
      min (C.zeta * (feasDeltaBar C Lf MW Lc MA Mc (it.nu 0) gam / C.tau))
          (‖(P.ATilde (it.x k)).adjoint (P.cTilde (it.x k))‖ /
            ‖(P.ATilde (it.x k)).adjoint.comp (P.ATilde (it.x k))‖) =
        C.zeta * (feasDeltaBar C Lf MW Lc MA Mc (it.nu 0) gam / C.tau) := by
    refine min_eq_left ?_
    have hz_le : C.zeta * (feasDeltaBar C Lf MW Lc MA Mc (it.nu 0) gam / C.tau) ≤
        feasDeltaBar C Lf MW Lc MA Mc (it.nu 0) gam := by
      have h1 : feasDeltaBar C Lf MW Lc MA Mc (it.nu 0) gam / C.tau ≤
          feasDeltaBar C Lf MW Lc MA Mc (it.nu 0) gam :=
        div_le_self (feasDeltaBar_nonneg C hgam_pos.le) C.tau_gt_one.le
      exact (mul_le_of_le_one_left
        (div_nonneg (feasDeltaBar_nonneg C hgam_pos.le) C.tau_pos.le)
        C.zeta_lt_one.le).trans h1
    have hbar_le : feasDeltaBar C Lf MW Lc MA Mc (it.nu 0) gam ≤
        ‖(P.ATilde (it.x k)).adjoint (P.cTilde (it.x k))‖ /
          ‖(P.ATilde (it.x k)).adjoint.comp (P.ATilde (it.x k))‖ := by
      rw [← hmin_bar]
      exact min_le_right _ _
    exact hz_le.trans hbar_le
  have hmin_ge :
      C.zeta * (feasDeltaBar C Lf MW Lc MA Mc (it.nu 0) gam / C.tau) ≤
        min (C.zeta * it.delta k)
          (‖(P.ATilde (it.x k)).adjoint (P.cTilde (it.x k))‖ /
            ‖(P.ATilde (it.x k)).adjoint.comp (P.ATilde (it.x k))‖) := by
    rw [← hmin_tau]
    exact min_le_min (mul_le_mul_of_nonneg_left hdel C.zeta_pos.le) le_rfl
  have hlem1 := vpred_cauchy_decrease hRun k
  have hcomb :
      (Evk' + gam) / (2 * Mc) *
          (C.zeta * (feasDeltaBar C Lf MW Lc MA Mc (it.nu 0) gam / C.tau)) ≤
        vpred P (it.x k) (it.p k) := by
    have h1 : (Evk' + gam) / (2 * Mc) ≤
        ‖(P.ATilde (it.x k)).adjoint (P.cTilde (it.x k))‖ / (2 * ‖P.cTilde (it.x k)‖) := by
      calc (Evk' + gam) / (2 * Mc)
          ≤ ‖(P.ATilde (it.x k)).adjoint (P.cTilde (it.x k))‖ / (2 * Mc) :=
            div_le_div_of_nonneg_right hgrad.le (by positivity)
        _ ≤ ‖(P.ATilde (it.x k)).adjoint (P.cTilde (it.x k))‖ / (2 * ‖P.cTilde (it.x k)‖) :=
            div_le_div_of_nonneg_left (norm_nonneg _) (by positivity)
              (mul_le_mul_of_nonneg_left (hBdd.c_bound k) zero_le_two)
    have hnn_zeta : 0 ≤ C.zeta * (feasDeltaBar C Lf MW Lc MA Mc (it.nu 0) gam / C.tau) :=
      mul_nonneg C.zeta_pos.le (div_nonneg (feasDeltaBar_nonneg C hgam_pos.le) C.tau_pos.le)
    have h2 : (Evk' + gam) / (2 * Mc) *
          (C.zeta * (feasDeltaBar C Lf MW Lc MA Mc (it.nu 0) gam / C.tau)) ≤
        ‖(P.ATilde (it.x k)).adjoint (P.cTilde (it.x k))‖ / (2 * ‖P.cTilde (it.x k)‖) *
          min (C.zeta * it.delta k)
            (‖(P.ATilde (it.x k)).adjoint (P.cTilde (it.x k))‖ /
              ‖(P.ATilde (it.x k)).adjoint.comp (P.ATilde (it.x k))‖) :=
      mul_le_mul h1 hmin_ge hnn_zeta (by positivity)
    exact h2.trans hlem1
  have hid :
      (feasChi C Lf MW Lc MA Mc (it.nu 0) / (C.pi0 * C.pi1)) * (Evk' + gam) * gam =
        (Evk' + gam) / (2 * Mc) *
          (C.zeta * (feasDeltaBar C Lf MW Lc MA Mc (it.nu 0) gam / C.tau)) := by
    rw [feasChi_def, feasDeltaBar_def]
    have hp0 : C.pi0 ≠ 0 := C.pi0_pos.ne'
    have hp1 : C.pi1 ≠ 0 := C.pi1_pos.ne'
    have hxi : C.xi ≠ 0 := C.xi_pos.ne'
    have htau : C.tau ≠ 0 := C.tau_pos.ne'
    have hMc : Mc ≠ 0 := hMc_pos.ne'
    have hM : feasStepScale Lf MW Lc MA (it.nu 0) ≠ 0 := hM_pos.ne'
    have hmax1 : max 1 Mc ≠ 0 := (zero_lt_one.trans_le (le_max_left 1 Mc)).ne'
    field_simp [hp0, hp1, hxi, htau, hMc, hM, hmax1]
  rwa [hid]

/-- **Lemma 4 (`\label{noisyfuncredBO}`, `Noisy_BO.tex` L685–688)**:
Under iterate bounds (Assumption 2), if in addition step `k` is accepted (`π₀ < ρ_k`), then
`Φ̃(x_k, ν_k) - Φ̃(x_{k+1}, ν_k) > χ μ² + μ √(χ² E_v(k')² + 8 χ e_{k'})`. -/
theorem noisy_merit_reduction_feasibility {C : ByrdOmojokunConstants}
    {P : NoisyEqualityProblem E F} {it : ByrdOmojokunIterate E}
    {Lf Lc MA MW Mc fMin mu : ℝ}
    (hRun : IsByrdOmojokunRun C P it)
    (hBdd : HasBoundedIterates P it MA MW Mc fMin)
    (hmu : 0 < mu) {k' k : ℕ} (hk : k' ≤ k)
    (hgrad : feasErrorLevel C Mc (it.nu k') +
      feasGamma C Lf MW Lc MA Mc (it.nu 0) (it.nu k') mu <
      ‖(P.ATilde (it.x k)).adjoint (P.cTilde (it.x k))‖)
    (hdel : feasDeltaBar C Lf MW Lc MA Mc (it.nu 0)
      (feasGamma C Lf MW Lc MA Mc (it.nu 0) (it.nu k') mu) / C.tau ≤ it.delta k)
    (hacc : C.pi0 < relaxedRatio C P (it.W k) (it.x k) (it.p k) (it.nu k)) :
    feasChi C Lf MW Lc MA Mc (it.nu 0) * mu ^ 2 +
      mu * Real.sqrt (feasChi C Lf MW Lc MA Mc (it.nu 0) ^ 2 *
        feasErrorLevel C Mc (it.nu k') ^ 2 +
        8 * feasChi C Lf MW Lc MA Mc (it.nu 0) * noiseErrorSum C (it.nu k')) <
      noisyRescaledMeritPhi P (it.x k) (it.nu k) -
        noisyRescaledMeritPhi P (it.x (k + 1)) (it.nu k) := by
  set nuk := it.nu k
  set chi := feasChi C Lf MW Lc MA Mc (it.nu 0)
  set Evk' := feasErrorLevel C Mc (it.nu k')
  set ek' := noiseErrorSum C (it.nu k')
  set gam := feasGamma C Lf MW Lc MA Mc (it.nu 0) (it.nu k') mu
  have hnu_pos : 0 < nuk := hRun.nu_pos k
  have hEv_nn : 0 ≤ Evk' := feasErrorLevel_nonneg C hBdd.Mc_nonneg (hRun.nu_pos k')
  have hgam_pos : 0 < gam := feasGamma_pos C hBdd.Mc_nonneg (hRun.nu_pos k') hmu
  have hAc_gt : gam < ‖(P.ATilde (it.x k)).adjoint (P.cTilde (it.x k))‖ := by
    linarith only [hEv_nn, hgrad]
  have hA_ne : P.ATilde (it.x k) ≠ 0 := fun h0 ↦ by
    have : ‖(P.ATilde (it.x k)).adjoint (P.cTilde (it.x k))‖ = 0 := by simp [h0]
    rw [this] at hAc_gt; exact hgam_pos.not_gt hAc_gt
  have hc_ne : P.cTilde (it.x k) ≠ 0 := fun h0 ↦ by
    have : ‖(P.ATilde (it.x k)).adjoint (P.cTilde (it.x k))‖ = 0 := by simp [h0]
    rw [this] at hAc_gt; exact hgam_pos.not_gt hAc_gt
  have hMc_pos : 0 < Mc := (norm_pos_iff.mpr hc_ne).trans_le (hBdd.c_bound k)
  have hMA_pos : 0 < MA := (norm_pos_iff.mpr hA_ne).trans_le (hBdd.A_bound k)
  have hM_pos : 0 < feasStepScale Lf MW Lc MA (it.nu 0) := by
    rw [feasStepScale_def]
    exact (sq_pos_of_pos hMA_pos).trans_le ((le_max_right Lc _).trans (le_max_right _ _))
  have hchi_pos : 0 < chi := feasChi_pos C hMc_pos hM_pos
  have hx_next : it.x (k + 1) = it.x k + it.p k := by
    rcases hRun.step_update k with ⟨_, hx, _⟩ | ⟨hle, _, _⟩
    · exact hx
    · exact absurd hacc hle.not_gt
  have hv_ge := vpred_ge_of_feas_margin hRun hBdd hmu hk hgrad hdel
  have hden_pos :
      0 < predRed P (it.W k) (it.x k) (it.p k) nuk + C.xi * (C.epsF + nuk * C.epsC) := by
    have hpred_ge := hRun.pred_ge_pi1_nu_vpred k
    have hv_pos : 0 < vpred P (it.x k) (it.p k) := by
      have hp0 := C.pi0_pos
      have hp1 := C.pi1_pos
      have : 0 < (chi / (C.pi0 * C.pi1)) * (Evk' + gam) * gam := by positivity
      exact this.trans_le hv_ge
    have hpred_pos : 0 < predRed P (it.W k) (it.x k) (it.p k) nuk :=
      (mul_pos (mul_pos C.pi1_pos hnu_pos) hv_pos).trans_le hpred_ge
    have hnoise_nn : 0 ≤ C.xi * (C.epsF + nuk * C.epsC) :=
      mul_nonneg C.xi_pos.le (add_nonneg C.epsF_nonneg (mul_nonneg hnu_pos.le C.epsC_nonneg))
    linarith only [hpred_pos, hnoise_nn]
  have hared_gt :
      C.pi0 * predRed P (it.W k) (it.x k) (it.p k) nuk - 2 * (C.epsF + nuk * C.epsC) <
        ared P (it.x k) (it.p k) nuk := by
    rw [relaxedRatio_apply, lt_div_iff₀ hden_pos] at hacc
    have hxi_eq : (C.pi0 - 1) * C.xi = -2 := by
      have : C.xi * (1 - C.pi0) = 2 := by
        rw [C.xi_def]
        exact div_mul_cancel₀ 2 (sub_pos.mpr C.pi0_lt_one).ne'
      linarith only [this]
    have hmul : C.pi0 * (predRed P (it.W k) (it.x k) (it.p k) nuk +
        C.xi * (C.epsF + nuk * C.epsC)) - C.xi * (C.epsF + nuk * C.epsC) =
        C.pi0 * predRed P (it.W k) (it.x k) (it.p k) nuk - 2 * (C.epsF + nuk * C.epsC) := by
      calc C.pi0 * (predRed P (it.W k) (it.x k) (it.p k) nuk +
            C.xi * (C.epsF + nuk * C.epsC)) - C.xi * (C.epsF + nuk * C.epsC)
          = C.pi0 * predRed P (it.W k) (it.x k) (it.p k) nuk +
            ((C.pi0 - 1) * C.xi) * (C.epsF + nuk * C.epsC) := by ring
        _ = C.pi0 * predRed P (it.W k) (it.x k) (it.p k) nuk - 2 * (C.epsF + nuk * C.epsC) := by
            rw [hxi_eq]; ring
    linarith only [hacc, hmul]
  have hphi_gt :
      C.pi0 * C.pi1 * vpred P (it.x k) (it.p k) - 2 * ek' <
        noisyRescaledMeritPhi P (it.x k) nuk - noisyRescaledMeritPhi P (it.x (k + 1)) nuk := by
    have hpred_ge := mul_le_mul_of_nonneg_left (hRun.pred_ge_pi1_nu_vpred k) C.pi0_pos.le
    have h1 : C.pi0 * C.pi1 * nuk * vpred P (it.x k) (it.p k) - 2 * (C.epsF + nuk * C.epsC) <
        ared P (it.x k) (it.p k) nuk := by linarith only [hpred_ge, hared_gt]
    have hdiv := div_lt_div_of_pos_right h1 hnu_pos
    have hlhs : (C.pi0 * C.pi1 * nuk * vpred P (it.x k) (it.p k) -
        2 * (C.epsF + nuk * C.epsC)) / nuk =
        C.pi0 * C.pi1 * vpred P (it.x k) (it.p k) - 2 * noiseErrorSum C nuk := by
      rw [noiseErrorSum_def]
      field_simp [hnu_pos.ne']
    have hrhs : ared P (it.x k) (it.p k) nuk / nuk =
        noisyRescaledMeritPhi P (it.x k) nuk - noisyRescaledMeritPhi P (it.x (k + 1)) nuk := by
      rw [hx_next, ared_apply, noisyMeritPhi_apply, noisyMeritPhi_apply,
        noisyRescaledMeritPhi_apply, noisyRescaledMeritPhi_apply]
      field_simp [hnu_pos.ne']
    rw [hlhs, hrhs] at hdiv
    have hek_le : noiseErrorSum C nuk ≤ ek' :=
      noiseErrorSum_antitone C (hRun.nu_pos k') (hRun.nu_mono hk)
    linarith only [hdiv, hek_le]
  have hchi_eq :
      C.pi0 * C.pi1 * ((chi / (C.pi0 * C.pi1)) * (Evk' + gam) * gam) - 2 * ek' =
        chi * mu ^ 2 + mu * Real.sqrt (chi ^ 2 * Evk' ^ 2 + 8 * chi * ek') := by
    have h_rad_nn : 0 ≤ Evk' ^ 2 + 8 * ek' / chi :=
      add_nonneg (sq_nonneg _) (div_nonneg (mul_nonneg (by norm_num)
        (noiseErrorSum_nonneg C (hRun.nu_pos k'))) hchi_pos.le)
    have hsqrt_sq :
        Real.sqrt (Evk' ^ 2 + 8 * ek' / chi) ^ 2 = Evk' ^ 2 + 8 * ek' / chi :=
      Real.sq_sqrt h_rad_nn
    have hsqrt_mul :
        chi * Real.sqrt (Evk' ^ 2 + 8 * ek' / chi) =
          Real.sqrt (chi ^ 2 * Evk' ^ 2 + 8 * chi * ek') := by
      calc chi * Real.sqrt (Evk' ^ 2 + 8 * ek' / chi)
          = Real.sqrt (chi ^ 2) * Real.sqrt (Evk' ^ 2 + 8 * ek' / chi) := by
              rw [Real.sqrt_sq hchi_pos.le]
        _ = Real.sqrt (chi ^ 2 * (Evk' ^ 2 + 8 * ek' / chi)) :=
              (Real.sqrt_mul (sq_nonneg chi) _).symm
        _ = Real.sqrt (chi ^ 2 * Evk' ^ 2 + 8 * chi * ek') := by
              congr 1
              field_simp [hchi_pos.ne']
    have hgam_eq : gam = (1 / 2 : ℝ) * (-Evk' + Real.sqrt (Evk' ^ 2 + 8 * ek' / chi)) + mu :=
      feasGamma_def C Lf MW Lc MA Mc (it.nu 0) (it.nu k') mu
    calc C.pi0 * C.pi1 * ((chi / (C.pi0 * C.pi1)) * (Evk' + gam) * gam) - 2 * ek'
        = chi * ((Evk' + gam) * gam) - 2 * ek' := by
            field_simp [C.pi0_pos.ne', C.pi1_pos.ne']
      _ = (chi / 4) * ((Real.sqrt (Evk' ^ 2 + 8 * ek' / chi) + 2 * mu) ^ 2 - Evk' ^ 2) -
            2 * ek' := by
          rw [hgam_eq]; ring
      _ = (chi / 4) * (8 * ek' / chi + 4 * mu ^ 2 +
            4 * mu * Real.sqrt (Evk' ^ 2 + 8 * ek' / chi)) - 2 * ek' := by
          rw [add_sq, hsqrt_sq]; ring
      _ = chi * mu ^ 2 + mu * (chi * Real.sqrt (Evk' ^ 2 + 8 * ek' / chi)) := by
          field_simp [hchi_pos.ne']; ring
      _ = chi * mu ^ 2 + mu * Real.sqrt (chi ^ 2 * Evk' ^ 2 + 8 * chi * ek') := by
          rw [hsqrt_mul]
  have hpi01_nn : 0 ≤ C.pi0 * C.pi1 := mul_nonneg C.pi0_pos.le C.pi1_pos.le
  have hcomb :
      C.pi0 * C.pi1 * ((chi / (C.pi0 * C.pi1)) * (Evk' + gam) * gam) - 2 * ek' ≤
        C.pi0 * C.pi1 * vpred P (it.x k) (it.p k) - 2 * ek' := by
    have := mul_le_mul_of_nonneg_left hv_ge hpi01_nn
    linarith only [this]
  linarith only [hphi_gt, hcomb, hchi_eq]

end Lemma4

/-! ### 5. Observation 1: Objective-Shift Invariance and Rescaled Merit Monotonicity -/

section Observation1

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Shifts both exact and noisy objective functions of `P` by a constant `c₀`, leaving gradients,
Hessians, steps, ratios, and algorithm runs completely invariant (Observation 1). -/
def shiftObjective (P : NoisyEqualityProblem E F) (c₀ : ℝ) : NoisyEqualityProblem E F where
  f := fun x ↦ P.f x + c₀
  c := P.c
  fTilde := fun x ↦ P.fTilde x + c₀
  cTilde := P.cTilde
  gTilde := P.gTilde
  ATilde := P.ATilde

@[simp]
lemma shiftObjective_f (P : NoisyEqualityProblem E F) (c₀ : ℝ) (x : E) :
    (shiftObjective P c₀).f x = P.f x + c₀ := by
  unfold shiftObjective; rfl

@[simp]
lemma shiftObjective_c (P : NoisyEqualityProblem E F) (c₀ : ℝ) (x : E) :
    (shiftObjective P c₀).c x = P.c x := by
  unfold shiftObjective; rfl

@[simp]
lemma shiftObjective_fTilde (P : NoisyEqualityProblem E F) (c₀ : ℝ) (x : E) :
    (shiftObjective P c₀).fTilde x = P.fTilde x + c₀ := by
  unfold shiftObjective; rfl

@[simp]
lemma shiftObjective_cTilde (P : NoisyEqualityProblem E F) (c₀ : ℝ) (x : E) :
    (shiftObjective P c₀).cTilde x = P.cTilde x := by
  unfold shiftObjective; rfl

@[simp]
lemma shiftObjective_gTilde (P : NoisyEqualityProblem E F) (c₀ : ℝ) (x : E) :
    (shiftObjective P c₀).gTilde x = P.gTilde x := by
  unfold shiftObjective; rfl

@[simp]
lemma shiftObjective_ATilde (P : NoisyEqualityProblem E F) (c₀ : ℝ) (x : E) :
    (shiftObjective P c₀).ATilde x = P.ATilde x := by
  unfold shiftObjective; rfl

lemma shiftObjective_deltaF (P : NoisyEqualityProblem E F) (c₀ : ℝ) (x : E) :
    (shiftObjective P c₀).deltaF x = P.deltaF x := by
  rw [NoisyEqualityProblem.deltaF_apply, NoisyEqualityProblem.deltaF_apply, shiftObjective_fTilde,
    shiftObjective_f]
  ring

lemma shiftObjective_deltaC (P : NoisyEqualityProblem E F) (c₀ : ℝ) (x : E) :
    (shiftObjective P c₀).deltaC x = P.deltaC x := by
  rw [NoisyEqualityProblem.deltaC_apply, NoisyEqualityProblem.deltaC_apply, shiftObjective_cTilde,
    shiftObjective_c]

lemma shiftObjective_deltaG [CompleteSpace E] (P : NoisyEqualityProblem E F) (c₀ : ℝ) (x : E) :
    (shiftObjective P c₀).deltaG x = P.deltaG x := by
  rw [NoisyEqualityProblem.deltaG_apply, NoisyEqualityProblem.deltaG_apply, shiftObjective_gTilde]
  have hgrad : gradient (shiftObjective P c₀).f x = gradient P.f x := by
    have hfun : (shiftObjective P c₀).f = fun y ↦ P.f y + c₀ :=
      funext (shiftObjective_f P c₀)
    rw [hfun]
    simp [gradient]
  rw [hgrad]

lemma shiftObjective_deltaA (P : NoisyEqualityProblem E F) (c₀ : ℝ) (x : E) :
    (shiftObjective P c₀).deltaA x = P.deltaA x := by
  rw [NoisyEqualityProblem.deltaA_apply, NoisyEqualityProblem.deltaA_apply, shiftObjective_ATilde]
  have hfun : (shiftObjective P c₀).c = P.c := funext (shiftObjective_c P c₀)
  rw [hfun]

lemma shiftObjective_vpred (P : NoisyEqualityProblem E F) (c₀ : ℝ) (x p : E) :
    vpred (shiftObjective P c₀) x p = vpred P x p := by
  rw [vpred_apply, vpred_apply, shiftObjective_cTilde, shiftObjective_ATilde]

lemma shiftObjective_predRed (P : NoisyEqualityProblem E F) (c₀ : ℝ) (W : E →L[ℝ] E)
    (x p : E) (nu : ℝ) :
    predRed (shiftObjective P c₀) W x p nu = predRed P W x p nu := by
  rw [predRed_eq_vpred_sub, predRed_eq_vpred_sub, shiftObjective_vpred, shiftObjective_gTilde]

lemma shiftObjective_ared (P : NoisyEqualityProblem E F) (c₀ : ℝ) (x p : E) (nu : ℝ) :
    ared (shiftObjective P c₀) x p nu = ared P x p nu := by
  rw [ared_apply, ared_apply, noisyMeritPhi_apply, noisyMeritPhi_apply, noisyMeritPhi_apply,
    noisyMeritPhi_apply, shiftObjective_fTilde, shiftObjective_fTilde, shiftObjective_cTilde,
    shiftObjective_cTilde]
  ring

lemma shiftObjective_relaxedRatio (C : ByrdOmojokunConstants) (P : NoisyEqualityProblem E F)
    (c₀ : ℝ) (W : E →L[ℝ] E) (x p : E) (nu : ℝ) :
    relaxedRatio C (shiftObjective P c₀) W x p nu = relaxedRatio C P W x p nu := by
  rw [relaxedRatio_apply, relaxedRatio_apply, shiftObjective_ared, shiftObjective_predRed]

/-- Adding a constant `c₀` to `f` and `f̃` preserves `IsByrdOmojokunRun`. -/
theorem isByrdOmojokunRun_shiftObjective [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    {C : ByrdOmojokunConstants} {P : NoisyEqualityProblem E F} {it : ByrdOmojokunIterate E}
    (c₀ : ℝ) (h : IsByrdOmojokunRun C P it) :
    IsByrdOmojokunRun C (shiftObjective P c₀) it where
  delta_init := h.delta_init
  W_symm := h.W_symm
  v_norm := h.v_norm
  v_mem_range_adjoint := h.v_mem_range_adjoint
  v_opt := h.v_opt
  p_eq_lin := h.p_eq_lin
  p_norm := h.p_norm
  p_opt := h.p_opt
  nu_update k := by
    obtain ⟨m, hm, h1, h2⟩ := h.nu_update k
    refine ⟨m, hm, ?_, ?_⟩
    · simpa only [shiftObjective_vpred, shiftObjective_predRed] using h1
    · intro j hj
      simpa only [shiftObjective_vpred, shiftObjective_predRed] using h2 j hj
  step_update k := by
    simpa only [shiftObjective_relaxedRatio] using h.step_update k

/-- **Observation 1 (`\label{monomerit}`, Monotonicity of Rescaled Merit Function)**:
If `0 ≤ f̃(x)` and `0 < ν_b ≤ ν_a`, then `Φ̃(x, ν_a) ≤ Φ̃(x, ν_b)`. -/
theorem noisyRescaledMeritPhi_antitone_of_nonneg (P : NoisyEqualityProblem E F) {x : E}
    (hf : 0 ≤ P.fTilde x) {nuA nuB : ℝ} (hB : 0 < nuB) (hle : nuB ≤ nuA) :
    noisyRescaledMeritPhi P x nuA ≤ noisyRescaledMeritPhi P x nuB := by
  rw [noisyRescaledMeritPhi_apply, noisyRescaledMeritPhi_apply]
  refine add_le_add (mul_le_mul_of_nonneg_right ?_ hf) le_rfl
  exact div_le_div_of_nonneg_left zero_le_one hB hle

/-- Exact-merit version of Observation 1: if `0 ≤ f(x)` and `0 < ν_b ≤ ν_a`, then
`Φ(x, ν_a) ≤ Φ(x, ν_b)`. -/
theorem rescaledMeritPhi_antitone_of_nonneg (P : NoisyEqualityProblem E F) {x : E}
    (hf : 0 ≤ P.f x) {nuA nuB : ℝ} (hB : 0 < nuB) (hle : nuB ≤ nuA) :
    rescaledMeritPhi P x nuA ≤ rescaledMeritPhi P x nuB := by
  rw [rescaledMeritPhi_apply, rescaledMeritPhi_apply]
  refine add_le_add (mul_le_mul_of_nonneg_right ?_ hf) le_rfl
  exact div_le_div_of_nonneg_left zero_le_one hB hle

end Observation1

end Papers.arxiv_2411_02665
